"""Layered layout of a zoo diagram.

Reads the diagram emitted by a `zoo_*` executable and the sizes of the labels measured by Typst, and
writes the centre of every label and the route of every edge, for `template.typ` to draw.

Command line: `python3 -I layout.py DIAGRAM.json SIZES.json LAYOUT.json`

- `DIAGRAM.json`: `{"classes": [[member, ...], ...], "edges": [{"from", "to", "type", "conjectural"}, ...]}`;
  an edge from `a` to `b` says that `a` is weaker than `b`.
- `SIZES.json`: `[{"width", "height"}, ...]` in points, one entry per class.
- `LAYOUT.json`: `{"vertices": [{"x", "y"}, ...], "edges": [{..., "points": [[x, y], ...]}, ...],
  "stats": {...}}` in points with `y` upwards. The points of an edge run from the stronger to the
  weaker end.

The layout is deterministic. The stronger end of every layered edge lies strictly above the weaker
one; a relation that is an open problem and would close a cycle is drawn straight instead. A
statistics line is printed to standard error.
"""
import json
import sys

# All lengths are in points; `y` grows upwards, as in CeTZ.
LAYER_GAP = 56.0  # between the middles of consecutive layers
STEEPEN = 0.12  # added to the gap per point of the longest sideways run of an edge across it
MAX_LAYER_GAP = 120.0
GAP = 20.0  # between two labels of a layer
DUMMY_GAP = 10.0  # between a label and an edge passing through the layer
EDGE_GAP = 8.0  # between two edges passing through a layer
PAD = 4.0  # between a label and the end of an edge
PORT_MARGIN = 8.0  # an edge attaches no nearer than this to the ends of a label
PORT_GAP = 7.0  # between two edges attached to the same side of a label
CORNER = 7.0  # radius of the rounded corners of an edge
TRIALS = 48  # restarts of the ordering
SWEEPS = 12  # barycenter sweeps per restart
CANDIDATES = 8  # orderings with the fewest crossings that are placed and compared
PLACE_ROUNDS = 400  # relaxation rounds of the horizontal placement
W_REAL, W_MIXED, W_DUMMY, W_DEVIANT = 1.0, 2.0, 8.0, 4.0
W_FROZEN = 1e6  # weight of a point of a long edge made vertical
W_BOUND = 1e3  # weight of a deviant theory held left of the theories it extends
CENTERING = 0.08  # share of the pull towards the middle of the neighbor, not its nearest port


def is_deviant(members):
    return any("Incon" in m for m in members)


def reaches(succ, a, b):
    """Whether `b` is reachable from `a`."""
    seen, stack = {a}, [a]
    while stack:
        v = stack.pop()
        if v == b:
            return True
        for u in succ[v]:
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return False


def rank_vertices(n, edges):
    """`edges` are pairs (weaker, stronger). The rank of a vertex is its layer, 0 the lowest."""
    down = [[] for _ in range(n)]
    up = [[] for _ in range(n)]
    for w, s in edges:
        down[s].append(w)
        up[w].append(s)
    rank = [0] * n
    for _ in range(n + 1):
        changed = False
        for w, s in edges:
            if rank[s] <= rank[w]:
                rank[s] = rank[w] + 1
                changed = True
        if not changed:
            break
    else:
        raise SystemExit("the edges of the zoo have a cycle")
    # Shorten the edges: a vertex moves towards the side with more edges, as far as its neighbors
    # allow, and stays just above the theories it extends when the sides are even.
    for _ in range(4 * n):
        changed = False
        for v in range(n):
            lo = max((rank[u] + 1 for u in down[v]), default=None)
            hi = min((rank[u] - 1 for u in up[v]), default=None)
            if lo is None and hi is None:
                continue
            if lo is None:
                new = hi
            elif hi is None:
                new = lo
            else:
                new = hi if len(up[v]) > len(down[v]) else lo
            if new != rank[v]:
                rank[v] = new
                changed = True
        if not changed:
            break
    low = min(rank)
    return [r - low for r in rank]


class Graph:
    """The vertices, the dummy points of the edges across several layers, and the segments between layers.

    Vertices are numbered `0..n-1`, dummies from `n`. A segment is `(upper, lower, weight, deviant)`.
    """

    def __init__(self, n, widths, heights, deviant, edges, rank):
        self.n = n
        self.width = list(widths)
        self.height = list(heights)
        self.layer = list(rank)
        self.deviant = list(deviant)
        self.chains = []
        self.segments = []
        for w, s in edges:
            chain = [s]
            for r in range(rank[s] - 1, rank[w], -1):
                chain.append(len(self.layer))
                self.layer.append(r)
                self.width.append(0.0)
                self.height.append(0.0)
                self.deviant.append(False)
            chain.append(w)
            self.chains.append(chain)
            for k in range(len(chain) - 1):
                u, l = chain[k], chain[k + 1]
                dummies = (u >= n) + (l >= n)
                # The edge of a deviant theory to the theory just below it enters at its left end.
                dev = deviant[s] and len(chain) == 2
                weight = W_DEVIANT if dev else (W_REAL, W_MIXED, W_DUMMY)[dummies]
                self.segments.append((u, l, weight, dev))
        self.count = len(self.layer)
        self.top = max(self.layer)
        self.above = [[] for _ in range(self.count)]  # (neighbor, weight, deviant) in the layer above
        self.below = [[] for _ in range(self.count)]
        for u, l, weight, dev in self.segments:
            self.below[u].append((l, weight, dev))
            self.above[l].append((u, weight, dev))
        self.bases = [[] for _ in range(self.count)]  # of a deviant theory, the theories it extends
        for w, s in edges:
            if deviant[s]:
                self.bases[s].append(w)

    def is_dummy(self, v):
        return v >= self.n

    def apart(self, u, v):
        """The least distance between the middles of two neighbors in a layer."""
        dummies = self.is_dummy(u) + self.is_dummy(v)
        return (self.width[u] + self.width[v]) / 2 + (GAP, DUMMY_GAP, EDGE_GAP)[dummies]


# ---------------------------------------------------------------------------------------------
# Order in the layers


def crossings_between(g, pos, upper):
    """Crossings of the segments from the layer `upper` (a list of vertices) to the one below."""
    ends = []
    for u in upper:
        for l, _, dev in g.below[u]:
            ends.append((pos[u], pos[l] - (0.5 if dev else 0.0)))
    ends.sort()
    total = 0
    for i in range(len(ends)):
        a = ends[i]
        for j in range(i + 1, len(ends)):
            b = ends[j]
            if a[0] < b[0] and a[1] > b[1]:
                total += 1
    return total


def count_crossings(g, layers, pos):
    return sum(crossings_between(g, pos, layers[r]) for r in range(1, g.top + 1))


def order_layers(g, seed):
    """Orders the layers from the start `seed`; returns the fewest crossings found and the layers."""
    state = seed
    layers = [[] for _ in range(g.top + 1)]
    for v in range(g.count):
        layers[g.layer[v]].append(v)
    if seed > 0:
        # A linear congruential generator, so that the result is the same on every Python.
        for row in layers:
            for k in range(len(row) - 1, 0, -1):
                state = (state * 6364136223846793005 + 1442695040888963407) % 2**64
                j = (state >> 33) % (k + 1)
                row[k], row[j] = row[j], row[k]
    pos = [0] * g.count

    def renumber(r):
        for k, v in enumerate(layers[r]):
            pos[v] = k

    for r in range(g.top + 1):
        renumber(r)

    def barycenter(v, neighbors, lower):
        """The mean place of the neighbors; a deviant one below counts half a place to the left."""
        if not neighbors:
            return pos[v]
        return sum(pos[u] - (0.5 if dev and lower else 0.0) for u, _, dev in neighbors) / len(neighbors)

    def transpose():
        """Exchanges neighbors in a layer while that saves crossings."""
        improved = True
        while improved:
            improved = False
            for r in range(g.top + 1):
                row = layers[r]
                for k in range(len(row) - 1):
                    a, b = row[k], row[k + 1]
                    if total_swap_gain(a, b) > 0:
                        row[k], row[k + 1] = b, a
                        pos[a], pos[b] = k + 1, k
                        improved = True

    def key(l, dev):
        return pos[l] - (0.5 if dev else 0.0)

    def total_swap_gain(a, b):
        """Crossings saved by exchanging the neighbors `a`, `b` of a layer, `a` on the left."""
        gain = 0
        for l1, _, d1 in g.below[a]:
            for l2, _, d2 in g.below[b]:
                k1, k2 = key(l1, d1), key(l2, d2)
                gain += (k1 > k2) - (k2 > k1)
        for u1, _, _ in g.above[a]:
            for u2, _, _ in g.above[b]:
                gain += (pos[u1] > pos[u2]) - (pos[u2] > pos[u1])
        return gain

    best = (count_crossings(g, layers, pos), [list(row) for row in layers])
    for _ in range(SWEEPS):
        for r in range(g.top - 1, -1, -1):
            layers[r].sort(key=lambda v: barycenter(v, g.above[v], False))
            renumber(r)
        for r in range(1, g.top + 1):
            layers[r].sort(key=lambda v: barycenter(v, g.below[v], True))
            renumber(r)
        transpose()
        c = count_crossings(g, layers, pos)
        if c < best[0]:
            best = (c, [list(row) for row in layers])
    return best


# ---------------------------------------------------------------------------------------------
# Horizontal placement


def isotonic(targets, weights):
    """The nondecreasing sequence nearest to `targets` in the weighted square distance."""
    blocks = []  # [sum of weight * target, sum of weight, size]
    for t, w in zip(targets, weights):
        blocks.append([t * w, w, 1])
        while len(blocks) > 1 and blocks[-2][0] / blocks[-2][1] > blocks[-1][0] / blocks[-1][1]:
            s, w2, k = blocks.pop()
            blocks[-1][0] += s
            blocks[-1][1] += w2
            blocks[-1][2] += k
    out = []
    for s, w, k in blocks:
        out.extend([s / w] * k)
    return out


def place(g, layers):
    """The middle of every vertex in its layer, and the number of long edges that stay bent."""
    x = [0.0] * g.count
    for row in layers:
        cursor = 0.0
        for k, v in enumerate(row):
            if k > 0:
                cursor += g.apart(row[k - 1], v)
            x[v] = cursor
        for v in row:
            x[v] -= cursor / 2
    slack = [max(0.0, g.width[v] / 2 - PORT_MARGIN) for v in range(g.count)]
    frozen = {}

    def left_of(d, b):
        """The place of the deviant theory `d` just left of the theory `b` it extends."""
        return x[b] - g.width[b] / 2 - GAP - g.width[d] / 2

    def wanted(v):
        if v in frozen:
            return frozen[v], W_FROZEN
        total = 0.0
        weight = 0.0
        for neighbors, v_is_upper in ((g.below[v], True), (g.above[v], False)):
            for u, w, dev in neighbors:
                if dev:
                    t = left_of(v, u) if v_is_upper else x[u] + g.width[u] / 2 + GAP + g.width[v] / 2
                else:
                    s = slack[v] + slack[u]
                    near = min(max(x[v], x[u] - s), x[u] + s)
                    t = (1 - CENTERING) * near + CENTERING * x[u]
                total += w * t
                weight += w
        t = total / weight
        if g.bases[v]:
            most = min(left_of(v, b) for b in g.bases[v])
            if t >= most:
                return most, W_BOUND
        return t, weight

    def relax(rounds):
        for it in range(rounds):
            order = range(g.top, -1, -1) if it % 2 == 0 else range(g.top + 1)
            for r in order:
                row = layers[r]
                targets, weights, offsets = [], [], []
                offset = 0.0
                for k, v in enumerate(row):
                    if k > 0:
                        offset += g.apart(row[k - 1], v)
                    t, w = wanted(v)
                    targets.append(t - offset)
                    weights.append(w)
                    offsets.append(offset)
                for v, z, offset in zip(row, isotonic(targets, weights), offsets):
                    x[v] = z + offset

    relax(PLACE_ROUNDS)

    # Make each long edge vertical, the longest first, where the edges already vertical leave room
    # for it.
    where = {v: (r, k) for r, row in enumerate(layers) for k, v in enumerate(row)}
    bent = 0
    for chain in sorted(g.chains, key=len, reverse=True):
        inner = chain[1:-1]
        if len(inner) < 2:
            continue
        lo, hi = float("-inf"), float("inf")
        for d in inner:
            r, k = where[d]
            row = layers[r]
            room = 0.0
            for j in range(k - 1, -1, -1):
                room += g.apart(row[j], row[j + 1])
                if row[j] in frozen:
                    lo = max(lo, frozen[row[j]] + room)
                    break
            room = 0.0
            for j in range(k + 1, len(row)):
                room += g.apart(row[j - 1], row[j])
                if row[j] in frozen:
                    hi = min(hi, frozen[row[j]] - room)
                    break
                if g.bases[row[j]]:
                    hi = min(hi, min(left_of(row[j], b) for b in g.bases[row[j]]) - room)
        if lo > hi:
            bent += 1
            continue
        middle = min(max(sum(x[d] for d in inner) / len(inner), lo), hi)
        for d in inner:
            frozen[d] = middle
    relax(PLACE_ROUNDS // 4)

    # Move a deviant theory, and the neighbors to its left, left of every theory it extends.
    for r in range(g.top + 1):
        row = layers[r]
        for k in range(len(row) - 1, -1, -1):
            v = row[k]
            most = min((left_of(v, b) for b in g.bases[v]), default=x[v])
            if k < len(row) - 1:
                most = min(most, x[row[k + 1]] - g.apart(v, row[k + 1]))
            x[v] = min(x[v], most)
    return x, bent


def cost_of(g, x):
    """The horizontal run of the edges, between the nearest points of the labels they join."""
    total = 0.0
    for u, l, _, _ in g.segments:
        reach = sum(max(0.0, g.width[v] / 2 - PORT_MARGIN) for v in (u, l))
        total += max(0.0, abs(x[u] - x[l]) - reach)
    return total


# ---------------------------------------------------------------------------------------------
# Ports and routes


def assign_ports(g, pos, x):
    """The x of each end of each segment: `port[(upper, lower)]` is (x at upper, x at lower)."""
    at_upper = {}
    at_lower = {}
    for u, l, _, _ in g.segments:
        at_upper[(u, l)] = x[u]
        at_lower[(u, l)] = x[l]
    for _ in range(4):
        for v in range(g.count):
            if g.is_dummy(v):
                continue
            lo = x[v] - max(0.0, g.width[v] / 2 - PORT_MARGIN)
            hi = x[v] + max(0.0, g.width[v] / 2 - PORT_MARGIN)
            for neighbors, mine, theirs, key in (
                (g.below[v], at_upper, at_lower, lambda u: (v, u)),
                (g.above[v], at_lower, at_upper, lambda u: (u, v)),
            ):
                ends = sorted(neighbors, key=lambda e: (not e[2], pos[e[0]]))
                if not ends:
                    continue
                want = [lo if dev and mine is at_lower else min(max(theirs[key(u)], lo), hi) for u, _, dev in ends]
                m = len(want)
                gap = min(PORT_GAP, (hi - lo) / (m - 1)) if m > 1 else 0.0
                for k in range(1, m):
                    want[k] = max(want[k], want[k - 1] + gap)
                for k in range(m - 1, -1, -1):
                    want[k] = min(want[k], hi - (m - 1 - k) * gap)
                for (u, _, _), t in zip(ends, want):
                    mine[key(u)] = t
    return at_upper, at_lower


def rounded(points):
    """The polyline with its corners replaced by arcs, as a denser polyline."""
    out = [points[0]]
    for k in range(1, len(points) - 1):
        p, q, r = points[k - 1], points[k], points[k + 1]

        def towards(a, b):
            dx, dy = b[0] - a[0], b[1] - a[1]
            d = (dx * dx + dy * dy) ** 0.5
            t = min(CORNER, d / 2) / d if d > 0 else 0.0
            return (a[0] + dx * t, a[1] + dy * t)

        a, b = towards(q, p), towards(q, r)
        cross = (q[0] - p[0]) * (r[1] - q[1]) - (q[1] - p[1]) * (r[0] - q[0])
        if abs(cross) < 1e-6:
            out.append(q)
            continue
        for i in range(7):
            t = i / 6
            out.append((
                (1 - t) ** 2 * a[0] + 2 * t * (1 - t) * q[0] + t * t * b[0],
                (1 - t) ** 2 * a[1] + 2 * t * (1 - t) * q[1] + t * t * b[1],
            ))
    out.append(points[-1])
    return out


def route(g, layers, x, y, at_upper, at_lower):
    """The route of every edge, as a polyline from the stronger to the weaker end."""
    band = [max((g.height[v] for v in row if not g.is_dummy(v)), default=0.0) / 2 + PAD for row in layers]
    routes = []
    for chain in g.chains:
        s, w = chain[0], chain[-1]
        points = [(at_upper[(s, chain[1])], y[s] - g.height[s] / 2 - PAD)]
        for d in chain[1:-1]:
            r = g.layer[d]
            points.append((x[d], y[d] + band[r]))
            points.append((x[d], y[d] - band[r]))
        points.append((at_lower[(chain[-2], w)], y[w] + g.height[w] / 2 + PAD))
        routes.append(rounded(points))
    return routes


# ---------------------------------------------------------------------------------------------
# Checks


def segments_cross(p, q, r, s):
    """Whether the segments `pq` and `rs` intersect properly."""
    def orient(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

    d1, d2, d3, d4 = orient(r, s, p), orient(r, s, q), orient(p, q, r), orient(p, q, s)
    return d1 * d2 < 0 and d3 * d4 < 0


def geometric_crossings(routes):
    """The number of pairs of routes that cross."""
    total = 0
    for i in range(len(routes)):
        for j in range(i + 1, len(routes)):
            a, b = routes[i], routes[j]
            hit = False
            for k in range(len(a) - 1):
                for m in range(len(b) - 1):
                    if segments_cross(a[k], a[k + 1], b[m], b[m + 1]):
                        hit = True
            total += hit
    return total


def label_hits(g, x, y, routes, margin=1.0):
    """Edges passing through the box of a label."""
    total = 0
    for chain, pts in zip(g.chains, routes):
        for v in range(g.n):
            x0, x1 = x[v] - g.width[v] / 2 - margin, x[v] + g.width[v] / 2 + margin
            y0, y1 = y[v] - g.height[v] / 2 - margin, y[v] + g.height[v] / 2 + margin
            hit = False
            for k in range(len(pts) - 1):
                for i in range(9):
                    t = i / 8
                    px = pts[k][0] + (pts[k + 1][0] - pts[k][0]) * t
                    py = pts[k][1] + (pts[k + 1][1] - pts[k][1]) * t
                    if x0 < px < x1 and y0 < py < y1:
                        hit = True
            total += hit
    return total


# ---------------------------------------------------------------------------------------------


def main():
    if len(sys.argv) != 4:
        raise SystemExit("usage: layout.py DIAGRAM.json SIZES.json LAYOUT.json")
    diagram_path, sizes_path, layout_path = sys.argv[1:]
    with open(diagram_path, encoding="utf-8") as f:
        diagram = json.load(f)
    with open(sizes_path, encoding="utf-8") as f:
        sizes = json.load(f)
    classes = diagram["classes"]
    n = len(classes)
    if len(sizes) != n:
        raise SystemExit("the sizes do not match the diagram")
    deviant = [is_deviant(c) for c in classes]

    # The known relations are layered; an open problem is layered if it fits them.
    layered, free = [], []
    succ = [[] for _ in range(n)]
    for e in sorted(diagram["edges"], key=lambda e: e["conjectural"]):
        if e["type"] != "eq" and e["from"] != e["to"] and not reaches(succ, e["to"], e["from"]):
            layered.append(e)
            succ[e["from"]].append(e["to"])
        elif e["conjectural"]:
            free.append(e)
        else:
            raise SystemExit("the known relations of the zoo have a cycle")
    pairs = [(e["from"], e["to"]) for e in layered]
    rank = rank_vertices(n, pairs)
    g = Graph(n, [s["width"] for s in sizes], [s["height"] for s in sizes], deviant, pairs, rank)

    found = {}
    for seed in range(TRIALS):
        c, layers = order_layers(g, seed)
        found.setdefault((c, tuple(tuple(row) for row in layers)), seed)
    ranked = sorted(found, key=lambda k: (k[0], found[k]))
    least = ranked[0][0]
    best = None
    for c, layers in [k for k in ranked if k[0] == least][:CANDIDATES]:
        layers = [list(row) for row in layers]
        x, bent = place(g, layers)
        cost = (bent, cost_of(g, x))
        if best is None or cost < best[0]:
            best = (cost, layers, x)
    (bent, _), layers, x = best
    pos = [0] * g.count
    for row in layers:
        for k, v in enumerate(row):
            pos[v] = k
    shift = min(x[v] - g.width[v] / 2 for v in range(g.count))
    x = [t - shift for t in x]
    at_upper, at_lower = assign_ports(g, pos, x)
    # A layer is higher above the one below it when an edge between them runs far sideways.
    level = [0.0]
    for r in range(1, g.top + 1):
        run = max((abs(at_upper[(u, l)] - at_lower[(u, l)]) for u, l, _, _ in g.segments if g.layer[u] == r), default=0.0)
        level.append(level[-1] + min(LAYER_GAP + STEEPEN * run, MAX_LAYER_GAP))
    y = [level[g.layer[v]] for v in range(g.count)]
    routes = route(g, layers, x, y, at_upper, at_lower)

    edges = []
    for e, pts in zip(layered, routes):
        edges.append({**e, "points": [[round(px, 2), round(py, 2)] for px, py in pts]})
    for e in free:
        a, b = e["to"], e["from"]
        up = 1 if y[a] < y[b] else -1
        edges.append({**e, "points": [
            [round(x[a], 2), round(y[a] + up * (g.height[a] / 2 + PAD), 2)],
            [round(x[b], 2), round(y[b] - up * (g.height[b] / 2 + PAD), 2)],
        ]})
    stats = {
        "layers": g.top + 1,
        "order_crossings": least,
        "crossings": geometric_crossings(routes),
        "bent_long_edges": bent,
        "label_hits": label_hits(g, x, y, routes),
        "width": round(max(x[v] + g.width[v] / 2 for v in range(g.count)), 1),
    }
    layout = {
        "vertices": [{"x": round(x[v], 2), "y": round(y[v], 2)} for v in range(n)],
        "edges": edges,
        "stats": stats,
    }
    with open(layout_path, "w", encoding="utf-8") as f:
        json.dump(layout, f, ensure_ascii=False, indent=1)
        f.write("\n")
    print("zoo layout:", json.dumps(stats), file=sys.stderr)


if __name__ == "__main__":
    main()
