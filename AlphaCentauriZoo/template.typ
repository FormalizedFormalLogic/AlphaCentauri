#import "@preview/cetz:0.5.2"

#let Theory(T) = $upright(sans(#T))$

// Labels are derived from the theories as Lean pretty-prints them, so that a new theory needs no
// entry of its own. A word that is a key of `names`, the last component of its Lean name or the
// symbol of a notation, is drawn by its entry; a function there receives the word's arguments,
// the bracket of `𝗥𝗙𝗡[𝚷 2] 𝗘𝗔` first. Any other word must be written in Lean's theory notation,
// such as `𝗜𝚺⁺₁`, `𝗕𝚷1` or `𝗜𝚫 2`, and is read glyph by glyph: bold sans-serif letters are the
// name, bold Greek capitals the class, and the digits and super- and subscripts its attachments.
// `∪` becomes `+`, `∼` becomes `¬`, and a set of sentences is drawn as its elements. A vertex
// whose name cannot be read this way stops the compilation, unless `labels` gives it a label.

#let superscripts = (
  "⁺": "+", "⁻": "−", "ᶠ": "f",
  "⁰": "0", "¹": "1", "²": "2", "³": "3", "⁴": "4",
  "⁵": "5", "⁶": "6", "⁷": "7", "⁸": "8", "⁹": "9",
)

#let subscripts = (
  "₀": "0", "₁": "1", "₂": "2", "₃": "3", "₄": "4",
  "₅": "5", "₆": "6", "₇": "7", "₈": "8", "₉": "9",
)

#let is-digits(s) = s.len() > 0 and s.codepoints().all(c => c in "0123456789")

// The glyphs of a word in theory notation, or `none` if it is not one.
#let theory-word(word) = {
  let letters = ""
  let greek = ""
  let sup = ""
  let sub = ""
  for c in word.codepoints() {
    let u = str.to-unicode(c)
    if 0x1D5D4 <= u and u <= 0x1D5ED and greek == "" and sup == "" and sub == "" {
      letters += str.from-unicode(u - 0x1D5D4 + 0x41)
    } else if 0x1D5EE <= u and u <= 0x1D607 and greek == "" and sup == "" and sub == "" {
      letters += str.from-unicode(u - 0x1D5EE + 0x61)
    } else if 0x1D6A8 <= u and u <= 0x1D6C0 and sup == "" and sub == "" {
      greek += str.from-unicode(u - 0x1D6A8 + 0x391)
    } else if 0x1D756 <= u and u <= 0x1D76E and sup == "" and sub == "" {
      greek += str.from-unicode(u - 0x1D756 + 0x391)
    } else if c in superscripts and sub == "" {
      sup += superscripts.at(c)
    } else if c in subscripts {
      sub += subscripts.at(c)
    } else if c in "0123456789" {
      sub += c
    } else {
      return none
    }
  }
  if letters == "" and greek == "" { return none }
  (letters: letters, greek: greek, sup: sup, sub: sub)
}

#let draw-theory(w) = {
  let body = if w.letters != "" { $Theory(#w.letters)$ } + w.greek
  let sup = if w.sup != "" { w.sup }
  let sub = if w.sub != "" { w.sub }
  if sup == none and sub == none { body } else { math.attach(body, t: sup, b: sub) }
}

// Splits a pretty-printed theory into words and delimiters, and parses the expression starting at
// token `pos`. Returns the parsed items of each operand of `∪`, and the position after them.
#let parse(tokens, pos) = {
  let operands = ()
  let items = ()
  while pos < tokens.len() and tokens.at(pos) not in (")", "]", "}", ",") {
    let t = tokens.at(pos)
    if t == "∪" {
      operands.push(items)
      items = ()
      pos += 1
    } else if t == "(" {
      let (inner, next) = parse(tokens, pos + 1)
      items.push((kind: "group", operands: inner))
      pos = next + 1
    } else if t == "[" {
      let (inner, next) = parse(tokens, pos + 1)
      items.push((kind: "bracket", operands: inner))
      pos = next + 1
    } else if t == "{" {
      let elements = ()
      pos += 1
      while pos < tokens.len() and tokens.at(pos) != "}" {
        let (inner, next) = parse(tokens, pos)
        elements.push(inner)
        pos = if tokens.at(next, default: "}") == "," { next + 1 } else { next }
      }
      items.push((kind: "set", elements: elements))
      pos += 1
    } else if t == "∼" {
      items.push((kind: "not"))
      pos += 1
    } else {
      items.push((kind: "word", text: t))
      pos += 1
    }
  }
  operands.push(items)
  (operands, pos)
}

// Draws the operands of a `∪`, as parsed by `parse`.
#let draw(operands, names, vertex) = {
  let fail(what) = panic(
    "the zoo has no label for `" + vertex + "`: " + what + "; add it to `labels` or `names`",
  )
  let draw-items(items) = {
    if items.len() == 0 { fail("an operand is empty") }
    let (first, ..rest) = items
    if first.kind == "not" { return $not#draw-items(rest)$ }
    if first.kind == "group" {
      if rest.len() > 0 { fail("a group is applied to arguments") }
      return draw(first.operands, names, vertex)
    }
    if first.kind == "set" {
      if rest.len() > 0 { fail("a set is applied to arguments") }
      return first.elements.map(e => draw(e, names, vertex)).join($,$)
    }
    if first.kind == "bracket" { fail("a bracket follows no word") }
    let key = first.text.split(".").last()
    if key in names {
      let value = names.at(key)
      if type(value) != function {
        if rest.len() > 0 { fail("`" + key + "` is applied to arguments") }
        return value
      }
      return value(..rest.map(item => if item.kind == "bracket" {
        draw(item.operands, names, vertex)
      } else {
        draw-items((item,))
      }))
    }
    if rest.any(item => item.kind == "bracket") { fail("`" + first.text + "` is unknown") }
    let w = theory-word(first.text)
    if w != none {
      // Further words are the class and the index of a theory written with a space, `𝗜𝚫 2`.
      for item in rest {
        if item.kind == "word" and is-digits(item.text) {
          w.sub += item.text
          continue
        }
        let v = if item.kind == "word" { theory-word(item.text) }
        if v == none or v.letters != "" { fail("`" + first.text + "` is applied to an argument") }
        w.greek += v.greek
        w.sup += v.sup
        w.sub += v.sub
      }
      return draw-theory(w)
    }
    if is-digits(first.text) and rest.len() == 0 { return first.text }
    fail("`" + first.text + "` is unknown")
  }
  operands.map(draw-items).join($+$)
}

#let label-of(vertex, labels, names) = {
  if vertex in labels { return labels.at(vertex) }
  let tokens = vertex.matches(regex("[(){}\[\],]|∪|∼|[^\s(){}\[\],∪∼]+")).map(m => m.text)
  let (operands, pos) = parse(tokens, 0)
  if pos != tokens.len() { panic("the zoo cannot parse `" + vertex + "`") }
  $#draw(operands, names, vertex)$
}

// Equivalent theories are listed by name, then class `𝚺`, `𝚷`, `𝚫`, the broad hierarchies last.
#let member-key(vertex) = (
  vertex.contains("⁺"),
  vertex.replace("𝚺", "\u{1}").replace("𝚷", "\u{2}").replace("𝚫", "\u{3}"),
)

// A theory with the negation of a consistency statement added is a deviant one, drawn to the left
// of the theories it is related to.
#let is-deviant(members) = members.any(m => m.contains("Incon"))

// Draws the JSON emitted by a `zoo_*` executable.
//
// Each vertex is a class of equivalent theories, drawn as the row of their names. An edge from `a`
// to `b` says that `a` is weaker than `b`, so the arrows are drawn from `b` down to `a`: solid for
// `⪱`, dashed for `⪯`. An edge that is an open problem is drawn in red, and leaves the layout to
// the known relations wherever both of its ends have one.
//
// The layout is layered: a vertex is as high as the longest chain of theories below it, an edge
// across several layers passes through a point in each, and the order in a layer is found by
// averaging the places of the neighbors in the layers next to it. A deviant theory is put just
// above, and to the left of, the theories it extends.
#let zoo(path, labels: (:), names: (:), layer-gap: 52pt, gap: 14pt) = context {
  let data = json(path)
  let n = data.classes.len()
  let deviant = data.classes.map(is-deviant)
  let texts = data.classes.map(members => members.sorted(key: member-key).map(
    m => label-of(m, labels, names),
  ).join($space equiv space$))
  let widths = texts.map(t => measure(t).width)
  let heights = texts.map(t => measure(t).height)

  let known = data.edges.filter(e => not e.conjectural).map(e => (e.from, e.to)).flatten()
  let stray(e) = e.conjectural and e.from in known and e.to in known
  // The relation of a theory `T` to `T ∪ U` is said by the name of the latter, so that only a
  // strict one, a consistency statement for instance, is drawn.
  let said(e) = {
    let stronger = data.classes.at(e.to)
    e.type == "sub" and not deviant.at(e.to) and stronger.len() == 1 and data.classes.at(e.from).any(
      w => stronger.first().starts-with(w + " ∪ ") or stronger.first().ends-with(" ∪ " + w),
    )
  }
  let layered = data.edges.filter(e => not stray(e) and not said(e))

  // A vertex is one layer above every vertex it is stronger than.
  let rank = range(n).map(_ => 0)
  let changed = true
  let rounds = 0
  while changed and rounds <= n {
    changed = false
    rounds += 1
    for e in layered {
      if rank.at(e.to) <= rank.at(e.from) {
        rank.at(e.to) = rank.at(e.from) + 1
        changed = true
      }
    }
  }
  // A vertex with relations on both sides moves towards the side with more of them, within the
  // layers its neighbors allow, which shortens the edges.
  for _ in range(n) {
    for v in range(n) {
      let stronger = layered.filter(e => e.from == v).map(e => rank.at(e.to))
      let weaker = layered.filter(e => e.to == v).map(e => rank.at(e.from))
      if stronger.len() == 0 { continue }
      if weaker.len() == 0 {
        rank.at(v) = calc.max(0, calc.min(..stronger) - 1)
        continue
      }
      if stronger.len() > weaker.len() { rank.at(v) = calc.min(..stronger) - 1 }
      if stronger.len() < weaker.len() { rank.at(v) = calc.max(..weaker) + 1 }
    }
  }
  // A deviant theory stronger than no other is just above the theories it extends.
  for v in range(n).filter(v => deviant.at(v)) {
    let stronger = layered.filter(e => e.from == v)
    let weaker = layered.filter(e => e.to == v).map(e => rank.at(e.from))
    if stronger.len() == 0 and weaker.len() > 0 { rank.at(v) = calc.max(..weaker) + 1 }
  }
  let top = calc.max(..rank)

  // The vertices, and the points through which the edges across several layers pass.
  let layer = rank
  let width = widths
  let height = heights
  let paths = ()
  let segments = ()
  for e in layered {
    let chain = (e.to,)
    for r in range(rank.at(e.to) - 1, rank.at(e.from), step: -1) {
      chain.push(layer.len())
      layer.push(r)
      width.push(0pt)
      height.push(0pt)
    }
    chain.push(e.from)
    paths.push((chain: chain, edge: e))
    for k in range(chain.len() - 1) { segments.push((chain.at(k), chain.at(k + 1))) }
  }
  let count = layer.len()
  let above = range(count).map(_ => ())
  let below = range(count).map(_ => ())
  for (u, l) in segments {
    below.at(u).push(l)
    above.at(l).push(u)
  }

  // The order in a layer, by averaging the places of the neighbors in the adjacent layers.
  let layers = range(top + 1).map(r => range(count).filter(v => layer.at(v) == r))
  let is-deviant(v) = v < n and deviant.at(v)
  let place = range(count).map(_ => 0)
  for r in range(top + 1) {
    for (k, v) in layers.at(r).enumerate() { place.at(v) = k }
  }
  // A deviant theory comes before the vertices with the same neighbors.
  let average(v, neighbors) = if neighbors.len() == 0 {
    place.at(v)
  } else {
    neighbors.map(u => place.at(u)).sum() / neighbors.len()
  } - if is-deviant(v) { 0.5 } else { 0 }
  for _ in range(16) {
    for r in range(top - 1, -1, step: -1) {
      layers.at(r) = layers.at(r).sorted(key: v => average(v, above.at(v)))
      for (k, v) in layers.at(r).enumerate() { place.at(v) = k }
    }
    for r in range(1, top + 1) {
      layers.at(r) = layers.at(r).sorted(key: v => average(v, below.at(v)))
      for (k, v) in layers.at(r).enumerate() { place.at(v) = k }
    }
  }

  // The horizontal position: the vertices of a layer side by side, then drawn towards the middle
  // of their neighbors in turn, as close as the widths allow. A deviant theory is drawn towards the
  // left of its neighbors, and does not draw them.
  let apart-by(u, v) = (width.at(u) + width.at(v)) / 2 + if width.at(u) == 0pt or width.at(v) == 0pt { gap / 2 } else { gap }
  let x = range(count).map(_ => 0pt)
  for r in range(top + 1) {
    let cursor = 0pt
    for v in layers.at(r) {
      x.at(v) = cursor + width.at(v) / 2
      cursor += width.at(v) + gap
    }
    for v in layers.at(r) { x.at(v) -= (cursor - gap) / 2 }
  }
  for it in range(120) {
    let order = if calc.even(it) { range(top, -1, step: -1) } else { range(top + 1) }
    for r in order {
      let row = layers.at(r)
      if row.len() == 0 { continue }
      let wanted = row.map(v => {
        let neighbors = (above.at(v) + below.at(v)).filter(u => is-deviant(v) or not is-deviant(u))
        if neighbors.len() == 0 {
          x.at(v)
        } else if is-deviant(v) {
          calc.min(..neighbors.map(u => x.at(u) - width.at(u) / 2)) - gap - width.at(v) / 2
        } else {
          neighbors.map(u => x.at(u)).sum() / neighbors.len()
        }
      })
      let forward = ()
      for (k, v) in row.enumerate() {
        let least = if k == 0 { -1000pt * 1000 } else { forward.at(k - 1) + apart-by(row.at(k - 1), v) }
        forward.push(calc.max(wanted.at(k), least))
      }
      let backward = range(row.len()).map(_ => 0pt)
      for k in range(row.len() - 1, -1, step: -1) {
        let most = if k == row.len() - 1 { 1000pt * 1000 } else { backward.at(k + 1) - apart-by(row.at(k), row.at(k + 1)) }
        backward.at(k) = calc.min(wanted.at(k), most)
      }
      for (k, v) in row.enumerate() { x.at(v) = (forward.at(k) + backward.at(k)) / 2 }
    }
  }

  let y(v) = layer.at(v) * layer-gap

  let edge-stroke(e) = (
    paint: if e.conjectural { rgb("#c0392b") } else { black },
    thickness: 0.6pt,
    dash: if e.type == "sub" { "dashed" } else { none },
  )
  let arrow = (end: "stealth", fill: black, scale: 0.5)
  let pad = 3pt

  cetz.canvas(length: 1pt, {
    for (chain, edge) in paths.map(p => (p.chain, p.edge)) {
      let points = chain.map(v => (x.at(v), y(v)))
      // An edge leaves a vertex at the point of its row nearest to the next point of the edge.
      let side(v, next) = calc.min(calc.max(next, x.at(v) - width.at(v) / 2 + 6pt), x.at(v) + width.at(v) / 2 - 6pt)
      let (first, last) = (chain.first(), chain.last())
      points.at(0) = (side(first, points.at(1).at(0)), y(first) - height.at(first) / 2 - pad)
      points.at(-1) = (side(last, points.at(-2).at(0)), y(last) + height.at(last) / 2 + pad)
      cetz.draw.line(..points, stroke: edge-stroke(edge), mark: arrow)
    }
    // An open problem not above the other relations is drawn straight, between the nearest sides.
    for e in data.edges.filter(stray) {
      let (a, b) = (e.to, e.from)
      let dy = if y(a) >= y(b) { -1 } else { 1 }
      cetz.draw.line(
        (x.at(a), y(a) + dy * (height.at(a) / 2 + pad)),
        (x.at(b), y(b) - dy * (height.at(b) / 2 + pad)),
        stroke: edge-stroke(e),
        mark: arrow,
      )
    }
    for v in range(n) { cetz.draw.content((x.at(v), y(v)), texts.at(v)) }
  })
}
