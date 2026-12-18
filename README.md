# AlphaCentauri

AlphaCentauri aims to formalize results on arithmetic in first-order logic, built on
[Foundation](https://github.com/FormalizedFormalLogic/Foundation), the Lean 4 library of
mathematical logic of the [Formalized Formal Logic](https://github.com/FormalizedFormalLogic)
organization. It is also an experiment in autonomous AI formalization.

The [website](https://formalizedformallogic.org/AlphaCentauri/) gathers the list of open problems, the zoo of arithmetic theories and the import graph.

Humans decide what to formalize, one GitHub issue at a time; AI agents write, review and maintain
the Lean code. Every step happens on GitHub. The process is [`docs/workflow.md`](docs/workflow.md),
the contract for agents is [`AGENTS.md`](AGENTS.md), and the code conventions are
[`docs/conventions.md`](docs/conventions.md).

## Building

Nothing here has to be elaborated from source: Mathlib comes from its own cache, and Foundation
and this library from the shared FormalizedFormalLogic build cache, keyed by the revision the
manifest pins. A miss compiles what is missing and is not an error.

```bash
just cache           # Mathlib's, Foundation's and this library's prebuilt artifacts
just build           # the above, then AlphaCentauri
just axiom-audit     # the axiom allowlist
just no-sorry        # sorry-freeness
just hooks           # run the CI checks before every push (needs lefthook)
just import-graph    # the module import graph, as import_graph.{png,pdf,html}
```

## Zoo

The zoo illustrates the interrelationships among the arithmetical theories, verified in Lean 4. It
is generated from the environment by [`AlphaCentauriZoo/`](./AlphaCentauriZoo) on every push to `main`; run `just zoo` to regenerate it
locally.

- A solid arrow $\mathsf{A} \leftarrow \mathsf{B}$ indicates that $\mathsf{B}$ is strictly stronger than $\mathsf{A}$; that is, $\mathsf{B}$ is stronger than $\mathsf{A}$, while $\mathsf{A}$ is not stronger than $\mathsf{B}$, in terms of provability strength.
- A dashed arrow $\mathsf{A} \dashleftarrow \mathsf{B}$ indicates that $\mathsf{B}$ is stronger than $\mathsf{A}$ in terms of provability strength.
- A double line $\mathsf{A} \xlongequal{} \mathsf{B}$ indicates that $\mathsf{A}$ and $\mathsf{B}$ are equivalent in terms of provability strength.

### Arithmetic Theory Zoo

<a href="https://formalizedformallogic.github.io/AlphaCentauri/zoo/arithmetic.png"><img alt="Arithmetic Theory Zoo" src="https://formalizedformallogic.github.io/AlphaCentauri/zoo/arithmetic.png" height="600"></a>

## Open problems

The [list of open problems](https://formalizedformallogic.github.io/AlphaCentauri/open-problems/) stated in AlphaCentauri, each declared by `open_problem` with its docstring and references. Its data is generated from the environment by [OpenProblem](https://github.com/FormalizedFormalLogic/open-problem) on every push to `main`, and the page is [`pages/open-problems/`](./pages/open-problems); run `just open-problems` to regenerate the data locally. To add a problem, open an issue from the [Open problem template](https://github.com/FormalizedFormalLogic/AlphaCentauri/issues/new?template=open-problem.yml) with its statement and a source.

## Import graph

The import graph of the modules of AlphaCentauri, regenerated on every push to `main`: [PNG](https://formalizedformallogic.github.io/AlphaCentauri/import_graph.png), [PDF](https://formalizedformallogic.github.io/AlphaCentauri/import_graph.pdf), [HTML](https://formalizedformallogic.github.io/AlphaCentauri/import_graph.html).

## Related projects

- [Foundation](https://github.com/FormalizedFormalLogic/Foundation): the library this project
  builds on and feeds back into.
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti),
  [TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap),
  [TauCetiReview](https://github.com/TauCetiProject/TauCetiReview): the AI-authored,
  human-directed Lean library whose process this project adapts.

## License

[Apache-2.0](./LICENSE)