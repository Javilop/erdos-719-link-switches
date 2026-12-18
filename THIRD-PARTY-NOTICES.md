# Sources

This repository uses the Python standard library. The article cites the formulation of Erdős and Sauer and the packing and covering conjecture of Aharoni and Zerbib.

C. Davis and contributors provide the following antecedents.

- [A link reduction and necessary conditions for Erdős–Sauer](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md) gives the underlying lifting argument.
- [Single-spine triangles](https://itsdavis.com/solved-conjectures/results/tuza-single-spine-triangles/proof/) gives the graph triangle case with at most one high-multiplicity edge per triangle, including a quantitative statement.
- [Multiplicity bounds](https://github.com/1337isnot1337/solved-conjectures/blob/f52a94a8521f3c746e514e5f06e9d9279bb65230/docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) gives other sufficient conditions on simplex face degrees.

The [article](paper.pdf) details the hypotheses used here. The [license for text and data](LICENSE-DATA) and [code license](LICENSE) apply to the respective original materials.

The general definitions, decomposition lemmas and build scripts reuse the author’s [previous Lean project](https://github.com/Javilop/erdos-719-twenty-three/tree/1cdd2979f1fab9fd198f8cba680d5607010e5f8e) under MIT. The Link modules prove the results of this supplement. The original parts are MIT-licensed. The five definitions in [Statement.lean](formal/Statement.lean) come from Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean) under the [Apache License 2.0](formal/LICENSE-Formal-Conjectures.txt). The proof imports, namespacing and surrounding declarations were adapted to this project. The upstream definitions themselves are compared verbatim. Lean, Mathlib and their dependencies retain their respective licenses.
