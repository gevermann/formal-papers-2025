# Manin Triples, Bialgebras and Yang–Baxter Equation of $A_3$-Associative Algebras (`arXiv:2504.18052`)

Lean 4 formalization of Yaxi Jiang, Chuangchuang Kang, and Jiafeng Lü, *Manin triples, bialgebras and Yang-Baxter equation of $A_3$-associative algebras* (`arXiv:2504.18052`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Manin triples, bialgebras and Yang-Baxter equation of $A_3$-associative algebras*
- **Author(s)**: Yaxi Jiang, Chuangchuang Kang, Jiafeng Lü
- **Copyright**: Copyright © 2025 Yaxi Jiang, Chuangchuang Kang, Jiafeng Lü (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.18052 (`arXiv:2504.18052`); DOI: https://doi.org/10.1016/j.geomphys.2025.105686; *Journal of Geometry and Physics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Structure

All compiled definitions, propositions, lemmas, theorems, corollaries, and examples from Sections 2–4 of `A3bialgebras.tex` are formalized under standard Lean axioms inside `namespace Papers.arxiv_2504_18052`, built on top of the general, universe-polymorphic theory in `PaperLib.Algebra.A3Associative`:

- **`Papers/arxiv_2504_18052/Section2.lean`** (*Section 2.1*):
  - $A_3$-associative algebras, homomorphisms, subalgebras, associative and admissible Poisson inclusions, and Lie-admissibility under the commutator bracket.
  - Representations $(l, r, V)$, associative bimodules, adjoint representations, dual actions $(r^*, l^*, V^*)$, negated dual actions, admissible representations, and admissible (anti-flexible) $A_3$-associative algebras.
  - Collapse of left-symmetric and right-symmetric admissible $A_3$-associative algebras to associative algebras.
  - Semi-direct products $A \ltimes_{l, r} V$, matched pairs, bicrossed products, admissibility of $A \ltimes_{L, R} A$, and the concrete 2-dimensional complex example (`ComplexExample213`).
- **`Papers/arxiv_2504_18052/Section3.lean`** (*Sections 2.2 & 3*):
  - Quadratic $A_3$-associative algebras $(A, \cdot, \mathcal{B})$, equivalence of adjoint and coadjoint representations, the quadratic double $(A \ltimes_{R^*, L^*} A^*, \cdot_{\mathfrak{d}}, \mathcal{B}_{\mathfrak{d}})$, and the tensor invariance criterion $h(x)\widetilde{\mathcal{B}} = 0$.
  - Manin triples of $A_3$-associative algebras and their equivalence with matched pairs of coadjoint representations.
  - $A_3$-associative coalgebras, admissible coalgebras, duality with $A_3$-associative algebras on $A^*$, $A_3$-associative bialgebras, the three-way equivalence between Manin triples, matched pairs, and bialgebras, and the concrete 2-dimensional complex bialgebra example (`complexExample39Comul`).
- **`Papers/arxiv_2504_18052/Section4.lean`** (*Section 4*):
  - The $A_3$-associative Yang–Baxter equation $AY(r) = 0$, coboundary comultiplication $\Delta_r(x) = (\mathrm{id} \otimes L(x) - R(x) \otimes \mathrm{id})r$, exact coalgebra and bialgebra criteria for $\Delta_r$, and triangular $A_3$-associative bialgebras.
  - Relative Rota–Baxter operators, the contraction map $r^\sharp : A^* \to A$, equivalence between skew-symmetric $A_3$-AYBE solutions and coadjoint relative Rota–Baxter operators, correspondence with Connes cocycles when $r^\sharp$ is invertible, and construction of skew-symmetric $A_3$-AYBE solutions on $A \ltimes_{R^*, L^*} A^*$ from relative Rota–Baxter operators $T : A \to A$.
- **Reusable Foundation (`PaperLib/Algebra/A3Associative/`)**:
  - `Defs.lean`, `Representation.lean`, `Coalgebra.lean`, `ManinTriple.lean`, `YangBaxter.lean`, and `RotaBaxter.lean` formalize the underlying theory universe-polymorphically over commutative rings and modules, together with positive and negative separating witnesses.
