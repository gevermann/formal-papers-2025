# On Euler's Magic Matrices of Sizes $3$ and $8$

Lean 4 formalization of Peter Müller, *On Euler's magic matrices of sizes $3$ and $8$* (`arXiv:2504.16260v2`, *Acta Arithmetica* 222 (2026), 71–82).

## Scope

All compiled definitions, intermediate lemmas, propositions, and theorems of `arXiv:2504.16260v2` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (`Defs.lean`)**: Definition of an Euler's magic matrix ($M M^T = \gamma I_n$ with $\gamma \neq 0$ and main-diagonal and anti-diagonal sums of squares equal to $\gamma$) and a *proper* Euler's magic matrix (pairwise distinct entry squares), squaring entries to obtain a magic square of squares, complete classification for $n = 2$ (showing no proper $2 \times 2$ Euler's magic matrix exists), and Euler's $4 \times 4$ integer solution.
- **Section 2 (`Cayley.lean`, `Impossibility3x3.lean`)**: Orthogonal scaling reduction (`lem:ortho`), Cayley parametrization $(I - S)(I + S)^{-1}$ after row sign flips (`prop:cayley`), and complete proof of non-existence of $3 \times 3$ Euler's magic matrices over $\mathbb{R}$ (`t:3x3`), including both the direct polynomial identity $D + E = \dots$ and the symmetry reduction of Remark 2.4.
- **Sections 1 & 3 (`Octonion8x8.lean`)**: Left and right octonion multiplication matrices $L(a,b,c,d,e,f,g,h)$ and $R(p,q,r,s,t,u,v,w)$, coordinate isomorphism with `TauCeti.CayleyDickson (Quaternion R)`, the quadratic forms $A$ and $B$, the Section 3.1 obstructions ($a = h = 0$ and $a = \dots = h = 1$), the Section 3.2 naive-search integer example ($\gamma = 786656$), the Section 3.4 degree-$1$ reduction in $w$, the explicit $8 \times 8$ integer proper Euler's magic matrix (Theorem 1.3, $\gamma = 143072$), and the $4$-parameter family over $\mathbb{Q}(q,r,t,u)$ (`t:8x8`) together with its specialization recovering Theorem 1.3.
- **Sections 1 & 4 (`ImproperPerm.lean`)**: Construction of improper permutation Euler's magic matrices for all $n \ge 4$ (covering $n \ge 5$ and $n = 4$), complete existence characterization over $\mathbb{Q}$ ($n \neq 3$), and verification of the five $5 \times 5$ near-proper examples from Section 4.

## Module Mapping

| Source Reference (`euler_magic_matrices_v2.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1, `def:emm` (lines 52–107) | [`Defs.lean`](Papers/arxiv_2504_16260/Defs.lean) | `IsEulerMagicMatrix`, `IsProperMatrix`, `IsProperEulerMagicMatrix`, `IsMagicSquareOfSquares`, `entrySq_isMagicSquareOfSquares`, `isEulerMagicMatrix_two_iff`, `not_isProperEulerMagicMatrix_two`, `isProperEulerMagicMatrix_eulerFour` |
| Section 2, `lem:ortho`, `prop:cayley` (lines 236–279) | [`Cayley.lean`](Papers/arxiv_2504_16260/Cayley.lean) | `exists_sq_and_orthogonal_of_mul_transpose_self`, `cayleyTransform`, `exists_sign_diagonal_skew_cayley`, `exists_sign_diagonal_skew_cayley_rat` |
| Section 1 & 2, `t:3x3`, Remark 2.4 (lines 116–118, 281–354) | [`Impossibility3x3.lean`](Papers/arxiv_2504_16260/Impossibility3x3.lean) | `skew3`, `cayley3Num`, `polyD`, `polyE`, `polyD_add_polyE`, `no_eulerMagicMatrix_three`, `no_solution_polyD_polyE_via_symm` |
| Section 1 & 3, Theorems 1.3 & `t:8x8` (lines 138–225, 372–536) | [`Octonion8x8.lean`](Papers/arxiv_2504_16260/Octonion8x8.lean) | `octLeft`, `octRight`, `octFromVec_mulVec_octLeft`, `octFromVec_mulVec_octRight`, `formA`, `formB`, `isProperEulerMagicMatrix_naiveSearchExample`, `exampleEightMatrix`, `isProperEulerMagicMatrix_exampleEight`, `paramEightMatrix`, `isProperEulerMagicMatrix_paramEight` |
| Section 1 & 4, `n=5` (lines 119–122, 549–640) | [`ImproperPerm.lean`](Papers/arxiv_2504_16260/ImproperPerm.lean) | `eulerPermEven`, `eulerPermOdd`, `isEulerMagicMatrix_eulerPerm_of_four_le`, `exists_eulerMagicMatrix_rat_iff`, `nearProperFiveMatrices_valid` |

## Source & Attribution

- **Title**: *On Euler's magic matrices of sizes $3$ and $8$*
- **Author**: Peter Müller
- **Copyright**: Copyright © 2025 Peter Müller (retained under CC BY 4.0).
- **Source & Version**: [`arXiv:2504.16260v2`](https://arxiv.org/abs/2504.16260) (published in *Acta Arithmetica* 222 (2026), 71–82; DOI: [10.4064/aa250422-2-8](https://doi.org/10.4064/aa250422-2-8)).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Summary](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, as set forth in Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2504.16260.lean`, `Papers/arxiv-2504.16260/*.lean`, and `README.md`) is an AI-generated adaptation translated from the source article listed above.
- **Non-Endorsement Notice**: Neither the original author (Peter Müller) nor the publisher endorses this formalization or its creators.
