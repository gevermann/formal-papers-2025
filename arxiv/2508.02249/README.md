# Formalization of `arXiv:2508.02249v4`

Lean 4 formalization of Stefan Kuhlmann and Robert Weismantel,
*A Threshold Number for the Shortest Vector Problem in the Infinity Norm*
(`arXiv:2508.02249v4`; compiled source `shortest_vector.tex`).

## Scope & Verification

Every definition, lemma, proposition, theorem, corollary, and algorithm in the compiled source
`shortest_vector.tex` (`arXiv:2508.02249v4`) is formalized in
`namespace Papers.arxiv_2508_02249` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms and no open conjectures.

## Formalization Notes

None.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2508_02249.lean` | Top-level re-export of all paper modules |
| `Papers/arxiv_2508_02249/Defs.lean` | $\Delta$-modular, row $\Delta$-modular, and totally $\Delta$-modular matrices; Camion bases; integer $\ell_\infty$ norm; threshold functions $f(\Delta)$ and $\overline{f}(\Delta)$; $\Delta_I$; $\gcd(A)$; vector support, standard-form ILP optimality, and algorithm result types |
| `Papers/arxiv_2508_02249/SubdeterminantsAndGroup.lean` | Submatrix and single-entry determinant identities for $A B^{-1}$ and the $[-1, 1]^{m \times n}$ bound (Lemma `\label{lemma_submatrix_determinants}`) |
| `Papers/arxiv_2508_02249/CamionBasis.lean` | Basis sets $\mathcal{B}$ and $\mathcal{B}_\Delta$, general position, dual basic vectors $y^I$, Bland–Cho extreme-point Camion basis criterion (Proposition `\label{prop_bland_cho}`), Camion basis existence, and the $\Delta$-modular Camion property (Lemma `\label{lemma_camion_property}`) |
| `Papers/arxiv_2508_02249/ThresholdTheorem.lean` | Lattice quotient correspondence, Camion-bound pigeonhole upper bound, directed-incidence lower-bound construction, Theorem `\label{thm_shortest_vector}` ($f(\Delta) = \Delta - 1$), and Minkowski-style symmetric convex body $\mathcal{Q}$ corollary |
| `Papers/arxiv_2508_02249/OrthogonalAndSparsity.lean` | Complementary subdeterminant identity for orthogonal lattices (Lemma `\label{lemma_orthogonal_lattices}`), HNF orthogonal basis construction, and the totally $\Delta$-modular sparsity lower bound (Proposition `\label{prop_lower_bound_sparsity}`) |
| `Papers/arxiv_2508_02249/PolyhedralResults.lean` | Subspace-to-full-rank reduction $\overline{f}(\Delta) = \Delta - 1$ (Lemma `\label{lemma_subspaces_to_fullrank}`), integer-hull vertex face-dimension bound (Theorem `\label{thm_vertices_integer_hull}`), and optimal ILP support bound $m + \Delta - 1$ (Theorem `\label{thm_support_bound}`) |
| `Papers/arxiv_2508_02249/AlgorithmPivot.lean` | Rational tableau matrix $C = W_N W_I^{-1}$, row-expansion coefficients, row-negation invariance, swap determinant identities, pivot rules, denominator integrality, and Fukuda–Musitelli sum formulas |
| `Papers/arxiv_2508_02249/Algorithm.lean` | Iterative $\ell_\infty$-SVP procedure (Algorithm `\label{algorithm_main}`) and Theorem `\label{thm_svp_algorithm}` (correctness, at most $\Delta(\Delta(m - n)n + 2)$ iterations, and at most $10 m^2 n^2 \Delta^2$ arithmetic operations) |

## Source-to-Lean Correspondence

| Compiled Source Item (`shortest_vector.tex`) | Lean Declaration(s) in `Papers.arxiv_2508_02249` |
| :--- | :--- |
| Definition `\label{def_delta}` (L98–101) | `IsDeltaModular`, `IsRowDeltaModular`, `IsTotallyDeltaModular`, `IsDeltaModular.mul_unimodular` |
| Equation `\eqref{supremum}` (L108–111) | `svThresholdSet`, `svThreshold` |
| Theorem `\label{thm_shortest_vector}` & $\mathcal{Q}$ (L113–120, L350–447) | `thm_shortest_vector`, `exists_short_vector_of_isDeltaModular`, `exists_deltaModular_no_short_vector`, `svThreshold_mem_svThresholdSet`, `exists_short_vector_of_gt_svThreshold`, `exists_nonzero_int_in_symmetric_body`, `nondegenerate_svp_witness` |
| Theorem `\label{thm_svp_algorithm}` (L124–128, L665–764) | `thm_svp_algorithm`, `exists_short_vector_or_large_det`, `svpAlgorithm_shortVector_of_isDeltaModular`, `nondegenerate_algorithm_witness` |
| Definition `\label{def_camionbasis}` (L134–140) | `IsCamionBasis`, `exists_camionBasis_of_fullColRank` |
| Proposition `\label{prop_bland_cho}` (L160–166) | `prop_bland_cho`, `fullRankBasisSet`, `InGeneralPosition`, `dualBasisVec`, `exists_inGeneralPosition` |
| Theorem `\label{thm_vertices_integer_hull}` (L175–178, L491–497) | `thm_vertices_integer_hull`, `nondegenerate_polyhedral_witness` |
| Theorem `\label{thm_support_bound}` (L198–205, L516–524) | `thm_support_bound`, `exists_extremePoint_of_nonneg_halfspacePolyhedron`, `nondegenerate_polyhedral_witness` |
| Proposition `\label{prop_lower_bound_sparsity}` (L210–217, L527–558) | `prop_lower_bound_sparsity`, `sparsityLowerMatrix`, `sparsityLowerRhs`, `sparsityLowerMatrix_isTotallyDeltaModular`, `sparsityLowerMatrix_unique_nonneg_int_sol` |
| Lemma `\label{lemma_submatrix_determinants}` (L236–252) | `lemma_submatrix_determinants`, `abs_entry_mul_inv_le_one`, `det_submatrix_mul_inv_eq_div`, `abs_det_updateRows_mul_inv` |
| Lemma `\label{lemma_camion_property}` (L284–348) | `lemma_camion_property`, `deltaBasisSet`, `exists_camion_delta_submatrix` |
| Lemma `\label{lemma_subspaces_to_fullrank}` (L469–488) | `lemma_subspaces_to_fullrank`, `subspaceMaxDet`, `subspaceSvThresholdSet`, `subspaceSvThreshold` |
| Lemma `\label{lemma_orthogonal_lattices}` (L505–512) | `lemma_orthogonal_lattices`, `lemma_orthogonal_lattices_nat`, `exists_orthogonal_lattice_basis` |
| Algorithm `\label{algorithm_main}` (L607–663) | `svpAlgorithm`, `SvpAlgorithmOutput`, `SvpAlgorithmResult`, `tableauMatrix`, `rowCoeff`, `flipNegCols`, `tableauTotalSum_pivot_sub`, `tableauColSum_pivot_newCol` |

## Source & Attribution

- **Title**: *A Threshold Number for the Shortest Vector Problem in the Infinity Norm*
- **Author(s)**: Stefan Kuhlmann, Robert Weismantel
- **Copyright**: Copyright © 2025 Stefan Kuhlmann, Robert Weismantel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02249 (`arXiv:2508.02249v4`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
