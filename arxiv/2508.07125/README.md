# Block Encoding the 3D Heterogeneous Poisson Equation with Application to Fracture Flow

Lean 4 (`v4.36.0`) formalization of the mathematical results in *"Block encoding the 3D
heterogeneous Poisson equation with application to fracture flow"* (`arXiv:2508.07125`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero
custom axioms, and zero megatheorem axioms. All paper declarations reside in
`namespace Papers.arxiv_2508_07125` and are re-exported by
[`Papers/arxiv_2508_07125.lean`](Papers/arxiv_2508_07125/).

## Source & Attribution

- **Title**: *Block encoding the 3D heterogeneous Poisson equation with application to fracture flow*
- **Author(s)**: Austin Pechan, John Golden, Daniel O'Malley
- **Copyright**: Copyright © 2025 Austin Pechan, John Golden, Daniel O'Malley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07125 (`arXiv:2508.07125`); DOI: https://doi.org/10.1103/mx5c-8vqk
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Used

- **`Mathlib`**: `Matrix.Norms.L2Operator` (`Mathlib.Analysis.CStarAlgebra.Matrix`), Gershgorin
  circle theorem (`Mathlib.LinearAlgebra.Matrix.Gershgorin`), real spectral theorem and positive
  definiteness (`Mathlib.LinearAlgebra.Matrix.Spectrum`, `Mathlib.LinearAlgebra.Matrix.PosDef`),
  real trigonometry and inverse trigonometric functions, `Asymptotics.IsBigO`, and `Nat.clog`.
- **`TauCeti`**: `TauCeti.conditionNumber` (`TauCeti.Analysis.Normed.Ring.StableSequence`),
  `Matrix.norm_apply_le_l2_opNorm` and `Matrix.l2_opNorm_one_le`
  (`TauCeti.Analysis.Matrix.L2OpNorm`).
- **`CslibFrontier`**: quantum circuit model `Cslib.Quantum.Circuit`, `PlacedGate`,
  `Gate.hadamard`, `Gate.not`, `Qubits`, `ket`, and `pauliZ`
  (`CslibFrontier.Computability.Circuit.Quantum.Basic`,
  `CslibFrontier.Foundations.Quantum.Measurement`, `CslibFrontier.Foundations.Quantum.Pauli`).

## Module Overview

| Module | Paper Sections | Key Contents |
| :--- | :--- | :--- |
| [`PoissonGrid.lean`](Papers/arxiv_2508_07125/PoissonGrid.lean) | Sec. 3, Sec. 4 | 3D grid bijection `gridEquiv`, heterogeneous Poisson matrix `G` and rescaled `G'`, 7-point sparsity, Gershgorin bound `‖G‖ ≤ 12 k_max n² / L²`, `‖G'‖ ≤ 1`, distinct-entry bound `D ≤ F¹² + F² = O(F¹²)` |
| [`PoissonPoincare.lean`](Papers/arxiv_2508_07125/PoissonPoincare.lean) | Sec. 5, App. A | 1D/3D discrete Poincaré inequality, positive definiteness of `G`, inverse norm bound `‖G⁻¹‖ ≤ L² / (3 k_min) = O(1)`, rescaled scaling `‖(G')⁻¹‖ ≤ 4 (k_max / k_min) n² = O(N^{2/3})` |
| [`BlockEncodingPrecond.lean`](Papers/arxiv_2508_07125/BlockEncodingPrecond.lean) | Sec. 4, Sec. 5.1, App. D | Unitary `BlockEncoding` structure, `‖A‖ ≤ α`, separate composition `BlockEncoding.mul`, effective condition number, preconditioning no-go theorem (including SVA), normalized QLS solution state invariance |
| [`PoissonOracles.lean`](Papers/arxiv_2508_07125/PoissonOracles.lean) | Sec. 4, App. E.1–E.3 | 4-section partition `SectionInd`, padding relations, relabeled bound `4 ≤ D' ≤ 4 D^{init}`, oracles `O_t`, `O_c`, 7-point stencil bijection, 5-gate `(del, in-range)` circuit `O_rg`, Hermitian data rotation `R_X(2 arccos x) · Z`, Walsh–Hadamard transform |
| [`PoissonBlockEncoding.lean`](Papers/arxiv_2508_07125/PoissonBlockEncoding.lean) | Sec. 4, App. E.4 | Symmetric Hermitian unitary block encoding `U_{G'}` of `G'` (factor `2D`) and `G` (factor `2D · a_max · n²`), uniform 3D Laplacian specialization (factor `8`), gate complexity `O(log₂ N + D' log₂ D')`, end-to-end QLS runtime `O(N^{2/3} polylog N · log(1/ε))` |
| [`Laplacian2D.lean`](Papers/arxiv_2508_07125/Laplacian2D.lean) | App. C | 2D discrete Dirichlet Laplacian diagonalization via 2D DST-I and exact normalization `‖Δ⁻¹‖ = 1` |
| [`InfoExtraction.lean`](Papers/arxiv_2508_07125/InfoExtraction.lean) | Sec. 6 | Resolution-doubling extraction circuit `refinedExtractionCircuit` preparing `|φ^{(2n)}⟩` with exactly 3 added qubits and 3 added Hadamard gates |
| [`NonVacuity.lean`](Papers/arxiv_2508_07125/NonVacuity.lean) | All sections | Concrete intended-domain joint-hypothesis witnesses (heterogeneous `2 × 2 × 2` fracture grid, `2 × 2` preconditioning no-go witness, `n = 2` 2D Laplacian, `ℓ = 2` cell extraction) |

## Theorem-to-Source Mapping

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2508_07125.*`) | Statement Summary |
| :--- | :--- | :--- |
| Sec. 3, `eq:vec-encoding` (L184) | `gridEquiv`, `gridEquiv_apply_val` | Bijection `Fin n × Fin n × Fin n ≃ Fin (n ^ 3)` via `k + j·n + i·n²` |
| Sec. 3, `eq:pde-discrete-3d`, `eq:G-def` (L188–203) | `poissonMatrix`, `poissonMatrix_isHermitian`, `poissonMatrix_mulVec_interior`, `poissonMatrix_row_sparsity_le_seven` | Hermitian 7-sparse 3D finite-volume Poisson operator matching the 7-point stencil |
| Sec. 4, `eq:block_encoding_structure` (L239–244) | `BlockEncoding`, `BlockEncoding.norm_le_alpha`, `BlockEncoding.real_norm_le_alpha` | Unitary block encoding of `A` with factor `α` forces `‖A‖ ≤ α` |
| Sec. 4, `eq:||G||_bound`, `eq:bound_on_G'_norm` (L255–263) | `poissonMatrix_l2_opNorm_le`, `normalizedPoissonMatrix_l2_opNorm_le_one`, `normalizedPoissonMatrix_entry_abs_le_one` | `‖G‖ ≤ 12 k_max n² / L²`, `‖G'‖ ≤ 1`, and `|G'_{ab}| ≤ 1` |
| Sec. 4, `eq:def-laplacian` (L268–275) | `laplacian3D`, `poissonMatrix_unit_eq_laplacian3D` | Unit permeability with `Δx = 1` recovers the 3D discrete Dirichlet Laplacian |
| Sec. 4, `eq:distinct_elements_vs_F` (L293–299) | `distinct_nonzero_entries_le`, `distinct_nonzero_entries_normalized_le`, `distinct_nonzero_entries_isBigO` | `D ≤ F¹² + F²` and `D(F) = O(F¹²)` |
| Sec. 5 & App. A (L307–308, L491–520) | `discrete_poincare_3d`, `poissonMatrix_posDef`, `poissonMatrix_inv_l2_opNorm_le_of_poincare`, `poissonMatrix_inv_l2_opNorm_le`, `normalizedPoissonMatrix_inv_l2_opNorm_le` | Unconditional 3D discrete Poincaré bound `‖G⁻¹‖ ≤ L² / (3 k_min)` and `‖(G')⁻¹‖ ≤ 4 (k_max / k_min) n²` |
| Sec. 5.1, `eq:submult_2norm_bound` (L317–350) | `BlockEncoding.mul`, `inv_mul_inv_norm_ge_div`, `separate_blockEncoding_precond_no_improvement`, `BlockEncoding.precond_effConditionNumber_ge`, `sva_separate_blockEncoding_no_improvement` | Separately block-encoding `M` and `A` (even with SVA) never reduces effective condition number below `K(A)` |
| Sec. 6 (L444–477) | `refinedExtractionCircuit`, `refinedExtractionCircuit_run`, `refinedExtractionCircuit_inner`, `refinedExtractionCircuit_gate_overhead` | Resolution-doubling extraction circuit prepares `|φ^{(2n)}⟩` with `+3` qubits and `+3` Hadamard gates |
| App. C, `eq:Laplacian_eigenvalues` (L551–564) | `rescaledLaplacian2D`, `rescaledLaplacian2D_diagonalization`, `rescaledLaplacian2D_inv_l2_opNorm` | 2D DST-I diagonalization and exact `‖Δ⁻¹‖ = 1` |
| App. D (L566–573) | `normalizedSolutionState_rescale`, `normalizedSolutionState_precond`, `log_inv_eps_le_of_poly_bound` | Normalized QLS solution state invariance and `log(1/ε) = O(log N)` under polynomial accuracy |
| App. E.1–E.3 (L587–720) | `padding_relations`, `relabeled_distinct_bounds`, `transpositionPerm_eq_three_ccnot`, `inRange_row_col_bijection`, `fiveGateOorPerm_from_zero`, `fiveGateOorPerm_bijective` | Padding identities, `4 ≤ D' ≤ 4 D^{init}`, 3-CCNOT `O_t`, 7-point stencil bijection, and zero-double-flip 5-gate `O_rg` |
| App. E.4, `fig:GW_flow` (L721–747) | `symmetricBEUnitary_isHermitian`, `poissonBlockEncoding`, `poissonBlockEncodingUnnormalized`, `laplacian3DBlockEncoding`, `blockEncoding_gate_complexity_relabeled`, `qls_runtime_polylog_bound` | Symmetric Hermitian unitary block encoding of `G'` (factor `2D`), `G`, and `Δ` (factor `8`), gate complexity `O(log₂ N + D' log₂ D')`, and QLS runtime `O(N^{2/3} polylog N · log(1/ε))` |

## Modeling Conventions

* **Homogeneous Dirichlet boundary conditions**: The 3D heterogeneous Poisson matrix `G` is
  assembled with homogeneous Dirichlet boundary conditions on the six exterior faces of the
  `n × n × n` cubic domain (ghost cell values `0` with face permeability `k(p)`). This preserves
  exact Hermiticity (`main.tex:203`), matches the uniform 3D discrete Laplacian (`eq:def-laplacian`)
  and 2D Dirichlet Laplacian (`eq:Laplacian_eigenvalues`), and yields an explicit unconditional 3D
  discrete Poincaré constant `C = L / √3` independent of `N`.
* **Separate ancilla registers for `U_M U_A`**: In `BlockEncoding.mul` (`Section 5.1`,
  `main.tex:327`), composing separate block encodings `U_M` and `U_A` uses disjoint ancilla
  registers `AncM × AncA` so that the upper-left `(ancM0, ancA0)` block equals `(α_M α_A)⁻¹ • (M A)`
  without cross-talk from non-flag ancilla blocks.
* **Value-class check in `O_rg`**: Following `main.tex:595-598` and `main.tex:747`, the
  heterogeneous out-of-range oracle `poissonOor` rejects `(d, m)` whenever geometric conditions 1–4
  fail, `d^{val}` is a padding slot, or `G'_{i(d,m), j(d,m)} ≠ G'_d`. Both the pure-geometric
  5-gate circuit (`fiveGateOorPerm_from_zero`, plus `laplacian3DBlockEncoding` for the uniform
  Laplacian) and the full heterogeneous block encoding (`poissonBlockEncoding`) are formalized.
