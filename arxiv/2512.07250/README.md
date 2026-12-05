# Non-Hermitian Bose-Hubbard-Like Quantum Models (`arXiv:2512.07250`)

Lean 4 formalization of **Miloslav Znojil**, *"Non-Hermitian Bose-Hubbard-like quantum models"*,
`arXiv:2512.07250v1` (*Journal of Physics: Conference Series* **3152** (2025) 012023).

## Source & Attribution

- **Source paper:** Miloslav Znojil, *"Non-Hermitian Bose-Hubbard-like quantum models"*,
  *J. Phys.: Conf. Ser.* **3152** (2025) 012023,
  [https://arxiv.org/abs/2512.07250](https://arxiv.org/abs/2512.07250) (`v1`),
  DOI: [https://doi.org/10.1088/1742-6596/3152/1/012023](https://doi.org/10.1088/1742-6596/3152/1/012023).
- **Copyright & License:** Original paper Copyright (c) 2025 Miloslav Znojil, licensed under the
  Creative Commons Attribution 4.0 International License (`CC-BY-4.0`,
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/);
  full legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  and provided without warranties of any kind.
- **Adaptation & Non-Endorsement Notice:** Adapted (AI-generated Lean 4 formalization) from the
  source paper above. Modifications: all definitions, equations, models, examples, and proofs have
  been translated into formal Lean 4 / Mathlib declarations, together with machine-checked repairs
  and counterexamples for two minor algebraic misprints noted below; no endorsement by the original
  author is implied.

## Module Map

The umbrella module `Papers/arxiv_2512_07250.lean` (namespace `Papers.arxiv_2512_07250`) re-exports
six focused submodules covering Sections 1–6 and Lemma 1 of the paper:

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2512_07250/BoseHubbardModels.lean` | Sections 1–2 (Eqs. (1)–(5)) | Canonical bosonic ladder operators `bosonAnnihilate`, `bosonCreate`, `boson_commutator_eq_one`; two-mode Fock representation `twoModeBoseHubbard_eq_boseHubbardMatrix`; analytically continued `ubhMatrix` and `ubhFreeMatrix`; complex symmetry (`boseHubbardMatrix_transpose`), non-Hermiticity (`ubhFreeMatrix_not_isHermitian`), PT symmetry (`ubhMatrix_pt_symmetric`), closed-system inner-product metric operators `Θ` (`eigenvalue_im_eq_zero_of_posDef_metric`, `spectrum_im_eq_zero_of_posDef_metric`, `not_exists_posDef_metric_of_jordan_chain`, `ubh2Metric_posDef_and_intertwining`, `ubh2_exists_posDef_metric_iff`); explicit `K = 2, 3, 5` models (`ubh2`, `ubh3`, `ubh5`, `nonBh5`), exact characteristic polynomials (`charpoly_ubh2`, `charpoly_ubh3`, `charpoly_ubh5`, `charpoly_nonBh5`, `charpoly_nonBh5_ne_ubh5`), complex spectra (`spectrum_ubh2`, `spectrum_ubh3`, `spectrum_ubh5`), and maximal-order exceptional-point nilpotency/non-diagonalizability (`ubh2_ep_nilpotent`, `ubh2_ep_not_diagonalizable`, `ubh3_ep_nilpotent`, `ubh5_ep_nilpotent`, `nonBh5_ep_nilpotent`). |
| `Papers/arxiv_2512_07250/ContinuedFractions.lean` | Section 3 (Eqs. (6)–(16)) | General `N × N` tridiagonal matrices and backward scalar continued-fraction denominators/values `cfDenom`, `cfValue`; Schur-complement resolvent identity `greensFunction_zero_zero_eq_cfValue`; determinant factorization `det_tridiag_sub_scalar` and secular equation `secular_iff_cfDenom_zero`; stationary fixed-point step specialization `cfStationaryStep_inv_sqrt_two`; quadratic fixed points `cfFixedPlus`, `cfFixedMinus`, asymptotic expansion `cfFixed_sq_div_two_delta`, attractor/repeller stability `cfFixedMinus_attracting_and_cfFixedPlus_repelling`, and iterative convergence `tendsto_iterate_cfStep`. |
| `Papers/arxiv_2512_07250/SingularValues.lean` | Section 4 (Eqs. (17)–(24)) | Partitioned Hermitized operator `hermitizedMatrix`, Hermiticity `hermitizedMatrix_isHermitian`, squared block-Gram identity `hermitizedMatrix_sq`, eigenvector correspondence `hermitizedMatrix_eigenvector_sq`; Pushnitski–Štampach permutation `interleavingPermMatrix`, unitarity `interleavingPermMatrix_unitary`, sparse `2 × 2` blocks `hermitizedBlockA`/`B`/`C`, adjoint identity `hermitizedBlockC_eq_conjTranspose_B`, intertwining `hermitizedMatrix_mul_interleavingPermMatrix` (`H̃ 𝕍 = 𝕍 ℍ`), and isospectrality `charpoly_and_secular_hermitizedBlockTridiag`; `K = 2` diagonalizations `ubh2_diagonalization` and `ubh2_conjTranspose_mul_self_unitary_diag`; `K = 4, 6` models `ubh4`, `ubh6`, spectra `spectrum_ubh4`, `spectrum_ubh6`, maximal-order EPs `ubh4_ep_nilpotent`, `ubh6_ep_nilpotent`, Gram matrix `ubh4_conjTranspose_mul_self`, factored characteristic polynomial `charpoly_ubh4_conjTranspose_mul_self`, and squared singular values `ubh4SingularValueSq_mem_spectrum`. |
| `Papers/arxiv_2512_07250/MatrixContinuedFractions.lean` | Section 5.1 (Eqs. (25)–(28)) | Block-flattened `N × N` block-tridiagonal operators `blockFlatten` and `blockTridiag`; upward and downward `μ × μ` matrix continued-fraction recurrences `mcfUpward` and `mcfDownward`; finite block-LU / Schur-complement Green's function theorem `blockGreensFunction_zero_zero_eq_mcfUpward`, determinant product formula `det_blockFlatten_blockTridiag_sub_scalar`, and secular equation `secular_blockTridiag_iff`. |
| `Papers/arxiv_2512_07250/DoublyInfiniteModels.lean` | Section 5.2 (Eqs. (29)–(32), Lemma 1) & Section 6 | Bi-truncated `(L + 1 + R) × (L + 1 + R)` block-tridiagonal matrices `biTruncatedBlockTridiag`, central resolvent identity `biTruncated_greensFunction_formula`, `ℤ`-indexed doubly-infinite operator equations `doublyInfinite_resolvent_zero_eq` and `doublyInfinite_resolvent_exists`, Lemma 1 (`doublyInfinite_greensFunction_det`: `F_0(z) = (A_0 - z - C_0 F_{-1}(z) B_{-1} - B_0 F_1(z) C_1)⁻¹` and determinant identity `G(z) = det F_0(z)`), and concrete Hermitized bidirectional two-site specialization `hermitizedTwoSiteBidirectional_greensFunction`. |
| `Papers/arxiv_2512_07250/Counterexamples.lean` | Sections 3.2 & 4.3 formula repairs | Machine-checked `¬ (...)` counterexamples on the shared carriers (`ubh4_printed_minus_branch_not_mem_spectrum_at_one`, `counterexample_ubh4_singularValueSq_uncorrelated_sign`, `counterexample_cfFixedPlus_linear_coeff`, `counterexample_cfFixedMinus_linear_coeff`) together with the uniform quadratic remainder estimate `cfFixed_sq_div_two_quadratic_remainder`. |

## Formalization Notes

### Operator Carriers and Infinite-Dimensional Truncation Limits

Finite-dimensional Bose–Hubbard Hamiltonians on fixed-`N`-particle two-mode Fock sectors are
represented directly as `Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ` over `ℂ`, built both explicitly from
matrix entries (`boseHubbardMatrix`) and operator-theoretically from truncated single-mode bosonic
creation/annihilation operators (`bosonCreate`, `bosonAnnihilate`,
`twoModeBoseHubbard_eq_boseHubbardMatrix`). Closed-system inner-product metrics `Θ` are represented
via Mathlib's `Matrix.PosDef` predicate (`eigenvalue_im_eq_zero_of_posDef_metric`,
`ubh2_exists_posDef_metric_iff`). For finite block-tridiagonal models (Section 5.1), the upward
and downward matrix continued-fraction recurrences, Schur-complement Green's function, determinant
factorization, and secular equation (`blockGreensFunction_zero_zero_eq_mcfUpward`,
`det_blockFlatten_blockTridiag_sub_scalar`, `secular_blockTridiag_iff`) are proved for arbitrary
block size over an arbitrary field. For doubly-infinite (`ℤ`-indexed, Section 5.2 / Lemma 1)
block-tridiagonal models, both finite bi-truncation theorems (`biTruncated_greensFunction_formula`)
and exact `ℤ`-indexed three-term operator-equation Green's function theorems
(`doublyInfinite_resolvent_zero_eq`, `doublyInfinite_resolvent_exists`,
`doublyInfinite_greensFunction_det`) are proved using only standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### Section 4.3 Squared Singular Values of the Four-State Model

In Section 4.3 (unnumbered display following the `4 × 4` Gram matrix `𝕏(t) = X†(t) X(t)` after
Eq. (23)), the four eigenvalues of `𝕏(t)` (the squared singular values of `X(t) = ubh4 t`, Eq. (22))
are printed with an uncorrelated sign inside the radical:
`σ_{±,±}(t) = 5 + 5 t^2 ± 2 t ± 4 √(1 - t - t^3 + t^4)`.
Writing fixed `- t - t^3` under the square root instead of correlating that sign with `± 2 t` is a
minor typographical slip: at `t = 1`, both `- 2 t` branches evaluate to `8`, whereas
`det(8 I - 𝕏(1)) = -1024 ≠ 0` and the true eigenvalues of `𝕏(1)` are `{0, 12, 12, 16}`. In
`Counterexamples.lean`, `ubh4_printed_minus_branch_not_mem_spectrum_at_one` and
`counterexample_ubh4_singularValueSq_uncorrelated_sign` refute the uncorrelated formula on the
shared carrier `(ubh4 t)ᴴ * ubh4 t`. In `SingularValues.lean`,
`charpoly_ubh4_conjTranspose_mul_self` establishes the exact characteristic polynomial factorization
into two quadratics with correlated signs `5 + 5 t^2 + 2 s₁ t` and `1 - s₁ t - s₁ t^3 + t^4`
(`s₁ ∈ {+1, -1}`), and `ubh4SingularValueSq_mem_spectrum` proves that every branch of the repaired
formula `ubh4SingularValueSq t s₁ s₂ = 5 + 5 t^2 + 2 s₁ t + 4 s₂ √(1 - s₁ t - s₁ t^3 + t^4)` has a
nonnegative radicand and lies in `spectrum ℂ ((ubh4 t)ᴴ * ubh4 t)` for all `t : ℝ`.

### Section 3.2 Asymptotic Multiplier Slope Near the Fixed-Point Singularity

In Section 3.2 (discussion immediately following Eq. (15), `f_{FP}^{(±)} = β ± √(β^2 - 2)`), under
the parametrization `β = √2 (1 + δ^2)` near the critical point `β = √2`, the squared fixed-point
ratio is printed as `[f_{FP}^{(±)}]^2 / 2 = 1 ± √2 |δ| + O(δ^2)`. Because
`β^2 - 2 = 2 (1 + δ^2)^2 - 2 = 4 δ^2 (1 + δ^2 / 2)` contributes `√(β^2 - 2) = 2 |δ| √(1 + δ^2 / 2)`,
squaring `f_{FP}^{(±)} = β ± √(β^2 - 2)` with `β = √2 (1 + δ^2)` and dividing by `2` gives exact
linear coefficient `± 2 √2 |δ|` rather than `± √2 |δ|` (`cfFixed_sq_div_two_delta` in
`ContinuedFractions.lean`). In `Counterexamples.lean`, `counterexample_cfFixedPlus_linear_coeff`
and `counterexample_cfFixedMinus_linear_coeff` prove that no uniform `O(δ^2)` bound can hold with
slope `± √2` on `[-1, 1]`, while `cfFixed_sq_div_two_quadratic_remainder` proves the sharp uniform
quadratic remainder bound `|(cfFixed^{(±)} β)^2 / 2 - (1 ± 2 √2 |δ|)| ≤ 11 δ^2` for all
`δ ∈ [-1, 1]`.
