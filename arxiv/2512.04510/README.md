# Optimal Scaling Quantum Interior Point Method for Linear Optimization (`arXiv:2512.04510`)

Lean 4 (`v4.36.0`) formalization of Mohammadhossein Mohammadisiahroudi, Zeguan Wu, Pouya Sampourmahani, Jun-Kai You, and Tamás Terlaky, *"Optimal Scaling Quantum Interior Point Method for Linear Optimization"* (`arXiv:2512.04510`, DOI `10.1109/QCE65121.2025.00044.`).

## Source & Attribution

- **Title**: *Optimal Scaling Quantum Interior Point Method for Linear Optimization*
- **Author(s)**: Mohammadhossein Mohammadisiahroudi, Zeguan Wu, Pouya Sampourmahani, Jun-Kai You, Tamás Terlaky
- **Copyright**: \copyright 2025 IEEE. Personal use of this material is permitted. Permission from IEEE must be obtained for all other uses, in any
- **Source**: https://arxiv.org/abs/2512.04510 (`arXiv:2512.04510`); DOI: https://doi.org/10.1109/QCE65121.2025.00044.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes all sound definitions, lemmas, and theorems of `arXiv:2512.04510` unconditionally under standard Lean axioms, and provides an unconditional quantum query lower bound refuting **Lemma 3, bullet 2** (`lem: block1`, `main.tex:685`) under all standing and local hypotheses of the paper. Because **Theorem 5** (`main.tex:697-701`) and **Theorem 7** (`theorem: main`, `main.tex:786-795`) rely essentially on the refuted polylogarithmic QRAM state-preparation claim for the Newton residual `|r⟩`, those two downstream theorems are not formalized.

## Refuted Key Results

- **Lemma 3, bullet 2** (`lem: block1`, `main.tex:685`, `arXiv:2512.04510`) — disproved under all standing and local hypotheses (standard Lean axioms) by `Papers.arxiv_2512_04510.lemma_block1_bullet2_lower_bound` (proving `((1 - 2 ε) / 4) √K ≤ T`, i.e., `T = Ω(√n)` for `ε < 1/2`, on dense `±1` integer LP instances of size `(2, 8K + 2)`) and `Papers.arxiv_2512_04510.lemma_block1_bullet2_refuted_no_polylog` (ruling out any `C (log(n / ε))^d` QRAM query bound at `ε = 1/4`), paired with the standing-hypothesis non-vacuity witness `Papers.arxiv_2512_04510.hardLP_standing_hyps_nonvacuity` (`K = 1`, `m = 2`, `n = 10`, full-row-rank `±1` integer `A`, strictly primal/dual feasible, nonempty `𝒫𝒟*`, `δ(s₀, 1) < 1/2`, nonzero residual `r = (-1, 0)`).

Downstream results not formalized (depend on refuted Lemma 3, bullet 2): end-to-end QRAM norm estimation of `p^k` and `r^k` without classically forming `r^k` in Lemma 3, bullet 4 (`main.tex:687`; the block-encoding norm-estimation reduction given `|v⟩` is proved in `Papers.arxiv_2512_04510.blockEncoding_norm_estimate`), Theorem 5 (`main.tex:697-701`), Theorem 7 (`theorem: main`, `main.tex:786-795`).

## Formalization Notes

During formalization of `arXiv:2512.04510`, several statements in `main.tex` were verified to require clarification or counterexample-backed adjustment under the paper's standing hypotheses:

1. **QRAM preparation of the Newton residual state `|r⟩` (`lem: block1`, `main.tex:685`, `arXiv:2512.04510`):**
   - The paper's claimed reduction in classical complexity from `O(n^{2.5} L)` to `O(n^2 L)` relies on avoiding classical computation of `r^k = σ - M z^k` (`main.tex:402, 467, 475, 680`) and instead preparing `|r⟩` in `O(polylog(n / ε))` QRAM queries (`main.tex:685`).
   - Using an explicit family of `2 × (8K + 2)` fully dense `±1` integer LPs (`Papers.arxiv_2512_04510.hardLP`, with standing-hypothesis non-vacuity witness `Papers.arxiv_2512_04510.hardLP_standing_hyps_nonvacuity`) with identical KP-tree internal squared-norm nodes (`kpTreeTable_internal_eq_of_sq_eq`), invariant `A e = b`, full row rank, strict primal/dual feasibility, nonempty `𝒫𝒟*`, and `δ(s₀, 1) < 1/2`, a Bennett–Bernstein–Brassard–Vazirani (1997) hybrid argument (`bbbv_hybrid_sum_sq_le`) proves that even at `k = 0` (`z⁰ = 0`, `μ = 1`), preparing `|r⟩` to error `ε < 1/2` requires `Ω(√n)` QRAM queries (`Papers.arxiv_2512_04510.lemma_block1_bullet2_lower_bound`, `Papers.arxiv_2512_04510.lemma_block1_bullet2_refuted_no_polylog`).
   - Computing `r^k` classically incurs `O(n^2)` arithmetic operations per inner step (`O(n^{2.5} L)` total), while amplitude amplification for `|r^k⟩` when `‖r^k‖ ≈ 2^{-4L}` incurs exponential query overhead; consequently, end-to-end norm estimation of `p^k` and `r^k` without classically forming `r^k` in Lemma 3, bullet 4 (`main.tex:687`; the block-encoding norm-estimation reduction given `|v⟩` is proved in `Papers.arxiv_2512_04510.blockEncoding_norm_estimate`), **Theorem 5** (`main.tex:697-701`), and **Theorem 7** (`theorem: main`, `main.tex:786-795`) do not follow.
2. **Indefiniteness of the saddle-point Newton matrix `M` (`main.tex:532-535`, `arXiv:2512.04510`):**
   - `main.tex:532-535` states that `M = [[S², Aᵀ], [A, 0]]` is symmetric positive definite (SPD). Because the bottom-right `m × m` block is zero, `M` is indefinite for every `m ≥ 1` (`Papers.arxiv_2512_04510.StandardLP.newtonMatrix_not_posDef`, `Papers.arxiv_2512_04510.StandardLP.newtonMatrix_indefinite_neg_witness`).
   - The matrix `M` is nevertheless symmetric and nonsingular whenever `s > 0` and `A` has full row rank (`newtonMatrix_isSymm`, `newtonMatrix_isUnit`, `newtonSystem_unique_solution`), which suffices for the Newton step and Hermitian block-encoding arguments.
3. **Dual Newton right-hand side scaling (`main.tex:512, 529` vs. `main.tex:608-609`, `arXiv:2512.04510`):**
   - `main.tex:512` and `main.tex:529` omit the barrier factor `μ` before `A S⁻¹ e` (and flip the sign of the bottom block relative to `main.tex:608-609`). The formalization uses the consistent scaled residual `dualNewtonGrad s μ = (1 / μ) • b - A *ᵥ s⁻¹` matching `main.tex:608-609` and also defines `dualNewtonGradLiteral`, proving they coincide at `μ = 1` (`dualNewtonGrad_eq_literal_at_one`, used in `QueryLowerBound.lean`).
4. **Missing `√n` scaling factor in Eq. `eq: condition iter1` (`main.tex:623-638`, `arXiv:2512.04510`):**
   - `main.tex:629-638` asserts that the three spectral-norm bounds `‖S₀ S̃₀⁻¹ (I - S₀ S̃₀⁻¹)‖₂ ≤ 0.033 δ_c̃(s̃₀, μ₀)`, `‖I - (S₀ S̃₀⁻¹)²‖₂ ≤ 0.033`, and `‖S̃₀⁻¹ ξ₁‖₂ ≤ 0.033 δ_c̃(s̃₀, μ₀)` guarantee `‖S̃₀⁻¹ (Δs₀ - Δs̃₀)‖₂ ≤ 0.1 δ_c̃(s̃₀, μ₀)`. Because `‖e‖₂ = √n` is omitted from `main.tex:632`, `Papers.arxiv_2512_04510.condition_iter1_counterexample` exhibits a concrete `n = 16` instance (`A = I₁₆`, `b = e`, `μ = 1`, `ξ₁ = 0`) satisfying all three inequalities of Eq. `eq: condition iter1` while violating `‖S̃₀⁻¹ (Δs₀ - Δs̃₀)‖₂ ≤ 0.1 δ_c̃(s̃₀, μ₀)`. `Papers.arxiv_2512_04510.exactNewtonStep_diff_norm_le` proves the sharp bound `(c_hi / c_lo) α₂ δ(s̃, μ) + c_hi α₁ √n` via non-expansiveness of the scaled orthogonal projection (`scaledProj_nonexpansive`).
5. **Iterative-refinement QLSA update step (`main.tex:675`, `arXiv:2512.04510`):**
   - Algorithm 2 (`main.tex:675`) prints `z^{k+1} ← z^k + p^k / ‖r^k‖`, which divides by `‖r^k‖` a second time (since `p^k` already approximates `M⁻¹ r^k` rather than `M⁻¹ (r^k / ‖r^k‖)`). `Papers.arxiv_2512_04510.qlsa_literal_update_counterexample` proves that on the 1D system `1 · z = 1/2` this literal update oscillates permanently with residual `1/2`, whereas the standard update `z^{k+1} = z^k + p^k` achieves linear contraction and proves **Lemma 4** (`Papers.arxiv_2512_04510.lemma_qta_iteration_bound`).
6. **Subnormalization factor in Lemma 3, bullet 3 (`lem: block1`, `main.tex:686`, `arXiv:2512.04510`):**
   - `main.tex:686` writes the query complexity in terms of `κ ‖A‖_F`; for the KP-tree block-encoding of a symmetric matrix `B` (such as the Newton matrix `M`), the subnormalization factor is `‖B‖_F` (giving `Õ(κ ‖B‖_F / ‖B‖₂)` calls to `qramBlockEncoding B`), formalized in `Papers.arxiv_2512_04510.lemma_block1_part3_blockEncoding_inv`.
7. **Additional typographical and arithmetic notes (`main.tex:699, 764, 771, 791`, `arXiv:2512.04510`):**
   - Algorithm 3 (`main.tex:764`) writes `y^{(k)}` in place of `y^{(k+1)}`, and Theorem 6 (`main.tex:771`) writes `ζ̂` in place of `ζ̃` (the formalization proves **Theorem 6** with the consistent inner precision `ζ̃` in `theorem_IR_iteration_bound`).
   - In the unformalized downstream complexity claims, Theorem 5 (`main.tex:699`) omits the factor `L` from Lemma 4 (`O(L)` iterative-refinement calls), and Theorem 7 (`main.tex:791`) multiplies `O(L)` outer iterations × `O(√n)` IPM steps × `O(n L)` classical work per step as `O(n^2 L)` rather than `O(n^{1.5} L^2)` (when `L` is kept explicit).

## Module & Declaration Map

| Source item (`main.tex`) | Module | Lean declarations (`namespace Papers.arxiv_2512_04510`) |
|---|---|---|
| Standard LP, integer LP, bit length `L` (`L479-495`) | `Defs.lean` | `StandardLP`, `IntLP`, `IntLP.toStandardLP`, `IntLP.inputBitLength`, `IntLP.inputBitLength_eq_ceil_logb` |
| Feasibility, strong duality, optimal partition, basic optimal solutions (`L480-496`) | `Defs.lean` | `StandardLP.IsPrimalFeasible`, `StandardLP.IsDualFeasible`, `StandardLP.optimalSet`, `StandardLP.strong_duality_nonempty_optimalSet`, `StandardLP.optimalPartitionB`, `StandardLP.optimalPartitionN`, `StandardLP.IsBasicOptimal` |
| Perturbed LP, refining LP, Newton & normal matrices, proximity (`L509-595, L740-765`) | `Defs.lean` | `StandardLP.perturbCost`, `StandardLP.refiningLP`, `StandardLP.newtonMatrix`, `StandardLP.normalMatrix`, `StandardLP.dualNewtonGrad`, `StandardLP.dualProximity` |
| **Lemma 1** (`lemma: L bound`, `L497-499`, Khachiyan 1980) | `BasicSolutionBound.lean` | `IntLP.submatrix_det_natAbs_le_two_pow`, `lemma_L_bound_primal`, `lemma_L_bound_dual`, `lemma_L_bound`, `lemma_L_bound_nonvacuity` |
| Saddle-point Newton system, SPD remark refutation, primal recovery (`L510-545`) | `NewtonSystem.lean` | `StandardLP.newtonMatrix_isSymm`, `StandardLP.newtonMatrix_not_posDef`, `StandardLP.newtonMatrix_indefinite_neg_witness`, `StandardLP.normalMatrix_posDef`, `StandardLP.newtonMatrix_isUnit`, `StandardLP.newtonSystem_unique_solution`, `StandardLP.exactDualNewton_solves_newtonMatrix`, `StandardLP.primalOfDualStep_dualityGap_le` |
| Section 2.1 perturbed tracking, short-step invariant, Eq. `eq: condition iter1`, **Theorem 2** (`theo: IPM`, `L556-638`) | `AlmostExactIPM.lean` | `perturbedDual_feasible`, `perturbedSlack_terminal`, `shortStep_inexact_invariant`, `exactNewtonStep_diff_norm_le`, `condition_iter1_counterexample`, `theorem_IPM_iteration_bound`, `theorem_IPM_O_sqrt_n_L`, `theorem_IPM_nonvacuity` |
| **Lemma 4** (`lem: qta iteration`, `L670-695`), Section 4 projection (`L716-737`), **Theorem 6** (`theo: IR iter`, `L770-773`) | `IterativeRefinement.lean` | `qlsa_error_contraction`, `lemma_qta_iteration_bound`, `qlsa_literal_update_counterexample`, `dualProjection_exact_and_dist`, `irStep_feasible_and_gap`, `theorem_IR_iteration_bound`, `theorem_IR_iteration_bound_two_pow`, `iterativeRefinement_nonvacuity` |
| **Lemma 3, bullet 1** (`lem: block1`, `L684`), KP-tree state prep, qubitization & LCU | `QuantumBlockEncoding.lean` | `IsBlockEncoding`, `kpStatePrep`, `kpStatePrep_apply_zero`, `qramBlockEncoding`, `lemma_block1_part1_qramBlockEncoding`, `padNewtonMatrix_embed_eq`, `lemma_block1_part1_newtonMatrix`, `qubitizationWalk_pow_blockExtract`, `lcuBlockEncoding_blockExtract` |
| **Lemma 3, bullet 3** (`lem: block1`, `L686`), CKS Chebyshev inverse polynomial, and **Lemma 3, bullet 4** (`L687`) norm-estimation reduction | `ChebyshevInverse.lean` | `cksCoeff`, `cksCoeff_le_exp`, `cksTruncPoly`, `cksFullPoly_mul_X`, `cksTruncPoly_approx_inv`, `lemma_block1_part3_blockEncoding_inv`, `blockEncoding_norm_estimate`, `lemma_block1_part1_and_part3_nonvacuity` |
| **Lemma 3, bullet 2** refutation (`lem: block1`, `L685`) | `QueryLowerBound.lean` | `AddressControlledOracle`, `xorQueryOracle`, `QRAMQueryAlgo`, `bbbv_hybrid_sum_sq_le`, `kpTreeTable`, `hardLP`, `lemma_block1_bullet2_lower_bound`, `lemma_block1_bullet2_refuted_no_polylog`, `hardLP_standing_hyps_nonvacuity` |
| End-to-end **Lemma 3, bullet 4** (`L687`) without `|r^k⟩`, **Theorem 5** (`L697-701`), **Theorem 7** (`theorem: main`, `L786-795`) | — | Not formalized (depend strictly on refuted Lemma 3, bullet 2; see `## Refuted Key Results`). |

## Upstream Libraries Reused

- **`Mathlib`**: linear algebra, positive definite matrices (`Matrix.PosDef`), real/complex spectral theorem (`Matrix.IsHermitian.spectral_theorem`), unitary groups (`Matrix.unitaryGroup`), Chebyshev polynomials (`Polynomial.Chebyshev.T`), real analysis (`Real.cosh_le_exp_half_sq`, `isLittleO_log_rpow_rpow_atTop`).
- **`TauCeti`**: Hadamard determinant bound (`Matrix.abs_det_le_prod_sum_abs` in `TauCeti.LinearAlgebra.Matrix.AbsoluteValue`).
- **`CslibFrontier`**: LP strong duality (`Matrix.exists_isGreatest_isLeast_dotProduct` in `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`) and coherent quantum oracle queries (`Cslib.Quantum.xorQuery`, `Cslib.Quantum.queryRegisters`, `Cslib.Quantum.unitaryEquiv` in `CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic`).
