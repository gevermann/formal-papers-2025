# Quantum Function Secret Sharing (`arXiv:2501.18928`)

Lean 4 formalization of Alex B. Grilo and Ramis Movassagh, *"Quantum function secret sharing"*
(`arXiv:2501.18928`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Quantum function secret sharing*
- **Author(s)**: Alex B. Grilo, Ramis Movassagh
- **Copyright**: Copyright © 2025 Alex B. Grilo, Ramis Movassagh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18928 (`arXiv:2501.18928`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All external analytical and algebraic ingredients cited in the paper—including Toyama's (1948)
Haar pullback density on `U(N)`, the exact Cayley gate Radon–Nikodym density, the Berlekamp–Welch
/ Lagrange extrapolation bound, Movassagh's (2023) Cayley statistical distance bound, and Hoeffding
concentration—are proved unconditionally from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`
under standard Lean axioms.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2501_18928` and are re-exported from
`Papers/arxiv_2501_18928.lean`.

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Circuit architectures (`CircuitArchitecture`, `ArchCircuit`), Haar measure on `U(N)` (`haarUnitary`), Cayley gate paths (`cayleyGatePath`, `cayleyGateLaw`), output probabilities (`outputProb`, `densityOutputProb`), statistical decisional QFSS security/correctness (`QFSSScheme`, `StatisticallySecure`, `Correct`, `IsStatQFSS`), and the Cayley-path scheme (`cayleyGen`, `cayleyEvalPMF`, `cayleyRec`, `cayleyQFSSScheme`). |
| `LagrangeExtrapolation.lean` | Case-1 counterexample to literal Proposition 1 (`prop1_literal_counterexample`), sharp Lagrange extrapolation bounds (`lagrange_extrapolation_step_grid`, `prop1_general_bw_step_grid`, `prop1_general_bw_interval`), Cayley denominator bounds, and rational polynomial representations of output probabilities (`cayley_outputProb_is_rational`, `cayley_densityOutputProb_is_rational`). |
| `CayleyHaar.lean` | Multivariate polynomial zero-locus nullity (`volume_mvPolynomial_complex_zeroLocus_eq_zero`), Hermitian congruence Jacobian (`det_congruence_hermitian`), Toyama's Haar pullback theorem (`toyama_measure_eq_smul_haarUnitary`), and Haar nullity of `{det(1 + U) = 0}` (`haarUnitary_det_one_add_eq_zero`). |
| `CayleyDensity.lean` | Exact Radon–Nikodym density `cayleyDensity` (`cayleyGateLaw_eq_withDensity`, `integral_cayleyDensity`), uniform Lipschitz bound (`abs_cayleyDensity_sub_one_le`), exact first-order expansion (`cayleyDensity_first_order`), and uniform Frobenius-ball separation (`cayleyDensity_sub_neg_ge_of_frob_lt`). |
| `ProductTVD.lean` | Total-variation data processing (`statDist_map_le`), test-function bound (`abs_integral_sub_integral_le_statDist`), product subadditivity (`statDist_pi_withDensity_le_sum`), chi-squared `O(√m δ)` tensorization (`statDist_pi_withDensity_le_sqrt_exp`, `statDist_cayleyLaw_haar_le_sqrt_exp`), and **Proposition 2** (`prop2_statistical_distance`). |
| `DenomTail.lean` | Rotation-invariance tail bounds on `det(1 + U)` (`haarUnitary_norm_det_one_add_le`) and Cayley denominators (`haarUnitary_gateCayleyDenom_ge_le`, `haarMeasure_cayleyDenom_ge_le`). |
| `QFSSScheme.lean` | Case-1 counterexample to raw unrescaled Algorithm 3 (`algo3_raw_interpolation_counterexample`), Hoeffding bound (`bernoulliAvgPMF_hoeffding`), **Lemma 1** (`lemma1_correctness`), **Lemma 2** (`lemma2_security`), **Theorem 1** (`theorem1_one_secret_sharing`), and **Remark 1** (`remark1_density_matrix_extrapolation`). |
| `NoGo.lean` | Single-gate TVD lower bound (`single_gate_statDist_lower_bound`), Case-1 counterexamples to literal Theorem 2 (`tvd_product_overlap_counterexample`, `theorem2_literal_omega_m_delta_false`), repaired **Theorem 2** (`theorem2_no_go_repaired`), and **Corollary 1** (`corollary1_not_qfss_of_inv_poly_delta`). |
| `ExponentialPrecision.lean` | 1-qubit identity layer factorization (`outputProb_oneQubitLayerArch_zero`), Haar qubit expectation (`integral_haarUnitary_qubit_entry_sq`), **Lemma 3** (`lemma3_exponential_precision`), and **Corollary 2** (`corollary2_not_qfss_of_poly_ell`). |
| `ImpossibilityTwoParty.lean` | **Lemma 4** self-prediction (`lemma4_maxCorr_same`), Case-1 pointwise counterexample (`lemma4_maxCorr_pointwise_counterexample`), Haar-a.e. repair (`lemma4_maxCorr_ne_ae`), **Lemma 5** (`lemma5_tvd_joint_eq_one`), and **Corollary 3** (`corollary3_impossibility_two_party`). |
| `Witnesses.lean` | Concrete, non-degenerate intended-domain joint non-vacuity witnesses (`witness_theorem1_one_secret_sharing`, `witness_theorem2_and_lemma5`, `witness_corollaries_1_2_3`). |

## Source-to-Lean Map

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2501_18928` | Status |
| :--- | :--- | :--- |
| Definition 1 (`def:qfss`, lines 374–414) | `QFSSScheme`, `QFSSScheme.Correct`, `QFSSScheme.StatisticallySecure`, `QFSSScheme.IsStatQFSS` | Faithful |
| Remark 1 (lines 235–237) | `densityOutputProb`, `cayley_densityOutputProb_is_rational`, `remark1_density_matrix_extrapolation` | Faithful |
| Eq. (1)–(2), Cayley path (`sec:cayley`, lines 327–346) | `invCayley`, `cayleyUnitary`, `cayleyGatePath`, `ArchCircuit.cayleyPath` | Faithful |
| Proposition 1 (`thm:general-bw`, lines 350–353) | `prop1_literal_counterexample`, `lagrange_extrapolation_step_grid`, `prop1_general_bw_step_grid`, `prop1_general_bw_interval` | Repaired (see Formalization Notes) |
| Proposition 2 (`thm:statistical-distance`, lines 355–356) | `prop2_statistical_distance` | Faithful |
| Algorithms 1–3 (`algo:gen`, `algo:eval`, `algo:rec`, lines 422–450) | `cayleyGen`, `cayleyEvalPMF`, `cayleyRecRaw`, `cayleyRec`, `cayleyQFSSScheme` | Repaired (see Formalization Notes) |
| Theorem 1 (`thm:one-secret-sharing`, lines 456–460) | `algo3_raw_interpolation_counterexample`, `theorem1_one_secret_sharing` | Repaired (see Formalization Notes) |
| Lemma 1 (`lem:correctness`, lines 465–487) | `bernoulliAvgPMF_hoeffding`, `lemma1_correctness` | Repaired (see Formalization Notes) |
| Lemma 2 (`lem:security`, lines 490–502) | `indQFSSAdvantage_le_half_statDist`, `lemma2_security` | Faithful |
| Section 4.1 single-gate TVD lower bound (lines 511–648) | `toyama_measure_eq_smul_haarUnitary`, `cayleyGateLaw_eq_withDensity`, `single_gate_statDist_lower_bound` | Faithful |
| Theorem 2 (`thm:no-go`, lines 652–660) | `tvd_product_overlap_counterexample`, `theorem2_literal_omega_m_delta_false`, `theorem2_no_go_repaired` | Repaired (see Formalization Notes) |
| Corollary 1 (lines 664–667) | `corollary1_not_qfss_of_inv_poly_delta` | Faithful |
| Lemma 3 (`eq:reconstruction-fail`, lines 675–707) | `lemma3_exponential_precision` | Faithful |
| Corollary 2 (lines 711–714) | `corollary2_not_qfss_of_poly_ell` | Faithful |
| Lemma 4 (`lem:maxCorr`, lines 780–796) | `lemma4_maxCorr_same`, `lemma4_maxCorr_pointwise_counterexample`, `lemma4_maxCorr_ne_ae` | Repaired (see Formalization Notes) |
| Lemma 5 (`lem:tvd`, lines 800–814) | `lemma5_tvd_joint_eq_one` | Faithful |
| Corollary 3 (`cor:impossibility-2qfss`, lines 816–822) | `corollary3_impossibility_two_party` | Faithful |

## Formalization Notes

During formalization of `arXiv:2501.18928`, four statements in the compiled source text required
minor mathematical refinements to hold rigorously; in every case, all downstream results in the
paper remain true unconditionally, and both an explicit counterexample to the literal wording and
a sharp verified repair are included:

1. **Proposition 1 (`thm:general-bw`, `main.tex:350-353`)**: The literal wording omits a
   node-spacing hypothesis and drops a `2^d` factor in the interval-extrapolation constant, so
   even for `d = 1, Δ = 1/2, ε = 1` the inequality fails with `|e(θ)| ≤ 1` throughout `[1/2, 1]`
   (`Papers.arxiv_2501_18928.prop1_literal_counterexample`, where `e(θ) = 4 θ - 3` satisfies
   `|e(0)| = 3 > exp(1 + log 2) / √(2π)`). The sharp repairs `lagrange_extrapolation_step_grid`
   (on the uniform step grid `θ_i = 1 - (i + 1) Δ` used in Algorithms 1–3, giving explicit error
   `ε * 2^d / (d! * Δ^d)`), `prop1_general_bw_step_grid` (recovering the exact Stirling form
   `ε * exp(d (1 + log Δ⁻¹)) / √(2π d)` for all `d ≥ 2` on the step grid), and
   `prop1_general_bw_interval` (for equispaced nodes on `[1 - Δ, 1]` with the sharp `log 2` term
   for all `d ≥ 1`) recover the full bound used in Lemma 1 and Theorem 1.

2. **Algorithm 3, Lemma 1, and Theorem 1 (`algo:rec`, `lem:correctness`, `thm:one-secret-sharing`,
   `main.tex:441-487`)**: Along the Cayley path, the output probability `p(θ) = Q(θ) / D(θ)` is a
   *rational* function whose numerator `Q(θ)` has degree `d = 2 ∑_k 2^(arity k)` (`polyDegree A`)
   and denominator `D(θ) = ∏_k det(1 + θ² h_k²)` with `D(0) = 1`. Interpolating raw unrescaled
   values `y_i ≈ p(θ_i)` (`cayleyRecRaw`), or taking only `p = m` parties as stated in literal
   Theorem 1, does not recover `p(0)` even with zero measurement noise:
   `Papers.arxiv_2501_18928.algo3_raw_interpolation_counterexample` shows that for a 1-qubit,
   1-gate identity circuit with seed `H = f(σ_x)`, input `|0⟩`, and projector `|0⟩⟨0|`, raw
   interpolation has error `≥ 3/4` at `p = m = 1` for all `0 < Δ ≤ 1/4` and error `> 1/5` even
   at `p = d + 1 = 5, Δ = 1/10`. Rescaling each share's estimate by the known seed denominator
   `H.cayleyDenom θ_i` (`cayleyRec`, using `p ≥ polyDegree A + 1` parties) turns the target into
   the exact polynomial `Q(θ)` with `Q(0) = p(0)`. Pairing this with a Haar denominator tail
   cutoff `B(λ)` controlled unconditionally by `haarMeasure_cayleyDenom_ge_le` yields the full
   repaired `lemma1_correctness` and `theorem1_one_secret_sharing` (and `witness_theorem1_one_secret_sharing`).

3. **Theorem 2 (`thm:no-go`, `main.tex:652-660`)**: The proof of Theorem 2 invokes the product
   overlap inequality `1 - TVD(P^{⊗ m}, Q^{⊗ m}) ≤ (1 - TVD(P, Q))^m` (`main.tex:657`) to claim
   `TVD(C(θ), B(θ)) = Θ(m Δ)`. In fact, the product-overlap inequality fails already for `m = 2`
   Bernoulli distributions (`Papers.arxiv_2501_18928.tvd_product_overlap_counterexample`: for
   `P = Ber(1/2)` and `Q = Ber(3/4)`, `(1 - TVD(P, Q))² = 9/16 < 11/16 = 1 - TVD(P⊗P, Q⊗Q)`),
   and by chi-squared tensorization (`statDist_cayleyLaw_haar_le_sqrt_exp`) the circuit TVD grows
   at most like `O(√m Δ)`, so `TVD(C(1 - 1/(2m)), B(1 - 1/(2m))) → 0` as `m → ∞`
   (`Papers.arxiv_2501_18928.theorem2_literal_omega_m_delta_false`). The repaired Theorem 2
   (`theorem2_no_go_repaired`) establishes the sharp `O(√m |δ|)` and `O(m |δ|)` upper bounds
   together with the unconditional `Ω(δ)` single-gate lower bound (`single_gate_statDist_lower_bound`),
   which suffices verbatim to prove **Corollary 1** (`corollary1_not_qfss_of_inv_poly_delta`)
   and **Corollary 2** (`corollary2_not_qfss_of_poly_ell`) unconditionally.

4. **Lemma 4 (`lem:maxCorr`, `main.tex:780-796`)**: The second clause states pointwise that
   `g_C(B(θ₁), θ₁, θ₂) ≠ B(θ₂)` whenever `B ≠ C`. For specific non-generic seeds `H`,
   coincidence can occur: `Papers.arxiv_2501_18928.lemma4_maxCorr_pointwise_counterexample`
   exhibits a 1-qubit, 1-gate instance (`B = 1`, `C = (-i) • 1`, `θ₁ = 1/2`, `θ₂ = 1`,
   `h = ((-3 + √17) / 2) • 1`) where both `1 + H` and `1 + C† B(θ₁)` are invertible yet
   `g_C(B(θ₁), θ₁, θ₂) = B(θ₂)`. Clearing denominators shows the coincidence locus is contained
   in the zero set of a non-vanishing complex multivariate polynomial on Hermitian matrices, so
   `g_C(B(θ₁), θ₁, θ₂) ≠ B(θ₂)` holds **Haar-almost surely** for all `B ≠ C` and distinct
   positive `θ₁, θ₂` (`lemma4_maxCorr_ne_ae`). This implies **Lemma 5**
   (`lemma5_tvd_joint_eq_one`, exact unit statistical distance `1`) and **Corollary 3**
   (`corollary3_impossibility_two_party`) unconditionally.

## Upstream Declarations Reused

- **Cslib / CslibFrontier**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`,
  `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.ket`,
  `Cslib.Quantum.place`, `Cslib.Crypto.Negligible`, `Cslib.PolynomiallyBounded`,
  `Cslib.Crypto.negligible_geometric`, `Cslib.Crypto.not_negligible_const`,
  `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`,
  `Lagrange.eval_basis` (`CslibFrontier.Foundations.Data.Polynomial.LagrangeEval`).
- **TauCeti**: `TauCeti.Analysis.Matrix.Cayley` (`Matrix.cayley`),
  `TauCeti.Topology.Algebra.UnitaryGroup`, `TauCeti.Analysis.Matrix.L2OpNorm`
  (`Matrix.l2OpNormedAlgebraReal`), `TauCeti.MeasureTheory.Measure.Haar.OfBasis`
  (`Module.Basis.addHaar_basisFun`).
- **Mathlib**: `Matrix.unitaryGroup`, `Matrix.IsHermitian.spectral_theorem`,
  `MeasureTheory.Measure.haar`, `MeasureTheory.tvDist`, `Lagrange.interpolate`,
  `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`,
  `MeasureTheory.integral_fintype_prod_eq_prod`.
