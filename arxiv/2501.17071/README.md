# On the Sampling Complexity of Coherent Superpositions (`arXiv:2501.17071v1`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Beatriz Dias and Robert König, *"On the sampling complexity of coherent superpositions"* (`arXiv:2501.17071v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the sampling complexity of coherent superpositions*
- **Author(s)**: Beatriz Dias, Robert König
- **Copyright**: Copyright © 2025 Beatriz Dias, Robert König (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17071v1 (`arXiv:2501.17071v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
|---|---|
| [Defs.lean](Papers/arxiv_2501_17071/Defs.lean) | `POVM`, `DecomposablePOVM`, Born-rule `outcomeMeasure`, `outcomeDensity`, `coeffNormSq`, `amplitudeWeight`, `mixtureMeasure`, `jointIndexOutcomeMeasure`, `decomposablePOVMOfCslib` (`Cslib.Quantum.POVM` bridge) |
| [Pinching.lean](Papers/arxiv_2501_17071/Pinching.lean) | Appendix E general pinching inequality, Claim 4, orthogonalization and Fourier-basis lifted POVM, Eq. (6), Lemma 3 |
| [RejectionSampling.lean](Papers/arxiv_2501_17071/RejectionSampling.lean) | Appendix D Lemma 8, Eq. (14), generic bit-wise sampler `samp_p`, Theorem 1 |
| [RadonNikodymPOVM.lean](Papers/arxiv_2501_17071/RadonNikodymPOVM.lean) | Appendix A Theorem 5 (Robinson Theorem 3.3.2) counterexample (without `Q ≤ 1`), sharp repaired equivalence on separable Hilbert spaces, discrete `Ω = ℕ` case |
| [GaussianStates.lean](Papers/arxiv_2501_17071/GaussianStates.lean) | `BosonicSpace N = L²(ℝ^N)`, `PhaseSpace N = ℝ^{2N}`, `PureGaussianCovariance N` (`Γ J Γ = J`), multidimensional complex Gaussian integral, canonically phased `gaussianPureState` (`⟨vac, ψ_{Γ,d}⟩ > 0`) |
| [HeterodynePOVM.lean](Papers/arxiv_2501_17071/HeterodynePOVM.lean) | `heterodynePOVM N` on `L²(ℝ^N)` via Plancherel (`TauCeti.Analysis.Fourier.LpSpace`) and Tonelli, exact outcome law `ProbabilityTheory.multivariateGaussian d ((1 / 2 : ℝ) • (Γ.mat + 1))` |
| [GaussianMeasurement.lean](Papers/arxiv_2501_17071/GaussianMeasurement.lean) | Appendix B Gaussian measurement densities, normalization/singularity analysis of the Appendix B Gaussian and homodyne PDF displays, exact Moore-Penrose squeezing limit (`TauCeti.Analysis.InnerProductSpace.MoorePenrose`), Corollary 2 |
| [GaussianExtent.lean](Papers/arxiv_2501_17071/GaussianExtent.lean) | Appendix C Bravyi et al. sparsification lemma, `gaussianExtent`, Lemma 6, Scheffé/Jordan `L₁`-norm identity, POVM perturbation bound, Corollary 7 |
| [Witnesses.lean](Papers/arxiv_2501_17071/Witnesses.lean) | Unconditional non-degenerate intended-domain witnesses (cat state `N = 1, χ = 2` on `L²(ℝ)`, qubit Robinson witness, single-mode squeezed Appendix B witness) |
| [arxiv_2501_17071.lean](Papers/arxiv_2501_17071/) | Thin public re-export module |

## Main Results

All compiled claims in `arXiv:2501.17071v1` map to public declarations in `namespace Papers.arxiv_2501_17071` (numbering follows the shared LaTeX counter of the compiled paper):

| Paper Item (`arXiv:2501.17071v1`) | Lean 4 Declaration (`Papers.arxiv_2501_17071.*`) |
|---|---|
| Born's rule & mixture formulas (Eqs. (1), (3), (4), and the Radon-Nikodym derivative formula for `f^M_Ψ`) | `POVM.outcomeMeasure_superposition`, `DecomposablePOVM.rnDeriv_outcomeMeasure`, `rnDeriv_mixtureMeasure`, `map_fst_jointIndexOutcomeMeasure`, `map_snd_jointIndexOutcomeMeasure` |
| **Theorem 1** (Superposition rejection sampling) | `theorem_1_superposition_sampling` |
| Generic bit-wise sampler `samp_p` | `bitwiseSamplerPMF`, `bitwiseSamplerPMF_eq`, `bitwiseSamplerQueries_eq` |
| **Corollary 2** (Heterodyne measurements on Gaussian superpositions) | `corollary_1_gaussian_superposition_sampling` |
| **Lemma 3** (Uniform Radon-Nikodym bound, Eqs. (5)–(6)) | `outcomeDensity_le_mul_mixtureDensity`, `outcomeDensity_div_mixtureDensity_le`, `outcomeMeasure_le_mul_mixtureMeasure`, `rnDeriv_outcomeMeasure_mixtureMeasure_le` |
| **Claim 4** (Pure-state pinching inequality) | `pinching_inequality_pure_state` |
| **Theorem 5** (Appendix A, Robinson Theorem 3.3.2) | `robinson_unbounded_density_counterexample`, `robinson_povm_radonNikodym_iff`, `decomposablePOVMOfNat` |
| **Appendix B** (Gaussian measurements & homodyne squeezing limit) | `gaussianMeasurementPDF_eq_multivariateGaussianPDFReal`, `integral_gaussianMeasurementPDF_eq_one`, `eq369_integral_eq_two_pow`, `homodyne_moorePenrose_eq`, `homodyne_squeezing_limit_eq_moorePenrose`, `eq379_det_eq_zero`, `integral_homodyneMeasurementPDF_eq_one` |
| **Appendix C** Sparsification & **Lemma 6** (Eqs. (9)–(13)) | `hilbert_sparsification`, `abs_one_sub_norm_le`, `norm_sub_normalized_le_two_mul`, `sparsified_coeffNormSq_le`, `gaussianExtent`, `lemma_5_gaussian_sparsification` |
| **Corollary 7** (Approximate sampling via Gaussian extent) | `measureL1Dist_eq_two_mul_iSup`, `povm_outcomeMeasure_real_sub_le`, `measureL1Dist_outcomeMeasure_le`, `exists_isEpsSparsification`, `corollary_6_gaussian_extent_sampling` |
| **Appendix D** **Lemma 8** & Eq. (14) (Rejection sampling) | `rejectionTrialMeasure_accept`, `rejectionTrialMeasure_cond_accept`, `map_fst_cond_rejectionTrialMeasure`, `rejectionIIDMeasure_fail_le_exp`, `rejectionIIDMeasure_firstAccepted_cond`, `expected_trials_until_success` |
| **Appendix E** (General operator pinching inequality) | `sum_fourierPinchingOp_conj`, `pinching_inequality_general` |

## Formalization Notes

During formalization of `arXiv:2501.17071v1`, we noted and formalized the following scope and mathematical precision details:

1. **Scope of Sample-Complexity and Runtime Formalization (Theorem 1, Corollary 2, Corollary 7)**:
   Theorem 1 (`theorem_1_superposition_sampling`), Corollary 2 (`corollary_1_gaussian_superposition_sampling`), and Corollary 7 (`corollary_6_gaussian_extent_sampling`) formalize the probabilistic sample-complexity model (failure probability bounds, exact conditional output laws, and exact Gaussian/heterodyne outcome distributions) together with algebraic trial-count and cost-product bounds, rather than a mechanized oracle or classical runtime machine model:
   - In `theorem_1_superposition_sampling`, the third conjunct `Nonempty (SuperpositionSamplerComplexity χ n)` is a declarative record summarizing the query and operation counts (recording both the `n`-call phrasing in Theorem 1 and the `χ` precomputed calls / `O(n χ)` arithmetic operations for evaluating `f_{μ̄}(X_r) = ∑_{j=0}^{χ-1} p(j) f^M_{ψ_j}(X_r)` in Eq. (4)), rather than an operational execution-cost proof linked to an explicit oracle machine.
   - In Corollary 2 and Corollary 7, the asymptotic runtime claims `O(N^3 χ^3 ‖c‖₂² log(1/δ))` and `O(N^3 ξ(Ψ)^3 ε^{-4} log(1/δ))` are formalized as algebraic upper bounds on the product `n · (N^3 χ^2)` (`gaussianSuperpositionTrials_runtime_le`), taking the `O(χ^2 N^3)` per-trial evaluation cost of Dias–König (2024, Lemma 5.1) and the `O(N^3)` single-Gaussian density/sampling subroutines as external rather than mechanizing a classical RAM/Turing algorithm.
   - Some Lean declaration names retain internal numbering from earlier drafting (`corollary_1_gaussian_superposition_sampling`, `lemma_5_gaussian_sparsification`, `corollary_6_gaussian_extent_sampling`, `eq369_integral_eq_two_pow`, `eq379_det_eq_zero`); the table above gives the exact mapping to the compiled paper's numbering (Corollary 2, Lemma 6, Corollary 7, and the unnumbered Appendix B display equations).

2. **Appendix A — Theorem 5 (Robinson's Theorem 3.3.2)**:
   In the paraphrased equivalence between `(i)` (`‖M(X)‖ ≤ λ(X)` for all `X ∈ Σ`) and `(ii)` (existence of a weakly `λ`-measurable positive operator-valued density `Q(x)` with `M(X) = ∫_X Q(x) dλ(x)`), condition `(ii)` in the preprint omits the a.e. bound `Q(x) ≤ 1` (`‖Q(x)‖ ≤ 1`). Without `Q(x) ≤ 1`, `(ii) → (i)` fails; `robinson_unbounded_density_counterexample` exhibits a concrete witness (`Ω = Unit`, `H = ℂ`, `λ = (1/2) δ`, `M(univ) = 1`, `Q(()) = 2 • 1`), while `robinson_povm_radonNikodym_iff` proves the sharp equivalence with `0 ≤ Q(x) ≤ 1` `λ`-a.e.

3. **Appendix B — Gaussian & Homodyne Density Normalization**:
   - In the Appendix B Gaussian measurement PDF display, the denominator is written `π^N √(det((Γ + S Sᵀ)/2))`, which omits a factor `2^N` relative to the normalized `2N`-dimensional Gaussian density `𝒩(d, (Γ + S Sᵀ)/2)`. `eq369_integral_eq_two_pow` proves that this unnormalized expression integrates to `2^N` over `ℝ^{2N}`, while `gaussianMeasurementPDF_eq_multivariateGaussianPDFReal` and `integral_gaussianMeasurementPDF_eq_one` verify the normalized denominator `(2π)^N √(det((Γ + S Sᵀ)/2)) = π^N √(det(Γ + S Sᵀ))`.
   - In the Appendix B homodyne outcome PDF display, `det((X Γ X)/2)` vanishes identically for `N ≥ 1` because `X` has rank `N < 2N` (`eq379_det_eq_zero`). The repaired `N`-dimensional homodyne outcome PDF on `q ∈ ℝ^N` is `𝒩(d_q, Γ₁₁/2)` (`homodyneMeasurementPDF_eq_multivariateGaussianPDFReal`, `integral_homodyneMeasurementPDF_eq_one`).
   - The Appendix B squeezing limit `lim_{z → 0} (Γ + S Sᵀ)⁻¹ = (X Γ X)^{MP}` holds as stated for all `N` and all `Γ > 0` (`homodyne_squeezing_limit_eq_moorePenrose`).

4. **Corollary 2 & Corollary 7 Asymptotic Regime**:
   The trial count `n = ⌈χ ‖c‖₂^2 log(1/δ)⌉` is positive and yields failure probability `≤ δ` for all `0 < δ < 1`, while the homogeneous asymptotic bound `n ≤ (1 + 1 / log 2) χ ‖c‖₂^2 log(1/δ)` holds for `0 < δ ≤ 1/2` (as `δ → 1⁻`, `log(1/δ) → 0` while `n ≥ 1`). Similarly, for `ε`-sparsifications, the integer rank `χ = ⌈3 ξ(Ψ) / ε^2⌉` satisfies `2 ξ(Ψ)/ε^2 < χ ≤ 3 ξ(Ψ)/ε^2 + 1 ≤ 4 ξ(Ψ)/ε^2` for `0 < ε < 1/2` and `1 ≤ ξ(Ψ) < ∞`.
