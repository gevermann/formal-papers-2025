module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jocelyn Nembé, "Spectral Equivariance and
   Geometric Transport in Reproducing Kernel Hilbert Spaces: A Unified Framework for Orthogonal
   Polynomial and Kernel Estimation", arXiv:2512.13073 (v1), https://arxiv.org/abs/2512.13073.
   Original paper copyright (c) 2025 Jocelyn Nembé, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Papers.arxiv_2512_13073.EstimatorsAndKernels

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Probability.Density

/-!
# Convergence and Bias–Variance Tradeoff in Twin Kernel Spaces

This module formalizes Section 8, Section 9, and Appendix A.1 of Jocelyn Nembé,
*Spectral Equivariance and Geometric Transport in Reproducing Kernel Hilbert Spaces: A Unified
Framework for Orthogonal Polynomial and Kernel Estimation* (`arXiv:2512.13073v1`):

1. **Concentration of Empirical Spectral Coefficients (`\label{lem:concentration}`, Appendix A.1)**:
   - Coordinatewise second-moment bound `integral_empiricalFourierCoeff_sub_sq_le` and Chebyshev
     $O_p(n^{-1/2})$ tail inequality `measureReal_abs_empiricalFourierCoeff_sub_ge_le`.
   - Exponential Bernstein concentration bound
     `measureReal_abs_empiricalFourierCoeff_sub_ge_bernstein` for bounded orthonormal basis
     functions via
     `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate`.
   - Uniform $(K + 1)$-term $O_p(K / n)$ concentration bound
     `measureReal_sum_empiricalFourierCoeff_sub_sq_ge_le` and convergence in probability
     `tendstoInProbability_sum_empiricalFourierCoeff_sub_sq` whenever $(K(n) + 1) / n \to 0$.
2. **Convergence in Twin Kernel Spaces (`\label{sec:convergence}`, `\label{thm:convergence}`)**:
   - Exact $L^2(\mu)$-norm isometry `norm_twinSpectralEstimator_sub_transported_eq` and
     sample-level $L^2(\mu)$ squared-error invariance
     `integral_twinProjectionEstimator_sub_sq_eq` under twin transport.
   - Smoothness ellipsoid predicate `IsInSpectralEllipsoid`, operator-level consistency
     `tendstoInProbability_twinSpectralEstimator`, and sample-level consistency
     `tendstoInProbability_twinProjectionEstimator` under bounded densities when $K(n) \to \infty$
     and $(K(n) + 1) / (n + 1) \to 0$.
3. **Bias–Variance Analysis and Optimal Truncation (`\label{sec:bias_variance}`, Section 9)**:
   - Unitary invariance of squared bias (`twinSpectral_bias_sq_eq`), polynomial-rate bias bound
     `spectral_bias_sq_le_rpow`, and exponential-rate bias bound `spectral_bias_sq_le_exp`.
   - Unitary invariance of variance (`twinProjectionEstimator_variance_eq`) with $O(K / n)$ upper
     bound `twinProjectionEstimator_variance_le`, and optimal truncation $N(n) = \lceil n^{1 /
     (2 t + 1)} \rceil$ achieving MSE rate $O(n^{-2 t / (2 t + 1)})$ and $L^2(\mu)$ rate
     $O(n^{-t / (2 t + 1)})$ under both uniform basis bounds
     (`twinProjectionEstimator_mise_optimal_rate`, `twinProjectionEstimator_l2_error_optimal_rate`)
     and bounded densities (`twinProjectionEstimator_mise_optimal_rate_of_bdd_density`,
     `twinProjectionEstimator_l2_error_optimal_rate_of_bdd_density`), with Gaussian–Hermite
     witness `twinProjectionEstimator_mise_optimal_rate_of_bdd_density_nonvacuity_witness`.

## Main declarations

* `Papers.«arxiv-2512.13073».integral_empiricalFourierCoeff_sub_sq_le`,
  `Papers.«arxiv-2512.13073».measureReal_abs_empiricalFourierCoeff_sub_ge_le`,
  `Papers.«arxiv-2512.13073».measureReal_abs_empiricalFourierCoeff_sub_ge_bernstein`,
  `Papers.«arxiv-2512.13073».integral_sum_empiricalFourierCoeff_sub_sq_le`,
  `Papers.«arxiv-2512.13073».measureReal_sum_empiricalFourierCoeff_sub_sq_ge_le`,
  `Papers.«arxiv-2512.13073».tendstoInProbability_sum_empiricalFourierCoeff_sub_sq`.
* `Papers.«arxiv-2512.13073».IsInSpectralEllipsoid`,
  `Papers.«arxiv-2512.13073».norm_twinSpectralEstimator_sub_transported_eq`,
  `Papers.«arxiv-2512.13073».integral_twinProjectionEstimator_sub_sq_eq`,
  `Papers.«arxiv-2512.13073».tendstoInProbability_twinSpectralEstimator`,
  `Papers.«arxiv-2512.13073».tendstoInProbability_twinProjectionEstimator`.
* `Papers.«arxiv-2512.13073».twinSpectral_bias_sq_eq`,
  `Papers.«arxiv-2512.13073».spectral_bias_sq_le_rpow`,
  `Papers.«arxiv-2512.13073».spectral_bias_sq_le_exp`,
  `Papers.«arxiv-2512.13073».twinProjectionEstimator_variance_eq`,
  `Papers.«arxiv-2512.13073».twinProjectionEstimator_variance_le`,
  `Papers.«arxiv-2512.13073».twinProjectionEstimator_mise_optimal_rate`,
  `Papers.«arxiv-2512.13073».twinProjectionEstimator_l2_error_optimal_rate`,
  `Papers.«arxiv-2512.13073».twinProjectionEstimator_mise_optimal_rate_of_bdd_density`,
  `Papers.«arxiv-2512.13073».twinProjectionEstimator_l2_error_optimal_rate_of_bdd_density`,
  `twinProjectionEstimator_mise_optimal_rate_of_bdd_density_nonvacuity_witness`.

## Source correspondence

* `\label{lem:concentration}` (Appendix A.1, concentration of spectral coefficients):
  `integral_empiricalFourierCoeff_sub_sq_le` through
  `tendstoInProbability_sum_empiricalFourierCoeff_sub_sq`.
* `\label{sec:convergence}`, `\label{thm:convergence}` (Section 8, convergence in Twin Kernel
  Spaces): `IsInSpectralEllipsoid` through `tendstoInProbability_twinProjectionEstimator`.
* `\label{sec:bias_variance}` (Section 9, bias–variance tradeoff and optimal $K \asymp
  n^{1/(2t+1)}$): `twinSpectral_bias_sq_eq` through
  `twinProjectionEstimator_mise_optimal_rate_of_bdd_density_nonvacuity_witness`.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Submodule
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2512_13073

/-! ### Section 1: Concentration of Empirical Spectral Coefficients (`\label{lem:concentration}`) -/

section CoefficientConcentration

variable {E Ω κ : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]

private lemma memLp_withDensity_of_abs_le
    {μ : Measure E} {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {ψ : E → ℝ} (hψ_asm : AEStronglyMeasurable ψ μ) {B : ℝ} (hbound : ∀ y, |ψ y| ≤ B)
    [IsFiniteMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))] :
    MemLp ψ 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) := by
  let Q := μ.withDensity (fun y ↦ ENNReal.ofReal (f y))
  have hψ_asm_Q : AEStronglyMeasurable ψ Q :=
    hψ_asm.mono_ac (withDensity_absolutelyContinuous μ _)
  rw [memLp_two_iff_integrable_sq hψ_asm_Q]
  have hf_int : Integrable f μ :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl hf_meas hf_nn
  rw [show Q = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) from rfl,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas hf_nn]
  refine Integrable.mono' (hf_int.const_mul (B ^ 2))
    (hf_meas.aestronglyMeasurable.smul (hψ_asm.pow 2)) ?_
  filter_upwards [hf_nn] with y hy_nn
  have hsq : ψ y ^ 2 ≤ B ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbound y) 2
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy_nn (sq_nonneg (ψ y))),
    mul_comm (f y)]
  exact mul_le_mul_of_nonneg_right hsq hy_nn

omit [Fintype κ] in
private lemma isProbabilityMeasure_withDensity_of_map {μ : Measure E} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : E → ℝ} {X : κ → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    IsProbabilityMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) := by
  let i₀ : κ := Classical.arbitrary κ
  refine ⟨?_⟩
  rw [← hmap i₀, Measure.map_apply_of_aemeasurable (hX i₀) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma integral_sq_mul_density_le {μ : Measure E} {f : E → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {ψ : E → ℝ} (hψ_asm : AEStronglyMeasurable ψ μ) {B : ℝ} (hbound : ∀ y, |ψ y| ≤ B)
    [hQ : IsProbabilityMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))] :
    ∫ y, ψ y ^ 2 * f y ∂μ ≤ B ^ 2 := by
  let Q := μ.withDensity (fun y ↦ ENNReal.ofReal (f y))
  have hψQ := memLp_withDensity_of_abs_le hf_meas hf_nn hψ_asm hbound
  have hint_eq : ∫ y, ψ y ^ 2 * f y ∂μ = ∫ y, ψ y ^ 2 ∂Q := by
    change ∫ y, ψ y ^ 2 * f y ∂μ =
      ∫ y, ψ y ^ 2 ∂(μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    rw [TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])
  rw [hint_eq]
  have hsq_le : ∀ y, ψ y ^ 2 ≤ B ^ 2 := fun y ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbound y) 2
  exact (integral_mono_ae hψQ.integrable_sq (integrable_const (B ^ 2))
    (ae_of_all _ hsq_le)).trans_eq (by simp)

/-- **Second-moment bound for empirical Fourier coefficients**: under pairwise independent i.i.d.
observations from $Q = f\,\mathrm{d}\mu$ and uniformly bounded `φ k` (`|φ k y| ≤ B`), the mean
squared error of `MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k` is at most
`B ^ 2 / Fintype.card κ`. -/
theorem integral_empiricalFourierCoeff_sub_sq_le
    {μ : Measure E} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {φ : ℕ → E → ℝ} {k : ℕ} (hφ_asm : AEStronglyMeasurable (φ k) μ)
    {B : ℝ} (hbound : ∀ y, |φ k y| ≤ B)
    {X : κ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    ∫ ω, (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k -
        ∫ y, f y * φ k y ∂μ) ^ 2 ∂P ≤
      B ^ 2 / (Fintype.card κ : ℝ) := by
  have hQ_prob := isProbabilityMeasure_withDensity_of_map hX hmap
  have hφQ := memLp_withDensity_of_abs_le hf_meas hf_nn hφ_asm hbound
  rw [MeasureTheory.integral_empiricalFourierCoeff_sub_sq hf_meas hf_nn hX hindep hmap hφQ,
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  linarith [integral_sq_mul_density_le hf_meas hf_nn hφ_asm hbound,
    sq_nonneg (∫ y, f y * φ k y ∂μ)]

/-- **$O_p(n^{-1/2})$ Chebyshev concentration of individual spectral coefficients
(`\label{lem:concentration}`, part 1)**: for every $M > 0$,
$P\{\omega : |\hat{\theta}_k(\omega) - \theta_k| \ge M n^{-1/2}\} \le B^2 / M^2$. -/
theorem measureReal_abs_empiricalFourierCoeff_sub_ge_le
    {μ : Measure E} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {φ : ℕ → E → ℝ} {k : ℕ} (hφ_asm : AEStronglyMeasurable (φ k) μ)
    {B : ℝ} (hbound : ∀ y, |φ k y| ≤ B)
    {X : κ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {M : ℝ} (hM : 0 < M) :
    P.real {ω | M * ((Fintype.card κ : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        |MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k -
          ∫ y, f y * φ k y ∂μ|} ≤
      B ^ 2 / M ^ 2 := by
  have hQ_prob := isProbabilityMeasure_withDensity_of_map hX hmap
  have hφQ := memLp_withDensity_of_abs_le hf_meas hf_nn hφ_asm hbound
  have hmem := MeasureTheory.memLp_empiricalFourierCoeff (φ := φ) hX hmap hφQ
  set θk : ℝ := ∫ y, f y * φ k y ∂μ
  set g : Ω → ℝ := fun ω ↦ (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k - θk) ^ 2
  have hg_int : Integrable g P := (hmem.sub (memLp_const θk)).integrable_sq
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  set t : ℝ := M ^ 2 / (Fintype.card κ : ℝ)
  have ht_pos : 0 < t := div_pos (sq_pos_of_pos hM) hn_pos
  have hsub : {ω | M * ((Fintype.card κ : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      |MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k - θk|} ⊆
      {ω | t ≤ g ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, g, t] at hω ⊢
    have hsq := pow_le_pow_left₀ (mul_nonneg hM.le (Real.rpow_nonneg hn_pos.le _)) hω 2
    rw [sq_abs] at hsq
    have hrpow : ((Fintype.card κ : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (Fintype.card κ : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num [Real.rpow_neg_one]
    calc M ^ 2 / (Fintype.card κ : ℝ)
        = (M * ((Fintype.card κ : ℝ) ^ (-(1 / 2 : ℝ)))) ^ 2 := by
          rw [mul_pow, hrpow, div_eq_mul_inv]
      _ ≤ (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k - θk) ^ 2 := hsq
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hg_int t
  have hmeas_le : P.real {ω | t ≤ g ω} ≤ (∫ ω, g ω ∂P) / t := by
    rw [le_div_iff₀ ht_pos, mul_comm]; exact hmarkov
  have hmse := integral_empiricalFourierCoeff_sub_sq_le hf_meas hf_nn hφ_asm hbound hX hindep hmap
  calc P.real {ω | M * ((Fintype.card κ : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          |MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k - θk|}
      ≤ P.real {ω | t ≤ g ω} := measureReal_mono hsub
    _ ≤ (∫ ω, g ω ∂P) / t := hmeas_le
    _ ≤ (B ^ 2 / (Fintype.card κ : ℝ)) / (M ^ 2 / (Fintype.card κ : ℝ)) :=
        div_le_div_of_nonneg_right hmse ht_pos.le
    _ = B ^ 2 / M ^ 2 := by field_simp [hn_pos.ne']

/-- **Exponential Bernstein tail bound for empirical Fourier coefficients
(`\label{lem:concentration}` proof)**: when `|φ k y| ≤ B` with `0 < B`, `(X i)_{i ∈ κ}` are
mutually independent with marginal law $Q = f\,\mathrm{d}\mu$, and the single-sample coordinate
variance $\sigma_k^2 = \int_E \varphi_k^2 f\,\mathrm{d}\mu - \theta_k^2 > 0$,
$P\{\omega : \varepsilon \le |\hat{\theta}_k(\omega) - \theta_k|\} \le
2 \exp\bigl(-(n \sigma_k^2 / (4 B^2)) \, \mathrm{bennettRate}(2 B \varepsilon / \sigma_k^2)\bigr)$
for every $\varepsilon \ge 0$. -/
theorem measureReal_abs_empiricalFourierCoeff_sub_ge_bernstein
    {μ : Measure E} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {φ : ℕ → E → ℝ} {k : ℕ} (hφ_meas : Measurable (φ k))
    {B : ℝ} (hB : 0 < B) (hbound : ∀ y, |φ k y| ≤ B)
    {X : κ → Ω → E} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hvar_pos : 0 < ∫ y, φ k y ^ 2 * f y ∂μ - (∫ y, f y * φ k y ∂μ) ^ 2)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let σsq : ℝ := ∫ y, φ k y ^ 2 * f y ∂μ - (∫ y, f y * φ k y ∂μ) ^ 2
    P.real {ω | ε ≤ |MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k -
        ∫ y, f y * φ k y ∂μ|} ≤
      2 * Real.exp (-(((Fintype.card κ : ℝ) * σsq) / (2 * B) ^ 2) *
        ProbabilityTheory.bennettRate ((2 * B) * ε / σsq)) := by
  intro σsq
  have hQ_prob := isProbabilityMeasure_withDensity_of_map
    (fun i ↦ (hX i).aemeasurable) hmap
  have hφQ := memLp_withDensity_of_abs_le hf_meas hf_nn hφ_meas.aestronglyMeasurable hbound
  set θk : ℝ := ∫ y, f y * φ k y ∂μ
  let Y : κ → Ω → ℝ := fun i ω ↦ φ k (X i ω) - θk
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hφ_meas.comp (hX i)).sub measurable_const
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun _ y ↦ φ k y - θk) (fun _ ↦ hφ_meas.sub measurable_const)
  have hmem_i : ∀ i : κ, MemLp (fun ω ↦ φ k (X i ω)) 2 P := fun i ↦ by
    have hasm : AEStronglyMeasurable (φ k) (P.map (X i)) := by
      rw [hmap i]; exact hφQ.aestronglyMeasurable
    exact (memLp_map_measure_iff hasm (hX i).aemeasurable).mp (hmap i ▸ hφQ)
  have hexp_i : ∀ i : κ, ∫ ω, φ k (X i ω) ∂P = θk := fun i ↦ by
    have hasm : AEStronglyMeasurable (φ k) (P.map (X i)) := by
      rw [hmap i]; exact hφQ.aestronglyMeasurable
    rw [← integral_map (hX i).aemeasurable hasm, hmap i,
      TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
    simp_rw [smul_eq_mul, θk]
  have hY_mean : ∀ i ∈ Finset.univ, P[Y i] = 0 := fun i _ ↦ by
    change ∫ ω, (φ k (X i ω) - θk) ∂P = 0
    rw [integral_sub ((hmem_i i).integrable one_le_two) (integrable_const θk),
      integral_const, probReal_univ, one_smul, hexp_i i, sub_self]
  have hθ_le : |θk| ≤ B := by
    have h1 : |θk| ≤ ∫ y, |f y * φ k y| ∂μ := abs_integral_le_integral_abs
    have h2 : ∫ y, |f y * φ k y| ∂μ ≤ ∫ y, f y * B ∂μ := by
      refine integral_mono_ae ?_ ?_ ?_
      · exact ((TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas hf_nn).mp
          (hφQ.integrable one_le_two)).norm
      · exact (TauCeti.Probability.integrable_of_eq_withDensity rfl hf_meas hf_nn).mul_const B
      · filter_upwards [hf_nn] with y hy
        rw [abs_mul, abs_of_nonneg hy]
        exact mul_le_mul_of_nonneg_left (hbound y) hy
    have h3 : ∫ y, f y * B ∂μ = B := by
      rw [integral_mul_const]
      have hQ1 : ∫ y, f y ∂μ = 1 := by
        have := TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn (fun _ : E ↦ (1 : ℝ))
        simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at this
        exact this.symm
      rw [hQ1, one_mul]
    linarith
  have hY_bound : ∀ i ∈ Finset.univ, ∀ᵐ ω ∂P, |Y i ω| ≤ 2 * B := fun i _ ↦
    ae_of_all P fun ω ↦ by
      dsimp only [Y]
      calc |φ k (X i ω) - θk| ≤ |φ k (X i ω)| + |θk| := abs_sub _ _
        _ ≤ B + B := add_le_add (hbound (X i ω)) hθ_le
        _ = 2 * B := by ring
  have hY_sq : ∀ i : κ, ∫ ω, Y i ω ^ 2 ∂P = σsq := fun i ↦ by
    have hsub_lp : MemLp (Y i) 2 P := (hmem_i i).sub (memLp_const θk)
    have hmean0 : ∫ ω, Y i ω ∂P = 0 := hY_mean i (Finset.mem_univ i)
    have hvar : Var[Y i; P] = ∫ ω, Y i ω ^ 2 ∂P := by
      rw [variance_eq_sub hsub_lp, hmean0]; simp [Pi.pow_apply]
    have hvar_shift : Var[Y i; P] = Var[fun ω ↦ φ k (X i ω); P] :=
      variance_sub_const (hmem_i i).aestronglyMeasurable θk
    rw [← hvar, hvar_shift, variance_eq_sub (hmem_i i), hexp_i i]
    simp only [Pi.pow_apply]
    have hsq_asm : AEStronglyMeasurable (fun y ↦ φ k y ^ 2) (P.map (X i)) := by
      rw [hmap i]; exact hφQ.aestronglyMeasurable.pow 2
    have h2 : ∫ ω, (φ k (X i ω)) ^ 2 ∂P = ∫ y, φ k y ^ 2 * f y ∂μ := by
      rw [← integral_map (hX i).aemeasurable hsq_asm, hmap i,
        TauCeti.Probability.integral_withDensity_ofReal hf_meas hf_nn]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_comm])
    rw [h2]
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hv_eq : ∑ i ∈ Finset.univ, ∫ ω, Y i ω ^ 2 ∂P = (Fintype.card κ : ℝ) * σsq := by
    simp_rw [hY_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hv_pos : 0 < ∑ i ∈ Finset.univ, ∫ ω, Y i ω ^ 2 ∂P := by
    rw [hv_eq]; exact mul_pos hn_pos hvar_pos
  have hben := hY_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
    (s := Finset.univ) (b := 2 * B) (ε := (Fintype.card κ : ℝ) * ε)
    (fun i _ ↦ (hY_meas i).aemeasurable) hY_mean hY_bound (by positivity) hv_pos
    (mul_nonneg hn_pos.le hε)
  rw [hv_eq] at hben
  have hset_eq : {ω | ε ≤ |MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k - θk|} =
      {ω | (Fintype.card κ : ℝ) * ε ≤ |∑ i ∈ Finset.univ, Y i ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, MeasureTheory.empiricalFourierCoeff_apply, Y]
    have hsum_sub : ∑ i : κ, (φ k (X i ω) - θk) =
        (∑ i : κ, φ k (X i ω)) - (Fintype.card κ : ℝ) * θk := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_sub, ← le_div_iff₀' hn_pos, div_eq_inv_mul,
      show |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, φ k (X i ω) - θk| =
        |(Fintype.card κ : ℝ)⁻¹ * ((∑ i : κ, φ k (X i ω)) - (Fintype.card κ : ℝ) * θk)| by
        congr 1; rw [mul_sub, inv_mul_cancel_left₀ hn_pos.ne'],
      abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  rw [hset_eq]
  have harg : (2 * B) * ((Fintype.card κ : ℝ) * ε) / ((Fintype.card κ : ℝ) * σsq) =
      (2 * B) * ε / σsq := by field_simp [hn_pos.ne', hvar_pos.ne']
  rwa [harg] at hben

/-- **Expected $(K + 1)$-term empirical coefficient error bound**:
$\mathbb{E}_P\left[\sum_{k=0}^K (\hat{\theta}_k - \theta_k)^2\right] \le B^2 (K + 1) / n$. -/
theorem integral_sum_empiricalFourierCoeff_sub_sq_le
    {μ : Measure E} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {φ : ℕ → E → ℝ} (K : ℕ) (hφ_asm : ∀ k ≤ K, AEStronglyMeasurable (φ k) μ)
    {B : ℝ} (hbound : ∀ k ≤ K, ∀ y, |φ k y| ≤ B)
    {X : κ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :
    ∫ ω, (∑ k ∈ Finset.range (K + 1),
        (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k -
          ∫ y, f y * φ k y ∂μ) ^ 2) ∂P ≤
      B ^ 2 * ((K + 1 : ℕ) : ℝ) / (Fintype.card κ : ℝ) := by
  have hQ_prob := isProbabilityMeasure_withDensity_of_map hX hmap
  have hint_k : ∀ k ∈ Finset.range (K + 1), Integrable
      (fun ω ↦ (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k -
        ∫ y, f y * φ k y ∂μ) ^ 2) P := fun k hk ↦ by
    have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hφQ := memLp_withDensity_of_abs_le hf_meas hf_nn (hφ_asm k hk') (hbound k hk')
    exact ((MeasureTheory.memLp_empiricalFourierCoeff (φ := φ) hX hmap hφQ).sub
      (memLp_const _)).integrable_sq
  rw [integral_finsetSum (Finset.range (K + 1)) hint_k]
  calc ∑ k ∈ Finset.range (K + 1),
        ∫ ω, (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k -
          ∫ y, f y * φ k y ∂μ) ^ 2 ∂P
      ≤ ∑ _k ∈ Finset.range (K + 1), B ^ 2 / (Fintype.card κ : ℝ) :=
        Finset.sum_le_sum fun k hk ↦ by
          have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact integral_empiricalFourierCoeff_sub_sq_le hf_meas hf_nn (hφ_asm k hk')
            (hbound k hk') hX hindep hmap
    _ = B ^ 2 * ((K + 1 : ℕ) : ℝ) / (Fintype.card κ : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Uniform $(K + 1)$-term $O_p(K / n)$ concentration bound
(`\label{lem:concentration}`, part 2)**:
for every $M > 0$,
$P\left\{\omega : \sum_{k=0}^K (\hat{\theta}_k(\omega) - \theta_k)^2 \ge M \frac{K + 1}{n}\right\}
\le B^2 / M$. -/
theorem measureReal_sum_empiricalFourierCoeff_sub_sq_ge_le
    {μ : Measure E} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {φ : ℕ → E → ℝ} (K : ℕ) (hφ_asm : ∀ k ≤ K, AEStronglyMeasurable (φ k) μ)
    {B : ℝ} (hbound : ∀ k ≤ K, ∀ y, |φ k y| ≤ B)
    {X : κ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {M : ℝ} (hM : 0 < M) :
    P.real {ω | M * (((K + 1 : ℕ) : ℝ) / (Fintype.card κ : ℝ)) ≤
        ∑ k ∈ Finset.range (K + 1),
          (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k -
            ∫ y, f y * φ k y ∂μ) ^ 2} ≤
      B ^ 2 / M := by
  have hQ_prob := isProbabilityMeasure_withDensity_of_map hX hmap
  set g : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (K + 1),
    (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k - ∫ y, f y * φ k y ∂μ) ^ 2
  have hg_int : Integrable g P :=
    integrable_finsetSum (Finset.range (K + 1)) fun k hk ↦ by
      have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hφQ := memLp_withDensity_of_abs_le hf_meas hf_nn (hφ_asm k hk') (hbound k hk')
      exact ((MeasureTheory.memLp_empiricalFourierCoeff (φ := φ) hX hmap hφQ).sub
        (memLp_const _)).integrable_sq
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hK_pos : (0 : ℝ) < (K + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  set r : ℝ := ((K + 1 : ℕ) : ℝ) / (Fintype.card κ : ℝ)
  have hr_pos : 0 < r := div_pos hK_pos hn_pos
  set t : ℝ := M * r
  have ht_pos : 0 < t := mul_pos hM hr_pos
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hg_int t
  have hmeas_le : P.real {ω | t ≤ g ω} ≤ (∫ ω, g ω ∂P) / t := by
    rw [le_div_iff₀ ht_pos, mul_comm]; exact hmarkov
  have hmse := integral_sum_empiricalFourierCoeff_sub_sq_le hf_meas hf_nn K hφ_asm hbound hX
    hindep hmap
  calc P.real {ω | t ≤ g ω}
      ≤ (∫ ω, g ω ∂P) / t := hmeas_le
    _ ≤ (B ^ 2 * r) / (M * r) := by
        have hmse' : ∫ ω, g ω ∂P ≤ B ^ 2 * r := by simpa only [g, r, mul_div_assoc] using hmse
        exact div_le_div_of_nonneg_right hmse' ht_pos.le
    _ = B ^ 2 / M := mul_div_mul_right _ _ hr_pos.ne'

/-- **Convergence in probability of the truncated empirical Fourier error sum**: whenever
$((K(n) + 1) / n) \to 0$ as $n \to \infty$,
$\sum_{k=0}^{K(n)} (\hat{\theta}_{n, k} - \theta_k)^2 \xrightarrow{p} 0$. -/
theorem tendstoInProbability_sum_empiricalFourierCoeff_sub_sq
    {μ : Measure E} {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {φ : ℕ → E → ℝ} (hφ_asm : ∀ k, AEStronglyMeasurable (φ k) μ)
    {B : ℝ} (hbound : ∀ k y, |φ k y| ≤ B)
    {X : ∀ n : ℕ, Fin (n + 1) → Ω → E}
    (hX : ∀ n i, AEMeasurable (X n i) (P n))
    (hindep : ∀ n, Pairwise fun i i' ↦ IndepFun (X n i) (X n i') (P n))
    (hmap : ∀ n i, (P n).map (X n i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    {K : ℕ → ℕ}
    (hKn : Tendsto (fun n ↦ ((K n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ ∑ k ∈ Finset.range (K n + 1),
        (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X n i ω) k -
          ∫ y, f y * φ k y ∂μ) ^ 2}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (g := fun n ↦ B ^ 2 * (((K n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) / ε) (fun n ↦ ?_) ?_
  · have hmse := integral_sum_empiricalFourierCoeff_sub_sq_le (P := P n) hf_meas hf_nn (K n)
      (fun k _ ↦ hφ_asm k) (fun k _ ↦ hbound k) (hX n) (hindep n) (hmap n)
    simp only [Fintype.card_fin] at hmse
    have hQ_prob := isProbabilityMeasure_withDensity_of_map (hX n) (hmap n)
    have hg_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (K n + 1),
        (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X n i ω) k -
          ∫ y, f y * φ k y ∂μ) ^ 2) (P n) :=
      integrable_finsetSum (Finset.range (K n + 1)) fun k _ ↦ by
        have hφQ := memLp_withDensity_of_abs_le hf_meas hf_nn (hφ_asm k) (hbound k)
        exact ((MeasureTheory.memLp_empiricalFourierCoeff (φ := φ) (hX n) (hmap n) hφQ).sub
          (memLp_const _)).integrable_sq
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all (P n) fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hg_int ε
    have h1 : (P n).real {ω | ε ≤ ∑ k ∈ Finset.range (K n + 1),
        (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X n i ω) k -
          ∫ y, f y * φ k y ∂μ) ^ 2} ≤
        (∫ ω, ∑ k ∈ Finset.range (K n + 1),
          (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X n i ω) k -
            ∫ y, f y * φ k y ∂μ) ^ 2 ∂(P n)) / ε := by
      rw [le_div_iff₀ hε, mul_comm]; exact hmarkov
    exact h1.trans (div_le_div_of_nonneg_right (by simpa only [mul_div_assoc] using hmse) hε.le)
  · have h0 : Tendsto (fun n ↦ B ^ 2 * (((K n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) / ε)
        atTop (𝓝 (B ^ 2 * 0 / ε)) := (hKn.const_mul (B ^ 2)).div_const ε
    simpa only [mul_zero, zero_div] using h0

end CoefficientConcentration

/-! ### Section 2: Convergence in Twin Kernel Spaces (`\label{sec:convergence}`) -/

section TwinConvergence

/-- **Spectral smoothness ellipsoid membership** (Assumption (A2) in `\label{sec:convergence}`):
with respect to a Hilbert basis `P` of `Lp ℝ 2 μ`, positive eigenvalues `lam : ℕ → ℝ`, and
smoothness index `t : ℝ`, `f` belongs to the spectral smoothness space $\mathcal{H}_e^t$ when
`∑' k, ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t)` converges. -/
def IsInSpectralEllipsoid {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t : ℝ) (f : Lp ℝ 2 μ) : Prop :=
  Summable fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t)

/-- Unfolding lemma for `IsInSpectralEllipsoid`. -/
theorem isInSpectralEllipsoid_def {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (t : ℝ) (f : Lp ℝ 2 μ) :
    IsInSpectralEllipsoid P lam t f =
      Summable (fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t)) := by rfl

/-- **Exact $L^2(\mu)$-error isometry under twin transport (`\label{thm:convergence}` proof)**:
for every $g \in G$, truncation level $K$, target $f \in L^2(\mu)$, and empirical element
$f_{\mathrm{emp}} \in L^2(\mu)$,
$\|\hat{f}_{g, K}(U_g f_{\mathrm{emp}}) - U_g f\|_{L^2(\mu)} =
\|\hat{f}_{e, K}(f_{\mathrm{emp}}) - f\|_{L^2(\mu)}$. -/
theorem norm_twinSpectralEstimator_sub_transported_eq {G E : Type*} [Group G] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ]
    [IsSMulQuasiInvariant G E μ] (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : G) (K : ℕ)
    (f_emp f : Lp ℝ 2 μ) :
    ‖twinSpectralEstimator P g K (twinTransportOp μ g f_emp) - twinTransportOp μ g f‖ =
      ‖baseSpectralEstimator P K f_emp - f‖ := by
  rw [twinSpectralEstimator_equivariance, ← map_sub, LinearIsometryEquiv.norm_map]

/-- **Sample-level $L^2(\mu)$ squared-error invariance under twin transport**: when
$\varphi_k^{(g)}(y) = \sqrt{J_\mu(g, y)} \, \varphi_k(g^{-1} \cdot y)$ and
$J_\mu(g, g \cdot X_i) > 0$, the squared $L^2(\mu)$ estimation error of
`twinProjectionEstimator` on the transported sample `fun i ↦ g • X i` against
$f^{(g)}(y) = \sqrt{J_\mu(g, y)} \, f(g^{-1} \cdot y)$ equals the base squared $L^2(\mu)$ error
of `MeasureTheory.projectionEstimator`. -/
theorem integral_twinProjectionEstimator_sub_sq_eq {G E κ : Type*} [Group G] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] [Fintype κ] {μ : Measure E} [SigmaFinite μ]
    [IsSMulQuasiInvariant G E μ] {φ φ_g : ℕ → E → ℝ} {g : G} (K : ℕ) {X : κ → E}
    (hφ : ∀ k y, φ_g k y = Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * φ k (g⁻¹ • y))
    (hJ : ∀ i, 0 < MeasureTheory.pushforwardJacobian μ g (g • X i)) (f : E → ℝ) :
    ∫ y, (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g K
        (fun i ↦ g • X i) y -
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ =
      ∫ x, (MeasureTheory.projectionEstimator φ (Finset.range (K + 1)) X x - f x) ^ 2 ∂μ := by
  have hpt : ∀ y : E,
      (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g K
          (fun i ↦ g • X i) y -
        Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 =
      MeasureTheory.pushforwardJacobian μ g y •
        (MeasureTheory.projectionEstimator φ (Finset.range (K + 1)) X (g⁻¹ • y) -
          f (g⁻¹ • y)) ^ 2 := fun y ↦ by
    rw [twinProjectionEstimator_smul_sample K hφ hJ y, smul_eq_mul, ← mul_sub, mul_pow,
      Real.sq_sqrt (MeasureTheory.pushforwardJacobian_nonneg μ g y)]
  simp_rw [hpt]
  exact MeasureTheory.integral_pushforwardJacobian_smul (G := G) μ g
    (fun x ↦ (MeasureTheory.projectionEstimator φ (Finset.range (K + 1)) X x - f x) ^ 2)

/-- **Convergence in Twin Kernel Spaces (`\label{thm:convergence}`, Theorem 8.1)**:
if $K(n) \to \infty$ and $\hat{f}_{\mathrm{emp}, n} \xrightarrow{p} f$ in $L^2(\mu)$, then for
every $g \in G$, the transported estimator $\hat{f}_{g, K(n)}(U_g \hat{f}_{\mathrm{emp}, n})$
converges in probability in $L^2(\mu)$ to $f^{(g)} = U_g f$ with the exact same error norm and
convergence rate as in the base geometry. -/
theorem tendstoInProbability_twinSpectralEstimator {G E Ω : Type*} [Group G] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] [MeasurableSpace Ω] {μ : Measure E} [SigmaFinite μ]
    [IsSMulQuasiInvariant G E μ] (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : G)
    {Q : ℕ → Measure Ω} [∀ n, IsFiniteMeasure (Q n)] {f : Lp ℝ 2 μ}
    {f_emp : ℕ → Ω → Lp ℝ 2 μ}
    (hf_emp : ∀ ε, 0 < ε →
      Tendsto (fun n ↦ (Q n).real {ω | ε ≤ dist (f_emp n ω) f}) atTop (𝓝 0))
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∀ ε, 0 < ε →
      Tendsto (fun n ↦ (Q n).real
        {ω | ε ≤ dist (twinSpectralEstimator P g (K n) (twinTransportOp μ g (f_emp n ω)))
          (twinTransportOp μ g f)}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε / 2 := ⟨ε / 4, by linarith, by linarith⟩
  have htail : ∀ᶠ n in atTop, ‖baseSpectralEstimator P (K n) f - f‖ ≤ δ := by
    have ht := (tendsto_spectralTruncation_atTop P f).comp hK
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht δ hδ_pos
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ by
      simpa only [Function.comp_apply, baseSpectralEstimator_def, dist_eq_norm] using (hN n hn).le⟩
  rw [Metric.tendsto_nhds]
  intro r hr
  refine (((Metric.tendsto_nhds.mp (hf_emp δ hδ_pos)) r hr).and htail).mono
    fun n ⟨hemp_n, hbias_n⟩ ↦ ?_
  have hset : {ω | ε ≤ dist (twinSpectralEstimator P g (K n) (twinTransportOp μ g (f_emp n ω)))
      (twinTransportOp μ g f)} ⊆ {ω | δ ≤ dist (f_emp n ω) f} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, dist_eq_norm] at hω ⊢
    rw [norm_twinSpectralEstimator_sub_transported_eq] at hω
    have hsplit : baseSpectralEstimator P (K n) (f_emp n ω) - f =
        baseSpectralEstimator P (K n) (f_emp n ω - f) + (baseSpectralEstimator P (K n) f - f) := by
      rw [map_sub]; abel
    have hop_le : ‖baseSpectralEstimator P (K n) (f_emp n ω - f)‖ ≤ ‖f_emp n ω - f‖ := by
      rw [baseSpectralEstimator_def]
      exact ((spectralTruncation P (K n)).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_spectralTruncation_le P (K n)))
    have htri : ‖baseSpectralEstimator P (K n) (f_emp n ω) - f‖ ≤
        ‖f_emp n ω - f‖ + ‖baseSpectralEstimator P (K n) f - f‖ := by
      have hnorm := norm_add_le (baseSpectralEstimator P (K n) (f_emp n ω - f))
        (baseSpectralEstimator P (K n) f - f)
      rw [← hsplit] at hnorm
      linarith
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hemp_n ⊢
  exact (measureReal_mono hset).trans_lt hemp_n

private lemma memLp_withDensity_of_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f ψ : E → ℝ} (hψ_lp : MemLp ψ 2 μ) {M : ℝ} (hf_le : ∀ᵐ y ∂μ, f y ≤ M) :
    MemLp ψ 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) :=
  (hψ_lp.smul_measure ENNReal.ofReal_ne_top).mono_measure
    ((withDensity_mono (hf_le.mono fun _ hy ↦ ENNReal.ofReal_le_ofReal hy)).trans_eq
      (withDensity_const _))

private lemma integral_sq_mul_density_le_of_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ} (hf_nn : 0 ≤ᵐ[μ] f) (hf_mem : MemLp f 2 μ)
    {ψ : E → ℝ} (hψ_lp : MemLp ψ 2 μ) (hψ_sq : ∫ y, ψ y ^ 2 ∂μ = 1)
    {M : ℝ} (hf_le : ∀ᵐ y ∂μ, f y ≤ M) :
    ∫ y, ψ y ^ 2 * f y ∂μ ≤ M := by
  have hsq : Integrable (fun y ↦ ψ y ^ 2) μ := hψ_lp.integrable_sq
  refine (integral_mono_ae ((hsq.const_mul M).mono'
      (hsq.aestronglyMeasurable.mul hf_mem.aestronglyMeasurable) ?_)
      (hsq.const_mul M) ?_).trans_eq (by rw [integral_const_mul, hψ_sq, mul_one])
  · filter_upwards [hf_nn, hf_le] with y hnn hle
    change |ψ y ^ 2 * f y| ≤ M * ψ y ^ 2
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn), mul_comm]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · filter_upwards [hf_le] with y hy
    change ψ y ^ 2 * f y ≤ M * ψ y ^ 2
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)

private lemma memLp_two_of_bdd_density {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {M : ℝ} (hM : 0 ≤ M) (hf_le : ∀ᵐ y ∂μ, f y ≤ M)
    [IsFiniteMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))] :
    MemLp f 2 μ := by
  have hf_int : Integrable f μ :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl hf_meas hf_nn
  rw [memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable]
  refine Integrable.mono (hf_int.const_mul M) (hf_meas.aestronglyMeasurable.pow 2) ?_
  filter_upwards [hf_nn, hf_le] with y hnn hle
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg hM hnn), sq]
  exact mul_le_mul_of_nonneg_right hle hnn

private lemma bdd_density_variance_sum_le {E κ : Type*} [MeasurableSpace E] [Fintype κ]
    {μ : Measure E} {φ : ℕ → E → ℝ}
    (horth : ∀ K : ℕ, MeasureTheory.IsL2OrthonormalOn φ (Finset.range K) μ)
    {f : E → ℝ} (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ) {M : ℝ} (hf_le : ∀ᵐ y ∂μ, f y ≤ M)
    (N : ℕ) :
    ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        (∫ y, φ k y ^ 2 * f y ∂μ - (∫ y, f y * φ k y ∂μ) ^ 2) ≤
      M * (N : ℝ) / (Fintype.card κ : ℝ) := by
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (g := fun _ ↦ M) fun k _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]))
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  linarith [sq_nonneg (∫ y, f y * φ k y ∂μ), integral_sq_mul_density_le_of_le hf_nn hf
    ((horth (k + 1)).memLp (Finset.self_mem_range_succ k))
    ((horth (k + 1)).integral_sq (Finset.self_mem_range_succ k)) hf_le]

/-- **Sample-level Convergence in Twin Kernel Spaces (`\label{thm:convergence}`, Theorem 8.1)**:
for i.i.d. observations `X n i` drawn from a $\mu$-a.e. bounded density $Q = f\,\mathrm{d}\mu$
($0 \le f \le M$), an $L^2(\mu)$-orthonormal basis $(\varphi_k)_{k \ge 0}$ satisfying Parseval's
identity for $f$, and transported basis $\varphi_k^{(g)}(y) = \sqrt{J_\mu(g, y)}\,
\varphi_k(g^{-1} \cdot y)$, whenever $K(n) \to \infty$ and $(K(n) + 1) / (n + 1) \to 0$,
$\|\hat{f}_{g, K(n)} - f^{(g)}\|_{L^2(\mu)} \xrightarrow{p} 0$ for every $g \in G$. -/
theorem tendstoInProbability_twinProjectionEstimator {G E Ω : Type*} [Group G] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] [MeasurableSpace Ω]
    {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {φ φ_g : ℕ → E → ℝ} {g : G}
    (horth : ∀ N : ℕ, MeasureTheory.IsL2OrthonormalOn φ (Finset.range N) μ)
    (hφ : ∀ k y, φ_g k y = Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * φ k (g⁻¹ • y))
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    (hparseval : HasSum (fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2) (∫ y, f y ^ 2 ∂μ))
    {M : ℝ} (hM : 0 ≤ M) (hf_le : ∀ᵐ y ∂μ, f y ≤ M)
    {X : ∀ n : ℕ, Fin (n + 1) → Ω → E}
    (hX : ∀ n i, AEMeasurable (X n i) (P n))
    (hindep : ∀ n, Pairwise fun i i' ↦ IndepFun (X n i) (X n i') (P n))
    (hmap : ∀ n i, (P n).map (X n i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hJ : ∀ n i ω, 0 < MeasureTheory.pushforwardJacobian μ g (g • X n i ω))
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (hK_div : Tendsto (fun n ↦ ((K n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ Real.sqrt (∫ y,
        (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g (K n)
          (fun i ↦ g • X n i ω) y -
        Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ)})
      atTop (𝓝 0) := by
  have hQ_prob := isProbabilityMeasure_withDensity_of_map (hX 0) (hmap 0)
  have hf : MemLp f 2 μ := memLp_two_of_bdd_density hf_meas hf_nn hM hf_le
  have hφQ : ∀ k : ℕ, MemLp (φ k) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) := fun k ↦
    memLp_withDensity_of_le ((horth (k + 1)).memLp (Finset.self_mem_range_succ k)) hf_le
  set θ : ℕ → ℝ := fun k ↦ ∫ y, f y * φ k y ∂μ
  have hK1_top : Tendsto (fun n ↦ K n + 1) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hK_top b
    ⟨N, fun n hn ↦ le_add_right (hN n hn)⟩
  have hbound_tendsto : Tendsto (fun n ↦
      ((∫ y, f y ^ 2 ∂μ - ∑ k ∈ Finset.range (K n + 1), θ k ^ 2) +
        M * (((K n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) / ε ^ 2) atTop (𝓝 0) := by
    have h1 := (((tendsto_const_nhds (x := ∫ y, f y ^ 2 ∂μ)).sub
      (hparseval.tendsto_sum_nat.comp hK1_top)).add (hK_div.const_mul M)).div_const (ε ^ 2)
    rwa [sub_self, mul_zero, add_zero, zero_div] at h1
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hbound_tendsto
  set Z : Ω → ℝ := fun ω ↦ ∫ y,
    (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g (K n)
      (fun i ↦ g • X n i ω) y -
    Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ
  have hZ_sub : ∀ ω : Ω, Z ω = ∫ x,
      (MeasureTheory.projectionEstimator φ (Finset.range (K n + 1))
        (fun i ↦ X n i ω) x - f x) ^ 2 ∂μ := fun ω ↦
    integral_twinProjectionEstimator_sub_sq_eq (K n) hφ (fun i ↦ hJ n i ω) f
  have hZ_int : Integrable Z (P n) :=
    (integrable_congr (.of_forall fun ω ↦ (hZ_sub ω).trans
      (MeasureTheory.integral_projectionEstimator_sub_sq (horth (K n + 1)) hf _))).mpr
      ((integrable_const _).add (integrable_finsetSum (Finset.range (K n + 1)) fun k _ ↦
        ((MeasureTheory.memLp_empiricalFourierCoeff (φ := φ) (hX n) (hmap n) (hφQ k)).sub
          (memLp_const _)).integrable_sq))
  have hmeas_le : (P n).real {ω | ε ≤ Real.sqrt (Z ω)} ≤ (∫ ω, Z ω ∂(P n)) / ε ^ 2 := by
    rw [show {ω | ε ≤ Real.sqrt (Z ω)} = {ω | ε ^ 2 ≤ Z ω} from Set.ext fun ω ↦ by
        simp only [Set.mem_ofPred_eq]
        exact Real.le_sqrt hε.le (integral_nonneg fun _ ↦ sq_nonneg _),
      le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg
      (ae_of_all (P n) fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hZ_int (ε ^ 2)
  refine hmeas_le.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  rw [integral_congr_ae (.of_forall hZ_sub), MeasureTheory.integral_projectionEstimator_mise
    (horth (K n + 1)) hf_meas hf_nn hf (hX n) (hindep n) (hmap n) (fun k _ ↦ hφQ k)]
  have hvar_le : ((Fintype.card (Fin (n + 1)) : ℕ) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (K n + 1), (∫ y, φ k y ^ 2 * f y ∂μ - θ k ^ 2) ≤
      M * (((K n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    simpa only [Fintype.card_fin, θ, mul_div_assoc] using
      bdd_density_variance_sum_le (κ := Fin (n + 1)) horth hf_nn hf hf_le (K n + 1)
  linarith

end TwinConvergence

/-! ### Section 3: Bias–Variance Analysis and Optimal Truncation (`\label{sec:bias_variance}`) -/

section BiasVarianceAnalysis

private lemma hilbertBasis_hasSum_inner_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (f : Lp ℝ 2 μ) :
    HasSum (fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2) (‖f‖ ^ 2) := by
  have h1 : HasSum (fun k : ℕ ↦ ⟪P k, f⟫_ℝ • P k) f := by
    simpa only [P.repr_apply_apply] using P.hasSum_repr f
  have h2 := h1.map (innerSL ℝ f) (innerSL ℝ f).continuous
  have hfun : ((innerSL ℝ f) ∘ fun k : ℕ ↦ ⟪P k, f⟫_ℝ • P k) = fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2 :=
    funext fun k ↦ by
      simp only [Function.comp_apply, innerSL_apply_apply, real_inner_smul_right,
        real_inner_comm f (P k), sq]
  rw [hfun, innerSL_apply_apply, real_inner_self_eq_norm_sq] at h2
  exact h2

/-- **Unitary invariance of squared bias (`\label{sec:bias_variance}`, Section 9.1)**:
for every $g \in G$, truncation level $K$, and $f \in L^2(\mu)$, the squared $L^2(\mu)$ bias of
the transported projection equals the base squared bias $\sum'_{k > K} \langle P_k, f\rangle^2$. -/
theorem twinSpectral_bias_sq_eq {G E : Type*} [Group G] [MeasurableSpace E] [MulAction G E]
    [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : G) (K : ℕ) (f : Lp ℝ 2 μ) :
    ‖twinSpectralEstimator P g K (twinTransportOp μ g f) - twinTransportOp μ g f‖ ^ 2 =
      ‖baseSpectralEstimator P K f - f‖ ^ 2 ∧
    ‖baseSpectralEstimator P K f - f‖ ^ 2 = ∑' m : ℕ, ⟪P (m + (K + 1)), f⟫_ℝ ^ 2 := by
  refine ⟨by rw [norm_twinSpectralEstimator_sub_transported_eq], ?_⟩
  have hparseval : HasSum (fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2) (‖f‖ ^ 2) :=
    hilbertBasis_hasSum_inner_sq P f
  have hpyth : ‖baseSpectralEstimator P K f - f‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ k ∈ Finset.range (K + 1), ⟪P k, f⟫_ℝ ^ 2 := by
    have horth : ⟪baseSpectralEstimator P K f, baseSpectralEstimator P K f - f⟫_ℝ = 0 := by
      rw [baseSpectralEstimator_apply, sum_inner]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [real_inner_smul_left, inner_sub_right, inner_sum]
      classical
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by
          rw [real_inner_smul_right, P.orthonormal.inner_eq_zero hjk.symm, mul_zero])
        (fun hkS ↦ (hkS hk).elim), real_inner_smul_right, real_inner_self_eq_norm_sq,
        P.orthonormal.1 k, one_pow, mul_one, sub_self, mul_zero]
    have hnorm_trunc : ‖baseSpectralEstimator P K f‖ ^ 2 =
        ∑ k ∈ Finset.range (K + 1), ⟪P k, f⟫_ℝ ^ 2 := by
      rw [baseSpectralEstimator_apply,
        TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ) (fun i _ j _ hij ↦ by
          dsimp only
          rw [real_inner_smul_left, real_inner_smul_right, P.orthonormal.inner_eq_zero hij,
            mul_zero, mul_zero])]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, P.orthonormal.1 k, mul_one, sq_abs]
    have hf_split : f = baseSpectralEstimator P K f - (baseSpectralEstimator P K f - f) := by abel
    have hsq := @norm_sub_sq_real (Lp ℝ 2 μ) _ _ (baseSpectralEstimator P K f)
      (baseSpectralEstimator P K f - f)
    rw [← hf_split, horth, mul_zero, sub_zero] at hsq
    linarith
  rw [hpyth, ← hparseval.tsum_eq, ← hparseval.summable.sum_add_tsum_nat_add (K + 1)]
  ring

/-- **Polynomial-rate bias bound $O(K^{-2t})$ (`\label{sec:bias_variance}`, Section 9.1)**:
if eigenvalues satisfy $0 < \lambda_k \le c_2 (k + 1)^{-2}$ ($c_2 > 0$, $t > 0$) and
$\sum'_{k} \langle P_k, f\rangle^2 \lambda_k^{-t} \le R^2$, then for every $g \in G$,
$\|S_{g, K} f^{(g)} - f^{(g)}\|_{L^2(\mu)}^2 \le c_2^t R^2 (K + 1)^{-2t}$. -/
theorem spectral_bias_sq_le_rpow {G E : Type*} [Group G] [MeasurableSpace E] [MulAction G E]
    [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : G) (K : ℕ) (f : Lp ℝ 2 μ)
    {lam : ℕ → ℝ} {c₂ t R : ℝ} (hc₂ : 0 < c₂) (ht : 0 < t)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hsumm : Summable fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t))
    (hellip : ∑' k : ℕ, ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t) ≤ R ^ 2) :
    ‖twinSpectralEstimator P g K (twinTransportOp μ g f) - twinTransportOp μ g f‖ ^ 2 ≤
      c₂ ^ t * R ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (-2 * t) := by
  rw [(twinSpectral_bias_sq_eq P g K f).1, (twinSpectral_bias_sq_eq P g K f).2]
  have hθ_summ : Summable (fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2) :=
    (hilbertBasis_hasSum_inner_sq P f).summable
  have htail_summ : Summable (fun m : ℕ ↦ ⟪P (m + (K + 1)), f⟫_ℝ ^ 2) :=
    (summable_nat_add_iff (K + 1)).mpr hθ_summ
  have hshift_summ : Summable (fun m : ℕ ↦ ⟪P (m + (K + 1)), f⟫_ℝ ^ 2 * lam (m + (K + 1)) ^ (-t)) :=
    (summable_nat_add_iff (K + 1)).mpr hsumm
  have hK_pos : (0 : ℝ) < (K + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  have hpt : ∀ m : ℕ, ⟪P (m + (K + 1)), f⟫_ℝ ^ 2 ≤
      (c₂ ^ t * ((K + 1 : ℕ) : ℝ) ^ (-2 * t)) *
        (⟪P (m + (K + 1)), f⟫_ℝ ^ 2 * lam (m + (K + 1)) ^ (-t)) := fun m ↦ by
    set j := m + (K + 1)
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hlam_j : lam j ≤ c₂ * ((j : ℝ) + 1) ^ (-2 : ℝ) := hlam_le j
    have hrpow_mono : (c₂ * ((j : ℝ) + 1) ^ (-2 : ℝ)) ^ (-t) ≤ lam j ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos (hlam_pos j) hlam_j (by linarith)
    have hrpow_id : (c₂ * ((j : ℝ) + 1) ^ (-2 : ℝ)) ^ (-t) =
        c₂ ^ (-t) * ((j : ℝ) + 1) ^ (2 * t) := by
      rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg hj_pos.le _), ← Real.rpow_mul hj_pos.le]
      ring_nf
    have hK_le_j : ((K + 1 : ℕ) : ℝ) ≤ (j : ℝ) + 1 := by
      push_cast [j]; linarith
    have hK_pow : ((K + 1 : ℕ) : ℝ) ^ (2 * t) ≤ ((j : ℝ) + 1) ^ (2 * t) :=
      Real.rpow_le_rpow hK_pos.le hK_le_j (by positivity)
    have hprod : 1 ≤ c₂ ^ t * ((K + 1 : ℕ) : ℝ) ^ (-2 * t) * lam j ^ (-t) := by
      have h1 : (1 : ℝ) ≤ (c₂ ^ t * ((K + 1 : ℕ) : ℝ) ^ (-2 * t)) *
          (c₂ ^ (-t) * ((j : ℝ) + 1) ^ (2 * t)) := by
        have hc_inv : c₂ ^ t * c₂ ^ (-t) = 1 := by
          rw [← Real.rpow_add hc₂, add_neg_cancel, Real.rpow_zero]
        have hK_inv : ((K + 1 : ℕ) : ℝ) ^ (-2 * t) * ((K + 1 : ℕ) : ℝ) ^ (2 * t) = 1 := by
          rw [← Real.rpow_add hK_pos]; ring_nf; exact Real.rpow_zero _
        calc (1 : ℝ) = (c₂ ^ t * c₂ ^ (-t)) *
              (((K + 1 : ℕ) : ℝ) ^ (-2 * t) * ((K + 1 : ℕ) : ℝ) ^ (2 * t)) := by
              rw [hc_inv, hK_inv, mul_one]
          _ ≤ (c₂ ^ t * c₂ ^ (-t)) *
              (((K + 1 : ℕ) : ℝ) ^ (-2 * t) * ((j : ℝ) + 1) ^ (2 * t)) := by
              gcongr
          _ = (c₂ ^ t * ((K + 1 : ℕ) : ℝ) ^ (-2 * t)) *
              (c₂ ^ (-t) * ((j : ℝ) + 1) ^ (2 * t)) := by ring
      rw [← hrpow_id] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hrpow_mono (by positivity))
    calc ⟪P j, f⟫_ℝ ^ 2 = ⟪P j, f⟫_ℝ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ⟪P j, f⟫_ℝ ^ 2 * (c₂ ^ t * ((K + 1 : ℕ) : ℝ) ^ (-2 * t) * lam j ^ (-t)) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = (c₂ ^ t * ((K + 1 : ℕ) : ℝ) ^ (-2 * t)) * (⟪P j, f⟫_ℝ ^ 2 * lam j ^ (-t)) := by ring
  have hsum_le := htail_summ.tsum_le_tsum hpt (hshift_summ.mul_left _)
  rw [tsum_mul_left] at hsum_le
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range (K + 1), ⟪P j, f⟫_ℝ ^ 2 * lam j ^ (-t) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hlam_pos j).le _)
  have htail_ellip : ∑' m : ℕ, ⟪P (m + (K + 1)), f⟫_ℝ ^ 2 * lam (m + (K + 1)) ^ (-t) ≤ R ^ 2 := by
    linarith [hsumm.sum_add_tsum_nat_add (K + 1)]
  calc ∑' m : ℕ, ⟪P (m + (K + 1)), f⟫_ℝ ^ 2
      ≤ (c₂ ^ t * ((K + 1 : ℕ) : ℝ) ^ (-2 * t)) *
          ∑' m : ℕ, ⟪P (m + (K + 1)), f⟫_ℝ ^ 2 * lam (m + (K + 1)) ^ (-t) := hsum_le
    _ ≤ (c₂ ^ t * ((K + 1 : ℕ) : ℝ) ^ (-2 * t)) * R ^ 2 :=
        mul_le_mul_of_nonneg_left htail_ellip (by positivity)
    _ = c₂ ^ t * R ^ 2 * ((K + 1 : ℕ) : ℝ) ^ (-2 * t) := by ring

/-- **Exponential-decay bias bound $O(e^{-c t (K + 1)^\alpha})$ (`\label{sec:bias_variance}`,
Section 9.1)**: under Assumption (A1) with exponential spectral decay
$0 < \lambda_k \le c_2 e^{-c k^\alpha}$ ($c > 0$, $\alpha > 0$, $c_2 > 0$, $t > 0$) and
$\sum'_k \langle P_k, f\rangle^2 \lambda_k^{-t} \le R^2$,
$\|S_{g, K} f^{(g)} - f^{(g)}\|_{L^2(\mu)}^2 \le c_2^t R^2 \exp(-c t (K + 1)^\alpha)$. -/
theorem spectral_bias_sq_le_exp {G E : Type*} [Group G] [MeasurableSpace E] [MulAction G E]
    [MeasurableConstSMul G E] {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    (P : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (g : G) (K : ℕ) (f : Lp ℝ 2 μ)
    {lam : ℕ → ℝ} {c α c₂ t R : ℝ} (hc : 0 < c) (hα : 0 < α) (hc₂ : 0 < c₂) (ht : 0 < t)
    (hlam_pos : ∀ k, 0 < lam k)
    (hlam_le : ∀ k, lam k ≤ c₂ * Real.exp (-c * (k : ℝ) ^ α))
    (hsumm : Summable fun k : ℕ ↦ ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t))
    (hellip : ∑' k : ℕ, ⟪P k, f⟫_ℝ ^ 2 * lam k ^ (-t) ≤ R ^ 2) :
    ‖twinSpectralEstimator P g K (twinTransportOp μ g f) - twinTransportOp μ g f‖ ^ 2 ≤
      c₂ ^ t * R ^ 2 * Real.exp (-c * t * ((K + 1 : ℕ) : ℝ) ^ α) := by
  rw [(twinSpectral_bias_sq_eq P g K f).1, (twinSpectral_bias_sq_eq P g K f).2]
  have htail_summ : Summable (fun m : ℕ ↦ ⟪P (m + (K + 1)), f⟫_ℝ ^ 2) :=
    (summable_nat_add_iff (K + 1)).mpr (hilbertBasis_hasSum_inner_sq P f).summable
  set C : ℝ := c₂ ^ t * Real.exp (-c * t * ((K + 1 : ℕ) : ℝ) ^ α)
  have hpt : ∀ m : ℕ, ⟪P (m + (K + 1)), f⟫_ℝ ^ 2 ≤
      C * (⟪P (m + (K + 1)), f⟫_ℝ ^ 2 * lam (m + (K + 1)) ^ (-t)) := fun m ↦ by
    set j := m + (K + 1)
    have hrpow_mono : (c₂ * Real.exp (-c * (j : ℝ) ^ α)) ^ (-t) ≤ lam j ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos (hlam_pos j) (hlam_le j) (by linarith)
    have hexp_id : (c₂ * Real.exp (-c * (j : ℝ) ^ α)) ^ (-t) =
        c₂ ^ (-t) * Real.exp (c * t * (j : ℝ) ^ α) := by
      rw [Real.mul_rpow hc₂.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
    have hexp_le : Real.exp (c * t * ((K + 1 : ℕ) : ℝ) ^ α) ≤ Real.exp (c * t * (j : ℝ) ^ α) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_add_left (K + 1) m) hα.le) (mul_nonneg hc.le ht.le))
    have hc_inv : c₂ ^ t * c₂ ^ (-t) = 1 := by
      rw [← Real.rpow_add hc₂, add_neg_cancel, Real.rpow_zero]
    have hexp_inv : Real.exp (-c * t * ((K + 1 : ℕ) : ℝ) ^ α) *
        Real.exp (c * t * ((K + 1 : ℕ) : ℝ) ^ α) = 1 := by
      rw [← Real.exp_add, show -c * t * ((K + 1 : ℕ) : ℝ) ^ α +
        c * t * ((K + 1 : ℕ) : ℝ) ^ α = 0 by ring, Real.exp_zero]
    have hprod : 1 ≤ C * lam j ^ (-t) := by
      calc (1 : ℝ)
          = (c₂ ^ t * c₂ ^ (-t)) * (Real.exp (-c * t * ((K + 1 : ℕ) : ℝ) ^ α) *
              Real.exp (c * t * ((K + 1 : ℕ) : ℝ) ^ α)) := by rw [hc_inv, hexp_inv, mul_one]
        _ ≤ (c₂ ^ t * c₂ ^ (-t)) * (Real.exp (-c * t * ((K + 1 : ℕ) : ℝ) ^ α) *
              Real.exp (c * t * (j : ℝ) ^ α)) := by gcongr
        _ = C * (c₂ ^ (-t) * Real.exp (c * t * (j : ℝ) ^ α)) := by dsimp only [C]; ring
        _ ≤ C * lam j ^ (-t) := by rw [← hexp_id]; gcongr
    calc ⟪P j, f⟫_ℝ ^ 2 = ⟪P j, f⟫_ℝ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ⟪P j, f⟫_ℝ ^ 2 * (C * lam j ^ (-t)) := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = C * (⟪P j, f⟫_ℝ ^ 2 * lam j ^ (-t)) := by ring
  have hsum_le := htail_summ.tsum_le_tsum hpt
    (((summable_nat_add_iff (K + 1)).mpr hsumm).mul_left C)
  rw [tsum_mul_left] at hsum_le
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range (K + 1), ⟪P j, f⟫_ℝ ^ 2 * lam j ^ (-t) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hlam_pos j).le _)
  have htail_ellip : ∑' m : ℕ, ⟪P (m + (K + 1)), f⟫_ℝ ^ 2 * lam (m + (K + 1)) ^ (-t) ≤ R ^ 2 :=
    by linarith [hsumm.sum_add_tsum_nat_add (K + 1)]
  calc ∑' m : ℕ, ⟪P (m + (K + 1)), f⟫_ℝ ^ 2
      ≤ C * ∑' m : ℕ, ⟪P (m + (K + 1)), f⟫_ℝ ^ 2 * lam (m + (K + 1)) ^ (-t) := hsum_le
    _ ≤ C * R ^ 2 := mul_le_mul_of_nonneg_left htail_ellip (by positivity)
    _ = c₂ ^ t * R ^ 2 * Real.exp (-c * t * ((K + 1 : ℕ) : ℝ) ^ α) := by dsimp only [C]; ring


/-- **Unitary invariance and exact Parseval formula for estimator variance
(`\label{sec:bias_variance}`, Section 9.2)**: for every $g \in G$, the variance term of
`twinProjectionEstimator` on transported i.i.d. observations `fun i ω ↦ g • X i ω` equals the
base variance $\frac{1}{n} \sum_{k=0}^K \left(\int_E \varphi_k^2 f\,\mathrm{d}\mu -
\theta_k^2\right)$. -/
theorem twinProjectionEstimator_variance_eq {G E Ω κ : Type*} [Group G] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {φ φ_g : ℕ → E → ℝ} {g : G} (K : ℕ)
    (horth : MeasureTheory.IsL2OrthonormalOn φ (Finset.range (K + 1)) μ)
    (hφ : ∀ k y, φ_g k y = Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * φ k (g⁻¹ • y))
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {X : κ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hJ : ∀ i ω, 0 < MeasureTheory.pushforwardJacobian μ g (g • X i ω))
    (hφQ : ∀ k ∈ Finset.range (K + 1),
      MemLp (φ k) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))) :
    ∫ ω, (∫ y, (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g K
        (fun i ↦ g • X i ω) y -
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) *
        (∑ k ∈ Finset.range (K + 1), (∫ z, f z * φ k z ∂μ) * φ k (g⁻¹ • y))) ^ 2 ∂μ) ∂P =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        ∑ k ∈ Finset.range (K + 1), (∫ y, φ k y ^ 2 * f y ∂μ - (∫ y, f y * φ k y ∂μ) ^ 2) := by
  let fK : E → ℝ := fun x ↦ ∑ k ∈ Finset.range (K + 1), (∫ z, f z * φ k z ∂μ) * φ k x
  have hfK_lp : MemLp fK 2 μ :=
    memLp_finsetSum (Finset.range (K + 1)) fun k hk ↦ (horth.memLp hk).const_mul _
  have h_inner : ∀ ω : Ω,
      ∫ y, (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g K
          (fun i ↦ g • X i ω) y -
        Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * fK (g⁻¹ • y)) ^ 2 ∂μ =
      ∑ k ∈ Finset.range (K + 1),
        (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k -
          ∫ z, f z * φ k z ∂μ) ^ 2 := fun ω ↦ by
    rw [integral_twinProjectionEstimator_sub_sq_eq K hφ (fun i ↦ hJ i ω) fK,
      MeasureTheory.integral_projectionEstimator_sub_sq horth hfK_lp (fun i ↦ X i ω)]
    have hcoeff : ∀ k ∈ Finset.range (K + 1), ∫ z, fK z * φ k z ∂μ = ∫ z, f z * φ k z ∂μ :=
      fun k hk ↦ by
        have hint : ∀ j ∈ Finset.range (K + 1),
            Integrable (fun z ↦ (∫ w, f w * φ j w ∂μ) * (φ j z * φ k z)) μ := fun j hj ↦
          ((horth.memLp hj).integrable_mul (horth.memLp hk)).const_mul _
        have hexp : (fun z ↦ fK z * φ k z) =
            fun z ↦ ∑ j ∈ Finset.range (K + 1), (∫ w, f w * φ j w ∂μ) * (φ j z * φ k z) :=
          funext fun z ↦ by
            dsimp only [fK]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
        rw [hexp, integral_finsetSum (Finset.range (K + 1)) hint]
        classical
        rw [Finset.sum_eq_single k
          (fun j hj hjk ↦ by rw [integral_const_mul, horth.integral_mul_of_ne hj hk hjk, mul_zero])
          (fun hkS ↦ (hkS hk).elim), integral_const_mul,
          show (fun z ↦ φ k z * φ k z) = fun z ↦ φ k z ^ 2 from funext fun z ↦ (sq (φ k z)).symm,
          horth.integral_sq hk, mul_one]
    have hbias0 :
        ∫ z, fK z ^ 2 ∂μ - ∑ k ∈ Finset.range (K + 1), (∫ z, fK z * φ k z ∂μ) ^ 2 = 0 := by
      rw [← MeasureTheory.integral_sub_orthogonalProjection_sq horth hfK_lp]
      have hzero : (fun z ↦ (fK z - ∑ j ∈ Finset.range (K + 1),
          (∫ w, fK w * φ j w ∂μ) * φ j z) ^ 2) = fun _ ↦ 0 := funext fun z ↦ by
        have hproj : ∑ j ∈ Finset.range (K + 1), (∫ w, fK w * φ j w ∂μ) * φ j z = fK z := by
          dsimp only [fK]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [hcoeff j hj]
        rw [hproj, sub_self, sq, mul_zero]
      rw [hzero, integral_zero]
    rw [hbias0, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k hk]
  have hint_k : ∀ k ∈ Finset.range (K + 1), Integrable
      (fun ω ↦ (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k -
        ∫ z, f z * φ k z ∂μ) ^ 2) P := fun k hk ↦
    ((MeasureTheory.memLp_empiricalFourierCoeff (φ := φ) hX hmap (hφQ k hk)).sub
      (memLp_const _)).integrable_sq
  calc ∫ ω, (∫ y, (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g K
          (fun i ↦ g • X i ω) y -
        Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * fK (g⁻¹ • y)) ^ 2 ∂μ) ∂P
      = ∫ ω, ∑ k ∈ Finset.range (K + 1),
          (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k -
            ∫ z, f z * φ k z ∂μ) ^ 2 ∂P :=
        integral_congr_ae (ae_of_all P h_inner)
    _ = ∑ k ∈ Finset.range (K + 1), ∫ ω,
          (MeasureTheory.empiricalFourierCoeff φ (fun i ↦ X i ω) k -
            ∫ z, f z * φ k z ∂μ) ^ 2 ∂P :=
        integral_finsetSum (Finset.range (K + 1)) hint_k
    _ = ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (K + 1),
            (∫ y, φ k y ^ 2 * f y ∂μ - (∫ y, f y * φ k y ∂μ) ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk ↦
          MeasureTheory.integral_empiricalFourierCoeff_sub_sq
            hf_meas hf_nn hX hindep hmap (hφQ k hk)

/-- **Two-sided $O(K / n)$ variance rate (`\label{sec:bias_variance}`, Section 9.2)**:
under uniform basis bound $|\varphi_k(y)| \le B$ and nondegenerate single-sample coordinate variance
$c_{\mathrm{var}} \le \int_E \varphi_k^2 f\,\mathrm{d}\mu - \theta_k^2$, the transported estimator
variance is bounded between $c_{\mathrm{var}} \frac{K + 1}{n}$ and $B^2 \frac{K + 1}{n}$. -/
theorem twinProjectionEstimator_variance_le {G E Ω κ : Type*} [Group G] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {φ φ_g : ℕ → E → ℝ} {g : G} (K : ℕ)
    (horth : MeasureTheory.IsL2OrthonormalOn φ (Finset.range (K + 1)) μ)
    (hφ : ∀ k y, φ_g k y = Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * φ k (g⁻¹ • y))
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    {B c_var : ℝ} (hbound : ∀ k ∈ Finset.range (K + 1), ∀ y, |φ k y| ≤ B)
    (hc_var : ∀ k ∈ Finset.range (K + 1),
      c_var ≤ ∫ y, φ k y ^ 2 * f y ∂μ - (∫ y, f y * φ k y ∂μ) ^ 2)
    {X : κ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hJ : ∀ i ω, 0 < MeasureTheory.pushforwardJacobian μ g (g • X i ω)) :
    let V := ∫ ω, (∫ y, (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g K
        (fun i ↦ g • X i ω) y -
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) *
        (∑ k ∈ Finset.range (K + 1), (∫ z, f z * φ k z ∂μ) * φ k (g⁻¹ • y))) ^ 2 ∂μ) ∂P
    c_var * ((K + 1 : ℕ) : ℝ) / (Fintype.card κ : ℝ) ≤ V ∧
      V ≤ B ^ 2 * ((K + 1 : ℕ) : ℝ) / (Fintype.card κ : ℝ) := by
  intro V
  have hQ_prob := isProbabilityMeasure_withDensity_of_map hX hmap
  have hφQ : ∀ k ∈ Finset.range (K + 1),
      MemLp (φ k) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) := fun k hk ↦
    memLp_withDensity_of_abs_le hf_meas hf_nn (horth.memLp hk).aestronglyMeasurable (hbound k hk)
  have hveq := twinProjectionEstimator_variance_eq K horth hφ hf_meas hf_nn hX hindep hmap hJ hφQ
  change V = _ at hveq
  rw [hveq, div_eq_inv_mul, div_eq_inv_mul, mul_comm c_var, mul_comm (B ^ 2)]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _)),
    mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))⟩
  · calc ((K + 1 : ℕ) : ℝ) * c_var
        = ∑ _k ∈ Finset.range (K + 1), c_var := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (K + 1),
            (∫ y, φ k y ^ 2 * f y ∂μ - (∫ y, f y * φ k y ∂μ) ^ 2) :=
          Finset.sum_le_sum hc_var
  · calc ∑ k ∈ Finset.range (K + 1), (∫ y, φ k y ^ 2 * f y ∂μ - (∫ y, f y * φ k y ∂μ) ^ 2)
        ≤ ∑ _k ∈ Finset.range (K + 1), B ^ 2 := Finset.sum_le_sum fun k hk ↦ by
          linarith [integral_sq_mul_density_le hf_meas hf_nn (horth.memLp hk).aestronglyMeasurable
            (hbound k hk), sq_nonneg (∫ y, f y * φ k y ∂μ)]
      _ = ((K + 1 : ℕ) : ℝ) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma sobolev_rpow_ellipsoid_of_lambda {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (φ : ℕ → E → ℝ) (f : E → ℝ) {lam : ℕ → ℝ} {c₂ t R : ℝ} (hc₂ : 0 < c₂) (ht : 0 < t)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hsumm : Summable fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t))
    (hellip : ∑' k : ℕ, (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t) ≤ R ^ 2) :
    Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ t) ^ 2 * (∫ y, f y * φ k y ∂μ) ^ 2) ∧
      ∑' k : ℕ, (((k : ℝ) + 1) ^ t) ^ 2 * (∫ y, f y * φ k y ∂μ) ^ 2 ≤ c₂ ^ t * R ^ 2 := by
  have hpt : ∀ k : ℕ, (((k : ℝ) + 1) ^ t) ^ 2 * (∫ y, f y * φ k y ∂μ) ^ 2 ≤
      c₂ ^ t * ((∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t)) := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrpow_mono : (c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ)) ^ (-t) ≤ lam k ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos (hlam_pos k) (hlam_le k) (by linarith)
    have hrpow_id : (c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ)) ^ (-t) =
        c₂ ^ (-t) * ((k : ℝ) + 1) ^ (2 * t) := by
      rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg hk_pos.le _), ← Real.rpow_mul hk_pos.le]; ring_nf
    have hsq_rpow : (((k : ℝ) + 1) ^ t) ^ 2 = ((k : ℝ) + 1) ^ (2 * t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; ring_nf
    have hc_inv : c₂ ^ t * c₂ ^ (-t) = 1 := by
      rw [← Real.rpow_add hc₂, add_neg_cancel, Real.rpow_zero]
    calc (((k : ℝ) + 1) ^ t) ^ 2 * (∫ y, f y * φ k y ∂μ) ^ 2
        = c₂ ^ t * (c₂ ^ (-t) * ((k : ℝ) + 1) ^ (2 * t)) * (∫ y, f y * φ k y ∂μ) ^ 2 := by
          rw [hsq_rpow, ← mul_assoc, hc_inv, one_mul]
      _ ≤ c₂ ^ t * lam k ^ (-t) * (∫ y, f y * φ k y ∂μ) ^ 2 := by rw [← hrpow_id]; gcongr
      _ = c₂ ^ t * ((∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t)) := by ring
  have hsob_summ : Summable
      (fun k : ℕ ↦ (((k : ℝ) + 1) ^ t) ^ 2 * (∫ y, f y * φ k y ∂μ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hpt
      (hsumm.mul_left (c₂ ^ t))
  refine ⟨hsob_summ, ?_⟩
  have hsum_le := hsob_summ.tsum_le_tsum hpt (hsumm.mul_left (c₂ ^ t))
  rw [tsum_mul_left] at hsum_le
  exact hsum_le.trans (mul_le_mul_of_nonneg_left hellip (by positivity))

private lemma integral_sqrt_twinProjectionEstimator_sub_le {G E Ω κ : Type*} [Group G]
    [MeasurableSpace E] [MulAction G E] [MeasurableConstSMul G E] [MeasurableSpace Ω] [Fintype κ]
    [Nonempty κ] {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ φ_g : ℕ → E → ℝ} {g : G} {N : ℕ}
    (hN_pos : 0 < N) (horth : MeasureTheory.IsL2OrthonormalOn φ (Finset.range N) μ)
    (hφ : ∀ k y, φ_g k y = Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * φ k (g⁻¹ • y))
    {f : E → ℝ} (hf : MemLp f 2 μ)
    (hφQ : ∀ j ∈ Finset.range N,
      MemLp (φ j) 2 (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))))
    {X : κ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hJ : ∀ i ω, 0 < MeasureTheory.pushforwardJacobian μ g (g • X i ω))
    {t C : ℝ} (hC : 0 ≤ C)
    (hmise : ∫ ω, (∫ y, (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g
        (N - 1) (fun i ↦ g • X i ω) y -
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ) ∂P ≤
      C * ((Fintype.card κ : ℝ) ^ (-2 * t / (2 * t + 1)))) :
    ∫ ω, Real.sqrt (∫ y, (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g
        (N - 1) (fun i ↦ g • X i ω) y -
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ) ∂P ≤
      Real.sqrt C * ((Fintype.card κ : ℝ) ^ (-t / (2 * t + 1))) := by
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN_pos
  set Z : Ω → ℝ := fun ω ↦ Real.sqrt (∫ y, (twinProjectionEstimator
    (MeasureTheory.pushforwardJacobian μ g) φ_g (N - 1) (fun i ↦ g • X i ω) y -
    Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ)
  have hZ2_def : (fun ω ↦ Z ω ^ 2) = fun ω ↦
      ∫ y, (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g (N - 1)
        (fun i ↦ g • X i ω) y -
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ :=
    funext fun ω ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hZ2_eq : (fun ω ↦ Z ω ^ 2) = fun ω ↦
      ∫ y, (MeasureTheory.projectionEstimator φ (Finset.range N)
        (fun i ↦ X i ω) y - f y) ^ 2 ∂μ := funext fun ω ↦ by
    rw [congrFun hZ2_def ω, integral_twinProjectionEstimator_sub_sq_eq (N - 1) hφ
      (fun i ↦ hJ i ω) f, hN_eq]
  have hZ_lp : MemLp Z 2 P := by
    have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P := by
      rw [hZ2_eq]
      simp_rw [MeasureTheory.integral_projectionEstimator_sub_sq horth hf]
      exact (integrable_const _).add (integrable_finsetSum (Finset.range N) fun j hj ↦
        ((MeasureTheory.memLp_empiricalFourierCoeff (φ := φ) hX hmap (hφQ j hj)).sub
          (memLp_const _)).integrable_sq)
    have hZ_asm : AEStronglyMeasurable Z P := by
      rw [show Z = fun ω ↦ Real.sqrt (Z ω ^ 2) from
        funext fun ω ↦ (Real.sqrt_sq (Real.sqrt_nonneg _)).symm]
      exact (Real.continuous_sqrt.aemeasurable.comp_aemeasurable
        hZ2_int.aemeasurable).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hZ_asm).mpr hZ2_int
  have hjensen : (∫ ω, Z ω ∂P) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂P := by
    set c : ℝ := ∫ ω, Z ω ∂P
    have hnn : 0 ≤ ∫ ω, (Z ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (Z ω - c) ^ 2) = fun ω ↦ Z ω ^ 2 - 2 * c * Z ω + c ^ 2 :=
      funext fun ω ↦ by ring
    have hint1 : Integrable (fun ω ↦ Z ω ^ 2 - 2 * c * Z ω) P :=
      hZ_lp.integrable_sq.sub ((hZ_lp.integrable one_le_two).const_mul (2 * c))
    rw [hexp, integral_add hint1 (integrable_const (c ^ 2)),
      integral_sub hZ_lp.integrable_sq ((hZ_lp.integrable one_le_two).const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
    dsimp only [c] at hnn; linarith
  have hrpow2 : ((Fintype.card κ : ℝ) ^ (-t / (2 * t + 1))) ^ 2 =
      (Fintype.card κ : ℝ) ^ (-2 * t / (2 * t + 1)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hsq_le : (∫ ω, Z ω ∂P) ^ 2 ≤
      (Real.sqrt C * ((Fintype.card κ : ℝ) ^ (-t / (2 * t + 1)))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC, hrpow2]
    exact hjensen.trans (by rwa [hZ2_def])
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- **Optimal truncation choice $K(n) \asymp n^{1 / (2 t + 1)}$ and invariant MISE rate
$O(n^{-2 t / (2 t + 1)})$ (`\label{sec:bias_variance}`, Section 9.3)**:
setting $N = \lceil n^{1 / (2 t + 1)} \rceil$ (so $K = N - 1$), for every $g \in G$ the transported
estimator achieves $\mathbb{E}_P\|\hat{f}_{g, K} - f^{(g)}\|_{L^2(\mu)}^2 \le
(c_2^t R^2 + 2 B^2) \, n^{-2 t / (2 t + 1)}$. -/
theorem twinProjectionEstimator_mise_optimal_rate {G E Ω κ : Type*} [Group G] [MeasurableSpace E]
    [MulAction G E] [MeasurableConstSMul G E] [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {φ φ_g : ℕ → E → ℝ} {g : G}
    (horth : ∀ N : ℕ, MeasureTheory.IsL2OrthonormalOn φ (Finset.range N) μ)
    (hφ : ∀ k y, φ_g k y = Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * φ k (g⁻¹ • y))
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    (hparseval : HasSum (fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2) (∫ y, f y ^ 2 ∂μ))
    {lam : ℕ → ℝ} {c₂ t R : ℝ} (hc₂ : 0 < c₂) (ht : 0 < t) (hR : 0 ≤ R)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hsumm : Summable fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t))
    (hellip : ∑' k : ℕ, (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t) ≤ R ^ 2)
    {B : ℝ} (hbound : ∀ k : ℕ, ∀ y, |φ k y| ≤ B)
    {X : κ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hJ : ∀ i ω, 0 < MeasureTheory.pushforwardJacobian μ g (g • X i ω)) :
    let N : ℕ := Nat.ceil ((Fintype.card κ : ℝ) ^ (1 / (2 * t + 1)))
    ∫ ω, (∫ y, (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g (N - 1)
        (fun i ↦ g • X i ω) y -
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ) ∂P ≤
      (c₂ ^ t * R ^ 2 + 2 * B ^ 2) *
        ((Fintype.card κ : ℝ) ^ (-2 * t / (2 * t + 1))) := by
  intro N
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hN_eq : (N - 1) + 1 = N :=
    Nat.sub_add_cancel (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _))
  rw [integral_congr_ae (.of_forall fun ω ↦
    (integral_twinProjectionEstimator_sub_sq_eq (N - 1) hφ (fun i ↦ hJ i ω) f).trans
      (by rw [hN_eq]))]
  obtain ⟨hsob_summ, hsob_ellip⟩ :=
    sobolev_rpow_ellipsoid_of_lambda φ f hc₂ ht hlam_pos hlam_le hsumm hellip
  exact MeasureTheory.integral_projectionEstimator_mise_le_rpow_of_sobolev horth hf_meas hf_nn hf
    hparseval ht (mul_nonneg (Real.rpow_nonneg hc₂.le _) (pow_nonneg hR 2)) hsob_summ hsob_ellip
    hbound hX hindep hmap

/-- **Optimal $L^2(\mu)$-norm rate $O(n^{-t / (2 t + 1)})$ (`\label{sec:bias_variance}`, Eq. 20)**:
by Jensen's inequality $(\mathbb{E} Z)^2 \le \mathbb{E}[Z^2]$, the expected $L^2(\mu)$ error of the
transported estimator with $N = \lceil n^{1 / (2 t + 1)} \rceil$ is at most
$\sqrt{c_2^t R^2 + 2 B^2} \, n^{-t / (2 t + 1)}$ for every $g \in G$. -/
theorem twinProjectionEstimator_l2_error_optimal_rate {G E Ω κ : Type*} [Group G]
    [MeasurableSpace E] [MulAction G E] [MeasurableConstSMul G E] [MeasurableSpace Ω] [Fintype κ]
    [Nonempty κ] {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {φ φ_g : ℕ → E → ℝ} {g : G}
    (horth : ∀ N : ℕ, MeasureTheory.IsL2OrthonormalOn φ (Finset.range N) μ)
    (hφ : ∀ k y, φ_g k y = Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * φ k (g⁻¹ • y))
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    (hparseval : HasSum (fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2) (∫ y, f y ^ 2 ∂μ))
    {lam : ℕ → ℝ} {c₂ t R : ℝ} (hc₂ : 0 < c₂) (ht : 0 < t) (hR : 0 ≤ R)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hsumm : Summable fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t))
    (hellip : ∑' k : ℕ, (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t) ≤ R ^ 2)
    {B : ℝ} (hbound : ∀ k : ℕ, ∀ y, |φ k y| ≤ B)
    {X : κ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hJ : ∀ i ω, 0 < MeasureTheory.pushforwardJacobian μ g (g • X i ω)) :
    let N : ℕ := Nat.ceil ((Fintype.card κ : ℝ) ^ (1 / (2 * t + 1)))
    ∫ ω, Real.sqrt (∫ y, (twinProjectionEstimator
        (MeasureTheory.pushforwardJacobian μ g) φ_g (N - 1) (fun i ↦ g • X i ω) y -
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ) ∂P ≤
      Real.sqrt (c₂ ^ t * R ^ 2 + 2 * B ^ 2) *
        ((Fintype.card κ : ℝ) ^ (-t / (2 * t + 1))) := by
  intro N
  have hQ_prob := isProbabilityMeasure_withDensity_of_map hX hmap
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)
  refine integral_sqrt_twinProjectionEstimator_sub_le hN_pos (horth N) hφ hf
    (fun j hj ↦ memLp_withDensity_of_abs_le hf_meas hf_nn
      ((horth N).memLp hj).aestronglyMeasurable (hbound j))
    hX hmap hJ (by positivity)
    (twinProjectionEstimator_mise_optimal_rate horth hφ hf_meas hf_nn hf hparseval hc₂ ht hR
      hlam_pos hlam_le hsumm hellip hbound hX hindep hmap hJ)

/-- **Optimal truncation choice $K(n) \asymp n^{1 / (2 t + 1)}$ and invariant MISE rate under
bounded density (`\label{sec:bias_variance}`, Section 9.3)**: replacing uniform basis boundedness
by a $\mu$-a.e. density upper bound $f \le M$ ($M \ge 0$), setting $N = \lceil n^{1 / (2 t + 1)}
\rceil$ achieves $\mathbb{E}_P\|\hat{f}_{g, N - 1} - f^{(g)}\|_{L^2(\mu)}^2 \le
(c_2^t R^2 + 2 M) \, n^{-2 t / (2 t + 1)}$ for every $g \in G$. -/
theorem twinProjectionEstimator_mise_optimal_rate_of_bdd_density {G E Ω κ : Type*} [Group G]
    [MeasurableSpace E] [MulAction G E] [MeasurableConstSMul G E] [MeasurableSpace Ω] [Fintype κ]
    [Nonempty κ] {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {φ φ_g : ℕ → E → ℝ} {g : G}
    (horth : ∀ N : ℕ, MeasureTheory.IsL2OrthonormalOn φ (Finset.range N) μ)
    (hφ : ∀ k y, φ_g k y = Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * φ k (g⁻¹ • y))
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    (hparseval : HasSum (fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2) (∫ y, f y ^ 2 ∂μ))
    {lam : ℕ → ℝ} {c₂ t R : ℝ} (hc₂ : 0 < c₂) (ht : 0 < t) (hR : 0 ≤ R)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hsumm : Summable fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t))
    (hellip : ∑' k : ℕ, (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t) ≤ R ^ 2)
    {M : ℝ} (hM : 0 ≤ M) (hf_le : ∀ᵐ y ∂μ, f y ≤ M)
    {X : κ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hJ : ∀ i ω, 0 < MeasureTheory.pushforwardJacobian μ g (g • X i ω)) :
    let N : ℕ := Nat.ceil ((Fintype.card κ : ℝ) ^ (1 / (2 * t + 1)))
    ∫ ω, (∫ y, (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g (N - 1)
        (fun i ↦ g • X i ω) y -
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ) ∂P ≤
      (c₂ ^ t * R ^ 2 + 2 * M) *
        ((Fintype.card κ : ℝ) ^ (-2 * t / (2 * t + 1))) := by
  intro N
  have hQ_prob := isProbabilityMeasure_withDensity_of_map hX hmap
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  set r : ℝ := (Fintype.card κ : ℝ) ^ (1 / (2 * t + 1))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hcard_pos _
  have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel (Nat.ceil_pos.mpr hr_pos)
  rw [integral_congr_ae (.of_forall fun ω ↦
    (integral_twinProjectionEstimator_sub_sq_eq (N - 1) hφ (fun i ↦ hJ i ω) f).trans
      (by rw [hN_eq])),
    MeasureTheory.integral_projectionEstimator_mise (horth N) hf_meas hf_nn hf hX hindep hmap
      fun k _ ↦ memLp_withDensity_of_le
        ((horth (k + 1)).memLp (Finset.self_mem_range_succ k)) hf_le]
  obtain ⟨hsob_summ, hsob_ellip⟩ :=
    sobolev_rpow_ellipsoid_of_lambda φ f hc₂ ht hlam_pos hlam_le hsumm hellip
  set θ : ℕ → ℝ := fun k ↦ ∫ y, f y * φ k y ∂μ
  change Summable fun k : ℕ ↦ (((k : ℝ) + 1) ^ t) ^ 2 * θ k ^ 2 at hsob_summ
  change ∑' k : ℕ, (((k : ℝ) + 1) ^ t) ^ 2 * θ k ^ 2 ≤ c₂ ^ t * R ^ 2 at hsob_ellip
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hpow_eq : (((N : ℝ) + 1) ^ t) ^ 2 = ((N : ℝ) + 1) ^ (2 * t) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN1_pos.le]; congr 1; push_cast; ring
  have hbias : ∫ y, f y ^ 2 ∂μ - ∑ k ∈ Finset.range N, θ k ^ 2 ≤
      c₂ ^ t * R ^ 2 * (Fintype.card κ : ℝ) ^ (-2 * t / (2 * t + 1)) := by
    rw [show ∫ y, f y ^ 2 ∂μ - ∑ k ∈ Finset.range N, θ k ^ 2 = ∑' m, θ (m + N) ^ 2 by
      linarith [hparseval.tsum_eq, hparseval.summable.sum_add_tsum_nat_add N]]
    have hle := ((summable_nat_add_iff N).mpr hparseval.summable).tsum_le_tsum (fun m : ℕ ↦ by
      have ham : ((N : ℝ) + 1) ^ t ≤ (((m + N : ℕ) : ℝ) + 1) ^ t := Real.rpow_le_rpow
        hN1_pos.le (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_left N m) 1) ht.le
      rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hN1_pos t)),
        mul_comm (θ (m + N) ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [Real.rpow_pos_of_pos hN1_pos t]) ham) (sq_nonneg _))
      (((summable_nat_add_iff N).mpr hsob_summ).mul_right ((((N : ℝ) + 1) ^ t) ^ 2)⁻¹)
    rw [tsum_mul_right, ← div_eq_mul_inv, hpow_eq] at hle
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, (((k : ℝ) + 1) ^ t) ^ 2 * θ k ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have htail_le : ∑' m, θ (m + N) ^ 2 ≤ c₂ ^ t * R ^ 2 / ((N : ℝ) + 1) ^ (2 * t) :=
      hle.trans (div_le_div_of_nonneg_right
        (by linarith [hsob_summ.sum_add_tsum_nat_add N]) (by positivity))
    refine htail_le.trans ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg hN1_pos.le,
      show (Fintype.card κ : ℝ) ^ (-2 * t / (2 * t + 1)) = r ^ (-(2 * t)) from by
        rw [← Real.rpow_mul hcard_pos.le]; congr 1; ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr_pos
      (by linarith [Nat.le_ceil r]) (by linarith))
      (mul_nonneg (Real.rpow_nonneg hc₂.le _) (pow_nonneg hR 2))
  have hvar := bdd_density_variance_sum_le (κ := κ) horth hf_nn hf hf_le N
  have hterm2 : M * (N : ℝ) / (Fintype.card κ : ℝ) ≤
      2 * M * (Fintype.card κ : ℝ) ^ (-2 * t / (2 * t + 1)) := by
    have h1 : (1 : ℝ) ≤ r := Real.one_le_rpow
      (by exact_mod_cast Fintype.card_pos (α := κ)) (by positivity)
    have hr_div : r / (Fintype.card κ : ℝ) = (Fintype.card κ : ℝ) ^ (-2 * t / (2 * t + 1)) := by
      rw [show r / (Fintype.card κ : ℝ) = r / (Fintype.card κ : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hcard_pos]
      congr 1; rw [div_sub_one (by linarith)]; ring
    calc M * (N : ℝ) / (Fintype.card κ : ℝ)
        ≤ M * (2 * r) / (Fintype.card κ : ℝ) := by gcongr; linarith [Nat.ceil_lt_add_one hr_pos.le]
      _ = 2 * M * (Fintype.card κ : ℝ) ^ (-2 * t / (2 * t + 1)) := by rw [← hr_div]; ring
  change (∫ y, f y ^ 2 ∂μ - ∑ k ∈ Finset.range N, θ k ^ 2) +
    ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (∫ y, φ k y ^ 2 * f y ∂μ - θ k ^ 2) ≤ _
  change ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
    ∑ k ∈ Finset.range N, (∫ y, φ k y ^ 2 * f y ∂μ - θ k ^ 2) ≤ _ at hvar
  linarith

/-- **Optimal $L^2(\mu)$-norm rate under bounded density (`\label{sec:bias_variance}`, Eq. 20)**:
by Jensen's inequality $(\mathbb{E} Z)^2 \le \mathbb{E}[Z^2]$, under a $\mu$-a.e. density upper
bound $f \le M$ ($M \ge 0$), the expected $L^2(\mu)$ error with $N = \lceil n^{1 / (2 t + 1)}
\rceil$ is at most $\sqrt{c_2^t R^2 + 2 M} \, n^{-t / (2 t + 1)}$ for every $g \in G$. -/
theorem twinProjectionEstimator_l2_error_optimal_rate_of_bdd_density {G E Ω κ : Type*} [Group G]
    [MeasurableSpace E] [MulAction G E] [MeasurableConstSMul G E] [MeasurableSpace Ω] [Fintype κ]
    [Nonempty κ] {μ : Measure E} [SigmaFinite μ] [IsSMulQuasiInvariant G E μ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {φ φ_g : ℕ → E → ℝ} {g : G}
    (horth : ∀ N : ℕ, MeasureTheory.IsL2OrthonormalOn φ (Finset.range N) μ)
    (hφ : ∀ k y, φ_g k y = Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * φ k (g⁻¹ • y))
    {f : E → ℝ} (hf_meas : AEMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf : MemLp f 2 μ)
    (hparseval : HasSum (fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2) (∫ y, f y ^ 2 ∂μ))
    {lam : ℕ → ℝ} {c₂ t R : ℝ} (hc₂ : 0 < c₂) (ht : 0 < t) (hR : 0 ≤ R)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ c₂ * ((k : ℝ) + 1) ^ (-2 : ℝ))
    (hsumm : Summable fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t))
    (hellip : ∑' k : ℕ, (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-t) ≤ R ^ 2)
    {M : ℝ} (hM : 0 ≤ M) (hf_le : ∀ᵐ y ∂μ, f y ≤ M)
    {X : κ → Ω → E} (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise fun i i' ↦ IndepFun (X i) (X i') P)
    (hmap : ∀ i, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
    (hJ : ∀ i ω, 0 < MeasureTheory.pushforwardJacobian μ g (g • X i ω)) :
    let N : ℕ := Nat.ceil ((Fintype.card κ : ℝ) ^ (1 / (2 * t + 1)))
    ∫ ω, Real.sqrt (∫ y, (twinProjectionEstimator
        (MeasureTheory.pushforwardJacobian μ g) φ_g (N - 1) (fun i ↦ g • X i ω) y -
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ) ∂P ≤
      Real.sqrt (c₂ ^ t * R ^ 2 + 2 * M) *
        ((Fintype.card κ : ℝ) ^ (-t / (2 * t + 1))) := by
  intro N
  have hQ_prob := isProbabilityMeasure_withDensity_of_map hX hmap
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)
  refine integral_sqrt_twinProjectionEstimator_sub_le hN_pos (horth N) hφ hf
    (fun j _ ↦ memLp_withDensity_of_le ((horth (j + 1)).memLp (Finset.self_mem_range_succ j))
      hf_le)
    hX hmap hJ (by positivity)
    (twinProjectionEstimator_mise_optimal_rate_of_bdd_density horth hφ hf_meas hf_nn hf hparseval
      hc₂ ht hR hlam_pos hlam_le hsumm hellip hM hf_le hX hindep hmap hJ)

/-- **Unconditional non-vacuity witness for
`twinProjectionEstimator_mise_optimal_rate_of_bdd_density`**: instantiated on
`orthonormalHermitePoly`, `μ = gaussianReal 0 1`, `PosDilationGroup` (`g = ⟨2, by norm_num⟩`),
`f = 1`, `s = 1`, `R = 2`, `M = 1`, and `Fin 2`. -/
theorem twinProjectionEstimator_mise_optimal_rate_of_bdd_density_nonvacuity_witness :
    let μ : Measure ℝ := gaussianReal 0 1
    let g : PosDilationGroup := ⟨2, by norm_num⟩
    let φ : ℕ → ℝ → ℝ := fun k y ↦ (orthonormalHermitePoly k).eval y
    let φ_g : ℕ → ℝ → ℝ := fun k y ↦
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * φ k (g⁻¹ • y)
    let f : ℝ → ℝ := fun _ ↦ 1
    let lam : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)
    let S := {x : ℝ // 0 < MeasureTheory.pushforwardJacobian μ g (g • x)}
    let P : Measure (Fin 2 → S) := Measure.pi (fun _ : Fin 2 ↦ μ.comap Subtype.val)
    let X : Fin 2 → (Fin 2 → S) → ℝ := fun i ω ↦ (ω i).1
    let N : ℕ := Nat.ceil ((Fintype.card (Fin 2) : ℝ) ^ (1 / (2 * (1 : ℝ) + 1)))
    (∀ K : ℕ, MeasureTheory.IsL2OrthonormalOn φ (Finset.range K) μ) ∧
    (∀ k y, φ_g k y = Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * φ k (g⁻¹ • y)) ∧
    HasSum (fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2) (∫ y, f y ^ 2 ∂μ) ∧
    (∀ k, 0 < lam k) ∧
    (∀ k, lam k ≤ (1 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ)) ∧
    Summable (fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-(1 : ℝ))) ∧
    (∑' k : ℕ, (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ 2) ∧
    (∀ᵐ y ∂μ, f y ≤ (1 : ℝ)) ∧
    IsProbabilityMeasure P ∧
    (Pairwise fun i i' : Fin 2 ↦ IndepFun (X i) (X i') P) ∧
    (∀ i : Fin 2, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) ∧
    (∀ (i : Fin 2) (ω : Fin 2 → S), 0 < MeasureTheory.pushforwardJacobian μ g (g • X i ω)) ∧
    ∫ ω, (∫ y, (twinProjectionEstimator (MeasureTheory.pushforwardJacobian μ g) φ_g (N - 1)
        (fun i ↦ g • X i ω) y -
      Real.sqrt (MeasureTheory.pushforwardJacobian μ g y) * f (g⁻¹ • y)) ^ 2 ∂μ) ∂P ≤
      ((1 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ 2 + 2 * (1 : ℝ)) *
        ((Fintype.card (Fin 2) : ℝ) ^ (-2 * (1 : ℝ) / (2 * (1 : ℝ) + 1))) := by
  intro μ g φ φ_g f lam S P X N
  have hP := isOrthonormalPolySystem_orthonormalHermitePoly
  have horth : ∀ K : ℕ, MeasureTheory.IsL2OrthonormalOn φ (Finset.range K) μ := fun K ↦
    isL2OrthonormalOn_eval_of_isOrthonormalPolySystem hP (Finset.range K)
  have hcoeff (k : ℕ) : ∫ y, f y * φ k y ∂μ = if k = 0 then 1 else 0 := by
    rw [show (fun y : ℝ ↦ f y * φ k y) =
        fun y ↦ (orthonormalHermitePoly 0).eval y * (orthonormalHermitePoly k).eval y from
      funext fun y ↦ by simp [f, φ, eval_orthonormalHermitePoly, TauCeti.eval_hermiteℝ],
      ← polyInner_def, hP.polyInner_eq 0 k]
    by_cases hk : k = 0 <;> simp [hk, eq_comm]
  have hlam_pos : ∀ k : ℕ, 0 < lam k := fun k ↦ Real.rpow_pos_of_pos (by positivity) _
  have hlam_le : ∀ k : ℕ, lam k ≤ (1 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ) := fun k ↦ by rw [one_mul]
  have hterm : HasSum (fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2 * lam k ^ (-(1 : ℝ))) 1 := by
    convert hasSum_ite_eq 0 (1 : ℝ) using 1
    ext k; rw [hcoeff k]; split_ifs with hk <;> simp [hk, lam]
  have hparseval : HasSum (fun k : ℕ ↦ (∫ y, f y * φ k y ∂μ) ^ 2) (∫ y, f y ^ 2 ∂μ) := by
    rw [show ∫ y, f y ^ 2 ∂μ = 1 by simp [f, μ]]
    convert hasSum_ite_eq 0 (1 : ℝ) using 1
    ext k; rw [hcoeff k]; split_ifs with hk <;> simp
  have hmap_comap : Measure.map (Subtype.val : S → ℝ) (μ.comap Subtype.val) = μ :=
    ((MeasurableEmbedding.subtype_coe (measurableSet_lt measurable_const
      ((MeasureTheory.measurable_pushforwardJacobian μ g).comp
        (measurable_const_smul g)))).map_comap μ).trans
      (by
        rw [Subtype.range_coe_subtype]
        exact Measure.restrict_eq_self_of_ae_mem
          ((IsSMulQuasiInvariant.quasiMeasurePreserving_smul μ g).tendsto_ae.eventually
            (MeasureTheory.pushforwardJacobian_pos_ae μ g)))
  have : IsProbabilityMeasure (μ.comap (Subtype.val : S → ℝ)) := ⟨by
    rw [← Set.preimage_univ (f := (Subtype.val : S → ℝ)),
      ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, hmap_comap, measure_univ]⟩
  have hindep : Pairwise fun i i' : Fin 2 ↦ IndepFun (X i) (X i') P := fun _ _ hij ↦
    ((ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ.comap Subtype.val)
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hij).comp
      measurable_subtype_coe measurable_subtype_coe
  have hmap : ∀ i : Fin 2, P.map (X i) = μ.withDensity (fun y ↦ ENNReal.ofReal (f y)) :=
    fun i ↦ by
      rw [show X i = Subtype.val ∘ (fun ω : Fin 2 → S ↦ ω i) from rfl,
        ← Measure.map_map measurable_subtype_coe (measurable_pi_apply i),
        (MeasureTheory.measurePreserving_eval
          (fun _ : Fin 2 ↦ μ.comap Subtype.val) i).map_eq, hmap_comap]
      simp [f]
  exact ⟨horth, fun _ _ ↦ rfl, hparseval, hlam_pos, hlam_le, hterm.summable,
    hterm.tsum_eq.le.trans (by norm_num), ae_of_all _ fun _ ↦ le_rfl, inferInstance, hindep, hmap,
    fun i ω ↦ (ω i).2, twinProjectionEstimator_mise_optimal_rate_of_bdd_density horth
      (fun _ _ ↦ rfl) aemeasurable_const (ae_of_all _ fun _ ↦ zero_le_one) (memLp_const 1)
      hparseval (by norm_num) (by norm_num) (by norm_num) hlam_pos hlam_le hterm.summable
      (hterm.tsum_eq.le.trans (by norm_num)) (by norm_num) (ae_of_all _ fun _ ↦ le_rfl)
      (fun i ↦ (measurable_subtype_coe.comp (measurable_pi_apply i)).aemeasurable)
      hindep hmap fun i ω ↦ (ω i).2⟩

end BiasVarianceAnalysis

end Papers.arxiv_2512_13073

end
