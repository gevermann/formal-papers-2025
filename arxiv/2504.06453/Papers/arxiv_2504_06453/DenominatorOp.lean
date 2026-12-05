module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06453.MixingAssumptions

import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Quantitative Variance, Lower-Tail, and Stochastic-Order Bounds for the NW Denominator

This module establishes the $L^p$ spatial-kernel moment bounds, Davydov $\beta$-mixing variance
bounds, Chebyshev lower-tail probability estimates, and uniform as well as pointwise stochastic
boundedness `nwJ⁻¹ = O_P(1)` for the normalized Nadaraya–Watson denominator `nwJ` of locally
stationary functional time series under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.06453».measurable_scaledKernel_typeII`,
  `Papers.«arxiv-2504.06453».memLp_scaledKernel_typeII`,
  `Papers.«arxiv-2504.06453».eLpNorm_scaledKernel_typeII_le_at_zero`,
  `Papers.«arxiv-2504.06453».eLpNorm_scaledKernel_typeII_le`: measurability, `MemLp` membership,
  uniform `K₂ 0` `L^p` bound, and refined small-ball `L^p` bound for Type-II spatial kernel terms.
* `Papers.«arxiv-2504.06453».memLp_nwJ`, `Papers.«arxiv-2504.06453».variance_nwJ_le`,
  `Papers.«arxiv-2504.06453».eventually_variance_nwJ_le`: explicit finite-sample and asymptotic
  `O(1 / (T h² φ(h)²))` Davydov $\beta$-mixing variance bounds for `nwJ`.
* `Papers.«arxiv-2504.06453».eventually_measureReal_nwJ_lt_le`,
  `Papers.«arxiv-2504.06453».nwDenomSum_pos_iff_nwJ_pos`,
  `Papers.«arxiv-2504.06453».abs_cdf_nwCondMeasure_sub_le_of_le_nwJ`: Chebyshev lower-tail bound on
  `{nwJ < c₀ / 8}` and good-event CDF ratio bound.
* `Papers.«arxiv-2504.06453».InteriorSTParam`,
  `Papers.«arxiv-2504.06453».isUniformBigOInProbability_nwJ_inv`,
  `Papers.«arxiv-2504.06453».isAsymptoticBigOInProbability_nwJ_inv`: uniform interior and pointwise
  `O_P(1)` bounds for `nwJ⁻¹`.

## Source correspondence

Corresponds to `wasslsfts.tex` (`arXiv:2504.06453v1`):
* Appendix B, Proposition 4 (`\label{lemma: J1 is Op(1)}`, lines 822–827) and Eq.
  (`\label{eqn: J inv Op1}`, lines 868–872).
* Appendix C.2, Proof of Proposition 4 (`\label{Appendix: Proof of J1 is Op(1)}`,
  lines 997–1057).

## Formalization notes

Proposition 4 in `wasslsfts.tex` states `J_{t,T}⁻¹ = O_P(1)` citing only Assumptions 1–4 while
invoking a mixing concentration bound in its proof (line 999) and Ferraty–Vieu's volumetric
small-ball integral bound (lines 1043–1049); Assumption 6 (`IsArithmeticBetaMixing`) and
`HasVolumetricSmallBall` are included explicitly here so `𝔼[J_{t,T}]` stays uniformly positive and
`Var(J_{t,T})` vanishes as `√T h_T φ(h_T) → ∞`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2504_06453

/-! ### 1. Measurability, `MemLp`, and `L^p` Bounds for Spatial Kernel Terms -/

section SpatialKernelLp

variable {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]

/-- Composition of a rescaled Type-II spatial kernel with `dist x (Z ·)` is Borel measurable
whenever `Z` is measurable. -/
theorem measurable_scaledKernel_typeII {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {Z : Ω₀ → ℋ} (hZ : Measurable Z) (h : ℝ) (x : ℋ) :
    Measurable fun ω ↦ scaledKernel K₂ h (dist x (Z ω)) :=
  hK₂.measurable.comp (((continuous_const.dist continuous_id).measurable.comp hZ).div_const h)

/-- Because a Type-II spatial kernel satisfies `0 ≤ K₂ ≤ K₂ 0`, `scaledKernel K₂ h (dist x (Z ·))`
belongs to `L^q(ν)` for every `q : ℝ≥0∞` on any finite measure space. -/
theorem memLp_scaledKernel_typeII {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : Measure Ω₀}
    [IsFiniteMeasure ν] {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {Z : Ω₀ → ℋ} (hZ : Measurable Z) (h : ℝ) (x : ℋ) (q : ℝ≥0∞) :
    MemLp (fun ω ↦ scaledKernel K₂ h (dist x (Z ω))) q ν := by
  refine MemLp.of_bound (measurable_scaledKernel_typeII hK₂ hZ h x).aestronglyMeasurable (K₂ 0)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [scaledKernel_apply, Real.norm_of_nonneg (hK₂.nonneg _)]
  exact hK₂.le_at_zero _

private lemma eLpNorm_scaledKernel_typeII_toReal_eq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {Z : Ω₀ → ℋ} (hZ : Measurable Z) (h : ℝ) (x : ℋ) {p : ℝ} (hp : 0 < p) :
    (eLpNorm (fun ω ↦ scaledKernel K₂ h (dist x (Z ω))) (ENNReal.ofReal p) ν).toReal =
      (∫ ω, (scaledKernel K₂ h (dist x (Z ω))) ^ p ∂ν) ^ (1 / p) := by
  let f : Ω₀ → ℝ := fun ω ↦ scaledKernel K₂ h (dist x (Z ω))
  have hf_meas : Measurable f := measurable_scaledKernel_typeII hK₂ hZ h x
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ by
    dsimp only [f]; rw [scaledKernel_apply]; exact hK₂.nonneg _
  have hf_rpow_meas : Measurable fun ω ↦ (f ω) ^ p := hf_meas.pow_const p
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.toReal_rpow]
  congr 1
  rw [lintegral_congr fun ω ↦ by
      rw [Real.eNorm_of_nonneg (hf_nn ω), ENNReal.ofReal_rpow_of_nonneg (hf_nn ω) hp.le],
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hf_nn ω) p)
      hf_rpow_meas.aestronglyMeasurable]

private lemma integrable_scaledKernel_typeII_rpow {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsFiniteMeasure ν] {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {Z : Ω₀ → ℋ} (hZ : Measurable Z) (h : ℝ) (x : ℋ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω ↦ (scaledKernel K₂ h (dist x (Z ω))) ^ p) ν := by
  have hf_meas : Measurable fun ω ↦ (scaledKernel K₂ h (dist x (Z ω))) ^ p :=
    (measurable_scaledKernel_typeII hK₂ hZ h x).pow_const p
  refine (integrable_const ((K₂ 0) ^ p)).mono' hf_meas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hf_nn : 0 ≤ scaledKernel K₂ h (dist x (Z ω)) := by
    rw [scaledKernel_apply]; exact hK₂.nonneg _
  have hf_le : scaledKernel K₂ h (dist x (Z ω)) ≤ K₂ 0 := by
    rw [scaledKernel_apply]; exact hK₂.le_at_zero _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hf_nn p)]
  exact Real.rpow_le_rpow hf_nn hf_le hp

/-- Uniform pointwise-induced `L^p` upper bound for a Type-II spatial kernel on a probability
space: for `1 ≤ p`, `‖K_{h,2}(dist x (Z ·))‖_{L^p(ν)} ≤ K₂ 0`. -/
theorem eLpNorm_scaledKernel_typeII_le_at_zero {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν]
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {Z : Ω₀ → ℋ} (hZ : Measurable Z) (h : ℝ) (x : ℋ) {p : ℝ} (hp : 1 ≤ p) :
    (eLpNorm (fun ω ↦ scaledKernel K₂ h (dist x (Z ω))) (ENNReal.ofReal p) ν).toReal ≤ K₂ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [eLpNorm_scaledKernel_typeII_toReal_eq ν hK₂ hZ h x hp_pos]
  have hint : Integrable (fun ω ↦ (scaledKernel K₂ h (dist x (Z ω))) ^ p) ν :=
    integrable_scaledKernel_typeII_rpow hK₂ hZ h x hp_pos.le
  have hint_le : (∫ ω, (scaledKernel K₂ h (dist x (Z ω))) ^ p ∂ν) ≤ (K₂ 0) ^ p := by
    refine (integral_mono hint (integrable_const ((K₂ 0) ^ p)) fun ω ↦ ?_).trans_eq ?_
    · rw [scaledKernel_apply]
      exact Real.rpow_le_rpow (hK₂.nonneg _) (hK₂.le_at_zero _) hp_pos.le
    · rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hint_nn : 0 ≤ ∫ ω, (scaledKernel K₂ h (dist x (Z ω))) ^ p ∂ν :=
    integral_nonneg fun ω ↦ by
      rw [scaledKernel_apply]; exact Real.rpow_nonneg (hK₂.nonneg _) p
  calc (∫ ω, (scaledKernel K₂ h (dist x (Z ω))) ^ p ∂ν) ^ (1 / p)
      ≤ ((K₂ 0) ^ p) ^ (1 / p) := Real.rpow_le_rpow hint_nn hint_le (by positivity)
    _ = K₂ 0 := by
        rw [← Real.rpow_mul hK₂.pos_zero.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Small-ball `L^p` upper bound for Type-II spatial kernel evaluations on a locally stationary
array: for `1 ≤ ρ`, `x ∈ S`, `h ∈ (0, h₀]`, and `1 ≤ p`,
`‖K_{h,2}(dist x (X_{a,T}))‖_{L^p(μ T)}` is bounded by
`(K₂ 0) ^ (1 - 1 / p) * ((L₂ * C_U ^ (1 / ρ)) / (T * h) + K₂ 0 * C_high * φ h * ψ x) ^ (1 / p)`. -/
theorem eLpNorm_scaledKernel_typeII_le
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    {x : ℋ} (hx : x ∈ S) {h : ℝ} (hh : h ∈ Set.Ioc 0 h₀)
    {p : ℝ} (hp : 1 ≤ p) (T : ℕ) (a : Fin T) :
    (eLpNorm (fun ω ↦ scaledKernel K₂ h (dist x (X T a ω))) (ENNReal.ofReal p) (μ T)).toReal ≤
      (K₂ 0) ^ (1 - 1 / p) *
        ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h) + K₂ 0 * C_high * φ h * ψ x) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hX := hls.measurable_X T a
  let f : Ω T → ℝ := fun ω ↦ scaledKernel K₂ h (dist x (X T a ω))
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ by
    dsimp only [f]; rw [scaledKernel_apply]; exact hK₂.nonneg _
  have hf_le : ∀ ω, f ω ≤ K₂ 0 := fun ω ↦ by
    dsimp only [f]; rw [scaledKernel_apply]; exact hK₂.le_at_zero _
  have hf_int : Integrable f (μ T) :=
    (memLp_scaledKernel_typeII hK₂ hX h x 1).integrable le_rfl
  have hfp_int : Integrable (fun ω ↦ (f ω) ^ p) (μ T) :=
    integrable_scaledKernel_typeII_rpow hK₂ hX h x hp_pos.le
  have hpt : ∀ ω, (f ω) ^ p ≤ (K₂ 0) ^ (p - 1) * f ω := fun ω ↦ by
    rcases eq_or_lt_of_le (hf_nn ω) with h0 | hpos
    · rw [← h0, Real.zero_rpow hp_pos.ne', mul_zero]
    · calc (f ω) ^ p = (f ω) ^ (p - 1) * f ω := by
            conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        _ ≤ (K₂ 0) ^ (p - 1) * f ω :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hpos.le (hf_le ω) (sub_nonneg.mpr hp)) hpos.le
  have hint_p : (∫ ω, (f ω) ^ p ∂(μ T)) ≤ (K₂ 0) ^ (p - 1) * ∫ ω, f ω ∂(μ T) :=
    (integral_mono hfp_int (hf_int.const_mul _) hpt).trans_eq (integral_const_mul _ _)
  have hEK : ∫ ω, f ω ∂(μ T) ≤
      (L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h) + K₂ 0 * C_high * φ h * ψ x :=
    expected_kernel2_le hls hρ hK₂ hsb hx hh T a
  have hEK_nn : 0 ≤ ∫ ω, f ω ∂(μ T) := integral_nonneg hf_nn
  have hB_nn : 0 ≤ (L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h) + K₂ 0 * C_high * φ h * ψ x :=
    hEK_nn.trans hEK
  have hint_B : (∫ ω, (f ω) ^ p ∂(μ T)) ≤
      (K₂ 0) ^ (p - 1) * ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h) + K₂ 0 * C_high * φ h * ψ x) :=
    hint_p.trans (mul_le_mul_of_nonneg_left hEK (Real.rpow_nonneg hK₂.pos_zero.le _))
  have hint_p_nn : 0 ≤ ∫ ω, (f ω) ^ p ∂(μ T) :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nn ω) p
  rw [eLpNorm_scaledKernel_typeII_toReal_eq (μ T) hK₂ hX h x hp_pos]
  calc (∫ ω, (f ω) ^ p ∂(μ T)) ^ (1 / p)
      ≤ ((K₂ 0) ^ (p - 1) *
          ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h) + K₂ 0 * C_high * φ h * ψ x)) ^ (1 / p) :=
        Real.rpow_le_rpow hint_p_nn hint_B (by positivity)
    _ = ((K₂ 0) ^ (p - 1)) ^ (1 / p) *
          ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h) + K₂ 0 * C_high * φ h * ψ x) ^ (1 / p) :=
        Real.mul_rpow (Real.rpow_nonneg hK₂.pos_zero.le _) hB_nn
    _ = (K₂ 0) ^ (1 - 1 / p) *
          ((L₂ * C_U ^ (1 / ρ)) / ((T : ℝ) * h) + K₂ 0 * C_high * φ h * ψ x) ^ (1 / p) := by
        congr 1
        rw [← Real.rpow_mul hK₂.pos_zero.le,
          show (p - 1) * (1 / p) = 1 - 1 / p by field_simp [hp_pos.ne']]

end SpatialKernelLp

/-! ### 2. Davydov $\beta$-Mixing Variance Bounds for `nwJ` -/

section VarianceBounds

variable {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]

/-- Every normalized denominator `nwJ K₁ K₂ h φh (Z ·) u x` with measurable covariates and a
Type-II spatial kernel belongs to `L^q(ν)` for all `q : ℝ≥0∞` on any finite measure space. -/
theorem memLp_nwJ {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : Measure Ω₀} [IsFiniteMeasure ν]
    (K₁ : ℝ → ℝ) {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {T : ℕ} {Z : Fin T → Ω₀ → ℋ} (hZ : ∀ a : Fin T, Measurable (Z a))
    (h φh u : ℝ) (x : ℋ) (q : ℝ≥0∞) :
    MemLp (fun ω ↦ nwJ K₁ K₂ h φh (fun a ↦ Z a ω) u x) q ν := by
  have hsum : MemLp (fun ω ↦ ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) *
      scaledKernel K₂ h (dist x (Z a ω))) q ν := by
    simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ fun a _ ↦
      (memLp_scaledKernel_typeII hK₂ (hZ a) h x q).const_mul _
  simpa only [nwJ_def, nwDenomSum_def] using hsum.const_mul (1 / ((T : ℝ) * h * φh))

/-- Finite-sample Davydov $\beta$-mixing variance bound for the normalized Nadaraya–Watson
denominator `nwJ`: uniformly over all `u ∈ ℝ` and `x ∈ ℋ`, for `1 ≤ T`, `0 < h`, and `0 < φh`,
`Var[nwJ; μ T]` is bounded by
`((L₁ * C₁ * K₂ 0) ^ 2 * (1 + 16 * ∑' k, (k + 1) ^ ζ * β(k + 1) ^ (1 - 2 / p)))`
divided by `T * h² * φh²`. -/
theorem variance_nwJ_le
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)]
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {A γ p ζ : ℝ} (hmix : IsArithmeticBetaMixing X μ A γ p ζ)
    {T : ℕ} (hT : 1 ≤ T) {h φh : ℝ} (hh : 0 < h) (hφh : 0 < φh) (u : ℝ) (x : ℋ) :
    Var[fun ω ↦ nwJ K₁ K₂ h φh (fun a ↦ X T a ω) u x; μ T] ≤
      ((L₁ * C₁ * K₂ 0) ^ 2 * (1 + 16 * ∑' k : ℕ,
        ((k + 1 : ℕ) : ℝ) ^ ζ * (arrayBetaMixing X μ (k + 1)) ^ (1 - 2 / p))) /
        ((T : ℝ) * h ^ 2 * φh ^ 2) := by
  let α : Fin T → ℝ := fun a ↦ scaledKernel K₁ h (u - rescaledTime T a)
  let g : ℋ → ℝ := fun z ↦ scaledKernel K₂ h (dist x z)
  let V : Fin T → Ω T → ℝ := fun a ↦ g ∘ X T a
  have hg_meas : Measurable g :=
    hK₂.measurable.comp ((continuous_const.dist continuous_id).measurable.div_const h)
  have hα_nn : ∀ a : Fin T, 0 ≤ α a := fun a ↦ by
    dsimp only [α]; rw [scaledKernel_apply]; exact hK₁.nonneg _
  have hα_le : ∀ a : Fin T, α a ≤ L₁ * C₁ := fun a ↦ by
    dsimp only [α]; rw [scaledKernel_apply]; exact hK₁.le_mul _
  have hL₁C₁_nn : 0 ≤ L₁ * C₁ := mul_nonneg hK₁.L₁_nonneg hK₁.C₁_pos.le
  have hV_L2 : ∀ a : Fin T, MemLp (V a) 2 (μ T) := fun a ↦
    memLp_scaledKernel_typeII hK₂ (hmix.measurable_W T a) h x 2
  have hαV_L2 : ∀ a : Fin T, MemLp (fun ω ↦ α a * V a ω) 2 (μ T) := fun a ↦
    (hV_L2 a).const_mul (α a)
  have hvar_eq : Var[fun ω ↦ nwJ K₁ K₂ h φh (fun a ↦ X T a ω) u x; μ T] =
      (1 / ((T : ℝ) * h * φh)) ^ 2 *
        ((∑ a : Fin T, α a * α a * Var[V a; μ T]) +
          ∑ a : Fin T, ∑ b ∈ Finset.univ.erase a, α a * α b * cov[V a, V b; μ T]) := by
    have hfun : (fun ω ↦ nwJ K₁ K₂ h φh (fun a ↦ X T a ω) u x) =
        fun ω ↦ (1 / ((T : ℝ) * h * φh)) * ∑ a : Fin T, α a * V a ω := by
      ext ω; simp only [nwJ_def, nwDenomSum_def, α, V, g, Function.comp_apply]
    rw [hfun, variance_const_mul, variance_fun_sum hαV_L2]
    congr 1
    have hrow : ∀ a : Fin T,
        (∑ b : Fin T, cov[fun ω ↦ α a * V a ω, fun ω ↦ α b * V b ω; μ T]) =
          α a * α a * Var[V a; μ T] +
            ∑ b ∈ Finset.univ.erase a, α a * α b * cov[V a, V b; μ T] := fun a ↦ by
      have hterm : ∀ b : Fin T,
          cov[fun ω ↦ α a * V a ω, fun ω ↦ α b * V b ω; μ T] =
            α a * α b * cov[V a, V b; μ T] := fun b ↦ by
        rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ α a * α b * cov[V a, V b; μ T])
        (Finset.mem_univ a), covariance_self (hV_L2 a).aemeasurable]
    simp_rw [hrow, Finset.sum_add_distrib]
  have hdiag : (∑ a : Fin T, α a * α a * Var[V a; μ T]) ≤
      (T : ℝ) * (L₁ * C₁ * K₂ 0) ^ 2 := by
    have hterm : ∀ a : Fin T, α a * α a * Var[V a; μ T] ≤ (L₁ * C₁ * K₂ 0) ^ 2 := fun a ↦ by
      have hV_Icc : ∀ᵐ ω ∂(μ T), V a ω ∈ Set.Icc 0 (K₂ 0) :=
        Eventually.of_forall fun ω ↦ by
          dsimp only [V, g, Function.comp_apply]
          rw [scaledKernel_apply]
          exact ⟨hK₂.nonneg _, hK₂.le_at_zero _⟩
      have hVa_var : Var[V a; μ T] ≤ (K₂ 0) ^ 2 := by
        have hpop := variance_le_sq_of_bounded hV_Icc (hV_L2 a).aemeasurable
        have hK0 : 0 ≤ K₂ 0 := hK₂.pos_zero.le
        nlinarith
      have hα_sq : α a * α a ≤ (L₁ * C₁) * (L₁ * C₁) :=
        mul_le_mul (hα_le a) (hα_le a) (hα_nn a) hL₁C₁_nn
      calc α a * α a * Var[V a; μ T]
          ≤ ((L₁ * C₁) * (L₁ * C₁)) * (K₂ 0) ^ 2 :=
            mul_le_mul hα_sq hVa_var (variance_nonneg _ _) (mul_nonneg hL₁C₁_nn hL₁C₁_nn)
        _ = (L₁ * C₁ * K₂ 0) ^ 2 := by ring
    calc (∑ a : Fin T, α a * α a * Var[V a; μ T])
        ≤ ∑ _ : Fin T, (L₁ * C₁ * K₂ 0) ^ 2 := Finset.sum_le_sum fun a _ ↦ hterm a
      _ = (T : ℝ) * (L₁ * C₁ * K₂ 0) ^ 2 := by simp
  let w : ℕ → ℝ := fun k ↦ (arrayBetaMixing X μ k) ^ (1 - 2 / p)
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦ Real.rpow_nonneg (arrayBetaMixing_nonneg X μ k) _
  have hoff_pair : ∀ (a b : Fin T),
      α a * α b * cov[V a, V b; μ T] ≤
        8 * (L₁ * C₁ * K₂ 0) ^ 2 * w (Int.natAbs ((a : ℤ) - (b : ℤ))) := fun a b ↦ by
    let k : ℕ := Int.natAbs ((a : ℤ) - (b : ℤ))
    have hp1 : 1 ≤ p := by linarith [hmix.two_lt_p]
    have hV_Lp : ∀ s : Fin T, MemLp (V s) (ENNReal.ofReal p) (μ T) := fun s ↦
      memLp_scaledKernel_typeII hK₂ (hmix.measurable_W T s) h x (ENNReal.ofReal p)
    have hdav := abs_covariance_comp_le_eight_mul_rowBetaMixing_rpow_self (hmix.measurable_W T)
      hg_meas hg_meas (le_rfl : k ≤ Int.natAbs ((a : ℤ) - (b : ℤ))) hmix.two_lt_p
      (hV_Lp a) (hV_Lp b)
    have hrpow : (rowBetaMixing (X T) (μ T) k) ^ (1 - 2 / p) ≤ w k :=
      Real.rpow_le_rpow (rowBetaMixing_nonneg (X T) (μ T) k)
        (rowBetaMixing_le_arrayBetaMixing hmix.measurable_W T k) hmix.one_sub_two_div_pos.le
    have hnorm_a : (eLpNorm (V a) (ENNReal.ofReal p) (μ T)).toReal ≤ K₂ 0 :=
      eLpNorm_scaledKernel_typeII_le_at_zero hK₂ (hmix.measurable_W T a) h x hp1
    have hnorm_b : (eLpNorm (V b) (ENNReal.ofReal p) (μ T)).toReal ≤ K₂ 0 :=
      eLpNorm_scaledKernel_typeII_le_at_zero hK₂ (hmix.measurable_W T b) h x hp1
    have hnorm_prod : (eLpNorm (V a) (ENNReal.ofReal p) (μ T)).toReal *
        (eLpNorm (V b) (ENNReal.ofReal p) (μ T)).toReal ≤ (K₂ 0) ^ 2 := by
      simpa only [sq] using mul_le_mul hnorm_a hnorm_b ENNReal.toReal_nonneg hK₂.pos_zero.le
    have hcov_le : cov[V a, V b; μ T] ≤ 8 * (K₂ 0) ^ 2 * w k := by
      have habs : |cov[V a, V b; μ T]| ≤ 8 * w k * (K₂ 0) ^ 2 := by
        calc |cov[V a, V b; μ T]|
            ≤ (8 * (rowBetaMixing (X T) (μ T) k) ^ (1 - 2 / p)) *
                ((eLpNorm (V a) (ENNReal.ofReal p) (μ T)).toReal *
                  (eLpNorm (V b) (ENNReal.ofReal p) (μ T)).toReal) := by linarith [hdav]
          _ ≤ (8 * w k) * (K₂ 0) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrpow (by positivity)) hnorm_prod
                (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (mul_nonneg (by positivity) (hw_nn k))
          _ = 8 * w k * (K₂ 0) ^ 2 := by ring
      linarith [le_abs_self (cov[V a, V b; μ T])]
    have hα_prod : α a * α b ≤ (L₁ * C₁) ^ 2 := by
      simpa only [sq] using mul_le_mul (hα_le a) (hα_le b) (hα_nn b) hL₁C₁_nn
    calc α a * α b * cov[V a, V b; μ T]
        ≤ α a * α b * (8 * (K₂ 0) ^ 2 * w k) :=
          mul_le_mul_of_nonneg_left hcov_le (mul_nonneg (hα_nn a) (hα_nn b))
      _ ≤ (L₁ * C₁) ^ 2 * (8 * (K₂ 0) ^ 2 * w k) :=
          mul_le_mul_of_nonneg_right hα_prod
            (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hw_nn k))
      _ = 8 * (L₁ * C₁ * K₂ 0) ^ 2 * w k := by ring
  have hoff : (∑ a : Fin T, ∑ b ∈ Finset.univ.erase a, α a * α b * cov[V a, V b; μ T]) ≤
      (T : ℝ) * (L₁ * C₁ * K₂ 0) ^ 2 *
        (16 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) := by
    have h1 : (∑ a : Fin T, ∑ b ∈ Finset.univ.erase a, α a * α b * cov[V a, V b; μ T]) ≤
        8 * (L₁ * C₁ * K₂ 0) ^ 2 *
          ∑ a ∈ (Finset.univ : Finset (Fin T)),
            ∑ b ∈ (Finset.univ : Finset (Fin T)).erase a,
              w (Int.natAbs ((a : ℤ) - (b : ℤ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ ↦ hoff_pair a b
    have hlag := sum_offDiag_lag_le (Finset.univ : Finset (Fin T)) hmix.ζ_pos.le hw_nn
      hmix.summable_beta
    simp only [Finset.card_univ, Fintype.card_fin] at hlag
    calc (∑ a : Fin T, ∑ b ∈ Finset.univ.erase a, α a * α b * cov[V a, V b; μ T])
        ≤ 8 * (L₁ * C₁ * K₂ 0) ^ 2 *
            (2 * (T : ℝ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) :=
          h1.trans (mul_le_mul_of_nonneg_left hlag (by positivity))
      _ = (T : ℝ) * (L₁ * C₁ * K₂ 0) ^ 2 *
            (16 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1)) := by ring
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have hh_ne : h ≠ 0 := hh.ne'
  have hφh_ne : φh ≠ 0 := hφh.ne'
  rw [hvar_eq]
  calc (1 / ((T : ℝ) * h * φh)) ^ 2 *
        ((∑ a : Fin T, α a * α a * Var[V a; μ T]) +
          ∑ a : Fin T, ∑ b ∈ Finset.univ.erase a, α a * α b * cov[V a, V b; μ T])
      ≤ (1 / ((T : ℝ) * h * φh)) ^ 2 *
          ((T : ℝ) * (L₁ * C₁ * K₂ 0) ^ 2 +
            (T : ℝ) * (L₁ * C₁ * K₂ 0) ^ 2 *
              (16 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add hdiag hoff) (sq_nonneg _)
    _ = ((L₁ * C₁ * K₂ 0) ^ 2 *
          (1 + 16 * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ ζ * w (k + 1))) /
          ((T : ℝ) * h ^ 2 * φh ^ 2) := by field_simp

/-- Asymptotic uniform Davydov variance bound along a regular bandwidth sequence `h T`: there
exists `C_V > 0` such that eventually for all `u ∈ ℝ` and `x ∈ ℋ`,
`Var[nwJ K₁ K₂ (h T) (φ (h T)) (X T ·) u x; μ T] ≤ C_V / (T * (h T)² * (φ (h T))²)`. -/
theorem eventually_variance_nwJ_le
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {μ : ∀ T : ℕ, Measure (Ω T)} [∀ T, IsProbabilityMeasure (μ T)]
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    {h : ℕ → ℝ} (hb : IsRegularBandwidth h φ)
    {A γ p ζ : ℝ} (hmix : IsArithmeticBetaMixing X μ A γ p ζ) :
    ∃ C_V : ℝ, 0 < C_V ∧ ∀ᶠ T in atTop, ∀ (u : ℝ) (x : ℋ),
      Var[fun ω ↦ nwJ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) u x; μ T] ≤
        C_V / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) := by
  let B₀ : ℝ := (L₁ * C₁ * K₂ 0) ^ 2 * (1 + 16 * ∑' k : ℕ,
    ((k + 1 : ℕ) : ℝ) ^ ζ * (arrayBetaMixing X μ (k + 1)) ^ (1 - 2 / p))
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg (sq_nonneg _)
    (by linarith [tsum_weighted_arrayBetaMixing_nonneg X μ p ζ])
  refine ⟨B₀ + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hb.eventually_mem_Ioc hsb.h₀_pos] with T hT1 hhT u x
  have hφ_pos : 0 < φ (h T) := hsb.φ_pos (h T) hhT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hh_pos : 0 < h T := hhT.1
  refine (variance_nwJ_le hK₁ hK₂ hmix hT1 hh_pos hφ_pos u x).trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end VarianceBounds

/-! ### 3. Chebyshev Lower-Tail Probability Bound and Good-Event CDF Ratio -/

section LowerTailAndCdfRatio

variable {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]

/-- Uniform Chebyshev lower-tail bound for the normalized Nadaraya–Watson denominator on the
interior spatio-temporal domain `u ∈ interiorTimeInterval C₁ (h T)` and `x ∈ S`: there exists
`C_tail > 0` such that eventually
`(μ T).real {ω | nwJ ... < ((-C₂') * C_low * c_φ * ψ_min) / 8}` is bounded by
`C_tail / (T * h(T)² * φ(h(T))²)`. -/
theorem eventually_measureReal_nwJ_lt_le
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max c_φ : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hvol : HasVolumetricSmallBall φ h₀ c_φ)
    {h : ℕ → ℝ} (hb : IsRegularBandwidth h φ)
    {A γ p ζ : ℝ} (hmix : IsArithmeticBetaMixing X μ A γ p ζ) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ᶠ T in atTop,
      ∀ u ∈ interiorTimeInterval C₁ (h T), ∀ x ∈ S,
        (μ T).real {ω | nwJ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) u x <
          ((-C₂') * C_low * c_φ * ψ_min) / 8} ≤
          C_tail / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) := by
  let c₀ : ℝ := (-C₂') * C_low * c_φ * ψ_min
  have hc₀_pos : 0 < c₀ :=
    mul_pos (mul_pos (mul_pos (neg_pos.mpr hK₂.C₂'_neg) hsb.C_low_pos) hvol.c_φ_pos)
      hsb.ψ_min_pos
  have hc8_pos : 0 < c₀ / 8 := by positivity
  obtain ⟨C_V, hCV_pos, hVar_ev⟩ := eventually_variance_nwJ_le hK₁ hK₂ hsb hb hmix
  let C_tail : ℝ := C_V / (c₀ / 8) ^ 2
  refine ⟨C_tail, by positivity, ?_⟩
  filter_upwards [expected_nwJ_eventually_ge hls hρ hK₁ hK₂ hsb hvol hb, hVar_ev]
    with T ⟨_, _, hMean⟩ hVar u hu x hx
  let J : Ω T → ℝ := fun ω ↦ nwJ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) u x
  have hJ_L2 : MemLp J 2 (μ T) := memLp_nwJ K₁ hK₂ (hmix.measurable_W T) (h T) (φ (h T)) u x 2
  have hmean_ge : c₀ / 4 ≤ (μ T)[J] := hMean u hu x hx
  have hsub : {ω | J ω < c₀ / 8} ⊆ {ω | c₀ / 8 ≤ |J ω - (μ T)[J]|} := fun ω hω ↦ by
    have hlt : J ω < c₀ / 8 := hω
    have hdiff : c₀ / 8 ≤ (μ T)[J] - J ω := by linarith
    exact hdiff.trans (by simpa only [neg_sub] using neg_le_abs (J ω - (μ T)[J]))
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hJ_L2 hc8_pos
  have hcheb_real : (μ T).real {ω | c₀ / 8 ≤ |J ω - (μ T)[J]|} ≤ Var[J; μ T] / (c₀ / 8) ^ 2 := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg J (μ T)) (sq_nonneg _))] at hto
  calc (μ T).real {ω | J ω < c₀ / 8}
      ≤ (μ T).real {ω | c₀ / 8 ≤ |J ω - (μ T)[J]|} := measureReal_mono hsub
    _ ≤ Var[J; μ T] / (c₀ / 8) ^ 2 := hcheb_real
    _ ≤ (C_V / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2)) / (c₀ / 8) ^ 2 :=
        div_le_div_of_nonneg_right (hVar u x) (sq_nonneg _)
    _ = C_tail / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) := by
        simp only [C_tail]; ring

end LowerTailAndCdfRatio

section CdfRatioBridge

variable {ℋ : Type*} [PseudoMetricSpace ℋ]

/-- For `1 ≤ T`, `0 < h`, and `0 < φh`, positivity of the unnormalized denominator `nwDenomSum` is
equivalent to positivity of the normalized denominator `nwJ`. -/
theorem nwDenomSum_pos_iff_nwJ_pos {K₁ K₂ : ℝ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    {h φh : ℝ} (hh : 0 < h) (hφh : 0 < φh) (X : Fin T → ℋ) (u : ℝ) (x : ℋ) :
    0 < nwDenomSum K₁ K₂ h X u x ↔ 0 < nwJ K₁ K₂ h φh X u x := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [nwJ_def, mul_pos_iff_of_pos_left (by positivity : 0 < 1 / ((T : ℝ) * h * φh))]

/-- Pointwise CDF error bound on the good event `c ≤ nwJ` (`0 < c`): for nonnegative kernels
`K₁, K₂`, `1 ≤ T`, `0 < h`, and `0 < φh`,
`|cdf (nwCondMeasure K₁ K₂ h X Y u x) y - F| ≤ (1 / c) * |nwZ K₁ K₂ h φh X Y u x y F|`. -/
theorem abs_cdf_nwCondMeasure_sub_le_of_le_nwJ {K₁ K₂ : ℝ → ℝ}
    (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v) {T : ℕ} (hT : 1 ≤ T)
    {h φh : ℝ} (hh : 0 < h) (hφh : 0 < φh) {X : Fin T → ℋ} (Y : Fin T → ℝ)
    {u : ℝ} {x : ℋ} {c : ℝ} (hc : 0 < c) (hJ : c ≤ nwJ K₁ K₂ h φh X u x) (y F : ℝ) :
    |cdf (nwCondMeasure K₁ K₂ h X Y u x) y - F| ≤
      (1 / c) * |nwZ K₁ K₂ h φh X Y u x y F| := by
  have hJ_pos : 0 < nwJ K₁ K₂ h φh X u x := hc.trans_le hJ
  have hD_pos : 0 < nwDenomSum K₁ K₂ h X u x :=
    (nwDenomSum_pos_iff_nwJ_pos hT hh hφh X u x).mpr hJ_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hscale : (T : ℝ) * h * φh ≠ 0 := (mul_pos (mul_pos hT_pos hh) hφh).ne'
  rw [cdf_nwCondMeasure_eq_nwCdfSum hK₁ hK₂ Y hD_pos y,
    nwCdfSum_sub_eq_nwZ_div_nwJ Y hD_pos hscale y F, abs_div, abs_of_pos hJ_pos,
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc hJ

end CdfRatioBridge

/-! ### 4. Uniform and Pointwise Stochastic Boundedness `nwJ⁻¹ = O_P(1)` -/

section DenominatorOpOne

/-- Under `IsRegularBandwidth`, `(T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2 → ∞` as `T → ∞`. -/
theorem IsRegularBandwidth.tendsto_mul_sq_atTop {h : ℕ → ℝ} {φ : ℝ → ℝ}
    (hb : IsRegularBandwidth h φ) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) atTop atTop := by
  have hsq : Tendsto (fun T : ℕ ↦ (√(T : ℝ) * h T * φ (h T)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hb.tendsto_rate_atTop
  refine hsq.congr fun T ↦ ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]

/-- Any fixed open-interior rescaled time `u ∈ (0, 1)` eventually lies in
`interiorTimeInterval C₁ (h T)` whenever `0 < C₁` and `h T → 0`. -/
theorem eventually_mem_interiorTimeInterval_of_mem_Ioo {C₁ : ℝ} (hC₁ : 0 < C₁)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ T in atTop, u ∈ interiorTimeInterval C₁ (h T) := by
  have hδ : 0 < min u (1 - u) / C₁ :=
    div_pos (lt_min hu.1 (sub_pos.mpr hu.2)) hC₁
  filter_upwards [hh.eventually (Iic_mem_nhds hδ)] with T hT
  have hle : C₁ * h T ≤ min u (1 - u) := by
    have hmul := mul_le_mul_of_nonneg_left hT hC₁.le
    rwa [mul_div_cancel₀ _ hC₁.ne'] at hmul
  rw [mem_interiorTimeInterval_iff]
  exact ⟨hle.trans (min_le_left _ _), by linarith [hle.trans (min_le_right u (1 - u))]⟩

/-- Interior spatio-temporal index type pairing observation index `t : Fin T` satisfying
`rescaledTime T t ∈ interiorTimeInterval C₁ (h T)` with covariate point `x ∈ S`. -/
abbrev InteriorSTParam {ℋ : Type*} (C₁ : ℝ) (h : ℕ → ℝ) (S : Set ℋ) (T : ℕ) : Type _ :=
  {p : Fin T × ℋ // rescaledTime T p.1 ∈ interiorTimeInterval C₁ (h T) ∧ p.2 ∈ S}

private lemma inv_tail_subset_lt {Ω₀ : Type*} (J : Ω₀ → ℝ) {c₀ C : ℝ}
    (hc₀ : 0 < c₀) (hC : 8 / c₀ < C) :
    {ω | C * |(1 : ℝ)| < |(J ω)⁻¹|} ⊆ {ω | J ω < c₀ / 8} := fun ω hω ↦ by
  have hgt : C * |(1 : ℝ)| < |(J ω)⁻¹| := hω
  rw [abs_one, mul_one] at hgt
  by_contra hge
  have hJ_ge : c₀ / 8 ≤ J ω := not_lt.mp hge
  have hc8_pos : 0 < c₀ / 8 := by positivity
  have hJ_pos : 0 < J ω := hc8_pos.trans_le hJ_ge
  have hinv_le : |(J ω)⁻¹| ≤ 8 / c₀ := by
    rw [abs_inv, abs_of_pos hJ_pos, show (8 / c₀ : ℝ) = (c₀ / 8)⁻¹ by ring]
    exact inv_anti₀ hc8_pos hJ_ge
  exact not_lt_of_ge (hinv_le.trans hC.le) hgt

variable {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]

/-- Uniform stochastic boundedness `nwJ⁻¹ = O_P(1)` across all interior spatio-temporal grid
parameters `p : InteriorSTParam C₁ h S T`. -/
theorem isUniformBigOInProbability_nwJ_inv
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max c_φ : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hvol : HasVolumetricSmallBall φ h₀ c_φ)
    {h : ℕ → ℝ} (hb : IsRegularBandwidth h φ)
    {A γ p ζ : ℝ} (hmix : IsArithmeticBetaMixing X μ A γ p ζ) :
    IsUniformBigOInProbability μ
      (fun T (q : InteriorSTParam C₁ h S T) ω ↦
        (nwJ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) (rescaledTime T q.1.1) q.1.2)⁻¹)
      (fun _ ↦ 1) := by
  rw [isUniformBigOInProbability_iff]
  intro ε hε
  let c₀ : ℝ := (-C₂') * C_low * c_φ * ψ_min
  have hc₀_pos : 0 < c₀ :=
    mul_pos (mul_pos (mul_pos (neg_pos.mpr hK₂.C₂'_neg) hsb.C_low_pos) hvol.c_φ_pos)
      hsb.ψ_min_pos
  let C : ℝ := 8 / c₀ + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨C_tail, hC_tail_pos, htail_ev⟩ :=
    eventually_measureReal_nwJ_lt_le hls hρ hK₁ hK₂ hsb hvol hb hmix
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [htail_ev, hb.tendsto_mul_sq_atTop.eventually_gt_atTop (C_tail / ε)]
    with T htail hrate q
  have hsub := inv_tail_subset_lt
    (fun ω ↦ nwJ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) (rescaledTime T q.1.1) q.1.2)
    hc₀_pos (by linarith : 8 / c₀ < C)
  have hle1 : (μ T).real {ω | C * |(1 : ℝ)| <
      |(nwJ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) (rescaledTime T q.1.1) q.1.2)⁻¹|} ≤
      C_tail / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) :=
    (measureReal_mono hsub).trans (htail (rescaledTime T q.1.1) q.2.1 q.1.2 q.2.2)
  have hlt2 : C_tail / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) < ε := by
    calc C_tail / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2)
        < C_tail / (C_tail / ε) :=
          div_lt_div_of_pos_left hC_tail_pos (div_pos hC_tail_pos hε) hrate
      _ = ε := div_div_cancel₀ hC_tail_pos.ne'
  exact hle1.trans_lt hlt2

/-- Pointwise stochastic boundedness `nwJ⁻¹ = O_P(1)` at any fixed interior rescaled time
`u ∈ (0, 1)` and covariate `x ∈ S`. -/
theorem isAsymptoticBigOInProbability_nwJ_inv
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ}
    {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ} {μ : ∀ T : ℕ, Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (μ T)] {ρ C_U : ℝ}
    (hls : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ} (hK₁ : IsSymmetricTimeKernel K₁ C₁ L₁)
    {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ} (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {S : Set ℋ} {φ : ℝ → ℝ} {ψ : ℋ → ℝ} {h₀ C_low C_high ψ_min ψ_max c_φ : ℝ}
    (hsb : IsSmallBallProcess Xstat μ S φ ψ h₀ C_low C_high ψ_min ψ_max)
    (hvol : HasVolumetricSmallBall φ h₀ c_φ)
    {h : ℕ → ℝ} (hb : IsRegularBandwidth h φ)
    {A γ p ζ : ℝ} (hmix : IsArithmeticBetaMixing X μ A γ p ζ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {x : ℋ} (hx : x ∈ S) :
    IsAsymptoticBigOInProbability μ
      (fun T ω ↦ (nwJ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) u x)⁻¹)
      (fun _ ↦ 1) := by
  rw [isAsymptoticBigOInProbability_iff]
  intro ε hε
  let c₀ : ℝ := (-C₂') * C_low * c_φ * ψ_min
  have hc₀_pos : 0 < c₀ :=
    mul_pos (mul_pos (mul_pos (neg_pos.mpr hK₂.C₂'_neg) hsb.C_low_pos) hvol.c_φ_pos)
      hsb.ψ_min_pos
  let C : ℝ := 8 / c₀ + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨C_tail, hC_tail_pos, htail_ev⟩ :=
    eventually_measureReal_nwJ_lt_le hls hρ hK₁ hK₂ hsb hvol hb hmix
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [htail_ev,
    eventually_mem_interiorTimeInterval_of_mem_Ioo hK₁.C₁_pos hb.tendsto_zero hu,
    hb.tendsto_mul_sq_atTop.eventually_gt_atTop (C_tail / ε)] with T htail huT hrate
  have hsub := inv_tail_subset_lt
    (fun ω ↦ nwJ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) u x)
    hc₀_pos (by linarith : 8 / c₀ < C)
  have hle1 : (μ T).real {ω | C * |(1 : ℝ)| <
      |(nwJ K₁ K₂ (h T) (φ (h T)) (fun a ↦ X T a ω) u x)⁻¹|} ≤
      C_tail / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) :=
    (measureReal_mono hsub).trans (htail u huT x hx)
  have hlt2 : C_tail / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2) < ε := by
    calc C_tail / ((T : ℝ) * (h T) ^ 2 * (φ (h T)) ^ 2)
        < C_tail / (C_tail / ε) :=
          div_lt_div_of_pos_left hC_tail_pos (div_pos hC_tail_pos hε) hrate
      _ = ε := div_div_cancel₀ hC_tail_pos.ne'
  exact hle1.trans_lt hlt2

end DenominatorOpOne

end Papers.arxiv_2504_06453

end
