module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Models with Accelerated
   Failure Conditionals", arXiv:2511.15769 (v1), https://arxiv.org/abs/2511.15769v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15769.DependenceSimulation
public import Papers.arxiv_2511_15769.HazardBounds
public import Papers.arxiv_2511_15769.JointMeasure
public import TauCeti.Probability.Distributions.HalfStudentT.Moments
public import TauCeti.Probability.Distributions.HalfStudentT.Quantile

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Half-Cauchy Accelerated Failure Conditionals Model

This module formalizes Section 6, Appendix A.5, and Theorem 5 of
`arXiv:2511.15769v1` for the bivariate half-Cauchy model with accelerated failure conditionals
under standard Lean axioms:

- Half-Cauchy survival `1 - (2 / π) * arctan (α * x)`, density `2 * α / (π * (1 + (α * x)²))`,
  and extreme-bound acceleration `β(x) = γ / (1 - (2 / π) * arctan (α * τ * x))`.
- Scale-score derivative `[t f₁(t)]' = 2 (1 - t²) / (π (t² + 1)²)` and sharp bounds
  `inf_{0 < t < 1} S(t) = 1` (`c* = 1`) and `sup_{t > 1} S(t) = -1`.
- Theorem 5: strict monotonicity of the scaled hazard
  `ϕ(x) = x h₀(x)` on `(0, ∞)` and the admissibility characterization
  `0 ≤ r(x, τ) ≤ 1 ↔ τ ∈ [0, 1]`.
- Appendix A.5 joint density `halfCauchyJointDensity`, strict positivity on `(0, ∞)²` for
  `τ ∈ [0, 1]`, sample log-likelihood `halfCauchyLogLikelihood`, and bivariate probability measure
  `halfCauchyJointMeasure` with `TauCeti.Probability.halfCauchyMeasure` marginals, non-integrable
  marginal expectations, negative quadrant dependence, and independence at `τ = 0`.

## Main declarations

* `Papers.arxiv_2511_15769.halfCauchySurvival`, `Papers.arxiv_2511_15769.halfCauchyDensity`,
  `Papers.arxiv_2511_15769.halfCauchyAccel`,
  `Papers.arxiv_2511_15769.isSmoothLifetimePair_halfCauchy`
* `Papers.arxiv_2511_15769.halfCauchy_jointSurvival_formula`,
  `Papers.arxiv_2511_15769.deriv_mul_halfCauchyDensity_one`,
  `Papers.arxiv_2511_15769.afcScaleScore_halfCauchyDensity_one`,
  `Papers.arxiv_2511_15769.sInf_afcScaleScore_halfCauchyDensity_one_Ioo`,
  `Papers.arxiv_2511_15769.sSup_afcScaleScore_halfCauchyDensity_one_Ioi`
* `Papers.arxiv_2511_15769.strictMonoOn_scaledHazard_halfCauchy`,
  `Papers.arxiv_2511_15769.halfCauchy_hazardRatio_bounds_iff`
* `Papers.arxiv_2511_15769.halfCauchyJointDensity`,
  `Papers.arxiv_2511_15769.halfCauchyLogLikelihood`,
  `Papers.arxiv_2511_15769.halfCauchyJointMeasure`,
  `Papers.arxiv_2511_15769.afcJointDensity_halfCauchy_eq`,
  `Papers.arxiv_2511_15769.halfCauchyJointDensity_pos`,
  `Papers.arxiv_2511_15769.sum_log_halfCauchyJointDensity_eq_halfCauchyLogLikelihood`
* `Papers.arxiv_2511_15769.isProbabilityMeasure_halfCauchyJointMeasure`,
  `Papers.arxiv_2511_15769.jointSurvival_halfCauchyJointMeasure`,
  `Papers.arxiv_2511_15769.hasAcceleratedFailureConditionals_halfCauchyJointMeasure`,
  `Papers.arxiv_2511_15769.fst_halfCauchyJointMeasure_eq`,
  `Papers.arxiv_2511_15769.snd_halfCauchyJointMeasure_eq`,
  `Papers.arxiv_2511_15769.not_integrable_fst_halfCauchyJointMeasure`,
  `Papers.arxiv_2511_15769.not_integrable_snd_halfCauchyJointMeasure`,
  `Papers.arxiv_2511_15769.isNegQuadrantDepFun_halfCauchyJointMeasure`,
  `Papers.arxiv_2511_15769.indepFun_halfCauchyJointMeasure_zero`

## Source correspondence

Source file: `main.tex` (`arXiv:2511.15769v1`):
* Section 6 (`main.tex:552-576`) and `\label{eq: Cauchy joint survival}`:
  `halfCauchySurvival`, `halfCauchyDensity`, `halfCauchyAccel`, `halfCauchyAccel_eq_afcAccel`,
  `isSmoothLifetimePair_halfCauchy`, `halfCauchy_jointSurvival_formula`,
  `deriv_mul_halfCauchyDensity_one`, `deriv_mul_halfCauchyDensity_one_sign`,
  `afcScaleScore_halfCauchyDensity_one`, `strictMonoOn_afcScaleScore_halfCauchyDensity_one_Ioo`,
  `strictMonoOn_afcScaleScore_halfCauchyDensity_one_Ioi`,
  `sInf_afcScaleScore_halfCauchyDensity_one_Ioo`, `sSup_afcScaleScore_halfCauchyDensity_one_Ioi`.
* Theorem 5 (`\label{thm: half-cauchy}`, `main.tex:1377-1411`):
  `strictMonoOn_scaledHazard_halfCauchy`, `halfCauchy_hazardRatio_bounds_iff`.
* Appendix A.5 (`main.tex:1161-1211`):
  `halfCauchyJointDensity`, `afcJointDensity_halfCauchy_eq`, `halfCauchyJointDensity_pos`,
  `halfCauchyLogLikelihood`, `sum_log_halfCauchyJointDensity_eq_halfCauchyLogLikelihood`,
  `halfCauchyJointMeasure`, `isProbabilityMeasure_halfCauchyJointMeasure`,
  `jointSurvival_halfCauchyJointMeasure`,
  `hasAcceleratedFailureConditionals_halfCauchyJointMeasure`,
  `fst_halfCauchyJointMeasure_eq`, `hasLaw_fst_halfCauchyJointMeasure`,
  `snd_halfCauchyJointMeasure_eq`, `hasLaw_snd_halfCauchyJointMeasure`,
  `not_integrable_fst_halfCauchyJointMeasure`, `not_integrable_snd_halfCauchyJointMeasure`,
  `isNegQuadrantDepFun_halfCauchyJointMeasure`, `indepFun_halfCauchyJointMeasure_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_15769

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Half-Cauchy primitives, acceleration, and lifetime smoothness -/

/-- Half-Cauchy survival function `1 - (2 / π) * arctan (α * x)` on `[0, ∞)` and `1` on
`(-∞, 0)`. -/
def halfCauchySurvival (α x : ℝ) : ℝ :=
  if 0 ≤ x then 1 - 2 / Real.pi * Real.arctan (α * x) else 1

theorem halfCauchySurvival_def (α x : ℝ) :
    halfCauchySurvival α x = if 0 ≤ x then 1 - 2 / Real.pi * Real.arctan (α * x) else 1 := by
  rfl

@[simp, grind =]
theorem halfCauchySurvival_of_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfCauchySurvival α x = 1 - 2 / Real.pi * Real.arctan (α * x) := by
  simp [halfCauchySurvival, hx]

@[simp, grind =]
theorem halfCauchySurvival_of_neg (α : ℝ) {x : ℝ} (hx : x < 0) :
    halfCauchySurvival α x = 1 := by
  simp [halfCauchySurvival, not_le.mpr hx]

theorem halfCauchySurvival_zero (α : ℝ) : halfCauchySurvival α 0 = 1 := by
  simp [halfCauchySurvival]

private lemma pi_sub_two_arctan_pos (u : ℝ) : 0 < Real.pi - 2 * Real.arctan u := by
  linarith [Real.arctan_lt_pi_div_two u]

private lemma one_sub_two_div_pi_arctan_pos (u : ℝ) :
    0 < 1 - 2 / Real.pi * Real.arctan u := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h : 2 / Real.pi * Real.arctan u < 2 / Real.pi * (Real.pi / 2) :=
    mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two u) (by positivity)
  have h1 : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [hpi.ne']
  linarith

/-- Strict positivity of `halfCauchySurvival α x` for all `α, x : ℝ`. -/
theorem halfCauchySurvival_pos (α x : ℝ) : 0 < halfCauchySurvival α x := by
  by_cases hx : 0 ≤ x
  · rw [halfCauchySurvival_of_nonneg α hx]
    exact one_sub_two_div_pi_arctan_pos (α * x)
  · rw [halfCauchySurvival_of_neg α (not_le.mp hx)]
    exact zero_lt_one

/-- Half-Cauchy probability density `2 * α / (π * (1 + (α * x)²))` on `(0, ∞)` and `0` on
`(-∞, 0]`. -/
def halfCauchyDensity (α x : ℝ) : ℝ :=
  if 0 < x then 2 * α / (Real.pi * (1 + (α * x) ^ 2)) else 0

theorem halfCauchyDensity_def (α x : ℝ) :
    halfCauchyDensity α x = if 0 < x then 2 * α / (Real.pi * (1 + (α * x) ^ 2)) else 0 := by
  rfl

@[simp, grind =]
theorem halfCauchyDensity_of_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    halfCauchyDensity α x = 2 * α / (Real.pi * (1 + (α * x) ^ 2)) := by
  simp [halfCauchyDensity, hx]

@[simp, grind =]
theorem halfCauchyDensity_of_nonpos (α : ℝ) {x : ℝ} (hx : x ≤ 0) :
    halfCauchyDensity α x = 0 := by
  simp [halfCauchyDensity, not_lt.mpr hx]

/-- Strict positivity of `halfCauchyDensity α x` on `(0, ∞)` for `α > 0`. -/
theorem halfCauchyDensity_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < halfCauchyDensity α x := by
  rw [halfCauchyDensity_of_pos α hx]
  have hpi := Real.pi_pos
  positivity

/-- Half-Cauchy extreme-bound acceleration `γ / (1 - (2 / π) * arctan (α * τ * x))` on
`[0, ∞)`, set to `γ` on `(-∞, 0)`. -/
def halfCauchyAccel (α γ τ x : ℝ) : ℝ :=
  if 0 ≤ x then γ / (1 - 2 / Real.pi * Real.arctan (α * τ * x)) else γ

theorem halfCauchyAccel_def (α γ τ x : ℝ) :
    halfCauchyAccel α γ τ x =
      if 0 ≤ x then γ / (1 - 2 / Real.pi * Real.arctan (α * τ * x)) else γ := by
  rfl

@[simp, grind =]
theorem halfCauchyAccel_of_nonneg (α γ τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfCauchyAccel α γ τ x = γ / (1 - 2 / Real.pi * Real.arctan (α * τ * x)) := by
  simp [halfCauchyAccel, hx]

@[simp, grind =]
theorem halfCauchyAccel_of_neg (α γ τ : ℝ) {x : ℝ} (hx : x < 0) :
    halfCauchyAccel α γ τ x = γ := by
  simp [halfCauchyAccel, not_le.mpr hx]

theorem halfCauchyAccel_zero (α γ τ : ℝ) : halfCauchyAccel α γ τ 0 = γ := by
  simp [halfCauchyAccel]

/-- Derivative function of `halfCauchyAccel α γ τ` on `(0, ∞)`. -/
def halfCauchyAccelDeriv (α γ τ x : ℝ) : ℝ :=
  2 * α * γ * Real.pi * τ /
    (((α * τ * x) ^ 2 + 1) * (Real.pi - 2 * Real.arctan (α * τ * x)) ^ 2)

theorem halfCauchyAccelDeriv_def (α γ τ x : ℝ) :
    halfCauchyAccelDeriv α γ τ x =
      2 * α * γ * Real.pi * τ /
        (((α * τ * x) ^ 2 + 1) * (Real.pi - 2 * Real.arctan (α * τ * x)) ^ 2) := by
  rfl

/-- For `τ ≥ 0`, `halfCauchyAccel α γ τ` coincides with `afcAccel γ 1 (halfCauchySurvival α) τ`.
-/
theorem halfCauchyAccel_eq_afcAccel (α γ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    halfCauchyAccel α γ τ x = afcAccel γ 1 (halfCauchySurvival α) τ x := by
  by_cases hx : 0 ≤ x
  · rw [halfCauchyAccel_of_nonneg α γ τ hx, afcAccel_of_nonneg γ 1 (halfCauchySurvival α) τ hx,
      halfCauchySurvival_of_nonneg α (mul_nonneg hτ hx), Real.rpow_one, mul_assoc]
  · rw [halfCauchyAccel_of_neg α γ τ (not_le.mp hx),
      afcAccel_of_neg γ 1 (halfCauchySurvival α) τ (not_le.mp hx)]

private lemma hasDerivAt_one_sub_two_div_pi_arctan (c x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - 2 / Real.pi * Real.arctan (c * u))
      (-(2 / Real.pi * (1 / (1 + (c * x) ^ 2) * c))) x := by
  have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c x := by
    simpa using (hasDerivAt_id' x).const_mul c
  have hmul : HasDerivAt (fun u : ℝ ↦ 2 / Real.pi * Real.arctan (c * u))
      (2 / Real.pi * (1 / (1 + (c * x) ^ 2) * c)) x :=
    hlin.arctan.const_mul (2 / Real.pi)
  exact ((hasDerivAt_const x (1 : ℝ)).sub hmul).congr_deriv (by ring)

/-- For `α > 0`, `(halfCauchySurvival α, halfCauchyDensity α)` is a smooth lifetime pair. -/
theorem isSmoothLifetimePair_halfCauchy {α : ℝ} (hα : 0 < α) :
    IsSmoothLifetimePair (halfCauchySurvival α) (halfCauchyDensity α) := by
  rw [isSmoothLifetimePair_iff]
  refine ⟨halfCauchySurvival_zero α, ?_, ?_, ?_, fun x hx ↦ halfCauchyDensity_pos hα hx,
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const⟩
  · have hc : ContinuousWithinAt (fun x : ℝ ↦ 1 - 2 / Real.pi * Real.arctan (α * x))
        (Ici 0) 0 := by fun_prop
    exact hc.congr (fun x hx ↦ halfCauchySurvival_of_nonneg α hx) (by simp)
  · have hmul : Tendsto (fun x : ℝ ↦ α * x) atTop atTop :=
      Tendsto.const_mul_atTop hα tendsto_id
    have hat : Tendsto (fun x : ℝ ↦ Real.arctan (α * x)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul
    have hlim : Tendsto (fun x : ℝ ↦ 1 - 2 / Real.pi * Real.arctan (α * x)) atTop
        (𝓝 (1 - 2 / Real.pi * (Real.pi / 2))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hat)
    have hzero : (1 - 2 / Real.pi * (Real.pi / 2) : ℝ) = 0 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hzero] at hlim
    exact hlim.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (halfCauchySurvival_of_nonneg α hx).symm)
  · intro x hx
    have hd := hasDerivAt_one_sub_two_div_pi_arctan α x
    have heq : (fun u : ℝ ↦ 1 - 2 / Real.pi * Real.arctan (α * u)) =ᶠ[𝓝 x]
        halfCauchySurvival α := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      exact (halfCauchySurvival_of_nonneg α (mem_Ioi.mp hu).le).symm
    refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [halfCauchyDensity_of_pos α hx]
    field_simp [Real.pi_ne_zero]

/-- Closed-form joint survival identity `\label{eq: Cauchy joint survival}` (`main.tex:563`). -/
theorem halfCauchy_jointSurvival_formula (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (τ : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    halfCauchySurvival α x * halfCauchySurvival 1 (halfCauchyAccel α γ τ x * y) =
      (1 / Real.pi ^ 2) * (2 * Real.arctan (α * x) - Real.pi) *
        (2 * Real.arctan (halfCauchyAccel α γ τ x * y) - Real.pi) := by
  have hβ_nn : 0 ≤ halfCauchyAccel α γ τ x := by
    rw [halfCauchyAccel_of_nonneg α γ τ hx]
    exact div_nonneg hγ (one_sub_two_div_pi_arctan_pos _).le
  rw [halfCauchySurvival_of_nonneg α hx,
    halfCauchySurvival_of_nonneg 1 (mul_nonneg hβ_nn hy), one_mul]
  field_simp [Real.pi_ne_zero]
  ring

/-! ### Scale-score derivative, sign, monotonicity, and extrema -/

/-- Derivative `[t f₁(t)]' = 2 (1 - t²) / (π (t² + 1)²)` for unit-scale half-Cauchy density
`f₁ = halfCauchyDensity 1` on `(0, ∞)`. -/
theorem deriv_mul_halfCauchyDensity_one {t : ℝ} (ht : 0 < t) :
    deriv (fun u : ℝ ↦ u * halfCauchyDensity 1 u) t =
      2 * (1 - t ^ 2) / (Real.pi * (t ^ 2 + 1) ^ 2) := by
  have heq : (fun u : ℝ ↦ u * halfCauchyDensity 1 u) =ᶠ[𝓝 t]
      fun u : ℝ ↦ (2 / Real.pi) * (u / (1 + u ^ 2)) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [halfCauchyDensity_of_pos 1 (mem_Ioi.mp hu), one_mul]
    field_simp [Real.pi_ne_zero]
  have hden : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t :=
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp; ring)).congr_deriv (by ring)
    simpa using hsq.const_add (1 : ℝ)
  have hquot : HasDerivAt (fun u : ℝ ↦ u / (1 + u ^ 2))
      ((1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
    (hasDerivAt_id' t).div hden (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
  have hd : HasDerivAt (fun u : ℝ ↦ (2 / Real.pi) * (u / (1 + u ^ 2)))
      ((2 / Real.pi) * ((1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2)) t :=
    hquot.const_mul (2 / Real.pi)
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Sign of `[t f₁(t)]'` across `t = 1` for `f₁ = halfCauchyDensity 1`. -/
theorem deriv_mul_halfCauchyDensity_one_sign :
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun u : ℝ ↦ u * halfCauchyDensity 1 u) t) ∧
      deriv (fun u : ℝ ↦ u * halfCauchyDensity 1 u) 1 = 0 ∧
      (∀ t > 1, deriv (fun u : ℝ ↦ u * halfCauchyDensity 1 u) t < 0) := by
  refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [deriv_mul_halfCauchyDensity_one ht.1]
    have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hpi := Real.pi_pos
    positivity
  · rw [deriv_mul_halfCauchyDensity_one zero_lt_one]
    norm_num
  · rw [deriv_mul_halfCauchyDensity_one (zero_lt_one.trans ht)]
    have h1 : 1 - t ^ 2 < 0 := by nlinarith
    have hpi := Real.pi_pos
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two h1) (by positivity)

/-- Closed-form scale-score `S(t) = (t² + 1) / (1 - t²)` for `halfCauchyDensity 1` away from
`t = 1`. -/
theorem afcScaleScore_halfCauchyDensity_one {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    afcScaleScore (halfCauchyDensity 1) t = (t ^ 2 + 1) / (1 - t ^ 2) := by
  rw [afcScaleScore_apply, halfCauchyDensity_of_pos 1 ht, deriv_mul_halfCauchyDensity_one ht,
    one_mul, mul_one]
  have hsub : 1 - t ^ 2 ≠ 0 := by
    intro h0
    have hsq : t ^ 2 = 1 := by linarith
    exact ht1 (by nlinarith)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hsub]
  ring

private lemma halfCauchyScaleScore_sub {a b : ℝ} (ha : 1 - a ^ 2 ≠ 0) (hb : 1 - b ^ 2 ≠ 0) :
    (b ^ 2 + 1) / (1 - b ^ 2) - (a ^ 2 + 1) / (1 - a ^ 2) =
      2 * (b ^ 2 - a ^ 2) / ((1 - a ^ 2) * (1 - b ^ 2)) := by
  rw [div_sub_div _ _ hb ha]
  congr 1 <;> ring

/-- Strict monotonicity of `afcScaleScore (halfCauchyDensity 1)` on `(0, 1)`. -/
theorem strictMonoOn_afcScaleScore_halfCauchyDensity_one_Ioo :
    StrictMonoOn (afcScaleScore (halfCauchyDensity 1)) (Ioo 0 1) := fun a ha b hb hab ↦ by
  rw [afcScaleScore_halfCauchyDensity_one ha.1 ha.2.ne,
    afcScaleScore_halfCauchyDensity_one hb.1 hb.2.ne, ← sub_pos]
  have ha1 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hb1 : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  rw [halfCauchyScaleScore_sub ha1.ne' hb1.ne']
  have hsq : 0 < b ^ 2 - a ^ 2 := by nlinarith [ha.1]
  positivity

/-- Strict monotonicity of `afcScaleScore (halfCauchyDensity 1)` on `(1, ∞)`. -/
theorem strictMonoOn_afcScaleScore_halfCauchyDensity_one_Ioi :
    StrictMonoOn (afcScaleScore (halfCauchyDensity 1)) (Ioi 1) := fun a ha b hb hab ↦ by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [afcScaleScore_halfCauchyDensity_one ha0 (ne_of_gt ha),
    afcScaleScore_halfCauchyDensity_one hb0 (ne_of_gt hb), ← sub_pos]
  have ha1 : 1 - a ^ 2 < 0 := by nlinarith [mem_Ioi.mp ha]
  have hb1 : 1 - b ^ 2 < 0 := by nlinarith [mem_Ioi.mp hb]
  rw [halfCauchyScaleScore_sub ha1.ne hb1.ne]
  have hsq : 0 < b ^ 2 - a ^ 2 := by nlinarith [ha0]
  exact div_pos (mul_pos zero_lt_two hsq) (mul_pos_of_neg_of_neg ha1 hb1)

/-- Right-hand limit `lim_{t → 0⁺} S(t) = 1` for `f₁ = halfCauchyDensity 1`. -/
theorem tendsto_afcScaleScore_halfCauchyDensity_one_nhdsGT_zero :
    Tendsto (afcScaleScore (halfCauchyDensity 1)) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun t : ℝ ↦ (t ^ 2 + 1) / (1 - t ^ 2)) 0 :=
    ((continuousAt_id.pow 2).add continuousAt_const).div
      (continuousAt_const.sub (continuousAt_id.pow 2)) (by norm_num)
  have hlim : Tendsto (fun t : ℝ ↦ (t ^ 2 + 1) / (1 - t ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact (afcScaleScore_halfCauchyDensity_one ht.1 ht.2.ne).symm

/-- Exact lower scale-score bound `inf_{0 < t < 1} S(t) = 1` (`c* = 1`) for
`halfCauchyDensity 1`. -/
theorem sInf_afcScaleScore_halfCauchyDensity_one_Ioo :
    sInf (afcScaleScore (halfCauchyDensity 1) '' Ioo 0 1) = 1 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [afcScaleScore_halfCauchyDensity_one ht.1 ht.2.ne]
    have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [le_div_iff₀ hden]
    nlinarith
  · intro w hw
    let t := Real.sqrt ((w - 1) / (2 * (w + 1)))
    have hnum : 0 < w - 1 := sub_pos.mpr hw
    have hden : 0 < 2 * (w + 1) := by linarith
    have ht2 : t ^ 2 = (w - 1) / (2 * (w + 1)) := Real.sq_sqrt (by positivity)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht2_lt : t ^ 2 < 1 := by
      rw [ht2, div_lt_one hden]; linarith
    have ht_lt : t < 1 := by nlinarith
    refine ⟨_, ⟨t, ⟨ht_pos, ht_lt⟩, rfl⟩, ?_⟩
    rw [afcScaleScore_halfCauchyDensity_one ht_pos ht_lt.ne]
    have hden1 : 0 < 1 - t ^ 2 := by linarith
    rw [div_lt_iff₀ hden1, ht2]
    have hne : (2 * (w + 1) : ℝ) ≠ 0 := hden.ne'
    have hcalc : (w - 1) / (2 * (w + 1)) + 1 = (3 * w + 1) / (2 * (w + 1)) := by
      field_simp [hne]; ring
    have hcalc2 : w * (1 - (w - 1) / (2 * (w + 1))) = w * (w + 3) / (2 * (w + 1)) := by
      field_simp [hne]; ring
    rw [hcalc, hcalc2, div_lt_div_iff_of_pos_right hden]
    nlinarith

/-- Asymptotic limit `lim_{t → ∞} S(t) = -1` for `f₁ = halfCauchyDensity 1`. -/
theorem tendsto_afcScaleScore_halfCauchyDensity_one_atTop :
    Tendsto (afcScaleScore (halfCauchyDensity 1)) atTop (𝓝 (-1)) := by
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2 - 1) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have h0 : Tendsto (fun t : ℝ ↦ 2 * (t ^ 2 - 1)⁻¹) atTop (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ ↦ (t ^ 2 - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsq
    simpa only [mul_zero] using hi.const_mul (2 : ℝ)
  have hinv : Tendsto (fun t : ℝ ↦ -1 - 2 * (t ^ 2 - 1)⁻¹) atTop (𝓝 (-1)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (-1 : ℝ))).sub h0
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [afcScaleScore_halfCauchyDensity_one (zero_lt_one.trans ht) (ne_of_gt ht)]
  have h1 : t ^ 2 - 1 ≠ 0 := by nlinarith [mem_Ioi.mp ht]
  have h2 : 1 - t ^ 2 ≠ 0 := fun h ↦ h1 (by linarith)
  field_simp [h1, h2]; ring

/-- Exact upper scale-score bound `sup_{t > 1} S(t) = -1` for `halfCauchyDensity 1`. -/
theorem sSup_afcScaleScore_halfCauchyDensity_one_Ioi :
    sSup (afcScaleScore (halfCauchyDensity 1) '' Ioi 1) = -1 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, ⟨2, by norm_num, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [afcScaleScore_halfCauchyDensity_one (zero_lt_one.trans ht) (ne_of_gt ht)]
    have hden : 1 - t ^ 2 < 0 := by nlinarith [mem_Ioi.mp ht]
    rw [div_le_iff_of_neg hden]
    linarith
  · intro w hw
    have hδ : 0 < -1 - w := sub_pos.mpr hw
    let t := 2 + 2 / (-1 - w)
    have ht1 : 1 < t := by dsimp [t]; linarith [div_pos zero_lt_two hδ]
    have ht0 : 0 < t := zero_lt_one.trans ht1
    refine ⟨_, ⟨t, ht1, rfl⟩, ?_⟩
    rw [afcScaleScore_halfCauchyDensity_one ht0 (ne_of_gt ht1)]
    have hden : 1 - t ^ 2 < 0 := by nlinarith
    rw [lt_div_iff_of_neg hden]
    have ht_sq : 1 + 2 / (-1 - w) < t ^ 2 := by
      have hpos : 0 < 2 / (-1 - w) := div_pos zero_lt_two hδ
      dsimp [t]; nlinarith
    have hmul : 2 < (-1 - w) * (t ^ 2 - 1) := by
      have hlt : 2 / (-1 - w) < t ^ 2 - 1 := by linarith
      calc (2 : ℝ) = (-1 - w) * (2 / (-1 - w)) := by field_simp [hδ.ne']
        _ < (-1 - w) * (t ^ 2 - 1) := mul_lt_mul_of_pos_left hlt hδ
    linarith

/-! ### Theorem 5 and hazard-ratio admissibility -/

private lemma arctan_lt_self_of_pos {u : ℝ} (hu : 0 < u) : Real.arctan u < u := by
  have hcont : ContinuousOn Real.arctan (Icc 0 u) := Real.continuous_arctan.continuousOn
  have hderiv : ∀ c ∈ Ioo (0 : ℝ) u, HasDerivAt Real.arctan (1 / (1 + c ^ 2)) c := fun c _ ↦
    Real.hasDerivAt_arctan c
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan _ hu hcont hderiv
  rw [Real.arctan_zero, sub_zero, sub_zero, eq_div_iff hu.ne'] at hslope
  have hc2 : 1 < 1 + c ^ 2 := by nlinarith [hc.1]
  have hfrac : 1 / (1 + c ^ 2) < 1 := (div_lt_one (by positivity)).mpr hc2
  nlinarith [mul_lt_mul_of_pos_right hfrac hu]

/-- Theorem 5 (`\label{thm: half-cauchy}`, `main.tex:1377-1411`): for `α > 0`, the half-Cauchy
scaled hazard function `ϕ(x) = x h₀(x)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_scaledHazard_halfCauchy {α : ℝ} (hα : 0 < α) :
    StrictMonoOn
      (fun x ↦ x * (α / ((1 + (α * x) ^ 2) * (Real.pi / 2 - Real.arctan (α * x)))))
      (Ioi 0) := by
  let ψ : ℝ → ℝ := fun t ↦ t / ((1 + t ^ 2) * (Real.pi / 2 - Real.arctan t))
  have hψ_mono : StrictMonoOn ψ (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro t _
      have hsub : Real.pi / 2 - Real.arctan t ≠ 0 :=
        (sub_pos.mpr (Real.arctan_lt_pi_div_two t)).ne'
      have hden : (1 + t ^ 2) * (Real.pi / 2 - Real.arctan t) ≠ 0 :=
        mul_ne_zero (by positivity) hsub
      exact continuousWithinAt_id.div
        ((continuousWithinAt_const.add (continuousWithinAt_id.pow 2)).mul
          (continuousWithinAt_const.sub Real.continuous_arctan.continuousWithinAt)) hden
    · intro t ht
      rw [interior_Ioi] at ht
      have hpi_sub : 0 < Real.pi / 2 - Real.arctan t := sub_pos.mpr (Real.arctan_lt_pi_div_two t)
      have hden1 : 0 < 1 + t ^ 2 := by positivity
      have hd_sq : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t :=
          (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by dsimp; ring)).congr_deriv (by ring)
        simpa using hsq.const_add (1 : ℝ)
      have hd_arc : HasDerivAt (fun u : ℝ ↦ Real.pi / 2 - Real.arctan u) (-(1 / (1 + t ^ 2))) t :=
        ((hasDerivAt_const t (Real.pi / 2)).sub (Real.hasDerivAt_arctan t)).congr_deriv (by ring)
      have hd_den : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) * (Real.pi / 2 - Real.arctan u))
          (2 * t * (Real.pi / 2 - Real.arctan t) - 1) t := by
        refine (hd_sq.mul hd_arc).congr_deriv ?_
        field_simp [hden1.ne']; ring
      have hd_ψ : HasDerivAt ψ
          (2 * ((t ^ 2 - 1) * (2 * Real.arctan t - Real.pi) + 2 * t) /
            ((t ^ 2 + 1) ^ 2 * (2 * Real.arctan t - Real.pi) ^ 2)) t := by
        refine ((hasDerivAt_id' t).div hd_den (mul_ne_zero hden1.ne' hpi_sub.ne')).congr_deriv ?_
        have hsub2 : 2 * Real.arctan t - Real.pi ≠ 0 := by linarith
        have h4 : (2 * Real.arctan t - Real.pi) ^ 2 = 4 * (Real.pi / 2 - Real.arctan t) ^ 2 := by
          ring
        rw [h4, show t ^ 2 + 1 = 1 + t ^ 2 by ring, mul_pow]
        field_simp [hden1.ne', hpi_sub.ne']
        ring
      rw [hd_ψ.deriv]
      have hf_pos : 0 < (t ^ 2 - 1) * (2 * Real.arctan t - Real.pi) + 2 * t := by
        rcases lt_trichotomy t 1 with ht1 | hteq | ht1
        · have ht0 : 0 < t := ht
          have h1 : t ^ 2 - 1 < 0 := by nlinarith
          have h2 : 2 * Real.arctan t - Real.pi < 0 := by linarith [Real.arctan_lt_pi_div_two t]
          linarith [mul_pos_of_neg_of_neg h1 h2]
        · rw [hteq]; norm_num
        · have harc : 2 * Real.arctan t - Real.pi = -(2 * Real.arctan t⁻¹) := by
            linarith [Real.arctan_inv_of_pos ht]
          have hlt : Real.arctan t⁻¹ < t⁻¹ := arctan_lt_self_of_pos (inv_pos.mpr ht)
          have hsq : 0 < t ^ 2 - 1 := by nlinarith
          have hmul : 2 * (t ^ 2 - 1) * Real.arctan t⁻¹ < 2 * (t ^ 2 - 1) * t⁻¹ :=
            mul_lt_mul_of_pos_left hlt (by positivity)
          have hid : 2 * t - 2 * (t ^ 2 - 1) * t⁻¹ = 2 / t := by
            field_simp [ht.ne']; ring
          have hdiv : 0 < 2 / t := div_pos zero_lt_two ht
          rw [harc]; linarith
      have hden_pos : 0 < (t ^ 2 + 1) ^ 2 * (2 * Real.arctan t - Real.pi) ^ 2 := by
        have hne : 2 * Real.arctan t - Real.pi ≠ 0 := by linarith
        positivity
      exact div_pos (mul_pos zero_lt_two hf_pos) hden_pos
  intro x hx y hy hxy
  have hlt := hψ_mono (mul_pos hα hx) (mul_pos hα hy) (mul_lt_mul_of_pos_left hxy hα)
  have heq : ∀ u : ℝ,
      u * (α / ((1 + (α * u) ^ 2) * (Real.pi / 2 - Real.arctan (α * u)))) = ψ (α * u) :=
    fun u ↦ by dsimp [ψ]; ring
  rwa [← heq x, ← heq y] at hlt

/-- Equivalence between `halfCauchyDensity α x / halfCauchySurvival α x` and the explicit
half-Cauchy hazard function on `(0, ∞)`. -/
theorem halfCauchyHazard_eq (α : ℝ) {x : ℝ} (hx : 0 < x) :
    halfCauchyDensity α x / halfCauchySurvival α x =
      α / ((1 + (α * x) ^ 2) * (Real.pi / 2 - Real.arctan (α * x))) := by
  rw [halfCauchyDensity_of_pos α hx, halfCauchySurvival_of_nonneg α hx.le]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : 1 + (α * x) ^ 2 ≠ 0 := by positivity
  have h2 : Real.pi / 2 - Real.arctan (α * x) ≠ 0 :=
    (sub_pos.mpr (Real.arctan_lt_pi_div_two (α * x))).ne'
  have h3 : 1 - 2 / Real.pi * Real.arctan (α * x) ≠ 0 :=
    (one_sub_two_div_pi_arctan_pos (α * x)).ne'
  field_simp [hpi, h1, h2, h3]

/-- Hazard-ratio admissibility characterization (`main.tex:571-575`): for `α > 0`,
`0 ≤ r(x, τ) ≤ 1` for all `x > 0` iff `τ ∈ [0, 1]`. -/
theorem halfCauchy_hazardRatio_bounds_iff {α τ : ℝ} (hα : 0 < α) :
    (∀ x > 0,
        0 ≤ hazardRatio
          (fun u ↦ α / ((1 + (α * u) ^ 2) * (Real.pi / 2 - Real.arctan (α * u)))) x τ ∧
        hazardRatio
          (fun u ↦ α / ((1 + (α * u) ^ 2) * (Real.pi / 2 - Real.arctan (α * u)))) x τ ≤ 1) ↔
      τ ∈ Icc 0 1 := by
  let h₀ : ℝ → ℝ := fun u ↦ α / ((1 + (α * u) ^ 2) * (Real.pi / 2 - Real.arctan (α * u)))
  have hh₀_pos : ∀ u : ℝ, 0 < h₀ u := fun u ↦ by
    dsimp [h₀]
    exact div_pos hα (mul_pos (by positivity) (sub_pos.mpr (Real.arctan_lt_pi_div_two _)))
  have hs : StrictMonoOn (scaledHazard h₀) (Ioi 0) :=
    (strictMonoOn_scaledHazard_halfCauchy hα).congr fun x _ ↦ (scaledHazard_apply h₀ x).symm
  by_cases hτ : 0 ≤ τ
  · refine ⟨fun hA ↦ ?_, fun hB x hx ↦
      hazardRatio_mem_Icc_of_scaledHazard_monotoneOn (fun x _ ↦ hh₀_pos x) hs.monotoneOn hB hx⟩
    rcases tau_mem_Icc_or_scaledHazard_const (fun x _ ↦ hh₀_pos x) hτ hs.monotoneOn hA with
      hmem | ⟨K, _, hK⟩
    · exact hmem
    · exfalso
      have h12 := hs zero_lt_one (by norm_num : (0 : ℝ) < 2) one_lt_two
      rw [hK 1 zero_lt_one, hK 2 (by norm_num)] at h12
      exact lt_irrefl K h12
  · have hτ_neg : τ < 0 := not_le.mp hτ
    refine ⟨fun hA ↦ ?_, fun hB ↦ absurd hB.1 hτ⟩
    have hr1 := (hA 1 zero_lt_one).1
    rw [hazardRatio_of_ne_zero h₀ 1 hτ_neg.ne] at hr1
    linarith [div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hτ_neg (hh₀_pos (τ * 1))) (hh₀_pos 1)]

/-! ### Appendix A.5 bivariate density, positivity, log-likelihood, and joint measure -/

/-- Exact bivariate half-Cauchy AFC density on `(0, ∞)²`, vanishing outside `(0, ∞)²`
(`main.tex:1165-1185`). -/
def halfCauchyJointDensity (α γ τ x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    4 * α * γ /
        (Real.pi * ((α * x) ^ 2 + 1) *
          ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) ^ 2 *
          ((α * τ * x) ^ 2 + 1)) *
      (-2 * (Real.pi * γ) ^ 2 * τ * y ^ 2 * ((α * x) ^ 2 + 1) *
          (2 * Real.arctan (α * x) - Real.pi) +
        τ * ((α * x) ^ 2 + 1) *
          ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) *
          (2 * Real.arctan (α * x) - Real.pi) -
        ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) *
          ((α * τ * x) ^ 2 + 1) * (2 * Real.arctan (α * τ * x) - Real.pi))
  else 0

theorem halfCauchyJointDensity_def (α γ τ x y : ℝ) :
    halfCauchyJointDensity α γ τ x y =
      if 0 < x ∧ 0 < y then
        4 * α * γ /
            (Real.pi * ((α * x) ^ 2 + 1) *
              ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) ^ 2 *
              ((α * τ * x) ^ 2 + 1)) *
          (-2 * (Real.pi * γ) ^ 2 * τ * y ^ 2 * ((α * x) ^ 2 + 1) *
              (2 * Real.arctan (α * x) - Real.pi) +
            τ * ((α * x) ^ 2 + 1) *
              ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) *
              (2 * Real.arctan (α * x) - Real.pi) -
            ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) *
              ((α * τ * x) ^ 2 + 1) * (2 * Real.arctan (α * τ * x) - Real.pi))
      else 0 := by
  rfl

@[simp, grind =]
theorem halfCauchyJointDensity_of_pos (α γ τ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    halfCauchyJointDensity α γ τ x y =
      4 * α * γ /
          (Real.pi * ((α * x) ^ 2 + 1) *
            ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) ^ 2 *
            ((α * τ * x) ^ 2 + 1)) *
        (-2 * (Real.pi * γ) ^ 2 * τ * y ^ 2 * ((α * x) ^ 2 + 1) *
            (2 * Real.arctan (α * x) - Real.pi) +
          τ * ((α * x) ^ 2 + 1) *
            ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) *
            (2 * Real.arctan (α * x) - Real.pi) -
          ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) *
            ((α * τ * x) ^ 2 + 1) * (2 * Real.arctan (α * τ * x) - Real.pi)) := by
  rw [halfCauchyJointDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h]

@[simp, grind =]
theorem halfCauchyJointDensity_of_nonpos_left (α γ τ : ℝ) {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    halfCauchyJointDensity α γ τ x y = 0 := by
  rw [halfCauchyJointDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hx)]

@[simp, grind =]
theorem halfCauchyJointDensity_of_nonpos_right (α γ τ : ℝ) (x : ℝ) {y : ℝ} (hy : y ≤ 0) :
    halfCauchyJointDensity α γ τ x y = 0 := by
  rw [halfCauchyJointDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr hy)]

/-- Agreement between `afcJointDensity` and `halfCauchyJointDensity` for `γ > 0`. -/
theorem afcJointDensity_halfCauchy_eq (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (τ x y : ℝ) :
    afcJointDensity (halfCauchySurvival α) (halfCauchyDensity α) (halfCauchyDensity 1)
        (halfCauchyAccel α γ τ) (halfCauchyAccelDeriv α γ τ) x y =
      halfCauchyJointDensity α γ τ x y := by
  by_cases hxy : 0 < x ∧ 0 < y
  · rcases hxy with ⟨hx, hy⟩
    have hβ_pos : 0 < halfCauchyAccel α γ τ x := by
      rw [halfCauchyAccel_of_nonneg α γ τ hx.le]
      exact div_pos hγ (one_sub_two_div_pi_arctan_pos _)
    have hβy_pos : 0 < halfCauchyAccel α γ τ x * y := mul_pos hβ_pos hy
    rw [afcJointDensity_of_pos _ _ _ _ _ hx hy, halfCauchyJointDensity_of_pos α γ τ hx hy,
      halfCauchyDensity_of_pos α hx, halfCauchySurvival_of_nonneg α hx.le,
      halfCauchyDensity_of_pos 1 hβy_pos, deriv_mul_halfCauchyDensity_one hβy_pos,
      halfCauchyAccel_of_nonneg α γ τ hx.le, halfCauchyAccelDeriv_def]
    set u := γ / (1 - 2 / Real.pi * Real.arctan (α * τ * x)) * y
    set a := Real.pi - 2 * Real.arctan (α * x)
    set b := Real.pi - 2 * Real.arctan (α * τ * x)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ha_pos : 0 < a := pi_sub_two_arctan_pos (α * x)
    have hb_pos : 0 < b := pi_sub_two_arctan_pos (α * τ * x)
    have h1b_eq : 1 - 2 / Real.pi * Real.arctan (α * τ * x) = b / Real.pi := by
      dsimp [b]; field_simp [hpi]
    have h1a_eq : 1 - 2 / Real.pi * Real.arctan (α * x) = a / Real.pi := by
      dsimp [a]; field_simp [hpi]
    have hu_eq : u = Real.pi * γ * y / b := by
      dsimp [u]; rw [h1b_eq]; field_simp [hpi, hb_pos.ne']
    have hu_sq1 : 1 + (1 * u) ^ 2 = ((Real.pi * γ * y) ^ 2 + b ^ 2) / b ^ 2 := by
      rw [one_mul, hu_eq]; field_simp [hb_pos.ne']; ring
    have hu_sq2 : u ^ 2 + 1 = ((Real.pi * γ * y) ^ 2 + b ^ 2) / b ^ 2 := by
      rw [hu_eq]; field_simp [hb_pos.ne']
    have hu_sub : 1 - u ^ 2 = (b ^ 2 - (Real.pi * γ * y) ^ 2) / b ^ 2 := by
      rw [hu_eq]; field_simp [hb_pos.ne']
    have hb_sq : (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2 = b ^ 2 := by dsimp [b]; ring
    have ha_neg : 2 * Real.arctan (α * x) - Real.pi = -a := by dsimp [a]; ring
    have hb_neg : 2 * Real.arctan (α * τ * x) - Real.pi = -b := by dsimp [b]; ring
    rw [hu_sq1, hu_sq2, hu_sub, h1a_eq, h1b_eq, hb_sq, ha_neg, hb_neg]
    have hA : (α * x) ^ 2 + 1 ≠ 0 := by positivity
    have hA' : 1 + (α * x) ^ 2 ≠ 0 := by positivity
    have hT : (α * τ * x) ^ 2 + 1 ≠ 0 := by positivity
    have hP : (Real.pi * γ * y) ^ 2 + b ^ 2 ≠ 0 := by positivity
    field_simp [hpi, ha_pos.ne', hb_pos.ne', hA, hA', hT, hP]
    ring
  · by_cases hx : 0 < x
    · have hy : y ≤ 0 := not_lt.mp fun hy ↦ hxy ⟨hx, hy⟩
      rw [afcJointDensity_of_nonpos_right _ _ _ _ _ x hy,
        halfCauchyJointDensity_of_nonpos_right α γ τ x hy]
    · have hxle : x ≤ 0 := not_lt.mp hx
      rw [afcJointDensity_of_nonpos_left _ _ _ _ _ hxle y,
        halfCauchyJointDensity_of_nonpos_left α γ τ hxle y]

private lemma halfCauchyJointBracket_pos {α γ τ x y : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) (hx : 0 < x) (hy : 0 < y) :
    0 < -2 * (Real.pi * γ) ^ 2 * τ * y ^ 2 * ((α * x) ^ 2 + 1) *
        (2 * Real.arctan (α * x) - Real.pi) +
      τ * ((α * x) ^ 2 + 1) *
        ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) *
        (2 * Real.arctan (α * x) - Real.pi) -
      ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) *
        ((α * τ * x) ^ 2 + 1) * (2 * Real.arctan (α * τ * x) - Real.pi) := by
  set A := (α * x) ^ 2 + 1
  set T := (α * τ * x) ^ 2 + 1
  set a := Real.pi - 2 * Real.arctan (α * x)
  set b := Real.pi - 2 * Real.arctan (α * τ * x)
  set p := (Real.pi * γ * y) ^ 2
  have ha : 0 < a := pi_sub_two_arctan_pos (α * x)
  have hb : 0 < b := pi_sub_two_arctan_pos (α * τ * x)
  have hA : 0 < A := by positivity
  have hT : 0 < T := by positivity
  have hp : 0 < p := by have := Real.pi_pos; positivity
  have hbr_eq :
      -2 * (Real.pi * γ) ^ 2 * τ * y ^ 2 * A * (2 * Real.arctan (α * x) - Real.pi) +
          τ * A * ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) *
            (2 * Real.arctan (α * x) - Real.pi) -
          ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) * T *
            (2 * Real.arctan (α * τ * x) - Real.pi) =
        p * (b * T + τ * a * A) + b ^ 2 * (b * T - τ * a * A) := by
    have ha' : 2 * Real.arctan (α * x) - Real.pi = -a := by dsimp [a]; ring
    have hb' : 2 * Real.arctan (α * τ * x) - Real.pi = -b := by dsimp [b]; ring
    rw [ha', hb']
    dsimp [p]
    ring
  rw [hbr_eq]
  have h1 : 0 < p * (b * T + τ * a * A) := by
    have hsum : 0 < b * T + τ * a * A := by have := hτ.1; positivity
    exact mul_pos hp hsum
  have h2 : 0 ≤ b * T - τ * a * A := by
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · simp only [zero_mul, sub_zero]; positivity
    · have hmono := (strictMonoOn_scaledHazard_halfCauchy hα).monotoneOn
        (mem_Ioi.mpr (mul_pos hτ_pos hx)) (mem_Ioi.mpr hx) (by nlinarith [hτ.2])
      have ha2 : Real.pi / 2 - Real.arctan (α * x) = a / 2 := by dsimp [a]; ring
      have hb2 : Real.pi / 2 - Real.arctan (α * (τ * x)) = b / 2 := by
        dsimp [b]; rw [mul_assoc]; ring
      rw [show 1 + (α * (τ * x)) ^ 2 = T by dsimp [T]; ring,
        show 1 + (α * x) ^ 2 = A by dsimp [A]; ring, ha2, hb2] at hmono
      have hdiv_le : τ * x * (α / (T * (b / 2))) ≤ x * (α / (A * (a / 2))) := hmono
      have hprod : 0 < T * (b / 2) * (A * (a / 2)) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hdiv_le hprod.le
      have hTb : T * (b / 2) ≠ 0 := by positivity
      have hAa : A * (a / 2) ≠ 0 := by positivity
      field_simp [hTb, hAa, hx.ne', hα.ne'] at hmul
      linarith
  linarith [mul_nonneg (sq_nonneg b) h2]

/-- Strict positivity of `halfCauchyJointDensity` on `(0, ∞)²` for `α, γ > 0` and `τ ∈ [0, 1]`.
-/
theorem halfCauchyJointDensity_pos {α γ τ x y : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) (hx : 0 < x) (hy : 0 < y) :
    0 < halfCauchyJointDensity α γ τ x y := by
  rw [halfCauchyJointDensity_of_pos α γ τ hx hy]
  have hpi := Real.pi_pos
  have hbr := halfCauchyJointBracket_pos hα hγ hτ hx hy
  have hP : 0 < (Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2 := by
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (by linarith [pi_sub_two_arctan_pos (α * τ * x)]))
  positivity

/-- Sample log-likelihood `ℓ(α, γ, τ)` for the half-Cauchy AFC model (`main.tex:1189-1210`). -/
def halfCauchyLogLikelihood {n : ℕ} (obs : Fin n → ℝ × ℝ) (α γ τ : ℝ) : ℝ :=
  ∑ i, (Real.log (4 * α * γ) - Real.log Real.pi -
    Real.log ((α * (obs i).1) ^ 2 + 1) -
    Real.log (((Real.pi * γ * (obs i).2) ^ 2 +
      (2 * Real.arctan (α * τ * (obs i).1) - Real.pi) ^ 2) ^ 2) -
    Real.log ((α * τ * (obs i).1) ^ 2 + 1) +
    Real.log (-2 * (Real.pi * γ) ^ 2 * τ * (obs i).2 ^ 2 *
        ((α * (obs i).1) ^ 2 + 1) * (2 * Real.arctan (α * (obs i).1) - Real.pi) +
      τ * ((α * (obs i).1) ^ 2 + 1) *
        ((Real.pi * γ * (obs i).2) ^ 2 +
          (2 * Real.arctan (α * τ * (obs i).1) - Real.pi) ^ 2) *
        (2 * Real.arctan (α * (obs i).1) - Real.pi) -
      ((Real.pi * γ * (obs i).2) ^ 2 +
          (2 * Real.arctan (α * τ * (obs i).1) - Real.pi) ^ 2) *
        ((α * τ * (obs i).1) ^ 2 + 1) *
        (2 * Real.arctan (α * τ * (obs i).1) - Real.pi)))

theorem halfCauchyLogLikelihood_def {n : ℕ} (obs : Fin n → ℝ × ℝ) (α γ τ : ℝ) :
    halfCauchyLogLikelihood obs α γ τ =
      ∑ i, (Real.log (4 * α * γ) - Real.log Real.pi -
        Real.log ((α * (obs i).1) ^ 2 + 1) -
        Real.log (((Real.pi * γ * (obs i).2) ^ 2 +
          (2 * Real.arctan (α * τ * (obs i).1) - Real.pi) ^ 2) ^ 2) -
        Real.log ((α * τ * (obs i).1) ^ 2 + 1) +
        Real.log (-2 * (Real.pi * γ) ^ 2 * τ * (obs i).2 ^ 2 *
            ((α * (obs i).1) ^ 2 + 1) * (2 * Real.arctan (α * (obs i).1) - Real.pi) +
          τ * ((α * (obs i).1) ^ 2 + 1) *
            ((Real.pi * γ * (obs i).2) ^ 2 +
              (2 * Real.arctan (α * τ * (obs i).1) - Real.pi) ^ 2) *
            (2 * Real.arctan (α * (obs i).1) - Real.pi) -
          ((Real.pi * γ * (obs i).2) ^ 2 +
              (2 * Real.arctan (α * τ * (obs i).1) - Real.pi) ^ 2) *
            ((α * τ * (obs i).1) ^ 2 + 1) *
            (2 * Real.arctan (α * τ * (obs i).1) - Real.pi))) := by
  rfl

/-- Sum of `log (halfCauchyJointDensity α γ τ xᵢ yᵢ)` equals `halfCauchyLogLikelihood`. -/
theorem sum_log_halfCauchyJointDensity_eq_halfCauchyLogLikelihood {n : ℕ}
    {obs : Fin n → ℝ × ℝ} {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hobs : ∀ i, 0 < (obs i).1 ∧ 0 < (obs i).2) :
    (∑ i, Real.log (halfCauchyJointDensity α γ τ (obs i).1 (obs i).2)) =
      halfCauchyLogLikelihood obs α γ τ := by
  rw [halfCauchyLogLikelihood_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hx, hy⟩ := hobs i
  rw [halfCauchyJointDensity_of_pos α γ τ hx hy]
  set x := (obs i).1
  set y := (obs i).2
  set num := (4 * α * γ : ℝ)
  set A := (α * x) ^ 2 + 1
  set T := (α * τ * x) ^ 2 + 1
  set P2 := ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) ^ 2
  set br := -2 * (Real.pi * γ) ^ 2 * τ * y ^ 2 * A * (2 * Real.arctan (α * x) - Real.pi) +
    τ * A * ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) *
      (2 * Real.arctan (α * x) - Real.pi) -
    ((Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2) * T *
      (2 * Real.arctan (α * τ * x) - Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnum : 0 < num := by positivity
  have hA : 0 < A := by positivity
  have hT : 0 < T := by positivity
  have hP2 : 0 < P2 := by
    have hP : 0 < (Real.pi * γ * y) ^ 2 + (2 * Real.arctan (α * τ * x) - Real.pi) ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (by linarith [pi_sub_two_arctan_pos (α * τ * x)]))
    exact pow_pos hP 2
  have hbr : 0 < br := halfCauchyJointBracket_pos hα hγ hτ hx hy
  have hden : 0 < Real.pi * A * P2 * T := by positivity
  rw [Real.log_mul (div_pos hnum hden).ne' hbr.ne', Real.log_div hnum.ne' hden.ne',
    Real.log_mul (mul_pos (mul_pos hpi hA) hP2).ne' hT.ne',
    Real.log_mul (mul_pos hpi hA).ne' hP2.ne', Real.log_mul hpi.ne' hA.ne']
  ring

/-- Canonical bivariate probability measure on `ℝ × ℝ` for the half-Cauchy AFC model. -/
def halfCauchyJointMeasure (α γ τ : ℝ) : Measure (ℝ × ℝ) :=
  afcJointMeasure (halfCauchySurvival α) (halfCauchyDensity α) (halfCauchyDensity 1)
    (halfCauchyAccel α γ τ) (halfCauchyAccelDeriv α γ τ)

theorem halfCauchyJointMeasure_def (α γ τ : ℝ) :
    halfCauchyJointMeasure α γ τ =
      afcJointMeasure (halfCauchySurvival α) (halfCauchyDensity α) (halfCauchyDensity 1)
        (halfCauchyAccel α γ τ) (halfCauchyAccelDeriv α γ τ) := by
  rfl

private lemma halfCauchy_afc_side_conditions {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Tendsto (fun t : ℝ ↦ t * halfCauchyDensity 1 t) atTop (𝓝 0) ∧
      (∀ t > 0, DifferentiableAt ℝ (halfCauchyDensity 1) t) ∧
      ContinuousWithinAt (fun t : ℝ ↦ t * halfCauchyDensity 1 t) (Ici 0) 0 ∧
      Measurable (halfCauchySurvival α) ∧
      ContinuousWithinAt (halfCauchyAccel α γ τ) (Ici 0) 0 ∧
      (∀ x ≥ 0, 0 < halfCauchyAccel α γ τ x) ∧
      (∀ x > 0, HasDerivAt (halfCauchyAccel α γ τ) (halfCauchyAccelDeriv α γ τ x) x) ∧
      Measurable (halfCauchyAccel α γ τ) ∧
      Measurable (halfCauchyAccelDeriv α γ τ) ∧
      (∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity (halfCauchySurvival α) (halfCauchyDensity α)
        (halfCauchyDensity 1) (halfCauchyAccel α γ τ) (halfCauchyAccelDeriv α γ τ) x y) := by
  refine ⟨?_, ?_, ?_, Measurable.ite measurableSet_Ici (by fun_prop) measurable_const, ?_,
    fun x hx ↦ ?_, ?_, Measurable.ite measurableSet_Ici (by fun_prop) measurable_const,
    by rw [funext (halfCauchyAccelDeriv_def α γ τ)]; fun_prop, fun x hx y hy ↦ ?_⟩
  · have hinv : Tendsto (fun t : ℝ ↦ (2 / Real.pi) * t⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 / Real.pi)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [halfCauchyDensity_of_pos 1 ht]; have := Real.pi_pos; positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [halfCauchyDensity_of_pos 1 ht, mul_one, one_mul]
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1 : t ^ 2 ≤ 1 + t ^ 2 := by linarith
      have hdiv : t * (2 / (Real.pi * (1 + t ^ 2))) ≤ t * (2 / (Real.pi * t ^ 2)) := by
        gcongr
      refine hdiv.trans_eq ?_
      field_simp [hpi.ne', ht.ne']
  · intro t ht
    have hd : DifferentiableAt ℝ (fun u : ℝ ↦ 2 * (1 : ℝ) / (Real.pi * (1 + (1 * u) ^ 2))) t :=
      DifferentiableAt.div (differentiableAt_const _)
        ((differentiableAt_const _).mul ((differentiableAt_const _).add
          (((differentiableAt_const _).mul differentiableAt_id).pow 2))) (by
        have := Real.pi_pos; positivity)
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with u hu using halfCauchyDensity_of_pos 1 hu)
  · have hc0 : ContinuousAt (fun t : ℝ ↦ t * (2 * (1 : ℝ) / (Real.pi * (1 + (1 * t) ^ 2)))) 0 :=
      continuousAt_id.mul (continuousAt_const.div
        (continuousAt_const.mul (continuousAt_const.add
          ((continuousAt_const.mul continuousAt_id).pow 2))) (by
          have := Real.pi_pos; positivity))
    refine hc0.continuousWithinAt.congr (fun t ht ↦ ?_) (by simp)
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · simp
    · rw [halfCauchyDensity_of_pos 1 ht_pos]
  · have hc : ContinuousWithinAt
        (fun x : ℝ ↦ γ / (1 - 2 / Real.pi * Real.arctan (α * τ * x))) (Ici 0) 0 :=
      continuousWithinAt_const.div
        (continuousWithinAt_const.sub (continuousWithinAt_const.mul
          (Real.continuous_arctan.comp (continuous_const.mul continuous_id)).continuousWithinAt))
        (one_sub_two_div_pi_arctan_pos _).ne'
    exact hc.congr (fun x hx ↦ halfCauchyAccel_of_nonneg α γ τ hx) (by simp)
  · rw [halfCauchyAccel_of_nonneg α γ τ hx]
    exact div_pos hγ (one_sub_two_div_pi_arctan_pos _)
  · intro x hx
    have hden := hasDerivAt_one_sub_two_div_pi_arctan (α * τ) x
    have hd := (hasDerivAt_const x γ).div hden (one_sub_two_div_pi_arctan_pos _).ne'
    have heq : (fun u : ℝ ↦ γ / (1 - 2 / Real.pi * Real.arctan (α * τ * u))) =ᶠ[𝓝 x]
        halfCauchyAccel α γ τ := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      exact (halfCauchyAccel_of_nonneg α γ τ (mem_Ioi.mp hu).le).symm
    refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [halfCauchyAccelDeriv_def]
    have hpi := Real.pi_ne_zero
    have hT : (α * τ * x) ^ 2 + 1 ≠ 0 := by positivity
    have hT' : 1 + (α * τ * x) ^ 2 ≠ 0 := by positivity
    have hb : Real.pi - 2 * Real.arctan (α * τ * x) ≠ 0 := (pi_sub_two_arctan_pos _).ne'
    have h1b : 1 - 2 / Real.pi * Real.arctan (α * τ * x) ≠ 0 :=
      (one_sub_two_div_pi_arctan_pos _).ne'
    field_simp [hpi, hT, hT', hb, h1b]
    ring
  · rw [afcJointDensity_halfCauchy_eq α hγ τ x y]
    exact (halfCauchyJointDensity_pos hα hγ hτ hx hy).le

/-- For `α, γ > 0` and `τ ∈ [0, 1]`, `halfCauchyJointMeasure α γ τ` is a probability measure. -/
theorem isProbabilityMeasure_halfCauchyJointMeasure {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    IsProbabilityMeasure (halfCauchyJointMeasure α γ τ) := by
  obtain ⟨htf, hfd, hfc, hSm, _, hβp, _, hβm, hβ'm, hnn⟩ :=
    halfCauchy_afc_side_conditions hα hγ hτ
  exact isProbabilityMeasure_afcJointMeasure (isSmoothLifetimePair_halfCauchy hα)
    (isSmoothLifetimePair_halfCauchy zero_lt_one) htf hfd hfc hSm hβp hβm hβ'm hnn

/-- `(Prod.fst, Prod.snd)` under `halfCauchyJointMeasure` has PDF `halfCauchyJointDensity`. -/
theorem hasBivariatePDF_halfCauchyJointMeasure {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasBivariatePDF Prod.fst Prod.snd (halfCauchyJointMeasure α γ τ)
      (halfCauchyJointDensity α γ τ) := by
  obtain ⟨_, _, _, hSm, _, _, _, hβm, hβ'm, hnn⟩ :=
    halfCauchy_afc_side_conditions hα hγ hτ
  have hpdf := hasBivariatePDF_afcJointMeasure hSm
    (isSmoothLifetimePair_iff.mp (isSmoothLifetimePair_halfCauchy hα)).2.2.2.2.2
    (isSmoothLifetimePair_iff.mp (isSmoothLifetimePair_halfCauchy zero_lt_one)).2.2.2.2.2
    hβm hβ'm hnn
  have heq : afcJointDensity (halfCauchySurvival α) (halfCauchyDensity α) (halfCauchyDensity 1)
      (halfCauchyAccel α γ τ) (halfCauchyAccelDeriv α γ τ) =
      halfCauchyJointDensity α γ τ := by
    ext x y; exact afcJointDensity_halfCauchy_eq α hγ τ x y
  rwa [← halfCauchyJointMeasure_def, heq] at hpdf

/-- Joint survival formula for `halfCauchyJointMeasure` on `[0, ∞)²` (`main.tex:563`). -/
theorem jointSurvival_halfCauchyJointMeasure {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    jointSurvival (halfCauchyJointMeasure α γ τ) x y =
      (1 / Real.pi ^ 2) * (2 * Real.arctan (α * x) - Real.pi) *
        (2 * Real.arctan (halfCauchyAccel α γ τ x * y) - Real.pi) := by
  obtain ⟨htf, hfd, hfc, hSm, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    halfCauchy_afc_side_conditions hα hγ hτ
  rw [halfCauchyJointMeasure_def, jointSurvival_afcJointMeasure
    (isSmoothLifetimePair_halfCauchy hα) (isSmoothLifetimePair_halfCauchy zero_lt_one)
    htf hfd hfc hSm hβc hβp hβd hβm hβ'm hnn hx hy]
  exact halfCauchy_jointSurvival_formula α hγ.le τ hx hy

/-- `(Prod.fst, Prod.snd)` on `halfCauchyJointMeasure` satisfies
`HasAcceleratedFailureConditionals`. -/
theorem hasAcceleratedFailureConditionals_halfCauchyJointMeasure {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasAcceleratedFailureConditionals Prod.fst Prod.snd
      (halfCauchyJointMeasure α γ τ) (halfCauchySurvival α) (halfCauchySurvival 1)
      (halfCauchyAccel α γ τ) := by
  obtain ⟨htf, hfd, hfc, hSm, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    halfCauchy_afc_side_conditions hα hγ hτ
  exact hasAcceleratedFailureConditionals_afcJointMeasure
    (isSmoothLifetimePair_halfCauchy hα) (isSmoothLifetimePair_halfCauchy zero_lt_one)
    htf hfd hfc hSm hβc hβp hβd hβm hβ'm hnn

private lemma survivalFun_halfCauchyMeasure {α : ℝ} (hα : 0 < α) (x : ℝ) :
    survivalFun (TauCeti.Probability.halfCauchyMeasure α⁻¹) x =
      if 0 < x then halfCauchySurvival α x else 1 := by
  have hαi : 0 < α⁻¹ := inv_pos.mpr hα
  rw [survivalFun_def]
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte]
    rw [TauCeti.Probability.halfCauchyMeasure,
      TauCeti.Probability.cdf_halfStudentTMeasure_of_nonneg one_pos hαi hx.le,
      TauCeti.Probability.studentTMeasure_one,
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
      halfCauchySurvival_of_nonneg α hx.le]
    push_cast
    rw [sub_zero, div_one, div_inv_eq_mul, mul_comm x α]
    ring
  · simp only [hx, ↓reduceIte]
    rcases eq_or_lt_of_le (not_lt.mp hx) with rfl | hx_neg
    · rw [TauCeti.Probability.halfCauchyMeasure,
        TauCeti.Probability.cdf_halfStudentTMeasure_of_nonneg one_pos hαi le_rfl,
        TauCeti.Probability.studentTMeasure_one,
        TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
      simp
    · rw [TauCeti.Probability.halfCauchyMeasure,
        TauCeti.Probability.cdf_halfStudentTMeasure_of_neg one_pos hαi hx_neg, sub_zero]

/-- First marginal law `(halfCauchyJointMeasure α γ τ).fst = halfCauchyMeasure α⁻¹`. -/
theorem fst_halfCauchyJointMeasure_eq {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (halfCauchyJointMeasure α γ τ).fst = TauCeti.Probability.halfCauchyMeasure α⁻¹ := by
  have : IsProbabilityMeasure (halfCauchyJointMeasure α γ τ) :=
    isProbabilityMeasure_halfCauchyJointMeasure hα hγ hτ
  have : IsProbabilityMeasure (halfCauchyJointMeasure α γ τ).fst :=
    ⟨by rw [Measure.fst, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
          measure_univ]⟩
  have : IsProbabilityMeasure (TauCeti.Probability.halfCauchyMeasure α⁻¹) :=
    TauCeti.Probability.isProbabilityMeasure_halfStudentTMeasure one_pos (inv_pos.mpr hα)
  obtain ⟨htf, hfd, hfc, hSm, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    halfCauchy_afc_side_conditions hα hγ hτ
  rw [← survivalFun_eq_iff]
  intro x
  rw [halfCauchyJointMeasure_def, survivalFun_fst_afcJointMeasure
    (isSmoothLifetimePair_halfCauchy hα) (isSmoothLifetimePair_halfCauchy zero_lt_one)
    htf hfd hfc hSm hβc hβp hβd hβm hβ'm hnn x, survivalFun_halfCauchyMeasure hα x]

/-- `HasLaw` form of the first marginal of `halfCauchyJointMeasure`. -/
theorem hasLaw_fst_halfCauchyJointMeasure {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasLaw Prod.fst (TauCeti.Probability.halfCauchyMeasure α⁻¹)
      (halfCauchyJointMeasure α γ τ) := by
  rw [← fst_halfCauchyJointMeasure_eq hα hγ hτ, Measure.fst]
  exact hasLaw_map measurable_fst.aemeasurable

/-- Second marginal law `(halfCauchyJointMeasure α γ τ).snd = halfCauchyMeasure γ⁻¹`. -/
theorem snd_halfCauchyJointMeasure_eq {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (halfCauchyJointMeasure α γ τ).snd = TauCeti.Probability.halfCauchyMeasure γ⁻¹ := by
  have : IsProbabilityMeasure (halfCauchyJointMeasure α γ τ) :=
    isProbabilityMeasure_halfCauchyJointMeasure hα hγ hτ
  have : IsProbabilityMeasure (halfCauchyJointMeasure α γ τ).snd :=
    ⟨by rw [Measure.snd, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
          measure_univ]⟩
  have : IsProbabilityMeasure (TauCeti.Probability.halfCauchyMeasure γ⁻¹) :=
    TauCeti.Probability.isProbabilityMeasure_halfStudentTMeasure one_pos (inv_pos.mpr hγ)
  obtain ⟨htf, hfd, hfc, hSm, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    halfCauchy_afc_side_conditions hα hγ hτ
  rw [← survivalFun_eq_iff]
  intro y
  rw [halfCauchyJointMeasure_def, survivalFun_snd_afcJointMeasure
    (isSmoothLifetimePair_halfCauchy hα) (isSmoothLifetimePair_halfCauchy zero_lt_one)
    htf hfd hfc hSm hβc hβp hβd hβm hβ'm hnn y, survivalFun_halfCauchyMeasure hγ y]
  by_cases hy : 0 < y
  · simp only [hy, ↓reduceIte, halfCauchyAccel_zero]
    rw [halfCauchySurvival_of_nonneg 1 (mul_pos hγ hy).le, halfCauchySurvival_of_nonneg γ hy.le,
      one_mul]
  · simp [hy]

/-- `HasLaw` form of the second marginal of `halfCauchyJointMeasure`. -/
theorem hasLaw_snd_halfCauchyJointMeasure {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasLaw Prod.snd (TauCeti.Probability.halfCauchyMeasure γ⁻¹)
      (halfCauchyJointMeasure α γ τ) := by
  rw [← snd_halfCauchyJointMeasure_eq hα hγ hτ, Measure.snd]
  exact hasLaw_map measurable_snd.aemeasurable

/-- Non-integrability of the first coordinate `X` under `halfCauchyJointMeasure α γ τ`. -/
theorem not_integrable_fst_halfCauchyJointMeasure {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    ¬ Integrable Prod.fst (halfCauchyJointMeasure α γ τ) := by
  intro hint
  have hmap : Integrable id ((halfCauchyJointMeasure α γ τ).fst) := by
    rw [Measure.fst]
    exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hint
  rw [fst_halfCauchyJointMeasure_eq hα hγ hτ] at hmap
  exact TauCeti.Probability.not_integrable_id_halfCauchyMeasure (inv_pos.mpr hα) hmap

/-- Non-integrability of the second coordinate `Y` under `halfCauchyJointMeasure α γ τ`. -/
theorem not_integrable_snd_halfCauchyJointMeasure {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    ¬ Integrable Prod.snd (halfCauchyJointMeasure α γ τ) := by
  intro hint
  have hmap : Integrable id ((halfCauchyJointMeasure α γ τ).snd) := by
    rw [Measure.snd]
    exact (integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hint
  rw [snd_halfCauchyJointMeasure_eq hα hγ hτ] at hmap
  exact TauCeti.Probability.not_integrable_id_halfCauchyMeasure (inv_pos.mpr hγ) hmap

private lemma tendsto_halfCauchySurvival_nhdsGT_zero (α : ℝ) :
    Tendsto (halfCauchySurvival α) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousWithinAt (fun x : ℝ ↦ 1 - 2 / Real.pi * Real.arctan (α * x))
      (Ici 0) 0 := by fun_prop
  have hc' := hc.congr (fun x hx ↦ halfCauchySurvival_of_nonneg α hx) (by simp)
  simpa [halfCauchySurvival_zero] using hc'.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

private lemma monotoneOn_halfCauchyAccel {α γ τ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hτ : 0 ≤ τ) :
    MonotoneOn (halfCauchyAccel α γ τ) (Ici 0) := fun x hx y hy hxy ↦ by
  rw [halfCauchyAccel_of_nonneg α γ τ hx, halfCauchyAccel_of_nonneg α γ τ hy]
  have hdiv : 0 < 1 - 2 / Real.pi * Real.arctan (α * τ * y) :=
    one_sub_two_div_pi_arctan_pos _
  have hle_arg : α * τ * x ≤ α * τ * y :=
    mul_le_mul_of_nonneg_left hxy (mul_nonneg hα.le hτ)
  have harc : Real.arctan (α * τ * x) ≤ Real.arctan (α * τ * y) :=
    Real.arctan_mono hle_arg
  have hpi : 0 ≤ 2 / Real.pi := by have := Real.pi_pos; positivity
  have hden : 1 - 2 / Real.pi * Real.arctan (α * τ * y) ≤
      1 - 2 / Real.pi * Real.arctan (α * τ * x) := by
    linarith [mul_le_mul_of_nonneg_left harc hpi]
  exact div_le_div_of_nonneg_left hγ.le hdiv hden

/-- Negative quadrant dependence of `(Prod.fst, Prod.snd)` under `halfCauchyJointMeasure`. -/
theorem isNegQuadrantDepFun_halfCauchyJointMeasure {α γ τ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    IsNegQuadrantDepFun Prod.fst Prod.snd (halfCauchyJointMeasure α γ τ) := by
  have : IsProbabilityMeasure (halfCauchyJointMeasure α γ τ) :=
    isProbabilityMeasure_halfCauchyJointMeasure hα hγ hτ
  obtain ⟨_, _, _, _, hβc, _, _, _, _, _⟩ := halfCauchy_afc_side_conditions hα hγ hτ
  have hS1 := isSmoothLifetimePair_halfCauchy zero_lt_one
  exact isNegQuadrantDepFun_of_afc_monotone
    (hasAcceleratedFailureConditionals_halfCauchyJointMeasure hα hγ hτ)
    (tendsto_halfCauchySurvival_nhdsGT_zero α)
    (hβc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    (by rw [halfCauchyAccel_zero]; exact hγ)
    (hS1.strictAntiOn_Ici.antitoneOn.mono Ioi_subset_Ici_self)
    (hS1.continuousOn_Ici.mono Ioi_subset_Ici_self)
    (monotoneOn_halfCauchyAccel hα hγ hτ.1)

/-- Independence of `(Prod.fst, Prod.snd)` under `halfCauchyJointMeasure α γ 0` at `τ = 0`. -/
theorem indepFun_halfCauchyJointMeasure_zero {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Prod.fst ⟂ᵢ[halfCauchyJointMeasure α γ 0] Prod.snd := by
  have hτ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have : IsProbabilityMeasure (halfCauchyJointMeasure α γ 0) :=
    isProbabilityMeasure_halfCauchyJointMeasure hα hγ hτ
  obtain ⟨_, _, _, _, hβc, hβp, _, _, _, _⟩ := halfCauchy_afc_side_conditions hα hγ hτ
  have hS1 := isSmoothLifetimePair_halfCauchy zero_lt_one
  have hnqd := isNegQuadrantDepFun_halfCauchyJointMeasure hα hγ hτ
  have hβ_anti : AntitoneOn (halfCauchyAccel α γ 0) (Ici 0) := fun x hx y hy _ ↦ by
    simp [halfCauchyAccel_of_nonneg α γ 0 hx, halfCauchyAccel_of_nonneg α γ 0 hy]
  have hpqd := isPosQuadrantDepFun_of_afc_antitone
    (hasAcceleratedFailureConditionals_halfCauchyJointMeasure hα hγ hτ)
    (tendsto_halfCauchySurvival_nhdsGT_zero α)
    (hβc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    hβp
    (hS1.strictAntiOn_Ici.antitoneOn.mono Ioi_subset_Ici_self)
    (hS1.continuousOn_Ici.mono Ioi_subset_Ici_self)
    hβ_anti
  exact (isPosQuadrantDepFun_and_isNegQuadrantDepFun_iff_indepFun
    measurable_fst.aemeasurable measurable_snd.aemeasurable).mp ⟨hpqd, hnqd⟩

end Papers.arxiv_2511_15769
