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

public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2511_15769.DependenceSimulation
public import Papers.arxiv_2511_15769.HazardBounds
public import Papers.arxiv_2511_15769.JointMeasure
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Probability.Distributions.PoissonFactorialLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# The Weibull Accelerated Failure Conditionals Model

This module formalizes Section 4, Appendix A.3, and Appendix B.3 of
`main.tex` (`arXiv:2511.15769v1`) under standard Lean axioms:
Weibull survival, density, acceleration, scale-score `S(t)` bounds, hazard-ratio admissibility
`τ ∈ [0, 1]`, joint density and log-likelihood, `weibullJointMeasure` (`weibullMeasure`
marginals), moments, covariance, correlation range `[-\sqrt{6}/\pi, 0]`, `ν → ∞` limit, and MME.

## Source correspondence (`main.tex`, `arXiv:2511.15769v1`)

* `\label{eq: Weibull joint survival}` (`main.tex:411-425`): `weibullSurvival`, `weibullDensity`,
  `isSmoothLifetimePair_weibull`, `isProbabilityMeasure_weibullJointMeasure`,
  `jointSurvival_weibullJointMeasure`, `hasAcceleratedFailureConditionals_weibullJointMeasure`,
  `fst_weibullJointMeasure_eq`, `hasLaw_fst_weibullJointMeasure`, `snd_weibullJointMeasure_eq`,
  `hasLaw_snd_weibullJointMeasure`.
* Scale-score & hazard bounds (`main.tex:426-436`): `deriv_mul_weibullDensity_one`,
  `deriv_mul_weibullDensity_one_sign`, `afcScaleScore_weibullDensity_one`,
  `strictMonoOn_afcScaleScore_weibullDensity_one`, `sInf_afcScaleScore_weibullDensity_one_Ioo`,
  `sSup_afcScaleScore_weibullDensity_one_Ioi`, `weibull_hazardRatio_bounds_iff`, `weibullAccel`,
  `weibullAccel_eq_afcAccel`.
* Moments & `[-\sqrt{6}/\pi, 0]` (`main.tex:438-476`): `integral_fst_weibullJointMeasure`,
  `integral_snd_weibullJointMeasure`, `variance_fst_weibullJointMeasure`,
  `variance_snd_weibullJointMeasure`, `covariance_of_afc_weibull`,
  `covariance_weibullJointMeasure`, `pearsonCorr_weibullJointMeasure`,
  `strictAntiOn_pearsonCorr_weibullJointMeasure`, `indepFun_weibullJointMeasure_zero`,
  `weibullRhoMin`, `tendsto_weibullRhoMin_one_atTop`, `neg_sqrt_six_div_pi_le_weibullRhoMin`,
  `iInf_weibullRhoMin`, `pearsonCorr_weibullJointMeasure_mem_Icc`.
* Appendix A.3 (`main.tex:1096-1117`): `weibullJointDensity`, `weibullLogLikelihood`,
  `afcJointDensity_weibull_eq`, `weibullJointDensity_pos`,
  `sum_log_weibullJointDensity_eq_weibullLogLikelihood`.
* Appendix B.3 (`main.tex:1304-1305`): `weibullMME_scale_tau_recovery`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_15769

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Weibull model primitives and lifetime smoothness -/

/-- Weibull survival function `exp (-((α * x) ^ lam))` on `[0, ∞)`, equal to `1` for `x < 0`. -/
def weibullSurvival (α lam x : ℝ) : ℝ := if 0 ≤ x then Real.exp (-((α * x) ^ lam)) else 1

theorem weibullSurvival_def (α lam x : ℝ) :
    weibullSurvival α lam x = if 0 ≤ x then Real.exp (-((α * x) ^ lam)) else 1 := by rfl

@[simp, grind =]
theorem weibullSurvival_of_nonneg (α lam : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    weibullSurvival α lam x = Real.exp (-((α * x) ^ lam)) := by simp [weibullSurvival, hx]

@[simp, grind =]
theorem weibullSurvival_of_neg (α lam : ℝ) {x : ℝ} (hx : x < 0) :
    weibullSurvival α lam x = 1 := by simp [weibullSurvival, not_le.mpr hx]

theorem weibullSurvival_zero {lam : ℝ} (α : ℝ) (hlam : lam ≠ 0) :
    weibullSurvival α lam 0 = 1 := by simp [weibullSurvival, Real.zero_rpow hlam]

/-- The Weibull probability density `α * lam * (α * x) ^ (lam - 1) * exp (-((α * x) ^ lam))` on
`(0, ∞)`, vanishing on `(-∞, 0]`. -/
def weibullDensity (α lam x : ℝ) : ℝ :=
  if 0 < x then α * lam * (α * x) ^ (lam - 1) * Real.exp (-((α * x) ^ lam)) else 0

theorem weibullDensity_def (α lam x : ℝ) : weibullDensity α lam x =
    if 0 < x then α * lam * (α * x) ^ (lam - 1) * Real.exp (-((α * x) ^ lam)) else 0 := by rfl

@[simp, grind =]
theorem weibullDensity_of_pos (α lam : ℝ) {x : ℝ} (hx : 0 < x) :
    weibullDensity α lam x = α * lam * (α * x) ^ (lam - 1) * Real.exp (-((α * x) ^ lam)) := by
  simp [weibullDensity, hx]

@[simp, grind =]
theorem weibullDensity_of_nonpos (α lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    weibullDensity α lam x = 0 := by simp [weibullDensity, not_lt.mpr hx]

/-- The Weibull upper-bound acceleration function `γ * exp ((1 / ν) * (α * τ * x) ^ lam)` on
`[0, ∞)`, equal to `γ` on `(-∞, 0)`. -/
def weibullAccel (α lam γ ν τ x : ℝ) : ℝ :=
  if 0 ≤ x then γ * Real.exp ((1 / ν) * (α * τ * x) ^ lam) else γ

theorem weibullAccel_def (α lam γ ν τ x : ℝ) :
    weibullAccel α lam γ ν τ x =
      if 0 ≤ x then γ * Real.exp ((1 / ν) * (α * τ * x) ^ lam) else γ := by rfl

@[simp, grind =]
theorem weibullAccel_of_nonneg (α lam γ ν τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    weibullAccel α lam γ ν τ x = γ * Real.exp ((1 / ν) * (α * τ * x) ^ lam) := by
  simp [weibullAccel, hx]

@[simp, grind =]
theorem weibullAccel_of_neg (α lam γ ν τ : ℝ) {x : ℝ} (hx : x < 0) :
    weibullAccel α lam γ ν τ x = γ := by simp [weibullAccel, not_le.mpr hx]

theorem weibullAccel_zero (α : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (γ ν τ : ℝ) :
    weibullAccel α lam γ ν τ 0 = γ := by simp [weibullAccel, Real.zero_rpow hlam]

/-- Agreement of `weibullAccel` with the extreme-bound acceleration `afcAccel` at `c* = 1 / ν`. -/
theorem weibullAccel_eq_afcAccel (α lam γ ν : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    weibullAccel α lam γ ν τ x = afcAccel γ (1 / ν) (weibullSurvival α lam) τ x := by
  by_cases hx : 0 ≤ x
  · rw [weibullAccel_of_nonneg _ _ _ _ _ hx, afcAccel_of_nonneg _ _ _ _ hx,
      weibullSurvival_of_nonneg _ _ (mul_nonneg hτ hx), ← Real.exp_mul, div_eq_mul_inv γ,
      ← Real.exp_neg, show α * (τ * x) = α * τ * x by ring]; congr 2; ring
  · rw [weibullAccel_of_neg _ _ _ _ _ (not_le.mp hx), afcAccel_of_neg _ _ _ _ (not_le.mp hx)]

/-- For `α > 0` and `lam > 0`, `(weibullSurvival α lam, weibullDensity α lam)` is a smooth
lifetime pair. -/
theorem isSmoothLifetimePair_weibull {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IsSmoothLifetimePair (weibullSurvival α lam) (weibullDensity α lam) := by
  rw [isSmoothLifetimePair_iff]
  refine ⟨weibullSurvival_zero α hlam.ne', ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const⟩
  · exact (Real.continuous_exp.comp (((continuous_const.mul continuous_id).rpow_const
      fun _ ↦ Or.inr hlam.le).neg)).continuousWithinAt.congr
      (fun x hx ↦ weibullSurvival_of_nonneg α lam hx) (weibullSurvival_of_nonneg α lam le_rfl)
  · exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop hlam).comp
      (Tendsto.const_mul_atTop hα tendsto_id))).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ (weibullSurvival_of_nonneg α lam hx).symm)
  · have hpow : HasDerivAt (fun u : ℝ ↦ -((α * u) ^ lam))
        (-(α * lam * (α * x) ^ (lam - 1))) x :=
      ((((hasDerivAt_id x).const_mul α).rpow_const (p := lam)
        (Or.inl (mul_pos hα hx).ne')).neg).congr_deriv (by simp only [id_eq]; ring)
    exact (hpow.exp.congr_deriv (by rw [weibullDensity_of_pos α lam hx]; ring)
      ).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hx) fun u hu ↦
        weibullSurvival_of_nonneg α lam (mem_Ioi.mp hu).le)
  · rw [weibullDensity_of_pos α lam hx]; have : 0 < α * x := mul_pos hα hx; positivity

private lemma measurable_weibullSurvival (α lam : ℝ) : Measurable (weibullSurvival α lam) :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma mul_rpow_sub_one {t : ℝ} (ht : 0 < t) (p : ℝ) : t * t ^ (p - 1) = t ^ p := by
  simpa using (Real.rpow_add ht 1 (p - 1)).symm

/-! ### Scale-score `S(t)` and hazard-ratio admissibility -/

/-- Derivative `[t f₁(t)]' = ν ^ 2 * t ^ (ν - 1) * (1 - t ^ ν) * exp (-(t ^ ν))` for
`f₁ = weibullDensity 1 ν` on `(0, ∞)`. -/
theorem deriv_mul_weibullDensity_one {ν t : ℝ} (ht : 0 < t) :
    deriv (fun u : ℝ ↦ u * weibullDensity 1 ν u) t =
      ν ^ 2 * t ^ (ν - 1) * (1 - t ^ ν) * Real.exp (-(t ^ ν)) := by
  have heq : (fun u : ℝ ↦ u * weibullDensity 1 ν u) =ᶠ[𝓝 t]
      fun u : ℝ ↦ ν * u ^ ν * Real.exp (-(u ^ ν)) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [weibullDensity_of_pos 1 ν hu, one_mul, one_mul]
    linear_combination ν * Real.exp (-(u ^ ν)) * mul_rpow_sub_one (mem_Ioi.mp hu) ν
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ ν) (ν * t ^ (ν - 1)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_deriv (by ring)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u ^ ν)))
      (Real.exp (-(t ^ ν)) * -(ν * t ^ (ν - 1))) t := by simpa using hpow.neg.exp
  exact (((hpow.const_mul ν).mul hexp).congr_deriv (by ring)).congr_of_eventuallyEq heq |>.deriv

/-- Sign of `[t f₁(t)]'` across `t = 1` for `f₁ = weibullDensity 1 ν`: positive on `(0, 1)`, zero
at `1`, and negative on `(1, ∞)`. -/
theorem deriv_mul_weibullDensity_one_sign {ν : ℝ} (hν : 0 < ν) :
    (∀ t ∈ Ioo 0 1, 0 < deriv (fun u : ℝ ↦ u * weibullDensity 1 ν u) t) ∧
      deriv (fun u : ℝ ↦ u * weibullDensity 1 ν u) 1 = 0 ∧
      (∀ t ∈ Ioi 1, deriv (fun u : ℝ ↦ u * weibullDensity 1 ν u) t < 0) := by
  refine ⟨fun t ht ↦ ?_, by simp [deriv_mul_weibullDensity_one zero_lt_one], fun t ht ↦ ?_⟩
  · rw [deriv_mul_weibullDensity_one ht.1]
    have := sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hν)
    have := Real.rpow_pos_of_pos ht.1 (ν - 1); positivity
  · have ht0 := zero_lt_one.trans ht; rw [deriv_mul_weibullDensity_one ht0]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (pow_pos hν 2)
      (Real.rpow_pos_of_pos ht0 _)) (sub_neg.mpr (Real.one_lt_rpow ht hν))) (Real.exp_pos _)

/-- Closed-form scale-score `S(t) = 1 / (ν * (1 - t ^ ν))` for `weibullDensity 1 ν` on
`(0, ∞) \ {1}`. -/
theorem afcScaleScore_weibullDensity_one {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (ht1 : t ≠ 1) :
    afcScaleScore (weibullDensity 1 ν) t = 1 / (ν * (1 - t ^ ν)) := by
  have h1t : 1 - t ^ ν ≠ 0 := (lt_or_gt_of_ne ht1).elim
    (fun h ↦ (sub_pos.mpr (Real.rpow_lt_one ht.le h hν)).ne')
    fun h ↦ (sub_neg.mpr (Real.one_lt_rpow h hν)).ne
  rw [afcScaleScore_apply, weibullDensity_of_pos 1 ν ht, deriv_mul_weibullDensity_one ht, one_mul,
    one_mul]
  field_simp [hν.ne', (Real.rpow_pos_of_pos ht _).ne', Real.exp_ne_zero _, h1t]

/-- Strict monotonicity of the Weibull scale-score function on `(0, 1)` and on `(1, ∞)`. -/
theorem strictMonoOn_afcScaleScore_weibullDensity_one {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (afcScaleScore (weibullDensity 1 ν)) (Ioo 0 1) ∧
      StrictMonoOn (afcScaleScore (weibullDensity 1 ν)) (Ioi 1) := by
  refine ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · rw [afcScaleScore_weibullDensity_one hν ha.1 ha.2.ne,
      afcScaleScore_weibullDensity_one hν hb.1 hb.2.ne]
    exact one_div_lt_one_div_of_lt (mul_pos hν (sub_pos.mpr (Real.rpow_lt_one hb.1.le hb.2 hν)))
      (mul_lt_mul_of_pos_left (by linarith [Real.rpow_lt_rpow ha.1.le hab hν]) hν)
  · have ha0 := zero_lt_one.trans ha; rw [afcScaleScore_weibullDensity_one hν ha0 (ne_of_gt ha),
      afcScaleScore_weibullDensity_one hν (zero_lt_one.trans hb) (ne_of_gt hb)]
    have hlt : 1 / (ν * (b ^ ν - 1)) < 1 / (ν * (a ^ ν - 1)) :=
      one_div_lt_one_div_of_lt (mul_pos hν (sub_pos.mpr (Real.one_lt_rpow ha hν)))
        (mul_lt_mul_of_pos_left (by linarith [Real.rpow_lt_rpow ha0.le hab hν]) hν)
    have hrw : ∀ u : ℝ, 1 / (ν * (1 - u)) = -(1 / (ν * (u - 1))) := fun u ↦ by
      rw [show ν * (1 - u) = -(ν * (u - 1)) by ring, div_neg]
    rw [hrw (a ^ ν), hrw (b ^ ν)]; exact neg_lt_neg hlt

/-- Right-hand limit `lim_{t → 0⁺} S(t) = 1 / ν` for `f₁ = weibullDensity 1 ν`. -/
theorem tendsto_afcScaleScore_weibullDensity_one_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (afcScaleScore (weibullDensity 1 ν)) (𝓝[>] 0) (𝓝 (1 / ν)) := by
  have hc : ContinuousAt (fun t : ℝ ↦ 1 / (ν * (1 - t ^ ν))) 0 :=
    continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub
      (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le))))
      (by simp [Real.zero_rpow hν.ne', hν.ne'])
  exact (by simpa [Real.zero_rpow hν.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ ↦ 1 / (ν * (1 - t ^ ν))) (𝓝[>] 0) (𝓝 (1 / ν))).congr' (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (afcScaleScore_weibullDensity_one hν ht.1 ht.2.ne).symm)

/-- Exact lower scale-score bound `c* = inf_{0 < t < 1} S(t) = 1 / ν` for `weibullDensity 1 ν`. -/
theorem sInf_afcScaleScore_weibullDensity_one_Ioo {ν : ℝ} (hν : 0 < ν) :
    sInf (afcScaleScore (weibullDensity 1 ν) '' Ioo 0 1) = 1 / ν := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩; rw [afcScaleScore_weibullDensity_one hν ht.1 ht.2.ne]
    exact one_div_le_one_div_of_le (mul_pos hν (sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hν)))
      (by nlinarith [Real.rpow_pos_of_pos ht.1 ν])
  · intro w hw
    obtain ⟨t, ht, htw⟩ := (((tendsto_afcScaleScore_weibullDensity_one_nhdsGT_zero hν).eventually
      (Iio_mem_nhds hw)).and (Ioo_mem_nhdsGT zero_lt_one)).exists; exact ⟨_, ⟨t, htw, rfl⟩, ht⟩

/-- Asymptotic limit `lim_{t → ∞} S(t) = 0` for `f₁ = weibullDensity 1 ν`. -/
theorem tendsto_afcScaleScore_weibullDensity_one_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto (afcScaleScore (weibullDensity 1 ν)) atTop (𝓝 0) := by
  have htop := Tendsto.const_mul_atTop hν
    ((tendsto_rpow_atTop hν).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  exact (by simpa using (tendsto_inv_atTop_zero.comp htop).neg :
      Tendsto (fun t : ℝ ↦ -((ν * (t ^ ν + (-1)))⁻¹)) atTop (𝓝 0)).congr' (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    rw [afcScaleScore_weibullDensity_one hν (zero_lt_one.trans ht) (ne_of_gt ht), one_div,
      show ν * (1 - t ^ ν) = -(ν * (t ^ ν + (-1))) by ring, inv_neg])

/-- Exact upper scale-score bound `sup_{t > 1} S(t) = 0` for `weibullDensity 1 ν`. -/
theorem sSup_afcScaleScore_weibullDensity_one_Ioi {ν : ℝ} (hν : 0 < ν) :
    sSup (afcScaleScore (weibullDensity 1 ν) '' Ioi 1) = 0 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨2, by norm_num, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [afcScaleScore_weibullDensity_one hν (zero_lt_one.trans ht) (ne_of_gt ht)]
    exact div_nonpos_of_nonneg_of_nonpos zero_le_one
      (mul_nonpos_of_nonneg_of_nonpos hν.le (by linarith [Real.one_lt_rpow ht hν]))
  · intro w hw
    obtain ⟨t, ht, hgt⟩ := (((tendsto_afcScaleScore_weibullDensity_one_atTop hν).eventually
      (Ioi_mem_nhds hw)).and (eventually_gt_atTop (1 : ℝ))).exists; exact ⟨_, ⟨t, hgt, rfl⟩, ht⟩

/-- Weibull hazard rate `f(x) / S(x) = lam * α * (α * x) ^ (lam - 1)` on `(0, ∞)`. -/
theorem weibullHazard_eq (α lam : ℝ) {x : ℝ} (hx : 0 < x) :
    weibullDensity α lam x / weibullSurvival α lam x = lam * α * (α * x) ^ (lam - 1) := by
  rw [weibullDensity_of_pos α lam hx, weibullSurvival_of_nonneg α lam hx.le,
    mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]; ring

/-- Weibull hazard-ratio admissibility characterization `τ ∈ [0, 1]`, via
`hazardRatio_bounds_iff_of_factor_hazard_pos_exp` with `C = lam * α ^ lam`, `p = lam`, `g = 1`. -/
theorem weibull_hazardRatio_bounds_iff {α lam τ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hτ : 0 ≤ τ) :
    (∀ x > 0, 0 ≤ hazardRatio (fun u ↦ lam * α * (α * u) ^ (lam - 1)) x τ ∧
        hazardRatio (fun u ↦ lam * α * (α * u) ^ (lam - 1)) x τ ≤ 1) ↔ τ ∈ Icc 0 1 := by
  have hC : 0 < lam * α ^ lam := mul_pos hlam (Real.rpow_pos_of_pos hα lam)
  have hfac : ∀ u > 0, lam * α * (α * u) ^ (lam - 1) =
      (lam * α ^ lam) * u ^ (lam - 1) * (fun _ ↦ (1 : ℝ)) u := fun u hu ↦ by
    dsimp only; rw [mul_one, Real.mul_rpow hα.le hu.le, Real.rpow_sub_one hα.ne']
    field_simp [hα.ne']
  exact ⟨fun h ↦ (hazardRatio_bounds_iff_of_factor_hazard_pos_exp hC hlam
      (fun _ _ ↦ zero_lt_one) monotoneOn_const hfac hτ zero_lt_one).mp (h 1 zero_lt_one),
    fun h x hx ↦ (hazardRatio_bounds_iff_of_factor_hazard_pos_exp hC hlam
      (fun _ _ ↦ zero_lt_one) monotoneOn_const hfac hτ hx).mpr h⟩

/-! ### Bivariate Weibull density, log-likelihood, and `weibullJointMeasure` -/

/-- Planar joint density of the Weibull AFC model on `(0, ∞)²`, vanishing elsewhere. -/
def weibullJointDensity (α lam ν γ τ x y : ℝ) : ℝ := if 0 < x ∧ 0 < y then
    α ^ lam * γ ^ ν * lam * ν * x ^ (lam - 1) * y ^ (ν - 1) *
      (τ ^ lam * (γ * y) ^ ν * Real.exp ((α * τ * x) ^ lam) - τ ^ lam + 1) *
      Real.exp ((α * x) ^ lam * (τ ^ lam - 1) - (γ * y) ^ ν * Real.exp ((α * τ * x) ^ lam))
  else 0

theorem weibullJointDensity_def (α lam ν γ τ x y : ℝ) :
    weibullJointDensity α lam ν γ τ x y = if 0 < x ∧ 0 < y then
      α ^ lam * γ ^ ν * lam * ν * x ^ (lam - 1) * y ^ (ν - 1) *
        (τ ^ lam * (γ * y) ^ ν * Real.exp ((α * τ * x) ^ lam) - τ ^ lam + 1) *
        Real.exp ((α * x) ^ lam * (τ ^ lam - 1) - (γ * y) ^ ν * Real.exp ((α * τ * x) ^ lam))
    else 0 := by rfl

@[simp, grind =]
theorem weibullJointDensity_of_pos (α lam ν γ τ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    weibullJointDensity α lam ν γ τ x y =
      α ^ lam * γ ^ ν * lam * ν * x ^ (lam - 1) * y ^ (ν - 1) *
        (τ ^ lam * (γ * y) ^ ν * Real.exp ((α * τ * x) ^ lam) - τ ^ lam + 1) *
        Real.exp ((α * x) ^ lam * (τ ^ lam - 1) -
          (γ * y) ^ ν * Real.exp ((α * τ * x) ^ lam)) := by simp [weibullJointDensity, hx, hy]

@[simp, grind =]
theorem weibullJointDensity_of_nonpos_left (α lam ν γ τ : ℝ) {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    weibullJointDensity α lam ν γ τ x y = 0 := by simp [weibullJointDensity, not_lt.mpr hx]

@[simp, grind =]
theorem weibullJointDensity_of_nonpos_right (α lam ν γ τ : ℝ) (x : ℝ) {y : ℝ} (hy : y ≤ 0) :
    weibullJointDensity α lam ν γ τ x y = 0 := by simp [weibullJointDensity, not_lt.mpr hy]

/-- Sample log-likelihood of `n` bivariate Weibull AFC observations `(xᵢ, yᵢ)`. -/
def weibullLogLikelihood {n : ℕ} (obs : Fin n → ℝ × ℝ) (α lam ν γ τ : ℝ) : ℝ :=
  (n : ℝ) * lam * Real.log α + (n : ℝ) * ν * Real.log γ +
    (n : ℝ) * Real.log lam + (n : ℝ) * Real.log ν +
    (lam - 1) * (∑ i, Real.log (obs i).1) + (ν - 1) * (∑ i, Real.log (obs i).2) +
    (∑ i, Real.log (τ ^ lam * (γ * (obs i).2) ^ ν *
      Real.exp ((α * τ * (obs i).1) ^ lam) - τ ^ lam + 1)) +
    (τ ^ lam - 1) * (∑ i, (α * (obs i).1) ^ lam) -
    (∑ i, (γ * (obs i).2) ^ ν * Real.exp ((α * τ * (obs i).1) ^ lam))

theorem weibullLogLikelihood_def {n : ℕ} (obs : Fin n → ℝ × ℝ) (α lam ν γ τ : ℝ) :
    weibullLogLikelihood obs α lam ν γ τ =
      (n : ℝ) * lam * Real.log α + (n : ℝ) * ν * Real.log γ +
        (n : ℝ) * Real.log lam + (n : ℝ) * Real.log ν +
        (lam - 1) * (∑ i, Real.log (obs i).1) + (ν - 1) * (∑ i, Real.log (obs i).2) +
        (∑ i, Real.log (τ ^ lam * (γ * (obs i).2) ^ ν *
          Real.exp ((α * τ * (obs i).1) ^ lam) - τ ^ lam + 1)) +
        (τ ^ lam - 1) * (∑ i, (α * (obs i).1) ^ lam) -
        (∑ i, (γ * (obs i).2) ^ ν * Real.exp ((α * τ * (obs i).1) ^ lam)) := by rfl

/-- Canonical bivariate probability measure on `ℝ × ℝ` for the Weibull AFC model. -/
def weibullJointMeasure (α lam ν γ τ : ℝ) : Measure (ℝ × ℝ) :=
  afcJointMeasure (weibullSurvival α lam) (weibullDensity α lam) (weibullDensity 1 ν)
    (weibullAccel α lam γ ν τ)
    (fun x ↦ (1 / ν) * lam * α * τ * (α * τ * x) ^ (lam - 1) * weibullAccel α lam γ ν τ x)

theorem weibullJointMeasure_def (α lam ν γ τ : ℝ) :
    weibullJointMeasure α lam ν γ τ = afcJointMeasure (weibullSurvival α lam)
      (weibullDensity α lam) (weibullDensity 1 ν) (weibullAccel α lam γ ν τ)
      (fun x ↦ (1 / ν) * lam * α * τ * (α * τ * x) ^ (lam - 1) *
        weibullAccel α lam γ ν τ x) := by rfl

/-- Agreement between `afcJointDensity` and `weibullJointDensity`. -/
theorem afcJointDensity_weibull_eq {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : 0 ≤ τ) (x y : ℝ) :
    afcJointDensity (weibullSurvival α lam) (weibullDensity α lam) (weibullDensity 1 ν)
      (weibullAccel α lam γ ν τ)
      (fun u ↦ (1 / ν) * lam * α * τ * (α * τ * u) ^ (lam - 1) * weibullAccel α lam γ ν τ u)
      x y = weibullJointDensity α lam ν γ τ x y := by
  by_cases hxy : 0 < x ∧ 0 < y
  · rcases hxy with ⟨hx, hy⟩
    let E := Real.exp ((α * τ * x) ^ lam); let βx := γ * Real.exp ((1 / ν) * (α * τ * x) ^ lam)
    have hβx : 0 < βx := mul_pos hγ (Real.exp_pos _); have hβy : 0 < βx * y := mul_pos hβx hy
    rw [afcJointDensity_of_pos _ _ _ _ _ hx hy, weibullJointDensity_of_pos α lam ν γ τ hx hy,
      weibullDensity_of_pos α lam hx, weibullSurvival_of_nonneg α lam hx.le,
      weibullAccel_of_nonneg α lam γ ν τ hx.le, weibullDensity_of_pos 1 ν hβy,
      deriv_mul_weibullDensity_one hβy]; simp only [one_mul]
    have hβ_pow : (βx * y) ^ ν = (γ * y) ^ ν * E := by
      dsimp [βx, E]; rw [mul_right_comm, Real.mul_rpow (mul_pos hγ hy).le (Real.exp_nonneg _),
        ← Real.exp_mul]; congr 2; field_simp [hν.ne']
    have hβ_sub : (βx * y) ^ (ν - 1) * βx = γ ^ ν * y ^ (ν - 1) * E := by
      rw [Real.rpow_sub_one hβy.ne', hβ_pow, Real.mul_rpow hγ.le hy.le, Real.rpow_sub_one hy.ne']
      field_simp [hβx.ne', hy.ne']
    have hα_sub : α * (α * x) ^ (lam - 1) = α ^ lam * x ^ (lam - 1) := by
      rw [Real.mul_rpow hα.le hx.le, Real.rpow_sub_one hα.ne']; field_simp [hα.ne']
    have hτ_sub : α * τ * (α * τ * x) ^ (lam - 1) = α ^ lam * τ ^ lam * x ^ (lam - 1) := by
      rcases eq_or_lt_of_le hτ with rfl | hτ_pos
      · simp [Real.zero_rpow hlam.ne']
      · have hat := mul_pos hα hτ_pos
        rw [Real.mul_rpow hat.le hx.le, Real.rpow_sub_one hat.ne', Real.mul_rpow hα.le hτ_pos.le]
        field_simp [hα.ne', hτ_pos.ne']
    have hexp : Real.exp (-((α * x) ^ lam)) * Real.exp (-((βx * y) ^ ν)) * E =
        Real.exp ((α * x) ^ lam * (τ ^ lam - 1) - (γ * y) ^ ν * E) := by
      rw [hβ_pow, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [E]
      rw [show α * τ * x = (α * x) * τ by ring, Real.mul_rpow (mul_pos hα hx).le hτ]; ring
    calc α * lam * (α * x) ^ (lam - 1) * Real.exp (-((α * x) ^ lam)) *
          (ν * (βx * y) ^ (ν - 1) * Real.exp (-((βx * y) ^ ν))) * βx -
        1 / ν * lam * α * τ * (α * τ * x) ^ (lam - 1) * βx * Real.exp (-((α * x) ^ lam)) *
          (ν ^ 2 * (βx * y) ^ (ν - 1) * (1 - (βx * y) ^ ν) * Real.exp (-((βx * y) ^ ν)))
        = lam * ν * ((βx * y) ^ (ν - 1) * βx) * ((α * (α * x) ^ (lam - 1)) -
              (α * τ * (α * τ * x) ^ (lam - 1)) * (1 - (βx * y) ^ ν)) *
            (Real.exp (-((α * x) ^ lam)) * Real.exp (-((βx * y) ^ ν))) := by field_simp [hν.ne']
      _ = α ^ lam * γ ^ ν * lam * ν * x ^ (lam - 1) * y ^ (ν - 1) *
            (τ ^ lam * (γ * y) ^ ν * E - τ ^ lam + 1) *
            (Real.exp (-((α * x) ^ lam)) * Real.exp (-((βx * y) ^ ν)) * E) := by
          rw [hβ_sub, hα_sub, hτ_sub, hβ_pow]; ring
      _ = _ := by rw [hexp]
  · simp [afcJointDensity_def, weibullJointDensity_def, hxy]

private lemma weibullPreFactor_pos {α lam ν γ τ x y : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) (hy : 0 < y) :
    0 < τ ^ lam * (γ * y) ^ ν * Real.exp ((α * τ * x) ^ lam) - τ ^ lam + 1 := by
  have hgy := Real.rpow_pos_of_pos (mul_pos hγ hy) ν
  have hτ_le1 := Real.rpow_le_one hτ.1 hτ.2 hlam.le
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · simp [Real.zero_rpow hlam.ne']
  · have : 0 < τ ^ lam * (γ * y) ^ ν * Real.exp ((α * τ * x) ^ lam) := by positivity
    linarith

/-- Strict positivity of `weibullJointDensity` on `(0, ∞)²` for valid parameters and
`τ ∈ [0, 1]`. -/
theorem weibullJointDensity_pos {α lam ν γ τ x y : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < weibullJointDensity α lam ν γ τ x y := by
  rw [weibullJointDensity_of_pos α lam ν γ τ hx hy]
  have h1 : 0 < α ^ lam * γ ^ ν * lam * ν * x ^ (lam - 1) * y ^ (ν - 1) := by positivity
  exact mul_pos (mul_pos h1 (weibullPreFactor_pos (ν := ν) hlam hγ hτ hy)) (Real.exp_pos _)

/-- Log-sum identity `∑ log (weibullJointDensity ...) = weibullLogLikelihood` on `(0, ∞)²`. -/
theorem sum_log_weibullJointDensity_eq_weibullLogLikelihood {n : ℕ} {obs : Fin n → ℝ × ℝ}
    {α lam ν γ τ : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ)
    (hτ : τ ∈ Icc 0 1) (hobs : ∀ i, 0 < (obs i).1 ∧ 0 < (obs i).2) :
    (∑ i, Real.log (weibullJointDensity α lam ν γ τ (obs i).1 (obs i).2)) =
      weibullLogLikelihood obs α lam ν γ τ := by
  have hterm : ∀ i : Fin n, Real.log (weibullJointDensity α lam ν γ τ (obs i).1 (obs i).2) =
      lam * Real.log α + ν * Real.log γ + Real.log lam + Real.log ν +
        (lam - 1) * Real.log (obs i).1 + (ν - 1) * Real.log (obs i).2 +
        Real.log (τ ^ lam * (γ * (obs i).2) ^ ν * Real.exp ((α * τ * (obs i).1) ^ lam) -
          τ ^ lam + 1) + (τ ^ lam - 1) * (α * (obs i).1) ^ lam -
        (γ * (obs i).2) ^ ν * Real.exp ((α * τ * (obs i).1) ^ lam) := fun i ↦ by
    obtain ⟨hx, hy⟩ := hobs i
    have hpre := weibullPreFactor_pos (α := α) (ν := ν) (x := (obs i).1) hlam hγ hτ hy
    rw [weibullJointDensity_of_pos α lam ν γ τ hx hy,
      Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_mul (by positivity) hpre.ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hy _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hx _).ne',
      Real.log_mul (by positivity) hν.ne', Real.log_mul (by positivity) hlam.ne',
      Real.log_mul (Real.rpow_pos_of_pos hα lam).ne' (Real.rpow_pos_of_pos hγ ν).ne',
      Real.log_rpow hα, Real.log_rpow hγ, Real.log_rpow hx, Real.log_rpow hy, Real.log_exp]; ring
  simp_rw [hterm, weibullLogLikelihood_def, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    mul_assoc]

private lemma weibull_afc_side_conditions {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Tendsto (fun t : ℝ ↦ t * weibullDensity 1 ν t) atTop (𝓝 0) ∧
      (∀ t > 0, DifferentiableAt ℝ (weibullDensity 1 ν) t) ∧
      ContinuousWithinAt (fun t : ℝ ↦ t * weibullDensity 1 ν t) (Ici 0) 0 ∧
      ContinuousWithinAt (weibullAccel α lam γ ν τ) (Ici 0) 0 ∧
      (∀ x ≥ 0, 0 < weibullAccel α lam γ ν τ x) ∧
      (∀ x > 0, HasDerivAt (weibullAccel α lam γ ν τ)
        ((1 / ν) * lam * α * τ * (α * τ * x) ^ (lam - 1) * weibullAccel α lam γ ν τ x) x) ∧
      Measurable (weibullAccel α lam γ ν τ) ∧
      Measurable (fun x : ℝ ↦ (1 / ν) * lam * α * τ * (α * τ * x) ^ (lam - 1) *
        weibullAccel α lam γ ν τ x) ∧
      (∀ x > 0, ∀ y > 0, 0 ≤ afcJointDensity (weibullSurvival α lam) (weibullDensity α lam)
        (weibullDensity 1 ν) (weibullAccel α lam γ ν τ) (fun x ↦ (1 / ν) * lam * α * τ *
          (α * τ * x) ^ (lam - 1) * weibullAccel α lam γ ν τ x) x y) := by
  have hβm : Measurable (weibullAccel α lam γ ν τ) :=
    Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  refine ⟨?_, ?_, ?_, ?_, fun x hx ↦ ?_, ?_, hβm, ?_, fun x hx y hy ↦ ?_⟩
  · exact ((by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul ν :
        Tendsto (fun u : ℝ ↦ ν * (u * Real.exp (-u))) atTop (𝓝 0)).comp
      (tendsto_rpow_atTop hν)).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Function.comp_apply, weibullDensity_of_pos 1 ν ht, one_mul, one_mul]
        linear_combination -ν * Real.exp (-(t ^ ν)) * mul_rpow_sub_one ht ν)
  · intro t ht
    refine (((differentiableAt_const ν).mul
      (Real.differentiableAt_rpow_const_of_ne (ν - 1) ht.ne')).mul
      (Real.differentiableAt_rpow_const_of_ne ν ht.ne').neg.exp).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds ht] with u hu; simp [weibullDensity_of_pos 1 ν hu])
  · refine (((continuous_const (y := ν)).mul (Real.continuous_rpow_const hν.le)).mul
      (Real.continuous_exp.comp (Real.continuous_rpow_const hν.le).neg)).continuousWithinAt.congr
      (fun t ht ↦ ?_) (by simp [Real.zero_rpow hν.ne'])
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · simp [Real.zero_rpow hν.ne']
    · dsimp only [Function.comp_def, Pi.mul_apply, Pi.neg_apply]
      rw [weibullDensity_of_pos 1 ν ht_pos, one_mul, one_mul]
      linear_combination ν * Real.exp (-(t ^ ν)) * mul_rpow_sub_one ht_pos ν
  · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.mul continuous_id).rpow_const
        fun _ ↦ Or.inr hlam.le)))).continuousWithinAt.congr
      (fun _ hx ↦ weibullAccel_of_nonneg _ _ _ _ _ hx) (weibullAccel_of_nonneg _ _ _ _ _ le_rfl)
  · rw [weibullAccel_of_nonneg _ _ _ _ _ hx]; positivity
  · intro x hx
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · have hconst : weibullAccel α lam γ ν 0 = fun _ ↦ γ := by
        ext u; by_cases hu : 0 ≤ u <;> simp [weibullAccel, hu, Real.zero_rpow hlam.ne']
      rw [hconst]; simpa using hasDerivAt_const x γ
    · have hpow : HasDerivAt (fun u : ℝ ↦ (1 / ν) * (α * τ * u) ^ lam)
          ((1 / ν) * lam * α * τ * (α * τ * x) ^ (lam - 1)) x :=
        ((((hasDerivAt_id x).const_mul (α * τ)).rpow_const (p := lam)
          (Or.inl (mul_pos (mul_pos hα hτ_pos) hx).ne')).const_mul (1 / ν)).congr_deriv
          (by simp only [id_eq]; ring)
      have hd : HasDerivAt (fun u : ℝ ↦ γ * Real.exp ((1 / ν) * (α * τ * u) ^ lam))
          ((1 / ν) * lam * α * τ * (α * τ * x) ^ (lam - 1) * weibullAccel α lam γ ν τ x) x := by
        rw [weibullAccel_of_nonneg _ _ _ _ _ hx.le]
        exact (hpow.exp.const_mul γ).congr_deriv (by ring)
      exact hd.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hx) fun u hu ↦
        weibullAccel_of_nonneg _ _ _ _ _ (mem_Ioi.mp hu).le)
  · exact (measurable_const.mul ((measurable_const.mul measurable_id).pow_const _)).mul hβm
  · rw [afcJointDensity_weibull_eq hα hlam hν hγ hτ.1 x y]
    exact (weibullJointDensity_pos hα hlam hν hγ hτ hx hy).le

/-- For `α, lam, ν, γ > 0` and `τ ∈ [0, 1]`, `weibullJointMeasure` is a probability measure. -/
theorem isProbabilityMeasure_weibullJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    IsProbabilityMeasure (weibullJointMeasure α lam ν γ τ) := by
  obtain ⟨htf, hfd, hfc, _, hβp, _, hβm, hβ'm, hnn⟩ :=
    weibull_afc_side_conditions hα hlam hν hγ hτ
  exact isProbabilityMeasure_afcJointMeasure (isSmoothLifetimePair_weibull hα hlam)
    (isSmoothLifetimePair_weibull zero_lt_one hν) htf hfd hfc (measurable_weibullSurvival α lam)
    hβp hβm hβ'm hnn

/-- Closed-form joint survival `exp (-((α * x) ^ lam) - (y * β(x)) ^ ν)` on `[0, ∞)²`. -/
theorem jointSurvival_weibullJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    jointSurvival (weibullJointMeasure α lam ν γ τ) x y =
      Real.exp (-((α * x) ^ lam) - (y * weibullAccel α lam γ ν τ x) ^ ν) := by
  obtain ⟨htf, hfd, hfc, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    weibull_afc_side_conditions hα hlam hν hγ hτ
  rw [weibullJointMeasure_def,
    jointSurvival_afcJointMeasure (isSmoothLifetimePair_weibull hα hlam)
      (isSmoothLifetimePair_weibull zero_lt_one hν) htf hfd hfc (measurable_weibullSurvival α lam)
      hβc hβp hβd hβm hβ'm hnn hx hy,
    weibullSurvival_of_nonneg α lam hx,
    weibullSurvival_of_nonneg 1 ν (mul_nonneg (hβp x hx).le hy), one_mul,
    mul_comm (weibullAccel α lam γ ν τ x) y, ← Real.exp_add]; ring_nf

/-- Coordinate projections `(Prod.fst, Prod.snd)` on `weibullJointMeasure` satisfy
`HasAcceleratedFailureConditionals`. -/
theorem hasAcceleratedFailureConditionals_weibullJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasAcceleratedFailureConditionals Prod.fst Prod.snd
      (weibullJointMeasure α lam ν γ τ) (weibullSurvival α lam) (weibullSurvival 1 ν)
      (weibullAccel α lam γ ν τ) := by
  obtain ⟨htf, hfd, hfc, hβc, hβp, hβd, hβm, hβ'm, hnn⟩ :=
    weibull_afc_side_conditions hα hlam hν hγ hτ
  exact hasAcceleratedFailureConditionals_afcJointMeasure (isSmoothLifetimePair_weibull hα hlam)
    (isSmoothLifetimePair_weibull zero_lt_one hν) htf hfd hfc (measurable_weibullSurvival α lam)
    hβc hβp hβd hβm hβ'm hnn

private lemma survivalFun_weibullMeasure_inv {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (t : ℝ) :
    survivalFun (TauCeti.Probability.weibullMeasure k c⁻¹) t =
      if 0 < t then Real.exp (-((c * t) ^ k)) else 1 := by
  rw [survivalFun_def, TauCeti.Probability.cdf_weibullMeasure_eq hk (inv_pos.mpr hc) t]
  by_cases ht : 0 < t <;> simp [not_le.mpr, not_lt.mp, ht, div_inv_eq_mul, mul_comm t c]

private lemma tendsto_weibullSurvival_nhdsGT_zero (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (weibullSurvival α lam) (𝓝[>] 0) (𝓝 1) := by
  rw [← weibullSurvival_zero α hlam.ne']
  exact ((Real.continuous_exp.comp (((continuous_const.mul continuous_id).rpow_const
    fun _ ↦ Or.inr hlam.le).neg)).continuousWithinAt.congr
      (fun x hx ↦ weibullSurvival_of_nonneg α lam hx)
      (weibullSurvival_of_nonneg α lam le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

private lemma tendsto_weibullAccel_nhdsGT_zero (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (γ ν τ : ℝ) :
    Tendsto (weibullAccel α lam γ ν τ) (𝓝[>] 0) (𝓝 (weibullAccel α lam γ ν τ 0)) :=
  ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
    ((continuous_const.mul continuous_id).rpow_const
      fun _ ↦ Or.inr hlam.le)))).continuousWithinAt.congr
      (fun _ hx ↦ weibullAccel_of_nonneg _ _ _ _ _ hx)
      (weibullAccel_of_nonneg _ _ _ _ _ le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

private lemma hasLaw_weibullMeasure_of_survival {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {c k : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hZm : Measurable Z) (hZpos : ∀ᵐ ω ∂P, 0 < Z ω)
    (hsurv : ∀ z > 0, P.real {ω | z < Z ω} = Real.exp (-((c * z) ^ k))) :
    HasLaw Z (TauCeti.Probability.weibullMeasure k c⁻¹) P := by
  have : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply hZm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure k c⁻¹) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hk (inv_pos.mpr hc)
  refine ⟨hZm.aemeasurable, (survivalFun_eq_iff (P.map Z) _).mp fun z ↦ ?_⟩
  rw [survivalFun_eq_measureReal_Ioi (P.map Z), Measure.real,
    Measure.map_apply hZm measurableSet_Ioi, ← Measure.real, survivalFun_weibullMeasure_inv hc hk]
  change P.real {ω | z < Z ω} = _
  by_cases hz : 0 < z
  · simp [hz, hsurv z hz]
  · have huniv : P {ω | z < Z ω} = P univ :=
      measure_congr (by filter_upwards [hZpos] with ω hω; simp [(not_lt.mp hz).trans_lt hω])
    simp [hz, Measure.real, huniv]

/-- Any Weibull AFC pair `(X, Y)` has first marginal law `weibullMeasure lam α⁻¹`. -/
theorem HasAcceleratedFailureConditionals.hasLaw_weibullMeasure_left {Ω : Type*}
    [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α lam γ ν τ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (h : HasAcceleratedFailureConditionals X Y P (weibullSurvival α lam) (weibullSurvival 1 ν)
      (weibullAccel α lam γ ν τ)) :
    HasLaw X (TauCeti.Probability.weibullMeasure lam α⁻¹) P := by
  rw [hasAcceleratedFailureConditionals_iff] at h
  exact hasLaw_weibullMeasure_of_survival hα hlam h.1
    (by rw [ae_iff]; simpa [not_lt] using h.2.2.1) fun x hx ↦ by
      rw [h.2.2.2.2.1 x hx, weibullSurvival_of_nonneg α lam hx.le]

/-- Any Weibull AFC pair `(X, Y)` has second marginal law `weibullMeasure ν γ⁻¹`. -/
theorem HasAcceleratedFailureConditionals.hasLaw_weibullMeasure_right {Ω : Type*}
    [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α lam γ ν τ : ℝ} (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ)
    (h : HasAcceleratedFailureConditionals X Y P (weibullSurvival α lam) (weibullSurvival 1 ν)
      (weibullAccel α lam γ ν τ)) :
    HasLaw Y (TauCeti.Probability.weibullMeasure ν γ⁻¹) P := by
  have hraw := h; rw [hasAcceleratedFailureConditionals_iff] at hraw
  refine hasLaw_weibullMeasure_of_survival hγ hν hraw.2.1
    (by rw [ae_iff]; simpa [not_lt] using hraw.2.2.2.1) fun y hy ↦ ?_
  have hc : ContinuousAt (weibullSurvival 1 ν) (weibullAccel α lam γ ν τ 0 * y) :=
    (Real.continuous_exp.comp (((continuous_const.mul continuous_id).rpow_const
      fun _ ↦ Or.inr hν.le).neg)).continuousAt.congr (by
        filter_upwards [Ioi_mem_nhds
          (by rw [weibullAccel_zero α hlam.ne' γ ν τ]; exact mul_pos hγ hy)] with u hu
        exact (weibullSurvival_of_nonneg 1 ν (mem_Ioi.mp hu).le).symm)
  rw [h.marginal_snd_gt (tendsto_weibullSurvival_nhdsGT_zero α hlam)
    (tendsto_weibullAccel_nhdsGT_zero α hlam γ ν τ) hy hc, weibullAccel_zero α hlam.ne' γ ν τ,
    weibullSurvival_of_nonneg 1 ν (mul_pos hγ hy).le, one_mul]

/-- `HasLaw Prod.fst (weibullMeasure lam α⁻¹) (weibullJointMeasure α lam ν γ τ)`. -/
theorem hasLaw_fst_weibullJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasLaw Prod.fst (TauCeti.Probability.weibullMeasure lam α⁻¹)
      (weibullJointMeasure α lam ν γ τ) :=
  let _ := isProbabilityMeasure_weibullJointMeasure hα hlam hν hγ hτ
  (hasAcceleratedFailureConditionals_weibullJointMeasure hα hlam hν hγ hτ
    ).hasLaw_weibullMeasure_left hα hlam

/-- First marginal law `(weibullJointMeasure α lam ν γ τ).fst = weibullMeasure lam α⁻¹`. -/
theorem fst_weibullJointMeasure_eq {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (weibullJointMeasure α lam ν γ τ).fst = TauCeti.Probability.weibullMeasure lam α⁻¹ :=
  (hasLaw_fst_weibullJointMeasure hα hlam hν hγ hτ).map_eq

/-- `HasLaw Prod.snd (weibullMeasure ν γ⁻¹) (weibullJointMeasure α lam ν γ τ)`. -/
theorem hasLaw_snd_weibullJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    HasLaw Prod.snd (TauCeti.Probability.weibullMeasure ν γ⁻¹)
      (weibullJointMeasure α lam ν γ τ) :=
  let _ := isProbabilityMeasure_weibullJointMeasure hα hlam hν hγ hτ
  (hasAcceleratedFailureConditionals_weibullJointMeasure hα hlam hν hγ hτ
    ).hasLaw_weibullMeasure_right hlam hν hγ

/-- Second marginal law `(weibullJointMeasure α lam ν γ τ).snd = weibullMeasure ν γ⁻¹`. -/
theorem snd_weibullJointMeasure_eq {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (weibullJointMeasure α lam ν γ τ).snd = TauCeti.Probability.weibullMeasure ν γ⁻¹ :=
  (hasLaw_snd_weibullJointMeasure hα hlam hν hγ hτ).map_eq

/-! ### Marginal moments, survival Hoeffding covariance, and Pearson correlation -/

/-- First marginal expectation `E[X] = (1 / α) * Γ(1 + 1 / lam)` under `weibullJointMeasure`. -/
theorem integral_fst_weibullJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (∫ p, p.1 ∂weibullJointMeasure α lam ν γ τ) = (1 / α) * Real.Gamma (1 + 1 / lam) := by
  rw [(hasLaw_fst_weibullJointMeasure hα hlam hν hγ hτ).integral_eq,
    TauCeti.Probability.integral_id_weibullMeasure hlam (inv_pos.mpr hα), ← one_div]

/-- Second marginal expectation `E[Y] = (1 / γ) * Γ(1 + 1 / ν)` under `weibullJointMeasure`. -/
theorem integral_snd_weibullJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    (∫ p, p.2 ∂weibullJointMeasure α lam ν γ τ) = (1 / γ) * Real.Gamma (1 + 1 / ν) := by
  rw [(hasLaw_snd_weibullJointMeasure hα hlam hν hγ hτ).integral_eq,
    TauCeti.Probability.integral_id_weibullMeasure hν (inv_pos.mpr hγ), ← one_div]

/-- First marginal variance `Var(X) = (1 / α ^ 2) * (Γ(1 + 2 / lam) - Γ(1 + 1 / lam) ^ 2)`. -/
theorem variance_fst_weibullJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Var[Prod.fst; weibullJointMeasure α lam ν γ τ] =
      (1 / α ^ 2) * (Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) := by
  rw [(hasLaw_fst_weibullJointMeasure hα hlam hν hγ hτ).variance_eq,
    TauCeti.Probability.variance_id_weibullMeasure hlam (inv_pos.mpr hα), inv_pow, ← one_div]

/-- Second marginal variance `Var(Y) = (1 / γ ^ 2) * (Γ(1 + 2 / ν) - Γ(1 + 1 / ν) ^ 2)`. -/
theorem variance_snd_weibullJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    Var[Prod.snd; weibullJointMeasure α lam ν γ τ] =
      (1 / γ ^ 2) * (Real.Gamma (1 + 2 / ν) - Real.Gamma (1 + 1 / ν) ^ 2) := by
  rw [(hasLaw_snd_weibullJointMeasure hα hlam hν hγ hτ).variance_eq,
    TauCeti.Probability.variance_id_weibullMeasure hν (inv_pos.mpr hγ), inv_pow, ← one_div]

private lemma memLp_id_weibullMeasure {k s : ℝ} :
    MemLp id 2 (TauCeti.Probability.weibullMeasure k s) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (by simpa using TauCeti.Probability.integrable_pow_weibullMeasure k s 2)

private lemma rpow_sq_ae_expMeasure_one (p : ℝ) :
    ((fun u : ℝ ↦ u ^ p) ^ 2 : ℝ → ℝ) =ᵐ[expMeasure 1] fun u ↦ u ^ (2 * p) := by
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with u hu
  simp only [Pi.pow_apply, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le]; ring_nf

private lemma integral_rpow_expMeasure_one {q : ℝ} (hq : -1 < q) :
    ∫ u, u ^ q ∂expMeasure 1 = Real.Gamma (1 + q) := by
  simpa using TauCeti.Probability.integral_rpow_expMeasure one_pos (q := q) hq

private lemma memLp_rpow_expMeasure_one {p : ℝ} (hp : 0 < p) :
    MemLp (fun u : ℝ ↦ u ^ p) 2 (expMeasure 1) :=
  (memLp_two_iff_integrable_sq (measurable_id.pow_const p).aestronglyMeasurable).mpr
    (((TauCeti.Probability.integrable_rpow_expMeasure_iff one_pos (2 * p)).mpr
      (by linarith)).congr (rpow_sq_ae_expMeasure_one p).symm)

private lemma variance_rpow_expMeasure_one {p : ℝ} (hp : 0 < p) :
    Var[fun u : ℝ ↦ u ^ p; expMeasure 1] = Real.Gamma (1 + 2 * p) - Real.Gamma (1 + p) ^ 2 := by
  let μ := expMeasure 1; have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  rw [variance_eq_sub (memLp_rpow_expMeasure_one hp),
    integral_rpow_expMeasure_one (by linarith), integral_congr_ae (rpow_sq_ae_expMeasure_one p),
    integral_rpow_expMeasure_one (by linarith)]

private lemma integrableOn_and_integral_Ioi_exp_neg_mul_rpow {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-b * u ^ p)) (Ioi 0) ∧
      (∫ u in Ioi 0, Real.exp (-b * u ^ p)) = b ^ (-1 / p) * Real.Gamma (1 + 1 / p) :=
  ⟨(integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) neg_one_lt_zero hp hb).congr_fun
    (fun u _ ↦ by simp) measurableSet_Ioi, by rw [integral_exp_neg_mul_rpow hp hb, add_comm]⟩

/-- Closed-form survival Hoeffding covariance for any Weibull AFC pair `(X, Y)`. -/
theorem covariance_of_afc_weibull {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (h : HasAcceleratedFailureConditionals X Y P (weibullSurvival α lam) (weibullSurvival 1 ν)
      (weibullAccel α lam γ ν τ)) :
    cov[X, Y; P] = (1 / (α * γ)) * Real.Gamma (1 + 1 / ν) * Real.Gamma (1 + 1 / lam) *
      ((ν / (ν + τ ^ lam)) ^ (1 / lam) - 1) := by
  have hX := (h.hasLaw_weibullMeasure_left hα hlam).memLp memLp_id_weibullMeasure
  have hY := (h.hasLaw_weibullMeasure_right hlam hν hγ).memLp memLp_id_weibullMeasure
  rw [covariance_eq_iteratedIntegral_afc h hX hY (tendsto_weibullSurvival_nhdsGT_zero α hlam)
    (tendsto_weibullAccel_nhdsGT_zero α hlam γ ν τ)
    (by rw [weibullAccel_zero α hlam.ne' γ ν τ]; exact hγ)
    ((isSmoothLifetimePair_weibull zero_lt_one hν).continuousOn_Ici.mono Ioi_subset_Ici_self)]
  let b₁ := α ^ lam * (1 + τ ^ lam / ν); let b₀ := α ^ lam
  have hb₀ : 0 < b₀ := Real.rpow_pos_of_pos hα lam
  have hb₁ : 0 < b₁ := mul_pos hb₀ (by positivity)
  have hinner : EqOn (fun x ↦ ∫ y in Ioi 0, weibullSurvival α lam x *
      (weibullSurvival 1 ν (weibullAccel α lam γ ν τ x * y) -
        weibullSurvival 1 ν (weibullAccel α lam γ ν τ 0 * y)))
      (fun x ↦ (Real.Gamma (1 + 1 / ν) / γ) *
        (Real.exp (-b₁ * x ^ lam) - Real.exp (-b₀ * x ^ lam))) (Ioi 0) := fun x hx ↦ by
    dsimp only; have hx0 := mem_Ioi.mp hx
    let βx := γ * Real.exp ((1 / ν) * (α * τ * x) ^ lam)
    have hβx : 0 < βx := mul_pos hγ (Real.exp_pos _)
    have hcongr : EqOn (fun y ↦ weibullSurvival α lam x *
        (weibullSurvival 1 ν (weibullAccel α lam γ ν τ x * y) -
          weibullSurvival 1 ν (weibullAccel α lam γ ν τ 0 * y)))
        (fun y ↦ Real.exp (-((α * x) ^ lam)) *
          (Real.exp (-(βx ^ ν) * y ^ ν) - Real.exp (-(γ ^ ν) * y ^ ν))) (Ioi 0) := fun y hy ↦ by
      dsimp only; have hy0 := mem_Ioi.mp hy
      rw [weibullSurvival_of_nonneg α lam hx0.le, weibullAccel_of_nonneg _ _ _ _ _ hx0.le,
        weibullAccel_zero α hlam.ne' γ ν τ, show γ * Real.exp (1 / ν * (α * τ * x) ^ lam) =
          βx from rfl, weibullSurvival_of_nonneg 1 ν (mul_pos hβx hy0).le,
        weibullSurvival_of_nonneg 1 ν (mul_pos hγ hy0).le, one_mul, one_mul,
        Real.mul_rpow hβx.le hy0.le, Real.mul_rpow hγ.le hy0.le]; simp only [neg_mul]
    obtain ⟨hi1, hv1⟩ :=
      integrableOn_and_integral_Ioi_exp_neg_mul_rpow hν (Real.rpow_pos_of_pos hβx ν)
    obtain ⟨hi2, hv2⟩ :=
      integrableOn_and_integral_Ioi_exp_neg_mul_rpow hν (Real.rpow_pos_of_pos hγ ν)
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, integral_sub hi1 hi2,
      hv1, hv2, ← Real.rpow_mul hβx.le, ← Real.rpow_mul hγ.le, mul_div_cancel₀ _ hν.ne',
      Real.rpow_neg_one, Real.rpow_neg_one]
    have hax : (α * x) ^ lam = b₀ * x ^ lam := Real.mul_rpow hα.le hx0.le
    have hatx : (α * τ * x) ^ lam = b₀ * τ ^ lam * x ^ lam := by
      rw [show α * τ * x = α * (τ * x) by ring, Real.mul_rpow hα.le (mul_nonneg hτ hx0.le),
        Real.mul_rpow hτ hx0.le]; dsimp [b₀]; ring
    have hexp_sum : Real.exp (-((α * x) ^ lam)) * Real.exp (-((1 / ν) * (α * τ * x) ^ lam)) =
        Real.exp (-b₁ * x ^ lam) := by
      rw [← Real.exp_add, hax, hatx]; congr 1; dsimp [b₁, b₀]; ring
    rw [show βx⁻¹ = γ⁻¹ * Real.exp (-((1 / ν) * (α * τ * x) ^ lam)) by
      dsimp [βx]; rw [mul_inv, ← Real.exp_neg]]
    calc Real.exp (-((α * x) ^ lam)) * (γ⁻¹ * Real.exp (-((1 / ν) * (α * τ * x) ^ lam)) *
            Real.Gamma (1 + 1 / ν) - γ⁻¹ * Real.Gamma (1 + 1 / ν))
        = (Real.Gamma (1 + 1 / ν) / γ) * (Real.exp (-((α * x) ^ lam)) *
            Real.exp (-((1 / ν) * (α * τ * x) ^ lam)) - Real.exp (-((α * x) ^ lam))) := by ring
      _ = _ := by rw [hexp_sum, hax, neg_mul b₁, neg_mul b₀]
  obtain ⟨ho1, hvo1⟩ := integrableOn_and_integral_Ioi_exp_neg_mul_rpow hlam hb₁
  obtain ⟨ho2, hvo2⟩ := integrableOn_and_integral_Ioi_exp_neg_mul_rpow hlam hb₀
  have hb₀_inv : b₀ ^ (-1 / lam) = 1 / α := by
    dsimp [b₀]; rw [← Real.rpow_mul hα.le, mul_div_cancel₀ _ hlam.ne', Real.rpow_neg_one, one_div]
  have hb₁_inv : b₁ ^ (-1 / lam) = (1 / α) * (ν / (ν + τ ^ lam)) ^ (1 / lam) := by
    dsimp [b₁]; have h1t : 0 < 1 + τ ^ lam / ν := by positivity
    rw [Real.mul_rpow hb₀.le h1t.le, hb₀_inv, show -1 / lam = -(1 / lam) by ring,
      Real.rpow_neg h1t.le, ← Real.inv_rpow h1t.le,
      show (1 + τ ^ lam / ν)⁻¹ = ν / (ν + τ ^ lam) by
        field_simp [hν.ne', (by positivity : ν + τ ^ lam ≠ 0)]]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    integral_sub ho1 ho2, hvo1, hvo2, hb₁_inv, hb₀_inv]; ring

/-- Closed-form covariance under `weibullJointMeasure α lam ν γ τ`. -/
theorem covariance_weibullJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    cov[Prod.fst, Prod.snd; weibullJointMeasure α lam ν γ τ] =
      (1 / (α * γ)) * Real.Gamma (1 + 1 / ν) * Real.Gamma (1 + 1 / lam) *
        ((ν / (ν + τ ^ lam)) ^ (1 / lam) - 1) :=
  let _ := isProbabilityMeasure_weibullJointMeasure hα hlam hν hγ hτ
  covariance_of_afc_weibull hα hlam hν hγ hτ.1
    (hasAcceleratedFailureConditionals_weibullJointMeasure hα hlam hν hγ hτ)

private lemma gamma_var_factor_pos {p : ℝ} (hp : 0 < p) :
    0 < Real.Gamma (1 + 2 * p) - Real.Gamma (1 + p) ^ 2 := by
  let μ := expMeasure 1; have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  rw [← variance_rpow_expMeasure_one hp]
  refine (variance_nonneg (fun u : ℝ ↦ u ^ p) μ).lt_of_ne' fun h0 ↦ ?_
  have hae := ae_eq_integral_of_variance_eq_zero (memLp_rpow_expMeasure_one hp) h0
  set c := ∫ u : ℝ, u ^ p ∂μ
  have hpos : ∀ {s : Set ℝ}, 0 < μ.real s → ∃ u ∈ s, u ^ p = c := fun hs ↦ by
    by_contra hno; push Not at hno
    rw [measureReal_def, measure_mono_null (fun u hu ↦ hno u hu) (ae_iff.mp hae),
      ENNReal.toReal_zero] at hs; exact lt_irrefl 0 hs
  have hIoc1 : 0 < μ.real (Ioc 0 1) := by
    have hr := measureReal_sdiff (μ := μ) (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi
    rw [show Ioi (0 : ℝ) \ Ioi 1 = Ioc 0 1 by ext u; simp,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos] at hr
    norm_num at hr; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hIoi2 : 0 < μ.real (Ioi 2) := by
    simpa [μ, TauCeti.Probability.measureReal_Ioi_expMeasure one_pos,
      (by norm_num : (0 : ℝ) ≤ 2)] using Real.exp_pos (-2)
  obtain ⟨u, hu, _⟩ := hpos hIoc1; obtain ⟨v, hv, _⟩ := hpos hIoi2
  linarith [Real.rpow_lt_rpow hu.1.le (hu.2.trans_lt (one_lt_two.trans (mem_Ioi.mp hv))) hp]

/-- Closed-form Pearson correlation for any Weibull AFC pair `(X, Y)`. -/
theorem pearsonCorr_of_afc_weibull {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : 0 ≤ τ)
    (h : HasAcceleratedFailureConditionals X Y P (weibullSurvival α lam) (weibullSurvival 1 ν)
      (weibullAccel α lam γ ν τ)) :
    pearsonCorr X Y P =
      Real.Gamma (1 + 1 / ν) * Real.Gamma (1 + 1 / lam) * ((ν / (ν + τ ^ lam)) ^ (1 / lam) - 1) /
        Real.sqrt ((Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) *
          (Real.Gamma (1 + 2 / ν) - Real.Gamma (1 + 1 / ν) ^ 2)) := by
  have hv1 := (gamma_var_factor_pos (one_div_pos.mpr hlam)).le
  rw [pearsonCorr_def, covariance_of_afc_weibull hα hlam hν hγ hτ h,
    (h.hasLaw_weibullMeasure_left hα hlam).variance_eq,
    (h.hasLaw_weibullMeasure_right hlam hν hγ).variance_eq,
    TauCeti.Probability.variance_id_weibullMeasure hlam (inv_pos.mpr hα),
    TauCeti.Probability.variance_id_weibullMeasure hν (inv_pos.mpr hγ),
    show 2 / lam = 2 * (1 / lam) by ring, show 2 / ν = 2 * (1 / ν) by ring,
    Real.sqrt_mul (sq_nonneg α⁻¹), Real.sqrt_mul (sq_nonneg γ⁻¹),
    Real.sqrt_sq (inv_nonneg.mpr hα.le), Real.sqrt_sq (inv_nonneg.mpr hγ.le), Real.sqrt_mul hv1]
  field_simp [hα.ne', hγ.ne']

/-- Closed-form Pearson correlation under `weibullJointMeasure α lam ν γ τ`. -/
theorem pearsonCorr_weibullJointMeasure {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    pearsonCorr Prod.fst Prod.snd (weibullJointMeasure α lam ν γ τ) =
      Real.Gamma (1 + 1 / ν) * Real.Gamma (1 + 1 / lam) * ((ν / (ν + τ ^ lam)) ^ (1 / lam) - 1) /
        Real.sqrt ((Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) *
          (Real.Gamma (1 + 2 / ν) - Real.Gamma (1 + 1 / ν) ^ 2)) :=
  let _ := isProbabilityMeasure_weibullJointMeasure hα hlam hν hγ hτ
  pearsonCorr_of_afc_weibull hα hlam hν hγ hτ.1
    (hasAcceleratedFailureConditionals_weibullJointMeasure hα hlam hν hγ hτ)

/-- Minimum correlation function `ρ_min(lam, ν)` attained at `τ = 1` in the Weibull AFC model. -/
def weibullRhoMin (lam ν : ℝ) : ℝ :=
  Real.Gamma (1 + 1 / ν) * Real.Gamma (1 + 1 / lam) * ((ν / (ν + 1)) ^ (1 / lam) - 1) /
    Real.sqrt ((Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) *
      (Real.Gamma (1 + 2 / ν) - Real.Gamma (1 + 1 / ν) ^ 2))

theorem weibullRhoMin_def (lam ν : ℝ) :
    weibullRhoMin lam ν = Real.Gamma (1 + 1 / ν) * Real.Gamma (1 + 1 / lam) *
      ((ν / (ν + 1)) ^ (1 / lam) - 1) /
      Real.sqrt ((Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) *
        (Real.Gamma (1 + 2 / ν) - Real.Gamma (1 + 1 / ν) ^ 2)) := by rfl

@[simp, grind =]
theorem weibullRhoMin_apply (lam ν : ℝ) :
    weibullRhoMin lam ν = Real.Gamma (1 + 1 / ν) * Real.Gamma (1 + 1 / lam) *
      ((ν / (ν + 1)) ^ (1 / lam) - 1) /
      Real.sqrt ((Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) *
        (Real.Gamma (1 + 2 / ν) - Real.Gamma (1 + 1 / ν) ^ 2)) := by rfl

/-- Monotonicity of `τ ↦ pearsonCorr Prod.fst Prod.snd (weibullJointMeasure α lam ν γ τ)` on
`[0, 1]`, attaining `0` at `0` and `weibullRhoMin lam ν` at `1`. -/
theorem strictAntiOn_pearsonCorr_weibullJointMeasure {α lam ν γ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) :
    StrictAntiOn (fun τ ↦ pearsonCorr Prod.fst Prod.snd (weibullJointMeasure α lam ν γ τ))
        (Icc 0 1) ∧
      pearsonCorr Prod.fst Prod.snd (weibullJointMeasure α lam ν γ 0) = 0 ∧
      pearsonCorr Prod.fst Prod.snd (weibullJointMeasure α lam ν γ 1) = weibullRhoMin lam ν := by
  have hden_pos : 0 < Real.sqrt ((Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + 1 / lam) ^ 2) *
      (Real.Gamma (1 + 2 / ν) - Real.Gamma (1 + 1 / ν) ^ 2)) := by
    rw [show 2 / lam = 2 * (1 / lam) by ring, show 2 / ν = 2 * (1 / ν) by ring]
    exact Real.sqrt_pos.mpr (mul_pos (gamma_var_factor_pos (one_div_pos.mpr hlam))
      (gamma_var_factor_pos (one_div_pos.mpr hν)))
  have hnum_pos : 0 < Real.Gamma (1 + 1 / ν) * Real.Gamma (1 + 1 / lam) :=
    mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))
  refine ⟨fun τ₁ hτ₁ τ₂ hτ₂ hlt ↦ ?_, ?_, ?_⟩
  · dsimp only; rw [pearsonCorr_weibullJointMeasure hα hlam hν hγ hτ₁,
      pearsonCorr_weibullJointMeasure hα hlam hν hγ hτ₂]
    have hpow := Real.rpow_lt_rpow hτ₁.1 hlt hlam
    have hd1 : 0 < ν + τ₁ ^ lam := add_pos_of_pos_of_nonneg hν (Real.rpow_nonneg hτ₁.1 lam)
    have hd2 : 0 < ν + τ₂ ^ lam := add_pos_of_pos_of_nonneg hν (Real.rpow_nonneg hτ₂.1 lam)
    have hlt_frac : ν / (ν + τ₂ ^ lam) < ν / (ν + τ₁ ^ lam) := by
      rw [div_lt_div_iff₀ hd2 hd1]; nlinarith
    have hrpow := Real.rpow_lt_rpow (div_nonneg hν.le hd2.le) hlt_frac (one_div_pos.mpr hlam)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hnum_pos) hden_pos
  · rw [pearsonCorr_weibullJointMeasure hα hlam hν hγ ⟨le_rfl, zero_le_one⟩,
      Real.zero_rpow hlam.ne', add_zero, div_self hν.ne', Real.one_rpow, sub_self, mul_zero,
      zero_div]
  · rw [pearsonCorr_weibullJointMeasure hα hlam hν hγ ⟨zero_le_one, le_rfl⟩, Real.one_rpow,
      weibullRhoMin_apply]

/-- For `τ ∈ [0, 1]`, Weibull Pearson correlation lies in `[weibullRhoMin lam ν, 0]`. -/
theorem weibullRhoMin_le_pearsonCorr_and_nonpos {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    weibullRhoMin lam ν ≤ pearsonCorr Prod.fst Prod.snd (weibullJointMeasure α lam ν γ τ) ∧
      pearsonCorr Prod.fst Prod.snd (weibullJointMeasure α lam ν γ τ) ≤ 0 := by
  obtain ⟨hanti, h0, h1⟩ := strictAntiOn_pearsonCorr_weibullJointMeasure hα hlam hν hγ
  exact ⟨h1 ▸ hanti.antitoneOn hτ ⟨zero_le_one, le_rfl⟩ hτ.2,
    h0 ▸ hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ hτ hτ.1⟩

/-- Independence and zero correlation for `weibullJointMeasure α lam ν γ 0`. -/
theorem indepFun_weibullJointMeasure_zero {α lam ν γ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) :
    Prod.fst ⟂ᵢ[weibullJointMeasure α lam ν γ 0] Prod.snd ∧
      pearsonCorr Prod.fst Prod.snd (weibullJointMeasure α lam ν γ 0) = 0 := by
  have hτ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have := isProbabilityMeasure_weibullJointMeasure hα hlam hν hγ hτ
  have hX := (hasLaw_fst_weibullJointMeasure hα hlam hν hγ hτ).memLp memLp_id_weibullMeasure
  have hY := (hasLaw_snd_weibullJointMeasure hα hlam hν hγ hτ).memLp memLp_id_weibullMeasure
  have hpair := isSmoothLifetimePair_weibull zero_lt_one hν
  exact ⟨(indepFun_and_covariance_eq_zero_of_afc_const
    (hasAcceleratedFailureConditionals_weibullJointMeasure hα hlam hν hγ hτ) hX hY
    (tendsto_weibullSurvival_nhdsGT_zero α hlam) hγ
    (fun x hx ↦ by simp [weibullAccel_of_nonneg _ _ _ _ _ hx, Real.zero_rpow hlam.ne'])
    (hpair.strictAntiOn_Ici.antitoneOn.mono Ioi_subset_Ici_self)
    (hpair.continuousOn_Ici.mono Ioi_subset_Ici_self)).1,
    (strictAntiOn_pearsonCorr_weibullJointMeasure hα hlam hν hγ).2.1⟩

/-! ### Sharp global correlation bound `[-√6 / π, 0]` and `ν → ∞` limit -/

private lemma abs_rpow_sub_one_div_le {x q : ℝ} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    |(x ^ q - 1) / q| ≤ |Real.log x| * (1 + x ^ (1 / 2 : ℝ)) := by
  set u := q * Real.log x
  have hpow : x ^ q = Real.exp u := by rw [Real.rpow_def_of_pos hx]; dsimp [u]; ring_nf
  have h1 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
  have h2 : Real.exp u - 1 ≤ u * Real.exp u := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero u)] at hmul; linarith
  have habs : |x ^ q - 1| ≤ q * |Real.log x| * (1 + x ^ (1 / 2 : ℝ)) := by
    rw [hpow, abs_le]; refine ⟨?_, ?_⟩
    · have : 0 ≤ q * |Real.log x| * x ^ (1 / 2 : ℝ) := by positivity
      nlinarith [neg_le_abs (Real.log x)]
    · by_cases hlog : 0 ≤ Real.log x
      · have hexp_le : Real.exp u ≤ x ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_def_of_pos hx, mul_comm]; exact Real.exp_le_exp.mpr (by nlinarith)
        calc Real.exp u - 1 ≤ u * Real.exp u := h2
          _ ≤ u * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hq0.le hlog)
          _ ≤ q * |Real.log x| * (1 + x ^ (1 / 2 : ℝ)) := by
              rw [abs_of_nonneg hlog]; dsimp [u]; nlinarith [Real.rpow_nonneg hx.le (1 / 2 : ℝ)]
      · have :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq0.le (le_of_not_ge hlog))
        have hnn : 0 ≤ q * |Real.log x| * (1 + x ^ (1 / 2 : ℝ)) := by positivity
        linarith
  rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]; linarith

private lemma tendsto_gamma_var_div_sq_nhdsGT_zero :
    Tendsto (fun q : ℝ ↦ (Real.Gamma (1 + 2 * q) - Real.Gamma (1 + q) ^ 2) / q ^ 2)
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
  let μ := expMeasure 1; have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  have hlog2 : MemLp Real.log 2 μ := TauCeti.Probability.memLp_log_expMeasure one_pos 2
  have hm_log : AEStronglyMeasurable Real.log μ := measurable_id.log.aestronglyMeasurable
  have hlog_sq_lp : MemLp (fun x ↦ (Real.log x) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hm_log.pow 2)).mpr
      (((TauCeti.Probability.memLp_log_expMeasure one_pos (4 : ℝ≥0)).integrable_norm_rpow
        (by norm_num) ENNReal.coe_ne_top).congr (Filter.Eventually.of_forall fun x ↦ by
          simp only [Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_ofNat, Real.rpow_ofNat,
            Pi.pow_apply, ← sq_abs (Real.log x)]; ring))
  have hhalf_lp : MemLp (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_id.pow_const _).aestronglyMeasurable).mpr
      (((TauCeti.Probability.integrable_rpow_expMeasure_iff one_pos 1).mpr (by norm_num)).congr
        (by filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
            simp only [id_eq, Real.rpow_one]
            rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx.le]; norm_num))
  have hbound1 : Integrable (fun x : ℝ ↦ |Real.log x| * (1 + x ^ (1 / 2 : ℝ))) μ :=
    (((TauCeti.Probability.integrable_log_expMeasure one_pos).abs).add
      (hlog2.abs.integrable_mul hhalf_lp)).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)
  have hbound2 : Integrable (fun x : ℝ ↦ (Real.log x) ^ 2 * (1 + x ^ (1 / 2 : ℝ)) ^ 2) μ := by
    refine (((hlog_sq_lp.integrable one_le_two).const_mul 2).add ((hlog_sq_lp.integrable_mul
      (TauCeti.Probability.memLp_id_expMeasure one_pos)).const_mul 2)).mono'
        ((hm_log.pow 2).mul ((measurable_const.add
          (measurable_id.pow_const _)).pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    have hsq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]; norm_num
    have h1 : (1 + x ^ (1 / 2 : ℝ)) ^ 2 ≤ 2 + 2 * x := by
      nlinarith [sq_nonneg (1 - x ^ (1 / 2 : ℝ))]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by dsimp [Pi.add_apply]; ring)
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun q : ℝ ↦ (x ^ q - 1) / q) (𝓝[>] 0) (𝓝 (Real.log x)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    simpa [smul_eq_mul, Real.rpow_zero, div_eq_inv_mul, one_mul] using
      (Real.hasStrictDerivAt_const_rpow hx 0).hasDerivAt.tendsto_slope_zero_right
  have hm_quot : ∀ q : ℝ, AEStronglyMeasurable (fun x : ℝ ↦ (x ^ q - 1) / q) μ := fun q ↦
    (((measurable_id.pow_const q).sub measurable_const).div_const q).aestronglyMeasurable
  have hlim1 : Tendsto (fun q : ℝ ↦ ∫ x, (x ^ q - 1) / q ∂μ) (𝓝[>] 0) (𝓝 (∫ x, Real.log x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence _ (Filter.Eventually.of_forall hm_quot)
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
          filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
          rw [Real.norm_eq_abs]; exact abs_rpow_sub_one_div_le hx hq.1 hq.2.le) hbound1 hpt
  have hlim2 : Tendsto (fun q : ℝ ↦ ∫ x, ((x ^ q - 1) / q) ^ 2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, (Real.log x) ^ 2 ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence _
      (Filter.Eventually.of_forall fun q ↦ (hm_quot q).pow 2) (by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs ((x ^ q - 1) / q),
          ← sq_abs (Real.log x), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_rpow_sub_one_div_le hx hq.1 hq.2.le) 2)
      hbound2 (hpt.mono fun _ hx ↦ hx.pow 2)
  have hvar_log : (∫ x, (Real.log x) ^ 2 ∂μ) - (∫ x, Real.log x ∂μ) ^ 2 = Real.pi ^ 2 / 6 := by
    have hv := variance_eq_sub hlog2; rw [ProbabilityTheory.variance_log_expMeasure_one] at hv
    simpa [Pi.pow_apply] using hv.symm
  rw [← hvar_log]; refine (hlim2.sub (hlim1.pow 2)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
  have h1q_int := (TauCeti.Probability.integrable_rpow_expMeasure_iff one_pos q).mpr
    (by linarith [hq.1])
  have h2q_int := (TauCeti.Probability.integrable_rpow_expMeasure_iff one_pos (2 * q)).mpr
    (by linarith [hq.1])
  have hg1 := integral_rpow_expMeasure_one (q := q) (by linarith [hq.1])
  have hg2 := integral_rpow_expMeasure_one (q := 2 * q) (by linarith [hq.1])
  have hi1 : (∫ x, (x ^ q - 1) / q ∂μ) = (Real.Gamma (1 + q) - 1) / q := by
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_sub h1q_int (integrable_const 1), hg1, integral_const]; simp
  have hi2 : (∫ x, ((x ^ q - 1) / q) ^ 2 ∂μ) =
      (Real.Gamma (1 + 2 * q) - 2 * Real.Gamma (1 + q) + 1) / q ^ 2 := by
    have heq : (fun x : ℝ ↦ ((x ^ q - 1) / q) ^ 2) =ᵐ[μ]
        fun x ↦ (x ^ (2 * q) - 2 * x ^ q + 1) * (q ^ 2)⁻¹ := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
      have hsq : (x ^ q) ^ 2 = x ^ (2 * q) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]; ring_nf
      rw [div_pow, div_eq_mul_inv]; congr 1; linear_combination hsq
    rw [integral_congr_ae heq, integral_mul_const,
      integral_add (h2q_int.sub (h1q_int.const_mul 2)) (integrable_const 1)
        (f := fun x ↦ x ^ (2 * q) - 2 * x ^ q) (g := fun _ ↦ (1 : ℝ)),
      integral_sub h2q_int (h1q_int.const_mul 2) (f := fun x ↦ x ^ (2 * q))
        (g := fun x ↦ 2 * x ^ q), integral_const_mul, hg1, hg2, integral_const]
    simp [div_eq_mul_inv]
  change (∫ x, ((x ^ q - 1) / q) ^ 2 ∂μ) - (∫ x, (x ^ q - 1) / q ∂μ) ^ 2 = _
  rw [hi1, hi2]; field_simp [hq.1.ne']; ring

/-- Limit `lim_{ν → ∞} weibullRhoMin 1 ν = -√6 / π`. -/
theorem tendsto_weibullRhoMin_one_atTop :
    Tendsto (fun ν : ℝ ↦ weibullRhoMin 1 ν) atTop (𝓝 (-Real.sqrt 6 / Real.pi)) := by
  have hq0 : Tendsto (fun ν : ℝ ↦ 1 / ν) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hq_lim : Tendsto (fun ν : ℝ ↦ 1 / ν) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hq0, (eventually_gt_atTop (0 : ℝ)).mono fun _ hν ↦ one_div_pos.mpr hν⟩
  have h1q : Tendsto (fun ν : ℝ ↦ 1 + 1 / ν) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hq0
  have hgam : Tendsto (fun ν : ℝ ↦ Real.Gamma (1 + 1 / ν)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.differentiableAt_Gamma
      (fun m ↦ by linarith [(Nat.cast_nonneg m : 0 ≤ (m : ℝ))])).continuousAt.tendsto.comp h1q
  have hden : Tendsto (fun ν : ℝ ↦ Real.sqrt ((Real.Gamma (1 + 2 * (1 / ν)) -
      Real.Gamma (1 + 1 / ν) ^ 2) / (1 / ν) ^ 2)) atTop (𝓝 (Real.pi / Real.sqrt 6)) := by
    rw [show Real.pi / Real.sqrt 6 = Real.sqrt (Real.pi ^ 2 / 6) by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_gamma_var_div_sq_nhdsGT_zero.comp hq_lim)
  have hquot := (by simpa using (hgam.div h1q one_ne_zero).neg :
      Tendsto (fun ν : ℝ ↦ -(Real.Gamma (1 + 1 / ν) / (1 + 1 / ν))) atTop (𝓝 (-1))).div
    hden (div_ne_zero Real.pi_pos.ne' (by positivity))
  rw [show (-1 : ℝ) / (Real.pi / Real.sqrt 6) = -Real.sqrt 6 / Real.pi by field_simp] at hquot
  refine hquot.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  change -(Real.Gamma (1 + 1 / ν) / (1 + 1 / ν)) /
    Real.sqrt ((Real.Gamma (1 + 2 * (1 / ν)) - Real.Gamma (1 + 1 / ν) ^ 2) / (1 / ν) ^ 2) =
    weibullRhoMin 1 ν
  have hq_pos := one_div_pos.mpr hν
  have hg2 : Real.Gamma (1 + 1 / 1) = 1 := by norm_num [Real.Gamma_two]
  have hg3 : Real.Gamma (1 + 2 / 1) = 2 := by
    rw [show (1 : ℝ) + 2 / 1 = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, Real.Gamma_two]
    norm_num
  rw [weibullRhoMin_apply, hg2, hg3, show (2 : ℝ) - 1 ^ 2 = 1 by norm_num, mul_one, one_mul,
    div_one, Real.rpow_one, show 2 / ν = 2 * (1 / ν) by ring,
    show ν / (ν + 1) - 1 = -(1 / (ν + 1)) by field_simp [(by positivity : ν + 1 ≠ 0)]; ring,
    Real.sqrt_div (gamma_var_factor_pos hq_pos).le, Real.sqrt_sq hq_pos.le]
  field_simp [hν.ne', (by positivity : ν + 1 ≠ 0), (by positivity : 1 + 1 / ν ≠ 0),
    (Real.sqrt_pos.mpr (gamma_var_factor_pos hq_pos)).ne']

private lemma integral_rpow_mul_exp_expMeasure_one {a q : ℝ} (ha : -1 < a) (hq : 0 ≤ q) :
    ∫ u, u ^ a * Real.exp (-q * u) ∂expMeasure 1 = (1 + q) ^ (-(1 + a)) * Real.Gamma (1 + a) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
  have heq : EqOn (fun u : ℝ ↦ (1 * Real.exp (-(1 * u))) • (u ^ a * Real.exp (-q * u)))
      (fun u : ℝ ↦ u ^ a * Real.exp (-(1 + q) * u ^ (1 : ℝ))) (Ioi 0) := fun u _ ↦ by
    simp only [smul_eq_mul, Real.rpow_one, one_mul]; rw [mul_left_comm, ← Real.exp_add]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_rpow_mul_exp_neg_mul_rpow one_pos ha (by positivity)]; simp [add_comm a 1]

private lemma gamma_exp_cauchy_schwarz {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.Gamma (1 + p) * (1 - (1 + q) ^ (-p)) /
        Real.sqrt (Real.Gamma (1 + 2 * p) - Real.Gamma (1 + p) ^ 2) ≤
      q / Real.sqrt (1 + 2 * q) := by
  let μ := expMeasure 1; have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
  let f : ℝ → ℝ := fun u ↦ u ^ p; let g : ℝ → ℝ := fun u ↦ Real.exp (-q * u)
  have hf_lp := memLp_rpow_expMeasure_one hp
  have hg_lp : MemLp g 2 μ := (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    (((TauCeti.Probability.integrable_exp_mul_expMeasure_iff (t := -2 * q) one_pos).mpr
      (by linarith)).congr (Filter.Eventually.of_forall fun u ↦ by
        dsimp [g]; rw [← Real.exp_nat_mul]; congr 1; ring))
  have hEf : ∫ u, f u ∂μ = Real.Gamma (1 + p) := integral_rpow_expMeasure_one (by linarith)
  have hEg : ∫ u, g u ∂μ = 1 / (1 + q) := by
    simpa [g, Real.rpow_neg_one, one_div] using
      integral_rpow_mul_exp_expMeasure_one (a := 0) neg_one_lt_zero hq.le
  have hEg2 : ∫ u, (g ^ 2) u ∂μ = 1 / (1 + 2 * q) := by
    rw [show (g ^ 2 : ℝ → ℝ) = fun u ↦ u ^ (0 : ℝ) * Real.exp (-(2 * q) * u) by
      ext u; simp only [Pi.pow_apply, g, Real.rpow_zero, one_mul, ← Real.exp_nat_mul]; ring_nf]
    simpa [Real.rpow_neg_one, one_div] using
      integral_rpow_mul_exp_expMeasure_one (a := 0) neg_one_lt_zero (by positivity)
  have hVg : Var[g; μ] = q ^ 2 / ((1 + 2 * q) * (1 + q) ^ 2) := by
    rw [variance_eq_sub hg_lp, hEg, hEg2]
    field_simp [(by positivity : 1 + 2 * q ≠ 0), (by positivity : 1 + q ≠ 0)]; ring
  have hcov : cov[f, g; μ] = -Real.Gamma (1 + p) * (1 - (1 + q) ^ (-p)) / (1 + q) := by
    rw [covariance_eq_sub hf_lp hg_lp, hEf, hEg]; change (∫ u, f u * g u ∂μ) - _ = _
    rw [integral_rpow_mul_exp_expMeasure_one (by linarith) hq.le,
      show -(1 + p) = -1 + -p by ring, Real.rpow_add (by positivity), Real.rpow_neg_one]
    field_simp [(by positivity : 1 + q ≠ 0)]; ring
  have hcs := ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hf_lp hg_lp
  rw [hcov, variance_rpow_expMeasure_one hp, hVg] at hcs
  have hlt1 : (1 + q) ^ (-p) < 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hp)
  have habs : |-Real.Gamma (1 + p) * (1 - (1 + q) ^ (-p)) / (1 + q)| =
      Real.Gamma (1 + p) * (1 - (1 + q) ^ (-p)) / (1 + q) := by
    rw [show -Real.Gamma (1 + p) * (1 - (1 + q) ^ (-p)) / (1 + q) =
      -(Real.Gamma (1 + p) * (1 - (1 + q) ^ (-p)) / (1 + q)) by ring, abs_neg]
    exact abs_of_pos (div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (sub_pos.mpr hlt1)) (by positivity))
  have hsqrt_g : Real.sqrt (q ^ 2 / ((1 + 2 * q) * (1 + q) ^ 2)) =
      q / ((1 + q) * Real.sqrt (1 + 2 * q)) := by
    rw [Real.sqrt_div (sq_nonneg q), Real.sqrt_sq hq.le, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), mul_comm (Real.sqrt (1 + 2 * q)) (1 + q)]
  rw [habs, hsqrt_g] at hcs; rw [div_le_iff₀ (Real.sqrt_pos.mpr (gamma_var_factor_pos hp))]
  have hcs' := mul_le_mul_of_nonneg_right hcs (by positivity : 0 ≤ 1 + q)
  rwa [show Real.Gamma (1 + p) * (1 - (1 + q) ^ (-p)) / (1 + q) * (1 + q) =
      Real.Gamma (1 + p) * (1 - (1 + q) ^ (-p)) by field_simp [(by positivity : 1 + q ≠ 0)],
    show Real.sqrt (Real.Gamma (1 + 2 * p) - Real.Gamma (1 + p) ^ 2) *
        (q / ((1 + q) * Real.sqrt (1 + 2 * q))) * (1 + q) = q / Real.sqrt (1 + 2 * q) *
        Real.sqrt (Real.Gamma (1 + 2 * p) - Real.Gamma (1 + p) ^ 2) by
      field_simp [(by positivity : 1 + q ≠ 0), (by positivity : Real.sqrt (1 + 2 * q) ≠ 0)]]
    at hcs'

private lemma digamma_slope_ge_of_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (Real.pi ^ 2 / 6) / Real.sqrt (1 + 2 * q) ≤ (Real.digamma (1 + q) - Real.digamma 1) / q := by
  have hpole : ∀ m : ℕ, ((1 + q : ℝ) : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have := congr_arg Complex.re hm; simp at this; linarith [(Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
  have hdig : (Real.digamma (1 + q) - Real.digamma 1) / q =
      ∑' n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + q)) := by
    have hre := congr_arg Complex.re (Complex.digamma_eq_gaussSeries hpole)
    rw [Complex.digamma_ofReal] at hre
    have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) - 1 / (((1 + q : ℝ) : ℂ) + n) =
        ((q / (((n : ℝ) + 1) * ((n : ℝ) + 1 + q)) : ℝ) : ℂ) := fun n ↦ by
      push_cast; have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
      have h2 : (1 : ℂ) + q + n ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + q + n ≠ 0)
      have h3 : (n : ℂ) + 1 + q ≠ 0 := by exact_mod_cast (by positivity : (n : ℝ) + 1 + q ≠ 0)
      rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h3)]; ring
    simp_rw [hterm, ← Complex.ofReal_tsum, Complex.add_re, Complex.neg_re,
      Complex.ofReal_re] at hre
    rw [hre, Real.digamma_one, sub_neg_eq_add, neg_add_cancel_comm,
      show (fun n : ℕ ↦ q / (((n : ℝ) + 1) * ((n : ℝ) + 1 + q))) =
        fun n : ℕ ↦ q * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + q))) by ext n; ring,
      tsum_mul_left, mul_div_cancel_left₀ _ hq0.ne']
  have hsum_f : Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + q))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective (add_left_injective 1))
    dsimp only [Function.comp_apply]; push_cast; rw [one_div, inv_le_inv₀ (by positivity)
      (by positivity)]; nlinarith [(Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  have hzeta : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 3) ^ 2) (Real.pi ^ 2 / 6 - 5 / 4) := by
    have hz := (hasSum_nat_add_iff' 3).mpr hasSum_zeta_two
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] at hz; convert hz using 1 <;> [ext n; norm_num]; push_cast; ring
  have htel : HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)) -
      1 / (((n : ℝ) + 3) * ((n : ℝ) + 4))) (1 / 6) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (one_div_le_one_div_of_le
      (by positivity) (by nlinarith [(Nat.cast_nonneg n : 0 ≤ (n : ℝ))]))) _).mpr ?_
    have htop := (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      ).atTop_mul_atTop₀ (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (3 : ℝ))))
    refine ((by simpa only [sub_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (1 / 6 : ℝ))).sub (tendsto_inv_atTop_zero.comp htop) :
      Tendsto (fun N : ℕ ↦ (1 / 6 : ℝ) - (((N : ℝ) + 2) * ((N : ℝ) + 3))⁻¹) atTop
        (𝓝 (1 / 6)))).congr fun N ↦ ?_
    induction N with
    | zero => norm_num
    | succ N ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring
  have htail : (Real.pi ^ 2 / 6 - 5 / 4) - q / 12 ≤
      ∑' n : ℕ, 1 / ((((n + 2 : ℕ) : ℝ) + 1) * (((n + 2 : ℕ) : ℝ) + 1 + q)) := by
    have hlow := hzeta.sub (htel.mul_left (q / 2))
    rw [show (Real.pi ^ 2 / 6 - 5 / 4) - q / 12 = (Real.pi ^ 2 / 6 - 5 / 4) - q / 2 * (1 / 6)
      by ring, ← hlow.tsum_eq]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hlow.summable ((summable_nat_add_iff 2).mpr hsum_f)
    set m : ℝ := (n : ℝ) + 3
    have hm : 3 ≤ m := by dsimp [m]; linarith [(Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    rw [show ((n + 2 : ℕ) : ℝ) + 1 = m by push_cast; dsimp [m]; ring,
      show (n : ℝ) + 2 = m - 1 by dsimp [m]; ring, show (n : ℝ) + 4 = m + 1 by dsimp [m]; ring]
    have h1 : 1 / ((m - 1) * m) - 1 / (m * (m + 1)) = 2 / ((m - 1) * m * (m + 1)) := by
      field_simp [(by linarith : m - 1 ≠ 0), (by linarith : m ≠ 0), (by linarith : m + 1 ≠ 0)]
      ring
    have h2 : 1 / m ^ 2 - 1 / (m * (m + q)) = q / (m ^ 2 * (m + q)) := by
      field_simp [(by linarith : m ≠ 0), (by linarith : m + q ≠ 0)]; ring
    have hsub : 1 / m ^ 2 - 1 / (m * (m + q)) ≤
        q / 2 * (1 / ((m - 1) * m) - 1 / (m * (m + 1))) := by
      rw [h1, h2,
        show q / 2 * (2 / ((m - 1) * m * (m + 1))) = q / ((m - 1) * m * (m + 1)) by ring]
      exact div_le_div_of_nonneg_left hq0.le
        (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by nlinarith)
    linarith
  have hsl_ge : 1 / (1 + q) + 1 / (2 * (2 + q)) + (Real.pi ^ 2 / 6 - 5 / 4) - q / 12 ≤
      (Real.digamma (1 + q) - Real.digamma 1) / q := by
    have hsplit := (hsum_f.sum_add_tsum_nat_add 2).symm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_add, one_add_one_eq_two] at hsplit
    rw [hdig, hsplit]; linarith [htail, show (1 : ℝ) / (1 * (1 + q)) = 1 / (1 + q) by ring,
      show (1 : ℝ) / ((1 + 1) * (1 + 1 + q)) = 1 / (2 * (2 + q)) by ring]
  set z := Real.pi ^ 2 / 6; set A := 1 / (1 + q) + 1 / (2 * (2 + q)) - 5 / 4 - q / 12
  have hz_ge : 8 / 5 ≤ z := by dsimp [z]; nlinarith [Real.pi_gt_d2]
  have hs_pos : 0 < Real.sqrt (1 + 2 * q) := Real.sqrt_pos.mpr (by positivity)
  have hs_ge1 : 1 ≤ Real.sqrt (1 + 2 * q) := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + 2 * q)
  have hA_pos : 0 < A + 8 / 5 := by
    rw [show A + 8 / 5 = (120 * (2 + q) + 60 * (1 + q) + (42 - 10 * q) * (1 + q) * (2 + q)) /
        (120 * (1 + q) * (2 + q)) by
      dsimp [A]; field_simp [(by positivity : 1 + q ≠ 0), (by positivity : 2 + q ≠ 0)]; ring]
    have h42 : 0 < 42 - 10 * q := by linarith
    positivity
  have hpoly : (8 / 5 : ℝ) ^ 2 ≤ (A + 8 / 5) ^ 2 * (1 + 2 * q) := by
    have hd : 0 < (120 * (1 + q) * (2 + q)) ^ 2 := by positivity
    suffices h : 0 ≤ ((A + 8 / 5) ^ 2 * (1 + 2 * q) - (8 / 5) ^ 2) *
        (120 * (1 + q) * (2 + q)) ^ 2 by nlinarith
    set u := 1 - q; have hu : 0 ≤ u := sub_nonneg.mpr hq1
    rw [show ((A + 8 / 5) ^ 2 * (1 + 2 * q) - (8 / 5) ^ 2) * (120 * (1 + q) * (2 + q)) ^ 2 =
        q * (72192 * u ^ 6 + 484228 * q * u ^ 5 + 1298284 * q ^ 2 * u ^ 4 +
          1750624 * q ^ 3 * u ^ 3 + 1210176 * q ^ 4 * u ^ 2 + 373248 * q ^ 5 * u +
          27648 * q ^ 6) by
      dsimp [A, u]; field_simp [(by positivity : 1 + q ≠ 0), (by positivity : 2 + q ≠ 0)]; ring]
    positivity
  have h85 : (8 / 5 : ℝ) ≤ (A + 8 / 5) * Real.sqrt (1 + 2 * q) := by
    have hs := Real.sqrt_le_sqrt hpoly
    rwa [Real.sqrt_sq (by norm_num), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA_pos.le] at hs
  rw [div_le_iff₀ hs_pos]
  have hz_ineq : z ≤ (A + z) * Real.sqrt (1 + 2 * q) := by
    have := mul_nonneg (sub_nonneg.mpr hz_ge) (sub_nonneg.mpr hs_ge1); linarith
  exact hz_ineq.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hs_pos.le)

private lemma gamma_var_bound_all_pos {q : ℝ} (hq : 0 < q) :
    (Real.pi ^ 2 / 6) * q ^ 2 * Real.Gamma (1 + q) ^ 2 ≤
      (1 + 2 * q) * (Real.Gamma (1 + 2 * q) - Real.Gamma (1 + q) ^ 2) := by
  have hg_pos : 0 < Real.Gamma (1 + q) := Real.Gamma_pos_of_pos (by positivity)
  by_cases hq1 : q ≤ 1
  · let μ := expMeasure 1
    have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure one_pos
    let h : ℝ → ℝ := fun x ↦ x ^ q; have hh_lp := memLp_rpow_expMeasure_one hq
    have hlog_lp : MemLp Real.log 2 μ := TauCeti.Probability.memLp_log_expMeasure one_pos 2
    have hEhlog : ∫ x, h x * Real.log x ∂μ = Real.Gamma (1 + q) * Real.digamma (1 + q) := by
      rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
      have heq : EqOn (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) • (h x * Real.log x))
          (fun x : ℝ ↦ x ^ (1 + q - 1) * (Real.log x * Real.exp (-x))) (Ioi 0) := fun x _ ↦ by
        dsimp only [h, smul_eq_mul]; rw [add_sub_cancel_left, one_mul, one_mul]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        ← (Real.hasDerivAt_Gamma_of_pos (by positivity : 0 < 1 + q)).deriv,
        Real.digamma_def, logDeriv_apply, mul_div_cancel₀ _ hg_pos.ne']
    have hcov : cov[h, Real.log; μ] =
        Real.Gamma (1 + q) * (Real.digamma (1 + q) - Real.digamma 1) := by
      rw [covariance_eq_sub hh_lp hlog_lp, integral_rpow_expMeasure_one (by linarith),
        show ∫ x, Real.log x ∂μ = Real.digamma 1 by
          rw [TauCeti.Probability.integral_log_expMeasure one_pos, Real.log_one, sub_zero,
            Real.digamma_one]]
      change (∫ x, h x * Real.log x ∂μ) - _ = _; rw [hEhlog]; ring
    have hcov_ge : Real.Gamma (1 + q) * q * (Real.pi ^ 2 / 6 / Real.sqrt (1 + 2 * q)) ≤
        cov[h, Real.log; μ] := by
      have := (le_div_iff₀ hq).mp (digamma_slope_ge_of_le_one hq hq1); rw [hcov]; nlinarith
    have hcs := ProbabilityTheory.covariance_sq_le_variance_mul hh_lp hlog_lp
    rw [variance_rpow_expMeasure_one hq, ProbabilityTheory.variance_log_expMeasure_one] at hcs
    have hsq := mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) hcov_ge 2).trans hcs) (by positivity : 0 ≤ 1 + 2 * q)
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < Real.pi ^ 2 / 6)
    refine (hsq.trans_eq' ?_).trans_eq (by ring)
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [(by positivity : 1 + 2 * q ≠ 0)]
  · push Not at hq1
    have hdup := Real.Gamma_mul_Gamma_add_half_of_pos (by positivity : 0 < q + 1 / 2)
    rw [show q + 1 / 2 + 1 / 2 = 1 + q by ring, show 2 * (q + 1 / 2) = 1 + 2 * q by ring,
      show 1 - (1 + 2 * q) = -(2 * q) by ring, Real.rpow_neg two_pos.le] at hdup
    have hg_2q : Real.Gamma (1 + 2 * q) =
        Real.Gamma (q + 1 / 2) * Real.Gamma (1 + q) * (2 : ℝ) ^ (2 * q) / Real.sqrt Real.pi := by
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.rpow_pos_of_pos two_pos (2 * q)).ne'] at hdup ⊢; linarith
    have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
      (s := q + 1 / 2) (t := q + 1 / 2 + 1) (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) * (q + 1 / 2) + (1 / 2 : ℝ) * (q + 1 / 2 + 1) = 1 + q by ring,
      Real.Gamma_add_one (by positivity : q + 1 / 2 ≠ 0), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)] at hconv
    have hg_le : Real.Gamma (1 + q) ≤ Real.sqrt (q + 1 / 2) * Real.Gamma (q + 1 / 2) :=
      hconv.trans_eq (by
        rw [mul_left_comm, Real.mul_self_sqrt (Real.Gamma_pos_of_pos (by positivity)).le])
    set E := 1 + 4 / 3 * q + 8 / 9 * q ^ 2 + 32 / 81 * q ^ 3
    have hE_le : E ≤ (2 : ℝ) ^ (2 * q) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 4 / 3 * q) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one] at hsum; rw [Real.rpow_def_of_pos two_pos]
      exact (by dsimp [E]; linarith : E ≤ Real.exp (4 / 3 * q)).trans
        (Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9]))
    have hrat : E / Real.sqrt ((8 / 5) * (1 + 2 * q)) ≤
        Real.Gamma (1 + 2 * q) / Real.Gamma (1 + q) ^ 2 := by
      calc E / Real.sqrt ((8 / 5) * (1 + 2 * q))
          ≤ (2 : ℝ) ^ (2 * q) / Real.sqrt (Real.pi * (q + 1 / 2)) :=
            div_le_div₀ (Real.rpow_nonneg two_pos.le _) hE_le (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_d4]))
        _ = (2 : ℝ) ^ (2 * q) / (Real.sqrt Real.pi * Real.sqrt (q + 1 / 2)) := by
            rw [Real.sqrt_mul Real.pi_pos.le]
        _ ≤ Real.Gamma (1 + 2 * q) / Real.Gamma (1 + q) ^ 2 := by
            rw [hg_2q, sq, div_div,
              show Real.Gamma (q + 1 / 2) * Real.Gamma (1 + q) * (2 : ℝ) ^ (2 * q) /
                  (Real.sqrt Real.pi * (Real.Gamma (1 + q) * Real.Gamma (1 + q))) =
                (Real.Gamma (q + 1 / 2) * (2 : ℝ) ^ (2 * q)) /
                  (Real.sqrt Real.pi * Real.Gamma (1 + q)) by
              field_simp [hg_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne'],
              div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr
                (by positivity))) (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hg_pos)]
            have := mul_le_mul_of_nonneg_left hg_le
              (mul_nonneg (Real.rpow_nonneg two_pos.le (2 * q)) (Real.sqrt_nonneg Real.pi))
            nlinarith
    set t := q - 1; have ht : 0 < t := sub_pos.mpr hq1
    have hpoly : Real.sqrt (8 / 5) * (1 + 2 * q + 5 / 3 * q ^ 2) ≤ Real.sqrt (1 + 2 * q) * E := by
      have hsq : (Real.sqrt (8 / 5) * (1 + 2 * q + 5 / 3 * q ^ 2)) ^ 2 ≤
          (Real.sqrt (1 + 2 * q) * E) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        suffices h0 : 0 ≤ 32805 * ((1 + 2 * q) * E ^ 2 -
            (8 / 5) * (1 + 2 * q + 5 / 3 * q ^ 2) ^ 2) by linarith
        rw [show 32805 * ((1 + 2 * q) * E ^ 2 - (8 / 5) * (1 + 2 * q + 5 / 3 * q ^ 2) ^ 2) =
            144663 + 1304674 * t + 3023088 * t ^ 2 + 3297600 * t ^ 3 +
              1968440 * t ^ 4 + 666240 * t ^ 5 + 122880 * t ^ 6 + 10240 * t ^ 7 by
          dsimp [E]; rw [show q = 1 + t by dsimp [t]; ring]; ring]; positivity
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by dsimp [E]; positivity)] at hs
    have hE_bound : 5 / 3 * q ^ 2 ≤
        (1 + 2 * q) * (E / Real.sqrt ((8 / 5) * (1 + 2 * q)) - 1) := by
      rw [Real.sqrt_mul (by norm_num)]
      have hs1 : 0 < Real.sqrt (8 / 5) := Real.sqrt_pos.mpr (by norm_num)
      have hs2 : 0 < Real.sqrt (1 + 2 * q) := Real.sqrt_pos.mpr (by positivity)
      rw [show (1 + 2 * q) * (E / (Real.sqrt (8 / 5) * Real.sqrt (1 + 2 * q)) - 1) =
          (Real.sqrt (1 + 2 * q) * E - Real.sqrt (8 / 5) * (1 + 2 * q)) / Real.sqrt (8 / 5) by
        field_simp [hs1.ne', hs2.ne']
        have hmul : Real.sqrt (1 + 2 * q) * Real.sqrt (1 + 2 * q) = 1 + 2 * q :=
          Real.mul_self_sqrt (by positivity)
        linear_combination -E * hmul, le_div_iff₀ hs1]; linarith
    have hpi6 : Real.pi ^ 2 / 6 ≤ 5 / 3 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have hstep : (Real.pi ^ 2 / 6) * q ^ 2 ≤
        (1 + 2 * q) * (Real.Gamma (1 + 2 * q) / Real.Gamma (1 + q) ^ 2 - 1) :=
      (mul_le_mul_of_nonneg_right hpi6 (sq_nonneg q)).trans
        (hE_bound.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    have hmul := mul_le_mul_of_nonneg_right hstep (sq_nonneg (Real.Gamma (1 + q)))
    rwa [show (1 + 2 * q) * (Real.Gamma (1 + 2 * q) / Real.Gamma (1 + q) ^ 2 - 1) *
        Real.Gamma (1 + q) ^ 2 = (1 + 2 * q) * (Real.Gamma (1 + 2 * q) -
          Real.Gamma (1 + q) ^ 2) by field_simp [hg_pos.ne']] at hmul

/-- Sharp global lower bound: `-√6 / π ≤ weibullRhoMin lam ν` for all `lam, ν > 0`. -/
theorem neg_sqrt_six_div_pi_le_weibullRhoMin {lam ν : ℝ} (hlam : 0 < lam) (hν : 0 < ν) :
    -Real.sqrt 6 / Real.pi ≤ weibullRhoMin lam ν := by
  set p := 1 / lam; set q := 1 / ν
  have hp := one_div_pos.mpr hlam; have hq := one_div_pos.mpr hν
  have hv_p := gamma_var_factor_pos hp; have hv_q := gamma_var_factor_pos hq
  have hg_q_pos : 0 < Real.Gamma (1 + q) := Real.Gamma_pos_of_pos (by positivity)
  have hsqrt_q : Real.pi / Real.sqrt 6 * q * Real.Gamma (1 + q) ≤
      Real.sqrt ((1 + 2 * q) * (Real.Gamma (1 + 2 * q) - Real.Gamma (1 + q) ^ 2)) := by
    have hsq : (Real.pi / Real.sqrt 6 * q * Real.Gamma (1 + q)) ^ 2 ≤
        (1 + 2 * q) * (Real.Gamma (1 + 2 * q) - Real.Gamma (1 + q) ^ 2) := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; exact gamma_var_bound_all_pos hq
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ Real.pi / Real.sqrt 6 * q * Real.Gamma (1 + q))]
      using Real.sqrt_le_sqrt hsq
  have hq_part : q * Real.Gamma (1 + q) /
      (Real.sqrt (1 + 2 * q) * Real.sqrt (Real.Gamma (1 + 2 * q) - Real.Gamma (1 + q) ^ 2)) ≤
      Real.sqrt 6 / Real.pi := by
    rw [← Real.sqrt_mul (by positivity),
      div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos (by positivity) hv_q))]
    have hs6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hsqrt_q hs6.le
    rw [show Real.pi / Real.sqrt 6 * q * Real.Gamma (1 + q) * Real.sqrt 6 =
      q * Real.Gamma (1 + q) * Real.pi by field_simp [hs6.ne']] at hmul
    rw [mul_comm (Real.sqrt 6 / Real.pi), ← mul_div_assoc]
    exact (le_div_iff₀ Real.pi_pos).mpr hmul
  have hprod : (Real.Gamma (1 + p) * (1 - (1 + q) ^ (-p)) /
      Real.sqrt (Real.Gamma (1 + 2 * p) - Real.Gamma (1 + p) ^ 2)) *
      (Real.Gamma (1 + q) / Real.sqrt (Real.Gamma (1 + 2 * q) - Real.Gamma (1 + q) ^ 2)) ≤
      Real.sqrt 6 / Real.pi :=
    ((mul_le_mul_of_nonneg_right (gamma_exp_cauchy_schwarz hp hq) (by positivity)).trans_eq
      (by ring)).trans hq_part
  have hfrac_eq : (ν / (ν + 1)) ^ p = (1 + q) ^ (-p) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      show (1 + q)⁻¹ = ν / (ν + 1) by dsimp [q]; field_simp [hν.ne', (by positivity : ν + 1 ≠ 0)]]
  rw [weibullRhoMin_apply]
  change -Real.sqrt 6 / Real.pi ≤ Real.Gamma (1 + q) * Real.Gamma (1 + p) *
      ((ν / (ν + 1)) ^ p - 1) / Real.sqrt ((Real.Gamma (1 + 2 / lam) - Real.Gamma (1 + p) ^ 2) *
        (Real.Gamma (1 + 2 / ν) - Real.Gamma (1 + q) ^ 2))
  rw [show 2 / lam = 2 * p by dsimp [p]; ring, show 2 / ν = 2 * q by dsimp [q]; ring,
    hfrac_eq, Real.sqrt_mul hv_p.le, neg_div]
  exact (neg_le_neg hprod).trans_eq (by ring)

/-- Exact global infimum `inf_{lam, ν > 0} weibullRhoMin lam ν = -√6 / π`. -/
theorem iInf_weibullRhoMin :
    (⨅ p : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2}, weibullRhoMin p.1.1 p.1.2) =
      -Real.sqrt 6 / Real.pi := by
  have : Nonempty {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} := ⟨⟨(1, 1), one_pos, one_pos⟩⟩
  refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (fun p ↦ neg_sqrt_six_div_pi_le_weibullRhoMin p.2.1 p.2.2) fun w hw ↦ ?_
  obtain ⟨ν, hlt, hν⟩ := ((tendsto_weibullRhoMin_one_atTop.eventually (Iio_mem_nhds hw)).and
    (eventually_gt_atTop (0 : ℝ))).exists; exact ⟨⟨(1, ν), one_pos, hν⟩, hlt⟩

/-- Global correlation range: `pearsonCorr ... (weibullJointMeasure ...) ∈ [-√6 / π, 0]`. -/
theorem pearsonCorr_weibullJointMeasure_mem_Icc {α lam ν γ τ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1) :
    pearsonCorr Prod.fst Prod.snd (weibullJointMeasure α lam ν γ τ) ∈
      Icc (-Real.sqrt 6 / Real.pi) 0 := by
  obtain ⟨hmin, hle0⟩ := weibullRhoMin_le_pearsonCorr_and_nonpos hα hlam hν hγ hτ
  exact ⟨(neg_sqrt_six_div_pi_le_weibullRhoMin hlam hν).trans hmin, hle0⟩

/-! ### Method of moments scale and dependence recovery -/

/-- Population method-of-moments recovery for `(α, γ, τ)` from `(E[X], E[Y], Cov(X, Y))`. -/
theorem weibullMME_scale_tau_recovery {α lam ν γ τ M₁ M₂ S₁₂ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hν : 0 < ν) (hγ : 0 < γ) (hτ : τ ∈ Icc 0 1)
    (hM₁ : M₁ = ∫ p, p.1 ∂weibullJointMeasure α lam ν γ τ)
    (hM₂ : M₂ = ∫ p, p.2 ∂weibullJointMeasure α lam ν γ τ)
    (hS₁₂ : S₁₂ = cov[Prod.fst, Prod.snd; weibullJointMeasure α lam ν γ τ]) :
    α = Real.Gamma (1 + 1 / lam) / M₁ ∧
      γ = Real.Gamma (1 + 1 / ν) / M₂ ∧
      τ = (ν * ((1 + α * γ * S₁₂ /
        (Real.Gamma (1 + 1 / ν) * Real.Gamma (1 + 1 / lam))) ^ (-lam) - 1)) ^ (1 / lam) := by
  have hg1 := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / lam)
  have hg2 := Real.Gamma_pos_of_pos (by positivity : 0 < 1 + 1 / ν)
  rw [integral_fst_weibullJointMeasure hα hlam hν hγ hτ] at hM₁
  rw [integral_snd_weibullJointMeasure hα hlam hν hγ hτ] at hM₂
  rw [covariance_weibullJointMeasure hα hlam hν hγ hτ] at hS₁₂
  refine ⟨by rw [hM₁]; field_simp [hα.ne', hg1.ne'],
    by rw [hM₂]; field_simp [hγ.ne', hg2.ne'], ?_⟩
  have hinner : 1 + α * γ * S₁₂ / (Real.Gamma (1 + 1 / ν) * Real.Gamma (1 + 1 / lam)) =
      (ν / (ν + τ ^ lam)) ^ (1 / lam) := by
    rw [hS₁₂]; field_simp [hα.ne', hγ.ne', hg1.ne', hg2.ne']; ring
  have hfrac_pos : 0 < ν / (ν + τ ^ lam) :=
    div_pos hν (add_pos_of_pos_of_nonneg hν (Real.rpow_nonneg hτ.1 lam))
  rw [hinner, ← Real.rpow_mul hfrac_pos.le, show 1 / lam * -lam = -1 by field_simp [hlam.ne'],
    Real.rpow_neg_one, inv_div, show ν * ((ν + τ ^ lam) / ν - 1) = τ ^ lam by
      field_simp [hν.ne']; ring,
    ← Real.rpow_mul hτ.1, mul_one_div_cancel hlam.ne', Real.rpow_one]

end Papers.arxiv_2511_15769
