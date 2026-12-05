module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhanker Howlader, Sayantan Mondal,
   Prasenjit Das, "Velocity Distribution and Diffusion of an Athermal Inertial Run-and-Tumble
   Particle in a Shear-Thickening Medium", arXiv:2507.12313 (v1),
   https://arxiv.org/abs/2507.12313v1, DOI: https://doi.org/10.1103/sy7f-7mn4. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_12313/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2507_12313.DiffusionQuadrature
public import Papers.arxiv_2507_12313.Model
public import Papers.arxiv_2507_12313.SteadyState

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Kubo Derivation, Small-Strength Limit, and Dichotomous Transition Probability

Derivation of Lindner's quadrature formula for `effectiveDiffusionCoeff` from the two-state
backward Poisson / Kubo equations, small-strength Newtonian asymptotics
`D_eff / (sigma² / (2 * lam)) → 1`, and discrete-time dichotomous flip probability bounds and
asymptotics (`arXiv:2507.12313v1`, Subsection `sec2c` and Section `sec3`).

## Main declarations

* `backwardGenPlus`, `backwardGenMinus`, `kubo_backward_poisson_quadrature`: derivation of
  `effectiveDiffusionCoeff` from the stationary Kubo integral and two-state backward Poisson
  equations.
* `effectiveDiffusionCoeff_small_strength_limit`: exact Newtonian small-`sigma` limit
  `effectiveDiffusionCoeff sigma lam / (sigma² / (2 * lam)) → 1`.
* `flipTransitionProb_nonneg`, `flipTransitionProb_pos`, `flipTransitionProb_lt_half`,
  `flipTransitionProb_asymp`: bounds and small-step asymptotics
  `flipTransitionProb lam dt ~ lam * dt`.

## Source correspondence

* `main.tex`, Subsection `sec2c` (`apeqn25`–`apeqn28`) and
  Section `sec3` (`apeqn33`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12313

open MeasureTheory Set Filter
open scoped Asymptotics Topology

/-! ### Shared interval, measure, and integrating-factor helpers -/

private lemma half_Ioo_subset_symm {sigma : ℝ} (hsigma : 0 < sigma) :
    Ioo 0 (maxVelocity sigma) ⊆ Ioo (-maxVelocity sigma) (maxVelocity sigma) :=
  fun _ hz ↦ ⟨lt_trans (neg_lt_zero.mpr (maxVelocity_pos hsigma)) hz.1, hz.2⟩

private lemma cos_ne_zero_of_mem_Ioo {sigma v : ℝ}
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) : Real.cos v ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hv.1,
     lt_trans hv.2 (maxVelocity_lt_half_pi sigma)⟩).ne'

private lemma rpow_sub_one_mul_self {u a : ℝ} (hu : 0 < u) : u ^ (a - 1) * u = u ^ a := by
  calc u ^ (a - 1) * u = u ^ (a - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = u ^ a := by rw [← Real.rpow_add hu, sub_add_cancel]

private lemma integrableOn_sub_left_rpow {c b α : ℝ} (hb : 0 < b) (hα : 0 < α) :
    IntegrableOn (fun v : ℝ ↦ (c - v) ^ (α - 1)) (Ioo (c - b) c) := by
  have himg : (fun v : ℝ ↦ c - v) '' Ioo (c - b) c = Ioo 0 b := by
    ext u; simp only [mem_image, mem_Ioo]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu1, hu2⟩; exact ⟨c - u, ⟨by linarith, by linarith⟩, by ring⟩
  have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1)) ((fun v : ℝ ↦ c - v) '' Ioo (c - b) c) := by
    rw [himg]; exact (intervalIntegral.integrableOn_Ioo_rpow_iff hb).mpr (by linarith)
  have h1 := ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun v _ ↦ ((hasDerivAt_id v).const_sub c).hasDerivWithinAt)
    sub_right_injective.injOn) (fun u : ℝ ↦ u ^ (α - 1))).mp h0
  exact h1.congr_fun (fun v _ ↦ by simp) measurableSet_Ioo

private lemma setIntegral_Ioo_symm_eq_two_mul {f : ℝ → ℝ} {vm : ℝ} (hvm : 0 < vm)
    (hf_int : IntegrableOn f (Ioo (-vm) vm)) (hf_even : ∀ v ∈ Ioo (-vm) vm, f (-v) = f v) :
    ∫ v in Ioo (-vm) vm, f v = 2 * ∫ v in Ioo 0 vm, f v := by
  have htot : ∫ v in Ioo (-vm) vm, f v = (∫ v in Ioo (-vm) 0, f v) + ∫ v in Ioo 0 vm, f v := by
    rw [← Ioo_union_Ico_eq_Ioo (neg_lt_zero.mpr hvm) hvm.le,
      setIntegral_union (s := Ioo (-vm) 0) (t := Ico 0 vm)
        (disjoint_left.mpr fun _ h1 h2 ↦
          not_lt_of_ge (mem_Ico.mp h2).1 (mem_Ioo.mp h1).2) measurableSet_Ico
        (hf_int.mono_set (Ioo_subset_Ioo_right hvm.le))
        (hf_int.mono_set (Ico_subset_Ioo_left (neg_lt_zero.mpr hvm))), integral_Ico_eq_integral_Ioo]
  have himg : Neg.neg '' Ioo 0 vm = Ioo (-vm) 0 := by
    ext u; simp only [mem_image, mem_Ioo]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu1, hu2⟩; exact ⟨-u, ⟨by linarith, by linarith⟩, neg_neg u⟩
  have hneg_eq : ∫ v in Ioo (-vm) 0, f v = ∫ v in Ioo 0 vm, f v := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun v _ ↦ (hasDerivAt_neg v).hasDerivWithinAt) neg_injective.injOn]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
      simp only [abs_neg, abs_one, one_smul]
      exact hf_even v ⟨lt_trans (neg_lt_zero.mpr hvm) hv.1, hv.2⟩
  linarith

private lemma tendsto_setIntegral_Ioo_right {f : ℝ → ℝ} {a vm : ℝ} (havm : a < vm)
    (hf_int : IntegrableOn f (Ioo a vm)) :
    Tendsto (fun b ↦ ∫ x in Ioo a b, f x)
      (nhdsWithin vm (Iio vm)) (nhds (∫ x in Ioo a vm, f x)) := by
  refine (tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioo a vm)) (l := nhdsWithin vm (Iio vm))
    (F := fun b x ↦ (Ioo a b).indicator f x) (f := f) (fun x ↦ ‖f x‖)
    (Eventually.of_forall fun _ ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Ioo)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x)
    hf_int.norm (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx.2)] with b hxb
      exact (indicator_of_mem (⟨hx.1, hxb⟩ : x ∈ Ioo a b) f).symm)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds havm)] with b hb_lt _
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_right hb_lt.le)]

private lemma continuousOn_effectivePotential {sigma lam : ℝ} :
    ContinuousOn (effectivePotential sigma lam) (Ioo (-maxVelocity sigma) (maxVelocity sigma)) :=
  fun _ hx ↦ (effectivePotential_hasDerivAt (lam := lam) hx).continuousAt.continuousWithinAt

private lemma continuousOn_sub_tan_sq_inv {sigma : ℝ} :
    ContinuousOn (fun x ↦ (sigma ^ 2 - Real.tan x ^ 2)⁻¹)
      (Ioo (-maxVelocity sigma) (maxVelocity sigma)) := fun _ hx ↦
  ((continuousAt_const.sub ((Real.continuousAt_tan.mpr (cos_ne_zero_of_mem_Ioo hx)).pow 2)).inv₀
    (sub_tan_sq_pos_of_mem_Ioo hx).ne').continuousWithinAt

private lemma exp_neg_effectivePotential_mul_inv_rpow {sigma lam y : ℝ} (hsigma : 0 < sigma)
    (hy : y ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹ =
      Real.rpow (sigma ^ 2) (-boundaryExponent sigma lam) *
        (sigma ^ 2 - Real.tan y ^ 2) ^ (boundaryExponent sigma lam - 1) *
        (1 + Real.tan y ^ 2) ^ (-boundaryExponent sigma lam) := by
  rw [exp_neg_effectivePotential_mul_inv_eq hsigma hy, unnormSteadyStateDist_of_mem hy,
    ← boundaryExponent_def]
  set α := boundaryExponent sigma lam
  have hsub : 0 < sigma ^ 2 - Real.tan y ^ 2 := sub_tan_sq_pos_of_mem_Ioo hy
  rw [Real.div_rpow hsub.le (by positivity), one_div, ← Real.rpow_neg_one, div_eq_mul_inv,
    ← Real.rpow_neg (by positivity)]
  calc Real.rpow (sigma ^ 2) (-α) * ((sigma ^ 2 - Real.tan y ^ 2) ^ (-1 : ℝ) *
        ((sigma ^ 2 - Real.tan y ^ 2) ^ α * (1 + Real.tan y ^ 2) ^ (-α)))
      = Real.rpow (sigma ^ 2) (-α) * ((sigma ^ 2 - Real.tan y ^ 2) ^ (-1 : ℝ) *
          (sigma ^ 2 - Real.tan y ^ 2) ^ α) * (1 + Real.tan y ^ 2) ^ (-α) := by ring
    _ = _ := by rw [← Real.rpow_add hsub, show (-1 : ℝ) + α = α - 1 by ring]

private lemma exp_pos_effectivePotential_mul_inv_eq {sigma lam x : ℝ} (hsigma : 0 < sigma)
    (hx : x ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    Real.exp (effectivePotential sigma lam x) * (sigma ^ 2 - Real.tan x ^ 2)⁻¹ =
      Real.rpow (sigma ^ 2) (boundaryExponent sigma lam) *
        (1 + Real.tan x ^ 2) ^ (boundaryExponent sigma lam) *
        (sigma ^ 2 - Real.tan x ^ 2) ^ (-boundaryExponent sigma lam - 1) := by
  rw [effectivePotential_eq hsigma hx, ← boundaryExponent_def]
  set α := boundaryExponent sigma lam
  have hsub : 0 < sigma ^ 2 - Real.tan x ^ 2 := sub_tan_sq_pos_of_mem_Ioo hx
  have htan1 : 0 < 1 + Real.tan x ^ 2 := by positivity
  have hsig2 : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
  have hnum_pos : 0 < sigma ^ 2 * (1 + Real.tan x ^ 2) := mul_pos hsig2 htan1
  rw [mul_comm α, ← Real.rpow_def_of_pos (div_pos hnum_pos hsub),
    Real.div_rpow hnum_pos.le hsub.le, Real.mul_rpow hsig2.le htan1.le,
    div_eq_mul_inv, ← Real.rpow_neg hsub.le, ← Real.rpow_neg_one]
  calc (Real.rpow (sigma ^ 2) α * (1 + Real.tan x ^ 2) ^ α) * (sigma ^ 2 - Real.tan x ^ 2) ^ (-α) *
        (sigma ^ 2 - Real.tan x ^ 2) ^ (-1 : ℝ)
      = Real.rpow (sigma ^ 2) α * (1 + Real.tan x ^ 2) ^ α *
          ((sigma ^ 2 - Real.tan x ^ 2) ^ (-α) * (sigma ^ 2 - Real.tan x ^ 2) ^ (-1 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hsub, show -α + (-1 : ℝ) = -α - 1 by ring]

private lemma sub_tan_two_sided_of_mem_Ioo {sigma y : ℝ} (hsigma : 0 < sigma)
    (hy : y ∈ Ioo 0 (maxVelocity sigma)) :
    sigma * (maxVelocity sigma - y) ≤ sigma ^ 2 - Real.tan y ^ 2 ∧
      sigma ^ 2 - Real.tan y ^ 2 ≤ 2 * sigma * (1 + sigma ^ 2) * (maxVelocity sigma - y) := by
  have hy_lo : -(Real.pi / 2) < y := lt_trans (neg_half_pi_lt_neg_maxVelocity sigma)
    (lt_trans (neg_lt_zero.mpr (maxVelocity_pos hsigma)) hy.1)
  have hvm_hi : maxVelocity sigma < Real.pi / 2 := maxVelocity_lt_half_pi sigma
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.tan (fun u ↦ (Real.cos u ^ 2)⁻¹)
    hy.2 (fun u hu ↦ (Real.continuousAt_tan.mpr (Real.cos_pos_of_mem_Ioo
      ⟨lt_of_lt_of_le hy_lo hu.1, lt_of_le_of_lt hu.2 hvm_hi⟩).ne').continuousWithinAt)
    (fun u hu ↦ by
      simpa [one_div] using Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo
        ⟨lt_trans hy_lo hu.1, lt_trans hu.2 hvm_hi⟩).ne')
  rw [tan_maxVelocity] at hslope
  have hsub_pos : 0 < maxVelocity sigma - y := sub_pos.mpr hy.2
  have hdiff_eq : sigma - Real.tan y = (1 + Real.tan c ^ 2) * (maxVelocity sigma - y) := by
    have hcos_c : Real.cos c ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨lt_trans hy_lo hc.1, lt_trans hc.2 hvm_hi⟩).ne'
    rw [← show (Real.cos c ^ 2)⁻¹ = 1 + Real.tan c ^ 2 by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_c),
        Real.cos_sq_add_sin_sq, one_div], hslope, div_mul_cancel₀ _ hsub_pos.ne']
  have htanc_sq : Real.tan c ^ 2 ≤ sigma ^ 2 := by
    have habs := abs_lt.mp (abs_tan_lt_of_mem_Ioo
      (half_Ioo_subset_symm hsigma ⟨lt_trans hy.1 hc.1, hc.2⟩))
    nlinarith [habs.1, habs.2]
  have htan_y_nn : 0 ≤ Real.tan y := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hy.1.le
    (lt_trans hy.2 hvm_hi).le
  have htany_le : Real.tan y ≤ sigma :=
    (abs_lt.mp (abs_tan_lt_of_mem_Ioo (half_Ioo_subset_symm hsigma hy))).2.le
  have hdiff_lo : maxVelocity sigma - y ≤ sigma - Real.tan y := by
    nlinarith [sq_nonneg (Real.tan c)]
  have hdiff_hi : sigma - Real.tan y ≤ (1 + sigma ^ 2) * (maxVelocity sigma - y) := by
    nlinarith [htanc_sq]
  have hfac : sigma ^ 2 - Real.tan y ^ 2 = (sigma - Real.tan y) * (sigma + Real.tan y) := by ring
  rw [hfac]
  refine ⟨?_, ?_⟩
  · calc sigma * (maxVelocity sigma - y)
        = (maxVelocity sigma - y) * sigma := by ring
      _ ≤ (sigma - Real.tan y) * (sigma + Real.tan y) :=
          mul_le_mul hdiff_lo (by linarith) hsigma.le (by linarith)
  · calc (sigma - Real.tan y) * (sigma + Real.tan y)
        ≤ ((1 + sigma ^ 2) * (maxVelocity sigma - y)) * (2 * sigma) :=
          mul_le_mul hdiff_hi (by linarith) (by linarith) (by positivity)
      _ = 2 * sigma * (1 + sigma ^ 2) * (maxVelocity sigma - y) := by ring

/-! ### Backward dichotomous Poisson / Kubo derivation of Lindner's quadrature formula -/

/-- Backward generator `L_+` for the `+sigma` active state acting on `(g_+, g_-)`:
`(-tan(v) + sigma) * g_+'(v) - lam * (g_+(v) - g_-(v))`. -/
@[expose] noncomputable def backwardGenPlus (sigma lam : ℝ) (gp gm : ℝ → ℝ) (v : ℝ) : ℝ :=
  (-Real.tan v + sigma) * deriv gp v - lam * (gp v - gm v)

/-- Equation-defining unfolding lemma for `backwardGenPlus`. -/
theorem backwardGenPlus_def (sigma lam : ℝ) (gp gm : ℝ → ℝ) (v : ℝ) :
    backwardGenPlus sigma lam gp gm v =
      (-Real.tan v + sigma) * deriv gp v - lam * (gp v - gm v) := rfl

/-- Backward generator `L_-` for the `-sigma` active state acting on `(g_+, g_-)`:
`(-tan(v) - sigma) * g_-'(v) + lam * (g_+(v) - g_-(v))`. -/
@[expose] noncomputable def backwardGenMinus (sigma lam : ℝ) (gp gm : ℝ → ℝ) (v : ℝ) : ℝ :=
  (-Real.tan v - sigma) * deriv gm v + lam * (gp v - gm v)

/-- Equation-defining unfolding lemma for `backwardGenMinus`. -/
theorem backwardGenMinus_def (sigma lam : ℝ) (gp gm : ℝ → ℝ) (v : ℝ) :
    backwardGenMinus sigma lam gp gm v =
      (-Real.tan v - sigma) * deriv gm v + lam * (gp v - gm v) := rfl

private lemma tendsto_rpow_mul_log_div_zero {vm α : ℝ} (hvm : 0 < vm) (hα : 0 < α) :
    Tendsto (fun b ↦ (vm - b) ^ α * Real.log (vm / (vm - b)))
      (nhdsWithin vm (Iio vm)) (nhds 0) := by
  have hsub_tendsto : Tendsto (fun b ↦ vm - b) (nhdsWithin vm (Iio vm)) (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by
        have hlim : Tendsto (fun b : ℝ ↦ vm - b) (nhdsWithin vm (Iio vm)) (nhds (vm - vm)) :=
          ((tendsto_const_nhds (x := vm)).sub tendsto_id).mono_left nhdsWithin_le_nhds
        rwa [sub_self] at hlim,
        Filter.Eventually.mono self_mem_nhdsWithin fun _ hb ↦ sub_pos.mpr hb⟩
  suffices h0 : Tendsto (fun t : ℝ ↦ t ^ α * Real.log (vm / t)) (nhdsWithin 0 (Ioi 0)) (nhds 0) from
    h0.comp hsub_tendsto
  set β := α / 2
  have hβ : 0 < β := half_pos hα
  have hpow_α : Tendsto (fun t : ℝ ↦ t ^ α) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hlim := ((Real.continuous_rpow_const hα.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
    rwa [Real.zero_rpow hα.ne'] at hlim
  have hpow_β : Tendsto (fun t : ℝ ↦ (1 / β) * t ^ β) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hlim := (((Real.continuous_rpow_const hβ.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).const_mul (1 / β)
    rwa [Real.zero_rpow hβ.ne', mul_zero] at hlim
  have hlog_inv : Tendsto (fun t : ℝ ↦ t ^ α * Real.log (1 / t))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_β ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht0 ht1
      exact mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ((one_le_div ht0).mpr ht1.le))
    · filter_upwards [self_mem_nhdsWithin] with t ht0
      have h1 : Real.log ((t ^ β)⁻¹) ≤ (t ^ β)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos ht0 β))
      rw [Real.log_inv, Real.log_rpow ht0, ← Real.rpow_neg ht0.le] at h1
      calc t ^ α * Real.log (1 / t)
          = (1 / β) * (t ^ α * (β * Real.log t⁻¹)) := by rw [one_div]; field_simp [hβ.ne']
        _ ≤ (1 / β) * (t ^ α * t ^ (-β)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by rw [Real.log_inv]; linarith)
              (Real.rpow_nonneg ht0.le _)) (by positivity)
        _ = (1 / β) * t ^ β := by rw [← Real.rpow_add ht0, show α + -β = β by simp [β]; ring]
  have hdecomp : (fun t : ℝ ↦ t ^ α * Real.log (vm / t)) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun t : ℝ ↦ Real.log vm * t ^ α + t ^ α * Real.log (1 / t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht0
    rw [Real.log_div hvm.ne' ht0.ne', Real.log_div one_ne_zero ht0.ne', Real.log_one]; ring
  exact Tendsto.congr' hdecomp.symm (by simpa using (hpow_α.const_mul (Real.log vm)).add hlog_inv)

private lemma tendsto_inner_intervalIntegral {sigma lam x : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam)
    (hx : x ∈ Ioo 0 (maxVelocity sigma)) :
    Tendsto (fun b ↦ ∫ y in x..b,
        y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹)
      (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma)))
      (nhds (∫ y in Ioo x (maxVelocity sigma),
        y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹)) := by
  refine (tendsto_setIntegral_Ioo_right hx.2
    (diffusion_inner_integrableOn hsigma hlam hx)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hx.2)] with _ _ hb_gt
  rw [intervalIntegral.integral_of_le hb_gt.le, integral_Ioc_eq_integral_Ioo]

/-- Derivation of Lindner's quadrature formula for `effectiveDiffusionCoeff` from the two-state
backward Poisson / Kubo equations on `(-maxVelocity sigma, maxVelocity sigma)`. -/
theorem kubo_backward_poisson_quadrature {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam)
    {gp gm : ℝ → ℝ}
    (hgp_c1 : ContDiffOn ℝ 1 gp (Ioo (-maxVelocity sigma) (maxVelocity sigma)))
    (hgm_c1 : ContDiffOn ℝ 1 gm (Ioo (-maxVelocity sigma) (maxVelocity sigma)))
    (heq_p : ∀ v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma),
      backwardGenPlus sigma lam gp gm v = -v)
    (heq_m : ∀ v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma),
      backwardGenMinus sigma lam gp gm v = -v)
    (hanti : ∀ v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma), gp (-v) = -gm v)
    (hbnd : Tendsto (fun v ↦ Real.exp (-effectivePotential sigma lam v) * (gp v - gm v))
      (nhdsWithin (maxVelocity sigma) (Iio (maxVelocity sigma))) (nhds 0))
    (hint_kubo : IntegrableOn
      (fun v ↦ v * (gp v * ((1 + Real.tan v / sigma) / 2 * steadyStateDist sigma lam v) +
        gm v * ((1 - Real.tan v / sigma) / 2 * steadyStateDist sigma lam v)))
      (Ioo (-maxVelocity sigma) (maxVelocity sigma))) :
    (∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma),
        v * (gp v * ((1 + Real.tan v / sigma) / 2 * steadyStateDist sigma lam v) +
          gm v * ((1 - Real.tan v / sigma) / 2 * steadyStateDist sigma lam v))) =
      effectiveDiffusionCoeff sigma lam := by
  set vm := maxVelocity sigma
  have hvm_pos : 0 < vm := maxVelocity_pos hsigma
  let I := Ioo (-vm) vm
  let S : ℝ → ℝ := fun v ↦ gp v + gm v
  let D : ℝ → ℝ := fun v ↦ gp v - gm v
  let K : ℝ → ℝ := fun v ↦
    v * (gp v * ((1 + Real.tan v / sigma) / 2 * steadyStateDist sigma lam v) +
      gm v * ((1 - Real.tan v / sigma) / 2 * steadyStateDist sigma lam v))
  have hsub_Icc_0 : ∀ {b : ℝ}, b < vm → Icc 0 b ⊆ I :=
    fun hb _ hv ↦ ⟨lt_of_lt_of_le (neg_lt_zero.mpr hvm_pos) hv.1, lt_of_le_of_lt hv.2 hb⟩
  have hgp_diff : DifferentiableOn ℝ gp I := hgp_c1.differentiableOn one_ne_zero
  have hgm_diff : DifferentiableOn ℝ gm I := hgm_c1.differentiableOn one_ne_zero
  have hgp_at : ∀ v ∈ I, HasDerivAt gp (deriv gp v) v := fun v hv ↦
    ((hgp_diff v hv).differentiableAt (isOpen_Ioo.mem_nhds hv)).hasDerivAt
  have hgm_at : ∀ v ∈ I, HasDerivAt gm (deriv gm v) v := fun v hv ↦
    ((hgm_diff v hv).differentiableAt (isOpen_Ioo.mem_nhds hv)).hasDerivAt
  have hS_at : ∀ v ∈ I, HasDerivAt S (deriv gp v + deriv gm v) v :=
    fun v hv ↦ (hgp_at v hv).add (hgm_at v hv)
  have hD_at : ∀ v ∈ I, HasDerivAt D (deriv gp v - deriv gm v) v :=
    fun v hv ↦ (hgp_at v hv).sub (hgm_at v hv)
  have hS_ode : ∀ v ∈ I, (sigma ^ 2 - Real.tan v ^ 2) * deriv S v =
      2 * lam * sigma * D v - 2 * v * Real.tan v := fun v hv ↦ by
    have hp := heq_p v hv; have hm := heq_m v hv
    rw [backwardGenPlus_def] at hp; rw [backwardGenMinus_def] at hm
    rw [(hS_at v hv).deriv]; dsimp [D]
    linear_combination (sigma + Real.tan v) * hp - (sigma - Real.tan v) * hm
  have hD_ode : ∀ v ∈ I, (sigma ^ 2 - Real.tan v ^ 2) * deriv D v - 2 * lam * Real.tan v * D v =
      -2 * sigma * v := fun v hv ↦ by
    have hp := heq_p v hv; have hm := heq_m v hv
    rw [backwardGenPlus_def] at hp; rw [backwardGenMinus_def] at hm
    rw [(hD_at v hv).deriv]; dsimp [D]
    linear_combination (sigma + Real.tan v) * hp + (sigma - Real.tan v) * hm
  have hD_if_deriv : ∀ y ∈ I,
      HasDerivAt (fun u ↦ Real.exp (-effectivePotential sigma lam u) * D u)
        (-2 * sigma * y * Real.exp (-effectivePotential sigma lam y) *
          (sigma ^ 2 - Real.tan y ^ 2)⁻¹) y := fun y hy ↦ by
    refine ((effectivePotential_hasDerivAt hy).neg.exp.mul
      ((hD_at y hy).congr_deriv (hD_at y hy).deriv.symm)).congr_deriv ?_
    dsimp only [Pi.neg_apply]
    rw [show Real.exp (-effectivePotential sigma lam y) *
        (-(2 * lam * Real.tan y / (sigma ^ 2 - Real.tan y ^ 2))) * D y +
        Real.exp (-effectivePotential sigma lam y) * deriv D y =
        Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹ *
          ((sigma ^ 2 - Real.tan y ^ 2) * deriv D y - 2 * lam * Real.tan y * D y) by
        field_simp [(sub_tan_sq_pos_of_mem_Ioo hy).ne']; ring, hD_ode y hy]
    ring
  have hD_quad : ∀ x ∈ Ioo 0 vm,
      D x = 2 * sigma * Real.exp (effectivePotential sigma lam x) *
        ∫ y in Ioo x vm,
          y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹ := by
    intro x hx
    have hV_exp_cont : ContinuousOn (fun u ↦ Real.exp (-effectivePotential sigma lam u)) I :=
      Real.continuous_exp.comp_continuousOn continuousOn_effectivePotential.neg
    have hftc : ∀ b ∈ Ioo x vm,
        Real.exp (-effectivePotential sigma lam b) * D b -
          Real.exp (-effectivePotential sigma lam x) * D x =
          -2 * sigma * ∫ y in x..b,
            y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹ := by
      intro b hb
      have hsub_Icc : Icc x b ⊆ I :=
        fun u hu ↦ half_Ioo_subset_symm hsigma ⟨lt_of_lt_of_le hx.1 hu.1, lt_of_le_of_lt hu.2 hb.2⟩
      have hcont_if : ContinuousOn
          (fun y ↦ -2 * sigma * y * Real.exp (-effectivePotential sigma lam y) *
            (sigma ^ 2 - Real.tan y ^ 2)⁻¹) (Icc x b) :=
        (((continuousOn_const.mul continuousOn_id).mul (hV_exp_cont.mono hsub_Icc)).mul
          (continuousOn_sub_tan_sq_inv.mono hsub_Icc))
      rw [← uIcc_of_le hb.1.le] at hcont_if
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le
        ((hV_exp_cont.mul (hgp_diff.continuousOn.sub hgm_diff.continuousOn)).mono hsub_Icc)
        (fun y hy ↦ hD_if_deriv y (hsub_Icc ⟨hy.1.le, hy.2.le⟩)) hcont_if.intervalIntegrable
      rw [show ∫ y in x..b, -2 * sigma * y * Real.exp (-effectivePotential sigma lam y) *
          (sigma ^ 2 - Real.tan y ^ 2)⁻¹ = -2 * sigma * ∫ y in x..b,
            y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹ by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at hint
      exact hint.symm
    have heq_lim := tendsto_nhds_unique
      ((hbnd.sub tendsto_const_nhds).congr' (Filter.Eventually.mono
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hx.2)))
        fun b hb ↦ hftc b ⟨hb.2, hb.1⟩))
      ((tendsto_inner_intervalIntegral hsigma hlam hx).const_mul (-2 * sigma))
    change 0 - Real.exp (-effectivePotential sigma lam x) * D x =
      -2 * sigma * ∫ y in Ioo x vm,
        y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹ at heq_lim
    rw [show D x = Real.exp (effectivePotential sigma lam x) *
        (Real.exp (-effectivePotential sigma lam x) * D x) by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]]
    linear_combination -Real.exp (effectivePotential sigma lam x) * heq_lim
  have hanti2 : ∀ v ∈ I, gp v = -gm (-v) := fun v hv ↦ by
    simpa using hanti (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hS_odd : ∀ v ∈ I, S (-v) = -S v := fun v hv ↦ by
    have := hanti v hv; have := hanti2 v hv; dsimp [S]; linarith
  have hS0 : S 0 = 0 := by
    have h0 := hS_odd 0 ⟨neg_lt_zero.mpr hvm_pos, hvm_pos⟩; rw [neg_zero] at h0; linarith
  have hD_even : ∀ v ∈ I, D (-v) = D v := fun v hv ↦ by
    have := hanti v hv; have := hanti2 v hv; dsimp [D]; linarith
  have hK_rew : ∀ v : ℝ, K v = (1 / 2) * v * S v * steadyStateDist sigma lam v +
      (1 / (2 * sigma)) * v * Real.tan v * D v * steadyStateDist sigma lam v := fun v ↦ by
    dsimp [K, S, D]; field_simp [hsigma.ne']; ring
  have hK_even : ∀ v ∈ I, K (-v) = K v := fun v hv ↦ by
    rw [hK_rew (-v), hK_rew v, hS_odd v hv, hD_even v hv, Real.tan_neg, steadyStateDist_even]; ring
  have hint_K_pos : IntegrableOn K (Ioo 0 vm) := hint_kubo.mono_set (half_Ioo_subset_symm hsigma)
  have hK_symm : ∫ v in I, K v = 2 * ∫ v in Ioo 0 vm, K v :=
    setIntegral_Ioo_symm_eq_two_mul hvm_pos hint_kubo hK_even
  have hweight_deriv : ∀ v ∈ I,
      HasDerivAt (fun u ↦ (sigma ^ 2 - Real.tan u ^ 2) * steadyStateDist sigma lam u)
        (-2 * lam * Real.tan v * steadyStateDist sigma lam v) v := fun v hv ↦ by
    have htan_at : HasDerivAt Real.tan ((Real.cos v ^ 2)⁻¹) v := by
      simpa [one_div] using Real.hasDerivAt_tan (cos_ne_zero_of_mem_Ioo hv)
    have htan2_at : HasDerivAt (fun u ↦ Real.tan u ^ 2)
        (2 * Real.tan v * (Real.cos v ^ 2)⁻¹) v := by
      convert htan_at.mul htan_at using 1
      · ext u; simp [sq]
      · ring
    refine ((htan2_at.const_sub (sigma ^ 2)).mul
      (steadyStateDist_hasDerivAt (lam := lam) hv)).congr_deriv ?_
    field_simp [(sub_tan_sq_pos_of_mem_Ioo hv).ne']; ring
  have hibp_deriv : ∀ v ∈ I,
      HasDerivAt (fun u ↦ (1 / (4 * sigma)) * (S u * D u *
        ((sigma ^ 2 - Real.tan u ^ 2) * steadyStateDist sigma lam u)))
        ((lam / 2) * D v ^ 2 * steadyStateDist sigma lam v - K v) v := fun v hv ↦ by
    refine (((((hS_at v hv).congr_deriv (hS_at v hv).deriv.symm).mul
      ((hD_at v hv).congr_deriv (hD_at v hv).deriv.symm)).mul
      (hweight_deriv v hv)).const_mul (1 / (4 * sigma))).congr_deriv ?_
    dsimp only [Pi.mul_apply]; rw [hK_rew v, add_mul,
      show deriv S v * D v * ((sigma ^ 2 - Real.tan v ^ 2) * steadyStateDist sigma lam v) +
        S v * deriv D v * ((sigma ^ 2 - Real.tan v ^ 2) * steadyStateDist sigma lam v) +
        S v * D v * (-2 * lam * Real.tan v * steadyStateDist sigma lam v) =
        steadyStateDist sigma lam v *
          (((sigma ^ 2 - Real.tan v ^ 2) * deriv S v) * D v +
            S v * ((sigma ^ 2 - Real.tan v ^ 2) * deriv D v - 2 * lam * Real.tan v * D v)) by ring,
      hS_ode v hv, hD_ode v hv]
    field_simp [hsigma.ne']; ring
  set α := boundaryExponent sigma lam
  have hα_pos : 0 < α := div_pos hlam (by positivity)
  have hN_pos : 0 < normalizationConst sigma lam := normalizationConst_pos hsigma hlam
  have hW_sub_eq : ∀ x ∈ I, (sigma ^ 2 - Real.tan x ^ 2) * steadyStateDist sigma lam x =
      normalizationConst sigma lam * (sigma ^ 2) ^ α *
        Real.exp (-effectivePotential sigma lam x) := fun x hx ↦ by
    have hsub_ne : sigma ^ 2 - Real.tan x ^ 2 ≠ 0 := (sub_tan_sq_pos_of_mem_Ioo hx).ne'
    have h1 := exp_neg_effectivePotential_mul_inv_eq (lam := lam) hsigma hx
    rw [steadyStateDist_def, ← boundaryExponent_def] at *
    have hsig_rpow : (sigma ^ 2) ^ α * Real.rpow (sigma ^ 2) (-α) = 1 := by
      change (sigma ^ 2) ^ α * (sigma ^ 2) ^ (-α) = 1
      rw [← Real.rpow_add (sq_pos_of_pos hsigma), add_neg_cancel, Real.rpow_zero]
    calc (sigma ^ 2 - Real.tan x ^ 2) *
          (normalizationConst sigma lam * unnormSteadyStateDist sigma lam x)
        = normalizationConst sigma lam * ((sigma ^ 2) ^ α * Real.rpow (sigma ^ 2) (-α)) *
            (sigma ^ 2 - Real.tan x ^ 2) * unnormSteadyStateDist sigma lam x := by
          rw [hsig_rpow]; ring
      _ = normalizationConst sigma lam * (sigma ^ 2) ^ α * (sigma ^ 2 - Real.tan x ^ 2) *
            (Real.rpow (sigma ^ 2) (-α) * unnormSteadyStateDist sigma lam x) := by ring
      _ = _ := by rw [← h1]; field_simp [hsub_ne]
  have hD_sq_W_eq : ∀ x ∈ Ioo 0 vm,
      (lam / 2) * D x ^ 2 * steadyStateDist sigma lam x =
        (lam * sigma ^ 2 / (∫ z in Ioo 0 vm,
          Real.exp (-effectivePotential sigma lam z) * (sigma ^ 2 - Real.tan z ^ 2)⁻¹)) *
        (Real.exp (effectivePotential sigma lam x) * (sigma ^ 2 - Real.tan x ^ 2)⁻¹ *
          (∫ y in Ioo x vm, y * Real.exp (-effectivePotential sigma lam y) *
            (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2) := fun x hx ↦ by
    have hx_sym := half_Ioo_subset_symm hsigma hx
    have hcoeff : 2 * lam * sigma ^ 2 * normalizationConst sigma lam * (sigma ^ 2) ^ α =
        lam * sigma ^ 2 / (∫ z in Ioo 0 vm,
          Real.exp (-effectivePotential sigma lam z) * (sigma ^ 2 - Real.tan z ^ 2)⁻¹) := by
      rw [diffusion_denom_eq hsigma hlam]
      have hsig_rpow : (sigma ^ 2) ^ α * Real.rpow (sigma ^ 2) (-(lam / (1 + sigma ^ 2))) = 1 := by
        change (sigma ^ 2) ^ α * (sigma ^ 2) ^ (-(lam / (1 + sigma ^ 2))) = 1
        rw [← Real.rpow_add (sq_pos_of_pos hsigma), ← boundaryExponent_def, add_neg_cancel,
          Real.rpow_zero]
      have hr_ne := (Real.rpow_pos_of_pos (sq_pos_of_pos hsigma) (-(lam / (1 + sigma ^ 2)))).ne'
      field_simp [hN_pos.ne', hr_ne]; rw [hsig_rpow]
    rw [hD_quad x hx, show steadyStateDist sigma lam x =
        normalizationConst sigma lam * (sigma ^ 2) ^ α *
          Real.exp (-effectivePotential sigma lam x) * (sigma ^ 2 - Real.tan x ^ 2)⁻¹ by
        rw [← hW_sub_eq x hx_sym]; field_simp [(sub_tan_sq_pos_of_mem_Ioo hx_sym).ne']]
    calc _ = (2 * lam * sigma ^ 2 * normalizationConst sigma lam * (sigma ^ 2) ^ α) *
          (((Real.exp (effectivePotential sigma lam x)) ^ 2 *
            Real.exp (-effectivePotential sigma lam x)) * (sigma ^ 2 - Real.tan x ^ 2)⁻¹ *
            (∫ y in Ioo x vm, y * Real.exp (-effectivePotential sigma lam y) *
              (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2) := by ring
      _ = _ := by
          rw [hcoeff, sq (Real.exp _), mul_assoc, mul_assoc (Real.exp _), ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, mul_one]; ring
  have hint_D_sq_W : IntegrableOn (fun x ↦ (lam / 2) * D x ^ 2 * steadyStateDist sigma lam x)
      (Ioo 0 vm) :=
    IntegrableOn.congr_fun ((diffusion_numer_integrableOn hsigma hlam).const_mul _)
      (fun x hx ↦ (hD_sq_W_eq x hx).symm) measurableSet_Ioo
  have hS_cont : ContinuousOn S I := hgp_diff.continuousOn.add hgm_diff.continuousOn
  have hD_cont : ContinuousOn D I := hgp_diff.continuousOn.sub hgm_diff.continuousOn
  have hW_cont : ContinuousOn (steadyStateDist sigma lam) I :=
    fun v hv ↦ (steadyStateDist_hasDerivAt (lam := lam) hv).continuousAt.continuousWithinAt
  have hK_cont : ContinuousOn K I := by
    rw [funext hK_rew]
    exact (((continuousOn_const.mul continuousOn_id).mul hS_cont).mul hW_cont).add
      ((((continuousOn_const.mul continuousOn_id).mul
        (fun v hv ↦ (Real.continuousAt_tan.mpr (cos_ne_zero_of_mem_Ioo hv)).continuousWithinAt)).mul
        hD_cont).mul hW_cont)
  obtain ⟨C_in, _, hC_in_bnd⟩ := diffusion_inner_bound hsigma hlam
  set M_D : ℝ := 2 * sigma * (sigma ^ 2) ^ α * (1 + sigma ^ 2) ^ α * sigma ^ (-α) * C_in
  have hD_bdd : ∀ x ∈ Ioo 0 vm, |D x| ≤ M_D := fun x hx ↦ by
    have hx_sym := half_Ioo_subset_symm hsigma hx
    have hsub_pos : 0 < sigma ^ 2 - Real.tan x ^ 2 := sub_tan_sq_pos_of_mem_Ioo hx_sym
    have hvm_sub : 0 < vm - x := sub_pos.mpr hx.2
    rw [abs_of_nonneg (by rw [hD_quad x hx]; exact mul_nonneg (mul_nonneg (by positivity)
      (Real.exp_nonneg _)) (diffusion_inner_pos hsigma hlam hx).le), hD_quad x hx]
    have hexp_eq : Real.exp (effectivePotential sigma lam x) =
        (sigma ^ 2) ^ α * (1 + Real.tan x ^ 2) ^ α * (sigma ^ 2 - Real.tan x ^ 2) ^ (-α) := by
      have hm : (sigma ^ 2 - Real.tan x ^ 2) ^ (-α - 1) * (sigma ^ 2 - Real.tan x ^ 2) =
          (sigma ^ 2 - Real.tan x ^ 2) ^ (-α) := by simpa using rpow_sub_one_mul_self hsub_pos
      rw [show Real.exp (effectivePotential sigma lam x) =
          (Real.exp (effectivePotential sigma lam x) * (sigma ^ 2 - Real.tan x ^ 2)⁻¹) *
            (sigma ^ 2 - Real.tan x ^ 2) by field_simp [hsub_pos.ne'],
        exp_pos_effectivePotential_mul_inv_eq (lam := lam) hsigma hx_sym]
      linear_combination (sigma ^ 2) ^ α * (1 + Real.tan x ^ 2) ^ α * hm
    have htanx_le : Real.tan x ^ 2 ≤ sigma ^ 2 := by
      have habs := abs_lt.mp (abs_tan_lt_of_mem_Ioo hx_sym); nlinarith [habs.1, habs.2]
    have hsub_pow : (sigma ^ 2 - Real.tan x ^ 2) ^ (-α) ≤ sigma ^ (-α) * (vm - x) ^ (-α) :=
      ((Real.rpow_le_rpow_of_nonpos (mul_pos hsigma hvm_sub)
        (sub_tan_two_sided_of_mem_Ioo hsigma hx).1 (by linarith [hα_pos] : -α ≤ 0)).trans_eq
        (Real.mul_rpow hsigma.le hvm_sub.le))
    rw [hexp_eq]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (by linarith [htanx_le] : 1 + Real.tan x ^ 2 ≤ 1 + sigma ^ 2) hα_pos.le)
      (Real.rpow_nonneg (sq_nonneg sigma) _)) hsub_pow (Real.rpow_nonneg hsub_pos.le _)
      (by positivity)) (by positivity)) (hC_in_bnd x hx) (diffusion_inner_pos hsigma hlam hx).le
      (by positivity)).trans_eq ?_
    calc _ = M_D * ((vm - x) ^ (-α) * (vm - x) ^ α) := by simp only [M_D, α]; ring
      _ = M_D := by rw [← Real.rpow_add hvm_sub, neg_add_cancel, Real.rpow_zero, mul_one]
  set M_S : ℝ := (2 * lam * sigma * M_D + 2 * vm * sigma) / sigma
  have hS_log_bnd : ∀ b ∈ Ioo 0 vm, |S b| ≤ M_S * Real.log (vm / (vm - b)) := fun b hb ↦ by
    have hdom : ∀ v ∈ Ioc 0 b, ‖deriv S v‖ ≤ M_S * (vm - v)⁻¹ := fun v hv ↦ by
      have hv_half : v ∈ Ioo 0 vm := ⟨hv.1, lt_of_le_of_lt hv.2 hb.2⟩
      have hv_sym := half_Ioo_subset_symm hsigma hv_half
      have hsub_pos : 0 < sigma ^ 2 - Real.tan v ^ 2 := sub_tan_sq_pos_of_mem_Ioo hv_sym
      have hvm_v : 0 < vm - v := sub_pos.mpr hv_half.2
      rw [Real.norm_eq_abs, show deriv S v = (2 * lam * sigma * D v - 2 * v * Real.tan v) /
          (sigma ^ 2 - Real.tan v ^ 2) by
          rw [← hS_ode v hv_sym, mul_div_cancel_left₀ _ hsub_pos.ne'], abs_div, abs_of_pos hsub_pos]
      have hnum_le : |2 * lam * sigma * D v - 2 * v * Real.tan v| ≤
          2 * lam * sigma * M_D + 2 * vm * sigma := by
        refine (abs_sub _ _).trans ?_
        simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos hlam, abs_of_pos hsigma, abs_of_pos hv.1]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (hD_bdd v hv_half) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hv_half.2.le (by positivity))
            (abs_tan_lt_of_mem_Ioo hv_sym).le (abs_nonneg _) (by positivity))
      exact (div_le_div₀ (by positivity) hnum_le (mul_pos hsigma hvm_v)
        (sub_tan_two_sided_of_mem_Ioo hsigma hv_half).1).trans_eq (by
        simp only [M_S]; field_simp [hsigma.ne', hvm_v.ne'])
    have hdS_cont : ContinuousOn (deriv S) (Icc 0 b) := fun v hv ↦ by
      have hv_sym := hsub_Icc_0 hb.2 hv
      have heq : deriv S =ᶠ[nhds v] fun u ↦
          (2 * lam * sigma * D u - 2 * u * Real.tan u) / (sigma ^ 2 - Real.tan u ^ 2) := by
        filter_upwards [isOpen_Ioo.mem_nhds hv_sym] with u hu
        rw [← hS_ode u hu, mul_div_cancel_left₀ _ (sub_tan_sq_pos_of_mem_Ioo hu).ne']
      refine (ContinuousAt.congr ?_ heq.symm).continuousWithinAt
      exact ((continuousAt_const.mul ((hD_cont v hv_sym).continuousAt
        (isOpen_Ioo.mem_nhds hv_sym))).sub ((continuousAt_const.mul continuousAt_id).mul
          (Real.continuousAt_tan.mpr (cos_ne_zero_of_mem_Ioo hv_sym)))).div
        (continuousAt_const.sub ((Real.continuousAt_tan.mpr (cos_ne_zero_of_mem_Ioo hv_sym)).pow 2))
        (sub_tan_sq_pos_of_mem_Ioo hv_sym).ne'
    have hmaj : ContinuousOn (fun v ↦ M_S * (vm - v)⁻¹) (Icc 0 b) := fun v hv ↦
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).inv₀
        (sub_pos.mpr (lt_of_le_of_lt hv.2 hb.2)).ne')).continuousWithinAt
    rw [← uIcc_of_le hb.1.le] at hdS_cont hmaj
    have hftc_S := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le
      (hS_cont.mono (hsub_Icc_0 hb.2)) (fun v hv ↦ (hS_at v (hsub_Icc_0 hb.2
        ⟨hv.1.le, hv.2.le⟩)).congr_deriv (hS_at v (hsub_Icc_0 hb.2 ⟨hv.1.le, hv.2.le⟩)).deriv.symm)
      hdS_cont.intervalIntegrable
    have hftc_log := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le
      (fun u hu ↦ ((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (sub_pos.mpr (lt_of_le_of_lt hu.2 hb.2)).ne').log
        (div_pos hvm_pos (sub_pos.mpr (lt_of_le_of_lt hu.2 hb.2))).ne').const_mul
        M_S |>.continuousWithinAt)
      (fun v hv ↦ by
        have hvm_v : 0 < vm - v := sub_pos.mpr (lt_trans hv.2 hb.2)
        refine (((hasDerivAt_const v vm).div
          ((hasDerivAt_const v vm).sub (hasDerivAt_id v))
          hvm_v.ne').log (div_pos hvm_pos hvm_v).ne').const_mul M_S |>.congr_deriv ?_
        have hne := hvm_v.ne'
        simp only [Pi.div_apply, Pi.sub_apply, id_eq]
        field_simp [hvm_pos.ne', hne]
        ring)
      hmaj.intervalIntegrable
    rw [← Real.norm_eq_abs, ← sub_zero (S b), ← hS0, ← hftc_S]
    refine (intervalIntegral.norm_integral_le_of_norm_le hb.1.le
      (Filter.Eventually.of_forall hdom) hmaj.intervalIntegrable).trans_eq ?_
    simpa [Pi.div_apply, sub_zero, div_self hvm_pos.ne'] using hftc_log
  have hbnd_term_tendsto : Tendsto (fun b ↦ (1 / (4 * sigma)) * (S b * D b *
      ((sigma ^ 2 - Real.tan b ^ 2) * steadyStateDist sigma lam b)))
      (nhdsWithin vm (Iio vm)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set C_bnd : ℝ := (1 / (4 * sigma)) * M_S * M_D * (normalizationConst sigma lam *
      (sigma ^ 2) ^ α * (sigma ^ 2) ^ (-α) * (2 * sigma * (1 + sigma ^ 2)) ^ α)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_rpow_mul_log_div_zero hvm_pos hα_pos).const_mul C_bnd)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds hvm_pos)] with b hb_lt hb_gt
    have hb_half : b ∈ Ioo 0 vm := ⟨hb_gt, hb_lt⟩
    have hb_sym := half_Ioo_subset_symm hsigma hb_half
    have hsub_pos : 0 < sigma ^ 2 - Real.tan b ^ 2 := sub_tan_sq_pos_of_mem_Ioo hb_sym
    have hvm_b : 0 < vm - b := sub_pos.mpr hb_lt
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < 1 / (4 * sigma)), steadyStateDist_def,
      abs_of_pos (mul_pos hsub_pos (mul_pos hN_pos (unnormSteadyStateDist_pos hb_sym))),
      ← steadyStateDist_def, hW_sub_eq b hb_sym,
      show Real.exp (-effectivePotential sigma lam b) =
        (Real.exp (-effectivePotential sigma lam b) * (sigma ^ 2 - Real.tan b ^ 2)⁻¹) *
          (sigma ^ 2 - Real.tan b ^ 2) by field_simp [hsub_pos.ne'],
      exp_neg_effectivePotential_mul_inv_rpow (lam := lam) hsigma hb_sym]
    have hfactor : Real.rpow (sigma ^ 2) (-boundaryExponent sigma lam) *
        (sigma ^ 2 - Real.tan b ^ 2) ^ (boundaryExponent sigma lam - 1) *
        (1 + Real.tan b ^ 2) ^ (-boundaryExponent sigma lam) * (sigma ^ 2 - Real.tan b ^ 2) =
        (sigma ^ 2) ^ (-α) * (1 + Real.tan b ^ 2) ^ (-α) * (sigma ^ 2 - Real.tan b ^ 2) ^ α := by
      change (sigma ^ 2) ^ (-α) * (sigma ^ 2 - Real.tan b ^ 2) ^ (α - 1) *
          (1 + Real.tan b ^ 2) ^ (-α) * (sigma ^ 2 - Real.tan b ^ 2) =
        (sigma ^ 2) ^ (-α) * (1 + Real.tan b ^ 2) ^ (-α) * (sigma ^ 2 - Real.tan b ^ 2) ^ α
      calc _ = (sigma ^ 2) ^ (-α) * (1 + Real.tan b ^ 2) ^ (-α) *
              ((sigma ^ 2 - Real.tan b ^ 2) ^ (α - 1) * (sigma ^ 2 - Real.tan b ^ 2)) := by ring
        _ = _ := by rw [rpow_sub_one_mul_self hsub_pos]
    rw [hfactor]
    have hS_le := hS_log_bnd b hb_half
    have hD_le := hD_bdd b hb_half
    have hexp_bnd : (sigma ^ 2) ^ (-α) * (1 + Real.tan b ^ 2) ^ (-α) *
        (sigma ^ 2 - Real.tan b ^ 2) ^ α ≤
        (sigma ^ 2) ^ (-α) * (2 * sigma * (1 + sigma ^ 2)) ^ α * (vm - b) ^ α :=
      (mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))
        (Real.rpow_nonneg (sq_nonneg sigma) _))
        ((Real.rpow_le_rpow hsub_pos.le (sub_tan_two_sided_of_mem_Ioo hsigma hb_half).2
          hα_pos.le).trans_eq (Real.mul_rpow (by positivity) hvm_b.le))
        (Real.rpow_nonneg hsub_pos.le _) (by positivity)).trans_eq (by ring)
    have hprod_nn : 0 ≤ (M_S * Real.log (vm / (vm - b))) * M_D :=
      mul_nonneg (le_trans (abs_nonneg _) hS_le) (le_trans (abs_nonneg _) hD_le)
    have hprod_le : |S b| * |D b| * (normalizationConst sigma lam * (sigma ^ 2) ^ α *
          ((sigma ^ 2) ^ (-α) * (1 + Real.tan b ^ 2) ^ (-α) * (sigma ^ 2 - Real.tan b ^ 2) ^ α)) ≤
        (M_S * Real.log (vm / (vm - b))) * M_D * (normalizationConst sigma lam *
          (sigma ^ 2) ^ α * ((sigma ^ 2) ^ (-α) * (2 * sigma * (1 + sigma ^ 2)) ^ α *
            (vm - b) ^ α)) :=
      mul_le_mul (mul_le_mul hS_le hD_le (abs_nonneg _)
        (mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hvm_b).mpr
          (sub_le_self vm hb_gt.le)))))
        (mul_le_mul_of_nonneg_left hexp_bnd
          (mul_nonneg hN_pos.le (Real.rpow_nonneg (sq_nonneg sigma) _)))
        (by positivity) hprod_nn
    exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq
      (by dsimp only [C_bnd]; ring)
  have hibp_int : ∀ b ∈ Ioo 0 vm,
      (∫ v in Ioo 0 b, (lam / 2) * D v ^ 2 * steadyStateDist sigma lam v) -
        (∫ v in Ioo 0 b, K v) =
        (1 / (4 * sigma)) * (S b * D b *
          ((sigma ^ 2 - Real.tan b ^ 2) * steadyStateDist sigma lam b)) :=
    fun b hb ↦ by
      have hcont_anti : ContinuousOn (fun u ↦ (1 / (4 * sigma)) * (S u * D u *
          ((sigma ^ 2 - Real.tan u ^ 2) * steadyStateDist sigma lam u))) (Icc 0 b) :=
        (continuousOn_const.mul ((hS_cont.mul hD_cont).mul ((continuousOn_const.sub
          (fun v hv ↦ ((Real.continuousAt_tan.mpr (cos_ne_zero_of_mem_Ioo hv)).pow
            2).continuousWithinAt)).mul hW_cont))).mono (hsub_Icc_0 hb.2)
      have hcont_rhs : ContinuousOn
          (fun v ↦ (lam / 2) * D v ^ 2 * steadyStateDist sigma lam v - K v) (Icc 0 b) :=
        (((continuousOn_const.mul (hD_cont.pow 2)).mul hW_cont).sub hK_cont).mono (hsub_Icc_0 hb.2)
      rw [← uIcc_of_le hb.1.le] at hcont_rhs
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le hcont_anti
        (fun v hv ↦ hibp_deriv v (hsub_Icc_0 hb.2 ⟨hv.1.le, hv.2.le⟩)) hcont_rhs.intervalIntegrable
      rwa [hS0, zero_mul, zero_mul, mul_zero, sub_zero, intervalIntegral.integral_of_le hb.1.le,
        integral_Ioc_eq_integral_Ioo,
        integral_sub (hint_D_sq_W.mono_set (Ioo_subset_Ioo_right hb.2.le))
          (hint_K_pos.mono_set (Ioo_subset_Ioo_right hb.2.le))] at hint
  have hdiff_zero := tendsto_nhds_unique (((tendsto_setIntegral_Ioo_right hvm_pos hint_D_sq_W).sub
    (tendsto_setIntegral_Ioo_right hvm_pos hint_K_pos)).congr' (Filter.Eventually.mono
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hvm_pos)))
      fun b hb ↦ hibp_int b ⟨hb.2, hb.1⟩)) hbnd_term_tendsto
  have hhalf_eq : ∫ v in Ioo 0 vm, K v =
      ∫ v in Ioo 0 vm, (lam / 2) * D v ^ 2 * steadyStateDist sigma lam v := by linarith
  have hright_eq : ∫ v in Ioo 0 vm, (lam / 2) * D v ^ 2 * steadyStateDist sigma lam v =
      (1 / 2) * effectiveDiffusionCoeff sigma lam := by
    rw [setIntegral_congr_fun measurableSet_Ioo hD_sq_W_eq, integral_const_mul,
      effectiveDiffusionCoeff_def]; dsimp only [vm]; ring
  rw [hK_symm, hhalf_eq, hright_eq]; ring

/-! ### Small-strength Newtonian limit `D_eff / (sigma² / (2 * lam)) → 1` -/

private lemma image_arctan_mul_Ioo {sigma a : ℝ} (hsigma : 0 < sigma) (_ha : a < 1) :
    (fun t ↦ Real.arctan (sigma * t)) '' Ioo a 1 =
      Ioo (Real.arctan (sigma * a)) (maxVelocity sigma) := by
  ext y; simp only [mem_image, mem_Ioo]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ⟨hta, ht1⟩, rfl⟩
    exact ⟨Real.arctan_strictMono (mul_lt_mul_of_pos_left hta hsigma),
      by simpa [maxVelocity_def] using Real.arctan_strictMono (by nlinarith : sigma * t < sigma)⟩
  · rintro ⟨hya, hy1⟩
    have hya_lo : -(Real.pi / 2) < y := lt_trans (Real.neg_pi_div_two_lt_arctan _) hya
    have hy1_hi : y < Real.pi / 2 := lt_trans hy1 (maxVelocity_lt_half_pi sigma)
    have htan_lo : sigma * a < Real.tan y := by
      simpa using Real.tan_lt_tan_of_lt_of_lt_pi_div_two
        (Real.neg_pi_div_two_lt_arctan _) hy1_hi hya
    have htan_hi : Real.tan y < sigma := by
      simpa [tan_maxVelocity] using Real.tan_lt_tan_of_lt_of_lt_pi_div_two
        hya_lo (maxVelocity_lt_half_pi sigma) hy1
    exact ⟨Real.tan y / sigma, ⟨(lt_div_iff₀ hsigma).mpr (by linarith),
      (div_lt_one hsigma).mpr htan_hi⟩,
      by rw [mul_div_cancel₀ _ hsigma.ne', Real.arctan_tan hya_lo hy1_hi]⟩

private lemma hasDerivAt_arctan_mul (sigma t : ℝ) :
    HasDerivAt (fun u ↦ Real.arctan (sigma * u)) (sigma / (1 + sigma ^ 2 * t ^ 2)) t :=
  (by simpa using (hasDerivAt_id t).const_mul sigma : HasDerivAt (fun u ↦ sigma * u) sigma t)
    |>.arctan.congr_deriv (by ring)

private lemma arctan_mul_injOn {sigma : ℝ} (hsigma : 0 < sigma) :
    InjOn (fun t ↦ Real.arctan (sigma * t)) (Ioo 0 1) :=
  (Real.arctan_injective.comp (mul_right_injective₀ hsigma.ne')).injOn

private lemma arctan_div_bounds {sigma t : ℝ} (hsigma : 0 < sigma) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (1 + sigma ^ 2)⁻¹ ≤ Real.arctan (sigma * t) / sigma ∧
      Real.arctan (sigma * t) / sigma ≤ t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun u ↦ (1 + u ^ 2)⁻¹)
    (mul_pos hsigma ht_pos) Real.continuous_arctan.continuousOn
    (fun u _ ↦ by simpa [one_div] using Real.hasDerivAt_arctan u)
  rw [Real.arctan_zero, sub_zero, sub_zero] at hslope
  have hc_sq : c ^ 2 ≤ sigma ^ 2 := by
    nlinarith [hc.1, hc.2, mul_le_mul_of_nonneg_left ht1 hsigma.le]
  rw [show Real.arctan (sigma * t) / sigma = t * (Real.arctan (sigma * t) / (sigma * t)) by
    field_simp [hsigma.ne', ht_pos.ne'], ← hslope]
  exact ⟨mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (by linarith)) ht0,
    (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by linarith [sq_nonneg c])) ht0).trans_eq
      (mul_one t)⟩

private lemma rpow_one_add_sq_nonpos_bounds {sigma t p : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : p ≤ 0) :
    (1 + sigma ^ 2) ^ p ≤ (1 + sigma ^ 2 * t ^ 2) ^ p ∧ (1 + sigma ^ 2 * t ^ 2) ^ p ≤ 1 := by
  have ht_sq : t ^ 2 ≤ 1 := by nlinarith
  exact ⟨Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg sigma, ht_sq]) hp,
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg sigma, sq_nonneg t]) hp⟩

private lemma integrableOn_one_sub_sq_rpow {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (α - 1)) (Ioo 0 1) := by
  have haes : AEStronglyMeasurable
      (fun r : ℝ ↦ (1 - r ^ 2) ^ (α - 1)) (volume.restrict (Ioo 0 1)) :=
    ContinuousOn.aestronglyMeasurable
      (fun r hr ↦ ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
        (Or.inl (by nlinarith [hr.1, hr.2] : 1 - r ^ 2 ≠ 0))).continuousWithinAt)
      measurableSet_Ioo
  by_cases hα1 : 1 ≤ α
  · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono' haes ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hpos : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos _)]
    exact Real.rpow_le_one hpos (by nlinarith [hr.1, hr.2]) (sub_nonneg.mpr hα1)
  · push Not at hα1
    have h1r : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (α - 1)) (Ioo 0 1) := by
      simpa [sub_self] using integrableOn_sub_left_rpow (c := 1) (b := 1) zero_lt_one hα
    refine h1r.mono' haes ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact Real.rpow_le_rpow_of_nonpos
      (sub_pos.mpr hr.2) (by nlinarith [hr.1, hr.2]) (sub_nonpos.mpr hα1.le)

private lemma integral_one_sub_sq_rpow_pos {α : ℝ} (hα : 0 < α) :
    0 < ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (α - 1) := by
  rw [integral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_one_sub_sq_rpow hα),
    Measure.restrict_apply' measurableSet_Ioo]
  · have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun r : ℝ ↦ (1 - r ^ 2) ^ (α - 1)) ∩ Ioo 0 1 := fun r hr ↦
      ⟨Function.mem_support.mpr (Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _).ne', hr⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _

private lemma integral_mul_one_sub_sq_rpow_tail {s α : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hα : 0 < α) :
    ∫ t in Ioo s 1, t * (1 - t ^ 2) ^ (α - 1) = (1 - s ^ 2) ^ α / (2 * α) := by
  have hint_full : IntegrableOn (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (α - 1)) (Ioo s 1) :=
    ((integrableOn_one_sub_sq_rpow hα).mono_set (Ioo_subset_Ioo_left hs0)).bdd_mul
      (c := 1) continuous_id.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [ht.1], ht.2.le⟩)
  have hftc : ∀ b ∈ Ioo s 1, ∫ t in Ioo s b, t * (1 - t ^ 2) ^ (α - 1) =
      (1 - s ^ 2) ^ α / (2 * α) - (1 - b ^ 2) ^ α / (2 * α) := fun b hb ↦ by
    have hcont_anti : ContinuousOn
        (fun u : ℝ ↦ -((1 - u ^ 2) ^ α / (2 * α))) (Icc s b) := fun t ht ↦
      ((((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
        (Or.inl (by nlinarith [hs0, ht.1, ht.2, hb.2] : 1 - t ^ 2 ≠ 0))).div_const
          (2 * α)).neg).continuousWithinAt
    have hcont : ContinuousOn (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (α - 1)) (Icc s b) := fun t ht ↦
      (continuousAt_id.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
        (Or.inl (by nlinarith [hs0, ht.1, ht.2, hb.2] : 1 - t ^ 2 ≠ 0)))).continuousWithinAt
    rw [← uIcc_of_le hb.1.le] at hcont
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le hcont_anti
      (fun t ht ↦ by
        have hpos : 0 < 1 - t ^ 2 := by nlinarith [hs0, ht.1, ht.2, hb.2]
        have hbase : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t := by
          simpa using ((hasDerivAt_id t).pow 2).const_sub (1 : ℝ)
        refine (((hbase.rpow_const (Or.inl hpos.ne')).div_const (2 * α)).neg).congr_deriv ?_
        field_simp [hα.ne']) hcont.intervalIntegrable
    rw [intervalIntegral.integral_of_le hb.1.le, integral_Ioc_eq_integral_Ioo] at hint; linarith
  have hlim_b : Tendsto (fun b : ℝ ↦ (1 - s ^ 2) ^ α / (2 * α) - (1 - b ^ 2) ^ α / (2 * α))
      (nhdsWithin 1 (Iio 1)) (nhds ((1 - s ^ 2) ^ α / (2 * α))) := by
    have hbase : ContinuousAt (fun b : ℝ ↦ (1 - b ^ 2) ^ α) 1 :=
      ContinuousAt.rpow_const (continuousAt_const.sub (continuousAt_id.pow 2)) (Or.inr hα.le)
    rw [ContinuousAt] at hbase; simp only [one_pow, sub_self, Real.zero_rpow hα.ne'] at hbase
    simpa using tendsto_const_nhds.sub ((hbase.mono_left nhdsWithin_le_nhds).div_const (2 * α))
  exact tendsto_nhds_unique ((tendsto_setIntegral_Ioo_right hs1 hint_full).congr'
    (Filter.Eventually.mono (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hs1)))
      fun b hb ↦ hftc b ⟨hb.2, hb.1⟩)) hlim_b

private lemma arctan_mul_mem_Ioo {sigma t : ℝ} (hsigma : 0 < sigma) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.arctan (sigma * t) ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma) :=
  half_Ioo_subset_symm hsigma (by
    rw [← (by simpa using image_arctan_mul_Ioo hsigma zero_lt_one :
      (fun u ↦ Real.arctan (sigma * u)) '' Ioo (0 : ℝ) 1 = Ioo 0 (maxVelocity sigma))]
    exact mem_image_of_mem _ ht)

private lemma neg_sub_arctan_mul {sigma lam t : ℝ} (hsigma : 0 < sigma) (ht : t ∈ Ioo (0 : ℝ) 1) :
    let α := boundaryExponent sigma lam
    (sigma / (1 + sigma ^ 2 * t ^ 2)) *
      (Real.exp (-effectivePotential sigma lam (Real.arctan (sigma * t))) *
        (sigma ^ 2 - Real.tan (Real.arctan (sigma * t)) ^ 2)⁻¹) =
      sigma⁻¹ * ((1 - t ^ 2) ^ (α - 1) * (1 + sigma ^ 2 * t ^ 2) ^ (-α - 1)) := by
  intro α
  have hsig2 : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1st : 0 < 1 + sigma ^ 2 * t ^ 2 := by positivity
  rw [exp_neg_effectivePotential_mul_inv_rpow hsigma (arctan_mul_mem_Ioo hsigma ht),
    Real.tan_arctan,
    show sigma ^ 2 - (sigma * t) ^ 2 = sigma ^ 2 * (1 - t ^ 2) by ring,
    show 1 + (sigma * t) ^ 2 = 1 + sigma ^ 2 * t ^ 2 by ring,
    Real.mul_rpow hsig2.le h1t.le, div_eq_mul_inv, ← Real.rpow_neg_one (1 + sigma ^ 2 * t ^ 2)]
  calc (sigma * (1 + sigma ^ 2 * t ^ 2) ^ (-1 : ℝ)) *
        ((sigma ^ 2) ^ (-α) * ((sigma ^ 2) ^ (α - 1) * (1 - t ^ 2) ^ (α - 1)) *
          (1 + sigma ^ 2 * t ^ 2) ^ (-α))
      = (sigma * ((sigma ^ 2) ^ (-α) * (sigma ^ 2) ^ (α - 1))) *
          ((1 - t ^ 2) ^ (α - 1) *
            ((1 + sigma ^ 2 * t ^ 2) ^ (-1 : ℝ) * (1 + sigma ^ 2 * t ^ 2) ^ (-α))) := by ring
    _ = _ := by
        rw [← Real.rpow_add hsig2, show -α + (α - 1) = -1 by ring, Real.rpow_neg_one,
          ← Real.rpow_add h1st, show (-1 : ℝ) + -α = -α - 1 by ring]; field_simp [hsigma.ne']

private lemma pos_sub_arctan_mul {sigma lam s : ℝ} (hsigma : 0 < sigma) (hs : s ∈ Ioo (0 : ℝ) 1) :
    let α := boundaryExponent sigma lam
    (sigma / (1 + sigma ^ 2 * s ^ 2)) *
      (Real.exp (effectivePotential sigma lam (Real.arctan (sigma * s))) *
        (sigma ^ 2 - Real.tan (Real.arctan (sigma * s)) ^ 2)⁻¹) =
      sigma⁻¹ * ((1 - s ^ 2) ^ (-α - 1) * (1 + sigma ^ 2 * s ^ 2) ^ (α - 1)) := by
  intro α
  have hsig2 : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h1ss : 0 < 1 + sigma ^ 2 * s ^ 2 := by positivity
  rw [exp_pos_effectivePotential_mul_inv_eq hsigma (arctan_mul_mem_Ioo hsigma hs), Real.tan_arctan,
    show sigma ^ 2 - (sigma * s) ^ 2 = sigma ^ 2 * (1 - s ^ 2) by ring,
    show 1 + (sigma * s) ^ 2 = 1 + sigma ^ 2 * s ^ 2 by ring,
    Real.mul_rpow hsig2.le h1s.le, div_eq_mul_inv, ← Real.rpow_neg_one (1 + sigma ^ 2 * s ^ 2)]
  calc (sigma * (1 + sigma ^ 2 * s ^ 2) ^ (-1 : ℝ)) *
        ((sigma ^ 2) ^ α * (1 + sigma ^ 2 * s ^ 2) ^ α *
          ((sigma ^ 2) ^ (-α - 1) * (1 - s ^ 2) ^ (-α - 1)))
      = (sigma * ((sigma ^ 2) ^ α * (sigma ^ 2) ^ (-α - 1))) *
          ((1 - s ^ 2) ^ (-α - 1) *
            ((1 + sigma ^ 2 * s ^ 2) ^ (-1 : ℝ) * (1 + sigma ^ 2 * s ^ 2) ^ α)) := by ring
    _ = _ := by
        rw [← Real.rpow_add hsig2, show α + (-α - 1) = -1 by ring, Real.rpow_neg_one,
          ← Real.rpow_add h1ss, show (-1 : ℝ) + α = α - 1 by ring]; field_simp [hsigma.ne']

private lemma effectiveDiffusionCoeff_ratio_bounds {sigma lam : ℝ}
    (hsigma : 0 < sigma) (hlam : 0 < lam) :
    (1 + sigma ^ 2) ^ (-3 * lam - 3) ≤
        effectiveDiffusionCoeff sigma lam / (sigma ^ 2 / (2 * lam)) ∧
      effectiveDiffusionCoeff sigma lam / (sigma ^ 2 / (2 * lam)) ≤
        (1 + sigma ^ 2) ^ (2 * lam + 3) := by
  set α := boundaryExponent sigma lam
  have hα_pos : 0 < α := div_pos hlam (by positivity)
  have hα_le : α ≤ lam := div_le_self hlam.le (by nlinarith [sq_pos_of_pos hsigma])
  have h1s_ge1 : 1 ≤ 1 + sigma ^ 2 := by nlinarith [sq_pos_of_pos hsigma]
  have h1s_pos : 0 < 1 + sigma ^ 2 := by positivity
  set B : ℝ := ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (α - 1)
  have hint_B := integrableOn_one_sub_sq_rpow hα_pos
  have hB_pos : 0 < B := integral_one_sub_sq_rpow_pos hα_pos
  have himg0 : (fun t ↦ Real.arctan (sigma * t)) '' Ioo (0 : ℝ) 1 =
      Ioo 0 (maxVelocity sigma) := by simpa using image_arctan_mul_Ioo hsigma zero_lt_one
  have hderiv_map : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun u ↦ Real.arctan (sigma * u))
      (sigma / (1 + sigma ^ 2 * t ^ 2)) (Ioo 0 1) t :=
    fun t _ ↦ (hasDerivAt_arctan_mul sigma t).hasDerivWithinAt
  have haes_1ss : ∀ {s : Set ℝ} {p : ℝ}, MeasurableSet s → AEStronglyMeasurable
      (fun r : ℝ ↦ (1 + sigma ^ 2 * r ^ 2) ^ p) (volume.restrict s) := fun {s p} hs_meas ↦
    ContinuousOn.aestronglyMeasurable (fun r _ ↦
      ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).rpow_const
        (Or.inl (by nlinarith [sq_nonneg sigma, sq_nonneg r] :
          1 + sigma ^ 2 * r ^ 2 ≠ 0))).continuousWithinAt) hs_meas
  set den : ℝ := ∫ z in Ioo 0 (maxVelocity sigma),
    Real.exp (-effectivePotential sigma lam z) * (sigma ^ 2 - Real.tan z ^ 2)⁻¹
  set num : ℝ := ∫ x in Ioo 0 (maxVelocity sigma),
    Real.exp (effectivePotential sigma lam x) * (sigma ^ 2 - Real.tan x ^ 2)⁻¹ *
      (∫ y in Ioo x (maxVelocity sigma),
        y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2
  have hden_bnds : sigma⁻¹ * (1 + sigma ^ 2) ^ (-α - 1) * B ≤ den ∧ den ≤ sigma⁻¹ * B := by
    have hint_r : IntegrableOn
        (fun r : ℝ ↦ (1 - r ^ 2) ^ (α - 1) * (1 + sigma ^ 2 * r ^ 2) ^ (-α - 1)) (Ioo 0 1) :=
      IntegrableOn.congr_fun
        (hint_B.bdd_mul (c := 1) (haes_1ss measurableSet_Ioo (p := -α - 1)) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          exact (rpow_one_add_sq_nonpos_bounds hr.1.le hr.2.le (by linarith)).2))
        (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo
    dsimp only [den]
    rw [← himg0, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv_map
        (arctan_mul_injOn hsigma), setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < sigma / (1 + sigma ^ 2 * r ^ 2))]
        exact neg_sub_arctan_mul hsigma hr, integral_const_mul]
    refine ⟨?_, mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hint_r hint_B measurableSet_Ioo fun r hr ↦
        mul_le_of_le_one_right (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)
          (rpow_one_add_sq_nonpos_bounds hr.1.le hr.2.le (by linarith)).2)
      (inv_nonneg.mpr hsigma.le)⟩
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp only [B]; rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_B.const_mul _) hint_r measurableSet_Ioo fun r hr ↦ ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left
      (rpow_one_add_sq_nonpos_bounds hr.1.le hr.2.le (by linarith)).1
      (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)
  have hin_bnds : ∀ s ∈ Ioo (0 : ℝ) 1,
      (1 + sigma ^ 2) ^ (-α - 2) * ((1 - s ^ 2) ^ α / (2 * α)) ≤
        (∫ y in Ioo (Real.arctan (sigma * s)) (maxVelocity sigma),
          y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ∧
      (∫ y in Ioo (Real.arctan (sigma * s)) (maxVelocity sigma),
          y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ≤
        (1 - s ^ 2) ^ α / (2 * α) := by
    intro s hs
    rw [← image_arctan_mul_Ioo hsigma hs.2,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun t _ ↦ (hasDerivAt_arctan_mul sigma t).hasDerivWithinAt)
        ((arctan_mul_injOn hsigma).mono (Ioo_subset_Ioo_left hs.1.le)),
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [smul_eq_mul, abs_of_pos (by positivity : 0 < sigma / (1 + sigma ^ 2 * t ^ 2)),
          show (sigma / (1 + sigma ^ 2 * t ^ 2)) * (Real.arctan (sigma * t) *
            Real.exp (-effectivePotential sigma lam (Real.arctan (sigma * t))) *
            (sigma ^ 2 - Real.tan (Real.arctan (sigma * t)) ^ 2)⁻¹) = Real.arctan (sigma * t) *
            ((sigma / (1 + sigma ^ 2 * t ^ 2)) *
              (Real.exp (-effectivePotential sigma lam (Real.arctan (sigma * t))) *
                (sigma ^ 2 - Real.tan (Real.arctan (sigma * t)) ^ 2)⁻¹)) by ring,
          neg_sub_arctan_mul (lam := lam) hsigma ⟨lt_trans hs.1 ht.1, ht.2⟩]]
    have hint_t : IntegrableOn (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (α - 1)) (Ioo s 1) :=
      ((hint_B.mono_set (Ioo_subset_Ioo_left hs.1.le)).bdd_mul (c := 1)
        continuous_id.aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hs.1, ht.1], ht.2.le⟩))
    have hint_m : IntegrableOn (fun x : ℝ ↦ Real.arctan (sigma * x) * (sigma⁻¹ *
        ((1 - x ^ 2) ^ (boundaryExponent sigma lam - 1) *
          (1 + sigma ^ 2 * x ^ 2) ^ (-boundaryExponent sigma lam - 1)))) (Ioo s 1) :=
      IntegrableOn.congr_fun ((hint_B.mono_set (Ioo_subset_Ioo_left hs.1.le)).bdd_mul (c := 1)
        (((Real.continuous_arctan.comp ((continuous_const (y := sigma)).mul
          continuous_id)).div_const sigma).aestronglyMeasurable.mul
          (haes_1ss measurableSet_Ioo (p := -α - 1))) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hs.1 ht.1, ht.2⟩
          obtain ⟨hlow_a, hupp_a⟩ := arctan_div_bounds hsigma ht01.1.le ht01.2.le
          dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
          rw [Real.norm_of_nonneg (mul_nonneg
            (le_trans (mul_nonneg ht01.1.le (by positivity)) hlow_a)
            (Real.rpow_nonneg (by positivity) _))]
          exact (mul_le_mul hupp_a
            (rpow_one_add_sq_nonpos_bounds ht01.1.le ht01.2.le
              (by linarith [hα_pos] : -α - 1 ≤ 0)).2
            (Real.rpow_nonneg (by positivity) _) ht01.1.le).trans (by linarith [ht01.2])))
        (fun t _ ↦ by dsimp only [Pi.mul_apply, Function.comp_apply, id_eq, α]; ring)
        measurableSet_Ioo
    rw [← integral_mul_one_sub_sq_rpow_tail hs.1.le hs.2 hα_pos]
    refine ⟨?_, setIntegral_mono_on hint_m hint_t measurableSet_Ioo fun t ht ↦ ?_⟩
    · rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_t.const_mul _) hint_m measurableSet_Ioo fun t ht ↦ ?_
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hs.1 ht.1, ht.2⟩
      obtain ⟨hlow_a, _⟩ := arctan_div_bounds hsigma ht01.1.le ht01.2.le
      rw [show (1 + sigma ^ 2) ^ (-α - 2) = (1 + sigma ^ 2)⁻¹ * (1 + sigma ^ 2) ^ (-α - 1) by
        rw [← Real.rpow_neg_one, ← Real.rpow_add h1s_pos]; ring_nf]
      calc (1 + sigma ^ 2)⁻¹ * (1 + sigma ^ 2) ^ (-α - 1) * (t * (1 - t ^ 2) ^ (α - 1))
          = t * (1 + sigma ^ 2)⁻¹ * (1 + sigma ^ 2) ^ (-α - 1) * (1 - t ^ 2) ^ (α - 1) := by
            ring
        _ ≤ Real.arctan (sigma * t) / sigma *
              (1 + sigma ^ 2 * t ^ 2) ^ (-boundaryExponent sigma lam - 1) *
              (1 - t ^ 2) ^ (boundaryExponent sigma lam - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hlow_a
              (rpow_one_add_sq_nonpos_bounds ht01.1.le ht01.2.le
                (by linarith [hα_pos] : -α - 1 ≤ 0)).1
              (Real.rpow_nonneg h1s_pos.le _)
              (le_trans (mul_nonneg ht01.1.le (by positivity)) hlow_a))
              (Real.rpow_nonneg (by nlinarith [ht01.1, ht01.2] : 0 ≤ 1 - t ^ 2) (α - 1))
        _ = Real.arctan (sigma * t) * (sigma⁻¹ *
              ((1 - t ^ 2) ^ (boundaryExponent sigma lam - 1) *
                (1 + sigma ^ 2 * t ^ 2) ^ (-boundaryExponent sigma lam - 1))) := by
            rw [div_eq_mul_inv]; ring
    · have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hs.1 ht.1, ht.2⟩
      obtain ⟨_, hupp_a⟩ := arctan_div_bounds hsigma ht01.1.le ht01.2.le
      calc Real.arctan (sigma * t) * (sigma⁻¹ *
              ((1 - t ^ 2) ^ (boundaryExponent sigma lam - 1) *
                (1 + sigma ^ 2 * t ^ 2) ^ (-boundaryExponent sigma lam - 1)))
          = Real.arctan (sigma * t) / sigma *
              (1 + sigma ^ 2 * t ^ 2) ^ (-α - 1) * (1 - t ^ 2) ^ (α - 1) := by
            dsimp [α]; rw [div_eq_mul_inv]; ring
        _ ≤ t * 1 * (1 - t ^ 2) ^ (boundaryExponent sigma lam - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hupp_a
              (rpow_one_add_sq_nonpos_bounds ht01.1.le ht01.2.le
                (by linarith [hα_pos] : -α - 1 ≤ 0)).2
              (Real.rpow_nonneg (by positivity) _) ht01.1.le)
              (Real.rpow_nonneg (by nlinarith [ht01.1, ht01.2] : 0 ≤ 1 - t ^ 2) (α - 1))
        _ = t * (1 - t ^ 2) ^ (α - 1) := by dsimp [α]; ring
  have hnum_bnds : (sigma⁻¹ * (1 + sigma ^ 2) ^ (-3 * α - 5) / (4 * α ^ 2)) * B ≤ num ∧
      num ≤ (sigma⁻¹ * (1 + sigma ^ 2) ^ α / (4 * α ^ 2)) * B := by
    have hpt_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
        |sigma / (1 + sigma ^ 2 * s ^ 2)| •
          (Real.exp (effectivePotential sigma lam (Real.arctan (sigma * s))) *
            (sigma ^ 2 - Real.tan (Real.arctan (sigma * s)) ^ 2)⁻¹ *
            (∫ y in Ioo (Real.arctan (sigma * s)) (maxVelocity sigma),
              y * Real.exp (-effectivePotential sigma lam y) *
                (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2) =
        sigma⁻¹ * ((1 - s ^ 2) ^ (-α - 1) * (1 + sigma ^ 2 * s ^ 2) ^ (α - 1)) *
          (∫ y in Ioo (Real.arctan (sigma * s)) (maxVelocity sigma),
            y * Real.exp (-effectivePotential sigma lam y) *
              (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2 := fun s hs ↦ by
      rw [smul_eq_mul, abs_of_pos (by positivity : 0 < sigma / (1 + sigma ^ 2 * s ^ 2)),
        ← mul_assoc, pos_sub_arctan_mul hsigma hs]
    have hint_outer_s : IntegrableOn
        (fun s : ℝ ↦ sigma⁻¹ * ((1 - s ^ 2) ^ (-α - 1) * (1 + sigma ^ 2 * s ^ 2) ^ (α - 1)) *
          (∫ y in Ioo (Real.arctan (sigma * s)) (maxVelocity sigma),
            y * Real.exp (-effectivePotential sigma lam y) *
              (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2) (Ioo 0 1) := by
      have h0 := diffusion_numer_integrableOn hsigma hlam
      rw [← himg0, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        hderiv_map (arctan_mul_injOn hsigma)] at h0
      exact h0.congr_fun hpt_eq measurableSet_Ioo
    have h1ss_bnds : ∀ s ∈ Ioo (0 : ℝ) 1, (1 + sigma ^ 2) ^ (-α - 1) ≤
        (1 + sigma ^ 2 * s ^ 2) ^ (α - 1) ∧ (1 + sigma ^ 2 * s ^ 2) ^ (α - 1) ≤
        (1 + sigma ^ 2) ^ α := fun s hs ↦ by
      have h1ss_ge1 : 1 ≤ 1 + sigma ^ 2 * s ^ 2 := by nlinarith [hs.1, sq_nonneg sigma]
      have hs_sq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      have h1ss_le : 1 + sigma ^ 2 * s ^ 2 ≤ 1 + sigma ^ 2 := by nlinarith [sq_pos_of_pos hsigma]
      by_cases hα1 : 1 ≤ α
      · exact ⟨(Real.rpow_le_one_of_one_le_of_nonpos h1s_ge1 (by linarith)).trans
          (Real.one_le_rpow h1ss_ge1 (sub_nonneg.mpr hα1)),
          (Real.rpow_le_rpow (by positivity) h1ss_le (sub_nonneg.mpr hα1)).trans
            (Real.rpow_le_rpow_of_exponent_le h1s_ge1 (by linarith))⟩
      · push Not at hα1
        exact ⟨(Real.rpow_le_rpow_of_exponent_le h1s_ge1 (by linarith)).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity) h1ss_le (sub_nonpos.mpr hα1.le)),
          (Real.rpow_le_one_of_one_le_of_nonpos h1ss_ge1 (sub_nonpos.mpr hα1.le)).trans
            (Real.one_le_rpow h1s_ge1 hα_pos.le)⟩
    have hpow_comb : ∀ {u : ℝ}, 0 < u → u ^ (-α - 1) * (u ^ α) ^ 2 = u ^ (α - 1) := fun {u} hu ↦ by
      rw [sq, ← mul_assoc, ← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
    have h1s_nn : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → 0 ≤ 1 - s ^ 2 := fun hs ↦ by nlinarith [hs.1, hs.2]
    dsimp only [num]
    rw [← himg0, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv_map
      (arctan_mul_injOn hsigma), setIntegral_congr_fun measurableSet_Ioo hpt_eq]
    dsimp only [B]; rw [← integral_const_mul, ← integral_const_mul]
    refine ⟨setIntegral_mono_on (hint_B.const_mul _) hint_outer_s measurableSet_Ioo fun s hs ↦ ?_,
      setIntegral_mono_on hint_outer_s (hint_B.const_mul _) measurableSet_Ioo fun s hs ↦ ?_⟩
    · have h1s_exp : (1 + sigma ^ 2) ^ (-α - 1) * ((1 + sigma ^ 2) ^ (-α - 2)) ^ 2 =
          (1 + sigma ^ 2) ^ (-3 * α - 5) := by
        rw [pow_two ((1 + sigma ^ 2) ^ (-α - 2)), ← mul_assoc,
          ← Real.rpow_add h1s_pos, ← Real.rpow_add h1s_pos]; congr 1; ring
      refine Eq.trans_le ?_ (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h1ss_bnds s hs).1 (Real.rpow_nonneg (h1s_nn hs) _)) (by positivity))
        (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg h1s_pos.le _)
          (div_nonneg (Real.rpow_nonneg (h1s_nn hs) _) (by positivity)))
          (hin_bnds s hs).1 2) (sq_nonneg _) (mul_nonneg
          (by positivity) (mul_nonneg (Real.rpow_nonneg (h1s_nn hs) _) (by positivity))))
      rw [← h1s_exp, ← hpow_comb (by nlinarith [hs.1, hs.2] : 0 < 1 - s ^ 2)]
      field_simp [hα_pos.ne']; norm_num
    · have hx_mem : Real.arctan (sigma * s) ∈ Ioo 0 (maxVelocity sigma) := by
        rw [← himg0]; exact mem_image_of_mem _ hs
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h1ss_bnds s hs).2 (Real.rpow_nonneg (h1s_nn hs) _)) (by positivity))
        (pow_le_pow_left₀ (diffusion_inner_pos hsigma hlam hx_mem).le (hin_bnds s hs).2 2)
        (sq_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (h1s_nn hs) _)
          (by positivity)))).trans_eq ?_
      rw [← hpow_comb (by nlinarith [hs.1, hs.2] : 0 < 1 - s ^ 2)]
      field_simp [hα_pos.ne']; norm_num
  have hscale : ∀ {A C : ℝ}, C ≠ 0 →
      ((2 * lam * sigma ^ 2 * ((sigma⁻¹ * A / (4 * α ^ 2)) * B)) / (sigma⁻¹ * C * B)) /
        (sigma ^ 2 / (2 * lam)) = (1 + sigma ^ 2) ^ 2 * (A * C⁻¹) := fun {A C} hC ↦ by
    have hpref : (2 * lam * sigma ^ 2 / (4 * α ^ 2)) / (sigma ^ 2 / (2 * lam)) =
        (1 + sigma ^ 2) ^ 2 := by
      dsimp only [α]; rw [boundaryExponent_def]
      field_simp [hsigma.ne', hlam.ne', h1s_pos.ne']; norm_num
    rw [show ((2 * lam * sigma ^ 2 * ((sigma⁻¹ * A / (4 * α ^ 2)) * B)) / (sigma⁻¹ * C * B)) /
        (sigma ^ 2 / (2 * lam)) =
        ((2 * lam * sigma ^ 2 / (4 * α ^ 2)) / (sigma ^ 2 / (2 * lam))) * (A * C⁻¹) by
      field_simp [inv_ne_zero hsigma.ne', hB_pos.ne', hC, hα_pos.ne', hsigma.ne', hlam.ne'], hpref]
  have hnum_nn : 0 ≤ 2 * lam * sigma ^ 2 * num :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (inv_nonneg.mpr (sub_tan_sq_pos_of_mem_Ioo (half_Ioo_subset_symm hsigma hx)).le))
        (sq_nonneg _))
  rw [effectiveDiffusionCoeff_def]
  change (1 + sigma ^ 2) ^ (-3 * lam - 3) ≤
      (2 * lam * sigma ^ 2 * num / den) / (sigma ^ 2 / (2 * lam)) ∧
    (2 * lam * sigma ^ 2 * num / den) / (sigma ^ 2 / (2 * lam)) ≤ (1 + sigma ^ 2) ^ (2 * lam + 3)
  refine ⟨?_, ?_⟩
  · refine (Real.rpow_le_rpow_of_exponent_le h1s_ge1
      (show -3 * lam - 3 ≤ -3 * α - 3 by linarith)).trans ?_
    rw [show (1 + sigma ^ 2) ^ (-3 * α - 3) =
        ((2 * lam * sigma ^ 2 * ((sigma⁻¹ * (1 + sigma ^ 2) ^ (-3 * α - 5) / (4 * α ^ 2)) * B)) /
          (sigma⁻¹ * B)) / (sigma ^ 2 / (2 * lam)) by
      have hs := hscale (A := (1 + sigma ^ 2) ^ (-3 * α - 5)) one_ne_zero
      simp only [mul_one, inv_one] at hs
      rw [hs, ← Real.rpow_natCast (1 + sigma ^ 2) 2, ← Real.rpow_add h1s_pos]
      congr 1; push_cast; ring]
    exact div_le_div_of_nonneg_right (div_le_div₀ hnum_nn
      (mul_le_mul_of_nonneg_left hnum_bnds.1 (by positivity))
      (diffusion_denom_pos hsigma hlam) (by simpa using hden_bnds.2)) (by positivity)
  · have hden_low_pos : 0 < sigma⁻¹ * (1 + sigma ^ 2) ^ (-α - 1) * B :=
      mul_pos (mul_pos (inv_pos.mpr hsigma) (Real.rpow_pos_of_pos h1s_pos _)) hB_pos
    refine (div_le_div_of_nonneg_right (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hnum_bnds.2 (by positivity))
      hden_low_pos hden_bnds.1) (by positivity)).trans ?_
    rw [show ((2 * lam * sigma ^ 2 * ((sigma⁻¹ * (1 + sigma ^ 2) ^ α / (4 * α ^ 2)) * B)) /
          (sigma⁻¹ * (1 + sigma ^ 2) ^ (-α - 1) * B)) / (sigma ^ 2 / (2 * lam)) =
        (1 + sigma ^ 2) ^ (2 * α + 3) by
      rw [hscale (Real.rpow_pos_of_pos h1s_pos _).ne', ← Real.rpow_neg h1s_pos.le,
        ← Real.rpow_natCast (1 + sigma ^ 2) 2, ← Real.rpow_add h1s_pos, ← Real.rpow_add h1s_pos]
      congr 1; push_cast; ring]
    exact Real.rpow_le_rpow_of_exponent_le h1s_ge1 (by linarith)

/-- Exact small-strength Newtonian limit `D_eff / (sigma² / (2 * lam)) → 1` as `sigma → 0⁺` for
any fixed flipping rate `0 < lam`. -/
theorem effectiveDiffusionCoeff_small_strength_limit {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun sigma ↦ effectiveDiffusionCoeff sigma lam / (sigma ^ 2 / (2 * lam)))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hbase : Tendsto (fun sigma : ℝ ↦ 1 + sigma ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hc : ContinuousAt (fun sigma : ℝ ↦ 1 + sigma ^ 2) 0 :=
      continuousAt_const.add (continuousAt_id.pow 2)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hbase.rpow_const (p := -3 * lam - 3) (Or.inl one_ne_zero))
    (by simpa using hbase.rpow_const (p := 2 * lam + 3) (Or.inl one_ne_zero))
    (Filter.Eventually.mono self_mem_nhdsWithin fun sigma hsigma ↦ by
      convert (effectiveDiffusionCoeff_ratio_bounds hsigma hlam).1 using 2; ring)
    (Filter.Eventually.mono self_mem_nhdsWithin fun sigma hsigma ↦
      (effectiveDiffusionCoeff_ratio_bounds hsigma hlam).2)

/-! ### Dichotomous noise flip transition probability (`apeqn33`) -/

/-- Nonnegativity `0 ≤ flipTransitionProb lam dt` for `0 ≤ lam` and `0 ≤ dt`. -/
theorem flipTransitionProb_nonneg {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) :
    0 ≤ flipTransitionProb lam dt := by
  rw [flipTransitionProb_def]; linarith [Real.exp_le_one_iff.mpr (by nlinarith : -2 * lam * dt ≤ 0)]

/-- Strict positivity `0 < flipTransitionProb lam dt` for `0 < lam` and `0 < dt`. -/
theorem flipTransitionProb_pos {lam dt : ℝ} (hlam : 0 < lam) (hdt : 0 < dt) :
    0 < flipTransitionProb lam dt := by
  rw [flipTransitionProb_def]; linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -2 * lam * dt < 0)]

/-- Strict upper bound `flipTransitionProb lam dt < 1 / 2` for `0 < lam` and `0 < dt`. -/
theorem flipTransitionProb_lt_half {lam dt : ℝ} (hlam : 0 < lam) (hdt : 0 < dt) :
    flipTransitionProb lam dt < 1 / 2 := by
  have hldt : 0 < 2 * lam * dt := by positivity
  rw [flipTransitionProb_def]; linarith [Real.exp_pos (-2 * lam * dt), hldt]

/-- Small-step asymptotic equivalence `flipTransitionProb lam dt ~ lam * dt` as `dt → 0⁺` for
`0 < lam`. -/
theorem flipTransitionProb_asymp {lam : ℝ} (hlam : 0 < lam) :
    flipTransitionProb lam ~[nhdsWithin 0 (Ioi 0)] fun dt ↦ lam * dt := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (Filter.Eventually.mono self_mem_nhdsWithin fun dt hdt ↦ mul_ne_zero hlam.ne' hdt.ne')]
  have hslope := ((by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * lam)).exp :
    HasDerivAt (fun dt : ℝ ↦ Real.exp (-2 * lam * dt)) (-2 * lam) 0).tendsto_slope_zero).mono_left
      (nhdsWithin_mono 0 (fun _ (hx : _ ∈ Ioi 0) ↦ hx.ne'))
  simp only [zero_add] at hslope
  have hrew : (fun dt : ℝ ↦ -(dt⁻¹ • (Real.exp (-2 * lam * dt) - Real.exp (-2 * lam * 0))) /
      (2 * lam)) =ᶠ[nhdsWithin 0 (Ioi 0)] fun dt : ℝ ↦ flipTransitionProb lam dt / (lam * dt) := by
    filter_upwards [self_mem_nhdsWithin] with dt hdt
    rw [flipTransitionProb_def, smul_eq_mul, mul_zero, Real.exp_zero]
    have hdt_ne : dt ≠ 0 := hdt.ne'
    field_simp [hlam.ne', hdt_ne]; ring
  refine Tendsto.congr' hrew ?_
  have hlim := hslope.neg.div_const (2 * lam)
  rwa [show -(-2 * lam) / (2 * lam) = 1 by field_simp [hlam.ne']] at hlim

end Papers.arxiv_2507_12313
end
