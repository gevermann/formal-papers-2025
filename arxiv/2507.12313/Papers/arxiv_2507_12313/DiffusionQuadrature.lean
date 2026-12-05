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
public import Papers.arxiv_2507_12313.Model
public import Papers.arxiv_2507_12313.SteadyState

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
# Effective Potential and Quadrature Well-Posedness for `D_eff`

Closed-form evaluation of the auxiliary effective potential `V(x)` together with integrability,
boundary bounds, and strict positivity of the numerator and denominator integrals in Lindner's
quadrature formula for `effectiveDiffusionCoeff` (`arXiv:2507.12313v1`, Subsection `sec2c`,
Eqs. `apeqn27`–`apeqn28`).

## Main declarations

* `effectivePotential_eq`, `effectivePotential_even`, `effectivePotential_zero`,
  `effectivePotential_hasDerivAt`, `exp_neg_effectivePotential_mul_inv_eq`: closed-form logarithm,
  parity, derivative, and integrating-factor connection for `V(x)`.
* `diffusion_denom_integrableOn`, `diffusion_denom_eq`, `diffusion_denom_pos`,
  `diffusion_inner_integrableOn`, `diffusion_inner_pos`, `diffusion_inner_bound`,
  `diffusion_numer_integrableOn`, `effectiveDiffusionCoeff_pos`: convergence, power-law tail
  bound, and strict positivity of Lindner's quadrature formula for `0 < sigma` and `0 < lam`.

## Source correspondence

* `main.tex`, Subsection `sec2c` (`apeqn27`–`apeqn28`):
  auxiliary effective potential `V(x)` and quadrature formula for `D_eff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12313

open MeasureTheory Set Filter
open scoped Topology

/-! ### Shared interval and measure helpers -/

private lemma half_Ioo_subset_symm {sigma : ℝ} (hsigma : 0 < sigma) :
    Ioo 0 (maxVelocity sigma) ⊆ Ioo (-maxVelocity sigma) (maxVelocity sigma) :=
  fun _ hz ↦ ⟨lt_trans (neg_lt_zero.mpr (maxVelocity_pos hsigma)) hz.1, hz.2⟩

private lemma tail_Ioo_subset_half {x vm : ℝ} (hx : 0 ≤ x) : Ioo x vm ⊆ Ioo 0 vm :=
  fun _ hy ↦ ⟨lt_of_le_of_lt hx hy.1, hy.2⟩

private lemma cos_ne_zero_of_mem_Ioo {sigma v : ℝ}
    (hv : v ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) : Real.cos v ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo
    ⟨lt_trans (neg_half_pi_lt_neg_maxVelocity sigma) hv.1,
     lt_trans hv.2 (maxVelocity_lt_half_pi sigma)⟩).ne'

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

/-! ### Closed-form effective potential and integrating-factor identities -/

/-- Closed-form logarithmic evaluation of the auxiliary effective potential `V(x)` on
`(-maxVelocity sigma, maxVelocity sigma)` for `0 < sigma`:
`effectivePotential sigma lam x = (lam / (1 + sigma²)) * log((sigma² * (1 + tan²(x))) /`
`(sigma² - tan²(x)))`. -/
theorem effectivePotential_eq {sigma lam x : ℝ} (hsigma : 0 < sigma)
    (hx : x ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    effectivePotential sigma lam x =
      (lam / (1 + sigma ^ 2)) *
        Real.log ((sigma ^ 2 * (1 + Real.tan x ^ 2)) / (sigma ^ 2 - Real.tan x ^ 2)) := by
  rw [effectivePotential_def, integral_tan_div_sub_tan_sq hsigma hx]
  have hsub : 0 < sigma ^ 2 - Real.tan x ^ 2 := sub_tan_sq_pos_of_mem_Ioo hx
  have hnum : 0 < sigma ^ 2 * (1 + Real.tan x ^ 2) := by positivity
  rw [Real.log_div hsub.ne' hnum.ne', Real.log_div hnum.ne' hsub.ne']
  field_simp [(by positivity : 1 + sigma ^ 2 ≠ 0)]; ring

/-- Even symmetry `effectivePotential sigma lam (-x) = effectivePotential sigma lam x`. -/
theorem effectivePotential_even (sigma lam x : ℝ) :
    effectivePotential sigma lam (-x) = effectivePotential sigma lam x := by
  rw [effectivePotential_def, effectivePotential_def]
  let g : ℝ → ℝ := fun u ↦ Real.tan u / (sigma ^ 2 - Real.tan u ^ 2)
  have hcomp := intervalIntegral.integral_comp_neg g (a := 0) (b := x)
  simp only [neg_zero,
    show ∀ u : ℝ, g (-u) = -g u from fun u ↦ by dsimp [g]; rw [Real.tan_neg]; ring,
    intervalIntegral.integral_neg] at hcomp
  rw [intervalIntegral.integral_symm 0 (-x)] at hcomp
  exact congrArg (2 * lam * ·) (by linarith : ∫ u in (0 : ℝ)..(-x), g u = ∫ u in (0 : ℝ)..x, g u)

/-- Normalization `effectivePotential sigma lam 0 = 0` at zero velocity. -/
theorem effectivePotential_zero (sigma lam : ℝ) : effectivePotential sigma lam 0 = 0 := by
  rw [effectivePotential_def, intervalIntegral.integral_same, mul_zero]

/-- Exact derivative of `effectivePotential sigma lam` on
`(-maxVelocity sigma, maxVelocity sigma)`:
`V'(x) = 2 * lam * tan(x) / (sigma² - tan²(x))`. -/
theorem effectivePotential_hasDerivAt {sigma lam x : ℝ}
    (hx : x ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    HasDerivAt (effectivePotential sigma lam)
      (2 * lam * Real.tan x / (sigma ^ 2 - Real.tan x ^ 2)) x := by
  have hvm_pos : 0 < maxVelocity sigma := by linarith [hx.1, hx.2]
  let f : ℝ → ℝ := fun u ↦ Real.tan u / (sigma ^ 2 - Real.tan u ^ 2)
  have hcont_Ioo : ContinuousOn f (Ioo (-maxVelocity sigma) (maxVelocity sigma)) := fun u hu ↦
    ((Real.continuousAt_tan.mpr (cos_ne_zero_of_mem_Ioo hu)).div
      (continuousAt_const.sub ((Real.continuousAt_tan.mpr (cos_ne_zero_of_mem_Ioo hu)).pow 2))
      (sub_tan_sq_pos_of_mem_Ioo hu).ne').continuousWithinAt
  have hsub_uIcc : uIcc 0 x ⊆ Ioo (-maxVelocity sigma) (maxVelocity sigma) := fun u hu ↦ by
    rcases mem_uIcc.mp hu with h1 | h2
    · exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hvm_pos) h1.1, lt_of_le_of_lt h1.2 hx.2⟩
    · exact ⟨lt_of_lt_of_le hx.1 h2.1, lt_of_le_of_lt h2.2 hvm_pos⟩
  have hint_deriv : HasDerivAt (fun u ↦ ∫ x' in (0 : ℝ)..u, f x') (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont_Ioo.mono hsub_uIcc).intervalIntegrable
      (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      ((hcont_Ioo x hx).continuousAt (isOpen_Ioo.mem_nhds hx))
  rw [show effectivePotential sigma lam = fun u ↦ 2 * lam * ∫ x' in (0 : ℝ)..u, f x' from
    funext (effectivePotential_def sigma lam)]
  convert hint_deriv.const_mul (2 * lam) using 1; simp only [f]; ring

private lemma continuousOn_effectivePotential {sigma lam : ℝ} :
    ContinuousOn (effectivePotential sigma lam) (Ioo (-maxVelocity sigma) (maxVelocity sigma)) :=
  fun _ hx ↦ (effectivePotential_hasDerivAt (lam := lam) hx).continuousAt.continuousWithinAt

private lemma continuousOn_sub_tan_sq_inv {sigma : ℝ} :
    ContinuousOn (fun x ↦ (sigma ^ 2 - Real.tan x ^ 2)⁻¹)
      (Ioo (-maxVelocity sigma) (maxVelocity sigma)) := fun _ hx ↦
  ((continuousAt_const.sub ((Real.continuousAt_tan.mpr (cos_ne_zero_of_mem_Ioo hx)).pow 2)).inv₀
    (sub_tan_sq_pos_of_mem_Ioo hx).ne').continuousWithinAt

/-- Identity connecting `exp(-V(y)) * (sigma² - tan²(y))⁻¹` with `unnormSteadyStateDist` on
`(-maxVelocity sigma, maxVelocity sigma)` for `0 < sigma`. -/
theorem exp_neg_effectivePotential_mul_inv_eq {sigma lam y : ℝ} (hsigma : 0 < sigma)
    (hy : y ∈ Ioo (-maxVelocity sigma) (maxVelocity sigma)) :
    Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹ =
      Real.rpow (sigma ^ 2) (-(lam / (1 + sigma ^ 2))) * unnormSteadyStateDist sigma lam y := by
  rw [show -effectivePotential sigma lam y =
    -2 * lam * ∫ v' in (0 : ℝ)..y, Real.tan v' / (sigma ^ 2 - Real.tan v' ^ 2) by
      rw [effectivePotential_def]; ring, ← one_div, mul_comm (Real.exp _)]
  exact exp_neg_two_lam_integral_eq (lam := lam) hsigma hy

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

/-! ### Convergence, bounds, and strict positivity of `effectiveDiffusionCoeff` -/

/-- Integrability of the denominator integrand `exp(-V(z)) * (sigma² - tan²(z))⁻¹` on
`(0, maxVelocity sigma)` for all `0 < sigma` and `0 < lam`. -/
theorem diffusion_denom_integrableOn {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam) :
    IntegrableOn
      (fun z ↦ Real.exp (-effectivePotential sigma lam z) * (sigma ^ 2 - Real.tan z ^ 2)⁻¹)
      (Ioo 0 (maxVelocity sigma)) :=
  IntegrableOn.congr_fun
    (((unnormSteadyStateDist_integrableOn hsigma hlam).mono_set
      (half_Ioo_subset_symm hsigma)).const_mul
      (Real.rpow (sigma ^ 2) (-(lam / (1 + sigma ^ 2)))))
    (fun _ hz ↦ (exp_neg_effectivePotential_mul_inv_eq hsigma
      (half_Ioo_subset_symm hsigma hz)).symm) measurableSet_Ioo

/-- Exact value of the denominator integral in `effectiveDiffusionCoeff` in terms of
`normalizationConst`. -/
theorem diffusion_denom_eq {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam) :
    ∫ z in Ioo 0 (maxVelocity sigma),
        Real.exp (-effectivePotential sigma lam z) * (sigma ^ 2 - Real.tan z ^ 2)⁻¹ =
      (1 / 2) * Real.rpow (sigma ^ 2) (-(lam / (1 + sigma ^ 2))) /
        normalizationConst sigma lam := by
  have hsymm := setIntegral_Ioo_symm_eq_two_mul (maxVelocity_pos hsigma)
    (unnormSteadyStateDist_integrableOn hsigma hlam)
    (fun v _ ↦ unnormSteadyStateDist_even sigma lam v)
  have hN_inv : (normalizationConst sigma lam)⁻¹ =
      ∫ v in Ioo (-maxVelocity sigma) (maxVelocity sigma), unnormSteadyStateDist sigma lam v := by
    rw [normalizationConst_def, inv_inv]
  rw [setIntegral_congr_fun measurableSet_Ioo fun z hz ↦
      exp_neg_effectivePotential_mul_inv_eq hsigma (half_Ioo_subset_symm hsigma hz),
    integral_const_mul, show ∫ z in Ioo 0 (maxVelocity sigma), unnormSteadyStateDist sigma lam z =
      (1 / 2) / normalizationConst sigma lam by rw [div_eq_mul_inv]; linarith [hsymm, hN_inv]]
  ring

/-- Strict positivity of the denominator integral in `effectiveDiffusionCoeff` for all `0 < sigma`
and `0 < lam`. -/
theorem diffusion_denom_pos {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam) :
    0 < ∫ z in Ioo 0 (maxVelocity sigma),
      Real.exp (-effectivePotential sigma lam z) * (sigma ^ 2 - Real.tan z ^ 2)⁻¹ := by
  rw [diffusion_denom_eq hsigma hlam]
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (sq_pos_of_pos hsigma) _))
    (normalizationConst_pos hsigma hlam)

/-- Integrability of the inner integrand `y * exp(-V(y)) * (sigma² - tan²(y))⁻¹` on
`(x, maxVelocity sigma)` for `0 < sigma`, `0 < lam`, and `x ∈ (0, maxVelocity sigma)`. -/
theorem diffusion_inner_integrableOn {sigma lam x : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam)
    (hx : x ∈ Ioo 0 (maxVelocity sigma)) :
    IntegrableOn
      (fun y ↦ y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹)
      (Ioo x (maxVelocity sigma)) :=
  IntegrableOn.congr_fun
    (((diffusion_denom_integrableOn hsigma hlam).mono_set
      (tail_Ioo_subset_half hx.1.le)).bdd_mul (c := maxVelocity sigma)
      continuous_id.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_trans (neg_lt_zero.mpr (maxVelocity_pos hsigma)).le
          (le_trans hx.1.le hy.1.le), hy.2.le⟩))
    (fun _ _ ↦ by dsimp only [id_eq]; ring) measurableSet_Ioo

/-- Strict positivity of the inner integral
`∫ y in Ioo x (maxVelocity sigma), y * exp(-V(y)) * (sigma² - tan²(y))⁻¹` for `0 < sigma`,
`0 < lam`, and `x ∈ (0, maxVelocity sigma)`. -/
theorem diffusion_inner_pos {sigma lam x : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam)
    (hx : x ∈ Ioo 0 (maxVelocity sigma)) :
    0 < ∫ y in Ioo x (maxVelocity sigma),
      y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹ := by
  rw [integral_pos_iff_support_of_nonneg_ae ?_ (diffusion_inner_integrableOn hsigma hlam hx),
    Measure.restrict_apply' measurableSet_Ioo]
  · have hsub : Ioo x (maxVelocity sigma) ⊆
        Function.support (fun y ↦ y * Real.exp (-effectivePotential sigma lam y) *
          (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ∩ Ioo x (maxVelocity sigma) := fun y hy ↦
      ⟨Function.mem_support.mpr (mul_ne_zero (mul_ne_zero (lt_trans hx.1 hy.1).ne'
        (Real.exp_ne_zero _)) (inv_ne_zero (sub_tan_sq_pos_of_mem_Ioo
          (half_Ioo_subset_symm hsigma (tail_Ioo_subset_half hx.1.le hy))).ne')), hy⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp [sub_pos.mpr hx.2]) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact mul_nonneg (mul_nonneg (lt_trans hx.1 hy.1).le (Real.exp_nonneg _))
      (inv_nonneg.mpr (sub_tan_sq_pos_of_mem_Ioo
        (half_Ioo_subset_symm hsigma (tail_Ioo_subset_half hx.1.le hy))).le)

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

private lemma integral_sub_rpow_tail {vm x α : ℝ} (hx : x < vm) (hα : 0 < α) :
    ∫ y in Ioo x vm, (vm - y) ^ (α - 1) = (vm - x) ^ α / α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ u ^ (α - 1)) vm (a := x) (b := vm)
  simp only [sub_self] at hcomp
  rw [hcomp, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel,
    Real.zero_rpow hα.ne']; ring_nf

/-- Power-law boundary bound for the inner integral near `x = maxVelocity sigma`:
there exists `C > 0` (independent of `x`) such that for all `x ∈ (0, maxVelocity sigma)`,
`∫ y in Ioo x (maxVelocity sigma), y * exp(-V(y)) * (sigma² - tan²(y))⁻¹`
`≤ C * (maxVelocity sigma - x) ^ (boundaryExponent sigma lam)`. -/
theorem diffusion_inner_bound {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ioo 0 (maxVelocity sigma),
      (∫ y in Ioo x (maxVelocity sigma),
        y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ≤
        C * (maxVelocity sigma - x) ^ (boundaryExponent sigma lam) := by
  set α := boundaryExponent sigma lam
  have hα_pos : 0 < α := div_pos hlam (by positivity)
  have hvm_pos : 0 < maxVelocity sigma := maxVelocity_pos hsigma
  set K : ℝ := max (sigma ^ (α - 1)) ((2 * sigma * (1 + sigma ^ 2)) ^ (α - 1))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hsigma _) (le_max_left _ _)
  set C : ℝ := maxVelocity sigma * Real.rpow (sigma ^ 2) (-α) * K / α
  refine ⟨C, div_pos (mul_pos (mul_pos hvm_pos
    (Real.rpow_pos_of_pos (sq_pos_of_pos hsigma) _)) hK_pos) hα_pos, fun x hx ↦ ?_⟩
  have hint_ub : IntegrableOn (fun y ↦ (maxVelocity sigma - y) ^ (α - 1))
      (Ioo x (maxVelocity sigma)) := by
    simpa [sub_sub_cancel] using integrableOn_sub_left_rpow (c := maxVelocity sigma)
      (b := maxVelocity sigma - x) (sub_pos.mpr hx.2) hα_pos
  have hmono : (∫ y in Ioo x (maxVelocity sigma),
      y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ≤
      ∫ y in Ioo x (maxVelocity sigma),
        maxVelocity sigma * Real.rpow (sigma ^ 2) (-α) * K *
          (maxVelocity sigma - y) ^ (α - 1) := by
    refine setIntegral_mono_on (diffusion_inner_integrableOn hsigma hlam hx)
      (hint_ub.const_mul _) measurableSet_Ioo fun y hy ↦ ?_
    have hy_half := tail_Ioo_subset_half hx.1.le hy
    have hy_sym := half_Ioo_subset_symm hsigma hy_half
    have hsub_pos : 0 < sigma ^ 2 - Real.tan y ^ 2 := sub_tan_sq_pos_of_mem_Ioo hy_sym
    rw [mul_assoc y, exp_neg_effectivePotential_mul_inv_rpow hsigma hy_sym]
    change y * (Real.rpow (sigma ^ 2) (-α) *
        (sigma ^ 2 - Real.tan y ^ 2) ^ (α - 1) * (1 + Real.tan y ^ 2) ^ (-α)) ≤
      maxVelocity sigma * Real.rpow (sigma ^ 2) (-α) * K * (maxVelocity sigma - y) ^ (α - 1)
    have hsub_pow_le : (sigma ^ 2 - Real.tan y ^ 2) ^ (α - 1) ≤
        K * (maxVelocity sigma - y) ^ (α - 1) := by
      obtain ⟨hlow, hupp⟩ := sub_tan_two_sided_of_mem_Ioo hsigma hy_half
      have hvm_sub : 0 < maxVelocity sigma - y := sub_pos.mpr hy.2
      by_cases hα1 : 1 ≤ α
      · exact ((Real.rpow_le_rpow hsub_pos.le hupp (sub_nonneg.mpr hα1)).trans_eq
          (Real.mul_rpow (by positivity) hvm_sub.le)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hvm_sub.le _))
      · push Not at hα1
        exact ((Real.rpow_le_rpow_of_nonpos (mul_pos hsigma hvm_sub) hlow
          (sub_nonpos.mpr hα1.le)).trans_eq (Real.mul_rpow hsigma.le hvm_sub.le)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hvm_sub.le _))
    rw [mul_assoc (Real.rpow (sigma ^ 2) (-α)), ← mul_assoc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hy.2.le
      (Real.rpow_nonneg (sq_nonneg sigma) _))
      ((mul_le_of_le_one_right (Real.rpow_nonneg hsub_pos.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos
          (le_add_of_nonneg_right (sq_nonneg _)) (by linarith))).trans hsub_pow_le)
      (mul_nonneg (Real.rpow_nonneg hsub_pos.le _) (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg hvm_pos.le (Real.rpow_nonneg (sq_nonneg sigma) _))).trans_eq (by
        change maxVelocity sigma * Real.rpow (sigma ^ 2) (-α) *
          (K * (maxVelocity sigma - y) ^ (α - 1)) =
          maxVelocity sigma * Real.rpow (sigma ^ 2) (-α) * K *
          (maxVelocity sigma - y) ^ (α - 1)
        ring)
  rw [integral_const_mul, integral_sub_rpow_tail hx.2 hα_pos] at hmono
  exact hmono.trans_eq (by
    change maxVelocity sigma * Real.rpow (sigma ^ 2) (-α) * K * ((maxVelocity sigma - x) ^ α / α) =
      (maxVelocity sigma * Real.rpow (sigma ^ 2) (-α) * K / α) * (maxVelocity sigma - x) ^ α
    ring)

private lemma continuousOn_diffusion_inner {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam) :
    ContinuousOn
      (fun x ↦ ∫ y in Ioo x (maxVelocity sigma),
        y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹)
      (Ioo 0 (maxVelocity sigma)) := by
  let f : ℝ → ℝ := fun y ↦
    y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹
  have hf_half : IntegrableOn f (Ioo 0 (maxVelocity sigma)) :=
    IntegrableOn.congr_fun
      ((diffusion_denom_integrableOn hsigma hlam).bdd_mul (c := maxVelocity sigma)
        continuous_id.aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨le_trans (neg_lt_zero.mpr (maxVelocity_pos hsigma)).le hy.1.le, hy.2.le⟩))
      (fun _ _ ↦ by dsimp [f]; ring) measurableSet_Ioo
  have hcont_Ioo : ContinuousOn f (Ioo 0 (maxVelocity sigma)) :=
    (continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_effectivePotential.neg.mono (half_Ioo_subset_symm hsigma)))).mul
      (continuousOn_sub_tan_sq_inv.mono (half_Ioo_subset_symm hsigma))
  intro x hx
  have hsplit : ∀ u ∈ Ioo 0 (maxVelocity sigma),
      ∫ y in Ioo u (maxVelocity sigma), f y =
        (∫ y in Ioo 0 (maxVelocity sigma), f y) - ∫ y in (0 : ℝ)..u, f y := fun u hu ↦ by
    rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo,
      ← Ioo_union_Ico_eq_Ioo hu.1 hu.2.le,
      setIntegral_union (s := Ioo 0 u) (t := Ico u (maxVelocity sigma))
        (disjoint_left.mpr fun _ h1 h2 ↦
          not_lt_of_ge (mem_Ico.mp h2).1 (mem_Ioo.mp h1).2)
        measurableSet_Ico (hf_half.mono_set (Ioo_subset_Ioo_right hu.2.le))
        (hf_half.mono_set (Ico_subset_Ioo_left hu.1)), integral_Ico_eq_integral_Ioo]
    ring
  have hprim : ContinuousAt (fun u ↦ ∫ y in (0 : ℝ)..u, f y) x :=
    (intervalIntegral.integral_hasDerivAt_right
      (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le,
            integrableOn_Ioc_iff_integrableOn_Ioo]
          exact hf_half.mono_set (Ioo_subset_Ioo_right hx.2.le))
      (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      ((hcont_Ioo x hx).continuousAt (isOpen_Ioo.mem_nhds hx))).continuousAt
  exact ((continuousAt_const.sub hprim).continuousWithinAt).congr hsplit (hsplit x hx)

/-- Integrability of the outer numerator integrand in `effectiveDiffusionCoeff` on
`(0, maxVelocity sigma)` for all `0 < sigma` and `0 < lam`. -/
theorem diffusion_numer_integrableOn {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam) :
    IntegrableOn
      (fun x ↦ Real.exp (effectivePotential sigma lam x) * (sigma ^ 2 - Real.tan x ^ 2)⁻¹ *
        (∫ y in Ioo x (maxVelocity sigma),
          y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2)
      (Ioo 0 (maxVelocity sigma)) := by
  set α := boundaryExponent sigma lam
  have hα_pos : 0 < α := div_pos hlam (by positivity)
  obtain ⟨C, _, hC_bound⟩ := diffusion_inner_bound hsigma hlam
  have haes : AEStronglyMeasurable
      (fun x ↦ Real.exp (effectivePotential sigma lam x) * (sigma ^ 2 - Real.tan x ^ 2)⁻¹ *
        (∫ y in Ioo x (maxVelocity sigma),
          y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2)
      (volume.restrict (Ioo 0 (maxVelocity sigma))) :=
    ContinuousOn.aestronglyMeasurable
      (((Real.continuous_exp.comp_continuousOn
          (continuousOn_effectivePotential.mono (half_Ioo_subset_symm hsigma))).mul
        (continuousOn_sub_tan_sq_inv.mono (half_Ioo_subset_symm hsigma))).mul
        ((continuousOn_diffusion_inner hsigma hlam).pow 2)) measurableSet_Ioo
  have hrpow_shift : IntegrableOn (fun x : ℝ ↦ (maxVelocity sigma - x) ^ (α - 1))
      (Ioo 0 (maxVelocity sigma)) := by
    simpa [sub_self] using integrableOn_sub_left_rpow
      (c := maxVelocity sigma) (b := maxVelocity sigma) (maxVelocity_pos hsigma) hα_pos
  set M : ℝ := (sigma ^ 2) ^ α * (1 + sigma ^ 2) ^ α * sigma ^ (-α - 1) * C ^ 2
  refine (hrpow_shift.const_mul M).mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx_sym := half_Ioo_subset_symm hsigma hx
  have hsub_pos : 0 < sigma ^ 2 - Real.tan x ^ 2 := sub_tan_sq_pos_of_mem_Ioo hx_sym
  have hvm_sub : 0 < maxVelocity sigma - x := sub_pos.mpr hx.2
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
    (inv_nonneg.mpr hsub_pos.le)) (sq_nonneg _)),
    exp_pos_effectivePotential_mul_inv_eq hsigma hx_sym]
  change (sigma ^ 2) ^ α * (1 + Real.tan x ^ 2) ^ α *
      (sigma ^ 2 - Real.tan x ^ 2) ^ (-α - 1) *
      (∫ y in Ioo x (maxVelocity sigma),
        y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2 ≤
    M * (maxVelocity sigma - x) ^ (α - 1)
  have htanx_le : Real.tan x ^ 2 ≤ sigma ^ 2 := by
    have habs := abs_lt.mp (abs_tan_lt_of_mem_Ioo hx_sym); nlinarith [habs.1, habs.2]
  have hsub_pow : (sigma ^ 2 - Real.tan x ^ 2) ^ (-α - 1) ≤
      sigma ^ (-α - 1) * (maxVelocity sigma - x) ^ (-α - 1) :=
    ((Real.rpow_le_rpow_of_nonpos (mul_pos hsigma hvm_sub)
      (sub_tan_two_sided_of_mem_Ioo hsigma hx).1 (by linarith [hα_pos] : -α - 1 ≤ 0)).trans_eq
      (Real.mul_rpow hsigma.le hvm_sub.le))
  have hinner_sq : (∫ y in Ioo x (maxVelocity sigma),
      y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2 ≤
      C ^ 2 * (maxVelocity sigma - x) ^ (2 * α) :=
    (pow_le_pow_left₀ (diffusion_inner_pos hsigma hlam hx).le (hC_bound x hx) 2).trans_eq (by
      rw [mul_pow, ← Real.rpow_natCast ((maxVelocity sigma - x) ^ α), ← Real.rpow_mul hvm_sub.le]
      congr 1; push_cast; ring_nf)
  have hexp_combine : (maxVelocity sigma - x) ^ (-α - 1) * (maxVelocity sigma - x) ^ (2 * α) =
      (maxVelocity sigma - x) ^ (α - 1) := by rw [← Real.rpow_add hvm_sub]; ring_nf
  have hmul := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith [htanx_le] : 1 + Real.tan x ^ 2 ≤ 1 + sigma ^ 2)
      hα_pos.le)
    (Real.rpow_nonneg (sq_nonneg sigma) α)) hsub_pow
    (Real.rpow_nonneg hsub_pos.le _) (by positivity)) hinner_sq (sq_nonneg _) (by positivity)
  exact hmul.trans_eq (by
    simp only [M]; linear_combination
      (sigma ^ 2) ^ α * (1 + sigma ^ 2) ^ α * sigma ^ (-α - 1) * C ^ 2 * hexp_combine)

/-- Strict positivity `0 < effectiveDiffusionCoeff sigma lam` for all `0 < sigma` and `0 < lam`. -/
theorem effectiveDiffusionCoeff_pos {sigma lam : ℝ} (hsigma : 0 < sigma) (hlam : 0 < lam) :
    0 < effectiveDiffusionCoeff sigma lam := by
  rw [effectiveDiffusionCoeff_def]
  have hnum_pos : 0 < ∫ x in Ioo 0 (maxVelocity sigma),
      Real.exp (effectivePotential sigma lam x) * (sigma ^ 2 - Real.tan x ^ 2)⁻¹ *
        (∫ y in Ioo x (maxVelocity sigma),
          y * Real.exp (-effectivePotential sigma lam y) * (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg_ae ?_ (diffusion_numer_integrableOn hsigma hlam),
      Measure.restrict_apply' measurableSet_Ioo]
    · have hsub : Ioo 0 (maxVelocity sigma) ⊆
          Function.support (fun x ↦ Real.exp (effectivePotential sigma lam x) *
            (sigma ^ 2 - Real.tan x ^ 2)⁻¹ *
            (∫ y in Ioo x (maxVelocity sigma),
              y * Real.exp (-effectivePotential sigma lam y) *
                (sigma ^ 2 - Real.tan y ^ 2)⁻¹) ^ 2) ∩ Ioo 0 (maxVelocity sigma) := fun x hx ↦
        ⟨Function.mem_support.mpr (mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _)
          (inv_ne_zero (sub_tan_sq_pos_of_mem_Ioo (half_Ioo_subset_symm hsigma hx)).ne'))
          (pow_ne_zero 2 (diffusion_inner_pos hsigma hlam hx).ne')), hx⟩
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; simp [maxVelocity_pos hsigma])
        (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (inv_nonneg.mpr (sub_tan_sq_pos_of_mem_Ioo (half_Ioo_subset_symm hsigma hx)).le))
        (sq_nonneg _)
  exact div_pos (mul_pos (by positivity) hnum_pos) (diffusion_denom_pos hsigma hlam)

end Papers.arxiv_2507_12313
end
