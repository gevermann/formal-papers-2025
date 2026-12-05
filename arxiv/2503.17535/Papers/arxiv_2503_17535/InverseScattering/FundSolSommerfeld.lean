module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17535.InverseScattering.GreenReciprocity
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol

import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Outgoing Sommerfeld Radiation and Small-Circle Delta Limit for the 2D Fundamental Solution

Helper submodule for `Papers.arxiv_2503_17535.InverseScattering` establishing:
1. Large-argument radiation decay for `Complex.hankelH1Int 0` and the outgoing Sommerfeld
   radiation condition for `Elasticity.helmholtzFundSol k · y` at arbitrary centers `y ∈ ℝ^2`
   (`isOutgoingSommerfeld_helmholtzFundSol`, `isOutgoingSommerfeld_helmholtzFundSol_origin`);
2. The small-circle Green delta identity (`small_circle_green_fundSol_tendsto`) for `C^2` test
   fields paired against `Elasticity.helmholtzFundSol`.
-/

public section

namespace Papers.arxiv_2503_17535

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Real RealInnerProductSpace Topology

/-! ### Outgoing Sommerfeld Radiation for `Elasticity.helmholtzFundSol` -/

section FundSolSommerfeld

private noncomputable def hankelRescaled (r : ℝ) : ℂ :=
  (Real.sqrt r : ℂ) * Complex.hankelH1Int 0 r

private noncomputable def hankelAsympLead (r : ℝ) : ℂ :=
  (Real.sqrt (2 / π) : ℂ) * Complex.exp (Complex.I * ((r - π / 4 : ℝ) : ℂ))

private noncomputable def hankelAsympErr (r : ℝ) : ℂ :=
  hankelRescaled r - hankelAsympLead r

private lemma norm_hankelAsympErr_le :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → ‖hankelAsympErr r‖ ≤ C * r⁻¹ := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_hankelH1Int_zero_sub_le
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  have hsqrt_eq : Real.sqrt r * Real.sqrt (2 / (π * r)) = Real.sqrt (2 / π) := by
    rw [← Real.sqrt_mul hr_pos.le]; congr 1; field_simp [hr_pos.ne', Real.pi_ne_zero]
  have herr_eq : hankelAsympErr r = (Real.sqrt r : ℂ) *
      (Complex.hankelH1Int 0 r - (Real.sqrt (2 / (π * r)) : ℂ) *
        Complex.exp (Complex.I * ((r - π / 4 : ℝ) : ℂ))) := by
    dsimp only [hankelAsympErr, hankelRescaled, hankelAsympLead]
    rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, hsqrt_eq]
  rw [herr_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
  calc Real.sqrt r * ‖Complex.hankelH1Int 0 r - (Real.sqrt (2 / (π * r)) : ℂ) *
        Complex.exp (Complex.I * ((r - π / 4 : ℝ) : ℂ))‖
      ≤ Real.sqrt r * (C * r ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hbd r hr) (Real.sqrt_nonneg r)
    _ = C * (r ^ (1 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ))) := by rw [Real.sqrt_eq_rpow]; ring
    _ = C * r⁻¹ := by
        rw [← Real.rpow_add hr_pos, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]

private lemma hasDerivAt_ofReal_sqrt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ (Real.sqrt t : ℂ)) ((2 * (Real.sqrt r : ℂ))⁻¹) r := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (Real.hasDerivAt_sqrt hr.ne')
  change HasDerivAt (fun t : ℝ ↦ (Real.sqrt t : ℂ)) _ r at hc
  exact hc.congr_deriv (by simp [one_div])

private lemma hasDerivAt_hankelRescaled {r : ℝ} (hr : 0 < r) :
    HasDerivAt hankelRescaled
      ((2 * (Real.sqrt r : ℂ))⁻¹ * Complex.hankelH1Int 0 r +
        (Real.sqrt r : ℂ) * deriv (Complex.hankelH1Int 0) r) r :=
  (hasDerivAt_ofReal_sqrt hr).fun_mul
    ((Complex.contDiffAt_hankelH1Int 0 hr).differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_hankelAsympLead (r : ℝ) :
    HasDerivAt hankelAsympLead (Complex.I * hankelAsympLead r) r := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).sub_const (π / 4))
  change HasDerivAt (fun t : ℝ ↦ ((t - π / 4 : ℝ) : ℂ)) _ r at hc
  have h1 : HasDerivAt (fun t : ℝ ↦ ((t - π / 4 : ℝ) : ℂ)) 1 r := by simpa using hc
  exact ((h1.const_mul Complex.I).cexp.const_mul (Real.sqrt (2 / π) : ℂ)).congr_deriv
    (by dsimp only [hankelAsympLead]; ring)

private lemma contDiffAt_hankelRescaled {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ ∞ hankelRescaled r :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp r (contDiffAt_id.sqrt hr.ne')).mul
    (Complex.contDiffAt_hankelH1Int 0 hr)

private lemma contDiff_hankelAsympLead : ContDiff ℝ ∞ hankelAsympLead :=
  contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))))

private lemma hasDerivAt_deriv_hankelRescaled {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv hankelRescaled)
      (-(4 * (r : ℂ) * (Real.sqrt r : ℂ))⁻¹ * Complex.hankelH1Int 0 r +
        (2 * (Real.sqrt r : ℂ))⁻¹ * deriv (Complex.hankelH1Int 0) r +
        ((2 * (Real.sqrt r : ℂ))⁻¹ * deriv (Complex.hankelH1Int 0) r +
          (Real.sqrt r : ℂ) * deriv (deriv (Complex.hankelH1Int 0)) r)) r := by
  have hsqrt_ne : (Real.sqrt r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hsqrt_sq : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  have hev_deriv : deriv hankelRescaled =ᶠ[𝓝 r] fun t : ℝ ↦
      (2 * (Real.sqrt t : ℂ))⁻¹ * Complex.hankelH1Int 0 t +
        (Real.sqrt t : ℂ) * deriv (Complex.hankelH1Int 0) t := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (hasDerivAt_hankelRescaled ht).deriv
  have hinv_d : HasDerivAt (fun t : ℝ ↦ (2 * (Real.sqrt t : ℂ))⁻¹)
      (-(4 * (r : ℂ) * (Real.sqrt r : ℂ))⁻¹) r := by
    refine ((hasDerivAt_ofReal_sqrt hr).const_mul 2 |>.fun_inv
      (mul_ne_zero (by norm_num) hsqrt_ne)).congr_deriv ?_
    calc -(2 * (2 * (Real.sqrt r : ℂ))⁻¹) / (2 * (Real.sqrt r : ℂ)) ^ 2
        = -(4 * (Real.sqrt r : ℂ) ^ 2 * (Real.sqrt r : ℂ))⁻¹ := by
          field_simp [hsqrt_ne]; ring
      _ = -(4 * (r : ℂ) * (Real.sqrt r : ℂ))⁻¹ := by rw [hsqrt_sq]
  have hh_d : HasDerivAt (Complex.hankelH1Int 0) (deriv (Complex.hankelH1Int 0) r) r :=
    ((Complex.contDiffAt_hankelH1Int 0 hr).differentiableAt (by simp)).hasDerivAt
  have hev_h1 : deriv (Complex.hankelH1Int 0) =ᶠ[𝓝 r] fun t : ℝ ↦ -Complex.hankelH1Int 1 t := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [Complex.deriv_hankelH1Int 0 ht]; simp
  have hh1_d : DifferentiableAt ℝ (deriv (Complex.hankelH1Int 0)) r := by
    rw [hev_h1.differentiableAt_iff]
    exact (Complex.contDiffAt_hankelH1Int 1 hr).neg.differentiableAt (by simp)
  exact ((hinv_d.fun_mul hh_d).fun_add
    ((hasDerivAt_ofReal_sqrt hr).fun_mul hh1_d.hasDerivAt)).congr_of_eventuallyEq hev_deriv

private lemma deriv_deriv_hankelRescaled_add {r : ℝ} (hr : 0 < r) :
    deriv (deriv hankelRescaled) r + hankelRescaled r =
      -(4 * (r : ℂ) ^ 2)⁻¹ * hankelRescaled r := by
  let s : ℂ := (Real.sqrt r : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hr_s : (r : ℂ) = s ^ 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  rw [(hasDerivAt_deriv_hankelRescaled hr).deriv]
  have hode := Complex.sq_mul_deriv_deriv_hankelH1Int_add 0 hr
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hode
  change -(4 * (r : ℂ) * s)⁻¹ * Complex.hankelH1Int 0 r +
      (2 * s)⁻¹ * deriv (Complex.hankelH1Int 0) r + ((2 * s)⁻¹ * deriv (Complex.hankelH1Int 0) r +
      s * deriv (deriv (Complex.hankelH1Int 0)) r) + s * Complex.hankelH1Int 0 r =
      -(4 * (r : ℂ) ^ 2)⁻¹ * (s * Complex.hankelH1Int 0 r)
  rw [hr_s] at hode ⊢
  have hmul : 4 * s ^ 3 * (-(4 * s ^ 2 * s)⁻¹ * Complex.hankelH1Int 0 r +
      (2 * s)⁻¹ * deriv (Complex.hankelH1Int 0) r + ((2 * s)⁻¹ * deriv (Complex.hankelH1Int 0) r +
      s * deriv (deriv (Complex.hankelH1Int 0)) r) + s * Complex.hankelH1Int 0 r +
      (4 * (s ^ 2) ^ 2)⁻¹ * (s * Complex.hankelH1Int 0 r)) =
      4 * ((s ^ 2) ^ 2 * deriv (deriv (Complex.hankelH1Int 0)) r +
        s ^ 2 * deriv (Complex.hankelH1Int 0) r + (s ^ 2) ^ 2 * Complex.hankelH1Int 0 r) := by
    field_simp [hs_ne]; ring
  rw [hode, mul_zero] at hmul
  have h0 := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs_ne))
  linear_combination h0

private noncomputable def hankelZ (r : ℝ) : ℂ :=
  deriv hankelAsympErr r - Complex.I * hankelAsympErr r

private lemma hankelZ_eq_hankelRescaled {r : ℝ} (hr : 0 < r) :
    hankelZ r = deriv hankelRescaled r - Complex.I * hankelRescaled r := by
  have h1 := ((contDiffAt_hankelRescaled hr).differentiableAt (by simp)).hasDerivAt
  have h2 := (contDiff_hankelAsympLead.differentiable (by simp) r).hasDerivAt
  have hd : deriv hankelAsympErr r = deriv hankelRescaled r - deriv hankelAsympLead r :=
    (h1.fun_sub h2).deriv
  dsimp only [hankelZ, hankelAsympErr]
  rw [hd, (hasDerivAt_hankelAsympLead r).deriv]; ring

private lemma hasDerivAt_hankelZ {r : ℝ} (hr : 0 < r) :
    HasDerivAt hankelZ (-(4 * (r : ℂ) ^ 2)⁻¹ * hankelRescaled r - Complex.I * hankelZ r) r := by
  have hev : hankelZ =ᶠ[𝓝 r] fun t ↦ deriv hankelRescaled t - Complex.I * hankelRescaled t := by
    filter_upwards [Ioi_mem_nhds hr] with t ht; exact hankelZ_eq_hankelRescaled ht
  have hd := (hasDerivAt_deriv_hankelRescaled hr).differentiableAt.hasDerivAt.fun_sub
    ((((contDiffAt_hankelRescaled hr).differentiableAt (by simp)).hasDerivAt).const_mul Complex.I)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hankelZ_eq_hankelRescaled hr]
  linear_combination deriv_deriv_hankelRescaled_add hr - Complex.I_sq * hankelRescaled r

private lemma norm_hankelZ_le :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → ‖hankelZ r‖ ≤ C * r⁻¹ := by
  obtain ⟨C₀, hC₀, hErr⟩ := norm_hankelAsympErr_le
  obtain ⟨C_H, hCH_pos, hH⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  let c₁ : ℂ := Complex.I * (Complex.exp (-Complex.I) - 1)
  have hc₁_ne : c₁ ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr fun hexp ↦ ?_)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
    have him := congrArg Complex.im hm
    simp only [Complex.neg_im, Complex.I_im, Complex.mul_im, Complex.intCast_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.intCast_im,
      zero_mul, sub_zero, Complex.mul_re, Complex.re_ofNat, mul_one] at him
    have hpi : 4 ≤ 2 * π := by linarith [Real.two_le_pi]
    rcases Int.lt_trichotomy m 0 with hm0 | rfl | hm0
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      nlinarith
    · simp at him
    · have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm0
      nlinarith
  have hc₁_eq : (∫ s in (0 : ℝ)..1, Complex.exp (-Complex.I * (s : ℂ))) = c₁ := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.I * Complex.exp (-Complex.I * (t : ℂ)))
          (Complex.exp (-Complex.I * (s : ℂ))) s := fun s _ ↦ by
      have hc := (((hasDerivAt_id' s).ofReal_comp.const_mul (-Complex.I)).cexp).const_mul Complex.I
      exact hc.congr_deriv (by
        rw [Complex.ofReal_one, mul_one]; ring_nf; rw [Complex.I_sq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    simp [c₁, mul_sub]
  refine ⟨(3 * C₀ + C_H / 4) / ‖c₁‖, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  have hH_res : ∀ t : ℝ, 1 ≤ t → ‖hankelRescaled t‖ ≤ C_H := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith
    dsimp only [hankelRescaled]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    calc Real.sqrt t * ‖Complex.hankelH1Int 0 t‖
        ≤ Real.sqrt t * (C_H * t ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hH t ht) (Real.sqrt_nonneg t)
      _ = C_H * (t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by rw [Real.sqrt_eq_rpow]; ring
      _ = C_H := by rw [← Real.rpow_add ht_pos]; simp
  have hdiff_s : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖hankelZ (r + s) - Complex.exp (-Complex.I * (s : ℂ)) * hankelZ r‖ ≤ C_H / (4 * r) := by
    intro s hs
    have hftc_d : ∀ t ∈ uIcc r (r + s),
        HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)) * hankelZ τ)
          (Complex.exp (Complex.I * (t : ℂ)) *
            (-(4 * (t : ℂ) ^ 2)⁻¹ * hankelRescaled t)) t := fun t ht ↦ by
      rw [uIcc_of_le (by linarith [hs.1])] at ht
      have hexp := ((hasDerivAt_id' t).ofReal_comp.const_mul Complex.I).cexp
      exact (hexp.mul (hasDerivAt_hankelZ (by linarith [ht.1]))).congr_deriv (by simp; ring)
    have hint_t : IntervalIntegrable
        (fun τ : ℝ ↦ Complex.exp (Complex.I * (τ : ℂ)) *
          (-(4 * (τ : ℂ) ^ 2)⁻¹ * hankelRescaled τ)) volume r (r + s) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith [hs.1])]
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      exact (((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousAt).mul
        ((((continuous_const.mul (Complex.continuous_ofReal.pow 2)).continuousAt.inv₀
          (mul_ne_zero (by norm_num) (pow_ne_zero 2
            (Complex.ofReal_ne_zero.mpr ht_pos.ne')))).neg).mul
          (contDiffAt_hankelRescaled ht_pos).continuousAt)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_d hint_t
    have hexp_eq : Complex.exp (-Complex.I * ((r + s : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((r + s : ℝ) : ℂ)) * hankelZ (r + s) -
          Complex.exp (Complex.I * (r : ℂ)) * hankelZ r) =
        hankelZ (r + s) - Complex.exp (-Complex.I * (s : ℂ)) * hankelZ r := by
      rw [mul_sub, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add,
        show -Complex.I * ((r + s : ℝ) : ℂ) + Complex.I * ((r + s : ℝ) : ℂ) = 0 by ring,
        Complex.exp_zero, one_mul,
        show -Complex.I * ((r + s : ℝ) : ℂ) + Complex.I * (r : ℂ) = -Complex.I * (s : ℂ) by
          push_cast; ring]
    rw [← hexp_eq, ← hftc, norm_mul,
      show ‖Complex.exp (-Complex.I * ((r + s : ℝ) : ℂ))‖ = 1 by
        rw [show -Complex.I * ((r + s : ℝ) : ℂ) = (((-(r + s) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I], one_mul]
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := r + s)
      (C := C_H / (4 * r ^ 2)) (f := fun t ↦ Complex.exp (Complex.I * (t : ℂ)) *
        (-(4 * (t : ℂ) ^ 2)⁻¹ * hankelRescaled t)) fun t ht ↦ by
      rw [uIoc_of_le (by linarith [hs.1])] at ht
      have hrt : r ≤ t := ht.1.le
      rw [norm_mul, show ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 by
          rw [show Complex.I * (t : ℂ) = ((t : ℂ) * Complex.I) by ring,
            Complex.norm_exp_ofReal_mul_I], one_mul, norm_mul, norm_neg, norm_inv,
        show 4 * (t : ℂ) ^ 2 = ((4 * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (4 * t ^ 2)⁻¹ * ‖hankelRescaled t‖
          ≤ (4 * r ^ 2)⁻¹ * C_H :=
            mul_le_mul (inv_anti₀ (by positivity) (by nlinarith))
              (hH_res t (by linarith)) (norm_nonneg _) (by positivity)
        _ = C_H / (4 * r ^ 2) := by ring
    have h4r : 4 * r ≤ 4 * r ^ 2 := by nlinarith
    calc ‖∫ t in r..(r + s), Complex.exp (Complex.I * (t : ℂ)) *
          (-(4 * (t : ℂ) ^ 2)⁻¹ * hankelRescaled t)‖
        ≤ (C_H / (4 * r ^ 2)) * |r + s - r| := hnorm_int
      _ = (C_H / (4 * r ^ 2)) * s := by rw [show r + s - r = s by ring, abs_of_nonneg hs.1]
      _ ≤ (C_H / (4 * r ^ 2)) * 1 := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ ≤ C_H / (4 * r) := by
          rw [mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
          exact mul_le_mul_of_nonneg_left h4r hCH_pos.le
  have hcont_Z : ContinuousOn (fun s : ℝ ↦ hankelZ (r + s)) (Icc 0 1) := fun s hs ↦ by
    have hadd : ContinuousAt (fun τ : ℝ ↦ r + τ) s := continuousAt_const.add continuousAt_id
    exact ((hasDerivAt_hankelZ (by linarith [hs.1])).continuousAt.comp hadd).continuousWithinAt
  have hint_Z : IntervalIntegrable (fun s : ℝ ↦ hankelZ (r + s)) volume 0 1 :=
    hcont_Z.intervalIntegrable_of_Icc (by norm_num)
  have hint_err : IntervalIntegrable (fun s : ℝ ↦ hankelAsympErr (r + s)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hs
    have hadd : ContinuousAt (fun τ : ℝ ↦ r + τ) s := continuousAt_const.add continuousAt_id
    exact (((contDiffAt_hankelRescaled (by linarith [hs.1])).sub
      contDiff_hankelAsympLead.contDiffAt).continuousAt.comp hadd).continuousWithinAt
  have hint_d_err : ∫ s in (0 : ℝ)..1, hankelZ (r + s) =
      (hankelAsympErr (r + 1) - hankelAsympErr r) -
        Complex.I * ∫ s in (0 : ℝ)..1, hankelAsympErr (r + s) := by
    have hd_ftc : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ ↦ hankelAsympErr (r + τ)) (deriv hankelAsympErr (r + s)) s :=
      fun s hs ↦ by
        rw [uIcc_of_le (by norm_num)] at hs
        exact (((contDiffAt_hankelRescaled (by linarith [hs.1])).sub
          contDiff_hankelAsympLead.contDiffAt).differentiableAt (by simp)).hasDerivAt.comp_const_add
          r s
    have hint_deriv : IntervalIntegrable (fun s : ℝ ↦ deriv hankelAsympErr (r + s)) volume 0 1 := by
      rw [show (fun s : ℝ ↦ deriv hankelAsympErr (r + s)) =
          fun s : ℝ ↦ hankelZ (r + s) + Complex.I * hankelAsympErr (r + s) from
          funext fun s ↦ by dsimp only [hankelZ]; ring]
      exact hint_Z.add (hint_err.const_mul Complex.I)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ftc hint_deriv
    simp only [add_zero] at hftc
    rw [show (fun s : ℝ ↦ hankelZ (r + s)) =
        fun s : ℝ ↦ deriv hankelAsympErr (r + s) - Complex.I * hankelAsympErr (r + s) from rfl,
      intervalIntegral.integral_sub hint_deriv (hint_err.const_mul Complex.I),
      intervalIntegral.integral_const_mul, hftc]
  have hnorm_I1 : ‖∫ s in (0 : ℝ)..1, hankelZ (r + s)‖ ≤ 3 * C₀ * r⁻¹ := by
    rw [hint_d_err]
    have h1 : ‖hankelAsympErr (r + 1) - hankelAsympErr r‖ ≤ 2 * C₀ * r⁻¹ := by
      have hle1 : C₀ * (r + 1)⁻¹ ≤ C₀ * r⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hr_pos (by linarith)) hC₀
      calc ‖hankelAsympErr (r + 1) - hankelAsympErr r‖
          ≤ ‖hankelAsympErr (r + 1)‖ + ‖hankelAsympErr r‖ := norm_sub_le _ _
        _ ≤ C₀ * (r + 1)⁻¹ + C₀ * r⁻¹ := add_le_add (hErr (r + 1) (by linarith)) (hErr r hr)
        _ ≤ 2 * C₀ * r⁻¹ := by linarith
    have h2 : ‖Complex.I * ∫ s in (0 : ℝ)..1, hankelAsympErr (r + s)‖ ≤ C₀ * r⁻¹ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := C₀ * r⁻¹) (f := fun s ↦ hankelAsympErr (r + s)) fun s hs ↦ by
        rw [uIoc_of_le (by norm_num)] at hs
        exact (hErr (r + s) (by linarith [hs.1])).trans
          (mul_le_mul_of_nonneg_left (inv_anti₀ hr_pos (by linarith [hs.1])) hC₀)
    calc ‖(hankelAsympErr (r + 1) - hankelAsympErr r) -
          Complex.I * ∫ s in (0 : ℝ)..1, hankelAsympErr (r + s)‖
        ≤ ‖hankelAsympErr (r + 1) - hankelAsympErr r‖ +
          ‖Complex.I * ∫ s in (0 : ℝ)..1, hankelAsympErr (r + s)‖ := norm_sub_le _ _
      _ ≤ 3 * C₀ * r⁻¹ := by linarith
  have hint_expz : IntervalIntegrable
      (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * hankelZ r) volume 0 1 :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      continuous_const).intervalIntegrable _ _
  have hnorm_I2 :
      ‖∫ s in (0 : ℝ)..1, (hankelZ (r + s) - Complex.exp (-Complex.I * (s : ℂ)) * hankelZ r)‖ ≤
        (C_H / 4) * r⁻¹ := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C_H / (4 * r))
      (f := fun s ↦ hankelZ (r + s) - Complex.exp (-Complex.I * (s : ℂ)) * hankelZ r)
      fun s hs ↦ by rw [uIoc_of_le (by norm_num)] at hs; exact hdiff_s s ⟨hs.1.le, hs.2⟩
    calc ‖∫ s in (0 : ℝ)..1,
          (hankelZ (r + s) - Complex.exp (-Complex.I * (s : ℂ)) * hankelZ r)‖
        ≤ C_H / (4 * r) * |(1 : ℝ) - 0| := hbd
      _ = (C_H / 4) * r⁻¹ := by simp; ring
  have hid_c1 : c₁ * hankelZ r = (∫ s in (0 : ℝ)..1, hankelZ (r + s)) -
      ∫ s in (0 : ℝ)..1, (hankelZ (r + s) - Complex.exp (-Complex.I * (s : ℂ)) * hankelZ r) := by
    rw [← intervalIntegral.integral_sub hint_Z (hint_Z.sub hint_expz),
      show (fun s : ℝ ↦ hankelZ (r + s) - (hankelZ (r + s) -
        Complex.exp (-Complex.I * (s : ℂ)) * hankelZ r)) =
        fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * hankelZ r from funext fun s ↦ by ring,
      intervalIntegral.integral_mul_const, hc₁_eq]
  rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.mpr hc₁_ne), ← norm_mul, hid_c1]
  calc ‖(∫ s in (0 : ℝ)..1, hankelZ (r + s)) -
        ∫ s in (0 : ℝ)..1, (hankelZ (r + s) - Complex.exp (-Complex.I * (s : ℂ)) * hankelZ r)‖
      ≤ ‖∫ s in (0 : ℝ)..1, hankelZ (r + s)‖ +
        ‖∫ s in (0 : ℝ)..1, (hankelZ (r + s) -
          Complex.exp (-Complex.I * (s : ℂ)) * hankelZ r)‖ := norm_sub_le _ _
    _ ≤ 3 * C₀ * r⁻¹ + (C_H / 4) * r⁻¹ := add_le_add hnorm_I1 hnorm_I2
    _ = (3 * C₀ + C_H / 4) * r⁻¹ := by ring

/-- Large-argument radiation decay for `Complex.hankelH1Int 0`:
`Real.sqrt r * ‖deriv (Complex.hankelH1Int 0) r - I * Complex.hankelH1Int 0 r‖ = O(r⁻¹)` for
`r ≥ 1`. -/
lemma exists_sqrt_mul_deriv_hankelH1Int_zero_sub_I_mul_le :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      Real.sqrt r * ‖deriv (Complex.hankelH1Int 0) r - Complex.I * Complex.hankelH1Int 0 r‖ ≤
        C * r⁻¹ := by
  obtain ⟨C_z, hCz, hz⟩ := norm_hankelZ_le
  obtain ⟨C_H, hCH, hH⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  refine ⟨C_z + C_H / 2, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  have hid : (Real.sqrt r : ℂ) *
      (deriv (Complex.hankelH1Int 0) r - Complex.I * Complex.hankelH1Int 0 r) =
      hankelZ r - (2 * (Real.sqrt r : ℂ))⁻¹ * Complex.hankelH1Int 0 r := by
    rw [hankelZ_eq_hankelRescaled hr_pos, (hasDerivAt_hankelRescaled hr_pos).deriv]
    dsimp only [hankelRescaled]; ring
  rw [show Real.sqrt r * ‖deriv (Complex.hankelH1Int 0) r - Complex.I * Complex.hankelH1Int 0 r‖ =
      ‖(Real.sqrt r : ℂ) *
        (deriv (Complex.hankelH1Int 0) r - Complex.I * Complex.hankelH1Int 0 r)‖ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)], hid]
  have h2 : ‖(2 * (Real.sqrt r : ℂ))⁻¹ * Complex.hankelH1Int 0 r‖ ≤ (C_H / 2) * r⁻¹ := by
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg r)]
    calc (2 * Real.sqrt r)⁻¹ * ‖Complex.hankelH1Int 0 r‖
        ≤ (2 * Real.sqrt r)⁻¹ * (C_H * r ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hH r hr) (by positivity)
      _ = (C_H / 2) * (r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) := by
          rw [Real.sqrt_eq_rpow, mul_inv, ← Real.rpow_neg hr_pos.le]; ring
      _ = (C_H / 2) * r⁻¹ := by
          rw [← Real.rpow_add hr_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
            Real.rpow_neg_one]
  calc ‖hankelZ r - (2 * (Real.sqrt r : ℂ))⁻¹ * Complex.hankelH1Int 0 r‖
      ≤ ‖hankelZ r‖ + ‖(2 * (Real.sqrt r : ℂ))⁻¹ * Complex.hankelH1Int 0 r‖ := norm_sub_le _ _
    _ ≤ C_z * r⁻¹ + (C_H / 2) * r⁻¹ := add_le_add (hz r hr) h2
    _ = (C_z + C_H / 2) * r⁻¹ := by ring

/-- Large-argument decay `Real.sqrt r * ‖deriv (Complex.hankelH1Int 0) r‖ ≤ C` for `r ≥ 1`. -/
lemma exists_sqrt_mul_deriv_hankelH1Int_zero_le :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → Real.sqrt r * ‖deriv (Complex.hankelH1Int 0) r‖ ≤ C := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_sqrt_mul_deriv_hankelH1Int_zero_sub_I_mul_le
  obtain ⟨C_H, hCH, hH⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  refine ⟨C₁ + C_H, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  have htri : ‖deriv (Complex.hankelH1Int 0) r‖ ≤
      ‖deriv (Complex.hankelH1Int 0) r - Complex.I * Complex.hankelH1Int 0 r‖ +
      ‖Complex.hankelH1Int 0 r‖ := by
    simpa [sub_add_cancel, norm_mul, Complex.norm_I] using norm_add_le
      (deriv (Complex.hankelH1Int 0) r - Complex.I * Complex.hankelH1Int 0 r)
      (Complex.I * Complex.hankelH1Int 0 r)
  have h2 : Real.sqrt r * ‖Complex.hankelH1Int 0 r‖ ≤ C_H := by
    calc Real.sqrt r * ‖Complex.hankelH1Int 0 r‖
        ≤ Real.sqrt r * (C_H * r ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hH r hr) (Real.sqrt_nonneg r)
      _ = C_H * (r ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))) := by rw [Real.sqrt_eq_rpow]; ring
      _ = C_H := by rw [← Real.rpow_add hr_pos]; simp
  have h1r : C₁ * r⁻¹ ≤ C₁ := by
    calc C₁ * r⁻¹ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hr) hC₁
      _ = C₁ := mul_one C₁
  calc Real.sqrt r * ‖deriv (Complex.hankelH1Int 0) r‖
      ≤ Real.sqrt r * ‖deriv (Complex.hankelH1Int 0) r - Complex.I * Complex.hankelH1Int 0 r‖ +
          Real.sqrt r * ‖Complex.hankelH1Int 0 r‖ := by nlinarith [Real.sqrt_nonneg r]
    _ ≤ C₁ * r⁻¹ + C_H := add_le_add (h1 r hr) h2
    _ ≤ C₁ + C_H := by linarith

private lemma hasFDerivAt_helmholtzFundSol_origin {k : ℝ} (hk : 0 < k)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    HasFDerivAt (fun z ↦ Elasticity.helmholtzFundSol k z 0)
      (((Complex.I / 4) * (k : ℂ) * deriv (Complex.hankelH1Int 0) (k * ‖w‖)) •
        (Complex.ofRealCLM.comp (‖w‖⁻¹ • innerSL ℝ w))) w := by
  have hnorm_sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
      (2 • (innerSL ℝ) w) w := (hasFDerivAt_id w).norm_sq
  have hsqrt := hnorm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))
  rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ √(‖z‖ ^ 2)) = norm from
    funext fun z ↦ Real.sqrt_sq (norm_nonneg z)] at hsqrt
  have hnorm : HasFDerivAt (norm : EuclideanSpace ℝ (Fin 2) → ℝ) (‖w‖⁻¹ • innerSL ℝ w) w := by
    refine hsqrt.congr_fderiv ?_
    ext v
    have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    rw [Real.sqrt_sq (norm_nonneg w)]
    simp only [smul_apply, add_apply, two_smul, innerSL_apply_apply, smul_eq_mul]
    field_simp [hwn]; ring
  have hkr : 0 < k * ‖w‖ := mul_pos hk (norm_pos_iff.mpr hw)
  have hh := ((Complex.contDiffAt_hankelH1Int 0 hkr).differentiableAt (by simp)).hasDerivAt
  have hcomp :=
    (hasFDerivAt_const (Complex.I / 4) w).mul (hh.hasFDerivAt.comp w (hnorm.const_mul k))
  change HasFDerivAt (fun z ↦ (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖z‖)) _ w at hcomp
  rw [show (fun z ↦ (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖z‖)) =
      fun z ↦ Elasticity.helmholtzFundSol k z 0 from
      funext fun z ↦ by simp [Elasticity.helmholtzFundSol_def]] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    innerSL_apply_apply, add_apply, zero_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.real_smul]
  push_cast; ring

/-- The 2D Helmholtz fundamental solution `x ↦ Elasticity.helmholtzFundSol k x y` satisfies the
outgoing Sommerfeld radiation condition for every `k > 0` and every center `y ∈ ℝ^2`. -/
theorem isOutgoingSommerfeld_helmholtzFundSol {k : ℝ} (hk : 0 < k)
    (y : EuclideanSpace ℝ (Fin 2)) :
    IsOutgoingSommerfeld k (fun x ↦ Elasticity.helmholtzFundSol k x y) := by
  rw [isOutgoingSommerfeld_def]
  obtain ⟨C₁, hC₁, hbd1⟩ := exists_sqrt_mul_deriv_hankelH1Int_zero_sub_I_mul_le
  obtain ⟨C₂, hC₂, hbd2⟩ := exists_sqrt_mul_deriv_hankelH1Int_zero_le
  let Ctot : ℝ := (Real.sqrt (2 / k) * k / 4) * (2 * C₁ / k + C₂ * 2 * ‖y‖)
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Ctot * ‖x‖⁻¹)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop).const_mul Ctot
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
  let Rcut : ℝ := 2 * ‖y‖ + 2 / k
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) Rcut)ᶜ,
    Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 Rcut, isCompact_closedBall _ _, Subset.rfl⟩,
    fun x hx ↦ ?_⟩
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hx_pos : 0 < ‖x‖ := by linarith [norm_nonneg y, show (0 : ℝ) < 2 / k by positivity]
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
    have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
    have h2y : 2 * ‖y‖ ≤ ‖x‖ := by linarith [show (0 : ℝ) < 2 / k by positivity]
    linarith
  have hxy_pos : 0 < ‖x - y‖ := by linarith
  have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp hxy_pos
  have hkx : 1 ≤ k * ‖x - y‖ := by
    have h1 : 1 / k ≤ ‖x‖ / 2 := by linarith [norm_nonneg y, show (2 : ℝ) * (1 / k) = 2 / k by ring]
    calc 1 = k * (1 / k) := by field_simp [hk.ne']
      _ ≤ k * ‖x - y‖ := mul_le_mul_of_nonneg_left (h1.trans hxy_ge) hk.le
  let w₁ : EuclideanSpace ℝ (Fin 2) := ‖x - y‖⁻¹ • (x - y)
  let w₂ : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
  have hdr : Elasticity.radialDerivScalar (fun z ↦ Elasticity.helmholtzFundSol k z y) x =
      (Complex.I / 4) * (k : ℂ) * deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) *
        (⟪w₁, w₂⟫_ℝ : ℂ) := by
    rw [Elasticity.radialDerivScalar_of_ne_zero _ hx_ne,
      show (fun z ↦ Elasticity.helmholtzFundSol k z y) =
        fun z ↦ Elasticity.helmholtzFundSol k (z - y) 0 from
        funext fun z ↦ Elasticity.helmholtzFundSol_eq_origin k z y]
    have hfd :=
      (hasFDerivAt_helmholtzFundSol_origin hk hxy_ne).comp x ((hasFDerivAt_id x).sub_const y)
    change HasFDerivAt (fun z ↦ Elasticity.helmholtzFundSol k (z - y) 0) _ x at hfd
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, w₁, w₂]
  have hw₂_norm : ‖w₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hunit_diff : |⟪w₁, w₂⟫_ℝ - 1| ≤ 2 * ‖y‖ * ‖x‖⁻¹ := by
    have hsub1 : ⟪w₁, w₂⟫_ℝ - 1 = ⟪w₁ - w₂, w₂⟫_ℝ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hw₂_norm, one_pow]
    have hvec_eq : w₁ - w₂ = (‖x - y‖⁻¹ - ‖x‖⁻¹) • (x - y) - ‖x‖⁻¹ • y := by
      dsimp only [w₁, w₂]; rw [sub_smul, smul_sub]; module
    have h1 : ‖(‖x - y‖⁻¹ - ‖x‖⁻¹) • (x - y)‖ ≤ ‖y‖ * ‖x‖⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs,
        show ‖x - y‖⁻¹ - ‖x‖⁻¹ = (‖x‖ - ‖x - y‖) / (‖x‖ * ‖x - y‖) by
          field_simp [hx_pos.ne', hxy_pos.ne'],
        abs_div, abs_of_pos (mul_pos hx_pos hxy_pos), div_mul_eq_mul_div,
        mul_div_mul_right _ _ hxy_pos.ne']
      exact div_le_div_of_nonneg_right (by simpa using abs_norm_sub_norm_le x (x - y))
        hx_pos.le |>.trans_eq (div_eq_mul_inv _ _)
    have h2 : ‖‖x‖⁻¹ • y‖ = ‖y‖ * ‖x‖⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), mul_comm]
    rw [hsub1]
    calc |⟪w₁ - w₂, w₂⟫_ℝ| ≤ ‖w₁ - w₂‖ * ‖w₂‖ := abs_real_inner_le_norm _ _
      _ = ‖w₁ - w₂‖ := by rw [hw₂_norm, mul_one]
      _ ≤ ‖(‖x - y‖⁻¹ - ‖x‖⁻¹) • (x - y)‖ + ‖‖x‖⁻¹ • y‖ := by rw [hvec_eq]; exact norm_sub_le _ _
      _ ≤ 2 * ‖y‖ * ‖x‖⁻¹ := by linarith
  have hfund : Elasticity.helmholtzFundSol k x y =
      (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - y‖) := by
    simp [Elasticity.helmholtzFundSol_def]
  let d₁ : ℂ :=
    deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) - Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖)
  let d₂ : ℂ := deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) * ((⟪w₁, w₂⟫_ℝ - 1 : ℝ) : ℂ)
  rw [hdr, hfund, show (Complex.I / 4) * (k : ℂ) * deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) *
      (⟪w₁, w₂⟫_ℝ : ℂ) - Complex.I * (k : ℂ) * ((Complex.I / 4) *
        Complex.hankelH1Int 0 (k * ‖x - y‖)) = (Complex.I / 4) * (k : ℂ) * (d₁ + d₂) by
      dsimp only [d₁, d₂]; push_cast; ring,
    norm_mul, norm_mul, show ‖Complex.I / 4‖ = (1 / 4 : ℝ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg hk.le]
  have htri : ‖d₁ + d₂‖ ≤ ‖d₁‖ + ‖d₂‖ := norm_add_le d₁ d₂
  have hsqrt_le : Real.sqrt ‖x‖ ≤ Real.sqrt (2 / k) * Real.sqrt (k * ‖x - y‖) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt
      (by rw [show (2 / k) * (k * ‖x - y‖) = 2 * ‖x - y‖ by field_simp [hk.ne']]; linarith)
  have ht1 : Real.sqrt (k * ‖x - y‖) * ‖d₁‖ ≤ (2 * C₁ / k) * ‖x‖⁻¹ := by
    have hinv_k : (k * ‖x - y‖)⁻¹ ≤ (k * (‖x‖ / 2))⁻¹ :=
      inv_anti₀ (mul_pos hk (by linarith)) (mul_le_mul_of_nonneg_left hxy_ge hk.le)
    calc Real.sqrt (k * ‖x - y‖) * ‖d₁‖ ≤ C₁ * (k * ‖x - y‖)⁻¹ := hbd1 _ hkx
      _ ≤ C₁ * (k * (‖x‖ / 2))⁻¹ := mul_le_mul_of_nonneg_left hinv_k hC₁
      _ = (2 * C₁ / k) * ‖x‖⁻¹ := by ring
  have ht2 : Real.sqrt (k * ‖x - y‖) * ‖d₂‖ ≤ (C₂ * 2 * ‖y‖) * ‖x‖⁻¹ := by
    dsimp only [d₂]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    calc (Real.sqrt (k * ‖x - y‖) * ‖deriv (Complex.hankelH1Int 0) (k * ‖x - y‖)‖) *
          |⟪w₁, w₂⟫_ℝ - 1|
        ≤ C₂ * (2 * ‖y‖ * ‖x‖⁻¹) := mul_le_mul (hbd2 _ hkx) hunit_diff (abs_nonneg _) hC₂
      _ = (C₂ * 2 * ‖y‖) * ‖x‖⁻¹ := by ring
  calc Real.sqrt ‖x‖ * ((1 / 4 : ℝ) * k * ‖d₁ + d₂‖)
      ≤ (Real.sqrt (2 / k) * Real.sqrt (k * ‖x - y‖)) * ((1 / 4 : ℝ) * k * (‖d₁‖ + ‖d₂‖)) := by
        gcongr
    _ = (Real.sqrt (2 / k) * k / 4) *
          (Real.sqrt (k * ‖x - y‖) * ‖d₁‖ + Real.sqrt (k * ‖x - y‖) * ‖d₂‖) := by ring
    _ ≤ (Real.sqrt (2 / k) * k / 4) * ((2 * C₁ / k) * ‖x‖⁻¹ + (C₂ * 2 * ‖y‖) * ‖x‖⁻¹) := by
        gcongr
    _ = Ctot * ‖x‖⁻¹ := by dsimp only [Ctot]; ring

/-- The 2D Helmholtz fundamental solution centered at `0` satisfies the outgoing Sommerfeld
radiation condition for every `k > 0`. -/
theorem isOutgoingSommerfeld_helmholtzFundSol_origin {k : ℝ} (hk : 0 < k) :
    IsOutgoingSommerfeld k (fun x ↦ Elasticity.helmholtzFundSol k x 0) :=
  isOutgoingSommerfeld_helmholtzFundSol hk 0

end FundSolSommerfeld

/-! ### Small-Circle Green Delta Limit for `Elasticity.helmholtzFundSol` -/

section SmallCircleDelta

/-- Centered radial derivative of `z ↦ Elasticity.helmholtzFundSol k z y` on the circle
`‖z - y‖ = ε` (`0 < ε`, `0 < k`). -/
lemma radialDerivCentered_helmholtzFundSol_eq {k : ℝ} (hk : 0 < k)
    (y : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    radialDerivCentered y (fun z ↦ Elasticity.helmholtzFundSol k z y)
        (centeredPolarPt y ε θ) =
      (Complex.I / 4) * (k : ℂ) * deriv (Complex.hankelH1Int 0) (k * ε) := by
  have hne : centeredPolarPt y ε θ ≠ y := fun h ↦ by
    have hn := norm_centeredPolarPt_sub y hε.le θ; rw [h, sub_self, norm_zero] at hn; linarith
  have hdiff : DifferentiableAt ℝ (fun z ↦ Elasticity.helmholtzFundSol k z y)
      (centeredPolarPt y ε θ) :=
    (Elasticity.contDiffAt_helmholtzFundSol_left hk hne).differentiableAt (by simp)
  rw [radialDerivCentered_centeredPolarPt y hε hdiff]
  have hev : (fun ρ : ℝ ↦ Elasticity.helmholtzFundSol k (centeredPolarPt y ρ θ) y) =ᶠ[𝓝 ε]
      fun ρ : ℝ ↦ (Complex.I / 4) * Complex.hankelH1Int 0 (k * ρ) := by
    filter_upwards [Ioi_mem_nhds hε] with ρ hρ
    rw [Elasticity.helmholtzFundSol_def, norm_centeredPolarPt_sub y hρ.le θ]
  rw [hev.deriv_eq]
  have hkr : 0 < k * ε := mul_pos hk hε
  have hh := ((Complex.contDiffAt_hankelH1Int 0 hkr).differentiableAt (by simp)).hasDerivAt
  have hlin : HasDerivAt (fun ρ : ℝ ↦ k * ρ) k ε := by
    simpa only [mul_one] using (hasDerivAt_id' ε).const_mul k
  refine ((hh.scomp ε hlin).const_mul (Complex.I / 4)).deriv.trans ?_
  rw [Complex.real_smul]; ring

/-- Small-circle Green delta identity for the 2D Helmholtz fundamental solution: for `k > 0`,
`y ∈ ℝ^2`, and `f` locally `C^2` at `y`,
`∫_{-π..π} ε (Φ_k(y + ε e_θ, y) ∂_r^y f - f(y + ε e_θ) ∂_r^y Φ_k) → f y` as `ε → 0⁺`. -/
theorem small_circle_green_fundSol_tendsto {k : ℝ} (hk : 0 < k)
    (y : EuclideanSpace ℝ (Fin 2)) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ContDiffAt ℝ 2 f y) :
    Tendsto (fun ε : ℝ ↦ ∫ θ in -π..π, (ε : ℂ) *
      (Elasticity.helmholtzFundSol k (centeredPolarPt y ε θ) y *
        radialDerivCentered y f (centeredPolarPt y ε θ) -
      f (centeredPolarPt y ε θ) *
        radialDerivCentered y (fun z ↦ Elasticity.helmholtzFundSol k z y)
          (centeredPolarPt y ε θ)))
      (𝓝[>] 0) (𝓝 (f y)) := by
  let α : ℝ → ℂ := fun ε ↦ (ε : ℂ) * ((Complex.I / 4) * Complex.hankelH1Int 0 (k * ε))
  let β : ℝ → ℂ := fun ε ↦ (Complex.I / 4) *
    (((k * ε : ℝ) : ℂ) * deriv (Complex.hankelH1Int 0) (k * ε))
  have hk_tend : Tendsto (fun ε : ℝ ↦ k * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (((continuousAt_id (x := (0 : ℝ))).const_mul k).tendsto.mono_left
            nhdsWithin_le_nhds),
        eventually_mem_nhdsWithin.mono fun ε hε ↦ mul_pos hk hε⟩
  have hα_lim : Tendsto α (𝓝[>] 0) (𝓝 0) := by
    have h0 := (Complex.tendsto_mul_hankelH1Int_zero_nhdsGT_zero.comp hk_tend).const_mul
      (Complex.I / (4 * (k : ℂ)))
    rw [mul_zero] at h0
    refine h0.congr fun ε ↦ ?_
    dsimp only [α, Function.comp_apply]; push_cast; field_simp [hk.ne']
  have hβ_lim : Tendsto β (𝓝[>] 0) (𝓝 (-(2 * (π : ℂ))⁻¹)) := by
    rw [show -(2 * (π : ℂ))⁻¹ = (Complex.I / 4) * (2 * Complex.I / (π : ℂ)) by
      rw [show (Complex.I / 4) * (2 * Complex.I / (π : ℂ)) =
        (2 * (Complex.I * Complex.I)) / (4 * (π : ℂ)) by ring, Complex.I_mul_I]
      field_simp [Real.pi_ne_zero]; ring]
    exact (Complex.tendsto_mul_deriv_hankelH1Int_zero_nhdsGT_zero.comp hk_tend).const_mul
      (Complex.I / 4)
  obtain ⟨δ₀, hδ₀, hcd_ball⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by simp))
  obtain ⟨δ₁, hδ₁, hfd_ball⟩ := Metric.continuousAt_iff.mp
    ((hf.fderiv_right (m := 1) (by norm_num)).continuousAt) 1 zero_lt_one
  let Mf : ℝ := ‖fderiv ℝ f y‖ + 1
  have hI1_lim : Tendsto (fun ε : ℝ ↦
      ∫ θ in -π..π, α ε * radialDerivCentered y f (centeredPolarPt y ε θ))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hα_lim.norm.const_mul (2 * π * Mf)))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ hδ₁)] with ε hε
    have hrad_bd : ∀ θ : ℝ, ‖radialDerivCentered y f (centeredPolarPt y ε θ)‖ ≤ Mf := fun θ ↦ by
      have hne : Elasticity.polarPt ε θ ≠ 0 := fun h0 ↦ by
        have hn := Elasticity.norm_polarPt hε.1.le θ; rw [h0, norm_zero] at hn; linarith [hε.1]
      rw [radialDerivCentered_def, centeredPolarPt_def, add_sub_cancel_left,
        Elasticity.radialDerivScalar_of_ne_zero _ hne, fderiv_comp_add_left (f := f) y,
        ← centeredPolarPt_def]
      have hunit : ‖‖Elasticity.polarPt ε θ‖⁻¹ • Elasticity.polarPt ε θ‖ = 1 := by
        rw [norm_smul, Elasticity.norm_polarPt hε.1.le θ,
          Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le), inv_mul_cancel₀ hε.1.ne']
      have h1 : ‖fderiv ℝ f (centeredPolarPt y ε θ) - fderiv ℝ f y‖ ≤ 1 := by
        have hd := hfd_ball (by
          rw [dist_eq_norm, norm_centeredPolarPt_sub y hε.1.le θ]
          exact lt_of_lt_of_le hε.2 (min_le_right _ _))
        simpa [dist_eq_norm] using hd.le
      have hfd_z : ‖fderiv ℝ f (centeredPolarPt y ε θ)‖ ≤ Mf := by
        have htri := norm_add_le (fderiv ℝ f (centeredPolarPt y ε θ) - fderiv ℝ f y) (fderiv ℝ f y)
        simp only [sub_add_cancel] at htri; linarith
      calc ‖(fderiv ℝ f (centeredPolarPt y ε θ))
            (‖Elasticity.polarPt ε θ‖⁻¹ • Elasticity.polarPt ε θ)‖
          ≤ ‖fderiv ℝ f (centeredPolarPt y ε θ)‖ *
              ‖‖Elasticity.polarPt ε θ‖⁻¹ • Elasticity.polarPt ε θ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ f (centeredPolarPt y ε θ)‖ := by rw [hunit, mul_one]
        _ ≤ Mf := hfd_z
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
      (C := ‖α ε‖ * Mf) (f := fun θ ↦ α ε * radialDerivCentered y f (centeredPolarPt y ε θ))
      fun θ _ ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hrad_bd θ) (norm_nonneg _)
    have hlen : |π - -π| = 2 * π := by
      rw [sub_neg_eq_add, show π + π = 2 * π by ring, abs_of_pos Real.two_pi_pos]
    rw [hlen] at hnorm; exact hnorm.trans_eq (by ring)
  have hI2_lim : Tendsto (fun ε : ℝ ↦ ∫ θ in -π..π, f (centeredPolarPt y ε θ))
      (𝓝[>] 0) (𝓝 ((2 * π : ℂ) * f y)) := by
    have hdiff_lim : Tendsto (fun ε : ℝ ↦
        ∫ θ in -π..π, (f (centeredPolarPt y ε θ) - f y)) (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro η hη
      obtain ⟨δ₂, hδ₂, hf_ball⟩ := Metric.continuousAt_iff.mp hf.continuousAt
        (η / (4 * π)) (by positivity)
      refine ⟨δ₂, hδ₂, fun {ε} hε_pos hε_lt ↦ ?_⟩
      rw [mem_Ioi] at hε_pos
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_lt
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
        (C := η / (4 * π)) (f := fun θ ↦ f (centeredPolarPt y ε θ) - f y) fun θ _ ↦ by
          simpa [dist_eq_norm] using (hf_ball (by
            rw [dist_eq_norm, norm_centeredPolarPt_sub y hε_pos.le θ]; exact hε_lt)).le
      have hlen : |π - -π| = 2 * π := by
        rw [sub_neg_eq_add, show π + π = 2 * π by ring, abs_of_pos Real.two_pi_pos]
      rw [hlen] at hnorm
      rw [dist_zero_right]
      calc ‖∫ θ in -π..π, (f (centeredPolarPt y ε θ) - f y)‖
          ≤ η / (4 * π) * (2 * π) := hnorm
        _ = η / 2 := by field_simp [Real.pi_ne_zero]; ring
        _ < η := by linarith
    have hc_int : (2 * π : ℂ) * f y = ∫ _ in -π..π, f y := by
      simp only [intervalIntegral.integral_const, sub_neg_eq_add]
      rw [show π + π = 2 * π by ring, Complex.real_smul]; push_cast; rfl
    have hsub := hdiff_lim.add (tendsto_const_nhds (x := (2 * π : ℂ) * f y))
    rw [zero_add] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
    have hc_pol : Continuous (fun θ : ℝ ↦ centeredPolarPt y ε θ) :=
      (continuous_centeredPolarPt y).comp (continuous_const.prodMk continuous_id)
    have hcd_circ : ∀ θ : ℝ, ContDiffAt ℝ 2 f (centeredPolarPt y ε θ) := fun θ ↦
      hcd_ball (by
        rw [Metric.mem_ball, dist_eq_norm, norm_centeredPolarPt_sub y hε.1.le θ]; exact hε.2)
    have hf_circ : Continuous (fun θ : ℝ ↦ f (centeredPolarPt y ε θ)) :=
      continuous_iff_continuousAt.mpr fun θ ↦ (hcd_circ θ).continuousAt.comp hc_pol.continuousAt
    conv_lhs => rhs; rw [hc_int]
    have hint_sub :
        IntervalIntegrable (fun θ : ℝ ↦ f (centeredPolarPt y ε θ) - f y) volume (-π) π :=
      (hf_circ.sub continuous_const).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hint_sub intervalIntegrable_const]
    simp
  have hcomb : Tendsto (fun ε : ℝ ↦
      (∫ θ in -π..π, α ε * radialDerivCentered y f (centeredPolarPt y ε θ)) -
      β ε * ∫ θ in -π..π, f (centeredPolarPt y ε θ)) (𝓝[>] 0) (𝓝 (f y)) := by
    have h0 := hI1_lim.sub (hβ_lim.mul hI2_lim)
    rwa [show 0 - -(2 * (π : ℂ))⁻¹ * ((2 * (π : ℂ)) * f y) = f y by
      field_simp [Real.pi_ne_zero]; ring] at h0
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
  have hc_pol : Continuous (fun θ : ℝ ↦ centeredPolarPt y ε θ) :=
    (continuous_centeredPolarPt y).comp (continuous_const.prodMk continuous_id)
  have hcd_circ : ∀ θ : ℝ, ContDiffAt ℝ 2 f (centeredPolarPt y ε θ) := fun θ ↦
    hcd_ball (by
      rw [Metric.mem_ball, dist_eq_norm, norm_centeredPolarPt_sub y hε.1.le θ]; exact hε.2)
  have hf_circ : Continuous (fun θ : ℝ ↦ f (centeredPolarPt y ε θ)) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hcd_circ θ).continuousAt.comp hc_pol.continuousAt
  have hint1 : IntervalIntegrable
      (fun θ ↦ α ε * radialDerivCentered y f (centeredPolarPt y ε θ)) volume (-π) π :=
    (continuous_const.mul
      (continuous_radialDerivCentered_polarPt y hε.1 hcd_circ)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ ↦ β ε * f (centeredPolarPt y ε θ)) volume (-π) π :=
    (continuous_const.mul hf_circ).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Elasticity.helmholtzFundSol_def, norm_centeredPolarPt_sub y hε.1.le θ,
    radialDerivCentered_helmholtzFundSol_eq hk y hε.1 θ]
  dsimp only [α, β]; push_cast; ring

end SmallCircleDelta

end Papers.arxiv_2503_17535
