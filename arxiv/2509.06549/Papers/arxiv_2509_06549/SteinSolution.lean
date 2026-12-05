module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Glaser, Alexander May, Julian
   Nowakowski, "Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys",
   arXiv:2509.06549, https://arxiv.org/abs/2509.06549. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Stein Equation Solution and Derivative Estimates

Exact solution `steinSol z` of the standard Gaussian Stein equation
`f_z'(w) - w f_z(w) = 1_{w ≤ z} - Φ(z)` together with Mills' ratio bounds and Lipschitz-type
estimates on `w ↦ w f_z(w)` used to prove the Berry–Esseen theorem (Lemma 2.3 of
`arXiv:2509.06549`).
-/

public section

namespace Papers.arxiv_2509_06549

open MeasureTheory ProbabilityTheory Filter Real
open scoped NNReal Topology

/-- Rescaled Mills' ratio `R(w) = √(2π) e^{w²/2} (1 - Φ(w)) = e^{w²/2} ∫_w^∞ e^{-t²/2} dt`. -/
noncomputable def millsRatio (w : ℝ) : ℝ :=
  √(2 * π) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w)

theorem millsRatio_pos (w : ℝ) : 0 < millsRatio w := by
  have h1 : cdf (gaussianReal 0 1) w < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w
  have h2 : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have h3 : 0 < Real.exp (w ^ 2 / 2) := Real.exp_pos _
  unfold millsRatio
  nlinarith [mul_pos h2 h3]

theorem millsRatio_zero : millsRatio 0 = √(π / 2) := by
  rw [millsRatio, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  calc √(2 * π) * (1 - 1 / 2) = √(2 * π) / √(4 : ℝ) := by rw [h4]; ring
    _ = √(2 * π / 4) := (Real.sqrt_div (by positivity) 4).symm
    _ = √(π / 2) := by congr 1; ring

private theorem millsRatio_eq_exp_mul_integral (w : ℝ) :
    millsRatio w = Real.exp (w ^ 2 / 2) * ∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2) := by
  have htail := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero w
  have hsym : cdf (gaussianReal 0 1) ((0 - w) / √((1 : ℝ≥0) : ℝ)) =
      1 - cdf (gaussianReal 0 1) w := by
    simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  rw [hsym] at htail
  have hdens : ∀ t : ℝ, gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2) := fun t => by
    simp [gaussianPDFReal, neg_div]
  simp_rw [hdens, MeasureTheory.integral_const_mul] at htail
  have hc : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [millsRatio, ← htail]
  field_simp

theorem hasDerivAt_millsRatio (w : ℝ) :
    HasDerivAt millsRatio (w * millsRatio w - 1) w := by
  have hcdf := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w
  have h1 : HasDerivAt (fun x : ℝ => 1 - cdf (gaussianReal 0 1) x) (-gaussianPDFReal 0 1 w) w :=
    (hasDerivAt_const w (1 : ℝ)).sub hcdf |>.congr_deriv (by ring)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2 / 2)) (Real.exp (w ^ 2 / 2) * w) w := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) w w := by
      convert ((hasDerivAt_pow 2 w).div_const 2) using 1
      ring
    exact hsq.exp
  have hprod := (hexp.const_mul √(2 * π)).mul h1
  refine hprod.congr_deriv ?_
  have hdens : gaussianPDFReal 0 1 w = (√(2 * π))⁻¹ * Real.exp (-(w ^ 2 / 2)) := by
    simp [gaussianPDFReal, neg_div]
  have hc : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [millsRatio, hdens]
  have he : Real.exp (w ^ 2 / 2) * Real.exp (-(w ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc √(2 * π) * (Real.exp (w ^ 2 / 2) * w) * (1 - cdf (gaussianReal 0 1) w) +
        √(2 * π) * Real.exp (w ^ 2 / 2) * -((√(2 * π))⁻¹ * Real.exp (-(w ^ 2 / 2)))
      = w * (√(2 * π) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w)) -
        (√(2 * π) * (√(2 * π))⁻¹) * (Real.exp (w ^ 2 / 2) * Real.exp (-(w ^ 2 / 2))) := by ring
    _ = w * (√(2 * π) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w)) - 1 := by
        rw [mul_inv_cancel₀ hc, he, mul_one]

private theorem integrableOn_exp_neg_half_sq (w : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Set.Ioi w) := by
  have hint : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  have hdens : (fun t : ℝ => Real.exp (-t ^ 2 / 2)) =
      fun t => √(2 * π) * gaussianPDFReal 0 1 t := by
    ext t
    have hc : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    simp [gaussianPDFReal, neg_div]
    field_simp
  rw [hdens]
  exact (hint.const_mul _).integrableOn

private theorem tendsto_exp_neg_half_sq_atTop :
    Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h1 : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
  exact (tendsto_neg_atTop_atBot.comp h1).congr fun t => by simp [neg_div]

theorem mul_millsRatio_le_one {w : ℝ} (hw : 0 ≤ w) : w * millsRatio w ≤ 1 := by
  rcases eq_or_lt_of_le hw with rfl | hwpos
  · simp
  rw [millsRatio_eq_exp_mul_integral]
  have hderiv : ∀ t ∈ Set.Ioi w,
      HasDerivAt (fun x : ℝ => -w⁻¹ * Real.exp (-x ^ 2 / 2))
        ((t / w) * Real.exp (-t ^ 2 / 2)) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t := by
      convert (((hasDerivAt_pow 2 t).neg).div_const 2) using 1
      ring
    convert h1.exp.const_mul (-w⁻¹) using 1
    field_simp
  have hlim : Tendsto (fun x : ℝ => -w⁻¹ * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_half_sq_atTop.const_mul (-w⁻¹)
  have hcont : ContinuousWithinAt (fun x : ℝ => -w⁻¹ * Real.exp (-x ^ 2 / 2)) (Set.Ici w) w :=
    (by fun_prop : Continuous fun x : ℝ => -w⁻¹ * Real.exp (-x ^ 2 / 2)).continuousWithinAt
  have hint_top : ∫ t in Set.Ioi w, (t / w) * Real.exp (-t ^ 2 / 2) =
      w⁻¹ * Real.exp (-w ^ 2 / 2) := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
      (fun t ht => mul_nonneg (div_nonneg (hw.trans (Set.mem_Ioi.mp ht).le) hw)
        (Real.exp_pos _).le) hlim]
    ring
  have hint_top_int : IntegrableOn (fun t : ℝ => (t / w) * Real.exp (-t ^ 2 / 2)) (Set.Ioi w) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont hderiv
      (fun t ht => mul_nonneg (div_nonneg (hw.trans (Set.mem_Ioi.mp ht).le) hw)
        (Real.exp_pos _).le) hlim
  have hle : ∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2) ≤
      ∫ t in Set.Ioi w, (t / w) * Real.exp (-t ^ 2 / 2) := by
    refine setIntegral_mono_on (integrableOn_exp_neg_half_sq w) hint_top_int measurableSet_Ioi ?_
    intro t ht
    have h1 : 1 ≤ t / w := (one_le_div hwpos).mpr (Set.mem_Ioi.mp ht).le
    nlinarith [Real.exp_pos (-t ^ 2 / 2)]
  rw [hint_top] at hle
  have he : Real.exp (w ^ 2 / 2) * Real.exp (-w ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc w * (Real.exp (w ^ 2 / 2) * ∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2))
      ≤ w * (Real.exp (w ^ 2 / 2) * (w⁻¹ * Real.exp (-w ^ 2 / 2))) := by
        gcongr
    _ = (w * w⁻¹) * (Real.exp (w ^ 2 / 2) * Real.exp (-w ^ 2 / 2)) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hwpos.ne', he, mul_one]

theorem millsRatio_le_sqrt_pi_div_two {w : ℝ} (hw : 0 ≤ w) :
    millsRatio w ≤ √(π / 2) := by
  have hm_diff : Differentiable ℝ millsRatio := fun x => (hasDerivAt_millsRatio x).differentiableAt
  have hanti : AntitoneOn millsRatio (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hm_diff.continuous.continuousOn
      hm_diff.differentiableOn fun x hx => by
        rw [(hasDerivAt_millsRatio x).deriv]
        have hx0 : 0 ≤ x := (interior_subset hx : x ∈ Set.Ici 0)
        linarith [mul_millsRatio_le_one hx0]
  rw [← millsRatio_zero]
  exact hanti Set.self_mem_Ici hw hw

theorem le_one_add_sq_mul_millsRatio (w : ℝ) :
    w ≤ (1 + w ^ 2) * millsRatio w := by
  rw [millsRatio_eq_exp_mul_integral]
  let F : ℝ → ℝ := fun t => -(t / (1 + t ^ 2)) * Real.exp (-t ^ 2 / 2)
  let F' : ℝ → ℝ := fun t => ((t ^ 4 + 2 * t ^ 2 - 1) / (1 + t ^ 2) ^ 2) * Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hq : HasDerivAt (fun x : ℝ => -(x / (1 + x ^ 2)))
        (-((1 - t ^ 2) / (1 + t ^ 2) ^ 2)) t := by
      have h1 := (hasDerivAt_id' t).div
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)) hden
      convert h1.neg using 1
      simp only [Pi.add_apply]
      field_simp; ring
    have he : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
      have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t := by
        convert ((hasDerivAt_pow 2 t).neg.div_const 2) using 1
        ring
      convert h1.exp using 1
      ring
    convert hq.mul he using 1
    simp only [F']
    have hden2 : (1 + t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    field_simp
    ring
  have hbound : ∀ t : ℝ, |F' t| ≤ Real.exp (-t ^ 2 / 2) := fun t => by
    simp only [F', abs_mul, abs_of_pos (Real.exp_pos _)]
    have hden : 0 < (1 + t ^ 2) ^ 2 := by positivity
    have habs : |(t ^ 4 + 2 * t ^ 2 - 1) / (1 + t ^ 2) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
      constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    nlinarith [Real.exp_pos (-t ^ 2 / 2)]
  have hF'_cont : Continuous F' := by
    have hnum : Continuous fun t : ℝ => t ^ 4 + 2 * t ^ 2 - 1 := by fun_prop
    have hden : Continuous fun t : ℝ => (1 + t ^ 2) ^ 2 := by fun_prop
    have hexp : Continuous fun t : ℝ => Real.exp (-t ^ 2 / 2) := by fun_prop
    exact (hnum.div hden fun t => by positivity).mul hexp
  have hF'int : IntegrableOn F' (Set.Ioi w) :=
    (integrableOn_exp_neg_half_sq w).mono' hF'_cont.aestronglyMeasurable
      (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hbound t)
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => Real.exp (-t ^ 2 / 2)) (fun t => ?_)
      tendsto_exp_neg_half_sq_atTop
    simp only [F, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hfrac : |t / (1 + t ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
      constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
    nlinarith [Real.exp_pos (-t ^ 2 / 2)]
  have hcont : ContinuousWithinAt F (Set.Ici w) w :=
    (hderiv w).continuousAt.continuousWithinAt
  have hftc : ∫ t in Set.Ioi w, F' t = (w / (1 + w ^ 2)) * Real.exp (-w ^ 2 / 2) := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun t _ => hderiv t) hF'int hlim]
    simp [F]
  have hle : ∫ t in Set.Ioi w, F' t ≤ ∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2) := by
    refine setIntegral_mono_on hF'int (integrableOn_exp_neg_half_sq w) measurableSet_Ioi
      fun t _ => ?_
    exact (le_abs_self _).trans (hbound t)
  rw [hftc] at hle
  have hden : (0 : ℝ) < 1 + w ^ 2 := by positivity
  have he : Real.exp (w ^ 2 / 2) * Real.exp (-w ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc w = (1 + w ^ 2) * (Real.exp (w ^ 2 / 2) * ((w / (1 + w ^ 2)) * Real.exp (-w ^ 2 / 2))) := by
        calc w = (1 + w ^ 2) * (w / (1 + w ^ 2)) * 1 := by field_simp
          _ = (1 + w ^ 2) * (w / (1 + w ^ 2)) * (Real.exp (w ^ 2 / 2) * Real.exp (-w ^ 2 / 2)) := by
              rw [he]
          _ = _ := by ring
    _ ≤ (1 + w ^ 2) * (Real.exp (w ^ 2 / 2) * ∫ t in Set.Ioi w, Real.exp (-t ^ 2 / 2)) := by
        gcongr

/-- Stein equation solution `f_z(w)` for `1_{w ≤ z} - Φ(z)`. -/
noncomputable def steinSol (z w : ℝ) : ℝ :=
  if w ≤ z then (1 - cdf (gaussianReal 0 1) z) * millsRatio (-w)
  else cdf (gaussianReal 0 1) z * millsRatio w

/-- Piecewise derivative `h_z(w) = w f_z(w) + 1_{w ≤ z} - Φ(z)` of `steinSol z`. -/
noncomputable def steinDeriv (z w : ℝ) : ℝ :=
  w * steinSol z w + (if w ≤ z then 1 else 0) - cdf (gaussianReal 0 1) z

/-- Unfolding identity for the Stein derivative `steinDeriv`. -/
theorem steinDeriv_eq (z w : ℝ) :
    steinDeriv z w =
      w * steinSol z w + (if w ≤ z then 1 else 0) - cdf (gaussianReal 0 1) z := by
  unfold steinDeriv; rfl

theorem steinSol_eq_right_at (z : ℝ) :
    (1 - cdf (gaussianReal 0 1) z) * millsRatio (-z) =
      cdf (gaussianReal 0 1) z * millsRatio z := by
  simp only [millsRatio, neg_sq, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

theorem steinSol_symm (z w : ℝ) : steinSol (-z) (-w) = steinSol z w := by
  unfold steinSol
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  rcases lt_trichotomy w z with hlt | rfl | hgt
  · have h1 : w ≤ z := hlt.le
    have h2 : ¬(-w ≤ -z) := by linarith
    simp [h1, h2]
  · simp only [le_refl, ite_true, sub_sub_cancel, neg_neg]
    exact (steinSol_eq_right_at w).symm
  · have h1 : ¬(w ≤ z) := by linarith
    have h2 : -w ≤ -z := by linarith
    simp [h1, h2]

theorem continuous_steinSol (z : ℝ) : Continuous (steinSol z) := by
  have hm_diff : Differentiable ℝ millsRatio := fun x => (hasDerivAt_millsRatio x).differentiableAt
  have hm : Continuous millsRatio := hm_diff.continuous
  have h1 : Continuous (fun w => (1 - cdf (gaussianReal 0 1) z) * millsRatio (-w)) :=
    continuous_const.mul (hm.comp continuous_neg)
  have h2 : Continuous (fun w => cdf (gaussianReal 0 1) z * millsRatio w) :=
    continuous_const.mul hm
  have hcl : ContinuousOn (steinSol z) (Set.Iic z) :=
    h1.continuousOn.congr fun w hw => by simp [steinSol, Set.mem_Iic.mp hw]
  have hcr : ContinuousOn (steinSol z) (Set.Ici z) :=
    h2.continuousOn.congr fun w hw => by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hw) with rfl | hlt
      · simp [steinSol, steinSol_eq_right_at]
      · simp [steinSol, not_le.mpr hlt]
  rw [continuous_iff_continuousAt]
  intro w
  rcases lt_trichotomy w z with hlt | rfl | hgt
  · exact hcl.continuousAt (Iic_mem_nhds hlt)
  · exact continuousAt_iff_continuous_left'_right'.mpr
      ⟨(hcl w Set.self_mem_Iic).mono Set.Iio_subset_Iic_self,
       (hcr w Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self⟩
  · exact hcr.continuousAt (Ici_mem_nhds hgt)

theorem hasDerivAt_steinSol {z w : ℝ} (hw : w ≠ z) :
    HasDerivAt (steinSol z) (steinDeriv z w) w := by
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · have hev : steinSol z =ᶠ[𝓝 w] fun x => (1 - cdf (gaussianReal 0 1) z) * millsRatio (-x) := by
      filter_upwards [gt_mem_nhds hlt] with x hx
      simp [steinSol, hx.le]
    have hd : HasDerivAt (fun x => (1 - cdf (gaussianReal 0 1) z) * millsRatio (-x))
        ((1 - cdf (gaussianReal 0 1) z) * ((-w * millsRatio (-w) - 1) * (-1))) w :=
      ((hasDerivAt_millsRatio (-w)).comp w (hasDerivAt_neg w)).const_mul _
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [steinDeriv, steinSol, hlt.le, ite_true]
    ring
  · have hev : steinSol z =ᶠ[𝓝 w] fun x => cdf (gaussianReal 0 1) z * millsRatio x := by
      filter_upwards [lt_mem_nhds hgt] with x hx
      simp [steinSol, not_le.mpr hx]
    have hd : HasDerivAt (fun x => cdf (gaussianReal 0 1) z * millsRatio x)
        (cdf (gaussianReal 0 1) z * (w * millsRatio w - 1)) w :=
      (hasDerivAt_millsRatio w).const_mul _
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [steinDeriv, steinSol, not_le.mpr hgt, ite_false]
    ring

theorem steinSol_bounds (z w : ℝ) :
    0 < steinSol z w ∧ steinSol z w ≤ √(π / 2) ∧ |w * steinSol z w| ≤ 1 := by
  suffices hge : ∀ z' w' : ℝ, z' ≤ w' →
      0 < steinSol z' w' ∧ steinSol z' w' ≤ √(π / 2) ∧ |w' * steinSol z' w'| ≤ 1 by
    rcases le_total z w with hzw | hwz
    · exact hge z w hzw
    · have h := hge (-z) (-w) (by linarith)
      rw [steinSol_symm] at h
      simpa [abs_mul, abs_neg] using h
  intro z' w' hzw
  have hval : steinSol z' w' = cdf (gaussianReal 0 1) z' * millsRatio w' := by
    rcases eq_or_lt_of_le hzw with rfl | hlt
    · simp [steinSol, steinSol_eq_right_at]
    · simp [steinSol, not_le.mpr hlt]
  have hpos : 0 < steinSol z' w' := by
    rw [hval]
    exact mul_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z') (millsRatio_pos w')
  refine ⟨hpos, ?_, ?_⟩
  · rcases le_or_gt 0 w' with hw0 | hw0
    · rw [hval]
      have h1 : cdf (gaussianReal 0 1) z' ≤ 1 := cdf_le_one (gaussianReal 0 1) z'
      have h2 := millsRatio_le_sqrt_pi_div_two hw0
      nlinarith [millsRatio_pos w']
    · have hΦle : cdf (gaussianReal 0 1) z' ≤ cdf (gaussianReal 0 1) w' :=
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hzw
      have hrew : cdf (gaussianReal 0 1) w' * millsRatio w' =
          (1 - cdf (gaussianReal 0 1) w') * millsRatio (-w') := (steinSol_eq_right_at w').symm
      rw [hval]
      have h1 : cdf (gaussianReal 0 1) z' * millsRatio w' ≤
          (1 - cdf (gaussianReal 0 1) w') * millsRatio (-w') := by
        rw [← hrew]
        exact mul_le_mul_of_nonneg_right hΦle (millsRatio_pos w').le
      have h2 : 1 - cdf (gaussianReal 0 1) w' ≤ 1 := by linarith [cdf_nonneg (gaussianReal 0 1) w']
      have h3 := millsRatio_le_sqrt_pi_div_two (by linarith : 0 ≤ -w')
      nlinarith [millsRatio_pos (-w')]
  · rw [abs_mul, abs_of_pos hpos]
    rcases le_or_gt 0 w' with hw0 | hw0
    · rw [abs_of_nonneg hw0, hval]
      have h1 : cdf (gaussianReal 0 1) z' ≤ 1 := cdf_le_one (gaussianReal 0 1) z'
      have h2 := mul_millsRatio_le_one hw0
      have h3 : 0 ≤ cdf (gaussianReal 0 1) z' := cdf_nonneg (gaussianReal 0 1) z'
      nlinarith [millsRatio_pos w']
    · rw [abs_of_neg hw0, hval]
      have hΦle : cdf (gaussianReal 0 1) z' ≤ cdf (gaussianReal 0 1) w' :=
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hzw
      have hrew : cdf (gaussianReal 0 1) w' * millsRatio w' =
          (1 - cdf (gaussianReal 0 1) w') * millsRatio (-w') := (steinSol_eq_right_at w').symm
      have h1 : cdf (gaussianReal 0 1) z' * millsRatio w' ≤
          (1 - cdf (gaussianReal 0 1) w') * millsRatio (-w') := by
        rw [← hrew]
        exact mul_le_mul_of_nonneg_right hΦle (millsRatio_pos w').le
      have h2 : 1 - cdf (gaussianReal 0 1) w' ≤ 1 := by linarith [cdf_nonneg (gaussianReal 0 1) w']
      have h3 := mul_millsRatio_le_one (by linarith : 0 ≤ -w')
      have hwpos : 0 < -w' := by linarith
      have hnn : 0 ≤ (-w') * millsRatio (-w') := mul_nonneg hwpos.le (millsRatio_pos _).le
      calc (-w') * (cdf (gaussianReal 0 1) z' * millsRatio w')
          ≤ (-w') * ((1 - cdf (gaussianReal 0 1) w') * millsRatio (-w')) := by gcongr
        _ = (1 - cdf (gaussianReal 0 1) w') * ((-w') * millsRatio (-w')) := by ring
        _ ≤ 1 * 1 := mul_le_mul h2 h3 hnn zero_le_one
        _ = 1 := one_mul 1

theorem sqrt_pi_div_two_le_two : √(π / 2) ≤ 2 := by
  have hpi : π ≤ 4 := Real.pi_le_four
  have h1 : π / 2 ≤ 2 ^ 2 := by linarith
  exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])

theorem abs_steinDeriv_le_two (z w : ℝ) : |steinDeriv z w| ≤ 2 := by
  have h1 := (steinSol_bounds z w).2.2
  have h2 : |(if w ≤ z then (1 : ℝ) else 0) - cdf (gaussianReal 0 1) z| ≤ 1 := by
    have h0 : 0 ≤ cdf (gaussianReal 0 1) z := cdf_nonneg _ _
    have h1' : cdf (gaussianReal 0 1) z ≤ 1 := cdf_le_one _ _
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  calc |steinDeriv z w|
      = |w * steinSol z w + ((if w ≤ z then (1 : ℝ) else 0) - cdf (gaussianReal 0 1) z)| := by
        unfold steinDeriv; ring_nf
    _ ≤ |w * steinSol z w| + |(if w ≤ z then (1 : ℝ) else 0) - cdf (gaussianReal 0 1) z| :=
        abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

private theorem hasDerivAt_mul_steinSol {z w : ℝ} (hw : w ≠ z) :
    HasDerivAt (fun x => x * steinSol z x)
      ((1 + w ^ 2) * steinSol z w + w * ((if w ≤ z then 1 else 0) - cdf (gaussianReal 0 1) z))
      w := by
  have h := (hasDerivAt_id' w).mul (hasDerivAt_steinSol hw)
  refine h.congr_deriv ?_
  unfold steinDeriv; ring

private theorem deriv_mul_steinSol_bounds {z w : ℝ} (hw : w ≠ z) :
    0 ≤ (1 + w ^ 2) * steinSol z w + w * ((if w ≤ z then 1 else 0) - cdf (gaussianReal 0 1) z) ∧
      (1 + w ^ 2) * steinSol z w + w * ((if w ≤ z then 1 else 0) - cdf (gaussianReal 0 1) z) ≤
        2 + 2 * |w| := by
  suffices hgt : ∀ z' w' : ℝ, z' < w' →
      0 ≤ (1 + w' ^ 2) * steinSol z' w' - w' * cdf (gaussianReal 0 1) z' ∧
        (1 + w' ^ 2) * steinSol z' w' - w' * cdf (gaussianReal 0 1) z' ≤ 2 + 2 * |w'| by
    rcases lt_or_gt_of_ne hw with hlt | hgt'
    · have h := hgt (-z) (-w) (by linarith)
      rw [steinSol_symm, TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h
      simp only [hlt.le, ite_true, abs_neg, neg_sq] at h ⊢
      constructor <;> linarith [h.1, h.2]
    · have h := hgt z w hgt'
      simp only [not_le.mpr hgt', ite_false]
      constructor <;> linarith [h.1, h.2]
  intro z' w' hzw
  have hval : steinSol z' w' = cdf (gaussianReal 0 1) z' * millsRatio w' := by
    simp [steinSol, not_le.mpr hzw]
  have hΦpos : 0 < cdf (gaussianReal 0 1) z' :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z'
  have hΦle1 : cdf (gaussianReal 0 1) z' ≤ 1 := cdf_le_one _ _
  rw [hval]
  have hfac : (1 + w' ^ 2) * (cdf (gaussianReal 0 1) z' * millsRatio w') -
      w' * cdf (gaussianReal 0 1) z' =
      cdf (gaussianReal 0 1) z' * ((1 + w' ^ 2) * millsRatio w' - w') := by ring
  rw [hfac]
  rcases le_or_gt 0 w' with hw0 | hw0
  · constructor
    · exact mul_nonneg hΦpos.le (by linarith [le_one_add_sq_mul_millsRatio w'])
    · have h1 : (1 + w' ^ 2) * millsRatio w' - w' =
          millsRatio w' + w' * (w' * millsRatio w' - 1) := by ring
      have h2 : (1 + w' ^ 2) * millsRatio w' - w' ≤ millsRatio w' := by
        rw [h1]
        nlinarith [mul_millsRatio_le_one hw0]
      have h3 : millsRatio w' ≤ 2 :=
        (millsRatio_le_sqrt_pi_div_two hw0).trans sqrt_pi_div_two_le_two
      have h4 : 0 ≤ (1 + w' ^ 2) * millsRatio w' - w' := by
        linarith [le_one_add_sq_mul_millsRatio w']
      nlinarith [abs_nonneg w']
  · constructor
    · exact mul_nonneg hΦpos.le (by nlinarith [millsRatio_pos w', sq_nonneg w'])
    · have hΦle : cdf (gaussianReal 0 1) z' ≤ cdf (gaussianReal 0 1) w' :=
        (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hzw.le
      have hrew : cdf (gaussianReal 0 1) w' * millsRatio w' =
          (1 - cdf (gaussianReal 0 1) w') * millsRatio (-w') := (steinSol_eq_right_at w').symm
      have hterm1 : cdf (gaussianReal 0 1) z' * millsRatio w' ≤ millsRatio (-w') := by
        calc cdf (gaussianReal 0 1) z' * millsRatio w'
            ≤ cdf (gaussianReal 0 1) w' * millsRatio w' :=
              mul_le_mul_of_nonneg_right hΦle (millsRatio_pos w').le
          _ = (1 - cdf (gaussianReal 0 1) w') * millsRatio (-w') := hrew
          _ ≤ 1 * millsRatio (-w') :=
              mul_le_mul_of_nonneg_right (by linarith [cdf_nonneg (gaussianReal 0 1) w'])
                (millsRatio_pos (-w')).le
          _ = millsRatio (-w') := one_mul _
      have hR1 : millsRatio (-w') ≤ 2 :=
        (millsRatio_le_sqrt_pi_div_two (by linarith)).trans sqrt_pi_div_two_le_two
      have hR2 : (-w') * millsRatio (-w') ≤ 1 := mul_millsRatio_le_one (by linarith)
      have habs : |w'| = -w' := abs_of_neg hw0
      rw [habs]
      have hexp : cdf (gaussianReal 0 1) z' * ((1 + w' ^ 2) * millsRatio w' - w') =
          (1 + (-w') ^ 2) * (cdf (gaussianReal 0 1) z' * millsRatio w') +
            (-w') * cdf (gaussianReal 0 1) z' := by ring
      rw [hexp]
      have hmul : (1 + (-w') ^ 2) * (cdf (gaussianReal 0 1) z' * millsRatio w') ≤
          (1 + (-w') ^ 2) * millsRatio (-w') := by gcongr
      have hlin : (1 + (-w') ^ 2) * millsRatio (-w') =
          millsRatio (-w') + (-w') * ((-w') * millsRatio (-w')) := by ring
      nlinarith

/-- Key Lipschitz-type estimate on `w ↦ w f_z(w)`:
`|(w + u) f_z(w + u) - w f_z(w)| ≤ (4 + 2 |w|) |u|` for all `z, w, u ∈ ℝ`. -/
theorem abs_mul_steinSol_sub_le (z w u : ℝ) :
    |(w + u) * steinSol z (w + u) - w * steinSol z w| ≤ (4 + 2 * |w|) * |u| := by
  by_cases hu : 1 < |u|
  · have h1 := (steinSol_bounds z (w + u)).2.2
    have h2 := (steinSol_bounds z w).2.2
    have htri : |(w + u) * steinSol z (w + u) - w * steinSol z w| ≤ 2 := by
      calc |(w + u) * steinSol z (w + u) - w * steinSol z w|
          ≤ |(w + u) * steinSol z (w + u)| + |w * steinSol z w| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    nlinarith [abs_nonneg w]
  · push Not at hu
    let g : ℝ → ℝ := fun x => x * steinSol z x
    have hg_cont : Continuous g := continuous_id.mul (continuous_steinSol z)
    have hseg : ∀ {a b : ℝ}, a ≤ b → (∀ s ∈ Set.Ioo a b, |s| ≤ |w| + 1) →
        z ∉ Set.Ioo a b → |g b - g a| ≤ (4 + 2 * |w|) * (b - a) := by
      intro a b hab hs hz
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun s => (1 + s ^ 2) * steinSol z s +
          s * ((if s ≤ z then 1 else 0) - cdf (gaussianReal 0 1) z))
        hlt hg_cont.continuousOn (fun s hs' => hasDerivAt_mul_steinSol (fun h => hz (h ▸ hs')))
      have hb := deriv_mul_steinSol_bounds (z := z) (fun h => hz (h ▸ hc))
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hdiff_eq : g b - g a = ((1 + c ^ 2) * steinSol z c +
          c * ((if c ≤ z then 1 else 0) - cdf (gaussianReal 0 1) z)) * (b - a) := by
        rw [hslope, div_mul_cancel₀ _ hba.ne']
      rw [hdiff_eq, abs_mul, abs_of_nonneg hb.1, abs_of_pos hba]
      exact mul_le_mul_of_nonneg_right (by linarith [hb.2, hs c hc]) hba.le
    have hfull : ∀ {a b : ℝ}, a ≤ b → (∀ s ∈ Set.Ioo a b, |s| ≤ |w| + 1) →
        |g b - g a| ≤ (4 + 2 * |w|) * (b - a) := by
      intro a b hab hs
      by_cases hz : z ∈ Set.Ioo a b
      · have h1 := hseg hz.1.le (fun s hs' => hs s ⟨hs'.1, hs'.2.trans hz.2⟩)
          (fun h => lt_irrefl z h.2)
        have h2 := hseg hz.2.le (fun s hs' => hs s ⟨hz.1.trans hs'.1, hs'.2⟩)
          (fun h => lt_irrefl z h.1)
        calc |g b - g a| = |(g b - g z) + (g z - g a)| := by ring_nf
          _ ≤ |g b - g z| + |g z - g a| := abs_add_le _ _
          _ ≤ (4 + 2 * |w|) * (b - z) + (4 + 2 * |w|) * (z - a) := add_le_add h2 h1
          _ = (4 + 2 * |w|) * (b - a) := by ring
      · exact hseg hab hs hz
    rcases le_total 0 u with hu0 | hu0
    · have h := hfull (a := w) (b := w + u) (by linarith) fun s hs => by
        rw [abs_le]
        have hw1 := neg_abs_le w
        have hw2 := le_abs_self w
        have hu1 := abs_of_nonneg hu0
        constructor <;> linarith [hs.1, hs.2]
      simpa [g, abs_of_nonneg hu0] using h
    · have h := hfull (a := w + u) (b := w) (by linarith) fun s hs => by
        rw [abs_le]
        have hw1 := neg_abs_le w
        have hw2 := le_abs_self w
        have hu1 := abs_of_nonpos hu0
        constructor <;> linarith [hs.1, hs.2]
      rw [abs_sub_comm] at h
      simpa [g, abs_of_nonpos hu0] using h

theorem abs_steinDeriv_sub_le (z w u : ℝ) :
    |steinDeriv z (w + u) - steinDeriv z w| ≤
      (4 + 2 * |w|) * |u| + if z - |u| ≤ w ∧ w ≤ z + |u| then 1 else 0 := by
  have hind : |(if w + u ≤ z then (1 : ℝ) else 0) - (if w ≤ z then 1 else 0)| ≤
      if z - |u| ≤ w ∧ w ≤ z + |u| then 1 else 0 := by
    have hu1 : -|u| ≤ u := neg_abs_le u
    have hu2 : u ≤ |u| := le_abs_self u
    by_cases h1 : w + u ≤ z <;> by_cases h2 : w ≤ z <;>
      by_cases h3 : z - |u| ≤ w ∧ w ≤ z + |u| <;>
      simp only [h1, h2, h3, ite_true, ite_false] <;> norm_num
    · exfalso; exact h3 ⟨by linarith, by linarith⟩
    · exfalso; exact h3 ⟨by linarith, by linarith⟩
  have hsplit : steinDeriv z (w + u) - steinDeriv z w =
      ((w + u) * steinSol z (w + u) - w * steinSol z w) +
        ((if w + u ≤ z then (1 : ℝ) else 0) - (if w ≤ z then 1 else 0)) := by
    unfold steinDeriv; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add (abs_mul_steinSol_sub_le z w u) hind)

theorem measurable_steinDeriv (z : ℝ) : Measurable (steinDeriv z) := by
  unfold steinDeriv
  have h1 : Measurable (fun w : ℝ => w * steinSol z w) :=
    (continuous_id.mul (continuous_steinSol z)).measurable
  have h2 : Measurable (fun w : ℝ => if w ≤ z then (1 : ℝ) else 0) :=
    measurable_const.ite measurableSet_Iic measurable_const
  exact (h1.add h2).sub measurable_const

theorem intervalIntegrable_steinDeriv (z a b : ℝ) :
    IntervalIntegrable (steinDeriv z) volume a b := by
  have hint : ∀ x y : ℝ, IntegrableOn (steinDeriv z) (Set.Ioc x y) := fun x y =>
    Integrable.mono' (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      (measurable_steinDeriv z).aestronglyMeasurable
      (ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using abs_steinDeriv_le_two z s)
  exact ⟨hint a b, hint b a⟩

private theorem steinSol_sub_eq_intervalIntegral (z a b : ℝ) :
    steinSol z b - steinSol z a = ∫ s in a..b, steinDeriv z s := by
  have hle : ∀ {x y : ℝ}, x ≤ y → steinSol z y - steinSol z x = ∫ s in x..y, steinDeriv z s := by
    intro x y hxy
    by_cases hz : z ∈ Set.Ioo x y
    · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1.le
        (continuous_steinSol z).continuousOn
        (fun s hs => hasDerivAt_steinSol (ne_of_lt hs.2))
        (intervalIntegrable_steinDeriv z x z)
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.2.le
        (continuous_steinSol z).continuousOn
        (fun s hs => hasDerivAt_steinSol (ne_of_gt hs.1))
        (intervalIntegrable_steinDeriv z z y)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_steinDeriv z x z) (intervalIntegrable_steinDeriv z z y), h1, h2]
      ring
    · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
        (continuous_steinSol z).continuousOn
        (fun s hs => hasDerivAt_steinSol (fun h => hz (h ▸ hs)))
        (intervalIntegrable_steinDeriv z x y)).symm
  rcases le_total a b with hab | hba
  · exact hle hab
  · rw [intervalIntegral.integral_symm, ← hle hba]
    ring

/-- Change-of-variable Stein increment formula:
`f_z(w + x) - f_z(w) = x ∫_0^1 h_z(w + u x) du`. -/
theorem steinSol_add_sub_eq_mul_integral (z w x : ℝ) :
    steinSol z (w + x) - steinSol z w =
      x * ∫ u in Set.Ioc (0 : ℝ) 1, steinDeriv z (w + u * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hcomp : ∫ u in (0 : ℝ)..1, steinDeriv z (w + u * x) =
      x⁻¹ * ∫ s in w..(w + x), steinDeriv z s := by
    have h1 := intervalIntegral.integral_comp_mul_right
      (f := fun s => steinDeriv z (w + s)) (a := (0 : ℝ)) (b := 1) hx
    have h2 := intervalIntegral.integral_comp_add_left (f := steinDeriv z) w (a := (0 : ℝ)) (b := x)
    simp only [zero_mul, one_mul, add_zero, smul_eq_mul] at h1 h2
    rw [h1, h2]
  rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hx, one_mul, steinSol_sub_eq_intervalIntegral]

end Papers.arxiv_2509_06549
