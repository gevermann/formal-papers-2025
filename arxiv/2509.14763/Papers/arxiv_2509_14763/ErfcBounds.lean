module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real and Complex Complementary Error Function Tail Bounds (`arXiv:2509.14763`)

Self-contained real and complex complementary error function integral representations and tail
bounds built directly on `TauCeti.Real.erfc` and `Complex.erf`, used for the boundary-layer Stokes
asymptotics in `SpecialFunctions.lean` and `ComplexSpecialFunctions.lean`:

- `integral_Ioi_exp_neg_sq_zero`, `real_erfc_lt_asymp`, `real_asymp_sub_lt_erfc`: half-line
  Gaussian integral and two-sided Mill's-ratio bounds for `TauCeti.Real.erfc`.
- `cErfc` (`cErfc_def`, `cErfc_zero`, `hasDerivAt_cErfc`, `continuous_cErfc`),
  `erf_eq_integral_segment_complex`, `integrableOn_exp_neg_add_ofReal_sq_complex`,
  `cErfc_eq_integral_Ioi`, `norm_cErfc_lt_exp_div_of_re_pos`: complex complementary error function
  `1 - Complex.erf z`, segment/half-line integral formulas, and right-half-plane Gaussian bound.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2509_14763

/-! ### Section 1: Real Gaussian integral and two-sided Mill's-ratio bounds -/

/-- Half-line Gaussian integral `∫_{(0, ∞)} exp(-t^2) dt = √π / 2`. -/
theorem integral_Ioi_exp_neg_sq_zero :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
  simpa using integral_gaussian_Ioi 1

private lemma tendsto_exp_neg_sq_div_atTop :
    Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t)) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun t : ℝ ↦ Real.exp (-t) / Real.sqrt Real.pi)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦ by positivity)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦ ?_) ?_
  · have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hexp : Real.exp (-t ^ 2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
    calc
      Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t)
        ≤ Real.exp (-t ^ 2) / (Real.sqrt Real.pi * 1) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left ht hpi.le)
      _ ≤ Real.exp (-t) / Real.sqrt Real.pi := by
          rw [mul_one]
          exact div_le_div_of_nonneg_right hexp hpi.le
  · simpa [zero_div] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const (Real.sqrt Real.pi)

/-- Upper Mill's-ratio bound `erfc x < exp(-x^2) / (√π x)` for `0 < x`. -/
theorem real_erfc_lt_asymp {x : ℝ} (hx : 0 < x) :
    TauCeti.Real.erfc x < Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let f : ℝ → ℝ := fun t ↦ TauCeti.Real.erfc t - Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t)
  have hf_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f (Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t ^ 2)) t := by
    intro t ht
    have hd_num : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t :=
        ((hasDerivAt_pow 2 t).neg).congr_deriv (by ring)
      exact hp.exp.congr_deriv (by ring)
    have hd_den : HasDerivAt (fun s : ℝ ↦ Real.sqrt Real.pi * s) (Real.sqrt Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt Real.pi)
    have hd_quo := hd_num.div hd_den (mul_ne_zero hpi.ne' ht.ne')
    refine ((TauCeti.Real.hasDerivAt_erfc t).sub hd_quo).congr_deriv ?_
    field_simp [hpi.ne', ht.ne']
    ring
  have hmono : StrictMonoOn f (Set.Ici x) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x) ?_ ?_
    · refine ContinuousOn.sub TauCeti.Real.continuous_erfc.continuousOn ?_
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t (ht : x ≤ t) ↦
        mul_ne_zero hpi.ne' (hx.trans_le ht).ne'
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := hx.trans ht
      rw [(hf_deriv t ht_pos).deriv]
      positivity
  have hlim : Tendsto f atTop (𝓝 0) := by
    simpa [f] using TauCeti.Real.tendsto_erfc_atTop.sub tendsto_exp_neg_sq_div_atTop
  have hle : f (x + 1) ≤ 0 :=
    ge_of_tendsto hlim (eventually_ge_atTop (x + 1) |>.mono fun y hy ↦
      hmono.monotoneOn (by linarith : x ≤ x + 1) (by linarith : x ≤ y) hy)
  have hlt : f x < f (x + 1) :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (lt_add_one x)
  exact sub_lt_zero.mp (hlt.trans_le hle)

/-- Lower two-term asymptotic bound `exp(-x^2) / (√π x) * (1 - (2 x^2)⁻¹) < erfc x` for `0 < x`. -/
theorem real_asymp_sub_lt_erfc {x : ℝ} (hx : 0 < x) :
    Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) * (1 - (2 * x ^ 2)⁻¹) <
      TauCeti.Real.erfc x := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  let g : ℝ → ℝ := fun t ↦
    Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t) * (1 - (2 * t ^ 2)⁻¹) - TauCeti.Real.erfc t
  have hg_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt g ((3 * Real.exp (-t ^ 2)) / (2 * Real.sqrt Real.pi * t ^ 4)) t := by
    intro t ht
    have hd_num : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2) * (2 * s ^ 2 - 1))
        (Real.exp (-t ^ 2) * (-4 * t ^ 3 + 6 * t)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t :=
        ((hasDerivAt_pow 2 t).neg).congr_deriv (by ring)
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t :=
        hp.exp.congr_deriv (by ring)
      have hq : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 - 1) (4 * t) t :=
        (((hasDerivAt_pow 2 t).const_mul 2).sub_const 1).congr_deriv (by ring)
      exact (he.mul hq).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt Real.pi * s ^ 3)
        (6 * Real.sqrt Real.pi * t ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul (2 * Real.sqrt Real.pi)).congr_deriv (by ring)
    have hd_term : HasDerivAt
        (fun s : ℝ ↦ Real.exp (-s ^ 2) / (Real.sqrt Real.pi * s) * (1 - (2 * s ^ 2)⁻¹))
        (((Real.exp (-t ^ 2) * (-4 * t ^ 3 + 6 * t)) * (2 * Real.sqrt Real.pi * t ^ 3) -
            (Real.exp (-t ^ 2) * (2 * t ^ 2 - 1)) * (6 * Real.sqrt Real.pi * t ^ 2)) /
          (2 * Real.sqrt Real.pi * t ^ 3) ^ 2) t := by
      refine (hd_num.div hd_den (by positivity)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht] with s hs
      dsimp only [Pi.div_apply]
      field_simp [hpi.ne', hs.ne']
    refine (hd_term.sub (TauCeti.Real.hasDerivAt_erfc t)).congr_deriv ?_
    field_simp [hpi.ne', ht.ne']
    ring
  have hmono : StrictMonoOn g (Set.Ici x) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x) ?_ ?_
    · refine ContinuousOn.sub ?_ TauCeti.Real.continuous_erfc.continuousOn
      refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t (ht : x ≤ t) ↦
          mul_ne_zero hpi.ne' (hx.trans_le ht).ne'
      · refine ContinuousOn.sub continuousOn_const ?_
        exact ContinuousOn.inv₀ (by fun_prop) fun t (ht : x ≤ t) ↦ by
          have ht_pos : 0 < t := hx.trans_le ht
          positivity
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := hx.trans ht
      rw [(hg_deriv t ht_pos).deriv]
      positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - (2 * t ^ 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    have hprod := tendsto_exp_neg_sq_div_atTop.mul h1
    simpa [g] using hprod.sub TauCeti.Real.tendsto_erfc_atTop
  have hle : g (x + 1) ≤ 0 :=
    ge_of_tendsto hlim (eventually_ge_atTop (x + 1) |>.mono fun y hy ↦
      hmono.monotoneOn (by linarith : x ≤ x + 1) (by linarith : x ≤ y) hy)
  have hlt : g x < g (x + 1) :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (lt_add_one x)
  exact sub_lt_zero.mp (hlt.trans_le hle)

/-! ### Section 2: Complex complementary error function and half-line bounds -/

/-- Complex complementary error function `cErfc z = 1 - Complex.erf z`. -/
def cErfc (z : ℂ) : ℂ := 1 - Complex.erf z

theorem cErfc_def (z : ℂ) : cErfc z = 1 - Complex.erf z := by
  rw [cErfc]

@[simp]
theorem cErfc_zero : cErfc 0 = 1 := by
  simp [cErfc_def]

theorem hasDerivAt_cErfc (z : ℂ) :
    HasDerivAt cErfc (-((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-z ^ 2))) z := by
  rw [funext cErfc_def]
  exact (Complex.hasDerivAt_erf z).const_sub 1

@[fun_prop]
theorem continuous_cErfc : Continuous cErfc :=
  (show Differentiable ℂ cErfc from fun z ↦ (hasDerivAt_cErfc z).differentiableAt).continuous

private lemma erf_sub_erf_eq_integral_path {a b : ℝ} {γ γ' : ℝ → ℂ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Set.Icc a b)) (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (γ' t) t)
    (hint : IntervalIntegrable (fun t ↦ γ' t * Complex.exp (-γ t ^ 2)) volume a b) :
    Complex.erf (γ b) - Complex.erf (γ a) =
      (2 / Real.sqrt Real.pi : ℂ) * ∫ t in a..b, γ' t * Complex.exp (-γ t ^ 2) := by
  have hcont' : ContinuousOn (Complex.erf ∘ γ) (Set.Icc a b) :=
    Complex.differentiable_erf.continuous.comp_continuousOn hcont
  have hderiv' : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (Complex.erf ∘ γ)
        ((2 / Real.sqrt Real.pi : ℂ) * (γ' t * Complex.exp (-γ t ^ 2))) t := by
    intro t ht
    refine ((Complex.hasDerivAt_erf (γ t)).scomp t (hderiv t ht)).congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont' hderiv'
    (hint.const_mul (2 / Real.sqrt Real.pi : ℂ))
  rw [← intervalIntegral.integral_const_mul]
  exact hftc.symm

/-- Segment integral representation of `Complex.erf`. -/
theorem erf_eq_integral_segment_complex (z : ℂ) :
    Complex.erf z =
      (2 / Real.sqrt Real.pi : ℂ) * ∫ t in (0 : ℝ)..1, z * Complex.exp (-((t : ℂ) * z) ^ 2) := by
  have h := erf_sub_erf_eq_integral_path (a := (0 : ℝ)) (b := 1)
    (γ := fun t : ℝ ↦ (t : ℂ) * z) (γ' := fun _ ↦ z) zero_le_one
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
    (fun t _ ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z)
    ((by fun_prop : Continuous fun t : ℝ ↦ z * Complex.exp (-((t : ℂ) * z) ^ 2)).intervalIntegrable
      0 1)
  simpa using h

private lemma norm_exp_neg_add_ofReal_sq (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-(z + (t : ℂ)) ^ 2)‖ = Real.exp (z.im ^ 2) * Real.exp (-(z.re + t) ^ 2) := by
  have hre : (-(z + (t : ℂ)) ^ 2).re = z.im ^ 2 - (z.re + t) ^ 2 := by
    rw [Complex.neg_re, sq, Complex.mul_re]
    simp
    ring
  rw [Complex.norm_exp, hre, sub_eq_add_neg, Real.exp_add]

/-- Integrability of `t ↦ exp (-(z + t) ^ 2)` on `(a, ∞)`. -/
theorem integrableOn_exp_neg_add_ofReal_sq_complex (z : ℂ) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z + (t : ℂ)) ^ 2)) (Set.Ioi a) := by
  have hreal : Integrable (fun t : ℝ ↦ Real.exp (z.im ^ 2) * Real.exp (-(z.re + t) ^ 2)) := by
    have h0 := (integrable_exp_neg_mul_sq (b := 1) one_pos).comp_add_left z.re
    refine (h0.const_mul (Real.exp (z.im ^ 2))).congr (Eventually.of_forall fun t ↦ ?_)
    simp [add_comm]
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-(z + (t : ℂ)) ^ 2) := by fun_prop
  refine (hreal.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)).integrableOn
  rw [norm_exp_neg_add_ofReal_sq]

private lemma tendsto_cErfc_add_ofReal_atTop (z : ℂ) :
    Tendsto (fun t : ℝ ↦ cErfc (z + (t : ℂ))) atTop (𝓝 0) := by
  have hdiff_bound : ∀ t : ℝ,
      ‖Complex.erf (z + (t : ℂ)) - Complex.erf ((z.re + t : ℝ) : ℂ)‖ ≤
        (2 / Real.sqrt Real.pi) * |z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2) := by
    intro t
    let γ : ℝ → ℂ := fun u ↦ ((z.re + t : ℝ) : ℂ) + (u : ℂ) * ((z.im : ℂ) * Complex.I)
    let γ' : ℝ → ℂ := fun _ ↦ (z.im : ℂ) * Complex.I
    have hcont : ContinuousOn γ (Set.Icc 0 1) := by
      dsimp only [γ]
      fun_prop
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt γ (γ' u) u := fun u _ ↦ by
      simpa [γ, γ'] using
        ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const ((z.im : ℂ) * Complex.I)).const_add
          ((z.re + t : ℝ) : ℂ)
    have hint : IntervalIntegrable (fun u ↦ γ' u * Complex.exp (-γ u ^ 2)) volume 0 1 :=
      (by dsimp only [γ, γ']; fun_prop : Continuous _).intervalIntegrable 0 1
    have hseg := erf_sub_erf_eq_integral_path zero_le_one hcont hderiv hint
    have hγ0 : γ 0 = ((z.re + t : ℝ) : ℂ) := by simp [γ]
    have hγ1 : γ 1 = z + (t : ℂ) := by
      apply Complex.ext
      · simp [γ]
      · simp [γ]
    rw [hγ1, hγ0] at hseg
    have hbound_u : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        ‖γ' u * Complex.exp (-γ u ^ 2)‖ ≤ |z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2) := by
      intro u hu
      let w : ℂ := (z.re : ℂ) + ((u * z.im : ℝ) : ℂ) * Complex.I
      have hw : γ u = w + (t : ℂ) := by
        dsimp only [γ, w]
        push_cast
        ring
      have hnorm_exp : ‖Complex.exp (-γ u ^ 2)‖ =
          Real.exp ((u * z.im) ^ 2) * Real.exp (-(z.re + t) ^ 2) := by
        rw [hw, norm_exp_neg_add_ofReal_sq]
        simp [w]
      have hnorm_γ' : ‖γ' u‖ = |z.im| := by simp [γ']
      rw [norm_mul, hnorm_γ', hnorm_exp]
      have hu2 : (u * z.im) ^ 2 ≤ z.im ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hu.1.le hu.2)
      have hexp_le : Real.exp ((u * z.im) ^ 2) * Real.exp (-(z.re + t) ^ 2) ≤
          Real.exp (z.im ^ 2 - (z.re + t) ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add]
        gcongr
      exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := |z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2)) fun u hu ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hu
        exact hbound_u u hu
    rw [sub_zero, abs_one, mul_one] at hnorm_int
    have hpref : (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hseg, norm_mul, hpref, Complex.norm_of_nonneg (by positivity)]
    calc
      2 / Real.sqrt Real.pi * ‖∫ u in (0 : ℝ)..1, γ' u * Complex.exp (-γ u ^ 2)‖
        ≤ 2 / Real.sqrt Real.pi * (|z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2)) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = 2 / Real.sqrt Real.pi * |z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2) := by ring
  have hmaj_zero :
      Tendsto (fun t : ℝ ↦
        (2 / Real.sqrt Real.pi) * |z.im| * Real.exp (z.im ^ 2 - (z.re + t) ^ 2))
        atTop (𝓝 0) := by
    have hadd : Tendsto (fun t : ℝ ↦ z.re + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop z.re tendsto_id
    have hsq : Tendsto (fun t : ℝ ↦ (z.re + t) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hadd
    have hexp_arg : Tendsto (fun t : ℝ ↦ z.im ^ 2 - (z.re + t) ^ 2) atTop atBot := by
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hsq)
    simpa using (Real.tendsto_exp_atBot.comp hexp_arg).const_mul (2 / Real.sqrt Real.pi * |z.im|)
  have hdiff_zero :
      Tendsto (fun t : ℝ ↦ Complex.erf (z + (t : ℂ)) - Complex.erf ((z.re + t : ℝ) : ℂ))
        atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall hdiff_bound) hmaj_zero
  have hreal_one : Tendsto (fun t : ℝ ↦ Complex.erf ((z.re + t : ℝ) : ℂ)) atTop (𝓝 1) := by
    simp_rw [Complex.erf_ofReal]
    have hadd : Tendsto (fun t : ℝ ↦ z.re + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop z.re tendsto_id
    exact (Complex.continuous_ofReal.tendsto 1).comp (TauCeti.Real.tendsto_erf_atTop.comp hadd)
  have herf_one := (hdiff_zero.add hreal_one).congr fun t ↦ sub_add_cancel _ _
  rw [zero_add] at herf_one
  have h : Tendsto (fun t : ℝ ↦ (1 : ℂ) - Complex.erf (z + (t : ℂ))) atTop (𝓝 ((1 : ℂ) - 1)) :=
    (tendsto_const_nhds (x := (1 : ℂ))).sub herf_one
  rw [sub_self] at h
  exact h.congr fun t ↦ (cErfc_def _).symm

/-- Half-line integral representation `cErfc z = (2 / √π) * ∫_{(0, ∞)} exp (-(z + t) ^ 2) dt`. -/
theorem cErfc_eq_integral_Ioi (z : ℂ) :
    cErfc z =
      (2 / Real.sqrt Real.pi : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z + (t : ℂ)) ^ 2) := by
  let F : ℝ → ℂ := fun t ↦ -(Real.sqrt Real.pi / 2 : ℂ) * cErfc (z + (t : ℂ))
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (Complex.exp (-(z + (t : ℂ)) ^ 2)) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ z + (u : ℂ)) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add z
    have herfc : HasDerivAt (fun u : ℝ ↦ cErfc (z + (u : ℂ)))
        (-((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-(z + (t : ℂ)) ^ 2))) t := by
      simpa [Function.comp_def, smul_eq_mul] using (hasDerivAt_cErfc (z + (t : ℂ))).scomp t hlin
    refine (herfc.const_mul (-(Real.sqrt Real.pi / 2 : ℂ))).congr_deriv ?_
    field_simp [hpi]
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_cErfc_add_ofReal_atTop z).const_mul (-(Real.sqrt Real.pi / 2 : ℂ))
  have hint := integrableOn_exp_neg_add_ofReal_sq_complex z 0
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [heq]
  simp only [F, Complex.ofReal_zero, add_zero, zero_sub, neg_mul, neg_neg]
  field_simp [hpi]

private lemma integral_Ioi_exp_neg_add_sq_real (x : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x + t) ^ 2) =
      (Real.sqrt Real.pi / 2) * TauCeti.Real.erfc x := by
  let F : ℝ → ℝ := fun t ↦ -(Real.sqrt Real.pi / 2) * TauCeti.Real.erfc (x + t)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (-(x + t) ^ 2)) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ x + u) 1 t := (hasDerivAt_id t).const_add x
    have herfc := ((TauCeti.Real.hasDerivAt_erfc (x + t)).comp t hlin).const_mul
      (-(Real.sqrt Real.pi / 2))
    refine herfc.congr_deriv ?_
    field_simp [hpi]
  have htop : Tendsto F atTop (𝓝 0) := by
    have hadd : Tendsto (fun t : ℝ ↦ x + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop x tendsto_id
    simpa [F] using (TauCeti.Real.tendsto_erfc_atTop.comp hadd).const_mul
      (-(Real.sqrt Real.pi / 2))
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x + t) ^ 2)) (Set.Ioi 0) := by
    have h0 := (integrable_exp_neg_mul_sq (b := 1) one_pos).comp_add_left x
    exact (h0.congr (Eventually.of_forall fun t ↦ by simp)).integrableOn
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [heq]
  simp only [F, add_zero, zero_sub, neg_mul, neg_neg]

/-- Right-half-plane Gaussian bound `‖cErfc z‖ < exp(z.im^2 - z.re^2) / (z.re √π)` for
`0 < z.re`. -/
theorem norm_cErfc_lt_exp_div_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ‖cErfc z‖ < Real.exp (z.im ^ 2 - z.re ^ 2) / (z.re * Real.sqrt Real.pi) := by
  have hnorm_pref : ‖(2 / Real.sqrt Real.pi : ℂ)‖ = 2 / Real.sqrt Real.pi := by
    have hp : (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hp, Complex.norm_of_nonneg (by positivity)]
  have h1 : ‖cErfc z‖ ≤ Real.exp (z.im ^ 2) * TauCeti.Real.erfc z.re := by
    calc
      ‖cErfc z‖ = ‖(2 / Real.sqrt Real.pi : ℂ)‖ *
          ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z + (t : ℂ)) ^ 2)‖ := by
            rw [cErfc_eq_integral_Ioi z, norm_mul]
      _ ≤ (2 / Real.sqrt Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-(z + (t : ℂ)) ^ 2)‖ := by
            rw [hnorm_pref]
            exact mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _)
              (by positivity)
      _ = (2 / Real.sqrt Real.pi) *
          (Real.exp (z.im ^ 2) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(z.re + t) ^ 2)) := by
            simp_rw [norm_exp_neg_add_ofReal_sq, MeasureTheory.integral_const_mul]
      _ = Real.exp (z.im ^ 2) * TauCeti.Real.erfc z.re := by
            rw [integral_Ioi_exp_neg_add_sq_real z.re]
            have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            field_simp [hpi_ne]
  have h2 := real_erfc_lt_asymp hz
  calc
    ‖cErfc z‖ ≤ Real.exp (z.im ^ 2) * TauCeti.Real.erfc z.re := h1
    _ < Real.exp (z.im ^ 2) * (Real.exp (-z.re ^ 2) / (Real.sqrt Real.pi * z.re)) :=
        mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
    _ = Real.exp (z.im ^ 2 - z.re ^ 2) / (z.re * Real.sqrt Real.pi) := by
        rw [mul_div_assoc', ← Real.exp_add, sub_eq_add_neg, mul_comm (Real.sqrt Real.pi) z.re]

end Papers.arxiv_2509_14763

end
