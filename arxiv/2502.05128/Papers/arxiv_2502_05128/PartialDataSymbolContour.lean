module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bhardwaj, "Tensor tomography for a
   set of generalized V-line transforms in $\mathbb{R}^2$", arXiv:2502.05128,
   https://arxiv.org/abs/2502.05128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Upper-Half-Plane Contour Deformation for the Inverse-Square-Root Laplace Integral

This module proves the exact contour-deformation asymptotic identity `contour_inv_sqrt_asymp` for
$\int_0^a e^{-z w} w^{-1/2}\,dw$ ($a > 0$, $\mathrm{Im}\, z > 0$) under standard Lean axioms,
via Cauchy's integral theorem on $[\varepsilon, a] \times [-Y, 0]$, dominated convergence as
$Y \to \infty$ and $\varepsilon \to 0^+$, the complex Gaussian integral, and integration by parts
along the vertical ray $a - i y$ ($y \ge 0$).
-/

public section

open MeasureTheory Set Filter Real Complex
open scoped Topology Interval

namespace Papers.arxiv_2502_05128

section ContourAsymptotics

private lemma arg_pos_and_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < z.arg ∧ z.arg < Real.pi := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  have hlt_pi : z.arg < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi z) ?_
    intro hpi
    rw [Complex.arg_eq_pi_iff] at hpi
    linarith [hpi.2]
  have hpos : 0 < z.arg := by
    have hsin : 0 < Real.sin z.arg := by
      rw [Complex.sin_arg]
      exact div_pos hz (norm_pos_iff.mpr hz_ne)
    by_contra hle
    push Not at hle
    have hneg_pi : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    have hsin_le : Real.sin z.arg ≤ 0 := by
      have hsin_nn : 0 ≤ Real.sin (-z.arg) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hsin_nn
      linarith
    linarith
  exact ⟨hpos, hlt_pi⟩

private lemma exp_neg_pi_div_four_mul_sqrt_pi_div {z : ℂ} (hz : 0 < z.im) :
    Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        ((Real.pi : ℂ) / (-Complex.I * z)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ)) := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  obtain ⟨harg_pos, harg_lt⟩ := arg_pos_and_lt_pi_of_im_pos hz
  set b : ℂ := -Complex.I * z
  have hb_ne : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz_ne
  have hpi_b_ne : (Real.pi : ℂ) / b ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hb_ne
  have hexp_neg_half_pi : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [show -((Real.pi / 2 : ℝ) : ℂ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp
  have hb_polar : b = (‖z‖ : ℂ) *
      Complex.exp (((z.arg - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    have hz_pol := (Complex.norm_mul_exp_arg_mul_I z).symm
    calc b = -Complex.I * ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by
          dsimp only [b]; rw [← hz_pol]
      _ = (‖z‖ : ℂ) * (Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((z.arg : ℂ) * Complex.I)) := by rw [hexp_neg_half_pi]; ring
      _ = (‖z‖ : ℂ) * Complex.exp (((z.arg - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hdiv_polar : (Real.pi : ℂ) / b =
      Complex.exp ((Real.log (Real.pi / ‖z‖) : ℂ) +
        ((Real.pi / 2 - z.arg : ℝ) : ℂ) * Complex.I) := by
    rw [hb_polar, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (div_pos Real.pi_pos hz_norm_pos)]
    have hexp_inv : Complex.exp (((Real.pi / 2 - z.arg : ℝ) : ℂ) * Complex.I) =
        (Complex.exp (((z.arg - Real.pi / 2 : ℝ) : ℂ) * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hexp_inv, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hz_norm_pos.ne', Complex.exp_ne_zero]
  have hlog_div : Complex.log ((Real.pi : ℂ) / b) =
      (Real.log (Real.pi / ‖z‖) : ℂ) + ((Real.pi / 2 - z.arg : ℝ) : ℂ) * Complex.I := by
    rw [hdiv_polar]
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      linarith [Real.pi_pos]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      linarith [Real.pi_pos]
  have hlog_z : Complex.log z = (Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I := by
    rw [Complex.log]
  rw [Complex.cpow_def_of_ne_zero hpi_b_ne, Complex.cpow_def_of_ne_zero hz_ne,
    hlog_div, hlog_z, ← Complex.exp_add]
  have hsqrt_pi : ((Real.sqrt Real.pi : ℝ) : ℂ) = Complex.exp ((Real.log Real.pi / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos]
    congr 2; ring
  rw [hsqrt_pi, ← Complex.exp_add]
  congr 1
  rw [Real.log_div Real.pi_pos.ne' hz_norm_pos.ne']
  push_cast
  ring

private lemma neg_I_mul_cpow_neg_half {y : ℝ} (hy : 0 < y) :
    -Complex.I * (-(y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) =
      Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) * ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hy_ne : -(y : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hy.ne')) Complex.I_ne_zero
  have hpolar : -(y : ℂ) * Complex.I =
      Complex.exp ((Real.log y : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hy, Complex.exp_mul_I]
    simp
  have hlog : Complex.log (-(y : ℂ) * Complex.I) =
      (Real.log y : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    rw [hpolar]
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      linarith [Real.pi_pos]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      linarith [Real.pi_pos]
  have hnegI : -Complex.I = Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    simp
  have hy_pow : ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      Complex.exp ((Real.log y * (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.rpow_def_of_pos hy]
  rw [Complex.cpow_def_of_ne_zero hy_ne, hlog, hy_pow]
  conv_lhs => rw [hnegI]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma integral_Ioi_exp_mul_inv_sqrt {z : ℂ} (hz : 0 < z.im) :
    -Complex.I *
        (∫ y in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (y : ℂ)) *
          (-(y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ)) := by
  rw [← MeasureTheory.integral_const_mul]
  have hcongr : EqOn (fun y : ℝ ↦ -Complex.I * (Complex.exp (Complex.I * z * (y : ℂ)) *
      (-(y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))))
      (fun y : ℝ ↦ Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * z * (y : ℂ)) * ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)))
      (Set.Ioi 0) := fun y hy ↦ by
    dsimp only
    rw [← mul_left_comm, neg_I_mul_cpow_neg_half hy]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_const_mul]
  have himg : (fun t : ℝ ↦ t ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact sq_pos_of_pos ht
    · intro hy; exact ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt hy.le⟩
  have hinj : Set.InjOn (fun t : ℝ ↦ t ^ 2) (Set.Ioi (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ h
    have h1 : Real.sqrt (t₁ ^ 2) = Real.sqrt (t₂ ^ 2) := congrArg Real.sqrt h
    rwa [Real.sqrt_sq (Set.mem_Ioi.mp ht₁).le, Real.sqrt_sq (Set.mem_Ioi.mp ht₂).le] at h1
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * t)
      (Set.Ioi 0) t := fun t _ ↦ by
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv hinj (fun y : ℝ ↦ Complex.exp (Complex.I * z * (y : ℂ)) *
      ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
  rw [himg] at hsub
  rw [hsub]
  have hcongr2 : EqOn (fun t : ℝ ↦ |2 * t| • (Complex.exp (Complex.I * z * ((t ^ 2 : ℝ) : ℂ)) *
      (((t ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)))
      (fun t : ℝ ↦ (2 : ℂ) * Complex.exp (-(-Complex.I * z) * (t : ℂ) ^ 2)) (Set.Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    dsimp only
    rw [abs_of_pos (mul_pos two_pos ht_pos), Complex.real_smul]
    have hpow : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
      norm_num
      rw [Real.rpow_neg_one]
    rw [hpow]
    push_cast
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hexp_arg : Complex.I * z * (t : ℂ) ^ 2 = -(-Complex.I * z) * (t : ℂ) ^ 2 := by ring
    rw [hexp_arg]
    field_simp [ht_ne]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr2,
    MeasureTheory.integral_const_mul]
  have hb_re : 0 < (-Complex.I * z).re := by simp [hz]
  rw [integral_gaussian_complex_Ioi hb_re]
  have h2 : (2 : ℂ) * (((Real.pi : ℂ) / (-Complex.I * z)) ^ (1 / 2 : ℂ) / 2) =
      ((Real.pi : ℂ) / (-Complex.I * z)) ^ (1 / 2 : ℂ) := by ring
  rw [h2]
  exact exp_neg_pi_div_four_mul_sqrt_pi_div hz

private lemma integrableOn_exp_neg_mul_inv_sqrt {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-τ * y) * y ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) := by
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    ext y; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h)
      · exact h1
      · exact zero_lt_one.trans h
    · intro hy
      rcases le_or_gt y 1 with hle | hgt
      · exact Or.inl ⟨hy, hle⟩
      · exact Or.inr hgt
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-τ * y) * y ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Set.Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (measurable_id.pow_const _)).aestronglyMeasurable
  have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-τ * y) * y ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
    have hrpow : IntegrableOn (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ))
        (by norm_num)).1
    refine hrpow.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hy.1.le _))]
    have hexp_le : Real.exp (-τ * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
    nlinarith [Real.rpow_nonneg hy.1.le (-(1 / 2 : ℝ))]
  have h2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-τ * y) * y ^ (-(1 / 2 : ℝ))) (Set.Ioi 1) := by
    have hexp : IntegrableOn (fun y : ℝ ↦ Real.exp (-τ * y)) (Set.Ioi 1) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hτ) 1)
    refine hexp.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hy_pos.le _))]
    have hrpow_le : y ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hy.le (by norm_num)
    nlinarith [Real.exp_nonneg (-τ * y)]
  rw [← hunion]
  exact h1.union h2

private lemma contour_inv_sqrt_identity {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) :
    (∫ w in Set.Ioo (0 : ℝ) a, Complex.exp (-z * (w : ℂ)) * ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ)) +
      Complex.I * (∫ y in Set.Ioi (0 : ℝ),
        Complex.exp (-z * ((a : ℂ) - (y : ℂ) * Complex.I)) *
          ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) := by
  let f : ℂ → ℂ := fun w ↦ Complex.exp (-z * w) * w ^ (-(1 / 2 : ℂ))
  have hf_re_pos : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ f w := fun w hw ↦
    (Complex.differentiableAt_exp.comp w ((differentiableAt_const _).mul differentiableAt_id)).mul
      (differentiableAt_id.cpow (differentiableAt_const _) (Or.inl hw))
  have hnorm_exp_sub : ∀ (x y : ℝ),
      ‖Complex.exp (-z * ((x : ℂ) - (y : ℂ) * Complex.I))‖ =
        Real.exp (-z.re * x - z.im * y) := fun x y ↦ by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hnorm_cpow_neg_half : ∀ {w : ℂ}, w ≠ 0 →
      ‖w ^ (-(1 / 2 : ℂ))‖ = ‖w‖ ^ (-(1 / 2 : ℝ)) := fun {w} hw ↦ by
    rw [Complex.norm_cpow_of_ne_zero hw]
    simp
  have hf_rect : ∀ {ε : ℝ}, 0 < ε → ε < a →
      (∫ x in ε..a, f (x : ℂ)) =
        Complex.I * (∫ y in Set.Ioi (0 : ℝ), f ((a : ℂ) - (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in Set.Ioi (0 : ℝ), f ((ε : ℂ) - (y : ℂ) * Complex.I)) := by
    intro ε hε_pos hε_lt
    have hrect_Y : ∀ Y : ℝ, 0 < Y →
        (∫ x in ε..a, f (x : ℂ)) =
          (∫ x in ε..a, f ((x : ℂ) - (Y : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (0 : ℝ)..Y, f ((a : ℂ) - (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (0 : ℝ)..Y, f ((ε : ℂ) - (y : ℂ) * Complex.I)) := by
      intro Y hY
      have hdiff : DifferentiableOn ℂ f
          ([[((ε : ℂ) - (Y : ℂ) * Complex.I).re, (a : ℂ).re]] ×ℂ
            [[((ε : ℂ) - (Y : ℂ) * Complex.I).im, (a : ℂ).im]]) := by
        intro u hu
        have hure : u.re ∈ Set.uIcc ε a := by simpa using hu.1
        rw [Set.uIcc_of_le hε_lt.le] at hure
        exact (hf_re_pos u (hε_pos.trans_le hure.1)).differentiableWithinAt
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
        ((ε : ℂ) - (Y : ℂ) * Complex.I) (a : ℂ) hdiff
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im, mul_one,
        zero_sub, zero_mul, add_zero, Complex.ofReal_zero, smul_eq_mul] at hcauchy
      have hsub_y : ∀ c : ℝ, (∫ y in (-Y)..(0 : ℝ), f ((c : ℂ) + (y : ℂ) * Complex.I)) =
          ∫ y in (0 : ℝ)..Y, f ((c : ℂ) - (y : ℂ) * Complex.I) := fun c ↦ by
        have hc := intervalIntegral.integral_comp_neg
          (a := 0) (b := Y) (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * Complex.I))
        simp only [neg_zero, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hc
        exact hc.symm
      rw [hsub_y a, hsub_y ε] at hcauchy
      have hbot : (∫ x in ε..a, f ((x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I)) =
          ∫ x in ε..a, f ((x : ℂ) - (Y : ℂ) * Complex.I) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        congr 1; push_cast; ring
      rw [hbot] at hcauchy
      linear_combination -hcauchy
    have hint_vert : ∀ {c : ℝ}, 0 < c →
        IntegrableOn (fun y : ℝ ↦ f ((c : ℂ) - (y : ℂ) * Complex.I)) (Set.Ioi 0) := by
      intro c hc
      have hcont : ContinuousOn (fun y : ℝ ↦ f ((c : ℂ) - (y : ℂ) * Complex.I)) (Set.Ioi 0) := by
        intro y _
        have hre : 0 < ((c : ℂ) - (y : ℂ) * Complex.I).re := by simp [hc]
        have hcomp : ContinuousAt (fun t : ℝ ↦ (c : ℂ) - (t : ℂ) * Complex.I) y :=
          continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
        exact (ContinuousAt.comp (g := f) (f := fun t : ℝ ↦ (c : ℂ) - (t : ℂ) * Complex.I)
          (hf_re_pos _ hre).continuousAt hcomp).continuousWithinAt
      have hdom : IntegrableOn (fun y : ℝ ↦ Real.exp (-z.re * c) * c ^ (-(1 / 2 : ℝ)) *
          Real.exp (-z.im * y)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul _
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      have hne : (c : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hc_le : c ≤ ‖(c : ℂ) - (y : ℂ) * Complex.I‖ := by
        have hre : ((c : ℂ) - (y : ℂ) * Complex.I).re = c := by simp
        calc c = |((c : ℂ) - (y : ℂ) * Complex.I).re| := by rw [hre, abs_of_pos hc]
          _ ≤ ‖(c : ℂ) - (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      dsimp only [f]
      rw [norm_mul, hnorm_exp_sub, hnorm_cpow_neg_half hne, sub_eq_add_neg, Real.exp_add]
      have hrpow_le : ‖(c : ℂ) - (y : ℂ) * Complex.I‖ ^ (-(1 / 2 : ℝ)) ≤ c ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hc hc_le (by norm_num)
      calc Real.exp (-z.re * c) * Real.exp (-(z.im * y)) *
              ‖(c : ℂ) - (y : ℂ) * Complex.I‖ ^ (-(1 / 2 : ℝ))
          ≤ Real.exp (-z.re * c) * Real.exp (-(z.im * y)) * c ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        _ = Real.exp (-z.re * c) * c ^ (-(1 / 2 : ℝ)) * Real.exp (-z.im * y) := by
            rw [neg_mul]; ring
    have hbot_tendsto : Tendsto (fun Y : ℝ ↦ ∫ x in ε..a, f ((x : ℂ) - (Y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ᶠ Y : ℝ in atTop,
          ‖∫ x in ε..a, f ((x : ℂ) - (Y : ℂ) * Complex.I)‖ ≤
            (a - ε) * (Real.exp (|z.re| * a) * ε ^ (-(1 / 2 : ℝ))) * Real.exp (-z.im * Y) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y _
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := ε) (b := a) (f := fun x : ℝ ↦ f ((x : ℂ) - (Y : ℂ) * Complex.I))
          (C := Real.exp (|z.re| * a) * ε ^ (-(1 / 2 : ℝ)) * Real.exp (-z.im * Y)) fun x hx ↦ by
          rw [Set.uIoc_of_le hε_lt.le] at hx
          have hx_pos : 0 < x := hε_pos.trans hx.1
          have hne : (x : ℂ) - (Y : ℂ) * Complex.I ≠ 0 := by
            intro h0; have := congrArg Complex.re h0; simp at this; linarith
          have hx_le : ε ≤ ‖(x : ℂ) - (Y : ℂ) * Complex.I‖ := by
            have hre : ((x : ℂ) - (Y : ℂ) * Complex.I).re = x := by simp
            calc ε ≤ x := hx.1.le
              _ = |((x : ℂ) - (Y : ℂ) * Complex.I).re| := by rw [hre, abs_of_pos hx_pos]
              _ ≤ ‖(x : ℂ) - (Y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
          dsimp only [f]
          rw [norm_mul, hnorm_exp_sub, hnorm_cpow_neg_half hne, sub_eq_add_neg, Real.exp_add]
          have hexp1 : Real.exp (-z.re * x) ≤ Real.exp (|z.re| * a) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : -z.re ≤ |z.re| := neg_le_abs z.re
            calc -z.re * x ≤ |z.re| * x := mul_le_mul_of_nonneg_right h1 hx_pos.le
              _ ≤ |z.re| * a := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
          have hrpow : ‖(x : ℂ) - (Y : ℂ) * Complex.I‖ ^ (-(1 / 2 : ℝ)) ≤ ε ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hε_pos hx_le (by norm_num)
          have h12 := mul_le_mul hexp1 hrpow (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.exp_nonneg _)
          have hneg : -(z.im * Y) = -z.im * Y := by ring
          rw [hneg]
          nlinarith [Real.exp_nonneg (-z.im * Y)]
        rw [abs_of_pos (sub_pos.mpr hε_lt)] at hle
        linarith
      have hzero : Tendsto (fun Y : ℝ ↦ (a - ε) * (Real.exp (|z.re| * a) * ε ^ (-(1 / 2 : ℝ))) *
          Real.exp (-z.im * Y)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id)).const_mul
          ((a - ε) * (Real.exp (|z.re| * a) * ε ^ (-(1 / 2 : ℝ))))
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero
    have ha_tendsto := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 (hint_vert ha)
      tendsto_id
    have hε_tendsto := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 (hint_vert hε_pos)
      tendsto_id
    have hrhs_tendsto : Tendsto (fun Y : ℝ ↦
        (∫ x in ε..a, f ((x : ℂ) - (Y : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (0 : ℝ)..Y, f ((a : ℂ) - (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..Y, f ((ε : ℂ) - (y : ℂ) * Complex.I)))
        atTop (𝓝 (Complex.I * (∫ y in Set.Ioi (0 : ℝ), f ((a : ℂ) - (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in Set.Ioi (0 : ℝ), f ((ε : ℂ) - (y : ℂ) * Complex.I)))) := by
      simpa using (hbot_tendsto.add (ha_tendsto.const_mul Complex.I)).sub
        (hε_tendsto.const_mul Complex.I)
    have hconst_tendsto : Tendsto (fun _ : ℝ ↦ ∫ x in ε..a, f (x : ℂ)) atTop
        (𝓝 (∫ x in ε..a, f (x : ℂ))) := tendsto_const_nhds
    have hev : (fun _ : ℝ ↦ ∫ x in ε..a, f (x : ℂ)) =ᶠ[atTop]
        (fun Y : ℝ ↦ (∫ x in ε..a, f ((x : ℂ) - (Y : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (0 : ℝ)..Y, f ((a : ℂ) - (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (0 : ℝ)..Y, f ((ε : ℂ) - (y : ℂ) * Complex.I))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
      exact hrect_Y Y hY
    exact tendsto_nhds_unique hconst_tendsto (hrhs_tendsto.congr' hev.symm)
  let seq : ℕ → ℝ := fun k ↦ a / ((k : ℝ) + 2)
  have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ div_pos ha (by positivity)
  have hseq_lt : ∀ k : ℕ, seq k < a := fun k ↦ by
    dsimp only [seq]
    have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_lt_self ha hgt1
  have hseq_zero : Tendsto seq atTop (𝓝 0) := by
    have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [seq] using tendsto_const_nhds.div_atTop hadd
  have hlhs_tendsto : Tendsto (fun k : ℕ ↦ ∫ x in seq k..a, f (x : ℂ)) atTop
      (𝓝 (∫ w in Set.Ioo (0 : ℝ) a,
        Complex.exp (-z * (w : ℂ)) * ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) := by
    have hrewrite : ∀ k : ℕ, (∫ x in seq k..a, f (x : ℂ)) =
        ∫ w in Set.Ioo (0 : ℝ) a,
          Set.indicator (Set.Ioc (seq k) a) (fun x : ℝ ↦ f (x : ℂ)) w := fun k ↦ by
      rw [intervalIntegral.integral_of_le (hseq_lt k).le,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc]
      have hinter : Set.Ioc (seq k) a ∩ Set.Ioo 0 a = Set.Ioo (seq k) a := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
        constructor
        · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; exact ⟨h1, h4⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, ⟨(hseq_pos k).trans h1, h2⟩⟩
      rw [hinter, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simp_rw [hrewrite]
    have hcongr_lim : (∫ w in Set.Ioo (0 : ℝ) a,
        Complex.exp (-z * (w : ℂ)) * ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
        ∫ w in Set.Ioo (0 : ℝ) a, f (w : ℂ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
      dsimp only [f]
      congr 1
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
        Complex.ofReal_cpow hw.1.le]
    rw [hcongr_lim]
    have hbound_int : Integrable (fun w : ℝ ↦ Real.exp (|z.re| * a) * w ^ (-(1 / 2 : ℝ)))
        (volume.restrict (Set.Ioo 0 a)) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (r := -(1 / 2 : ℝ))
        (by norm_num)).1.mono_set Set.Ioo_subset_Ioc_self).const_mul _
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun w : ℝ ↦ Real.exp (|z.re| * a) * w ^ (-(1 / 2 : ℝ))) ?_ hbound_int ?_ ?_
    · intro k
      have hcont : ContinuousOn (fun w : ℝ ↦ f (w : ℂ)) (Set.Ioo 0 a) := fun w hw ↦
        ((hf_re_pos (w : ℂ) (by simpa using hw.1)).continuousAt.comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt
      exact (hcont.aestronglyMeasurable measurableSet_Ioo).indicator measurableSet_Ioc
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      by_cases hmem : w ∈ Set.Ioc (seq k) a
      · rw [Set.indicator_of_mem hmem]
        have hne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.1.ne'
        dsimp only [f]
        rw [norm_mul, Complex.norm_exp, hnorm_cpow_neg_half hne, Complex.norm_real,
          Real.norm_of_nonneg hw.1.le]
        have hre : (-z * (w : ℂ)).re ≤ |z.re| * a := by
          simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          calc -z.re * w ≤ |z.re| * w := mul_le_mul_of_nonneg_right (neg_le_abs z.re) hw.1.le
            _ ≤ |z.re| * a := mul_le_mul_of_nonneg_left hw.2.le (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre)
          (Real.rpow_nonneg hw.1.le _)
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hw.1.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hseq_zero.eventually (gt_mem_nhds hw.1)] with k hk
      exact (Set.indicator_of_mem (show w ∈ Set.Ioc (seq k) a from ⟨hk, hw.2.le⟩)
        (fun x : ℝ ↦ f (x : ℂ))).symm
  have hrhs_tendsto : Tendsto
      (fun k : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), f ((seq k : ℂ) - (y : ℂ) * Complex.I)) atTop
      (𝓝 (∫ y in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * z * (y : ℂ)) * (-(y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))) := by
    have hbound_int : Integrable (fun y : ℝ ↦ Real.exp (|z.re| * a) *
        (Real.exp (-z.im * y) * y ^ (-(1 / 2 : ℝ)))) (volume.restrict (Set.Ioi 0)) :=
      (integrableOn_exp_neg_mul_inv_sqrt hz).const_mul _
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y : ℝ ↦ Real.exp (|z.re| * a) * (Real.exp (-z.im * y) * y ^ (-(1 / 2 : ℝ))))
      ?_ hbound_int ?_ ?_
    · intro k
      have hcont : ContinuousOn (fun y : ℝ ↦ f ((seq k : ℂ) - (y : ℂ) * Complex.I)) (Set.Ioi 0) :=
        fun y _ ↦
          (ContinuousAt.comp (g := f) (f := fun t : ℝ ↦ (seq k : ℂ) - (t : ℂ) * Complex.I)
            (hf_re_pos _ (by simp [hseq_pos k])).continuousAt
            (continuousAt_const.sub
              (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hne : (seq k : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith [hseq_pos k]
      have hy_le : y ≤ ‖(seq k : ℂ) - (y : ℂ) * Complex.I‖ := by
        have him : ((seq k : ℂ) - (y : ℂ) * Complex.I).im = -y := by simp
        calc y = |-y| := by rw [abs_neg, abs_of_pos hy]
          _ = |((seq k : ℂ) - (y : ℂ) * Complex.I).im| := by rw [him]
          _ ≤ ‖(seq k : ℂ) - (y : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      dsimp only [f]
      rw [norm_mul, hnorm_exp_sub, hnorm_cpow_neg_half hne, sub_eq_add_neg, Real.exp_add]
      have hexp1 : Real.exp (-z.re * seq k) ≤ Real.exp (|z.re| * a) := by
        refine Real.exp_le_exp.mpr ?_
        calc -z.re * seq k ≤ |z.re| * seq k :=
              mul_le_mul_of_nonneg_right (neg_le_abs z.re) (hseq_pos k).le
          _ ≤ |z.re| * a := mul_le_mul_of_nonneg_left (hseq_lt k).le (abs_nonneg _)
      have hrpow : ‖(seq k : ℂ) - (y : ℂ) * Complex.I‖ ^ (-(1 / 2 : ℝ)) ≤ y ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hy hy_le (by norm_num)
      have hneg : -(z.im * y) = -z.im * y := by ring
      rw [hneg]
      have h12 := mul_le_mul hexp1 hrpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _)
      nlinarith [Real.exp_nonneg (-z.im * y)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hslit : -(y : ℂ) * Complex.I ∈ Complex.slitPlane := by
        right; simp [hy.ne']
      have hlim_arg : Tendsto (fun k : ℕ ↦ (seq k : ℂ) - (y : ℂ) * Complex.I) atTop
          (𝓝 (-(y : ℂ) * Complex.I)) := by
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hseq_zero).sub
          (tendsto_const_nhds (x := (y : ℂ) * Complex.I))
      have hf_cont : ContinuousAt f (-(y : ℂ) * Complex.I) :=
        (Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul continuousAt_id)).mul
          ((hasDerivAt_id (-(y : ℂ) * Complex.I)).cpow_const hslit).continuousAt
      have heq_f : f (-(y : ℂ) * Complex.I) =
          Complex.exp (Complex.I * z * (y : ℂ)) * (-(y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) := by
        dsimp only [f]; congr 2; ring
      rw [← heq_f]
      exact hf_cont.tendsto.comp hlim_arg
  have hcomb_tendsto : Tendsto (fun k : ℕ ↦ ∫ x in seq k..a, f (x : ℂ)) atTop
      (𝓝 (Complex.I * (∫ y in Set.Ioi (0 : ℝ), f ((a : ℂ) - (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.I * z * (y : ℂ)) * (-(y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))))) := by
    have h := (tendsto_const_nhds (x := Complex.I *
      (∫ y in Set.Ioi (0 : ℝ), f ((a : ℂ) - (y : ℂ) * Complex.I)))).sub
      (hrhs_tendsto.const_mul Complex.I)
    refine h.congr fun k ↦ (hf_rect (hseq_pos k) (hseq_lt k)).symm
  have heq := tendsto_nhds_unique hlhs_tendsto hcomb_tendsto
  rw [heq, sub_eq_add_neg, ← neg_mul, integral_Ioi_exp_mul_inv_sqrt hz, add_comm]

/-- Contour-deformed upper-half-plane asymptotic for the inverse-square-root Laplace integral
$\int_0^a e^{-z w} w^{-1/2}\,dw$ ($a > 0$, $\mathrm{Im}\, z > 0$). -/
theorem contour_inv_sqrt_asymp {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.im) :
    ‖Complex.exp ((a : ℂ) * z) *
        (∫ w in Set.Ioo (0 : ℝ) a,
          Complex.exp (-z * (w : ℂ)) * ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) -
      (((Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ)) * Complex.exp ((a : ℂ) * z) -
        ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / z)‖ ≤
      (a ^ (-(3 / 2 : ℝ)) / 2) / (‖z‖ * z.im) := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  rw [contour_inv_sqrt_identity ha hz, mul_add]
  have hcancel : Complex.exp ((a : ℂ) * z) * (Complex.I *
      (∫ y in Set.Ioi (0 : ℝ), Complex.exp (-z * ((a : ℂ) - (y : ℂ) * Complex.I)) *
        ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))) =
      Complex.I * (∫ y in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (y : ℂ)) *
        ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) := by
    rw [mul_left_comm, ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [hcancel]
  have hnorm_cpow : ∀ {w : ℂ}, w ≠ 0 → ∀ r : ℝ, ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := fun {w} hw r ↦ by
    rw [Complex.norm_cpow_of_ne_zero hw]
    simp
  let g : ℝ → ℂ := fun y ↦ (Complex.exp (Complex.I * z * (y : ℂ)) / z) *
    ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))
  let g' : ℝ → ℂ := fun y ↦
    Complex.I * Complex.exp (Complex.I * z * (y : ℂ)) *
      ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) +
    (Complex.I / (2 * z)) * Complex.exp (Complex.I * z * (y : ℂ)) *
      ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ))
  have hg_deriv : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' y) y := fun y _ ↦ by
    have hre : 0 < ((a : ℂ) - (y : ℂ) * Complex.I).re := by simp [ha]
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * z * (t : ℂ)) / z)
        (Complex.I * Complex.exp (Complex.I * z * (y : ℂ))) y := by
      have ha1 : HasDerivAt (fun t : ℝ ↦ Complex.I * z * (t : ℂ)) (Complex.I * z) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * z)
      have ha2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * z * (t : ℂ)))
          ((Complex.I * z) * Complex.exp (Complex.I * z * (y : ℂ))) y := by
        simpa [Function.comp_def, smul_eq_mul] using (Complex.hasDerivAt_exp _).scomp y ha1
      have ha3 := ha2.div_const z
      have hsimp : (Complex.I * z) * Complex.exp (Complex.I * z * (y : ℂ)) / z =
          Complex.I * Complex.exp (Complex.I * z * (y : ℂ)) := by field_simp [hz_ne]
      rwa [hsimp] at ha3
    have h2 : HasDerivAt (fun t : ℝ ↦ ((a : ℂ) - (t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
        ((Complex.I / 2) * ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ))) y := by
      have hb1 : HasDerivAt (fun t : ℝ ↦ (a : ℂ) - (t : ℂ) * Complex.I) (-Complex.I) y := by
        have h := (hasDerivAt_const y (a : ℂ)).sub
          ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I)
        have hfn : ((fun _ : ℝ ↦ (a : ℂ)) - fun t : ℝ ↦ Complex.ofRealCLM t * Complex.I) =
            fun t : ℝ ↦ (a : ℂ) - (t : ℂ) * Complex.I := by
          ext t; rfl
        have hval : (0 : ℂ) - Complex.ofRealCLM 1 * Complex.I = -Complex.I := by simp
        rwa [hfn, hval] at h
      have hb_cpow : HasDerivAt (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ)))
          (-(1 / 2 : ℂ) * ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - 1) * 1)
          ((a : ℂ) - (y : ℂ) * Complex.I) :=
        (hasDerivAt_id ((a : ℂ) - (y : ℂ) * Complex.I)).cpow_const (Or.inl hre)
      have hb2 : HasDerivAt (fun t : ℝ ↦ ((a : ℂ) - (t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))
          (-Complex.I * (-(1 / 2 : ℂ) *
            ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - 1) * 1)) y := by
        simpa [Function.comp_def, smul_eq_mul] using hb_cpow.scomp y hb1
      have hsimp : -Complex.I * (-(1 / 2 : ℂ) *
          ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - 1) * 1) =
          (Complex.I / 2) * ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ)) := by
        rw [show -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) by norm_num]; ring
      rwa [hsimp] at hb2
    convert h1.mul h2 using 1
    dsimp only [g']
    ring
  have hnorm_exp_Iy : ∀ y : ℝ, ‖Complex.exp (Complex.I * z * (y : ℂ))‖ = Real.exp (-z.im * y) := by
    intro y
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_sub, mul_zero, sub_zero]
  have hint_term : ∀ (r : ℝ), r ≤ 0 →
      IntegrableOn (fun y : ℝ ↦ Complex.exp (Complex.I * z * (y : ℂ)) *
        ((a : ℂ) - (y : ℂ) * Complex.I) ^ (r : ℂ)) (Set.Ioi 0) := by
    intro r hr
    have hcont : ContinuousOn (fun y : ℝ ↦ Complex.exp (Complex.I * z * (y : ℂ)) *
        ((a : ℂ) - (y : ℂ) * Complex.I) ^ (r : ℂ)) (Set.Ioi 0) := fun y _ ↦ by
      have hre : 0 < ((a : ℂ) - (y : ℂ) * Complex.I).re := by simp [ha]
      have hcpow_cont : ContinuousAt (fun w : ℂ ↦ w ^ (r : ℂ)) ((a : ℂ) - (y : ℂ) * Complex.I) :=
        ((hasDerivAt_id _).cpow_const (Or.inl hre)).continuousAt
      have hsub_cont : ContinuousAt (fun t : ℝ ↦ (a : ℂ) - (t : ℂ) * Complex.I) y :=
        continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousAt.mul
        (ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (r : ℂ))
          (f := fun t : ℝ ↦ (a : ℂ) - (t : ℂ) * Complex.I) hcpow_cont hsub_cont)).continuousWithinAt
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul (a ^ r)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    have hne : (a : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have ha_le : a ≤ ‖(a : ℂ) - (y : ℂ) * Complex.I‖ := by
      have hre : ((a : ℂ) - (y : ℂ) * Complex.I).re = a := by simp
      calc a = |((a : ℂ) - (y : ℂ) * Complex.I).re| := by rw [hre, abs_of_pos ha]
        _ ≤ ‖(a : ℂ) - (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    rw [norm_mul, hnorm_exp_Iy y, hnorm_cpow hne r, mul_comm (a ^ r)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ha_le hr) (Real.exp_nonneg _)
  have h1_int : IntegrableOn (fun y : ℝ ↦ Complex.I * Complex.exp (Complex.I * z * (y : ℂ)) *
      ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun y : ℝ ↦ Complex.I * (Complex.exp (Complex.I * z * (y : ℂ)) *
        ((a : ℂ) - (y : ℂ) * Complex.I) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ))) (Set.Ioi 0) :=
      (hint_term (-(1 / 2 : ℝ)) (by norm_num)).const_mul Complex.I
    refine h1.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp only [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num]
    ring
  have h2_int : IntegrableOn (fun y : ℝ ↦ (Complex.I / (2 * z)) *
      Complex.exp (Complex.I * z * (y : ℂ)) *
      ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ))) (Set.Ioi 0) := by
    have h2 : IntegrableOn (fun y : ℝ ↦ (Complex.I / (2 * z)) *
        (Complex.exp (Complex.I * z * (y : ℂ)) *
        ((a : ℂ) - (y : ℂ) * Complex.I) ^ ((-(3 / 2 : ℝ) : ℝ) : ℂ))) (Set.Ioi 0) :=
      (hint_term (-(3 / 2 : ℝ)) (by norm_num)).const_mul (Complex.I / (2 * z))
    refine h2.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp only [show (-(3 / 2 : ℂ)) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by norm_num]
    ring
  have hg'_int : IntegrableOn g' (Set.Ioi 0) := h1_int.add h2_int
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ y : ℝ, ‖g y‖ ≤ (a ^ (-(1 / 2 : ℝ)) / ‖z‖) * Real.exp (-z.im * y) := fun y ↦ by
      have hne : (a : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have ha_le : a ≤ ‖(a : ℂ) - (y : ℂ) * Complex.I‖ := by
        have hre : ((a : ℂ) - (y : ℂ) * Complex.I).re = a := by simp
        calc a = |((a : ℂ) - (y : ℂ) * Complex.I).re| := by rw [hre, abs_of_pos ha]
          _ ≤ ‖(a : ℂ) - (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      dsimp only [g]
      rw [norm_mul, norm_div, hnorm_exp_Iy y,
        show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num, hnorm_cpow hne]
      have hrp := Real.rpow_le_rpow_of_nonpos ha ha_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      calc Real.exp (-z.im * y) / ‖z‖ * ‖(a : ℂ) - (y : ℂ) * Complex.I‖ ^ (-(1 / 2 : ℝ))
          ≤ Real.exp (-z.im * y) / ‖z‖ * a ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrp (div_nonneg (Real.exp_nonneg _) (norm_nonneg _))
        _ = (a ^ (-(1 / 2 : ℝ)) / ‖z‖) * Real.exp (-z.im * y) := by ring
    have hzero : Tendsto (fun y : ℝ ↦ (a ^ (-(1 / 2 : ℝ)) / ‖z‖) * Real.exp (-z.im * y))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hz) tendsto_id)).const_mul
        (a ^ (-(1 / 2 : ℝ)) / ‖z‖)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv hg'_int hg_tendsto
  have hg0 : g 0 = ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / z := by
    dsimp only [g]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_mul, sub_zero]
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow ha.le]
    ring
  rw [hg0, zero_sub] at hftc
  rw [MeasureTheory.integral_add h1_int h2_int] at hftc
  have hI1 : (∫ y in Set.Ioi (0 : ℝ), Complex.I * Complex.exp (Complex.I * z * (y : ℂ)) *
      ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) =
      Complex.I * ∫ y in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (y : ℂ)) *
        ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext y; ring
  have hI2 : (∫ y in Set.Ioi (0 : ℝ), (Complex.I / (2 * z)) *
      Complex.exp (Complex.I * z * (y : ℂ)) *
      ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ))) =
      (Complex.I / (2 * z)) * ∫ y in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (y : ℂ)) *
        ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext y; ring
  rw [hI1, hI2] at hftc
  have hdiff_eq :
      (((Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ)) * Complex.exp ((a : ℂ) * z) +
          Complex.I * ∫ y in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (y : ℂ)) *
            ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) -
        (((Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ)) * Complex.exp ((a : ℂ) * z) -
          ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / z) =
      -((Complex.I / (2 * z)) * ∫ y in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (y : ℂ)) *
        ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ))) := by
    linear_combination hftc
  rw [mul_comm (Complex.exp ((a : ℂ) * z)), hdiff_eq, norm_neg, norm_mul, norm_div,
    Complex.norm_I, norm_mul, Complex.norm_ofNat]
  have hrem : ‖∫ y in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (y : ℂ)) *
      ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ))‖ ≤ a ^ (-(3 / 2 : ℝ)) / z.im := by
    have hdom_int : IntegrableOn (fun y : ℝ ↦ a ^ (-(3 / 2 : ℝ)) * Real.exp (-z.im * y))
        (Set.Ioi 0) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul _
    have hle := MeasureTheory.norm_integral_le_of_norm_le
      (f := fun y : ℝ ↦ Complex.exp (Complex.I * z * (y : ℂ)) *
        ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ))) hdom_int (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      have hne : (a : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have ha_le : a ≤ ‖(a : ℂ) - (y : ℂ) * Complex.I‖ := by
        have hre : ((a : ℂ) - (y : ℂ) * Complex.I).re = a := by simp
        calc a = |((a : ℂ) - (y : ℂ) * Complex.I).re| := by rw [hre, abs_of_pos ha]
          _ ≤ ‖(a : ℂ) - (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      rw [norm_mul, hnorm_exp_Iy y,
        show (-(3 / 2 : ℂ)) = ((-(3 / 2 : ℝ) : ℝ) : ℂ) by norm_num, hnorm_cpow hne,
        mul_comm (a ^ (-(3 / 2 : ℝ)))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha ha_le (by norm_num)) (Real.exp_nonneg _))
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hz) 0] at hle
    simpa [mul_zero, Real.exp_zero, div_eq_mul_inv] using hle
  calc 1 / (2 * ‖z‖) * ‖∫ y in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (y : ℂ)) *
          ((a : ℂ) - (y : ℂ) * Complex.I) ^ (-(3 / 2 : ℂ))‖
      ≤ 1 / (2 * ‖z‖) * (a ^ (-(3 / 2 : ℝ)) / z.im) :=
        mul_le_mul_of_nonneg_left hrem (by positivity)
    _ = (a ^ (-(3 / 2 : ℝ)) / 2) / (‖z‖ * z.im) := by ring

end ContourAsymptotics

end Papers.arxiv_2502_05128
