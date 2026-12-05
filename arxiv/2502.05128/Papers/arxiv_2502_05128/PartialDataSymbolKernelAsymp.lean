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

public import Papers.arxiv_2502_05128.PartialDataSymbolAsymp

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2502_05128.PartialDataSymbolContour

/-!
# Smooth Kernel Decomposition and Upper-Half-Plane Asymptotics of `mellinSymbolExt`

This module combines the Taylor tail estimate (`phiTaylorSeries_asymp`), the contour-deformed
inverse-square-root Laplace asymptotic (`contour_inv_sqrt_asymp`), and a smooth $C^2$ Chebyshev
decomposition of `vLineKernel θ n (exp(a - w))` (`a = -log(sin θ)`) with integration by parts to
prove `mellinSymbolExt_asymp` on $\{z \in \mathbb{C} \mid \mathrm{Re}\, z < 0,
\mathrm{Im}\, z > 0\}$ under standard Lean axioms.
-/

public section

open MeasureTheory Set Filter Real Complex
open scoped Topology Interval ContDiff

namespace Papers.arxiv_2502_05128

section SmoothKernelAsymptotics

private lemma sin_pos_and_lt_one'' {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) :
    0 < Real.sin θ ∧ Real.sin θ < 1 := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  exact ⟨hsin_pos, by nlinarith [Real.sin_sq_add_cos_sq θ]⟩

private noncomputable def sincExp (w : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.exp (-2 * w * t)

private lemma sincExp_zero : sincExp 0 = 1 := by
  simp [sincExp]

private lemma sincExp_pos (w : ℝ) : 0 < sincExp w := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-2 * w * t)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.exp (-2 * |w|) ≤ Real.exp (-2 * w * t) := fun t ht ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hab : -2 * |w| ≤ -2 * |w| * t := by nlinarith [ht.2, abs_nonneg w]
    have hbw : -2 * |w| * t ≤ -2 * w * t := by nlinarith [ht.1, le_abs_self w, neg_le_abs w]
    linarith
  have hmono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint hlow
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
  exact (Real.exp_pos _).trans_le hmono

private lemma sincExp_eq_div {w : ℝ} (hw : w ≠ 0) :
    sincExp w = (1 - Real.exp (-2 * w)) / (2 * w) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * w * x) / (-2 * w)) (Real.exp (-2 * w * t)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -2 * w * x) (-2 * w) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * w)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * w * x) / (-2 * w))
          (Real.exp (-2 * w * t) * (-2 * w) / (-2 * w)) t :=
        ((Real.hasDerivAt_exp _).comp t h1).div_const (-2 * w)
      have hne : -2 * w ≠ 0 := mul_ne_zero (by norm_num) hw
      rw [mul_div_cancel_right₀ _ hne] at h2
      exact h2
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-2 * w * t)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [sincExp, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, Real.exp_zero]
  field_simp [hw]
  ring

private lemma hasDerivAt_sincExp_aux (k : ℕ) (w₀ : ℝ) :
    HasDerivAt (fun w : ℝ ↦ ∫ t in (0 : ℝ)..1, (-2 * t) ^ k * Real.exp (-2 * w * t))
      (∫ t in (0 : ℝ)..1, (-2 * t) ^ (k + 1) * Real.exp (-2 * w₀ * t)) w₀ := by
  let F : ℝ → ℝ → ℝ := fun w t ↦ (-2 * t) ^ k * Real.exp (-2 * w * t)
  let F' : ℝ → ℝ → ℝ := fun w t ↦ (-2 * t) ^ (k + 1) * Real.exp (-2 * w * t)
  have hmeas_F : ∀ w : ℝ, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioc 0 1)) := fun w ↦
    (((continuous_const.mul continuous_id).pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioc 0 1)) :=
    (((continuous_const.mul continuous_id).pow (k + 1)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F w₀) (volume.restrict (Set.Ioc 0 1)) :=
    ((((continuous_const.mul continuous_id).pow k).mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  let M : ℝ := 2 ^ (k + 1) * Real.exp (2 * (|w₀| + 1))
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ∀ w ∈ Metric.ball w₀ 1,
      ‖F' w t‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
    have hd : |w - w₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hw
    have hw_abs : |w| ≤ |w₀| + 1 := by
      have h := abs_add_le (w - w₀) w₀
      rw [sub_add_cancel] at h; linarith
    dsimp only [F', M]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_neg, abs_of_pos two_pos,
      abs_of_pos ht.1, abs_of_pos (Real.exp_pos _)]
    have ht_pow : (2 * t) ^ (k + 1) ≤ 2 ^ (k + 1) :=
      pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) _
    have hexp : Real.exp (-2 * w * t) ≤ Real.exp (2 * (|w₀| + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : -2 * w * t ≤ 2 * |w| * t := by nlinarith [ht.1, neg_le_abs w]
      nlinarith [ht.2, abs_nonneg w]
    exact mul_le_mul ht_pow hexp (Real.exp_nonneg _) (by positivity)
  have hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ∀ w ∈ Metric.ball w₀ 1,
      HasDerivAt (fun x ↦ F x t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _ w _
    have h1 : HasDerivAt (fun x : ℝ ↦ -2 * x * t) (-2 * t) w := by
      have h := ((hasDerivAt_id w).const_mul (-2 : ℝ)).mul_const t
      simpa using h
    have h2 := ((Real.hasDerivAt_exp _).comp w h1).const_mul ((-2 * t) ^ k)
    have hval : (-2 * t) ^ k * (Real.exp (-2 * w * t) * (-2 * t)) = F' w t := by
      dsimp only [F']; rw [pow_succ]; ring
    rw [hval] at h2
    exact h2
  have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ zero_lt_one)
    (Filter.Eventually.of_forall hmeas_F) hF_int hmeas_F' hbound
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hderiv
  simpa only [intervalIntegral.integral_of_le zero_le_one] using hhas.2

private lemma contDiff_sincExp : ContDiff ℝ 2 sincExp := by
  have h1 : ∀ w, HasDerivAt sincExp (∫ t in (0 : ℝ)..1, (-2 * t) * Real.exp (-2 * w * t)) w := by
    intro w
    convert hasDerivAt_sincExp_aux 0 w using 1
    · ext x; simp [sincExp]
    · simp only [zero_add, pow_one]
  have h2 : ∀ w, HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, (-2 * t) * Real.exp (-2 * x * t))
      (∫ t in (0 : ℝ)..1, (-2 * t) ^ 2 * Real.exp (-2 * w * t)) w := by
    intro w
    convert hasDerivAt_sincExp_aux 1 w using 1
    ext x; simp only [pow_one]
  have h3 : ∀ w, HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, (-2 * t) ^ 2 * Real.exp (-2 * x * t))
      (∫ t in (0 : ℝ)..1, (-2 * t) ^ 3 * Real.exp (-2 * w * t)) w :=
    fun w ↦ hasDerivAt_sincExp_aux 2 w
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun w ↦ (h1 w).differentiableAt, fun h ↦ by simp at h, ?_⟩
  have hd1 : deriv sincExp = fun w ↦ ∫ t in (0 : ℝ)..1, (-2 * t) * Real.exp (-2 * w * t) := by
    ext w; exact (h1 w).deriv
  rw [hd1, Nat.cast_one, contDiff_one_iff_deriv]
  refine ⟨fun w ↦ (h2 w).differentiableAt, ?_⟩
  have hd2 : deriv (fun w ↦ ∫ t in (0 : ℝ)..1, (-2 * t) * Real.exp (-2 * w * t)) =
      fun w ↦ ∫ t in (0 : ℝ)..1, (-2 * t) ^ 2 * Real.exp (-2 * w * t) := by
    ext w; exact (h2 w).deriv
  rw [hd2]
  exact Differentiable.continuous fun w ↦ (h3 w).differentiableAt

private noncomputable def psiSmooth (n : ℤ) (w : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ n.natAbs).eval (Real.exp (-w)) * (Real.sqrt (sincExp w))⁻¹

private lemma psiSmooth_zero (n : ℤ) : psiSmooth n 0 = 1 := by
  dsimp only [psiSmooth]
  rw [neg_zero, Real.exp_zero, sincExp_zero, Real.sqrt_one, inv_one, mul_one]
  have h := Polynomial.Chebyshev.T_real_cos (n := (n.natAbs : ℤ)) (θ := 0)
  rw [Real.cos_zero, mul_zero, Real.cos_zero] at h
  exact h

private lemma contDiff_psiSmooth (n : ℤ) : ContDiff ℝ 2 (psiSmooth n) := by
  have hpoly : ContDiff ℝ 2 (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ n.natAbs).eval x) := by
    have heq : (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ n.natAbs).eval x) =
        fun x : ℝ ↦ ∑ i ∈ (Polynomial.Chebyshev.T ℝ n.natAbs).support,
          (Polynomial.Chebyshev.T ℝ n.natAbs).coeff i * x ^ i := by
      ext x; exact Polynomial.eval_eq_sum
    rw [heq]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
  have hcheb : ContDiff ℝ 2
      (fun w : ℝ ↦ (Polynomial.Chebyshev.T ℝ n.natAbs).eval (Real.exp (-w))) :=
    hpoly.comp (Real.contDiff_exp.comp contDiff_neg)
  have hsqrt_eq : (fun w : ℝ ↦ (Real.sqrt (sincExp w))⁻¹) =
      fun w : ℝ ↦ sincExp w ^ (-(1 / 2 : ℝ)) := by
    ext w
    rw [Real.rpow_neg (sincExp_pos w).le, Real.sqrt_eq_rpow]
  have hsqrt : ContDiff ℝ 2 (fun w : ℝ ↦ (Real.sqrt (sincExp w))⁻¹) := by
    rw [hsqrt_eq]
    exact contDiff_sincExp.rpow_const_of_ne fun w ↦ (sincExp_pos w).ne'
  exact hcheb.mul hsqrt

private noncomputable def phiSmooth (n : ℤ) (w : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv (psiSmooth n) (t * w)

private lemma psiSmooth_eq_one_add_mul_phiSmooth (n : ℤ) (w : ℝ) :
    psiSmooth n w = 1 + w * phiSmooth n w := by
  have hcont : Continuous (deriv (psiSmooth n)) :=
    (contDiff_psiSmooth n).continuous_deriv (by norm_num)
  have hdiff : ∀ x : ℝ, HasDerivAt (psiSmooth n) (deriv (psiSmooth n) x) x := fun x ↦
    ((contDiff_psiSmooth n).differentiable (by norm_num) x).hasDerivAt
  have hcomp : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ psiSmooth n (s * w)) (w * deriv (psiSmooth n) (t * w)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * w) w t := by simpa using (hasDerivAt_id t).mul_const w
      have h2 := (hdiff (t * w)).comp t h1
      rw [mul_comm] at h2
      exact h2
  have hint : IntervalIntegrable (fun t : ℝ ↦ w * deriv (psiSmooth n) (t * w)) volume 0 1 :=
    (continuous_const.mul (hcont.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint
  rw [intervalIntegral.integral_const_mul, one_mul, zero_mul, psiSmooth_zero] at hftc
  change w * phiSmooth n w = psiSmooth n w - 1 at hftc
  linarith

private lemma hasDerivAt_phiSmooth (n : ℤ) (w₀ : ℝ) :
    HasDerivAt (phiSmooth n)
      (∫ t in (0 : ℝ)..1, t * deriv (deriv (psiSmooth n)) (t * w₀)) w₀ := by
  have hcd2 : ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) (psiSmooth n) := by
    convert contDiff_psiSmooth n using 1; norm_num
  have hcd1 : ContDiff ℝ 1 (deriv (psiSmooth n)) := (contDiff_succ_iff_deriv.mp hcd2).2.2
  have hcont2 : Continuous (deriv (deriv (psiSmooth n))) := hcd1.continuous_deriv le_rfl
  let F : ℝ → ℝ → ℝ := fun w t ↦ deriv (psiSmooth n) (t * w)
  let F' : ℝ → ℝ → ℝ := fun w t ↦ t * deriv (deriv (psiSmooth n)) (t * w)
  have hmeas_F : ∀ w : ℝ, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioc 0 1)) := fun w ↦
    (hcd1.continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioc 0 1)) :=
    (continuous_id.mul (hcont2.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
  have hF_int : Integrable (F w₀) (volume.restrict (Set.Ioc 0 1)) :=
    ((hcd1.continuous.comp
      (continuous_id.mul continuous_const)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(|w₀| + 1)) (b := |w₀| + 1)).exists_bound_of_continuousOn
    hcont2.continuousOn
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ∀ w ∈ Metric.ball w₀ 1,
      ‖F' w t‖ ≤ max M 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
    have hd : |w - w₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hw
    have hw_abs : |w| ≤ |w₀| + 1 := by
      have h := abs_add_le (w - w₀) w₀; rw [sub_add_cancel] at h; linarith
    have htw_mem : t * w ∈ Set.Icc (-(|w₀| + 1)) (|w₀| + 1) := by
      rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos ht.1]
      nlinarith [ht.2, abs_nonneg w]
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
    have hM_le : |deriv (deriv (psiSmooth n)) (t * w)| ≤ max M 0 := by
      have h := hM (t * w) htw_mem
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    calc t * |deriv (deriv (psiSmooth n)) (t * w)|
        ≤ 1 * max M 0 := mul_le_mul ht.2 hM_le (abs_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  have hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ∀ w ∈ Metric.ball w₀ 1,
      HasDerivAt (fun x ↦ F x t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _ w _
    have h1 : HasDerivAt (fun x : ℝ ↦ t * x) t w := by simpa using (hasDerivAt_id w).const_mul t
    have h2 : HasDerivAt (deriv (psiSmooth n)) (deriv (deriv (psiSmooth n)) (t * w)) (t * w) :=
      (hcd1.differentiable one_ne_zero (t * w)).hasDerivAt
    have h3 : HasDerivAt (fun x : ℝ ↦ deriv (psiSmooth n) (t * x))
        (deriv (deriv (psiSmooth n)) (t * w) * t) w := h2.comp w h1
    rw [mul_comm] at h3
    exact h3
  have hhas := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ zero_lt_one)
    (Filter.Eventually.of_forall hmeas_F) hF_int hmeas_F' hbound
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hderiv).2
  have hfn : (fun x : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, F x t) = phiSmooth n := by
    ext x
    simp only [F, phiSmooth, intervalIntegral.integral_of_le zero_le_one]
  have hval : (∫ t in Set.Ioc (0 : ℝ) 1, F' w₀ t) =
      ∫ t in (0 : ℝ)..1, t * deriv (deriv (psiSmooth n)) (t * w₀) := by
    simp only [F', intervalIntegral.integral_of_le zero_le_one]
  rwa [hfn, hval] at hhas

private lemma continuous_deriv_phiSmooth (n : ℤ) : Continuous (deriv (phiSmooth n)) := by
  have hcd2 : ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) (psiSmooth n) := by
    convert contDiff_psiSmooth n using 1; norm_num
  have hcd1 : ContDiff ℝ 1 (deriv (psiSmooth n)) := (contDiff_succ_iff_deriv.mp hcd2).2.2
  have hcont2 : Continuous (deriv (deriv (psiSmooth n))) := hcd1.continuous_deriv le_rfl
  have hd : deriv (phiSmooth n) =
      fun w ↦ ∫ t in (0 : ℝ)..1, t * deriv (deriv (psiSmooth n)) (t * w) := by
    ext w; exact (hasDerivAt_phiSmooth n w).deriv
  rw [hd]
  refine continuous_iff_continuousAt.mpr fun w₀ ↦ ?_
  have hcont_prod : Continuous (fun p : ℝ × ℝ ↦ p.2 * deriv (deriv (psiSmooth n)) (p.2 * p.1)) :=
    continuous_snd.mul (hcont2.comp (continuous_snd.mul continuous_fst))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hcont_prod 0 1).continuousAt

private lemma vLineKernel_exp_sub_eq {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (n : ℤ)
    {w : ℝ} (hw₀ : 0 < w) (hw₁ : w < -Real.log (Real.sin θ)) :
    vLineKernel θ n (Real.exp (-Real.log (Real.sin θ) - w)) =
      ((Real.sqrt 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
        ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (psiSmooth n w : ℂ) := by
  obtain ⟨hsin_pos, _⟩ := sin_pos_and_lt_one'' hθ₀ hθ₁
  set a : ℝ := -Real.log (Real.sin θ)
  have ha_exp : Real.exp a = (Real.sin θ)⁻¹ := by
    dsimp only [a]; rw [Real.exp_neg, Real.exp_log hsin_pos]
  set v : ℝ := Real.exp (a - w)
  have hv_gt_one : 1 < v := by
    dsimp only [v]; exact Real.one_lt_exp_iff.mpr (by linarith)
  have hv_lt_inv : v < (Real.sin θ)⁻¹ := by
    rw [← ha_exp]; exact Real.exp_lt_exp.mpr (by linarith)
  have hv_sin : v * Real.sin θ = Real.exp (-w) := by
    dsimp only [v]
    rw [sub_eq_add_neg, Real.exp_add, ha_exp, mul_right_comm, inv_mul_cancel₀ hsin_pos.ne', one_mul]
  have hexp_mem : Real.exp (-w) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.exp_pos (-w)], Real.exp_le_one_iff.mpr (by linarith)⟩
  set γ : ℝ := Real.arccos (Real.exp (-w))
  have hcos_γ : Real.cos γ = Real.exp (-w) := Real.cos_arccos hexp_mem.1 hexp_mem.2
  have harcsin : Real.arcsin (v * Real.sin θ) = Real.pi / 2 - γ := by
    rw [hv_sin]
    dsimp only [γ]
    rw [Real.arccos]
    ring
  have hnot1 : ¬ (0 < v ∧ v ≤ 1) := fun h ↦ not_lt_of_ge h.2 hv_gt_one
  have hmem2 : 1 < v ∧ v < (Real.sin θ)⁻¹ := ⟨hv_gt_one, hv_lt_inv⟩
  rw [vLineKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
    ite_eq_left_iff.mpr (fun h ↦ absurd hmem2 h)]
  have hnum : (-1 : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * scatterPsi θ v) +
      Complex.exp (Complex.I * (n : ℂ) * branch1Angle θ v) =
      2 * Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
        ((Real.cos ((n : ℝ) * γ) : ℝ) : ℂ) := by
    have hneg1 : (-1 : ℂ) ^ n = Complex.exp (Complex.I * (n : ℂ) * (-(Real.pi : ℂ))) := by
      have h : Complex.I * (n : ℂ) * (-(Real.pi : ℂ)) = (n : ℂ) * (-(Real.pi * Complex.I)) := by
        ring
      rw [h, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have ht1 : (-1 : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * scatterPsi θ v) =
        Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp (-(((n : ℝ) * γ : ℝ) : ℂ) * Complex.I) := by
      rw [hneg1, ← Complex.exp_add, ← Complex.exp_add, scatterPsi_apply, harcsin]
      congr 1; push_cast; ring
    have ht2 : Complex.exp (Complex.I * (n : ℂ) * branch1Angle θ v) =
        Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
          Complex.exp ((((n : ℝ) * γ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, branch1Angle_apply, scatterPsi_apply, harcsin]
      congr 1; push_cast; ring
    rw [ht1, ht2, ← mul_add, Complex.ofReal_cos, Complex.cos]
    ring
  have hcheb : Real.cos ((n : ℝ) * γ) =
      (Polynomial.Chebyshev.T ℝ n.natAbs).eval (Real.exp (-w)) := by
    have h1 := Polynomial.Chebyshev.T_real_cos (n := (n.natAbs : ℤ)) (θ := γ)
    rw [hcos_γ] at h1
    rw [h1]
    rcases Int.natAbs_eq n with hn | hn
    · conv_lhs => rw [hn]
    · conv_lhs => rw [hn]
      push_cast
      rw [neg_mul, Real.cos_neg]
  have hden : Real.sqrt (1 - v ^ 2 * Real.sin θ ^ 2) =
      Real.sqrt 2 * w ^ (1 / 2 : ℝ) * Real.sqrt (sincExp w) := by
    have hsq : 1 - v ^ 2 * Real.sin θ ^ 2 = 2 * w * sincExp w := by
      rw [sincExp_eq_div hw₀.ne', show v ^ 2 * Real.sin θ ^ 2 = (v * Real.sin θ) ^ 2 by ring,
        hv_sin, ← Real.exp_nat_mul]
      have hexp2 : (2 : ℕ) * (-w) = -2 * w := by push_cast; ring
      rw [hexp2]
      field_simp [hw₀.ne']
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow w]
  rw [hnum, hcheb, hden]
  dsimp only [psiSmooth]
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hw_pos' : 0 < w ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hw₀ _
  have hw_ne : ((w ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos'.ne'
  have hs_ne : ((Real.sqrt (sincExp w) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sincExp_pos w)).ne'
  have h2eq : (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
  have hwinv : ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (((w ^ (1 / 2 : ℝ) : ℝ) : ℂ))⁻¹ := by
    rw [Real.rpow_neg hw₀.le, Complex.ofReal_inv]
  rw [h2eq, hwinv]
  push_cast
  field_simp [h2ne, hw_ne, hs_ne]

private lemma limit_at_a_identity {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2) (n : ℤ) :
    ((Real.sqrt 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
      (((-Real.log (Real.sin θ)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (psiSmooth n (-Real.log (Real.sin θ)) : ℂ) =
    phiComplex θ n 1 + ((Real.cos θ : ℝ) : ℂ)⁻¹ := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one'' hθ₀ hθ₁
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁⟩
  set a : ℝ := -Real.log (Real.sin θ)
  have ha_pos : 0 < a := neg_pos.mpr (Real.log_neg hsin_pos hsin_lt)
  have hexp_neg_a : Real.exp (-a) = Real.sin θ := by
    dsimp only [a]; rw [neg_neg, Real.exp_log hsin_pos]
  have hcheb : (Polynomial.Chebyshev.T ℝ n.natAbs).eval (Real.exp (-a)) =
      Real.cos ((n : ℝ) * (Real.pi / 2 - θ)) := by
    rw [hexp_neg_a, ← Real.cos_pi_div_two_sub θ, Polynomial.Chebyshev.T_real_cos]
    rcases Int.natAbs_eq n with hn | hn
    · conv_rhs => rw [hn]
    · conv_rhs => rw [hn]
      push_cast; rw [neg_mul, Real.cos_neg]
  have hsinc_a : 2 * a * sincExp a = Real.cos θ ^ 2 := by
    rw [sincExp_eq_div ha_pos.ne']
    have hexp2 : Real.exp (-2 * a) = Real.sin θ ^ 2 := by
      rw [show -2 * a = (2 : ℕ) * (-a) by push_cast; ring, Real.exp_nat_mul, hexp_neg_a]
    rw [hexp2]
    field_simp [ha_pos.ne']
    linarith [Real.sin_sq_add_cos_sq θ]
  have hsqrt_a : Real.sqrt 2 * a ^ (-(1 / 2 : ℝ)) * (Real.sqrt (sincExp a))⁻¹ =
      2 / Real.cos θ := by
    have hden : Real.sqrt 2 * a ^ (1 / 2 : ℝ) * Real.sqrt (sincExp a) = Real.cos θ := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two, ← Real.sqrt_mul (by positivity),
        hsinc_a, Real.sqrt_sq hcos_pos.le]
    have h1 : Real.sqrt 2 * a ^ (-(1 / 2 : ℝ)) * (Real.sqrt (sincExp a))⁻¹ =
        2 / (Real.sqrt 2 * a ^ (1 / 2 : ℝ) * Real.sqrt (sincExp a)) := by
      have ha_rpow_ne : a ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
      have hs_ne : Real.sqrt (sincExp a) ≠ 0 := (Real.sqrt_pos.mpr (sincExp_pos a)).ne'
      have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      rw [Real.rpow_neg ha_pos.le]
      field_simp [h2_ne, ha_rpow_ne, hs_ne]
      exact Real.sq_sqrt zero_le_two
    rw [h1, hden]
  have hphi1 : phiComplex θ n 1 =
      (-1 : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) /
        ((Real.cos θ : ℝ) : ℂ) := by
    rw [phiComplex_apply]
    dsimp only
    have hq : (1 : ℂ) - (1 : ℂ) ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 =
        ((Real.cos θ ^ 2 : ℝ) : ℂ) := by
      push_cast
      have h := Real.sin_sq_add_cos_sq θ
      have hc : (1 : ℂ) - ((Real.sin θ : ℝ) : ℂ) ^ 2 = ((Real.cos θ : ℝ) : ℂ) ^ 2 := by
        exact_mod_cast (by linarith : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2)
      simpa using hc
    have hs : ((1 : ℂ) - (1 : ℂ) ^ 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
        ((Real.cos θ : ℝ) : ℂ) := by
      rw [hq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hcos_pos.le]
    rw [hs]
    have heul : ((Real.cos θ : ℝ) : ℂ) + Complex.I * 1 * ((Real.sin θ : ℝ) : ℂ) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      ring
    rw [heul, ← Complex.exp_int_mul, mul_assoc ((-1 : ℂ) ^ n), ← Complex.exp_add]
    congr 2; push_cast; ring
  dsimp only [psiSmooth]
  rw [hcheb, hphi1]
  have hlhs_simp : ((Real.sqrt 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
      ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((Real.cos ((n : ℝ) * (Real.pi / 2 - θ)) * (Real.sqrt (sincExp a))⁻¹ : ℝ) : ℂ) =
      (2 * Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
        ((Real.cos ((n : ℝ) * (Real.pi / 2 - θ)) : ℝ) : ℂ)) / ((Real.cos θ : ℝ) : ℂ) := by
    have hcoeff : ((Real.sqrt 2 : ℝ) : ℂ) * ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((Real.sqrt (sincExp a))⁻¹ : ℝ) : ℂ) = (2 : ℂ) / ((Real.cos θ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hsqrt_a, Complex.ofReal_div]
      norm_num
    rw [Complex.ofReal_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
            ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((Real.cos ((n : ℝ) * (Real.pi / 2 - θ)) : ℝ) : ℂ) *
              (((Real.sqrt (sincExp a))⁻¹ : ℝ) : ℂ))
        = (((Real.sqrt 2 : ℝ) : ℂ) * ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((Real.sqrt (sincExp a))⁻¹ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
            ((Real.cos ((n : ℝ) * (Real.pi / 2 - θ)) : ℝ) : ℂ) := by ring
      _ = (2 : ℂ) / ((Real.cos θ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
            ((Real.cos ((n : ℝ) * (Real.pi / 2 - θ)) : ℝ) : ℂ) := by rw [hcoeff]
      _ = (2 * Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
            ((Real.cos ((n : ℝ) * (Real.pi / 2 - θ)) : ℝ) : ℂ)) / ((Real.cos θ : ℝ) : ℂ) := by
          ring
  rw [hlhs_simp]
  have hcos_exp : 2 * Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
      ((Real.cos ((n : ℝ) * (Real.pi / 2 - θ)) : ℝ) : ℂ) =
      (-1 : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) + 1 := by
    rw [Complex.ofReal_cos, Complex.cos]
    have hmul : 2 * Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
        ((Complex.exp ((((n : ℝ) * (Real.pi / 2 - θ) : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-((((n : ℝ) * (Real.pi / 2 - θ) : ℝ) : ℂ)) * Complex.I)) / 2) =
        Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ) +
          (((n : ℝ) * (Real.pi / 2 - θ) : ℝ) : ℂ) * Complex.I) +
        Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ) -
          (((n : ℝ) * (Real.pi / 2 - θ) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_add, Complex.exp_sub, neg_mul, Complex.exp_neg]
      ring
    rw [hmul]
    have hzero : Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ) +
        (((n : ℝ) * (Real.pi / 2 - θ) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    have hterm2 : Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ) -
        (((n : ℝ) * (Real.pi / 2 - θ) : ℝ) : ℂ) * Complex.I) =
        (-1 : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) := by
      have hneg1 : (-1 : ℂ) ^ n = Complex.exp (Complex.I * (n : ℂ) * (-(Real.pi : ℂ))) := by
        have h : Complex.I * (n : ℂ) * (-(Real.pi : ℂ)) = (n : ℂ) * (-(Real.pi * Complex.I)) := by
          ring
        rw [h, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hneg1, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hzero, Complex.exp_zero, hterm2, add_comm]
  rw [hcos_exp, add_div, one_div]

private lemma ibp_sqrt_phiSmooth_bound {a : ℝ} (ha : 0 < a) (n : ℤ) :
    ∃ K₂ K₃ : ℝ, 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
      ∀ z : ℂ, z.re < 0 → 0 < z.im →
        ‖Complex.exp ((a : ℂ) * z) *
            (∫ w in Set.Ioo (0 : ℝ) a,
              Complex.exp (-z * (w : ℂ)) *
                ((w ^ (1 / 2 : ℝ) * phiSmooth n w : ℝ) : ℂ)) +
          ((a ^ (1 / 2 : ℝ) * phiSmooth n a : ℝ) : ℂ) / z‖ ≤
          (K₂ * Real.exp (z.re * a / 2) + K₃ / (-z.re)) / ‖z‖ := by
  have hphi_cont : Continuous (phiSmooth n) :=
    Differentiable.continuous fun w ↦ (hasDerivAt_phiSmooth n w).differentiableAt
  have hphi'_cont : Continuous (deriv (phiSmooth n)) := continuous_deriv_phiSmooth n
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := 0) (b := a)).exists_bound_of_continuousOn
    hphi_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := 0) (b := a)).exists_bound_of_continuousOn
    hphi'_cont.continuousOn
  set B₁ : ℝ := max M₁ 0
  set B₂ : ℝ := max M₂ 0
  have hB₁_nn : 0 ≤ B₁ := le_max_right _ _
  have hB₂_nn : 0 ≤ B₂ := le_max_right _ _
  let u' : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * phiSmooth n w +
    w ^ (1 / 2 : ℝ) * deriv (phiSmooth n) w
  have hu'_bound : ∀ w ∈ Set.Ioc (0 : ℝ) a,
      |u' w| ≤ (B₁ / 2) * w ^ (-(1 / 2 : ℝ)) + B₂ * a ^ (1 / 2 : ℝ) := fun w hw ↦ by
    have hw_Icc : w ∈ Set.Icc (0 : ℝ) a := ⟨hw.1.le, hw.2⟩
    have h1 : |phiSmooth n w| ≤ B₁ := by
      have h := hM₁ w hw_Icc; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    have h2 : |deriv (phiSmooth n) w| ≤ B₂ := by
      have h := hM₂ w hw_Icc; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
    dsimp only [u']
    calc |(1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * phiSmooth n w +
            w ^ (1 / 2 : ℝ) * deriv (phiSmooth n) w|
        ≤ |(1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * phiSmooth n w| +
            |w ^ (1 / 2 : ℝ) * deriv (phiSmooth n) w| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * |phiSmooth n w| +
            w ^ (1 / 2 : ℝ) * |deriv (phiSmooth n) w| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_nonneg (Real.rpow_nonneg hw.1.le _),
            abs_of_nonneg (Real.rpow_nonneg hw.1.le _)]
      _ ≤ (1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ)) * B₁ + a ^ (1 / 2 : ℝ) * B₂ := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left h1
              (mul_nonneg (by norm_num) (Real.rpow_nonneg hw.1.le _))
          · exact mul_le_mul (Real.rpow_le_rpow hw.1.le hw.2 (by norm_num)) h2
              (abs_nonneg _) (Real.rpow_nonneg ha.le _)
      _ = (B₁ / 2) * w ^ (-(1 / 2 : ℝ)) + B₂ * a ^ (1 / 2 : ℝ) := by ring
  set K₂ : ℝ := B₁ * (a / 2) ^ (1 / 2 : ℝ) + B₂ * a ^ (1 / 2 : ℝ) * (a / 2)
  set K₃ : ℝ := (B₁ / 2) * (a / 2) ^ (-(1 / 2 : ℝ)) + B₂ * a ^ (1 / 2 : ℝ)
  refine ⟨K₂, K₃, by positivity, by positivity, fun z hz_re hz_im ↦ ?_⟩
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hz_im; exact lt_irrefl 0 hz_im
  let u : ℝ → ℂ := fun w ↦ ((w ^ (1 / 2 : ℝ) * phiSmooth n w : ℝ) : ℂ)
  let v : ℝ → ℂ := fun w ↦ Complex.exp (-z * (w : ℂ)) / (-z)
  have hu_cont : ContinuousOn u (Set.uIcc 0 a) :=
    (Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const (by norm_num)).mul hphi_cont)).continuousOn
  have hv_cont : ContinuousOn v (Set.uIcc 0 a) :=
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).div_const (-z)).continuousOn
  have hu_deriv : ∀ w ∈ Set.Ioo (min 0 a) (max 0 a), HasDerivAt u ((u' w : ℝ) : ℂ) w := by
    intro w hw
    rw [min_eq_left ha.le, max_eq_right ha.le] at hw
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * w ^ (-(1 / 2 : ℝ))) w := by
      have h := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hw.1.ne')
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
      exact h
    have h2 : HasDerivAt (phiSmooth n) (deriv (phiSmooth n) w) w :=
      (hasDerivAt_phiSmooth n w).deriv ▸ (hasDerivAt_phiSmooth n w)
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * phiSmooth n x) (u' w) w := by
      convert h1.mul h2 using 1
    exact h3.ofReal_comp
  have hv_deriv : ∀ w ∈ Set.Ioo (min 0 a) (max 0 a),
      HasDerivAt v (Complex.exp (-z * (w : ℂ))) w := fun w _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -z * (x : ℂ)) (-z) w := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).const_mul (-z)
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)))
        ((-z) * Complex.exp (-z * (w : ℂ))) w := by
      simpa [Function.comp_def, smul_eq_mul] using (Complex.hasDerivAt_exp _).scomp w h1
    have h3 := h2.div_const (-z)
    have hsimp : (-z) * Complex.exp (-z * (w : ℂ)) / (-z) = Complex.exp (-z * (w : ℂ)) := by
      field_simp [hz_ne]
    rwa [hsimp] at h3
  have hu'_int : IntervalIntegrable (fun w : ℝ ↦ ((u' w : ℝ) : ℂ)) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    have hdom : IntegrableOn (fun w : ℝ ↦ (B₁ / 2) * w ^ (-(1 / 2 : ℝ)) + B₂ * a ^ (1 / 2 : ℝ))
        (Set.Ioc 0 a) :=
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (r := -(1 / 2 : ℝ))
        (by norm_num)).1).const_mul _).add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hmeas : AEStronglyMeasurable (fun w : ℝ ↦ ((u' w : ℝ) : ℂ))
        (volume.restrict (Set.Ioc 0 a)) := by
      have hcont : ContinuousOn u' (Set.Ioc 0 a) := fun w hw ↦
        (((continuousAt_const.mul (Real.continuousAt_rpow_const w _ (Or.inl hw.1.ne'))).mul
          hphi_cont.continuousAt).add
          ((Real.continuous_rpow_const (by norm_num)).continuousAt.mul
            hphi'_cont.continuousAt)).continuousWithinAt
      exact (Complex.continuous_ofReal.comp_continuousOn hcont).aestronglyMeasurable
        measurableSet_Ioc
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hu'_bound w hw
  have hv'_int : IntervalIntegrable (fun w : ℝ ↦ Complex.exp (-z * (w : ℂ))) volume 0 a :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 a
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hu0 : u 0 = 0 := by simp [u]
  rw [hu0, zero_mul, sub_zero] at hibp
  have hlhs_eq : (∫ w in Set.Ioo (0 : ℝ) a,
      Complex.exp (-z * (w : ℂ)) * ((w ^ (1 / 2 : ℝ) * phiSmooth n w : ℝ) : ℂ)) =
      ∫ w in (0 : ℝ)..a, u w * Complex.exp (-z * (w : ℂ)) := by
    rw [intervalIntegral.integral_of_le ha.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ by ring
  rw [hlhs_eq, hibp]
  have hcomb : Complex.exp ((a : ℂ) * z) *
      (u a * v a - ∫ w in (0 : ℝ)..a, ((u' w : ℝ) : ℂ) * v w) +
      ((a ^ (1 / 2 : ℝ) * phiSmooth n a : ℝ) : ℂ) / z =
      (1 / z) * ∫ w in (0 : ℝ)..a, Complex.exp (z * ((a - w : ℝ) : ℂ)) * ((u' w : ℝ) : ℂ) := by
    have hterm1 : Complex.exp ((a : ℂ) * z) * (u a * v a) +
        ((a ^ (1 / 2 : ℝ) * phiSmooth n a : ℝ) : ℂ) / z = 0 := by
      dsimp only [u, v]
      have hexp : Complex.exp ((a : ℂ) * z) * Complex.exp (-z * (a : ℂ)) = 1 := by
        rw [← Complex.exp_add, show (a : ℂ) * z + -z * (a : ℂ) = 0 by ring, Complex.exp_zero]
      calc Complex.exp ((a : ℂ) * z) *
              (((a ^ (1 / 2 : ℝ) * phiSmooth n a : ℝ) : ℂ) * (Complex.exp (-z * (a : ℂ)) / -z)) +
              ((a ^ (1 / 2 : ℝ) * phiSmooth n a : ℝ) : ℂ) / z
          = ((a ^ (1 / 2 : ℝ) * phiSmooth n a : ℝ) : ℂ) *
              (Complex.exp ((a : ℂ) * z) * Complex.exp (-z * (a : ℂ))) / (-z) +
              ((a ^ (1 / 2 : ℝ) * phiSmooth n a : ℝ) : ℂ) / z := by ring
        _ = 0 := by rw [hexp]; field_simp [hz_ne]; ring
    have hterm2 : -(Complex.exp ((a : ℂ) * z) * ∫ w in (0 : ℝ)..a, ((u' w : ℝ) : ℂ) * v w) =
        (1 / z) * ∫ w in (0 : ℝ)..a, Complex.exp (z * ((a - w : ℝ) : ℂ)) * ((u' w : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      dsimp only [v]
      have hexp : Complex.exp ((a : ℂ) * z) * Complex.exp (-z * (w : ℂ)) =
          Complex.exp (z * ((a - w : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc -(Complex.exp ((a : ℂ) * z) * (((u' w : ℝ) : ℂ) * (Complex.exp (-z * (w : ℂ)) / -z)))
          = (1 / z) * ((Complex.exp ((a : ℂ) * z) * Complex.exp (-z * (w : ℂ))) *
              ((u' w : ℝ) : ℂ)) := by field_simp [hz_ne]
        _ = (1 / z) * (Complex.exp (z * ((a - w : ℝ) : ℂ)) * ((u' w : ℝ) : ℂ)) := by rw [hexp]
    linear_combination hterm1 + hterm2
  rw [hcomb, norm_mul, norm_div, norm_one, one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg z)
  have hnorm_ez : ∀ w : ℝ, ‖Complex.exp (z * ((a - w : ℝ) : ℂ))‖ = Real.exp (z.re * (a - w)) :=
    fun w ↦ by
      rw [Complex.norm_exp]; congr 1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hint_full : IntervalIntegrable
      (fun w : ℝ ↦ Complex.exp (z * ((a - w : ℝ) : ℂ)) * ((u' w : ℝ) : ℂ)) volume 0 a := by
    have hcont : ContinuousOn (fun w : ℝ ↦ Complex.exp (z * ((a - w : ℝ) : ℂ))) (Set.uIcc 0 a) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).continuousOn
    exact hu'_int.continuousOn_mul hcont
  have hmem_mid : a / 2 ∈ Set.uIcc (0 : ℝ) a := Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := a / 2) (c := a)
    (hint_full.mono_set (Set.uIcc_subset_uIcc_left hmem_mid))
    (hint_full.mono_set (Set.uIcc_subset_uIcc_right hmem_mid))
  rw [← hsplit]
  have hpart1 : ‖∫ w in (0 : ℝ)..(a / 2),
      Complex.exp (z * ((a - w : ℝ) : ℂ)) * ((u' w : ℝ) : ℂ)‖ ≤
      K₂ * Real.exp (z.re * a / 2) := by
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ a / 2)]
    have hdom1 : IntegrableOn (fun w : ℝ ↦ Real.exp (z.re * a / 2) *
        ((B₁ / 2) * w ^ (-(1 / 2 : ℝ)) + B₂ * a ^ (1 / 2 : ℝ))) (Set.Ioc 0 (a / 2)) :=
      ((((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a / 2) (r := -(1 / 2 : ℝ))
        (by norm_num)).1).const_mul _).add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))).const_mul _
    have hle1 := MeasureTheory.norm_integral_le_of_norm_le
      (f := fun w : ℝ ↦ Complex.exp (z * ((a - w : ℝ) : ℂ)) * ((u' w : ℝ) : ℂ)) hdom1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      rw [norm_mul, hnorm_ez w, Complex.norm_real, Real.norm_eq_abs]
      have hexp_le : Real.exp (z.re * (a - w)) ≤ Real.exp (z.re * a / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hw.2, hz_re])
      exact mul_le_mul hexp_le (hu'_bound w ⟨hw.1, by linarith [hw.2]⟩) (abs_nonneg _)
        (Real.exp_nonneg _))
    have hint_rhs1 : (∫ w in Set.Ioc (0 : ℝ) (a / 2),
        (B₁ / 2) * w ^ (-(1 / 2 : ℝ)) + B₂ * a ^ (1 / 2 : ℝ)) = K₂ := by
      rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ a / 2),
        intervalIntegral.integral_add
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a / 2) (r := -(1 / 2 : ℝ))
            (by norm_num)).const_mul _)
          intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
        intervalIntegral.integral_const]
      simp only [Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0), sub_zero, smul_eq_mul]
      dsimp only [K₂]
      rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num]
      ring
    rw [MeasureTheory.integral_const_mul, hint_rhs1, mul_comm] at hle1
    exact hle1
  have hpart2 : ‖∫ w in (a / 2)..a,
      Complex.exp (z * ((a - w : ℝ) : ℂ)) * ((u' w : ℝ) : ℂ)‖ ≤ K₃ / (-z.re) := by
    rw [intervalIntegral.integral_of_le (by linarith : a / 2 ≤ a)]
    have hdom2 : IntegrableOn (fun w : ℝ ↦ K₃ * Real.exp (z.re * (a - w))) (Set.Ioc (a / 2) a) :=
      ((Real.continuous_exp.comp
        (continuous_const.mul
          (continuous_const.sub continuous_id))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self).const_mul K₃
    have hle2 := MeasureTheory.norm_integral_le_of_norm_le
      (f := fun w : ℝ ↦ Complex.exp (z * ((a - w : ℝ) : ℂ)) * ((u' w : ℝ) : ℂ)) hdom2 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      rw [norm_mul, hnorm_ez w, Complex.norm_real, Real.norm_eq_abs, mul_comm K₃]
      have hu'_le : |u' w| ≤ K₃ := by
        calc |u' w| ≤ (B₁ / 2) * w ^ (-(1 / 2 : ℝ)) + B₂ * a ^ (1 / 2 : ℝ) :=
              hu'_bound w ⟨by linarith [hw.1], hw.2⟩
          _ ≤ (B₁ / 2) * (a / 2) ^ (-(1 / 2 : ℝ)) + B₂ * a ^ (1 / 2 : ℝ) := by
              refine add_le_add ?_ le_rfl
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (by linarith) hw.1.le (by norm_num)) (by positivity)
      exact mul_le_mul_of_nonneg_left hu'_le (Real.exp_nonneg _))
    have hint_rhs2 : (∫ w in Set.Ioc (a / 2) a, Real.exp (z.re * (a - w))) ≤ 1 / (-z.re) := by
      rw [← intervalIntegral.integral_of_le (by linarith : a / 2 ≤ a)]
      have hderiv_e : ∀ w ∈ Set.uIcc (a / 2) a,
          HasDerivAt (fun x : ℝ ↦ Real.exp (z.re * (a - x)) / (-z.re))
            (Real.exp (z.re * (a - w))) w := fun w _ ↦ by
        have h0 : HasDerivAt (fun x : ℝ ↦ a - x) (-1) w := by
          have h := (hasDerivAt_const w a).sub (hasDerivAt_id w)
          have hfn : ((fun _ : ℝ ↦ a) - id) = fun x : ℝ ↦ a - x := by ext x; rfl
          have hval : (0 : ℝ) - 1 = -1 := by norm_num
          rwa [hfn, hval] at h
        have h1 : HasDerivAt (fun x : ℝ ↦ z.re * (a - x)) (-z.re) w := by
          have h := h0.const_mul z.re
          have hval : z.re * -1 = -z.re := by ring
          rwa [hval] at h
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (z.re * (a - x)) / (-z.re))
            (Real.exp (z.re * (a - w)) * -z.re / -z.re) w :=
          ((Real.hasDerivAt_exp (z.re * (a - w))).comp w h1).div_const (-z.re)
        have hval : Real.exp (z.re * (a - w)) * -z.re / -z.re = Real.exp (z.re * (a - w)) :=
          mul_div_cancel_right₀ _ (neg_ne_zero.mpr hz_re.ne)
        rwa [hval] at h2
      have hint_e : IntervalIntegrable (fun w : ℝ ↦ Real.exp (z.re * (a - w))) volume (a / 2) a :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_e hint_e, sub_self, mul_zero,
        Real.exp_zero]
      have hnn : 0 ≤ Real.exp (z.re * (a - a / 2)) / (-z.re) :=
        div_nonneg (Real.exp_nonneg _) (by linarith)
      linarith
    rw [MeasureTheory.integral_const_mul] at hle2
    calc ‖∫ w in Set.Ioc (a / 2) a, Complex.exp (z * ((a - w : ℝ) : ℂ)) * ((u' w : ℝ) : ℂ)‖
        ≤ K₃ * ∫ w in Set.Ioc (a / 2) a, Real.exp (z.re * (a - w)) := hle2
      _ ≤ K₃ * (1 / (-z.re)) := mul_le_mul_of_nonneg_left hint_rhs2 (by positivity)
      _ = K₃ / (-z.re) := by ring
  exact (norm_add_le _ _).trans (add_le_add hpart1 hpart2)

/-- Upper-half-plane asymptotic expansion of `mellinSymbolExt θ n α z` on
`{z : ℂ | z.re < 0 ∧ 0 < z.im}` with critical exponent `a = -Real.log (Real.sin θ) > 0`. -/
theorem mellinSymbolExt_asymp {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < Real.pi / 2)
    (n : ℤ) (α : ℂ) :
    ∃ K₁ K₂ K₃ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
      ∀ z : ℂ, z.re < 0 → 0 < z.im →
        ‖mellinSymbolExt θ n α z -
          ((1 - α / (Real.cos θ : ℂ)) / z +
            α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
              z ^ (-(1 / 2 : ℂ)) *
              Complex.exp (((-Real.log (Real.sin θ) : ℝ) : ℂ) * z))‖ ≤
          (K₁ / z.im + K₂ * Real.exp (z.re * (-Real.log (Real.sin θ)) / 2) +
            K₃ / (-z.re)) / ‖z‖ := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_one'' hθ₀ hθ₁
  set a : ℝ := -Real.log (Real.sin θ)
  have ha_pos : 0 < a := neg_pos.mpr (Real.log_neg hsin_pos hsin_lt)
  have ha_exp : Real.exp a = (Real.sin θ)⁻¹ := by
    dsimp only [a]; rw [Real.exp_neg, Real.exp_log hsin_pos]
  obtain ⟨C_phi, hC_phi_nn, hC_phi⟩ := phiTaylorSeries_asymp hθ₀ hθ₁ n
  obtain ⟨K₂', K₃', hK₂'_nn, hK₃'_nn, hIBP⟩ := ibp_sqrt_phiSmooth_bound ha_pos n
  set κ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ))
  have hκ_norm : ‖κ‖ = Real.sqrt 2 := by
    dsimp only [κ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
    have hre : (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)).re = 0 := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, Real.exp_zero, mul_one]
  refine ⟨‖α‖ * C_phi + ‖α‖ * Real.sqrt 2 * (a ^ (-(3 / 2 : ℝ)) / 2),
    ‖α‖ * Real.sqrt 2 * K₂', ‖α‖ * Real.sqrt 2 * K₃',
    by positivity, by positivity, by positivity, fun z hz_re hz_im ↦ ?_⟩
  have hchg : (∫ v in Set.Ioo (1 : ℝ) (Real.sin θ)⁻¹, (v : ℂ) ^ (z - 1) * vLineKernel θ n v) =
      Complex.exp ((a : ℂ) * z) * ∫ w in Set.Ioo (0 : ℝ) a,
        Complex.exp (-z * (w : ℂ)) * vLineKernel θ n (Real.exp (a - w)) := by
    have himg : (fun w : ℝ ↦ Real.exp (a - w)) '' Set.Ioo (0 : ℝ) a =
        Set.Ioo (1 : ℝ) (Real.sin θ)⁻¹ := by
      ext v; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨w, ⟨hw0, hwa⟩, rfl⟩
        exact ⟨Real.one_lt_exp_iff.mpr (by linarith), ha_exp ▸ Real.exp_lt_exp.mpr (by linarith)⟩
      · rintro ⟨hv1, hva⟩
        refine ⟨a - Real.log v, ⟨?_, ?_⟩, ?_⟩
        · have hv_pos : 0 < v := zero_lt_one.trans hv1
          have hlog : Real.log v < a := by
            rw [← Real.log_exp a, ha_exp]; exact Real.log_lt_log hv_pos hva
          linarith
        · linarith [Real.log_pos hv1]
        · rw [sub_sub_cancel, Real.exp_log (zero_lt_one.trans hv1)]
    have hinj : Set.InjOn (fun w : ℝ ↦ Real.exp (a - w)) (Set.Ioo (0 : ℝ) a) :=
      fun w₁ _ w₂ _ h ↦ by linarith [Real.exp_injective h]
    have hderiv : ∀ w ∈ Set.Ioo (0 : ℝ) a,
        HasDerivWithinAt (fun x : ℝ ↦ Real.exp (a - x)) (-Real.exp (a - w)) (Set.Ioo 0 a) w :=
      fun w _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ a - x) (-1) w := by
          have h := (hasDerivAt_const w a).sub (hasDerivAt_id w)
          have hfn : ((fun _ : ℝ ↦ a) - id) = fun x : ℝ ↦ a - x := by ext x; rfl
          have hval : (0 : ℝ) - 1 = -1 := by norm_num
          rwa [hfn, hval] at h
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (a - x)) (-Real.exp (a - w)) w := by
          have h := (Real.hasDerivAt_exp (a - w)).comp w h1
          have hval : Real.exp (a - w) * -1 = -Real.exp (a - w) := by ring
          rwa [hval] at h
        exact h2.hasDerivWithinAt
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
      hinj, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
    rw [abs_neg, abs_of_pos (Real.exp_pos _), Complex.real_smul, ← mul_assoc, ← mul_assoc]
    congr 1
    have hcpow : ((Real.exp (a - w) : ℝ) : ℂ) ^ (z - 1) =
        Complex.exp (((a - w : ℝ) : ℂ) * (z - 1)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    rw [hcpow, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hsplit_Ioo : (∫ w in Set.Ioo (0 : ℝ) a,
      Complex.exp (-z * (w : ℂ)) * vLineKernel θ n (Real.exp (a - w))) =
      κ * ((∫ w in Set.Ioo (0 : ℝ) a,
          Complex.exp (-z * (w : ℂ)) * ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) +
        (∫ w in Set.Ioo (0 : ℝ) a,
          Complex.exp (-z * (w : ℂ)) * ((w ^ (1 / 2 : ℝ) * phiSmooth n w : ℝ) : ℂ))) := by
    have hcongr : EqOn (fun w : ℝ ↦ Complex.exp (-z * (w : ℂ)) *
        vLineKernel θ n (Real.exp (a - w)))
        (fun w : ℝ ↦ κ * (Complex.exp (-z * (w : ℂ)) * ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
          Complex.exp (-z * (w : ℂ)) * ((w ^ (1 / 2 : ℝ) * phiSmooth n w : ℝ) : ℂ)))
        (Set.Ioo 0 a) := fun w hw ↦ by
      dsimp only
      rw [vLineKernel_exp_sub_eq hθ₀ hθ₁ n hw.1 hw.2, psiSmooth_eq_one_add_mul_phiSmooth]
      have hpow : w ^ (-(1 / 2 : ℝ)) * w = w ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hw.1.ne']; norm_num
      have hpow' : ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (w : ℂ) = ((w ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        exact_mod_cast hpow
      rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_mul]
      dsimp only [κ]
      calc Complex.exp (-z * (w : ℂ)) *
              (((Real.sqrt 2 : ℝ) : ℂ) *
                Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
                ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (1 + (w : ℂ) * (phiSmooth n w : ℂ)))
          = (((Real.sqrt 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ))) *
              (Complex.exp (-z * (w : ℂ)) * ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
                Complex.exp (-z * (w : ℂ)) *
                  (((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (w : ℂ) * (phiSmooth n w : ℂ))) := by ring
        _ = (((Real.sqrt 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ))) *
              (Complex.exp (-z * (w : ℂ)) * ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
                Complex.exp (-z * (w : ℂ)) *
                  (((w ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (phiSmooth n w : ℂ))) := by rw [hpow']
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      MeasureTheory.integral_const_mul]
    congr 1
    have hint1 : IntegrableOn (fun w : ℝ ↦ Complex.exp (-z * (w : ℂ)) *
        ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) (Set.Ioo 0 a) := by
      have hrp : IntegrableOn (fun w : ℝ ↦ Real.exp (|z.re| * a) * w ^ (-(1 / 2 : ℝ)))
          (Set.Ioo 0 a) :=
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a) (r := -(1 / 2 : ℝ))
          (by norm_num)).1.mono_set Set.Ioo_subset_Ioc_self).const_mul _
      have hcont : ContinuousOn (fun w : ℝ ↦ Complex.exp (-z * (w : ℂ)) *
          ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) (Set.Ioo 0 a) := fun w hw ↦
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousAt.mul
          (Complex.continuous_ofReal.continuousAt.comp
            (Real.continuousAt_rpow_const w _ (Or.inl hw.1.ne')))).continuousWithinAt
      refine hrp.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      rw [norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hw.1.le _)]
      have hre : (-z * (w : ℂ)).re ≤ |z.re| * a := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        calc -z.re * w ≤ |z.re| * w := mul_le_mul_of_nonneg_right (neg_le_abs z.re) hw.1.le
          _ ≤ |z.re| * a := mul_le_mul_of_nonneg_left hw.2.le (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (Real.rpow_nonneg hw.1.le _)
    have hint2 : IntegrableOn (fun w : ℝ ↦ Complex.exp (-z * (w : ℂ)) *
        ((w ^ (1 / 2 : ℝ) * phiSmooth n w : ℝ) : ℂ)) (Set.Ioo 0 a) := by
      have hphi_cont : Continuous (phiSmooth n) :=
        Differentiable.continuous fun w ↦ (hasDerivAt_phiSmooth n w).differentiableAt
      have hcont : Continuous (fun w : ℝ ↦ Complex.exp (-z * (w : ℂ)) *
          ((w ^ (1 / 2 : ℝ) * phiSmooth n w : ℝ) : ℂ)) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_ofReal.comp
            ((Real.continuous_rpow_const (by norm_num)).mul hphi_cont))
      exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    exact MeasureTheory.integral_add hint1 hint2
  have hlim_a : κ * (((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
      ((a ^ (1 / 2 : ℝ) * phiSmooth n a : ℝ) : ℂ)) =
      phiComplex θ n 1 + ((Real.cos θ : ℝ) : ℂ)⁻¹ := by
    have h1 := limit_at_a_identity hθ₀ hθ₁ n
    rw [psiSmooth_eq_one_add_mul_phiSmooth] at h1
    have hpow : a ^ (-(1 / 2 : ℝ)) * a = a ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add_one ha_pos.ne']; norm_num
    have hpow' : ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (a : ℂ) = ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast hpow
    rw [← h1]
    dsimp only [κ, a]
    rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
            ((((-Real.log (Real.sin θ)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
              (((-Real.log (Real.sin θ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
                (phiSmooth n (-Real.log (Real.sin θ)) : ℂ))
        = ((Real.sqrt 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
            ((((-Real.log (Real.sin θ)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
              ((((-Real.log (Real.sin θ)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                ((-Real.log (Real.sin θ) : ℝ) : ℂ)) *
                (phiSmooth n (-Real.log (Real.sin θ)) : ℂ)) := by rw [hpow']
      _ = _ := by ring
  have hsqrt2pi : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Real.sqrt_mul zero_le_two, Complex.ofReal_mul]
  let E₁ : ℂ := (∑' j : ℕ, phiTaylorCoeff θ n j / (z + (j : ℂ))) - phiComplex θ n 1 / z
  let E₂ : ℂ := Complex.exp ((a : ℂ) * z) *
      (∫ w in Set.Ioo (0 : ℝ) a,
        Complex.exp (-z * (w : ℂ)) * ((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) -
      (((Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ)) * Complex.exp ((a : ℂ) * z) -
        ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / z)
  let E₃ : ℂ := Complex.exp ((a : ℂ) * z) *
      (∫ w in Set.Ioo (0 : ℝ) a,
        Complex.exp (-z * (w : ℂ)) * ((w ^ (1 / 2 : ℝ) * phiSmooth n w : ℝ) : ℂ)) +
      ((a ^ (1 / 2 : ℝ) * phiSmooth n a : ℝ) : ℂ) / z
  have hdecomp : mellinSymbolExt θ n α z -
      ((1 - α / (Real.cos θ : ℂ)) / z +
        α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
          z ^ (-(1 / 2 : ℂ)) * Complex.exp ((a : ℂ) * z)) =
      α * E₁ + α * κ * E₂ + α * κ * E₃ := by
    rw [mellinSymbolExt_apply, hchg, hsplit_Ioo, hsqrt2pi]
    have hlim_div : κ * (((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / z) +
        κ * (((a ^ (1 / 2 : ℝ) * phiSmooth n a : ℝ) : ℂ) / z) =
        (phiComplex θ n 1 + ((Real.cos θ : ℝ) : ℂ)⁻¹) / z := by
      rw [← hlim_a]; ring
    dsimp only [E₁, E₂, E₃]
    have hκ_def : α * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (n : ℂ) * ((θ - Real.pi / 2 : ℝ) : ℂ)) *
        z ^ (-(1 / 2 : ℂ)) * Complex.exp ((a : ℂ) * z) =
        α * κ * (((Real.sqrt Real.pi : ℝ) : ℂ) * z ^ (-(1 / 2 : ℂ)) *
          Complex.exp ((a : ℂ) * z)) := by dsimp only [κ]; ring
    rw [hκ_def]
    linear_combination -α * hlim_div
  rw [hdecomp]
  have hE₁ : ‖α * E₁‖ ≤ ‖α‖ * (C_phi / (‖z‖ * z.im)) := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC_phi z hz_im) (norm_nonneg _)
  have hE₂ : ‖α * κ * E₂‖ ≤ ‖α‖ * Real.sqrt 2 * ((a ^ (-(3 / 2 : ℝ)) / 2) / (‖z‖ * z.im)) := by
    rw [norm_mul, norm_mul, hκ_norm]
    exact mul_le_mul_of_nonneg_left (contour_inv_sqrt_asymp ha_pos hz_im) (by positivity)
  have hE₃ : ‖α * κ * E₃‖ ≤
      ‖α‖ * Real.sqrt 2 * ((K₂' * Real.exp (z.re * a / 2) + K₃' / (-z.re)) / ‖z‖) := by
    rw [norm_mul, norm_mul, hκ_norm]
    exact mul_le_mul_of_nonneg_left (hIBP z hz_re hz_im) (by positivity)
  calc ‖α * E₁ + α * κ * E₂ + α * κ * E₃‖
      ≤ ‖α * E₁‖ + ‖α * κ * E₂‖ + ‖α * κ * E₃‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖α‖ * (C_phi / (‖z‖ * z.im)) +
          ‖α‖ * Real.sqrt 2 * ((a ^ (-(3 / 2 : ℝ)) / 2) / (‖z‖ * z.im)) +
          ‖α‖ * Real.sqrt 2 * ((K₂' * Real.exp (z.re * a / 2) + K₃' / (-z.re)) / ‖z‖) :=
        add_le_add (add_le_add hE₁ hE₂) hE₃
    _ = ((‖α‖ * C_phi + ‖α‖ * Real.sqrt 2 * (a ^ (-(3 / 2 : ℝ)) / 2)) / z.im +
          ‖α‖ * Real.sqrt 2 * K₂' * Real.exp (z.re * a / 2) +
          ‖α‖ * Real.sqrt 2 * K₃' / (-z.re)) / ‖z‖ := by ring

end SmoothKernelAsymptotics

end Papers.arxiv_2502_05128
