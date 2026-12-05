module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.FaddeevIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Difference Equations for the Integral Faddeev Dilogarithm (Section 6.4, Eq. 6.17)

Formalization of both difference equations (eq. 6.17) for the contour-integral representation
`faddeevDilogIntegral` from Sergey Sergeev, *On algebraic structures underlying the rational
Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms:

- Cancellation of $\sinh(wc)$ in the difference exponent $\varphi_{\mathrm{exp}}(x - ic/2) -
  \varphi_{\mathrm{exp}}(x + ic/2)$ for $c \in \{b, b^{-1}\}$.
- Differentiation under the integral sign on $|\mathrm{Im}(x)| < \mathrm{Re}(c') / 2$ (where $c'$
  is the complementary parameter in $\{b, b^{-1}\}$).
- Evaluation of the derivative integral via a rectangular Cauchy residue around the unique simple
  pole at $w = 0$ and contour translation by $-\pi i / c'$.
- Strip constancy and $x = -n \to -\infty$ asymptotics proving `faddeevDilogIntegral_diff_gen`,
  `faddeevDilogIntegral_diff_b`, and `faddeevDilogIntegral_diff_bInv` (eq. 6.17).
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti MeasureTheory Filter Topology

section FaddeevIntegralDiff

private noncomputable def diffQuotIntegrand (c' x w : ℂ) : ℂ :=
  exp (-2 * I * x * w) / (w * sinh (w * c'))

private noncomputable def diffDerivIntegrand (c' x w : ℂ) : ℂ :=
  exp (-2 * I * x * w) / sinh (w * c')

private noncomputable def diffQuotExponent (c' x : ℂ) (ε : ℝ) : ℂ :=
  (-1 / 2 : ℂ) * ∫ t : ℝ, diffQuotIntegrand c' x ((t : ℂ) + (ε : ℂ) * I)

private lemma im_shift_lt_modEta {b c c' x : ℂ} (hcre : 0 < c.re)
    (hc : (c = b ∧ c' = b⁻¹) ∨ (c = b⁻¹ ∧ c' = b))
    (hx : |x.im| < c'.re / 2) (s : ℝ) (hs : |s| = 1) :
    |(x + (s / 2 : ℝ) * I * c).im| < (modEta b).im := by
  have him : (x + (s / 2 : ℝ) * I * c).im = x.im + (s / 2) * c.re := by
    simp [Complex.mul_im]
  have h1 : |x.im + (s / 2) * c.re| ≤ |x.im| + |c.re| / 2 := by
    calc |x.im + (s / 2) * c.re| ≤ |x.im| + |(s / 2) * c.re| := abs_add_le _ _
      _ = |x.im| + |c.re| / 2 := by
          rw [abs_mul, abs_div, hs, show |(2 : ℝ)| = 2 by norm_num]; ring
  have heta : (modEta b).im = (c.re + c'.re) / 2 := by
    rw [modEta_im_eq]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  rw [him, heta]
  calc |x.im + (s / 2) * c.re| ≤ |x.im| + |c.re| / 2 := h1
    _ = |x.im| + c.re / 2 := by rw [abs_of_pos hcre]
    _ < c'.re / 2 + c.re / 2 := by linarith
    _ = (c.re + c'.re) / 2 := by ring

private lemma diff_exponent_eq_diffQuot {b c c' x : ℂ} (hbre : 0 < b.re) (hcre : 0 < c.re)
    (_hcre' : 0 < c'.re) (hc : (c = b ∧ c' = b⁻¹) ∨ (c = b⁻¹ ∧ c' = b))
    (hx : |x.im| < c'.re / 2) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    faddeevDilogExponent b (x - I * c / 2) ε - faddeevDilogExponent b (x + I * c / 2) ε =
      diffQuotExponent c' x ε := by
  have him_m : |(x - I * c / 2).im| < (modEta b).im := by
    simpa [show x - I * c / 2 = x + ((-1 : ℝ) / 2 : ℝ) * I * c by push_cast; ring] using
      im_shift_lt_modEta hcre hc hx (-1) (by norm_num)
  have him_p : |(x + I * c / 2).im| < (modEta b).im := by
    simpa [show x + I * c / 2 = x + ((1 : ℝ) / 2 : ℝ) * I * c by push_cast; ring] using
      im_shift_lt_modEta hcre hc hx 1 (by norm_num)
  have hint_m := faddeevDilogIntegrand_integrable hbre him_m hε0 hε1
  have hint_p := faddeevDilogIntegrand_integrable hbre him_p hε0 hε1
  rw [faddeevDilogExponent_def, faddeevDilogExponent_def, diffQuotExponent, ← mul_sub,
    ← integral_sub hint_m hint_p, show (1 / 4 : ℂ) = (-1 / 2 : ℂ) * (-1 / 2 : ℂ) by norm_num,
    mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  set w : ℂ := (t : ℂ) + (ε : ℂ) * I
  have hwim : w.im = ε := by simp [w]
  have hw0 : w.im ≠ 0 := by rw [hwim]; exact hε0.ne'
  have hc_inv_re : |w.im| < Real.pi * (c⁻¹).re := by
    rw [hwim, abs_of_pos hε0]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lt_of_lt_of_le hε1 (min_le_right _ _)
    · rw [inv_inv]; exact lt_of_lt_of_le hε1 (min_le_left _ _)
  have hsc : sinh (w * c) ≠ 0 := sinh_mul_ne_zero_of_im_strip hcre hw0 hc_inv_re
  have hnum : exp (-2 * I * (x - I * c / 2) * w) - exp (-2 * I * (x + I * c / 2) * w) =
      exp (-2 * I * x * w) * (-(2 * sinh (w * c))) := by
    rw [Complex.two_sinh,
      show -2 * I * (x - I * c / 2) * w = -2 * I * x * w + -(w * c) by
        ring_nf; simp [I_sq]; ring,
      show -2 * I * (x + I * c / 2) * w = -2 * I * x * w + (w * c) by
        ring_nf; simp [I_sq],
      exp_add, exp_add]
    ring
  have hden : w * sinh (w * b) * sinh (w / b) = w * sinh (w * c) * sinh (w * c') := by
    rw [div_eq_mul_inv]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · ring
  rw [faddeevDilogIntegrand_def, faddeevDilogIntegrand_def, diffQuotIntegrand, ← sub_div,
    hnum, hden]
  field_simp [hsc]

private lemma exists_exp_bound_diffDeriv {c' x₀ : ℂ} (hcre' : 0 < c'.re)
    {y₁ y₂ : ℝ} (_hy12 : y₁ ≤ y₂) {δ : ℝ} (hδ : 0 < δ) (hx₀ : |x₀.im| + δ < c'.re / 2) :
    ∃ (C α : ℝ), 0 < C ∧ 0 < α ∧ ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Set.Icc y₁ y₂, ∀ t : ℝ,
      ∀ _T_bd : ℝ, (max 1 ((max |y₁| |y₂| * |c'.im| + 1) / c'.re)) ≤ |t| →
      ‖diffDerivIntegrand c' x ((t : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-α * |t|) := by
  set M : ℝ := max |y₁| |y₂|
  set α : ℝ := c'.re - 2 * (|x₀.im| + δ)
  have hα : 0 < α := by dsimp only [α]; linarith
  set X_im : ℝ := |x₀.im| + δ
  set X_re : ℝ := |x₀.re| + δ
  set C : ℝ := 4 * Real.exp (M * |c'.im| + 2 * X_re * M)
  refine ⟨C, α, by positivity, hα, fun x hx y hy t _ ht => ?_⟩
  have hxre : |x.re| ≤ X_re := by
    have h1 : |x.re - x₀.re| ≤ ‖x - x₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (x - x₀)
    have h2 : ‖x - x₀‖ ≤ δ := (mem_ball_iff_norm.mp hx).le
    calc |x.re| = |(x.re - x₀.re) + x₀.re| := by congr 1; ring
      _ ≤ |x.re - x₀.re| + |x₀.re| := abs_add_le _ _
      _ ≤ X_re := by dsimp only [X_re]; linarith
  have hxim : |x.im| ≤ X_im := by
    have h1 : |x.im - x₀.im| ≤ ‖x - x₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (x - x₀)
    have h2 : ‖x - x₀‖ ≤ δ := (mem_ball_iff_norm.mp hx).le
    calc |x.im| = |(x.im - x₀.im) + x₀.im| := by congr 1; ring
      _ ≤ |x.im - x₀.im| + |x₀.im| := abs_add_le _ _
      _ ≤ X_im := by dsimp only [X_im]; linarith
  have hyM : |y| ≤ M := abs_le.mpr
    ⟨by linarith [hy.1, le_max_left |y₁| |y₂|, neg_abs_le y₁],
     by linarith [hy.2, le_max_right |y₁| |y₂|, le_abs_self y₂]⟩
  have ht_tail : (M * |c'.im| + 1) / c'.re ≤ |t| := le_trans (le_max_right _ _) ht
  have hden := norm_sinh_mul_tail_ge hcre' (t := t) (y := y) hyM ht_tail
  have hnum : ‖exp (-2 * I * x * ((t : ℂ) + (y : ℂ) * I))‖ ≤
      Real.exp (2 * X_im * |t| + 2 * X_re * M) := by
    rw [Complex.norm_exp]
    have hre : (-2 * I * x * ((t : ℂ) + (y : ℂ) * I)).re = 2 * x.im * t + 2 * x.re * y := by
      simp [Complex.mul_re]; ring
    rw [hre]
    apply Real.exp_le_exp.mpr
    have h1 : 2 * x.im * t ≤ 2 * X_im * |t| := by
      calc 2 * x.im * t ≤ |2 * x.im * t| := le_abs_self _
        _ = 2 * |x.im| * |t| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * X_im * |t| := by gcongr
    have h2 : 2 * x.re * y ≤ 2 * X_re * M := by
      calc 2 * x.re * y ≤ |2 * x.re * y| := le_abs_self _
        _ = 2 * |x.re| * |y| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * X_re * M := by gcongr
    linarith
  have hden_pos : 0 < (1 / 4 : ℝ) * Real.exp (-M * |c'.im|) * Real.exp (|t| * c'.re) := by
    positivity
  rw [diffDerivIntegrand, norm_div]
  calc ‖exp (-2 * I * x * ((t : ℂ) + (y : ℂ) * I))‖ / ‖sinh (((t : ℂ) + (y : ℂ) * I) * c')‖
      ≤ Real.exp (2 * X_im * |t| + 2 * X_re * M) /
          ((1 / 4 : ℝ) * Real.exp (-M * |c'.im|) * Real.exp (|t| * c'.re)) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = C * Real.exp (-α * |t|) := by
        rw [div_eq_mul_inv, mul_inv, mul_inv, ← Real.exp_neg, ← Real.exp_neg]
        have h4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
        rw [h4]
        calc Real.exp (2 * X_im * |t| + 2 * X_re * M) *
              (4 * Real.exp (-(-M * |c'.im|)) * Real.exp (-(|t| * c'.re)))
            = 4 * (Real.exp (2 * X_im * |t| + 2 * X_re * M) *
                (Real.exp (M * |c'.im|) * Real.exp (-(|t| * c'.re)))) := by ring_nf
          _ = 4 * Real.exp ((M * |c'.im| + 2 * X_re * M) + (-α * |t|)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; dsimp only [α]; ring
          _ = C * Real.exp (-α * |t|) := by rw [Real.exp_add]; dsimp only [C]; ring

private lemma exists_global_exp_bound_diffDeriv {c' x₀ : ℂ} (hcre' : 0 < c'.re)
    {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < Real.pi * (c'⁻¹).re)
    {δ : ℝ} (hδ : 0 < δ) (hx₀ : |x₀.im| + δ < c'.re / 2) :
    ∃ (C α : ℝ), 0 < C ∧ 0 < α ∧ ∀ x ∈ Metric.ball x₀ δ, ∀ t : ℝ,
      ‖diffDerivIntegrand c' x ((t : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-α * |t|) := by
  set T : ℝ := max 1 ((|y| * |c'.im| + 1) / c'.re)
  obtain ⟨C_tail, α, hCt, hα, htail⟩ := exists_exp_bound_diffDeriv hcre' (y₁ := y) (y₂ := y)
    le_rfl hδ hx₀
  set K : Set ℂ := Set.Icc (-T) T ×ℂ Set.Icc y y
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0 : ℂ) + (y : ℂ) * I, by
    rw [Complex.mem_reProdIm]
    have hT1 : (1 : ℝ) ≤ T := le_max_left _ _
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp⟩⟩
  have hden_cont : ContinuousOn (fun w : ℂ => ‖sinh (w * c')‖⁻¹) K := by
    refine ContinuousOn.inv₀
      ((differentiable_sinh_C.comp (differentiable_id.mul_const c')).continuous.norm.continuousOn)
      ?_
    intro w hw
    rw [Complex.mem_reProdIm] at hw
    have hwim : w.im = y := le_antisymm hw.2.2 hw.2.1
    exact norm_ne_zero_iff.mpr (sinh_mul_ne_zero_of_im_strip hcre' (by rwa [hwim])
      (by rwa [hwim]))
  obtain ⟨w₀, _, hw₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hden_cont
  set M_den : ℝ := ‖sinh (w₀ * c')‖⁻¹
  set X_im : ℝ := |x₀.im| + δ
  set X_re : ℝ := |x₀.re| + δ
  set C_mid : ℝ := M_den * Real.exp (2 * X_im * T + 2 * X_re * |y| + α * T)
  refine ⟨max C_tail C_mid, α, lt_of_lt_of_le hCt (le_max_left _ _), hα, fun x hx t => ?_⟩
  rcases le_or_gt T |t| with ht | ht
  · exact (htail x hx y (Set.left_mem_Icc.mpr le_rfl) t 0 (by simpa [T] using ht)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hxim : |x.im| ≤ X_im := by
      have h1 : |x.im - x₀.im| ≤ ‖x - x₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (x - x₀)
      have h2 : ‖x - x₀‖ ≤ δ := (mem_ball_iff_norm.mp hx).le
      calc |x.im| = |(x.im - x₀.im) + x₀.im| := by congr 1; ring
        _ ≤ |x.im - x₀.im| + |x₀.im| := abs_add_le _ _
        _ ≤ X_im := by dsimp only [X_im]; linarith
    have hxre : |x.re| ≤ X_re := by
      have h1 : |x.re - x₀.re| ≤ ‖x - x₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (x - x₀)
      have h2 : ‖x - x₀‖ ≤ δ := (mem_ball_iff_norm.mp hx).le
      calc |x.re| = |(x.re - x₀.re) + x₀.re| := by congr 1; ring
        _ ≤ |x.re - x₀.re| + |x₀.re| := abs_add_le _ _
        _ ≤ X_re := by dsimp only [X_re]; linarith
    set w : ℂ := (t : ℂ) + (y : ℂ) * I
    have hwK : w ∈ K := by
      rw [Complex.mem_reProdIm]
      exact ⟨by simpa [w] using abs_le.mp ht.le, by simp [w]⟩
    have hden_inv : ‖sinh (w * c')‖⁻¹ ≤ M_den := hw₀_max hwK
    have hnum_mid : ‖exp (-2 * I * x * w)‖ ≤
        Real.exp (2 * X_im * T + 2 * X_re * |y| + α * T) * Real.exp (-α * |t|) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      have hre : (-2 * I * x * w).re = 2 * x.im * t + 2 * x.re * y := by
        simp [w, Complex.mul_re]; ring
      rw [hre]
      apply Real.exp_le_exp.mpr
      have h1 : 2 * x.im * t ≤ 2 * X_im * T := by
        calc 2 * x.im * t ≤ |2 * x.im * t| := le_abs_self _
          _ = 2 * |x.im| * |t| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * X_im * T := mul_le_mul (by gcongr) ht.le (abs_nonneg _) (by positivity)
      have h2 : 2 * x.re * y ≤ 2 * X_re * |y| := by
        calc 2 * x.re * y ≤ |2 * x.re * y| := le_abs_self _
          _ = 2 * |x.re| * |y| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * X_re * |y| := by gcongr
      nlinarith [ht.le, hα]
    rw [diffDerivIntegrand, norm_div, div_eq_mul_inv]
    calc ‖exp (-2 * I * x * w)‖ * ‖sinh (w * c')‖⁻¹
        ≤ (Real.exp (2 * X_im * T + 2 * X_re * |y| + α * T) * Real.exp (-α * |t|)) * M_den :=
          mul_le_mul hnum_mid hden_inv (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = C_mid * Real.exp (-α * |t|) := by simp only [C_mid]; ring
      _ ≤ max C_tail C_mid * Real.exp (-α * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma diffDerivIntegrand_integrable {c' x : ℂ} (hcre' : 0 < c'.re)
    (hx : |x.im| < c'.re / 2) {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < Real.pi * (c'⁻¹).re) :
    Integrable (fun t : ℝ => diffDerivIntegrand c' x ((t : ℂ) + (y : ℂ) * I)) := by
  set δ : ℝ := (c'.re / 2 - |x.im|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hx' : |x.im| + δ < c'.re / 2 := by dsimp only [δ]; linarith
  obtain ⟨C, α, hC, hα, hbound⟩ := exists_global_exp_bound_diffDeriv hcre' hy0 hy hδ hx'
  have hcont : Continuous fun t : ℝ => diffDerivIntegrand c' x ((t : ℂ) + (y : ℂ) * I) := by
    have hs : ∀ t : ℝ, sinh (((t : ℂ) + (y : ℂ) * I) * c') ≠ 0 := fun t =>
      sinh_mul_ne_zero_of_im_strip hcre' (by simpa using hy0) (by simpa using hy)
    exact Continuous.div (by fun_prop)
      ((differentiable_sinh_C.comp (differentiable_id.mul_const c')).continuous.comp (by fun_prop))
      hs
  refine ((integrable_exp_neg_abs hα).const_mul C).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  simpa [Real.norm_of_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)] using
    hbound x (Metric.mem_ball_self hδ) t

private lemma diffQuotIntegrand_integrable {c' x : ℂ} (hcre' : 0 < c'.re)
    (hx : |x.im| < c'.re / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi * (c'⁻¹).re) :
    Integrable (fun t : ℝ => diffQuotIntegrand c' x ((t : ℂ) + (ε : ℂ) * I)) := by
  have hint := diffDerivIntegrand_integrable hcre' hx hε0.ne' (by rwa [abs_of_pos hε0])
  have hcont : Continuous fun t : ℝ => diffQuotIntegrand c' x ((t : ℂ) + (ε : ℂ) * I) := by
    have hden : ∀ t : ℝ, ((t : ℂ) + (ε : ℂ) * I) * sinh (((t : ℂ) + (ε : ℂ) * I) * c') ≠ 0 :=
      fun t => mul_ne_zero (fun h0 => hε0.ne' (by simpa using congrArg Complex.im h0))
        (sinh_mul_ne_zero_of_im_strip hcre' (by simpa using hε0.ne')
          (by simpa [abs_of_pos hε0] using hε1))
    exact Continuous.div (by fun_prop) (Continuous.mul (by fun_prop)
      ((differentiable_sinh_C.comp (differentiable_id.mul_const c')).continuous.comp (by fun_prop)))
      hden
  refine ((hint.norm.const_mul (1 / ε)).mono' hcont.aestronglyMeasurable ?_)
  filter_upwards with t
  have hw_ge : ε ≤ ‖(t : ℂ) + (ε : ℂ) * I‖ := by
    have him : |((t : ℂ) + (ε : ℂ) * I).im| ≤ ‖(t : ℂ) + (ε : ℂ) * I‖ :=
      Complex.abs_im_le_norm _
    simpa [abs_of_pos hε0] using him
  rw [diffQuotIntegrand, norm_div, norm_mul, div_mul_eq_div_div_swap, div_eq_mul_inv _ ‖_‖,
    mul_comm _ ‖_‖⁻¹]
  have hinv : ‖(t : ℂ) + (ε : ℂ) * I‖⁻¹ ≤ 1 / ε := by
    rw [one_div]; exact inv_anti₀ hε0 hw_ge
  simpa [Real.norm_of_nonneg (norm_nonneg _), diffDerivIntegrand, norm_div] using
    mul_le_mul_of_nonneg_right hinv
      (norm_nonneg (exp (-2 * I * x * ((t : ℂ) + (ε : ℂ) * I)) /
        sinh (((t : ℂ) + (ε : ℂ) * I) * c')))

private lemma diffQuotExponent_hasDerivAt {c' x₀ : ℂ} (hcre' : 0 < c'.re)
    (hx₀ : |x₀.im| < c'.re / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi * (c'⁻¹).re) :
    HasDerivAt (fun x => diffQuotExponent c' x ε)
      (I * ∫ t : ℝ, diffDerivIntegrand c' x₀ ((t : ℂ) + (ε : ℂ) * I)) x₀ := by
  set δ : ℝ := (c'.re / 2 - |x₀.im|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hx' : |x₀.im| + δ < c'.re / 2 := by dsimp only [δ]; linarith
  obtain ⟨C, α, _, hα, hbound⟩ := exists_global_exp_bound_diffDeriv hcre' hε0.ne'
    (by rwa [abs_of_pos hε0]) hδ hx'
  have hball : Metric.ball x₀ δ ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hδ
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun t : ℝ => diffQuotIntegrand c' x ((t : ℂ) + (ε : ℂ) * I)) := by
    refine Eventually.of_forall fun x => ?_
    have hden : ∀ t : ℝ, ((t : ℂ) + (ε : ℂ) * I) * sinh (((t : ℂ) + (ε : ℂ) * I) * c') ≠ 0 :=
      fun t => mul_ne_zero (fun h0 => hε0.ne' (by simpa using congrArg Complex.im h0))
        (sinh_mul_ne_zero_of_im_strip hcre' (by simpa using hε0.ne')
          (by simpa [abs_of_pos hε0] using hε1))
    have hnum : Continuous fun t : ℝ => exp (-2 * I * x * ((t : ℂ) + (ε : ℂ) * I)) := by
      fun_prop
    exact (Continuous.div hnum (Continuous.mul (by fun_prop)
      ((differentiable_sinh_C.comp (differentiable_id.mul_const c')).continuous.comp (by fun_prop)))
      hden).aestronglyMeasurable
  have hF_int := diffQuotIntegrand_integrable hcre' hx₀ hε0 hε1
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => (-2 * I) * diffDerivIntegrand c' x₀ ((t : ℂ) + (ε : ℂ) * I)) :=
    ((diffDerivIntegrand_integrable hcre' hx₀ hε0.ne'
      (by rwa [abs_of_pos hε0])).aestronglyMeasurable.const_mul _)
  have h_bound : ∀ᵐ t : ℝ ∂volume, ∀ x ∈ Metric.ball x₀ δ,
      ‖(-2 * I) * diffDerivIntegrand c' x ((t : ℂ) + (ε : ℂ) * I)‖ ≤
        (2 * C) * Real.exp (-α * |t|) := by
    filter_upwards with t
    intro x hx
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_two, Complex.norm_I, mul_one]
    have hb := hbound x hx t
    linarith
  have hdiff : ∀ᵐ t : ℝ ∂volume, ∀ x ∈ Metric.ball x₀ δ,
      HasDerivAt (fun x => diffQuotIntegrand c' x ((t : ℂ) + (ε : ℂ) * I))
        ((-2 * I) * diffDerivIntegrand c' x ((t : ℂ) + (ε : ℂ) * I)) x := by
    filter_upwards with t
    intro x _
    set w : ℂ := (t : ℂ) + (ε : ℂ) * I
    have hw0 : w ≠ 0 := fun h0 => hε0.ne' (by simpa [w] using congrArg Complex.im h0)
    have h1 : HasDerivAt (fun x : ℂ => -2 * I * x * w) (-2 * I * w) x := by
      simpa using ((hasDerivAt_id x).const_mul (-2 * I)).mul_const w
    have h2 : HasDerivAt (fun x : ℂ => exp (-2 * I * x * w))
        (exp (-2 * I * x * w) * (-2 * I * w)) x := h1.cexp
    have h3 := h2.div_const (w * sinh (w * c'))
    refine h3.congr_deriv ?_
    dsimp only [diffDerivIntegrand]
    change exp (-2 * I * x * w) * (-2 * I * w) / (w * sinh (w * c')) =
      -2 * I * (exp (-2 * I * x * w) / sinh (w * c'))
    field_simp [hw0]
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int
    hF'_meas h_bound ((integrable_exp_neg_abs hα).const_mul (2 * C)) hdiff).2
  have hsm := hint_deriv.const_mul (-1 / 2 : ℂ)
  rw [integral_const_mul, ← mul_assoc, show (-1 / 2 : ℂ) * (-2 * I) = I by ring] at hsm
  exact hsm

private lemma hasDerivAt_sinh_mul_zero (c' : ℂ) :
    HasDerivAt (fun u : ℂ => sinh (u * c')) c' 0 := by
  have hs : (fun u : ℂ => sinh (u * c')) = fun u => (exp (u * c') - exp (-(u * c'))) / 2 := by
    ext u
    apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
    rw [Complex.two_sinh, mul_div_cancel₀ _ two_ne_zero]
  rw [hs]
  have h1 : HasDerivAt (fun u : ℂ => exp (u * c')) (1 * c') 0 := by
    simpa [zero_mul, Complex.exp_zero] using ((hasDerivAt_id (0 : ℂ)).mul_const c').cexp
  have h2 : HasDerivAt (fun u : ℂ => exp (-(u * c'))) (1 * -c') 0 := by
    simpa [zero_mul, neg_zero, Complex.exp_zero] using
      (((hasDerivAt_id (0 : ℂ)).mul_const c').neg).cexp
  convert (h1.sub h2).div_const 2 using 1
  ring

private lemma diffDerivIntegrand_integral_eval {c' x : ℂ} (hcre' : 0 < c'.re)
    (hx : |x.im| < c'.re / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi * (c'⁻¹).re) :
    ∫ t : ℝ, diffDerivIntegrand c' x ((t : ℂ) + (ε : ℂ) * I) =
      (-2 * Real.pi * I * c'⁻¹) / (1 + exp (-2 * Real.pi * c'⁻¹ * x)) := by
  have hcre'_inv : 0 < (c'⁻¹).re := inv_re_pos_of_pos hcre'
  have hc'0 : c' ≠ 0 := mod_b_ne_zero_of_pos hcre'
  set ε' : ℝ := ε - Real.pi * (c'⁻¹).re
  have hε'_neg : ε' < 0 := by dsimp only [ε']; linarith
  have hε'_gt : -Real.pi * (c'⁻¹).re < ε' := by dsimp only [ε']; linarith
  have hint_top := diffDerivIntegrand_integrable hcre' hx hε0.ne' (by rwa [abs_of_pos hε0])
  have hint_bot := diffDerivIntegrand_integrable hcre' hx hε'_neg.ne
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hneg : Tendsto (fun R : ℕ => -(R : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have h1 := intervalIntegral_tendsto_integral hint_bot hneg tendsto_natCast_atTop_atTop
  have h2 := intervalIntegral_tendsto_integral hint_top hneg tendsto_natCast_atTop_atTop
  set δ : ℝ := (c'.re / 2 - |x.im|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hx' : |x.im| + δ < c'.re / 2 := by dsimp only [δ]; linarith
  obtain ⟨C, α, _, hα, hbound⟩ := exists_exp_bound_diffDeriv hcre' (y₁ := ε') (y₂ := ε)
    (by linarith) hδ hx'
  set T : ℝ := max 1 ((max |ε'| |ε| * |c'.im| + 1) / c'.re)
  have hv_tendsto : ∀ s : ℝ, |s| = 1 →
      Tendsto (fun R : ℕ => I • ∫ y : ℝ in ε'..ε,
        diffDerivIntegrand c' x ((((s * (R : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    intro s hs
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ᶠ R : ℕ in atTop,
        ‖I • ∫ y : ℝ in ε'..ε,
            diffDerivIntegrand c' x ((((s * (R : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          (C * |ε - ε'|) * Real.exp (-α * (R : ℝ)) := by
      rw [Filter.eventually_atTop]
      refine ⟨Nat.ceil T, fun R hR => ?_⟩
      have hRT : T ≤ (R : ℝ) := le_trans (Nat.ceil_le.mp hR) le_rfl
      have hsr : |s * (R : ℝ)| = (R : ℝ) := by
        rw [abs_mul, hs, one_mul, abs_of_nonneg (Nat.cast_nonneg R)]
      rw [norm_smul, Complex.norm_I, one_mul]
      have hle : ‖∫ y : ℝ in ε'..ε,
          diffDerivIntegrand c' x ((((s * (R : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          (C * Real.exp (-α * (R : ℝ))) * |ε - ε'| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        have hy' : y ∈ Set.Icc ε' ε := by
          have := Set.uIoc_subset_uIcc hy
          rwa [Set.uIcc_of_le (by linarith)] at this
        simpa [hsr] using hbound x (Metric.mem_ball_self hδ) y hy' (s * (R : ℝ)) T (by rwa [hsr])
      linarith
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hnorm
      (tendsto_exp_neg_mul_nat hα (C * |ε - ε'|))
  have hvp : Tendsto (fun R : ℕ => I • ∫ y : ℝ in ε'..ε,
      diffDerivIntegrand c' x (((R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hv_tendsto 1 (by simp)
  have hvm : Tendsto (fun R : ℕ => I • ∫ y : ℝ in ε'..ε,
      diffDerivIntegrand c' x (((-(R : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hv_tendsto (-1) (by simp)
  have hres_ev : ∀ᶠ R : ℕ in atTop,
      (((∫ t : ℝ in (-(R : ℝ))..(R : ℝ), diffDerivIntegrand c' x ((t : ℂ) + (ε' : ℂ) * I)) -
        ∫ t : ℝ in (-(R : ℝ))..(R : ℝ), diffDerivIntegrand c' x ((t : ℂ) + (ε : ℂ) * I)) +
        I • ∫ y : ℝ in ε'..ε, diffDerivIntegrand c' x (((R : ℝ) : ℂ) + (y : ℂ) * I)) -
        I • ∫ y : ℝ in ε'..ε, diffDerivIntegrand c' x (((-(R : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) =
      2 * Real.pi * I * c'⁻¹ := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun R hR => ?_⟩
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    set z : ℂ := (-(R : ℝ) : ℂ) + (ε' : ℂ) * I
    set w : ℂ := ((R : ℝ) : ℂ) + (ε : ℂ) * I
    have hzre : z.re = -(R : ℝ) := by simp [z]
    have hzim : z.im = ε' := by simp [z]
    have hwre : w.re = (R : ℝ) := by simp [w]
    have hwim : w.im = ε := by simp [w]
    set U : Set ℂ := Set.Ioo (-(R : ℝ) - 1) ((R : ℝ) + 1) ×ℂ
      Set.Ioo (-Real.pi * (c'⁻¹).re) (Real.pi * (c'⁻¹).re)
    have hU : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
    have hf : DifferentiableOn ℂ (diffDerivIntegrand c' x) (U \ {(0 : ℂ)}) := by
      intro u hu
      have huU : u ∈ U := hu.1
      have hu0 : u ≠ 0 := hu.2
      rw [Complex.mem_reProdIm] at huU
      have him : |u.im| < Real.pi * (c'⁻¹).re := abs_lt.mpr ⟨by linarith [huU.2.1], huU.2.2⟩
      have hsinh0 : sinh (u * c') ≠ 0 := by
        intro h0
        obtain ⟨k, hk⟩ := (sinh_eq_zero_iff_exists_int _).mp h0
        have hu_eq : u = (k : ℂ) * (Real.pi * I * c'⁻¹) := by
          apply mul_right_cancel₀ hc'0
          calc u * c' = (k : ℂ) * (Real.pi * I) := hk
            _ = (k : ℂ) * (Real.pi * I * c'⁻¹) * c' := by
              rw [mul_assoc, mul_assoc (Real.pi * I), inv_mul_cancel₀ hc'0, mul_one]
        rcases eq_or_ne k 0 with rfl | hk0
        · exact hu0 (by simpa using hu_eq)
        · have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          have huim : u.im = (k : ℝ) * (Real.pi * (c'⁻¹).re) := by
            rw [hu_eq, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
              show (Real.pi : ℂ) * I * c'⁻¹ = ((Real.pi : ℂ) * c'⁻¹) * I by ring,
              Complex.mul_I_im, Complex.re_ofReal_mul]
          have hge : Real.pi * (c'⁻¹).re ≤ |u.im| := by
            rw [huim, abs_mul, abs_of_pos (mul_pos Real.pi_pos hcre'_inv)]
            exact le_mul_of_one_le_left (mul_pos Real.pi_pos hcre'_inv).le hk_ge
          linarith
      have hnum : DifferentiableAt ℂ (fun v : ℂ => exp (-2 * I * x * v)) u :=
        (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)) u
      have hden : DifferentiableAt ℂ (fun v : ℂ => sinh (v * c')) u :=
        (differentiable_sinh_C.comp (differentiable_id.mul_const c')) u
      exact (hnum.div hden hsinh0).differentiableWithinAt
    have htend : Tendsto (fun u : ℂ => (u - 0) * diffDerivIntegrand c' x u)
        (𝓝[≠] 0) (𝓝 c'⁻¹) := by
      have hslope := (hasDerivAt_sinh_mul_zero c').tendsto_slope_zero
      have hslope_inv : Tendsto (fun u : ℂ => u / sinh (u * c')) (𝓝[≠] 0) (𝓝 c'⁻¹) := by
        have hinv := hslope.inv₀ hc'0
        refine hinv.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u (_hu : u ≠ 0)
        simp [smul_eq_mul, inv_mul_eq_div, div_eq_mul_inv]
      have hexp0 : Tendsto (fun u : ℂ => exp (-2 * I * x * u)) (𝓝[≠] 0) (𝓝 1) := by
        have hc : Continuous fun u : ℂ => exp (-2 * I * x * u) := by fun_prop
        have hlim0 : Tendsto (fun u : ℂ => exp (-2 * I * x * u)) (𝓝 0) (𝓝 1) := by
          simpa using hc.tendsto 0
        exact hlim0.mono_left nhdsWithin_le_nhds
      have hprod := hexp0.mul hslope_inv
      rw [one_mul] at hprod
      refine hprod.congr' (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [sub_zero, diffDerivIntegrand]; ring
    have h0U : (0 : ℂ) ∈ U := by
      rw [Complex.mem_reProdIm]
      simp only [Complex.zero_re, Complex.zero_im]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩⟩
    have hmero : ∀ s ∈ ({(0 : ℂ)} : Finset ℂ), s ∈ U →
        MeromorphicAt (diffDerivIntegrand c' x) s := by
      intro s hs _
      rcases Finset.mem_singleton.mp hs with rfl
      refine TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul ?_ htend
      have hnh : U \ {(0 : ℂ)} ∈ 𝓝[≠] (0 : ℂ) :=
        inter_mem (nhdsWithin_le_nhds (hU.mem_nhds h0U)) self_mem_nhdsWithin
      exact Filter.Eventually.mono hnh fun u hu =>
        (hf u hu).differentiableAt ((hU.sdiff isClosed_singleton).mem_nhds hu)
    have hrect_sub_U : z.Rectangle w ⊆ U := by
      intro u hu
      change u ∈ Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im at hu
      rw [Complex.mem_reProdIm, hzre, hwre, hzim, hwim,
        Set.uIcc_of_le (by linarith : -(R : ℝ) ≤ R),
        Set.uIcc_of_le (by linarith : ε' ≤ ε)] at hu
      rw [Complex.mem_reProdIm]
      exact ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
        ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
    have hrect_closed : IsClosed (z.Rectangle w) := isClosed_Icc.reProdIm isClosed_Icc
    have hfront_sub_U : frontier (z.Rectangle w) ⊆ U :=
      frontier_subset_closure.trans (by rw [hrect_closed.closure_eq]; exact hrect_sub_U)
    have h0_int : (0 : ℂ) ∈ interior (z.Rectangle w) := by
      rw [mem_interior]
      refine ⟨Set.Ioo (-(R : ℝ)) (R : ℝ) ×ℂ Set.Ioo ε' ε, ?_,
        isOpen_Ioo.reProdIm isOpen_Ioo, ?_⟩
      · intro u hu
        change u ∈ Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im
        rw [Complex.mem_reProdIm] at hu ⊢
        rw [hzre, hwre, hzim, hwim, Set.uIcc_of_le (by linarith : -(R : ℝ) ≤ R),
          Set.uIcc_of_le (by linarith : ε' ≤ ε)]
        exact ⟨⟨hu.1.1.le, hu.1.2.le⟩, ⟨hu.2.1.le, hu.2.2.le⟩⟩
      · rw [Complex.mem_reProdIm]
        simp only [Complex.zero_re, Complex.zero_im]
        exact ⟨⟨by linarith, hRpos⟩, ⟨hε'_neg, hε0⟩⟩
    have hγU : ∀ t ∈ Set.uIcc 0 4, z.rectBoundary w t ∈ U := fun t _ =>
      hfront_sub_U (Complex.rectBoundary_mem_frontier t)
    have hoff : ∀ t ∈ Set.uIcc 0 4, z.rectBoundary w t ∉ (({(0 : ℂ)} : Finset ℂ) : Set ℂ) := by
      intro t _ hmem
      simp only [Finset.mem_coe, Finset.mem_singleton] at hmem
      have hfr : (0 : ℂ) ∈ frontier (z.Rectangle w) := by
        rw [← hmem]; exact Complex.rectBoundary_mem_frontier t
      exact (disjoint_interior_frontier.notMem_of_mem_left h0_int) hfr
    have hcrt := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      hU (by simpa using hf) hmero (Complex.isPiecewiseC1On_rectBoundary z w) hγU
      ((Complex.rectBoundary_zero z w).trans (Complex.rectBoundary_four z w).symm)
      hoff (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub_U)
    have hwind : TauCeti.Contour.windingNumber (z.rectBoundary w) 0 4 0 = 1 := by
      refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
      rw [Complex.mem_reProdIm, hzre, hwre, hzim, hwim]
      simp only [Complex.zero_re, Complex.zero_im]
      exact ⟨⟨by linarith, hRpos⟩, ⟨hε'_neg, hε0⟩⟩
    have hres : TauCeti.Contour.residue (diffDerivIntegrand c' x) 0 = c'⁻¹ :=
      TauCeti.Contour.residue_eq_of_tendsto_sub_mul
        (hmero 0 (Finset.mem_singleton_self 0) h0U)
        htend
    have hcont_fr : ContinuousOn (diffDerivIntegrand c' x) (frontier (z.Rectangle w)) := by
      refine hf.continuousOn.mono fun u hu => ⟨hfront_sub_U hu, fun hu0 => ?_⟩
      exact (disjoint_interior_frontier.notMem_of_mem_left h0_int)
        ((Set.mem_singleton_iff.mp hu0) ▸ hu)
    have hrect_eq := Complex.integral_rectBoundary hcont_fr
    rw [hrect_eq, Finset.sum_singleton, hwind, one_mul, hres] at hcrt
    simpa [z, w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hcrt
  have hlim := ((h1.sub h2).add hvp).sub hvm
  have hdiff_eq := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (hres_ev.mono fun _ h => h.symm))
  simp only [add_zero, sub_zero] at hdiff_eq
  have hbot_eq : ∫ t : ℝ, diffDerivIntegrand c' x ((t : ℂ) + (ε' : ℂ) * I) =
      -exp (-2 * Real.pi * c'⁻¹ * x) *
        ∫ t : ℝ, diffDerivIntegrand c' x ((t : ℂ) + (ε : ℂ) * I) := by
    have hshift : ∀ t : ℝ, diffDerivIntegrand c' x ((t : ℂ) + (ε' : ℂ) * I) =
        -exp (-2 * Real.pi * c'⁻¹ * x) *
          diffDerivIntegrand c' x (((t - Real.pi * (c'⁻¹).im : ℝ) : ℂ) + (ε : ℂ) * I) := by
      intro t
      set w : ℂ := ((t - Real.pi * (c'⁻¹).im : ℝ) : ℂ) + (ε : ℂ) * I
      have hw_eq : (t : ℂ) + (ε' : ℂ) * I = w - Real.pi * I * c'⁻¹ := by
        apply Complex.ext
        · simp [w, ε', Complex.mul_re, Complex.mul_im]
        · simp [w, ε', Complex.mul_re, Complex.mul_im]
      rw [hw_eq, diffDerivIntegrand, diffDerivIntegrand]
      have hnum : exp (-2 * I * x * (w - Real.pi * I * c'⁻¹)) =
          exp (-2 * Real.pi * c'⁻¹ * x) * exp (-2 * I * x * w) := by
        rw [← exp_add]; congr 1
        calc -2 * I * x * (w - Real.pi * I * c'⁻¹)
            = -2 * I * x * w + 2 * (I * I) * Real.pi * c'⁻¹ * x := by ring
          _ = -2 * Real.pi * c'⁻¹ * x + -2 * I * x * w := by rw [I_mul_I]; ring
      have hden : sinh ((w - Real.pi * I * c'⁻¹) * c') = -sinh (w * c') := by
        rw [show (w - Real.pi * I * c'⁻¹) * c' = w * c' - Real.pi * I by
            field_simp [hc'0],
          Complex.sinh_sub, show sinh (Real.pi * I) = 0 by
            apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
            rw [mul_zero, Complex.two_sinh, exp_pi_mul_I, exp_neg, exp_pi_mul_I, inv_neg, inv_one,
              sub_self],
          show cosh (Real.pi * I) = -1 by
            apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
            rw [Complex.two_cosh, exp_pi_mul_I, exp_neg, exp_pi_mul_I, inv_neg, inv_one]; ring]
        ring
      rw [hnum, hden]; ring
    simp_rw [hshift]
    rw [integral_const_mul,
      show (∫ t : ℝ, diffDerivIntegrand c' x (((t - Real.pi * (c'⁻¹).im : ℝ) : ℂ) + (ε : ℂ) * I)) =
        ∫ t : ℝ, diffDerivIntegrand c' x ((t : ℂ) + (ε : ℂ) * I) by
        simpa [sub_eq_add_neg] using
          integral_add_right_eq_self
            (fun u : ℝ => diffDerivIntegrand c' x ((u : ℂ) + (ε : ℂ) * I))
            (-(Real.pi * (c'⁻¹).im))]
  have h1ne : 1 + exp (-2 * Real.pi * c'⁻¹ * x) ≠ 0 := by
    intro h0
    have hexp : exp (-2 * Real.pi * c'⁻¹ * x) = exp (Real.pi * I) := by
      rw [exp_pi_mul_I]; linear_combination h0
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hmul : -2 * Real.pi * c'⁻¹ * x =
        -2 * Real.pi * c'⁻¹ * (-((2 * (k : ℂ) + 1) / 2) * I * c') := by
      rw [hk]; field_simp [hc'0]; ring
    have hxeq := mul_left_cancel₀
      (mul_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (ofReal_ne_zero.mpr Real.pi_ne_zero))
        (inv_ne_zero hc'0)) hmul
    have him : x.im = -((2 * (k : ℝ) + 1) / 2) * c'.re := by
      rw [hxeq, Complex.mul_im, Complex.mul_re, Complex.mul_im]
      simp
    have hkne : (2 * k + 1 : ℤ) ≠ 0 := by omega
    have hk_ge : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by exact_mod_cast Int.one_le_abs hkne
    have hge : c'.re / 2 ≤ |x.im| := by
      rw [him, abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos hcre']
      nlinarith
    linarith
  rw [hbot_eq] at hdiff_eq
  have hfac : -(1 + exp (-2 * Real.pi * c'⁻¹ * x)) *
      ∫ t : ℝ, diffDerivIntegrand c' x ((t : ℂ) + (ε : ℂ) * I) = 2 * Real.pi * I * c'⁻¹ := by
    linear_combination hdiff_eq
  rw [eq_div_iff h1ne]
  linear_combination -hfac

private lemma one_add_exp_ne_zero_of_strip {c' x : ℂ} (hcre' : 0 < c'.re)
    (hx : |x.im| < c'.re / 2) : 1 + exp (2 * Real.pi * c'⁻¹ * x) ≠ 0 := by
  have hc'0 : c' ≠ 0 := mod_b_ne_zero_of_pos hcre'
  intro h0
  have hexp : exp (2 * Real.pi * c'⁻¹ * x) = exp (Real.pi * I) := by
    rw [exp_pi_mul_I]; linear_combination h0
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hmul : 2 * Real.pi * c'⁻¹ * x =
      2 * Real.pi * c'⁻¹ * (((2 * (k : ℂ) + 1) / 2) * I * c') := by
    rw [hk]; field_simp [hc'0]; ring
  have hxeq := mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) (inv_ne_zero hc'0))
    hmul
  have him : x.im = ((2 * (k : ℝ) + 1) / 2) * c'.re := by
    rw [hxeq, Complex.mul_im, Complex.mul_re, Complex.mul_im]
    simp
  have hkne : (2 * k + 1 : ℤ) ≠ 0 := by omega
  have hk_ge : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by exact_mod_cast Int.one_le_abs hkne
  have hge : c'.re / 2 ≤ |x.im| := by
    rw [him, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hcre']
    nlinarith
  linarith

private lemma convex_im_strip (r : ℝ) : Convex ℝ {x : ℂ | |x.im| < r} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  change |x.im| < r at hx
  change |y.im| < r at hy
  change |(a • x + b • y).im| < r
  have him : (a • x + b • y).im = a * x.im + b * y.im := by
    simp [Complex.real_smul]
  rw [him]
  calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    _ < a * r + b * r := by nlinarith
    _ = r := by rw [← add_mul, hab, one_mul]

/-- General difference equation (Section 6.4, eq. 6.17) for `faddeevDilogIntegral` in the strip
$|\mathrm{Im}(x)| < \mathrm{Re}(c') / 2$, where $\{c, c'\} = \{b, b^{-1}\}$. -/
theorem faddeevDilogIntegral_diff_gen {b c c' : ℂ} (hbre : 0 < b.re) (hcre : 0 < c.re)
    (hcre' : 0 < c'.re) (hc : (c = b ∧ c' = b⁻¹) ∨ (c = b⁻¹ ∧ c' = b))
    {x : ℂ} (hx : |x.im| < c'.re / 2) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    faddeevDilogIntegral b (x - I * c / 2) ε / faddeevDilogIntegral b (x + I * c / 2) ε =
      1 + exp (2 * Real.pi * c'⁻¹ * x) := by
  have hcre'_inv : 0 < (c'⁻¹).re := inv_re_pos_of_pos hcre'
  have hc'0 : c' ≠ 0 := mod_b_ne_zero_of_pos hcre'
  have hε_c' : ε < Real.pi * (c'⁻¹).re := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [inv_inv]; exact lt_of_lt_of_le hε1 (min_le_left _ _)
    · exact lt_of_lt_of_le hε1 (min_le_right _ _)
  set S : Set ℂ := {z : ℂ | |z.im| < c'.re / 2}
  set H : ℂ → ℂ := fun z =>
    exp (diffQuotExponent c' z ε) / (1 + exp (2 * Real.pi * c'⁻¹ * z))
  have hS_open : IsOpen S := isOpen_lt (Continuous.abs Complex.continuous_im) continuous_const
  have hS_conv : Convex ℝ S := convex_im_strip (c'.re / 2)
  have hH_deriv : ∀ z ∈ S, HasDerivAt H 0 z := by
    intro z hz
    have hd1 := (diffQuotExponent_hasDerivAt hcre' hz hε0 hε_c').cexp
    have hev := diffDerivIntegrand_integral_eval hcre' hz hε0 hε_c'
    have hden_ne := one_add_exp_ne_zero_of_strip hcre' hz
    have hd2 : HasDerivAt (fun w : ℂ => 1 + exp (2 * Real.pi * c'⁻¹ * w))
        (2 * Real.pi * c'⁻¹ * exp (2 * Real.pi * c'⁻¹ * z)) z := by
      have hlin : HasDerivAt (fun w : ℂ => 2 * Real.pi * c'⁻¹ * w) (2 * Real.pi * c'⁻¹) z := by
        simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * c'⁻¹)
      simpa [mul_comm (exp _) _] using hlin.cexp.const_add 1
    have hq := hd1.div hd2 hden_ne
    convert hq using 1
    rw [hev]
    have h1ne : 1 + exp (-2 * Real.pi * c'⁻¹ * z) ≠ 0 := by
      intro h0
      apply hden_ne
      have hm := congrArg (· * exp (2 * Real.pi * c'⁻¹ * z)) h0
      rw [zero_mul, add_mul, one_mul, ← exp_add,
        show -2 * Real.pi * c'⁻¹ * z + 2 * Real.pi * c'⁻¹ * z = 0 by ring, exp_zero] at hm
      rwa [add_comm] at hm
    have hid : (I * ((-2 * Real.pi * I * c'⁻¹) / (1 + exp (-2 * Real.pi * c'⁻¹ * z)))) *
        (1 + exp (2 * Real.pi * c'⁻¹ * z)) =
        2 * Real.pi * c'⁻¹ * exp (2 * Real.pi * c'⁻¹ * z) := by
      have hratio : exp (2 * Real.pi * c'⁻¹ * z) / (1 + exp (2 * Real.pi * c'⁻¹ * z)) =
          1 / (1 + exp (-2 * Real.pi * c'⁻¹ * z)) := by
        rw [div_eq_div_iff hden_ne h1ne, one_mul, mul_add, mul_one, ← exp_add,
          show 2 * Real.pi * c'⁻¹ * z + -2 * Real.pi * c'⁻¹ * z = 0 by ring, exp_zero, add_comm]
      calc (I * ((-2 * Real.pi * I * c'⁻¹) / (1 + exp (-2 * Real.pi * c'⁻¹ * z)))) *
            (1 + exp (2 * Real.pi * c'⁻¹ * z))
          = 2 * Real.pi * c'⁻¹ * (1 / (1 + exp (-2 * Real.pi * c'⁻¹ * z))) *
              (1 + exp (2 * Real.pi * c'⁻¹ * z)) := by
            linear_combination -(2 * Real.pi * c'⁻¹ * (1 + exp (2 * Real.pi * c'⁻¹ * z)) /
              (1 + exp (-2 * Real.pi * c'⁻¹ * z))) * I_sq
        _ = 2 * Real.pi * c'⁻¹ * (exp (2 * Real.pi * c'⁻¹ * z) /
              (1 + exp (2 * Real.pi * c'⁻¹ * z))) * (1 + exp (2 * Real.pi * c'⁻¹ * z)) := by
            rw [hratio]
        _ = 2 * Real.pi * c'⁻¹ * exp (2 * Real.pi * c'⁻¹ * z) := by
            rw [mul_assoc (2 * Real.pi * c'⁻¹), div_mul_cancel₀ _ hden_ne]
    symm
    rw [div_eq_zero_iff, sub_eq_zero, mul_assoc (exp _) _ (1 + exp (2 * Real.pi * c'⁻¹ * z)), hid]
    exact Or.inl rfl
  have hH_diff : DifferentiableOn ℂ H S :=
    fun z hz => (hH_deriv z hz).differentiableAt.differentiableWithinAt
  have hH_fderiv : ∀ z ∈ S, fderivWithin ℂ H S z = 0 := fun z hz => by
    have hf := ((hH_deriv z hz).hasFDerivAt.hasFDerivWithinAt (s := S)).fderivWithin
      (hS_open.uniqueDiffWithinAt hz)
    simpa using hf
  have hH_const : ∀ n : ℕ, H x = H (-(n : ℂ)) := fun n =>
    hS_conv.is_const_of_fderivWithin_eq_zero hH_diff hH_fderiv hx
      (by simpa [S] using half_pos hcre')
  have hlim_ratio : Tendsto (fun n : ℕ => exp (diffQuotExponent c' (-(n : ℂ)) ε))
      atTop (𝓝 1) := by
    have hcm : Tendsto (fun n : ℕ => faddeevDilogIntegral b (-(n : ℂ) + (-1 / 2 : ℝ) * I * c) ε)
        atTop (𝓝 1) :=
      faddeevDilogIntegral_tendsto_neg_nat hbre hcre
        (hc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
        hε0 hε1 (-1 / 2) (by norm_num)
    have hcp : Tendsto (fun n : ℕ => faddeevDilogIntegral b (-(n : ℂ) + (1 / 2 : ℝ) * I * c) ε)
        atTop (𝓝 1) :=
      faddeevDilogIntegral_tendsto_neg_nat hbre hcre
        (hc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
        hε0 hε1 (1 / 2) (by norm_num)
    have hdiv := hcm.div hcp one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [Pi.div_apply]
    have hn_mem : (-(n : ℂ) : ℂ) ∈ S := by simpa [S] using half_pos hcre'
    rw [← diff_exponent_eq_diffQuot hbre hcre hcre' hc hn_mem hε0 hε1, exp_sub,
      faddeevDilogIntegral_def, faddeevDilogIntegral_def]
    congr 1
    · congr 2; push_cast; ring
    · congr 2; push_cast; ring
  have hlim_den : Tendsto (fun n : ℕ => 1 + exp (2 * Real.pi * c'⁻¹ * (-(n : ℂ))))
      atTop (𝓝 1) := by
    have hexp0 : Tendsto (fun n : ℕ => exp (2 * Real.pi * c'⁻¹ * (-(n : ℂ)))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ n : ℕ, ‖exp (2 * Real.pi * c'⁻¹ * (-(n : ℂ)))‖ =
          1 * Real.exp (-(2 * Real.pi * (c'⁻¹).re) * (n : ℝ)) := by
        intro n
        rw [one_mul, Complex.norm_exp]
        congr 1
        simp [Complex.mul_re]
      simp_rw [hnorm]
      exact tendsto_exp_neg_mul_nat (by positivity) 1
    simpa using tendsto_const_nhds.add hexp0
  have hlim_H : Tendsto (fun n : ℕ => H (-(n : ℂ))) atTop (𝓝 1) := by
    have hq := hlim_ratio.div hlim_den one_ne_zero
    rw [div_one] at hq
    exact hq.congr fun _ => rfl
  have hHx : H x = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n => hH_const n) hlim_H
  have hdenx := one_add_exp_ne_zero_of_strip hcre' hx
  have hHx_mul : exp (diffQuotExponent c' x ε) = 1 + exp (2 * Real.pi * c'⁻¹ * x) := by
    have hm := congrArg (· * (1 + exp (2 * Real.pi * c'⁻¹ * x))) hHx
    dsimp only [H] at hm
    rwa [div_mul_cancel₀ _ hdenx, one_mul] at hm
  rw [faddeevDilogIntegral_def, faddeevDilogIntegral_def, ← exp_sub,
    diff_exponent_eq_diffQuot hbre hcre hcre' hc hx hε0 hε1, hHx_mul]

/-- First difference equation (Section 6.4, eq. 6.17) for `faddeevDilogIntegral` in the strip
$|\mathrm{Im}(x)| < \mathrm{Re}(b^{-1}) / 2$. -/
theorem faddeevDilogIntegral_diff_b {b : ℂ} (hbre : 0 < b.re) {x : ℂ} (hx : |x.im| < (b⁻¹).re / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    faddeevDilogIntegral b (x - I * b / 2) ε / faddeevDilogIntegral b (x + I * b / 2) ε =
      1 + exp (2 * Real.pi * b * x) := by
  have h := faddeevDilogIntegral_diff_gen hbre hbre (inv_re_pos_of_pos hbre)
    (Or.inl ⟨rfl, rfl⟩) hx hε0 hε1
  simpa using h

/-- Cleared-denominator form of `faddeevDilogIntegral_diff_b`. -/
theorem faddeevDilogIntegral_diff_b_mul {b : ℂ} (hbre : 0 < b.re) {x : ℂ}
    (hx : |x.im| < (b⁻¹).re / 2) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    faddeevDilogIntegral b (x - I * b / 2) ε =
      (1 + exp (2 * Real.pi * b * x)) * faddeevDilogIntegral b (x + I * b / 2) ε := by
  have h := faddeevDilogIntegral_diff_b hbre hx hε0 hε1
  rw [div_eq_iff (faddeevDilogIntegral_ne_zero _ _ _)] at h
  exact h

/-- Second difference equation (Section 6.4, eq. 6.17) for `faddeevDilogIntegral` in the strip
$|\mathrm{Im}(x)| < \mathrm{Re}(b) / 2$. -/
theorem faddeevDilogIntegral_diff_bInv {b : ℂ} (hbre : 0 < b.re) {x : ℂ} (hx : |x.im| < b.re / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    faddeevDilogIntegral b (x - I * b⁻¹ / 2) ε / faddeevDilogIntegral b (x + I * b⁻¹ / 2) ε =
      1 + exp (2 * Real.pi * b⁻¹ * x) :=
  faddeevDilogIntegral_diff_gen hbre (inv_re_pos_of_pos hbre) hbre
    (Or.inr ⟨rfl, rfl⟩) hx hε0 hε1

/-- Cleared-denominator form of `faddeevDilogIntegral_diff_bInv`. -/
theorem faddeevDilogIntegral_diff_bInv_mul {b : ℂ} (hbre : 0 < b.re) {x : ℂ}
    (hx : |x.im| < b.re / 2) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    faddeevDilogIntegral b (x - I * b⁻¹ / 2) ε =
      (1 + exp (2 * Real.pi * b⁻¹ * x)) * faddeevDilogIntegral b (x + I * b⁻¹ / 2) ε := by
  have h := faddeevDilogIntegral_diff_bInv hbre hx hε0 hε1
  rw [div_eq_iff (faddeevDilogIntegral_ne_zero _ _ _)] at h
  exact h

end FaddeevIntegralDiff

end Papers.arxiv_2508_12537
