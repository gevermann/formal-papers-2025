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

public import Papers.arxiv_2508_12537.FaddeevDilog
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
# Integral Representation of Faddeev's Quantum Dilogarithm (Section 6.4, Eq. 6.18)

Formalization of the integral representation of Faddeev's quantum dilogarithm (eq. 6.18) from
Sergey Sergeev, *On algebraic structures underlying the rational Kashiwara-Miwa-type models*
(`arXiv:2508.12537v1`), under standard Lean axioms:

- Definition of the contour integral exponent along $\mathbb{R} + i\varepsilon$
  (`faddeevDilogExponent`) and integral dilogarithm (`faddeevDilogIntegral`).
- Uniform exponential tail bounds, Lebesgue integrability, contour independence in $\varepsilon$,
  holomorphicity on the analyticity strip $|\mathrm{Im}(x)| < \mathrm{Im}(\eta)$, and asymptotic
  decay $\varphi_{\mathrm{int}}(-n + s i c; \varepsilon) \to 1$ as $n \to \infty$.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti MeasureTheory Filter Topology

/-! ### Definitions, Zero-Freeness, and Exponential Tail Bounds (eq. 6.18) -/

section FaddeevIntegral

/-- Integrand $e^{-2ixw} / (w \sinh(wb) \sinh(w/b))$ of Faddeev's quantum dilogarithm integral
(Section 6.4, eq. 6.18). -/
noncomputable def faddeevDilogIntegrand (b x w : ℂ) : ℂ :=
  exp (-2 * I * x * w) / (w * sinh (w * b) * sinh (w / b))

theorem faddeevDilogIntegrand_def (b x w : ℂ) :
    faddeevDilogIntegrand b x w = exp (-2 * I * x * w) / (w * sinh (w * b) * sinh (w / b)) := by
  rfl

/-- Integral exponent $\frac{1}{4} \int_{\mathbb{R}+i\varepsilon} \frac{e^{-2ixw}}{\sinh(wb)
\sinh(w/b)} \frac{dw}{w}$ along the shifted real line $w = t + i\varepsilon$ (eq. 6.18). -/
noncomputable def faddeevDilogExponent (b x : ℂ) (ε : ℝ) : ℂ :=
  (1 / 4 : ℂ) * ∫ t : ℝ, faddeevDilogIntegrand b x ((t : ℂ) + (ε : ℂ) * I)

theorem faddeevDilogExponent_def (b x : ℂ) (ε : ℝ) :
    faddeevDilogExponent b x ε =
      (1 / 4 : ℂ) * ∫ t : ℝ, faddeevDilogIntegrand b x ((t : ℂ) + (ε : ℂ) * I) := by rfl

/-- Integral representation of Faddeev's quantum dilogarithm
$\varphi_{\mathrm{int}}(x; \varepsilon) = \exp(\text{faddeevDilogExponent } b\, x\, \varepsilon)$
(Section 6.4, eq. 6.18). -/
noncomputable def faddeevDilogIntegral (b x : ℂ) (ε : ℝ) : ℂ :=
  exp (faddeevDilogExponent b x ε)

theorem faddeevDilogIntegral_def (b x : ℂ) (ε : ℝ) :
    faddeevDilogIntegral b x ε = exp (faddeevDilogExponent b x ε) := by rfl

theorem faddeevDilogIntegral_ne_zero (b x : ℂ) (ε : ℝ) :
    faddeevDilogIntegral b x ε ≠ 0 := exp_ne_zero _

theorem sinh_eq_zero_iff_exists_int (z : ℂ) :
    sinh z = 0 ↔ ∃ k : ℤ, z = k * (Real.pi * I) := by
  refine ⟨fun hz => ?_, fun ⟨k, hk⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := exp_eq_one_iff.mp (show exp (2 * z) = 1 by
      have h2 := sub_eq_zero.mp (by rw [← two_sinh, hz]; ring)
      rw [two_mul, exp_add]; nth_rw 2 [h2]; rw [← exp_add]; simp)
    exact ⟨k, by linear_combination (1 / 2 : ℂ) * hk⟩
  · rw [hk, ← mul_eq_zero_iff_left (two_ne_zero (α := ℂ)), two_sinh,
      show -((k : ℂ) * (Real.pi * I)) = ((-k : ℤ) : ℂ) * (Real.pi * I) by push_cast; ring,
      exp_int_mul, exp_int_mul, exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one, sub_self]

theorem inv_re_pos_of_pos {c : ℂ} (hcre : 0 < c.re) : 0 < (c⁻¹).re := by
  have hc0 : c ≠ 0 := mod_b_ne_zero_of_pos hcre
  rw [Complex.inv_re]; exact div_pos hcre (Complex.normSq_pos.mpr hc0)

theorem sinh_mul_ne_zero_of_im_strip {c w : ℂ} (hcre : 0 < c.re) (hw0 : w.im ≠ 0)
    (hwim : |w.im| < Real.pi * (c⁻¹).re) : sinh (w * c) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (sinh_eq_zero_iff_exists_int _).mp h
  have hc0 : c ≠ 0 := mod_b_ne_zero_of_pos hcre
  have hw_eq : w = (k : ℂ) * (Real.pi * I * c⁻¹) := by
    apply mul_right_cancel₀ hc0
    calc w * c = (k : ℂ) * (Real.pi * I) := hk
      _ = (k : ℂ) * (Real.pi * I * c⁻¹) * c := by
        rw [mul_assoc, mul_assoc (Real.pi * I), inv_mul_cancel₀ hc0, mul_one]
  have him : w.im = (k : ℝ) * (Real.pi * (c⁻¹).re) := by
    rw [hw_eq, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
    rw [show (Real.pi : ℂ) * I * c⁻¹ = ((Real.pi : ℂ) * c⁻¹) * I by ring,
      Complex.mul_I_im, Complex.re_ofReal_mul]
  rcases eq_or_ne k 0 with rfl | hk0
  · exact hw0 (by simpa using him)
  · have hcrei : 0 < (c⁻¹).re := inv_re_pos_of_pos hcre
    have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hge : Real.pi * (c⁻¹).re ≤ |w.im| := by
      rw [him, abs_mul, abs_of_pos (mul_pos Real.pi_pos hcrei)]
      exact le_mul_of_one_le_left (mul_pos Real.pi_pos hcrei).le hk_ge
    linarith

private lemma sinh_mul_ne_zero_of_im_mem {c w : ℂ} (hcre : 0 < c.re)
    (hwlo : -Real.pi * (c⁻¹).re < w.im) (hwhi : w.im < Real.pi * (c⁻¹).re) (hw0 : w.im ≠ 0) :
    sinh (w * c) ≠ 0 :=
  sinh_mul_ne_zero_of_im_strip hcre hw0 (abs_lt.mpr ⟨by linarith, hwhi⟩)

private lemma abs_exp_sub_exp_neg_ge (r : ℝ) :
    Real.exp |r| - 1 ≤ |Real.exp r - Real.exp (-r)| := by
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    linarith [Real.exp_le_one_iff.mpr (by linarith : -r ≤ 0)]
  · rw [abs_of_nonpos hr, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    linarith [Real.exp_le_one_iff.mpr hr]

private lemma norm_sinh_mul_ge {c : ℂ} (hcre : 0 < c.re) {M : ℝ}
    {t y : ℝ} (hy : |y| ≤ M) :
    (Real.exp (|t| * c.re - M * |c.im|) - 1) / 2 ≤ ‖sinh (((t : ℂ) + (y : ℂ) * I) * c)‖ := by
  set z : ℂ := ((t : ℂ) + (y : ℂ) * I) * c
  have hre : z.re = t * c.re - y * c.im := by
    simp [z, Complex.mul_re]
  have habs : |t| * c.re - M * |c.im| ≤ |z.re| := by
    rw [hre]
    have h1 : |t * c.re| - |y * c.im| ≤ |t * c.re - y * c.im| := abs_sub_abs_le_abs_sub _ _
    have h2 : |t * c.re| = |t| * c.re := by rw [abs_mul, abs_of_pos hcre]
    have h3 : |y * c.im| ≤ M * |c.im| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    linarith
  have hexp : Real.exp (|t| * c.re - M * |c.im|) - 1 ≤ |Real.exp z.re - Real.exp (-z.re)| := by
    calc Real.exp (|t| * c.re - M * |c.im|) - 1
        ≤ Real.exp |z.re| - 1 := by gcongr
      _ ≤ |Real.exp z.re - Real.exp (-z.re)| := abs_exp_sub_exp_neg_ge z.re
  have hsinh : |Real.exp z.re - Real.exp (-z.re)| / 2 ≤ ‖sinh z‖ := by
    have hs : sinh z = (exp z - exp (-z)) / 2 := by
      apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
      rw [Complex.two_sinh, mul_div_cancel₀ _ two_ne_zero]
    rw [hs, norm_div, Complex.norm_two]
    gcongr
    calc |Real.exp z.re - Real.exp (-z.re)|
        = |‖exp z‖ - ‖exp (-z)‖| := by
          rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
      _ ≤ ‖exp z - exp (-z)‖ := abs_norm_sub_norm_le _ _
  linarith

theorem norm_sinh_mul_tail_ge {c : ℂ} (hcre : 0 < c.re) {M : ℝ}
    {t y : ℝ} (hy : |y| ≤ M) (ht : (M * |c.im| + 1) / c.re ≤ |t|) :
    (1 / 4 : ℝ) * Real.exp (-M * |c.im|) * Real.exp (|t| * c.re) ≤
      ‖sinh (((t : ℂ) + (y : ℂ) * I) * c)‖ := by
  have harg : 1 ≤ |t| * c.re - M * |c.im| := by
    have := (div_le_iff₀ hcre).mp ht
    linarith
  have hexp1 : 2 ≤ Real.exp (|t| * c.re - M * |c.im|) := by
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ Real.exp (|t| * c.re - M * |c.im|) := Real.exp_le_exp.mpr harg
  have hhalf : (1 / 2 : ℝ) * Real.exp (|t| * c.re - M * |c.im|) ≤
      Real.exp (|t| * c.re - M * |c.im|) - 1 := by linarith
  have hsplit : Real.exp (|t| * c.re - M * |c.im|) =
      Real.exp (-M * |c.im|) * Real.exp (|t| * c.re) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 := norm_sinh_mul_ge hcre (t := t) hy
  linarith [hhalf, hsplit]

theorem integrable_exp_neg_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ => Real.exp (-α * |t|)) := by
  have hpos : Integrable (Set.indicator (Set.Ici (0 : ℝ)) (fun t => Real.exp (-α * t))) := by
    have h0 := (((integrableOn_exp_neg_Ioi (-1 : ℝ)).mono_set
      (fun (t : ℝ) (ht : t ∈ Set.Ici 0) => show (-1 : ℝ) < t by
        linarith [Set.mem_Ici.mp ht])).integrable_indicator
      measurableSet_Ici).comp_mul_left' hα.ne'
    refine h0.congr (Eventually.of_forall fun t => ?_)
    by_cases ht : 0 ≤ t
    · have hat : 0 ≤ α * t := mul_nonneg hα.le ht
      simp [Set.indicator_of_mem, ht, hat, mul_comm]
    · have hat : ¬ 0 ≤ α * t := fun h => ht (nonneg_of_mul_nonneg_right h hα)
      simp [Set.indicator_of_notMem, ht, hat]
  have hneg : Integrable (Set.indicator (Set.Iio (0 : ℝ)) (fun t => Real.exp (α * t))) := by
    have h0 := ((integrableOn_exp_neg_Ioi (0 : ℝ)).integrable_indicator
      measurableSet_Ioi).comp_mul_left' hα.ne'
    have h0neg := h0.comp_neg
    refine h0neg.congr (Eventually.of_forall fun t => ?_)
    by_cases ht : t < 0
    · simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi, ht, ite_true,
        show 0 < α * -t by nlinarith]
      ring_nf
    · simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi, ht, ite_false,
        show ¬ 0 < α * -t by nlinarith]
  refine (hpos.add hneg).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with t
  rcases le_or_gt 0 t with ht | ht
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply,
      Set.indicator_of_mem ht, Set.indicator_of_notMem (Set.notMem_Iio.mpr ht), add_zero,
      abs_of_nonneg ht]
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply,
      Set.indicator_of_notMem (Set.notMem_Ici.mpr ht), Set.indicator_of_mem ht, zero_add,
      abs_of_neg ht]
    simp [neg_mul]

private lemma norm_exp_neg_two_I_mul (x : ℂ) (t y : ℝ) :
    ‖exp (-2 * I * x * ((t : ℂ) + (y : ℂ) * I))‖ = Real.exp (2 * x.im * t + 2 * x.re * y) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring

private lemma im_le_of_mem_ball {x x₀ : ℂ} {δ : ℝ} (hx : x ∈ Metric.ball x₀ δ) :
    |x.im| ≤ |x₀.im| + δ := by
  have h1 : |x.im - x₀.im| ≤ ‖x - x₀‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (x - x₀)
  have h2 : ‖x - x₀‖ ≤ δ := (mem_ball_iff_norm.mp hx).le
  calc |x.im| = |(x.im - x₀.im) + x₀.im| := by congr 1; ring
    _ ≤ |x.im - x₀.im| + |x₀.im| := abs_add_le _ _
    _ ≤ |x₀.im| + δ := by linarith

private lemma re_le_of_mem_ball {x x₀ : ℂ} {δ : ℝ} (hx : x ∈ Metric.ball x₀ δ) :
    |x.re| ≤ |x₀.re| + δ := by
  have h1 : |x.re - x₀.re| ≤ ‖x - x₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (x - x₀)
  have h2 : ‖x - x₀‖ ≤ δ := (mem_ball_iff_norm.mp hx).le
  calc |x.re| = |(x.re - x₀.re) + x₀.re| := by congr 1; ring
    _ ≤ |x.re - x₀.re| + |x₀.re| := abs_add_le _ _
    _ ≤ |x₀.re| + δ := by linarith

theorem sinh_inv_ne_zero_of_im_lt {c w : ℂ} (hcre : 0 < c.re) (hw0 : w ≠ 0)
    (hwim : |w.im| < Real.pi * c.re) : sinh (w * c⁻¹) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (sinh_eq_zero_iff_exists_int _).mp h
  have hc0 : c ≠ 0 := mod_b_ne_zero_of_pos hcre
  have hw_eq : w = (k : ℂ) * (Real.pi * I * c) := by
    apply mul_right_cancel₀ (inv_ne_zero hc0)
    calc w * c⁻¹ = (k : ℂ) * (Real.pi * I) := hk
      _ = (k : ℂ) * (Real.pi * I * c) * c⁻¹ := by
        rw [mul_assoc, mul_assoc (Real.pi * I), mul_inv_cancel₀ hc0, mul_one]
  have him : w.im = (k : ℝ) * (Real.pi * c.re) := by
    rw [hw_eq, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
    rw [show (Real.pi : ℂ) * I * c = ((Real.pi : ℂ) * c) * I by ring,
      Complex.mul_I_im, Complex.re_ofReal_mul]
  rcases eq_or_ne k 0 with rfl | hk0
  · apply hw0; simpa using hw_eq
  · have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hge : Real.pi * c.re ≤ |w.im| := by
      rw [him, abs_mul, abs_of_pos (mul_pos Real.pi_pos hcre)]
      exact le_mul_of_one_le_left (mul_pos Real.pi_pos hcre).le hk_ge
    linarith

theorem modEta_im_eq {b : ℂ} : (modEta b).im = (b.re + (b⁻¹).re) / 2 := by
  rw [modEta_def, show I * (b + b⁻¹) / 2 = ((1 / 2 : ℝ) : ℂ) * ((b + b⁻¹) * I) by
      push_cast; ring,
    Complex.im_ofReal_mul, Complex.mul_I_im, Complex.add_re]
  ring

private lemma denom_integrand_ne_zero {b w : ℂ} (hbre : 0 < b.re) (hw0 : w.im ≠ 0)
    (hwb : |w.im| < Real.pi * (b⁻¹).re) (hwbi : |w.im| < Real.pi * b.re) :
    w ≠ 0 ∧ sinh (w * b) ≠ 0 ∧ sinh (w / b) ≠ 0 := by
  have hwne : w ≠ 0 := fun h => hw0 (by simp [h])
  have h1 : sinh (w * b) ≠ 0 := sinh_mul_ne_zero_of_im_strip hbre hw0 hwb
  have h2 : sinh (w / b) ≠ 0 := by
    rw [div_eq_mul_inv]
    exact sinh_inv_ne_zero_of_im_lt hbre hwne hwbi
  exact ⟨hwne, h1, h2⟩

theorem differentiable_sinh_C : Differentiable ℂ sinh := by
  have hs : sinh = fun z : ℂ => (exp z - exp (-z)) / 2 := by
    ext z
    apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
    rw [Complex.two_sinh, mul_div_cancel₀ _ two_ne_zero]
  rw [hs]
  exact (Complex.differentiable_exp.sub
    (Complex.differentiable_exp.comp differentiable_neg)).div_const 2

private lemma differentiable_denom_integrand (b : ℂ) :
    Differentiable ℂ (fun u : ℂ => u * sinh (u * b) * sinh (u / b)) :=
  (differentiable_id.mul (differentiable_sinh_C.comp (differentiable_id.mul_const b))).mul
    (differentiable_sinh_C.comp (differentiable_id.div_const b))

theorem faddeevDilogIntegrand_differentiableOn {b x : ℂ} (hbre : 0 < b.re) :
    DifferentiableOn ℂ (faddeevDilogIntegrand b x)
      {w : ℂ | 0 < w.im ∧ w.im < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)} := by
  intro w hw
  have hw0 : w.im ≠ 0 := hw.1.ne'
  have hwb : |w.im| < Real.pi * (b⁻¹).re := by
    rw [abs_of_pos hw.1]; exact lt_of_lt_of_le hw.2 (min_le_right _ _)
  have hwbi : |w.im| < Real.pi * b.re := by
    rw [abs_of_pos hw.1]; exact lt_of_lt_of_le hw.2 (min_le_left _ _)
  obtain ⟨hne, hb1, hb2⟩ := denom_integrand_ne_zero hbre hw0 hwb hwbi
  have hden : w * sinh (w * b) * sinh (w / b) ≠ 0 := mul_ne_zero (mul_ne_zero hne hb1) hb2
  have hfun : faddeevDilogIntegrand b x =
      fun u => exp (-2 * I * x * u) / (u * sinh (u * b) * sinh (u / b)) := rfl
  rw [hfun]
  have hnum : DifferentiableAt ℂ (fun u => exp (-2 * I * x * u)) w :=
    (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)) w
  exact (hnum.div ((differentiable_denom_integrand b) w) hden).differentiableWithinAt

theorem tendsto_exp_neg_mul_nat {α : ℝ} (hα : 0 < α) (C : ℝ) :
    Tendsto (fun n : ℕ => C * Real.exp (-α * (n : ℝ))) atTop (𝓝 0) := by
  have hbot : Tendsto (fun n : ℕ => -α * (n : ℝ)) atTop atBot := by
    rw [Filter.tendsto_atTop_atBot]
    intro b
    refine ⟨Nat.ceil (max 0 (-b / α)), fun n hn => ?_⟩
    have hn' : max 0 (-b / α) ≤ (n : ℝ) := (Nat.ceil_le).mp hn
    have h1 : -b / α ≤ (n : ℝ) := le_trans (le_max_right _ _) hn'
    have h2 : -b ≤ α * (n : ℝ) := (div_le_iff₀' hα).mp h1
    linarith
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hbot)

theorem exists_exp_bound_faddeevDilogIntegrand {b x₀ : ℂ} (hbre : 0 < b.re)
    {y₁ y₂ : ℝ} (hy1 : 0 < y₁) (hy12 : y₁ ≤ y₂)
    (hy2 : y₂ < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    {δ : ℝ} (hδ : 0 < δ) (hx₀ : |x₀.im| + δ < (modEta b).im) :
    ∃ (C α : ℝ), 0 < C ∧ 0 < α ∧ ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Set.Icc y₁ y₂, ∀ t : ℝ,
      ‖faddeevDilogIntegrand b x ((t : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-α * |t|) := by
  have hbrei : 0 < (b⁻¹).re := inv_re_pos_of_pos hbre
  set M : ℝ := max |y₁| |y₂|
  set T : ℝ := max 1 (max ((M * |b.im| + 1) / b.re) ((M * |(b⁻¹).im| + 1) / (b⁻¹).re))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTb : (M * |b.im| + 1) / b.re ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hTbi : (M * |(b⁻¹).im| + 1) / (b⁻¹).re ≤ T :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  set α : ℝ := 2 * ((modEta b).im - (|x₀.im| + δ))
  have hα : 0 < α := by dsimp only [α]; linarith
  have hα_eq : α = (b.re + (b⁻¹).re) - 2 * (|x₀.im| + δ) := by
    dsimp only [α]; rw [modEta_im_eq]; ring
  set X_im : ℝ := |x₀.im| + δ
  set X_re : ℝ := |x₀.re| + δ
  have hbox_tail : ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Set.Icc y₁ y₂, ∀ t : ℝ, T ≤ |t| →
      ‖faddeevDilogIntegrand b x ((t : ℂ) + (y : ℂ) * I)‖ ≤
        (16 * Real.exp (M * |b.im| + M * |(b⁻¹).im| + 2 * X_re * M)) * Real.exp (-α * |t|) := by
    intro x hx y hy t ht
    have hxim : |x.im| ≤ X_im := im_le_of_mem_ball hx
    have hxre : |x.re| ≤ X_re := re_le_of_mem_ball hx
    have hyM : |y| ≤ M := abs_le.mpr
      ⟨by linarith [hy.1, le_max_left |y₁| |y₂|, neg_abs_le y₁],
       by linarith [hy.2, le_max_right |y₁| |y₂|, le_abs_self y₂]⟩
    set w : ℂ := (t : ℂ) + (y : ℂ) * I
    have hw_norm : 1 ≤ ‖w‖ := by
      have hre : |t| ≤ ‖w‖ := by simpa [w] using Complex.abs_re_le_norm w
      linarith
    have hb_ge := norm_sinh_mul_tail_ge hbre (t := t) (y := y) hyM (le_trans hTb ht)
    have hbi_ge := norm_sinh_mul_tail_ge hbrei (t := t) (y := y) hyM (le_trans hTbi ht)
    have hnum : ‖exp (-2 * I * x * w)‖ ≤ Real.exp (2 * X_im * |t| + 2 * X_re * M) := by
      rw [norm_exp_neg_two_I_mul]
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
    have hden_pos1 : 0 < (1 / 4 : ℝ) * Real.exp (-M * |b.im|) * Real.exp (|t| * b.re) := by
      positivity
    have hden_pos2 : 0 < (1 / 4 : ℝ) * Real.exp (-M * |(b⁻¹).im|) * Real.exp (|t| * (b⁻¹).re) := by
      positivity
    have hden_ge : (1 / 16 : ℝ) * Real.exp (-M * |b.im| - M * |(b⁻¹).im|) *
        Real.exp (|t| * (b.re + (b⁻¹).re)) ≤ ‖w * sinh (w * b) * sinh (w / b)‖ := by
      rw [norm_mul, norm_mul, div_eq_mul_inv]
      calc (1 / 16 : ℝ) * Real.exp (-M * |b.im| - M * |(b⁻¹).im|) *
            Real.exp (|t| * (b.re + (b⁻¹).re))
          = 1 * ((1 / 4 : ℝ) * Real.exp (-M * |b.im|) * Real.exp (|t| * b.re)) *
              ((1 / 4 : ℝ) * Real.exp (-M * |(b⁻¹).im|) * Real.exp (|t| * (b⁻¹).re)) := by
            rw [show -M * |b.im| - M * |(b⁻¹).im| = (-M * |b.im|) + (-M * |(b⁻¹).im|) by ring,
              show |t| * (b.re + (b⁻¹).re) = |t| * b.re + |t| * (b⁻¹).re by ring,
              Real.exp_add, Real.exp_add]; ring
        _ ≤ ‖w‖ * ‖sinh (w * b)‖ * ‖sinh (w * b⁻¹)‖ :=
            mul_le_mul (mul_le_mul hw_norm hb_ge hden_pos1.le (by positivity))
              hbi_ge hden_pos2.le (by positivity)
    rw [faddeevDilogIntegrand_def, norm_div]
    calc ‖exp (-2 * I * x * w)‖ / ‖w * sinh (w * b) * sinh (w / b)‖
        ≤ Real.exp (2 * X_im * |t| + 2 * X_re * M) /
            ((1 / 16 : ℝ) * Real.exp (-M * |b.im| - M * |(b⁻¹).im|) *
              Real.exp (|t| * (b.re + (b⁻¹).re))) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      _ = (16 * Real.exp (M * |b.im| + M * |(b⁻¹).im| + 2 * X_re * M)) * Real.exp (-α * |t|) := by
          rw [div_eq_mul_inv, mul_inv, mul_inv, ← Real.exp_neg, ← Real.exp_neg]
          have h16 : (1 / 16 : ℝ)⁻¹ = 16 := by norm_num
          rw [h16]
          calc Real.exp (2 * X_im * |t| + 2 * X_re * M) *
                (16 * Real.exp (-(-M * |b.im| - M * |(b⁻¹).im|)) *
                  Real.exp (-(|t| * (b.re + (b⁻¹).re))))
              = 16 * (Real.exp (2 * X_im * |t| + 2 * X_re * M) *
                  (Real.exp (M * |b.im| + M * |(b⁻¹).im|) *
                    Real.exp (-(|t| * (b.re + (b⁻¹).re))))) := by
                ring_nf
            _ = 16 * Real.exp ((M * |b.im| + M * |(b⁻¹).im| + 2 * X_re * M) + (-α * |t|)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 2; rw [hα_eq]; ring
            _ = (16 * Real.exp (M * |b.im| + M * |(b⁻¹).im| + 2 * X_re * M)) *
                  Real.exp (-α * |t|) := by
                rw [Real.exp_add]; ring
  set K : Set ℂ := Set.Icc (-T) T ×ℂ Set.Icc y₁ y₂
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0 : ℂ) + (y₁ : ℂ) * I,
    ⟨by simp [show (-T : ℝ) ≤ 0 by linarith, show (0 : ℝ) ≤ T by linarith],
     by simp [hy12]⟩⟩
  have hden_cont : ContinuousOn (fun w : ℂ => ‖w * sinh (w * b) * sinh (w / b)‖⁻¹) K := by
    refine ContinuousOn.inv₀
      ((differentiable_denom_integrand b).continuous.norm.continuousOn) ?_
    intro w hw
    rw [Complex.mem_reProdIm] at hw
    have hwim0 : w.im ≠ 0 := by linarith [hw.2.1]
    have hwb : |w.im| < Real.pi * (b⁻¹).re := by
      rw [abs_of_pos (lt_of_lt_of_le hy1 hw.2.1)]
      exact lt_of_le_of_lt hw.2.2 (lt_of_lt_of_le hy2 (min_le_right _ _))
    have hwbi : |w.im| < Real.pi * b.re := by
      rw [abs_of_pos (lt_of_lt_of_le hy1 hw.2.1)]
      exact lt_of_le_of_lt hw.2.2 (lt_of_lt_of_le hy2 (min_le_left _ _))
    obtain ⟨hne, hb1, hb2⟩ := denom_integrand_ne_zero hbre hwim0 hwb hwbi
    exact norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hne hb1) hb2)
  obtain ⟨w₀, _, hw₀_max⟩ := hK_compact.exists_isMaxOn hK_ne hden_cont
  set M_den : ℝ := ‖w₀ * sinh (w₀ * b) * sinh (w₀ / b)‖⁻¹
  set C_mid : ℝ := M_den * Real.exp (2 * X_im * T + 2 * X_re * M + α * T)
  set C_tail : ℝ := 16 * Real.exp (M * |b.im| + M * |(b⁻¹).im| + 2 * X_re * M)
  have hC_pos : 0 < max C_tail C_mid :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < C_tail) (le_max_left _ _)
  refine ⟨max C_tail C_mid, α, hC_pos, hα, fun x hx y hy t => ?_⟩
  rcases le_or_gt T |t| with ht | ht
  · exact (hbox_tail x hx y hy t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hxim : |x.im| ≤ X_im := im_le_of_mem_ball hx
    have hxre : |x.re| ≤ X_re := re_le_of_mem_ball hx
    have hyM : |y| ≤ M := abs_le.mpr
      ⟨by linarith [hy.1, le_max_left |y₁| |y₂|, neg_abs_le y₁],
       by linarith [hy.2, le_max_right |y₁| |y₂|, le_abs_self y₂]⟩
    set w : ℂ := (t : ℂ) + (y : ℂ) * I
    have hwK : w ∈ K := by
      rw [Complex.mem_reProdIm]
      exact ⟨by simpa [w] using abs_le.mp ht.le, by simpa [w] using hy⟩
    have hden_inv : ‖w * sinh (w * b) * sinh (w / b)‖⁻¹ ≤ M_den := hw₀_max hwK
    have hnum_mid : ‖exp (-2 * I * x * w)‖ ≤
        Real.exp (2 * X_im * T + 2 * X_re * M + α * T) * Real.exp (-α * |t|) := by
      rw [norm_exp_neg_two_I_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : 2 * x.im * t ≤ 2 * X_im * T := by
        calc 2 * x.im * t ≤ |2 * x.im * t| := le_abs_self _
          _ = 2 * |x.im| * |t| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * X_im * T :=
            mul_le_mul (by gcongr) ht.le (abs_nonneg _) (by positivity)
      have h2 : 2 * x.re * y ≤ 2 * X_re * M := by
        calc 2 * x.re * y ≤ |2 * x.re * y| := le_abs_self _
          _ = 2 * |x.re| * |y| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * X_re * M := by gcongr
      nlinarith [ht.le, hα]
    rw [faddeevDilogIntegrand_def, norm_div, div_eq_mul_inv]
    calc ‖exp (-2 * I * x * w)‖ * ‖w * sinh (w * b) * sinh (w / b)‖⁻¹
        ≤ (Real.exp (2 * X_im * T + 2 * X_re * M + α * T) * Real.exp (-α * |t|)) * M_den :=
          mul_le_mul hnum_mid hden_inv (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = C_mid * Real.exp (-α * |t|) := by simp only [C_mid]; ring
      _ ≤ max C_tail C_mid * Real.exp (-α * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem faddeevDilogIntegrand_integrable {b x : ℂ} (hbre : 0 < b.re)
    (hx : |x.im| < (modEta b).im) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    Integrable (fun t : ℝ => faddeevDilogIntegrand b x ((t : ℂ) + (ε : ℂ) * I)) := by
  set δ : ℝ := ((modEta b).im - |x.im|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hx' : |x.im| + δ < (modEta b).im := by dsimp only [δ]; linarith
  obtain ⟨C, α, hC, hα, hbound⟩ :=
    exists_exp_bound_faddeevDilogIntegrand hbre hε0 le_rfl hε1 hδ hx'
  have hcont : Continuous fun t : ℝ => faddeevDilogIntegrand b x ((t : ℂ) + (ε : ℂ) * I) := by
    have hs : ∀ t : ℝ, (t : ℂ) + (ε : ℂ) * I ∈
        {w : ℂ | 0 < w.im ∧ w.im < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)} := fun t =>
      ⟨by simpa using hε0, by simpa using hε1⟩
    exact (faddeevDilogIntegrand_differentiableOn hbre).continuousOn.comp_continuous
      (by fun_prop) hs
  refine ((integrable_exp_neg_abs hα).const_mul C).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  simpa [Real.norm_of_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)] using
    hbound x (Metric.mem_ball_self hδ) ε (Set.left_mem_Icc.mpr le_rfl) t

/-- Contour independence in $\varepsilon \in (0, \pi \min(\mathrm{Re}(b), \mathrm{Re}(b^{-1})))$
for `faddeevDilogExponent` on the analyticity strip $|\mathrm{Im}(x)| < \mathrm{Im}(\eta)$. -/
theorem faddeevDilogExponent_eq_of_mem {b x : ℂ} (hbre : 0 < b.re)
    (hx : |x.im| < (modEta b).im) {ε₁ ε₂ : ℝ}
    (hε10 : 0 < ε₁) (hε11 : ε₁ < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    (hε20 : 0 < ε₂) (hε21 : ε₂ < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    faddeevDilogExponent b x ε₁ = faddeevDilogExponent b x ε₂ := by
  suffices hmono : ∀ {a d : ℝ}, 0 < a → a ≤ d → d < min (Real.pi * b.re) (Real.pi * (b⁻¹).re) →
      faddeevDilogExponent b x a = faddeevDilogExponent b x d by
    rcases le_total ε₁ ε₂ with h | h
    · exact hmono hε10 h hε21
    · exact (hmono hε20 h hε11).symm
  intro a d ha had hd
  set δ : ℝ := ((modEta b).im - |x.im|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hx' : |x.im| + δ < (modEta b).im := by dsimp only [δ]; linarith
  obtain ⟨C, α, _, hα, hbound⟩ := exists_exp_bound_faddeevDilogIntegrand hbre ha had hd hδ hx'
  have hint1 := faddeevDilogIntegrand_integrable hbre hx ha (lt_of_le_of_lt had hd)
  have hint2 := faddeevDilogIntegrand_integrable hbre hx (lt_of_lt_of_le ha had) hd
  have hneg : Tendsto (fun R : ℕ => -(R : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have h1 := intervalIntegral_tendsto_integral hint1 hneg tendsto_natCast_atTop_atTop
  have h2 := intervalIntegral_tendsto_integral hint2 hneg tendsto_natCast_atTop_atTop
  have hzero : ∀ R : ℕ, (((∫ t : ℝ in (-(R : ℝ))..(R : ℝ),
      faddeevDilogIntegrand b x ((t : ℂ) + (a : ℂ) * I)) -
      ∫ t : ℝ in (-(R : ℝ))..(R : ℝ),
      faddeevDilogIntegrand b x ((t : ℂ) + (d : ℂ) * I)) +
      I • ∫ y : ℝ in a..d, faddeevDilogIntegrand b x (((R : ℝ) : ℂ) + (y : ℂ) * I)) -
      I • ∫ y : ℝ in a..d, faddeevDilogIntegrand b x (((-(R : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) = 0 := by
    intro R
    have hrect :
        (((∫ t : ℝ in ((-(R : ℝ) : ℂ) + (a : ℂ) * I).re..(((R : ℝ) : ℂ) + (d : ℂ) * I).re,
            faddeevDilogIntegrand b x
              ((t : ℂ) + (((-(R : ℝ) : ℂ) + (a : ℂ) * I).im : ℂ) * I)) -
          ∫ t : ℝ in ((-(R : ℝ) : ℂ) + (a : ℂ) * I).re..(((R : ℝ) : ℂ) + (d : ℂ) * I).re,
            faddeevDilogIntegrand b x
              ((t : ℂ) + ((((R : ℝ) : ℂ) + (d : ℂ) * I).im : ℂ) * I)) +
          I • ∫ y : ℝ in ((-(R : ℝ) : ℂ) + (a : ℂ) * I).im..(((R : ℝ) : ℂ) + (d : ℂ) * I).im,
            faddeevDilogIntegrand b x
              (((((R : ℝ) : ℂ) + (d : ℂ) * I).re : ℂ) + (y : ℂ) * I)) -
          I • ∫ y : ℝ in ((-(R : ℝ) : ℂ) + (a : ℂ) * I).im..(((R : ℝ) : ℂ) + (d : ℂ) * I).im,
            faddeevDilogIntegrand b x
              ((((-(R : ℝ) : ℂ) + (a : ℂ) * I).re : ℂ) + (y : ℂ) * I) = 0 := by
      refine Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (faddeevDilogIntegrand b x)
        ((-(R : ℝ) : ℂ) + (a : ℂ) * I) (((R : ℝ) : ℂ) + (d : ℂ) * I) ?_
      refine (faddeevDilogIntegrand_differentiableOn hbre).mono fun w hw => ?_
      rw [Complex.mem_reProdIm] at hw
      have hy : w.im ∈ Set.uIcc a d := by
        simpa [Complex.add_im, Complex.mul_im] using hw.2
      rw [Set.uIcc_of_le had] at hy
      exact ⟨lt_of_lt_of_le ha hy.1, lt_of_le_of_lt hy.2 hd⟩
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hrect
  have hv_tendsto : ∀ s : ℝ, |s| = 1 →
      Tendsto (fun R : ℕ => I • ∫ y : ℝ in a..d,
        faddeevDilogIntegrand b x ((((s * (R : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    intro s hs
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ R : ℕ,
        ‖I • ∫ y : ℝ in a..d,
            faddeevDilogIntegrand b x ((((s * (R : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          (C * |d - a|) * Real.exp (-α * (R : ℝ)) := by
      intro R
      rw [norm_smul, Complex.norm_I, one_mul]
      have hle : ‖∫ y : ℝ in a..d,
          faddeevDilogIntegrand b x ((((s * (R : ℝ)) : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          (C * Real.exp (-α * (R : ℝ))) * |d - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        have hy' : y ∈ Set.Icc a d := by
          have := Set.uIoc_subset_uIcc hy
          rwa [Set.uIcc_of_le had] at this
        have hsr : |s * (R : ℝ)| = (R : ℝ) := by
          rw [abs_mul, hs, one_mul, abs_of_nonneg (Nat.cast_nonneg R)]
        simpa [hsr] using hbound x (Metric.mem_ball_self hδ) y hy' (s * (R : ℝ))
      linarith
    exact squeeze_zero (fun _ => norm_nonneg _) hnorm (tendsto_exp_neg_mul_nat hα (C * |d - a|))
  have hvp : Tendsto (fun R : ℕ => I • ∫ y : ℝ in a..d,
      faddeevDilogIntegrand b x (((R : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hv_tendsto 1 (by simp)
  have hvm : Tendsto (fun R : ℕ => I • ∫ y : ℝ in a..d,
      faddeevDilogIntegrand b x (((-(R : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hv_tendsto (-1) (by simp)
  have hlim := ((h1.sub h2).add hvp).sub hvm
  have heq0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun R => (hzero R).symm)
  simp only [add_zero, sub_zero] at heq0
  have heq : ∫ t : ℝ, faddeevDilogIntegrand b x ((t : ℂ) + (a : ℂ) * I) =
      ∫ t : ℝ, faddeevDilogIntegrand b x ((t : ℂ) + (d : ℂ) * I) := sub_eq_zero.mp heq0
  rw [faddeevDilogExponent_def, faddeevDilogExponent_def, heq]

/-- Contour independence in $\varepsilon$ for `faddeevDilogIntegral`. -/
theorem faddeevDilogIntegral_eq_of_mem {b x : ℂ} (hbre : 0 < b.re)
    (hx : |x.im| < (modEta b).im) {ε₁ ε₂ : ℝ}
    (hε10 : 0 < ε₁) (hε11 : ε₁ < min (Real.pi * b.re) (Real.pi * (b⁻¹).re))
    (hε20 : 0 < ε₂) (hε21 : ε₂ < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    faddeevDilogIntegral b x ε₁ = faddeevDilogIntegral b x ε₂ := by
  rw [faddeevDilogIntegral_def, faddeevDilogIntegral_def,
    faddeevDilogExponent_eq_of_mem hbre hx hε10 hε11 hε20 hε21]

/-- Holomorphicity of `faddeevDilogExponent` on the analyticity strip $|\mathrm{Im}(x)| <
\mathrm{Im}(\eta)$ (Section 6.4, eq. 6.18). -/
theorem faddeevDilogExponent_hasDerivAt {b x₀ : ℂ} (hbre : 0 < b.re)
    (hx₀ : |x₀.im| < (modEta b).im) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    HasDerivAt (fun x => faddeevDilogExponent b x ε)
      ((1 / 4 : ℂ) * ∫ t : ℝ, (-2 * I * ((t : ℂ) + (ε : ℂ) * I)) *
        faddeevDilogIntegrand b x₀ ((t : ℂ) + (ε : ℂ) * I)) x₀ := by
  set δ : ℝ := ((modEta b).im - |x₀.im|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hx' : |x₀.im| + δ < (modEta b).im := by dsimp only [δ]; linarith
  obtain ⟨C, α, hC, hα, hbound⟩ :=
    exists_exp_bound_faddeevDilogIntegrand hbre hε0 le_rfl hε1 hδ hx'
  have hball : Metric.ball x₀ δ ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hδ
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun t : ℝ => faddeevDilogIntegrand b x ((t : ℂ) + (ε : ℂ) * I)) := by
    refine Eventually.of_forall fun x => ?_
    have hs : ∀ t : ℝ, (t : ℂ) + (ε : ℂ) * I ∈
        {w : ℂ | 0 < w.im ∧ w.im < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)} := fun t =>
      ⟨by simpa using hε0, by simpa using hε1⟩
    exact ((faddeevDilogIntegrand_differentiableOn hbre).continuousOn.comp_continuous
      (by fun_prop) hs).aestronglyMeasurable
  have hF_int : Integrable (fun t : ℝ => faddeevDilogIntegrand b x₀ ((t : ℂ) + (ε : ℂ) * I)) :=
    faddeevDilogIntegrand_integrable hbre hx₀ hε0 hε1
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => (-2 * I * ((t : ℂ) + (ε : ℂ) * I)) *
        faddeevDilogIntegrand b x₀ ((t : ℂ) + (ε : ℂ) * I)) := by
    have hcont : Continuous fun t : ℝ => faddeevDilogIntegrand b x₀ ((t : ℂ) + (ε : ℂ) * I) := by
      have hs : ∀ t : ℝ, (t : ℂ) + (ε : ℂ) * I ∈
          {w : ℂ | 0 < w.im ∧ w.im < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)} := fun t =>
        ⟨by simpa using hε0, by simpa using hε1⟩
      exact (faddeevDilogIntegrand_differentiableOn hbre).continuousOn.comp_continuous
        (by fun_prop) hs
    exact (Continuous.mul (by fun_prop) hcont).aestronglyMeasurable
  set β : ℝ := α / 2
  have hβ : 0 < β := by positivity
  have hlin_exp : ∀ t : ℝ, |t| ≤ (1 / β) * Real.exp (β * |t|) := fun t => by
    have h1 := Real.add_one_le_exp (β * |t|)
    have h2 : β * |t| ≤ Real.exp (β * |t|) := by linarith
    calc |t| = (1 / β) * (β * |t|) := by field_simp [hβ.ne']
      _ ≤ (1 / β) * Real.exp (β * |t|) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h_bound : ∀ᵐ t : ℝ ∂volume, ∀ x ∈ Metric.ball x₀ δ,
      ‖(-2 * I * ((t : ℂ) + (ε : ℂ) * I)) *
        faddeevDilogIntegrand b x ((t : ℂ) + (ε : ℂ) * I)‖ ≤
        (2 * C * ((1 / β) + ε)) * Real.exp (-β * |t|) := by
    filter_upwards with t
    intro x hx
    have h1 := hbound x hx ε (Set.left_mem_Icc.mpr le_rfl) t
    have hw : ‖-2 * I * ((t : ℂ) + (ε : ℂ) * I)‖ ≤ 2 * (|t| + ε) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_two, Complex.norm_I, mul_one]
      have htri : ‖(t : ℂ) + (ε : ℂ) * I‖ ≤ |t| + ε := by
        calc ‖(t : ℂ) + (ε : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(ε : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + ε := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
      linarith
    have hlin : |t| + ε ≤ ((1 / β) + ε) * Real.exp (β * |t|) := by
      have he1 : 1 ≤ Real.exp (β * |t|) := Real.one_le_exp (mul_nonneg hβ.le (abs_nonneg t))
      calc |t| + ε ≤ (1 / β) * Real.exp (β * |t|) + ε * Real.exp (β * |t|) :=
            add_le_add (hlin_exp t) (le_mul_of_one_le_right hε0.le he1)
        _ = ((1 / β) + ε) * Real.exp (β * |t|) := by ring
    have hexp_prod : Real.exp (β * |t|) * Real.exp (-α * |t|) = Real.exp (-β * |t|) := by
      rw [← Real.exp_add]; congr 1; dsimp only [β]; ring
    rw [norm_mul]
    calc ‖-2 * I * ((t : ℂ) + (ε : ℂ) * I)‖ *
          ‖faddeevDilogIntegrand b x ((t : ℂ) + (ε : ℂ) * I)‖
        ≤ (2 * (|t| + ε)) * (C * Real.exp (-α * |t|)) :=
          mul_le_mul hw h1 (norm_nonneg _) (by positivity)
      _ ≤ (2 * (((1 / β) + ε) * Real.exp (β * |t|))) * (C * Real.exp (-α * |t|)) := by
          gcongr
      _ = (2 * C * ((1 / β) + ε)) * Real.exp (-β * |t|) := by
          rw [show (2 * (((1 / β) + ε) * Real.exp (β * |t|))) * (C * Real.exp (-α * |t|)) =
              (2 * C * ((1 / β) + ε)) * (Real.exp (β * |t|) * Real.exp (-α * |t|)) by ring,
            hexp_prod]
  have hdiff : ∀ᵐ t : ℝ ∂volume, ∀ x ∈ Metric.ball x₀ δ,
      HasDerivAt (fun x => faddeevDilogIntegrand b x ((t : ℂ) + (ε : ℂ) * I))
        ((-2 * I * ((t : ℂ) + (ε : ℂ) * I)) *
          faddeevDilogIntegrand b x ((t : ℂ) + (ε : ℂ) * I)) x := by
    filter_upwards with t
    intro x _
    set w : ℂ := (t : ℂ) + (ε : ℂ) * I
    have h1 : HasDerivAt (fun x : ℂ => -2 * I * x * w) (-2 * I * w) x := by
      simpa using ((hasDerivAt_id x).const_mul (-2 * I)).mul_const w
    have h2 : HasDerivAt (fun x : ℂ => exp (-2 * I * x * w))
        (exp (-2 * I * x * w) * (-2 * I * w)) x := h1.cexp
    simpa [faddeevDilogIntegrand_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      h2.div_const (w * sinh (w * b) * sinh (w / b))
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int
    hF'_meas h_bound ((integrable_exp_neg_abs hβ).const_mul (2 * C * ((1 / β) + ε))) hdiff).2
  simpa [faddeevDilogExponent_def] using hint_deriv.const_mul (1 / 4 : ℂ)

theorem faddeevDilogExponent_differentiableOn {b : ℂ} (hbre : 0 < b.re) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    DifferentiableOn ℂ (fun x => faddeevDilogExponent b x ε) {x : ℂ | |x.im| < (modEta b).im} :=
  fun _ hx =>
    (faddeevDilogExponent_hasDerivAt hbre hx hε0 hε1).differentiableAt.differentiableWithinAt

theorem faddeevDilogIntegral_differentiableOn {b : ℂ} (hbre : 0 < b.re) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) :
    DifferentiableOn ℂ (fun x => faddeevDilogIntegral b x ε) {x : ℂ | |x.im| < (modEta b).im} :=
  fun _ hx =>
    (faddeevDilogExponent_hasDerivAt hbre hx hε0 hε1).cexp.differentiableAt.differentiableWithinAt

theorem faddeevDilogIntegral_tendsto_neg_nat {b c : ℂ} (hbre : 0 < b.re) (hcre : 0 < c.re)
    (hc : c = b ∨ c = b⁻¹) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < min (Real.pi * b.re) (Real.pi * (b⁻¹).re)) (s : ℝ)
    (hs : |s| ≤ 1 / 2) :
    Tendsto (fun n : ℕ => faddeevDilogIntegral b (-(n : ℂ) + (s : ℂ) * I * c) ε) atTop (𝓝 1) := by
  have him_lt : |(s * c.re)| < (modEta b).im := by
    rw [modEta_im_eq, abs_mul]
    have h1 : |s| * |c.re| ≤ (1 / 2) * c.re := by
      rw [abs_of_pos hcre]; exact mul_le_mul_of_nonneg_right hs hcre.le
    rcases hc with rfl | rfl
    · have hbrei := inv_re_pos_of_pos hbre; linarith
    · linarith
  have hshift_im : ∀ n : ℕ, (-(n : ℂ) + (s : ℂ) * I * c).im = s * c.re := fun n => by
    simp [Complex.mul_im]
  set δ : ℝ := ((modEta b).im - |s * c.re|) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hx' : |(s * c.re)| + δ < (modEta b).im := by dsimp only [δ]; linarith
  obtain ⟨C, α, _, hα, hbound⟩ := exists_exp_bound_faddeevDilogIntegrand hbre
    (x₀ := (s : ℂ) * I * c) hε0 le_rfl hε1 hδ (by simpa [Complex.mul_im] using hx')
  have hbound_n : ∀ n : ℕ, ∀ t : ℝ,
      ‖faddeevDilogIntegrand b (-(n : ℂ) + (s : ℂ) * I * c) ((t : ℂ) + (ε : ℂ) * I)‖ ≤
        Real.exp (-2 * (n : ℝ) * ε) * (C * Real.exp (-α * |t|)) := by
    intro n t
    have hsplit : exp (-2 * I * (-(n : ℂ) + (s : ℂ) * I * c) * ((t : ℂ) + (ε : ℂ) * I)) =
        exp (2 * I * (n : ℂ) * ((t : ℂ) + (ε : ℂ) * I)) *
          exp (-2 * I * ((s : ℂ) * I * c) * ((t : ℂ) + (ε : ℂ) * I)) := by
      rw [← exp_add]; congr 1; ring
    have hn_norm : ‖exp (2 * I * (n : ℂ) * ((t : ℂ) + (ε : ℂ) * I))‖ =
        Real.exp (-2 * (n : ℝ) * ε) := by
      rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
    rw [faddeevDilogIntegrand_def, hsplit, mul_div_assoc, norm_mul, hn_norm]
    have h0 := hbound ((s : ℂ) * I * c) (Metric.mem_ball_self hδ) ε
      (Set.left_mem_Icc.mpr le_rfl) t
    rw [faddeevDilogIntegrand_def] at h0
    exact mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
  have hint_exp : Integrable (fun t : ℝ => C * Real.exp (-α * |t|)) :=
    (integrable_exp_neg_abs hα).const_mul C
  have hexp_tendsto : Tendsto (fun n : ℕ => faddeevDilogExponent b
      (-(n : ℂ) + (s : ℂ) * I * c) ε) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ n : ℕ, ‖faddeevDilogExponent b (-(n : ℂ) + (s : ℂ) * I * c) ε‖ ≤
        ((1 / 4 : ℝ) * ∫ t : ℝ, C * Real.exp (-α * |t|)) * Real.exp (-2 * (n : ℝ) * ε) := by
      intro n
      rw [faddeevDilogExponent_def, norm_mul]
      have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [h14]
      have hint_n : Integrable (fun t : ℝ =>
          faddeevDilogIntegrand b (-(n : ℂ) + (s : ℂ) * I * c) ((t : ℂ) + (ε : ℂ) * I)) :=
        faddeevDilogIntegrand_integrable hbre (by simpa [hshift_im] using him_lt) hε0 hε1
      calc (1 / 4 : ℝ) * ‖∫ t : ℝ, faddeevDilogIntegrand b (-(n : ℂ) + (s : ℂ) * I * c)
            ((t : ℂ) + (ε : ℂ) * I)‖
          ≤ (1 / 4 : ℝ) * ∫ t : ℝ, ‖faddeevDilogIntegrand b (-(n : ℂ) + (s : ℂ) * I * c)
              ((t : ℂ) + (ε : ℂ) * I)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ ≤ (1 / 4 : ℝ) * ∫ t : ℝ, Real.exp (-2 * (n : ℝ) * ε) * (C * Real.exp (-α * |t|)) :=
            mul_le_mul_of_nonneg_left
              (integral_mono hint_n.norm (hint_exp.const_mul _) (hbound_n n)) (by positivity)
        _ = ((1 / 4 : ℝ) * ∫ t : ℝ, C * Real.exp (-α * |t|)) * Real.exp (-2 * (n : ℝ) * ε) := by
            rw [integral_const_mul]; ring
    have ht : Tendsto (fun n : ℕ =>
        ((1 / 4 : ℝ) * ∫ t : ℝ, C * Real.exp (-α * |t|)) * Real.exp (-(2 * ε) * (n : ℝ)))
        atTop (𝓝 0) :=
      tendsto_exp_neg_mul_nat (by linarith) ((1 / 4 : ℝ) * ∫ t : ℝ, C * Real.exp (-α * |t|))
    exact squeeze_zero (fun _ => norm_nonneg _) hle (ht.congr fun n => by congr 2; ring)
  exact ((Complex.continuous_exp.continuousAt.tendsto.comp hexp_tendsto).congr
    fun _ => rfl).trans (by rw [Complex.exp_zero])

end FaddeevIntegral

end Papers.arxiv_2508_12537
