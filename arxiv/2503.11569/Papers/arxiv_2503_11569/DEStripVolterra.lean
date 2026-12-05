module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11569.DEStripBounds
public import Papers.arxiv_2503_11569.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double-Exponential Riemann Surface Volterra and Fredholm Operators

This module develops the strip endpoint-`rpow` decay bound, the complex Volterra integral
`stripVolterraIntegral` on the two-point strip compactification `StripClosure d` (via Cauchy
rectangle contour identities, horizontal/tail estimates, continuity, holomorphicity, real-axis
compatibility, and uniform equicontinuity), and the continuous linear Volterra and Fredholm
operators `volterraStripCLM` and `fredholmStripCLM` on `StripHCSpace d` together with their
compatibility with `volterraOpIcc` and `fredholmOpIcc` under `restrictDEIccCLM`.

## Main definitions and results

* `exists_norm_mul_deComplexDeriv_le_of_strip_endpoint_rpow`: strip endpoint-`rpow` decay.
* `stripVolterraIntegral`, `stripVolterraIntegral_pt_sub_pt`, `stripVolterraIntegral_right_sub_pt`,
  `exists_stripVolterraIntegral_endpoint_bound`, `exists_norm_stripVolterraIntegral_le`,
  `continuous_stripVolterraIntegral`, `hasDerivAt_stripVolterraIntegral`,
  `isMemStripHC_stripVolterraIntegral`, `stripVolterraIntegral_deRealEmbed_eq`,
  `exists_delta_stripVolterraIntegral_sub_lt`: Volterra integral on `StripClosure d`.
* `volterraStripCLM`, `restrictDEIccCLM_volterraStripCLM`, `fredholmStripCLM`,
  `restrictDEIccCLM_fredholmStripCLM`: strip CLMs and `[a, b]` restriction compatibility.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 6.2 (`\label{sec:regularity}`, lines 1321–1406): DE Riemann-surface Volterra and
  Fredholm operators, endpoint-Hölder preservation, and equicontinuity.
-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2503_11569

/-! ### 1. Strip Endpoint-`rpow` Decay Bound -/

/-- Weighted double-exponential pullback decay directly on `Quadrature.openStrip d` under
endpoint algebraic growth bounds (`a < b`, `0 < α`, `0 ≤ L`). -/
theorem exists_norm_mul_deComplexDeriv_le_of_strip_endpoint_rpow {d : ℝ} (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    ∃ C_d > 0, ∀ {a b α L : ℝ} {F : ℂ → ℂ}, a < b → 0 < α → 0 ≤ L →
      (∀ ζ ∈ Quadrature.openStrip d,
        ‖F ζ‖ ≤ L * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
          ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1)) →
      ∀ {ζ : ℂ}, ζ ∈ Quadrature.openStrip d →
        ‖F ζ * Sinc.deComplexDeriv a b ζ‖ ≤
          Real.pi * C_d ^ (2 * α) * L * (b - a) ^ (2 * α - 1) * Real.cosh ζ.re *
            Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|) := by
  classical
  obtain ⟨C_d, hCd, hbd⟩ := Sinc.exists_norm_mul_deComplexDeriv_le_of_endpoint_rpow hd0 hdπ
  refine ⟨C_d, hCd, fun {a b α L F} hab hα hL hF {ζ} hζ ↦ ?_⟩
  let f : ℂ → ℂ := fun z ↦ if z = Sinc.deTransform a b ζ then F ζ else 0
  have hf : ∀ z ∈ Sinc.deDomain a b d,
      ‖f z‖ ≤ L * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1) := fun z _ ↦ by
    dsimp [f]; split_ifs with hz
    · rw [hz]; exact hF ζ hζ
    · rw [norm_zero]; positivity
  simpa [f] using hbd hab hα hL hf hζ

/-! ### 2. Complex Volterra Integral on `StripClosure d` -/

private lemma abs_le_abs_sinh_v (u : ℝ) : |u| ≤ |Real.sinh u| := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ Real.sinh r - r) (Real.cosh x - 1) x := fun x ↦
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    simpa using (monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      fun x _ ↦ by rw [(hd x).deriv]; linarith [Real.one_le_cosh x])
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]; exact hpos u h
  · have := hpos (-u) (neg_nonneg.mpr h); rw [Real.sinh_neg] at this
    rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]; linarith

private lemma cosh_mul_exp_neg_sinh_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Real.cosh t * Real.exp (-c * |Real.sinh t|) ≤ (2 / c + 1) * Real.exp (-(c / 2) * |t|) := by
  have hcl : Real.cosh t ≤ |Real.sinh t| + 1 := by
    rw [← Real.cosh_abs, show Real.cosh |t| = Real.sinh |t| + Real.exp (-|t|) by
      rw [Real.cosh_eq, Real.sinh_eq]; ring, Real.abs_sinh]
    linarith [Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t] : -|t| ≤ 0)]
  set s : ℝ := |Real.sinh t|
  have hs_exp : s * Real.exp (-(c / 2) * s) ≤ 2 / c := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((c / 2) * s)] :
      (c / 2) * s ≤ Real.exp ((c / 2) * s)) (Real.exp_pos (-(c / 2) * s)).le
    rw [← Real.exp_add, show (c / 2) * s + -(c / 2) * s = 0 by ring, Real.exp_zero] at hmul
    rw [le_div_iff₀ hc]; linarith
  have hhalf1 : Real.exp (-(c / 2) * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (Real.sinh t)])
  have hdec : Real.exp (-(c / 2) * s) ≤ Real.exp (-(c / 2) * |t|) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_le_abs_sinh_v t])
  have hsplit : Real.exp (-c * s) = Real.exp (-(c / 2) * s) * Real.exp (-(c / 2) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.cosh t * Real.exp (-c * s)
      ≤ (s + 1) * Real.exp (-c * s) := mul_le_mul_of_nonneg_right hcl (Real.exp_pos _).le
    _ = (s * Real.exp (-(c / 2) * s) + Real.exp (-(c / 2) * s)) *
          Real.exp (-(c / 2) * s) := by rw [hsplit]; ring
    _ ≤ (2 / c + 1) * Real.exp (-(c / 2) * |t|) :=
        mul_le_mul (add_le_add hs_exp hhalf1) hdec (Real.exp_pos _).le (by positivity)

private lemma integrable_cosh_exp_neg_sinh_v {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable (fun t : ℝ ↦ Real.cosh t * Real.exp (-c * |Real.sinh t|)) := by
  have hint_dom : MeasureTheory.Integrable
      (fun t : ℝ ↦ (2 / c + 1) * Real.exp (-(c / 2) * |t|)) := by
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact (MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Iic (by positivity : 0 < c / 2) 0).const_mul (2 / c + 1))
      (fun x (hx : x ∈ Set.Iic (0 : ℝ)) ↦ by simp [abs_of_nonpos hx, mul_comm])
      measurableSet_Iic).union (MeasureTheory.IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos hc)) 0).const_mul (2 / c + 1))
        (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ by simp [abs_of_pos hx]) measurableSet_Ioi)
  refine hint_dom.mono' (by fun_prop : Continuous (fun t : ℝ ↦ Real.cosh t *
      Real.exp (-c * |Real.sinh t|))).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos t).le (Real.exp_pos _).le)]
  exact cosh_mul_exp_neg_sinh_le hc t

private lemma continuousOn_stripEval_closedStrip {d : ℝ} {F : StripClosure d → ℂ}
    (hF : Continuous F) : ContinuousOn (stripEval F) (Quadrature.closedStrip d) := by
  rw [continuousOn_iff_continuous_domRestrict, show (Quadrature.closedStrip d).domRestrict
    (stripEval F) = fun ζ ↦ F (.pt ζ) from funext fun ζ ↦ stripEval_pt F ζ]
  exact hF.comp (continuous_stripPt d)

private lemma differentiableOn_deComplexDeriv (a b : ℝ) {d : ℝ} (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    DifferentiableOn ℂ (Sinc.deComplexDeriv a b) (Quadrature.openStrip d) := by
  rw [show Sinc.deComplexDeriv a b = fun ζ : ℂ ↦ ((Real.pi * (b - a) : ℝ) : ℂ) *
      Complex.cosh ζ / (4 * Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ^ 2) from
    funext (Sinc.deComplexDeriv_def a b)]
  refine (differentiableOn_const _ |>.mul Complex.differentiable_cosh.differentiableOn).div
    (differentiableOn_const _ |>.mul ((Complex.differentiable_cosh.comp
      (differentiable_const _ |>.mul Complex.differentiable_sinh)).pow 2).differentiableOn)
    fun ζ hζ ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ
      (Quadrature.openStrip_subset_closedStrip d hζ)))

private lemma continuousOn_deComplexDeriv_closedStrip (a b : ℝ) {d : ℝ} (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    ContinuousOn (Sinc.deComplexDeriv a b) (Quadrature.closedStrip d) := by
  rw [show Sinc.deComplexDeriv a b = fun ζ : ℂ ↦ ((Real.pi * (b - a) : ℝ) : ℂ) *
      Complex.cosh ζ / (4 * Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ^ 2) from
    funext (Sinc.deComplexDeriv_def a b)]
  refine (continuousOn_const.mul Complex.continuous_cosh.continuousOn).div
    (continuousOn_const.mul ((Complex.continuous_cosh.comp
      (continuous_const.mul Complex.continuous_sinh)).pow 2).continuousOn)
    fun ζ hζ ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ hζ))

private lemma integrable_stripMulDeriv_horiz {a b d y : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G : StripClosure d → ℂ} (hG : Continuous G) (hy : |y| ≤ d) :
    MeasureTheory.Integrable (fun t : ℝ ↦
      stripEval G ((t : ℂ) + (y : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)) := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  have hmem : ∀ t : ℝ, (t : ℂ) + (y : ℂ) * Complex.I ∈ Quadrature.closedStrip d := fun t ↦ by
    simpa [Quadrature.mem_closedStrip_iff] using hy
  have hcont : Continuous (fun t : ℝ ↦ stripEval G ((t : ℂ) + (y : ℂ) * Complex.I) *
      Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)) :=
    ((continuousOn_stripEval_closedStrip hG).comp_continuous
      (Complex.continuous_ofReal.add continuous_const) hmem).mul
      ((continuousOn_deComplexDeriv_closedStrip a b hd0 hdπ).comp_continuous
        (Complex.continuous_ofReal.add continuous_const) hmem)
  refine ((integrable_norm_deComplexDeriv_horiz hab hd0 hdπ hy).const_mul (max M₀ 0)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, stripEval_of_mem _ (hmem t)]
  exact mul_le_mul_of_nonneg_right ((hM₀ _ trivial).trans (le_max_left M₀ 0)) (norm_nonneg _)

private lemma exists_stripMulDeriv_unif_bound {a b d M : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) (hM : 0 ≤ M) :
    ∃ B > 0,
      (∀ G : StripClosure d → ℂ, (∀ p, ‖G p‖ ≤ M) → ∀ ζ ∈ Quadrature.closedStrip d,
        ‖stripEval G ζ * Sinc.deComplexDeriv a b ζ‖ ≤
          B * (Real.cosh ζ.re * Real.exp (-(Real.pi * Real.cos d) * |Real.sinh ζ.re|))) ∧
      (∀ G : StripClosure d → ℂ, (∀ p, ‖G p‖ ≤ M) → ∀ ζ ∈ Quadrature.closedStrip d,
        ‖stripEval G ζ * Sinc.deComplexDeriv a b ζ‖ ≤
          B * (2 / (Real.pi * Real.cos d) + 1)) := by
  obtain ⟨C_d, _, hdec⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  have hc_pos : 0 < Real.pi * Real.cos d :=
    mul_pos Real.pi_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩)
  let B : ℝ := max (M * (Real.pi * C_d ^ 2 * (b - a))) 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbd_decay : ∀ G : StripClosure d → ℂ, (∀ p, ‖G p‖ ≤ M) → ∀ ζ ∈ Quadrature.closedStrip d,
      ‖stripEval G ζ * Sinc.deComplexDeriv a b ζ‖ ≤
        B * (Real.cosh ζ.re * Real.exp (-(Real.pi * Real.cos d) * |Real.sinh ζ.re|)) :=
    fun G hbd ζ hζ ↦ by
      rw [norm_mul, stripEval_of_mem _ hζ, show -(Real.pi * Real.cos d) * |Real.sinh ζ.re| =
        -Real.pi * Real.cos d * |Real.sinh ζ.re| by ring]
      exact (mul_le_mul (hbd _) (hdec hab hζ).2.2.2.2 (norm_nonneg _) hM).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_eq' (by ring))
  refine ⟨B, hB, hbd_decay, fun G hbd ζ hζ ↦ (hbd_decay G hbd ζ hζ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left ((cosh_mul_exp_neg_sinh_le hc_pos ζ.re).trans
    (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ζ.re])))) hB.le

private lemma abs_le_of_mem_uIcc {a b d s : ℝ} (ha : |a| ≤ d) (hb : |b| ≤ d)
    (hs : s ∈ Set.uIcc a b) : |s| ≤ d := by
  rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).1],
      by linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]⟩

private lemma abs_lt_of_mem_uIcc {a b d s : ℝ} (ha : |a| < d) (hb : |b| < d)
    (hs : s ∈ Set.uIcc a b) : |s| < d := by
  rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).1],
      by linarith [(abs_lt.mp ha).2, (abs_lt.mp hb).2]⟩

private lemma abs_sub_le_of_mem_uIcc {a b s : ℝ} (hs : s ∈ Set.uIcc a b) :
    |s - a| ≤ |b - a| := by
  rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; linarith

private lemma tendsto_vertical_tail_zero {d B : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    (hB : 0 ≤ B) {Φ : ℂ → ℂ} (y₁ y₂ : ℝ) (hy₁ : |y₁| ≤ d) (hy₂ : |y₂| ≤ d)
    (hbd : ∀ ζ ∈ Quadrature.closedStrip d,
      ‖Φ ζ‖ ≤ B * (Real.cosh ζ.re * Real.exp (-(Real.pi * Real.cos d) * |Real.sinh ζ.re|)))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun R : ℝ ↦ Complex.I * ∫ s in y₁..y₂, Φ (((σ * R : ℝ) : ℂ) + (s : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  have hc_pos : 0 < Real.pi * Real.cos d :=
    mul_pos Real.pi_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩)
  refine squeeze_zero_norm' (a := fun R : ℝ ↦ (B * (2 / (Real.pi * Real.cos d) + 1) * |y₂ - y₁|) *
      Real.exp (-(Real.pi * Real.cos d / 2) * R)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B *
      (2 / (Real.pi * Real.cos d) + 1) * Real.exp (-(Real.pi * Real.cos d / 2) * R))
      fun s hs ↦ ?_).trans_eq (by ring)
    have h1 := hbd (((σ * R : ℝ) : ℂ) + (s : ℂ) * Complex.I) (by
      simpa [Quadrature.mem_closedStrip_iff] using
        abs_le_of_mem_uIcc hy₁ hy₂ (Set.uIoc_subset_uIcc hs))
    have hcosh : Real.cosh (σ * R) = Real.cosh R := by
      rcases hσ with rfl | rfl <;> simp [Real.cosh_neg]
    have hsinh : |Real.sinh (σ * R)| = |Real.sinh R| := by
      rcases hσ with rfl | rfl <;> simp [Real.sinh_neg]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, hcosh, hsinh] at h1
    have h2 := cosh_mul_exp_neg_sinh_le hc_pos R; rw [abs_of_nonneg hR] at h2
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hB).trans_eq (by ring))
  · simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (by positivity)) tendsto_id)).const_mul _

private lemma norm_setIntegral_stripMulDeriv_le {a b d M y : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G : StripClosure d → ℂ} (hG : Continuous G)
    (hbd : ∀ p, ‖G p‖ ≤ M) (hy : |y| ≤ d) {s : Set ℝ} (hs : MeasurableSet s) :
    ‖∫ t in s, stripEval G ((t : ℂ) + (y : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      M * ∫ t in s, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ := by
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_mono_on
    (integrable_stripMulDeriv_horiz hab hd0 hdπ hG hy).norm.integrableOn
    ((integrable_norm_deComplexDeriv_horiz hab hd0 hdπ hy).const_mul M).integrableOn hs
    fun t _ ↦ ?_
  rw [norm_mul, stripEval_of_mem _ (by simpa [Quadrature.mem_closedStrip_iff] using hy)]
  exact mul_le_mul_of_nonneg_right (hbd _) (norm_nonneg _)

/-- Complex double-exponential Volterra integral on `StripClosure d`, integrating
`stripEval G (t + y I) * Sinc.deComplexDeriv a b (t + y I)` along `(-∞, x]` for `.pt (x + y I)`,
along `ℝ` for `.right`, and returning `0` at `.left`. -/
noncomputable def stripVolterraIntegral (a b d : ℝ) (G : StripClosure d → ℂ) :
    StripClosure d → ℂ
  | .left => 0
  | .right => ∫ t : ℝ, stripEval G (t : ℂ) * Sinc.deComplexDeriv a b (t : ℂ)
  | .pt ζ => ∫ t in Set.Iic ζ.1.re,
      stripEval G ((t : ℂ) + (ζ.1.im : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((t : ℂ) + (ζ.1.im : ℂ) * Complex.I)

@[simp] theorem stripVolterraIntegral_left (a b d : ℝ) (G : StripClosure d → ℂ) :
    stripVolterraIntegral a b d G .left = 0 := by unfold stripVolterraIntegral; rfl

theorem stripVolterraIntegral_right (a b d : ℝ) (G : StripClosure d → ℂ) :
    stripVolterraIntegral a b d G .right =
      ∫ t : ℝ, stripEval G (t : ℂ) * Sinc.deComplexDeriv a b (t : ℂ) := by
  unfold stripVolterraIntegral; rfl

theorem stripVolterraIntegral_pt (a b d : ℝ) (G : StripClosure d → ℂ)
    (ζ : Quadrature.closedStrip d) :
    stripVolterraIntegral a b d G (.pt ζ) =
      ∫ t in Set.Iic ζ.1.re,
        stripEval G ((t : ℂ) + (ζ.1.im : ℂ) * Complex.I) *
          Sinc.deComplexDeriv a b ((t : ℂ) + (ζ.1.im : ℂ) * Complex.I) := by
  unfold stripVolterraIntegral; rfl

private lemma stripVolterraIntegral_Iic_sub_Iic_open {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G : StripClosure d → ℂ} (hG : IsMemStripHC d G)
    (x y₁ y₂ : ℝ) (hy₁ : |y₁| < d) (hy₂ : |y₂| < d) :
    (∫ t in Set.Iic x, stripEval G ((t : ℂ) + (y₁ : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((t : ℂ) + (y₁ : ℂ) * Complex.I)) -
    (∫ t in Set.Iic x, stripEval G ((t : ℂ) + (y₂ : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((t : ℂ) + (y₂ : ℂ) * Complex.I)) =
      Complex.I * ∫ s in y₂..y₁, stripEval G ((x : ℂ) + (s : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((x : ℂ) + (s : ℂ) * Complex.I) := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨B, hB, hbd, _⟩ := exists_stripMulDeriv_unif_bound hab hd0 hdπ (le_max_right M₀ 0)
  let Φ : ℂ → ℂ := fun w ↦ stripEval G w * Sinc.deComplexDeriv a b w
  have hlim1 := MeasureTheory.intervalIntegral_tendsto_integral_Iic x
    (integrable_stripMulDeriv_horiz hab hd0 hdπ hG.continuous hy₁.le).integrableOn
    tendsto_neg_atTop_atBot
  have hlim2 := MeasureTheory.intervalIntegral_tendsto_integral_Iic x
    (integrable_stripMulDeriv_horiz hab hd0 hdπ hG.continuous hy₂.le).integrableOn
    tendsto_neg_atTop_atBot
  have hv_zero := tendsto_vertical_tail_zero hd0 hdπ hB.le y₂ y₁ hy₂.le hy₁.le
    (hbd G fun p ↦ (hM₀ p trivial).trans (le_max_left M₀ 0)) (-1) (Or.inr rfl)
  simp only [neg_one_mul, Complex.ofReal_neg] at hv_zero
  refine tendsto_nhds_unique ((hlim1.sub hlim2).congr fun R ↦ ?_)
    (by simpa [sub_zero] using tendsto_const_nhds.sub hv_zero)
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ
    (((-R : ℝ) : ℂ) + (y₂ : ℂ) * Complex.I) ((x : ℂ) + (y₁ : ℂ) * Complex.I)
    ((hG.differentiableOn.mul (differentiableOn_deComplexDeriv a b hd0 hdπ)).mono fun ζ hζ ↦ by
      rw [Quadrature.mem_openStrip_iff]
      exact abs_lt_of_mem_uIcc hy₂ hy₁ (by simpa [Complex.mem_reProdIm] using hζ.2))
  simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.neg_im, Complex.add_im, Complex.mul_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add, neg_zero, smul_eq_mul, Complex.ofReal_neg] at hcauchy
  linear_combination -hcauchy

private lemma stripVolterraIntegral_Iic_sub_Iic_closed {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G : StripClosure d → ℂ} (hG : IsMemStripHC d G)
    (x y₁ y₂ : ℝ) (hy₁ : |y₁| ≤ d) (hy₂ : |y₂| ≤ d) :
    (∫ t in Set.Iic x, stripEval G ((t : ℂ) + (y₁ : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((t : ℂ) + (y₁ : ℂ) * Complex.I)) -
    (∫ t in Set.Iic x, stripEval G ((t : ℂ) + (y₂ : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((t : ℂ) + (y₂ : ℂ) * Complex.I)) =
      Complex.I * ∫ s in y₂..y₁, stripEval G ((x : ℂ) + (s : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((x : ℂ) + (s : ℂ) * Complex.I) := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨B, _, hbd, _⟩ := exists_stripMulDeriv_unif_bound hab hd0 hdπ (le_max_right M₀ 0)
  let Φ : ℂ → ℂ := fun w ↦ stripEval G w * Sinc.deComplexDeriv a b w
  have hΦ_cont : ContinuousOn Φ (Quadrature.closedStrip d) :=
    (continuousOn_stripEval_closedStrip hG.continuous).mul
      (continuousOn_deComplexDeriv_closedStrip a b hd0 hdπ)
  have hc_pos : 0 < Real.pi * Real.cos d :=
    mul_pos Real.pi_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩)
  let seq : ℝ → ℕ → ℝ := fun y n ↦ (1 - 1 / ((n : ℝ) + 2)) * y
  have hseq_lt : ∀ y : ℝ, |y| ≤ d → ∀ n : ℕ, |seq y n| < d := fun y hy n ↦ by
    have h0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by positivity)]
    have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < n + 2)]
    dsimp [seq]; rw [abs_mul, abs_of_nonneg h0]
    rcases eq_or_lt_of_le (abs_nonneg y) with h0y | hpos
    · rw [← h0y, mul_zero]; exact hd0
    · exact (mul_lt_of_lt_one_left hpos h1).trans_le hy
  have hseq_lim : ∀ y : ℝ, Tendsto (seq y) atTop (𝓝 y) := fun y ↦ by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul tendsto_const_nhds
  have hlim_Iic : ∀ y : ℝ, |y| ≤ d →
      Tendsto (fun n : ℕ ↦ ∫ t in Set.Iic x, Φ ((t : ℂ) + (seq y n : ℂ) * Complex.I))
        atTop (𝓝 (∫ t in Set.Iic x, Φ ((t : ℂ) + (y : ℂ) * Complex.I))) := fun y hy ↦ by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ B * (Real.cosh t * Real.exp (-(Real.pi * Real.cos d) * |Real.sinh t|)))
      (fun n ↦ (integrable_stripMulDeriv_horiz hab hd0 hdπ hG.continuous
        (hseq_lt y hy n).le).aestronglyMeasurable.restrict)
      ((integrable_cosh_exp_neg_sinh_v hc_pos).const_mul B).integrableOn
      (fun n ↦ Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
    · have hmem : (t : ℂ) + (seq y n : ℂ) * Complex.I ∈ Quadrature.closedStrip d := by
        simpa [Quadrature.mem_closedStrip_iff] using (hseq_lt y hy n).le
      simpa only [Φ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] using
        hbd G (fun p ↦ (hM₀ p trivial).trans (le_max_left M₀ 0)) _ hmem
    · exact ((hΦ_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul
        continuous_const)).continuousOn fun s (hs : s ∈ Set.Icc (-d) d) ↦ by
          simpa [Quadrature.mem_closedStrip_iff] using abs_le.mpr hs) y
        (abs_le.mp hy)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim y,
          Eventually.of_forall fun n ↦ abs_le.mp (hseq_lt y hy n).le⟩)
  let g : ℝ → ℂ := fun s ↦
    Φ ((x : ℂ) + ((Set.projIcc (-d) d (by linarith) s : ℝ) : ℂ) * Complex.I)
  have hg_cont : Continuous g := hΦ_cont.comp_continuous (continuous_const.add
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)).mul
      continuous_const)) fun s ↦ by
    simpa [Quadrature.mem_closedStrip_iff] using abs_le.mpr (Set.projIcc (-d) d (by linarith) s).2
  have hg_eq : ∀ u v : ℝ, |u| ≤ d → |v| ≤ d →
      ∫ s in u..v, Φ ((x : ℂ) + (s : ℂ) * Complex.I) =
        (∫ s in (0 : ℝ)..v, g s) - (∫ s in (0 : ℝ)..u, g s) := fun u v hu hv ↦ by
    rw [sub_eq_add_neg, ← intervalIntegral.integral_symm 0 u, add_comm,
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable u 0) (hg_cont.intervalIntegrable 0 v)]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      simp [g, Set.projIcc_of_mem (by linarith : -d ≤ d)
        (Set.uIcc_subset_Icc (abs_le.mp hu) (abs_le.mp hv) hs)]
  have hprim := intervalIntegral.continuous_primitive (f := g)
    (μ := MeasureTheory.volume) (fun x y ↦ hg_cont.intervalIntegrable x y) 0
  refine tendsto_nhds_unique (((hlim_Iic y₁ hy₁).sub (hlim_Iic y₂ hy₂)).congr fun n ↦
    stripVolterraIntegral_Iic_sub_Iic_open hab hd0 hdπ hG x (seq y₁ n) (seq y₂ n)
      (hseq_lt y₁ hy₁ n) (hseq_lt y₂ hy₂ n)) ?_
  rw [hg_eq y₂ y₁ hy₂ hy₁]
  refine (tendsto_const_nhds.mul (((hprim.tendsto y₁).comp (hseq_lim y₁)).sub
    ((hprim.tendsto y₂).comp (hseq_lim y₂)))).congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [hg_eq (seq y₂ n) (seq y₁ n) (hseq_lt y₂ hy₂ n).le (hseq_lt y₁ hy₁ n).le]

/-- Cauchy rectangle contour difference identity for `stripVolterraIntegral` on
`Quadrature.closedStrip d`. -/
theorem stripVolterraIntegral_pt_sub_pt {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G : StripClosure d → ℂ} (hG : IsMemStripHC d G)
    (ζ₁ ζ₂ : Quadrature.closedStrip d) :
    stripVolterraIntegral a b d G (.pt ζ₁) - stripVolterraIntegral a b d G (.pt ζ₂) =
      (∫ t in ζ₂.1.re..ζ₁.1.re, stripEval G ((t : ℂ) + (ζ₂.1.im : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((t : ℂ) + (ζ₂.1.im : ℂ) * Complex.I)) +
      Complex.I * ∫ s in ζ₂.1.im..ζ₁.1.im, stripEval G ((ζ₁.1.re : ℂ) + (s : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((ζ₁.1.re : ℂ) + (s : ℂ) * Complex.I) := by
  let Φ : ℂ → ℂ := fun w ↦ stripEval G w * Sinc.deComplexDeriv a b w
  have hy₁ : |ζ₁.1.im| ≤ d := Quadrature.mem_closedStrip_iff.mp ζ₁.2
  have hy₂ : |ζ₂.1.im| ≤ d := Quadrature.mem_closedStrip_iff.mp ζ₂.2
  have hint2 := integrable_stripMulDeriv_horiz hab hd0 hdπ hG.continuous hy₂
  have hhor :
      (∫ t in Set.Iic ζ₁.1.re, Φ ((t : ℂ) + (ζ₂.1.im : ℂ) * Complex.I)) -
      (∫ t in Set.Iic ζ₂.1.re, Φ ((t : ℂ) + (ζ₂.1.im : ℂ) * Complex.I)) =
        ∫ t in ζ₂.1.re..ζ₁.1.re, Φ ((t : ℂ) + (ζ₂.1.im : ℂ) * Complex.I) := by
    rcases le_total ζ₂.1.re ζ₁.1.re with hle | hle <;>
      rw [← Set.Iic_union_Ioc_eq_Iic hle, MeasureTheory.setIntegral_union
        (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint2.integrableOn hint2.integrableOn]
    · rw [add_sub_cancel_left, intervalIntegral.integral_of_le hle]
    · rw [intervalIntegral.integral_symm ζ₁.1.re ζ₂.1.re, intervalIntegral.integral_of_le hle]
      ring
  have hvert := stripVolterraIntegral_Iic_sub_Iic_closed hab hd0 hdπ hG ζ₁.1.re ζ₁.1.im ζ₂.1.im
    hy₁ hy₂
  rw [stripVolterraIntegral_pt, stripVolterraIntegral_pt]
  change (∫ t in Set.Iic ζ₁.1.re, Φ ((t : ℂ) + (ζ₁.1.im : ℂ) * Complex.I)) -
      (∫ t in Set.Iic ζ₂.1.re, Φ ((t : ℂ) + (ζ₂.1.im : ℂ) * Complex.I)) =
    (∫ t in ζ₂.1.re..ζ₁.1.re, Φ ((t : ℂ) + (ζ₂.1.im : ℂ) * Complex.I)) +
      Complex.I * ∫ s in ζ₂.1.im..ζ₁.1.im, Φ ((ζ₁.1.re : ℂ) + (s : ℂ) * Complex.I)
  linear_combination hhor + hvert

/-- Right-tail identity for `stripVolterraIntegral` on `Quadrature.closedStrip d`. -/
theorem stripVolterraIntegral_right_sub_pt {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G : StripClosure d → ℂ} (hG : IsMemStripHC d G)
    (ζ : Quadrature.closedStrip d) :
    stripVolterraIntegral a b d G .right - stripVolterraIntegral a b d G (.pt ζ) =
      ∫ t in Set.Ici ζ.1.re, stripEval G ((t : ℂ) + (ζ.1.im : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((t : ℂ) + (ζ.1.im : ℂ) * Complex.I) := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨B, hB, hbd, _⟩ := exists_stripMulDeriv_unif_bound hab hd0 hdπ (le_max_right M₀ 0)
  let Φ : ℂ → ℂ := fun w ↦ stripEval G w * Sinc.deComplexDeriv a b w
  have hy : |ζ.1.im| ≤ d := Quadrature.mem_closedStrip_iff.mp ζ.2
  have hint0 : MeasureTheory.Integrable (fun t : ℝ ↦ Φ (t : ℂ)) := by
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
      integrable_stripMulDeriv_horiz hab hd0 hdπ hG.continuous (by simpa using hd0.le : |(0 : ℝ)| ≤
        d)
  have hsplit : ∀ᶠ R : ℝ in atTop,
      stripVolterraIntegral a b d G (.pt ⟨(R : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using
        hd0.le⟩) = (∫ t in Set.Iic (0 : ℝ), Φ (t : ℂ)) + ∫ t in (0 : ℝ)..R, Φ (t : ℂ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [stripVolterraIntegral_pt]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_mul, add_zero]
    change (∫ t in Set.Iic R, Φ (t : ℂ)) = _
    rw [← Set.Iic_union_Ioc_eq_Iic hR, MeasureTheory.setIntegral_union
      (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint0.integrableOn hint0.integrableOn,
      intervalIntegral.integral_of_le hR]
  have htot : (∫ t in Set.Iic (0 : ℝ), Φ (t : ℂ)) + ∫ t in Set.Ioi (0 : ℝ), Φ (t : ℂ) =
      stripVolterraIntegral a b d G .right := by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint0.integrableOn hint0.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ,
      stripVolterraIntegral_right]
  have hlim_L :=
    ((htot ▸ tendsto_const_nhds.add (MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      0 hint0.integrableOn tendsto_id)).congr' (hsplit.mono fun _ h ↦ h.symm)).sub
      (tendsto_const_nhds (x := stripVolterraIntegral a b d G (.pt ζ)))
  have hv_zero := tendsto_vertical_tail_zero hd0 hdπ hB.le ζ.1.im 0 hy
    (by simpa using hd0.le : |(0 : ℝ)| ≤ d)
    (hbd G fun p ↦ (hM₀ p trivial).trans (le_max_left M₀ 0)) 1 (Or.inl rfl)
  have hlim_H : Tendsto (fun R : ℝ ↦ ∫ t in ζ.1.re..R, Φ ((t : ℂ) + (ζ.1.im : ℂ) * Complex.I))
      atTop (𝓝 (∫ t in Set.Ici ζ.1.re, Φ ((t : ℂ) + (ζ.1.im : ℂ) * Complex.I))) := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi ζ.1.re
      (integrable_stripMulDeriv_horiz hab hd0 hdπ hG.continuous hy).integrableOn tendsto_id
  exact tendsto_nhds_unique (hlim_L.congr fun R ↦ by
    simpa only [Complex.ofReal_re, Complex.ofReal_im] using stripVolterraIntegral_pt_sub_pt hab hd0
      hdπ hG ⟨(R : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using hd0.le⟩ ζ)
    (by simpa [add_zero] using hlim_H.add hv_zero)

/-- Endpoint-Lipschitz bounds for `stripVolterraIntegral` on `Quadrature.closedStrip d`. -/
theorem exists_stripVolterraIntegral_endpoint_bound {d : ℝ} (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    ∃ C > 0, ∀ {a b : ℝ} {G : StripClosure d → ℂ}, a < b → IsMemStripHC d G →
      ∀ {M : ℝ}, (∀ p, ‖G p‖ ≤ M) → ∀ ζ : Quadrature.closedStrip d,
        (ζ.1.re ≤ 0 → ‖stripVolterraIntegral a b d G (.pt ζ) -
            stripVolterraIntegral a b d G .left‖ ≤ C * M * ‖Sinc.deTransform a b ζ.1 - a‖) ∧
        (0 ≤ ζ.1.re → ‖stripVolterraIntegral a b d G .right -
            stripVolterraIntegral a b d G (.pt ζ)‖ ≤
              C * M * ‖(b : ℂ) - Sinc.deTransform a b ζ.1‖) := by
  obtain ⟨C₀, hC₀, hIic⟩ := exists_integral_norm_deComplexDeriv_Iic_le hd0 hdπ
  obtain ⟨C₁, _, hIci⟩ := exists_integral_norm_deComplexDeriv_Ici_le hd0 hdπ
  refine ⟨max C₀ C₁, lt_of_lt_of_le hC₀ (le_max_left _ _), fun {a b G} hab hG {M} hbd ζ ↦ ?_⟩
  have hM : 0 ≤ M := (norm_nonneg (G .left)).trans (hbd .left)
  have hy : |ζ.1.im| ≤ d := Quadrature.mem_closedStrip_iff.mp ζ.2
  have hpt_eq : (ζ.1.re : ℂ) + (ζ.1.im : ℂ) * Complex.I = ζ.1 := Complex.re_add_im ζ.1
  refine ⟨fun hre ↦ ?_, fun hre ↦ ?_⟩
  · rw [stripVolterraIntegral_left, sub_zero, stripVolterraIntegral_pt]
    have hbdL := hIic hab hre hy; rw [hpt_eq] at hbdL
    exact (norm_setIntegral_stripMulDeriv_le hab hd0 hdπ hG.continuous hbd hy measurableSet_Iic
      (s := Set.Iic ζ.1.re)).trans ((mul_le_mul_of_nonneg_left hbdL hM).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          hM).trans_eq (by ring)))
  · rw [stripVolterraIntegral_right_sub_pt hab hd0 hdπ hG ζ]
    have hbdR := hIci hab hre hy; rw [hpt_eq] at hbdR
    exact (norm_setIntegral_stripMulDeriv_le hab hd0 hdπ hG.continuous hbd hy measurableSet_Ici
      (s := Set.Ici ζ.1.re)).trans ((mul_le_mul_of_nonneg_left hbdR hM).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
          hM).trans_eq (by ring)))

/-- Global uniform norm bound `‖stripVolterraIntegral a b d G p‖ ≤ C * (b - a) * M` across all
`p : StripClosure d`. -/
theorem exists_norm_stripVolterraIntegral_le {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ∃ C > 0, ∀ {a b : ℝ} {G : StripClosure d → ℂ}, a < b → IsMemStripHC d G →
      ∀ {M : ℝ}, 0 ≤ M → (∀ p, ‖G p‖ ≤ M) → ∀ p,
        ‖stripVolterraIntegral a b d G p‖ ≤ C * (b - a) * M := by
  obtain ⟨C, hC, hhoriz⟩ := exists_integral_norm_deComplexDeriv_horiz_le hd0 hdπ
  refine ⟨C, hC, fun {a b G} hab hG {M} hM hbd p ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  cases p with
  | left => rw [stripVolterraIntegral_left, norm_zero]; positivity
  | right =>
    rw [stripVolterraIntegral_right]
    have h1 := norm_setIntegral_stripMulDeriv_le hab hd0 hdπ hG.continuous hbd
      (by simpa using hd0.le : |(0 : ℝ)| ≤ d) MeasurableSet.univ (s := Set.univ)
    have hbd0 := hhoriz hab (by simpa using hd0.le : |(0 : ℝ)| ≤ d)
    simp only [MeasureTheory.setIntegral_univ, Complex.ofReal_zero, zero_mul, add_zero] at h1 hbd0
    exact h1.trans ((mul_le_mul_of_nonneg_left hbd0 hM).trans_eq (by ring))
  | pt ζ =>
    rw [stripVolterraIntegral_pt]
    have hy : |ζ.1.im| ≤ d := Quadrature.mem_closedStrip_iff.mp ζ.2
    have hle_univ := MeasureTheory.setIntegral_le_integral (s := Set.Iic ζ.1.re)
      (integrable_norm_deComplexDeriv_horiz hab hd0 hdπ hy)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
    exact (norm_setIntegral_stripMulDeriv_le hab hd0 hdπ hG.continuous hbd hy measurableSet_Iic
      (s := Set.Iic ζ.1.re)).trans ((mul_le_mul_of_nonneg_left (hle_univ.trans (hhoriz hab hy))
        hM).trans_eq (by ring))

private lemma exists_lip_stripVolterraIntegral_pt {a b d M : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ G : StripClosure d → ℂ, IsMemStripHC d G → (∀ p, ‖G p‖ ≤ M) →
      ∀ ζ₁ ζ₂ : Quadrature.closedStrip d,
        ‖stripVolterraIntegral a b d G (.pt ζ₁) - stripVolterraIntegral a b d G (.pt ζ₂)‖ ≤
          B * (|ζ₁.1.re - ζ₂.1.re| + |ζ₁.1.im - ζ₂.1.im|) := by
  obtain ⟨B₀, hB₀, _, hsup⟩ := exists_stripMulDeriv_unif_bound hab hd0 hdπ hM
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  let B : ℝ := B₀ * (2 / (Real.pi * Real.cos d) + 1)
  refine ⟨B, mul_pos hB₀ (by positivity), fun G hG hbd ζ₁ ζ₂ ↦ ?_⟩
  rw [stripVolterraIntegral_pt_sub_pt hab hd0 hdπ hG ζ₁ ζ₂]
  have hy₁ : |ζ₁.1.im| ≤ d := Quadrature.mem_closedStrip_iff.mp ζ₁.2
  have hy₂ : |ζ₂.1.im| ≤ d := Quadrature.mem_closedStrip_iff.mp ζ₂.2
  have h1 : ‖∫ t in ζ₂.1.re..ζ₁.1.re, stripEval G ((t : ℂ) + (ζ₂.1.im : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((t : ℂ) + (ζ₂.1.im : ℂ) * Complex.I)‖ ≤
      B * |ζ₁.1.re - ζ₂.1.re| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun _ _ ↦
      hsup G hbd _ (by simpa [Quadrature.mem_closedStrip_iff] using hy₂)
  have h2 : ‖Complex.I * ∫ s in ζ₂.1.im..ζ₁.1.im,
      stripEval G ((ζ₁.1.re : ℂ) + (s : ℂ) * Complex.I) *
        Sinc.deComplexDeriv a b ((ζ₁.1.re : ℂ) + (s : ℂ) * Complex.I)‖ ≤
      B * |ζ₁.1.im - ζ₂.1.im| := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun s hs ↦
      hsup G hbd _ (by simpa [Quadrature.mem_closedStrip_iff] using
        abs_le_of_mem_uIcc hy₂ hy₁ (Set.uIoc_subset_uIcc hs))
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Continuity of `stripVolterraIntegral a b d G` on `StripClosure d`. -/
theorem continuous_stripVolterraIntegral {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G : StripClosure d → ℂ} (hG : IsMemStripHC d G) :
    Continuous (stripVolterraIntegral a b d G) := by
  rw [continuous_stripClosure_iff]
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuous.continuousOn
  let M : ℝ := max M₀ 0
  have hbd : ∀ p, ‖G p‖ ≤ M := fun p ↦ (hM₀ p trivial).trans (le_max_left M₀ 0)
  obtain ⟨B, hB, hlip_all⟩ := exists_lip_stripVolterraIntegral_pt hab hd0 hdπ (le_max_right M₀ 0)
  obtain ⟨C, hC, hep⟩ := exists_stripVolterraIntegral_endpoint_bound hd0 hdπ
  have hde_cont := continuous_stripClosure_iff.mp (continuous_deProj hab hd0 hdπ)
  refine ⟨?_, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · rw [Metric.continuous_iff]
    refine fun ζ₀ ε hε ↦ ⟨ε / (2 * B + 1), div_pos hε (by positivity), fun ζ hζ ↦ ?_⟩
    rw [dist_eq_norm]
    have hre : |ζ.1.re - ζ₀.1.re| ≤ dist ζ ζ₀ := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Complex.abs_re_le_norm (ζ.1 - ζ₀.1)
    have him : |ζ.1.im - ζ₀.1.im| ≤ dist ζ ζ₀ := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Complex.abs_im_le_norm (ζ.1 - ζ₀.1)
    exact (hlip_all G hG hbd ζ ζ₀).trans_lt (lt_of_le_of_lt
      (by nlinarith [dist_nonneg (x := ζ) (y := ζ₀), hre, him])
      ((mul_lt_mul_of_pos_left hζ (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity))))
  · obtain ⟨R, hR⟩ := hde_cont.2.1 (ε / (C * M + 1)) (div_pos hε (by positivity))
    refine ⟨max R 0, fun ζ hζ ↦ ?_⟩
    have hde_lt : ‖Sinc.deTransform a b ζ.1 - a‖ < ε / (C * M + 1) := by
      simpa [deProj_pt, deProj_left] using hR ζ (hζ.trans (by linarith [le_max_left R 0]))
    exact ((hep hab hG hbd ζ).1 (hζ.trans (by linarith [le_max_right R 0]))).trans_lt
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left hde_lt (by positivity)).trans_eq
          (mul_div_cancel₀ ε (by positivity))))
  · obtain ⟨R, hR⟩ := hde_cont.2.2 (ε / (C * M + 1)) (div_pos hε (by positivity))
    refine ⟨max R 0, fun ζ hζ ↦ ?_⟩
    have hde_lt : ‖(b : ℂ) - Sinc.deTransform a b ζ.1‖ < ε / (C * M + 1) := by
      simpa [deProj_pt, deProj_right, norm_sub_rev] using hR ζ ((le_max_left R 0).trans hζ)
    rw [stripPt_eq, norm_sub_rev]
    exact ((hep hab hG hbd ζ).2 ((le_max_right R 0).trans hζ)).trans_lt
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left hde_lt (by positivity)).trans_eq
          (mul_div_cancel₀ ε (by positivity))))

/-- Complex differentiability of `stripEval (stripVolterraIntegral a b d G)` on
`Quadrature.openStrip d` with derivative `stripEval G ζ₀ * Sinc.deComplexDeriv a b ζ₀`. -/
theorem hasDerivAt_stripVolterraIntegral {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G : StripClosure d → ℂ} (hG : IsMemStripHC d G)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ Quadrature.openStrip d) :
    HasDerivAt (stripEval (stripVolterraIntegral a b d G))
      (stripEval G ζ₀ * Sinc.deComplexDeriv a b ζ₀) ζ₀ := by
  let Φ : ℂ → ℂ := fun w ↦ stripEval G w * Sinc.deComplexDeriv a b w
  have hΦ_contOn : ContinuousOn Φ (Quadrature.closedStrip d) :=
    (continuousOn_stripEval_closedStrip hG.continuous).mul
      (continuousOn_deComplexDeriv_closedStrip a b hd0 hdπ)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (Quadrature.isOpen_openStrip d) ζ₀ hζ₀
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hΦ_ball⟩ := Metric.continuousAt_iff.mp (hΦ_contOn.continuousAt
    (Filter.mem_of_superset ((Quadrature.isOpen_openStrip d).mem_nhds hζ₀)
      (Quadrature.openStrip_subset_closedStrip d))) (ε / 4) (by positivity)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds ζ₀ (lt_min hr (half_pos hδ))) fun ζ hζ ↦ ?_
  have hζ_mem := Metric.mem_ball.mp hζ
  have hζ_cl := Quadrature.openStrip_subset_closedStrip d
    (hball (Metric.mem_ball.mpr (hζ_mem.trans_le (min_le_left _ _))))
  have hζ₀_cl := Quadrature.openStrip_subset_closedStrip d hζ₀
  have hζ_δ : ‖ζ - ζ₀‖ < δ / 2 := by simpa [dist_eq_norm] using hζ_mem.trans_le (min_le_right _ _)
  have hrect := stripVolterraIntegral_pt_sub_pt hab hd0 hdπ hG ⟨ζ, hζ_cl⟩ ⟨ζ₀, hζ₀_cl⟩
  rw [← stripEval_pt (stripVolterraIntegral a b d G) ⟨ζ, hζ_cl⟩,
    ← stripEval_pt (stripVolterraIntegral a b d G) ⟨ζ₀, hζ₀_cl⟩] at hrect
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Φ ((t : ℂ) + (ζ₀.im : ℂ) * Complex.I))
      MeasureTheory.volume ζ₀.re ζ.re :=
    (hΦ_contOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      fun _ _ ↦ by
        simpa [Quadrature.mem_closedStrip_iff] using
          Quadrature.mem_closedStrip_iff.mp hζ₀_cl).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ Φ ((ζ.re : ℂ) + (s : ℂ) * Complex.I))
      MeasureTheory.volume ζ₀.im ζ.im :=
    (hΦ_contOn.comp (continuous_const.add (Complex.continuous_ofReal.mul
      continuous_const)).continuousOn fun s hs ↦ by
        change |((ζ.re : ℂ) + (s : ℂ) * Complex.I).im| ≤ d
        simpa using abs_le_of_mem_uIcc (Quadrature.mem_closedStrip_iff.mp hζ₀_cl)
          (Quadrature.mem_closedStrip_iff.mp hζ_cl) hs).intervalIntegrable
  have hsub_eq : stripEval (stripVolterraIntegral a b d G) ζ -
        stripEval (stripVolterraIntegral a b d G) ζ₀ - (ζ - ζ₀) * Φ ζ₀ =
      (∫ t in ζ₀.re..ζ.re, (Φ ((t : ℂ) + (ζ₀.im : ℂ) * Complex.I) - Φ ζ₀)) +
        Complex.I * ∫ s in ζ₀.im..ζ.im, (Φ ((ζ.re : ℂ) + (s : ℂ) * Complex.I) - Φ ζ₀) := by
    rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const, Complex.real_smul, Complex.real_smul, hrect,
      show ζ - ζ₀ = ((ζ.re - ζ₀.re : ℝ) : ℂ) + Complex.I * ((ζ.im - ζ₀.im : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp)]
    push_cast; ring
  have hb1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 4) (a := ζ₀.re)
    (b := ζ.re) (f := fun t : ℝ ↦ Φ ((t : ℂ) + (ζ₀.im : ℂ) * Complex.I) - Φ ζ₀) fun t ht ↦
      (hΦ_ball (by
        rw [dist_eq_norm, show ((t : ℂ) + (ζ₀.im : ℂ) * Complex.I) - ζ₀ =
          ((t - ζ₀.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp),
          Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub_le_of_mem_uIcc (Set.uIoc_subset_uIcc ht)).trans_lt
          ((Complex.abs_re_le_norm (ζ - ζ₀)).trans_lt (by linarith)) :
        dist ((t : ℂ) + (ζ₀.im : ℂ) * Complex.I) ζ₀ < δ)).le.trans_eq' (dist_eq_norm _ _)
  have hb2 : ‖Complex.I * ∫ s in ζ₀.im..ζ.im,
      (Φ ((ζ.re : ℂ) + (s : ℂ) * Complex.I) - Φ ζ₀)‖ ≤ (ε / 4) * |ζ.im - ζ₀.im| := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 4) fun s hs ↦
      (hΦ_ball (by
        rw [dist_eq_norm, show ((ζ.re : ℂ) + (s : ℂ) * Complex.I) - ζ₀ =
          ((ζ.re - ζ₀.re : ℝ) : ℂ) + ((s - ζ₀.im : ℝ) : ℂ) * Complex.I from
          Complex.ext (by simp) (by simp)]
        have hn : ‖((ζ.re - ζ₀.re : ℝ) : ℂ) + ((s - ζ₀.im : ℝ) : ℂ) * Complex.I‖ ≤
            |ζ.re - ζ₀.re| + |s - ζ₀.im| := (norm_add_le _ _).trans (by
          simp only [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, le_rfl])
        have hre := Complex.abs_re_le_norm (ζ - ζ₀); have him := Complex.abs_im_le_norm (ζ - ζ₀)
        rw [Complex.sub_re] at hre; rw [Complex.sub_im] at him
        linarith [hn, hre, him, abs_sub_le_of_mem_uIcc (Set.uIoc_subset_uIcc hs)] :
        dist ((ζ.re : ℂ) + (s : ℂ) * Complex.I) ζ₀ < δ)).le.trans_eq' (dist_eq_norm _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), smul_eq_mul]
  by_cases hzz : ζ = ζ₀
  · subst hzz; simpa using hε
  · have hpos : 0 < ‖ζ - ζ₀‖ := norm_sub_pos_iff.mpr hzz
    have htri : ‖stripEval (stripVolterraIntegral a b d G) ζ -
          stripEval (stripVolterraIntegral a b d G) ζ₀ - (ζ - ζ₀) * Φ ζ₀‖ ≤
        (ε / 2) * ‖ζ - ζ₀‖ := by
      rw [hsub_eq]
      have hre := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (ζ - ζ₀)) (by positivity :
        0 ≤ ε / 4)
      have him := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (ζ - ζ₀)) (by positivity :
        0 ≤ ε / 4)
      rw [Complex.sub_re] at hre; rw [Complex.sub_im] at him
      linarith [(norm_add_le _ _).trans (add_le_add hb1 hb2)]
    exact ((mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hpos.le)).trans_eq
      (by field_simp [hpos.ne'])).trans_lt (half_lt_self hε)

/-- Membership of `stripVolterraIntegral a b d G` in `IsMemStripHC d`. -/
theorem isMemStripHC_stripVolterraIntegral {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G : StripClosure d → ℂ} (hG : IsMemStripHC d G) :
    IsMemStripHC d (stripVolterraIntegral a b d G) :=
  IsMemStripHC.mk (fun _ hζ ↦ (hasDerivAt_stripVolterraIntegral hab hd0 hdπ hG
    hζ).differentiableAt.differentiableWithinAt) (continuous_stripVolterraIntegral hab hd0 hdπ hG)

/-- Real-axis compatibility of `stripVolterraIntegral` with real interval integration on
`[a, b]`. -/
theorem stripVolterraIntegral_deRealEmbed_eq {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G : StripClosure d → ℂ} (hG : IsMemStripHC d G)
    (t : Set.Icc a b) :
    stripVolterraIntegral a b d G (deRealEmbed a b d hab hd0.le t) =
      ∫ s in a..(t : ℝ), G (deRealEmbed a b d hab hd0.le (Set.projIcc a b hab.le s)) := by
  let h : ℝ → ℂ := fun s ↦ G (deRealProj a b d hab hd0.le s)
  have hh_cont : Continuous h := hG.continuous.comp (continuous_deRealProj hab hd0.le)
  let F₁ : ℝ → ℂ := fun u ↦ ∫ s in a..(Sinc.deReal a b u), h s
  let F₂ : ℝ → ℂ := fun u ↦ stripVolterraIntegral a b d G
    (.pt ⟨(u : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using hd0.le⟩)
  have hF₁_deriv : ∀ u : ℝ, HasDerivAt F₁
      (stripEval G (u : ℂ) * Sinc.deComplexDeriv a b (u : ℂ)) u := fun u ↦ by
    have hcomp := (intervalIntegral.integral_hasDerivAt_right (a := a)
      (hh_cont.intervalIntegrable _ _) (hh_cont.stronglyMeasurableAtFilter _ _)
      hh_cont.continuousAt).scomp u (Sinc.hasDerivAt_deReal a b u)
    have hde : h (Sinc.deReal a b u) = stripEval G (u : ℂ) := by
      have hioo := Sinc.deReal_mem_Ioo hab u; dsimp [h]
      rw [deRealProj_of_mem_Icc hab hd0.le ⟨hioo.1.le, hioo.2.le⟩,
        deRealEmbed_Ioo a b d hab hd0.le hioo, ← stripEval_pt G]; simp [Sinc.deInv_deReal hab u]
    rwa [Complex.real_smul, hde, ← Sinc.deComplexDeriv_ofReal, mul_comm] at hcomp
  have hF₂_deriv : ∀ u : ℝ, HasDerivAt F₂
      (stripEval G (u : ℂ) * Sinc.deComplexDeriv a b (u : ℂ)) u := fun u ↦
    (hasDerivAt_stripVolterraIntegral hab hd0 hdπ hG
      (by simpa [Quadrature.mem_openStrip_iff] using hd0)).comp_ofReal.congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ by
        dsimp [F₂]
        rw [stripEval_of_mem _ (by simpa [Quadrature.mem_closedStrip_iff] using hd0.le)])
  have hdiff_const : ∀ u : ℝ, F₁ u - F₂ u = F₁ 0 - F₂ 0 := fun u ↦
    is_const_of_deriv_eq_zero (fun v ↦ ((hF₁_deriv v).sub (hF₂_deriv v)).differentiableAt)
      (fun v ↦ by rw [((hF₁_deriv v).sub (hF₂_deriv v)).deriv, sub_self]) u 0
  have hcont_int := intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
    (fun x y ↦ hh_cont.intervalIntegrable x y) a
  have hcont_v := continuous_stripClosure_iff.mp (continuous_stripVolterraIntegral hab hd0 hdπ hG)
  have hF₁_bot : Tendsto F₁ atBot (𝓝 0) :=
    (intervalIntegral.integral_same (f := h) (a := a) (μ := MeasureTheory.volume)) ▸
      (hcont_int.tendsto a).comp (Sinc.tendsto_deReal_atBot a b)
  have hF₂_bot : Tendsto F₂ atBot (𝓝 0) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
    obtain ⟨R, hR⟩ := hcont_v.2.1 ε hε
    filter_upwards [eventually_le_atBot (-R)] with u hu
    simpa [F₂, stripVolterraIntegral_left, dist_eq_norm] using
      hR ⟨(u : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using hd0.le⟩ (by simpa using hu)
  have hC0 : F₁ 0 - F₂ 0 = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun u ↦ (hdiff_const u).symm) (by simpa using hF₁_bot.sub hF₂_bot)
  have hF_eq : ∀ u : ℝ, F₂ u = F₁ u := fun u ↦
    (sub_eq_zero.mp (by rw [← hC0]; exact hdiff_const u)).symm
  rw [intervalIntegral.integral_congr (g := h) fun s hs ↦ by
    have hsIcc : s ∈ Set.Icc a b := (Set.uIcc_of_le t.2.1 ▸ hs) |> Set.Icc_subset_Icc_right t.2.2
    dsimp [h]; rw [Set.projIcc_of_mem hab.le hsIcc, deRealProj_of_mem_Icc hab hd0.le hsIcc]]
  rcases eq_or_lt_of_le t.2.1 with hta | hta
  · rw [show t = ⟨a, le_rfl, hab.le⟩ from Subtype.ext hta.symm, deRealEmbed_left,
      stripVolterraIntegral_left]; simp
  · rcases eq_or_lt_of_le t.2.2 with htb | htb
    · rw [show t = ⟨b, hab.le, le_rfl⟩ from Subtype.ext htb, deRealEmbed_right]
      refine tendsto_nhds_unique ((Metric.tendsto_nhds.mpr fun ε hε ↦ by
        obtain ⟨R, hR⟩ := hcont_v.2.2 ε hε
        filter_upwards [eventually_ge_atTop R] with u hu
        simpa [F₂, dist_eq_norm] using
          hR ⟨(u : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using hd0.le⟩
            (by simpa using hu)).congr fun u ↦ hF_eq u)
        ((hcont_int.tendsto b).comp (Sinc.tendsto_deReal_atTop a b))
    · have ht_ioo : (t : ℝ) ∈ Set.Ioo a b := ⟨hta, htb⟩
      rw [show t = ⟨t.1, hta.le, htb.le⟩ from Subtype.ext rfl, deRealEmbed_Ioo a b d hab hd0.le
        ht_ioo]
      simpa [F₁, F₂, Sinc.deReal_deInv hab ht_ioo] using hF_eq (Sinc.deInv a b t.1)

@[simp] theorem stripVolterraIntegral_zero (a b d : ℝ) (p : StripClosure d) :
    stripVolterraIntegral a b d (0 : StripClosure d → ℂ) p = 0 := by
  cases p <;> simp [stripVolterraIntegral_right, stripVolterraIntegral_pt]

theorem stripVolterraIntegral_add {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G₁ G₂ : StripClosure d → ℂ} (hG₁ : IsMemStripHC d G₁)
    (hG₂ : IsMemStripHC d G₂) (p : StripClosure d) :
    stripVolterraIntegral a b d (G₁ + G₂) p =
      stripVolterraIntegral a b d G₁ p + stripVolterraIntegral a b d G₂ p := by
  cases p with
  | left => simp
  | right =>
    rw [stripVolterraIntegral_right, stripVolterraIntegral_right, stripVolterraIntegral_right]
    have h1 := integrable_stripMulDeriv_horiz hab hd0 hdπ hG₁.continuous
      (by simpa using hd0.le : |(0 : ℝ)| ≤ d)
    have h2 := integrable_stripMulDeriv_horiz hab hd0 hdπ hG₂.continuous
      (by simpa using hd0.le : |(0 : ℝ)| ≤ d)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1 h2
    simp only [stripEval_add, add_mul]; exact MeasureTheory.integral_add h1 h2
  | pt ζ =>
    rw [stripVolterraIntegral_pt, stripVolterraIntegral_pt, stripVolterraIntegral_pt]
    have hy : |ζ.1.im| ≤ d := Quadrature.mem_closedStrip_iff.mp ζ.2; simp only [stripEval_add,
      add_mul]
    exact MeasureTheory.integral_add
      (integrable_stripMulDeriv_horiz hab hd0 hdπ hG₁.continuous hy).integrableOn
      (integrable_stripMulDeriv_horiz hab hd0 hdπ hG₂.continuous hy).integrableOn

theorem stripVolterraIntegral_smul (a b d : ℝ) (c : ℂ) (G : StripClosure d → ℂ)
    (p : StripClosure d) :
    stripVolterraIntegral a b d (fun q ↦ c * G q) p = c * stripVolterraIntegral a b d G p := by
  cases p with
  | left => simp
  | right => rw [stripVolterraIntegral_right, stripVolterraIntegral_right]; simp [mul_assoc,
      MeasureTheory.integral_const_mul]
  | pt ζ => rw [stripVolterraIntegral_pt, stripVolterraIntegral_pt]; simp [mul_assoc,
      MeasureTheory.integral_const_mul]

theorem stripVolterraIntegral_sub {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {G₁ G₂ : StripClosure d → ℂ} (hG₁ : IsMemStripHC d G₁)
    (hG₂ : IsMemStripHC d G₂) (p : StripClosure d) :
    stripVolterraIntegral a b d (G₁ - G₂) p =
      stripVolterraIntegral a b d G₁ p - stripVolterraIntegral a b d G₂ p := by
  have hneg : IsMemStripHC d (-G₂) := by
    have h := hG₂.smul (-1)
    rwa [show (fun q ↦ (-1 : ℂ) * G₂ q) = -G₂ from funext fun q ↦ neg_one_mul _] at h
  have h2 := stripVolterraIntegral_smul a b d (-1) G₂ p
  rw [show (fun q ↦ (-1 : ℂ) * G₂ q) = -G₂ from funext fun q ↦ neg_one_mul _] at h2
  rw [sub_eq_add_neg, stripVolterraIntegral_add hab hd0 hdπ hG₁ hneg p, h2]; ring

private lemma exists_dist_lt_of_re_le {d R η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ζ₁ ζ₂ : Quadrature.closedStrip d, |ζ₁.1.re| ≤ R → |ζ₂.1.re| ≤ R →
      dist (StripClosure.pt ζ₁) (StripClosure.pt ζ₂) < δ → dist ζ₁.1 ζ₂.1 < η := by
  by_contra! hnot
  choose ζ₁ ζ₂ hre₁ hre₂ hdp hdζ using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have hK : IsCompact {w : ℂ | |w.re| ≤ R ∧ |w.im| ≤ d} := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨(isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const),
      (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R + d, fun w hw ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add hw.1 hw.2)⟩⟩
  obtain ⟨w₁, hw₁, φ, hφ, hlim₁⟩ := hK.tendsto_subseq fun n ↦
    ⟨hre₁ n, Quadrature.mem_closedStrip_iff.mp (ζ₁ n).2⟩
  obtain ⟨w₂, hw₂, ψ, hψ, hlim₂⟩ := hK.tendsto_subseq fun k ↦
    ⟨hre₂ (φ k), Quadrature.mem_closedStrip_iff.mp (ζ₂ (φ k)).2⟩
  have hlim₁' := hlim₁.comp hψ.tendsto_atTop
  have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ (ψ k) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop.comp (hφ.comp hψ).tendsto_atTop).atTop_add tendsto_const_nhds)
  have heq_w : w₁ = w₂ := by
    have hpt : StripClosure.pt ⟨w₁, Quadrature.mem_closedStrip_iff.mpr hw₁.2⟩ =
        StripClosure.pt ⟨w₂, Quadrature.mem_closedStrip_iff.mpr hw₂.2⟩ := dist_eq_zero.mp
      (tendsto_nhds_unique (((continuous_stripPt d).tendsto _ |>.comp (tendsto_subtype_rng.mpr
        hlim₁')).dist ((continuous_stripPt d).tendsto _ |>.comp (tendsto_subtype_rng.mpr hlim₂)))
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hdp (φ (ψ k))).le) h0))
    cases hpt; rfl
  have hle : η ≤ dist w₁ w₂ :=
    ge_of_tendsto (hlim₁'.dist hlim₂) (Eventually.of_forall fun k ↦ hdζ (φ (ψ k)))
  rw [heq_w, dist_self] at hle; linarith

/-- Uniform equicontinuity of `G ↦ stripVolterraIntegral a b d G` over `‖G‖ ≤ M` on
`StripClosure d`. -/
theorem exists_delta_stripVolterraIntegral_sub_lt {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ∀ {a b : ℝ}, a < b → ∀ {M ε : ℝ}, 0 ≤ M → 0 < ε → ∃ δ > 0,
      ∀ p₁ p₂ : StripClosure d, dist p₁ p₂ < δ →
        ∀ G : StripClosure d → ℂ, IsMemStripHC d G → (∀ q, ‖G q‖ ≤ M) →
          ‖stripVolterraIntegral a b d G p₁ - stripVolterraIntegral a b d G p₂‖ < ε := by
  intro a b hab M ε hM hε
  obtain ⟨C_ep, hCep, hep⟩ := exists_stripVolterraIntegral_endpoint_bound hd0 hdπ
  have hde_cont := continuous_stripClosure_iff.mp (continuous_deProj hab hd0 hdπ)
  let η : ℝ := ε / (4 * C_ep * (M + 1))
  obtain ⟨R₁, hR₁⟩ := hde_cont.2.1 η (by positivity)
  obtain ⟨R₂, hR₂⟩ := hde_cont.2.2 η (by positivity)
  let R : ℝ := max (max R₁ R₂) 0
  have hside_L : ∀ p : StripClosure d, ∀ G, IsMemStripHC d G → (∀ q, ‖G q‖ ≤ M) →
      (p = .left ∨ ∃ ζ : Quadrature.closedStrip d, p = .pt ζ ∧ ζ.1.re ≤ -R) →
      ‖stripVolterraIntegral a b d G p - stripVolterraIntegral a b d G .left‖ < ε / 4 := by
    rintro p G hG hbd (rfl | ⟨ζ, rfl, hre⟩); · simpa using hε
    have h1 := (hep hab hG hbd ζ).1 (hre.trans (by linarith [le_max_right (max R₁ R₂) 0]))
    have hde_lt : ‖Sinc.deTransform a b ζ.1 - a‖ < η := by
      simpa [deProj_pt, deProj_left] using
        hR₁ ζ (hre.trans (by linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]))
    exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) hCep.le) (norm_nonneg _)))
      ((mul_lt_mul_of_pos_left hde_lt (by positivity)).trans_eq
        (by dsimp [η]; field_simp [hCep.ne']))
  have hside_R : ∀ p : StripClosure d, ∀ G, IsMemStripHC d G → (∀ q, ‖G q‖ ≤ M) →
      (p = .right ∨ ∃ ζ : Quadrature.closedStrip d, p = .pt ζ ∧ R ≤ ζ.1.re) →
      ‖stripVolterraIntegral a b d G p - stripVolterraIntegral a b d G .right‖ < ε / 4 := by
    rintro p G hG hbd (rfl | ⟨ζ, rfl, hre⟩); · simpa using hε
    rw [norm_sub_rev]
    have h1 := (hep hab hG hbd ζ).2 ((le_max_right (max R₁ R₂) 0).trans hre)
    have hde_lt : ‖(b : ℂ) - Sinc.deTransform a b ζ.1‖ < η := by
      simpa [deProj_pt, deProj_right, norm_sub_rev] using
        hR₂ ζ ((le_max_right R₁ R₂).trans ((le_max_left (max R₁ R₂) 0).trans hre))
    exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) hCep.le) (norm_nonneg _)))
      ((mul_lt_mul_of_pos_left hde_lt (by positivity)).trans_eq
        (by dsimp [η]; field_simp [hCep.ne']))
  let ramp : StripClosure d → ℂ := fun
    | .left => -1 | .right => 1
    | .pt ζ => (max 0 (min 1 (ζ.1.re + R + 1)) - max 0 (min 1 (R + 1 - ζ.1.re)) : ℝ)
  have hR0 : 0 ≤ R := le_max_right _ _
  have hramp : Continuous ramp := continuous_stripClosure_iff.mpr
    ⟨Complex.continuous_ofReal.comp ((continuous_const.max (continuous_const.min
      (((Complex.continuous_re.comp continuous_subtype_val).add continuous_const).add
        continuous_const))).sub (continuous_const.max (continuous_const.min
          (continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val))))),
     fun _ hε' ↦ ⟨R + 1, fun ζ hζ ↦ by
        simpa [ramp, min_eq_right (by linarith : ζ.1.re + R + 1 ≤ 1),
          max_eq_left (by linarith : ζ.1.re + R + 1 ≤ 0),
          min_eq_left (by linarith : 1 ≤ R + 1 - ζ.1.re)] using hε'⟩,
     fun _ hε' ↦ ⟨R + 1, fun ζ hζ ↦ by
        simpa [ramp, min_eq_right (by linarith : R + 1 - ζ.1.re ≤ 1),
          max_eq_left (by linarith : R + 1 - ζ.1.re ≤ 0),
          min_eq_left (by linarith : 1 ≤ ζ.1.re + R + 1)] using hε'⟩⟩
  obtain ⟨δ_L, hδ_L, hball_L⟩ := Metric.continuous_iff.mp hramp .left (1 / 2) (by norm_num)
  obtain ⟨δ_R, hδ_R, hball_R⟩ := Metric.continuous_iff.mp hramp .right (1 / 2) (by norm_num)
  let δ_side : ℝ := min δ_L δ_R
  have hδ_side : 0 < δ_side := lt_min hδ_L hδ_R
  have hnear_L : ∀ p : StripClosure d, dist p .left < δ_side →
      p = .left ∨ ∃ ζ : Quadrature.closedStrip d, p = .pt ζ ∧ ζ.1.re ≤ -R := fun p hp ↦ by
    have hlt := hball_L p (hp.trans_le (min_le_left _ _))
    cases p with
    | left => exact Or.inl rfl | right => exfalso; norm_num [ramp, dist_eq_norm] at hlt
    | pt ζ =>
      refine Or.inr ⟨ζ, rfl, ?_⟩; by_contra! hgt
      have h2 : max 0 (min 1 (R + 1 - ζ.1.re)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      simp only [ramp, dist_eq_norm, min_eq_left (by linarith : 1 ≤ ζ.1.re + R + 1),
        max_eq_right zero_le_one, sub_neg_eq_add] at hlt
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)] at hlt; linarith
  have hnear_R : ∀ p : StripClosure d, dist p .right < δ_side →
      p = .right ∨ ∃ ζ : Quadrature.closedStrip d, p = .pt ζ ∧ R ≤ ζ.1.re := fun p hp ↦ by
    have hlt := hball_R p (hp.trans_le (min_le_right _ _))
    cases p with
    | left => exfalso; norm_num [ramp, dist_eq_norm] at hlt | right => exact Or.inl rfl
    | pt ζ =>
      refine Or.inr ⟨ζ, rfl, ?_⟩; by_contra! hlt_re
      have h2 : max 0 (min 1 (ζ.1.re + R + 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      simp only [ramp, dist_eq_norm, min_eq_left (by linarith : 1 ≤ R + 1 - ζ.1.re),
        max_eq_right zero_le_one] at hlt
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)] at hlt; linarith
  let R_mid : ℝ := max 0 (-Real.log (δ_side / (8 * (1 + |d|))))
  obtain ⟨B_pt, hB_pt, hlip_all⟩ := exists_lip_stripVolterraIntegral_pt hab hd0 hdπ hM
  obtain ⟨δ_mid, hδ_mid, huc_mid⟩ :=
    exists_dist_lt_of_re_le (d := d) (R := R_mid) (by positivity : 0 < ε / (2 * (2 * B_pt + 1)))
  refine ⟨min (δ_side / 4) δ_mid, lt_min (by positivity) hδ_mid, fun p₁ p₂ hp G hG hbd ↦ ?_⟩
  by_cases hL1 : dist p₁ .left < δ_side / 2
  · have hb1 := hside_L p₁ G hG hbd (hnear_L p₁ (hL1.trans (half_lt_self hδ_side)))
    have hb2 := hside_L p₂ G hG hbd (hnear_L p₂
      (by linarith [dist_triangle p₂ p₁ .left, dist_comm p₂ p₁, hp.trans_le (min_le_left _ _)]))
    linarith [sub_sub_sub_cancel_right (stripVolterraIntegral a b d G p₁)
      (stripVolterraIntegral a b d G p₂) (stripVolterraIntegral a b d G .left) ▸
      norm_sub_le (stripVolterraIntegral a b d G p₁ - stripVolterraIntegral a b d G .left)
        (stripVolterraIntegral a b d G p₂ - stripVolterraIntegral a b d G .left)]
  · by_cases hR1 : dist p₁ .right < δ_side / 2
    · have hb1 := hside_R p₁ G hG hbd (hnear_R p₁ (hR1.trans (half_lt_self hδ_side)))
      have hb2 := hside_R p₂ G hG hbd (hnear_R p₂
        (by linarith [dist_triangle p₂ p₁ .right, dist_comm p₂ p₁, hp.trans_le (min_le_left _ _)]))
      linarith [sub_sub_sub_cancel_right (stripVolterraIntegral a b d G p₁)
        (stripVolterraIntegral a b d G p₂) (stripVolterraIntegral a b d G .right) ▸
        norm_sub_le (stripVolterraIntegral a b d G p₁ - stripVolterraIntegral a b d G .right)
          (stripVolterraIntegral a b d G p₂ - stripVolterraIntegral a b d G .right)]
    · push Not at hL1 hR1
      have hlog : ∀ {u : ℝ}, δ_side / (8 * (1 + |d|)) ≤ Real.exp u → -u ≤ R_mid :=
        fun {u} hu ↦ by
          linarith [Real.log_exp u ▸ Real.log_le_log (by positivity) hu,
            le_max_right (0 : ℝ) (-Real.log (δ_side / (8 * (1 + |d|))))]
      have hfar : ∀ p : StripClosure d, δ_side / 4 ≤ dist p .left →
          δ_side / 4 ≤ dist p .right →
          ∃ ζ : Quadrature.closedStrip d, p = .pt ζ ∧ |ζ.1.re| ≤ R_mid := fun p hpL hpR ↦ by
        cases p with
        | left => exfalso; rw [dist_self] at hpL; linarith
        | right => exfalso; rw [dist_self] at hpR; linarith
        | pt ζ =>
          refine ⟨ζ, rfl, abs_le.mpr ⟨?_, ?_⟩⟩
          · rcases le_total ζ.1.re 0 with h0 | h0
            · have hpL' : δ_side / 4 ≤ dist (stripPt d ζ) .left := by rw [stripPt_eq]; exact hpL
              exact neg_le.mp (hlog ((div_le_iff₀ (by positivity)).mpr
                (by linarith [hpL', dist_stripPt_left_le h0])))
            · linarith [le_max_left (0 : ℝ) (-Real.log (δ_side / (8 * (1 + |d|))))]
          · rcases le_total 0 ζ.1.re with h0 | h0
            · have hpR' : δ_side / 4 ≤ dist (stripPt d ζ) .right := by rw [stripPt_eq]; exact hpR
              have h := hlog (u := -ζ.1.re) ((div_le_iff₀ (by positivity)).mpr
                (by linarith [hpR', dist_stripPt_right_le h0]))
              rwa [neg_neg] at h
            · linarith [le_max_left (0 : ℝ) (-Real.log (δ_side / (8 * (1 + |d|))))]
      obtain ⟨ζ₁, rfl, hre₁⟩ := hfar p₁ (by linarith) (by linarith)
      obtain ⟨ζ₂, rfl, hre₂⟩ := hfar p₂
        (by linarith [dist_triangle (.pt ζ₁) p₂ .left, hp.trans_le (min_le_left _ _)])
        (by linarith [dist_triangle (.pt ζ₁) p₂ .right, hp.trans_le (min_le_left _ _)])
      have hdist_ζ := huc_mid ζ₁ ζ₂ hre₁ hre₂ (hp.trans_le (min_le_right _ _))
      have hsum_lt : |ζ₁.1.re - ζ₂.1.re| + |ζ₁.1.im - ζ₂.1.im| < ε / (2 * B_pt + 1) := by
        rw [dist_eq_norm] at hdist_ζ; rw [← Complex.sub_re, ← Complex.sub_im]
        linarith [Complex.abs_re_le_norm (ζ₁.1 - ζ₂.1), Complex.abs_im_le_norm (ζ₁.1 - ζ₂.1),
          mul_lt_mul_of_pos_left hdist_ζ zero_lt_two,
          show 2 * (ε / (2 * (2 * B_pt + 1))) = ε / (2 * B_pt + 1) by field_simp]
      exact (hlip_all G hG hbd ζ₁ ζ₂).trans_lt ((mul_le_mul_of_nonneg_left hsum_lt.le
        hB_pt.le).trans_lt ((mul_lt_mul_of_pos_right (by linarith) (div_pos hε
          (by positivity))).trans_eq (mul_div_cancel₀ ε (by positivity))))

/-! ### 3. Bivariate Operators `volterraStripCLM` and `fredholmStripCLM` -/

private lemma uniform_taylor_first_order_strip {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {z₀ : ℂ} {r K : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall z₀ (2 * r) ⊆ U)
    (hbound : ∀ ζ ∈ Metric.closedBall z₀ (2 * r), ‖f ζ‖ ≤ K) :
    (∀ ζ ∈ Metric.closedBall z₀ r, ‖deriv f ζ‖ ≤ K / r) ∧
      ∀ z ∈ Metric.ball z₀ (r / 2),
        ‖f z - f z₀ - deriv f z₀ * (z - z₀)‖ ≤ (2 * K / r ^ 2) * ‖z - z₀‖ ^ 2 := by
  have hK0 : 0 ≤ K :=
    (norm_nonneg (f z₀)).trans (hbound z₀ (Metric.mem_closedBall_self (by positivity)))
  have hd1 : ∀ ζ ∈ Metric.closedBall z₀ r, ‖deriv f ζ‖ ≤ K / r := fun ζ hζ ↦ by
    rw [← Complex.cderiv_eq_deriv hU hf hr fun w hw ↦ hball
      (by rw [Metric.mem_closedBall] at hw hζ ⊢; linarith [dist_triangle w ζ z₀])]
    exact Complex.norm_cderiv_le hr fun w hw ↦ hbound w (by
      have hwc := Metric.sphere_subset_closedBall hw
      rw [Metric.mem_closedBall] at hwc hζ ⊢; linarith [dist_triangle w ζ z₀])
  refine ⟨hd1, fun z hz ↦ ?_⟩
  have hdf : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hd2 : ∀ ζ ∈ Metric.ball z₀ (r / 2), ‖deriv (deriv f) ζ‖ ≤ 2 * K / r ^ 2 := fun ζ hζ ↦ by
    have hsub : Metric.closedBall ζ (r / 2) ⊆ Metric.closedBall z₀ r := fun w hw ↦ by
      rw [Metric.mem_closedBall] at hw ⊢; rw [Metric.mem_ball] at hζ
      linarith [dist_triangle w ζ z₀]
    rw [← Complex.cderiv_eq_deriv hU hdf (half_pos hr)
      (hsub.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hball))]
    exact (Complex.norm_cderiv_le (half_pos hr) (M := K / r) fun w hw ↦
      hd1 w (hsub (Metric.sphere_subset_closedBall hw))).trans_eq (by field_simp [hr.ne'])
  set ρ : ℝ := ‖z - z₀‖
  have hsub_ρ : Metric.closedBall z₀ ρ ⊆ Metric.ball z₀ (r / 2) := fun w hw ↦ by
    rw [Metric.mem_closedBall] at hw; rw [Metric.mem_ball]
    linarith [show ρ < r / 2 by simpa [ρ, dist_eq_norm] using hz]
  have hsub_U : ∀ w ∈ Metric.ball z₀ (r / 2), w ∈ U := fun w hw ↦ hball
    ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))) hw)
  have hd_diff : ∀ ζ ∈ Metric.closedBall z₀ ρ, ‖deriv f ζ - deriv f z₀‖ ≤ (2 * K / r ^ 2) * ρ :=
    fun ζ hζ ↦ (Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := Metric.ball z₀ (r / 2))
      (fun w hw ↦ hdf.differentiableAt (hU.mem_nhds (hsub_U w hw))) hd2 (convex_ball z₀ (r / 2))
      (Metric.mem_ball_self (half_pos hr)) (hsub_ρ hζ)).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hζ) (by positivity))
  let φ : ℂ → ℂ := fun ζ ↦ f ζ - deriv f z₀ * (ζ - z₀)
  have hφ_diff : ∀ ζ ∈ Metric.closedBall z₀ ρ, HasDerivAt φ (deriv f ζ - deriv f z₀) ζ :=
    fun ζ hζ ↦ (hf.differentiableAt (hU.mem_nhds (hsub_U ζ (hsub_ρ hζ)))).hasDerivAt.sub
      (by simpa [mul_one] using ((hasDerivAt_id ζ).sub_const z₀).const_mul (deriv f z₀))
  rw [← (show φ z - φ z₀ = f z - f z₀ - deriv f z₀ * (z - z₀) by dsimp [φ]; ring)]
  exact (Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := Metric.closedBall z₀ ρ)
    (x := z₀) (y := z) (fun ζ hζ ↦ (hφ_diff ζ hζ).differentiableAt)
    (fun ζ hζ ↦ by rw [(hφ_diff ζ hζ).deriv]; exact hd_diff ζ hζ) (convex_closedBall z₀ ρ)
    (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [Metric.mem_closedBall, dist_eq_norm, ρ])).trans_eq (by dsimp [ρ]; ring)

private lemma hasDerivAt_of_quadratic_remainder_strip {f : ℂ → ℂ} {z₀ f' : ℂ} {r C : ℝ}
    (hr : 0 < r)
    (hrem : ∀ z ∈ Metric.ball z₀ r, ‖f z - f z₀ - (z - z₀) * f'‖ ≤ C * ‖z - z₀‖ ^ 2) :
    HasDerivAt f f' z₀ := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using
    (((continuous_id.sub (continuous_const (y := z₀))).norm).tendsto z₀).const_mul C)
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
  rw [Real.norm_of_nonneg (by positivity), smul_eq_mul]
  by_cases hzz : z = z₀
  · subst hzz; simp
  · have hpos : 0 < ‖z - z₀‖ := norm_sub_pos_iff.mpr hzz
    exact (mul_le_mul_of_nonneg_left (hrem z hz) (inv_nonneg.mpr hpos.le)).trans_eq
      (by field_simp [hpos.ne'])

private lemma isMemStripHC_deriv_kernel_left {d : ℝ} (hd0 : 0 < d)
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformDEKernelHC d k)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ Quadrature.openStrip d) :
    IsMemStripHC d (fun q ↦ deriv (fun w ↦ stripEval (fun p ↦ k p q) w) ζ₀) ∧
      ∃ r > 0, ∃ K ≥ 0, Metric.ball ζ₀ (r / 2) ⊆ Quadrature.openStrip d ∧
        ∀ q : StripClosure d, ∀ ζ ∈ Metric.ball ζ₀ (r / 2),
          ‖stripEval (fun p ↦ k p q) ζ - stripEval (fun p ↦ k p q) ζ₀ -
              deriv (fun w ↦ stripEval (fun p ↦ k p q) w) ζ₀ * (ζ - ζ₀)‖ ≤
            (2 * K / r ^ 2) * ‖ζ - ζ₀‖ ^ 2 := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  obtain ⟨r0, _, hball0⟩ := Metric.isOpen_iff.mp (Quadrature.isOpen_openStrip d) ζ₀ hζ₀
  let r : ℝ := r0 / 3; have hr : 0 < r := by dsimp [r]; positivity
  have hball2r : Metric.closedBall ζ₀ (2 * r) ⊆ Quadrature.openStrip d :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball0
  have hballr_cl : ∀ ζ ∈ Metric.closedBall ζ₀ r, ζ ∈ Quadrature.closedStrip d := fun _ hζ ↦
    Quadrature.openStrip_subset_closedStrip d
      (hball2r (Metric.closedBall_subset_closedBall (by linarith) hζ))
  obtain ⟨K, hK0, hK⟩ := hk.exists_norm_le hd0
  have htay : ∀ q : StripClosure d, ∀ ζ ∈ Metric.ball ζ₀ (r / 2),
      ‖stripEval (fun p ↦ k p q) ζ - stripEval (fun p ↦ k p q) ζ₀ -
          deriv (fun w ↦ stripEval (fun p ↦ k p q) w) ζ₀ * (ζ - ζ₀)‖ ≤
        (2 * K / r ^ 2) * ‖ζ - ζ₀‖ ^ 2 := fun q ↦
    (uniform_taylor_first_order_strip (Quadrature.isOpen_openStrip d)
      (hk.isMemStripHC_left q).differentiableOn hr hball2r fun w hw ↦ by
        rw [stripEval_of_mem _ (Quadrature.openStrip_subset_closedStrip d (hball2r hw))]
        exact hK _ q).2
  have hderiv_cont : Continuous (fun q ↦ deriv (fun w ↦ stripEval (fun p ↦ k p q) w) ζ₀) := by
    rw [show (fun q ↦ deriv (fun w ↦ stripEval (fun p ↦ k p q) w) ζ₀) =
        fun q ↦ Complex.cderiv r (fun w ↦ stripEval (fun p ↦ k p q) w) ζ₀ from funext fun q ↦
      (Complex.cderiv_eq_deriv (Quadrature.isOpen_openStrip d)
        (hk.isMemStripHC_left q).differentiableOn hr
        ((Metric.closedBall_subset_closedBall (by linarith)).trans hball2r)).symm,
      Metric.continuous_iff]
    intro q₁ ε hε
    obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hk.continuous_uncurry) (ε * r / 2)
        (by positivity)
    refine ⟨δ, hδ, fun q₂ hq ↦ ?_⟩; rw [dist_eq_norm]
    have hsph : ∀ ζ ∈ Metric.sphere ζ₀ r,
        ‖stripEval (fun p ↦ k p q₂) ζ - stripEval (fun p ↦ k p q₁) ζ‖ < ε * r := fun ζ hζ ↦ by
      have hζc := hballr_cl ζ (Metric.sphere_subset_closedBall hζ)
      rw [stripEval_of_mem _ hζc, stripEval_of_mem _ hζc]
      have hle : ‖k (.pt ⟨ζ, hζc⟩) q₂ - k (.pt ⟨ζ, hζc⟩) q₁‖ < ε * r / 2 := by
        rw [← dist_eq_norm]; exact huc_δ (by simpa [Prod.dist_eq, hδ] using hq :
          dist ((StripClosure.pt ⟨ζ, hζc⟩ : StripClosure d), q₂)
            ((StripClosure.pt ⟨ζ, hζc⟩ : StripClosure d), q₁) < δ)
      linarith [mul_pos hε hr]
    have hcont : ∀ q : StripClosure d,
        ContinuousOn (fun ζ ↦ stripEval (fun p ↦ k p q) ζ) (Metric.sphere ζ₀ r) := fun q ↦
      (continuousOn_stripEval_closedStrip (hk.isMemStripHC_left q).continuous).mono fun _ hζ ↦
        hballr_cl _ (Metric.sphere_subset_closedBall hζ)
    simpa [mul_div_cancel_right₀ _ hr.ne'] using
      Complex.norm_cderiv_sub_lt hr hsph (hcont q₂) (hcont q₁)
  have hdiff_q : DifferentiableOn ℂ (stripEval (fun q ↦
      deriv (fun w ↦ stripEval (fun p ↦ k p q) w) ζ₀)) (Quadrature.openStrip d) := by
    let step : ℕ → ℝ := fun n ↦ (r / 2) / ((n : ℝ) + 2)
    have hstep_pos : ∀ n : ℕ, 0 < step n := fun n ↦ by dsimp [step]; positivity
    have hball_h : ∀ n : ℕ, ζ₀ + (step n : ℂ) ∈ Metric.ball ζ₀ (r / 2) := fun n ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hstep_pos n)]
      exact div_lt_self (half_pos hr) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hn_cl : ∀ n : ℕ, ζ₀ + (step n : ℂ) ∈ Quadrature.closedStrip d := fun n ↦
      hballr_cl _ ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))) (hball_h n))
    let Q : ℕ → ℂ → ℂ := fun n w ↦ (stripEval (fun q ↦
      k (.pt ⟨ζ₀ + (step n : ℂ), hn_cl n⟩) q) w - stripEval (fun q ↦
        k (.pt ⟨ζ₀, Quadrature.openStrip_subset_closedStrip d hζ₀⟩) q) w) / (step n : ℂ)
    have hunif_Q : TendstoUniformlyOn Q (stripEval (fun q ↦
        deriv (fun w ↦ stripEval (fun p ↦ k p q) w) ζ₀)) atTop (Quadrature.openStrip d) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro η hη
      have hinv : Tendsto step atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Tendsto (fun n : ℕ ↦ (2 * K / r ^ 2) * step n) atTop (𝓝 0) := by
        simpa [mul_zero] using hinv.const_mul (2 * K / r ^ 2)
      filter_upwards [(Metric.tendsto_nhds.mp hlim) η hη] with n hn w hw
      have hwc := Quadrature.openStrip_subset_closedStrip d hw
      have hrem := htay (.pt ⟨w, hwc⟩) (ζ₀ + (step n : ℂ)) (hball_h n)
      rw [stripEval_of_mem _ (hn_cl n),
        stripEval_of_mem _ (Quadrature.openStrip_subset_closedStrip d hζ₀), add_sub_cancel_left,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hstep_pos n)] at hrem
      have hne : (step n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hstep_pos n).ne'
      have hQ_sub : stripEval (fun q ↦ deriv (fun z ↦ stripEval (fun p ↦ k p q) z) ζ₀) w -
            Q n w = -(k (.pt ⟨ζ₀ + (step n : ℂ), hn_cl n⟩) (.pt ⟨w, hwc⟩) -
              k (.pt ⟨ζ₀, Quadrature.openStrip_subset_closedStrip d hζ₀⟩) (.pt ⟨w, hwc⟩) -
              deriv (fun z ↦ stripEval (fun p ↦ k p (.pt ⟨w, hwc⟩)) z) ζ₀ * (step n : ℂ)) /
            (step n : ℂ) := by
        dsimp [Q]; rw [stripEval_of_mem _ hwc, stripEval_of_mem _ hwc, stripEval_of_mem _ hwc]
        field_simp [hne]; ring
      rw [dist_eq_norm, hQ_sub, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hstep_pos n)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
      exact ((div_le_iff₀ (hstep_pos n)).mpr (hrem.trans_eq (by ring))).trans_lt hn
    exact hunif_Q.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n ↦
      ((hk.isMemStripHC_right _).differentiableOn.sub
        (hk.isMemStripHC_right _).differentiableOn).div_const _) (Quadrature.isOpen_openStrip d)
  exact ⟨IsMemStripHC.mk hdiff_q hderiv_cont, r, hr, K, hK0,
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
      hball2r, htay⟩

private lemma continuous_uncurry_stripVolterraIntegral_kernel {a b d : ℝ} (hab : a < b)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {k : StripClosure d → StripClosure d → ℂ}
    (hk : IsUniformDEKernelHC d k) (u : StripHCSpace d) :
    Continuous (fun pq : StripClosure d × StripClosure d ↦
      stripVolterraIntegral a b d (fun q ↦ k pq.1 q * (u : StripClosure d →ᵇ ℂ) q) pq.2) := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  obtain ⟨C, hC, hnorm_v⟩ := exists_norm_stripVolterraIntegral_le hd0 hdπ
  rw [Metric.continuous_iff]; intro ⟨p₀, q₀⟩ ε hε; have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨δ₁, hδ₁, huc_δ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hk.continuous_uncurry)
    (ε / (2 * (C * (b - a) * (‖u‖ + 1)))) (div_pos hε (by positivity))
  have hG₀ : IsMemStripHC d (fun q ↦ k p₀ q * (u : StripClosure d →ᵇ ℂ) q) :=
    (hk.isMemStripHC_right p₀).mul (isMemStripHC_coe u)
  obtain ⟨δ₂, hδ₂, hv0⟩ := Metric.continuous_iff.mp
    (continuous_stripVolterraIntegral hab hd0 hdπ hG₀) q₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨p, q⟩ hpq ↦ ?_⟩; rw [dist_eq_norm]
  have hp : dist p p₀ < δ₁ := (le_max_left _ _).trans_lt (hpq.trans_le (min_le_left _ _))
  have h1 : ‖stripVolterraIntegral a b d (fun r ↦ k p r * (u : StripClosure d →ᵇ ℂ) r) q -
      stripVolterraIntegral a b d (fun r ↦ k p₀ r * (u : StripClosure d →ᵇ ℂ) r) q‖ < ε / 2 := by
    rw [← stripVolterraIntegral_sub hab hd0 hdπ ((hk.isMemStripHC_right p).mul (isMemStripHC_coe u))
        hG₀ q, ← show (fun r ↦ (k p r - k p₀ r) * (u : StripClosure d →ᵇ ℂ) r) =
          (fun r ↦ k p r * (u : StripClosure d →ᵇ ℂ) r) -
            (fun r ↦ k p₀ r * (u : StripClosure d →ᵇ ℂ) r) from funext fun _ ↦ sub_mul _ _ _]
    have hb := hnorm_v hab (((hk.isMemStripHC_right p).sub (hk.isMemStripHC_right p₀)).mul
      (isMemStripHC_coe u)) (M := ε / (2 * (C * (b - a) * (‖u‖ + 1))) * ‖u‖) (by positivity)
      (fun r ↦ by
        rw [norm_mul]; dsimp only [Pi.sub_apply]
        exact mul_le_mul (by rw [← dist_eq_norm]; exact (huc_δ (by
          simpa [Prod.dist_eq, hδ₁] using hp : dist (p, r) (p₀, r) < δ₁)).le)
          ((u : StripClosure d →ᵇ ℂ).norm_coe_le_norm r) (norm_nonneg _) (by positivity)) q
    exact hb.trans_lt (((mul_lt_mul_of_pos_left ((div_lt_one (by positivity : 0 < ‖u‖ + 1)).mpr
      (by linarith)) (half_pos hε)).trans_eq (mul_one _)).trans_eq' (by
        field_simp [hC.ne', hba.ne', show ‖u‖ + 1 ≠ 0 by positivity]))
  have h2 : ‖stripVolterraIntegral a b d (fun r ↦ k p₀ r * (u : StripClosure d →ᵇ ℂ) r) q -
      stripVolterraIntegral a b d (fun r ↦ k p₀ r * (u : StripClosure d →ᵇ ℂ) r) q₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hv0 q ((le_max_right _ _).trans_lt (hpq.trans_le (min_le_right _ _)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)

private lemma norm_stripVolterraIntegral_taylor_rem_le {a b d C r K : ℝ} (hab : a < b)
    (hd0 : 0 < d) (hK0 : 0 ≤ K) (hC : ∀ {a' b' : ℝ} {G : StripClosure d → ℂ},
      a' < b' → IsMemStripHC d G → ∀ {M : ℝ}, 0 ≤ M → (∀ p, ‖G p‖ ≤ M) → ∀ p,
        ‖stripVolterraIntegral a' b' d G p‖ ≤ C * (b' - a') * M)
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformDEKernelHC d k) (u : StripHCSpace d)
    {ζ₀ ζ : ℂ} (hζ₀ : ζ₀ ∈ Quadrature.openStrip d) (hζ_open : ζ ∈ Quadrature.openStrip d)
    (hζ : ζ ∈ Metric.ball ζ₀ (r / 2))
    (hdk_hc : IsMemStripHC d (fun q ↦ deriv (fun w ↦ stripEval (fun p ↦ k p q) w) ζ₀))
    (htay : ∀ q : StripClosure d, ∀ w ∈ Metric.ball ζ₀ (r / 2),
      ‖stripEval (fun p ↦ k p q) w - stripEval (fun p ↦ k p q) ζ₀ -
          deriv (fun z ↦ stripEval (fun p ↦ k p q) z) ζ₀ * (w - ζ₀)‖ ≤
        (2 * K / r ^ 2) * ‖w - ζ₀‖ ^ 2) (hdπ : d < Real.pi / 2) (p : StripClosure d) :
    ‖stripVolterraIntegral a b d (fun q ↦ k (.pt ⟨ζ, Quadrature.openStrip_subset_closedStrip d
        hζ_open⟩) q * (u : StripClosure d →ᵇ ℂ) q) p - stripVolterraIntegral a b d
        (fun q ↦ k (.pt ⟨ζ₀, Quadrature.openStrip_subset_closedStrip d hζ₀⟩) q *
          (u : StripClosure d →ᵇ ℂ) q) p - (ζ - ζ₀) * stripVolterraIntegral a b d
        (fun q ↦ deriv (fun w ↦ stripEval (fun p' ↦ k p' q) w) ζ₀ *
          (u : StripClosure d →ᵇ ℂ) q) p‖ ≤
      (C * (b - a) * (2 * K / r ^ 2 * ‖u‖)) * ‖ζ - ζ₀‖ ^ 2 := by
  have hζ_cl := Quadrature.openStrip_subset_closedStrip d hζ_open
  have hζ₀_cl := Quadrature.openStrip_subset_closedStrip d hζ₀
  let Dq := fun q ↦ deriv (fun w ↦ stripEval (fun p' ↦ k p' q) w) ζ₀
  let G_rem := fun q ↦
    (k (.pt ⟨ζ, hζ_cl⟩) q - k (.pt ⟨ζ₀, hζ₀_cl⟩) q - (ζ - ζ₀) * Dq q) * (u : StripClosure d →ᵇ ℂ) q
  have hGζ := (hk.isMemStripHC_right (.pt ⟨ζ, hζ_cl⟩)).mul (isMemStripHC_coe u)
  have hG₀ := (hk.isMemStripHC_right (.pt ⟨ζ₀, hζ₀_cl⟩)).mul (isMemStripHC_coe u)
  rw [← stripVolterraIntegral_smul a b d (ζ - ζ₀) (fun q ↦ Dq q * (u : StripClosure d →ᵇ ℂ) q) p,
    ← stripVolterraIntegral_sub hab hd0 hdπ hGζ hG₀ p, ← stripVolterraIntegral_sub hab hd0 hdπ
      (hGζ.sub hG₀) ((hdk_hc.mul (isMemStripHC_coe u)).smul (ζ - ζ₀)) p,
    show (fun q ↦ k (.pt ⟨ζ, hζ_cl⟩) q * (u : StripClosure d →ᵇ ℂ) q) -
        (fun q ↦ k (.pt ⟨ζ₀, hζ₀_cl⟩) q * (u : StripClosure d →ᵇ ℂ) q) -
        (fun q ↦ (ζ - ζ₀) * (Dq q * (u : StripClosure d →ᵇ ℂ) q)) =
      G_rem from funext fun _ ↦ by dsimp [G_rem]; ring]
  exact (hC hab ((((hk.isMemStripHC_right _).sub (hk.isMemStripHC_right _)).sub
    (hdk_hc.smul (ζ - ζ₀))).mul (isMemStripHC_coe u)) (M := 2 * K / r ^ 2 * ‖ζ - ζ₀‖ ^ 2 * ‖u‖)
    (by positivity) (fun q ↦ by
      dsimp [G_rem]; rw [norm_mul]; have hrem_q := htay q ζ hζ
      rw [stripEval_of_mem _ hζ_cl, stripEval_of_mem _ hζ₀_cl, mul_comm (Dq q)] at hrem_q
      exact mul_le_mul hrem_q ((u : StripClosure d →ᵇ ℂ).norm_coe_le_norm q) (norm_nonneg _)
        (by positivity)) p).trans_eq (by ring)

private lemma norm_stripVolterraIntegral_kernel_mul_le {a b d C K : ℝ} (hab : a < b)
    (hK0 : 0 ≤ K) (hC : ∀ {a' b' : ℝ} {G : StripClosure d → ℂ},
      a' < b' → IsMemStripHC d G → ∀ {M : ℝ}, 0 ≤ M → (∀ p, ‖G p‖ ≤ M) → ∀ p,
        ‖stripVolterraIntegral a' b' d G p‖ ≤ C * (b' - a') * M)
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformDEKernelHC d k)
    (hK : ∀ p q, ‖k p q‖ ≤ K) (u : StripHCSpace d) (p q : StripClosure d) :
    ‖stripVolterraIntegral a b d (fun r ↦ k p r * (u : StripClosure d →ᵇ ℂ) r) q‖ ≤
      C * (b - a) * K * ‖u‖ :=
  (hC hab ((hk.isMemStripHC_right p).mul (isMemStripHC_coe u)) (M := K * ‖u‖) (by positivity)
    (fun r ↦ by
      rw [norm_mul]; exact mul_le_mul (hK p r) ((u : StripClosure d →ᵇ ℂ).norm_coe_le_norm r)
        (norm_nonneg _) hK0) q).trans_eq (by ring)

private lemma isMemStripHC_volterraStripCLM_raw {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (u : StripHCSpace d) :
    IsMemStripHC d
      (fun p ↦ stripVolterraIntegral a b d (fun q ↦ k₁ p q * (u : StripClosure d →ᵇ ℂ) q) p) := by
  obtain ⟨C, _, hnorm_v⟩ := exists_norm_stripVolterraIntegral_le hd0 hdπ
  let V := fun p₁ p₂ ↦
    stripVolterraIntegral a b d (fun q ↦ k₁ p₁ q * (u : StripClosure d →ᵇ ℂ) q) p₂
  refine IsMemStripHC.mk (fun ζ₀ hζ₀ ↦ ?_)
    ((continuous_uncurry_stripVolterraIntegral_kernel hab hd0 hdπ hk₁ u).comp
      (continuous_id.prodMk continuous_id))
  obtain ⟨hdk_hc, r, hr, K, hK0, hball_sub, htay⟩ := isMemStripHC_deriv_kernel_left hd0 hk₁ hζ₀
  let G₀ := fun q ↦ k₁ (.pt ⟨ζ₀, Quadrature.openStrip_subset_closedStrip d hζ₀⟩) q *
    (u : StripClosure d →ᵇ ℂ) q
  let I_d := stripVolterraIntegral a b d
    (fun q ↦ deriv (fun w ↦ stripEval (fun p ↦ k₁ p q) w) ζ₀ * (u : StripClosure d →ᵇ ℂ) q)
  have hG₀ : IsMemStripHC d G₀ := (hk₁.isMemStripHC_right _).mul (isMemStripHC_coe u)
  have hId_cont : ContinuousAt (stripEval I_d) ζ₀ :=
    (continuousOn_stripEval_closedStrip (continuous_stripVolterraIntegral hab hd0 hdπ
      (hdk_hc.mul (isMemStripHC_coe u)))).continuousAt (Filter.mem_of_superset
        ((Quadrature.isOpen_openStrip d).mem_nhds hζ₀) (Quadrature.openStrip_subset_closedStrip d))
  let f' := stripEval G₀ ζ₀ * Sinc.deComplexDeriv a b ζ₀ + stripEval I_d ζ₀
  have hV_deriv : HasDerivAt (stripEval (fun p ↦ V p p)) f' ζ₀ := by
    rw [hasDerivAt_iff_tendsto]
    have h1 := hasDerivAt_iff_tendsto.mp (hasDerivAt_stripVolterraIntegral hab hd0 hdπ hG₀ hζ₀)
    simp only [smul_eq_mul] at h1
    have h2 : Tendsto (fun ζ : ℂ ↦ ‖stripEval I_d ζ - stripEval I_d ζ₀‖) (𝓝 ζ₀) (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_norm_sub_tendsto_zero.mp hId_cont.tendsto
    have h0 : Tendsto (fun ζ : ℂ ↦ ‖ζ - ζ₀‖) (𝓝 ζ₀) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := ζ₀))).norm).tendsto ζ₀
    have hsum : Tendsto (fun ζ : ℂ ↦
        ‖ζ - ζ₀‖⁻¹ * ‖stripEval (stripVolterraIntegral a b d G₀) ζ -
          stripEval (stripVolterraIntegral a b d G₀) ζ₀ -
          (ζ - ζ₀) * (stripEval G₀ ζ₀ * Sinc.deComplexDeriv a b ζ₀)‖ +
        ‖stripEval I_d ζ - stripEval I_d ζ₀‖ +
        (C * (b - a) * (2 * K / r ^ 2 * ‖u‖)) * ‖ζ - ζ₀‖) (𝓝 ζ₀) (𝓝 0) := by
      simpa only [add_zero, mul_zero] using
        (h1.add h2).add (h0.const_mul (C * (b - a) * (2 * K / r ^ 2 * ‖u‖)))
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [Metric.ball_mem_nhds ζ₀ (half_pos hr)] with ζ hζ
    rw [Real.norm_of_nonneg (by positivity), smul_eq_mul]
    by_cases hzz : ζ = ζ₀
    · subst hzz; simp
    · have hpos : 0 < ‖ζ - ζ₀‖ := norm_sub_pos_iff.mpr hzz
      have hζ_cl := Quadrature.openStrip_subset_closedStrip d (hball_sub hζ)
      have hζ₀_cl := Quadrature.openStrip_subset_closedStrip d hζ₀
      have hrem_int : ‖stripEval (fun p ↦ V p p) ζ - stripEval (stripVolterraIntegral a b d G₀) ζ -
          (ζ - ζ₀) * stripEval I_d ζ‖ ≤ (C * (b - a) * (2 * K / r ^ 2 * ‖u‖)) * ‖ζ - ζ₀‖ ^ 2 := by
        rw [stripEval_of_mem (fun p ↦ V p p) hζ_cl,
          stripEval_of_mem (stripVolterraIntegral a b d G₀) hζ_cl, stripEval_of_mem I_d hζ_cl]
        exact norm_stripVolterraIntegral_taylor_rem_le hab hd0 hK0 hnorm_v hk₁ u hζ₀
          (hball_sub hζ) hζ hdk_hc htay hdπ (.pt ⟨ζ, hζ_cl⟩)
      have hsplit : stripEval (fun p ↦ V p p) ζ - stripEval (fun p ↦ V p p) ζ₀ - (ζ - ζ₀) * f' =
          (stripEval (stripVolterraIntegral a b d G₀) ζ -
            stripEval (stripVolterraIntegral a b d G₀) ζ₀ -
            (ζ - ζ₀) * (stripEval G₀ ζ₀ * Sinc.deComplexDeriv a b ζ₀)) +
          (ζ - ζ₀) * (stripEval I_d ζ - stripEval I_d ζ₀) +
          (stripEval (fun p ↦ V p p) ζ - stripEval (stripVolterraIntegral a b d G₀) ζ -
            (ζ - ζ₀) * stripEval I_d ζ) := by
        rw [stripEval_of_mem (fun p ↦ V p p) hζ₀_cl,
          stripEval_of_mem (stripVolterraIntegral a b d G₀) hζ₀_cl]; dsimp [f']; ring
      have htri := hsplit ▸ (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add_right (by rw [norm_mul]) _)) hrem_int)
      exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hpos.le)).trans_eq
        (by field_simp [hpos.ne'])
  exact hV_deriv.differentiableAt.differentiableWithinAt

/-- Continuous linear DE Riemann-surface Volterra integral operator on `StripHCSpace d`. -/
noncomputable def volterraStripCLM {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₁ : StripClosure d → StripClosure d → ℂ} (hk₁ : IsUniformDEKernelHC d k₁) :
    StripHCSpace d →L[ℂ] StripHCSpace d :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u ↦ mkStripHCSpace hd0 (isMemStripHC_volterraStripCLM_raw hab hd0 hdπ hk₁ u)
      map_add' := fun u v ↦ stripHCSpace_ext fun p ↦ by
        simp only [mkStripHCSpace_apply, Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
        rw [show (fun q ↦ k₁ p q * ((u : StripClosure d →ᵇ ℂ) q + (v : StripClosure d →ᵇ ℂ) q)) =
            (fun q ↦ k₁ p q * (u : StripClosure d →ᵇ ℂ) q) +
              (fun q ↦ k₁ p q * (v : StripClosure d →ᵇ ℂ) q) from funext fun _ ↦ mul_add _ _ _,
          stripVolterraIntegral_add hab hd0 hdπ
            ((hk₁.isMemStripHC_right p).mul (isMemStripHC_coe u))
            ((hk₁.isMemStripHC_right p).mul (isMemStripHC_coe v)) p]
      map_smul' := fun c u ↦ stripHCSpace_ext fun p ↦ by
        simp only [RingHom.id_apply, mkStripHCSpace_apply, Submodule.coe_smul, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        rw [show (fun q ↦ k₁ p q * (c * (u : StripClosure d →ᵇ ℂ) q)) =
            fun q ↦ c * (k₁ p q * (u : StripClosure d →ᵇ ℂ) q) from funext fun _ ↦ by ring,
          stripVolterraIntegral_smul] }
    (by obtain ⟨K, hK0, hK⟩ := hk₁.exists_norm_le hd0
        obtain ⟨C, _, hnorm_v⟩ := exists_norm_stripVolterraIntegral_le hd0 hdπ
        exact ⟨C * (b - a) * K, fun u ↦ norm_mkStripHCSpace_le hd0 _
          (by have := sub_pos.mpr hab; positivity)
          fun p ↦ norm_stripVolterraIntegral_kernel_mul_le hab hK0 hnorm_v hk₁ hK u p p⟩)

@[simp] theorem volterraStripCLM_apply {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (u : StripHCSpace d) (p : StripClosure d) :
    (volterraStripCLM hab hd0 hdπ hk₁ u : StripClosure d →ᵇ ℂ) p =
      stripVolterraIntegral a b d (fun q ↦ k₁ p q * (u : StripClosure d →ᵇ ℂ) q) p := by
  unfold volterraStripCLM; change (mkStripHCSpace hd0 _ : StripClosure d →ᵇ ℂ) p = _
  rw [mkStripHCSpace_apply]

/-- Restriction compatibility between `volterraStripCLM` and `volterraOpIcc`. -/
theorem restrictDEIccCLM_volterraStripCLM {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₁ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (u : StripHCSpace d) :
    restrictDEIccCLM hab hd0.le (volterraStripCLM hab hd0 hdπ hk₁ u) =
      volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
        (hk₁.continuousOn_restrictDEKernel hab hd0.le) (restrictDEIccCLM hab hd0.le u) := by
  ext t; rw [restrictDEIccCLM_apply, volterraStripCLM_apply, volterraOpIcc_apply,
    stripVolterraIntegral_deRealEmbed_eq hab hd0 hdπ
      ((hk₁.isMemStripHC_right _).mul (isMemStripHC_coe u)) t]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsIcc : s ∈ Set.Icc a b := (Set.uIcc_of_le t.2.1 ▸ hs) |> Set.Icc_subset_Icc_right t.2.2
  rw [Set.projIcc_of_mem hab.le hsIcc, restrictDEKernel_eq hab hd0.le k₁ t ⟨s, hsIcc⟩,
    restrictDEIccCLM_apply]

private lemma fredholmIntegral_eq_stripVolterraRight {a b d : ℝ} (hd0 : 0 < d)
    (k₂ : StripClosure d → StripClosure d → ℂ) (u : StripHCSpace d) (p : StripClosure d) :
    (∫ t : ℝ, k₂ p (.pt ⟨(t : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using hd0.le⟩) *
        stripEval (⇑(u : StripClosure d →ᵇ ℂ)) (t : ℂ) * Sinc.deComplexDeriv a b (t : ℂ)) =
      stripVolterraIntegral a b d (fun q ↦ k₂ p q * (u : StripClosure d →ᵇ ℂ) q) .right := by
  rw [stripVolterraIntegral_right]; refine MeasureTheory.integral_congr_ae (Eventually.of_forall
    fun t ↦ ?_)
  have ht : (t : ℂ) ∈ Quadrature.closedStrip d := by
    simpa [Quadrature.mem_closedStrip_iff] using hd0.le
  dsimp only; rw [stripEval_of_mem _ ht, stripEval_of_mem _ ht]

private lemma isMemStripHC_fredholmStripCLM_raw {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₂ : IsUniformDEKernelHC d k₂) (u : StripHCSpace d) :
    IsMemStripHC d (fun p ↦ ∫ t : ℝ,
      k₂ p (.pt ⟨(t : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using hd0.le⟩) *
        stripEval (⇑(u : StripClosure d →ᵇ ℂ)) (t : ℂ) * Sinc.deComplexDeriv a b (t : ℂ)) := by
  obtain ⟨C, _, hnorm_v⟩ := exists_norm_stripVolterraIntegral_le hd0 hdπ
  let F : StripClosure d → ℂ := fun p ↦ ∫ t : ℝ,
    k₂ p (.pt ⟨(t : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using hd0.le⟩) *
      stripEval (⇑(u : StripClosure d →ᵇ ℂ)) (t : ℂ) * Sinc.deComplexDeriv a b (t : ℂ)
  have hF_cont : Continuous F := by
    rw [show F = (fun pq : StripClosure d × StripClosure d ↦ stripVolterraIntegral a b d
        (fun q ↦ k₂ pq.1 q * (u : StripClosure d →ᵇ ℂ) q) pq.2) ∘ fun p ↦ (p, .right) from
      funext fun p ↦ fredholmIntegral_eq_stripVolterraRight hd0 k₂ u p]
    exact (continuous_uncurry_stripVolterraIntegral_kernel hab hd0 hdπ hk₂ u).comp
      (continuous_id.prodMk continuous_const)
  refine IsMemStripHC.mk (fun ζ₀ hζ₀ ↦ ?_) hF_cont
  obtain ⟨hdk_hc, r, hr, K, hK0, hball_sub, htay⟩ := isMemStripHC_deriv_kernel_left hd0 hk₂ hζ₀
  let f' := stripVolterraIntegral a b d
    (fun q ↦ deriv (fun w ↦ stripEval (fun p ↦ k₂ p q) w) ζ₀ * (u : StripClosure d →ᵇ ℂ) q) .right
  refine (hasDerivAt_of_quadratic_remainder_strip (half_pos hr) (f' := f')
    (C := C * (b - a) * (2 * K / r ^ 2 * ‖u‖)) fun ζ hζ ↦ ?_).differentiableAt
    |>.differentiableWithinAt
  rw [stripEval_of_mem F (Quadrature.openStrip_subset_closedStrip d (hball_sub hζ)),
    stripEval_of_mem F (Quadrature.openStrip_subset_closedStrip d hζ₀)]
  dsimp only [F]; rw [fredholmIntegral_eq_stripVolterraRight hd0 k₂ u,
    fredholmIntegral_eq_stripVolterraRight hd0 k₂ u]
  exact norm_stripVolterraIntegral_taylor_rem_le hab hd0 hK0 hnorm_v hk₂ u hζ₀ (hball_sub hζ)
    hζ hdk_hc htay hdπ .right

/-- Continuous linear DE Riemann-surface Fredholm integral operator on `StripHCSpace d`. -/
noncomputable def fredholmStripCLM {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₂ : StripClosure d → StripClosure d → ℂ} (hk₂ : IsUniformDEKernelHC d k₂) :
    StripHCSpace d →L[ℂ] StripHCSpace d :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u ↦ mkStripHCSpace hd0 (isMemStripHC_fredholmStripCLM_raw hab hd0 hdπ hk₂ u)
      map_add' := fun u v ↦ stripHCSpace_ext fun p ↦ by
        rw [mkStripHCSpace_apply, fredholmIntegral_eq_stripVolterraRight hd0 k₂ (u + v) p]
        simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, mkStripHCSpace_apply]
        rw [fredholmIntegral_eq_stripVolterraRight hd0 k₂ u p,
          fredholmIntegral_eq_stripVolterraRight hd0 k₂ v p, ← stripVolterraIntegral_add hab hd0
            hdπ ((hk₂.isMemStripHC_right p).mul (isMemStripHC_coe u))
            ((hk₂.isMemStripHC_right p).mul (isMemStripHC_coe v)) .right]
        congr 1; ext q; simp [mul_add]
      map_smul' := fun c u ↦ stripHCSpace_ext fun p ↦ by
        rw [mkStripHCSpace_apply, fredholmIntegral_eq_stripVolterraRight hd0 k₂ (c • u) p]
        simp only [RingHom.id_apply, Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, mkStripHCSpace_apply]
        rw [fredholmIntegral_eq_stripVolterraRight hd0 k₂ u p, ← stripVolterraIntegral_smul]
        congr 1; ext q; ring }
    (by obtain ⟨K, hK0, hK⟩ := hk₂.exists_norm_le hd0
        obtain ⟨C, _, hnorm_v⟩ := exists_norm_stripVolterraIntegral_le hd0 hdπ
        exact ⟨C * (b - a) * K, fun u ↦ norm_mkStripHCSpace_le hd0 _
          (by have := sub_pos.mpr hab; positivity) fun p ↦ by
            rw [fredholmIntegral_eq_stripVolterraRight hd0 k₂ u p]
            exact norm_stripVolterraIntegral_kernel_mul_le hab hK0 hnorm_v hk₂ hK u p .right⟩)

@[simp] theorem fredholmStripCLM_apply {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₂ : IsUniformDEKernelHC d k₂) (u : StripHCSpace d) (p : StripClosure d) :
    (fredholmStripCLM hab hd0 hdπ hk₂ u : StripClosure d →ᵇ ℂ) p =
      ∫ t : ℝ, k₂ p (.pt ⟨(t : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using hd0.le⟩) *
        stripEval (⇑(u : StripClosure d →ᵇ ℂ)) (t : ℂ) * Sinc.deComplexDeriv a b (t : ℂ) := by
  unfold fredholmStripCLM; change (mkStripHCSpace hd0 _ : StripClosure d →ᵇ ℂ) p = _
  rw [mkStripHCSpace_apply]

/-- Restriction compatibility between `fredholmStripCLM` and `fredholmOpIcc`. -/
theorem restrictDEIccCLM_fredholmStripCLM {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₂ : IsUniformDEKernelHC d k₂) (u : StripHCSpace d) :
    restrictDEIccCLM hab hd0.le (fredholmStripCLM hab hd0 hdπ hk₂ u) =
      fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
        (hk₂.continuousOn_restrictDEKernel hab hd0.le) (restrictDEIccCLM hab hd0.le u) := by
  ext t; rw [restrictDEIccCLM_apply, fredholmStripCLM_apply, fredholmOpIcc_apply,
    fredholmIntegral_eq_stripVolterraRight hd0 k₂ u (deRealEmbed a b d hab hd0.le t),
    ← deRealEmbed_right a b d hab hd0.le, stripVolterraIntegral_deRealEmbed_eq hab hd0 hdπ
      ((hk₂.isMemStripHC_right _).mul (isMemStripHC_coe u)) ⟨b, hab.le, le_rfl⟩]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsIcc : s ∈ Set.Icc a b := by rw [← Set.uIcc_of_le hab.le]; exact hs
  rw [Set.projIcc_of_mem hab.le hsIcc, restrictDEKernel_eq hab hd0.le k₂ t ⟨s, hsIcc⟩,
    restrictDEIccCLM_apply]

end Papers.arxiv_2503_11569
