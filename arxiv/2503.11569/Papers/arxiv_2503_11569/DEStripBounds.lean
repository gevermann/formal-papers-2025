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

public import Papers.arxiv_2503_11569.StripRiemannSurface

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Double-Exponential Horizontal Arc-Length Bounds and Endpoint Power Branches

This module establishes the $\cos(\mathrm{Im}\,\zeta)$-adapted double-exponential lower bounds
and horizontal ray arc-length estimates on `Quadrature.closedStrip d` used in the DE
Riemann-surface Volterra and endpoint-regularity analysis.

## Main definitions and results

* `Papers.arxiv_2503_11569.norm_deTransform_sub_left_ge`,
  `Papers.arxiv_2503_11569.norm_right_sub_deTransform_ge`.
* `Papers.arxiv_2503_11569.integrable_norm_deComplexDeriv_horiz`,
  `Papers.arxiv_2503_11569.exists_integral_norm_deComplexDeriv_Iic_le`,
  `Papers.arxiv_2503_11569.exists_integral_norm_deComplexDeriv_Ici_le`,
  `Papers.arxiv_2503_11569.exists_integral_norm_deComplexDeriv_horiz_le`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Supporting estimates for Section 6.2 (`sec:regularity`, lines 1321–1406) on
  $\psi^{\mathrm{DE}}(\mathscr{D}_d)$ and Section 5 (`ex:2`, `ex:3`, lines 1159–1215).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2503_11569

private lemma complex_re_sinh (ζ : ℂ) : (Complex.sinh ζ).re = Real.sinh ζ.re * Real.cos ζ.im := by
  rw [Complex.sinh, div_eq_mul_inv,
    show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.sub_re, Complex.exp_re, Complex.exp_re, Complex.neg_re, Complex.neg_im,
    Real.cos_neg, Real.sinh_eq]
  ring

private lemma cos_d_le_cos_im {d y : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) (hy : |y| ≤ d) :
    Real.cos d ≤ Real.cos y := by
  rw [← Real.cos_abs y]
  refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ hy
  · exact ⟨abs_nonneg y, hy.trans (hdπ.le.trans (by linarith [Real.pi_pos]))⟩
  · exact ⟨hd0.le, hdπ.le.trans (by linarith [Real.pi_pos])⟩

private lemma exists_cosh_pi_half_sinh_lower_bound_cos_im {d : ℝ} (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    ∃ c_d > 0, ∀ ζ ∈ Quadrature.closedStrip d,
      c_d * Real.exp ((Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im) ≤
        ‖Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)‖ := by
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  let B : ℝ := 2 / (Real.pi * Real.cos d)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K : Set ℂ := {ζ : ℂ | |ζ.im| ≤ d ∧ |Real.sinh ζ.re| ≤ B}
  have hK_closed : IsClosed K :=
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).inter
      (isClosed_le (continuous_abs.comp (Real.continuous_sinh.comp Complex.continuous_re))
        continuous_const)
  have hK_bd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.arsinh B + d + 1, fun ζ hζ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre_abs : |ζ.re| ≤ Real.arsinh B := by
      have h1 : |ζ.re| ≤ |Real.sinh ζ.re| := by
        have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht ↦ by
          have hd : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ Real.sinh r - r) (Real.cosh x - 1) x :=
            fun x ↦ (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
          have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
            (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
            fun x _ ↦ by rw [(hd x).deriv]; linarith [Real.one_le_cosh x]
          simpa using hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
        rcases le_total 0 ζ.re with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]; exact hpos _ h
        · have := hpos (-ζ.re) (neg_nonneg.mpr h)
          rw [Real.sinh_neg] at this
          rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]; linarith
      have h2 : |Real.sinh ζ.re| ≤ Real.sinh (Real.arsinh B) := by simpa using hζ.2
      have h3 : Real.sinh |ζ.re| ≤ Real.sinh (Real.arsinh B) := by rwa [Real.abs_sinh] at h2
      exact Real.sinh_strictMono.le_iff_le.mp h3
    calc ‖ζ‖ ≤ |ζ.re| + |ζ.im| := Complex.norm_le_abs_re_add_abs_im ζ
      _ ≤ Real.arsinh B + d + 1 := by linarith [hζ.1]
  have hK_compact : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bd⟩
  have hK_ne : K.Nonempty := ⟨0, by simp [K, hd0.le, hB]⟩
  have hf_cont : ContinuousOn (fun ζ : ℂ ↦
      ‖Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)‖) K :=
    (continuous_norm.comp (Complex.continuous_cosh.comp
      (continuous_const.mul Complex.continuous_sinh))).continuousOn
  obtain ⟨ζ₀, hζ₀, hmin⟩ := hK_compact.exists_isMinOn hK_ne hf_cont
  let m₀ : ℝ := ‖Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ₀)‖
  have hm₀ : 0 < m₀ := norm_pos_iff.mpr (Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ
    (Quadrature.mem_closedStrip_iff.mpr hζ₀.1))
  let c₁ : ℝ := (1 - Real.exp (-2)) / 2
  have hc₁ : 0 < c₁ := by
    have : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    dsimp [c₁]; linarith
  let c_d : ℝ := min c₁ (m₀ * Real.exp (-1))
  refine ⟨c_d, lt_min hc₁ (mul_pos hm₀ (Real.exp_pos (-1))), fun ζ hζ ↦ ?_⟩
  have him : |ζ.im| ≤ d := Quadrature.mem_closedStrip_iff.mp hζ
  have hcos_y : Real.cos d ≤ Real.cos ζ.im := cos_d_le_cos_im hd0 hdπ him
  have hcos_ypos : 0 < Real.cos ζ.im := hcos_d.trans_le hcos_y
  let u : ℝ := (Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im
  set η : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ
  have hu_eq : |η.re| = u := by
    have hre : η.re = (Real.pi / 2) * Real.sinh ζ.re * Real.cos ζ.im := by
      dsimp [η]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        complex_re_sinh]
      ring
    rw [hre, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
      abs_of_pos hcos_ypos]
  by_cases hbig : 1 < u
  · have hsinh_lb : c₁ * Real.exp u ≤ |Real.sinh η.re| := by
      rw [← hu_eq, Real.abs_sinh, Real.sinh_eq]
      have hexp2 : Real.exp (-|η.re|) ≤ Real.exp (-2) * Real.exp |η.re| := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hu_eq])
      dsimp [c₁]; linarith
    have hre_lb : |Real.sinh η.re| ≤ ‖Complex.cosh η‖ := by
      rw [Complex.cosh, norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg zero_le_two]
      have htri : |Real.exp η.re - Real.exp (-η.re)| ≤ ‖Complex.exp η + Complex.exp (-η)‖ := by
        have h1 : ‖Complex.exp η‖ - ‖Complex.exp (-η)‖ ≤ ‖Complex.exp η + Complex.exp (-η)‖ := by
          simpa using norm_sub_norm_le (Complex.exp η) (-Complex.exp (-η))
        have h2 : ‖Complex.exp (-η)‖ - ‖Complex.exp η‖ ≤ ‖Complex.exp η + Complex.exp (-η)‖ := by
          simpa [add_comm] using norm_sub_norm_le (Complex.exp (-η)) (-Complex.exp η)
        rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h1 h2
        exact abs_sub_le_iff.mpr ⟨h1, h2⟩
      rw [Real.sinh_eq, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two]
      exact div_le_div_of_nonneg_right htri zero_le_two
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
      (hsinh_lb.trans hre_lb)
  · push Not at hbig
    have hmemK : ζ ∈ K := by
      refine ⟨him, ?_⟩
      have h1 : (Real.pi / 2) * |Real.sinh ζ.re| * Real.cos d ≤ u := by
        dsimp [u]; gcongr
      have h2 : |Real.sinh ζ.re| ≤ B := by
        dsimp [B]
        rw [le_div_iff₀ (mul_pos Real.pi_pos hcos_d)]
        linarith
      exact h2
    have hm_le : m₀ ≤ ‖Complex.cosh η‖ := isMinOn_iff.mp hmin ζ hmemK
    have hexp_le : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hbig
    calc c_d * Real.exp u ≤ (m₀ * Real.exp (-1)) * Real.exp u :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ ≤ (m₀ * Real.exp (-1)) * Real.exp 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = m₀ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ ‖Complex.cosh η‖ := hm_le

private lemma norm_complex_cosh_le (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.exp |w.re| := by
  rw [Complex.cosh, norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg zero_le_two]
  have h1 : ‖Complex.exp w‖ ≤ Real.exp |w.re| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (le_abs_self w.re)
  have h2 : ‖Complex.exp (-w)‖ ≤ Real.exp |w.re| := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_exp.mpr (neg_le_abs w.re)
  linarith [norm_add_le (Complex.exp w) (Complex.exp (-w))]

private lemma one_add_tanh_eq (w : ℂ) (hw : Complex.cosh w ≠ 0) :
    1 + Complex.tanh w = Complex.exp w / Complex.cosh w := by
  rw [Complex.tanh_eq_sinh_div_cosh, one_add_div hw, Complex.cosh_add_sinh]

/-- Lower bound on `‖Sinc.deTransform a b ζ - a‖` in terms of `cos ζ.im` for all
`ζ ∈ Quadrature.closedStrip d`. -/
theorem norm_deTransform_sub_left_ge {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) :
    ((b - a) / 2) * Real.exp (-Real.pi * |Real.sinh ζ.re| * Real.cos ζ.im) ≤
      ‖Sinc.deTransform a b ζ - a‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have him : |ζ.im| ≤ d := Quadrature.mem_closedStrip_iff.mp hζ
  have hcos_y : 0 < Real.cos ζ.im := hcos_d.trans_le (cos_d_le_cos_im hd0 hdπ him)
  set η : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ
  have hη_ne : Complex.cosh η ≠ 0 := Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ hζ
  have hid : Sinc.deTransform a b ζ - a = (((b - a) / 2 : ℝ) : ℂ) * (1 + Complex.tanh η) := by
    dsimp [η]; rw [Sinc.deTransform_def]; push_cast; ring
  have hre_η : η.re = (Real.pi / 2) * Real.sinh ζ.re * Real.cos ζ.im := by
    dsimp [η]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      complex_re_sinh]
    ring
  rw [hid, one_add_tanh_eq η hη_ne, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp]
  rcases le_total 0 ζ.re with hre | hre
  · have hη_nn : 0 ≤ η.re := by
      rw [hre_η]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr hre)) hcos_y.le
    have hc : ‖Complex.cosh η‖ ≤ Real.exp η.re := by
      simpa [abs_of_nonneg hη_nn] using norm_complex_cosh_le η
    have hdiv : 1 ≤ Real.exp η.re / ‖Complex.cosh η‖ :=
      (one_le_div (norm_pos_iff.mpr hη_ne)).mpr hc
    have hexp1 : Real.exp (-Real.pi * |Real.sinh ζ.re| * Real.cos ζ.im) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (abs_nonneg _)) hcos_y.le
    calc ((b - a) / 2) * Real.exp (-Real.pi * |Real.sinh ζ.re| * Real.cos ζ.im)
        ≤ ((b - a) / 2) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ ((b - a) / 2) * (Real.exp η.re / ‖Complex.cosh η‖) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
  · have hη_eq : η.re = -((Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im) := by
      rw [hre_η, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hre)]; ring
    have hc : ‖Complex.cosh η‖ ≤ Real.exp ((Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im) := by
      calc ‖Complex.cosh η‖ ≤ Real.exp |η.re| := norm_complex_cosh_le η
        _ = Real.exp ((Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im) := by
            rw [hη_eq, abs_neg, abs_of_nonneg (by positivity)]
    calc ((b - a) / 2) * Real.exp (-Real.pi * |Real.sinh ζ.re| * Real.cos ζ.im)
        = ((b - a) / 2) * (Real.exp (-((Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im)) /
            Real.exp ((Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im)) := by
          rw [← Real.exp_sub]; congr 2; ring
      _ ≤ ((b - a) / 2) * (Real.exp η.re / ‖Complex.cosh η‖) := by
          rw [← hη_eq]; gcongr

/-- Lower bound on `‖(b : ℂ) - Sinc.deTransform a b ζ‖` in terms of `cos ζ.im` for all
`ζ ∈ Quadrature.closedStrip d`. -/
theorem norm_right_sub_deTransform_ge {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) :
    ((b - a) / 2) * Real.exp (-Real.pi * |Real.sinh ζ.re| * Real.cos ζ.im) ≤
      ‖(b : ℂ) - Sinc.deTransform a b ζ‖ := by
  have hneg : -ζ ∈ Quadrature.closedStrip d := by
    simpa [Quadrature.mem_closedStrip_iff] using Quadrature.mem_closedStrip_iff.mp hζ
  have hsymm : (b : ℂ) - Sinc.deTransform a b ζ = Sinc.deTransform a b (-ζ) - a := by
    rw [Sinc.deTransform_def, Sinc.deTransform_def, Complex.sinh_neg, mul_neg, Complex.tanh_neg]
    push_cast; ring
  rw [hsymm]
  simpa using norm_deTransform_sub_left_ge hab hd0 hdπ hneg

private lemma norm_deComplexDeriv_le_cos_im {a b d : ℝ} (hab : a < b) {c_d : ℝ} (hc_d : 0 < c_d)
    (hcosh : ∀ ζ ∈ Quadrature.closedStrip d,
      c_d * Real.exp ((Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im) ≤
        ‖Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)‖)
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) :
    ‖Sinc.deComplexDeriv a b ζ‖ ≤
      (Real.pi * (b - a) / (4 * c_d ^ 2)) * Real.cosh ζ.re *
        Real.exp (-Real.pi * |Real.sinh ζ.re| * Real.cos ζ.im) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcos_lb := hcosh ζ hζ
  have hcosh_zeta : ‖Complex.cosh ζ‖ ≤ Real.cosh ζ.re := by
    rw [Complex.cosh, norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg zero_le_two, Real.cosh_eq]
    have h1 := norm_add_le (Complex.exp ζ) (Complex.exp (-ζ))
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h1
    exact div_le_div_of_nonneg_right h1 zero_le_two
  rw [Sinc.deComplexDeriv_def, norm_div, norm_mul, norm_mul, pow_two, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hden_lb : (4 * c_d ^ 2) * Real.exp (Real.pi * |Real.sinh ζ.re| * Real.cos ζ.im) ≤
      4 * (‖Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)‖ *
        ‖Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)‖) := by
    have hsq := mul_le_mul hcos_lb hcos_lb (by positivity) (by positivity)
    calc (4 * c_d ^ 2) * Real.exp (Real.pi * |Real.sinh ζ.re| * Real.cos ζ.im)
        = (4 * c_d ^ 2) * (Real.exp ((Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im) *
            Real.exp ((Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = 4 * ((c_d * Real.exp ((Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im)) *
            (c_d * Real.exp ((Real.pi / 2) * |Real.sinh ζ.re| * Real.cos ζ.im))) := by ring
      _ ≤ 4 * (‖Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)‖ *
            ‖Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)‖) := by gcongr
  calc (Real.pi * (b - a)) * ‖Complex.cosh ζ‖ /
          (4 * (‖Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)‖ *
            ‖Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ)‖))
      ≤ (Real.pi * (b - a)) * Real.cosh ζ.re /
          ((4 * c_d ^ 2) * Real.exp (Real.pi * |Real.sinh ζ.re| * Real.cos ζ.im)) := by
        gcongr
    _ = (Real.pi * (b - a) / (4 * c_d ^ 2)) * Real.cosh ζ.re *
          Real.exp (-Real.pi * |Real.sinh ζ.re| * Real.cos ζ.im) := by
        rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg]; ring_nf

private lemma abs_le_abs_sinh_bounds (u : ℝ) : |u| ≤ |Real.sinh u| := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ Real.sinh r - r) (Real.cosh x - 1) x := fun x ↦
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      fun x _ ↦ by rw [(hd x).deriv]; linarith [Real.one_le_cosh x]
    simpa using hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]; exact hpos u h
  · have := hpos (-u) (neg_nonneg.mpr h)
    rw [Real.sinh_neg] at this
    rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]; linarith

private lemma integrable_cosh_exp_neg_sinh {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable (fun t : ℝ ↦ Real.cosh t * Real.exp (-c * |Real.sinh t|)) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.cosh t * Real.exp (-c * |Real.sinh t|)) := by fun_prop
  have hbd : ∀ t : ℝ, ‖Real.cosh t * Real.exp (-c * |Real.sinh t|)‖ ≤
      (2 / c + 1) * Real.exp (-(c / 2) * |t|) := fun t ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos t).le (Real.exp_pos _).le)]
    have hcl : Real.cosh t ≤ |Real.sinh t| + 1 := by
      have heq : Real.cosh |t| = Real.sinh |t| + Real.exp (-|t|) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      have hexp1 : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t])
      rw [← Real.cosh_abs, heq, Real.abs_sinh]; linarith
    set s : ℝ := |Real.sinh t|
    have hs_exp : s * Real.exp (-(c / 2) * s) ≤ 2 / c := by
      have hlin : (c / 2) * s ≤ Real.exp ((c / 2) * s) := by
        linarith [Real.add_one_le_exp ((c / 2) * s)]
      have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-(c / 2) * s)).le
      have hcan : Real.exp ((c / 2) * s) * Real.exp (-(c / 2) * s) = 1 := by
        rw [← Real.exp_add, show (c / 2) * s + -(c / 2) * s = 0 by ring, Real.exp_zero]
      rw [hcan] at hmul; rw [le_div_iff₀ hc]; linarith
    have hhalf1 : Real.exp (-(c / 2) * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (Real.sinh t)])
    have hdec : Real.exp (-(c / 2) * s) ≤ Real.exp (-(c / 2) * |t|) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_le_abs_sinh_bounds t])
    have hsplit : Real.exp (-c * s) = Real.exp (-(c / 2) * s) * Real.exp (-(c / 2) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.cosh t * Real.exp (-c * s)
        ≤ (s + 1) * Real.exp (-c * s) := mul_le_mul_of_nonneg_right hcl (Real.exp_pos _).le
      _ = (s * Real.exp (-(c / 2) * s) + 1 * Real.exp (-(c / 2) * s)) *
            Real.exp (-(c / 2) * s) := by rw [hsplit]; ring
      _ ≤ (2 / c + 1) * Real.exp (-(c / 2) * |t|) := by
          rw [one_mul]
          exact mul_le_mul (add_le_add hs_exp hhalf1) hdec (Real.exp_pos _).le (by positivity)
  have hint_dom : MeasureTheory.Integrable (fun t : ℝ ↦ (2 / c +
    1) * Real.exp (-(c / 2) * |t|)) := by
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    refine (MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Iic (by positivity : 0 < c / 2) 0).const_mul (2 / c + 1))
      (fun x (hx : x ∈ Set.Iic (0 : ℝ)) ↦ by simp [abs_of_nonpos hx]) measurableSet_Iic).union
      (MeasureTheory.IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos hc)) 0).const_mul (2 / c + 1))
        (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ by simp [abs_of_pos hx]) measurableSet_Ioi)
  exact hint_dom.mono' hcont.aestronglyMeasurable (Eventually.of_forall hbd)

/-- Integrability of `t ↦ ‖Sinc.deComplexDeriv a b (t + y * I)‖` along any horizontal line
`|y| ≤ d`. -/
theorem integrable_norm_deComplexDeriv_horiz {a b d y : ℝ} (hab : a < b) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) (hy : |y| ≤ d) :
    MeasureTheory.Integrable (fun t : ℝ ↦ ‖Sinc.deComplexDeriv a b (t + (y : ℂ) * Complex.I)‖) := by
  obtain ⟨c_d, hc_d, hcosh⟩ := exists_cosh_pi_half_sinh_lower_bound_cos_im hd0 hdπ
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have hcos_y : Real.cos d ≤ Real.cos y := cos_d_le_cos_im hd0 hdπ hy
  have hc_pos : 0 < Real.pi * Real.cos d := mul_pos Real.pi_pos hcos_d
  have hcont : Continuous (fun t : ℝ ↦ ‖Sinc.deComplexDeriv a b (t + (y : ℂ) * Complex.I)‖) := by
    refine continuous_norm.comp ?_
    rw [funext (Sinc.deComplexDeriv_def a b)]
    refine Continuous.div (continuous_const.mul (Complex.continuous_cosh.comp
        (Complex.continuous_ofReal.add continuous_const)))
      (continuous_const.mul ((Complex.continuous_cosh.comp (continuous_const.mul
        (Complex.continuous_sinh.comp (Complex.continuous_ofReal.add continuous_const)))).pow 2))
      fun t ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ
        (by simpa [Quadrature.mem_closedStrip_iff] using hy)))
  have hdom : ∀ t : ℝ, ‖‖Sinc.deComplexDeriv a b (t + (y : ℂ) * Complex.I)‖‖ ≤
      (Real.pi * (b - a) / (4 * c_d ^ 2)) *
        (Real.cosh t * Real.exp (-(Real.pi * Real.cos d) * |Real.sinh t|)) := fun t ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hmem : (t : ℂ) + (y : ℂ) * Complex.I ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hy
    have h1 := norm_deComplexDeriv_le_cos_im hab hc_d hcosh hmem
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Real.cosh_pos t).le) (by positivity)
    have hmul : Real.pi * |Real.sinh t| * Real.cos d ≤ Real.pi * |Real.sinh t| * Real.cos y :=
      mul_le_mul_of_nonneg_left hcos_y (mul_nonneg Real.pi_pos.le (abs_nonneg _))
    linarith
  exact ((integrable_cosh_exp_neg_sinh hc_pos).const_mul _).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall hdom)

/-- Horizontal-ray arc-length bound for `x ≤ 0`, `|y| ≤ d`:
`∫_{-∞}^x ‖deComplexDeriv a b (t + y I)‖ dt ≤ C * ‖deTransform a b (x + y I) - a‖`. -/
theorem exists_integral_norm_deComplexDeriv_Iic_le {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ∃ C > 0, ∀ {a b x y : ℝ}, a < b → x ≤ 0 → |y| ≤ d →
      ∫ t in Set.Iic x, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * ‖Sinc.deTransform a b ((x : ℂ) + (y : ℂ) * Complex.I) - a‖ := by
  obtain ⟨c_d, hc_d, hcosh⟩ := exists_cosh_pi_half_sinh_lower_bound_cos_im hd0 hdπ
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  let C : ℝ := 1 / (2 * c_d ^ 2 * Real.cos d)
  refine ⟨C, by dsimp [C]; positivity, fun {a b x y} hab hx hy ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcos_y : Real.cos d ≤ Real.cos y := cos_d_le_cos_im hd0 hdπ hy
  have hcos_ypos : 0 < Real.cos y := hcos_d.trans_le hcos_y
  have hc_pos : 0 < Real.pi * Real.cos y := mul_pos Real.pi_pos hcos_ypos
  let g : ℝ → ℝ := fun t ↦ (Real.pi * (b - a) / (4 * c_d ^ 2)) *
    (Real.cosh t * Real.exp (Real.pi * Real.cos y * Real.sinh t))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_int_R : ∀ R : ℝ, -R ≤ x →
      ∫ t in (-R)..x, g t = ((b - a) / (4 * c_d ^ 2 * Real.cos y)) *
        (Real.exp (Real.pi * Real.cos y * Real.sinh x) -
          Real.exp (Real.pi * Real.cos y * Real.sinh (-R))) := fun R hRx ↦ by
    have hderiv : ∀ t ∈ Set.uIcc (-R) x,
        HasDerivAt (fun s : ℝ ↦ ((b - a) / (4 * c_d ^ 2 * Real.cos y)) *
          Real.exp (Real.pi * Real.cos y * Real.sinh s)) (g t) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.pi * Real.cos y * Real.sinh s)
          (Real.pi * Real.cos y * Real.cosh t) t :=
        (Real.hasDerivAt_sinh t).const_mul (Real.pi * Real.cos y)
      have hd2 := ((Real.hasDerivAt_exp _).comp t hd1).const_mul
        ((b - a) / (4 * c_d ^ 2 * Real.cos y))
      have hdg : ((b - a) / (4 * c_d ^ 2 * Real.cos y)) *
          (Real.exp (Real.pi * Real.cos y * Real.sinh t) * (Real.pi * Real.cos y * Real.cosh t)) =
          g t := by
        dsimp [g]; field_simp [hc_d.ne', hcos_ypos.ne']
      simpa [Function.comp_def, hdg] using hd2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
    ring
  have hmono : ∀ t ∈ Set.Iic x,
      ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g t := fun t ht ↦ by
    have ht0 : t ≤ 0 := ht.trans hx
    have hmem : (t : ℂ) + (y : ℂ) * Complex.I ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hy
    have h1 := norm_deComplexDeriv_le_cos_im hab hc_d hcosh hmem
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add] at h1
    have hsinh_eq : -Real.pi * |Real.sinh t| * Real.cos y = Real.pi * Real.cos y * Real.sinh t := by
      rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr ht0)]; ring
    dsimp [g]; rw [← hsinh_eq]; linarith
  have hint_lhs : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖) (Set.Iic x) :=
    (integrable_norm_deComplexDeriv_horiz hab hd0 hdπ hy).integrableOn
  have hlim_lhs : Tendsto (fun R : ℝ ↦
      ∫ t in (-R)..x, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖)
      atTop (𝓝 (∫ t in Set.Iic x, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Iic x hint_lhs tendsto_neg_atTop_atBot
  have hlim_rhs : Tendsto (fun R : ℝ ↦ ((b - a) / (4 * c_d ^ 2 * Real.cos y)) *
      (Real.exp (Real.pi * Real.cos y * Real.sinh x) -
        Real.exp (Real.pi * Real.cos y * Real.sinh (-R))))
      atTop (𝓝 (((b - a) / (4 * c_d ^ 2 * Real.cos y)) *
        Real.exp (Real.pi * Real.cos y * Real.sinh x))) := by
    have hsinh_bot : Tendsto (fun R : ℝ ↦ Real.sinh (-R)) atTop atBot := by
      rw [Filter.tendsto_atBot]
      intro B
      rw [Filter.eventually_atTop]
      refine ⟨max 0 (Real.log (max 1 (1 - 2 * B))), fun R hR ↦ ?_⟩
      have hR0 : 0 ≤ R := (le_max_left _ _).trans hR
      have hexp1 : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR0)
      have hexp2 : 1 - 2 * B ≤ Real.exp R := by
        have hpos : 0 < max 1 (1 - 2 * B) := by positivity
        have hlog : Real.log (max 1 (1 - 2 * B)) ≤ R := (le_max_right _ _).trans hR
        exact (le_max_right 1 (1 - 2 * B)).trans
          ((Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hlog))
      rw [Real.sinh_neg, Real.sinh_eq]
      linarith
    have hexp0 : Tendsto (fun R : ℝ ↦ Real.exp (Real.pi * Real.cos y * Real.sinh (-R)))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hc_pos hsinh_bot)
    simpa [sub_zero] using (tendsto_const_nhds.sub hexp0).const_mul
      ((b - a) / (4 * c_d ^ 2 * Real.cos y))
  have hle_R : ∀ᶠ R : ℝ in atTop,
      ∫ t in (-R)..x, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        ((b - a) / (4 * c_d ^ 2 * Real.cos y)) *
          (Real.exp (Real.pi * Real.cos y * Real.sinh x) -
            Real.exp (Real.pi * Real.cos y * Real.sinh (-R))) := by
    filter_upwards [eventually_ge_atTop (-x)] with R hR
    have hRx : -R ≤ x := by linarith
    rw [← hg_int_R R hRx]
    refine intervalIntegral.integral_mono_on hRx ?_ (hg_cont.intervalIntegrable _ _) fun t ht ↦ ?_
    · exact (integrable_norm_deComplexDeriv_horiz hab hd0 hdπ hy).intervalIntegrable
    · exact hmono t ht.2
  have hbd1 : ∫ t in Set.Iic x, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ((b - a) / (4 * c_d ^ 2 * Real.cos y)) * Real.exp (Real.pi * Real.cos y * Real.sinh x) :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_R
  have hmem_x : (x : ℂ) + (y : ℂ) * Complex.I ∈ Quadrature.closedStrip d := by
    simpa [Quadrature.mem_closedStrip_iff] using hy
  have hde_lb := norm_deTransform_sub_left_ge hab hd0 hdπ hmem_x
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add] at hde_lb
  have hsinh_eq : Real.pi * Real.cos y * Real.sinh x = -Real.pi * |Real.sinh x| * Real.cos y := by
    rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx)]; ring
  rw [hsinh_eq] at hbd1
  calc ∫ t in Set.Iic x, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ((b - a) / (4 * c_d ^ 2 * Real.cos y)) *
          Real.exp (-Real.pi * |Real.sinh x| * Real.cos y) := hbd1
    _ ≤ ((b - a) / (4 * c_d ^ 2 * Real.cos d)) *
          Real.exp (-Real.pi * |Real.sinh x| * Real.cos y) := by gcongr
    _ = C * (((b - a) / 2) * Real.exp (-Real.pi * |Real.sinh x| * Real.cos y)) := by
          dsimp [C]; ring
    _ ≤ C * ‖Sinc.deTransform a b ((x : ℂ) + (y : ℂ) * Complex.I) - a‖ :=
          mul_le_mul_of_nonneg_left hde_lb (by dsimp [C]; positivity)

/-- Symmetric horizontal-ray arc-length bound for `0 ≤ x`, `|y| ≤ d`:
`∫_x^∞ ‖deComplexDeriv a b (t + y I)‖ dt ≤ C * ‖b - deTransform a b (x + y I)‖`. -/
theorem exists_integral_norm_deComplexDeriv_Ici_le {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ∃ C > 0, ∀ {a b x y : ℝ}, a < b → 0 ≤ x → |y| ≤ d →
      ∫ t in Set.Ici x, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * ‖(b : ℂ) - Sinc.deTransform a b ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  obtain ⟨C, hC, hIic⟩ := exists_integral_norm_deComplexDeriv_Iic_le hd0 hdπ
  refine ⟨C, hC, fun {a b x y} hab hx hy ↦ ?_⟩
  have hderiv_even : ∀ t : ℝ, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ =
      ‖Sinc.deComplexDeriv a b (((-t : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ := fun t ↦ by
    have hneg : Sinc.deComplexDeriv a b (((-t : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) =
        Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I) := by
      rw [show ((-t : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I = -((t : ℂ) + (y : ℂ) * Complex.I) by
        push_cast; ring, Sinc.deComplexDeriv_def, Sinc.deComplexDeriv_def,
        Complex.cosh_neg, Complex.sinh_neg, mul_neg, Complex.cosh_neg]
    rw [hneg]
  have hint_neg : ∫ t in Set.Ici x, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ =
      ∫ s in Set.Iic (-x), ‖Sinc.deComplexDeriv a b ((s : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    have h1 := integral_comp_neg_Iic (-x)
      (fun t : ℝ ↦ ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖)
    rw [neg_neg] at h1
    rw [← h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    rw [hderiv_even (-s)]
    simp
  rw [hint_neg]
  have hbd := hIic hab (neg_nonpos.mpr hx) (by simpa using hy) (y := -y)
  have hsymm : Sinc.deTransform a b (((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) - a =
      (b : ℂ) - Sinc.deTransform a b ((x : ℂ) + (y : ℂ) * Complex.I) := by
    rw [show ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I = -((x : ℂ) + (y : ℂ) * Complex.I) by
      push_cast; ring, Sinc.deTransform_def, Sinc.deTransform_def, Complex.sinh_neg, mul_neg,
      Complex.tanh_neg]
    push_cast; ring
  rwa [hsymm] at hbd

/-- Global horizontal-line arc-length bound for all `|y| ≤ d`:
`∫ t : ℝ, ‖deComplexDeriv a b (t + y I)‖ ≤ C * (b - a)`. -/
theorem exists_integral_norm_deComplexDeriv_horiz_le {d : ℝ} (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    ∃ C > 0, ∀ {a b y : ℝ}, a < b → |y| ≤ d →
      ∫ t : ℝ, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (b - a) := by
  obtain ⟨C₀, hC₀, hIic⟩ := exists_integral_norm_deComplexDeriv_Iic_le hd0 hdπ
  obtain ⟨C₁, hC₁, hIci⟩ := exists_integral_norm_deComplexDeriv_Ici_le hd0 hdπ
  obtain ⟨C_d, hCd, hdec⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  refine ⟨(C₀ + C₁) * C_d + 1, by positivity, fun {a b y} hab hy ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint := integrable_norm_deComplexDeriv_horiz hab hd0 hdπ hy
  have hsplit : ∫ t : ℝ, ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ =
      (∫ t in Set.Iic (0 : ℝ), ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖) +
        (∫ t in Set.Ioi (0 : ℝ), ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖) := by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
  have hIoi_eq : ∫ t in Set.Ioi (0 : ℝ),
      ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ =
      ∫ t in Set.Ici (0 : ℝ), ‖Sinc.deComplexDeriv a b ((t : ℂ) + (y : ℂ) * Complex.I)‖ :=
    MeasureTheory.integral_Ici_eq_integral_Ioi.symm
  rw [hsplit, hIoi_eq]
  have hmem0 : (0 : ℂ) + (y : ℂ) * Complex.I ∈ Quadrature.closedStrip d := by
    simpa [Quadrature.mem_closedStrip_iff] using hy
  have hbL := hIic hab le_rfl hy
  have hbR := hIci hab le_rfl hy
  have hde := hdec hab hmem0
  simp only [Complex.ofReal_zero] at hbL hbR
  calc (∫ t in Set.Iic (0 : ℝ), _) + (∫ t in Set.Ici (0 : ℝ), _)
      ≤ C₀ * ‖Sinc.deTransform a b (0 + (y : ℂ) * Complex.I) - a‖ +
          C₁ * ‖(b : ℂ) - Sinc.deTransform a b (0 + (y : ℂ) * Complex.I)‖ := add_le_add hbL hbR
    _ ≤ C₀ * (C_d * (b - a)) + C₁ * (C_d * (b - a)) :=
          add_le_add (mul_le_mul_of_nonneg_left hde.1 hC₀.le)
            (mul_le_mul_of_nonneg_left hde.2.1 hC₁.le)
    _ = ((C₀ + C₁) * C_d) * (b - a) := by ring
    _ ≤ ((C₀ + C₁) * C_d + 1) * (b - a) := by nlinarith

end Papers.arxiv_2503_11569
