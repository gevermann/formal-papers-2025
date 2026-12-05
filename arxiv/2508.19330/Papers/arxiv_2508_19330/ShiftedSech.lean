module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.Kernels

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Shifted Hyperbolic-Secant Kernel and Complex-Strip Fourier Transforms

This module formalizes the shifted symmetric hyperbolic-secant kernel `shiftedSechKernel ζ`,
its symmetry and periodicity under $\zeta \mapsto \zeta + 1$, its exact improper integral
(`integral_shiftedSechKernel`), and its complex-strip shifted Fourier transform
(`fourier_shiftedSechKernel`) for $|\zeta| < 1/2$.

## Main results

- `shiftedSechKernel_eq`, `shiftedSechKernel_zero`, `shiftedSechKernel_half`,
  `shiftedSechKernel_add_one`, `shiftedSechKernel_one_sub`.
- `integrable_shiftedSechKernel` and `integral_shiftedSechKernel`.
- `fourier_shiftedSechKernel` and `fourier_shiftedSechKernel_real`.

## Source correspondence

- `main.tex`, Section S.2 (`main.tex:840--875`).
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter Set
open scoped BigOperators Topology FourierTransform

namespace Papers.arxiv_2508_19330

private lemma cosh_sinh_pi_add_I_parts (x y : ℝ) :
    ((Complex.cosh ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))).re =
        Real.cosh (Real.pi * x) * Real.cos (Real.pi * y) ∧
      (Complex.cosh ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))).im =
        Real.sinh (Real.pi * x) * Real.sin (Real.pi * y)) ∧
    ((Complex.sinh ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))).re =
        Real.sinh (Real.pi * x) * Real.cos (Real.pi * y) ∧
      (Complex.sinh ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))).im =
        Real.cosh (Real.pi * x) * Real.sin (Real.pi * y)) := by
  have hm : (Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) =
      ((Real.pi * x : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hm, Complex.cosh_add, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

theorem shiftedSechKernel_eq (ζ lam : ℝ) :
    shiftedSechKernel ζ lam = 2 * Real.cosh (Real.pi * lam) * Real.cos (Real.pi * ζ) /
        (Real.cos (Real.pi * ζ) ^ 2 + Real.sinh (Real.pi * lam) ^ 2) := by
  rw [shiftedSechKernel_def, takahashiKernelComplex_def, takahashiKernelComplex_def]
  let w : ℂ := Complex.cosh ((Real.pi : ℂ) * ((lam : ℂ) + Complex.I * (ζ : ℂ)))
  have hw2 : Complex.cosh ((Real.pi : ℂ) * ((lam : ℂ) - Complex.I * (ζ : ℂ))) =
      starRingEnd ℂ w := by
    rw [← show starRingEnd ℂ ((Real.pi : ℂ) * ((lam : ℂ) + Complex.I * (ζ : ℂ))) =
        (Real.pi : ℂ) * ((lam : ℂ) - Complex.I * (ζ : ℂ)) by
      simp [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]; ring, Complex.cosh_conj]
  change (1 / (2 * w) + 1 / (2 * _)).re * 2 = _; rw [hw2]
  have hsum : (1 / (2 * w) + 1 / (2 * starRingEnd ℂ w)).re * 2 = 2 * w.re / Complex.normSq w := by
    rw [show 1 / (2 * w) + 1 / (2 * starRingEnd ℂ w) = (w⁻¹ + starRingEnd ℂ (w⁻¹)) / 2 by
      rw [map_inv₀]; ring, Complex.add_conj (w⁻¹)]
    simp [Complex.inv_re]; ring
  obtain ⟨⟨hwre, hwim⟩, _⟩ := cosh_sinh_pi_add_I_parts lam ζ
  have hnsq : Complex.normSq w = Real.cos (Real.pi * ζ) ^ 2 + Real.sinh (Real.pi * lam) ^ 2 := by
    rw [Complex.normSq_apply, hwre, hwim]
    have hch : Real.cosh (Real.pi * lam) ^ 2 = 1 + Real.sinh (Real.pi * lam) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * lam)]
    have hsn : Real.sin (Real.pi * ζ) ^ 2 = 1 - Real.cos (Real.pi * ζ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (Real.pi * ζ)]
    rw [show Real.cosh (Real.pi * lam) * Real.cos (Real.pi * ζ) *
        (Real.cosh (Real.pi * lam) * Real.cos (Real.pi * ζ)) =
        Real.cosh (Real.pi * lam) ^ 2 * Real.cos (Real.pi * ζ) ^ 2 by ring,
      show Real.sinh (Real.pi * lam) * Real.sin (Real.pi * ζ) *
        (Real.sinh (Real.pi * lam) * Real.sin (Real.pi * ζ)) =
        Real.sinh (Real.pi * lam) ^ 2 * Real.sin (Real.pi * ζ) ^ 2 by ring, hch, hsn]; ring
  rw [hsum, hwre, hnsq]; ring

theorem shiftedSechKernel_neg_arg (ζ lam : ℝ) :
    shiftedSechKernel ζ (-lam) = shiftedSechKernel ζ lam := by simp [shiftedSechKernel_eq, mul_neg]

theorem shiftedSechKernel_neg (ζ lam : ℝ) :
    shiftedSechKernel (-ζ) lam = shiftedSechKernel ζ lam := by simp [shiftedSechKernel_eq, mul_neg]

theorem shiftedSechKernel_add_one (ζ lam : ℝ) :
    shiftedSechKernel (ζ + 1) lam = -shiftedSechKernel ζ lam := by
  simp only [shiftedSechKernel_eq, mul_add, mul_one, Real.cos_add_pi, neg_sq]; ring

theorem shiftedSechKernel_one_sub (ζ lam : ℝ) :
    shiftedSechKernel (1 - ζ) lam = -shiftedSechKernel ζ lam := by
  rw [show 1 - ζ = (-ζ) + 1 by ring, shiftedSechKernel_add_one, shiftedSechKernel_neg]

theorem shiftedSechKernel_zero (lam : ℝ) : shiftedSechKernel 0 lam = 4 * takahashiKernel lam := by
  rw [shiftedSechKernel_eq, takahashiKernel_def]
  simp only [mul_zero, Real.cos_zero, one_pow, mul_one]
  have hden : 1 + Real.sinh (Real.pi * lam) ^ 2 = Real.cosh (Real.pi * lam) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * lam)]
  rw [hden]; field_simp [(Real.cosh_pos _).ne']; ring

theorem shiftedSechKernel_half (lam : ℝ) : shiftedSechKernel (1 / 2) lam = 0 := by
  rw [shiftedSechKernel_eq, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  ring

theorem continuous_shiftedSechKernel {ζ : ℝ} (hζ : Real.cos (Real.pi * ζ) ≠ 0) :
    Continuous (shiftedSechKernel ζ) := by
  rw [show shiftedSechKernel ζ = fun lam ↦ 2 * Real.cosh (Real.pi * lam) *
      Real.cos (Real.pi * ζ) / (Real.cos (Real.pi * ζ) ^ 2 + Real.sinh (Real.pi * lam) ^ 2)
    from funext (shiftedSechKernel_eq ζ)]
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hζ) (sq_nonneg _)).ne'

theorem shiftedSechKernel_abs_le {ζ : ℝ} (hζ : Real.cos (Real.pi * ζ) ≠ 0) (lam : ℝ) :
    |shiftedSechKernel ζ lam| ≤ (4 / |Real.cos (Real.pi * ζ)|) * takahashiKernel lam := by
  rw [shiftedSechKernel_eq, takahashiKernel_def]
  have hch : Real.cosh (Real.pi * lam) ^ 2 = 1 + Real.sinh (Real.pi * lam) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * lam)]
  have hsn : Real.sin (Real.pi * ζ) ^ 2 = 1 - Real.cos (Real.pi * ζ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi * ζ)]
  have hden_ge : Real.cos (Real.pi * ζ) ^ 2 * Real.cosh (Real.pi * lam) ^ 2 ≤
      Real.cos (Real.pi * ζ) ^ 2 + Real.sinh (Real.pi * lam) ^ 2 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * ζ)), sq_nonneg (Real.sinh (Real.pi * lam))]
  have hp1 : 0 < Real.cos (Real.pi * ζ) ^ 2 * Real.cosh (Real.pi * lam) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hζ) (sq_pos_of_ne_zero (Real.cosh_pos _).ne')
  rw [abs_div, abs_of_pos (hp1.trans_le hden_ge), abs_mul, abs_mul, abs_two,
    abs_of_pos (Real.cosh_pos (Real.pi * lam))]
  refine (div_le_div_of_nonneg_left (by positivity) hp1 hden_ge).trans_eq ?_
  rw [← sq_abs (Real.cos (Real.pi * ζ))]
  field_simp [(Real.cosh_pos _).ne', abs_ne_zero.mpr hζ]; ring

theorem integrable_shiftedSechKernel {ζ : ℝ} (hζ : Real.cos (Real.pi * ζ) ≠ 0) :
    Integrable (shiftedSechKernel ζ) :=
  (integrable_takahashiKernel.const_mul (4 / |Real.cos (Real.pi * ζ)|)).mono'
    (continuous_shiftedSechKernel hζ).aestronglyMeasurable
    (.of_forall fun lam ↦ by simpa [Real.norm_eq_abs] using shiftedSechKernel_abs_le hζ lam)

private lemma tendsto_sinh_atTop_local : Tendsto Real.sinh atTop atTop := by
  rw [Filter.tendsto_atTop]; intro b
  filter_upwards [Filter.tendsto_atTop.mp Real.tendsto_exp_atTop (2 * max b 0 + 1),
    eventually_ge_atTop (0 : ℝ)] with x h1 hx0
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]; linarith [le_max_left b 0]

private lemma tendsto_sinh_atBot_local : Tendsto Real.sinh atBot atBot := by
  rw [show Real.sinh = fun x : ℝ ↦ -Real.sinh (-x) from funext fun x ↦ by simp [Real.sinh_neg]]
  exact Filter.tendsto_neg_atTop_atBot.comp
    (tendsto_sinh_atTop_local.comp Filter.tendsto_neg_atBot_atTop)

private lemma tendsto_cosh_atTop_local : Tendsto Real.cosh atTop atTop := by
  rw [Filter.tendsto_atTop]; intro b
  filter_upwards [Filter.tendsto_atTop.mp Real.tendsto_exp_atTop (2 * max b 0)] with x hx
  have h2 : 0 ≤ Real.exp (-x) := (Real.exp_pos (-x)).le
  rw [Real.cosh_eq]; linarith [le_max_left b 0]

private lemma tendsto_cosh_atBot_local : Tendsto Real.cosh atBot atTop := by
  rw [show Real.cosh = fun x : ℝ ↦ Real.cosh (-x) from funext fun x ↦ by simp [Real.cosh_neg]]
  exact tendsto_cosh_atTop_local.comp Filter.tendsto_neg_atBot_atTop

theorem integral_shiftedSechKernel {ζ : ℝ} (hζ : Real.cos (Real.pi * ζ) ≠ 0) :
    ∫ lam : ℝ, shiftedSechKernel ζ lam = if 0 < Real.cos (Real.pi * ζ) then 2 else -2 := by
  let c : ℝ := Real.cos (Real.pi * ζ)
  let F : ℝ → ℝ → ℝ := fun r lam ↦ (2 / Real.pi) * Real.arctan (Real.sinh (Real.pi * lam) / r)
  have hderiv : ∀ lam : ℝ, HasDerivAt (F c) (shiftedSechKernel ζ lam) lam := fun lam ↦ by
    have hsh : HasDerivAt (fun t : ℝ ↦ Real.sinh (Real.pi * t) / c)
        (Real.cosh (Real.pi * lam) * Real.pi / c) lam := by
      simpa [mul_comm] using ((Real.hasDerivAt_sinh (Real.pi * lam)).comp lam
        ((hasDerivAt_id lam).const_mul Real.pi)).div_const c
    convert (hsh.arctan).const_mul (2 / Real.pi) using 1
    rw [shiftedSechKernel_eq]; dsimp [c]; field_simp [Real.pi_ne_zero, hζ]
  have hlim_pos : ∀ {r : ℝ}, 0 < r → Tendsto (F r) atBot (𝓝 (-1)) ∧ Tendsto (F r) atTop (𝓝 1) :=
    fun {r} hr ↦ ⟨by
      rw [show (-1 : ℝ) = (2 / Real.pi) * -(Real.pi / 2) by field_simp [Real.pi_ne_zero]]
      have hb := (tendsto_sinh_atBot_local.comp
        (tendsto_id.const_mul_atBot Real.pi_pos)).atBot_mul_const (inv_pos.mpr hr)
      exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
        (by simpa [div_eq_mul_inv] using hb)).const_mul _, by
      rw [show (1 : ℝ) = (2 / Real.pi) * (Real.pi / 2) by field_simp [Real.pi_ne_zero]]
      have ht := (tendsto_sinh_atTop_local.comp
        (tendsto_id.const_mul_atTop Real.pi_pos)).atTop_mul_const (inv_pos.mpr hr)
      exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (by simpa [div_eq_mul_inv] using ht)).const_mul _⟩
  rcases lt_or_gt_of_ne hζ with hc_neg | hc_pos
  · obtain ⟨hnb, hnt⟩ := hlim_pos (neg_pos.mpr hc_neg)
    have hFc : F c = fun lam ↦ -F (-c) lam := funext fun _ ↦ by
      simp [F, div_neg, Real.arctan_neg]
    have hbot : Tendsto (F c) atBot (𝓝 1) := by
      simpa using (hnb.neg).congr (fun lam ↦ (congrFun hFc lam).symm)
    have htop : Tendsto (F c) atTop (𝓝 (-1)) := by
      simpa using (hnt.neg).congr (fun lam ↦ (congrFun hFc lam).symm)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd hc_neg h.not_gt),
      MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (integrable_shiftedSechKernel hζ)
        hbot htop]
    norm_num
  · obtain ⟨hbot, htop⟩ := hlim_pos hc_pos
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc_pos h),
      MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (integrable_shiftedSechKernel hζ)
        hbot htop]
    norm_num

private lemma cosh_re_pos_of_abs_lt_half {ζ : ℝ} (hζ : |ζ| < 1 / 2) (x : ℝ) :
    0 < (Complex.cosh ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (ζ : ℂ)))).re := by
  rw [(cosh_sinh_pi_add_I_parts x ζ).1.1]
  exact mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [(abs_lt.mp hζ).1, Real.pi_pos], by nlinarith [(abs_lt.mp hζ).2, Real.pi_pos]⟩)

private lemma cosh_pi_add_I_norm_ge (x s r : ℝ) (hs : |s| ≤ r) (hr : r < 1 / 2) :
    Real.cosh (Real.pi * x) * Real.cos (Real.pi * r) ≤
      ‖Complex.cosh ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (s : ℂ)))‖ := by
  have hcos : Real.cos (Real.pi * r) ≤ Real.cos (Real.pi * s) := by
    rw [← Real.cos_abs (Real.pi * s), abs_mul, abs_of_pos Real.pi_pos]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by nlinarith [Real.pi_pos, hs, hr]⟩
      ⟨mul_nonneg Real.pi_pos.le ((abs_nonneg s).trans hs), by nlinarith [Real.pi_pos, hr]⟩
      (mul_le_mul_of_nonneg_left hs Real.pi_pos.le)
  exact ((mul_le_mul_of_nonneg_left hcos (Real.cosh_pos _).le).trans_eq
    (cosh_sinh_pi_add_I_parts x s).1.1.symm).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))

private lemma sinh_pi_add_I_norm_le (x s : ℝ) :
    ‖Complex.sinh ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (s : ℂ)))‖ ≤ Real.cosh (Real.pi * x) := by
  obtain ⟨_, hre, him⟩ := cosh_sinh_pi_add_I_parts x s
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, hre, him]
  have hch : Real.sinh (Real.pi * x) ^ 2 = Real.cosh (Real.pi * x) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * x)]
  have hsn : Real.sin (Real.pi * s) ^ 2 = 1 - Real.cos (Real.pi * s) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi * s)]
  rw [show Real.sinh (Real.pi * x) * Real.cos (Real.pi * s) *
      (Real.sinh (Real.pi * x) * Real.cos (Real.pi * s)) =
      Real.sinh (Real.pi * x) ^ 2 * Real.cos (Real.pi * s) ^ 2 by ring,
    show Real.cosh (Real.pi * x) * Real.sin (Real.pi * s) *
      (Real.cosh (Real.pi * x) * Real.sin (Real.pi * s)) =
      Real.cosh (Real.pi * x) ^ 2 * Real.sin (Real.pi * s) ^ 2 by ring, hch, hsn]
  nlinarith [sq_nonneg (Real.cos (Real.pi * s)), sq_nonneg (Real.sinh (Real.pi * x))]

private lemma takahashiKernelComplex_shift_norm_le {s r : ℝ} (hs : |s| ≤ r) (hr : r < 1 / 2)
    (x : ℝ) : ‖takahashiKernelComplex ((x : ℂ) + Complex.I * (s : ℂ))‖ ≤
      (1 / Real.cos (Real.pi * r)) * takahashiKernel x := by
  have hcos_r : 0 < Real.cos (Real.pi * r) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos, abs_nonneg s, hs], by nlinarith [Real.pi_pos, hr]⟩
  rw [takahashiKernelComplex_def, takahashiKernel_def, Complex.norm_div, norm_one,
    Complex.norm_mul, Complex.norm_ofNat]
  exact (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (cosh_pi_add_I_norm_ge x s r hs hr) zero_le_two)).trans_eq (by ring)

private lemma shifted_takahashi_integrable (ω : ℝ) {ζ : ℝ} (hζ : |ζ| < 1 / 2) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (x * ω : ℝ)) *
      takahashiKernelComplex ((x : ℂ) + Complex.I * (ζ : ℂ))) := by
  refine (integrable_takahashiKernel.const_mul (1 / Real.cos (Real.pi * ζ))).mono'
    (Continuous.aestronglyMeasurable (Continuous.mul (by fun_prop) ?_)) (.of_forall fun x ↦ ?_)
  · rw [show takahashiKernelComplex = fun z ↦ 1 / (2 * Complex.cosh ((Real.pi : ℂ) * z)) from
      funext takahashiKernelComplex_def]
    exact Continuous.div continuous_const (by fun_prop) fun y h0 ↦ by
      have hp := cosh_re_pos_of_abs_lt_half hζ y
      rw [show Complex.cosh ((Real.pi : ℂ) * ((y : ℂ) + Complex.I * (ζ : ℂ))) = 0 by
        simpa [two_ne_zero] using h0] at hp; simp at hp
  · rw [Complex.norm_mul, Complex.norm_exp, show (Complex.I * (x * ω : ℝ)).re = 0 by simp,
      Real.exp_zero, one_mul]
    have hc := takahashiKernelComplex_shift_norm_le le_rfl hζ x
    rwa [← abs_of_pos Real.pi_pos, ← abs_mul, Real.cos_abs] at hc

private lemma shifted_takahashi_integral_const (ω : ℝ) {ζ : ℝ} (hζ : |ζ| < 1 / 2) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) *
        takahashiKernelComplex ((x : ℂ) + Complex.I * (ζ : ℂ)) =
      (Complex.exp ((ω * ζ : ℝ) : ℂ)) / (2 * Complex.cosh ((ω / 2 : ℝ) : ℂ)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (ω : ℂ) * z) * takahashiKernelComplex z
  let H : ℝ → ℂ := fun t ↦ ∫ x : ℝ, f ((x : ℂ) + Complex.I * (t : ℂ))
  have hf_shift : ∀ t x : ℝ, f ((x : ℂ) + Complex.I * (t : ℂ)) =
      Complex.exp (-((ω * t : ℝ) : ℂ)) * (Complex.exp (Complex.I * (x * ω : ℝ)) *
        takahashiKernelComplex ((x : ℂ) + Complex.I * (t : ℂ))) := fun t x ↦ by
    dsimp [f]; rw [← mul_assoc, ← Complex.exp_add]; congr 2
    rw [mul_add]
    calc Complex.I * (ω : ℂ) * (x : ℂ) + Complex.I * (ω : ℂ) * (Complex.I * (t : ℂ))
        = Complex.I * ((x * ω : ℝ) : ℂ) + (Complex.I * Complex.I) * ((ω * t : ℝ) : ℂ) := by
            push_cast; ring
      _ = -((ω * t : ℝ) : ℂ) + Complex.I * ((x * ω : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; ring
  have hf_eq0 : H 0 = 1 / (2 * Complex.cosh ((ω / 2 : ℝ) : ℂ)) := by
    dsimp [H, f]; simp only [mul_zero, add_zero]
    rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        takahashiKernelComplex (x : ℂ)) =
        fun x : ℝ ↦ Complex.exp (Complex.I * (x * ω : ℝ)) * (takahashiKernel x : ℂ) by
      ext x; rw [takahashiKernelComplex_def, takahashiKernel_def,
        show (Real.pi : ℂ) * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cosh]; push_cast; congr 2; ring, fourier_takahashiKernel ω]
  let r : ℝ := (|ζ| + 1 / 2) / 2
  have hr_pos : 0 < r := by positivity
  have hζ_r : |ζ| < r := by dsimp [r]; linarith
  have hr_lt : r < 1 / 2 := by dsimp [r]; linarith
  have hcos_r : 0 < Real.cos (Real.pi * r) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let f' : ℂ → ℂ := fun z ↦
    (Complex.I * (ω : ℂ) * Complex.cosh ((Real.pi : ℂ) * z) -
      (Real.pi : ℂ) * Complex.sinh ((Real.pi : ℂ) * z)) *
        Complex.exp (Complex.I * (ω : ℂ) * z) / (2 * Complex.cosh ((Real.pi : ℂ) * z) ^ 2)
  have hf_deriv : ∀ t ∈ Ioo (-r) r, ∀ x : ℝ,
      HasDerivAt f (f' ((x : ℂ) + Complex.I * (t : ℂ))) ((x : ℂ) + Complex.I * (t : ℂ)) :=
    fun t ht x ↦ by
      let z : ℂ := (x : ℂ) + Complex.I * (t : ℂ)
      have ht_abs : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith [ht.1, hr_lt], by linarith [ht.2, hr_lt]⟩
      have hc0 : Complex.cosh ((Real.pi : ℂ) * z) ≠ 0 := fun h0 ↦ by
        have hp := cosh_re_pos_of_abs_lt_half ht_abs x; rw [h0] at hp; simp at hp
      rw [show f = fun w : ℂ ↦ Complex.exp (Complex.I * (ω : ℂ) * w) /
          (2 * Complex.cosh ((Real.pi : ℂ) * w)) by
        ext w; dsimp [f]; rw [takahashiKernelComplex_def]; ring]
      have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.I * (ω : ℂ) * w))
          (Complex.exp (Complex.I * (ω : ℂ) * z) * (Complex.I * (ω : ℂ))) z := by
        simpa using ((hasDerivAt_id z).const_mul (Complex.I * (ω : ℂ))).cexp
      have h2 : HasDerivAt (fun w : ℂ ↦ 2 * Complex.cosh ((Real.pi : ℂ) * w))
          (2 * (Complex.sinh ((Real.pi : ℂ) * z) * (Real.pi : ℂ))) z := by
        simpa using (((hasDerivAt_id z).const_mul (Real.pi : ℂ)).ccosh).const_mul 2
      convert h1.div h2 (mul_ne_zero two_ne_zero hc0) using 1; dsimp [f', z]; field_simp [hc0]
  have hH_deriv : ∀ t ∈ Ioo (-r) r, HasDerivAt H 0 t := fun t ht ↦ by
    let B : ℝ := (|ω| + Real.pi / Real.cos (Real.pi * r)) * Real.exp (|ω| * r) /
      Real.cos (Real.pi * r)
    have ht_abs : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith [ht.1, hr_lt], by linarith [ht.2, hr_lt]⟩
    have hf_int_t : Integrable (fun x : ℝ ↦ f ((x : ℂ) + Complex.I * (t : ℂ))) :=
      ((shifted_takahashi_integrable ω ht_abs).const_mul
        (Complex.exp (-((ω * t : ℝ) : ℂ)))).congr (.of_forall fun x ↦ (hf_shift t x).symm)
    have hexp_b : ∀ s : ℝ, |s| ≤ r → ‖Complex.exp (-((ω * s : ℝ) : ℂ))‖ ≤ Real.exp (|ω| * r) := by
      intro s hs
      rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_le_exp]
      exact (neg_le_abs _).trans
        ((abs_mul ω s).trans_le (mul_le_mul_of_nonneg_left hs (abs_nonneg ω)))
    have hbound : ∀ x : ℝ, ∀ s ∈ Ioo (-r) r,
        ‖Complex.I * f' ((x : ℂ) + Complex.I * (s : ℂ))‖ ≤ B * takahashiKernel x :=
      fun x s hs ↦ by
      have hs_abs : |s| ≤ r := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      let z : ℂ := (x : ℂ) + Complex.I * (s : ℂ)
      have hcn := cosh_pi_add_I_norm_ge x s r hs_abs hr_lt
      have hc_pos : 0 < ‖Complex.cosh ((Real.pi : ℂ) * z)‖ :=
        lt_of_lt_of_le (mul_pos (Real.cosh_pos _) hcos_r) hcn
      have hexp : ‖Complex.exp (Complex.I * (ω : ℂ) * z)‖ ≤ Real.exp (|ω| * r) := by
        rw [Complex.norm_exp, show (Complex.I * (ω : ℂ) * z).re = -(ω * s) by dsimp [z]; simp]
        simpa [Complex.norm_exp] using hexp_b s hs_abs
      have hnum : ‖Complex.I * (ω : ℂ) * Complex.cosh ((Real.pi : ℂ) * z) -
            (Real.pi : ℂ) * Complex.sinh ((Real.pi : ℂ) * z)‖ ≤
          (|ω| + Real.pi / Real.cos (Real.pi * r)) * ‖Complex.cosh ((Real.pi : ℂ) * z)‖ := by
        have hcr : Real.pi * Real.cosh (Real.pi * x) ≤
            (Real.pi / Real.cos (Real.pi * r)) * ‖Complex.cosh ((Real.pi : ℂ) * z)‖ :=
          (mul_le_mul_of_nonneg_left ((le_div_iff₀ hcos_r).mpr hcn) Real.pi_pos.le).trans_eq
            (by ring)
        calc _ ≤ ‖Complex.I * (ω : ℂ) * Complex.cosh ((Real.pi : ℂ) * z)‖ +
              ‖(Real.pi : ℂ) * Complex.sinh ((Real.pi : ℂ) * z)‖ := norm_sub_le _ _
          _ ≤ |ω| * ‖Complex.cosh ((Real.pi : ℂ) * z)‖ + Real.pi * Real.cosh (Real.pi * x) := by
              have hsh := sinh_pi_add_I_norm_le x s
              simp only [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos Real.pi_pos]; gcongr
          _ ≤ _ := by linarith
      rw [show ‖Complex.I * f' z‖ = ‖Complex.I * (ω : ℂ) * Complex.cosh ((Real.pi : ℂ) * z) -
          (Real.pi : ℂ) * Complex.sinh ((Real.pi : ℂ) * z)‖ *
          ‖Complex.exp (Complex.I * (ω : ℂ) * z)‖ / (2 * ‖Complex.cosh ((Real.pi : ℂ) * z)‖ ^ 2)
        by dsimp [f']; rw [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_div,
          Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_pow],
        takahashiKernel_def]
      calc _ ≤ ((|ω| + Real.pi / Real.cos (Real.pi * r)) * ‖Complex.cosh ((Real.pi : ℂ) * z)‖) *
              Real.exp (|ω| * r) / (2 * ‖Complex.cosh ((Real.pi : ℂ) * z)‖ ^ 2) := by gcongr
        _ = (|ω| + Real.pi / Real.cos (Real.pi * r)) * Real.exp (|ω| * r) /
              (2 * ‖Complex.cosh ((Real.pi : ℂ) * z)‖) := by field_simp [hc_pos.ne']
        _ ≤ B * (1 / (2 * Real.cosh (Real.pi * x))) :=
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hcn zero_le_two)).trans_eq (by dsimp [B]; ring)
    have hF_meas : ∀ᶠ s : ℝ in 𝓝 t,
        AEStronglyMeasurable (fun x : ℝ ↦ f ((x : ℂ) + Complex.I * (s : ℂ))) volume := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hs_abs : |s| < 1 / 2 := abs_lt.mpr ⟨by linarith [hs.1, hr_lt], by linarith [hs.2, hr_lt]⟩
      exact (((shifted_takahashi_integrable ω hs_abs).const_mul
        (Complex.exp (-((ω * s : ℝ) : ℂ)))).congr
        (.of_forall fun x ↦ (hf_shift s x).symm)).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable
        (fun x : ℝ ↦ Complex.I * f' ((x : ℂ) + Complex.I * (t : ℂ))) volume := by
      refine Continuous.aestronglyMeasurable (Continuous.mul continuous_const
        (Continuous.div (Continuous.mul (by fun_prop) (by fun_prop)) (by fun_prop) fun x h0 ↦ ?_))
      have hp := cosh_re_pos_of_abs_lt_half ht_abs x
      rw [show Complex.cosh ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (t : ℂ))) = 0 by
        simpa [mul_eq_zero, sq_eq_zero_iff] using h0] at hp; simp at hp
    have h_diff_t : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), ∀ s ∈ Ioo (-r) r,
        HasDerivAt (fun u : ℝ ↦ f ((x : ℂ) + Complex.I * (u : ℂ)))
          (Complex.I * f' ((x : ℂ) + Complex.I * (s : ℂ))) s := by
      filter_upwards with x s hs
      have harg : HasDerivAt (fun u : ℝ ↦ (x : ℂ) + Complex.I * (u : ℂ)) Complex.I s := by
        simpa using ((hasDerivAt_id s).ofReal_comp.const_mul Complex.I).const_add (x : ℂ)
      exact ((hf_deriv s hs x).scomp s harg).congr_deriv (smul_eq_mul _ _)
    obtain ⟨hF'_int, hderiv_H⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (isOpen_Ioo.mem_nhds ht) hF_meas hf_int_t hF'_meas
      (.of_forall hbound) (integrable_takahashiKernel.const_mul B) h_diff_t
    have hzero_int : ∫ x : ℝ, Complex.I * f' ((x : ℂ) + Complex.I * (t : ℂ)) = 0 := by
      rw [integral_const_mul]
      have hfx_deriv : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ f ((u : ℂ) + Complex.I * (t : ℂ)))
            (f' ((x : ℂ) + Complex.I * (t : ℂ))) x := fun x ↦ by
        have harg : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + Complex.I * (t : ℂ)) (1 : ℂ) x := by
          simpa using (hasDerivAt_id x).ofReal_comp.add_const (Complex.I * (t : ℂ))
        exact ((hf_deriv t ht x).scomp x harg).congr_deriv (one_smul _ _)
      have hfx_int : Integrable (fun x : ℝ ↦ f' ((x : ℂ) + Complex.I * (t : ℂ))) :=
        (hF'_int.const_mul (-Complex.I)).congr (.of_forall fun _ ↦ by
          simp [← mul_assoc, Complex.I_mul_I])
      have hbx : ∀ x : ℝ, ‖f ((x : ℂ) + Complex.I * (t : ℂ))‖ ≤
          (Real.exp (|ω| * r) / Real.cos (Real.pi * r)) * takahashiKernel x := fun x ↦ by
        have ht_le : |t| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hf_shift t x, Complex.norm_mul, Complex.norm_mul,
          show ‖Complex.exp (Complex.I * ((x * ω : ℝ) : ℂ))‖ = 1 by rw [Complex.norm_exp]; simp,
          one_mul]
        exact (mul_le_mul (hexp_b t ht_le) (takahashiKernelComplex_shift_norm_le ht_le hr_lt x)
          (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
      have hlim0 : ∀ l ∈ ({atBot, atTop} : Set (Filter ℝ)),
          Tendsto (fun x : ℝ ↦ f ((x : ℂ) + Complex.I * (t : ℂ))) l (𝓝 0) := fun l hl ↦ by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hc : Tendsto (fun x : ℝ ↦ Real.cosh (Real.pi * x)) l atTop := by
          rcases hl with rfl | rfl
          · exact tendsto_cosh_atBot_local.comp (tendsto_id.const_mul_atBot Real.pi_pos)
          · exact tendsto_cosh_atTop_local.comp (tendsto_id.const_mul_atTop Real.pi_pos)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) hbx ?_
        simpa using (show Tendsto takahashiKernel l (𝓝 0) by
          rw [show takahashiKernel = fun x : ℝ ↦ 1 / (2 * Real.cosh (Real.pi * x)) from
            funext takahashiKernel_def]
          exact tendsto_const_nhds.div_atTop (hc.const_mul_atTop zero_lt_two)).const_mul _
      rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hfx_deriv hfx_int
        (hlim0 atBot (by simp)) (hlim0 atTop (by simp)), sub_zero, mul_zero]
    rwa [hzero_int] at hderiv_H
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hH_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hH_deriv t ht).deriv) (abs_lt.mp hζ_r) ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  have hHζ : H ζ = Complex.exp (-((ω * ζ : ℝ) : ℂ)) *
      ∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) *
        takahashiKernelComplex ((x : ℂ) + Complex.I * (ζ : ℂ)) := by
    dsimp [H]; rw [← integral_const_mul]; exact integral_congr_ae (.of_forall (hf_shift ζ))
  have hc0 : Complex.cosh ((ω / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh, Complex.ofReal_ne_zero]; exact (Real.cosh_pos _).ne'
  refine eq_div_of_mul_eq (mul_ne_zero two_ne_zero hc0) ?_
  calc (∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) *
          takahashiKernelComplex ((x : ℂ) + Complex.I * (ζ : ℂ))) *
        (2 * Complex.cosh ((ω / 2 : ℝ) : ℂ))
      = Complex.exp ((ω * ζ : ℝ) : ℂ) * H ζ * (2 * Complex.cosh ((ω / 2 : ℝ) : ℂ)) := by
          rw [hHζ, ← mul_assoc (Complex.exp ((ω * ζ : ℝ) : ℂ)), ← Complex.exp_add,
            add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp ((ω * ζ : ℝ) : ℂ) := by rw [hconst, hf_eq0]; field_simp [hc0]

/-- Shifted Fourier transform of `shiftedSechKernel ζ` for `|ζ| < 1 / 2`:
`∫ x, exp (I * x * ω) * shiftedSechKernel ζ x = 2 * cosh (ζ * ω) / cosh (ω / 2)`. -/
theorem fourier_shiftedSechKernel {ζ : ℝ} (hζ : |ζ| < 1 / 2) (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) * (shiftedSechKernel ζ x : ℂ) =
      2 * Complex.cosh ((ζ * ω : ℝ) : ℂ) / Complex.cosh ((ω / 2 : ℝ) : ℂ) := by
  have hζ_neg : |-ζ| < 1 / 2 := by simpa [abs_neg] using hζ
  have hpair : ∀ x : ℝ, (shiftedSechKernel ζ x : ℂ) =
      2 * (takahashiKernelComplex ((x : ℂ) + Complex.I * (ζ : ℂ)) +
        takahashiKernelComplex ((x : ℂ) - Complex.I * (ζ : ℂ))) := fun x ↦ by
    rw [shiftedSechKernel_def]
    let w : ℂ := takahashiKernelComplex ((x : ℂ) + Complex.I * (ζ : ℂ))
    have hw_conj : takahashiKernelComplex ((x : ℂ) - Complex.I * (ζ : ℂ)) = starRingEnd ℂ w := by
      dsimp [w]; rw [takahashiKernelComplex_def, takahashiKernelComplex_def,
        ← show starRingEnd ℂ ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (ζ : ℂ))) =
            (Real.pi : ℂ) * ((x : ℂ) - Complex.I * (ζ : ℂ)) by
          simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring,
        Complex.cosh_conj]; simp only [one_div, map_inv₀, map_mul, map_ofNat]
    rw [hw_conj, Complex.add_conj w]; simp only [Complex.ofReal_re]; push_cast; ring
  have hint : (∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) * (shiftedSechKernel ζ x : ℂ)) =
      2 * ((∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) *
            takahashiKernelComplex ((x : ℂ) + Complex.I * (ζ : ℂ))) +
          (∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) *
            takahashiKernelComplex ((x : ℂ) + Complex.I * ((-ζ : ℝ) : ℂ)))) := by
    rw [← integral_add (shifted_takahashi_integrable ω hζ)
        (shifted_takahashi_integrable ω hζ_neg), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [hpair x, Complex.ofReal_neg, mul_neg, ← sub_eq_add_neg]; ring)
  rw [hint, shifted_takahashi_integral_const ω hζ, shifted_takahashi_integral_const ω hζ_neg]
  have hc : Complex.cosh ((ζ * ω : ℝ) : ℂ) =
      (Complex.exp ((ω * ζ : ℝ) : ℂ) + Complex.exp (-((ω * ζ : ℝ) : ℂ))) / 2 := by
    rw [← Complex.ofReal_cosh, Real.cosh_eq, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_ofNat]
    congr 3 <;> push_cast <;> ring
  have hc0 : Complex.cosh ((ω / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh, Complex.ofReal_ne_zero]; exact (Real.cosh_pos _).ne'
  rw [hc]; push_cast; field_simp [hc0]

theorem fourier_shiftedSechKernel_real {ζ : ℝ} (hζ : |ζ| < 1 / 2) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (shiftedSechKernel ζ x : ℂ)) ξ =
      2 * Complex.cosh ((2 * Real.pi * ζ * ξ : ℝ) : ℂ) /
        Complex.cosh ((Real.pi * ξ : ℝ) : ℂ) := by
  rw [fourier_ofReal_eq_phys, fourier_shiftedSechKernel hζ (-2 * Real.pi * ξ)]
  congr 1
  · congr 1; rw [← Complex.ofReal_cosh, ← Complex.ofReal_cosh]; congr 1
    rw [show ζ * (-2 * Real.pi * ξ) = -(2 * Real.pi * ζ * ξ) by ring, Real.cosh_neg]
  · rw [← Complex.ofReal_cosh, ← Complex.ofReal_cosh]; congr 1
    rw [show -2 * Real.pi * ξ / 2 = -(Real.pi * ξ) by ring, Real.cosh_neg]

end Papers.arxiv_2508_19330

end

end
