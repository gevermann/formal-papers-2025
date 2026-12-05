module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas, Monika Pandey,
"The Complex-Step Integral Transform", arXiv:2512.09459 (v1), https://arxiv.org/abs/2512.09459.
Original paper copyright (c) 2025 Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas,
Monika Pandey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral
public import PaperLib.Analysis.SpecialFunctions.Mehler
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2512_09459.Core

import PaperLib.Analysis.SpecialFunctions.ShiBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2512_09459.SingleOneSided
import Papers.arxiv_2512_09459.Theorems

/-!
# Complex-Step Integral Transform: Real Analytical Examples

This module formalizes the closed-form evaluations and small-step derivative limits of the
Complex-Step Integral Transform on the real-valued test functions of Section 3.1 and Table 1 of
Abreu, Durand, Kamm, Thomas, and Pandey,
*The Complex-Step Integral Transform* (`arXiv:2512.09459v1`).

## Main declarations

* **Trigonometric kernels**:
  - `Papers.arxiv_2512_09459.csit_sin_mul`, `Papers.arxiv_2512_09459.csit_sin`,
    `Papers.arxiv_2512_09459.tendsto_csit_sin`, `Papers.arxiv_2512_09459.csitSingle_sin_mul`:
    exact evaluation on $z \mapsto \sin(k z)$ and $z \mapsto \sin z$ via $\mathrm{Shi}(Z k) / Z$
    and $\mathrm{sinc}(k H)$, single-step ($H = 0$) evaluation, and convergence to $\cos x$.
  - `Papers.arxiv_2512_09459.csit_cos_mul`, `Papers.arxiv_2512_09459.csit_cos`,
    `Papers.arxiv_2512_09459.tendsto_csit_cos`: exact evaluation on $z \mapsto \cos(k z)$ and
    $z \mapsto \cos z$, and convergence to $-\sin x$.
* **Real exponential kernel**:
  - `Papers.arxiv_2512_09459.csit_exp`, `Papers.arxiv_2512_09459.tendsto_csit_exp`:
    exact evaluation $(\mathcal{C}_{H,Z}\exp)(x) = \frac{\mathrm{Si}(Z)}{2 H Z}(e^{x+H} - e^{x-H})$
    and convergence to $e^x$.
* **Gaussian pulse ($f(z) = e^{-z^2}$)**:
  - `Papers.arxiv_2512_09459.integral_im_exp_neg_sq`: exact error-function primitive for
    $\int_0^Z \mathrm{Im}[e^{-(u + i\tau)^2}]\,d\tau$.
  - `Papers.arxiv_2512_09459.tendsto_csit_gaussian`: small-step convergence
    $(\mathcal{C}_{H,Z}(z \mapsto e^{-z^2}))(x) \to -2 x e^{-x^2}$ as $(H, Z) \to (0^+, 0^+)$.

## Source correspondence

* `CSHT_V0.tex` (`arXiv:2512.09459v1`):
  - Section 3.1 & Table 1:
    `Papers.arxiv_2512_09459.csit_sin_mul`, `Papers.arxiv_2512_09459.csit_sin`,
    `Papers.arxiv_2512_09459.csitSingle_sin_mul`, `Papers.arxiv_2512_09459.csit_cos_mul`,
    `Papers.arxiv_2512_09459.csit_cos`, `Papers.arxiv_2512_09459.csit_exp`,
    `Papers.arxiv_2512_09459.integral_im_exp_neg_sq`,
    `Papers.arxiv_2512_09459.tendsto_csit_gaussian`.

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on the $Z^{-1}$ normalization
factor in the trigonometric and exponential formulas and the $\tau^{-1}$ integrand weight in the
Gaussian error-function expression.
-/

public section

namespace Papers.arxiv_2512_09459

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Real

/-! ### Small-step convergence helper for entire real-on-`ℝ` functions -/

private lemma tendsto_csit_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hreal : ∀ y : ℝ, (f (y : ℂ)).im = 0) (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ csit p.1 p.2 f x)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ((deriv f (x : ℂ)).re)) := by
  have hK : IsCompact (csitRect x 1 1) := by
    rw [csitRect_eq_image]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hf3_cont : ContinuousOn (iteratedDeriv 3 f) (csitRect x 1 1) :=
    (differentiableOn_iteratedDeriv_of_isOpen isOpen_univ hf.differentiableOn 3).continuousOn.mono
      (subset_univ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf3_cont
  set M : ℝ := max C 0
  have hB_cont : Continuous (fun p : ℝ × ℝ ↦ (M / 6) * p.1 ^ 2 + (M / 18) * p.2 ^ 2) := by
    fun_prop
  have hB_lim : Tendsto (fun p : ℝ × ℝ ↦ (M / 6) * p.1 ^ 2 + (M / 18) * p.2 ^ 2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun p : ℝ × ℝ ↦ (M / 6) * p.1 ^ 2 + (M / 18) * p.2 ^ 2)
        (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
      simpa using (hB_cont.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).tendsto
    rw [nhds_prod_eq] at h0
    exact h0.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB_lim
  filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ioo_mem_nhdsGT one_pos)]
    with p ⟨hp1, hp2⟩
  rw [Real.norm_eq_abs]
  refine abs_csit_sub_deriv_le (analyticOnNhd_of_differentiable hf _) hp1.1 hp2.1
    (fun η _ ↦ hreal (x + η)) fun z hz ↦ ?_
  have hz1 : z ∈ csitRect x 1 1 := by
    rw [mem_csitRect_iff] at hz ⊢
    exact ⟨by linarith [hz.1, hp1.2], by linarith [hz.2.1, hp1.2], hz.2.2.1,
      hz.2.2.2.trans hp2.2.le⟩
  exact (hC z hz1).trans (le_max_left C 0)

/-! ### Trigonometric examples: sine and cosine -/

/-- Exact evaluation of the symmetric CSIT on $f(z) = \sin(k z)$ for $H > 0$ and $Z > 0$:
$(\mathcal{C}_{H,Z}\sin(k\,\cdot))(x) = \frac{\mathrm{Shi}(Z k)}{Z}\,\mathrm{sinc}(k H)\,\cos(k x)$.
-/
theorem csit_sin_mul {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (k x : ℝ) :
    csit H Z (fun z : ℂ ↦ Complex.sin ((k : ℂ) * z)) x =
      (Real.hyperbolicSineIntegral (Z * k) / Z) * Real.sinc (k * H) * Real.cos (k * x) := by
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.sin ((k : ℂ) * z)) (csitRect x H Z) :=
    analyticOnNhd_of_differentiable
      (Complex.differentiable_sin.comp (differentiable_id.const_mul (k : ℂ))) _
  have hlim := tendsto_csitTrunc hf hH hZ fun η _ ↦ by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_im]
  rw [csit_def, hlim.limUnder_eq]
  have him : ∀ η τ : ℝ,
      (Complex.sin ((k : ℂ) * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I))).im =
        Real.cos (k * (x + η)) * Real.sinh (k * τ) := fun η τ ↦ by
    have heq : (k : ℂ) * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
        ((k * (x + η) : ℝ) : ℂ) + ((k * τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
  have hinner : ∀ η : ℝ,
      ∫ τ in (0 : ℝ)..Z,
        (Complex.sin ((k : ℂ) * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I))).im / τ =
        Real.cos (k * (x + η)) * Real.hyperbolicSineIntegral (Z * k) := fun η ↦ by
    simp_rw [him η, mul_div_assoc, intervalIntegral.integral_const_mul,
      Real.integral_sinh_mul_div k Z, mul_comm k Z]
  simp_rw [hinner, intervalIntegral.integral_mul_const]
  have hcos_int : ∫ η in (-H)..H, Real.cos (k * (x + η)) =
      2 * H * Real.sinc (k * H) * Real.cos (k * x) := by
    by_cases hk : k = 0
    · subst hk; simp; ring
    · have hprim : ∀ η ∈ uIcc (-H) H,
          HasDerivAt (fun t : ℝ ↦ Real.sin (k * (x + t)) / k) (Real.cos (k * (x + η))) η :=
        fun η _ ↦ by
          have hd := ((((hasDerivAt_id η).const_add x).const_mul k).sin).div_const k
          exact hd.congr_deriv (by dsimp; field_simp [hk])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((by fun_prop : Continuous fun η : ℝ ↦ Real.cos (k * (x + η))).intervalIntegrable (-H) H)]
      have hdiff : Real.sin (k * (x + H)) - Real.sin (k * (x + -H)) =
          2 * Real.sin (k * H) * Real.cos (k * x) := by
        rw [show k * (x + H) = k * x + k * H by ring,
          show k * (x + -H) = k * x - k * H by ring, Real.sin_add, Real.sin_sub]
        ring
      rw [← sub_div, hdiff, Real.sinc_of_ne_zero (mul_ne_zero hk hH.ne')]
      field_simp [hk, hH.ne']
  rw [hcos_int]
  field_simp [hH.ne', hZ.ne']

/-- Unit-wavenumber sine evaluation ($k = 1$):
$(\mathcal{C}_{H,Z}\sin)(x) = \frac{\mathrm{Shi}(Z)}{Z}\frac{\sin H}{H}\cos x$. -/
theorem csit_sin {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x : ℝ) :
    csit H Z Complex.sin x =
      (Real.hyperbolicSineIntegral Z / Z) * (Real.sin H / H) * Real.cos x := by
  simpa [Real.sinc_of_ne_zero hH.ne'] using csit_sin_mul hH hZ 1 x

/-- Small-step limit of the sine CSIT: as $(H, Z) \to (0^+, 0^+)$,
$(\mathcal{C}_{H,Z}\sin)(x) \to \cos x$. -/
theorem tendsto_csit_sin (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ csit p.1 p.2 Complex.sin x)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.cos x)) := by
  have h := tendsto_csit_of_entire Complex.differentiable_sin
    (fun y ↦ by rw [← Complex.ofReal_sin, Complex.ofReal_im]) x
  rwa [Complex.deriv_sin, ← Complex.ofReal_cos, Complex.ofReal_re] at h

/-- Single-step ($H = 0$) CSIT evaluation on $f(z) = \sin(k z)$ for $Z > 0$:
$(\mathcal{C}_{0,Z}\sin(k\,\cdot))(x) = \frac{\mathrm{Shi}(Z k)}{Z}\cos(k x)$. -/
theorem csitSingle_sin_mul {Z : ℝ} (hZ : 0 < Z) (k x : ℝ) :
    csitSingle Z (fun z : ℂ ↦ Complex.sin ((k : ℂ) * z)) x =
      (Real.hyperbolicSineIntegral (Z * k) / Z) * Real.cos (k * x) := by
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.sin ((k : ℂ) * z)) (csitSingleSeg x Z) :=
    analyticOnNhd_of_differentiable
      (Complex.differentiable_sin.comp (differentiable_id.const_mul (k : ℂ))) _
  have hlim := tendsto_csitSingleTrunc hf hZ
    (by rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_im])
  rw [csitSingle_def, hlim.limUnder_eq]
  have him : ∀ τ : ℝ,
      (Complex.sin ((k : ℂ) * ((x : ℂ) + (τ : ℂ) * Complex.I))).im =
        Real.cos (k * x) * Real.sinh (k * τ) := fun τ ↦ by
    have heq : (k : ℂ) * ((x : ℂ) + (τ : ℂ) * Complex.I) =
        ((k * x : ℝ) : ℂ) + ((k * τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
  simp_rw [him, mul_div_assoc, intervalIntegral.integral_const_mul,
    Real.integral_sinh_mul_div k Z, mul_comm k Z]
  ring

/-- Exact evaluation of the symmetric CSIT on $f(z) = \cos(k z)$ for $H > 0$ and $Z > 0$:
$(\mathcal{C}_{H,Z}\cos(k\,\cdot))(x) =
-\frac{\mathrm{Shi}(Z k)}{Z}\,\mathrm{sinc}(k H)\,\sin(k x)$. -/
theorem csit_cos_mul {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (k x : ℝ) :
    csit H Z (fun z : ℂ ↦ Complex.cos ((k : ℂ) * z)) x =
      -(Real.hyperbolicSineIntegral (Z * k) / Z) * Real.sinc (k * H) * Real.sin (k * x) := by
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.cos ((k : ℂ) * z)) (csitRect x H Z) :=
    analyticOnNhd_of_differentiable
      (Complex.differentiable_cos.comp (differentiable_id.const_mul (k : ℂ))) _
  have hlim := tendsto_csitTrunc hf hH hZ fun η _ ↦ by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_im]
  rw [csit_def, hlim.limUnder_eq]
  have him : ∀ η τ : ℝ,
      (Complex.cos ((k : ℂ) * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I))).im =
        -(Real.sin (k * (x + η)) * Real.sinh (k * τ)) := fun η τ ↦ by
    have heq : (k : ℂ) * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
        ((k * (x + η) : ℝ) : ℂ) + ((k * τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_sub]
  have hinner : ∀ η : ℝ,
      ∫ τ in (0 : ℝ)..Z,
        (Complex.cos ((k : ℂ) * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I))).im / τ =
        -(Real.sin (k * (x + η)) * Real.hyperbolicSineIntegral (Z * k)) := fun η ↦ by
    simp_rw [him η, neg_div, intervalIntegral.integral_neg, mul_div_assoc,
      intervalIntegral.integral_const_mul, Real.integral_sinh_mul_div k Z, mul_comm k Z]
  simp_rw [hinner, intervalIntegral.integral_neg, intervalIntegral.integral_mul_const]
  have hsin_int : ∫ η in (-H)..H, Real.sin (k * (x + η)) =
      2 * H * Real.sinc (k * H) * Real.sin (k * x) := by
    by_cases hk : k = 0
    · subst hk; simp
    · have hprim : ∀ η ∈ uIcc (-H) H,
          HasDerivAt (fun t : ℝ ↦ -Real.cos (k * (x + t)) / k) (Real.sin (k * (x + η))) η :=
        fun η _ ↦ by
          have hd := ((((hasDerivAt_id η).const_add x).const_mul k).cos.neg).div_const k
          exact hd.congr_deriv (by dsimp; field_simp [hk])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((by fun_prop : Continuous fun η : ℝ ↦ Real.sin (k * (x + η))).intervalIntegrable (-H) H)]
      have hdiff : -Real.cos (k * (x + H)) - -Real.cos (k * (x + -H)) =
          2 * Real.sin (k * H) * Real.sin (k * x) := by
        rw [show k * (x + H) = k * x + k * H by ring,
          show k * (x + -H) = k * x - k * H by ring, Real.cos_add, Real.cos_sub]
        ring
      rw [← sub_div, hdiff, Real.sinc_of_ne_zero (mul_ne_zero hk hH.ne')]
      field_simp [hk, hH.ne']
  rw [hsin_int]
  field_simp [hH.ne', hZ.ne']

/-- Unit-wavenumber cosine evaluation ($k = 1$):
$(\mathcal{C}_{H,Z}\cos)(x) = -\frac{\mathrm{Shi}(Z)}{Z}\frac{\sin H}{H}\sin x$. -/
theorem csit_cos {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x : ℝ) :
    csit H Z Complex.cos x =
      -(Real.hyperbolicSineIntegral Z / Z) * (Real.sin H / H) * Real.sin x := by
  simpa [Real.sinc_of_ne_zero hH.ne'] using csit_cos_mul hH hZ 1 x

/-- Small-step limit of the cosine CSIT: as $(H, Z) \to (0^+, 0^+)$,
$(\mathcal{C}_{H,Z}\cos)(x) \to -\sin x$. -/
theorem tendsto_csit_cos (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ csit p.1 p.2 Complex.cos x)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-Real.sin x)) := by
  have h := tendsto_csit_of_entire Complex.differentiable_cos
    (fun y ↦ by rw [← Complex.ofReal_cos, Complex.ofReal_im]) x
  rwa [Complex.deriv_cos, Complex.neg_re, ← Complex.ofReal_sin, Complex.ofReal_re] at h

/-! ### Real exponential example -/

/-- Exact evaluation of the symmetric CSIT on $f(z) = \exp z$ for $H > 0$ and $Z > 0$ (with
$Z^{-1}$ normalization):
$(\mathcal{C}_{H,Z}\exp)(x) = \frac{\mathrm{Si}(Z)}{2 H Z}\,(e^{x + H} - e^{x - H})$. -/
theorem csit_exp {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x : ℝ) :
    csit H Z Complex.exp x =
      (Real.sineIntegral Z / (2 * H * Z)) * (Real.exp (x + H) - Real.exp (x - H)) := by
  have hf : AnalyticOnNhd ℂ Complex.exp (csitRect x H Z) :=
    analyticOnNhd_of_differentiable Complex.differentiable_exp _
  have hlim := tendsto_csitTrunc hf hH hZ fun η _ ↦ by
    rw [← Complex.ofReal_exp, Complex.ofReal_im]
  rw [csit_def, hlim.limUnder_eq]
  have him : ∀ η τ : ℝ,
      (Complex.exp (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im =
        Real.exp (x + η) * Real.sin τ := fun η τ ↦ by
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero,
      zero_add]
  have hinner : ∀ η : ℝ,
      ∫ τ in (0 : ℝ)..Z, (Complex.exp (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ =
        Real.exp (x + η) * Real.sineIntegral Z := fun η ↦ by
    simp_rw [him η, mul_div_assoc, intervalIntegral.integral_const_mul,
      ← Real.sineIntegral_eq_integral_sin_div Z]
  simp_rw [hinner, intervalIntegral.integral_mul_const]
  have hexp_int : ∫ η in (-H)..H, Real.exp (x + η) = Real.exp (x + H) - Real.exp (x - H) := by
    have hprim : ∀ η ∈ uIcc (-H) H,
        HasDerivAt (fun t : ℝ ↦ Real.exp (x + t)) (Real.exp (x + η)) η := fun η _ ↦ by
      simpa using ((hasDerivAt_id η).const_add x).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun η : ℝ ↦ Real.exp (x + η)).intervalIntegrable (-H) H),
      show x + -H = x - H by ring]
  rw [hexp_int]
  ring

/-- Small-step limit of the real exponential CSIT: as $(H, Z) \to (0^+, 0^+)$,
$(\mathcal{C}_{H,Z}\exp)(x) \to e^x$. -/
theorem tendsto_csit_exp (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ csit p.1 p.2 Complex.exp x)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.exp x)) := by
  have h := tendsto_csit_of_entire Complex.differentiable_exp
    (fun y ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_im]) x
  rwa [Complex.deriv_exp, ← Complex.ofReal_exp, Complex.ofReal_re] at h

/-! ### Gaussian pulse example -/

/-- Exact error-function antiderivative identity for the unweighted vertical Gaussian integral:
$\int_0^Z \mathrm{Im}\bigl[e^{-(u + i\tau)^2}\bigr]\,d\tau =
-\frac{\sqrt{\pi}}{4}\,\mathrm{Re}\bigl(\mathrm{erf}(u - i Z) + \mathrm{erf}(u + i Z) -
2\,\mathrm{erf}(u)\bigr)$. -/
theorem integral_im_exp_neg_sq (u Z : ℝ) :
    ∫ τ in (0 : ℝ)..Z, (Complex.exp (-((u : ℂ) + (τ : ℂ) * Complex.I) ^ 2)).im =
      -(Real.sqrt Real.pi / 4) *
        (Complex.erf ((u : ℂ) - (Z : ℂ) * Complex.I) +
          Complex.erf ((u : ℂ) + (Z : ℂ) * Complex.I) -
          2 * Complex.erf (u : ℂ)).re := by
  set c : ℂ := ((-(Real.sqrt Real.pi / 4) : ℝ) : ℂ)
  let G : ℝ → ℂ := fun t ↦
    c * (Complex.erf ((u : ℂ) - (t : ℂ) * Complex.I) +
      Complex.erf ((u : ℂ) + (t : ℂ) * Complex.I) - 2 * Complex.erf (u : ℂ))
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (G s).re)
      (Complex.exp (-((u : ℂ) + (t : ℂ) * Complex.I) ^ 2)).im t := fun t ↦ by
    have hd_sub : HasDerivAt (fun s : ℝ ↦ (u : ℂ) - (s : ℂ) * Complex.I) (-Complex.I) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_sub (u : ℂ)
    have hd_add : HasDerivAt (fun s : ℝ ↦ (u : ℂ) + (s : ℂ) * Complex.I) Complex.I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (u : ℂ)
    have he1 := (Complex.hasDerivAt_erf ((u : ℂ) - (t : ℂ) * Complex.I)).scomp t hd_sub
    have he2 := (Complex.hasDerivAt_erf ((u : ℂ) + (t : ℂ) * Complex.I)).scomp t hd_add
    have hG_d : HasDerivAt G
        (c * ((-Complex.I) * ((2 / Real.sqrt Real.pi : ℂ) *
            Complex.exp (-((u : ℂ) - (t : ℂ) * Complex.I) ^ 2)) +
          Complex.I * ((2 / Real.sqrt Real.pi : ℂ) *
            Complex.exp (-((u : ℂ) + (t : ℂ) * Complex.I) ^ 2)))) t := by
      exact (((he1.add he2).sub_const (2 * Complex.erf (u : ℂ))).const_mul c).congr_deriv
        (by simp [smul_eq_mul])
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hG_d
    refine hre.congr_deriv ?_
    set w : ℂ := Complex.exp (-((u : ℂ) + (t : ℂ) * Complex.I) ^ 2)
    have hconj : Complex.exp (-((u : ℂ) - (t : ℂ) * Complex.I) ^ 2) = starRingEnd ℂ w := by
      simp only [w, ← Complex.exp_conj]
      congr 1
      simp [map_neg, map_pow, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        sub_eq_add_neg]
    have hsimp :
        c * ((-Complex.I) * ((2 / Real.sqrt Real.pi : ℂ) *
            Complex.exp (-((u : ℂ) - (t : ℂ) * Complex.I) ^ 2)) +
          Complex.I * ((2 / Real.sqrt Real.pi : ℂ) * w)) =
        (w - starRingEnd ℂ w) / (2 * Complex.I) := by
      rw [hconj]
      simp only [c, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
      field_simp [hpi, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    simp only [Complex.reCLM_apply]
    rw [hsimp, Complex.sub_conj]
    have hdiv : ((2 * w.im : ℝ) : ℂ) * Complex.I / (2 * Complex.I) = (w.im : ℂ) := by
      push_cast; field_simp [Complex.I_ne_zero]
    rw [hdiv, Complex.ofReal_re]
  have hcont : Continuous (fun t : ℝ ↦
      (Complex.exp (-((u : ℂ) + (t : ℂ) * Complex.I) ^ 2)).im) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hG_deriv t) (hcont.intervalIntegrable 0 Z)
  have hG0 : (G 0).re = 0 := by
    have h0 : G 0 = 0 := by
      simp only [G, Complex.ofReal_zero, zero_mul, sub_zero, add_zero]; ring
    simp [h0]
  rw [hG0, sub_zero] at hftc
  simpa [G, c, Complex.re_ofReal_mul] using hftc

/-- Small-step convergence of the symmetric CSIT on the Gaussian pulse $f(z) = e^{-z^2}$:
as $(H, Z) \to (0^+, 0^+)$, $(\mathcal{C}_{H,Z}(z \mapsto e^{-z^2}))(x) \to -2 x e^{-x^2}$. -/
theorem tendsto_csit_gaussian (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ csit p.1 p.2 (fun z : ℂ ↦ Complex.exp (-z ^ 2)) x)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-2 * x * Real.exp (-x ^ 2))) := by
  have hf : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-z ^ 2)) := by fun_prop
  have hreal : ∀ y : ℝ, (Complex.exp (-(y : ℂ) ^ 2)).im = 0 := fun y ↦ by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_im]
  have hsq : HasDerivAt (fun z : ℂ ↦ -z ^ 2) (-(2 * (x : ℂ))) (x : ℂ) :=
    ((hasDerivAt_pow 2 (x : ℂ)).neg).congr_deriv (by push_cast; ring)
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z ^ 2))
      (Complex.exp (-(x : ℂ) ^ 2) * (-(2 * (x : ℂ)))) (x : ℂ) := hsq.cexp
  have hre : (deriv (fun z : ℂ ↦ Complex.exp (-z ^ 2)) (x : ℂ)).re =
      -2 * x * Real.exp (-x ^ 2) := by
    rw [hd.deriv, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, sub_zero, neg_zero]
    ring
  have hlim := tendsto_csit_of_entire hf hreal x
  rwa [hre] at hlim

end Papers.arxiv_2512_09459
