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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2512_09459.Core

import PaperLib.Analysis.SpecialFunctions.ShiBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex-Step Integral Transform: Fourier Multiplier and Complex Exponential Action

This module formalizes the frequency-domain multiplier (symbol) of the symmetric Complex-Step
Integral Transform and its exact action on complex exponentials and finite Fourier sums from
Section 3.1 (Table 1) and Section 4.2 of Abreu, Durand, Kamm, Thomas, and Pandey,
*The Complex-Step Integral Transform* (`arXiv:2512.09459v1`).

## Main declarations

* **Fourier multiplier (symbol)**:
  - `Papers.arxiv_2512_09459.csitSymbol`, `Papers.arxiv_2512_09459.csitSymbol_def`,
    `Papers.arxiv_2512_09459.csitSymbol_of_ne_zero`, `Papers.arxiv_2512_09459.csitSymbol_zero`,
    `Papers.arxiv_2512_09459.csitSymbol_eq_mul`, `Papers.arxiv_2512_09459.csitSymbol_neg`:
    definition, parity, and factored form
    $\sigma_{H,Z}(k) = i k \cdot \frac{\mathrm{Shi}(Z k)}{Z k} \cdot \frac{\sin(k H)}{k H}$.
  - `Papers.arxiv_2512_09459.csitSymbol_re_eq_zero`,
    `Papers.arxiv_2512_09459.csitSymbol_im_of_ne_zero`: pure-imaginary phase preservation
    ($\mathrm{Re}\,\sigma_{H,Z}(k) = 0$) and amplitude factor.
* **Small-step approximation and high-wavenumber bounds**:
  - `Papers.arxiv_2512_09459.norm_csitSymbol_sub_le`: explicit second-order approximation bound
    around the exact derivative symbol $i k$.
  - `Papers.arxiv_2512_09459.tendsto_csitSymbol`,
    `Papers.arxiv_2512_09459.tendsto_csitSymbol_div`: small-step convergence
    $\sigma_{H,Z}(k) \to i k$ and $\sigma_{H,Z}(k) / (i k) \to 1$ as $(H, Z) \to (0^+, 0^+)$.
  - `Papers.arxiv_2512_09459.norm_csitSymbol_le`,
    `Papers.arxiv_2512_09459.norm_csitSymbol_le_div_abs`,
    `Papers.arxiv_2512_09459.le_im_csitSymbol_zero_left`: horizontal `sinc` attenuation envelope
    and vertical single-step amplification.
* **Complex exponential and finite Fourier sums**:
  - `Papers.arxiv_2512_09459.tendsto_csitComplexTrunc_exp_I_mul`,
    `Papers.arxiv_2512_09459.csitComplex_exp_I_mul`,
    `Papers.arxiv_2512_09459.csitComplex_exp_I`,
    `Papers.arxiv_2512_09459.tendsto_csitComplex_exp_I_mul`,
    `Papers.arxiv_2512_09459.tendsto_csitComplex_exp_I`: exact Schwarz-symmetric CSIT evaluation
    on $z \mapsto e^{i k z}$ and $z \mapsto e^{i z}$, with small-step limit $+i e^{i x}$.
  - `Papers.arxiv_2512_09459.tendsto_csitComplexTrunc_finset_sum_exp_I`,
    `Papers.arxiv_2512_09459.csitComplex_finset_sum_exp_I`,
    `Papers.arxiv_2512_09459.tendsto_csitComplex_finset_sum_exp_I`: spectral multiplier action
    $(\mathcal{C}^{\mathbb{C}}_{H,Z} f)(x) = \sum_j c_j \sigma_{H,Z}(k_j) e^{i k_j x}$ on finite
    Fourier sums and convergence to $\sum_j c_j (i k_j) e^{i k_j x}$ as $(H, Z) \to (0^+, 0^+)$.

## Source correspondence

* `CSHT_V0.tex` (`arXiv:2512.09459v1`):
  - Section 3.1 & Table 1:
    `Papers.arxiv_2512_09459.csitComplex_exp_I`,
    `Papers.arxiv_2512_09459.tendsto_csitComplex_exp_I`.
  - Section 4.2:
    `Papers.arxiv_2512_09459.csitSymbol`,
    `Papers.arxiv_2512_09459.csitSymbol_re_eq_zero`,
    `Papers.arxiv_2512_09459.norm_csitSymbol_sub_le`,
    `Papers.arxiv_2512_09459.tendsto_csitSymbol`,
    `Papers.arxiv_2512_09459.norm_csitSymbol_le_div_abs`,
    `Papers.arxiv_2512_09459.csitComplex_exp_I_mul`,
    `Papers.arxiv_2512_09459.csitComplex_finset_sum_exp_I`.

## Formalization Notes

See `README.md#formalization-notes` for the $Z^{-1}$ normalization factor in
$\sigma_{H,Z}(k)$ and $\mathcal{C}_{H,Z}[e^{i x}]$, the $+i e^{i x}$ small-step limit sign, and
the superlinear growth of $\mathrm{Shi}(Z k) / (Z k)$.
-/

public section

namespace Papers.arxiv_2512_09459

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Real

/-! ### Fourier multiplier (symbol) of the CSIT operator -/

/-- The Fourier multiplier (symbol) of the symmetric CSIT operator at wavenumber `k : ℝ`:
for `Z ≠ 0`, `csitSymbol H Z k = i * (Shi(Z * k) / Z) * sinc(k * H)`, continuously extended to
`Z = 0` by `i * k * sinc(k * H)`. -/
noncomputable def csitSymbol (H Z k : ℝ) : ℂ :=
  if Z = 0 then Complex.I * (k : ℂ) * (Real.sinc (k * H) : ℂ)
  else Complex.I * ((Real.hyperbolicSineIntegral (Z * k) / Z : ℝ) : ℂ) * (Real.sinc (k * H) : ℂ)

/-- Definitional unfolding of `csitSymbol`. -/
theorem csitSymbol_def (H Z k : ℝ) :
    csitSymbol H Z k =
      if Z = 0 then Complex.I * (k : ℂ) * (Real.sinc (k * H) : ℂ)
      else Complex.I * ((Real.hyperbolicSineIntegral (Z * k) / Z : ℝ) : ℂ) *
        (Real.sinc (k * H) : ℂ) :=
  by rfl

/-- Evaluation of `csitSymbol` for `Z ≠ 0`. -/
@[simp, grind =]
theorem csitSymbol_of_ne_zero {Z : ℝ} (hZ : Z ≠ 0) (H k : ℝ) :
    csitSymbol H Z k =
      Complex.I * ((Real.hyperbolicSineIntegral (Z * k) / Z : ℝ) : ℂ) *
        (Real.sinc (k * H) : ℂ) := by
  simp [csitSymbol_def, hZ]

/-- `csitSymbol` vanishes at wavenumber `k = 0`. -/
@[simp, grind =]
theorem csitSymbol_zero (H Z : ℝ) : csitSymbol H Z 0 = 0 := by
  by_cases hZ : Z = 0 <;> simp [csitSymbol_def, hZ]

/-- When `H ≠ 0`, `Z ≠ 0`, and `k ≠ 0`, `csitSymbol H Z k` factors as
$i k \cdot \frac{\mathrm{Shi}(Z k)}{Z k} \cdot \frac{\sin(k H)}{k H}$. -/
theorem csitSymbol_eq_mul {H Z k : ℝ} (hH : H ≠ 0) (hZ : Z ≠ 0) (hk : k ≠ 0) :
    csitSymbol H Z k =
      Complex.I * (k : ℂ) *
        ((Real.hyperbolicSineIntegral (Z * k) / (Z * k) : ℝ) : ℂ) *
        ((Real.sin (k * H) / (k * H) : ℝ) : ℂ) := by
  rw [csitSymbol_of_ne_zero hZ, Real.sinc_of_ne_zero (mul_ne_zero hk hH)]
  have h1 : Real.hyperbolicSineIntegral (Z * k) / Z =
      k * (Real.hyperbolicSineIntegral (Z * k) / (Z * k)) := by
    rw [← mul_div_assoc, mul_comm k, mul_div_mul_right _ _ hk]
  rw [h1, Complex.ofReal_mul]
  ring

/-- For real parameters `H, Z` and real wavenumber `k`, `csitSymbol H Z k` has zero real part, so
the CSIT multiplier introduces no dispersive phase shift. -/
@[simp]
theorem csitSymbol_re_eq_zero (H Z k : ℝ) : (csitSymbol H Z k).re = 0 := by
  by_cases hZ : Z = 0 <;> simp [csitSymbol_def, hZ]

/-- Imaginary part of `csitSymbol H Z k` for `Z ≠ 0`:
`(csitSymbol H Z k).im = (Shi(Z * k) / Z) * sinc(k * H)`. -/
theorem csitSymbol_im_of_ne_zero {Z : ℝ} (hZ : Z ≠ 0) (H k : ℝ) :
    (csitSymbol H Z k).im =
      (Real.hyperbolicSineIntegral (Z * k) / Z) * Real.sinc (k * H) := by
  rw [csitSymbol_of_ne_zero hZ, mul_assoc, ← Complex.ofReal_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `csitSymbol H Z` is an odd function of the wavenumber `k`:
$\sigma_{H,Z}(-k) = -\sigma_{H,Z}(k)$. -/
@[simp]
theorem csitSymbol_neg (H Z k : ℝ) : csitSymbol H Z (-k) = -csitSymbol H Z k := by
  by_cases hZ : Z = 0
  · simp [csitSymbol_def, hZ]
  · simp only [csitSymbol_of_ne_zero hZ, mul_neg, neg_mul, Real.hyperbolicSineIntegral_neg,
      neg_div, Complex.ofReal_neg, Real.sinc_neg]

/-! ### Second-order small-step expansion and wavenumber bounds -/

private lemma one_sub_sq_div_six_le_sinc (x : ℝ) : 1 - x ^ 2 / 6 ≤ Real.sinc x := by
  wlog hx : 0 ≤ x generalizing x
  · simpa only [neg_sq, Real.sinc_neg] using this (-x) (by linarith)
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rw [Real.sinc_of_ne_zero hx_pos.ne', le_div_iff₀ hx_pos]
    calc (1 - x ^ 2 / 6) * x
        = x - x ^ 3 / 6 := by ring
      _ ≤ Real.sin x := (Real.sin_gt_sub_cube hx_pos).le

private lemma abs_sinc_sub_one_le (x : ℝ) : |Real.sinc x - 1| ≤ x ^ 2 / 6 := by
  have h1 : Real.sinc x ≤ 1 := Real.sinc_le_one x
  have h2 : 1 - x ^ 2 / 6 ≤ Real.sinc x := one_sub_sq_div_six_le_sinc x
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Explicit second-order bound for the deviation of `csitSymbol H Z k` from the exact derivative
symbol `i * k`, valid for all `H Z k : ℝ`:
`‖csitSymbol H Z k - I * k‖ ≤ |k| * ((Z * k)^2 / 18 + |Z * k|^4 / 600 * cosh(Z * k) +
(1 + (Z * k)^2 / 18 + |Z * k|^4 / 600 * cosh(Z * k)) * ((k * H)^2 / 6))`. -/
theorem norm_csitSymbol_sub_le (H Z k : ℝ) :
    ‖csitSymbol H Z k - Complex.I * (k : ℂ)‖ ≤
      |k| * ((Z * k) ^ 2 / 18 + |Z * k| ^ 4 / 600 * Real.cosh (Z * k) +
        (1 + (Z * k) ^ 2 / 18 + |Z * k| ^ 4 / 600 * Real.cosh (Z * k)) *
          ((k * H) ^ 2 / 6)) := by
  by_cases hk : k = 0
  · subst hk; simp
  by_cases hZ : Z = 0
  · subst hZ
    have hfac : csitSymbol H 0 k - Complex.I * (k : ℂ) =
        Complex.I * (k : ℂ) * ((Real.sinc (k * H) - 1 : ℝ) : ℂ) := by
      simp only [csitSymbol_def, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hrhs : (0 * k) ^ 2 / 18 + |0 * k| ^ 4 / 600 * Real.cosh (0 * k) +
        (1 + (0 * k) ^ 2 / 18 + |0 * k| ^ 4 / 600 * Real.cosh (0 * k)) * ((k * H) ^ 2 / 6) =
        (k * H) ^ 2 / 6 := by
      simp
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left (abs_sinc_sub_one_le (k * H)) (abs_nonneg k)
  · rw [csitSymbol_of_ne_zero hZ]
    have hnorm : ‖Complex.I * ((Real.hyperbolicSineIntegral (Z * k) / Z : ℝ) : ℂ) *
        (Real.sinc (k * H) : ℂ) - Complex.I * (k : ℂ)‖ =
        |k| * |(Real.hyperbolicSineIntegral (Z * k) / (Z * k)) * Real.sinc (k * H) - 1| := by
      have hfac : Complex.I * ((Real.hyperbolicSineIntegral (Z * k) / Z : ℝ) : ℂ) *
          (Real.sinc (k * H) : ℂ) - Complex.I * (k : ℂ) =
          Complex.I * (k : ℂ) *
            (((Real.hyperbolicSineIntegral (Z * k) / (Z * k)) *
              Real.sinc (k * H) - 1 : ℝ) : ℂ) := by
        have hkZ : Real.hyperbolicSineIntegral (Z * k) / Z =
            k * (Real.hyperbolicSineIntegral (Z * k) / (Z * k)) := by
          rw [← mul_div_assoc, mul_comm k, mul_div_mul_right _ _ hk]
        rw [hkZ, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_one]
        ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg k)
    set u : ℝ := Z * k
    have hu0 : u ≠ 0 := mul_ne_zero hZ hk
    have hshi : |Real.hyperbolicSineIntegral u / u - 1| ≤
        u ^ 2 / 18 + |u| ^ 4 / 600 * Real.cosh u := by
      have hrem := Real.abs_hyperbolicSineIntegral_sub_poly_le u
      have heq : Real.hyperbolicSineIntegral u / u - 1 =
          u ^ 2 / 18 + (Real.hyperbolicSineIntegral u - u - u ^ 3 / 18) / u := by
        rw [sub_div, sub_div, div_self hu0,
          show u ^ 3 / 18 / u = u ^ 2 / 18 by
            rw [div_right_comm, pow_succ, mul_div_cancel_right₀ _ hu0]]
        ring
      rw [heq]
      have hdiv : |(Real.hyperbolicSineIntegral u - u - u ^ 3 / 18) / u| ≤
          |u| ^ 4 / 600 * Real.cosh u := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hu0)]
        calc |Real.hyperbolicSineIntegral u - u - u ^ 3 / 18|
            ≤ |u| ^ 5 / 600 * Real.cosh u := hrem
          _ = |u| ^ 4 / 600 * Real.cosh u * |u| := by ring
      calc |u ^ 2 / 18 + (Real.hyperbolicSineIntegral u - u - u ^ 3 / 18) / u|
          ≤ |u ^ 2 / 18| + |(Real.hyperbolicSineIntegral u - u - u ^ 3 / 18) / u| := abs_add_le _ _
        _ ≤ u ^ 2 / 18 + |u| ^ 4 / 600 * Real.cosh u := by
            rw [abs_of_nonneg (by positivity)]; linarith
    have hshi_abs : |Real.hyperbolicSineIntegral u / u| ≤
        1 + u ^ 2 / 18 + |u| ^ 4 / 600 * Real.cosh u := by
      have htri := abs_sub_abs_le_abs_sub (Real.hyperbolicSineIntegral u / u) 1
      rw [abs_one] at htri
      linarith
    have hsinc : |Real.sinc (k * H) - 1| ≤ (k * H) ^ 2 / 6 := abs_sinc_sub_one_le (k * H)
    have hsplit : Real.hyperbolicSineIntegral u / u * Real.sinc (k * H) - 1 =
        (Real.hyperbolicSineIntegral u / u - 1) +
          (Real.hyperbolicSineIntegral u / u) * (Real.sinc (k * H) - 1) := by ring
    rw [hsplit]
    calc |(Real.hyperbolicSineIntegral u / u - 1) +
            (Real.hyperbolicSineIntegral u / u) * (Real.sinc (k * H) - 1)|
        ≤ |Real.hyperbolicSineIntegral u / u - 1| +
            |Real.hyperbolicSineIntegral u / u| * |Real.sinc (k * H) - 1| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ (u ^ 2 / 18 + |u| ^ 4 / 600 * Real.cosh u) +
            (1 + u ^ 2 / 18 + |u| ^ 4 / 600 * Real.cosh u) * ((k * H) ^ 2 / 6) := by
          gcongr

/-- Small-step convergence of the CSIT Fourier symbol: for every wavenumber `k : ℝ`,
`csitSymbol H Z k → i * k` as `(H, Z) → (0⁺, 0⁺)`. -/
theorem tendsto_csitSymbol (k : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ csitSymbol p.1 p.2 k)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * (k : ℂ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let B : ℝ × ℝ → ℝ := fun p ↦
    |k| * ((p.2 * k) ^ 2 / 18 + |p.2 * k| ^ 4 / 600 * Real.cosh (p.2 * k) +
      (1 + (p.2 * k) ^ 2 / 18 + |p.2 * k| ^ 4 / 600 * Real.cosh (p.2 * k)) *
        ((k * p.1) ^ 2 / 6))
  have hB_cont : Continuous B := by fun_prop
  have hB_zero : B (0, 0) = 0 := by simp [B]
  have hB_lim : Tendsto B (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto B (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
      have hc := (hB_cont.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).tendsto
      rwa [hB_zero] at hc
    rw [nhds_prod_eq] at h0
    exact h0.mono_left (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ norm_csitSymbol_sub_le p.1 p.2 k) hB_lim

/-- Relative small-step consistency of the CSIT Fourier symbol: for every nonzero wavenumber
`k ≠ 0`, `csitSymbol H Z k / (i * k) → 1` as `(H, Z) → (0⁺, 0⁺)`. -/
theorem tendsto_csitSymbol_div {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ csitSymbol p.1 p.2 k / (Complex.I * (k : ℂ)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hik : Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  simpa only [div_self hik] using (tendsto_csitSymbol k).div_const (Complex.I * (k : ℂ))

/-- Horizontal averaging never increases the magnitude of the single-step Fourier multiplier:
for `Z ≠ 0`, `‖csitSymbol H Z k‖ ≤ |Shi(Z * k) / Z|`. -/
theorem norm_csitSymbol_le {Z : ℝ} (hZ : Z ≠ 0) (H k : ℝ) :
    ‖csitSymbol H Z k‖ ≤ |Real.hyperbolicSineIntegral (Z * k) / Z| := by
  rw [csitSymbol_of_ne_zero hZ, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one (k * H))

/-- High-wavenumber `sinc` envelope for the CSIT Fourier symbol: when `Z ≠ 0` and `k * H ≠ 0`,
`‖csitSymbol H Z k‖ ≤ |Shi(Z * k) / Z| / |k * H|`. -/
theorem norm_csitSymbol_le_div_abs {H Z k : ℝ} (hZ : Z ≠ 0) (hkH : k * H ≠ 0) :
    ‖csitSymbol H Z k‖ ≤ |Real.hyperbolicSineIntegral (Z * k) / Z| / |k * H| := by
  rw [csitSymbol_of_ne_zero hZ, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.sinc_of_ne_zero hkH,
    abs_div (Real.sin (k * H)) (k * H)]
  calc |Real.hyperbolicSineIntegral (Z * k) / Z| * (|Real.sin (k * H)| / |k * H|)
      ≤ |Real.hyperbolicSineIntegral (Z * k) / Z| * (1 / |k * H|) := by
        gcongr
        exact Real.abs_sin_le_one (k * H)
    _ = |Real.hyperbolicSineIntegral (Z * k) / Z| / |k * H| := by ring

/-- Without horizontal averaging (`H = 0`), for `Z > 0` and `k ≥ 0`, the imaginary part of
`csitSymbol 0 Z k` satisfies `k ≤ (csitSymbol 0 Z k).im`. -/
theorem le_im_csitSymbol_zero_left {Z k : ℝ} (hZ : 0 < Z) (hk : 0 ≤ k) :
    k ≤ (csitSymbol 0 Z k).im := by
  rw [csitSymbol_im_of_ne_zero hZ.ne', mul_zero, Real.sinc_zero, mul_one, le_div_iff₀ hZ]
  have h := Real.add_cube_div_eighteen_le_hyperbolicSineIntegral (mul_nonneg hZ.le hk)
  have hcube : 0 ≤ (Z * k) ^ 3 / 18 := by positivity
  linarith [mul_comm k Z]

/-! ### Complex exponential and finite Fourier sums -/

private lemma integral_exp_I_mul_quot {k x η a Z : ℝ} (ha : 0 ≤ a) (haZ : a ≤ Z) :
    ∫ τ in a..Z,
      (Complex.exp (Complex.I * (k : ℂ) * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) -
        Complex.exp (Complex.I * (k : ℂ) * (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I))) /
        (2 * Complex.I * (τ : ℂ)) =
      Complex.I * Complex.exp (Complex.I * (k : ℂ) * ((x + η : ℝ) : ℂ)) *
        ((Real.hyperbolicSineIntegral (Z * k) - Real.hyperbolicSineIntegral (a * k) : ℝ) : ℂ) := by
  have hsplit : ∀ τ : ℝ, τ ≠ 0 →
      (Complex.exp (Complex.I * (k : ℂ) * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) -
        Complex.exp (Complex.I * (k : ℂ) * (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I))) /
        (2 * Complex.I * (τ : ℂ)) =
        Complex.I * Complex.exp (Complex.I * (k : ℂ) * ((x + η : ℝ) : ℂ)) *
          ((Real.sinhc (k * τ) * k : ℝ) : ℂ) := fun τ hτ ↦ by
    have he1 : Complex.I * (k : ℂ) * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) =
        Complex.I * (k : ℂ) * ((x + η : ℝ) : ℂ) + ((-k * τ : ℝ) : ℂ) := by
      push_cast
      calc Complex.I * (k : ℂ) * ((x : ℂ) + (η : ℂ) + (τ : ℂ) * Complex.I)
          = Complex.I * (k : ℂ) * ((x : ℂ) + (η : ℂ)) +
              (k : ℂ) * (τ : ℂ) * Complex.I ^ 2 := by ring
        _ = Complex.I * (k : ℂ) * ((x : ℂ) + (η : ℂ)) + -(k : ℂ) * (τ : ℂ) := by
          rw [Complex.I_sq]; ring
    have he2 : Complex.I * (k : ℂ) * (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I) =
        Complex.I * (k : ℂ) * ((x + η : ℝ) : ℂ) + ((k * τ : ℝ) : ℂ) := by
      push_cast
      calc Complex.I * (k : ℂ) * ((x : ℂ) + (η : ℂ) - (τ : ℂ) * Complex.I)
          = Complex.I * (k : ℂ) * ((x : ℂ) + (η : ℂ)) -
              (k : ℂ) * (τ : ℂ) * Complex.I ^ 2 := by ring
        _ = Complex.I * (k : ℂ) * ((x : ℂ) + (η : ℂ)) + (k : ℂ) * (τ : ℂ) := by
          rw [Complex.I_sq]; ring
    rw [he1, he2, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    have hsinh_eq : Real.exp (-k * τ) - Real.exp (k * τ) =
        -2 * ((k * τ) * Real.sinhc (k * τ)) := by
      rw [Real.mul_sinhc, Real.sinh_eq, neg_mul]
      ring
    rw [← mul_sub, ← Complex.ofReal_sub, hsinh_eq]
    set E : ℂ := Complex.exp (Complex.I * (k : ℂ) * ((x + η : ℝ) : ℂ))
    set s : ℂ := (Real.sinhc (k * τ) : ℂ)
    have hcast1 : ((-2 * ((k * τ) * Real.sinhc (k * τ)) : ℝ) : ℂ) =
        -2 * ((k : ℂ) * (τ : ℂ) * s) := by
      simp only [s, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have hcast2 : ((Real.sinhc (k * τ) * k : ℝ) : ℂ) = s * (k : ℂ) := by
      simp only [s, Complex.ofReal_mul]
    rw [hcast1, hcast2]
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hτc)]
    calc E * (-2 * ((k : ℂ) * (τ : ℂ) * s))
        = 2 * E * (k : ℂ) * (τ : ℂ) * s * (-1 : ℂ) := by ring
      _ = 2 * E * (k : ℂ) * (τ : ℂ) * s * Complex.I ^ 2 := by rw [Complex.I_sq]
      _ = Complex.I * E * (s * (k : ℂ)) * (2 * Complex.I * (τ : ℂ)) := by ring
  have hcongr : ∫ τ in a..Z,
      (Complex.exp (Complex.I * (k : ℂ) * (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)) -
        Complex.exp (Complex.I * (k : ℂ) * (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I))) /
        (2 * Complex.I * (τ : ℂ)) =
      ∫ τ in a..Z,
        Complex.I * Complex.exp (Complex.I * (k : ℂ) * ((x + η : ℝ) : ℂ)) *
          ((Real.sinhc (k * τ) * k : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ ?_)
    rw [uIoc_of_le haZ] at hτ
    exact hsplit τ (ha.trans_lt hτ.1).ne'
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  congr 2
  have hprim : ∀ τ ∈ uIcc a Z,
      HasDerivAt (fun t : ℝ ↦ Real.hyperbolicSineIntegral (k * t))
        (Real.sinhc (k * τ) * k) τ := fun τ _ ↦ by
    have hd := (Real.hasDerivAt_hyperbolicSineIntegral (k * τ)).comp τ
      ((hasDerivAt_id τ).const_mul k)
    exact hd.congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ ↦ Real.sinhc (k * t) * k) :=
    (Real.continuous_sinhc.comp (continuous_const.mul continuous_id)).mul continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable a Z),
    mul_comm k Z, mul_comm k a]

private lemma csitComplexTrunc_exp_I_mul_of_mem {H Z k x a : ℝ} (hH : 0 < H) (hZ : 0 < Z)
    (ha : 0 ≤ a) (haZ : a ≤ Z) :
    csitComplexTrunc H Z (fun z : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * z)) x a =
      Complex.I * (((Real.hyperbolicSineIntegral (Z * k) -
        Real.hyperbolicSineIntegral (a * k)) / Z : ℝ) : ℂ) *
        (Real.sinc (k * H) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (k : ℂ) * z)
  rw [csitComplexTrunc_def]
  have h1 : ∫ η in (-H)..H, ∫ τ in a..Z,
      (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
        f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)) =
      (Complex.I * ((Real.hyperbolicSineIntegral (Z * k) -
        Real.hyperbolicSineIntegral (a * k) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
        ∫ η in (-H)..H, Complex.exp (Complex.I * (k : ℂ) * (η : ℂ)) := by
    have hrew : ∀ η : ℝ,
        Complex.I * Complex.exp (Complex.I * (k : ℂ) * ((x + η : ℝ) : ℂ)) *
          ((Real.hyperbolicSineIntegral (Z * k) -
            Real.hyperbolicSineIntegral (a * k) : ℝ) : ℂ) =
        (Complex.I * ((Real.hyperbolicSineIntegral (Z * k) -
          Real.hyperbolicSineIntegral (a * k) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * (η : ℂ)) := fun η ↦ by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    simp_rw [f, integral_exp_I_mul_quot ha haZ, hrew, intervalIntegral.integral_const_mul]
  have h2 : ∫ η in (-H)..H, Complex.exp (Complex.I * (k : ℂ) * (η : ℂ)) =
      ((2 * H * Real.sinc (k * H) : ℝ) : ℂ) := by
    by_cases hk : k = 0
    · subst hk
      simp [two_mul]
    · have hik : Complex.I * (k : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
      have hprim : ∀ η ∈ uIcc (-H) H,
          HasDerivAt
            (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) / (Complex.I * (k : ℂ)))
            (Complex.exp (Complex.I * (k : ℂ) * (η : ℂ))) η := fun η _ ↦ by
        have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 η := by
          simpa using hasDerivAt_comp_ofReal isOpen_univ differentiable_id.differentiableOn
            (mem_univ (η : ℂ))
        have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * (t : ℂ))
            (Complex.I * (k : ℂ)) η := by
          simpa only [mul_one] using ht.const_mul (Complex.I * (k : ℂ))
        exact (hlin.cexp.div_const (Complex.I * (k : ℂ))).congr_deriv
          (mul_div_cancel_right₀ _ hik)
      have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable (-H) H)]
      have hnum : Complex.exp (Complex.I * (k : ℂ) * ((H : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * ((-H : ℝ) : ℂ)) =
          2 * Complex.I * (Real.sin (k * H) : ℂ) := by
        rw [show Complex.I * (k : ℂ) * ((H : ℝ) : ℂ) = ((k * H : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            show Complex.I * (k : ℂ) * ((-H : ℝ) : ℂ) = ((-(k * H) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
            Complex.exp_mul_I, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
        ring
      have hsinc_r : 2 * H * Real.sinc (k * H) = 2 * Real.sin (k * H) / k := by
        rw [Real.sinc_of_ne_zero (mul_ne_zero hk hH.ne'), ← mul_div_assoc,
          show 2 * H * Real.sin (k * H) = 2 * Real.sin (k * H) * H by ring,
          mul_div_mul_right _ _ hH.ne']
      rw [← sub_div, hnum, hsinc_r, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        div_eq_div_iff hik (Complex.ofReal_ne_zero.mpr hk)]
      ring
  change ((1 / (2 * H * Z) : ℝ) : ℂ) *
      (∫ η in (-H)..H, ∫ τ in a..Z,
        (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
          f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))) = _
  rw [h1, h2]
  set D : ℂ := ((Real.hyperbolicSineIntegral (Z * k) -
    Real.hyperbolicSineIntegral (a * k) : ℝ) : ℂ)
  set S : ℂ := (Real.sinc (k * H) : ℂ)
  set E : ℂ := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  have hc1 : ((1 / (2 * H * Z) : ℝ) : ℂ) = 1 / (2 * (H : ℂ) * (Z : ℂ)) := by push_cast; rfl
  have hc2 : ((2 * H * Real.sinc (k * H) : ℝ) : ℂ) = 2 * (H : ℂ) * S := by
    simp only [S, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hc3 : (((Real.hyperbolicSineIntegral (Z * k) -
      Real.hyperbolicSineIntegral (a * k)) / Z : ℝ) : ℂ) = D / (Z : ℂ) := by
    rw [Complex.ofReal_div]
  rw [hc1, hc2, hc3]
  have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have h2H : 2 * (H : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hH.ne')
  rw [one_div, mul_inv_rev, div_eq_mul_inv]
  calc (Z : ℂ)⁻¹ * (2 * (H : ℂ))⁻¹ * (Complex.I * D * E * (2 * (H : ℂ) * S))
      = ((2 * (H : ℂ))⁻¹ * (2 * (H : ℂ))) * (Complex.I * (D * (Z : ℂ)⁻¹) * S * E) := by ring
    _ = Complex.I * (D * (Z : ℂ)⁻¹) * S * E := by rw [inv_mul_cancel₀ h2H, one_mul]

/-- Convergence of the truncated $\mathbb{C}$-linear Schwarz-symmetric CSIT on the complex
plane-wave mode $z \mapsto e^{i k z}$ as $\varepsilon \to 0^+$:
`csitComplexTrunc H Z (fun z ↦ exp(I * k * z)) x ε → csitSymbol H Z k * exp(I * k * x)`. -/
theorem tendsto_csitComplexTrunc_exp_I_mul {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (k x : ℝ) :
    Tendsto
      (csitComplexTrunc H Z (fun z : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * z)) x)
      (𝓝[>] 0) (𝓝 (csitSymbol H Z k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))) := by
  have h0 : Tendsto (fun ε : ℝ ↦ Real.hyperbolicSineIntegral (ε * k)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.hyperbolicSineIntegral (ε * k)) :=
      Real.continuous_hyperbolicSineIntegral.comp (continuous_id.mul continuous_const)
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hfrac : Tendsto (fun ε : ℝ ↦
      (Real.hyperbolicSineIntegral (Z * k) - Real.hyperbolicSineIntegral (ε * k)) / Z)
      (𝓝[>] 0) (𝓝 (Real.hyperbolicSineIntegral (Z * k) / Z)) := by
    simpa using (tendsto_const_nhds.sub h0).div_const Z
  have hcplx : Tendsto (fun ε : ℝ ↦
      (((Real.hyperbolicSineIntegral (Z * k) -
        Real.hyperbolicSineIntegral (ε * k)) / Z : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((Real.hyperbolicSineIntegral (Z * k) / Z : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hfrac
  have hfull := ((hcplx.const_mul Complex.I).mul_const
    (Real.sinc (k * H) : ℂ)).mul_const (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
  have hshi_lim : Tendsto (fun ε : ℝ ↦
      Complex.I * (((Real.hyperbolicSineIntegral (Z * k) -
        Real.hyperbolicSineIntegral (ε * k)) / Z : ℝ) : ℂ) *
        (Real.sinc (k * H) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
      (𝓝[>] 0)
      (𝓝 (csitSymbol H Z k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))) := by
    simpa [csitSymbol_of_ne_zero hZ.ne'] using hfull
  refine hshi_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hZ] with ε hε
  exact (csitComplexTrunc_exp_I_mul_of_mem hH hZ hε.1.le hε.2.le).symm

/-- Exact evaluation of the $\mathbb{C}$-linear Schwarz-symmetric CSIT on $f(z) = e^{i k z}$:
$\mathcal{C}^{\mathbb{C}}_{H,Z}(z \mapsto e^{i k z})(x) = \sigma_{H,Z}(k)\,e^{i k x}$. -/
theorem csitComplex_exp_I_mul {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (k x : ℝ) :
    csitComplex H Z (fun z : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * z)) x =
      csitSymbol H Z k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [csitComplex_def, (tendsto_csitComplexTrunc_exp_I_mul hH hZ k x).limUnder_eq]

/-- Unit-wavenumber specialization ($k = 1$):
$\mathcal{C}^{\mathbb{C}}_{H,Z}(e^{i\,\cdot})(x) =
i\,\frac{\mathrm{Shi}(Z)}{Z}\,\frac{\sin H}{H}\,e^{i x}$. -/
theorem csitComplex_exp_I {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x : ℝ) :
    csitComplex H Z (fun z : ℂ ↦ Complex.exp (Complex.I * z)) x =
      Complex.I * ((Real.hyperbolicSineIntegral Z / Z * (Real.sin H / H) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ)) := by
  have h := csitComplex_exp_I_mul hH hZ 1 x
  simpa [csitSymbol_of_ne_zero hZ.ne', Real.sinc_of_ne_zero hH.ne', mul_assoc] using h

/-- Small-step limit of the complex exponential CSIT at arbitrary wavenumber `k : ℝ`:
as `(H, Z) → (0⁺, 0⁺)`,
`csitComplex H Z (fun z ↦ exp(I * k * z)) x → I * k * exp(I * k * x)`. -/
theorem tendsto_csitComplex_exp_I_mul (k x : ℝ) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        csitComplex p.1 p.2 (fun z : ℂ ↦ Complex.exp (Complex.I * (k : ℂ) * z)) x)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))) := by
  have hlim :=
    (tendsto_csitSymbol k).mul_const (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
  refine hlim.congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  exact (csitComplex_exp_I_mul hp.1 hp.2 k x).symm

/-- Small-step limit of the unit-wavenumber complex exponential CSIT: as $(H, Z) \to (0^+, 0^+)$,
$\mathcal{C}^{\mathbb{C}}_{H,Z}(e^{i\,\cdot})(x) \to +i\,e^{i x} = \frac{d}{dx} e^{i x}$. -/
theorem tendsto_csitComplex_exp_I (x : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ csitComplex p.1 p.2 (fun z : ℂ ↦ Complex.exp (Complex.I * z)) x)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * Complex.exp (Complex.I * (x : ℂ)))) := by
  simpa using tendsto_csitComplex_exp_I_mul 1 x

private lemma tendsto_sum_finset {ι α β : Type*} [TopologicalSpace β] [AddCommMonoid β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 (g j))) :
    Tendsto (fun a ↦ ∑ j ∈ s, f j a) l (𝓝 (∑ j ∈ s, g j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : β)))
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma csitComplexTrunc_finset_sum_exp_I_of_pos {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (k : ι → ℝ) {H Z x ε : ℝ} (hε : 0 < ε) (hεZ : ε ≤ Z) :
    csitComplexTrunc H Z
        (fun z : ℂ ↦ ∑ j ∈ s, c j * Complex.exp (Complex.I * (k j : ℂ) * z)) x ε =
      ∑ j ∈ s, c j *
        csitComplexTrunc H Z (fun z : ℂ ↦ Complex.exp (Complex.I * (k j : ℂ) * z)) x ε := by
  let g : ι → ℂ → ℂ := fun j z ↦ Complex.exp (Complex.I * (k j : ℂ) * z)
  let q : (ℂ → ℂ) → ℝ → ℝ → ℂ := fun f η τ ↦
    (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
      f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))
  have hq_sum : ∀ η τ : ℝ,
      q (fun z ↦ ∑ j ∈ s, c j * g j z) η τ = ∑ j ∈ s, c j * q (g j) η τ := fun η τ ↦ by
    simp only [q, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, mul_div_assoc]
  have hq_int : ∀ j : ι, ∀ η : ℝ,
      IntervalIntegrable (fun τ : ℝ ↦ c j * q (g j) η τ) volume ε Z := fun j η ↦ by
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun τ hτ ↦ ?_).const_mul (c j)
      |>.intervalIntegrable
    rw [uIcc_of_le hεZ] at hτ
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (hε.trans_le hτ.1).ne')
  have hinner_sum : ∀ η : ℝ,
      ∫ τ in ε..Z, q (fun z ↦ ∑ j ∈ s, c j * g j z) η τ =
        ∑ j ∈ s, c j * ∫ τ in ε..Z, q (g j) η τ := fun η ↦ by
    simp_rw [hq_sum η]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ hq_int j η]
    refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul (c j) _
  have hinner_cont : ∀ j : ι, Continuous fun η : ℝ ↦ ∫ τ in ε..Z, q (g j) η τ := fun j ↦ by
    have heq : (fun η : ℝ ↦ ∫ τ in ε..Z, q (g j) η τ) =
        fun η : ℝ ↦ Complex.I * Complex.exp (Complex.I * (k j : ℂ) * ((x + η : ℝ) : ℂ)) *
          ((Real.hyperbolicSineIntegral (Z * k j) -
            Real.hyperbolicSineIntegral (ε * k j) : ℝ) : ℂ) :=
      funext fun η ↦ integral_exp_I_mul_quot hε.le hεZ
    rw [heq]
    fun_prop
  simp only [csitComplexTrunc_def]
  change ((1 / (2 * H * Z) : ℝ) : ℂ) *
      (∫ η in (-H)..H, ∫ τ in ε..Z, q (fun z ↦ ∑ j ∈ s, c j * g j z) η τ) =
    ∑ j ∈ s, c j * (((1 / (2 * H * Z) : ℝ) : ℂ) * ∫ η in (-H)..H, ∫ τ in ε..Z, q (g j) η τ)
  simp_rw [hinner_sum]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    ((hinner_cont j).const_mul (c j)).intervalIntegrable (-H) H, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, mul_left_comm]

/-- Convergence of the truncated $\mathbb{C}$-linear Schwarz-symmetric CSIT on a finite Fourier
sum $f(z) = \sum_{j \in s} c_j e^{i k_j z}$ as $\varepsilon \to 0^+$:
`csitComplexTrunc H Z f x ε → ∑ j ∈ s, c j * csitSymbol H Z (k j) * exp(I * k j * x)`. -/
theorem tendsto_csitComplexTrunc_finset_sum_exp_I {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (k : ι → ℝ) {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x : ℝ) :
    Tendsto
      (csitComplexTrunc H Z
        (fun z : ℂ ↦ ∑ j ∈ s, c j * Complex.exp (Complex.I * (k j : ℂ) * z)) x)
      (𝓝[>] 0)
      (𝓝 (∑ j ∈ s, c j * csitSymbol H Z (k j) *
        Complex.exp (Complex.I * (k j : ℂ) * (x : ℂ)))) := by
  have hsum : Tendsto
      (fun ε : ℝ ↦ ∑ j ∈ s, c j *
        csitComplexTrunc H Z (fun z : ℂ ↦ Complex.exp (Complex.I * (k j : ℂ) * z)) x ε)
      (𝓝[>] 0)
      (𝓝 (∑ j ∈ s, c j * (csitSymbol H Z (k j) *
        Complex.exp (Complex.I * (k j : ℂ) * (x : ℂ))))) :=
    tendsto_sum_finset s fun j _ ↦
      (tendsto_csitComplexTrunc_exp_I_mul hH hZ (k j) x).const_mul (c j)
  simp_rw [← mul_assoc] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hZ] with ε hε
  exact (csitComplexTrunc_finset_sum_exp_I_of_pos s c k hε.1 hε.2.le).symm

/-- Spectral multiplier formula for the $\mathbb{C}$-linear Schwarz-symmetric CSIT on any finite
Fourier sum $f(z) = \sum_{j \in s} c_j e^{i k_j z}$:
$(\mathcal{C}^{\mathbb{C}}_{H,Z} f)(x) = \sum_{j \in s} c_j\,\sigma_{H,Z}(k_j)\,e^{i k_j x}$. -/
theorem csitComplex_finset_sum_exp_I {ι : Type*} (s : Finset ι) (c : ι → ℂ) (k : ι → ℝ)
    {H Z : ℝ} (hH : 0 < H) (hZ : 0 < Z) (x : ℝ) :
    csitComplex H Z
        (fun z : ℂ ↦ ∑ j ∈ s, c j * Complex.exp (Complex.I * (k j : ℂ) * z)) x =
      ∑ j ∈ s, c j * csitSymbol H Z (k j) *
        Complex.exp (Complex.I * (k j : ℂ) * (x : ℂ)) := by
  rw [csitComplex_def, (tendsto_csitComplexTrunc_finset_sum_exp_I s c k hH hZ x).limUnder_eq]

/-- Small-step spectral consistency on finite Fourier sums: as $(H, Z) \to (0^+, 0^+)$,
$\mathcal{C}^{\mathbb{C}}_{H,Z}\bigl(\sum_{j \in s} c_j e^{i k_j\,\cdot}\bigr)(x) \to
\sum_{j \in s} c_j (i k_j) e^{i k_j x}$. -/
theorem tendsto_csitComplex_finset_sum_exp_I {ι : Type*} (s : Finset ι) (c : ι → ℂ) (k : ι → ℝ)
    (x : ℝ) :
    Tendsto
      (fun p : ℝ × ℝ ↦ csitComplex p.1 p.2
        (fun z : ℂ ↦ ∑ j ∈ s, c j * Complex.exp (Complex.I * (k j : ℂ) * z)) x)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (∑ j ∈ s, c j * (Complex.I * (k j : ℂ)) *
        Complex.exp (Complex.I * (k j : ℂ) * (x : ℂ)))) := by
  have hsum : Tendsto
      (fun p : ℝ × ℝ ↦ ∑ j ∈ s, c j * csitSymbol p.1 p.2 (k j) *
        Complex.exp (Complex.I * (k j : ℂ) * (x : ℂ)))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (𝓝 (∑ j ∈ s, c j * (Complex.I * (k j : ℂ)) *
        Complex.exp (Complex.I * (k j : ℂ) * (x : ℂ)))) :=
    tendsto_sum_finset s fun j _ ↦
      ((tendsto_csitSymbol (k j)).const_mul (c j)).mul_const
        (Complex.exp (Complex.I * (k j : ℂ) * (x : ℂ)))
  refine hsum.congr' ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  exact (csitComplex_finset_sum_exp_I s c k hp.1 hp.2 x).symm

end Papers.arxiv_2512_09459
