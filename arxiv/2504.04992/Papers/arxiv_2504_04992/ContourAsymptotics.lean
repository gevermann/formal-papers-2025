module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Error bound for the asymptotic
   expansion of the Hartman-Watson integral", arXiv:2504.04992,
   https://arxiv.org/abs/2504.04992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04992.SteepestDescent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Endpoint Asymptotics Along the Hartman–Watson Steepest-Descent Contour

This module establishes the small-`τ` and large-`τ` endpoint limits of the rational integrand
`g(ξ(τ), ρ) = hwRationalIntegrand ρ (steepestDescentPath ρ τ)` along the steepest-descent
contour `ξ(τ)` for `ρ > 0`:

1. **Small-`τ` limit (`τ → 0⁺`)**:
   - `tendsto_hwRationalIntegrand_mul_sqrt_zero_right`: as `τ → 0⁺`,
     `g(ξ(τ), ρ) * √τ → i * leadingCoeff ρ` across all three regimes `0 < ρ < 1`, `ρ = 1`,
     and `1 < ρ`.
   - `tendsto_im_hwRationalIntegrand_mul_sqrt_zero_right`: as `τ → 0⁺`,
     `Im g(ξ(τ), ρ) * √τ → leadingCoeff ρ`.
2. **Large-`τ` limit (`τ → ∞`)**:
   - `tendsto_im_hwRationalIntegrand_mul_sqrt_atTop`: as `τ → ∞`,
     `Im g(ξ(τ), ρ) * √τ → 0`.

## Main declarations

- `tendsto_hwRationalIntegrand_mul_sqrt_zero_right`
- `tendsto_im_hwRationalIntegrand_mul_sqrt_zero_right`
- `tendsto_im_hwRationalIntegrand_mul_sqrt_atTop`

## Source correspondence

Formalizes the general-`ρ` small-`τ` and large-`τ` endpoint limits of Section 3.2 along the
steepest-descent contour `\mathcal{C}` in Dan Pirjol, *Error bound for the asymptotic expansion
of the Hartman-Watson integral* (`arXiv:2504.04992`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2504_04992

open Filter Topology

@[expose] public section

private lemma complex_exp_eq_cos_sub_sin (z : ℂ) :
    Complex.exp z = Complex.cos (z * Complex.I) - Complex.sin (z * Complex.I) * Complex.I := by
  have hz : z = (-z * Complex.I) * Complex.I := by
    simp only [mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_neg]
  conv_lhs => rw [hz, Complex.exp_mul_I, neg_mul, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma complex_exp_neg_eq_cos_add_sin (z : ℂ) :
    Complex.exp (-z) = Complex.cos (z * Complex.I) + Complex.sin (z * Complex.I) * Complex.I := by
  simpa [neg_mul, Complex.cos_neg, Complex.sin_neg] using complex_exp_eq_cos_sub_sin (-z)

private lemma complex_cosh_eq (z : ℂ) :
    Complex.cosh z = (Complex.exp z + Complex.exp (-z)) / 2 := by
  have hc : Complex.cosh z = Complex.cos (z * Complex.I) := by
    have hz : z = (-z * Complex.I) * Complex.I := by
      simp only [mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_neg]
    conv_lhs => rw [hz, Complex.cosh_mul_I, neg_mul, Complex.cos_neg]
  rw [hc, complex_exp_eq_cos_sub_sin z, complex_exp_neg_eq_cos_add_sin z]
  ring

private lemma complex_sinh_eq (z : ℂ) :
    Complex.sinh z = (Complex.exp z - Complex.exp (-z)) / 2 := by
  have hs : Complex.sinh z = -Complex.sin (z * Complex.I) * Complex.I := by
    have hz : z = (-z * Complex.I) * Complex.I := by
      simp only [mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_neg]
    conv_lhs => rw [hz, Complex.sinh_mul_I, neg_mul, Complex.sin_neg]
  rw [hs, complex_exp_eq_cos_sub_sin z, complex_exp_neg_eq_cos_add_sin z]
  ring

private lemma tendsto_complex_of_re_im_div {f : ℝ → ℂ} {g : ℝ → ℝ} {a b : ℝ}
    (hre : Tendsto (fun τ ↦ (f τ).re / g τ) (𝓝[>] 0) (𝓝 a))
    (him : Tendsto (fun τ ↦ (f τ).im / g τ) (𝓝[>] 0) (𝓝 b))
    (hg : ∀ᶠ τ in 𝓝[>] 0, g τ ≠ 0) :
    Tendsto (fun τ ↦ f τ / (g τ : ℂ)) (𝓝[>] 0) (𝓝 ((a : ℂ) + Complex.I * (b : ℂ))) := by
  have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
    ((tendsto_const_nhds (x := Complex.I)).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp him))
  refine hcomb.congr' (hg.mono fun τ hg0 ↦ ?_)
  dsimp only [Function.comp_apply]
  have hgC : (g τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0
  have hf_eq : f τ = ((f τ).re : ℂ) + Complex.I * ((f τ).im : ℂ) := by
    simpa [mul_comm] using (Complex.re_add_im (f τ)).symm
  conv_rhs => rw [hf_eq]
  push_cast
  field_simp [hgC]

private lemma sqrt_half_div_eq {c : ℝ} (hc : 0 < c) :
    Real.sqrt (c / 2) / c = 1 / Real.sqrt (2 * c) := by
  calc Real.sqrt (c / 2) / c
    _ = Real.sqrt (c / 2) / Real.sqrt (c ^ 2) := by rw [Real.sqrt_sq hc.le]
    _ = Real.sqrt ((c / 2) / c ^ 2) := (Real.sqrt_div (by positivity) (c ^ 2)).symm
    _ = Real.sqrt (1 / (2 * c)) := by congr 1; field_simp [hc.ne']
    _ = 1 / Real.sqrt (2 * c) := by rw [Real.sqrt_div zero_le_one (2 * c), Real.sqrt_one]

private lemma sinh_cosh_taylor_bounds {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖(1 / 2 * ζ ^ 2 - Complex.cosh ζ + 1) + ζ ^ 4 / 24‖ ≤ 3 * ‖ζ‖ ^ 6 ∧
    ‖(Complex.sinh ζ - ζ) - ζ ^ 3 / 6‖ ≤ 4 * ‖ζ‖ ^ 5 ∧
    ‖Complex.sinh ζ - ζ‖ ≤ 5 * ‖ζ‖ ^ 3 := by
  have hexp1 := Complex.norm_exp_sub_sum_le_norm_mul_exp ζ 6
  have hexp2 := Complex.norm_exp_sub_sum_le_norm_mul_exp (-ζ) 6
  rw [norm_neg] at hexp2
  have hexp_le : Real.exp ‖ζ‖ ≤ 3 :=
    (Real.exp_le_exp.mpr hζ).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hpoly : ∀ z : ℂ, (∑ m ∈ Finset.range 6, z ^ m / (m.factorial : ℂ)) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 := by
    intro z
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
    ring
  rw [hpoly ζ] at hexp1
  rw [hpoly (-ζ)] at hexp2
  set E₁ := Complex.exp ζ - (1 + ζ + ζ ^ 2 / 2 + ζ ^ 3 / 6 + ζ ^ 4 / 24 + ζ ^ 5 / 120)
  set E₂ := Complex.exp (-ζ) - (1 - ζ + ζ ^ 2 / 2 - ζ ^ 3 / 6 + ζ ^ 4 / 24 - ζ ^ 5 / 120)
  have hE₂ : Complex.exp (-ζ) - (1 + -ζ + (-ζ) ^ 2 / 2 + (-ζ) ^ 3 / 6 + (-ζ) ^ 4 / 24 +
      (-ζ) ^ 5 / 120) = E₂ := by dsimp [E₂]; ring
  rw [hE₂] at hexp2
  have hE₁_le : ‖E₁‖ ≤ 3 * ‖ζ‖ ^ 6 :=
    hexp1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hexp_le (by positivity))
  have hE₂_le : ‖E₂‖ ≤ 3 * ‖ζ‖ ^ 6 :=
    hexp2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hexp_le (by positivity))
  have hcosh_id : (1 / 2 * ζ ^ 2 - Complex.cosh ζ + 1) + ζ ^ 4 / 24 = -(E₁ + E₂) / 2 := by
    rw [complex_cosh_eq]; dsimp [E₁, E₂]; ring
  have hcosh_bd : ‖(1 / 2 * ζ ^ 2 - Complex.cosh ζ + 1) + ζ ^ 4 / 24‖ ≤ 3 * ‖ζ‖ ^ 6 := by
    rw [hcosh_id, norm_div, norm_neg, Complex.norm_ofNat]
    calc ‖E₁ + E₂‖ / 2 ≤ (‖E₁‖ + ‖E₂‖) / 2 := by gcongr; exact norm_add_le E₁ E₂
      _ ≤ (3 * ‖ζ‖ ^ 6 + 3 * ‖ζ‖ ^ 6) / 2 := by gcongr
      _ = 3 * ‖ζ‖ ^ 6 := by ring
  have hsinh_id : (Complex.sinh ζ - ζ) - ζ ^ 3 / 6 = (E₁ - E₂) / 2 + ζ ^ 5 / 120 := by
    rw [complex_sinh_eq]; dsimp [E₁, E₂]; ring
  have hnorm6 : ‖ζ‖ ^ 6 ≤ ‖ζ‖ ^ 5 :=
    pow_le_pow_of_le_one (norm_nonneg ζ) hζ (by decide : 5 ≤ 6)
  have hnorm5 : ‖ζ‖ ^ 5 ≤ ‖ζ‖ ^ 3 :=
    pow_le_pow_of_le_one (norm_nonneg ζ) hζ (by decide : 3 ≤ 5)
  have hsinh5_bd : ‖(Complex.sinh ζ - ζ) - ζ ^ 3 / 6‖ ≤ 4 * ‖ζ‖ ^ 5 := by
    rw [hsinh_id]
    calc ‖(E₁ - E₂) / 2 + ζ ^ 5 / 120‖
      _ ≤ ‖(E₁ - E₂) / 2‖ + ‖ζ ^ 5 / 120‖ := norm_add_le _ _
      _ ≤ (‖E₁‖ + ‖E₂‖) / 2 + ‖ζ ^ 5 / 120‖ := by
          rw [norm_div, Complex.norm_ofNat]
          gcongr
          exact norm_sub_le E₁ E₂
      _ ≤ (3 * ‖ζ‖ ^ 6 + 3 * ‖ζ‖ ^ 6) / 2 + ‖ζ‖ ^ 5 / 120 := by
          rw [norm_div, norm_pow, Complex.norm_ofNat]
          gcongr
      _ ≤ 3 * ‖ζ‖ ^ 5 + ‖ζ‖ ^ 5 / 120 := by linarith
      _ ≤ 4 * ‖ζ‖ ^ 5 := by linarith [show 0 ≤ ‖ζ‖ ^ 5 from by positivity]
  have hsinh3_bd : ‖Complex.sinh ζ - ζ‖ ≤ 5 * ‖ζ‖ ^ 3 := by
    calc ‖Complex.sinh ζ - ζ‖
      _ = ‖((Complex.sinh ζ - ζ) - ζ ^ 3 / 6) + ζ ^ 3 / 6‖ := by ring_nf
      _ ≤ ‖(Complex.sinh ζ - ζ) - ζ ^ 3 / 6‖ + ‖ζ ^ 3 / 6‖ := norm_add_le _ _
      _ ≤ 4 * ‖ζ‖ ^ 5 + ‖ζ ^ 3 / 6‖ := by gcongr
      _ = 4 * ‖ζ‖ ^ 5 + ‖ζ‖ ^ 3 / 6 := by rw [norm_div, norm_pow, Complex.norm_ofNat]
      _ ≤ 4 * ‖ζ‖ ^ 3 + ‖ζ‖ ^ 3 / 6 := by linarith
      _ ≤ 5 * ‖ζ‖ ^ 3 := by linarith [show 0 ≤ ‖ζ‖ ^ 3 from by positivity]
  exact ⟨hcosh_bd, hsinh5_bd, hsinh3_bd⟩

private lemma real_hyperbolic_trig_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(Real.cosh x - 1) - x ^ 2 / 2| ≤ 4 * x ^ 4 ∧
    |(Real.sinh x - x) - x ^ 3 / 6| ≤ 4 * x ^ 5 ∧
    |Real.sinh x - x| ≤ 5 * x ^ 3 ∧
    |(1 - Real.cos x) - x ^ 2 / 2| ≤ 4 * x ^ 4 ∧
    |(x - Real.sin x) - x ^ 3 / 6| ≤ 4 * x ^ 5 ∧
    |Real.sin x - x| ≤ 5 * x ^ 3 := by
  have hnorm_x : ‖(x : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg hx0] using hx1
  obtain ⟨hc1, hs51, hs31⟩ := sinh_cosh_taylor_bounds hnorm_x
  have hnorm_ix : ‖Complex.I * (x : ℂ)‖ ≤ 1 := by
    simpa [norm_mul, Complex.norm_I, abs_of_nonneg hx0] using hx1
  obtain ⟨hc2, hs52, hs32⟩ := sinh_cosh_taylor_bounds hnorm_ix
  have hx64 : x ^ 6 ≤ x ^ 4 := pow_le_pow_of_le_one hx0 hx1 (by decide : 4 ≤ 6)
  have hcosh_x : |(Real.cosh x - 1) - x ^ 2 / 2| ≤ 4 * x ^ 4 := by
    have h1c : 1 / 2 * (x : ℂ) ^ 2 - Complex.cosh (x : ℂ) + 1 + (x : ℂ) ^ 4 / 24 =
        ((x ^ 2 / 2 - Real.cosh x + 1 + x ^ 4 / 24 : ℝ) : ℂ) := by
      push_cast; ring
    have h1 := (Complex.abs_re_le_norm _).trans hc1
    rw [h1c, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at h1
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  have hsinh5_x : |(Real.sinh x - x) - x ^ 3 / 6| ≤ 4 * x ^ 5 := by
    have h2c : Complex.sinh (x : ℂ) - (x : ℂ) - (x : ℂ) ^ 3 / 6 =
        ((Real.sinh x - x - x ^ 3 / 6 : ℝ) : ℂ) := by
      push_cast; ring
    have h1 := (Complex.abs_re_le_norm _).trans hs51
    rw [h2c, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at h1
    exact h1
  have hsinh3_x : |Real.sinh x - x| ≤ 5 * x ^ 3 := by
    have h3c : Complex.sinh (x : ℂ) - (x : ℂ) = ((Real.sinh x - x : ℝ) : ℂ) := by
      push_cast; ring
    have h1 := (Complex.abs_re_le_norm _).trans hs31
    rw [h3c, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] at h1
    exact h1
  have hcos_x : |(1 - Real.cos x) - x ^ 2 / 2| ≤ 4 * x ^ 4 := by
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
      norm_num
    have h4c : 1 / 2 * (Complex.I * (x : ℂ)) ^ 2 - Complex.cosh (Complex.I * (x : ℂ)) + 1 +
        (Complex.I * (x : ℂ)) ^ 4 / 24 =
        ((1 - Real.cos x - x ^ 2 / 2 + x ^ 4 / 24 : ℝ) : ℂ) := by
      rw [mul_comm Complex.I (x : ℂ), Complex.cosh_mul_I, mul_pow, mul_pow, Complex.I_sq, hI4]
      push_cast
      ring
    have h1 := (Complex.abs_re_le_norm _).trans hc2
    rw [h4c, Complex.ofReal_re, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hx0] at h1
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  have hsin5_x : |(x - Real.sin x) - x ^ 3 / 6| ≤ 4 * x ^ 5 := by
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]
      ring
    have h5c : Complex.sinh (Complex.I * (x : ℂ)) - Complex.I * (x : ℂ) -
        (Complex.I * (x : ℂ)) ^ 3 / 6 =
        Complex.I * ((Real.sin x - x + x ^ 3 / 6 : ℝ) : ℂ) := by
      rw [mul_comm Complex.I (x : ℂ), Complex.sinh_mul_I, mul_pow, hI3]
      push_cast
      ring
    have h1 := (Complex.abs_im_le_norm _).trans hs52
    rw [h5c, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hx0] at h1
    rwa [show |(x - Real.sin x) - x ^ 3 / 6| = |Real.sin x - x + x ^ 3 / 6| by
      rw [← abs_neg]; ring_nf]
  have hsin3_x : |Real.sin x - x| ≤ 5 * x ^ 3 := by
    have h6c : Complex.sinh (Complex.I * (x : ℂ)) - Complex.I * (x : ℂ) =
        Complex.I * ((Real.sin x - x : ℝ) : ℂ) := by
      rw [mul_comm Complex.I (x : ℂ), Complex.sinh_mul_I]
      push_cast
      ring
    have h1 := (Complex.abs_im_le_norm _).trans hs32
    rw [h6c, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hx0] at h1
    exact h1
  exact ⟨hcosh_x, hsinh5_x, hsinh3_x, hcos_x, hsin5_x, hsin3_x⟩

private lemma tendsto_div_pow_of_bound (num den : ℝ → ℝ) (L C : ℝ) (p k : ℕ) (hk : k ≠ 0)
    (hden0 : Tendsto den (𝓝[>] 0) (𝓝 0))
    (hden_pos : ∀ᶠ τ in 𝓝[>] 0, 0 < den τ)
    (hbd : ∀ᶠ τ in 𝓝[>] 0, |num τ - L * den τ ^ p| ≤ C * den τ ^ (p + k)) :
    Tendsto (fun τ ↦ num τ / den τ ^ p) (𝓝[>] 0) (𝓝 L) := by
  have hlim : Tendsto (fun τ ↦ C * den τ ^ k) (𝓝[>] 0) (𝓝 (C * 0 ^ k)) :=
    tendsto_const_nhds.mul (hden0.pow k)
  rw [zero_pow hk, mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hlim) (by simpa using tendsto_const_nhds.add hlim)
    ?_ ?_
  · filter_upwards [hbd, hden_pos] with τ h1 hpos
    rw [abs_le] at h1
    have hpow : den τ ^ (p + k) = den τ ^ k * den τ ^ p := by ring
    rw [hpow] at h1
    rw [le_div_iff₀ (pow_pos hpos p)]
    nlinarith [pow_pos hpos p]
  · filter_upwards [hbd, hden_pos] with τ h1 hpos
    rw [abs_le] at h1
    have hpow : den τ ^ (p + k) = den τ ^ k * den τ ^ p := by ring
    rw [hpow] at h1
    rw [div_le_iff₀ (pow_pos hpos p)]
    nlinarith [pow_pos hpos p]

private lemma xStart_lt_steepestDescentX' {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) :
    xStart ρ < steepestDescentX ρ τ := by
  have hle : xStart ρ ≤ steepestDescentX ρ τ := by
    rw [steepestDescentX_def, dite_eq_left ⟨hρ, hτ.le⟩]
    exact ((bijOn_tauOfX hρ).surjOn hτ.le).choose_spec.1
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have h0 := steepestDescentX_spec hρ hτ.le
    rw [← heq, tauOfX_xStart hρ] at h0
    linarith
  · exact hlt

private lemma tendsto_steepestDescentX_zero_right {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (steepestDescentX ρ) (𝓝[>] 0) (𝓝 (xStart ρ)) := by
  have hcont := (continuousOn_steepestDescentX hρ).continuousWithinAt Set.self_mem_Ici
  have hinsert : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
    ext t; simp [le_iff_eq_or_lt, eq_comm]
  rw [hinsert, continuousWithinAt_insert_self] at hcont
  change Tendsto (steepestDescentX ρ) (𝓝[>] 0) (𝓝 (steepestDescentX ρ 0)) at hcont
  have hx0 : steepestDescentX ρ 0 = xStart ρ := by
    simpa [tauOfX_xStart hρ] using
      (strictMonoOn_tauOfX hρ).injOn
        (by rw [steepestDescentX_def, dite_eq_left ⟨hρ, le_rfl⟩]
            exact ((bijOn_tauOfX hρ).surjOn le_rfl).choose_spec.1)
        Set.self_mem_Ici
        (by rw [steepestDescentX_spec hρ le_rfl, tauOfX_xStart hρ])
  rwa [hx0] at hcont

private lemma tendsto_steepestDescentY_zero_right {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun τ ↦ steepestDescentY ρ (steepestDescentX ρ τ)) (𝓝[>] 0)
      (𝓝 (saddlePoint ρ).im) := by
  have hcont := (continuousOn_steepestDescentY hρ).continuousWithinAt Set.self_mem_Ici
  have hinsert : Set.Ici (xStart ρ) = insert (xStart ρ) (Set.Ioi (xStart ρ)) := by
    ext t; simp [le_iff_eq_or_lt, eq_comm]
  rw [hinsert, continuousWithinAt_insert_self] at hcont
  change Tendsto (steepestDescentY ρ) (𝓝[>] (xStart ρ))
    (𝓝 (steepestDescentY ρ (xStart ρ))) at hcont
  have hy0 : steepestDescentY ρ (xStart ρ) = (saddlePoint ρ).im := by
    rw [steepestDescentY_def, ite_eq_right (lt_irrefl _)]
  rw [hy0] at hcont
  refine hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_steepestDescentX_zero_right hρ)
    (eventually_mem_nhdsWithin.mono fun τ hτ ↦ xStart_lt_steepestDescentX' hρ hτ))

private lemma steepestDescentPath_eq {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) :
    steepestDescentPath ρ τ =
      (steepestDescentX ρ τ : ℂ) + Complex.I * (steepestDescentY ρ (steepestDescentX ρ τ) : ℂ) := by
  rw [steepestDescentPath_def]
  split_ifs with h
  · have h0 : τ = 0 := le_antisymm h hτ
    subst h0
    have hx0 : steepestDescentX ρ 0 = xStart ρ := by
      simpa [tauOfX_xStart hρ] using
        (strictMonoOn_tauOfX hρ).injOn
          (by rw [steepestDescentX_def, dite_eq_left ⟨hρ, le_rfl⟩]
              exact ((bijOn_tauOfX hρ).surjOn le_rfl).choose_spec.1)
          Set.self_mem_Ici
          (by rw [steepestDescentX_spec hρ le_rfl, tauOfX_xStart hρ])
    have hy0 : steepestDescentY ρ (xStart ρ) = (saddlePoint ρ).im := by
      rw [steepestDescentY_def, ite_eq_right (lt_irrefl _)]
    have hre0 : (saddlePoint ρ).re = xStart ρ := by
      rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
      · rw [saddlePoint_of_lt_one hlt, saddlePointA_def, xStart_def, ite_eq_left hlt]; simp
      · rw [saddlePoint_one, xStart_def, ite_eq_right (lt_irrefl 1)]; simp
      · rw [saddlePoint_of_one_lt hgt, saddlePointS_def, xStart_def,
          ite_eq_right (not_lt.mpr hgt.le)]
        simp
    rw [hx0, hy0, ← hre0]
    simpa [mul_comm] using (Complex.re_add_im (saddlePoint ρ)).symm
  · rfl

private lemma hwPhase_steepestDescentPath_re {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) :
    steepestDescentX ρ τ ^ 2 / 2 - steepestDescentY ρ (steepestDescentX ρ τ) ^ 2 / 2 +
        ρ * Real.cosh (steepestDescentX ρ τ) *
          Real.cos (steepestDescentY ρ (steepestDescentX ρ τ)) +
        Real.pi * steepestDescentY ρ (steepestDescentX ρ τ) =
      leadingExponent ρ + τ := by
  set x := steepestDescentX ρ τ
  set y := steepestDescentY ρ x
  have hphase := hwPhase_steepestDescentPath hρ hτ
  rw [steepestDescentPath_eq hρ hτ, hwPhase_def, Complex.cosh_add, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, mul_comm Complex.I (y : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hphase
  have hre := congrArg Complex.re hphase
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.div_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat, sq] at hre
  norm_num at hre
  linarith

private lemma deriv_hwPhase_steepestDescentPath_eq {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ) :
    deriv (hwPhase ρ) (steepestDescentPath ρ τ) =
      ((steepestDescentX ρ τ + ρ * Real.sinh (steepestDescentX ρ τ) *
          Real.cos (steepestDescentY ρ (steepestDescentX ρ τ)) : ℝ) : ℂ) +
      Complex.I * ((steepestDescentY ρ (steepestDescentX ρ τ) +
          ρ * Real.cosh (steepestDescentX ρ τ) *
            Real.sin (steepestDescentY ρ (steepestDescentX ρ τ)) - Real.pi : ℝ) : ℂ) := by
  set x := steepestDescentX ρ τ
  set y := steepestDescentY ρ x
  rw [steepestDescentPath_eq hρ hτ, deriv_hwPhase, Complex.sinh_add,
    mul_comm Complex.I (y : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  ring

private lemma self_le_sinh {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.sinh t - t)
      (fun t ↦ Real.cosh t - 1) hx0 (by fun_prop)
      (fun t _ ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t))
    rw [Real.sinh_zero, sub_zero, sub_zero, sub_zero, eq_div_iff hx0.ne'] at hslope
    linarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh c)) hx0.le]

private lemma tendsto_hwRationalIntegrand_mul_sqrt_zero_right_lt_one
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun τ : ℝ ↦ hwRationalIntegrand ρ (steepestDescentPath ρ τ) * (Real.sqrt τ : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.I * ((leadingCoeff ρ : ℝ) : ℂ))) := by
  set x₁ := saddleX1 ρ
  have hx₁ : 0 < x₁ := saddleX1_pos hρ0 hρ1
  set c := ρ * Real.cosh x₁ - 1
  have hc : 0 < c := sub_pos.mpr (one_lt_mul_cosh_saddleX1 hρ0 hρ1)
  have hxstart : xStart ρ = x₁ := by rw [xStart_def, ite_eq_left hρ1]
  have hx_tend : Tendsto (steepestDescentX ρ) (𝓝[>] 0) (𝓝 x₁) :=
    hxstart ▸ tendsto_steepestDescentX_zero_right hρ0
  have hy_tend : Tendsto (fun τ ↦ steepestDescentY ρ (steepestDescentX ρ τ)) (𝓝[>] 0)
      (𝓝 Real.pi) := by
    have him : (saddlePoint ρ).im = Real.pi := by
      rw [saddlePoint_of_lt_one hρ1, saddlePointA_def]; simp
    simpa [him] using tendsto_steepestDescentY_zero_right hρ0
  set v : ℝ → ℝ := fun τ ↦ Real.pi - steepestDescentY ρ (steepestDescentX ρ τ)
  have hv_tend : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    simpa [v] using (tendsto_const_nhds (x := Real.pi)).sub hy_tend
  have hv_pos : ∀ᶠ τ in 𝓝[>] 0, 0 < v τ :=
    eventually_mem_nhdsWithin.mono fun τ hτ ↦
      sub_pos.mpr (steepestDescentY_mem_Ioo hρ0 (xStart_lt_steepestDescentX' hρ0 hτ)).2
  have hv_le1 : ∀ᶠ τ in 𝓝[>] 0, v τ ≤ 1 := hv_tend.eventually (eventually_le_nhds zero_lt_one)
  have hx_le : ∀ᶠ τ in 𝓝[>] 0, steepestDescentX ρ τ ≤ x₁ + 1 :=
    hx_tend.eventually (eventually_le_nhds (lt_add_one x₁))
  have hsinh_diff_bound : ∀ᶠ τ in 𝓝[>] 0,
      0 ≤ ρ * Real.sinh (steepestDescentX ρ τ) - steepestDescentX ρ τ ∧
      ρ * Real.sinh (steepestDescentX ρ τ) - steepestDescentX ρ τ ≤ (x₁ + 1) * v τ ^ 2 := by
    filter_upwards [eventually_mem_nhdsWithin, hv_pos, hv_le1, hx_le] with τ hτ hv0 hv1 hx1
    set x := steepestDescentX ρ τ
    have hx_gt : x₁ < x := hxstart ▸ xStart_lt_steepestDescentX' hρ0 hτ
    have hx0 : 0 < x := lt_trans hx₁ hx_gt
    have hspec := steepestDescentY_spec hρ0 (xStart_lt_steepestDescentX' hρ0 hτ)
    have hsin_eq : Real.sin (steepestDescentY ρ x) = Real.sin (v τ) := by
      dsimp [v]; rw [Real.sin_pi_sub]
    rw [hsin_eq] at hspec
    have h56 : 5 / 6 * v τ ≤ Real.sin (v τ) := by
      have hsq : v τ ^ 2 ≤ 1 := pow_le_one₀ hv0.le hv1
      nlinarith [Real.sin_gt_sub_cube hv0]
    have hsin_gt : 0 < Real.sin (v τ) := by linarith
    have hratio_sin : (v τ - Real.sin (v τ)) / Real.sin (v τ) ≤ v τ ^ 2 := by
      have hsub : v τ - Real.sin (v τ) ≤ v τ ^ 3 / 6 := by linarith [Real.sin_gt_sub_cube hv0]
      rw [div_le_iff₀ hsin_gt]; nlinarith
    have hden : ρ * Real.sinh x ≠ 0 := mul_ne_zero hρ0.ne' (Real.sinh_pos_iff.mpr hx0).ne'
    have hpi_y : Real.pi - steepestDescentY ρ x = v τ := rfl
    rw [hpi_y] at hspec
    have hmul_eq : ρ * Real.sinh x * Real.sin (v τ) = x * v τ := by
      rw [div_eq_div_iff hv0.ne' hden] at hspec
      linarith
    have hsinh_eq : ρ * Real.sinh x - x = x * ((v τ - Real.sin (v τ)) / Real.sin (v τ)) := by
      rw [mul_div_assoc', eq_div_iff hsin_gt.ne']
      linarith
    rw [hsinh_eq]
    exact ⟨mul_nonneg hx0.le (div_nonneg (by linarith [Real.sin_le hv0.le]) hsin_gt.le),
      mul_le_mul hx1 hratio_sin (div_nonneg (by linarith [Real.sin_le hv0.le]) hsin_gt.le)
        (by positivity)⟩
  have hu_bound : ∀ᶠ τ in 𝓝[>] 0, steepestDescentX ρ τ - x₁ ≤
      ((x₁ + 1) / c) * v τ ^ 2 := by
    filter_upwards [eventually_mem_nhdsWithin, hsinh_diff_bound] with τ hτ hbd
    set x := steepestDescentX ρ τ
    have hx_gt : x₁ < x := hxstart ▸ xStart_lt_steepestDescentX' hρ0 hτ
    have hx₁_eq : ρ * Real.sinh x₁ - x₁ = 0 := by
      have h := saddleX1_spec hρ0 hρ1
      change ρ * (Real.sinh x₁ / x₁) = 1 at h
      field_simp [hx₁.ne'] at h ⊢; linarith
    obtain ⟨ξ₁, hξ₁, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ ρ * Real.sinh t - t)
      (fun t ↦ ρ * Real.cosh t - 1) hx_gt (by fun_prop)
      (fun t _ ↦ ((Real.hasDerivAt_sinh t).const_mul ρ).sub (hasDerivAt_id' t))
    have hcosh_le : Real.cosh x₁ ≤ Real.cosh ξ₁ := Real.cosh_le_cosh.mpr (by
      rw [abs_of_pos hx₁, abs_of_pos (lt_trans hx₁ hξ₁.1)]
      exact hξ₁.1.le)
    have hc_le : c ≤ ρ * Real.cosh ξ₁ - 1 := by dsimp [c]; gcongr
    have hxu : 0 < x - x₁ := sub_pos.mpr hx_gt
    rw [hx₁_eq, sub_zero, eq_div_iff hxu.ne'] at hslope
    have hcu : c * (x - x₁) ≤ (x₁ + 1) * v τ ^ 2 := by
      calc c * (x - x₁) ≤ (ρ * Real.cosh ξ₁ - 1) * (x - x₁) :=
            mul_le_mul_of_nonneg_right hc_le hxu.le
        _ = ρ * Real.sinh x - x := hslope
        _ ≤ (x₁ + 1) * v τ ^ 2 := hbd.2
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have htau_div_vsq : Tendsto (fun τ ↦ τ / v τ ^ 2) (𝓝[>] 0) (𝓝 (c / 2)) := by
    set g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - ρ * Real.cosh t
    have hg_diff : ∀ t : ℝ, HasDerivAt g (t - ρ * Real.sinh t) t := fun t ↦ by
      convert ((hasDerivAt_pow 2 t).div_const 2).sub ((Real.hasDerivAt_cosh t).const_mul ρ) using 1
      ring
    have hg'x₁ : x₁ - ρ * Real.sinh x₁ = 0 := by
      have h := saddleX1_spec hρ0 hρ1
      change ρ * (Real.sinh x₁ / x₁) = 1 at h
      field_simp [hx₁.ne'] at h ⊢; linarith
    set M := (1 + ρ * Real.cosh (x₁ + 1)) * ((x₁ + 1) / c) ^ 2
    have hg_bound : ∀ᶠ τ in 𝓝[>] 0,
        |g (steepestDescentX ρ τ) - g x₁| ≤ M * v τ ^ 4 := by
      filter_upwards [eventually_mem_nhdsWithin, hu_bound, hx_le, hv_pos] with τ hτ hu hx1 _
      set x := steepestDescentX ρ τ
      have hx_gt : x₁ < x := hxstart ▸ xStart_lt_steepestDescentX' hρ0 hτ
      obtain ⟨ξ₂, hξ₂, hslope1⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ t - ρ * Real.sinh t)
        hx_gt (by fun_prop) (fun t _ ↦ hg_diff t)
      obtain ⟨ξ₃, hξ₃, hslope2⟩ := exists_hasDerivAt_eq_slope (fun t ↦ t - ρ * Real.sinh t)
        (fun t ↦ 1 - ρ * Real.cosh t) hξ₂.1 (by fun_prop)
        (fun t _ ↦ (hasDerivAt_id' t).sub ((Real.hasDerivAt_sinh t).const_mul ρ))
      rw [eq_div_iff (sub_pos.mpr hx_gt).ne'] at hslope1
      rw [hg'x₁, sub_zero, eq_div_iff (sub_pos.mpr hξ₂.1).ne'] at hslope2
      have hcosh3 : Real.cosh ξ₃ ≤ Real.cosh (x₁ + 1) := Real.cosh_le_cosh.mpr (by
        rw [abs_of_pos (lt_trans hx₁ hξ₃.1), abs_of_pos (by positivity)]
        exact (lt_trans hξ₃.2 hξ₂.2).le.trans hx1)
      have hg'2_abs : |ξ₂ - ρ * Real.sinh ξ₂| ≤ (1 + ρ * Real.cosh (x₁ + 1)) * (x - x₁) := by
        rw [← hslope2, abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
        · calc |1 - ρ * Real.cosh ξ₃| ≤ |1| + |ρ * Real.cosh ξ₃| := abs_sub _ _
            _ = 1 + ρ * Real.cosh ξ₃ := by
                rw [abs_one, abs_of_pos (mul_pos hρ0 (Real.cosh_pos ξ₃))]
            _ ≤ 1 + ρ * Real.cosh (x₁ + 1) := by gcongr
        · rw [abs_of_pos (sub_pos.mpr hξ₂.1)]
          linarith [hξ₂.2]
      calc |g x - g x₁| = |(ξ₂ - ρ * Real.sinh ξ₂) * (x - x₁)| := by rw [← hslope1]
        _ = |ξ₂ - ρ * Real.sinh ξ₂| * (x - x₁) := by
            rw [abs_mul, abs_of_pos (sub_pos.mpr hx_gt)]
        _ ≤ (1 + ρ * Real.cosh (x₁ + 1)) * (x - x₁) * (x - x₁) :=
            mul_le_mul_of_nonneg_right hg'2_abs (sub_pos.mpr hx_gt).le
        _ = (1 + ρ * Real.cosh (x₁ + 1)) * (x - x₁) ^ 2 := by ring
        _ ≤ (1 + ρ * Real.cosh (x₁ + 1)) * (((x₁ + 1) / c) * v τ ^ 2) ^ 2 := by gcongr
        _ = M * v τ ^ 4 := by dsimp [M]; ring
    have hg_div_zero : Tendsto (fun τ ↦ (g (steepestDescentX ρ τ) - g x₁) / v τ ^ 2)
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_div_pow_of_bound (fun τ ↦ g (steepestDescentX ρ τ) - g x₁) v 0 M 2 2
        two_ne_zero hv_tend hv_pos (by filter_upwards [hg_bound] with τ hbd; simpa using hbd)
    have hcos_ratio : Tendsto (fun τ ↦ (1 - Real.cos (v τ)) / v τ ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) :=
      tendsto_div_pow_of_bound (fun τ ↦ 1 - Real.cos (v τ)) v (1 / 2) 4 2 2
        two_ne_zero hv_tend hv_pos (by
          filter_upwards [hv_pos, hv_le1] with τ hv0 hv1
          simpa [div_eq_mul_inv, mul_comm] using
            (real_hyperbolic_trig_taylor_bounds hv0.le hv1).2.2.2.1)
    have hcomb : Tendsto (fun τ ↦ (g (steepestDescentX ρ τ) - g x₁) / v τ ^ 2 +
        ρ * Real.cosh (steepestDescentX ρ τ) * ((1 - Real.cos (v τ)) / v τ ^ 2) - 1 / 2)
        (𝓝[>] 0) (𝓝 (0 + ρ * Real.cosh x₁ * (1 / 2) - 1 / 2)) :=
      ((hg_div_zero.add ((tendsto_const_nhds.mul (Real.continuous_cosh.continuousAt.tendsto.comp
        hx_tend)).mul hcos_ratio)).sub tendsto_const_nhds)
    rw [show 0 + ρ * Real.cosh x₁ * (1 / 2) - 1 / 2 = c / 2 by dsimp [c]; ring] at hcomb
    refine hcomb.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
    set x := steepestDescentX ρ τ
    have hre_phase := hwPhase_steepestDescentPath_re hρ0 hτ.le
    rw [leadingExponent_of_lt_one hρ0 hρ1] at hre_phase
    have hy_eq : steepestDescentY ρ x = Real.pi - v τ := by dsimp [v]; ring
    rw [hy_eq, Real.cos_pi_sub] at hre_phase
    have hτ_simp : τ = (g x - g x₁) + ρ * Real.cosh x * (1 - Real.cos (v τ)) - v τ ^ 2 / 2 := by
      dsimp [g]; linarith
    have hv0 : v τ ≠ 0 := (sub_pos.mpr (steepestDescentY_mem_Ioo hρ0
      (xStart_lt_steepestDescentX' hρ0 hτ)).2).ne'
    have hτ_div : τ / v τ ^ 2 = (g x - g x₁) / v τ ^ 2 +
        ρ * Real.cosh x * ((1 - Real.cos (v τ)) / v τ ^ 2) - 1 / 2 := by
      rw [div_eq_iff (pow_ne_zero 2 hv0)]
      have hid : ((g x - g x₁) / v τ ^ 2 +
          ρ * Real.cosh x * ((1 - Real.cos (v τ)) / v τ ^ 2) - 1 / 2) * v τ ^ 2 =
          (g x - g x₁) + ρ * Real.cosh x * (1 - Real.cos (v τ)) - v τ ^ 2 / 2 := by
        field_simp
      linarith
    exact hτ_div.symm
  have hsqrt_ratio : Tendsto (fun τ ↦ Real.sqrt τ / v τ) (𝓝[>] 0) (𝓝 (Real.sqrt (c / 2))) := by
    have hsq := (Real.continuous_sqrt.continuousAt.tendsto.comp htau_div_vsq)
    refine hsq.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hv_pos] with τ hτ hv0
    change Real.sqrt (τ / v τ ^ 2) = Real.sqrt τ / v τ
    rw [Real.sqrt_div hτ.le, Real.sqrt_sq hv0.le]
  have hsin_ratio : Tendsto (fun τ ↦ Real.sin (v τ) / v τ) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_div_pow_of_bound (fun τ ↦ Real.sin (v τ)) v 1 5 1 2
      two_ne_zero hv_tend hv_pos (by
        filter_upwards [hv_pos, hv_le1] with τ hv0 hv1
        simpa using (real_hyperbolic_trig_taylor_bounds hv0.le hv1).2.2.2.2.2)
  have hwre_ratio : Tendsto (fun τ ↦
      (deriv (hwPhase ρ) (steepestDescentPath ρ τ)).re / v τ) (𝓝[>] 0) (𝓝 0) := by
    set K := (x₁ + 1) + ρ * Real.sinh (x₁ + 1) / 2
    have hbd : ∀ᶠ τ in 𝓝[>] 0,
        |(deriv (hwPhase ρ) (steepestDescentPath ρ τ)).re - 0 * v τ ^ 1| ≤
          K * v τ ^ (1 + 1) := by
      filter_upwards [eventually_mem_nhdsWithin, hsinh_diff_bound, hx_le, hv_pos, hv_le1]
        with τ hτ hbd hx1 hv0 _
      set x := steepestDescentX ρ τ
      have hx0 : 0 < x := lt_trans hx₁ (hxstart ▸ xStart_lt_steepestDescentX' hρ0 hτ)
      have hcos_bd : 0 ≤ 1 - Real.cos (v τ) ∧ 1 - Real.cos (v τ) ≤ v τ ^ 2 / 2 :=
        ⟨sub_nonneg.mpr (Real.cos_le_one _),
          by linarith [Real.one_sub_sq_div_two_le_cos (x := v τ)]⟩
      have hsinh_x1 : Real.sinh x ≤ Real.sinh (x₁ + 1) := Real.sinh_le_sinh.mpr hx1
      rw [deriv_hwPhase_steepestDescentPath_eq hρ0 hτ.le]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      have hy_eq : steepestDescentY ρ x = Real.pi - v τ := by dsimp [v]; ring
      rw [hy_eq, Real.cos_pi_sub]
      have hre_eq : x + ρ * Real.sinh x * -Real.cos (v τ) =
          -(ρ * Real.sinh x - x) + ρ * Real.sinh x * (1 - Real.cos (v τ)) := by ring
      rw [hre_eq, sub_zero, pow_two, abs_le]
      have h1 : ρ * Real.sinh x ≤ ρ * Real.sinh (x₁ + 1) := by nlinarith
      have h2 : ρ * Real.sinh x * (1 - Real.cos (v τ)) ≤
          (ρ * Real.sinh (x₁ + 1) / 2) * v τ ^ 2 := by
        nlinarith [mul_nonneg hρ0.le (Real.sinh_pos_iff.mpr hx0).le]
      have h3 : 0 ≤ ρ * Real.sinh x * (1 - Real.cos (v τ)) :=
        mul_nonneg (mul_nonneg hρ0.le (Real.sinh_pos_iff.mpr hx0).le) hcos_bd.1
      have hK : K * (v τ * v τ) =
          (x₁ + 1) * v τ ^ 2 + (ρ * Real.sinh (x₁ + 1) / 2) * v τ ^ 2 := by
        dsimp [K]; ring
      rw [hK]
      constructor <;> linarith
    simpa using tendsto_div_pow_of_bound
      (fun τ ↦ (deriv (hwPhase ρ) (steepestDescentPath ρ τ)).re) v 0 K 1 1
      one_ne_zero hv_tend hv_pos hbd
  have hwim_ratio : Tendsto (fun τ ↦
      (deriv (hwPhase ρ) (steepestDescentPath ρ τ)).im / v τ) (𝓝[>] 0) (𝓝 c) := by
    have hlim : Tendsto
        (fun τ ↦ ρ * Real.cosh (steepestDescentX ρ τ) * (Real.sin (v τ) / v τ) - 1)
        (𝓝[>] 0) (𝓝 (ρ * Real.cosh x₁ * 1 - 1)) :=
      ((tendsto_const_nhds.mul (Real.continuous_cosh.continuousAt.tendsto.comp hx_tend)).mul
        hsin_ratio).sub tendsto_const_nhds
    rw [show ρ * Real.cosh x₁ * 1 - 1 = c by dsimp [c]; ring] at hlim
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
    dsimp only
    have hv0 : v τ ≠ 0 := (sub_pos.mpr (steepestDescentY_mem_Ioo hρ0
      (xStart_lt_steepestDescentX' hρ0 hτ)).2).ne'
    set x := steepestDescentX ρ τ
    have hx_eq : steepestDescentX ρ τ = x := rfl
    rw [deriv_hwPhase_steepestDescentPath_eq hρ0 hτ.le]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    have hsin_y : Real.sin (steepestDescentY ρ x) = Real.sin (v τ) := by
      dsimp [v]; rw [Real.sin_pi_sub]
    have hy_sub : steepestDescentY ρ x - Real.pi = -v τ := by dsimp [v]; ring
    rw [hx_eq, hsin_y, show steepestDescentY ρ x + ρ * Real.cosh x * Real.sin (v τ) - Real.pi =
      (steepestDescentY ρ x - Real.pi) + ρ * Real.cosh x * Real.sin (v τ) by ring, hy_sub]
    field_simp [hv0]
    ring
  have hw_div_v : Tendsto (fun τ ↦ deriv (hwPhase ρ) (steepestDescentPath ρ τ) / (v τ : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.I * (c : ℂ))) := by
    have hv0 : ∀ᶠ τ in 𝓝[>] 0, v τ ≠ 0 :=
      hv_pos.mono fun _ h ↦ h.ne'
    simpa using tendsto_complex_of_re_im_div hwre_ratio hwim_ratio hv0
  have hsinh_tend : Tendsto (fun τ ↦ Complex.sinh (steepestDescentPath ρ τ))
      (𝓝[>] 0) (𝓝 (-(Real.sinh x₁ : ℂ))) := by
    have hsp_sinh : Complex.sinh ((x₁ : ℂ) + Complex.I * Real.pi) = -(Real.sinh x₁ : ℂ) := by
      rw [Complex.sinh_add, mul_comm Complex.I (Real.pi : ℂ), Complex.cosh_mul_I,
        Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
      simp [Complex.ofReal_sinh]
    rw [← hsp_sinh]
    refine Complex.continuous_sinh.continuousAt.tendsto.comp ?_
    have hpath := (Complex.continuous_ofReal.continuousAt.tendsto.comp hx_tend).add
      ((tendsto_const_nhds (x := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hy_tend))
    refine hpath.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
    exact (steepestDescentPath_eq hρ0 hτ.le).symm
  have hlim := (hsinh_tend.div hw_div_v (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hc.ne'))).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt_ratio)
  have hlim_eq : -(Real.sinh x₁ : ℂ) / (Complex.I * (c : ℂ)) * ((Real.sqrt (c / 2) : ℝ) : ℂ) =
      Complex.I * ((leadingCoeff ρ : ℝ) : ℂ) := by
    rw [leadingCoeff_of_lt_one hρ1]
    have hreal : Real.sinh x₁ / c * Real.sqrt (c / 2) =
        Real.sinh x₁ / Real.sqrt (2 * (ρ * Real.cosh x₁ - 1)) := by
      calc Real.sinh x₁ / c * Real.sqrt (c / 2)
        _ = Real.sinh x₁ * (Real.sqrt (c / 2) / c) := by ring
        _ = Real.sinh x₁ * (1 / Real.sqrt (2 * c)) := by rw [sqrt_half_div_eq hc]
        _ = Real.sinh x₁ / Real.sqrt (2 * (ρ * Real.cosh x₁ - 1)) := by dsimp [c]; ring
    rw [← hreal]
    push_cast
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    field_simp [hcC, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  rw [hlim_eq] at hlim
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
  simp only [Pi.div_apply, Function.comp_apply]
  have hv0 : (v τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr
    (steepestDescentY_mem_Ioo hρ0 (xStart_lt_steepestDescentX' hρ0 hτ)).2).ne'
  rw [hwRationalIntegrand_eq_sinh_div_deriv]
  push_cast
  field_simp [hv0]

private lemma tendsto_hwRationalIntegrand_mul_sqrt_zero_right_one :
    Tendsto (fun τ : ℝ ↦ hwRationalIntegrand 1 (steepestDescentPath 1 τ) * (Real.sqrt τ : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.I * ((leadingCoeff 1 : ℝ) : ℂ))) := by
  have hxstart : xStart 1 = 0 := by rw [xStart_def, ite_eq_right (lt_irrefl 1)]
  have hx_tend : Tendsto (steepestDescentX 1) (𝓝[>] 0) (𝓝 0) :=
    hxstart ▸ tendsto_steepestDescentX_zero_right zero_lt_one
  have hy_tend : Tendsto (fun τ ↦ steepestDescentY 1 (steepestDescentX 1 τ)) (𝓝[>] 0)
      (𝓝 Real.pi) := by
    have him : (saddlePoint 1).im = Real.pi := by rw [saddlePoint_one]; simp
    simpa [him] using tendsto_steepestDescentY_zero_right zero_lt_one
  set v : ℝ → ℝ := fun τ ↦ Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)
  have hv_tend : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    simpa [v] using (tendsto_const_nhds (x := Real.pi)).sub hy_tend
  have hx_pos : ∀ᶠ τ in 𝓝[>] 0, 0 < steepestDescentX 1 τ :=
    eventually_mem_nhdsWithin.mono fun τ hτ ↦ hxstart ▸ xStart_lt_steepestDescentX' zero_lt_one hτ
  have hv_pos : ∀ᶠ τ in 𝓝[>] 0, 0 < v τ :=
    eventually_mem_nhdsWithin.mono fun τ hτ ↦
      sub_pos.mpr (steepestDescentY_mem_Ioo zero_lt_one
        (xStart_lt_steepestDescentX' zero_lt_one hτ)).2
  have hx_le1 : ∀ᶠ τ in 𝓝[>] 0, steepestDescentX 1 τ ≤ 1 :=
    hx_tend.eventually (eventually_le_nhds zero_lt_one)
  have hv_le1 : ∀ᶠ τ in 𝓝[>] 0, v τ ≤ 1 :=
    hv_tend.eventually (eventually_le_nhds zero_lt_one)
  have hsinh_cube : Tendsto (fun τ ↦
      (Real.sinh (steepestDescentX 1 τ) - steepestDescentX 1 τ) / steepestDescentX 1 τ ^ 3)
      (𝓝[>] 0) (𝓝 (1 / 6)) :=
    tendsto_div_pow_of_bound _ _ (1 / 6) 4 3 2 two_ne_zero hx_tend hx_pos (by
      filter_upwards [hx_pos, hx_le1] with τ hx0 hx1
      simpa [div_eq_mul_inv, mul_comm] using
        (real_hyperbolic_trig_taylor_bounds hx0.le hx1).2.1)
  have hsin_cube : Tendsto (fun τ ↦ (v τ - Real.sin (v τ)) / v τ ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) :=
    tendsto_div_pow_of_bound _ _ (1 / 6) 4 3 2 two_ne_zero hv_tend hv_pos (by
      filter_upwards [hv_pos, hv_le1] with τ hv0 hv1
      simpa [div_eq_mul_inv, mul_comm] using
        (real_hyperbolic_trig_taylor_bounds hv0.le hv1).2.2.2.2.1)
  have hsin_lin : Tendsto (fun τ ↦ Real.sin (v τ) / v τ) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_div_pow_of_bound _ _ 1 5 1 2 two_ne_zero hv_tend hv_pos (by
      filter_upwards [hv_pos, hv_le1] with τ hv0 hv1
      simpa [div_eq_mul_inv, mul_comm] using
        (real_hyperbolic_trig_taylor_bounds hv0.le hv1).2.2.2.2.2)
  have hv_div_x : Tendsto (fun τ ↦ v τ / steepestDescentX 1 τ) (𝓝[>] 0) (𝓝 1) := by
    have hsq_tend : Tendsto (fun τ ↦ (v τ / steepestDescentX 1 τ) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have hquot := (hsinh_cube.mul hsin_lin).div hsin_cube (by norm_num)
      rw [show (1 / 6 : ℝ) * 1 / (1 / 6) = 1 by norm_num] at hquot
      refine hquot.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin, hx_pos, hv_pos] with τ hτ hx0 hv0
      set x := steepestDescentX 1 τ
      have hspec := steepestDescentY_spec zero_lt_one (xStart_lt_steepestDescentX' zero_lt_one hτ)
      have hsin_eq : Real.sin (steepestDescentY 1 x) = Real.sin (v τ) := by
        dsimp [v]; rw [Real.sin_pi_sub]
      have hpi_y : Real.pi - steepestDescentY 1 x = v τ := rfl
      rw [hsin_eq, hpi_y, one_mul] at hspec
      have hsinh0 : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx0).ne'
      have hmul : Real.sinh x * Real.sin (v τ) = x * v τ := by
        rw [div_eq_div_iff hv0.ne' hsinh0] at hspec
        linarith
      have hsub_ne : v τ - Real.sin (v τ) ≠ 0 := sub_ne_zero.mpr (Real.sin_lt hv0).ne'
      calc ((Real.sinh x - x) / x ^ 3 * (Real.sin (v τ) / v τ)) /
            ((v τ - Real.sin (v τ)) / v τ ^ 3)
        _ = ((Real.sinh x - x) * Real.sin (v τ) * v τ ^ 2) /
              (x ^ 3 * (v τ - Real.sin (v τ))) := by
            field_simp
        _ = (x * (v τ - Real.sin (v τ)) * v τ ^ 2) /
              (x ^ 3 * (v τ - Real.sin (v τ))) := by
            congr 2; linarith
        _ = (v τ / x) ^ 2 := by
            field_simp
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [hx_pos, hv_pos] with τ hx0 hv0
    exact Real.sqrt_sq (div_pos hv0 hx0).le
  set ζ : ℝ → ℂ := fun τ ↦ steepestDescentPath 1 τ - Complex.I * Real.pi
  have hζ_norm_le : ∀ᶠ τ in 𝓝[>] 0, ‖ζ τ‖ ≤ 3 * steepestDescentX 1 τ := by
    filter_upwards [eventually_mem_nhdsWithin, hx_pos, hv_pos,
      hv_div_x.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2))]
      with τ hτ hx0 hv0 hv2x
    have hζ_eq : ζ τ = (steepestDescentX 1 τ : ℂ) - Complex.I * (v τ : ℂ) := by
      rw [show ζ τ = steepestDescentPath 1 τ - Complex.I * Real.pi from rfl,
        steepestDescentPath_eq zero_lt_one hτ.le]
      dsimp [v]; push_cast; ring
    rw [hζ_eq]
    calc ‖(steepestDescentX 1 τ : ℂ) - Complex.I * (v τ : ℂ)‖
      _ ≤ ‖(steepestDescentX 1 τ : ℂ)‖ + ‖Complex.I * (v τ : ℂ)‖ := norm_sub_le _ _
      _ = steepestDescentX 1 τ + v τ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0, abs_of_pos hv0]
      _ ≤ 3 * steepestDescentX 1 τ := by
          have hvle : v τ ≤ 2 * steepestDescentX 1 τ := (div_le_iff₀ hx0).mp hv2x
          linarith
  have hζ_le1 : ∀ᶠ τ in 𝓝[>] 0, ‖ζ τ‖ ≤ 1 := by
    filter_upwards [hζ_norm_le,
      hx_tend.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 3))]
      with τ h1 h2
    linarith
  have hζ_ratio : Tendsto (fun τ ↦ ζ τ / (steepestDescentX 1 τ : ℂ)) (𝓝[>] 0)
      (𝓝 (1 - Complex.I)) := by
    have hlim : Tendsto (fun τ ↦ (1 : ℂ) - Complex.I * ((v τ / steepestDescentX 1 τ : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (1 - Complex.I * ((1 : ℝ) : ℂ))) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds (x := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hv_div_x))
    rw [Complex.ofReal_one, mul_one] at hlim
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
    have hx0 : (steepestDescentX 1 τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (hxstart ▸ xStart_lt_steepestDescentX' zero_lt_one hτ).ne'
    have hζ_eq : ζ τ = (steepestDescentX 1 τ : ℂ) - Complex.I * (v τ : ℂ) := by
      rw [show ζ τ = steepestDescentPath 1 τ - Complex.I * Real.pi from rfl,
        steepestDescentPath_eq zero_lt_one hτ.le]
      dsimp [v]; push_cast; ring
    dsimp only
    rw [hζ_eq]
    push_cast
    field_simp [hx0]
  have htau_x4 : Tendsto (fun τ : ℝ ↦ τ / steepestDescentX 1 τ ^ 4) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    have hlimC : Tendsto (fun τ : ℝ ↦ (τ : ℂ) / (steepestDescentX 1 τ : ℂ) ^ 4) (𝓝[>] 0)
        (𝓝 (-((1 - Complex.I) ^ 4 / 24))) := by
      have hzero : Tendsto (fun τ : ℝ ↦
          (τ : ℂ) / (steepestDescentX 1 τ : ℂ) ^ 4 + (ζ τ / (steepestDescentX 1 τ : ℂ)) ^ 4 / 24)
          (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom : Tendsto (fun τ ↦ 2187 * steepestDescentX 1 τ ^ 2) (𝓝[>] 0)
            (𝓝 (2187 * 0 ^ 2)) :=
          tendsto_const_nhds.mul (hx_tend.pow 2)
        rw [zero_pow two_ne_zero, mul_zero] at hdom
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        filter_upwards [eventually_mem_nhdsWithin, hx_pos, hζ_norm_le, hζ_le1]
          with τ hτ hx0 h3x h1
        have hbd := (sinh_cosh_taylor_bounds h1).1
        have hsub : 1 / 2 * ζ τ ^ 2 - Complex.cosh (ζ τ) + 1 = (τ : ℂ) := by
          linear_combination steepestDescentPath_one_sub_eq hτ.le
        rw [hsub] at hbd
        have hxC : (steepestDescentX 1 τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
        have hid : (τ : ℂ) / (steepestDescentX 1 τ : ℂ) ^ 4 +
            (ζ τ / (steepestDescentX 1 τ : ℂ)) ^ 4 / 24 =
            ((τ : ℂ) + ζ τ ^ 4 / 24) / (steepestDescentX 1 τ : ℂ) ^ 4 := by
          field_simp [hxC]
        rw [hid, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        calc ‖(τ : ℂ) + ζ τ ^ 4 / 24‖ / steepestDescentX 1 τ ^ 4
          _ ≤ (3 * ‖ζ τ‖ ^ 6) / steepestDescentX 1 τ ^ 4 :=
              div_le_div_of_nonneg_right hbd (by positivity)
          _ ≤ (3 * (3 * steepestDescentX 1 τ) ^ 6) / steepestDescentX 1 τ ^ 4 := by
              gcongr
          _ = 2187 * steepestDescentX 1 τ ^ 2 := by
              field_simp [hx0.ne']; ring
      have hsub := hzero.sub (hζ_ratio.pow 4 |>.div_const 24)
      simpa using hsub
    have hval : -((1 - Complex.I) ^ 4 / 24) = ((1 / 6 : ℝ) : ℂ) := by
      have hI2 : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
        linear_combination Complex.I_sq
      have hI4 : (1 - Complex.I) ^ 4 = -4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hI2]
        linear_combination 4 * Complex.I_sq
      rw [hI4]
      norm_num
    rw [hval] at hlimC
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hlimC
    rw [Complex.ofReal_re] at hre
    refine hre.congr fun τ ↦ ?_
    change ((τ : ℂ) / (steepestDescentX 1 τ : ℂ) ^ 4).re = τ / steepestDescentX 1 τ ^ 4
    rw [show (τ : ℂ) / (steepestDescentX 1 τ : ℂ) ^ 4 =
      ((τ / steepestDescentX 1 τ ^ 4 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hsqrt_x2 : Tendsto (fun τ ↦ Real.sqrt τ / steepestDescentX 1 τ ^ 2) (𝓝[>] 0)
      (𝓝 (1 / Real.sqrt 6)) := by
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp htau_x4
    rw [Real.sqrt_div zero_le_one 6, Real.sqrt_one] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hx_pos] with τ hτ hx0
    change Real.sqrt (τ / steepestDescentX 1 τ ^ 4) = Real.sqrt τ / steepestDescentX 1 τ ^ 2
    rw [Real.sqrt_div hτ.le, show steepestDescentX 1 τ ^ 4 = (steepestDescentX 1 τ ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hζ_ne : ∀ᶠ τ in 𝓝[>] 0, ζ τ ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin, hx_pos] with τ hτ hx0
    intro h0
    have hre : (ζ τ).re = steepestDescentX 1 τ := by
      rw [show ζ τ = steepestDescentPath 1 τ - Complex.I * Real.pi from rfl,
        steepestDescentPath_eq zero_lt_one hτ.le]
      simp
    rw [h0, Complex.zero_re] at hre
    linarith
  have hsinh_ζ_lin : Tendsto (fun τ ↦ Complex.sinh (ζ τ) / ζ τ) (𝓝[>] 0) (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun τ ↦ 45 * steepestDescentX 1 τ ^ 2) (𝓝[>] 0) (𝓝 (45 * 0 ^ 2)) :=
      tendsto_const_nhds.mul (hx_tend.pow 2)
    rw [zero_pow two_ne_zero, mul_zero] at hdom
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hζ_ne, hζ_norm_le, hζ_le1, hx_pos] with τ hζ0 h3x h1 hx0
    have hbd := (sinh_cosh_taylor_bounds h1).2.2
    rw [show Complex.sinh (ζ τ) / ζ τ - 1 = (Complex.sinh (ζ τ) - ζ τ) / ζ τ by
      field_simp [hζ0], norm_div]
    calc ‖Complex.sinh (ζ τ) - ζ τ‖ / ‖ζ τ‖
      _ ≤ (5 * ‖ζ τ‖ ^ 3) / ‖ζ τ‖ := div_le_div_of_nonneg_right hbd (norm_nonneg _)
      _ = 5 * ‖ζ τ‖ ^ 2 := by field_simp [norm_ne_zero_iff.mpr hζ0]
      _ ≤ 5 * (3 * steepestDescentX 1 τ) ^ 2 := by gcongr
      _ = 45 * steepestDescentX 1 τ ^ 2 := by ring
  have hsinh_ζ_cube : Tendsto (fun τ ↦ (Complex.sinh (ζ τ) - ζ τ) / ζ τ ^ 3) (𝓝[>] 0)
      (𝓝 (1 / 6)) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun τ ↦ 36 * steepestDescentX 1 τ ^ 2) (𝓝[>] 0) (𝓝 (36 * 0 ^ 2)) :=
      tendsto_const_nhds.mul (hx_tend.pow 2)
    rw [zero_pow two_ne_zero, mul_zero] at hdom
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hζ_ne, hζ_norm_le, hζ_le1, hx_pos] with τ hζ0 h3x h1 hx0
    have hbd := (sinh_cosh_taylor_bounds h1).2.1
    rw [show (Complex.sinh (ζ τ) - ζ τ) / ζ τ ^ 3 - 1 / 6 =
        ((Complex.sinh (ζ τ) - ζ τ) - ζ τ ^ 3 / 6) / ζ τ ^ 3 by field_simp [hζ0],
      norm_div, norm_pow]
    calc ‖(Complex.sinh (ζ τ) - ζ τ) - ζ τ ^ 3 / 6‖ / ‖ζ τ‖ ^ 3
      _ ≤ (4 * ‖ζ τ‖ ^ 5) / ‖ζ τ‖ ^ 3 := div_le_div_of_nonneg_right hbd (by positivity)
      _ = 4 * ‖ζ τ‖ ^ 2 := by field_simp [norm_ne_zero_iff.mpr hζ0]
      _ ≤ 4 * (3 * steepestDescentX 1 τ) ^ 2 := by gcongr
      _ = 36 * steepestDescentX 1 τ ^ 2 := by ring
  have hI2 : (1 - Complex.I) ^ 2 ≠ 0 := by
    have h : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
      calc (1 - Complex.I) ^ 2 = 1 - 2 * Complex.I + Complex.I ^ 2 := by ring
        _ = -2 * Complex.I := by rw [Complex.I_sq]; ring
    rw [h]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hlim := ((hsinh_ζ_lin.div hsinh_ζ_cube (by norm_num)).div (hζ_ratio.pow 2) hI2).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt_x2)
  have hlim_eq : ((1 : ℂ) / (1 / 6)) / (1 - Complex.I) ^ 2 * ((1 / Real.sqrt 6 : ℝ) : ℂ) =
      Complex.I * ((leadingCoeff 1 : ℝ) : ℂ) := by
    rw [leadingCoeff_one]
    have hI2_eq : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
      calc (1 - Complex.I) ^ 2 = 1 - 2 * Complex.I + Complex.I ^ 2 := by ring
        _ = -2 * Complex.I := by rw [Complex.I_sq]; ring
    rw [hI2_eq]
    have hreal : (6 : ℝ) / (-2) * (1 / Real.sqrt 6) = -Real.sqrt (3 / 2) := by
      have hsq6 : (6 : ℝ) = Real.sqrt 6 * Real.sqrt 6 := (Real.mul_self_sqrt (by norm_num)).symm
      have hdiv : Real.sqrt 6 / 2 = Real.sqrt (3 / 2) := by
        calc Real.sqrt 6 / 2 = Real.sqrt 6 / Real.sqrt (2 ^ 2) := by
              rw [Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (6 / 2 ^ 2) := (Real.sqrt_div (by norm_num) (2 ^ 2)).symm
          _ = Real.sqrt (3 / 2) := by norm_num
      calc (6 : ℝ) / (-2) * (1 / Real.sqrt 6)
        _ = -((Real.sqrt 6 * Real.sqrt 6) / Real.sqrt 6 / 2) := by rw [← hsq6]; ring
        _ = -(Real.sqrt 6 / 2) := by
            rw [mul_div_cancel_right₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
        _ = -Real.sqrt (3 / 2) := by rw [hdiv]
    push_cast
    have hsq6C : (Real.sqrt 6 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hrealC : ((6 : ℂ) / (-2) * (1 / (Real.sqrt 6 : ℂ))) =
        ((-Real.sqrt (3 / 2) : ℝ) : ℂ) := by
      exact_mod_cast hreal
    calc ((1 : ℂ) / (1 / 6)) / (-2 * Complex.I) * (1 / (Real.sqrt 6 : ℂ))
      _ = -Complex.I * ((6 : ℂ) / (-2) * (1 / (Real.sqrt 6 : ℂ))) := by
          field_simp [Complex.I_ne_zero, hsq6C]
          exact Complex.I_sq.symm
      _ = -Complex.I * ((-Real.sqrt (3 / 2) : ℝ) : ℂ) := by rw [hrealC]
      _ = Complex.I * ((Real.sqrt (3 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hlim_eq] at hlim
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
  have hx0 : (steepestDescentX 1 τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (hxstart ▸ xStart_lt_steepestDescentX' zero_lt_one hτ).ne'
  have hζ0 : ζ τ ≠ 0 := by
    intro h0
    have hre : (ζ τ).re = steepestDescentX 1 τ := by
      rw [show ζ τ = steepestDescentPath 1 τ - Complex.I * Real.pi from rfl,
        steepestDescentPath_eq zero_lt_one hτ.le]
      simp
    rw [h0, Complex.zero_re] at hre
    exact hx0 (Complex.ofReal_eq_zero.mpr hre.symm)
  have hpath_eq : steepestDescentPath 1 τ = ζ τ + Complex.I * Real.pi := (sub_add_cancel _ _).symm
  simp only [Pi.div_apply, Function.comp_apply]
  rw [hpath_eq, hwRationalIntegrand_one_add_I_mul_pi]
  push_cast
  field_simp [hζ0, hx0]

private lemma tendsto_hwRationalIntegrand_mul_sqrt_zero_right_one_lt
    {ρ : ℝ} (hρ : 1 < ρ) :
    Tendsto (fun τ : ℝ ↦ hwRationalIntegrand ρ (steepestDescentPath ρ τ) * (Real.sqrt τ : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.I * ((leadingCoeff ρ : ℝ) : ℂ))) := by
  have hρ0 : 0 < ρ := lt_trans zero_lt_one hρ
  set y₁ := saddleY1 ρ
  have hy₁ : y₁ ∈ Set.Ioo 0 Real.pi := saddleY1_mem_Ioo hρ
  set c := 1 + ρ * Real.cos y₁
  have hc : 0 < c := zero_lt_one_add_mul_cos_saddleY1 hρ
  have hxstart : xStart ρ = 0 := by rw [xStart_def, ite_eq_right (not_lt.mpr hρ.le)]
  have hx_tend : Tendsto (steepestDescentX ρ) (𝓝[>] 0) (𝓝 0) :=
    hxstart ▸ tendsto_steepestDescentX_zero_right hρ0
  have hy_tend : Tendsto (fun τ ↦ steepestDescentY ρ (steepestDescentX ρ τ)) (𝓝[>] 0)
      (𝓝 y₁) := by
    have him : (saddlePoint ρ).im = y₁ := by
      rw [saddlePoint_of_one_lt hρ, saddlePointS_def]; simp [y₁]
    simpa [him] using tendsto_steepestDescentY_zero_right hρ0
  have hx_pos : ∀ᶠ τ in 𝓝[>] 0, 0 < steepestDescentX ρ τ :=
    eventually_mem_nhdsWithin.mono fun τ hτ ↦ hxstart ▸ xStart_lt_steepestDescentX' hρ0 hτ
  have hx_le1 : ∀ᶠ τ in 𝓝[>] 0, steepestDescentX ρ τ ≤ 1 :=
    hx_tend.eventually (eventually_le_nhds zero_lt_one)
  have hy_lt : ∀ᶠ τ in 𝓝[>] 0, steepestDescentY ρ (steepestDescentX ρ τ) < y₁ := by
    filter_upwards [eventually_mem_nhdsWithin] with τ hτ
    have hlt := strictAntiOn_steepestDescentY hρ0 Set.self_mem_Ici
      (by rw [steepestDescentX_def, dite_eq_left ⟨hρ0, hτ.le⟩]
          exact ((bijOn_tauOfX hρ0).surjOn hτ.le).choose_spec.1)
      (xStart_lt_steepestDescentX' hρ0 hτ)
    have him : steepestDescentY ρ (xStart ρ) = y₁ := by
      rw [steepestDescentY_def, ite_eq_right (lt_irrefl _), saddlePoint_of_one_lt hρ,
        saddlePointS_def]
      simp [y₁]
    rwa [him] at hlt
  have hv_bound : ∀ᶠ τ in 𝓝[>] 0,
      y₁ - steepestDescentY ρ (steepestDescentX ρ τ) ≤
        (10 * ρ / c) * steepestDescentX ρ τ ^ 2 := by
    have hy_near : ∀ᶠ y in 𝓝 y₁, |y - y₁| ≤ (c / 2) / ρ :=
      Metric.closedBall_mem_nhds y₁ (by positivity : 0 < (c / 2) / ρ)
    filter_upwards [eventually_mem_nhdsWithin, hx_pos, hx_le1, hy_lt,
      hy_tend.eventually hy_near] with τ hτ hx0 hx1 hy_lt1 hdist_y
    set x := steepestDescentX ρ τ
    set y := steepestDescentY ρ x
    have hy_ioo : y ∈ Set.Ioo 0 Real.pi :=
      steepestDescentY_mem_Ioo hρ0 (xStart_lt_steepestDescentX' hρ0 hτ)
    have hspec := steepestDescentY_spec hρ0 (xStart_lt_steepestDescentX' hρ0 hτ)
    have hy₁_spec := saddleY1_spec hρ
    have hpi_y : Real.pi - y ≠ 0 := (sub_pos.mpr hy_ioo.2).ne'
    have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx0
    have hq_eq : (y₁ + ρ * Real.sin y₁) - (y + ρ * Real.sin y) =
        ρ * (Real.sinh x / x - 1) * Real.sin y := by
      have hmul : ρ * (Real.sinh x / x) * Real.sin y = Real.pi - y := by
        rw [div_eq_div_iff hpi_y (mul_ne_zero hρ0.ne' hsinh_pos.ne')] at hspec
        field_simp [hx0.ne']
        linarith
      linarith
    obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ t + ρ * Real.sin t)
      (fun t ↦ 1 + ρ * Real.cos t) hy_lt1 (by fun_prop)
      (fun t _ ↦ (hasDerivAt_id' t).add ((Real.hasDerivAt_sin t).const_mul ρ))
    have hc2_le : c / 2 ≤ 1 + ρ * Real.cos η := by
      have hlip : |Real.cos η - Real.cos y₁| ≤ |η - y₁| := Real.abs_cos_sub_cos_le η y₁
      have hdist_η : |η - y₁| ≤ |y - y₁| := by
        rw [abs_of_neg (sub_neg.mpr hη.2), abs_of_neg (sub_neg.mpr hy_lt1)]
        linarith [hη.1]
      have hmul : ρ * |Real.cos η - Real.cos y₁| ≤ c / 2 := by
        calc ρ * |Real.cos η - Real.cos y₁| ≤ ρ * |η - y₁| := mul_le_mul_of_nonneg_left hlip hρ0.le
          _ ≤ ρ * |y - y₁| := mul_le_mul_of_nonneg_left hdist_η hρ0.le
          _ ≤ ρ * ((c / 2) / ρ) := mul_le_mul_of_nonneg_left hdist_y hρ0.le
          _ = c / 2 := mul_div_cancel₀ _ hρ0.ne'
      rw [← abs_of_pos hρ0, ← abs_mul, abs_le] at hmul
      linarith [hmul.1]
    have hvy_pos : 0 < y₁ - y := sub_pos.mpr hy_lt1
    rw [eq_div_iff hvy_pos.ne'] at hslope
    have hsinh_bd := (real_hyperbolic_trig_taylor_bounds hx0.le hx1).2.2.1
    have hsinh_div : Real.sinh x / x - 1 ≤ 5 * x ^ 2 := by
      rw [div_sub_one hx0.ne', div_le_iff₀ hx0]
      linarith [(abs_le.mp hsinh_bd).2]
    have hsin_le1 : Real.sin y ≤ 1 := Real.sin_le_one y
    have hsin_nonneg : 0 ≤ Real.sin y := (Real.sin_pos_of_pos_of_lt_pi hy_ioo.1 hy_ioo.2).le
    have hsinh_nonneg : 0 ≤ Real.sinh x / x - 1 := by
      rw [sub_nonneg, le_div_iff₀ hx0, one_mul]
      exact self_le_sinh hx0.le
    calc y₁ - y = ((c / 2) * (y₁ - y)) / (c / 2) := by field_simp [hc.ne']
      _ ≤ ((1 + ρ * Real.cos η) * (y₁ - y)) / (c / 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc2_le hvy_pos.le) (by positivity)
      _ = (ρ * (Real.sinh x / x - 1) * Real.sin y) / (c / 2) := by rw [hslope, hq_eq]
      _ ≤ (ρ * (5 * x ^ 2) * 1) / (c / 2) := by gcongr
      _ = (10 * ρ / c) * x ^ 2 := by field_simp [hc.ne']; ring
  have htau_div_xsq : Tendsto (fun τ ↦ τ / steepestDescentX ρ τ ^ 2) (𝓝[>] 0) (𝓝 (c / 2)) := by
    set r : ℝ → ℝ := fun t ↦ Real.pi * t - t ^ 2 / 2 + ρ * Real.cos t
    have hr_diff : ∀ t : ℝ, HasDerivAt r (Real.pi - t - ρ * Real.sin t) t := fun t ↦ by
      convert ((hasDerivAt_id' t).const_mul Real.pi).sub ((hasDerivAt_pow 2 t).div_const 2) |>.add
        ((Real.hasDerivAt_cos t).const_mul ρ) using 1
      ring
    have hr'y₁ : Real.pi - y₁ - ρ * Real.sin y₁ = 0 := by linarith [saddleY1_spec hρ]
    set M := (1 + ρ) * (10 * ρ / c) ^ 2
    have hr_bound : ∀ᶠ τ in 𝓝[>] 0,
        |r (steepestDescentY ρ (steepestDescentX ρ τ)) - r y₁| ≤
          M * steepestDescentX ρ τ ^ 4 := by
      filter_upwards [eventually_mem_nhdsWithin, hy_lt, hv_bound, hx_pos] with τ _ hy_lt1 hv _
      set x := steepestDescentX ρ τ
      set y := steepestDescentY ρ x
      obtain ⟨η₂, hη₂, hslope1⟩ := exists_hasDerivAt_eq_slope r
        (fun t ↦ Real.pi - t - ρ * Real.sin t) hy_lt1 (by fun_prop) (fun t _ ↦ hr_diff t)
      obtain ⟨η₃, hη₃, hslope2⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ Real.pi - t - ρ * Real.sin t) (fun t ↦ -1 - ρ * Real.cos t) hη₂.2 (by fun_prop)
        (fun t _ ↦ by
          convert ((hasDerivAt_const t Real.pi).sub (hasDerivAt_id' t)).sub
            ((Real.hasDerivAt_sin t).const_mul ρ) using 1
          ring)
      rw [eq_div_iff (sub_pos.mpr hy_lt1).ne'] at hslope1
      rw [hr'y₁, zero_sub, eq_div_iff (sub_pos.mpr hη₂.2).ne'] at hslope2
      have hr'2_abs : |Real.pi - η₂ - ρ * Real.sin η₂| ≤ (1 + ρ) * (y₁ - y) := by
        have hneg : |Real.pi - η₂ - ρ * Real.sin η₂| = |-(Real.pi - η₂ - ρ * Real.sin η₂)| :=
          (abs_neg _).symm
        rw [hneg, ← hslope2, abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
        · calc |-1 - ρ * Real.cos η₃| ≤ |-1| + |ρ * Real.cos η₃| := abs_sub _ _
            _ ≤ 1 + ρ * 1 := by
                rw [abs_neg, abs_one, abs_mul, abs_of_pos hρ0]
                gcongr
                exact Real.abs_cos_le_one η₃
            _ = 1 + ρ := by ring
        · rw [abs_of_pos (sub_pos.mpr hη₂.2)]
          linarith [hη₂.1]
      have hneg_r : |r y - r y₁| = |r y₁ - r y| := abs_sub_comm _ _
      rw [hneg_r, ← hslope1, abs_mul, abs_of_pos (sub_pos.mpr hy_lt1)]
      calc |Real.pi - η₂ - ρ * Real.sin η₂| * (y₁ - y)
        _ ≤ (1 + ρ) * (y₁ - y) * (y₁ - y) :=
            mul_le_mul_of_nonneg_right hr'2_abs (sub_pos.mpr hy_lt1).le
        _ = (1 + ρ) * (y₁ - y) ^ 2 := by ring
        _ ≤ (1 + ρ) * ((10 * ρ / c) * x ^ 2) ^ 2 := by gcongr
        _ = M * x ^ 4 := by dsimp [M]; ring
    have hr_div_zero : Tendsto (fun τ ↦
        (r (steepestDescentY ρ (steepestDescentX ρ τ)) - r y₁) / steepestDescentX ρ τ ^ 2)
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_div_pow_of_bound
        (fun τ ↦ r (steepestDescentY ρ (steepestDescentX ρ τ)) - r y₁) (steepestDescentX ρ)
        0 M 2 2 two_ne_zero hx_tend hx_pos (by
          filter_upwards [hr_bound] with τ hbd
          simpa only [zero_mul, sub_zero] using hbd)
    have hcosh_ratio : Tendsto (fun τ ↦ (Real.cosh (steepestDescentX ρ τ) - 1) /
        steepestDescentX ρ τ ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) :=
      tendsto_div_pow_of_bound (fun τ ↦ Real.cosh (steepestDescentX ρ τ) - 1)
        (steepestDescentX ρ) (1 / 2) 4 2 2 two_ne_zero hx_tend hx_pos (by
          filter_upwards [hx_pos, hx_le1] with τ hx0 hx1
          simpa [div_eq_mul_inv, mul_comm] using
            (real_hyperbolic_trig_taylor_bounds hx0.le hx1).1)
    have hcomb : Tendsto (fun τ ↦ 1 / 2 + ρ * ((Real.cosh (steepestDescentX ρ τ) - 1) /
        steepestDescentX ρ τ ^ 2) * Real.cos (steepestDescentY ρ (steepestDescentX ρ τ)) +
        (r (steepestDescentY ρ (steepestDescentX ρ τ)) - r y₁) / steepestDescentX ρ τ ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2 + ρ * (1 / 2) * Real.cos y₁ + 0)) :=
      ((tendsto_const_nhds.add ((tendsto_const_nhds.mul hcosh_ratio).mul
        (Real.continuous_cos.continuousAt.tendsto.comp hy_tend))).add hr_div_zero)
    rw [show 1 / 2 + ρ * (1 / 2) * Real.cos y₁ + 0 = c / 2 by dsimp [c]; ring] at hcomb
    refine hcomb.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
    set x := steepestDescentX ρ τ
    set y := steepestDescentY ρ x
    have hx0 : x ≠ 0 := (hxstart ▸ xStart_lt_steepestDescentX' hρ0 hτ).ne'
    have hre_phase := hwPhase_steepestDescentPath_re hρ0 hτ.le
    rw [leadingExponent_of_one_lt hρ] at hre_phase
    have hτ_simp : τ = x ^ 2 / 2 + ρ * (Real.cosh x - 1) * Real.cos y + (r y - r y₁) := by
      dsimp [r, y₁]; linarith
    have hτ_div : τ / x ^ 2 = 1 / 2 + ρ * ((Real.cosh x - 1) / x ^ 2) * Real.cos y +
        (r y - r y₁) / x ^ 2 := by
      rw [hτ_simp]; field_simp [hx0]
    exact hτ_div.symm
  have hsqrt_ratio : Tendsto (fun τ ↦ Real.sqrt τ / steepestDescentX ρ τ) (𝓝[>] 0)
      (𝓝 (Real.sqrt (c / 2))) := by
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp htau_div_xsq
    refine hsq.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hx_pos] with τ hτ hx0
    change Real.sqrt (τ / steepestDescentX ρ τ ^ 2) = Real.sqrt τ / steepestDescentX ρ τ
    rw [Real.sqrt_div hτ.le, Real.sqrt_sq hx0.le]
  have hsinh_lin : Tendsto (fun τ ↦ Real.sinh (steepestDescentX ρ τ) / steepestDescentX ρ τ)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_div_pow_of_bound (fun τ ↦ Real.sinh (steepestDescentX ρ τ))
      (steepestDescentX ρ) 1 5 1 2 two_ne_zero hx_tend hx_pos (by
        filter_upwards [hx_pos, hx_le1] with τ hx0 hx1
        simpa using (real_hyperbolic_trig_taylor_bounds hx0.le hx1).2.2.1)
  have hwre_ratio : Tendsto (fun τ ↦
      (deriv (hwPhase ρ) (steepestDescentPath ρ τ)).re / steepestDescentX ρ τ) (𝓝[>] 0) (𝓝 c) := by
    have hlim : Tendsto
        (fun τ ↦ 1 + ρ * (Real.sinh (steepestDescentX ρ τ) / steepestDescentX ρ τ) *
          Real.cos (steepestDescentY ρ (steepestDescentX ρ τ))) (𝓝[>] 0)
        (𝓝 (1 + ρ * 1 * Real.cos y₁)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul hsinh_lin).mul
        (Real.continuous_cos.continuousAt.tendsto.comp hy_tend))
    rw [show 1 + ρ * 1 * Real.cos y₁ = c by dsimp [c]; ring] at hlim
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
    dsimp only
    have hx0 : steepestDescentX ρ τ ≠ 0 := (hxstart ▸ xStart_lt_steepestDescentX' hρ0 hτ).ne'
    set x := steepestDescentX ρ τ
    set y := steepestDescentY ρ x
    rw [deriv_hwPhase_steepestDescentPath_eq hρ0 hτ.le]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
    field_simp [hx0]
    ring
  have hwim_ratio : Tendsto (fun τ ↦
      (deriv (hwPhase ρ) (steepestDescentPath ρ τ)).im / steepestDescentX ρ τ) (𝓝[>] 0) (𝓝 0) := by
    set K := (1 + ρ) * (10 * ρ / c) + 5 * ρ
    have hbd : ∀ᶠ τ in 𝓝[>] 0,
        |(deriv (hwPhase ρ) (steepestDescentPath ρ τ)).im - 0 * steepestDescentX ρ τ ^ 1| ≤
          K * steepestDescentX ρ τ ^ (1 + 1) := by
      filter_upwards [eventually_mem_nhdsWithin, hy_lt, hv_bound, hx_pos, hx_le1]
        with τ hτ hy_lt1 hv hx0 hx1
      set x := steepestDescentX ρ τ
      set y := steepestDescentY ρ x
      have hy_ioo : y ∈ Set.Ioo 0 Real.pi :=
        steepestDescentY_mem_Ioo hρ0 (xStart_lt_steepestDescentX' hρ0 hτ)
      have hsub_y : |y + ρ * Real.sin y - Real.pi| ≤ (1 + ρ) * (y₁ - y) := by
        have h1 : y + ρ * Real.sin y - Real.pi = (y - y₁) + ρ * (Real.sin y - Real.sin y₁) := by
          linarith [saddleY1_spec hρ]
        have hsin_diff : |Real.sin y - Real.sin y₁| ≤ y₁ - y := by
          linarith [Real.abs_sin_sub_sin_le y y₁, abs_of_neg (sub_neg.mpr hy_lt1)]
        rw [h1]
        calc |(y - y₁) + ρ * (Real.sin y - Real.sin y₁)|
          _ ≤ |y - y₁| + |ρ * (Real.sin y - Real.sin y₁)| := abs_add_le _ _
          _ ≤ (y₁ - y) + ρ * (y₁ - y) := by
              rw [abs_of_neg (sub_neg.mpr hy_lt1), abs_mul, abs_of_pos hρ0]
              nlinarith
          _ = (1 + ρ) * (y₁ - y) := by ring
      have hcosh_x : Real.cosh x - 1 ≤ 5 * x ^ 2 := by
        have hbd := (real_hyperbolic_trig_taylor_bounds hx0.le hx1).1
        have hx42 : x ^ 4 ≤ x ^ 2 := pow_le_pow_of_le_one hx0.le hx1 (by decide : 2 ≤ 4)
        linarith [(abs_le.mp hbd).2, sq_nonneg x]
      have hcosh_nn : 0 ≤ Real.cosh x - 1 := sub_nonneg.mpr (Real.one_le_cosh x)
      have hsin_nn : 0 ≤ Real.sin y := (Real.sin_pos_of_pos_of_lt_pi hy_ioo.1 hy_ioo.2).le
      have hsin_le : Real.sin y ≤ 1 := Real.sin_le_one y
      rw [deriv_hwPhase_steepestDescentPath_eq hρ0 hτ.le]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      have him_eq : y + ρ * Real.cosh x * Real.sin y - Real.pi =
          (y + ρ * Real.sin y - Real.pi) + ρ * (Real.cosh x - 1) * Real.sin y := by ring
      rw [him_eq, sub_zero, pow_two, abs_le]
      have h1 : -(1 + ρ) * (10 * ρ / c) * x ^ 2 ≤ y + ρ * Real.sin y - Real.pi := by
        nlinarith [(abs_le.mp hsub_y).1]
      have h2 : y + ρ * Real.sin y - Real.pi ≤ (1 + ρ) * (10 * ρ / c) * x ^ 2 := by
        nlinarith [(abs_le.mp hsub_y).2]
      have h3 : 0 ≤ ρ * (Real.cosh x - 1) * Real.sin y := by positivity
      have h4a : ρ * (Real.cosh x - 1) ≤ 5 * ρ * x ^ 2 := by nlinarith
      have h4 : ρ * (Real.cosh x - 1) * Real.sin y ≤ 5 * ρ * x ^ 2 :=
        ((mul_le_mul_of_nonneg_left hsin_le (mul_nonneg hρ0.le hcosh_nn)).trans_eq
          (mul_one _)).trans h4a
      have hK : K * (x * x) = (1 + ρ) * (10 * ρ / c) * x ^ 2 + 5 * ρ * x ^ 2 := by
        dsimp [K]; ring
      rw [hK]
      constructor <;> linarith
    simpa using tendsto_div_pow_of_bound
      (fun τ ↦ (deriv (hwPhase ρ) (steepestDescentPath ρ τ)).im) (steepestDescentX ρ)
      0 K 1 1 one_ne_zero hx_tend hx_pos hbd
  have hw_div_x : Tendsto (fun τ ↦ deriv (hwPhase ρ) (steepestDescentPath ρ τ) /
      (steepestDescentX ρ τ : ℂ)) (𝓝[>] 0) (𝓝 (c : ℂ)) := by
    simpa using tendsto_complex_of_re_im_div hwre_ratio hwim_ratio
      (hx_pos.mono fun _ h ↦ h.ne')
  have hsinh_tend : Tendsto (fun τ ↦ Complex.sinh (steepestDescentPath ρ τ))
      (𝓝[>] 0) (𝓝 (Complex.I * (Real.sin y₁ : ℂ))) := by
    have hsp_sinh : Complex.sinh (Complex.I * (y₁ : ℂ)) = Complex.I * (Real.sin y₁ : ℂ) := by
      rw [mul_comm Complex.I (y₁ : ℂ), Complex.sinh_mul_I, Complex.ofReal_sin, mul_comm]
    rw [← hsp_sinh]
    refine Complex.continuous_sinh.continuousAt.tendsto.comp ?_
    have hpath := (Complex.continuous_ofReal.continuousAt.tendsto.comp hx_tend).add
      ((tendsto_const_nhds (x := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hy_tend))
    rw [Complex.ofReal_zero, zero_add] at hpath
    refine hpath.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
    exact (steepestDescentPath_eq hρ0 hτ.le).symm
  have hlim := (hsinh_tend.div hw_div_x (Complex.ofReal_ne_zero.mpr hc.ne')).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt_ratio)
  have hlim_eq : (Complex.I * (Real.sin y₁ : ℂ)) / (c : ℂ) * ((Real.sqrt (c / 2) : ℝ) : ℂ) =
      Complex.I * ((leadingCoeff ρ : ℝ) : ℂ) := by
    rw [leadingCoeff_of_one_lt hρ]
    have hreal : Real.sin y₁ / c * Real.sqrt (c / 2) =
        Real.sin y₁ / Real.sqrt (2 * (ρ * Real.cos y₁ + 1)) := by
      calc Real.sin y₁ / c * Real.sqrt (c / 2)
        _ = Real.sin y₁ * (Real.sqrt (c / 2) / c) := by ring
        _ = Real.sin y₁ * (1 / Real.sqrt (2 * c)) := by rw [sqrt_half_div_eq hc]
        _ = Real.sin y₁ / Real.sqrt (2 * (ρ * Real.cos y₁ + 1)) := by
            dsimp [c]; rw [add_comm 1 (ρ * Real.cos y₁), mul_one_div]
    rw [← hreal]
    push_cast
    ring
  rw [hlim_eq] at hlim
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦ ?_)
  simp only [Pi.div_apply, Function.comp_apply]
  have hx0 : (steepestDescentX ρ τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (hxstart ▸ xStart_lt_steepestDescentX' hρ0 hτ).ne'
  rw [hwRationalIntegrand_eq_sinh_div_deriv]
  push_cast
  field_simp [hx0]

/-- Complex right-hand limit `g(ξ(τ), ρ) * √τ → i * leadingCoeff ρ` as `τ → 0⁺` for `ρ > 0`. -/
theorem tendsto_hwRationalIntegrand_mul_sqrt_zero_right
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun τ : ℝ ↦ hwRationalIntegrand ρ (steepestDescentPath ρ τ) * (Real.sqrt τ : ℂ))
      (𝓝[>] 0) (𝓝 (Complex.I * ((leadingCoeff ρ : ℝ) : ℂ))) := by
  rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
  · exact tendsto_hwRationalIntegrand_mul_sqrt_zero_right_lt_one hρ hlt
  · exact tendsto_hwRationalIntegrand_mul_sqrt_zero_right_one
  · exact tendsto_hwRationalIntegrand_mul_sqrt_zero_right_one_lt hgt

/-- Right-hand limit `Im g(ξ(τ), ρ) * √τ → leadingCoeff ρ` as `τ → 0⁺` for `ρ > 0`. -/
theorem tendsto_im_hwRationalIntegrand_mul_sqrt_zero_right
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun τ : ℝ ↦ (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im * Real.sqrt τ)
      (𝓝[>] 0) (𝓝 (leadingCoeff ρ)) := by
  have him_eq : (Complex.I * ((leadingCoeff ρ : ℝ) : ℂ)).im = leadingCoeff ρ := by simp
  have him_lim : Tendsto
      (fun τ : ℝ ↦ (hwRationalIntegrand ρ (steepestDescentPath ρ τ) * (Real.sqrt τ : ℂ)).im)
      (𝓝[>] 0) (𝓝 (leadingCoeff ρ)) :=
    him_eq ▸ Complex.continuous_im.continuousAt.tendsto.comp
      (tendsto_hwRationalIntegrand_mul_sqrt_zero_right hρ)
  refine him_lim.congr fun τ ↦ ?_
  simp

private lemma norm_sinh_ofReal_add_I_mul_ofReal_ge {x y : ℝ} (_hx : 0 ≤ x) :
    Real.sinh x ≤ ‖Complex.sinh ((x : ℂ) + Complex.I * (y : ℂ))‖ := by
  rw [complex_sinh_eq]
  have hnorm1 : ‖Complex.exp ((x : ℂ) + Complex.I * (y : ℂ))‖ = Real.exp x := by
    rw [Complex.exp_add, norm_mul, Complex.norm_exp_ofReal, mul_comm Complex.I (y : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm2 : ‖Complex.exp (-((x : ℂ) + Complex.I * (y : ℂ)))‖ = Real.exp (-x) := by
    rw [show -((x : ℂ) + Complex.I * (y : ℂ)) = ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_add, norm_mul, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [norm_div, Complex.norm_ofNat, Real.sinh_eq]
  have hsub : Real.exp x - Real.exp (-x) ≤
      ‖Complex.exp ((x : ℂ) + Complex.I * (y : ℂ)) -
        Complex.exp (-((x : ℂ) + Complex.I * (y : ℂ)))‖ := by
    calc Real.exp x - Real.exp (-x)
      _ = ‖Complex.exp ((x : ℂ) + Complex.I * (y : ℂ))‖ -
            ‖Complex.exp (-((x : ℂ) + Complex.I * (y : ℂ)))‖ := by rw [hnorm1, hnorm2]
      _ ≤ ‖Complex.exp ((x : ℂ) + Complex.I * (y : ℂ)) -
            Complex.exp (-((x : ℂ) + Complex.I * (y : ℂ)))‖ := norm_sub_norm_le _ _
  linarith

private lemma exp_div_four_le_sinh {x : ℝ} (_hx : 1 ≤ x) :
    Real.exp x / 4 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have hexp_ge : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hexp_neg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma sq_div_two_le_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at h
  linarith

/-- Large-`τ` limit `Im g(ξ(τ), ρ) * √τ → 0` as `τ → ∞` for `ρ > 0`. -/
theorem tendsto_im_hwRationalIntegrand_mul_sqrt_atTop {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun τ : ℝ ↦ (hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im * Real.sqrt τ)
      atTop (𝓝 0) := by
  set C₀ := Real.sqrt (|leadingExponent ρ| + 1 + ρ + Real.pi ^ 2)
  set K := (8 * C₀ / ρ ^ 2) * 8
  have hlim : Tendsto (fun x : ℝ ↦ K * ((x + 2 * Real.pi) / x ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 / x + 2 * Real.pi / x ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    simpa using tendsto_const_nhds.mul
      (h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by field_simp [hx.ne']))
  have hx_lim := hlim.comp (tendsto_steepestDescentX_atTop hρ)
  have hbound : ∀ᶠ τ in atTop,
      |(hwRationalIntegrand ρ (steepestDescentPath ρ τ)).im * Real.sqrt τ| ≤
        K * ((steepestDescentX ρ τ + 2 * Real.pi) / steepestDescentX ρ τ ^ 2) := by
    have hx_ge1 : ∀ᶠ τ in atTop, 1 ≤ steepestDescentX ρ τ :=
      (tendsto_steepestDescentX_atTop hρ).eventually (eventually_ge_atTop 1)
    have hsmall_z : ∀ᶠ τ in atTop,
        steepestDescentX ρ τ + 2 * Real.pi ≤ ρ * Real.exp (steepestDescentX ρ τ) / 8 := by
      have hexp_decay :
          Tendsto (fun x : ℝ ↦ (x + 2 * Real.pi) * Real.exp (-x)) atTop (𝓝 0) := by
        have hq : Tendsto (fun x : ℝ ↦ (x + 2 * Real.pi) * (2 / x ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ ↦ 2 / x + 4 * Real.pi / x ^ 2) atTop (𝓝 (0 + 0)) :=
            (tendsto_const_nhds.div_atTop tendsto_id).add
              (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
          rw [add_zero] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          field_simp [hx.ne']; ring
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq
          ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by positivity) ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hexp2 : x ^ 2 / 2 ≤ Real.exp x := sq_div_two_le_exp (by linarith)
        have hexp_neg : Real.exp (-x) ≤ 2 / x ^ 2 := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
          linarith
        gcongr
      have hrho8 : ∀ᶠ τ in atTop,
          (steepestDescentX ρ τ + 2 * Real.pi) * Real.exp (-steepestDescentX ρ τ) ≤ ρ / 8 :=
        (hexp_decay.comp (tendsto_steepestDescentX_atTop hρ)).eventually
          (eventually_le_nhds (div_pos hρ (by norm_num)))
      filter_upwards [hrho8] with τ hτ
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)] at hτ
      linarith
    filter_upwards [eventually_gt_atTop (0 : ℝ), hx_ge1, hsmall_z] with τ hτ hx1 hz_le
    set x := steepestDescentX ρ τ
    have hx_lt : xStart ρ < x := xStart_lt_steepestDescentX' hρ hτ
    set y := steepestDescentY ρ x
    have hy : y ∈ Set.Ioo 0 Real.pi := steepestDescentY_mem_Ioo hρ hx_lt
    set ξ := steepestDescentPath ρ τ
    have hξ_eq : ξ = (x : ℂ) + Complex.I * (y : ℂ) := steepestDescentPath_eq hρ hτ.le
    have hsinh_lb : Real.exp x / 4 ≤ ‖Complex.sinh ξ‖ := by
      rw [hξ_eq]
      exact (exp_div_four_le_sinh hx1).trans (norm_sinh_ofReal_add_I_mul_ofReal_ge (by linarith))
    set Z : ℂ := ξ - Complex.I * Real.pi
    have hZ_norm : ‖Z‖ ≤ x + 2 * Real.pi := by
      have hZ_eq : Z = (x : ℂ) + Complex.I * ((y - Real.pi : ℝ) : ℂ) := by
        rw [show Z = ξ - Complex.I * Real.pi from rfl, hξ_eq]; push_cast; ring
      rw [hZ_eq]
      calc ‖(x : ℂ) + Complex.I * ((y - Real.pi : ℝ) : ℂ)‖
        _ ≤ ‖(x : ℂ)‖ + ‖Complex.I * ((y - Real.pi : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = x + |y - Real.pi| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith)]
        _ ≤ x + 2 * Real.pi := by
            have habs : |y - Real.pi| ≤ Real.pi := by
              rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
            linarith [Real.pi_pos]
    have hden_lb : ρ * Real.exp x / 8 ≤ ‖(ρ : ℂ) * Complex.sinh ξ + Z‖ := by
      have htri := norm_sub_norm_le ((ρ : ℂ) * Complex.sinh ξ) (-Z)
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ] at htri
      nlinarith
    have hden_pos : 0 < ‖(ρ : ℂ) * Complex.sinh ξ + Z‖ :=
      lt_of_lt_of_le (by positivity) hden_lb
    have hden_ne : (ρ : ℂ) * Complex.sinh ξ + Z ≠ 0 := norm_ne_zero_iff.mp hden_pos.ne'
    have hdiff_eq : hwRationalIntegrand ρ ξ - (1 / (ρ : ℂ)) =
        -Z / ((ρ : ℂ) * ((ρ : ℂ) * Complex.sinh ξ + Z)) := by
      rw [hwRationalIntegrand_def]
      have hden_rw : ξ + (ρ : ℂ) * Complex.sinh ξ - Complex.I * Real.pi =
          (ρ : ℂ) * Complex.sinh ξ + Z := by dsimp [Z]; ring
      rw [hden_rw]
      have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
      rw [div_sub_div _ _ hden_ne hρC]
      ring
    have him_eq :
        (hwRationalIntegrand ρ ξ).im = (hwRationalIntegrand ρ ξ - (1 / (ρ : ℂ))).im := by
      have him0 : (1 / (ρ : ℂ)).im = 0 := by
        rw [show (1 / (ρ : ℂ)) = ((1 / ρ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]
      rw [Complex.sub_im, him0, sub_zero]
    have him_le : |(hwRationalIntegrand ρ ξ).im| ≤
        (8 / ρ ^ 2) * (x + 2 * Real.pi) * Real.exp (-x) := by
      rw [him_eq]
      calc |(hwRationalIntegrand ρ ξ - (1 / (ρ : ℂ))).im|
        _ ≤ ‖hwRationalIntegrand ρ ξ - (1 / (ρ : ℂ))‖ := Complex.abs_im_le_norm _
        _ = ‖Z‖ / (ρ * ‖(ρ : ℂ) * Complex.sinh ξ + Z‖) := by
            rw [hdiff_eq, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hρ]
        _ ≤ (x + 2 * Real.pi) / (ρ * (ρ * Real.exp x / 8)) := by
            gcongr
        _ = (8 / ρ ^ 2) * (x + 2 * Real.pi) * Real.exp (-x) := by
            rw [Real.exp_neg]; field_simp [hρ.ne']
    have htau_le : τ ≤ C₀ ^ 2 * Real.exp x := by
      have hre_phase := hwPhase_steepestDescentPath_re hρ hτ.le
      have hx2_exp : x ^ 2 / 2 ≤ Real.exp x := sq_div_two_le_exp (by linarith)
      have hexp_ge1 : 1 ≤ Real.exp x := Real.one_le_exp (by linarith)
      have hcosh_exp : Real.cosh x ≤ Real.exp x := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0)]
      have hcos_le : ρ * Real.cosh x * Real.cos y ≤ ρ * Real.exp x :=
        ((mul_le_mul_of_nonneg_left (Real.cos_le_one y)
          (mul_nonneg hρ.le (Real.cosh_pos x).le)).trans_eq (mul_one _)).trans
          (mul_le_mul_of_nonneg_left hcosh_exp hρ.le)
      have hpiy_le : Real.pi * y ≤ Real.pi ^ 2 := by nlinarith [Real.pi_pos, hy.2]
      have hysq_nn : 0 ≤ y ^ 2 / 2 := by positivity
      rw [Real.sq_sqrt (by positivity)]
      calc τ = x ^ 2 / 2 - y ^ 2 / 2 + ρ * Real.cosh x * Real.cos y + Real.pi * y -
              leadingExponent ρ := by linarith
        _ ≤ Real.exp x - 0 + ρ * Real.exp x + Real.pi ^ 2 + |leadingExponent ρ| := by
            linarith [neg_abs_le (leadingExponent ρ)]
        _ ≤ (|leadingExponent ρ| + 1 + ρ + Real.pi ^ 2) * Real.exp x := by
            nlinarith [Real.pi_pos, abs_nonneg (leadingExponent ρ)]
    have hsqrt_le : Real.sqrt τ ≤ C₀ * Real.exp (x / 2) := by
      calc Real.sqrt τ ≤ Real.sqrt (C₀ ^ 2 * Real.exp x) := Real.sqrt_le_sqrt htau_le
        _ = C₀ * Real.exp (x / 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _), ← Real.exp_half x]
    have hexp_half_sq : x ^ 2 / 8 ≤ Real.exp (x / 2) := by
      linarith [sq_div_two_le_exp (by linarith : 0 ≤ x / 2)]
    have hexp_neg_half : Real.exp (-x / 2) ≤ 8 / x ^ 2 := by
      rw [show -x / 2 = -(x / 2) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hexp_split : Real.exp (-x) = Real.exp (-x / 2) * Real.exp (-x / 2) := by
      rw [← Real.exp_add]; ring_nf
    have hexp_prod : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
      rw [← Real.exp_add, show -x / 2 + x / 2 = 0 by ring, Real.exp_zero]
    calc |(hwRationalIntegrand ρ ξ).im| * Real.sqrt τ
      _ ≤ ((8 / ρ ^ 2) * (x + 2 * Real.pi) * Real.exp (-x)) * (C₀ * Real.exp (x / 2)) :=
          mul_le_mul him_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = (8 * C₀ / ρ ^ 2) * (x + 2 * Real.pi) * Real.exp (-x / 2) := by
          rw [hexp_split, show (8 / ρ ^ 2) * (x + 2 * Real.pi) *
            (Real.exp (-x / 2) * Real.exp (-x / 2)) * (C₀ * Real.exp (x / 2)) =
            (8 * C₀ / ρ ^ 2) * (x + 2 * Real.pi) * Real.exp (-x / 2) *
            (Real.exp (-x / 2) * Real.exp (x / 2)) by ring, hexp_prod, mul_one]
      _ ≤ (8 * C₀ / ρ ^ 2) * (x + 2 * Real.pi) * (8 / x ^ 2) := by gcongr
      _ = K * ((x + 2 * Real.pi) / x ^ 2) := by dsimp [K]; ring
  have hx_lim_neg : Tendsto (fun τ ↦ -(K * ((steepestDescentX ρ τ + 2 * Real.pi) /
      steepestDescentX ρ τ ^ 2))) atTop (𝓝 0) := by simpa using hx_lim.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hx_lim_neg hx_lim ?_ ?_
  · filter_upwards [hbound] with τ hbd; exact (abs_le.mp hbd).1
  · filter_upwards [hbound] with τ hbd; exact (abs_le.mp hbd).2

end

end Papers.arxiv_2504_04992
