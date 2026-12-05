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

public import Papers.arxiv_2504_04992.ErrorBounds

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Large-`τ` Asymptotics of `δ(τ, 1)` at `ρ = 1`

This module analyzes the large-`τ` (`τ → +∞`) behavior of the steepest-descent contour
`ξ(τ) = i π + ζ(τ)` and integrand deviation `δ(τ, 1)` at `ρ = 1`.

## Main declarations

- `steepestDescentX_one_sub_log_isBigO`:
  `steepestDescentX 1 τ - Real.log (2 * τ) =O[atTop] fun τ ↦ Real.log (2 * τ) ^ 2 / τ`
- `steepestDescentY_one_isBigO`:
  `steepestDescentY 1 (steepestDescentX 1 τ) =O[atTop] fun τ ↦ Real.log (2 * τ) / τ`
- `im_hwRationalIntegrand_one_largeTau`:
  `Im g(ξ(τ), 1) = π / τ + (3 π / 2) * (log^2(2 τ) / τ^2) + O(log(2 τ) / τ^2)`
- `delta_one_largeTau`:
  `δ(τ, 1) = -1 + π √(2 / (3 τ)) + (√6 π / 2) * (log^2(2 τ) / τ^{3/2}) + O(log(2 τ) / τ^{3/2})`
- `delta_one_largeTau_logSq`:
  `δ(τ, 1) = -1 + π √(2 / (3 τ)) + O(log^2(2 τ) / τ^{3/2})`
- `not_isBigO_delta_one_sub_log`: counterexample showing that the `O(τ^{-3/2} log(2 τ))`
  remainder stated in Proposition 3 does not hold due to the missing
  `(√6 π / 2) * log^2(2 τ) / τ^{3/2}` term
- `not_exists_saddleY1_of_le_one`: counterexample showing that `y₁ + ρ sin y₁ = π` has no
  solution `y₁ ∈ (0, π)` when `0 < ρ ≤ 1` (confirming that the third branch in `\eqref{g0}`
  applies to `ρ > 1` rather than `ρ > 0`)

## Source correspondence

Formalizes Proposition 3 and the large-`τ` asymptotic inversion of Section 3.1
in Dan Pirjol, *Error bound for the asymptotic expansion of the Hartman-Watson integral*
(`arXiv:2504.04992`).

## Formalization Notes

1. In Proposition 3, the large-`τ` expansion of `δ(τ, 1)` is stated as
   `-1 + π √(2 / (3 τ)) + O(τ^{-3/2} log(2 τ))`. Because
   `ζ(τ) = log(2 τ) - i π + O(log^2(2 τ) / τ)`, expanding `g(ζ, 1) = sinh ζ / (sinh ζ - ζ)`
   produces a non-vanishing imaginary part `(3 π / 2) * log^2(2 τ) / τ^2` from `-ζ^3 / (2 τ^2)`,
   contributing `(√6 π / 2) * log^2(2 τ) / τ^{3/2}` to `δ(τ, 1)`. Both the sharp three-term
   expansion (`delta_one_largeTau`) and the formal refutation of the `O(τ^{-3/2} log(2 τ))`
   remainder (`not_isBigO_delta_one_sub_log`) are proved below.
2. In the piecewise definition of `g₀(ρ)` in Section 2, the third branch is printed with condition
   `ρ > 0` instead of `ρ > 1`; `not_exists_saddleY1_of_le_one` confirms that `y₁ + ρ sin y₁ = π`
   has no solution in `(0, π)` for `0 < ρ ≤ 1`.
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

private lemma cosh_ofReal_sub_I_mul_ofReal_re (x v : ℝ) :
    (Complex.cosh ((x : ℂ) - Complex.I * (v : ℂ))).re = Real.cosh x * Real.cos v := by
  have hneg : -(Complex.I * (v : ℂ)) = ((-v : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [sub_eq_add_neg, Complex.cosh_add, hneg, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_self, sub_zero, add_zero]

private lemma steepestDescentX_one_pos {τ : ℝ} (hτ : 0 < τ) :
    0 < steepestDescentX 1 τ := by
  have hq := steepestDescentPath_quadrant zero_lt_one hτ
  rw [steepestDescentPath_re zero_lt_one hτ.le] at hq
  exact hq.1

private lemma steepestDescentY_one_mem_Ioo {τ : ℝ} (hτ : 0 < τ) :
    steepestDescentY 1 (steepestDescentX 1 τ) ∈ Set.Ioo 0 Real.pi := by
  have hq := steepestDescentPath_quadrant zero_lt_one hτ
  rw [steepestDescentPath_im zero_lt_one hτ.le] at hq
  exact hq.2

private lemma steepestDescentPath_one_sub_eq_coords {τ : ℝ} (hτ : 0 < τ) :
    steepestDescentPath 1 τ - Complex.I * Real.pi =
      (steepestDescentX 1 τ : ℂ) -
        Complex.I * ((Real.pi - steepestDescentY 1 (steepestDescentX 1 τ) : ℝ) : ℂ) := by
  have hre : (steepestDescentPath 1 τ).re = steepestDescentX 1 τ :=
    steepestDescentPath_re zero_lt_one hτ.le
  have him : (steepestDescentPath 1 τ).im = steepestDescentY 1 (steepestDescentX 1 τ) :=
    steepestDescentPath_im zero_lt_one hτ.le
  have hpath : steepestDescentPath 1 τ =
      ((steepestDescentPath 1 τ).re : ℂ) + Complex.I * ((steepestDescentPath 1 τ).im : ℂ) := by
    simpa [mul_comm] using (Complex.re_add_im (steepestDescentPath 1 τ)).symm
  rw [hpath, hre, him]
  push_cast
  ring

private lemma real_phase_eq_of_one {τ : ℝ} (hτ : 0 < τ) :
    Real.cosh (steepestDescentX 1 τ) *
        (-Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ))) =
      τ - steepestDescentX 1 τ ^ 2 / 2 +
        (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) ^ 2 / 2 - 1 := by
  set x := steepestDescentX 1 τ
  set v := Real.pi - steepestDescentY 1 x
  have heq := steepestDescentPath_one_sub_eq hτ.le
  rw [steepestDescentPath_one_sub_eq_coords hτ] at heq
  have hre := congrArg Complex.re heq
  rw [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.one_re,
    cosh_ofReal_sub_I_mul_ofReal_re] at hre
  have hsq : (((x : ℂ) - Complex.I * (v : ℂ)) ^ 2 / 2).re = x ^ 2 / 2 - v ^ 2 / 2 := by
    have hid : ((x : ℂ) - Complex.I * (v : ℂ)) ^ 2 / 2 =
        ((x ^ 2 / 2 - v ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((x * v : ℝ) : ℂ) := by
      push_cast
      linear_combination (v : ℂ) ^ 2 / 2 * Complex.I_sq
    rw [hid, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hsq] at hre
  linarith

private lemma imag_phase_eq_of_one {τ : ℝ} (hτ : 0 < τ) :
    Real.sinh (steepestDescentX 1 τ) *
        Real.sin (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) =
      steepestDescentX 1 τ * (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) := by
  have hxstart : xStart 1 = 0 := by rw [xStart_def, ite_eq_right (lt_irrefl 1)]
  have hx_lt : xStart 1 < steepestDescentX 1 τ := hxstart ▸ steepestDescentX_one_pos hτ
  have hspec := steepestDescentY_spec zero_lt_one hx_lt
  set x := steepestDescentX 1 τ
  set y := steepestDescentY 1 x
  have hy : y ∈ Set.Ioo 0 Real.pi := steepestDescentY_one_mem_Ioo hτ
  have hx0 : 0 < x := steepestDescentX_one_pos hτ
  have hpiy : Real.pi - y ≠ 0 := (sub_pos.mpr hy.2).ne'
  have hsinh0 : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx0).ne'
  rw [one_mul] at hspec
  rw [div_eq_div_iff hpiy hsinh0] at hspec
  rw [Real.sin_pi_sub]
  linarith

private lemma tendsto_y_one_atTop :
    Tendsto (fun τ : ℝ ↦ steepestDescentY 1 (steepestDescentX 1 τ)) atTop (𝓝 0) :=
  (tendsto_steepestDescentY_atTop zero_lt_one).comp (tendsto_steepestDescentX_atTop zero_lt_one)

private lemma tendsto_v_one_atTop :
    Tendsto (fun τ : ℝ ↦ Real.pi - steepestDescentY 1 (steepestDescentX 1 τ))
      atTop (𝓝 Real.pi) := by
  simpa using (tendsto_const_nhds (x := Real.pi)).sub tendsto_y_one_atTop

private lemma tendsto_pow_log_div_id_atTop (n : ℕ) :
    Tendsto (fun u : ℝ ↦ Real.log u ^ n / u) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero

private lemma tendsto_pow_log_two_mul_div_id_atTop (n : ℕ) :
    Tendsto (fun τ : ℝ ↦ Real.log (2 * τ) ^ n / τ) atTop (𝓝 0) := by
  have hcomp :=
    ((tendsto_pow_log_div_id_atTop n).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul 2
  rw [mul_zero] at hcomp
  refine hcomp.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_)
  dsimp [Function.comp_apply]
  field_simp [hτ.ne']

private lemma x_le_log_five_tau_eventually :
    ∀ᶠ τ : ℝ in atTop, steepestDescentX 1 τ ≤ Real.log (5 * τ) := by
  have hx_ge0 : ∀ᶠ τ : ℝ in atTop, 0 ≤ steepestDescentX 1 τ :=
    (tendsto_steepestDescentX_atTop zero_lt_one).eventually (eventually_ge_atTop 0)
  have hcos_ge : ∀ᶠ τ : ℝ in atTop,
      (1 / 2 : ℝ) ≤ -Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) := by
    have hlim : Tendsto
        (fun τ : ℝ ↦ -Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)))
        atTop (𝓝 1) := by
      simpa using (Real.continuous_cos.continuousAt.tendsto.comp tendsto_v_one_atTop).neg
    exact hlim.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hpi_le : ∀ᶠ τ : ℝ in atTop, 2 * Real.pi ^ 2 ≤ τ :=
    eventually_ge_atTop (2 * Real.pi ^ 2)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hx_ge0, hcos_ge, hpi_le]
    with τ hτ _hx0 hcos htau_pi
  set x := steepestDescentX 1 τ
  set v := Real.pi - steepestDescentY 1 x
  have hy : steepestDescentY 1 x ∈ Set.Ioo 0 Real.pi := steepestDescentY_one_mem_Ioo hτ
  have hv_mem : v ∈ Set.Ioo 0 Real.pi := ⟨sub_pos.mpr hy.2, sub_lt_self _ hy.1⟩
  have hv_sq : v ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ hv_mem.1.le hv_mem.2.le 2
  have hcosh_ge : Real.exp x / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  have hprod : Real.exp x / 4 ≤ Real.cosh x * (-Real.cos v) := by
    calc Real.exp x / 4 = (Real.exp x / 2) * (1 / 2) := by ring
      _ ≤ Real.cosh x * (-Real.cos v) := mul_le_mul hcosh_ge hcos (by norm_num) (by positivity)
  have hreal := real_phase_eq_of_one hτ
  have hx_sq_nn : 0 ≤ x ^ 2 / 2 := by positivity
  have hexp_le : Real.exp x ≤ 5 * τ := by linarith
  exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp_le

private lemma tendsto_x_sq_div_tau_atTop :
    Tendsto (fun τ : ℝ ↦ steepestDescentX 1 τ ^ 2 / τ) atTop (𝓝 0) := by
  have h5 : Tendsto (fun τ : ℝ ↦ Real.log (5 * τ) ^ 2 / τ) atTop (𝓝 0) := by
    have hcomp :=
      ((tendsto_pow_log_div_id_atTop 2).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 5))).const_mul 5
    rw [mul_zero] at hcomp
    refine hcomp.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_)
    dsimp [Function.comp_apply]
    field_simp [hτ.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5
    (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ by positivity) ?_
  have hx_ge0 : ∀ᶠ τ : ℝ in atTop, 0 ≤ steepestDescentX 1 τ :=
    (tendsto_steepestDescentX_atTop zero_lt_one).eventually (eventually_ge_atTop 0)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hx_ge0, x_le_log_five_tau_eventually]
    with τ hτ hx0 hxlog
  gcongr

private lemma tendsto_exp_x_div_two_tau_atTop :
    Tendsto (fun τ : ℝ ↦ Real.exp (steepestDescentX 1 τ) / (2 * τ)) atTop (𝓝 1) := by
  have hcos_lim : Tendsto
      (fun τ : ℝ ↦ -Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)))
      atTop (𝓝 1) := by
    simpa using (Real.continuous_cos.continuousAt.tendsto.comp tendsto_v_one_atTop).neg
  have hcos_ne : ∀ᶠ τ : ℝ in atTop,
      -Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) ≠ 0 :=
    hcos_lim.eventually_ne one_ne_zero
  have hexp_neg_lim : Tendsto (fun τ : ℝ ↦ Real.exp (-steepestDescentX 1 τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_steepestDescentX_atTop zero_lt_one))
  have hrhs : Tendsto (fun τ : ℝ ↦
      1 - steepestDescentX 1 τ ^ 2 / (2 * τ) +
        ((Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) ^ 2 / 2 - 1) / τ -
        (Real.exp (-steepestDescentX 1 τ) *
          (-Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)))) / (2 * τ))
      atTop (𝓝 1) := by
    have t1 : Tendsto (fun τ : ℝ ↦ steepestDescentX 1 τ ^ 2 / (2 * τ)) atTop (𝓝 0) := by
      have hm := tendsto_x_sq_div_tau_atTop.const_mul (1 / 2)
      rw [mul_zero] at hm
      exact hm.congr fun τ ↦ by ring
    have t2 : Tendsto (fun τ : ℝ ↦
        ((Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) ^ 2 / 2 - 1) / τ) atTop (𝓝 0) := by
      have hnum : Tendsto (fun τ : ℝ ↦
          (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) ^ 2 / 2 - 1)
          atTop (𝓝 (Real.pi ^ 2 / 2 - 1)) :=
        ((tendsto_v_one_atTop.pow 2).div_const 2).sub_const 1
      exact hnum.div_atTop tendsto_id
    have t3 : Tendsto (fun τ : ℝ ↦
        (Real.exp (-steepestDescentX 1 τ) *
          (-Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)))) / (2 * τ))
        atTop (𝓝 0) := by
      have hnum : Tendsto (fun τ : ℝ ↦
          Real.exp (-steepestDescentX 1 τ) *
            (-Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ))))
          atTop (𝓝 0) := by
        simpa using hexp_neg_lim.mul hcos_lim
      exact hnum.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub t1).add t2).sub t3
  have hquot := hrhs.div hcos_lim one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hcos_ne] with τ hτ hcos0
  set x := steepestDescentX 1 τ
  set v := Real.pi - steepestDescentY 1 x
  have hreal := real_phase_eq_of_one hτ
  rw [Real.cosh_eq] at hreal
  have hid : (1 - x ^ 2 / (2 * τ) + (v ^ 2 / 2 - 1) / τ -
      (Real.exp (-x) * (-Real.cos v)) / (2 * τ)) / (-Real.cos v) =
      Real.exp x / (2 * τ) := by
    have hmul : (Real.exp x + Real.exp (-x)) * (-Real.cos v) =
        2 * τ - x ^ 2 + v ^ 2 - 2 := by
      linarith
    have hcos_pos : Real.cos v ≠ 0 := neg_ne_zero.mp hcos0
    field_simp [hτ.ne', hcos_pos]
    linarith [hmul]
  exact hid

private lemma const_one_isBigO_log :
    (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] fun τ ↦ Real.log (2 * τ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  have hlog_ge : ∀ᶠ τ : ℝ in atTop, 1 ≤ Real.log (2 * τ) :=
    (Real.tendsto_log_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hlog_ge] with τ hτ
  simpa [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (2 * τ))] using hτ

private lemma steepestDescentX_one_isBigO_log :
    (fun τ : ℝ ↦ steepestDescentX 1 τ) =O[atTop] fun τ ↦ Real.log (2 * τ) := by
  have hlim : Tendsto (fun τ : ℝ ↦ steepestDescentX 1 τ - Real.log (2 * τ)) atTop (𝓝 0) := by
    have hlog := Real.continuousAt_log one_ne_zero |>.tendsto.comp tendsto_exp_x_div_two_tau_atTop
    rw [Real.log_one] at hlog
    refine hlog.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_)
    dsimp [Function.comp_apply]
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  have hsub : (fun τ : ℝ ↦ steepestDescentX 1 τ - Real.log (2 * τ)) =O[atTop]
      fun τ ↦ Real.log (2 * τ) :=
    (hlim.isBigO_one ℝ).trans const_one_isBigO_log
  simpa using hsub.add (Asymptotics.isBigO_refl (fun τ : ℝ ↦ Real.log (2 * τ)) atTop)

private lemma exp_neg_steepestDescentX_one_isBigO :
    (fun τ : ℝ ↦ Real.exp (-steepestDescentX 1 τ)) =O[atTop] fun τ ↦ 1 / τ := by
  have hinv : Tendsto (fun τ : ℝ ↦ (2 * τ) / Real.exp (steepestDescentX 1 τ)) atTop (𝓝 1) := by
    simpa using tendsto_exp_x_div_two_tau_atTop.inv₀ one_ne_zero
  have hbd : (fun τ : ℝ ↦ (2 * τ) / Real.exp (steepestDescentX 1 τ)) =O[atTop]
      fun _ ↦ (1 : ℝ) :=
    hinv.isBigO_one ℝ
  refine Asymptotics.isBigO_iff.mpr ?_
  obtain ⟨C, hC⟩ := hbd.bound
  refine ⟨C / 2, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hC] with τ hτ hle
  rw [Real.exp_neg, Real.norm_of_nonneg (inv_nonneg.mpr (Real.exp_pos _).le),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / τ)]
  simp only [Real.norm_of_nonneg (by positivity : 0 ≤ (2 * τ) / Real.exp (steepestDescentX 1 τ)),
    norm_one, mul_one] at hle
  calc (Real.exp (steepestDescentX 1 τ))⁻¹
    _ = ((2 * τ) / Real.exp (steepestDescentX 1 τ)) / (2 * τ) := by
        field_simp [hτ.ne']
    _ ≤ C / (2 * τ) := div_le_div_of_nonneg_right hle (by positivity)
    _ = (C / 2) * (1 / τ) := by ring

/-- Large-`τ` error bound for `y(τ)`: `y(τ) = O(log(2 τ) / τ)` as `τ → +∞`. -/
theorem steepestDescentY_one_isBigO :
    (fun τ : ℝ ↦ steepestDescentY 1 (steepestDescentX 1 τ)) =O[atTop]
      fun τ ↦ Real.log (2 * τ) / τ := by
  have hprod : (fun τ : ℝ ↦ steepestDescentX 1 τ * Real.exp (-steepestDescentX 1 τ)) =O[atTop]
      fun τ ↦ Real.log (2 * τ) / τ := by
    refine (steepestDescentX_one_isBigO_log.mul exp_neg_steepestDescentX_one_isBigO).congr'
      EventuallyEq.rfl (Eventually.of_forall fun τ ↦ ?_)
    ring
  refine Asymptotics.isBigO_iff.mpr ?_
  obtain ⟨C, hC⟩ := hprod.bound
  refine ⟨2 * Real.pi ^ 2 * C, ?_⟩
  have hx_ge1 : ∀ᶠ τ : ℝ in atTop, 1 ≤ steepestDescentX 1 τ :=
    (tendsto_steepestDescentX_atTop zero_lt_one).eventually (eventually_ge_atTop 1)
  have hy_le : ∀ᶠ τ : ℝ in atTop, steepestDescentY 1 (steepestDescentX 1 τ) ≤ Real.pi / 2 :=
    tendsto_y_one_atTop.eventually (eventually_le_nhds Real.pi_div_two_pos)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hx_ge1, hy_le, hC] with τ hτ hx1 hypi hle
  set x := steepestDescentX 1 τ
  set y := steepestDescentY 1 x
  have hy_mem : y ∈ Set.Ioo 0 Real.pi := steepestDescentY_one_mem_Ioo (by linarith)
  have hy_pos : 0 < y := hy_mem.1
  have hsin_lb : 2 / Real.pi * y ≤ Real.sin y := Real.mul_le_sin hy_pos.le hypi
  have hsinh_lb : Real.exp x / 4 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have h1 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (by linarith)
  have him := imag_phase_eq_of_one (τ := τ) (by linarith)
  rw [Real.sin_pi_sub] at him
  have hv_lt : Real.pi - y < Real.pi := sub_lt_self Real.pi hy_pos
  have hy_le_bd : y ≤ 2 * Real.pi ^ 2 * (x * Real.exp (-x)) := by
    calc y = (Real.pi / 2) * (2 / Real.pi * y) := by field_simp [Real.pi_pos.ne']
      _ ≤ (Real.pi / 2) * Real.sin y := by gcongr
      _ = (Real.pi / 2) * (x * (Real.pi - y) / Real.sinh x) := by
          congr 1; rw [eq_div_iff hsinh_pos.ne']; linarith [him]
      _ ≤ (Real.pi / 2) * (x * Real.pi / (Real.exp x / 4)) := by
          gcongr
      _ = 2 * Real.pi ^ 2 * (x * Real.exp (-x)) := by
          rw [Real.exp_neg]; ring
  have hlog_nn : 0 ≤ Real.log (2 * τ) / τ :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hxexp_nn : 0 ≤ x * Real.exp (-x) := mul_nonneg (by linarith) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hy_pos.le, Real.norm_of_nonneg hlog_nn]
  rw [Real.norm_of_nonneg hxexp_nn, Real.norm_of_nonneg hlog_nn] at hle
  calc y ≤ 2 * Real.pi ^ 2 * (x * Real.exp (-x)) := hy_le_bd
    _ ≤ 2 * Real.pi ^ 2 * (C * (Real.log (2 * τ) / τ)) := by gcongr
    _ = 2 * Real.pi ^ 2 * C * (Real.log (2 * τ) / τ) := by ring

private lemma abs_log_one_add_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hmin_lt : min (1 : ℝ) (1 + u) < max (1 : ℝ) (1 + u) := by
    rcases lt_or_gt_of_ne hu0 with hlt | hgt
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; linarith
  have hhalf : ∀ t ∈ Set.Icc (min (1 : ℝ) (1 + u)) (max (1 : ℝ) (1 + u)), (1 / 2 : ℝ) ≤ t := by
    intro t ht
    rcases abs_le.mp hu with ⟨hu1, _⟩
    have hmin_ge : (1 / 2 : ℝ) ≤ min (1 : ℝ) (1 + u) := le_min (by norm_num) (by linarith)
    exact hmin_ge.trans ht.1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun t : ℝ ↦ t⁻¹) hmin_lt
    (fun t ht ↦ (Real.continuousAt_log (by linarith [hhalf t ht])).continuousWithinAt)
    (fun t ht ↦ Real.hasDerivAt_log (by linarith [hhalf t (Set.Ioo_subset_Icc_self ht)]))
  have hc_ge : (1 / 2 : ℝ) ≤ c := hhalf c (Set.Ioo_subset_Icc_self hc)
  have hdiff : Real.log (1 + u) = u * c⁻¹ := by
    rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), Real.log_one, zero_sub,
        show (1 : ℝ) - (1 + u) = -u by ring, eq_div_iff (neg_ne_zero.mpr hu0)] at hslope
      have h' : c⁻¹ * -u = -Real.log (1 + u) := hslope
      nlinarith
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), Real.log_one, sub_zero,
        show (1 + u) - (1 : ℝ) = u by ring, eq_div_iff hu0] at hslope
      nlinarith
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < c))]
  have hinv : c⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
  calc |u| * c⁻¹ ≤ |u| * 2 := mul_le_mul_of_nonneg_left hinv (abs_nonneg u)
    _ = 2 * |u| := by ring

/-- Large-`τ` error bound for `x(τ)`: `x(τ) - log(2 τ) = O(log^2(2 τ) / τ)` as `τ → +∞`. -/
theorem steepestDescentX_one_sub_log_isBigO :
    (fun τ : ℝ ↦ steepestDescentX 1 τ - Real.log (2 * τ)) =O[atTop]
      fun τ ↦ Real.log (2 * τ) ^ 2 / τ := by
  have hratio : (fun τ : ℝ ↦ Real.exp (steepestDescentX 1 τ) / (2 * τ) - 1) =O[atTop]
      fun τ ↦ Real.log (2 * τ) ^ 2 / τ := by
    have hcos_lim : Tendsto
        (fun τ : ℝ ↦ -Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)))
        atTop (𝓝 1) := by
      simpa using (Real.continuous_cos.continuousAt.tendsto.comp tendsto_v_one_atTop).neg
    have hlog_ge : ∀ᶠ τ : ℝ in atTop, 1 ≤ Real.log (2 * τ) :=
      (Real.tendsto_log_atTop.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).eventually
        (eventually_ge_atTop 1)
    have h1_O : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] fun τ ↦ Real.log (2 * τ) ^ 2 := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [hlog_ge] with τ hτ
      have h1 : (1 : ℝ) ≤ Real.log (2 * τ) ^ 2 := by nlinarith
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using h1
    have hdiv_O : (fun τ : ℝ ↦ (1 : ℝ) / τ) =O[atTop] fun τ ↦ Real.log (2 * τ) ^ 2 / τ := by
      simpa [div_eq_mul_inv] using h1_O.mul (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ⁻¹) atTop)
    have h2tau : (fun τ : ℝ ↦ (2 * τ)⁻¹) =O[atTop] fun τ ↦ τ⁻¹ := by
      refine Asymptotics.isBigO_iff.mpr ⟨1 / 2, Eventually.of_forall fun τ ↦ ?_⟩
      rw [mul_inv, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      norm_num
    have hxsq_O : (fun τ : ℝ ↦ steepestDescentX 1 τ ^ 2 / (2 * τ)) =O[atTop]
        fun τ ↦ Real.log (2 * τ) ^ 2 / τ := by
      have hsq := (steepestDescentX_one_isBigO_log.pow 2).mul h2tau
      refine hsq.congr' (Eventually.of_forall fun τ ↦ by ring)
        (Eventually.of_forall fun τ ↦ (div_eq_mul_inv _ _).symm)
    have hv_O : (fun τ : ℝ ↦
        ((Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) ^ 2 / 2 - 1) / τ) =O[atTop]
        fun τ ↦ Real.log (2 * τ) ^ 2 / τ := by
      have hbd : (fun τ : ℝ ↦
          (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) ^ 2 / 2 - 1) =O[atTop]
          fun _ ↦ (1 : ℝ) :=
        (((tendsto_v_one_atTop.pow 2).div_const 2).sub_const 1).isBigO_one ℝ
      simpa [div_eq_mul_inv] using (hbd.mul (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ⁻¹) atTop)).trans
        (by simpa [div_eq_mul_inv] using hdiv_O)
    have hexp_O : (fun τ : ℝ ↦
        (Real.exp (-steepestDescentX 1 τ) *
          (-Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)))) / (2 * τ)) =O[atTop]
        fun τ ↦ Real.log (2 * τ) ^ 2 / τ := by
      have hbd : (fun τ : ℝ ↦
          Real.exp (-steepestDescentX 1 τ) *
            (-Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)))) =O[atTop]
          fun _ ↦ (1 : ℝ) := by
        have hexp0 : Tendsto (fun τ : ℝ ↦ Real.exp (-steepestDescentX 1 τ)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp (tendsto_steepestDescentX_atTop zero_lt_one))
        simpa using (hexp0.mul hcos_lim).isBigO_one ℝ
      have h1 : (fun τ : ℝ ↦
          (Real.exp (-steepestDescentX 1 τ) *
            (-Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)))) / (2 * τ)) =O[atTop]
          fun τ ↦ 1 / τ := by
        refine (hbd.mul h2tau).congr' (Eventually.of_forall fun τ ↦ by ring)
          (Eventually.of_forall fun τ ↦ by simp [one_div])
      exact h1.trans hdiv_O
    have hcos_sub_O : (fun τ : ℝ ↦
        (Real.exp (steepestDescentX 1 τ) / (2 * τ)) *
          (1 + Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)))) =O[atTop]
        fun τ ↦ Real.log (2 * τ) ^ 2 / τ := by
      have h1 : (fun τ : ℝ ↦
          1 + Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ))) =O[atTop]
          fun τ ↦ (Real.log (2 * τ) / τ) ^ 2 := by
        have hcos_eq : ∀ τ : ℝ,
            1 + Real.cos (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) =
              1 - Real.cos (steepestDescentY 1 (steepestDescentX 1 τ)) := by
          intro τ
          rw [Real.cos_pi_sub]
          ring
        simp_rw [hcos_eq]
        obtain ⟨C, hC⟩ := steepestDescentY_one_isBigO.bound
        refine Asymptotics.isBigO_iff.mpr ⟨C ^ 2 / 2, ?_⟩
        filter_upwards [hC] with τ hτ
        set y := steepestDescentY 1 (steepestDescentX 1 τ)
        have hnonneg : 0 ≤ 1 - Real.cos y := sub_nonneg.mpr (Real.cos_le_one y)
        rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (sq_nonneg _)]
        have hle1 : 1 - Real.cos y ≤ y ^ 2 / 2 := by
          linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
        have hle2 : ‖y‖ ^ 2 ≤ (C * ‖Real.log (2 * τ) / τ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg y) hτ 2
        rw [Real.norm_eq_abs, sq_abs] at hle2
        calc 1 - Real.cos y ≤ y ^ 2 / 2 := hle1
          _ ≤ (C * ‖Real.log (2 * τ) / τ‖) ^ 2 / 2 := by gcongr
          _ = (C ^ 2 / 2) * (Real.log (2 * τ) / τ) ^ 2 := by
              rw [mul_pow, Real.norm_eq_abs, sq_abs]; ring
      have h2 : (fun τ : ℝ ↦ (Real.log (2 * τ) / τ) ^ 2) =O[atTop]
          fun τ ↦ Real.log (2 * τ) ^ 2 / τ := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
        calc (Real.log (2 * τ) / τ) ^ 2
          _ = (Real.log (2 * τ) ^ 2 / τ) / τ := by ring
          _ ≤ (Real.log (2 * τ) ^ 2 / τ) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hτ
          _ = Real.log (2 * τ) ^ 2 / τ := div_one _
      exact ((tendsto_exp_x_div_two_tau_atTop.isBigO_one ℝ).mul (h1.trans h2)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun τ ↦ by simp)
    refine (((hcos_sub_O.sub hxsq_O).add hv_O).sub hexp_O).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    set x := steepestDescentX 1 τ
    set v := Real.pi - steepestDescentY 1 x
    have hreal := real_phase_eq_of_one hτ
    rw [Real.cosh_eq] at hreal
    have hmul : (Real.exp x + Real.exp (-x)) * (-Real.cos v) =
        2 * τ - x ^ 2 + v ^ 2 - 2 := by
      linarith
    field_simp [hτ.ne']
    linarith
  obtain ⟨C, hC⟩ := hratio.bound
  refine Asymptotics.isBigO_iff.mpr ⟨2 * C, ?_⟩
  have hsmall : ∀ᶠ τ : ℝ in atTop,
      |Real.exp (steepestDescentX 1 τ) / (2 * τ) - 1| ≤ 1 / 2 :=
    (tendsto_exp_x_div_two_tau_atTop.sub_const 1).norm.eventually
      (eventually_le_nhds (by rw [sub_self, norm_zero]; norm_num : ‖(1 : ℝ) - 1‖ < 1 / 2))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsmall, hC] with τ hτ hsm hbd
  set r := Real.exp (steepestDescentX 1 τ) / (2 * τ) - 1
  have hlog_eq : steepestDescentX 1 τ - Real.log (2 * τ) = Real.log (1 + r) := by
    dsimp [r]
    rw [add_sub_cancel, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  have hlog_nn : 0 ≤ Real.log (2 * τ) ^ 2 / τ := by positivity
  rw [hlog_eq, Real.norm_eq_abs, Real.norm_of_nonneg hlog_nn]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog_nn] at hbd
  calc |Real.log (1 + r)| ≤ 2 * |r| := abs_log_one_add_le_two_mul hsm
    _ ≤ 2 * (C * (Real.log (2 * τ) ^ 2 / τ)) := by gcongr
    _ = (2 * C) * (Real.log (2 * τ) ^ 2 / τ) := by ring

private lemma zeta_one_isBigO_log :
    (fun τ : ℝ ↦ steepestDescentPath 1 τ - Complex.I * Real.pi) =O[atTop]
      fun τ ↦ Real.log (2 * τ) := by
  have hx := steepestDescentX_one_isBigO_log
  have hv : (fun τ : ℝ ↦ Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) =O[atTop]
      fun τ ↦ Real.log (2 * τ) :=
    (tendsto_v_one_atTop.isBigO_one ℝ).trans const_one_isBigO_log
  obtain ⟨C₁, hC₁⟩ := hx.bound
  obtain ⟨C₂, hC₂⟩ := hv.bound
  refine Asymptotics.isBigO_iff.mpr ⟨C₁ + C₂, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hC₁, hC₂] with τ hτ h1 h2
  rw [steepestDescentPath_one_sub_eq_coords (by linarith)]
  have hlog_nn : 0 ≤ Real.log (2 * τ) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hlog_nn] at h1 h2 ⊢
  calc ‖(steepestDescentX 1 τ : ℂ) -
          Complex.I * ((Real.pi - steepestDescentY 1 (steepestDescentX 1 τ) : ℝ) : ℂ)‖
    _ ≤ ‖(steepestDescentX 1 τ : ℂ)‖ +
          ‖Complex.I * ((Real.pi - steepestDescentY 1 (steepestDescentX 1 τ) : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
    _ = ‖steepestDescentX 1 τ‖ +
          ‖Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
    _ ≤ C₁ * Real.log (2 * τ) + C₂ * Real.log (2 * τ) := add_le_add h1 h2
    _ = (C₁ + C₂) * Real.log (2 * τ) := by ring

/-- Sharp large-`τ` expansion of `Im g(ξ(τ), 1)` at `ρ = 1`:
`Im g(ξ(τ), 1) = π / τ + (3 π / 2) * (log^2(2 τ) / τ^2) + O(log(2 τ) / τ^2)`. -/
theorem im_hwRationalIntegrand_one_largeTau :
    (fun τ : ℝ ↦ (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
      (Real.pi / τ + (3 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / τ ^ 2))) =O[atTop]
      fun τ ↦ Real.log (2 * τ) / τ ^ 2 := by
  let ζ : ℝ → ℂ := fun τ ↦ steepestDescentPath 1 τ - Complex.I * Real.pi
  let η : ℝ → ℂ := fun τ ↦
    ((1 / 2 : ℂ) * ζ τ ^ 2 - ζ τ + 1 - Complex.exp (-ζ τ)) / (τ : ℂ)
  have hexp_neg_ζ : (fun τ : ℝ ↦ Complex.exp (-ζ τ)) =O[atTop] fun _ ↦ (1 : ℝ) := by
    have hinv : (fun τ : ℝ ↦ 1 / τ) =O[atTop] fun _ ↦ (1 : ℝ) := by
      simpa [one_div] using
        (Tendsto.isBigO_one (f' := fun τ : ℝ ↦ τ⁻¹) ℝ tendsto_inv_atTop_zero)
    obtain ⟨C, hC⟩ := (exp_neg_steepestDescentX_one_isBigO.trans hinv).bound
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ), hC] with τ hτ hle
    have hnorm : ‖Complex.exp (-ζ τ)‖ = ‖Real.exp (-steepestDescentX 1 τ)‖ := by
      dsimp [ζ]
      rw [steepestDescentPath_one_sub_eq_coords hτ, neg_sub, sub_eq_add_neg, Complex.exp_add,
        norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      simp [abs_of_pos (Real.exp_pos _)]
    rwa [hnorm]
  have hlog_ge : ∀ᶠ τ : ℝ in atTop, 1 ≤ Real.log (2 * τ) :=
    (Real.tendsto_log_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).eventually
      (eventually_ge_atTop 1)
  have h1_log := const_one_isBigO_log
  have h1_log_sq : (fun _ : ℝ ↦ (1 : ℝ)) =O[atTop] fun τ ↦ Real.log (2 * τ) ^ 2 :=
    (h1_log.pow 2).congr' (Eventually.of_forall fun _ ↦ by norm_num) EventuallyEq.rfl
  have htau : (fun τ : ℝ ↦ ((τ : ℂ))⁻¹) =O[atTop] fun τ ↦ τ⁻¹ :=
    Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun τ ↦ by simp⟩
  have hη_O : η =O[atTop] fun τ ↦ Real.log (2 * τ) ^ 2 / τ := by
    have hz2 : (fun τ : ℝ ↦ (1 / 2 : ℂ) * ζ τ ^ 2) =O[atTop] fun τ ↦ Real.log (2 * τ) ^ 2 :=
      ((zeta_one_isBigO_log.pow 2).const_mul_left (1 / 2 : ℂ)).congr'
        EventuallyEq.rfl (Eventually.of_forall fun τ ↦ by simp)
    have hz1 : (fun τ : ℝ ↦ ζ τ) =O[atTop] fun τ ↦ Real.log (2 * τ) ^ 2 :=
      zeta_one_isBigO_log.trans (by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [hlog_ge] with τ hτ
        have hnn : 0 ≤ Real.log (2 * τ) := by linarith
        rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg _), one_mul]
        nlinarith)
    have h1_2 : (fun _ : ℝ ↦ (1 : ℂ)) =O[atTop] fun τ ↦ Real.log (2 * τ) ^ 2 :=
      (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun _ ↦ by simp⟩).trans h1_log_sq
    have he_2 : (fun τ : ℝ ↦ Complex.exp (-ζ τ)) =O[atTop] fun τ ↦ Real.log (2 * τ) ^ 2 :=
      hexp_neg_ζ.trans h1_log_sq
    have hnum := ((hz2.sub hz1).add h1_2).sub he_2
    refine (hnum.mul htau).congr' (Eventually.of_forall fun τ ↦ ?_)
      (Eventually.of_forall fun τ ↦ (div_eq_mul_inv _ _).symm)
    simp [η, div_eq_mul_inv]
  have hη_tend : Tendsto η atTop (𝓝 0) :=
    hη_O.trans_tendsto (tendsto_pow_log_two_mul_div_id_atTop 2)
  have hη_half : ∀ᶠ τ : ℝ in atTop, (1 / 2 : ℝ) ≤ ‖1 - η τ‖ := by
    have hlim : Tendsto (fun τ : ℝ ↦ ‖1 - η τ‖) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hη_tend).norm
    filter_upwards [hlim.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with τ hτ
    exact hτ.le
  -- Term 1: (-ζ τ / τ).im - π / τ = -y(τ) / τ = O(log(2τ) / τ^2)
  have term1_O : (fun τ : ℝ ↦ (-ζ τ / (τ : ℂ)).im - Real.pi / τ) =O[atTop]
      fun τ ↦ Real.log (2 * τ) / τ ^ 2 := by
    have hy := steepestDescentY_one_isBigO.mul
      (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ⁻¹) atTop)
    refine hy.neg_left.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_)
      (Eventually.of_forall fun τ ↦ by ring)
    dsimp [ζ]
    rw [steepestDescentPath_one_sub_eq_coords hτ]
    set x := steepestDescentX 1 τ
    set y := steepestDescentY 1 x
    have hid : -((x : ℂ) - Complex.I * ((Real.pi - y : ℝ) : ℂ)) / (τ : ℂ) =
        ((-x / τ : ℝ) : ℂ) + Complex.I * (((Real.pi - y) / τ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hid, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  -- Term 2: (-ζ τ ^ 3 / (2 * τ ^ 2)).im - (3 * π / 2) * (log(2τ)^2 / τ^2) = O(log(2τ) / τ^2)
  have term2_O : (fun τ : ℝ ↦
      (-ζ τ ^ 3 / (2 * (τ : ℂ) ^ 2)).im -
        (3 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / τ ^ 2)) =O[atTop]
      fun τ ↦ Real.log (2 * τ) / τ ^ 2 := by
    have hx_sub := steepestDescentX_one_sub_log_isBigO
    have hx_add : (fun τ : ℝ ↦ steepestDescentX 1 τ + Real.log (2 * τ)) =O[atTop]
        fun τ ↦ Real.log (2 * τ) :=
      steepestDescentX_one_isBigO_log.add (Asymptotics.isBigO_refl _ atTop)
    have hx2_sub : (fun τ : ℝ ↦ steepestDescentX 1 τ ^ 2 - Real.log (2 * τ) ^ 2) =O[atTop]
        fun τ ↦ Real.log (2 * τ) := by
      have hmul : (fun τ : ℝ ↦ steepestDescentX 1 τ ^ 2 - Real.log (2 * τ) ^ 2) =O[atTop]
          fun τ ↦ (Real.log (2 * τ) ^ 2 / τ) * Real.log (2 * τ) :=
        (hx_sub.mul hx_add).congr' (Eventually.of_forall fun τ ↦ by dsimp only; ring)
          EventuallyEq.rfl
      refine hmul.trans ?_
      obtain ⟨C, hC⟩ := ((tendsto_pow_log_two_mul_div_id_atTop 2).isBigO_one ℝ).bound
      refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
      filter_upwards [eventually_gt_atTop (1 : ℝ), hC] with τ hτ hle
      have hnn1 : 0 ≤ Real.log (2 * τ) ^ 2 / τ := by positivity
      have hnn2 : 0 ≤ Real.log (2 * τ) := Real.log_nonneg (by linarith)
      rw [Real.norm_of_nonneg hnn1, norm_one, mul_one] at hle
      rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2), Real.norm_of_nonneg hnn2]
      exact mul_le_mul_of_nonneg_right hle hnn2
    have hy_log2 : (fun τ : ℝ ↦
        Real.log (2 * τ) ^ 2 * steepestDescentY 1 (steepestDescentX 1 τ)) =O[atTop]
        fun τ ↦ Real.log (2 * τ) := by
      have hmul : (fun τ : ℝ ↦
          Real.log (2 * τ) ^ 2 * steepestDescentY 1 (steepestDescentX 1 τ)) =O[atTop]
          fun τ ↦ (Real.log (2 * τ) ^ 2 / τ) * Real.log (2 * τ) :=
        ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ Real.log (2 * τ) ^ 2) atTop).mul
          steepestDescentY_one_isBigO).congr' EventuallyEq.rfl
          (Eventually.of_forall fun τ ↦ by dsimp only; ring)
      refine hmul.trans ?_
      obtain ⟨C, hC⟩ := ((tendsto_pow_log_two_mul_div_id_atTop 2).isBigO_one ℝ).bound
      refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
      filter_upwards [eventually_gt_atTop (1 : ℝ), hC] with τ hτ hle
      have hnn1 : 0 ≤ Real.log (2 * τ) ^ 2 / τ := by positivity
      have hnn2 : 0 ≤ Real.log (2 * τ) := Real.log_nonneg (by linarith)
      rw [Real.norm_of_nonneg hnn1, norm_one, mul_one] at hle
      rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2), Real.norm_of_nonneg hnn2]
      exact mul_le_mul_of_nonneg_right hle hnn2
    have hv_bd : (fun τ : ℝ ↦ Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) =O[atTop]
        fun _ ↦ (1 : ℝ) :=
      tendsto_v_one_atTop.isBigO_one ℝ
    have hnum_O : (fun τ : ℝ ↦
        3 * (steepestDescentX 1 τ ^ 2 - Real.log (2 * τ) ^ 2) *
          (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) -
          3 * Real.log (2 * τ) ^ 2 * steepestDescentY 1 (steepestDescentX 1 τ) -
          (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) ^ 3) =O[atTop]
        fun τ ↦ Real.log (2 * τ) := by
      have p1 : (fun τ : ℝ ↦
          3 * (steepestDescentX 1 τ ^ 2 - Real.log (2 * τ) ^ 2) *
            (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ))) =O[atTop]
          fun τ ↦ Real.log (2 * τ) := by
        simpa [mul_assoc] using ((hx2_sub.const_mul_left 3).mul hv_bd)
      have p2 : (fun τ : ℝ ↦
          3 * Real.log (2 * τ) ^ 2 * steepestDescentY 1 (steepestDescentX 1 τ)) =O[atTop]
          fun τ ↦ Real.log (2 * τ) := by
        simpa [mul_assoc] using (hy_log2.const_mul_left 3)
      have p3 : (fun τ : ℝ ↦
          (Real.pi - steepestDescentY 1 (steepestDescentX 1 τ)) ^ 3) =O[atTop]
          fun τ ↦ Real.log (2 * τ) :=
        ((tendsto_v_one_atTop.pow 3).isBigO_one ℝ).trans h1_log
      exact (p1.sub p2).sub p3
    have h2tau_sq : (fun τ : ℝ ↦ (2 * τ ^ 2)⁻¹) =O[atTop] fun τ ↦ (τ ^ 2)⁻¹ :=
      ((Asymptotics.isBigO_refl (fun τ : ℝ ↦ (τ ^ 2)⁻¹) atTop).const_mul_left (1 / 2)).congr'
        (Eventually.of_forall fun τ ↦ by ring) EventuallyEq.rfl
    have hdiv := hnum_O.mul h2tau_sq
    refine hdiv.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_)
      (Eventually.of_forall fun τ ↦ (div_eq_mul_inv _ _).symm)
    dsimp [ζ]
    rw [steepestDescentPath_one_sub_eq_coords hτ]
    set x := steepestDescentX 1 τ
    set y := steepestDescentY 1 x
    set v := Real.pi - y
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hcub : -((x : ℂ) - Complex.I * (v : ℂ)) ^ 3 =
        (((-x ^ 3 + 3 * x * v ^ 2 : ℝ) : ℂ) +
          Complex.I * ((3 * x ^ 2 * v - v ^ 3 : ℝ) : ℂ)) := by
      push_cast
      ring_nf
      rw [hI2, hI3]
      ring
    have hcube : -((x : ℂ) - Complex.I * (v : ℂ)) ^ 3 / (2 * (τ : ℂ) ^ 2) =
        (((-x ^ 3 + 3 * x * v ^ 2) / (2 * τ ^ 2) : ℝ) : ℂ) +
          Complex.I * (((3 * x ^ 2 * v - v ^ 3) / (2 * τ ^ 2) : ℝ) : ℂ) := by
      rw [hcub]
      push_cast
      ring
    rw [hcube, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have hv_eq : Real.pi * Real.log (2 * τ) ^ 2 =
        v * Real.log (2 * τ) ^ 2 + Real.log (2 * τ) ^ 2 * y := by
      dsimp [v]; ring
    field_simp [hτ.ne']
    linarith [hv_eq]
  -- Term 3: (-ζ τ * (-ζ τ + 1 - Complex.exp (-ζ τ)) / τ ^ 2).im = O(log(2τ) / τ^2)
  have term3_O : (fun τ : ℝ ↦
      (-ζ τ * (-ζ τ + 1 - Complex.exp (-ζ τ)) / (τ : ℂ) ^ 2).im) =O[atTop]
      fun τ ↦ Real.log (2 * τ) / τ ^ 2 := by
    have him_norm : (fun τ : ℝ ↦ (-ζ τ * (-ζ τ + 1 - Complex.exp (-ζ τ))).im) =O[atTop]
        fun τ ↦ Real.log (2 * τ) := by
      have hz2_im : (fun τ : ℝ ↦ (ζ τ ^ 2).im) =O[atTop] fun τ ↦ Real.log (2 * τ) := by
        have h1 := (steepestDescentX_one_isBigO_log.mul
          (tendsto_v_one_atTop.isBigO_one ℝ)).const_mul_left (-2)
        refine h1.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_)
          (Eventually.of_forall fun τ ↦ by simp)
        dsimp [ζ]
        rw [steepestDescentPath_one_sub_eq_coords hτ]
        set x := steepestDescentX 1 τ
        set v := Real.pi - steepestDescentY 1 x
        have hsq : ((x : ℂ) - Complex.I * (v : ℂ)) ^ 2 =
            ((x ^ 2 - v ^ 2 : ℝ) : ℂ) + Complex.I * ((-2 * x * v : ℝ) : ℂ) := by
          push_cast
          linear_combination (v : ℂ) ^ 2 * Complex.I_sq
        rw [hsq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hz1_im : (fun τ : ℝ ↦ (-ζ τ).im) =O[atTop] fun τ ↦ Real.log (2 * τ) := by
        refine ((tendsto_v_one_atTop.isBigO_one ℝ).trans h1_log).congr'
          (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_) EventuallyEq.rfl
        change Real.pi - steepestDescentY 1 (steepestDescentX 1 τ) =
          (-(steepestDescentPath 1 τ - Complex.I * Real.pi)).im
        rw [steepestDescentPath_one_sub_eq_coords hτ]
        simp only [Complex.neg_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub,
          neg_neg]
      have hze_im : (fun τ : ℝ ↦ (ζ τ * Complex.exp (-ζ τ)).im) =O[atTop]
          fun τ ↦ Real.log (2 * τ) := by
        have h1 : (fun τ : ℝ ↦ (ζ τ * Complex.exp (-ζ τ)).im) =O[atTop]
            fun τ ↦ ‖ζ τ * Complex.exp (-ζ τ)‖ :=
          Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun τ ↦ by
            simpa using Complex.abs_im_le_norm (ζ τ * Complex.exp (-ζ τ))⟩
        have h2 : (fun τ : ℝ ↦ ‖ζ τ * Complex.exp (-ζ τ)‖) =O[atTop]
            fun τ ↦ Real.log (2 * τ) := by
          simpa using (zeta_one_isBigO_log.norm_left.mul hexp_neg_ζ.norm_left)
        exact h1.trans h2
      refine ((hz2_im.add hz1_im).add hze_im).congr' (Eventually.of_forall fun τ ↦ ?_)
        EventuallyEq.rfl
      have hid : -ζ τ * (-ζ τ + 1 - Complex.exp (-ζ τ)) =
          ζ τ ^ 2 + (-ζ τ) + ζ τ * Complex.exp (-ζ τ) := by ring
      dsimp only
      rw [hid, Complex.add_im, Complex.add_im]
    refine (him_norm.mul (Asymptotics.isBigO_refl (fun τ : ℝ ↦ (τ ^ 2)⁻¹) atTop)).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_)
      (Eventually.of_forall fun τ ↦ (div_eq_mul_inv _ _).symm)
    set w := -ζ τ * (-ζ τ + 1 - Complex.exp (-ζ τ))
    have him_eq : (w / (τ : ℂ) ^ 2).im = w.im * (τ ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, show ((τ : ℂ) ^ 2)⁻¹ = (((τ ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    exact him_eq.symm
  -- Term 4: (-ζ τ * η τ ^ 2 / (τ * (1 - η τ))).im = O(log(2τ) / τ^2)
  have term4_O : (fun τ : ℝ ↦
      (-ζ τ * η τ ^ 2 / ((τ : ℂ) * (1 - η τ))).im) =O[atTop]
      fun τ ↦ Real.log (2 * τ) / τ ^ 2 := by
    have hnorm : (fun τ : ℝ ↦ -ζ τ * η τ ^ 2 / ((τ : ℂ) * (1 - η τ))) =O[atTop]
        fun τ ↦ Real.log (2 * τ) / τ ^ 2 := by
      have hnum : (fun τ : ℝ ↦ -ζ τ * η τ ^ 2 / (τ : ℂ)) =O[atTop]
          fun τ ↦ Real.log (2 * τ) / τ ^ 2 := by
        have h1 : (fun τ : ℝ ↦ -ζ τ * η τ ^ 2 / (τ : ℂ)) =O[atTop]
            fun τ ↦ Real.log (2 * τ) * (Real.log (2 * τ) ^ 2 / τ) ^ 2 * τ⁻¹ := by
          have hmul := (zeta_one_isBigO_log.neg_left.mul (hη_O.pow 2)).mul htau
          refine hmul.congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
          dsimp only [ζ]
          rw [div_eq_mul_inv, mul_assoc]
        refine h1.trans ?_
        obtain ⟨C, hC⟩ := ((tendsto_pow_log_two_mul_div_id_atTop 4).isBigO_one ℝ).bound
        refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
        filter_upwards [eventually_gt_atTop (1 : ℝ), hC] with τ hτ hle
        have hlog_nn : 0 ≤ Real.log (2 * τ) := Real.log_nonneg (by linarith)
        have hnn1 : 0 ≤ Real.log (2 * τ) ^ 4 / τ := by positivity
        have hnn2 : 0 ≤ Real.log (2 * τ) / τ ^ 2 := div_nonneg hlog_nn (by positivity)
        have hnn3 : 0 ≤ Real.log (2 * τ) * (Real.log (2 * τ) ^ 2 / τ) ^ 2 * τ⁻¹ :=
          mul_nonneg (mul_nonneg hlog_nn (sq_nonneg _)) (by positivity)
        rw [Real.norm_of_nonneg hnn1, norm_one, mul_one] at hle
        rw [Real.norm_of_nonneg hnn3, Real.norm_of_nonneg hnn2]
        calc Real.log (2 * τ) * (Real.log (2 * τ) ^ 2 / τ) ^ 2 * τ⁻¹
          _ = (Real.log (2 * τ) ^ 4 / τ) * (Real.log (2 * τ) / τ ^ 2) := by ring
          _ ≤ C * (Real.log (2 * τ) / τ ^ 2) := by gcongr
      obtain ⟨C, hC⟩ := hnum.bound
      refine Asymptotics.isBigO_iff.mpr ⟨2 * C, ?_⟩
      filter_upwards [eventually_gt_atTop (1 : ℝ), hη_half, hC] with τ hτ hhalf hle
      have hdiv_eq : -ζ τ * η τ ^ 2 / ((τ : ℂ) * (1 - η τ)) =
          (-ζ τ * η τ ^ 2 / (τ : ℂ)) / (1 - η τ) := by
        rw [div_div]
      rw [hdiv_eq, norm_div]
      calc ‖-ζ τ * η τ ^ 2 / (τ : ℂ)‖ / ‖1 - η τ‖
        _ ≤ (C * ‖Real.log (2 * τ) / τ ^ 2‖) / (1 / 2) :=
            div_le_div₀ ((norm_nonneg _).trans hle) hle (by norm_num) hhalf
        _ = (2 * C) * ‖Real.log (2 * τ) / τ ^ 2‖ := by ring
    refine (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun τ ↦ ?_⟩).trans hnorm
    rw [Real.norm_eq_abs, one_mul]
    exact Complex.abs_im_le_norm _
  refine (((term1_O.add term2_O).add term3_O).add term4_O).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ), hη_half] with τ hτ hhalf
  have h1η_ne : 1 - η τ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hhalf)
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hpath : steepestDescentPath 1 τ = ζ τ + Complex.I * Real.pi := (sub_add_cancel _ _).symm
  have hsinh_sub : Complex.sinh (ζ τ) - ζ τ = -(τ : ℂ) * (1 - η τ) := by
    have hcosh_eq : Complex.cosh (ζ τ) = 1 / 2 * ζ τ ^ 2 + 1 - (τ : ℂ) := by
      linear_combination -(steepestDescentPath_one_sub_eq hτ.le)
    have hsinh_cosh : Complex.sinh (ζ τ) = Complex.cosh (ζ τ) - Complex.exp (-ζ τ) := by
      rw [complex_sinh_eq, complex_cosh_eq]
      ring
    dsimp [η]
    rw [hsinh_cosh, hcosh_eq]
    field_simp [hτC]
    ring
  have hg_eq : hwRationalIntegrand 1 (steepestDescentPath 1 τ) =
      1 - ζ τ / (τ : ℂ) -
        (ζ τ ^ 3 / (2 * (τ : ℂ) ^ 2) + ζ τ * (-ζ τ + 1 - Complex.exp (-ζ τ)) / (τ : ℂ) ^ 2) -
        ζ τ * η τ ^ 2 / ((τ : ℂ) * (1 - η τ)) := by
    rw [hpath, hwRationalIntegrand_one_add_I_mul_pi]
    have hden_ne : Complex.sinh (ζ τ) - ζ τ ≠ 0 := by
      rw [hsinh_sub]
      exact mul_ne_zero (neg_ne_zero.mpr hτC) h1η_ne
    have h1 : Complex.sinh (ζ τ) / (Complex.sinh (ζ τ) - ζ τ) =
        1 + ζ τ / (Complex.sinh (ζ τ) - ζ τ) := by
      field_simp [hden_ne]
      ring
    rw [h1, hsinh_sub]
    have h2 : (1 : ℂ) + ζ τ / (-(τ : ℂ) * (1 - η τ)) =
        1 - ζ τ / (τ : ℂ) - ζ τ * η τ / (τ : ℂ) -
          ζ τ * η τ ^ 2 / ((τ : ℂ) * (1 - η τ)) := by
      field_simp [hτC, h1η_ne]
      ring
    rw [h2]
    have h3 : ζ τ * η τ / (τ : ℂ) =
        ζ τ ^ 3 / (2 * (τ : ℂ) ^ 2) + ζ τ * (-ζ τ + 1 - Complex.exp (-ζ τ)) / (τ : ℂ) ^ 2 := by
      dsimp [η]
      field_simp [hτC]
      ring
    rw [h3]
  rw [hg_eq]
  simp only [Complex.sub_im, Complex.add_im, Complex.one_im, zero_sub]
  have hid1 : (-ζ τ / (τ : ℂ)).im = -(ζ τ / (τ : ℂ)).im := by
    rw [neg_div, Complex.neg_im]
  have hid3 : (-ζ τ ^ 3 / (2 * (τ : ℂ) ^ 2)).im = -(ζ τ ^ 3 / (2 * (τ : ℂ) ^ 2)).im := by
    rw [neg_div, Complex.neg_im]
  have hid4 : (-ζ τ * (-ζ τ + 1 - Complex.exp (-ζ τ)) / (τ : ℂ) ^ 2).im =
      -(ζ τ * (-ζ τ + 1 - Complex.exp (-ζ τ)) / (τ : ℂ) ^ 2).im := by
    rw [neg_mul, neg_div, Complex.neg_im]
  have hid5 : (-ζ τ * η τ ^ 2 / ((τ : ℂ) * (1 - η τ))).im =
      -(ζ τ * η τ ^ 2 / ((τ : ℂ) * (1 - η τ))).im := by
    rw [neg_mul, neg_div, Complex.neg_im]
  linarith [hid1, hid3, hid4, hid5]

/-- Sharp large-`τ` asymptotic expansion of `δ(τ, 1)` (correcting Proposition 3 `\label{largetau}`):
`δ(τ, 1) = -1 + π √(2 / (3 τ)) + (√6 π / 2) * (log^2(2 τ) / τ^{3/2}) + O(log(2 τ) / τ^{3/2})`
as `τ → +∞`. -/
theorem delta_one_largeTau :
    (fun τ : ℝ ↦ delta τ 1 -
      (-1 + Real.pi * Real.sqrt (2 / (3 * τ)) +
        (Real.sqrt 6 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / τ ^ (3 / 2 : ℝ)))) =O[atTop]
      fun τ ↦ Real.log (2 * τ) / τ ^ (3 / 2 : ℝ) := by
  have hmul := (im_hwRationalIntegrand_one_largeTau.const_mul_left (Real.sqrt (2 / 3))).mul
    (Asymptotics.isBigO_refl Real.sqrt atTop)
  refine hmul.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_)
    (eventually_gt_atTop (1 : ℝ) |>.mono fun τ hτ ↦ ?_)
  · have hg1 : leadingCoeff 1 = Real.sqrt (3 / 2) := leadingCoeff_one
    have hinv : Real.sqrt (2 / 3) * Real.sqrt (3 / 2) = 1 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    have hdelta : delta τ 1 + 1 =
        Real.sqrt (2 / 3) * (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im *
          Real.sqrt τ := by
      rw [delta_def, hg1]
      have hne : Real.sqrt (3 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      calc ((hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im * Real.sqrt τ) /
              Real.sqrt (3 / 2) - 1 + 1
        _ = (Real.sqrt (2 / 3) * Real.sqrt (3 / 2)) *
              (((hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im * Real.sqrt τ) /
                Real.sqrt (3 / 2)) := by rw [hinv, one_mul]; ring
        _ = Real.sqrt (2 / 3) * (hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im *
              Real.sqrt τ := by field_simp [hne]
    have hterm1 : Real.sqrt (2 / 3) * (Real.pi / τ) * Real.sqrt τ =
        Real.pi * Real.sqrt (2 / (3 * τ)) := by
      rw [Real.sqrt_div (by norm_num) (3 * τ), Real.sqrt_mul (by norm_num) τ,
        Real.sqrt_div (by norm_num) 3]
      have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
      have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
      calc Real.sqrt 2 / Real.sqrt 3 * (Real.pi / τ) * Real.sqrt τ
        _ = Real.pi * (Real.sqrt 2 / (Real.sqrt 3 * Real.sqrt τ)) *
              (Real.sqrt τ * Real.sqrt τ / τ) := by
            field_simp [hsτ]
        _ = Real.pi * (Real.sqrt 2 / (Real.sqrt 3 * Real.sqrt τ)) := by
            rw [hsq, div_self hτ.ne', mul_one]
    have hterm2 : Real.sqrt (2 / 3) * ((3 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / τ ^ 2)) *
        Real.sqrt τ = (Real.sqrt 6 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / τ ^ (3 / 2 : ℝ)) := by
      have hsq6 : Real.sqrt (2 / 3) * 3 = Real.sqrt 6 := by
        rw [Real.sqrt_div (by norm_num) 3]
        have h3 : (3 : ℝ) = Real.sqrt 3 * Real.sqrt 3 := (Real.mul_self_sqrt (by norm_num)).symm
        have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        calc (Real.sqrt 2 / Real.sqrt 3) * 3
          _ = (Real.sqrt 2 / Real.sqrt 3) * (Real.sqrt 3 * Real.sqrt 3) := by rw [← h3]
          _ = Real.sqrt 2 * Real.sqrt 3 := by field_simp [hsq3]
          _ = Real.sqrt 6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hpow : τ ^ (3 / 2 : ℝ) = τ * Real.sqrt τ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hτ.le (by norm_num)]
        norm_num
      have hτsq : τ ^ 2 = (τ * Real.sqrt τ) * Real.sqrt τ := by
        calc τ ^ 2 = τ * τ := sq τ
          _ = τ * (Real.sqrt τ * Real.sqrt τ) := by rw [Real.mul_self_sqrt hτ.le]
          _ = (τ * Real.sqrt τ) * Real.sqrt τ := by ring
      rw [hpow, hτsq]
      have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
      calc Real.sqrt (2 / 3) *
            ((3 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / ((τ * Real.sqrt τ) * Real.sqrt τ))) *
            Real.sqrt τ
        _ = ((Real.sqrt (2 / 3) * 3) * Real.pi / 2) *
              (Real.log (2 * τ) ^ 2 / (τ * Real.sqrt τ)) * (Real.sqrt τ / Real.sqrt τ) := by
            ring
        _ = (Real.sqrt 6 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / (τ * Real.sqrt τ)) := by
            rw [hsq6, div_self hsτ, mul_one]
    dsimp only
    calc Real.sqrt (2 / 3) *
          ((hwRationalIntegrand 1 (steepestDescentPath 1 τ)).im -
            (Real.pi / τ + (3 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / τ ^ 2))) *
          Real.sqrt τ
      _ = (delta τ 1 + 1) - Real.sqrt (2 / 3) * (Real.pi / τ) * Real.sqrt τ -
            Real.sqrt (2 / 3) * ((3 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / τ ^ 2)) *
              Real.sqrt τ := by
          rw [hdelta]; ring
      _ = delta τ 1 -
            (-1 + Real.pi * Real.sqrt (2 / (3 * τ)) +
              (Real.sqrt 6 * Real.pi / 2) *
                (Real.log (2 * τ) ^ 2 / τ ^ (3 / 2 : ℝ))) := by
          rw [hterm1, hterm2]; ring
  · have hpow : τ ^ (3 / 2 : ℝ) = τ * Real.sqrt τ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith) (by norm_num)]
      norm_num
    have hlog_nn : 0 ≤ Real.log (2 * τ) := Real.log_nonneg (by linarith)
    have hnn1 : 0 ≤ Real.log (2 * τ) / τ ^ 2 := div_nonneg hlog_nn (by positivity)
    have hnn2 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
    have hnn3 : 0 ≤ Real.log (2 * τ) / τ ^ (3 / 2 : ℝ) :=
      div_nonneg hlog_nn (Real.rpow_nonneg (by linarith) _)
    change Real.log (2 * τ) / τ ^ 2 * Real.sqrt τ = Real.log (2 * τ) / τ ^ (3 / 2 : ℝ)
    rw [hpow]
    have hsτ : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    calc (Real.log (2 * τ) / τ ^ 2) * Real.sqrt τ
      _ = (Real.log (2 * τ) / (τ * Real.sqrt τ)) * (Real.sqrt τ / Real.sqrt τ) := by
          rw [show τ ^ 2 = (τ * Real.sqrt τ) * Real.sqrt τ by
            rw [mul_assoc, Real.mul_self_sqrt (by linarith), sq]]
          ring
      _ = Real.log (2 * τ) / (τ * Real.sqrt τ) := by rw [div_self hsτ, mul_one]

/-- Weaker large-`τ` expansion of `δ(τ, 1)` with `O(log^2(2 τ) / τ^{3/2})` error bound. -/
theorem delta_one_largeTau_logSq :
    (fun τ : ℝ ↦ delta τ 1 - (-1 + Real.pi * Real.sqrt (2 / (3 * τ)))) =O[atTop]
      fun τ ↦ Real.log (2 * τ) ^ 2 / τ ^ (3 / 2 : ℝ) := by
  have h1 : (fun τ : ℝ ↦ Real.log (2 * τ) / τ ^ (3 / 2 : ℝ)) =O[atTop]
      fun τ ↦ Real.log (2 * τ) ^ 2 / τ ^ (3 / 2 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    have hlog_ge : ∀ᶠ τ : ℝ in atTop, 1 ≤ Real.log (2 * τ) :=
      (Real.tendsto_log_atTop.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).eventually
        (eventually_ge_atTop 1)
    filter_upwards [eventually_gt_atTop (1 : ℝ), hlog_ge] with τ hτ hlog
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    have hle : Real.log (2 * τ) ≤ Real.log (2 * τ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right hle (by positivity)
  have h2 : (fun τ : ℝ ↦
      (Real.sqrt 6 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / τ ^ (3 / 2 : ℝ))) =O[atTop]
      fun τ ↦ Real.log (2 * τ) ^ 2 / τ ^ (3 / 2 : ℝ) :=
    (Asymptotics.isBigO_refl (fun τ : ℝ ↦ Real.log (2 * τ) ^ 2 / τ ^ (3 / 2 : ℝ))
      atTop).const_mul_left _
  refine ((delta_one_largeTau.trans h1).add h2).congr' (Eventually.of_forall fun τ ↦ ?_)
    EventuallyEq.rfl
  dsimp only
  ring

/-- Counterexample refuting the `O(τ^{-3/2} log(2 τ))` remainder claimed in Proposition 3
(`\\label{largetau}`): the subleading term `(√6 π / 2) * log^2(2 τ) / τ^{3/2}` grows strictly
faster than `τ^{-3/2} log(2 τ)` as `τ → +∞`. -/
theorem not_isBigO_delta_one_sub_log :
    ¬ (fun τ : ℝ ↦ delta τ 1 - (-1 + Real.pi * Real.sqrt (2 / (3 * τ)))) =O[atTop]
      fun τ ↦ τ ^ (-3 / 2 : ℝ) * Real.log (2 * τ) := by
  intro hO
  have hsub : (fun τ : ℝ ↦
      (Real.sqrt 6 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / τ ^ (3 / 2 : ℝ))) =O[atTop]
      fun τ ↦ τ ^ (-3 / 2 : ℝ) * Real.log (2 * τ) := by
    have hlog_eq : (fun τ : ℝ ↦ Real.log (2 * τ) / τ ^ (3 / 2 : ℝ)) =O[atTop]
        fun τ ↦ τ ^ (-3 / 2 : ℝ) * Real.log (2 * τ) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with τ hτ
      have hlog_nn : 0 ≤ Real.log (2 * τ) := Real.log_nonneg (by linarith)
      have hpow : τ ^ (-3 / 2 : ℝ) = (τ ^ (3 / 2 : ℝ))⁻¹ :=
        by rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg (by linarith)]
      have hpow_nn : 0 ≤ (τ ^ (3 / 2 : ℝ))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _)
      rw [hpow, Real.norm_of_nonneg (div_nonneg hlog_nn (Real.rpow_nonneg (by linarith) _)),
        Real.norm_of_nonneg (mul_nonneg hpow_nn hlog_nn), one_mul, div_eq_mul_inv, mul_comm]
    have hdiff := hO.sub (delta_one_largeTau.trans hlog_eq)
    refine hdiff.congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
    dsimp only
    ring
  have hc_pos : 0 < Real.sqrt 6 * Real.pi / 2 := by positivity
  obtain ⟨C, hC⟩ := hsub.bound
  obtain ⟨τ, hτ1, hτC, hle⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and
      ((eventually_gt_atTop (Real.exp (2 * (C + 1) / (Real.sqrt 6 * Real.pi)))).and hC)).exists
  have hτ_pos : 0 < τ := by linarith
  have hlog_pos : 0 < Real.log (2 * τ) := Real.log_pos (by linarith)
  have hpow_neg : τ ^ (-3 / 2 : ℝ) = (τ ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg hτ_pos.le]
  have hpow_pos : 0 < τ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hτ_pos _
  rw [hpow_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hle
  have h1 : (Real.sqrt 6 * Real.pi / 2) * Real.log (2 * τ) ^ 2 ≤ C * Real.log (2 * τ) := by
    have hmul := mul_le_mul_of_nonneg_right hle hpow_pos.le
    have hne : τ ^ (3 / 2 : ℝ) ≠ 0 := hpow_pos.ne'
    calc (Real.sqrt 6 * Real.pi / 2) * Real.log (2 * τ) ^ 2
      _ = ((Real.sqrt 6 * Real.pi / 2) * (Real.log (2 * τ) ^ 2 / τ ^ (3 / 2 : ℝ))) *
            τ ^ (3 / 2 : ℝ) := by field_simp [hne]
      _ ≤ (C * ((τ ^ (3 / 2 : ℝ))⁻¹ * Real.log (2 * τ))) * τ ^ (3 / 2 : ℝ) := hmul
      _ = C * Real.log (2 * τ) := by field_simp [hne]
  have h2 : (Real.sqrt 6 * Real.pi / 2) * Real.log (2 * τ) ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hlog_pos).le
    have hne : Real.log (2 * τ) ≠ 0 := hlog_pos.ne'
    calc (Real.sqrt 6 * Real.pi / 2) * Real.log (2 * τ)
      _ = ((Real.sqrt 6 * Real.pi / 2) * Real.log (2 * τ) ^ 2) * (Real.log (2 * τ))⁻¹ := by
          field_simp [hne]
      _ ≤ (C * Real.log (2 * τ)) * (Real.log (2 * τ))⁻¹ := hmul
      _ = C := by field_simp [hne]
  have hlog_gt : 2 * (C + 1) / (Real.sqrt 6 * Real.pi) < Real.log (2 * τ) := by
    have h2τ : Real.exp (2 * (C + 1) / (Real.sqrt 6 * Real.pi)) < 2 * τ := by linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h2τ
  have h3 : C + 1 < (Real.sqrt 6 * Real.pi / 2) * Real.log (2 * τ) := by
    have hne : Real.sqrt 6 * Real.pi ≠ 0 := by positivity
    calc C + 1
      _ = (Real.sqrt 6 * Real.pi / 2) * (2 * (C + 1) / (Real.sqrt 6 * Real.pi)) := by
          field_simp [hne]
      _ < (Real.sqrt 6 * Real.pi / 2) * Real.log (2 * τ) :=
          mul_lt_mul_of_pos_left hlog_gt hc_pos
  linarith

/-- Non-existence of solutions `y₁ ∈ (0, π)` to `y₁ + ρ sin y₁ = π` when `0 < ρ ≤ 1`,
confirming that the third branch of `g₀(ρ)` in `\eqref{g0}` applies strictly to `ρ > 1`
(not `ρ > 0` as misprinted in the source display). -/
theorem not_exists_saddleY1_of_le_one {ρ : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ¬ ∃ y ∈ Set.Ioo 0 Real.pi, y + ρ * Real.sin y = Real.pi := by
  rintro ⟨y, ⟨hy0, hyπ⟩, heq⟩
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 hyπ
  have hsin_lt : Real.sin y < Real.pi - y := by
    rw [← Real.sin_pi_sub]
    exact Real.sin_lt (sub_pos.mpr hyπ)
  have hmul : ρ * Real.sin y ≤ Real.sin y := by nlinarith
  linarith

end

end Papers.arxiv_2504_04992
