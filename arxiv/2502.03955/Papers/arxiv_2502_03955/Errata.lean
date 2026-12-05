module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rod Halburd, Risto Korhonen, Yan Liu,
   Techheang Meng, "On the extension of analytic solutions of first-order difference equations",
   arXiv:2502.03955, https://arxiv.org/abs/2502.03955, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130336. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2502_03955.StripBanach
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic

/-!
# Counterexamples on Canonical Carriers for Source Statement Refinements

This module establishes explicit counterexamples on canonical carriers (`RatFunc ℂ`,
`TauCeti.RiemannSurface.MeromorphicFunction ℂ`, `Complex.exp`, `leftPow`, `negStrip`, and
`posStrip`) under standard Lean axioms, accompanying the refined hypotheses and asymptotic
expansions proved in the companion modules of `Papers.arxiv_2502_03955`:

1. **Parabolic rational difference equation of multiplicity `m ≥ 2`**: for
   `R(w) = w + w^3` at the fixed point `γ = 0` (`m = 2`, `R'(0) = 1`, `R''(0) = 0`,
   `R'''(0) = 6`), no global meromorphic solution `y` of `y(z + 1) = R(y(z))` admits the
   expansion `-(1 / 2) / y(z)^2 = z + β z^{1/2} + W(z)` with `‖W(z)‖ ≤ ‖z‖^{-1/2}` on a left
   half-strip `negStrip ρ 1`, because the `3 / (4 Y)` residue term forces a logarithmic shift.
2. **Contracting-multiplier non-autonomous difference equation and Taylor bound**:
   - The filter `stripPosFilter σ ⊓ 𝓟 (negStrip ρ σ)` is `⊥`, and even on the right half-strip
     `posStrip 1 1` with `λ = 1 / 2`, `ν = 1 / 4`, and entire coefficient
     `b₁(z) = (1 / 10) exp(-2z)` satisfying `‖b₁(z)‖ ≤ (1 / 4)^{‖z‖}`, a concrete asymptotic
     parameter `α` forces a pole at `z = 2 ∈ posStrip 1 1`, showing that the existence domain
     `posStrip ρ' σ` must allow `ρ' ≥ ρ` to depend on `α`, while backward telescoping sums
     diverge for `‖λ‖ < 1`.
   - For `λ = 2`, `ν = 1 / 2`, and `a₃(z) = (1 / 4) exp(z)` (with `a₂ = 0`, `b₁ = 0`), the
     Taylor coefficient `c₃(z) = a₃(z)` decays as `O(ν^{‖z‖})` rather than `O(ν^{2 ‖z‖})`.
3. **Horizontal Mahler strip bounds and exponential pre-images**:
   - At `z = (29 / 10) i`, `z.im` lies strictly between `log₂(3π / 2)` and `log₂(5π / 2)` while
     `‖exp(-2^z)‖ > 1` (the strip boundaries scale by `1 / log 2` rather than `log₂`).
   - At `λ = 1 / 2`, `r̂ = 1 / 4`, and `z = log(1 / 4) / log(1 / 2) + 2πi`, `(1 / 2)^z ≠ 1 / 4`
     (the imaginary period of `z ↦ λ^z` is `2πi / log λ`).

## Source correspondence

- `HalburdKLM.tex:172-185, 521-558` (`th2.1`, `\eqref{eq2.3}`):
  `errata_th2_1_eq2_3_no_meromorphic_solution`, `errata_th2_1_eq2_3_counterexample`.
- `HalburdKLM.tex:201-211, 947, 1093-1119` (`th2.3`, `\eqref{eq2222}`, Sec. 5):
  `stripPosFilter_inf_principal_negStrip_eq_bot`,
  `errata_th2_3_posStrip_fixed_rho_counterexample`, `errata_sec5_backward_series_not_summable`,
  `errata_eq2222_counterexample_negStrip`, `errata_eq2222_meromorphic_counterexample`.
- `HalburdKLM.tex:619, 900`: `errata_mahler_strip_zero_arg_neg`,
  `errata_mahler_strip_counterexample`, `errata_rHat_preimage_counterexample`,
  `errata_rHat_preimage_repaired`.
-/

public section

namespace Papers.arxiv_2502_03955

open Complex Filter Metric Set Topology
open scoped BoundedContinuousFunction Manifold OnePoint

section ElementaryLogExpBounds

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := two_lt_exp_one
  have h2 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
  simpa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] using h2

private lemma log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp (by positivity)).mpr two_lt_exp_one

private lemma log_four_lt_two : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by positivity)).mpr four_lt_exp_two

private lemma three_fifths_lt_log_two : (3 / 5 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h1 : (4 / 5 : ℝ) < Real.exp (-(1 / 5 : ℝ)) := by
    have := Real.add_one_lt_exp (show (-(1 / 5 : ℝ)) ≠ 0 by norm_num)
    linarith
  have hpos : 0 < Real.exp (1 / 5 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 5 : ℝ) < 5 / 4 := by
    rw [Real.exp_neg] at h1
    have hmul : (4 / 5 : ℝ) * Real.exp (1 / 5 : ℝ) < 1 := by
      calc (4 / 5 : ℝ) * Real.exp (1 / 5 : ℝ)
          < (Real.exp (1 / 5 : ℝ))⁻¹ * Real.exp (1 / 5 : ℝ) :=
            mul_lt_mul_of_pos_right h1 hpos
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have hcube : Real.exp (3 / 5 : ℝ) = Real.exp (1 / 5 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hcube]
  have h3 : Real.exp (1 / 5 : ℝ) ^ 3 < (5 / 4 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h2 hpos.le (by decide)
  linarith [show (5 / 4 : ℝ) ^ 3 = 125 / 64 by norm_num]

private lemma exp_one_lt_twenty_seven_eighths : Real.exp 1 < 27 / 8 := by
  have h1 : (2 / 3 : ℝ) < Real.exp (-(1 / 3 : ℝ)) := by
    have := Real.add_one_lt_exp (show (-(1 / 3 : ℝ)) ≠ 0 by norm_num)
    linarith
  have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
  have h2 : Real.exp (1 / 3 : ℝ) < 3 / 2 := by
    rw [Real.exp_neg] at h1
    have hmul : (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) < 1 := by
      calc (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ)
          < (Real.exp (1 / 3 : ℝ))⁻¹ * Real.exp (1 / 3 : ℝ) :=
            mul_lt_mul_of_pos_right h1 hpos
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have hcube : Real.exp 1 = Real.exp (1 / 3 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hcube]
  have h3 : Real.exp (1 / 3 : ℝ) ^ 3 < (3 / 2 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h2 hpos.le (by decide)
  linarith [show (3 / 2 : ℝ) ^ 3 = 27 / 8 by norm_num]

end ElementaryLogExpBounds

section CounterexampleParabolicMultiplicityTwo

/-- The rational function $R(w) = w + w^3$ in `RatFunc ℂ`, having a parabolic fixed point of
multiplicity $m = 2$ at $\gamma = 0$. -/
noncomputable def errataCubicRatFunc : RatFunc ℂ :=
  RatFunc.X + RatFunc.X ^ 3

/-- Definitional unfolding of `errataCubicRatFunc`. -/
theorem errataCubicRatFunc_def :
    errataCubicRatFunc = (RatFunc.X + RatFunc.X ^ 3 : RatFunc ℂ) := by
  rw [errataCubicRatFunc]

private lemma errataCubicRatFunc_eq_algebraMap :
    errataCubicRatFunc =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X + Polynomial.X ^ 3) := by
  rw [errataCubicRatFunc_def, map_add, map_pow, RatFunc.algebraMap_X]

/-- Pointwise evaluation of `errataCubicRatFunc` via `ValueDistribution.evalRatFunc`. -/
@[simp, grind =]
theorem errataCubicRatFunc_evalRatFunc (z : ℂ) :
    ValueDistribution.evalRatFunc errataCubicRatFunc z = z + z ^ 3 := by
  rw [errataCubicRatFunc_eq_algebraMap, ValueDistribution.evalRatFunc_algebraMap]
  simp

/-- The denominator of `errataCubicRatFunc` does not vanish at `0`. -/
theorem errataCubicRatFunc_denom_eval_zero_ne_zero :
    errataCubicRatFunc.denom.eval 0 ≠ 0 := by
  rw [errataCubicRatFunc_eq_algebraMap, RatFunc.denom_algebraMap]
  simp

/-- The origin `0` is a fixed point of `errataCubicRatFunc`. -/
theorem errataCubicRatFunc_eval_zero :
    errataCubicRatFunc.eval (RingHom.id ℂ) 0 = 0 := by
  rw [RatFunc.eval, Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map,
    Polynomial.map_id, Polynomial.map_id, ← ValueDistribution.evalRatFunc_def,
    errataCubicRatFunc_evalRatFunc]
  ring

private lemma errataCubic_deriv_eq :
    deriv (ValueDistribution.evalRatFunc errataCubicRatFunc) = fun z : ℂ ↦ 1 + 3 * z ^ 2 := by
  ext z
  have hfn : ValueDistribution.evalRatFunc errataCubicRatFunc = fun w : ℂ ↦ w + w ^ 3 :=
    funext errataCubicRatFunc_evalRatFunc
  rw [hfn]
  have hd : HasDerivAt (fun w : ℂ ↦ w + w ^ 3) (1 + 3 * z ^ 2) z := by
    simpa using (hasDerivAt_id z).fun_add (hasDerivAt_pow 3 z)
  exact hd.deriv

private lemma errataCubic_iteratedDeriv_two_eq :
    iteratedDeriv 2 (ValueDistribution.evalRatFunc errataCubicRatFunc) = fun z : ℂ ↦ 6 * z := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, errataCubic_deriv_eq]
  ext z
  have hd : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + 3 * w ^ 2) (0 + 3 * (2 * z ^ 1)) z :=
    (hasDerivAt_const z (1 : ℂ)).fun_add ((hasDerivAt_pow 2 z).const_mul 3)
  rw [hd.deriv]
  ring

/-- The multiplier of `errataCubicRatFunc` at the fixed point `0` equals `1`. -/
theorem errataCubicRatFunc_deriv_zero :
    deriv (ValueDistribution.evalRatFunc errataCubicRatFunc) 0 = 1 := by
  rw [errataCubic_deriv_eq]
  ring

/-- The second derivative of `errataCubicRatFunc` at `0` vanishes. -/
theorem errataCubicRatFunc_iteratedDeriv_two_zero :
    iteratedDeriv 2 (ValueDistribution.evalRatFunc errataCubicRatFunc) 0 = 0 := by
  rw [errataCubic_iteratedDeriv_two_eq]
  ring

/-- The third derivative of `errataCubicRatFunc` at `0` equals `6`. -/
theorem errataCubicRatFunc_iteratedDeriv_three_zero :
    iteratedDeriv 3 (ValueDistribution.evalRatFunc errataCubicRatFunc) 0 = 6 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, errataCubic_iteratedDeriv_two_eq]
  have hd : HasDerivAt (fun w : ℂ ↦ (6 : ℂ) * w) (6 * 1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_mul 6
  rw [hd.deriv]
  ring

/-- The third derivative of `errataCubicRatFunc` at `0` is nonzero. -/
theorem errataCubicRatFunc_iteratedDeriv_three_zero_ne_zero :
    iteratedDeriv 3 (ValueDistribution.evalRatFunc errataCubicRatFunc) 0 ≠ 0 := by
  rw [errataCubicRatFunc_iteratedDeriv_three_zero]
  norm_num

private lemma ratFuncEquiv_errataCubic_apply_coe (u : ℂ) :
    TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv errataCubicRatFunc (u : OnePoint ℂ) =
      ((u + u ^ 3 : ℂ) : OnePoint ℂ) := by
  rw [errataCubicRatFunc_eq_algebraMap,
    TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv_algebraMap,
    TauCeti.RiemannSurface.MeromorphicFunction.aeval_coordinate_apply_coe]
  simp

private lemma leftPow_half_neg_real {x : ℝ} (hx : 0 < x) :
    leftPow (-(x : ℂ)) (1 / 2) = (Real.sqrt x : ℂ) * Complex.I := by
  rw [leftPow_def, leftLog_def, neg_neg, ← Complex.ofReal_log hx.le]
  have hexp_arg : (1 / 2 : ℂ) * ((Real.log x : ℂ) + Complex.I * Real.pi) =
      ((Real.log x / 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
  have hcos : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hsqrt : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    ring_nf
  rw [hcos, hsin, hsqrt]
  ring

private lemma transformed_cubic_step_eq {u Y : ℂ} (hu : u ≠ 0)
    (hY : -(1 / 2 : ℂ) / u ^ 2 = Y) (hY_half : Y - (1 / 2 : ℂ) ≠ 0) :
    -(1 / 2 : ℂ) / (u + u ^ 3) ^ 2 - Y - 1 =
      ((3 / 4 : ℂ) * Y - (1 / 4 : ℂ)) / (Y - (1 / 2 : ℂ)) ^ 2 := by
  have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hY_ne : Y ≠ 0 := by
    rw [← hY]
    exact div_ne_zero (by norm_num) hu2_ne
  have hY_mul : u ^ 2 * Y = -(1 / 2 : ℂ) := by
    rw [← hY, mul_comm, div_mul_cancel₀ _ hu2_ne]
  have h1u2 : 1 + u ^ 2 = (Y - (1 / 2 : ℂ)) / Y := by
    rw [eq_div_iff hY_ne]
    linear_combination hY_mul
  have hden2 : (Y - (1 / 2 : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hY_half
  have hu3 : (u + u ^ 3) ^ 2 = u ^ 2 * (1 + u ^ 2) ^ 2 := by ring
  have hstep : -(1 / 2 : ℂ) / (u + u ^ 3) ^ 2 = Y ^ 3 / (Y - (1 / 2 : ℂ)) ^ 2 := by
    rw [hu3, ← div_div, hY, h1u2, eq_div_iff hden2]
    rw [div_pow, div_div_eq_mul_div, div_mul_cancel₀ _ hden2]
    ring
  rw [hstep, sub_sub, sub_eq_iff_eq_add, div_eq_iff hden2]
  have hmul : (((3 / 4 : ℂ) * Y - (1 / 4 : ℂ)) / (Y - (1 / 2 : ℂ)) ^ 2 + (Y + 1)) *
      (Y - (1 / 2 : ℂ)) ^ 2 =
      ((3 / 4 : ℂ) * Y - (1 / 4 : ℂ)) + (Y + 1) * (Y - (1 / 2 : ℂ)) ^ 2 := by
    rw [add_mul, div_mul_cancel₀ _ hden2]
  rw [hmul]
  ring

private lemma transformed_cubic_step_decomp {Y : ℂ} (hY_ne : Y ≠ 0)
    (hY_half : Y - (1 / 2 : ℂ) ≠ 0) :
    ((3 / 4 : ℂ) * Y - (1 / 4 : ℂ)) / (Y - (1 / 2 : ℂ)) ^ 2 =
      (3 / 4 : ℂ) / Y + (2 * Y - (3 / 4 : ℂ)) / (4 * Y * (Y - (1 / 2 : ℂ)) ^ 2) := by
  have hden2 : (Y - (1 / 2 : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hY_half
  have hden : 4 * Y * (Y - (1 / 2 : ℂ)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hY_ne) hden2
  apply (mul_left_inj' hden).mp
  have hlhs : ((3 / 4 : ℂ) * Y - (1 / 4 : ℂ)) / (Y - (1 / 2 : ℂ)) ^ 2 *
      (4 * Y * (Y - (1 / 2 : ℂ)) ^ 2) =
      ((3 / 4 : ℂ) * Y - (1 / 4 : ℂ)) * (4 * Y) := by
    rw [mul_comm (4 * Y) _, ← mul_assoc, div_mul_cancel₀ _ hden2]
  have hrhs1 : (3 / 4 : ℂ) / Y * (4 * Y * (Y - (1 / 2 : ℂ)) ^ 2) =
      3 * (Y - (1 / 2 : ℂ)) ^ 2 := by
    calc (3 / 4 : ℂ) / Y * (4 * Y * (Y - (1 / 2 : ℂ)) ^ 2)
        = ((3 / 4 : ℂ) / Y * Y) * (4 * (Y - (1 / 2 : ℂ)) ^ 2) := by ring
      _ = (3 / 4 : ℂ) * (4 * (Y - (1 / 2 : ℂ)) ^ 2) := by rw [div_mul_cancel₀ _ hY_ne]
      _ = 3 * (Y - (1 / 2 : ℂ)) ^ 2 := by ring
  rw [hlhs, add_mul, hrhs1, div_mul_cancel₀ _ hden]
  ring

private lemma norm_transformed_cubic_step_le {Y : ℂ} (hY : 8 ≤ ‖Y‖) :
    ‖((3 / 4 : ℂ) * Y - (1 / 4 : ℂ)) / (Y - (1 / 2 : ℂ)) ^ 2‖ ≤ 4 / ‖Y‖ := by
  have hY_pos : 0 < ‖Y‖ := by linarith
  have hnum : ‖(3 / 4 : ℂ) * Y - (1 / 4 : ℂ)‖ ≤ ‖Y‖ := by
    have h1 : ‖(3 / 4 : ℂ) * Y - (1 / 4 : ℂ)‖ ≤ ‖(3 / 4 : ℂ) * Y‖ + ‖(1 / 4 : ℂ)‖ :=
      norm_sub_le _ _
    have h2 : ‖(3 / 4 : ℂ) * Y‖ = (3 / 4 : ℝ) * ‖Y‖ := by
      rw [norm_mul, show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num]
    have h3 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    linarith
  have hden1 : (1 / 2 : ℝ) * ‖Y‖ ≤ ‖Y - (1 / 2 : ℂ)‖ := by
    have h1 : ‖Y‖ - ‖(1 / 2 : ℂ)‖ ≤ ‖Y - (1 / 2 : ℂ)‖ := norm_sub_norm_le Y (1 / 2 : ℂ)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hden2 : (1 / 4 : ℝ) * ‖Y‖ ^ 2 ≤ ‖(Y - (1 / 2 : ℂ)) ^ 2‖ := by
    rw [norm_pow]
    nlinarith
  rw [norm_div]
  have hden_pos : 0 < ‖(Y - (1 / 2 : ℂ)) ^ 2‖ := by nlinarith
  calc ‖(3 / 4 : ℂ) * Y - (1 / 4 : ℂ)‖ / ‖(Y - (1 / 2 : ℂ)) ^ 2‖
      ≤ ‖Y‖ / ((1 / 4 : ℝ) * ‖Y‖ ^ 2) := by
        exact div_le_div₀ hY_pos.le hnum (by positivity) hden2
    _ = 4 / ‖Y‖ := by
        field_simp [hY_pos.ne']

private lemma norm_transformed_cubic_rem_le {Y : ℂ} (hY : 8 ≤ ‖Y‖) :
    ‖(2 * Y - (3 / 4 : ℂ)) / (4 * Y * (Y - (1 / 2 : ℂ)) ^ 2)‖ ≤ 3 / ‖Y‖ ^ 2 := by
  have hY_pos : 0 < ‖Y‖ := by linarith
  have hnum : ‖2 * Y - (3 / 4 : ℂ)‖ ≤ 3 * ‖Y‖ := by
    have h1 : ‖2 * Y - (3 / 4 : ℂ)‖ ≤ ‖(2 : ℂ) * Y‖ + ‖(3 / 4 : ℂ)‖ := norm_sub_le _ _
    have h2 : ‖(2 : ℂ) * Y‖ = 2 * ‖Y‖ := by rw [norm_mul, Complex.norm_ofNat]
    have h3 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
    linarith
  have hden1 : (1 / 2 : ℝ) * ‖Y‖ ≤ ‖Y - (1 / 2 : ℂ)‖ := by
    have h1 : ‖Y‖ - ‖(1 / 2 : ℂ)‖ ≤ ‖Y - (1 / 2 : ℂ)‖ := norm_sub_norm_le Y (1 / 2 : ℂ)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hden : ‖Y‖ ^ 3 ≤ ‖4 * Y * (Y - (1 / 2 : ℂ)) ^ 2‖ := by
    rw [norm_mul, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hsq : (1 / 4 : ℝ) * ‖Y‖ ^ 2 ≤ ‖Y - (1 / 2 : ℂ)‖ ^ 2 := by nlinarith
    nlinarith
  rw [norm_div]
  calc ‖2 * Y - (3 / 4 : ℂ)‖ / ‖4 * Y * (Y - (1 / 2 : ℂ)) ^ 2‖
      ≤ (3 * ‖Y‖) / ‖Y‖ ^ 3 := div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 3 / ‖Y‖ ^ 2 := by
        field_simp [hY_pos.ne']

/-- No global meromorphic solution of $y(z + 1) = y(z) + y(z)^3$ admits an asymptotic expansion
of the form $-(1 / 2) / y(z)^2 = z + \beta z^{1 / 2} + W(z)$ with $\|W(z)\| \le \|z\|^{-1 / 2}$
on a left half-strip `negStrip ρ 1`. -/
theorem errata_th2_1_eq2_3_no_meromorphic_solution :
    ¬ ∃ (ρ : ℝ) (β : ℂ) (y : TauCeti.RiemannSurface.MeromorphicFunction ℂ) (W : ℂ → ℂ),
      0 < ρ ∧
      (∀ z : ℂ,
        y (z + 1) =
          TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv errataCubicRatFunc (y z)) ∧
      (∀ z ∈ negStrip ρ 1,
        -(1 / 2 : ℂ) / (y.finitePart z) ^ 2 = z + β * leftPow z (1 / 2) + W z ∧
          ‖W z‖ ≤ ‖z‖ ^ (-1 + (1 / 2 : ℝ))) := by
  rintro ⟨ρ, β, y, W, hρ, hy_eq, hy_asymp⟩
  let Y : ℂ → ℂ := fun z ↦ -(1 / 2 : ℂ) / (y.finitePart z) ^ 2
  by_cases hβ : β = 0
  · let N : ℕ := max (Nat.ceil ρ + 4) 100
    have hN_ge_100 : (100 : ℝ) ≤ N := by exact_mod_cast le_max_right (Nat.ceil ρ + 4) 100
    have hN_gt_ρ : ρ + 1 < N := by
      have h1 : ρ ≤ Nat.ceil ρ := Nat.le_ceil ρ
      have h2 : (Nat.ceil ρ + 4 : ℝ) ≤ N := by exact_mod_cast le_max_left (Nat.ceil ρ + 4) 100
      linarith
    have hN_pos : (0 : ℝ) < N := by linarith
    let x : ℕ → ℝ := fun k ↦ 2 * (N : ℝ) - (k : ℝ)
    let z : ℕ → ℂ := fun k ↦ -((x k : ℝ) : ℂ)
    have hx_bounds : ∀ k ≤ N, (N : ℝ) ≤ x k ∧ x k ≤ 2 * (N : ℝ) := fun k hk ↦ by
      have hk_r : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
      dsimp [x]
      exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    have hz_mem : ∀ k ≤ N, z k ∈ negStrip ρ 1 := fun k hk ↦ by
      rw [mem_negStrip_iff]
      have hxb := hx_bounds k hk
      simp only [z, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        neg_zero, abs_zero]
      exact ⟨by linarith [hxb.1], zero_lt_one⟩
    have hz_norm : ∀ k ≤ N, ‖z k‖ = x k := fun k hk ↦ by
      have hxb := hx_bounds k hk
      have hxpos : 0 < x k := by linarith
      simp [z, abs_of_pos hxpos]
    have hW_le : ∀ k ≤ N, ‖W (z k)‖ ≤ (Real.sqrt N)⁻¹ := fun k hk ↦ by
      have hW1 := (hy_asymp (z k) (hz_mem k hk)).2
      rw [hz_norm k hk, show (-1 : ℝ) + (1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num] at hW1
      have hxb := hx_bounds k hk
      have hxpos : 0 < x k := by linarith
      have hrpow : (x k) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hN_pos hxb.1 (by norm_num)
      have hsqrt_inv : (N : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt N)⁻¹ := by
        rw [Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow]
      exact hW1.trans (hsqrt_inv ▸ hrpow)
    have hsqrt_N_ge : 10 ≤ Real.sqrt N := by
      have h10 : (10 : ℝ) = Real.sqrt 100 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      rw [h10]
      exact Real.sqrt_le_sqrt hN_ge_100
    have hW_le_fifth : ∀ k ≤ N, ‖W (z k)‖ ≤ 1 / 10 := fun k hk ↦ by
      refine (hW_le k hk).trans ?_
      have hpos10 : (0 : ℝ) < 10 := by norm_num
      simpa [one_div] using inv_anti₀ hpos10 hsqrt_N_ge
    have hY_val : ∀ k ≤ N, Y (z k) = z k + W (z k) := fun k hk ↦ by
      simpa [Y, hβ] using (hy_asymp (z k) (hz_mem k hk)).1
    have hY_norm_ge : ∀ k ≤ N, x k / 2 ≤ ‖Y (z k)‖ ∧ 8 ≤ ‖Y (z k)‖ := fun k hk ↦ by
      have hxb := hx_bounds k hk
      have h1 : ‖z k‖ - ‖W (z k)‖ ≤ ‖z k + W (z k)‖ := by
        simpa using norm_sub_norm_le (z k) (-W (z k))
      rw [← hY_val k hk, hz_norm k hk] at h1
      have hw10 := hW_le_fifth k hk
      exact ⟨by linarith, by linarith⟩
    have hstep_k : ∀ k < N,
        Y (z (k + 1)) - Y (z k) - 1 =
          (3 / 4 : ℂ) / z k +
            ((-(3 : ℂ) * W (z k)) / (4 * Y (z k) * z k) +
              (2 * Y (z k) - (3 / 4 : ℂ)) / (4 * Y (z k) * (Y (z k) - (1 / 2 : ℂ)) ^ 2)) := by
      intro k hk
      have hk_le : k ≤ N := hk.le
      have hY8 : 8 ≤ ‖Y (z k)‖ := (hY_norm_ge k hk_le).2
      have hY_ne : Y (z k) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hY8; linarith
      have hY_half : Y (z k) - (1 / 2 : ℂ) ≠ 0 := by
        intro h0
        have hEq : Y (z k) = 1 / 2 := sub_eq_zero.mp h0
        have hn : ‖Y (z k)‖ = 1 / 2 := by rw [hEq]; norm_num
        linarith
      have hu_ne : y.finitePart (z k) ≠ 0 := by
        intro hu0
        apply hY_ne
        simp [Y, hu0]
      have hy_fin : y (z k) ≠ ∞ := fun hinf ↦
        hu_ne (TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_infty hinf)
      have hzk1 : z (k + 1) = z k + 1 := by
        simp [z, x, Nat.cast_add, Nat.cast_one]
        ring
      have hy_next : y.finitePart (z (k + 1)) = y.finitePart (z k) + y.finitePart (z k) ^ 3 := by
        rw [hzk1]
        have hcoe : (y.finitePart (z k) : OnePoint ℂ) = y (z k) :=
          TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart hy_fin
        have heq1 : y (z k + 1) =
            ((y.finitePart (z k) + y.finitePart (z k) ^ 3 : ℂ) : OnePoint ℂ) := by
          rw [hy_eq (z k), ← hcoe, ratFuncEquiv_errataCubic_apply_coe]
        exact TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe heq1
      have htr := transformed_cubic_step_eq hu_ne (rfl : -(1 / 2 : ℂ) / y.finitePart (z k) ^ 2 =
        Y (z k)) hY_half
      have hdec := transformed_cubic_step_decomp hY_ne hY_half
      have hzk_ne : z k ≠ 0 := by
        intro hz0
        have := hz_norm k hk_le
        rw [hz0, norm_zero] at this
        linarith [(hx_bounds k hk_le).1]
      have hdiff_z : (3 / 4 : ℂ) / Y (z k) =
          (3 / 4 : ℂ) / z k + (-(3 : ℂ) * W (z k)) / (4 * Y (z k) * z k) := by
        have hYW : z k - Y (z k) = -W (z k) := by linear_combination -(hY_val k hk_le)
        calc (3 / 4 : ℂ) / Y (z k)
            = (3 / 4 : ℂ) / z k + (3 * (z k - Y (z k))) / (4 * Y (z k) * z k) := by
              field_simp [hY_ne, hzk_ne]
              ring
          _ = (3 / 4 : ℂ) / z k + (-(3 : ℂ) * W (z k)) / (4 * Y (z k) * z k) := by
              rw [hYW]
              ring
      dsimp [Y] at htr ⊢
      rw [hy_next, htr, hdec, hdiff_z]
      ring
    let rem : ℕ → ℂ := fun k ↦
      (-(3 : ℂ) * W (z k)) / (4 * Y (z k) * z k) +
        (2 * Y (z k) - (3 / 4 : ℂ)) / (4 * Y (z k) * (Y (z k) - (1 / 2 : ℂ)) ^ 2)
    have hrem_le : ∀ k < N, ‖rem k‖ ≤ 14 / (N : ℝ) ^ 2 := by
      intro k hk
      have hk_le : k ≤ N := hk.le
      have hxb := hx_bounds k hk_le
      have hYb := hY_norm_ge k hk_le
      have hY_ge_N2 : (N : ℝ) / 2 ≤ ‖Y (z k)‖ := by linarith
      have h1 : ‖(-(3 : ℂ) * W (z k)) / (4 * Y (z k) * z k)‖ ≤ 2 / (N : ℝ) ^ 2 := by
        rw [norm_div, norm_mul, norm_mul, norm_mul, show ‖(-(3 : ℂ))‖ = 3 by norm_num,
          show ‖(4 : ℂ)‖ = 4 by norm_num, hz_norm k hk_le]
        have hnum : 3 * ‖W (z k)‖ ≤ 2 := by linarith [hW_le_fifth k hk_le]
        have hden : (N : ℝ) ^ 2 ≤ 4 * ‖Y (z k)‖ * x k := by nlinarith
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      have h2 : ‖(2 * Y (z k) - (3 / 4 : ℂ)) / (4 * Y (z k) * (Y (z k) - (1 / 2 : ℂ)) ^ 2)‖ ≤
          12 / (N : ℝ) ^ 2 := by
        refine (norm_transformed_cubic_rem_le hYb.2).trans ?_
        have hsq : ((N : ℝ) / 2) ^ 2 ≤ ‖Y (z k)‖ ^ 2 := by nlinarith
        calc 3 / ‖Y (z k)‖ ^ 2 ≤ 3 / ((N : ℝ) / 2) ^ 2 :=
              div_le_div₀ (by positivity) le_rfl (by positivity) hsq
          _ = 12 / (N : ℝ) ^ 2 := by ring
      calc ‖rem k‖
          ≤ ‖(-(3 : ℂ) * W (z k)) / (4 * Y (z k) * z k)‖ +
              ‖(2 * Y (z k) - (3 / 4 : ℂ)) / (4 * Y (z k) * (Y (z k) - (1 / 2 : ℂ)) ^ 2)‖ :=
            norm_add_le _ _
        _ ≤ 2 / (N : ℝ) ^ 2 + 12 / (N : ℝ) ^ 2 := add_le_add h1 h2
        _ = 14 / (N : ℝ) ^ 2 := by ring
    have htel : ∑ k ∈ Finset.range N, (Y (z (k + 1)) - Y (z k) - 1) = W (z N) - W (z 0) := by
      have hs1 : ∑ k ∈ Finset.range N, (Y (z (k + 1)) - Y (z k) - 1) =
          (∑ k ∈ Finset.range N, (Y (z (k + 1)) - Y (z k))) - (N : ℂ) := by
        rw [Finset.sum_sub_distrib]
        simp
      rw [hs1, Finset.sum_range_sub (fun k ↦ Y (z k)) N, hY_val N le_rfl,
        hY_val 0 (Nat.zero_le N)]
      simp [z, x]
      ring
    have hsum_eq : W (z N) - W (z 0) =
        (∑ k ∈ Finset.range N, (3 / 4 : ℂ) / z k) + ∑ k ∈ Finset.range N, rem k := by
      rw [← htel, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact hstep_k k (Finset.mem_range.mp hk)
    have hmain_norm : (3 / 8 : ℝ) ≤ ‖∑ k ∈ Finset.range N, (3 / 4 : ℂ) / z k‖ := by
      have hreal : ∑ k ∈ Finset.range N, (3 / 4 : ℂ) / z k =
          -((∑ k ∈ Finset.range N, (3 / 4 : ℝ) / x k : ℝ) : ℂ) := by
        simp only [z, Complex.ofReal_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
      rw [hreal, norm_neg, Complex.norm_real]
      have hsum_ge : (3 / 8 : ℝ) ≤ ∑ k ∈ Finset.range N, (3 / 4 : ℝ) / x k := by
        have hterm : ∀ k ∈ Finset.range N, (3 / 4 : ℝ) / (2 * N) ≤ (3 / 4 : ℝ) / x k := by
          intro k hk
          have hk_le : k ≤ N := (Finset.mem_range.mp hk).le
          have hxb := hx_bounds k hk_le
          exact div_le_div₀ (by positivity) le_rfl (by linarith) hxb.2
        calc (3 / 8 : ℝ) = (N : ℝ) * ((3 / 4 : ℝ) / (2 * N)) := by
              field_simp [hN_pos.ne']
              ring
          _ = ∑ _k ∈ Finset.range N, (3 / 4 : ℝ) / (2 * N) := by simp
          _ ≤ ∑ k ∈ Finset.range N, (3 / 4 : ℝ) / x k := Finset.sum_le_sum hterm
      exact hsum_ge.trans (le_abs_self _)
    have hrem_sum : ‖∑ k ∈ Finset.range N, rem k‖ ≤ 7 / 50 := by
      calc ‖∑ k ∈ Finset.range N, rem k‖
          ≤ ∑ k ∈ Finset.range N, ‖rem k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, (14 / (N : ℝ) ^ 2) :=
            Finset.sum_le_sum fun k hk ↦ hrem_le k (Finset.mem_range.mp hk)
        _ = 14 / (N : ℝ) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hN_pos.ne']
        _ ≤ 14 / 100 := div_le_div₀ (by positivity) le_rfl (by positivity) hN_ge_100
        _ = 7 / 50 := by norm_num
    have hlhs_le : ‖W (z N) - W (z 0)‖ ≤ 1 / 5 := by
      calc ‖W (z N) - W (z 0)‖
          ≤ ‖W (z N)‖ + ‖W (z 0)‖ := norm_sub_le _ _
        _ ≤ 1 / 10 + 1 / 10 := add_le_add (hW_le_fifth N le_rfl) (hW_le_fifth 0 (Nat.zero_le N))
        _ = 1 / 5 := by norm_num
    have htri : ‖∑ k ∈ Finset.range N, (3 / 4 : ℂ) / z k‖ ≤
        ‖W (z N) - W (z 0)‖ + ‖∑ k ∈ Finset.range N, rem k‖ := by
      have heq : ∑ k ∈ Finset.range N, (3 / 4 : ℂ) / z k =
          (W (z N) - W (z 0)) - ∑ k ∈ Finset.range N, rem k := by
        linear_combination hsum_eq.symm
      rw [heq]
      exact norm_sub_le _ _
    linarith
  · have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
    let R_bound : ℝ := max (ρ + 4) ((26 / ‖β‖ + 8 * ‖β‖ + 4) ^ 2)
    let N : ℕ := max (Nat.ceil R_bound + 1) 16
    have hN_gt_R : R_bound < N := by
      have h1 : R_bound ≤ Nat.ceil R_bound := Nat.le_ceil R_bound
      have h2 : (Nat.ceil R_bound + 1 : ℝ) ≤ N := by
        exact_mod_cast le_max_left (Nat.ceil R_bound + 1) 16
      linarith
    have hN_ge_16 : (16 : ℝ) ≤ N := by exact_mod_cast le_max_right (Nat.ceil R_bound + 1) 16
    have hN_gt_ρ : ρ + 1 < N := by linarith [le_max_left (ρ + 4) ((26 / ‖β‖ + 8 * ‖β‖ + 4) ^ 2)]
    have hN_pos : (0 : ℝ) < N := by linarith
    have hsqrt_gt : 26 / ‖β‖ + 8 * ‖β‖ + 4 < Real.sqrt N := by
      have hsq : (26 / ‖β‖ + 8 * ‖β‖ + 4) ^ 2 < N :=
        lt_of_le_of_lt (le_max_right _ _) hN_gt_R
      have hnn : 0 ≤ 26 / ‖β‖ + 8 * ‖β‖ + 4 := by positivity
      calc 26 / ‖β‖ + 8 * ‖β‖ + 4
          = Real.sqrt ((26 / ‖β‖ + 8 * ‖β‖ + 4) ^ 2) := (Real.sqrt_sq hnn).symm
        _ < Real.sqrt N := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    let x : ℕ → ℝ := fun k ↦ 2 * (N : ℝ) - (k : ℝ)
    let z : ℕ → ℂ := fun k ↦ -((x k : ℝ) : ℂ)
    have hx_bounds : ∀ k ≤ N, (N : ℝ) ≤ x k ∧ x k ≤ 2 * (N : ℝ) := fun k hk ↦ by
      have hk_r : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
      dsimp [x]
      exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    have hz_mem : ∀ k ≤ N, z k ∈ negStrip ρ 1 := fun k hk ↦ by
      rw [mem_negStrip_iff]
      have hxb := hx_bounds k hk
      simp only [z, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        neg_zero, abs_zero]
      exact ⟨by linarith [hxb.1], zero_lt_one⟩
    have hz_norm : ∀ k ≤ N, ‖z k‖ = x k := fun k hk ↦ by
      have hxpos : 0 < x k := by linarith [(hx_bounds k hk).1]
      simp [z, abs_of_pos hxpos]
    have hW_le_one : ∀ k ≤ N, ‖W (z k)‖ ≤ 1 := fun k hk ↦ by
      have hW1 := (hy_asymp (z k) (hz_mem k hk)).2
      rw [hz_norm k hk, show (-1 : ℝ) + (1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num] at hW1
      have hxb := hx_bounds k hk
      refine hW1.trans ?_
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hY_val : ∀ k ≤ N, Y (z k) = z k + β * leftPow (z k) (1 / 2) + W (z k) := fun k hk ↦
      (hy_asymp (z k) (hz_mem k hk)).1
    have hY_ge8 : ∀ k ≤ N, 8 ≤ ‖Y (z k)‖ ∧ (N : ℝ) / 2 ≤ ‖Y (z k)‖ := fun k hk ↦ by
      have hxb := hx_bounds k hk
      have hxpos : 0 < x k := by linarith
      have hpow_norm : ‖β * leftPow (z k) (1 / 2)‖ ≤ (N : ℝ) / 4 := by
        rw [norm_mul, leftPow_half_neg_real hxpos, norm_mul, Complex.norm_real, Complex.norm_I,
          mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq2 : Real.sqrt (x k) ≤ 2 * Real.sqrt N := by
          have hsq4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
          calc Real.sqrt (x k) ≤ Real.sqrt (2 * N) := Real.sqrt_le_sqrt hxb.2
            _ ≤ Real.sqrt (4 * N) := Real.sqrt_le_sqrt (by linarith)
            _ = 2 * Real.sqrt N := by
                rw [Real.sqrt_mul (by norm_num), hsq4]
        have hβN : 8 * ‖β‖ < Real.sqrt N := by
          have : 0 ≤ 26 / ‖β‖ := by positivity
          linarith
        have hmul : 8 * ‖β‖ * Real.sqrt N ≤ N := by
          have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
          nlinarith [Real.sqrt_nonneg N]
        nlinarith [Real.sqrt_nonneg (x k)]
      have htri : ‖z k‖ - ‖β * leftPow (z k) (1 / 2) + W (z k)‖ ≤
          ‖z k + (β * leftPow (z k) (1 / 2) + W (z k))‖ := by
        have h := norm_sub_le (z k + (β * leftPow (z k) (1 / 2) + W (z k)))
          (β * leftPow (z k) (1 / 2) + W (z k))
        rw [add_sub_cancel_right] at h
        linarith
      have hsum_bw : ‖β * leftPow (z k) (1 / 2) + W (z k)‖ ≤ (N : ℝ) / 4 + 1 :=
        (norm_add_le _ _).trans (add_le_add hpow_norm (hW_le_one k hk))
      have hY_rew : z k + (β * leftPow (z k) (1 / 2) + W (z k)) = Y (z k) := by
        rw [← add_assoc, ← hY_val k hk]
      rw [hY_rew, hz_norm k hk] at htri
      exact ⟨by linarith, by linarith⟩
    have hstep_norm : ∀ k < N, ‖Y (z (k + 1)) - Y (z k) - 1‖ ≤ 8 / (N : ℝ) := by
      intro k hk
      have hk_le : k ≤ N := hk.le
      have hYb := hY_ge8 k hk_le
      have hY_ne : Y (z k) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hYb; linarith [hYb.1]
      have hY_half : Y (z k) - (1 / 2 : ℂ) ≠ 0 := by
        intro h0
        have hEq : Y (z k) = 1 / 2 := sub_eq_zero.mp h0
        have hn : ‖Y (z k)‖ = 1 / 2 := by rw [hEq]; norm_num
        linarith [hYb.1]
      have hu_ne : y.finitePart (z k) ≠ 0 := by
        intro hu0
        apply hY_ne
        simp [Y, hu0]
      have hy_fin : y (z k) ≠ ∞ := fun hinf ↦
        hu_ne (TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_infty hinf)
      have hzk1 : z (k + 1) = z k + 1 := by
        simp [z, x, Nat.cast_add, Nat.cast_one]
        ring
      have hy_next : y.finitePart (z (k + 1)) = y.finitePart (z k) + y.finitePart (z k) ^ 3 := by
        rw [hzk1]
        have hcoe : (y.finitePart (z k) : OnePoint ℂ) = y (z k) :=
          TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart hy_fin
        have heq1 : y (z k + 1) =
            ((y.finitePart (z k) + y.finitePart (z k) ^ 3 : ℂ) : OnePoint ℂ) := by
          rw [hy_eq (z k), ← hcoe, ratFuncEquiv_errataCubic_apply_coe]
        exact TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe heq1
      have htr := transformed_cubic_step_eq hu_ne
        (rfl : -(1 / 2 : ℂ) / y.finitePart (z k) ^ 2 = Y (z k)) hY_half
      dsimp [Y] at htr ⊢
      rw [hy_next, htr]
      calc ‖((3 / 4 : ℂ) * Y (z k) - (1 / 4 : ℂ)) / (Y (z k) - (1 / 2 : ℂ)) ^ 2‖
          ≤ 4 / ‖Y (z k)‖ := norm_transformed_cubic_step_le hYb.1
        _ ≤ 4 / ((N : ℝ) / 2) := div_le_div₀ (by positivity) le_rfl (by positivity) hYb.2
        _ = 8 / (N : ℝ) := by ring
    have hsum_le_8 : ‖∑ k ∈ Finset.range N, (Y (z (k + 1)) - Y (z k) - 1)‖ ≤ 8 := by
      calc ‖∑ k ∈ Finset.range N, (Y (z (k + 1)) - Y (z k) - 1)‖
          ≤ ∑ k ∈ Finset.range N, ‖Y (z (k + 1)) - Y (z k) - 1‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, (8 / (N : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ hstep_norm k (Finset.mem_range.mp hk)
        _ = 8 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hN_pos.ne']
    have htel : ∑ k ∈ Finset.range N, (Y (z (k + 1)) - Y (z k) - 1) =
        β * (leftPow (z N) (1 / 2) - leftPow (z 0) (1 / 2)) + (W (z N) - W (z 0)) := by
      have hs1 : ∑ k ∈ Finset.range N, (Y (z (k + 1)) - Y (z k) - 1) =
          (∑ k ∈ Finset.range N, (Y (z (k + 1)) - Y (z k))) - (N : ℂ) := by
        rw [Finset.sum_sub_distrib]
        simp
      rw [hs1, Finset.sum_range_sub (fun k ↦ Y (z k)) N, hY_val N le_rfl,
        hY_val 0 (Nat.zero_le N)]
      simp [z, x]
      ring
    have hxN : x N = N := by dsimp [x]; ring
    have hx0 : x 0 = 2 * N := by dsimp [x]; ring
    have hpow_diff : leftPow (z N) (1 / 2) - leftPow (z 0) (1 / 2) =
        (((1 - Real.sqrt 2) * Real.sqrt N : ℝ) : ℂ) * Complex.I := by
      have h1 : leftPow (z N) (1 / 2) = (Real.sqrt N : ℂ) * Complex.I := by
        simpa [z, hxN] using leftPow_half_neg_real hN_pos
      have h2 : leftPow (z 0) (1 / 2) = (Real.sqrt (2 * N) : ℂ) * Complex.I := by
        simpa [z, hx0] using leftPow_half_neg_real (by positivity : (0 : ℝ) < 2 * N)
      rw [h1, h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      ring
    have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [show (7 / 5 : ℝ) = Real.sqrt ((7 / 5) ^ 2) by
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hmain_lb : (2 / 5 : ℝ) * ‖β‖ * Real.sqrt N ≤
        ‖β * (leftPow (z N) (1 / 2) - leftPow (z 0) (1 / 2))‖ := by
      rw [hpow_diff, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hN_pos)]
      have habs : |1 - Real.sqrt 2| = Real.sqrt 2 - 1 := by
        rw [abs_of_neg (by linarith)]
        ring
      rw [habs]
      have hprod_nn : 0 ≤ ‖β‖ * Real.sqrt N := by positivity
      calc (2 / 5 : ℝ) * ‖β‖ * Real.sqrt N
          = (2 / 5 : ℝ) * (‖β‖ * Real.sqrt N) := by ring
        _ ≤ (Real.sqrt 2 - 1) * (‖β‖ * Real.sqrt N) :=
            mul_le_mul_of_nonneg_right (by linarith) hprod_nn
        _ = ‖β‖ * ((Real.sqrt 2 - 1) * Real.sqrt N) := by ring
    have hW_diff_le : ‖W (z N) - W (z 0)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hW_le_one N le_rfl, hW_le_one 0 (Nat.zero_le N)])
    have htri : ‖β * (leftPow (z N) (1 / 2) - leftPow (z 0) (1 / 2))‖ ≤
        ‖∑ k ∈ Finset.range N, (Y (z (k + 1)) - Y (z k) - 1)‖ + ‖W (z N) - W (z 0)‖ := by
      have heq : β * (leftPow (z N) (1 / 2) - leftPow (z 0) (1 / 2)) =
          (∑ k ∈ Finset.range N, (Y (z (k + 1)) - Y (z k) - 1)) - (W (z N) - W (z 0)) := by
        linear_combination htel.symm
      rw [heq]
      exact norm_sub_le _ _
    have hβ_sqrt_gt : 26 < ‖β‖ * Real.sqrt N := by
      have h1 : 26 / ‖β‖ < Real.sqrt N := by
        have : 0 ≤ 8 * ‖β‖ + 4 := by positivity
        linarith
      calc (26 : ℝ) = ‖β‖ * (26 / ‖β‖) := (mul_div_cancel₀ 26 hβ_pos.ne').symm
        _ < ‖β‖ * Real.sqrt N := mul_lt_mul_of_pos_left h1 hβ_pos
    linarith

/-- Pointwise refutation on `negStrip ρ 1` for any global meromorphic solution of
$y(z + 1) = y(z) + y(z)^3$ with finite nonzero values on `negStrip ρ 1`. -/
theorem errata_th2_1_eq2_3_counterexample (ρ : ℝ) (hρ : 0 < ρ) (β : ℂ)
    (y : TauCeti.RiemannSurface.MeromorphicFunction ℂ) (W : ℂ → ℂ)
    (hy_eq : ∀ z : ℂ,
      y (z + 1) =
        TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv errataCubicRatFunc (y z)) :
    ¬ (∀ z ∈ negStrip ρ 1,
      y z ≠ ∞ ∧ y.finitePart z ≠ 0 ∧
        -(1 / 2 : ℂ) / (y.finitePart z) ^ 2 = z + β * leftPow z (1 / 2) + W z ∧
        ‖W z‖ ≤ ‖z‖ ^ (-1 + (1 / 2 : ℝ))) := by
  intro h
  exact errata_th2_1_eq2_3_no_meromorphic_solution
    ⟨ρ, β, y, W, hρ, hy_eq, fun z hz ↦ ⟨(h z hz).2.2.1, (h z hz).2.2.2⟩⟩

end CounterexampleParabolicMultiplicityTwo

section CounterexampleContractingMultiplierAndTaylorBound

private lemma analyticAt_const_cpow {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ c ^ w) z := by
  have hfn : (fun w : ℂ ↦ c ^ w) = fun w : ℂ ↦ Complex.exp (Complex.log c * w) :=
    funext fun w ↦ Complex.cpow_def_of_ne_zero hc w
  rw [hfn]
  exact (analyticAt_const.mul analyticAt_id).cexp

/-- The right-strip asymptotic filter `stripPosFilter σ` and the principal filter of a left
half-strip `negStrip ρ σ` have trivial intersection `⊥`. -/
theorem stripPosFilter_inf_principal_negStrip_eq_bot (ρ σ : ℝ) :
    stripPosFilter σ ⊓ Filter.principal (negStrip ρ σ) = ⊥ := by
  rw [Filter.inf_principal_eq_bot]
  have hmem : {z : ℂ | -ρ ≤ z.re} ∈ stripPosFilter σ := by
    rw [stripPosFilter_def]
    refine Filter.mem_inf_of_left ?_
    exact Filter.preimage_mem_comap (Filter.Ici_mem_atTop (-ρ))
  filter_upwards [hmem] with z hz hz_neg
  exact not_lt_of_ge hz (mem_negStrip_iff.mp hz_neg).1

/-- Because `stripPosFilter 1 ⊓ 𝓟 (negStrip ρ 1) = ⊥`, distinct analytic solutions of
$y(z + 1) = (1 / 2) y(z)$ on `negStrip ρ 1` vacuously satisfy the same asymptotic condition along
`stripPosFilter 1 ⊓ 𝓟 (negStrip ρ 1)`. -/
theorem errata_th2_3_negStrip_limit_vacuous_nonunique (ρ : ℝ) :
    ∃ y₁ y₂ : ℂ → ℂ,
      AnalyticOnNhd ℂ y₁ (negStrip ρ 1) ∧
      AnalyticOnNhd ℂ y₂ (negStrip ρ 1) ∧
      (∀ z ∈ negStrip ρ 1, y₁ (z + 1) = (1 / 2 : ℂ) * y₁ z) ∧
      (∀ z ∈ negStrip ρ 1, y₂ (z + 1) = (1 / 2 : ℂ) * y₂ z) ∧
      Tendsto (fun z ↦ y₁ z * (1 / 2 : ℂ) ^ (-z))
        (stripPosFilter 1 ⊓ Filter.principal (negStrip ρ 1)) (𝓝 0) ∧
      Tendsto (fun z ↦ y₂ z * (1 / 2 : ℂ) ^ (-z))
        (stripPosFilter 1 ⊓ Filter.principal (negStrip ρ 1)) (𝓝 0) ∧
      ¬ Set.EqOn y₁ y₂ (negStrip ρ 1) := by
  refine ⟨fun _ ↦ 0, fun z ↦ (1 / 2 : ℂ) ^ z,
    fun _ _ ↦ analyticAt_const,
    fun z _ ↦ analyticAt_const_cpow (by norm_num) z,
    fun _ _ ↦ by ring,
    fun z _ ↦ ?_,
    by simp [stripPosFilter_inf_principal_negStrip_eq_bot],
    by simp [stripPosFilter_inf_principal_negStrip_eq_bot],
    ?_⟩
  · dsimp only
    rw [Complex.cpow_add _ _ (by norm_num : (1 / 2 : ℂ) ≠ 0), Complex.cpow_one, mul_comm]
  · intro heq
    obtain ⟨z₀, hz₀⟩ := nonempty_negStrip (ρ := ρ) (σ := 1) zero_lt_one
    have h0 : (0 : ℂ) = (1 / 2 : ℂ) ^ z₀ := heq hz₀
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)) h0.symm

/-- Entire scalar coefficient $b_1(z) = (1 / 10) \exp(-2 z)$ used on `posStrip 1 1`. -/
noncomputable def errataPosStripCoeffFun (z : ℂ) : ℂ :=
  (1 / 10 : ℂ) * Complex.exp (-2 * z)

/-- Definitional unfolding of `errataPosStripCoeffFun`. -/
theorem errataPosStripCoeffFun_def :
    errataPosStripCoeffFun = fun z : ℂ ↦ (1 / 10 : ℂ) * Complex.exp (-2 * z) := by
  ext z; rw [errataPosStripCoeffFun]

/-- Pointwise evaluation of `errataPosStripCoeffFun`. -/
@[simp, grind =]
theorem errataPosStripCoeffFun_apply (z : ℂ) :
    errataPosStripCoeffFun z = (1 / 10 : ℂ) * Complex.exp (-2 * z) := by
  rw [errataPosStripCoeffFun]

private lemma differentiable_errataPosStripCoeffFun :
    Differentiable ℂ errataPosStripCoeffFun := by
  rw [errataPosStripCoeffFun_def]
  exact ((differentiable_id.const_mul (-2 : ℂ)).cexp).const_mul (1 / 10 : ℂ)

/-- Meromorphicity of `errataPosStripCoeffFun` at every point of `ℂ`. -/
theorem meromorphicAt_errataPosStripCoeffFun (z : ℂ) :
    TauCeti.RiemannSurface.MeromorphicAt errataPosStripCoeffFun z :=
  TauCeti.RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt
    (Filter.Eventually.of_forall fun w ↦
      (differentiable_errataPosStripCoeffFun w).mdifferentiableAt)

/-- Global meromorphic coefficient representing $b_1(z) = (1 / 10) \exp(-2 z)$ in
`TauCeti.RiemannSurface.MeromorphicFunction ℂ`. -/
noncomputable def errataPosStripCoeff : TauCeti.RiemannSurface.MeromorphicFunction ℂ :=
  TauCeti.RiemannSurface.MeromorphicFunction.ofMeromorphic meromorphicAt_errataPosStripCoeffFun

/-- Definitional unfolding of `errataPosStripCoeff`. -/
theorem errataPosStripCoeff_def :
    errataPosStripCoeff =
      TauCeti.RiemannSurface.MeromorphicFunction.ofMeromorphic
        meromorphicAt_errataPosStripCoeffFun := by
  rw [errataPosStripCoeff]

/-- Pointwise value of `errataPosStripCoeff` on `ℂ`. -/
@[simp, grind =]
theorem errataPosStripCoeff_apply (z : ℂ) :
    errataPosStripCoeff z = (errataPosStripCoeffFun z : OnePoint ℂ) := by
  rw [errataPosStripCoeff_def]
  exact TauCeti.RiemannSurface.MeromorphicFunction.ofMeromorphic_apply_of_continuousAt
    (hh := meromorphicAt_errataPosStripCoeffFun)
    differentiable_errataPosStripCoeffFun.continuous.continuousAt

/-- Finite part of `errataPosStripCoeff` on `ℂ`. -/
@[simp, grind =]
theorem errataPosStripCoeff_finitePart (z : ℂ) :
    errataPosStripCoeff.finitePart z = errataPosStripCoeffFun z :=
  TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (errataPosStripCoeff_apply z)

/-- On the entire right half-strip `posStrip 1 1`, `errataPosStripCoeff` is finite and satisfies
$\|b_1(z)\| \le (1 / 4)^{\|z\|}$. -/
theorem errataPosStripCoeff_bound :
    ∀ z ∈ posStrip 1 1,
      errataPosStripCoeff z ≠ ∞ ∧
        ‖errataPosStripCoeff.finitePart z‖ ≤ (1 / 4 : ℝ) ^ ‖z‖ := by
  intro z hz
  refine ⟨by simp, ?_⟩
  rw [errataPosStripCoeff_finitePart, errataPosStripCoeffFun_apply, norm_mul,
    show ‖(1 / 10 : ℂ)‖ = 1 / 10 by norm_num, Complex.norm_exp]
  rw [mem_posStrip_iff] at hz
  have hre : (-2 * z).re = -2 * z.re := by simp
  rw [hre]
  have hz_norm_le : ‖z‖ ≤ z.re + 1 := by
    have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have h2 : |z.re| = z.re := abs_of_pos (by linarith [hz.1])
    linarith [hz.2]
  have hpow_mono : (1 / 4 : ℝ) ^ (z.re + 1) ≤ (1 / 4 : ℝ) ^ ‖z‖ :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hz_norm_le
  refine le_trans ?_ hpow_mono
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
  have hlog14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
    rw [one_div, Real.log_inv]
  rw [hlog14]
  have ht : 0 < z.re - 1 := by linarith [hz.1]
  have hexp_lhs : (1 / 10 : ℝ) * Real.exp (-2 * z.re) =
      ((1 / 10 : ℝ) * Real.exp (-2)) * Real.exp (-2 * (z.re - 1)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hexp_rhs : Real.exp (-Real.log 4 * (z.re + 1)) =
      (1 / 16 : ℝ) * Real.exp (-Real.log 4 * (z.re - 1)) := by
    have h2log : -Real.log 4 * (z.re + 1) = -2 * Real.log 4 + (-Real.log 4 * (z.re - 1)) := by
      ring
    have hexp2log : Real.exp (-2 * Real.log 4) = 1 / 16 := by
      have h4 : Real.exp (-2 * Real.log 4) = (Real.exp (Real.log 4)) ^ (-2 : ℤ) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        ring_nf
      rw [h4, Real.exp_log (by positivity)]
      norm_num
    rw [h2log, Real.exp_add, hexp2log]
  rw [hexp_lhs, hexp_rhs]
  have hc1 : (1 / 10 : ℝ) * Real.exp (-2) ≤ 1 / 16 := by
    have he2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg]
      have h4 := four_lt_exp_two
      have hp : 0 < Real.exp 2 := Real.exp_pos 2
      exact (inv_lt_comm₀ hp (by positivity)).mpr (by simpa [one_div] using h4)
    linarith
  have hc2 : Real.exp (-2 * (z.re - 1)) ≤ Real.exp (-Real.log 4 * (z.re - 1)) :=
    Real.exp_le_exp.mpr (by nlinarith [log_four_lt_two])
  exact mul_le_mul hc1 hc2 (by positivity) (by positivity)

private lemma half_cpow_neg_eq_two_cpow (z : ℂ) :
    (1 / 2 : ℂ) ^ (-z) = (2 : ℂ) ^ z := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num)]
  have hlog12 : Complex.log (1 / 2 : ℂ) = -Complex.log (2 : ℂ) := by
    have h1 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    have h2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [← h1, ← h2, ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity),
      one_div, Real.log_inv, Complex.ofReal_neg]
  rw [hlog12]
  ring_nf

private lemma no_analytic_solution_on_posStrip_one :
    ∃ α : ℂ, α ≠ 0 ∧
      ¬ ∃ y : ℂ → ℂ,
        AnalyticOnNhd ℂ y (posStrip 1 1) ∧
        (∀ z ∈ posStrip 1 1,
          y (z + 1) = (1 / 2 : ℂ) * y z / (1 + errataPosStripCoeff.finitePart z * y z)) ∧
        Tendsto (fun z ↦ y z * (1 / 2 : ℂ) ^ (-z)) (stripPosFilter 1) (𝓝 α) := by
  have h2_sub_ne : (2 : ℂ) - Complex.exp (-2) ≠ 0 := by
    have hreal : ((2 - Real.exp (-2) : ℝ) : ℂ) = (2 : ℂ) - Complex.exp (-2) := by
      push_cast
      ring_nf
    rw [← hreal, Complex.ofReal_ne_zero]
    have he2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg]
      have hp : 0 < Real.exp 2 := Real.exp_pos 2
      exact (inv_lt_comm₀ hp (by positivity)).mpr (by simpa [one_div] using four_lt_exp_two)
    linarith
  let c : ℂ := -1 / (5 * (2 - Complex.exp (-2)))
  have hc_ne : c ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) h2_sub_ne)
  have hc_eq : c * Complex.exp (-2) = 2 * c + (1 / 5 : ℂ) := by
    dsimp [c]
    field_simp [h2_sub_ne]
    ring
  let α : ℂ := -4 / (c * Complex.exp (-4))
  have hα_ne : α ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero hc_ne (Complex.exp_ne_zero (-4)))
  refine ⟨α, hα_ne, ?_⟩
  rintro ⟨y, hy_an, hy_eq, hy_lim⟩
  let Q : ℂ → ℂ := fun z ↦ α⁻¹ * (2 : ℂ) ^ z + c * Complex.exp (-2 * z)
  have hQ_an : AnalyticOnNhd ℂ Q (posStrip 1 1) := by
    intro z _
    dsimp [Q]
    exact (analyticAt_const.mul (analyticAt_const_cpow (by norm_num : (2 : ℂ) ≠ 0) z)).add
      (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp))
  have hQ_step : ∀ z : ℂ, Q (z + 1) = 2 * Q z + (1 / 5 : ℂ) * Complex.exp (-2 * z) := by
    intro z
    dsimp [Q]
    rw [Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one,
      show -2 * (z + 1) = -2 * z + (-2) by ring, Complex.exp_add]
    linear_combination Complex.exp (-2 * z) * hc_eq
  have hQ2 : Q 2 = 0 := by
    dsimp [Q, α]
    have h2pow : (2 : ℂ) ^ (2 : ℂ) = 4 := by
      simpa using (Complex.cpow_natCast (2 : ℂ) 2).trans (by norm_num)
    rw [h2pow, show (-2 : ℂ) * 2 = -4 by norm_num]
    have hexp4_ne : Complex.exp (-4 : ℂ) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hc_ne, hexp4_ne]
    ring
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα_ne
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ :=
    (tendsto_stripPosFilter_iff.mp hy_lim) (Metric.ball α (‖α‖ / 2))
      (Metric.ball_mem_nhds α (half_pos hα_pos))
  let ρ' : ℝ := max 1 ρ₁
  have hy_ne : ∀ z ∈ posStrip ρ' 1, y z ≠ 0 := by
    intro z hz hy0
    have hz₁ : z ∈ posStrip ρ₁ 1 := posStrip_mono (le_max_right 1 ρ₁) le_rfl hz
    have hb := Metric.mem_ball.mp (hρ₁ z hz₁)
    rw [hy0, zero_mul, dist_zero_left] at hb
    linarith
  let D : ℂ → ℂ := fun z ↦ (y z)⁻¹ - Q z
  have hD_step : ∀ z ∈ posStrip ρ' 1, D (z + 1) = 2 * D z := by
    intro z hz
    have hz11 : z ∈ posStrip 1 1 := posStrip_mono (le_max_left 1 ρ₁) le_rfl hz
    have hz_add1 : z + 1 ∈ posStrip ρ' 1 := by
      simpa using add_nat_mem_posStrip hz 1
    have hyz_ne : y z ≠ 0 := hy_ne z hz
    have hyz1_ne : y (z + 1) ≠ 0 := hy_ne (z + 1) hz_add1
    have hstep := hy_eq z hz11
    rw [errataPosStripCoeff_finitePart, errataPosStripCoeffFun_apply] at hstep
    have hden_ne : 1 + (1 / 10 : ℂ) * Complex.exp (-2 * z) * y z ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hstep
      exact hyz1_ne hstep
    have hinv : (y (z + 1))⁻¹ = 2 * (y z)⁻¹ + (1 / 5 : ℂ) * Complex.exp (-2 * z) := by
      rw [hstep, inv_div]
      field_simp [hyz_ne]
      ring
    dsimp [D]
    rw [hinv, hQ_step z]
    ring
  have hD_iter : ∀ z ∈ posStrip ρ' 1, ∀ k : ℕ, D (z + k) = (2 : ℂ) ^ k * D z := by
    intro z hz k
    induction k with
    | zero => simp
    | succ k ih =>
      have hzk : z + k ∈ posStrip ρ' 1 := add_nat_mem_posStrip hz k
      rw [Nat.cast_succ, ← add_assoc, hD_step (z + k) hzk, ih, pow_succ']
      ring
  have hD_zero : ∀ z ∈ posStrip ρ' 1, D z = 0 := by
    intro z hz
    have hz_re_pos : 0 < z.re := by
      rw [mem_posStrip_iff] at hz
      linarith [le_max_left 1 ρ₁, hz.1]
    have ht_strip : Tendsto (fun k : ℕ ↦ z + (k : ℂ)) atTop (stripPosFilter 1) := by
      rw [stripPosFilter_def, Filter.tendsto_inf]
      refine ⟨?_, Filter.tendsto_principal.mpr ?_⟩
      · rw [Filter.tendsto_comap_iff]
        have hfn : (Complex.re ∘ fun k : ℕ ↦ z + (k : ℂ)) = fun k : ℕ ↦ z.re + (k : ℝ) := by
          ext k; simp
        rw [hfn]
        exact Filter.tendsto_atTop_add_const_left atTop z.re tendsto_natCast_atTop_atTop
      · refine Filter.Eventually.of_forall fun k ↦ ?_
        rw [mem_horizStrip_iff]
        simpa using (mem_posStrip_iff.mp hz).2
    have hlim_prod : Tendsto (fun k : ℕ ↦ y (z + k) * (2 : ℂ) ^ (z + (k : ℂ))) atTop (𝓝 α) := by
      simpa only [Function.comp_def, half_cpow_neg_eq_two_cpow] using hy_lim.comp ht_strip
    have hlim_inv : Tendsto (fun k : ℕ ↦ (y (z + k) * (2 : ℂ) ^ (z + (k : ℂ)))⁻¹)
        atTop (𝓝 α⁻¹) := hlim_prod.inv₀ hα_ne
    have hlim_exp : Tendsto (fun k : ℕ ↦ c * Complex.exp (-2 * (z + k)) /
        (2 : ℂ) ^ (z + (k : ℂ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k : ℕ ↦
          (‖c‖ / (2 : ℝ) ^ z.re) * (1 / 2 : ℝ) ^ k) (fun k ↦ ?_) ?_
      · have hnorm2 : ‖(2 : ℂ) ^ (z + (k : ℂ))‖ = (2 : ℝ) ^ (z + (k : ℂ)).re := by
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
            Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 2)]
        rw [norm_div, norm_mul, Complex.norm_exp, hnorm2]
        have hexp_le : Real.exp ((-2 * (z + (k : ℂ))).re) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have hre_calc : (-2 * (z + (k : ℂ))).re = -2 * (z.re + (k : ℝ)) := by simp
          rw [hre_calc]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have hden_eq : (2 : ℝ) ^ (z + (k : ℂ)).re = (2 : ℝ) ^ z.re * (2 : ℝ) ^ k := by
          simp only [Complex.add_re, Complex.natCast_re,
            Real.rpow_add (by positivity : (0 : ℝ) < 2), Real.rpow_natCast]
        rw [hden_eq]
        calc ‖c‖ * Real.exp ((-2 * (z + (k : ℂ))).re) / ((2 : ℝ) ^ z.re * (2 : ℝ) ^ k)
            ≤ ‖c‖ * 1 / ((2 : ℝ) ^ z.re * (2 : ℝ) ^ k) := by
              gcongr
          _ = (‖c‖ / (2 : ℝ) ^ z.re) * (1 / 2 : ℝ) ^ k := by
              rw [one_div_pow]
              ring
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (‖c‖ / (2 : ℝ) ^ z.re)
    have hconst_lim : Tendsto (fun _k : ℕ ↦ D z / (2 : ℂ) ^ z) atTop (𝓝 0) := by
      have hdiff := (hlim_inv.sub (tendsto_const_nhds (x := α⁻¹))).sub hlim_exp
      simp only [sub_self] at hdiff
      refine hdiff.congr fun k ↦ ?_
      have h2zk_ne : (2 : ℂ) ^ (z + (k : ℂ)) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
      have h2k_ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have h2z_ne : (2 : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
      have h2_split : (2 : ℂ) ^ (z + (k : ℂ)) = (2 : ℂ) ^ z * (2 : ℂ) ^ k := by
        rw [Complex.cpow_add _ _ (by norm_num), Complex.cpow_natCast]
      have hyzk_ne : y (z + k) ≠ 0 := hy_ne (z + k) (add_nat_mem_posStrip hz k)
      have hcalc : (y (z + k) * (2 : ℂ) ^ (z + (k : ℂ)))⁻¹ - α⁻¹ -
          c * Complex.exp (-2 * (z + k)) / (2 : ℂ) ^ (z + (k : ℂ)) =
          D (z + k) / (2 : ℂ) ^ (z + (k : ℂ)) := by
        dsimp [D, Q]
        rw [mul_inv]
        field_simp [h2zk_ne, hyzk_ne]
        ring
      rw [hcalc, hD_iter z hz k, h2_split]
      field_simp [h2k_ne, h2z_ne]
    have hdiv0 : D z / (2 : ℂ) ^ z = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_lim
    exact (div_eq_zero_iff.mp hdiv0).resolve_right
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
  let F : ℂ → ℂ := fun z ↦ y z * Q z - 1
  have hF_an : AnalyticOnNhd ℂ F (posStrip 1 1) :=
    (hy_an.mul hQ_an).sub fun _ _ ↦ analyticAt_const
  let z₀ : ℂ := ((ρ' + 1 : ℝ) : ℂ)
  have hz₀_ρ' : z₀ ∈ posStrip ρ' 1 := by
    rw [mem_posStrip_iff]
    simp [z₀, zero_lt_one]
  have hz₀_1 : z₀ ∈ posStrip 1 1 := posStrip_mono (le_max_left 1 ρ₁) le_rfl hz₀_ρ'
  have hF_ev0 : F =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(isOpen_posStrip ρ' 1).mem_nhds hz₀_ρ'] with z hz
    have hDz : (y z)⁻¹ = Q z := sub_eq_zero.mp (hD_zero z hz)
    change y z * Q z - 1 = 0
    rw [← hDz, mul_inv_cancel₀ (hy_ne z hz), sub_self]
  have hF_zero_all : Set.EqOn F 0 (posStrip 1 1) :=
    hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_posStrip 1 1) hz₀_1
      hF_ev0
  have h2_mem : (2 : ℂ) ∈ posStrip 1 1 := by
    rw [mem_posStrip_iff]
    norm_num
  have hF2 : F 2 = 0 := hF_zero_all h2_mem
  dsimp [F] at hF2
  rw [hQ2, mul_zero, zero_sub] at hF2
  exact one_ne_zero (neg_eq_zero.mp hF2)

/-- On the right half-strip `posStrip 1 1` with $\lambda = 1 / 2$, $\nu = 1 / 4$, and
`errataPosStripCoeff`, there exists $\alpha \in \mathbb{C}$ for which no analytic solution on all
of `posStrip 1 1` satisfies the difference equation and the right-strip asymptotic limit. -/
theorem errata_th2_3_posStrip_fixed_rho_counterexample :
    ∃ α : ℂ,
      ¬ ∃ y : ℂ → ℂ,
        AnalyticOnNhd ℂ y (posStrip 1 1) ∧
        (∀ z ∈ posStrip 1 1, 1 + errataPosStripCoeff.finitePart z * y z ≠ 0) ∧
        (∀ z ∈ posStrip 1 1,
          y (z + 1) = (1 / 2 : ℂ) * y z / (1 + errataPosStripCoeff.finitePart z * y z)) ∧
        Tendsto (fun z ↦ y z * (1 / 2 : ℂ) ^ (-z)) (stripPosFilter 1) (𝓝 α) := by
  obtain ⟨α, _, hno⟩ := no_analytic_solution_on_posStrip_one
  exact ⟨α, fun ⟨y, h1, _, h3, h4⟩ ↦ hno ⟨y, h1, h3, h4⟩⟩

/-- For $\lambda = 1 / 2$ ($0 < \|\lambda\| < 1$) and constant $w \equiv 1$, the backward
series $\sum_{k=0}^{\infty} (1 / 2)^{2 - (k + 1) - 1}$ is not summable. -/
theorem errata_sec5_backward_series_not_summable :
    ¬ Summable (fun k : ℕ ↦ (1 / 2 : ℂ) ^ ((2 : ℂ) - ((k + 1 : ℕ) : ℂ) - 1)) := by
  intro hs
  have ht0 := hs.tendsto_cofinite_zero.mono_left Nat.cofinite_eq_atTop.symm.le
  have hnorm0 : Tendsto (fun k : ℕ ↦
      ‖(1 / 2 : ℂ) ^ ((2 : ℂ) - ((k + 1 : ℕ) : ℂ) - 1)‖) atTop (𝓝 0) := by
    simpa using ht0.norm
  have hge1 : ∀ k : ℕ, 1 ≤ ‖(1 / 2 : ℂ) ^ ((2 : ℂ) - ((k + 1 : ℕ) : ℂ) - 1)‖ := by
    intro k
    have hexp : (2 : ℂ) - ((k + 1 : ℕ) : ℂ) - 1 = -(k : ℂ) := by
      push_cast
      ring
    rw [hexp, half_cpow_neg_eq_two_cpow, Complex.cpow_natCast, norm_pow, Complex.norm_ofNat]
    exact one_le_pow₀ (by norm_num)
  have hle0 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hnorm0 (Filter.Eventually.of_forall hge1)
  linarith

/-- At $z = -4 \in \mathrm{negStrip}\ 3\ 1$ with $\lambda = 2$, $\nu = 1 / 2$, $j = 3$, and
$c_3(z) = a_3(z)$ of norm $(1 / 2)^{\|z\|}$, the bound
$\|c_3(z)\| \le \|\lambda\| \cdot 2^{3 - 1} \cdot \nu^{(3 - 1) \|z\|}$ fails because
$1 / 16 > 1 / 32$. -/
theorem errata_eq2222_counterexample_negStrip :
    (-4 : ℂ) ∈ negStrip 3 1 ∧
      (2 : ℝ) * 2 ^ (3 - 1) * (1 / 2 : ℝ) ^ ((3 - 1 : ℝ) * ‖(-4 : ℂ)‖) <
        ‖(((1 / 2 : ℝ) ^ ‖(-4 : ℂ)‖ : ℝ) : ℂ)‖ := by
  refine ⟨?_, ?_⟩
  · rw [mem_negStrip_iff]
    norm_num
  · have hn : ‖(-4 : ℂ)‖ = 4 := by norm_num
    rw [hn, Complex.norm_real]
    norm_num

private lemma differentiable_errataEq2222Fun :
    Differentiable ℂ (fun z : ℂ ↦ (1 / 4 : ℂ) * Complex.exp z) :=
  Complex.differentiable_exp.const_mul (1 / 4 : ℂ)

/-- Meromorphicity of $z \mapsto (1 / 4) \exp(z)$ at every point of `ℂ`. -/
theorem meromorphicAt_errataEq2222Fun (z : ℂ) :
    TauCeti.RiemannSurface.MeromorphicAt (fun w : ℂ ↦ (1 / 4 : ℂ) * Complex.exp w) z :=
  TauCeti.RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt
    (Filter.Eventually.of_forall fun w ↦
      (differentiable_errataEq2222Fun w).mdifferentiableAt)

/-- Global meromorphic coefficient $a_3(z) = (1 / 4) \exp(z)$ in
`TauCeti.RiemannSurface.MeromorphicFunction ℂ`. -/
noncomputable def errataEq2222Coeff : TauCeti.RiemannSurface.MeromorphicFunction ℂ :=
  TauCeti.RiemannSurface.MeromorphicFunction.ofMeromorphic meromorphicAt_errataEq2222Fun

/-- Definitional unfolding of `errataEq2222Coeff`. -/
theorem errataEq2222Coeff_def :
    errataEq2222Coeff =
      TauCeti.RiemannSurface.MeromorphicFunction.ofMeromorphic meromorphicAt_errataEq2222Fun := by
  rw [errataEq2222Coeff]

/-- Pointwise value of `errataEq2222Coeff` on `ℂ`. -/
@[simp, grind =]
theorem errataEq2222Coeff_apply (z : ℂ) :
    errataEq2222Coeff z = (((1 / 4 : ℂ) * Complex.exp z) : OnePoint ℂ) := by
  rw [errataEq2222Coeff_def]
  exact TauCeti.RiemannSurface.MeromorphicFunction.ofMeromorphic_apply_of_continuousAt
    (hh := meromorphicAt_errataEq2222Fun)
    differentiable_errataEq2222Fun.continuous.continuousAt

/-- Finite part of `errataEq2222Coeff` on `ℂ`. -/
@[simp, grind =]
theorem errataEq2222Coeff_finitePart (z : ℂ) :
    errataEq2222Coeff.finitePart z = (1 / 4 : ℂ) * Complex.exp z :=
  TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (errataEq2222Coeff_apply z)

/-- The entire coefficient $a_3(z) = (1 / 4) \exp(z)$ satisfies the left-strip decay bound
$\|a_3(z)\| \le (1 / 2)^{\|z\|}$ on `negStrip (ρ σ) σ` for every $\sigma > 0$, yet for every
$\rho > 0$ there exists $z \in \mathrm{negStrip}\ \rho\ 1$ where
$\|a_3(z)\| > \|(2 : \mathbb{C})\| \cdot 2^{3 - 1} \cdot (1 / 2)^{(3 - 1) \|z\|}$. -/
theorem errata_eq2222_meromorphic_counterexample :
    (∀ σ > 0, ∃ ρ > 0, ∀ z ∈ negStrip ρ σ,
      errataEq2222Coeff z ≠ ∞ ∧ ‖errataEq2222Coeff.finitePart z‖ ≤ (1 / 2 : ℝ) ^ ‖z‖) ∧
    (∀ ρ > 0, ∃ z ∈ negStrip ρ 1,
      ‖(2 : ℂ)‖ * 2 ^ (3 - 1) * (1 / 2 : ℝ) ^ ((3 - 1 : ℝ) * ‖z‖) <
        ‖errataEq2222Coeff.finitePart z‖) := by
  refine ⟨?_, ?_⟩
  · intro σ hσ
    have hgap : 0 < 1 - Real.log 2 := sub_pos.mpr log_two_lt_one
    let ρ : ℝ := σ * Real.log 2 / (1 - Real.log 2) + 1
    have hρ_pos : 0 < ρ := by
      have : 0 ≤ σ * Real.log 2 / (1 - Real.log 2) :=
        div_nonneg (mul_nonneg hσ.le (Real.log_nonneg (by norm_num))) hgap.le
      linarith
    refine ⟨ρ, hρ_pos, fun z hz ↦ ⟨by simp, ?_⟩⟩
    rw [errataEq2222Coeff_finitePart, norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num,
      Complex.norm_exp]
    rw [mem_negStrip_iff] at hz
    have hz_norm : ‖z‖ ≤ -z.re + σ := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      have h2 : |z.re| = -z.re := abs_of_neg (by linarith)
      linarith [hz.2]
    have hpow : (1 / 2 : ℝ) ^ (-z.re + σ) ≤ (1 / 2 : ℝ) ^ ‖z‖ :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) hz_norm
    refine le_trans ?_ hpow
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 / 2), hlog12]
    have hexp_le : Real.exp z.re ≤ Real.exp (-Real.log 2 * (-z.re + σ)) := by
      apply Real.exp_le_exp.mpr
      have hgt : σ * Real.log 2 / (1 - Real.log 2) < -z.re := by dsimp [ρ] at hz; linarith [hz.1]
      have hmul := (div_lt_iff₀ hgap).mp hgt
      linarith
    calc (1 / 4 : ℝ) * Real.exp z.re ≤ 1 * Real.exp (-Real.log 2 * (-z.re + σ)) :=
          mul_le_mul (by norm_num) hexp_le (by positivity) zero_le_one
      _ = Real.exp (-Real.log 2 * (-z.re + σ)) := one_mul _
  · intro ρ hρ
    let N : ℕ := max (Nat.ceil ρ + 1) 25
    have hN_gt_ρ : ρ < N := by
      have h1 : ρ ≤ Nat.ceil ρ := Nat.le_ceil ρ
      have h2 : (Nat.ceil ρ + 1 : ℝ) ≤ N := by exact_mod_cast le_max_left (Nat.ceil ρ + 1) 25
      linarith
    have hN_ge_25 : 25 ≤ N := le_max_right (Nat.ceil ρ + 1) 25
    refine ⟨-((N : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_negStrip_iff]
      simp [hN_gt_ρ, zero_lt_one]
    · have hnorm : ‖-((N : ℝ) : ℂ)‖ = N := by simp
      rw [hnorm, errataEq2222Coeff_finitePart, Complex.norm_ofNat, norm_mul,
        show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num, Complex.norm_exp]
      simp only [Complex.neg_re, Complex.ofReal_re]
      have hrhs_pow : (1 / 2 : ℝ) ^ ((3 - 1 : ℝ) * (N : ℝ)) = (1 / 4 : ℝ) ^ N := by
        rw [show (3 - 1 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_mul]
        norm_num
      have hexpN_eq : Real.exp (N : ℝ) = (Real.exp 1) ^ N := by simp
      rw [hrhs_pow, show (2 : ℝ) * 2 ^ (3 - 1) = 8 by norm_num, Real.exp_neg, hexpN_eq]
      have he1 : Real.exp 1 < 27 / 8 := exp_one_lt_twenty_seven_eighths
      have hratio_ge : (32 / 27 : ℝ) ^ 25 ≤ (32 / 27 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) hN_ge_25
      have h25 : (32 : ℝ) < (32 / 27 : ℝ) ^ 25 := by norm_num
      have hpow_lt : 32 * (Real.exp 1) ^ N < 4 ^ N := by
        have heN : (Real.exp 1) ^ N ≤ (27 / 8 : ℝ) ^ N :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he1.le N
        have h32 : 32 * (27 / 8 : ℝ) ^ N < 4 ^ N := by
          have hp27 : (0 : ℝ) < (27 / 8 : ℝ) ^ N := by positivity
          have hquot : (4 : ℝ) ^ N / (27 / 8 : ℝ) ^ N = (32 / 27 : ℝ) ^ N := by
            rw [← div_pow]
            norm_num
          have hgt32 : (32 : ℝ) < (4 : ℝ) ^ N / (27 / 8 : ℝ) ^ N := by
            rw [hquot]
            exact h25.trans_le hratio_ge
          exact (lt_div_iff₀ hp27).mp hgt32
        linarith
      have hexpN_pos : 0 < (Real.exp 1) ^ N := by positivity
      have h4N_pos : (0 : ℝ) < 4 ^ N := by positivity
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow]
      calc 8 * ((4 : ℝ) ^ N)⁻¹ = (8 * (Real.exp 1) ^ N) / 4 ^ N * ((Real.exp 1) ^ N)⁻¹ := by
            field_simp [hexpN_pos.ne', h4N_pos.ne']
        _ < (4 : ℝ)⁻¹ * ((Real.exp 1) ^ N)⁻¹ := by
            refine mul_lt_mul_of_pos_right ?_ (inv_pos.mpr hexpN_pos)
            rw [div_lt_iff₀ h4N_pos]
            linarith

end CounterexampleContractingMultiplierAndTaylorBound

section CounterexampleMahlerStripsAndPreimages

/-- At $n = 0$, the quantity $\frac{4 n - 1}{2} \pi$ is strictly negative. -/
theorem errata_mahler_strip_zero_arg_neg :
    ((4 * (0 : ℤ) - 1 : ℝ) / 2) * Real.pi < 0 := by
  have := Real.pi_pos
  linarith

/-- At $z = \frac{29}{10} \mathrm{i}$, $\mathrm{Im}(z)$ lies strictly in the interval
$(\log_2(3 \pi / 2), \log_2(5 \pi / 2))$, yet $\|\exp(-2^z)\| > 1$ lies strictly outside the
closed unit disc. -/
theorem errata_mahler_strip_counterexample :
    let z : ℂ := ((29 / 10 : ℝ) : ℂ) * Complex.I
    Real.log (3 * Real.pi / 2) / Real.log 2 < z.im ∧
      z.im < Real.log (5 * Real.pi / 2) / Real.log 2 ∧
      1 < ‖Complex.exp (-(2 : ℂ) ^ z)‖ := by
  dsimp only
  have hzim : (((29 / 10 : ℝ) : ℂ) * Complex.I).im = 29 / 10 := by simp
  rw [hzim]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi_gt3 : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hlog2_pos]
    have hpow10 : (3 * Real.pi / 2) ^ 10 < (2 : ℝ) ^ 29 := by
      have h1 : 3 * Real.pi / 2 < 5 := by linarith
      have h2 : (3 * Real.pi / 2) ^ 10 < (5 : ℝ) ^ 10 :=
        pow_lt_pow_left₀ h1 (by positivity) (by decide)
      linarith [show (5 : ℝ) ^ 10 < (2 : ℝ) ^ 29 by norm_num]
    have hlog10 : 10 * Real.log (3 * Real.pi / 2) < 29 * Real.log 2 := by
      have hl := Real.log_lt_log (by positivity) hpow10
      simpa [Real.log_pow] using hl
    linarith
  · rw [lt_div_iff₀ hlog2_pos]
    have hpow10 : (2 : ℝ) ^ 29 < (5 * Real.pi / 2) ^ 10 := by
      have h1 : (15 / 2 : ℝ) < 5 * Real.pi / 2 := by linarith
      have h2 : (15 / 2 : ℝ) ^ 10 < (5 * Real.pi / 2) ^ 10 :=
        pow_lt_pow_left₀ h1 (by positivity) (by decide)
      linarith [show (2 : ℝ) ^ 29 < (15 / 2 : ℝ) ^ 10 by norm_num]
    have hlog10 : 29 * Real.log 2 < 10 * Real.log (5 * Real.pi / 2) := by
      have hl := Real.log_lt_log (by positivity) hpow10
      simpa [Real.log_pow] using hl
    linarith
  · rw [Complex.norm_exp, Real.one_lt_exp_iff, Complex.neg_re, neg_pos]
    let θ : ℝ := (29 / 10 : ℝ) * Real.log 2
    have h2z : (2 : ℂ) ^ (((29 / 10 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num)]
      have hlog2_c : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2)]
      rw [hlog2_c]
      dsimp [θ]
      push_cast
      ring_nf
    have hexp_re : (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [h2z, hexp_re]
    apply Real.cos_neg_of_pi_div_two_lt_of_lt
    · dsimp [θ]; linarith [three_fifths_lt_log_two]
    · dsimp [θ]; linarith [log_two_lt_one]

/-- At $\lambda = 1 / 2$, $\hat{r} = 1 / 4$, and
$z = \frac{\log(1 / 4)}{\log(1 / 2)} + 2 \pi \mathrm{i}$, one has $(1 / 2)^z \ne 1 / 4$ because
$\log(1 / 2) = -\log 2 \notin \mathbb{Z}$. -/
theorem errata_rHat_preimage_counterexample :
    let z : ℂ := ((Real.log (1 / 4) / Real.log (1 / 2) : ℝ) : ℂ) + 2 * Real.pi * Complex.I
    (1 / 2 : ℂ) ^ z ≠ (1 / 4 : ℂ) := by
  dsimp only
  intro heq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := log_two_lt_one
  have hratio : Real.log (1 / 4 : ℝ) / Real.log (1 / 2 : ℝ) = 2 := by
    have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    have hlog12_ne : Real.log (1 / 2 : ℝ) ≠ 0 := by
      rw [one_div, Real.log_inv]
      linarith
    rw [h14, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog12_ne]
  rw [hratio, Complex.cpow_add _ _ (by norm_num : (1 / 2 : ℂ) ≠ 0)] at heq
  have hpow2 : (1 / 2 : ℂ) ^ ((2 : ℝ) : ℂ) = 1 / 4 := by
    have h2 : ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
    rw [h2, Complex.cpow_natCast]
    norm_num
  rw [hpow2] at heq
  have hexp1 : (1 / 2 : ℂ) ^ (2 * Real.pi * Complex.I) = 1 := by
    apply mul_left_cancel₀ (by norm_num : (1 / 4 : ℂ) ≠ 0)
    simpa using heq
  rw [Complex.cpow_def_of_ne_zero (by norm_num)] at hexp1
  have hlog12_c : Complex.log (1 / 2 : ℂ) = ((-Real.log 2 : ℝ) : ℂ) := by
    have h1 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [← h1, ← Complex.ofReal_log (by positivity), one_div, Real.log_inv]
  rw [hlog12_c, Complex.exp_eq_one_iff] at hexp1
  obtain ⟨k, hk⟩ := hexp1
  have hpiI_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hk_eq : ((-Real.log 2 : ℝ) : ℂ) = (k : ℂ) :=
    mul_right_cancel₀ hpiI_ne (by simpa [mul_assoc] using hk)
  have hk_real : -Real.log 2 = (k : ℝ) := Complex.ofReal_injective hk_eq
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
  have hk_lt : (k : ℝ) < (0 : ℝ) := by linarith
  have hk_int1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
  have hk_int2 : k < 0 := by exact_mod_cast hk_lt
  omega

/-- Dividing the imaginary period by $\log(1 / 2)$ restores the pre-image identity
$(1 / 2)^z = 1 / 4$ at
$z = \frac{\log(1 / 4)}{\log(1 / 2)} + \frac{2 \pi \mathrm{i}}{\log(1 / 2)}$. -/
theorem errata_rHat_preimage_repaired :
    let z : ℂ :=
      ((Real.log (1 / 4) / Real.log (1 / 2) : ℝ) : ℂ) +
        ((2 * Real.pi / Real.log (1 / 2) : ℝ) : ℂ) * Complex.I
    (1 / 2 : ℂ) ^ z = (1 / 4 : ℂ) := by
  dsimp only
  have hlog12_ne : Real.log (1 / 2 : ℝ) ≠ 0 := by
    rw [one_div, Real.log_inv]
    exact neg_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hratio : Real.log (1 / 4 : ℝ) / Real.log (1 / 2 : ℝ) = 2 := by
    have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [h14, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog12_ne]
  rw [hratio, Complex.cpow_add _ _ (by norm_num : (1 / 2 : ℂ) ≠ 0)]
  have hpow2 : (1 / 2 : ℂ) ^ ((2 : ℝ) : ℂ) = 1 / 4 := by
    have h2 : ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
    rw [h2, Complex.cpow_natCast]
    norm_num
  have hper : (1 / 2 : ℂ) ^ (((2 * Real.pi / Real.log (1 / 2) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    have hlog12_c : Complex.log (1 / 2 : ℂ) = (Real.log (1 / 2 : ℝ) : ℂ) := by
      have h1 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      rw [← h1, ← Complex.ofReal_log (by positivity)]
    rw [hlog12_c]
    have hcancel : (Real.log (1 / 2 : ℝ) : ℂ) *
        (((2 * Real.pi / Real.log (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by
      have hne_c : (Real.log (1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog12_ne
      push_cast
      field_simp [hne_c]
    rw [hcancel]
    exact Complex.exp_two_pi_mul_I
  rw [hpow2, hper, mul_one]

end CounterexampleMahlerStripsAndPreimages

end Papers.arxiv_2502_03955
