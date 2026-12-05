module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Liu, Jinjin Ma, Binjie Chang, Xinhua
   Xiong, "Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums",
   arXiv:2510.02041v1, https://arxiv.org/abs/2510.02041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_02041/README.md.
-/

public import Papers.arxiv_2510_02041.Theorem1
public import Papers.arxiv_2510_02041.TrigIntegrals
public import Papers.arxiv_2510_02041.VanDerCorputBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Compiling Counterexamples for Source Discrepancies (`arXiv:2510.02041v1`)

This module provides compiling Lean 4 counterexamples on genuine `ℝ`, `ℂ`, and `ℕ` carriers for
the typographical and boundary discrepancies in `riemann-zeta.tex`
(`arXiv:2510.02041v1`) documented in `README.md#formalization-notes`:

- `Papers.arxiv_2510_02041.erratum1_lemma2_1_strict_inequality`
- `Papers.arxiv_2510_02041.erratum2_lemma2_2_rhs_neg_for_small_a`
- `Papers.arxiv_2510_02041.erratum3_eq8_fails_at_exp_two`
- `Papers.arxiv_2510_02041.erratum4_lemma4_3_upper_limit`
- `Papers.arxiv_2510_02041.erratum5_lemma4_6_strict_inequality`
-/

@[expose] public section

open Complex Real Filter Topology Set MeasureTheory Finset
open scoped Interval

namespace Papers.arxiv_2510_02041

/-- Counterexample to equality in Lemma 2.1 (`riemann-zeta.tex` line 101, Eq. `\label{31}`):
on `[1, 2]` with `f(x) = 1 / x > 0` strictly decreasing and `g(x) = x - 1`,
`|∫_1^2 f(x) g'(x) dx| = log 2 < 2 = 2 |f(1)| max_{1 ≤ x ≤ 2} |g(x)|`. -/
theorem erratum1_lemma2_1_strict_inequality :
    let f : ℝ → ℝ := fun x ↦ x⁻¹
    let g : ℝ → ℝ := fun x ↦ x - 1
    let g' : ℝ → ℝ := fun _ ↦ 1
    (∀ x ∈ Icc (1 : ℝ) 2, 0 < f x) ∧
    (∀ x ∈ Icc (1 : ℝ) 2, DifferentiableAt ℝ f x) ∧
    StrictAntiOn f (Icc (1 : ℝ) 2) ∧
    (∀ x ∈ Icc (1 : ℝ) 2, HasDerivAt g (g' x) x) ∧
    IsGreatest ((fun x ↦ |g x|) '' Icc (1 : ℝ) 2) 1 ∧
    |∫ x in (1 : ℝ)..2, f x * g' x| ≠ 2 * |f 1| * 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one hx.1)
  · intro x hx
    exact differentiableAt_inv (ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
  · intro x hx y hy hxy
    exact inv_strictAnti₀ (lt_of_lt_of_le zero_lt_one hx.1) hxy
  · intro x _
    simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
  · refine ⟨⟨2, ⟨by norm_num, by norm_num⟩, by norm_num⟩, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    dsimp only
    rw [abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  · have hint : (∫ x in (1 : ℝ)..2, x⁻¹ * (1 : ℝ)) = Real.log 2 := by
      simp [integral_inv_of_pos zero_lt_one zero_lt_two]
    dsimp only
    rw [hint, inv_one, abs_one, abs_of_nonneg (Real.log_nonneg one_le_two)]
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith

/-- Counterexample to Lemma 2.2 without `a ≥ exp 2` (`riemann-zeta.tex` line 106, Eq. `\label{2.2a}`
with `+` and `σ = 0`): for `t = 1/2`, `v = 1`, `σ = 0`, `a = 1/4 > t / (2π)`, `b = 1/2 > a`,
the printed right-hand side `(2 log a) / (a^σ (2π v a + t))` is strictly negative. -/
theorem erratum2_lemma2_2_rhs_neg_for_small_a :
    let t : ℝ := 1 / 2
    let v : ℕ := 1
    let σ : ℝ := 0
    let a : ℝ := 1 / 4
    let b : ℝ := 1 / 2
    0 < t ∧ t / (2 * Real.pi) < a ∧ a < b ∧
    (2 * Real.log a) / (a ^ σ * (2 * Real.pi * (v : ℝ) * a + t)) <
      |∫ x in a..b, Real.sin (t * Real.log x + 2 * Real.pi * (v : ℝ) * x) /
        x ^ (1 + σ) * Real.log x| := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have ht_lt : (1 / 2 : ℝ) / (2 * Real.pi) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨by norm_num, ht_lt, by norm_num, ?_⟩
  have hlog_neg : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hden_pos :
      0 < (1 / 4 : ℝ) ^ (0 : ℝ) * (2 * Real.pi * ((1 : ℕ) : ℝ) * (1 / 4 : ℝ) + 1 / 2) := by
    simp only [Real.rpow_zero, Nat.cast_one, mul_one, one_mul]
    positivity
  have hrhs_neg : (2 * Real.log (1 / 4 : ℝ)) /
      ((1 / 4 : ℝ) ^ (0 : ℝ) * (2 * Real.pi * ((1 : ℕ) : ℝ) * (1 / 4 : ℝ) + 1 / 2)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hden_pos
  exact lt_of_lt_of_le hrhs_neg (abs_nonneg _)

private lemma erratum3_term_re (t : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    ((Real.log ((n : ℕ) : ℝ) : ℂ) * ((n : ℕ) : ℂ) ^ (-s)).re =
      (Real.log ((n : ℕ) : ℝ) / Real.sqrt ((n : ℕ) : ℝ)) *
        Real.cos (t * Real.log ((n : ℕ) : ℝ)) := by
  intro s
  have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Complex.ofReal_natCast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    ← Complex.ofReal_log hn_pos.le]
  have hexp_eq : (Real.log ((n : ℕ) : ℝ) : ℂ) * (-s) =
      ((Real.log ((n : ℕ) : ℝ) * (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
        ((-(t * Real.log ((n : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
    dsimp [s]; push_cast; ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos hn_pos, Real.cos_neg]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero]
  rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  ring

private lemma erratum3_log_bounds :
    (0.6931 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.6932 ∧
    (1.098 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.099 ∧
    (1.609 : ℝ) < Real.log 5 ∧ Real.log 5 < 1.61 ∧
    (1.791 : ℝ) < Real.log 6 ∧ Real.log 6 < 1.793 ∧
    (1.945 : ℝ) < Real.log 7 ∧ Real.log 7 < 1.947 := by
  have hlog2_gt : 0.6931 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
  have h125 : Real.log 125 = 3 * Real.log 5 := by
    rw [show (125 : ℝ) = 5 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hlog5_gt : 1.609 < Real.log 5 := by
    have h1 : Real.log (128 / 125 : ℝ) ≤ 128 / 125 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), h128, h125] at h1
    linarith
  have hlog5_lt : Real.log 5 < 1.61 := by
    have h1 : Real.log (125 / 128 : ℝ) ≤ 125 / 128 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), h125, h128] at h1
    linarith
  have h81 : Real.log 81 = 4 * Real.log 3 := by
    rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h80 : Real.log 80 = 4 * Real.log 2 + Real.log 5 := by
    have hmul : Real.log 80 = Real.log (2 ^ 4) + Real.log 5 := by
      rw [show (80 : ℝ) = 2 ^ 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [hmul, Real.log_pow]; norm_num
  have hlog3_gt : 1.098 < Real.log 3 := by
    have h1 : Real.log (80 / 81 : ℝ) ≤ 80 / 81 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), h80, h81] at h1
    linarith
  have hlog3_lt : Real.log 3 < 1.099 := by
    have h1 : Real.log (81 / 80 : ℝ) ≤ 81 / 80 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), h81, h80] at h1
    linarith
  have hlog6_eq : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h50 : Real.log 50 = Real.log 2 + 2 * Real.log 5 := by
    have hmul : Real.log 50 = Real.log 2 + Real.log (5 ^ 2) := by
      rw [show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [hmul, Real.log_pow]; norm_num
  have h49 : Real.log 49 = 2 * Real.log 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog7_gt : 1.945 < Real.log 7 := by
    have h1 : Real.log (50 / 49 : ℝ) ≤ 50 / 49 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), h50, h49] at h1
    linarith
  have hlog7_lt : Real.log 7 < 1.947 := by
    have h1 : Real.log (49 / 50 : ℝ) ≤ 49 / 50 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), h49, h50] at h1
    linarith
  exact ⟨hlog2_gt, hlog2_lt, hlog3_gt, hlog3_lt, hlog5_gt, hlog5_lt,
    by linarith, by linarith, hlog7_gt, hlog7_lt⟩

private lemma erratum3_cos_ge_of_near_four_pi {x : ℝ} (hlo : 4 * Real.pi - 0.72 ≤ x)
    (hhi : x ≤ 4 * Real.pi + 0.72) : (0.74 : ℝ) ≤ Real.cos x := by
  have hper : Real.cos x = Real.cos (x - 4 * Real.pi) := by
    rw [show x - 4 * Real.pi = (x - 2 * Real.pi) - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.cos_sub_two_pi]
  rw [hper]
  have h1 : 1 - (x - 4 * Real.pi) ^ 2 / 2 ≤ Real.cos (x - 4 * Real.pi) :=
    Real.one_sub_sq_div_two_le_cos
  have hsq : (x - 4 * Real.pi) ^ 2 ≤ 0.72 ^ 2 := by nlinarith
  linarith

private lemma erratum3_cos_ge_of_near_two_pi {x : ℝ}
    (hlo : 2 * Real.pi - 1.17 ≤ x) (hhi : x ≤ 2 * Real.pi) : (0.31 : ℝ) ≤ Real.cos x := by
  have hper : Real.cos x = Real.cos (2 * Real.pi - x) := by
    rw [← Real.cos_neg]
    simp [sub_eq_add_neg, add_comm]
  rw [hper]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi - x)
  have hsq : (2 * Real.pi - x) ^ 2 ≤ 1.17 ^ 2 := by nlinarith
  linarith

private lemma erratum3_cos_ge_neg_of_near_half_pi {x : ℝ} (k : ℕ)
    (hlo : (2 * (k : ℝ) + 1 / 2) * Real.pi ≤ x)
    (hhi : x ≤ (2 * (k : ℝ) + 1 / 2) * Real.pi + 0.28) :
    -(0.28 : ℝ) ≤ Real.cos x := by
  have hshift : x = (x - 2 * (k : ℝ) * Real.pi - Real.pi / 2) +
      (Real.pi / 2 + 2 * (k : ℝ) * Real.pi) := by ring
  have hper : Real.cos x = -Real.sin (x - 2 * (k : ℝ) * Real.pi - Real.pi / 2) := by
    calc Real.cos x
        = Real.cos ((x - 2 * (k : ℝ) * Real.pi - Real.pi / 2) +
            Real.pi / 2 + (k : ℕ) * (2 * Real.pi)) := by congr 1; ring
      _ = Real.cos ((x - 2 * (k : ℝ) * Real.pi - Real.pi / 2) + Real.pi / 2) :=
          Real.cos_add_nat_mul_two_pi _ k
      _ = -Real.sin (x - 2 * (k : ℝ) * Real.pi - Real.pi / 2) := Real.cos_add_pi_div_two _
  rw [hper]
  have hδ0 : 0 ≤ x - 2 * (k : ℝ) * Real.pi - Real.pi / 2 := by linarith
  have hsin := Real.sin_le hδ0
  linarith

/-- Counterexample to Eq. `\label{8}` (`riemann-zeta.tex` line 368) at `t = exp 2`:
`2 (exp 2)^{1/2} (log(exp 2) - 2) = 0`, whereas
`‖∑_{n=1}^{⌊exp 2⌋₊} (log n) n^{-(1/2 + i e^2)}‖ > 0`. -/
theorem erratum3_eq8_fails_at_exp_two :
    let t : ℝ := Real.exp 2
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    2 * t ^ (1 / 2 : ℝ) * (Real.log t - 2) <
      ‖∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Real.log n : ℂ) * (n : ℂ) ^ (-s)‖ := by
  intro t s
  have hrhs0 : 2 * t ^ (1 / 2 : ℝ) * (Real.log t - 2) = 0 := by
    dsimp [t]; rw [Real.log_exp]; ring
  rw [hrhs0]
  have he1_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2_eq : t = Real.exp 1 ^ 2 := by dsimp [t]; rw [← Real.exp_nat_mul]; norm_num
  have ht_gt : (7.389056 : ℝ) < t := by rw [he2_eq]; nlinarith
  have ht_lt : t < 7.389057 := by rw [he2_eq]; nlinarith
  have hfl : ⌊t⌋₊ = 7 :=
    Nat.floor_eq_iff (by linarith) |>.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [hfl]
  have hre_pos : 0 < (∑ n ∈ Finset.Icc (1 : ℕ) 7, (Real.log n : ℂ) * (n : ℂ) ^ (-s)).re := by
    have hset : Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
    rw [hset]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.cast_one,
      Real.log_one, Complex.ofReal_zero, zero_mul, zero_add, Complex.add_re]
    rw [erratum3_term_re t 2 (by norm_num), erratum3_term_re t 3 (by norm_num),
      erratum3_term_re t 4 (by norm_num), erratum3_term_re t 5 (by norm_num),
      erratum3_term_re t 6 (by norm_num), erratum3_term_re t 7 (by norm_num)]
    push_cast
    obtain ⟨hlog2_gt, hlog2_lt, hlog3_gt, hlog3_lt, hlog5_gt, hlog5_lt,
      hlog6_gt, hlog6_lt, hlog7_gt, hlog7_lt⟩ := erratum3_log_bounds
    have hpi_gt : (3.14159 : ℝ) < Real.pi := by linarith only [Real.pi_gt_d6]
    have hpi_lt : Real.pi < 3.1416 := by linarith only [Real.pi_lt_d4]
    have hcos5 : (0.74 : ℝ) ≤ Real.cos (t * Real.log 5) :=
      erratum3_cos_ge_of_near_four_pi (by nlinarith only [ht_gt, hlog5_gt, hpi_lt])
        (by nlinarith only [ht_lt, hlog5_lt, hlog5_gt, hpi_gt])
    have hcos6 : (0.74 : ℝ) ≤ Real.cos (t * Real.log 6) :=
      erratum3_cos_ge_of_near_four_pi (by nlinarith only [ht_gt, hlog6_gt, hpi_lt])
        (by nlinarith only [ht_lt, hlog6_lt, hlog6_gt, hpi_gt])
    have hcos2 : (0.31 : ℝ) ≤ Real.cos (t * Real.log 2) :=
      erratum3_cos_ge_of_near_two_pi (by nlinarith only [ht_gt, hlog2_gt, hpi_lt])
        (by nlinarith only [ht_lt, hlog2_lt, hlog2_gt, hpi_gt])
    have hcos3 : -(0.28 : ℝ) ≤ Real.cos (t * Real.log 3) :=
      erratum3_cos_ge_neg_of_near_half_pi 1
        (by norm_num; nlinarith only [ht_gt, hlog3_gt, hpi_lt])
        (by norm_num; nlinarith only [ht_lt, hlog3_lt, hlog3_gt, hpi_gt])
    have hcos7 : -(0.28 : ℝ) ≤ Real.cos (t * Real.log 7) :=
      erratum3_cos_ge_neg_of_near_half_pi 2
        (by norm_num; nlinarith only [ht_gt, hlog7_gt, hpi_lt])
        (by norm_num; nlinarith only [ht_lt, hlog7_lt, hlog7_gt, hpi_gt])
    have hsq2 : Real.sqrt 2 < 1.415 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.415)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq3 : (1.732 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.732)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq5 : Real.sqrt 5 < 2.237 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.237)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq6 : Real.sqrt 6 < 2.45 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.45)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq7 : (2.645 : ℝ) < Real.sqrt 7 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.645)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hb2 : 0.6931 / 1.415 ≤ Real.log 2 / Real.sqrt 2 :=
      div_le_div₀ (by linarith only [hlog2_gt]) hlog2_gt.le
        (Real.sqrt_pos.mpr (by norm_num)) hsq2.le
    have ht2 : (0.6931 / 1.415) * 0.31 ≤
        (Real.log 2 / Real.sqrt 2) * Real.cos (t * Real.log 2) :=
      mul_le_mul hb2 hcos2 (by norm_num) (by linarith only [hb2])
    have hb3 : Real.log 3 / Real.sqrt 3 ≤ 1.099 / 1.732 :=
      div_le_div₀ (by linarith only [hlog3_gt]) hlog3_lt.le (by norm_num) hsq3.le
    have ht3 : -(1.099 / 1.732) * 0.28 ≤
        (Real.log 3 / Real.sqrt 3) * Real.cos (t * Real.log 3) := by
      have hnn : 0 ≤ Real.log 3 / Real.sqrt 3 :=
        div_nonneg (by linarith only [hlog3_gt]) (Real.sqrt_nonneg 3)
      calc -(1.099 / 1.732) * 0.28 ≤ (Real.log 3 / Real.sqrt 3) * (-0.28) := by
            nlinarith only [hb3]
        _ ≤ (Real.log 3 / Real.sqrt 3) * Real.cos (t * Real.log 3) :=
            mul_le_mul_of_nonneg_left hcos3 hnn
    have ht4 : -(2 * 0.6932 / 2) ≤
        (Real.log 4 / Real.sqrt 4) * Real.cos (t * Real.log 4) := by
      rw [h4, hlog4]
      have hc := Real.neg_one_le_cos (t * (2 * Real.log 2))
      have hnn : 0 ≤ 2 * Real.log 2 / 2 := by linarith only [hlog2_gt]
      calc -(2 * 0.6932 / 2) ≤ -(2 * Real.log 2 / 2) := by linarith only [hlog2_lt]
        _ = (2 * Real.log 2 / 2) * (-1) := by ring
        _ ≤ (2 * Real.log 2 / 2) * Real.cos (t * (2 * Real.log 2)) :=
            mul_le_mul_of_nonneg_left hc hnn
    have hb5 : 1.609 / 2.237 ≤ Real.log 5 / Real.sqrt 5 :=
      div_le_div₀ (by linarith only [hlog5_gt]) hlog5_gt.le
        (Real.sqrt_pos.mpr (by norm_num)) hsq5.le
    have ht5 : (1.609 / 2.237) * 0.74 ≤
        (Real.log 5 / Real.sqrt 5) * Real.cos (t * Real.log 5) :=
      mul_le_mul hb5 hcos5 (by norm_num) (by linarith only [hb5])
    have hb6 : 1.791 / 2.45 ≤ Real.log 6 / Real.sqrt 6 :=
      div_le_div₀ (by linarith only [hlog6_gt]) hlog6_gt.le
        (Real.sqrt_pos.mpr (by norm_num)) hsq6.le
    have ht6 : (1.791 / 2.45) * 0.74 ≤
        (Real.log 6 / Real.sqrt 6) * Real.cos (t * Real.log 6) :=
      mul_le_mul hb6 hcos6 (by norm_num) (by linarith only [hb6])
    have hb7 : Real.log 7 / Real.sqrt 7 ≤ 1.947 / 2.645 :=
      div_le_div₀ (by linarith only [hlog7_gt]) hlog7_lt.le (by norm_num) hsq7.le
    have ht7 : -(1.947 / 2.645) * 0.28 ≤
        (Real.log 7 / Real.sqrt 7) * Real.cos (t * Real.log 7) := by
      have hnn : 0 ≤ Real.log 7 / Real.sqrt 7 :=
        div_nonneg (by linarith only [hlog7_gt]) (Real.sqrt_nonneg 7)
      calc -(1.947 / 2.645) * 0.28 ≤ (Real.log 7 / Real.sqrt 7) * (-0.28) := by
            nlinarith only [hb7]
        _ ≤ (Real.log 7 / Real.sqrt 7) * Real.cos (t * Real.log 7) :=
            mul_le_mul_of_nonneg_left hcos7 hnn
    linarith only [ht2, ht3, ht4, ht5, ht6, ht7]
  exact lt_of_lt_of_le hre_pos (Complex.re_le_norm _)

/-- Counterexample to the literal inequality of Lemma 4.3 (`riemann-zeta.tex` lines 471–476)
when `S'_m(K)` is written with upper limit `N + L` instead of `N + K`: for `N = 0`, `L = 2`,
`M = 3 ≥ 1`, and `f(n) = 1/2` at `n = 3` (`0` elsewhere), the left-hand side equals `4`, while
literal `S'_1(K) = S'_2(K) = 0` yields right-hand side `10/3 < 4`. -/
theorem erratum4_lemma4_3_upper_limit :
    let N : ℕ := 0
    let L : ℕ := 2
    let M : ℕ := 3
    let f : ℕ → ℝ := fun n ↦ if n = 3 then (1 / 2 : ℝ) else 0
    1 ≤ M ∧
    (((L + M : ℕ) : ℝ) * L) / M +
        (2 * ((L + M : ℕ) : ℝ) / M) *
          ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
            Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
              (fun _K ↦ ‖∑ n ∈ Finset.Ioc N (N + L),
                Complex.exp
                  (2 * Real.pi * Complex.I * ((f (n + m) - f n : ℝ) : ℂ))‖) <
      ‖∑ n ∈ Finset.Ioc N (N + L),
        Complex.exp (2 * Real.pi * Complex.I * (f n : ℂ))‖ ^ 2 := by
  intro N L M f
  refine ⟨by norm_num, ?_⟩
  have hioc : Finset.Ioc 0 (0 + 2) = {1, 2} := by decide
  have hico : Finset.Ico 1 3 = {1, 2} := by decide
  have hlhs :
      ‖∑ n ∈ Finset.Ioc N (N + L),
        Complex.exp (2 * Real.pi * Complex.I * (f n : ℂ))‖ ^ 2 = 4 := by
    dsimp [N, L, f]
    rw [hioc, Finset.sum_pair (by decide)]
    norm_num [Complex.norm_two]
  have hexp_pi : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ)) = -1 := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I := by ring
    rw [harg, Complex.exp_pi_mul_I]
  have hs1 :
      (∑ n ∈ Finset.Ioc N (N + L),
        Complex.exp (2 * Real.pi * Complex.I * ((f (n + 1) - f n : ℝ) : ℂ))) = 0 := by
    dsimp [N, L, f]
    rw [hioc, Finset.sum_pair (by decide)]
    norm_num [hexp_pi]
  have hs2 :
      (∑ n ∈ Finset.Ioc N (N + L),
        Complex.exp (2 * Real.pi * Complex.I * ((f (n + 2) - f n : ℝ) : ℂ))) = 0 := by
    dsimp [N, L, f]
    rw [hioc, Finset.sum_pair (by decide)]
    norm_num [hexp_pi]
  have hsum0 :
      ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
        Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
          (fun _K ↦ ‖∑ n ∈ Finset.Ioc N (N + L),
            Complex.exp
              (2 * Real.pi * Complex.I * ((f (n + m) - f n : ℝ) : ℂ))‖) = 0 := by
    have hsup0 :
        Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
          (fun _K : ℕ ↦ (0 : ℝ)) = 0 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _K : ℕ ↦ (0 : ℝ)) (Finset.mem_Iic.mpr (Nat.zero_le L)))
    dsimp [M]
    rw [hico, Finset.sum_pair (by decide)]
    rw [hs1, hs2, norm_zero, hsup0]
    ring
  rw [hlhs, hsum0]
  dsimp [L, M]
  norm_num

/-- Counterexample to equality in the last two identities of Lemma 4.6 (`riemann-zeta.tex`
lines 509–510) at `M = 2`:
`∑_{m=1}^{2-1} (1 - m/2) m = 1/2 ≠ (1/6) * 2^2` and
`∑_{m=1}^{2-1} (1 - m/2) = 1/2 ≠ (1/2) * 2`. -/
theorem erratum5_lemma4_6_strict_inequality :
    (∑ m ∈ Finset.Ico (1 : ℕ) 2, (1 - (m : ℝ) / 2) * (m : ℝ)) ≠ (1 / 6 : ℝ) * (2 : ℝ) ^ 2 ∧
    (∑ m ∈ Finset.Ico (1 : ℕ) 2, (1 - (m : ℝ) / 2)) ≠ (1 / 2 : ℝ) * (2 : ℝ) := by
  have hico : Finset.Ico (1 : ℕ) 2 = {1} := by decide
  rw [hico]
  norm_num

end Papers.arxiv_2510_02041
