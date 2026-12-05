module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "On Some Series Involving the Central Binomial Coefficients", arXiv:2505.11575 (v1),
   https://arxiv.org/abs/2505.11575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11575.MainSeries

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Series Involving Fibonacci and Lucas Numbers

This module formalizes the parameterized Fibonacci and Lucas central-binomial series families from
Section 3 (Theorem 10) of Adegoke, Frontczak, and Goy (`arXiv:2505.11575v1`), proved under
standard Lean axioms. Source-discrepancy witnesses for Theorem 10 and the twenty specialized
golden-ratio series evaluations of Examples 11–13 live in
`Papers.«arxiv-2505.11575».FibonacciLucasExamples`.

## Main declarations

* `fibLucasHComplex`, `fibLucasHReal`, `fibLucasHAbs`, `fibLucasRPos`, `fibLucasRNeg`,
  `fibLucasTPos`, `fibLucasTNeg`: radical argument and weight functions for parameterized
  Fibonacci and Lucas central-binomial series.
* `hasSum_ceil_centralBinom_div_odd_fib_even`, `hasSum_ceil_centralBinom_div_odd_fib_odd`,
  `hasSum_ceil_centralBinom_div_odd_lucas_even`, `hasSum_ceil_centralBinom_div_odd_lucas_odd`,
  `hasSum_floor_centralBinom_div_odd_fib_even`, `hasSum_floor_centralBinom_div_odd_fib_odd`,
  `hasSum_floor_centralBinom_div_odd_lucas_even`, `hasSum_floor_centralBinom_div_odd_lucas_odd`,
  and unified principal-branch complex counterparts `hasSum_ofReal_ceil_centralBinom_div_odd_fib`,
  `hasSum_ofReal_ceil_centralBinom_div_odd_lucas`, `hasSum_ofReal_floor_centralBinom_div_odd_fib`,
  `hasSum_ofReal_floor_centralBinom_div_odd_lucas`.
* `hasSum_ceil_centralBinom_fib`, `hasSum_ceil_centralBinom_lucas`,
  `hasSum_floor_centralBinom_fib`, `hasSum_floor_centralBinom_lucas`, and boundary partial-sum
  limits `tendsto_sum_ceil_centralBinom_fib` through `tendsto_sum_floor_centralBinom_lucas`.
* `hasSum_floor_mul_centralBinom_fib`, `hasSum_floor_mul_centralBinom_lucas`,
  `hasSum_ceil_mul_centralBinom_fib`, `hasSum_ceil_mul_centralBinom_lucas` (and shifted `_succ`
  forms).

## Source correspondence

* Section 3, Theorem 10 (`\label{mn+s}`, pp. 7–8): `fibLucasHComplex` through
  `hasSum_ceil_mul_centralBinom_lucas_succ`.
-/

public section

noncomputable section

open Filter
open scoped Topology Real

namespace Papers.arxiv_2505_11575

/-! ### Radical argument and weight functions for parameterized Fibonacci and Lucas series -/

/-- Principal-branch complex radical argument
$h(z) = 2 (z^m)^{1/2} / \bigl((p^2 + 16 z^{2m})^{1/2} + p\bigr)^{1/2}$. -/
def fibLucasHComplex (p : ℝ) (m : ℤ) (z : ℂ) : ℂ :=
  2 * (z ^ m) ^ ((1 : ℂ) / 2) /
    (((p : ℂ) ^ 2 + 16 * z ^ (2 * m)) ^ ((1 : ℂ) / 2) + (p : ℂ)) ^ ((1 : ℂ) / 2)

/-- Defining formula for `fibLucasHComplex`. -/
theorem fibLucasHComplex_def (p : ℝ) (m : ℤ) (z : ℂ) : fibLucasHComplex p m z =
    2 * (z ^ m) ^ ((1 : ℂ) / 2) /
      (((p : ℂ) ^ 2 + 16 * z ^ (2 * m)) ^ ((1 : ℂ) / 2) + (p : ℂ)) ^ ((1 : ℂ) / 2) := by rfl

/-- Direct real radical argument $2\sqrt{z^m} / \sqrt{\sqrt{p^2 + 16 z^{2m}} + p}$. -/
def fibLucasHReal (p : ℝ) (m : ℤ) (z : ℝ) : ℝ :=
  2 * Real.sqrt (z ^ m) / Real.sqrt (Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + p)

/-- Defining formula for `fibLucasHReal`. -/
theorem fibLucasHReal_def (p : ℝ) (m : ℤ) (z : ℝ) : fibLucasHReal p m z =
    2 * Real.sqrt (z ^ m) / Real.sqrt (Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + p) := by rfl

/-- Magnitude-based real radical argument $2\sqrt{|z|^m} / \sqrt{\sqrt{p^2 + 16 z^{2m}} + p}$. -/
def fibLucasHAbs (p : ℝ) (m : ℤ) (z : ℝ) : ℝ :=
  2 * Real.sqrt (|z| ^ m) / Real.sqrt (Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + p)

/-- Defining formula for `fibLucasHAbs`. -/
theorem fibLucasHAbs_def (p : ℝ) (m : ℤ) (z : ℝ) : fibLucasHAbs p m z =
    2 * Real.sqrt (|z| ^ m) / Real.sqrt (Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + p) := by rfl

/-- Positive-sign radical weight
$r^+(z) = \sqrt{(\sqrt{p^2 + 16 z^{2m}} + 4 z^m) / (p^2 + 16 z^{2m})}$. -/
def fibLucasRPos (p : ℝ) (m : ℤ) (z : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + 4 * z ^ m) / (p ^ 2 + 16 * z ^ (2 * m)))

/-- Defining formula for `fibLucasRPos`. -/
theorem fibLucasRPos_def (p : ℝ) (m : ℤ) (z : ℝ) : fibLucasRPos p m z =
    Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + 4 * z ^ m) /
      (p ^ 2 + 16 * z ^ (2 * m))) := by rfl

/-- Negative-sign radical weight
$r^-(z) = \sqrt{(\sqrt{p^2 + 16 z^{2m}} - 4 z^m) / (p^2 + 16 z^{2m})}$. -/
def fibLucasRNeg (p : ℝ) (m : ℤ) (z : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) - 4 * z ^ m) / (p ^ 2 + 16 * z ^ (2 * m)))

/-- Defining formula for `fibLucasRNeg`. -/
theorem fibLucasRNeg_def (p : ℝ) (m : ℤ) (z : ℝ) : fibLucasRNeg p m z =
    Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) - 4 * z ^ m) /
      (p ^ 2 + 16 * z ^ (2 * m))) := by rfl

/-- Positive-sign weighted radical factor $t^+(z)$. -/
def fibLucasTPos (p : ℝ) (m : ℤ) (z : ℝ) : ℝ :=
  (8 * z ^ m - Real.sqrt (p ^ 2 + 16 * z ^ (2 * m))) *
    Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + 4 * z ^ m) / (p ^ 2 + 16 * z ^ (2 * m)) ^ 3)

/-- Defining formula for `fibLucasTPos`. -/
theorem fibLucasTPos_def (p : ℝ) (m : ℤ) (z : ℝ) : fibLucasTPos p m z =
    (8 * z ^ m - Real.sqrt (p ^ 2 + 16 * z ^ (2 * m))) *
      Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + 4 * z ^ m) /
        (p ^ 2 + 16 * z ^ (2 * m)) ^ 3) := by rfl

/-- Negative-sign weighted radical factor $t^-(z)$. -/
def fibLucasTNeg (p : ℝ) (m : ℤ) (z : ℝ) : ℝ :=
  (8 * z ^ m + Real.sqrt (p ^ 2 + 16 * z ^ (2 * m))) *
    Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) - 4 * z ^ m) / (p ^ 2 + 16 * z ^ (2 * m)) ^ 3)

/-- Defining formula for `fibLucasTNeg`. -/
theorem fibLucasTNeg_def (p : ℝ) (m : ℤ) (z : ℝ) : fibLucasTNeg p m z =
    (8 * z ^ m + Real.sqrt (p ^ 2 + 16 * z ^ (2 * m))) *
      Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) - 4 * z ^ m) /
        (p ^ 2 + 16 * z ^ (2 * m)) ^ 3) := by rfl

/-- For even $m$, `fibLucasHAbs` agrees with `fibLucasHReal`. -/
theorem fibLucasHAbs_eq_fibLucasHReal_of_even (p : ℝ) {m : ℤ} (hm : Even m) (z : ℝ) :
    fibLucasHAbs p m z = fibLucasHReal p m z := by
  obtain ⟨k, rfl⟩ := hm
  have hnn : 0 ≤ z ^ (k + k) := by
    by_cases hz : z = 0
    · subst hz; rw [← two_mul, zpow_mul, zpow_two, zero_mul]; exact zpow_nonneg le_rfl _
    · rw [zpow_add₀ hz]; exact mul_self_nonneg _
  rw [fibLucasHAbs_def, fibLucasHReal_def, ← abs_zpow, abs_of_nonneg hnn]

/-! ### Golden-ratio bounds and Binet linear-combination helpers -/

private lemma goldenRatio_bounds :
    (8 : ℝ) / 5 < Real.goldenRatio ∧ Real.goldenRatio < 13 / 8 := by
  constructor <;> nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]
private lemma goldenConj_eq_one_sub : Real.goldenConj = 1 - Real.goldenRatio := by
  have hmul : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 := mul_inv_cancel₀ Real.goldenRatio_ne_zero
  rw [Real.inv_goldenRatio] at hmul; nlinarith [Real.goldenRatio_sq, hmul]
private lemma goldenConj_neg : Real.goldenConj < 0 := by
  rw [goldenConj_eq_one_sub]; linarith [goldenRatio_bounds.1]
private lemma abs_goldenConj : |Real.goldenConj| = Real.goldenRatio⁻¹ := by
  rw [abs_of_neg goldenConj_neg, Real.inv_goldenRatio]
private lemma abs_goldenConj_eq_sub_one : |Real.goldenConj| = Real.goldenRatio - 1 := by
  rw [abs_of_neg goldenConj_neg, goldenConj_eq_one_sub]; ring
private lemma goldenConj_sq : Real.goldenConj ^ 2 = 2 - Real.goldenRatio := by
  rw [goldenConj_eq_one_sub]; linear_combination Real.goldenRatio_sq
private lemma one_le_goldenRatio_zpow_abs (m : ℤ) : 1 ≤ Real.goldenRatio ^ |m| :=
  one_le_zpow₀ Real.one_lt_goldenRatio.le (abs_nonneg m)
private lemma pos_of_four_mul_goldenRatio_zpow_abs_le {m : ℤ} {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) : 0 < p :=
  lt_of_lt_of_le (by linarith [one_le_goldenRatio_zpow_abs m]) hp
private lemma goldenRatio_zpow_le_abs (m : ℤ) : Real.goldenRatio ^ m ≤ Real.goldenRatio ^ |m| :=
  zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (le_abs_self m)
private lemma abs_goldenConj_zpow_le_abs (m : ℤ) :
    |Real.goldenConj| ^ m ≤ Real.goldenRatio ^ |m| := by
  rw [abs_goldenConj, inv_zpow, ← zpow_neg]
  exact zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (neg_le_abs m)
private lemma zpow_two_mul_eq_sq_abs_zpow (z : ℝ) (m : ℤ) : z ^ (2 * m) = (|z| ^ m) ^ 2 := by
  rw [← abs_zpow, sq_abs, mul_comm, zpow_mul, zpow_two, sq]
private lemma zpow_two_mul_eq_sq_zpow (z : ℝ) (m : ℤ) : z ^ (2 * m) = (z ^ m) ^ 2 := by
  rw [mul_comm, zpow_mul, zpow_two, sq]
private lemma zpow_linear_eq {z : ℝ} (hz : z ≠ 0) (m s : ℤ) (n : ℕ) :
    z ^ (m * (n : ℤ) + s) = z ^ s * (z ^ m) ^ n := by
  rw [zpow_add₀ hz, zpow_mul, zpow_natCast, mul_comm]
private lemma intFib_linear_eq (m s : ℤ) (n : ℕ) : (Int.fib (m * (n : ℤ) + s) : ℝ) =
    (Real.goldenRatio ^ s * (Real.goldenRatio ^ m) ^ n -
      Real.goldenConj ^ s * (Real.goldenConj ^ m) ^ n) / Real.sqrt 5 := by
  rw [coe_intFib_binet, Real.goldenRatio_sub_goldenConj,
    zpow_linear_eq Real.goldenRatio_ne_zero, zpow_linear_eq Real.goldenConj_ne_zero]
private lemma intLucas_linear_eq (m s : ℤ) (n : ℕ) : (Int.lucas (m * (n : ℤ) + s) : ℝ) =
    Real.goldenRatio ^ s * (Real.goldenRatio ^ m) ^ n +
      Real.goldenConj ^ s * (Real.goldenConj ^ m) ^ n := by
  rw [coe_intLucas_binet, zpow_linear_eq Real.goldenRatio_ne_zero,
    zpow_linear_eq Real.goldenConj_ne_zero]
private lemma hasSum_intFib_of_zpow {c : ℕ → ℝ} {m s : ℤ} {A B : ℝ}
    (hα : HasSum (fun n ↦ c n * (Real.goldenRatio ^ m) ^ n) A)
    (hβ : HasSum (fun n ↦ c n * (Real.goldenConj ^ m) ^ n) B) :
    HasSum (fun n ↦ c n * (Int.fib (m * (n : ℤ) + s) : ℝ))
      ((Real.goldenRatio ^ s * A - Real.goldenConj ^ s * B) / Real.sqrt 5) :=
  (((hα.mul_left (Real.goldenRatio ^ s)).sub
    (hβ.mul_left (Real.goldenConj ^ s))).div_const (Real.sqrt 5)).congr_fun fun n ↦ by
    rw [intFib_linear_eq]; ring
private lemma hasSum_intLucas_of_zpow {c : ℕ → ℝ} {m s : ℤ} {A B : ℝ}
    (hα : HasSum (fun n ↦ c n * (Real.goldenRatio ^ m) ^ n) A)
    (hβ : HasSum (fun n ↦ c n * (Real.goldenConj ^ m) ^ n) B) :
    HasSum (fun n ↦ c n * (Int.lucas (m * (n : ℤ) + s) : ℝ))
      (Real.goldenRatio ^ s * A + Real.goldenConj ^ s * B) :=
  ((hα.mul_left (Real.goldenRatio ^ s)).add
    (hβ.mul_left (Real.goldenConj ^ s))).congr_fun fun n ↦ by rw [intLucas_linear_eq]; ring
private lemma tendsto_sum_intFib_of_zpow {c : ℕ → ℝ} {m s : ℤ} {A B : ℝ}
    (hα : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * (Real.goldenRatio ^ m) ^ n) atTop (𝓝 A))
    (hβ : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * (Real.goldenConj ^ m) ^ n) atTop (𝓝 B)) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * (Int.fib (m * (n : ℤ) + s) : ℝ)) atTop
      (𝓝 ((Real.goldenRatio ^ s * A - Real.goldenConj ^ s * B) / Real.sqrt 5)) := by
  refine (((hα.const_mul (Real.goldenRatio ^ s)).sub
    (hβ.const_mul (Real.goldenConj ^ s))).div_const (Real.sqrt 5)).congr fun N ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [intFib_linear_eq]; ring
private lemma tendsto_sum_intLucas_of_zpow {c : ℕ → ℝ} {m s : ℤ} {A B : ℝ}
    (hα : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * (Real.goldenRatio ^ m) ^ n) atTop (𝓝 A))
    (hβ : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * (Real.goldenConj ^ m) ^ n) atTop (𝓝 B)) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * (Int.lucas (m * (n : ℤ) + s) : ℝ)) atTop
      (𝓝 (Real.goldenRatio ^ s * A + Real.goldenConj ^ s * B)) := by
  refine ((hα.const_mul (Real.goldenRatio ^ s)).add
    (hβ.const_mul (Real.goldenConj ^ s))).congr fun N ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [intLucas_linear_eq]; ring

/-! ### Odd-denominator Fibonacci and Lucas central-binomial series -/

private lemma neg_one_ceil_mul_neg_one_pow' (n : ℕ) :
    (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) := by
  rw [neg_one_zpow_ceil_half, neg_one_zpow_floor_half, ← pow_add]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 + 2 * k = 2 * k + k by omega, show (2 * k) / 2 = k by omega,
      pow_add, Even.neg_one_pow ⟨k, by ring⟩, one_mul]
  · rw [show (2 * k + 1 + 1) / 2 + (2 * k + 1) = 2 * (k + 1) + k by omega,
      show (2 * k + 1) / 2 = k by omega, pow_add, Even.neg_one_pow ⟨k + 1, by ring⟩, one_mul]
private lemma neg_one_floor_mul_neg_one_pow' (n : ℕ) :
    (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) := by
  rw [← neg_one_ceil_mul_neg_one_pow', mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
private lemma rad_arg_pos_pow {p w : ℝ} (hp : 0 < p) (hw : 0 ≤ w) :
    (2 * Real.sqrt w / Real.sqrt p) /
        Real.sqrt (1 + Real.sqrt (1 + (2 * Real.sqrt w / Real.sqrt p) ^ 4)) =
      2 * Real.sqrt w / Real.sqrt (Real.sqrt (p ^ 2 + 16 * w ^ 2) + p) := by
  have hpow4 : (2 * Real.sqrt w / Real.sqrt p) ^ 4 = 16 * w ^ 2 / p ^ 2 := by
    rw [div_pow, mul_pow, show Real.sqrt w ^ 4 = (Real.sqrt w ^ 2) ^ 2 by ring,
      show Real.sqrt p ^ 4 = (Real.sqrt p ^ 2) ^ 2 by ring, Real.sq_sqrt hw, Real.sq_sqrt hp.le]
    norm_num
  have h2 : Real.sqrt (1 + (2 * Real.sqrt w / Real.sqrt p) ^ 4) =
      Real.sqrt (p ^ 2 + 16 * w ^ 2) / p := by
    rw [show 1 + (2 * Real.sqrt w / Real.sqrt p) ^ 4 = (p ^ 2 + 16 * w ^ 2) / p ^ 2 by
      rw [hpow4]; field_simp [hp.ne'], Real.sqrt_div (by positivity), Real.sqrt_sq hp.le]
  rw [show 1 + Real.sqrt (1 + (2 * Real.sqrt w / Real.sqrt p) ^ 4) =
      (Real.sqrt (p ^ 2 + 16 * w ^ 2) + p) / p by rw [h2]; field_simp [hp.ne']; ring,
    Real.sqrt_div (by positivity), div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hp).ne']
private lemma fibLucasHAbs_mem_Ioo {p : ℝ} (hp : 0 < p) (m : ℤ) (z : ℝ) :
    fibLucasHAbs p m z ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [fibLucasHAbs_def, zpow_two_mul_eq_sq_abs_zpow,
    ← rad_arg_pos_pow hp (zpow_nonneg (abs_nonneg z) m)]
  set u : ℝ := 2 * Real.sqrt (|z| ^ m) / Real.sqrt p
  have hR : u ^ 2 < Real.sqrt (1 + u ^ 4) := by rw [Real.lt_sqrt (sq_nonneg u)]; linarith
  have hS : 0 < Real.sqrt (1 + Real.sqrt (1 + u ^ 4)) := Real.sqrt_pos.mpr (by positivity)
  rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos hS, div_lt_one hS, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
private lemma hasSum_signed_pos_pow {ω : ℕ → ℝ} {F : ℝ → ℝ}
    (hmain : ∀ u : ℝ, |u| ≤ 1 → HasSum (fun n : ℕ ↦ ω n * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * u ^ (2 * n + 1))
      (Real.sqrt 2 * F (u / Real.sqrt (1 + Real.sqrt (1 + u ^ 4)))))
    {p w : ℝ} (hp : 0 < p) (hw : 0 < w) (hwp : 4 * w ≤ p) :
    HasSum (fun n : ℕ ↦ ω n * ((2 * n).choose n : ℝ) / (p ^ n * (2 * (n : ℝ) + 1)) * w ^ n)
      (Real.sqrt (p / 2) / Real.sqrt w *
        F (2 * Real.sqrt w / Real.sqrt (Real.sqrt (p ^ 2 + 16 * w ^ 2) + p))) := by
  set u : ℝ := 2 * Real.sqrt w / Real.sqrt p
  have hu_pos : 0 < u := div_pos (by positivity) (Real.sqrt_pos.mpr hp)
  have hu_sq : u ^ 2 = 4 * w / p := by
    dsimp [u]; rw [div_pow, mul_pow, Real.sq_sqrt hw.le, Real.sq_sqrt hp.le]; norm_num
  have hu_le : |u| ≤ 1 := by
    rw [abs_of_pos hu_pos, ← Real.sqrt_one, ← Real.sqrt_sq hu_pos.le, hu_sq]
    exact Real.sqrt_le_sqrt ((div_le_one hp).mpr hwp)
  have hs := (hmain u hu_le).div_const u
  rw [rad_arg_pos_pow hp hw.le, show Real.sqrt 2 *
      F (2 * Real.sqrt w / Real.sqrt (Real.sqrt (p ^ 2 + 16 * w ^ 2) + p)) / u =
    Real.sqrt (p / 2) / Real.sqrt w *
      F (2 * Real.sqrt w / Real.sqrt (Real.sqrt (p ^ 2 + 16 * w ^ 2) + p)) by
    dsimp [u]; rw [Real.sqrt_div hp.le]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hw).ne',
      (Real.sqrt_pos.mpr hp).ne']
    rw [Real.sq_sqrt zero_le_two]] at hs
  refine hs.congr_fun fun n ↦ ?_
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  have hpne : p ^ n ≠ 0 := pow_ne_zero n hp.ne'
  have h4ne : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [pow_succ u (2 * n), pow_mul u 2 n, hu_sq, div_pow, mul_pow, h4]
  field_simp [hu_pos.ne', hpne, h4ne, h2n1]
private lemma sqrt_div_two_div_sqrt_five {p : ℝ} (hp : 0 ≤ p) :
    Real.sqrt (p / 2) / Real.sqrt 5 = Real.sqrt (p / 10) := by
  rw [← Real.sqrt_div (by positivity), div_div]; norm_num
private lemma even_goldenConj_zpow_eq_abs {m : ℤ} (hm : Even m) :
    Real.goldenConj ^ m = |Real.goldenConj| ^ m := by
  obtain ⟨k, rfl⟩ := hm
  rw [← abs_zpow, abs_of_nonneg
    (by rw [zpow_add₀ Real.goldenConj_ne_zero]; exact mul_self_nonneg _)]
private lemma odd_goldenConj_zpow_eq_neg_abs {m : ℤ} (hm : Odd m) :
    Real.goldenConj ^ m = -(|Real.goldenConj| ^ m) := by
  obtain ⟨k, rfl⟩ := hm
  have hneg : Real.goldenConj ^ (2 * k + 1) < 0 := by
    rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one, zpow_mul,
      show Real.goldenConj ^ (2 : ℤ) = Real.goldenConj ^ (2 : ℕ) by rfl]
    exact mul_neg_of_pos_of_neg (zpow_pos (sq_pos_of_neg goldenConj_neg) k) goldenConj_neg
  rw [← abs_zpow, abs_of_neg hneg, neg_neg]
private lemma hasSum_ceil_goldenRatio {m : ℤ} {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Real.goldenRatio ^ m) ^ n)
      (Real.sqrt (p / 2) / Real.sqrt (Real.goldenRatio ^ m) *
        Real.arctan (fibLucasHAbs p m Real.goldenRatio)) := by
  have h := hasSum_signed_pos_pow (fun _ hu ↦ hasSum_ceil_centralBinom_div_odd hu)
    (pos_of_four_mul_goldenRatio_zpow_abs_le hp) (zpow_pos Real.goldenRatio_pos m)
    ((mul_le_mul_of_nonneg_left (goldenRatio_zpow_le_abs m) (by positivity)).trans hp)
  rwa [← zpow_two_mul_eq_sq_zpow, show Real.goldenRatio ^ m = |Real.goldenRatio| ^ m by
    rw [abs_of_pos Real.goldenRatio_pos], ← fibLucasHAbs_def, abs_of_pos Real.goldenRatio_pos] at h
private lemma hasSum_floor_goldenRatio {m : ℤ} {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Real.goldenRatio ^ m) ^ n)
      (Real.sqrt (p / 2) / Real.sqrt (Real.goldenRatio ^ m) *
        Real.artanh (fibLucasHAbs p m Real.goldenRatio)) := by
  have h := hasSum_signed_pos_pow (fun _ hu ↦ hasSum_floor_centralBinom_div_odd hu)
    (pos_of_four_mul_goldenRatio_zpow_abs_le hp) (zpow_pos Real.goldenRatio_pos m)
    ((mul_le_mul_of_nonneg_left (goldenRatio_zpow_le_abs m) (by positivity)).trans hp)
  rwa [← zpow_two_mul_eq_sq_zpow, show Real.goldenRatio ^ m = |Real.goldenRatio| ^ m by
    rw [abs_of_pos Real.goldenRatio_pos], ← fibLucasHAbs_def, abs_of_pos Real.goldenRatio_pos] at h
private lemma hasSum_ceil_goldenConj_even {m : ℤ} {p : ℝ} (hm : Even m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Real.goldenConj ^ m) ^ n)
      (Real.sqrt (p / 2) / Real.sqrt (|Real.goldenConj| ^ m) *
        Real.arctan (fibLucasHAbs p m Real.goldenConj)) := by
  have h := hasSum_signed_pos_pow (fun _ hu ↦ hasSum_ceil_centralBinom_div_odd hu)
    (pos_of_four_mul_goldenRatio_zpow_abs_le hp)
    (zpow_pos (abs_pos.mpr Real.goldenConj_ne_zero) m)
    ((mul_le_mul_of_nonneg_left (abs_goldenConj_zpow_le_abs m) (by positivity)).trans hp)
  rw [← zpow_two_mul_eq_sq_abs_zpow, ← fibLucasHAbs_def] at h
  exact h.congr_fun fun n ↦ by rw [even_goldenConj_zpow_eq_abs hm]
private lemma hasSum_floor_goldenConj_even {m : ℤ} {p : ℝ} (hm : Even m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Real.goldenConj ^ m) ^ n)
      (Real.sqrt (p / 2) / Real.sqrt (|Real.goldenConj| ^ m) *
        Real.artanh (fibLucasHAbs p m Real.goldenConj)) := by
  have h := hasSum_signed_pos_pow (fun _ hu ↦ hasSum_floor_centralBinom_div_odd hu)
    (pos_of_four_mul_goldenRatio_zpow_abs_le hp)
    (zpow_pos (abs_pos.mpr Real.goldenConj_ne_zero) m)
    ((mul_le_mul_of_nonneg_left (abs_goldenConj_zpow_le_abs m) (by positivity)).trans hp)
  rw [← zpow_two_mul_eq_sq_abs_zpow, ← fibLucasHAbs_def] at h
  exact h.congr_fun fun n ↦ by rw [even_goldenConj_zpow_eq_abs hm]
private lemma hasSum_ceil_goldenConj_odd {m : ℤ} {p : ℝ} (hm : Odd m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Real.goldenConj ^ m) ^ n)
      (Real.sqrt (p / 2) / Real.sqrt (|Real.goldenConj| ^ m) *
        Real.artanh (fibLucasHAbs p m Real.goldenConj)) := by
  have h := hasSum_signed_pos_pow (fun _ hu ↦ hasSum_floor_centralBinom_div_odd hu)
    (pos_of_four_mul_goldenRatio_zpow_abs_le hp)
    (zpow_pos (abs_pos.mpr Real.goldenConj_ne_zero) m)
    ((mul_le_mul_of_nonneg_left (abs_goldenConj_zpow_le_abs m) (by positivity)).trans hp)
  rw [← zpow_two_mul_eq_sq_abs_zpow, ← fibLucasHAbs_def] at h
  refine h.congr_fun fun n ↦ ?_
  rw [odd_goldenConj_zpow_eq_neg_abs hm, neg_eq_neg_one_mul (|Real.goldenConj| ^ m), mul_pow,
    ← neg_one_ceil_mul_neg_one_pow']; ring
private lemma hasSum_floor_goldenConj_odd {m : ℤ} {p : ℝ} (hm : Odd m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Real.goldenConj ^ m) ^ n)
      (Real.sqrt (p / 2) / Real.sqrt (|Real.goldenConj| ^ m) *
        Real.arctan (fibLucasHAbs p m Real.goldenConj)) := by
  have h := hasSum_signed_pos_pow (fun _ hu ↦ hasSum_ceil_centralBinom_div_odd hu)
    (pos_of_four_mul_goldenRatio_zpow_abs_le hp)
    (zpow_pos (abs_pos.mpr Real.goldenConj_ne_zero) m)
    ((mul_le_mul_of_nonneg_left (abs_goldenConj_zpow_le_abs m) (by positivity)).trans hp)
  rw [← zpow_two_mul_eq_sq_abs_zpow, ← fibLucasHAbs_def] at h
  refine h.congr_fun fun n ↦ ?_
  rw [odd_goldenConj_zpow_eq_neg_abs hm, neg_eq_neg_one_mul (|Real.goldenConj| ^ m), mul_pow,
    ← neg_one_floor_mul_neg_one_pow']; ring

private lemma fib_odd_comb {m : ℤ} (s : ℤ) {p : ℝ} (hp : 0 < p) {ω : ℕ → ℝ} {A B : ℝ}
    (hα : HasSum (fun n : ℕ ↦ ω n * ((2 * n).choose n : ℝ) / (p ^ n * (2 * (n : ℝ) + 1)) *
        (Real.goldenRatio ^ m) ^ n) (Real.sqrt (p / 2) / Real.sqrt (Real.goldenRatio ^ m) * A))
    (hβ : HasSum (fun n : ℕ ↦ ω n * ((2 * n).choose n : ℝ) / (p ^ n * (2 * (n : ℝ) + 1)) *
        (Real.goldenConj ^ m) ^ n) (Real.sqrt (p / 2) / Real.sqrt (|Real.goldenConj| ^ m) * B)) :
    HasSum (fun n : ℕ ↦ ω n * ((2 * n).choose n : ℝ) / (p ^ n * (2 * (n : ℝ) + 1)) *
        (Int.fib (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 10) * (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) * A -
        Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) * B)) := by
  have hcomb := hasSum_intFib_of_zpow (s := s) hα hβ
  have hrhs : (Real.goldenRatio ^ s * (Real.sqrt (p / 2) / Real.sqrt (Real.goldenRatio ^ m) * A) -
        Real.goldenConj ^ s * (Real.sqrt (p / 2) / Real.sqrt (|Real.goldenConj| ^ m) * B)) /
      Real.sqrt 5 = Real.sqrt (p / 10) *
      (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) * A -
        Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) * B) := by
    rw [← sqrt_div_two_div_sqrt_five hp.le]; ring
  rwa [hrhs] at hcomb
private lemma lucas_odd_comb {m : ℤ} (s : ℤ) {p : ℝ} {ω : ℕ → ℝ} {A B : ℝ}
    (hα : HasSum (fun n : ℕ ↦ ω n * ((2 * n).choose n : ℝ) / (p ^ n * (2 * (n : ℝ) + 1)) *
        (Real.goldenRatio ^ m) ^ n) (Real.sqrt (p / 2) / Real.sqrt (Real.goldenRatio ^ m) * A))
    (hβ : HasSum (fun n : ℕ ↦ ω n * ((2 * n).choose n : ℝ) / (p ^ n * (2 * (n : ℝ) + 1)) *
        (Real.goldenConj ^ m) ^ n) (Real.sqrt (p / 2) / Real.sqrt (|Real.goldenConj| ^ m) * B)) :
    HasSum (fun n : ℕ ↦ ω n * ((2 * n).choose n : ℝ) / (p ^ n * (2 * (n : ℝ) + 1)) *
        (Int.lucas (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 2) * (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) * A +
        Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) * B)) := by
  have hcomb := hasSum_intLucas_of_zpow (s := s) hα hβ
  have hrhs : Real.goldenRatio ^ s * (Real.sqrt (p / 2) / Real.sqrt (Real.goldenRatio ^ m) * A) +
        Real.goldenConj ^ s * (Real.sqrt (p / 2) / Real.sqrt (|Real.goldenConj| ^ m) * B) =
      Real.sqrt (p / 2) * (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) * A +
        Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) * B) := by ring
  rwa [hrhs] at hcomb

/-- Ceiling-signed odd-denominator Fibonacci series for even $m$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_ceil_centralBinom_div_odd_fib_even {m : ℤ} (s : ℤ) {p : ℝ} (hm : Even m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 10) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenRatio) -
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenConj))) :=
  fib_odd_comb s (pos_of_four_mul_goldenRatio_zpow_abs_le hp)
    (hasSum_ceil_goldenRatio hp) (hasSum_ceil_goldenConj_even hm hp)

/-- `tsum` form of `hasSum_ceil_centralBinom_div_odd_fib_even`. -/
theorem tsum_ceil_centralBinom_div_odd_fib_even {m : ℤ} (s : ℤ) {p : ℝ} (hm : Even m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt (p / 10) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenRatio) -
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenConj)) :=
  (hasSum_ceil_centralBinom_div_odd_fib_even s hm hp).tsum_eq

/-- Ceiling-signed odd-denominator Fibonacci series for odd $m$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_ceil_centralBinom_div_odd_fib_odd {m : ℤ} (s : ℤ) {p : ℝ} (hm : Odd m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 10) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenRatio) -
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenConj))) :=
  fib_odd_comb s (pos_of_four_mul_goldenRatio_zpow_abs_le hp)
    (hasSum_ceil_goldenRatio hp) (hasSum_ceil_goldenConj_odd hm hp)

/-- `tsum` form of `hasSum_ceil_centralBinom_div_odd_fib_odd`. -/
theorem tsum_ceil_centralBinom_div_odd_fib_odd {m : ℤ} (s : ℤ) {p : ℝ} (hm : Odd m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt (p / 10) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenRatio) -
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenConj)) :=
  (hasSum_ceil_centralBinom_div_odd_fib_odd s hm hp).tsum_eq

/-- Ceiling-signed odd-denominator Lucas series for even $m$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_ceil_centralBinom_div_odd_lucas_even {m : ℤ} (s : ℤ) {p : ℝ} (hm : Even m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 2) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenRatio) +
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenConj))) :=
  lucas_odd_comb s (hasSum_ceil_goldenRatio hp) (hasSum_ceil_goldenConj_even hm hp)

/-- `tsum` form of `hasSum_ceil_centralBinom_div_odd_lucas_even`. -/
theorem tsum_ceil_centralBinom_div_odd_lucas_even {m : ℤ} (s : ℤ) {p : ℝ} (hm : Even m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt (p / 2) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenRatio) +
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenConj)) :=
  (hasSum_ceil_centralBinom_div_odd_lucas_even s hm hp).tsum_eq

/-- Ceiling-signed odd-denominator Lucas series for odd $m$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_ceil_centralBinom_div_odd_lucas_odd {m : ℤ} (s : ℤ) {p : ℝ} (hm : Odd m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 2) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenRatio) +
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenConj))) :=
  lucas_odd_comb s (hasSum_ceil_goldenRatio hp) (hasSum_ceil_goldenConj_odd hm hp)

/-- `tsum` form of `hasSum_ceil_centralBinom_div_odd_lucas_odd`. -/
theorem tsum_ceil_centralBinom_div_odd_lucas_odd {m : ℤ} (s : ℤ) {p : ℝ} (hm : Odd m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt (p / 2) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenRatio) +
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenConj)) :=
  (hasSum_ceil_centralBinom_div_odd_lucas_odd s hm hp).tsum_eq

/-- Floor-signed odd-denominator Fibonacci series for even $m$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_floor_centralBinom_div_odd_fib_even {m : ℤ} (s : ℤ) {p : ℝ} (hm : Even m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 10) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenRatio) -
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenConj))) :=
  fib_odd_comb s (pos_of_four_mul_goldenRatio_zpow_abs_le hp)
    (hasSum_floor_goldenRatio hp) (hasSum_floor_goldenConj_even hm hp)

/-- `tsum` form of `hasSum_floor_centralBinom_div_odd_fib_even`. -/
theorem tsum_floor_centralBinom_div_odd_fib_even {m : ℤ} (s : ℤ) {p : ℝ} (hm : Even m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt (p / 10) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenRatio) -
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenConj)) :=
  (hasSum_floor_centralBinom_div_odd_fib_even s hm hp).tsum_eq

/-- Floor-signed odd-denominator Fibonacci series for odd $m$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_floor_centralBinom_div_odd_fib_odd {m : ℤ} (s : ℤ) {p : ℝ} (hm : Odd m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 10) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenRatio) -
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenConj))) :=
  fib_odd_comb s (pos_of_four_mul_goldenRatio_zpow_abs_le hp)
    (hasSum_floor_goldenRatio hp) (hasSum_floor_goldenConj_odd hm hp)

/-- `tsum` form of `hasSum_floor_centralBinom_div_odd_fib_odd`. -/
theorem tsum_floor_centralBinom_div_odd_fib_odd {m : ℤ} (s : ℤ) {p : ℝ} (hm : Odd m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt (p / 10) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenRatio) -
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenConj)) :=
  (hasSum_floor_centralBinom_div_odd_fib_odd s hm hp).tsum_eq

/-- Floor-signed odd-denominator Lucas series for even $m$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_floor_centralBinom_div_odd_lucas_even {m : ℤ} (s : ℤ) {p : ℝ} (hm : Even m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 2) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenRatio) +
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenConj))) :=
  lucas_odd_comb s (hasSum_floor_goldenRatio hp) (hasSum_floor_goldenConj_even hm hp)

/-- `tsum` form of `hasSum_floor_centralBinom_div_odd_lucas_even`. -/
theorem tsum_floor_centralBinom_div_odd_lucas_even {m : ℤ} (s : ℤ) {p : ℝ} (hm : Even m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt (p / 2) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenRatio) +
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenConj)) :=
  (hasSum_floor_centralBinom_div_odd_lucas_even s hm hp).tsum_eq

/-- Floor-signed odd-denominator Lucas series for odd $m$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_floor_centralBinom_div_odd_lucas_odd {m : ℤ} (s : ℤ) {p : ℝ} (hm : Odd m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 2) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenRatio) +
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenConj))) :=
  lucas_odd_comb s (hasSum_floor_goldenRatio hp) (hasSum_floor_goldenConj_odd hm hp)

/-- `tsum` form of `hasSum_floor_centralBinom_div_odd_lucas_odd`. -/
theorem tsum_floor_centralBinom_div_odd_lucas_odd {m : ℤ} (s : ℤ) {p : ℝ} (hm : Odd m)
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt (p / 2) *
        (Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
            Real.artanh (fibLucasHAbs p m Real.goldenRatio) +
          Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
            Real.arctan (fibLucasHAbs p m Real.goldenConj)) :=
  (hasSum_floor_centralBinom_div_odd_lucas_odd s hm hp).tsum_eq

/-! ### Unified principal-branch complex odd-denominator series -/

private lemma ofReal_cpow_one_half_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt x : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]; push_cast; rfl
private lemma ofReal_cpow_one_half_of_neg {x : ℝ} (hx : x < 0) :
    (x : ℂ) ^ ((1 : ℂ) / 2) = Complex.I * (Real.sqrt (-x) : ℂ) := by
  set y : ℝ := -x; have hy : 0 < y := neg_pos.mpr hx
  have hx_eq : (x : ℂ) = Complex.exp ((Real.log y : ℂ) + (Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hy, Complex.exp_pi_mul_I]
    dsimp [y]; push_cast; ring
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne), hx_eq,
    Complex.log_exp (by simp [Real.pi_pos]) (by simp),
    show ((Real.log y : ℂ) + (Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / 2) =
      ((Real.log (Real.sqrt y) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      rw [Real.log_sqrt hy.le]; push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (Real.sqrt_pos.mpr hy),
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
private lemma fibLucasHComplex_ofReal_pos_pow {p z : ℝ} (hp : 0 < p) {m : ℤ} (hz : 0 < z ^ m) :
    fibLucasHComplex p m (z : ℂ) = (fibLucasHAbs p m z : ℂ) := by
  have hd1 : 0 ≤ p ^ 2 + 16 * z ^ (2 * m) := by rw [zpow_two_mul_eq_sq_abs_zpow]; positivity
  rw [fibLucasHComplex_def, fibLucasHAbs_def, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow,
    ofReal_cpow_one_half_of_nonneg hz.le,
    show ((p : ℂ) ^ 2 + 16 * ((z ^ (2 * m) : ℝ) : ℂ)) =
      ((p ^ 2 + 16 * z ^ (2 * m) : ℝ) : ℂ) by push_cast; rfl,
    ofReal_cpow_one_half_of_nonneg hd1,
    show ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) : ℂ) + (p : ℂ)) =
      ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + p : ℝ) : ℂ) by push_cast; rfl,
    ofReal_cpow_one_half_of_nonneg (by positivity),
    show z ^ m = |z| ^ m by rw [← abs_zpow, abs_of_pos hz]]; push_cast; rfl
private lemma fibLucasHComplex_ofReal_neg_pow {p z : ℝ} (hp : 0 < p) {m : ℤ} (hz : z ^ m < 0) :
    fibLucasHComplex p m (z : ℂ) = Complex.I * (fibLucasHAbs p m z : ℂ) := by
  have hd1 : 0 ≤ p ^ 2 + 16 * z ^ (2 * m) := by rw [zpow_two_mul_eq_sq_abs_zpow]; positivity
  rw [fibLucasHComplex_def, fibLucasHAbs_def, ← Complex.ofReal_zpow, ← Complex.ofReal_zpow,
    ofReal_cpow_one_half_of_neg hz, show -(z ^ m) = |z| ^ m by rw [← abs_zpow, abs_of_neg hz],
    show ((p : ℂ) ^ 2 + 16 * ((z ^ (2 * m) : ℝ) : ℂ)) =
      ((p ^ 2 + 16 * z ^ (2 * m) : ℝ) : ℂ) by push_cast; rfl,
    ofReal_cpow_one_half_of_nonneg hd1,
    show ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) : ℂ) + (p : ℂ)) =
      ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + p : ℝ) : ℂ) by push_cast; rfl,
    ofReal_cpow_one_half_of_nonneg (by positivity)]; push_cast; ring
private lemma complex_arctan_branch_pos {p z : ℝ} (hp : 0 < p) {m s : ℤ} (hz : 0 < z ^ m) :
    (z : ℂ) ^ s / (((z : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
        Complex.arctan (fibLucasHComplex p m (z : ℂ)) =
      ((z ^ s / Real.sqrt (|z| ^ m) * Real.arctan (fibLucasHAbs p m z) : ℝ) : ℂ) := by
  rw [fibLucasHComplex_ofReal_pos_pow hp hz, ← Complex.ofReal_arctan,
    ← Complex.ofReal_zpow z m, ofReal_cpow_one_half_of_nonneg hz.le,
    show z ^ m = |z| ^ m by rw [← abs_zpow, abs_of_pos hz], ← Complex.ofReal_zpow z s]
  push_cast; rfl
private lemma complex_artanh_branch_pos {p z : ℝ} (hp : 0 < p) {m s : ℤ} (hz : 0 < z ^ m) :
    (z : ℂ) ^ s / (((z : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
        complexArtanh (fibLucasHComplex p m (z : ℂ)) =
      ((z ^ s / Real.sqrt (|z| ^ m) * Real.artanh (fibLucasHAbs p m z) : ℝ) : ℂ) := by
  rw [fibLucasHComplex_ofReal_pos_pow hp hz,
    complexArtanh_ofReal (abs_lt.mpr (fibLucasHAbs_mem_Ioo hp m z)),
    ← Complex.ofReal_zpow z m, ofReal_cpow_one_half_of_nonneg hz.le,
    show z ^ m = |z| ^ m by rw [← abs_zpow, abs_of_pos hz], ← Complex.ofReal_zpow z s]
  push_cast; rfl
private lemma complex_arctan_branch_neg {p z : ℝ} (hp : 0 < p) {m s : ℤ} (hz : z ^ m < 0) :
    (z : ℂ) ^ s / (((z : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
        Complex.arctan (fibLucasHComplex p m (z : ℂ)) =
      ((z ^ s / Real.sqrt (|z| ^ m) * Real.artanh (fibLucasHAbs p m z) : ℝ) : ℂ) := by
  have hz_abs : -(z ^ m) = |z| ^ m := by rw [← abs_zpow, abs_of_neg hz]
  have hlt : |fibLucasHAbs p m z| < 1 := abs_lt.mpr (fibLucasHAbs_mem_Ioo hp m z)
  have hsq_ne : (Real.sqrt (|z| ^ m) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hz_abs ▸ neg_pos.mpr hz)).ne'
  rw [fibLucasHComplex_ofReal_neg_pow hp hz, arctan_mul_I (by simpa [Real.norm_eq_abs] using hlt),
    complexArtanh_ofReal hlt, ← Complex.ofReal_zpow z m, ofReal_cpow_one_half_of_neg hz, hz_abs,
    ← Complex.ofReal_zpow z s]; push_cast; field_simp [Complex.I_ne_zero, hsq_ne]
private lemma complex_artanh_branch_neg {p z : ℝ} (hp : 0 < p) {m s : ℤ} (hz : z ^ m < 0) :
    (z : ℂ) ^ s / (((z : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
        complexArtanh (fibLucasHComplex p m (z : ℂ)) =
      ((z ^ s / Real.sqrt (|z| ^ m) * Real.arctan (fibLucasHAbs p m z) : ℝ) : ℂ) := by
  have hz_abs : -(z ^ m) = |z| ^ m := by rw [← abs_zpow, abs_of_neg hz]
  have hlt : |fibLucasHAbs p m z| < 1 := abs_lt.mpr (fibLucasHAbs_mem_Ioo hp m z)
  have hsq_ne : (Real.sqrt (|z| ^ m) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hz_abs ▸ neg_pos.mpr hz)).ne'
  rw [fibLucasHComplex_ofReal_neg_pow hp hz,
    complexArtanh_mul_I (by simpa [Real.norm_eq_abs] using hlt), ← Complex.ofReal_arctan,
    ← Complex.ofReal_zpow z m, ofReal_cpow_one_half_of_neg hz, hz_abs,
    ← Complex.ofReal_zpow z s]; push_cast; field_simp [Complex.I_ne_zero, hsq_ne]

private lemma ofReal_hasSum_branch {f : ℕ → ℝ} {C : ℝ} {z : ℂ}
    (h1 : HasSum f C) (h2 : (C : ℂ) = z) : HasSum (fun n : ℕ ↦ (f n : ℂ)) z := by
  rw [← h2]; exact Complex.hasSum_ofReal.mpr h1
private lemma ofReal_arctan_parity {m s : ℤ} {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (Even m → (((Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
          Real.arctan (fibLucasHAbs p m Real.goldenRatio) : ℝ) : ℂ) =
        (Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
          Complex.arctan (fibLucasHComplex p m Real.goldenRatio) ∧
      ((Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
          Real.arctan (fibLucasHAbs p m Real.goldenConj) : ℝ) : ℂ) =
        (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
          Complex.arctan (fibLucasHComplex p m Real.goldenConj))) ∧
    (Odd m → (((Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
          Real.arctan (fibLucasHAbs p m Real.goldenRatio) : ℝ) : ℂ) =
        (Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
          Complex.arctan (fibLucasHComplex p m Real.goldenRatio) ∧
      ((Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
          Real.artanh (fibLucasHAbs p m Real.goldenConj) : ℝ) : ℂ) =
        (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
          Complex.arctan (fibLucasHComplex p m Real.goldenConj))) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp
  have hα := complex_arctan_branch_pos hp_pos (s := s) (zpow_pos Real.goldenRatio_pos m)
  rw [abs_of_pos Real.goldenRatio_pos] at hα
  refine ⟨fun hm ↦ ⟨hα.symm, ?_⟩, fun hm ↦ ⟨hα.symm, ?_⟩⟩
  · exact (complex_arctan_branch_pos hp_pos (s := s)
      (even_goldenConj_zpow_eq_abs hm ▸ zpow_pos (abs_pos.mpr Real.goldenConj_ne_zero) m)).symm
  · exact (complex_arctan_branch_neg hp_pos (s := s)
      (odd_goldenConj_zpow_eq_neg_abs hm ▸
        neg_neg_of_pos (zpow_pos (abs_pos.mpr Real.goldenConj_ne_zero) m))).symm
private lemma ofReal_artanh_parity {m s : ℤ} {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (Even m → (((Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
          Real.artanh (fibLucasHAbs p m Real.goldenRatio) : ℝ) : ℂ) =
        (Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
          complexArtanh (fibLucasHComplex p m Real.goldenRatio) ∧
      ((Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
          Real.artanh (fibLucasHAbs p m Real.goldenConj) : ℝ) : ℂ) =
        (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
          complexArtanh (fibLucasHComplex p m Real.goldenConj))) ∧
    (Odd m → (((Real.goldenRatio ^ s / Real.sqrt (Real.goldenRatio ^ m) *
          Real.artanh (fibLucasHAbs p m Real.goldenRatio) : ℝ) : ℂ) =
        (Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
          complexArtanh (fibLucasHComplex p m Real.goldenRatio) ∧
      ((Real.goldenConj ^ s / Real.sqrt (|Real.goldenConj| ^ m) *
          Real.arctan (fibLucasHAbs p m Real.goldenConj) : ℝ) : ℂ) =
        (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
          complexArtanh (fibLucasHComplex p m Real.goldenConj))) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp
  have hα := complex_artanh_branch_pos hp_pos (s := s) (zpow_pos Real.goldenRatio_pos m)
  rw [abs_of_pos Real.goldenRatio_pos] at hα
  refine ⟨fun hm ↦ ⟨hα.symm, ?_⟩, fun hm ↦ ⟨hα.symm, ?_⟩⟩
  · exact (complex_artanh_branch_pos hp_pos (s := s)
      (even_goldenConj_zpow_eq_abs hm ▸ zpow_pos (abs_pos.mpr Real.goldenConj_ne_zero) m)).symm
  · exact (complex_artanh_branch_neg hp_pos (s := s)
      (odd_goldenConj_zpow_eq_neg_abs hm ▸
        neg_neg_of_pos (zpow_pos (abs_pos.mpr Real.goldenConj_ne_zero) m))).symm

/-- Unified principal-branch complex ceiling-signed odd-denominator Fibonacci series for all
$m, s \in \mathbb{Z}$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_ofReal_ceil_centralBinom_div_odd_fib (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ))
      ((Real.sqrt (p / 10) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenRatio) -
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenConj))) := by
  rcases Int.even_or_odd m with hm | hm
  · exact ofReal_hasSum_branch (hasSum_ceil_centralBinom_div_odd_fib_even s hm hp) (by
      obtain ⟨h1, h2⟩ := (ofReal_arctan_parity (s := s) hp).1 hm
      simpa only [Complex.ofReal_mul, Complex.ofReal_sub] using congr_arg
        (fun z ↦ (Real.sqrt (p / 10) : ℂ) * z) (congr_arg₂ (· - ·) h1 h2))
  · exact ofReal_hasSum_branch (hasSum_ceil_centralBinom_div_odd_fib_odd s hm hp) (by
      obtain ⟨h1, h2⟩ := (ofReal_arctan_parity (s := s) hp).2 hm
      simpa only [Complex.ofReal_mul, Complex.ofReal_sub] using congr_arg
        (fun z ↦ (Real.sqrt (p / 10) : ℂ) * z) (congr_arg₂ (· - ·) h1 h2))

/-- `tsum` form of `hasSum_ofReal_ceil_centralBinom_div_odd_fib`. -/
theorem tsum_ofReal_ceil_centralBinom_div_odd_fib (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ)) =
      (Real.sqrt (p / 10) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenRatio) -
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenConj)) :=
  (hasSum_ofReal_ceil_centralBinom_div_odd_fib m s hp).tsum_eq

/-- Unified principal-branch complex ceiling-signed odd-denominator Lucas series for all
$m, s \in \mathbb{Z}$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_ofReal_ceil_centralBinom_div_odd_lucas (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ))
      ((Real.sqrt (p / 2) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenRatio) +
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenConj))) := by
  rcases Int.even_or_odd m with hm | hm
  · exact ofReal_hasSum_branch (hasSum_ceil_centralBinom_div_odd_lucas_even s hm hp) (by
      obtain ⟨h1, h2⟩ := (ofReal_arctan_parity (s := s) hp).1 hm
      simpa only [Complex.ofReal_mul, Complex.ofReal_add] using congr_arg
        (fun z ↦ (Real.sqrt (p / 2) : ℂ) * z) (congr_arg₂ (· + ·) h1 h2))
  · exact ofReal_hasSum_branch (hasSum_ceil_centralBinom_div_odd_lucas_odd s hm hp) (by
      obtain ⟨h1, h2⟩ := (ofReal_arctan_parity (s := s) hp).2 hm
      simpa only [Complex.ofReal_mul, Complex.ofReal_add] using congr_arg
        (fun z ↦ (Real.sqrt (p / 2) : ℂ) * z) (congr_arg₂ (· + ·) h1 h2))

/-- `tsum` form of `hasSum_ofReal_ceil_centralBinom_div_odd_lucas`. -/
theorem tsum_ofReal_ceil_centralBinom_div_odd_lucas (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ)) =
      (Real.sqrt (p / 2) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenRatio) +
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenConj)) :=
  (hasSum_ofReal_ceil_centralBinom_div_odd_lucas m s hp).tsum_eq

/-- Unified principal-branch complex floor-signed odd-denominator Fibonacci series for all
$m, s \in \mathbb{Z}$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_ofReal_floor_centralBinom_div_odd_fib (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ))
      ((Real.sqrt (p / 10) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenRatio) -
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenConj))) := by
  rcases Int.even_or_odd m with hm | hm
  · exact ofReal_hasSum_branch (hasSum_floor_centralBinom_div_odd_fib_even s hm hp) (by
      obtain ⟨h1, h2⟩ := (ofReal_artanh_parity (s := s) hp).1 hm
      simpa only [Complex.ofReal_mul, Complex.ofReal_sub] using congr_arg
        (fun z ↦ (Real.sqrt (p / 10) : ℂ) * z) (congr_arg₂ (· - ·) h1 h2))
  · exact ofReal_hasSum_branch (hasSum_floor_centralBinom_div_odd_fib_odd s hm hp) (by
      obtain ⟨h1, h2⟩ := (ofReal_artanh_parity (s := s) hp).2 hm
      simpa only [Complex.ofReal_mul, Complex.ofReal_sub] using congr_arg
        (fun z ↦ (Real.sqrt (p / 10) : ℂ) * z) (congr_arg₂ (· - ·) h1 h2))

/-- `tsum` form of `hasSum_ofReal_floor_centralBinom_div_odd_fib`. -/
theorem tsum_ofReal_floor_centralBinom_div_odd_fib (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ)) =
      (Real.sqrt (p / 10) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenRatio) -
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenConj)) :=
  (hasSum_ofReal_floor_centralBinom_div_odd_fib m s hp).tsum_eq

/-- Unified principal-branch complex floor-signed odd-denominator Lucas series for all
$m, s \in \mathbb{Z}$ and $p \ge 4\alpha^{|m|}$. -/
theorem hasSum_ofReal_floor_centralBinom_div_odd_lucas (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    HasSum (fun n : ℕ ↦ (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ))
      ((Real.sqrt (p / 2) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenRatio) +
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenConj))) := by
  rcases Int.even_or_odd m with hm | hm
  · exact ofReal_hasSum_branch (hasSum_floor_centralBinom_div_odd_lucas_even s hm hp) (by
      obtain ⟨h1, h2⟩ := (ofReal_artanh_parity (s := s) hp).1 hm
      simpa only [Complex.ofReal_mul, Complex.ofReal_add] using congr_arg
        (fun z ↦ (Real.sqrt (p / 2) : ℂ) * z) (congr_arg₂ (· + ·) h1 h2))
  · exact ofReal_hasSum_branch (hasSum_floor_centralBinom_div_odd_lucas_odd s hm hp) (by
      obtain ⟨h1, h2⟩ := (ofReal_artanh_parity (s := s) hp).2 hm
      simpa only [Complex.ofReal_mul, Complex.ofReal_add] using congr_arg
        (fun z ↦ (Real.sqrt (p / 2) : ℂ) * z) (congr_arg₂ (· + ·) h1 h2))

/-- `tsum` form of `hasSum_ofReal_floor_centralBinom_div_odd_lucas`. -/
theorem tsum_ofReal_floor_centralBinom_div_odd_lucas (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ)) =
      (Real.sqrt (p / 2) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenRatio) +
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenConj)) :=
  (hasSum_ofReal_floor_centralBinom_div_odd_lucas m s hp).tsum_eq

/-- Real `tsum` of the ceiling-signed odd-denominator Fibonacci series equals the real part of the
unified principal-branch complex formula, whose imaginary part vanishes. -/
theorem tsum_ceil_centralBinom_div_odd_fib_eq_re (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ)) =
      ((Real.sqrt (p / 10) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenRatio) -
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenConj))).re ∧
      ((Real.sqrt (p / 10) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenRatio) -
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenConj))).im = 0 := by
  have hc := tsum_ofReal_ceil_centralBinom_div_odd_fib m s hp
  rw [← Complex.ofReal_tsum] at hc
  exact ⟨by rw [← hc, Complex.ofReal_re], by rw [← hc, Complex.ofReal_im]⟩

/-- Specialization of `tsum_ofReal_ceil_centralBinom_div_odd_fib` to $0 \le m$ under
$4\alpha^m \le p$. -/
theorem tsum_ofReal_ceil_centralBinom_div_odd_fib_of_nonneg {m : ℤ} (hm : 0 ≤ m) (s : ℤ)
    {p : ℝ} (hp : 4 * Real.goldenRatio ^ m ≤ p) :
    (∑' n : ℕ, (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ)) =
      (Real.sqrt (p / 10) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenRatio) -
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenConj)) :=
  tsum_ofReal_ceil_centralBinom_div_odd_fib m s (by rwa [abs_of_nonneg hm])

/-- Specialization of `tsum_ofReal_ceil_centralBinom_div_odd_lucas` to $0 \le m$ under
$4\alpha^m \le p$. -/
theorem tsum_ofReal_ceil_centralBinom_div_odd_lucas_of_nonneg {m : ℤ} (hm : 0 ≤ m) (s : ℤ)
    {p : ℝ} (hp : 4 * Real.goldenRatio ^ m ≤ p) :
    (∑' n : ℕ, (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ)) =
      (Real.sqrt (p / 2) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenRatio) +
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            Complex.arctan (fibLucasHComplex p m Real.goldenConj)) :=
  tsum_ofReal_ceil_centralBinom_div_odd_lucas m s (by rwa [abs_of_nonneg hm])

/-- Specialization of `tsum_ofReal_floor_centralBinom_div_odd_fib` to $0 \le m$ under
$4\alpha^m \le p$. -/
theorem tsum_ofReal_floor_centralBinom_div_odd_fib_of_nonneg {m : ℤ} (hm : 0 ≤ m) (s : ℤ)
    {p : ℝ} (hp : 4 * Real.goldenRatio ^ m ≤ p) :
    (∑' n : ℕ, (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.fib (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ)) =
      (Real.sqrt (p / 10) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenRatio) -
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenConj)) :=
  tsum_ofReal_floor_centralBinom_div_odd_fib m s (by rwa [abs_of_nonneg hm])

/-- Specialization of `tsum_ofReal_floor_centralBinom_div_odd_lucas` to $0 \le m$ under
$4\alpha^m \le p$. -/
theorem tsum_ofReal_floor_centralBinom_div_odd_lucas_of_nonneg {m : ℤ} (hm : 0 ≤ m) (s : ℤ)
    {p : ℝ} (hp : 4 * Real.goldenRatio ^ m ≤ p) :
    (∑' n : ℕ, (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        (p ^ n * (2 * (n : ℝ) + 1)) * (Int.lucas (m * (n : ℤ) + s) : ℝ) : ℝ) : ℂ)) =
      (Real.sqrt (p / 2) : ℂ) *
        ((Real.goldenRatio : ℂ) ^ s / (((Real.goldenRatio : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenRatio) +
          (Real.goldenConj : ℂ) ^ s / (((Real.goldenConj : ℂ) ^ m) ^ ((1 : ℂ) / 2)) *
            complexArtanh (fibLucasHComplex p m Real.goldenConj)) :=
  tsum_ofReal_floor_centralBinom_div_odd_lucas m s (by rwa [abs_of_nonneg hm])

/-! ### Unweighted Fibonacci and Lucas central-binomial series -/

private lemma rRad_scale {p : ℝ} (hp : 0 < p) (m : ℤ) (z : ℝ) (sgn : ℝ) :
    Real.sqrt ((Real.sqrt (1 + (4 * z ^ m / p) ^ 2) + sgn * (4 * z ^ m / p)) /
        (1 + (4 * z ^ m / p) ^ 2)) =
      Real.sqrt p *
        Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + sgn * (4 * z ^ m)) /
          (p ^ 2 + 16 * z ^ (2 * m))) := by
  have hd : 0 < p ^ 2 + 16 * z ^ (2 * m) := by rw [zpow_two_mul_eq_sq_abs_zpow]; positivity
  have h1 : 1 + (4 * z ^ m / p) ^ 2 = (p ^ 2 + 16 * z ^ (2 * m)) / p ^ 2 := by
    rw [div_pow, mul_pow, ← zpow_two_mul_eq_sq_zpow]; field_simp [hp.ne']; ring
  have h2 : Real.sqrt (1 + (4 * z ^ m / p) ^ 2) =
      Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) / p := by
    rw [h1, Real.sqrt_div hd.le, Real.sqrt_sq hp.le]
  rw [h2, h1, show (Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) / p + sgn * (4 * z ^ m / p)) /
        ((p ^ 2 + 16 * z ^ (2 * m)) / p ^ 2) =
      p * ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + sgn * (4 * z ^ m)) /
        (p ^ 2 + 16 * z ^ (2 * m))) by field_simp [hp.ne', hd.ne'],
    Real.sqrt_mul hp.le]
private lemma abs_four_mul_zpow_div_le_one {m : ℤ} {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| ≤ p)
    {z : ℝ} (hz : |z| ^ m ≤ Real.goldenRatio ^ |m|) : |4 * z ^ m / p| ≤ 1 := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_zpow, abs_of_pos hp_pos,
    div_le_one hp_pos]
  linarith
private lemma abs_four_mul_zpow_div_lt_one {m : ℤ} {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p)
    {z : ℝ} (hz : |z| ^ m ≤ Real.goldenRatio ^ |m|) : |4 * z ^ m / p| < 1 := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp.le
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_zpow, abs_of_pos hp_pos,
    div_lt_one hp_pos]
  linarith
private lemma unweighted_term_eq {p z : ℝ} (hp : 0 < p) (m : ℤ) (ω : ℕ → ℝ) (n : ℕ) :
    ω n * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * (4 * z ^ m / p) ^ n =
      ω n * ((2 * n).choose n : ℝ) / p ^ n * (z ^ m) ^ n := by
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  have hpne : p ^ n ≠ 0 := pow_ne_zero n hp.ne'
  have h4ne : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [h4, div_pow, mul_pow]; field_simp [hpne, h4ne]
private lemma hasSum_ceil_base (m : ℤ) {p z : ℝ} (hp : 0 < p) (hz : |4 * z ^ m / p| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
        (z ^ m) ^ n) (Real.sqrt p * fibLucasRNeg p m z) := by
  have h := (hasSum_ceil_centralBinom hz).congr_fun
    (fun n ↦ (unweighted_term_eq (z := z) hp m (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) n).symm)
  rwa [show Real.sqrt (1 + (4 * z ^ m / p) ^ 2) - 4 * z ^ m / p =
      Real.sqrt (1 + (4 * z ^ m / p) ^ 2) + (-1) * (4 * z ^ m / p) by ring,
    rRad_scale hp m z (-1), show Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + (-1) * (4 * z ^ m) =
      Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) - 4 * z ^ m by ring, ← fibLucasRNeg_def] at h
private lemma hasSum_floor_base (m : ℤ) {p z : ℝ} (hp : 0 < p) (hz : |4 * z ^ m / p| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
        (z ^ m) ^ n) (Real.sqrt p * fibLucasRPos p m z) := by
  have h := (hasSum_floor_centralBinom hz).congr_fun
    (fun n ↦ (unweighted_term_eq (z := z) hp m (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) n).symm)
  rwa [show Real.sqrt (1 + (4 * z ^ m / p) ^ 2) + 4 * z ^ m / p =
      Real.sqrt (1 + (4 * z ^ m / p) ^ 2) + 1 * (4 * z ^ m / p) by ring,
    rRad_scale hp m z 1, one_mul, ← fibLucasRPos_def] at h
private lemma tendsto_ceil_base (m : ℤ) {p z : ℝ} (hp : 0 < p) (hz : |4 * z ^ m / p| ≤ 1) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n * (z ^ m) ^ n) atTop
      (𝓝 (Real.sqrt p * fibLucasRNeg p m z)) := by
  have h := (tendsto_sum_ceil_centralBinom hz).congr fun N ↦ Finset.sum_congr rfl fun n _ ↦
    unweighted_term_eq (z := z) hp m (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) n
  rwa [show Real.sqrt (1 + (4 * z ^ m / p) ^ 2) - 4 * z ^ m / p =
      Real.sqrt (1 + (4 * z ^ m / p) ^ 2) + (-1) * (4 * z ^ m / p) by ring,
    rRad_scale hp m z (-1), show Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + (-1) * (4 * z ^ m) =
      Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) - 4 * z ^ m by ring, ← fibLucasRNeg_def] at h
private lemma tendsto_floor_base (m : ℤ) {p z : ℝ} (hp : 0 < p) (hz : |4 * z ^ m / p| ≤ 1) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n * (z ^ m) ^ n) atTop
      (𝓝 (Real.sqrt p * fibLucasRPos p m z)) := by
  have h := (tendsto_sum_floor_centralBinom hz).congr fun N ↦ Finset.sum_congr rfl fun n _ ↦
    unweighted_term_eq (z := z) hp m (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) n
  rwa [show Real.sqrt (1 + (4 * z ^ m / p) ^ 2) + 4 * z ^ m / p =
      Real.sqrt (1 + (4 * z ^ m / p) ^ 2) + 1 * (4 * z ^ m / p) by ring,
    rRad_scale hp m z 1, one_mul, ← fibLucasRPos_def] at h
private lemma unweighted_fib_rhs {p : ℝ} (hp : 0 ≤ p) (s : ℤ) (A B : ℝ) :
    (Real.goldenRatio ^ s * (Real.sqrt p * A) - Real.goldenConj ^ s * (Real.sqrt p * B)) /
      Real.sqrt 5 = Real.sqrt (p / 5) * (Real.goldenRatio ^ s * A - Real.goldenConj ^ s * B) := by
  rw [Real.sqrt_div hp]; ring
private lemma unweighted_lucas_rhs (p : ℝ) (s : ℤ) (A B : ℝ) :
    Real.goldenRatio ^ s * (Real.sqrt p * A) + Real.goldenConj ^ s * (Real.sqrt p * B) =
      Real.sqrt p * (Real.goldenRatio ^ s * A + Real.goldenConj ^ s * B) := by ring

/-- Ceiling-signed central-binomial Fibonacci series for $p > 4\alpha^{|m|}$. -/
theorem hasSum_ceil_centralBinom_fib (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
        (Int.fib (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 5) *
        (Real.goldenRatio ^ s * fibLucasRNeg p m Real.goldenRatio -
          Real.goldenConj ^ s * fibLucasRNeg p m Real.goldenConj)) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp.le
  have hcomb := hasSum_intFib_of_zpow (s := s)
    (hasSum_ceil_base m hp_pos (abs_four_mul_zpow_div_lt_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (hasSum_ceil_base m hp_pos (abs_four_mul_zpow_div_lt_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [unweighted_fib_rhs hp_pos.le] at hcomb

/-- `tsum` form of `hasSum_ceil_centralBinom_fib`. -/
theorem tsum_ceil_centralBinom_fib (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
        (Int.fib (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt (p / 5) *
        (Real.goldenRatio ^ s * fibLucasRNeg p m Real.goldenRatio -
          Real.goldenConj ^ s * fibLucasRNeg p m Real.goldenConj) :=
  (hasSum_ceil_centralBinom_fib m s hp).tsum_eq

/-- Ceiling-signed central-binomial Lucas series for $p > 4\alpha^{|m|}$. -/
theorem hasSum_ceil_centralBinom_lucas (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
        (Int.lucas (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt p *
        (Real.goldenRatio ^ s * fibLucasRNeg p m Real.goldenRatio +
          Real.goldenConj ^ s * fibLucasRNeg p m Real.goldenConj)) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp.le
  have hcomb := hasSum_intLucas_of_zpow (s := s)
    (hasSum_ceil_base m hp_pos (abs_four_mul_zpow_div_lt_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (hasSum_ceil_base m hp_pos (abs_four_mul_zpow_div_lt_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [unweighted_lucas_rhs] at hcomb

/-- `tsum` form of `hasSum_ceil_centralBinom_lucas`. -/
theorem tsum_ceil_centralBinom_lucas (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
        (Int.lucas (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt p *
        (Real.goldenRatio ^ s * fibLucasRNeg p m Real.goldenRatio +
          Real.goldenConj ^ s * fibLucasRNeg p m Real.goldenConj) :=
  (hasSum_ceil_centralBinom_lucas m s hp).tsum_eq

/-- Floor-signed central-binomial Fibonacci series for $p > 4\alpha^{|m|}$. -/
theorem hasSum_floor_centralBinom_fib (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
        (Int.fib (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt (p / 5) *
        (Real.goldenRatio ^ s * fibLucasRPos p m Real.goldenRatio -
          Real.goldenConj ^ s * fibLucasRPos p m Real.goldenConj)) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp.le
  have hcomb := hasSum_intFib_of_zpow (s := s)
    (hasSum_floor_base m hp_pos (abs_four_mul_zpow_div_lt_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (hasSum_floor_base m hp_pos (abs_four_mul_zpow_div_lt_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [unweighted_fib_rhs hp_pos.le] at hcomb

/-- `tsum` form of `hasSum_floor_centralBinom_fib`. -/
theorem tsum_floor_centralBinom_fib (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
        (Int.fib (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt (p / 5) *
        (Real.goldenRatio ^ s * fibLucasRPos p m Real.goldenRatio -
          Real.goldenConj ^ s * fibLucasRPos p m Real.goldenConj) :=
  (hasSum_floor_centralBinom_fib m s hp).tsum_eq

/-- Floor-signed central-binomial Lucas series for $p > 4\alpha^{|m|}$. -/
theorem hasSum_floor_centralBinom_lucas (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
        (Int.lucas (m * (n : ℤ) + s) : ℝ))
      (Real.sqrt p *
        (Real.goldenRatio ^ s * fibLucasRPos p m Real.goldenRatio +
          Real.goldenConj ^ s * fibLucasRPos p m Real.goldenConj)) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp.le
  have hcomb := hasSum_intLucas_of_zpow (s := s)
    (hasSum_floor_base m hp_pos (abs_four_mul_zpow_div_lt_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (hasSum_floor_base m hp_pos (abs_four_mul_zpow_div_lt_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [unweighted_lucas_rhs] at hcomb

/-- `tsum` form of `hasSum_floor_centralBinom_lucas`. -/
theorem tsum_floor_centralBinom_lucas (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
        (Int.lucas (m * (n : ℤ) + s) : ℝ)) =
      Real.sqrt p *
        (Real.goldenRatio ^ s * fibLucasRPos p m Real.goldenRatio +
          Real.goldenConj ^ s * fibLucasRPos p m Real.goldenConj) :=
  (hasSum_floor_centralBinom_lucas m s hp).tsum_eq

/-- Ordered partial-sum convergence of the ceiling-signed central-binomial Fibonacci series for
$p \ge 4\alpha^{|m|}$ (including boundary). -/
theorem tendsto_sum_ceil_centralBinom_fib (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
          (Int.fib (m * (n : ℤ) + s) : ℝ)) atTop
      (𝓝 (Real.sqrt (p / 5) *
        (Real.goldenRatio ^ s * fibLucasRNeg p m Real.goldenRatio -
          Real.goldenConj ^ s * fibLucasRNeg p m Real.goldenConj))) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp
  have hcomb := tendsto_sum_intFib_of_zpow (s := s)
    (tendsto_ceil_base m hp_pos (abs_four_mul_zpow_div_le_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (tendsto_ceil_base m hp_pos (abs_four_mul_zpow_div_le_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [unweighted_fib_rhs hp_pos.le] at hcomb

/-- Ordered partial-sum convergence of the ceiling-signed central-binomial Lucas series for
$p \ge 4\alpha^{|m|}$ (including boundary). -/
theorem tendsto_sum_ceil_centralBinom_lucas (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
          (Int.lucas (m * (n : ℤ) + s) : ℝ)) atTop
      (𝓝 (Real.sqrt p *
        (Real.goldenRatio ^ s * fibLucasRNeg p m Real.goldenRatio +
          Real.goldenConj ^ s * fibLucasRNeg p m Real.goldenConj))) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp
  have hcomb := tendsto_sum_intLucas_of_zpow (s := s)
    (tendsto_ceil_base m hp_pos (abs_four_mul_zpow_div_le_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (tendsto_ceil_base m hp_pos (abs_four_mul_zpow_div_le_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [unweighted_lucas_rhs] at hcomb

/-- Ordered partial-sum convergence of the floor-signed central-binomial Fibonacci series for
$p \ge 4\alpha^{|m|}$ (including boundary). -/
theorem tendsto_sum_floor_centralBinom_fib (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
          (Int.fib (m * (n : ℤ) + s) : ℝ)) atTop
      (𝓝 (Real.sqrt (p / 5) *
        (Real.goldenRatio ^ s * fibLucasRPos p m Real.goldenRatio -
          Real.goldenConj ^ s * fibLucasRPos p m Real.goldenConj))) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp
  have hcomb := tendsto_sum_intFib_of_zpow (s := s)
    (tendsto_floor_base m hp_pos (abs_four_mul_zpow_div_le_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (tendsto_floor_base m hp_pos (abs_four_mul_zpow_div_le_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [unweighted_fib_rhs hp_pos.le] at hcomb

/-- Ordered partial-sum convergence of the floor-signed central-binomial Lucas series for
$p \ge 4\alpha^{|m|}$ (including boundary). -/
theorem tendsto_sum_floor_centralBinom_lucas (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| ≤ p) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / p ^ n *
          (Int.lucas (m * (n : ℤ) + s) : ℝ)) atTop
      (𝓝 (Real.sqrt p *
        (Real.goldenRatio ^ s * fibLucasRPos p m Real.goldenRatio +
          Real.goldenConj ^ s * fibLucasRPos p m Real.goldenConj))) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp
  have hcomb := tendsto_sum_intLucas_of_zpow (s := s)
    (tendsto_floor_base m hp_pos (abs_four_mul_zpow_div_le_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (tendsto_floor_base m hp_pos (abs_four_mul_zpow_div_le_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [unweighted_lucas_rhs] at hcomb

/-! ### Weighted Fibonacci and Lucas central-binomial series -/

private lemma weighted_term_eq {p z : ℝ} (hp : 0 < p) (m : ℤ) (ω : ℕ → ℝ) (n : ℕ) :
    ω n * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * (4 * z ^ m / p) ^ n =
      ω n * (n : ℝ) * ((2 * n).choose n : ℝ) / p ^ n * (z ^ m) ^ n := by
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  have hpne : p ^ n ≠ 0 := pow_ne_zero n hp.ne'
  have h4ne : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [h4, div_pow, mul_pow]; field_simp [hpne, h4ne]
private lemma weighted_scale {p : ℝ} (hp : 0 < p) (m : ℤ) (z c : ℝ) (hc : c = 1 ∨ c = -1) :
    (c * ((4 * z ^ m / p) / 2)) *
        (Real.sqrt (1 + (4 * z ^ m / p) ^ 2) - c * 2 * (4 * z ^ m / p)) *
        Real.sqrt ((Real.sqrt (1 + (4 * z ^ m / p) ^ 2) + c * (4 * z ^ m / p)) /
          (1 + (4 * z ^ m / p) ^ 2) ^ 3) =
      -2 * Real.sqrt p * (z ^ m * ((8 * z ^ m - c * Real.sqrt (p ^ 2 + 16 * z ^ (2 * m))) *
        Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + c * (4 * z ^ m)) /
          (p ^ 2 + 16 * z ^ (2 * m)) ^ 3))) := by
  have hd : 0 < p ^ 2 + 16 * z ^ (2 * m) := by rw [zpow_two_mul_eq_sq_abs_zpow]; positivity
  have h1 : 1 + (4 * z ^ m / p) ^ 2 = (p ^ 2 + 16 * z ^ (2 * m)) / p ^ 2 := by
    rw [div_pow, mul_pow, ← zpow_two_mul_eq_sq_zpow]; field_simp [hp.ne']; ring
  have h2 : Real.sqrt (1 + (4 * z ^ m / p) ^ 2) =
      Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) / p := by
    rw [h1, Real.sqrt_div hd.le, Real.sqrt_sq hp.le]
  have hsq : Real.sqrt ((Real.sqrt (1 + (4 * z ^ m / p) ^ 2) + c * (4 * z ^ m / p)) /
        (1 + (4 * z ^ m / p) ^ 2) ^ 3) =
      p ^ 2 * Real.sqrt p *
        Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + c * (4 * z ^ m)) /
          (p ^ 2 + 16 * z ^ (2 * m)) ^ 3) := by
    rw [h2, h1, show (Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) / p + c * (4 * z ^ m / p)) /
          ((p ^ 2 + 16 * z ^ (2 * m)) / p ^ 2) ^ 3 =
        (p ^ 2 * Real.sqrt p) ^ 2 *
          ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + c * (4 * z ^ m)) /
            (p ^ 2 + 16 * z ^ (2 * m)) ^ 3) by
        rw [mul_pow, Real.sq_sqrt hp.le]; field_simp [hp.ne', hd.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hsq, h2]
  rcases hc with rfl | rfl <;> field_simp [hp.ne'] <;> ring
private lemma hasSum_floor_mul_base (m : ℤ) {p z : ℝ} (hp : 0 < p) (hz : |4 * z ^ m / p| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) /
        p ^ n * (z ^ m) ^ n) (-2 * Real.sqrt p * (z ^ m * fibLucasTPos p m z)) := by
  have h := (hasSum_floor_mul_centralBinom hz).congr_fun
    (fun n ↦ (weighted_term_eq (z := z) hp m (fun k ↦ (-1 : ℝ) ^ (⌊(k : ℝ) / 2⌋ : ℤ)) n).symm)
  have hs := weighted_scale hp m z 1 (Or.inl rfl)
  simp only [one_mul, ← fibLucasTPos_def] at hs
  rwa [hs] at h
private lemma hasSum_ceil_mul_base (m : ℤ) {p z : ℝ} (hp : 0 < p) (hz : |4 * z ^ m / p| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) /
        p ^ n * (z ^ m) ^ n) (-2 * Real.sqrt p * (z ^ m * fibLucasTNeg p m z)) := by
  have h := (hasSum_ceil_mul_centralBinom hz).congr_fun
    (fun n ↦ (weighted_term_eq (z := z) hp m (fun k ↦ (-1 : ℝ) ^ (⌈(k : ℝ) / 2⌉ : ℤ)) n).symm)
  have hs := weighted_scale hp m z (-1) (Or.inr rfl)
  rw [show -1 * ((4 * z ^ m / p) / 2) *
        (Real.sqrt (1 + (4 * z ^ m / p) ^ 2) - -1 * 2 * (4 * z ^ m / p)) =
      -((4 * z ^ m / p) / 2) * (Real.sqrt (1 + (4 * z ^ m / p) ^ 2) + 2 * (4 * z ^ m / p))
        by ring,
    show Real.sqrt (1 + (4 * z ^ m / p) ^ 2) + -1 * (4 * z ^ m / p) =
      Real.sqrt (1 + (4 * z ^ m / p) ^ 2) - 4 * z ^ m / p by ring,
    show -2 * Real.sqrt p * (z ^ m * ((8 * z ^ m - -1 * Real.sqrt (p ^ 2 + 16 * z ^ (2 * m))) *
        Real.sqrt ((Real.sqrt (p ^ 2 + 16 * z ^ (2 * m)) + -1 * (4 * z ^ m)) /
          (p ^ 2 + 16 * z ^ (2 * m)) ^ 3))) =
      -2 * Real.sqrt p * (z ^ m * fibLucasTNeg p m z) by
    rw [fibLucasTNeg_def]; simp only [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg]] at hs
  rwa [hs] at h
private lemma weighted_fib_rhs (p : ℝ) (m s : ℤ) (T : ℝ → ℝ) :
    (Real.goldenRatio ^ s * (-2 * Real.sqrt p * (Real.goldenRatio ^ m * T Real.goldenRatio)) -
        Real.goldenConj ^ s * (-2 * Real.sqrt p * (Real.goldenConj ^ m * T Real.goldenConj))) /
      Real.sqrt 5 = -(2 * Real.sqrt 5 / 5) * Real.sqrt p *
      (Real.goldenRatio ^ (m + s) * T Real.goldenRatio -
        Real.goldenConj ^ (m + s) * T Real.goldenConj) := by
  have h5ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]
  field_simp [h5ne]; rw [h5sq]; ring
private lemma weighted_lucas_rhs (p : ℝ) (m s : ℤ) (T : ℝ → ℝ) :
    Real.goldenRatio ^ s * (-2 * Real.sqrt p * (Real.goldenRatio ^ m * T Real.goldenRatio)) +
        Real.goldenConj ^ s * (-2 * Real.sqrt p * (Real.goldenConj ^ m * T Real.goldenConj)) =
      -2 * Real.sqrt p * (Real.goldenRatio ^ (m + s) * T Real.goldenRatio +
        Real.goldenConj ^ (m + s) * T Real.goldenConj) := by
  rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]; ring
private lemma hasSum_succ_of_zero {f : ℕ → ℝ} {S : ℝ} (hf0 : f 0 = 0) (h : HasSum f S) :
    HasSum (fun n : ℕ ↦ f (n + 1)) S :=
  (hasSum_nat_add_iff (f := f) 1).mpr
    (by simpa only [Finset.sum_range_one, hf0, add_zero] using h)

/-- Floor-signed weighted central-binomial Fibonacci series for $p > 4\alpha^{|m|}$. -/
theorem hasSum_floor_mul_centralBinom_fib (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) /
        p ^ n * (Int.fib (m * (n : ℤ) + s) : ℝ))
      (-(2 * Real.sqrt 5 / 5) * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTPos p m Real.goldenRatio -
          Real.goldenConj ^ (m + s) * fibLucasTPos p m Real.goldenConj)) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp.le
  have hcomb := hasSum_intFib_of_zpow (s := s)
    (hasSum_floor_mul_base m hp_pos (abs_four_mul_zpow_div_lt_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (hasSum_floor_mul_base m hp_pos
      (abs_four_mul_zpow_div_lt_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [weighted_fib_rhs] at hcomb

/-- `tsum` form of `hasSum_floor_mul_centralBinom_fib`. -/
theorem tsum_floor_mul_centralBinom_fib (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) /
        p ^ n * (Int.fib (m * (n : ℤ) + s) : ℝ)) =
      -(2 * Real.sqrt 5 / 5) * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTPos p m Real.goldenRatio -
          Real.goldenConj ^ (m + s) * fibLucasTPos p m Real.goldenConj) :=
  (hasSum_floor_mul_centralBinom_fib m s hp).tsum_eq

/-- Shifted $n + 1$ form of `hasSum_floor_mul_centralBinom_fib` starting at $n = 1$. -/
theorem hasSum_floor_mul_centralBinom_fib_succ (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) * ((n + 1 : ℕ) : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / p ^ (n + 1) *
        (Int.fib (m * ((n + 1 : ℕ) : ℤ) + s) : ℝ))
      (-(2 * Real.sqrt 5 / 5) * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTPos p m Real.goldenRatio -
          Real.goldenConj ^ (m + s) * fibLucasTPos p m Real.goldenConj)) :=
  hasSum_succ_of_zero (by simp) (hasSum_floor_mul_centralBinom_fib m s hp)

/-- Floor-signed weighted central-binomial Lucas series for $p > 4\alpha^{|m|}$. -/
theorem hasSum_floor_mul_centralBinom_lucas (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) /
        p ^ n * (Int.lucas (m * (n : ℤ) + s) : ℝ))
      (-2 * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTPos p m Real.goldenRatio +
          Real.goldenConj ^ (m + s) * fibLucasTPos p m Real.goldenConj)) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp.le
  have hcomb := hasSum_intLucas_of_zpow (s := s)
    (hasSum_floor_mul_base m hp_pos (abs_four_mul_zpow_div_lt_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (hasSum_floor_mul_base m hp_pos
      (abs_four_mul_zpow_div_lt_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [weighted_lucas_rhs] at hcomb

/-- `tsum` form of `hasSum_floor_mul_centralBinom_lucas`. -/
theorem tsum_floor_mul_centralBinom_lucas (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) /
        p ^ n * (Int.lucas (m * (n : ℤ) + s) : ℝ)) =
      (-2 * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTPos p m Real.goldenRatio +
          Real.goldenConj ^ (m + s) * fibLucasTPos p m Real.goldenConj)) :=
  (hasSum_floor_mul_centralBinom_lucas m s hp).tsum_eq

/-- Shifted $n + 1$ form of `hasSum_floor_mul_centralBinom_lucas` starting at $n = 1$. -/
theorem hasSum_floor_mul_centralBinom_lucas_succ (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) * ((n + 1 : ℕ) : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / p ^ (n + 1) *
        (Int.lucas (m * ((n + 1 : ℕ) : ℤ) + s) : ℝ))
      (-2 * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTPos p m Real.goldenRatio +
          Real.goldenConj ^ (m + s) * fibLucasTPos p m Real.goldenConj)) :=
  hasSum_succ_of_zero (by simp) (hasSum_floor_mul_centralBinom_lucas m s hp)

/-- Ceiling-signed weighted central-binomial Fibonacci series for $p > 4\alpha^{|m|}$. -/
theorem hasSum_ceil_mul_centralBinom_fib (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) /
        p ^ n * (Int.fib (m * (n : ℤ) + s) : ℝ))
      (-(2 * Real.sqrt 5 / 5) * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTNeg p m Real.goldenRatio -
          Real.goldenConj ^ (m + s) * fibLucasTNeg p m Real.goldenConj)) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp.le
  have hcomb := hasSum_intFib_of_zpow (s := s)
    (hasSum_ceil_mul_base m hp_pos (abs_four_mul_zpow_div_lt_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (hasSum_ceil_mul_base m hp_pos
      (abs_four_mul_zpow_div_lt_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [weighted_fib_rhs] at hcomb

/-- `tsum` form of `hasSum_ceil_mul_centralBinom_fib`. -/
theorem tsum_ceil_mul_centralBinom_fib (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) /
        p ^ n * (Int.fib (m * (n : ℤ) + s) : ℝ)) =
      -(2 * Real.sqrt 5 / 5) * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTNeg p m Real.goldenRatio -
          Real.goldenConj ^ (m + s) * fibLucasTNeg p m Real.goldenConj) :=
  (hasSum_ceil_mul_centralBinom_fib m s hp).tsum_eq

/-- Shifted $n + 1$ form of `hasSum_ceil_mul_centralBinom_fib` starting at $n = 1$. -/
theorem hasSum_ceil_mul_centralBinom_fib_succ (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) * ((n + 1 : ℕ) : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / p ^ (n + 1) *
        (Int.fib (m * ((n + 1 : ℕ) : ℤ) + s) : ℝ))
      (-(2 * Real.sqrt 5 / 5) * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTNeg p m Real.goldenRatio -
          Real.goldenConj ^ (m + s) * fibLucasTNeg p m Real.goldenConj)) :=
  hasSum_succ_of_zero (by simp) (hasSum_ceil_mul_centralBinom_fib m s hp)

/-- Ceiling-signed weighted central-binomial Lucas series for $p > 4\alpha^{|m|}$. -/
theorem hasSum_ceil_mul_centralBinom_lucas (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) /
        p ^ n * (Int.lucas (m * (n : ℤ) + s) : ℝ))
      (-2 * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTNeg p m Real.goldenRatio +
          Real.goldenConj ^ (m + s) * fibLucasTNeg p m Real.goldenConj)) := by
  have hp_pos := pos_of_four_mul_goldenRatio_zpow_abs_le hp.le
  have hcomb := hasSum_intLucas_of_zpow (s := s)
    (hasSum_ceil_mul_base m hp_pos (abs_four_mul_zpow_div_lt_one hp
      (by rw [abs_of_pos Real.goldenRatio_pos]; exact goldenRatio_zpow_le_abs m)))
    (hasSum_ceil_mul_base m hp_pos
      (abs_four_mul_zpow_div_lt_one hp (abs_goldenConj_zpow_le_abs m)))
  rwa [weighted_lucas_rhs] at hcomb

/-- `tsum` form of `hasSum_ceil_mul_centralBinom_lucas`. -/
theorem tsum_ceil_mul_centralBinom_lucas (m s : ℤ) {p : ℝ} (hp : 4 * Real.goldenRatio ^ |m| < p) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) * ((2 * n).choose n : ℝ) /
        p ^ n * (Int.lucas (m * (n : ℤ) + s) : ℝ)) =
      (-2 * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTNeg p m Real.goldenRatio +
          Real.goldenConj ^ (m + s) * fibLucasTNeg p m Real.goldenConj)) :=
  (hasSum_ceil_mul_centralBinom_lucas m s hp).tsum_eq

/-- Shifted $n + 1$ form of `hasSum_ceil_mul_centralBinom_lucas` starting at $n = 1$. -/
theorem hasSum_ceil_mul_centralBinom_lucas_succ (m s : ℤ) {p : ℝ}
    (hp : 4 * Real.goldenRatio ^ |m| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) * ((n + 1 : ℕ) : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / p ^ (n + 1) *
        (Int.lucas (m * ((n + 1 : ℕ) : ℤ) + s) : ℝ))
      (-2 * Real.sqrt p *
        (Real.goldenRatio ^ (m + s) * fibLucasTNeg p m Real.goldenRatio +
          Real.goldenConj ^ (m + s) * fibLucasTNeg p m Real.goldenConj)) :=
  hasSum_succ_of_zero (by simp) (hasSum_ceil_mul_centralBinom_lucas m s hp)

end Papers.arxiv_2505_11575

end
