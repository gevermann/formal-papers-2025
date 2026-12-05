module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On pairs
   of triangular numbers whose product is a perfect square and pairs of intervals of successive
   integers with equal sums of squares", arXiv:2508.06598v4, https://arxiv.org/abs/2508.06598.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Pell
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2508_06598.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pell Sequence, Square Triangular Numbers, and Near-Isosceles Pythagorean Triples

This module formalizes the Pell-Euler theory of square triangular numbers, the complete
characterization of near-isosceles Pythagorean triples, and bi-Pythagorean interval identities from
Vladimir Gurvich and Mariya Naumova, *On pairs of triangular numbers whose product is a perfect
square and pairs of intervals of successive integers with equal sums of squares*
(`arXiv:2508.06598v4`).

## Main declarations

- `Papers.arxiv_2508_06598.equalIntervalSumSq_zero_one_iff_nearIsosceles`,
  `discriminant_zero_one`: reduction of `EqualIntervalSumSq j 0 1 n` to near-isosceles Pythagorean
  triples `(n, n + 1, n + j + 2)` with discriminant `8(j + 1)(j + 2)`.
- `Papers.arxiv_2508_06598.pellX_binet`, `tendsto_pellX_succ_div_pellX`, `pellX_cassini`:
  closed-form Binet identity, consecutive-ratio limit `1 + √2`, and Cassini identity for `pellX`.
- `Papers.arxiv_2508_06598.isSquareTriangular_sqTriangularIndex`,
  `pellT_euler_closed_form`, `pellD_euler_closed_form`, `euler_eq_iff_pell`,
  `pellSolutionOfEuler`, `euler_eq_iff_exists_pellTD`,
  `isSquareTriangular_iff_exists_sqTriangularIndex`: Euler's closed-form and recursive
  characterization of square triangular numbers via infinite descent and `Pell.Solution₁ 2`.
- `Papers.arxiv_2508_06598.isNearIsoscelesTriple_nearIsosceles`, `isNearIsoscelesTriple_pos_iff`,
  `sqTriangularPosEquivNearIsosceles`: explicit Pell parameterization and bijection between
  positive square-triangular indices and positive near-isosceles Pythagorean triples.
- `Papers.arxiv_2508_06598.second_root_paper_formula_counterexample`,
  `second_root_nearIsosceles_repaired`: counterexample at `i = 2` and repaired formula for the
  second quadratic root `n'_i`.
- `Papers.arxiv_2508_06598.isSquarePair_of_isBiPythagoreanPair`,
  `isBiPythagoreanPair_eight_fortyOne`, `equalIntervalSumSq_41_0_8_812`,
  `equalIntervalSumSq_41_0_8_neg28`: bi-Pythagorean square pairs and the worked `(k, j) = (8, 41)`
  identities.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`), Section 2 (`\label{x_i}`,
  lines 421–595), Section 8.4.2 (`\label{eq-m=0-k=1}`, lines 2045–2159), and
  Section 8.4.3 (`\label{bi-Pyth}`, lines 2161–2210).

## Source notes

- At `main.tex` lines 2121–2124 (`arXiv:2508.06598v4`), the second
  root `n'_i = (j_i + 1) - \sqrt{2(j_i + 1)(j_i + 2)}` for `i > 1` is written as generating the
  triple `(-n_{i-1} + 1, -n_{i-1}, -(n_{i-1} + j_{i-1} + 2))`. Because the consecutive legs `(n'_i,
  n'_i + 1)` have first leg `n'_i = -(n_{i-1} + 1)`, evaluating the printed tuple at `i = 2`
  (`n_1 = 3, j_1 = 0`) gives `(-2, -3, -5)` with `(-2)^2 + (-3)^2 = 13 ≠ 25`
  (`second_root_paper_formula_counterexample`). The repaired statement shows that
  `n'_i = -(n_{i-1} + 1)` and `(n'_i, n'_i + 1, n'_i + j_i + 2) =
  (-(n_{i-1} + 1), -n_{i-1}, n_{i-1} + j_{i-1} + 2)` is a Pythagorean triple for every `i > 1`
  (`second_root_nearIsosceles_repaired`).
-/

public section

namespace Papers.arxiv_2508_06598

open scoped BigOperators Topology

/-! ### Subcase `m = 0, k = 1` and the Pell sequence -/

private lemma intervalSumSq_step {a b : ℤ} (h : a ≤ b + 1) :
    intervalSumSq a (b + 1) = intervalSumSq a b + (b + 1) ^ 2 := by
  rw [intervalSumSq_def, intervalSumSq_def]
  have hmem : b + 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
  have hins : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert hmem, add_comm]

/-- For `m = 0` and `k = 1`, the quadratic discriminant `D(j, 0, 1)` equals `8(j + 1)(j + 2)`. -/
theorem discriminant_zero_one (j : ℤ) :
    discriminant j 0 1 = 8 * (j + 1) * (j + 2) := by
  rw [discriminant_def, show (0 : ℤ) * (0 + 1) ^ 2 * (0 + 2) / 3 = 0 by norm_num]
  ring

/-- For `m = 0` and `k = 1`, `EqualIntervalSumSq j 0 1 n` is equivalent to the expanded quadratic
equation `n^2 = 2(j + 1)n + (j + 1)(j + 3)`. -/
theorem equalIntervalSumSq_zero_one_iff_quad (j n : ℤ) :
    EqualIntervalSumSq j 0 1 n ↔ n ^ 2 = 2 * (j + 1) * n + (j + 1) * (j + 3) := by
  rw [equalIntervalSumSq_def, sub_zero, intervalSumSq_step (a := n) (b := n) (by omega),
    intervalSumSq_self, show n + 1 + j + 1 = n + j + 2 by ring,
    show n + 2 * 1 + j = n + j + 2 by ring, intervalSumSq_self]
  constructor <;> intro h <;> linarith

/-- For `m = 0` and `k = 1`, `EqualIntervalSumSq j 0 1 n` is equivalent to the factored equation
`n^2 = (j + 1)(2n + j + 3)`. -/
theorem equalIntervalSumSq_zero_one_iff_factored (j n : ℤ) :
    EqualIntervalSumSq j 0 1 n ↔ n ^ 2 = (j + 1) * (2 * n + j + 3) := by
  rw [equalIntervalSumSq_zero_one_iff_quad]
  constructor <;> intro h <;> linarith

/-- For `m = 0` and `k = 1`, `EqualIntervalSumSq j 0 1 n` holds if and only if
`(n, n + 1, n + j + 2)` is a near-isosceles Pythagorean triple. -/
theorem equalIntervalSumSq_zero_one_iff_nearIsosceles (j n : ℤ) :
    EqualIntervalSumSq j 0 1 n ↔ IsNearIsoscelesTriple n (j + 2) := by
  rw [equalIntervalSumSq_zero_one_iff_quad, isNearIsoscelesTriple_iff, PythagoreanTriple]
  constructor <;> intro h <;> linarith

/-- A near-isosceles triple `(n, n + 1, n + c)` is characterized by the completed-square equation
`(n - (c - 1))^2 = 2(c - 1)c`. -/
theorem isNearIsoscelesTriple_iff_completed_sq (n c : ℤ) :
    IsNearIsoscelesTriple n c ↔ (n - (c - 1)) ^ 2 = 2 * (c - 1) * c := by
  rw [isNearIsoscelesTriple_iff, PythagoreanTriple]
  constructor <;> intro h <;> linarith

/-- The `t`-th triangular number `t(t + 1)/2` is a perfect square if and only if `2t(t + 1)` is a
perfect square. -/
theorem isSquareTriangular_iff_isSquare_two_mul (t : ℕ) :
    IsSquareTriangular t ↔ IsSquare (2 * t * (t + 1)) := by
  rw [isSquareTriangular_iff]
  have htri : 2 * t * (t + 1) = 4 * triangularNumber t := by
    linarith [two_mul_triangularNumber t]
  rw [htri]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨2 * d, by rw [hd]; ring⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  rcases (Nat.even_mul.mp ⟨2 * triangularNumber t, by linarith⟩).elim id id with ⟨d, rfl⟩
  exact ⟨d, by linarith⟩

private lemma pellX_lt_succ_and_pos : ∀ i : ℕ, pellX i < pellX (i + 1) ∧ 0 < pellX (i + 1)
  | 0 => by simp
  | i + 1 => by obtain ⟨_, hpos⟩ := pellX_lt_succ_and_pos i; rw [pellX_add_two]; omega

/-- The Pell sequence `pellX` is strictly increasing on `ℕ`. -/
theorem pellX_strictMono : StrictMono pellX :=
  strictMono_nat_of_lt_succ fun i ↦ (pellX_lt_succ_and_pos i).1

/-- Every Pell number `pellX i` with `1 ≤ i` is strictly positive. -/
theorem pellX_pos_of_pos {i : ℕ} (hi : 1 ≤ i) : 0 < pellX i := by
  have h := pellX_strictMono (by omega : 0 < i)
  rwa [pellX_zero] at h

/-- Cassini-type identity `x_{i+1}^2 - 2 x_i x_{i+1} - x_i^2 = (-1)^i` for the Pell sequence. -/
theorem pellX_cassini (i : ℕ) :
    (pellX (i + 1) : ℤ) ^ 2 - 2 * (pellX i : ℤ) * (pellX (i + 1) : ℤ) - (pellX i : ℤ) ^ 2 =
      (-1 : ℤ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pellX_add_two]; push_cast; rw [pow_succ]
    linear_combination -ih

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- Explicit Binet formula `x_i = (√2 / 4) ((1 + √2)^i - (1 - √2)^i)` for the Pell sequence over
`ℝ`. -/
theorem pellX_binet (i : ℕ) :
    (pellX i : ℝ) = Real.sqrt 2 / 4 * ((1 + Real.sqrt 2) ^ i - (1 - Real.sqrt 2) ^ i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [pellX_one, Nat.cast_one, pow_one, pow_one]
    linear_combination -sqrt_two_sq / 2
  | more i ih0 ih1 =>
    rw [pellX_add_two]; push_cast; rw [ih0, ih1]
    have ha : (1 + Real.sqrt 2) ^ (i + 2) =
        2 * (1 + Real.sqrt 2) ^ (i + 1) + (1 + Real.sqrt 2) ^ i := by
      rw [pow_add, pow_succ]
      linear_combination (1 + Real.sqrt 2) ^ i * sqrt_two_sq
    have hb : (1 - Real.sqrt 2) ^ (i + 2) =
        2 * (1 - Real.sqrt 2) ^ (i + 1) + (1 - Real.sqrt 2) ^ i := by
      rw [pow_add, pow_succ]
      linear_combination (1 - Real.sqrt 2) ^ i * sqrt_two_sq
    rw [ha, hb]; ring

/-- The ratio `x_{i+1} / x_i` of consecutive Pell numbers converges to `1 + √2` as `i → ∞`. -/
theorem tendsto_pellX_succ_div_pellX :
    Filter.Tendsto (fun i ↦ (pellX (i + 1) : ℝ) / (pellX i : ℝ))
      Filter.atTop (𝓝 (1 + Real.sqrt 2)) := by
  set α : ℝ := 1 + Real.sqrt 2
  set β : ℝ := 1 - Real.sqrt 2
  set q : ℝ := β / α
  have hrt_gt : 1 < Real.sqrt 2 := by nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
  have hrt_lt : Real.sqrt 2 < 2 := by nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
  have hα_pos : 0 < α := by linarith
  have hq_abs : |q| < 1 := by
    rw [abs_div, abs_of_pos hα_pos, div_lt_one hα_pos, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hpow : Filter.Tendsto (fun i : ℕ ↦ q ^ i) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq_abs
  have hnum : Filter.Tendsto (fun i : ℕ ↦ α - β * q ^ i) Filter.atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.sub (hpow.const_mul β)
  have hden : Filter.Tendsto (fun i : ℕ ↦ 1 - q ^ i) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  have hlim : Filter.Tendsto (fun i : ℕ ↦ (α - β * q ^ i) / (1 - q ^ i)) Filter.atTop (𝓝 α) := by
    have hdiv := Filter.Tendsto.div hnum hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with i _
  have hc_ne : Real.sqrt 2 / 4 * α ^ i ≠ 0 := by positivity
  have hβ : β = α * q := (mul_div_cancel₀ β hα_pos.ne').symm
  have hxi : (pellX i : ℝ) = (Real.sqrt 2 / 4 * α ^ i) * (1 - q ^ i) := by
    rw [pellX_binet, show β ^ i = α ^ i * q ^ i by rw [hβ, mul_pow]]; ring
  have hxi1 : (pellX (i + 1) : ℝ) = (Real.sqrt 2 / 4 * α ^ i) * (α - β * q ^ i) := by
    rw [pellX_binet, pow_succ, pow_succ, mul_comm (β ^ i) β,
      show β ^ i = α ^ i * q ^ i by rw [hβ, mul_pow]]
    ring
  rw [hxi1, hxi, mul_div_mul_left _ _ hc_ne]

/-! ### Square triangular numbers and Euler-Pell characterization -/

private lemma pellTD_euler_real (n : ℕ) :
    (pellT n : ℝ) = (3 + 2 * Real.sqrt 2) ^ n / 4 + (3 - 2 * Real.sqrt 2) ^ n / 4 - 1 / 2 ∧
      (pellD n : ℝ) =
        (3 + 2 * Real.sqrt 2) ^ n / (4 * Real.sqrt 2) -
          (3 - 2 * Real.sqrt 2) ^ n / (4 * Real.sqrt 2) := by
  have hrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  induction n with
  | zero => simp [sub_self]; norm_num
  | succ n ih =>
    rcases ih with ⟨ihT, ihD⟩
    rw [pellT_succ, pellD_succ]; push_cast; rw [ihT, ihD]
    constructor
    · field_simp [hrt_ne]; rw [pow_succ, pow_succ]
      linear_combination
        ((3 - 2 * Real.sqrt 2) ^ n * 4 - (3 + 2 * Real.sqrt 2) ^ n * 4) * sqrt_two_sq
    · field_simp [hrt_ne]; rw [pow_succ, pow_succ]; ring

/-- Euler's closed-form expression `t_n = (3 + 2√2)^n / 4 + (3 - 2√2)^n / 4 - 1/2` for `pellT n`. -/
theorem pellT_euler_closed_form (n : ℕ) :
    (pellT n : ℝ) = (3 + 2 * Real.sqrt 2) ^ n / 4 + (3 - 2 * Real.sqrt 2) ^ n / 4 - 1 / 2 :=
  (pellTD_euler_real n).1

/-- Euler's closed-form expression `d_n = (3 + 2√2)^n / (4√2) - (3 - 2√2)^n / (4√2)` for
`pellD n`. -/
theorem pellD_euler_closed_form (n : ℕ) :
    (pellD n : ℝ) =
      (3 + 2 * Real.sqrt 2) ^ n / (4 * Real.sqrt 2) -
        (3 - 2 * Real.sqrt 2) ^ n / (4 * Real.sqrt 2) :=
  (pellTD_euler_real n).2

/-- Companion Pell-Lucas sum identity `x_{i-1} + x_i = ((1 + √2)^i + (1 - √2)^i) / 2` for `1 ≤ i`.
-/
theorem pellX_pred_add_pellX_real {i : ℕ} (hi : 1 ≤ i) :
    (pellX (i - 1) : ℝ) + (pellX i : ℝ) =
      ((1 + Real.sqrt 2) ^ i + (1 - Real.sqrt 2) ^ i) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [Nat.add_sub_cancel, pellX_binet, pow_succ]
  linear_combination ((1 + Real.sqrt 2) ^ k + (1 - Real.sqrt 2) ^ k) / 4 * sqrt_two_sq

/-- The recursive Euler-Pell sequence `pellT` coincides with the Pell-defined sequence
`sqTriangularIndex`. -/
theorem pellT_eq_sqTriangularIndex (i : ℕ) : pellT i = sqTriangularIndex i := by
  apply Nat.cast_injective (R := ℝ)
  rw [pellT_euler_closed_form]
  have hα2 : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by linear_combination sqrt_two_sq
  have hβ2 : (1 - Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 := by linear_combination sqrt_two_sq
  have hprod : (1 + Real.sqrt 2) * (1 - Real.sqrt 2) = -1 := by linear_combination -sqrt_two_sq
  rw [← hα2, ← hβ2, ← pow_mul, ← pow_mul, two_mul, pow_add, pow_add]
  rcases Nat.even_or_odd i with he | ho
  · rw [sqTriangularIndex_of_even he]; push_cast; rw [pellX_binet]
    have hmul : (1 + Real.sqrt 2) ^ i * (1 - Real.sqrt 2) ^ i = 1 := by
      rw [← mul_pow, hprod, Even.neg_one_pow he]
    linear_combination
      ((1 + Real.sqrt 2) ^ i - (1 - Real.sqrt 2) ^ i) ^ 2 / 8 * (-sqrt_two_sq) + hmul / 2
  · have hi1 : 1 ≤ i := by rcases ho with ⟨m, rfl⟩; omega
    rw [sqTriangularIndex_of_odd ho]; push_cast; rw [pellX_pred_add_pellX_real hi1]
    have hmul : (1 + Real.sqrt 2) ^ i * (1 - Real.sqrt 2) ^ i = -1 := by
      rw [← mul_pow, hprod, Odd.neg_one_pow ho]
    linear_combination -hmul / 2

/-- Every pair `(pellT k, pellD k)` satisfies Euler's Diophantine equation `t(t + 1) = 2d^2`. -/
theorem pellTD_euler_eq (k : ℕ) : pellT k * (pellT k + 1) = 2 * pellD k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply Nat.cast_injective (R := ℤ)
    have ihZ : (pellT k : ℤ) * ((pellT k : ℤ) + 1) = 2 * (pellD k : ℤ) ^ 2 := by exact_mod_cast ih
    rw [pellT_succ, pellD_succ]; push_cast
    linear_combination ihZ

/-- The `sqTriangularIndex i`-th triangular number equals `pellD i ^ 2`. -/
theorem triangularNumber_sqTriangularIndex (i : ℕ) :
    triangularNumber (sqTriangularIndex i) = pellD i ^ 2 := by
  have h := pellTD_euler_eq i
  rw [pellT_eq_sqTriangularIndex, ← two_mul_triangularNumber] at h
  omega

/-- Every `sqTriangularIndex i` produces a perfect-square triangular number. -/
theorem isSquareTriangular_sqTriangularIndex (i : ℕ) :
    IsSquareTriangular (sqTriangularIndex i) := by
  rw [isSquareTriangular_iff, triangularNumber_sqTriangularIndex]
  exact ⟨pellD i, by ring⟩

/-- Closed-form square-root identity
`√(t_i(t_i + 1)/2) = ((1 + √2)^{2i} - (1 - √2)^{2i}) / (4√2)`. -/
theorem sqrt_triangularNumber_sqTriangularIndex (i : ℕ) :
    Real.sqrt (triangularNumber (sqTriangularIndex i) : ℝ) =
      ((1 + Real.sqrt 2) ^ (2 * i) - (1 - Real.sqrt 2) ^ (2 * i)) / (4 * Real.sqrt 2) := by
  have hα2 : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by linear_combination sqrt_two_sq
  have hβ2 : (1 - Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 := by linear_combination sqrt_two_sq
  rw [triangularNumber_sqTriangularIndex, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _),
    pellD_euler_closed_form, pow_mul, pow_mul, hα2, hβ2, sub_div]

/-- Additive step `d_{k+1} = d_k + x_{2k+1}` relating consecutive square-triangular roots and
odd-indexed Pell numbers. -/
theorem pellD_succ_eq_add_pellX (k : ℕ) :
    pellD (k + 1) = pellD k + pellX (2 * k + 1) := by
  apply Nat.cast_injective (R := ℝ)
  have hrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hα2 : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by linear_combination sqrt_two_sq
  have hβ2 : (1 - Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 := by linear_combination sqrt_two_sq
  push_cast
  rw [pellD_euler_closed_form, pellD_euler_closed_form, pellX_binet, pow_succ, pow_succ,
    ← hα2, ← hβ2, ← pow_mul, ← pow_mul]
  field_simp [hrt_ne]; rw [pow_succ, pow_succ]
  linear_combination
    -((1 + Real.sqrt 2) ^ (2 * k) + (1 - Real.sqrt 2) ^ (2 * k)) * Real.sqrt 2 * sqrt_two_sq

/-- Euler's equation `t(t + 1) = 2d^2` is equivalent to the classical Pell equation
`(2t + 1)^2 - 2(2d)^2 = 1`. -/
theorem euler_eq_iff_pell (t d : ℕ) :
    t * (t + 1) = 2 * d ^ 2 ↔ (2 * (t : ℤ) + 1) ^ 2 - 2 * (2 * (d : ℤ)) ^ 2 = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hZ : (t : ℤ) * ((t : ℤ) + 1) = 2 * (d : ℤ) ^ 2 := by exact_mod_cast h
    linear_combination 4 * hZ
  · have hZ : (t : ℤ) * ((t : ℤ) + 1) = 2 * (d : ℤ) ^ 2 := by linarith
    exact_mod_cast hZ

/-- Canonical embedding of a solution `(t, d)` of `t(t + 1) = 2d^2` into `Pell.Solution₁ 2` via
`(x, y) = (2t + 1, 2d)`. -/
def pellSolutionOfEuler {t d : ℕ} (h : t * (t + 1) = 2 * d ^ 2) : Pell.Solution₁ 2 :=
  Pell.Solution₁.mk (2 * (t : ℤ) + 1) (2 * (d : ℤ)) ((euler_eq_iff_pell t d).mp h)

@[simp]
lemma pellSolutionOfEuler_x {t d : ℕ} (h : t * (t + 1) = 2 * d ^ 2) :
    (pellSolutionOfEuler h).x = 2 * (t : ℤ) + 1 := by rfl

@[simp]
lemma pellSolutionOfEuler_y {t d : ℕ} (h : t * (t + 1) = 2 * d ^ 2) :
    (pellSolutionOfEuler h).y = 2 * (d : ℤ) := by rfl

/-- The fundamental solution `(3, 2)` of `x^2 - 2y^2 = 1` arising from `(t_1, d_1) = (1, 1)`. -/
def fundamentalPellTwo : Pell.Solution₁ 2 :=
  pellSolutionOfEuler (t := 1) (d := 1) (by norm_num)

/-- The solution `(3, 2)` is the unique fundamental solution of `x^2 - 2y^2 = 1`. -/
theorem isFundamental_fundamentalPellTwo : Pell.IsFundamental fundamentalPellTwo := by
  refine ⟨by decide, by decide, fun {b} hb ↦ ?_⟩
  have hprop := b.prop
  change 3 ≤ b.x
  by_contra hlt
  have hx2 : b.x = 2 := by omega
  rw [hx2] at hprop; omega

/-- The `k`-th recursive pair `(pellT k, pellD k)` corresponds to the `k`-th power of the
fundamental solution `(3, 2)` in `Pell.Solution₁ 2`. -/
theorem pellSolutionOfEuler_pellTD (k : ℕ) :
    pellSolutionOfEuler (pellTD_euler_eq k) = fundamentalPellTwo ^ k := by
  induction k with
  | zero => apply Pell.Solution₁.ext <;> simp [Pell.Solution₁.x_one, Pell.Solution₁.y_one]
  | succ k ih =>
    rw [pow_succ, ← ih]; apply Pell.Solution₁.ext
    · rw [Pell.Solution₁.x_mul, pellSolutionOfEuler_x, pellSolutionOfEuler_x,
        pellSolutionOfEuler_y, pellT_succ]
      change 2 * (3 * (pellT k : ℤ) + 4 * (pellD k : ℤ) + 1) + 1 =
        (2 * (pellT k : ℤ) + 1) * 3 + 2 * (2 * (pellD k : ℤ) * 2); ring
    · rw [Pell.Solution₁.y_mul, pellSolutionOfEuler_y, pellSolutionOfEuler_x,
        pellSolutionOfEuler_y, pellD_succ]
      change 2 * (2 * (pellT k : ℤ) + 3 * (pellD k : ℤ) + 1) =
        (2 * (pellT k : ℤ) + 1) * 2 + 2 * (pellD k : ℤ) * 3; ring

/-- Complete characterization of nonnegative integer solutions to Euler's equation `t(t + 1) = 2d^2`
by infinite descent: every solution equals `(pellT k, pellD k)` for some `k : ℕ`. -/
theorem euler_eq_iff_exists_pellTD (t d : ℕ) :
    t * (t + 1) = 2 * d ^ 2 ↔ ∃ k : ℕ, t = pellT k ∧ d = pellD k := by
  refine ⟨?_, fun ⟨k, hk, hd⟩ ↦ hk ▸ hd ▸ pellTD_euler_eq k⟩
  induction d using Nat.strong_induction_on generalizing t with
  | ind d ih =>
    intro h
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · refine ⟨0, ?_, pellD_zero.symm⟩; rw [pellT_zero]; nlinarith
    · have hZ : (t : ℤ) * ((t : ℤ) + 1) = 2 * (d : ℤ) ^ 2 := by exact_mod_cast h
      have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
      set T' : ℤ := 3 * (t : ℤ) - 4 * (d : ℤ) + 1
      set D' : ℤ := 3 * (d : ℤ) - 2 * (t : ℤ) - 1
      have hD'_nonneg : 0 ≤ D' := by nlinarith
      have hD'_lt : D' < (d : ℤ) := by nlinarith
      have hT'_nonneg : 0 ≤ T' := by
        have hsq : (3 * (t : ℤ) + 1) ^ 2 - (4 * (d : ℤ)) ^ 2 = ((t : ℤ) - 1) ^ 2 := by
          linear_combination 8 * hZ
        nlinarith [sq_nonneg ((t : ℤ) - 1)]
      have hEq' : T' * (T' + 1) = 2 * D' ^ 2 := by linear_combination hZ
      have ht'Z : (T'.toNat : ℤ) = T' := Int.toNat_of_nonneg hT'_nonneg
      have hd'Z : (D'.toNat : ℤ) = D' := Int.toNat_of_nonneg hD'_nonneg
      have hd'_lt : D'.toNat < d := by exact_mod_cast (hd'Z.trans_lt hD'_lt)
      have h'_nat : T'.toNat * (T'.toNat + 1) = 2 * D'.toNat ^ 2 := by
        apply Nat.cast_injective (R := ℤ); push_cast; rwa [ht'Z, hd'Z]
      obtain ⟨k', hk', hd'⟩ := ih D'.toNat hd'_lt T'.toNat h'_nat
      refine ⟨k' + 1, ?_, ?_⟩ <;> apply Nat.cast_injective (R := ℤ)
      · rw [pellT_succ, ← hk', ← hd']; push_cast; rw [ht'Z, hd'Z]; ring
      · rw [pellD_succ, ← hk', ← hd']; push_cast; rw [ht'Z, hd'Z]; ring

/-- A triangular number `t(t + 1)/2` is a perfect square if and only if `t = sqTriangularIndex i`
for some `i : ℕ`. -/
theorem isSquareTriangular_iff_exists_sqTriangularIndex (t : ℕ) :
    IsSquareTriangular t ↔ ∃ i : ℕ, t = sqTriangularIndex i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ isSquareTriangular_sqTriangularIndex i⟩
  rcases (isSquareTriangular_iff t).mp h with ⟨d, hd⟩
  have heul : t * (t + 1) = 2 * d ^ 2 := by rw [← two_mul_triangularNumber, hd]; ring
  obtain ⟨k, rfl, -⟩ := (euler_eq_iff_exists_pellTD t d).mp heul
  exact ⟨k, pellT_eq_sqTriangularIndex k⟩

/-- The sequence `sqTriangularIndex` of square-triangular indices is strictly increasing. -/
theorem sqTriangularIndex_strictMono : StrictMono sqTriangularIndex := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [← pellT_eq_sqTriangularIndex, ← pellT_eq_sqTriangularIndex, pellT_succ]; omega

/-- The sequence `pellD` of square-triangular square roots is strictly increasing. -/
theorem pellD_strictMono : StrictMono pellD :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [pellD_succ]; omega

/-! ### Near-isosceles Pythagorean triples and second-root repair -/

/-- For odd `i`, the second leg `n_i + 1` of the `i`-th near-isosceles triple equals
`2 x_i x_{i+1}`. -/
theorem nearIsoscelesLeg_add_one_of_odd {i : ℕ} (hi : Odd i) :
    nearIsoscelesLeg i + 1 = 2 * (pellX i : ℤ) * (pellX (i + 1) : ℤ) := by
  have hcas := pellX_cassini i
  rw [Odd.neg_one_pow hi] at hcas
  linarith [nearIsoscelesLeg_of_odd hi]

/-- For even `i`, the second leg `n_i + 1` of the `i`-th near-isosceles triple equals
`x_{i+1}^2 - x_i^2`. -/
theorem nearIsoscelesLeg_add_one_of_even {i : ℕ} (hi : Even i) :
    nearIsoscelesLeg i + 1 = (pellX (i + 1) : ℤ) ^ 2 - (pellX i : ℤ) ^ 2 := by
  have hcas := pellX_cassini i
  rw [Even.neg_one_pow hi] at hcas
  linarith [nearIsoscelesLeg_of_even hi]

/-- Combined parity formula for the second leg `n_i + 1` of the `i`-th near-isosceles triple. -/
theorem nearIsoscelesLeg_add_one (i : ℕ) :
    nearIsoscelesLeg i + 1 =
      if Odd i then 2 * (pellX i : ℤ) * (pellX (i + 1) : ℤ)
      else (pellX (i + 1) : ℤ) ^ 2 - (pellX i : ℤ) ^ 2 := by
  split_ifs with ho
  · exact nearIsoscelesLeg_add_one_of_odd ho
  · exact nearIsoscelesLeg_add_one_of_even (Nat.not_odd_iff_even.mp ho)

/-- For every `i : ℕ`, the hypotenuse `n_i + j_i + 2` equals `x_i^2 + x_{i+1}^2`. -/
theorem nearIsosceles_hypotenuse (i : ℕ) :
    nearIsoscelesLeg i + nearIsoscelesGap i + 2 =
      (pellX i : ℤ) ^ 2 + (pellX (i + 1) : ℤ) ^ 2 := by
  rw [show nearIsoscelesLeg i + nearIsoscelesGap i + 2 =
      nearIsoscelesLeg i + (nearIsoscelesGap i + 2) by ring]
  rcases Nat.even_or_odd i with he | ho
  · rw [nearIsoscelesLeg_of_even he, nearIsoscelesGap_add_two_of_even he]; ring
  · rw [nearIsoscelesLeg_of_odd ho, nearIsoscelesGap_add_two_of_odd ho]; ring

/-- Equivalent difference expression `j_i + 2 = x_i^2 + x_{i+1}^2 - n_i` for the hypotenuse shift.
-/
theorem nearIsoscelesGap_add_two_eq_sub (i : ℕ) :
    nearIsoscelesGap i + 2 =
      (pellX i : ℤ) ^ 2 + (pellX (i + 1) : ℤ) ^ 2 - nearIsoscelesLeg i := by
  linarith [nearIsosceles_hypotenuse i]

/-- For every `i : ℕ`, `(n_i, n_i + 1, n_i + j_i + 2)` is a near-isosceles Pythagorean triple. -/
theorem isNearIsoscelesTriple_nearIsosceles (i : ℕ) :
    IsNearIsoscelesTriple (nearIsoscelesLeg i) (nearIsoscelesGap i + 2) := by
  rw [isNearIsoscelesTriple_iff, PythagoreanTriple,
    show nearIsoscelesLeg i + (nearIsoscelesGap i + 2) =
      (pellX i : ℤ) ^ 2 + (pellX (i + 1) : ℤ) ^ 2 by linarith [nearIsosceles_hypotenuse i]]
  rcases Nat.even_or_odd i with he | ho
  · rw [nearIsoscelesLeg_add_one_of_even he, nearIsoscelesLeg_of_even he]; ring
  · rw [nearIsoscelesLeg_add_one_of_odd ho, nearIsoscelesLeg_of_odd ho]; ring

/-- The shifted gap `j_i + 1` equals the `i`-th square-triangular index `sqTriangularIndex i`. -/
theorem nearIsoscelesGap_add_one_eq_sqTriangularIndex (i : ℕ) :
    nearIsoscelesGap i + 1 = (sqTriangularIndex i : ℤ) := by
  rw [show nearIsoscelesGap i + 1 = (nearIsoscelesGap i + 2) - 1 by ring]
  rcases Nat.even_or_odd i with he | ho
  · rw [nearIsoscelesGap_add_two_of_even he, sqTriangularIndex_of_even he]; push_cast
    have hcas := pellX_cassini i; rw [Even.neg_one_pow he] at hcas; linarith
  · rw [nearIsoscelesGap_add_two_of_odd ho, sqTriangularIndex_of_odd ho]; push_cast
    rcases ho with ⟨m, rfl⟩
    rw [show 2 * m + 1 - 1 = 2 * m by omega]
    have hcas := pellX_cassini (2 * m); rw [Even.neg_one_pow ⟨m, by ring⟩] at hcas; linarith

/-- Explicit quadratic-root identity `n_i = t_i + 2 d_i` expressing `nearIsoscelesLeg i` in terms
of `sqTriangularIndex i` and `pellD i`. -/
theorem nearIsoscelesLeg_eq_sqTriangularIndex_add_two_mul_pellD (i : ℕ) :
    nearIsoscelesLeg i = (sqTriangularIndex i : ℤ) + 2 * (pellD i : ℤ) := by
  have hcomp := (isNearIsoscelesTriple_iff_completed_sq
    (nearIsoscelesLeg i) (nearIsoscelesGap i + 2)).mp (isNearIsoscelesTriple_nearIsosceles i)
  have hc1 : nearIsoscelesGap i + 2 - 1 = (sqTriangularIndex i : ℤ) := by
    linarith [nearIsoscelesGap_add_one_eq_sqTriangularIndex i]
  have heZ : (sqTriangularIndex i : ℤ) * ((sqTriangularIndex i : ℤ) + 1) =
      2 * (pellD i : ℤ) ^ 2 := by
    have he := pellTD_euler_eq i; rw [pellT_eq_sqTriangularIndex] at he; exact_mod_cast he
  have hsq : (nearIsoscelesLeg i - (sqTriangularIndex i : ℤ)) ^ 2 = (2 * (pellD i : ℤ)) ^ 2 := by
    rw [hc1, show nearIsoscelesGap i + 2 = (sqTriangularIndex i : ℤ) + 1 by linarith] at hcomp
    linarith
  have hge : 0 ≤ nearIsoscelesLeg i - (sqTriangularIndex i : ℤ) := by
    rcases Nat.even_or_odd i with he | ⟨m, rfl⟩
    · rw [nearIsoscelesLeg_of_even he, sqTriangularIndex_of_even he]; push_cast
      have hle : (pellX i : ℤ) ≤ (pellX (i + 1) : ℤ) := by
        exact_mod_cast (pellX_strictMono (Nat.lt_succ_self i)).le
      nlinarith
    · have ho' : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [nearIsoscelesLeg_of_odd ho', sqTriangularIndex_of_odd ho',
        show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m + 1 + 1 = (2 * m) + 2 by ring,
        pellX_add_two]
      push_cast
      have hx0 : (0 : ℤ) ≤ (pellX (2 * m) : ℤ) := by positivity
      have hx1 : (0 : ℤ) ≤ (pellX (2 * m + 1) : ℤ) := by positivity
      nlinarith
  linarith [(sq_eq_sq₀ hge (by positivity : (0 : ℤ) ≤ 2 * (pellD i : ℤ))).mp hsq]

/-- The sequence of positive near-isosceles first legs `n_i` (`i ≥ 1`) is strictly increasing. -/
theorem nearIsoscelesLeg_strictMono :
    StrictMono (fun i : {i : ℕ // 1 ≤ i} ↦ nearIsoscelesLeg i.1) := by
  intro a b hab
  change nearIsoscelesLeg a.1 < nearIsoscelesLeg b.1
  rw [nearIsoscelesLeg_eq_sqTriangularIndex_add_two_mul_pellD,
    nearIsoscelesLeg_eq_sqTriangularIndex_add_two_mul_pellD]
  have ht : (sqTriangularIndex a.1 : ℤ) < (sqTriangularIndex b.1 : ℤ) := by
    exact_mod_cast sqTriangularIndex_strictMono hab
  have hd : (pellD a.1 : ℤ) < (pellD b.1 : ℤ) := by exact_mod_cast pellD_strictMono hab
  linarith

/-- For every `i ≥ 1`, both `nearIsoscelesLeg i` and `nearIsoscelesGap i + 2` are positive. -/
theorem nearIsosceles_pos_of_one_le {i : ℕ} (hi : 1 ≤ i) :
    0 < nearIsoscelesLeg i ∧ 0 < nearIsoscelesGap i + 2 := by
  rw [nearIsoscelesLeg_eq_sqTriangularIndex_add_two_mul_pellD,
    show nearIsoscelesGap i + 2 = (sqTriangularIndex i : ℤ) + 1 by
      linarith [nearIsoscelesGap_add_one_eq_sqTriangularIndex i]]
  have ht : 0 < sqTriangularIndex i := by
    have h0 := sqTriangularIndex_strictMono (by omega : 0 < i)
    rwa [sqTriangularIndex_zero] at h0
  have htZ : (1 : ℤ) ≤ (sqTriangularIndex i : ℤ) := by exact_mod_cast ht
  have hdZ : (0 : ℤ) ≤ (pellD i : ℤ) := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma pos_nearIsosceles_to_euler {n c : ℤ} (hn : 0 < n) (hc : 0 < c)
    (htri : IsNearIsoscelesTriple n c) :
    1 ≤ c - 1 ∧ ∃ d : ℕ, n - (c - 1) = 2 * (d : ℤ) ∧
      (c - 1).toNat * ((c - 1).toNat + 1) = 2 * d ^ 2 := by
  have hcomp := (isNearIsoscelesTriple_iff_completed_sq n c).mp htri
  have hc2 : 1 ≤ c - 1 := by
    by_contra hlt; have hc1 : c = 1 := by omega
    subst hc1; norm_num at hcomp; omega
  set t : ℕ := (c - 1).toNat
  have htZ : (t : ℤ) = c - 1 := Int.toNat_of_nonneg (by omega)
  rw [← htZ, show c = (t : ℤ) + 1 by omega] at hcomp
  have hdiff_pos : 0 < n - (t : ℤ) := by
    by_contra hle; have : ((t : ℤ) - n) ^ 2 > (t : ℤ) ^ 2 := by nlinarith
    nlinarith
  let m : ℕ := (n - (t : ℤ)).toNat
  have hmZ : (m : ℤ) = n - (t : ℤ) := Int.toNat_of_nonneg hdiff_pos.le
  have hm_sq : m * m = 2 * t * (t + 1) := by
    apply Nat.cast_injective (R := ℤ); push_cast; rw [hmZ]; linear_combination hcomp
  rcases (Nat.even_mul.mp ⟨t * (t + 1), by linarith⟩).elim id id with ⟨d, hd⟩
  exact ⟨hc2, d, by rw [← htZ, ← hmZ, hd]; push_cast; ring, by nlinarith [hm_sq, hd]⟩

/-- Complete classification of positive near-isosceles Pythagorean triples: for `0 < n` and
`0 < c`, `IsNearIsoscelesTriple n c` holds if and only if `(n, c) =
(nearIsoscelesLeg i, nearIsoscelesGap i + 2)` for some `i ≥ 1`. -/
theorem isNearIsoscelesTriple_pos_iff {n c : ℤ} (hn : 0 < n) (hc : 0 < c) :
    IsNearIsoscelesTriple n c ↔
      ∃ i ≥ 1, n = nearIsoscelesLeg i ∧ c = nearIsoscelesGap i + 2 := by
  refine ⟨fun htri ↦ ?_, fun ⟨i, _, hn_eq, hc_eq⟩ ↦ ?_⟩
  · obtain ⟨hc2, d, hnd, heul⟩ := pos_nearIsosceles_to_euler hn hc htri
    obtain ⟨i, hti, hdi⟩ := (euler_eq_iff_exists_pellTD (c - 1).toNat d).mp heul
    rw [pellT_eq_sqTriangularIndex] at hti
    have hi1 : 1 ≤ i := by
      by_contra hi0; rw [show i = 0 by omega, sqTriangularIndex_zero] at hti; omega
    have hc1 : c - 1 = (sqTriangularIndex i : ℤ) := by
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ c - 1)]; exact_mod_cast hti
    refine ⟨i, hi1, ?_, by linarith [nearIsoscelesGap_add_one_eq_sqTriangularIndex i]⟩
    rw [nearIsoscelesLeg_eq_sqTriangularIndex_add_two_mul_pellD, ← hdi]; linarith
  · rw [hn_eq, hc_eq]
    exact isNearIsoscelesTriple_nearIsosceles i

/-- Explicit bijection between positive square-triangular indices `t > 0` and positive
near-isosceles Pythagorean triple parameters `(n, c)` (`0 < n, 0 < c`), mapping `t` to
`(t + 2√(t(t + 1)/2), t + 1)` and `(n, c)` to `c - 1`. -/
def sqTriangularPosEquivNearIsosceles :
    {t : ℕ // 0 < t ∧ IsSquareTriangular t} ≃
      {p : ℤ × ℤ // 0 < p.1 ∧ 0 < p.2 ∧ IsNearIsoscelesTriple p.1 p.2} where
  toFun t :=
    ⟨((t.1 : ℤ) + 2 * (Nat.sqrt (triangularNumber t.1) : ℤ), (t.1 : ℤ) + 1), by
      have ht0 : (0 : ℤ) < (t.1 : ℤ) := by exact_mod_cast t.2.1
      have hd0 : (0 : ℤ) ≤ (Nat.sqrt (triangularNumber t.1) : ℤ) := by positivity
      refine ⟨by linarith, by linarith, ?_⟩
      rw [isNearIsoscelesTriple_iff_completed_sq]
      rcases (isSquareTriangular_iff t.1).mp t.2.2 with ⟨d, hd⟩
      rw [show Nat.sqrt (triangularNumber t.1) = d by rw [hd, Nat.sqrt_eq]]
      have hZ : 2 * ((d : ℤ) * (d : ℤ)) = (t.1 : ℤ) * ((t.1 : ℤ) + 1) := by
        exact_mod_cast (show 2 * (d * d) = t.1 * (t.1 + 1) by
          linarith [two_mul_triangularNumber t.1])
      dsimp; linear_combination 2 * hZ⟩
  invFun p :=
    ⟨(p.1.2 - 1).toNat, by
      obtain ⟨hc2, d, -, heul⟩ := pos_nearIsosceles_to_euler p.2.1 p.2.2.1 p.2.2.2
      refine ⟨by omega, (isSquareTriangular_iff _).mpr ⟨d, ?_⟩⟩
      nlinarith [two_mul_triangularNumber (p.1.2 - 1).toNat]⟩
  left_inv t := by ext; simp
  right_inv p := by
    obtain ⟨hc2, d, hnd, heul⟩ := pos_nearIsosceles_to_euler p.2.1 p.2.2.1 p.2.2.2
    have htri : triangularNumber (p.1.2 - 1).toNat = d * d := by
      nlinarith [two_mul_triangularNumber (p.1.2 - 1).toNat]
    have htZ : ((p.1.2 - 1).toNat : ℤ) = p.1.2 - 1 := Int.toNat_of_nonneg (by omega)
    ext <;> dsimp
    · rw [htZ, htri, Nat.sqrt_eq]; linarith
    · linarith

@[simp]
lemma sqTriangularPosEquivNearIsosceles_apply
    (t : {t : ℕ // 0 < t ∧ IsSquareTriangular t}) :
    (sqTriangularPosEquivNearIsosceles t).1 =
      ((t.1 : ℤ) + 2 * (Nat.sqrt (triangularNumber t.1) : ℤ), (t.1 : ℤ) + 1) := by
  rfl

/-- Counterexample at `i = 2` (`i - 1 = 1`) showing that the tuple
`(-n_{i-1} + 1, -n_{i-1}, -(n_{i-1} + j_{i-1} + 2)) = (-2, -3, -5)` is not a Pythagorean triple. -/
theorem second_root_paper_formula_counterexample :
    ¬ PythagoreanTriple (-nearIsoscelesLeg 1 + 1) (-nearIsoscelesLeg 1)
        (-(nearIsoscelesLeg 1 + nearIsoscelesGap 1 + 2)) := by
  have hn1 : nearIsoscelesLeg 1 = 3 := by
    rw [nearIsoscelesLeg_of_odd (by decide : Odd 1), pellX_two, pellX_one]; norm_num
  have hj1 : nearIsoscelesGap 1 + 2 = 2 := by
    rw [nearIsoscelesGap_add_two_of_odd (by decide : Odd 1), pellX_one]; norm_num
  rw [show nearIsoscelesLeg 1 + nearIsoscelesGap 1 + 2 = 5 by linarith, hn1, PythagoreanTriple]
  norm_num

/-- At `i = 1`, the second quadratic root `(j_1 + 1) - 2 d_1` equals `-1` and generates the
Pythagorean triple `(-1, 0, 1)`. -/
theorem second_root_nearIsosceles_one :
    (nearIsoscelesGap 1 + 1) - 2 * (pellD 1 : ℤ) = -1 ∧ PythagoreanTriple (-1) 0 1 := by
  have hg : nearIsoscelesGap 1 + 1 = 1 := by
    rw [nearIsoscelesGap_add_one_eq_sqTriangularIndex, sqTriangularIndex_one]; rfl
  refine ⟨by rw [hg, show pellD 1 = 1 by simp]; norm_num, ?_⟩
  rw [PythagoreanTriple]; norm_num

/-- Repaired characterization of the second quadratic root `n'_i = (j_i + 1) - 2 d_i` for `i > 1`:
`n'_i = -(n_{i-1} + 1)` and `(n'_i, n'_i + 1, n'_i + j_i + 2)` equals the Pythagorean triple
`(-(n_{i-1} + 1), -n_{i-1}, n_{i-1} + j_{i-1} + 2)`. -/
theorem second_root_nearIsosceles_repaired {i : ℕ} (hi : 1 < i) :
    (nearIsoscelesGap i + 1) - 2 * (pellD i : ℤ) = -(nearIsoscelesLeg (i - 1) + 1) ∧
      IsNearIsoscelesTriple ((nearIsoscelesGap i + 1) - 2 * (pellD i : ℤ))
        (nearIsoscelesGap i + 2) ∧
      PythagoreanTriple (-(nearIsoscelesLeg (i - 1) + 1)) (-nearIsoscelesLeg (i - 1))
        (nearIsoscelesLeg (i - 1) + nearIsoscelesGap (i - 1) + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
  simp only [Nat.add_sub_cancel]
  have hn' : (nearIsoscelesGap (k + 1) + 1) - 2 * (pellD (k + 1) : ℤ) =
      -(nearIsoscelesLeg k + 1) := by
    rw [nearIsoscelesGap_add_one_eq_sqTriangularIndex, ← pellT_eq_sqTriangularIndex,
      pellT_succ, pellD_succ, nearIsoscelesLeg_eq_sqTriangularIndex_add_two_mul_pellD,
      ← pellT_eq_sqTriangularIndex]
    push_cast; ring
  have hhyp : -(nearIsoscelesLeg k + 1) + (nearIsoscelesGap (k + 1) + 2) =
      nearIsoscelesLeg k + nearIsoscelesGap k + 2 := by
    have hg1 : nearIsoscelesGap (k + 1) + 2 = (pellT (k + 1) : ℤ) + 1 := by
      linarith [nearIsoscelesGap_add_one_eq_sqTriangularIndex (k + 1),
        pellT_eq_sqTriangularIndex (k + 1)]
    have hg0 : nearIsoscelesGap k + 2 = (pellT k : ℤ) + 1 := by
      linarith [nearIsoscelesGap_add_one_eq_sqTriangularIndex k, pellT_eq_sqTriangularIndex k]
    rw [hg1, pellT_succ, nearIsoscelesLeg_eq_sqTriangularIndex_add_two_mul_pellD,
      ← pellT_eq_sqTriangularIndex]
    push_cast; linarith
  have hnear : IsNearIsoscelesTriple (-(nearIsoscelesLeg k + 1))
      (nearIsoscelesGap (k + 1) + 2) := by
    rw [isNearIsoscelesTriple_iff, hhyp, PythagoreanTriple]
    have hp := (isNearIsoscelesTriple_iff _ _).mp (isNearIsoscelesTriple_nearIsosceles k)
    rw [PythagoreanTriple] at hp; linarith
  refine ⟨hn', hn' ▸ hnear, ?_⟩
  have hp := (isNearIsoscelesTriple_iff _ _).mp hnear
  rwa [hhyp, show -(nearIsoscelesLeg k + 1) + 1 = -nearIsoscelesLeg k by ring] at hp

/-! ### Bi-Pythagorean identities and the `(8, 41)` example -/

/-- If both triangular numbers `k(k + 1)/2` and `(k + j)(k + j + 1)/2` are perfect squares, then
the quadratic number `Π(k, j) = k(k + 1)(k + j)(k + j + 1)` is a perfect square. -/
theorem isSquarePair_of_isBiPythagoreanPair {k j : ℕ} (h : IsBiPythagoreanPair k j) :
    IsSquarePair k j := by
  rw [isBiPythagoreanPair_iff, isSquareTriangular_iff, isSquareTriangular_iff] at h
  rcases h with ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
  rw [isSquarePair_iff, quadraticNumber_eq_four_mul_triangular, hd₁, hd₂]
  exact ⟨2 * d₁ * d₂, by ring⟩

/-- The pair `(k, j) = (8, 41)` is bi-Pythagorean (`8 · 9 / 2 = 6^2` and `49 · 50 / 2 = 35^2`). -/
theorem isBiPythagoreanPair_eight_fortyOne : IsBiPythagoreanPair 8 41 := by
  rw [isBiPythagoreanPair_iff]
  have ht2 : sqTriangularIndex 2 = 8 := by
    rw [sqTriangularIndex_of_even (by decide : Even 2), pellX_two]; norm_num
  have ht3 : sqTriangularIndex 3 = 49 := by
    have hx3 : pellX 3 = 5 := by rw [pellX_add_two 1, pellX_two, pellX_one]
    rw [sqTriangularIndex_of_odd (by decide : Odd 3), show 3 - 1 = 2 by rfl, pellX_two, hx3]
    norm_num
  exact ⟨ht2 ▸ isSquareTriangular_sqTriangularIndex 2,
    show IsSquareTriangular 49 from ht3 ▸ isSquareTriangular_sqTriangularIndex 3⟩

private lemma intervalSumSq_add_nat (a : ℤ) :
    ∀ k : ℕ, intervalSumSq a (a + k) = ∑ i ∈ Finset.range (k + 1), (a + i) ^ 2
  | 0 => by simp
  | k + 1 => by
    rw [Nat.cast_succ, ← add_assoc, intervalSumSq_step (a := a) (b := a + k) (by omega),
      intervalSumSq_add_nat a k, Finset.sum_range_succ (n := k + 1)]
    push_cast; ring

/-- Sum of squares `812^2 + ⋯ + 820^2 = 5,992,764` for the positive bi-Pythagorean root at
`(k, j) = (8, 41)`. -/
theorem intervalSumSq_812_820 : intervalSumSq 812 820 = 5992764 := by
  simpa [Finset.sum_range_succ] using intervalSumSq_add_nat 812 8

/-- Sum of squares `862^2 + ⋯ + 869^2 = 5,992,764` on the matching right interval for
`(k, j) = (8, 41)` and `n' = 812`. -/
theorem intervalSumSq_862_869 : intervalSumSq 862 869 = 5992764 := by
  simpa [Finset.sum_range_succ] using intervalSumSq_add_nat 862 7

/-- The positive root `n' = 812` satisfies `EqualIntervalSumSq 41 0 8 812`. -/
theorem equalIntervalSumSq_41_0_8_812 : EqualIntervalSumSq 41 0 8 812 := by
  rw [equalIntervalSumSq_def]
  norm_num [intervalSumSq_812_820, intervalSumSq_862_869]

/-- Sum of squares `(-28)^2 + ⋯ + (-20)^2 = 5,244` for the negative bi-Pythagorean root at
`(k, j) = (8, 41)`. -/
theorem intervalSumSq_neg28_neg20 : intervalSumSq (-28) (-20) = 5244 := by
  simpa [Finset.sum_range_succ] using intervalSumSq_add_nat (-28) 8

/-- Sum of squares `22^2 + ⋯ + 29^2 = 5,244` on the matching right interval for
`(k, j) = (8, 41)` and `n'' = -28`. -/
theorem intervalSumSq_22_29 : intervalSumSq 22 29 = 5244 := by
  simpa [Finset.sum_range_succ] using intervalSumSq_add_nat 22 7

/-- The negative root `n'' = -28` satisfies `EqualIntervalSumSq 41 0 8 (-28)`. -/
theorem equalIntervalSumSq_41_0_8_neg28 : EqualIntervalSumSq 41 0 8 (-28) := by
  rw [equalIntervalSumSq_def]
  norm_num [intervalSumSq_neg28_neg20, intervalSumSq_22_29]

/-- Explicit values `(t_i, t_i(t_i + 1)/2, d_i)` of the first six square triangular numbers
(`i = 0, …, 5`). -/
theorem first_square_triangular_examples :
    (sqTriangularIndex 0 = 0 ∧ triangularNumber 0 = 0 ∧ pellD 0 = 0) ∧
      (sqTriangularIndex 1 = 1 ∧ triangularNumber 1 = 1 ∧ pellD 1 = 1) ∧
      (sqTriangularIndex 2 = 8 ∧ triangularNumber 8 = 36 ∧ pellD 2 = 6) ∧
      (sqTriangularIndex 3 = 49 ∧ triangularNumber 49 = 1225 ∧ pellD 3 = 35) ∧
      (sqTriangularIndex 4 = 288 ∧ triangularNumber 288 = 41616 ∧ pellD 4 = 204) ∧
      (sqTriangularIndex 5 = 1681 ∧ triangularNumber 1681 = 1413721 ∧ pellD 5 = 1189) := by
  simp only [← pellT_eq_sqTriangularIndex, pellT_succ, pellD_succ, pellT_zero, pellD_zero,
    triangularNumber_def]
  norm_num

/-- Explicit values `(n_i, n_i + 1, n_i + j_i + 2)` of the first eight positive near-isosceles
Pythagorean triples (`i = 1, …, 8`). -/
theorem first_nearIsosceles_examples :
    (nearIsoscelesLeg 1 = 3 ∧ nearIsoscelesGap 1 + 2 = 2) ∧
      (nearIsoscelesLeg 2 = 20 ∧ nearIsoscelesGap 2 + 2 = 9) ∧
      (nearIsoscelesLeg 3 = 119 ∧ nearIsoscelesGap 3 + 2 = 50) ∧
      (nearIsoscelesLeg 4 = 696 ∧ nearIsoscelesGap 4 + 2 = 289) ∧
      (nearIsoscelesLeg 5 = 4059 ∧ nearIsoscelesGap 5 + 2 = 1682) ∧
      (nearIsoscelesLeg 6 = 23660 ∧ nearIsoscelesGap 6 + 2 = 9801) ∧
      (nearIsoscelesLeg 7 = 137903 ∧ nearIsoscelesGap 7 + 2 = 57122) ∧
      (nearIsoscelesLeg 8 = 803760 ∧ nearIsoscelesGap 8 + 2 = 332929) := by
  simp only [nearIsoscelesLeg_eq_sqTriangularIndex_add_two_mul_pellD, ← pellT_eq_sqTriangularIndex]
  have hg : ∀ i, nearIsoscelesGap i + 2 = (pellT i : ℤ) + 1 := fun i ↦ by
    linarith [nearIsoscelesGap_add_one_eq_sqTriangularIndex i, pellT_eq_sqTriangularIndex i]
  simp only [hg, pellT_succ, pellD_succ, pellT_zero, pellD_zero]
  norm_num

end Papers.arxiv_2508_06598
