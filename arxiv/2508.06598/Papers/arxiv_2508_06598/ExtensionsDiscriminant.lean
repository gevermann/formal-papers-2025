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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Function.Basic
public import Papers.arxiv_2508_06598.IntervalReduction
public import Papers.arxiv_2508_06598.PellPythagorean

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector Extensions, Lucas' Square Pyramid Case, and Positive-`m` Discriminant Bounds

This module formalizes the `s`-vector product generalizations, the `k = 1` reduction and Lucas'
Square Pyramid identity, the general rational-root denominator divisibility and discriminant
characterization, and the `j = 0, m > 0` upper/lower bounds, `0 < m < 7` nonexistence theorem, and
tabulated rational/integer solutions from Vladimir Gurvich and Mariya Naumova, *On pairs of
triangular numbers whose product is a perfect square and pairs of intervals of successive integers
with equal sums of squares* (`arXiv:2508.06598v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_06598.consecProdVec`, `IsTypeOneVec`, `IsTypeTwoVec`: consecutive-product
  functional `∏ r, v r * (v r + 1)` and type-(i) / type-(ii) square predicates on `Fin s → ℕ`.
- `Papers.arxiv_2508_06598.isTypeOneVec_pair_add_iff`,
  `Papers.arxiv_2508_06598.not_isSquare_mul_succ_of_pos`,
  `Papers.arxiv_2508_06598.not_isTypeOneVec_one`,
  `Papers.arxiv_2508_06598.isTypeTwoVec_one_iff`: `s = 2` bridge to `IsSquarePair` and Euler's
  complete `s = 1` characterization.
- `Papers.arxiv_2508_06598.consecProdVec_update_three_of_eq_two`,
  `Papers.arxiv_2508_06598.isTypeVec_swap_two_three`,
  `Papers.arxiv_2508_06598.isTypeVec_swap_three_two`,
  `Papers.arxiv_2508_06598.isTypeTwoVec_two_mul_of_isSquareTriangular`: the `2 ↔ 3` entry-swap
  duality, the worked `(3, 24) ↔ (2, 24)` example, Euler's `s = 1 → s = 2` doubling construction,
  and all eight sporadic `s = 2` type-(ii) pairs.
- `Papers.arxiv_2508_06598.equalIntervalSumSq_one_right`,
  `Papers.arxiv_2508_06598.lucas_square_pyramid`,
  `Papers.arxiv_2508_06598.equalIntervalSumSq_lucas_pyramid`: `k = 1` single-square reduction and
  Lucas' Square Pyramid identity `1^2 + ⋯ + 24^2 = 70^2`.
- `Papers.arxiv_2508_06598.isSquare_discriminant_and_den_dvd_of_rat_root`,
  `Papers.arxiv_2508_06598.discriminant_zero_left`,
  `Papers.arxiv_2508_06598.four_mul_k_bound_of_isSquare_discriminant_zero`,
  `Papers.arxiv_2508_06598.not_isSquare_discriminant_zero_of_lt_seven`,
  `Papers.arxiv_2508_06598.not_exists_equalIntervalSumSq_zero_of_lt_seven`,
  `Papers.arxiv_2508_06598.discriminant_zero_nonneg_iff_real`: rational-root denominator
  divisibility into `2(m + 1)`, `j = 0` discriminant reduction, upper/lower bounds on `k`, and
  unconditional nonexistence of rational or integer solutions for `0 < m < 7` and `k ≥ 1`.
- `Papers.arxiv_2508_06598.type_two_3_24_swap_paper_counterexample`: refutation of the
  paper's classification of `(3, 24)` outside the `2 ↔ 3` swap family.
- `Papers.arxiv_2508_06598.table4_rational_and_integer_solutions`,
  `Papers.arxiv_2508_06598.table4_box_discriminant_isSquare_iff`,
  `Papers.arxiv_2508_06598.table4_box_complete`,
  `Papers.arxiv_2508_06598.table5_degenerate_and_sample_integer_solutions`: exhaustive
  box-complete verification of all rational and integer solutions in Table 4 (`1 ≤ m, k ≤ 100`),
  together with the computable discriminant-box checker `checkDiscBox` and Table 5 degenerate
  `D = 0` unique integer roots.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`), Section 1 & Section 3 (lines
  170–183, 692–703), Section 7 (lines 1696–1779), Section 8.5 `\label{Lucas}` (lines 2347–2372),
  Section 8.6 `\label{s-m>0}` and Table 4 `\label{t4}` (lines 2374–2463), and Section 8.7 Table 5
  `\label{t5}` (lines 2464–2986).

## Source notes

- At `main.tex` lines 1760–1765 (`arXiv:2508.06598v4`), `(3, 24)` is
  listed first among `s = 2` type-(ii) solutions said not to arise from the `2 ↔ 3` swap or Euler
  doubling families, contradicting lines 1737–1745, where `![3, 24] = Function.update ![2, 24] 0 3`
  pairs with the type-(i) vector `![2, 24]` (`type_two_3_24_swap_paper_counterexample`).
- At `main.tex` line 1769 (`arXiv:2508.06598v4`), the fifth
  sporadic `s = 2` type-(ii) identity is printed as `2 \cdot (7 \cdot 8)(63 \cdot 64) = (2^5 \cdot
  3 \cdot 7)^2 = 777^2`. The factored base `2^5 \cdot 3 \cdot 7` equals `672` with `672^2 =
  451584 = 2 \cdot 56 \cdot 4032`, whereas `777^2 = 603729 \neq 451584`
  (`type_two_7_63_paper_decimal_counterexample`). The repaired decimal value `672^2` is proved in
  `sporadic_typeTwo_pairs_two`.
-/

public section

namespace Papers.arxiv_2508_06598

open scoped BigOperators

/-! ### Section 7: `s`-vector generalizations and extensions -/

/-- Product `∏ r, v r * (v r + 1)` of consecutive-integer pairs associated with an `s`-vector
`v : Fin s → ℕ`. -/
def consecProdVec {s : ℕ} (v : Fin s → ℕ) : ℕ :=
  ∏ r, v r * (v r + 1)

lemma consecProdVec_def {s : ℕ} (v : Fin s → ℕ) :
    consecProdVec v = ∏ r, v r * (v r + 1) := by
  rw [consecProdVec]

@[simp]
lemma consecProdVec_zero (v : Fin 0 → ℕ) : consecProdVec v = 1 := by
  simp [consecProdVec_def]

@[simp]
lemma consecProdVec_one (v : Fin 1 → ℕ) : consecProdVec v = v 0 * (v 0 + 1) := by
  rw [consecProdVec_def, Fin.prod_univ_one]

@[simp]
lemma consecProdVec_two (v : Fin 2 → ℕ) :
    consecProdVec v = v 0 * (v 0 + 1) * (v 1 * (v 1 + 1)) := by
  rw [consecProdVec_def, Fin.prod_univ_two]

/-- Relation `consecProdVec v = 2^s * ∏ r, triangularNumber (v r)` expressing the consecutive
product in terms of triangular numbers. -/
theorem consecProdVec_eq_two_pow_mul_prod_triangular {s : ℕ} (v : Fin s → ℕ) :
    consecProdVec v = 2 ^ s * ∏ r, triangularNumber (v r) := by
  rw [consecProdVec_def]
  have hterm : ∀ r : Fin s, v r * (v r + 1) = 2 * triangularNumber (v r) :=
    fun r ↦ (two_mul_triangularNumber (v r)).symm
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A positive integer `s`-vector `v : Fin s → ℕ` is of type one if `∏ r, v r * (v r + 1)` is a
perfect square. -/
def IsTypeOneVec {s : ℕ} (v : Fin s → ℕ) : Prop :=
  (∀ r, 0 < v r) ∧ IsSquare (consecProdVec v)

@[simp]
lemma isTypeOneVec_iff {s : ℕ} (v : Fin s → ℕ) :
    IsTypeOneVec v ↔ (∀ r, 0 < v r) ∧ IsSquare (consecProdVec v) :=
  Iff.rfl

/-- A positive integer `s`-vector `v : Fin s → ℕ` is of type two if `2 * ∏ r, v r * (v r + 1)` is
a perfect square. -/
def IsTypeTwoVec {s : ℕ} (v : Fin s → ℕ) : Prop :=
  (∀ r, 0 < v r) ∧ IsSquare (2 * consecProdVec v)

@[simp]
lemma isTypeTwoVec_iff {s : ℕ} (v : Fin s → ℕ) :
    IsTypeTwoVec v ↔ (∀ r, 0 < v r) ∧ IsSquare (2 * consecProdVec v) :=
  Iff.rfl

private lemma isSquare_four_mul_nat_iff (n : ℕ) : IsSquare (4 * n) ↔ IsSquare n := by
  constructor
  · rintro ⟨m, hm⟩
    rcases Nat.even_or_odd m with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · exact ⟨d, by linarith⟩
    · have hodd : (2 * d + 1) * (2 * d + 1) = 4 * (d * d + d) + 1 := by ring
      rw [hodd] at hm; omega
  · rintro ⟨d, rfl⟩
    exact ⟨2 * d, by ring⟩

/-- At `s = 2`, a pair `![k, k + j]` with `0 < k` is of type one if and only if `(k, j)` is a
square pair. -/
theorem isTypeOneVec_pair_add_iff {k : ℕ} (hk : 0 < k) (j : ℕ) :
    IsTypeOneVec ![k, k + j] ↔ IsSquarePair k j := by
  rw [isTypeOneVec_iff, consecProdVec_two, isSquarePair_iff, quadraticNumber_def]
  have hpos : ∀ r : Fin 2, 0 < (![k, k + j] : Fin 2 → ℕ) r := by
    rw [Fin.forall_fin_two]; exact ⟨hk, Nat.add_pos_left hk j⟩
  have hmul : (![k, k + j] : Fin 2 → ℕ) 0 * ((![k, k + j] : Fin 2 → ℕ) 0 + 1) *
      ((![k, k + j] : Fin 2 → ℕ) 1 * ((![k, k + j] : Fin 2 → ℕ) 1 + 1)) =
      k * (k + 1) * (k + j) * (k + j + 1) := by
    simp [mul_assoc]
  rw [hmul]
  exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨hpos, hs⟩⟩

/-- For coprime natural numbers `a` and `b`, `a * b` is a perfect square if and only if both `a`
and `b` are perfect squares. -/
theorem isSquare_mul_iff_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
  constructor
  · rintro ⟨c, hc⟩
    have hc' : a * b = c ^ 2 := by rw [sq]; exact hc
    have hgcd1 : IsUnit (gcd a b) := isUnit_iff_eq_one.mpr hab
    have hgcd2 : IsUnit (gcd b a) := isUnit_iff_eq_one.mpr hab.symm
    obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow hgcd1 hc'
    obtain ⟨e, he⟩ := exists_eq_pow_of_mul_eq_pow hgcd2 (mul_comm a b ▸ hc')
    exact ⟨⟨d, by rw [hd, sq]⟩, ⟨e, by rw [he, sq]⟩⟩
  · rintro ⟨⟨d, rfl⟩, ⟨e, rfl⟩⟩
    exact ⟨d * e, by ring⟩

/-- Two consecutive positive integers `k` and `k + 1` cannot both be perfect squares, and hence
their coprime product `k * (k + 1)` is never a perfect square. -/
theorem not_isSquare_mul_succ_of_pos {k : ℕ} (hk : 0 < k) : ¬ IsSquare (k * (k + 1)) := by
  have hcop : Nat.Coprime k (k + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  rw [isSquare_mul_iff_of_coprime hcop]
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hx_pos : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · omega
    · exact h
  have hxy : x < y := by
    by_contra! hle
    have hmul : y * y ≤ x * x := Nat.mul_le_mul hle hle
    omega
  have hy_ge : (x + 1) * (x + 1) ≤ y * y := Nat.mul_le_mul hxy hxy
  nlinarith

/-- No `1`-vector `v : Fin 1 → ℕ` is of type one. -/
theorem not_isTypeOneVec_one (v : Fin 1 → ℕ) : ¬ IsTypeOneVec v := by
  rw [isTypeOneVec_iff, consecProdVec_one]
  rintro ⟨hpos, hsq⟩
  exact not_isSquare_mul_succ_of_pos (hpos 0) hsq

/-- Euler's characterization at `s = 1`: `v : Fin 1 → ℕ` is of type two if and only if `0 < v 0`
and `v 0` is a square-triangular index. -/
theorem isTypeTwoVec_one_iff (v : Fin 1 → ℕ) :
    IsTypeTwoVec v ↔ 0 < v 0 ∧ IsSquareTriangular (v 0) := by
  rw [isTypeTwoVec_iff, consecProdVec_one, Fin.forall_fin_one, isSquareTriangular_iff]
  have hmul : 2 * (v 0 * (v 0 + 1)) = 4 * triangularNumber (v 0) := by
    rw [← two_mul_triangularNumber]; ring
  rw [hmul, isSquare_four_mul_nat_iff]

/-- Explicit Pell-Euler parameterization of all `s = 1` type-(ii) vectors via positive indices of
`sqTriangularIndex`. -/
theorem isTypeTwoVec_one_iff_exists_sqTriangularIndex (v : Fin 1 → ℕ) :
    IsTypeTwoVec v ↔ ∃ i, 1 ≤ i ∧ v 0 = sqTriangularIndex i := by
  rw [isTypeTwoVec_one_iff, isSquareTriangular_iff_exists_sqTriangularIndex]
  constructor
  · rintro ⟨hpos, ⟨i, hi⟩⟩
    refine ⟨i, ?_, hi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [sqTriangularIndex_zero] at hi; omega
    · exact hi_pos
  · rintro ⟨i, hi, hv⟩
    refine ⟨?_, ⟨i, hv⟩⟩
    have hlt := sqTriangularIndex_strictMono (Nat.pos_of_ne_zero (by omega) : 0 < i)
    rw [sqTriangularIndex_zero] at hlt
    omega

/-- Replacing an entry `v r₀ = 2` with `3` multiplies `consecProdVec` by `2`. -/
theorem consecProdVec_update_three_of_eq_two {s : ℕ} {v : Fin s → ℕ} {r₀ : Fin s}
    (hv : v r₀ = 2) :
    consecProdVec (Function.update v r₀ 3) = 2 * consecProdVec v := by
  rw [consecProdVec_def, consecProdVec_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  have hrest :
      ∏ x ∈ Finset.univ.erase r₀, Function.update v r₀ 3 x * (Function.update v r₀ 3 x + 1) =
        ∏ x ∈ Finset.univ.erase r₀, v x * (v x + 1) := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hne : x ≠ r₀ := (Finset.mem_erase.mp hx).1
    simp [Function.update_of_ne hne]
  rw [hrest, Function.update_self, hv]
  ring

/-- Entry-swap duality (`2 ↦ 3`): if `v r₀ = 2`, updating `r₀` to `3` interchanges type-(i) and
type-(ii) solutions. -/
theorem isTypeVec_swap_two_three {s : ℕ} {v : Fin s → ℕ} {r₀ : Fin s} (hv : v r₀ = 2) :
    (IsTypeOneVec v ↔ IsTypeTwoVec (Function.update v r₀ 3)) ∧
      (IsTypeTwoVec v ↔ IsTypeOneVec (Function.update v r₀ 3)) := by
  have hpos_iff : (∀ r, 0 < v r) ↔ ∀ r, 0 < Function.update v r₀ 3 r := by
    constructor <;> intro hp r
    · by_cases hr : r = r₀
      · subst hr; simp
      · simpa [Function.update_of_ne hr] using hp r
    · by_cases hr : r = r₀
      · subst hr; omega
      · have h := hp r; rwa [Function.update_of_ne hr] at h
  have hprod := consecProdVec_update_three_of_eq_two hv
  have hprod2 : 2 * consecProdVec (Function.update v r₀ 3) = 4 * consecProdVec v := by
    rw [hprod]; ring
  refine ⟨?_, ?_⟩
  · rw [isTypeOneVec_iff, isTypeTwoVec_iff, hpos_iff, hprod2, isSquare_four_mul_nat_iff]
  · rw [isTypeTwoVec_iff, isTypeOneVec_iff, hpos_iff, hprod]

/-- Replacing an entry `v r₀ = 3` with `2` halves `consecProdVec`, expressed without division as
`2 * consecProdVec (Function.update v r₀ 2) = consecProdVec v`. -/
theorem two_mul_consecProdVec_update_two_of_eq_three {s : ℕ} {v : Fin s → ℕ} {r₀ : Fin s}
    (hv : v r₀ = 3) :
    2 * consecProdVec (Function.update v r₀ 2) = consecProdVec v := by
  set v' := Function.update v r₀ 2
  have hv' : v' r₀ = 2 := Function.update_self r₀ 2 v
  have hback : Function.update v' r₀ 3 = v := by
    rw [Function.update_idem, ← hv, Function.update_eq_self]
  have h := consecProdVec_update_three_of_eq_two hv'
  rwa [hback, eq_comm] at h

/-- Entry-swap duality (`3 ↦ 2`): if `v r₀ = 3`, updating `r₀` to `2` interchanges type-(i) and
type-(ii) solutions. -/
theorem isTypeVec_swap_three_two {s : ℕ} {v : Fin s → ℕ} {r₀ : Fin s} (hv : v r₀ = 3) :
    (IsTypeOneVec v ↔ IsTypeTwoVec (Function.update v r₀ 2)) ∧
      (IsTypeTwoVec v ↔ IsTypeOneVec (Function.update v r₀ 2)) := by
  set v' := Function.update v r₀ 2
  have hv' : v' r₀ = 2 := Function.update_self r₀ 2 v
  have hback : Function.update v' r₀ 3 = v := by
    rw [Function.update_idem, ← hv, Function.update_eq_self]
  obtain ⟨h1, h2⟩ := isTypeVec_swap_two_three hv'
  rw [hback] at h1 h2
  exact ⟨h2.symm, h1.symm⟩

/-- Worked `2 ↔ 3` swap example pairing the type-(ii) vector `![3, 24]` (`120^2`) with the
type-(i) vector `![2, 24]` (`60^2`). -/
theorem typeVec_swap_example_3_24_and_2_24 :
    2 * (3 * 4) * (24 * 25) = 120 ^ 2 ∧
      (2 * 3) * (24 * 25) = 60 ^ 2 ∧
      IsTypeTwoVec ![3, 24] ∧
      IsTypeOneVec ![2, 24] := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [isTypeTwoVec_iff, consecProdVec_two, Fin.forall_fin_two]
    exact ⟨⟨by decide, by decide⟩, ⟨120, by norm_num⟩⟩
  · rw [isTypeOneVec_iff, consecProdVec_two, Fin.forall_fin_two]
    exact ⟨⟨by decide, by decide⟩, ⟨60, by norm_num⟩⟩

/-- Algebraic identity underlying Euler's `s = 1 → s = 2` doubling construction: whenever
`2 * k * (k + 1) = d^2`, `(2k(2k + 1))((2k + 1)(2k + 2)) = 2(d(2k + 1))^2`. -/
theorem euler_doubling_prod_eq {k d : ℕ} (hd : 2 * k * (k + 1) = d ^ 2) :
    (2 * k * (2 * k + 1)) * ((2 * k + 1) * (2 * k + 2)) = 2 * (d * (2 * k + 1)) ^ 2 := by
  calc
    (2 * k * (2 * k + 1)) * ((2 * k + 1) * (2 * k + 2)) =
        2 * (2 * k * (k + 1)) * (2 * k + 1) ^ 2 := by ring
    _ = 2 * d ^ 2 * (2 * k + 1) ^ 2 := by rw [hd]
    _ = 2 * (d * (2 * k + 1)) ^ 2 := by ring

/-- Every positive solution `2 * k * (k + 1) = d^2` (`0 < k`) generates the `s = 2` type-(ii)
vector `![2k, 2k + 1]`. -/
theorem isTypeTwoVec_two_mul_of_euler_eq {k d : ℕ} (hk : 0 < k) (hd : 2 * k * (k + 1) = d ^ 2) :
    IsTypeTwoVec ![2 * k, 2 * k + 1] := by
  rw [isTypeTwoVec_iff, consecProdVec_two, Fin.forall_fin_two]
  refine ⟨⟨Nat.mul_pos (by norm_num) hk, Nat.succ_pos _⟩, ⟨2 * d * (2 * k + 1), ?_⟩⟩
  have hprod := euler_doubling_prod_eq hd
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    2 * (2 * k * (2 * k + 1) * ((2 * k + 1) * (2 * k + 1 + 1))) =
        2 * ((2 * k * (2 * k + 1)) * ((2 * k + 1) * (2 * k + 2))) := by ring
    _ = 2 * (2 * (d * (2 * k + 1)) ^ 2) := by rw [hprod]
    _ = 2 * d * (2 * k + 1) * (2 * d * (2 * k + 1)) := by ring

/-- Every positive square-triangular index `k` (`0 < k`) generates the `s = 2` type-(ii) solution
`![2k, 2k + 1]`. -/
theorem isTypeTwoVec_two_mul_of_isSquareTriangular {k : ℕ} (hk : 0 < k)
    (ht : IsSquareTriangular k) :
    IsTypeTwoVec ![2 * k, 2 * k + 1] := by
  rcases (isSquareTriangular_iff k).mp ht with ⟨m, hm⟩
  have hd : 2 * k * (k + 1) = (2 * m) ^ 2 := by
    have h2 := two_mul_triangularNumber k
    calc
      2 * k * (k + 1) = 2 * (k * (k + 1)) := by ring
      _ = 2 * (2 * triangularNumber k) := by rw [← h2]
      _ = 2 * (2 * (m * m)) := by rw [hm]
      _ = (2 * m) ^ 2 := by ring
  exact isTypeTwoVec_two_mul_of_euler_eq hk hd

/-- Counterexample witnessing the decimal typo in the fifth sporadic `s = 2` type-(ii) example:
`2 * (7 * 8) * (63 * 64) = 451584 ≠ 603729 = 777^2`. -/
theorem type_two_7_63_paper_decimal_counterexample :
    2 * (7 * 8) * (63 * 64) ≠ 777 ^ 2 := by
  norm_num

/-- Exact square factorizations and `IsTypeTwoVec` proofs for all eight displayed `s = 2`
type-(ii) pairs `(3, 24), (4, 9), (5, 15), (6, 27), (7, 63), (9, 80), (11, 32), (15, 120)` (with
the repaired decimal root `2^5 * 3 * 7 = 672` at `(7, 63)`). -/
theorem sporadic_typeTwo_pairs_two :
    (2 * (3 * 4) * (24 * 25) = (2 ^ 3 * 3 * 5) ^ 2 ∧ 2 ^ 3 * 3 * 5 = 120 ∧
        IsTypeTwoVec ![3, 24]) ∧
      (2 * (4 * 5) * (9 * 10) = (2 ^ 2 * 3 * 5) ^ 2 ∧ 2 ^ 2 * 3 * 5 = 60 ∧
        IsTypeTwoVec ![4, 9]) ∧
      (2 * (5 * 6) * (15 * 16) = (2 ^ 3 * 3 * 5) ^ 2 ∧ 2 ^ 3 * 3 * 5 = 120 ∧
        IsTypeTwoVec ![5, 15]) ∧
      (2 * (6 * 7) * (27 * 28) = (2 ^ 2 * 3 ^ 2 * 7) ^ 2 ∧ 2 ^ 2 * 3 ^ 2 * 7 = 252 ∧
        IsTypeTwoVec ![6, 27]) ∧
      (2 * (7 * 8) * (63 * 64) = (2 ^ 5 * 3 * 7) ^ 2 ∧ 2 ^ 5 * 3 * 7 = 672 ∧
        IsTypeTwoVec ![7, 63]) ∧
      (2 * (9 * 10) * (80 * 81) = (2 ^ 3 * 3 ^ 3 * 5) ^ 2 ∧ 2 ^ 3 * 3 ^ 3 * 5 = 1080 ∧
        IsTypeTwoVec ![9, 80]) ∧
      (2 * (11 * 12) * (32 * 33) = (2 ^ 4 * 3 * 11) ^ 2 ∧ 2 ^ 4 * 3 * 11 = 528 ∧
        IsTypeTwoVec ![11, 32]) ∧
      (2 * (15 * 16) * (120 * 121) = (2 ^ 4 * 3 * 5 * 11) ^ 2 ∧ 2 ^ 4 * 3 * 5 * 11 = 2640 ∧
        IsTypeTwoVec ![15, 120]) := by
  have mkTypeTwo : ∀ a b root : ℕ, 0 < a → 0 < b →
      2 * (a * (a + 1) * (b * (b + 1))) = root * root → IsTypeTwoVec ![a, b] := by
    intro a b root ha hb hsq
    rw [isTypeTwoVec_iff, consecProdVec_two, Fin.forall_fin_two]
    exact ⟨⟨ha, hb⟩, ⟨root, by simpa using hsq⟩⟩
  refine ⟨⟨by norm_num, by norm_num, mkTypeTwo 3 24 120 (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num, mkTypeTwo 4 9 60 (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num, mkTypeTwo 5 15 120 (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num, mkTypeTwo 6 27 252 (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num, mkTypeTwo 7 63 672 (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num, mkTypeTwo 9 80 1080 (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num, mkTypeTwo 11 32 528 (by norm_num) (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num, mkTypeTwo 15 120 2640 (by norm_num) (by norm_num) (by norm_num)⟩⟩

/-- None of the seven pairs `(4, 9), (5, 15), (6, 27), (7, 63), (9, 80), (11, 32), (15, 120)`
arises from a `2 ↔ 3` entry swap or from Euler's doubling construction `![2k, 2k + 1]` (or its
reversal `![2k + 1, 2k]`). -/
theorem sporadic_typeTwo_not_swap_or_euler_doubling :
    ∀ p ∈ ([(4, 9), (5, 15), (6, 27), (7, 63), (9, 80), (11, 32), (15, 120)] : List (ℕ × ℕ)),
      (¬ ∃ (v : Fin 2 → ℕ) (r₀ : Fin 2),
          (v r₀ = 2 ∧ ![p.1, p.2] = Function.update v r₀ 3) ∨
            (v r₀ = 3 ∧ ![p.1, p.2] = Function.update v r₀ 2)) ∧
        (¬ ∃ k : ℕ, ![p.1, p.2] = ![2 * k, 2 * k + 1] ∨ ![p.1, p.2] = ![2 * k + 1, 2 * k]) := by
  have hnot : ∀ a b : ℕ, 4 ≤ a → 4 ≤ b → a + 1 < b →
      (¬ ∃ (v : Fin 2 → ℕ) (r₀ : Fin 2),
          (v r₀ = 2 ∧ ![a, b] = Function.update v r₀ 3) ∨
            (v r₀ = 3 ∧ ![a, b] = Function.update v r₀ 2)) ∧
        (¬ ∃ k : ℕ, ![a, b] = ![2 * k, 2 * k + 1] ∨ ![a, b] = ![2 * k + 1, 2 * k]) := by
    intro a b ha hb hab
    refine ⟨?_, ?_⟩
    · rintro ⟨v, r₀, ⟨_, heq⟩ | ⟨_, heq⟩⟩
      · have hval := congrFun heq r₀
        rw [Function.update_self] at hval
        fin_cases r₀ <;> simp at hval <;> omega
      · have hval := congrFun heq r₀
        rw [Function.update_self] at hval
        fin_cases r₀ <;> simp at hval <;> omega
    · rintro ⟨k, heq | heq⟩
      · have h0 : a = 2 * k := by simpa using congrFun heq 0
        have h1 : b = 2 * k + 1 := by simpa using congrFun heq 1
        omega
      · have h0 : a = 2 * k + 1 := by simpa using congrFun heq 0
        have h1 : b = 2 * k := by simpa using congrFun heq 1
        omega
  rintro ⟨a, b⟩ hp
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact hnot _ _ (by omega) (by omega) (by omega)

/-- Counterexample refuting the inclusion of `(3, 24)` among `s = 2` type-(ii) pairs not
arising from the `2 ↔ 3` swap or Euler doubling families (`main.tex:1760–1765`): `![3, 24]` is
of type (ii) (`120^2`), `![2, 24]` is of type (i) (`60^2`), `![2, 24] 0 = 2`, and
`![3, 24] = Function.update ![2, 24] 0 3`. -/
theorem type_two_3_24_swap_paper_counterexample :
    IsTypeTwoVec ![3, 24] ∧
      IsTypeOneVec ![2, 24] ∧
      (![2, 24] : Fin 2 → ℕ) 0 = 2 ∧
      (![3, 24] : Fin 2 → ℕ) = Function.update ![2, 24] 0 3 := by
  refine ⟨typeVec_swap_example_3_24_and_2_24.2.2.1,
    typeVec_swap_example_3_24_and_2_24.2.2.2, rfl, ?_⟩
  ext i
  fin_cases i <;> simp

/-! ### Section 8.5: Case `k = 1` and Lucas' Square Pyramid identity -/

/-- When `k = 1`, `EqualIntervalSumSq j m 1 n` reduces to the single-square sum equation
`(n - m)^2 + ⋯ + (n + 1)^2 = (n + j + 2)^2`. -/
theorem equalIntervalSumSq_one_right (j m n : ℤ) :
    EqualIntervalSumSq j m 1 n ↔ intervalSumSq (n - m) (n + 1) = (n + j + 2) ^ 2 := by
  rw [equalIntervalSumSq_def]
  have h1 : n + 1 + j + 1 = n + j + 2 := by ring
  have h2 : n + 2 * 1 + j = n + j + 2 := by ring
  rw [h1, h2, intervalSumSq_self]

/-- Lucas' Square Pyramid identity `1^2 + 2^2 + ⋯ + 24^2 = 70^2`. -/
theorem lucas_square_pyramid : intervalSumSq 1 24 = 70 ^ 2 := by
  have h := six_mul_intervalSumSq_one (t := 24) (by norm_num)
  linarith

/-- Realizations of Lucas' Square Pyramid identity `1^2 + ⋯ + 24^2 = 70^2` (at `m = 22, n = 23`)
and `0^2 + 1^2 + ⋯ + 24^2 = 70^2` (at `m = n = 23`) as instances of `EqualIntervalSumSq`. -/
theorem equalIntervalSumSq_lucas_pyramid :
    EqualIntervalSumSq 45 22 1 23 ∧ EqualIntervalSumSq 45 23 1 23 := by
  refine ⟨?_, ?_⟩
  · rw [equalIntervalSumSq_one_right]
    simpa using lucas_square_pyramid
  · rw [equalIntervalSumSq_one_right]
    have hsplit := intervalSumSq_split (a := 0) (b := 0) (c := 24) (by norm_num) (by norm_num)
    rw [intervalSumSq_self] at hsplit
    have h0 : intervalSumSq (23 - 23) (23 + 1) = intervalSumSq 0 24 := by rfl
    have h1 : intervalSumSq (0 + 1 : ℤ) 24 = intervalSumSq 1 24 := by norm_num
    rw [h0, ← hsplit, h1, lucas_square_pyramid]
    norm_num

/-! ### Section 8.6: Rational-root denominators, `j = 0, m > 0` bounds, and nonexistence -/

private lemma four_mul_quadCoeffA_mul_poly_rat (j m k : ℤ) (r : ℚ) :
    4 * (quadCoeffA m : ℚ) *
        ((quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k) =
      (2 * (quadCoeffA m : ℚ) * r + (quadCoeffB j m k : ℚ)) ^ 2 - (discriminant j m k : ℚ) := by
  rw [← discriminant_eq_quadCoeff_rat]
  ring

/-- For `0 ≤ m`, a rational root of the quadratic equation exists if and only if
`discriminant j m k` is a perfect square; moreover, when `discriminant j m k = s^2`, the rational
roots are given explicitly by `(-quadCoeffB j m k ∓ s) / (2 * (m + 1))`. -/
theorem quad_rat_eq_zero_iff_of_sq {j m k s : ℤ} (hm : 0 ≤ m)
    (hD : discriminant j m k = s ^ 2) (r : ℚ) :
    (quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k = 0 ↔
      r = (-(quadCoeffB j m k : ℚ) - s) / (2 * (m + 1)) ∨
        r = (-(quadCoeffB j m k : ℚ) + s) / (2 * (m + 1)) := by
  have ha_pos : (0 : ℚ) < (quadCoeffA m : ℚ) := by
    rw [quadCoeffA_apply]; exact_mod_cast (by omega : 0 < m + 1)
  have h4a_ne : 4 * (quadCoeffA m : ℚ) ≠ 0 := by positivity
  have h2m_ne : (2 : ℚ) * ((m : ℚ) + 1) ≠ 0 := by
    have hm1 : (0 : ℚ) < (m : ℚ) + 1 := by exact_mod_cast (by omega : 0 < m + 1)
    positivity
  have hmul :
      ((quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k = 0) ↔
        4 * (quadCoeffA m : ℚ) *
          ((quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k) = 0 :=
    ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left h4a_ne⟩
  rw [hmul, four_mul_quadCoeffA_mul_poly_rat, hD, quadCoeffA_apply]
  push_cast
  have hfac :
      (2 * ((m : ℚ) + 1) * r + (quadCoeffB j m k : ℚ)) ^ 2 - (s : ℚ) ^ 2 =
        (2 * ((m : ℚ) + 1) * r + (quadCoeffB j m k : ℚ) + s) *
          (2 * ((m : ℚ) + 1) * r + (quadCoeffB j m k : ℚ) - s) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; rw [eq_div_iff h2m_ne]; linarith
    · right; rw [eq_div_iff h2m_ne]; linarith
  · rintro (rfl | rfl)
    · left; field_simp [h2m_ne]; ring
    · right; field_simp [h2m_ne]; ring

/-- Every rational root `r : ℚ` of the quadratic equation (`0 ≤ m`) forces `discriminant j m k` to
be an integer square and `r * (2 * (m + 1))` to be an integer, so the reduced denominator `r.den`
divides `2 * (m + 1).toNat`. -/
theorem isSquare_discriminant_and_den_dvd_of_rat_root {j m k : ℤ} {r : ℚ} (hm : 0 ≤ m)
    (hr : (quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k = 0) :
    IsSquare (discriminant j m k) ∧
      (∃ z : ℤ, r * (2 * ((m : ℚ) + 1)) = z) ∧
      r.den ∣ 2 * (m + 1).toNat := by
  have hcomp := four_mul_quadCoeffA_mul_poly_rat j m k r
  rw [hr, mul_zero, eq_comm, sub_eq_zero] at hcomp
  have hsqQ : IsSquare (discriminant j m k : ℚ) := by
    refine ⟨2 * (quadCoeffA m : ℚ) * r + (quadCoeffB j m k : ℚ), ?_⟩
    linarith [sq (2 * (quadCoeffA m : ℚ) * r + (quadCoeffB j m k : ℚ))]
  have hsqZ : IsSquare (discriminant j m k) := Rat.isSquare_intCast_iff.mp hsqQ
  rcases hsqZ with ⟨s, hs⟩
  have hs' : discriminant j m k = s ^ 2 := by rw [hs]; ring
  have hroots := (quad_rat_eq_zero_iff_of_sq hm hs' r).mp hr
  have h2m_ne : (2 : ℚ) * ((m : ℚ) + 1) ≠ 0 := by
    have hm1 : (0 : ℚ) < (m : ℚ) + 1 := by exact_mod_cast (by omega : 0 < m + 1)
    positivity
  have hz : ∃ z : ℤ, r * (2 * ((m : ℚ) + 1)) = z := by
    rcases hroots with rfl | rfl
    · refine ⟨-quadCoeffB j m k - s, ?_⟩
      push_cast; exact div_mul_cancel₀ _ h2m_ne
    · refine ⟨-quadCoeffB j m k + s, ?_⟩
      push_cast; exact div_mul_cancel₀ _ h2m_ne
  refine ⟨⟨s, hs⟩, hz, ?_⟩
  rcases hz with ⟨z, hz_eq⟩
  set N : ℕ := 2 * (m + 1).toNat
  have hN_int : (N : ℤ) = 2 * (m + 1) := by
    simp [N, Int.toNat_of_nonneg (by omega : 0 ≤ m + 1)]
  have hN_rat : (N : ℚ) = 2 * ((m : ℚ) + 1) := by exact_mod_cast hN_int
  rw [← hN_rat, ← Rat.num_div_den r] at hz_eq
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hmulQ : (r.num : ℚ) * (N : ℚ) = (z : ℚ) * (r.den : ℚ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hden_ne] at hz_eq
    exact hz_eq
  have hmulZ : r.num * (N : ℤ) = z * (r.den : ℤ) := by exact_mod_cast hmulQ
  have hmulN : r.num.natAbs * N = z.natAbs * r.den := by
    have h := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using h
  have hdvd : r.den ∣ r.num.natAbs * N := ⟨z.natAbs, by linarith⟩
  exact r.reduced.symm.dvd_of_dvd_mul_left hdvd

/-- Equivalence between existence of a rational root and squareness of `discriminant j m k` for
`0 ≤ m`. -/
theorem exists_rat_root_iff_isSquare_discriminant {j m k : ℤ} (hm : 0 ≤ m) :
    (∃ r : ℚ, (quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k = 0) ↔
      IsSquare (discriminant j m k) := by
  refine ⟨fun ⟨r, hr⟩ ↦ (isSquare_discriminant_and_den_dvd_of_rat_root hm hr).1, ?_⟩
  rintro ⟨s, hs⟩
  have hs' : discriminant j m k = s ^ 2 := by rw [hs]; ring
  exact ⟨(-(quadCoeffB j m k : ℚ) + s) / (2 * (m + 1)),
    (quad_rat_eq_zero_iff_of_sq hm hs' _).mpr (Or.inr rfl)⟩

/-- At `j = 0`, `discriminant 0 m k` reduces to `(2k(k + m + 1))^2 - m(m + 1)^2(m + 2) / 3`. -/
theorem discriminant_zero_left (m k : ℤ) :
    discriminant 0 m k = (2 * k * (k + m + 1)) ^ 2 - m * (m + 1) ^ 2 * (m + 2) / 3 := by
  rw [discriminant_def]
  ring

private lemma twelve_dvd_discriminant_subterm_num (m : ℤ) :
    (12 : ℤ) ∣ m * (m + 1) ^ 2 * (m + 2) := by
  obtain ⟨q, hq⟩ := three_dvd_discriminant_subterm m
  have h4 : (4 : ℤ) ∣ m * (m + 1) ^ 2 * (m + 2) := by
    rcases Int.even_or_odd m with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨c * (2 * c + 1) ^ 2 * (c + 1), by ring⟩
    · exact ⟨(2 * c + 1) * (c + 1) ^ 2 * (2 * c + 3), by ring⟩
  rcases h4 with ⟨r, hr⟩
  exact ⟨q - r, by linarith⟩

/-- General upper bound on `k` when `discriminant 0 m k` is a perfect square (`1 ≤ m`, `1 ≤ k`):
`4 * k * (k + m + 1) ≤ m * (m + 1)^2 * (m + 2) / 3 + 1`. -/
theorem four_mul_k_bound_of_isSquare_discriminant_zero {m k : ℤ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hsq : IsSquare (discriminant 0 m k)) :
    4 * k * (k + m + 1) ≤ m * (m + 1) ^ 2 * (m + 2) / 3 + 1 := by
  rcases hsq with ⟨d, hd⟩
  rw [discriminant_zero_left] at hd
  obtain ⟨q, hq⟩ := three_dvd_discriminant_subterm m
  have hdiv : m * (m + 1) ^ 2 * (m + 2) / 3 = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdiv] at hd ⊢
  have hq_pos : 0 < q := by
    have hprod_pos : 0 < m * (m + 1) ^ 2 * (m + 2) := by positivity
    omega
  set A : ℤ := 2 * k * (k + m + 1)
  set s : ℤ := |d|
  have hs_nonneg : 0 ≤ s := abs_nonneg d
  have hs_sq : s ^ 2 = A ^ 2 - q := by rw [sq_abs, sq]; linarith
  have hA_pos : 1 ≤ A := by nlinarith
  have hs_lt_A : s < A := by by_contra! hle; nlinarith
  have hs_le : s ≤ A - 1 := by omega
  nlinarith

/-- Rational form of the upper bound on `k` when `IsSquare (discriminant 0 m k)` (`1 ≤ m`,
`1 ≤ k`): `(k : ℚ) * (k + m + 1) < (m : ℚ) * (m + 1)^2 * (m + 2) / 12 + 1 / 4` (and hence `≤`). -/
theorem k_mul_lt_rat_of_isSquare_discriminant_zero {m k : ℤ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hsq : IsSquare (discriminant 0 m k)) :
    (k : ℚ) * (k + m + 1) < (m : ℚ) * (m + 1) ^ 2 * (m + 2) / 12 + 1 / 4 := by
  have hbound := four_mul_k_bound_of_isSquare_discriminant_zero hm hk hsq
  obtain ⟨t, ht⟩ := twelve_dvd_discriminant_subterm_num m
  have hdiv3 : m * (m + 1) ^ 2 * (m + 2) / 3 = 4 * t := by
    have ht3 : m * (m + 1) ^ 2 * (m + 2) = 3 * (4 * t) := by linarith
    rw [ht3, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdiv3] at hbound
  have h4kt : 4 * (k * (k + m + 1)) ≤ 4 * t + 1 := by linarith
  have hkt : k * (k + m + 1) ≤ t := by omega
  have hktQ : (k : ℚ) * (k + m + 1) ≤ (t : ℚ) := by exact_mod_cast hkt
  have htQ : (m : ℚ) * (m + 1) ^ 2 * (m + 2) / 12 = (t : ℚ) := by
    have hcast : (m : ℚ) * (m + 1) ^ 2 * (m + 2) = 12 * (t : ℚ) := by exact_mod_cast ht
    linarith
  linarith

/-- Explicit discriminant subterms `4, 24, 80, 200, 420, 784` and resulting integer upper bounds
`k ≤ 0, 1, 2, 5, 7, 10` for `m = 1, 2, 3, 4, 5, 6` under `IsSquare (discriminant 0 m k)`. -/
theorem discriminant_zero_small_m_bounds (k : ℤ) (hk : 1 ≤ k) :
    (1 * (1 + 1) ^ 2 * (1 + 2) / 3 = (4 : ℤ) ∧ ¬ IsSquare (discriminant 0 1 k)) ∧
      (2 * (2 + 1) ^ 2 * (2 + 2) / 3 = (24 : ℤ) ∧
        (IsSquare (discriminant 0 2 k) → k = 1)) ∧
      (3 * (3 + 1) ^ 2 * (3 + 2) / 3 = (80 : ℤ) ∧
        (IsSquare (discriminant 0 3 k) → k ≤ 2)) ∧
      (4 * (4 + 1) ^ 2 * (4 + 2) / 3 = (200 : ℤ) ∧
        (IsSquare (discriminant 0 4 k) → k ≤ 5)) ∧
      (5 * (5 + 1) ^ 2 * (5 + 2) / 3 = (420 : ℤ) ∧
        (IsSquare (discriminant 0 5 k) → k ≤ 7)) ∧
      (6 * (6 + 1) ^ 2 * (6 + 2) / 3 = (784 : ℤ) ∧
        (IsSquare (discriminant 0 6 k) → k ≤ 10)) := by
  refine ⟨⟨by norm_num, fun h ↦ ?_⟩, ⟨by norm_num, fun h ↦ ?_⟩, ⟨by norm_num, fun h ↦ ?_⟩,
    ⟨by norm_num, fun h ↦ ?_⟩, ⟨by norm_num, fun h ↦ ?_⟩, ⟨by norm_num, fun h ↦ ?_⟩⟩ <;>
    · have hb := four_mul_k_bound_of_isSquare_discriminant_zero (by norm_num) hk h
      norm_num at hb; nlinarith

private lemma not_isSquare_int_of_neg {z : ℤ} (hz : z < 0) : ¬ IsSquare z := by
  rintro ⟨s, rfl⟩; nlinarith [mul_self_nonneg s]

private lemma not_isSquare_int_of_lt_sq {z : ℤ} (r : ℤ) (hr : 0 ≤ r) (h₁ : r ^ 2 < z)
    (h₂ : z < (r + 1) ^ 2) : ¬ IsSquare z := by
  rintro ⟨s, rfl⟩
  have ha : |s| ^ 2 = s * s := by rw [sq_abs, sq]
  have hgt : r < |s| := by by_contra! hle; nlinarith [abs_nonneg s]
  have hlt : |s| < r + 1 := by by_contra! hle; nlinarith [abs_nonneg s]
  omega

/-- Unconditional non-squareness of `discriminant 0 m k` for all `1 ≤ m < 7` and all `1 ≤ k`. -/
theorem not_isSquare_discriminant_zero_of_lt_seven {m k : ℤ} (hm1 : 1 ≤ m) (hm7 : m < 7)
    (hk : 1 ≤ k) :
    ¬ IsSquare (discriminant 0 m k) := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩⟩ :=
    discriminant_zero_small_m_bounds k hk
  interval_cases m
  · exact h1
  · intro hsq
    have hk1 := h2 hsq; subst hk1
    exact not_isSquare_int_of_lt_sq 6 (by norm_num)
      (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num) hsq
  · intro hsq
    have hkb := h3 hsq; revert hsq
    interval_cases k
    · exact not_isSquare_int_of_lt_sq 4 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 22 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
  · intro hsq
    have hkb := h4 hsq; revert hsq
    interval_cases k
    · exact not_isSquare_int_of_neg (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 24 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 45 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 70 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 98 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
  · intro hsq
    have hkb := h5 hsq; revert hsq
    interval_cases k
    · exact not_isSquare_int_of_neg (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 24 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 49 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 77 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 108 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 142 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 180 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
  · intro hsq
    have hkb := h6 hsq; revert hsq
    interval_cases k
    · exact not_isSquare_int_of_neg (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 22 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 53 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 83 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 116 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 153 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 193 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 238 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 286 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)
    · exact not_isSquare_int_of_lt_sq 338 (by norm_num)
        (by rw [discriminant_zero_left]; norm_num) (by rw [discriminant_zero_left]; norm_num)

/-- For `1 ≤ m < 7` and `1 ≤ k`, the `j = 0` quadratic equation admits no rational roots. -/
theorem not_exists_rat_root_zero_of_lt_seven {m k : ℤ} (hm1 : 1 ≤ m) (hm7 : m < 7)
    (hk : 1 ≤ k) :
    ¬ ∃ r : ℚ, (quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB 0 m k : ℚ) * r + quadCoeffC 0 m k = 0 := by
  rw [exists_rat_root_iff_isSquare_discriminant (by omega)]
  exact not_isSquare_discriminant_zero_of_lt_seven hm1 hm7 hk

/-- For `1 ≤ m < 7` and `1 ≤ k`, `EqualIntervalSumSq 0 m k n` has no integer solutions `n`. -/
theorem not_exists_equalIntervalSumSq_zero_of_lt_seven {m k : ℤ} (hm1 : 1 ≤ m) (hm7 : m < 7)
    (hk : 1 ≤ k) :
    ¬ ∃ n : ℤ, EqualIntervalSumSq 0 m k n := by
  rintro ⟨n, hn⟩
  rw [equalIntervalSumSq_iff_quadratic_rat 0 (by omega) (by omega) n] at hn
  exact not_exists_rat_root_zero_of_lt_seven hm1 hm7 hk ⟨n, hn⟩

/-- Nonnegativity of `discriminant 0 m k` (`0 ≤ m`, `0 ≤ k`) is equivalent to the real lower bound
`((m + 1) / 2) * √(m(m + 2) / 3) ≤ k(k + m + 1)`. -/
theorem discriminant_zero_nonneg_iff_real {m k : ℤ} (hm : 0 ≤ m) (hk : 0 ≤ k) :
    0 ≤ discriminant 0 m k ↔
      ((m : ℝ) + 1) / 2 * Real.sqrt ((m : ℝ) * (m + 2) / 3) ≤ (k : ℝ) * (k + m + 1) := by
  have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcastD : (discriminant 0 m k : ℝ) =
      (2 * (k : ℝ) * ((k : ℝ) + (m : ℝ) + 1)) ^ 2 -
        (m : ℝ) * ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) / 3 := by
    have hQ := congrArg (Rat.cast (K := ℝ)) (cast_discriminant 0 m k)
    push_cast at hQ
    linarith
  have hrad_nonneg : 0 ≤ (m : ℝ) * (m + 2) / 3 := by positivity
  set L : ℝ := ((m : ℝ) + 1) / 2 * Real.sqrt ((m : ℝ) * (m + 2) / 3)
  set R : ℝ := (k : ℝ) * (k + m + 1)
  have hL_nonneg : 0 ≤ L := by positivity
  have hR_nonneg : 0 ≤ R := by positivity
  have hL_sq : 4 * L ^ 2 = (m : ℝ) * ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) / 3 := by
    simp only [L]
    rw [mul_pow, Real.sq_sqrt hrad_nonneg]
    ring
  have hR_sq : 4 * R ^ 2 = (2 * (k : ℝ) * ((k : ℝ) + (m : ℝ) + 1)) ^ 2 := by
    simp only [R]; ring
  have hnonneg : (0 ≤ discriminant 0 m k) ↔ (0 : ℝ) ≤ (discriminant 0 m k : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [hnonneg, hcastD, sub_nonneg, ← hL_sq, ← hR_sq, ← sq_le_sq₀ hL_nonneg hR_nonneg]
  constructor <;> intro h <;> linarith

/-- Concrete check of the real lower bound and the minimal `j = 0, m > 0` integer solutions at
`(m, k) = (7, 2)`: `4 * √21 < 20`, with integer roots `n = 3` and `n = 5`. -/
theorem discriminant_zero_seven_two_check :
    4 * Real.sqrt 21 < 20 ∧ EqualIntervalSumSq 0 7 2 3 ∧ EqualIntervalSumSq 0 7 2 5 := by
  refine ⟨?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ 4 * Real.sqrt 21 := by positivity
    have hsq : (4 * Real.sqrt 21) ^ 2 < (20 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]
      norm_num
    nlinarith
  · rw [equalIntervalSumSq_iff_quadratic_rat 0 (by norm_num) (by norm_num) 3,
      quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]
    norm_num
  · rw [equalIntervalSumSq_iff_quadratic_rat 0 (by norm_num) (by norm_num) 5,
      quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]
    norm_num

/-! ### Sections 8.6 & 8.7: Verification of rational and integer solutions (Tables 4 and 5) -/

private lemma check_quad_row {j m k s : ℤ} {r₁ r₂ : ℚ} (hm : 0 ≤ m)
    (hD : discriminant j m k = s ^ 2)
    (hr₁ : (-(quadCoeffB j m k : ℚ) - s) / (2 * (m + 1)) = r₁)
    (hr₂ : (-(quadCoeffB j m k : ℚ) + s) / (2 * (m + 1)) = r₂) :
    discriminant j m k = s ^ 2 ∧
      ∀ r : ℚ,
        (quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k = 0 ↔
          r = r₁ ∨ r = r₂ :=
  ⟨hD, fun r ↦ by rw [quad_rat_eq_zero_iff_of_sq hm hD r, hr₁, hr₂]⟩

private lemma check_int_sol {j m k n : ℤ} (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hq : (quadCoeffA m : ℚ) * (n : ℚ) ^ 2 + (quadCoeffB j m k : ℚ) * (n : ℚ) +
      quadCoeffC j m k = 0) :
    EqualIntervalSumSq j m k n :=
  (equalIntervalSumSq_iff_quadratic_rat j hm hk n).mpr hq

private lemma check_double_root_row {j m k n₀ : ℤ} (hm : 0 ≤ m) (hk : 0 ≤ k)
    (hD : discriminant j m k = 0)
    (hr : -(quadCoeffB j m k : ℚ) / (2 * (m + 1)) = (n₀ : ℚ)) :
    discriminant j m k = 0 ∧
      (∀ r : ℚ,
        (quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k = 0 ↔
          r = (n₀ : ℚ)) ∧
      (∀ n : ℤ, EqualIntervalSumSq j m k n ↔ n = n₀) := by
  have hD0 : discriminant j m k = (0 : ℤ) ^ 2 := by simpa using hD
  have hrat : ∀ r : ℚ,
      (quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB j m k : ℚ) * r + quadCoeffC j m k = 0 ↔
        r = (n₀ : ℚ) := by
    intro r
    rw [quad_rat_eq_zero_iff_of_sq hm hD0 r]
    push_cast
    rw [sub_zero, add_zero, hr, or_self]
  refine ⟨hD, hrat, fun n ↦ ?_⟩
  rw [equalIntervalSumSq_iff_quadratic_rat j hm hk n, hrat (n : ℚ)]
  exact_mod_cast Iff.rfl

/-- Complete verification of the ten `j = 0` pairs `(m, k)` with `1 ≤ m, k ≤ 100` having square
discriminant (`(7, 2), (8, 8), (17, 7), (24, 10), (25, 13), (25, 25), (53, 39), (55, 17),
(62, 22), (89, 37)`), their exact square discriminants and rational root pairs, and all eleven
integer solutions `(7, 2, 3), (7, 2, 5), (8, 8, 26), (17, 7, 3), (24, 10, 4), (24, 10, 28),
(25, 13, 1), (25, 13, 37), (25, 25, 85), (53, 39, 120), (89, 37, 105)`. -/
theorem table4_rational_and_integer_solutions :
    ((discriminant 0 7 2 = 16 ^ 2 ∧
        ∀ r : ℚ, (quadCoeffA 7 : ℚ) * r ^ 2 + (quadCoeffB 0 7 2 : ℚ) * r + quadCoeffC 0 7 2 = 0 ↔
          r = 3 ∨ r = 5) ∧
      (discriminant 0 8 8 = 268 ^ 2 ∧
        ∀ r : ℚ, (quadCoeffA 8 : ℚ) * r ^ 2 + (quadCoeffB 0 8 8 : ℚ) * r + quadCoeffC 0 8 8 = 0 ↔
          r = -34 / 9 ∨ r = 26) ∧
      (discriminant 0 17 7 = 296 ^ 2 ∧
        ∀ r : ℚ,
          (quadCoeffA 17 : ℚ) * r ^ 2 + (quadCoeffB 0 17 7 : ℚ) * r + quadCoeffC 0 17 7 = 0 ↔
            r = 3 ∨ r = 175 / 9) ∧
      (discriminant 0 24 10 = 600 ^ 2 ∧
        ∀ r : ℚ,
          (quadCoeffA 24 : ℚ) * r ^ 2 + (quadCoeffB 0 24 10 : ℚ) * r + quadCoeffC 0 24 10 = 0 ↔
            r = 4 ∨ r = 28) ∧
      (discriminant 0 25 13 = 936 ^ 2 ∧
        ∀ r : ℚ,
          (quadCoeffA 25 : ℚ) * r ^ 2 + (quadCoeffB 0 25 13 : ℚ) * r + quadCoeffC 0 25 13 = 0 ↔
            r = 1 ∨ r = 37) ∧
      (discriminant 0 25 25 = 2520 ^ 2 ∧
        ∀ r : ℚ,
          (quadCoeffA 25 : ℚ) * r ^ 2 + (quadCoeffB 0 25 25 : ℚ) * r + quadCoeffC 0 25 25 = 0 ↔
            r = -155 / 13 ∨ r = 85) ∧
      (discriminant 0 53 39 = 7056 ^ 2 ∧
        ∀ r : ℚ,
          (quadCoeffA 53 : ℚ) * r ^ 2 + (quadCoeffB 0 53 39 : ℚ) * r + quadCoeffC 0 53 39 = 0 ↔
            r = -32 / 3 ∨ r = 120) ∧
      (discriminant 0 55 17 = 1698 ^ 2 ∧
        ∀ r : ℚ,
          (quadCoeffA 55 : ℚ) * r ^ 2 + (quadCoeffB 0 55 17 : ℚ) * r + quadCoeffC 0 55 17 = 0 ↔
            r = 35 / 2 ∨ r = 1339 / 28) ∧
      (discriminant 0 62 22 = 2956 ^ 2 ∧
        ∀ r : ℚ,
          (quadCoeffA 62 : ℚ) * r ^ 2 + (quadCoeffB 0 62 22 : ℚ) * r + quadCoeffC 0 62 22 = 0 ↔
            r = 137 / 9 ∨ r = 435 / 7) ∧
      (discriminant 0 89 37 = 8152 ^ 2 ∧
        ∀ r : ℚ,
          (quadCoeffA 89 : ℚ) * r ^ 2 + (quadCoeffB 0 89 37 : ℚ) * r + quadCoeffC 0 89 37 = 0 ↔
            r = 649 / 45 ∨ r = 105)) ∧
    (EqualIntervalSumSq 0 7 2 3 ∧
      EqualIntervalSumSq 0 7 2 5 ∧
      EqualIntervalSumSq 0 8 8 26 ∧
      EqualIntervalSumSq 0 17 7 3 ∧
      EqualIntervalSumSq 0 24 10 4 ∧
      EqualIntervalSumSq 0 24 10 28 ∧
      EqualIntervalSumSq 0 25 13 1 ∧
      EqualIntervalSumSq 0 25 13 37 ∧
      EqualIntervalSumSq 0 25 25 85 ∧
      EqualIntervalSumSq 0 53 39 120 ∧
      EqualIntervalSumSq 0 89 37 105) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact check_quad_row (by norm_num) (by rw [discriminant_def]; norm_num)
      (by rw [quadCoeffB_apply]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_quad_row (by norm_num) (by rw [discriminant_def]; norm_num)
      (by rw [quadCoeffB_apply]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_quad_row (by norm_num) (by rw [discriminant_def]; norm_num)
      (by rw [quadCoeffB_apply]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_quad_row (by norm_num) (by rw [discriminant_def]; norm_num)
      (by rw [quadCoeffB_apply]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_quad_row (by norm_num) (by rw [discriminant_def]; norm_num)
      (by rw [quadCoeffB_apply]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_quad_row (by norm_num) (by rw [discriminant_def]; norm_num)
      (by rw [quadCoeffB_apply]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_quad_row (by norm_num) (by rw [discriminant_def]; norm_num)
      (by rw [quadCoeffB_apply]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_quad_row (by norm_num) (by rw [discriminant_def]; norm_num)
      (by rw [quadCoeffB_apply]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_quad_row (by norm_num) (by rw [discriminant_def]; norm_num)
      (by rw [quadCoeffB_apply]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_quad_row (by norm_num) (by rw [discriminant_def]; norm_num)
      (by rw [quadCoeffB_apply]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)

/-- Verification of the three degenerate `D = 0` double-root integer solutions `(j, m, k, n) =
(2, 63, 14, 35), (4, 9, 1, 5), (4, 54, 11, 30)` (proving uniqueness of both the rational and
integer root in each case) together with representative `j ≥ 1` integer-root solutions
`(1, 7, 2, 2), (2, 9, 5, -1), (2, 9, 5, 17), (18, 79, 12, 38), (18, 79, 12, 50)`. -/
theorem table5_degenerate_and_sample_integer_solutions :
    ((discriminant 2 63 14 = 0 ∧
        (∀ r : ℚ,
          (quadCoeffA 63 : ℚ) * r ^ 2 + (quadCoeffB 2 63 14 : ℚ) * r + quadCoeffC 2 63 14 = 0 ↔
            r = 35) ∧
        ∀ n : ℤ, EqualIntervalSumSq 2 63 14 n ↔ n = 35) ∧
      (discriminant 4 9 1 = 0 ∧
        (∀ r : ℚ,
          (quadCoeffA 9 : ℚ) * r ^ 2 + (quadCoeffB 4 9 1 : ℚ) * r + quadCoeffC 4 9 1 = 0 ↔
            r = 5) ∧
        ∀ n : ℤ, EqualIntervalSumSq 4 9 1 n ↔ n = 5) ∧
      (discriminant 4 54 11 = 0 ∧
        (∀ r : ℚ,
          (quadCoeffA 54 : ℚ) * r ^ 2 + (quadCoeffB 4 54 11 : ℚ) * r + quadCoeffC 4 54 11 = 0 ↔
            r = 30) ∧
        ∀ n : ℤ, EqualIntervalSumSq 4 54 11 n ↔ n = 30)) ∧
    (discriminant 1 7 2 = 36 ^ 2 ∧ EqualIntervalSumSq 1 7 2 2 ∧
      discriminant 2 9 5 = 180 ^ 2 ∧ EqualIntervalSumSq 2 9 5 (-1) ∧
      EqualIntervalSumSq 2 9 5 17 ∧
      discriminant 18 79 12 = 960 ^ 2 ∧ EqualIntervalSumSq 18 79 12 38 ∧
      EqualIntervalSumSq 18 79 12 50) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact check_double_root_row (by norm_num) (by norm_num)
      (by rw [discriminant_def]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_double_root_row (by norm_num) (by norm_num)
      (by rw [discriminant_def]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · exact check_double_root_row (by norm_num) (by norm_num)
      (by rw [discriminant_def]; norm_num) (by rw [quadCoeffB_apply]; norm_num)
  · rw [discriminant_def]; norm_num
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · rw [discriminant_def]; norm_num
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · rw [discriminant_def]; norm_num
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)
  · exact check_int_sol (by norm_num) (by norm_num)
      (by rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]; norm_num)

/-! ### Box-exhaustiveness checker (`discriminant` squareness) and Table 4 completeness -/

/-- Nonnegative numerator term `4k(j(k+m+1)(j+2k+m+1) + k(k+m+1)^2)` of `discriminant j m k`
in `ℕ`. -/
def discPosNat (j m k : ℕ) : ℕ :=
  4 * k * (j * (k + m + 1) * (j + 2 * k + m + 1) + k * (k + m + 1) * (k + m + 1))

/-- Subtractive term `m(m + 1)^2(m + 2) / 3` of `discriminant j m k` in `ℕ`. -/
@[expose] def discNegNat (m : ℕ) : ℕ :=
  m * (m + 1) ^ 2 * (m + 2) / 3

/-- Exact integer identity relating `discriminant` on natural arguments to
`(discPosNat j m k : ℤ) - (discNegNat m : ℤ)`. -/
theorem discriminant_natCast (j m k : ℕ) :
    discriminant (j : ℤ) (m : ℤ) (k : ℤ) = (discPosNat j m k : ℤ) - (discNegNat m : ℤ) := by
  rw [discriminant_def, discPosNat, discNegNat, Int.natCast_ediv]
  push_cast
  ring

private def isSqMod16 (d : ℕ) : Bool :=
  let r := d % 16; r == 0 || r == 1 || r == 4 || r == 9

private def isSqMod9 (d : ℕ) : Bool :=
  let r := d % 9; r == 0 || r == 1 || r == 4 || r == 7

private def isSqMod5 (d : ℕ) : Bool :=
  let r := d % 5; r == 0 || r == 1 || r == 4

private def isSqMod7 (d : ℕ) : Bool :=
  let r := d % 7; r == 0 || r == 1 || r == 2 || r == 4

private def isSqMod11 (d : ℕ) : Bool :=
  let r := d % 11; r == 0 || r == 1 || r == 3 || r == 4 || r == 5 || r == 9

private def isSqMod13 (d : ℕ) : Bool :=
  let r := d % 13; r == 0 || r == 1 || r == 3 || r == 4 || r == 9 || r == 10 || r == 12

private def isSqMod17 (d : ℕ) : Bool :=
  let r := d % 17
  r == 0 || r == 1 || r == 2 || r == 4 || r == 8 || r == 9 || r == 13 || r == 15 || r == 16

private lemma modFilter_of_isSquare (p : ℕ) (hp : 0 < p) (ok : ℕ → Bool)
    (hok : ∀ d, ok d = ok (d % p)) (htab : ∀ y : Fin p, ok (y.1 * y.1) = true)
    {d : ℕ} (h : IsSquare d) : ok d = true := by
  rcases h with ⟨x, rfl⟩
  rw [hok (x * x), Nat.mul_mod, ← hok ((x % p) * (x % p))]
  exact htab ⟨x % p, Nat.mod_lt x hp⟩

/-- Fuel-bounded binary search locating `⌊√d⌋` within `[lo, hi)`. -/
@[expose] def bsearchSqrtAux (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ d then bsearchSqrtAux d fuel mid hi
      else bsearchSqrtAux d fuel lo mid

private lemma bsearchSqrtAux_spec (d : ℕ) :
    ∀ fuel lo hi, lo * lo ≤ d → d < hi * hi → hi - lo ≤ 2 ^ fuel →
      let r := bsearchSqrtAux d fuel lo hi
      r * r ≤ d ∧ d < (r + 1) * (r + 1)
  | 0, lo, hi, hlo, hhi, hlen => by
    have hlt : lo < hi := by
      by_contra! hle
      exact absurd (Nat.mul_le_mul hle hle) (not_le.mpr (lt_of_le_of_lt hlo hhi))
    have hpow : 2 ^ 0 = 1 := by norm_num
    have heq : hi = lo + 1 := by omega
    subst heq
    exact ⟨hlo, hhi⟩
  | fuel + 1, lo, hi, hlo, hhi, hlen => by
    have hlt : lo < hi := by
      by_contra! hle
      exact absurd (Nat.mul_le_mul hle hle) (not_le.mpr (lt_of_le_of_lt hlo hhi))
    simp only [bsearchSqrtAux]
    split_ifs with hstop hmid
    · have heq : hi = lo + 1 := by omega
      subst heq
      exact ⟨hlo, hhi⟩
    · refine bsearchSqrtAux_spec d fuel ((lo + hi) / 2) hi hmid hhi ?_
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    · refine bsearchSqrtAux_spec d fuel lo ((lo + hi) / 2) hlo (not_le.mp hmid) ?_
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega

private def isSqNatFast (d : ℕ) : Bool :=
  if 65536 * 65536 ≤ d then false
  else
    let r := bsearchSqrtAux d 16 0 65536
    r * r == d

private lemma isSqNatFast_of_isSquare {d : ℕ} (hd : d < 65536 * 65536) (h : IsSquare d) :
    isSqNatFast d = true := by
  rcases h with ⟨s, rfl⟩
  have hnot : ¬ (65536 * 65536 ≤ s * s) := not_le.mpr hd
  set r := bsearchSqrtAux (s * s) 16 0 65536
  obtain ⟨hr_le, hr_lt⟩ :=
    bsearchSqrtAux_spec (s * s) 16 0 65536 (by norm_num) hd (by norm_num)
  have hrs : r = s := by
    have h1 : r < s + 1 := by
      by_contra! hle
      have := Nat.mul_le_mul hle hle
      nlinarith
    have h2 : s < r + 1 := by
      by_contra! hle
      have := Nat.mul_le_mul hle hle
      nlinarith
    omega
  simp only [isSqNatFast, hnot, ↓reduceIte, beq_iff_eq]
  change r * r = s * s
  rw [hrs]

/-- Fast computable test whether `d < 65536^2` is a perfect square via modular quadratic-residue
filters (`16, 9, 5, 7, 11, 13, 17`) and a `16`-step binary search. -/
@[expose] def isPossibleSqDisc (d : ℕ) : Bool :=
  (let r := d % 16; r == 0 || r == 1 || r == 4 || r == 9) &&
  (let r := d % 9; r == 0 || r == 1 || r == 4 || r == 7) &&
  (let r := d % 5; r == 0 || r == 1 || r == 4) &&
  (let r := d % 7; r == 0 || r == 1 || r == 2 || r == 4) &&
  (let r := d % 11; r == 0 || r == 1 || r == 3 || r == 4 || r == 5 || r == 9) &&
  (let r := d % 13; r == 0 || r == 1 || r == 3 || r == 4 || r == 9 || r == 10 || r == 12) &&
  (let r := d % 17;
    r == 0 || r == 1 || r == 2 || r == 4 || r == 8 || r == 9 || r == 13 || r == 15 || r == 16) &&
  (if 65536 * 65536 ≤ d then false
   else let r := bsearchSqrtAux d 16 0 65536; r * r == d)

private lemma isPossibleSqDisc_of_isSquare {d : ℕ} (hd : d < 65536 * 65536) (h : IsSquare d) :
    isPossibleSqDisc d = true := by
  change (isSqMod16 d && isSqMod9 d && isSqMod5 d && isSqMod7 d &&
    isSqMod11 d && isSqMod13 d && isSqMod17 d && isSqNatFast d) = true
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, isSqNatFast_of_isSquare hd h⟩
  · exact modFilter_of_isSquare 16 (by decide) isSqMod16
      (fun x ↦ by simp only [isSqMod16, Nat.mod_mod]) (by decide) h
  · exact modFilter_of_isSquare 9 (by decide) isSqMod9
      (fun x ↦ by simp only [isSqMod9, Nat.mod_mod]) (by decide) h
  · exact modFilter_of_isSquare 5 (by decide) isSqMod5
      (fun x ↦ by simp only [isSqMod5, Nat.mod_mod]) (by decide) h
  · exact modFilter_of_isSquare 7 (by decide) isSqMod7
      (fun x ↦ by simp only [isSqMod7, Nat.mod_mod]) (by decide) h
  · exact modFilter_of_isSquare 11 (by decide) isSqMod11
      (fun x ↦ by simp only [isSqMod11, Nat.mod_mod]) (by decide) h
  · exact modFilter_of_isSquare 13 (by decide) isSqMod13
      (fun x ↦ by simp only [isSqMod13, Nat.mod_mod]) (by decide) h
  · exact modFilter_of_isSquare 17 (by decide) isSqMod17
      (fun x ↦ by simp only [isSqMod17, Nat.mod_mod]) (by decide) h

/-- Binary-splitting bounded universal quantifier over `[lo, lo + len)` in `ℕ`. -/
@[expose] def allRangeAux (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len == 0 then true else f lo
  | fuel + 1, lo, len =>
    if len == 0 then true
    else if len == 1 then f lo
    else
      let half := len / 2
      allRangeAux f fuel lo half && allRangeAux f fuel (lo + half) (len - half)

/-- Soundness of `allRangeAux`: whenever `len ≤ 2 ^ fuel` and `allRangeAux f fuel lo len = true`,
every `x ∈ [lo, lo + len)` satisfies `f x = true`. -/
theorem allRangeAux_spec (f : ℕ → Bool) :
    ∀ fuel lo len, len ≤ 2 ^ fuel → allRangeAux f fuel lo len = true →
      ∀ x, lo ≤ x → x < lo + len → f x = true
  | 0, lo, len, hlen, hres, x, hxlo, hxhi => by
    have hpow : 2 ^ 0 = 1 := by norm_num
    have hlen1 : len ≤ 1 := hlen.trans hpow.le
    rcases Nat.eq_zero_or_pos len with rfl | hpos
    · omega
    · have h1 : len = 1 := by omega
      subst h1
      have hx : x = lo := by omega
      subst hx
      simpa [allRangeAux] using hres
  | fuel + 1, lo, len, hlen, hres, x, hxlo, hxhi => by
    simp only [allRangeAux] at hres
    split_ifs at hres with h0 h1
    · simp only [beq_iff_eq] at h0; omega
    · simp only [beq_iff_eq] at h1; subst h1
      have hx : x = lo := by omega
      subst hx; exact hres
    · have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      have hne0 : len ≠ 0 := by simpa [beq_iff_eq] using h0
      have hne1 : len ≠ 1 := by simpa [beq_iff_eq] using h1
      rw [Bool.and_eq_true] at hres
      by_cases hlt : x < lo + len / 2
      · exact allRangeAux_spec f fuel lo (len / 2) (by omega) hres.1 x hxlo hlt
      · exact allRangeAux_spec f fuel (lo + len / 2) (len - len / 2) (by omega)
          hres.2 x (by omega) (by omega)

/-- Computable cell check verifying that `(m, k)` either has non-square `discriminant j m k`
or belongs to `expected`. -/
@[expose] def checkDiscBoxCell (expected : List (ℕ × ℕ)) (j m k dm : ℕ) : Bool :=
  let km := k + m + 1
  let dp := 4 * k * (j * km * (j + 2 * k + m + 1) + k * km * km)
  if dp < dm then true
  else if isPossibleSqDisc (dp - dm) then expected.elem (m, k) else true

/-- Computable box check over `1 ≤ m ≤ 100` and `1 ≤ k ≤ 100` for fixed `j`. -/
@[expose] def checkDiscBox (expected : List (ℕ × ℕ)) (j : ℕ) : Bool :=
  allRangeAux (fun m ↦
    let dm := discNegNat m
    allRangeAux (fun k ↦ checkDiscBoxCell expected j m k dm) 7 1 100) 7 1 100

private lemma discPosNat_lt_bound {j m k : ℕ} (hj : j ≤ 18) (hm : m ≤ 100) (hk : k ≤ 100) :
    discPosNat j m k < 65536 * 65536 := by
  rw [discPosNat]
  have h1 : k + m + 1 ≤ 201 := by omega
  have h2 : j + 2 * k + m + 1 ≤ 319 := by omega
  have h3 : j * (k + m + 1) ≤ 18 * 201 := Nat.mul_le_mul hj h1
  have h4 : j * (k + m + 1) * (j + 2 * k + m + 1) ≤ 18 * 201 * 319 :=
    Nat.mul_le_mul h3 h2
  have h5 : k * (k + m + 1) ≤ 100 * 201 := Nat.mul_le_mul hk h1
  have h6 : k * (k + m + 1) * (k + m + 1) ≤ 100 * 201 * 201 := Nat.mul_le_mul h5 h1
  have h7 : 4 * k ≤ 400 := by omega
  calc
    4 * k * (j * (k + m + 1) * (j + 2 * k + m + 1) + k * (k + m + 1) * (k + m + 1))
        ≤ 400 * (18 * 201 * 319 + 100 * 201 * 201) :=
          Nat.mul_le_mul h7 (Nat.add_le_add h4 h6)
    _ < 65536 * 65536 := by norm_num

/-- Soundness of `checkDiscBox`: for `j ≤ 18`, if `checkDiscBox expected j = true`, then every
pair `(m, k)` in `[1, 100]^2` with `IsSquare (discriminant j m k)` belongs to `expected`. -/
theorem checkDiscBox_sound {expected : List (ℕ × ℕ)} {j : ℕ} (hj : j ≤ 18)
    (hcheck : checkDiscBox expected j = true) :
    ∀ m k : ℕ, 1 ≤ m → m ≤ 100 → 1 ≤ k → k ≤ 100 →
      IsSquare (discriminant (j : ℤ) (m : ℤ) (k : ℤ)) → (m, k) ∈ expected := by
  intro m k hm1 hm100 hk1 hk100 hsq
  have hrow := allRangeAux_spec _ 7 1 100 (by decide) hcheck m hm1 (by omega)
  have hcell := allRangeAux_spec _ 7 1 100 (by decide) hrow k hk1 (by omega)
  have hnonneg : 0 ≤ discriminant (j : ℤ) (m : ℤ) (k : ℤ) := by
    rcases hsq with ⟨r, hr⟩
    rw [hr]
    nlinarith [mul_self_nonneg r]
  rw [discriminant_natCast] at hnonneg hsq
  have hle : discNegNat m ≤ discPosNat j m k := by omega
  have hnotlt : ¬ discPosNat j m k < discNegNat m := not_lt.mpr hle
  set d : ℕ := discPosNat j m k - discNegNat m
  have hd_cast : (d : ℤ) = (discPosNat j m k : ℤ) - (discNegNat m : ℤ) := by
    simp only [d]; omega
  rw [← hd_cast, Int.isSquare_natCast_iff] at hsq
  have hd_lt : d < 65536 * 65536 :=
    lt_of_le_of_lt (Nat.sub_le _ _) (discPosNat_lt_bound hj hm100 hk100)
  have hposs : isPossibleSqDisc d = true := isPossibleSqDisc_of_isSquare hd_lt hsq
  have hcell' : expected.elem (m, k) = true := by
    rw [checkDiscBoxCell] at hcell
    change (if discPosNat j m k < discNegNat m then true
      else if isPossibleSqDisc d then expected.elem (m, k) else true) = true at hcell
    simpa [hnotlt, hposs] using hcell
  exact List.elem_iff.mp hcell'

private def table4PairsNat : List (ℕ × ℕ) :=
  [(7, 2), (8, 8), (17, 7), (24, 10), (25, 13), (25, 25), (53, 39), (55, 17), (62, 22), (89, 37)]

/-- All ten `(m, k)` pairs with `1 ≤ m, k ≤ 100` where `discriminant 0 m k` is a square. -/
def table4Pairs : List (ℤ × ℤ) :=
  [(7, 2), (8, 8), (17, 7), (24, 10), (25, 13), (25, 25), (53, 39), (55, 17), (62, 22), (89, 37)]

/-- All twenty rational root triples `(m, k, r)` in Table 4 (`j = 0`, `1 ≤ m, k ≤ 100`). -/
def table4RatSolutions : List (ℤ × ℤ × ℚ) :=
  [(7, 2, 3), (7, 2, 5),
   (8, 8, mkRat (-34) 9), (8, 8, 26),
   (17, 7, 3), (17, 7, mkRat 175 9),
   (24, 10, 4), (24, 10, 28),
   (25, 13, 1), (25, 13, 37),
   (25, 25, mkRat (-155) 13), (25, 25, 85),
   (53, 39, mkRat (-32) 3), (53, 39, 120),
   (55, 17, mkRat 35 2), (55, 17, mkRat 1339 28),
   (62, 22, mkRat 137 9), (62, 22, mkRat 435 7),
   (89, 37, mkRat 649 45), (89, 37, 105)]

/-- All eleven integer-root triples `(m, k, n)` in Table 4 (`j = 0`, `1 ≤ m, k ≤ 100`). -/
def table4IntSolutions : List (ℤ × ℤ × ℤ) :=
  [(7, 2, 3), (7, 2, 5), (8, 8, 26), (17, 7, 3), (24, 10, 4), (24, 10, 28),
   (25, 13, 1), (25, 13, 37), (25, 25, 85), (53, 39, 120), (89, 37, 105)]

/-- Exhaustive classification of all `j = 0` pairs `(m, k)` in `[1, 100]^2` with square
discriminant: `IsSquare (discriminant 0 m k)` holds if and only if `(m, k) ∈ table4Pairs`. -/
theorem table4_box_discriminant_isSquare_iff {m k : ℤ}
    (hm1 : 1 ≤ m) (hm100 : m ≤ 100) (hk1 : 1 ≤ k) (hk100 : k ≤ 100) :
    IsSquare (discriminant 0 m k) ↔ (m, k) ∈ table4Pairs := by
  have hcheck : checkDiscBox table4PairsNat 0 = true := by decide
  constructor
  · intro hsq
    obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    have hmem := checkDiscBox_sound (j := 0) (by omega) hcheck m' k'
      (by omega) (by omega) (by omega) (by omega) (by simpa using hsq)
    simp only [table4PairsNat, table4Pairs, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem ⊢
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro hmem
    obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩, _⟩ := table4_rational_and_integer_solutions
    simp only [table4Pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨16, by rw [r1.1]; ring⟩
    · exact ⟨268, by rw [r2.1]; ring⟩
    · exact ⟨296, by rw [r3.1]; ring⟩
    · exact ⟨600, by rw [r4.1]; ring⟩
    · exact ⟨936, by rw [r5.1]; ring⟩
    · exact ⟨2520, by rw [r6.1]; ring⟩
    · exact ⟨7056, by rw [r7.1]; ring⟩
    · exact ⟨1698, by rw [r8.1]; ring⟩
    · exact ⟨2956, by rw [r9.1]; ring⟩
    · exact ⟨8152, by rw [r10.1]; ring⟩

/-- Complete characterization of all rational quadratic solutions and all integer equal-sum-of-
squares solutions for `j = 0` in the Table 4 box `1 ≤ m ≤ 100`, `1 ≤ k ≤ 100`. -/
theorem table4_box_complete :
    (∀ (m k : ℤ) (r : ℚ), 1 ≤ m → m ≤ 100 → 1 ≤ k → k ≤ 100 →
      ((quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB 0 m k : ℚ) * r + quadCoeffC 0 m k = 0 ↔
        (m, k, r) ∈ table4RatSolutions)) ∧
    (∀ m k n : ℤ, 1 ≤ m → m ≤ 100 → 1 ≤ k → k ≤ 100 →
      (EqualIntervalSumSq 0 m k n ↔ (m, k, n) ∈ table4IntSolutions)) := by
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩,
    ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩⟩ := table4_rational_and_integer_solutions
  have hrat : ∀ (m k : ℤ) (r : ℚ), 1 ≤ m → m ≤ 100 → 1 ≤ k → k ≤ 100 →
      ((quadCoeffA m : ℚ) * r ^ 2 + (quadCoeffB 0 m k : ℚ) * r + quadCoeffC 0 m k = 0 ↔
        (m, k, r) ∈ table4RatSolutions) := by
    intro m k r hm1 hm100 hk1 hk100
    constructor
    · intro hr
      have hsq : IsSquare (discriminant 0 m k) :=
        (exists_rat_root_iff_isSquare_discriminant (by omega : 0 ≤ m)).mp ⟨r, hr⟩
      have hmem := (table4_box_discriminant_isSquare_iff hm1 hm100 hk1 hk100).mp hsq
      simp only [table4Pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      simp only [table4RatSolutions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases (r1.2 r).mp hr with rfl | rfl <;> norm_num
      · rcases (r2.2 r).mp hr with rfl | rfl <;> norm_num
      · rcases (r3.2 r).mp hr with rfl | rfl <;> norm_num
      · rcases (r4.2 r).mp hr with rfl | rfl <;> norm_num
      · rcases (r5.2 r).mp hr with rfl | rfl <;> norm_num
      · rcases (r6.2 r).mp hr with rfl | rfl <;> norm_num
      · rcases (r7.2 r).mp hr with rfl | rfl <;> norm_num
      · rcases (r8.2 r).mp hr with rfl | rfl <;> norm_num
      · rcases (r9.2 r).mp hr with rfl | rfl <;> norm_num
      · rcases (r10.2 r).mp hr with rfl | rfl <;> norm_num
    · intro hmem
      simp only [table4RatSolutions, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩
      · exact (r1.2 _).mpr (Or.inl rfl)
      · exact (r1.2 _).mpr (Or.inr rfl)
      · exact (r2.2 _).mpr (Or.inl (by norm_num))
      · exact (r2.2 _).mpr (Or.inr rfl)
      · exact (r3.2 _).mpr (Or.inl rfl)
      · exact (r3.2 _).mpr (Or.inr (by norm_num))
      · exact (r4.2 _).mpr (Or.inl rfl)
      · exact (r4.2 _).mpr (Or.inr rfl)
      · exact (r5.2 _).mpr (Or.inl rfl)
      · exact (r5.2 _).mpr (Or.inr rfl)
      · exact (r6.2 _).mpr (Or.inl (by norm_num))
      · exact (r6.2 _).mpr (Or.inr rfl)
      · exact (r7.2 _).mpr (Or.inl (by norm_num))
      · exact (r7.2 _).mpr (Or.inr rfl)
      · exact (r8.2 _).mpr (Or.inl (by norm_num))
      · exact (r8.2 _).mpr (Or.inr (by norm_num))
      · exact (r9.2 _).mpr (Or.inl (by norm_num))
      · exact (r9.2 _).mpr (Or.inr (by norm_num))
      · exact (r10.2 _).mpr (Or.inl (by norm_num))
      · exact (r10.2 _).mpr (Or.inr rfl)
  refine ⟨hrat, fun m k n hm1 hm100 hk1 hk100 ↦ ?_⟩
  constructor
  · intro heis
    rw [equalIntervalSumSq_iff_quadratic_rat 0 (by omega) (by omega) n] at heis
    have hmem := (hrat m k (n : ℚ) hm1 hm100 hk1 hk100).mp heis
    have hfilt :
        (table4RatSolutions.filter (fun t ↦ decide (t.2.2.den = 1))).map
          (fun t ↦ (t.1, t.2.1, t.2.2.num)) = table4IntSolutions := by decide
    have hmem_filt :
        (m, k, (n : ℚ)) ∈ table4RatSolutions.filter (fun t ↦ decide (t.2.2.den = 1)) :=
      List.mem_filter.mpr ⟨hmem, decide_eq_true (Rat.den_intCast n)⟩
    have hmem_map := List.mem_map_of_mem (f := fun t ↦ (t.1, t.2.1, t.2.2.num)) hmem_filt
    rw [hfilt, Rat.num_intCast] at hmem_map
    exact hmem_map
  · intro hmem
    simp only [table4IntSolutions, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact i1
    · exact i2
    · exact i3
    · exact i4
    · exact i5
    · exact i6
    · exact i7
    · exact i8
    · exact i9
    · exact i10
    · exact i11

end Papers.arxiv_2508_06598
