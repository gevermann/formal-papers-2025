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

public import Mathlib.Data.List.Pairwise
public import Papers.arxiv_2508_06598.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interval Reduction, Dostor's Identity, and Quadratic Transformations

This module formalizes the interval-reduction classification, Dostor's identity, the algebraic
reduction to a quadratic Diophantine equation in `n`, the `m = 0` root-discriminant-square
equivalences, and the consecutive-product non-squareness results of Vladimir Gurvich and Mariya
Naumova, *On pairs of triangular numbers whose product is a perfect square and pairs of intervals
of successive integers with equal sums of squares* (`arXiv:2508.06598v4`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2508_06598.intervalSumSq_eq_iff_sdiff_sum_eq`,
  `Papers.arxiv_2508_06598.intervalSumSq_eq_of_subset_iff`,
  `Papers.arxiv_2508_06598.intervalSumSq_add_eq_iff`,
  `Papers.arxiv_2508_06598.intervalSumSq_eq_classification`: overlap cancellation, nested-
  interval characterization, equal-length (`m = -1`) symmetry, and full WLOG reduction to
  `EqualIntervalSumSq j m k n` (`0 ≤ j`, `0 ≤ m`, `0 < k`).
- `Papers.arxiv_2508_06598.equalIntervalSumSq_iff_quadratic_rat`,
  `Papers.arxiv_2508_06598.equalIntervalSumSq_iff_quadratic_int`,
  `Papers.arxiv_2508_06598.discriminant_eq_quadCoeff_int`: quadratic transformation and
  discriminant identity over `ℚ` and `ℤ`.
- `Papers.arxiv_2508_06598.equalIntervalSumSq_zero_zero_iff`,
  `Papers.arxiv_2508_06598.dostor_intervalSumSq_eq`,
  `Papers.arxiv_2508_06598.six_mul_dostor_intervalSumSq`: Dostor's (1879) root characterization
  and closed-form consecutive-square identities.
- `Papers.arxiv_2508_06598.mZero_roots_tfae`,
  `Papers.arxiv_2508_06598.mZero_quadratic_eq_zero_iff_of_sq`,
  `Papers.arxiv_2508_06598.isSquarePair_zero_right`,
  `Papers.arxiv_2508_06598.not_isSquarePair_one_right`,
  `Papers.arxiv_2508_06598.not_isSquare_four_consecutive`: `m = 0` root equivalences, explicit
  roots `k(k + j) ± s`, and consecutive-product squareness/non-squareness.

- `Papers.arxiv_2508_06598.overlap_reduction_gap_eq_card`,
  `Papers.arxiv_2508_06598.observation1_overlap_gap_paper_counterexample`,
  `Papers.arxiv_2508_06598.discriminant_zero_middle_paper_counterexample`: repairs and
  counterexamples for Observation 1's overlap parameter (`j = s` rather than `s + 1`) and
  Section 8's `D = Π(k, j)` shorthand.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`): Section 3 Remark
  (lines 692–703), Section 8 intro (line 1796), Section 8.1 `\label{eq1}` and Observation 1
  (lines 1788–1862), Section 8.2 `\label{t-Dos}` and `\label{eq8}` with examples `k = 1..6`
  (lines 1877–1934), Section 8.3 `\label{eq1a}`, `\label{e-disc}` (lines 1936–1990), and Section
  8.4.1 `\label{eq2a-m=0}` and
  `\label{e-roots-m=0}` (lines 1992–2043).

## Source notes

- `main.tex:1796` (Section 8 introduction): writes `D = \Pi(k, j)` for `m = 0` rather than
  `D(j, 0, k) = 4 \Pi(k, j)` (which is stated accurately in Section 8.4.1, lines 1999 and 2025;
  at `(j, k) = (0, 1)`, `D(0, 0, 1) = 16 ≠ 4 = \Pi(1, 0)`, witnessed by
  `discriminant_zero_middle_paper_counterexample`).
- `main.tex:1825–1826` (Section 8.1): Observation 1's proof states that after deleting the overlap
  of two intersecting intervals, `j` equals the intersection cardinality `s` plus `1`. In fact the
  distance between the reduced intervals is `s + 1 = j + 1`, so `j = s`
  (`overlap_reduction_gap_eq_card`, counterexample at `[-5, 5]` and `[5, 7]` in
  `observation1_overlap_gap_paper_counterexample`).
-/

public section

namespace Papers.arxiv_2508_06598

open scoped BigOperators

/-! ### Section 8.1: Interval algebra and WLOG reduction -/

/-- Negating an integer interval reverses its endpoints while preserving the sum of squares. -/
theorem intervalSumSq_neg (a b : ℤ) :
    intervalSumSq (-b) (-a) = intervalSumSq a b := by
  rw [intervalSumSq_def, intervalSumSq_def]
  refine Finset.sum_bij (fun x _ ↦ -x) ?_ ?_ ?_ (fun x _ ↦ by ring)
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro x₁ _ x₂ _ h; omega
  · intro y hy; refine ⟨-y, ?_, by ring⟩; simp only [Finset.mem_Icc] at hy ⊢; omega

/-- Splitting an integer interval `[a, c]` at `b` (`a - 1 ≤ b ≤ c`) adds the sums of squares. -/
theorem intervalSumSq_split {a b c : ℤ} (hab : a - 1 ≤ b) (hbc : b ≤ c) :
    intervalSumSq a b + intervalSumSq (b + 1) c = intervalSumSq a c := by
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega
  have hunion : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [intervalSumSq_def, intervalSumSq_def, intervalSumSq_def, ← Finset.sum_union hdisj, hunion]

private lemma intervalSumSq_insert_right {a b : ℤ} (h : a - 1 ≤ b) :
    intervalSumSq a (b + 1) = intervalSumSq a b + (b + 1) ^ 2 := by
  rw [← intervalSumSq_self (b + 1), intervalSumSq_split h (by omega)]

private lemma intervalSumSq_insert_left {a b : ℤ} (h : a ≤ b + 1) :
    intervalSumSq (a - 1) b = (a - 1) ^ 2 + intervalSumSq a b := by
  have hsplit := intervalSumSq_split (a := a - 1) (b := a - 1) (c := b) (by omega) (by omega)
  rw [intervalSumSq_self] at hsplit
  simpa [sub_add_cancel] using hsplit.symm

/-- Shifting an interval `[a + 1, a + k]` reindexes the sum of squares over `Finset.Icc 1 k`. -/
theorem intervalSumSq_add_one_add (a k : ℤ) :
    intervalSumSq (a + 1) (a + k) = ∑ i ∈ Finset.Icc (1 : ℤ) k, (a + i) ^ 2 := by
  rw [intervalSumSq_def]
  refine Finset.sum_bij (fun x _ ↦ x - a) ?_ ?_ ?_ (fun x _ ↦ by ring)
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro x₁ _ x₂ _ h; omega
  · intro y hy; refine ⟨a + y, ?_, by ring⟩; simp only [Finset.mem_Icc] at hy ⊢; omega

/-- Canceling the overlap `Finset.Icc a₁ b₁ ∩ Finset.Icc a₂ b₂` from both sides preserves equality
of interval sums of squares. -/
theorem intervalSumSq_eq_iff_sdiff_sum_eq (a₁ b₁ a₂ b₂ : ℤ) :
    intervalSumSq a₁ b₁ = intervalSumSq a₂ b₂ ↔
      ∑ x ∈ Finset.Icc a₁ b₁ \ Finset.Icc a₂ b₂, x ^ 2 =
        ∑ x ∈ Finset.Icc a₂ b₂ \ Finset.Icc a₁ b₁, x ^ 2 := by
  let s₁ := Finset.Icc a₁ b₁
  let s₂ := Finset.Icc a₂ b₂
  have h₁ : ∑ x ∈ s₁, x ^ 2 = ∑ x ∈ s₁ \ s₂, x ^ 2 + ∑ x ∈ s₁ ∩ s₂, x ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s₁ s₂), Finset.sdiff_union_inter]
  have h₂ : ∑ x ∈ s₂, x ^ 2 = ∑ x ∈ s₂ \ s₁, x ^ 2 + ∑ x ∈ s₁ ∩ s₂, x ^ 2 := by
    rw [Finset.inter_comm s₁ s₂,
      ← Finset.sum_union (Finset.disjoint_sdiff_inter s₂ s₁), Finset.sdiff_union_inter]
  rw [intervalSumSq_def, intervalSumSq_def, h₁, h₂]
  constructor <;> intro h <;> linarith

/-- If a nonempty integer interval `[a₁, b₁]` is contained in `[a₂, b₂]`, their sums of squares are
equal if and only if the intervals coincide or `[a₂, b₂]` extends `[a₁, b₁]` solely by `{0}`. -/
theorem intervalSumSq_eq_of_subset_iff {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ a₁) (hb₂ : b₁ ≤ b₂) :
    intervalSumSq a₁ b₁ = intervalSumSq a₂ b₂ ↔
      (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₂ = 0 ∧ a₁ = 1 ∧ b₁ = b₂) ∨ (b₁ = -1 ∧ b₂ = 0 ∧ a₁ = a₂) := by
  have hempty : Finset.Icc a₁ b₁ \ Finset.Icc a₂ b₂ = ∅ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [intervalSumSq_eq_iff_sdiff_sum_eq, hempty, Finset.sum_empty, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ sq_nonneg x)]
  simp only [Finset.mem_sdiff, Finset.mem_Icc, sq_eq_zero_iff]
  constructor
  · intro h
    by_cases ha : a₂ < a₁
    · have h0 : a₂ = 0 := h a₂ ⟨⟨le_rfl, by omega⟩, by omega⟩
      have h1 : a₁ - 1 = 0 := h (a₁ - 1) ⟨⟨by omega, by omega⟩, by omega⟩
      have hb : b₁ = b₂ := by
        by_contra hne
        have hb0 : b₂ = 0 := h b₂ ⟨⟨by omega, le_rfl⟩, by omega⟩
        omega
      exact Or.inr (Or.inl ⟨h0, by omega, hb⟩)
    · have ha_eq : a₁ = a₂ := by omega
      by_cases hb : b₁ < b₂
      · have h0 : b₂ = 0 := h b₂ ⟨⟨by omega, le_rfl⟩, by omega⟩
        have hm1 : b₁ + 1 = 0 := h (b₁ + 1) ⟨⟨by omega, by omega⟩, by omega⟩
        exact Or.inr (Or.inr ⟨by omega, h0, ha_eq⟩)
      · exact Or.inl ⟨ha_eq, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) x hx <;> omega

/-- Difference between the sums of squares of two length-`k` intervals `[a + 1, a + k]` and
`[b + 1, b + k]` (`0 ≤ k`). -/
theorem intervalSumSq_add_sub_intervalSumSq_add (a b : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    intervalSumSq (a + 1) (a + k) - intervalSumSq (b + 1) (b + k) =
      k * (a - b) * (a + b + k + 1) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  clear hk
  induction n with
  | zero =>
    push_cast
    rw [add_zero, add_zero, intervalSumSq_of_lt (by omega), intervalSumSq_of_lt (by omega)]; ring
  | succ n ih =>
    push_cast
    have ha : intervalSumSq (a + 1) (a + ((n : ℤ) + 1)) =
        intervalSumSq (a + 1) (a + (n : ℤ)) + (a + (n : ℤ) + 1) ^ 2 := by
      simpa [add_assoc] using
        intervalSumSq_insert_right (a := a + 1) (b := a + (n : ℤ)) (by omega)
    have hb : intervalSumSq (b + 1) (b + ((n : ℤ) + 1)) =
        intervalSumSq (b + 1) (b + (n : ℤ)) + (b + (n : ℤ) + 1) ^ 2 := by
      simpa [add_assoc] using
        intervalSumSq_insert_right (a := b + 1) (b := b + (n : ℤ)) (by omega)
    rw [ha, hb]
    have hstep : (a + (n : ℤ) + 1) ^ 2 - (b + (n : ℤ) + 1) ^ 2 =
        ((n : ℤ) + 1) * (a - b) * (a + b + ((n : ℤ) + 1) + 1) -
          (n : ℤ) * (a - b) * (a + b + (n : ℤ) + 1) := by ring
    linarith

/-- Two intervals `[a + 1, a + k]` and `[b + 1, b + k]` of equal positive length `k` have equal
sums of squares if and only if they are identical (`a = b`) or negations of each other
(`a + b + k + 1 = 0`). -/
theorem intervalSumSq_add_eq_iff (a b : ℤ) {k : ℤ} (hk : 0 < k) :
    intervalSumSq (a + 1) (a + k) = intervalSumSq (b + 1) (b + k) ↔
      a = b ∨ a + b + k + 1 = 0 := by
  have hdiff := intervalSumSq_add_sub_intervalSumSq_add a b hk.le
  have hk_ne : k ≠ 0 := by omega
  constructor
  · intro heq
    rcases mul_eq_zero.mp (by linarith : k * (a - b) * (a + b + k + 1) = 0) with hkab | hsym
    · rcases mul_eq_zero.mp hkab with hk0 | hab
      · exact absurd hk0 hk_ne
      · exact Or.inl (by linarith)
    · exact Or.inr hsym
  · rintro (rfl | hsym)
    · rfl
    · rw [hsym, mul_zero] at hdiff; linarith

/-- In the equal-length case `m = -1` with `0 ≤ j` and `0 < k`, `EqualIntervalSumSq j (-1) k n`
holds if and only if the two intervals `[n + 1, n + k]` and `[n + k + j + 1, n + 2k + j]` are
elementwise negations of each other. -/
theorem equalIntervalSumSq_neg_one_iff {j k : ℤ} (hj : 0 ≤ j) (hk : 0 < k) (n : ℤ) :
    EqualIntervalSumSq j (-1) k n ↔
      n + 1 = -(n + 2 * k + j) ∧ n + k = -(n + k + j + 1) := by
  rw [equalIntervalSumSq_def]
  have hsub : n - (-1) = n + 1 := by ring
  have hr : n + 2 * k + j = (n + k + j) + k := by ring
  rw [hsub, hr, intervalSumSq_add_eq_iff n (n + k + j) hk]; omega

/-- Every solution of `EqualIntervalSumSq j m k n` with `0 ≤ j`, `0 ≤ m`, and `0 < k` yields two
disjoint nonempty integer intervals `[n - m, n + k]` and `[n + k + j + 1, n + 2k + j]` of
cardinalities `k + m + 1` and `k` at distance `j + 1` with equal sums of squares. -/
theorem equalIntervalSumSq_disjoint_intervals {j m k n : ℤ}
    (hj : 0 ≤ j) (hm : 0 ≤ m) (hk : 0 < k) (h : EqualIntervalSumSq j m k n) :
    n - m ≤ n + k ∧
      n + k + j + 1 ≤ n + 2 * k + j ∧
      Disjoint (Finset.Icc (n - m) (n + k)) (Finset.Icc (n + k + j + 1) (n + 2 * k + j)) ∧
      ((Finset.Icc (n - m) (n + k)).card : ℤ) = k + m + 1 ∧
      ((Finset.Icc (n + k + j + 1) (n + 2 * k + j)).card : ℤ) = k ∧
      (n + k + j + 1) - (n + k) = j + 1 ∧
      intervalSumSq (n - m) (n + k) = intervalSumSq (n + k + j + 1) (n + 2 * k + j) := by
  refine ⟨by omega, by omega, ?_, by rw [Int.card_Icc]; omega, by rw [Int.card_Icc]; omega,
    by ring, (equalIntervalSumSq_def j m k n).mp h⟩
  rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega

private lemma sdiff_Icc_of_lt_lt {a₁ b₁ a₂ b₂ : ℤ} (ha₁ : a₁ < a₂) (hb₁ : b₁ < b₂) :
    Finset.Icc a₁ b₁ \ Finset.Icc a₂ b₂ = Finset.Icc a₁ (min b₁ (a₂ - 1)) ∧
      Finset.Icc a₂ b₂ \ Finset.Icc a₁ b₁ = Finset.Icc (max a₂ (b₁ + 1)) b₂ := by
  constructor <;> · ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega

private lemma disjoint_ordered_reduction {u₁ v₁ u₂ v₂ : ℤ}
    (hu₁ : u₁ ≤ v₁) (hgap : v₁ < u₂) (hu₂ : u₂ ≤ v₂)
    (heq : intervalSumSq u₁ v₁ = intervalSumSq u₂ v₂) :
    (∃ u k : ℤ, 0 < u ∧ 0 < k ∧
        Finset.Icc u₁ v₁ = Finset.Icc (-(u + k - 1)) (-u) ∧
        Finset.Icc u₂ v₂ = Finset.Icc u (u + k - 1)) ∨
      (∃ j m k n : ℤ, 0 ≤ j ∧ 0 ≤ m ∧ 0 < k ∧ EqualIntervalSumSq j m k n ∧
        ((Finset.Icc u₁ v₁ = Finset.Icc (n - m) (n + k) ∧
            Finset.Icc u₂ v₂ = Finset.Icc (n + k + j + 1) (n + 2 * k + j)) ∨
          (Finset.Icc u₁ v₁ = Finset.Icc (-(n + 2 * k + j)) (-(n + k + j + 1)) ∧
            Finset.Icc u₂ v₂ = Finset.Icc (-(n + k)) (-(n - m))))) := by
  rcases lt_trichotomy (v₁ - u₁) (v₂ - u₂) with hlt | hlen | hgt
  · right
    refine ⟨u₂ - v₁ - 1, (v₂ - u₂) - (v₁ - u₁) - 1, v₁ - u₁ + 1, -u₂ - (v₁ - u₁ + 1),
      by omega, by omega, by omega, ?_, Or.inr ⟨by congr 1 <;> ring, by congr 1 <;> ring⟩⟩
    rw [equalIntervalSumSq_def]
    have hneg : intervalSumSq (-v₂) (-u₂) = intervalSumSq (-v₁) (-u₁) := by
      rw [intervalSumSq_neg, intervalSumSq_neg, heq]
    convert hneg using 2 <;> ring
  · left
    have hsym_iff := intervalSumSq_add_eq_iff (u₁ - 1) (u₂ - 1) (k := v₁ - u₁ + 1) (by omega)
    have heq' : intervalSumSq (u₁ - 1 + 1) (u₁ - 1 + (v₁ - u₁ + 1)) =
        intervalSumSq (u₂ - 1 + 1) (u₂ - 1 + (v₁ - u₁ + 1)) := by convert heq using 2 <;> omega
    rcases hsym_iff.mp heq' with hab | hsym
    · omega
    · exact ⟨u₂, v₂ - u₂ + 1, by omega, by omega, by congr 1 <;> omega, by congr 1; ring⟩
  · right
    refine ⟨u₂ - v₁ - 1, (v₁ - u₁) - (v₂ - u₂) - 1, v₂ - u₂ + 1, v₁ - (v₂ - u₂ + 1),
      by omega, by omega, by omega, ?_, Or.inl ⟨by congr 1 <;> ring, by congr 1 <;> ring⟩⟩
    rw [equalIntervalSumSq_def]; convert heq using 2 <;> ring

/-- Complete classification of two nonempty integer intervals `[a₁, b₁]` and `[a₂, b₂]` with equal
sums of squares: either (i) they coincide, (ii) one extends the other only by `{0}`, (iii) after
canceling `Icc a₁ b₁ ∩ Icc a₂ b₂` they form two disjoint equal-length intervals negated about `0`,
or (iv) after canceling `Icc a₁ b₁ ∩ Icc a₂ b₂` (and optionally swapping or negating) they are
parameterized by `EqualIntervalSumSq j m k n` with `0 ≤ j`, `0 ≤ m`, and `0 < k`. -/
theorem intervalSumSq_eq_classification {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) :
    intervalSumSq a₁ b₁ = intervalSumSq a₂ b₂ ↔
      (a₁ = a₂ ∧ b₁ = b₂) ∨
      ((a₁ = 0 ∧ a₂ = 1 ∧ b₁ = b₂) ∨ (a₂ = 0 ∧ a₁ = 1 ∧ b₁ = b₂) ∨
        (b₁ = 0 ∧ b₂ = -1 ∧ a₁ = a₂) ∨ (b₂ = 0 ∧ b₁ = -1 ∧ a₁ = a₂)) ∨
      (∃ u k : ℤ, 0 < u ∧ 0 < k ∧
        ((Finset.Icc a₁ b₁ \ Finset.Icc a₂ b₂ = Finset.Icc (-(u + k - 1)) (-u) ∧
            Finset.Icc a₂ b₂ \ Finset.Icc a₁ b₁ = Finset.Icc u (u + k - 1)) ∨
          (Finset.Icc a₂ b₂ \ Finset.Icc a₁ b₁ = Finset.Icc (-(u + k - 1)) (-u) ∧
            Finset.Icc a₁ b₁ \ Finset.Icc a₂ b₂ = Finset.Icc u (u + k - 1)))) ∨
      (∃ j m k n : ℤ, 0 ≤ j ∧ 0 ≤ m ∧ 0 < k ∧ EqualIntervalSumSq j m k n ∧
        ((Finset.Icc a₁ b₁ \ Finset.Icc a₂ b₂ = Finset.Icc (n - m) (n + k) ∧
            Finset.Icc a₂ b₂ \ Finset.Icc a₁ b₁ =
              Finset.Icc (n + k + j + 1) (n + 2 * k + j)) ∨
          (Finset.Icc a₂ b₂ \ Finset.Icc a₁ b₁ = Finset.Icc (n - m) (n + k) ∧
            Finset.Icc a₁ b₁ \ Finset.Icc a₂ b₂ =
              Finset.Icc (n + k + j + 1) (n + 2 * k + j)) ∨
          (Finset.Icc a₁ b₁ \ Finset.Icc a₂ b₂ =
              Finset.Icc (-(n + 2 * k + j)) (-(n + k + j + 1)) ∧
            Finset.Icc a₂ b₂ \ Finset.Icc a₁ b₁ = Finset.Icc (-(n + k)) (-(n - m))) ∨
          (Finset.Icc a₂ b₂ \ Finset.Icc a₁ b₁ =
              Finset.Icc (-(n + 2 * k + j)) (-(n + k + j + 1)) ∧
            Finset.Icc a₁ b₁ \ Finset.Icc a₂ b₂ = Finset.Icc (-(n + k)) (-(n - m))))) := by
  constructor
  · intro heq
    have hord : (a₂ ≤ a₁ ∧ b₁ ≤ b₂) ∨ (a₁ ≤ a₂ ∧ b₂ ≤ b₁) ∨
        (a₁ < a₂ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ b₂ < b₁) := by omega
    rcases hord with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases (intervalSumSq_eq_of_subset_iff ha₁ ha hb).mp heq with
        h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))))
    · rcases (intervalSumSq_eq_of_subset_iff ha₂ ha hb).mp heq.symm with
        ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr (Or.inl (Or.inl ⟨h1, h2, h3.symm⟩))
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3.symm⟩))))
    · obtain ⟨hs₁, hs₂⟩ := sdiff_Icc_of_lt_lt ha hb
      have hred : intervalSumSq a₁ (min b₁ (a₂ - 1)) = intervalSumSq (max a₂ (b₁ + 1)) b₂ := by
        rw [intervalSumSq_def, intervalSumSq_def, ← hs₁, ← hs₂]
        exact (intervalSumSq_eq_iff_sdiff_sum_eq a₁ b₁ a₂ b₂).mp heq
      rcases disjoint_ordered_reduction (by omega) (by omega) (by omega) hred with
        ⟨u, k, hu, hk, h₁, h₂⟩ | ⟨j, m, k, n, hj, hm, hk, heis, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · exact Or.inr (Or.inr (Or.inl ⟨u, k, hu, hk, Or.inl ⟨hs₁.trans h₁, hs₂.trans h₂⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, m, k, n, hj, hm, hk, heis,
          Or.inl ⟨hs₁.trans h₁, hs₂.trans h₂⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, m, k, n, hj, hm, hk, heis,
          Or.inr (Or.inr (Or.inl ⟨hs₁.trans h₁, hs₂.trans h₂⟩))⟩))
    · obtain ⟨hs₂, hs₁⟩ := sdiff_Icc_of_lt_lt ha hb
      have hred : intervalSumSq a₂ (min b₂ (a₁ - 1)) = intervalSumSq (max a₁ (b₂ + 1)) b₁ := by
        rw [intervalSumSq_def, intervalSumSq_def, ← hs₂, ← hs₁]
        exact ((intervalSumSq_eq_iff_sdiff_sum_eq a₁ b₁ a₂ b₂).mp heq).symm
      rcases disjoint_ordered_reduction (by omega) (by omega) (by omega) hred with
        ⟨u, k, hu, hk, h₁, h₂⟩ | ⟨j, m, k, n, hj, hm, hk, heis, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
      · exact Or.inr (Or.inr (Or.inl ⟨u, k, hu, hk, Or.inr ⟨hs₂.trans h₁, hs₁.trans h₂⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, m, k, n, hj, hm, hk, heis,
          Or.inr (Or.inl ⟨hs₂.trans h₁, hs₁.trans h₂⟩)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, m, k, n, hj, hm, hk, heis,
          Or.inr (Or.inr (Or.inr ⟨hs₂.trans h₁, hs₁.trans h₂⟩))⟩))
  · rintro (⟨rfl, rfl⟩ | hzero | ⟨u, k, _, _, hsym⟩ | ⟨j, m, k, n, _, _, _, heis, hcases⟩)
    · rfl
    · rcases hzero with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simpa using intervalSumSq_insert_left (a := 1) (b := b₁) (by omega)
      · simpa using (intervalSumSq_insert_left (a := 1) (b := b₁) (by omega)).symm
      · simpa using intervalSumSq_insert_right (a := a₁) (b := -1) (by omega)
      · simpa using (intervalSumSq_insert_right (a := a₁) (b := -1) (by omega)).symm
    · rw [intervalSumSq_eq_iff_sdiff_sum_eq]
      have hneg := intervalSumSq_neg u (u + k - 1)
      rw [intervalSumSq_def, intervalSumSq_def] at hneg
      rcases hsym with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂, hneg]
    · rw [intervalSumSq_eq_iff_sdiff_sum_eq]
      have heq := (equalIntervalSumSq_def j m k n).mp heis
      have hneg₁ := intervalSumSq_neg (n + k + j + 1) (n + 2 * k + j)
      have hneg₂ := intervalSumSq_neg (n - m) (n + k)
      rw [intervalSumSq_def, intervalSumSq_def] at heq hneg₁ hneg₂
      rcases hcases with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        first | rw [h₁, h₂, heq] | rw [h₁, h₂, hneg₁, hneg₂, heq]

/-- For two overlapping integer intervals `I₁ = Finset.Icc a₁ b₁` and `I₂ = Finset.Icc a₂ b₂`
with `a₁ < a₂ ≤ b₁ < b₂`, deleting `I₁ ∩ I₂` leaves disjoint intervals at distance
`((I₁ ∩ I₂).card : ℤ) + 1`, so any matching `EqualIntervalSumSq j m k n` representation
(`0 ≤ m`, `0 < k`) has `j = (I₁ ∩ I₂).card` rather than `(I₁ ∩ I₂).card + 1`. -/
theorem overlap_reduction_gap_eq_card {a₁ b₁ a₂ b₂ j m k n : ℤ}
    (ha : a₁ < a₂) (hmid : a₂ ≤ b₁) (hb : b₁ < b₂) (hm : 0 ≤ m) (hk : 0 < k)
    (hleft : Finset.Icc a₁ b₁ \ Finset.Icc a₂ b₂ = Finset.Icc (n - m) (n + k))
    (hright : Finset.Icc a₂ b₂ \ Finset.Icc a₁ b₁ =
      Finset.Icc (n + k + j + 1) (n + 2 * k + j)) :
    j = ((Finset.Icc a₁ b₁ ∩ Finset.Icc a₂ b₂).card : ℤ) := by
  obtain ⟨hs₁, hs₂⟩ := sdiff_Icc_of_lt_lt ha hb
  have hs₁' : Finset.Icc a₁ (a₂ - 1) = Finset.Icc (n - m) (n + k) := by
    have hmin : min b₁ (a₂ - 1) = a₂ - 1 := by omega
    simpa [hmin] using hs₁.symm.trans hleft
  have hs₂' : Finset.Icc (b₁ + 1) b₂ = Finset.Icc (n + k + j + 1) (n + 2 * k + j) := by
    have hmax : max a₂ (b₁ + 1) = b₁ + 1 := by omega
    simpa [hmax] using hs₂.symm.trans hright
  have hmem_nk : n + k ∈ Finset.Icc a₁ (a₂ - 1) := by
    rw [hs₁', Finset.mem_Icc]; omega
  have hmem_a2 : a₂ - 1 ∈ Finset.Icc (n - m) (n + k) := by
    rw [← hs₁', Finset.mem_Icc]; omega
  have hnk_eq : n + k = a₂ - 1 := by
    simp only [Finset.mem_Icc] at hmem_nk hmem_a2; omega
  have hmem_b1 : b₁ + 1 ∈ Finset.Icc (n + k + j + 1) (n + 2 * k + j) := by
    rw [← hs₂', Finset.mem_Icc]; omega
  have hmem_nkj : n + k + j + 1 ∈ Finset.Icc (b₁ + 1) b₂ := by
    rw [hs₂', Finset.mem_Icc]; omega
  have hnkj_eq : n + k + j + 1 = b₁ + 1 := by
    simp only [Finset.mem_Icc] at hmem_b1 hmem_nkj; omega
  have hinter : Finset.Icc a₁ b₁ ∩ Finset.Icc a₂ b₂ = Finset.Icc a₂ b₁ := by
    ext x; simp only [Finset.mem_inter, Finset.mem_Icc]; omega
  rw [hinter, Int.card_Icc]
  omega

/-- Counterexample refuting Observation 1's overlap-gap claim (`main.tex:1825–1826`):
`[-5, 5]` and `[5, 7]` have equal sums of squares and overlap `{5}` of cardinality `1`, yet
the reduced intervals `[-5, 4]` and `[6, 7]` satisfy `EqualIntervalSumSq 1 7 2 2` with
`j = 1 ≠ 1 + 1` (whereas `EqualIntervalSumSq 2 7 2 2` fails). -/
theorem observation1_overlap_gap_paper_counterexample :
    intervalSumSq (-5) 5 = intervalSumSq 5 7 ∧
      (Finset.Icc (-5 : ℤ) 5 ∩ Finset.Icc 5 7).card = 1 ∧
      Finset.Icc (-5 : ℤ) 5 \ Finset.Icc 5 7 = Finset.Icc (2 - 7) (2 + 2) ∧
      Finset.Icc 5 7 \ Finset.Icc (-5 : ℤ) 5 = Finset.Icc (2 + 2 + 1 + 1) (2 + 2 * 2 + 1) ∧
      EqualIntervalSumSq 1 7 2 2 ∧
      ¬ EqualIntervalSumSq (1 + 1) 7 2 2 := by
  have h1 : Finset.Icc (-5 : ℤ) 5 ∩ Finset.Icc 5 7 = {5} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]; omega
  have h2 : Finset.Icc (-5 : ℤ) 5 \ Finset.Icc 5 7 = Finset.Icc (2 - 7) (2 + 2) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  have h3 :
      Finset.Icc (5 : ℤ) 7 \ Finset.Icc (-5) 5 = Finset.Icc (2 + 2 + 1 + 1) (2 + 2 * 2 + 1) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  refine ⟨?_, ?_, h2, h3, ?_, ?_⟩
  · simp only [intervalSumSq_def]; decide
  · rw [h1, Finset.card_singleton]
  · simp only [equalIntervalSumSq_def, intervalSumSq_def]; decide
  · simp only [equalIntervalSumSq_def, intervalSumSq_def]; decide

/-! ### Section 8.3: Quadratic transformations (`\label{eq1a}`–`\label{e-disc}`) -/

/-- Faulhaber's formula `6 * (1^2 + ⋯ + t^2) = t(t + 1)(2t + 1)` for integers `0 ≤ t`. -/
theorem six_mul_intervalSumSq_one {t : ℤ} (ht : 0 ≤ t) :
    6 * intervalSumSq 1 t = t * (t + 1) * (2 * t + 1) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ht
  clear ht
  induction m with
  | zero => push_cast; rw [intervalSumSq_of_lt (by omega)]; ring
  | succ m ih => push_cast; rw [intervalSumSq_insert_right (by omega), mul_add, ih]; ring

/-- Rational form `1^2 + ⋯ + t^2 = t(t + 1)(2t + 1) / 6` of Faulhaber's formula for `0 ≤ t`. -/
theorem cast_intervalSumSq_one {t : ℤ} (ht : 0 ≤ t) :
    (intervalSumSq 1 t : ℚ) = (t : ℚ) * (t + 1) * (2 * t + 1) / 6 := by
  have h := congrArg (Int.cast (R := ℚ)) (six_mul_intervalSumSq_one ht)
  push_cast at h; linarith

/-- Rewriting `EqualIntervalSumSq j m k n` as `(n - m)^2 + ⋯ + n^2 =
∑_{i = 1}^k ((n + k + j + i)^2 - (n + i)^2)`. -/
theorem equalIntervalSumSq_iff_sum_sub (j : ℤ) {m k : ℤ} (hm : 0 ≤ m) (hk : 0 ≤ k) (n : ℤ) :
    EqualIntervalSumSq j m k n ↔
      intervalSumSq (n - m) n =
        ∑ i ∈ Finset.Icc (1 : ℤ) k, ((n + k + j + i) ^ 2 - (n + i) ^ 2) := by
  rw [equalIntervalSumSq_def,
    ← intervalSumSq_split (a := n - m) (b := n) (c := n + k) (by omega) (by omega),
    intervalSumSq_add_one_add n k]
  have hr : n + 2 * k + j = (n + k + j) + k := by ring
  rw [hr, intervalSumSq_add_one_add (n + k + j) k, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

/-- Closed-form evaluation of `∑_{i = 1}^k ((n + k + j + i)^2 - (n + i)^2)` as
`k(j + k)(j + 2k + 2n + 1)` for `0 ≤ k`. -/
theorem sum_sq_sub_sq_eq (j : ℤ) {k : ℤ} (hk : 0 ≤ k) (n : ℤ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) k, ((n + k + j + i) ^ 2 - (n + i) ^ 2) =
      k * (j + k) * (j + 2 * k + 2 * n + 1) := by
  rw [Finset.sum_sub_distrib, ← intervalSumSq_add_one_add (n + k + j) k,
    ← intervalSumSq_add_one_add n k,
    intervalSumSq_add_sub_intervalSumSq_add (n + k + j) n hk]
  ring

/-- Additive cubic formula `6 * ((n - m)^2 + ⋯ + n^2) = n(n + 1)(2n + 1) +
(m - n)(m - n + 1)(2(m - n) + 1)` for `0 ≤ m`, valid uniformly across `n < m` and `m ≤ n`. -/
theorem six_mul_intervalSumSq_sub_add {m : ℤ} (hm : 0 ≤ m) (n : ℤ) :
    6 * intervalSumSq (n - m) n =
      n * (n + 1) * (2 * n + 1) + (m - n) * (m - n + 1) * (2 * (m - n) + 1) := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  clear hm
  induction d with
  | zero => push_cast; rw [sub_zero, intervalSumSq_self]; ring
  | succ d ih =>
    push_cast
    have hstep : n - ((d : ℤ) + 1) = (n - (d : ℤ)) - 1 := by ring
    rw [hstep, intervalSumSq_insert_left (by omega), mul_add, ih]; ring

/-- Subtractive cubic formula `6 * ((n - m)^2 + ⋯ + n^2) = n(n + 1)(2n + 1) -
(n - m - 1)(n - m)(2(n - m) - 1)` for `0 ≤ m`, valid uniformly across `m ≤ n` and `n < m`. -/
theorem six_mul_intervalSumSq_sub_sub {m : ℤ} (hm : 0 ≤ m) (n : ℤ) :
    6 * intervalSumSq (n - m) n =
      n * (n + 1) * (2 * n + 1) - (n - m - 1) * (n - m) * (2 * (n - m) - 1) := by
  rw [six_mul_intervalSumSq_sub_add hm n]; ring

/-- Rational additive cubic formula for `(n - m)^2 + ⋯ + n^2` when `0 ≤ m`. -/
theorem cast_intervalSumSq_sub_add {m : ℤ} (hm : 0 ≤ m) (n : ℤ) :
    (intervalSumSq (n - m) n : ℚ) =
      ((n : ℚ) * (n + 1) * (2 * n + 1) +
        (m - n) * (m - n + 1) * (2 * (m - n) + 1)) / 6 := by
  have h := congrArg (Int.cast (R := ℚ)) (six_mul_intervalSumSq_sub_add hm n)
  push_cast at h; linarith

/-- Rational subtractive cubic formula for `(n - m)^2 + ⋯ + n^2` when `0 ≤ m`. -/
theorem cast_intervalSumSq_sub_sub {m : ℤ} (hm : 0 ≤ m) (n : ℤ) :
    (intervalSumSq (n - m) n : ℚ) =
      ((n : ℚ) * (n + 1) * (2 * n + 1) -
        (n - m - 1) * (n - m) * (2 * (n - m) - 1)) / 6 := by
  have h := congrArg (Int.cast (R := ℚ)) (six_mul_intervalSumSq_sub_sub hm n)
  push_cast at h; linarith

/-- Equivalence of `EqualIntervalSumSq j m k n` (`0 ≤ m`, `0 ≤ k`) with the quadratic equation
`a n^2 + b n + c = 0` over `ℚ`. -/
theorem equalIntervalSumSq_iff_quadratic_rat (j : ℤ) {m k : ℤ}
    (hm : 0 ≤ m) (hk : 0 ≤ k) (n : ℤ) :
    EqualIntervalSumSq j m k n ↔
      (quadCoeffA m : ℚ) * (n : ℚ) ^ 2 + (quadCoeffB j m k : ℚ) * (n : ℚ) +
        quadCoeffC j m k = 0 := by
  rw [equalIntervalSumSq_iff_sum_sub j hm hk n, sum_sq_sub_sq_eq j hk n]
  have hcast :
      (intervalSumSq (n - m) n = k * (j + k) * (j + 2 * k + 2 * n + 1)) ↔
        (intervalSumSq (n - m) n : ℚ) =
          (k : ℚ) * (j + k) * (j + 2 * k + 2 * n + 1) := by exact_mod_cast Iff.rfl
  rw [hcast, cast_intervalSumSq_sub_add hm n, quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def]
  push_cast
  constructor <;> intro h <;> linarith

/-- Equivalence of `EqualIntervalSumSq j m k n` (`0 ≤ m`, `0 ≤ k`) with the integer quadratic
equation `quadCoeffA m * n^2 + quadCoeffB j m k * n + quadCoeffCInt j m k = 0`. -/
theorem equalIntervalSumSq_iff_quadratic_int (j : ℤ) {m k : ℤ}
    (hm : 0 ≤ m) (hk : 0 ≤ k) (n : ℤ) :
    EqualIntervalSumSq j m k n ↔
      quadCoeffA m * n ^ 2 + quadCoeffB j m k * n + quadCoeffCInt j m k = 0 := by
  rw [equalIntervalSumSq_iff_quadratic_rat j hm hk n, ← cast_quadCoeffCInt]
  exact_mod_cast Iff.rfl

/-- Rational discriminant identity `b^2 - 4 a c = D(j, m, k)` over `ℚ`. -/
theorem discriminant_eq_quadCoeff_rat (j m k : ℤ) :
    (quadCoeffB j m k : ℚ) ^ 2 - 4 * (quadCoeffA m : ℚ) * quadCoeffC j m k =
      (discriminant j m k : ℚ) := by
  rw [quadCoeffA_apply, quadCoeffB_apply, quadCoeffC_def, cast_discriminant]
  push_cast; ring

/-- Integer discriminant identity `quadCoeffB^2 - 4 * quadCoeffA * quadCoeffCInt = discriminant`. -/
theorem discriminant_eq_quadCoeff_int (j m k : ℤ) :
    quadCoeffB j m k ^ 2 - 4 * quadCoeffA m * quadCoeffCInt j m k = discriminant j m k := by
  have h : ((quadCoeffB j m k ^ 2 - 4 * quadCoeffA m * quadCoeffCInt j m k : ℤ) : ℚ) =
      (discriminant j m k : ℚ) := by
    push_cast; rw [cast_quadCoeffCInt]; exact discriminant_eq_quadCoeff_rat j m k
  exact_mod_cast h

/-! ### Section 8.2: Case `j = m =
  0` and Dostor's (1879) identity -/

/-- For `j = m = 0`, the discriminant `D(0, 0, k)` is the perfect square `(2k(k + 1))^2`. -/
theorem discriminant_zero_zero (k : ℤ) :
    discriminant 0 0 k = (2 * k * (k + 1)) ^ 2 := by
  rw [discriminant_def]; norm_num; ring

/-- For `j = m = 0` and `0 ≤ k`, `EqualIntervalSumSq 0 0 k n` reduces to
`n^2 - 2k^2 n - k^2(2k + 1) = 0`. -/
theorem equalIntervalSumSq_zero_zero_iff_poly {k : ℤ} (hk : 0 ≤ k) (n : ℤ) :
    EqualIntervalSumSq 0 0 k n ↔ n ^ 2 - 2 * k ^ 2 * n - k ^ 2 * (2 * k + 1) = 0 := by
  rw [equalIntervalSumSq_iff_quadratic_rat 0 le_rfl hk n, quadCoeffA_apply, quadCoeffB_apply,
    quadCoeffC_def]
  have hcast :
      (n ^ 2 - 2 * k ^ 2 * n - k ^ 2 * (2 * k + 1) = 0) ↔
        ((n : ℚ) ^ 2 - 2 * (k : ℚ) ^ 2 * (n : ℚ) - (k : ℚ) ^ 2 * (2 * (k : ℚ) + 1) = 0) := by
    exact_mod_cast Iff.rfl
  rw [hcast]; push_cast; constructor <;> intro h <;> linarith

/-- Complete integer root characterization for `j = m = 0` (`0 < k`): `EqualIntervalSumSq 0 0 k n`
holds if and only if `n = k(2k + 1)` or `n = -k`, and these two roots are distinct. -/
theorem equalIntervalSumSq_zero_zero_iff {k : ℤ} (hk : 0 < k) (n : ℤ) :
    (EqualIntervalSumSq 0 0 k n ↔ n = k * (2 * k + 1) ∨ n = -k) ∧
      k * (2 * k + 1) ≠ -k := by
  refine ⟨?_, by nlinarith⟩
  rw [equalIntervalSumSq_zero_zero_iff_poly hk.le n]
  have hfac : n ^ 2 - 2 * k ^ 2 * n - k ^ 2 * (2 * k + 1) =
      (n - k * (2 * k + 1)) * (n + k) := by ring
  rw [hfac, mul_eq_zero]; omega

/-- Dostor's identity for the positive root `n = k(2k + 1)` (`0 < k`): the interval `[k(2k + 1),
2k(k + 1)]` of `k + 1` consecutive squares has the same sum as the adjacent interval
`[2k(k + 1) + 1, k(2k + 3)]` of `k` consecutive squares. -/
theorem dostor_intervalSumSq_eq {k : ℤ} (hk : 0 < k) :
    intervalSumSq (k * (2 * k + 1)) (2 * k * (k + 1)) =
      intervalSumSq (2 * k * (k + 1) + 1) (k * (2 * k + 3)) := by
  have hsol : EqualIntervalSumSq 0 0 k (k * (2 * k + 1)) :=
    ((equalIntervalSumSq_zero_zero_iff hk (k * (2 * k + 1))).1).mpr (Or.inl rfl)
  rw [equalIntervalSumSq_def] at hsol
  convert hsol using 2 <;> ring

/-- Closed-form integer identity `6 * ∑_{x = k(2k+1)}^{2k(k+1)} x^2 =
k(k + 1)(2k + 1)(12k^2 + 12k + 1)` for Dostor's sum of squares (`0 ≤ k`). -/
theorem six_mul_dostor_intervalSumSq {k : ℤ} (hk : 0 ≤ k) :
    6 * intervalSumSq (k * (2 * k + 1)) (2 * k * (k + 1)) =
      k * (k + 1) * (2 * k + 1) * (12 * k ^ 2 + 12 * k + 1) := by
  have hsub : k * (2 * k + 1) = 2 * k * (k + 1) - k := by ring
  rw [hsub, six_mul_intervalSumSq_sub_sub hk (2 * k * (k + 1))]; ring

/-- Rational form of Dostor's identity equating both consecutive-square sums to
`k(k + 1)(2k + 1)(12k^2 + 12k + 1) / 6` for `0 < k`. -/
theorem cast_dostor_intervalSumSq {k : ℤ} (hk : 0 < k) :
    (intervalSumSq (k * (2 * k + 1)) (2 * k * (k + 1)) : ℚ) =
        (intervalSumSq (2 * k * (k + 1) + 1) (k * (2 * k + 3)) : ℚ) ∧
      (intervalSumSq (k * (2 * k + 1)) (2 * k * (k + 1)) : ℚ) =
        (k : ℚ) * (k + 1) * (2 * k + 1) * (12 * k ^ 2 + 12 * k + 1) / 6 := by
  refine ⟨by exact_mod_cast dostor_intervalSumSq_eq hk, ?_⟩
  have h := congrArg (Int.cast (R := ℚ)) (six_mul_dostor_intervalSumSq hk.le)
  push_cast at h; linarith

/-- Second-root identity `n = -k` (`0 ≤ k`) for `j = m = 0`: `(-k)^2 + ⋯ + 0^2 = 1^2 + ⋯ + k^2`
with sixfold value `k(k + 1)(2k + 1)`. -/
theorem dostor_neg_root_intervalSumSq {k : ℤ} (hk : 0 ≤ k) :
    intervalSumSq (-k) 0 = intervalSumSq 1 k ∧
      6 * intervalSumSq (-k) 0 = k * (k + 1) * (2 * k + 1) := by
  have heq : intervalSumSq (-k) 0 = intervalSumSq 1 k := by
    have hsplit := intervalSumSq_insert_right (a := -k) (b := -1) (by omega)
    simpa [intervalSumSq_neg] using hsplit
  exact ⟨heq, by rw [heq, six_mul_intervalSumSq_one hk]⟩

/-- Concrete instances of Dostor's identity for `k = 1, 2, 3, 4, 5, 6`, taking the values
`25, 365, 2030, 7230, 19855, 45955`. -/
theorem dostor_examples_one_to_six :
    (intervalSumSq 3 4 = 25 ∧ intervalSumSq 5 5 = 25) ∧
      (intervalSumSq 10 12 = 365 ∧ intervalSumSq 13 14 = 365) ∧
      (intervalSumSq 21 24 = 2030 ∧ intervalSumSq 25 27 = 2030) ∧
      (intervalSumSq 36 40 = 7230 ∧ intervalSumSq 41 44 = 7230) ∧
      (intervalSumSq 55 60 = 19855 ∧ intervalSumSq 61 65 = 19855) ∧
      (intervalSumSq 78 84 = 45955 ∧ intervalSumSq 85 90 = 45955) := by
  simp only [intervalSumSq_def]
  decide

/-! ### Section 8.4.1 & Section 3: Case `m = 0`, square pairs, and non-squareness -/

/-- When `m = 0`, the discriminant `D(j, 0, k)` equals `4 * Π(k, j)` over `ℤ`. -/
theorem discriminant_zero_middle (j k : ℤ) :
    discriminant j 0 k = 4 * quadraticNumberInt k j := by
  rw [discriminant_def, quadraticNumberInt_def]; norm_num; ring

/-- Counterexample at `(j, k) = (0, 1)` refuting the Section 8 introduction's shorthand
`D = Π(k, j)` for `m = 0` (`main.tex:1796`): `discriminant 0 0 1 = 16`, whereas
`quadraticNumberInt 1 0 = 4` (`16 ≠ 4`). -/
theorem discriminant_zero_middle_paper_counterexample :
    discriminant 0 0 1 = 16 ∧ quadraticNumberInt 1 0 = 4 ∧
      discriminant 0 0 1 ≠ quadraticNumberInt 1 0 := by
  rw [discriminant_zero_middle, quadraticNumberInt_def]
  norm_num

/-- When `m = 0` and `0 ≤ k`, `EqualIntervalSumSq j 0 k n` reduces to the monic quadratic equation
`n^2 - 2k(j + k)n - k(j + k)(j + 2k + 1) = 0`. -/
theorem equalIntervalSumSq_mZero_iff (j : ℤ) {k : ℤ} (hk : 0 ≤ k) (n : ℤ) :
    EqualIntervalSumSq j 0 k n ↔
      n ^ 2 - 2 * k * (j + k) * n - k * (j + k) * (j + 2 * k + 1) = 0 := by
  rw [equalIntervalSumSq_iff_quadratic_rat j le_rfl hk n, quadCoeffA_apply, quadCoeffB_apply,
    quadCoeffC_def]
  have hcast :
      (n ^ 2 - 2 * k * (j + k) * n - k * (j + k) * (j + 2 * k + 1) = 0) ↔
        ((n : ℚ) ^ 2 - 2 * (k : ℚ) * (j + k) * (n : ℚ) -
          (k : ℚ) * (j + k) * (j + 2 * k + 1) = 0) := by exact_mod_cast Iff.rfl
  rw [hcast]; push_cast; constructor <;> intro h <;> linarith

private lemma mZero_complete_square_int (j k n : ℤ) :
    n ^ 2 - 2 * k * (j + k) * n - k * (j + k) * (j + 2 * k + 1) =
      (n - k * (k + j)) ^ 2 - quadraticNumberInt k j := by
  rw [quadraticNumberInt_def]; ring

private lemma mZero_complete_square_rat (k j : ℕ) (x : ℚ) :
    x ^ 2 - 2 * (k : ℚ) * (j + k) * x - (k : ℚ) * (j + k) * (j + 2 * k + 1) =
      (x - (k : ℚ) * (k + j)) ^ 2 - (quadraticNumber k j : ℚ) := by
  rw [quadraticNumber_def]; push_cast; ring

/-- Explicit rational and integer root formula `n = k(k + j) ± s` for the `m = 0` quadratic
equation whenever `quadraticNumber k j = s^2`. -/
theorem mZero_quadratic_eq_zero_iff_of_sq {k j s : ℕ} (hs : quadraticNumber k j = s ^ 2) :
    (∀ x : ℚ,
        x ^ 2 - 2 * (k : ℚ) * (j + k) * x - (k : ℚ) * (j + k) * (j + 2 * k + 1) = 0 ↔
          x = (((k : ℤ) * (k + j) + s : ℤ) : ℚ) ∨
            x = (((k : ℤ) * (k + j) - s : ℤ) : ℚ)) ∧
      (∀ n : ℤ,
        n ^ 2 - 2 * (k : ℤ) * (j + k) * n - (k : ℤ) * (j + k) * (j + 2 * k + 1) = 0 ↔
          n = (k : ℤ) * (k + j) + s ∨ n = (k : ℤ) * (k + j) - s) := by
  have hrat : ∀ x : ℚ,
      x ^ 2 - 2 * (k : ℚ) * (j + k) * x - (k : ℚ) * (j + k) * (j + 2 * k + 1) = 0 ↔
        x = (((k : ℤ) * (k + j) + s : ℤ) : ℚ) ∨
          x = (((k : ℤ) * (k + j) - s : ℤ) : ℚ) := by
    intro x
    rw [mZero_complete_square_rat k j x, hs]; push_cast
    have hfac : (x - (k : ℚ) * (k + j)) ^ 2 - (s : ℚ) ^ 2 =
        (x - ((k : ℚ) * (k + j) + s)) * (x - ((k : ℚ) * (k + j) - s)) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  refine ⟨hrat, fun n ↦ ?_⟩
  have hcast :
      (n ^ 2 - 2 * (k : ℤ) * (j + k) * n - (k : ℤ) * (j + k) * (j + 2 * k + 1) = 0) ↔
        ((n : ℚ) ^ 2 - 2 * (k : ℚ) * (j + k) * (n : ℚ) -
          (k : ℚ) * (j + k) * (j + 2 * k + 1) = 0) := by exact_mod_cast Iff.rfl
  rw [hcast, hrat (n : ℚ)]; exact_mod_cast Iff.rfl

/-- When `quadraticNumber k j = s^2`, the integer solutions of `EqualIntervalSumSq j 0 k n` are
precisely `n = k(k + j) + s` and `n = k(k + j) - s`. -/
theorem equalIntervalSumSq_mZero_iff_of_sq {k j s : ℕ} (hs : quadraticNumber k j = s ^ 2)
    (n : ℤ) :
    EqualIntervalSumSq (j : ℤ) 0 (k : ℤ) n ↔
      n = (k : ℤ) * (k + j) + s ∨ n = (k : ℤ) * (k + j) - s := by
  rw [equalIntervalSumSq_mZero_iff (j : ℤ) (Nat.cast_nonneg k) n,
    (mZero_quadratic_eq_zero_iff_of_sq hs).2 n]

/-- Equivalence between `IsSquare (discriminant j 0 k)` and `IsSquarePair k j` for `k j : ℕ`. -/
theorem isSquare_discriminant_mZero_iff_isSquarePair (k j : ℕ) :
    IsSquare (discriminant (j : ℤ) 0 (k : ℤ)) ↔ IsSquarePair k j := by
  rw [discriminant_zero_middle, quadraticNumberInt_natCast, isSquarePair_iff,
    ← Int.isSquare_natCast_iff]
  constructor
  · rintro ⟨d, hd⟩
    rcases Int.even_or_odd d with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q, by linarith⟩
    · have hodd : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by ring
      rw [hodd] at hd; omega
  · rintro ⟨s, hs⟩; exact ⟨2 * s, by rw [hs]; ring⟩

/-- Equivalence between existence of an integer root of the `m = 0` quadratic equation and
`IsSquarePair k j`. -/
theorem exists_int_root_mZero_iff_isSquarePair (k j : ℕ) :
    (∃ n : ℤ,
        n ^ 2 - 2 * (k : ℤ) * (j + k) * n - (k : ℤ) * (j + k) * (j + 2 * k + 1) = 0) ↔
      IsSquarePair k j := by
  rw [isSquarePair_iff, ← Int.isSquare_natCast_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [mZero_complete_square_int, quadraticNumberInt_natCast, sub_eq_zero] at hn
    exact ⟨n - (k : ℤ) * (k + j), by linarith [sq (n - (k : ℤ) * (k + j))]⟩
  · rw [Int.isSquare_natCast_iff]
    rintro ⟨s, hs⟩
    have hs' : quadraticNumber k j = s ^ 2 := by rw [hs]; ring
    exact ⟨(k : ℤ) * (k + j) + s, ((mZero_quadratic_eq_zero_iff_of_sq hs').2 _).mpr (Or.inl rfl)⟩

/-- Equivalence between solvability of `EqualIntervalSumSq j 0 k n` in integers `n` and
`IsSquarePair k j` for `k j : ℕ`. -/
theorem exists_equalIntervalSumSq_mZero_iff_isSquarePair (k j : ℕ) :
    (∃ n : ℤ, EqualIntervalSumSq (j : ℤ) 0 (k : ℤ) n) ↔ IsSquarePair k j := by
  simp_rw [equalIntervalSumSq_mZero_iff (j : ℤ) (Nat.cast_nonneg k)]
  exact exists_int_root_mZero_iff_isSquarePair k j

/-- Four-way equivalence for the `m = 0` quadratic equation: (i) existence of one integer root,
(ii) both rational roots being integers, (iii) squareness of `discriminant j 0 k`, and
(iv) `IsSquarePair k j`. -/
theorem mZero_roots_tfae (k j : ℕ) :
    List.TFAE
      [∃ n : ℤ,
          n ^ 2 - 2 * (k : ℤ) * (j + k) * n - (k : ℤ) * (j + k) * (j + 2 * k + 1) = 0,
       ∃ n₁ n₂ : ℤ, ∀ x : ℚ,
          x ^ 2 - 2 * (k : ℚ) * (j + k) * x - (k : ℚ) * (j + k) * (j + 2 * k + 1) = 0 ↔
            x = n₁ ∨ x = n₂,
       IsSquare (discriminant (j : ℤ) 0 (k : ℤ)),
       IsSquarePair k j] := by
  have h₂₄ :
      (∃ n₁ n₂ : ℤ, ∀ x : ℚ,
          x ^ 2 - 2 * (k : ℚ) * (j + k) * x - (k : ℚ) * (j + k) * (j + 2 * k + 1) = 0 ↔
            x = n₁ ∨ x = n₂) ↔ IsSquarePair k j := by
    constructor
    · rintro ⟨n₁, _, hroots⟩
      have hn₁Q : (n₁ : ℚ) ^ 2 - 2 * (k : ℚ) * (j + k) * (n₁ : ℚ) -
          (k : ℚ) * (j + k) * (j + 2 * k + 1) = 0 := (hroots n₁).mpr (Or.inl rfl)
      have hn₁Z : n₁ ^ 2 - 2 * (k : ℤ) * (j + k) * n₁ -
          (k : ℤ) * (j + k) * (j + 2 * k + 1) = 0 := by exact_mod_cast hn₁Q
      exact (exists_int_root_mZero_iff_isSquarePair k j).mp ⟨n₁, hn₁Z⟩
    · rw [isSquarePair_iff]
      rintro ⟨s, hs⟩
      have hs' : quadraticNumber k j = s ^ 2 := by rw [hs]; ring
      exact ⟨(k : ℤ) * (k + j) + s, (k : ℤ) * (k + j) - s,
        (mZero_quadratic_eq_zero_iff_of_sq hs').1⟩
  have h₁₄ := exists_int_root_mZero_iff_isSquarePair k j
  have h₃₄ := isSquare_discriminant_mZero_iff_isSquarePair k j
  rw [List.tfae_cons_cons, List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨h₁₄.trans h₂₄.symm, h₂₄.trans h₃₄.symm, h₃₄, List.tfae_singleton _⟩

private lemma not_isSquare_of_lt_sq {n m : ℕ} (h₁ : m * m < n)
    (h₂ : n < (m + 1) * (m + 1)) : ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have hmr : m < r := by
    by_contra! hle; exact absurd (Nat.mul_le_mul hle hle) (not_le.mpr h₁)
  have hrm : r < m + 1 := by
    by_contra! hle; exact absurd (Nat.mul_le_mul hle hle) (not_le.mpr h₂)
  omega

/-- Every pair `(a, 0)` is a square pair since `Π(a, 0) = (a(a + 1))^2`. -/
theorem isSquarePair_zero_right (a : ℕ) : IsSquarePair a 0 := by
  rw [isSquarePair_iff, quadraticNumber_zero_right]
  exact ⟨a * (a + 1), by ring⟩

/-- For every `1 ≤ a`, `(a, 1)` is never a square pair: `a(a + 1)(a + 1)(a + 2) =
((a + 1)^2 - 1)(a + 1)^2` is never a perfect square. -/
theorem not_isSquarePair_one_right {a : ℕ} (ha : 1 ≤ a) : ¬ IsSquarePair a 1 := by
  rw [isSquarePair_iff, quadraticNumber_def]
  refine not_isSquare_of_lt_sq (m := a ^ 2 + 2 * a) ?_ ?_
  · have h : a * (a + 1) * (a + 1) * (a + 1 + 1) =
        (a ^ 2 + 2 * a) * (a ^ 2 + 2 * a) + a ^ 2 + 2 * a := by ring
    rw [h]; nlinarith
  · have h : (a ^ 2 + 2 * a + 1) * (a ^ 2 + 2 * a + 1) =
        a * (a + 1) * (a + 1) * (a + 1 + 1) + a ^ 2 + 2 * a + 1 := by ring
    rw [h]; nlinarith

/-- The product `a(a + 1)(a + 2)(a + 3) = (a^2 + 3a + 1)^2 - 1` of four consecutive positive
integers (`1 ≤ a`) is never a perfect square (equivalently, `¬ IsSquarePair a 2`). -/
theorem not_isSquare_four_consecutive {a : ℕ} (ha : 1 ≤ a) :
    ¬ IsSquare (a * (a + 1) * (a + 2) * (a + 3)) ∧ ¬ IsSquarePair a 2 := by
  have hns : ¬ IsSquare (a * (a + 1) * (a + 2) * (a + 3)) := by
    refine not_isSquare_of_lt_sq (m := a ^ 2 + 3 * a) ?_ ?_
    · have h : a * (a + 1) * (a + 2) * (a + 3) =
          (a ^ 2 + 3 * a) * (a ^ 2 + 3 * a) + 2 * a ^ 2 + 6 * a := by ring
      rw [h]; nlinarith
    · have h : (a ^ 2 + 3 * a + 1) * (a ^ 2 + 3 * a + 1) =
          a * (a + 1) * (a + 2) * (a + 3) + 1 := by ring
      rw [h]; omega
  refine ⟨hns, ?_⟩
  rw [isSquarePair_iff, quadraticNumber_def]
  exact hns

/-- Polynomial factorizations underlying the non-squareness of `a(a + 1)^2(a + 2)` and
`a(a + 1)(a + 2)(a + 3)` over `ℤ`. -/
theorem consecutive_product_identities (a : ℤ) :
    a * (a + 1) * (a + 1) * (a + 2) = ((a + 1) ^ 2 - 1) * (a + 1) ^ 2 ∧
      a * (a + 1) * (a + 2) * (a + 3) = (a ^ 2 + 3 * a + 1) ^ 2 - 1 := by
  constructor <;> ring

end Papers.arxiv_2508_06598
