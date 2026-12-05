module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, Andrew Summers, "On the
   Number of Disconnected Character Degree Graphs Satisfying Pálfy's Inequality",
   arXiv:2504.01158, https://arxiv.org/abs/2504.01158. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01158.ComponentCounting

/-!
# Explicit Calculations (Tables 1 and 2) and Source Discrepancy Counterexamples

This module formalizes all numerical evaluations and interval classifications from Section 3 of
Lewis and Summers (`arXiv:2504.01158`), together with compiling counterexamples
for the sign typos in `MainPaper.tex` L79 (`Lemma 2`) and L93 (`Main Result` proof).

## Main declarations

* `Papers.arxiv_2504_01158.table1_palfyComponentCount_values`: exact verification of all twelve
  values `c(n)` in Table 1 (`n = 10, 100, ..., 10^30`).
* `Papers.arxiv_2504_01158.calculations_order_ten_pow_30`: comparison of Lemma 1
  (`5 * 10^29` total pairs) against `c(10^30) = 99 < 100` (`MainPaper.tex` L142).
* `Papers.arxiv_2504_01158.table2_order_intervals`: exact verification of all ten order
  intervals in Table 2 (`\alpha = 1, ..., 10`).
* `Papers.arxiv_2504_01158.calculations_orders_36_to_68` and
  `Papers.arxiv_2504_01158.calculations_more_than_ten_iff`: concluding remarks of Section 3
  (`MainPaper.tex` L167).
* `Papers.arxiv_2504_01158.palfyComponentCountLiteral`: literal `+ 1` displayed formula from
  `MainPaper.tex` L79.
* `Papers.arxiv_2504_01158.erratum_lemma2_counterexample_n_two`,
  `Papers.arxiv_2504_01158.erratum_lemma2_counterexample_n_five`, and
  `Papers.arxiv_2504_01158.erratum_mainResult_proof_minimal_n_counterexample`: genuine
  counterexamples witnessing the `+ 1` typos at `MainPaper.tex` L79 and L93.

## Source correspondence

* `MainPaper.tex`, Section 3 (, L108-L168):
  - Table 1 (L113-L140): `table1_palfyComponentCount_values`.
  - L142: `calculations_order_ten_pow_30`.
  - Table 2 (L148-L165): `table2_order_intervals`.
  - L167: `calculations_orders_36_to_68`, `calculations_more_than_ten_iff`.

## Formalization Notes

* `MainPaper.tex` L79 (`Lemma 2` display): writes `2^\alpha + \alpha + 1` instead of
  `2^\alpha + \alpha - 1`. At `n = 2`, the literal set is empty while `1` pair `(1, 1)` satisfies
  Pálfy's inequality (`erratum_lemma2_counterexample_n_two`); at `n = 5`, the literal set is
  nonempty with maximum `1` while `2` pairs `(1, 4)` and `(2, 3)` satisfy Pálfy's inequality
  (`erratum_lemma2_counterexample_n_five`).
* `MainPaper.tex` L93 (`Main Result` proof): writes `n = 2^\alpha + \alpha + 1` for the minimal
  `n` satisfying `c(n) = \alpha`, whereas at `\alpha = 1` the minimal order is `n = 2 < 4`
  (`erratum_mainResult_proof_minimal_n_counterexample`).
-/

public section

namespace Papers.arxiv_2504_01158

section TableOne

private lemma palfyCount_eq_of_bounds {n α : ℕ} (hα : 1 ≤ α)
    (hlo : 2 ^ α + α - 1 ≤ n) (hhi : n < 2 ^ (α + 1) + (α + 1) - 1) :
    palfyComponentCount n = α :=
  (palfyComponentCount_eq_iff hα).mpr ⟨hlo, hhi⟩

/-- Exact values of `palfyComponentCount n` for `n = 10, 100, 10^3, 10^4, 10^5, 10^6, 10^9,
10^{10}, 10^{15}, 10^{20}, 10^{25}, 10^{30}`. -/
theorem table1_palfyComponentCount_values :
    palfyComponentCount 10 = 3 ∧
      palfyComponentCount 100 = 6 ∧
      palfyComponentCount 1000 = 9 ∧
      palfyComponentCount 10000 = 13 ∧
      palfyComponentCount 100000 = 16 ∧
      palfyComponentCount (10 ^ 6) = 19 ∧
      palfyComponentCount (10 ^ 9) = 29 ∧
      palfyComponentCount (10 ^ 10) = 33 ∧
      palfyComponentCount (10 ^ 15) = 49 ∧
      palfyComponentCount (10 ^ 20) = 66 ∧
      palfyComponentCount (10 ^ 25) = 83 ∧
      palfyComponentCount (10 ^ 30) = 99 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · exact palfyCount_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)

/-- Comparison at order `10^{30}`: there are `5 * 10^{29}` unrestricted two-component size
pairs, whereas exactly `99 < 100` pairs satisfy Pálfy's inequality. -/
theorem calculations_order_ten_pow_30 :
    (twoComponentSizePairs (10 ^ 30)).card = 5 * 10 ^ 29 ∧
      (realizedTwoComponentSizePairs (10 ^ 30)).ncard = 5 * 10 ^ 29 ∧
      (palfyComponentSizePairs (10 ^ 30)).card = 99 ∧
      (realizedPalfyComponentSizePairs (10 ^ 30)).ncard = 99 ∧
      (realizedPalfyComponentSizePairs (10 ^ 30)).ncard < 100 := by
  have hlemma1 : (twoComponentSizePairs (10 ^ 30)).card = 5 * 10 ^ 29 := by
    rw [card_twoComponentSizePairs]
    norm_num
  have hreal1 : (realizedTwoComponentSizePairs (10 ^ 30)).ncard = 5 * 10 ^ 29 := by
    rw [ncard_realizedTwoComponentSizePairs]
    norm_num
  have hc : palfyComponentCount (10 ^ 30) = 99 :=
    table1_palfyComponentCount_values.2.2.2.2.2.2.2.2.2.2.2
  have hlemma2 : (palfyComponentSizePairs (10 ^ 30)).card = 99 := by
    rw [card_palfyComponentSizePairs, hc]
  have hreal2 : (realizedPalfyComponentSizePairs (10 ^ 30)).ncard = 99 := by
    rw [ncard_realizedPalfyComponentSizePairs, hc]
  exact ⟨hlemma1, hreal1, hlemma2, hreal2, by omega⟩

end TableOne

section TableTwo

private lemma table2_row_iff {n α lo hi : ℕ} (hα : 1 ≤ α)
    (hlo : 2 ^ α + α - 1 = lo) (hhi : 2 ^ (α + 1) + (α + 1) - 1 = hi + 1) :
    2 ≤ n ∧ palfyComponentCount n = α ↔ n ∈ Set.Icc lo hi := by
  have hset := congrArg (n ∈ ·) (setOf_palfyComponentCount_eq_Ico hα)
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Icc] at hset ⊢
  rw [hset, hlo, hhi]
  omega

/-- Exact intervals of graph orders `n ≥ 2` having `palfyComponentCount n = α` for
`α = 1, ..., 10`. -/
theorem table2_order_intervals (n : ℕ) :
    (2 ≤ n ∧ palfyComponentCount n = 1 ↔ n ∈ Set.Icc 2 4) ∧
      (2 ≤ n ∧ palfyComponentCount n = 2 ↔ n ∈ Set.Icc 5 9) ∧
      (2 ≤ n ∧ palfyComponentCount n = 3 ↔ n ∈ Set.Icc 10 18) ∧
      (2 ≤ n ∧ palfyComponentCount n = 4 ↔ n ∈ Set.Icc 19 35) ∧
      (2 ≤ n ∧ palfyComponentCount n = 5 ↔ n ∈ Set.Icc 36 68) ∧
      (2 ≤ n ∧ palfyComponentCount n = 6 ↔ n ∈ Set.Icc 69 133) ∧
      (2 ≤ n ∧ palfyComponentCount n = 7 ↔ n ∈ Set.Icc 134 262) ∧
      (2 ≤ n ∧ palfyComponentCount n = 8 ↔ n ∈ Set.Icc 263 519) ∧
      (2 ≤ n ∧ palfyComponentCount n = 9 ↔ n ∈ Set.Icc 520 1032) ∧
      (2 ≤ n ∧ palfyComponentCount n = 10 ↔ n ∈ Set.Icc 1033 2057) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact table2_row_iff (by norm_num) (by norm_num) (by norm_num)
  · exact table2_row_iff (by norm_num) (by norm_num) (by norm_num)
  · exact table2_row_iff (by norm_num) (by norm_num) (by norm_num)
  · exact table2_row_iff (by norm_num) (by norm_num) (by norm_num)
  · exact table2_row_iff (by norm_num) (by norm_num) (by norm_num)
  · exact table2_row_iff (by norm_num) (by norm_num) (by norm_num)
  · exact table2_row_iff (by norm_num) (by norm_num) (by norm_num)
  · exact table2_row_iff (by norm_num) (by norm_num) (by norm_num)
  · exact table2_row_iff (by norm_num) (by norm_num) (by norm_num)
  · exact table2_row_iff (by norm_num) (by norm_num) (by norm_num)

/-- For every graph order `36 ≤ n ≤ 68`, there are exactly `5` disconnected component-size
possibilities satisfying Pálfy's inequality. -/
theorem calculations_orders_36_to_68 (n : ℕ) (hlo : 36 ≤ n) (hhi : n ≤ 68) :
    (realizedPalfyComponentSizePairs n).ncard = 5 := by
  have hc := ((table2_order_intervals n).2.2.2.2.1).mpr ⟨hlo, hhi⟩
  rw [ncard_realizedPalfyComponentSizePairs n, hc.2]

/-- More than `10` disconnected component-size possibilities satisfying Pálfy's inequality occur
if and only if the graph has at least `2058` vertices. -/
theorem calculations_more_than_ten_iff (n : ℕ) :
    10 < (realizedPalfyComponentSizePairs n).ncard ↔ 2058 ≤ n := by
  rw [ncard_realizedPalfyComponentSizePairs n]
  change 11 ≤ palfyComponentCount n ↔ 2058 ≤ n
  rw [le_palfyComponentCount_iff (by norm_num)]
  norm_num

end TableTwo

section ErrataCounterexamples

/-- Variant counting formula `\sup \{\alpha \in \mathbb{Z}^+ : n \ge 2^\alpha + \alpha + 1\}`
with `+ 1` in place of `- 1`. -/
noncomputable def palfyComponentCountLiteral (n : ℕ) : ℕ :=
  sSup {α : ℕ | 1 ≤ α ∧ 2 ^ α + α + 1 ≤ n}

/-- Definitional expansion of `palfyComponentCountLiteral`. -/
theorem palfyComponentCountLiteral_def (n : ℕ) :
    palfyComponentCountLiteral n = sSup {α : ℕ | 1 ≤ α ∧ 2 ^ α + α + 1 ≤ n} :=
  (rfl)

/-- Counterexample at `n = 2` to the `+ 1` threshold formula: the set
`\{\alpha \in \mathbb{Z}^+ : 2 \ge 2^\alpha + \alpha + 1\}` is empty (`sSup = 0`), whereas `1`
valid component-size pair `(1, 1)` satisfies Pálfy's inequality (`1 \ne 0`). -/
theorem erratum_lemma2_counterexample_n_two :
    2 ≤ 2 ∧
      {α : ℕ | 1 ≤ α ∧ 2 ^ α + α + 1 ≤ 2} = ∅ ∧
      (palfyComponentSizePairs 2).card = 1 ∧
      (realizedPalfyComponentSizePairs 2).ncard = 1 ∧
      palfyComponentCountLiteral 2 = 0 ∧
      palfyComponentCountLiteral 2 ≠ (realizedPalfyComponentSizePairs 2).ncard := by
  have hempty : {α : ℕ | 1 ≤ α ∧ 2 ^ α + α + 1 ≤ 2} = ∅ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hα hle
    have : 2 ≤ 2 ^ α := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) hα
    omega
  have hlit : palfyComponentCountLiteral 2 = 0 := by
    rw [palfyComponentCountLiteral_def, hempty, csSup_empty, Nat.bot_eq_zero]
  have hc : palfyComponentCount 2 = 1 := ((table2_order_intervals 2).1.mpr (by norm_num)).2
  have hcards : (palfyComponentSizePairs 2).card = 1 := by
    rw [card_palfyComponentSizePairs 2, hc]
  have hreal : (realizedPalfyComponentSizePairs 2).ncard = 1 := by
    rw [ncard_realizedPalfyComponentSizePairs 2, hc]
  exact ⟨le_rfl, hempty, hcards, hreal, hlit, by omega⟩

/-- Counterexample at `n = 5` to the `+ 1` threshold formula: even though
`\{\alpha \in \mathbb{Z}^+ : 5 \ge 2^\alpha + \alpha + 1\} = \{1\}` is nonempty with maximum `1`,
there are `2` valid component-size pairs `(1, 4)` and `(2, 3)` (`1 \ne 2`). -/
theorem erratum_lemma2_counterexample_n_five :
    2 ≤ 5 ∧
      {α : ℕ | 1 ≤ α ∧ 2 ^ α + α + 1 ≤ 5} = {1} ∧
      (palfyComponentSizePairs 5).card = 2 ∧
      (realizedPalfyComponentSizePairs 5).ncard = 2 ∧
      palfyComponentCountLiteral 5 = 1 ∧
      palfyComponentCountLiteral 5 ≠ (realizedPalfyComponentSizePairs 5).ncard := by
  have hset : {α : ℕ | 1 ≤ α ∧ 2 ^ α + α + 1 ≤ 5} = {1} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hα, hle⟩
      by_contra hne
      have hge : 2 ≤ α := by omega
      have hpow : 4 ≤ 2 ^ α := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) hge
      omega
    · rintro rfl
      norm_num
  have hlit : palfyComponentCountLiteral 5 = 1 := by
    rw [palfyComponentCountLiteral_def, hset, csSup_singleton]
  have hc : palfyComponentCount 5 = 2 := ((table2_order_intervals 5).2.1.mpr (by norm_num)).2
  have hcards : (palfyComponentSizePairs 5).card = 2 := by
    rw [card_palfyComponentSizePairs 5, hc]
  have hreal : (realizedPalfyComponentSizePairs 5).ncard = 2 := by
    rw [ncard_realizedPalfyComponentSizePairs 5, hc]
  exact ⟨by norm_num, hset, hcards, hreal, hlit, by omega⟩

/-- Counterexample at `\alpha = 1` to the minimal-order formula `2^\alpha + \alpha + 1`:
`palfyComponentCount 2 = 1` already holds at order `2 < 2^1 + 1 + 1 = 4`. -/
theorem erratum_mainResult_proof_minimal_n_counterexample :
    2 ≤ 2 ∧ palfyComponentCount 2 = 1 ∧ 2 < 2 ^ 1 + 1 + 1 := by
  have hc : palfyComponentCount 2 = 1 := ((table2_order_intervals 2).1.mpr (by norm_num)).2
  exact ⟨le_rfl, hc, by norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2504_01158
