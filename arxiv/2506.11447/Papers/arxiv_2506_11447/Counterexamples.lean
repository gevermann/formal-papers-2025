module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Kaur and M. Rana, "Partitions with unique
   largest part and their generating functions", arXiv:2506.11447 (v1),
   https://arxiv.org/abs/2506.11447v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Papers.arxiv_2506_11447.AnalyticQSeriesBridge
public import Papers.arxiv_2506_11447.Basic

import Papers.arxiv_2506_11447.Examples
import Papers.arxiv_2506_11447.FormalQSeriesBridge
import Papers.arxiv_2506_11447.Peeling

/-!
# Errata Counterexamples, Discrepancy Witnesses, and New Sequence Evaluations

Standing-assumption-compliant counterexamples, exact discrepancy identities, and explicit sequence
evaluations for `arXiv:2506.11447v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_11447.tsum_uniqueLargestModThreeDistinctCount_sub_unadjusted`,
  `Papers.arxiv_2506_11447.tsum_uniqueLargestModThreeDistinctCount_ne_unadjusted`,
  `Papers.arxiv_2506_11447.counterexample_modThree_unadjusted_half`,
  `Papers.arxiv_2506_11447.not_forall_abs_lt_one_modThree_unadjusted`:
  exact constant-term discrepancy (`-1`) and standing-assumption counterexamples (`‖q‖ < 1`,
  concrete real witness `q = 1 / 2`, and negation of the universal real claim) for the
  unadjusted `\Lambda_3` generating function.
- `Papers.arxiv_2506_11447.tsum_uniqueLargestModSixCount_sub_unadjusted`,
  `Papers.arxiv_2506_11447.tsum_uniqueLargestModSixCount_ne_unadjusted`,
  `Papers.arxiv_2506_11447.counterexample_modSix_unadjusted_half`,
  `Papers.arxiv_2506_11447.not_forall_abs_lt_one_modSix_unadjusted`:
  exact constant-term discrepancy (`-1`) and standing-assumption counterexamples (`‖q‖ < 1`,
  concrete real witness `q = 1 / 2`, and negation of the universal real claim) for the
  unadjusted `\Lambda_6` generating function.
- `Papers.arxiv_2506_11447.uniqueLargestModThreeDistinctCount_le_modSixCount`,
  `Papers.arxiv_2506_11447.uniqueLargestModSixCount_sub_modThreeDistinctCount_two_mul`,
  `Papers.arxiv_2506_11447.tsum_uniqueLargestModSixCount_sub_modThreeDistinctCount`:
  termwise inequality `\rho_3(n) ≤ \rho_6(n)` and exact generating-function difference
  `\sum (\rho_6(n) - \rho_3(n)) q^n = (q^4 + q^8) / (1 - q^{12})` on `‖q‖ < 1`.
- `Papers.arxiv_2506_11447.table_one_oddDistinct_discrepancy`,
  `Papers.arxiv_2506_11447.uniqueLargestOddDistincts_eight_eq_singleton`,
  `Papers.arxiv_2506_11447.uniqueLargestOddDistincts_ten_eq_empty`:
  explicit verification of `\rho_{od}(8) = 1` (witnessed uniquely by `4 + 3 + 1`) and
  `\rho_{od}(10) = 0`.
- `Papers.arxiv_2506_11447.map_uniqueLargestModThreeDistinctCount_two_mul_range`,
  `Papers.arxiv_2506_11447.map_uniqueLargestModSixCount_two_mul_range`,
  `Papers.arxiv_2506_11447.filter_pos_map_uniqueLargestModThreeDistinctCount_two_mul`,
  `Papers.arxiv_2506_11447.filter_pos_map_uniqueLargestModSixCount_two_mul`:
  verified dynamic-programming evaluations of `\rho_3(2m)` (`m ≤ 27`) and `\rho_6(2m)`
  (`m ≤ 25`), together with their positive-value filtrations.

## Source correspondence

Source file: `JIS.tex` (`arXiv:2506.11447v1`):

- `\label{theorem4}` (lines 89–92, 200–202):
  `tsum_uniqueLargestModThreeDistinctCount_sub_unadjusted`,
  `tsum_uniqueLargestModThreeDistinctCount_ne_unadjusted`,
  `counterexample_modThree_unadjusted_half`,
  `not_forall_abs_lt_one_modThree_unadjusted`.
- `\label{theorem5}` (lines 94–97, 218–220):
  `tsum_uniqueLargestModSixCount_sub_unadjusted`,
  `tsum_uniqueLargestModSixCount_ne_unadjusted`,
  `counterexample_modSix_unadjusted_half`,
  `not_forall_abs_lt_one_modSix_unadjusted`.
- `\label{table1}` (Example 7, line 179):
  `table_one_oddDistinct_discrepancy`, `uniqueLargestOddDistincts_eight_eq_singleton`,
  `uniqueLargestOddDistincts_ten_eq_empty`.
- Remark 8 (lines 222–229):
  `map_uniqueLargestModThreeDistinctCount_two_mul_range`,
  `map_uniqueLargestModSixCount_two_mul_range`,
  `filter_pos_map_uniqueLargestModThreeDistinctCount_two_mul`,
  `filter_pos_map_uniqueLargestModSixCount_two_mul`.

## Formalization Notes

- In `\label{theorem4}` (lines 89–92, 200–202) and `\label{theorem5}` (lines 94–97, 218–220),
  the stated generating-function formulas omit `- 1` because `dp_3(0) = p_6(0) = 1` is omitted
  when rewriting `\sum_{n ≥ 1}` as the infinite product `\sum_{n ≥ 0}`. Under the standing
  hypothesis `|q| < 1`, both unadjusted equalities fail for every `q` with `‖q‖ < 1` (in
  particular at `q = 1 / 2 : ℝ`) with constant discrepancy `-1`.
- In `\label{table1}` (Example 7, line 179), the fourth row prints `\rho_{od}(10) = 2` alongside
  the `n = 8` partition `4 + 3 + 1`; in fact `\Lambda_{od}(8) = {4 + 3 + 1}` has cardinality
  `1`, and `\Lambda_{od}(10) = ∅` has cardinality `0`.
- In Remark 8 (lines 224–229), the two displayed integer sequences omit the zero entries
  (`\rho_3(2m) = 0` for `m ∈ {0, 1, 2, 4}` and `\rho_6(2m) = 0` for `m ∈ {0, 1}`) and begin
  with an extra leading `1` from the `q^0` coefficient of the unadjusted generating functions,
  giving `<1, 1, 1, 2, ...>` instead of `<1, 1, 2, ...>` for `\rho_3(2m)` (`m > 0`) and
  `<1, 1, 1, 1, 1, 2, ...>` instead of `<1, 1, 1, 1, 2, ...>` for `\rho_6(2m)` (`m > 0`).
-/

@[expose] public section

namespace Papers.arxiv_2506_11447

open Nat.Partition PaperLib.Nat.Partition
open scoped Finset

/-! ### Discrepancy Counterexamples for the `\Lambda_3` and `\Lambda_6` Generating Functions -/

private lemma hasSum_uniqueLargestModThreeDistinctCount_exact
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (uniqueLargestModThreeDistinctCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) -
        (1 + q ^ 2 / (1 - q ^ 2) - q ^ 6 / (1 - q ^ 6))) := by
  refine hasSum_of_odd_eq_zero (fun m ↦ by
    rw [uniqueLargestModThreeDistinctCount_two_mul_add_one, Nat.cast_zero, zero_mul]) ?_
  have h1 := hasSum_card_modThreeDistincts_aux_pow_two_mul hq
  have h2 := hasSum_ite_zero_or_not_dvd_three_pow_two_mul hq
  refine (h1.sub h2).congr_fun fun m ↦ ?_
  rw [natCast_uniqueLargestModThreeDistinctCount_two_mul 𝕜 m, modThreeDistincts_def]
  split_ifs with hm
  · simp [sub_mul]
  · simp

/-- Exact constant-term discrepancy for the unadjusted `\Lambda_3` generating function over any
complete normed field `𝕜` and any `q : 𝕜` with `‖q‖ < 1`: the left-hand side minus the
unadjusted right-hand side equals `-1`. -/
theorem tsum_uniqueLargestModThreeDistinctCount_sub_unadjusted
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (uniqueLargestModThreeDistinctCount n : 𝕜) * q ^ n) -
        (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) -
          q ^ 2 / (1 - q ^ 2) + q ^ 6 / (1 - q ^ 6)) = -1 := by
  rw [(hasSum_uniqueLargestModThreeDistinctCount_exact hq).tsum_eq]
  ring

/-- For every complete normed field `𝕜` and every `q : 𝕜` satisfying `‖q‖ < 1`, the `\Lambda_3`
generating series differs from the unadjusted expression omitting `- 1`. -/
theorem tsum_uniqueLargestModThreeDistinctCount_ne_unadjusted
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (uniqueLargestModThreeDistinctCount n : 𝕜) * q ^ n) ≠
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) -
        q ^ 2 / (1 - q ^ 2) + q ^ 6 / (1 - q ^ 6) := by
  intro h
  have hsub := tsum_uniqueLargestModThreeDistinctCount_sub_unadjusted hq
  rw [h, sub_self] at hsub
  exact neg_ne_zero.mpr (one_ne_zero (α := 𝕜)) hsub.symm

/-- Non-degenerate real counterexample at `q = 1 / 2` satisfying `|1 / 2| < 1` for the unadjusted
`\Lambda_3` generating-function equality. -/
theorem counterexample_modThree_unadjusted_half :
    |((1 : ℝ) / 2)| < 1 ∧
      (∑' n : ℕ, (uniqueLargestModThreeDistinctCount n : ℝ) * (1 / 2 : ℝ) ^ n) ≠
        TauCeti.qPochhammerInf (-(1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 6) *
          TauCeti.qPochhammerInf (-(1 / 2 : ℝ) ^ 4) ((1 / 2 : ℝ) ^ 6) -
          (1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) +
          (1 / 2 : ℝ) ^ 6 / (1 - (1 / 2 : ℝ) ^ 6) :=
  ⟨by norm_num, tsum_uniqueLargestModThreeDistinctCount_ne_unadjusted (𝕜 := ℝ) (q := 1 / 2)
    (by rw [Real.norm_eq_abs]; norm_num)⟩

/-- Refutation of the universal real generating-function equality (for all `|q| < 1`) for the
unadjusted `\Lambda_3` formula. -/
theorem not_forall_abs_lt_one_modThree_unadjusted :
    ¬ ∀ q : ℝ, |q| < 1 →
      (∑' n : ℕ, (uniqueLargestModThreeDistinctCount n : ℝ) * q ^ n) =
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) -
          q ^ 2 / (1 - q ^ 2) + q ^ 6 / (1 - q ^ 6) := by
  intro h
  exact counterexample_modThree_unadjusted_half.2
    (h (1 / 2) counterexample_modThree_unadjusted_half.1)

private lemma hasSum_uniqueLargestModSixCount_exact
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (uniqueLargestModSixCount n : 𝕜) * q ^ n)
      (1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) -
        (1 + (q ^ 2 + q ^ 10) / (1 - q ^ 12))) := by
  refine hasSum_of_odd_eq_zero (fun m ↦ by
    rw [uniqueLargestModSixCount_two_mul_add_one, Nat.cast_zero, zero_mul]) ?_
  have h1 := hasSum_card_modSixOneOrFive_pow_two_mul hq
  have h2 := hasSum_ite_zero_or_modSix_pow_two_mul hq
  refine (h1.sub h2).congr_fun fun m ↦ ?_
  rw [natCast_uniqueLargestModSixCount_two_mul 𝕜 m]
  split_ifs with hm
  · simp [sub_mul]
  · simp

/-- Exact constant-term discrepancy for the unadjusted `\Lambda_6` generating function over any
complete normed field `𝕜` and any `q : 𝕜` with `‖q‖ < 1`: the left-hand side minus the
unadjusted right-hand side equals `-1`. -/
theorem tsum_uniqueLargestModSixCount_sub_unadjusted
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (uniqueLargestModSixCount n : 𝕜) * q ^ n) -
        (1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) *
            TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) -
          (q ^ 2 + q ^ 10) / (1 - q ^ 12)) = -1 := by
  rw [(hasSum_uniqueLargestModSixCount_exact hq).tsum_eq]
  ring

/-- For every complete normed field `𝕜` and every `q : 𝕜` satisfying `‖q‖ < 1`, the `\Lambda_6`
generating series differs from the unadjusted expression omitting `- 1`. -/
theorem tsum_uniqueLargestModSixCount_ne_unadjusted
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (uniqueLargestModSixCount n : 𝕜) * q ^ n) ≠
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) -
        (q ^ 2 + q ^ 10) / (1 - q ^ 12) := by
  intro h
  have hsub := tsum_uniqueLargestModSixCount_sub_unadjusted hq
  rw [h, sub_self] at hsub
  exact neg_ne_zero.mpr (one_ne_zero (α := 𝕜)) hsub.symm

/-- Non-degenerate real counterexample at `q = 1 / 2` satisfying `|1 / 2| < 1` for the unadjusted
`\Lambda_6` generating-function equality. -/
theorem counterexample_modSix_unadjusted_half :
    |((1 : ℝ) / 2)| < 1 ∧
      (∑' n : ℕ, (uniqueLargestModSixCount n : ℝ) * (1 / 2 : ℝ) ^ n) ≠
        1 / (TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 2) ((1 / 2 : ℝ) ^ 12) *
            TauCeti.qPochhammerInf ((1 / 2 : ℝ) ^ 10) ((1 / 2 : ℝ) ^ 12)) -
          ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 10) / (1 - (1 / 2 : ℝ) ^ 12) :=
  ⟨by norm_num, tsum_uniqueLargestModSixCount_ne_unadjusted (𝕜 := ℝ) (q := 1 / 2)
    (by rw [Real.norm_eq_abs]; norm_num)⟩

/-- Refutation of the universal real generating-function equality (for all `|q| < 1`) for the
unadjusted `\Lambda_6` formula. -/
theorem not_forall_abs_lt_one_modSix_unadjusted :
    ¬ ∀ q : ℝ, |q| < 1 →
      (∑' n : ℕ, (uniqueLargestModSixCount n : ℝ) * q ^ n) =
        1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) *
            TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) -
          (q ^ 2 + q ^ 10) / (1 - q ^ 12) := by
  intro h
  exact counterexample_modSix_unadjusted_half.2
    (h (1 / 2) counterexample_modSix_unadjusted_half.1)

/-! ### Comparison and Generating-Function Difference Between `\rho_6` and `\rho_3` -/

/-- For every `n : ℕ`, `\rho_3(n) ≤ \rho_6(n)`. -/
theorem uniqueLargestModThreeDistinctCount_le_modSixCount (n : ℕ) :
    uniqueLargestModThreeDistinctCount n ≤ uniqueLargestModSixCount n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [uniqueLargestModThreeDistinctCount_two_mul, uniqueLargestModSixCount_two_mul,
      card_modThreeDistincts_eq_card_modSixOneOrFive]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Nat.sub_le _ _
    · exact absurd (by omega) h1
    · exact le_rfl
  · rw [uniqueLargestModThreeDistinctCount_two_mul_add_one,
      uniqueLargestModSixCount_two_mul_add_one]

/-- Exact difference at even indices: `\rho_6(2m) - \rho_3(2m)` equals `1` if `m` is even and
not divisible by `3` (i.e. `m % 6 = 2 ∨ m % 6 = 4`), and `0` otherwise. -/
theorem uniqueLargestModSixCount_sub_modThreeDistinctCount_two_mul (m : ℕ) :
    uniqueLargestModSixCount (2 * m) - uniqueLargestModThreeDistinctCount (2 * m) =
      if m % 6 = 2 ∨ m % 6 = 4 then 1 else 0 := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [Nat.cast_sub (uniqueLargestModThreeDistinctCount_le_modSixCount (2 * m)),
    natCast_uniqueLargestModSixCount_two_mul ℤ m,
    natCast_uniqueLargestModThreeDistinctCount_two_mul ℤ m,
    card_modThreeDistincts_eq_card_modSixOneOrFive]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hmod : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
      omega
    rcases hmod with h | h | h | h | h | h <;>
      have hd : (¬ 3 ∣ m) ↔ (m % 3 ≠ 0) := by rw [Nat.dvd_iff_mod_eq_zero]
    · have h3 : 3 ∣ m := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      simp [hm, h, h3]
    · have h3 : ¬ 3 ∣ m := fun hdvd ↦ by have := Nat.mod_eq_zero_of_dvd hdvd; omega
      simp [hm, h, h3]
    · have h3 : ¬ 3 ∣ m := fun hdvd ↦ by have := Nat.mod_eq_zero_of_dvd hdvd; omega
      simp [hm, h, h3]
    · have h3 : 3 ∣ m := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      simp [hm, h, h3]
    · have h3 : ¬ 3 ∣ m := fun hdvd ↦ by have := Nat.mod_eq_zero_of_dvd hdvd; omega
      simp [hm, h, h3]
    · have h3 : ¬ 3 ∣ m := fun hdvd ↦ by have := Nat.mod_eq_zero_of_dvd hdvd; omega
      simp [hm, h, h3]

/-- Analytic generating-function difference between `\rho_6` and `\rho_3` on `‖q‖ < 1`:
`\sum_{n ≥ 0} (\rho_6(n) - \rho_3(n)) q^n = (q^4 + q^8) / (1 - q^{12})`. -/
theorem tsum_uniqueLargestModSixCount_sub_modThreeDistinctCount
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((uniqueLargestModSixCount n - uniqueLargestModThreeDistinctCount n : ℕ) : 𝕜) *
        q ^ n) = (q ^ 4 + q ^ 8) / (1 - q ^ 12) := by
  have h1 := hasSum_uniqueLargestModSixCount_exact hq
  have h2 := hasSum_uniqueLargestModThreeDistinctCount_exact hq
  have hdiff := h1.sub h2
  have hterm :
      (fun n : ℕ ↦ ((uniqueLargestModSixCount n - uniqueLargestModThreeDistinctCount n : ℕ) : 𝕜) *
          q ^ n) =
        fun n : ℕ ↦ (uniqueLargestModSixCount n : 𝕜) * q ^ n -
          (uniqueLargestModThreeDistinctCount n : 𝕜) * q ^ n := by
    funext n
    rw [Nat.cast_sub (uniqueLargestModThreeDistinctCount_le_modSixCount n), sub_mul]
  rw [hterm, hdiff.tsum_eq]
  have hprod_eq :
      (1 : 𝕜) / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) =
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) := by
    have ha := (hasSum_card_modSixOneOrFive_pow_two_mul hq).tsum_eq
    have hb := (hasSum_card_modThreeDistincts_aux_pow_two_mul hq).tsum_eq
    rw [← ha, ← hb]
    exact tsum_congr fun m ↦ by
      rw [card_restricted_mod_three_inter_distincts_eq_card_modSixOneOrFive]
  rw [hprod_eq]
  have hne2 : (1 : 𝕜) - q ^ 2 ≠ 0 := by
    intro h0
    have hlt : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    rw [← sub_eq_zero.mp h0, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hne6 : (1 : 𝕜) - q ^ 6 ≠ 0 := by
    intro h0
    have hlt : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    rw [← sub_eq_zero.mp h0, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hne12 : (1 : 𝕜) - q ^ 12 ≠ 0 := by
    intro h0
    have hlt : ‖q ^ 12‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    rw [← sub_eq_zero.mp h0, norm_one] at hlt
    exact lt_irrefl 1 hlt
  field_simp [hne2, hne6, hne12]
  ring

/-! ### Verification of `\Lambda_{od}` at `n = 8` and `n = 10` -/

/-- Verification of `\rho_{od}` at `n = 8` and `n = 10`: `\rho_{od}(8) = 1` and
`\rho_{od}(10) = 0` (neither equals `2`). -/
theorem table_one_oddDistinct_discrepancy :
    uniqueLargestOddDistinctCount 8 = 1 ∧
      uniqueLargestOddDistinctCount 10 = 0 ∧
      uniqueLargestOddDistinctCount 8 ≠ 2 ∧
      uniqueLargestOddDistinctCount 10 ≠ 2 := by
  refine ⟨uniqueLargestOddDistinctCount_eight, uniqueLargestOddDistinctCount_ten, ?_, ?_⟩
  · rw [uniqueLargestOddDistinctCount_eight]; decide
  · rw [uniqueLargestOddDistinctCount_ten]; decide

/-- At `n = 8`, `\Lambda_{od}(8)` consists solely of the partition `4 + 3 + 1`. -/
theorem uniqueLargestOddDistincts_eight_eq_singleton :
    ({ofSums 8 {4, 3, 1} rfl} : Finset (8 : ℕ).Partition) = uniqueLargestOddDistincts 8 := by
  have hparts : (ofSums 8 {4, 3, 1} rfl).parts = {4, 3, 1} := by
    change (Multiset.filter (· ≠ 0) ({4, 3, 1} : Multiset ℕ)) = {4, 3, 1}
    exact Multiset.filter_eq_self.mpr (by decide)
  have hmax : (ofSums 8 {4, 3, 1} rfl).largestPart = 4 := by
    rw [largestPart_eq_iff (by omega), hparts]
    exact ⟨Multiset.mem_cons_self 4 _, by decide⟩
  have hmem : ofSums 8 {4, 3, 1} rfl ∈ uniqueLargestOddDistincts 8 := by
    rw [mem_uniqueLargestOddDistincts, isUniqueLargestSum_iff_two_mul, hmax, hparts]
    refine ⟨⟨?_, by decide⟩, ?_, ?_⟩
    · simp
    · intro x hx
      have hx' : x ∈ (({4, 3, 1} : Multiset ℕ).erase 4) := hx
      have hx'' : x ∈ ({3, 1} : Multiset ℕ) := by
        simpa [Multiset.erase_cons_head] using hx'
      revert x hx''
      decide
    · decide
  symm
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨hmem, fun p hp ↦ ?_⟩
  have hcard1 : #(uniqueLargestOddDistincts 8) = 1 := by
    rw [← uniqueLargestOddDistinctCount_def, uniqueLargestOddDistinctCount_eight]
  exact Finset.card_le_one.mp hcard1.le p hp (ofSums 8 {4, 3, 1} rfl) hmem

/-- At `n = 10`, `\Lambda_{od}(10)` is empty. -/
theorem uniqueLargestOddDistincts_ten_eq_empty :
    uniqueLargestOddDistincts 10 = ∅ := by
  rw [← Finset.card_eq_zero, ← uniqueLargestOddDistinctCount_def]
  exact uniqueLargestOddDistinctCount_ten

/-! ### Dynamic-Programming Evaluation of the `\Lambda_3` and `\Lambda_6` Sequences -/

private def modSixWeight (k : ℕ) : ℕ :=
  if k % 6 = 1 ∨ k % 6 = 5 then 1 else 0

private theorem card_modSixOneOrFive_eq_weightedPartitionCount (m : ℕ) :
    #(modSixOneOrFive m) = Combinatorics.weightedPartitionCount modSixWeight m := by
  rw [modSixOneOrFive_eq_restricted, ← weightedPartitionCountOn_const_one_eq_card_restricted,
    Combinatorics.weightedPartitionCountOn_def]
  refine Combinatorics.weightedPartitionCount_congr fun k hk1 _ ↦ ?_
  by_cases hk : k % 6 = 1 ∨ k % 6 = 5
  · rw [Set.indicator_of_mem (show k ∈ {j : ℕ | 1 ≤ j ∧ (j % 6 = 1 ∨ j % 6 = 5)} from ⟨hk1, hk⟩)]
    simp [modSixWeight, hk]
  · rw [Set.indicator_of_notMem
      (fun h ↦ hk h.2 : k ∉ {j : ℕ | 1 ≤ j ∧ (j % 6 = 1 ∨ j % 6 = 5)})]
    simp [modSixWeight, hk]

private theorem card_modSixOneOrFive_eq_revList_getD {N m : ℕ} (hm : m ≤ N) :
    #(modSixOneOrFive m) =
      (Combinatorics.weightedPartitionRevList modSixWeight N).getD (N - m) 0 := by
  rw [card_modSixOneOrFive_eq_weightedPartitionCount,
    (Combinatorics.weightedPartitionRevList_spec modSixWeight N).2 (N - m) (Nat.sub_le N m),
    Nat.sub_sub_self hm]

private theorem uniqueLargestModThreeDistinctCount_two_mul_eq_dp {N m : ℕ} (hm : m ≤ N) :
    uniqueLargestModThreeDistinctCount (2 * m) =
      (Combinatorics.weightedPartitionRevList modSixWeight N).getD (N - m) 0 -
        if m = 0 ∨ ¬ 3 ∣ m then 1 else 0 := by
  rw [uniqueLargestModThreeDistinctCount_two_mul, card_modThreeDistincts_eq_card_modSixOneOrFive,
    card_modSixOneOrFive_eq_revList_getD hm]
  split_ifs <;> omega

private theorem uniqueLargestModSixCount_two_mul_eq_dp {N m : ℕ} (hm : m ≤ N) :
    uniqueLargestModSixCount (2 * m) =
      (Combinatorics.weightedPartitionRevList modSixWeight N).getD (N - m) 0 -
        if m = 0 ∨ m % 6 = 1 ∨ m % 6 = 5 then 1 else 0 := by
  rw [uniqueLargestModSixCount_two_mul, card_modSixOneOrFive_eq_revList_getD hm]
  split_ifs <;> omega

private theorem weightedPartitionRevList_succ (α : ℕ → ℕ) (k : ℕ) :
    Combinatorics.weightedPartitionRevList α (k + 1) =
      (Combinatorics.weightedDivisorDot α 1 (Combinatorics.weightedPartitionRevList α k) 0 /
        (k + 1)) :: Combinatorics.weightedPartitionRevList α k :=
  rfl

private theorem modSix_revList_twentyFive :
    Combinatorics.weightedPartitionRevList modSixWeight 25 =
      [34, 30, 26, 23, 20, 18, 16, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2,
        1, 1, 1, 1, 1] := by
  have h0 : Combinatorics.weightedPartitionRevList modSixWeight 0 = [1] := rfl
  have h1 : Combinatorics.weightedPartitionRevList modSixWeight 1 = [1, 1] := by
    rw [weightedPartitionRevList_succ, h0]; decide
  have h2 : Combinatorics.weightedPartitionRevList modSixWeight 2 = [1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h1]; decide
  have h3 : Combinatorics.weightedPartitionRevList modSixWeight 3 = [1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h2]; decide
  have h4 : Combinatorics.weightedPartitionRevList modSixWeight 4 = [1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h3]; decide
  have h5 : Combinatorics.weightedPartitionRevList modSixWeight 5 = [2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h4]; decide
  have h6 : Combinatorics.weightedPartitionRevList modSixWeight 6 = [2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h5]; decide
  have h7 : Combinatorics.weightedPartitionRevList modSixWeight 7 =
      [3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h6]; decide
  have h8 : Combinatorics.weightedPartitionRevList modSixWeight 8 =
      [3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h7]; decide
  have h9 : Combinatorics.weightedPartitionRevList modSixWeight 9 =
      [3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h8]; decide
  have h10 : Combinatorics.weightedPartitionRevList modSixWeight 10 =
      [4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h9]; decide
  have h11 : Combinatorics.weightedPartitionRevList modSixWeight 11 =
      [5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h10]; decide
  have h12 : Combinatorics.weightedPartitionRevList modSixWeight 12 =
      [6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h11]; decide
  have h13 : Combinatorics.weightedPartitionRevList modSixWeight 13 =
      [7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h12]; decide
  have h14 : Combinatorics.weightedPartitionRevList modSixWeight 14 =
      [8, 7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h13]; decide
  have h15 : Combinatorics.weightedPartitionRevList modSixWeight 15 =
      [9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h14]; decide
  have h16 : Combinatorics.weightedPartitionRevList modSixWeight 16 =
      [10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h15]; decide
  have h17 : Combinatorics.weightedPartitionRevList modSixWeight 17 =
      [12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h16]; decide
  have h18 : Combinatorics.weightedPartitionRevList modSixWeight 18 =
      [14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h17]; decide
  have h19 : Combinatorics.weightedPartitionRevList modSixWeight 19 =
      [16, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h18]; decide
  have h20 : Combinatorics.weightedPartitionRevList modSixWeight 20 =
      [18, 16, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h19]; decide
  have h21 : Combinatorics.weightedPartitionRevList modSixWeight 21 =
      [20, 18, 16, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h20]; decide
  have h22 : Combinatorics.weightedPartitionRevList modSixWeight 22 =
      [23, 20, 18, 16, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h21]; decide
  have h23 : Combinatorics.weightedPartitionRevList modSixWeight 23 =
      [26, 23, 20, 18, 16, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h22]; decide
  have h24 : Combinatorics.weightedPartitionRevList modSixWeight 24 =
      [30, 26, 23, 20, 18, 16, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1] := by
    rw [weightedPartitionRevList_succ, h23]; decide
  rw [weightedPartitionRevList_succ, h24]
  decide

private theorem modSix_revList_twentySix :
    Combinatorics.weightedPartitionRevList modSixWeight 26 =
      [38, 34, 30, 26, 23, 20, 18, 16, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2,
        1, 1, 1, 1, 1] := by
  rw [weightedPartitionRevList_succ, modSix_revList_twentyFive]
  decide

private theorem modSix_revList_twentySeven :
    Combinatorics.weightedPartitionRevList modSixWeight 27 =
      [42, 38, 34, 30, 26, 23, 20, 18, 16, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2,
        1, 1, 1, 1, 1] := by
  rw [weightedPartitionRevList_succ, modSix_revList_twentySix]
  decide

private theorem modSix_revList_twentyEight :
    Combinatorics.weightedPartitionRevList modSixWeight 28 =
      [47, 42, 38, 34, 30, 26, 23, 20, 18, 16, 14, 12, 10, 9, 8, 7, 6, 5, 4, 3, 3, 3, 2, 2,
        1, 1, 1, 1, 1] := by
  rw [weightedPartitionRevList_succ, modSix_revList_twentySeven]
  decide

/-- Exact values of `\rho_3(2m)` for `0 ≤ m ≤ 27`, including the four zeros at
`m ∈ {0, 1, 2, 4}`. -/
theorem map_uniqueLargestModThreeDistinctCount_two_mul_range :
    (List.range 28).map (fun m ↦ uniqueLargestModThreeDistinctCount (2 * m)) =
      [0, 0, 0, 1, 0, 1, 2, 2, 2, 3, 3, 4, 6, 6, 7, 9, 9, 11, 14, 15, 17, 20, 22, 25, 30, 33, 37,
        42] := by
  rw [List.map_congr_left fun m hm ↦
    uniqueLargestModThreeDistinctCount_two_mul_eq_dp (N := 27)
      (Nat.lt_succ_iff.mp (List.mem_range.mp hm))]
  rw [modSix_revList_twentySeven]
  decide

/-- Exact values of `\rho_6(2m)` for `0 ≤ m ≤ 25`, including the two zeros at `m ∈ {0, 1}`. -/
theorem map_uniqueLargestModSixCount_two_mul_range :
    (List.range 26).map (fun m ↦ uniqueLargestModSixCount (2 * m)) =
      [0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 6, 6, 8, 9, 10, 11, 14, 15, 18, 20, 23, 25, 30, 33] := by
  rw [List.map_congr_left fun m hm ↦
    uniqueLargestModSixCount_two_mul_eq_dp (N := 25)
      (Nat.lt_succ_iff.mp (List.mem_range.mp hm))]
  rw [modSix_revList_twentyFive]
  decide

/-- Positive values of `\rho_3(2m)` for `0 ≤ m ≤ 27` (24 terms) and `0 ≤ m ≤ 28` (first 25
positive terms), together with `\rho_3(0) = 0`, showing that prepending the unadjusted `q^0` term
`1` shifts the sequence to `[1, 1, 1, 2, ..., 42]`. -/
theorem filter_pos_map_uniqueLargestModThreeDistinctCount_two_mul :
    uniqueLargestModThreeDistinctCount 0 = 0 ∧
      ((List.range 28).map (fun m ↦ uniqueLargestModThreeDistinctCount (2 * m))).filter (0 < ·) =
        [1, 1, 2, 2, 2, 3, 3, 4, 6, 6, 7, 9, 9, 11, 14, 15, 17, 20, 22, 25, 30, 33, 37, 42] ∧
      ((List.range 29).map (fun m ↦ uniqueLargestModThreeDistinctCount (2 * m))).filter (0 < ·) =
        [1, 1, 2, 2, 2, 3, 3, 4, 6, 6, 7, 9, 9, 11, 14, 15, 17, 20, 22, 25, 30, 33, 37, 42,
          46] := by
  refine ⟨uniqueLargestModThreeDistinctCount_zero, ?_, ?_⟩
  · rw [map_uniqueLargestModThreeDistinctCount_two_mul_range]
    decide
  · rw [List.map_congr_left fun m hm ↦
      uniqueLargestModThreeDistinctCount_two_mul_eq_dp (N := 28)
        (Nat.lt_succ_iff.mp (List.mem_range.mp hm))]
    rw [modSix_revList_twentyEight]
    decide

/-- Positive values of `\rho_6(2m)` for `0 ≤ m ≤ 25` (24 terms) and `0 ≤ m ≤ 26` (first 25
positive terms), together with `\rho_6(0) = 0`, showing that prepending the unadjusted `q^0` term
`1` shifts the sequence to `[1, 1, 1, 1, 1, 2, ..., 33]`. -/
theorem filter_pos_map_uniqueLargestModSixCount_two_mul :
    uniqueLargestModSixCount 0 = 0 ∧
      ((List.range 26).map (fun m ↦ uniqueLargestModSixCount (2 * m))).filter (0 < ·) =
        [1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 6, 6, 8, 9, 10, 11, 14, 15, 18, 20, 23, 25, 30, 33] ∧
      ((List.range 27).map (fun m ↦ uniqueLargestModSixCount (2 * m))).filter (0 < ·) =
        [1, 1, 1, 1, 2, 2, 3, 3, 4, 4, 6, 6, 8, 9, 10, 11, 14, 15, 18, 20, 23, 25, 30, 33, 38] := by
  refine ⟨uniqueLargestModSixCount_zero, ?_, ?_⟩
  · rw [map_uniqueLargestModSixCount_two_mul_range]
    decide
  · rw [List.map_congr_left fun m hm ↦
      uniqueLargestModSixCount_two_mul_eq_dp (N := 26)
        (Nat.lt_succ_iff.mp (List.mem_range.mp hm))]
    rw [modSix_revList_twentySix]
    decide

end Papers.arxiv_2506_11447
