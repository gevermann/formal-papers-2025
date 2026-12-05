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

import Papers.arxiv_2506_11447.FormalQSeriesBridge
import Papers.arxiv_2506_11447.Peeling

/-!
# Analytic Generating Functions for Partitions with Unique Largest Part

Analytic (`TauCeti.qPochhammerInf` on `‖q‖ < 1` over complete normed fields `𝕜` and `|q| < 1` over
`ℝ`) generating functions (`HasSum`, `Summable`, and `tsum`) for `\Lambda`-partitions and their
five restricted variants `\Lambda_d`, `\Lambda_o`, `\Lambda_{od}`, `\Lambda_3`, and `\Lambda_6`
(Theorems 1–4 and the repaired Theorems 5–6), formalized under standard Lean axioms.

## Main declarations

- Analytic `HasSum`, `Summable`, and `tsum` identities on `‖q‖ < 1` (complete normed field `𝕜`)
  and `|q| < 1` (`ℝ`):
  - `Papers.arxiv_2506_11447.hasSum_uniqueLargestCount`,
    `Papers.arxiv_2506_11447.summable_uniqueLargestCount`,
    `Papers.arxiv_2506_11447.tsum_uniqueLargestCount`,
    `Papers.arxiv_2506_11447.tsum_real_uniqueLargestCount` (`\Lambda`),
  - `Papers.arxiv_2506_11447.hasSum_uniqueLargestDistinctCount`,
    `Papers.arxiv_2506_11447.summable_uniqueLargestDistinctCount`,
    `Papers.arxiv_2506_11447.tsum_uniqueLargestDistinctCount`,
    `Papers.arxiv_2506_11447.tsum_real_uniqueLargestDistinctCount` (`\Lambda_d`),
  - `Papers.arxiv_2506_11447.hasSum_uniqueLargestOddCount`,
    `Papers.arxiv_2506_11447.summable_uniqueLargestOddCount`,
    `Papers.arxiv_2506_11447.tsum_uniqueLargestOddCount`,
    `Papers.arxiv_2506_11447.tsum_real_uniqueLargestOddCount` (`\Lambda_o`),
  - `Papers.arxiv_2506_11447.hasSum_uniqueLargestOddDistinctCount`,
    `Papers.arxiv_2506_11447.summable_uniqueLargestOddDistinctCount`,
    `Papers.arxiv_2506_11447.tsum_uniqueLargestOddDistinctCount`,
    `Papers.arxiv_2506_11447.tsum_real_uniqueLargestOddDistinctCount` (`\Lambda_{od}`),
  - `Papers.arxiv_2506_11447.hasSum_uniqueLargestModThreeDistinctCount`,
    `Papers.arxiv_2506_11447.summable_uniqueLargestModThreeDistinctCount`,
    `Papers.arxiv_2506_11447.tsum_uniqueLargestModThreeDistinctCount`,
    `Papers.arxiv_2506_11447.tsum_real_uniqueLargestModThreeDistinctCount` (repaired `\Lambda_3`),
  - `Papers.arxiv_2506_11447.hasSum_uniqueLargestModSixCount`,
    `Papers.arxiv_2506_11447.summable_uniqueLargestModSixCount`,
    `Papers.arxiv_2506_11447.tsum_uniqueLargestModSixCount`,
    `Papers.arxiv_2506_11447.tsum_real_uniqueLargestModSixCount` (repaired `\Lambda_6`).
- `Papers.arxiv_2506_11447.qPochhammerInf_modThree_eq_inv_modSix`: analytic Schur identity
  equating the `\Lambda_3` and `\Lambda_6` infinite products on `‖q‖ < 1`.

## Source correspondence

Source file: `JIS.tex` (`arXiv:2506.11447v1`):

- `\label{theorem1}` (lines 64–67, 99–108): `hasSum_uniqueLargestCount`,
  `tsum_uniqueLargestCount`, `tsum_real_uniqueLargestCount`.
- `\label{theorem2}` (lines 75–78, 109–123): `hasSum_uniqueLargestDistinctCount`,
  `tsum_uniqueLargestDistinctCount`, `tsum_real_uniqueLargestDistinctCount`.
- `\label{theorem3}` (lines 79–82, 124–141): `hasSum_uniqueLargestOddCount`,
  `tsum_uniqueLargestOddCount`, `tsum_real_uniqueLargestOddCount`.
- `\label{theorem3a}` (lines 83–86, 142–158): `hasSum_uniqueLargestOddDistinctCount`,
  `tsum_uniqueLargestOddDistinctCount`, `tsum_real_uniqueLargestOddDistinctCount`.
- `\label{theorem4}` (lines 89–92, 189–202; repaired with `- 1`):
  `hasSum_uniqueLargestModThreeDistinctCount`, `tsum_uniqueLargestModThreeDistinctCount`,
  `tsum_real_uniqueLargestModThreeDistinctCount`.
- `\label{theorem5}` (lines 94–97, 204–220; repaired with `- 1`):
  `hasSum_uniqueLargestModSixCount`, `tsum_uniqueLargestModSixCount`,
  `tsum_real_uniqueLargestModSixCount`.

## Formalization Notes

- In `\label{theorem4}` (lines 91, 200–201) and `\label{theorem5}` (lines 96, 219), the source
  omits `- 1` because `dp_3(0) = p_6(0) = 1` is dropped when rewriting `\sum_{n ≥ 1}` as the
  infinite product starting at `n = 0`. All analytic `\Lambda_3` and `\Lambda_6` theorems here
  include `- 1`.
-/

@[expose] public section

namespace Papers.arxiv_2506_11447

open Nat.Partition
open scoped Finset

section AnalyticNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Analytic generating function for `\rho(n)` (`HasSum` form) over any complete normed field `𝕜`
with `‖q‖ < 1`. -/
theorem hasSum_uniqueLargestCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (uniqueLargestCount n : 𝕜) * q ^ n)
      (1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) - 1 / (1 - q ^ 2)) := by
  refine hasSum_of_odd_eq_zero (fun m ↦ by
    rw [uniqueLargestCount_two_mul_add_one, Nat.cast_zero, zero_mul]) ?_
  have h1 := hasSum_card_partition_pow_two_mul hq
  have h2 := hasSum_pow_two_mul hq
  refine (h1.sub h2).congr_fun fun m ↦ ?_
  rw [natCast_uniqueLargestCount_two_mul 𝕜 m, sub_mul, one_mul]

/-- Summability of `\sum_{n ≥ 0} \rho(n) q^n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem summable_uniqueLargestCount {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (uniqueLargestCount n : 𝕜) * q ^ n) :=
  (hasSum_uniqueLargestCount hq).summable

/-- Analytic generating function for `\rho(n)` (`tsum` form) over any complete normed field `𝕜`
with `‖q‖ < 1`. -/
theorem tsum_uniqueLargestCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (uniqueLargestCount n : 𝕜) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) - 1 / (1 - q ^ 2) :=
  (hasSum_uniqueLargestCount hq).tsum_eq

/-- Analytic generating function for `\rho_d(n)` (`HasSum` form) over any complete normed field
`𝕜` with `‖q‖ < 1`. -/
theorem hasSum_uniqueLargestDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (uniqueLargestDistinctCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) - 1 / (1 - q ^ 2)) := by
  refine hasSum_of_odd_eq_zero (fun m ↦ by
    rw [uniqueLargestDistinctCount_two_mul_add_one, Nat.cast_zero, zero_mul]) ?_
  have h1 := hasSum_card_distincts_pow_two_mul hq
  have h2 := hasSum_pow_two_mul hq
  refine (h1.sub h2).congr_fun fun m ↦ ?_
  rw [natCast_uniqueLargestDistinctCount_two_mul 𝕜 m, sub_mul, one_mul]

/-- Summability of `\sum_{n ≥ 0} \rho_d(n) q^n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem summable_uniqueLargestDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (uniqueLargestDistinctCount n : 𝕜) * q ^ n) :=
  (hasSum_uniqueLargestDistinctCount hq).summable

/-- Analytic generating function for `\rho_d(n)` (`tsum` form) over any complete normed field `𝕜`
with `‖q‖ < 1`. -/
theorem tsum_uniqueLargestDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (uniqueLargestDistinctCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) - 1 / (1 - q ^ 2) :=
  (hasSum_uniqueLargestDistinctCount hq).tsum_eq

/-- Analytic generating function for `\rho_o(n)` (`HasSum` form) over any complete normed field
`𝕜` with `‖q‖ < 1`. -/
theorem hasSum_uniqueLargestOddCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (uniqueLargestOddCount n : 𝕜) * q ^ n)
      (1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) - q ^ 2 / (1 - q ^ 4) - 1) := by
  rw [sub_sub, add_comm (q ^ 2 / (1 - q ^ 4)) 1]
  refine hasSum_of_odd_eq_zero (fun m ↦ by
    rw [uniqueLargestOddCount_two_mul_add_one, Nat.cast_zero, zero_mul]) ?_
  have h1 := hasSum_card_odds_pow_two_mul hq
  have h2 := hasSum_ite_zero_or_odd_pow_two_mul hq
  refine (h1.sub h2).congr_fun fun m ↦ ?_
  rw [natCast_uniqueLargestOddCount_two_mul 𝕜 m]
  split_ifs with hm
  · simp [sub_mul]
  · simp

/-- Summability of `\sum_{n ≥ 0} \rho_o(n) q^n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem summable_uniqueLargestOddCount {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (uniqueLargestOddCount n : 𝕜) * q ^ n) :=
  (hasSum_uniqueLargestOddCount hq).summable

/-- Analytic generating function for `\rho_o(n)` (`tsum` form) over any complete normed field `𝕜`
with `‖q‖ < 1`. -/
theorem tsum_uniqueLargestOddCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (uniqueLargestOddCount n : 𝕜) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) - q ^ 2 / (1 - q ^ 4) - 1 :=
  (hasSum_uniqueLargestOddCount hq).tsum_eq

/-- Analytic generating function for `\rho_{od}(n)` (`HasSum` form) over any complete normed field
`𝕜` with `‖q‖ < 1`. -/
theorem hasSum_uniqueLargestOddDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (uniqueLargestOddDistinctCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4) - q ^ 2 / (1 - q ^ 4) - 1) := by
  rw [sub_sub, add_comm (q ^ 2 / (1 - q ^ 4)) 1]
  refine hasSum_of_odd_eq_zero (fun m ↦ by
    rw [uniqueLargestOddDistinctCount_two_mul_add_one, Nat.cast_zero, zero_mul]) ?_
  have h1 := hasSum_card_oddDistincts_pow_two_mul hq
  have h2 := hasSum_ite_zero_or_odd_pow_two_mul hq
  refine (h1.sub h2).congr_fun fun m ↦ ?_
  rw [natCast_uniqueLargestOddDistinctCount_two_mul 𝕜 m]
  split_ifs with hm
  · simp [sub_mul]
  · simp

/-- Summability of `\sum_{n ≥ 0} \rho_{od}(n) q^n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem summable_uniqueLargestOddDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (uniqueLargestOddDistinctCount n : 𝕜) * q ^ n) :=
  (hasSum_uniqueLargestOddDistinctCount hq).summable

/-- Analytic generating function for `\rho_{od}(n)` (`tsum` form) over any complete normed field
`𝕜` with `‖q‖ < 1`. -/
theorem tsum_uniqueLargestOddDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (uniqueLargestOddDistinctCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4) - q ^ 2 / (1 - q ^ 4) - 1 :=
  (hasSum_uniqueLargestOddDistinctCount hq).tsum_eq

/-- Repaired analytic generating function for `\rho_3(n)` (`HasSum` form) over any complete normed
field `𝕜` with `‖q‖ < 1`, including the constant correction `- 1`. -/
theorem hasSum_uniqueLargestModThreeDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (uniqueLargestModThreeDistinctCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) -
        q ^ 2 / (1 - q ^ 2) + q ^ 6 / (1 - q ^ 6) - 1) := by
  rw [show TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) -
      q ^ 2 / (1 - q ^ 2) + q ^ 6 / (1 - q ^ 6) - 1 =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) -
        (1 + q ^ 2 / (1 - q ^ 2) - q ^ 6 / (1 - q ^ 6)) by ring]
  refine hasSum_of_odd_eq_zero (fun m ↦ by
    rw [uniqueLargestModThreeDistinctCount_two_mul_add_one, Nat.cast_zero, zero_mul]) ?_
  have h1 := hasSum_card_modThreeDistincts_aux_pow_two_mul hq
  have h2 := hasSum_ite_zero_or_not_dvd_three_pow_two_mul hq
  refine (h1.sub h2).congr_fun fun m ↦ ?_
  rw [natCast_uniqueLargestModThreeDistinctCount_two_mul 𝕜 m, modThreeDistincts_def]
  split_ifs with hm
  · simp [sub_mul]
  · simp

/-- Summability of `\sum_{n ≥ 0} \rho_3(n) q^n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem summable_uniqueLargestModThreeDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (uniqueLargestModThreeDistinctCount n : 𝕜) * q ^ n) :=
  (hasSum_uniqueLargestModThreeDistinctCount hq).summable

/-- Repaired analytic generating function for `\rho_3(n)` (`tsum` form) over any complete normed
field `𝕜` with `‖q‖ < 1`, including the constant correction `- 1`. -/
theorem tsum_uniqueLargestModThreeDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (uniqueLargestModThreeDistinctCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) -
        q ^ 2 / (1 - q ^ 2) + q ^ 6 / (1 - q ^ 6) - 1 :=
  (hasSum_uniqueLargestModThreeDistinctCount hq).tsum_eq

/-- Repaired analytic generating function for `\rho_6(n)` (`HasSum` form) over any complete normed
field `𝕜` with `‖q‖ < 1`, including the constant correction `- 1`. -/
theorem hasSum_uniqueLargestModSixCount {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (uniqueLargestModSixCount n : 𝕜) * q ^ n)
      (1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) -
        (q ^ 2 + q ^ 10) / (1 - q ^ 12) - 1) := by
  rw [sub_sub, add_comm ((q ^ 2 + q ^ 10) / (1 - q ^ 12)) 1]
  refine hasSum_of_odd_eq_zero (fun m ↦ by
    rw [uniqueLargestModSixCount_two_mul_add_one, Nat.cast_zero, zero_mul]) ?_
  have h1 := hasSum_card_modSixOneOrFive_pow_two_mul hq
  have h2 := hasSum_ite_zero_or_modSix_pow_two_mul hq
  refine (h1.sub h2).congr_fun fun m ↦ ?_
  rw [natCast_uniqueLargestModSixCount_two_mul 𝕜 m]
  split_ifs with hm
  · simp [sub_mul]
  · simp

/-- Summability of `\sum_{n ≥ 0} \rho_6(n) q^n` over any complete normed field `𝕜` with
`‖q‖ < 1`. -/
theorem summable_uniqueLargestModSixCount {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (uniqueLargestModSixCount n : 𝕜) * q ^ n) :=
  (hasSum_uniqueLargestModSixCount hq).summable

/-- Repaired analytic generating function for `\rho_6(n)` (`tsum` form) over any complete normed
field `𝕜` with `‖q‖ < 1`, including the constant correction `- 1`. -/
theorem tsum_uniqueLargestModSixCount {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (uniqueLargestModSixCount n : 𝕜) * q ^ n) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) -
        (q ^ 2 + q ^ 10) / (1 - q ^ 12) - 1 :=
  (hasSum_uniqueLargestModSixCount hq).tsum_eq

/-- Analytic Schur infinite-product identity on `‖q‖ < 1`:
`(-q^2; q^6)_∞ (-q^4; q^6)_∞ = 1 / ((q^2; q^{12})_∞ (q^{10}; q^{12})_∞)`. -/
theorem qPochhammerInf_modThree_eq_inv_modSix {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) *
        TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) := by
  rw [← tsum_card_modThreeDistincts_aux_pow_two_mul hq,
    ← tsum_card_modSixOneOrFive_pow_two_mul hq]
  exact tsum_congr fun m ↦ by
    rw [card_restricted_mod_three_inter_distincts_eq_card_modSixOneOrFive]

end AnalyticNormedField

section AnalyticReal

/-- Real generating function for `\rho(n)` on `|q| < 1`. -/
theorem tsum_real_uniqueLargestCount {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (uniqueLargestCount n : ℝ) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) - 1 / (1 - q ^ 2) :=
  tsum_uniqueLargestCount (by rwa [Real.norm_eq_abs])

/-- Real generating function for `\rho_d(n)` on `|q| < 1`. -/
theorem tsum_real_uniqueLargestDistinctCount {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (uniqueLargestDistinctCount n : ℝ) * q ^ n) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) - 1 / (1 - q ^ 2) :=
  tsum_uniqueLargestDistinctCount (by rwa [Real.norm_eq_abs])

/-- Real generating function for `\rho_o(n)` on `|q| < 1`. -/
theorem tsum_real_uniqueLargestOddCount {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (uniqueLargestOddCount n : ℝ) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) - q ^ 2 / (1 - q ^ 4) - 1 :=
  tsum_uniqueLargestOddCount (by rwa [Real.norm_eq_abs])

/-- Real generating function for `\rho_{od}(n)` on `|q| < 1`. -/
theorem tsum_real_uniqueLargestOddDistinctCount {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (uniqueLargestOddDistinctCount n : ℝ) * q ^ n) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4) - q ^ 2 / (1 - q ^ 4) - 1 :=
  tsum_uniqueLargestOddDistinctCount (by rwa [Real.norm_eq_abs])

/-- Repaired real generating function for `\rho_3(n)` on `|q| < 1`, with `- 1`. -/
theorem tsum_real_uniqueLargestModThreeDistinctCount {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (uniqueLargestModThreeDistinctCount n : ℝ) * q ^ n) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) -
        q ^ 2 / (1 - q ^ 2) + q ^ 6 / (1 - q ^ 6) - 1 :=
  tsum_uniqueLargestModThreeDistinctCount (by rwa [Real.norm_eq_abs])

/-- Repaired real generating function for `\rho_6(n)` on `|q| < 1`, with `- 1`. -/
theorem tsum_real_uniqueLargestModSixCount {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (uniqueLargestModSixCount n : ℝ) * q ^ n) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) -
        (q ^ 2 + q ^ 10) / (1 - q ^ 12) - 1 :=
  tsum_uniqueLargestModSixCount (by rwa [Real.norm_eq_abs])

end AnalyticReal

end Papers.arxiv_2506_11447
