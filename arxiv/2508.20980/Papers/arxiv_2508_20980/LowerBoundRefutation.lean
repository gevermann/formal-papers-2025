module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Mingzhe Chen, Shuangyang Li,
   Giuseppe Caire, "On Secrecy Capacity of Binary Beampointing Channels with Block Memory and
   Feedback", arXiv:2508.20980 (v1), https://arxiv.org/abs/2508.20980. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20980.Defs
public import Papers.arxiv_2508_20980.Converse

import PaperLib.InformationTheory.Coding.CoveringRate

/-!
# Counterexample and Disproof of the Claimed Secrecy Capacity Lower Bound

Formal refutation of the claimed secrecy capacity lower bound (`\label{thm:lower}`,
`main.tex:389-403`) in `arXiv:2508.20980v1` under all standing hypotheses ($K > 0$, $L \ge 2$,
$B \ge 0$), evaluated at the explicit counterexample $(K, L, B) = (2, 10, 1)$.

For $(K, L, B) = (2, 10, 1)$, the universal feedback secrecy converse yields
$C_s \le 1 - 1/2 + (\log_2 2)/10 = 3/5$, whereas the greedy parameters satisfy
$c_j = (1/2)^j$ (0-indexed) and $K - \sum_{k=0}^{j-1} c_k = 2 (1/2)^j$, giving
`outerBound 2 10 1 = 1` and `7 / 10 < innerBound 2 10 1`. Hence
`secrecyCapacity 2 10 1 < innerBound 2 10 1`, refuting the claimed lower bound under standard
Lean axioms.

## Main declarations

- `beamRem_two_one`, `beamCount_two_one`, `outerBoundTerm_two_one`, `outerBound_two_ten_one`.
- `seven_tenths_lt_innerBound_2_10_1`, `secrecyCapacity_2_10_1_le`.
- `secrecyCapacity_2_10_1_lt_innerBound`: strict violation at `(2, 10, 1)`.
- `not_thm_lower`: disproof of `innerBound K L B ≤ secrecyCapacity K L B` under all standing
  hypotheses (`0 < K`, `2 ≤ L`, `0 ≤ B`).
- `bbpSystem_2_10_1_nonvacuous`: standing-hypothesis non-vacuity witness at `(2, 10, 1)`.

## Source correspondence

In `main.tex` (`arXiv:2508.20980v1`):
- `\label{thm:lower}` (`main.tex:389-403`): refuted by `not_thm_lower` via
  `secrecyCapacity_2_10_1_lt_innerBound`.
-/

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2508_20980

public section

/-- Exact closed form for `beamRem 2 1 j`: $2 \cdot (1/2)^j$. -/
theorem beamRem_two_one (j : ℕ) : beamRem 2 1 j = 2 * (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero =>
    rw [beamRem_zero]
    norm_num
  | succ j ih =>
    rw [beamRem_succ, ih]
    have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hdiv : 2 * (1 / 2 : ℝ) ^ j / 2 = (1 / 2 : ℝ) ^ j := by ring
    rw [hdiv, min_eq_left hpow, pow_succ]
    ring

/-- Exact closed form for `beamCount 2 1 j`: $(1/2)^j$. -/
theorem beamCount_two_one (j : ℕ) : beamCount 2 1 j = (1 / 2 : ℝ) ^ j := by
  rw [beamCount_def, beamRem_two_one]
  have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hdiv : 2 * (1 / 2 : ℝ) ^ j / 2 = (1 / 2 : ℝ) ^ j := by ring
  rw [hdiv, min_eq_left hpow]

/-- Every outer-bound summand equals `1` when `K = 2` and `B = 1`. -/
theorem outerBoundTerm_two_one (j : ℕ) : outerBoundTerm 2 1 j = 1 := by
  rw [outerBoundTerm_def, beamCount_two_one, beamRem_two_one]
  simp only [Nat.cast_ofNat]
  have hpow_ne : (1 / 2 : ℝ) ^ j ≠ 0 := by positivity
  have hratio : (1 / 2 : ℝ) ^ j / (2 * (1 / 2 : ℝ) ^ j) = 1 / 2 := by
    field_simp
  rw [hratio, Real.qaryEntropyBase_two_half]
  ring

/-- The outer bound at `(K, L, B) = (2, 10, 1)` equals `1`. -/
theorem outerBound_two_ten_one : outerBound 2 10 1 = 1 := by
  rw [outerBound_def]
  simp only [outerBoundTerm_two_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Nat.cast_ofNat]
  norm_num

private lemma claimedEveTerm_two_one_le (j : ℕ) :
    claimedEveTerm 2 1 j ≤
      (1 / 2 : ℝ) ^ j + (if j = 0 then 0 else (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j - 1)) +
        ((j - 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ j := by
  rw [claimedEveTerm_def]
  have hpow_le : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 :=
    fun n ↦ pow_le_one₀ (by norm_num) (by norm_num)
  have ht1 : (beamRem 2 1 j / ((2 : ℕ) : ℝ)) *
      Real.qaryEntropyBase 2 (beamCount 2 1 j / ((2 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ j := by
    rw [beamRem_two_one, beamCount_two_one]
    simp only [Nat.cast_ofNat]
    have hcoeff : 2 * (1 / 2 : ℝ) ^ j / 2 = (1 / 2 : ℝ) ^ j := by ring
    have harg0 : 0 ≤ (1 / 2 : ℝ) ^ j / 2 := by positivity
    have harg1 : (1 / 2 : ℝ) ^ j / 2 ≤ 1 := by linarith [hpow_le j]
    have hH : Real.qaryEntropyBase 2 ((1 / 2 : ℝ) ^ j / 2) ≤ 1 :=
      Real.qaryEntropyBase_le_one (by decide) harg0 harg1
    rw [hcoeff]
    exact mul_le_of_le_one_right (by positivity) hH
  have ht2 : (if j = 0 then (0 : ℝ) else
      (beamCount 2 1 (j - 1) * beamRem 2 1 (j - 1) / ((2 : ℕ) : ℝ) ^ 2) *
        Real.qaryEntropyBase 2
          ((1 / 2 : ℝ) * (beamCount 2 1 (j - 1) / beamRem 2 1 (j - 1)))) ≤
      if j = 0 then 0 else (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j - 1) := by
    split_ifs with hj
    · exact le_rfl
    · rw [beamCount_two_one, beamRem_two_one]
      simp only [Nat.cast_ofNat]
      have hpow_ne : (1 / 2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
      have hratio : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (j - 1) / (2 * (1 / 2 : ℝ) ^ (j - 1))) =
          1 / 4 := by
        field_simp
        norm_num
      have hcoeff : (1 / 2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1)) / 2 ^ 2 =
          (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j - 1) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, pow_right_comm]
        ring
      have hH : Real.qaryEntropyBase 2 (1 / 4) ≤ 1 :=
        Real.qaryEntropyBase_le_one (by decide) (by norm_num) (by norm_num)
      rw [hratio, hcoeff]
      exact mul_le_of_le_one_right (by positivity) hH
  have ht3 : ∑ k ∈ Finset.Ico 1 (j - 1),
      (1 / ((2 : ℕ) : ℝ)) * (beamCount 2 1 k ^ 2 / ((2 : ℕ) : ℝ) ^ 2) *
        (1 / 2 : ℝ) ^ (2 * (j - k - 1) - 1) =
      ((j - 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ j := by
    have hterm : ∀ k ∈ Finset.Ico 1 (j - 1),
        (1 / ((2 : ℕ) : ℝ)) * (beamCount 2 1 k ^ 2 / ((2 : ℕ) : ℝ) ^ 2) *
          (1 / 2 : ℝ) ^ (2 * (j - k - 1) - 1) = (1 / 4 : ℝ) ^ j := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hkj : k + 2 ≤ j := by omega
      rw [beamCount_two_one]
      simp only [Nat.cast_ofNat]
      calc (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ k) ^ 2 / 2 ^ 2) *
            (1 / 2 : ℝ) ^ (2 * (j - k - 1) - 1)
          = (1 / 2 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ (k * 2) * (1 / 2 : ℝ) ^ 2 *
              (1 / 2 : ℝ) ^ (2 * (j - k - 1) - 1) := by
            rw [← pow_mul]
            ring
        _ = (1 / 2 : ℝ) ^ (1 + k * 2 + 2 + (2 * (j - k - 1) - 1)) := by
            simp only [← pow_add]
        _ = (1 / 2 : ℝ) ^ (2 * j) := by
            congr 1
            omega
        _ = (1 / 4 : ℝ) ^ j := by
            rw [pow_mul]
            norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show j - 1 - 1 = j - 2 by omega]
  linarith

/-- At `(K, L, B) = (2, 10, 1)`, the claimed lower bound strictly exceeds `7 / 10`. -/
theorem seven_tenths_lt_innerBound_2_10_1 : (7 / 10 : ℝ) < innerBound 2 10 1 := by
  rw [innerBound_def]
  simp_rw [innerBoundTerm_def, outerBoundTerm_two_one]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsum_le : ∑ j ∈ Finset.range 10, claimedEveTerm 2 1 j ≤
      ∑ j ∈ Finset.range 10,
        ((1 / 2 : ℝ) ^ j + (if j = 0 then 0 else (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j - 1)) +
          ((j - 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ j) :=
    Finset.sum_le_sum fun j _ ↦ claimedEveTerm_two_one_le j
  have hsum_num : ∑ j ∈ Finset.range 10,
      ((1 / 2 : ℝ) ^ j + (if j = 0 then (0 : ℝ) else (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j - 1)) +
        ((j - 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ j) < 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
  have hsum_lt : ∑ j ∈ Finset.range 10, claimedEveTerm 2 1 j < 3 :=
    hsum_le.trans_lt hsum_num
  have h10 : ((10 : ℕ) : ℝ) = 10 := by norm_num
  rw [h10]
  linarith

/-- By the universal feedback converse, `secrecyCapacity 2 10 1 ≤ 3 / 5`. -/
theorem secrecyCapacity_2_10_1_le : secrecyCapacity 2 10 1 ≤ (3 / 5 : ℝ) := by
  have h := secrecyCapacity_le_one_sub_inv_add_logb (K := 2) (L := 10) (B := 1)
    (by decide) (by decide) (by norm_num)
  have hlog : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat, Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  have hrhs : 1 - 1 / ((2 : ℕ) : ℝ) + (1 : ℝ) / ((10 : ℕ) : ℝ) = (3 / 5 : ℝ) := by norm_num
  rw [hlog, hrhs] at h
  exact h

/-- Explicit counterexample: at `(K, L, B) = (2, 10, 1)`, the secrecy capacity is strictly
smaller than the claimed lower bound. -/
theorem secrecyCapacity_2_10_1_lt_innerBound :
    secrecyCapacity 2 10 1 < innerBound 2 10 1 := by
  linarith [secrecyCapacity_2_10_1_le, seven_tenths_lt_innerBound_2_10_1]

/-- Refutation of the claimed secrecy capacity lower bound (`\label{thm:lower}`,
`main.tex:389-403`) under all standing hypotheses ($K > 0$, $L \ge 2$, $B \ge 0$). -/
theorem not_thm_lower :
    ¬ (∀ K L : ℕ, ∀ B : ℝ, 0 < K → 2 ≤ L → 0 ≤ B →
      innerBound K L B ≤ secrecyCapacity K L B) := by
  intro h
  have hle := h 2 10 1 (by decide) (by decide) (by norm_num)
  exact not_lt_of_ge hle secrecyCapacity_2_10_1_lt_innerBound

/-- Standing-hypothesis non-vacuity witness at the counterexample parameters `(2, 10, 1)`:
all standing parameter hypotheses hold, `AllowedInput 2 1` is non-trivially inhabited by
inputs of weight `0` and `1`, rate `0` is achievable, `0 ≤ secrecyCapacity 2 10 1`,
`outerBound 2 10 1 = 1`, and `7 / 10 < innerBound 2 10 1`. -/
theorem bbpSystem_2_10_1_nonvacuous :
    ∃ x₀ x₁ : AllowedInput 2 1,
      0 < (2 : ℕ) ∧ 2 ≤ (10 : ℕ) ∧ (0 : ℝ) ≤ 1 ∧
        bbpCost x₀.1 = 0 ∧ bbpCost x₁.1 = 1 ∧
        IsAchievableSecrecyRate 2 10 1 0 ∧
        0 ≤ secrecyCapacity 2 10 1 ∧
        outerBound 2 10 1 = 1 ∧
        (7 / 10 : ℝ) < innerBound 2 10 1 := by
  refine ⟨zeroAllowedInput 2 (by norm_num), ⟨oneHotBeam (0 : Fin 2), by simp⟩,
    by decide, by decide, by norm_num, by simp [zeroAllowedInput_def], by simp,
    isAchievableSecrecyRate_zero (by decide) (by decide) (by norm_num), ?_,
    outerBound_two_ten_one, seven_tenths_lt_innerBound_2_10_1⟩
  rw [secrecyCapacity_def]
  exact le_csSup (bddAbove_isAchievableSecrecyRate (by decide) (by decide) (by norm_num))
    (isAchievableSecrecyRate_zero (by decide) (by decide) (by norm_num))

end

end Papers.arxiv_2508_20980

end
