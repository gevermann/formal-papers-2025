module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.GreedyApproxFamily
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A (Part 2a): Auxiliary Lemmas for Greedy LZSE Maximality

This module constructs the exact greedy LZSE factorization `greedyApproxFact m` of size
`2 * m ^ 2 - 3 * m + 9` for `m ≥ 3` via the structural slot classification `GreedySlot` /
`classifyGreedy`, and establishes the two structural impossibility lemmas used in the proof that
`greedyApproxFact m` is greedy:

- `no_all_true_concat_len_pow_add_one`: no range of all-`true` earlier factors has total length
  `2 ^ j + 1` for `2 ≤ j < m` (except `j = m - 1` strictly after `gEnd1 m`).
- `prefix_true_pow_Ai_slot`: any earlier factor range matching a prefix of
  `true ^ p ++ A_c ++ true :: rest` of length `> p` must contain a `gStart c`, `g3A8 c`, or
  `gMidOdd c j'` factor with exact preceding all-`true` length.
-/

namespace Papers.arxiv_2506_20107

public section

/-! ## Exact Greedy LZSE Factorization of `approxString m` (`m ≥ 3`) via `GreedySlot` -/

/-- Starting factor index of group `i = 1` (`2m + 5`) in `greedyApproxFact m`. -/
abbrev gBase0 (m : ℕ) : ℕ := 2 * m + 5
/-- Final factor index of group `i = 1` (`4m + 2`) in `greedyApproxFact m`. -/
abbrev gEnd1 (m : ℕ) : ℕ := 4 * m + 2
/-- Starting factor index of group `i = 2` (`4m + 3`) in `greedyApproxFact m`. -/
abbrev gBase2 (m : ℕ) : ℕ := 4 * m + 3
/-- Number of greedy factors (`2m - 3`) in each group `2 ≤ i < m`. -/
abbrev gGrpLen (m : ℕ) : ℕ := 2 * m - 3
/-- Total number of greedy factors in `greedyApproxFact m` (`2m^2 - 3m + 9` for `m ≥ 3`). -/
abbrev gTotalLen (m : ℕ) : ℕ := 2 * m + 5 + (2 * m - 2) + (m - 2) * (2 * m - 3)

private theorem gTotalLen_eq {m : ℕ} (hm : 3 ≤ m) :
    gTotalLen m = 2 * m ^ 2 - 3 * m + 9 := by
  unfold gTotalLen
  zify [show 2 ≤ 2 * m by omega, show 2 ≤ m by omega, show 3 ≤ 2 * m by omega,
    show 3 * m ≤ 2 * m ^ 2 by nlinarith]
  ring

/-- Structural slot classification for every factor index `k < gTotalLen m` (`m ≥ 3`). -/
inductive GreedySlot
  | a0
  | a1
  | aPow (k : ℕ)
  | b0
  | b1
  | bPow (e : ℕ)
  | bEnd
  | gStart (i : ℕ)
  | g3B (i : ℕ)
  | g3A8 (i : ℕ)
  | gMidOdd (i j : ℕ)
  | gMidEven (i j : ℕ)
  | g1End
  | gEnd (i : ℕ)

/-- Maps factor index `k < gTotalLen m` to its structural slot in `greedyApproxFact m`. -/
@[expose] def classifyGreedy (m k : ℕ) : GreedySlot :=
  if k = 0 then .a0
  else if k = 1 then .a1
  else if k ≤ m + 1 then .aPow k
  else if k = m + 2 then .b0
  else if k = m + 3 then .b1
  else if k ≤ 2 * m + 3 then .bPow (k - m - 3)
  else if k = 2 * m + 4 then .bEnd
  else if k ≤ gEnd1 m then
    let off := k - gBase0 m
    if off = 0 then .gStart 1
    else if off = 2 * m - 3 then .g1End
    else if off % 2 = 1 then .gMidOdd 1 (off / 2 + 2)
    else .gMidEven 1 (off / 2 + 1)
  else
    let gIdx := (k - gBase2 m) / gGrpLen m
    let i := gIdx + 2
    let off := (k - gBase2 m) % gGrpLen m
    if off = 0 then .gStart i
    else if off = 2 * m - 4 then .gEnd i
    else if gIdx ≥ 1 ∧ off = 1 then .g3B i
    else if gIdx ≥ 1 ∧ off = 2 then .g3A8 i
    else if off % 2 = 1 then .gMidOdd i (off / 2 + 2)
    else .gMidEven i (off / 2 + 1)

theorem classifyGreedy_b0 (m : ℕ) : classifyGreedy m (m + 2) = .b0 := by
  unfold classifyGreedy
  simp only [show ¬ m + 2 = 0 by omega, show ¬ m + 2 = 1 by omega,
    show ¬ m + 2 ≤ m + 1 by omega, ite_false, ite_true]

theorem classifyGreedy_bPow_max {m : ℕ} (hm : 1 ≤ m) :
    classifyGreedy m (2 * m + 3) = .bPow m := by
  unfold classifyGreedy
  simp only [show ¬ 2 * m + 3 = 0 by omega, show ¬ 2 * m + 3 = 1 by omega,
    show ¬ 2 * m + 3 ≤ m + 1 by omega, show ¬ 2 * m + 3 = m + 2 by omega,
    show ¬ 2 * m + 3 = m + 3 by omega, le_rfl, show 2 * m + 3 - m - 3 = m by omega,
    ite_false, ite_true]

theorem classifyGreedy_bEnd (m : ℕ) : classifyGreedy m (2 * m + 4) = .bEnd := by
  unfold classifyGreedy
  simp only [show ¬ 2 * m + 4 = 0 by omega, show ¬ 2 * m + 4 = 1 by omega,
    show ¬ 2 * m + 4 ≤ m + 1 by omega, show ¬ 2 * m + 4 = m + 2 by omega,
    show ¬ 2 * m + 4 = m + 3 by omega, show ¬ 2 * m + 4 ≤ 2 * m + 3 by omega,
    ite_false, ite_true]

/-- Starting factor index of group `i` (`1 ≤ i < m`) in `greedyApproxFact m`. -/
@[expose] def gGrpBase (m i : ℕ) : ℕ :=
  if i = 1 then gBase0 m else gBase2 m + (i - 2) * gGrpLen m

theorem gGrpBase_ge {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : 2 * m + 5 ≤ gGrpBase m i := by
  unfold gGrpBase gBase0 gBase2; split_ifs <;> omega

@[simp] theorem gGrpBase_one (m : ℕ) : gGrpBase m 1 = gBase0 m := rfl

@[simp] theorem gGrpBase_two (m : ℕ) : gGrpBase m 2 = gBase2 m := by
  unfold gGrpBase; simp

theorem gGrpBase_of_ne_one (m : ℕ) {i : ℕ} (hi : i ≠ 1) :
    gGrpBase m i = gBase2 m + (i - 2) * gGrpLen m := by
  unfold gGrpBase; simp [hi]

theorem bEnd_lt_gTotalLen (m : ℕ) : 2 * m + 4 < gTotalLen m := by
  unfold gTotalLen; omega

theorem gBase0_gt_bEnd (m : ℕ) : 2 * m + 4 < gBase0 m := by
  unfold gBase0; omega

theorem gBase0_lt_gTotalLen {m : ℕ} (hm : 3 ≤ m) : gBase0 m < gTotalLen m := by
  unfold gBase0 gTotalLen; omega

theorem gBase0_le_gEnd1 {m : ℕ} (hm : 3 ≤ m) : gBase0 m ≤ gEnd1 m := by
  unfold gBase0 gEnd1; omega

theorem gGrpBase_one_add_end {m : ℕ} (hm : 3 ≤ m) : gGrpBase m 1 + (2 * m - 3) = gEnd1 m := by
  unfold gGrpBase gBase0 gEnd1; simp; omega

theorem gEnd1_add_one_eq_gGrpBase_two (m : ℕ) : gEnd1 m + 1 = gGrpBase m 2 := by
  unfold gEnd1 gGrpBase gBase2; simp

theorem gGrpBase_pred_end {m i : ℕ} (hm : 3 ≤ m) (hi : 3 ≤ i) :
    gGrpBase m i - 1 = gGrpBase m (i - 1) + (2 * m - 4) := by
  unfold gGrpBase gBase2 gGrpLen
  simp only [show ¬ i = 1 by omega, show ¬ i - 1 = 1 by omega, ite_false]
  have hmul : (i - 1 - 2 + 1) * (2 * m - 3) =
      (i - 1 - 2) * (2 * m - 3) + (2 * m - 3) := by ring
  rw [show i - 2 = i - 1 - 2 + 1 by omega, hmul]; omega

theorem gGrpBase_succ_eq {m i : ℕ} (hm : 3 ≤ m) (hi : 2 ≤ i) :
    gGrpBase m i + (2 * m - 4) + 1 = gGrpBase m (i + 1) := by
  unfold gGrpBase gBase2 gGrpLen
  simp only [show ¬ i = 1 by omega, show ¬ i + 1 = 1 by omega, ite_false]
  have hmul : (i - 2 + 1) * (2 * m - 3) = (i - 2) * (2 * m - 3) + (2 * m - 3) := by ring
  rw [show i + 1 - 2 = i - 2 + 1 by omega, hmul]; omega

theorem gGrpBase_last_eq_gTotalLen {m i : ℕ} (hm : 3 ≤ m) (hlast : i + 1 = m) :
    gGrpBase m i + (2 * m - 4) + 1 = gTotalLen m := by
  unfold gGrpBase gBase2 gGrpLen gTotalLen
  simp only [show ¬ i = 1 by omega, ite_false]
  have hmul : (i - 2 + 1) * (2 * m - 3) = (i - 2) * (2 * m - 3) + (2 * m - 3) := by ring
  rw [show m - 2 = i - 2 + 1 by omega, hmul]; omega

/-- Explicit `LZSEFactor` assigned to slot `s` at position `k` of `greedyApproxFact m`. -/
@[expose] def slotFactor (m k : ℕ) : GreedySlot → LZSEFactor Bool
  | .a0 => .char false
  | .a1 => .copy 0 0
  | .aPow _ => .copy 0 (k - 1)
  | .b0 => .char true
  | .b1 => .copy (m + 2) (m + 2)
  | .bPow _ => .copy (m + 2) (k - 1)
  | .bEnd => .copy (m + 2) (m + 2)
  | .gStart i => .copy (m - i + 2) (m + 4)
  | .g3B _ => .copy (m + 2) (m + 2)
  | .g3A8 i => .copy (m - i + 2) (m + 5)
  | .gMidOdd _ _ => .copy (k - 2) (k - 1)
  | .gMidEven _ j => .copy (m + 3 + j) (m + 3 + j)
  | .g1End => .copy (m + 2) (m + 2)
  | .gEnd _ => .copy (gEnd1 m - 1) (gEnd1 m)

/-- Expanded string produced by slot `s` in `greedyApproxFact m`. -/
@[expose] def slotStr (m : ℕ) : GreedySlot → List Bool
  | .a0 => [false]
  | .a1 => [false]
  | .aPow k => List.replicate (2 ^ (k - 1)) false
  | .b0 => [true]
  | .b1 => [true]
  | .bPow e => List.replicate (2 ^ e) true
  | .bEnd => [true]
  | .gStart i => approxAi m i ++ List.replicate 4 true
  | .g3B _ => [true]
  | .g3A8 i => approxAi m i ++ List.replicate 8 true
  | .gMidOdd i j => [true] ++ approxAi m i ++ List.replicate (2 ^ j) true
  | .gMidEven _ j => List.replicate (2 ^ j) true
  | .g1End => [true]
  | .gEnd _ => List.replicate (2 ^ (m - 1) + 1) true

@[simp] theorem slotStr_a0 (m : ℕ) : slotStr m .a0 = [false] := rfl
@[simp] theorem slotStr_a1 (m : ℕ) : slotStr m .a1 = [false] := rfl
@[simp] theorem slotStr_aPow (m k : ℕ) :
    slotStr m (.aPow k) = List.replicate (2 ^ (k - 1)) false := rfl
@[simp] theorem slotStr_b0 (m : ℕ) : slotStr m .b0 = [true] := rfl
@[simp] theorem slotStr_b1 (m : ℕ) : slotStr m .b1 = [true] := rfl
@[simp] theorem slotStr_bPow (m e : ℕ) :
    slotStr m (.bPow e) = List.replicate (2 ^ e) true := rfl
@[simp] theorem slotStr_bEnd (m : ℕ) : slotStr m .bEnd = [true] := rfl
@[simp] theorem slotStr_gStart (m i : ℕ) :
    slotStr m (.gStart i) = approxAi m i ++ List.replicate 4 true := rfl
@[simp] theorem slotStr_g3B (m i : ℕ) : slotStr m (.g3B i) = [true] := rfl
@[simp] theorem slotStr_g3A8 (m i : ℕ) :
    slotStr m (.g3A8 i) = approxAi m i ++ List.replicate 8 true := rfl
@[simp] theorem slotStr_gMidOdd (m i j : ℕ) :
    slotStr m (.gMidOdd i j) = [true] ++ approxAi m i ++ List.replicate (2 ^ j) true := rfl
@[simp] theorem slotStr_gMidEven (m i j : ℕ) :
    slotStr m (.gMidEven i j) = List.replicate (2 ^ j) true := rfl
@[simp] theorem slotStr_g1End (m : ℕ) : slotStr m .g1End = [true] := rfl
@[simp] theorem slotStr_gEnd (m i : ℕ) :
    slotStr m (.gEnd i) = List.replicate (2 ^ (m - 1) + 1) true := rfl

/-- Exact index characterization of every `classifyGreedy m k` branch for `k < gTotalLen m`. -/
theorem classifyGreedy_spec {m k : ℕ} (hm : 3 ≤ m) (hk : k < gTotalLen m) :
    match classifyGreedy m k with
    | .a0 => k = 0
    | .a1 => k = 1
    | .aPow k' => k' = k ∧ 2 ≤ k ∧ k ≤ m + 1
    | .b0 => k = m + 2
    | .b1 => k = m + 3
    | .bPow e => k = m + 3 + e ∧ 1 ≤ e ∧ e ≤ m
    | .bEnd => k = 2 * m + 4
    | .gStart i => 1 ≤ i ∧ i < m ∧ k = gGrpBase m i
    | .g3B i => 3 ≤ i ∧ i < m ∧ k = gGrpBase m i + 1
    | .g3A8 i => 3 ≤ i ∧ i < m ∧ k = gGrpBase m i + 2
    | .gMidOdd i j => 1 ≤ i ∧ i < m ∧ 2 ≤ j ∧ j < m ∧ (i ≥ 3 → 3 ≤ j) ∧
        k = gGrpBase m i + (2 * j - 3)
    | .gMidEven i j => 1 ≤ i ∧ i < m ∧ 2 ≤ j ∧ j < m ∧ (i ≥ 2 → j < m - 1) ∧
        (i ≥ 3 → 3 ≤ j) ∧ k = gGrpBase m i + (2 * j - 2)
    | .g1End => k = gEnd1 m
    | .gEnd i => 2 ≤ i ∧ i < m ∧ k = gGrpBase m i + (2 * m - 4) := by
  unfold classifyGreedy
  by_cases h0 : k = 0
  · simp only [h0, ite_true]
  · simp only [h0, ite_false]
    by_cases h1 : k = 1
    · simp only [h1, ite_true]
    · simp only [h1, ite_false]
      by_cases h2 : k ≤ m + 1
      · simp only [h2, ite_true]; exact ⟨trivial, by omega, trivial⟩
      · simp only [h2, ite_false]
        by_cases h3 : k = m + 2
        · simp only [h3, ite_true]
        · simp only [h3, ite_false]
          by_cases h4 : k = m + 3
          · simp only [h4, ite_true]
          · simp only [h4, ite_false]
            by_cases h5 : k ≤ 2 * m + 3
            · simp only [h5, ite_true]; exact ⟨by omega, by omega, by omega⟩
            · simp only [h5, ite_false]
              by_cases h6 : k = 2 * m + 4
              · simp only [h6, ite_true]
              · simp only [h6, ite_false]
                by_cases h7 : k ≤ gEnd1 m
                · simp only [h7, ite_true]
                  have hge : 2 * m + 5 ≤ k := by omega
                  have hle : k ≤ 4 * m + 2 := h7
                  generalize hoff_eq : k - gBase0 m = off
                  have hoff_val : off = k - (2 * m + 5) := hoff_eq.symm
                  have hoff : off ≤ 2 * m - 3 := by omega
                  have hgb1 : gGrpBase m 1 = 2 * m + 5 := by simp [gGrpBase, gBase0]
                  by_cases ho0 : off = 0
                  · simp only [ho0, ite_true]; exact ⟨le_rfl, by omega, by rw [hgb1]; omega⟩
                  · simp only [ho0, ite_false]
                    by_cases hoEnd : off = 2 * m - 3
                    · simp only [hoEnd, ite_true]; unfold gEnd1; omega
                    · simp only [hoEnd, ite_false]
                      by_cases hoOdd : off % 2 = 1
                      · simp only [hoOdd, ite_true]
                        refine ⟨le_rfl, by omega, by omega, by omega, by omega, ?_⟩
                        rw [hgb1]; omega
                      · simp only [hoOdd, ite_false]
                        refine ⟨le_rfl, by omega, by omega, by omega, by omega, by omega, ?_⟩
                        rw [hgb1]; omega
                · simp only [h7, ite_false]
                  have hlt_mul : k - gBase2 m < gGrpLen m * (m - 2) := by
                    rw [Nat.mul_comm]
                    unfold gBase2 gGrpLen gTotalLen gEnd1 at *; omega
                  have hg_lt : (k - gBase2 m) / gGrpLen m < m - 2 := Nat.div_lt_of_lt_mul hlt_mul
                  have hoff_lt : (k - gBase2 m) % gGrpLen m < 2 * m - 3 :=
                    Nat.mod_lt _ (by unfold gGrpLen; omega)
                  have hdiv : k - gBase2 m = gGrpLen m * ((k - gBase2 m) / gGrpLen m) +
                      (k - gBase2 m) % gGrpLen m := (Nat.div_add_mod _ _).symm
                  generalize (k - gBase2 m) / gGrpLen m = gIdx at hg_lt hdiv ⊢
                  generalize (k - gBase2 m) % gGrpLen m = off at hoff_lt hdiv ⊢
                  have hbase_eq : gGrpBase m (gIdx + 2) = gBase2 m + gIdx * gGrpLen m := by
                    unfold gGrpBase
                    simp only [show ¬ gIdx + 2 = 1 by omega, ite_false, Nat.add_sub_cancel]
                  have hmul_comm : gGrpLen m * gIdx = gIdx * gGrpLen m := Nat.mul_comm _ _
                  have hk_decomp : k = gGrpBase m (gIdx + 2) + off := by
                    rw [hbase_eq]; unfold gEnd1 gBase2 at *; omega
                  by_cases ho0 : off = 0
                  · simp only [ho0, ite_true]; exact ⟨by omega, by omega, by omega⟩
                  · simp only [ho0, ite_false]
                    by_cases hoEnd : off = 2 * m - 4
                    · simp only [hoEnd, ite_true]; exact ⟨by omega, by omega, by omega⟩
                    · simp only [hoEnd, ite_false]
                      by_cases hg1 : gIdx ≥ 1 ∧ off = 1
                      · simp only [hg1, ite_true]; exact ⟨by omega, by omega, by omega⟩
                      · simp only [hg1, ite_false]
                        by_cases hg2 : gIdx ≥ 1 ∧ off = 2
                        · simp only [hg2]; exact ⟨by omega, by omega, by omega⟩
                        · simp only [hg2, ite_false]
                          by_cases hoOdd : off % 2 = 1
                          · simp only [hoOdd, ite_true]
                            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
                          · simp only [hoOdd, ite_false]
                            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
                              by omega⟩

/-- Any phase-2 slot (`gStart`, `g3B`, `g3A8`, `gMidOdd`, `gMidEven`, `g1End`, `gEnd`) occurs at
index `≥ 2 * m + 5`. -/
theorem classifyGreedy_ge_of_ge_bEnd {m t : ℕ} (hm : 3 ≤ m) (ht : t < gTotalLen m) :
    match classifyGreedy m t with
    | .a0 | .a1 | .aPow _ | .b0 | .b1 | .bPow _ | .bEnd => True
    | _ => 2 * m + 5 ≤ t := by
  have hsp := classifyGreedy_spec hm ht
  cases hcl : classifyGreedy m t with
  | a0 | a1 | aPow _ | b0 | b1 | bPow _ | bEnd => trivial
  | gStart i | g3B i | g3A8 i | gEnd i =>
    rw [hcl] at hsp; have := gGrpBase_ge (by omega : 1 ≤ m) i; omega
  | gMidOdd i j | gMidEven i j =>
    rw [hcl] at hsp; have := gGrpBase_ge (by omega : 1 ≤ m) i; omega
  | g1End => rw [hcl] at hsp; unfold gEnd1 at hsp; omega

/-- Fast inverse lookup of `classifyGreedy` on any group-`i` offset (`1 ≤ i < m`). -/
theorem classifyGreedy_group {m i off : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (him : i < m)
    (hoff : off < if i = 1 then 2 * m - 2 else 2 * m - 3) :
    classifyGreedy m (gGrpBase m i + off) =
      if off = 0 then .gStart i
      else if i = 1 ∧ off = 2 * m - 3 then .g1End
      else if i ≥ 2 ∧ off = 2 * m - 4 then .gEnd i
      else if i ≥ 3 ∧ off = 1 then .g3B i
      else if i ≥ 3 ∧ off = 2 then .g3A8 i
      else if off % 2 = 1 then .gMidOdd i (off / 2 + 2)
      else .gMidEven i (off / 2 + 1) := by
  by_cases hi1' : i = 1
  · subst hi1'
    simp only [ite_true] at hoff
    simp only [gGrpBase, ite_true]
    unfold classifyGreedy
    simp only [gBase0, gEnd1,
      show ¬ 2 * m + 5 + off = 0 by omega, show ¬ 2 * m + 5 + off = 1 by omega,
      show ¬ 2 * m + 5 + off ≤ m + 1 by omega, show ¬ 2 * m + 5 + off = m + 2 by omega,
      show ¬ 2 * m + 5 + off = m + 3 by omega, show ¬ 2 * m + 5 + off ≤ 2 * m + 3 by omega,
      show ¬ 2 * m + 5 + off = 2 * m + 4 by omega, show 2 * m + 5 + off ≤ 4 * m + 2 by omega,
      Nat.add_sub_cancel_left, show ¬ (1 : ℕ) ≥ 2 by omega, show ¬ (1 : ℕ) ≥ 3 by omega,
      false_and, true_and, ite_false, ite_true]
  · simp only [hi1', ite_false] at hoff
    simp only [gGrpBase, hi1', ite_false]
    unfold classifyGreedy
    have hdiv : (gBase2 m + (i - 2) * gGrpLen m + off - gBase2 m) / gGrpLen m = i - 2 := by
      have hcomm : (i - 2) * gGrpLen m = gGrpLen m * (i - 2) := Nat.mul_comm _ _
      rw [show gBase2 m + (i - 2) * gGrpLen m + off - gBase2 m = off + gGrpLen m * (i - 2) by
        omega,
        Nat.add_mul_div_left _ _ (by unfold gGrpLen; omega),
        Nat.div_eq_of_lt (by unfold gGrpLen; omega), Nat.zero_add]
    have hmod : (gBase2 m + (i - 2) * gGrpLen m + off - gBase2 m) % gGrpLen m = off := by
      have hcomm : (i - 2) * gGrpLen m = gGrpLen m * (i - 2) := Nat.mul_comm _ _
      rw [show gBase2 m + (i - 2) * gGrpLen m + off - gBase2 m = off + gGrpLen m * (i - 2) by
        omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by unfold gGrpLen; omega)]
    simp only [show ¬ gBase2 m + (i - 2) * gGrpLen m + off = 0 by unfold gBase2; omega,
      show ¬ gBase2 m + (i - 2) * gGrpLen m + off = 1 by unfold gBase2; omega,
      show ¬ gBase2 m + (i - 2) * gGrpLen m + off ≤ m + 1 by unfold gBase2; omega,
      show ¬ gBase2 m + (i - 2) * gGrpLen m + off = m + 2 by unfold gBase2; omega,
      show ¬ gBase2 m + (i - 2) * gGrpLen m + off = m + 3 by unfold gBase2; omega,
      show ¬ gBase2 m + (i - 2) * gGrpLen m + off ≤ 2 * m + 3 by unfold gBase2; omega,
      show ¬ gBase2 m + (i - 2) * gGrpLen m + off = 2 * m + 4 by unfold gBase2; omega,
      show ¬ gBase2 m + (i - 2) * gGrpLen m + off ≤ gEnd1 m by unfold gEnd1 gBase2; omega,
      hdiv, hmod, show i - 2 + 2 = i by omega, false_and,
      show i ≥ 2 by omega, true_and, show (i - 2 ≥ 1) ↔ (i ≥ 3) by omega, ite_false]

theorem gGrpBase_lt_gTotalLen {m i off : ℕ} (hm : 3 ≤ m) (hi1 : 1 ≤ i) (him : i < m)
    (hoff : off < if i = 1 then 2 * m - 2 else 2 * m - 3) :
    gGrpBase m i + off < gTotalLen m := by
  by_cases hi1' : i = 1
  · subst hi1'; simp only [ite_true, gGrpBase] at hoff ⊢; unfold gBase0 gTotalLen; omega
  · simp only [hi1', ite_false, gGrpBase] at hoff ⊢; unfold gBase2 gGrpLen gTotalLen
    have hmul : (i - 2 + 1) * (2 * m - 3) ≤ (m - 2) * (2 * m - 3) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul' : (i - 2 + 1) * (2 * m - 3) = (i - 2) * (2 * m - 3) + (2 * m - 3) := by ring
    omega

/-- Explicit greedy LZSE factorization of `approxString m` for `m ≥ 3`, of exact size
`2 * m ^ 2 - 3 * m + 9`. -/
def greedyApproxFact (m : ℕ) : LZSEFactorization Bool where
  factors :=
    if 3 ≤ m then
      List.ofFn fun k : Fin (gTotalLen m) ↦ slotFactor m k.1 (classifyGreedy m k.1)
    else []
  valid := by
    intro k hk
    by_cases hm : 3 ≤ m
    · simp only [hm, ↓reduceIte, List.length_ofFn] at hk
      simp only [hm, ↓reduceIte, List.getElem_ofFn]
      have hsp := classifyGreedy_spec hm hk
      cases hcl : classifyGreedy m k with
      | a0 => simp only [slotFactor]
      | a1 => rw [hcl] at hsp; simp only [slotFactor]; exact ⟨le_rfl, by omega⟩
      | aPow _ => rw [hcl] at hsp; simp only [slotFactor]; exact ⟨Nat.zero_le _, by omega⟩
      | b0 => simp only [slotFactor]
      | b1 => rw [hcl] at hsp; simp only [slotFactor]; exact ⟨le_rfl, by omega⟩
      | bPow _ => rw [hcl] at hsp; simp only [slotFactor]; exact ⟨by omega, by omega⟩
      | bEnd => rw [hcl] at hsp; simp only [slotFactor]; exact ⟨le_rfl, by omega⟩
      | gStart i =>
        rw [hcl] at hsp; simp only [slotFactor]
        rcases hsp with ⟨hi1, him, rfl⟩
        unfold gGrpBase gBase0 gBase2; split_ifs <;> exact ⟨by omega, by omega⟩
      | g3B i =>
        rw [hcl] at hsp; simp only [slotFactor]
        rcases hsp with ⟨hi3, him, rfl⟩
        unfold gGrpBase gBase2; simp only [show ¬ i = 1 by omega, ite_false]
        exact ⟨le_rfl, by omega⟩
      | g3A8 i =>
        rw [hcl] at hsp; simp only [slotFactor]
        rcases hsp with ⟨hi3, him, rfl⟩
        unfold gGrpBase gBase2; simp only [show ¬ i = 1 by omega, ite_false]
        exact ⟨by omega, by omega⟩
      | gMidOdd i j =>
        rw [hcl] at hsp; simp only [slotFactor]
        rcases hsp with ⟨hi1, him, hj2, hjm, _, rfl⟩
        unfold gGrpBase gBase0 gBase2; split_ifs <;> exact ⟨by omega, by omega⟩
      | gMidEven i j =>
        rw [hcl] at hsp; simp only [slotFactor]
        rcases hsp with ⟨hi1, him, hj2, hjm, _, _, rfl⟩
        unfold gGrpBase gBase0 gBase2; split_ifs <;> exact ⟨le_rfl, by omega⟩
      | g1End =>
        rw [hcl] at hsp; simp only [slotFactor]
        unfold gEnd1 at hsp; exact ⟨le_rfl, by omega⟩
      | gEnd i =>
        rw [hcl] at hsp; simp only [slotFactor]
        rcases hsp with ⟨hi2, him, rfl⟩
        unfold gGrpBase gBase2 gEnd1; simp only [show ¬ i = 1 by omega, ite_false]
        exact ⟨by omega, by omega⟩
    · simp only [hm, ↓reduceIte, List.length_nil] at hk; omega

theorem greedyApproxFact_size_eq {m : ℕ} (hm : 3 ≤ m) :
    (greedyApproxFact m).size = gTotalLen m := by
  simp only [LZSEFactorization.size_eq_length_factors, greedyApproxFact, hm, ↓reduceIte,
    List.length_ofFn]

theorem greedyApproxFact_getElem {m k : ℕ} (hm : 3 ≤ m) (hk : k < (greedyApproxFact m).size) :
    (greedyApproxFact m).factors[k]'hk = slotFactor m k (classifyGreedy m k) := by
  simp only [greedyApproxFact, hm, ↓reduceIte, List.getElem_ofFn]

theorem greedyApproxFact_size {m : ℕ} (hm : 3 ≤ m) :
    (greedyApproxFact m).size = 2 * m ^ 2 - 3 * m + 9 := by
  rw [greedyApproxFact_size_eq hm]
  exact gTotalLen_eq hm

theorem greedyApproxFact_factorStr {m : ℕ} (hm : 3 ≤ m) :
    ∀ k, k < (greedyApproxFact m).size →
      (greedyApproxFact m).factorStr k = slotStr m (classifyGreedy m k) := by
  have hsz : (greedyApproxFact m).size = gTotalLen m := by
    simp only [LZSEFactorization.size_eq_length_factors, greedyApproxFact, hm, ↓reduceIte,
      List.length_ofFn]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hk_tot : k < gTotalLen m := hsz ▸ hk
    have hget : (greedyApproxFact m).factors[k]'hk = slotFactor m k (classifyGreedy m k) := by
      simp only [greedyApproxFact, hm, ↓reduceIte, List.getElem_ofFn]
    have hA_len : ∀ t, t ≤ m + 1 → t < k →
        (greedyApproxFact m).factorStr t =
          List.replicate (if t = 0 then 1 else 2 ^ (t - 1)) false := by
      intro t ht htk
      rw [ih t htk (by omega)]
      have hsp := classifyGreedy_spec hm (k := t) (by omega)
      have hge := classifyGreedy_ge_of_ge_bEnd hm (t := t) (by omega)
      cases hcl : classifyGreedy m t <;> rw [hcl] at hsp hge
      · simp [slotStr, hsp]
      · simp [slotStr, hsp]
      · simp only [slotStr, show ¬ t = 0 by omega, ite_false]; rw [hsp.1]
      all_goals omega
    have hB_len : ∀ t, m + 2 ≤ t → t ≤ 2 * m + 3 → t < k →
        (greedyApproxFact m).factorStr t =
          List.replicate (if t = m + 2 then 1 else 2 ^ (t - m - 3)) true := by
      intro t ht1 ht2 htk
      rw [ih t htk (by omega)]
      have hsp := classifyGreedy_spec hm (k := t) (by omega)
      have hge := classifyGreedy_ge_of_ge_bEnd hm (t := t) (by omega)
      cases hcl : classifyGreedy m t with
      | b0 => rw [hcl] at hsp; simp [slotStr, hsp]
      | b1 => rw [hcl] at hsp; simp [slotStr, hsp]
      | bPow e =>
        rw [hcl] at hsp
        simp only [slotStr, show ¬ t = m + 2 by omega, ite_false]; congr 2; omega
      | _ => rw [hcl] at hsp hge; omega
    have hAi_copy : ∀ i, 1 ≤ i → i < m → m + 1 < k →
        (greedyApproxFact m).concatRange (m - i + 2) (m + 1) = approxAi m i := by
      intro i hi1 him hmk
      rw [concatRange_replicate (greedyApproxFact m) false (by omega)
        (fun t ↦ if t = 0 then 1 else 2 ^ (t - 1)) (fun t _ ht2 ↦ hA_len t ht2 (by omega))]
      change List.replicate _ false = List.replicate (2 ^ (m + 1) - 2 ^ (m - i + 1)) false
      congr 1
      have hcongr : ∑ t ∈ Finset.Icc (m - i + 2) (m + 1), (if t = 0 then 1 else 2 ^ (t - 1)) =
          ∑ t ∈ Finset.Icc (m - i + 2) (m + 1), 2 ^ (t - 1) :=
        Finset.sum_congr rfl fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht; simp only [show ¬ t = 0 by omega, ite_false]
      rw [hcongr, sum_Icc_pow_two_sub (m - i + 2) (m + 1) (by omega) (by omega),
        show m - i + 2 - 1 = m - i + 1 by omega]
    have hB_pref : ∀ r, m + 3 ≤ r → r ≤ 2 * m + 3 → r < k →
        (greedyApproxFact m).concatRange (m + 2) r = List.replicate (2 ^ (r - m - 2)) true := by
      intro r hr1 hr2 hrk
      rw [concatRange_replicate (greedyApproxFact m) true (by omega)
        (fun t ↦ if t = m + 2 then 1 else 2 ^ (t - m - 3))
        (fun t ht1 ht2 ↦ hB_len t ht1 (by omega) (by omega))]
      congr 1
      have hIcc : Finset.Icc (m + 2) r = insert (m + 2) (Finset.Icc (m + 3) r) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      simp only [↓reduceIte]
      have hsum : ∑ t ∈ Finset.Icc (m + 3) r, (if t = m + 2 then 1 else 2 ^ (t - m - 3)) =
          ∑ s ∈ Finset.range (r - m - 2), 2 ^ s := by
        refine Finset.sum_nbij (fun t ↦ t - (m + 3)) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
        · intro a ha b hb hab; dsimp only at hab
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
        · intro s hs; simp only [Finset.mem_coe, Finset.mem_range] at hs
          exact ⟨m + 3 + s, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by dsimp; omega⟩
        · intro t ht; simp only [Finset.mem_Icc] at ht
          simp only [show ¬ t = m + 2 by omega, ite_false]
          rw [show t - m - 3 = t - (m + 3) by omega]
      rw [hsum, sum_pow_two_range]
      have : 1 ≤ 2 ^ (r - m - 2) := Nat.one_le_pow _ 2 (by omega)
      omega
    have hsp := classifyGreedy_spec hm hk_tot
    cases hcl : classifyGreedy m k <;> rw [hcl] at hsp hget <;>
      simp only [slotFactor, slotStr] at hget ⊢
    · exact (greedyApproxFact m).factorStr_char hk hget
    · rw [(greedyApproxFact m).factorStr_copy hk hget, LZSEFactorization.concatRange_self,
        hA_len 0 (by omega) (by omega)]; rfl
    · rw [(greedyApproxFact m).factorStr_copy hk hget,
        concatRange_replicate (greedyApproxFact m) false (Nat.zero_le _)
          (fun t ↦ if t = 0 then 1 else 2 ^ (t - 1)) (fun t _ htr ↦ hA_len t (by omega) (by omega))]
      have hIcc : Finset.Icc 0 (k - 1) = insert 0 (Finset.Icc 1 (k - 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      simp only [↓reduceIte]
      have hcongr : ∑ t ∈ Finset.Icc 1 (k - 1), (if t = 0 then 1 else 2 ^ (t - 1)) =
          ∑ t ∈ Finset.Icc 1 (k - 1), 2 ^ (t - 1) :=
        Finset.sum_congr rfl fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht; simp only [show ¬ t = 0 by omega, ite_false]
      rw [hcongr, sum_Icc_pow_two_sub 1 (k - 1) le_rfl (by omega)]
      have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
      simp only [Nat.sub_self, pow_zero, hsp.1]; congr 1; omega
    · exact (greedyApproxFact m).factorStr_char hk hget
    · rw [(greedyApproxFact m).factorStr_copy hk hget, LZSEFactorization.concatRange_self,
        hB_len (m + 2) le_rfl (by omega) (by omega)]; simp
    · rw [(greedyApproxFact m).factorStr_copy hk hget,
        hB_pref (k - 1) (by omega) (by omega) (by omega)]; congr 2; omega
    · rw [(greedyApproxFact m).factorStr_copy hk hget, LZSEFactorization.concatRange_self,
        hB_len (m + 2) le_rfl (by omega) (by omega)]; simp
    · rcases hsp with ⟨hi1, him, hk_eq⟩
      have hmk : m + 4 < k := by rw [hk_eq]; unfold gGrpBase gBase0 gBase2; split_ifs <;> omega
      rw [(greedyApproxFact m).factorStr_copy hk hget,
        concatRange_split (greedyApproxFact m) (mid := m + 1) (by omega) (by omega),
        hAi_copy _ hi1 him (by omega), hB_pref (m + 4) (by omega) (by omega) hmk,
        show m + 4 - m - 2 = 2 by omega]; rfl
    · rcases hsp with ⟨hi3, him, hk_eq⟩
      have hmk : m + 2 < k := by rw [hk_eq]; unfold gGrpBase gBase2; split_ifs <;> omega
      rw [(greedyApproxFact m).factorStr_copy hk hget, LZSEFactorization.concatRange_self,
        hB_len (m + 2) le_rfl (by omega) hmk]; simp
    · rcases hsp with ⟨hi3, him, hk_eq⟩
      have hmk : m + 5 < k := by rw [hk_eq]; unfold gGrpBase gBase2; split_ifs <;> omega
      rw [(greedyApproxFact m).factorStr_copy hk hget,
        concatRange_split (greedyApproxFact m) (mid := m + 1) (by omega) (by omega),
        hAi_copy _ (by omega) him (by omega), hB_pref (m + 5) (by omega) (by omega) hmk,
        show m + 5 - m - 2 = 3 by omega]; rfl
    · rename_i i j
      rcases hsp with ⟨hi1, him, hj2, hjm, hi3j, hk_eq⟩
      have hk2_pos : 2 ≤ k := by rw [hk_eq]; unfold gGrpBase gBase0 gBase2; split_ifs <;> omega
      rw [(greedyApproxFact m).factorStr_copy hk hget,
        concatRange_cons (greedyApproxFact m) (by omega),
        show k - 2 + 1 = k - 1 by omega, LZSEFactorization.concatRange_self,
        ih (k - 2) (by omega) (by omega), ih (k - 1) (by omega) (by omega)]
      by_cases hbase : j = 2
      · subst hbase
        have hi12 : i = 1 ∨ i = 2 := by omega
        have hk1_cl : classifyGreedy m (k - 1) = .gStart i := by
          have : k - 1 = gGrpBase m i + 0 := by omega
          rw [this, classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]; simp
        have hk2_str : slotStr m (classifyGreedy m (k - 2)) = [true] := by
          rcases hi12 with rfl | rfl
          · have hk2 : k - 2 = 2 * m + 4 := by
              rw [hk_eq]; unfold gGrpBase gBase0; simp
            rw [hk2]; unfold classifyGreedy
            simp only [show ¬ 2 * m + 4 = 0 by omega, show ¬ 2 * m + 4 = 1 by omega,
              show ¬ 2 * m + 4 ≤ m + 1 by omega, show ¬ 2 * m + 4 = m + 2 by omega,
              show ¬ 2 * m + 4 = m + 3 by omega, show ¬ 2 * m + 4 ≤ 2 * m + 3 by omega,
              ite_false, ite_true, slotStr]
          · have hk2 : k - 2 = gGrpBase m 1 + (2 * m - 3) := by
              rw [hk_eq]; unfold gGrpBase gBase0 gBase2; simp; omega
            rw [hk2, classifyGreedy_group hm le_rfl (by omega) (by simp; omega)]
            simp only [show ¬ 2 * m - 3 = 0 by omega, true_and, ite_false, ite_true, slotStr]
        rw [hk2_str, hk1_cl, slotStr, List.append_assoc]; rfl
      · by_cases hbase3 : i ≥ 3 ∧ j = 3
        · rcases hbase3 with ⟨hi3, rfl⟩
          have hk2 : k - 2 = gGrpBase m i + 1 := by omega
          have hk1 : k - 1 = gGrpBase m i + 2 := by omega
          rw [hk2, hk1,
            classifyGreedy_group hm hi1 him (by split_ifs <;> omega),
            classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
          simp only [show ¬ (1 : ℕ) = 0 by omega, show ¬ (2 : ℕ) = 0 by omega,
            show ¬ i = 1 by omega, show ¬ (1 : ℕ) = 2 * m - 4 by omega,
            show ¬ (2 : ℕ) = 2 * m - 4 by omega, hi3,
            show ¬ (2 : ℕ) = 1 by omega, false_and, and_false, and_self, ite_false, ite_true,
            slotStr, List.append_assoc]; rfl
        · have hk2 : k - 2 = gGrpBase m i + (2 * j - 5) := by omega
          have hk1 : k - 1 = gGrpBase m i + (2 * j - 4) := by omega
          rw [hk2, hk1,
            classifyGreedy_group hm hi1 him (by split_ifs <;> omega),
            classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
          simp only [show ¬ 2 * j - 5 = 0 by omega, show ¬ 2 * j - 4 = 0 by omega,
            show ¬ (i = 1 ∧ 2 * j - 5 = 2 * m - 3) by omega,
            show ¬ (i = 1 ∧ 2 * j - 4 = 2 * m - 3) by omega,
            show ¬ (i ≥ 2 ∧ 2 * j - 5 = 2 * m - 4) by omega,
            show ¬ (i ≥ 2 ∧ 2 * j - 4 = 2 * m - 4) by omega,
            show ¬ (i ≥ 3 ∧ 2 * j - 5 = 1) by omega, show ¬ (i ≥ 3 ∧ 2 * j - 4 = 1) by omega,
            show ¬ (i ≥ 3 ∧ 2 * j - 5 = 2) by omega, show ¬ (i ≥ 3 ∧ 2 * j - 4 = 2) by omega,
            show (2 * j - 5) % 2 = 1 by omega, show ¬ (2 * j - 4) % 2 = 1 by omega,
            ite_false, ite_true, slotStr, List.append_assoc, ← List.replicate_add]
          congr 2; congr 1
          rw [show (2 * j - 5) / 2 + 2 = j - 1 by omega, show (2 * j - 4) / 2 + 1 = j - 1 by omega]
          have hp : 2 ^ j = 2 ^ (j - 1) + 2 ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, Nat.pow_succ, Nat.mul_two]
          omega
    · rename_i i j
      rcases hsp with ⟨hi1, him, hj2, hjm, _, _, hk_eq⟩
      have hlt : m + 3 + j < k := by rw [hk_eq]; unfold gGrpBase gBase0 gBase2; split_ifs <;> omega
      rw [(greedyApproxFact m).factorStr_copy hk hget, LZSEFactorization.concatRange_self,
        hB_len (m + 3 + j) (by omega) (by omega) hlt]
      simp only [show ¬ m + 3 + j = m + 2 by omega, ite_false]; congr 2; omega
    · rw [(greedyApproxFact m).factorStr_copy hk hget, LZSEFactorization.concatRange_self,
        hB_len (m + 2) le_rfl (by omega) (by unfold gEnd1 at hsp; omega)]; simp
    · rcases hsp with ⟨hi2, him, hk_eq⟩
      have hgt : gEnd1 m < k := by rw [hk_eq]; unfold gGrpBase gBase2 gEnd1; split_ifs <;> omega
      rw [(greedyApproxFact m).factorStr_copy hk hget,
        concatRange_cons (greedyApproxFact m) (by unfold gEnd1; omega),
        show gEnd1 m - 1 + 1 = gEnd1 m by unfold gEnd1; omega,
        LZSEFactorization.concatRange_self,
        ih (gEnd1 m - 1) (by omega) (by omega), ih (gEnd1 m) (by omega) (by omega)]
      have h1 : gEnd1 m - 1 = gGrpBase m 1 + (2 * m - 4) := by
        unfold gGrpBase gBase0 gEnd1; simp; omega
      have h2 : gEnd1 m = gGrpBase m 1 + (2 * m - 3) := by
        unfold gGrpBase gBase0 gEnd1; simp; omega
      rw [h1, h2,
        classifyGreedy_group hm le_rfl (by omega) (by simp; omega),
        classifyGreedy_group hm le_rfl (by omega) (by simp; omega)]
      simp only [show ¬ 2 * m - 4 = 0 by omega, show ¬ 2 * m - 3 = 0 by omega,
        show ¬ 2 * m - 4 = 2 * m - 3 by omega, true_and,
        show ¬ (1 : ℕ) ≥ 2 by omega, show ¬ (1 : ℕ) ≥ 3 by omega, false_and,
        show ¬ (2 * m - 4) % 2 = 1 by omega, ite_false, ite_true, slotStr]
      rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
      congr 1; rw [show (2 * m - 4) / 2 + 1 = m - 1 by omega]

theorem greedyApproxFact_factorStr_group {m i off : ℕ} (hm : 3 ≤ m)
    (hi1 : 1 ≤ i) (him : i < m)
    (hoff : off < if i = 1 then 2 * m - 2 else 2 * m - 3) :
    (greedyApproxFact m).factorStr (gGrpBase m i + off) =
      slotStr m (classifyGreedy m (gGrpBase m i + off)) := by
  have hsz : (greedyApproxFact m).size = gTotalLen m := by
    simp only [LZSEFactorization.size_eq_length_factors, greedyApproxFact, hm, ↓reduceIte,
      List.length_ofFn]
  exact greedyApproxFact_factorStr hm _ (hsz ▸ gGrpBase_lt_gTotalLen hm hi1 him hoff)

theorem greedyApproxFact_expand {m : ℕ} (hm : 3 ≤ m) :
    (greedyApproxFact m).expand = approxString m := by
  have hsz : (greedyApproxFact m).size = gTotalLen m := by
    simp only [LZSEFactorization.size_eq_length_factors, greedyApproxFact, hm, ↓reduceIte,
      List.length_ofFn]
  have hcr : (greedyApproxFact m).expand =
      (greedyApproxFact m).concatRange 0 (m + 1) ++
      (greedyApproxFact m).concatRange (m + 2) (2 * m + 4) ++
      (greedyApproxFact m).concatRange (gBase0 m) (gEnd1 m) ++
      (greedyApproxFact m).concatRange (gBase2 m) (gTotalLen m - 1) := by
    have h1 := expand_drop_posL_eq_concatRange (greedyApproxFact m) (k := 0)
      (by rw [hsz]; unfold gTotalLen; omega)
    rw [LZSEFactorization.posL_zero, List.drop_zero, hsz] at h1
    have hgt : gEnd1 m < gTotalLen m - 1 := by
      unfold gEnd1 gTotalLen
      have : 1 ≤ (m - 2) * (2 * m - 3) := Nat.mul_pos (by omega) (by omega)
      omega
    rw [h1,
      concatRange_split (greedyApproxFact m) (l := 0) (mid := m + 1) (Nat.zero_le _)
        (by unfold gEnd1 at hgt; omega),
      show m + 1 + 1 = m + 2 by omega,
      concatRange_split (greedyApproxFact m) (l := m + 2) (mid := 2 * m + 4) (by omega)
        (by unfold gEnd1 at hgt; omega),
      show 2 * m + 4 + 1 = gBase0 m by unfold gBase0; omega,
      concatRange_split (greedyApproxFact m) (l := gBase0 m) (mid := gEnd1 m)
        (by unfold gBase0 gEnd1; omega) hgt,
      show gEnd1 m + 1 = gBase2 m by unfold gEnd1 gBase2; omega,
      List.append_assoc, List.append_assoc]
  rw [hcr]
  have hA : (greedyApproxFact m).concatRange 0 (m + 1) = approxA m := by
    rw [concatRange_replicate (greedyApproxFact m) false (Nat.zero_le _)
      (fun t ↦ if t = 0 then 1 else 2 ^ (t - 1)) (fun t _ ht2 ↦ by
        rw [greedyApproxFact_factorStr hm t (by rw [hsz]; unfold gTotalLen; omega)]
        have hsp := classifyGreedy_spec hm (k := t) (by unfold gTotalLen; omega)
        have hge := classifyGreedy_ge_of_ge_bEnd hm (t := t) (by unfold gTotalLen; omega)
        cases hcl : classifyGreedy m t <;> rw [hcl] at hsp hge
        · simp [slotStr, hsp]
        · simp [slotStr, hsp]
        · simp only [slotStr, show ¬ t = 0 by omega, ite_false]; rw [hsp.1]
        all_goals omega)]
    change List.replicate _ false = List.replicate (2 ^ (m + 1)) false; congr 1
    have hIcc : Finset.Icc 0 (m + 1) = insert 0 (Finset.Icc 1 (m + 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [↓reduceIte]
    have hcongr : ∑ t ∈ Finset.Icc 1 (m + 1), (if t = 0 then 1 else 2 ^ (t - 1)) =
        ∑ t ∈ Finset.Icc 1 (m + 1), 2 ^ (t - 1) :=
      Finset.sum_congr rfl fun t ht ↦ by
        simp only [Finset.mem_Icc] at ht; simp only [show ¬ t = 0 by omega, ite_false]
    rw [hcongr, sum_Icc_pow_two_sub 1 (m + 1) le_rfl (by omega)]
    have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by omega)
    simp only [Nat.sub_self, pow_zero]; omega
  have hB : (greedyApproxFact m).concatRange (m + 2) (2 * m + 4) = approxB m := by
    rw [concatRange_replicate (greedyApproxFact m) true (by omega)
      (fun t ↦ if t = m + 2 ∨ t = 2 * m + 4 then 1 else 2 ^ (t - m - 3)) (fun t ht1 ht2 ↦ by
        rw [greedyApproxFact_factorStr hm t (by rw [hsz]; unfold gTotalLen; omega)]
        have hsp := classifyGreedy_spec hm (k := t) (by unfold gTotalLen; omega)
        have hge := classifyGreedy_ge_of_ge_bEnd hm (t := t) (by unfold gTotalLen; omega)
        cases hcl : classifyGreedy m t with
        | b0 => rw [hcl] at hsp; simp [slotStr, hsp]
        | b1 => rw [hcl] at hsp; simp [slotStr, hsp]
        | bPow e =>
          rw [hcl] at hsp
          simp only [slotStr, show ¬ (t = m + 2 ∨ t = 2 * m + 4) by omega, ite_false]
          congr 2; omega
        | bEnd => rw [hcl] at hsp; simp [slotStr, hsp]
        | _ => rw [hcl] at hsp hge; omega)]
    change List.replicate _ true = List.replicate (2 ^ (m + 1) + 1) true; congr 1
    have hIcc : Finset.Icc (m + 2) (2 * m + 4) =
        insert (m + 2) (insert (2 * m + 4) (Finset.Icc (m + 3) (2 * m + 3))) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [true_or, or_true, ↓reduceIte]
    have hsum : ∑ t ∈ Finset.Icc (m + 3) (2 * m + 3),
        (if t = m + 2 ∨ t = 2 * m + 4 then 1 else 2 ^ (t - m - 3)) =
        ∑ s ∈ Finset.range (m + 1), 2 ^ s := by
      refine Finset.sum_nbij (fun t ↦ t - (m + 3)) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
      · intro a ha b hb hab; dsimp only at hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        omega
      · intro s hs; simp only [Finset.mem_coe, Finset.mem_range] at hs
        exact ⟨m + 3 + s, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp; omega⟩
      · intro t ht; simp only [Finset.mem_Icc] at ht
        simp only [show ¬ (t = m + 2 ∨ t = 2 * m + 4) by omega, ite_false]
        rw [show t - m - 3 = t - (m + 3) by omega]
    rw [hsum, sum_pow_two_range]
    have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by omega)
    omega
  have hGroup : ∀ i, 1 ≤ i → i < m →
      (greedyApproxFact m).concatRange (gGrpBase m i)
        (gGrpBase m i + (if i = 1 then 2 * m - 3 else 2 * m - 4)) = approxGroup m i := by
    intro i hi1 him
    have hind : ∀ r, 1 ≤ r → r ≤ (if i = 1 then m - 1 else m - 2) →
        (greedyApproxFact m).concatRange (gGrpBase m i) (gGrpBase m i + (2 * r - 2)) ++ [true] =
        ((List.range r).map fun j' ↦ approxBlock m i (j' + 1)).flatten := by
      intro r hr1
      induction r with
      | zero => omega
      | succ r ih =>
        intro hr
        by_cases hr0 : r = 0
        · subst hr0
          simp only [Nat.zero_add, show 2 * 1 - 2 = 0 by omega, Nat.add_zero,
            LZSEFactorization.concatRange_self, List.range_one, List.map_singleton,
            List.flatten_singleton]
          rw [← Nat.add_zero (gGrpBase m i),
            greedyApproxFact_factorStr_group hm hi1 him (by split_ifs <;> omega),
            classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
          simp only [↓reduceIte, slotStr, List.append_assoc,
            show [true] = List.replicate 1 true from rfl, ← List.replicate_add]; rfl
        · have hprev := ih (by omega) (by omega)
          rw [show gGrpBase m i + (2 * (r + 1) - 2) = (gGrpBase m i + (2 * r - 2)) + 2 by omega,
            concatRange_split (greedyApproxFact m) (l := gGrpBase m i)
              (mid := gGrpBase m i + (2 * r - 2)) (by omega) (by omega),
            concatRange_cons (greedyApproxFact m) (l := gGrpBase m i + (2 * r - 2) + 1) (by omega),
            show gGrpBase m i + (2 * r - 2) + 1 + 1 = gGrpBase m i + (2 * r) by omega,
            show gGrpBase m i + (2 * r - 2) + 1 = gGrpBase m i + (2 * r - 1) by omega,
            LZSEFactorization.concatRange_self,
            greedyApproxFact_factorStr_group hm hi1 him (by split_ifs at hr ⊢ <;> omega),
            greedyApproxFact_factorStr_group hm hi1 him (by split_ifs at hr ⊢ <;> omega),
            classifyGreedy_group hm hi1 him (by split_ifs at hr ⊢ <;> omega),
            classifyGreedy_group hm hi1 him (by split_ifs at hr ⊢ <;> omega),
            List.range_succ, List.map_append, List.map_singleton,
            List.flatten_append, List.flatten_singleton, ← hprev]
          change _ = _ ++ (approxAi m i ++ List.replicate (2 ^ (r + 1 + 1) + 1) true)
          by_cases h3 : i ≥ 3 ∧ r = 1
          · rcases h3 with ⟨hi3, rfl⟩
            simp only [show ¬ 2 * 1 - 1 = 0 by omega, show ¬ 2 * 1 = 0 by omega,
              show ¬ i = 1 by omega, show ¬ 2 * 1 - 1 = 2 * m - 4 by omega,
              show ¬ 2 * 1 = 2 * m - 4 by omega, hi3, show 2 * 1 - 1 = 1 by omega,
              show ¬ (2 : ℕ) = 1 by omega, show 2 * 1 = 2 by omega, false_and, and_false,
              and_self, ite_false, ite_true, slotStr, List.append_assoc,
              show [true] = List.replicate 1 true from rfl, ← List.replicate_add]; rfl
          · simp only [show ¬ 2 * r - 1 = 0 by omega, show ¬ 2 * r = 0 by omega,
              show ¬ (i = 1 ∧ 2 * r - 1 = 2 * m - 3) by split_ifs at hr <;> omega,
              show ¬ (i = 1 ∧ 2 * r = 2 * m - 3) by split_ifs at hr <;> omega,
              show ¬ (i ≥ 2 ∧ 2 * r - 1 = 2 * m - 4) by split_ifs at hr <;> omega,
              show ¬ (i ≥ 2 ∧ 2 * r = 2 * m - 4) by split_ifs at hr <;> omega,
              show ¬ (i ≥ 3 ∧ 2 * r - 1 = 1) by omega, show ¬ (i ≥ 3 ∧ 2 * r = 1) by omega,
              show ¬ (i ≥ 3 ∧ 2 * r - 1 = 2) by omega, show ¬ (i ≥ 3 ∧ 2 * r = 2) by omega,
              show (2 * r - 1) % 2 = 1 by omega, show ¬ (2 * r) % 2 = 1 by omega,
              ite_false, ite_true, slotStr, List.append_assoc]
            congr 2
            rw [show (2 * r - 1) / 2 + 2 = r + 1 by omega, show (2 * r) / 2 + 1 = r + 1 by omega,
              show [true] = List.replicate 1 true from rfl, ← List.replicate_add,
              ← List.replicate_add]
            congr 2
            have hp : 2 ^ (r + 1 + 1) = 2 ^ (r + 1) + 2 ^ (r + 1) := by
              rw [Nat.pow_succ, Nat.mul_two]
            omega
    by_cases hi1' : i = 1
    · subst hi1'
      simp only [ite_true]
      rw [show gGrpBase m 1 + (2 * m - 3) = (gGrpBase m 1 + (2 * (m - 1) - 2)) + 1 by omega,
        (greedyApproxFact m).concatRange_succ (by omega),
        show gGrpBase m 1 + (2 * (m - 1) - 2) + 1 = gGrpBase m 1 + (2 * m - 3) by omega,
        greedyApproxFact_factorStr_group hm le_rfl him (by simp; omega),
        classifyGreedy_group hm le_rfl him (by simp; omega)]
      simp only [show ¬ 2 * m - 3 = 0 by omega, true_and, ite_false, ite_true, slotStr]
      exact hind (m - 1) (by omega) (by simp)
    · simp only [hi1', ite_false]
      have hprev := hind (m - 2) (by omega) (by simp [hi1'])
      rw [show gGrpBase m i + (2 * m - 4) = (gGrpBase m i + (2 * (m - 2) - 2)) + 2 by omega,
        concatRange_split (greedyApproxFact m) (l := gGrpBase m i)
          (mid := gGrpBase m i + (2 * (m - 2) - 2)) (by omega) (by omega),
        concatRange_cons (greedyApproxFact m) (l := gGrpBase m i + (2 * (m - 2) - 2) + 1)
          (by omega),
        show gGrpBase m i + (2 * (m - 2) - 2) + 1 + 1 = gGrpBase m i + (2 * m - 4) by omega,
        show gGrpBase m i + (2 * (m - 2) - 2) + 1 = gGrpBase m i + (2 * m - 5) by omega,
        LZSEFactorization.concatRange_self,
        greedyApproxFact_factorStr_group hm hi1 him (by simp [hi1']; omega),
        greedyApproxFact_factorStr_group hm hi1 him (by simp [hi1']; omega),
        classifyGreedy_group hm hi1 him (by simp [hi1']; omega),
        classifyGreedy_group hm hi1 him (by simp [hi1']; omega)]
      simp only [show ¬ 2 * m - 5 = 0 by omega, show ¬ 2 * m - 4 = 0 by omega, hi1', false_and,
        show i ≥ 2 by omega, true_and, show ¬ 2 * m - 5 = 2 * m - 4 by omega,
        show ¬ (i ≥ 3 ∧ 2 * m - 5 = 1) by omega, show ¬ (i ≥ 3 ∧ 2 * m - 5 = 2) by omega,
        show (2 * m - 5) % 2 = 1 by omega, ite_false, ite_true, slotStr]
      change _ = ((List.range (m - 1)).map fun j' ↦ approxBlock m i (j' + 1)).flatten
      rw [show m - 1 = (m - 2) + 1 by omega, List.range_succ, List.map_append, List.map_singleton,
        List.flatten_append, List.flatten_singleton, ← hprev]
      change _ = _ ++ (approxAi m i ++ List.replicate (2 ^ (m - 2 + 1 + 1) + 1) true)
      simp only [List.append_assoc]; congr 2
      rw [show (2 * m - 5) / 2 + 2 = m - 1 by omega, ← List.replicate_add]
      congr 2
      have hp : 2 ^ (m - 2 + 1 + 1) = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        rw [show m - 2 + 1 + 1 = (m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_two]
      omega
  have hG1 : (greedyApproxFact m).concatRange (gBase0 m) (gEnd1 m) = approxGroup m 1 := by
    have h1 := hGroup 1 le_rfl (by omega)
    simpa only [gGrpBase, ite_true, show gBase0 m + (2 * m - 3) = gEnd1 m by
      unfold gBase0 gEnd1; omega] using h1
  have hRest : (greedyApproxFact m).concatRange (gBase2 m) (gTotalLen m - 1) =
      ((List.range (m - 2)).map fun gIdx ↦ approxGroup m (gIdx + 2)).flatten := by
    have hind : ∀ r, 1 ≤ r → r ≤ m - 2 →
        (greedyApproxFact m).concatRange (gBase2 m) (gBase2 m + r * gGrpLen m - 1) =
        ((List.range r).map fun gIdx ↦ approxGroup m (gIdx + 2)).flatten := by
      intro r hr1
      induction r with
      | zero => omega
      | succ r ih =>
        intro hr
        by_cases hr0 : r = 0
        · subst hr0
          simp only [Nat.zero_add, Nat.one_mul, List.range_one, List.map_singleton,
            List.flatten_singleton]
          have h2 := hGroup 2 (by omega) (by omega)
          simpa only [gGrpBase, show ¬ (2 : ℕ) = 1 by omega, ite_false, Nat.sub_self,
            Nat.zero_mul, Nat.add_zero, show gBase2 m + gGrpLen m - 1 =
              gBase2 m + (2 * m - 4) by unfold gBase2 gGrpLen; omega] using h2
        · have hrp : 1 ≤ r * gGrpLen m := Nat.mul_pos (by omega) (by unfold gGrpLen; omega)
          have hmul : (r + 1) * gGrpLen m = r * gGrpLen m + gGrpLen m := by ring
          have hlt : gBase2 m + r * gGrpLen m - 1 < gBase2 m + (r + 1) * gGrpLen m - 1 := by
            unfold gGrpLen at *; omega
          rw [concatRange_split (greedyApproxFact m) (mid := gBase2 m + r * gGrpLen m - 1)
            (by omega) hlt, ih (by omega) (by omega), List.range_succ, List.map_append,
            List.map_singleton, List.flatten_append, List.flatten_singleton]
          congr 1
          have h2 := hGroup (r + 2) (by omega) (by omega)
          simpa only [gGrpBase, show ¬ r + 2 = 1 by omega, ite_false, Nat.add_sub_cancel,
            show gBase2 m + r * gGrpLen m - 1 + 1 = gBase2 m + r * gGrpLen m by omega,
            show gBase2 m + (r + 1) * gGrpLen m - 1 = gBase2 m + r * gGrpLen m + (2 * m - 4) by
              unfold gGrpLen at *; omega] using h2
    rw [show gTotalLen m - 1 = gBase2 m + (m - 2) * gGrpLen m - 1 by
      unfold gTotalLen gBase2 gGrpLen; omega]
    exact hind (m - 2) (by omega) le_rfl
  rw [hA, hB, hG1, hRest]
  change _ = approxA m ++ approxB m ++ ((List.range (m - 1)).map fun i' ↦ approxGroup m (i' +
    1)).flatten
  rw [show m - 1 = 1 + (m - 2) by omega, List.range_add, List.map_append, List.flatten_append]
  simp only [List.range_one, List.map_singleton, List.flatten_singleton, Nat.zero_add,
    List.map_map, Function.comp_def, show ∀ x, 1 + x + 1 = x + 2 by intro; omega,
    List.append_assoc]


/-! ## Structural Impossibility Lemmas for Greedy Maximality -/

/-- No range `l ≤ r < k` of all-`true` factors in `greedyApproxFact m` can have length `2^j + 1`
(`2 ≤ j < m`), except when `j = m - 1` and `k > gEnd1 m`. -/
theorem no_all_true_concat_len_pow_add_one {m k j l r : ℕ} (hm : 3 ≤ m)
    (hk : k < (greedyApproxFact m).size) (hj2 : 2 ≤ j) (hjm : j < m)
    (hlr : l ≤ r) (hrk : r < k) (hguard : j = m - 1 → k ≤ gEnd1 m)
    (hall : ∀ t, l ≤ t → t ≤ r → ∀ c ∈ (greedyApproxFact m).factorStr t, c = true)
    (hlen : ((greedyApproxFact m).concatRange l r).length = 2 ^ j + 1) : False := by
  have hsz : (greedyApproxFact m).size = gTotalLen m := greedyApproxFact_size_eq hm
  have h2m4_lt : 2 * m + 4 < gTotalLen m := by unfold gTotalLen; omega
  have h4 : 4 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hj2)
  have hpow_odd : (2 ^ j + 1) % 2 = 1 := by
    rw [show j = (j - 1) + 1 by omega, Nat.pow_succ]; omega
  -- Every all-`true` factor in `[l, r]` is `b0`/`b1`/`bPow`/`bEnd`/`g3B`/`gMidEven`/`g1End`/`gEnd`.
  have hall_slot : ∀ t, l ≤ t → t ≤ r →
      match classifyGreedy m t with
      | .b0 | .b1 | .bPow _ | .bEnd | .g3B _ | .gMidEven _ _ | .g1End | .gEnd _ => True
      | _ => False := by
    intro t ht1 ht2
    have hT := hall t ht1 ht2
    have hsp := classifyGreedy_spec hm (k := t) (by omega)
    have hft := greedyApproxFact_factorStr hm t (by omega)
    cases hcl : classifyGreedy m t <;> rw [hcl] at hsp hft
    · exact Bool.false_ne_true (hT false (by rw [hft]; simp [slotStr]))
    · exact Bool.false_ne_true (hT false (by rw [hft]; simp [slotStr]))
    · exact Bool.false_ne_true (hT false (by
        rw [hft, slotStr]; exact List.mem_replicate.mpr ⟨by positivity, rfl⟩))
    · trivial
    · trivial
    · trivial
    · trivial
    · exact Bool.false_ne_true (hT false (by
        rw [hft, slotStr]; exact false_mem_approxAi_append hsp.1 hsp.2.1 _))
    · trivial
    · exact Bool.false_ne_true (hT false (by
        rw [hft, slotStr]; exact false_mem_approxAi_append (by omega) hsp.2.1 _))
    · exact Bool.false_ne_true (hT false (by
        rw [hft, slotStr, List.append_assoc]
        exact List.mem_append_right _ (false_mem_approxAi_append hsp.1 hsp.2.1 _)))
    · trivial
    · trivial
    · trivial
  have hl_ge : m + 2 ≤ l := by
    have hs := hall_slot l le_rfl hlr
    have hsp := classifyGreedy_spec hm (k := l) (by omega)
    have hge := classifyGreedy_ge_of_ge_bEnd hm (t := l) (by omega)
    cases hcl : classifyGreedy m l <;> rw [hcl] at hs hsp hge
    all_goals try exact hs.elim
    all_goals omega
  by_cases hlB : l ≤ 2 * m + 4
  · have hrB : r ≤ 2 * m + 4 := by
      by_contra hgt
      have hs := hall_slot (gBase0 m) (by unfold gBase0; omega) (by unfold gBase0; omega)
      have hcl : classifyGreedy m (gBase0 m) = .gStart 1 := by
        simpa only [gGrpBase, ite_true, Nat.add_zero] using
          classifyGreedy_group hm (i := 1) (off := 0) le_rfl (by omega) (by simp; omega)
      rw [hcl] at hs; exact hs
    rw [(greedyApproxFact m).length_concatRange hlr] at hlen
    have hfl_B : ∀ t, m + 2 ≤ t → t ≤ 2 * m + 4 →
        (greedyApproxFact m).factorLen t =
          if t = m + 2 ∨ t = m + 3 ∨ t = 2 * m + 4 then 1 else 2 ^ (t - m - 3) := by
      intro t ht1 ht2
      rw [LZSEFactorization.factorLen_eq_length_factorStr]
      rw [greedyApproxFact_factorStr hm t (by omega)]
      have hsp := classifyGreedy_spec hm (k := t) (by omega)
      have hge := classifyGreedy_ge_of_ge_bEnd hm (t := t) (by omega)
      cases hcl : classifyGreedy m t with
      | b0 => rw [hcl] at hsp; simp [slotStr, hsp]
      | b1 => rw [hcl] at hsp; simp [slotStr, hsp]
      | bPow e =>
        rw [hcl] at hsp
        simp only [slotStr, List.length_replicate,
          show ¬ (t = m + 2 ∨ t = m + 3 ∨ t = 2 * m + 4) by omega, ite_false]; congr 1; omega
      | bEnd => rw [hcl] at hsp; simp [slotStr, hsp]
      | _ => rw [hcl] at hsp hge; omega
    have hsum_even : ∀ a b, m + 4 ≤ a → a ≤ b → b ≤ 2 * m + 3 →
        (∑ t ∈ Finset.Icc a b, (greedyApproxFact m).factorLen t) % 2 = 0 := by
      intro a b ha hab hb
      refine Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun t ht ↦ ?_)
      simp only [Finset.mem_Icc] at ht
      rw [hfl_B t (by omega) (by omega)]
      simp only [show ¬ (t = m + 2 ∨ t = m + 3 ∨ t = 2 * m + 4) by omega, ite_false]
      exact dvd_pow_self 2 (by omega)
    by_cases hrEnd : r = 2 * m + 4
    · by_cases hlEnd : l = 2 * m + 4
      · subst hlEnd hrEnd
        rw [Finset.Icc_self, Finset.sum_singleton, hfl_B _ (by omega) le_rfl] at hlen
        simp only [or_true, ite_true] at hlen; omega
      · have hsub : ({2 * m + 3, 2 * m + 4} : Finset ℕ) ⊆ Finset.Icc l r := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp only [Finset.mem_Icc] <;> omega
        have hge := Finset.sum_le_sum_of_subset (f := (greedyApproxFact m).factorLen) hsub
        rw [Finset.sum_pair (by omega), hfl_B (2 * m + 3) (by omega) (by omega),
          hfl_B (2 * m + 4) (by omega) le_rfl] at hge
        simp only [show ¬ (2 * m + 3 = m + 2 ∨ 2 * m + 3 = m + 3 ∨ 2 * m + 3 = 2 * m + 4) by omega,
          show 2 * m + 3 - m - 3 = m by omega, or_true, ite_false, ite_true] at hge
        have : 2 ^ j < 2 ^ m := Nat.pow_lt_pow_right (by omega) hjm
        omega
    · by_cases hl2 : l = m + 2
      · by_cases hr2 : r = m + 2
        · subst hl2 hr2
          rw [Finset.Icc_self, Finset.sum_singleton, hfl_B _ le_rfl (by omega)] at hlen
          simp only [true_or, ite_true] at hlen; omega
        · have hIcc : Finset.Icc (m + 2) r =
              insert (m + 2) (insert (m + 3) (Finset.Icc (m + 4) r)) := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hl2, hIcc,
            Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
            Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
            hfl_B (m + 2) le_rfl (by omega), hfl_B (m + 3) (by omega) (by omega)] at hlen
          simp only [true_or, or_true, ite_true] at hlen
          by_cases hr3 : r = m + 3
          · subst hr3
            simp only [show Finset.Icc (m + 4) (m + 3) = ∅ by
              ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega,
              Finset.sum_empty] at hlen; omega
          · have hev := hsum_even (m + 4) r le_rfl (by omega) (by omega); omega
      · by_cases hl3 : l = m + 3
        · have hsum_val : ∑ t ∈ Finset.Icc (m + 3) r, (greedyApproxFact m).factorLen t =
              2 ^ (r - m - 2) - 1 := by
            have hbi : ∑ t ∈ Finset.Icc (m + 3) r, (greedyApproxFact m).factorLen t =
                ∑ s ∈ Finset.range (r - m - 2), 2 ^ s := by
              refine Finset.sum_nbij (fun t ↦ t - (m + 3)) ?_ ?_ ?_ ?_
              · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
              · intro a ha b hb hab; dsimp only at hab
                simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega
              · intro s hs; simp only [Finset.mem_coe, Finset.mem_range] at hs
                exact ⟨m + 3 + s, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
                  by dsimp; omega⟩
              · intro t ht; simp only [Finset.mem_Icc] at ht
                rw [hfl_B t (by omega) (by omega)]
                by_cases ht3 : t = m + 3
                · subst ht3; simp
                · simp only [show ¬ (t = m + 2 ∨ t = m + 3 ∨ t = 2 * m + 4) by omega, ite_false]
                  rw [Nat.sub_sub]
            rw [hbi, sum_pow_two_range]
          rw [hl3, hsum_val] at hlen
          have hrm : 2 ≤ r - m - 2 := by
            by_contra hlt
            have : 2 ^ (r - m - 2) ≤ 2 :=
              le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (by norm_num : 2 ^ 1 ≤ 2)
            omega
          have h4_j : 4 ∣ 2 ^ j := by
            rw [show j = (j - 2) + 2 by omega, Nat.pow_add]; exact dvd_mul_left 4 _
          have h4_r : 4 ∣ 2 ^ (r - m - 2) := by
            rw [show r - m - 2 = (r - m - 2 - 2) + 2 by omega, Nat.pow_add]
            exact dvd_mul_left 4 _
          rcases h4_j with ⟨qj, hqj⟩; rcases h4_r with ⟨qr, hqr⟩; omega
        · have hev := hsum_even l r (by omega) hlr (by omega); omega
  · -- Phase 2 (`l ≥ gBase0 m`): check if `l = r` or `l < r`!
    -- Any consecutive all-`true` pair `(t, t + 1)` in Phase 2 is `(gEnd1 m - 1, gEnd1 m)`.
    have hpair_only : ∀ t, l ≤ t → t + 1 ≤ r → t = gEnd1 m - 1 := by
      intro t ht1 ht2
      have hst := hall_slot t ht1 (by omega)
      have hst1 := hall_slot (t + 1) (by omega) ht2
      have hsp := classifyGreedy_spec hm (k := t) (by omega)
      cases hcl : classifyGreedy m t <;> rw [hcl] at hst hsp
      all_goals try exact hst.elim
      all_goals try omega
      · -- `g3B i`: `t + 1` is `g3A8 i`!
        rename_i i
        rcases hsp with ⟨hi3, him, ht_eq⟩
        have hcl1 : classifyGreedy m (t + 1) = .g3A8 i := by
          rw [ht_eq, Nat.add_assoc, classifyGreedy_group hm (by omega) him (by split_ifs <;> omega)]
          simp only [show ¬ (2 : ℕ) = 0 by omega, show ¬ i = 1 by omega,
            show ¬ (2 : ℕ) = 2 * m - 4 by omega, show ¬ (2 : ℕ) = 1 by omega,
            hi3, false_and, and_false, and_self, ite_false, ite_true]
        rw [hcl1] at hst1; exact hst1.elim
      · -- `gMidEven i j`: either `i = 1 ∧ j = m - 1` (`t = gEnd1 m - 1`) or `t + 1` is `gMidOdd`.
        rename_i i j'
        rcases hsp with ⟨hi1, him, hj'2, hj'm, hi2j, hi3j, ht_eq⟩
        by_cases he : i = 1 ∧ j' = m - 1
        · rcases he with ⟨rfl, rfl⟩; rw [ht_eq]; unfold gGrpBase gBase0 gEnd1; simp; omega
        · have hcl1 : classifyGreedy m (t + 1) = .gMidOdd i (j' + 1) := by
            rw [ht_eq, show gGrpBase m i + (2 * j' - 2) + 1 = gGrpBase m i + (2 * j' - 1) by omega,
              classifyGreedy_group hm hi1 him (by split_ifs <;> omega)]
            simp only [show ¬ 2 * j' - 1 = 0 by omega,
              show ¬ (i = 1 ∧ 2 * j' - 1 = 2 * m - 3) by omega,
              show ¬ (i ≥ 2 ∧ 2 * j' - 1 = 2 * m - 4) by omega,
              show ¬ (i ≥ 3 ∧ 2 * j' - 1 = 1) by omega, show ¬ (i ≥ 3 ∧ 2 * j' - 1 = 2) by omega,
              show (2 * j' - 1) % 2 = 1 by omega, ite_false, ite_true]
            congr 1; omega
          rw [hcl1] at hst1; exact hst1.elim
      · -- `g1End`: `t + 1 = gGrpBase m 2 + 0`, which is `gStart 2`!
        have hcl1 : classifyGreedy m (t + 1) = .gStart 2 := by
          rw [hsp, show gEnd1 m + 1 = gGrpBase m 2 + 0 by unfold gEnd1 gGrpBase gBase2; simp,
            classifyGreedy_group hm (by omega) (by omega) (by simp; omega)]; simp
        rw [hcl1] at hst1; exact hst1.elim
      · -- `gEnd i`: `t + 1 = gGrpBase m (i + 1) + 0`, which is `gStart (i + 1)`!
        rename_i i
        rcases hsp with ⟨hi2, him, ht_eq⟩
        have hi1_m : i + 1 < m := by
          have ht1_tot : t + 1 < gTotalLen m := by omega
          by_contra hge
          have heq : i = m - 1 := by omega
          rw [ht_eq, heq] at ht1_tot
          unfold gGrpBase gBase2 gGrpLen gTotalLen at ht1_tot
          simp only [show ¬ m - 1 = 1 by omega, ite_false] at ht1_tot
          have : (m - 1 - 2) * (2 * m - 3) + (2 * m - 4) + 1 = (m - 2) * (2 * m - 3) := by
            have hmul : (m - 1 - 2 + 1) * (2 * m - 3) =
                (m - 1 - 2) * (2 * m - 3) + (2 * m - 3) := by ring
            rw [show m - 2 = m - 1 - 2 + 1 by omega, hmul]; omega
          omega
        have hcl1 : classifyGreedy m (t + 1) = .gStart (i + 1) := by
          have heq1 : t + 1 = gGrpBase m (i + 1) + 0 := by
            rw [ht_eq]; unfold gGrpBase gBase2 gGrpLen
            simp only [show ¬ i = 1 by omega, show ¬ i + 1 = 1 by omega, ite_false]
            have hmul : (i - 2 + 1) * (2 * m - 3) = (i - 2) * (2 * m - 3) + (2 * m - 3) := by ring
            rw [show i + 1 - 2 = i - 2 + 1 by omega, hmul]; omega
          rw [heq1, classifyGreedy_group hm (by omega) hi1_m
            (by simp only [show ¬ i + 1 = 1 by omega, ite_false]; omega)]; simp
        rw [hcl1] at hst1; exact hst1.elim
    by_cases heq_lr : l = r
    · subst heq_lr
      rw [LZSEFactorization.concatRange_self, greedyApproxFact_factorStr hm l (by omega)] at hlen
      have hsl := hall_slot l le_rfl le_rfl
      have hsp := classifyGreedy_spec hm (k := l) (by omega)
      cases hcl : classifyGreedy m l <;> rw [hcl] at hsl hsp hlen
      all_goals try exact hsl.elim
      all_goals try omega
      · simp [slotStr] at hlen
      · rename_i i j'
        simp only [slotStr, List.length_replicate] at hlen
        have : (2 ^ j') % 2 = 0 := by
          rw [show j' = (j' - 1) + 1 by omega, Nat.pow_succ]; omega
        omega
      · simp [slotStr] at hlen
      · rename_i i
        simp only [slotStr, List.length_replicate] at hlen
        have hpow_eq : 2 ^ j = 2 ^ (m - 1) := by omega
        have hjm1 : j = m - 1 := Nat.pow_right_injective (by omega : 2 ≤ 2) hpow_eq
        have hkg := hguard hjm1
        rcases hsp with ⟨hi2, _, hl_eq⟩
        unfold gGrpBase gBase2 at hl_eq
        simp only [show ¬ i = 1 by omega, ite_false] at hl_eq
        unfold gEnd1 at hkg
        omega
    · have hl_eq : l = gEnd1 m - 1 := hpair_only l le_rfl (by omega)
      have hr_eq : r = gEnd1 m := by
        by_contra hne
        have := hpair_only (l + 1) (by omega) (by omega); omega
      rw [hl_eq, hr_eq, concatRange_cons (greedyApproxFact m) (by unfold gEnd1; omega),
        show gEnd1 m - 1 + 1 = gEnd1 m by unfold gEnd1; omega,
        LZSEFactorization.concatRange_self, List.length_append,
        show gEnd1 m - 1 = gGrpBase m 1 + (2 * m - 4) by unfold gGrpBase gBase0 gEnd1; simp; omega,
        show gEnd1 m = gGrpBase m 1 + (2 * m - 3) by unfold gGrpBase gBase0 gEnd1; simp; omega,
        greedyApproxFact_factorStr_group hm le_rfl (by omega) (by simp; omega),
        greedyApproxFact_factorStr_group hm le_rfl (by omega) (by simp; omega),
        classifyGreedy_group hm le_rfl (by omega) (by simp; omega),
        classifyGreedy_group hm le_rfl (by omega) (by simp; omega)] at hlen
      simp only [show ¬ 2 * m - 4 = 0 by omega, show ¬ 2 * m - 3 = 0 by omega,
        show ¬ 2 * m - 4 = 2 * m - 3 by omega, true_and,
        show ¬ (1 : ℕ) ≥ 2 by omega, show ¬ (1 : ℕ) ≥ 3 by omega, false_and,
        show ¬ (2 * m - 4) % 2 = 1 by omega, ite_false, ite_true, slotStr,
        List.length_replicate, show (2 * m - 4) / 2 + 1 = m - 1 by omega] at hlen
      have hpow_eq : 2 ^ j = 2 ^ (m - 1) := by simp at hlen; omega
      have hjm1 : j = m - 1 := Nat.pow_right_injective (by omega : 2 ≤ 2) hpow_eq
      have := hguard hjm1
      omega

private theorem getElem_replicate_append_append {p idx : ℕ} {a : Bool} {s₁ s₂ : List Bool}
    (h : idx < p) :
    (List.replicate p a ++ s₁ ++ s₂)[idx]'(by simp; omega) = a := by
  rw [List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by rw [List.length_replicate]; exact h)]
  simp

/-- Prefix matching lemma for `true^p ++ A_c ++ true :: rest` (`p ≥ 1`, `1 ≤ c < m`):
if `concatRange l r` (`l ≤ r < k`) is a prefix of length `> p`, then its first factor `t` containing
`false` has slot `gStart c`, `g3A8 c`, or `gMidOdd c j'`, with exact preceding all-`true` length. -/
theorem prefix_true_pow_Ai_slot {m k l r p c : ℕ} (hm : 3 ≤ m)
    (hk : k < (greedyApproxFact m).size) (hlr : l ≤ r) (hrk : r < k)
    (hp : 1 ≤ p) (hc1 : 1 ≤ c) (hcm : c < m) {rest : List Bool}
    (hpre : (greedyApproxFact m).concatRange l r <+:
      List.replicate p true ++ approxAi m c ++ true :: rest)
    (hgt : p < ((greedyApproxFact m).concatRange l r).length) :
    ∃ t, l ≤ t ∧ t ≤ r ∧
      (((classifyGreedy m t = .gStart c ∨ classifyGreedy m t = .g3A8 c) ∧
          l < t ∧ ((greedyApproxFact m).concatRange l (t - 1)).length = p ∧
          ∀ u, l ≤ u → u ≤ t - 1 → ∀ b ∈ (greedyApproxFact m).factorStr u, b = true) ∨
        (∃ j', classifyGreedy m t = .gMidOdd c j' ∧
          (l = t → p = 1) ∧
          (l < t → ((greedyApproxFact m).concatRange l (t - 1)).length + 1 = p ∧
            ∀ u, l ≤ u → u ≤ t - 1 → ∀ b ∈ (greedyApproxFact m).factorStr u, b = true))) := by
  have hsz : (greedyApproxFact m).size = gTotalLen m := greedyApproxFact_size_eq hm
  have hexF : ∃ t, l ≤ t ∧ t ≤ r ∧ false ∈ (greedyApproxFact m).factorStr t := by
    by_contra hno; push Not at hno
    have hall : ∀ b ∈ (greedyApproxFact m).concatRange l r, b = true := by
      intro b hb
      rcases (mem_concatRange_iff _ hlr b).mp hb with ⟨t, h1, h2, hbt⟩
      cases b with
      | true => rfl
      | false => exact (hno t h1 h2 hbt).elim
    have hle := prefix_all_eq_le (a := true) (b := false) (by decide) hall (by
      rw [approxAi_cons hc1 hcm] at hpre
      simpa only [List.append_assoc, List.cons_append] using hpre)
    omega
  classical
  obtain ⟨t, htP, ht_min⟩ : ∃ t,
      (l ≤ t ∧ t ≤ r ∧ false ∈ (greedyApproxFact m).factorStr t) ∧
      (∀ u, l ≤ u → u < t → ∀ b ∈ (greedyApproxFact m).factorStr u, b = true) :=
    ⟨Nat.find hexF, Nat.find_spec hexF, fun u h1 h2 b hb ↦ by
      cases b with
      | true => rfl
      | false =>
        have htr : Nat.find hexF ≤ r := (Nat.find_spec hexF).2.1
        exact (Nat.find_min hexF h2 ⟨h1, by omega, hb⟩).elim⟩
  have hfl_not_false :
      ∀ {s : List Bool}, (greedyApproxFact m).factorStr t = false :: s → l < t := by
    intro s hs
    by_contra hle
    have heq : l = t := by omega
    subst heq
    have h1 := (factorStr_isPrefix_concatRange _ hlr).trans hpre
    rw [hs] at h1
    have hR0 := getElem_replicate_append_append (p := p) (idx := 0) (a := true)
      (s₁ := approxAi m c) (s₂ := true :: rest) (by omega)
    exact not_prefix_of_getElem_ne h1 (idx := 0) (by simp) (by simp)
      (by rw [List.getElem_cons_zero, hR0]; decide)
  have htail_of_lt : l < t →
      ((greedyApproxFact m).concatRange l (t - 1)).length ≤ p ∧
      (greedyApproxFact m).factorStr t <+:
        List.replicate (p - ((greedyApproxFact m).concatRange l (t - 1)).length) true ++
        approxAi m c ++ true :: rest := by
    intro hlt
    have hall : ∀ b ∈ (greedyApproxFact m).concatRange l (t - 1), b = true := by
      intro b hb
      rcases (mem_concatRange_iff _ (by omega) b).mp hb with ⟨u, h1, h2, hbu⟩
      exact ht_min u h1 (by omega) b hbu
    have hsub : (greedyApproxFact m).concatRange l (t - 1) <+:
        (greedyApproxFact m).concatRange l r := by
      rw [concatRange_split _ (l := l) (mid := t - 1) (r := r) (by omega) (by omega)]
      exact List.prefix_append _ _
    have hple : ((greedyApproxFact m).concatRange l (t - 1)).length ≤ p :=
      prefix_all_eq_le (a := true) (b := false) (by decide) hall (by
        have h1 := hsub.trans hpre
        rw [approxAi_cons hc1 hcm] at h1
        simpa only [List.append_assoc, List.cons_append] using h1)
    refine ⟨hple, ?_⟩
    have h1 : (greedyApproxFact m).concatRange l (t - 1) ++ (greedyApproxFact m).factorStr t <+:
        (greedyApproxFact m).concatRange l r := by
      rw [concatRange_split _ (l := l) (mid := t - 1) (r := r) (by omega) (by omega),
        show t - 1 + 1 = t by omega]
      by_cases htr : t = r
      · subst htr; rw [LZSEFactorization.concatRange_self]
      · rw [concatRange_cons _ (l := t) (by omega), ← List.append_assoc]
        exact List.prefix_append _ _
    have h2 := h1.trans hpre
    have hrep : (greedyApproxFact m).concatRange l (t - 1) =
        List.replicate ((greedyApproxFact m).concatRange l (t - 1)).length true :=
      List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    rw [hrep, show p = ((greedyApproxFact m).concatRange l (t - 1)).length +
        (p - ((greedyApproxFact m).concatRange l (t - 1)).length) by omega,
      List.replicate_add, List.append_assoc, List.append_assoc] at h2
    simpa only [List.append_assoc] using (List.prefix_append_right_inj _).mp h2
  have hsp := classifyGreedy_spec hm (k := t) (by omega)
  have hft := greedyApproxFact_factorStr hm t (by omega)
  cases hcl : classifyGreedy m t <;> rw [hcl] at hsp hft <;> dsimp only at hsp
  · -- `a0`: `t = 0`, so `l = 0 = t`, contradicting `false :: []` vs `true`!
    exact ((by omega : ¬ l < t) (hfl_not_false (s := []) (by rw [hft, slotStr]))).elim
  · -- `a1`: `t = 1`, `l < 1 → l = 0` (`a0` is `[false]`, contradicting `ht_min 0`)!
    have hlt := hfl_not_false (s := []) (by rw [hft, slotStr])
    have h0 := ht_min 0 (by omega) (by omega) false (by
      rw [greedyApproxFact_factorStr hm 0 (by omega)]; simp [classifyGreedy, slotStr])
    exact (Bool.false_ne_true h0).elim
  · -- `aPow`: `t ≤ m + 1`, `l < t`, so `l ≤ m`, `factorStr l` is all `false`!
    have hlt := hfl_not_false (s := List.replicate (2 ^ (t - 1) - 1) false) (by
      rw [hft, slotStr, hsp.1]
      have := Nat.one_le_pow (t - 1) 2 (by omega)
      conv_lhs => rw [show 2 ^ (t - 1) = (2 ^ (t - 1) - 1) + 1 by omega, List.replicate_succ])
    have hl_lt : l ≤ m + 1 := by omega
    have hspl := classifyGreedy_spec hm (k := l) (by omega)
    have hgel := classifyGreedy_ge_of_ge_bEnd hm (t := l) (by omega)
    have hfl := greedyApproxFact_factorStr hm l (by omega)
    have hFl : false ∈ (greedyApproxFact m).factorStr l := by
      cases hcll : classifyGreedy m l <;> rw [hcll] at hspl hgel hfl
      · simp [hfl, slotStr]
      · simp [hfl, slotStr]
      · rw [hfl, slotStr]; exact List.mem_replicate.mpr ⟨by positivity, rfl⟩
      all_goals omega
    exact (Bool.false_ne_true (ht_min l le_rfl hlt false hFl)).elim
  · exfalso; rw [hft, slotStr] at htP; simp at htP
  · exfalso; rw [hft, slotStr] at htP; simp at htP
  · exfalso; rw [hft, slotStr] at htP; simp at htP
  · exfalso; rw [hft, slotStr] at htP; simp at htP
  · -- `gStart i`: starts with `A_i ++ true :: ...`
    rename_i i
    have hlt := hfl_not_false (by
      rw [hft, slotStr, approxAi_cons hsp.1 hsp.2.1]; exact List.cons_append)
    rcases htail_of_lt hlt with ⟨hple, htail⟩
    have hpeq : ((greedyApproxFact m).concatRange l (t - 1)).length = p := by
      by_contra hne
      rw [hft, slotStr, approxAi_cons hsp.1 hsp.2.1] at htail
      have hR0 := getElem_replicate_append_append
        (p := p - ((greedyApproxFact m).concatRange l (t - 1)).length) (idx := 0) (a := true)
        (s₁ := approxAi m c) (s₂ := true :: rest) (by omega)
      exact not_prefix_of_getElem_ne htail (idx := 0) (by simp) (by simp)
        (by rw [List.getElem_append_left (by simp), List.getElem_cons_zero, hR0]; decide)
    rw [hpeq, Nat.sub_self, List.replicate_zero, List.nil_append, hft, slotStr] at htail
    have hic : i = c := approxAi_eq_of_prefix hsp.1 hsp.2.1 hc1 hcm htail
    subst hic
    exact ⟨t, htP.1, htP.2.1, Or.inl ⟨Or.inl hcl, hlt, hpeq, fun u h1 h2 ↦ ht_min u h1 (by omega)⟩⟩
  · exfalso; rw [hft, slotStr] at htP; simp at htP
  · -- `g3A8 i`: starts with `A_i ++ true :: ...`
    rename_i i
    have hlt := hfl_not_false (by
      rw [hft, slotStr, approxAi_cons (by omega) hsp.2.1]; exact List.cons_append)
    rcases htail_of_lt hlt with ⟨hple, htail⟩
    have hpeq : ((greedyApproxFact m).concatRange l (t - 1)).length = p := by
      by_contra hne
      rw [hft, slotStr, approxAi_cons (by omega) hsp.2.1] at htail
      have hR0 := getElem_replicate_append_append
        (p := p - ((greedyApproxFact m).concatRange l (t - 1)).length) (idx := 0) (a := true)
        (s₁ := approxAi m c) (s₂ := true :: rest) (by omega)
      exact not_prefix_of_getElem_ne htail (idx := 0) (by simp) (by simp)
        (by rw [List.getElem_append_left (by simp), List.getElem_cons_zero, hR0]; decide)
    rw [hpeq, Nat.sub_self, List.replicate_zero, List.nil_append, hft, slotStr] at htail
    have hic : i = c := approxAi_eq_of_prefix (by omega) hsp.2.1 hc1 hcm htail
    subst hic
    exact ⟨t, htP.1, htP.2.1, Or.inl ⟨Or.inr hcl, hlt, hpeq, fun u h1 h2 ↦ ht_min u h1 (by omega)⟩⟩
  · -- `gMidOdd i j'`
    rename_i i j'
    have hrep : List.replicate (2 ^ j') true = true :: List.replicate (2 ^ j' - 1) true := by
      have := Nat.one_le_pow j' 2 (by omega)
      conv_lhs => rw [show 2 ^ j' = (2 ^ j' - 1) + 1 by omega, List.replicate_succ]
    by_cases hlt : l < t
    · rcases htail_of_lt hlt with ⟨hple, htail⟩
      have hpeq : ((greedyApproxFact m).concatRange l (t - 1)).length + 1 = p := by
        by_contra hne
        by_cases h0 : p - ((greedyApproxFact m).concatRange l (t - 1)).length = 0
        · rw [h0, List.replicate_zero, List.nil_append, hft, slotStr,
            approxAi_cons hc1 hcm] at htail
          exact not_prefix_of_getElem_ne htail (idx := 0) (by simp) (by simp) (by simp)
        · rw [hft, slotStr, approxAi_cons hsp.1 hsp.2.1] at htail
          have hR1 := getElem_replicate_append_append
            (p := p - ((greedyApproxFact m).concatRange l (t - 1)).length) (idx := 1) (a := true)
            (s₁ := approxAi m c) (s₂ := true :: rest) (by omega)
          exact not_prefix_of_getElem_ne htail (idx := 1) (by simp) (by simp; omega)
            (by rw [hR1]; simp)
      rw [show p - ((greedyApproxFact m).concatRange l (t - 1)).length = 1 by omega,
        List.replicate_one, hft, slotStr, hrep, List.append_assoc, List.append_assoc] at htail
      have hic : i = c :=
        approxAi_eq_of_prefix hsp.1 hsp.2.1 hc1 hcm ((List.prefix_append_right_inj [true]).mp htail)
      subst hic
      exact ⟨t, htP.1, htP.2.1, Or.inr ⟨j', hcl, fun h ↦ by omega,
        fun _ ↦ ⟨hpeq, fun u h1 h2 ↦ ht_min u h1 (by omega)⟩⟩⟩
    · have heq : l = t := by omega
      subst heq
      have hft_pre := (factorStr_isPrefix_concatRange _ hlr).trans hpre
      have hp1 : p = 1 := by
        by_contra hne
        rw [hft, slotStr, approxAi_cons hsp.1 hsp.2.1] at hft_pre
        have hR1 := getElem_replicate_append_append (p := p) (idx := 1) (a := true)
          (s₁ := approxAi m c) (s₂ := true :: rest) (by omega)
        exact not_prefix_of_getElem_ne hft_pre (idx := 1) (by simp) (by simp; omega)
          (by rw [hR1]; simp)
      rw [hp1, List.replicate_one, hft, slotStr, hrep, List.append_assoc,
        List.append_assoc] at hft_pre
      have hic : i = c :=
        approxAi_eq_of_prefix hsp.1 hsp.2.1 hc1 hcm
          ((List.prefix_append_right_inj [true]).mp hft_pre)
      subst hic
      exact ⟨l, le_rfl, htP.2.1, Or.inr ⟨j', hcl, fun _ ↦ hp1, fun h ↦ by omega⟩⟩
  · exfalso; rw [hft, slotStr] at htP; simp at htP
  · exfalso; rw [hft, slotStr] at htP; simp at htP
  · exfalso; rw [hft, slotStr] at htP; simp at htP


end

end Papers.arxiv_2506_20107
