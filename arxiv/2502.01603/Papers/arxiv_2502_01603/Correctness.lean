module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. C. Papadopoulos, "Southwest
   Tree: A Low-Memory Data Structure for Partial Accumulations by Non-Commutative Invertible
   Operations", arXiv:2502.01603, https://arxiv.org/abs/2502.01603. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Impl
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2502_01603.Defs
import Mathlib.Data.List.GetD

/-!
# Southwest Tree: Correctness of Build, Accumulate, and Update

This module proves all core correctness theorems of Nicholas J. C. Papadopoulos,
*Southwest Tree: A Low-Memory Data Structure for Partial Accumulations by Non-Commutative
Invertible Operations* (`arXiv:2502.01603`):

* **Lemma 2 (`lem:arr-val`, `main.tex:259-306`)**: `build_valid` and `values_of_array` prove that
  `build I.toArray` produces a valid Southwest Tree with `A[i] = ∑_{j = i - 2^{h_i} + 2}^i I[j]`
  in exact non-commutative operand order for any `[AddMonoid α]`.
* **Theorem 3 (`thrm:accumulation`, `main.tex:348-408`)**: `accumulate0_eq`, `accumulate_eq`, and
  `accumulate_build` prove that `accumulate(i)` returns `∑_{j = 1}^i I[j]` in exact operand order
  without ever accessing a phantom node (`accRec_eq_of_eq_le`, `accReadIndices_le`).
* **Section 4.1 Proof & Appendices A–C (`main.tex:352-408, 566-659`)**: formalizes the binary
  traversal path `T`, node index formula `I(a)` (Eq. (8)), right-child parent `P_r` (Eq. (9)),
  right-child sibling `S` (Eq. (10)), and proves Eqs. (11)–(14) (`appendixA_first_operand`,
  `appendixB_mth_operand`, `appendixC_final_operand`, `path_telescoping_sum`).
* **Theorem 4 (Update, `main.tex:437-464`)**: `invertChildren_recovers_entry`, `update0_valid`,
  `update_valid`, and `accumulate_update` prove that `update(i, δ)` preserves the Southwest Tree
  invariant for `I[i] := I[i] + δ` over any non-commutative `[AddGroup α]`.
* **Dynamic State-Transition Refinement**: `southwestImpl` packages `SouthwestTree α` as a
  sound, total `Cslib.DataStructure.StateTransitionImpl` of `partialSumsSpec α`.
-/

public section

namespace Papers.arxiv_2502_01603

open Cslib.DataStructure
open Cslib.DataStructure.PrefixSums

private theorem array_getD_eq_getElem {α : Type*} (a : Array α) {i : ℕ} (d : α) (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, hi]

/-! ## Helper Lemmas on Contiguous Slices and `addAt` -/

/-- A leaf node (`nodeHeight i = 1`) stores the single initial element `I[i - 1]`
(`main.tex:264`). -/
theorem sliceSum_height_one {α : Type*} [AddMonoid α] (I : List α) {i : ℕ}
    (hh : nodeHeight i = 1) (hi : i ≤ I.length) :
    sliceSum I i =
      I[i - 1]'(by have := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i); omega) := by
  have hi1 : 1 ≤ i := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i)
  have hlo : i + 1 - 2 ^ nodeHeight i = i - 1 := by rw [hh]; omega
  rw [sliceSum_eq_drop_take, hlo]
  have htake : I.take i = I.take (i - 1) ++ [I[i - 1]'(by omega)] := by
    conv_lhs => rw [← Nat.sub_add_cancel hi1, List.take_add_one]
    rw [getElem?_pos I (i - 1) (by omega), Option.toList_some]
  have hlen : (I.take (i - 1)).length = i - 1 := List.length_take_of_le (by omega)
  rw [htake, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
    List.nil_append, List.sum_singleton]

/-- Height-2 subtree formula from the proof of Lemma 2 (`main.tex:265-274`):
`N(i, 2) = I[i - 2] + I[i - 1] + I[i]` (in `1`-based indexing, `I[i - 3] + I[i - 2] + I[i - 1]`
in `0`-based indexing). -/
theorem sliceSum_height_two {α : Type*} [AddMonoid α] (I : List α) {i : ℕ}
    (hh : nodeHeight i = 2) (hi : i ≤ I.length) :
    sliceSum I i =
      I[i - 3]'(by
        have hi1 := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i)
        have hle := two_pow_nodeHeight_sub_one_le hi1; rw [hh] at hle; omega) +
      I[i - 2]'(by
        have hi1 := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i)
        have hle := two_pow_nodeHeight_sub_one_le hi1; rw [hh] at hle; omega) +
      I[i - 1]'(by
        have hi1 := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i); omega) := by
  have hi1 : 1 ≤ i := pos_of_nodeHeight_pos (by omega : 1 ≤ nodeHeight i)
  have hlc_h : nodeHeight (leftChild1 i) = 1 := by
    rw [nodeHeight_leftChild1 (by omega), hh]
  have hrc_h : nodeHeight (rightChild1 i) = 1 := by
    rw [nodeHeight_rightChild1 (by omega), hh]
  have hlc_val : leftChild1 i = i - 2 := by rw [leftChild1_eq_sub, hh]; omega
  have hrc_val : rightChild1 i = i - 1 := rightChild1_eq_sub i
  rw [sliceSum_internal I (by omega) hi, sliceSum_height_one I hlc_h (by omega),
    sliceSum_height_one I hrc_h (by omega)]
  simp only [hlc_val, hrc_val, Nat.sub_sub]

/-- Height-3 subtree formula from the proof of Lemma 2 (`main.tex:277-288`):
`N(i, 3) = ((I.take i).drop (i - 7)).sum`. -/
theorem sliceSum_height_three {α : Type*} [AddMonoid α] (I : List α) {i : ℕ}
    (hh : nodeHeight i = 3) :
    sliceSum I i = ((I.take i).drop (i - 7)).sum := by
  rw [sliceSum_eq_drop_take, hh]
  have : i + 1 - 2 ^ 3 = i - 7 := by omega
  rw [this]

private theorem drop_take_append {α : Type*} (I : List α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (I.take c).drop a = (I.take b).drop a ++ (I.take c).drop b := by
  have h1 := (List.take_append_drop (b - a) ((I.take c).drop a)).symm
  rw [List.take_drop, List.drop_drop, Nat.add_sub_cancel' hab, List.take_take,
    Nat.min_eq_left hbc] at h1
  exact h1

private theorem drop_take_addAt_of_le {α : Type*} [AddZeroClass α] (I : List α)
    {pos a b : ℕ} (d : α) (hb : b ≤ pos) :
    ((addAt I pos d).take b).drop a = (I.take b).drop a := by
  refine List.ext_getElem ?_ fun t ht₁ ht₂ ↦ ?_
  · simp [length_addAt]
  · simp only [List.length_drop, List.length_take] at ht₂
    have hlt : a + t < pos := by omega
    simp only [List.getElem_drop, List.getElem_take]
    unfold addAt
    rw [List.getElem_set_ne (by omega)]

private theorem drop_take_addAt_of_gt {α : Type*} [AddZeroClass α] (I : List α)
    {pos a b : ℕ} (d : α) (ha : pos < a) :
    ((addAt I pos d).take b).drop a = (I.take b).drop a := by
  refine List.ext_getElem ?_ fun t ht₁ ht₂ ↦ ?_
  · simp [length_addAt]
  · simp only [List.getElem_drop, List.getElem_take]
    unfold addAt
    rw [List.getElem_set_ne (by omega)]

private theorem sliceSum_addAt_eq_of_ne {α : Type*} [AddMonoid α] (I : List α)
    {pos i : ℕ} (d : α) (h : i ≤ pos ∨ pos < i + 1 - 2 ^ nodeHeight i) :
    sliceSum (addAt I pos d) i = sliceSum I i := by
  rw [sliceSum_eq_drop_take, sliceSum_eq_drop_take]
  rcases h with hle | hgt
  · rw [drop_take_addAt_of_le I d hle]
  · rw [drop_take_addAt_of_gt I d hgt]

private theorem sliceSum_addAt_self {α : Type*} [AddMonoid α] (I : List α)
    {pos : ℕ} (d : α) (hpos : pos < I.length) :
    sliceSum (addAt I pos d) (pos + 1) = sliceSum I (pos + 1) + d := by
  set a := pos + 1 + 1 - 2 ^ nodeHeight (pos + 1)
  have hle_pos : a ≤ pos := by
    have h2 : 1 ≤ nodeHeight (pos + 1) := nodeHeight_pos (by omega)
    have h3 : 2 ≤ 2 ^ nodeHeight (pos + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) h2
    omega
  have htake_orig : I.take (pos + 1) = I.take pos ++ [I[pos]] := by
    rw [List.take_add_one, getElem?_pos I pos hpos, Option.toList_some]
  have hlen_addAt : (addAt I pos d).length = I.length := length_addAt I pos d
  have hget_addAt : (addAt I pos d)[pos]'(by omega) = I[pos] + d := by
    unfold addAt
    rw [List.getElem_set_self (by rw [List.length_set]; exact hpos), List.getD_eq_getElem I 0 hpos]
  have htake_new : (addAt I pos d).take (pos + 1) =
      (addAt I pos d).take pos ++ [I[pos] + d] := by
    rw [List.take_add_one, getElem?_pos (addAt I pos d) pos (by omega), Option.toList_some,
      hget_addAt]
  have hlen_I : (I.take pos).length = pos := List.length_take_of_le (by omega)
  have hlen_new : ((addAt I pos d).take pos).length = pos :=
    List.length_take_of_le (by omega)
  have hprefix : ((addAt I pos d).take pos).drop a = (I.take pos).drop a :=
    drop_take_addAt_of_le I d le_rfl
  rw [sliceSum_eq_drop_take, sliceSum_eq_drop_take]
  change (((addAt I pos d).take (pos + 1)).drop a).sum = ((I.take (pos + 1)).drop a).sum + d
  rw [htake_new, htake_orig, List.drop_append_of_le_length (by rw [hlen_new]; exact hle_pos),
    List.drop_append_of_le_length (by rw [hlen_I]; exact hle_pos), hprefix,
    List.sum_append, List.sum_append, List.sum_singleton, List.sum_singleton, add_assoc]

/-! ## Lemma 2 (`lem:arr-val`): Correctness of Building the Southwest Tree -/

/-- Combined frame + postcondition invariant for `buildRec` on any valid subtree `(base, h)`. -/
private theorem buildRec_spec {α : Type*} [AddMonoid α] (I : List α) :
    ∀ (h : ℕ) (_ : 1 ≤ h) (base : ℕ) (a : Array α) (hsz : a.size = I.length),
      ValidSubtree base h →
      (∀ k, base ≤ k → k < base + (2 ^ h - 1) → (hk : k < a.size) → a[k] = I[k]'(by omega)) →
      (∀ k (hk : k < a.size), k < base ∨ base + (2 ^ h - 1) ≤ k →
        (buildRec a (base + (2 ^ h - 2)) h)[k]'(by simp [hk]) = a[k]) ∧
      (∀ k (hk : k < a.size), base ≤ k → k < base + (2 ^ h - 1) →
        (buildRec a (base + (2 ^ h - 2)) h)[k]'(by simp [hk]) = sliceSum I (k + 1)) := by
  intro h
  induction h with
  | zero => intro hh; omega
  | succ h ih =>
    cases h with
    | zero =>
      intro _ base a hsz hv hinit
      refine ⟨fun k hk _ ↦ rfl, fun k hk hlo hhi ↦ ?_⟩
      obtain rfl : k = base := by omega
      have hh1 : nodeHeight (k + 1) = 1 := by
        simpa using hv.root_height (h := 1) le_rfl
      have hbr : buildRec a (k + (2 ^ (0 + 1) - 2)) (0 + 1) = a := buildRec_one a _
      simp only [hbr]
      rw [hinit k le_rfl (by omega) hk, sliceSum_height_one I hh1 (by omega)]
      simp
    | succ h =>
      intro _ base a hsz hv hinit
      set m := h + 1
      have hm1 : 1 ≤ m := by omega
      have hpow_m : 2 ≤ 2 ^ m := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm1
      have hpow_succ : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      set curr := base + (2 ^ (m + 1) - 2)
      set left := 2 ^ m
      set rbase := base + (2 ^ m - 1)
      have hlc_idx : curr - left = base + (2 ^ m - 2) := by omega
      have hrc_idx : curr - 1 = rbase + (2 ^ m - 2) := by omega
      -- Step 1: Build left subtree `(base, m)`
      set a₁ := buildRec a (curr - left) m
      have hsz₁ : a₁.size = I.length := by simp [a₁, hsz]
      have hspec₁ := ih hm1 base a hsz hv.left (fun k hlo hhi hk ↦ hinit k hlo (by omega) hk)
      rw [← hlc_idx] at hspec₁
      -- Step 2: Build right subtree `(rbase, m)`
      set a₂ := buildRec a₁ (curr - 1) m
      have hsz₂ : a₂.size = I.length := by simp [a₂, hsz₁]
      have hinit_r : ∀ k, rbase ≤ k → k < rbase + (2 ^ m - 1) → (hk : k < a₁.size) →
          a₁[k] = I[k]'(by omega) := by
        intro k hlo hhi hk
        have hk0 : k < a.size := by omega
        have hfr := hspec₁.1 k hk0 (Or.inr (by omega))
        exact hfr.trans (hinit k (by omega) (by omega) hk0)
      have hspec₂ := ih hm1 rbase a₁ hsz₁ (hv.right hm1) hinit_r
      rw [← hrc_idx] at hspec₂
      -- Step 3: Combine children at `curr`
      have hbuild_eq : buildRec a curr (m + 1) = combineChildren a₂ curr left :=
        buildRec_succ_succ a curr h
      simp only [hbuild_eq]
      constructor
      · intro k hk hout
        have hk2 : k < a₂.size := by omega
        have hk1 : k < a₁.size := by omega
        have hne : curr ≠ k := by omega
        rw [combineChildren_getElem_ne a₂ hk2 hne, hspec₂.1 k hk1 (by omega),
          hspec₁.1 k hk (by omega)]
      · intro k hk hlo hhi
        have hk2 : k < a₂.size := by omega
        have hk1 : k < a₁.size := by omega
        by_cases hkeq : k = curr
        · subst hkeq
          have hcurr_lt : curr < a₂.size := by omega
          have hcurr_h : nodeHeight (curr + 1) = m + 1 := by
            have h1 : curr + 1 = base + (2 ^ (m + 1) - 1) := by omega
            rw [h1]
            exact hv.root_height (by omega)
          have hlc_in : curr - left < a₂.size := by omega
          have hrc_in : curr - 1 < a₂.size := by omega
          have hlc_val : a₂[curr - left] = sliceSum I (leftChild1 (curr + 1)) := by
            have h1 := hspec₂.1 (curr - left) (by omega) (Or.inl (by omega))
            have h2 := hspec₁.2 (curr - left) (by omega) (by omega) (by omega)
            have h3 : curr - left + 1 = leftChild1 (curr + 1) := by
              rw [leftChild1_eq_sub, hcurr_h, Nat.add_sub_cancel]; omega
            rw [h1, h2, h3]
          have hrc_val : a₂[curr - 1] = sliceSum I (rightChild1 (curr + 1)) := by
            have h2 := hspec₂.2 (curr - 1) (by omega) (by omega) (by omega)
            have h3 : curr - 1 + 1 = rightChild1 (curr + 1) := by rw [rightChild1_eq_sub]; omega
            rw [h2, h3]
          have hself_val : a₂[curr] = I[curr]'(by omega) := by
            have h1 := hspec₂.1 curr hk1 (Or.inr (by omega))
            have h2 := hspec₁.1 curr hk (Or.inr (by omega))
            exact h1.trans (h2.trans (hinit curr (by omega) (by omega) hk))
          rw [combineChildren_getElem_self a₂ hcurr_lt, array_getD_eq_getElem a₂ 0 hlc_in,
            array_getD_eq_getElem a₂ 0 hrc_in, hlc_val, hrc_val, hself_val]
          have hgoal := sliceSum_internal I (i := curr + 1) (by omega) (by omega)
          simpa only [Nat.add_sub_cancel] using hgoal.symm
        · rw [combineChildren_getElem_ne a₂ hk2 (Ne.symm hkeq)]
          by_cases hleft : k < rbase
          · rw [hspec₂.1 k hk1 (Or.inl hleft), hspec₁.2 k hk hlo (by omega)]
          · exact hspec₂.2 k hk1 (by omega) (by omega)

/-- **Lemma 2 (`lem:arr-val`, `main.tex:259-306`) — Build correctness**: for any initial list `I`
over any (possibly non-commutative) `[AddMonoid α]`, `build I.toArray` satisfies
`SouthwestTree.Valid (build I.toArray) I`. -/
theorem build_valid {α : Type*} [AddMonoid α] (I : List α) :
    (build I.toArray).Valid I := by
  by_cases hlen : I.length = 0
  · have hI : I = [] := List.eq_nil_of_length_eq_zero hlen
    subst hI
    exact SouthwestTree.Valid.mk (by rw [build_of_size_zero rfl]; rfl) fun i hi1 hi2 ↦ by
      rw [build_of_size_zero rfl] at hi2; simp at hi2; omega
  · have hpos : 0 < I.length := Nat.pos_of_ne_zero hlen
    have hsz : I.toArray.size = I.length := List.size_toArray
    have hne : I.toArray.size ≠ 0 := by omega
    have hH : 1 ≤ treeHeight I.length := treeHeight_pos hpos
    have hle := le_rootIndex1 I.length
    have hspec := buildRec_spec I (treeHeight I.length) hH 0 I.toArray hsz
      (validSubtree_zero (treeHeight I.length))
      (fun k _ _ hk ↦ List.getElem_toArray (xs := I) (i := k) hk)
    have hbuild_data : (build I.toArray).data =
        buildRec I.toArray (0 + (2 ^ treeHeight I.length - 2)) (treeHeight I.length) := by
      rw [build_of_size_ne_zero hne, hsz, rootIndex0_eq_two_pow_sub_two, Nat.zero_add]
    have hsz_b : (build I.toArray).data.size = I.length := by
      rw [hbuild_data, buildRec_size, hsz]
    refine SouthwestTree.Valid.mk hsz_b fun i hi1 hi2 ↦ ?_
    have hi_lt : i - 1 < I.toArray.size := by omega
    have hi_bound : i - 1 < 0 + (2 ^ treeHeight I.length - 1) := by
      rw [rootIndex1_eq_two_pow_sub_one] at hle; omega
    have hgoal := hspec.2 (i - 1) hi_lt (Nat.zero_le _) hi_bound
    have hadd : i - 1 + 1 = i := Nat.sub_add_cancel hi1
    simpa only [hbuild_data, hadd] using hgoal

/-- **Lemma 2 (`lem:arr-val`, `main.tex:259-261`) — Explicit `1`-based array value formula**:
for every `1`-based index `1 ≤ i ≤ I.length`, the modified array `A = (build I.toArray).data`
satisfies `A[i] = ∑_{j = i - 2^{h_i} + 2}^i I[j]` while maintaining operand order. -/
theorem values_of_array {α : Type*} [AddMonoid α] (I : List α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ I.length) :
    (build I.toArray).data[i - 1]'(by
        have hsz := (build_valid I).data_size_eq
        omega) =
      ((I.take i).drop (i + 1 - 2 ^ nodeHeight i)).sum := by
  have hv := build_valid I
  exact hv.getElem_eq hi1 (by rw [hv.data_size_eq]; exact hi2)

/-! ## Theorem 3 (`thrm:accumulation`): Correctness of Accumulate and No-Phantom Access -/

/-- Exact list of `0`-based array indices read by `accRec a i curr h`. -/
@[expose] def accReadIndices (i curr : ℕ) : ℕ → List ℕ
  | 0 => [curr]
  | 1 => [curr]
  | h + 2 =>
    if curr = i then [curr]
    else
      let left := 2 ^ (h + 1)
      let rest := accReadIndices i (getChild i curr left) (h + 1)
      if curr - left < i then (curr - left) :: rest else rest

/-- No-phantom-access property (`main.tex:332`): every index read by `accRec` during a traversal
to target `i` inside `(base, h)` is at most `i` (hence strictly less than `N` whenever `i < N`,
so no phantom node is ever read). -/
theorem accReadIndices_le :
    ∀ (h : ℕ) (_ : 1 ≤ h) (base i : ℕ),
      base ≤ i → i < base + (2 ^ h - 1) →
      ∀ idx ∈ accReadIndices i (base + (2 ^ h - 2)) h, idx ≤ i := by
  intro h
  induction h with
  | zero => intro hh; omega
  | succ h ih =>
    cases h with
    | zero =>
      intro _ base i hlo hhi idx hmem
      simp only [accReadIndices, List.mem_singleton] at hmem
      omega
    | succ h =>
      intro _ base i hlo hhi idx hmem
      set curr := base + (2 ^ (h + 2) - 2)
      set left := 2 ^ (h + 1)
      have hm1 : 1 ≤ h + 1 := by omega
      have hpow_m : 2 ≤ 2 ^ (h + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm1
      have hpow_succ : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := pow_succ' 2 (h + 1)
      by_cases hcurr : curr = i
      · simp only [accReadIndices, hcurr, ↓reduceIte, List.mem_singleton] at hmem
        omega
      · by_cases hgt : curr - left < i
        · have hgc : getChild i curr left = (base + (2 ^ (h + 1) - 1)) + (2 ^ (h + 1) - 2) := by
            rw [getChild_of_gt hgt]; omega
          have hmem' : idx = curr - left ∨
              idx ∈ accReadIndices i ((base + (2 ^ (h + 1) - 1)) + (2 ^ (h + 1) - 2)) (h + 1) := by
            simpa only [accReadIndices, hcurr, ↓reduceIte, left, hgt, hgc, List.mem_cons] using hmem
          rcases hmem' with rfl | hrest
          · omega
          · exact ih hm1 (base + (2 ^ (h + 1) - 1)) i (by omega) (by omega) idx hrest
        · have hgc : getChild i curr left = base + (2 ^ (h + 1) - 2) := by
            rw [getChild_of_le (by omega)]; omega
          have hmem' : idx ∈ accReadIndices i (base + (2 ^ (h + 1) - 2)) (h + 1) := by
            simpa only [accReadIndices, hcurr, ↓reduceIte, left, hgt, hgc] using hmem
          exact ih hm1 base i hlo (by omega) idx hmem'

/-- `accRec` depends solely on array entries at indices `≤ i` (confirming phantom entries
`≥ N > i` never affect `accumulate(i)`). -/
theorem accRec_eq_of_eq_le {α : Type*} [AddMonoid α] (a b : Array α) :
    ∀ (h : ℕ) (_ : 1 ≤ h) (base i : ℕ),
      base ≤ i → i < base + (2 ^ h - 1) →
      (∀ k ≤ i, a.getD k 0 = b.getD k 0) →
      accRec a i (base + (2 ^ h - 2)) h = accRec b i (base + (2 ^ h - 2)) h := by
  intro h
  induction h with
  | zero => intro hh; omega
  | succ h ih =>
    cases h with
    | zero =>
      intro _ base i hlo _ heq
      rw [accRec_one, accRec_one]
      exact heq _ (by omega)
    | succ h =>
      intro _ base i hlo hhi heq
      set curr := base + (2 ^ (h + 2) - 2)
      set left := 2 ^ (h + 1)
      have hm1 : 1 ≤ h + 1 := by omega
      have hpow_m : 2 ≤ 2 ^ (h + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm1
      have hpow_succ : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := pow_succ' 2 (h + 1)
      by_cases hcurr : curr = i
      · rw [accRec_succ_succ_of_eq a h hcurr, accRec_succ_succ_of_eq b h hcurr, hcurr]
        exact heq i le_rfl
      · by_cases hgt : curr - left < i
        · have hgc : getChild i curr left = (base + (2 ^ (h + 1) - 1)) + (2 ^ (h + 1) - 2) := by
            rw [getChild_of_gt hgt]; omega
          rw [accRec_succ_succ_of_ne a h hcurr, accRec_succ_succ_of_ne b h hcurr]
          simp only [left, hgt, ↓reduceIte, hgc]
          rw [heq (curr - left) (by omega),
            ih hm1 (base + (2 ^ (h + 1) - 1)) i (by omega) (by omega) heq]
        · have hgc : getChild i curr left = base + (2 ^ (h + 1) - 2) := by
            rw [getChild_of_le (by omega)]; omega
          rw [accRec_succ_succ_of_ne a h hcurr, accRec_succ_succ_of_ne b h hcurr]
          simp only [left, hgt, ↓reduceIte, hgc]
          exact ih hm1 base i hlo (by omega) heq

/-- Core subtree correctness invariant for `accRec` over any `[AddMonoid α]`. -/
private theorem accRec_spec {α : Type*} [AddMonoid α] {t : SouthwestTree α} {I : List α}
    (hval : t.Valid I) :
    ∀ (h : ℕ) (_ : 1 ≤ h) (base i : ℕ),
      ValidSubtree base h →
      base ≤ i → i < base + (2 ^ h - 1) → i < I.length →
      accRec t.data i (base + (2 ^ h - 2)) h = ((I.take (i + 1)).drop base).sum := by
  intro h
  induction h with
  | zero => intro hh; omega
  | succ h ih =>
    cases h with
    | zero =>
      intro _ base i hv hlo hhi hilt
      obtain rfl : i = base := by omega
      have hsz := hval.data_size_eq
      have h1 : nodeHeight (i + 1) = 1 := by simpa using hv.root_height (h := 1) le_rfl
      have hget := hval.getElem_eq (i := i + 1) (by omega) (by omega)
      have hidx0 : i + (2 ^ (0 + 1) - 2) = i := by omega
      have hdrop0 : i + 1 + 1 - 2 ^ 1 = i := by omega
      rw [accRec_one, hidx0, array_getD_eq_getElem t.data 0 (by omega)]
      simpa only [Nat.add_sub_cancel, sliceSum_eq_drop_take, h1, hdrop0] using hget
    | succ h =>
      intro _ base i hv hlo hhi hilt
      have hm1 : 1 ≤ h + 1 := by omega
      have hpow_m : 2 ≤ 2 ^ (h + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm1
      have hpow_succ : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := pow_succ' 2 (h + 1)
      set curr := base + (2 ^ (h + 2) - 2)
      set left := 2 ^ (h + 1)
      set rbase := base + (2 ^ (h + 1) - 1)
      have hsz := hval.data_size_eq
      by_cases hcurr : curr = i
      · have hroot_h : nodeHeight (curr + 1) = h + 2 := by
          have : curr + 1 = base + (2 ^ (h + 2) - 1) := by omega
          rw [this]
          exact hv.root_height (by omega)
        have hget := hval.getElem_eq (i := curr + 1) (by omega) (by omega)
        have hlo_eq : curr + 1 + 1 - 2 ^ nodeHeight (curr + 1) = base := by
          rw [hroot_h]; omega
        simp only [Nat.add_sub_cancel, sliceSum_eq_drop_take, hlo_eq] at hget
        rw [accRec_succ_succ_of_eq t.data h hcurr, array_getD_eq_getElem t.data 0 (by omega)]
        simpa only [hcurr] using hget
      · by_cases hgt : curr - left < i
        · have hgc : getChild i curr left = rbase + (2 ^ (h + 1) - 2) := by
            rw [getChild_of_gt hgt]; omega
          have hlc_lt : curr - left < t.data.size := by omega
          have hlc_h : nodeHeight (curr - left + 1) = h + 1 := by
            have : curr - left + 1 = base + (2 ^ (h + 1) - 1) := by omega
            rw [this]
            exact hv.left.root_height hm1
          have hlc_eq : t.data[curr - left] = ((I.take rbase).drop base).sum := by
            have hget := hval.getElem_eq (i := curr - left + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at hget
            have h1 : curr - left + 1 = rbase := by omega
            have h2 : rbase + 1 - 2 ^ nodeHeight rbase = base := by
              rw [← h1, hlc_h]; omega
            rw [hget, sliceSum_eq_drop_take, h1, h2]
          rw [accRec_succ_succ_of_ne t.data h hcurr]
          simp only [left, hgt, ↓reduceIte, hgc]
          rw [ih hm1 rbase i (hv.right hm1) (by omega) (by omega) hilt,
            array_getD_eq_getElem t.data 0 hlc_lt, hlc_eq, ← List.sum_append,
            ← drop_take_append I (by omega : base ≤ rbase) (by omega : rbase ≤ i + 1)]
        · have hgc : getChild i curr left = base + (2 ^ (h + 1) - 2) := by
            rw [getChild_of_le (by omega)]; omega
          rw [accRec_succ_succ_of_ne t.data h hcurr]
          simp only [left, hgt, ↓reduceIte, hgc]
          exact ih hm1 base i hv.left hlo (by omega) hilt

/-- **Theorem 3 (`thrm:accumulation`, `main.tex:348-350`) — `0`-based accumulate correctness**:
for any valid Southwest Tree `t` over `[AddMonoid α]` and `i < I.length`,
`accumulate0 t i = (I.take (i + 1)).sum`. -/
theorem accumulate0_eq {α : Type*} [AddMonoid α] {t : SouthwestTree α} {I : List α}
    (hv : t.Valid I) {i : ℕ} (hi : i < I.length) :
    accumulate0 t i = (I.take (i + 1)).sum := by
  have hpos : 0 < I.length := by omega
  have hsz : t.size = I.length := hv.size_eq
  have hne : t.size ≠ 0 := by omega
  have hH : 1 ≤ treeHeight I.length := treeHeight_pos hpos
  have hle := le_rootIndex1 I.length
  have hbound : i < 0 + (2 ^ treeHeight I.length - 1) := by
    rw [rootIndex1_eq_two_pow_sub_one] at hle; omega
  have hspec := accRec_spec hv (treeHeight I.length) hH 0 i
    (validSubtree_zero (treeHeight I.length)) (Nat.zero_le i) hbound hi
  simp only [Nat.zero_add, List.drop_zero] at hspec
  rw [accumulate0_of_size_ne_zero hne i, hsz, rootIndex0_eq_two_pow_sub_two]
  exact hspec

/-- **Theorem 3 (`thrm:accumulation`, `main.tex:348-350`) — `1`-based accumulate correctness**:
for any valid Southwest Tree `t` over `[AddMonoid α]` and any `i : ℕ` (in particular any
`1 ≤ i ≤ I.length`), `accumulate t i = (I.take i).sum` while maintaining operand order. -/
theorem accumulate_eq {α : Type*} [AddMonoid α] {t : SouthwestTree α} {I : List α}
    (hv : t.Valid I) (i : ℕ) :
    accumulate t i = (I.take i).sum := by
  by_cases h0 : i = 0 ∨ t.size = 0
  · rw [accumulate_of_zero_or_empty h0]
    rcases h0 with rfl | hsz0
    · simp
    · have hI : I = [] := List.eq_nil_of_length_eq_zero (hv.size_eq.symm.trans hsz0)
      subst hI; simp
  · push Not at h0
    rw [accumulate_of_pos h0.1 h0.2]
    have hsz : t.size = I.length := hv.size_eq
    have hmin_pos : 1 ≤ min i I.length := by omega
    have hlt : min i I.length - 1 < I.length := by omega
    have hacc := accumulate0_eq hv hlt
    rw [hsz, hacc, Nat.sub_add_cancel hmin_pos]
    by_cases hle : i ≤ I.length
    · rw [min_eq_left hle]
    · rw [min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]

/-- Direct composition of Lemma 2 and Theorem 3 (`main.tex:349`): building a Southwest Tree from
`I` and invoking `accumulate` returns `(I.take i).sum` in exact operand order. -/
theorem accumulate_build {α : Type*} [AddMonoid α] (I : List α) (i : ℕ) :
    accumulate (build I.toArray) i = (I.take i).sum :=
  accumulate_eq (build_valid I) i

/-! ## Section 4.1 Proof and Appendices A–C: Traversal Path Decomposition (Eqs. (8)–(14)) -/

/-- Binary traversal path `T = [t_1, ..., t_k]` from root `(curr, h)` to `1`-based node `i`
(`true` = left child / `1`, `false` = right child / `0`, `main.tex:353-355`). -/
@[expose] def pathDirections1 (i curr : ℕ) : ℕ → List Bool
  | 0 => []
  | 1 => []
  | h + 2 =>
    if curr = i then []
    else
      let left := 2 ^ (h + 1)
      if i ≤ curr - left then
        true :: pathDirections1 i (curr - left) (h + 1)
      else
        false :: pathDirections1 i (curr - 1) (h + 1)

/-- Node index `I(a) = 2^{h_r} - 1 - ∑_{j = 1}^a 2^{t_j (h_r - j)}` at step `a` along traversal
path `T` from root height `h_r` (Eq. (8), `main.tex:357`). -/
@[expose] def pathIndex (hr : ℕ) (T : List Bool) (a : ℕ) : ℕ :=
  2 ^ hr - 1 - ∑ j ∈ Finset.range a, 2 ^ (if T.getD j false then hr - (j + 1) else 0)

/-- `0`-based subtree start index `base(a)` reached at step `a` along traversal path `T`. -/
@[expose] def pathBase (hr : ℕ) (T : List Bool) (a : ℕ) : ℕ :=
  ∑ j ∈ Finset.range a, if T.getD j false then 0 else 2 ^ (hr - (j + 1)) - 1

private theorem pathBase_succ (hr : ℕ) (T : List Bool) (a : ℕ) :
    pathBase hr T (a + 1) =
      pathBase hr T a + if T.getD a false then 0 else 2 ^ (hr - (a + 1)) - 1 := by
  unfold pathBase
  exact Finset.sum_range_succ _ a

/-- Parent of a right child: `P_r(i) = i + 1` (Eq. (9) / `eq:parent-right`, `main.tex:369`). -/
@[expose] def rightParent1 (i : ℕ) : ℕ := i + 1

/-- Sibling (left child of parent) of a right child `i`:
`S(i) = i + 1 - 2 ^ (h_{i + 1} - 1)` (Eq. (10), `main.tex:376`). -/
@[expose] def rightSibling1 (i : ℕ) : ℕ :=
  i + 1 - 2 ^ (nodeHeight (i + 1) - 1)

/-- `1`-based positions `R = [r_1, ..., r_ℓ]` of rightward steps (`t_a = false`) in `T`
(`main.tex:363`). -/
@[expose] def rightStepPositions (T : List Bool) : List ℕ :=
  (List.range T.length).filterMap fun j ↦ if T.getD j false then none else some (j + 1)

/-- Fundamental geometric coupling along any traversal path `T` of length `< hr`:
at every step `a ≤ hr - 1`, `pathBase hr T a` defines a valid subtree of height `hr - a` whose
`1`-based root is `pathIndex hr T a`. -/
theorem pathIndex_spec (hr : ℕ) (T : List Bool) :
    ∀ a, a < hr →
      ValidSubtree (pathBase hr T a) (hr - a) ∧
      pathBase hr T a + (2 ^ (hr - a) - 1) = pathIndex hr T a ∧
      ∑ j ∈ Finset.range a, 2 ^ (if T.getD j false then hr - (j + 1) else 0) ≤ 2 ^ hr - 1 := by
  intro a
  induction a with
  | zero =>
    intro _
    refine ⟨by simpa [pathBase] using validSubtree_zero hr, ?_, by simp⟩
    simp [pathBase, pathIndex]
  | succ a ih =>
    intro ha
    obtain ⟨hv, heq, _⟩ := ih (by omega)
    set m := hr - (a + 1)
    have hm1 : 1 ≤ m := by omega
    have hsub : hr - a = m + 1 := by omega
    have hpow_m : 2 ≤ 2 ^ m := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm1
    have hv' : ValidSubtree (pathBase hr T a) (m + 1) := by simpa only [hsub] using hv
    have heq' : pathBase hr T a + (2 ^ (m + 1) - 1) = pathIndex hr T a := by
      simpa only [hsub] using heq
    have hbase_step : pathBase hr T (a + 1) =
        pathBase hr T a + if T.getD a false then 0 else 2 ^ m - 1 :=
      pathBase_succ hr T a
    have hsum_step :
        ∑ j ∈ Finset.range (a + 1), 2 ^ (if T.getD j false then hr - (j + 1) else 0) =
        (∑ j ∈ Finset.range a, 2 ^ (if T.getD j false then hr - (j + 1) else 0)) +
          2 ^ (if T.getD a false then m else 0) :=
      Finset.sum_range_succ _ a
    cases hdir : T.getD a false
    · rw [hbase_step, hdir]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hv_next : ValidSubtree (pathBase hr T a + (2 ^ m - 1)) m := hv'.right hm1
      have hle_next :
          (∑ j ∈ Finset.range a, 2 ^ (if T.getD j false then hr - (j + 1) else 0)) + 1 ≤
            2 ^ hr - 1 := by
        unfold pathIndex at heq'
        omega
      refine ⟨hv_next, ?_, ?_⟩
      · unfold pathIndex at heq' ⊢
        rw [hsum_step, hdir]
        simp only [Bool.false_eq_true, ↓reduceIte, pow_zero]
        omega
      · rw [hsum_step, hdir]
        simp only [Bool.false_eq_true, ↓reduceIte, pow_zero]
        exact hle_next
    · rw [hbase_step, hdir]
      simp only [↓reduceIte, Nat.add_zero]
      have hv_next : ValidSubtree (pathBase hr T a) m := hv'.left
      have hle_next :
          (∑ j ∈ Finset.range a, 2 ^ (if T.getD j false then hr - (j + 1) else 0)) + 2 ^ m ≤
            2 ^ hr - 1 := by
        unfold pathIndex at heq'
        omega
      refine ⟨hv_next, ?_, ?_⟩
      · unfold pathIndex at heq' ⊢
        rw [hsum_step, hdir]
        simp only [↓reduceIte]
        omega
      · rw [hsum_step, hdir]
        simp only [↓reduceIte]
        exact hle_next

/-- Key identity connecting Eqs. (9)–(10) to `pathBase`: at any rightward step `r`
(`1 ≤ r < hr`, `T.getD (r - 1) false = false`), the sibling index `S(I(r))` equals `pathBase hr T r`
and has node height `hr - r`. -/
theorem rightSibling1_pathIndex_eq_pathBase {hr : ℕ} {T : List Bool} {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < hr) (hright : T.getD (r - 1) false = false) :
    rightSibling1 (pathIndex hr T r) = pathBase hr T r ∧
      nodeHeight (rightSibling1 (pathIndex hr T r)) = hr - r := by
  have hprev := pathIndex_spec hr T (r - 1) (by omega)
  have hcur := pathIndex_spec hr T r hr2
  set m := hr - r
  have hm1 : 1 ≤ m := by omega
  have hsub : hr - (r - 1) = m + 1 := by omega
  have hpow_m : 2 ≤ 2 ^ m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm1
  have hbase_step : pathBase hr T r = pathBase hr T (r - 1) + (2 ^ m - 1) := by
    have hstep := pathBase_succ hr T (r - 1)
    rw [Nat.sub_add_cancel hr1, hright] at hstep
    simpa only [Bool.false_eq_true, ↓reduceIte] using hstep
  have hparent_eq : pathIndex hr T r + 1 = pathIndex hr T (r - 1) := by
    have h1 := hprev.2.1
    have h2 := hcur.2.1
    rw [hsub] at h1
    omega
  have hparent_h : nodeHeight (pathIndex hr T r + 1) = m + 1 := by
    rw [hparent_eq, ← hprev.2.1, hsub]
    exact (by simpa only [hsub] using hprev.1 :
      ValidSubtree (pathBase hr T (r - 1)) (m + 1)).root_height (by omega)
  have hsib_eq : rightSibling1 (pathIndex hr T r) = pathBase hr T r := by
    rw [rightSibling1, hparent_h, Nat.add_sub_cancel, hparent_eq, ← hprev.2.1, hsub, hbase_step]
    omega
  refine ⟨hsib_eq, ?_⟩
  rw [hsib_eq, hbase_step]
  have hv_left : ValidSubtree (pathBase hr T (r - 1)) m :=
    (by simpa only [hsub] using hprev.1 : ValidSubtree (pathBase hr T (r - 1)) (m + 1)).left
  exact hv_left.root_height hm1

/-- Left steps (`T.getD j false = true`) leave `pathBase` invariant. -/
private theorem pathBase_eq_of_all_left {hr : ℕ} {T : List Bool} {a b : ℕ} (hab : a ≤ b)
    (hleft : ∀ j, a ≤ j → j < b → T.getD j false = true) :
    pathBase hr T b = pathBase hr T a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]
    · have hab' : a ≤ b := by omega
      have hdir : T.getD b false = true := hleft b hab' (Nat.lt_succ_self b)
      have hstep : pathBase hr T (b + 1) = pathBase hr T b := by
        rw [pathBase_succ, hdir]; simp
      rw [hstep]
      exact ih hab' (fun j hj1 hj2 ↦ hleft j hj1 (Nat.lt_succ_of_lt hj2))

/-- **Appendix A / Eq. (11) (`eq:acc-first`, `main.tex:384, 566-583`)**: when `r₁` is the first
rightward step (`T[j] = true` for all `j < r₁ - 1` and `T[r₁ - 1] = false`),
`A[S(I(r₁))] = ∑_{j = 1}^{S(I(r₁))} I[j]`. -/
theorem appendixA_first_operand {α : Type*} [AddMonoid α] (I : List α) {hr : ℕ} {T : List Bool}
    {r₁ : ℕ} (hr1 : 1 ≤ r₁) (hr2 : r₁ < hr)
    (hbefore : ∀ j, j < r₁ - 1 → T.getD j false = true)
    (hright : T.getD (r₁ - 1) false = false) :
    sliceSum I (rightSibling1 (pathIndex hr T r₁)) =
      (I.take (rightSibling1 (pathIndex hr T r₁))).sum := by
  obtain ⟨hsib, hhsib⟩ := rightSibling1_pathIndex_eq_pathBase (hr := hr) hr1 hr2 hright
  have hbase_prev : pathBase hr T (r₁ - 1) = 0 := by
    simpa [pathBase] using
      pathBase_eq_of_all_left (hr := hr) (T := T) (Nat.zero_le (r₁ - 1))
        (fun j _ hj ↦ hbefore j hj)
  have hbase_r1 : pathBase hr T r₁ = 2 ^ (hr - r₁) - 1 := by
    have hstep := pathBase_succ hr T (r₁ - 1)
    rw [Nat.sub_add_cancel hr1, hright, hbase_prev] at hstep
    simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using hstep
  have hpow : 2 ≤ 2 ^ (hr - r₁) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ hr - r₁)
  rw [sliceSum_eq_drop_take, hhsib, hsib, hbase_r1]
  have hzero : 2 ^ (hr - r₁) - 1 + 1 - 2 ^ (hr - r₁) = 0 := by omega
  rw [hzero, List.drop_zero]

/-- **Appendix B / Eq. (12) (`eq:acc-mth`, `main.tex:391, 607-626`)**: for consecutive rightward
steps `r_prev < r_m` (all steps strictly between them are leftward),
`A[S(I(r_m))] = ∑_{j = S(I(r_prev)) + 1}^{S(I(r_m))} I[j]`. -/
theorem appendixB_mth_operand {α : Type*} [AddMonoid α] (I : List α) {hr : ℕ} {T : List Bool}
    {r_prev r_m : ℕ} (hp1 : 1 ≤ r_prev) (hlt : r_prev < r_m) (hm2 : r_m < hr)
    (hright_prev : T.getD (r_prev - 1) false = false)
    (hbetween : ∀ j, r_prev ≤ j → j < r_m - 1 → T.getD j false = true)
    (hright_m : T.getD (r_m - 1) false = false) :
    sliceSum I (rightSibling1 (pathIndex hr T r_m)) =
      ((I.take (rightSibling1 (pathIndex hr T r_m))).drop
        (rightSibling1 (pathIndex hr T r_prev))).sum := by
  obtain ⟨hsib_p, _⟩ :=
    rightSibling1_pathIndex_eq_pathBase (hr := hr) hp1 (by omega) hright_prev
  obtain ⟨hsib_m, hhsib_m⟩ :=
    rightSibling1_pathIndex_eq_pathBase (hr := hr) (by omega) hm2 hright_m
  have hbase_mid : pathBase hr T (r_m - 1) = pathBase hr T r_prev :=
    pathBase_eq_of_all_left (by omega) hbetween
  have hbase_rm : pathBase hr T r_m = pathBase hr T r_prev + (2 ^ (hr - r_m) - 1) := by
    have hstep := pathBase_succ hr T (r_m - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r_m), hright_m, hbase_mid] at hstep
    simpa only [Bool.false_eq_true, ↓reduceIte] using hstep
  have hpow : 2 ≤ 2 ^ (hr - r_m) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ hr - r_m)
  rw [sliceSum_eq_drop_take, hhsib_m, hsib_m, hsib_p]
  have hlo : pathBase hr T r_m + 1 - 2 ^ (hr - r_m) = pathBase hr T r_prev := by omega
  rw [hlo]

/-- **Appendix C / Eq. (13) (`eq:acc-final`, `main.tex:396, 629-658`)**: at final step `k < hr`,
if `r_last ≤ k` is the last rightward step (covering both `t_k = 0` when `r_last = k` and
`t_k = 1` when `r_last < k`), then `A[I(k)] = ∑_{j = S(I(r_last)) + 1}^{I(k)} I[j]`. -/
theorem appendixC_final_operand {α : Type*} [AddMonoid α] (I : List α) {hr : ℕ} {T : List Bool}
    {r_last k : ℕ} (hl1 : 1 ≤ r_last) (hle : r_last ≤ k) (hk : k < hr)
    (hright_last : T.getD (r_last - 1) false = false)
    (hafter : ∀ j, r_last ≤ j → j < k → T.getD j false = true) :
    sliceSum I (pathIndex hr T k) =
      ((I.take (pathIndex hr T k)).drop (rightSibling1 (pathIndex hr T r_last))).sum := by
  obtain ⟨hsib_l, _⟩ :=
    rightSibling1_pathIndex_eq_pathBase (hr := hr) hl1 (by omega) hright_last
  obtain ⟨hv_k, heq_k, _⟩ := pathIndex_spec hr T k hk
  have hbase_k : pathBase hr T k = pathBase hr T r_last :=
    pathBase_eq_of_all_left hle hafter
  have hh_k : nodeHeight (pathIndex hr T k) = hr - k := by
    rw [← heq_k]
    exact hv_k.root_height (by omega)
  have hpow : 2 ≤ 2 ^ (hr - k) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ hr - k)
  rw [sliceSum_eq_drop_take, hh_k, hsib_l]
  have hlo : pathIndex hr T k + 1 - 2 ^ (hr - k) = pathBase hr T r_last := by omega
  rw [hlo]

/-- Purely leftward traversal boundary case (`R = []`): when every step before `k` is leftward,
`A[I(k)] = ∑_{j = 1}^{I(k)} I[j]`. -/
theorem appendixC_final_operand_no_right {α : Type*} [AddMonoid α] (I : List α) {hr : ℕ}
    {T : List Bool} {k : ℕ} (hk : k < hr) (hall : ∀ j, j < k → T.getD j false = true) :
    sliceSum I (pathIndex hr T k) = (I.take (pathIndex hr T k)).sum := by
  obtain ⟨hv_k, heq_k, _⟩ := pathIndex_spec hr T k hk
  have hbase_k : pathBase hr T k = 0 := by
    simpa [pathBase] using
      pathBase_eq_of_all_left (hr := hr) (T := T) (Nat.zero_le k) (fun j _ hj ↦ hall j hj)
  have hh_k : nodeHeight (pathIndex hr T k) = hr - k := by
    rw [← heq_k]
    exact hv_k.root_height (by omega)
  have hpow : 2 ≤ 2 ^ (hr - k) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ hr - k)
  rw [sliceSum_eq_drop_take, hh_k]
  have hlo : pathIndex hr T k + 1 - 2 ^ (hr - k) = 0 := by omega
  rw [hlo, List.drop_zero]

/-- **Eq. (14) (`main.tex:399-406`) — Telescoping sum along the traversal path**:
the ordered sum of the sibling operands at all rightward steps `r ∈ rightStepPositions T`
followed by the final node operand `sliceSum I (pathIndex hr T k)` equals
`(I.take (pathIndex hr T k)).sum`. -/
theorem path_telescoping_sum {α : Type*} [AddMonoid α] (I : List α) {hr : ℕ} (T : List Bool)
    (hT : T.length < hr) :
    ((rightStepPositions T).map fun r ↦ sliceSum I (rightSibling1 (pathIndex hr T r))).sum +
      sliceSum I (pathIndex hr T T.length) =
      (I.take (pathIndex hr T T.length)).sum := by
  have hpref : ∀ a, a ≤ T.length →
      (((List.range a).filterMap fun j ↦
          if T.getD j false then none else some (j + 1)).map
        fun r ↦ sliceSum I (rightSibling1 (pathIndex hr T r))).sum =
      (I.take (pathBase hr T a)).sum := by
    intro a
    induction a with
    | zero => simp [pathBase]
    | succ a ih =>
      intro ha
      rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih (by omega)]
      cases hdir : T.getD a false
      · have hsib := rightSibling1_pathIndex_eq_pathBase (hr := hr) (T := T) (r := a + 1)
          (by omega) (by omega) (by simpa using hdir)
        have hbase_step : pathBase hr T (a + 1) = pathBase hr T a + (2 ^ (hr - (a + 1)) - 1) := by
          rw [pathBase_succ, hdir]; simp
        have hpow : 2 ≤ 2 ^ (hr - (a + 1)) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ hr - (a + 1))
        have hlo : pathBase hr T (a + 1) + 1 - 2 ^ (hr - (a + 1)) = pathBase hr T a := by omega
        have hslice : sliceSum I (rightSibling1 (pathIndex hr T (a + 1))) =
            ((I.take (pathBase hr T (a + 1))).drop (pathBase hr T a)).sum := by
          rw [sliceSum_eq_drop_take, hsib.2, hsib.1, hlo]
        have hsplit := drop_take_append I (Nat.zero_le (pathBase hr T a))
          (by omega : pathBase hr T a ≤ pathBase hr T (a + 1))
        simp only [List.drop_zero] at hsplit
        simp only [List.filterMap_cons, hdir, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hslice]
        rw [← List.sum_append, ← hsplit]
      · have hbase_step : pathBase hr T (a + 1) = pathBase hr T a := by
          rw [pathBase_succ, hdir]; simp
        simp only [List.filterMap_cons, hdir, ↓reduceIte, List.filterMap_nil, List.map_nil,
          List.sum_nil, add_zero, hbase_step]
  have h1 := hpref T.length le_rfl
  obtain ⟨hv_end, heq_end, _⟩ := pathIndex_spec hr T T.length hT
  have hh_end : nodeHeight (pathIndex hr T T.length) = hr - T.length := by
    rw [← heq_end]
    exact hv_end.root_height (by omega)
  have hpow : 2 ≤ 2 ^ (hr - T.length) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ hr - T.length)
  have hlo : pathIndex hr T T.length + 1 - 2 ^ (hr - T.length) = pathBase hr T T.length := by
    omega
  have hsplit := drop_take_append I (Nat.zero_le (pathBase hr T T.length))
    (by omega : pathBase hr T T.length ≤ pathIndex hr T T.length)
  simp only [List.drop_zero] at hsplit
  rw [rightStepPositions, h1, sliceSum_eq_drop_take, hh_end, hlo, ← List.sum_append, ← hsplit]

/-! ## Theorem 4 (Update): Correctness of Non-Commutative Invertible Update -/

/-- Exact inversion identity (`main.tex:445-450`): in any (possibly non-commutative) `[AddGroup α]`,
applying `invertChildren` at a non-phantom internal node `c` recovers the original entry `I[c]`. -/
theorem invertChildren_recovers_entry {α : Type*} [AddGroup α] {t : SouthwestTree α} {I : List α}
    (hv : t.Valid I) {c : ℕ} (hh : 2 ≤ nodeHeight (c + 1)) (hc : c < I.length) :
    (invertChildren t.data c (2 ^ (nodeHeight (c + 1) - 1)))[c]'(by
        rw [invertChildren_size, hv.data_size_eq]; exact hc) =
      I[c] := by
  have hsz := hv.data_size_eq
  have hclt : c < t.data.size := by omega
  have hnode := hv.node_equation (i := c + 1) hh (by omega)
  have hlc_eq : leftChild1 (c + 1) - 1 = c - 2 ^ (nodeHeight (c + 1) - 1) := by
    have hlc_pos : 1 ≤ leftChild1 (c + 1) :=
      pos_of_nodeHeight_pos (by rw [nodeHeight_leftChild1 hh]; omega)
    rw [leftChild1_eq_sub] at hlc_pos ⊢
    omega
  have hrc_eq : rightChild1 (c + 1) - 1 = c - 1 := by
    rw [rightChild1_eq_sub]; omega
  have hlc_lt : c - 2 ^ (nodeHeight (c + 1) - 1) < t.data.size := by
    have h1 := leftChild1_lt_rightChild1 hh
    have h2 := rightChild1_lt_self (by omega : 1 ≤ c + 1)
    omega
  have hrc_lt : c - 1 < t.data.size := by omega
  rw [invertChildren_getElem_self t.data hclt, array_getD_eq_getElem t.data 0 hrc_lt,
    array_getD_eq_getElem t.data 0 hlc_lt]
  simp only [Nat.add_sub_cancel, hlc_eq, hrc_eq] at hnode
  rw [hnode, add_assoc, add_assoc, neg_add_cancel_left, neg_add_cancel_left]

/-- Combined frame + postcondition invariant for `updateRec` on any valid subtree `(base, h)`
over any (possibly non-commutative) `[AddGroup α]`. -/
private theorem updateRec_spec {α : Type*} [AddGroup α] (I : List α) (i : ℕ) (d : α)
    (hilt : i < I.length) :
    ∀ (h : ℕ) (_ : 1 ≤ h) (base : ℕ) (a : Array α),
      a.size = I.length →
      ValidSubtree base h →
      base ≤ i → i < base + (2 ^ h - 1) →
      (∀ k, base ≤ k → k < base + (2 ^ h - 1) → (hk : k < a.size) → a[k] = sliceSum I (k + 1)) →
      (∀ k (hk : k < a.size), k < base ∨ base + (2 ^ h - 1) ≤ k →
        (updateRec a i d (base + (2 ^ h - 2)) h)[k]'(by simp [hk]) = a[k]) ∧
      (∀ k (hk : k < a.size), base ≤ k → k < base + (2 ^ h - 1) →
        (updateRec a i d (base + (2 ^ h - 2)) h)[k]'(by simp [hk]) =
          sliceSum (addAt I i d) (k + 1)) := by
  intro h
  induction h with
  | zero => intro hh; omega
  | succ h ih =>
    cases h with
    | zero =>
      intro _ base a hsz hv hi_lo hi_hi hsub
      obtain rfl : base = i := by omega
      have hia : base < a.size := by omega
      have hupd1 : updateRec a base d (base + (2 ^ 1 - 2)) 1 = a.set base (a[base] + d) hia := by
        simp only [updateRec_one, hia, ↓reduceDIte]
      simp only [hupd1]
      constructor
      · intro k hk hout
        exact Array.getElem_set_ne hia hk (by omega : base ≠ k)
      · intro k hk hlo hhi
        obtain rfl : k = base := by omega
        rw [Array.getElem_set_self, hsub k le_rfl (by omega) hia, sliceSum_addAt_self I d hilt]
    | succ h =>
      intro _ base a hsz hv hi_lo hi_hi hsub
      have hm1 : 1 ≤ h + 1 := by omega
      have hpow_m : 2 ≤ 2 ^ (h + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm1
      have hpow_succ : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := pow_succ' 2 (h + 1)
      set curr := base + (2 ^ (h + 2) - 2)
      set left := 2 ^ (h + 1)
      set rbase := base + (2 ^ (h + 1) - 1)
      by_cases hcurr_eq : curr = i
      · have hia : i < a.size := by omega
        have hupd : updateRec a i d curr (h + 2) = a.set i (a[i] + d) hia := by
          simp only [updateRec_succ_succ_of_eq a d h hcurr_eq, hia, ↓reduceDIte]
        simp only [hupd]
        constructor
        · intro k hk hout
          exact Array.getElem_set_ne hia hk (by omega)
        · intro k hk hlo hhi
          by_cases hki : k = i
          · obtain rfl : k = i := hki
            rw [Array.getElem_set_self, hsub k hlo hhi hia, sliceSum_addAt_self I d hilt]
          · rw [Array.getElem_set_ne hia hk (Ne.symm hki), hsub k hlo hhi hk,
              sliceSum_addAt_eq_of_ne I d (Or.inl (by omega))]
      · have hupd : updateRec a i d curr (h + 2) =
            combineChildren
              (updateRec (invertChildren a curr left) i d (getChild i curr left) (h + 1))
              curr left :=
          updateRec_succ_succ_of_ne a d h hcurr_eq
        simp only [hupd]
        set a₁ := invertChildren a curr left
        have hsz₁ : a₁.size = I.length := by simp [a₁, hsz]
        have ha₁_ne : ∀ k (hk : k < a.size), k ≠ curr → a₁[k]'(by simp [a₁, hk]) = a[k] :=
          fun k hk hne ↦ invertChildren_getElem_ne a hk (Ne.symm hne)
        have ha₁_curr : ∀ (hc : curr < a.size),
            a₁[curr]'(by simp [a₁, hc]) = I[curr]'(by omega) := by
          intro hc
          have hcurr_h : nodeHeight (curr + 1) = h + 2 := by
            have : curr + 1 = base + (2 ^ (h + 2) - 1) := by omega
            rw [this]
            exact hv.root_height (by omega)
          have hlc_lt : curr - left < a.size := by omega
          have hrc_lt : curr - 1 < a.size := by omega
          have hlc_eq : curr - left + 1 = leftChild1 (curr + 1) := by
            rw [leftChild1_eq_sub, hcurr_h]; change curr - left + 1 = curr + 1 - left; omega
          have hrc_eq : curr - 1 + 1 = rightChild1 (curr + 1) := by
            rw [rightChild1_eq_sub]; omega
          have hslice := sliceSum_internal I (i := curr + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hslice
          have hcurr_val : a[curr] = sliceSum I (curr + 1) := hsub curr (by omega) (by omega) hc
          have hlc_val : a[curr - left] = sliceSum I (leftChild1 (curr + 1)) := by
            rw [← hlc_eq]; exact hsub (curr - left) (by omega) (by omega) hlc_lt
          have hrc_val : a[curr - 1] = sliceSum I (rightChild1 (curr + 1)) := by
            rw [← hrc_eq]; exact hsub (curr - 1) (by omega) (by omega) hrc_lt
          rw [invertChildren_getElem_self a hc, array_getD_eq_getElem a 0 hrc_lt,
            array_getD_eq_getElem a 0 hlc_lt, hcurr_val, hslice, ← hlc_val, ← hrc_val,
            add_assoc, add_assoc, neg_add_cancel_left, neg_add_cancel_left]
        set a₂ := updateRec a₁ i d (getChild i curr left) (h + 1)
        have hsz₂ : a₂.size = I.length := by simp [a₂, hsz₁]
        have ha₂_props :
            (∀ k (hk : k < a.size), k < base ∨ base + (2 ^ (h + 2) - 1) ≤ k →
              a₂[k]'(by omega) = a[k]) ∧
            (∀ (hc : curr < a.size), a₂[curr]'(by omega) = I[curr]'(by omega)) ∧
            (∀ k (hk : k < a.size), base ≤ k → k < curr →
              a₂[k]'(by omega) = sliceSum (addAt I i d) (k + 1)) := by
          by_cases hgo_left : i ≤ curr - left
          · have hgc : getChild i curr left = base + (2 ^ (h + 1) - 2) := by
              rw [getChild_of_le hgo_left]; omega
            have hsub_l : ∀ k, base ≤ k → k < base + (2 ^ (h + 1) - 1) → (hk : k < a₁.size) →
                a₁[k] = sliceSum I (k + 1) := by
              intro k hlo hhi hk
              rw [ha₁_ne k (by omega) (by omega)]
              exact hsub k hlo (by omega) (by omega)
            have hspec_l := ih hm1 base a₁ hsz₁ hv.left hi_lo (by omega) hsub_l
            rw [← hgc] at hspec_l
            refine ⟨?_, ?_, ?_⟩
            · intro k hk hout
              exact (hspec_l.1 k (by omega) (by omega)).trans (ha₁_ne k hk (by omega))
            · intro hc
              exact (hspec_l.1 curr (by omega) (Or.inr (by omega))).trans (ha₁_curr hc)
            · intro k hk hlo hhi
              by_cases hk_l : k < rbase
              · exact hspec_l.2 k (by omega) hlo (by omega)
              · have hfr := hspec_l.1 k (by omega) (Or.inr (by omega))
                have hne := ha₁_ne k hk (by omega)
                have hlow_r := (hv.right hm1).slice_lower_ge (i := k + 1) (by omega) (by omega)
                rw [hfr, hne, hsub k hlo (by omega) hk,
                  sliceSum_addAt_eq_of_ne I d (Or.inr (by omega))]
          · have hgc : getChild i curr left = rbase + (2 ^ (h + 1) - 2) := by
              rw [getChild_of_gt (by omega)]; omega
            have hsub_r : ∀ k, rbase ≤ k → k < rbase + (2 ^ (h + 1) - 1) → (hk : k < a₁.size) →
                a₁[k] = sliceSum I (k + 1) := by
              intro k hlo hhi hk
              rw [ha₁_ne k (by omega) (by omega)]
              exact hsub k (by omega) (by omega) (by omega)
            have hspec_r := ih hm1 rbase a₁ hsz₁ (hv.right hm1) (by omega) (by omega) hsub_r
            rw [← hgc] at hspec_r
            refine ⟨?_, ?_, ?_⟩
            · intro k hk hout
              exact (hspec_r.1 k (by omega) (by omega)).trans (ha₁_ne k hk (by omega))
            · intro hc
              exact (hspec_r.1 curr (by omega) (Or.inr (by omega))).trans (ha₁_curr hc)
            · intro k hk hlo hhi
              by_cases hk_l : k < rbase
              · have hfr := hspec_r.1 k (by omega) (Or.inl hk_l)
                have hne := ha₁_ne k hk (by omega)
                rw [hfr, hne, hsub k hlo (by omega) hk,
                  sliceSum_addAt_eq_of_ne I d (Or.inl (by omega))]
              · exact hspec_r.2 k (by omega) (by omega) (by omega)
        constructor
        · intro k hk hout
          have hk2 : k < a₂.size := by omega
          rw [combineChildren_getElem_ne a₂ hk2 (by omega), ha₂_props.1 k hk hout]
        · intro k hk hlo hhi
          have hk2 : k < a₂.size := by omega
          by_cases hkc : k = curr
          · subst hkc
            have hcurr_lt : curr < a₂.size := by omega
            have hlc_lt : curr - left < a₂.size := by omega
            have hrc_lt : curr - 1 < a₂.size := by omega
            have hcurr_h : nodeHeight (curr + 1) = h + 2 := by
              have : curr + 1 = base + (2 ^ (h + 2) - 1) := by omega
              rw [this]
              exact hv.root_height (by omega)
            have hlc_eq : curr - left + 1 = leftChild1 (curr + 1) := by
              rw [leftChild1_eq_sub, hcurr_h]; change curr - left + 1 = curr + 1 - left; omega
            have hrc_eq : curr - 1 + 1 = rightChild1 (curr + 1) := by
              rw [rightChild1_eq_sub]; omega
            have hlc_val : a₂[curr - left] = sliceSum (addAt I i d) (leftChild1 (curr + 1)) := by
              rw [← hlc_eq]; exact ha₂_props.2.2 (curr - left) (by omega) (by omega) (by omega)
            have hrc_val : a₂[curr - 1] = sliceSum (addAt I i d) (rightChild1 (curr + 1)) := by
              rw [← hrc_eq]; exact ha₂_props.2.2 (curr - 1) (by omega) (by omega) (by omega)
            have hself_val : a₂[curr] = (addAt I i d)[curr]'(by rw [length_addAt]; omega) := by
              rw [ha₂_props.2.1 hk]
              unfold addAt
              exact (List.getElem_set_ne (Ne.symm hcurr_eq) (by rw [List.length_set]; omega)).symm
            rw [combineChildren_getElem_self a₂ hcurr_lt, array_getD_eq_getElem a₂ 0 hlc_lt,
              array_getD_eq_getElem a₂ 0 hrc_lt, hlc_val, hrc_val, hself_val]
            have hgoal := sliceSum_internal (addAt I i d) (i := curr + 1) (by omega)
              (by rw [length_addAt]; omega)
            simpa only [Nat.add_sub_cancel] using hgoal.symm
          · rw [combineChildren_getElem_ne a₂ hk2 (Ne.symm hkc)]
            exact ha₂_props.2.2 k hk hlo (by omega)

/-- **Theorem 4 (Update, `main.tex:437-464`) — `0`-based update correctness**: for any valid
Southwest Tree `t` over any (possibly non-commutative) `[AddGroup α]`, `update0 t i d` is valid
for `addAt I i d` (for all `i : ℕ`, with out-of-bounds `i ≥ I.length` a no-op). -/
theorem update0_valid {α : Type*} [AddGroup α] {t : SouthwestTree α} {I : List α}
    (hv : t.Valid I) (i : ℕ) (d : α) :
    (update0 t i d).Valid (addAt I i d) := by
  have hsz := hv.data_size_eq
  have htsize : t.size = I.length := hv.size_eq
  by_cases hi : i < I.length
  · have hpos : 0 < I.length := by omega
    have hH : 1 ≤ treeHeight I.length := treeHeight_pos hpos
    have hle := le_rootIndex1 I.length
    have hbound : i < 0 + (2 ^ treeHeight I.length - 1) := by
      rw [rootIndex1_eq_two_pow_sub_one] at hle; omega
    have hsub : ∀ k, 0 ≤ k → k < 0 + (2 ^ treeHeight I.length - 1) → (hk : k < t.data.size) →
        t.data[k] = sliceSum I (k + 1) := by
      intro k _ _ hk
      simpa only [Nat.add_sub_cancel] using hv.getElem_eq (i := k + 1) (by omega) (by omega)
    have hspec := updateRec_spec I i d hi (treeHeight I.length) hH 0 t.data hsz
      (validSubtree_zero (treeHeight I.length)) (Nat.zero_le i) hbound hsub
    have hit : i < t.size := by omega
    have hdata : (update0 t i d).data =
        updateRec t.data i d (0 + (2 ^ treeHeight I.length - 2)) (treeHeight I.length) := by
      rw [update0_of_lt hit d, htsize, rootIndex0_eq_two_pow_sub_two, Nat.zero_add]
    refine SouthwestTree.Valid.mk (by simp [hdata, hsz, length_addAt]) fun j hj1 hj2 ↦ ?_
    have hj_lt : j - 1 < t.data.size := by simp [hdata] at hj2; omega
    have hj_bound : j - 1 < 0 + (2 ^ treeHeight I.length - 1) := by
      rw [rootIndex1_eq_two_pow_sub_one] at hle; omega
    have hgoal := hspec.2 (j - 1) hj_lt (Nat.zero_le _) hj_bound
    have hadd : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    simpa only [hdata, hadd] using hgoal
  · have hge : t.size ≤ i := by omega
    have hadd_eq : addAt I i d = I := addAt_of_length_le d (by omega)
    rw [hadd_eq, update0_of_le hge d]
    exact hv

/-- **Theorem 4 (Update, `main.tex:437-464`) — `1`-based update correctness**: for any valid
Southwest Tree `t` over any non-commutative `[AddGroup α]` and valid `1`-based index
`1 ≤ i ≤ I.length`, `update t i d` is valid for `addAt I (i - 1) d` (setting `I[i] := I[i] + d`
while maintaining operand order). -/
theorem update_valid {α : Type*} [AddGroup α] {t : SouthwestTree α} {I : List α}
    (hv : t.Valid I) {i : ℕ} (hi1 : 1 ≤ i) (d : α) :
    (update t i d).Valid (addAt I (i - 1) d) := by
  have hne : i ≠ 0 := by omega
  rw [update_of_ne_zero t hne d]
  exact update0_valid hv (i - 1) d

/-- Direct composition of Lemma 2 and Theorem 4 (`main.tex:438`): building from `I` and applying
`update i d` produces a valid Southwest Tree for `addAt I (i - 1) d`. -/
theorem update_build_valid {α : Type*} [AddGroup α] (I : List α) {i : ℕ} (hi1 : 1 ≤ i) (d : α) :
    (update (build I.toArray) i d).Valid (addAt I (i - 1) d) :=
  update_valid (build_valid I) hi1 d

/-- Closing the loop between Theorems 3 and 4 (`main.tex:463`): after `update t i d`,
`accumulate (update t i d) j` returns the updated ordered prefix sum
`((addAt I (i - 1) d).take j).sum` for every `j : ℕ`. -/
theorem accumulate_update {α : Type*} [AddGroup α] {t : SouthwestTree α} {I : List α}
    (hv : t.Valid I) {i : ℕ} (hi1 : 1 ≤ i) (d : α) (j : ℕ) :
    accumulate (update t i d) j = ((addAt I (i - 1) d).take j).sum :=
  accumulate_eq (update_valid hv hi1 d) j

/-! ## Dynamic State-Transition Specification Refinement (`CslibFrontier`) -/

/-- Native step execution of `SouthwestTree α` on `Cslib.DataStructure.PrefixSums.Op α`
(with unit trace; timed execution with step-count traces is provided in `Complexity.lean`). -/
@[expose] def southwestExec {α : Type} [AddGroup α] :
    Execution (partialSumsSpec α) (SouthwestTree α) Unit
  | t, .add pos δ, (), t', () => t' = update0 t pos δ
  | t, .sum len, a, t', () => t' = t ∧ a = accumulate t len

/-- `SouthwestTree α` is a sound, total semantic implementation of the non-commutative
Partial Sums specification `partialSumsSpec α` (Definition 1, Theorems 3 and 4). -/
def southwestImpl (α : Type) [AddGroup α] :
    StateTransitionImpl (partialSumsSpec α) (southwestExec (α := α)) :=
  StateTransitionImpl.ofFn
    (rep := fun I t ↦ t.Valid I)
    (total := fun {I t} o _ _ ↦ by
      cases o with
      | add pos δ => exact ⟨(), update0 t pos δ, (), rfl⟩
      | sum len => exact ⟨accumulate t len, t, (), rfl, rfl⟩)
    (correct := fun {I t o a t' _} hr _ hexec ↦ by
      cases o with
      | add pos δ =>
        cases a
        subst hexec
        exact ⟨rfl, update0_valid hr pos δ⟩
      | sum len =>
        rcases hexec with ⟨rfl, rfl⟩
        exact ⟨accumulate_eq hr len, hr⟩)

/-- Every adaptive client execution on a valid `SouthwestTree α` computes the exact same result
and post-state as the mathematical `partialSumsSpec α` specification. -/
theorem southwestImpl_correct_client {α : Type} [AddGroup α] {β : Type*}
    (p : (partialSumsSpec α).Client β) {I : List α} {t t' : SouthwestTree α} {b : β}
    {traces : List Unit} (hr : t.Valid I)
    (he : Executes (southwestExec (α := α)) p t b t' traces) :
    b = (partialSumsSpec α).clientResult I p ∧
      t'.Valid ((partialSumsSpec α).clientState I p) := by
  have hvalid : (partialSumsSpec α).ValidHistory I ((partialSumsSpec α).clientHistory I p) :=
    (partialSumsSpec α).validHistory_of_forall_valid (fun _ _ ↦ trivial) I _
  exact (southwestImpl α).correct_client hr hvalid he

end Papers.arxiv_2502_01603
