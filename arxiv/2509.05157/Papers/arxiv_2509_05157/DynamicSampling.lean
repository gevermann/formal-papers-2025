module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Resource
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Nodup

/-!
# Appendix A: Sampling Elements from Dynamic Lists (`sec:sampling`)

This module formalizes the dynamic list uniform-sampling data structure of Appendix A
(`main.tex`, lines 661–670).

A dynamic list `L = [e₁, ..., e_l]` is maintained simultaneously as a 1-indexed complete binary
tree `T` (root at node `1`; children of node `i` are left child `2i` and right child `2i + 1`)
together with `λ = ⌈log₂(l + 1)⌉` level doubly-linked lists `T₁, ..., T_λ`.

* **Insert (`insert`)** appends a new element at position `l + 1` (updating the last node's parent
  pointer and advancing `λ` when `l + 1 = 2^λ`) in worst-case `O(1)` (`≤ 6`) pointer operations.
* **Delete (`delete`)** replaces the deleted element at position `idx` with the last element `e_l`
  and removes position `l` (decrementing `λ` when `l = 2^(λ - 1)`) in worst-case `O(1)` (`≤ 6`)
  pointer operations.
* **Sample (`treeLookup` / `uniformSample`)** draws `t ∈ {1, ..., l}` uniformly at random and
  descends from the root along the binary representation `1 a₁ ... a_b` of `t` (left on `0`, right
  on `1`), reaching node `t` in `b + 1 = ⌊log₂ t⌋ + 1 ≤ ⌊log₂ l⌋ + 1 = O(log l)` worst-case steps
  and outputting the exact uniform distribution `PMF.uniformOfFinset` over the current elements.

## Main definitions

* `binaryPath`, `followPath`: binary-digit root-to-node path encoding for a 1-indexed complete
  binary tree.
* `DynamicListTree`: concrete complete-binary-tree and level-count representation of a dynamic list.
* `dynamicListSpec`, `dynamicListImpl`: `Cslib.DataStructure.StateTransitionSpec` and concrete
  `StateTransitionImpl` with worst-case `O(1)` updates and `O(log n)` indexed lookups.
* `DynamicAdjSampler`: per-vertex `DynamicListTree` collection for a dynamic simple graph on
  `Fin n`, supporting `O(1)` worst-case edge updates and `O(log n)` uniform incident-edge sampling.

## Main results

* `followPath_binaryPath`, `length_binaryPath`: binary traversal from root `1` reaches exact node
  `t` in `Nat.log 2 t` bit steps.
* `dynamicListImpl_bound`: worst-case `O(1)` (`≤ 6`) insert/delete and `O(log n)`
  (`≤ Nat.log 2 s.card + 1`) tree-traversal step certificate.
* `uniformSample_eq_uniformOfFinset`: sampling a uniform `t ∈ {1, ..., l}` and traversing `T`
  along `binaryPath t` yields the exact uniform distribution on the current set.
* `DynamicAdjSampler.update_steps_le`, `DynamicAdjSampler.sampleTwoOut_steps_le`: `O(1)` edge
  updates and `O(n log n)` total time to sample a random `2`-out contraction.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open Cslib.DataStructure Cslib.Probability

/-! ### Complete binary tree binary-digit addressing (Appendix A, line 666) -/

/-- Binary-digit path from the root `1` to node `t ≥ 1` in a 1-indexed complete binary tree:
if `t = (1 a₁ ... a_b)₂`, returns `[a₁, ..., a_b]` where `false` means left child (`2i`) and
`true` means right child (`2i + 1`). -/
def binaryPath : ℕ → List Bool
  | 0 => []
  | 1 => []
  | n + 2 => binaryPath ((n + 2) / 2) ++ [decide ((n + 2) % 2 = 1)]

/-- Descend a 1-indexed complete binary tree starting at node `idx` following bit directions. -/
def followPath (idx : ℕ) : List Bool → ℕ
  | [] => idx
  | b :: bs => followPath (if b then 2 * idx + 1 else 2 * idx) bs

/-- Following a concatenated bit path composes `followPath`. -/
theorem followPath_append (idx : ℕ) (p q : List Bool) :
    followPath idx (p ++ q) = followPath (followPath idx p) q := by
  induction p generalizing idx with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, followPath]
    exact ih _

/-- Starting from root `1`, following `binaryPath t` lands at exact node index `t` for `t ≥ 1`. -/
theorem followPath_binaryPath : ∀ {t : ℕ}, 1 ≤ t → followPath 1 (binaryPath t) = t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    match t with
    | 0 => omega
    | 1 => simp [binaryPath, followPath]
    | n + 2 =>
      have hdiv_lt : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
      have hdiv_ge : 1 ≤ (n + 2) / 2 := by omega
      unfold binaryPath
      rw [followPath_append, ih ((n + 2) / 2) hdiv_lt hdiv_ge]
      rcases Nat.mod_two_eq_zero_or_one (n + 2) with hmod | hmod <;>
        simp [followPath, hmod] <;> omega

/-- The length of `binaryPath t` is `Nat.log 2 t` for all `t ≥ 1`. -/
theorem length_binaryPath : ∀ {t : ℕ}, 1 ≤ t → (binaryPath t).length = Nat.log 2 t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    match t with
    | 0 => omega
    | 1 => simp [binaryPath]
    | n + 2 =>
      have hdiv_lt : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
      have hdiv_ge : 1 ≤ (n + 2) / 2 := by omega
      unfold binaryPath
      rw [List.length_append, List.length_singleton, ih ((n + 2) / 2) hdiv_lt hdiv_ge]
      symm
      exact Nat.log_of_one_lt_of_le (by omega) (by omega)

/-- Number of levels `⌈log₂(l + 1)⌉` of a complete binary tree with `l` nodes. -/
def treeLevelCount (l : ℕ) : ℕ :=
  if l = 0 then 0 else Nat.log 2 l + 1

/-- Every node `t` with `1 ≤ t ≤ l` has path length at most `Nat.log 2 l`. -/
theorem length_binaryPath_le {t l : ℕ} (ht : 1 ≤ t) (htl : t ≤ l) :
    (binaryPath t).length ≤ Nat.log 2 l := by
  rw [length_binaryPath ht]
  exact Nat.log_mono_right htl

/-! ### Concrete complete-binary-tree dynamic list data structure -/

/-- Concrete state of the Appendix A dynamic-list sampling structure:
* `elems` stores `[e₁, ..., e_l]` in level-order (node `i ∈ {1, ..., l}` holds `elems[i - 1]`),
* `numLevels` caches `λ = ⌈log₂(l + 1)⌉`, updated in `O(1)` on insert/delete. -/
@[ext]
structure DynamicListTree (α : Type*) where
  /-- Current elements in complete-binary-tree level order (node `i` is `elems[i - 1]`). -/
  elems : List α
  /-- Cached number of levels `λ` of the complete binary tree. -/
  numLevels : ℕ

namespace DynamicListTree

variable {α : Type*}

/-- Empty complete binary tree. -/
def empty : DynamicListTree α := ⟨[], 0⟩

/-- Invariant: elements are duplicate-free and `numLevels` equals `treeLevelCount elems.length`. -/
def Valid (T : DynamicListTree α) : Prop :=
  T.elems.Nodup ∧ T.numLevels = treeLevelCount T.elems.length

/-- The empty tree satisfies `Valid`. -/
theorem valid_empty : (empty : DynamicListTree α).Valid :=
  ⟨List.nodup_nil, rfl⟩

/-- Current size `l` of the dynamic list. -/
def size (T : DynamicListTree α) : ℕ := T.elems.length

/-- Traverse the 1-indexed complete binary tree from the root `1` following `binaryPath t`,
returning `(element?, steps)` where `steps = (binaryPath t).length + 1`. -/
def treeLookup (T : DynamicListTree α) (t : ℕ) : Option α × ℕ :=
  let path := binaryPath t
  let node := followPath 1 path
  (if h : 1 ≤ node ∧ node ≤ T.elems.length then
     some (T.elems[node - 1]'(by omega))
   else none,
   path.length + 1)

/-- For `1 ≤ t ≤ l`, `treeLookup T t` returns `some T.elems[t - 1]` in `Nat.log 2 t + 1` steps. -/
theorem treeLookup_eq_some (T : DynamicListTree α) {t : ℕ} (ht1 : 1 ≤ t)
    (htl : t ≤ T.elems.length) :
    (T.treeLookup t).1 = some (T.elems[t - 1]'(by omega)) := by
  unfold treeLookup
  dsimp only
  have hnode : followPath 1 (binaryPath t) = t := followPath_binaryPath ht1
  simp [hnode, ht1, htl]

/-- Step count of `treeLookup T t` is bounded by `Nat.log 2 T.elems.length + 1` for `1 ≤ t ≤ l`. -/
theorem treeLookup_steps_le (T : DynamicListTree α) {t : ℕ} (ht1 : 1 ≤ t)
    (htl : t ≤ T.elems.length) :
    (T.treeLookup t).2 ≤ Nat.log 2 T.elems.length + 1 := by
  unfold treeLookup
  dsimp only
  exact Nat.add_le_add_right (length_binaryPath_le ht1 htl) 1

/-- Update `numLevels` in `O(1)` when increasing length from `l` to `l + 1`:
level increases by `1` iff `l = 0` or `l + 1 = 2 ^ numLevels`. -/
private def incLevels (l numLevels : ℕ) : ℕ :=
  if l = 0 then 1 else if l + 1 = 2 ^ numLevels then numLevels + 1 else numLevels

private theorem incLevels_eq (l : ℕ) :
    incLevels l (treeLevelCount l) = treeLevelCount (l + 1) := by
  unfold incLevels treeLevelCount
  by_cases hl : l = 0
  · subst hl; simp
  · simp only [hl, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    have hlo : 2 ^ Nat.log 2 l ≤ l := Nat.pow_log_le_self 2 hl
    have hhi : l < 2 ^ (Nat.log 2 l + 1) := Nat.lt_pow_succ_log_self (by omega) l
    by_cases heq : l + 1 = 2 ^ (Nat.log 2 l + 1)
    · simp only [heq, ↓reduceIte]
      have hlog : Nat.log 2 (2 ^ (Nat.log 2 l + 1)) = Nat.log 2 l + 1 :=
        Nat.log_pow (by omega) _
      omega
    · simp only [heq, ↓reduceIte]
      have hlt : l + 1 < 2 ^ (Nat.log 2 l + 1) := by omega
      have hge : 2 ^ Nat.log 2 l ≤ l + 1 := by omega
      have hlog1 : Nat.log 2 l ≤ Nat.log 2 (l + 1) := Nat.log_mono_right (by omega)
      have hlog2 : Nat.log 2 (l + 1) < Nat.log 2 l + 1 :=
        (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
      omega

/-- Update `numLevels` in `O(1)` when decreasing length from `l` to `l - 1` (`l ≥ 1`):
level decreases by `1` iff `l = 2 ^ (numLevels - 1)`. -/
private def decLevels (l numLevels : ℕ) : ℕ :=
  if l ≤ 1 then 0 else if l = 2 ^ (numLevels - 1) then numLevels - 1 else numLevels

private theorem decLevels_eq {l : ℕ} (hl : 1 ≤ l) :
    decLevels l (treeLevelCount l) = treeLevelCount (l - 1) := by
  unfold decLevels treeLevelCount
  by_cases hl1 : l = 1
  · subst hl1; rfl
  · have hl2 : ¬l ≤ 1 := by omega
    have hl0 : l ≠ 0 := by omega
    have hlm0 : l - 1 ≠ 0 := by omega
    rw [ite_eq_right hl2, ite_eq_right hl0, ite_eq_right hlm0, Nat.add_sub_cancel]
    have hlo : 2 ^ Nat.log 2 l ≤ l := Nat.pow_log_le_self 2 hl0
    split_ifs with heq
    · have hpos : 1 ≤ Nat.log 2 l := by
        have : 2 ≤ 2 ^ Nat.log 2 l := by omega
        by_contra h0
        have h0' : Nat.log 2 l = 0 := by omega
        rw [h0'] at this
        omega
      have hlt : l - 1 < 2 ^ Nat.log 2 l := by omega
      have hge : 2 ^ (Nat.log 2 l - 1) ≤ l - 1 := by
        have hpow : 2 ^ Nat.log 2 l = 2 * 2 ^ (Nat.log 2 l - 1) := by
          rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
        have h1 : 1 ≤ 2 ^ (Nat.log 2 l - 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have hlog_ge : Nat.log 2 l - 1 ≤ Nat.log 2 (l - 1) :=
        (Nat.le_log_iff_pow_le (by omega) hlm0).mpr hge
      have hlog_lt : Nat.log 2 (l - 1) < Nat.log 2 l :=
        (Nat.log_lt_iff_lt_pow (by omega) hlm0).mpr hlt
      omega
    · have hge : 2 ^ Nat.log 2 l ≤ l - 1 := by omega
      have hlog1 : Nat.log 2 l ≤ Nat.log 2 (l - 1) :=
        (Nat.le_log_iff_pow_le (by omega) hlm0).mpr hge
      have hlog2 : Nat.log 2 (l - 1) ≤ Nat.log 2 l := Nat.log_mono_right (by omega)
      omega

/-- Swap-with-last deletion of `a` from a list (mirrors Appendix A, line 670: replace `e` on `T`
with the last element of `L` and drop the last position). -/
private def swapDelete [DecidableEq α] (a : α) (xs : List α) : List α :=
  match xs.idxOf? a with
  | none => xs
  | some idx =>
    match xs.getLast? with
    | none => xs
    | some lastVal =>
      if idx + 1 = xs.length then xs.dropLast
      else (xs.set idx lastVal).dropLast

private theorem swapDelete_mem_iff [DecidableEq α] {a : α} {xs : List α} (hnd : xs.Nodup) (x : α) :
    x ∈ swapDelete a xs ↔ x ∈ xs ∧ x ≠ a := by
  unfold swapDelete
  cases hidx : xs.idxOf? a with
  | none =>
    have hnot : a ∉ xs := List.idxOf?_eq_none_iff.mp hidx
    constructor
    · intro hx; exact ⟨hx, fun h => hnot (h ▸ hx)⟩
    · intro hx; exact hx.1
  | some idx =>
    obtain ⟨hlt, hget, _⟩ := List.idxOf?_eq_some_iff.mp hidx
    have hne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : xs.getLast? = some (xs.getLast hne) := List.getLast?_eq_some_getLast hne
    rw [hlast]
    dsimp only
    have hsplit : xs = xs.dropLast ++ [xs.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hlen_dl : xs.dropLast.length = xs.length - 1 := List.length_dropLast
    split_ifs with heq
    · have hlast_eq : xs.getLast hne = a := by
        rw [List.getLast_eq_getElem]
        have hidx_eq : xs.length - 1 = idx := by omega
        simp [hidx_eq, hget]
      have hnd' : xs.dropLast.Nodup ∧ xs.getLast hne ∉ xs.dropLast := by
        have := hsplit ▸ hnd
        rw [List.nodup_append] at this
        exact ⟨this.1, fun hm => this.2.2 _ hm _ (List.mem_singleton_self _) rfl⟩
      constructor
      · intro hx
        refine ⟨by rw [hsplit]; exact List.mem_append_left _ hx, fun hxa => ?_⟩
        rw [hxa, ← hlast_eq] at hx
        exact hnd'.2 hx
      · rintro ⟨hx, hxa⟩
        rw [hsplit, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hx
        · exact absurd hlast_eq hxa
    · have hidx_dl : idx < xs.dropLast.length := by omega
      have hset_dl : (xs.set idx (xs.getLast hne)).dropLast =
          xs.dropLast.set idx (xs.getLast hne) := by
        apply List.ext_getElem
        · simp [List.length_dropLast, List.length_set]
        · intro i hi₁ hi₂
          rw [List.getElem_dropLast, List.getElem_set, List.getElem_set]
          split_ifs <;> simp [List.getElem_dropLast]
      rw [hset_dl]
      have hdl_get : xs.dropLast[idx]'hidx_dl = a := by
        rw [List.getElem_dropLast]; exact hget
      have hnd_split := hsplit ▸ hnd
      rw [List.nodup_append] at hnd_split
      have hlast_not_dl : xs.getLast hne ∉ xs.dropLast :=
        fun hm => hnd_split.2.2 _ hm _ (List.mem_singleton_self _) rfl
      have hlast_ne_a : xs.getLast hne ≠ a := fun h =>
        hlast_not_dl (h ▸ hdl_get ▸ List.getElem_mem _)
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [List.length_set] at hi
        rw [List.getElem_set]
        split_ifs with hij
        · exact ⟨List.getLast_mem hne, hlast_ne_a⟩
        · refine ⟨List.mem_of_mem_dropLast (List.getElem_mem hi), fun hEq => ?_⟩
          have hdup := (List.nodup_iff_injective_getElem.mp hnd_split.1) (a₁ := ⟨i, hi⟩)
            (a₂ := ⟨idx, hidx_dl⟩) (by simpa [hdl_get] using hEq)
          exact hij (congrArg Fin.val hdup).symm
      · rintro ⟨hx, hxa⟩
        rw [hsplit, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          have hne_i : idx ≠ i := by
            rintro rfl
            exact hxa hdl_get
          have hi' : i < (xs.dropLast.set idx (xs.getLast hne)).length := by
            rw [List.length_set]; exact hi
          have hget' : (xs.dropLast.set idx (xs.getLast hne))[i]'hi' = xs.dropLast[i]'hi := by
            rw [List.getElem_set_of_ne hne_i]
          have hmem := List.getElem_mem hi'
          rwa [hget'] at hmem
        · have hidx' : idx < (xs.dropLast.set idx (xs.getLast hne)).length := by
            rw [List.length_set]; exact hidx_dl
          have hget' : (xs.dropLast.set idx (xs.getLast hne))[idx]'hidx' = xs.getLast hne := by
            rw [List.getElem_set_self]
          have hmem := List.getElem_mem hidx'
          rwa [hget'] at hmem

private theorem swapDelete_nodup [DecidableEq α] {a : α} {xs : List α} (hnd : xs.Nodup) :
    (swapDelete a xs).Nodup := by
  unfold swapDelete
  cases hidx : xs.idxOf? a with
  | none => exact hnd
  | some idx =>
    obtain ⟨hlt, _, _⟩ := List.idxOf?_eq_some_iff.mp hidx
    have hne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : xs.getLast? = some (xs.getLast hne) := List.getLast?_eq_some_getLast hne
    rw [hlast]
    dsimp only
    have hsplit : xs = xs.dropLast ++ [xs.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hnd_split := hsplit ▸ hnd
    rw [List.nodup_append] at hnd_split
    split_ifs with heq
    · exact hnd_split.1
    · have hidx_dl : idx < xs.dropLast.length := by rw [List.length_dropLast]; omega
      have hset_dl : (xs.set idx (xs.getLast hne)).dropLast =
          xs.dropLast.set idx (xs.getLast hne) := by
        apply List.ext_getElem
        · simp [List.length_dropLast, List.length_set]
        · intro i hi₁ hi₂
          rw [List.getElem_dropLast, List.getElem_set, List.getElem_set]
          split_ifs <;> simp [List.getElem_dropLast]
      rw [hset_dl, List.nodup_iff_injective_getElem]
      intro i j hij
      have hi : i.1 < xs.dropLast.length := by simpa [List.length_set] using i.2
      have hj : j.1 < xs.dropLast.length := by simpa [List.length_set] using j.2
      simp only [List.getElem_set] at hij
      have hlast_not_dl : xs.getLast hne ∉ xs.dropLast :=
        fun hm => hnd_split.2.2 _ hm _ (List.mem_singleton_self _) rfl
      split_ifs at hij with h1 h2 h2
      · exact Fin.ext (h1.symm.trans h2)
      · exact absurd (hij ▸ List.getElem_mem hj) hlast_not_dl
      · exact absurd (hij.symm ▸ List.getElem_mem hi) hlast_not_dl
      · have hfin : (⟨i.1, hi⟩ : Fin xs.dropLast.length) = ⟨j.1, hj⟩ :=
          List.nodup_iff_injective_getElem.mp hnd_split.1 hij
        exact Fin.ext (Fin.mk.inj hfin)

private theorem swapDelete_length [DecidableEq α] {a : α} {xs : List α} (ha : a ∈ xs) :
    (swapDelete a xs).length = xs.length - 1 := by
  unfold swapDelete
  cases hidx : xs.idxOf? a with
  | none => exact absurd ha (List.idxOf?_eq_none_iff.mp hidx)
  | some idx =>
    obtain ⟨hlt, _, _⟩ := List.idxOf?_eq_some_iff.mp hidx
    have hne : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLast?_eq_some_getLast hne]
    dsimp only
    split_ifs <;> simp [List.length_dropLast, List.length_set]

/-- Insert an element `a` into `T` in worst-case `O(1)` (`≤ 6`) pointer operations (Appendix A,
line 670). -/
def insert [DecidableEq α] (T : DynamicListTree α) (a : α) : DynamicListTree α × ℕ :=
  if a ∈ T.elems then (T, 1)
  else (⟨T.elems ++ [a], incLevels T.elems.length T.numLevels⟩, 6)

/-- Delete an element `a` from `T` by replacing it with the last element in worst-case `O(1)`
(`≤ 6`) pointer operations (Appendix A, line 670). -/
def delete [DecidableEq α] (T : DynamicListTree α) (a : α) : DynamicListTree α × ℕ :=
  if a ∈ T.elems then
    (⟨swapDelete a T.elems, decLevels T.elems.length T.numLevels⟩, 6)
  else (T, 1)

/-- `insert` preserves `Valid`. -/
theorem Valid.insert [DecidableEq α] {T : DynamicListTree α} (hT : T.Valid) (a : α) :
    (T.insert a).1.Valid := by
  unfold DynamicListTree.insert
  split_ifs with ha
  · exact hT
  · refine ⟨List.nodup_append.mpr ⟨hT.1, List.nodup_singleton a, fun x hx y hy hxy => ?_⟩, ?_⟩
    · rw [List.mem_singleton.mp hy] at hxy
      exact ha (hxy ▸ hx)
    · simp only [List.length_append, List.length_singleton, hT.2]
      exact incLevels_eq T.elems.length

/-- `delete` preserves `Valid`. -/
theorem Valid.delete [DecidableEq α] {T : DynamicListTree α} (hT : T.Valid) (a : α) :
    (T.delete a).1.Valid := by
  unfold DynamicListTree.delete
  split_ifs with ha
  · refine ⟨swapDelete_nodup hT.1, ?_⟩
    rw [swapDelete_length ha, hT.2]
    exact decLevels_eq (List.length_pos_of_mem ha)
  · exact hT

/-- Element finset stored in `T`. -/
def toFinset [DecidableEq α] (T : DynamicListTree α) : Finset α :=
  T.elems.toFinset

/-- `toFinset` cardinality equals `T.elems.length` for a valid tree. -/
theorem Valid.card_toFinset [DecidableEq α] {T : DynamicListTree α} (hT : T.Valid) :
    T.toFinset.card = T.elems.length :=
  List.toFinset_card_of_nodup hT.1

/-- `insert` inserts `a` into `toFinset`. -/
theorem toFinset_insert [DecidableEq α] (T : DynamicListTree α) (a : α) :
    (T.insert a).1.toFinset = Insert.insert a T.toFinset := by
  unfold DynamicListTree.insert toFinset
  split_ifs with ha
  · ext x; simp only [List.mem_toFinset, Finset.mem_insert]
    exact ⟨Or.inr, fun h => h.elim (fun h' => h' ▸ ha) id⟩
  · ext x; simp

/-- `delete` erases `a` from `toFinset`. -/
theorem Valid.toFinset_delete [DecidableEq α] {T : DynamicListTree α} (hT : T.Valid) (a : α) :
    (T.delete a).1.toFinset = T.toFinset.erase a := by
  unfold DynamicListTree.delete toFinset
  split_ifs with ha
  · ext x
    simp only [List.mem_toFinset, Finset.mem_erase, swapDelete_mem_iff hT.1, and_comm]
  · ext x
    simp only [List.mem_toFinset, Finset.mem_erase]
    exact ⟨fun hx => ⟨fun h => ha (h ▸ hx), hx⟩, fun h => h.2⟩

/-- Uniformly sampling an index `i : Fin l` and descending `T` along `binaryPath (i + 1)`
yields the exact uniform distribution `PMF.uniformOfFinset` on `T.toFinset` (Appendix A). -/
noncomputable def uniformSample (T : DynamicListTree α)
    (hl : 0 < T.elems.length) : PMF α :=
  (@PMF.uniformOfFintype (Fin T.elems.length) _ ⟨⟨0, hl⟩⟩).map fun i =>
    (T.treeLookup (i.1 + 1)).1.getD (T.elems[0]'hl)

/-- **Uniformity of Appendix A dynamic list sampling**: `uniformSample T hl` equals
`PMF.uniformOfFinset T.toFinset`. -/
theorem uniformSample_eq_uniformOfFinset [DecidableEq α] {T : DynamicListTree α}
    (hT : T.Valid) (hl : 0 < T.elems.length) :
    T.uniformSample hl =
      PMF.uniformOfFinset T.toFinset (Finset.card_pos.mp (by rw [hT.card_toFinset]; exact hl)) := by
  have : Nonempty (Fin T.elems.length) := ⟨⟨0, hl⟩⟩
  let f : Fin T.elems.length → α := fun i => T.elems[i.1]'i.2
  have hf_eq : ∀ i : Fin T.elems.length,
      (T.treeLookup (i.1 + 1)).1.getD (T.elems[0]'hl) = f i := by
    intro i
    rw [treeLookup_eq_some T (by omega) (by omega)]
    rfl
  ext x
  unfold uniformSample
  simp only [hf_eq, PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_fin,
    PMF.uniformOfFinset_apply, hT.card_toFinset]
  by_cases hx : x ∈ T.toFinset
  · simp only [hx, ↓reduceIte]
    have hx' : x ∈ T.elems := List.mem_toFinset.mp hx
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hx'
    have huniq : ∀ i : Fin T.elems.length, x = f i ↔ i = ⟨idx, hidx⟩ := by
      intro i
      constructor
      · intro h
        have h' : T.elems[i.1]'i.2 = T.elems[idx]'hidx := h.symm.trans hget.symm
        exact List.nodup_iff_injective_getElem.mp hT.1 h'
      · rintro rfl; exact hget.symm
    simp_rw [huniq]
    rw [tsum_ite_eq]
  · simp only [hx, ↓reduceIte]
    have hnone : ∀ i : Fin T.elems.length, x ≠ f i := by
      intro i h
      exact hx (List.mem_toFinset.mpr (h ▸ List.getElem_mem i.2))
    simp [hnone]

end DynamicListTree

/-! ### `StateTransitionSpec` and `Bound` certificate for Appendix A -/

section StateTransition

/-- Operations of the dynamic list sampling data structure (Appendix A). -/
inductive DynamicListOp (α : Type) where
  /-- Insert element `a` into the dynamic list. -/
  | insert (a : α)
  /-- Delete element `a` from the dynamic list. -/
  | delete (a : α)
  /-- Query the current size `l`. -/
  | size
  /-- Return the element at 1-based complete-binary-tree position `t ∈ {1, ..., l}`. -/
  | lookup (t : ℕ)
  deriving DecidableEq

/-- Result type of each `DynamicListOp`. -/
abbrev DynamicListOp.Result (α : Type) : DynamicListOp α → Type
  | .insert _ => Unit
  | .delete _ => Unit
  | .size => ℕ
  | .lookup _ => Option α

/-- Relational `StateTransitionSpec` for a dynamic finite set supporting `insert`, `delete`,
`size`, and valid 1-based indexed element lookup. -/
@[expose] def dynamicListSpec (α : Type) [DecidableEq α] : StateTransitionSpec where
  State := Finset α
  Op := DynamicListOp α
  Result := DynamicListOp.Result α
  valid s o :=
    match o with
    | .lookup t => 1 ≤ t ∧ t ≤ s.card
    | _ => True
  step s o s' a :=
    match o with
    | .insert x => s' = Insert.insert x s ∧ a = ()
    | .delete x => s' = s.erase x ∧ a = ()
    | .size => s' = s ∧ a = s.card
    | .lookup _ => s' = s ∧ ∃ x ∈ s, a = some x

/-- Single-step execution of `DynamicListOp` on `DynamicListTree α` with exact step count. -/
def dynamicListStep {α : Type} [DecidableEq α] (T : DynamicListTree α)
    (o : DynamicListOp α) : StepResult (DynamicListTree α) ℕ (DynamicListOp.Result α o) :=
  match o with
  | .insert a =>
    let r := T.insert a
    ⟨r.1, (), r.2⟩
  | .delete a =>
    let r := T.delete a
    ⟨r.1, (), r.2⟩
  | .size => ⟨T, T.size, 1⟩
  | .lookup t =>
    let r := T.treeLookup t
    ⟨T, r.1, r.2⟩

/-- Execution relation for `dynamicListSpec α` over `DynamicListTree α`. -/
abbrev DynamicListExec (α : Type) [DecidableEq α] :
    Execution (dynamicListSpec α) (DynamicListTree α) ℕ :=
  Execution.ofStep dynamicListStep

/-- Representation invariant coupling `s : Finset α` with `T : DynamicListTree α`. -/
def DynamicListRep {α : Type} [DecidableEq α] (s : Finset α) (T : DynamicListTree α) : Prop :=
  T.Valid ∧ T.toFinset = s

/-- Concrete `StateTransitionImpl` of `dynamicListSpec α` via Appendix A's complete binary tree. -/
def dynamicListImpl (α : Type) [DecidableEq α] :
    StateTransitionImpl (dynamicListSpec α) (DynamicListExec α) where
  rep := DynamicListRep
  total {s T} o _ _ := ⟨(dynamicListStep T o).answer, (dynamicListStep T o).state,
    (dynamicListStep T o).trace, rfl⟩
  correct {s T o a T' steps} hr hv he := by
    obtain ⟨hvalid, rfl⟩ := hr
    cases o with
    | insert x =>
      cases he
      exact ⟨(Insert.insert x T.toFinset : Finset α), ⟨rfl, rfl⟩,
        hvalid.insert x, T.toFinset_insert x⟩
    | delete x =>
      cases he
      exact ⟨T.toFinset.erase x, ⟨rfl, rfl⟩, hvalid.delete x, hvalid.toFinset_delete x⟩
    | size =>
      cases he
      exact ⟨T.toFinset, ⟨rfl, hvalid.card_toFinset.symm⟩, hvalid, rfl⟩
    | lookup t =>
      cases he
      obtain ⟨ht1, htl⟩ := hv
      rw [hvalid.card_toFinset] at htl
      refine ⟨T.toFinset, ⟨rfl, T.elems[t - 1]'(by omega),
        List.mem_toFinset.mpr (List.getElem_mem _),
        DynamicListTree.treeLookup_eq_some T ht1 htl⟩, hvalid, rfl⟩

/-- Per-operation step charge: worst-case `O(1)` (`6`) for updates and `O(log |s|)` for lookup. -/
def dynamicListCharge {α : Type} (s : Finset α) : DynamicListOp α → ℕ
  | .insert _ => 6
  | .delete _ => 6
  | .size => 1
  | .lookup _ => Nat.log 2 s.card + 1

/-- **Appendix A time bound (`sec:sampling`)**: `dynamicListImpl` achieves worst-case `O(1)`
(`≤ 6`) update time and worst-case `O(log |s|)` (`≤ Nat.log 2 |s| + 1`) lookup/sampling time. -/
theorem dynamicListImpl_bound (α : Type) [DecidableEq α] :
    Bound (dynamicListImpl α) id (dynamicListCharge (α := α)) := by
  intro s T o a T' steps hr hv he
  obtain ⟨hvalid, rfl⟩ := hr
  cases o with
  | insert x =>
    cases he
    change (T.insert x).2 ≤ 6
    unfold DynamicListTree.insert
    split_ifs <;> omega
  | delete x =>
    cases he
    change (T.delete x).2 ≤ 6
    unfold DynamicListTree.delete
    split_ifs <;> omega
  | size =>
    cases he
    exact Nat.le_refl 1
  | lookup t =>
    cases he
    obtain ⟨ht1, htl⟩ := hv
    change (T.treeLookup t).2 ≤ Nat.log 2 T.toFinset.card + 1
    rw [hvalid.card_toFinset] at htl ⊢
    exact T.treeLookup_steps_le ht1 htl

end StateTransition

/-! ### Dynamic graph adjacency sampler (`O(1)` edge update, `O(n log n)` 2-out sampling) -/

/-- Per-vertex `DynamicListTree` array maintaining adjacency lists of a dynamic simple graph on
`Fin n` (Appendix A + Section 3.2 Part 1). -/
structure DynamicAdjSampler (n : ℕ) where
  /-- Complete-binary-tree dynamic adjacency list for each vertex `v : Fin n`. -/
  adj : Fin n → DynamicListTree (Fin n)

namespace DynamicAdjSampler

/-- Initial empty dynamic adjacency sampler on `n` vertices. -/
def empty (n : ℕ) : DynamicAdjSampler n := ⟨fun _ => DynamicListTree.empty⟩

/-- Representation invariant: `S.adj v` validly represents `G.neighborFinset v` for all `v`. -/
def Represents {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : DynamicAdjSampler n) : Prop :=
  ∀ v : Fin n, (S.adj v).Valid ∧ (S.adj v).toFinset = G.neighborFinset v

/-- Insert an undirected edge `(u, v)` (`u ≠ v`) into both endpoints' adjacency trees in worst-case
`≤ 12` pointer operations. -/
def insertEdge {n : ℕ} (S : DynamicAdjSampler n) (u v : Fin n) : DynamicAdjSampler n × ℕ :=
  let ru := (S.adj u).insert v
  let rv := (S.adj v).insert u
  (⟨fun w => if w = u then ru.1 else if w = v then rv.1 else S.adj w⟩, ru.2 + rv.2)

/-- Delete an undirected edge `(u, v)` (`u ≠ v`) from both endpoints' adjacency trees in worst-case
`≤ 12` pointer operations. -/
def deleteEdge {n : ℕ} (S : DynamicAdjSampler n) (u v : Fin n) : DynamicAdjSampler n × ℕ :=
  let ru := (S.adj u).delete v
  let rv := (S.adj v).delete u
  (⟨fun w => if w = u then ru.1 else if w = v then rv.1 else S.adj w⟩, ru.2 + rv.2)

/-- Edge insertion takes worst-case `O(1)` (`≤ 12`) pointer operations. -/
theorem insertEdge_steps_le {n : ℕ} (S : DynamicAdjSampler n) (u v : Fin n) :
    (S.insertEdge u v).2 ≤ 12 := by
  unfold insertEdge DynamicListTree.insert
  dsimp only
  split_ifs <;> omega

/-- Edge deletion takes worst-case `O(1)` (`≤ 12`) pointer operations. -/
theorem deleteEdge_steps_le {n : ℕ} (S : DynamicAdjSampler n) (u v : Fin n) :
    (S.deleteEdge u v).2 ≤ 12 := by
  unfold deleteEdge DynamicListTree.delete
  dsimp only
  split_ifs <;> omega

/-- The empty sampler represents the empty simple graph `⊥`. -/
theorem Represents.empty (n : ℕ) :
    (DynamicAdjSampler.empty n).Represents (⊥ : SimpleGraph (Fin n)) := by
  intro v
  refine ⟨DynamicListTree.valid_empty, ?_⟩
  unfold DynamicAdjSampler.empty DynamicListTree.empty DynamicListTree.toFinset
  ext w
  simp

/-- Inserting a non-loop edge `(u, v)` updates `Represents` from `G` to `G'`. -/
theorem Represents.insertEdge {n : ℕ} {G G' : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {S : DynamicAdjSampler n}
    (hS : S.Represents G) {u v : Fin n} (huv : u ≠ v)
    (hG' : ∀ a b : Fin n, G'.Adj a b ↔ G.Adj a b ∨ s(a, b) = s(u, v)) :
    (S.insertEdge u v).1.Represents G' := by
  intro w
  dsimp only [DynamicAdjSampler.insertEdge]
  by_cases hwu : w = u
  · subst hwu
    simp only [ite_true]
    refine ⟨(hS w).1.insert v, ?_⟩
    rw [DynamicListTree.toFinset_insert, (hS w).2]
    ext x
    simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, hG', Sym2.eq_iff]
    constructor
    · rintro (rfl | hadj)
      · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      · exact Or.inl hadj
    · rintro (hadj | ⟨_, rfl⟩ | ⟨h1, _⟩)
      · exact Or.inr hadj
      · exact Or.inl rfl
      · exact absurd h1 huv
  · by_cases hwv : w = v
    · subst hwv
      simp only [hwu, ite_false, ite_true]
      refine ⟨(hS w).1.insert u, ?_⟩
      rw [DynamicListTree.toFinset_insert, (hS w).2]
      ext x
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, hG', Sym2.eq_iff]
      constructor
      · rintro (rfl | hadj)
        · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
        · exact Or.inl hadj
      · rintro (hadj | ⟨h1, _⟩ | ⟨_, rfl⟩)
        · exact Or.inr hadj
        · exact absurd h1 hwu
        · exact Or.inl rfl
    · simp only [hwu, hwv, ite_false]
      refine ⟨(hS w).1, ?_⟩
      rw [(hS w).2]
      ext x
      simp only [SimpleGraph.mem_neighborFinset, hG', Sym2.eq_iff]
      constructor
      · exact Or.inl
      · rintro (hadj | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hadj
        · exact absurd h1 hwu
        · exact absurd h1 hwv

/-- Deleting an edge `(u, v)` updates `Represents` from `G` to `G'`. -/
theorem Represents.deleteEdge {n : ℕ} {G G' : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {S : DynamicAdjSampler n}
    (hS : S.Represents G) {u v : Fin n} (huv : u ≠ v)
    (hG' : ∀ a b : Fin n, G'.Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ s(u, v)) :
    (S.deleteEdge u v).1.Represents G' := by
  intro w
  dsimp only [DynamicAdjSampler.deleteEdge]
  by_cases hwu : w = u
  · subst hwu
    simp only [ite_true]
    refine ⟨(hS w).1.delete v, ?_⟩
    rw [(hS w).1.toFinset_delete v, (hS w).2]
    ext x
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hG', ne_eq, Sym2.eq_iff]
    constructor
    · rintro ⟨hxv, hadj⟩
      refine ⟨hadj, ?_⟩
      rintro (⟨_, rfl⟩ | ⟨h1, _⟩)
      · exact hxv rfl
      · exact huv h1
    · rintro ⟨hadj, hne⟩
      exact ⟨fun rfl => hne (Or.inl ⟨trivial, rfl⟩), hadj⟩
  · by_cases hwv : w = v
    · subst hwv
      simp only [hwu, ite_false, ite_true]
      refine ⟨(hS w).1.delete u, ?_⟩
      rw [(hS w).1.toFinset_delete u, (hS w).2]
      ext x
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hG', ne_eq, Sym2.eq_iff]
      constructor
      · rintro ⟨hxu, hadj⟩
        refine ⟨hadj, ?_⟩
        rintro (⟨h1, _⟩ | ⟨_, rfl⟩)
        · exact hwu h1
        · exact hxu rfl
      · rintro ⟨hadj, hne⟩
        exact ⟨fun rfl => hne (Or.inr ⟨trivial, rfl⟩), hadj⟩
    · simp only [hwu, hwv, ite_false]
      refine ⟨(hS w).1, ?_⟩
      rw [(hS w).2]
      ext x
      simp only [SimpleGraph.mem_neighborFinset, hG', ne_eq, Sym2.eq_iff]
      constructor
      · intro hadj
        refine ⟨hadj, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hwu h1
        · exact hwv h1
      · exact And.left

/-- Sampling two incident edges from every vertex of an `n`-vertex graph with positive minimum
degree takes at most `2 * n * (Nat.log 2 n + 1)` total worst-case steps. -/
theorem sampleTwoOut_steps_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : DynamicAdjSampler n} (hS : S.Represents G)
    (t₁ t₂ : Fin n → ℕ) (ht₁ : ∀ v, 1 ≤ t₁ v ∧ t₁ v ≤ G.degree v)
    (ht₂ : ∀ v, 1 ≤ t₂ v ∧ t₂ v ≤ G.degree v) :
    ∑ v : Fin n, (((S.adj v).treeLookup (t₁ v)).2 + ((S.adj v).treeLookup (t₂ v)).2) ≤
      2 * n * (Nat.log 2 n + 1) := by
  have hterm : ∀ v : Fin n,
      ((S.adj v).treeLookup (t₁ v)).2 + ((S.adj v).treeLookup (t₂ v)).2 ≤
        2 * (Nat.log 2 n + 1) := by
    intro v
    obtain ⟨hval, hfin⟩ := hS v
    have hlen : (S.adj v).elems.length = G.degree v := by
      rw [← hval.card_toFinset, hfin, SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_le : G.degree v ≤ n := by
      have := G.degree_lt_card_verts v
      rw [Fintype.card_fin] at this
      omega
    have h1 : ((S.adj v).treeLookup (t₁ v)).2 ≤ Nat.log 2 (S.adj v).elems.length + 1 :=
      (S.adj v).treeLookup_steps_le (ht₁ v).1 (by rw [hlen]; exact (ht₁ v).2)
    have h2 : ((S.adj v).treeLookup (t₂ v)).2 ≤ Nat.log 2 (S.adj v).elems.length + 1 :=
      (S.adj v).treeLookup_steps_le (ht₂ v).1 (by rw [hlen]; exact (ht₂ v).2)
    have hlog : Nat.log 2 (S.adj v).elems.length ≤ Nat.log 2 n :=
      Nat.log_mono_right (by omega)
    omega
  calc ∑ v : Fin n, (((S.adj v).treeLookup (t₁ v)).2 + ((S.adj v).treeLookup (t₂ v)).2)
      ≤ ∑ _v : Fin n, 2 * (Nat.log 2 n + 1) := Finset.sum_le_sum fun v _ => hterm v
    _ = 2 * n * (Nat.log 2 n + 1) := by simp; ring

end DynamicAdjSampler

end Papers.arxiv_2509_05157
