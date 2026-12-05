module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Umezaki, Hiroki Shibata, Dominik
   Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, "Counting Distinct (Non-)Crossing
   Substrings in Optimal Time", arXiv:2506.22728, https://arxiv.org/abs/2506.22728. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Papers.arxiv_2506_22728.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compacted Suffix Trees and LCP-Array Substring Counting (Section 2.3)

This module formalizes the compacted suffix tree `STree(w$)` from Section 2.3 of Umezaki et al.
(`arXiv:2506.22728`), proves its LCA-depth = LCP characterization and unconditional existence
(`SuffixTree.build`), and connects `NN(w, 1)` to upstream `CslibFrontier` suffix and LCP arrays.

## Main definitions

* `wTerm`: the `$`-terminated string `w$` modeled as `w.map some ++ [none]` (`main.tex:365-366`).
* `IsTreeAncestor`: reflexive-transitive ancestor relation induced by a tree parent map.
* `SuffixTree`: compacted suffix trie `STree(w$)` storing node count (`≤ 2n + 1`), parent links,
  string depths, `(i, j)` edge-label intervals, child lists, and suffix-number leaf table
  (`main.tex:347-372`).
* `SuffixTree.build`: unconditional construction of `SuffixTree w` for every string `w : List α`
  over any `[DecidableEq α]` (establishing joint non-vacuity).

## Main results

* `SuffixTree.depth_le_lcpLen_of_common_ancestor`, `SuffixTree.exists_common_ancestor_eq_lcpLen`:
  exact LCA-depth = `List.lcpLen` characterization derived from the compacted-trie axioms.
* `card_nonemptySubstr_eq_sub_sum_lcpArray`, `nonCrossingCount_one_eq_sub_sum_lcpArray`: exact
  substring-count and `NN(w, 1)` characterizations via `CslibFrontier`'s `suffixArray` and
  `lcpArray`.
-/

public section

namespace Papers.arxiv_2506_22728

open Finset Cslib.Algorithms.Lean Cslib.Algorithms.Lean.SuffixArray

/-! ### Terminated string `w$` and ancestor relation -/

/-- The string `w$` obtained by appending a unique fresh end-marker `none` (`main.tex:365`). -/
def wTerm {α : Type*} (w : List α) : List (Option α) :=
  w.map some ++ [none]

@[simp]
theorem length_wTerm {α : Type*} (w : List α) : (wTerm w).length = w.length + 1 := by
  simp [wTerm]

theorem getElem_wTerm_lt {α : Type*} (w : List α) {i : ℕ} (hi : i < w.length) :
    (wTerm w)[i]'(by rw [length_wTerm]; omega) = some (w[i]'hi) := by
  simp [wTerm, List.getElem_append_left, hi]

theorem getElem_wTerm_last {α : Type*} (w : List α) :
    (wTerm w)[w.length]'(by rw [length_wTerm]; omega) = none := by
  simp [wTerm]

theorem lcpLen_drop_wTerm_eq {α : Type*} [DecidableEq α] (w : List α) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (hne : i ≠ j) :
    List.lcpLen ((wTerm w).drop i) ((wTerm w).drop j) = List.lcpLen (w.drop i) (w.drop j) := by
  apply le_antisymm
  · set k := List.lcpLen ((wTerm w).drop i) ((wTerm w).drop j)
    have hk := List.le_lcpLen_iff.mp (le_refl k)
    have hk_lt : k ≤ w.length - i ∧ k ≤ w.length - j := by
      have h1 : k ≤ w.length + 1 - i := by simpa [List.length_drop] using hk.1
      have h2 : k ≤ w.length + 1 - j := by simpa [List.length_drop] using hk.2.1
      by_contra hnot
      have hcase : k = w.length + 1 - i ∨ k = w.length + 1 - j := by omega
      rcases hcase with hki | hkj
      · have h_ij : j < i := by omega
        have ht_lt : w.length - i < k := by omega
        have hget : ((wTerm w).drop i |>.take k)[w.length - i]'(by
              rw [List.length_take, List.length_drop, length_wTerm]; omega) =
            ((wTerm w).drop j |>.take k)[w.length - i]'(by
              rw [List.length_take, List.length_drop, length_wTerm]; omega) := by
          simp only [hk.2.2]
        simp only [List.getElem_take, List.getElem_drop] at hget
        have hl : (wTerm w)[i + (w.length - i)]'(by rw [length_wTerm]; omega) = none := by
          have := getElem_wTerm_last w; convert this using 2; omega
        have hr : (wTerm w)[j + (w.length - i)]'(by rw [length_wTerm]; omega) =
            some (w[j + (w.length - i)]'(by omega)) :=
          getElem_wTerm_lt w (by omega)
        rw [hl, hr] at hget
        cases hget
      · have h_ij : i < j := by omega
        have ht_lt : w.length - j < k := by omega
        have hget : ((wTerm w).drop i |>.take k)[w.length - j]'(by
              rw [List.length_take, List.length_drop, length_wTerm]; omega) =
            ((wTerm w).drop j |>.take k)[w.length - j]'(by
              rw [List.length_take, List.length_drop, length_wTerm]; omega) := by
          simp only [hk.2.2]
        simp only [List.getElem_take, List.getElem_drop] at hget
        have hl : (wTerm w)[i + (w.length - j)]'(by rw [length_wTerm]; omega) =
            some (w[i + (w.length - j)]'(by omega)) :=
          getElem_wTerm_lt w (by omega)
        have hr : (wTerm w)[j + (w.length - j)]'(by rw [length_wTerm]; omega) = none := by
          have := getElem_wTerm_last w; convert this using 2; omega
        rw [hl, hr] at hget
        cases hget
    rw [List.le_lcpLen_iff]
    refine ⟨by rw [List.length_drop]; exact hk_lt.1, by rw [List.length_drop]; exact hk_lt.2, ?_⟩
    refine List.ext_getElem
      (by rw [List.length_take, List.length_take, List.length_drop, List.length_drop]; omega)
      fun t ht₁ _ => ?_
    rw [List.length_take, List.length_drop] at ht₁
    have hget : ((wTerm w).drop i |>.take k)[t]'(by
          rw [List.length_take, List.length_drop, length_wTerm]; omega) =
        ((wTerm w).drop j |>.take k)[t]'(by
          rw [List.length_take, List.length_drop, length_wTerm]; omega) := by
      simp only [hk.2.2]
    simp only [List.getElem_take, List.getElem_drop] at hget ⊢
    rw [getElem_wTerm_lt w (by omega), getElem_wTerm_lt w (by omega)] at hget
    exact Option.some.inj hget
  · set k := List.lcpLen (w.drop i) (w.drop j)
    have hk := List.le_lcpLen_iff.mp (le_refl k)
    simp only [List.length_drop] at hk
    rw [List.le_lcpLen_iff]
    refine ⟨by rw [List.length_drop, length_wTerm]; omega,
      by rw [List.length_drop, length_wTerm]; omega, ?_⟩
    refine List.ext_getElem
      (by rw [List.length_take, List.length_take, List.length_drop, List.length_drop,
            length_wTerm]; omega)
      fun t ht₁ _ => ?_
    rw [List.length_take, List.length_drop, length_wTerm] at ht₁
    have hget : ((w.drop i).take k)[t]'(by rw [List.length_take, List.length_drop]; omega) =
        ((w.drop j).take k)[t]'(by rw [List.length_take, List.length_drop]; omega) := by
      simp only [hk.2.2]
    simp only [List.getElem_take, List.getElem_drop] at hget ⊢
    rw [getElem_wTerm_lt w (by omega), getElem_wTerm_lt w (by omega), hget]

/-- Reflexive-transitive ancestor relation in a rooted tree given by `parent`. -/
def IsTreeAncestor {m : ℕ} (parent : Fin m → Option (Fin m)) (u v : Fin m) : Prop :=
  Relation.ReflTransGen (fun x y => parent y = some x) u v

theorem IsTreeAncestor.refl {m : ℕ} (parent : Fin m → Option (Fin m)) (u : Fin m) :
    IsTreeAncestor parent u u :=
  Relation.ReflTransGen.refl

theorem IsTreeAncestor.trans {m : ℕ} {parent : Fin m → Option (Fin m)} {u v x : Fin m}
    (h1 : IsTreeAncestor parent u v) (h2 : IsTreeAncestor parent v x) :
    IsTreeAncestor parent u x :=
  Relation.ReflTransGen.trans h1 h2

theorem IsTreeAncestor.of_parent {m : ℕ} {parent : Fin m → Option (Fin m)} {p v : Fin m}
    (hp : parent v = some p) : IsTreeAncestor parent p v :=
  Relation.ReflTransGen.single hp

theorem IsTreeAncestor.cases_head {m : ℕ} {parent : Fin m → Option (Fin m)} {u v : Fin m}
    (h : IsTreeAncestor parent u v) :
    u = v ∨ ∃ c, parent c = some u ∧ IsTreeAncestor parent c v :=
  Relation.ReflTransGen.cases_head h

theorem IsTreeAncestor.cases_tail {m : ℕ} {parent : Fin m → Option (Fin m)} {u v : Fin m}
    (h : IsTreeAncestor parent u v) :
    v = u ∨ ∃ b, IsTreeAncestor parent u b ∧ parent v = some b :=
  Relation.ReflTransGen.cases_tail h

/-! ### Compacted suffix tree `SuffixTree w` (`STree(w$)`, `main.tex:347-372`) -/

/-- Genuine compacted suffix trie `STree(w$)` for the `n = |w|` non-empty suffixes of `w$`
(`main.tex:347-372`). Root is node `0`, internal nodes have `≥ 2` children, every edge carries a
non-empty `(edgeStart, edgeEnd)` interval in `w$`, outgoing edges from each node begin with
distinct characters, and `leafOfSuffix` indexes the `n` suffix leaves in suffix-number order. -/
structure SuffixTree {α : Type*} (w : List α) where
  /-- Total number of nodes (`≤ 2 * |w| + 1`). -/
  numNodes : ℕ
  numNodes_pos : 0 < numNodes
  numNodes_le : numNodes ≤ 2 * w.length + 1
  /-- Parent pointer (`none` at root `0`, `some p` with `depth p < depth v` for `v ≠ 0`). -/
  parent : Fin numNodes → Option (Fin numNodes)
  /-- String depth `|str(v)|`. -/
  depth : Fin numNodes → ℕ
  /-- 1-based starting position of the incoming edge label in `w$`. -/
  edgeStart : Fin numNodes → ℕ
  /-- 1-based ending position of the incoming edge label in `w$`. -/
  edgeEnd : Fin numNodes → ℕ
  /-- Duplicate-free list of children of each node. -/
  children : Fin numNodes → List (Fin numNodes)
  /-- Leaf node representing suffix `w[i+1..n]$`. -/
  leafOfSuffix : Fin w.length → Fin numNodes
  parent_root : parent ⟨0, numNodes_pos⟩ = none
  depth_root : depth ⟨0, numNodes_pos⟩ = 0
  parent_some_of_ne_root : ∀ v : Fin numNodes, v.1 ≠ 0 → ∃ p, parent v = some p ∧ depth p < depth v
  children_nodup : ∀ v, (children v).Nodup
  mem_children_iff : ∀ v u, u ∈ children v ↔ parent u = some v
  leafOfSuffix_injective : Function.Injective leafOfSuffix
  leafOfSuffix_ne_root : ∀ i, (leafOfSuffix i).1 ≠ 0
  depth_leaf : ∀ i : Fin w.length, depth (leafOfSuffix i) = w.length + 1 - i.1
  children_leaf : ∀ i : Fin w.length, children (leafOfSuffix i) = []
  internal_two_children : ∀ v : Fin numNodes, v.1 ≠ 0 →
    (∀ i, leafOfSuffix i ≠ v) → 2 ≤ (children v).length
  edge_valid : ∀ v p, parent v = some p →
    1 ≤ edgeStart v ∧ edgeEnd v ≤ w.length + 1 ∧ edgeEnd v + 1 - edgeStart v = depth v - depth p
  edge_label_eq : ∀ v p (i : Fin w.length), parent v = some p →
    IsTreeAncestor parent v (leafOfSuffix i) →
    slice (wTerm w) (edgeStart v) (edgeEnd v) =
      slice (wTerm w) (i.1 + depth p + 1) (i.1 + depth v)
  children_first_char_inj : ∀ p c₁ c₂, c₁ ∈ children p → c₂ ∈ children p → c₁ ≠ c₂ →
    (wTerm w)[edgeStart c₁ - 1]? ≠ (wTerm w)[edgeStart c₂ - 1]?
  exists_descendant_leaf : ∀ v : Fin numNodes, v.1 ≠ 0 →
    ∃ i : Fin w.length, IsTreeAncestor parent v (leafOfSuffix i)

namespace SuffixTree

/-- The root node `0` of `st`. -/
def root {α : Type*} {w : List α} (st : SuffixTree w) : Fin st.numNodes :=
  ⟨0, st.numNodes_pos⟩

theorem root_val {α : Type*} {w : List α} (st : SuffixTree w) : st.root.1 = 0 := by
  unfold root; rfl

theorem eq_root_iff {α : Type*} {w : List α} (st : SuffixTree w) (v : Fin st.numNodes) :
    v = st.root ↔ v.1 = 0 := by
  rw [Fin.ext_iff, st.root_val]

theorem parent_root_eq {α : Type*} {w : List α} (st : SuffixTree w) :
    st.parent st.root = none :=
  st.parent_root

theorem depth_root_eq {α : Type*} {w : List α} (st : SuffixTree w) :
    st.depth st.root = 0 :=
  st.depth_root

theorem depth_le_of_ancestor {α : Type*} {w : List α} (st : SuffixTree w) {u v : Fin st.numNodes}
    (h : IsTreeAncestor st.parent u v) : st.depth u ≤ st.depth v := by
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih =>
    have hne : c.1 ≠ 0 := by
      intro h0
      have hc : c = st.root := Fin.ext h0
      rw [hc, st.parent_root_eq] at hbc
      cases hbc
    obtain ⟨p, hp, hlt⟩ := st.parent_some_of_ne_root c hne
    rw [hp] at hbc
    injection hbc with hpb
    subst hpb
    omega

theorem root_isAncestor {α : Type*} {w : List α} (st : SuffixTree w) (v : Fin st.numNodes) :
    IsTreeAncestor st.parent st.root v := by
  induction hd : st.depth v using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    by_cases h0 : v.1 = 0
    · have hv : v = st.root := Fin.ext h0
      rw [hv]
      exact IsTreeAncestor.refl _ _
    · obtain ⟨p, hp, hlt⟩ := st.parent_some_of_ne_root v h0
      exact (ih (st.depth p) (by omega) p rfl).trans (IsTreeAncestor.of_parent hp)

theorem ancestor_antisymm {α : Type*} {w : List α} (st : SuffixTree w) {u v : Fin st.numNodes}
    (h1 : IsTreeAncestor st.parent u v) (h2 : IsTreeAncestor st.parent v u) : u = v := by
  rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨b, hab, hbv⟩
  · rfl
  · have hlt : st.depth u < st.depth b := by
      have hne : b.1 ≠ 0 := by
        intro h0
        have hb : b = st.root := Fin.ext h0
        rw [hb, st.parent_root_eq] at hab
        cases hab
      obtain ⟨p, hp, hlt'⟩ := st.parent_some_of_ne_root b hne
      rw [hp] at hab
      injection hab with hpa
      subst hpa
      exact hlt'
    have hle1 := st.depth_le_of_ancestor hbv
    have hle2 := st.depth_le_of_ancestor h2
    omega

theorem ancestor_total_of_descendant {α : Type*} {w : List α} (st : SuffixTree w)
    {u₁ u₂ v : Fin st.numNodes}
    (h1 : IsTreeAncestor st.parent u₁ v) (h2 : IsTreeAncestor st.parent u₂ v) :
    IsTreeAncestor st.parent u₁ u₂ ∨ IsTreeAncestor st.parent u₂ u₁ := by
  induction hd : st.depth v using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    rcases Relation.ReflTransGen.cases_tail h1 with rfl | ⟨b₁, h1', hb₁⟩
    · exact Or.inr h2
    · rcases Relation.ReflTransGen.cases_tail h2 with rfl | ⟨b₂, h2', hb₂⟩
      · exact Or.inl (Relation.ReflTransGen.tail h1' hb₁)
      · have hbeq : b₁ = b₂ := by
          exact Option.some.inj (hb₁.symm.trans hb₂)
        subst hbeq
        have hlt : st.depth b₁ < st.depth v := by
          have hne : v.1 ≠ 0 := by
            intro h0
            have hv : v = st.root := Fin.ext h0
            rw [hv, st.parent_root_eq] at hb₁
            cases hb₁
          obtain ⟨p, hp, hlt'⟩ := st.parent_some_of_ne_root v hne
          rw [hp] at hb₁
          injection hb₁ with hpb
          subst hpb
          exact hlt'
        exact ih (st.depth b₁) (by omega) h1' h2' rfl

theorem leaf_not_proper_ancestor {α : Type*} {w : List α} (st : SuffixTree w)
    (i : Fin w.length) {v : Fin st.numNodes}
    (h : IsTreeAncestor st.parent (st.leafOfSuffix i) v) : v = st.leafOfSuffix i := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨b, hab, _⟩
  · rfl
  · have hmem : b ∈ st.children (st.leafOfSuffix i) := (st.mem_children_iff _ _).mpr hab
    rw [st.children_leaf i] at hmem
    simp at hmem

/-- Every node `v` spells out a unique string prefix shared by all its descendant suffix leaves. -/
theorem take_eq_of_common_ancestor {α : Type*} {w : List α} (st : SuffixTree w)
    {v : Fin st.numNodes} {i j : Fin w.length}
    (hi : IsTreeAncestor st.parent v (st.leafOfSuffix i))
    (hj : IsTreeAncestor st.parent v (st.leafOfSuffix j)) :
    ((wTerm w).drop i.1).take (st.depth v) = ((wTerm w).drop j.1).take (st.depth v) := by
  induction hd : st.depth v using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    rw [← hd]
    by_cases h0 : v.1 = 0
    · have hv : v = st.root := Fin.ext h0
      rw [hv, st.depth_root_eq]
      simp
    · obtain ⟨p, hp, hlt⟩ := st.parent_some_of_ne_root v h0
      have hpi : IsTreeAncestor st.parent p (st.leafOfSuffix i) :=
        (IsTreeAncestor.of_parent hp).trans hi
      have hpj : IsTreeAncestor st.parent p (st.leafOfSuffix j) :=
        (IsTreeAncestor.of_parent hp).trans hj
      have hpref := ih (st.depth p) (by omega) hpi hpj rfl
      have hedge_i := st.edge_label_eq v p i hp hi
      have hedge_j := st.edge_label_eq v p j hp hj
      have hedge_eq :
          slice (wTerm w) (i.1 + st.depth p + 1) (i.1 + st.depth v) =
          slice (wTerm w) (j.1 + st.depth p + 1) (j.1 + st.depth v) :=
        hedge_i.symm.trans hedge_j
      have hdv_i : st.depth v ≤ w.length + 1 - i.1 := by
        have := st.depth_le_of_ancestor hi; rw [st.depth_leaf i] at this; exact this
      have hdv_j : st.depth v ≤ w.length + 1 - j.1 := by
        have := st.depth_le_of_ancestor hj; rw [st.depth_leaf j] at this; exact this
      rw [slice_eq_take_drop (wTerm w) (by omega) (by omega),
        slice_eq_take_drop (wTerm w) (by omega) (by omega)] at hedge_eq
      have hsub_i : i.1 + st.depth v + 1 - (i.1 + st.depth p + 1) = st.depth v - st.depth p := by
        omega
      have hsub_j : j.1 + st.depth v + 1 - (j.1 + st.depth p + 1) = st.depth v - st.depth p := by
        omega
      rw [hsub_i, hsub_j, Nat.add_sub_cancel, Nat.add_sub_cancel] at hedge_eq
      have hsplit_i : ((wTerm w).drop i.1).take (st.depth v) =
          ((wTerm w).drop i.1).take (st.depth p) ++
            ((wTerm w).drop (i.1 + st.depth p)).take (st.depth v - st.depth p) := by
        conv_lhs => rw [show st.depth v = st.depth p + (st.depth v - st.depth p) by omega]
        rw [List.take_add, List.drop_drop]
      have hsplit_j : ((wTerm w).drop j.1).take (st.depth v) =
          ((wTerm w).drop j.1).take (st.depth p) ++
            ((wTerm w).drop (j.1 + st.depth p)).take (st.depth v - st.depth p) := by
        conv_lhs => rw [show st.depth v = st.depth p + (st.depth v - st.depth p) by omega]
        rw [List.take_add, List.drop_drop]
      rw [hsplit_i, hsplit_j, hpref, hedge_eq]

/-- Any common ancestor of two distinct suffix leaves has depth at most their LCP length. -/
theorem depth_le_lcpLen_of_common_ancestor {α : Type*} [DecidableEq α] {w : List α}
    (st : SuffixTree w) {v : Fin st.numNodes} {i j : Fin w.length} (hne : i ≠ j)
    (hi : IsTreeAncestor st.parent v (st.leafOfSuffix i))
    (hj : IsTreeAncestor st.parent v (st.leafOfSuffix j)) :
    st.depth v ≤ List.lcpLen (w.drop i.1) (w.drop j.1) := by
  rw [← lcpLen_drop_wTerm_eq w i.2 j.2 (fun h => hne (Fin.ext h)), List.le_lcpLen_iff]
  have hdv_i : st.depth v ≤ w.length + 1 - i.1 := by
    have := st.depth_le_of_ancestor hi; rw [st.depth_leaf i] at this; exact this
  have hdv_j : st.depth v ≤ w.length + 1 - j.1 := by
    have := st.depth_le_of_ancestor hj; rw [st.depth_leaf j] at this; exact this
  exact ⟨by rw [List.length_drop, length_wTerm]; exact hdv_i,
    by rw [List.length_drop, length_wTerm]; exact hdv_j,
    st.take_eq_of_common_ancestor hi hj⟩

/-- **LCA-depth = `List.lcpLen` theorem**: for any two distinct suffixes `i ≠ j`, the deepest
common ancestor `u` of `leafOfSuffix i` and `leafOfSuffix j` has string depth exactly
`List.lcpLen (w.drop i) (w.drop j)`. -/
theorem exists_common_ancestor_eq_lcpLen {α : Type*} [DecidableEq α] {w : List α}
    (st : SuffixTree w) {i j : Fin w.length} (hne : i ≠ j) :
    ∃ u : Fin st.numNodes,
      IsTreeAncestor st.parent u (st.leafOfSuffix i) ∧
      IsTreeAncestor st.parent u (st.leafOfSuffix j) ∧
      st.depth u = List.lcpLen (w.drop i.1) (w.drop j.1) := by
  classical
  let common : Finset (Fin st.numNodes) :=
    Finset.univ.filter fun u =>
      IsTreeAncestor st.parent u (st.leafOfSuffix i) ∧
      IsTreeAncestor st.parent u (st.leafOfSuffix j)
  have hne_c : common.Nonempty :=
    ⟨st.root, mem_filter.mpr ⟨mem_univ _, st.root_isAncestor _, st.root_isAncestor _⟩⟩
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image common st.depth hne_c
  rw [mem_filter] at hu_mem
  obtain ⟨hui, huj⟩ := hu_mem.2
  refine ⟨u, hui, huj, le_antisymm (st.depth_le_lcpLen_of_common_ancestor hne hui huj) ?_⟩
  have hu_ne_i : u ≠ st.leafOfSuffix i := by
    intro h
    rw [h] at huj
    exact hne (st.leafOfSuffix_injective (st.leaf_not_proper_ancestor i huj).symm)
  have hu_ne_j : u ≠ st.leafOfSuffix j := by
    intro h
    rw [h] at hui
    exact hne (st.leafOfSuffix_injective (st.leaf_not_proper_ancestor j hui))
  have hstep_child : ∀ {a b : Fin st.numNodes},
      IsTreeAncestor st.parent a b → a ≠ b →
      ∃ c, st.parent c = some a ∧ IsTreeAncestor st.parent c b := by
    intro a b hab hneq
    rcases Relation.ReflTransGen.cases_head hab with rfl | ⟨c, hac, hcb⟩
    · exact (hneq rfl).elim
    · exact ⟨c, hac, hcb⟩
  obtain ⟨c₁, hc₁p, hc₁i⟩ := hstep_child hui hu_ne_i
  obtain ⟨c₂, hc₂p, hc₂j⟩ := hstep_child huj hu_ne_j
  have hc_ne : c₁ ≠ c₂ := by
    intro heq
    subst heq
    have hc_mem : c₁ ∈ common := mem_filter.mpr ⟨mem_univ _, hc₁i, hc₂j⟩
    have hle := hu_max c₁ hc_mem
    have hne0 : c₁.1 ≠ 0 := by
      intro h0
      have hc0 : c₁ = st.root := Fin.ext h0
      rw [hc0, st.parent_root_eq] at hc₁p
      cases hc₁p
    obtain ⟨p, hp, hlt⟩ := st.parent_some_of_ne_root c₁ hne0
    rw [hp] at hc₁p; injection hc₁p with hpu; subst hpu
    omega
  have hdiff_char := st.children_first_char_inj u c₁ c₂
    ((st.mem_children_iff u c₁).mpr hc₁p) ((st.mem_children_iff u c₂).mpr hc₂p) hc_ne
  have hev1 := st.edge_valid c₁ u hc₁p
  have hev2 := st.edge_valid c₂ u hc₂p
  have hel1 := st.edge_label_eq c₁ u i hc₁p hc₁i
  have hel2 := st.edge_label_eq c₂ u j hc₂p hc₂j
  have hlt1 : st.depth u < st.depth c₁ := by
    have hne0 : c₁.1 ≠ 0 := by
      intro h0
      have hc0 : c₁ = st.root := Fin.ext h0
      rw [hc0, st.parent_root_eq] at hc₁p
      cases hc₁p
    obtain ⟨p, hp, hlt⟩ := st.parent_some_of_ne_root c₁ hne0
    rw [hp] at hc₁p; injection hc₁p with hpu; subst hpu; exact hlt
  have hlt2 : st.depth u < st.depth c₂ := by
    have hne0 : c₂.1 ≠ 0 := by
      intro h0
      have hc0 : c₂ = st.root := Fin.ext h0
      rw [hc0, st.parent_root_eq] at hc₂p
      cases hc₂p
    obtain ⟨p, hp, hlt⟩ := st.parent_some_of_ne_root c₂ hne0
    rw [hp] at hc₂p; injection hc₂p with hpu; subst hpu; exact hlt
  have hdi : st.depth c₁ ≤ w.length + 1 - i.1 := by
    have := st.depth_le_of_ancestor hc₁i; rw [st.depth_leaf i] at this; exact this
  have hdj : st.depth c₂ ≤ w.length + 1 - j.1 := by
    have := st.depth_le_of_ancestor hc₂j; rw [st.depth_leaf j] at this; exact this
  have hchar1 : (wTerm w)[st.edgeStart c₁ - 1]? = (wTerm w)[i.1 + st.depth u]? := by
    have hlen1 : 0 < (slice (wTerm w) (st.edgeStart c₁) (st.edgeEnd c₁)).length := by
      rw [length_slice (wTerm w) hev1.1 (by omega) (by rw [length_wTerm]; exact hev1.2.1)]; omega
    have hlen1' : 0 < (slice (wTerm w) (i.1 + st.depth u + 1) (i.1 + st.depth c₁)).length := by
      rw [length_slice (wTerm w) (by omega) (by omega) (by rw [length_wTerm]; omega)]; omega
    have hg : (slice (wTerm w) (st.edgeStart c₁) (st.edgeEnd c₁))[0]'hlen1 =
        (slice (wTerm w) (i.1 + st.depth u + 1) (i.1 + st.depth c₁))[0]'hlen1' := by
      simp only [hel1]
    rw [getElem_slice (wTerm w) hev1.1 (by omega) (by rw [length_wTerm]; exact hev1.2.1),
      getElem_slice (wTerm w) (by omega) (by omega) (by rw [length_wTerm]; omega)] at hg
    simp only [Nat.add_zero, Nat.add_sub_cancel] at hg
    rw [List.getElem?_eq_getElem (by rw [length_wTerm]; omega),
      List.getElem?_eq_getElem (by rw [length_wTerm]; omega), hg]
  have hchar2 : (wTerm w)[st.edgeStart c₂ - 1]? = (wTerm w)[j.1 + st.depth u]? := by
    have hlen2 : 0 < (slice (wTerm w) (st.edgeStart c₂) (st.edgeEnd c₂)).length := by
      rw [length_slice (wTerm w) hev2.1 (by omega) (by rw [length_wTerm]; exact hev2.2.1)]; omega
    have hlen2' : 0 < (slice (wTerm w) (j.1 + st.depth u + 1) (j.1 + st.depth c₂)).length := by
      rw [length_slice (wTerm w) (by omega) (by omega) (by rw [length_wTerm]; omega)]; omega
    have hg : (slice (wTerm w) (st.edgeStart c₂) (st.edgeEnd c₂))[0]'hlen2 =
        (slice (wTerm w) (j.1 + st.depth u + 1) (j.1 + st.depth c₂))[0]'hlen2' := by
      simp only [hel2]
    rw [getElem_slice (wTerm w) hev2.1 (by omega) (by rw [length_wTerm]; exact hev2.2.1),
      getElem_slice (wTerm w) (by omega) (by omega) (by rw [length_wTerm]; omega)] at hg
    simp only [Nat.add_zero, Nat.add_sub_cancel] at hg
    rw [List.getElem?_eq_getElem (by rw [length_wTerm]; omega),
      List.getElem?_eq_getElem (by rw [length_wTerm]; omega), hg]
  rw [hchar1, hchar2] at hdiff_char
  by_contra hlt_lcp
  have hge : st.depth u + 1 ≤ List.lcpLen ((wTerm w).drop i.1) ((wTerm w).drop j.1) := by
    rw [lcpLen_drop_wTerm_eq w i.2 j.2 (fun h => hne (Fin.ext h))]; omega
  have htake := (List.le_lcpLen_iff.mp hge).2.2
  have hget : (((wTerm w).drop i.1).take (st.depth u + 1))[st.depth u]'(by
        rw [List.length_take, List.length_drop, length_wTerm]; omega) =
      (((wTerm w).drop j.1).take (st.depth u + 1))[st.depth u]'(by
        rw [List.length_take, List.length_drop, length_wTerm]; omega) := by
    simp only [htake]
  simp only [List.getElem_take, List.getElem_drop] at hget
  apply hdiff_char
  rw [List.getElem?_eq_getElem (by rw [length_wTerm]; omega),
    List.getElem?_eq_getElem (by rw [length_wTerm]; omega), hget]

/-! ### Unconditional construction `SuffixTree.build` (non-vacuity for every `w : List α`) -/

/-- The canonical set of compacted suffix-trie node strings of `w$`: root `[]`, all `n` suffix
leaves `(wTerm w).drop i`, and all branching LCPs of distinct suffixes. -/
private def canonicalNodes {α : Type*} [DecidableEq α] (w : List α) :
    Finset (List (Option α)) :=
  insert []
    (((Finset.univ : Finset (Fin w.length)).image fun i => (wTerm w).drop i.1) ∪
     (((Finset.univ : Finset (Fin w.length)) ×ˢ (Finset.univ : Finset (Fin w.length))).filter
       fun p => p.1 ≠ p.2).image
       fun p => ((wTerm w).drop p.1.1).take (List.lcpLen (w.drop p.1.1) (w.drop p.2.1)))

private theorem mem_canonicalNodes_root {α : Type*} [DecidableEq α] (w : List α) :
    ([] : List (Option α)) ∈ canonicalNodes w :=
  mem_insert_self _ _

private theorem mem_canonicalNodes_leaf {α : Type*} [DecidableEq α] (w : List α)
    (i : Fin w.length) : (wTerm w).drop i.1 ∈ canonicalNodes w :=
  mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))

private theorem mem_canonicalNodes_lcp {α : Type*} [DecidableEq α] (w : List α)
    {i j : Fin w.length} (hne : i ≠ j) :
    ((wTerm w).drop i.1).take (List.lcpLen (w.drop i.1) (w.drop j.1)) ∈ canonicalNodes w :=
  mem_insert_of_mem (mem_union_right _ (mem_image.mpr
    ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hne⟩, rfl⟩))

private theorem canonicalNodes_prefix_of_some_leaf {α : Type*} [DecidableEq α] (w : List α)
    {s : List (Option α)} (hs : s ∈ canonicalNodes w) (hne : s ≠ []) :
    ∃ i : Fin w.length, s <+: (wTerm w).drop i.1 := by
  unfold canonicalNodes at hs
  rcases mem_insert.mp hs with rfl | hrest
  · exact (hne rfl).elim
  · rcases mem_union.mp hrest with hleaf | hbr
    · rcases mem_image.mp hleaf with ⟨i, _, rfl⟩
      exact ⟨i, List.prefix_refl _⟩
    · rcases mem_image.mp hbr with ⟨⟨i, j⟩, _, rfl⟩
      exact ⟨i, List.take_prefix _ _⟩

private theorem canonicalNodes_not_leaf_two_suffixes {α : Type*} [DecidableEq α] (w : List α)
    {s : List (Option α)} (hs : s ∈ canonicalNodes w) (hne : s ≠ [])
    (hnotleaf : ∀ i : Fin w.length, (wTerm w).drop i.1 ≠ s) :
    ∃ i j : Fin w.length, s <+: (wTerm w).drop i.1 ∧ s <+: (wTerm w).drop j.1 ∧
      (wTerm w)[i.1 + s.length]? ≠ (wTerm w)[j.1 + s.length]? := by
  unfold canonicalNodes at hs
  rcases mem_insert.mp hs with rfl | hrest
  · exact (hne rfl).elim
  · rcases mem_union.mp hrest with hleaf | hbr
    · rcases mem_image.mp hleaf with ⟨i, _, rfl⟩
      exact (hnotleaf i rfl).elim
    · rcases mem_image.mp hbr with ⟨⟨i, j⟩, hp, rfl⟩
      have hij : i ≠ j := (mem_filter.mp hp).2
      set d := List.lcpLen (w.drop i.1) (w.drop j.1)
      have hd_eq : d = List.lcpLen ((wTerm w).drop i.1) ((wTerm w).drop j.1) :=
        (lcpLen_drop_wTerm_eq w i.2 j.2 (fun h => hij (Fin.ext h))).symm
      have hle := List.le_lcpLen_iff.mp (le_of_eq hd_eq)
      have hlen_s : (((wTerm w).drop i.1).take d).length = d :=
        List.length_take_of_le hle.1
      refine ⟨i, j, List.take_prefix d _, ?_, ?_⟩
      · rw [hle.2.2]; exact List.take_prefix d _
      · rw [hlen_s]
        have hi_lt : i.1 + d < (wTerm w).length := by
          have : d ≤ w.length - i.1 := by
            have := List.lcpLen_le_length_left (w.drop i.1) (w.drop j.1)
            rwa [List.length_drop] at this
          rw [length_wTerm]; omega
        have hj_lt : j.1 + d < (wTerm w).length := by
          have : d ≤ w.length - j.1 := by
            have := List.lcpLen_le_length_right (w.drop i.1) (w.drop j.1)
            rwa [List.length_drop] at this
          rw [length_wTerm]; omega
        rw [List.getElem?_eq_getElem hi_lt, List.getElem?_eq_getElem hj_lt]
        intro heq
        have hch := Option.some.inj heq
        have hd1 : d + 1 ≤ List.lcpLen ((wTerm w).drop i.1) ((wTerm w).drop j.1) := by
          rw [List.le_lcpLen_iff]
          refine ⟨by rw [List.length_drop]; omega, by rw [List.length_drop]; omega, ?_⟩
          rw [List.take_add_one, List.take_add_one, hle.2.2,
            List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
            List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
            List.getElem_drop, List.getElem_drop, hch]
        omega

/-- **Unconditional suffix-tree construction**: builds a genuine `SuffixTree w` for every string
`w : List α` over any alphabet with `[DecidableEq α]`. -/
noncomputable def build {α : Type*} [DecidableEq α] (w : List α) : SuffixTree w := by
  classical
  let S := canonicalNodes w
  let nodeList : List (List (Option α)) := [] :: (S.erase []).toList
  have hnd : nodeList.Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp [Finset.mem_toList], Finset.nodup_toList _⟩
  have hmem_list : ∀ s, s ∈ nodeList ↔ s ∈ S := by
    intro s
    simp only [nodeList, List.mem_cons, Finset.mem_toList, mem_erase]
    constructor
    · rintro (rfl | ⟨_, hs⟩)
      · exact mem_canonicalNodes_root w
      · exact hs
    · intro hs
      by_cases h0 : s = []
      · exact Or.inl h0
      · exact Or.inr ⟨h0, hs⟩
  let m := nodeList.length
  have hm_pos : 0 < m := by simp [m, nodeList]
  have hnode_zero : nodeList[0]'hm_pos = [] := rfl
  have hnode_ne_nil : ∀ v : Fin m, v.1 ≠ 0 → nodeList[v.1]'v.2 ≠ [] := by
    intro v hv hnil
    have h0 : nodeList[0]'hm_pos = nodeList[v.1]'v.2 := by rw [hnode_zero, hnil]
    have := hnd.getElem_inj_iff.mp h0
    omega
  let idxOfNode : ∀ s ∈ S, Fin m := fun s hs =>
    ⟨nodeList.idxOf s, List.idxOf_lt_length_iff.mpr ((hmem_list s).mpr hs)⟩
  have hget_idx : ∀ s (hs : s ∈ S), nodeList[(idxOfNode s hs).1]'(idxOfNode s hs).2 = s :=
    fun s hs => List.getElem_idxOf _
  let properPrefs : Fin m → Finset (List (Option α)) := fun v =>
    S.filter fun p => p <+: nodeList[v.1]'v.2 ∧ p.length < (nodeList[v.1]'v.2).length
  have hpp_ne : ∀ v : Fin m, v.1 ≠ 0 → (properPrefs v).Nonempty := by
    intro v hv
    refine ⟨[], mem_filter.mpr ⟨mem_canonicalNodes_root w, List.nil_prefix, ?_⟩⟩
    exact List.length_pos_iff.mpr (hnode_ne_nil v hv)
  let parFn : Fin m → Option (Fin m) := fun v =>
    if hv : v.1 = 0 then none
    else
      let p := (Finset.exists_max_image (properPrefs v) List.length (hpp_ne v hv)).choose
      have hp_mem : p ∈ S :=
        (mem_filter.mp
          (Finset.exists_max_image (properPrefs v) List.length (hpp_ne v hv)).choose_spec.1).1
      some (idxOfNode p hp_mem)
  have hpar_spec : ∀ (v : Fin m) (hv : v.1 ≠ 0) (p : Fin m), parFn v = some p →
      nodeList[p.1]'p.2 <+: nodeList[v.1]'v.2 ∧
      (nodeList[p.1]'p.2).length < (nodeList[v.1]'v.2).length ∧
      ∀ q ∈ S, q <+: nodeList[v.1]'v.2 → q.length < (nodeList[v.1]'v.2).length →
        q.length ≤ (nodeList[p.1]'p.2).length := by
    intro v hv p hp
    dsimp only [parFn] at hp
    simp only [hv, ↓reduceDIte] at hp
    injection hp with hpeq
    subst hpeq
    set sp := (Finset.exists_max_image (properPrefs v) List.length (hpp_ne v hv)).choose
    have hsp := (Finset.exists_max_image (properPrefs v) List.length (hpp_ne v hv)).choose_spec
    have hsp_flt := mem_filter.mp hsp.1
    rw [hget_idx sp hsp_flt.1]
    exact ⟨hsp_flt.2.1, hsp_flt.2.2, fun q hq hqpref hqlen =>
      hsp.2 q (mem_filter.mpr ⟨hq, hqpref, hqlen⟩)⟩
  have hanc_iff : ∀ u v : Fin m,
      IsTreeAncestor parFn u v ↔ nodeList[u.1]'u.2 <+: nodeList[v.1]'v.2 := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact List.prefix_refl _
      | @tail b c _ hbc ih =>
        have hc0 : c.1 ≠ 0 := by
          intro h0; simp only [parFn, h0, ↓reduceDIte] at hbc; cases hbc
        exact ih.trans (hpar_spec c hc0 b hbc).1
    · intro hpref
      induction hd : (nodeList[v.1]'v.2).length using Nat.strong_induction_on generalizing v with
      | ind d ih =>
        by_cases huv : u = v
        · subst huv; exact IsTreeAncestor.refl _ _
        · have hlt_len : (nodeList[u.1]'u.2).length < (nodeList[v.1]'v.2).length := by
            have hle := hpref.length_le
            have hne_s : nodeList[u.1]'u.2 ≠ nodeList[v.1]'v.2 := fun h =>
              huv (Fin.ext (hnd.getElem_inj_iff.mp h))
            by_contra hge
            have heq_len : (nodeList[u.1]'u.2).length = (nodeList[v.1]'v.2).length := by omega
            exact hne_s (hpref.eq_of_length heq_len)
          have hv0 : v.1 ≠ 0 := by
            intro h0
            have hv_nil : nodeList[v.1]'v.2 = [] := by
              have : v = ⟨0, hm_pos⟩ := Fin.ext h0; rw [this]; exact hnode_zero
            rw [hv_nil, List.length_nil] at hlt_len; omega
          obtain ⟨p, hp⟩ : ∃ p, parFn v = some p := by
            dsimp only [parFn]; simp only [hv0, ↓reduceDIte]; exact ⟨_, rfl⟩
          have hps := hpar_spec v hv0 p hp
          have hu_in_S : nodeList[u.1]'u.2 ∈ S := (hmem_list _).mp (List.getElem_mem u.2)
          have hu_le_p : (nodeList[u.1]'u.2).length ≤ (nodeList[p.1]'p.2).length :=
            hps.2.2 _ hu_in_S hpref hlt_len
          have hu_pref_p : nodeList[u.1]'u.2 <+: nodeList[p.1]'p.2 := by
            rw [List.prefix_iff_eq_take] at hpref ⊢
            have hp_pref := List.prefix_iff_eq_take.mp hps.1
            rw [hp_pref, List.take_take, Nat.min_eq_left hu_le_p]
            exact hpref
          exact (ih (nodeList[p.1]'p.2).length (by omega) p hu_pref_p rfl).trans
            (IsTreeAncestor.of_parent hp)
  let leafFn : Fin w.length → Fin m := fun i =>
    idxOfNode ((wTerm w).drop i.1) (mem_canonicalNodes_leaf w i)
  have hleaf_str : ∀ i : Fin w.length, nodeList[(leafFn i).1]'(leafFn i).2 = (wTerm w).drop i.1 :=
    fun i => hget_idx ((wTerm w).drop i.1) (mem_canonicalNodes_leaf w i)
  have hleaf_inj : Function.Injective leafFn := by
    intro i j hij
    have h := congrArg (fun v : Fin m => (nodeList[v.1]'v.2).length) hij
    rw [hleaf_str, hleaf_str, List.length_drop, List.length_drop, length_wTerm] at h
    exact Fin.ext (by omega)
  have hleaf_ne0 : ∀ i : Fin w.length, (leafFn i).1 ≠ 0 := by
    intro i h0
    have h := hleaf_str i
    have hnil : nodeList[(leafFn i).1]'(leafFn i).2 = [] := by
      have : leafFn i = ⟨0, hm_pos⟩ := Fin.ext h0; rw [this]; exact hnode_zero
    rw [hnil] at h
    have := congrArg List.length h
    rw [List.length_nil, List.length_drop, length_wTerm] at this
    omega
  have hleaf_no_child : ∀ (i : Fin w.length) (u : Fin m), parFn u ≠ some (leafFn i) := by
    intro i u hu
    have hu0 : u.1 ≠ 0 := by
      intro h0; simp only [parFn, h0, ↓reduceDIte] at hu; cases hu
    have hps := hpar_spec u hu0 (leafFn i) hu
    rw [hleaf_str i] at hps
    have hu_in_S : nodeList[u.1]'u.2 ∈ S := (hmem_list _).mp (List.getElem_mem u.2)
    obtain ⟨j, hj⟩ := canonicalNodes_prefix_of_some_leaf w hu_in_S (hnode_ne_nil u hu0)
    have hpref_ij : (wTerm w).drop i.1 <+: (wTerm w).drop j.1 := hps.1.trans hj
    have hlen_le : w.length + 1 - i.1 ≤ w.length + 1 - j.1 := by
      have := hpref_ij.length_le; rwa [List.length_drop, List.length_drop, length_wTerm] at this
    have hlast_eq : ((wTerm w).drop i.1)[w.length - i.1]'(by
          rw [List.length_drop, length_wTerm]; omega) =
        ((wTerm w).drop j.1)[w.length - i.1]'(by
          rw [List.length_drop, length_wTerm]; omega) := by
      rcases hpref_ij with ⟨t, ht⟩
      have hlen_i : w.length - i.1 < ((wTerm w).drop i.1).length := by
        rw [List.length_drop, length_wTerm]; omega
      have h1 : ((wTerm w).drop i.1 ++ t)[w.length - i.1]'(by rw [List.length_append]; omega) =
          ((wTerm w).drop i.1)[w.length - i.1]'hlen_i := List.getElem_append_left hlen_i
      exact h1.symm.trans (by congr 1)
    simp only [List.getElem_drop] at hlast_eq
    have hl : (wTerm w)[i.1 + (w.length - i.1)]'(by rw [length_wTerm]; omega) = none := by
      have := getElem_wTerm_last w; convert this using 2; omega
    rw [hl] at hlast_eq
    have hij : j.1 = i.1 := by
      by_contra hne
      have hr : (wTerm w)[j.1 + (w.length - i.1)]'(by rw [length_wTerm]; omega) =
          some (w[j.1 + (w.length - i.1)]'(by omega)) := getElem_wTerm_lt w (by omega)
      rw [hr] at hlast_eq; cases hlast_eq
    have hlen_u := hj.length_le
    rw [List.length_drop, length_wTerm] at hlen_u
    rw [List.length_drop, length_wTerm] at hps
    omega
  let childrenFn : Fin m → List (Fin m) := fun v =>
    (List.finRange m).filter fun u => decide (parFn u = some v)
  have hch_nd : ∀ v, (childrenFn v).Nodup := fun v => (List.nodup_finRange m).filter _
  have hch_mem : ∀ v u, u ∈ childrenFn v ↔ parFn u = some v := by
    intro v u
    simp [childrenFn, List.mem_finRange]
  have hch_leaf : ∀ i, childrenFn (leafFn i) = [] := by
    intro i
    rw [List.eq_nil_iff_forall_not_mem]
    intro u hu
    exact hleaf_no_child i u ((hch_mem _ _).mp hu)
  have hchild_of_proper_desc : ∀ (v u : Fin m),
      nodeList[v.1]'v.2 <+: nodeList[u.1]'u.2 →
      (nodeList[v.1]'v.2).length < (nodeList[u.1]'u.2).length →
      ∃ c, parFn c = some v ∧ nodeList[c.1]'c.2 <+: nodeList[u.1]'u.2 := by
    intro v u hpref hlt
    have hanc : IsTreeAncestor parFn v u := (hanc_iff v u).mpr hpref
    have hne : v ≠ u := fun h => by subst h; omega
    rcases Relation.ReflTransGen.cases_head hanc with rfl | ⟨c, hvc, hcu⟩
    · exact (hne rfl).elim
    · exact ⟨c, hvc, (hanc_iff c u).mp hcu⟩
  have hint_two : ∀ v : Fin m, v.1 ≠ 0 → (∀ i, leafFn i ≠ v) → 2 ≤ (childrenFn v).length := by
    intro v hv0 hnotleaf
    have hv_in_S : nodeList[v.1]'v.2 ∈ S := (hmem_list _).mp (List.getElem_mem v.2)
    have hnotleaf' : ∀ i : Fin w.length, (wTerm w).drop i.1 ≠ nodeList[v.1]'v.2 := by
      intro i heq
      apply hnotleaf i
      apply Fin.ext
      exact hnd.getElem_inj_iff.mp (by rw [hleaf_str i, heq])
    obtain ⟨i, j, hpi, hpj, hdiff⟩ :=
      canonicalNodes_not_leaf_two_suffixes w hv_in_S (hnode_ne_nil v hv0) hnotleaf'
    have hlt_i : (nodeList[v.1]'v.2).length < ((wTerm w).drop i.1).length :=
      lt_of_le_of_ne hpi.length_le fun heq => hnotleaf' i (hpi.eq_of_length heq).symm
    have hlt_j : (nodeList[v.1]'v.2).length < ((wTerm w).drop j.1).length :=
      lt_of_le_of_ne hpj.length_le fun heq => hnotleaf' j (hpj.eq_of_length heq).symm
    obtain ⟨c₁, hc₁p, hc₁i⟩ := hchild_of_proper_desc v (leafFn i)
      (by rwa [hleaf_str i]) (by rwa [hleaf_str i])
    obtain ⟨c₂, hc₂p, hc₂j⟩ := hchild_of_proper_desc v (leafFn j)
      (by rwa [hleaf_str j]) (by rwa [hleaf_str j])
    have hc_ne : c₁ ≠ c₂ := by
      intro heq
      subst heq
      have hc0 : c₁.1 ≠ 0 := by
        intro h0; simp only [parFn, h0, ↓reduceDIte] at hc₁p; cases hc₁p
      have hps := hpar_spec c₁ hc0 v hc₁p
      rw [hleaf_str i] at hc₁i
      rw [hleaf_str j] at hc₂j
      have hc1_get : ((wTerm w).drop i.1)[(nodeList[v.1]'v.2).length]? =
          (nodeList[c₁.1]'c₁.2)[(nodeList[v.1]'v.2).length]? := by
        rcases hc₁i with ⟨t, ht⟩
        rw [← ht, List.getElem?_append_left hps.2.1]
      have hc2_get : ((wTerm w).drop j.1)[(nodeList[v.1]'v.2).length]? =
          (nodeList[c₁.1]'c₁.2)[(nodeList[v.1]'v.2).length]? := by
        rcases hc₂j with ⟨t, ht⟩
        rw [← ht, List.getElem?_append_left hps.2.1]
      have hsame : (wTerm w)[i.1 + (nodeList[v.1]'v.2).length]? =
          (wTerm w)[j.1 + (nodeList[v.1]'v.2).length]? := by
        simpa [List.getElem?_drop] using hc1_get.trans hc2_get.symm
      exact hdiff hsame
    have hmem1 : c₁ ∈ childrenFn v := (hch_mem v c₁).mpr hc₁p
    have hmem2 : c₂ ∈ childrenFn v := (hch_mem v c₂).mpr hc₂p
    have hcard : 2 ≤ (childrenFn v).toFinset.card :=
      Finset.one_lt_card.mpr
        ⟨c₁, List.mem_toFinset.mpr hmem1, c₂, List.mem_toFinset.mpr hmem2, hc_ne⟩
    have hle := List.toFinset_card_le (childrenFn v)
    omega
  have hm_le : m ≤ 2 * w.length + 1 := by
    let leafSet : Finset (Fin m) := Finset.univ.image leafFn
    let intSet : Finset (Fin m) := (Finset.univ.erase ⟨0, hm_pos⟩) \ leafSet
    have hsum_deg : ∑ v : Fin m, (childrenFn v).length = m - 1 := by
      have hcard_eq : ∀ v : Fin m, (childrenFn v).length =
          ((Finset.univ : Finset (Fin m)).filter fun u => parFn u = some v).card := by
        intro v
        rw [← List.toFinset_card_of_nodup (hch_nd v)]
        congr 1
        ext u
        simp only [List.mem_toFinset, hch_mem, mem_filter, mem_univ, true_and]
      simp_rw [hcard_eq]
      rw [← Finset.card_biUnion]
      · have heq : Finset.univ.biUnion (fun v : Fin m =>
            (Finset.univ : Finset (Fin m)).filter fun u => parFn u = some v) =
            Finset.univ.erase ⟨0, hm_pos⟩ := by
          ext u
          simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_erase, and_true]
          constructor
          · rintro ⟨v, hv⟩ h0
            rw [h0] at hv; simp only [parFn, ↓reduceDIte] at hv; cases hv
          · intro hne
            have hu0 : u.1 ≠ 0 := fun h => hne (Fin.ext h)
            dsimp only [parFn]; simp only [hu0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rw [heq, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u h1 h2
        rw [mem_filter] at h1 h2
        rw [h1.2] at h2
        exact hne (Option.some.inj h2.2)
    have hsum_ge : 2 * intSet.card ≤ ∑ v : Fin m, (childrenFn v).length := by
      calc
        2 * intSet.card = ∑ _v ∈ intSet, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ v ∈ intSet, (childrenFn v).length := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [mem_sdiff, mem_erase, mem_image] at hv
          have hv0 : v.1 ≠ 0 := fun h => hv.1.1 (Fin.ext h)
          have hnotl : ∀ i, leafFn i ≠ v := fun i h => hv.2 ⟨i, mem_univ _, h⟩
          exact hint_two v hv0 hnotl
        _ ≤ ∑ v : Fin m, (childrenFn v).length :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hleaf_card : leafSet.card = w.length := by
      rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin]
    have hdisj : Disjoint intSet leafSet := Finset.sdiff_disjoint
    have hunion : intSet ∪ leafSet = Finset.univ.erase ⟨0, hm_pos⟩ := by
      refine Finset.sdiff_union_of_subset fun v hv => ?_
      rcases mem_image.mp hv with ⟨i, _, rfl⟩
      exact mem_erase.mpr ⟨fun h => hleaf_ne0 i (congrArg Fin.val h), mem_univ _⟩
    have htot : intSet.card + leafSet.card = m - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hex_rep : ∀ v : Fin m, v.1 ≠ 0 →
      ∃ i : Fin w.length, nodeList[v.1]'v.2 <+: (wTerm w).drop i.1 :=
    fun v hv0 => canonicalNodes_prefix_of_some_leaf w ((hmem_list _).mp (List.getElem_mem v.2))
      (hnode_ne_nil v hv0)
  let edgeStartFn : Fin m → ℕ := fun v =>
    if hv0 : v.1 = 0 then 0
    else
      let i := (hex_rep v hv0).choose
      let dp := match parFn v with | some p => (nodeList[p.1]'p.2).length | none => 0
      i.1 + dp + 1
  let edgeEndFn : Fin m → ℕ := fun v =>
    if hv0 : v.1 = 0 then 0
    else
      let i := (hex_rep v hv0).choose
      i.1 + (nodeList[v.1]'v.2).length
  exact
    { numNodes := m
      numNodes_pos := hm_pos
      numNodes_le := hm_le
      parent := parFn
      depth := fun v => (nodeList[v.1]'v.2).length
      edgeStart := edgeStartFn
      edgeEnd := edgeEndFn
      children := childrenFn
      leafOfSuffix := leafFn
      parent_root := by simp [parFn]
      depth_root := by simp [hnode_zero]
      parent_some_of_ne_root := fun v hv0 => by
        obtain ⟨p, hp⟩ : ∃ p, parFn v = some p := by
          dsimp only [parFn]; simp only [hv0, ↓reduceDIte]; exact ⟨_, rfl⟩
        exact ⟨p, hp, (hpar_spec v hv0 p hp).2.1⟩
      children_nodup := hch_nd
      mem_children_iff := hch_mem
      leafOfSuffix_injective := hleaf_inj
      leafOfSuffix_ne_root := hleaf_ne0
      depth_leaf := fun i => by rw [hleaf_str i, List.length_drop, length_wTerm]
      children_leaf := hch_leaf
      internal_two_children := hint_two
      edge_valid := fun v p hp => by
        have hv0 : v.1 ≠ 0 := by
          intro h0; simp only [parFn, h0, ↓reduceDIte] at hp; cases hp
        have hps := hpar_spec v hv0 p hp
        dsimp only [edgeStartFn, edgeEndFn]
        simp only [hv0, ↓reduceDIte, hp]
        have hi_pref := (hex_rep v hv0).choose_spec
        have hle_len := hi_pref.length_le
        rw [List.length_drop, length_wTerm] at hle_len
        omega
      edge_label_eq := fun v p i hp hanc => by
        have hv0 : v.1 ≠ 0 := by
          intro h0; simp only [parFn, h0, ↓reduceDIte] at hp; cases hp
        have hps := hpar_spec v hv0 p hp
        dsimp only [edgeStartFn, edgeEndFn]
        simp only [hv0, ↓reduceDIte, hp]
        set i₀ := (hex_rep v hv0).choose
        have hi₀_pref : nodeList[v.1]'v.2 <+: (wTerm w).drop i₀.1 := (hex_rep v hv0).choose_spec
        have hi_pref : nodeList[v.1]'v.2 <+: (wTerm w).drop i.1 := by
          have := (hanc_iff v (leafFn i)).mp hanc
          rwa [hleaf_str i] at this
        have hlen_i₀ := hi₀_pref.length_le
        have hlen_i := hi_pref.length_le
        rw [List.length_drop, length_wTerm] at hlen_i₀ hlen_i
        rw [slice_eq_take_drop (wTerm w) (by omega) (by omega),
          slice_eq_take_drop (wTerm w) (by omega) (by omega)]
        have hsub1 : i₀.1 + (nodeList[v.1]'v.2).length + 1 -
            (i₀.1 + (nodeList[p.1]'p.2).length + 1) =
            (nodeList[v.1]'v.2).length - (nodeList[p.1]'p.2).length := by omega
        have hsub2 : i.1 + (nodeList[v.1]'v.2).length + 1 -
            (i.1 + (nodeList[p.1]'p.2).length + 1) =
            (nodeList[v.1]'v.2).length - (nodeList[p.1]'p.2).length := by omega
        rw [hsub1, hsub2, Nat.add_sub_cancel, Nat.add_sub_cancel]
        rcases hi₀_pref with ⟨t₀, ht₀⟩
        rcases hi_pref with ⟨t, ht⟩
        have hdrop1 : (wTerm w).drop (i₀.1 + (nodeList[p.1]'p.2).length) =
            (nodeList[v.1]'v.2).drop (nodeList[p.1]'p.2).length ++ t₀ := by
          rw [← List.drop_drop, ← ht₀, List.drop_append_of_le_length hps.2.1.le]
        have hdrop2 : (wTerm w).drop (i.1 + (nodeList[p.1]'p.2).length) =
            (nodeList[v.1]'v.2).drop (nodeList[p.1]'p.2).length ++ t := by
          rw [← List.drop_drop, ← ht, List.drop_append_of_le_length hps.2.1.le]
        rw [hdrop1, hdrop2, List.take_left' (by rw [List.length_drop]),
          List.take_left' (by rw [List.length_drop])]
      children_first_char_inj := fun p c₁ c₂ hc₁ hc₂ hne heq => by
        have hc₁p := (hch_mem p c₁).mp hc₁
        have hc₂p := (hch_mem p c₂).mp hc₂
        have hc₁0 : c₁.1 ≠ 0 := by
          intro h0; simp only [parFn, h0, ↓reduceDIte] at hc₁p; cases hc₁p
        have hc₂0 : c₂.1 ≠ 0 := by
          intro h0; simp only [parFn, h0, ↓reduceDIte] at hc₂p; cases hc₂p
        have hps1 := hpar_spec c₁ hc₁0 p hc₁p
        have hps2 := hpar_spec c₂ hc₂0 p hc₂p
        dsimp only [edgeStartFn] at heq
        simp only [hc₁0, hc₂0, ↓reduceDIte, hc₁p, hc₂p, Nat.add_sub_cancel] at heq
        set i₁ := (hex_rep c₁ hc₁0).choose
        set i₂ := (hex_rep c₂ hc₂0).choose
        have hi₁_pref : nodeList[c₁.1]'c₁.2 <+: (wTerm w).drop i₁.1 := (hex_rep c₁ hc₁0).choose_spec
        have hi₂_pref : nodeList[c₂.1]'c₂.2 <+: (wTerm w).drop i₂.1 := (hex_rep c₂ hc₂0).choose_spec
        have hne_i : i₁ ≠ i₂ := by
          intro heqi
          have hi₂_pref' : nodeList[c₂.1]'c₂.2 <+: (wTerm w).drop i₁.1 := by
            rw [heqi]; exact hi₂_pref
          have h12 : nodeList[c₁.1]'c₁.2 <+: nodeList[c₂.1]'c₂.2 ∨
              nodeList[c₂.1]'c₂.2 <+: nodeList[c₁.1]'c₁.2 := by
            rcases le_total (nodeList[c₁.1]'c₁.2).length (nodeList[c₂.1]'c₂.2).length with hle | hle
            · left
              rw [List.prefix_iff_eq_take] at hi₁_pref hi₂_pref' ⊢
              rw [hi₂_pref', List.take_take, Nat.min_eq_left hle]; exact hi₁_pref
            · right
              rw [List.prefix_iff_eq_take] at hi₁_pref hi₂_pref' ⊢
              rw [hi₁_pref, List.take_take, Nat.min_eq_left hle]; exact hi₂_pref'
          have hne_str : nodeList[c₁.1]'c₁.2 ≠ nodeList[c₂.1]'c₂.2 := fun h =>
            hne (Fin.ext (hnd.getElem_inj_iff.mp h))
          rcases h12 with h12 | h21
          · have hlt : (nodeList[c₁.1]'c₁.2).length < (nodeList[c₂.1]'c₂.2).length :=
              lt_of_le_of_ne h12.length_le fun h => hne_str (h12.eq_of_length h)
            have hle_p := hps2.2.2 _ ((hmem_list _).mp (List.getElem_mem c₁.2)) h12 hlt
            omega
          · have hlt : (nodeList[c₂.1]'c₂.2).length < (nodeList[c₁.1]'c₁.2).length :=
              lt_of_le_of_ne h21.length_le fun h => hne_str (h21.eq_of_length h).symm
            have hle_p := hps1.2.2 _ ((hmem_list _).mp (List.getElem_mem c₂.2)) h21 hlt
            omega
        set d := List.lcpLen (w.drop i₁.1) (w.drop i₂.1)
        have hd_eq : d = List.lcpLen ((wTerm w).drop i₁.1) ((wTerm w).drop i₂.1) :=
          (lcpLen_drop_wTerm_eq w i₁.2 i₂.2 (fun h => hne_i (Fin.ext h))).symm
        have hlen_p_lt_d : (nodeList[p.1]'p.2).length + 1 ≤ d := by
          rw [hd_eq, List.le_lcpLen_iff]
          have hlen1 := hi₁_pref.length_le
          have hlen2 := hi₂_pref.length_le
          rw [List.length_drop, length_wTerm] at hlen1 hlen2
          refine ⟨by rw [List.length_drop, length_wTerm]; omega,
            by rw [List.length_drop, length_wTerm]; omega, ?_⟩
          rw [List.take_add_one, List.take_add_one,
            List.getElem?_drop, List.getElem?_drop, heq]
          congr 1
          have hp1 : nodeList[p.1]'p.2 <+: (wTerm w).drop i₁.1 := hps1.1.trans hi₁_pref
          have hp2 : nodeList[p.1]'p.2 <+: (wTerm w).drop i₂.1 := hps2.1.trans hi₂_pref
          rw [← List.prefix_iff_eq_take.mp hp1, ← List.prefix_iff_eq_take.mp hp2]
        have hlcp_in_S : ((wTerm w).drop i₁.1).take d ∈ S := mem_canonicalNodes_lcp w hne_i
        have hlcp_len : (((wTerm w).drop i₁.1).take d).length = d := by
          have := List.lcpLen_le_length_left ((wTerm w).drop i₁.1) ((wTerm w).drop i₂.1)
          rw [← hd_eq] at this
          exact List.length_take_of_le this
        by_cases hd_lt1 : d < (nodeList[c₁.1]'c₁.2).length
        · have hlcp_pref : ((wTerm w).drop i₁.1).take d <+: nodeList[c₁.1]'c₁.2 := by
            rw [List.prefix_iff_eq_take, hlcp_len]
            rw [List.prefix_iff_eq_take] at hi₁_pref
            rw [hi₁_pref, List.take_take, Nat.min_eq_left hd_lt1.le]
          have hle_p := hps1.2.2 _ hlcp_in_S hlcp_pref (by rw [hlcp_len]; exact hd_lt1)
          omega
        · by_cases hd_lt2 : d < (nodeList[c₂.1]'c₂.2).length
          · have hlcp_pref : ((wTerm w).drop i₁.1).take d <+: nodeList[c₂.1]'c₂.2 := by
              have htake_eq := (List.le_lcpLen_iff.mp (le_of_eq hd_eq)).2.2
              rw [List.prefix_iff_eq_take, hlcp_len, htake_eq]
              rw [List.prefix_iff_eq_take] at hi₂_pref
              rw [hi₂_pref, List.take_take, Nat.min_eq_left hd_lt2.le]
            have hle_p := hps2.2.2 _ hlcp_in_S hlcp_pref (by rw [hlcp_len]; exact hd_lt2)
            omega
          · have htake_eq := (List.le_lcpLen_iff.mp (le_of_eq hd_eq)).2.2
            have hc1_eq : nodeList[c₁.1]'c₁.2 =
                ((wTerm w).drop i₁.1).take (nodeList[c₁.1]'c₁.2).length :=
              List.prefix_iff_eq_take.mp hi₁_pref
            have hc2_eq : nodeList[c₂.1]'c₂.2 =
                ((wTerm w).drop i₂.1).take (nodeList[c₂.1]'c₂.2).length :=
              List.prefix_iff_eq_take.mp hi₂_pref
            have hne_str : nodeList[c₁.1]'c₁.2 ≠ nodeList[c₂.1]'c₂.2 := fun h =>
              hne (Fin.ext (hnd.getElem_inj_iff.mp h))
            rcases lt_trichotomy (nodeList[c₁.1]'c₁.2).length (nodeList[c₂.1]'c₂.2).length with
                hlt | heql | hgt
            · have hpref12 : nodeList[c₁.1]'c₁.2 <+: nodeList[c₂.1]'c₂.2 := by
                rw [List.prefix_iff_eq_take]
                conv_rhs => rw [hc2_eq]
                rw [List.take_take, Nat.min_eq_left hlt.le]
                conv_lhs => rw [hc1_eq]
                have h1 := congrArg (List.take (nodeList[c₁.1]'c₁.2).length) htake_eq
                rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at h1
                exact h1
              have := hps2.2.2 _ ((hmem_list _).mp (List.getElem_mem c₁.2)) hpref12 hlt
              omega
            · apply hne_str
              conv_lhs => rw [hc1_eq]
              conv_rhs => rw [hc2_eq]
              rw [heql]
              have h1 := congrArg (List.take (nodeList[c₂.1]'c₂.2).length) htake_eq
              rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at h1
              exact h1
            · have hpref21 : nodeList[c₂.1]'c₂.2 <+: nodeList[c₁.1]'c₁.2 := by
                rw [List.prefix_iff_eq_take]
                conv_rhs => rw [hc1_eq]
                rw [List.take_take, Nat.min_eq_left hgt.le]
                conv_lhs => rw [hc2_eq]
                have h1 := congrArg (List.take (nodeList[c₂.1]'c₂.2).length) htake_eq
                rw [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at h1
                exact h1.symm
              have := hps1.2.2 _ ((hmem_list _).mp (List.getElem_mem c₂.2)) hpref21 hgt
              omega
      exists_descendant_leaf := fun v hv0 => by
        obtain ⟨i, hi⟩ := hex_rep v hv0
        exact ⟨i, (hanc_iff v (leafFn i)).mpr (by rwa [hleaf_str i])⟩ }

end SuffixTree

/-! ### `NN(w, 1)` characterization via upstream `CslibFrontier` suffix & LCP arrays -/

private theorem list_getD_eq_getElem {β : Type*} (l : List β) (r : ℕ) (d : β)
    (hr : r < l.length) : l.getD r d = l[r]'hr := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]

private theorem list_sum_eq_sum_range (l : List ℕ) :
    l.sum = ∑ r ∈ Finset.range l.length, l.getD r 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, Nat.add_comm]
    congr 1

/-- For any string `u` over `[LinearOrder α]`, the number of distinct non-empty substrings of `u`
equals `|u| * (|u| + 1) / 2 - (lcpArray u (suffixArray u)).sum` (directly reusing `CslibFrontier`'s
`suffixArray` and `lcpArray`). -/
theorem card_nonemptySubstr_eq_sub_sum_lcpArray {α : Type*} [LinearOrder α] (u : List α) :
    (nonemptySubstr u).card + (lcpArray u (suffixArray u)).sum = u.length * (u.length + 1) / 2 := by
  set sa := suffixArray u
  have hsa : IsSuffixArray u sa := isSuffixArray_suffixArray u
  set lcp := lcpArray u sa
  have hsa_len : sa.length = u.length := hsa.length_eq
  have hlcp_len : lcp.length = u.length := by rw [length_lcpArray, hsa_len]
  have hlcp_len' : (lcpArray u sa).length = u.length := hlcp_len
  let prefOfRank : ℕ → Finset (List α) := fun r =>
    if hr : r < sa.length then
      (Finset.Icc (lcp.getD r 0 + 1) (u.length - sa[r]'hr)).image
        fun ℓ => (u.drop (sa[r]'hr)).take ℓ
    else ∅
  have hpart : nonemptySubstr u = (Finset.range u.length).biUnion prefOfRank := by
    ext s
    rw [mem_nonemptySubstr_iff_infix, Finset.mem_biUnion]
    constructor
    · rintro ⟨hs_ne, ⟨a, b, hab⟩⟩
      have hsl : 1 ≤ s.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hs_ne).ne'
      have ha_lt : a.length < u.length := by
        have := congrArg List.length hab; rw [List.length_append, List.length_append] at this; omega
      have hspref : s <+: u.drop a.length := by
        rw [← hab, List.append_assoc, List.drop_left' rfl]; exact List.prefix_append _ _
      obtain ⟨r₀, hr₀, hsa_r₀⟩ := hsa.exists_getElem_eq ha_lt
      have hex_r : ∃ r, ∃ hr : r < sa.length, s <+: u.drop (sa[r]'hr) :=
        ⟨r₀, hr₀, hsa_r₀.symm ▸ hspref⟩
      classical
      set r := Nat.find hex_r
      obtain ⟨hr, hs_r⟩ := Nat.find_spec hex_r
      have hr' : r < sa.length := hr
      refine ⟨r, mem_range.mpr (by omega), ?_⟩
      dsimp only [prefOfRank]
      simp only [hr', ↓reduceDIte, mem_image, mem_Icc]
      have hlen_le : s.length ≤ u.length - sa[r]'hr := by
        have := hs_r.length_le; rwa [List.length_drop] at this
      have hlcp_lt : lcp.getD r 0 < s.length := by
        by_cases hr0 : r = 0
        · rw [hr0, list_getD_eq_getElem _ _ _ (by omega), getElem_lcpArray_zero u sa (by omega)]
          omega
        · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
          rw [list_getD_eq_getElem _ _ _ (by omega), getElem_lcpArray_of_pos u sa (by omega) hr_pos]
          by_contra hle
          have hle' :
              s.length ≤ List.lcpLen (u.drop (sa[r - 1]'(by omega))) (u.drop (sa[r]'hr)) := by
            omega
          have htake := (List.le_lcpLen_iff.mp hle').2.2
          have hs_prev : s <+: u.drop (sa[r - 1]'(by omega)) := by
            rw [List.prefix_iff_eq_take] at hs_r ⊢
            exact hs_r.trans htake.symm
          exact Nat.find_min hex_r (by omega : r - 1 < r) ⟨by omega, hs_prev⟩
      exact ⟨s.length, ⟨by omega, hlen_le⟩, (List.prefix_iff_eq_take.mp hs_r).symm⟩
    · rintro ⟨r, hr_mem, hs_mem⟩
      rw [mem_range] at hr_mem
      have hr : r < sa.length := by omega
      dsimp only [prefOfRank] at hs_mem
      simp only [hr, ↓reduceDIte, mem_image, mem_Icc] at hs_mem
      rcases hs_mem with ⟨ℓ, ⟨hℓ1, hℓ2⟩, rfl⟩
      refine ⟨?_, (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
      intro hnil
      have := congrArg List.length hnil
      rw [List.length_take, List.length_drop, List.length_nil] at this
      omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range u.length)) prefOfRank := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [mem_coe, mem_range] at hr₁ hr₂
    dsimp only [Function.onFun]
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact (this hr₂ hr₁ hne.symm (by omega)).symm
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    dsimp only [prefOfRank] at hs₁ hs₂
    simp only [show r₁ < sa.length by omega, show r₂ < sa.length by omega, ↓reduceDIte,
      mem_image, mem_Icc] at hs₁ hs₂
    rcases hs₁ with ⟨ℓ₁, ⟨h1a, h1b⟩, rfl⟩
    rcases hs₂ with ⟨ℓ₂, ⟨h2a, h2b⟩, hs_eq⟩
    have hlen_eq : ℓ₁ = ℓ₂ := by
      have := congrArg List.length hs_eq
      rw [List.length_take, List.length_take, List.length_drop, List.length_drop] at this
      omega
    subst hlen_eq
    have hle_lcp12 :
        ℓ₁ ≤ List.lcpLen (u.drop (sa[r₁]'(by omega))) (u.drop (sa[r₂]'(by omega))) := by
      rw [List.le_lcpLen_iff]
      exact ⟨by rw [List.length_drop]; exact h1b, by rw [List.length_drop]; exact h2b, hs_eq.symm⟩
    have hmono : List.lcpLen (u.drop (sa[r₁]'(by omega))) (u.drop (sa[r₂]'(by omega))) ≤
        List.lcpLen (u.drop (sa[r₂ - 1]'(by omega))) (u.drop (sa[r₂]'(by omega))) := by
      have hle1 : u.drop (sa[r₁]'(by omega)) ≤ u.drop (sa[r₂ - 1]'(by omega)) := by
        rcases (Nat.le_sub_one_of_lt hlt).lt_or_eq with hlt' | heq'
        · exact (hsa.drop_lt_drop hlt' (by omega)).le
        · have hsa_eq : sa[r₁]'(by omega) = sa[r₂ - 1]'(by omega) := by congr 1
          rw [hsa_eq]
      exact List.lcpLen_le_lcpLen_of_le_of_le_right hle1 (hsa.drop_lt_drop (by omega) (by omega)).le
    rw [list_getD_eq_getElem _ _ _ (by omega),
      getElem_lcpArray_of_pos u sa (by omega) (by omega)] at h2a
    omega
  have hcard_each : ∀ r, (hr_mem : r ∈ Finset.range u.length) →
      (prefOfRank r).card + lcp.getD r 0 =
        u.length - sa[r]'(by rw [mem_range] at hr_mem; omega) := by
    intro r hr_mem
    have hr : r < sa.length := by rw [mem_range] at hr_mem; omega
    dsimp only [prefOfRank]
    simp only [hr, ↓reduceDIte]
    rw [Finset.card_image_of_injOn]
    · rw [Nat.card_Icc]
      have hlcp_le : lcp.getD r 0 ≤ u.length - sa[r]'hr := by
        by_cases hr0 : r = 0
        · subst hr0
          rw [list_getD_eq_getElem _ _ _ (by omega), getElem_lcpArray_zero u sa (by omega)]
          exact Nat.zero_le _
        · rw [list_getD_eq_getElem _ _ _ (by omega),
            getElem_lcpArray_of_pos u sa (by omega) (Nat.pos_of_ne_zero hr0)]
          have := List.lcpLen_le_length_right (u.drop (sa[r - 1]'(by omega))) (u.drop (sa[r]'hr))
          rwa [List.length_drop] at this
      omega
    · intro ℓ₁ h1 ℓ₂ h2 heq
      rw [mem_coe, mem_Icc] at h1 h2
      have := congrArg List.length heq
      rw [List.length_take, List.length_take, List.length_drop] at this
      omega
  rw [hpart, Finset.card_biUnion hdisj]
  have hlcp_sum : lcp.sum = ∑ r ∈ Finset.range u.length, lcp.getD r 0 := by
    rw [list_sum_eq_sum_range, hlcp_len]
  rw [hlcp_sum, ← Finset.sum_add_distrib]
  have hsum_suf : ∑ r ∈ Finset.range u.length, ((prefOfRank r).card + lcp.getD r 0) =
      ∑ r ∈ Finset.range u.length, (u.length - sa.getD r 0) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hcard_each r hr, list_getD_eq_getElem _ _ _ (by rw [mem_range] at hr; omega)]
  rw [hsum_suf]
  have hperm_sum : (∑ r ∈ Finset.range u.length, (u.length - sa.getD r 0)) =
      ∑ i ∈ Finset.range u.length, (u.length - i) := by
    have h1 : (sa.map fun i => u.length - i).sum =
        ∑ r ∈ Finset.range u.length, (u.length - sa.getD r 0) := by
      rw [list_sum_eq_sum_range, List.length_map, hsa_len]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < sa.length := by rw [mem_range] at hr; omega
      rw [list_getD_eq_getElem _ _ _ (by rw [List.length_map]; exact hr'),
        List.getElem_map, list_getD_eq_getElem _ _ _ hr']
    have h2 : ((List.range u.length).map fun i => u.length - i).sum =
        ∑ i ∈ Finset.range u.length, (u.length - i) := by
      rw [list_sum_eq_sum_range, List.length_map, List.length_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < u.length := mem_range.mp hi
      rw [list_getD_eq_getElem _ _ _ (by rw [List.length_map, List.length_range]; exact hi'),
        List.getElem_map, List.getElem_range]
    rw [← h1, ← h2]
    exact (hsa.perm.map fun i => u.length - i).sum_eq
  rw [hperm_sum]
  induction u.length with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range m, (m + 1 - (k + 1)) = ∑ k ∈ Finset.range m, (m - k) := by
      refine Finset.sum_congr rfl fun k _ => by omega
    rw [hshift, ih, Nat.sub_zero]
    have heven : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨q * (q + q + 1), by ring⟩
      · exact ⟨(2 * q + 1) * (q + 1), by ring⟩
    rcases heven with ⟨q, hq⟩
    have h2 : (m + 1) * (m + 1 + 1) = 2 * (q + m + 1) := by
      have : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
    rw [hq, h2, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
      Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    omega

/-- Exact `NN(w, 1)` formula in terms of the upstream `CslibFrontier` suffix array and LCP array
of `w[2..n]` (`main.tex:945`). -/
theorem nonCrossingCount_one_eq_sub_sum_lcpArray {α : Type*} [LinearOrder α] {w : List α}
    (hw : 1 ≤ w.length) :
    nonCrossingCount w 1 =
      (w.length - 1) * w.length / 2 - (lcpArray (w.drop 1) (suffixArray (w.drop 1))).sum := by
  rw [nonCrossingCount_eq_card, nonCrossingSet_eq_union w le_rfl hw]
  have hp0 : nonemptySubstr (slice w 1 0) = ∅ := by
    rw [slice_of_gt w Nat.zero_lt_one, nonemptySubstr_nil]
  rw [Nat.sub_self, hp0, empty_union, slice_length_eq_drop w (by omega),
    show 1 + 1 - 1 = 1 by rfl]
  have h := card_nonemptySubstr_eq_sub_sum_lcpArray (w.drop 1)
  rw [List.length_drop, show w.length - 1 + 1 = w.length by omega] at h
  omega

end Papers.arxiv_2506_22728
