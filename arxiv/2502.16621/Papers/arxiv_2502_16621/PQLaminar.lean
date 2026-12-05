module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.PQEquiv

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# PQ-Tree and Laminar-Tree Representation Equivalences

This module completes the representation equivalences between `PQTree` and `LaminarTree`:

* `pqToTwoLaminar_represents_iff` (`main.tex:441-447`): a well-formed non-null `PQTree T`
  represents `l` iff `l` is a permutation of `T.leavesList` satisfying all constraints of both
  `(pqToTwoLaminar T).1` and `(pqToTwoLaminar T).2`.
* `laminarToPQ` and `laminarToPQ_represents_iff` (`main.tex:468-471`): linear-size translation of
  any well-formed `LaminarTree` into an equivalent well-formed P-node-only `PQTree`.
* `represents_pNode_map_leaf_iff`: a single P-node over leaves `l` represents every permutation
  of `l`.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Auxiliary `List.Forall₂` and Decomposition Lemmas -/

/-- Elementwise access for `List.Forall₂`. -/
private theorem forall₂_getElem {α β : Type*} {r : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ r l₁ l₂) (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length) :
    r (l₁[i]'h1) (l₂[i]'h2) := by
  induction h generalizing i with
  | nil => simp at h1
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- Decomposing `ls.flatten` around a single element `ls[r]`. -/
private theorem flatten_decomp_at {α : Type*} (ls : List (List α)) (r : ℕ) (hr : r < ls.length) :
    ls.flatten = (ls.take r).flatten ++ ls[r]'hr ++ (ls.drop (r + 1)).flatten := by
  have h1 : ls = ls.take r ++ [ls[r]'hr] ++ ls.drop (r + 1) := by
    rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ,
      List.take_append_drop]
  conv_lhs => rw [h1]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- Decomposing `ls.flatten` around an adjacent pair `ls[r] ++ ls[r+1]`. -/
private theorem flatten_decomp_pair {α : Type*} (ls : List (List α)) (r : ℕ)
    (hr : r + 1 < ls.length) :
    ls.flatten = (ls.take r).flatten ++ (ls[r]'(by omega) ++ ls[r + 1]'hr) ++
      (ls.drop (r + 2)).flatten := by
  have h1 : ls = ls.take r ++ [ls[r]'(by omega), ls[r + 1]'hr] ++ ls.drop (r + 2) := by
    rw [List.append_assoc, List.cons_append, List.singleton_append, List.cons_getElem_drop_succ,
      List.cons_getElem_drop_succ, List.take_append_drop]
  conv_lhs => rw [h1]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]

/-- In a `Nodup` list `a ++ b ++ c`, elements of `b` do not occur in `a` or `c`. -/
private theorem nodup_decomp_disj {α : Type*} {a b c : List α} (hnd : (a ++ b ++ c).Nodup) :
    (∀ x ∈ a, x ∉ b) ∧ (∀ x ∈ c, x ∉ b) := by
  rw [List.nodup_append] at hnd
  rcases hnd with ⟨hab, _, hdisj_c⟩
  rw [List.nodup_append] at hab
  refine ⟨fun x hxa hxb ↦ hab.2.2 x hxa x hxb rfl,
    fun x hxc hxb ↦ hdisj_c x (List.mem_append_right a hxb) x hxc rfl⟩

/-! ### Main PQ-to-Two-Laminar Representation Equivalence (`main.tex:441-447`) -/

/-- **Main PQ-to-Two-Laminar equivalence (`main.tex:441-447`)**: For any well-formed non-null
`PQTree T`, `T.Represents l` if and only if `l` is a permutation of `T.leavesList` satisfying all
consecutivity constraints of both laminar trees `(pqToTwoLaminar T).1` and
`(pqToTwoLaminar T).2`. -/
theorem pqToTwoLaminar_represents_iff {α : Type*} [DecidableEq α]
    (T : PQTree α) (hwf : T.WellFormed) (hnn : T ≠ .null) (l : List α) :
    T.Represents l ↔
      l.Perm T.leavesList ∧
      (∀ A ∈ (pqToTwoLaminar T).1.constraintSets, IsConsecutiveList l A) ∧
      (∀ A ∈ (pqToTwoLaminar T).2.constraintSets, IsConsecutiveList l A) := by
  match T with
  | .null => exact False.elim (hnn rfl)
  | .empty =>
    simp only [pqToTwoLaminar_empty, PQTree.leavesList_empty, LaminarTree.constraintSets_empty,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, List.perm_nil]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .empty
  | .leaf x =>
    simp only [pqToTwoLaminar_leaf, PQTree.leavesList_leaf, LaminarTree.constraintSets_leaf,
      Finset.mem_singleton, forall_eq, List.perm_singleton]
    constructor
    · intro h; cases h
      refine ⟨rfl, isConsecutiveList_of_subset [x] {x} (by simp),
        isConsecutiveList_of_subset [x] {x} (by simp)⟩
    · rintro ⟨rfl, _, _⟩; exact .leaf x
  | .pNode cs =>
    rw [PQTree.wellFormed_iff] at hwf
    have hsub : (PQTree.pNode cs).IsNonNullSubtree := by
      rcases hwf.2 with h | h | h
      · exact False.elim (by cases h)
      · exact False.elim (by cases h)
      · exact h
    rw [PQTree.isNonNullSubtree_pNode] at hsub
    have hnd_all : (cs.flatMap PQTree.leavesList).Nodup := by
      simpa only [PQTree.leavesList_pNode] using hwf.1
    have hchild_wf : ∀ c ∈ cs, c.WellFormed ∧ c ≠ .null := by
      intro c hc
      have hnd_c : c.leavesList.Nodup := (List.nodup_flatMap.mp hnd_all).1 c hc
      have hnn_c : c.IsNonNullSubtree := hsub.2 c hc
      have hne_null : c ≠ .null := fun h ↦ PQTree.not_isNonNullSubtree_null (h ▸ hnn_c)
      exact ⟨(PQTree.wellFormed_iff c).mpr ⟨hnd_c, Or.inr (Or.inr hnn_c)⟩, hne_null⟩
    rw [pqToTwoLaminar_pNode]
    constructor
    · intro hrep
      have hperm := hrep.perm_leavesList
      have hnd_l : l.Nodup := hperm.nodup_iff.mpr hwf.1
      cases hrep with
      | @pNode _ cs' ls hperm_cs hfor =>
        refine ⟨hperm, ?_, ?_⟩
        · intro A hA
          rw [LaminarTree.mem_constraintSets_node] at hA
          rcases hA with rfl | ⟨t, ht, hAt⟩
          · refine isConsecutiveList_of_subset _ _ fun x hx ↦ ?_
            rw [LaminarTree.mem_leaves, LaminarTree.leavesList_node, List.flatMap_map]
            have hx' : x ∈ (PQTree.pNode cs).leavesList := hperm.subset hx
            rw [PQTree.leavesList_pNode, List.mem_flatMap] at hx'
            obtain ⟨c, hc, hxc⟩ := hx'
            rw [List.mem_flatMap]
            exact ⟨c, hc, by rw [(leavesList_pqToTwoLaminar c).1]; exact hxc⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
            have hc' : c ∈ cs' := hperm_cs.symm.subset hc
            obtain ⟨r, hr, hget_c⟩ := List.getElem_of_mem hc'
            have hr_ls : r < ls.length := by rw [← hfor.length_eq]; exact hr
            have hrep_r : c.Represents (ls[r]'hr_ls) := by
              have := forall₂_getElem hfor r hr hr_ls
              rwa [hget_c] at this
            have hih := (pqToTwoLaminar_represents_iff c (hchild_wf c hc).1 (hchild_wf c hc).2
              (ls[r]'hr_ls)).mp hrep_r
            have hdecomp := flatten_decomp_at ls r hr_ls
            rw [hdecomp] at hnd_l ⊢
            have hdj := nodup_decomp_disj hnd_l
            have hA_sub : ∀ x ∈ A, x ∈ ls[r]'hr_ls := by
              intro x hxA
              have hx_c := LaminarTree.subset_leaves_of_mem_constraintSets _ A hAt hxA
              rw [LaminarTree.mem_leaves, (leavesList_pqToTwoLaminar c).1] at hx_c
              exact hih.1.symm.subset hx_c
            exact isConsecutiveList_of_decomp _ _ _ A (hih.2.1 A hAt)
              (fun x hx hxA ↦ hdj.1 x hx (hA_sub x hxA))
              (fun x hx hxA ↦ hdj.2 x hx (hA_sub x hxA))
        · intro A hA
          rw [LaminarTree.mem_constraintSets_node] at hA
          rcases hA with rfl | ⟨t, ht, hAt⟩
          · refine isConsecutiveList_of_subset _ _ fun x hx ↦ ?_
            rw [LaminarTree.mem_leaves, LaminarTree.leavesList_node, List.flatMap_map]
            have hx' : x ∈ (PQTree.pNode cs).leavesList := hperm.subset hx
            rw [PQTree.leavesList_pNode, List.mem_flatMap] at hx'
            obtain ⟨c, hc, hxc⟩ := hx'
            rw [List.mem_flatMap]
            exact ⟨c, hc, by rw [(leavesList_pqToTwoLaminar c).2]; exact hxc⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
            have hc' : c ∈ cs' := hperm_cs.symm.subset hc
            obtain ⟨r, hr, hget_c⟩ := List.getElem_of_mem hc'
            have hr_ls : r < ls.length := by rw [← hfor.length_eq]; exact hr
            have hrep_r : c.Represents (ls[r]'hr_ls) := by
              have := forall₂_getElem hfor r hr hr_ls
              rwa [hget_c] at this
            have hih := (pqToTwoLaminar_represents_iff c (hchild_wf c hc).1 (hchild_wf c hc).2
              (ls[r]'hr_ls)).mp hrep_r
            have hdecomp := flatten_decomp_at ls r hr_ls
            rw [hdecomp] at hnd_l ⊢
            have hdj := nodup_decomp_disj hnd_l
            have hA_sub : ∀ x ∈ A, x ∈ ls[r]'hr_ls := by
              intro x hxA
              have hx_c := LaminarTree.subset_leaves_of_mem_constraintSets _ A hAt hxA
              rw [LaminarTree.mem_leaves, (leavesList_pqToTwoLaminar c).2] at hx_c
              exact hih.1.symm.subset hx_c
            exact isConsecutiveList_of_decomp _ _ _ A (hih.2.2 A hAt)
              (fun x hx hxA ↦ hdj.1 x hx (hA_sub x hxA))
              (fun x hx hxA ↦ hdj.2 x hx (hA_sub x hxA))
    · rintro ⟨hperm, hcons1, hcons2⟩
      let Bs : List (Finset α) := cs.map PQTree.leaves
      have hBs_len : Bs.length = cs.length := List.length_map _
      have hBs_get : ∀ (i : Fin Bs.length),
          Bs[i.val]'i.isLt = (cs[i.val]'(by omega)).leaves := fun i ↦ by
        simp only [Bs, List.getElem_map]
      have hBs_ne : ∀ (i : Fin Bs.length), (Bs[i.val]'i.isLt).Nonempty := by
        intro i
        rw [hBs_get i]
        have hc := List.getElem_mem (show i.val < cs.length by omega)
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
          (PQTree.leavesList_ne_nil_of_isNonNullSubtree _ (hsub.2 _ hc))
        exact ⟨x, (PQTree.mem_leaves _ x).mpr hx⟩
      have hBs_cov : ∀ x, x ∈ l ↔ ∃ i : Fin Bs.length, x ∈ Bs[i.val]'i.isLt := by
        intro x
        rw [hperm.mem_iff, PQTree.leavesList_pNode, List.mem_flatMap]
        constructor
        · rintro ⟨c, hc, hxc⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          exact ⟨⟨i, by omega⟩,
            by rw [hBs_get ⟨i, by omega⟩]; exact (PQTree.mem_leaves _ x).mpr hxc⟩
        · rintro ⟨i, hxi⟩
          rw [hBs_get i, PQTree.mem_leaves] at hxi
          exact ⟨cs[i.val]'(by omega), List.getElem_mem _, hxi⟩
      have hBs_disj : ∀ (i j : Fin Bs.length), i ≠ j →
          Disjoint (Bs[i.val]'i.isLt) (Bs[j.val]'j.isLt) := by
        intro i j hij
        rw [hBs_get i, hBs_get j, Finset.disjoint_left]
        intro x hxi hxj
        rw [PQTree.mem_leaves] at hxi hxj
        have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hnd_all).2
        have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact hpw i.val j.val (by omega) (by omega) hlt hxi hxj
        · exact hpw j.val i.val (by omega) (by omega) hgt hxj hxi
      have hBs_cons : ∀ (i : Fin Bs.length), IsConsecutiveList l (Bs[i.val]'i.isLt) := by
        intro i
        rw [hBs_get i]
        have hc := List.getElem_mem (show i.val < cs.length by omega)
        have hmem : (cs[i.val]'(by omega)).leaves ∈
            (LaminarTree.node (cs.map fun c ↦ (pqToTwoLaminar c).1)).constraintSets := by
          rw [LaminarTree.mem_constraintSets_node]
          exact Or.inr ⟨(pqToTwoLaminar (cs[i.val]'(by omega))).1,
            List.mem_map.mpr ⟨_, hc, rfl⟩,
            leaves_mem_pqToTwoLaminar_constraintSets _ (hsub.2 _ hc)⟩
        exact hcons1 _ hmem
      obtain ⟨idxs, hidxs_perm, hl_flat, _⟩ :=
        split_list_of_consecutive_blocks l Bs hBs_ne hBs_cov hBs_disj hBs_cons
      let cs' : List (PQTree α) := idxs.map fun i ↦ cs[i.val]'(by omega)
      let ls : List (List α) := idxs.map fun i ↦ l.filter fun x ↦ decide (x ∈ Bs[i.val]'i.isLt)
      have hcs'_perm : cs'.Perm cs := by
        have hfr : ((List.finRange Bs.length).map fun i ↦ cs[i.val]'(by omega)) = cs := by
          refine List.ext_getElem (by simp [hBs_len]) fun k hk1 hk2 ↦ ?_
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
        rw [← hfr]
        exact hidxs_perm.map _
      have hfor : List.Forall₂ PQTree.Represents cs' ls := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro i _
        have hc := List.getElem_mem (show i.val < cs.length by omega)
        rw [pqToTwoLaminar_represents_iff _ (hchild_wf _ hc).1 (hchild_wf _ hc).2]
        have hnd_filt : (l.filter fun x ↦ decide (x ∈ Bs[i.val]'i.isLt)).Nodup :=
          (hperm.nodup_iff.mpr hwf.1).filter _
        have hnd_c : (cs[i.val]'(by omega)).leavesList.Nodup :=
          ((PQTree.wellFormed_iff _).mp (hchild_wf _ hc).1).1
        refine ⟨?_, ?_, ?_⟩
        · refine (List.perm_ext_iff_of_nodup hnd_filt hnd_c).mpr fun x ↦ ?_
          rw [List.mem_filter, decide_eq_true_eq, hBs_get i, PQTree.mem_leaves]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hperm.symm.subset (by
            rw [PQTree.leavesList_pNode, List.mem_flatMap]; exact ⟨_, hc, h⟩), h⟩⟩
        · intro A hA
          have hA_in : A ∈
              (LaminarTree.node (cs.map fun c ↦ (pqToTwoLaminar c).1)).constraintSets := by
            rw [LaminarTree.mem_constraintSets_node]
            exact Or.inr ⟨_, List.mem_map.mpr ⟨_, hc, rfl⟩, hA⟩
          exact isConsecutiveList_filter_of_sub l (Bs[i.val]'i.isLt) A (hcons1 A hA_in)
        · intro A hA
          have hA_in : A ∈
              (LaminarTree.node (cs.map fun c ↦ (pqToTwoLaminar c).2)).constraintSets := by
            rw [LaminarTree.mem_constraintSets_node]
            exact Or.inr ⟨_, List.mem_map.mpr ⟨_, hc, rfl⟩, hA⟩
          exact isConsecutiveList_filter_of_sub l (Bs[i.val]'i.isLt) A (hcons2 A hA_in)
      rw [hl_flat]
      exact PQTree.Represents.pNode hcs'_perm hfor
  | .qNode cs =>
    rw [PQTree.wellFormed_iff] at hwf
    have hsub : (PQTree.qNode cs).IsNonNullSubtree := by
      rcases hwf.2 with h | h | h
      · exact False.elim (by cases h)
      · exact False.elim (by cases h)
      · exact h
    rw [PQTree.isNonNullSubtree_qNode] at hsub
    have hnd_all : (cs.flatMap PQTree.leavesList).Nodup := by
      simpa only [PQTree.leavesList_qNode] using hwf.1
    have hchild_wf : ∀ c ∈ cs, c.WellFormed ∧ c ≠ .null := by
      intro c hc
      have hnd_c : c.leavesList.Nodup := (List.nodup_flatMap.mp hnd_all).1 c hc
      have hnn_c : c.IsNonNullSubtree := hsub.2 c hc
      have hne_null : c ≠ .null := fun h ↦ PQTree.not_isNonNullSubtree_null (h ▸ hnn_c)
      exact ⟨(PQTree.wellFormed_iff c).mpr ⟨hnd_c, Or.inr (Or.inr hnn_c)⟩, hne_null⟩
    rw [pqToTwoLaminar_qNode]
    constructor
    · intro hrep
      have hperm := hrep.perm_leavesList
      have hnd_l : l.Nodup := hperm.nodup_iff.mpr hwf.1
      cases hrep with
      | @qNode _ cs' ls hdir hfor =>
        have hperm_cs : cs'.Perm cs := by
          rcases hdir with rfl | rfl
          · exact List.Perm.refl _
          · exact List.reverse_perm cs
        have hpair_cons : ∀ (j : ℕ) (hj : j + 1 < cs.length),
            IsConsecutiveList ls.flatten
              ((cs[j]'(by omega)).leaves ∪ (cs[j + 1]'hj).leaves) := by
          intro j hj
          rcases hdir with hdir_eq | hdir_eq
          · have hfor' : List.Forall₂ PQTree.Represents cs ls := hdir_eq ▸ hfor
            have hr : j + 1 < ls.length := by rw [← hfor'.length_eq]; exact hj
            have hdecomp := flatten_decomp_pair ls j hr
            rw [hdecomp] at hnd_l ⊢
            have hdj := nodup_decomp_disj hnd_l
            have hr0 := forall₂_getElem hfor' j (by omega) (by omega)
            have hr1 := forall₂_getElem hfor' (j + 1) hj hr
            have hmem_mid : ∀ x, x ∈ ls[j]'(by omega) ++ ls[j + 1]'hr ↔
                x ∈ (cs[j]'(by omega)).leaves ∪ (cs[j + 1]'hj).leaves := by
              intro x
              simp only [List.mem_append, Finset.mem_union, PQTree.mem_leaves,
                hr0.perm_leavesList.mem_iff, hr1.perm_leavesList.mem_iff]
            exact isConsecutiveList_of_decomp _ _ _ _
              (isConsecutiveList_of_subset _ _ fun x hx ↦ (hmem_mid x).mp hx)
              (fun x hx hxA ↦ hdj.1 x hx ((hmem_mid x).mpr hxA))
              (fun x hx hxA ↦ hdj.2 x hx ((hmem_mid x).mpr hxA))
          · have hfor' : List.Forall₂ PQTree.Represents cs.reverse ls := hdir_eq ▸ hfor
            let r := cs.length - 2 - j
            have hr_cs : r + 1 < cs.reverse.length := by rw [List.length_reverse]; omega
            have hr : r + 1 < ls.length := by rw [← hfor'.length_eq]; exact hr_cs
            have hdecomp := flatten_decomp_pair ls r hr
            rw [hdecomp] at hnd_l ⊢
            have hdj := nodup_decomp_disj hnd_l
            have hrev0 : cs.reverse[r]'(by omega) = cs[j + 1]'hj := by
              rw [List.getElem_reverse]; congr 1; omega
            have hrev1 : cs.reverse[r + 1]'hr_cs = cs[j]'(by omega) := by
              rw [List.getElem_reverse]; congr 1; omega
            have hr0 := forall₂_getElem hfor' r (by omega) (by omega)
            have hr1 := forall₂_getElem hfor' (r + 1) hr_cs hr
            rw [hrev0] at hr0; rw [hrev1] at hr1
            have hmem_mid : ∀ x, x ∈ ls[r]'(by omega) ++ ls[r + 1]'hr ↔
                x ∈ (cs[j]'(by omega)).leaves ∪ (cs[j + 1]'hj).leaves := by
              intro x
              simp only [List.mem_append, Finset.mem_union, PQTree.mem_leaves,
                hr0.perm_leavesList.mem_iff, hr1.perm_leavesList.mem_iff, or_comm]
            exact isConsecutiveList_of_decomp _ _ _ _
              (isConsecutiveList_of_subset _ _ fun x hx ↦ (hmem_mid x).mp hx)
              (fun x hx hxA ↦ hdj.1 x hx ((hmem_mid x).mpr hxA))
              (fun x hx hxA ↦ hdj.2 x hx ((hmem_mid x).mpr hxA))
        have hsub_cons : ∀ (c : PQTree α) (hc : c ∈ cs) (A : Finset α),
            (A ∈ (pqToTwoLaminar c).1.constraintSets ∨ A ∈ (pqToTwoLaminar c).2.constraintSets) →
            IsConsecutiveList ls.flatten A := by
          intro c hc A hA
          have hc' : c ∈ cs' := hperm_cs.symm.subset hc
          obtain ⟨r, hr, hget_c⟩ := List.getElem_of_mem hc'
          have hr_ls : r < ls.length := by rw [← hfor.length_eq]; exact hr
          have hrep_r : c.Represents (ls[r]'hr_ls) := by
            have := forall₂_getElem hfor r hr hr_ls
            rwa [hget_c] at this
          have hih := (pqToTwoLaminar_represents_iff c (hchild_wf c hc).1 (hchild_wf c hc).2
            (ls[r]'hr_ls)).mp hrep_r
          have hdecomp := flatten_decomp_at ls r hr_ls
          rw [hdecomp] at hnd_l ⊢
          have hdj := nodup_decomp_disj hnd_l
          have hA_sub : ∀ x ∈ A, x ∈ ls[r]'hr_ls := by
            intro x hxA
            rcases hA with hA1 | hA2
            · have hx_c := LaminarTree.subset_leaves_of_mem_constraintSets _ A hA1 hxA
              rw [LaminarTree.mem_leaves, (leavesList_pqToTwoLaminar c).1] at hx_c
              exact hih.1.symm.subset hx_c
            · have hx_c := LaminarTree.subset_leaves_of_mem_constraintSets _ A hA2 hxA
              rw [LaminarTree.mem_leaves, (leavesList_pqToTwoLaminar c).2] at hx_c
              exact hih.1.symm.subset hx_c
          have hmid : IsConsecutiveList (ls[r]'hr_ls) A := by
            rcases hA with hA1 | hA2
            · exact hih.2.1 A hA1
            · exact hih.2.2 A hA2
          exact isConsecutiveList_of_decomp _ _ _ A hmid
            (fun x hx hxA ↦ hdj.1 x hx (hA_sub x hxA))
            (fun x hx hxA ↦ hdj.2 x hx (hA_sub x hxA))
        refine ⟨hperm, ?_, ?_⟩
        · intro A hA
          rw [mem_constraintSets_node_pairEven] at hA
          rcases hA with rfl | ⟨t, ht, hAt⟩ | ⟨j, hj, _, rfl⟩
          · refine isConsecutiveList_of_subset _ _ fun x hx ↦ ?_
            rw [LaminarTree.mem_leaves, LaminarTree.leavesList_node, List.flatMap_map]
            have hx' : x ∈ (PQTree.qNode cs).leavesList := hperm.subset hx
            rw [PQTree.leavesList_qNode, List.mem_flatMap] at hx'
            obtain ⟨c, hc, hxc⟩ := hx'
            rw [List.mem_flatMap]
            exact ⟨c, hc, by rw [(leavesList_pqToTwoLaminar c).1]; exact hxc⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
            exact hsub_cons c hc A (Or.inl hAt)
          · simp only [List.length_map] at hj
            simp only [List.getElem_map, (leaves_pqToTwoLaminar _).1]
            exact hpair_cons j hj
        · intro A hA
          rw [mem_constraintSets_node_pairOdd] at hA
          rcases hA with rfl | ⟨t, ht, hAt⟩ | ⟨j, hj, _, rfl⟩
          · refine isConsecutiveList_of_subset _ _ fun x hx ↦ ?_
            rw [LaminarTree.mem_leaves, LaminarTree.leavesList_node, List.flatMap_map]
            have hx' : x ∈ (PQTree.qNode cs).leavesList := hperm.subset hx
            rw [PQTree.leavesList_qNode, List.mem_flatMap] at hx'
            obtain ⟨c, hc, hxc⟩ := hx'
            rw [List.mem_flatMap]
            exact ⟨c, hc, by rw [(leavesList_pqToTwoLaminar c).2]; exact hxc⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
            exact hsub_cons c hc A (Or.inr hAt)
          · simp only [List.length_map] at hj
            simp only [List.getElem_map, (leaves_pqToTwoLaminar _).2]
            exact hpair_cons j hj
    · rintro ⟨hperm, hcons1, hcons2⟩
      let Bs : List (Finset α) := cs.map PQTree.leaves
      have hBs_len : Bs.length = cs.length := List.length_map _
      have hBs_get : ∀ (i : Fin Bs.length),
          Bs[i.val]'i.isLt = (cs[i.val]'(by omega)).leaves := fun i ↦ by
        simp only [Bs, List.getElem_map]
      have hBs_ne : ∀ (i : Fin Bs.length), (Bs[i.val]'i.isLt).Nonempty := by
        intro i
        rw [hBs_get i]
        have hc := List.getElem_mem (show i.val < cs.length by omega)
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
          (PQTree.leavesList_ne_nil_of_isNonNullSubtree _ (hsub.2 _ hc))
        exact ⟨x, (PQTree.mem_leaves _ x).mpr hx⟩
      have hBs_cov : ∀ x, x ∈ l ↔ ∃ i : Fin Bs.length, x ∈ Bs[i.val]'i.isLt := by
        intro x
        rw [hperm.mem_iff, PQTree.leavesList_qNode, List.mem_flatMap]
        constructor
        · rintro ⟨c, hc, hxc⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          exact ⟨⟨i, by omega⟩,
            by rw [hBs_get ⟨i, by omega⟩]; exact (PQTree.mem_leaves _ x).mpr hxc⟩
        · rintro ⟨i, hxi⟩
          rw [hBs_get i, PQTree.mem_leaves] at hxi
          exact ⟨cs[i.val]'(by omega), List.getElem_mem _, hxi⟩
      have hBs_disj : ∀ (i j : Fin Bs.length), i ≠ j →
          Disjoint (Bs[i.val]'i.isLt) (Bs[j.val]'j.isLt) := by
        intro i j hij
        rw [hBs_get i, hBs_get j, Finset.disjoint_left]
        intro x hxi hxj
        rw [PQTree.mem_leaves] at hxi hxj
        have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hnd_all).2
        have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact hpw i.val j.val (by omega) (by omega) hlt hxi hxj
        · exact hpw j.val i.val (by omega) (by omega) hgt hxj hxi
      have hBs_cons : ∀ (i : Fin Bs.length), IsConsecutiveList l (Bs[i.val]'i.isLt) := by
        intro i
        rw [hBs_get i]
        have hc := List.getElem_mem (show i.val < cs.length by omega)
        have hmem : (cs[i.val]'(by omega)).leaves ∈
            (LaminarTree.node (pairEven (cs.map fun c ↦ (pqToTwoLaminar c).1))).constraintSets := by
          rw [mem_constraintSets_node_pairEven]
          exact Or.inr (Or.inl ⟨(pqToTwoLaminar (cs[i.val]'(by omega))).1,
            List.mem_map.mpr ⟨_, hc, rfl⟩,
            leaves_mem_pqToTwoLaminar_constraintSets _ (hsub.2 _ hc)⟩)
        exact hcons1 _ hmem
      obtain ⟨idxs, hidxs_perm, hl_flat, hidxs_ord⟩ :=
        split_list_of_consecutive_blocks l Bs hBs_ne hBs_cov hBs_disj hBs_cons
      have hidxs_len : idxs.length = Bs.length := by
        rw [hidxs_perm.length_eq, List.length_finRange]
      have hidxs_nd : idxs.Nodup := hidxs_perm.nodup_iff.mpr (List.nodup_finRange _)
      let pos : Fin Bs.length → Fin Bs.length := fun i ↦
        ⟨idxs.idxOf i, by
          have := List.idxOf_lt_length_of_mem (hidxs_perm.mem_iff.mpr (List.mem_finRange i))
          omega⟩
      have hpos_get : ∀ i : Fin Bs.length, idxs[(pos i).val]'(by omega) = i :=
        fun i ↦ List.getElem_idxOf _
      have hpos_inj : Function.Injective pos := by
        intro i j heq
        have hv : (pos i).val = (pos j).val := congrArg Fin.val heq
        rw [← hpos_get i, ← hpos_get j]
        simp only [hv]
      have hpos_adj : ∀ (j : ℕ) (hj : j + 1 < Bs.length),
          (pos ⟨j + 1, hj⟩).val = (pos ⟨j, by omega⟩).val + 1 ∨
          (pos ⟨j, by omega⟩).val = (pos ⟨j + 1, hj⟩).val + 1 := by
        intro j hj
        have hpair_cons : IsConsecutiveList l (Bs[j]'(by omega) ∪ Bs[j + 1]'hj) := by
          by_cases hmod : j % 2 = 0
          · have hmem : Bs[j]'(by omega) ∪ Bs[j + 1]'hj ∈
                (LaminarTree.node (pairEven (cs.map fun c ↦
                  (pqToTwoLaminar c).1))).constraintSets := by
              rw [mem_constraintSets_node_pairEven]
              refine Or.inr (Or.inr ⟨j, by simp only [List.length_map]; omega, hmod, ?_⟩)
              simp only [List.getElem_map, (leaves_pqToTwoLaminar _).1]
              rw [hBs_get ⟨j, by omega⟩, hBs_get ⟨j + 1, hj⟩]
            exact hcons1 _ hmem
          · have hmem : Bs[j]'(by omega) ∪ Bs[j + 1]'hj ∈
                (LaminarTree.node (pairOdd (cs.map fun c ↦
                  (pqToTwoLaminar c).2))).constraintSets := by
              rw [mem_constraintSets_node_pairOdd]
              refine Or.inr (Or.inr ⟨j, by simp only [List.length_map]; omega, by omega, ?_⟩)
              simp only [List.getElem_map, (leaves_pqToTwoLaminar _).2]
              rw [hBs_get ⟨j, by omega⟩, hBs_get ⟨j + 1, hj⟩]
            exact hcons2 _ hmem
        have hne_pos : (pos ⟨j, by omega⟩).val ≠ (pos ⟨j + 1, hj⟩).val := fun h ↦ by
          have := congrArg Fin.val (hpos_inj (Fin.ext h)); dsimp only at this; omega
        by_contra hnot
        let p1 := min (pos ⟨j, by omega⟩).val (pos ⟨j + 1, hj⟩).val
        let p2 := max (pos ⟨j, by omega⟩).val (pos ⟨j + 1, hj⟩).val
        have hgap : p1 + 1 < p2 := by dsimp only [p1, p2]; omega
        have hp2_lt : p2 < idxs.length := by
          have h1 := (pos ⟨j, by omega⟩).isLt
          have h2 := (pos ⟨j + 1, hj⟩).isLt
          dsimp only [p2]; omega
        let mid := idxs[p1 + 1]'(by omega)
        have hmid_ne_j : mid ≠ ⟨j, by omega⟩ := fun h ↦ by
          have hp_mid : (pos mid).val = p1 + 1 := by
            dsimp only [pos, mid]
            exact List.Nodup.idxOf_getElem hidxs_nd (p1 + 1) (by omega)
          rw [h] at hp_mid
          dsimp only [p1, p2] at hp_mid hgap; omega
        have hmid_ne_j1 : mid ≠ ⟨j + 1, hj⟩ := fun h ↦ by
          have hp_mid : (pos mid).val = p1 + 1 := by
            dsimp only [pos, mid]
            exact List.Nodup.idxOf_getElem hidxs_nd (p1 + 1) (by omega)
          rw [h] at hp_mid
          dsimp only [p1, p2] at hp_mid hgap; omega
        obtain ⟨z, hz⟩ := hBs_ne mid
        obtain ⟨kz, hkz, hget_z⟩ := List.getElem_of_mem ((hBs_cov z).mpr ⟨mid, hz⟩)
        obtain ⟨x, hx⟩ := hBs_ne (idxs[p1]'(by omega))
        obtain ⟨kx, hkx, hget_x⟩ := List.getElem_of_mem ((hBs_cov x).mpr ⟨_, hx⟩)
        obtain ⟨y, hy⟩ := hBs_ne (idxs[p2]'hp2_lt)
        obtain ⟨ky, hky, hget_y⟩ := List.getElem_of_mem ((hBs_cov y).mpr ⟨_, hy⟩)
        have hlt1 : kx < kz := hidxs_ord p1 (p1 + 1) (by omega) (by omega) (by omega) kx kz hkx hkz
          (by simpa [hget_x] using hx) (by simpa [hget_z] using hz)
        have hlt2 : kz < ky := hidxs_ord (p1 + 1) p2 (by omega) hp2_lt hgap kz ky hkz hky
          (by simpa [hget_z] using hz) (by simpa [hget_y] using hy)
        have hx_in : l[kx]'hkx ∈ Bs[j]'(by omega) ∪ Bs[j + 1]'hj := by
          rw [hget_x, Finset.mem_union]
          by_cases hle : (pos ⟨j, by omega⟩).val ≤ (pos ⟨j + 1, hj⟩).val
          · left
            have hp1_eq : p1 = (pos ⟨j, by omega⟩).val := min_eq_left hle
            have hidx_eq : idxs[p1]'(by omega) = ⟨j, by omega⟩ := by
              simp only [hp1_eq]; exact hpos_get ⟨j, by omega⟩
            simpa [hidx_eq] using hx
          · right
            have hp1_eq : p1 = (pos ⟨j + 1, hj⟩).val := min_eq_right (Nat.le_of_not_le hle)
            have hidx_eq : idxs[p1]'(by omega) = ⟨j + 1, hj⟩ := by
              simp only [hp1_eq]; exact hpos_get ⟨j + 1, hj⟩
            simpa [hidx_eq] using hx
        have hy_in : l[ky]'hky ∈ Bs[j]'(by omega) ∪ Bs[j + 1]'hj := by
          rw [hget_y, Finset.mem_union]
          by_cases hle : (pos ⟨j, by omega⟩).val ≤ (pos ⟨j + 1, hj⟩).val
          · right
            have hp2_eq : p2 = (pos ⟨j + 1, hj⟩).val := max_eq_right hle
            have hidx_eq : idxs[p2]'hp2_lt = ⟨j + 1, hj⟩ := by
              simp only [hp2_eq]; exact hpos_get ⟨j + 1, hj⟩
            simpa [hidx_eq] using hy
          · left
            have hp2_eq : p2 = (pos ⟨j, by omega⟩).val := max_eq_left (Nat.le_of_not_le hle)
            have hidx_eq : idxs[p2]'hp2_lt = ⟨j, by omega⟩ := by
              simp only [hp2_eq]; exact hpos_get ⟨j, by omega⟩
            simpa [hidx_eq] using hy
        have hz_in := (isConsecutiveList_iff _ _).mp hpair_cons kx kz ky hkx hkz hky
          (le_of_lt hlt1) (le_of_lt hlt2) hx_in hy_in
        rw [hget_z, Finset.mem_union] at hz_in
        rcases hz_in with hzj | hzj1
        · exact Finset.disjoint_left.mp (hBs_disj mid ⟨j, by omega⟩ hmid_ne_j) hz hzj
        · exact Finset.disjoint_left.mp (hBs_disj mid ⟨j + 1, hj⟩ hmid_ne_j1) hz hzj1
      let cs' : List (PQTree α) := idxs.map fun i ↦ cs[i.val]'(by omega)
      let ls : List (List α) := idxs.map fun i ↦ l.filter fun x ↦ decide (x ∈ Bs[i.val]'i.isLt)
      have hcs'_dir : cs' = cs ∨ cs' = cs.reverse := by
        rcases adj_preserving_bijection_eq_id_or_rev pos hpos_inj hpos_adj with hid | hrev
        · left
          refine List.ext_getElem (by simp [cs', hidxs_len, hBs_len]) fun k hk1 hk2 ↦ ?_
          simp only [cs', List.getElem_map]
          have hpos_k := hid ⟨k, by omega⟩
          have hg := hpos_get ⟨k, by omega⟩
          have hidx_eq : idxs[k]'(by omega) = ⟨k, by omega⟩ := by
            simpa [hpos_k] using hg
          simp only [hidx_eq]
        · right
          refine List.ext_getElem (by simp [cs', hidxs_len, hBs_len]) fun k hk1 hk2 ↦ ?_
          have hk_cs : k < cs.length := by simpa only [List.length_reverse] using hk2
          have hk_bs : k < Bs.length := by omega
          simp only [cs', List.getElem_map, List.getElem_reverse]
          let j : Fin Bs.length := ⟨Bs.length - 1 - k, by omega⟩
          have hpos_j : (pos j).val = k := by
            have hjv : j.val = Bs.length - 1 - k := rfl
            have := hrev j
            omega
          have hg := hpos_get j
          have hidx_eq : idxs[k]'(by omega) = j := by simpa [hpos_j] using hg
          simp only [hidx_eq, j, hBs_len]
      have hfor : List.Forall₂ PQTree.Represents cs' ls := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro i _
        have hc := List.getElem_mem (show i.val < cs.length by omega)
        rw [pqToTwoLaminar_represents_iff _ (hchild_wf _ hc).1 (hchild_wf _ hc).2]
        have hnd_filt : (l.filter fun x ↦ decide (x ∈ Bs[i.val]'i.isLt)).Nodup :=
          (hperm.nodup_iff.mpr hwf.1).filter _
        have hnd_c : (cs[i.val]'(by omega)).leavesList.Nodup :=
          ((PQTree.wellFormed_iff _).mp (hchild_wf _ hc).1).1
        refine ⟨?_, ?_, ?_⟩
        · refine (List.perm_ext_iff_of_nodup hnd_filt hnd_c).mpr fun x ↦ ?_
          rw [List.mem_filter, decide_eq_true_eq, hBs_get i, PQTree.mem_leaves]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hperm.symm.subset (by
            rw [PQTree.leavesList_qNode, List.mem_flatMap]; exact ⟨_, hc, h⟩), h⟩⟩
        · intro A hA
          have hA_in : A ∈ (LaminarTree.node (pairEven (cs.map fun c ↦
              (pqToTwoLaminar c).1))).constraintSets := by
            rw [mem_constraintSets_node_pairEven]
            exact Or.inr (Or.inl ⟨_, List.mem_map.mpr ⟨_, hc, rfl⟩, hA⟩)
          exact isConsecutiveList_filter_of_sub l (Bs[i.val]'i.isLt) A (hcons1 A hA_in)
        · intro A hA
          have hA_in : A ∈ (LaminarTree.node (pairOdd (cs.map fun c ↦
              (pqToTwoLaminar c).2))).constraintSets := by
            rw [mem_constraintSets_node_pairOdd]
            exact Or.inr (Or.inl ⟨_, List.mem_map.mpr ⟨_, hc, rfl⟩, hA⟩)
          exact isConsecutiveList_filter_of_sub l (Bs[i.val]'i.isLt) A (hcons2 A hA_in)
      rw [hl_flat]
      exact PQTree.Represents.qNode hcs'_dir hfor
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-! ### Translation from `LaminarTree` to P-Only `PQTree` (`main.tex:468-471`) -/

/-- Test whether a `PQTree` is different from `.empty`. -/
def pqIsNonEmpty {α : Type*} : PQTree α → Bool
  | .empty => false
  | _ => true

/-- Translate a `LaminarTree` into a P-node-only `PQTree`, pruning empty subtrees so the result is
always well-formed whenever the input is well-formed. -/
def laminarToPQ {α : Type*} : LaminarTree α → PQTree α
  | .empty => .empty
  | .leaf x => .leaf x
  | .node cs =>
    let ds := (cs.attach.map fun ⟨c, _⟩ ↦ laminarToPQ c).filter pqIsNonEmpty
    match ds with
    | [] => .empty
    | [d] => d
    | _ => .pNode ds
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem ‹_›
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Equation lemma for `laminarToPQ` on `.empty`. -/
@[simp] theorem laminarToPQ_empty {α : Type*} :
    laminarToPQ (LaminarTree.empty : LaminarTree α) = .empty := by rw [laminarToPQ]

/-- Equation lemma for `laminarToPQ` on `.leaf`. -/
@[simp] theorem laminarToPQ_leaf {α : Type*} (x : α) :
    laminarToPQ (LaminarTree.leaf x) = .leaf x := by rw [laminarToPQ]

/-- Equation lemma for `laminarToPQ` on `.node`. -/
theorem laminarToPQ_node {α : Type*} (cs : List (LaminarTree α)) :
    laminarToPQ (.node cs) =
      match (cs.map laminarToPQ).filter pqIsNonEmpty with
      | [] => .empty
      | [d] => d
      | ds => .pNode ds := by
  rw [laminarToPQ]
  have hmap : (cs.attach.map fun ⟨c, _⟩ ↦ laminarToPQ c) = cs.map laminarToPQ := by
    induction cs with
    | nil => rfl
    | cons a as ih => simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1
  simp only [hmap]
  cases (cs.map laminarToPQ).filter pqIsNonEmpty with
  | nil => rfl
  | cons d ds' => cases ds' <;> rfl

/-- `laminarToPQ t` has the exact same `leavesList` as `t`. -/
theorem leavesList_laminarToPQ {α : Type*} (t : LaminarTree α) :
    (laminarToPQ t).leavesList = t.leavesList := by
  match t with
  | .empty => simp
  | .leaf x => simp
  | .node cs =>
    rw [laminarToPQ_node, LaminarTree.leavesList_node]
    have hfilt : ((cs.map laminarToPQ).filter pqIsNonEmpty).flatMap PQTree.leavesList =
        (cs.map laminarToPQ).flatMap PQTree.leavesList := by
      induction cs with
      | nil => rfl
      | cons c rest ih =>
        rw [List.map_cons, List.filter_cons, List.flatMap_cons]
        cases hne : pqIsNonEmpty (laminarToPQ c) with
        | true => simp only [↓reduceIte, List.flatMap_cons, ih]
        | false =>
          have hemp : laminarToPQ c = .empty := by
            cases hc : laminarToPQ c <;> simp [pqIsNonEmpty, hc] at hne ⊢
          simp only [hemp, PQTree.leavesList_empty, List.nil_append, Bool.false_eq_true,
            ↓reduceIte, ih]
    have hflat : (cs.map laminarToPQ).flatMap PQTree.leavesList =
        cs.flatMap LaminarTree.leavesList := by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun c hc ↦ leavesList_laminarToPQ c
    cases hds : (cs.map laminarToPQ).filter pqIsNonEmpty with
    | nil =>
      rw [← hflat, ← hfilt, hds]; simp
    | cons d ds' =>
      cases ds' with
      | nil =>
        rw [← hflat, ← hfilt, hds]; simp
      | cons d2 ds'' =>
        rw [PQTree.leavesList_pNode, ← hflat, ← hfilt, hds]
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- `laminarToPQ t` is either `.empty` or an `IsNonNullSubtree` (never `.null`). -/
theorem laminarToPQ_empty_or_nonNull {α : Type*} (t : LaminarTree α) :
    laminarToPQ t = .empty ∨ (laminarToPQ t).IsNonNullSubtree := by
  match t with
  | .empty => exact Or.inl laminarToPQ_empty
  | .leaf x => rw [laminarToPQ_leaf]; exact Or.inr (PQTree.isNonNullSubtree_leaf x)
  | .node cs =>
    rw [laminarToPQ_node]
    have hchild : ∀ d ∈ (cs.map laminarToPQ).filter pqIsNonEmpty, d.IsNonNullSubtree := by
      intro d hd
      rw [List.mem_filter] at hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd.1
      rcases laminarToPQ_empty_or_nonNull c with hemp | hnn
      · rw [hemp] at hd; simp [pqIsNonEmpty] at hd
      · exact hnn
    cases hds : (cs.map laminarToPQ).filter pqIsNonEmpty with
    | nil => exact Or.inl rfl
    | cons d ds' =>
      cases ds' with
      | nil => exact Or.inr (hchild d (by rw [hds]; exact List.mem_cons_self))
      | cons d2 ds'' =>
        right
        rw [PQTree.isNonNullSubtree_pNode]
        exact ⟨List.cons_ne_nil _ _, fun x hx ↦ hchild x (by rw [hds]; exact hx)⟩
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- `laminarToPQ t` is well-formed whenever `t` is well-formed. -/
theorem wellFormed_laminarToPQ {α : Type*} (t : LaminarTree α) (hwf : t.WellFormed) :
    (laminarToPQ t).WellFormed := by
  rw [LaminarTree.wellFormed_iff] at hwf
  rw [PQTree.wellFormed_iff, leavesList_laminarToPQ]
  refine ⟨hwf, ?_⟩
  rcases laminarToPQ_empty_or_nonNull t with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- `laminarToPQ t` has at most `t.nodeCount` nodes. -/
theorem nodeCount_laminarToPQ_le {α : Type*} (t : LaminarTree α) :
    (laminarToPQ t).nodeCount ≤ t.nodeCount := by
  match t with
  | .empty => simp
  | .leaf x => simp
  | .node cs =>
    rw [laminarToPQ_node, LaminarTree.nodeCount_node]
    have hsum_le : ((cs.map laminarToPQ).filter pqIsNonEmpty |>.map PQTree.nodeCount).sum ≤
        (cs.map LaminarTree.nodeCount).sum := by
      have hgen : ∀ (l : List (LaminarTree α)),
          (∀ c ∈ l, (laminarToPQ c).nodeCount ≤ c.nodeCount) →
          (((l.map laminarToPQ).filter pqIsNonEmpty).map PQTree.nodeCount).sum ≤
            (l.map LaminarTree.nodeCount).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.map_cons, List.filter_cons]
          have h1 := hl a List.mem_cons_self
          have h2 := ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
          split_ifs
          · simp only [List.map_cons, List.sum_cons]; omega
          · simp only [List.map_cons, List.sum_cons]; omega
      exact hgen cs fun c hc ↦ nodeCount_laminarToPQ_le c
    cases hds : (cs.map laminarToPQ).filter pqIsNonEmpty with
    | nil => simp
    | cons d ds' =>
      cases ds' with
      | nil =>
        rw [hds] at hsum_le
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum_le
        dsimp only
        omega
      | cons d2 ds'' =>
        rw [hds] at hsum_le
        rw [PQTree.nodeCount_pNode]
        omega
termination_by sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [LaminarTree.node.sizeOf_spec]
  omega

/-- Helper: non-empty constraint sets of `pqToTwoLaminar (laminarToPQ u)` coincide with non-empty
constraint sets of `u`. -/
private theorem laminarToPQ_constraintSets_equiv {α : Type*} [DecidableEq α] (u : LaminarTree α) :
    (∀ A ∈ (pqToTwoLaminar (laminarToPQ u)).1.constraintSets,
      A.Nonempty → A ∈ u.constraintSets) ∧
    (∀ A ∈ (pqToTwoLaminar (laminarToPQ u)).2.constraintSets,
      A.Nonempty → A ∈ u.constraintSets) ∧
    (∀ A ∈ u.constraintSets, A.Nonempty →
      A ∈ (pqToTwoLaminar (laminarToPQ u)).1.constraintSets) := by
  match u with
  | .empty => simp
  | .leaf x => simp
  | .node cs =>
    have hroot_eq : (pqToTwoLaminar (laminarToPQ (.node cs))).1.leaves =
        (LaminarTree.node cs).leaves := by
      ext x
      simp only [LaminarTree.mem_leaves, (leavesList_pqToTwoLaminar _).1, leavesList_laminarToPQ]
    have hroot_eq2 : (pqToTwoLaminar (laminarToPQ (.node cs))).2.leaves =
        (LaminarTree.node cs).leaves := by
      ext x
      simp only [LaminarTree.mem_leaves, (leavesList_pqToTwoLaminar _).2, leavesList_laminarToPQ]
    have hempty_no_ne : ∀ (c : LaminarTree α), laminarToPQ c = .empty →
        ∀ A ∈ c.constraintSets, ¬ A.Nonempty := by
      intro c hc A hA ⟨x, hx⟩
      have hx_c := LaminarTree.subset_leaves_of_mem_constraintSets c A hA hx
      rw [LaminarTree.mem_leaves, ← leavesList_laminarToPQ, hc, PQTree.leavesList_empty] at hx_c
      simp at hx_c
    rw [laminarToPQ_node]
    cases hds : (cs.map laminarToPQ).filter pqIsNonEmpty with
    | nil =>
      rw [pqToTwoLaminar_empty]
      refine ⟨by simp, by simp, fun A hA hne ↦ ?_⟩
      exfalso
      rw [LaminarTree.mem_constraintSets_node] at hA
      rcases hA with rfl | ⟨c, hc, hAc⟩
      · obtain ⟨x, hx⟩ := hne
        rw [LaminarTree.mem_leaves, ← leavesList_laminarToPQ, laminarToPQ_node, hds,
          PQTree.leavesList_empty] at hx
        simp at hx
      · have hemp : laminarToPQ c = .empty := by
          by_contra hne_c
          have h1 : laminarToPQ c ∈ (cs.map laminarToPQ).filter pqIsNonEmpty := by
            rw [List.mem_filter]
            refine ⟨List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
            cases hq : laminarToPQ c <;> simp [pqIsNonEmpty, hq] at hne_c ⊢
          rw [hds] at h1; simp at h1
        exact hempty_no_ne c hemp A hAc hne
    | cons d ds' =>
      cases ds' with
      | nil =>
        have hd_mem : d ∈ (cs.map laminarToPQ).filter pqIsNonEmpty := by
          rw [hds]; exact List.mem_cons_self
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd_mem).1
        have ih0 := laminarToPQ_constraintSets_equiv c0
        refine ⟨fun A hA hne ↦ ?_, fun A hA hne ↦ ?_, fun A hA hne ↦ ?_⟩
        · rw [LaminarTree.mem_constraintSets_node]
          exact Or.inr ⟨c0, hc0, ih0.1 A hA hne⟩
        · rw [LaminarTree.mem_constraintSets_node]
          exact Or.inr ⟨c0, hc0, ih0.2.1 A hA hne⟩
        · rw [LaminarTree.mem_constraintSets_node] at hA
          rcases hA with rfl | ⟨c, hc, hAc⟩
          · have hleaf_eq : (LaminarTree.node cs).leaves = (laminarToPQ c0).leaves := by
              ext x
              simp only [LaminarTree.mem_leaves, PQTree.mem_leaves, ← leavesList_laminarToPQ,
                laminarToPQ_node, hds]
            rw [hleaf_eq]
            rcases laminarToPQ_empty_or_nonNull c0 with hemp | hnn0
            · rw [hemp] at hd_mem; simp [pqIsNonEmpty] at hd_mem
            · exact leaves_mem_pqToTwoLaminar_constraintSets _ hnn0
          · by_cases hemp : laminarToPQ c = .empty
            · exact False.elim (hempty_no_ne c hemp A hAc hne)
            · have hc_in : laminarToPQ c ∈ (cs.map laminarToPQ).filter pqIsNonEmpty := by
                rw [List.mem_filter]
                refine ⟨List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
                cases hq : laminarToPQ c <;> simp [pqIsNonEmpty, hq] at hemp ⊢
              rw [hds, List.mem_singleton] at hc_in
              have ihc := laminarToPQ_constraintSets_equiv c
              rw [← hc_in]
              exact ihc.2.2 A hAc hne
      | cons d2 ds'' =>
        rw [pqToTwoLaminar_pNode]
        refine ⟨fun A hA hne ↦ ?_, fun A hA hne ↦ ?_, fun A hA hne ↦ ?_⟩
        · rw [LaminarTree.mem_constraintSets_node] at hA ⊢
          rcases hA with rfl | ⟨t', ht', hAt'⟩
          · left
            have : (LaminarTree.node ((d :: d2 :: ds'').map fun c ↦
                (pqToTwoLaminar c).1)).leaves =
                (pqToTwoLaminar (laminarToPQ (.node cs))).1.leaves := by
              rw [laminarToPQ_node, hds, pqToTwoLaminar_pNode]
            exact this.trans hroot_eq
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht'
            have hq_mem : q ∈ (cs.map laminarToPQ).filter pqIsNonEmpty := by rw [hds]; exact hq
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq_mem).1
            exact Or.inr ⟨c, hc, (laminarToPQ_constraintSets_equiv c).1 A hAt' hne⟩
        · rw [LaminarTree.mem_constraintSets_node] at hA ⊢
          rcases hA with rfl | ⟨t', ht', hAt'⟩
          · left
            have : (LaminarTree.node ((d :: d2 :: ds'').map fun c ↦
                (pqToTwoLaminar c).2)).leaves =
                (pqToTwoLaminar (laminarToPQ (.node cs))).2.leaves := by
              rw [laminarToPQ_node, hds, pqToTwoLaminar_pNode]
            exact this.trans hroot_eq2
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht'
            have hq_mem : q ∈ (cs.map laminarToPQ).filter pqIsNonEmpty := by rw [hds]; exact hq
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq_mem).1
            exact Or.inr ⟨c, hc, (laminarToPQ_constraintSets_equiv c).2.1 A hAt' hne⟩
        · rw [LaminarTree.mem_constraintSets_node] at hA ⊢
          rcases hA with rfl | ⟨c, hc, hAc⟩
          · left
            have : (LaminarTree.node ((d :: d2 :: ds'').map fun c ↦
                (pqToTwoLaminar c).1)).leaves =
                (pqToTwoLaminar (laminarToPQ (.node cs))).1.leaves := by
              rw [laminarToPQ_node, hds, pqToTwoLaminar_pNode]
            exact (this.trans hroot_eq).symm
          · by_cases hemp : laminarToPQ c = .empty
            · exact False.elim (hempty_no_ne c hemp A hAc hne)
            · have hc_in : laminarToPQ c ∈ d :: d2 :: ds'' := by
                rw [← hds, List.mem_filter]
                refine ⟨List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
                cases hq : laminarToPQ c <;> simp [pqIsNonEmpty, hq] at hemp ⊢
              exact Or.inr ⟨(pqToTwoLaminar (laminarToPQ c)).1,
                List.mem_map.mpr ⟨laminarToPQ c, hc_in, rfl⟩,
                (laminarToPQ_constraintSets_equiv c).2.2 A hAc hne⟩
termination_by sizeOf u
decreasing_by
  all_goals
    first
      | (have hlt := List.sizeOf_lt_of_mem hc0; simp only [LaminarTree.node.sizeOf_spec]; omega)
      | (have hlt := List.sizeOf_lt_of_mem hc; simp only [LaminarTree.node.sizeOf_spec]; omega)

/-- **Main Laminar-to-PQ equivalence (`main.tex:468-471`)**: For any well-formed `LaminarTree t`,
`(laminarToPQ t).Represents l` iff `l` is a permutation of `t.leavesList` satisfying every
consecutivity constraint of `t`. -/
theorem laminarToPQ_represents_iff {α : Type*} [DecidableEq α]
    (t : LaminarTree α) (hwf : t.WellFormed) (l : List α) :
    (laminarToPQ t).Represents l ↔
      l.Perm t.leavesList ∧ ∀ A ∈ t.constraintSets, IsConsecutiveList l A := by
  have hnn : laminarToPQ t ≠ .null := by
    rcases laminarToPQ_empty_or_nonNull t with h | h
    · intro heq; rw [h] at heq; cases heq
    · intro heq; exact PQTree.not_isNonNullSubtree_null (heq ▸ h)
  rw [pqToTwoLaminar_represents_iff (laminarToPQ t) (wellFormed_laminarToPQ t hwf) hnn l,
    leavesList_laminarToPQ]
  have htriv_empty : ∀ A : Finset α, ¬ A.Nonempty → IsConsecutiveList l A := by
    intro A hne
    rw [isConsecutiveList_iff]
    intro i _ _ hi _ _ _ _ hli _
    exact False.elim (hne ⟨l[i]'hi, hli⟩)
  have hce := laminarToPQ_constraintSets_equiv t
  constructor
  · rintro ⟨hperm, h1, _⟩
    refine ⟨hperm, fun A hA ↦ ?_⟩
    by_cases hne : A.Nonempty
    · exact h1 A (hce.2.2 A hA hne)
    · exact htriv_empty A hne
  · rintro ⟨hperm, ht⟩
    refine ⟨hperm, fun A hA ↦ ?_, fun A hA ↦ ?_⟩
    · by_cases hne : A.Nonempty
      · exact ht A (hce.1 A hA hne)
      · exact htriv_empty A hne
    · by_cases hne : A.Nonempty
      · exact ht A (hce.2.1 A hA hne)
      · exact htriv_empty A hne

/-- A single P-node over leaves `l` represents every permutation of `l`. -/
theorem represents_pNode_map_leaf_iff {α : Type*} (l r : List α) :
    (PQTree.pNode (l.map PQTree.leaf)).Represents r ↔ r.Perm l := by
  have hfl : ∀ xs : List α, (PQTree.pNode (xs.map PQTree.leaf)).leavesList = xs := by
    intro xs
    rw [PQTree.leavesList_pNode, List.flatMap_map]
    induction xs with
    | nil => rfl
    | cons a as ih =>
      rw [List.flatMap_cons, PQTree.leavesList_leaf, List.singleton_append, ih]
  have hflat : ∀ xs : List α, (xs.map fun x ↦ [x]).flatten = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
  constructor
  · intro h
    have hp := h.perm_leavesList
    rwa [hfl l] at hp
  · intro hperm
    have hfor : List.Forall₂ PQTree.Represents (r.map PQTree.leaf) (r.map fun x ↦ [x]) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun x _ ↦ PQTree.Represents.leaf x
    rw [← hflat r]
    exact PQTree.Represents.pNode (hperm.map PQTree.leaf) hfor

end Papers.arxiv_2502_16621
