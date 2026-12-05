module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.PersArena

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Persistent `(2, 5)`-B+-Tree Operations and Snapshot Search (`arXiv:2502.17600`, Section 4)

This module proves the top-level update specifications (`PersTreeState.insert_spec`,
`PersTreeState.delete_spec`) and historical snapshot predecessor-search correctness
(`searchArena_spec`) for the Sarnak–Tarjan node-copying persistent `(2, 5)`-B+-tree defined in
`PersArena.lean`.

## Main results

* `PersTreeState.insert_spec` and `PersTreeState.delete_spec`: preserve `PersStateWF`, backward
  immutability of all past versions `v ≤ st.curVer`, and satisfy
  `Δarena.size + Δ(arenaPot + 2 * treePot) ≤ 7` (yielding `arena.size ≤ 7 * ops` over any
  sequence of `ops` updates).
* `searchArena_spec`: querying any historical snapshot `(rootP, ver)` in any later arena returns
  the exact predecessor of `b` in `t.leaves` in `h + 1` levels (`2 ^ h ≤ t.leaves.length`).
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Shared synchronization theorem (`syncFull_update_spec`) -/

private theorem idList_mem_leaf_or_internal (u : BTree) (x : ℕ) (hx : x ∈ u.idList) :
    x ∈ u.leaves.map Prod.fst ∨ x ∈ u.internalIds := by
  match u with
  | .leaf id k v =>
    simp only [BTree.idList_leaf, BTree.leaves_leaf, List.map_cons, List.map_nil] at hx ⊢
    exact Or.inl hx
  | .node id seps cs =>
    simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨c, hc, hxc⟩
    · exact Or.inr (by simp)
    · rcases idList_mem_leaf_or_internal c x hxc with h1 | h2
      · exact Or.inl (by
          simp only [BTree.leaves_node, List.map_flatMap, List.mem_flatMap]; exact ⟨c, hc, h1⟩)
      · exact Or.inr (by
          simp only [BTree.internalIds_node, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨c, hc, h2⟩)
termination_by sizeOf u
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  decreasing_tactic

private theorem exists_phys_of_treeSyncedAt {a : PersArena} {phys : ℕ → Option ℕ} {ver : ℕ}
    (u : BTree) (x : ℕ) (hsync_u : TreeSyncedAt a phys ver u) (hx : x ∈ u.internalIds) :
    ∃ p, phys x = some p := by
  match u with
  | .leaf _ _ _ => simp at hx
  | .node id seps cs =>
    rw [treeSyncedAt_node_iff] at hsync_u
    rcases hsync_u with ⟨⟨p0, hp0, _, _⟩, hcs⟩
    simp only [BTree.internalIds_node, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨c, hc, hxc⟩
    · exact ⟨p0, hp0⟩
    · exact exists_phys_of_treeSyncedAt c x (hcs c hc) hxc
termination_by sizeOf u
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  decreasing_tactic

private theorem syncFull_update_spec {st : PersTreeState} {t' : BTree} {h' nextId' : ℕ}
    {M : Finset ℕ} {w? : Option ℕ}
    (hst : PersStateWF st)
    (ht'_wf : t'.WF h' ⊥ ⊤)
    (ht'_ids : t'.IdsWF nextId')
    (hle_id : st.nextId ≤ nextId')
    (hsub : ∀ lid ∈ t'.idList, lid ∈ liveIds st.tree? ∨ st.nextId ≤ lid)
    (hM_eq : match st.tree? with
      | none => True
      | some t => ∀ lid ∈ t.idList, lid ∉ M → lid ∈ t'.idList →
          t'.internalNodeAt lid = t.internalNodeAt lid)
    (hleaf_mem : ∀ e ∈ t'.leaves, e.1 < st.nextId → e ∈ liveLeaves st.tree?)
    (hleaf_prev : ∀ x ∈ prevPairsFrom none t'.leaves,
      st.nextId ≤ x.1 ∨ x ∈ prevPairsFrom none (liveLeaves st.tree?) ∨ some x.1 = w?) :
    let ver' := st.curVer + 1
    let (a', phys') := syncFull ver' t' st.arena st.physOf
    let st' : PersTreeState :=
      { tree? := some t', arena := a', physOf := phys', nextId := nextId', curVer := ver' }
    PersStateWF st' ∧
    st.arena.size ≤ a'.size ∧
    (∀ p < st.arena.size, ∀ v ≤ st.curVer,
      (a'.node p).readPayload v = (st.arena.node p).readPayload v) ∧
    (a'.size - st.arena.size) + arenaPot (some t') a' phys' ≤
      arenaPot st.tree? st.arena st.physOf + (nextId' - st.nextId) + M.card + 1 := by
  classical
  rcases hst with ⟨hst_wf, hst_ids, hst_dom, hst_live, hst_inj, hst_arena, hst_snap⟩
  set ver' := st.curVer + 1
  set initD : ℕ → ℕ := fun lid ↦
    if st.nextId ≤ lid ∨ lid ∈ M ∨ some lid = w? then 1 else 0
  have hleaves_nd : (t'.leaves.map Prod.fst).Nodup := leaves_map_fst_nodup ht'_ids.1
  have hdisj_lv_int := leaf_ids_disjoint_internalIds ht'_ids.1
  -- Phase 1: `syncLeaves`.
  have hlv_spec := syncLeaves_spec (vOld := st.curVer) (ver := ver') (L := t'.leaves)
    (prevId0? := none) (prevPhys? := none) (a0 := st.arena) (a := st.arena)
    (phys0 := st.physOf) (phys := st.physOf) initD
    (hst_arena.mono (by omega)) (fun x q hq ↦ (hst_dom x q hq).2) hst_inj (by omega)
    hleaves_nd
    (fun e _ ↦ ⟨rfl, fun p hp ↦ ⟨rfl, hst_arena p (hst_dom e.1 p hp).2⟩⟩)
    rfl
    (fun lid key val prevId? hml hmp hd0 ↦ by
      have hnot_ge : ¬ st.nextId ≤ lid := by intro hge; simp [initD, hge] at hd0
      have hnot_w : some lid ≠ w? := by intro hw; simp [initD, hw] at hd0
      have hlt_id : lid < st.nextId := by omega
      have hmem_old : (lid, key, val) ∈ liveLeaves st.tree? := hleaf_mem (lid, key, val) hml hlt_id
      have hprev_old : (lid, prevId?) ∈ prevPairsFrom none (liveLeaves st.tree?) := by
        rcases hleaf_prev (lid, prevId?) hmp with h1 | h2 | h3
        · exact absurd h1 hnot_ge
        · exact h2
        · exact absurd h3 hnot_w
      cases ht_eq : st.tree? with
      | none => simp [ht_eq] at hmem_old
      | some t =>
        rw [ht_eq] at hst_snap hst_ids hst_live
        simp only [ht_eq, liveLeaves_some] at hmem_old hprev_old
        rcases leaf_payload_of_leavesSyncedAt rfl hst_snap.1 (leaves_map_fst_nodup hst_ids.1)
          hmem_old hprev_old with ⟨p, hp, _, hpay⟩
        refine ⟨p, hp, hpay, fun pid hpid ↦ ?_⟩
        subst hpid
        rcases prevId_mem_of_prevPairsFrom hprev_old with hnone | hmem_pid
        · simp at hnone
        · rcases List.mem_map.mp hmem_pid with ⟨ep, hep, rfl⟩
          have hep_id : ep.1 ∈ liveIds (some t) := t.mem_idList_of_mem_leaves hep
          rcases hst_live ep.1 hep_id with ⟨q, hq⟩
          simp [hq])
  dsimp only; rw [syncFull_eq]; dsimp only
  rcases h1_eq : syncLeaves ver' t'.leaves none st.arena st.physOf with ⟨a1, phys1⟩
  rw [h1_eq] at hlv_spec
  rcases hlv_spec with ⟨hsz1, ha1_wf, hphys1_out, hdom1, hinj1, hback1, hnode1_out,
    hsync_lv1, hpot1⟩
  -- Phase 2: `syncTree`.
  have htr_spec := syncTree_spec (vOld := st.curVer) (ver := ver') (t := t') (h := h')
    (a0 := st.arena) (a := a1) (phys0 := st.physOf) (phys := phys1) initD
    ht'_wf ht'_ids.1 ha1_wf hdom1 hinj1 (by omega)
    (fun lid hl ↦ by
      have hnot_lv : lid ∉ t'.leaves.map Prod.fst := fun h ↦ hdisj_lv_int h hl
      refine ⟨hphys1_out lid hnot_lv, fun p hp ↦ ?_⟩
      have hp0 : st.physOf lid = some p := (hphys1_out lid hnot_lv).symm.trans hp
      rw [hnode1_out lid p hnot_lv hp0]
      exact ⟨rfl, hst_arena p (hst_dom lid p hp0).2⟩)
    (fun e he ↦ by
      have hrec : ∀ (L : List (ℕ × ℝ × ℕ)) (q? : Option ℕ),
          LeavesSyncedAt a1 phys1 ver' L q? → ∀ x ∈ L, ∃ p, phys1 x.1 = some p := by
        intro L
        induction L with
        | nil => intro _ _ x hx; simp at hx
        | cons hd tl ihL =>
          rcases hd with ⟨hid, hk, hv⟩
          intro q? ⟨p0, hp0, _, _, htl⟩ x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ⟨p0, hp0⟩
          · exact ihL (some p0) htl x hx'
      exact hrec t'.leaves none hsync_lv1 e he)
    (fun nid seps cs hat hd0 ↦ by
      have hnot_ge : ¬ st.nextId ≤ nid := by intro h; simp [initD, h] at hd0
      have hnot_M : nid ∉ M := by intro h; simp [initD, h] at hd0
      have hnid_in_t' : nid ∈ t'.idList := by
        by_contra hnot; rw [t'.internalNodeAt_eq_none_of_not_mem hnot] at hat; simp at hat
      have hnid_old : nid ∈ liveIds st.tree? := by
        rcases hsub nid hnid_in_t' with h1 | h2
        · exact h1
        · exact absurd h2 hnot_ge
      cases ht_eq : st.tree? with
      | none => simp [ht_eq] at hnid_old
      | some t =>
        rw [ht_eq] at hst_snap hst_live hM_eq
        simp only [ht_eq, liveIds_some] at hnid_old
        have hat_old : t.internalNodeAt nid = some (.internal cs.length
            (fun i ↦ seps.getD i.val 0)
            (fun i ↦ match cs[i.val]? with | some c => c.rootId + 1 | none => 0)) :=
          (hM_eq nid hnid_old hnot_M hnid_in_t').symm.trans hat
        rcases readPayload_of_internalNodeAt hst_snap.2 hat_old with ⟨p, hp, _, hch_mem, hpay⟩
        have hcs_le5 : cs.length ≤ 5 := by
          have hdeg_le : ∀ (u : BTree) (hu : ∃ hu', u.WF hu' ⊥ ⊤),
              ∀ (nid' deg' : ℕ) (sf : Fin 4 → ℝ) (cf : Fin 5 → ℕ),
                u.internalNodeAt nid' = some (.internal deg' sf cf) → deg' ≤ 5 := by
            intro u ⟨hu', hwf_u⟩
            induction hu' generalizing u with
            | zero =>
              cases u with
              | leaf _ _ _ => intro _ _ _ _ h; simp at h
              | node _ _ _ => exact hwf_u.elim
            | succ hu'' ihu =>
              cases u with
              | leaf _ _ _ => exact hwf_u.elim
              | node uid useps ucs =>
                intro nid' deg' sf cf h
                rw [BTree.internalNodeAt_node] at h
                by_cases heq : uid = nid'
                · rw [ite_eq_left heq] at h
                  have hdeg_eq := (LogicalNode.internal.inj (Option.some.inj h)).1
                  exact hdeg_eq ▸ hwf_u.2.1
                · rw [ite_eq_right heq] at h
                  rcases List.exists_of_findSome?_eq_some h with ⟨⟨uc, huc⟩, _, huc_at⟩
                  rcases List.getElem_of_mem huc with ⟨ui, hui, rfl⟩
                  exact ihu (ucs[ui]'hui)
                    ((hwf_u.2.2.2 ui hui).mono_bounds (by exact bot_le) (by exact le_top))
                    nid' deg' sf cf huc_at
          exact hdeg_le t' ⟨h', ht'_wf⟩ nid cs.length _ _ hat
        refine ⟨p, hp, fun c hc ↦ ?_, ?_⟩
        · rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
          have hi5 : i < 5 := by omega
          have hcm := hch_mem ⟨i, hi5⟩ (cs[i]'hi).rootId (by simp [List.getElem?_eq_getElem hi])
          rcases hst_live _ hcm with ⟨q, hq⟩
          simp [hq]
        · rw [hpay]
          refine NodePayload.ext rfl (List.length_map ..).symm rfl rfl rfl ?_ rfl rfl
          funext i
          cases hget : cs[i.val]? <;> simp [List.getD_eq_getElem?_getD, List.getElem?_map, hget])
  rcases h2_eq : syncTree ver' t' a1 phys1 with ⟨a2, phys2⟩
  rw [h2_eq] at htr_spec
  rcases htr_spec with ⟨hsz2, ha2_wf, hphys2_out, hdom2, hinj2, hback2, hnode2_out,
    hsync_tr2, _, hpot2⟩
  have hsync_lv2 : LeavesSyncedAt a2 phys2 ver' t'.leaves none :=
    leavesSyncedAt_mono hsync_lv1 hsz2
      (fun e he ↦ hphys2_out e.1 (fun h ↦ hdisj_lv_int (List.mem_map.mpr ⟨e, he, rfl⟩) h))
      (fun e he q hq ↦ hnode2_out e.1 q
        (fun h ↦ hdisj_lv_int (List.mem_map.mpr ⟨e, he, rfl⟩) h) hq)
  have hlive2 : ∀ lid ∈ t'.idList, ∃ p, phys2 lid = some p := by
    intro lid hl
    by_cases hlv : lid ∈ t'.leaves.map Prod.fst
    · rcases List.mem_map.mp hlv with ⟨e, he, rfl⟩
      have hrec : ∀ (L : List (ℕ × ℝ × ℕ)) (q? : Option ℕ),
          LeavesSyncedAt a2 phys2 ver' L q? → ∀ x ∈ L, ∃ p, phys2 x.1 = some p := by
        intro L
        induction L with
        | nil => intro _ _ x hx; simp at hx
        | cons hd tl ihL =>
          rcases hd with ⟨hid, hk, hv⟩
          intro q? ⟨p0, hp0, _, _, htl⟩ x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ⟨p0, hp0⟩
          · exact ihL (some p0) htl x hx'
      exact hrec t'.leaves none hsync_lv2 e he
    · have hint : lid ∈ t'.internalIds :=
        (idList_mem_leaf_or_internal t' lid hl).resolve_left hlv
      exact exists_phys_of_treeSyncedAt t' lid hsync_tr2 hint
  have hdom_all : ∀ lid p, phys2 lid = some p → lid < nextId' ∧ p < a2.size := by
    intro lid p hp
    refine ⟨?_, hdom2 lid p hp⟩
    by_cases hmem : lid ∈ t'.idList
    · exact ht'_ids.2 lid hmem
    · have hnot_lv : lid ∉ t'.leaves.map Prod.fst := fun h ↦ by
        rcases List.mem_map.mp h with ⟨e, he, rfl⟩
        exact hmem (t'.mem_idList_of_mem_leaves he)
      have hnot_int : lid ∉ t'.internalIds := fun h ↦ hmem (mem_idList_of_mem_internalIds h)
      have hp0 : st.physOf lid = some p :=
        ((hphys2_out lid hnot_int).trans (hphys1_out lid hnot_lv)).symm.trans hp
      exact lt_of_lt_of_le (hst_dom lid p hp0).1 hle_id
  have hmc_lv2 : ((t'.leaves.map Prod.fst).map (nodeModCount a2 phys2)).sum =
      ((t'.leaves.map Prod.fst).map (nodeModCount a1 phys1)).sum := by
    congr 1; apply List.map_congr_left
    intro lid hl
    have hnot_int : lid ∉ t'.internalIds := fun h ↦ hdisj_lv_int hl h
    simp only [nodeModCount_eq, hphys2_out lid hnot_int]
    cases hq : phys1 lid with
    | none => rfl
    | some q => dsimp only; rw [hnode2_out lid q hnot_int hq]
  have hpot_old_le : (t'.idList.map (nodeModCount st.arena st.physOf)).sum ≤
      arenaPot st.tree? st.arena st.physOf := by
    have hsum_nodup : ∀ (l₁ l₂ : List ℕ) (f : ℕ → ℕ),
        l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂ ∨ f x = 0) → (l₁.map f).sum ≤ (l₂.map f).sum := by
      intro l₁ l₂ f hnd₁ hsub₁
      have h1 : (l₁.map f).sum = ∑ x ∈ l₁.toFinset, f x := (List.sum_toFinset f hnd₁).symm
      have h2 : ∑ x ∈ l₁.toFinset.filter (· ∈ l₂), f x ≤ ∑ x ∈ l₂.toFinset, f x := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        simp only [Finset.mem_filter, List.mem_toFinset] at hx ⊢
        exact hx.2
      have h3 : ∑ x ∈ l₁.toFinset, f x = ∑ x ∈ l₁.toFinset.filter (· ∈ l₂), f x := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hx hnot
        simp only [Finset.mem_filter, List.mem_toFinset, not_and] at hnot
        simp only [List.mem_toFinset] at hx
        rcases hsub₁ x hx with h2' | h0
        · exact absurd h2' (hnot hx)
        · exact h0
      have h4 : ∑ x ∈ l₂.toFinset, f x ≤ (l₂.map f).sum := by
        have : ∀ l : List ℕ, ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a as ihl =>
            simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
            by_cases ha : a ∈ as.toFinset
            · rw [Finset.insert_eq_of_mem ha]; omega
            · rw [Finset.sum_insert ha]; omega
        exact this l₂
      omega
    apply hsum_nodup t'.idList (liveIds st.tree?) (nodeModCount st.arena st.physOf) ht'_ids.1
    intro x hx
    rcases hsub x hx with h1 | h2
    · exact Or.inl h1
    · right
      have hnone : st.physOf x = none := by
        cases hq : st.physOf x with
        | none => rfl
        | some q => have := (hst_dom x q hq).1; omega
      simp [nodeModCount_eq, hnone]
  have hinitD_le : (t'.idList.map initD).sum ≤ (nextId' - st.nextId) + M.card + 1 := by
    have h1 : (t'.idList.map initD).sum = ∑ x ∈ t'.idList.toFinset, initD x :=
      (List.sum_toFinset initD ht'_ids.1).symm
    rw [h1]
    set S_fresh := Finset.Ico st.nextId nextId'
    set S_w : Finset ℕ := match w? with | none => ∅ | some w => {w}
    have hsub_union : t'.idList.toFinset.filter (fun x ↦ initD x = 1) ⊆
        S_fresh ∪ M ∪ S_w := by
      intro x hx
      simp only [Finset.mem_filter, List.mem_toFinset] at hx
      have hx_lt : x < nextId' := ht'_ids.2 x hx.1
      have hcond : st.nextId ≤ x ∨ x ∈ M ∨ some x = w? := by
        by_contra hnot; simp [initD, hnot] at hx
      simp only [Finset.mem_union, S_fresh, Finset.mem_Ico]
      rcases hcond with hge | hm | hw
      · exact Or.inl (Or.inl ⟨hge, hx_lt⟩)
      · exact Or.inl (Or.inr hm)
      · right
        cases w? with
        | none => simp at hw
        | some w => simp [S_w, Option.some.inj hw]
    have hsum_eq : ∑ x ∈ t'.idList.toFinset, initD x =
        (t'.idList.toFinset.filter (fun x ↦ initD x = 1)).card := by
      have : ∑ x ∈ t'.idList.toFinset, initD x =
          ∑ x ∈ t'.idList.toFinset.filter (fun x ↦ initD x = 1), initD x := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hnot
        simp only [Finset.mem_filter, not_and] at hnot
        simp only [initD] at hnot ⊢
        split_ifs with h <;> simp_all
      rw [this]
      calc ∑ x ∈ t'.idList.toFinset.filter (fun x ↦ initD x = 1), initD x
          = ∑ _x ∈ t'.idList.toFinset.filter (fun x ↦ initD x = 1), 1 := by
              apply Finset.sum_congr rfl; intro x hx
              exact (Finset.mem_filter.mp hx).2
        _ = (t'.idList.toFinset.filter (fun x ↦ initD x = 1)).card := by simp
    rw [hsum_eq]
    have hcard_le := Finset.card_le_card hsub_union
    have hu1 := Finset.card_union_le (S_fresh ∪ M) S_w
    have hu2 := Finset.card_union_le S_fresh M
    have hfresh_card : S_fresh.card = nextId' - st.nextId := Nat.card_Ico st.nextId nextId'
    have hw_card : S_w.card ≤ 1 := by cases w? <;> simp [S_w]
    omega
  refine ⟨⟨⟨h', ht'_wf⟩, ht'_ids, hdom_all, hlive2, hinj2, ha2_wf, ⟨hsync_lv2, hsync_tr2⟩⟩,
    le_trans hsz1 hsz2, ?_, ?_⟩
  · intro p hp v hv
    exact (hback2 p (lt_of_lt_of_le hp hsz1) v hv).trans (hback1 p hp v hv)
  · have hpart_new := sum_map_idList_eq t' (nodeModCount a2 phys2)
    have hpart_old := sum_map_idList_eq t' (nodeModCount st.arena st.physOf)
    have hpart_init := sum_map_idList_eq t' initD
    dsimp only at hpot1
    simp only [arenaPot_eq] at hpot_old_le
    simp only [arenaPot_eq, liveIds_some]
    omega

/-! ### Part 2: Top-level `insert_spec` and `delete_spec` -/

/-- Top-level specification of `PersTreeState.insert`: preserves `PersStateWF`, updates leaves
via `insertLeafSorted`, preserves backward immutability of all past versions `v ≤ st.curVer`,
and satisfies `Δarena.size + Δ(arenaPot + 2 * treePot) ≤ 7`. -/
theorem PersTreeState.insert_spec {st : PersTreeState} {key : ℝ} {val : ℕ}
    (hst : PersStateWF st)
    (hfresh : ∀ l ∈ liveLeaves st.tree?, l.2.1 ≠ key) :
    let st' := st.insert key val
    PersStateWF st' ∧
    st'.curVer = st.curVer + 1 ∧
    st.arena.size ≤ st'.arena.size ∧
    liveLeaves st'.tree? = insertLeafSorted (st.nextId, key, val) (liveLeaves st.tree?) ∧
    (∃ rP, st'.rootPhys? = some rP) ∧
    (∀ p < st.arena.size, ∀ v ≤ st.curVer,
      (st'.arena.node p).readPayload v = (st.arena.node p).readPayload v) ∧
    st'.arena.size + arenaPot st'.tree? st'.arena st'.physOf + 2 * treePot st'.tree? ≤
      st.arena.size + arenaPot st.tree? st.arena st.physOf + 2 * treePot st.tree? + 7 := by
  classical
  have hst' := hst
  rcases hst' with ⟨hst_wf, hst_ids, _, _, _, _, _⟩
  cases h_eq : st.tree? with
  | none =>
    have hbt := btreeInsert_spec (t? := none) (h := 0) (key := key) (val := val)
      (nextId := st.nextId) trivial trivial trivial
    rw [PersTreeState.insert_eq]; dsimp only
    rw [h_eq]
    rcases hres : btreeInsert none key val st.nextId with ⟨t', nextId'⟩
    dsimp only
    rw [hres] at hbt
    dsimp only at hbt
    rcases hbt with ⟨⟨h', ht'_wf⟩, hleaves', hlt_id, ht'_ids, hsub', M, _, hpot_bt⟩
    rcases prevPairsFrom_insertLeafSorted (st.nextId, key, val) (liveLeaves st.tree?) none with
      ⟨w?, hw?⟩
    have hsync := syncFull_update_spec (M := M) (w? := w?) hst ht'_wf ht'_ids (le_of_lt hlt_id)
      (fun lid hl ↦ by
        rcases hsub' lid hl with h1 | h2
        · exact h1.elim
        · exact Or.inr h2)
      (by rw [h_eq]; trivial)
      (fun e he hlt ↦ by
        have he' : e ∈ insertLeafSorted (st.nextId, key, val) [] := hleaves' ▸ he
        rcases mem_insertLeafSorted he' with rfl | hmem
        · omega
        · simp at hmem)
      (fun x hx ↦ by
        have hx' : x ∈ prevPairsFrom none
            (insertLeafSorted (st.nextId, key, val) (liveLeaves st.tree?)) := by
          simpa [h_eq, hleaves'] using hx
        rcases hw? x hx' with h1 | h2 | h3
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3))
    dsimp only at hsync
    rcases hfull : syncFull (st.curVer + 1) t' st.arena st.physOf with ⟨a', phys'⟩
    dsimp only
    rw [hfull] at hsync
    dsimp only at hsync
    rcases hsync with ⟨hwf', hsz', hback', hpot_arena⟩
    have hroot : ∃ rP, phys' t'.rootId = some rP := hwf'.2.2.2.1 t'.rootId t'.rootId_mem_idList
    refine ⟨hwf', rfl, hsz', by simpa [h_eq] using hleaves', hroot, hback', ?_⟩
    simp only [h_eq, arenaPot_eq, liveIds_none, List.map_nil, List.sum_nil] at hpot_arena ⊢
    simp only [treePot_none, treePot_some]
    omega
  | some t =>
    rw [h_eq] at hst_wf hst_ids
    rcases hst_wf with ⟨h, ht_wf⟩
    have hbt := btreeInsert_spec (t? := some t) (h := h) (key := key) (val := val)
      (nextId := st.nextId) ht_wf hst_ids (by simpa [h_eq] using hfresh)
    rw [PersTreeState.insert_eq]; dsimp only
    rw [h_eq]
    rcases hres : btreeInsert (some t) key val st.nextId with ⟨t', nextId'⟩
    dsimp only
    rw [hres] at hbt
    dsimp only at hbt
    rcases hbt with ⟨⟨h', ht'_wf⟩, hleaves', hlt_id, ht'_ids, hsub', M, hM_eq, hpot_bt⟩
    rcases prevPairsFrom_insertLeafSorted (st.nextId, key, val) (liveLeaves st.tree?) none with
      ⟨w?, hw?⟩
    have hsync := syncFull_update_spec (M := M) (w? := w?) hst ht'_wf ht'_ids (le_of_lt hlt_id)
      (by simpa [h_eq] using hsub')
      (by rw [h_eq]; intro lid hl hnotM _; exact hM_eq lid hl hnotM)
      (fun e he hlt ↦ by
        have he' : e ∈ insertLeafSorted (st.nextId, key, val) t.leaves := hleaves' ▸ he
        rcases mem_insertLeafSorted he' with rfl | hmem
        · omega
        · simpa [h_eq] using hmem)
      (fun x hx ↦ by
        have hx' : x ∈ prevPairsFrom none
            (insertLeafSorted (st.nextId, key, val) (liveLeaves st.tree?)) := by
          simpa [h_eq, hleaves'] using hx
        rcases hw? x hx' with h1 | h2 | h3
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3))
    dsimp only at hsync
    rcases hfull : syncFull (st.curVer + 1) t' st.arena st.physOf with ⟨a', phys'⟩
    dsimp only
    rw [hfull] at hsync
    dsimp only at hsync
    rcases hsync with ⟨hwf', hsz', hback', hpot_arena⟩
    have hroot : ∃ rP, phys' t'.rootId = some rP := hwf'.2.2.2.1 t'.rootId t'.rootId_mem_idList
    refine ⟨hwf', rfl, hsz', by simpa [h_eq] using hleaves', hroot, hback', ?_⟩
    rw [h_eq] at hpot_arena; simp only [treePot_some]
    omega

/-- Top-level specification of `PersTreeState.delete`: preserves `PersStateWF`, removes `key`
from `liveLeaves`, preserves backward immutability of all past versions `v ≤ st.curVer`, and
satisfies `Δarena.size + Δ(arenaPot + 2 * treePot) ≤ 7`. -/
theorem PersTreeState.delete_spec {st : PersTreeState} {key : ℝ}
    (hst : PersStateWF st)
    (hpres : ∃ l ∈ liveLeaves st.tree?, l.2.1 = key) :
    let st' := st.delete key
    PersStateWF st' ∧
    st'.curVer = st.curVer + 1 ∧
    st.arena.size ≤ st'.arena.size ∧
    liveLeaves st'.tree? = removeLeafByKey key (liveLeaves st.tree?) ∧
    (∀ p < st.arena.size, ∀ v ≤ st.curVer,
      (st'.arena.node p).readPayload v = (st.arena.node p).readPayload v) ∧
    st'.arena.size + arenaPot st'.tree? st'.arena st'.physOf + 2 * treePot st'.tree? ≤
      st.arena.size + arenaPot st.tree? st.arena st.physOf + 2 * treePot st.tree? + 7 := by
  classical
  cases ht_eq : st.tree? with
  | none =>
    simp [ht_eq] at hpres
  | some t =>
    have hst' := hst
    rcases hst' with ⟨hst_wf, hst_ids, hst_dom, _, hst_inj, hst_arena, _⟩
    rw [ht_eq] at hst_wf hst_ids
    rcases hst_wf with ⟨h, ht_wf⟩
    have hpres' : ∃ l ∈ t.leaves, l.2.1 = key := by simpa [ht_eq] using hpres
    have hbt := btreeDelete_spec (t := t) (h := h) (key := key) (nextId := st.nextId)
      ht_wf hst_ids hpres'
    rw [PersTreeState.delete_eq]; dsimp only
    rw [ht_eq]
    rcases hres : btreeDelete (some t) key st.nextId with ⟨t'?, nextId'⟩
    rw [hres] at hbt
    rcases hbt with ⟨ht'?_wf, hleaves', hle_id, ht'?_ids, hsub', M, hM_eq, hpot_bt⟩
    cases t'? with
    | none =>
      dsimp only
      refine ⟨⟨trivial, trivial,
        fun lid p hp ↦ ⟨lt_of_lt_of_le (hst_dom lid p hp).1 hle_id, (hst_dom lid p hp).2⟩,
        fun _ hl ↦ by simp at hl, hst_inj, hst_arena.mono (Nat.le_succ _), trivial⟩,
        rfl, le_rfl, by simpa [ht_eq] using hleaves', fun _ _ _ _ ↦ rfl, ?_⟩
      simp only [arenaPot_eq, liveIds_none, List.map_nil, List.sum_nil, treePot_none]
      omega
    | some t' =>
      dsimp only at ht'?_wf hleaves' ht'?_ids hsub' hM_eq hpot_bt ⊢
      rcases ht'?_wf with ⟨h', ht'_wf⟩
      rcases prevPairsFrom_removeLeafByKey key (liveLeaves st.tree?) none with ⟨w?, hw?⟩
      have hsync := syncFull_update_spec (w? := w?) hst ht'_wf ht'?_ids hle_id
        (by simpa [ht_eq] using hsub')
        (by rw [ht_eq]; exact hM_eq)
        (fun e he _ ↦ by
          rw [ht_eq, liveLeaves_some]
          exact mem_removeLeafByKey (hleaves' ▸ he))
        (fun x hx ↦ by
          have hx' : x ∈ prevPairsFrom none (removeLeafByKey key (liveLeaves st.tree?)) := by
            simpa [ht_eq, hleaves'] using hx
          rcases hw? x hx' with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2))
      dsimp only at hsync
      rcases hfull : syncFull (st.curVer + 1) t' st.arena st.physOf with ⟨a', phys'⟩
      dsimp only
      rw [hfull] at hsync
      dsimp only at hsync
      rcases hsync with ⟨hwf', hsz', hback', hpot_arena⟩
      refine ⟨hwf', rfl, hsz', by simpa [ht_eq] using hleaves', hback', ?_⟩
      rw [ht_eq] at hpot_arena; simp only [treePot_some]
      omega

/-! ### Part 3: Snapshot search correctness (`searchArena_spec`) -/

private theorem payloadRouteIdx_mkInternal {seps : List ℝ} {chs : List ℕ}
    (h2 : 2 ≤ chs.length) (h5 : chs.length ≤ 5) (hlen : seps.length + 1 = chs.length) (x : ℝ) :
    payloadRouteIdx (NodePayload.mkInternal seps chs) x = routeIdx seps x := by
  classical
  rcases hs : seps with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩⟩
  · simp [hs] at hlen; omega
  · have hc : chs.length = 2 := by simp [hs] at hlen; omega
    by_cases h0 : x < s0
    · rw [payloadRouteIdx_eq_zero (by simp [hc]) (by simpa), routeIdx_cons_of_lt h0]
    · have h0' : s0 ≤ x := not_lt.mp h0
      rw [payloadRouteIdx_eq_last (by simp [hc, h0]) (by simp [hc]) (by simp [hc]) (by simp [hc]),
        routeIdx_cons_of_le h0', routeIdx_nil]; simp [hc]
  · have hc : chs.length = 3 := by simp [hs] at hlen; omega
    by_cases h0 : x < s0
    · rw [payloadRouteIdx_eq_zero (by simp [hc]) (by simpa), routeIdx_cons_of_lt h0]
    · have h0' : s0 ≤ x := not_lt.mp h0
      by_cases h1 : x < s1
      · rw [payloadRouteIdx_eq_one (by simp [hc]) (by simpa) (by simpa),
          routeIdx_cons_of_le h0', routeIdx_cons_of_lt h1]
      · have h1' : s1 ≤ x := not_lt.mp h1
        rw [payloadRouteIdx_eq_last (by simp [hc, h0]) (by simp [hc, h1]) (by simp [hc])
          (by simp [hc]), routeIdx_cons_of_le h0', routeIdx_cons_of_le h1', routeIdx_nil]
        simp [hc]
  · have hc : chs.length = 4 := by simp [hs] at hlen; omega
    by_cases h0 : x < s0
    · rw [payloadRouteIdx_eq_zero (by simp [hc]) (by simpa), routeIdx_cons_of_lt h0]
    · have h0' : s0 ≤ x := not_lt.mp h0
      by_cases h1 : x < s1
      · rw [payloadRouteIdx_eq_one (by simp [hc]) (by simpa) (by simpa),
          routeIdx_cons_of_le h0', routeIdx_cons_of_lt h1]
      · have h1' : s1 ≤ x := not_lt.mp h1
        by_cases h2' : x < s2
        · rw [payloadRouteIdx_eq_two (by simp [hc]) (by simpa) (by simpa) (by simpa),
            routeIdx_cons_of_le h0', routeIdx_cons_of_le h1', routeIdx_cons_of_lt h2']
        · have h2'' : s2 ≤ x := not_lt.mp h2'
          rw [payloadRouteIdx_eq_last (by simp [hc, h0]) (by simp [hc, h1]) (by simp [hc, h2'])
            (by simp [hc]), routeIdx_cons_of_le h0', routeIdx_cons_of_le h1',
            routeIdx_cons_of_le h2'', routeIdx_nil]
          simp [hc]
  · have hc : chs.length = 5 := by simp [hs] at hlen; omega
    by_cases h0 : x < s0
    · rw [payloadRouteIdx_eq_zero (by simp [hc]) (by simpa), routeIdx_cons_of_lt h0]
    · have h0' : s0 ≤ x := not_lt.mp h0
      by_cases h1 : x < s1
      · rw [payloadRouteIdx_eq_one (by simp [hc]) (by simpa) (by simpa),
          routeIdx_cons_of_le h0', routeIdx_cons_of_lt h1]
      · have h1' : s1 ≤ x := not_lt.mp h1
        by_cases h2' : x < s2
        · rw [payloadRouteIdx_eq_two (by simp [hc]) (by simpa) (by simpa) (by simpa),
            routeIdx_cons_of_le h0', routeIdx_cons_of_le h1', routeIdx_cons_of_lt h2']
        · have h2'' : s2 ≤ x := not_lt.mp h2'
          by_cases h3 : x < s3
          · rw [payloadRouteIdx_eq_three (by simp [hc]) (by simpa) (by simpa) (by simpa)
              (by simpa), routeIdx_cons_of_le h0', routeIdx_cons_of_le h1',
              routeIdx_cons_of_le h2'', routeIdx_cons_of_lt h3]
          · have h3' : s3 ≤ x := not_lt.mp h3
            rw [payloadRouteIdx_eq_last (by simp [hc, h0]) (by simp [hc, h1]) (by simp [hc, h2'])
              (by simp [hc, h3]), routeIdx_cons_of_le h0', routeIdx_cons_of_le h1',
              routeIdx_cons_of_le h2'', routeIdx_cons_of_le h3', routeIdx_nil]
            simp [hc]
  · simp [hs] at hlen; omega

private theorem leavesSyncedAt_getElem {a : PersArena} {phys : ℕ → Option ℕ} {ver : ℕ}
    {L : List (ℕ × ℝ × ℕ)} {prevPhys? : Option ℕ}
    (hsync : LeavesSyncedAt a phys ver L prevPhys?)
    (idx : ℕ) (hidx : idx < L.length) :
    ∃ p, phys (L[idx]'hidx).1 = some p ∧ p < a.size ∧
      (a.node p).readPayload ver =
        NodePayload.mkLeaf (L[idx]'hidx).2.1 (L[idx]'hidx).2.2
          (match idx with
           | 0 => prevPhys?
           | idx' + 1 => phys (L[idx']'(by omega)).1) := by
  induction L generalizing idx prevPhys? with
  | nil => simp at hidx
  | cons hd tl ih =>
    rcases hd with ⟨hid, hk, hv⟩
    rcases hsync with ⟨p0, hp0, hp0_lt, hpay0, htl⟩
    cases idx with
    | zero => exact ⟨p0, hp0, hp0_lt, hpay0⟩
    | succ idx' =>
      have hrec := ih htl idx' (by simp at hidx; omega)
      cases idx' with
      | zero => simpa [hp0] using hrec
      | succ idx'' => simpa using hrec

private theorem searchArena_descend {aSnap aFinal : PersArena} {phys : ℕ → Option ℕ} {ver : ℕ}
    {t : BTree} {h : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ} {b : ℝ} {rootP : ℕ}
    (hwf : t.WF h lo hi)
    (hsync_tr : TreeSyncedAt aSnap phys ver t)
    (hagree : ∀ p < aSnap.size, (aFinal.node p).readPayload ver = (aSnap.node p).readPayload ver)
    (hroot : phys t.rootId = some rootP)
    (hleaf_phys : ∀ lid k v, (lid, k, v) ∈ t.leaves → ∃ p, phys lid = some p ∧ p < aSnap.size) :
    ∃ pLeaf, phys (t.routeLeaf b).1 = some pLeaf ∧ pLeaf < aSnap.size ∧
      searchArena aFinal rootP ver b (h + 1) = searchArena aFinal pLeaf ver b 1 := by
  classical
  induction h generalizing t lo hi rootP with
  | zero =>
    cases t with
    | node _ _ _ => exact hwf.elim
    | leaf lid k v =>
      rcases hleaf_phys lid k v (by simp) with ⟨pL, hpL, hpL_lt⟩
      have hEq : rootP = pL := Option.some.inj (hroot.symm.trans hpL)
      subst hEq
      exact ⟨rootP, by simpa using hpL, hpL_lt, rfl⟩
  | succ h' ih =>
    cases t with
    | leaf _ _ _ => exact hwf.elim
    | node nid seps cs =>
      rcases hwf with ⟨h2, h5, hlen, hcs⟩
      rw [treeSyncedAt_node_iff] at hsync_tr
      rcases hsync_tr with ⟨⟨p, hp, hplt, hpay⟩, hcs_sync⟩
      have hEq : rootP = p := Option.some.inj (hroot.symm.trans hp)
      subst hEq
      set j := routeIdx seps b
      have hj_le : j ≤ seps.length := routeIdx_le seps b
      have hj_lt : j < cs.length := by omega
      have hget : cs[j]? = some (cs[j]'hj_lt) := List.getElem?_eq_getElem hj_lt
      have hroute : (BTree.node nid seps cs).routeLeaf b = (cs[j]'hj_lt).routeLeaf b :=
        BTree.routeLeaf_node_of_lt hj_lt
      have hch_root : ∃ pC, phys (cs[j]'hj_lt).rootId = some pC := by
        cases hcj : cs[j]'hj_lt with
        | leaf lid k v =>
          have hmem : (lid, k, v) ∈ (BTree.node nid seps cs).leaves := by
            simp only [BTree.leaves_node, List.mem_flatMap]
            exact ⟨cs[j]'hj_lt, List.getElem_mem hj_lt, by simp [hcj]⟩
          rcases hleaf_phys lid k v hmem with ⟨pC, hpC, _⟩
          exact ⟨pC, hpC⟩
        | node cid cSeps cCs =>
          have hsc := hcs_sync (cs[j]'hj_lt) (List.getElem_mem hj_lt)
          rw [hcj, treeSyncedAt_node_iff] at hsc
          rcases hsc.1 with ⟨pC, hpC, _, _⟩
          exact ⟨pC, hpC⟩
      rcases hch_root with ⟨pC, hpC⟩
      have hread_root : (aFinal.node rootP).readPayload ver =
          NodePayload.mkInternal seps (cs.map fun c ↦ (phys c.rootId).getD 0) :=
        (hagree rootP hplt).trans hpay
      have hj_pay : payloadRouteIdx ((aFinal.node rootP).readPayload ver) b = j := by
        rw [hread_root]
        exact payloadRouteIdx_mkInternal (by simpa using h2) (by simpa using h5)
          (by simpa using hlen) b
      have hnextP : (if hj5 : j < 5 then
          ((aFinal.node rootP).readPayload ver).ch ⟨j, hj5⟩ else 0) = pC := by
        have hj5 : j < 5 := by omega
        simp only [hj5, ↓reduceDIte, hread_root, NodePayload.mkInternal_ch,
          List.getD_eq_getElem?_getD, List.getElem?_map, hget, Option.map_some, hpC,
          Option.getD_some]
      have hstep_eq : searchArena aFinal rootP ver b (h' + 2) =
          searchArena aFinal pC ver b (h' + 1) := by
        have hnotleaf : ((aFinal.node rootP).readPayload ver).isLeaf = false := by
          rw [hread_root]; rfl
        rw [searchArena_succ_internal hnotleaf]
        dsimp only
        simp only [hj_pay, hnextP]
      rw [hroute, hstep_eq]
      exact ih (hcs j hj_lt) (hcs_sync _ (List.getElem_mem hj_lt)) hpC
        (fun lid k v hmem ↦ hleaf_phys lid k v (by
          simp only [BTree.leaves_node, List.mem_flatMap]
          exact ⟨cs[j]'hj_lt, List.getElem_mem hj_lt, hmem⟩))

/-- Main query theorem for `PersArena`: querying any historical snapshot `(rootP, ver)` of a
well-formed `(2, 5)`-B+-tree `t` (`t.WF h ⊥ ⊤`) in ANY later arena `aFinal` that preserves
`readPayload · ver` returns the EXACT predecessor of `b` in `t.leaves` (maximum key `≤ b`),
or `none` iff every leaf in `t.leaves` has key `> b`. -/
theorem searchArena_spec {aSnap aFinal : PersArena} {phys : ℕ → Option ℕ} {ver : ℕ}
    {t : BTree} {h : ℕ} {rootP : ℕ} (b : ℝ)
    (hwf : t.WF h ⊥ ⊤)
    (hsync : SnapshotMatches aSnap phys ver t)
    (hagree : ∀ p < aSnap.size, (aFinal.node p).readPayload ver = (aSnap.node p).readPayload ver)
    (hroot : phys t.rootId = some rootP) :
    match searchArena aFinal rootP ver b (h + 1) with
    | none => ∀ e ∈ t.leaves, b < e.2.1
    | some (k, v) =>
        k ≤ b ∧
        (∃ lid, (lid, k, v) ∈ t.leaves) ∧
        ∀ e ∈ t.leaves, e.2.1 ≤ b → e.2.1 ≤ k := by
  classical
  have hleaf_phys :
      ∀ lid k v, (lid, k, v) ∈ t.leaves → ∃ p, phys lid = some p ∧ p < aSnap.size := by
    intro lid k v hmem
    rcases List.getElem_of_mem hmem with ⟨idx, hidx, hEq⟩
    rcases leavesSyncedAt_getElem hsync.1 idx hidx with ⟨p, hp, hplt, _⟩
    rw [hEq] at hp
    exact ⟨p, hp, hplt⟩
  rcases searchArena_descend (b := b) hwf hsync.2 hagree hroot hleaf_phys with
    ⟨pLeaf, hpLeaf, hpLeaf_lt, hdesc⟩
  rcases hwf.routeLeaf_spec b with ⟨idx, hidx, hidx_eq, hbefore, hafter⟩
  rcases leavesSyncedAt_getElem hsync.1 idx hidx with ⟨pIdx, hpIdx, hpIdx_lt, hpayIdx⟩
  have hp_eq : pLeaf = pIdx := by
    rw [hidx_eq] at hpIdx
    exact Option.some.inj (hpLeaf.symm.trans hpIdx)
  subst hp_eq
  have hread_leaf := (hagree pLeaf hpLeaf_lt).trans hpayIdx
  have hpw := List.pairwise_iff_getElem.mp hwf.leaves_pairwise_lt
  rw [hdesc]
  by_cases hle : (t.leaves[idx]'hidx).2.1 ≤ b
  · have hstep : searchArena aFinal pLeaf ver b 1 =
        some ((t.leaves[idx]'hidx).2.1, (t.leaves[idx]'hidx).2.2) := by
      have hs := searchArena_succ_leaf_of_le (a := aFinal) (currP := pLeaf) (ver := ver)
        (fuel := 0) (b := b) (by rw [hread_leaf]; simp) (by rw [hread_leaf]; simpa using hle)
      rw [hread_leaf] at hs; simpa using hs
    rw [hstep]
    refine ⟨hle, ⟨(t.leaves[idx]'hidx).1, List.getElem_mem hidx⟩, fun e he heb ↦ ?_⟩
    rcases List.getElem_of_mem he with ⟨i, hi, rfl⟩
    by_cases hilt : i < idx
    · exact le_of_lt (hpw i idx hi hidx hilt)
    · by_cases hieq : i = idx
      · subst hieq; exact le_rfl
      · exact absurd (hafter i hi (by omega)) (not_lt.mpr heb)
  · have hgt : b < (t.leaves[idx]'hidx).2.1 := lt_of_not_ge hle
    cases idx with
    | zero =>
      have hstep : searchArena aFinal pLeaf ver b 1 = none :=
        searchArena_succ_leaf_of_gt_noPrev (a := aFinal) (currP := pLeaf) (ver := ver)
          (fuel := 0) (b := b) (by rw [hread_leaf]; simp) (by rw [hread_leaf]; simpa using hle)
          (by rw [hread_leaf]; simp)
      rw [hstep]
      intro e he
      rcases List.getElem_of_mem he with ⟨i, hi, rfl⟩
      cases i with
      | zero => exact hgt
      | succ i' => exact hafter (i' + 1) hi (by omega)
    | succ idx' =>
      have hidx'_lt : idx' < t.leaves.length := by omega
      rcases leavesSyncedAt_getElem hsync.1 idx' hidx'_lt with ⟨pPrev, hpPrev, hpPrev_lt, hpayPrev⟩
      have hread_prev := (hagree pPrev hpPrev_lt).trans hpayPrev
      have hstep : searchArena aFinal pLeaf ver b 1 =
          some ((t.leaves[idx']'hidx'_lt).2.1, (t.leaves[idx']'hidx'_lt).2.2) := by
        have hs := searchArena_succ_leaf_of_gt_prev (a := aFinal) (currP := pLeaf) (ver := ver)
          (fuel := 0) (b := b) (by rw [hread_leaf]; simp) (by rw [hread_leaf]; simpa using hle)
          (by rw [hread_leaf]; simp [hpPrev])
        simp only [hread_leaf, NodePayload.mkLeaf_prevPhys, hpPrev, Option.getD_some, hread_prev,
          NodePayload.mkLeaf_key, NodePayload.mkLeaf_val] at hs
        exact hs
      rw [hstep]
      refine ⟨le_of_lt (hbefore idx' (by omega)),
        ⟨(t.leaves[idx']'hidx'_lt).1, List.getElem_mem hidx'_lt⟩, fun e he heb ↦ ?_⟩
      rcases List.getElem_of_mem he with ⟨i, hi, rfl⟩
      by_cases hilt : i < idx'
      · exact le_of_lt (hpw i idx' hi hidx'_lt hilt)
      · by_cases hieq : i = idx'
        · subst hieq; exact le_rfl
        · by_cases hieq1 : i = idx' + 1
          · subst hieq1; exact absurd hgt (not_lt.mpr heb)
          · exact absurd (hafter i hi (by omega)) (not_lt.mpr heb)

/-! ### Part 4: Empty state and batched operation replay (`applyOps_spec`) -/

/-- The initial empty `PersTreeState` is well-formed. -/
theorem PersTreeState.wf_empty : PersStateWF PersTreeState.empty :=
  persStateWF_empty

/-- An atomic persistent `(2, 5)`-B+-tree update operation. -/
inductive PersTreeOp where
  | insert (key : ℝ) (val : ℕ)
  | delete (key : ℝ)

/-- Apply one `PersTreeOp` to a `PersTreeState`. -/
@[expose] noncomputable def PersTreeState.applyOp (st : PersTreeState) :
    PersTreeOp → PersTreeState
  | .insert key val => st.insert key val
  | .delete key => st.delete key

/-- Apply a list of `PersTreeOp`s sequentially from left to right. -/
@[expose] noncomputable def PersTreeState.applyOps (st : PersTreeState)
    (ops : List PersTreeOp) : PersTreeState :=
  ops.foldl PersTreeState.applyOp st

@[simp] theorem PersTreeState.applyOps_nil (st : PersTreeState) :
    st.applyOps [] = st := rfl

@[simp] theorem PersTreeState.applyOps_cons (st : PersTreeState) (op : PersTreeOp)
    (rest : List PersTreeOp) :
    st.applyOps (op :: rest) = (st.applyOp op).applyOps rest := rfl

/-- Precondition for a single `PersTreeOp` on `st`. -/
@[expose] def PersTreeState.ValidOp (st : PersTreeState) : PersTreeOp → Prop
  | .insert key _ => ∀ l ∈ liveLeaves st.tree?, l.2.1 ≠ key
  | .delete key => ∃ l ∈ liveLeaves st.tree?, l.2.1 = key

/-- Inductive precondition for a sequence of operations starting from `st`. -/
@[expose] noncomputable def PersTreeState.ValidOps : PersTreeState → List PersTreeOp → Prop
  | _, [] => True
  | st, op :: rest => st.ValidOp op ∧ (st.applyOp op).ValidOps rest

/-- Exact membership characterization for `insertLeafSorted`. -/
theorem mem_insertLeafSorted_iff {x e : ℕ × ℝ × ℕ} {l : List (ℕ × ℝ × ℕ)} :
    e ∈ insertLeafSorted x l ↔ e = x ∨ e ∈ l := by
  classical
  induction l with
  | nil => simp
  | cons y ys ih =>
    by_cases hlt : x.2.1 < y.2.1
    · rw [insertLeafSorted_cons_of_lt hlt]; simp
    · rw [insertLeafSorted_cons_of_le (not_lt.mp hlt)]; simp only [List.mem_cons, ih]; tauto

/-- Exact membership characterization for `removeLeafByKey` when keys are pairwise distinct. -/
theorem mem_removeLeafByKey_iff {key : ℝ} {e : ℕ × ℝ × ℕ} {l : List (ℕ × ℝ × ℕ)}
    (hnd : l.Pairwise fun a b ↦ a.2.1 < b.2.1) :
    e ∈ removeLeafByKey key l ↔ e ∈ l ∧ e.2.1 ≠ key := by
  classical
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.pairwise_cons] at hnd
    by_cases heq : y.2.1 = key
    · rw [removeLeafByKey_cons_of_eq heq]
      constructor
      · intro hmem
        exact ⟨List.mem_cons_of_mem y hmem, ne_of_gt (heq ▸ hnd.1 e hmem)⟩
      · rintro ⟨hmem, hne⟩
        rcases List.mem_cons.mp hmem with rfl | hys
        · exact absurd heq hne
        · exact hys
    · rw [removeLeafByKey_cons_of_ne heq, List.mem_cons, ih hnd.2, List.mem_cons]
      constructor
      · rintro (rfl | ⟨hys, hne⟩)
        · exact ⟨Or.inl rfl, heq⟩
        · exact ⟨Or.inr hys, hne⟩
      · rintro ⟨rfl | hys, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hys, hne⟩

/-- Pairwise strict key ordering of `liveLeaves st.tree?` for any well-formed state. -/
theorem PersStateWF.liveLeaves_pairwise_lt {st : PersTreeState} (hst : PersStateWF st) :
    (liveLeaves st.tree?).Pairwise fun a b ↦ a.2.1 < b.2.1 := by
  rcases hst with ⟨hst_wf, _, _, _, _, _, _⟩
  cases ht : st.tree? with
  | none => simp
  | some t =>
    rw [ht] at hst_wf
    rcases hst_wf with ⟨h, hwf⟩
    simpa using hwf.leaves_pairwise_lt

/-- Exact specification of applying a single valid `PersTreeOp`. -/
theorem PersTreeState.applyOp_spec {st : PersTreeState} {op : PersTreeOp}
    (hst : PersStateWF st) (hval : st.ValidOp op) :
    let st' := st.applyOp op
    PersStateWF st' ∧
    st'.curVer = st.curVer + 1 ∧
    st.arena.size ≤ st'.arena.size ∧
    (∀ p < st.arena.size, ∀ v ≤ st.curVer,
      (st'.arena.node p).readPayload v = (st.arena.node p).readPayload v) ∧
    st'.arena.size + arenaPot st'.tree? st'.arena st'.physOf + 2 * treePot st'.tree? ≤
      st.arena.size + arenaPot st.tree? st.arena st.physOf + 2 * treePot st.tree? + 7 := by
  cases op with
  | insert key val =>
    have h := st.insert_spec (val := val) hst hval
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  | delete key =>
    have h := st.delete_spec hst hval
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Exact specification of applying a sequence of valid `PersTreeOp`s: preserves `PersStateWF`,
advances `curVer` by `ops.length`, preserves every historical payload for versions `≤ st.curVer`,
and allocates at most `7 * ops.length` amortized physical nodes. -/
theorem PersTreeState.applyOps_spec {st : PersTreeState} {ops : List PersTreeOp}
    (hst : PersStateWF st) (hval : st.ValidOps ops) :
    let st' := st.applyOps ops
    PersStateWF st' ∧
    st'.curVer = st.curVer + ops.length ∧
    st.arena.size ≤ st'.arena.size ∧
    (∀ p < st.arena.size, ∀ v ≤ st.curVer,
      (st'.arena.node p).readPayload v = (st.arena.node p).readPayload v) ∧
    st'.arena.size + arenaPot st'.tree? st'.arena st'.physOf + 2 * treePot st'.tree? ≤
      st.arena.size + arenaPot st.tree? st.arena st.physOf + 2 * treePot st.tree? +
        7 * ops.length := by
  induction ops generalizing st with
  | nil =>
    dsimp only [PersTreeState.applyOps, List.foldl_nil, List.length_nil]
    exact ⟨hst, by omega, le_rfl, fun _ _ _ _ ↦ rfl, by omega⟩
  | cons op rest ih =>
    rcases hval with ⟨hop, hrest⟩
    have h1 := st.applyOp_spec hst hop
    have h2 := ih h1.1 hrest
    simp only [PersTreeState.applyOps, List.foldl_cons, List.length_cons] at h2 ⊢
    refine ⟨h2.1, by omega, le_trans h1.2.2.1 h2.2.2.1, ?_, ?_⟩
    · intro p hp v hv
      have hp1 : p < (st.applyOp op).arena.size := lt_of_lt_of_le hp h1.2.2.1
      have hv1 : v ≤ (st.applyOp op).curVer := by omega
      exact (h2.2.2.2.1 p hp1 v hv1).trans (h1.2.2.2.1 p hp v hv)
    · omega

/-- Splitting `applyOps` across `ops₁ ++ ops₂`. -/
theorem PersTreeState.applyOps_append (st : PersTreeState) (ops₁ ops₂ : List PersTreeOp) :
    st.applyOps (ops₁ ++ ops₂) = (st.applyOps ops₁).applyOps ops₂ := by
  simp [PersTreeState.applyOps, List.foldl_append]

/-- Splitting `ValidOps` across `ops₁ ++ ops₂`. -/
theorem PersTreeState.validOps_append {st : PersTreeState} {ops₁ ops₂ : List PersTreeOp} :
    st.ValidOps (ops₁ ++ ops₂) ↔ st.ValidOps ops₁ ∧ (st.applyOps ops₁).ValidOps ops₂ := by
  induction ops₁ generalizing st with
  | nil => simp [PersTreeState.ValidOps]
  | cons op rest ih =>
    simp only [List.cons_append, PersTreeState.ValidOps]
    rw [ih, and_assoc]
    rfl

end Papers.arxiv_2502_17600
