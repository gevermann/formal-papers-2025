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

public import Papers.arxiv_2502_17600.PersistentBTree

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Insertion Specification for `(2, 5)`-B+-Tree (`arXiv:2502.17600`, Section 4)

This module proves `BTree.insertAux_spec` and `btreeInsert_spec`: inserting a fresh key into a
well-formed `(2, 5)`-B+-tree preserves `(2, 5)`-well-formedness, sorted leaf order, ID freshness,
and satisfies the exact `O(1)` amortized node-creation + internal-node-modification bound
`(nextId' - nextId) + M.card + 2 * pot' ≤ 2 * pot + 6`.
-/

public section

namespace Papers.arxiv_2502_17600

/-- Main specification of `BTree.insertAux`: preserves `(2, 5)`-WF, sorted leaf list, ID freshness,
and satisfies the exact amortized node-modification + potential bound. -/
theorem BTree.insertAux_spec {t : BTree} {h : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {key : ℝ} {val nextId : ℕ}
    (hwf : t.WF h lo hi) (hids : t.IdsWF nextId)
    (hlo : lo ≤ (key : WithBot ℝ)) (hhi : (key : WithTop ℝ) < hi)
    (hfresh : ∀ l ∈ t.leaves, l.2.1 ≠ key) :
    match t.insertAux key val nextId with
    | .same t' nextId' =>
        t'.WF h lo hi ∧
        t'.rootId = t.rootId ∧
        t'.leaves = insertLeafSorted (nextId, key, val) t.leaves ∧
        nextId < nextId' ∧
        t'.IdsWF nextId' ∧
        (∀ lid ∈ t'.idList, lid ∈ t.idList ∨ nextId ≤ lid) ∧
        ∃ M : Finset ℕ,
          (∀ lid ∈ t.idList, lid ∉ M → t'.internalNodeAt lid = t.internalNodeAt lid) ∧
          (nextId' - nextId) + M.card + 2 * t'.potential ≤ 2 * t.potential + 5
    | .split l sep r nextId' =>
        l.WF h lo (sep : WithTop ℝ) ∧
        r.WF h (sep : WithBot ℝ) hi ∧
        l.leaves ++ r.leaves = insertLeafSorted (nextId, key, val) t.leaves ∧
        nextId < nextId' ∧
        l.IdsWF nextId' ∧
        r.IdsWF nextId' ∧
        List.Disjoint l.idList r.idList ∧
        (∀ lid, lid ∈ l.idList ∨ lid ∈ r.idList → lid ∈ t.idList ∨ nextId ≤ lid) ∧
        ∃ M : Finset ℕ,
          (∀ lid ∈ t.idList, lid ∉ M →
            (match l.internalNodeAt lid with | some x => some x | none => r.internalNodeAt lid) =
              t.internalNodeAt lid) ∧
          (nextId' - nextId) + M.card + 2 * (l.potential + r.potential) ≤ 2 * t.potential + 1 := by
  classical
  induction h generalizing t lo hi nextId with
  | zero =>
    cases t with
    | node _ _ _ => exact hwf.elim
    | leaf nid k v =>
      have hne : k ≠ key := hfresh (nid, k, v) (by simp)
      have hid_lt : nid < nextId := hids.2 nid (by simp)
      by_cases hlt : key < k
      · rw [BTree.insertAux_leaf_of_lt hlt]
        refine ⟨⟨hlo, WithTop.coe_lt_coe.mpr hlt⟩, ⟨le_rfl, hwf.2⟩,
          by simp [insertLeafSorted_cons_of_lt (e := (nextId, key, val)) (x := (nid, k, v)) hlt],
          by omega,
          ⟨by simp, fun lid hl ↦ by simp at hl; omega⟩,
          ⟨by simp, fun lid hl ↦ by simp at hl; omega⟩,
          fun lid h1 h2 ↦ by simp at h1 h2; omega,
          fun lid h ↦ by simp at h ⊢; omega,
          ∅, fun lid _ _ ↦ by simp, by simp⟩
      · have hgt : k < key := lt_of_le_of_ne (not_lt.mp hlt) hne
        rw [BTree.insertAux_leaf_of_le (le_of_lt hgt)]
        refine ⟨⟨hwf.1, WithTop.coe_lt_coe.mpr hgt⟩, ⟨le_rfl, hhi⟩,
          by simp [insertLeafSorted_cons_of_le (e := (nextId, key, val)) (x := (nid, k, v))
            (le_of_lt hgt)], by omega,
          ⟨by simp, fun lid hl ↦ by simp at hl; omega⟩,
          ⟨by simp, fun lid hl ↦ by simp at hl; omega⟩,
          fun lid h1 h2 ↦ by simp at h1 h2; omega,
          fun lid h ↦ by simp at h ⊢; omega,
          ∅, fun lid _ _ ↦ by simp, by simp⟩
  | succ h' ih =>
    cases t with
    | leaf _ _ _ => exact hwf.elim
    | node nid seps cs =>
      rcases hwf with ⟨h2, h5, hlen, hcs⟩
      set j := routeIdx seps key
      have hj_le : j ≤ seps.length := routeIdx_le seps key
      have hj_lt : j < cs.length := by omega
      have hget : cs[j]? = some (cs[j]'hj_lt) := List.getElem?_eq_getElem hj_lt
      have hc_lo : childLo lo seps j ≤ (key : WithBot ℝ) := by
        cases hj0 : j with
        | zero => simpa using hlo
        | succ j' =>
          have hj' : j' < seps.length := by omega
          simp only [childLo_succ, List.getElem?_eq_getElem hj']
          exact WithBot.coe_le_coe.mpr ((routeIdx_spec seps key).1 j' (by omega))
      have hc_hi : (key : WithTop ℝ) < childHi hi seps j := by
        by_cases hj_s : j < seps.length
        · simp only [childHi_eq, List.getElem?_eq_getElem hj_s]
          exact WithTop.coe_lt_coe.mpr ((routeIdx_spec seps key).2 hj_s)
        · have hnone : seps[j]? = none := List.getElem?_eq_none (by omega)
          simpa [childHi_eq, hnone] using hhi
      have hc_ids : (cs[j]'hj_lt).IdsWF nextId := by
        rcases hids with ⟨hn, hlt⟩
        simp only [BTree.idList_node, List.nodup_cons, List.nodup_flatMap] at hn
        refine ⟨hn.2.1 _ (List.getElem_mem hj_lt), fun lid hl ↦ hlt lid ?_⟩
        simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨cs[j]'hj_lt, List.getElem_mem hj_lt, hl⟩
      have hc_fresh : ∀ l ∈ (cs[j]'hj_lt).leaves, l.2.1 ≠ key := fun l hl ↦
        hfresh l (by
          simp only [BTree.leaves_node, List.mem_flatMap]
          exact ⟨cs[j]'hj_lt, List.getElem_mem hj_lt, hl⟩)
      have hsplit_cs : cs = cs.take j ++ cs[j]'hj_lt :: cs.drop (j + 1) := by
        conv_lhs => rw [← List.take_append_drop j cs, List.drop_eq_getElem_cons hj_lt]
      have hpre_le : ∀ x ∈ (cs.take j).flatMap BTree.leaves, x.2.1 ≤ key := by
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨c, hc_take, hx_c⟩
        rcases List.getElem_of_mem hc_take with ⟨r, hr, rfl⟩
        have hr_j : r < j := by rw [List.length_take] at hr; omega
        have hr_cs : r < cs.length := by omega
        rw [List.getElem_take] at hx_c
        have hr_sep : r < seps.length := by omega
        have h1 := ((hcs r hr_cs).mem_leaves_bounds hx_c).2
        simp only [childHi_eq, List.getElem?_eq_getElem hr_sep] at h1
        exact le_of_lt (lt_of_lt_of_le (WithTop.coe_lt_coe.mp h1)
          ((routeIdx_spec seps key).1 r hr_j))
      have hpost_gt : ∀ x ∈ (cs.drop (j + 1)).flatMap BTree.leaves, key < x.2.1 := by
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨c, hc_drop, hx_c⟩
        rcases List.getElem_of_mem hc_drop with ⟨r, hr, rfl⟩
        have hr_cs : j + 1 + r < cs.length := by rw [List.length_drop] at hr; omega
        rw [List.getElem_drop] at hx_c
        have hj_sep : j < seps.length := by omega
        have hjr_sep : j + r < seps.length := by omega
        have h1 := ((hcs (j + 1 + r) hr_cs).mem_leaves_bounds hx_c).1
        have hlo1 : childLo lo seps (j + 1 + r) = (seps[j + r]'hjr_sep : WithBot ℝ) := by
          have : j + 1 + r = (j + r) + 1 := by omega
          rw [this]; simp [List.getElem?_eq_getElem hjr_sep]
        rw [hlo1] at h1
        have hx_ge : seps[j + r]'hjr_sep ≤ x.2.1 := WithBot.coe_le_coe.mp h1
        have hstep : ∀ q : ℕ, (hq : j + q < seps.length) →
            seps[j]'hj_sep ≤ seps[j + q]'hq := by
          intro q
          induction q with
          | zero => intro _; simp
          | succ q' ihq =>
            intro hq
            have hprev := ihq (by omega)
            have hwf_m := hcs (j + q' + 1) (by omega)
            have hm_pos : 0 < (cs[j + q' + 1]'(by omega)).leaves.length :=
              lt_of_lt_of_le (Nat.two_pow_pos h') hwf_m.pow_two_le_leaves_length
            rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hm_pos) with
              ⟨⟨_, km, _⟩, hkm⟩
            have ⟨hkm1, hkm2⟩ := hwf_m.mem_leaves_bounds hkm
            simp only [childLo_succ, childHi_eq,
              List.getElem?_eq_getElem (by omega : j + q' < seps.length),
              List.getElem?_eq_getElem (by omega : j + q' + 1 < seps.length)] at hkm1 hkm2
            exact le_trans hprev (le_of_lt (lt_of_le_of_lt
              (WithBot.coe_le_coe.mp hkm1) (WithTop.coe_lt_coe.mp hkm2)))
        exact lt_of_lt_of_le ((routeIdx_spec seps key).2 hj_sep) (le_trans (hstep r hjr_sep) hx_ge)
      have hleaves_ins : ∀ (mid' : List (ℕ × ℝ × ℕ)),
          mid' = insertLeafSorted (nextId, key, val) (cs[j]'hj_lt).leaves →
          (cs.take j).flatMap BTree.leaves ++ mid' ++ (cs.drop (j + 1)).flatMap BTree.leaves =
            insertLeafSorted (nextId, key, val) (BTree.node nid seps cs).leaves := by
        intro mid' hmid'
        have hnode_leaves : (BTree.node nid seps cs).leaves =
            (cs.take j).flatMap BTree.leaves ++
              ((cs[j]'hj_lt).leaves ++ (cs.drop (j + 1)).flatMap BTree.leaves) := by
          have h1 := congrArg (List.flatMap BTree.leaves) hsplit_cs
          simp only [List.flatMap_append, List.flatMap_cons] at h1
          simpa using h1
        rw [hnode_leaves, insertLeafSorted_append_right hpre_le,
          insertLeafSorted_append_left hpost_gt, hmid', List.append_assoc]
      have hrec := ih (hcs j hj_lt) hc_ids hc_lo hc_hi hc_fresh
      have hins_eq : (BTree.node nid seps cs).insertAux key val nextId =
          match (cs[j]'hj_lt).insertAux key val nextId with
          | .same c' nextId' => .same (.node nid seps (cs.set j c')) nextId'
          | .split cL sNew cR nextId' =>
            let seps' := seps.take j ++ sNew :: seps.drop j
            let cs' := cs.take j ++ cL :: cR :: cs.drop (j + 1)
            if cs'.length ≤ 5 then .same (.node nid seps' cs') nextId'
            else
              .split (.node nid (seps'.take 2) (cs'.take 3)) (seps'.getD 2 0)
                (.node nextId' (seps'.drop 3) (cs'.drop 3)) (nextId' + 1) :=
        BTree.insertAux_node_of_lt hj_lt
      rw [hins_eq]
      cases hres : (cs[j]'hj_lt).insertAux key val nextId with
      | same c' nextId' =>
        rw [hres] at hrec
        rcases hrec with ⟨hc'_wf, hc'_root, hc'_leaves, hlt_id, hc'_ids, hc'_sub, M, hM_eq, hM_pot⟩
        have hset_wf := childrenWF_set ⟨hlen, hcs⟩ hj_lt hc'_wf
        have ⟨hids', hsub'⟩ := idList_nodup_set hids (le_of_lt hlt_id) hj_lt hc'_ids hc'_sub
        have hset_split : cs.set j c' = cs.take j ++ c' :: cs.drop (j + 1) := by
          rw [List.set_eq_take_append_cons_drop, ite_eq_left hj_lt]
        have hleaves' : (BTree.node nid seps (cs.set j c')).leaves =
            insertLeafSorted (nextId, key, val) (BTree.node nid seps cs).leaves := by
          have h1 : (BTree.node nid seps (cs.set j c')).leaves =
              (cs.take j).flatMap BTree.leaves ++ c'.leaves ++
                (cs.drop (j + 1)).flatMap BTree.leaves := by
            simp only [BTree.leaves_node, hset_split, List.flatMap_append, List.flatMap_cons,
              List.append_assoc]
          rw [h1, hleaves_ins c'.leaves hc'_leaves]
        have hpot : (BTree.node nid seps (cs.set j c')).potential + (cs[j]'hj_lt).potential =
            (BTree.node nid seps cs).potential + c'.potential := by
          simp only [BTree.potential_node, List.length_set]
          have := sum_map_set cs BTree.potential j hj_lt c'
          omega
        refine ⟨⟨by simpa using h2, by simpa using h5, hset_wf.1, hset_wf.2⟩, rfl,
          hleaves', hlt_id, hids', hsub', M, ?_, by omega⟩
        intro lid hlid hnotM
        simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap] at hlid
        rcases hlid with rfl | ⟨c, hc_mem, hlid_c⟩
        · rw [BTree.internalNodeAt_node, BTree.internalNodeAt_node, ite_eq_left rfl,
            ite_eq_left rfl]
          congr 1; simp only [LogicalNode.internal.injEq, List.length_set, true_and]
          funext idx
          by_cases hidx : idx.val = j
          · simp [hidx, List.getElem?_set_self hj_lt, List.getElem?_eq_getElem hj_lt, hc'_root]
          · simp [List.getElem?_set_ne (Ne.symm hidx)]
        · rcases List.getElem_of_mem hc_mem with ⟨i, hi, rfl⟩
          have h1 := BTree.internalNodeAt_node_child hids.1 hi hlid_c
          by_cases hij : i = j
          · subst hij
            have hmem' : lid ∈ c'.idList ∨ lid ∉ c'.idList := em _
            rw [h1]
            rcases hmem' with hm | hnm
            · have hi' : j < (cs.set j c').length := by simpa using hi
              have h2' := BTree.internalNodeAt_node_child hids'.1 hi'
                (by simpa [List.getElem_set_self] using hm)
              rw [h2', List.getElem_set_self]
              exact hM_eq lid hlid_c hnotM
            · have hnone1 : c'.internalNodeAt lid = none :=
                c'.internalNodeAt_eq_none_of_not_mem hnm
              have hnone2 : (BTree.node nid seps (cs.set j c')).internalNodeAt lid = none := by
                apply BTree.internalNodeAt_eq_none_of_not_mem
                intro hmem_new
                simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap] at hmem_new
                rcases hmem_new with rfl | ⟨x, hx, hlx⟩
                · have hn1 := hids.1
                  simp only [BTree.idList_node, List.nodup_cons, List.mem_flatMap] at hn1
                  exact hn1.1 ⟨cs[j]'hi, List.getElem_mem hi, hlid_c⟩
                · rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
                  have hk_cs : k < cs.length := by simpa using hk
                  by_cases hki : k = j
                  · subst hki; rw [List.getElem_set_self] at hlx; exact hnm hlx
                  · rw [List.getElem_set_ne (Ne.symm hki)] at hlx
                    have hn1 := hids.1; rw [BTree.idList_node, List.nodup_cons] at hn1
                    have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hn1.2).2
                    rcases lt_or_gt_of_ne hki with hlt' | hgt'
                    · exact hpw k j hk_cs hi hlt' hlx hlid_c
                    · exact hpw j k hi hk_cs hgt' hlid_c hlx
              rw [hnone2, ← hnone1, hM_eq lid hlid_c hnotM]
          · have hi' : i < (cs.set j c').length := by simpa using hi
            have h2' := BTree.internalNodeAt_node_child hids'.1 hi'
              (by simpa [List.getElem_set_ne (Ne.symm hij)] using hlid_c)
            rw [h1, h2', List.getElem_set_ne (Ne.symm hij)]
      | split cL sNew cR nextId' =>
        rw [hres] at hrec
        rcases hrec with ⟨hL_wf, hR_wf, hLR_leaves, hlt_id, hL_ids, hR_ids, hLR_disj,
          hLR_sub, M, hM_eq, hM_pot⟩
        set seps' := seps.take j ++ sNew :: seps.drop j
        set cs' := cs.take j ++ cL :: cR :: cs.drop (j + 1)
        have hcs'_len : cs'.length = cs.length + 1 := by
          simp [cs', Nat.min_eq_left (le_of_lt hj_lt)]; omega
        have hwf' := childrenWF_insertSplit ⟨hlen, hcs⟩ hj_lt hL_wf hR_wf
        have ⟨hnodup_all, hlt_all, hsub_all⟩ :=
          flatMap_idList_nodup_split hids (le_of_lt hlt_id) hj_lt hL_ids hR_ids hLR_disj hLR_sub
        have hleaves_cs' : cs'.flatMap BTree.leaves =
            insertLeafSorted (nextId, key, val) (BTree.node nid seps cs).leaves := by
          have h1 : cs'.flatMap BTree.leaves =
              (cs.take j).flatMap BTree.leaves ++ (cL.leaves ++ cR.leaves) ++
                (cs.drop (j + 1)).flatMap BTree.leaves := by
            simp [cs', List.append_assoc]
          rw [h1, hleaves_ins (cL.leaves ++ cR.leaves) hLR_leaves]
        have hsum_pot : (cs'.map BTree.potential).sum + (cs[j]'hj_lt).potential =
            (cs.map BTree.potential).sum + cL.potential + cR.potential :=
          sum_map_insertSplit cs BTree.potential j hj_lt cL cR
        have hfind_cs' : ∀ (lid : ℕ), lid ∈ (BTree.node nid seps cs).idList → lid ≠ nid → lid ∉ M →
            (cs'.attach.findSome? fun ⟨c, _⟩ ↦ c.internalNodeAt lid) =
              (BTree.node nid seps cs).internalNodeAt lid := by
          intro lid hlid hne hnotM
          simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap] at hlid
          rcases hlid with rfl | ⟨c, hc_mem, hlid_c⟩
          · exact absurd rfl hne
          · rcases List.getElem_of_mem hc_mem with ⟨i, hi, rfl⟩
            rw [BTree.internalNodeAt_node_child hids.1 hi hlid_c]
            have hfm_nd : (cs'.flatMap BTree.idList).Nodup := (List.nodup_cons.mp hnodup_all).2
            have hpw := List.nodup_flatMap.mp hfm_nd
            have hpw2 := List.pairwise_iff_getElem.mp hpw.2
            have huniq_at : ∀ (k : ℕ) (hk : k < cs'.length), lid ∈ (cs'[k]'hk).idList →
                (cs'.attach.findSome? fun ⟨x, _⟩ ↦ x.internalNodeAt lid) =
                  (cs'[k]'hk).internalNodeAt lid := by
              intro k hk hlid_k
              have hk' : k < cs'.attach.length := by simpa using hk
              have hres' := list_findSome?_eq_of_unique cs'.attach
                (fun x ↦ x.1.internalNodeAt lid) k hk' (fun a ha hak ↦ by
                  have ha' : a < cs'.length := by simpa using ha
                  have hget' : (cs'.attach[a]'ha).1 = cs'[a]'ha' := by simp
                  rw [hget']
                  apply BTree.internalNodeAt_eq_none_of_not_mem
                  intro hma
                  rcases lt_or_gt_of_ne hak with hlt' | hgt'
                  · exact hpw2 a k ha' hk hlt' hma hlid_k
                  · exact hpw2 k a hk ha' hgt' hlid_k hma)
              rw [hres']; simp
            by_cases hij : i < j
            · have hi' : i < cs'.length := by omega
              have hget' : cs'[i]'hi' = cs[i]'hi := by
                dsimp only [cs']; rw [List.getElem_append_left (by simp; omega), List.getElem_take]
              rw [huniq_at i hi' (hget' ▸ hlid_c), hget']
            · by_cases heq : i = j
              · subst heq
                have htake_len : (cs.take j).length = j := List.length_take_of_le (le_of_lt hi)
                have hiL : j < cs'.length := by omega
                have hiR : j + 1 < cs'.length := by omega
                have hgetL : cs'[j]'hiL = cL := by
                  simp only [cs', List.getElem_append_right (by omega : (cs.take j).length ≤ j),
                    htake_len, Nat.sub_self, List.getElem_cons_zero]
                have hgetR : cs'[j + 1]'hiR = cR := by
                  simp only [cs',
                    List.getElem_append_right (by omega : (cs.take j).length ≤ j + 1),
                    htake_len, Nat.add_sub_cancel_left, List.getElem_cons_succ,
                    List.getElem_cons_zero]
                by_cases hL_mem : lid ∈ cL.idList
                · rw [huniq_at j hiL (hgetL ▸ hL_mem), hgetL, ← hM_eq lid hlid_c hnotM]
                  cases hcL : cL.internalNodeAt lid with
                  | some _ => rfl
                  | none =>
                    have hR_not : lid ∉ cR.idList := fun h ↦ hLR_disj hL_mem h
                    rw [cR.internalNodeAt_eq_none_of_not_mem hR_not]
                · by_cases hR_mem : lid ∈ cR.idList
                  · rw [huniq_at (j + 1) hiR (hgetR ▸ hR_mem), hgetR, ← hM_eq lid hlid_c hnotM,
                      cL.internalNodeAt_eq_none_of_not_mem hL_mem]
                  · have hnone_all :
                        (cs'.attach.findSome? fun ⟨x, _⟩ ↦ x.internalNodeAt lid) = none := by
                      rw [List.findSome?_eq_none_iff]
                      intro ⟨x, hx⟩ _
                      apply BTree.internalNodeAt_eq_none_of_not_mem
                      intro hlx
                      rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
                      by_cases hkL : k < j
                      · have hgetk : cs'[k]'hk = cs[k]'(by omega) := by
                          dsimp only [cs']
                          rw [List.getElem_append_left (by omega), List.getElem_take]
                        rw [hgetk] at hlx
                        have hn1 := hids.1; rw [BTree.idList_node, List.nodup_cons] at hn1
                        have hpw0 := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hn1.2).2
                        exact hpw0 k j (by omega) hi hkL hlx hlid_c
                      · by_cases hkeq : k = j
                        · subst hkeq; rw [hgetL] at hlx; exact hL_mem hlx
                        · by_cases hkeq1 : k = j + 1
                          · subst hkeq1; rw [hgetR] at hlx; exact hR_mem hlx
                          · have hgetk : cs'[k]'hk = cs[k - 1]'(by omega) := by
                              simp only [cs',
                                List.getElem_append_right (by omega : (cs.take j).length ≤ k),
                                htake_len]
                              rcases Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0) with
                                ⟨r, hr⟩
                              rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨q, hq⟩
                              have hq_eq : q = k - j - 2 := by omega
                              have hdrop : (cs.drop (j + 1))[q]'(by simp; omega) =
                                  cs[k - 1]'(by omega) := by
                                rw [List.getElem_drop]; congr 1; omega
                              simpa [hr, hq] using hdrop
                            rw [hgetk] at hlx
                            have hn1 := hids.1; rw [BTree.idList_node, List.nodup_cons] at hn1
                            have hpw0 :=
                              List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hn1.2).2
                            exact hpw0 j (k - 1) hi (by omega) (by omega) hlid_c hlx
                    rw [hnone_all, ← hM_eq lid hlid_c hnotM,
                      cL.internalNodeAt_eq_none_of_not_mem hL_mem,
                      cR.internalNodeAt_eq_none_of_not_mem hR_mem]
              · have hgt : j < i := by omega
                have hi' : i + 1 < cs'.length := by omega
                have htake_len : (cs.take j).length = j := List.length_take_of_le (le_of_lt hj_lt)
                have hget' : cs'[i + 1]'hi' = cs[i]'hi := by
                  simp only [cs',
                    List.getElem_append_right (by omega : (cs.take j).length ≤ i + 1), htake_len]
                  rcases Nat.exists_eq_succ_of_ne_zero (by omega : i + 1 - j ≠ 0) with ⟨r, hr⟩
                  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨q, hq⟩
                  have hq_eq : q = i - j - 1 := by omega
                  have hdrop : (cs.drop (j + 1))[q]'(by simp; omega) = cs[i]'hi := by
                    rw [List.getElem_drop]; congr 1; omega
                  simpa [hr, hq] using hdrop
                rw [huniq_at (i + 1) hi' (hget' ▸ hlid_c), hget']
        dsimp only
        change match (if cs'.length ≤ 5 then InsRes.same (BTree.node nid seps' cs') nextId'
          else InsRes.split (BTree.node nid (seps'.take 2) (cs'.take 3)) (seps'.getD 2 0)
            (BTree.node nextId' (seps'.drop 3) (cs'.drop 3)) (nextId' + 1)) with | _ => _
        by_cases hle5 : cs'.length ≤ 5
        · rw [ite_eq_left hle5]
          have hphi_le : btreeDegPhi cs'.length ≤ btreeDegPhi cs.length + 1 := by
            rw [btreeDegPhi_eq, btreeDegPhi_eq]; split_ifs <;> omega
          have hcard_le : (insert nid M).card ≤ M.card + 1 := Finset.card_insert_le nid M
          refine ⟨⟨by omega, hle5, hwf'.1, hwf'.2⟩, rfl,
            by simpa using hleaves_cs', hlt_id,
            ⟨by rw [BTree.idList_node]; exact hnodup_all,
              fun lid hl ↦ hlt_all lid (by rw [BTree.idList_node] at hl; exact hl)⟩,
            fun lid hl ↦ hsub_all lid (by rw [BTree.idList_node] at hl; exact hl),
            insert nid M, ?_, ?_⟩
          · intro lid hlid hnotM
            have hne : lid ≠ nid := fun heq ↦ hnotM (Finset.mem_insert.mpr (Or.inl heq))
            have hnotM' : lid ∉ M := fun hm ↦ hnotM (Finset.mem_insert.mpr (Or.inr hm))
            rw [BTree.internalNodeAt_node, ite_eq_right hne.symm]
            exact hfind_cs' lid hlid hne hnotM'
          · simp only [BTree.potential_node]; omega
        · rw [ite_eq_right hle5]
          have hcs'_6 : cs'.length = 6 := by omega
          have hcs_5 : cs.length = 5 := by omega
          have ⟨hL6, hR6⟩ := childrenWF_split6 hwf' hcs'_6
          set lNode := BTree.node nid (seps'.take 2) (cs'.take 3)
          set rNode := BTree.node nextId' (seps'.drop 3) (cs'.drop 3)
          have hcs'_split : cs' = cs'.take 3 ++ cs'.drop 3 := (List.take_append_drop 3 cs').symm
          have hfm_split : cs'.flatMap BTree.idList =
              (cs'.take 3).flatMap BTree.idList ++ (cs'.drop 3).flatMap BTree.idList := by
            have h1 := congrArg (List.flatMap BTree.idList) hcs'_split
            simp only [List.flatMap_append] at h1
            exact h1
          have hnd_all := hnodup_all
          rw [List.nodup_cons, hfm_split, List.nodup_append] at hnd_all
          rcases hnd_all with ⟨hid_not, hn_L3, hn_R3, hdisj_3⟩
          have hL6_ids : lNode.IdsWF (nextId' + 1) := by
            refine ⟨?_, ?_⟩
            · simp only [lNode, BTree.idList_node, List.nodup_cons]
              exact ⟨fun h ↦ hid_not (List.mem_append_left _ h), hn_L3⟩
            · intro lid hl
              simp only [lNode, BTree.idList_node, List.mem_cons] at hl
              rcases hl with heq | hl'
              · rw [heq]; exact Nat.lt_succ_of_lt (hlt_all nid (by simp))
              · exact Nat.lt_succ_of_lt (hlt_all lid (by
                  simp only [List.mem_cons]; right
                  rw [hfm_split]; exact List.mem_append_left _ hl'))
          have hR6_ids : rNode.IdsWF (nextId' + 1) := by
            refine ⟨?_, ?_⟩
            · simp only [rNode, BTree.idList_node, List.nodup_cons]
              refine ⟨fun h ↦ ?_, hn_R3⟩
              have := hlt_all nextId' (by
                simp only [List.mem_cons]; right; rw [hfm_split]; exact List.mem_append_right _ h)
              omega
            · intro lid hl
              simp only [rNode, BTree.idList_node, List.mem_cons] at hl
              rcases hl with heq | hl'
              · omega
              · exact Nat.lt_succ_of_lt (hlt_all lid (by
                  simp only [List.mem_cons]; right
                  rw [hfm_split]; exact List.mem_append_right _ hl'))
          have hLR6_disj : List.Disjoint lNode.idList rNode.idList := by
            intro lid h1 h2
            simp only [lNode, rNode, BTree.idList_node, List.mem_cons] at h1 h2
            rcases h1 with heq1 | h1' <;> rcases h2 with heq2 | h2'
            · have := hlt_all nid (by simp); omega
            · rw [heq1] at h2'; exact hid_not (List.mem_append_right _ h2')
            · rw [heq2] at h1'
              have := hlt_all nextId' (by
                simp only [List.mem_cons]; right; rw [hfm_split]; exact List.mem_append_left _ h1')
              omega
            · exact hdisj_3 lid h1' lid h2' rfl
          have hLR6_sub : ∀ lid, lid ∈ lNode.idList ∨ lid ∈ rNode.idList →
              lid ∈ (BTree.node nid seps cs).idList ∨ nextId ≤ lid := by
            intro lid h
            rcases h with h1 | h2
            · simp only [lNode, BTree.idList_node, List.mem_cons] at h1
              rcases h1 with rfl | h1'
              · exact Or.inl (by simp)
              · exact hsub_all lid (by
                  simp only [List.mem_cons]; right
                  rw [hfm_split]; exact List.mem_append_left _ h1')
            · simp only [rNode, BTree.idList_node, List.mem_cons] at h2
              rcases h2 with rfl | h2'
              · exact Or.inr (le_of_lt hlt_id)
              · exact hsub_all lid (by
                  simp only [List.mem_cons]; right
                  rw [hfm_split]; exact List.mem_append_right _ h2')
          have hleaves6 : lNode.leaves ++ rNode.leaves =
              insertLeafSorted (nextId, key, val) (BTree.node nid seps cs).leaves := by
            rw [← hleaves_cs']
            simp only [lNode, rNode, BTree.leaves_node, ← List.flatMap_append,
              List.take_append_drop]
          have hpot6 : lNode.potential + rNode.potential = (cs'.map BTree.potential).sum := by
            simp only [lNode, rNode, BTree.potential_node, List.length_take, List.length_drop,
              hcs'_6]
            have h3 : min 3 6 = 3 := by omega
            have h3' : 6 - 3 = 3 := by omega
            have hphi3 : btreeDegPhi 3 = 0 := by decide
            simp only [h3, h3', hphi3]
            have hsum_split := congrArg (fun x ↦ (x.map BTree.potential).sum) hcs'_split
            simp only [List.map_append, List.sum_append] at hsum_split
            omega
          have hphi5 : btreeDegPhi cs.length = 1 := by simp [btreeDegPhi_eq, hcs_5]
          have hcard_le : (insert nid M).card ≤ M.card + 1 := Finset.card_insert_le nid M
          refine ⟨⟨by simp [hcs'_6], by simp [hcs'_6], hL6.1, hL6.2⟩,
            ⟨by simp [hcs'_6], by simp [hcs'_6], hR6.1, hR6.2⟩,
            hleaves6, by omega, hL6_ids, hR6_ids, hLR6_disj, hLR6_sub, insert nid M, ?_, ?_⟩
          · intro lid hlid hnotM
            have hne : lid ≠ nid := fun heq ↦ hnotM (Finset.mem_insert.mpr (Or.inl heq))
            have hnotM' : lid ∉ M := fun hm ↦ hnotM (Finset.mem_insert.mpr (Or.inr hm))
            have hne_new : nextId' ≠ lid := by
              have := hids.2 lid hlid; omega
            rw [BTree.internalNodeAt_node, ite_eq_right hne.symm, BTree.internalNodeAt_node,
              ite_eq_right hne_new]
            have hfind_split : ∀ (f : BTree → Option LogicalNode),
                (match (cs'.take 3).attach.findSome? (fun ⟨c, _⟩ ↦ f c) with
                  | some x => some x
                  | none => (cs'.drop 3).attach.findSome? (fun ⟨c, _⟩ ↦ f c)) =
                cs'.attach.findSome? (fun ⟨c, _⟩ ↦ f c) := by
              intro f
              have hmap (l : List BTree) :
                  (l.attach.findSome? fun ⟨c, _⟩ ↦ f c) = l.findSome? f := by
                change l.attach.findSome? (f ∘ Subtype.val) = l.findSome? f
                rw [← List.findSome?_map]
                simp
              rw [hmap, hmap, hmap]
              conv_rhs => rw [hcs'_split, List.findSome?_append]
              cases (cs'.take 3).findSome? f <;> rfl
            rw [hfind_split (fun c ↦ c.internalNodeAt lid)]
            exact hfind_cs' lid hlid hne hnotM'
          · simp only [BTree.potential_node, hphi5] at hM_pot ⊢; omega

/-- Top-level specification of `btreeInsert`: preserves `(2, 5)`-WF, sorted leaf list, ID
freshness, and satisfies the exact `O(1)` amortized node-diff + potential bound. -/
theorem btreeInsert_spec {t? : Option BTree} {h : ℕ} {key : ℝ} {val nextId : ℕ}
    (hwf : match t? with | none => True | some t => t.WF h ⊥ ⊤)
    (hids : match t? with | none => True | some t => t.IdsWF nextId)
    (hfresh : match t? with | none => True | some t => ∀ l ∈ t.leaves, l.2.1 ≠ key) :
    let (t', nextId') := btreeInsert t? key val nextId
    (∃ h', t'.WF h' ⊥ ⊤) ∧
    t'.leaves = insertLeafSorted (nextId, key, val)
      (match t? with | none => [] | some t => t.leaves) ∧
    nextId < nextId' ∧
    t'.IdsWF nextId' ∧
    (∀ lid ∈ t'.idList,
      (match t? with | none => False | some t => lid ∈ t.idList) ∨ nextId ≤ lid) ∧
    ∃ M : Finset ℕ,
      (match t? with
       | none => True
       | some t => ∀ lid ∈ t.idList, lid ∉ M → t'.internalNodeAt lid = t.internalNodeAt lid) ∧
      (nextId' - nextId) + M.card + 2 * t'.potential ≤
        2 * (match t? with | none => 0 | some t => t.potential) + 6 := by
  classical
  cases t? with
  | none =>
    simp only [btreeInsert_none, insertLeafSorted_nil]
    refine ⟨⟨0, ⟨bot_le, WithTop.coe_lt_top key⟩⟩, by simp, by omega,
      ⟨by simp, fun lid hl ↦ by simp at hl; omega⟩,
      fun lid hl ↦ by simp at hl; omega,
      ∅, trivial, by simp⟩
  | some t =>
    dsimp only at hwf hids hfresh
    have hspec := BTree.insertAux_spec (val := val) hwf hids bot_le
      (WithTop.coe_lt_top key) hfresh
    rw [btreeInsert_some]
    cases hres : t.insertAux key val nextId with
    | same t' nextId' =>
      dsimp only
      rw [hres] at hspec
      rcases hspec with ⟨hwf', _, hleaves', hlt, hids', hsub', M, hM, hpot⟩
      exact ⟨⟨h, hwf'⟩, hleaves', hlt, hids', hsub', M, hM, by omega⟩
    | split l sep r nextId' =>
      dsimp only
      rw [hres] at hspec
      rcases hspec with ⟨hL_wf, hR_wf, hLR_leaves, hlt, hL_ids, hR_ids, hLR_disj,
        hLR_sub, M, hM, hpot⟩
      set root := BTree.node nextId' [sep] [l, r]
      have hroot_wf : root.WF (h + 1) ⊥ ⊤ := by
        refine ⟨by simp, by simp, by simp, fun j hj ↦ ?_⟩
        simp only [List.length_cons, List.length_nil] at hj
        interval_cases j
        · simpa [childHi_eq] using hL_wf
        · simpa [childHi_eq] using hR_wf
      have hroot_ids : root.IdsWF (nextId' + 1) := by
        refine ⟨?_, ?_⟩
        · simp only [root, BTree.idList_node, List.nodup_cons, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_append, List.nodup_append]
          refine ⟨fun hmem ↦ ?_, hL_ids.1, hR_ids.1,
            fun a ha b hb heq ↦ hLR_disj ha (heq ▸ hb)⟩
          rcases hmem with h1 | h2
          · have := hL_ids.2 nextId' h1; omega
          · have := hR_ids.2 nextId' h2; omega
        · intro lid hl
          simp only [root, BTree.idList_node, List.mem_cons, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_append] at hl
          rcases hl with rfl | h1 | h2
          · omega
          · exact Nat.lt_succ_of_lt (hL_ids.2 lid h1)
          · exact Nat.lt_succ_of_lt (hR_ids.2 lid h2)
      have hroot_sub : ∀ lid ∈ root.idList, lid ∈ t.idList ∨ nextId ≤ lid := by
        intro lid hl
        simp only [root, BTree.idList_node, List.mem_cons, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_append] at hl
        rcases hl with rfl | h1 | h2
        · exact Or.inr (le_of_lt hlt)
        · exact hLR_sub lid (Or.inl h1)
        · exact hLR_sub lid (Or.inr h2)
      refine ⟨⟨h + 1, hroot_wf⟩, by simpa [root] using hLR_leaves, by omega,
        hroot_ids, hroot_sub, M, ?_, ?_⟩
      · intro lid hlid hnotM
        have hne : nextId' ≠ lid := by have := hids.2 lid hlid; omega
        rw [BTree.internalNodeAt_node, ite_eq_right hne, ← hM lid hlid hnotM]
        simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
          List.findSome?_cons, List.findSome?_nil]
        cases l.internalNodeAt lid <;> cases r.internalNodeAt lid <;> rfl
      · have hphi2 : btreeDegPhi 2 = 1 := by decide
        simp only [root, BTree.potential_node, List.length_cons, List.length_nil, hphi2,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega

end Papers.arxiv_2502_17600
