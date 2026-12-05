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
public import Papers.arxiv_2502_17600.PersistentBTreeDeleteSucc

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Deletion Specification for `(2, 5)`-B+-Tree (`arXiv:2502.17600`, Section 4)
-/

public section

namespace Papers.arxiv_2502_17600

theorem BTree.deleteAux_spec {t : BTree} {h : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {key : ℝ} {nextId : ℕ}
    (hwf : t.WF h lo hi) (hids : t.IdsWF nextId)
    (hpres : ∃ l ∈ t.leaves, l.2.1 = key) :
    match t.deleteAux key nextId with
    | .ok t' nextId' =>
        t'.WF h lo hi ∧
        t'.rootId = t.rootId ∧
        t'.leaves = removeLeafByKey key t.leaves ∧
        nextId ≤ nextId' ∧
        t'.IdsWF nextId' ∧
        (∀ lid ∈ t'.idList, lid ∈ t.idList ∨ nextId ≤ lid) ∧
        ∃ M : Finset ℕ,
          (∀ lid ∈ t.idList, lid ∉ M → lid ∈ t'.idList →
            t'.internalNodeAt lid = t.internalNodeAt lid) ∧
          (nextId' - nextId) + M.card + 2 * t'.potential ≤ 2 * t.potential + 6
    | .underflow c0 nextId' =>
        ∃ h', h = h' + 1 ∧ c0.WF h' lo hi ∧
        c0.leaves = removeLeafByKey key t.leaves ∧
        nextId ≤ nextId' ∧
        c0.IdsWF nextId' ∧
        (∀ lid ∈ c0.idList, lid ∈ t.idList ∨ nextId ≤ lid) ∧
        ∃ M : Finset ℕ,
          (∀ lid ∈ t.idList, lid ∉ M → lid ∈ c0.idList →
            c0.internalNodeAt lid = t.internalNodeAt lid) ∧
          (nextId' - nextId) + M.card + 2 * c0.potential + 2 ≤ 2 * t.potential
    | .deleted nextId' =>
        h = 0 ∧ removeLeafByKey key t.leaves = [] ∧ nextId' = nextId := by
  classical
  induction h generalizing t lo hi nextId with
  | zero =>
    cases t with
    | node _ _ _ => exact hwf.elim
    | leaf nid k v =>
      rcases hpres with ⟨l, hl, hlk⟩
      simp only [BTree.leaves_leaf, List.mem_singleton] at hl
      subst hl; dsimp only at hlk
      rw [BTree.deleteAux_leaf_of_eq hlk]
      exact ⟨rfl, by simp [removeLeafByKey_cons_of_eq (x := (nid, k, v)) hlk], rfl⟩
  | succ h' ih =>
    cases t with
    | leaf _ _ _ => exact hwf.elim
    | node nid seps cs =>
      rcases hwf with ⟨h2, h5, hlen, hcs⟩
      set j := routeIdx seps key
      have hj_le : j ≤ seps.length := routeIdx_le seps key
      have hj_lt : j < cs.length := by omega
      have hget : cs[j]? = some (cs[j]'hj_lt) := List.getElem?_eq_getElem hj_lt
      have hsplit_cs : cs = cs.take j ++ cs[j]'hj_lt :: cs.drop (j + 1) := by
        conv_lhs => rw [← List.take_append_drop j cs, List.drop_eq_getElem_cons hj_lt]
      have hpre_ne : ∀ x ∈ (cs.take j).flatMap BTree.leaves, x.2.1 ≠ key := by
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨c, hc_take, hx_c⟩
        rcases List.getElem_of_mem hc_take with ⟨r, hr, rfl⟩
        have hr_j : r < j := by rw [List.length_take] at hr; omega
        have hr_cs : r < cs.length := by omega
        rw [List.getElem_take] at hx_c
        have hr_sep : r < seps.length := by omega
        have h1 := ((hcs r hr_cs).mem_leaves_bounds hx_c).2
        simp only [childHi_eq, List.getElem?_eq_getElem hr_sep] at h1
        exact ne_of_lt (lt_of_lt_of_le (WithTop.coe_lt_coe.mp h1)
          ((routeIdx_spec seps key).1 r hr_j))
      have hpost_ne : ∀ x ∈ (cs.drop (j + 1)).flatMap BTree.leaves, x.2.1 ≠ key := by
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
        exact ne_of_gt (lt_of_lt_of_le ((routeIdx_spec seps key).2 hj_sep)
          (le_trans (hstep r hjr_sep) hx_ge))
      have hnode_leaves : (BTree.node nid seps cs).leaves =
          (cs.take j).flatMap BTree.leaves ++
            ((cs[j]'hj_lt).leaves ++ (cs.drop (j + 1)).flatMap BTree.leaves) := by
        have h1 := congrArg (List.flatMap BTree.leaves) hsplit_cs
        simp only [List.flatMap_append, List.flatMap_cons] at h1
        simpa using h1
      have hc_pres : ∃ l ∈ (cs[j]'hj_lt).leaves, l.2.1 = key := by
        rcases hpres with ⟨l, hl, hlk⟩
        rw [hnode_leaves, List.mem_append, List.mem_append] at hl
        rcases hl with h1 | h2 | h3
        · exact absurd hlk (hpre_ne l h1)
        · exact ⟨l, h2, hlk⟩
        · exact absurd hlk (hpost_ne l h3)
      have hleaves_del : ∀ mid' : List (ℕ × ℝ × ℕ),
          mid' = removeLeafByKey key (cs[j]'hj_lt).leaves →
          (cs.take j).flatMap BTree.leaves ++ mid' ++ (cs.drop (j + 1)).flatMap BTree.leaves =
            removeLeafByKey key (BTree.node nid seps cs).leaves := by
        intro mid' hmid'
        rw [hnode_leaves, removeLeafByKey_append_right hpre_ne,
          removeLeafByKey_append_left hc_pres, hmid', List.append_assoc]
      have hc_ids : (cs[j]'hj_lt).IdsWF nextId := by
        rcases hids with ⟨hn, hlt⟩
        simp only [BTree.idList_node, List.nodup_cons, List.nodup_flatMap] at hn
        refine ⟨hn.2.1 _ (List.getElem_mem hj_lt), fun lid hl ↦ hlt lid ?_⟩
        simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨cs[j]'hj_lt, List.getElem_mem hj_lt, hl⟩
      have hrec := ih (hcs j hj_lt) hc_ids hc_pres
      have hdel_eq : (BTree.node nid seps cs).deleteAux key nextId =
          match (cs[j]'hj_lt).deleteAux key nextId with
          | .ok c' nextId' => .ok (.node nid seps (cs.set j c')) nextId'
          | .deleted nextId' =>
            let newCs := cs.take j ++ cs.drop (j + 1)
            let newSeps := match j with
              | 0 => seps.drop 1
              | j' + 1 => seps.take j' ++ seps.drop (j' + 1)
            match newCs with
            | [sole] => .underflow sole nextId'
            | _ => .ok (.node nid newSeps newCs) nextId'
          | .underflow c0 nextId' =>
            match j with
            | 0 =>
              match seps, cs with
              | s0 :: sepsTail, _ :: sib :: csTail =>
                fixUnderflowZero nid c0 s0 sib sepsTail csTail nextId'
              | _, _ => .ok (.node nid seps cs) nextId'
            | j' + 1 =>
              match seps[j']?, cs[j']? with
              | some sMid, some sib =>
                fixUnderflowSucc nid seps cs j' sib sMid c0 nextId'
              | _, _ => .ok (.node nid seps cs) nextId' := by
        rw [BTree.deleteAux_node_of_lt hj_lt]; dsimp only
        cases (cs[j]'hj_lt).deleteAux key nextId with
        | ok _ _ => rfl
        | deleted _ => rfl
        | underflow _ _ =>
          cases seps with
          | nil => rfl
          | cons _ _ => cases cs with | nil => rfl | cons _ l => cases l <;> rfl
      rw [hdel_eq]
      cases hres : (cs[j]'hj_lt).deleteAux key nextId with
      | ok c' nextId' =>
        rw [hres] at hrec
        rcases hrec with ⟨hc'_wf, hc'_root, hc'_leaves, hle_id, hc'_ids, hc'_sub, M, hM_eq, hM_pot⟩
        have hset_wf := childrenWF_set ⟨hlen, hcs⟩ hj_lt hc'_wf
        have ⟨hids', hsub'⟩ := idList_nodup_set hids hle_id hj_lt hc'_ids hc'_sub
        have hset_split : cs.set j c' = cs.take j ++ c' :: cs.drop (j + 1) := by
          rw [List.set_eq_take_append_cons_drop, ite_eq_left hj_lt]
        have hleaves' : (BTree.node nid seps (cs.set j c')).leaves =
            removeLeafByKey key (BTree.node nid seps cs).leaves := by
          have h1 : (BTree.node nid seps (cs.set j c')).leaves =
              (cs.take j).flatMap BTree.leaves ++ c'.leaves ++
                (cs.drop (j + 1)).flatMap BTree.leaves := by
            simp only [BTree.leaves_node, hset_split, List.flatMap_append, List.flatMap_cons,
              List.append_assoc]
          rw [h1, hleaves_del c'.leaves hc'_leaves]
        have hpot : (BTree.node nid seps (cs.set j c')).potential + (cs[j]'hj_lt).potential =
            (BTree.node nid seps cs).potential + c'.potential := by
          simp only [BTree.potential_node, List.length_set]
          have := sum_map_set cs BTree.potential j hj_lt c'
          omega
        refine ⟨⟨by simpa using h2, by simpa using h5, hset_wf.1, hset_wf.2⟩, rfl,
          hleaves', hle_id, hids', hsub', M, ?_, by omega⟩
        intro lid hlid hnotM hlid_new
        simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap] at hlid_new
        rcases hlid_new with rfl | ⟨x, hx, hlx⟩
        · rw [BTree.internalNodeAt_node, BTree.internalNodeAt_node, ite_eq_left rfl,
            ite_eq_left rfl]
          congr 1; simp only [LogicalNode.internal.injEq, List.length_set, true_and]
          funext idx
          by_cases hidx : idx.val = j
          · simp [hidx, List.getElem?_set_self hj_lt, List.getElem?_eq_getElem hj_lt, hc'_root]
          · simp [List.getElem?_set_ne (Ne.symm hidx)]
        · rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
          have hi_cs : i < cs.length := by simpa using hi
          rw [BTree.internalNodeAt_node_child hids'.1 hi hlx]
          by_cases hij : i = j
          · subst hij
            rw [List.getElem_set_self] at hlx ⊢
            rcases hc'_sub lid hlx with h_in | h_ge
            · rw [BTree.internalNodeAt_node_child hids.1 hi_cs h_in]
              exact hM_eq lid h_in hnotM hlx
            · have := hids.2 lid hlid; omega
          · rw [List.getElem_set_ne (Ne.symm hij)] at hlx ⊢
            rw [BTree.internalNodeAt_node_child hids.1 hi_cs hlx]
      | deleted nextId' =>
        rw [hres] at hrec
        rcases hrec with ⟨hh0, hrem_nil, hnid_eq⟩
        subst hh0; subst nextId'
        set newCs := cs.take j ++ cs.drop (j + 1)
        set newSeps := match j with
          | 0 => seps.drop 1
          | j' + 1 => seps.take j' ++ seps.drop (j' + 1)
        have hnewCs_len : newCs.length = cs.length - 1 := by
          simp only [newCs, List.length_append, List.length_take, List.length_drop]; omega
        have hnewCs_leaves : newCs.flatMap BTree.leaves =
            removeLeafByKey key (BTree.node nid seps cs).leaves := by
          have h1 := hleaves_del [] hrem_nil.symm
          simpa [newCs] using h1
        have hfm_orig : cs.flatMap BTree.idList =
            (cs.take j).flatMap BTree.idList ++
              ((cs[j]'hj_lt).idList ++ (cs.drop (j + 1)).flatMap BTree.idList) := by
          have h1 := congrArg (List.flatMap BTree.idList) hsplit_cs
          simp only [List.flatMap_append, List.flatMap_cons] at h1
          exact h1
        have hfm_new_nd : (newCs.flatMap BTree.idList).Nodup := by
          have hnd0 := hids.1
          rw [BTree.idList_node, List.nodup_cons] at hnd0
          have hnd := hnd0.2
          rw [hfm_orig, List.nodup_append, List.nodup_append] at hnd
          simp only [newCs, List.flatMap_append, List.nodup_append]
          exact ⟨hnd.1, hnd.2.1.2.1, fun a ha b hb heq ↦
            hnd.2.2 a ha b (List.mem_append_right _ hb) heq⟩
        have hfm_new_sub : ∀ lid ∈ newCs.flatMap BTree.idList, lid ∈ cs.flatMap BTree.idList := by
          intro lid hl
          rw [hfm_orig]
          simp only [newCs, List.flatMap_append, List.mem_append] at hl
          rcases hl with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_append_right _ h2)
        have hpot_drop : (newCs.map BTree.potential).sum + (cs[j]'hj_lt).potential =
            (cs.map BTree.potential).sum := sum_map_drop_at cs BTree.potential j hj_lt
        cases hnew_eq : newCs with
        | nil => rw [hnew_eq] at hnewCs_len; simp at hnewCs_len; omega
        | cons sole rest =>
          cases rest with
          | nil =>
            -- `cs.length = 2`: return `.underflow sole nextId`.
            have hcs2 : cs.length = 2 := by rw [hnew_eq] at hnewCs_len; simp at hnewCs_len; omega
            have hsole_wf : sole.WF 0 lo hi := by
              have hseps1 : seps.length = 1 := by omega
              rcases hs_eq : seps with _ | ⟨s0, _ | _⟩
              · simp [hs_eq] at hseps1
              · rcases hc_eq : cs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩
                · simp [hc_eq] at hcs2
                · simp [hc_eq] at hcs2
                · have hcw : ChildrenWF 0 lo hi [s0] [c0, c1] := by
                    rw [← hs_eq, ← hc_eq]; exact ⟨hlen, hcs⟩
                  have ⟨hc0_wf, hc1_wf⟩ := childrenWF_sole hcw
                  have hj2 : j < 2 := by omega
                  have hnew_c : cs.take j ++ cs.drop (j + 1) = [sole] := hnew_eq
                  rw [hc_eq] at hnew_c
                  have hj01 : j = 0 ∨ j = 1 := by omega
                  rcases hj01 with hj0 | hj1
                  · have hsole_eq : c1 = sole := by simpa [hj0] using hnew_c
                    subst hsole_eq; exact hc1_wf
                  · have hsole_eq : c0 = sole := by simpa [hj1] using hnew_c
                    subst hsole_eq; exact hc0_wf
                · simp [hc_eq] at hcs2
              · simp [hs_eq] at hseps1
            have hsole_ids : sole.IdsWF nextId := by
              refine ⟨by simpa [hnew_eq] using hfm_new_nd, fun lid hl ↦ hids.2 lid ?_⟩
              simp only [BTree.idList_node, List.mem_cons]
              right; exact hfm_new_sub lid (by simp [hnew_eq, hl])
            have hphi2 : btreeDegPhi cs.length = 1 := by simp [btreeDegPhi_eq, hcs2]
            refine ⟨0, rfl, hsole_wf, by simpa [hnew_eq] using hnewCs_leaves, le_rfl,
              hsole_ids, fun lid hl ↦ Or.inl (by
                simp only [BTree.idList_node, List.mem_cons]; right
                exact hfm_new_sub lid (by simp [hnew_eq, hl])),
              ∅, ?_, ?_⟩
            · intro lid _ _ hl_s
              have hsole_mem : sole ∈ cs := by
                have : sole ∈ newCs := by simp [hnew_eq]
                simp only [newCs, List.mem_append] at this
                rcases this with h1 | h2
                · exact List.mem_of_mem_take h1
                · exact List.mem_of_mem_drop h2
              exact (internalNodeAt_of_mem_child hids.1 hsole_mem hl_s).symm
            · simp only [BTree.potential_node, hphi2, Finset.card_empty, Nat.sub_self, zero_add]
              have : sole.potential ≤ (cs.map BTree.potential).sum := by
                have h1 : (newCs.map BTree.potential).sum = sole.potential := by
                  simp [hnew_eq]
                omega
              omega
          | cons c1 rest' =>
            -- `cs.length ≥ 3`: return `.ok (node nid newSeps newCs) nextId`.
            have hcs_ge3 : 3 ≤ cs.length := by
              rw [hnew_eq] at hnewCs_len; simp at hnewCs_len; omega
            set t' := BTree.node nid newSeps (sole :: c1 :: rest')
            have hdrop_wf : ChildrenWF 0 lo hi newSeps newCs := by
              cases hj_eq : j with
              | zero =>
                rcases hs_eq : seps with _ | ⟨s0, sepsT⟩
                · simp [hs_eq] at hlen; omega
                · rcases hc_eq : cs with _ | ⟨c0, csT⟩
                  · simp [hc_eq] at h2
                  · have hcw : ChildrenWF 0 lo hi (s0 :: sepsT) (c0 :: csT) := by
                      rw [← hs_eq, ← hc_eq]; exact ⟨hlen, hcs⟩
                    have hwf' := childrenWF_drop_zero hcw (by simp [hc_eq] at hcs_ge3; omega)
                    simpa [newCs, newSeps, hj_eq, hs_eq, hc_eq] using hwf'
              | succ j' =>
                have hwf' := childrenWF_drop_succ ⟨hlen, hcs⟩ (by omega : j' + 1 < cs.length)
                simpa [newCs, newSeps, hj_eq] using hwf'
            rw [hnew_eq] at hdrop_wf
            have ht'_ids : t'.IdsWF nextId := by
              apply idsWF_node_of_flatMap
              · intro h
                have hnd0 := hids.1
                rw [BTree.idList_node, List.nodup_cons] at hnd0
                exact hnd0.1 (hfm_new_sub nid (by rw [hnew_eq]; exact h))
              · simpa [hnew_eq] using hfm_new_nd
              · exact hids.2 nid (by simp)
              · intro lid hl
                exact hids.2 lid (by
                  simp only [BTree.idList_node, List.mem_cons]; right
                  exact hfm_new_sub lid (by simpa [hnew_eq] using hl))
            have hphi_le : btreeDegPhi (sole :: c1 :: rest').length ≤
              btreeDegPhi cs.length + 1 := by
              rw [btreeDegPhi_eq, btreeDegPhi_eq]; split_ifs <;> omega
            refine ⟨⟨by simp, by rw [← hnew_eq]; omega, hdrop_wf.1, hdrop_wf.2⟩, rfl,
              by simpa [t', hnew_eq] using hnewCs_leaves, le_rfl, ht'_ids,
              fun lid hl ↦ Or.inl (by
                simp only [BTree.idList_node, List.mem_cons] at hl ⊢
                rcases hl with rfl | hl'
                · exact Or.inl rfl
                · exact Or.inr (hfm_new_sub lid (by simpa [hnew_eq] using hl'))),
              {nid}, ?_, ?_⟩
            · intro lid _ hnotM hlid_t'
              have hne_nid : lid ≠ nid := fun h ↦ hnotM (by simp [h])
              simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap] at hlid_t'
              rcases hlid_t' with rfl | ⟨c, hc, hlc⟩
              · exact absurd rfl hne_nid
              · have hc_mem : c ∈ sole :: c1 :: rest' := by simpa using hc
                have hc_orig : c ∈ cs := by
                  have : c ∈ newCs := by simpa [hnew_eq] using hc_mem
                  simp only [newCs, List.mem_append] at this
                  rcases this with h1 | h2
                  · exact List.mem_of_mem_take h1
                  · exact List.mem_of_mem_drop h2
                rw [internalNodeAt_of_mem_child ht'_ids.1 hc_mem hlc,
                  internalNodeAt_of_mem_child hids.1 hc_orig hlc]
            · simp only [BTree.potential_node, Finset.card_singleton, Nat.sub_self, zero_add]
              rw [← hnew_eq] at hphi_le ⊢
              omega
      | underflow c0 nextId' =>
        dsimp only
        rw [hres] at hrec
        rcases hrec with ⟨h'', hh'_eq, hc0_wf, hc0_leaves, hle_id, hc0_ids, hc0_sub, M₀, hM₀, hpot₀⟩
        subst hh'_eq
        cases hj_eq : j with
        | zero =>
          dsimp only
          rcases hs_eq : seps with _ | ⟨s0, sepsTail⟩
          · simp [hs_eq] at hlen; omega
          · rcases hc_eq : cs with _ | ⟨old0, _ | ⟨sib, csTail⟩⟩
            · simp [hc_eq] at h2
            · simp [hc_eq] at h2
            · dsimp only
              have hc0_wf0 : c0.WF h'' lo (s0 : WithTop ℝ) := by
                simpa [hj_eq, hs_eq, childHi_eq] using hc0_wf
              have hwf0 : (BTree.node nid (s0 :: sepsTail) (old0 :: sib :: csTail)).WF
                  (h'' + 2) lo hi := by
                rw [← hs_eq, ← hc_eq]; exact ⟨h2, h5, hlen, hcs⟩
              have hfix := fixUnderflowZero_spec (nid := nid) (h' := h'') (lo := lo) (hi := hi)
                (s0 := s0) (sepsTail := sepsTail) (old0 := old0) (sib := sib) (csTail := csTail)
                (c0 := c0) (nextId := nextId) (nextId' := nextId') (M₀ := M₀)
                hwf0 (by simpa [hs_eq, hc_eq] using hids) hle_id hc0_wf0 hc0_ids
                (by simpa [hj_eq, hc_eq] using hc0_sub)
                (by simpa [hj_eq, hc_eq] using hM₀)
                (by simpa [hj_eq, hc_eq] using hpot₀)
              dsimp only at hfix
              have hexp : c0.leaves ++ sib.leaves ++ csTail.flatMap BTree.leaves =
                  removeLeafByKey key
                    (BTree.node nid (s0 :: sepsTail) (old0 :: sib :: csTail)).leaves := by
                have h1 := hleaves_del c0.leaves hc0_leaves
                simpa [hj_eq, hs_eq, hc_eq, List.append_assoc] using h1
              cases hfz : fixUnderflowZero nid c0 s0 sib sepsTail csTail nextId' with
              | ok t' nextId'' =>
                dsimp only; rw [hfz] at hfix
                rcases hfix with ⟨hwf', hr', hl', hle', hids', hsub', M, hM', hp'⟩
                exact ⟨hwf', hr', by simpa [hs_eq, hc_eq, hexp] using hl', hle', hids',
                  by simpa [hs_eq, hc_eq] using hsub', M,
                  by simpa [hs_eq, hc_eq] using hM', by simpa [hs_eq, hc_eq] using hp'⟩
              | underflow u nextId'' =>
                dsimp only; rw [hfz] at hfix
                rcases hfix with ⟨hwf', hl', hle', hids', hsub', M, hM', hp'⟩
                exact ⟨h'' + 1, rfl, hwf', by simpa [hs_eq, hc_eq, hexp] using hl', hle', hids',
                  by simpa [hs_eq, hc_eq] using hsub', M,
                  by simpa [hs_eq, hc_eq] using hM', by simpa [hs_eq, hc_eq] using hp'⟩
              | deleted _ => rw [hfz] at hfix; exact hfix.elim
        | succ j' =>
          dsimp only
          have hj_s : j' < seps.length := by omega
          have hj_c : j' < cs.length := by omega
          have hget_s : seps[j']? = some (seps[j']'hj_s) := List.getElem?_eq_getElem hj_s
          have hget_c : cs[j']? = some (cs[j']'hj_c) := List.getElem?_eq_getElem hj_c
          simp only [hget_s, hget_c]
          have hfix := fixUnderflowSucc_spec (nid := nid) (h' := h'') (lo := lo) (hi := hi)
            (seps := seps) (cs := cs) (j' := j') (by omega : j' + 1 < cs.length)
            (c0 := c0) (nextId := nextId) (nextId' := nextId') (M₀ := M₀)
            ⟨h2, h5, hlen, hcs⟩ hids hle_id
            (by simpa [hj_eq] using hc0_wf) hc0_ids
            (by simpa [hj_eq] using hc0_sub)
            (by simpa [hj_eq] using hM₀)
            (by simpa [hj_eq] using hpot₀)
          dsimp only at hfix
          have htake_succ : cs.take (j' + 1) = cs.take j' ++ [cs[j']'hj_c] :=
            List.take_succ_eq_append_getElem hj_c
          have hexp : (cs.take j').flatMap BTree.leaves ++ (cs[j']'hj_c).leaves ++ c0.leaves ++
              (cs.drop (j' + 2)).flatMap BTree.leaves =
              removeLeafByKey key (BTree.node nid seps cs).leaves := by
            have h1 := hleaves_del c0.leaves hc0_leaves
            simp only [hj_eq, htake_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.append_assoc] at h1
            simpa [List.append_assoc] using h1
          cases hfs : fixUnderflowSucc nid seps cs j' (cs[j']'hj_c) (seps[j']'hj_s) c0 nextId' with
          | ok t' nextId'' =>
            dsimp only; rw [hfs] at hfix
            rcases hfix with ⟨hwf', hr', hl', hle', hids', hsub', M, hM', hp'⟩
            exact ⟨hwf', hr', hl'.trans hexp, hle', hids', hsub', M, hM', hp'⟩
          | underflow u nextId'' =>
            dsimp only; rw [hfs] at hfix
            rcases hfix with ⟨hwf', hl', hle', hids', hsub', M, hM', hp'⟩
            exact ⟨h'' + 1, rfl, hwf', hl'.trans hexp, hle', hids', hsub', M, hM', hp'⟩
          | deleted _ => rw [hfs] at hfix; exact hfix.elim

/-- Top-level specification of `btreeDelete`: deleting an existing key preserves `(2, 5)`-WF,
removes the key from `leaves`, preserves ID freshness, and satisfies the exact `O(1)` amortized
node-creation + surviving-internal-node-modification bound. -/
theorem btreeDelete_spec {t : BTree} {h : ℕ} {key : ℝ} {nextId : ℕ}
    (hwf : t.WF h ⊥ ⊤) (hids : t.IdsWF nextId)
    (hpres : ∃ l ∈ t.leaves, l.2.1 = key) :
    let (t'?, nextId') := btreeDelete (some t) key nextId
    (match t'? with | none => True | some t' => ∃ h', t'.WF h' ⊥ ⊤) ∧
    (match t'? with | none => [] | some t' => t'.leaves) = removeLeafByKey key t.leaves ∧
    nextId ≤ nextId' ∧
    (match t'? with | none => True | some t' => t'.IdsWF nextId') ∧
    (match t'? with
     | none => True
     | some t' => ∀ lid ∈ t'.idList, lid ∈ t.idList ∨ nextId ≤ lid) ∧
    ∃ M : Finset ℕ,
      (match t'? with
       | none => True
       | some t' => ∀ lid ∈ t.idList, lid ∉ M → lid ∈ t'.idList →
         t'.internalNodeAt lid = t.internalNodeAt lid) ∧
      (nextId' - nextId) + M.card +
        2 * (match t'? with | none => 0 | some t' => t'.potential) ≤
        2 * t.potential + 6 := by
  classical
  have hspec := BTree.deleteAux_spec hwf hids hpres
  rw [btreeDelete_some]
  cases hres : t.deleteAux key nextId with
  | ok t' nextId' =>
    dsimp only
    rw [hres] at hspec
    rcases hspec with ⟨hwf', _, hleaves', hle, hids', hsub', M, hM, hpot⟩
    exact ⟨⟨h, hwf'⟩, hleaves', hle, hids', hsub', M, hM, hpot⟩
  | underflow c0 nextId' =>
    dsimp only
    rw [hres] at hspec
    rcases hspec with ⟨h', _, hc0_wf, hleaves', hle, hids', hsub', M, hM, hpot⟩
    exact ⟨⟨h', hc0_wf⟩, hleaves', hle, hids', hsub', M, hM, by omega⟩
  | deleted nextId' =>
    dsimp only
    rw [hres] at hspec
    rcases hspec with ⟨_, hnil, rfl⟩
    exact ⟨trivial, hnil.symm, le_rfl, trivial, trivial, ∅, trivial, by simp⟩

end Papers.arxiv_2502_17600
