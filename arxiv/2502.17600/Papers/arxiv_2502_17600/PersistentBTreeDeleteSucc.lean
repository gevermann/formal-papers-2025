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
public import Papers.arxiv_2502_17600.PersistentBTreeDeleteZero

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Deletion Rebalancing at Non-Zero Child Index (`arXiv:2502.17600`, Section 4)
-/

public section

namespace Papers.arxiv_2502_17600

private theorem childrenWF_mergePair {h' : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {seps : List ℝ} {cs : List BTree} (hwf : ChildrenWF h' lo hi seps cs)
    {j' : ℕ} (hj : j' + 1 < cs.length) {u : BTree}
    (hu : u.WF h' (childLo lo seps j') (childHi hi seps (j' + 1))) :
    ChildrenWF h' lo hi (seps.take j' ++ seps.drop (j' + 1))
      (cs.take j' ++ u :: cs.drop (j' + 2)) := by
  have hj_seps : j' < seps.length := by have := hwf.1; omega
  set seps' := seps.take j' ++ seps.drop (j' + 1)
  set cs' := cs.take j' ++ u :: cs.drop (j' + 2)
  have htake_s : (seps.take j').length = j' := List.length_take_of_le (le_of_lt hj_seps)
  have htake_c : (cs.take j').length = j' := List.length_take_of_le (by omega)
  have hseps'_get : ∀ k, seps'[k]? = if k < j' then seps[k]? else seps[k + 1]? := by
    intro k; dsimp only [seps']
    by_cases hkj : k < j'
    · rw [ite_eq_left hkj, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hkj]
    · rw [ite_eq_right hkj, List.getElem?_append_right (by omega), htake_s, List.getElem?_drop]
      congr 1; omega
  refine ⟨by
    have := hwf.1
    simp only [seps', cs', List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega, fun i hi' ↦ ?_⟩
  have hcs'_len : cs'.length = cs.length - 1 := by
    simp only [cs', List.length_append, List.length_cons, List.length_take, List.length_drop]; omega
  by_cases hilt : i < j'
  · have hget : cs'[i]'hi' = cs[i]'(by omega) := by
      dsimp only [cs']; rw [List.getElem_append_left (by omega), List.getElem_take]
    have hlo' : childLo lo seps' i = childLo lo seps i := by
      cases i with
      | zero => rfl
      | succ i' => simp [hseps'_get i', ite_eq_left (by omega : i' < j')]
    have hhi' : childHi hi seps' i = childHi hi seps i := by
      simp [childHi_eq, hseps'_get i, ite_eq_left hilt]
    rw [hget, hlo', hhi']; exact hwf.2 i (by omega)
  · by_cases hieq : i = j'
    · subst hieq
      have hget : cs'[i]'hi' = u := by
        simp only [cs', List.getElem_append_right (by omega : (cs.take i).length ≤ i),
          htake_c, Nat.sub_self, List.getElem_cons_zero]
      have hlo' : childLo lo seps' i = childLo lo seps i := by
        cases i with
        | zero => rfl
        | succ i' => simp [hseps'_get i']
      have hhi' : childHi hi seps' i = childHi hi seps (i + 1) := by
        simp [childHi_eq, hseps'_get i]
      rw [hget, hlo', hhi']; exact hu
    · have higt : j' < i := by omega
      have hget : cs'[i]'hi' = cs[i + 1]'(by omega) := by
        simp only [cs', List.getElem_append_right (by omega : (cs.take j').length ≤ i), htake_c]
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - j' ≠ 0) with ⟨q, hq⟩
        have hdrop : (cs.drop (j' + 2))[q]'(by simp; omega) = cs[i + 1]'(by omega) := by
          rw [List.getElem_drop]; congr 1; omega
        simpa [hq] using hdrop
      have hlo' : childLo lo seps' i = childLo lo seps (i + 1) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨i', rfl⟩
        simp only [childLo_succ, hseps'_get i', ite_eq_right (by omega : ¬ i' < j')]
      have hhi' : childHi hi seps' i = childHi hi seps (i + 1) := by
        simp [childHi_eq, hseps'_get i, ite_eq_right (by omega : ¬ i < j')]
      rw [hget, hlo', hhi']; exact hwf.2 (i + 1) (by omega)

/-- Helper: `ChildrenWF` after replacing adjacent pair `(j', j' + 1)` with two children `(u, v)`
separated by `uSep`. -/
private theorem childrenWF_replacePair {h' : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {seps : List ℝ} {cs : List BTree} (hwf : ChildrenWF h' lo hi seps cs)
    {j' : ℕ} (hj : j' + 1 < cs.length) {u v : BTree} {uSep : ℝ}
    (hu : u.WF h' (childLo lo seps j') (uSep : WithTop ℝ))
    (hv : v.WF h' (uSep : WithBot ℝ) (childHi hi seps (j' + 1))) :
    ChildrenWF h' lo hi (seps.take j' ++ uSep :: seps.drop (j' + 1))
      (cs.take j' ++ u :: v :: cs.drop (j' + 2)) := by
  have hj_seps : j' < seps.length := by have := hwf.1; omega
  set seps' := seps.take j' ++ uSep :: seps.drop (j' + 1)
  set cs' := cs.take j' ++ u :: v :: cs.drop (j' + 2)
  have htake_s : (seps.take j').length = j' := List.length_take_of_le (le_of_lt hj_seps)
  have htake_c : (cs.take j').length = j' := List.length_take_of_le (by omega)
  have hseps'_get : ∀ k, seps'[k]? = if k = j' then some uSep else seps[k]? := by
    intro k; dsimp only [seps']
    by_cases hkj : k < j'
    · rw [ite_eq_right (by omega), List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt hkj]
    · by_cases heq : k = j'
      · subst heq; simp [htake_s]
      · rw [ite_eq_right heq, List.getElem?_append_right (by omega), htake_s]
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : k - j' ≠ 0) with ⟨r, hr⟩
        rw [hr, List.getElem?_cons_succ, List.getElem?_drop]
        congr 1; omega
  refine ⟨by
    have := hwf.1
    simp only [seps', cs', List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega, fun i hi' ↦ ?_⟩
  have hcs'_len : cs'.length = cs.length := by
    simp only [cs', List.length_append, List.length_cons, List.length_take, List.length_drop]; omega
  by_cases hilt : i < j'
  · have hget : cs'[i]'hi' = cs[i]'(by omega) := by
      dsimp only [cs']; rw [List.getElem_append_left (by omega), List.getElem_take]
    have hlo' : childLo lo seps' i = childLo lo seps i := by
      cases i with
      | zero => rfl
      | succ i' => simp [hseps'_get i', ite_eq_right (by omega : i' ≠ j')]
    have hhi' : childHi hi seps' i = childHi hi seps i := by
      simp [childHi_eq, hseps'_get i, ite_eq_right (by omega : i ≠ j')]
    rw [hget, hlo', hhi']; exact hwf.2 i (by omega)
  · by_cases hieq : i = j'
    · subst hieq
      have hget : cs'[i]'hi' = u := by
        simp only [cs', List.getElem_append_right (by omega : (cs.take i).length ≤ i),
          htake_c, Nat.sub_self, List.getElem_cons_zero]
      have hlo' : childLo lo seps' i = childLo lo seps i := by
        cases i with
        | zero => rfl
        | succ i' => simp [hseps'_get i']
      have hhi' : childHi hi seps' i = (uSep : WithTop ℝ) := by
        simp [childHi_eq, hseps'_get i]
      rw [hget, hlo', hhi']; exact hu
    · by_cases hieq1 : i = j' + 1
      · subst hieq1
        have hget : cs'[j' + 1]'hi' = v := by
          simp only [cs', List.getElem_append_right (by omega : (cs.take j').length ≤ j' + 1),
            htake_c, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
        have hlo' : childLo lo seps' (j' + 1) = (uSep : WithBot ℝ) := by
          simp [hseps'_get j']
        have hhi' : childHi hi seps' (j' + 1) = childHi hi seps (j' + 1) := by
          simp [childHi_eq, hseps'_get (j' + 1)]
        rw [hget, hlo', hhi']; exact hv
      · have higt : j' + 1 < i := by omega
        have hget : cs'[i]'hi' = cs[i]'(by omega) := by
          simp only [cs', List.getElem_append_right (by omega : (cs.take j').length ≤ i), htake_c]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - j' ≠ 0) with ⟨r, hr⟩
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨q, hq⟩
          have hdrop : (cs.drop (j' + 2))[q]'(by simp; omega) = cs[i]'(by omega) := by
            rw [List.getElem_drop]; congr 1; omega
          simpa [hr, hq] using hdrop
        have hlo' : childLo lo seps' i = childLo lo seps i := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨i', rfl⟩
          simp [hseps'_get i', ite_eq_right (by omega : i' ≠ j')]
        have hhi' : childHi hi seps' i = childHi hi seps i := by
          simp [childHi_eq, hseps'_get i, ite_eq_right (by omega : i ≠ j')]
        rw [hget, hlo', hhi']; exact hwf.2 i (by omega)

/-- Specification of `fixUnderflowSucc`: rebalances child `j' + 1` underflowing to `c0` against
left sibling `sib = cs[j']`. -/
theorem fixUnderflowSucc_spec {nid h' : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {seps : List ℝ} {cs : List BTree} {j' : ℕ} (hj : j' + 1 < cs.length)
    {c0 : BTree} {nextId nextId' : ℕ} {M₀ : Finset ℕ}
    (hwf : (BTree.node nid seps cs).WF (h' + 2) lo hi)
    (hids : (BTree.node nid seps cs).IdsWF nextId)
    (hle_id : nextId ≤ nextId')
    (hc0_wf : c0.WF h' (childLo lo seps (j' + 1)) (childHi hi seps (j' + 1)))
    (hc0_ids : c0.IdsWF nextId')
    (hc0_sub : ∀ lid ∈ c0.idList, lid ∈ (cs[j' + 1]'hj).idList ∨ nextId ≤ lid)
    (hM₀ : ∀ lid ∈ (cs[j' + 1]'hj).idList, lid ∉ M₀ → lid ∈ c0.idList →
      c0.internalNodeAt lid = (cs[j' + 1]'hj).internalNodeAt lid)
    (hpot₀ : (nextId' - nextId) + M₀.card + 2 * c0.potential + 2 ≤
      2 * (cs[j' + 1]'hj).potential) :
    let orig := BTree.node nid seps cs
    let hj_s : j' < seps.length := by have := hwf.2.2.1; omega
    let sib := cs[j']'(by omega)
    let sMid := seps[j']'hj_s
    let expLeaves := (cs.take j').flatMap BTree.leaves ++ sib.leaves ++ c0.leaves ++
      (cs.drop (j' + 2)).flatMap BTree.leaves
    match fixUnderflowSucc nid seps cs j' sib sMid c0 nextId' with
    | .ok t' nextId'' =>
        t'.WF (h' + 2) lo hi ∧
        t'.rootId = nid ∧
        t'.leaves = expLeaves ∧
        nextId ≤ nextId'' ∧
        t'.IdsWF nextId'' ∧
        (∀ lid ∈ t'.idList, lid ∈ orig.idList ∨ nextId ≤ lid) ∧
        ∃ M : Finset ℕ,
          (∀ lid ∈ orig.idList, lid ∉ M → lid ∈ t'.idList →
            t'.internalNodeAt lid = orig.internalNodeAt lid) ∧
          (nextId'' - nextId) + M.card + 2 * t'.potential ≤ 2 * orig.potential + 6
    | .underflow u nextId'' =>
        u.WF (h' + 1) lo hi ∧
        u.leaves = expLeaves ∧
        nextId ≤ nextId'' ∧
        u.IdsWF nextId'' ∧
        (∀ lid ∈ u.idList, lid ∈ orig.idList ∨ nextId ≤ lid) ∧
        ∃ M : Finset ℕ,
          (∀ lid ∈ orig.idList, lid ∉ M → lid ∈ u.idList →
            u.internalNodeAt lid = orig.internalNodeAt lid) ∧
          (nextId'' - nextId) + M.card + 2 * u.potential + 2 ≤ 2 * orig.potential
    | .deleted _ => False := by
  classical
  intro orig hj_s sib sMid expLeaves
  rcases hwf with ⟨h2, h5, hlen, hcs⟩
  set preCs := cs.take j'
  set postCs := cs.drop (j' + 2)
  set old1 := cs[j' + 1]'hj
  have hcs_split : cs = preCs ++ sib :: old1 :: postCs := by
    have h1 := (List.take_append_drop j' cs).symm
    have h2' : cs.drop j' = sib :: cs.drop (j' + 1) := List.drop_eq_getElem_cons (by omega)
    have h3' : cs.drop (j' + 1) = old1 :: postCs := List.drop_eq_getElem_cons hj
    rw [h2', h3'] at h1; exact h1
  have hsib_wf : sib.WF (h' + 1) (childLo lo seps j') (sMid : WithTop ℝ) := by
    have := hcs j' (by omega)
    simpa [sib, sMid, childHi_eq, List.getElem?_eq_getElem hj_s] using this
  have hc0_wf' : c0.WF h' (sMid : WithBot ℝ) (childHi hi seps (j' + 1)) := by
    simpa [sMid, List.getElem?_eq_getElem hj_s] using hc0_wf
  -- Decompose `orig` into `nid :: preFm ++ sib.idList ++ old1.idList ++ postFm`.
  have hfm_orig : cs.flatMap BTree.idList =
      preCs.flatMap BTree.idList ++ (sib.idList ++ (old1.idList ++ postCs.flatMap BTree.idList))
        := by
    have h1 := congrArg (List.flatMap BTree.idList) hcs_split
    simp only [List.flatMap_append, List.flatMap_cons] at h1
    exact h1
  have hpot_orig : (cs.map BTree.potential).sum =
      (preCs.map BTree.potential).sum + sib.potential + old1.potential +
        (postCs.map BTree.potential).sum := by
    have h1 := congrArg (fun x ↦ (x.map BTree.potential).sum) hcs_split
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1
    omega
  cases hsib_eq : sib with
  | leaf _ _ _ => rw [hsib_eq] at hsib_wf; exact hsib_wf.elim
  | node sid sSeps sCs =>
    rw [hsib_eq] at hsib_wf hfm_orig hpot_orig
    have hexp_eq : expLeaves = preCs.flatMap BTree.leaves ++
        (BTree.node sid sSeps sCs).leaves ++ c0.leaves ++ postCs.flatMap BTree.leaves := by
      simp only [expLeaves, preCs, postCs, hsib_eq]
    rcases hsib_wf with ⟨hs2, hs5, hslen, hscs⟩
    have horig_nd := hids.1
    have horig_lt := hids.2
    have hnid_lt : nid < nextId := horig_lt nid (by simp)
    have hnd0 := horig_nd
    rw [BTree.idList_node, List.nodup_cons] at hnd0
    have hfm_nd_all := hnd0.2
    have hnid_not_fm : nid ∉ cs.flatMap BTree.idList := hnd0.1
    have hfm_orig2 : cs.flatMap BTree.idList =
        preCs.flatMap BTree.idList ++
          (sid :: (sCs.flatMap BTree.idList ++ (old1.idList ++ postCs.flatMap BTree.idList))) := by
      simpa [List.append_assoc] using hfm_orig
    have hnd := hfm_nd_all
    rw [hfm_orig2, List.nodup_append, List.nodup_cons, List.nodup_append,
      List.nodup_append] at hnd
    rcases hnd with ⟨hpre_nd, ⟨hsid_not, hsCs_nd, ⟨hold1_nd, hpost_nd, hd_o1_post⟩,
      hd_sCs_rest⟩, hd_pre_rest⟩
    have hpre_lt : ∀ lid ∈ preCs.flatMap BTree.idList, lid < nextId := fun lid hl ↦
      horig_lt lid (by
        simp only [BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp [hl])
    have hpost_lt : ∀ lid ∈ postCs.flatMap BTree.idList, lid < nextId := fun lid hl ↦
      horig_lt lid (by
        simp only [BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp [hl])
    have hsCs_lt : ∀ lid ∈ sCs.flatMap BTree.idList, lid < nextId := fun lid hl ↦
      horig_lt lid (by
        simp only [BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp [hl])
    have hsid_lt : sid < nextId :=
      horig_lt sid (by simp only [BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp)
    have hnid_not_pre : nid ∉ preCs.flatMap BTree.idList := fun h ↦
      hnid_not_fm (by rw [hfm_orig2]; simp [h])
    have hnid_not_post : nid ∉ postCs.flatMap BTree.idList := fun h ↦
      hnid_not_fm (by rw [hfm_orig2]; simp [h])
    have hnid_not_sCs : nid ∉ sCs.flatMap BTree.idList := fun h ↦
      hnid_not_fm (by rw [hfm_orig2]; simp [h])
    have hnid_ne_sid : nid ≠ sid := fun heq ↦
      hnid_not_fm (by rw [hfm_orig2]; simp [heq])
    have hnid_not_c0 : nid ∉ c0.idList := fun h ↦ by
      rcases hc0_sub nid h with h1 | h2
      · exact hnid_not_fm (by rw [hfm_orig2]; simp [h1])
      · omega
    have hsid_not_c0 : sid ∉ c0.idList := fun h ↦ by
      rcases hc0_sub sid h with h1 | h2
      · exact hsid_not (by simp [h1])
      · omega
    have hc0_disj_pre : List.Disjoint c0.idList (preCs.flatMap BTree.idList) := fun a ha hb ↦ by
      rcases hc0_sub a ha with h1 | h2
      · exact hd_pre_rest a hb a (by simp [h1]) rfl
      · have := hpre_lt a hb; omega
    have hc0_disj_sCs : List.Disjoint c0.idList (sCs.flatMap BTree.idList) := fun a ha hb ↦ by
      rcases hc0_sub a ha with h1 | h2
      · exact hd_sCs_rest a hb a (by simp [h1]) rfl
      · have := hsCs_lt a hb; omega
    have hc0_disj_post : List.Disjoint c0.idList (postCs.flatMap BTree.idList) := fun a ha hb ↦ by
      rcases hc0_sub a ha with h1 | h2
      · exact hd_o1_post a h1 a hb rfl
      · have := hpost_lt a hb; omega
    have horig_in_pre : ∀ c ∈ preCs, ∀ lid ∈ c.idList,
        orig.internalNodeAt lid = c.internalNodeAt lid := fun c hc lid hl ↦
      internalNodeAt_of_mem_child horig_nd (by rw [hcs_split]; simp [hc]) hl
    have horig_in_post : ∀ c ∈ postCs, ∀ lid ∈ c.idList,
        orig.internalNodeAt lid = c.internalNodeAt lid := fun c hc lid hl ↦
      internalNodeAt_of_mem_child horig_nd (by rw [hcs_split]; simp [hc]) hl
    have horig_in_old1 : ∀ lid ∈ old1.idList,
        orig.internalNodeAt lid = old1.internalNodeAt lid := fun lid hl ↦
      internalNodeAt_of_mem_child horig_nd (by rw [hcs_split]; simp) hl
    have hsib_nd : (BTree.node sid sSeps sCs).idList.Nodup := by
      simp only [BTree.idList_node, List.nodup_cons]
      exact ⟨fun h ↦ hsid_not (List.mem_append_left _ h), hsCs_nd⟩
    have horig_in_sCs : ∀ c ∈ sCs, ∀ lid ∈ c.idList,
        orig.internalNodeAt lid = c.internalNodeAt lid := fun c hc lid hl ↦ by
      rw [internalNodeAt_of_mem_child (c := BTree.node sid sSeps sCs) horig_nd
          (by rw [hcs_split, hsib_eq]; simp)
          (by simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨c, hc,
            hl⟩)]
      exact internalNodeAt_of_mem_child hsib_nd hc hl
    have hsub_all : ∀ lid, lid ∈ preCs.flatMap BTree.idList ∨ lid ∈ sCs.flatMap BTree.idList ∨
        lid ∈ c0.idList ∨ lid ∈ postCs.flatMap BTree.idList →
        lid ∈ orig.idList ∨ nextId ≤ lid := by
      intro lid h
      rcases h with h1 | h2 | h3 | h4
      · exact Or.inl (by
          simp only [orig, BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp [h1])
      · exact Or.inl (by
          simp only [orig, BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp [h2])
      · rcases hc0_sub lid h3 with ha | hb
        · exact Or.inl (by
            simp only [orig, BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp [ha])
        · exact Or.inr hb
      · exact Or.inl (by
          simp only [orig, BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp [h4])
    rw [fixUnderflowSucc_node]
    dsimp only
    by_cases hsle3 : sCs.length ≤ 3
    · -- Case 1: Merge `c0` onto the right of `sib` (`sCs.length ∈ {2, 3} → {3, 4}`).
      rw [ite_eq_left hsle3]
      set sib' := BTree.node sid (sSeps ++ [sMid]) (sCs ++ [c0])
      have hsib'_wf : sib'.WF (h' + 1) (childLo lo seps j') (childHi hi seps (j' + 1)) := by
        refine ⟨by simp; omega, by simp; omega, by simp; omega, fun i hi' ↦ ?_⟩
        by_cases hilt : i < sCs.length
        · have hget : (sCs ++ [c0])[i]'hi' = sCs[i]'hilt := List.getElem_append_left hilt
          have hlo' : childLo (childLo lo seps j') (sSeps ++ [sMid]) i =
              childLo (childLo lo seps j') sSeps i := by
            cases i with
            | zero => rfl
            | succ i' =>
              simp [List.getElem?_append_left (by omega : i' < sSeps.length)]
          have hhi' : childHi (childHi hi seps (j' + 1)) (sSeps ++ [sMid]) i =
              childHi (sMid : WithTop ℝ) sSeps i := by
            by_cases his : i < sSeps.length
            · simp [childHi_eq, List.getElem?_append_left his, List.getElem?_eq_getElem his]
            · have hieq : i = sSeps.length := by omega
              subst hieq
              simp [childHi_eq]
          rw [hget, hlo', hhi']; exact hscs i hilt
        · have hieq : i = sCs.length := by simp at hi'; omega
          subst hieq
          have hget : (sCs ++ [c0])[sCs.length]'hi' = c0 := by simp
          have hlo' : childLo (childLo lo seps j') (sSeps ++ [sMid]) sCs.length =
              (sMid : WithBot ℝ) := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : sCs.length ≠ 0) with ⟨r, hr⟩
            have hr_eq : r = sSeps.length := by omega
            rw [hr, hr_eq]; simp
          have hhi' : childHi (childHi hi seps (j' + 1)) (sSeps ++ [sMid]) sCs.length =
              childHi hi seps (j' + 1) := by
            have hnone : (sSeps ++ [sMid])[sCs.length]? = none :=
              List.getElem?_eq_none (by simp; omega)
            simp [childHi_eq, hnone]
          rw [hget, hlo', hhi']; exact hc0_wf'
      have hsib'_ids : sib'.IdsWF nextId' := by
        apply idsWF_node_of_flatMap
        · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_append, not_or]
          exact ⟨fun h ↦ hsid_not (List.mem_append_left _ h), hsid_not_c0⟩
        · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.nodup_append]
          exact ⟨hsCs_nd, hc0_ids.1, fun a ha b hb heq ↦ hc0_disj_sCs hb (heq ▸ ha)⟩
        · exact lt_of_lt_of_le hsid_lt hle_id
        · intro lid hl
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_append] at hl
          rcases hl with h1 | h2
          · exact lt_of_lt_of_le (hsCs_lt lid h1) hle_id
          · exact hc0_ids.2 lid h2
      have hsib'_pot : sib'.potential = (sCs.map BTree.potential).sum + c0.potential := by
        simp only [sib', BTree.potential_node, List.length_append, List.length_singleton,
          List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil]
        have hphi : btreeDegPhi (sCs.length + 1) = 0 := by
          rw [btreeDegPhi_eq, ite_eq_right (by omega)]
        omega
      have hsib'_leaves : sib'.leaves = (BTree.node sid sSeps sCs).leaves ++ c0.leaves := by
        simp [sib']
      set newCs := preCs ++ sib' :: postCs
      set newSeps := seps.take j' ++ seps.drop (j' + 1)
      have hnewCs_len : newCs.length = cs.length - 1 := by
        simp only [newCs, preCs, postCs, List.length_append, List.length_cons, List.length_take,
          List.length_drop]; omega
      by_cases hle1 : newCs.length ≤ 1
      · -- `cs.length = 2`, `j' = 0`, `preCs = []`, `postCs = []`: return `.underflow sib' nextId'`.
        rw [ite_eq_left hle1]
        have hcs2 : cs.length = 2 := by omega
        have hj0 : j' = 0 := by omega
        have hpre_nil : preCs = [] := by simp [preCs, hj0]
        have hpost_nil : postCs = [] := List.drop_eq_nil_of_le (by omega)
        have hlo_eq : childLo lo seps j' = lo := by simp [hj0]
        have hhi_eq : childHi hi seps (j' + 1) = hi := by
          have : seps[j' + 1]? = none := List.getElem?_eq_none (by omega)
          simp [childHi_eq, this]
        rw [hlo_eq, hhi_eq] at hsib'_wf
        have hphi_orig : btreeDegPhi cs.length = 1 := by simp [btreeDegPhi_eq, hcs2]
        have hcard_le : (insert sid M₀).card ≤ M₀.card + 1 := Finset.card_insert_le sid M₀
        refine ⟨hsib'_wf, by rw [hexp_eq, hpre_nil, hpost_nil, hsib'_leaves]; simp,
          hle_id, hsib'_ids, ?_, insert sid M₀, ?_, ?_⟩
        · intro lid hl
          simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.mem_append] at hl
          rcases hl with rfl | h1 | h2
          · exact Or.inl (by
              simp only [orig, BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp)
          · exact hsub_all lid (Or.inr (Or.inl h1))
          · exact hsub_all lid (Or.inr (Or.inr (Or.inl h2)))
        · intro lid hlid_orig hnotM hlid_u
          have hne_sid : lid ≠ sid := fun h ↦ hnotM (by simp [h])
          have hnotM₀ : lid ∉ M₀ := fun h ↦ hnotM (by simp [h])
          simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.mem_append] at hlid_u
          rcases hlid_u with rfl | h1 | h2
          · exact absurd rfl hne_sid
          · rcases List.mem_flatMap.mp h1 with ⟨c, hc, hlc⟩
            rw [internalNodeAt_of_mem_child (c := c) hsib'_ids.1 (by simp [hc]) hlc,
              horig_in_sCs c hc lid hlc]
          · rw [internalNodeAt_of_mem_child (c := c0) hsib'_ids.1 (by simp) h2]
            rcases hc0_sub lid h2 with h_o1 | h_new
            · rw [horig_in_old1 lid h_o1]; exact hM₀ lid h_o1 hnotM₀ h2
            · have := horig_lt lid hlid_orig; omega
        · simp only [orig, BTree.potential_node, hphi_orig, hpot_orig, hsib'_pot,
            hpre_nil, hpost_nil] at hpot₀ ⊢
          omega
      · -- `cs.length ≥ 3`: return `.ok (node nid newSeps newCs) nextId'`.
        rw [ite_eq_right hle1]
        set t' := BTree.node nid newSeps newCs
        have hm_wf := childrenWF_mergePair ⟨hlen, hcs⟩ hj hsib'_wf
        have ht'_wf : t'.WF (h' + 2) lo hi := ⟨by omega, by omega, hm_wf.1, hm_wf.2⟩
        have ht'_ids : t'.IdsWF nextId' := by
          apply idsWF_node_of_flatMap
          · simp only [newCs, List.flatMap_append, List.flatMap_cons, sib', BTree.idList_node,
              List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, not_or]
            exact ⟨hnid_not_pre, ⟨hnid_ne_sid, hnid_not_sCs, hnid_not_c0⟩, hnid_not_post⟩
          · simp only [newCs, List.flatMap_append, List.flatMap_cons, List.nodup_append]
            refine ⟨hpre_nd, ⟨hsib'_ids.1, hpost_nd, ?_⟩, ?_⟩
            · intro a ha b hb heq; subst heq
              simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_append,
                List.flatMap_cons,
                List.flatMap_nil, List.append_nil, List.mem_append] at ha
              rcases ha with rfl | h1 | h2
              · exact hsid_not (by simp [hb])
              · exact hd_sCs_rest a h1 a (by simp [hb]) rfl
              · exact hc0_disj_post h2 hb
            · intro a ha b hb heq; subst heq
              simp only [List.mem_append, sib', BTree.idList_node, List.mem_cons,
                List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
              rcases hb with (rfl | h1 | h2) | h3
              · exact hd_pre_rest a ha a (by simp) rfl
              · exact hd_pre_rest a ha a (by simp [h1]) rfl
              · exact hc0_disj_pre h2 ha
              · exact hd_pre_rest a ha a (by simp [h3]) rfl
          · exact lt_of_lt_of_le hnid_lt hle_id
          · intro lid hl
            simp only [newCs, List.flatMap_append, List.flatMap_cons, List.mem_append] at hl
            rcases hl with h1 | h2 | h3
            · exact lt_of_lt_of_le (hpre_lt lid h1) hle_id
            · exact hsib'_ids.2 lid h2
            · exact lt_of_lt_of_le (hpost_lt lid h3) hle_id
        have hphi_le : btreeDegPhi newCs.length ≤ btreeDegPhi cs.length + 1 := by
          rw [btreeDegPhi_eq, btreeDegPhi_eq]; split_ifs <;> omega
        have hcard_le : (insert nid (insert sid M₀)).card ≤ M₀.card + 2 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        refine ⟨ht'_wf, rfl, by
          rw [hexp_eq]; simp [t', newCs, hsib'_leaves, List.append_assoc],
          hle_id, ht'_ids, ?_, insert nid (insert sid M₀), ?_, ?_⟩
        · intro lid hl
          simp only [t', newCs, BTree.idList_node, List.mem_cons, List.flatMap_append,
            List.flatMap_cons,
            sib', List.flatMap_nil, List.append_nil, List.mem_append] at hl
          rcases hl with rfl | h1 | (rfl | h2 | h3) | h4
          · exact Or.inl (by simp [orig])
          · exact hsub_all lid (Or.inl h1)
          · exact Or.inl (by
              simp only [orig, BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp)
          · exact hsub_all lid (Or.inr (Or.inl h2))
          · exact hsub_all lid (Or.inr (Or.inr (Or.inl h3)))
          · exact hsub_all lid (Or.inr (Or.inr (Or.inr h4)))
        · intro lid hlid_orig hnotM hlid_t'
          have hne_nid : lid ≠ nid := fun h ↦ hnotM (by simp [h])
          have hne_sid : lid ≠ sid := fun h ↦ hnotM (by simp [h])
          have hnotM₀ : lid ∉ M₀ := fun h ↦ hnotM (by simp [h])
          simp only [t', newCs, BTree.idList_node, List.mem_cons, List.flatMap_append,
            List.flatMap_cons,
            sib', List.flatMap_nil, List.append_nil, List.mem_append] at hlid_t'
          rcases hlid_t' with rfl | h1 | (rfl | h2 | h3) | h4
          · exact absurd rfl hne_nid
          · rcases List.mem_flatMap.mp h1 with ⟨c, hc, hlc⟩
            rw [internalNodeAt_of_mem_child (c := c) ht'_ids.1 (by simp [newCs, hc]) hlc,
              horig_in_pre c hc lid hlc]
          · exact absurd rfl hne_sid
          · rcases List.mem_flatMap.mp h2 with ⟨c, hc, hlc⟩
            rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp [newCs])
              (by simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_append,
                List.mem_append, List.mem_flatMap]; exact Or.inr (Or.inl ⟨c, hc, hlc⟩)),
              internalNodeAt_of_mem_child (c := c) hsib'_ids.1 (by simp [hc]) hlc,
              horig_in_sCs c hc lid hlc]
          · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp [newCs])
              (by simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.mem_append]; exact Or.inr (Or.inr h3)),
              internalNodeAt_of_mem_child (c := c0) hsib'_ids.1 (by simp) h3]
            rcases hc0_sub lid h3 with h_o1 | h_new
            · rw [horig_in_old1 lid h_o1]; exact hM₀ lid h_o1 hnotM₀ h3
            · have := horig_lt lid hlid_orig; omega
          · rcases List.mem_flatMap.mp h4 with ⟨c, hc, hlc⟩
            rw [internalNodeAt_of_mem_child (c := c) ht'_ids.1 (by simp [newCs, hc]) hlc,
              horig_in_post c hc lid hlc]
        · simp only [orig, t', BTree.potential_node, hpot_orig]
          have hsum_new : (newCs.map BTree.potential).sum =
              (preCs.map BTree.potential).sum + sib'.potential + (postCs.map BTree.potential).sum
              := by
            simp only [newCs, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
            omega
          omega
    · rw [ite_eq_right hsle3]
      by_cases hs4 : sCs.length = 4
      · -- Case 2: Steal 1 child (`4 + 1 → 3 + 2`).
        rw [ite_eq_left hs4]
        rcases hsSeps_eq : sSeps with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | _⟩⟩⟩
        · simp [hsSeps_eq, hs4] at hslen
        · simp [hsSeps_eq, hs4] at hslen
        · simp [hsSeps_eq, hs4] at hslen
        · rcases hsCs_eq : sCs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | _⟩⟩⟩⟩
          · simp [hsCs_eq] at hs4
          · simp [hsCs_eq] at hs4
          · simp [hsCs_eq] at hs4
          · simp [hsCs_eq] at hs4
          · set sib' := BTree.node sid [u0, u1] [e0, e1, e2]
            set w := BTree.node nextId' [sMid] [e3, c0]
            set newSeps := seps.take j' ++ u2 :: seps.drop (j' + 1)
            set newCs := preCs ++ sib' :: w :: postCs
            set t' := BTree.node nid newSeps newCs
            have he0_wf : e0.WF h' (childLo lo seps j') (u0 : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 0 (by simp [hsCs_eq])
            have he1_wf : e1.WF h' (u0 : WithBot ℝ) (u1 : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 1 (by simp [hsCs_eq])
            have he2_wf : e2.WF h' (u1 : WithBot ℝ) (u2 : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 2 (by simp [hsCs_eq])
            have he3_wf : e3.WF h' (u2 : WithBot ℝ) (sMid : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 3 (by simp [hsCs_eq])
            have hsib'_wf : sib'.WF (h' + 1) (childLo lo seps j') (u2 : WithTop ℝ) := by
              refine ⟨by simp, by simp, by simp, fun i hi' ↦ ?_⟩
              simp at hi'; interval_cases i
              · simpa [childHi_eq] using he0_wf
              · simpa [childHi_eq] using he1_wf
              · simpa [childHi_eq] using he2_wf
            have hw_wf : w.WF (h' + 1) (u2 : WithBot ℝ) (childHi hi seps (j' + 1)) := by
              refine ⟨by simp, by simp, by simp, fun i hi' ↦ ?_⟩
              simp at hi'; interval_cases i
              · simpa [childHi_eq] using he3_wf
              · simpa [childHi_eq] using hc0_wf'
            have hrep_wf := childrenWF_replacePair ⟨hlen, hcs⟩ hj hsib'_wf hw_wf
            have hnewCs_len : newCs.length = cs.length := by
              simp only [newCs, preCs, postCs, List.length_append, List.length_cons,
                List.length_take, List.length_drop]; omega
            have ht'_wf : t'.WF (h' + 2) lo hi := ⟨by omega, by omega, hrep_wf.1, hrep_wf.2⟩
            have hsCs_fm : sCs.flatMap BTree.idList =
                e0.idList ++ (e1.idList ++ (e2.idList ++ e3.idList)) := by
              simp [hsCs_eq]
            have hnd_e := hsCs_nd
            rw [hsCs_fm, List.nodup_append, List.nodup_append, List.nodup_append] at hnd_e
            rcases hnd_e with ⟨he0_nd, ⟨he1_nd, ⟨he2_nd, he3_nd, hd23⟩, hd123⟩, hd0123⟩
            have hsib'_ids : sib'.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · intro h
                have : sid ∈ sCs.flatMap BTree.idList := by
                  rw [hsCs_fm]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    List.mem_append] at h ⊢
                  rcases h with h0 | h1 | h2
                  · exact Or.inl h0
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inr (Or.inr (Or.inl h2))
                exact hsid_not (List.mem_append_left _ this)
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.nodup_append]
                exact ⟨he0_nd, ⟨he1_nd, he2_nd,
                  fun a ha b hb heq ↦ hd123 a ha b (by simp [hb]) heq⟩,
                  fun a ha b hb heq ↦ hd0123 a ha b (by
                    rcases List.mem_append.mp hb with h1 | h2
                    · simp [h1]
                    · simp [h2]) heq⟩
              · omega
              · intro lid hl
                have : lid ∈ sCs.flatMap BTree.idList := by
                  rw [hsCs_fm]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    List.mem_append] at hl ⊢
                  rcases hl with h0 | h1 | h2
                  · exact Or.inl h0
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inr (Or.inr (Or.inl h2))
                exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hsCs_lt lid this) hle_id)
            have hw_ids : w.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
                  not_or]
                exact ⟨fun h ↦ by have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h]); omega,
                  fun h ↦ by have := hc0_ids.2 nextId' h; omega⟩
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
                exact ⟨he3_nd, hc0_ids.1, fun a ha b hb heq ↦
                  hc0_disj_sCs hb (by rw [hsCs_fm]; simp [heq ▸ ha])⟩
              · omega
              · intro lid hl
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.mem_append] at hl
                rcases hl with h1 | h2
                · exact Nat.lt_succ_of_lt
                    (lt_of_lt_of_le (hsCs_lt lid (by rw [hsCs_fm]; simp [h1])) hle_id)
                · exact Nat.lt_succ_of_lt (hc0_ids.2 lid h2)
            have ht'_ids : t'.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · intro h
                simp only [newCs, List.flatMap_append, List.flatMap_cons, sib', w,
                  BTree.idList_node,
                  List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons] at h
                rcases h with hpre | (h_eq | h0 | h1 | h2) | (h_eq | h3 | hc0) | hpost
                · exact hnid_not_pre hpre
                · exact hnid_ne_sid h_eq
                · exact hnid_not_sCs (by rw [hsCs_fm]; simp [h0])
                · exact hnid_not_sCs (by rw [hsCs_fm]; simp [h1])
                · exact hnid_not_sCs (by rw [hsCs_fm]; simp [h2])
                · omega
                · exact hnid_not_sCs (by rw [hsCs_fm]; simp [h3])
                · exact hnid_not_c0 hc0
                · exact hnid_not_post hpost
              · simp only [newCs, List.flatMap_append, List.flatMap_cons, List.nodup_append]
                refine ⟨hpre_nd, ⟨hsib'_ids.1, ⟨hw_ids.1, hpost_nd, ?_⟩, ?_⟩, ?_⟩
                · intro a ha b hb heq; subst heq
                  simp only [w, BTree.idList_node, List.mem_cons, List.flatMap_cons,
                    List.flatMap_nil,
                    List.append_nil, List.mem_append] at ha
                  rcases ha with heq' | h3 | hc0
                  · rw [heq'] at hb; have := hpost_lt nextId' hb; omega
                  · exact hd_sCs_rest a (by rw [hsCs_fm]; simp [h3]) a (by simp [hb]) rfl
                  · exact hc0_disj_post hc0 hb
                · intro a ha b hb heq; subst heq
                  simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_cons,
                    List.flatMap_nil,
                    List.append_nil, List.mem_append] at ha
                  simp only [List.mem_append, w, BTree.idList_node, List.mem_cons,
                    List.flatMap_cons,
                    List.flatMap_nil, List.append_nil] at hb
                  rcases ha with heq' | h0 | h1 | h2
                  · rw [heq'] at hb
                    rcases hb with (heq2 | h3 | hc0) | hp
                    · omega
                    · exact hsid_not (by rw [hsCs_fm]; simp [h3])
                    · exact hsid_not_c0 hc0
                    · exact hsid_not (by simp [hp])
                  · rcases hb with (heq2 | h3 | hc0) | hp
                    · rw [heq2] at h0; have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h0]); omega
                    · exact hd0123 a h0 a (by simp [h3]) rfl
                    · exact hc0_disj_sCs hc0 (by rw [hsCs_fm]; simp [h0])
                    · exact hd_sCs_rest a (by rw [hsCs_fm]; simp [h0]) a (by simp [hp]) rfl
                  · rcases hb with (heq2 | h3 | hc0) | hp
                    · rw [heq2] at h1; have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h1]); omega
                    · exact hd123 a h1 a (by simp [h3]) rfl
                    · exact hc0_disj_sCs hc0 (by rw [hsCs_fm]; simp [h1])
                    · exact hd_sCs_rest a (by rw [hsCs_fm]; simp [h1]) a (by simp [hp]) rfl
                  · rcases hb with (heq2 | h3 | hc0) | hp
                    · rw [heq2] at h2; have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h2]); omega
                    · exact hd23 a h2 a h3 rfl
                    · exact hc0_disj_sCs hc0 (by rw [hsCs_fm]; simp [h2])
                    · exact hd_sCs_rest a (by rw [hsCs_fm]; simp [h2]) a (by simp [hp]) rfl
                · intro a ha b hb heq; subst heq
                  simp only [List.mem_append, sib', w, BTree.idList_node, List.mem_cons,
                    List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
                  rcases hb with (heq' | h0 | h1 | h2) | (heq' | h3 | hc0) | hp
                  · rw [heq'] at ha; exact hd_pre_rest sid ha sid (by simp) rfl
                  · exact hd_pre_rest a ha a (by rw [hsCs_fm]; simp [h0]) rfl
                  · exact hd_pre_rest a ha a (by rw [hsCs_fm]; simp [h1]) rfl
                  · exact hd_pre_rest a ha a (by rw [hsCs_fm]; simp [h2]) rfl
                  · rw [heq'] at ha; have := hpre_lt nextId' ha; omega
                  · exact hd_pre_rest a ha a (by rw [hsCs_fm]; simp [h3]) rfl
                  · exact hc0_disj_pre hc0 ha
                  · exact hd_pre_rest a ha a (by simp [hp]) rfl
              · omega
              · intro lid hl
                simp only [newCs, List.flatMap_append, List.flatMap_cons, List.mem_append] at hl
                rcases hl with h1 | h2 | h3 | h4
                · exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hpre_lt lid h1) hle_id)
                · exact hsib'_ids.2 lid h2
                · exact hw_ids.2 lid h3
                · exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hpost_lt lid h4) hle_id)
            have hcard_le : (insert nid (insert sid M₀)).card ≤ M₀.card + 2 :=
              le_trans (Finset.card_insert_le _ _)
                (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
            refine ⟨ht'_wf, rfl, by
              rw [hexp_eq]; simp [hsCs_eq, preCs, postCs, List.append_assoc],
              by omega, ht'_ids, ?_, insert nid (insert sid M₀), ?_, ?_⟩
            · intro lid hl
              simp only [BTree.idList_node, List.mem_cons, List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hl
              rcases hl with rfl | hpre | (rfl | h0 | h1 | h2) | (rfl | h3 | hc0) | hpost
              · exact Or.inl (by simp [orig])
              · exact hsub_all lid (Or.inl hpre)
              · exact Or.inl (by
                  simp only [orig, BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp)
              · exact hsub_all lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h0])))
              · exact hsub_all lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h1])))
              · exact hsub_all lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h2])))
              · exact Or.inr hle_id
              · exact hsub_all lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h3])))
              · exact hsub_all lid (Or.inr (Or.inr (Or.inl hc0)))
              · exact hsub_all lid (Or.inr (Or.inr (Or.inr hpost)))
            · intro lid hlid_orig hnotM hlid_t'
              have hne_nid : lid ≠ nid := fun h ↦ hnotM (by simp [h])
              have hne_sid : lid ≠ sid := fun h ↦ hnotM (by simp [h])
              have hnotM₀ : lid ∉ M₀ := fun h ↦ hnotM (by simp [h])
              have hne_new : lid ≠ nextId' := by have := horig_lt lid hlid_orig; omega
              simp only [BTree.idList_node, List.mem_cons, List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hlid_t'
              rcases hlid_t' with rfl | hpre | (rfl | h0 | h1 | h2) | (rfl | h3 | hc0) | hpost
              · exact absurd rfl hne_nid
              · rcases List.mem_flatMap.mp hpre with ⟨c, hc, hlc⟩
                rw [internalNodeAt_of_mem_child (c := c) ht'_ids.1
                    (List.mem_append_left _ hc) hlc,
                  horig_in_pre c hc lid hlc]
              · exact absurd rfl hne_sid
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp [newCs])
                  (by simp [sib', h0]),
                  internalNodeAt_of_mem_child (c := e0) hsib'_ids.1 (by simp) h0,
                  horig_in_sCs e0 (by simp [hsCs_eq]) lid h0]
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp [newCs])
                  (by simp [sib', h1]),
                  internalNodeAt_of_mem_child (c := e1) hsib'_ids.1 (by simp) h1,
                  horig_in_sCs e1 (by simp [hsCs_eq]) lid h1]
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp [newCs])
                  (by simp [sib', h2]),
                  internalNodeAt_of_mem_child (c := e2) hsib'_ids.1 (by simp) h2,
                  horig_in_sCs e2 (by simp [hsCs_eq]) lid h2]
              · exact absurd rfl hne_new
              · rw [internalNodeAt_of_mem_child (c := w) ht'_ids.1 (by simp [newCs])
                  (by simp [w, h3]),
                  internalNodeAt_of_mem_child (c := e3) hw_ids.1 (by simp) h3,
                  horig_in_sCs e3 (by simp [hsCs_eq]) lid h3]
              · rw [internalNodeAt_of_mem_child (c := w) ht'_ids.1 (by simp [newCs])
                  (by simp [w, hc0]),
                  internalNodeAt_of_mem_child (c := c0) hw_ids.1 (by simp) hc0]
                rcases hc0_sub lid hc0 with h_o1 | h_new
                · rw [horig_in_old1 lid h_o1]; exact hM₀ lid h_o1 hnotM₀ hc0
                · have := horig_lt lid hlid_orig; omega
              · rcases List.mem_flatMap.mp hpost with ⟨c, hc, hlc⟩
                rw [internalNodeAt_of_mem_child (c := c) ht'_ids.1
                    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
                    hlc,
                  horig_in_post c hc lid hlc]
            · have hphi2 : btreeDegPhi 2 = 1 := by decide
              have hphi3 : btreeDegPhi 3 = 0 := by decide
              have hphi4 : btreeDegPhi 4 = 0 := by decide
              have hlen_t' : (cs.take j' ++ BTree.node sid [u0, u1] [e0, e1, e2] ::
                  BTree.node nextId' [sMid] [e3, c0] :: cs.drop (j' + 2)).length = cs.length :=
                hnewCs_len
              simp only [orig, BTree.potential_node, hlen_t', hpot_orig, preCs, postCs, hsCs_eq,
                List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
                List.sum_nil, List.length_cons, List.length_nil, hphi2, hphi3, hphi4]
              omega
          · simp [hsCs_eq] at hs4
        · simp [hsSeps_eq, hs4] at hslen
      · -- Case 3: Steal 2 children (`5 + 1 → 3 + 3`).
        rw [ite_eq_right hs4]
        have hs5' : sCs.length = 5 := by omega
        rcases hsSeps_eq : sSeps with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩
        · simp [hsSeps_eq, hs5'] at hslen
        · simp [hsSeps_eq, hs5'] at hslen
        · simp [hsSeps_eq, hs5'] at hslen
        · simp [hsSeps_eq, hs5'] at hslen
        · rcases hsCs_eq : sCs with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | _⟩⟩⟩⟩⟩
          · simp [hsCs_eq] at hs5'
          · simp [hsCs_eq] at hs5'
          · simp [hsCs_eq] at hs5'
          · simp [hsCs_eq] at hs5'
          · simp [hsCs_eq] at hs5'
          · set sib' := BTree.node sid [u0, u1] [e0, e1, e2]
            set w := BTree.node nextId' [u3, sMid] [e3, e4, c0]
            set newSeps := seps.take j' ++ u2 :: seps.drop (j' + 1)
            set newCs := preCs ++ sib' :: w :: postCs
            set t' := BTree.node nid newSeps newCs
            have he0_wf : e0.WF h' (childLo lo seps j') (u0 : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 0 (by simp [hsCs_eq])
            have he1_wf : e1.WF h' (u0 : WithBot ℝ) (u1 : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 1 (by simp [hsCs_eq])
            have he2_wf : e2.WF h' (u1 : WithBot ℝ) (u2 : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 2 (by simp [hsCs_eq])
            have he3_wf : e3.WF h' (u2 : WithBot ℝ) (u3 : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 3 (by simp [hsCs_eq])
            have he4_wf : e4.WF h' (u3 : WithBot ℝ) (sMid : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 4 (by simp [hsCs_eq])
            have hsib'_wf : sib'.WF (h' + 1) (childLo lo seps j') (u2 : WithTop ℝ) := by
              refine ⟨by simp, by simp, by simp, fun i hi' ↦ ?_⟩
              simp at hi'; interval_cases i
              · simpa [childHi_eq] using he0_wf
              · simpa [childHi_eq] using he1_wf
              · simpa [childHi_eq] using he2_wf
            have hw_wf : w.WF (h' + 1) (u2 : WithBot ℝ) (childHi hi seps (j' + 1)) := by
              refine ⟨by simp, by simp, by simp, fun i hi' ↦ ?_⟩
              simp at hi'; interval_cases i
              · simpa [childHi_eq] using he3_wf
              · simpa [childHi_eq] using he4_wf
              · simpa [childHi_eq] using hc0_wf'
            have hrep_wf := childrenWF_replacePair ⟨hlen, hcs⟩ hj hsib'_wf hw_wf
            have hnewCs_len : newCs.length = cs.length := by
              simp only [newCs, preCs, postCs, List.length_append, List.length_cons,
                List.length_take, List.length_drop]; omega
            have ht'_wf : t'.WF (h' + 2) lo hi := ⟨by omega, by omega, hrep_wf.1, hrep_wf.2⟩
            have hsCs_fm : sCs.flatMap BTree.idList =
                e0.idList ++ (e1.idList ++ (e2.idList ++ (e3.idList ++ e4.idList))) := by
              simp [hsCs_eq]
            have hnd_e := hsCs_nd
            rw [hsCs_fm, List.nodup_append, List.nodup_append, List.nodup_append,
              List.nodup_append] at hnd_e
            rcases hnd_e with ⟨he0_nd, ⟨he1_nd, ⟨he2_nd, ⟨he3_nd, he4_nd, hd34⟩, hd234⟩, hd1234⟩,
              hd01234⟩
            have hsib'_ids : sib'.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · intro h
                have : sid ∈ sCs.flatMap BTree.idList := by
                  rw [hsCs_fm]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    List.mem_append] at h ⊢
                  rcases h with h0 | h1 | h2
                  · exact Or.inl h0
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inr (Or.inr (Or.inl h2))
                exact hsid_not (List.mem_append_left _ this)
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.nodup_append]
                exact ⟨he0_nd, ⟨he1_nd, he2_nd,
                  fun a ha b hb heq ↦ hd1234 a ha b (by simp [hb]) heq⟩,
                  fun a ha b hb heq ↦ hd01234 a ha b (by
                    rcases List.mem_append.mp hb with h1 | h2
                    · simp [h1]
                    · simp [h2]) heq⟩
              · omega
              · intro lid hl
                have : lid ∈ sCs.flatMap BTree.idList := by
                  rw [hsCs_fm]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                    List.mem_append] at hl ⊢
                  rcases hl with h0 | h1 | h2
                  · exact Or.inl h0
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inr (Or.inr (Or.inl h2))
                exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hsCs_lt lid this) hle_id)
            have hw_ids : w.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
                  not_or]
                exact ⟨fun h ↦ by have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h]); omega,
                  fun h ↦ by have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h]); omega,
                  fun h ↦ by have := hc0_ids.2 nextId' h; omega⟩
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.nodup_append]
                refine ⟨he3_nd, ⟨he4_nd, hc0_ids.1, fun a ha b hb heq ↦
                    hc0_disj_sCs hb (by rw [hsCs_fm]; simp [heq ▸ ha])⟩, fun a ha b hb heq ↦ ?_⟩
                subst heq
                rcases List.mem_append.mp hb with h4 | hc0
                · exact hd34 a ha a h4 rfl
                · exact hc0_disj_sCs hc0 (by rw [hsCs_fm]; simp [ha])
              · omega
              · intro lid hl
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.mem_append] at hl
                rcases hl with h1 | h2 | h3
                · exact Nat.lt_succ_of_lt
                    (lt_of_lt_of_le (hsCs_lt lid (by rw [hsCs_fm]; simp [h1])) hle_id)
                · exact Nat.lt_succ_of_lt
                    (lt_of_lt_of_le (hsCs_lt lid (by rw [hsCs_fm]; simp [h2])) hle_id)
                · exact Nat.lt_succ_of_lt (hc0_ids.2 lid h3)
            have ht'_ids : t'.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · intro h
                simp only [newCs, List.flatMap_append, List.flatMap_cons, sib', w,
                  BTree.idList_node,
                  List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons] at h
                rcases h with hpre | (h_eq | h0 | h1 | h2) | (h_eq | h3 | h4 | hc0) | hpost
                · exact hnid_not_pre hpre
                · exact hnid_ne_sid h_eq
                · exact hnid_not_sCs (by rw [hsCs_fm]; simp [h0])
                · exact hnid_not_sCs (by rw [hsCs_fm]; simp [h1])
                · exact hnid_not_sCs (by rw [hsCs_fm]; simp [h2])
                · omega
                · exact hnid_not_sCs (by rw [hsCs_fm]; simp [h3])
                · exact hnid_not_sCs (by rw [hsCs_fm]; simp [h4])
                · exact hnid_not_c0 hc0
                · exact hnid_not_post hpost
              · simp only [newCs, List.flatMap_append, List.flatMap_cons, List.nodup_append]
                refine ⟨hpre_nd, ⟨hsib'_ids.1, ⟨hw_ids.1, hpost_nd, ?_⟩, ?_⟩, ?_⟩
                · intro a ha b hb heq; subst heq
                  simp only [w, BTree.idList_node, List.mem_cons, List.flatMap_cons,
                    List.flatMap_nil,
                    List.append_nil, List.mem_append] at ha
                  rcases ha with heq' | h3 | h4 | hc0
                  · rw [heq'] at hb; have := hpost_lt nextId' hb; omega
                  · exact hd_sCs_rest a (by rw [hsCs_fm]; simp [h3]) a (by simp [hb]) rfl
                  · exact hd_sCs_rest a (by rw [hsCs_fm]; simp [h4]) a (by simp [hb]) rfl
                  · exact hc0_disj_post hc0 hb
                · intro a ha b hb heq; subst heq
                  simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_cons,
                    List.flatMap_nil,
                    List.append_nil, List.mem_append] at ha
                  simp only [List.mem_append, w, BTree.idList_node, List.mem_cons,
                    List.flatMap_cons,
                    List.flatMap_nil, List.append_nil] at hb
                  rcases ha with heq' | h0 | h1 | h2
                  · rw [heq'] at hb
                    rcases hb with (heq2 | h3 | h4 | hc0) | hp
                    · omega
                    · exact hsid_not (by rw [hsCs_fm]; simp [h3])
                    · exact hsid_not (by rw [hsCs_fm]; simp [h4])
                    · exact hsid_not_c0 hc0
                    · exact hsid_not (by simp [hp])
                  · rcases hb with (heq2 | h3 | h4 | hc0) | hp
                    · rw [heq2] at h0; have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h0]); omega
                    · exact hd01234 a h0 a (by simp [h3]) rfl
                    · exact hd01234 a h0 a (by simp [h4]) rfl
                    · exact hc0_disj_sCs hc0 (by rw [hsCs_fm]; simp [h0])
                    · exact hd_sCs_rest a (by rw [hsCs_fm]; simp [h0]) a (by simp [hp]) rfl
                  · rcases hb with (heq2 | h3 | h4 | hc0) | hp
                    · rw [heq2] at h1; have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h1]); omega
                    · exact hd1234 a h1 a (by simp [h3]) rfl
                    · exact hd1234 a h1 a (by simp [h4]) rfl
                    · exact hc0_disj_sCs hc0 (by rw [hsCs_fm]; simp [h1])
                    · exact hd_sCs_rest a (by rw [hsCs_fm]; simp [h1]) a (by simp [hp]) rfl
                  · rcases hb with (heq2 | h3 | h4 | hc0) | hp
                    · rw [heq2] at h2; have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h2]); omega
                    · exact hd234 a h2 a (by simp [h3]) rfl
                    · exact hd234 a h2 a (by simp [h4]) rfl
                    · exact hc0_disj_sCs hc0 (by rw [hsCs_fm]; simp [h2])
                    · exact hd_sCs_rest a (by rw [hsCs_fm]; simp [h2]) a (by simp [hp]) rfl
                · intro a ha b hb heq; subst heq
                  simp only [List.mem_append, sib', w, BTree.idList_node, List.mem_cons,
                    List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
                  rcases hb with (heq' | h0 | h1 | h2) | (heq' | h3 | h4 | hc0) | hp
                  · rw [heq'] at ha; exact hd_pre_rest sid ha sid (by simp) rfl
                  · exact hd_pre_rest a ha a (by rw [hsCs_fm]; simp [h0]) rfl
                  · exact hd_pre_rest a ha a (by rw [hsCs_fm]; simp [h1]) rfl
                  · exact hd_pre_rest a ha a (by rw [hsCs_fm]; simp [h2]) rfl
                  · rw [heq'] at ha; have := hpre_lt nextId' ha; omega
                  · exact hd_pre_rest a ha a (by rw [hsCs_fm]; simp [h3]) rfl
                  · exact hd_pre_rest a ha a (by rw [hsCs_fm]; simp [h4]) rfl
                  · exact hc0_disj_pre hc0 ha
                  · exact hd_pre_rest a ha a (by simp [hp]) rfl
              · omega
              · intro lid hl
                simp only [newCs, List.flatMap_append, List.flatMap_cons, List.mem_append] at hl
                rcases hl with h1 | h2 | h3 | h4
                · exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hpre_lt lid h1) hle_id)
                · exact hsib'_ids.2 lid h2
                · exact hw_ids.2 lid h3
                · exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hpost_lt lid h4) hle_id)
            have hcard_le : (insert nid (insert sid M₀)).card ≤ M₀.card + 2 :=
              le_trans (Finset.card_insert_le _ _)
                (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
            refine ⟨ht'_wf, rfl, by
              rw [hexp_eq]; simp [hsCs_eq, preCs, postCs, List.append_assoc],
              by omega, ht'_ids, ?_, insert nid (insert sid M₀), ?_, ?_⟩
            · intro lid hl
              simp only [BTree.idList_node, List.mem_cons, List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hl
              rcases hl with rfl | hpre | (rfl | h0 | h1 | h2) | (rfl | h3 | h4 | hc0) | hpost
              · exact Or.inl (by simp [orig])
              · exact hsub_all lid (Or.inl hpre)
              · exact Or.inl (by
                  simp only [orig, BTree.idList_node, List.mem_cons]; right; rw [hfm_orig2]; simp)
              · exact hsub_all lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h0])))
              · exact hsub_all lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h1])))
              · exact hsub_all lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h2])))
              · exact Or.inr hle_id
              · exact hsub_all lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h3])))
              · exact hsub_all lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h4])))
              · exact hsub_all lid (Or.inr (Or.inr (Or.inl hc0)))
              · exact hsub_all lid (Or.inr (Or.inr (Or.inr hpost)))
            · intro lid hlid_orig hnotM hlid_t'
              have hne_nid : lid ≠ nid := fun h ↦ hnotM (by simp [h])
              have hne_sid : lid ≠ sid := fun h ↦ hnotM (by simp [h])
              have hnotM₀ : lid ∉ M₀ := fun h ↦ hnotM (by simp [h])
              have hne_new : lid ≠ nextId' := by have := horig_lt lid hlid_orig; omega
              simp only [BTree.idList_node, List.mem_cons, List.flatMap_append,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hlid_t'
              rcases hlid_t' with rfl | hpre | (rfl | h0 | h1 | h2) | (rfl | h3 | h4 | hc0) | hpost
              · exact absurd rfl hne_nid
              · rcases List.mem_flatMap.mp hpre with ⟨c, hc, hlc⟩
                rw [internalNodeAt_of_mem_child (c := c) ht'_ids.1
                    (List.mem_append_left _ hc) hlc,
                  horig_in_pre c hc lid hlc]
              · exact absurd rfl hne_sid
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp [newCs])
                  (by simp [sib', h0]),
                  internalNodeAt_of_mem_child (c := e0) hsib'_ids.1 (by simp) h0,
                  horig_in_sCs e0 (by simp [hsCs_eq]) lid h0]
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp [newCs])
                  (by simp [sib', h1]),
                  internalNodeAt_of_mem_child (c := e1) hsib'_ids.1 (by simp) h1,
                  horig_in_sCs e1 (by simp [hsCs_eq]) lid h1]
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp [newCs])
                  (by simp [sib', h2]),
                  internalNodeAt_of_mem_child (c := e2) hsib'_ids.1 (by simp) h2,
                  horig_in_sCs e2 (by simp [hsCs_eq]) lid h2]
              · exact absurd rfl hne_new
              · rw [internalNodeAt_of_mem_child (c := w) ht'_ids.1 (by simp [newCs])
                  (by simp [w, h3]),
                  internalNodeAt_of_mem_child (c := e3) hw_ids.1 (by simp) h3,
                  horig_in_sCs e3 (by simp [hsCs_eq]) lid h3]
              · rw [internalNodeAt_of_mem_child (c := w) ht'_ids.1 (by simp [newCs])
                  (by simp [w, h4]),
                  internalNodeAt_of_mem_child (c := e4) hw_ids.1 (by simp) h4,
                  horig_in_sCs e4 (by simp [hsCs_eq]) lid h4]
              · rw [internalNodeAt_of_mem_child (c := w) ht'_ids.1 (by simp [newCs])
                  (by simp [w, hc0]),
                  internalNodeAt_of_mem_child (c := c0) hw_ids.1 (by simp) hc0]
                rcases hc0_sub lid hc0 with h_o1 | h_new
                · rw [horig_in_old1 lid h_o1]; exact hM₀ lid h_o1 hnotM₀ hc0
                · have := horig_lt lid hlid_orig; omega
              · rcases List.mem_flatMap.mp hpost with ⟨c, hc, hlc⟩
                rw [internalNodeAt_of_mem_child (c := c) ht'_ids.1
                    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
                    hlc,
                  horig_in_post c hc lid hlc]
            · have hphi3 : btreeDegPhi 3 = 0 := by decide
              have hphi5 : btreeDegPhi 5 = 1 := by decide
              have hlen_t' : (cs.take j' ++ BTree.node sid [u0, u1] [e0, e1, e2] ::
                  BTree.node nextId' [u3, sMid] [e3, e4, c0] :: cs.drop (j' + 2)).length =
                  cs.length := hnewCs_len
              simp only [orig, BTree.potential_node, hlen_t', hpot_orig, preCs, postCs, hsCs_eq,
                List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
                List.sum_nil, List.length_cons, List.length_nil, hphi3, hphi5]
              omega
          · simp [hsCs_eq] at hs5'
        · simp [hsSeps_eq, hs5'] at hslen

end Papers.arxiv_2502_17600
