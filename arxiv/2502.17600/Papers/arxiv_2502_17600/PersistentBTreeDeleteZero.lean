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
# Deletion Specification for `(2, 5)`-B+-Tree (`arXiv:2502.17600`, Section 4)

This module proves `BTree.deleteAux_spec` and `btreeDelete_spec`: deleting an existing key from a
well-formed `(2, 5)`-B+-tree preserves `(2, 5)`-well-formedness, sorted leaf order, ID freshness,
and satisfies the exact `O(1)` amortized node-creation + surviving-internal-node-modification bound
`(nextId' - nextId) + M.card + 2 * pot' ≤ 2 * pot + 6`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Helper lemmas on `ChildrenWF`, `idList`, and `internalNodeAt` for deletion -/

theorem childrenWF_sep_bounds {h' : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {seps : List ℝ} {cs : List BTree} (hwf : ChildrenWF h' lo hi seps cs)
    {j : ℕ} (hj : j < seps.length) :
    childLo lo seps j ≤ (seps[j]'hj : WithBot ℝ) ∧
    (seps[j]'hj : WithTop ℝ) ≤ childHi hi seps (j + 1) := by
  have h0 : j < cs.length := by have := hwf.1; omega
  have h1 : j + 1 < cs.length := by have := hwf.1; omega
  constructor
  · have hpos : 0 < (cs[j]'h0).leaves.length :=
      lt_of_lt_of_le (Nat.two_pow_pos h') (hwf.2 j h0).pow_two_le_leaves_length
    rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨⟨_, k, _⟩, hk⟩
    have ⟨hkl, hkr⟩ := (hwf.2 j h0).mem_leaves_bounds hk
    simp only [childHi_eq, List.getElem?_eq_getElem hj] at hkr
    exact le_trans hkl (WithBot.coe_le_coe.mpr (le_of_lt (WithTop.coe_lt_coe.mp hkr)))
  · have hpos : 0 < (cs[j + 1]'h1).leaves.length :=
      lt_of_lt_of_le (Nat.two_pow_pos h') (hwf.2 (j + 1) h1).pow_two_le_leaves_length
    rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨⟨_, k, _⟩, hk⟩
    have ⟨hkl, hkr⟩ := (hwf.2 (j + 1) h1).mem_leaves_bounds hk
    simp only [childLo_succ, List.getElem?_eq_getElem hj] at hkl
    exact le_trans (WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mp hkl)) (le_of_lt hkr)

theorem childrenWF_drop_zero {h' : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {s0 : ℝ} {sepsTail : List ℝ} {c0 : BTree} {csTail : List BTree}
    (hwf : ChildrenWF h' lo hi (s0 :: sepsTail) (c0 :: csTail)) (_hpos : 0 < csTail.length) :
    ChildrenWF h' lo hi sepsTail csTail := by
  have hsep0 := (childrenWF_sep_bounds hwf (j := 0) (by simp)).1
  simp only [childLo_zero, List.getElem_cons_zero] at hsep0
  refine ⟨by have := hwf.1; simp at this ⊢; omega, fun i hi' ↦ ?_⟩
  have hcs := hwf.2 (i + 1) (by simp; omega)
  simp only [List.getElem_cons_succ] at hcs
  cases i with
  | zero =>
    simp only [childLo_zero, childLo_succ, childHi_eq, List.getElem?_cons_zero,
      List.getElem?_cons_succ] at hcs ⊢
    exact hcs.mono_bounds hsep0 le_rfl
  | succ i' =>
    simpa [childHi_eq] using hcs

theorem childrenWF_drop_succ {h' : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {seps : List ℝ} {cs : List BTree} (hwf : ChildrenWF h' lo hi seps cs)
    {j' : ℕ} (hj : j' + 1 < cs.length) :
    ChildrenWF h' lo hi (seps.take j' ++ seps.drop (j' + 1))
      (cs.take (j' + 1) ++ cs.drop (j' + 2)) := by
  have hj_seps : j' < seps.length := by have := hwf.1; omega
  have hsep := (childrenWF_sep_bounds hwf hj_seps).2
  set seps' := seps.take j' ++ seps.drop (j' + 1)
  set cs' := cs.take (j' + 1) ++ cs.drop (j' + 2)
  have htake_s : (seps.take j').length = j' := List.length_take_of_le (le_of_lt hj_seps)
  have htake_c : (cs.take (j' + 1)).length = j' + 1 := List.length_take_of_le (le_of_lt hj)
  have hseps'_get : ∀ k, seps'[k]? = if k < j' then seps[k]? else seps[k + 1]? := by
    intro k
    dsimp only [seps']
    by_cases hkj : k < j'
    · rw [ite_eq_left hkj, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hkj]
    · rw [ite_eq_right hkj, List.getElem?_append_right (by omega), htake_s, List.getElem?_drop]
      congr 1; omega
  refine ⟨by
    have := hwf.1
    simp only [seps', cs', List.length_append, List.length_take, List.length_drop]
    omega, fun i hi' ↦ ?_⟩
  have hcs'_len : cs'.length = cs.length - 1 := by
    simp only [cs', List.length_append, List.length_take, List.length_drop]; omega
  by_cases hilt : i < j'
  · have hget : cs'[i]'hi' = cs[i]'(by omega) := by
      dsimp only [cs']; rw [List.getElem_append_left (by omega), List.getElem_take]
    have hlo' : childLo lo seps' i = childLo lo seps i := by
      cases i with
      | zero => rfl
      | succ i' => simp [hseps'_get i', ite_eq_left (by omega : i' < j')]
    have hhi' : childHi hi seps' i = childHi hi seps i := by
      simp [childHi_eq, hseps'_get i, ite_eq_left hilt]
    rw [hget, hlo', hhi']
    exact hwf.2 i (by omega)
  · by_cases hieq : i = j'
    · subst hieq
      have hget : cs'[i]'hi' = cs[i]'(by omega) := by
        dsimp only [cs']; rw [List.getElem_append_left (by omega), List.getElem_take]
      have hlo' : childLo lo seps' i = childLo lo seps i := by
        cases i with
        | zero => rfl
        | succ i' => simp [hseps'_get i']
      have hhi' : childHi hi seps' i = childHi hi seps (i + 1) := by
        simp [childHi_eq, hseps'_get i]
      rw [hget, hlo', hhi']
      have horig := hwf.2 i (by omega)
      simp only [childHi_eq, List.getElem?_eq_getElem hj_seps] at horig
      exact horig.mono_bounds le_rfl hsep
    · have higt : j' < i := by omega
      have hget : cs'[i]'hi' = cs[i + 1]'(by omega) := by
        simp only [cs', List.getElem_append_right (by omega : (cs.take (j' + 1)).length ≤ i),
          htake_c, List.getElem_drop]
        congr 1; omega
      have hlo' : childLo lo seps' i = childLo lo seps (i + 1) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨i', rfl⟩
        simp only [childLo_succ, hseps'_get i', ite_eq_right (by omega : ¬ i' < j')]
      have hhi' : childHi hi seps' i = childHi hi seps (i + 1) := by
        simp [childHi_eq, hseps'_get i, ite_eq_right (by omega : ¬ i < j')]
      rw [hget, hlo', hhi']
      exact hwf.2 (i + 1) (by omega)

/-- Helper: `BTree.WF.mono_bounds` on a sole remaining child of a 2-node. -/
theorem childrenWF_sole {h' : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {s0 : ℝ} {c0 c1 : BTree} (hwf : ChildrenWF h' lo hi [s0] [c0, c1]) :
    c0.WF h' lo hi ∧ c1.WF h' lo hi := by
  have ⟨hlo_s, hs_hi⟩ := childrenWF_sep_bounds hwf (j := 0) (by simp)
  simp only [childLo_zero, childHi_eq, List.getElem_cons_zero,
    List.getElem?_cons_succ, List.getElem?_nil] at hlo_s hs_hi
  have h0 := hwf.2 0 (by simp)
  have h1 := hwf.2 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, childLo_zero, childLo_succ, childHi_eq,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil] at h0 h1
  exact ⟨h0.mono_bounds le_rfl hs_hi, h1.mono_bounds hlo_s le_rfl⟩

/-- Helper: `sum` of `l.map f` after dropping element `j`. -/
theorem sum_map_drop_at {α : Type*} (l : List α) (f : α → ℕ) (j : ℕ) (hj : j < l.length) :
    ((l.take j ++ l.drop (j + 1)).map f).sum + f (l[j]'hj) = (l.map f).sum := by
  have hsplit : l = l.take j ++ l[j]'hj :: l.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
  have h1 := congrArg (fun x ↦ (x.map f).sum) hsplit
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h1 ⊢
  omega

/-- Helper: `internalNodeAt` of a surviving ID in a node whose children are a nodup list. -/
theorem internalNodeAt_of_mem_child {nid : ℕ} {seps : List ℝ} {cs : List BTree}
    (hnodup : (BTree.node nid seps cs).idList.Nodup) {c : BTree} (hc : c ∈ cs)
    {lid : ℕ} (hlid : lid ∈ c.idList) :
    (BTree.node nid seps cs).internalNodeAt lid = c.internalNodeAt lid := by
  rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
  exact BTree.internalNodeAt_node_child hnodup hj hlid

/-- Helper: `internalNodeAt` preserves agreement across a list of children when `lid` lives in
some unchanged child `c`. -/
private theorem children_idList_nodup_of_sub {nid : ℕ} {seps : List ℝ} {cs : List BTree}
    (h : (BTree.node nid seps cs).idList.Nodup) :
    (∀ c ∈ cs, nid ∉ c.idList) ∧
    (∀ c ∈ cs, c.idList.Nodup) ∧
    cs.Pairwise (Function.onFun List.Disjoint BTree.idList) := by
  simp only [BTree.idList_node, List.nodup_cons, List.mem_flatMap, not_exists, not_and] at h
  have hfm := List.nodup_flatMap.mp h.2
  exact ⟨h.1, hfm.1, hfm.2⟩

/-- Helper: build `IdsWF` for `BTree.node id seps cs` from flatMap nodup + root freshness. -/
theorem idsWF_node_of_flatMap {nid : ℕ} {seps : List ℝ} {cs : List BTree} {bound : ℕ}
    (hroot_not : nid ∉ cs.flatMap BTree.idList)
    (hfm_nd : (cs.flatMap BTree.idList).Nodup)
    (hroot_lt : nid < bound)
    (hfm_lt : ∀ lid ∈ cs.flatMap BTree.idList, lid < bound) :
    (BTree.node nid seps cs).IdsWF bound := by
  refine ⟨by simp [List.nodup_cons, hroot_not, hfm_nd], fun lid hl ↦ ?_⟩
  simp only [BTree.idList_node, List.mem_cons] at hl
  rcases hl with rfl | hl'
  · exact hroot_lt
  · exact hfm_lt lid hl'

/-- Specification of `fixUnderflowZero`: rebalances child `0` underflowing to `c0` against right
sibling `sib = cs[1]`, returning `.ok` or `.underflow` with exact WF, leaves, ID, and potential
guarantees. -/
theorem fixUnderflowZero_spec {nid h' : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {s0 : ℝ} {sepsTail : List ℝ} {old0 sib : BTree} {csTail : List BTree}
    {c0 : BTree} {nextId nextId' : ℕ} {M₀ : Finset ℕ}
    (hwf : (BTree.node nid (s0 :: sepsTail) (old0 :: sib :: csTail)).WF (h' + 2) lo hi)
    (hids : (BTree.node nid (s0 :: sepsTail) (old0 :: sib :: csTail)).IdsWF nextId)
    (hle_id : nextId ≤ nextId')
    (hc0_wf : c0.WF h' lo (s0 : WithTop ℝ))
    (hc0_ids : c0.IdsWF nextId')
    (hc0_sub : ∀ lid ∈ c0.idList, lid ∈ old0.idList ∨ nextId ≤ lid)
    (hM₀ : ∀ lid ∈ old0.idList, lid ∉ M₀ → lid ∈ c0.idList →
      c0.internalNodeAt lid = old0.internalNodeAt lid)
    (hpot₀ : (nextId' - nextId) + M₀.card + 2 * c0.potential + 2 ≤ 2 * old0.potential) :
    let orig := BTree.node nid (s0 :: sepsTail) (old0 :: sib :: csTail)
    match fixUnderflowZero nid c0 s0 sib sepsTail csTail nextId' with
    | .ok t' nextId'' =>
        t'.WF (h' + 2) lo hi ∧
        t'.rootId = nid ∧
        t'.leaves = c0.leaves ++ sib.leaves ++ csTail.flatMap BTree.leaves ∧
        nextId ≤ nextId'' ∧
        t'.IdsWF nextId'' ∧
        (∀ lid ∈ t'.idList, lid ∈ orig.idList ∨ nextId ≤ lid) ∧
        ∃ M : Finset ℕ,
          (∀ lid ∈ orig.idList, lid ∉ M → lid ∈ t'.idList →
            t'.internalNodeAt lid = orig.internalNodeAt lid) ∧
          (nextId'' - nextId) + M.card + 2 * t'.potential ≤ 2 * orig.potential + 6
    | .underflow u nextId'' =>
        u.WF (h' + 1) lo hi ∧
        u.leaves = c0.leaves ++ sib.leaves ++ csTail.flatMap BTree.leaves ∧
        nextId ≤ nextId'' ∧
        u.IdsWF nextId'' ∧
        (∀ lid ∈ u.idList, lid ∈ orig.idList ∨ nextId ≤ lid) ∧
        ∃ M : Finset ℕ,
          (∀ lid ∈ orig.idList, lid ∉ M → lid ∈ u.idList →
            u.internalNodeAt lid = orig.internalNodeAt lid) ∧
          (nextId'' - nextId) + M.card + 2 * u.potential + 2 ≤ 2 * orig.potential
    | .deleted _ => False := by
  classical
  intro orig
  rcases hwf with ⟨h2, h5, hlen, hcs⟩
  have hsib_wf := hcs 1 (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, childLo_succ, childHi_eq,
    List.getElem?_cons_zero] at hsib_wf
  have htail_wf : ∀ (i : ℕ) (hi' : i < csTail.length),
      (csTail[i]'hi').WF (h' + 1) (childLo lo (s0 :: sepsTail) (i + 2))
        (childHi hi (s0 :: sepsTail) (i + 2)) := fun i hi' ↦ by
    have := hcs (i + 2) (by simp; omega)
    simpa using this
  cases sib with
  | leaf _ _ _ => exact hsib_wf.elim
  | node sid sSeps sCs =>
    rcases hsib_wf with ⟨hs2, hs5, hslen, hscs⟩
    -- Extract ID disjointness of `orig = node nid _ (old0 :: node sid _ sCs :: csTail)`.
    have horig_nd := hids.1
    have horig_lt := hids.2
    have horig_idList : orig.idList =
        nid :: (old0.idList ++ (sid :: (sCs.flatMap BTree.idList ++ csTail.flatMap BTree.idList)))
          := by
      simp [orig]
    have hnd := horig_nd
    rw [horig_idList, List.nodup_cons, List.nodup_append, List.nodup_cons, List.nodup_append] at hnd
    rcases hnd with ⟨hnid_not, hold0_nd, ⟨hsid_not, hsCs_nd, htail_nd, hdisj_sCs_tail⟩, hdisj_old0⟩
    have hnid_lt : nid < nextId := horig_lt nid (by simp)
    have hsid_lt : sid < nextId := horig_lt sid (by simp)
    have hsCs_lt : ∀ lid ∈ sCs.flatMap BTree.idList, lid < nextId := fun lid hl ↦
      horig_lt lid (by rw [horig_idList]; simp [hl])
    have htail_lt : ∀ lid ∈ csTail.flatMap BTree.idList, lid < nextId := fun lid hl ↦
      horig_lt lid (by rw [horig_idList]; simp [hl])
    have hc0_disj_sCs : List.Disjoint c0.idList (sCs.flatMap BTree.idList) := fun a ha hb ↦ by
      rcases hc0_sub a ha with h1 | h2
      · exact hdisj_old0 a h1 a (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) rfl
      · have := hsCs_lt a hb; omega
    have hc0_disj_tail : List.Disjoint c0.idList (csTail.flatMap BTree.idList) := fun a ha hb ↦ by
      rcases hc0_sub a ha with h1 | h2
      · exact hdisj_old0 a h1 a (List.mem_cons_of_mem _ (List.mem_append_right _ hb)) rfl
      · have := htail_lt a hb; omega
    have hnid_not_c0 : nid ∉ c0.idList := fun h ↦ by
      rcases hc0_sub nid h with h1 | h2
      · exact hnid_not (List.mem_append_left _ h1)
      · omega
    have hsid_not_c0 : sid ∉ c0.idList := fun h ↦ by
      rcases hc0_sub sid h with h1 | h2
      · exact hdisj_old0 sid h1 sid (List.mem_cons_self) rfl
      · omega
    have hnid_ne_sid : nid ≠ sid := fun heq ↦ hnid_not (by simp [heq])
    -- Helper: agreement on any surviving `lid ∈ c0.idList ∪ sCs.flatMap idList ∪ csTail.flatMap
    -- idList`.
    have horig_in_old0 : ∀ lid ∈ old0.idList,
        orig.internalNodeAt lid = old0.internalNodeAt lid := fun lid hl ↦
      BTree.internalNodeAt_node_child horig_nd (j := 0) (by simp) (by simpa using hl)
    have horig_in_sib : ∀ lid ∈ (BTree.node sid sSeps sCs).idList,
        orig.internalNodeAt lid = (BTree.node sid sSeps sCs).internalNodeAt lid := fun lid hl ↦
      BTree.internalNodeAt_node_child horig_nd (j := 1) (by simp) (by simpa using hl)
    have hsib_nd : (BTree.node sid sSeps sCs).idList.Nodup := by
      simp only [BTree.idList_node, List.nodup_cons]
      exact ⟨fun h ↦ hsid_not (List.mem_append_left _ h), hsCs_nd⟩
    have horig_in_sCs : ∀ c ∈ sCs, ∀ lid ∈ c.idList,
        orig.internalNodeAt lid = c.internalNodeAt lid := fun c hc lid hl ↦ by
      rw [horig_in_sib lid (by
        simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨c, hc, hl⟩)]
      exact internalNodeAt_of_mem_child hsib_nd hc hl
    have horig_in_tail : ∀ c ∈ csTail, ∀ lid ∈ c.idList,
        orig.internalNodeAt lid = c.internalNodeAt lid := fun c hc lid hl ↦
      internalNodeAt_of_mem_child horig_nd (by simp [hc]) hl
    have hsub_union : ∀ lid, lid ∈ c0.idList ∨ lid ∈ sCs.flatMap BTree.idList ∨
        lid ∈ csTail.flatMap BTree.idList → lid ∈ orig.idList ∨ nextId ≤ lid := by
      intro lid h
      rcases h with h1 | h2 | h3
      · rcases hc0_sub lid h1 with ha | hb
        · exact Or.inl (by rw [horig_idList]; simp [ha])
        · exact Or.inr hb
      · exact Or.inl (by rw [horig_idList]; simp [h2])
      · exact Or.inl (by rw [horig_idList]; simp [h3])
    -- Unfold `fixUnderflowZero`.
    rw [fixUnderflowZero_node]
    by_cases hsle3 : sCs.length ≤ 3
    · -- Case 1: Merge `c0` into `sib` (`sCs.length ∈ {2, 3}` → `{3, 4}`).
      rw [ite_eq_left hsle3]
      set sib' := BTree.node sid (s0 :: sSeps) (c0 :: sCs)
      have hsib'_wf : sib'.WF (h' + 1) lo (childHi hi (s0 :: sepsTail) 1) := by
        refine ⟨by simp; omega, by simp; omega, by simp; omega, fun i hi' ↦ ?_⟩
        cases i with
        | zero =>
          simpa [childHi_eq] using hc0_wf
        | succ i' =>
          have hi_s : i' < sCs.length := by simp at hi'; omega
          have horig_sc := hscs i' hi_s
          simp only [List.getElem_cons_succ]
          have hlo' : childLo lo (s0 :: sSeps) (i' + 1) = childLo (s0 : WithBot ℝ) sSeps i' := by
            cases i' with
            | zero => simp
            | succ i'' =>
              simp only [childLo_succ, List.getElem?_cons_succ,
                List.getElem?_eq_getElem (by omega : i'' < sSeps.length)]
          have hhi' : childHi (childHi hi (s0 :: sepsTail) 1) (s0 :: sSeps) (i' + 1) =
              childHi (childHi hi (s0 :: sepsTail) 1) sSeps i' := by
            simp [childHi_eq]
          rw [hlo', hhi']; exact horig_sc
      have hsib'_ids : sib'.IdsWF nextId' := by
        apply idsWF_node_of_flatMap
        · simp only [List.flatMap_cons, List.mem_append, not_or]
          exact ⟨hsid_not_c0, fun h ↦ hsid_not (List.mem_append_left _ h)⟩
        · simp only [List.flatMap_cons, List.nodup_append]
          exact ⟨hc0_ids.1, hsCs_nd, fun a ha b hb heq ↦ hc0_disj_sCs ha (heq ▸ hb)⟩
        · exact lt_of_lt_of_le hsid_lt hle_id
        · intro lid hl
          simp only [List.flatMap_cons, List.mem_append] at hl
          rcases hl with h1 | h2
          · exact hc0_ids.2 lid h1
          · exact lt_of_lt_of_le (hsCs_lt lid h2) hle_id
      have hsib'_pot : sib'.potential = c0.potential + (sCs.map BTree.potential).sum := by
        simp only [sib', BTree.potential_node, List.length_cons, List.map_cons, List.sum_cons]
        have hphi : btreeDegPhi (sCs.length + 1) = 0 := by
          rw [btreeDegPhi_eq, ite_eq_right (by omega)]
        omega
      have hsib'_leaves : sib'.leaves = c0.leaves ++ (BTree.node sid sSeps sCs).leaves := by
        simp [sib']
      cases htail_eq : csTail with
      | nil =>
        -- `orig` had degree `2` (`sepsTail = []`), so return `.underflow sib' nextId'`.
        have hseps_nil : sepsTail = [] := by
          rw [htail_eq] at hlen; simpa using hlen
        have hsib'_hi : childHi hi (s0 :: sepsTail) 1 = hi := by simp [childHi_eq, hseps_nil]
        rw [hsib'_hi] at hsib'_wf
        have hphi_orig : btreeDegPhi (old0 :: BTree.node sid sSeps sCs :: csTail).length = 1 := by
          simp [htail_eq, btreeDegPhi_eq]
        have hcard_le : (insert sid M₀).card ≤ M₀.card + 1 := Finset.card_insert_le sid M₀
        refine ⟨hsib'_wf, by simp [hsib'_leaves], hle_id, hsib'_ids, ?_, insert sid M₀, ?_, ?_⟩
        · intro lid hl
          simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_cons,
            List.mem_append] at hl
          rcases hl with rfl | h1 | h2
          · exact Or.inl (by simp [orig])
          · exact hsub_union lid (Or.inl h1)
          · exact hsub_union lid (Or.inr (Or.inl h2))
        · intro lid hlid_orig hnotM hlid_u
          have hne_sid : lid ≠ sid := fun h ↦ hnotM (Finset.mem_insert.mpr (Or.inl h))
          have hnotM₀ : lid ∉ M₀ := fun h ↦ hnotM (Finset.mem_insert.mpr (Or.inr h))
          simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_cons,
            List.mem_append] at hlid_u
          rcases hlid_u with rfl | h1 | h2
          · exact absurd rfl hne_sid
          · rw [internalNodeAt_of_mem_child (c := c0) hsib'_ids.1 (by simp) h1]
            rcases hc0_sub lid h1 with h_old0 | h_new
            · rw [horig_in_old0 lid h_old0]
              exact hM₀ lid h_old0 hnotM₀ h1
            · have := horig_lt lid hlid_orig; omega
          · rcases List.mem_flatMap.mp h2 with ⟨c, hc, hlc⟩
            rw [internalNodeAt_of_mem_child (c := c) hsib'_ids.1 (by simp [hc]) hlc,
              horig_in_sCs c hc lid hlc]
        · simp only [orig, BTree.potential_node, hphi_orig, List.map_cons, List.sum_cons, hsib'_pot]
          omega
      | cons t0 ts =>
        -- `orig` had degree `≥ 3`, so `node nid sepsTail (sib' :: t0 :: ts)` is `.ok`.
        set t' := BTree.node nid sepsTail (sib' :: t0 :: ts)
        have hdrop := childrenWF_drop_zero ⟨hlen, hcs⟩ (by simp [htail_eq])
        have ht'_wf : t'.WF (h' + 2) lo hi := by
          refine ⟨by simp, by simp only [htail_eq, List.length_cons] at h5 ⊢; omega,
            by simpa [htail_eq] using hdrop.1, fun i hi' ↦ ?_⟩
          cases i with
          | zero =>
            have h1 : childHi hi (s0 :: sepsTail) 1 = childHi hi sepsTail 0 := by simp [childHi_eq]
            simpa [h1] using hsib'_wf
          | succ i' =>
            have := hdrop.2 (i' + 1) (by simpa [htail_eq] using hi')
            simpa [htail_eq] using this
        have ht'_ids : t'.IdsWF nextId' := by
          apply idsWF_node_of_flatMap
          · simp only [List.flatMap_cons, sib', BTree.idList_node, List.mem_append, List.mem_cons,
              not_or, ← htail_eq]
            exact ⟨⟨hnid_ne_sid, hnid_not_c0, fun h ↦ hnid_not (by simp [h])⟩,
              fun h ↦ hnid_not (by simp [h])⟩
          · simp only [List.flatMap_cons, sib', BTree.idList_node, ← htail_eq, List.nodup_append]
            refine ⟨show (sid :: (c0.idList ++ sCs.flatMap BTree.idList)).Nodup from
                by simpa [sib'] using hsib'_ids.1,
              htail_nd, fun a ha b hb heq ↦ ?_⟩
            subst heq
            simp only [List.mem_cons, List.mem_append] at ha
            rcases ha with rfl | h1 | h2
            · exact hsid_not (List.mem_append_right _ hb)
            · exact hc0_disj_tail h1 hb
            · exact hdisj_sCs_tail a h2 a hb rfl
          · exact lt_of_lt_of_le hnid_lt hle_id
          · intro lid hl
            simp only [List.flatMap_cons, ← htail_eq, List.mem_append] at hl
            rcases hl with h1 | h2
            · exact hsib'_ids.2 lid h1
            · exact lt_of_lt_of_le (htail_lt lid h2) hle_id
        have hphi_le : btreeDegPhi (sib' :: csTail).length ≤
            btreeDegPhi (old0 :: BTree.node sid sSeps sCs :: csTail).length + 1 := by
          rw [btreeDegPhi_eq, btreeDegPhi_eq]; split_ifs <;> omega
        have hcard_le : (insert nid (insert sid M₀)).card ≤ M₀.card + 2 :=
          le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        refine ⟨ht'_wf, rfl, by simp [hsib'_leaves], hle_id, ht'_ids,
          ?_, insert nid (insert sid M₀), ?_, ?_⟩
        · intro lid hl
          simp only [BTree.idList_node, List.mem_cons, List.flatMap_cons, ← htail_eq,
            List.mem_append, sib'] at hl
          rcases hl with rfl | (rfl | h1 | h2) | h3
          · exact Or.inl (by simp [orig])
          · exact Or.inl (by simp [orig])
          · exact hsub_union lid (Or.inl h1)
          · exact hsub_union lid (Or.inr (Or.inl h2))
          · exact hsub_union lid (Or.inr (Or.inr h3))
        · intro lid hlid_orig hnotM hlid_t'
          have hne_nid : lid ≠ nid := fun h ↦ hnotM (by simp [h])
          have hne_sid : lid ≠ sid := fun h ↦ hnotM (by simp [h])
          have hnotM₀ : lid ∉ M₀ := fun h ↦ hnotM (by simp [h])
          simp only [BTree.idList_node, List.mem_cons, List.flatMap_cons, ← htail_eq,
            List.mem_append, sib'] at hlid_t'
          rcases hlid_t' with rfl | (rfl | h1 | h2) | h3
          · exact absurd rfl hne_nid
          · exact absurd rfl hne_sid
          · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp)
              (by simp [sib', h1]),
              internalNodeAt_of_mem_child (c := c0) hsib'_ids.1 (by simp) h1]
            rcases hc0_sub lid h1 with h_old0 | h_new
            · rw [horig_in_old0 lid h_old0]
              exact hM₀ lid h_old0 hnotM₀ h1
            · have := horig_lt lid hlid_orig; omega
          · rcases List.mem_flatMap.mp h2 with ⟨c, hc, hlc⟩
            rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp)
              (by simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_cons,
                List.mem_append];
                  right; right; exact List.mem_flatMap.mpr ⟨c, hc, hlc⟩),
              internalNodeAt_of_mem_child (c := c) hsib'_ids.1 (by simp [hc]) hlc,
              horig_in_sCs c hc lid hlc]
          · rcases List.mem_flatMap.mp h3 with ⟨c, hc, hlc⟩
            rw [internalNodeAt_of_mem_child (c := c) ht'_ids.1 (by simp [← htail_eq, hc]) hlc,
              horig_in_tail c hc lid hlc]
        · simp only [orig, BTree.potential_node, List.map_cons, List.sum_cons, hsib'_pot,
            ← htail_eq]
          omega
    · rw [ite_eq_right hsle3]
      by_cases hs4 : sCs.length = 4
      · -- Case 2: Steal 1 child (`1 + 4 → 2 + 3`).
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
          · set w := BTree.node nextId' [s0] [c0, e0]
            set sib' := BTree.node sid [u1, u2] [e1, e2, e3]
            set t' := BTree.node nid (u0 :: sepsTail) (w :: sib' :: csTail)
            have he0_wf : e0.WF h' (s0 : WithBot ℝ) (u0 : WithTop ℝ) := by
              have := hscs 0 (by simp [hsCs_eq])
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using this
            have he1_wf : e1.WF h' (u0 : WithBot ℝ) (u1 : WithTop ℝ) := by
              have := hscs 1 (by simp [hsCs_eq])
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using this
            have he2_wf : e2.WF h' (u1 : WithBot ℝ) (u2 : WithTop ℝ) := by
              have := hscs 2 (by simp [hsCs_eq])
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using this
            have he3_wf : e3.WF h' (u2 : WithBot ℝ) (childHi hi (s0 :: sepsTail) 1) := by
              have := hscs 3 (by simp [hsCs_eq])
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using this
            have hw_wf : w.WF (h' + 1) lo (u0 : WithTop ℝ) := by
              refine ⟨by simp, by simp, by simp, fun i hi' ↦ ?_⟩
              simp at hi'; interval_cases i
              · simpa [childHi_eq] using hc0_wf
              · simpa [childHi_eq] using he0_wf
            have hsib'_wf : sib'.WF (h' + 1) (u0 : WithBot ℝ) (childHi hi (s0 :: sepsTail) 1) := by
              refine ⟨by simp, by simp, by simp, fun i hi' ↦ ?_⟩
              simp at hi'; interval_cases i
              · simpa [childHi_eq] using he1_wf
              · simpa [childHi_eq] using he2_wf
              · simpa [childHi_eq] using he3_wf
            have ht'_wf : t'.WF (h' + 2) lo hi := by
              refine ⟨by simp only [List.length_cons] at h2 ⊢; omega,
                by simp only [List.length_cons] at h5 ⊢; omega,
                by simp only [List.length_cons] at hlen ⊢; omega, fun i hi' ↦ ?_⟩
              cases i with
              | zero => simpa [childHi_eq] using hw_wf
              | succ i' =>
                cases i' with
                | zero => simpa [childHi_eq] using hsib'_wf
                | succ i'' =>
                  have := htail_wf i'' (by simp at hi'; omega)
                  simpa [childHi_eq] using this
            have hsCs_fm : sCs.flatMap BTree.idList =
                e0.idList ++ (e1.idList ++ (e2.idList ++ e3.idList)) := by
              simp [hsCs_eq]
            have hnd_e := hsCs_nd
            rw [hsCs_fm, List.nodup_append, List.nodup_append, List.nodup_append] at hnd_e
            rcases hnd_e with ⟨he0_nd, ⟨he1_nd, ⟨he2_nd, he3_nd, hd23⟩, hd123⟩, hd0123⟩
            have hw_ids : w.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
                  not_or]
                exact ⟨fun h ↦ by have := hc0_ids.2 nextId' h; omega,
                  fun h ↦ by have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h]); omega⟩
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
                exact ⟨hc0_ids.1, he0_nd, fun a ha b hb heq ↦
                  hc0_disj_sCs ha (by rw [hsCs_fm]; exact List.mem_append_left _ (heq ▸ hb))⟩
              · omega
              · intro lid hl
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.mem_append] at hl
                rcases hl with h1 | h2
                · exact Nat.lt_succ_of_lt (hc0_ids.2 lid h1)
                · exact Nat.lt_succ_of_lt
                    (lt_of_lt_of_le (hsCs_lt lid (by rw [hsCs_fm]; simp [h2])) hle_id)
            have hsib'_ids : sib'.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · intro h
                have : sid ∈ sCs.flatMap BTree.idList := by
                  rw [hsCs_fm]; simp only [List.flatMap_cons, List.flatMap_nil,
                    List.append_nil] at h
                  exact List.mem_append_right _ (by simpa [List.append_assoc] using h)
                exact hsid_not (List.mem_append_left _ this)
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.nodup_append]
                exact ⟨he1_nd, ⟨he2_nd, he3_nd, hd23⟩, hd123⟩
              · omega
              · intro lid hl
                have : lid ∈ sCs.flatMap BTree.idList := by
                  rw [hsCs_fm]; simp only [List.flatMap_cons, List.flatMap_nil,
                    List.append_nil] at hl
                  exact List.mem_append_right _ (by simpa [List.append_assoc] using hl)
                exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hsCs_lt lid this) hle_id)
            have ht'_ids : t'.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · intro h
                simp only [List.flatMap_cons, w, sib', BTree.idList_node, List.flatMap_nil,
                  List.append_nil, List.mem_append, List.mem_cons] at h
                rcases h with (h_eq | h1 | h2) | (h_eq | h3 | h4 | h5) | h6
                · omega
                · exact hnid_not_c0 h1
                · exact hnid_not (by rw [hsCs_fm]; simp [h2])
                · exact hnid_ne_sid h_eq
                · exact hnid_not (by rw [hsCs_fm]; simp [h3])
                · exact hnid_not (by rw [hsCs_fm]; simp [h4])
                · exact hnid_not (by rw [hsCs_fm]; simp [h5])
                · exact hnid_not (by simp [h6])
              · simp only [List.flatMap_cons, List.nodup_append]
                refine ⟨hw_ids.1, ⟨hsib'_ids.1, htail_nd, ?_⟩, ?_⟩
                · intro a ha b hb heq; subst heq
                  simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_cons,
                    List.flatMap_nil,
                    List.append_nil, List.mem_append] at ha
                  rcases ha with heq' | h1 | h2 | h3
                  · rw [heq'] at hb; exact hsid_not (List.mem_append_right _ hb)
                  · exact hdisj_sCs_tail a (by rw [hsCs_fm]; simp [h1]) a hb rfl
                  · exact hdisj_sCs_tail a (by rw [hsCs_fm]; simp [h2]) a hb rfl
                  · exact hdisj_sCs_tail a (by rw [hsCs_fm]; simp [h3]) a hb rfl
                · intro a ha b hb heq; subst heq
                  simp only [w, BTree.idList_node, List.mem_cons, List.flatMap_cons,
                    List.flatMap_nil,
                    List.append_nil, List.mem_append] at ha
                  simp only [List.mem_append, sib', BTree.idList_node, List.mem_cons,
                    List.flatMap_cons,
                    List.flatMap_nil, List.append_nil] at hb
                  rcases ha with heq' | ha1 | ha2
                  · rw [heq'] at hb
                    rcases hb with (heq2 | hb1 | hb2 | hb3) | hbt
                    · omega
                    · have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [hb1]); omega
                    · have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [hb2]); omega
                    · have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [hb3]); omega
                    · have := htail_lt nextId' hbt; omega
                  · rcases hb with (heq2 | hb1 | hb2 | hb3) | hbt
                    · rw [heq2] at ha1; exact hsid_not_c0 ha1
                    · exact hc0_disj_sCs ha1 (by rw [hsCs_fm]; simp [hb1])
                    · exact hc0_disj_sCs ha1 (by rw [hsCs_fm]; simp [hb2])
                    · exact hc0_disj_sCs ha1 (by rw [hsCs_fm]; simp [hb3])
                    · exact hc0_disj_tail ha1 hbt
                  · rcases hb with (heq2 | hb1 | hb2 | hb3) | hbt
                    · rw [heq2] at ha2
                      exact hsid_not (List.mem_append_left _ (by rw [hsCs_fm]; simp [ha2]))
                    · exact hd0123 a ha2 a (by simp [hb1]) rfl
                    · exact hd0123 a ha2 a (by simp [hb2]) rfl
                    · exact hd0123 a ha2 a (by simp [hb3]) rfl
                    · exact hdisj_sCs_tail a (by rw [hsCs_fm]; simp [ha2]) a hbt rfl
              · omega
              · intro lid hl
                simp only [List.flatMap_cons, List.mem_append] at hl
                rcases hl with h1 | h2 | h3
                · exact hw_ids.2 lid h1
                · exact hsib'_ids.2 lid h2
                · exact Nat.lt_succ_of_lt (lt_of_lt_of_le (htail_lt lid h3) hle_id)
            have hcard_le : (insert nid (insert sid M₀)).card ≤ M₀.card + 2 :=
              le_trans (Finset.card_insert_le _ _)
                (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
            refine ⟨ht'_wf, rfl, by simp [List.append_assoc],
              by omega, ht'_ids, ?_, insert nid (insert sid M₀), ?_, ?_⟩
            · intro lid hl
              simp only [BTree.idList_node, List.mem_cons, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, List.mem_append] at hl
              rcases hl with rfl | (rfl | h1 | h2) | (rfl | h3 | h4 | h5) | h6
              · exact Or.inl (by simp [orig])
              · exact Or.inr hle_id
              · exact hsub_union lid (Or.inl h1)
              · exact hsub_union lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h2])))
              · exact Or.inl (by simp [orig])
              · exact hsub_union lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h3])))
              · exact hsub_union lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h4])))
              · exact hsub_union lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h5])))
              · exact hsub_union lid (Or.inr (Or.inr h6))
            · intro lid hlid_orig hnotM hlid_t'
              have hne_nid : lid ≠ nid := fun h ↦ hnotM (by simp [h])
              have hne_sid : lid ≠ sid := fun h ↦ hnotM (by simp [h])
              have hnotM₀ : lid ∉ M₀ := fun h ↦ hnotM (by simp [h])
              have hne_new : lid ≠ nextId' := by have := horig_lt lid hlid_orig; omega
              simp only [BTree.idList_node, List.mem_cons, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, List.mem_append] at hlid_t'
              rcases hlid_t' with rfl | (rfl | h1 | h2) | (rfl | h3 | h4 | h5) | h6
              · exact absurd rfl hne_nid
              · exact absurd rfl hne_new
              · rw [internalNodeAt_of_mem_child (c := w) ht'_ids.1 (by simp)
                  (by simp [w, h1]),
                  internalNodeAt_of_mem_child (c := c0) hw_ids.1 (by simp) h1]
                rcases hc0_sub lid h1 with h_old0 | h_new
                · rw [horig_in_old0 lid h_old0]; exact hM₀ lid h_old0 hnotM₀ h1
                · have := horig_lt lid hlid_orig; omega
              · rw [internalNodeAt_of_mem_child (c := w) ht'_ids.1 (by simp)
                  (by simp [w, h2]),
                  internalNodeAt_of_mem_child (c := e0) hw_ids.1 (by simp) h2,
                  horig_in_sCs e0 (by simp [hsCs_eq]) lid h2]
              · exact absurd rfl hne_sid
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp)
                  (by simp [sib', h3]),
                  internalNodeAt_of_mem_child (c := e1) hsib'_ids.1 (by simp) h3,
                  horig_in_sCs e1 (by simp [hsCs_eq]) lid h3]
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp)
                  (by simp [sib', h4]),
                  internalNodeAt_of_mem_child (c := e2) hsib'_ids.1 (by simp) h4,
                  horig_in_sCs e2 (by simp [hsCs_eq]) lid h4]
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp)
                  (by simp [sib', h5]),
                  internalNodeAt_of_mem_child (c := e3) hsib'_ids.1 (by simp) h5,
                  horig_in_sCs e3 (by simp [hsCs_eq]) lid h5]
              · rcases List.mem_flatMap.mp h6 with ⟨c, hc, hlc⟩
                rw [internalNodeAt_of_mem_child (c := c) ht'_ids.1 (by simp [hc]) hlc,
                  horig_in_tail c hc lid hlc]
            · have hphi2 : btreeDegPhi 2 = 1 := by decide
              have hphi3 : btreeDegPhi 3 = 0 := by decide
              have hphi4 : btreeDegPhi 4 = 0 := by decide
              simp only [orig, BTree.potential_node, hsCs_eq, List.length_cons,
                List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                hphi2, hphi3, hphi4]
              omega
          · simp [hsCs_eq] at hs4
        · simp [hsSeps_eq, hs4] at hslen
      · -- Case 3: Steal 2 children (`1 + 5 → 3 + 3`).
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
          · set w := BTree.node nextId' [s0, u0] [c0, e0, e1]
            set sib' := BTree.node sid [u2, u3] [e2, e3, e4]
            set t' := BTree.node nid (u1 :: sepsTail) (w :: sib' :: csTail)
            have he0_wf : e0.WF h' (s0 : WithBot ℝ) (u0 : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 0 (by simp [hsCs_eq])
            have he1_wf : e1.WF h' (u0 : WithBot ℝ) (u1 : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 1 (by simp [hsCs_eq])
            have he2_wf : e2.WF h' (u1 : WithBot ℝ) (u2 : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 2 (by simp [hsCs_eq])
            have he3_wf : e3.WF h' (u2 : WithBot ℝ) (u3 : WithTop ℝ) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 3 (by simp [hsCs_eq])
            have he4_wf : e4.WF h' (u3 : WithBot ℝ) (childHi hi (s0 :: sepsTail) 1) := by
              simpa [hsCs_eq, hsSeps_eq, childHi_eq] using hscs 4 (by simp [hsCs_eq])
            have hw_wf : w.WF (h' + 1) lo (u1 : WithTop ℝ) := by
              refine ⟨by simp, by simp, by simp, fun i hi' ↦ ?_⟩
              simp at hi'; interval_cases i
              · simpa [childHi_eq] using hc0_wf
              · simpa [childHi_eq] using he0_wf
              · simpa [childHi_eq] using he1_wf
            have hsib'_wf : sib'.WF (h' + 1) (u1 : WithBot ℝ) (childHi hi (s0 :: sepsTail) 1) := by
              refine ⟨by simp, by simp, by simp, fun i hi' ↦ ?_⟩
              simp at hi'; interval_cases i
              · simpa [childHi_eq] using he2_wf
              · simpa [childHi_eq] using he3_wf
              · simpa [childHi_eq] using he4_wf
            have ht'_wf : t'.WF (h' + 2) lo hi := by
              refine ⟨by simp only [List.length_cons] at h2 ⊢; omega,
                by simp only [List.length_cons] at h5 ⊢; omega,
                by simp only [List.length_cons] at hlen ⊢; omega, fun i hi' ↦ ?_⟩
              cases i with
              | zero => simpa [childHi_eq] using hw_wf
              | succ i' =>
                cases i' with
                | zero => simpa [childHi_eq] using hsib'_wf
                | succ i'' =>
                  have := htail_wf i'' (by simp at hi'; omega)
                  simpa [childHi_eq] using this
            have hsCs_fm : sCs.flatMap BTree.idList =
                e0.idList ++ (e1.idList ++ (e2.idList ++ (e3.idList ++ e4.idList))) := by
              simp [hsCs_eq]
            have hnd_e := hsCs_nd
            rw [hsCs_fm, List.nodup_append, List.nodup_append, List.nodup_append,
              List.nodup_append] at hnd_e
            rcases hnd_e with ⟨he0_nd, ⟨he1_nd, ⟨he2_nd, ⟨he3_nd, he4_nd, hd34⟩, hd234⟩, hd1234⟩,
              hd01234⟩
            have hw_ids : w.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
                  not_or]
                exact ⟨fun h ↦ by have := hc0_ids.2 nextId' h; omega,
                  fun h ↦ by have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h]); omega,
                  fun h ↦ by have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [h]); omega⟩
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.nodup_append]
                refine ⟨hc0_ids.1, ⟨he0_nd, he1_nd, fun a ha b hb heq ↦
                    hd01234 a ha b (by simp [hb]) heq⟩, fun a ha b hb heq ↦ ?_⟩
                subst heq
                rcases List.mem_append.mp hb with h0 | h1
                · exact hc0_disj_sCs ha (by rw [hsCs_fm]; simp [h0])
                · exact hc0_disj_sCs ha (by rw [hsCs_fm]; simp [h1])
              · omega
              · intro lid hl
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.mem_append] at hl
                rcases hl with h1 | h2 | h3
                · exact Nat.lt_succ_of_lt (hc0_ids.2 lid h1)
                · exact Nat.lt_succ_of_lt
                    (lt_of_lt_of_le (hsCs_lt lid (by rw [hsCs_fm]; simp [h2])) hle_id)
                · exact Nat.lt_succ_of_lt
                    (lt_of_lt_of_le (hsCs_lt lid (by rw [hsCs_fm]; simp [h3])) hle_id)
            have hsib'_ids : sib'.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · intro h
                have : sid ∈ sCs.flatMap BTree.idList := by
                  rw [hsCs_fm]; simp only [List.flatMap_cons, List.flatMap_nil,
                    List.append_nil] at h
                  exact List.mem_append_right _
                    (List.mem_append_right _ (by simpa [List.append_assoc] using h))
                exact hsid_not (List.mem_append_left _ this)
              · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.nodup_append]
                exact ⟨he2_nd, ⟨he3_nd, he4_nd, hd34⟩, hd234⟩
              · omega
              · intro lid hl
                have : lid ∈ sCs.flatMap BTree.idList := by
                  rw [hsCs_fm]; simp only [List.flatMap_cons, List.flatMap_nil,
                    List.append_nil] at hl
                  exact List.mem_append_right _
                    (List.mem_append_right _ (by simpa [List.append_assoc] using hl))
                exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hsCs_lt lid this) hle_id)
            have ht'_ids : t'.IdsWF (nextId' + 1) := by
              apply idsWF_node_of_flatMap
              · intro h
                simp only [List.flatMap_cons, w, sib', BTree.idList_node, List.flatMap_nil,
                  List.append_nil, List.mem_append, List.mem_cons] at h
                rcases h with (h_eq | h1 | h2 | h3) | (h_eq | h4 | h5 | h6) | h7
                · omega
                · exact hnid_not_c0 h1
                · exact hnid_not (by rw [hsCs_fm]; simp [h2])
                · exact hnid_not (by rw [hsCs_fm]; simp [h3])
                · exact hnid_ne_sid h_eq
                · exact hnid_not (by rw [hsCs_fm]; simp [h4])
                · exact hnid_not (by rw [hsCs_fm]; simp [h5])
                · exact hnid_not (by rw [hsCs_fm]; simp [h6])
                · exact hnid_not (by simp [h7])
              · simp only [List.flatMap_cons, List.nodup_append]
                refine ⟨hw_ids.1, ⟨hsib'_ids.1, htail_nd, ?_⟩, ?_⟩
                · intro a ha b hb heq; subst heq
                  simp only [sib', BTree.idList_node, List.mem_cons, List.flatMap_cons,
                    List.flatMap_nil,
                    List.append_nil, List.mem_append] at ha
                  rcases ha with heq' | h1 | h2 | h3
                  · rw [heq'] at hb; exact hsid_not (List.mem_append_right _ hb)
                  · exact hdisj_sCs_tail a (by rw [hsCs_fm]; simp [h1]) a hb rfl
                  · exact hdisj_sCs_tail a (by rw [hsCs_fm]; simp [h2]) a hb rfl
                  · exact hdisj_sCs_tail a (by rw [hsCs_fm]; simp [h3]) a hb rfl
                · intro a ha b hb heq; subst heq
                  simp only [w, BTree.idList_node, List.mem_cons, List.flatMap_cons,
                    List.flatMap_nil,
                    List.append_nil, List.mem_append] at ha
                  simp only [List.mem_append, sib', BTree.idList_node, List.mem_cons,
                    List.flatMap_cons,
                    List.flatMap_nil, List.append_nil] at hb
                  rcases ha with heq' | ha1 | ha2 | ha3
                  · rw [heq'] at hb
                    rcases hb with (heq2 | hb1 | hb2 | hb3) | hbt
                    · omega
                    · have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [hb1]); omega
                    · have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [hb2]); omega
                    · have := hsCs_lt nextId' (by rw [hsCs_fm]; simp [hb3]); omega
                    · have := htail_lt nextId' hbt; omega
                  · rcases hb with (heq2 | hb1 | hb2 | hb3) | hbt
                    · rw [heq2] at ha1; exact hsid_not_c0 ha1
                    · exact hc0_disj_sCs ha1 (by rw [hsCs_fm]; simp [hb1])
                    · exact hc0_disj_sCs ha1 (by rw [hsCs_fm]; simp [hb2])
                    · exact hc0_disj_sCs ha1 (by rw [hsCs_fm]; simp [hb3])
                    · exact hc0_disj_tail ha1 hbt
                  · rcases hb with (heq2 | hb1 | hb2 | hb3) | hbt
                    · rw [heq2] at ha2
                      exact hsid_not (List.mem_append_left _ (by rw [hsCs_fm]; simp [ha2]))
                    · exact hd01234 a ha2 a (by simp [hb1]) rfl
                    · exact hd01234 a ha2 a (by simp [hb2]) rfl
                    · exact hd01234 a ha2 a (by simp [hb3]) rfl
                    · exact hdisj_sCs_tail a (by rw [hsCs_fm]; simp [ha2]) a hbt rfl
                  · rcases hb with (heq2 | hb1 | hb2 | hb3) | hbt
                    · rw [heq2] at ha3
                      exact hsid_not (List.mem_append_left _ (by rw [hsCs_fm]; simp [ha3]))
                    · exact hd1234 a ha3 a (by simp [hb1]) rfl
                    · exact hd1234 a ha3 a (by simp [hb2]) rfl
                    · exact hd1234 a ha3 a (by simp [hb3]) rfl
                    · exact hdisj_sCs_tail a (by rw [hsCs_fm]; simp [ha3]) a hbt rfl
              · omega
              · intro lid hl
                simp only [List.flatMap_cons, List.mem_append] at hl
                rcases hl with h1 | h2 | h3
                · exact hw_ids.2 lid h1
                · exact hsib'_ids.2 lid h2
                · exact Nat.lt_succ_of_lt (lt_of_lt_of_le (htail_lt lid h3) hle_id)
            have hcard_le : (insert nid (insert sid M₀)).card ≤ M₀.card + 2 :=
              le_trans (Finset.card_insert_le _ _)
                (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
            refine ⟨ht'_wf, rfl, by simp [List.append_assoc],
              by omega, ht'_ids, ?_, insert nid (insert sid M₀), ?_, ?_⟩
            · intro lid hl
              simp only [BTree.idList_node, List.mem_cons, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, List.mem_append] at hl
              rcases hl with rfl | (rfl | h1 | h2 | h3) | (rfl | h4 | h5 | h6) | h7
              · exact Or.inl (by simp [orig])
              · exact Or.inr hle_id
              · exact hsub_union lid (Or.inl h1)
              · exact hsub_union lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h2])))
              · exact hsub_union lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h3])))
              · exact Or.inl (by simp [orig])
              · exact hsub_union lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h4])))
              · exact hsub_union lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h5])))
              · exact hsub_union lid (Or.inr (Or.inl (by rw [hsCs_fm]; simp [h6])))
              · exact hsub_union lid (Or.inr (Or.inr h7))
            · intro lid hlid_orig hnotM hlid_t'
              have hne_nid : lid ≠ nid := fun h ↦ hnotM (by simp [h])
              have hne_sid : lid ≠ sid := fun h ↦ hnotM (by simp [h])
              have hnotM₀ : lid ∉ M₀ := fun h ↦ hnotM (by simp [h])
              have hne_new : lid ≠ nextId' := by have := horig_lt lid hlid_orig; omega
              simp only [BTree.idList_node, List.mem_cons, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, List.mem_append] at hlid_t'
              rcases hlid_t' with rfl | (rfl | h1 | h2 | h3) | (rfl | h4 | h5 | h6) | h7
              · exact absurd rfl hne_nid
              · exact absurd rfl hne_new
              · rw [internalNodeAt_of_mem_child (c := w) ht'_ids.1 (by simp)
                  (by simp [w, h1]),
                  internalNodeAt_of_mem_child (c := c0) hw_ids.1 (by simp) h1]
                rcases hc0_sub lid h1 with h_old0 | h_new
                · rw [horig_in_old0 lid h_old0]; exact hM₀ lid h_old0 hnotM₀ h1
                · have := horig_lt lid hlid_orig; omega
              · rw [internalNodeAt_of_mem_child (c := w) ht'_ids.1 (by simp)
                  (by simp [w, h2]),
                  internalNodeAt_of_mem_child (c := e0) hw_ids.1 (by simp) h2,
                  horig_in_sCs e0 (by simp [hsCs_eq]) lid h2]
              · rw [internalNodeAt_of_mem_child (c := w) ht'_ids.1 (by simp)
                  (by simp [w, h3]),
                  internalNodeAt_of_mem_child (c := e1) hw_ids.1 (by simp) h3,
                  horig_in_sCs e1 (by simp [hsCs_eq]) lid h3]
              · exact absurd rfl hne_sid
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp)
                  (by simp [sib', h4]),
                  internalNodeAt_of_mem_child (c := e2) hsib'_ids.1 (by simp) h4,
                  horig_in_sCs e2 (by simp [hsCs_eq]) lid h4]
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp)
                  (by simp [sib', h5]),
                  internalNodeAt_of_mem_child (c := e3) hsib'_ids.1 (by simp) h5,
                  horig_in_sCs e3 (by simp [hsCs_eq]) lid h5]
              · rw [internalNodeAt_of_mem_child (c := sib') ht'_ids.1 (by simp)
                  (by simp [sib', h6]),
                  internalNodeAt_of_mem_child (c := e4) hsib'_ids.1 (by simp) h6,
                  horig_in_sCs e4 (by simp [hsCs_eq]) lid h6]
              · rcases List.mem_flatMap.mp h7 with ⟨c, hc, hlc⟩
                rw [internalNodeAt_of_mem_child (c := c) ht'_ids.1 (by simp [hc]) hlc,
                  horig_in_tail c hc lid hlc]
            · have hphi3 : btreeDegPhi 3 = 0 := by decide
              have hphi5 : btreeDegPhi 5 = 1 := by decide
              simp only [orig, BTree.potential_node, hsCs_eq, List.length_cons,
                List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                hphi3, hphi5]
              omega
          · simp [hsCs_eq] at hs5'
        · simp [hsSeps_eq, hs5'] at hslen

end Papers.arxiv_2502_17600
