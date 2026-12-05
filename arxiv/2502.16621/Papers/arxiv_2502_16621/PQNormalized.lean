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

public import Papers.arxiv_2502_16621.PQRealize

import Mathlib.Tactic.Linarith

/-!
# Normalized PQ-Tree Arcs, 3-Leaf Lemma, and Potential Monotonicity

This module proves the first half of the core structure theory for normalized PQ-tree arcs:

* `exists_represents_with_subtree_fixed_context`: fixed surrounding context for a subtree.
* `subtree_consecIn_of_represents`: leaves of any subtree appear consecutively in every
  represented ordering.
* `three_leaf_pNode3`: the 3-Leaf Lemma characterizing degree-`≥ 3` P-nodes.
* `NormalizedArc`: normalized arc `U ⪯ T` along an injective leaf map `f : α → β`.
* `NormalizedArc.pNode3_lifts` and `NormalizedArc.phi_le`: every degree-`≥ 3` P-node of `U` lifts
  to a unique degree-`≥ 3` P-node of `T`, and $\Phi(U) \le \Phi(T)$.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Subtree Contiguity, Fixed-Context Extension, and 3-Leaf Lemma -/

/-- A fixed context `(pre, suf)` around subtree `μ` in a canonical subtree `T`: any ordering `lμ`
represented by `μ` extends to `pre ++ lμ ++ suf` represented by `T`. -/
theorem exists_represents_with_subtree_fixed_context {α : Type*} {T μ : PQTree α}
    (hcan : T.IsCanonicalSubtree) (hsub : μ.IsSubtreeOf T) :
    ∃ pre suf, ∀ lμ, μ.Represents lμ → T.Represents (pre ++ lμ ++ suf) := by
  induction hsub with
  | refl => exact ⟨[], [], fun lμ h ↦ by simpa using h⟩
  | @pChild cs c hc hsub' ih =>
    rw [PQTree.isCanonicalSubtree_pNode] at hcan
    obtain ⟨pre, suf, hrec⟩ := ih (hcan.2 c hc)
    obtain ⟨cs₁, cs₂, rfl⟩ := List.append_of_mem hc
    have hr₁ : List.Forall₂ PQTree.Represents cs₁ (cs₁.map PQTree.leavesList) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun d hd ↦
        PQTree.represents_leavesList
          (Or.inr (hcan.2 d (List.mem_append_left _ hd)).isNonNullSubtree)
    have hr₂ : List.Forall₂ PQTree.Represents cs₂ (cs₂.map PQTree.leavesList) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun d hd ↦
        PQTree.represents_leavesList
          (Or.inr (hcan.2 d (List.mem_append_right _ (List.mem_cons_of_mem _ hd))).isNonNullSubtree)
    refine ⟨(cs₁.map PQTree.leavesList).flatten ++ pre,
      suf ++ (cs₂.map PQTree.leavesList).flatten, fun lμ hlμ ↦ ?_⟩
    have hflat : ((cs₁.map PQTree.leavesList) ++ (pre ++ lμ ++ suf) ::
        (cs₂.map PQTree.leavesList)).flatten =
        ((cs₁.map PQTree.leavesList).flatten ++ pre) ++ lμ ++
          (suf ++ (cs₂.map PQTree.leavesList).flatten) := by
      simp [List.append_assoc]
    rw [← hflat]
    exact .pNode (List.Perm.refl _) (forall₂_append_of hr₁ (.cons (hrec lμ hlμ) hr₂))
  | @qChild cs c hc hsub' ih =>
    rw [PQTree.isCanonicalSubtree_qNode] at hcan
    obtain ⟨pre, suf, hrec⟩ := ih (hcan.2 c hc)
    obtain ⟨cs₁, cs₂, rfl⟩ := List.append_of_mem hc
    have hr₁ : List.Forall₂ PQTree.Represents cs₁ (cs₁.map PQTree.leavesList) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun d hd ↦
        PQTree.represents_leavesList
          (Or.inr (hcan.2 d (List.mem_append_left _ hd)).isNonNullSubtree)
    have hr₂ : List.Forall₂ PQTree.Represents cs₂ (cs₂.map PQTree.leavesList) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun d hd ↦
        PQTree.represents_leavesList
          (Or.inr (hcan.2 d (List.mem_append_right _ (List.mem_cons_of_mem _ hd))).isNonNullSubtree)
    refine ⟨(cs₁.map PQTree.leavesList).flatten ++ pre,
      suf ++ (cs₂.map PQTree.leavesList).flatten, fun lμ hlμ ↦ ?_⟩
    have hflat : ((cs₁.map PQTree.leavesList) ++ (pre ++ lμ ++ suf) ::
        (cs₂.map PQTree.leavesList)).flatten =
        ((cs₁.map PQTree.leavesList).flatten ++ pre) ++ lμ ++
          (suf ++ (cs₂.map PQTree.leavesList).flatten) := by
      simp [List.append_assoc]
    rw [← hflat]
    exact .qNode (Or.inl rfl) (forall₂_append_of hr₁ (.cons (hrec lμ hlμ) hr₂))

/-- In any valid realization of a canonical tree, every subtree's realization appears as a
contiguous sublist. -/
theorem exists_split_realize_of_subtree {α : Type*} {T μ : PQTree α}
    (hcan : T.IsCanonicalSubtree) (hsub : μ.IsSubtreeOf T)
    {flip : PQTree α → Bool} {pIdx : PQTree α → List ℕ} (hv : ValidPIdx T pIdx) :
    ∃ pre suf, T.realize flip pIdx = pre ++ μ.realize flip pIdx ++ suf := by
  induction hsub with
  | refl => exact ⟨[], [], by simp⟩
  | @pChild cs c hc hsub' ih =>
    rw [PQTree.isCanonicalSubtree_pNode] at hcan
    have hvc : ValidPIdx c pIdx := (validPIdx_iff c pIdx).mpr fun ds hds h3 ↦
      (validPIdx_iff _ pIdx).mp hv ds (.pChild hc hds) h3
    obtain ⟨pre, suf, hrec⟩ := ih (hcan.2 c hc) hvc
    by_cases h2 : cs.length = 2
    · rw [PQTree.realize_pNode_two _ _ h2]
      set cs' := if flip (.pNode cs) then cs.reverse else cs
      have hc' : c ∈ cs' := by
        dsimp only [cs']; split_ifs
        · exact List.mem_reverse.mpr hc
        · exact hc
      obtain ⟨cs₁, cs₂, hcs'⟩ := List.append_of_mem hc'
      rw [hcs', List.flatMap_append, List.flatMap_cons, hrec]
      exact ⟨cs₁.flatMap (PQTree.realize flip pIdx) ++ pre,
        suf ++ cs₂.flatMap (PQTree.realize flip pIdx), by simp [List.append_assoc]⟩
    · have h3 : 3 ≤ cs.length := by omega
      rw [PQTree.realize_pNode_three _ _ h3, flatMap_getElem_eq_filterMap]
      have hperm := perm_filterMap_getElem_of_perm_range
        ((validPIdx_iff _ pIdx).mp hv cs .refl h3)
      obtain ⟨cs₁, cs₂, hcs'⟩ := List.append_of_mem (hperm.symm.subset hc)
      rw [hcs', List.flatMap_append, List.flatMap_cons, hrec]
      exact ⟨cs₁.flatMap (PQTree.realize flip pIdx) ++ pre,
        suf ++ cs₂.flatMap (PQTree.realize flip pIdx), by simp [List.append_assoc]⟩
  | @qChild cs c hc hsub' ih =>
    rw [PQTree.isCanonicalSubtree_qNode] at hcan
    have hvc : ValidPIdx c pIdx := (validPIdx_iff c pIdx).mpr fun ds hds h3 ↦
      (validPIdx_iff _ pIdx).mp hv ds (.qChild hc hds) h3
    obtain ⟨pre, suf, hrec⟩ := ih (hcan.2 c hc) hvc
    rw [PQTree.realize_qNode]
    set cs' := if flip (.qNode cs) then cs.reverse else cs
    have hc' : c ∈ cs' := by
      dsimp only [cs']; split_ifs
      · exact List.mem_reverse.mpr hc
      · exact hc
    obtain ⟨cs₁, cs₂, hcs'⟩ := List.append_of_mem hc'
    rw [hcs', List.flatMap_append, List.flatMap_cons, hrec]
    exact ⟨cs₁.flatMap (PQTree.realize flip pIdx) ++ pre,
      suf ++ cs₂.flatMap (PQTree.realize flip pIdx), by simp [List.append_assoc]⟩

/-- The leaves of any subtree `μ` appear consecutively in every ordering represented by a
canonical tree `T`. -/
theorem subtree_consecIn_of_represents {α : Type*} [DecidableEq α] {T μ : PQTree α}
    (hcan : T.IsCanonical) (hsub : μ.IsSubtreeOf T) {L : List α} (hrep : T.Represents L) :
    ConsecIn (fun x ↦ decide (x ∈ μ.leavesList)) L := by
  have hcan' := (PQTree.isCanonical_iff T).mp hcan
  obtain ⟨flip, pIdx, hv, rfl⟩ := PQTree.exists_realize_of_represents hcan hrep
  rcases hcan'.2 with rfl | rfl | hcs
  · cases hrep
  · rw [PQTree.realize_empty, consecIn_iff_no_false_between_trues]
    intro l₁ x l₂ y l₃ z l₄ heq
    have := congrArg List.length heq; simp at this
  · obtain ⟨pre, suf, heq⟩ := exists_split_realize_of_subtree hcs hsub hv
    have hnd : (T.realize flip pIdx).Nodup := hrep.perm_leavesList.nodup_iff.mpr hcan'.1
    have hμ_can := hsub.isCanonicalSubtree hcs
    have hμ_valid : ValidPIdx μ pIdx := (validPIdx_iff μ pIdx).mpr fun ds hds h3 ↦
      (validPIdx_iff T pIdx).mp hv ds (hds.trans hsub) h3
    rw [heq] at hnd ⊢
    rw [consecIn_iff_no_false_between_trues]
    intro l₁ x l₂ z l₃ y l₄ hsplit hpx hpz hpy
    have hxz : Precedes (pre ++ μ.realize flip pIdx ++ suf) x z :=
      precedes_iff.mpr ⟨l₁, l₂, l₃ ++ y :: l₄, by simpa [List.append_assoc] using hsplit⟩
    have hzy : Precedes (pre ++ μ.realize flip pIdx ++ suf) z y :=
      precedes_iff.mpr ⟨l₁ ++ x :: l₂, l₃, l₄, by simpa [List.append_assoc] using hsplit⟩
    have hxμ : x ∈ μ.realize flip pIdx :=
      (mem_realize_iff (Or.inr hμ_can) hμ_valid).mpr (of_decide_eq_true hpx)
    have hyμ : y ∈ μ.realize flip pIdx :=
      (mem_realize_iff (Or.inr hμ_can) hμ_valid).mpr (of_decide_eq_true hpy)
    have hz_not : z ∉ μ.realize flip pIdx := fun hm ↦
      of_decide_eq_false hpz ((mem_realize_iff (Or.inr hμ_can) hμ_valid).mp hm)
    have hzm : z ∈ pre ++ μ.realize flip pIdx ++ suf := hxz.mem_right
    simp only [List.mem_append] at hzm
    rcases hzm with (hzpre | hzμ) | hzsuf
    · exact hxz.not_symm hnd ((precedes_append_of_mem hzpre hxμ).append_right)
    · exact hz_not hzμ
    · exact hzy.not_symm hnd (precedes_append_of_mem (List.mem_append_right pre hyμ) hzsuf)

/-- In any ordering of `T`, no leaf outside a subtree `μ` can be sandwiched between two leaves
inside `μ`. -/
theorem not_sandwiched_outside_subtree {α : Type*} {T μ : PQTree α}
    (hcan : T.IsCanonical) (hsub : μ.IsSubtreeOf T) {L : List α} (hrep : T.Represents L)
    {x z y : α} (hx : x ∈ μ.leavesList) (hz : z ∉ μ.leavesList) (hy : y ∈ μ.leavesList)
    (hxz : Precedes L x z) (hzy : Precedes L z y) : False := by
  classical
  have hnd : L.Nodup :=
    hrep.perm_leavesList.nodup_iff.mpr ((PQTree.isCanonical_iff T).mp hcan).1
  have hc := subtree_consecIn_of_represents hcan hsub hrep
  exact consecIn_not_sandwiched hnd hc (by simp [hx]) (by simp [hz]) (by simp [hy]) hxz hzy

/-- **3-Leaf Lemma (`three_leaf_pNode3`)**: If three pairwise distinct leaves `x, y, z` of a
canonical subtree `T` can each appear between the other two in orderings represented by `T`, then
their common split node is a degree-`≥ 3` P-node subtree `μ = .pNode cs` with `x, y, z` in three
pairwise distinct children of `μ`. -/
theorem three_leaf_pNode3 {α : Type*} {T : PQTree α}
    (hnd : T.leavesList.Nodup) (hcan : T.IsCanonicalSubtree)
    {x y z : α} (hx : x ∈ T.leavesList) (hy : y ∈ T.leavesList) (hz : z ∈ T.leavesList)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hmid_y : ∃ l₁, T.Represents l₁ ∧ Precedes l₁ x y ∧ Precedes l₁ y z)
    (hmid_x : ∃ l₂, T.Represents l₂ ∧ Precedes l₂ y x ∧ Precedes l₂ x z)
    (hmid_z : ∃ l₃, T.Represents l₃ ∧ Precedes l₃ x z ∧ Precedes l₃ z y) :
    ∃ cs, (PQTree.pNode cs).IsSubtreeOf T ∧ 3 ≤ cs.length ∧
      ∃ (i j k : ℕ) (hi : i < cs.length) (hj : j < cs.length) (hk : k < cs.length),
        i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        x ∈ (cs[i]'hi).leavesList ∧ y ∈ (cs[j]'hj).leavesList ∧ z ∈ (cs[k]'hk).leavesList := by
  have hTcan : T.IsCanonical := (PQTree.isCanonical_iff T).mpr ⟨hnd, Or.inr (Or.inr hcan)⟩
  obtain ⟨vxy, hvxy_sub, hvxy⟩ := exists_splitNode_of_mem_leavesList hnd hcan hx hy hxy
  obtain ⟨vxz, hvxz_sub, hvxz⟩ := exists_splitNode_of_mem_leavesList hnd hcan hx hz hxz
  obtain ⟨vyz, hvyz_sub, hvyz⟩ := exists_splitNode_of_mem_leavesList hnd hcan hy hz hyz
  have hnot_proper : ∀ {a b : PQTree α} {u₁ u₂ u₃ : α},
      a.IsSubtreeOf T → b.IsSubtreeOf T →
      IsSplitNode a u₁ u₂ → IsSplitNode b u₁ u₃ →
      (∃ l, T.Represents l ∧ Precedes l u₁ u₃ ∧ Precedes l u₃ u₂) →
      ¬ (a.IsSubtreeOf b ∧ a ≠ b) := by
    intro a b u₁ u₂ u₃ ha hb hsa hsb ⟨l, hl, h13, h32⟩ ⟨hab, hne⟩
    have hu₃_notin : u₃ ∉ a.leavesList := by
      intro hmem
      have haux : ∀ {p q : PQTree α}, p.IsSubtreeOf q → p ≠ q → q.leavesList.Nodup →
          IsSplitNode q u₁ u₃ → u₁ ∈ p.leavesList → u₃ ∈ p.leavesList → False := by
        intro p q hpq hpne hqnd hsq hu₁ hu₃
        cases hpq with
        | refl => exact hpne rfl
        | @pChild cs c hc hsub' =>
          rw [PQTree.leavesList_pNode] at hqnd
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc
          rw [isSplitNode_iff] at hsq
          simp only [PQTree.children_pNode] at hsq
          obtain ⟨i, j, hi, hj, hij, h1, h3⟩ := hsq
          have hi_eq : i = m := by
            by_contra h; exact disjoint_getElem_leavesList hqnd hi hm h h1
              (hsub'.leavesList_subset u₁ hu₁)
          have hj_eq : j = m := by
            by_contra h; exact disjoint_getElem_leavesList hqnd hj hm h h3
              (hsub'.leavesList_subset u₃ hu₃)
          exact hij (hi_eq.trans hj_eq.symm)
        | @qChild cs c hc hsub' =>
          rw [PQTree.leavesList_qNode] at hqnd
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc
          rw [isSplitNode_iff] at hsq
          simp only [PQTree.children_qNode] at hsq
          obtain ⟨i, j, hi, hj, hij, h1, h3⟩ := hsq
          have hi_eq : i = m := by
            by_contra h; exact disjoint_getElem_leavesList hqnd hi hm h h1
              (hsub'.leavesList_subset u₁ hu₁)
          have hj_eq : j = m := by
            by_contra h; exact disjoint_getElem_leavesList hqnd hj hm h h3
              (hsub'.leavesList_subset u₃ hu₃)
          exact hij (hi_eq.trans hj_eq.symm)
      exact haux hab hne (hb.nodup hnd) hsb hsa.mem_left hmem
    exact not_sandwiched_outside_subtree hTcan ha hl hsa.mem_left hu₃_notin hsa.mem_right h13 h32
  have hvxy_eq_vxz : vxy = vxz := by
    rcases PQTree.isSubtreeOf_or_disjoint hnd hvxy_sub hvxz_sub with h12 | h21 | hdisj
    · by_contra hne
      exact hnot_proper hvxy_sub hvxz_sub hvxy hvxz hmid_z ⟨h12, hne⟩
    · by_contra hne
      exact hnot_proper hvxz_sub hvxy_sub hvxz hvxy hmid_y ⟨h21, Ne.symm hne⟩
    · exact absurd hvxz.mem_left (hdisj x hvxy.mem_left)
  have hvxy_eq_vyz : vxy = vyz := by
    rcases PQTree.isSubtreeOf_or_disjoint hnd hvxy_sub hvyz_sub with h12 | h21 | hdisj
    · by_contra hne
      have hmid_z' : ∃ l, T.Represents l ∧ Precedes l y z ∧ Precedes l z x := by
        obtain ⟨l, hl, h1, h2⟩ := hmid_z
        exact ⟨l.reverse, hl.reverse, precedes_reverse_iff.mpr h2, precedes_reverse_iff.mpr h1⟩
      exact hnot_proper hvxy_sub hvyz_sub hvxy.symm hvyz hmid_z' ⟨h12, hne⟩
    · by_contra hne
      exact hnot_proper hvyz_sub hvxy_sub hvyz hvxy.symm hmid_x ⟨h21, Ne.symm hne⟩
    · exact absurd hvyz.mem_left (hdisj y hvxy.mem_right)
  subst hvxy_eq_vxz; subst hvxy_eq_vyz
  have hvnd := hvxy_sub.nodup hnd
  have hvcan := hvxy_sub.isCanonicalSubtree hcan
  rw [isSplitNode_iff] at hvxy hvxz hvyz
  obtain ⟨i, j, hi, hj, hij, hxi, hyj⟩ := hvxy
  obtain ⟨i', k, hi', hk, hik', hxi', hzk⟩ := hvxz
  obtain ⟨j', k', hj', hk', hjk', hyj', hzk'⟩ := hvyz
  have hchildren_nd : (vxy.children.flatMap PQTree.leavesList).Nodup := by
    cases vxy with
    | null => simp at hi
    | empty => simp at hi
    | leaf _ => simp at hi
    | pNode cs => simpa [PQTree.leavesList_pNode] using hvnd
    | qNode cs => simpa [PQTree.leavesList_qNode] using hvnd
  have hi_eq : i = i' := by
    by_contra hne; exact disjoint_getElem_leavesList hchildren_nd hi hi' hne hxi hxi'
  have hj_eq : j = j' := by
    by_contra hne; exact disjoint_getElem_leavesList hchildren_nd hj hj' hne hyj hyj'
  have hk_eq : k = k' := by
    by_contra hne; exact disjoint_getElem_leavesList hchildren_nd hk hk' hne hzk hzk'
  have hik : i ≠ k := hi_eq ▸ hik'
  have hjk : j ≠ k := hj_eq ▸ hk_eq ▸ hjk'
  have hnot_bin : ¬ vxy.IsBinaryNode := by
    intro hbin
    have hcontra : ∀ {a b c : ℕ} (ha : a < vxy.children.length) (hb : b < vxy.children.length)
        (hc : c < vxy.children.length) {u v w : α},
        u ∈ (vxy.children[a]'ha).leavesList → v ∈ (vxy.children[b]'hb).leavesList →
        w ∈ (vxy.children[c]'hc).leavesList →
        a < b → b < c →
        (∃ l, T.Represents l ∧ Precedes l u w ∧ Precedes l w v) → False := by
      intro a b c ha hb hc u v w hu hv' hw hab hbc ⟨l, hl, huw, hwv⟩
      obtain ⟨flip, pIdx, hvp, rfl⟩ := PQTree.exists_realize_of_represents hTcan hl
      rw [precedes_realize_iff_binary hnd hcan hvxy_sub hbin hvp ha hc (by omega) hu hw] at huw
      rw [precedes_realize_iff_binary hnd hcan hvxy_sub hbin hvp hc hb (by omega) hw hv'] at hwv
      have h1 : decide (a < c) = true := decide_eq_true (by omega)
      have h2 : decide (c < b) = false := decide_eq_false (by omega)
      rw [h1] at huw; rw [h2] at hwv
      cases hfv : flip vxy <;> simp [hfv] at huw hwv
    have hrev_mid : ∀ {u v w : α},
        (∃ l, T.Represents l ∧ Precedes l u v ∧ Precedes l v w) →
        ∃ l, T.Represents l ∧ Precedes l w v ∧ Precedes l v u := fun ⟨l, hl, h1, h2⟩ ↦
      ⟨l.reverse, hl.reverse, precedes_reverse_iff.mpr h2, precedes_reverse_iff.mpr h1⟩
    by_cases h1 : i < j
    · by_cases h2 : j < k
      · exact hcontra hi hj hk hxi hyj hzk h1 h2 hmid_z
      · by_cases h3 : i < k
        · exact hcontra hi hk hj hxi hzk hyj h3 (by omega) hmid_y
        · exact hcontra hk hi hj hzk hxi hyj (by omega) h1 (hrev_mid hmid_y)
    · by_cases h2 : i < k
      · exact hcontra hj hi hk hyj hxi hzk (by omega) h2 (hrev_mid hmid_z)
      · by_cases h3 : j < k
        · exact hcontra hj hk hi hyj hzk hxi h3 (by omega) hmid_x
        · exact hcontra hk hj hi hzk hyj hxi (by omega) (by omega) (hrev_mid hmid_x)
  have hnotleaf : ∀ a, vxy ≠ .leaf a := by
    intro a heq; subst heq; simp at hi
  rcases PQTree.isBinaryNode_or_isPNode3 hvcan hnotleaf with hb | hp3
  · exact absurd hb hnot_bin
  · rw [PQTree.isPNode3_iff] at hp3
    obtain ⟨cs, rfl, h3⟩ := hp3
    simp only [PQTree.children_pNode] at hi hj hk hxi hyj hzk
    exact ⟨cs, hvxy_sub, h3, i, j, k, hi, hj, hk, hij, hik, hjk, hxi, hyj, hzk⟩

/-! ### Normalized Arcs (`NormalizedArc`) -/

/-- A normalized arc from `U` into `T` along a map `f : α → β` that is injective on
`U.leavesList`: every ordering represented by `U` maps via `f` to an ordering represented by the
projection of `T` onto `f(L(U))`. -/
def NormalizedArc {α β : Type*} [DecidableEq β] (f : α → β)
    (U : PQTree α) (T : PQTree β) : Prop :=
  U.IsCanonical ∧ T.IsCanonical ∧ U ≠ .null ∧ T ≠ .null ∧
  (∀ x ∈ U.leavesList, ∀ y ∈ U.leavesList, f x = f y → x = y) ∧
  (∀ x ∈ U.leavesList, f x ∈ T.leavesList) ∧
  (∀ l, U.Represents l →
    (T.proj (fun b ↦ decide (b ∈ U.leavesList.map f))).Represents (l.map f))

/-- Characterization of `NormalizedArc`. -/
theorem normalizedArc_iff {α β : Type*} [DecidableEq β] (f : α → β)
    (U : PQTree α) (T : PQTree β) :
    NormalizedArc f U T ↔
      U.IsCanonical ∧ T.IsCanonical ∧ U ≠ .null ∧ T ≠ .null ∧
      (∀ x ∈ U.leavesList, ∀ y ∈ U.leavesList, f x = f y → x = y) ∧
      (∀ x ∈ U.leavesList, f x ∈ T.leavesList) ∧
      (∀ l, U.Represents l →
        (T.proj (fun b ↦ decide (b ∈ U.leavesList.map f))).Represents (l.map f)) := Iff.rfl

/-- Every ordering `l` represented by `U` lifts along a `NormalizedArc f U T` to an ordering `L`
represented by `T` preserving and reflecting `Precedes` on all leaves of `U`. -/
theorem NormalizedArc.exists_lift {α β : Type*} [DecidableEq β] {f : α → β}
    {U : PQTree α} {T : PQTree β} (harc : NormalizedArc f U T)
    {l : List α} (hl : U.Represents l) :
    ∃ L, T.Represents L ∧
      L.filter (fun b ↦ decide (b ∈ U.leavesList.map f)) = l.map f ∧
      ∀ x ∈ U.leavesList, ∀ y ∈ U.leavesList, Precedes l x y ↔ Precedes L (f x) (f y) := by
  rw [normalizedArc_iff] at harc
  obtain ⟨_, hTc, _, hTne, hinj, _, hproj⟩ := harc
  have hTnn : T = .empty ∨ T.IsNonNullSubtree := by
    have hwf := hTc.wellFormed
    rw [PQTree.wellFormed_iff] at hwf
    rcases hwf.2 with rfl | hnn
    · exact absurd rfl hTne
    · exact hnn
  have hp := hproj l hl
  rw [PQTree.proj_represents_iff _ hTnn] at hp
  obtain ⟨L, hLrep, hLflt⟩ := hp
  have hLnd : L.Nodup :=
    hLrep.perm_leavesList.nodup_iff.mpr ((PQTree.isCanonical_iff T).mp hTc).1
  refine ⟨L, hLrep, hLflt, fun x hx y hy ↦ ?_⟩
  let qf : β → Bool := fun b ↦ decide (b ∈ U.leavesList.map f)
  have hpx : qf (f x) = true := decide_eq_true (List.mem_map_of_mem hx)
  have hpy : qf (f y) = true := decide_eq_true (List.mem_map_of_mem hy)
  have hpf := precedes_filter_iff (p := qf) hLnd hpx hpy
  rw [← hpf, show L.filter qf = l.map f from hLflt]
  have hl_sub : ∀ a ∈ l, a ∈ U.leavesList := fun a ha ↦ hl.perm_leavesList.subset ha
  constructor
  · intro h
    rw [precedes_iff] at h
    obtain ⟨a₁, a₂, a₃, rfl⟩ := h
    exact precedes_iff.mpr ⟨a₁.map f, a₂.map f, a₃.map f, by simp [List.append_assoc]⟩
  · intro h
    rw [precedes_iff] at h
    obtain ⟨b₁, b₂, b₃, heq⟩ := h
    have hgen : ∀ (as : List α) (c₁ c₂ c₃ : List β),
        (∀ a ∈ as, a ∈ U.leavesList) →
        as.map f = c₁ ++ f x :: c₂ ++ f y :: c₃ → Precedes as x y := by
      intro as c₁ c₂ c₃ has hmap
      induction c₁ generalizing as with
      | nil =>
        cases as with
        | nil => simp at hmap
        | cons a as' =>
          simp only [List.map_cons, List.nil_append, List.cons_append, List.cons.injEq] at hmap
          have hax : a = x := hinj a (has a List.mem_cons_self) x hx hmap.1
          subst hax
          have hmem : f y ∈ as'.map f := by rw [hmap.2]; simp
          obtain ⟨y', hy', hfy⟩ := List.mem_map.mp hmem
          have hyy : y' = y := hinj y' (has y' (List.mem_cons_of_mem _ hy')) y hy hfy
          subst hyy
          obtain ⟨d₁, d₂, rfl⟩ := List.append_of_mem hy'
          exact precedes_iff.mpr ⟨[], d₁, d₂, rfl⟩
      | cons c c₁' ih =>
        cases as with
        | nil => simp at hmap
        | cons a as' =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hmap
          obtain ⟨d₁, d₂, d₃, hd⟩ := precedes_iff.mp
            (ih as' (fun u hu ↦ has u (List.mem_cons_of_mem _ hu)) hmap.2)
          exact precedes_iff.mpr ⟨a :: d₁, d₂, d₃, by simp [hd]⟩
    exact hgen l b₁ b₂ b₃ hl_sub heq

/-- Leaves mapping into a subtree `μ` of `T` appear consecutively in every ordering of `U`. -/
theorem NormalizedArc.subtree_consecIn {α β : Type*} [DecidableEq β] {f : α → β}
    {U : PQTree α} {T μ : PQTree β} (harc : NormalizedArc f U T) (hsub : μ.IsSubtreeOf T)
    {l : List α} (hl : U.Represents l) :
    ConsecIn (fun a ↦ decide (f a ∈ μ.leavesList)) l := by
  obtain ⟨L, hLrep, _, hprec⟩ := harc.exists_lift hl
  have hTcan := ((normalizedArc_iff f U T).mp harc).2.1
  rw [consecIn_iff_no_false_between_trues]
  intro l₁ x l₂ z l₃ y l₄ heq hpx hpz hpy
  have hxm : x ∈ U.leavesList := hl.perm_leavesList.subset (by rw [heq]; simp)
  have hzm : z ∈ U.leavesList := hl.perm_leavesList.subset (by rw [heq]; simp)
  have hym : y ∈ U.leavesList := hl.perm_leavesList.subset (by rw [heq]; simp)
  have hxz : Precedes l x z :=
    precedes_iff.mpr ⟨l₁, l₂, l₃ ++ y :: l₄, by simpa [List.append_assoc] using heq⟩
  have hzy : Precedes l z y :=
    precedes_iff.mpr ⟨l₁ ++ x :: l₂, l₃, l₄, by simpa [List.append_assoc] using heq⟩
  exact not_sandwiched_outside_subtree hTcan hsub hLrep
    (of_decide_eq_true hpx) (of_decide_eq_false hpz) (of_decide_eq_true hpy)
    ((hprec x hxm z hzm).mp hxz) ((hprec z hzm y hym).mp hzy)

/-- Every degree-`≥ 3` P-node `w` of `U` lifts along a `NormalizedArc f U T` to a unique
degree-`≥ 3` P-node `μ` of `T` splitting all pairs of leaves from distinct children of `w`. -/
theorem NormalizedArc.pNode3_lifts {α β : Type*} [DecidableEq β] {f : α → β}
    {U : PQTree α} {T : PQTree β} (harc : NormalizedArc f U T)
    {ds : List (PQTree α)} (hw_sub : (PQTree.pNode ds).IsSubtreeOf U) (h3 : 3 ≤ ds.length) :
    ∃ cs, (PQTree.pNode cs).IsSubtreeOf T ∧ 3 ≤ cs.length ∧
      ∀ (a b : ℕ) (ha : a < ds.length) (hb : b < ds.length), a ≠ b →
        ∀ x ∈ (ds[a]'ha).leavesList, ∀ y ∈ (ds[b]'hb).leavesList,
          IsSplitNode (.pNode cs) (f x) (f y) := by
  have harc' := (normalizedArc_iff f U T).mp harc
  obtain ⟨hUc, hTc, hUne, hTne, hinj, hsub_l, _⟩ := harc'
  have hUcs : U.IsCanonicalSubtree := by
    have h := (PQTree.isCanonical_iff U).mp hUc
    rcases h.2 with rfl | rfl | hs
    · exact absurd rfl hUne
    · rw [PQTree.isSubtreeOf_empty] at hw_sub; cases hw_sub
    · exact hs
  have hTcs : T.IsCanonicalSubtree := by
    have h := (PQTree.isCanonical_iff T).mp hTc
    rcases h.2 with rfl | rfl | hs
    · exact absurd rfl hTne
    · have hw_can := hw_sub.isCanonicalSubtree hUcs
      have hpos := PQTree.length_leavesList_pos_of_isNonNullSubtree _ hw_can.isNonNullSubtree
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
      have := hsub_l x (hw_sub.leavesList_subset x hx)
      simp at this
    · exact hs
  have hUnd := ((PQTree.isCanonical_iff U).mp hUc).1
  have hTnd := ((PQTree.isCanonical_iff T).mp hTc).1
  have hw_can := hw_sub.isCanonicalSubtree hUcs
  rw [PQTree.isCanonicalSubtree_pNode] at hw_can
  have hw_nd : (ds.flatMap PQTree.leavesList).Nodup := by
    simpa [PQTree.leavesList_pNode] using hw_sub.nodup hUnd
  have htriple : ∀ (a b c : ℕ) (ha : a < ds.length) (hb : b < ds.length) (hc : c < ds.length),
      a ≠ b → a ≠ c → b ≠ c →
      ∀ x ∈ (ds[a]'ha).leavesList, ∀ y ∈ (ds[b]'hb).leavesList, ∀ z ∈ (ds[c]'hc).leavesList,
        ∃ cs, (PQTree.pNode cs).IsSubtreeOf T ∧ 3 ≤ cs.length ∧
          IsSplitNode (.pNode cs) (f x) (f y) ∧
          IsSplitNode (.pNode cs) (f x) (f z) ∧
          IsSplitNode (.pNode cs) (f y) (f z) := by
    intro a b c ha hb hc hab hac hbc x hx y hy z hz
    have hmemU : ∀ {k : ℕ} (hk : k < ds.length) (u : α), u ∈ (ds[k]'hk).leavesList →
        u ∈ U.leavesList := fun hk u hu ↦
      hw_sub.leavesList_subset u (by
        rw [PQTree.leavesList_pNode, List.mem_flatMap]; exact ⟨_, List.getElem_mem hk, hu⟩)
    have hxU := hmemU ha x hx
    have hyU := hmemU hb y hy
    have hzU := hmemU hc z hz
    have hxy_ne : x ≠ y := fun h ↦
      disjoint_getElem_leavesList hw_nd ha hb hab hx (h ▸ hy)
    have hxz_ne : x ≠ z := fun h ↦
      disjoint_getElem_leavesList hw_nd ha hc hac hx (h ▸ hz)
    have hyz_ne : y ≠ z := fun h ↦
      disjoint_getElem_leavesList hw_nd hb hc hbc hy (h ▸ hz)
    have hfxy : f x ≠ f y := fun h ↦ hxy_ne (hinj x hxU y hyU h)
    have hfxz : f x ≠ f z := fun h ↦ hxz_ne (hinj x hxU z hzU h)
    have hfyz : f y ≠ f z := fun h ↦ hyz_ne (hinj y hyU z hzU h)
    have hmk : ∀ (p q r : ℕ) (hp : p < ds.length) (hq : q < ds.length) (hr : r < ds.length),
        p ≠ q → p ≠ r → q ≠ r →
        ∀ u ∈ (ds[p]'hp).leavesList, ∀ v ∈ (ds[q]'hq).leavesList, ∀ w ∈ (ds[r]'hr).leavesList,
          ∃ L, T.Represents L ∧ Precedes L (f u) (f v) ∧ Precedes L (f v) (f w) := by
      intro p q r hp hq hr hpq hpr hqr u hu v hv w hw
      obtain ⟨rest, hperm⟩ := perm_prefix_three hp hq hr hpq hpr hqr
      have hrc : ∀ {d : PQTree α}, d ∈ ds → d.Represents d.leavesList := fun hd ↦
        PQTree.represents_leavesList (Or.inr (hw_can.2 _ hd).isNonNullSubtree)
      have hrest : List.Forall₂ PQTree.Represents rest (rest.map PQTree.leavesList) := by
        rw [List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr fun d hd ↦ hrc (hperm.subset
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))))
      have hw_rep : (PQTree.pNode ds).Represents
          ((ds[p]'hp).leavesList ++ (ds[q]'hq).leavesList ++ (ds[r]'hr).leavesList ++
            (rest.map PQTree.leavesList).flatten) := by
        have htot := PQTree.Represents.pNode hperm
          (.cons (hrc (List.getElem_mem hp))
            (.cons (hrc (List.getElem_mem hq))
              (.cons (hrc (List.getElem_mem hr)) hrest)))
        simpa [List.append_assoc] using htot
      obtain ⟨pre, suf, hUrep⟩ := exists_represents_with_subtree hUcs hw_sub hw_rep
      obtain ⟨L, hLrep, _, hprec⟩ := harc.exists_lift hUrep
      have huv : Precedes (pre ++ ((ds[p]'hp).leavesList ++ (ds[q]'hq).leavesList ++
          (ds[r]'hr).leavesList ++ (rest.map PQTree.leavesList).flatten) ++ suf) u v :=
        (((precedes_append_of_mem hu hv).append_right).append_right).append_left.append_right
      have hvw : Precedes (pre ++ ((ds[p]'hp).leavesList ++ (ds[q]'hq).leavesList ++
          (ds[r]'hr).leavesList ++ (rest.map PQTree.leavesList).flatten) ++ suf) v w :=
        ((precedes_append_of_mem (List.mem_append_right _ hv) hw).append_right
          |>.append_left).append_right
      exact ⟨L, hLrep, (hprec u (hmemU hp u hu) v (hmemU hq v hv)).mp huv,
        (hprec v (hmemU hq v hv) w (hmemU hr w hw)).mp hvw⟩
    obtain ⟨cs, hcs_sub, hcs3, i, j, k, hi, hj, hk, hij, hik, hjk, hxi, hyj, hzk⟩ :=
      three_leaf_pNode3 hTnd hTcs (hsub_l x hxU) (hsub_l y hyU) (hsub_l z hzU)
        hfxy hfxz hfyz
        (hmk a b c ha hb hc hab hac hbc x hx y hy z hz)
        (hmk b a c hb ha hc hab.symm hbc hac y hy x hx z hz)
        (hmk a c b ha hc hb hac hab hbc.symm x hx z hz y hy)
    exact ⟨cs, hcs_sub, hcs3,
      (isSplitNode_iff _ _ _).mpr (by
        simp only [PQTree.children_pNode]; exact ⟨i, j, hi, hj, hij, hxi, hyj⟩),
      (isSplitNode_iff _ _ _).mpr (by
        simp only [PQTree.children_pNode]; exact ⟨i, k, hi, hk, hik, hxi, hzk⟩),
      (isSplitNode_iff _ _ _).mpr (by
        simp only [PQTree.children_pNode]; exact ⟨j, k, hj, hk, hjk, hyj, hzk⟩)⟩
  have hpick : ∀ k (hk : k < ds.length), ∃ x, x ∈ (ds[k]'hk).leavesList := fun k hk ↦
    List.exists_mem_of_length_pos (PQTree.length_leavesList_pos_of_isNonNullSubtree _
      (hw_can.2 _ (List.getElem_mem hk)).isNonNullSubtree)
  obtain ⟨x₀, hx₀⟩ := hpick 0 (by omega)
  obtain ⟨y₀, hy₀⟩ := hpick 1 (by omega)
  obtain ⟨z₀, hz₀⟩ := hpick 2 (by omega)
  obtain ⟨cs, hcs_sub, hcs3, hsp01, hsp02, hsp12⟩ := htriple 0 1 2
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) x₀ hx₀ y₀ hy₀ z₀ hz₀
  refine ⟨cs, hcs_sub, hcs3, fun a b ha hb hab x hx y hy ↦ ?_⟩
  have hfor_any : ∀ (k : ℕ) (hk : k < ds.length) (u : α), u ∈ (ds[k]'hk).leavesList →
      (k ≠ 0 → IsSplitNode (.pNode cs) (f u) (f x₀)) ∧
      (k ≠ 1 → IsSplitNode (.pNode cs) (f u) (f y₀)) ∧
      (k ≠ 2 → IsSplitNode (.pNode cs) (f u) (f z₀)) := by
    intro k hk u hu
    refine ⟨fun hk0 ↦ ?_, fun hk1 ↦ ?_, fun hk2 ↦ ?_⟩
    · by_cases hk1 : k = 1
      · obtain ⟨cs', hcs'_sub, _, h1, _, h3⟩ := htriple k 0 2 hk (by omega) (by omega)
          hk0 (by omega) (by omega) u hu x₀ hx₀ z₀ hz₀
        exact (unique_splitNode hTnd hcs'_sub h3 hcs_sub hsp02) ▸ h1
      · obtain ⟨cs', hcs'_sub, _, h1, _, h3⟩ := htriple k 0 1 hk (by omega) (by omega)
          hk0 hk1 (by omega) u hu x₀ hx₀ y₀ hy₀
        exact (unique_splitNode hTnd hcs'_sub h3 hcs_sub hsp01) ▸ h1
    · by_cases hk0 : k = 0
      · obtain ⟨cs', hcs'_sub, _, h1, _, h3⟩ := htriple k 1 2 hk (by omega) (by omega)
          hk1 (by omega) (by omega) u hu y₀ hy₀ z₀ hz₀
        exact (unique_splitNode hTnd hcs'_sub h3 hcs_sub hsp12) ▸ h1
      · obtain ⟨cs', hcs'_sub, _, h1, _, h3⟩ := htriple k 1 0 hk (by omega) (by omega)
          hk1 hk0 (by omega) u hu y₀ hy₀ x₀ hx₀
        exact (unique_splitNode hTnd hcs'_sub h3 hcs_sub hsp01.symm) ▸ h1
    · by_cases hk0 : k = 0
      · obtain ⟨cs', hcs'_sub, _, h1, _, h3⟩ := htriple k 2 1 hk (by omega) (by omega)
          hk2 (by omega) (by omega) u hu z₀ hz₀ y₀ hy₀
        exact (unique_splitNode hTnd hcs'_sub h3 hcs_sub hsp12.symm) ▸ h1
      · obtain ⟨cs', hcs'_sub, _, h1, _, h3⟩ := htriple k 2 0 hk (by omega) (by omega)
          hk2 hk0 (by omega) u hu z₀ hz₀ x₀ hx₀
        exact (unique_splitNode hTnd hcs'_sub h3 hcs_sub hsp02.symm) ▸ h1
  by_cases hc0 : a ≠ 0 ∧ b ≠ 0
  · obtain ⟨cs', hcs'_sub, _, h1, h2, _⟩ :=
      htriple a b 0 ha hb (by omega) hab hc0.1 hc0.2 x hx y hy x₀ hx₀
    exact (unique_splitNode hTnd hcs'_sub h2 hcs_sub ((hfor_any a ha x hx).1 hc0.1)) ▸ h1
  · by_cases hc1 : a ≠ 1 ∧ b ≠ 1
    · obtain ⟨cs', hcs'_sub, _, h1, h2, _⟩ :=
        htriple a b 1 ha hb (by omega) hab hc1.1 hc1.2 x hx y hy y₀ hy₀
      exact (unique_splitNode hTnd hcs'_sub h2 hcs_sub ((hfor_any a ha x hx).2.1 hc1.1)) ▸ h1
    · have hc2 : a ≠ 2 ∧ b ≠ 2 := by omega
      obtain ⟨cs', hcs'_sub, _, h1, h2, _⟩ :=
        htriple a b 2 ha hb (by omega) hab hc2.1 hc2.2 x hx y hy z₀ hz₀
      exact (unique_splitNode hTnd hcs'_sub h2 hcs_sub ((hfor_any a ha x hx).2.2 hc2.1)) ▸ h1

/-! ### Disjoint-Hits Lemma and Potential Monotonicity (`NormalizedArc.phi_le`) -/

/-- Predicate: degree-`≥ 3` P-node `w` maps via `f` to degree-`≥ 3` P-node `μ` of `T`. -/
def MapsToPNode3 {α β : Type*} (f : α → β) (T : PQTree β) (w : PQTree α) (μ : PQTree β) : Prop :=
  μ.IsSubtreeOf T ∧ μ.IsPNode3 ∧ w.IsPNode3 ∧
  ∀ ds, w = .pNode ds → 3 ≤ ds.length →
    ∀ (a b : ℕ) (ha : a < ds.length) (hb : b < ds.length), a ≠ b →
      ∀ x ∈ (ds[a]'ha).leavesList, ∀ y ∈ (ds[b]'hb).leavesList,
        IsSplitNode μ (f x) (f y)

/-- Characterization of `MapsToPNode3`. -/
theorem mapsToPNode3_iff {α β : Type*} (f : α → β) (T : PQTree β) (w : PQTree α) (μ : PQTree β) :
    MapsToPNode3 f T w μ ↔
      μ.IsSubtreeOf T ∧ μ.IsPNode3 ∧ w.IsPNode3 ∧
      ∀ ds, w = .pNode ds → 3 ≤ ds.length →
        ∀ (a b : ℕ) (ha : a < ds.length) (hb : b < ds.length), a ≠ b →
          ∀ x ∈ (ds[a]'ha).leavesList, ∀ y ∈ (ds[b]'hb).leavesList,
            IsSplitNode μ (f x) (f y) := Iff.rfl

/-- Number of children of `μ` hit by leaves of subtree `s` under `f`. -/
def hitsOf {α β : Type*} [DecidableEq β] (f : α → β) (μ : PQTree β) (s : PQTree α) : ℕ :=
  (μ.children.filter fun c ↦ s.leavesList.any fun a ↦ decide (f a ∈ c.leavesList)).length

/-- **General Disjoint-Hits Lemma**: If `s₁, s₂` are disjoint subtrees of `U` (under
`NormalizedArc f U T`) and `s₁` hits at least two distinct children of a subtree `μ` of `T`,
then no child of `μ` is hit by both `s₁` and `s₂`. -/
theorem NormalizedArc.disjoint_subtrees_hit_disjoint_children {α β : Type*} [DecidableEq β]
    {f : α → β} {U : PQTree α} {T μ : PQTree β} (harc : NormalizedArc f U T)
    (hμ_sub : μ.IsSubtreeOf T) {s₁ s₂ : PQTree α}
    (hs₁ : s₁.IsSubtreeOf U) (hs₂ : s₂.IsSubtreeOf U)
    (hdisj : ∀ a ∈ s₁.leavesList, a ∉ s₂.leavesList)
    {i j : ℕ} (hi : i < μ.children.length) (hj : j < μ.children.length) (hij : i ≠ j)
    {x₁ y₁ x₂ : α} (hx₁ : x₁ ∈ s₁.leavesList) (hy₁ : y₁ ∈ s₁.leavesList)
    (hx₂ : x₂ ∈ s₂.leavesList)
    (hfx₁ : f x₁ ∈ (μ.children[i]'hi).leavesList)
    (hfy₁ : f y₁ ∈ (μ.children[j]'hj).leavesList) :
    f x₂ ∉ (μ.children[i]'hi).leavesList := by
  intro hfx₂
  have harc' := (normalizedArc_iff f U T).mp harc
  obtain ⟨hUc, hTc, hUne, _, _, _, _⟩ := harc'
  have hUcs : U.IsCanonicalSubtree := by
    have h := (PQTree.isCanonical_iff U).mp hUc
    rcases h.2 with rfl | rfl | hs
    · exact absurd rfl hUne
    · rw [PQTree.isSubtreeOf_empty] at hs₁; subst hs₁; simp at hx₁
    · exact hs
  have hTnd := ((PQTree.isCanonical_iff T).mp hTc).1
  have hμnd := hμ_sub.nodup hTnd
  have hci_sub : (μ.children[i]'hi).IsSubtreeOf T := by
    cases μ with
    | null => simp at hi
    | empty => simp at hi
    | leaf _ => simp at hi
    | pNode cs =>
      simp only [PQTree.children_pNode] at hi ⊢
      exact (PQTree.IsSubtreeOf.pChild (List.getElem_mem hi) .refl).trans hμ_sub
    | qNode cs =>
      simp only [PQTree.children_qNode] at hi ⊢
      exact (PQTree.IsSubtreeOf.qChild (List.getElem_mem hi) .refl).trans hμ_sub
  have hfy₁_notin : f y₁ ∉ (μ.children[i]'hi).leavesList := by
    have hch_nd : (μ.children.flatMap PQTree.leavesList).Nodup := by
      cases μ with
      | null => simp at hi
      | empty => simp at hi
      | leaf _ => simp at hi
      | pNode cs => simpa [PQTree.leavesList_pNode] using hμnd
      | qNode cs => simpa [PQTree.leavesList_qNode] using hμnd
    exact disjoint_getElem_leavesList hch_nd hj hi hij.symm hfy₁
  have hx₁y₁_ne : x₁ ≠ y₁ := fun h ↦ hfy₁_notin (h ▸ hfx₁)
  have hs₁_rep := PQTree.represents_leavesList
    (Or.inr (hs₁.isCanonicalSubtree hUcs).isNonNullSubtree)
  obtain ⟨l₁, hl₁_rep, hl₁_prec⟩ : ∃ l₁, s₁.Represents l₁ ∧ Precedes l₁ x₁ y₁ := by
    rcases precedes_or_precedes_of_ne hx₁ hy₁ hx₁y₁_ne with h | h
    · exact ⟨_, hs₁_rep, h⟩
    · exact ⟨_, hs₁_rep.reverse, precedes_reverse_iff.mpr h⟩
  obtain ⟨pre, suf, hctx⟩ := exists_represents_with_subtree_fixed_context hUcs hs₁
  have hUrep := hctx l₁ hl₁_rep
  have hx₂_mem : x₂ ∈ pre ++ l₁ ++ suf :=
    hUrep.perm_leavesList.symm.subset (hs₂.leavesList_subset x₂ hx₂)
  have hx₂_not_l₁ : x₂ ∉ l₁ := fun hm ↦ hdisj x₂ (hl₁_rep.perm_leavesList.subset hm) hx₂
  simp only [List.mem_append] at hx₂_mem
  have hL_sand : ∃ l, U.Represents l ∧ Precedes l x₁ y₁ ∧ Precedes l y₁ x₂ := by
    rcases hx₂_mem with (hx₂_pre | hx₂_l₁) | hx₂_suf
    · have hUrep' := hctx l₁.reverse hl₁_rep.reverse
      refine ⟨(pre ++ l₁.reverse ++ suf).reverse, hUrep'.reverse, ?_, ?_⟩
      · rw [precedes_reverse_iff]
        exact (precedes_reverse_iff.mpr hl₁_prec).append_left.append_right
      · rw [precedes_reverse_iff]
        exact (precedes_append_of_mem hx₂_pre
          (List.mem_reverse.mpr hl₁_prec.mem_right)).append_right
    · exact absurd hx₂_l₁ hx₂_not_l₁
    · exact ⟨pre ++ l₁ ++ suf, hUrep,
        hl₁_prec.append_left.append_right,
        precedes_append_of_mem (List.mem_append_right pre hl₁_prec.mem_right) hx₂_suf⟩
  obtain ⟨l, hl, h1, h2⟩ := hL_sand
  obtain ⟨L, hLrep, _, hprec⟩ := harc.exists_lift hl
  exact not_sandwiched_outside_subtree hTc hci_sub hLrep hfx₁ hfy₁_notin hfx₂
    ((hprec x₁ (hs₁.leavesList_subset x₁ hx₁) y₁ (hs₁.leavesList_subset y₁ hy₁)).mp h1)
    ((hprec y₁ (hs₁.leavesList_subset y₁ hy₁) x₂ (hs₂.leavesList_subset x₂ hx₂)).mp h2)

/-- Helper: sum of filtered lengths for pairwise-disjoint predicates bounded by `q`. -/
private theorem sum_filter_length_le_of_disjoint {α β : Type*} (cs : List α) (ds : List β)
    (p : β → α → Bool) (q : α → Bool)
    (himp : ∀ d ∈ ds, ∀ c ∈ cs, p d c = true → q c = true)
    (hdisj : ∀ (a b : ℕ) (ha : a < ds.length) (hb : b < ds.length), a ≠ b →
      ∀ c ∈ cs, p (ds[a]'ha) c = true → p (ds[b]'hb) c = false) :
    (ds.map fun d ↦ (cs.filter (p d)).length).sum ≤ (cs.filter q).length := by
  induction cs with
  | nil => simp [List.filter_nil]
  | cons c rest ih =>
    have hrest := ih (fun d hd c' hc' ↦ himp d hd c' (List.mem_cons_of_mem _ hc'))
      (fun a b ha hb hab c' hc' ↦ hdisj a b ha hb hab c' (List.mem_cons_of_mem _ hc'))
    have hstep : (ds.map fun d ↦ ((c :: rest).filter (p d)).length).sum =
        (ds.map fun d ↦ if p d c then 1 else 0).sum +
        (ds.map fun d ↦ (rest.filter (p d)).length).sum := by
      clear ih hrest himp hdisj
      induction ds with
      | nil => simp
      | cons d ds' ihd =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons, ihd, List.filter_cons]
        cases p d c <;> simp <;> omega
    rw [hstep, List.filter_cons]
    have hbound_c : (ds.map fun d ↦ if p d c then 1 else 0).sum ≤ if q c then 1 else 0 := by
      by_cases hex : ∃ (a : ℕ) (ha : a < ds.length), p (ds[a]'ha) c = true
      · obtain ⟨a, ha, hpa⟩ := hex
        have hqc : q c = true := himp _ (List.getElem_mem ha) c List.mem_cons_self hpa
        simp only [hqc, ↓reduceIte]
        have hall : ∀ (l : List β) (k : ℕ) (hk : k < l.length),
            (∀ j (hj : j < l.length), j ≠ k → p (l[j]'hj) c = false) →
            (l.map fun d ↦ if p d c then 1 else 0).sum ≤ 1 := by
          intro l k hk hzero
          induction l generalizing k with
          | nil => simp at hk
          | cons d ds' ihl =>
            cases k with
            | zero =>
              have h0 : (ds'.map fun d' ↦ if p d' c then 1 else 0).sum = 0 := by
                rw [List.sum_eq_zero_iff]
                intro n hn
                obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hn
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd'
                have hf : p (ds'[j]'hj) c = false := by
                  simpa using hzero (j + 1) (Nat.succ_lt_succ hj) (by omega)
                simp [hf]
              simp only [List.map_cons, List.sum_cons, h0, add_zero]
              cases p d c <;> simp
            | succ k' =>
              have hf : p d c = false := hzero 0 (by simp) (by omega)
              have hrec := ihl k' (Nat.lt_of_succ_lt_succ hk) fun j hj hne ↦ by
                simpa using hzero (j + 1) (Nat.succ_lt_succ hj) (by omega)
              simp only [List.map_cons, List.sum_cons, hf, Bool.false_eq_true, ↓reduceIte, zero_add]
              exact hrec
        exact hall ds a ha fun j hj hne ↦ hdisj a j ha hj hne.symm c List.mem_cons_self hpa
      · have h0 : (ds.map fun d ↦ if p d c then 1 else 0).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro n hn
          obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hn
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd'
          have hf : p (ds[j]'hj) c = false := by
            cases hpd : p (ds[j]'hj) c
            · rfl
            · exact absurd ⟨j, hj, hpd⟩ hex
          simp [hf]
        rw [h0]; exact Nat.zero_le _
    cases hqc : q c <;>
      simp only [hqc, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hbound_c ⊢ <;> omega

/-- Potential contribution of `s` mapped to a fixed degree-`≥ 3` P-node `μ` of `T`. -/
private noncomputable def phiAt {α β : Type*} (f : α → β) (T μ : PQTree β) : PQTree α → ℕ
  | .null => 0
  | .empty => 0
  | .leaf _ => 0
  | .pNode ds =>
    (if (Classical.dec (3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ)).decide then
      ds.length - 2 else 0) + (ds.map (phiAt f T μ)).sum
  | .qNode ds => (ds.map (phiAt f T μ)).sum
termination_by s => sizeOf s
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem ‹_›
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

private theorem phiAt_null {α β : Type*} (f : α → β) (T μ : PQTree β) :
    phiAt f T μ .null = 0 := by rw [phiAt]

private theorem phiAt_empty {α β : Type*} (f : α → β) (T μ : PQTree β) :
    phiAt f T μ .empty = 0 := by rw [phiAt]

private theorem phiAt_leaf {α β : Type*} (f : α → β) (T μ : PQTree β) (a : α) :
    phiAt f T μ (.leaf a) = 0 := by rw [phiAt]

private theorem phiAt_pNode {α β : Type*} (f : α → β) (T μ : PQTree β) (ds : List (PQTree α)) :
    phiAt f T μ (.pNode ds) =
      (if (Classical.dec (3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ)).decide then
        ds.length - 2 else 0) + (ds.map (phiAt f T μ)).sum := by rw [phiAt]

private theorem phiAt_qNode {α β : Type*} (f : α → β) (T μ : PQTree β) (ds : List (PQTree α)) :
    phiAt f T μ (.qNode ds) = (ds.map (phiAt f T μ)).sum := by rw [phiAt]

/-- Helper: double-sum interchange for `phiAt`. -/
private theorem sum_phiAt_swap {α β : Type*} (f : α → β) (T : PQTree β)
    (ls : List (PQTree β)) (ms : List (PQTree α)) :
    (ls.map fun μ ↦ (ms.map (phiAt f T μ)).sum).sum =
    (ms.map fun d ↦ (ls.map fun μ ↦ phiAt f T μ d).sum).sum := by
  induction ls with
  | nil => simp
  | cons μ ls' ihl =>
    simp only [List.map_cons, List.sum_cons, ihl]
    clear ihl
    induction ms with
    | nil => simp
    | cons d ms' ihm => simp only [List.map_cons, List.sum_cons]; omega

/-- Sum of `phiAt f T μ s` over all `μ ∈ T.pNodes3` equals `s.phi`. -/
private theorem phiAt_sum_eq_phi {α β : Type*} [DecidableEq β] {f : α → β}
    {U : PQTree α} {T : PQTree β} (harc : NormalizedArc f U T)
    (hUcs : U.IsCanonicalSubtree) (hTcs : T.IsCanonicalSubtree)
    (s : PQTree α) (hs : s.IsSubtreeOf U) :
    (T.pNodes3.map fun μ ↦ phiAt f T μ s).sum = s.phi := by
  classical
  have hTnd := ((PQTree.isCanonical_iff T).mp ((normalizedArc_iff f U T).mp harc).2.1).1
  have hTp3_nd := PQTree.pNodes3_nodup hTnd hTcs
  match s with
  | .null =>
    have h0 : ∀ l : List (PQTree β), (l.map fun μ ↦ phiAt f T μ .null).sum = 0 := fun l ↦ by
      induction l with
      | nil => simp
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, phiAt_null, zero_add, ih]
    rw [h0, PQTree.phi_null]
  | .empty =>
    have h0 : ∀ l : List (PQTree β), (l.map fun μ ↦ phiAt f T μ .empty).sum = 0 := fun l ↦ by
      induction l with
      | nil => simp
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, phiAt_empty, zero_add, ih]
    rw [h0, PQTree.phi_empty]
  | .leaf a =>
    have h0 : ∀ l : List (PQTree β), (l.map fun μ ↦ phiAt f T μ (.leaf a)).sum = 0 := fun l ↦ by
      induction l with
      | nil => simp
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, phiAt_leaf, zero_add, ih]
    rw [h0, PQTree.phi_leaf]
  | .qNode ds =>
    rw [PQTree.phi_qNode]
    have hphi_q : (T.pNodes3.map fun μ ↦ phiAt f T μ (.qNode ds)).sum =
        (T.pNodes3.map fun μ ↦ (ds.map (phiAt f T μ)).sum).sum := by
      congr 1; exact List.map_congr_left fun μ _ ↦ phiAt_qNode f T μ ds
    rw [hphi_q, sum_phiAt_swap]
    congr 1
    exact List.map_congr_left fun d hd ↦
      phiAt_sum_eq_phi harc hUcs hTcs d ((PQTree.IsSubtreeOf.qChild hd .refl).trans hs)
  | .pNode ds =>
    rw [PQTree.phi_pNode]
    have hphi_p : (T.pNodes3.map fun μ ↦ phiAt f T μ (.pNode ds)).sum =
        (T.pNodes3.map fun μ ↦
          if (Classical.dec (3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ)).decide then
            ds.length - 2 else 0).sum +
        (T.pNodes3.map fun μ ↦ (ds.map (phiAt f T μ)).sum).sum := by
      have hgen : ∀ ls : List (PQTree β),
          (ls.map fun μ ↦ phiAt f T μ (.pNode ds)).sum =
          (ls.map fun μ ↦
            if (Classical.dec (3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ)).decide then
              ds.length - 2 else 0).sum +
          (ls.map fun μ ↦ (ds.map (phiAt f T μ)).sum).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons μ ls' ihl =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, phiAt_pNode, ihl]
          omega
      exact hgen T.pNodes3
    rw [hphi_p, sum_phiAt_swap]
    have hrec_eq : (ds.map fun d ↦ (T.pNodes3.map fun μ ↦ phiAt f T μ d).sum).sum =
        (ds.map PQTree.phi).sum := by
      congr 1
      exact List.map_congr_left fun d hd ↦
        phiAt_sum_eq_phi harc hUcs hTcs d ((PQTree.IsSubtreeOf.pChild hd .refl).trans hs)
    rw [hrec_eq]
    congr 1
    by_cases h3 : 3 ≤ ds.length
    · obtain ⟨cs, hcs_sub, hcs3, hsplit⟩ := harc.pNode3_lifts hs h3
      have hμ0_mem : PQTree.pNode cs ∈ T.pNodes3 :=
        (PQTree.mem_pNodes3_iff T _).mpr ⟨hcs_sub, (PQTree.isPNode3_iff _).mpr ⟨cs, rfl, hcs3⟩⟩
      have hμ0_map : MapsToPNode3 f T (.pNode ds) (.pNode cs) :=
        ⟨hcs_sub, (PQTree.isPNode3_iff _).mpr ⟨cs, rfl, hcs3⟩,
          (PQTree.isPNode3_iff _).mpr ⟨ds, rfl, h3⟩,
          fun ds' hEq _ a b ha hb hab x hx y hy ↦ by
            cases hEq; exact hsplit a b ha hb hab x hx y hy⟩
      have hμ_uniq : ∀ μ ∈ T.pNodes3, MapsToPNode3 f T (.pNode ds) μ → μ = .pNode cs := by
        intro μ _ hmap
        have hscan := hs.isCanonicalSubtree hUcs
        rw [PQTree.isCanonicalSubtree_pNode] at hscan
        obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_length_pos
          (PQTree.length_leavesList_pos_of_isNonNullSubtree _
            (hscan.2 _ (List.getElem_mem (by omega : 0 < ds.length))).isNonNullSubtree)
        obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_length_pos
          (PQTree.length_leavesList_pos_of_isNonNullSubtree _
            (hscan.2 _ (List.getElem_mem (by omega : 1 < ds.length))).isNonNullSubtree)
        exact unique_splitNode hTnd hmap.1
          (hmap.2.2.2 ds rfl h3 0 1 (by omega) (by omega) (by omega) x₀ hx₀ y₀ hy₀)
          hcs_sub (hsplit 0 1 (by omega) (by omega) (by omega) x₀ hx₀ y₀ hy₀)
      have hsum_one : ∀ (ls : List (PQTree β)), ls.Nodup → PQTree.pNode cs ∈ ls →
          (∀ μ ∈ ls, MapsToPNode3 f T (.pNode ds) μ → μ = .pNode cs) →
          (ls.map fun μ ↦
            if (Classical.dec (3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ)).decide then
              ds.length - 2 else 0).sum = ds.length - 2 := by
        intro ls hnd_l hmem_l huniq_l
        induction ls with
        | nil => exact absurd hmem_l List.not_mem_nil
        | cons μ rest ih =>
          rw [List.nodup_cons] at hnd_l
          rw [List.mem_cons] at hmem_l
          rw [List.map_cons, List.sum_cons]
          rcases hmem_l with rfl | hmem_r
          · have h0 : (rest.map fun μ' ↦
                if (Classical.dec (3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ')).decide then
                  ds.length - 2 else 0).sum = 0 := by
              rw [List.sum_eq_zero_iff]
              intro n hn
              obtain ⟨μ', hμ', rfl⟩ := List.mem_map.mp hn
              have hne : ¬ (3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ') := fun hm ↦
                hnd_l.1 (huniq_l μ' (List.mem_cons_of_mem _ hμ') hm.2 ▸ hμ')
              simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [h0, add_zero]
            have hcond : 3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) (.pNode cs) := ⟨h3, hμ0_map⟩
            simp [hcond]
          · have hne : ¬ (3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ) := fun hm ↦
              hnd_l.1 (huniq_l μ List.mem_cons_self hm.2 ▸ hmem_r)
            simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
            exact ih hnd_l.2 hmem_r fun μ' hμ' ↦ huniq_l μ' (List.mem_cons_of_mem _ hμ')
      exact hsum_one T.pNodes3 hTp3_nd hμ0_mem hμ_uniq
    · have h0 : (T.pNodes3.map fun μ ↦
          if (Classical.dec (3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ)).decide then
            ds.length - 2 else 0).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro n hn
        obtain ⟨μ, _, rfl⟩ := List.mem_map.mp hn
        simp [h3]
      rw [h0]; omega
termination_by sizeOf s
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hd
    first | simp only [PQTree.pNode.sizeOf_spec]; omega
          | simp only [PQTree.qNode.sizeOf_spec]; omega

/-- Inductive bound `phiAt f T μ s + 2 ≤ hitsOf f μ s` whenever `phiAt f T μ s > 0`. -/
private theorem phiAt_add_two_le_hitsOf {α β : Type*} [DecidableEq β] {f : α → β}
    {U : PQTree α} {T μ : PQTree β} (harc : NormalizedArc f U T)
    (hUcs : U.IsCanonicalSubtree) (hTcs : T.IsCanonicalSubtree)
    (hμ_sub : μ.IsSubtreeOf T) (hμ_p3 : μ.IsPNode3)
    (s : PQTree α) (hs : s.IsSubtreeOf U) (hpos : 0 < phiAt f T μ s) :
    phiAt f T μ s + 2 ≤ hitsOf f μ s := by
  classical
  have hUnd := ((PQTree.isCanonical_iff U).mp ((normalizedArc_iff f U T).mp harc).1).1
  have hTnd := ((PQTree.isCanonical_iff T).mp ((normalizedArc_iff f U T).mp harc).2.1).1
  -- Reusable helper for the non-mapping child-sum step (shared by `.qNode` and non-mapped `.pNode`)
  have hnonmap_step : ∀ (ds : List (PQTree α))
      (hsz : ∀ d ∈ ds, sizeOf d < sizeOf s)
      (hsub_d : ∀ d ∈ ds, d.IsSubtreeOf s)
      (hs_nd : (ds.flatMap PQTree.leavesList).Nodup)
      (hcan_d : ∀ d ∈ ds, d.IsCanonicalSubtree)
      (hih_d : ∀ d ∈ ds, 0 < phiAt f T μ d → phiAt f T μ d + 2 ≤ hitsOf f μ d)
      (hsum_pos : 0 < (ds.map (phiAt f T μ)).sum),
      (ds.map (phiAt f T μ)).sum + 2 ≤ hitsOf f μ s := by
    intro ds hsz hsub_d hs_nd hcan_d hih_d hsum_pos
    let ds_pos := ds.filter fun d ↦ decide (0 < phiAt f T μ d)
    have hpos_sum : (ds_pos.map (phiAt f T μ)).sum = (ds.map (phiAt f T μ)).sum := by
      clear hsz hsum_pos hs_nd hsub_d hcan_d hih_d
      induction ds with
      | nil => simp [ds_pos]
      | cons d rest ih =>
        dsimp only [ds_pos] at ih ⊢
        rw [List.filter_cons]
        by_cases h0 : 0 < phiAt f T μ d
        · simp [h0, ih]
        · have heq : phiAt f T μ d = 0 := by omega
          simp [heq, ih]
    have hds_pos_ne : 0 < ds_pos.length := by
      by_contra h0
      have hnil : ds_pos = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hnil, List.map_nil, List.sum_nil] at hpos_sum
      omega
    have hih_pos : (ds_pos.map (phiAt f T μ)).sum + 2 * ds_pos.length ≤
        (ds_pos.map (hitsOf f μ)).sum := by
      have hgen : ∀ l : List (PQTree α),
          (∀ d ∈ l, d ∈ ds ∧ 0 < phiAt f T μ d) →
          (l.map (phiAt f T μ)).sum + 2 * l.length ≤ (l.map (hitsOf f μ)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons d rest ih =>
          have h1 := hih_d d (hl d List.mem_cons_self).1 (hl d List.mem_cons_self).2
          have h2 := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
      exact hgen ds_pos fun d hd ↦
        ⟨List.mem_of_mem_filter hd, of_decide_eq_true (List.mem_filter.mp hd).2⟩
    have hds_nd : ds.Nodup := nodup_children_of_nodup_flatMap hs_nd fun d hd ↦
      PQTree.length_leavesList_pos_of_isNonNullSubtree d (hcan_d d hd).isNonNullSubtree
    have hds_pos_nd : ds_pos.Nodup := hds_nd.filter _
    have hhits_le : (ds_pos.map (hitsOf f μ)).sum ≤ hitsOf f μ s := by
      refine sum_filter_length_le_of_disjoint μ.children ds_pos
        (fun d c ↦ d.leavesList.any fun a ↦ decide (f a ∈ c.leavesList))
        (fun c ↦ s.leavesList.any fun a ↦ decide (f a ∈ c.leavesList))
        (fun d hd c _ hhit ↦ ?_) (fun a b ha hb hab c hc hhit ↦ ?_)
      · rw [List.any_eq_true] at hhit ⊢
        obtain ⟨x, hx, hfx⟩ := hhit
        exact ⟨x, (hsub_d d (List.mem_of_mem_filter hd)).leavesList_subset x hx, hfx⟩
      · rw [Bool.eq_false_iff]; intro hhit2
        have hda_mem := List.mem_of_mem_filter (List.getElem_mem ha)
        have hdb_mem := List.mem_of_mem_filter (List.getElem_mem hb)
        have hda_sub := (hsub_d _ hda_mem).trans hs
        have hdb_sub := (hsub_d _ hdb_mem).trans hs
        have hda_pos : 0 < phiAt f T μ (ds_pos[a]'ha) :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem ha)).2
        have hda_hits : 2 ≤ hitsOf f μ (ds_pos[a]'ha) := by
          have := hih_d _ hda_mem hda_pos; omega
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        have hex_j : ∃ (j : ℕ) (hj : j < μ.children.length), j ≠ i ∧
            (ds_pos[a]'ha).leavesList.any
              (fun x ↦ decide (f x ∈ (μ.children[j]'hj).leavesList)) = true := by
          have hμnd := hμ_sub.nodup hTnd
          have hμcan := hμ_sub.isCanonicalSubtree hTcs
          have hμch_nd : μ.children.Nodup := by
            rw [PQTree.isPNode3_iff] at hμ_p3
            obtain ⟨cs, rfl, _⟩ := hμ_p3
            rw [PQTree.isCanonicalSubtree_pNode] at hμcan
            rw [PQTree.leavesList_pNode] at hμnd
            simp only [PQTree.children_pNode]
            exact nodup_children_of_nodup_flatMap hμnd fun c' hc' ↦
              PQTree.length_leavesList_pos_of_isNonNullSubtree c' (hμcan.2 c' hc').isNonNullSubtree
          set flt := μ.children.filter fun c' ↦
              (ds_pos[a]'ha).leavesList.any fun x ↦ decide (f x ∈ c'.leavesList)
          have hflt_nd : flt.Nodup := hμch_nd.filter _
          have hlen2 : 2 ≤ flt.length := hda_hits
          have hne01 : flt[0]'(by omega) ≠ flt[1]'(by omega) := fun h ↦ by
            have := (List.Nodup.getElem_inj_iff hflt_nd).mp h; omega
          by_cases h0 : flt[0]'(by omega) = μ.children[i]'hi
          · have hm1 := List.mem_filter.mp (List.getElem_mem (by omega : 1 < flt.length))
            obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hm1.1
            exact ⟨j, hj, fun hij ↦ hne01 (h0.trans (by subst hij; exact hj_eq)), hj_eq ▸ hm1.2⟩
          · have hm0 := List.mem_filter.mp (List.getElem_mem (by omega : 0 < flt.length))
            obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hm0.1
            exact ⟨j, hj, fun hij ↦ h0 (hj_eq.symm.trans (by subst hij; rfl)), hj_eq ▸ hm0.2⟩
        obtain ⟨j, hj, hji, hhit_j⟩ := hex_j
        rw [List.any_eq_true] at hhit hhit2 hhit_j
        obtain ⟨x₁, hx₁, hfx₁⟩ := hhit
        obtain ⟨x₂, hx₂, hfx₂⟩ := hhit2
        obtain ⟨y₁, hy₁, hfy₁⟩ := hhit_j
        have hdisj_ab : ∀ u ∈ (ds_pos[a]'ha).leavesList, u ∉ (ds_pos[b]'hb).leavesList := by
          obtain ⟨ia, hia, hia_eq⟩ := List.mem_iff_getElem.mp hda_mem
          obtain ⟨ib, hib, hib_eq⟩ := List.mem_iff_getElem.mp hdb_mem
          have hiab : ia ≠ ib := fun heq ↦ hab ((List.Nodup.getElem_inj_iff hds_pos_nd).mp
            (hia_eq.symm.trans (by subst heq; exact hib_eq)))
          exact fun u hu₁ hu₂ ↦ disjoint_getElem_leavesList hs_nd hia hib hiab
            (hia_eq ▸ hu₁) (hib_eq ▸ hu₂)
        exact harc.disjoint_subtrees_hit_disjoint_children hμ_sub hda_sub hdb_sub hdisj_ab
          hi hj hji.symm hx₁ hy₁ hx₂ (of_decide_eq_true hfx₁) (of_decide_eq_true hfy₁)
          (of_decide_eq_true hfx₂)
    omega
  match s with
  | .null => rw [phiAt_null] at hpos; omega
  | .empty => rw [phiAt_empty] at hpos; omega
  | .leaf _ => rw [phiAt_leaf] at hpos; omega
  | .qNode ds =>
    rw [phiAt_qNode] at hpos ⊢
    have hscan := hs.isCanonicalSubtree hUcs
    rw [PQTree.isCanonicalSubtree_qNode] at hscan
    exact hnonmap_step ds
      (fun d hd ↦ by have := List.sizeOf_lt_of_mem hd; simp only [PQTree.qNode.sizeOf_spec]; omega)
      (fun d hd ↦ .qChild hd .refl)
      (by simpa [PQTree.leavesList_qNode] using hs.nodup hUnd)
      hscan.2
      (fun d hd hd0 ↦ phiAt_add_two_le_hitsOf harc hUcs hTcs hμ_sub hμ_p3 d
        ((PQTree.IsSubtreeOf.qChild hd .refl).trans hs) hd0)
      hpos
  | .pNode ds =>
    rw [phiAt_pNode] at hpos ⊢
    have hscan := hs.isCanonicalSubtree hUcs
    rw [PQTree.isCanonicalSubtree_pNode] at hscan
    by_cases hmap : 3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ
    · have hdec : (Classical.dec (3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ)).decide = true :=
        by simp [hmap]
      simp only [hdec, ↓reduceIte] at hpos ⊢
      have hch_bound : (ds.map (phiAt f T μ)).sum + ds.length ≤ (ds.map (hitsOf f μ)).sum := by
        have hgen : ∀ l : List (PQTree α),
            (∀ d ∈ l, d ∈ ds) →
            (l.map (phiAt f T μ)).sum + l.length ≤ (l.map (hitsOf f μ)).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons d rest ih =>
            have hd_mem := hl d List.mem_cons_self
            have hd_sub := (PQTree.IsSubtreeOf.pChild hd_mem .refl).trans hs
            have h1 : phiAt f T μ d + 1 ≤ hitsOf f μ d := by
              by_cases hd0 : 0 < phiAt f T μ d
              · have := phiAt_add_two_le_hitsOf harc hUcs hTcs hμ_sub hμ_p3 d hd_sub hd0; omega
              · have hze : phiAt f T μ d = 0 := by omega
                rw [hze, zero_add]
                obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp hd_mem
                let ib : ℕ := if ia = 0 then 1 else 0
                have hib : ib < ds.length := by dsimp only [ib]; split_ifs <;> omega
                have hiab : ia ≠ ib := by dsimp only [ib]; split_ifs <;> omega
                obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos
                  (PQTree.length_leavesList_pos_of_isNonNullSubtree _
                    (hscan.2 _ (List.getElem_mem hia)).isNonNullSubtree)
                obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos
                  (PQTree.length_leavesList_pos_of_isNonNullSubtree _
                    (hscan.2 _ (List.getElem_mem hib)).isNonNullSubtree)
                have hsp := hmap.2.2.2.2 ds rfl hmap.1 ia ib hia hib hiab x hx y hy
                rw [isSplitNode_iff] at hsp
                obtain ⟨i, _, hi, _, _, hfx, _⟩ := hsp
                have hmem_flt : μ.children[i]'hi ∈ μ.children.filter
                    (fun c ↦ (ds[ia]'hia).leavesList.any fun a ↦ decide (f a ∈ c.leavesList)) :=
                  List.mem_filter.mpr ⟨List.getElem_mem hi,
                    List.any_eq_true.mpr ⟨x, hx, decide_eq_true hfx⟩⟩
                exact List.length_pos_of_mem hmem_flt
            have h2 := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            omega
        exact hgen ds (fun _ h ↦ h)
      have hhits_le : (ds.map (hitsOf f μ)).sum ≤ hitsOf f μ (.pNode ds) := by
        refine sum_filter_length_le_of_disjoint μ.children ds
          (fun d c ↦ d.leavesList.any fun a ↦ decide (f a ∈ c.leavesList))
          (fun c ↦ (PQTree.pNode ds).leavesList.any fun a ↦ decide (f a ∈ c.leavesList))
          (fun d hd c _ hhit ↦ ?_) (fun a b ha hb hab c hc hhit ↦ ?_)
        · rw [List.any_eq_true] at hhit ⊢
          obtain ⟨x, hx, hfx⟩ := hhit
          exact ⟨x, (PQTree.IsSubtreeOf.pChild hd .refl).leavesList_subset x hx, hfx⟩
        · rw [Bool.eq_false_iff]; intro hhit2
          rw [List.any_eq_true] at hhit hhit2
          obtain ⟨x, hx, hfx⟩ := hhit
          obtain ⟨y, hy, hfy⟩ := hhit2
          have hsp := hmap.2.2.2.2 ds rfl hmap.1 a b ha hb hab x hx y hy
          rw [isSplitNode_iff] at hsp
          obtain ⟨i, j, hi, hj, hij, hxi, hyj⟩ := hsp
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
          have hμnd := hμ_sub.nodup hTnd
          have hμch_nd : (μ.children.flatMap PQTree.leavesList).Nodup := by
            rw [PQTree.isPNode3_iff] at hμ_p3
            obtain ⟨cs, rfl, _⟩ := hμ_p3
            simpa [PQTree.leavesList_pNode] using hμnd
          have hik : i = k := by
            by_contra h; exact disjoint_getElem_leavesList hμch_nd hi hk h hxi
              (of_decide_eq_true hfx)
          have hjk : j = k := by
            by_contra h; exact disjoint_getElem_leavesList hμch_nd hj hk h hyj
              (of_decide_eq_true hfy)
          exact hij (hik.trans hjk.symm)
      omega
    · simp only [hmap, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hpos ⊢
      exact hnonmap_step ds
        (fun d hd ↦ by
          have := List.sizeOf_lt_of_mem hd; simp only [PQTree.pNode.sizeOf_spec]; omega)
        (fun d hd ↦ .pChild hd .refl)
        (by simpa [PQTree.leavesList_pNode] using hs.nodup hUnd)
        hscan.2
        (fun d hd hd0 ↦ phiAt_add_two_le_hitsOf harc hUcs hTcs hμ_sub hμ_p3 d
          ((PQTree.IsSubtreeOf.pChild hd .refl).trans hs) hd0)
        hpos
termination_by sizeOf s
decreasing_by
  all_goals
    first
      | (have hlt := List.sizeOf_lt_of_mem hd
         first | (simp only [PQTree.qNode.sizeOf_spec]; omega)
               | (simp only [PQTree.pNode.sizeOf_spec]; omega))
      | (have hlt := List.sizeOf_lt_of_mem hd_mem
         simp only [PQTree.pNode.sizeOf_spec]; omega)

/-- **Potential Monotonicity (`NormalizedArc.phi_le`)**: Every normalized arc `U ⪯ T` satisfies
$\Phi(U) \le \Phi(T)$. -/
theorem NormalizedArc.phi_le {α β : Type*} [DecidableEq β] {f : α → β}
    {U : PQTree α} {T : PQTree β} (harc : NormalizedArc f U T) : U.phi ≤ T.phi := by
  have harc' := (normalizedArc_iff f U T).mp harc
  obtain ⟨hUc, hTc, hUne, hTne, _, hsub_l, _⟩ := harc'
  have hUcan' := (PQTree.isCanonical_iff U).mp hUc
  have hTcan' := (PQTree.isCanonical_iff T).mp hTc
  rcases hUcan'.2 with rfl | rfl | hUcs
  · exact absurd rfl hUne
  · rw [PQTree.phi_empty]; exact Nat.zero_le _
  · rcases hTcan'.2 with rfl | rfl | hTcs
    · exact absurd rfl hTne
    · have hpos := PQTree.length_leavesList_pos_of_isNonNullSubtree U hUcs.isNonNullSubtree
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
      have := hsub_l x hx
      simp at this
    · rw [← phiAt_sum_eq_phi harc hUcs hTcs U .refl, ← PQTree.sum_pNodes3_sub_two T]
      have hterm : ∀ μ ∈ T.pNodes3, phiAt f T μ U ≤ μ.children.length - 2 := by
        intro μ hμ
        obtain ⟨hμ_sub, hμ_p3⟩ := (PQTree.mem_pNodes3_iff T μ).mp hμ
        by_cases h0 : 0 < phiAt f T μ U
        · have h1 := phiAt_add_two_le_hitsOf harc hUcs hTcs hμ_sub hμ_p3 U .refl h0
          have h2 : hitsOf f μ U ≤ μ.children.length := List.length_filter_le _ _
          omega
        · omega
      have hsum_le : ∀ (ls : List (PQTree β)), (∀ μ ∈ ls, phiAt f T μ U ≤ μ.children.length - 2) →
          (ls.map fun μ ↦ phiAt f T μ U).sum ≤ (ls.map fun μ ↦ μ.children.length - 2).sum := by
        intro ls hl
        induction ls with
        | nil => simp
        | cons μ rest ih =>
          have h1 := hl μ List.mem_cons_self
          have h2 := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons]; omega
      exact hsum_le T.pNodes3 hterm

/-- Helper: if `(l.map f).sum > 0`, some element of `l` has `0 < f x`. -/
private theorem exists_mem_of_sum_map_pos {α : Type*} (l : List α) (f : α → ℕ)
    (hpos : 0 < (l.map f).sum) : ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp at hpos
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons] at hpos
    by_cases ha : 0 < f a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨x, hx, hfx⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- If `0 < phiAt f T μ s`, then some subtree `w` of `s` satisfies `MapsToPNode3 f T w μ`. -/
private theorem exists_mapsToPNode3_of_phiAt_pos {α β : Type*} {f : α → β} {T μ : PQTree β}
    {s : PQTree α} (hpos : 0 < phiAt f T μ s) :
    ∃ w, w.IsSubtreeOf s ∧ MapsToPNode3 f T w μ := by
  match s with
  | .null => rw [phiAt_null] at hpos; omega
  | .empty => rw [phiAt_empty] at hpos; omega
  | .leaf _ => rw [phiAt_leaf] at hpos; omega
  | .qNode ds =>
    rw [phiAt_qNode] at hpos
    obtain ⟨d, hd, hdpos⟩ := exists_mem_of_sum_map_pos ds (phiAt f T μ) hpos
    obtain ⟨w, hw, hmap⟩ := exists_mapsToPNode3_of_phiAt_pos hdpos
    exact ⟨w, hw.trans (.qChild hd .refl), hmap⟩
  | .pNode ds =>
    rw [phiAt_pNode] at hpos
    by_cases hmap : 3 ≤ ds.length ∧ MapsToPNode3 f T (.pNode ds) μ
    · exact ⟨.pNode ds, .refl, hmap.2⟩
    · simp only [hmap, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hpos
      obtain ⟨d, hd, hdpos⟩ := exists_mem_of_sum_map_pos ds (phiAt f T μ) hpos
      obtain ⟨w, hw, hmap'⟩ := exists_mapsToPNode3_of_phiAt_pos hdpos
      exact ⟨w, hw.trans (.pChild hd .refl), hmap'⟩
termination_by sizeOf s
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hd
    first | simp only [PQTree.qNode.sizeOf_spec]; omega
          | simp only [PQTree.pNode.sizeOf_spec]; omega

/-- Helper: if at most one element of a list of natural numbers is positive and every element is
at most `B`, then the sum of the list is at most `B`. -/
private theorem sum_le_of_at_most_one_pos (l : List ℕ) (B : ℕ)
    (hle : ∀ x ∈ l, x ≤ B)
    (huniq : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      0 < l[i]'hi → 0 < l[j]'hj → i = j) : l.sum ≤ B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.sum_cons]
    by_cases ha : 0 < a
    · have hrest0 : rest.sum = 0 := by
        have hzero : ∀ x ∈ rest, x = 0 := fun x hx ↦ by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          by_contra hne
          have hpos : 0 < rest[j]'hj := Nat.pos_of_ne_zero hne
          have h0 : 0 < (a :: rest)[0]'(by simp) := ha
          have h1 : 0 < (a :: rest)[j + 1]'(by simp; omega) := hpos
          have := huniq 0 (j + 1) (by simp) (by simp; omega) h0 h1
          omega
        clear ih hle huniq
        induction rest with
        | nil => simp
        | cons y ys ihy =>
          rw [List.sum_cons, hzero y List.mem_cons_self, zero_add]
          exact ihy fun z hz ↦ hzero z (List.mem_cons_of_mem _ hz)
      have haB := hle a List.mem_cons_self
      omega
    · have ha0 : a = 0 := by omega
      rw [ha0, zero_add]
      exact ih (fun x hx ↦ hle x (List.mem_cons_of_mem _ hx))
        (fun i j hi hj h1 h2 ↦ by
          have := huniq (i + 1) (j + 1) (by simp; omega) (by simp; omega) h1 h2
          omega)

/-- **Disjoint-Target Potential Monotonicity**: If a list of normalized arcs `f_i : U_i ⪯ T`
have pairwise disjoint target degree-`≥ 3` P-nodes in `T` (no `μ` receives a degree-`≥ 3` P-node
from two distinct entries), then `∑_i U_i.phi ≤ T.phi`. -/
theorem sum_phi_le_of_disjoint_targets {α β : Type*} [DecidableEq β] {T : PQTree β}
    (hTc : T.IsCanonical) (hTne : T ≠ .null)
    (items : List (PQTree α × (α → β)))
    (harcs : ∀ it ∈ items, NormalizedArc it.2 it.1 T)
    (hdisj : ∀ (i j : ℕ) (hi : i < items.length) (hj : j < items.length),
      ∀ (μ : PQTree β) (w₁ w₂ : PQTree α),
        w₁.IsSubtreeOf (items[i]'hi).1 → w₂.IsSubtreeOf (items[j]'hj).1 →
        MapsToPNode3 (items[i]'hi).2 T w₁ μ → MapsToPNode3 (items[j]'hj).2 T w₂ μ → i = j) :
    (items.map fun it ↦ it.1.phi).sum ≤ T.phi := by
  have hTcan' := (PQTree.isCanonical_iff T).mp hTc
  rcases hTcan'.2 with rfl | rfl | hTcs
  · exact absurd rfl hTne
  · rw [PQTree.phi_empty]
    have h0 : ∀ l : List (PQTree α × (α → β)),
        (∀ it ∈ l, NormalizedArc it.2 it.1 .empty) → (l.map fun it ↦ it.1.phi).sum = 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons it rest ih =>
        have h1 := (hl it List.mem_cons_self).phi_le
        rw [PQTree.phi_empty] at h1
        simp only [List.map_cons, List.sum_cons, Nat.eq_zero_of_le_zero h1, zero_add]
        exact ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    rw [h0 items harcs]
  · have hswap : ∀ (ls : List (PQTree β)) (ms : List (PQTree α × (α → β))),
        (ms.map fun it ↦ (ls.map fun μ ↦ phiAt it.2 T μ it.1).sum).sum =
        (ls.map fun μ ↦ (ms.map fun it ↦ phiAt it.2 T μ it.1).sum).sum := by
      intro ls ms
      induction ls with
      | nil => simp
      | cons μ ls' ihl =>
        simp only [List.map_cons, List.sum_cons, ← ihl]
        clear ihl
        induction ms with
        | nil => simp
        | cons it ms' ihm => simp only [List.map_cons, List.sum_cons]; omega
    have hlhs : (items.map fun it ↦ it.1.phi).sum =
        (items.map fun it ↦ (T.pNodes3.map fun μ ↦ phiAt it.2 T μ it.1).sum).sum := by
      congr 1
      refine List.map_congr_left fun it hit ↦ ?_
      have harc := harcs it hit
      have harc' := (normalizedArc_iff it.2 it.1 T).mp harc
      rcases ((PQTree.isCanonical_iff it.1).mp harc'.1).2 with hnull | hempty | hUcs
      · exact absurd hnull harc'.2.2.1
      · rw [hempty, PQTree.phi_empty]
        have h0 : ∀ l : List (PQTree β), (l.map fun μ ↦ phiAt it.2 T μ .empty).sum = 0 := by
          intro l; induction l with
          | nil => simp
          | cons _ _ ih => rw [List.map_cons, List.sum_cons, phiAt_empty, zero_add, ih]
        rw [h0]
      · exact (phiAt_sum_eq_phi harc hUcs hTcs it.1 .refl).symm
    rw [hlhs, hswap, ← PQTree.sum_pNodes3_sub_two T]
    have hterm : ∀ μ ∈ T.pNodes3,
        (items.map fun it ↦ phiAt it.2 T μ it.1).sum ≤ μ.children.length - 2 := by
      intro μ hμ
      obtain ⟨hμ_sub, hμ_p3⟩ := (PQTree.mem_pNodes3_iff T μ).mp hμ
      refine sum_le_of_at_most_one_pos (items.map fun it ↦ phiAt it.2 T μ it.1)
        (μ.children.length - 2) (fun x hx ↦ ?_) (fun i j hi hj h1 h2 ↦ ?_)
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
        have harc := harcs it hit
        have harc' := (normalizedArc_iff it.2 it.1 T).mp harc
        rcases ((PQTree.isCanonical_iff it.1).mp harc'.1).2 with hnull | hempty | hUcs
        · exact absurd hnull harc'.2.2.1
        · rw [hempty, phiAt_empty]; exact Nat.zero_le _
        · by_cases h0 : 0 < phiAt it.2 T μ it.1
          · have h1 := phiAt_add_two_le_hitsOf harc hUcs hTcs hμ_sub hμ_p3 it.1 .refl h0
            have h2 : hitsOf it.2 μ it.1 ≤ μ.children.length := List.length_filter_le _ _
            omega
          · omega
      · simp only [List.length_map] at hi hj
        simp only [List.getElem_map] at h1 h2
        obtain ⟨w₁, hw₁, hmap₁⟩ := exists_mapsToPNode3_of_phiAt_pos h1
        obtain ⟨w₂, hw₂, hmap₂⟩ := exists_mapsToPNode3_of_phiAt_pos h2
        exact hdisj i j hi hj μ w₁ w₂ hw₁ hw₂ hmap₁ hmap₂
    have hsum_le : ∀ ls : List (PQTree β),
        (∀ μ ∈ ls, (items.map fun it ↦ phiAt it.2 T μ it.1).sum ≤ μ.children.length - 2) →
        (ls.map fun μ ↦ (items.map fun it ↦ phiAt it.2 T μ it.1).sum).sum ≤
        (ls.map fun μ ↦ μ.children.length - 2).sum := by
      intro ls hl
      induction ls with
      | nil => simp
      | cons μ rest ih =>
        have h1 := hl μ List.mem_cons_self
        have h2 := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons]; omega
    exact hsum_le T.pNodes3 hterm

end Papers.arxiv_2502_16621
