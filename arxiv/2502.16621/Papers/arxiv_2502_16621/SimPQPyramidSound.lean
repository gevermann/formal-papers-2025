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

public import Papers.arxiv_2502_16621.SimPQPyramidLevels

import Mathlib.Tactic.Linarith

/-!
# Soundness of Normalization Pyramid Construction on Yes-Instances

This module proves that on any alternating-path Simultaneous PQ-Ordering yes-instance `S`, the
Bläsius–Rutter normalization pyramid builder `buildPyramidM S` succeeds without encountering any
empty intersection, returning a valid pyramid `pyr` admitting consistent represented orderings
across all pyramid nodes and parent arcs (`buildPyramidM_of_isYes`).

## Main definitions

* `PartialConsistentOrders`: consistent represented orderings across all cells at diagonals
  `r - l ≤ maxD`, respecting all `leftMap` and `rightMap` parent projections.
* `HasConsistentOrders`: consistent represented orderings on a completed `Pyramid`.

## Main results

* `filter_map_pullback`: pulling back a duplicate-free list along an injective `Array ℕ` preserves
  `Precedes` and coincides with filtering.
* `exists_common_suborder_level2`: any consistent triple `(oM, oL, oR)` yields a common suborder
  for any degree-`≥ 3` P-node `μ` of `M` shared by `UL` and `UR`.
* `buildPyramidM_of_isYes`: soundness of `buildPyramidM` on alternating-path yes-instances.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Consistent Pyramid Orderings -/

/-- A consistent assignment of represented linear orders `ord l r idx` to every node in cells at
diagonal `r - l ≤ maxD` of `cells`, respecting all parent maps `leftMap` and `rightMap`. -/
def PartialConsistentOrders (k maxD : ℕ) (cells : Array (List PyramidNode)) : Prop :=
  ∃ ord : (l r idx : ℕ) → List ℕ,
    (∀ l r, l ≤ r → r < k → r - l ≤ maxD →
      ∀ (idx : ℕ) (hi : idx < (cellAt k cells l r).length),
        ((cellAt k cells l r)[idx]'hi).tree.Represents (ord l r idx)) ∧
    (∀ l r, l < r → r < k → r - l ≤ maxD →
      ∀ (idx : ℕ) (hi : idx < (cellAt k cells l r).length),
        let N := (cellAt k cells l r)[idx]'hi
        ∀ x y, x < N.numLeaves → y < N.numLeaves →
          (Precedes (ord l r idx) x y ↔
            Precedes (ord l (r - 1) N.leftParentIdx) (N.leftMap.getD x 0) (N.leftMap.getD y 0)) ∧
          (Precedes (ord l r idx) x y ↔
            Precedes (ord (l + 1) r N.rightParentIdx)
              (N.rightMap.getD x 0) (N.rightMap.getD y 0)))

/-- Characterization of `PartialConsistentOrders`. -/
theorem partialConsistentOrders_iff (k maxD : ℕ) (cells : Array (List PyramidNode)) :
    PartialConsistentOrders k maxD cells ↔
      ∃ ord : (l r idx : ℕ) → List ℕ,
        (∀ l r, l ≤ r → r < k → r - l ≤ maxD →
          ∀ (idx : ℕ) (hi : idx < (cellAt k cells l r).length),
            ((cellAt k cells l r)[idx]'hi).tree.Represents (ord l r idx)) ∧
        (∀ l r, l < r → r < k → r - l ≤ maxD →
          ∀ (idx : ℕ) (hi : idx < (cellAt k cells l r).length),
            let N := (cellAt k cells l r)[idx]'hi
            ∀ x y, x < N.numLeaves → y < N.numLeaves →
              (Precedes (ord l r idx) x y ↔
                Precedes (ord l (r - 1) N.leftParentIdx)
                  (N.leftMap.getD x 0) (N.leftMap.getD y 0)) ∧
              (Precedes (ord l r idx) x y ↔
                Precedes (ord (l + 1) r N.rightParentIdx)
                  (N.rightMap.getD x 0) (N.rightMap.getD y 0))) := Iff.rfl

/-- A completed pyramid `pyr` admits consistent represented orderings on all its nodes respecting
every parent arc. -/
def HasConsistentOrders (pyr : Pyramid) : Prop :=
  PartialConsistentOrders pyr.numSinks (pyr.numSinks - 1) pyr.cells

/-- Characterization of `HasConsistentOrders`. -/
theorem hasConsistentOrders_iff (pyr : Pyramid) :
    HasConsistentOrders pyr ↔
      PartialConsistentOrders pyr.numSinks (pyr.numSinks - 1) pyr.cells := Iff.rfl

/-! ### Pullback Along an Injective Map and `linearOrderToList` Agreement -/

/-- Helper: `Precedes (linearOrderToList σ) x y ↔ σ.lt x y`. -/
theorem precedes_linearOrderToList_iff {α : Type*} [Fintype α] (σ : LinearOrder α) (x y : α) :
    Precedes (linearOrderToList σ) x y ↔ σ.lt x y := by
  have hpw := pairwise_lt_linearOrderToList σ
  constructor
  · intro h
    rw [precedes_iff] at h
    obtain ⟨l₁, l₂, l₃, heq⟩ := h
    rw [heq, List.append_assoc, List.pairwise_append] at hpw
    have h1 := hpw.2.1
    rw [List.cons_append, List.pairwise_cons] at h1
    exact h1.1 y (List.mem_append_right _ List.mem_cons_self)
  · intro hlt
    have hne : x ≠ y := @ne_of_lt _ σ.toPreorder _ _ hlt
    rcases precedes_or_precedes_of_ne (mem_linearOrderToList σ x)
        (mem_linearOrderToList σ y) hne with hxy | hyx
    · exact hxy
    · exfalso
      rw [precedes_iff] at hyx
      obtain ⟨l₁, l₂, l₃, heq⟩ := hyx
      rw [heq, List.append_assoc, List.pairwise_append] at hpw
      have h1 := hpw.2.1
      rw [List.cons_append, List.pairwise_cons] at h1
      exact @lt_asymm _ σ.toPreorder _ _ hlt (h1.1 x (List.mem_append_right _ List.mem_cons_self))

/-- Helper: membership in `fArr.toList` equals being in the image of `fArr.getD · 0` on
`< fArr.size`. -/
private theorem mem_toList_iff_exists_getD (fArr : Array ℕ) (y : ℕ) :
    y ∈ fArr.toList ↔ ∃ i, i < fArr.size ∧ fArr.getD i 0 = y := by
  constructor
  · intro h
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp h
    have hi' : i < fArr.size := by simpa using hi
    refine ⟨i, hi', ?_⟩
    simp only [Array.getD, hi', ↓reduceDIte]
    exact heq
  · rintro ⟨i, hi, heq⟩
    simp only [Array.getD, hi, ↓reduceDIte] at heq
    subst heq
    exact List.mem_iff_getElem.mpr ⟨i, by simpa using hi, rfl⟩

/-- Pulling back a duplicate-free list `o` along an injective array `fArr : Array ℕ` of size `r`
whose image lies in `o` yields a permutation `l₀` of `List.finRange r` whose image equals
`o.filter (decide (· ∈ fArr.toList))` and whose `Precedes` relation matches `o`. -/
theorem filter_map_pullback {o : List ℕ} (hnd : o.Nodup) {r : ℕ} {fArr : Array ℕ}
    (hsz : fArr.size = r) (hmem : ∀ i, i < r → fArr.getD i 0 ∈ o)
    (hinj : ∀ i j, i < r → j < r → fArr.getD i 0 = fArr.getD j 0 → i = j) :
    ∃ l₀ : List (Fin r),
      l₀.Perm (List.finRange r) ∧
      (l₀.map fun x ↦ fArr.getD x.1 0) = o.filter (fun y ↦ decide (y ∈ fArr.toList)) ∧
      ∀ x y : Fin r, Precedes l₀ x y ↔ Precedes o (fArr.getD x.1 0) (fArr.getD y.1 0) := by
  let g : ℕ → Option (Fin r) := fun y ↦
    (List.finRange r).find? fun x ↦ decide (fArr.getD x.1 0 = y)
  have hg_some : ∀ y (x : Fin r), g y = some x → fArr.getD x.1 0 = y := fun y x h ↦ by
    have h1 := List.find?_some h
    exact of_decide_eq_true h1
  have hg_none : ∀ y, g y = Option.none → y ∉ fArr.toList := fun y h hmem' ↦ by
    obtain ⟨i, hi, heq⟩ := (mem_toList_iff_exists_getD fArr y).mp hmem'
    have h1 := List.find?_eq_none.mp h ⟨i, hsz ▸ hi⟩ (List.mem_finRange _)
    exact h1 (decide_eq_true heq)
  have hmap : ∀ os : List ℕ, (os.filterMap g).map (fun x ↦ fArr.getD x.1 0) =
      os.filter (fun y ↦ decide (y ∈ fArr.toList)) := by
    intro os
    induction os with
    | nil => rfl
    | cons y rest ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      cases hg : g y with
      | none =>
        have hnot := hg_none y hg
        simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      | some x =>
        have heq := hg_some y x hg
        have hin : y ∈ fArr.toList :=
          (mem_toList_iff_exists_getD fArr y).mpr ⟨x.1, hsz.symm ▸ x.2, heq⟩
        simp only [hin, decide_true, ↓reduceIte, List.map_cons, heq, ih]
  let l₀ : List (Fin r) := o.filterMap g
  have hl₀_map : (l₀.map fun x ↦ fArr.getD x.1 0) =
      o.filter (fun y ↦ decide (y ∈ fArr.toList)) := hmap o
  have hf_inj : Function.Injective (fun x : Fin r ↦ fArr.getD x.1 0) :=
    fun x y h ↦ Fin.ext (hinj x.1 y.1 x.2 y.2 h)
  have hl₀_nd : l₀.Nodup := by
    have hnd_f : (l₀.map fun x ↦ fArr.getD x.1 0).Nodup := hl₀_map ▸ hnd.filter _
    exact List.Nodup.of_map _ hnd_f
  have hl₀_perm : l₀.Perm (List.finRange r) := by
    refine (List.perm_ext_iff_of_nodup hl₀_nd (List.nodup_finRange r)).mpr fun x ↦ ?_
    simp only [List.mem_finRange, iff_true]
    have h1 : fArr.getD x.1 0 ∈ o.filter (fun y ↦ decide (y ∈ fArr.toList)) := by
      rw [List.mem_filter]
      exact ⟨hmem x.1 x.2, decide_eq_true
        ((mem_toList_iff_exists_getD fArr _).mpr ⟨x.1, hsz.symm ▸ x.2, rfl⟩)⟩
    rw [← hl₀_map, List.mem_map] at h1
    obtain ⟨x', hx', heq⟩ := h1
    exact hf_inj heq ▸ hx'
  refine ⟨l₀, hl₀_perm, hl₀_map, fun x y ↦ ?_⟩
  rw [← precedes_map_iff hf_inj, hl₀_map]
  have hx_mem : decide (fArr.getD x.1 0 ∈ fArr.toList) = true :=
    decide_eq_true ((mem_toList_iff_exists_getD fArr _).mpr ⟨x.1, hsz.symm ▸ x.2, rfl⟩)
  have hy_mem : decide (fArr.getD y.1 0 ∈ fArr.toList) = true :=
    decide_eq_true ((mem_toList_iff_exists_getD fArr _).mpr ⟨y.1, hsz.symm ▸ y.2, rfl⟩)
  exact precedes_filter_iff hnd hx_mem hy_mem

/-! ### Level-`d ≥ 2` Common Suborder Lemma -/

/-- Given consistent represented orders `(oM, oL, oR)` for `(M, UL, UR)` and a shared degree-`≥ 3`
P-node `μ ∈ M.tree.pNodes3` with strictly increasing child indices `midChildIdx` and coupled leaf
maps `leftMap, rightMap`, there exists a common ordering `l₀ : List (Fin kμ)` represented by both
projections of `UL.tree` and `UR.tree` and matching `Precedes` in both `oL` and `oR`. -/
theorem exists_common_suborder_level2 {M UL UR : PyramidNode}
    (hM_v : NodeBasicValid M) (hUL_v : NodeBasicValid UL) (hUR_v : NodeBasicValid UR)
    {oM oL oR : List ℕ}
    (hoM : M.tree.Represents oM) (hoL : UL.tree.Represents oL) (hoR : UR.tree.Represents oR)
    (hagreeL : ∀ x y, x < UL.numLeaves → y < UL.numLeaves →
      (Precedes oL x y ↔ Precedes oM (UL.rightMap.getD x 0) (UL.rightMap.getD y 0)))
    (hagreeR : ∀ x y, x < UR.numLeaves → y < UR.numLeaves →
      (Precedes oR x y ↔ Precedes oM (UR.leftMap.getD x 0) (UR.leftMap.getD y 0)))
    {μ : PQTree ℕ} (hμ : μ ∈ M.tree.pNodes3)
    {kμ : ℕ} {leftMap rightMap midChildIdx : Array ℕ}
    (hszL : leftMap.size = kμ) (hszR : rightMap.size = kμ)
    (hidx : ∀ idx, idx < kμ →
      leftMap.getD idx 0 < UL.numLeaves ∧ rightMap.getD idx 0 < UR.numLeaves ∧
      ∃ hc : midChildIdx.getD idx 0 < μ.children.length,
        UL.rightMap.getD (leftMap.getD idx 0) 0 ∈
          (μ.children[midChildIdx.getD idx 0]'hc).leavesList ∧
        UR.leftMap.getD (rightMap.getD idx 0) 0 ∈
          (μ.children[midChildIdx.getD idx 0]'hc).leavesList)
    (hstr : ∀ a b, a < kμ → b < kμ → a < b → midChildIdx.getD a 0 < midChildIdx.getD b 0) :
    ∃ l₀ : List (Fin kμ),
      (UL.tree.proj (fun y ↦ decide (y ∈ leftMap.toList))).Represents
        (l₀.map fun x ↦ leftMap.getD x.1 0) ∧
      (UR.tree.proj (fun y ↦ decide (y ∈ rightMap.toList))).Represents
        (l₀.map fun x ↦ rightMap.getD x.1 0) ∧
      (∀ x y : Fin kμ, Precedes l₀ x y ↔ Precedes oL (leftMap.getD x.1 0) (leftMap.getD y.1 0)) ∧
      (∀ x y : Fin kμ,
        Precedes l₀ x y ↔ Precedes oR (rightMap.getD x.1 0) (rightMap.getD y.1 0)) := by
  obtain ⟨hM_can, _, _⟩ := (nodeBasicValid_iff M).mp hM_v
  obtain ⟨hL_can, hL_ne, hL_perm⟩ := (nodeBasicValid_iff UL).mp hUL_v
  obtain ⟨hR_can, hR_ne, hR_perm⟩ := (nodeBasicValid_iff UR).mp hUR_v
  obtain ⟨hμ_sub, hμ_p3⟩ := (PQTree.mem_pNodes3_iff M.tree μ).mp hμ
  obtain ⟨cs, rfl, hcs3⟩ := (PQTree.isPNode3_iff μ).mp hμ_p3
  have hM_can' := (PQTree.isCanonical_iff M.tree).mp hM_can
  have hM_cs : M.tree.IsCanonicalSubtree := by
    rcases hM_can'.2 with h | h | h
    · rw [h, PQTree.isSubtreeOf_null] at hμ_sub; cases hμ_sub
    · rw [h, PQTree.isSubtreeOf_empty] at hμ_sub; cases hμ_sub
    · exact h
  have hsub_nd : ∀ {U T : PQTree ℕ}, U.IsSubtreeOf T → T.leavesList.Nodup → U.leavesList.Nodup := by
    intro U T hsub
    induction hsub with
    | refl => exact fun h ↦ h
    | pChild hc _ ih =>
      intro hnd; rw [PQTree.leavesList_pNode] at hnd
      exact ih (nodup_child_leavesList hnd hc)
    | qChild hc _ ih =>
      intro hnd; rw [PQTree.leavesList_qNode] at hnd
      exact ih (nodup_child_leavesList hnd hc)
  have hμ_nd : (cs.flatMap PQTree.leavesList).Nodup := by
    have h1 := hsub_nd hμ_sub hM_can'.1
    rwa [PQTree.leavesList_pNode] at h1
  have hmid_inj : ∀ a b, a < kμ → b < kμ → a ≠ b →
      midChildIdx.getD a 0 ≠ midChildIdx.getD b 0 := fun a b ha hb hne ↦ by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.ne_of_lt (hstr a b ha hb hlt)
    · exact Nat.ne_of_gt (hstr b a hb ha hgt)
  have hinjL : ∀ a b, a < kμ → b < kμ → leftMap.getD a 0 = leftMap.getD b 0 → a = b := by
    intro a b ha hb heq
    by_contra hne
    obtain ⟨_, _, hca, hma, _⟩ := hidx a ha
    obtain ⟨_, _, hcb, hmb, _⟩ := hidx b hb
    simp only [PQTree.children_pNode] at hca hcb hma hmb
    exact disjoint_getElem_leavesList hμ_nd hca hcb (hmid_inj a b ha hb hne) hma (heq ▸ hmb)
  have hinjR : ∀ a b, a < kμ → b < kμ → rightMap.getD a 0 = rightMap.getD b 0 → a = b := by
    intro a b ha hb heq
    by_contra hne
    obtain ⟨_, _, hca, _, hma⟩ := hidx a ha
    obtain ⟨_, _, hcb, _, hmb⟩ := hidx b hb
    simp only [PQTree.children_pNode] at hca hcb hma hmb
    exact disjoint_getElem_leavesList hμ_nd hca hcb (hmid_inj a b ha hb hne) hma (heq ▸ hmb)
  have hoL_perm : oL.Perm (List.range UL.numLeaves) := hoL.perm_leavesList.trans hL_perm
  have hoR_perm : oR.Perm (List.range UR.numLeaves) := hoR.perm_leavesList.trans hR_perm
  have hoL_nd : oL.Nodup := hoL_perm.nodup_iff.mpr List.nodup_range
  have hoR_nd : oR.Nodup := hoR_perm.nodup_iff.mpr List.nodup_range
  obtain ⟨lL, hlL_perm, hlL_map, hlL_prec⟩ := filter_map_pullback hoL_nd hszL
    (fun i hi ↦ hoL_perm.symm.subset (List.mem_range.mpr (hidx i hi).1)) hinjL
  obtain ⟨lR, hlR_perm, hlR_map, hlR_prec⟩ := filter_map_pullback hoR_nd hszR
    (fun i hi ↦ hoR_perm.symm.subset (List.mem_range.mpr (hidx i hi).2.1)) hinjR
  obtain ⟨flip, pIdx, hvM, hoM_eq⟩ := PQTree.exists_realize_of_represents hM_can hoM
  have hlL_eq_lR : lL = lR := by
    refine eq_of_perm_of_precedes_iff (hlL_perm.nodup_iff.mpr (List.nodup_finRange kμ))
      (hlL_perm.trans hlR_perm.symm) fun x _ y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      constructor
      · intro h; exact absurd rfl (h.ne (hlL_perm.nodup_iff.mpr (List.nodup_finRange kμ)))
      · intro h; exact absurd rfl (h.ne (hlR_perm.nodup_iff.mpr (List.nodup_finRange kμ)))
    · obtain ⟨hxL, hxR, hcx, hmxL, hmxR⟩ := hidx x.1 x.2
      obtain ⟨hyL, hyR, hcy, hmyL, hmyR⟩ := hidx y.1 y.2
      simp only [PQTree.children_pNode] at hcx hcy hmxL hmxR hmyL hmyR
      have hne_c : midChildIdx.getD x.1 0 ≠ midChildIdx.getD y.1 0 :=
        hmid_inj x.1 y.1 x.2 y.2 (fun h ↦ hxy (Fin.ext h))
      rw [hlL_prec x y, hlR_prec x y, hagreeL _ _ hxL hyL, hagreeR _ _ hxR hyR, hoM_eq]
      rw [precedes_realize_iff_pNode3 hM_can'.1 hM_cs hμ_sub hcs3 hvM hcx hcy hne_c hmxL hmyL]
      rw [precedes_realize_iff_pNode3 hM_can'.1 hM_cs hμ_sub hcs3 hvM hcx hcy hne_c hmxR hmyR]
  have hL_nn : UL.tree = .empty ∨ UL.tree.IsNonNullSubtree := by
    rcases ((PQTree.isCanonical_iff UL.tree).mp hL_can).2 with h | h | h
    · exact absurd h hL_ne
    · exact Or.inl h
    · exact Or.inr h.isNonNullSubtree
  have hR_nn : UR.tree = .empty ∨ UR.tree.IsNonNullSubtree := by
    rcases ((PQTree.isCanonical_iff UR.tree).mp hR_can).2 with h | h | h
    · exact absurd h hR_ne
    · exact Or.inl h
    · exact Or.inr h.isNonNullSubtree
  refine ⟨lL, ?_, ?_, hlL_prec, fun x y ↦ hlL_eq_lR ▸ hlR_prec x y⟩
  · exact (PQTree.proj_represents_iff _ hL_nn _).mpr ⟨oL, hoL, hlL_map.symm⟩
  · exact (PQTree.proj_represents_iff _ hR_nn _).mpr ⟨oR, hoR, hlL_eq_lR ▸ hlR_map.symm⟩

/-! ### Level-1 Order Compatibility Helper -/

/-- Helper: given a solution `σ` of `S` and a sink/source pair connected by arc `a`, the linear
order list of `σ a.src` maps under `a.leafMap` to the filtered linear order list of `σ a.tgt`. -/
private theorem level1_arc_proj_rep {S : SimPQInstance}
    (σ : (u : Fin S.numNodes) → LinearOrder (Fin (S.leafBound u)))
    (hSat : ∀ u, (S.tree u).Satisfies (σ u))
    (hArc : ∀ a ∈ S.arcs, ∀ x y : Fin (S.leafBound a.src),
      (σ a.src).le x y ↔ (σ a.tgt).le (a.leafMap x) (a.leafMap y))
    {src tgt : Fin S.numNodes} {a : SimPQArc S.numNodes S.leafBound}
    (ha_mem : a ∈ S.arcs) (hsrc : a.src = src) (htgt : a.tgt = tgt)
    {nodeT : PyramidNode} (hT_v : NodeBasicValid nodeT)
    (hT_tree : nodeT.tree = (S.tree tgt).canonicalize.map Fin.val) :
    let r := S.leafBound src
    let fArr : Array ℕ := Array.ofFn (fun x : Fin r ↦ (a.leafMap (hsrc.symm ▸ x)).1)
    let l₀ : List (Fin r) := linearOrderToList (σ src)
    (nodeT.tree.proj (fun y ↦ decide (y ∈ fArr.toList))).Represents
      (l₀.map fun x ↦ fArr.getD x.1 0) ∧
    ∀ x y : Fin r,
      Precedes (l₀.map Fin.val) x.1 y.1 ↔
        Precedes ((linearOrderToList (σ tgt)).map Fin.val)
          (fArr.getD x.1 0) (fArr.getD y.1 0) := by
  intro r fArr l₀
  have hT_ne : S.tree tgt ≠ .null := by
    intro hnull
    have hs := (PQTree.satisfies_iff _ _).mp (hSat tgt)
    rw [hnull] at hs
    exact PQTree.not_represents_null _ hs
  have hrepT_fin : (S.tree tgt).Represents (linearOrderToList (σ tgt)) := by
    have hs := (PQTree.satisfies_iff _ _).mp (hSat tgt)
    have hlv := S.tree_leaves tgt hT_ne
    have hflt : restrictOrderToList (σ tgt) (S.tree tgt).leaves = linearOrderToList (σ tgt) := by
      rw [hlv]
      exact eq_of_pairwise_lt_of_mem_iff (σ tgt)
        (pairwise_lt_restrictOrderToList (σ tgt) Finset.univ)
        (pairwise_lt_linearOrderToList (σ tgt))
        fun x ↦ by simp [mem_restrictOrderToList, mem_linearOrderToList]
    rwa [hflt] at hs
  have hrepT : nodeT.tree.Represents ((linearOrderToList (σ tgt)).map Fin.val) := by
    rw [hT_tree]
    have h1 := (PQTree.canonicalize_represents_iff (S.tree_wf tgt) _).mpr hrepT_fin
    exact (PQTree.map_represents_iff_of_inj Fin.val_injective
      (PQTree.canonicalize_isCanonical (S.tree_wf tgt)).wellFormed _).mpr ⟨_, h1, rfl⟩
  have hsz : fArr.size = r := Array.size_ofFn
  have hget : ∀ x : Fin r, fArr.getD x.1 0 = (a.leafMap (hsrc.symm ▸ x)).1 := fun x ↦ by
    simp [fArr, Array.getD, x.2]
  have hlt_iff : ∀ x y : Fin r, (σ src).lt x y ↔
      (σ tgt).lt (htgt ▸ a.leafMap (hsrc.symm ▸ x)) (htgt ▸ a.leafMap (hsrc.symm ▸ y)) := by
    intro x y
    subst hsrc; subst htgt
    have hle := hArc a ha_mem x y
    have hle' := hArc a ha_mem y x
    constructor
    · intro h
      have h' := ((σ a.src).lt_iff_le_not_ge x y).mp h
      exact ((σ a.tgt).lt_iff_le_not_ge _ _).mpr ⟨hle.mp h'.1, fun hge ↦ h'.2 (hle'.mpr hge)⟩
    · intro h
      have h' := ((σ a.tgt).lt_iff_le_not_ge (a.leafMap x) (a.leafMap y)).mp h
      exact ((σ a.src).lt_iff_le_not_ge _ _).mpr ⟨hle.mpr h'.1, fun hge ↦ h'.2 (hle'.mp hge)⟩
  have hval_eq : ∀ z : Fin (S.leafBound a.tgt), (htgt ▸ z : Fin (S.leafBound tgt)).1 = z.1 := by
    cases htgt; intro z; rfl
  have hprec : ∀ x y : Fin r,
      Precedes (l₀.map Fin.val) x.1 y.1 ↔
        Precedes ((linearOrderToList (σ tgt)).map Fin.val)
          (fArr.getD x.1 0) (fArr.getD y.1 0) := by
    intro x y
    rw [precedes_map_iff Fin.val_injective, precedes_linearOrderToList_iff, hget x, hget y,
      ← hval_eq (a.leafMap (hsrc.symm ▸ x)), ← hval_eq (a.leafMap (hsrc.symm ▸ y)),
      precedes_map_iff Fin.val_injective, precedes_linearOrderToList_iff]
    exact hlt_iff x y
  refine ⟨?_, hprec⟩
  have hcast_inj : ∀ {α : Type} {f : α → ℕ} {u v : α} (h : u = v) {x y : Fin (f v)},
      (h.symm ▸ x : Fin (f u)) = h.symm ▸ y → x = y := by
    intro _ _ u v h; cases h; intro _ _ heq; exact heq
  have hinj : ∀ i j, i < r → j < r → fArr.getD i 0 = fArr.getD j 0 → i = j := by
    intro i j hi hj heq
    rw [hget ⟨i, hi⟩, hget ⟨j, hj⟩] at heq
    exact Fin.mk.inj (hcast_inj (f := S.leafBound) hsrc (a.leafMap_inj (Fin.ext heq)))
  have hoT_nd : ((linearOrderToList (σ tgt)).map Fin.val).Nodup :=
    (nodup_linearOrderToList (σ tgt)).map Fin.val_injective
  have hoT_mem : ∀ i, i < r → fArr.getD i 0 ∈ (linearOrderToList (σ tgt)).map Fin.val := by
    intro i hi
    rw [hget ⟨i, hi⟩, ← hval_eq (a.leafMap (hsrc.symm ▸ ⟨i, hi⟩))]
    exact List.mem_map_of_mem (mem_linearOrderToList (σ tgt) _)
  obtain ⟨l₁, hl₁_perm, hl₁_map, hl₁_prec⟩ := filter_map_pullback hoT_nd hsz hoT_mem hinj
  have hl₀_perm : l₀.Perm (List.finRange r) :=
    (List.perm_ext_iff_of_nodup (nodup_linearOrderToList (σ src)) (List.nodup_finRange r)).mpr
      fun x ↦ by simp [mem_linearOrderToList]
  have hl_eq : l₀ = l₁ := by
    refine eq_of_perm_of_precedes_iff (nodup_linearOrderToList (σ src))
      (hl₀_perm.trans hl₁_perm.symm) fun x _ y _ ↦ ?_
    rw [hl₁_prec x y, ← hprec x y, precedes_map_iff Fin.val_injective]
  have hT_nn : nodeT.tree = .empty ∨ nodeT.tree.IsNonNullSubtree := by
    obtain ⟨hcan, hne, _⟩ := (nodeBasicValid_iff nodeT).mp hT_v
    rcases ((PQTree.isCanonical_iff nodeT.tree).mp hcan).2 with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr h.isNonNullSubtree
  exact (PQTree.proj_represents_iff _ hT_nn _).mpr
    ⟨(linearOrderToList (σ tgt)).map Fin.val, hrepT, hl_eq ▸ hl₁_map.symm⟩

/-! ### Main Pyramid Soundness Theorem (`buildPyramidM_of_isYes`) -/

/-- **Pyramid Soundness on Yes-Instances**: for every alternating-path Simultaneous PQ-Ordering
yes-instance `S`, `buildPyramidM S` returns `some pyr` satisfying both `PyramidValid S pyr` and
`HasConsistentOrders pyr`. -/
theorem buildPyramidM_of_isYes (S : SimPQInstance) (hAlt : S.IsAlternatingPath)
    (hYes : S.IsYes) :
    ∃ pyr, (buildPyramidM S).ret = some pyr ∧ PyramidValid S pyr ∧ HasConsistentOrders pyr := by
  obtain ⟨σ, hSat, hArc⟩ := (S.isYes_iff).mp hYes
  rcases (S.isAlternatingPath_iff).mp hAlt with ⟨hn0, ha0⟩ | ⟨k, hk_pos, hnum, harcs_l, hep⟩
  · refine ⟨{ numSinks := 0, cells := #[] }, ?_,
      (pyramidValid_iff _ _).mpr (Or.inl ⟨hn0, ha0, rfl, rfl⟩), ?_⟩
    · rw [buildPyramidM_eq]
      simp [hn0, ha0]
    · rw [hasConsistentOrders_iff, partialConsistentOrders_iff]
      exact ⟨fun _ _ _ ↦ [], fun _ _ _ hrk ↦ by dsimp only at hrk; omega,
        fun _ _ _ hrk ↦ by dsimp only at hrk; omega⟩
  · have hne0 : S.numNodes ≠ 0 := by omega
    have hnn : ∀ u : Fin S.numNodes, S.tree u ≠ .null := fun u hnull ↦ by
      have hs := (PQTree.satisfies_iff _ _).mp (hSat u)
      rw [hnull] at hs
      exact PQTree.not_represents_null _ hs
    have hall : (checkAllNonNullM S).ret = true := (checkAllNonNullM_spec S).1.mpr hnn
    let k' := (S.numNodes + 1) / 2
    have hk_eq : k' = k := by omega
    have hk_chk : 2 * ((S.numNodes + 1) / 2) - 1 = S.numNodes := by omega
    have harcs_sz : S.arcs.toArray.size = 2 * ((S.numNodes + 1) / 2 - 1) := by
      simp only [List.size_toArray, harcs_l]; omega
    obtain ⟨cells0, hret0, hv0⟩ := (buildLevel0M_spec S k' hk_chk (by omega)
      (by rw [hk_eq]; exact harcs_l) (by rw [hk_eq]; exact hep) hnn).1
    have hsrc_rep : ∀ (l : ℕ) (hl : l + 1 < k'),
        (S.tree ⟨k' + l, by omega⟩).Represents (linearOrderToList (σ ⟨k' + l, by omega⟩)) := by
      intro l hl
      have hs := (PQTree.satisfies_iff _ _).mp (hSat ⟨k' + l, by omega⟩)
      have hlv := S.tree_leaves ⟨k' + l, by omega⟩ (hnn _)
      have hflt : restrictOrderToList (σ ⟨k' + l, by omega⟩)
          (S.tree ⟨k' + l, by omega⟩).leaves = linearOrderToList (σ ⟨k' + l, by omega⟩) := by
        rw [hlv]
        exact eq_of_pairwise_lt_of_mem_iff (σ _)
          (pairwise_lt_restrictOrderToList (σ _) Finset.univ)
          (pairwise_lt_linearOrderToList (σ _))
          fun x ↦ by simp [mem_restrictOrderToList, mem_linearOrderToList]
      rwa [hflt] at hs
    have hsink_rep : ∀ (l : ℕ) (hl : l < k') (node : PyramidNode),
        node.tree = (S.tree ⟨l, by omega⟩).canonicalize.map Fin.val →
        node.tree.Represents ((linearOrderToList (σ ⟨l, by omega⟩)).map Fin.val) := by
      intro l hl node htree
      have hs := (PQTree.satisfies_iff _ _).mp (hSat ⟨l, by omega⟩)
      have hlv := S.tree_leaves ⟨l, by omega⟩ (hnn _)
      have hflt : restrictOrderToList (σ ⟨l, by omega⟩)
          (S.tree ⟨l, by omega⟩).leaves = linearOrderToList (σ ⟨l, by omega⟩) := by
        rw [hlv]
        exact eq_of_pairwise_lt_of_mem_iff (σ _)
          (pairwise_lt_restrictOrderToList (σ _) Finset.univ)
          (pairwise_lt_linearOrderToList (σ _))
          fun x ↦ by simp [mem_restrictOrderToList, mem_linearOrderToList]
      rw [hflt] at hs
      rw [htree]
      exact (PQTree.map_represents_iff_of_inj Fin.val_injective
        (PQTree.canonicalize_isCanonical (S.tree_wf _)).wellFormed _).mpr
        ⟨_, (PQTree.canonicalize_represents_iff (S.tree_wf _) _).mpr hs, rfl⟩
    -- Step 1: `buildLevel1M` cannot return `none`.
    obtain ⟨h1_some, h1_none, _⟩ := buildLevel1M_spec (hk := hk_chk) rfl harcs_sz hv0
    have h1_ne_none : (buildLevel1M S k' hk_chk S.arcs.toArray harcs_sz cells0).ret ≠ Option.none :=
      fun hnone ↦ by
        obtain ⟨l, hl, nodeL, hnL, nodeR, hnR, h1, h2, hs1, hs2, hno⟩ := h1_none hnone
        obtain ⟨nL0, hcL0, _, htL0⟩ := hv0.level0 l (by omega)
        obtain ⟨nR0, hcR0, _, htR0⟩ := hv0.level0 (l + 1) hl
        rw [hcL0, List.mem_singleton] at hnL; subst nodeL
        rw [hcR0, List.mem_singleton] at hnR; subst nodeR
        have hL_v := hv0.basic l l (le_refl l) (by omega) (by omega) nL0 (by simp [hcL0])
        have hR_v := hv0.basic (l + 1) (l + 1) (le_refl _) hl (by omega) nR0 (by simp [hcR0])
        obtain ⟨_, e2, _, e4⟩ := hv0.arcs_endpoints l hl h1 h2
        have hprojL := (level1_arc_proj_rep σ hSat hArc (List.getElem_mem h1) hs1 (Fin.ext e2)
          hL_v htL0).1
        have hprojR := (level1_arc_proj_rep σ hSat hArc (List.getElem_mem h2) hs2 (Fin.ext e4)
          hR_v htR0).1
        exact hno (linearOrderToList (σ ⟨k' + l, by omega⟩))
          ⟨hprojL, hprojR, hsrc_rep l hl⟩
    cases hret1 : (buildLevel1M S k' hk_chk S.arcs.toArray harcs_sz cells0).ret with
    | none => exact absurd hret1 h1_ne_none
    | some cells1 =>
      obtain ⟨hv1, h1_rep⟩ := h1_some cells1 hret1
      -- Consistent orders through diagonal `1`.
      have hord1 : PartialConsistentOrders k' 1 cells1 := by
        rw [partialConsistentOrders_iff]
        let ord1 : (l r idx : ℕ) → List ℕ := fun l r _ ↦
          if h0 : l = r ∧ l < k' then
            (linearOrderToList (σ ⟨l, by omega⟩)).map Fin.val
          else if h1 : r = l + 1 ∧ r < k' then
            (linearOrderToList (σ ⟨k' + l, by omega⟩)).map Fin.val
          else []
        refine ⟨ord1, fun l r hlr hrk hd idx hi ↦ ?_, fun l r hlr hrk hd idx hi ↦ ?_⟩
        · by_cases heq : l = r
          · subst heq
            obtain ⟨n0, hc0, _, ht0⟩ := hv1.level0 l hrk
            change cellAt k' cells1 l l = [n0] at hc0
            have hidx0 : idx = 0 := by rw [hc0] at hi; simp at hi; omega
            subst hidx0
            have hn_eq : (cellAt k' cells1 l l)[0]'hi = n0 := by simp [hc0]
            rw [hn_eq]
            simp only [ord1, hrk, and_self, ↓reduceDIte]
            exact hsink_rep l hrk n0 ht0
          · have hr1 : r = l + 1 := by omega
            subst hr1
            obtain ⟨nL, hcL, _, htL⟩ := hv1.level0 l (by omega)
            obtain ⟨nR, hcR, _, htR⟩ := hv1.level0 (l + 1) hrk
            have hL_v := hv1.basic l l (le_refl l) (by omega) (by omega) nL (by simp [hcL])
            have hR_v := hv1.basic (l + 1) (l + 1) (le_refl _) hrk (by omega) nR (by simp [hcR])
            obtain ⟨N, hcN, hnl, _, _, hszL, hszR, hget, _, _, _⟩ := hv1.level1 l hrk (by omega)
            have hcN' : cellAt k' cells1 l (l + 1) = [N] := hcN
            have hidx0 : idx = 0 := by rw [hcN'] at hi; simp at hi; omega
            subst hidx0
            have hN_eq : (cellAt k' cells1 l (l + 1))[0]'hi = N := by simp [hcN']
            rw [hN_eq]
            have hL1_rep := (level1NodeRep_iff _ _ _ _ _ _ _ _).mp
              (h1_rep l hrk nL (by simp [hcL]) nR (by simp [hcR]) N (by simp [hcN]))
            have h1' : 2 * l < S.arcs.length := by have := hv1.arcs_len; omega
            have h2' : 2 * l + 1 < S.arcs.length := by have := hv1.arcs_len; omega
            obtain ⟨e1, e2, e3, e4⟩ := hv1.arcs_endpoints l hrk h1' h2'
            have hs1 : (S.arcs[2 * l]'h1').src = ⟨k' + l, by omega⟩ := Fin.ext e1
            have hs2 : (S.arcs[2 * l + 1]'h2').src = ⟨k' + l, by omega⟩ := Fin.ext e3
            have hprojL := (level1_arc_proj_rep σ hSat hArc (List.getElem_mem h1') hs1
              (Fin.ext e2) hL_v htL).1
            have hprojR := (level1_arc_proj_rep σ hSat hArc (List.getElem_mem h2') hs2
              (Fin.ext e4) hR_v htR).1
            have hlm_eq : N.leftMap.toList =
                (Array.ofFn fun x : Fin (S.leafBound ⟨k' + l, by omega⟩) ↦
                  ((S.arcs[2 * l]'h1').leafMap (hs1.symm ▸ x)).1).toList := by
              have hszN' : N.leftMap.size = S.leafBound ⟨k' + l, by omega⟩ := by rw [hszL, hnl]
              refine List.ext_getElem (by simp [hszN']) fun i hi₁ hi₂ ↦ ?_
              have hi' : i < S.leafBound ⟨k' + l, by omega⟩ := by simpa [hszN'] using hi₁
              have hg := (hget ⟨i, hi'⟩ h1' h2' hs1 hs2).1
              simp only [Array.getD, hszN', hi', ↓reduceDIte] at hg
              simpa [hi'] using hg
            have hrm_eq : N.rightMap.toList =
                (Array.ofFn fun x : Fin (S.leafBound ⟨k' + l, by omega⟩) ↦
                  ((S.arcs[2 * l + 1]'h2').leafMap (hs2.symm ▸ x)).1).toList := by
              have hszN' : N.rightMap.size = S.leafBound ⟨k' + l, by omega⟩ := by rw [hszR, hnl]
              refine List.ext_getElem (by simp [hszN']) fun i hi₁ hi₂ ↦ ?_
              have hi' : i < S.leafBound ⟨k' + l, by omega⟩ := by simpa [hszN'] using hi₁
              have hg := (hget ⟨i, hi'⟩ h1' h2' hs1 hs2).2
              simp only [Array.getD, hszN', hi', ↓reduceDIte] at hg
              simpa [hi'] using hg
            have hne_l : ¬ (l = l + 1 ∧ l < k') := by omega
            simp only [ord1, hne_l, ↓reduceDIte, hrk, and_self]
            refine (hL1_rep (linearOrderToList (σ ⟨k' + l, by omega⟩))).mpr ⟨?_, ?_, hsrc_rep l hrk⟩
            · rw [hlm_eq]
              have hcongr : (linearOrderToList (σ ⟨k' + l, by omega⟩)).map
                  (fun x ↦ N.leftMap.getD x.1 0) =
                  (linearOrderToList (σ ⟨k' + l, by omega⟩)).map
                    (fun x ↦ (Array.ofFn fun y : Fin (S.leafBound ⟨k' + l, by omega⟩) ↦
                      ((S.arcs[2 * l]'h1').leafMap (hs1.symm ▸ y)).1).getD x.1 0) :=
                List.map_congr_left fun x _ ↦ by
                  rw [(hget x h1' h2' hs1 hs2).1]; simp [Array.getD, x.2]
              rwa [hcongr]
            · rw [hrm_eq]
              have hcongr : (linearOrderToList (σ ⟨k' + l, by omega⟩)).map
                  (fun x ↦ N.rightMap.getD x.1 0) =
                  (linearOrderToList (σ ⟨k' + l, by omega⟩)).map
                    (fun x ↦ (Array.ofFn fun y : Fin (S.leafBound ⟨k' + l, by omega⟩) ↦
                      ((S.arcs[2 * l + 1]'h2').leafMap (hs2.symm ▸ y)).1).getD x.1 0) :=
                List.map_congr_left fun x _ ↦ by
                  rw [(hget x h1' h2' hs1 hs2).2]; simp [Array.getD, x.2]
              rwa [hcongr]
        · have hr1 : r = l + 1 := by omega
          subst hr1
          dsimp only
          intro x y hx hy
          obtain ⟨N, hcN, hnl, _, _, _, _, hget, _, _, _⟩ := hv1.level1 l hrk (by omega)
          change cellAt k' cells1 l (l + 1) = [N] at hcN
          have hidx0 : idx = 0 := by rw [hcN] at hi; simp at hi; omega
          subst hidx0
          have hN_eq : (cellAt k' cells1 l (l + 1))[0]'hi = N := by simp [hcN]
          rw [hN_eq] at hx hy ⊢
          have hx' : x < S.leafBound ⟨k' + l, by omega⟩ := hnl ▸ hx
          have hy' : y < S.leafBound ⟨k' + l, by omega⟩ := hnl ▸ hy
          obtain ⟨nL, hcL, _, htL⟩ := hv1.level0 l (by omega)
          obtain ⟨nR, hcR, _, htR⟩ := hv1.level0 (l + 1) hrk
          have hL_v := hv1.basic l l (le_refl l) (by omega) (by omega) nL (by simp [hcL])
          have hR_v := hv1.basic (l + 1) (l + 1) (le_refl _) hrk (by omega) nR (by simp [hcR])
          have h1' : 2 * l < S.arcs.length := by have := hv1.arcs_len; omega
          have h2' : 2 * l + 1 < S.arcs.length := by have := hv1.arcs_len; omega
          obtain ⟨e1, e2, e3, e4⟩ := hv1.arcs_endpoints l hrk h1' h2'
          have hs1 : (S.arcs[2 * l]'h1').src = ⟨k' + l, by omega⟩ := Fin.ext e1
          have hs2 : (S.arcs[2 * l + 1]'h2').src = ⟨k' + l, by omega⟩ := Fin.ext e3
          have hprecL := (level1_arc_proj_rep σ hSat hArc (List.getElem_mem h1') hs1
            (Fin.ext e2) hL_v htL).2 ⟨x, hx'⟩ ⟨y, hy'⟩
          have hprecR := (level1_arc_proj_rep σ hSat hArc (List.getElem_mem h2') hs2
            (Fin.ext e4) hR_v htR).2 ⟨x, hx'⟩ ⟨y, hy'⟩
          have hne_l : ¬ (l = l + 1 ∧ l < k') := by omega
          have hsub1 : l + 1 - 1 = l := by omega
          have hord1_mid : ord1 l (l + 1) 0 =
              (linearOrderToList (σ ⟨k' + l, by omega⟩)).map Fin.val := by
            dsimp only [ord1]
            rw [dite_eq_right hne_l, dite_eq_left ⟨rfl, hrk⟩]
          have hord1_L : ord1 l (l + 1 - 1) N.leftParentIdx =
              (linearOrderToList (σ ⟨l, by omega⟩)).map Fin.val := by
            rw [hsub1]; dsimp only [ord1]
            rw [dite_eq_left ⟨rfl, show l < k' by omega⟩]
          have hord1_R : ord1 (l + 1) (l + 1) N.rightParentIdx =
              (linearOrderToList (σ ⟨l + 1, by omega⟩)).map Fin.val := by
            dsimp only [ord1]; rw [dite_eq_left ⟨rfl, hrk⟩]
          rw [hord1_mid, hord1_L, hord1_R, (hget ⟨x, hx'⟩ h1' h2' hs1 hs2).1,
            (hget ⟨y, hy'⟩ h1' h2' hs1 hs2).1, (hget ⟨x, hx'⟩ h1' h2' hs1 hs2).2,
            (hget ⟨y, hy'⟩ h1' h2' hs1 hs2).2]
          simp only [Array.getD, Array.size_ofFn, hx', hy', ↓reduceDIte] at hprecL hprecR
          simpa using And.intro hprecL hprecR
      -- Step 2: `buildLevelsGe2M` succeeds preserving validity and consistent orders.
      let Inv : ℕ → Array (List PyramidNode) → Prop := fun d cur ↦
        PyramidPartialValid S k' hk_chk (d - 1) cur ∧ PartialConsistentOrders k' (d - 1) cur
      have hInv2 : Inv 2 cells1 := ⟨hv1, hord1⟩
      have hge2_step : ∀ d cur, 2 ≤ d → d < 2 + (k' - 2) → Inv d cur →
          ∃ cur', (buildLevelGe2M k' d cur).ret = some cur' ∧ Inv (d + 1) cur' := by
        intro d cur hd2 hdk' ⟨hv, hord⟩
        have hdk : d < k' := by omega
        obtain ⟨hgs_some, hgs_none, _⟩ := buildLevelGe2M_spec hd2 hdk hv
        obtain ⟨ord, hrep, hagree⟩ := (partialConsistentOrders_iff _ _ _).mp hord
        have hne_none : (buildLevelGe2M k' d cur).ret ≠ Option.none := fun hnone ↦ by
          obtain ⟨l, hld, hw⟩ := hgs_none hnone
          obtain ⟨midIdx, hm, μ, hμ, lIdx, hlp, rIdx, hrp, kμ, leftMap, rightMap, midChildIdx,
            hpL, hpR, _, hszL, hszR, _, hidx, hstr, hno⟩ :=
            (cellConflictWitness_iff _ _ _).mp hw
          have hM_v := hv.basic (l + 1) (l + d - 1) (by omega) (by omega) (by omega) _
            (List.getElem_mem hm)
          have hL_v := hv.basic l (l + d - 1) (by omega) (by omega) (by omega) _
            (List.getElem_mem hlp)
          have hR_v := hv.basic (l + 1) (l + d) (by omega) hld (by omega) _
            (List.getElem_mem hrp)
          have hoM := hrep (l + 1) (l + d - 1) (by omega) (by omega) (by omega) midIdx hm
          have hoL := hrep l (l + d - 1) (by omega) (by omega) (by omega) lIdx hlp
          have hoR := hrep (l + 1) (l + d) (by omega) hld (by omega) rIdx hrp
          have hagL : ∀ x y, x < ((cellAt k' cur l (l + d - 1))[lIdx]'hlp).numLeaves →
              y < ((cellAt k' cur l (l + d - 1))[lIdx]'hlp).numLeaves →
              (Precedes (ord l (l + d - 1) lIdx) x y ↔
                Precedes (ord (l + 1) (l + d - 1) midIdx)
                  (((cellAt k' cur l (l + d - 1))[lIdx]'hlp).rightMap.getD x 0)
                  (((cellAt k' cur l (l + d - 1))[lIdx]'hlp).rightMap.getD y 0)) :=
            fun x y hx hy ↦ by
              have h1 := (hagree l (l + d - 1) (by omega) (by omega) (by omega)
                lIdx hlp x y hx hy).2
              rwa [hpL] at h1
          have hagR : ∀ x y, x < ((cellAt k' cur (l + 1) (l + d))[rIdx]'hrp).numLeaves →
              y < ((cellAt k' cur (l + 1) (l + d))[rIdx]'hrp).numLeaves →
              (Precedes (ord (l + 1) (l + d) rIdx) x y ↔
                Precedes (ord (l + 1) (l + d - 1) midIdx)
                  (((cellAt k' cur (l + 1) (l + d))[rIdx]'hrp).leftMap.getD x 0)
                  (((cellAt k' cur (l + 1) (l + d))[rIdx]'hrp).leftMap.getD y 0)) :=
            fun x y hx hy ↦ by
              have h1 := (hagree (l + 1) (l + d) (by omega) hld (by omega) rIdx hrp x y hx hy).1
              rwa [hpR] at h1
          obtain ⟨l₀, hp1, hp2, _⟩ := exists_common_suborder_level2 hM_v hL_v hR_v hoM hoL hoR
            hagL hagR hμ hszL hszR hidx hstr
          exact hno l₀ ⟨hp1, hp2⟩
        cases hret_d : (buildLevelGe2M k' d cur).ret with
        | none => exact absurd hret_d hne_none
        | some cur' =>
          obtain ⟨hv', hpres, hspec2⟩ := hgs_some cur' hret_d
          refine ⟨cur', rfl, hv', ?_⟩
          have hex_w : ∀ (l : ℕ) (hld : l + d < k') (idx : ℕ)
              (hi : idx < (cellAt k' cur' l (l + d)).length),
              let W := (cellAt k' cur' l (l + d))[idx]'hi
              ∃ l₀ : List (Fin W.numLeaves),
                W.tree.Represents (l₀.map Fin.val) ∧
                ∀ x y : Fin W.numLeaves,
                  (Precedes (l₀.map Fin.val) x.1 y.1 ↔
                    Precedes (ord l (l + d - 1) W.leftParentIdx)
                      (W.leftMap.getD x.1 0) (W.leftMap.getD y.1 0)) ∧
                  (Precedes (l₀.map Fin.val) x.1 y.1 ↔
                    Precedes (ord (l + 1) (l + d) W.rightParentIdx)
                      (W.rightMap.getD x.1 0) (W.rightMap.getD y.1 0)) := by
            intro l hld idx hi W
            obtain ⟨_, _, hm, hlp, hrp, hμ, hpL, hpR, hszL, hszR, _, _, _, hidx, hstr, hWrep⟩ :=
              (level2NodeSpec_iff _ _ _ _).mp (hspec2 l hld W (List.getElem_mem hi))
            have hM_v := hv.basic (l + 1) (l + d - 1) (by omega) (by omega) (by omega) _
              (List.getElem_mem hm)
            have hL_v := hv.basic l (l + d - 1) (by omega) (by omega) (by omega) _
              (List.getElem_mem hlp)
            have hR_v := hv.basic (l + 1) (l + d) (by omega) hld (by omega) _
              (List.getElem_mem hrp)
            have hoM := hrep (l + 1) (l + d - 1) (by omega) (by omega) (by omega) W.originMidIdx hm
            have hoL := hrep l (l + d - 1) (by omega) (by omega) (by omega) W.leftParentIdx hlp
            have hoR := hrep (l + 1) (l + d) (by omega) hld (by omega) W.rightParentIdx hrp
            have hagL : ∀ x y, x < ((cellAt k' cur l (l + d - 1))[W.leftParentIdx]'hlp).numLeaves →
                y < ((cellAt k' cur l (l + d - 1))[W.leftParentIdx]'hlp).numLeaves →
                (Precedes (ord l (l + d - 1) W.leftParentIdx) x y ↔
                  Precedes (ord (l + 1) (l + d - 1) W.originMidIdx)
                    (((cellAt k' cur l (l + d - 1))[W.leftParentIdx]'hlp).rightMap.getD x 0)
                    (((cellAt k' cur l (l + d - 1))[W.leftParentIdx]'hlp).rightMap.getD y 0)) :=
              fun x y hx hy ↦ by
                have h1 := (hagree l (l + d - 1) (by omega) (by omega) (by omega)
                  W.leftParentIdx hlp x y hx hy).2
                rwa [hpL] at h1
            have hagR : ∀ x y,
                x < ((cellAt k' cur (l + 1) (l + d))[W.rightParentIdx]'hrp).numLeaves →
                y < ((cellAt k' cur (l + 1) (l + d))[W.rightParentIdx]'hrp).numLeaves →
                (Precedes (ord (l + 1) (l + d) W.rightParentIdx) x y ↔
                  Precedes (ord (l + 1) (l + d - 1) W.originMidIdx)
                    (((cellAt k' cur (l + 1) (l + d))[W.rightParentIdx]'hrp).leftMap.getD x 0)
                    (((cellAt k' cur (l + 1) (l + d))[W.rightParentIdx]'hrp).leftMap.getD y 0)) :=
              fun x y hx hy ↦ by
                have h1 := (hagree (l + 1) (l + d) (by omega) hld (by omega)
                  W.rightParentIdx hrp x y hx hy).1
                rwa [hpR] at h1
            obtain ⟨l₀, hp1, hp2, hprL, hprR⟩ := exists_common_suborder_level2 hM_v hL_v hR_v
              hoM hoL hoR hagL hagR hμ hszL hszR hidx hstr
            refine ⟨l₀, (hWrep _).mpr ⟨l₀, rfl, hp1, hp2⟩, fun x y ↦ ?_⟩
            rw [precedes_map_iff Fin.val_injective]
            exact ⟨hprL x y, hprR x y⟩
          classical
          let ord' : (l r idx : ℕ) → List ℕ := fun l r idx ↦
            if h : r = l + d ∧ r < k' ∧ idx < (cellAt k' cur' l r).length then
              (hex_w l (by omega) idx (by rw [← h.1]; exact h.2.2)).choose.map Fin.val
            else ord l r idx
          rw [partialConsistentOrders_iff]
          refine ⟨ord', fun l r hlr hrk hd' idx hi ↦ ?_, fun l r hlr hrk hd' idx hi ↦ ?_⟩
          · by_cases hlt : r - l < d
            · have hne : ¬ (r = l + d ∧ r < k' ∧ idx < (cellAt k' cur' l r).length) := by omega
              have hc := hpres l r hlr hrk hlt
              simp only [ord', hne, ↓reduceDIte]
              simpa only [hc] using hrep l r hlr hrk (by omega) idx (hc ▸ hi)
            · have heq : r = l + d := by omega
              subst heq
              have hh : l + d = l + d ∧ l + d < k' ∧
                  idx < (cellAt k' cur' l (l + d)).length := ⟨rfl, hrk, hi⟩
              dsimp only [ord']
              rw [dite_eq_left hh]
              exact (hex_w l hrk idx hi).choose_spec.1
          · dsimp only
            intro x y hx hy
            by_cases hlt : r - l < d
            · have hne0 : ¬ (r = l + d ∧ r < k' ∧ idx < (cellAt k' cur' l r).length) := by omega
              have hneL : ¬ (r - 1 = l + d ∧ r - 1 < k' ∧
                  ((cellAt k' cur' l r)[idx]'hi).leftParentIdx <
                    (cellAt k' cur' l (r - 1)).length) := by omega
              have hneR : ¬ (r = (l + 1) + d ∧ r < k' ∧
                  ((cellAt k' cur' l r)[idx]'hi).rightParentIdx <
                    (cellAt k' cur' (l + 1) r).length) := by omega
              have hc := hpres l r (by omega) hrk hlt
              dsimp only [ord']
              rw [dite_eq_right hne0, dite_eq_right hneL, dite_eq_right hneR]
              simpa only [hc] using hagree l r hlr hrk (by omega) idx (hc ▸ hi) x y
                (by simpa only [hc] using hx) (by simpa only [hc] using hy)
            · have heq : r = l + d := by omega
              subst heq
              have hh : l + d = l + d ∧ l + d < k' ∧
                  idx < (cellAt k' cur' l (l + d)).length := ⟨rfl, hrk, hi⟩
              have hneL : ¬ (l + d - 1 = l + d ∧ l + d - 1 < k' ∧
                  ((cellAt k' cur' l (l + d))[idx]'hi).leftParentIdx <
                    (cellAt k' cur' l (l + d - 1)).length) := by omega
              have hneR : ¬ (l + d = (l + 1) + d ∧ l + d < k' ∧
                  ((cellAt k' cur' l (l + d))[idx]'hi).rightParentIdx <
                    (cellAt k' cur' (l + 1) (l + d)).length) := by omega
              dsimp only [ord']
              rw [dite_eq_left hh, dite_eq_right hneL, dite_eq_right hneR]
              exact (hex_w l hrk idx hi).choose_spec.2 ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨cells2, hret2, hInv_end⟩ := scanRangeOptM_some_of_step_some
        (fun d cur ↦ buildLevelGe2M k' d cur) Inv 2 (k' - 2) cells1 hInv2 hge2_step
      have hret2' : (buildLevelsGe2M k' cells1).ret = some cells2 := by
        rw [buildLevelsGe2M_eq]; exact hret2
      have hpyr_ret :
          (buildPyramidM S).ret = some ({ numSinks := k', cells := cells2 } : Pyramid) := by
        rw [buildPyramidM_eq]
        simp only [hne0, ↓reduceIte, hk_chk, ↓reduceDIte, harcs_sz, hall, Bool.not_true,
          Bool.false_eq_true, Cslib.Algorithms.Lean.TimeM.ret_bind]
        change (match (buildLevel0M S k' (by omega) (Array.replicate (k' * k') [])).ret with
          | Option.none => pure Option.none
          | some c0 => do
              let c1 ← buildLevel1M S k' hk_chk S.arcs.toArray harcs_sz c0
              match c1 with
              | Option.none => pure Option.none
              | some c1' => do
                  let c2 ← buildLevelsGe2M k' c1'
                  match c2 with
                  | Option.none => pure Option.none
                  | some c2' => pure (some ({ numSinks := k', cells := c2' } : Pyramid))).ret = _
        rw [hret0]
        simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
        rw [hret1]
        simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
        rw [hret2']
        rfl
      refine ⟨{ numSinks := k', cells := cells2 }, hpyr_ret,
        buildPyramidM_valid S hAlt _ hpyr_ret, ?_⟩
      rw [hasConsistentOrders_iff]
      dsimp only
      by_cases hk2 : 2 ≤ k'
      · have heq : 2 + (k' - 2) - 1 = k' - 1 := by omega
        exact heq ▸ hInv_end.2
      · have hk1 : k' = 1 := by omega
        have h0 : k' - 1 = 0 := by omega
        have h1 : 2 + (k' - 2) - 1 = 1 := by omega
        obtain ⟨ord, hrep, hagree⟩ := (partialConsistentOrders_iff _ _ _).mp (h1 ▸ hInv_end.2)
        rw [h0, partialConsistentOrders_iff]
        exact ⟨ord, fun l r hlr hrk hd ↦ hrep l r hlr hrk (by omega),
          fun l r hlr hrk hd ↦ by omega⟩

end Papers.arxiv_2502_16621
