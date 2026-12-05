module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "A Combinatorial Proof of Universal Optimality for Computing a Planar Convex
   Hull", arXiv:2505.01194, https://arxiv.org/abs/2505.01194. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2505_01194.QuadrangleTree
public import Papers.arxiv_2505_01194.OrderedDowndraft

import Mathlib.Data.Fintype.BigOperators

/-!
# Quadrangle-Tree Downdraft Split and McQueen Recursion (`arXiv:2505.01194`, Section 4)

Formalization of the repaired downdraft split inequality (`lem:downdraft_split`,
`main.tex:575-597`), nonemptiness of ordered downdrafts for valid quadrangle trees, the repaired
McQueen recursion lemma (`lem:mcqueen_recursion`, `main.tex:606-630`), and the product
factorization of ordered downdrafts for upper and lower quadrangle trees on general point sets.

## Main results

* `Papers.arxiv_2505_01194.hullVertices_union_split`: upper-hull vertex decomposition across a
  bridge split.
* `Papers.arxiv_2505_01194.card_orderedDowndraft_split`: repaired Lemma `lem:downdraft_split`
  with factor $(2 |S|)^{|S \setminus (S_1 \cup S_2)|}$.
* `Papers.arxiv_2505_01194.card_orderedDowndraft_pos_of_valid`: every valid quadrangle tree
  admits at least one ordered downdraft.
* `Papers.arxiv_2505_01194.mcqueen_recursion_bound_sharp`,
  `Papers.arxiv_2505_01194.mcqueen_recursion_bound`: repaired Lemma `lem:mcqueen_recursion` with
  constant $3c$ under balanced splits $n_1, n_2 \le \lceil n/2 \rceil$.
* `Papers.arxiv_2505_01194.card_orderedDowndraft_doubleQuadLt`: product factorization of
  $|\mathrm{OD}(P, \mathcal{Q}^+, \mathcal{Q}^-)|$ across the upper and lower halves.
-/

public section

namespace Papers.arxiv_2505_01194

/-- Helper: hull vertices of `S` contained in `S₁` equal `hullVertices S₁`, and similarly for `S₂`,
for any valid bridge split. -/
theorem hullVertices_union_split {S : Finset Point2D} {p q r s : Point2D}
    (hS : IsRootedUpperSet S p q) (he : IsUpperHullEdge S r s) :
    hullVertices S = hullVertices (upperLeftSub S p r) ∪ hullVertices (upperRightSub S s q) := by
  classical
  have hS1 := isRootedUpperSet_upperLeftSub hS he
  have hS2 := isRootedUpperSet_upperRightSub hS he
  have hcut1 : IsGlobalCut S (upperLeftSub S p r) hS.nonempty p r := by
    have hroot : IsGlobalCut S S hS.nonempty p q :=
      { subset := Finset.Subset.refl S
        rooted := hS
        cut_eq := fun _ z hzS ↦ ⟨fun _ ↦ hS.above_base z hzS, fun _ ↦ hzS⟩
        left_bound := Or.inl hS.left_eq_leftmost
        right_bound := Or.inl hS.right_eq_rightmost }
    exact hroot.leftChild hS.generalPos he
  have hcut2 : IsGlobalCut S (upperRightSub S s q) hS.nonempty s q := by
    have hroot : IsGlobalCut S S hS.nonempty p q :=
      { subset := Finset.Subset.refl S
        rooted := hS
        cut_eq := fun _ z hzS ↦ ⟨fun _ ↦ hS.above_base z hzS, fun _ ↦ hzS⟩
        left_bound := Or.inl hS.left_eq_leftmost
        right_bound := Or.inl hS.right_eq_rightmost }
    exact hroot.rightChild hS.generalPos he
  -- First show any x ∈ S₁ is in hullVertices S₁ ↔ x ∈ hullVertices S (and similarly for S₂).
  have hsub_ch' : ∀ T : Finset Point2D, ∀ u v : Point2D,
      IsGlobalCut S T hS.nonempty u v →
      u ∈ hullVertices S → v ∈ hullVertices S →
      ∀ x ∈ T, x ∈ hullVertices T ↔ x ∈ hullVertices S := by
    intro T u v hcut huH hvH x hxT
    constructor
    · intro hxH
      by_cases hxu : x = u
      · exact hxu ▸ huH
      by_cases hxv : x = v
      · exact hxv ▸ hvH
      have hux : lexLt u x := lexLt_iff_lexLe_and_ne.mpr ⟨hcut.rooted.le_mem x hxT, Ne.symm hxu⟩
      have hxv_lt : lexLt x v := lexLt_iff_lexLe_and_ne.mpr ⟨hcut.rooted.mem_le x hxT, hxv⟩
      let L := T.filter (fun w ↦ lexLe w x)
      let R := T.filter (fun w ↦ lexLt x w)
      have hsplit : IsLexSplit T L R :=
        { left_nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxT, lexLe_refl x⟩⟩
          right_nonempty := ⟨v, Finset.mem_filter.mpr ⟨hcut.rooted.right_mem, hxv_lt⟩⟩
          union_eq := by
            ext w; simp only [L, R, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
            · intro hw
              rcases lexLe_total w x with hle | hle
              · exact Or.inl ⟨hw, hle⟩
              · by_cases hwx : w = x
                · exact Or.inl ⟨hw, hwx ▸ lexLe_refl x⟩
                · exact Or.inr ⟨hw, lexLt_iff_lexLe_and_ne.mpr ⟨hle, Ne.symm hwx⟩⟩
          all_lt := fun a ha b hb ↦
            lexLt_iff_lexLe_and_ne.mpr ⟨lexLe_trans (Finset.mem_filter.mp ha).2
              (lexLt_iff_lexLe_and_ne.mp (Finset.mem_filter.mp hb).2).1, fun hab ↦
                lexLe_iff_not_lexLt.mp (hab ▸ (Finset.mem_filter.mp ha).2)
                  (Finset.mem_filter.mp hb).2⟩ }
      obtain ⟨⟨a', b'⟩, hb, _⟩ := existsUnique_upperBridge hcut.rooted hsplit
      rcases isUpperBridge_iff.mp hb with ⟨ha'L, hb'R, hab'⟩
      by_cases hxa : x = a'
      · subst hxa
        exact (hcut.upperHullEdge_global hS.generalPos hab').mem_hullVertices_left
      · -- Then x ∈ upperDiscarded T u a' b' v, so x has a witness in T, contradicting hxH!
        have hx_not_L : x ∉ upperLeftSub T u a' := by
          intro hx1
          have hle := upperLeftSub_le hcut.rooted hab' hx1
          have ha'le := (Finset.mem_filter.mp ha'L).2
          exact hxa (lexLe_antisymm hle ha'le)
        have hx_not_R : x ∉ upperRightSub T b' v := by
          intro hx2
          have hge := upperRightSub_ge hcut.rooted hab' hx2
          have hb'gt := (Finset.mem_filter.mp hb'R).2
          exact lexLe_iff_not_lexLt.mp hge hb'gt
        have hx_disc : x ∈ upperDiscarded T u a' b' v :=
          mem_upperDiscarded_iff.mpr ⟨hxT, hx_not_L, hx_not_R⟩
        rcases mem_interior_quadrangle_witness hcut.rooted hab' hx_disc with ⟨_, hw⟩ | ⟨_, hw⟩
        · exact absurd (mem_hullVertices_iff.mp hxH).2
            ((notMem_frontier_iff_exists_witness hcut.rooted.generalPos hxT).mpr ⟨_, _, _, hw⟩)
        · exact absurd (mem_hullVertices_iff.mp hxH).2
            ((notMem_frontier_iff_exists_witness hcut.rooted.generalPos hxT).mpr ⟨_, _, _, hw⟩)
    · intro hxH
      rw [mem_hullVertices_iff] at hxH ⊢
      refine ⟨hxT, subset_closure (subset_convexHull ℝ _ hxT), fun hint ↦ ?_⟩
      exact hxH.2.2 (interior_mono (convexHull_mono (Finset.coe_subset.mpr hcut.subset)) hint)
  have hpH : p ∈ hullVertices S := hS.left_eq_leftmost ▸ leftmost_mem_hullVertices hS.nonempty
  have hqH : q ∈ hullVertices S := hS.right_eq_rightmost ▸ rightmost_mem_hullVertices hS.nonempty
  have hrH : r ∈ hullVertices S := he.mem_hullVertices_left
  have hsH : s ∈ hullVertices S := he.mem_hullVertices_right
  ext x
  simp only [Finset.mem_union]
  constructor
  · intro hxH
    have hxS := hullVertices_subset S hxH
    by_cases hx1 : x ∈ upperLeftSub S p r
    · exact Or.inl ((hsub_ch' _ p r hcut1 hpH hrH x hx1).mpr hxH)
    · by_cases hx2 : x ∈ upperRightSub S s q
      · exact Or.inr ((hsub_ch' _ s q hcut2 hsH hqH x hx2).mpr hxH)
      · have hx_disc : x ∈ upperDiscarded S p r s q :=
          mem_upperDiscarded_iff.mpr ⟨hxS, hx1, hx2⟩
        rcases mem_interior_quadrangle_witness hS he hx_disc with ⟨_, hw⟩ | ⟨_, hw⟩
        · exact absurd (mem_hullVertices_iff.mp hxH).2
            ((notMem_frontier_iff_exists_witness hS.generalPos hxS).mpr ⟨_, _, _, hw⟩)
        · exact absurd (mem_hullVertices_iff.mp hxH).2
            ((notMem_frontier_iff_exists_witness hS.generalPos hxS).mpr ⟨_, _, _, hw⟩)
  · rintro (hx1 | hx2)
    · exact (hsub_ch' _ p r hcut1 hpH hrH x (hullVertices_subset _ hx1)).mp hx1
    · exact (hsub_ch' _ s q hcut2 hsH hqH x (hullVertices_subset _ hx2)).mp hx2

/-- **Repaired Lemma `lem:downdraft_split` (`main.tex:575-597`)**:
For any node `Q = .node p q r s L R` of a valid quadrangle tree on `(S, p, q)`,
\[
  |\mathrm{OD}(S, \mathcal{Q})| \le (2 |S|)^{|S \setminus (S_1 \cup S_2)|}
    \cdot |\mathrm{OD}(S_1, \mathcal{Q}_1)| \cdot |\mathrm{OD}(S_2, \mathcal{Q}_2)|.
\] -/
theorem card_orderedDowndraft_split {S : Finset Point2D} {p q r s : Point2D} {L R : QuadTree}
    (hS : IsRootedUpperSet S p q) (he : IsUpperHullEdge S r s)
    (hL : IsValidQuadTree (upperLeftSub S p r) p r L)
    (hR : IsValidQuadTree (upperRightSub S s q) s q R) :
    Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt (.node p q r s L R))) ≤
      (2 * S.card) ^ (upperDiscarded S p r s q).card *
        Fintype.card (OrderedDowndraft (upperLeftSub S p r)
          (hullVertices (upperLeftSub S p r)) (quadLt L)) *
        Fintype.card (OrderedDowndraft (upperRightSub S s q)
          (hullVertices (upperRightSub S s q)) (quadLt R)) := by
  classical
  let S₁ := upperLeftSub S p r
  let S₂ := upperRightSub S s q
  let U := S₁ ∪ S₂
  let Q := QuadTree.node p q r s L R
  have hS1 := isRootedUpperSet_upperLeftSub hS he
  have hS2 := isRootedUpperSet_upperRightSub hS he
  have hUS : U ⊆ S := Finset.union_subset (upperLeftSub_subset hS.left_mem)
    (upperRightSub_subset hS.right_mem)
  have hdisc : S \ U = upperDiscarded S p r s q := by
    ext x
    simp only [U, S₁, S₂, mem_upperDiscarded_iff, Finset.mem_sdiff, Finset.mem_union, not_or]
  have hhull_eq := hullVertices_union_split hS he
  -- Helper: any x ∈ S₁ \ hullVertices S₁ has 0 < orient p r x (and similarly for S₂).
  have hpos1 : ∀ x ∈ S₁ \ hullVertices S₁, 0 < orient p r x := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx1, hxH⟩
    have hx_ne_p : x ≠ p :=
      fun h ↦ hxH (h ▸ hS1.left_eq_leftmost ▸ leftmost_mem_hullVertices hS1.nonempty)
    have hx_ne_r : x ≠ r :=
      fun h ↦ hxH (h ▸ hS1.right_eq_rightmost ▸ rightmost_mem_hullVertices hS1.nonempty)
    have hpr_ne : p ≠ r :=
      fun h ↦ hx_ne_p (Finset.mem_singleton.mp (hS1.eq_singleton_of_eq h ▸ hx1))
    exact lt_of_le_of_ne (hS1.above_base x hx1)
      (Ne.symm (hS1.generalPos.orient_ne_zero hS1.left_mem hS1.right_mem hx1 hpr_ne hx_ne_p.symm
        hx_ne_r.symm))
  have hpos2 : ∀ x ∈ S₂ \ hullVertices S₂, 0 < orient s q x := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hx2, hxH⟩
    have hx_ne_s : x ≠ s :=
      fun h ↦ hxH (h ▸ hS2.left_eq_leftmost ▸ leftmost_mem_hullVertices hS2.nonempty)
    have hx_ne_q : x ≠ q :=
      fun h ↦ hxH (h ▸ hS2.right_eq_rightmost ▸ rightmost_mem_hullVertices hS2.nonempty)
    have hsq_ne : s ≠ q :=
      fun h ↦ hx_ne_s (Finset.mem_singleton.mp (hS2.eq_singleton_of_eq h ▸ hx2))
    exact lt_of_le_of_ne (hS2.above_base x hx2)
      (Ne.symm (hS2.generalPos.orient_ne_zero hS2.left_mem hS2.right_mem hx2 hsq_ne hx_ne_s.symm
        hx_ne_q.symm))
  have hloc_false : ∀ y ∈ S, ∀ a py qy, quadLocate Q y = some (false :: a, py, qy) →
      y ∈ S₁ ∧ 0 < orient p r y ∧ quadLocate L y = some (a, py, qy) :=
    fun _ hyS _ _ _ hloc ↦ quadLocate_node_false_imp hyS hloc
  have hloc_true : ∀ y ∈ S, ∀ a py qy, quadLocate Q y = some (true :: a, py, qy) →
      y ∈ S₂ ∧ 0 < orient s q y ∧ quadLocate R y = some (a, py, qy) :=
    fun _ hyS _ _ _ hloc ↦ quadLocate_node_true_imp hyS hloc
  have hup : ∀ u ∈ U \ hullVertices S, ∀ v ∈ S, quadLt Q u v → v ∈ U := by
    intro u hu v hvS huv
    rcases Finset.mem_sdiff.mp hu with ⟨huU, huH⟩
    rcases quadLt_iff.mp huv with ⟨au, pu, qu, av, pv, qv, hlocu, hlocv, hord⟩
    rcases Finset.mem_union.mp huU with hu1 | hu2
    · have hu1' : u ∈ S₁ \ hullVertices S₁ :=
        Finset.mem_sdiff.mpr ⟨hu1, fun h ↦ huH (hhull_eq ▸ Finset.mem_union_left _ h)⟩
      rw [quadLocate_left_child hS he hu1 (hpos1 u hu1')] at hlocu
      cases hLu : quadLocate L u with
      | none => simp [hLu] at hlocu
      | some vu =>
        rcases vu with ⟨au', eu⟩
        simp only [hLu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlocu
        rcases hlocu with ⟨rfl, rfl, rfl⟩
        have hav_hd : ∃ av', av = false :: av' := by
          rcases hord with ⟨t, _, heq⟩ | ⟨rfl, _⟩
          · exact ⟨au' ++ t, heq.symm⟩
          · exact ⟨au', rfl⟩
        rcases hav_hd with ⟨av', rfl⟩
        exact Finset.mem_union_left _ (hloc_false v hvS av' pv qv hlocv).1
    · have hu2' : u ∈ S₂ \ hullVertices S₂ :=
        Finset.mem_sdiff.mpr ⟨hu2, fun h ↦ huH (hhull_eq ▸ Finset.mem_union_right _ h)⟩
      rw [quadLocate_right_child hS he hu2 (hpos2 u hu2')] at hlocu
      cases hRu : quadLocate R u with
      | none => simp [hRu] at hlocu
      | some vu =>
        rcases vu with ⟨au', eu⟩
        simp only [hRu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlocu
        rcases hlocu with ⟨rfl, rfl, rfl⟩
        have hav_hd : ∃ av', av = true :: av' := by
          rcases hord with ⟨t, _, heq⟩ | ⟨rfl, _⟩
          · exact ⟨au' ++ t, heq.symm⟩
          · exact ⟨au', rfl⟩
        rcases hav_hd with ⟨av', rfl⟩
        exact Finset.mem_union_right _ (hloc_true v hvS av' pv qv hlocv).1
  have hstep1 := card_orderedDowndraft_subset_le (quadLt_irrefl Q)
    (fun _ _ _ ↦ quadLt_trans Q) hUS hup
  rw [hdisc] at hstep1
  have hstep2 : Fintype.card (OrderedDowndraft U (hullVertices S) (quadLt Q)) =
      Fintype.card (OrderedDowndraft S₁ (hullVertices S₁) (quadLt L)) *
        Fintype.card (OrderedDowndraft S₂ (hullVertices S₂) (quadLt R)) := by
    rw [hhull_eq]
    refine card_orderedDowndraft_disjoint_union (upperLeftSub_disjoint_upperRightSub hS he)
      (hullVertices_subset S₁) (hullVertices_subset S₂) ?_ ?_ ?_ ?_
    · intro x hx y hy1
      have hx1 : x ∈ S₁ := (Finset.mem_sdiff.mp hx).1
      have hpx := hpos1 x hx
      constructor
      · intro hxy
        rcases quadLt_iff.mp hxy with ⟨ax, px, qx, ay, py, qy, hlocx, hlocy, hord⟩
        rw [quadLocate_left_child hS he hx1 hpx] at hlocx
        cases hLx : quadLocate L x with
        | none => simp [hLx] at hlocx
        | some vx =>
          rcases vx with ⟨ax', px', qx'⟩
          simp only [hLx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlocx
          rcases hlocx with ⟨rfl, rfl, rfl⟩
          have hay_hd : ∃ ay', ay = false :: ay' := by
            rcases hord with ⟨t, _, heq⟩ | ⟨rfl, _⟩
            · exact ⟨ax' ++ t, heq.symm⟩
            · exact ⟨ax', rfl⟩
          rcases hay_hd with ⟨ay', rfl⟩
          have ⟨_, _, hLy⟩ := hloc_false y (upperLeftSub_subset hS.left_mem hy1) ay' py qy hlocy
          refine quadLt_iff.mpr ⟨ax', px', qx', ay', py, qy, hLx, hLy, ?_⟩
          rcases hord with ⟨t, ht, heq⟩ | ⟨heq, hlt⟩
          · simp only [List.cons_append, List.cons.injEq, true_and] at heq
            exact Or.inl ⟨t, ht, heq⟩
          · simp only [List.cons.injEq, true_and] at heq
            exact Or.inr ⟨heq, hlt⟩
      · intro hxy
        rcases quadLt_iff.mp hxy with ⟨ax, px, qx, ay, py, qy, hLx, hLy, hord⟩
        have hpy : 0 < orient p r y := by
          by_contra hle
          rw [(quadLocate_isSome_of_mem hL hy1).2 (not_lt.mp hle)] at hLy; simp at hLy
        refine quadLt_iff.mpr ⟨false :: ax, px, qx, false :: ay, py, qy, ?_, ?_, ?_⟩
        · rw [quadLocate_left_child hS he hx1 hpx, hLx]; rfl
        · rw [quadLocate_left_child hS he hy1 hpy, hLy]; rfl
        · rcases hord with ⟨t, ht, rfl⟩ | ⟨rfl, hlt⟩
          · exact Or.inl ⟨t, ht, rfl⟩
          · exact Or.inr ⟨rfl, hlt⟩
    · intro x hx y hy2
      have hx2 : x ∈ S₂ := (Finset.mem_sdiff.mp hx).1
      have hpx := hpos2 x hx
      constructor
      · intro hxy
        rcases quadLt_iff.mp hxy with ⟨ax, px, qx, ay, py, qy, hlocx, hlocy, hord⟩
        rw [quadLocate_right_child hS he hx2 hpx] at hlocx
        cases hRx : quadLocate R x with
        | none => simp [hRx] at hlocx
        | some vx =>
          rcases vx with ⟨ax', px', qx'⟩
          simp only [hRx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlocx
          rcases hlocx with ⟨rfl, rfl, rfl⟩
          have hay_hd : ∃ ay', ay = true :: ay' := by
            rcases hord with ⟨t, _, heq⟩ | ⟨rfl, _⟩
            · exact ⟨ax' ++ t, heq.symm⟩
            · exact ⟨ax', rfl⟩
          rcases hay_hd with ⟨ay', rfl⟩
          have ⟨_, _, hRy⟩ := hloc_true y (upperRightSub_subset hS.right_mem hy2) ay' py qy hlocy
          refine quadLt_iff.mpr ⟨ax', px', qx', ay', py, qy, hRx, hRy, ?_⟩
          rcases hord with ⟨t, ht, heq⟩ | ⟨heq, hlt⟩
          · simp only [List.cons_append, List.cons.injEq, true_and] at heq
            exact Or.inl ⟨t, ht, heq⟩
          · simp only [List.cons.injEq, true_and] at heq
            exact Or.inr ⟨heq, hlt⟩
      · intro hxy
        rcases quadLt_iff.mp hxy with ⟨ax, px, qx, ay, py, qy, hRx, hRy, hord⟩
        have hpy : 0 < orient s q y := by
          by_contra hle
          rw [(quadLocate_isSome_of_mem hR hy2).2 (not_lt.mp hle)] at hRy; simp at hRy
        refine quadLt_iff.mpr ⟨true :: ax, px, qx, true :: ay, py, qy, ?_, ?_, ?_⟩
        · rw [quadLocate_right_child hS he hx2 hpx, hRx]; rfl
        · rw [quadLocate_right_child hS he hy2 hpy, hRy]; rfl
        · rcases hord with ⟨t, ht, rfl⟩ | ⟨rfl, hlt⟩
          · exact Or.inl ⟨t, ht, rfl⟩
          · exact Or.inr ⟨rfl, hlt⟩
    · intro x hx y hy2 hxy
      rcases quadLt_iff.mp hxy with ⟨ax, px, qx, ay, py, qy, hlocx, hlocy, hord⟩
      rw [quadLocate_left_child hS he (Finset.mem_sdiff.mp hx).1 (hpos1 x hx)] at hlocx
      cases hLx : quadLocate L x with
      | none => simp [hLx] at hlocx
      | some vx =>
        rcases vx with ⟨ax', px', qx'⟩
        simp only [hLx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlocx
        rcases hlocx with ⟨rfl, rfl, rfl⟩
        have hay_hd : ∃ ay', ay = false :: ay' := by
          rcases hord with ⟨t, _, heq⟩ | ⟨rfl, _⟩
          · exact ⟨ax' ++ t, heq.symm⟩
          · exact ⟨ax', rfl⟩
        rcases hay_hd with ⟨ay', rfl⟩
        exact Finset.disjoint_left.mp (upperLeftSub_disjoint_upperRightSub hS he)
          (hloc_false y (upperRightSub_subset hS.right_mem hy2) ay' py qy hlocy).1 hy2
    · intro x hx y hy1 hxy
      rcases quadLt_iff.mp hxy with ⟨ax, px, qx, ay, py, qy, hlocx, hlocy, hord⟩
      rw [quadLocate_right_child hS he (Finset.mem_sdiff.mp hx).1 (hpos2 x hx)] at hlocx
      cases hRx : quadLocate R x with
      | none => simp [hRx] at hlocx
      | some vx =>
        rcases vx with ⟨ax', px', qx'⟩
        simp only [hRx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlocx
        rcases hlocx with ⟨rfl, rfl, rfl⟩
        have hay_hd : ∃ ay', ay = true :: ay' := by
          rcases hord with ⟨t, _, heq⟩ | ⟨rfl, _⟩
          · exact ⟨ax' ++ t, heq.symm⟩
          · exact ⟨ax', rfl⟩
        rcases hay_hd with ⟨ay', rfl⟩
        exact Finset.disjoint_left.mp (upperLeftSub_disjoint_upperRightSub hS he)
          hy1 (hloc_true y (upperLeftSub_subset hS.left_mem hy1) ay' py qy hlocy).1
  rw [hstep2, ← mul_assoc] at hstep1
  exact hstep1


/-- Nonemptiness of `OrderedDowndraft S (hullVertices S) (quadLt Q)` for any valid quadrangle tree
on a general-position rooted upper set `(S, p, q)`. -/
theorem card_orderedDowndraft_pos_of_valid {S : Finset Point2D} {p q : Point2D} {Q : QuadTree}
    (hQ : IsValidQuadTree S p q Q) :
    0 < Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt Q)) := by
  classical
  cases hQ with
  | leaf =>
    have hh : hullVertices {p} = {p} := by
      ext x; simp only [Finset.mem_singleton, mem_hullVertices_iff]
      constructor
      · exact fun h ↦ h.1
      · rintro rfl; exact ⟨rfl, by simp [convexHullRegion_eq_convexHull, frontier]⟩
    have hempty : ∀ x : {x // x ∈ ({p} : Finset Point2D) \ hullVertices {p}}, False := by
      intro x
      rw [hh] at x
      exact (Finset.mem_sdiff.mp x.2).2 (Finset.mem_sdiff.mp x.2).1
    let φ : Downdraft {p} (hullVertices {p}) (quadLt (.leaf p)) :=
      ⟨fun x ↦ (hempty x).elim, fun x ↦ (hempty x).elim⟩
    have hord : ∀ q : {q // q ∈ ({p} : Finset Point2D)}, Nonempty (FiberOrdering (φ.fiber q)) :=
      fun q ↦ ⟨⟨(φ.fiber q).toList, Finset.nodup_toList _, fun x ↦ Finset.mem_toList⟩⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨φ, fun q ↦ (hord q).some⟩⟩
  | @node S p q r s L R hS hpq he hL hR =>
    have hcut : IsGlobalCut S S hS.nonempty p q :=
      { subset := Finset.Subset.refl S
        rooted := hS
        cut_eq := fun _ z hz ↦ ⟨fun _ ↦ hS.above_base z hz, fun _ ↦ hz⟩
        left_bound := Or.inl hS.left_eq_leftmost
        right_bound := Or.inl hS.right_eq_rightmost }
    have hex_target : ∀ x : {x // x ∈ S \ hullVertices S},
        ∃ y : {y // y ∈ S}, quadLt (.node p q r s L R) x.1 y.1 := by
      intro ⟨x, hx⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxH⟩
      have hx_nf : x ∉ frontier (convexHullRegion S) := fun hfr ↦
        hxH (mem_hullVertices_iff.mpr ⟨hxS, hfr⟩)
      obtain ⟨a, b, c, hw⟩ := (notMem_frontier_iff_exists_witness hS.generalPos hxS).mp hx_nf
      have hx_ne_p : x ≠ p :=
        fun h ↦ hxH (h ▸ hS.left_eq_leftmost ▸ leftmost_mem_hullVertices hS.nonempty)
      have hx_ne_q : x ≠ q :=
        fun h ↦ hxH (h ▸ hS.right_eq_rightmost ▸ rightmost_mem_hullVertices hS.nonempty)
      have hpq_ne : p ≠ q := (lexLt_iff_lexLe_and_ne.mp hpq).2
      have hx_pos : 0 < orient p q x :=
        lt_of_le_of_ne (hS.above_base x hxS)
          (Ne.symm (hS.generalPos.orient_ne_zero hS.left_mem hS.right_mem hxS hpq_ne hx_ne_p.symm
            hx_ne_q.symm))
      rcases isTriangleWitness_iff.mp hw with ⟨haS, hbS, hcS, _⟩
      rcases exists_witness_corner_quadLt hS.generalPos hcut (.node hS hpq he hL hR)
          hxS hx_pos hw with h | h | h
      · exact ⟨⟨a, haS⟩, h⟩
      · exact ⟨⟨b, hbS⟩, h⟩
      · exact ⟨⟨c, hcS⟩, h⟩
    let φ : Downdraft S (hullVertices S) (quadLt (.node p q r s L R)) :=
      ⟨fun x ↦ (hex_target x).choose, fun x ↦ (hex_target x).choose_spec⟩
    have hord : ∀ q : {q // q ∈ S}, Nonempty (FiberOrdering (φ.fiber q)) := fun q ↦
      ⟨⟨(φ.fiber q).toList, Finset.nodup_toList _, fun x ↦ Finset.mem_toList⟩⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨φ, fun q ↦ (hord q).some⟩⟩

/-! ### Repaired Recursion Lemma (`lem:mcqueen_recursion`, `main.tex:606-630`) -/

/-- For every `n ≥ 2`, `⌈n / 2⌉ ≤ (2 / 3) * n`, giving the base-2 logarithm shrinkage
`log₂(n_i) + 1/2 ≤ log₂(n)` needed to repair Lemma `lem:mcqueen_recursion`. -/
private lemma half_add_logb_le_logb_of_le_ceil_half {n m : ℕ} (hn : 2 ≤ n) (hm0 : 0 < m)
    (hm : m ≤ (n + 1) / 2) :
    (1 : ℝ) / 2 + Real.logb 2 m ≤ Real.logb 2 n := by
  have h3m : 3 * m ≤ 2 * n := by omega
  have hsq : 2 * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h3 : (3 * m : ℝ) ≤ 2 * n := by exact_mod_cast h3m
    nlinarith [sq_nonneg (m : ℝ)]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 2 * (m : ℝ) ^ 2) hsq
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
    Real.logb_pow, Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- **Repaired Lemma `lem:mcqueen_recursion` (`main.tex:606-630`)**:
For any balanced quadrangle tree `Q` on `(S, p, q)` and any cost function
`T : Finset Point2D → QuadTree → ℝ` satisfying `T {p₀} (.leaf p₀) ≤ c` and
`T S' (.node p' q' r' s' L' R') ≤ T S₁' L' + T S₂' R' + c * |S'|` (with `0 ≤ c`),
\[
  T(S, \mathcal{Q}) \le 3 c \cdot |S| + 2 c \cdot \big(|S| \log_2 |S| - \log_2 |\mathrm{OD}(S,
  \mathcal{Q})|\big)
  \le 3 c \cdot \big(|S| + |S| \log_2 |S| - \log_2 |\mathrm{OD}(S, \mathcal{Q})|\big).
\] -/
theorem mcqueen_recursion_bound_sharp {S : Finset Point2D} {p q : Point2D} {Q : QuadTree}
    (hQ : IsBalancedQuadTree S p q Q) {T : Finset Point2D → QuadTree → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hleaf : ∀ p₀, T {p₀} (.leaf p₀) ≤ c)
    (hnode : ∀ S' p' q' r' s' L' R',
      IsBalancedQuadTree S' p' q' (.node p' q' r' s' L' R') →
      T S' (.node p' q' r' s' L' R') ≤
        T (upperLeftSub S' p' r') L' + T (upperRightSub S' s' q') R' + c * (S'.card : ℝ)) :
    T S Q ≤ 3 * c * (S.card : ℝ) +
      2 * c * ((S.card : ℝ) * Real.logb 2 S.card -
        Real.logb 2 (Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt Q)))) := by
  induction hQ with
  | leaf p₀ =>
    have hcard : ({p₀} : Finset Point2D).card = 1 := Finset.card_singleton p₀
    have hod : Fintype.card (OrderedDowndraft {p₀} (hullVertices {p₀}) (quadLt (.leaf p₀))) =
      1 := by
      have hh : hullVertices {p₀} = {p₀} := by
        ext x; simp only [Finset.mem_singleton, mem_hullVertices_iff]
        constructor
        · exact fun h ↦ h.1
        · rintro rfl; exact ⟨rfl, by simp [convexHullRegion_eq_convexHull, frontier]⟩
      rw [hh, card_orderedDowndraft_eq_sum]
      have hempty : ∀ x : {x // x ∈ ({p₀} : Finset Point2D) \ {p₀}}, False :=
        fun x ↦ (Finset.mem_sdiff.mp x.2).2 (Finset.mem_sdiff.mp x.2).1
      have h1 : Fintype.card (Downdraft {p₀} {p₀} (quadLt (.leaf p₀))) = 1 := by
        refine Fintype.card_eq_one_iff.mpr
          ⟨⟨fun x ↦ (hempty x).elim, fun x ↦ (hempty x).elim⟩, ?_⟩
        intro φ; ext x; exact (hempty x).elim
      have hprod : ∀ φ : Downdraft {p₀} {p₀} (quadLt (.leaf p₀)),
          ∏ q : {q // q ∈ ({p₀} : Finset Point2D)}, Nat.factorial (φ.fiber q).card = 1 := by
        intro φ; refine Finset.prod_eq_one fun q _ ↦ ?_
        have hf : φ.fiber q = ∅ := by ext x; simp [Downdraft.mem_fiber_iff]
        simp [hf]
      simp only [hprod, Finset.sum_const, Finset.card_univ, h1, smul_eq_mul, mul_one]
    rw [hcard, hod]
    simp only [Nat.cast_one, Real.logb_one, mul_zero, sub_self, add_zero, mul_one]
    linarith [hleaf p₀]
  | @node S p q r s L R hS hpq he hcardL hcardR hL hR ihL ihR =>
    let S₁ := upperLeftSub S p r
    let S₂ := upperRightSub S s q
    let n : ℕ := S.card
    let n₁ : ℕ := S₁.card
    let n₂ : ℕ := S₂.card
    have hdisj : Disjoint S₁ S₂ := upperLeftSub_disjoint_upperRightSub hS he
    have hUsub : S₁ ∪ S₂ ⊆ S := Finset.union_subset (upperLeftSub_subset hS.left_mem)
      (upperRightSub_subset hS.right_mem)
    have hn12_le : n₁ + n₂ ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hUsub
    have hn_ge2 : 2 ≤ n := by
      have hpair : ({p, q} : Finset Point2D) ⊆ S := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hS.left_mem
        · exact (Finset.mem_singleton.mp hx) ▸ hS.right_mem
      have hne : p ≠ q := (lexLt_iff_lexLe_and_ne.mp hpq).2
      have := Finset.card_le_card hpair
      rw [Finset.card_pair hne] at this
      exact this
    have hn1_pos : 0 < n₁ := Finset.card_pos.mpr (isRootedUpperSet_upperLeftSub hS he).nonempty
    have hn2_pos : 0 < n₂ := Finset.card_pos.mpr (isRootedUpperSet_upperRightSub hS he).nonempty
    have hdisc_card : (upperDiscarded S p r s q).card = n - n₁ - n₂ := by
      have heq : upperDiscarded S p r s q = S \ (S₁ ∪ S₂) := by
        ext x
        simp only [S₁, S₂, mem_upperDiscarded_iff, Finset.mem_sdiff, Finset.mem_union, not_or]
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub,
        Finset.card_union_of_disjoint hdisj]
      omega
    have hstep := hnode S p q r s L R (.node hS hpq he hcardL hcardR hL hR)
    have hsplit := card_orderedDowndraft_split hS he hL.toValid hR.toValid
    set od := Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt (.node p q r s L R)))
    set od₁ := Fintype.card (OrderedDowndraft S₁ (hullVertices S₁) (quadLt L))
    set od₂ := Fintype.card (OrderedDowndraft S₂ (hullVertices S₂) (quadLt R))
    have hod_pos : (0 : ℝ) < od := by
      exact_mod_cast card_orderedDowndraft_pos_of_valid (.node hS hpq he hL.toValid hR.toValid)
    have hod₁_pos : (0 : ℝ) < od₁ := by exact_mod_cast card_orderedDowndraft_pos_of_valid hL.toValid
    have hod₂_pos : (0 : ℝ) < od₂ := by exact_mod_cast card_orderedDowndraft_pos_of_valid hR.toValid
    have hsplit_r : (od : ℝ) ≤ ((2 * n : ℝ) ^ (n - n₁ - n₂)) * (od₁ : ℝ) * (od₂ : ℝ) := by
      rw [hdisc_card] at hsplit
      exact_mod_cast hsplit
    have hlog_split : Real.logb 2 od ≤
        ((n - n₁ - n₂ : ℕ) : ℝ) * (1 + Real.logb 2 n) + Real.logb 2 od₁ + Real.logb 2 od₂ := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hod_pos hsplit_r
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
        Real.logb_self_eq_one (by norm_num)] at hlog
      linarith
    have hlog1 := half_add_logb_le_logb_of_le_ceil_half hn_ge2 hn1_pos hcardL
    have hlog2 := half_add_logb_le_logb_of_le_ceil_half hn_ge2 hn2_pos hcardR
    have hsub_cast : ((n - n₁ - n₂ : ℕ) : ℝ) = (n : ℝ) - (n₁ : ℝ) - (n₂ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [hsub_cast] at hlog_split
    have hn1_nn : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
    have hn2_nn : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg n₂
    have h1_mul : (n₁ : ℝ) * ((1 : ℝ) / 2 + Real.logb 2 n₁) ≤ (n₁ : ℝ) * Real.logb 2 n :=
      mul_le_mul_of_nonneg_left hlog1 hn1_nn
    have h2_mul : (n₂ : ℝ) * ((1 : ℝ) / 2 + Real.logb 2 n₂) ≤ (n₂ : ℝ) * Real.logb 2 n :=
      mul_le_mul_of_nonneg_left hlog2 hn2_nn
    -- Combine:
    -- T(.node) ≤ T L + T R + c * n
    -- ≤ 3c(n₁ + n₂) + 2c(n₁ log n₁ + n₂ log n₂ - log od₁ - log od₂) + c * n
    -- Note 3c(n₁ + n₂) + 2c(n₁ log n₁ + n₂ log n₂) = 2c(n₁ + n₂) + 2c(n₁(1/2 + log n₁) + n₂(1/2 +
    -- log n₂))
    -- ≤ 2c(n₁ + n₂) + 2c(n₁ + n₂) log n!
    -- And 2c(-log od₁ - log od₂) ≤ 2c(-log od + (n - n₁ - n₂)(1 + log n))!
    -- Sum of linear terms: 2c(n₁ + n₂) + 2c(n - n₁ - n₂) + c * n = 3c * n!!
    have hcore : (3 : ℝ) * (n₁ : ℝ) + 2 * ((n₁ : ℝ) * Real.logb 2 n₁ - Real.logb 2 od₁) +
        (3 * (n₂ : ℝ) + 2 * ((n₂ : ℝ) * Real.logb 2 n₂ - Real.logb 2 od₂)) + (n : ℝ) ≤
        3 * (n : ℝ) + 2 * ((n : ℝ) * Real.logb 2 n - Real.logb 2 od) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcore hc
    linarith

/-- Corollary in the exact symmetric form of Lemma `lem:mcqueen_recursion` (`main.tex:609`) with
constant `3 * c`. -/
theorem mcqueen_recursion_bound {S : Finset Point2D} {p q : Point2D} {Q : QuadTree}
    (hQ : IsBalancedQuadTree S p q Q) {T : Finset Point2D → QuadTree → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hleaf : ∀ p₀, T {p₀} (.leaf p₀) ≤ c)
    (hnode : ∀ S' p' q' r' s' L' R',
      IsBalancedQuadTree S' p' q' (.node p' q' r' s' L' R') →
      T S' (.node p' q' r' s' L' R') ≤
        T (upperLeftSub S' p' r') L' + T (upperRightSub S' s' q') R' + c * (S'.card : ℝ)) :
    T S Q ≤ 3 * c * ((S.card : ℝ) + (S.card : ℝ) * Real.logb 2 S.card -
      Real.logb 2 (Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt Q)))) := by
  have h1 := mcqueen_recursion_bound_sharp hQ hc hleaf hnode
  have hod_pos : (0 : ℝ) < Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt Q)) := by
    exact_mod_cast card_orderedDowndraft_pos_of_valid hQ.toValid
  have hod_le : (Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt Q)) : ℝ) ≤
      (S.card : ℝ) ^ S.card := by
    exact_mod_cast card_orderedDowndraft_le_pow (quadLt_irrefl Q) (fun _ _ _ ↦ quadLt_trans Q)
  have hlog_nn : 0 ≤ (S.card : ℝ) * Real.logb 2 S.card -
      Real.logb 2 (Fintype.card (OrderedDowndraft S (hullVertices S) (quadLt Q))) := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hod_pos hod_le
    rw [Real.logb_pow] at hlog
    linarith
  nlinarith

private lemma card_orderedDowndraft_congr_set {A B H : Finset Point2D}
    {lt : Point2D → Point2D → Prop} (h : A = B) :
    Fintype.card (OrderedDowndraft A H lt) = Fintype.card (OrderedDowndraft B H lt) := by
  subst h; rfl

private lemma card_orderedDowndraft_congr_sdiff {S H H' : Finset Point2D}
    {lt : Point2D → Point2D → Prop} (hEq : S \ H = S \ H') :
    Fintype.card (OrderedDowndraft S H lt) = Fintype.card (OrderedDowndraft S H' lt) := by
  classical
  rw [card_orderedDowndraft_eq_sum, card_orderedDowndraft_eq_sum]
  let e : Downdraft S H lt ≃ Downdraft S H' lt :=
    { toFun := fun φ ↦
        ⟨fun u ↦ φ.toFun ⟨u.1, by rw [hEq]; exact u.2⟩,
          fun u ↦ φ.lt_apply ⟨u.1, by rw [hEq]; exact u.2⟩⟩
      invFun := fun ψ ↦
        ⟨fun u ↦ ψ.toFun ⟨u.1, by rw [← hEq]; exact u.2⟩,
          fun u ↦ ψ.lt_apply ⟨u.1, by rw [← hEq]; exact u.2⟩⟩
      left_inv := fun φ ↦ by ext u; rfl
      right_inv := fun ψ ↦ by ext u; rfl }
  refine Fintype.sum_equiv e _ _ fun φ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
  congr 2
  ext p
  simp only [Downdraft.mem_fiber_iff, e, Equiv.coe_fn_mk, hEq]

private lemma card_orderedDowndraft_erase_two_hull {S H : Finset Point2D}
    {lt : Point2D → Point2D → Prop} {a b : Point2D}
    (haS : a ∈ S) (hbS : b ∈ S) (haH : a ∈ H) (hbH : b ∈ H)
    (hna : ∀ u ∈ S \ H, ¬ lt u a) (hnb : ∀ u ∈ S \ H, ¬ lt u b) :
    Fintype.card (OrderedDowndraft S H lt) =
      Fintype.card (OrderedDowndraft ((S.erase a).erase b) H lt) := by
  classical
  have h1 : Fintype.card (OrderedDowndraft S H lt) =
      Fintype.card (OrderedDowndraft (S.erase a) H lt) :=
    (card_orderedDowndraft_congr_set (Finset.insert_erase haS).symm).trans
      (card_orderedDowndraft_insert_hull (Finset.notMem_erase a S) haH
        (fun u hu ↦ hna u (Finset.mem_sdiff.mpr
          ⟨Finset.erase_subset a S (Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hu).2⟩)))
  rw [h1]
  by_cases hab : b = a
  · subst hab
    exact card_orderedDowndraft_congr_set (Finset.erase_idem (s := S) (a := b)).symm
  · have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab, hbS⟩
    exact (card_orderedDowndraft_congr_set (Finset.insert_erase hb').symm).trans
      (card_orderedDowndraft_insert_hull (Finset.notMem_erase b _) hbH
        (fun u hu ↦ hnb u (Finset.mem_sdiff.mpr
          ⟨Finset.erase_subset a S (Finset.erase_subset b _ (Finset.mem_sdiff.mp hu).1),
            (Finset.mem_sdiff.mp hu).2⟩)))

private lemma card_orderedDowndraft_neg_transport {S₁ S₂ H₁ H₂ : Finset Point2D}
    {lt : Point2D → Point2D → Prop}
    (hS : S₁ = S₂.image (fun p ↦ -p)) (hD : S₁ \ H₁ = (S₂ \ H₂).image (fun p ↦ -p)) :
    Fintype.card (OrderedDowndraft S₁ H₁ lt) =
      Fintype.card (OrderedDowndraft S₂ H₂ (fun x y ↦ lt (-x) (-y))) := by
  classical
  rw [card_orderedDowndraft_eq_sum, card_orderedDowndraft_eq_sum]
  let eNegS : {q // q ∈ S₁} ≃ {q // q ∈ S₂} :=
    { toFun := fun q ↦ ⟨-q.1, by
        have hq : q.1 ∈ S₂.image (fun p ↦ -p) := by rw [← hS]; exact q.2
        rcases Finset.mem_image.mp hq with ⟨p, hp, hpq⟩
        simpa [← hpq] using hp⟩
      invFun := fun q ↦ ⟨-q.1, by rw [hS]; exact Finset.mem_image_of_mem _ q.2⟩
      left_inv := fun q ↦ Subtype.ext (neg_neg q.1)
      right_inv := fun q ↦ Subtype.ext (neg_neg q.1) }
  let eNegD : {p // p ∈ S₁ \ H₁} ≃ {p // p ∈ S₂ \ H₂} :=
    { toFun := fun p ↦ ⟨-p.1, by
        have hp : p.1 ∈ (S₂ \ H₂).image (fun z ↦ -z) := by rw [← hD]; exact p.2
        rcases Finset.mem_image.mp hp with ⟨z, hz, hzp⟩
        simpa [← hzp] using hz⟩
      invFun := fun p ↦ ⟨-p.1, by rw [hD]; exact Finset.mem_image_of_mem _ p.2⟩
      left_inv := fun p ↦ Subtype.ext (neg_neg p.1)
      right_inv := fun p ↦ Subtype.ext (neg_neg p.1) }
  let eD : Downdraft S₁ H₁ lt ≃ Downdraft S₂ H₂ (fun x y ↦ lt (-x) (-y)) :=
    { toFun := fun φ ↦
        { toFun := fun u ↦ eNegS (φ.toFun (eNegD.symm u))
          lt_apply := fun u ↦ by
            have h := φ.lt_apply (eNegD.symm u)
            simpa [eNegS, eNegD] using h }
      invFun := fun ψ ↦
        { toFun := fun u ↦ eNegS.symm (ψ.toFun (eNegD u))
          lt_apply := fun u ↦ by
            have h := ψ.lt_apply (eNegD u)
            simpa [eNegS, eNegD] using h }
      left_inv := fun φ ↦ by ext u; simp [eNegS, eNegD]
      right_inv := fun ψ ↦ by ext u; simp [eNegS, eNegD] }
  refine Fintype.sum_equiv eD _ _ fun φ ↦ ?_
  refine Fintype.prod_equiv eNegS _ _ fun q ↦ ?_
  congr 1
  have hfib : (eD φ).fiber (eNegS q) = (φ.fiber q).image (fun p ↦ -p) := by
    ext x
    simp only [Downdraft.mem_fiber_iff, Finset.mem_image, eD, eNegS, eNegD,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    constructor
    · rintro ⟨hx2, hEq⟩
      have hnx : -x ∈ S₁ \ H₁ := by rw [hD]; exact Finset.mem_image_of_mem _ hx2
      refine ⟨-x, ⟨hnx, ?_⟩, neg_neg x⟩
      exact Subtype.ext (neg_inj.mp (congrArg Subtype.val hEq))
    · rintro ⟨p, ⟨hp, hEq⟩, rfl⟩
      have hnp : -p ∈ S₂ \ H₂ := by
        have hp' : p ∈ (S₂ \ H₂).image (fun z ↦ -z) := by rw [← hD]; exact hp
        rcases Finset.mem_image.mp hp' with ⟨z, hz, hzp⟩
        simpa [← hzp] using hz
      refine ⟨hnp, ?_⟩
      apply Subtype.ext
      have hsub : (⟨-(-p), by rw [hD]; exact Finset.mem_image_of_mem _ hnp⟩ :
          {z // z ∈ S₁ \ H₁}) = ⟨p, hp⟩ := Subtype.ext (neg_neg p)
      rw [hsub, hEq]
  rw [hfib, Finset.card_image_of_injective _ neg_injective]

/-- Product factorization of ordered downdrafts on a general planar point set `P` split into upper
and lower quadrangle trees `(Qpos, Qneg)`. -/
theorem card_orderedDowndraft_doubleQuadLt {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) {Qpos Qneg : QuadTree}
    (hQpos : IsValidQuadTree (upperHalfSet P hP) (leftmost P hP) (rightmost P hP) Qpos)
    (hQneg : IsValidQuadTree (lowerHalfSetNeg P hP) (-(rightmost P hP)) (-(leftmost P hP)) Qneg) :
    Fintype.card (OrderedDowndraft P (hullVertices P) (doubleQuadLt Qpos Qneg)) =
      Fintype.card (OrderedDowndraft (upperHalfSet P hP)
        (hullVertices (upperHalfSet P hP)) (quadLt Qpos)) *
      Fintype.card (OrderedDowndraft (lowerHalfSetNeg P hP)
        (hullVertices (lowerHalfSetNeg P hP)) (quadLt Qneg)) := by
  classical
  let l := leftmost P hP
  let r := rightmost P hP
  let U := upperHalfSet P hP
  let Lpos := P.filter (fun p ↦ 0 ≤ orient r l p)
  let Lneg := lowerHalfSetNeg P hP
  have hpos_of_loc : ∀ w, (quadLocate Qpos w).isSome → 0 < orient l r w :=
    fun _ hw ↦ quadLocate_isSome_implies_pos hQpos hw
  have hneg_of_loc : ∀ w, (quadLocate Qneg (-w)).isSome → orient l r w < 0 := by
    intro w hw
    have h := quadLocate_isSome_implies_pos hQneg hw
    rw [orient_neg_points, orient_swap_ab] at h
    linarith
  have hno_lr_pos : ∀ u, ¬ quadLt Qpos u l ∧ ¬ quadLt Qpos u r := by
    intro u
    constructor
    · intro h; rcases quadLt_iff.mp h with ⟨_, _, _, _, _, _, _, hloc, _⟩
      have := hpos_of_loc l (by simp [hloc]); simp at this
    · intro h; rcases quadLt_iff.mp h with ⟨_, _, _, _, _, _, _, hloc, _⟩
      have := hpos_of_loc r (by simp [hloc]); simp at this
  have hno_lr_neg : ∀ u, ¬ quadLt Qneg u (-l) ∧ ¬ quadLt Qneg u (-r) := by
    intro u
    constructor
    · intro h; rcases quadLt_iff.mp h with ⟨_, _, _, _, _, _, _, hloc, _⟩
      have := hneg_of_loc l (by simp [hloc]); simp at this
    · intro h; rcases quadLt_iff.mp h with ⟨_, _, _, _, _, _, _, hloc, _⟩
      have := hneg_of_loc r (by simp [hloc]); simp at this
  have hlH_P : l ∈ hullVertices P := leftmost_mem_hullVertices hP
  have hrH_P : r ∈ hullVertices P := rightmost_mem_hullVertices hP
  have hlU : l ∈ U := (mem_upperHalfSet_iff hP).mpr ⟨leftmost_mem hP, by simp [l]⟩
  have hrU : r ∈ U := (mem_upperHalfSet_iff hP).mpr ⟨rightmost_mem hP, by simp [r]⟩
  have hlH_U : l ∈ hullVertices U := by
    rw [hullVertices_upperHalfSet hP hgen]; exact Finset.mem_inter.mpr ⟨hlH_P, hlU⟩
  have hrH_U : r ∈ hullVertices U := by
    rw [hullVertices_upperHalfSet hP hgen]; exact Finset.mem_inter.mpr ⟨hrH_P, hrU⟩
  have hlLneg : -l ∈ Lneg :=
    (mem_lowerHalfSetNeg_iff hP).mpr ⟨l, leftmost_mem hP, by simp [l], rfl⟩
  have hrLneg : -r ∈ Lneg :=
    (mem_lowerHalfSetNeg_iff hP).mpr ⟨r, rightmost_mem hP, by simp [r], rfl⟩
  have hlH_Lneg : -l ∈ hullVertices Lneg := by
    rw [hullVertices_lowerHalfSetNeg hP hgen]
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hlH_P, hlLneg⟩
  have hrH_Lneg : -r ∈ hullVertices Lneg := by
    rw [hullVertices_lowerHalfSetNeg hP hgen]
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hrH_P, hrLneg⟩
  rw [card_orderedDowndraft_erase_two_hull (leftmost_mem hP) (rightmost_mem hP) hlH_P hrH_P
    (fun u _ h ↦ (doubleQuadLt_iff.mp h).elim (hno_lr_pos u).1 (hno_lr_neg (-u)).1)
    (fun u _ h ↦ (doubleQuadLt_iff.mp h).elim (hno_lr_pos u).2 (hno_lr_neg (-u)).2)]
  rw [card_orderedDowndraft_erase_two_hull hlU hrU hlH_U hrH_U
    (fun u _ ↦ (hno_lr_pos u).1) (fun u _ ↦ (hno_lr_pos u).2)]
  rw [card_orderedDowndraft_erase_two_hull hlLneg hrLneg hlH_Lneg hrH_Lneg
    (fun u _ ↦ (hno_lr_neg u).1) (fun u _ ↦ (hno_lr_neg u).2)]
  let S₁ := (U.erase l).erase r
  let S₂ := (Lpos.erase l).erase r
  let H₁ := hullVertices P ∩ S₁
  let H₂ := hullVertices P ∩ S₂
  have hP_eq : (P.erase l).erase r = S₁ ∪ S₂ := by
    ext x
    simp only [S₁, S₂, U, Lpos, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
      mem_upperHalfSet_iff]
    constructor
    · rintro ⟨hxr, hxl, hxP⟩
      rcases le_total 0 (orient l r x) with hge | hle
      · exact Or.inl ⟨hxr, hxl, hxP, hge⟩
      · exact Or.inr ⟨hxr, hxl, hxP, by rw [orient_swap_ab]; linarith⟩
    · rintro (⟨hxr, hxl, hxP, _⟩ | ⟨hxr, hxl, hxP, _⟩) <;> exact ⟨hxr, hxl, hxP⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S₁, S₂, U, Lpos, Finset.mem_erase, Finset.mem_filter,
      mem_upperHalfSet_iff] at hx1 hx2
    rcases hx1 with ⟨hxr, hxl, hxP, hge⟩
    rcases hx2 with ⟨_, _, _, hle⟩
    rw [orient_swap_ab] at hle
    have h0 : orient l r x = 0 := by linarith
    have hlr : l ≠ r := fun h ↦ hxl (lexLe_antisymm (h ▸ le_rightmost hP hxP) (leftmost_le hP hxP))
    exact hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP) hxP hlr hxl.symm hxr.symm h0
  have hS2_img : (Lneg.erase (-l)).erase (-r) = S₂.image (fun p ↦ -p) := by
    ext x
    simp only [S₂, Lneg, Lpos, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
      mem_lowerHalfSetNeg_iff]
    constructor
    · rintro ⟨hxr, hxl, p, hpP, hor, rfl⟩
      exact ⟨p, ⟨fun h ↦ hxr (congrArg _ h), fun h ↦ hxl (congrArg _ h), hpP, hor⟩, rfl⟩
    · rintro ⟨p, ⟨hpr, hpl, hpP, hor⟩, rfl⟩
      exact ⟨fun h ↦ hpr (neg_inj.mp h), fun h ↦ hpl (neg_inj.mp h), p, hpP, hor, rfl⟩
  have hsdiff_img : ((Lneg.erase (-l)).erase (-r)) \ hullVertices Lneg =
      (S₂ \ H₂).image (fun p ↦ -p) := by
    rw [hS2_img, hullVertices_lowerHalfSetNeg hP hgen]
    ext x
    simp only [H₂, Finset.mem_sdiff, Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨⟨p, hp2, rfl⟩, hnot⟩
      refine ⟨p, ⟨hp2, fun ⟨hpH, _⟩ ↦ hnot ⟨⟨p, hpH, rfl⟩, ?_⟩⟩, rfl⟩
      simp only [S₂, Lpos, Finset.mem_erase, Finset.mem_filter] at hp2
      exact (mem_lowerHalfSetNeg_iff hP).mpr ⟨p, hp2.2.2.1, hp2.2.2.2, rfl⟩
    · rintro ⟨p, ⟨hp2, hnot⟩, rfl⟩
      refine ⟨⟨p, hp2, rfl⟩, fun ⟨⟨q, hqH, hqp⟩, _⟩ ↦ hnot ⟨(neg_inj.mp hqp) ▸ hqH, hp2⟩⟩
  rw [card_orderedDowndraft_neg_transport hS2_img hsdiff_img, card_orderedDowndraft_congr_set hP_eq]
  rw [card_orderedDowndraft_congr_sdiff (H' := H₁ ∪ H₂) (by
    ext x; simp [H₁, H₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto)]
  rw [card_orderedDowndraft_congr_sdiff (S := S₁) (H := hullVertices U) (H' := H₁) (by
    rw [hullVertices_upperHalfSet hP hgen]
    ext x; simp only [H₁, S₁, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase]; tauto)]
  refine card_orderedDowndraft_disjoint_union hdisj Finset.inter_subset_right
    Finset.inter_subset_right ?_ ?_ ?_ ?_
  · intro x hx y hy
    have hpos_x : 0 < orient l r x := by
      have hx1 := (Finset.mem_sdiff.mp hx).1
      simp only [S₁, U, Finset.mem_erase, mem_upperHalfSet_iff] at hx1
      have hlr : l ≠ r := fun h ↦ hx1.2.1 (lexLe_antisymm (h ▸ le_rightmost hP hx1.2.2.1)
        (leftmost_le hP hx1.2.2.1))
      exact lt_of_le_of_ne hx1.2.2.2
        (Ne.symm (hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP) hx1.2.2.1 hlr
          hx1.2.1.symm hx1.1.symm))
    rw [doubleQuadLt_iff]
    constructor
    · rintro (h | h)
      · exact h
      · rcases quadLt_iff.mp h with ⟨_, _, _, _, _, _, hloc, _, _⟩
        have := hneg_of_loc x (by simp [hloc]); linarith
    · exact Or.inl
  · intro x hx y hy
    have hneg_x : orient l r x < 0 := by
      have hx2 := (Finset.mem_sdiff.mp hx).1
      simp only [S₂, Lpos, Finset.mem_erase, Finset.mem_filter] at hx2
      have hlr : l ≠ r := fun h ↦ hx2.2.1 (lexLe_antisymm (h ▸ le_rightmost hP hx2.2.2.1)
        (leftmost_le hP hx2.2.2.1))
      have hle : orient l r x ≤ 0 := by rw [orient_swap_ab] at hx2; linarith [hx2.2.2.2]
      exact lt_of_le_of_ne hle
        (hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP) hx2.2.2.1 hlr
          hx2.2.1.symm hx2.1.symm)
    rw [doubleQuadLt_iff]
    constructor
    · rintro (h | h)
      · rcases quadLt_iff.mp h with ⟨_, _, _, _, _, _, hloc, _, _⟩
        have := hpos_of_loc x (by simp [hloc]); linarith
      · exact h
    · exact Or.inr
  · intro x hx y hy hxy
    have hx1 := (Finset.mem_sdiff.mp hx).1
    simp only [S₁, U, Finset.mem_erase, mem_upperHalfSet_iff] at hx1
    simp only [S₂, Lpos, Finset.mem_erase, Finset.mem_filter] at hy
    have hpos_x : 0 < orient l r x := by
      have hlr : l ≠ r := fun h ↦ hx1.2.1 (lexLe_antisymm (h ▸ le_rightmost hP hx1.2.2.1)
        (leftmost_le hP hx1.2.2.1))
      exact lt_of_le_of_ne hx1.2.2.2
        (Ne.symm (hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP) hx1.2.2.1 hlr
          hx1.2.1.symm hx1.1.symm))
    have hle_y : orient l r y ≤ 0 := by rw [orient_swap_ab] at hy; linarith [hy.2.2.2]
    rcases doubleQuadLt_iff.mp hxy with h | h
    · rcases quadLt_iff.mp h with ⟨_, _, _, _, _, _, _, hlocy, _⟩
      have := hpos_of_loc y (by simp [hlocy]); linarith
    · rcases quadLt_iff.mp h with ⟨_, _, _, _, _, _, hlocx, _, _⟩
      have := hneg_of_loc x (by simp [hlocx]); linarith
  · intro x hx y hy hxy
    have hx2 := (Finset.mem_sdiff.mp hx).1
    simp only [S₂, Lpos, Finset.mem_erase, Finset.mem_filter] at hx2
    simp only [S₁, U, Finset.mem_erase, mem_upperHalfSet_iff] at hy
    have hneg_x : orient l r x < 0 := by
      have hlr : l ≠ r := fun h ↦ hx2.2.1 (lexLe_antisymm (h ▸ le_rightmost hP hx2.2.2.1)
        (leftmost_le hP hx2.2.2.1))
      have hle : orient l r x ≤ 0 := by rw [orient_swap_ab] at hx2; linarith [hx2.2.2.2]
      exact lt_of_le_of_ne hle
        (hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP) hx2.2.2.1 hlr
          hx2.2.1.symm hx2.1.symm)
    have hge_y : 0 ≤ orient l r y := hy.2.2.2
    rcases doubleQuadLt_iff.mp hxy with h | h
    · rcases quadLt_iff.mp h with ⟨_, _, _, _, _, _, hlocx, _, _⟩
      have := hpos_of_loc x (by simp [hlocx]); linarith
    · rcases quadLt_iff.mp h with ⟨_, _, _, _, _, _, _, hlocy, _⟩
      have := hneg_of_loc y (by simp [hlocy]); linarith

end Papers.arxiv_2505_01194
