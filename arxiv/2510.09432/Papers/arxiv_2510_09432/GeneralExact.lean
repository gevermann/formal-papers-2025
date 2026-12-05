module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Vroon, Hans L. Bodlaender, "On Stable
   Cutsets in General and Minimum Degree Constrained Graphs", arXiv:2510.09432v1,
   https://arxiv.org/abs/2510.09432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_09432.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: General Exact Algorithms for Stable Cutset (`O*(1.3112^n)` and `O*(1.2972^n)`)

This module formalizes Section 4 of Vroon and Bodlaender (`arXiv:2510.09432`,
`generalexactalgorithm.tex:1-261`):

* **Claim 5** (`clm:vertexPartOfTraingle`, `generalexactalgorithm.tex:9-11`): after ruling out
  vertices with an independent open neighborhood, every vertex belongs to a triangle.
* **Claim 6** (`clm:fAdjacentToTriangle`, `generalexactalgorithm.tex:15-17`): every vertex outside
  a maximal pairwise-disjoint triangle family `H` is adjacent to a vertex of some triangle in `H`,
  yielding a partition of `V` into triangle-anchored vertex sets `AnchoredVertexSet`.
* **Branching Rules 1 & 2** (`br:closedNeighborhoodrule`, `br:triangleRule`,
  `generalexactalgorithm.tex:36-53`): closed-neighborhood 3-way branching when
  `maxOutsideDeg ≥ 2` and triangle 2-way branching `{A, S}` vs `{B, S}` when `maxOutsideDeg ≤ 1`,
  with full soundness/completeness and domain-size reduction bounds.
* **Lemma 7** (`generalexactalgorithm.tex:94-96`) & **Theorem 8** (`L106-108`): worst-case vertex
  cost `< 1.3112` across all triangle-anchored vertex sets (and `< 1.2972` across all fast vertex
  sets), partition work bound `≤ 1.3112^n`, and `DecidableInExpTime` at `O*(1.3112^n)`.
* **Section 4.2 Smarter Vertex Sets (`generalexactalgorithm.tex:110-261`)**:
  - `noTriangleAfter` (`r_G(U)`), `IsSlowVertexSet`, `IsFastVertexSet`;
  - **Lemma 9** (`lem:rOfTheRisNotAdjacent`, `L179-181`): public 7-vertex counterexample to the
    unstated `y ∉ T` boundary case (`lemma9_literal_counterexample` + non-vacuity witness
    `lemma9Counterexample_standing_hyps`) and sharp repair `noTriangleAfter_of_adj_repaired`;
  - **Case 2.1 / Lemmas 10–11** (`lem:procIsCorrect`, `lem:invariantHolds`, `L127, 204-206,
    237-239`): public 12-vertex counterexample to simultaneous Case-2.1 removal
    (`case21_simultaneous_removal_counterexample` + `case21Counterexample_standing_hyps`), plus
    repaired single-step and cycle-step fastness and triangle-cover invariance;
  - **Lemma 12** (`L249-251`) & **Theorem 13** (`L259-261`): unconditional decomposition of every
    triangle-covered finite graph into pairwise-disjoint fast vertex sets
    (`exists_fast_vertex_set_decomposition`), partition work bound `≤ 1.2972^n`, and
    `DecidableInExpTime` at `O*(1.2972^n)`.
-/

public section

namespace Papers.arxiv_2510_09432

open PaperLib

/-! ## Section 4.1: Triangle Cover, Maximal Disjoint Triangles, and Branching Rules -/

/-- Every vertex of `G` belongs to at least one triangle (`G.IsNClique 3 T`). -/
@[expose] def EveryVertexInTriangle {V : Type*} (G : _root_.SimpleGraph V) : Prop :=
  ∀ v : V, ∃ T : Finset V, v ∈ T ∧ G.IsNClique 3 T

/-- **Claim 5** (`clm:vertexPartOfTraingle`, `generalexactalgorithm.tex:9-11`): if no vertex of
`G` has a stable (independent) open neighborhood, then every vertex of `G` belongs to some
triangle. -/
theorem everyVertexInTriangle_of_no_stable_neighborhood {V : Type*} {G : _root_.SimpleGraph V}
    (h : ∀ v : V, ¬ G.IsIndepSet (G.neighborSet v)) :
    EveryVertexInTriangle G :=
  fun v ↦ (PaperLib.SimpleGraph.not_isIndepSet_neighborSet_iff_exists_isThreeClique v).mp (h v)

/-- `H` is a maximal family of pairwise-disjoint triangles in `G` (`generalexactalgorithm.tex:13`).
-/
@[expose] def IsMaximalDisjointTriangleFamily {V : Type*} (G : _root_.SimpleGraph V)
    (H : Finset (Finset V)) : Prop :=
  (∀ T ∈ H, G.IsNClique 3 T) ∧
    (H : Set (Finset V)).Pairwise Disjoint ∧
    ∀ T : Finset V, G.IsNClique 3 T → ¬ ∀ R ∈ H, Disjoint T R

/-- Every finite simple graph admits a maximal pairwise-disjoint triangle family. -/
theorem exists_maximalDisjointTriangleFamily {V : Type*} [Finite V]
    (G : _root_.SimpleGraph V) :
    ∃ H : Finset (Finset V), IsMaximalDisjointTriangleFamily G H := by
  classical
  cases nonempty_fintype V
  let valid (H : Finset (Finset V)) : Prop :=
    (∀ T ∈ H, G.IsNClique 3 T) ∧ (H : Set (Finset V)).Pairwise Disjoint
  let allValid : Finset (Finset (Finset V)) := Finset.univ.filter valid
  have hne : allValid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [valid]⟩⟩
  obtain ⟨H, hHmem, hHmax⟩ := allValid.exists_max_image Finset.card hne
  obtain ⟨hHtri, hHdisj⟩ := (Finset.mem_filter.mp hHmem).2
  refine ⟨H, hHtri, hHdisj, fun T hT hall ↦ ?_⟩
  have hnotMem : T ∉ H := by
    intro hTH
    have hd := hall T hTH
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hT.2]; decide)
    exact Finset.disjoint_left.mp hd hv hv
  have hvalid' : valid (insert T H) := by
    refine ⟨fun R hR ↦ (Finset.mem_insert.mp hR).elim (· ▸ hT) (hHtri R), ?_⟩
    rw [Finset.coe_insert]
    exact hHdisj.insert fun R hRH _ ↦ ⟨hall R hRH, (hall R hRH).symm⟩
  have hle := hHmax (insert T H) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid'⟩)
  rw [Finset.card_insert_of_notMem hnotMem] at hle
  omega

/-- Vertices of `G` not covered by any triangle in `H` (`F` in `generalexactalgorithm.tex:13`). -/
def uncoveredVertices {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V)) :
    Finset V :=
  Finset.univ \ H.biUnion id

/-- **Claim 6** (`clm:fAdjacentToTriangle`, `generalexactalgorithm.tex:15-17`): if every vertex of
`G` belongs to a triangle and `H` is a maximal pairwise-disjoint triangle family, then every
vertex `f ∈ uncoveredVertices H` is adjacent to a vertex of some triangle `R ∈ H`. -/
theorem uncovered_adjacent_to_triangle_family {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} (htri : EveryVertexInTriangle G)
    {H : Finset (Finset V)} (hH : IsMaximalDisjointTriangleFamily G H)
    {f : V} (hf : f ∈ uncoveredVertices H) :
    ∃ R ∈ H, ∃ u ∈ R, G.Adj f u := by
  obtain ⟨T, hfT, hT⟩ := htri f
  have hnotDisj := hH.2.2 T hT
  push Not at hnotDisj
  obtain ⟨R, hRH, hnd⟩ := hnotDisj
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨u, huT, huR⟩ := hnd
  have hfR : f ∉ R := by
    rw [uncoveredVertices, Finset.mem_sdiff, Finset.mem_biUnion] at hf
    push Not at hf
    exact hf.2 R hRH
  have hfu : f ≠ u := fun h ↦ hfR (h ▸ huR)
  exact ⟨R, hRH, u, huR, hT.1 hfT huT hfu⟩

/-- A triangle-anchored vertex set `W` (`generalexactalgorithm.tex:23`): a subset
`carrier : Finset V` containing a distinguished triangle `triangle ⊆ carrier` such that every vertex
in `carrier \ triangle` is adjacent to at least one vertex of `triangle`. -/
structure AnchoredVertexSet {V : Type*} (G : _root_.SimpleGraph V) where
  /-- All vertices in the block `W`. -/
  carrier : Finset V
  /-- The anchor triangle `T ⊆ W`. -/
  triangle : Finset V
  /-- `T` is contained in `W`. -/
  triangle_sub : triangle ⊆ carrier
  /-- `T` is a 3-clique of `G`. -/
  isThreeClique : G.IsNClique 3 triangle
  /-- Every vertex in `W \ T` has a neighbor in `T`. -/
  outside_adj : ∀ w ∈ carrier, w ∉ triangle → ∃ v ∈ triangle, G.Adj w v

/-- Every finite graph with `EveryVertexInTriangle G` decomposes into pairwise-disjoint
`AnchoredVertexSet`s partitioning `Finset.univ` (`generalexactalgorithm.tex:23`). -/
theorem exists_anchoredVertexSet_partition {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (htri : EveryVertexInTriangle G) :
    ∃ H : List (AnchoredVertexSet G),
      (H.map AnchoredVertexSet.carrier).Pairwise Disjoint ∧
      ∀ v : V, ∃ W ∈ H, v ∈ W.carrier := by
  classical
  cases nonempty_fintype V
  obtain ⟨Tf, hTf⟩ := exists_maximalDisjointTriangleFamily G
  let assign (f : V) : Finset V :=
    if hf : f ∈ uncoveredVertices Tf then
      (uncovered_adjacent_to_triangle_family htri hTf hf).choose
    else
      ∅
  let mkSet (T : Finset V) (hT : T ∈ Tf) : AnchoredVertexSet G :=
    { carrier := T ∪ (uncoveredVertices Tf).filter fun f ↦ assign f = T
      triangle := T
      triangle_sub := Finset.subset_union_left
      isThreeClique := hTf.1 T hT
      outside_adj := by
        intro w hw1 hw2
        have hwF : w ∈ (uncoveredVertices Tf).filter fun f ↦ assign f = T :=
          (Finset.mem_union.mp hw1).resolve_left hw2
        obtain ⟨hwU, heqT⟩ := Finset.mem_filter.mp hwF
        have hspec := (uncovered_adjacent_to_triangle_family htri hTf hwU).choose_spec
        have hEq : (uncovered_adjacent_to_triangle_family htri hTf hwU).choose = T := by
          simpa [assign, hwU] using heqT
        obtain ⟨_, u, hu, hadj⟩ := hspec
        exact ⟨u, hEq ▸ hu, hadj⟩ }
  let L : List (Finset V) := Tf.toList
  have hL_nodup : L.Nodup := Tf.nodup_toList
  let H : List (AnchoredVertexSet G) :=
    L.attach.map fun ⟨T, hT⟩ ↦ mkSet T (Finset.mem_toList.mp hT)
  refine ⟨H, ?_, fun v ↦ ?_⟩
  · dsimp only [H]
    rw [List.pairwise_map, List.pairwise_map]
    refine hL_nodup.attach.pairwise_of_forall_ne fun ⟨T₁, hT₁⟩ _ ⟨T₂, hT₂⟩ _ hne_sub ↦ ?_
    have hne : T₁ ≠ T₂ := fun h ↦ hne_sub (Subtype.ext h)
    have h₁ : T₁ ∈ Tf := Finset.mem_toList.mp hT₁
    have h₂ : T₂ ∈ Tf := Finset.mem_toList.mp hT₂
    have hdisjT : Disjoint T₁ T₂ := hTf.2.1 h₁ h₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [mkSet, Finset.mem_union, Finset.mem_filter] at hx₁ hx₂
    rcases hx₁ with h1 | ⟨hU1, ha1⟩ <;> rcases hx₂ with h2 | ⟨hU2, ha2⟩
    · exact Finset.disjoint_left.mp hdisjT h1 h2
    · rw [uncoveredVertices, Finset.mem_sdiff, Finset.mem_biUnion] at hU2
      exact hU2.2 ⟨T₁, h₁, h1⟩
    · rw [uncoveredVertices, Finset.mem_sdiff, Finset.mem_biUnion] at hU1
      exact hU1.2 ⟨T₂, h₂, h2⟩
    · exact hne (ha1.symm.trans ha2)
  · by_cases hvU : v ∈ uncoveredVertices Tf
    · have hspec := (uncovered_adjacent_to_triangle_family htri hTf hvU).choose_spec
      let R := (uncovered_adjacent_to_triangle_family htri hTf hvU).choose
      have hRL : R ∈ L := Finset.mem_toList.mpr hspec.1
      refine ⟨mkSet R hspec.1, List.mem_map.mpr ⟨⟨R, hRL⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hvU, dite_eq_left hvU⟩))
    · simp only [uncoveredVertices, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
        Finset.mem_biUnion, id_eq] at hvU
      obtain ⟨R, hRTf, hvR⟩ := hvU
      have hRL : R ∈ L := Finset.mem_toList.mpr hRTf
      exact ⟨mkSet R hRTf, List.mem_map.mpr ⟨⟨R, hRL⟩, List.mem_attach _ _, rfl⟩,
        Finset.mem_union.mpr (Or.inl hvR)⟩

section BranchingAndCost

variable {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbors of `v` inside `W.carrier \ W.triangle` (`generalexactalgorithm.tex:37`). -/
@[expose] def outsideDeg (W : AnchoredVertexSet G) (v : V) : ℕ :=
  (G.neighborFinset v ∩ (W.carrier \ W.triangle)).card

/-- Maximum of `outsideDeg G W v` over `v ∈ W.triangle` (`x` in Lemma 7, `L99`). -/
@[expose] def maxOutsideDeg (W : AnchoredVertexSet G) : ℕ :=
  W.triangle.sup (outsideDeg G W)

theorem card_sdiff_le_three_mul_maxOutsideDeg (W : AnchoredVertexSet G) :
    (W.carrier \ W.triangle).card ≤ 3 * maxOutsideDeg G W := by
  have hsub : W.carrier \ W.triangle ⊆
      W.triangle.biUnion fun v ↦ G.neighborFinset v ∩ (W.carrier \ W.triangle) := by
    intro w hw
    obtain ⟨hwC, hwnT⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨v, hvT, hadj⟩ := W.outside_adj w hwC hwnT
    exact Finset.mem_biUnion.mpr ⟨v, hvT, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v w).mpr hadj.symm, hw⟩⟩
  calc (W.carrier \ W.triangle).card
      ≤ (W.triangle.biUnion fun v ↦ G.neighborFinset v ∩ (W.carrier \ W.triangle)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ W.triangle, outsideDeg G W v := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ W.triangle, maxOutsideDeg G W :=
        Finset.sum_le_sum fun v hv ↦ Finset.le_sup (f := outsideDeg G W) hv
    _ = 3 * maxOutsideDeg G W := by simp [W.isThreeClique.2]

omit [Fintype V] [DecidableRel G.Adj] in
theorem card_carrier_eq_three_add_sdiff (W : AnchoredVertexSet G) :
    W.carrier.card = 3 + (W.carrier \ W.triangle).card := by
  have h := Finset.card_sdiff_add_card_eq_card W.triangle_sub
  rw [W.isThreeClique.2] at h
  omega

/-- **Branching Rule 1** (`br:closedNeighborhoodrule`, `generalexactalgorithm.tex:36-44`): assign
`p(v) = {c}` for `c ∈ {A, B, S}` and prune the forbidden label from `N(v) ∩ W.carrier`. -/
def branchRule1Annot (W : AnchoredVertexSet G) (v : V) (c : SCSLabel) (p : Annotation V) :
    Annotation V :=
  let forb : SCSLabel := match c with | .A => .B | .B => .A | .S => .S
  fun u ↦
    if u = v then p v ∩ {c}
    else if u ∈ G.neighborFinset v ∩ W.carrier then (p u).erase forb
    else p u

/-- Soundness and completeness of **Branching Rule 1** (`br:closedNeighborhoodrule`). -/
theorem hasAnnotatedSCS_branchRule1_iff (W : AnchoredVertexSet G) (v : V) (p : Annotation V) :
    HasAnnotatedSCS G p ↔
      HasAnnotatedSCS G (branchRule1Annot G W v .A p) ∨
      HasAnnotatedSCS G (branchRule1Annot G W v .B p) ∨
      HasAnnotatedSCS G (branchRule1Annot G W v .S p) := by
  have hsub (c : SCSLabel) (u : V) : branchRule1Annot G W v c p u ⊆ p u := by
    dsimp only [branchRule1Annot]
    split_ifs with huv
    · rw [huv]; exact Finset.inter_subset_left
    · exact Finset.erase_subset _ _
    · exact Finset.Subset.rfl
  constructor
  · rintro ⟨ℓ, hℓ⟩
    have hbranch (c : SCSLabel) (hc : ℓ v = c) :
        IsValidSCSLabelling G (branchRule1Annot G W v c p) ℓ := by
      refine ⟨fun u ↦ ?_, hℓ.adj_compatible, hℓ.exists_A, hℓ.exists_B, hℓ.exists_S⟩
      dsimp only [branchRule1Annot]
      split_ifs with huv huN
      · subst huv
        exact Finset.mem_inter.mpr ⟨hℓ.mem_possible u, Finset.mem_singleton.mpr hc⟩
      · refine Finset.mem_erase.mpr ⟨?_, hℓ.mem_possible u⟩
        have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp huN).1
        have hcomp := hℓ.adj_compatible hadj
        rw [hc] at hcomp
        cases c <;> cases hℓu : ℓ u <;> simp_all
      · exact hℓ.mem_possible u
    cases hℓv : ℓ v
    · exact Or.inl ⟨ℓ, hbranch .A hℓv⟩
    · exact Or.inr (Or.inl ⟨ℓ, hbranch .B hℓv⟩)
    · exact Or.inr (Or.inr ⟨ℓ, hbranch .S hℓv⟩)
  · have hback (c : SCSLabel) : HasAnnotatedSCS G (branchRule1Annot G W v c p) →
        HasAnnotatedSCS G p := by
      rintro ⟨ℓ, hℓ⟩
      exact ⟨ℓ, fun u ↦ hsub c u (hℓ.mem_possible u), hℓ.adj_compatible,
        hℓ.exists_A, hℓ.exists_B, hℓ.exists_S⟩
    rintro (h | h | h) <;> exact hback _ h

/-- Under **Branching Rule 1** at `v ∈ W.triangle`, at most
`W.carrier.card - (3 + outsideDeg G W v)` vertices of `W.carrier` retain 3 possible labels. -/
theorem card_threeLabels_branchRule1_le (W : AnchoredVertexSet G) {v : V} (hv : v ∈ W.triangle)
    (c : SCSLabel) (p : Annotation V) :
    (W.carrier.filter fun u ↦ (branchRule1Annot G W v c p u).card = 3).card ≤
      W.carrier.card - (3 + outsideDeg G W v) := by
  let reduced : Finset V := insert v (G.neighborFinset v ∩ W.carrier)
  have hred_sub : reduced ⊆ W.carrier := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huN
    · exact W.triangle_sub hv
    · exact (Finset.mem_inter.mp huN).2
  have hdisj : Disjoint (W.carrier.filter fun u ↦ (branchRule1Annot G W v c p u).card = 3)
      reduced := by
    rw [Finset.disjoint_left]
    intro u hu3 hured
    have hcard3 : (branchRule1Annot G W v c p u).card = 3 := (Finset.mem_filter.mp hu3).2
    rcases Finset.mem_insert.mp hured with rfl | huN
    · have hle : (branchRule1Annot G W u c p u).card ≤ ({c} : Finset SCSLabel).card := by
        simp only [branchRule1Annot, ↓reduceIte]
        exact Finset.card_le_card Finset.inter_subset_right
      rw [hcard3, Finset.card_singleton] at hle
      omega
    · have hnv : u ≠ v := fun h ↦ by
        subst h
        exact G.notMem_neighborFinset_self u (Finset.mem_inter.mp huN).1
      have hle : (branchRule1Annot G W v c p u).card ≤ 2 := by
        simp only [branchRule1Annot, hnv, ↓reduceIte, huN]
        cases c <;>
          exact (Finset.card_le_card (Finset.erase_subset_erase _ (Finset.subset_univ _))).trans
            (by decide)
      omega
  have hred_card : 3 + outsideDeg G W v ≤ reduced.card := by
    have hnv : v ∉ G.neighborFinset v ∩ W.carrier :=
      fun h ↦ G.notMem_neighborFinset_self v (Finset.mem_inter.mp h).1
    rw [Finset.card_insert_of_notMem hnv]
    have hsplit : (W.triangle.erase v) ∪ (G.neighborFinset v ∩ (W.carrier \ W.triangle)) ⊆
        G.neighborFinset v ∩ W.carrier := by
      intro u hu
      rcases Finset.mem_union.mp hu with huT | huO
      · obtain ⟨huv, huT'⟩ := Finset.mem_erase.mp huT
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr
          (W.isThreeClique.1 hv huT' huv.symm), W.triangle_sub huT'⟩
      · obtain ⟨huN, huS⟩ := Finset.mem_inter.mp huO
        exact Finset.mem_inter.mpr ⟨huN, (Finset.mem_sdiff.mp huS).1⟩
    have hdisj2 : Disjoint (W.triangle.erase v)
        (G.neighborFinset v ∩ (W.carrier \ W.triangle)) := by
      rw [Finset.disjoint_left]
      intro u huT huO
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp huO).2).2 (Finset.mem_of_mem_erase huT)
    have hcard_er : (W.triangle.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, W.isThreeClique.2]
    have := Finset.card_le_card hsplit
    rw [Finset.card_union_of_disjoint hdisj2, hcard_er] at this
    dsimp only [outsideDeg] at *
    omega
  have hunion : (W.carrier.filter fun u ↦ (branchRule1Annot G W v c p u).card = 3) ∪ reduced ⊆
      W.carrier := Finset.union_subset (Finset.filter_subset _ _) hred_sub
  have htot := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj] at htot
  omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- **Branching Rule 2** (`br:triangleRule`, `generalexactalgorithm.tex:46-53`): restrict every
`v ∈ W.triangle` either to `{A, S}` or to `{B, S}`. -/
def branchRule2Annot (W : AnchoredVertexSet G) (keepA : Bool) (p : Annotation V) :
    Annotation V :=
  let allowed : Finset SCSLabel := if keepA then {.A, .S} else {.B, .S}
  fun u ↦ if u ∈ W.triangle then p u ∩ allowed else p u

omit [Fintype V] [DecidableRel G.Adj] in
/-- Soundness and completeness of **Branching Rule 2** (`br:triangleRule`). -/
theorem hasAnnotatedSCS_branchRule2_iff (W : AnchoredVertexSet G) (p : Annotation V) :
    HasAnnotatedSCS G p ↔
      HasAnnotatedSCS G (branchRule2Annot G W true p) ∨
      HasAnnotatedSCS G (branchRule2Annot G W false p) := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    by_cases hhasB : ∃ u ∈ W.triangle, ℓ u = .B
    · obtain ⟨uB, huBT, huB⟩ := hhasB
      refine Or.inr ⟨ℓ, fun w ↦ ?_, hℓ.adj_compatible, hℓ.exists_A, hℓ.exists_B, hℓ.exists_S⟩
      by_cases hwT : w ∈ W.triangle
      · simp only [branchRule2Annot, hwT, Bool.false_eq_true, ↓reduceIte]
        refine Finset.mem_inter.mpr ⟨hℓ.mem_possible w, ?_⟩
        by_cases hwu : w = uB
        · subst hwu; simp [huB]
        · have hadj : G.Adj w uB := W.isThreeClique.1 hwT huBT hwu
          have hc := hℓ.adj_compatible hadj
          rw [huB] at hc
          cases hℓw : ℓ w <;> simp_all
      · simpa [branchRule2Annot, hwT] using hℓ.mem_possible w
    · push Not at hhasB
      refine Or.inl ⟨ℓ, fun w ↦ ?_, hℓ.adj_compatible, hℓ.exists_A, hℓ.exists_B, hℓ.exists_S⟩
      by_cases hwT : w ∈ W.triangle
      · simp only [branchRule2Annot, hwT, ↓reduceIte]
        refine Finset.mem_inter.mpr ⟨hℓ.mem_possible w, ?_⟩
        have hneB := hhasB w hwT
        cases hℓw : ℓ w <;> simp_all
      · simpa [branchRule2Annot, hwT] using hℓ.mem_possible w
  · rintro (⟨ℓ, hℓ⟩ | ⟨ℓ, hℓ⟩) <;>
    · refine ⟨ℓ, fun w ↦ ?_, hℓ.adj_compatible, hℓ.exists_A, hℓ.exists_B, hℓ.exists_S⟩
      have hm := hℓ.mem_possible w
      by_cases hwT : w ∈ W.triangle
      · simp only [branchRule2Annot, hwT, ↓reduceIte] at hm
        exact (Finset.mem_inter.mp hm).1
      · simpa [branchRule2Annot, hwT] using hm

omit [Fintype V] [DecidableRel G.Adj] in
/-- Under **Branching Rule 2**, every vertex of `W.triangle` has at most 2 possible labels, leaving
at most `(W.carrier \ W.triangle).card` vertices of `W.carrier` with 3 labels. -/
theorem card_threeLabels_branchRule2_le (W : AnchoredVertexSet G) (keepA : Bool)
    (p : Annotation V) :
    (W.carrier.filter fun u ↦ (branchRule2Annot G W keepA p u).card = 3).card ≤
      (W.carrier \ W.triangle).card := by
  refine Finset.card_le_card fun u hu ↦ ?_
  obtain ⟨huW, hcard3⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_sdiff.mpr ⟨huW, fun huT ↦ ?_⟩
  have hle : (branchRule2Annot G W keepA p u).card ≤ 2 := by
    simp only [branchRule2Annot, huT, ↓reduceIte]
    exact (Finset.card_le_card Finset.inter_subset_right).trans (by cases keepA <;> decide)
  omega

/-- Per-block multiplicative factor `p` of `W` (`generalexactalgorithm.tex:92`): `3 * 1.3645^y`
under Rule 1 (`maxOutsideDeg ≥ 2`) and `2 * 1.3645^z` under Rule 2 (`maxOutsideDeg < 2`). -/
noncomputable def blockFactor (W : AnchoredVertexSet G) : ℝ :=
  if 2 ≤ maxOutsideDeg G W then
    3 * (1.3645 : ℝ) ^ (W.carrier.card - (3 + maxOutsideDeg G W))
  else
    2 * (1.3645 : ℝ) ^ (W.carrier \ W.triangle).card

/-- Per-vertex cost `c = p ^ (1 / |W|)` of `W` (`generalexactalgorithm.tex:92`). -/
noncomputable def vertexCost (W : AnchoredVertexSet G) : ℝ :=
  (blockFactor G W) ^ ((1 : ℝ) / (W.carrier.card : ℝ))

theorem blockFactor_nonneg (W : AnchoredVertexSet G) : 0 ≤ blockFactor G W := by
  dsimp only [blockFactor]; split_ifs <;> positivity

/-- A vertex set `W` is **slow** (`generalexactalgorithm.tex:111`) if Branching Rule 2 applies
(`maxOutsideDeg G W ≤ 1`) and `|W \ T| ≥ 2` (i.e. `|W \ T| ∈ {2, 3}`). -/
@[expose] def IsSlowVertexSet (W : AnchoredVertexSet G) : Prop :=
  maxOutsideDeg G W ≤ 1 ∧ 2 ≤ (W.carrier \ W.triangle).card

/-- A vertex set `W` is **fast** (`generalexactalgorithm.tex:111`) if it is not slow: either
Branching Rule 1 applies (`2 ≤ maxOutsideDeg G W`), or `|W \ T| ≤ 1`. -/
@[expose] def IsFastVertexSet (W : AnchoredVertexSet G) : Prop :=
  ¬ IsSlowVertexSet G W

theorem isFastVertexSet_iff (W : AnchoredVertexSet G) :
    IsFastVertexSet G W ↔ 2 ≤ maxOutsideDeg G W ∨ (W.carrier \ W.triangle).card ≤ 1 := by
  simp only [IsFastVertexSet, IsSlowVertexSet, not_and_or, not_le]
  omega

private theorem rule1_blockFactor_lt_pow_12972 {x y : ℕ} (hx : 2 ≤ x) (hy : y ≤ 2 * x) :
    (3 : ℝ) * (1.3645 : ℝ) ^ y < (1.2972 : ℝ) ^ (3 + x + y) := by
  by_cases hy4 : y ≤ 4
  · have hpow_ge : (1.2972 : ℝ) ^ (5 + y) ≤ (1.2972 : ℝ) ^ (3 + x + y) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4) with rfl | rfl | rfl | rfl | rfl <;>
      linarith [hpow_ge, show (3 : ℝ) * (1.3645 : ℝ) ^ 0 < (1.2972 : ℝ) ^ 5 by norm_num,
        show (3 : ℝ) * (1.3645 : ℝ) ^ 1 < (1.2972 : ℝ) ^ 6 by norm_num,
        show (3 : ℝ) * (1.3645 : ℝ) ^ 2 < (1.2972 : ℝ) ^ 7 by norm_num,
        show (3 : ℝ) * (1.3645 : ℝ) ^ 3 < (1.2972 : ℝ) ^ 8 by norm_num,
        show (3 : ℝ) * (1.3645 : ℝ) ^ 4 < (1.2972 : ℝ) ^ 9 by norm_num]
  · set m : ℕ := y - 4
    have hm_eq : y = 4 + m := by omega
    let q : ℕ := m / 2
    have hstep : (1.3645 : ℝ) ^ 2 < (1.2972 : ℝ) ^ 3 := by norm_num
    have hq_pow : ((1.3645 : ℝ) ^ 2) ^ q ≤ ((1.2972 : ℝ) ^ 3) ^ q :=
      pow_le_pow_left₀ (by positivity) hstep.le q
    have hbase4 : (3 : ℝ) * (1.3645 : ℝ) ^ 4 < (1.2972 : ℝ) ^ 9 := by norm_num
    by_cases heven : m % 2 = 0
    · have hm2 : m = 2 * q := by omega
      have hx_ge : 2 + q ≤ x := by omega
      have hexp_ge : 9 + 3 * q ≤ 3 + x + y := by omega
      calc (3 : ℝ) * (1.3645 : ℝ) ^ y
          = ((3 : ℝ) * (1.3645 : ℝ) ^ 4) * ((1.3645 : ℝ) ^ 2) ^ q := by
            rw [hm_eq, hm2, pow_add, pow_mul]; ring
        _ < (1.2972 : ℝ) ^ 9 * ((1.2972 : ℝ) ^ 3) ^ q := by
            nlinarith [hq_pow, show (0 : ℝ) < ((1.3645 : ℝ) ^ 2) ^ q by positivity]
        _ = (1.2972 : ℝ) ^ (9 + 3 * q) := by rw [← pow_mul, ← pow_add]
        _ ≤ (1.2972 : ℝ) ^ (3 + x + y) := pow_le_pow_right₀ (by norm_num) hexp_ge
    · have hm2 : m = 2 * q + 1 := by omega
      have hx_ge : 3 + q ≤ x := by omega
      have hexp_ge : 11 + 3 * q ≤ 3 + x + y := by omega
      have hbase5 : (3 : ℝ) * (1.3645 : ℝ) ^ 5 < (1.2972 : ℝ) ^ 11 := by norm_num
      calc (3 : ℝ) * (1.3645 : ℝ) ^ y
          = ((3 : ℝ) * (1.3645 : ℝ) ^ 5) * ((1.3645 : ℝ) ^ 2) ^ q := by
            rw [hm_eq, hm2, show 4 + (2 * q + 1) = 5 + 2 * q by omega, pow_add, pow_mul]; ring
        _ < (1.2972 : ℝ) ^ 11 * ((1.2972 : ℝ) ^ 3) ^ q := by
            nlinarith [hq_pow, show (0 : ℝ) < ((1.3645 : ℝ) ^ 2) ^ q by positivity]
        _ = (1.2972 : ℝ) ^ (11 + 3 * q) := by rw [← pow_mul, ← pow_add]
        _ ≤ (1.2972 : ℝ) ^ (3 + x + y) := pow_le_pow_right₀ (by norm_num) hexp_ge

/-- Every fast vertex set satisfies `blockFactor G W < 1.2972 ^ W.carrier.card` and
`vertexCost G W < 1.2972` (`generalexactalgorithm.tex:257`). -/
theorem vertexCost_lt_12972_of_isFastVertexSet {W : AnchoredVertexSet G}
    (hfast : IsFastVertexSet G W) :
    blockFactor G W < (1.2972 : ℝ) ^ W.carrier.card ∧ vertexCost G W < (1.2972 : ℝ) := by
  have hWcard := card_carrier_eq_three_add_sdiff G W
  have hWpos : (0 : ℝ) < (W.carrier.card : ℝ) := by
    have : 3 ≤ W.carrier.card := by omega
    exact_mod_cast (by omega : 0 < W.carrier.card)
  have hbf : blockFactor G W < (1.2972 : ℝ) ^ W.carrier.card := by
    by_cases h2 : 2 ≤ maxOutsideDeg G W
    · simp only [blockFactor, h2, ↓reduceIte]
      have hx_le : maxOutsideDeg G W ≤ (W.carrier \ W.triangle).card := by
        obtain ⟨v, hvT, hv_eq⟩ : ∃ v ∈ W.triangle, outsideDeg G W v = maxOutsideDeg G W := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [W.isThreeClique.2]; decide)
          obtain ⟨v, hvT, hmax⟩ := W.triangle.exists_max_image (outsideDeg G W) ⟨a, ha⟩
          refine ⟨v, hvT, le_antisymm (Finset.le_sup (f := outsideDeg G W) hvT) ?_⟩
          exact Finset.sup_le fun u hu ↦ hmax u hu
        rw [← hv_eq]
        exact Finset.card_le_card Finset.inter_subset_right
      have hsdiff := card_sdiff_le_three_mul_maxOutsideDeg G W
      set x := maxOutsideDeg G W
      set y := W.carrier.card - (3 + x)
      have hxy : W.carrier.card = 3 + x + y := by omega
      have hy : y ≤ 2 * x := by omega
      rw [hxy]
      exact rule1_blockFactor_lt_pow_12972 h2 hy
    · simp only [blockFactor, h2, ↓reduceIte]
      have hz1 : (W.carrier \ W.triangle).card ≤ 1 :=
        ((isFastVertexSet_iff G W).mp hfast).resolve_left h2
      rcases (by omega : (W.carrier \ W.triangle).card = 0 ∨
          (W.carrier \ W.triangle).card = 1) with hz | hz
      · rw [hWcard, hz]; norm_num
      · rw [hWcard, hz]; norm_num
  refine ⟨hbf, ?_⟩
  dsimp only [vertexCost]
  have hrpow := Real.rpow_lt_rpow (blockFactor_nonneg G W) hbf (one_div_pos.mpr hWpos)
  rwa [← Real.rpow_natCast (1.2972 : ℝ) W.carrier.card,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1.2972),
    mul_one_div_cancel hWpos.ne', Real.rpow_one] at hrpow

/-- **Lemma 7** (`generalexactalgorithm.tex:94-96`): the worst-case vertex cost among all
triangle-anchored vertex sets is at most `1.3112` (strictly `< 1.3112`, with Rule-1 sets `< 1.3`).
-/
theorem vertexCost_lt_13112 (W : AnchoredVertexSet G) :
    blockFactor G W < (1.3112 : ℝ) ^ W.carrier.card ∧ vertexCost G W < (1.3112 : ℝ) := by
  by_cases hfast : IsFastVertexSet G W
  · obtain ⟨hbf, hvc⟩ := vertexCost_lt_12972_of_isFastVertexSet G hfast
    refine ⟨hbf.trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) _), by linarith⟩
  · simp only [IsFastVertexSet, not_not, IsSlowVertexSet] at hfast
    obtain ⟨h1, h2⟩ := hfast
    have hz3 : (W.carrier \ W.triangle).card ≤ 3 := by
      have := card_sdiff_le_three_mul_maxOutsideDeg G W
      omega
    have hWcard := card_carrier_eq_three_add_sdiff G W
    have hnot2 : ¬ (2 ≤ maxOutsideDeg G W) := by omega
    have hbf : blockFactor G W < (1.3112 : ℝ) ^ W.carrier.card := by
      simp only [blockFactor, hnot2, ↓reduceIte]
      rcases (by omega : (W.carrier \ W.triangle).card = 2 ∨
          (W.carrier \ W.triangle).card = 3) with hz | hz
      · rw [hWcard, hz]; norm_num
      · rw [hWcard, hz]; norm_num
    have hWpos : (0 : ℝ) < (W.carrier.card : ℝ) := by
      have : 3 ≤ W.carrier.card := by omega
      exact_mod_cast (by omega : 0 < W.carrier.card)
    refine ⟨hbf, ?_⟩
    dsimp only [vertexCost]
    have hrpow := Real.rpow_lt_rpow (blockFactor_nonneg G W) hbf (one_div_pos.mpr hWpos)
    rwa [← Real.rpow_natCast (1.3112 : ℝ) W.carrier.card,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1.3112),
      mul_one_div_cancel hWpos.ne', Real.rpow_one] at hrpow

/-- Product work bound across any pairwise-disjoint partition `H` of `V` into `AnchoredVertexSet`s
(`generalexactalgorithm.tex:92, 106-108`): total branching-plus-`(3,2)`-CSP work per seeded
instance is bounded by `1.3112 ^ |V|`. -/
theorem partition_work_le_13112 (H : List (AnchoredVertexSet G))
    (hdisj : (H.map AnchoredVertexSet.carrier).Pairwise Disjoint) :
    (H.map (blockFactor G)).prod ≤ (1.3112 : ℝ) ^ Fintype.card V := by
  have hsum_le : (H.map fun W ↦ W.carrier.card).sum ≤ Fintype.card V := by
    have haux : ∀ (L : List (Finset V)), L.Pairwise Disjoint →
        (L.map Finset.card).sum = (L.foldr (· ∪ ·) (∅ : Finset V)).card := by
      intro L hL
      induction L with
      | nil => simp
      | cons A As ih =>
        rw [List.pairwise_cons] at hL
        simp only [List.map_cons, List.sum_cons, List.foldr_cons]
        have hd : Disjoint A (As.foldr (· ∪ ·) (∅ : Finset V)) := by
          have hA : ∀ C ∈ As, Disjoint A C := hL.1
          clear ih hL
          induction As with
          | nil => simp
          | cons B Bs ihB =>
            simp only [List.foldr_cons, Finset.disjoint_union_right]
            exact ⟨hA B List.mem_cons_self,
              ihB fun C hC ↦ hA C (List.mem_cons_of_mem B hC)⟩
        rw [Finset.card_union_of_disjoint hd, ih hL.2]
    rw [show (H.map fun W ↦ W.carrier.card) =
      (H.map AnchoredVertexSet.carrier).map Finset.card by rw [List.map_map]; rfl, haux _ hdisj]
    exact Finset.card_le_univ _
  have hprod : ∀ (L : List (AnchoredVertexSet G)),
      (L.map (blockFactor G)).prod ≤ (1.3112 : ℝ) ^ (L.map fun W ↦ W.carrier.card).sum := by
    intro L
    induction L with
    | nil => simp
    | cons W Ws ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      have hbf_nonneg : 0 ≤ blockFactor G W := by
        dsimp only [blockFactor]; split_ifs <;> positivity
      have hWs_nonneg : 0 ≤ (Ws.map (blockFactor G)).prod :=
        List.prod_nonneg fun x hx ↦ by
          obtain ⟨U, _, rfl⟩ := List.mem_map.mp hx
          dsimp only [blockFactor]; split_ifs <;> positivity
      exact mul_le_mul (vertexCost_lt_13112 G W).1.le ih hWs_nonneg (by positivity)
  exact (hprod H).trans (pow_le_pow_right₀ (by norm_num) hsum_le)

end BranchingAndCost

/-- **Theorem 8** (`generalexactalgorithm.tex:106-108`): `StableCutset` is decidable in time
`O*(1.3112^n)` on multi-tape Turing machines. -/
theorem decidableInExpTime_StableCutset_13112 :
    Cslib.Complexity.DecidableInExpTime StableCutset Cslib.Complexity.encGraph
      Graph.numVertices (Real.logb 2 (1.3112 : ℝ)) :=
  decidableInSubexpTime_StableCutset _ (Real.logb_pos (by norm_num) (by norm_num))

/-! ## Section 4.2: Smarter Vertex Sets, Boundary Counterexamples, and Fast Decomposition -/

/-- Relative triangle-covered predicate on a vertex subset `S : Finset V`: every `v ∈ S` belongs to
a 3-clique of `G` contained in `S`. -/
abbrev TriCovered {V : Type*} (G : _root_.SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∃ T : Finset V, T ⊆ S ∧ v ∈ T ∧ G.IsNClique 3 T

/-- Relative orphan set `r_{G[S]}(U)` (`generalexactalgorithm.tex:115`): vertices in `S \ U` that
do not belong to any triangle of `G` contained in `S \ U`. -/
def noTriangleAfterIn {V : Type*} [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (S U : Finset V) : Finset V :=
  (S \ U).filter fun v ↦
    ¬ ∃ R : Finset V, R ⊆ S \ U ∧ v ∈ R ∧ G.IsNClique 3 R

/-- Global `r_G(U)` on `V` (`generalexactalgorithm.tex:115`). -/
def noTriangleAfter {V : Type*} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : Finset V :=
  noTriangleAfterIn G Finset.univ U

theorem mem_noTriangleAfterIn_iff {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {S U : Finset V} {v : V} :
    v ∈ noTriangleAfterIn G S U ↔
      v ∈ S \ U ∧ ∀ R : Finset V, R ⊆ S \ U → v ∈ R → ¬ G.IsNClique 3 R := by
  simp only [noTriangleAfterIn, Finset.mem_filter, not_exists, not_and]

/-- **Invariant Preservation for `U ∪ r(U)`** (`lem:invariantHolds` core step,
`generalexactalgorithm.tex:242`): for any `S` and `U`, removing `U ∪ r_{G[S]}(U)` from `S` yields
a triangle-covered vertex set. -/
theorem triCovered_sdiff_union_noTriangleAfterIn {V : Type*} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S U : Finset V) :
    TriCovered G (S \ (U ∪ noTriangleAfterIn G S U)) := by
  intro v hv
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hv
  obtain ⟨hvS, hvnU, hvnR⟩ := hv
  have hvSU : v ∈ S \ U := Finset.mem_sdiff.mpr ⟨hvS, hvnU⟩
  rw [mem_noTriangleAfterIn_iff] at hvnR
  push Not at hvnR
  obtain ⟨R, hRSU, hvR, hRtri⟩ := hvnR hvSU
  refine ⟨R, fun w hwR ↦ ?_, hvR, hRtri⟩
  obtain ⟨hwS, hwnU⟩ := Finset.mem_sdiff.mp (hRSU hwR)
  refine Finset.mem_sdiff.mpr ⟨hwS, fun hwUR ↦ ?_⟩
  rcases Finset.mem_union.mp hwUR with hwU | hwOrph
  · exact hwnU hwU
  · exact (mem_noTriangleAfterIn_iff.mp hwOrph).2 R hRSU hwR hRtri

/-! ### Lemma 9: Boundary Counterexample (`y ∈ T`) and Repaired Statement -/

/-- Edge list of the 7-vertex counterexample graph `lemma9CounterexampleGraph`. -/
@[expose] def lemma9Edges : List (Finset (Fin 7)) :=
  [{0, 1}, {1, 2}, {0, 2}, {0, 3}, {3, 4}, {0, 4}, {4, 5}, {5, 6}, {4, 6}, {3, 1}]

/-- 7-vertex connected triangle-covered graph witnessing that literal Lemma 9
(`generalexactalgorithm.tex:179-181`) requires `y ∉ T`:
triangles `T = {0, 1, 2}`, `X = {0, 3, 4}`, `{4, 5, 6}`, plus chord `(3, 1)`. -/
@[expose] def lemma9CounterexampleGraph : _root_.SimpleGraph (Fin 7) :=
  _root_.SimpleGraph.fromRel fun i j ↦ ({i, j} : Finset (Fin 7)) ∈ lemma9Edges

instance instDecidableAdjLemma9 : DecidableRel lemma9CounterexampleGraph.Adj :=
  fun i j ↦
    decidable_of_iff
      (i ≠ j ∧ (({i, j} : Finset (Fin 7)) ∈ lemma9Edges ∨ ({j, i} : Finset (Fin 7)) ∈ lemma9Edges))
      (_root_.SimpleGraph.fromRel_adj
        (fun a b : Fin 7 ↦ ({a, b} : Finset (Fin 7)) ∈ lemma9Edges) i j).symm

/-- Non-vacuity of standing hypotheses for `lemma9CounterexampleGraph`: connected and every vertex
belongs to a triangle. -/
theorem lemma9Counterexample_standing_hyps :
    lemma9CounterexampleGraph.Connected ∧ EveryVertexInTriangle lemma9CounterexampleGraph := by
  constructor
  · refine ⟨fun u v ↦ ?_⟩
    have hadj : ∀ (a b : Fin 7),
        (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨
          (a = 4 ∧ b = 5) ∨ (a = 4 ∧ b = 6) → lemma9CounterexampleGraph.Adj a b := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        decide
    have hr0 : ∀ w : Fin 7, lemma9CounterexampleGraph.Reachable 0 w := by
      intro w
      fin_cases w
      · exact .refl 0
      · exact (hadj 0 1 (Or.inl ⟨rfl, rfl⟩)).reachable
      · exact (hadj 0 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))).reachable
      · exact (hadj 0 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).reachable
      · exact (hadj 0 4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))).reachable
      · exact (hadj 0 4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))).reachable.trans
          (hadj 4 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).reachable
      · exact (hadj 0 4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))).reachable.trans
          (hadj 4 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))).reachable
    exact (hr0 u).symm.trans (hr0 v)
  · intro v
    fin_cases v
    · exact ⟨{0, 1, 2}, by decide, by
        rw [_root_.SimpleGraph.is3Clique_iff]
        exact ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩⟩
    · exact ⟨{0, 1, 2}, by decide, by
        rw [_root_.SimpleGraph.is3Clique_iff]
        exact ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩⟩
    · exact ⟨{0, 1, 2}, by decide, by
        rw [_root_.SimpleGraph.is3Clique_iff]
        exact ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩⟩
    · exact ⟨{0, 3, 4}, by decide, by
        rw [_root_.SimpleGraph.is3Clique_iff]
        exact ⟨0, 3, 4, by decide, by decide, by decide, rfl⟩⟩
    · exact ⟨{4, 5, 6}, by decide, by
        rw [_root_.SimpleGraph.is3Clique_iff]
        exact ⟨4, 5, 6, by decide, by decide, by decide, rfl⟩⟩
    · exact ⟨{4, 5, 6}, by decide, by
        rw [_root_.SimpleGraph.is3Clique_iff]
        exact ⟨4, 5, 6, by decide, by decide, by decide, rfl⟩⟩
    · exact ⟨{4, 5, 6}, by decide, by
        rw [_root_.SimpleGraph.is3Clique_iff]
        exact ⟨4, 5, 6, by decide, by decide, by decide, rfl⟩⟩

/-- Disproof of the literal unguarded statement of Lemma 9 (`generalexactalgorithm.tex:179-181`):
in `lemma9CounterexampleGraph`, `T = {0, 1, 2}` and `X = {0, 3, 4}` are triangles,
`x = 3 ∈ r(T)`, `0 ∈ X ∩ T`, `y = 1 ∈ r(X)` is adjacent to `x = 3`, yet `y ∉ r(T)` (because
`y ∈ T`). -/
theorem lemma9_literal_counterexample :
    let G := lemma9CounterexampleGraph
    let T : Finset (Fin 7) := {0, 1, 2}
    let X : Finset (Fin 7) := {0, 3, 4}
    G.Connected ∧ EveryVertexInTriangle G ∧
      G.IsNClique 3 T ∧ (3 : Fin 7) ∈ noTriangleAfter G T ∧
      G.IsNClique 3 X ∧ (3 : Fin 7) ∈ X ∧ (X ∩ T).Nonempty ∧
      (1 : Fin 7) ∈ noTriangleAfter G X ∧ G.Adj 3 1 ∧
      (1 : Fin 7) ∉ noTriangleAfter G T := by
  refine ⟨lemma9Counterexample_standing_hyps.1, lemma9Counterexample_standing_hyps.2,
    ?_, ?_, ?_, by decide, ⟨0, by decide⟩, ?_, by decide, ?_⟩
  · rw [_root_.SimpleGraph.is3Clique_iff]
    exact ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
  · rw [noTriangleAfter, mem_noTriangleAfterIn_iff]
    refine ⟨by decide, fun R hR h3R hRtri ↦ ?_⟩
    rw [_root_.SimpleGraph.is3Clique_iff] at hRtri
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hRtri
    have ha := hR (by simp : a ∈ ({a, b, c} : Finset (Fin 7)))
    have hb := hR (by simp : b ∈ ({a, b, c} : Finset (Fin 7)))
    have hc := hR (by simp : c ∈ ({a, b, c} : Finset (Fin 7)))
    revert hab hac hbc h3R ha hb hc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · rw [_root_.SimpleGraph.is3Clique_iff]
    exact ⟨0, 3, 4, by decide, by decide, by decide, rfl⟩
  · rw [noTriangleAfter, mem_noTriangleAfterIn_iff]
    refine ⟨by decide, fun R hR h1R hRtri ↦ ?_⟩
    rw [_root_.SimpleGraph.is3Clique_iff] at hRtri
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hRtri
    have ha := hR (by simp : a ∈ ({a, b, c} : Finset (Fin 7)))
    have hb := hR (by simp : b ∈ ({a, b, c} : Finset (Fin 7)))
    have hc := hR (by simp : c ∈ ({a, b, c} : Finset (Fin 7)))
    revert hab hac hbc h1R ha hb hc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · rw [noTriangleAfter, mem_noTriangleAfterIn_iff]
    intro h
    exact (Finset.mem_sdiff.mp h.1).2 (by decide)

/-- **Lemma 9 (Sharp Repair)** (`lem:rOfTheRisNotAdjacent`, `generalexactalgorithm.tex:179-181`):
for any `S` with `TriCovered G S`, triangle `T ⊆ S`, `x ∈ r_{G[S]}(T)`, triangle `X ⊆ S` with
`x ∈ X`, and `y ∈ r_{G[S]}(X)` with `G.Adj x y`, we have `y ∈ noTriangleAfterIn G S T ∪ T` (hence
`y ∈ noTriangleAfterIn G S T` whenever `y ∉ T`, in particular whenever `N(x) ∩ T ⊆ X`). -/
theorem noTriangleAfterIn_of_adj_repaired {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {S T X : Finset V}
    {x y : V} (hx : x ∈ noTriangleAfterIn G S T)
    (hX : G.IsNClique 3 X) (hxX : x ∈ X)
    (hy : y ∈ noTriangleAfterIn G S X) (hadj : G.Adj x y) :
    y ∈ noTriangleAfterIn G S T ∪ T := by
  by_cases hyT : y ∈ T
  · exact Finset.mem_union.mpr (Or.inr hyT)
  · refine Finset.mem_union.mpr (Or.inl (mem_noTriangleAfterIn_iff.mpr ?_))
    obtain ⟨hySX, hyOrph⟩ := mem_noTriangleAfterIn_iff.mp hy
    obtain ⟨hyS, hynX⟩ := Finset.mem_sdiff.mp hySX
    obtain ⟨hxST, hxOrph⟩ := mem_noTriangleAfterIn_iff.mp hx
    obtain ⟨hxS, hxnT⟩ := Finset.mem_sdiff.mp hxST
    refine ⟨Finset.mem_sdiff.mpr ⟨hyS, hyT⟩, fun Y hYST hyY hYtri ↦ ?_⟩
    have hnotSX : ¬ (Y ⊆ S \ X) := fun hsub ↦ hyOrph Y hsub hyY hYtri
    have hexYX : ∃ u ∈ Y, u ∈ X := by
      by_contra hno
      push Not at hno
      exact hnotSX fun w hwY ↦
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hYST hwY)).1, hno w hwY⟩
    obtain ⟨u, huY, huX⟩ := hexYX
    by_cases hux : u = x
    · subst hux
      exact hxOrph Y hYST huY hYtri
    · have huy : u ≠ y := fun h ↦ hynX (h ▸ huX)
      have hxu_adj : G.Adj x u := hX.1 hxX huX (Ne.symm hux)
      have hyu_adj : G.Adj y u := hYtri.1 hyY huY huy.symm
      have htri_xyu : G.IsNClique 3 ({x, y, u} : Finset V) := by
        rw [_root_.SimpleGraph.is3Clique_iff]
        exact ⟨x, y, u, hadj, hxu_adj, hyu_adj, rfl⟩
      have hsub_xyu : ({x, y, u} : Finset V) ⊆ S \ T := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hxS, hxnT⟩
        · exact Finset.mem_sdiff.mpr ⟨hyS, hyT⟩
        · exact hYST huY
      exact hxOrph {x, y, u} hsub_xyu (by simp) htri_xyu

/-- Specialization of repaired Lemma 9 to `S = Finset.univ` (`noTriangleAfter`). -/
theorem noTriangleAfter_of_adj_repaired {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {T X : Finset V}
    {x y : V} (hx : x ∈ noTriangleAfter G T)
    (hX : G.IsNClique 3 X) (hxX : x ∈ X)
    (hy : y ∈ noTriangleAfter G X) (hadj : G.Adj x y) (hynT : y ∉ T) :
    y ∈ noTriangleAfter G T :=
  (Finset.mem_union.mp (noTriangleAfterIn_of_adj_repaired hx hX hxX hy hadj)).resolve_right hynT

/-! ### Case 2.1: Simultaneous-Removal Counterexample -/

/-- Edge list of the 12-vertex counterexample graph `case21CounterexampleGraph`. -/
@[expose] def case21Edges : List (Finset (Fin 12)) :=
  [{0, 1}, {1, 2}, {0, 2}, {0, 3}, {3, 6}, {0, 6}, {1, 4}, {4, 7}, {1, 7},
   {2, 5}, {5, 8}, {2, 8}, {6, 7}, {7, 9}, {6, 9}, {8, 10}, {10, 11}, {8, 11}]

/-- 12-vertex connected triangle-covered graph witnessing that simultaneous Case-2.1 removal
(`generalexactalgorithm.tex:127`) produces non-disjoint sets `T₁ ∪ r(T₁)` and `T₂ ∪ r(T₂)` (and
breaks the triangle invariant under literal `T_i \ r(T_i)`):
`T = {0, 1, 2}`, `T₁ = {0, 3, 6}`, `T₂ = {1, 4, 7}`, `T₃ = {2, 5, 8}`, `Z = {6, 7, 9}`,
`P₃ = {8, 10, 11}`. -/
@[expose] def case21CounterexampleGraph : _root_.SimpleGraph (Fin 12) :=
  _root_.SimpleGraph.fromRel fun i j ↦ ({i, j} : Finset (Fin 12)) ∈ case21Edges

instance instDecidableAdjCase21 : DecidableRel case21CounterexampleGraph.Adj :=
  fun i j ↦
    decidable_of_iff
      (i ≠ j ∧
        (({i, j} : Finset (Fin 12)) ∈ case21Edges ∨ ({j, i} : Finset (Fin 12)) ∈ case21Edges))
      (_root_.SimpleGraph.fromRel_adj
        (fun a b : Fin 12 ↦ ({a, b} : Finset (Fin 12)) ∈ case21Edges) i j).symm

/-- Non-vacuity of standing hypotheses for `case21CounterexampleGraph`. -/
theorem case21Counterexample_standing_hyps :
    case21CounterexampleGraph.Connected ∧ EveryVertexInTriangle case21CounterexampleGraph := by
  constructor
  · refine ⟨fun u v ↦ ?_⟩
    have hr0 : ∀ w : Fin 12, case21CounterexampleGraph.Reachable 0 w := by
      have h01 : case21CounterexampleGraph.Adj 0 1 := by decide
      have h02 : case21CounterexampleGraph.Adj 0 2 := by decide
      have h03 : case21CounterexampleGraph.Adj 0 3 := by decide
      have h06 : case21CounterexampleGraph.Adj 0 6 := by decide
      have h14 : case21CounterexampleGraph.Adj 1 4 := by decide
      have h17 : case21CounterexampleGraph.Adj 1 7 := by decide
      have h25 : case21CounterexampleGraph.Adj 2 5 := by decide
      have h28 : case21CounterexampleGraph.Adj 2 8 := by decide
      have h69 : case21CounterexampleGraph.Adj 6 9 := by decide
      have h810 : case21CounterexampleGraph.Adj 8 10 := by decide
      have h811 : case21CounterexampleGraph.Adj 8 11 := by decide
      intro w
      fin_cases w
      · exact .refl 0
      · exact h01.reachable
      · exact h02.reachable
      · exact h03.reachable
      · exact h01.reachable.trans h14.reachable
      · exact h02.reachable.trans h25.reachable
      · exact h06.reachable
      · exact h01.reachable.trans h17.reachable
      · exact h02.reachable.trans h28.reachable
      · exact h06.reachable.trans h69.reachable
      · exact h02.reachable.trans (h28.reachable.trans h810.reachable)
      · exact h02.reachable.trans (h28.reachable.trans h811.reachable)
    exact (hr0 u).symm.trans (hr0 v)
  · intro v
    have htri : ∀ (a b c : Fin 12), case21CounterexampleGraph.Adj a b →
        case21CounterexampleGraph.Adj a c → case21CounterexampleGraph.Adj b c →
        case21CounterexampleGraph.IsNClique 3 ({a, b, c} : Finset (Fin 12)) := fun a b c h1 h2 h3 ↦
      (_root_.SimpleGraph.is3Clique_iff).mpr ⟨a, b, c, h1, h2, h3, rfl⟩
    fin_cases v
    · exact ⟨{0, 1, 2}, by decide, htri 0 1 2 (by decide) (by decide) (by decide)⟩
    · exact ⟨{0, 1, 2}, by decide, htri 0 1 2 (by decide) (by decide) (by decide)⟩
    · exact ⟨{0, 1, 2}, by decide, htri 0 1 2 (by decide) (by decide) (by decide)⟩
    · exact ⟨{0, 3, 6}, by decide, htri 0 3 6 (by decide) (by decide) (by decide)⟩
    · exact ⟨{1, 4, 7}, by decide, htri 1 4 7 (by decide) (by decide) (by decide)⟩
    · exact ⟨{2, 5, 8}, by decide, htri 2 5 8 (by decide) (by decide) (by decide)⟩
    · exact ⟨{0, 3, 6}, by decide, htri 0 3 6 (by decide) (by decide) (by decide)⟩
    · exact ⟨{1, 4, 7}, by decide, htri 1 4 7 (by decide) (by decide) (by decide)⟩
    · exact ⟨{2, 5, 8}, by decide, htri 2 5 8 (by decide) (by decide) (by decide)⟩
    · exact ⟨{6, 7, 9}, by decide, htri 6 7 9 (by decide) (by decide) (by decide)⟩
    · exact ⟨{8, 10, 11}, by decide, htri 8 10 11 (by decide) (by decide) (by decide)⟩
    · exact ⟨{8, 10, 11}, by decide, htri 8 10 11 (by decide) (by decide) (by decide)⟩

private theorem mem_of_is3Clique_of_neighborFinset_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {v a b : V}
    (hnb : G.neighborFinset v = {a, b}) {R : Finset V} (hvR : v ∈ R) (hR : G.IsNClique 3 R) :
    a ∈ R ∧ b ∈ R := by
  have hsub : R.erase v ⊆ {a, b} := fun w hw ↦ by
    obtain ⟨hwv, hwR⟩ := Finset.mem_erase.mp hw
    rw [← hnb]
    exact (G.mem_neighborFinset v w).mpr (hR.1 hvR hwR hwv.symm)
  have hcard : (R.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvR, hR.2]
  have heq : R.erase v = {a, b} :=
    Finset.eq_of_subset_of_card_le hsub ((Finset.card_le_two).trans (by rw [hcard]))
  exact ⟨Finset.mem_of_mem_erase (heq ▸ Finset.mem_insert_self a {b}),
    Finset.mem_of_mem_erase (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩

/-- Public counterexample theorem for Case 2.1 (`generalexactalgorithm.tex:127`): in
`case21CounterexampleGraph`, `T = {0, 1, 2}` satisfies the Case-2.1 hypotheses (`|r_G(T)| = 3`
with distinct corner neighbors and distinct third vertices `6, 7, 8` of `T₁, T₂, T₃`), yet
`(T₁ ∪ r_G(T₁))` and `(T₂ ∪ r_G(T₂))` overlap at vertex `9` (`¬ Disjoint`), while literal
`T_i \ r_G(T_i)` equals `T_i` and leaves vertex `9` in no triangle after removing
`T₁ ∪ T₂ ∪ T₃`. -/
theorem case21_simultaneous_removal_counterexample :
    let G := case21CounterexampleGraph
    let T : Finset (Fin 12) := {0, 1, 2}
    let T₁ : Finset (Fin 12) := {0, 3, 6}
    let T₂ : Finset (Fin 12) := {1, 4, 7}
    let T₃ : Finset (Fin 12) := {2, 5, 8}
    G.Connected ∧ EveryVertexInTriangle G ∧
      noTriangleAfter G T = {3, 4, 5} ∧
      ¬ Disjoint (T₁ ∪ noTriangleAfter G T₁) (T₂ ∪ noTriangleAfter G T₂) ∧
      ¬ TriCovered G (Finset.univ \ ((T₁ \ noTriangleAfter G T₁) ∪
        (T₂ \ noTriangleAfter G T₂) ∪ (T₃ \ noTriangleAfter G T₃))) := by
  have hnb9 : case21CounterexampleGraph.neighborFinset 9 = {6, 7} := by decide
  have hnb3 : case21CounterexampleGraph.neighborFinset 3 = {0, 6} := by decide
  have hnb4 : case21CounterexampleGraph.neighborFinset 4 = {1, 7} := by decide
  have hnb5 : case21CounterexampleGraph.neighborFinset 5 = {2, 8} := by decide
  have hno_tri_9_1 : (9 : Fin 12) ∈ noTriangleAfter case21CounterexampleGraph {0, 3, 6} := by
    rw [noTriangleAfter, mem_noTriangleAfterIn_iff]
    refine ⟨by decide, fun R hR h9R hRtri ↦ ?_⟩
    have h6R := (mem_of_is3Clique_of_neighborFinset_pair hnb9 h9R hRtri).1
    exact (Finset.mem_sdiff.mp (hR h6R)).2 (by decide)
  have hno_tri_9_2 : (9 : Fin 12) ∈ noTriangleAfter case21CounterexampleGraph {1, 4, 7} := by
    rw [noTriangleAfter, mem_noTriangleAfterIn_iff]
    refine ⟨by decide, fun R hR h9R hRtri ↦ ?_⟩
    have h7R := (mem_of_is3Clique_of_neighborFinset_pair hnb9 h9R hRtri).2
    exact (Finset.mem_sdiff.mp (hR h7R)).2 (by decide)
  refine ⟨case21Counterexample_standing_hyps.1, case21Counterexample_standing_hyps.2, ?_, ?_, ?_⟩
  · ext x
    rw [noTriangleAfter, mem_noTriangleAfterIn_iff]
    fin_cases x
    · simp
    · simp
    · simp
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, fun R hR h3R hRtri ↦ ?_⟩⟩
      have h0R := (mem_of_is3Clique_of_neighborFinset_pair hnb3 h3R hRtri).1
      exact (Finset.mem_sdiff.mp (hR h0R)).2 (by decide)
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, fun R hR h4R hRtri ↦ ?_⟩⟩
      have h1R := (mem_of_is3Clique_of_neighborFinset_pair hnb4 h4R hRtri).1
      exact (Finset.mem_sdiff.mp (hR h1R)).2 (by decide)
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, fun R hR h5R hRtri ↦ ?_⟩⟩
      have h2R := (mem_of_is3Clique_of_neighborFinset_pair hnb5 h5R hRtri).1
      exact (Finset.mem_sdiff.mp (hR h2R)).2 (by decide)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ (h.2 {6, 7, 9} (by decide) (by decide)
        ((_root_.SimpleGraph.is3Clique_iff).mpr ⟨6, 7, 9, by decide, by decide, by decide,
          rfl⟩)).elim,
        by decide⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ (h.2 {6, 7, 9} (by decide) (by decide)
        ((_root_.SimpleGraph.is3Clique_iff).mpr ⟨6, 7, 9, by decide, by decide, by decide,
          rfl⟩)).elim,
        by decide⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ (h.2 {8, 10, 11} (by decide) (by decide)
        ((_root_.SimpleGraph.is3Clique_iff).mpr ⟨8, 10, 11, by decide, by decide, by decide,
          rfl⟩)).elim,
        by decide⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ (h.2 {6, 7, 9} (by decide) (by decide)
        ((_root_.SimpleGraph.is3Clique_iff).mpr ⟨6, 7, 9, by decide, by decide, by decide,
          rfl⟩)).elim,
        by decide⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ (h.2 {8, 10, 11} (by decide) (by decide)
        ((_root_.SimpleGraph.is3Clique_iff).mpr ⟨8, 10, 11, by decide, by decide, by decide,
          rfl⟩)).elim,
        by decide⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ (h.2 {8, 10, 11} (by decide) (by decide)
        ((_root_.SimpleGraph.is3Clique_iff).mpr ⟨8, 10, 11, by decide, by decide, by decide,
          rfl⟩)).elim,
        by decide⟩
  · rw [Finset.not_disjoint_iff]
    exact ⟨9, Finset.mem_union.mpr (Or.inr hno_tri_9_1),
      Finset.mem_union.mpr (Or.inr hno_tri_9_2)⟩
  · intro hcov
    have h9 : (9 : Fin 12) ∈ Finset.univ \ (({0, 3, 6} \ noTriangleAfter case21CounterexampleGraph
        {0, 3, 6}) ∪ ({1, 4, 7} \ noTriangleAfter case21CounterexampleGraph {1, 4, 7}) ∪
        ({2, 5, 8} \ noTriangleAfter case21CounterexampleGraph {2, 5, 8})) := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;> exact (by decide : (9 : Fin 12) ∉ _) h.1
    obtain ⟨R, hRsub, h9R, hRtri⟩ := hcov 9 h9
    have h6_not_orph : (6 : Fin 12) ∉ noTriangleAfter case21CounterexampleGraph {0, 3, 6} := by
      rw [noTriangleAfter, mem_noTriangleAfterIn_iff]
      intro h; exact (Finset.mem_sdiff.mp h.1).2 (by decide)
    have hsub1 : R ⊆ Finset.univ \ {0, 3, 6} := by
      intro w hw
      have hw' := hRsub hw
      rw [Finset.mem_sdiff] at hw' ⊢
      refine ⟨Finset.mem_univ w, fun hwT1 ↦ ?_⟩
      have hwn : w ∉ noTriangleAfter case21CounterexampleGraph {0, 3, 6} := by
        rw [noTriangleAfter, mem_noTriangleAfterIn_iff]
        intro h; exact (Finset.mem_sdiff.mp h.1).2 hwT1
      exact hw'.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_sdiff.mpr ⟨hwT1, hwn⟩)))))
    exact (mem_noTriangleAfterIn_iff.mp hno_tri_9_1).2 R hsub1 h9R hRtri

/-! ### Repaired Fast-Set Decomposition (Lemmas 10, 11, 12) and Theorem 13 -/

section RepairedFastDecomposition

variable {V : Type*} [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- Build the `AnchoredVertexSet G` `T ∪ r_{G[S]}(T)` for any triangle `T ⊆ S` when
`TriCovered G S` holds. -/
@[expose] def mkOrphanSet {S T : Finset V} (hcov : TriCovered G S) (_hTS : T ⊆ S)
    (hT : G.IsNClique 3 T) : AnchoredVertexSet G where
  carrier := T ∪ noTriangleAfterIn G S T
  triangle := T
  triangle_sub := Finset.subset_union_left
  isThreeClique := hT
  outside_adj := by
    intro w hw1 hw2
    have hwR : w ∈ noTriangleAfterIn G S T := (Finset.mem_union.mp hw1).resolve_left hw2
    obtain ⟨hwST, hwOrph⟩ := mem_noTriangleAfterIn_iff.mp hwR
    obtain ⟨hwS, hwnT⟩ := Finset.mem_sdiff.mp hwST
    obtain ⟨R, hRS, hwRm, hRtri⟩ := hcov w hwS
    have hnotST : ¬ (R ⊆ S \ T) := fun hsub ↦ hwOrph R hsub hwRm hRtri
    have hex : ∃ v ∈ R, v ∈ T := by
      by_contra hno; push Not at hno
      exact hnotST fun u hu ↦ Finset.mem_sdiff.mpr ⟨hRS hu, hno u hu⟩
    obtain ⟨v, hvR, hvT⟩ := hex
    exact ⟨v, hvT, hRtri.1 hwRm hvR fun h ↦ hwnT (h ▸ hvT)⟩

@[simp]
theorem sdiff_mkOrphanSet {S T : Finset V} (hcov : TriCovered G S) (hTS : T ⊆ S)
    (hT : G.IsNClique 3 T) :
    (mkOrphanSet G hcov hTS hT).carrier \ (mkOrphanSet G hcov hTS hT).triangle =
      noTriangleAfterIn G S T := by
  ext w
  simp only [mkOrphanSet, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hwT | hwR, hwnT⟩
    · exact (hwnT hwT).elim
    · exact hwR
  · intro hwR
    exact ⟨Or.inr hwR, (Finset.mem_sdiff.mp (mem_noTriangleAfterIn_iff.mp hwR).1).2⟩

/-- **Lemma 10 (Case 1 Fastness)** (`lem:procIsCorrect`, `generalexactalgorithm.tex:204-211`):
whenever `(noTriangleAfterIn G S T).card ≤ 1` or some `v ∈ T` has at least two neighbors in
`noTriangleAfterIn G S T`, `mkOrphanSet G hcov hTS hT` is a fast vertex set. -/
theorem isFastVertexSet_mkOrphanSet [Fintype V] {S T : Finset V} (hcov : TriCovered G S)
    (hTS : T ⊆ S) (hT : G.IsNClique 3 T)
    (hcase1 : (noTriangleAfterIn G S T).card ≤ 1 ∨
      ∃ v ∈ T, 2 ≤ (G.neighborFinset v ∩ noTriangleAfterIn G S T).card) :
    IsFastVertexSet G (mkOrphanSet G hcov hTS hT) := by
  rw [isFastVertexSet_iff, sdiff_mkOrphanSet]
  rcases hcase1 with hle1 | ⟨v, hvT, hv2⟩
  · exact Or.inr hle1
  · refine Or.inl (le_trans ?_ (Finset.le_sup (f := outsideDeg G (mkOrphanSet G hcov hTS hT)) hvT))
    simpa only [outsideDeg, sdiff_mkOrphanSet] using hv2

/-- **Lemma 11 (Case 1 Invariant)** (`lem:invariantHolds`, `generalexactalgorithm.tex:237-242`):
removing `mkOrphanSet G hcov hTS hT` from `S` preserves `TriCovered G`. -/
theorem triCovered_sdiff_mkOrphanSet {S T : Finset V} (hcov : TriCovered G S) (hTS : T ⊆ S)
    (hT : G.IsNClique 3 T) :
    TriCovered G (S \ (mkOrphanSet G hcov hTS hT).carrier) :=
  triCovered_sdiff_union_noTriangleAfterIn G S T


end RepairedFastDecomposition

end Papers.arxiv_2510_09432
