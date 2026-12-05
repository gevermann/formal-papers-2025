module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.Graph.Tree
public import Papers.arxiv_2508_15677.Prelims
public import Papers.arxiv_2508_15677.SegmentDecomposition
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Segmental Spanning Forests and Gluing Formulas

Bridge between `SerreGraph.SpanningTree` and `Graph.spanningTreeSets`, segmental spanning forests
(`IsSegmentalForest`, `segmentalForestCount`), multi-sheet edge-partition product and sum-product
formulas, and 1-gluing / 2-gluing constructions (`oneGluing`, `twoGluing`) with ramified-set
cardinality and multiplicative counting formulas.
-/

public section

namespace Papers.arxiv_2508_15677

open TauCeti
open scoped Graph

/-! ### 1. Bridge Between `SerreGraph.SpanningTree` and `Γ.toGraph.spanningTreeSets` -/

section SpanningTreeBridge

private noncomputable def homMapEdge {Γ Δ : SerreGraph} (φ : Γ.Hom Δ) (q : Γ.Edge) : Δ.Edge :=
  Δ.edge (φ.mapE (Γ.edge_surjective q).choose)

private theorem homMapEdge_edge {Γ Δ : SerreGraph} (φ : Γ.Hom Δ) (d : Γ.E) :
    homMapEdge φ (Γ.edge d) = Δ.edge (φ.mapE d) := by
  dsimp only [homMapEdge]
  rcases (Γ.edge_eq_iff _ d).mp (Γ.edge_surjective (Γ.edge d)).choose_spec with h | h
  · rw [h]
  · rw [h, φ.map_rev, Δ.edge_rev]

private theorem homMapEdge_injective {Γ Δ : SerreGraph} (φ : Γ.Hom Δ)
    (hE : Function.Injective φ.mapE) : Function.Injective (homMapEdge φ) := fun q₁ q₂ h ↦ by
  obtain ⟨a, rfl⟩ := Γ.edge_surjective q₁; obtain ⟨b, rfl⟩ := Γ.edge_surjective q₂
  rw [homMapEdge_edge, homMapEdge_edge, Δ.edge_eq_iff, ← φ.map_rev] at h
  exact (Γ.edge_eq_iff a b).mpr (h.imp (hE ·) (hE ·))

private theorem homMapEdge_isLink_iff {Γ Δ : SerreGraph} (φ : Γ.Hom Δ)
    (hV : Function.Injective φ.mapV) (q : Γ.Edge) (x y : Γ.V) :
    Δ.toGraph.IsLink (homMapEdge φ q) (φ.mapV x) (φ.mapV y) ↔ Γ.toGraph.IsLink q x y := by
  obtain ⟨d, rfl⟩ := Γ.edge_surjective q
  simp only [homMapEdge_edge, Δ.toGraph_isLink, Γ.toGraph_isLink, Δ.edgeEnds_edge,
    Γ.edgeEnds_edge, φ.map_src, hom_map_tgt, Sym2.eq_iff, hV.eq_iff]

private theorem mem_vRestrict (Γ : SerreGraph) (F : Set Γ.Edge) (v : Γ.V) :
    v ∈ V(Γ.toGraph.restrict F) := by simp

private theorem edges_toWalk_eq_map_darts (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    (SerreGraph.Path.toWalk Γ p).edges = (SerreGraph.Path.darts Γ p).map Γ.edge := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

private theorem isReduced_of_nodup_map_edge (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b)
    (hnd : ((SerreGraph.Path.darts Γ p).map Γ.edge).Nodup) : SerreGraph.Path.IsReduced Γ p := by
  induction p with
  | nil => simp
  | @cons _ _ p e ih =>
    cases p with
    | nil => exact SerreGraph.Path.isReduced_toPath Γ e
    | @cons _ _ p f =>
      rw [SerreGraph.Path.darts_cons, List.map_append] at hnd
      have hnd' := List.nodup_append.mp hnd
      exact (SerreGraph.Path.isReduced_cons_cons Γ p f e).mpr ⟨ih hnd'.1, fun hrev ↦
        hnd'.2.2 (Γ.edge f.1) (by simp [SerreGraph.Path.darts_cons]) (Γ.edge e.1)
          List.mem_cons_self (by rw [hrev, Γ.edge_rev])⟩

private theorem isPath_of_append_right {α β : Type*} {G : Graph α β} {a b c : α}
    {p : G.Walk a b} {q : G.Walk b c} (h : (p.append q).IsPath) : q.IsPath := by
  rw [Graph.Walk.isPath_def, Graph.Walk.support_append_eq_support_dropLast_append] at h
  exact (Graph.Walk.isPath_def _).mpr (List.nodup_append.mp h).2.1

private theorem isPath_toWalk_of_isReduced {Γ : SerreGraph} (hF : Γ.toGraph.IsForest)
    {a b : Γ.V} (p : Γ.Path a b) (hp : SerreGraph.Path.IsReduced Γ p) :
    (SerreGraph.Path.toWalk Γ p).IsPath := by
  induction p with
  | nil => simp
  | @cons d c p e ih =>
    have hp' := ih (hp.of_cons Γ)
    rw [hF.isPath_iff_isTrail, Graph.Walk.isTrail_def, SerreGraph.Path.edges_toWalk_cons]
    refine List.nodup_append.mpr ⟨(Graph.Walk.isTrail_def _).mp hp'.isTrail,
      List.nodup_singleton _, fun q hq q' hq' hqq' ↦ ?_⟩
    rw [List.mem_singleton] at hq'; subst q' hqq'
    obtain ⟨x, y, hxy, _, r₂, hr⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hq
    have hdc : d ≠ c := fun h ↦
      hF.loopless.not_isLoopAt (Γ.edge e.1) d (h ▸ Γ.toGraph_isLink_edge e)
    have hsym : s(x, y) = s(d, c) := ((Γ.toGraph_isLink _ _ _).mp hxy).symm.trans
      ((Γ.toGraph_isLink _ _ _).mp (Γ.toGraph_isLink_edge e))
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases (Graph.Walk.isPath_iff_nil.mp (isPath_of_append_right (hr ▸ hp'))).eq_nil
    · have hr₂ : r₂ = .nil := (Graph.Walk.isPath_iff_nil.mp
        (((Graph.Walk.isPath_cons _ _ _).mp (isPath_of_append_right (hr ▸ hp'))).1)).eq_nil
      subst hr₂
      cases p with
      | nil => simp at hq
      | @cons _ _ p' f =>
        have hlast : Γ.edge f.1 = Γ.edge e.1 := by
          simpa [SerreGraph.Path.edges_toWalk_cons] using
            congrArg (List.getLast? ∘ Graph.Walk.edges) hr
        rcases (Γ.edge_eq_iff f.1 e.1).mp hlast with hfe | hrev
        · exact hdc (f.2.2.symm.trans ((congrArg Γ.tgt hfe).trans e.2.2))
        · exact ((SerreGraph.Path.isReduced_cons_cons Γ p' f e).mp hp).2 (by rw [hrev, Γ.rev_rev])

/-- A Serre graph is acyclic if and only if its underlying undirected multigraph is a forest. -/
theorem isAcyclic_iff_toGraph_isForest (Γ : SerreGraph) : Γ.IsAcyclic ↔ Γ.toGraph.IsForest := by
  rw [SerreGraph.isAcyclic_iff, Graph.isForest_def]
  refine ⟨fun hA u p hp ↦ ?_, fun hF u p hp ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Γ.exists_path_toWalk p
    have hnd : ((SerreGraph.Path.darts Γ q).map Γ.edge).Nodup := by
      rw [← edges_toWalk_eq_map_darts, hq]; exact (Graph.Walk.isTrail_def _).mp hp.isTrail
    have hq_nil : q = .nil := hA u q (isReduced_of_nodup_map_edge Γ q hnd)
    subst hq_nil; rw [SerreGraph.Path.toWalk_nil] at hq; exact hp.ne_nil hq.symm
  · have hnil := (Graph.Walk.isPath_iff_nil.mp
      (isPath_toWalk_of_isReduced (Graph.isForest_def.mpr hF) p hp)).eq_nil
    exact Quiver.Path.eq_nil_of_length_zero p
      (by rw [← SerreGraph.Path.length_toWalk, hnil, Graph.Walk.length_nil])

private noncomputable def restrictToGraphIso (Γ : SerreGraph) (S : Set Γ.E)
    (hS : ∀ e ∈ S, Γ.rev e ∈ S) :
    Graph.Iso (Γ.restrict S hS).toGraph (Γ.toGraph.restrict (Γ.edge '' S)) := by
  let ι := Γ.restrictInclusion S hS
  have himg : ∀ q, homMapEdge ι q ∈ E(Γ.toGraph.restrict (Γ.edge '' S)) := fun q ↦ by
    obtain ⟨e, rfl⟩ := (Γ.restrict S hS).edge_surjective q
    rw [homMapEdge_edge, Γ.restrictInclusion_mapE S hS e, Graph.edgeSet_restrict]
    exact ⟨by simp, e.1, e.2, rfl⟩
  exact
    { vertexEquiv := ⟨fun ⟨x, _⟩ ↦ ⟨x, by simp⟩, fun ⟨x, _⟩ ↦ ⟨x, by simp⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      edgeEquiv := Equiv.ofBijective (fun ⟨q, _⟩ ↦ ⟨homMapEdge ι q, himg q⟩)
        ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (homMapEdge_injective ι Subtype.val_injective
            (congrArg Subtype.val h)),
         fun ⟨_, hq⟩ ↦ by
          rw [Graph.edgeSet_restrict] at hq; obtain ⟨e, he, rfl⟩ := hq.2
          exact ⟨⟨(Γ.restrict S hS).edge ⟨e, he⟩, by simp⟩,
            Subtype.ext (by dsimp only; rw [homMapEdge_edge, Γ.restrictInclusion_mapE])⟩⟩
      map_isLink_iff := fun ⟨q, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
        change (homMapEdge ι q ∈ Γ.edge '' S ∧ Γ.toGraph.IsLink (homMapEdge ι q) x y) ↔ _
        rw [and_iff_right (himg q).2]
        exact homMapEdge_isLink_iff ι Function.injective_id q x y }

private theorem image_edge_preimage_eq (Γ : SerreGraph) (E₀ : Set Γ.Edge) :
    Γ.edge '' {e : Γ.E | Γ.edge e ∈ E₀} = E₀ := by
  ext q; refine ⟨fun ⟨_, he, hq⟩ ↦ hq ▸ he, fun hq ↦ ?_⟩
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q; exact ⟨e, hq, rfl⟩

private theorem preimage_edge_image_eq (Γ : SerreGraph) {S : Set Γ.E}
    (hS : ∀ e ∈ S, Γ.rev e ∈ S) : {e : Γ.E | Γ.edge e ∈ Γ.edge '' S} = S := by
  ext e; refine ⟨fun ⟨d, hd, hde⟩ ↦ ?_, fun he ↦ ⟨e, he, rfl⟩⟩
  rcases (Γ.edge_eq_iff d e).mp hde with rfl | hrev
  exacts [hd, (Γ.rev_rev e) ▸ hrev ▸ hS d hd]

/-- Equivalence between Serre spanning trees of `Γ` and spanning-tree edge sets of `Γ.toGraph`. -/
def spanningTreeEquivToGraph (Γ : SerreGraph) :
    Γ.SpanningTree ≃ Γ.toGraph.spanningTreeSets where
  toFun T := ⟨Γ.edge '' T.darts, by
    rw [Graph.mem_spanningTreeSets_iff, Graph.isSpanningTree_def, Graph.isTree_def]
    have hiso := restrictToGraphIso Γ T.darts T.rev_mem
    exact ⟨by simp, Γ.toGraph.restrict_isSpanningSubgraph _,
      hiso.connected_iff.mpr ((SerreGraph.connected_toGraph_iff _).mpr T.isTree.connected),
      hiso.isForest_iff.mpr ((isAcyclic_iff_toGraph_isForest _).mp T.isTree.isAcyclic)⟩⟩
  invFun T :=
    { darts := {e : Γ.E | Γ.edge e ∈ (T : Set Γ.Edge)}
      rev_mem := fun _ he ↦ by simpa using he
      isTree := by
        have hiso := restrictToGraphIso Γ {e : Γ.E | Γ.edge e ∈ (T : Set Γ.Edge)}
          (fun _ he ↦ by simpa using he)
        rw [image_edge_preimage_eq] at hiso
        exact (SerreGraph.isTree_iff _).mpr
          ⟨(SerreGraph.connected_toGraph_iff _).mp
              (hiso.connected_iff.mp T.2.2.isTree.connected),
            (isAcyclic_iff_toGraph_isForest _).mpr
              (hiso.isForest_iff.mp T.2.2.isTree.isForest)⟩ }
  left_inv T := by ext e; exact Set.ext_iff.mp (preimage_edge_image_eq Γ T.rev_mem) e
  right_inv T := Subtype.ext (image_edge_preimage_eq Γ T.1)

/-- Applying `spanningTreeEquivToGraph` sends a Serre spanning tree to its undirected edges. -/
@[simp, grind =]
theorem spanningTreeEquivToGraph_apply_val (Γ : SerreGraph) (T : Γ.SpanningTree) :
    (spanningTreeEquivToGraph Γ T : Set Γ.Edge) = Γ.edge '' T.darts := by
  rw [spanningTreeEquivToGraph]; rfl

/-- The inverse of `spanningTreeEquivToGraph` pulls back an undirected edge subset to darts. -/
@[simp, grind =]
theorem spanningTreeEquivToGraph_symm_darts (Γ : SerreGraph) (T : Γ.toGraph.spanningTreeSets) :
    ((spanningTreeEquivToGraph Γ).symm T).darts = {e : Γ.E | Γ.edge e ∈ (T : Set Γ.Edge)} := by
  rw [spanningTreeEquivToGraph]; rfl

/-- The cardinality of `Γ.SpanningTree` agrees with `Γ.toGraph.spanningTreeCount`. -/
theorem natCard_spanningTree_eq_spanningTreeCount (Γ : SerreGraph) :
    Nat.card Γ.SpanningTree = Γ.toGraph.spanningTreeCount := by
  rw [Graph.spanningTreeCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (spanningTreeEquivToGraph Γ)

end SpanningTreeBridge

/-! ### 2. Segmental Spanning Forests -/

section SegmentalForests

/-- An undirected edge subset `F` of `Γ` is a segmental spanning forest with respect to ramified
vertices `R` if `Γ.toGraph.restrict F` is a forest and every vertex of `Γ` is reachable in
`Γ.toGraph.restrict F` to a unique vertex in `R`. -/
def IsSegmentalForest (Γ : SerreGraph) (R : Set Γ.V) (F : Set Γ.Edge) : Prop :=
  (Γ.toGraph.restrict F).IsForest ∧
    ∀ u : Γ.V, ∃! r, r ∈ R ∧ (Γ.toGraph.restrict F).Reachable u r

/-- Unfolding characterization of `IsSegmentalForest`. -/
theorem isSegmentalForest_def (Γ : SerreGraph) (R : Set Γ.V) (F : Set Γ.Edge) :
    IsSegmentalForest Γ R F ↔
      (Γ.toGraph.restrict F).IsForest ∧
        ∀ u : Γ.V, ∃! r, r ∈ R ∧ (Γ.toGraph.restrict F).Reachable u r := by
  rw [IsSegmentalForest]

/-- The set of all segmental spanning forests of `Γ` relative to `R`. -/
def segmentalForestSets (Γ : SerreGraph) (R : Set Γ.V) : Set (Set Γ.Edge) :=
  {F | IsSegmentalForest Γ R F}

/-- Membership in `segmentalForestSets` is `IsSegmentalForest`. -/
@[simp, grind =]
theorem mem_segmentalForestSets_iff (Γ : SerreGraph) (R : Set Γ.V) (F : Set Γ.Edge) :
    F ∈ segmentalForestSets Γ R ↔ IsSegmentalForest Γ R F := by
  rw [segmentalForestSets]; rfl

/-- The number of segmental spanning forests of `Γ` relative to `R`. -/
noncomputable def segmentalForestCount (Γ : SerreGraph) (R : Set Γ.V) : ℕ :=
  (segmentalForestSets Γ R).ncard

/-- Unfolding characterization of `segmentalForestCount`. -/
theorem segmentalForestCount_def (Γ : SerreGraph) (R : Set Γ.V) :
    segmentalForestCount Γ R = (segmentalForestSets Γ R).ncard := by
  rw [segmentalForestCount]

/-- When `Γ` has finitely many undirected edges, `segmentalForestSets Γ R` is finite. -/
theorem finite_segmentalForestSets (Γ : SerreGraph) [Finite Γ.Edge] (R : Set Γ.V) :
    (segmentalForestSets Γ R).Finite :=
  Set.toFinite _

/-- An edge set `F` is a segmental spanning forest relative to `R` iff `Γ.toGraph.restrict F` is a
forest and each connected component meets `R` in a unique vertex. -/
theorem isSegmentalForest_iff_components (Γ : SerreGraph) (R : Set Γ.V) (F : Set Γ.Edge) :
    IsSegmentalForest Γ R F ↔
      (Γ.toGraph.restrict F).IsForest ∧
        ∀ C : (Γ.toGraph.restrict F).ConnectedComponent, ∃! r, r ∈ R ∧ r ∈ V(C.1) := by
  rw [isSegmentalForest_def]
  refine and_congr_right fun _ ↦ ⟨fun h C ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨u, hu⟩ := C.property.nonempty
    simpa only [C.eq_connectedComponentOf hu, Graph.mem_vertexSet_connectedComponentOf_iff]
      using h u
  · simpa only [Graph.mem_vertexSet_connectedComponentOf_iff (mem_vRestrict Γ F u)] using
      h ((Γ.toGraph.restrict F).connectedComponentOf u (mem_vRestrict Γ F u))

/-- Every segmental spanning forest relative to `R` has `Nat.card R` connected components. -/
theorem componentCount_restrict_of_isSegmentalForest {Γ : SerreGraph} {R : Set Γ.V}
    {F : Set Γ.Edge} (h : IsSegmentalForest Γ R F) :
    (Γ.toGraph.restrict F).componentCount = Nat.card R := by
  rw [Graph.componentCount_def]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun r : R ↦ (Γ.toGraph.restrict F).connectedComponentOf r.1 (mem_vRestrict Γ F r.1))
    ⟨fun r₁ r₂ heq ↦ Subtype.ext ((h.2 r₁.1).unique
        ⟨r₁.2, Graph.Reachable.refl (mem_vRestrict Γ F r₁.1)⟩
        ⟨r₂.2, (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp heq⟩),
      fun C ↦ by
        obtain ⟨r, ⟨hrR, hrC⟩, _⟩ := ((isSegmentalForest_iff_components Γ R F).mp h).2 C
        exact ⟨⟨r, hrR⟩, (C.eq_connectedComponentOf hrC).symm⟩⟩)).symm

private theorem isForest_restrict_ncard_add_componentCount {Γ : SerreGraph} [Finite Γ.V]
    {F : Set Γ.Edge} (hF : (Γ.toGraph.restrict F).IsForest) :
    F.ncard + (Γ.toGraph.restrict F).componentCount = Nat.card Γ.V := by
  have : Finite V(Γ.toGraph.restrict F) := by
    rw [Graph.vertexSet_restrict, Γ.vertexSet_toGraph]; exact Set.finite_univ.to_subtype
  have hident := hF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
  rw [Graph.vertexSet_restrict, Γ.vertexSet_toGraph, Set.ncard_univ, Graph.edgeSet_restrict,
    Γ.edgeSet_toGraph, Set.univ_inter] at hident
  exact hident.symm

/-- On a graph with finitely many vertices, `F.ncard + Nat.card R = Nat.card Γ.V`. -/
theorem IsSegmentalForest.ncard_add_card_ramified {Γ : SerreGraph} [Finite Γ.V]
    {R : Set Γ.V} {F : Set Γ.Edge} (h : IsSegmentalForest Γ R F) :
    F.ncard + Nat.card R = Nat.card Γ.V := by
  rw [← componentCount_restrict_of_isSegmentalForest h]
  exact isForest_restrict_ncard_add_componentCount h.1

/-- Segmental spanning forests relative to `{v}` coincide with spanning trees of `Γ.toGraph`. -/
theorem isSegmentalForest_singleton_iff (Γ : SerreGraph) (v : Γ.V) (F : Set Γ.Edge) :
    IsSegmentalForest Γ {v} F ↔ F ∈ Γ.toGraph.spanningTreeSets := by
  rw [isSegmentalForest_def, Graph.mem_spanningTreeSets_iff, Graph.isSpanningTree_def,
    Graph.isTree_def]
  simp only [Γ.edgeSet_toGraph, Set.subset_univ, Graph.restrict_isSpanningSubgraph, true_and,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hF, hall⟩ ↦ ⟨Graph.connected_iff_forall_reachable.mpr
      ⟨⟨v, mem_vRestrict Γ F v⟩, fun x y _ _ ↦ ?_⟩, hF⟩,
    fun ⟨hconn, hF⟩ ↦ ⟨hF, fun u ↦ ⟨v, ⟨rfl, hconn.reachable (mem_vRestrict Γ F u)
      (mem_vRestrict Γ F v)⟩, fun _ hr ↦ hr.1⟩⟩⟩
  obtain ⟨_, ⟨rfl, hx⟩, _⟩ := hall x; obtain ⟨_, ⟨rfl, hy⟩, _⟩ := hall y
  exact hx.trans hy.symm

/-- For any marked vertex `v`, the segmental forest count equals the spanning-tree count. -/
theorem segmentalForestCount_singleton (Γ : SerreGraph) (v : Γ.V) :
    segmentalForestCount Γ {v} = Γ.toGraph.spanningTreeCount := by
  rw [segmentalForestCount_def, Graph.spanningTreeCount_def]
  congr 1; exact Set.ext (isSegmentalForest_singleton_iff Γ v)

/-- For any finite ramified set of cardinality `1`, the segmental forest count equals the
spanning-tree count. -/
theorem segmentalForestCount_of_card_one (Γ : SerreGraph) {R : Set Γ.V} (hfin : R.Finite)
    (hcard : Nat.card R = 1) : segmentalForestCount Γ R = Γ.toGraph.spanningTreeCount := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by
    rwa [← Set.ncard_eq_toFinset_card R hfin, ← Nat.card_coe_set_eq])
  have hR : R = {v} := by
    ext x; rw [← hfin.mem_toFinset, hv, Finset.mem_singleton, Set.mem_singleton_iff]
  rw [hR, segmentalForestCount_singleton]

/-- Characterization of segmental 2-tree spanning forests for two distinct vertices `v₁ ≠ v₂`. -/
theorem isSegmentalForest_pair_iff (Γ : SerreGraph) {v₁ v₂ : Γ.V} (hne : v₁ ≠ v₂)
    (F : Set Γ.Edge) :
    IsSegmentalForest Γ {v₁, v₂} F ↔
      (Γ.toGraph.restrict F).IsForest ∧ ¬ (Γ.toGraph.restrict F).Reachable v₁ v₂ ∧
        ∀ u, (Γ.toGraph.restrict F).Reachable u v₁ ∨ (Γ.toGraph.restrict F).Reachable u v₂ := by
  rw [isSegmentalForest_def]
  refine and_congr_right fun _ ↦ ⟨fun hall ↦ ⟨fun hr ↦ hne ((hall v₁).unique
      ⟨Or.inl rfl, Graph.Reachable.refl (mem_vRestrict Γ F v₁)⟩ ⟨Or.inr rfl, hr⟩), fun u ↦ by
    obtain ⟨_, ⟨rfl | rfl, hru⟩, _⟩ := hall u; exacts [Or.inl hru, Or.inr hru]⟩,
    fun ⟨hnr, hall⟩ u ↦ (hall u).elim
      (fun h1 ↦ ⟨v₁, ⟨Or.inl rfl, h1⟩, fun _ ⟨hr, hru⟩ ↦
        hr.elim id fun h ↦ absurd (h1.symm.trans (h ▸ hru)) hnr⟩)
      (fun h2 ↦ ⟨v₂, ⟨Or.inr rfl, h2⟩, fun _ ⟨hr, hru⟩ ↦
        hr.elim (fun h ↦ absurd ((h ▸ hru).symm.trans h2) hnr) id⟩)⟩

/-- Cardinality characterization of segmental 2-tree spanning forests on graphs with finitely many
vertices. -/
theorem isSegmentalForest_pair_iff_ncard (Γ : SerreGraph) [Finite Γ.V] {v₁ v₂ : Γ.V}
    (hne : v₁ ≠ v₂) (F : Set Γ.Edge) :
    IsSegmentalForest Γ {v₁, v₂} F ↔
      (Γ.toGraph.restrict F).IsForest ∧ ¬ (Γ.toGraph.restrict F).Reachable v₁ v₂ ∧
        F.ncard + 2 = Nat.card Γ.V := by
  refine ⟨fun h ↦ ?_, fun ⟨hF, hnr, hcard⟩ ↦ ?_⟩
  · have hc := h.ncard_add_card_ramified
    rw [Nat.card_coe_set_eq, Set.ncard_pair hne] at hc
    exact ⟨h.1, ((isSegmentalForest_pair_iff Γ hne F).mp h).2.1, hc⟩
  · rw [isSegmentalForest_pair_iff Γ hne F]
    refine ⟨hF, hnr, fun u ↦ ?_⟩
    have hident := isForest_restrict_ncard_add_componentCount hF
    rw [Graph.componentCount_def] at hident
    let C := fun w ↦ (Γ.toGraph.restrict F).connectedComponentOf w (mem_vRestrict Γ F w)
    have hneq : ∀ {x y}, ¬ (Γ.toGraph.restrict F).Reachable x y → C x ≠ C y :=
      fun h heq ↦ h ((Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp heq)
    by_contra hnot; push Not at hnot
    exact not_card_le_two_of_three_distinct (by omega) (by omega)
      (hneq hnr) (hneq hnot.1).symm (hneq hnot.2).symm

private theorem restrict_sdiff_eq_deleteEdges (Γ : SerreGraph) (F : Set Γ.Edge) (e : Γ.Edge) :
    Γ.toGraph.restrict (F \ {e}) = (Γ.toGraph.restrict F).deleteEdges {e} :=
  Graph.ext (by simp) fun _ _ _ ↦ by
    simp only [Graph.restrict_isLink, Graph.deleteEdges_isLink, Set.mem_sdiff,
      Set.mem_singleton_iff]
    tauto

private theorem exists_sdiff_bridge_isSegmentalForest {Γ : SerreGraph} {R : Set Γ.V} {r₀ : Γ.V}
    (hr₀ : r₀ ∈ R) {F' : Set Γ.Edge} (hF' : IsSegmentalForest Γ (R \ {r₀}) F') :
    ∃ (e : Γ.Edge) (w r₁ : Γ.V), e ∈ F' ∧ r₁ ∈ R \ {r₀} ∧ Γ.toGraph.IsLink e r₀ w ∧
      IsSegmentalForest Γ R (F' \ {e}) ∧ (Γ.toGraph.restrict (F' \ {e})).Reachable w r₁ := by
  classical
  obtain ⟨r₁, ⟨hr₁R', hr₀₁⟩, _⟩ := hF'.2 r₀
  obtain ⟨p, hp⟩ := hr₀₁.exists_isPath
  cases p with
  | nil => exact absurd (Set.mem_singleton r₀) hr₁R'.2
  | @cons _ w _ e he p' =>
    let H := Γ.toGraph.restrict F'; let H' := H.deleteEdges {e}
    have hnr_w : ¬ H'.Reachable r₀ w := (hF'.1.isBridge he.edge_mem).not_reachable_deleteEdges he
    have hep' : e ∉ p'.edges := ((Graph.Walk.isTrail_cons e he p').mp hp.isTrail).2
    have hwr₁ : H'.Reachable w r₁ := Graph.reachable_deleteEdges_iff_exists_walk.mpr
      ⟨mem_vRestrict Γ F' w, p', fun _ hf hfe ↦ hep' (hfe ▸ hf)⟩
    have hnr₁ : ¬ H'.Reachable r₀ r₁ := fun h ↦ hnr_w (h.trans hwr₁.symm)
    refine ⟨e, w, r₁, he.1, hr₁R', he.2, ?_, by rwa [restrict_sdiff_eq_deleteEdges]⟩
    rw [isSegmentalForest_def, restrict_sdiff_eq_deleteEdges]
    refine ⟨hF'.1.anti Graph.deleteEdges_le, fun u ↦ ?_⟩
    obtain ⟨ru, ⟨hruR', huru⟩, huniq⟩ := hF'.2 u
    by_cases hur₀ : H.Reachable u r₀
    · have hru_eq : ru = r₁ := (huniq r₁ ⟨hr₁R', hur₀.trans hr₀₁⟩).symm
      have hpair : ∀ {r}, r ∈ R → H'.Reachable u r → r = r₀ ∨ r = r₁ := fun {r} hrR hur ↦
        if h : r = r₀ then Or.inl h
        else Or.inr (hru_eq ▸ huniq r ⟨⟨hrR, h⟩, hur.mono Graph.deleteEdges_le⟩)
      rcases he.reachable_iff_reachable_deleteEdges_or.mp hur₀.symm with hr₀u | hwu
      · exact ⟨r₀, ⟨hr₀, hr₀u.symm⟩, fun _ ⟨hrR, hur⟩ ↦
          (hpair hrR hur).elim id fun h ↦ absurd (hr₀u.trans (h ▸ hur)) hnr₁⟩
      · exact ⟨r₁, ⟨hr₁R'.1, hwu.symm.trans hwr₁⟩, fun _ ⟨hrR, hur⟩ ↦
          (hpair hrR hur).elim (fun h ↦ absurd ((h ▸ hur).symm.trans (hwu.symm.trans hwr₁))
            hnr₁) id⟩
    · refine ⟨ru, ⟨hruR'.1, (he.reachable_deleteEdges_or_reachable huru).resolve_right hur₀⟩,
        fun r ⟨hrR, hur⟩ ↦ huniq r ⟨⟨hrR, ?_⟩, hur.mono Graph.deleteEdges_le⟩⟩
      rintro rfl; exact hur₀ (hur.mono Graph.deleteEdges_le)

private theorem exists_isSegmentalForest_of_ncard (Γ : SerreGraph) [Finite Γ.V]
    (hconn : Γ.Connected) :
    ∀ (k : ℕ) (R : Set Γ.V), R.ncard = k + 1 → ∃ F : Set Γ.Edge, IsSegmentalForest Γ R F
  | 0, R, hcard => by
    obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp hcard
    obtain ⟨T, hT⟩ := ((SerreGraph.connected_toGraph_iff Γ).mpr hconn).exists_isSpanningTree
    refine ⟨E(T), (isSegmentalForest_singleton_iff Γ v E(T)).mpr ⟨hT.le.edgeSet_mono, ?_⟩⟩
    have hEq : Γ.toGraph.restrict E(T) = T := Graph.ext (by simp [hT.vertexSet_eq])
      fun _ _ _ ↦ by rw [Graph.restrict_isLink, hT.le.isLink_iff', and_comm]
    rwa [hEq]
  | k + 1, R, hcard => by
    have hRfin : R.Finite := Set.toFinite R
    obtain ⟨r₀, hr₀⟩ := (Set.ncard_pos hRfin).mp (by omega)
    have hR' : (R \ {r₀}).ncard = k + 1 := by
      have := Set.ncard_sdiff_singleton_add_one hr₀ hRfin; omega
    obtain ⟨F', hF'⟩ := exists_isSegmentalForest_of_ncard Γ hconn k (R \ {r₀}) hR'
    obtain ⟨e, _, _, _, _, _, hF, _⟩ := exists_sdiff_bridge_isSegmentalForest hr₀ hF'
    exact ⟨F' \ {e}, hF⟩

/-- Every finite connected Serre graph admits at least one segmental spanning forest for any
nonempty set of ramified vertices. -/
theorem segmentalForestCount_pos (Γ : SerreGraph) [Finite Γ.V] [Finite Γ.E]
    (hconn : Γ.Connected) {R : Set Γ.V} (hR : R.Nonempty) : 0 < segmentalForestCount Γ R := by
  let _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ((Set.ncard_pos (Set.toFinite R)).mpr hR).ne'
  obtain ⟨F, hF⟩ := exists_isSegmentalForest_of_ncard Γ hconn k R hk
  rw [segmentalForestCount_def]
  exact (Set.ncard_pos (finite_segmentalForestSets Γ R)).mpr ⟨F, hF⟩

private def graphIsoRestrictOfEquivs {Γ Δ : SerreGraph} (eV : Γ.V ≃ Δ.V) (eE : Γ.Edge ≃ Δ.Edge)
    (hlink : ∀ q x y, Δ.toGraph.IsLink (eE q) (eV x) (eV y) ↔ Γ.toGraph.IsLink q x y)
    (F : Set Γ.Edge) : Graph.Iso (Γ.toGraph.restrict F) (Δ.toGraph.restrict (eE '' F)) where
  vertexEquiv := ⟨fun ⟨x, _⟩ ↦ ⟨eV x, mem_vRestrict Δ _ _⟩,
    fun ⟨y, _⟩ ↦ ⟨eV.symm y, mem_vRestrict Γ _ _⟩,
    fun ⟨x, _⟩ ↦ Subtype.ext (eV.symm_apply_apply x),
    fun ⟨y, _⟩ ↦ Subtype.ext (eV.apply_symm_apply y)⟩
  edgeEquiv := ⟨fun ⟨q, hq⟩ ↦ ⟨eE q, by
      simp only [Graph.edgeSet_restrict, SerreGraph.edgeSet_toGraph, Set.univ_inter] at hq ⊢
      exact ⟨q, hq, rfl⟩⟩,
    fun ⟨q', hq'⟩ ↦ ⟨eE.symm q', by
      simp only [Graph.edgeSet_restrict, SerreGraph.edgeSet_toGraph, Set.univ_inter] at hq' ⊢
      rcases hq' with ⟨q, hq, rfl⟩; simpa using hq⟩,
    fun ⟨q, _⟩ ↦ Subtype.ext (eE.symm_apply_apply q),
    fun ⟨q', _⟩ ↦ Subtype.ext (eE.apply_symm_apply q')⟩
  map_isLink_iff := fun ⟨q, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
    change (eE q ∈ eE '' F ∧ Δ.toGraph.IsLink (eE q) (eV x) (eV y)) ↔
      (q ∈ F ∧ Γ.toGraph.IsLink q x y)
    rw [eE.injective.mem_set_image, hlink]

private def segmentalForestSetsEquivOfEquivs {Γ Δ : SerreGraph} (eV : Γ.V ≃ Δ.V)
    (eE : Γ.Edge ≃ Δ.Edge)
    (hlink : ∀ q x y, Δ.toGraph.IsLink (eE q) (eV x) (eV y) ↔ Γ.toGraph.IsLink q x y)
    {R₁ : Set Γ.V} {R₂ : Set Δ.V} (hR : ∀ u : Γ.V, u ∈ R₁ ↔ eV u ∈ R₂) :
    segmentalForestSets Γ R₁ ≃ segmentalForestSets Δ R₂ := by
  have hiff : ∀ F, IsSegmentalForest Γ R₁ F ↔ IsSegmentalForest Δ R₂ (eE '' F) := fun F ↦ by
    rw [isSegmentalForest_def, isSegmentalForest_def]
    let hiso := graphIsoRestrictOfEquivs eV eE hlink F
    have hreach : ∀ u v, (Δ.toGraph.restrict (eE '' F)).Reachable (eV u) (eV v) ↔
        (Γ.toGraph.restrict F).Reachable u v := fun u v ↦
      hiso.reachable_iff ⟨u, mem_vRestrict Γ F u⟩ ⟨v, mem_vRestrict Γ F v⟩
    refine and_congr hiso.isForest_iff.symm ⟨fun hall w ↦ ?_, fun hall u ↦ ?_⟩
    · obtain ⟨r, ⟨hr, hru⟩, huniq⟩ := hall (eV.symm w)
      exact ⟨eV r, ⟨(hR r).mp hr, by simpa using (hreach (eV.symm w) r).mpr hru⟩,
        fun r' ⟨hr', hwr'⟩ ↦ (eV.apply_symm_apply r').symm.trans (congrArg eV (huniq (eV.symm r')
          ⟨(hR _).mpr (by simpa using hr'),
            (hreach (eV.symm w) (eV.symm r')).mp (by simpa using hwr')⟩))⟩
    · obtain ⟨r', ⟨hr', hur'⟩, huniq⟩ := hall (eV u)
      exact ⟨eV.symm r', ⟨(hR _).mpr (by simpa using hr'),
          (hreach u (eV.symm r')).mp (by simpa using hur')⟩, fun r ⟨hr, hur⟩ ↦
        eV.injective ((huniq (eV r) ⟨(hR r).mp hr, (hreach u r).mpr hur⟩).trans
          (eV.apply_symm_apply r').symm)⟩
  exact ⟨fun ⟨F, hF⟩ ↦ ⟨eE '' F, (hiff F).mp hF⟩,
    fun ⟨F', hF'⟩ ↦ ⟨eE.symm '' F', (hiff _).mpr (by simpa [Set.image_image] using hF')⟩,
    fun ⟨_, _⟩ ↦ Subtype.ext (by simp [Set.image_image]),
    fun ⟨_, _⟩ ↦ Subtype.ext (by simp [Set.image_image])⟩

/-- Segmental spanning forest counts are invariant under Serre graph isomorphism. -/
theorem segmentalForestCount_congr_iso {Γ Δ : SerreGraph} (e : SerreGraphIso Γ Δ) (R : Set Γ.V) :
    segmentalForestCount Γ R = segmentalForestCount Δ (e.toHom.mapV '' R) := by
  have hLV : Function.LeftInverse e.invHom.mapV e.toHom.mapV := fun x ↦ by
    simpa using congrArg (fun f : Γ.Hom Γ ↦ f.mapV x) e.left_inv
  have hRV : Function.RightInverse e.invHom.mapV e.toHom.mapV := fun y ↦ by
    simpa using congrArg (fun f : Δ.Hom Δ ↦ f.mapV y) e.right_inv
  have hLE : Function.LeftInverse e.invHom.mapE e.toHom.mapE := fun d ↦ by
    simpa using congrArg (fun f : Γ.Hom Γ ↦ f.mapE d) e.left_inv
  have hRE : Function.RightInverse e.invHom.mapE e.toHom.mapE := fun d ↦ by
    simpa using congrArg (fun f : Δ.Hom Δ ↦ f.mapE d) e.right_inv
  let eE : Γ.Edge ≃ Δ.Edge := Equiv.ofBijective (homMapEdge e.toHom)
    ⟨homMapEdge_injective e.toHom hLE.injective, fun q ↦ by
      obtain ⟨d, rfl⟩ := Δ.edge_surjective q
      exact ⟨Γ.edge (e.invHom.mapE d), by rw [homMapEdge_edge, hRE]⟩⟩
  simp only [segmentalForestCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (segmentalForestSetsEquivOfEquivs ⟨e.toHom.mapV, e.invHom.mapV, hLV, hRV⟩
    eE (homMapEdge_isLink_iff e.toHom hLV.injective) fun _ ↦ hLV.injective.mem_set_image.symm)

/-- Spanning-tree counts are invariant under Serre graph isomorphism. -/
theorem spanningTreeCount_congr_iso {Γ Δ : SerreGraph} (e : SerreGraphIso Γ Δ) :
    Γ.toGraph.spanningTreeCount = Δ.toGraph.spanningTreeCount := by
  by_cases hV : Nonempty Γ.V
  · obtain ⟨v⟩ := hV
    rw [← segmentalForestCount_singleton Γ v, segmentalForestCount_congr_iso e {v},
      Set.image_singleton, segmentalForestCount_singleton]
  · have hΔ : ¬ Nonempty Δ.V := fun ⟨w⟩ ↦ hV ⟨e.invHom.mapV w⟩
    rw [Graph.spanningTreeCount_def, Graph.spanningTreeCount_def,
      Graph.spanningTreeSets_eq_empty_of_not_connected (fun h ↦ hV ⟨h.nonempty.some⟩),
      Graph.spanningTreeSets_eq_empty_of_not_connected (fun h ↦ hΔ ⟨h.nonempty.some⟩)]
    simp

end SegmentalForests

/-! ### 3. Multi-Sheet Edge-Partition Gluing Lemmas -/

section EdgePartition

section SinglePieceHelpers

variable {Γ : SerreGraph}

private def inducedRestrictSubgraph (V' : Set Γ.V) (E' F : Set Γ.Edge) : Graph Γ.V Γ.Edge :=
  ((Γ.toGraph.restrict F).restrict E').induce V'

private theorem inducedRestrictSubgraph_le (V' : Set Γ.V) (E' F : Set Γ.Edge) :
    inducedRestrictSubgraph V' E' F ≤ Γ.toGraph.restrict F :=
  (Graph.induce_le fun _ _ ↦ by simp).trans Graph.restrict_le

variable {R V' : Set Γ.V} {E' : Set Γ.Edge}
variable (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V')
include hVE

private def inducedInclusion : (inducedSubgraph Γ V' E' hVE).Hom Γ :=
  ⟨Subtype.val, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def inducedEdgeEquiv : (inducedSubgraph Γ V' E' hVE).Edge ≃ E' :=
  Equiv.ofBijective
    (fun q ↦ ⟨homMapEdge (inducedInclusion hVE) q, by
      obtain ⟨e, rfl⟩ := (inducedSubgraph Γ V' E' hVE).edge_surjective q
      rw [homMapEdge_edge]; exact e.2⟩)
    ⟨fun _ _ h ↦ homMapEdge_injective (inducedInclusion hVE) Subtype.val_injective
        (congrArg Subtype.val h),
      fun ⟨q, hq⟩ ↦ by
        obtain ⟨e, rfl⟩ := Γ.edge_surjective q
        let e' : (inducedSubgraph Γ V' E' hVE).E := ⟨e, hq⟩
        exact ⟨(inducedSubgraph Γ V' E' hVE).edge e',
          Subtype.ext (homMapEdge_edge (inducedInclusion hVE) e')⟩⟩

private theorem endpoints_mem_of_isLink_mem {q : Γ.Edge} {x y : Γ.V}
    (hq : q ∈ E') (hlink : Γ.toGraph.IsLink q x y) : x ∈ V' ∧ y ∈ V' := by
  obtain ⟨d, rfl⟩ := Γ.edge_surjective q
  have hends : s(Γ.src d, Γ.tgt d) = s(x, y) := by simpa [Γ.toGraph_isLink] using hlink
  obtain ⟨hs, ht⟩ := hVE hq
  rcases Sym2.eq_iff.mp hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨hs, ht⟩, ⟨ht, hs⟩]

private theorem inducedRestrictSubgraph_isLink_iff (F : Set Γ.Edge) (q : Γ.Edge) (x y : Γ.V) :
    (inducedRestrictSubgraph V' E' F).IsLink q x y ↔ q ∈ E' ∧ q ∈ F ∧ Γ.toGraph.IsLink q x y := by
  simp only [inducedRestrictSubgraph, Graph.induce_isLink, Graph.restrict_isLink]
  refine ⟨fun ⟨h, _, _⟩ ↦ h, fun ⟨hqE, hqF, hlink⟩ ↦ ?_⟩
  obtain ⟨hx, hy⟩ := endpoints_mem_of_isLink_mem hVE hqE hlink
  exact ⟨⟨hqE, hqF, hlink⟩, hx, hy⟩

private theorem inducedRestrictSubgraph_edgeSet (F : Set Γ.Edge) :
    E(inducedRestrictSubgraph V' E' F) = E' ∩ F := by
  ext q
  simp only [Graph.edge_mem_iff_exists_isLink, inducedRestrictSubgraph_isLink_iff hVE,
    Set.mem_inter_iff]
  refine ⟨fun ⟨_, _, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q; exact ⟨Γ.src e, Γ.tgt e, h1, h2, by simp⟩

private noncomputable def inducedSubgraphRestrictIso (F : Set Γ.Edge) :
    Graph.Iso ((inducedSubgraph Γ V' E' hVE).toGraph.restrict
        ((fun q ↦ (inducedEdgeEquiv hVE q).1) ⁻¹' F))
      (inducedRestrictSubgraph V' E' F) where
  vertexEquiv := ⟨fun ⟨u, _⟩ ↦ ⟨u.1, u.2⟩,
    fun ⟨u, hu⟩ ↦ ⟨⟨u, hu⟩, mem_vRestrict (inducedSubgraph Γ V' E' hVE) _ ⟨u, hu⟩⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  edgeEquiv := ⟨fun ⟨q, hq⟩ ↦ ⟨(inducedEdgeEquiv hVE q).1, by
      rw [inducedRestrictSubgraph_edgeSet hVE]
      exact ⟨(inducedEdgeEquiv hVE q).2, by simpa [Graph.edgeSet_restrict] using hq⟩⟩,
    fun ⟨q, hq⟩ ↦ by
      rw [inducedRestrictSubgraph_edgeSet hVE] at hq
      refine ⟨(inducedEdgeEquiv hVE).symm ⟨q, hq.1⟩, ?_⟩
      simp only [Graph.edgeSet_restrict, SerreGraph.edgeSet_toGraph, Set.univ_inter,
        Set.mem_preimage]; simpa using hq.2,
    fun ⟨_, _⟩ ↦ Subtype.ext (by simp), fun ⟨_, _⟩ ↦ Subtype.ext (by simp)⟩
  map_isLink_iff := fun ⟨q, _⟩ ⟨⟨x, hx⟩, _⟩ ⟨⟨y, hy⟩, _⟩ ↦ by
    rw [inducedRestrictSubgraph_isLink_iff hVE]
    change ((inducedEdgeEquiv hVE q).1 ∈ E' ∧ (inducedEdgeEquiv hVE q).1 ∈ F ∧
        Γ.toGraph.IsLink (inducedEdgeEquiv hVE q).1 x y) ↔
      ((inducedEdgeEquiv hVE q).1 ∈ F ∧
        (inducedSubgraph Γ V' E' hVE).toGraph.IsLink q ⟨x, hx⟩ ⟨y, hy⟩)
    rw [and_iff_right (inducedEdgeEquiv hVE q).2]
    exact and_congr_right fun _ ↦
      homMapEdge_isLink_iff (inducedInclusion hVE) Subtype.val_injective q ⟨x, hx⟩ ⟨y, hy⟩

private theorem not_isCycle_of_piece_edges {F : Set Γ.Edge}
    (hF : (inducedRestrictSubgraph V' E' F).IsForest) {u : Γ.V}
    (c : (Γ.toGraph.restrict F).Walk u u) (hc : c.IsCycle) (hE : ∀ f ∈ c.edges, f ∈ E') : False :=
  have hle := inducedRestrictSubgraph_le V' E' F
  have htr : ∀ f, f ∈ c.edges → f ∈ E(inducedRestrictSubgraph V' E' F) := fun f hf ↦ by
    rw [inducedRestrictSubgraph_edgeSet hVE]; exact ⟨hE f hf, (c.edges_subset_edgeSet hf).2⟩
  Graph.isForest_def.mp hF (c.transfer hle htr) ((Graph.Walk.isCycle_transfer hle c htr).mpr hc)

private theorem inducedSubgraph_isSegmentalForest_iff (F : Set Γ.Edge) :
    IsSegmentalForest (inducedSubgraph Γ V' E' hVE) {u | u.1 ∈ R}
        ((fun q ↦ (inducedEdgeEquiv hVE q).1) ⁻¹' F) ↔
      (inducedRestrictSubgraph V' E' F).IsForest ∧
        ∀ u ∈ V', ∃! r, r ∈ R ∧ (inducedRestrictSubgraph V' E' F).Reachable u r := by
  let Δ := inducedSubgraph Γ V' E' hVE
  let hiso := inducedSubgraphRestrictIso hVE F
  have hreach : ∀ {u r : Γ.V} (hu : u ∈ V') (hr : r ∈ V'),
      (inducedRestrictSubgraph V' E' F).Reachable u r ↔
        (Δ.toGraph.restrict ((fun q ↦ (inducedEdgeEquiv hVE q).1) ⁻¹' F)).Reachable
          ⟨u, hu⟩ ⟨r, hr⟩ := fun {u r} hu hr ↦
    hiso.reachable_iff ⟨⟨u, hu⟩, mem_vRestrict Δ _ ⟨u, hu⟩⟩ ⟨⟨r, hr⟩, mem_vRestrict Δ _ ⟨r, hr⟩⟩
  rw [isSegmentalForest_def]
  refine and_congr hiso.isForest_iff.symm ⟨fun hall u hu ↦ ?_, fun hall ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨⟨r, hrV⟩, ⟨hrR, hur⟩, huniq⟩ := hall ⟨u, hu⟩
    exact ⟨r, ⟨hrR, (hreach hu hrV).mpr hur⟩, fun r' ⟨hr'R, hur'⟩ ↦ congrArg Subtype.val
      (huniq ⟨r', hur'.right_mem⟩ ⟨hr'R, (hreach hu hur'.right_mem).mp hur'⟩)⟩
  · obtain ⟨r, ⟨hrR, hur⟩, huniq⟩ := hall u hu
    exact ⟨⟨r, hur.right_mem⟩, ⟨hrR, (hreach hu hur.right_mem).mp hur⟩,
      fun ⟨r', hr'V⟩ ⟨hr'R, hur''⟩ ↦ Subtype.ext (huniq r' ⟨hr'R, (hreach hu hr'V).mpr hur''⟩)⟩

end SinglePieceHelpers

private theorem walk_exists_prefix_first_mem {α β : Type*} {G : Graph α β} {a b : α}
    (w : G.Walk a b) (R : Set α) (hb : b ∈ R) :
    ∃ (r' : α) (w₁ : G.Walk a r') (w₂ : G.Walk r' b),
      r' ∈ R ∧ w = w₁.append w₂ ∧ ∀ z ∈ w₁.support.dropLast, z ∉ R := by
  induction w with
  | nil => exact ⟨_, .nil, .nil, hb, by simp, by simp⟩
  | @cons a _ _ e he w' ih =>
    by_cases ha : a ∈ R
    · exact ⟨a, .nil, .cons e he w', ha, by simp, by simp⟩
    · obtain ⟨r', w₁, w₂, hr', rfl, havoid⟩ := ih hb
      refine ⟨r', .cons e he w₁, w₂, hr', by simp, fun z hz ↦ ?_⟩
      rw [Graph.Walk.support_cons, List.dropLast_cons_of_ne_nil w₁.support_ne_nil,
        List.mem_cons] at hz
      exact hz.elim (fun h ↦ h ▸ ha) (havoid z)

private theorem rotate_isCycle {α β : Type*} {G : Graph α β} {u z : α}
    {c : G.Walk u u} (hc : c.IsCycle) (hz : z ∈ c.support) : ∃ c₀ : G.Walk z z, c₀.IsCycle := by
  obtain ⟨q, r, rfl⟩ := Graph.Walk.mem_support_iff_exists_append.mp hz
  refine ⟨r.append q, (Graph.Walk.isCycle_def _).mpr ⟨fun hnil ↦ hc.ne_nil ?_, ?_, ?_⟩⟩
  · have hlen : (r.append q).length = 0 := by rw [hnil, Graph.Walk.length_nil]
    rw [Graph.Walk.length_append] at hlen
    exact (Graph.Walk.length_eq_zero_iff.mp (by rw [Graph.Walk.length_append]; omega)).eq_nil
  · exact (by simpa only [Graph.Walk.edges_append] using List.perm_append_comm :
      (r.append q).edges.Perm (q.append r).edges).nodup_iff.mpr
        ((Graph.Walk.isTrail_def _).mp hc.isTrail)
  · have hdl := (q.append r).tail_support_perm_dropLast_support.nodup_iff.mp hc.support_tail_nodup
    have hperm : (r.append q).support.dropLast.Perm (q.append r).support.dropLast := by
      rw [Graph.Walk.support_append_eq_support_dropLast_append,
        List.dropLast_append_of_ne_nil q.support_ne_nil,
        Graph.Walk.support_append_eq_support_dropLast_append,
        List.dropLast_append_of_ne_nil r.support_ne_nil]
      exact List.perm_append_comm
    exact (r.append q).tail_support_perm_dropLast_support.nodup_iff.mpr (hperm.nodup_iff.mpr hdl)

section MultiPieceHelpers

variable {Γ : SerreGraph} {R : Set Γ.V} {ι : Type*} {V : ι → Set Γ.V} {E : ι → Set Γ.Edge}
variable (hVE : ∀ i {e : Γ.E}, Γ.edge e ∈ E i → Γ.src e ∈ V i ∧ Γ.tgt e ∈ V i)
variable (hE_cover : ∀ q : Γ.Edge, ∃ i, q ∈ E i)
variable (hV_inter : ∀ ⦃i j⦄, i ≠ j → V i ∩ V j ⊆ R)
include hVE hE_cover hV_inter

private theorem walk_stay_in_piece {F : Set Γ.Edge} {i : ι} {a b : Γ.V} (ha : a ∈ V i)
    (w : (Γ.toGraph.restrict F).Walk a b) (havoid : ∀ z ∈ w.support.dropLast, z ∉ R) :
    (∀ e ∈ w.edges, e ∈ E i) ∧ (inducedRestrictSubgraph (V i) (E i) F).Reachable a b := by
  induction w with
  | nil => exact ⟨by simp, Graph.Reachable.refl ha⟩
  | @cons a x _ e he w' ih =>
    have haR : a ∉ R := havoid a (by
      rw [Graph.Walk.support_cons, List.dropLast_cons_of_ne_nil w'.support_ne_nil]
      exact List.mem_cons_self)
    have havoid' : ∀ z ∈ w'.support.dropLast, z ∉ R := fun z hz ↦ havoid z (by
      rw [Graph.Walk.support_cons, List.dropLast_cons_of_ne_nil w'.support_ne_nil]
      exact List.mem_cons_of_mem _ hz)
    obtain ⟨j, hej⟩ := hE_cover e
    have haxj := endpoints_mem_of_isLink_mem (hVE j) hej he.2
    obtain rfl : j = i := by_contra fun hne ↦ haR (hV_inter hne ⟨haxj.1, ha⟩)
    obtain ⟨hw'E, hreach'⟩ := ih haxj.2 havoid'
    have hlink := (inducedRestrictSubgraph_isLink_iff (hVE j) F e a x).mpr ⟨hej, he.1, he.2⟩
    exact ⟨fun f hf ↦ by
        rw [Graph.Walk.edges_cons, List.mem_cons] at hf
        exact hf.elim (fun h ↦ h ▸ hej) (hw'E f),
      hlink.reachable.trans hreach'⟩

private theorem walk_cons_stay_in_piece {F : Set Γ.Edge} {a x b : Γ.V} {e : Γ.Edge}
    (he : (Γ.toGraph.restrict F).IsLink e a x) (w' : (Γ.toGraph.restrict F).Walk x b)
    (havoid : ∀ z ∈ w'.support.dropLast, z ∉ R) :
    ∃ i : ι, (∀ f ∈ (Graph.Walk.cons e he w').edges, f ∈ E i) ∧
      (inducedRestrictSubgraph (V i) (E i) F).Reachable a b := by
  obtain ⟨i, hei⟩ := hE_cover e
  have haxi := endpoints_mem_of_isLink_mem (hVE i) hei he.2
  obtain ⟨hw'E, hreach'⟩ := walk_stay_in_piece hVE hE_cover hV_inter haxi.2 w' havoid
  have hlink := (inducedRestrictSubgraph_isLink_iff (hVE i) F e a x).mpr ⟨hei, he.1, he.2⟩
  exact ⟨i, fun f hf ↦ by
      rw [Graph.Walk.edges_cons, List.mem_cons] at hf
      exact hf.elim (fun h ↦ h ▸ hei) (hw'E f),
    hlink.reachable.trans hreach'⟩

private theorem no_ramified_link_of_pieces {F : Set Γ.Edge}
    (hsep : ∀ i a b, a ∈ R → b ∈ R →
      (inducedRestrictSubgraph (V i) (E i) F).Reachable a b → a = b) :
    ∀ n {a b : Γ.V} (w : (Γ.toGraph.restrict F).Walk a b),
      w.length ≤ n → a ∈ R → b ∈ R → a = b
  | 0, _, _, w, hlen, _, _ => Graph.Walk.eq_of_length_eq_zero (Nat.le_zero.mp hlen)
  | n + 1, a, b, w, hlen, ha, hb => by
    cases w with
    | nil => rfl
    | @cons a _ b e he w' =>
      obtain ⟨r', w₁, w₂, hr', hEq, havoid⟩ := walk_exists_prefix_first_mem w' R hb
      obtain ⟨i, -, hreach⟩ := walk_cons_stay_in_piece hVE hE_cover hV_inter he w₁ havoid
      have hlen₂ : w₂.length ≤ n := by
        have h1 := congrArg Graph.Walk.length hEq
        simp only [Graph.Walk.length_append] at h1
        simp only [Graph.Walk.length_cons] at hlen; omega
      exact (hsep i a r' ha hr' hreach).trans
        (no_ramified_link_of_pieces hsep n w₂ hlen₂ hr' hb)

private noncomputable def edgePartitionEquiv
    (hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j)) :
    Set Γ.Edge ≃ ∀ i : ι, Set (inducedSubgraph Γ (V i) (E i) (hVE i)).Edge where
  toFun F i := (fun q ↦ (inducedEdgeEquiv (hVE i) q).1) ⁻¹' F
  invFun f := ⋃ i : ι, (fun q ↦ (inducedEdgeEquiv (hVE i) q).1) '' (f i)
  left_inv F := by
    ext q; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨_, _, hq', heq⟩ ↦ heq ▸ hq', fun hqF ↦ ?_⟩
    obtain ⟨i, hqi⟩ := hE_cover q
    exact ⟨i, (inducedEdgeEquiv (hVE i)).symm ⟨q, hqi⟩, by simpa using hqF, by simp⟩
  right_inv f := by
    funext i; ext q; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    refine ⟨fun ⟨j, q', hq', heq⟩ ↦ ?_, fun hq ↦ ⟨i, q, hq, rfl⟩⟩
    obtain rfl : j = i := by_contra fun hne ↦ Set.disjoint_left.mp (hE_disj hne)
      (inducedEdgeEquiv (hVE j) q').2 (heq ▸ (inducedEdgeEquiv (hVE i) q).2)
    exact ((inducedEdgeEquiv (hVE j)).injective (Subtype.ext heq)) ▸ hq'

private theorem isSegmentalForest_iff_forall_edgePartition
    (hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j)) (hV_cover : ∀ u : Γ.V, ∃ i, u ∈ V i)
    (F : Set Γ.Edge) :
    IsSegmentalForest Γ R F ↔
      ∀ i : ι, IsSegmentalForest (inducedSubgraph Γ (V i) (E i) (hVE i))
        {u | u.1 ∈ R} (edgePartitionEquiv hVE hE_cover hE_disj F i) := by
  simp_rw [show ∀ i, edgePartitionEquiv hVE hE_cover hE_disj F i =
      (fun q ↦ (inducedEdgeEquiv (hVE i) q).1) ⁻¹' F from fun _ ↦ rfl,
    inducedSubgraph_isSegmentalForest_iff]
  refine ⟨fun hF i ↦ ⟨hF.1.anti (inducedRestrictSubgraph_le (V i) (E i) F), fun u hu ↦ ?_⟩,
    fun hp ↦ ?_⟩
  · by_cases huR : u ∈ R
    · exact ⟨u, ⟨huR, Graph.Reachable.refl hu⟩, fun _ ⟨hrR, hur⟩ ↦ (hF.2 u).unique
        ⟨hrR, hur.mono (inducedRestrictSubgraph_le (V i) (E i) F)⟩
        ⟨huR, Graph.Reachable.refl (mem_vRestrict Γ F u)⟩⟩
    · obtain ⟨r, ⟨hrR, hur⟩, -⟩ := hF.2 u
      obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hur
      obtain ⟨r', w₁, -, hr'R, -, havoid⟩ := walk_exists_prefix_first_mem w R hrR
      obtain ⟨-, hreach'⟩ := walk_stay_in_piece hVE hE_cover hV_inter hu w₁ havoid
      exact ⟨r', ⟨hr'R, hreach'⟩, fun _ ⟨hr''R, hur''⟩ ↦ (hF.2 u).unique
        ⟨hr''R, hur''.mono (inducedRestrictSubgraph_le (V i) (E i) F)⟩
        ⟨hr'R, hreach'.mono (inducedRestrictSubgraph_le (V i) (E i) F)⟩⟩
  · have hsep : ∀ i a b, a ∈ R → b ∈ R →
        (inducedRestrictSubgraph (V i) (E i) F).Reachable a b → a = b := fun i a b ha hb hr ↦
      ((hp i).2 a hr.left_mem).unique ⟨ha, Graph.Reachable.refl hr.left_mem⟩ ⟨hb, hr⟩
    refine ⟨Graph.isForest_def.mpr fun _ c hc ↦ ?_, fun u ↦ ?_⟩
    · by_cases hex : ∃ z ∈ c.support, z ∈ R
      · obtain ⟨z, hz_sup, hzR⟩ := hex
        obtain ⟨c₀, hc₀⟩ := rotate_isCycle hc hz_sup
        cases c₀ with
        | nil => exact hc₀.ne_nil rfl
        | @cons _ _ _ e he c₀' =>
          have hpath := ((Graph.Walk.cons_isCycle_iff e he c₀').mp hc₀).1
          obtain ⟨r', w₁, w₂, hr'R, rfl, havoid⟩ := walk_exists_prefix_first_mem c₀' R hzR
          obtain ⟨i, hE1, hreach1⟩ := walk_cons_stay_in_piece hVE hE_cover hV_inter he w₁ havoid
          obtain rfl : z = r' := hsep i z r' hzR hr'R hreach1
          have hw₂ : w₂ = .nil :=
            (Graph.Walk.isPath_iff_nil.mp (isPath_of_append_right hpath)).eq_nil
          subst hw₂; rw [Graph.Walk.append_nil] at hc₀
          exact not_isCycle_of_piece_edges (hVE i) (hp i).1 _ hc₀ hE1
      · push Not at hex
        cases c with
        | nil => exact hc.ne_nil rfl
        | @cons _ _ _ e he c' =>
          have havoid : ∀ z ∈ c'.support.dropLast, z ∉ R := fun z hz ↦ hex z (by
            rw [Graph.Walk.support_cons]
            exact List.mem_cons_of_mem _ ((List.dropLast_sublist _).subset hz))
          obtain ⟨i, hEi, -⟩ := walk_cons_stay_in_piece hVE hE_cover hV_inter he c' havoid
          exact not_isCycle_of_piece_edges (hVE i) (hp i).1 _ hc hEi
    · obtain ⟨i, hui⟩ := hV_cover u
      obtain ⟨r, ⟨hrR, hur⟩, -⟩ := (hp i).2 u hui
      have hur' := hur.mono (inducedRestrictSubgraph_le (V i) (E i) F)
      refine ⟨r, ⟨hrR, hur'⟩, fun _ ⟨hr'R, hur''⟩ ↦ ?_⟩
      obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hur''.symm.trans hur')
      exact no_ramified_link_of_pieces hVE hE_cover hV_inter hsep w.length w le_rfl hr'R hrR

end MultiPieceHelpers

/-- Bijection between segmental spanning forests of `(Γ, R)` and tuples of segmental spanning
forests of pieces of an edge partition meeting pairwise only inside `R`. -/
noncomputable def segmentalForestSetsEquivPiOfEdgePartition (Γ : SerreGraph) (R : Set Γ.V)
    {ι : Type*} (V : ι → Set Γ.V) (E : ι → Set Γ.Edge)
    (hVE : ∀ i {e : Γ.E}, Γ.edge e ∈ E i → Γ.src e ∈ V i ∧ Γ.tgt e ∈ V i)
    (hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j))
    (hE_cover : ∀ q : Γ.Edge, ∃ i, q ∈ E i) (hV_cover : ∀ u : Γ.V, ∃ i, u ∈ V i)
    (hV_inter : ∀ ⦃i j⦄, i ≠ j → V i ∩ V j ⊆ R) :
    segmentalForestSets Γ R ≃
      ∀ i : ι, segmentalForestSets (inducedSubgraph Γ (V i) (E i) (hVE i)) {u | u.1 ∈ R} :=
  let ePart := edgePartitionEquiv hVE hE_cover hE_disj
  let hiff := isSegmentalForest_iff_forall_edgePartition hVE hE_cover hV_inter hE_disj hV_cover
  { toFun := fun ⟨F, hF⟩ i ↦ ⟨ePart F i, (hiff F).mp hF i⟩
    invFun := fun f ↦ ⟨ePart.symm fun i ↦ (f i).1,
      (hiff _).mpr fun i ↦ by rw [congrFun (ePart.apply_symm_apply _) i]; exact (f i).2⟩
    left_inv := fun ⟨F, _⟩ ↦ Subtype.ext (ePart.symm_apply_apply F)
    right_inv := fun _ ↦ funext fun i ↦ Subtype.ext (congrFun (ePart.apply_symm_apply _) i) }

/-- Product formula for segmental spanning forest counts under a finite edge partition into
induced subgraphs meeting pairwise only inside `R`. -/
theorem segmentalForestCount_eq_prod_of_edgePartition_same_ramified
    (Γ : SerreGraph) (R : Set Γ.V) {ι : Type*} [Fintype ι]
    (V : ι → Set Γ.V) (E : ι → Set Γ.Edge)
    (hVE : ∀ i {e : Γ.E}, Γ.edge e ∈ E i → Γ.src e ∈ V i ∧ Γ.tgt e ∈ V i)
    (hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j))
    (hE_cover : ∀ q : Γ.Edge, ∃ i, q ∈ E i) (hV_cover : ∀ u : Γ.V, ∃ i, u ∈ V i)
    (hV_inter : ∀ ⦃i j⦄, i ≠ j → V i ∩ V j ⊆ R) :
    segmentalForestCount Γ R =
      ∏ i : ι, segmentalForestCount (inducedSubgraph Γ (V i) (E i) (hVE i)) {u | u.1 ∈ R} := by
  simp only [segmentalForestCount_def, ← Nat.card_coe_set_eq]
  rw [Nat.card_congr
    (segmentalForestSetsEquivPiOfEdgePartition Γ R V E hVE hE_disj hE_cover hV_cover hV_inter),
    Nat.card_pi]

private theorem exists_bridge_sdiff_isSegmentalForest_pair {Γ : SerreGraph}
    {v₁ v₂ : Γ.V} (hne : v₁ ≠ v₂) {T : Set Γ.Edge} (hT : T ∈ Γ.toGraph.spanningTreeSets) :
    ∃ (e : Γ.Edge) (x : Γ.V), e ∈ T ∧ Γ.toGraph.IsLink e v₁ x ∧
      IsSegmentalForest Γ {v₁, v₂} (T \ {e}) ∧ (Γ.toGraph.restrict (T \ {e})).Reachable x v₂ := by
  have hsdiff : ({v₁, v₂} : Set Γ.V) \ {v₁} = {v₂} := by
    ext u; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hne1⟩ ↦ h.resolve_left hne1, fun h ↦ ⟨Or.inr h, h ▸ hne.symm⟩⟩
  have hF' : IsSegmentalForest Γ (({v₁, v₂} : Set Γ.V) \ {v₁}) T := by
    rw [hsdiff, isSegmentalForest_singleton_iff]; exact hT
  obtain ⟨e, x, r₁, heT, hr₁, hlink, hF, hxr₁⟩ :=
    exists_sdiff_bridge_isSegmentalForest (Set.mem_insert v₁ _) hF'
  rw [hsdiff, Set.mem_singleton_iff] at hr₁; subst hr₁
  exact ⟨e, x, heT, hlink, hF, hxr₁⟩

private theorem mem_spanningTreeSets_insert_of_isSegmentalForest_pair {Γ : SerreGraph}
    {v₁ v₂ : Γ.V} (hne : v₁ ≠ v₂) {F : Set Γ.Edge} (hF : IsSegmentalForest Γ {v₁, v₂} F)
    {e : Γ.Edge} {x y : Γ.V} (he : Γ.toGraph.IsLink e x y)
    (hx : (Γ.toGraph.restrict F).Reachable x v₁) (hy : (Γ.toGraph.restrict F).Reachable y v₂) :
    insert e F ∈ Γ.toGraph.spanningTreeSets := by
  obtain ⟨hFor, hnr, hall⟩ := (isSegmentalForest_pair_iff Γ hne F).mp hF
  have heF : e ∉ F := fun h ↦ by
    have hlink : (Γ.toGraph.restrict F).IsLink e x y := by
      rw [Graph.restrict_isLink]; exact ⟨h, he⟩
    exact hnr (hx.symm.trans (hlink.reachable.trans hy))
  have hle : Γ.toGraph.restrict F ≤ Γ.toGraph.restrict (insert e F) :=
    Γ.toGraph.restrict_mono_right (Set.subset_insert e F)
  have hlink' : (Γ.toGraph.restrict (insert e F)).IsLink e x y := by
    rw [Graph.restrict_isLink]; exact ⟨Set.mem_insert e F, he⟩
  have h12 : (Γ.toGraph.restrict (insert e F)).Reachable v₁ v₂ :=
    (hx.symm.mono hle).trans (hlink'.reachable.trans (hy.mono hle))
  rw [Graph.mem_spanningTreeSets_iff, Graph.isSpanningTree_def, Graph.isTree_def]
  refine ⟨by simp, Γ.toGraph.restrict_isSpanningSubgraph _,
    Graph.connected_iff_forall_reachable.mpr ⟨⟨v₁, mem_vRestrict Γ _ v₁⟩, fun a b _ _ ↦ ?_⟩,
    by_contra fun hnot ↦ hnr (hx.symm.trans
      ((hFor.reachable_restrict_of_not_isForest_insert he heF hnot).trans hy))⟩
  have hto : ∀ u, (Γ.toGraph.restrict (insert e F)).Reachable u v₁ := fun u ↦
    (hall u).elim (·.mono hle) fun h ↦ (h.mono hle).trans h12.symm
  exact (hto a).trans (hto b).symm

/-- Sum-product formula for the spanning-tree count of `Γ` under a finite edge partition into
induced subgraphs meeting pairwise in a pair `{v₁, v₂}` (`v₁ ≠ v₂`) contained in every piece. -/
theorem spanningTreeCount_eq_sum_of_edgePartition_pair
    (Γ : SerreGraph) [Finite Γ.Edge] {v₁ v₂ : Γ.V} (hne : v₁ ≠ v₂)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Set Γ.V) (E : ι → Set Γ.Edge)
    (hVE : ∀ i {e : Γ.E}, Γ.edge e ∈ E i → Γ.src e ∈ V i ∧ Γ.tgt e ∈ V i)
    (hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j))
    (hE_cover : ∀ q : Γ.Edge, ∃ i, q ∈ E i) (hV_cover : ∀ u : Γ.V, ∃ i, u ∈ V i)
    (hR_sub : ∀ i, v₁ ∈ V i ∧ v₂ ∈ V i)
    (hV_inter : ∀ ⦃i j⦄, i ≠ j → V i ∩ V j ⊆ ({v₁, v₂} : Set Γ.V)) :
    Γ.toGraph.spanningTreeCount =
      ∑ i₀ : ι, (inducedSubgraph Γ (V i₀) (E i₀) (hVE i₀)).toGraph.spanningTreeCount *
        ∏ i ∈ Finset.univ.erase i₀,
          segmentalForestCount (inducedSubgraph Γ (V i) (E i) (hVE i))
            {u | u.1 ∈ ({v₁, v₂} : Set Γ.V)} := by
  classical
  let R : Set Γ.V := {v₁, v₂}
  let Δ := fun i ↦ inducedSubgraph Γ (V i) (E i) (hVE i)
  let ePart := edgePartitionEquiv hVE hE_cover hE_disj
  have hR_pair : ∀ i, ({u : (Δ i).V | u.1 ∈ R} : Set (Δ i).V) =
      {⟨v₁, (hR_sub i).1⟩, ⟨v₂, (hR_sub i).2⟩} := fun i ↦ by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, R]
    exact ⟨fun h ↦ h.imp (Subtype.ext ·) (Subtype.ext ·),
      fun h ↦ h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  have hne' : ∀ i, (⟨v₁, (hR_sub i).1⟩ : (Δ i).V) ≠ ⟨v₂, (hR_sub i).2⟩ :=
    fun _ h ↦ hne (congrArg Subtype.val h)
  have hreach_mono : ∀ (i : ι) (F : Set Γ.Edge) {a b : (Δ i).V},
      ((Δ i).toGraph.restrict (ePart F i)).Reachable a b →
        (Γ.toGraph.restrict F).Reachable a.1 b.1 := fun i F {a b} h ↦
    (((inducedSubgraphRestrictIso (hVE i) F).reachable_iff
      ⟨a, mem_vRestrict (Δ i) _ a⟩ ⟨b, mem_vRestrict (Δ i) _ b⟩).mpr h).mono
      (inducedRestrictSubgraph_le (V i) (E i) F)
  have hpart_ne : ∀ (T : Set Γ.Edge) {e : Γ.Edge} {i₀ i : ι}, e ∈ E i₀ → i ≠ i₀ →
      ePart (T \ {e}) i = ePart T i := fun T {e i₀ i} he hi ↦ by
    ext q; simp only [ePart, edgePartitionEquiv, Equiv.coe_fn_mk, Set.mem_preimage, Set.mem_sdiff,
      Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro _ hEq
    exact Set.disjoint_left.mp (hE_disj hi) (inducedEdgeEquiv (hVE i) q).2 (hEq ▸ he)
  have hpart_eq : ∀ (T : Set Γ.Edge) {e : Γ.Edge} {i₀ : ι} (he : e ∈ E i₀),
      ePart (T \ {e}) i₀ = ePart T i₀ \ {(inducedEdgeEquiv (hVE i₀)).symm ⟨e, he⟩} :=
    fun T {e i₀} he ↦ by
      ext q; simp only [ePart, edgePartitionEquiv, Equiv.coe_fn_mk, Set.mem_preimage,
        Set.mem_sdiff, Set.mem_singleton_iff]
      exact and_congr_right fun _ ↦ not_congr
        ⟨fun h ↦ (inducedEdgeEquiv (hVE i₀)).injective (by simpa using Subtype.ext h),
          fun h ↦ by simp [h]⟩
  have hchar : ∀ T : Set Γ.Edge,
      T ∈ Γ.toGraph.spanningTreeSets ↔
        ∃ i₀ : ι, ePart T i₀ ∈ (Δ i₀).toGraph.spanningTreeSets ∧
          ∀ i, i ≠ i₀ → IsSegmentalForest (Δ i) {u | u.1 ∈ R} (ePart T i) := fun T ↦ by
    constructor
    · intro hT
      obtain ⟨e₀, x, he₀T, he₀link, hF, hxv₂⟩ := exists_bridge_sdiff_isSegmentalForest_pair hne hT
      obtain ⟨i₀, he₀E⟩ := hE_cover e₀
      have hF_all := (isSegmentalForest_iff_forall_edgePartition hVE hE_cover hV_inter hE_disj
        hV_cover (T \ {e₀})).mp hF
      refine ⟨i₀, ?_, fun i hi ↦ hpart_ne T he₀E hi ▸ hF_all i⟩
      have hxV : x ∈ V i₀ := (endpoints_mem_of_isLink_mem (hVE i₀) he₀E he₀link).2
      let e₀' := (inducedEdgeEquiv (hVE i₀)).symm ⟨e₀, he₀E⟩
      have he₀'in : e₀' ∈ ePart T i₀ := by simpa [ePart, edgePartitionEquiv, e₀'] using he₀T
      have hF_i₀ : IsSegmentalForest (Δ i₀) {⟨v₁, (hR_sub i₀).1⟩, ⟨v₂, (hR_sub i₀).2⟩}
          (ePart (T \ {e₀}) i₀) := hR_pair i₀ ▸ hF_all i₀
      have hlink' : (Δ i₀).toGraph.IsLink e₀' ⟨v₁, (hR_sub i₀).1⟩ ⟨x, hxV⟩ :=
        (homMapEdge_isLink_iff (inducedInclusion (hVE i₀)) Subtype.val_injective e₀' _ _).mp
          (by change Γ.toGraph.IsLink (inducedEdgeEquiv (hVE i₀) e₀').1 v₁ x
              simpa [e₀'] using he₀link)
      have hx_reach : ((Δ i₀).toGraph.restrict (ePart (T \ {e₀}) i₀)).Reachable
          ⟨x, hxV⟩ ⟨v₂, (hR_sub i₀).2⟩ :=
        (((isSegmentalForest_pair_iff (Δ i₀) (hne' i₀) _).mp hF_i₀).2.2 ⟨x, hxV⟩).resolve_left
          fun h1 ↦ ((isSegmentalForest_pair_iff Γ hne _).mp hF).2.1
            ((hreach_mono i₀ (T \ {e₀}) h1).symm.trans hxv₂)
      rw [← Set.insert_eq_of_mem he₀'in, ← Set.insert_sdiff_singleton, ← hpart_eq T he₀E]
      exact mem_spanningTreeSets_insert_of_isSegmentalForest_pair (hne' i₀) hF_i₀ hlink'
        (Graph.Reachable.refl (mem_vRestrict (Δ i₀) _ _)) hx_reach
    · rintro ⟨i₀, hT₀, hseg⟩
      obtain ⟨e₀', ⟨x, hxV⟩, he₀'T, he₀'link, hF₀, hxv₂'⟩ :=
        exists_bridge_sdiff_isSegmentalForest_pair (hne' i₀) hT₀
      let e₀ := (inducedEdgeEquiv (hVE i₀) e₀').1
      have he₀E : e₀ ∈ E i₀ := (inducedEdgeEquiv (hVE i₀) e₀').2
      have he₀T : e₀ ∈ T := by simpa [ePart, edgePartitionEquiv, e₀] using he₀'T
      have hEq : ePart (T \ {e₀}) i₀ = ePart T i₀ \ {e₀'} := by
        rw [hpart_eq T he₀E, (inducedEdgeEquiv (hVE i₀)).symm_apply_apply]
      have hF_all : IsSegmentalForest Γ R (T \ {e₀}) :=
        (isSegmentalForest_iff_forall_edgePartition hVE hE_cover hV_inter hE_disj hV_cover
          (T \ {e₀})).mpr fun i ↦ by
            by_cases hi : i = i₀
            · subst hi; rw [hEq, hR_pair i]; exact hF₀
            · rw [hpart_ne T he₀E hi]; exact hseg i hi
      have he₀link : Γ.toGraph.IsLink e₀ v₁ x :=
        (homMapEdge_isLink_iff (inducedInclusion (hVE i₀)) Subtype.val_injective e₀' _ _).mpr
          he₀'link
      rw [← Set.insert_eq_of_mem he₀T, ← Set.insert_sdiff_singleton]
      exact mem_spanningTreeSets_insert_of_isSegmentalForest_pair hne hF_all he₀link
        (Graph.Reachable.refl (mem_vRestrict Γ _ v₁))
        (hreach_mono i₀ (T \ {e₀}) (hEq.symm ▸ hxv₂'))
  let S : ι → Set (Set Γ.Edge) := fun i₀ ↦
    {T | ePart T i₀ ∈ (Δ i₀).toGraph.spanningTreeSets ∧
      ∀ i, i ≠ i₀ → IsSegmentalForest (Δ i) {u | u.1 ∈ R} (ePart T i)}
  have hfinT : Γ.toGraph.spanningTreeSets.Finite := Set.toFinite _
  have hfinS : ∀ i₀, (S i₀).Finite := fun _ ↦ Set.toFinite _
  have htoFin : hfinT.toFinset = Finset.univ.biUnion fun i₀ ↦ (hfinS i₀).toFinset := by
    ext T; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, S,
      Set.mem_ofPred_eq, hchar]
  have hpw : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint fun i₀ ↦ (hfinS i₀).toFinset :=
    fun i₁ _ i₂ _ hne_i ↦ Finset.disjoint_left.mpr fun T h1 h2 ↦ by
      simp only [Set.Finite.mem_toFinset, S, Set.mem_ofPred_eq] at h1 h2
      exact ((isSegmentalForest_pair_iff (Δ i₁) (hne' i₁) _).mp
        (hR_pair i₁ ▸ h2.2 i₁ hne_i)).2.1
        (h1.1.2.isTree.connected.reachable (mem_vRestrict (Δ i₁) _ _) (mem_vRestrict (Δ i₁) _ _))
  rw [Graph.spanningTreeCount_def, Set.ncard_eq_toFinset_card _ hfinT, htoFin,
    Finset.card_biUnion hpw]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  let eFiber : S i₀ ≃ (Δ i₀).toGraph.spanningTreeSets ×
      ∀ i : {i : ι // i ∈ Finset.univ.erase i₀}, segmentalForestSets (Δ i.1) {u | u.1 ∈ R} :=
    { toFun := fun ⟨T, hT⟩ ↦
        (⟨ePart T i₀, hT.1⟩, fun ⟨i, hi⟩ ↦ ⟨ePart T i, hT.2 i (Finset.ne_of_mem_erase hi)⟩)
      invFun := fun ⟨T₀, f⟩ ↦
        let g : ∀ i, Set (Δ i).Edge := fun i ↦
          if hi : i = i₀ then hi ▸ T₀.1
          else (f ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩).1
        ⟨ePart.symm g, by
          have hg := fun i ↦ congrFun (ePart.apply_symm_apply g) i
          refine ⟨by rw [hg i₀]; simp [g], fun i hi ↦ ?_⟩
          rw [hg i]; simp only [g, dite_eq_right, hi, not_false_eq_true]
          exact (f ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩).2⟩
      left_inv := fun ⟨T, _⟩ ↦ Subtype.ext (by
        change ePart.symm _ = T
        refine ePart.symm_apply_eq.mpr (funext fun i ↦ ?_)
        split_ifs with hi <;> [subst hi; skip] <;> rfl)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext
        (Subtype.ext (by simp [congrFun (ePart.apply_symm_apply _) i₀]))
        (funext fun ⟨i, hi⟩ ↦ Subtype.ext (by
          simp [Finset.ne_of_mem_erase hi, congrFun (ePart.apply_symm_apply _) i])) }
  rw [← Set.ncard_eq_toFinset_card _ (hfinS i₀), ← Nat.card_coe_set_eq, Nat.card_congr eFiber,
    Nat.card_prod, Nat.card_pi, Finset.prod_coe_sort (Finset.univ.erase i₀)
      (fun i ↦ Nat.card (segmentalForestSets (Δ i) {u | u.1 ∈ R}))]
  simp only [Graph.spanningTreeCount_def, segmentalForestCount_def, ← Nat.card_coe_set_eq, R, Δ]

end EdgePartition

/-! ### 4. Gluing of Graphs Along Ramified Vertices -/

section Gluing

private def sumQuotGraph (Γ₁ Γ₂ : SerreGraph) (s : Setoid (Γ₁.V ⊕ Γ₂.V)) : SerreGraph where
  V := Quotient s
  E := Γ₁.E ⊕ Γ₂.E
  src := Sum.elim (fun e ↦ Quotient.mk s (.inl (Γ₁.src e)))
    (fun e ↦ Quotient.mk s (.inr (Γ₂.src e)))
  rev := Sum.map Γ₁.rev Γ₂.rev
  rev_rev e := by cases e <;> simp
  rev_ne e h := by
    cases e with
    | inl d => exact Γ₁.rev_ne d (Sum.inl.inj h)
    | inr d => exact Γ₂.rev_ne d (Sum.inr.inj h)

private theorem hom_mem_range_of_mem_edge_image {Γ₁ L : SerreGraph} (φ : Γ₁.Hom L)
    {e : L.E} (he : L.edge e ∈ L.edge '' Set.range φ.mapE) : ∃ d : Γ₁.E, e = φ.mapE d := by
  obtain ⟨_, ⟨d, rfl⟩, hEq⟩ := he
  rcases (L.edge_eq_iff (φ.mapE d) e).mp hEq with rfl | hrev
  · exact ⟨d, rfl⟩
  · have h := congrArg L.rev hrev; rw [L.rev_rev, ← φ.map_rev] at h; exact ⟨Γ₁.rev d, h.symm⟩

private theorem hom_endpoints_mem_range {Γ₁ L : SerreGraph} (φ : Γ₁.Hom L)
    {e : L.E} (he : L.edge e ∈ L.edge '' Set.range φ.mapE) :
    L.src e ∈ Set.range φ.mapV ∧ L.tgt e ∈ Set.range φ.mapV := by
  obtain ⟨d, rfl⟩ := hom_mem_range_of_mem_edge_image φ he
  exact ⟨⟨Γ₁.src d, (φ.map_src d).symm⟩, ⟨Γ₁.tgt d, (hom_map_tgt φ d).symm⟩⟩

private noncomputable def homInducedSegmentalEquiv {Γ₁ L : SerreGraph} (φ : Γ₁.Hom L)
    (hV : Function.Injective φ.mapV) (hE : Function.Injective φ.mapE)
    {R₁ : Set Γ₁.V} {R : Set L.V} (hR : ∀ x : Γ₁.V, x ∈ R₁ ↔ φ.mapV x ∈ R) :
    segmentalForestSets Γ₁ R₁ ≃
      segmentalForestSets
        (inducedSubgraph L (Set.range φ.mapV) (L.edge '' Set.range φ.mapE)
          (hom_endpoints_mem_range φ)) {u | u.1 ∈ R} := by
  let Δ := inducedSubgraph L (Set.range φ.mapV) (L.edge '' Set.range φ.mapE)
    (hom_endpoints_mem_range φ)
  let φ' : Γ₁.Hom Δ :=
    ⟨fun x ↦ ⟨φ.mapV x, x, rfl⟩, fun d ↦ ⟨φ.mapE d, φ.mapE d, ⟨d, rfl⟩, rfl⟩,
      fun d ↦ Subtype.ext (φ.map_src d), fun d ↦ Subtype.ext (φ.map_rev d)⟩
  have hV' : Function.Injective φ'.mapV := fun _ _ h ↦ hV (congrArg Subtype.val h)
  exact segmentalForestSetsEquivOfEquivs
    (Equiv.ofBijective φ'.mapV ⟨hV', fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩)
    (Equiv.ofBijective (homMapEdge φ')
      ⟨homMapEdge_injective φ' (fun _ _ h ↦ hE (congrArg Subtype.val h)), fun q ↦ by
        obtain ⟨⟨e, he⟩, rfl⟩ := Δ.edge_surjective q
        obtain ⟨d, rfl⟩ := hom_mem_range_of_mem_edge_image φ he
        exact ⟨Γ₁.edge d, by rw [homMapEdge_edge]⟩⟩)
    (homMapEdge_isLink_iff φ' hV') hR

private noncomputable def sumQuotGluingEquiv {Γ₁ Γ₂ : SerreGraph}
    (s : Setoid (Γ₁.V ⊕ Γ₂.V)) (R₁ : Set Γ₁.V) (R₂ : Set Γ₂.V)
    (hV₁ : Function.Injective fun x : Γ₁.V ↦ Quotient.mk s (.inl x))
    (hV₂ : Function.Injective fun y : Γ₂.V ↦ Quotient.mk s (.inr y))
    (hcross : ∀ x y, Quotient.mk s (.inl x) = Quotient.mk s (.inr y) → x ∈ R₁ ∧ y ∈ R₂) :
    segmentalForestSets (sumQuotGraph Γ₁ Γ₂ s)
        ((fun x ↦ Quotient.mk s (.inl x)) '' R₁ ∪ (fun y ↦ Quotient.mk s (.inr y)) '' R₂) ≃
      segmentalForestSets Γ₁ R₁ × segmentalForestSets Γ₂ R₂ := by
  let L := sumQuotGraph Γ₁ Γ₂ s
  let R := (fun x ↦ Quotient.mk s (.inl x)) '' R₁ ∪ (fun y ↦ Quotient.mk s (.inr y)) '' R₂
  let φ₁ : Γ₁.Hom L := ⟨fun x ↦ Quotient.mk s (.inl x), Sum.inl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let φ₂ : Γ₂.Hom L := ⟨fun y ↦ Quotient.mk s (.inr y), Sum.inr, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let V : Bool → Set L.V := Bool.rec (Set.range φ₁.mapV) (Set.range φ₂.mapV)
  let E : Bool → Set L.Edge :=
    Bool.rec (L.edge '' Set.range φ₁.mapE) (L.edge '' Set.range φ₂.mapE)
  have hVE : ∀ b {e : L.E}, L.edge e ∈ E b → L.src e ∈ V b ∧ L.tgt e ∈ V b := fun b _ he ↦ by
    cases b <;> [exact hom_endpoints_mem_range φ₁ he; exact hom_endpoints_mem_range φ₂ he]
  have hE_disj : Disjoint (E false) (E true) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with ⟨_, ⟨d₁, rfl⟩, rfl⟩; rcases h2 with ⟨_, ⟨d₂, rfl⟩, hEq⟩
    rcases (L.edge_eq_iff (.inr d₂) (.inl d₁)).mp hEq with h | h <;> cases h
  have hDisj : Pairwise fun b₁ b₂ ↦ Disjoint (E b₁) (E b₂) := fun b₁ b₂ hne ↦ by
    cases b₁ <;> cases b₂ <;> first | exact absurd rfl hne | exact hE_disj | exact hE_disj.symm
  have hECov : ∀ q : L.Edge, ∃ b, q ∈ E b := fun q ↦ by
    obtain ⟨e, rfl⟩ := L.edge_surjective q
    cases e with
    | inl d => exact ⟨false, .inl d, ⟨d, rfl⟩, rfl⟩
    | inr d => exact ⟨true, .inr d, ⟨d, rfl⟩, rfl⟩
  have hVCov : ∀ u : L.V, ∃ b, u ∈ V b := fun u ↦ by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    cases x with | inl a => exact ⟨false, a, rfl⟩ | inr b => exact ⟨true, b, rfl⟩
  have hVInt : ∀ ⦃b₁ b₂ : Bool⦄, b₁ ≠ b₂ → V b₁ ∩ V b₂ ⊆ R := by
    have hint : Set.range φ₁.mapV ∩ Set.range φ₂.mapV ⊆ R := by
      rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩; exact Or.inl ⟨x, (hcross x y hy.symm).1, rfl⟩
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂ <;>
      first | exact absurd rfl hne | exact hint | (rw [Set.inter_comm]; exact hint)
  let ePi := segmentalForestSetsEquivPiOfEdgePartition L R V E hVE hDisj hECov hVCov hVInt
  let eBool : (∀ b : Bool, segmentalForestSets (inducedSubgraph L (V b) (E b) (hVE b))
      {u | u.1 ∈ R}) ≃
      segmentalForestSets (inducedSubgraph L (V false) (E false) (hVE false)) {u | u.1 ∈ R} ×
      segmentalForestSets (inducedSubgraph L (V true) (E true) (hVE true)) {u | u.1 ∈ R} :=
    ⟨fun f ↦ (f false, f true), fun p ↦ Bool.rec p.1 p.2,
      fun _ ↦ funext fun b ↦ by cases b <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let e1 := homInducedSegmentalEquiv φ₁ hV₁ (fun _ _ h ↦ Sum.inl.inj h) (R₁ := R₁) (R := R)
    fun x ↦ ⟨fun hx ↦ Or.inl ⟨x, hx, rfl⟩, fun h ↦ h.elim
      (fun ⟨_, hx', hEq⟩ ↦ (hV₁ hEq) ▸ hx') (fun ⟨_, _, hy⟩ ↦ (hcross x _ hy.symm).1)⟩
  let e2 := homInducedSegmentalEquiv φ₂ hV₂ (fun _ _ h ↦ Sum.inr.inj h) (R₁ := R₂) (R := R)
    fun y ↦ ⟨fun hy ↦ Or.inr ⟨y, hy, rfl⟩, fun h ↦ h.elim
      (fun ⟨_, _, hx⟩ ↦ (hcross _ y hx).2) (fun ⟨_, hy', hEq⟩ ↦ (hV₂ hEq) ▸ hy')⟩
  exact (ePi.trans eBool).trans (Equiv.prodCongr e1.symm e2.symm)

private theorem natCard_image_union {α β γ : Type*} (f₁ : α → γ) (f₂ : β → γ)
    {R₁ : Set α} {R₂ : Set β} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hR₁ : R₁.Finite) (hR₂ : R₂.Finite) :
    Nat.card ↥(f₁ '' R₁ ∪ f₂ '' R₂) + (f₁ '' R₁ ∩ f₂ '' R₂).ncard =
      Nat.card R₁ + Nat.card R₂ := by
  have h := Set.ncard_union_add_ncard_inter (f₁ '' R₁) (f₂ '' R₂) (hR₁.image f₁) (hR₂.image f₂)
  simpa only [Set.ncard_image_of_injective _ hf₁, Set.ncard_image_of_injective _ hf₂,
    ← Nat.card_coe_set_eq] using h

section OneGluing

variable (Γ₁ Γ₂ : SerreGraph) (v₁ : Γ₁.V) (v₂ : Γ₂.V)

/-- The setoid on `Γ₁.V ⊕ Γ₂.V` identifying `Sum.inl v₁` with `Sum.inr v₂`. -/
def oneGluingSetoid : Setoid (Γ₁.V ⊕ Γ₂.V) where
  r x y := x = y ∨ (x = .inl v₁ ∧ y = .inr v₂) ∨ (x = .inr v₂ ∧ y = .inl v₁)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro _ _ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
      trans := by
        rintro _ _ _ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp_all }

/-- The 1-gluing of two Serre graphs along `v₁ : Γ₁.V` and `v₂ : Γ₂.V`. -/
def oneGluing : SerreGraph := sumQuotGraph Γ₁ Γ₂ (oneGluingSetoid Γ₁ Γ₂ v₁ v₂)

/-- Canonical vertex quotient map into the 1-gluing of `Γ₁` and `Γ₂`. -/
def oneGluingMk : Γ₁.V ⊕ Γ₂.V → (oneGluing Γ₁ Γ₂ v₁ v₂).V :=
  Quotient.mk (oneGluingSetoid Γ₁ Γ₂ v₁ v₂)

/-- Characterization of equality in `oneGluingMk`. -/
theorem oneGluingMk_eq_iff (x y : Γ₁.V ⊕ Γ₂.V) :
    oneGluingMk Γ₁ Γ₂ v₁ v₂ x = oneGluingMk Γ₁ Γ₂ v₁ v₂ y ↔
      x = y ∨ (x = .inl v₁ ∧ y = .inr v₂) ∨ (x = .inr v₂ ∧ y = .inl v₁) :=
  Quotient.eq (r := oneGluingSetoid Γ₁ Γ₂ v₁ v₂)

/-- The left vertex inclusion into `oneGluing` is injective. -/
@[simp, grind =]
theorem oneGluingMk_inl_eq_inl_iff (x y : Γ₁.V) :
    oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inl x) = oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inl y) ↔ x = y := by
  simp [oneGluingMk_eq_iff]

/-- The right vertex inclusion into `oneGluing` is injective. -/
@[simp, grind =]
theorem oneGluingMk_inr_eq_inr_iff (x y : Γ₂.V) :
    oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inr x) = oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inr y) ↔ x = y := by
  simp [oneGluingMk_eq_iff]

/-- A left and right vertex are identified in `oneGluing` iff they are `v₁` and `v₂`. -/
@[simp, grind =]
theorem oneGluingMk_inl_eq_inr_iff (x : Γ₁.V) (y : Γ₂.V) :
    oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inl x) = oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inr y) ↔ x = v₁ ∧ y = v₂ := by
  simp [oneGluingMk_eq_iff]

/-- The glued vertices `v₁` and `v₂` coincide in `oneGluing`. -/
theorem oneGluingMk_inl_eq_inr :
    oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inl v₁) = oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inr v₂) :=
  (oneGluingMk_inl_eq_inr_iff Γ₁ Γ₂ v₁ v₂ v₁ v₂).mpr ⟨rfl, rfl⟩

/-- Image of ramified sets `R₁` and `R₂` in `oneGluing Γ₁ Γ₂ v₁ v₂`. -/
def oneGluingRamified (R₁ : Set Γ₁.V) (R₂ : Set Γ₂.V) : Set (oneGluing Γ₁ Γ₂ v₁ v₂).V :=
  (fun x ↦ oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inl x)) '' R₁ ∪
    (fun y ↦ oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inr y)) '' R₂

/-- Unfolding characterization of `oneGluingRamified`. -/
theorem oneGluingRamified_def (R₁ : Set Γ₁.V) (R₂ : Set Γ₂.V) :
    oneGluingRamified Γ₁ Γ₂ v₁ v₂ R₁ R₂ =
      (fun x ↦ oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inl x)) '' R₁ ∪
        (fun y ↦ oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inr y)) '' R₂ := by
  rw [oneGluingRamified]

/-- Membership characterization for `oneGluingRamified`. -/
@[simp, grind =]
theorem mem_oneGluingRamified_iff (R₁ : Set Γ₁.V) (R₂ : Set Γ₂.V)
    (z : (oneGluing Γ₁ Γ₂ v₁ v₂).V) :
    z ∈ oneGluingRamified Γ₁ Γ₂ v₁ v₂ R₁ R₂ ↔
      (∃ x ∈ R₁, oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inl x) = z) ∨
        (∃ y ∈ R₂, oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inr y) = z) := by
  rw [oneGluingRamified]; rfl

/-- Cardinality of the ramified vertex set after 1-gluing along `v₁ ∈ R₁` and `v₂ ∈ R₂`. -/
theorem card_oneGluingRamified {v₁ : Γ₁.V} {v₂ : Γ₂.V} {R₁ : Set Γ₁.V} {R₂ : Set Γ₂.V}
    (hv₁ : v₁ ∈ R₁) (hv₂ : v₂ ∈ R₂) (hR₁ : R₁.Finite) (hR₂ : R₂.Finite) :
    Nat.card (oneGluingRamified Γ₁ Γ₂ v₁ v₂ R₁ R₂) = Nat.card R₁ + Nat.card R₂ - 1 := by
  let f₁ := fun x ↦ oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inl x)
  let f₂ := fun y ↦ oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inr y)
  have hinter : f₁ '' R₁ ∩ f₂ '' R₂ = {f₁ v₁} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨x, _, hxz⟩, ⟨y, _, hyz⟩⟩ ↦ ?_,
      fun hz ↦ ⟨⟨v₁, hv₁, hz.symm⟩, ⟨v₂, hv₂, (oneGluingMk_inl_eq_inr ..).symm.trans hz.symm⟩⟩⟩
    rw [← hxz, ((oneGluingMk_inl_eq_inr_iff ..).mp (hxz.trans hyz.symm)).1]
  have hsum := natCard_image_union f₁ f₂ (fun _ _ h ↦ (oneGluingMk_inl_eq_inl_iff ..).mp h)
    (fun _ _ h ↦ (oneGluingMk_inr_eq_inr_iff ..).mp h) hR₁ hR₂
  rw [hinter, Set.ncard_singleton, ← oneGluingRamified_def] at hsum; omega

/-- Bijection decomposing segmental spanning forests of `oneGluing Γ₁ Γ₂ v₁ v₂` into pairs. -/
noncomputable def segmentalForestSetsOneGluingEquiv {v₁ : Γ₁.V} {v₂ : Γ₂.V}
    {R₁ : Set Γ₁.V} {R₂ : Set Γ₂.V} (hv₁ : v₁ ∈ R₁) (hv₂ : v₂ ∈ R₂) :
    segmentalForestSets (oneGluing Γ₁ Γ₂ v₁ v₂) (oneGluingRamified Γ₁ Γ₂ v₁ v₂ R₁ R₂) ≃
      segmentalForestSets Γ₁ R₁ × segmentalForestSets Γ₂ R₂ :=
  sumQuotGluingEquiv (oneGluingSetoid Γ₁ Γ₂ v₁ v₂) R₁ R₂
    (fun _ _ h ↦ (oneGluingMk_inl_eq_inl_iff ..).mp h)
    (fun _ _ h ↦ (oneGluingMk_inr_eq_inr_iff ..).mp h)
    (fun _ _ h ↦ by obtain ⟨rfl, rfl⟩ := (oneGluingMk_inl_eq_inr_iff ..).mp h; exact ⟨hv₁, hv₂⟩)

/-- General multiplicative formula for segmental spanning forest counts under 1-gluing. -/
theorem segmentalForestCount_oneGluing {v₁ : Γ₁.V} {v₂ : Γ₂.V} {R₁ : Set Γ₁.V} {R₂ : Set Γ₂.V}
    (hv₁ : v₁ ∈ R₁) (hv₂ : v₂ ∈ R₂) :
    segmentalForestCount (oneGluing Γ₁ Γ₂ v₁ v₂) (oneGluingRamified Γ₁ Γ₂ v₁ v₂ R₁ R₂) =
      segmentalForestCount Γ₁ R₁ * segmentalForestCount Γ₂ R₂ := by
  simp only [segmentalForestCount_def, ← Nat.card_coe_set_eq]
  rw [Nat.card_congr (segmentalForestSetsOneGluingEquiv Γ₁ Γ₂ hv₁ hv₂), Nat.card_prod]

/-- Multiplicative gluing formula for two 1-ramified graphs glued at their marked vertices. -/
theorem segmentalForestCount_oneGluing_one_one :
    segmentalForestCount (oneGluing Γ₁ Γ₂ v₁ v₂) (oneGluingRamified Γ₁ Γ₂ v₁ v₂ {v₁} {v₂}) =
      segmentalForestCount Γ₁ {v₁} * segmentalForestCount Γ₂ {v₂} :=
  segmentalForestCount_oneGluing Γ₁ Γ₂ (Set.mem_singleton v₁) (Set.mem_singleton v₂)

/-- The spanning-tree count of a 1-gluing equals the product of the spanning-tree counts. -/
theorem spanningTreeCount_oneGluing :
    (oneGluing Γ₁ Γ₂ v₁ v₂).toGraph.spanningTreeCount =
      Γ₁.toGraph.spanningTreeCount * Γ₂.toGraph.spanningTreeCount := by
  have hsing : oneGluingRamified Γ₁ Γ₂ v₁ v₂ {v₁} {v₂} = {oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inl v₁)} := by
    ext z; simp only [mem_oneGluingRamified_iff, Set.mem_singleton_iff, exists_eq_left,
      oneGluingMk_inl_eq_inr]; tauto
  rw [← segmentalForestCount_singleton (oneGluing Γ₁ Γ₂ v₁ v₂)
      (oneGluingMk Γ₁ Γ₂ v₁ v₂ (.inl v₁)),
    ← hsing, segmentalForestCount_oneGluing_one_one, segmentalForestCount_singleton,
    segmentalForestCount_singleton]

/-- Multiplicative gluing formula for a 1-ramified graph 1-glued to a 2-ramified graph. -/
theorem segmentalForestCount_oneGluing_one_two (w₂ : Γ₂.V) :
    segmentalForestCount (oneGluing Γ₁ Γ₂ v₁ v₂) (oneGluingRamified Γ₁ Γ₂ v₁ v₂ {v₁} {v₂, w₂}) =
      segmentalForestCount Γ₁ {v₁} * segmentalForestCount Γ₂ {v₂, w₂} :=
  segmentalForestCount_oneGluing Γ₁ Γ₂ (Set.mem_singleton v₁) (Set.mem_insert v₂ _)

/-- Multiplicative gluing formula for a 2-ramified graph 1-glued to a 1-ramified graph. -/
theorem segmentalForestCount_oneGluing_two_one (w₁ : Γ₁.V) :
    segmentalForestCount (oneGluing Γ₁ Γ₂ v₁ v₂) (oneGluingRamified Γ₁ Γ₂ v₁ v₂ {v₁, w₁} {v₂}) =
      segmentalForestCount Γ₁ {v₁, w₁} * segmentalForestCount Γ₂ {v₂} :=
  segmentalForestCount_oneGluing Γ₁ Γ₂ (Set.mem_insert v₁ _) (Set.mem_singleton v₂)

end OneGluing

section TwoGluing

variable (Γ₁ Γ₂ : SerreGraph) (v₁ w₁ : Γ₁.V) (v₂ w₂ : Γ₂.V)

/-- The equivalence relation on `Γ₁.V ⊕ Γ₂.V` generated by identifying `v₁ ~ v₂` and `w₁ ~ w₂`. -/
def twoGluingSetoid : Setoid (Γ₁.V ⊕ Γ₂.V) :=
  Relation.EqvGen.setoid fun x y ↦ (x = .inl v₁ ∧ y = .inr v₂) ∨ (x = .inl w₁ ∧ y = .inr w₂)

/-- The 2-gluing of two Serre graphs along `(v₁, w₁)` and `(v₂, w₂)`. -/
def twoGluing : SerreGraph := sumQuotGraph Γ₁ Γ₂ (twoGluingSetoid Γ₁ Γ₂ v₁ w₁ v₂ w₂)

/-- Canonical vertex quotient map into the 2-gluing of `Γ₁` and `Γ₂`. -/
def twoGluingMk : Γ₁.V ⊕ Γ₂.V → (twoGluing Γ₁ Γ₂ v₁ w₁ v₂ w₂).V :=
  Quotient.mk (twoGluingSetoid Γ₁ Γ₂ v₁ w₁ v₂ w₂)

/-- The first pair of glued vertices coincides in `twoGluing`. -/
theorem twoGluingMk_inl_v_eq_inr_v :
    twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inl v₁) = twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inr v₂) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩))

/-- The second pair of glued vertices coincides in `twoGluing`. -/
theorem twoGluingMk_inl_w_eq_inr_w :
    twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inl w₁) = twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inr w₂) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))

private theorem twoGluingMk_eq_iff_of_ne {Γ₁ Γ₂ : SerreGraph} {v₁ w₁ : Γ₁.V} {v₂ w₂ : Γ₂.V}
    (h1 : v₁ ≠ w₁) (h2 : v₂ ≠ w₂) (x y : Γ₁.V ⊕ Γ₂.V) :
    twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ x = twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ y ↔
      x = y ∨ (x = .inl v₁ ∧ y = .inr v₂) ∨ (x = .inr v₂ ∧ y = .inl v₁) ∨
        (x = .inl w₁ ∧ y = .inr w₂) ∨ (x = .inr w₂ ∧ y = .inl w₁) := by
  let P : Γ₁.V ⊕ Γ₂.V → Γ₁.V ⊕ Γ₂.V → Prop := fun a b ↦
    a = b ∨ (a = .inl v₁ ∧ b = .inr v₂) ∨ (a = .inr v₂ ∧ b = .inl v₁) ∨
      (a = .inl w₁ ∧ b = .inr w₂) ∨ (a = .inr w₂ ∧ b = .inl w₁)
  have hPequiv : Equivalence P :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro _ _ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
      trans := by
        rintro _ _ _ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h2'
        · exact h2'
        all_goals
          rcases h2' with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
            simp_all [h1.symm, h2.symm, P] }
  rw [show (twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ x = twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ y) ↔
      (twoGluingSetoid Γ₁ Γ₂ v₁ w₁ v₂ w₂).r x y from Quotient.eq]
  change Relation.EqvGen _ x y ↔ P x y
  refine ⟨fun h ↦ hPequiv.eqvGen_iff.mp (h.mono fun _ _ hab ↦ by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [P]), ?_⟩
  rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact .refl _
  · exact .rel _ _ (Or.inl ⟨rfl, rfl⟩)
  · exact .symm _ _ (.rel _ _ (Or.inl ⟨rfl, rfl⟩))
  · exact .rel _ _ (Or.inr ⟨rfl, rfl⟩)
  · exact .symm _ _ (.rel _ _ (Or.inr ⟨rfl, rfl⟩))

/-- When `v₁ ≠ w₁` and `v₂ ≠ w₂`, the left vertex inclusion into `twoGluing` is injective. -/
theorem twoGluingMk_inl_eq_inl_iff {Γ₁ Γ₂ : SerreGraph} {v₁ w₁ : Γ₁.V} {v₂ w₂ : Γ₂.V}
    (h1 : v₁ ≠ w₁) (h2 : v₂ ≠ w₂) (x y : Γ₁.V) :
    twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inl x) = twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inl y) ↔ x = y := by
  simp [twoGluingMk_eq_iff_of_ne h1 h2]

/-- When `v₁ ≠ w₁` and `v₂ ≠ w₂`, the right vertex inclusion into `twoGluing` is injective. -/
theorem twoGluingMk_inr_eq_inr_iff {Γ₁ Γ₂ : SerreGraph} {v₁ w₁ : Γ₁.V} {v₂ w₂ : Γ₂.V}
    (h1 : v₁ ≠ w₁) (h2 : v₂ ≠ w₂) (x y : Γ₂.V) :
    twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inr x) = twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inr y) ↔ x = y := by
  simp [twoGluingMk_eq_iff_of_ne h1 h2]

/-- When `v₁ ≠ w₁` and `v₂ ≠ w₂`, a left and right vertex are identified in `twoGluing` iff they
form one of the two glued pairs. -/
theorem twoGluingMk_inl_eq_inr_iff {Γ₁ Γ₂ : SerreGraph} {v₁ w₁ : Γ₁.V} {v₂ w₂ : Γ₂.V}
    (h1 : v₁ ≠ w₁) (h2 : v₂ ≠ w₂) (x : Γ₁.V) (y : Γ₂.V) :
    twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inl x) = twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inr y) ↔
      (x = v₁ ∧ y = v₂) ∨ (x = w₁ ∧ y = w₂) := by
  simp [twoGluingMk_eq_iff_of_ne h1 h2]

/-- Image of ramified sets `R₁` and `R₂` in `twoGluing Γ₁ Γ₂ v₁ w₁ v₂ w₂`. -/
def twoGluingRamified (R₁ : Set Γ₁.V) (R₂ : Set Γ₂.V) : Set (twoGluing Γ₁ Γ₂ v₁ w₁ v₂ w₂).V :=
  (fun x ↦ twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inl x)) '' R₁ ∪
    (fun y ↦ twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inr y)) '' R₂

/-- Unfolding characterization of `twoGluingRamified`. -/
theorem twoGluingRamified_def (R₁ : Set Γ₁.V) (R₂ : Set Γ₂.V) :
    twoGluingRamified Γ₁ Γ₂ v₁ w₁ v₂ w₂ R₁ R₂ =
      (fun x ↦ twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inl x)) '' R₁ ∪
        (fun y ↦ twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inr y)) '' R₂ := by
  rw [twoGluingRamified]

/-- Membership characterization for `twoGluingRamified`. -/
@[simp, grind =]
theorem mem_twoGluingRamified_iff (R₁ : Set Γ₁.V) (R₂ : Set Γ₂.V)
    (z : (twoGluing Γ₁ Γ₂ v₁ w₁ v₂ w₂).V) :
    z ∈ twoGluingRamified Γ₁ Γ₂ v₁ w₁ v₂ w₂ R₁ R₂ ↔
      (∃ x ∈ R₁, twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inl x) = z) ∨
        (∃ y ∈ R₂, twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inr y) = z) := by
  rw [twoGluingRamified]; rfl

/-- Cardinality of the ramified vertex set after 2-gluing along distinct pairs `(v₁, w₁)` and
`(v₂, w₂)`. -/
theorem card_twoGluingRamified {v₁ w₁ : Γ₁.V} {v₂ w₂ : Γ₂.V} {R₁ : Set Γ₁.V} {R₂ : Set Γ₂.V}
    (h1 : v₁ ≠ w₁) (h2 : v₂ ≠ w₂) (hv₁ : v₁ ∈ R₁) (hw₁ : w₁ ∈ R₁) (hv₂ : v₂ ∈ R₂) (hw₂ : w₂ ∈ R₂)
    (hR₁ : R₁.Finite) (hR₂ : R₂.Finite) :
    Nat.card (twoGluingRamified Γ₁ Γ₂ v₁ w₁ v₂ w₂ R₁ R₂) = Nat.card R₁ + Nat.card R₂ - 2 := by
  let f₁ := fun x ↦ twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inl x)
  let f₂ := fun y ↦ twoGluingMk Γ₁ Γ₂ v₁ w₁ v₂ w₂ (.inr y)
  have hf₁ : Function.Injective f₁ := fun _ _ h ↦ (twoGluingMk_inl_eq_inl_iff h1 h2 ..).mp h
  have hinter : f₁ '' R₁ ∩ f₂ '' R₂ = {f₁ v₁, f₁ w₁} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨x, _, hxz⟩, ⟨y, _, hyz⟩⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rcases (twoGluingMk_inl_eq_inr_iff h1 h2 ..).mp (hxz.trans hyz.symm) with
        ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [Or.inl hxz.symm, Or.inr hxz.symm]
    · rcases hz with rfl | rfl
      · exact ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, (twoGluingMk_inl_v_eq_inr_v ..).symm⟩⟩
      · exact ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, (twoGluingMk_inl_w_eq_inr_w ..).symm⟩⟩
  have hsum := natCard_image_union f₁ f₂ hf₁
    (fun _ _ h ↦ (twoGluingMk_inr_eq_inr_iff h1 h2 ..).mp h) hR₁ hR₂
  rw [hinter, Set.ncard_pair (fun h ↦ h1 (hf₁ h)), ← twoGluingRamified_def] at hsum; omega

/-- Bijection decomposing segmental spanning forests of `twoGluing` into pairs. -/
noncomputable def segmentalForestSetsTwoGluingEquiv {v₁ w₁ : Γ₁.V} {v₂ w₂ : Γ₂.V}
    {R₁ : Set Γ₁.V} {R₂ : Set Γ₂.V} (h1 : v₁ ≠ w₁) (h2 : v₂ ≠ w₂)
    (hv₁ : v₁ ∈ R₁) (hw₁ : w₁ ∈ R₁) (hv₂ : v₂ ∈ R₂) (hw₂ : w₂ ∈ R₂) :
    segmentalForestSets (twoGluing Γ₁ Γ₂ v₁ w₁ v₂ w₂)
        (twoGluingRamified Γ₁ Γ₂ v₁ w₁ v₂ w₂ R₁ R₂) ≃
      segmentalForestSets Γ₁ R₁ × segmentalForestSets Γ₂ R₂ :=
  sumQuotGluingEquiv (twoGluingSetoid Γ₁ Γ₂ v₁ w₁ v₂ w₂) R₁ R₂
    (fun _ _ h ↦ (twoGluingMk_inl_eq_inl_iff h1 h2 ..).mp h)
    (fun _ _ h ↦ (twoGluingMk_inr_eq_inr_iff h1 h2 ..).mp h)
    (fun _ _ h ↦ by
      rcases (twoGluingMk_inl_eq_inr_iff h1 h2 ..).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hv₁, hv₂⟩, ⟨hw₁, hw₂⟩])

/-- General multiplicative formula for segmental spanning forest counts under 2-gluing. -/
theorem segmentalForestCount_twoGluing {v₁ w₁ : Γ₁.V} {v₂ w₂ : Γ₂.V}
    {R₁ : Set Γ₁.V} {R₂ : Set Γ₂.V} (h1 : v₁ ≠ w₁) (h2 : v₂ ≠ w₂)
    (hv₁ : v₁ ∈ R₁) (hw₁ : w₁ ∈ R₁) (hv₂ : v₂ ∈ R₂) (hw₂ : w₂ ∈ R₂) :
    segmentalForestCount (twoGluing Γ₁ Γ₂ v₁ w₁ v₂ w₂)
        (twoGluingRamified Γ₁ Γ₂ v₁ w₁ v₂ w₂ R₁ R₂) =
      segmentalForestCount Γ₁ R₁ * segmentalForestCount Γ₂ R₂ := by
  simp only [segmentalForestCount_def, ← Nat.card_coe_set_eq]
  rw [Nat.card_congr (segmentalForestSetsTwoGluingEquiv Γ₁ Γ₂ h1 h2 hv₁ hw₁ hv₂ hw₂),
    Nat.card_prod]

/-- Multiplicative gluing formula for two 2-ramified graphs 2-glued along their ramified pairs. -/
theorem segmentalForestCount_twoGluing_two_two {v₁ w₁ : Γ₁.V} {v₂ w₂ : Γ₂.V}
    (h1 : v₁ ≠ w₁) (h2 : v₂ ≠ w₂) :
    segmentalForestCount (twoGluing Γ₁ Γ₂ v₁ w₁ v₂ w₂)
        (twoGluingRamified Γ₁ Γ₂ v₁ w₁ v₂ w₂ {v₁, w₁} {v₂, w₂}) =
      segmentalForestCount Γ₁ {v₁, w₁} * segmentalForestCount Γ₂ {v₂, w₂} :=
  segmentalForestCount_twoGluing Γ₁ Γ₂ h1 h2 (Set.mem_insert v₁ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (Set.mem_insert v₂ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The segmental 2-tree spanning forest count of a 2-gluing does not depend on which of the two
bijections between `{v₁, w₁}` and `{v₂, w₂}` is used to glue. -/
theorem segmentalForestCount_twoGluing_swap {v₁ w₁ : Γ₁.V} {v₂ w₂ : Γ₂.V}
    (h1 : v₁ ≠ w₁) (h2 : v₂ ≠ w₂) :
    segmentalForestCount (twoGluing Γ₁ Γ₂ v₁ w₁ v₂ w₂)
        (twoGluingRamified Γ₁ Γ₂ v₁ w₁ v₂ w₂ {v₁, w₁} {v₂, w₂}) =
      segmentalForestCount (twoGluing Γ₁ Γ₂ v₁ w₁ w₂ v₂)
        (twoGluingRamified Γ₁ Γ₂ v₁ w₁ w₂ v₂ {v₁, w₁} {v₂, w₂}) := by
  rw [segmentalForestCount_twoGluing_two_two Γ₁ Γ₂ h1 h2,
    show ({v₂, w₂} : Set Γ₂.V) = {w₂, v₂} from Set.pair_comm v₂ w₂,
    segmentalForestCount_twoGluing_two_two Γ₁ Γ₂ h1 h2.symm]

end TwoGluing

end Gluing

end Papers.arxiv_2508_15677
