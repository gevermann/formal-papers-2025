module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Prishlyak, "Algorithms and
   topological invariants for dynamic systems. III. Algorithms for Recognition and
   Classification of 2-Dimensional Surfaces", arXiv:2502.09958 (v1),
   https://arxiv.org/abs/2502.09958v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Surface.Basic
public import PaperLib.Topology.Surface.PolygonalModel
public import Papers.arxiv_2502_09958.Connectivity
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar

/-!
# Local Planarity Algorithms and Surface Boundary Components

Formalization of Section 2 of Alexandr Prishlyak, *"Algorithms and topological invariants for
dynamic systems. III. Algorithms for Recognition and Classification of 2-Dimensional Surfaces"*
(`arXiv:2502.09958v1`, `atids3.tex:134-167`).

## Main declarations

* `Papers.arxiv_2502_09958.upperHalfPlane2D`,
  `Papers.arxiv_2502_09958.IsLocallyPlanarSpace`: topological local planarity (every point has
  an open neighborhood homeomorphic to an open set of `ℝ × ℝ` or the upper half-plane).
* `Papers.arxiv_2502_09958.edgeFaceCount`, `Papers.arxiv_2502_09958.IsInternalEdge`,
  `Papers.arxiv_2502_09958.IsBoundaryEdge`, `Papers.arxiv_2502_09958.IsEdgeLocallyPlanar`:
  Section 2 edge-incidence classification (internal = 2 faces, boundary = 1 face).
* `Papers.arxiv_2502_09958.simplicialVertexLink`,
  `Papers.arxiv_2502_09958.IsVertexLocallyPlanar`,
  `Papers.arxiv_2502_09958.IsLinkPathOrCycle`,
  `Papers.arxiv_2502_09958.isVertexLocallyPlanar_iff_isLinkPathOrCycle`,
  `Papers.arxiv_2502_09958.IsLocallyPlanar2D`: vertex link graph, full path/cycle traversal
  equivalence (under `IsEdgeLocallyPlanar` and finiteness), and combined combinatorial local
  planarity for 2-dimensional simplicial complexes.
* `Papers.arxiv_2502_09958.IsPolygonalEdgeLocallyPlanar`,
  `Papers.arxiv_2502_09958.IsPolygonalVertexLocallyPlanar`,
  `Papers.arxiv_2502_09958.forall_hasSurfaceLink_iff_edge_and_vertex_check`,
  `Papers.arxiv_2502_09958.surfaceModelOfLocallyPlanar`: full equivalence between regular cell
  complex edge+vertex checks and `HasSurfaceLink`, constructing a canonical `TauCeti.SurfaceModel`.
* `Papers.arxiv_2502_09958.simplicialBoundaryGraph`,
  `Papers.arxiv_2502_09958.boundarySerreGraph`,
  `Papers.arxiv_2502_09958.boundaryComponentCount`: boundary 1-complex of a simplicial complex or
  `TauCeti.SurfaceModel` and its number of boundary components.
* `Papers.arxiv_2502_09958.exampleKSec2`: the worked 4-vertex, 2-triangle example from Section 2
  with interior edge `{0, 1}` and boundary cycle `[0, 2, 1, 3]`.

## Source correspondence

* `atids3.tex`, Section 2
  (`\section{Algorithm for checking 2-dimensional complex for local planarity}`,
  `atids3.tex:134-167`):
  - Definition of locally planar topological space (`atids3.tex:135-137`): `upperHalfPlane2D`,
    `IsLocallyPlanarSpace`, `isLocallyPlanarSpace_of_isTopologicalSurface`.
  - Edge check (`atids3.tex:141`): `edgeFaceCount`, `IsInternalEdge`, `IsBoundaryEdge`,
    `IsEdgeLocallyPlanar`.
  - Vertex check and link path/cycle traversal (`atids3.tex:143-148`): `simplicialVertexLink`,
    `IsVertexLocallyPlanar`, `IsLinkPathOrCycle`, `isVertexLocallyPlanar_of_isLinkPathOrCycle`,
    `isVertexLocallyPlanar_iff_isLinkPathOrCycle`, `IsLocallyPlanar2D`.
  - Regular cell complex variant (`atids3.tex:149`): `IsPolygonalEdgeLocallyPlanar`,
    `IsPolygonalVertexLocallyPlanar`, `forall_hasSurfaceLink_iff_edge_and_vertex_check`,
    `surfaceModelOfLocallyPlanar`.
  - Boundary components (`atids3.tex:151`): `simplicialBoundaryGraph`, `boundarySerreGraph`,
    `boundaryComponentCount`.
  - Worked Example 1 (`atids3.tex:155-161`): `exampleKSec2`, `exampleKSec2_internal_edge`,
    `exampleKSec2_boundary_edges`, `exampleKSec2_isLocallyPlanar2D`,
    `exampleKSec2_boundary_connected`, `not_isLocallyPlanar2D_simplex3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09958

open Finset Set SimpleGraph Topology

/-! ### 1. Topological Local Planarity (`atids3.tex:135-137`) -/

section TopologicalLocalPlanarity

/-- The closed upper half-plane `{(x, y) ∈ ℝ × ℝ | 0 ≤ y}` in `ℝ × ℝ`. -/
def upperHalfPlane2D : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 ≤ p.2 }

/-- **Section 2 Definition (`atids3.tex:136`)**: A topological space `X` is *locally planar* if
every point `p : X` has an open neighborhood `U` homeomorphic either to an open subset of `ℝ × ℝ`
or to an open subset of the upper half-plane `upperHalfPlane2D`. -/
def IsLocallyPlanarSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧
    ((∃ V : Set (ℝ × ℝ), IsOpen V ∧ Nonempty (U ≃ₜ V)) ∨
     (∃ V : Set upperHalfPlane2D, IsOpen V ∧ Nonempty (U ≃ₜ V)))

/-- Every boundaryless topological surface (`IsTopologicalSurface X`) is locally planar. -/
theorem isLocallyPlanarSpace_of_isTopologicalSurface {X : Type*} [TopologicalSpace X]
    [h : IsTopologicalSurface X] : IsLocallyPlanarSpace X := by
  intro p
  obtain ⟨φ, hp⟩ := h.exists_openPartialHomeomorph p
  refine ⟨φ.source, φ.open_source, hp, Or.inl ⟨φ.target, φ.open_target, ?_⟩⟩
  exact ⟨φ.toHomeomorphSourceTarget⟩

end TopologicalLocalPlanarity

/-! ### 2. Combinatorial Local Planarity of 2-Dimensional Complexes (`atids3.tex:139-148`) -/

section SimplicialLocalPlanarity

variable {ι : Type*}

/-- Every finite connected `SimpleGraph` whose vertices all have degree at most `2` admits a
nonempty `Nodup` Hamiltonian chain visiting every vertex. -/
private theorem exists_hamiltonian_chain_of_deg_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v ≤ 2) :
    ∃ L : List V, L ≠ [] ∧ L.Nodup ∧ (∀ v : V, v ∈ L) ∧ L.IsChain G.Adj := by
  classical
  have _ : Nonempty V := hconn.nonempty
  have hex : ∃ n : ℕ, ∃ L : List V, L.length = n ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨1, [v₀], rfl, List.cons_ne_nil _ _, List.nodup_singleton v₀, List.isChain_singleton _⟩
  have hle : ∀ n, (∃ L : List V, L.length = n ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj) →
      n ≤ Fintype.card V := by
    rintro n ⟨L, rfl, _, hnd, _⟩
    exact hnd.length_le_card
  let P : ℕ → Prop := fun n ↦ ∃ L : List V, L.length = n ∧ L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj
  let m := Nat.findGreatest P (Fintype.card V)
  have hm_spec : P m := by
    obtain ⟨n₀, hn₀⟩ := hex
    exact Nat.findGreatest_spec (P := P) (hle n₀ hn₀) hn₀
  obtain ⟨L, hLm, hLne, hLnd, hLch⟩ := hm_spec
  have hmax : ∀ L' : List V, L' ≠ [] → L'.Nodup → L'.IsChain G.Adj → L'.length ≤ L.length := by
    intro L' hne' hnd' hch'
    rw [hLm]
    exact Nat.le_findGreatest (P := P) (hnd'.length_le_card) ⟨L', rfl, hne', hnd', hch'⟩
  refine ⟨L, hLne, hLnd, fun v ↦ ?_, hLch⟩
  by_contra hvL
  obtain ⟨v₀, hv₀L⟩ := List.exists_mem_of_ne_nil L hLne
  obtain ⟨p⟩ := hconn.preconnected v₀ v
  have hbridge : ∀ {a b : V} (q : G.Walk a b), a ∈ L → b ∉ L →
      ∃ u ∈ L, ∃ w ∉ L, G.Adj u w := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact absurd ha hb
    | @cons x y z hxy q' ih =>
      intro hx hz
      by_cases hy : y ∈ L
      · exact ih hy hz
      · exact ⟨x, hx, y, hy, hxy⟩
  obtain ⟨u, huL, w, hwL, huw⟩ := hbridge p hv₀L hvL
  have hne_head : u ≠ L.head hLne := by
    intro heq
    have hL' : (w :: L).IsChain G.Adj := by
      cases L with
      | nil => exact absurd rfl hLne
      | cons hd tl =>
        simp only [List.head_cons] at heq
        subst heq
        exact List.isChain_cons_cons.mpr ⟨huw.symm, hLch⟩
    have hnd' : (w :: L).Nodup := List.nodup_cons.mpr ⟨hwL, hLnd⟩
    have hlen := hmax (w :: L) (List.cons_ne_nil _ _) hnd' hL'
    simp at hlen
  have hne_last : u ≠ L.getLast hLne := by
    intro heq
    have hL' : (L ++ [w]).IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hi1 : i + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
        exact (List.isChain_iff_getElem.mp hLch) i hi1
      · have hi_eq : i = L.length - 1 := by omega
        have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hLne
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hlast : L[i]'(by omega) = u := by
          rw [heq, List.getLast_eq_getElem]
          congr 1
        have hidx0 : i + 1 - L.length = 0 := by omega
        have hw_at : ([w])[i + 1 - L.length]'(by simp [hidx0]) = w := by
          simp [hidx0]
        rw [hlast, hw_at]
        exact huw
    have hnd' : (L ++ [w]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hLnd, List.nodup_singleton w, fun x hx y hy hxy ↦
        hwL (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩
    have hlen := hmax (L ++ [w]) (by simp) hnd' hL'
    simp at hlen
  obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem huL
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    apply hne_head
    rw [← hLk, List.head_eq_getElem_zero]
  have hk_lt : k + 1 < L.length := by
    by_contra hge
    have hklast : k = L.length - 1 := by omega
    apply hne_last
    rw [← hLk, List.getLast_eq_getElem]
    congr 1
  let a := L[k - 1]'(by omega)
  let b := L[k + 1]'hk_lt
  have h_adj_a : G.Adj u a := by
    have hrel := (List.isChain_iff_getElem.mp hLch) (k - 1) (by omega)
    have hidx : k - 1 + 1 = k := by omega
    rw [show L[k - 1 + 1]'(by omega) = u by simpa [hidx] using hLk] at hrel
    exact hrel.symm
  have h_adj_b : G.Adj u b := by
    have hrel := (List.isChain_iff_getElem.mp hLch) k hk_lt
    rwa [hLk] at hrel
  have hab : a ≠ b := by
    intro h
    have hinj := (List.nodup_iff_injective_getElem.mp hLnd) (a₁ := ⟨k - 1, by omega⟩)
      (a₂ := ⟨k + 1, hk_lt⟩) h
    have : k - 1 = k + 1 := congrArg Fin.val hinj
    omega
  have haL : a ∈ L := List.getElem_mem (by omega)
  have hbL : b ∈ L := List.getElem_mem hk_lt
  have haw : a ≠ w := fun h ↦ hwL (h ▸ haL)
  have hbw : b ≠ w := fun h ↦ hwL (h ▸ hbL)
  have hsub : ({a, b, w} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact h_adj_a
    · exact h_adj_b
    · exact huw
  have hcard3 : ({a, b, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, haw]),
      Finset.card_pair hbw]
  have hle3 : 3 ≤ G.degree u := by
    rw [SimpleGraph.degree, ← hcard3]
    exact Finset.card_le_card hsub
  have := hdeg u
  omega

/-- The set of 2-simplices (faces of cardinality `3`) in `K` containing the edge `e`. -/
def incidentTriangles (K : PreAbstractSimplicialComplex ι) (e : Finset ι) : Set (Finset ι) :=
  { t ∈ K | t.card = 3 ∧ e ⊆ t }

/-- Membership characterization for `incidentTriangles`. -/
theorem mem_incidentTriangles_iff {K : PreAbstractSimplicialComplex ι} {e t : Finset ι} :
    t ∈ incidentTriangles K e ↔ t ∈ K ∧ t.card = 3 ∧ e ⊆ t :=
  Iff.rfl

/-- The number of 2-simplices in `K` containing the edge `e`. -/
noncomputable def edgeFaceCount (K : PreAbstractSimplicialComplex ι) (e : Finset ι) : ℕ :=
  Nat.card (incidentTriangles K e)

/-- Definitional equation for `edgeFaceCount`. -/
theorem edgeFaceCount_def (K : PreAbstractSimplicialComplex ι) (e : Finset ι) :
    edgeFaceCount K e = Nat.card (incidentTriangles K e) :=
  rfl

/-- **Section 2 Edge Check (`atids3.tex:141`)**: An edge `e ∈ K` (`e.card = 2`) is *internal* if it
is contained in `2` 2-simplices of `K`. -/
def IsInternalEdge (K : PreAbstractSimplicialComplex ι) (e : Finset ι) : Prop :=
  e ∈ K ∧ e.card = 2 ∧ edgeFaceCount K e = 2

/-- **Section 2 Edge Check (`atids3.tex:141`)**: An edge `e ∈ K` (`e.card = 2`) is a *boundary*
edge if it is contained in `1` 2-simplex of `K`. -/
def IsBoundaryEdge (K : PreAbstractSimplicialComplex ι) (e : Finset ι) : Prop :=
  e ∈ K ∧ e.card = 2 ∧ edgeFaceCount K e = 1

/-- **Section 2 Edge Check (`atids3.tex:141`)**: A simplicial complex `K` is locally planar at all
edges if every 1-simplex `e ∈ K` is contained in `1` or `2` 2-simplices. -/
def IsEdgeLocallyPlanar (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∀ e ∈ K, e.card = 2 → edgeFaceCount K e = 1 ∨ edgeFaceCount K e = 2

/-- The opposite-edge link graph of a vertex `v₀` in `K`: vertices are vertices `u ≠ v₀` joined to
`v₀` by an edge `{v₀, u} ∈ K`, and two distinct link vertices `u, w` are adjacent when `{v₀, u, w}`
is a 2-simplex in `K` (`atids3.tex:143`). This coincides with the 1-skeleton of the canonical
simplicial link `PreAbstractSimplicialComplex.link K {v₀}`. -/
def simplicialVertexLink [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (v₀ : ι) :
    SimpleGraph { u : ι // u ≠ v₀ ∧ ({v₀, u} : Finset ι) ∈ K } where
  Adj u w := u ≠ w ∧ ({v₀, u.1, w.1} : Finset ι) ∈ K
  symm := ⟨fun u w h ↦ by
    refine ⟨h.1.symm, ?_⟩
    have heq : ({v₀, w.1, u.1} : Finset ι) = {v₀, u.1, w.1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [heq]
    exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `simplicialVertexLink`. -/
theorem simplicialVertexLink_adj_iff [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v₀ : ι}
    {u w : { u : ι // u ≠ v₀ ∧ ({v₀, u} : Finset ι) ∈ K }} :
    (simplicialVertexLink K v₀).Adj u w ↔ u ≠ w ∧ ({v₀, u.1, w.1} : Finset ι) ∈ K :=
  Iff.rfl

/-- Canonical graph isomorphism identifying `simplicialVertexLink K v₀` with
`activeOneSkeleton (PreAbstractSimplicialComplex.link K {v₀})`. -/
def simplicialVertexLinkIso [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (v₀ : ι) :
    simplicialVertexLink K v₀ ≃g
      activeOneSkeleton (PreAbstractSimplicialComplex.link K {v₀}) where
  toFun u := ⟨u.1, by
    rw [mem_activeVertices_iff, PreAbstractSimplicialComplex.mem_link_nonempty]
    refine ⟨Finset.singleton_nonempty u.1, Finset.disjoint_singleton.mpr u.2.1, ?_⟩
    have heq : ({u.1} : Finset ι) ∪ {v₀} = {v₀, u.1} := by
      ext x; simp [or_comm]
    rw [heq]; exact u.2.2⟩
  invFun u := ⟨u.1, by
    have hu := PreAbstractSimplicialComplex.mem_link_nonempty.mp u.2
    refine ⟨Finset.disjoint_singleton.mp hu.2.1, ?_⟩
    have heq : ({v₀, u.1} : Finset ι) = {u.1} ∪ {v₀} := by
      ext x; simp [or_comm]
    rw [heq]; exact hu.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' {u w} := by
    rw [activeOneSkeleton_adj_iff]
    constructor
    · rintro ⟨hne, e, he, hue, hwe⟩
      have hne' : u ≠ w := fun h ↦ hne (Subtype.ext (show u.1 = w.1 from congrArg Subtype.val h))
      refine ⟨hne', ?_⟩
      have he' := PreAbstractSimplicialComplex.mem_link_nonempty.mp he
      have hsub : ({v₀, u.1, w.1} : Finset ι) ⊆ e ∪ {v₀} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl hue
        · exact Or.inl hwe
      exact (K.isRelLowerSet_faces he'.2.2).2 hsub (Finset.insert_nonempty _ _)
    · rintro ⟨hne, htri⟩
      refine ⟨fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : activeVertices _ → ι) h)),
        {u.1, w.1}, ?_, by simp, by simp⟩
      rw [PreAbstractSimplicialComplex.mem_link_nonempty]
      refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
      · rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨u.2.1.symm, w.2.1.symm⟩
      · have heq : ({u.1, w.1} : Finset ι) ∪ {v₀} = {v₀, u.1, w.1} := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [heq]; exact htri

/-- **Section 2 Vertex Check (`atids3.tex:143`)**: Assuming local planarity at edges, `K` is
locally planar at vertex `v₀` if its opposite-edge link graph `simplicialVertexLink K v₀` is
connected. -/
def IsVertexLocallyPlanar [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (v₀ : ι) : Prop :=
  (simplicialVertexLink K v₀).Connected

/-- **Section 2 Sequence Traversal Criterion (`atids3.tex:145-148`)**: There exists a simple
ordering `L` of all vertices adjacent to `v₀` forming a Hamiltonian path (open chain) or
Hamiltonian cycle (closed loop) in `simplicialVertexLink K v₀`. -/
def IsLinkPathOrCycle [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (v₀ : ι) : Prop :=
  ∃ L : List { u : ι // u ≠ v₀ ∧ ({v₀, u} : Finset ι) ∈ K },
    L ≠ [] ∧ L.Nodup ∧ (∀ x, x ∈ L) ∧ L.IsChain (simplicialVertexLink K v₀).Adj

/-- A Hamiltonian path or cycle visiting all link vertices implies connectedness of the vertex
link (`atids3.tex:145`). -/
theorem isVertexLocallyPlanar_of_isLinkPathOrCycle [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v₀ : ι}
    (hseq : IsLinkPathOrCycle K v₀) :
    IsVertexLocallyPlanar K v₀ := by
  obtain ⟨L, hne, _, hmem, hchain⟩ := hseq
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil L hne
  have _ : Nonempty { u : ι // u ≠ v₀ ∧ ({v₀, u} : Finset ι) ∈ K } := ⟨x₀⟩
  refine ⟨fun a b ↦ ?_⟩
  suffices hreach : ∀ z ∈ L, (simplicialVertexLink K v₀).Reachable x₀ z from
    (hreach a (hmem a)).symm.trans (hreach b (hmem b))
  have hall : ∀ (M : List { u : ι // u ≠ v₀ ∧ ({v₀, u} : Finset ι) ∈ K }),
      M.IsChain (simplicialVertexLink K v₀).Adj →
      ∀ x ∈ M, ∀ y ∈ M, (simplicialVertexLink K v₀).Reachable x y := by
    intro M hM
    induction M with
    | nil => intro _ hx; simp at hx
    | cons u rest ih =>
      have hrest : rest.IsChain (simplicialVertexLink K v₀).Adj :=
        List.IsChain.tail hM
      have hhead_reach : ∀ y ∈ rest, (simplicialVertexLink K v₀).Reachable u y := by
        cases rest with
        | nil => intro _ hy; simp at hy
        | cons w tail =>
          have huw : (simplicialVertexLink K v₀).Adj u w := List.IsChain.rel hM
          intro y hy
          exact huw.reachable.trans (ih hrest w (by simp) y hy)
      intro x hx y hy
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact Reachable.refl _
      · exact hhead_reach y hy
      · exact (hhead_reach x hx).symm
      · exact ih hrest x hx y hy
  exact fun z hz ↦ hall L hchain x₀ hx₀ z hz

/-- **Section 2 Equivalence (`atids3.tex:145`)**: In a finite edge-locally-planar simplicial
2-complex `K`, connectedness of the vertex link at `v₀` (`IsVertexLocallyPlanar K v₀`) is
equivalent to the existence of a Hamiltonian path or cycle traversing all opposite-edge link
vertices (`IsLinkPathOrCycle K v₀`). -/
theorem isVertexLocallyPlanar_iff_isLinkPathOrCycle [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v₀ : ι}
    [Finite { u : ι // u ≠ v₀ ∧ ({v₀, u} : Finset ι) ∈ K }]
    (hedge : IsEdgeLocallyPlanar K) :
    IsVertexLocallyPlanar K v₀ ↔ IsLinkPathOrCycle K v₀ := by
  refine ⟨fun hconn ↦ ?_, isVertexLocallyPlanar_of_isLinkPathOrCycle⟩
  classical
  let _ : Fintype { u : ι // u ≠ v₀ ∧ ({v₀, u} : Finset ι) ∈ K } := Fintype.ofFinite _
  refine exists_hamiltonian_chain_of_deg_le_two (simplicialVertexLink K v₀) hconn fun u ↦ ?_
  have hedge_card : ({v₀, u.1} : Finset ι).card = 2 := Finset.card_pair u.2.1.symm
  have hfc := hedge {v₀, u.1} u.2.2 hedge_card
  have hfin_inc : (incidentTriangles K {v₀, u.1}).Finite := by
    have hsub : incidentTriangles K {v₀, u.1} ⊆
        (fun w : { x : ι // x ≠ v₀ ∧ ({v₀, x} : Finset ι) ∈ K } ↦
          ({v₀, u.1, w.1} : Finset ι)) '' Set.univ := by
      rintro t ⟨htK, htcard, hsubt⟩
      have hcard_sdiff : (t \ {v₀, u.1}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsubt, htcard, hedge_card]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hwt : w ∈ t := (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).1
      have hw_not : w ∉ ({v₀, u.1} : Finset ι) :=
        (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).2
      have hwv₀ : w ≠ v₀ := fun h ↦ hw_not (by simp [h])
      have hv₀wK : ({v₀, w} : Finset ι) ∈ K :=
        (K.isRelLowerSet_faces htK).2
          (Finset.insert_subset_iff.mpr ⟨hsubt (by simp), Finset.singleton_subset_iff.mpr hwt⟩)
          (Finset.insert_nonempty _ _)
      refine ⟨⟨w, hwv₀, hv₀wK⟩, trivial, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact hsubt (by simp)
        · exact hsubt (by simp)
        · exact hwt
      · intro hxt
        by_cases hx : x ∈ ({v₀, u.1} : Finset ι)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> tauto
        · have hx' : x ∈ t \ {v₀, u.1} := Finset.mem_sdiff.mpr ⟨hxt, hx⟩
          rw [hw_eq, Finset.mem_singleton] at hx'
          exact Or.inr (Or.inr hx')
    exact (Set.finite_univ.image _).subset hsub
  have hinj : Function.Injective (fun w : (simplicialVertexLink K v₀).neighborFinset u ↦
      (⟨{v₀, u.1, w.1.1}, by
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp w.2
        have hne_uw : u.1 ≠ w.1.1 := fun h ↦ hadj.1 (Subtype.ext h)
        refine ⟨hadj.2, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [u.2.1.symm, w.1.2.1.symm]),
            Finset.card_pair hne_uw]
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> tauto⟩ : incidentTriangles K {v₀, u.1})) := by
    intro w₁ w₂ h
    have hset : ({v₀, u.1, w₁.1.1} : Finset ι) = {v₀, u.1, w₂.1.1} := congrArg Subtype.val h
    have hmem : w₁.1.1 ∈ ({v₀, u.1, w₂.1.1} : Finset ι) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hadj1 := (SimpleGraph.mem_neighborFinset _ _ _).mp w₁.2
    rcases hmem with h1 | h1 | h1
    · exact absurd h1 w₁.1.2.1
    · exact absurd h1.symm (fun heq ↦ hadj1.1 (Subtype.ext heq))
    · exact Subtype.ext (Subtype.ext h1)
  have _ : Finite (incidentTriangles K {v₀, u.1}) := hfin_inc.to_subtype
  have hle_inc :
      ((simplicialVertexLink K v₀).neighborFinset u).card ≤ edgeFaceCount K {v₀, u.1} := by
    rw [edgeFaceCount, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective _ hinj
  rw [SimpleGraph.degree]
  omega

/-- **Section 2 Combined Local Planarity (`atids3.tex:143`)**: A 2-dimensional simplicial complex
`K` is combinatorially locally planar if every face has cardinality at most `3` (dimension `≤ 2`),
it is locally planar at all edges, and it is locally planar at all active vertices. -/
def IsLocallyPlanar2D [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) : Prop :=
  (∀ s ∈ K.faces, s.card ≤ 3) ∧
    IsEdgeLocallyPlanar K ∧
    ∀ v₀ : activeVertices K, IsVertexLocallyPlanar K v₀.1

/-- The boundary `SimpleGraph` of a simplicial complex `K`, restricted strictly to boundary
vertices (`∃ w, IsBoundaryEdge K {v, w}`) and boundary edges (`atids3.tex:151`). -/
def simplicialBoundaryGraph [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) :
    SimpleGraph { v : ι // ∃ w : ι, IsBoundaryEdge K {v, w} } where
  Adj u v := u ≠ v ∧ IsBoundaryEdge K {u.1, v.1}
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end SimplicialLocalPlanarity

/-! ### 3. Regular Cell Complex Local Planarity & Boundary Components (`atids3.tex:149-151`) -/

section PolygonalLocalPlanarity

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-- **Section 2 Edge Check for Regular Cell Complexes (`atids3.tex:149`)**: Every edge of `C` is
incident to `1` (boundary) or `2` (internal) face sides. -/
def IsPolygonalEdgeLocallyPlanar (C : PolygonalComplex) : Prop :=
  ∀ e : C.graph.E,
    C.sideCount (C.graph.rev e) + C.sideCount e = 1 ∨
      C.sideCount (C.graph.rev e) + C.sideCount e = 2

/-- **Section 2 Vertex Check for Regular Cell Complexes (`atids3.tex:149`)**: Every vertex link
`C.vertexLink v` is connected. -/
def IsPolygonalVertexLocallyPlanar (C : PolygonalComplex) : Prop :=
  ∀ v : C.graph.V, (C.vertexLink v).Connected

/-- On a finite connected `SerreGraph` where every vertex has dart degree `1` or `2`, the number
of degree-`1` vertices is either `0` or `2`. -/
private theorem serreGraph_deg_one_eq_zero_or_two (G : SerreGraph) [Finite G.V] [Finite G.E]
    (hconn : G.Connected)
    (hdeg : ∀ v : G.V, Nat.card { d : G.E // G.src d = v } = 1 ∨
      Nat.card { d : G.E // G.src d = v } = 2) :
    (∀ v : G.V, Nat.card { d : G.E // G.src d = v } = 2) ∨
      ∃ v₁ v₂ : G.V, v₁ ≠ v₂ ∧
        Nat.card { d : G.E // G.src d = v₁ } = 1 ∧
        Nat.card { d : G.E // G.src d = v₂ } = 1 ∧
        ∀ v : G.V, v ≠ v₁ → v ≠ v₂ → Nat.card { d : G.E // G.src d = v } = 2 := by
  classical
  let _ : Fintype G.V := Fintype.ofFinite G.V
  let _ : Fintype G.E := Fintype.ofFinite G.E
  let deg (v : G.V) : ℕ := (Finset.univ.filter fun d : G.E ↦ G.src d = v).card
  have hdeg_eq : ∀ v : G.V, deg v = Nat.card { d : G.E // G.src d = v } := fun v ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum_deg : ∑ v : G.V, deg v = Fintype.card G.E := by
    simp only [deg]
    rw [← Finset.card_biUnion]
    · rw [← Finset.card_univ]; congr 1; ext d; simp
    · intro x _ y _ hxy
      exact Finset.disjoint_left.mpr fun d hx hy ↦
        hxy (((Finset.mem_filter.mp hx).2).symm.trans (Finset.mem_filter.mp hy).2)
  have heven_E : Even (Fintype.card G.E) := by
    let _ : Finite G.GeomEdge := Finite.of_surjective _ G.toGeomEdge_surjective
    let _ : Fintype G.GeomEdge := Fintype.ofFinite G.GeomEdge
    have hcard : Fintype.card G.E = 2 * Fintype.card G.GeomEdge := by
      have hfib : ∀ x : G.GeomEdge,
          (Finset.univ.filter fun d : G.E ↦ G.toGeomEdge d = x).card = 2 := by
        intro x
        obtain ⟨d, rfl⟩ := G.toGeomEdge_surjective x
        have heq : (Finset.univ.filter fun e : G.E ↦ G.toGeomEdge e = G.toGeomEdge d) =
            {d, G.rev d} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, G.toGeomEdge_eq_toGeomEdge_iff]
          constructor
          · rintro (rfl | hrev)
            · exact Or.inl rfl
            · exact Or.inr (by rw [hrev, G.rev_rev])
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (G.rev_rev d).symm
        rw [heq, Finset.card_pair (G.rev_ne d).symm]
      calc Fintype.card G.E
          = ∑ x : G.GeomEdge, (Finset.univ.filter fun d : G.E ↦ G.toGeomEdge d = x).card := by
              rw [← Finset.card_biUnion]
              · rw [← Finset.card_univ]; congr 1; ext d; simp
              · intro x _ y _ hxy
                exact Finset.disjoint_left.mpr fun d hx hy ↦
                  hxy (((Finset.mem_filter.mp hx).2).symm.trans (Finset.mem_filter.mp hy).2)
        _ = ∑ _x : G.GeomEdge, 2 := Finset.sum_congr rfl fun x _ ↦ hfib x
        _ = 2 * Fintype.card G.GeomEdge := by simp [mul_comm]
    exact ⟨Fintype.card G.GeomEdge, by omega⟩
  let S : SimpleGraph G.V :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ d : G.E, G.src d = u ∧ G.tgt d = v
      symm := ⟨fun u v ⟨hne, d, h1, h2⟩ ↦
        ⟨hne.symm, G.rev d, by rw [SerreGraph.src_rev, h2], by rw [SerreGraph.tgt_rev, h1]⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hSconn : S.Connected := by
    obtain ⟨hneV, hpre⟩ := G.connected_iff.mp hconn
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p⟩ := G.preconnected_iff.mp hpre u v
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y _ d ih =>
      by_cases hxy : x = y
      · subst hxy; exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable ⟨hxy, d.1, d.2.1, d.2.2⟩)
  have hSdeg_le : ∀ v : G.V, S.degree v ≤ deg v := by
    intro v
    have hinj : ∀ w ∈ S.neighborFinset v, ∃ d ∈ Finset.univ.filter (fun d : G.E ↦ G.src d = v),
        G.tgt d = w := by
      intro w hw
      obtain ⟨_, d, hd1, hd2⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩, hd2⟩
    have hsub : S.neighborFinset v ⊆
        (Finset.univ.filter fun d : G.E ↦ G.src d = v).image G.tgt := by
      intro w hw
      obtain ⟨d, hd, hdw⟩ := hinj w hw
      exact Finset.mem_image.mpr ⟨d, hd, hdw⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hSdeg2 : ∀ v : G.V, S.degree v ≤ 2 := fun v ↦ by
    have := hSdeg_le v
    rw [hdeg_eq v] at this
    rcases hdeg v with h1 | h2 <;> omega
  obtain ⟨L, hLne, hLnd, hLmem, hLch⟩ := exists_hamiltonian_chain_of_deg_le_two S hSconn hSdeg2
  let leaves := Finset.univ.filter fun v : G.V ↦ deg v = 1
  have hleaf_end : ∀ v ∈ leaves, v = L.head hLne ∨ v = L.getLast hLne := by
    intro v hv
    have hv1 : deg v = 1 := (Finset.mem_filter.mp hv).2
    by_contra hnot
    push Not at hnot
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem (hLmem v)
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      exact hnot.1 (by rw [← hLk, List.head_eq_getElem_zero])
    have hk_lt : k + 1 < L.length := by
      by_contra hge
      have hkl : k = L.length - 1 := by omega
      exact hnot.2 (by rw [← hLk, List.getLast_eq_getElem]; congr 1)
    let a := L[k - 1]'(by omega)
    let b := L[k + 1]'hk_lt
    have h_adj_a : S.Adj v a := by
      have hrel := (List.isChain_iff_getElem.mp hLch) (k - 1) (by omega)
      have hidx : k - 1 + 1 = k := by omega
      rw [show L[k - 1 + 1]'(by omega) = v by simpa [hidx] using hLk] at hrel
      exact hrel.symm
    have h_adj_b : S.Adj v b := by
      have hrel := (List.isChain_iff_getElem.mp hLch) k hk_lt
      rwa [hLk] at hrel
    have hab : a ≠ b := by
      intro h
      have hinj := (List.nodup_iff_injective_getElem.mp hLnd) (a₁ := ⟨k - 1, by omega⟩)
        (a₂ := ⟨k + 1, hk_lt⟩) h
      have : k - 1 = k + 1 := congrArg Fin.val hinj
      omega
    have h2 : 2 ≤ S.degree v := by
      rw [SimpleGraph.degree, ← Finset.card_pair hab]
      refine Finset.card_le_card fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact h_adj_a
      · exact h_adj_b
    have := hSdeg_le v
    omega
  have hleaves_le2 : leaves.card ≤ 2 := by
    calc leaves.card
        ≤ ({L.head hLne, L.getLast hLne} : Finset G.V).card :=
          Finset.card_le_card fun v hv ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hleaf_end v hv
      _ ≤ 2 := Finset.card_le_two
  have hsum_leaves : ∑ v : G.V, deg v + leaves.card = 2 * Fintype.card G.V := by
    have hsplit : ∀ v : G.V, deg v + (if deg v = 1 then 1 else 0) = 2 := by
      intro v
      have hv := hdeg v
      rw [← hdeg_eq v] at hv
      rcases hv with hv1 | hv2
      · simp [hv1]
      · simp [hv2]
    have h1 := Finset.sum_congr (s₁ := (Finset.univ : Finset G.V)) rfl fun v _ ↦ hsplit v
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h1
    have h2 : ∑ v : G.V, (if deg v = 1 then 1 else 0) = leaves.card := by
      simp [leaves, Finset.sum_boole]
    rw [h2] at h1
    exact h1
  obtain ⟨kE, hkE⟩ := heven_E
  have hcases : leaves.card = 0 ∨ leaves.card = 2 := by omega
  rcases hcases with h0 | h2
  · left
    intro v
    have hv := hdeg v
    rw [← hdeg_eq v] at hv ⊢
    rcases hv with hv1 | hv2
    · exfalso
      have hmem : v ∈ leaves := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩
      have hpos : 0 < leaves.card := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    · exact hv2
  · right
    obtain ⟨v₁, v₂, hne, heq⟩ := Finset.card_eq_two.mp h2
    refine ⟨v₁, v₂, hne, ?_, ?_, fun v hv1 hv2 ↦ ?_⟩
    · rw [← hdeg_eq v₁]
      exact (Finset.mem_filter.mp (heq ▸ by simp : v₁ ∈ leaves)).2
    · rw [← hdeg_eq v₂]
      exact (Finset.mem_filter.mp (heq ▸ by simp : v₂ ∈ leaves)).2
    · have hv := hdeg v
      rw [← hdeg_eq v] at hv ⊢
      rcases hv with h1 | h2'
      · exfalso
        have hmem : v ∈ leaves := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        rw [heq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> contradiction
      · exact h2'

/-- **Section 2 Regular Cell Complex Criterion (`atids3.tex:149`)**: On a finite polygonal complex
`C`, the surface-link condition (`∀ v, C.HasSurfaceLink v`) holds if and only if both the edge
check (`IsPolygonalEdgeLocallyPlanar C`) and the vertex-link connectivity check
(`IsPolygonalVertexLocallyPlanar C`) hold. -/
theorem forall_hasSurfaceLink_iff_edge_and_vertex_check {C : PolygonalComplex} [Finite C.Face] :
    (∀ v : C.graph.V, C.HasSurfaceLink v) ↔
      IsPolygonalEdgeLocallyPlanar C ∧ IsPolygonalVertexLocallyPlanar C := by
  constructor
  · intro h
    refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
    · have hdeg := (h (C.graph.src e)).linkDegree_eq_one_or_two (e := e)
      rwa [C.linkDegree_eq_sideCount_rev_add_sideCount] at hdeg
    · obtain ⟨_, hconn, _⟩ := (C.hasSurfaceLink_iff v).mp (h v)
      exact hconn
  · rintro ⟨hedge, hvert⟩ v
    rw [C.hasSurfaceLink_iff v]
    have _ : Finite (C.vertexLink v).E :=
      inferInstanceAs (Finite ({ c : C.Corner // C.cornerVertex c = v } × Bool))
    have hdeg_link : ∀ x : (C.vertexLink v).V,
        Nat.card { d : (C.vertexLink v).E // (C.vertexLink v).src d = x } = 1 ∨
          Nat.card { d : (C.vertexLink v).E // (C.vertexLink v).src d = x } = 2 := by
      intro x
      have hcard_eq :
          Nat.card { d : (C.vertexLink v).E // (C.vertexLink v).src d = x } = C.linkDegree x.1 := by
        rcases x with ⟨e, he⟩
        subst he
        rw [C.linkDegree_def]
        refine Nat.card_congr
          { toFun := fun d ↦ ⟨d.1, congrArg Subtype.val d.2⟩
            invFun := fun d ↦ ⟨d.1, Subtype.ext d.2⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
      rw [hcard_eq, C.linkDegree_eq_sideCount_rev_add_sideCount]
      exact hedge x.1
    have _ : Finite (C.vertexLink v).V := by
      refine Finite.of_surjective (C.vertexLink v).src fun x ↦ ?_
      have hpos : 0 < Nat.card { d : (C.vertexLink v).E // (C.vertexLink v).src d = x } := by
        rcases hdeg_link x with h1 | h2 <;> omega
      obtain ⟨d, hd⟩ := (Nat.card_pos_iff.mp hpos).1
      exact ⟨d, hd⟩
    refine ⟨inferInstance, hvert v, ?_⟩
    have hdeg_eq : ∀ x : (C.vertexLink v).V,
        Nat.card { d : (C.vertexLink v).E // (C.vertexLink v).src d = x } = C.linkDegree x.1 := by
      rintro ⟨e, rfl⟩
      rw [C.linkDegree_def]
      exact Nat.card_congr
        { toFun := fun d ↦ ⟨d.1, congrArg Subtype.val d.2⟩
          invFun := fun d ↦ ⟨d.1, Subtype.ext d.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
    rcases serreGraph_deg_one_eq_zero_or_two (C.vertexLink v) (hvert v) hdeg_link with
      hcirc | ⟨x₁, x₂, hne, h1, h2, hrest⟩
    · left
      intro e he
      have := hcirc ⟨e, he⟩
      rwa [hdeg_eq ⟨e, he⟩] at this
    · right
      refine ⟨x₁.1, x₂.1, fun h ↦ hne (Subtype.ext h), x₁.2, x₂.2,
        (hdeg_eq x₁) ▸ h1, (hdeg_eq x₂) ▸ h2, fun e he he1 he2 ↦ ?_⟩
      have := hrest ⟨e, he⟩ (fun h ↦ he1 (congrArg Subtype.val h))
        (fun h ↦ he2 (congrArg Subtype.val h))
      rwa [hdeg_eq ⟨e, he⟩] at this

/-- Constructing a canonical `TauCeti.SurfaceModel` directly from the Section 2 edge check
(`IsPolygonalEdgeLocallyPlanar C`), vertex-link connectivity (`IsPolygonalVertexLocallyPlanar C`),
and 1-skeleton connectivity (`C.graph.Connected`) (`atids3.tex:149`). -/
def surfaceModelOfLocallyPlanar (C : PolygonalComplex) [Finite C.Face]
    (hconn : C.graph.Connected)
    (hedge : IsPolygonalEdgeLocallyPlanar C)
    (hvert : IsPolygonalVertexLocallyPlanar C) :
    SurfaceModel where
  toPolygonalComplex := C
  connected := hconn
  hasSurfaceLink := (forall_hasSurfaceLink_iff_edge_and_vertex_check (C := C)).mpr ⟨hedge, hvert⟩

/-- **Section 2 Boundary Subcomplex (`atids3.tex:151`)**: The boundary 1-complex of a polygonal
surface model `S`, whose vertices are the boundary vertices (`(S.boundaryGerms v).Nonempty`) and
whose darts are `S.boundaryDarts`. -/
def boundarySerreGraph (S : SurfaceModel) : SerreGraph where
  V := { v : S.graph.V // (S.boundaryGerms v).Nonempty }
  E := S.boundaryDarts
  src e := ⟨S.graph.src e.1, ⟨e.1, S.mem_boundaryGerms_iff.mpr ⟨e.2, rfl⟩⟩⟩
  rev e := ⟨S.graph.rev e.1, rev_mem_boundaryDarts_iff.mpr e.2⟩
  rev_rev e := Subtype.ext (S.graph.rev_rev e.1)
  rev_ne e h := S.graph.rev_ne e.1 (congrArg Subtype.val h)

/-- Every vertex in `boundarySerreGraph S` has degree `2` (`atids3.tex:151`): the boundary of a
compact surface is a disjoint union of cycles. -/
theorem ncard_boundarySerreGraph_outDarts_eq_two (S : SurfaceModel)
    (v : (boundarySerreGraph S).V) :
    Nat.card { d : (boundarySerreGraph S).E // (boundarySerreGraph S).src d = v } = 2 := by
  let eqv : { d : (boundarySerreGraph S).E // (boundarySerreGraph S).src d = v } ≃
      S.boundaryGerms v.1 :=
    { toFun := fun d ↦
        ⟨d.1.1, S.mem_boundaryGerms_iff.mpr ⟨d.1.2, congrArg Subtype.val d.2⟩⟩
      invFun := fun g ↦
        ⟨⟨g.1, (S.mem_boundaryGerms_iff.mp g.2).1⟩,
          Subtype.ext (S.mem_boundaryGerms_iff.mp g.2).2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr eqv]
  exact S.ncard_boundaryGerms_eq_two v.2

/-- **Section 2 Boundary Component Count (`atids3.tex:151`)**: The number `b` of boundary
components of a polygonal surface model `S`, computed as the number of weakly connected components
of `boundarySerreGraph S`. -/
noncomputable def boundaryComponentCount (S : SurfaceModel) : ℕ :=
  Nat.card (Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V)

/-- A closed polygonal surface model has `0` boundary components. -/
theorem boundaryComponentCount_eq_zero_of_isClosed {S : SurfaceModel} (hS : S.IsClosed) :
    boundaryComponentCount S = 0 := by
  have hempty : IsEmpty (boundarySerreGraph S).V := by
    refine ⟨fun v ↦ ?_⟩
    obtain ⟨e, he⟩ := v.2
    have hmem := (S.mem_boundaryGerms_iff.mp he).1
    rw [isClosed_iff.mp hS] at hmem
    exact Set.notMem_empty e hmem
  have _ : IsEmpty (Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) :=
    ⟨fun c ↦ Quotient.inductionOn c fun v ↦ hempty.false v⟩
  rw [boundaryComponentCount]
  exact Nat.card_of_isEmpty

/-- If `S.boundaryDarts` is nonempty, then `S` has at least `1` boundary component. -/
theorem one_le_boundaryComponentCount_of_nonempty {S : SurfaceModel}
    (hne : S.boundaryDarts.Nonempty) :
    1 ≤ boundaryComponentCount S := by
  obtain ⟨e, he⟩ := hne
  have _ : Finite (boundarySerreGraph S).V :=
    inferInstanceAs (Finite { v : S.graph.V // (S.boundaryGerms v).Nonempty })
  have _ : Finite (Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) :=
    Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  have hv : Nonempty (boundarySerreGraph S).V :=
    ⟨⟨S.graph.src e, ⟨e, S.mem_boundaryGerms_iff.mpr ⟨he, rfl⟩⟩⟩⟩
  have _ : Nonempty (Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) :=
    ⟨Quot.mk _ hv.some⟩
  rw [boundaryComponentCount]
  exact Nat.card_pos

end PolygonalLocalPlanarity

/-! ### 4. Section 2 Worked Example (`atids3.tex:155-161`) -/

section WorkedExampleSec2

/-- The 4-vertex, 2-triangle simplicial complex from Section 2 (`atids3.tex:155`):
`K = {{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{0,1,2},{0,1,3}}`. -/
def exampleKSec2 : PreAbstractSimplicialComplex (Fin 4) :=
  simplicialClosure ({ ({0, 1, 2} : Finset (Fin 4)), {0, 1, 3} })

private lemma exampleKSec2_incident_zero_one :
    incidentTriangles exampleKSec2 {0, 1} =
      ({ ({0, 1, 2} : Finset (Fin 4)), {0, 1, 3} }) := by
  ext t
  simp only [incidentTriangles, exampleKSec2, mem_simplicialClosure_iff, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, s, hs | hs, hsub⟩, hcard, _⟩
    · subst hs
      left
      exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
    · subst hs
      right
      exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  · rintro (rfl | rfl)
    · refine ⟨⟨Finset.insert_nonempty _ _, {0, 1, 2}, Or.inl rfl, Finset.Subset.rfl⟩,
        by decide, ?_⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · refine ⟨⟨Finset.insert_nonempty _ _, {0, 1, 3}, Or.inr rfl, Finset.Subset.rfl⟩,
        by decide, ?_⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto

/-- Edge `{0, 1}` is internal in `exampleKSec2` (incident to `2` triangles, `atids3.tex:157`). -/
theorem exampleKSec2_internal_edge :
    IsInternalEdge exampleKSec2 {0, 1} := by
  refine ⟨⟨Finset.insert_nonempty _ _, {0, 1, 2}, Or.inl rfl, ?_⟩, by decide, ?_⟩
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  · rw [edgeFaceCount, exampleKSec2_incident_zero_one]
    have hne : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1, 3} := by decide
    exact Set.ncard_pair hne

/-- The boundary cycle `[0, 2, 1, 3]` in `exampleKSec2` (`atids3.tex:161`): each of the four
edges `{0, 2}`, `{2, 1}`, `{1, 3}`, `{3, 0}` is a boundary edge (incident to `1` triangle). -/
theorem exampleKSec2_boundary_edges :
    IsBoundaryEdge exampleKSec2 {0, 2} ∧
      IsBoundaryEdge exampleKSec2 {2, 1} ∧
      IsBoundaryEdge exampleKSec2 {1, 3} ∧
      IsBoundaryEdge exampleKSec2 {3, 0} := by
  have h02 : incidentTriangles exampleKSec2 {0, 2} = {({0, 1, 2} : Finset (Fin 4))} := by
    ext t
    simp only [incidentTriangles, exampleKSec2, mem_simplicialClosure_iff, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, s, hs | hs, hsub⟩, hcard, hesub⟩
      · subst hs; exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
      · subst hs
        have h2 : (2 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) :=
          hsub (hesub (by simp))
        simp at h2
    · rintro rfl
      refine ⟨⟨Finset.insert_nonempty _ _, {0, 1, 2}, Or.inl rfl, Finset.Subset.rfl⟩,
        by decide, ?_⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have h21 : incidentTriangles exampleKSec2 {2, 1} = {({0, 1, 2} : Finset (Fin 4))} := by
    ext t
    simp only [incidentTriangles, exampleKSec2, mem_simplicialClosure_iff, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, s, hs | hs, hsub⟩, hcard, hesub⟩
      · subst hs; exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
      · subst hs
        have h2 : (2 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) :=
          hsub (hesub (by simp))
        simp at h2
    · rintro rfl
      refine ⟨⟨Finset.insert_nonempty _ _, {0, 1, 2}, Or.inl rfl, Finset.Subset.rfl⟩,
        by decide, ?_⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have h13 : incidentTriangles exampleKSec2 {1, 3} = {({0, 1, 3} : Finset (Fin 4))} := by
    ext t
    simp only [incidentTriangles, exampleKSec2, mem_simplicialClosure_iff, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, s, hs | hs, hsub⟩, hcard, hesub⟩
      · subst hs
        have h3 : (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) :=
          hsub (hesub (by simp))
        simp at h3
      · subst hs; exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
    · rintro rfl
      refine ⟨⟨Finset.insert_nonempty _ _, {0, 1, 3}, Or.inr rfl, Finset.Subset.rfl⟩,
        by decide, ?_⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have h30 : incidentTriangles exampleKSec2 {3, 0} = {({0, 1, 3} : Finset (Fin 4))} := by
    ext t
    simp only [incidentTriangles, exampleKSec2, mem_simplicialClosure_iff, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, s, hs | hs, hsub⟩, hcard, hesub⟩
      · subst hs
        have h3 : (3 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) :=
          hsub (hesub (by simp))
        simp at h3
      · subst hs; exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
    · rintro rfl
      refine ⟨⟨Finset.insert_nonempty _ _, {0, 1, 3}, Or.inr rfl, Finset.Subset.rfl⟩,
        by decide, ?_⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  refine ⟨⟨⟨Finset.insert_nonempty _ _, {0, 1, 2}, Or.inl rfl, ?_⟩, by decide, ?_⟩,
          ⟨⟨Finset.insert_nonempty _ _, {0, 1, 2}, Or.inl rfl, ?_⟩, by decide, ?_⟩,
          ⟨⟨Finset.insert_nonempty _ _, {0, 1, 3}, Or.inr rfl, ?_⟩, by decide, ?_⟩,
          ⟨⟨Finset.insert_nonempty _ _, {0, 1, 3}, Or.inr rfl, ?_⟩, by decide, ?_⟩⟩
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  · rw [edgeFaceCount, h02]; exact Nat.card_unique
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  · rw [edgeFaceCount, h21]; exact Nat.card_unique
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  · rw [edgeFaceCount, h13]; exact Nat.card_unique
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  · rw [edgeFaceCount, h30]; exact Nat.card_unique

private lemma exampleKSec2_edge_eq_cases {e : Finset (Fin 4)}
    (he : e ∈ exampleKSec2) (hcard : e.card = 2) :
    e = {0, 1} ∨ e = {0, 2} ∨ e = {2, 1} ∨ e = {1, 3} ∨ e = {3, 0} := by
  obtain ⟨_, s, hs, hsub⟩ := he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  have hsub_fin : e ∈ s.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩
  have h1 : ∀ t : Finset (Fin 4), t ∈ ({0, 1, 2} : Finset (Fin 4)).powersetCard 2 →
      t = {0, 1} ∨ t = {0, 2} ∨ t = {2, 1} ∨ t = {1, 3} ∨ t = {3, 0} := by decide
  have h2 : ∀ t : Finset (Fin 4), t ∈ ({0, 1, 3} : Finset (Fin 4)).powersetCard 2 →
      t = {0, 1} ∨ t = {0, 2} ∨ t = {2, 1} ∨ t = {1, 3} ∨ t = {3, 0} := by decide
  rcases hs with rfl | rfl
  · exact h1 e hsub_fin
  · exact h2 e hsub_fin

/-- **Section 2 Worked Example (`atids3.tex:157-161`)**: `exampleKSec2` satisfies both the edge
check and the vertex-link check (`IsLocallyPlanar2D exampleKSec2`), with explicit link paths
`3 → 1 → 2` at `0`, `3 → 0 → 2` at `1`, and `0 → 1` at `2` and `3`. -/
theorem exampleKSec2_isLocallyPlanar2D : IsLocallyPlanar2D exampleKSec2 := by
  refine ⟨fun s hs ↦ ?_, fun e he hcard ↦ ?_,
    fun ⟨v, _⟩ ↦ isVertexLocallyPlanar_of_isLinkPathOrCycle ?_⟩
  · obtain ⟨_, t, ht, hsub⟩ := hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact (Finset.card_le_card hsub).trans (by decide)
    · exact (Finset.card_le_card hsub).trans (by decide)
  · have hb := exampleKSec2_boundary_edges
    have hi := exampleKSec2_internal_edge
    rcases exampleKSec2_edge_eq_cases he hcard with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr hi.2.2
    · exact Or.inl hb.1.2.2
    · exact Or.inl hb.2.1.2.2
    · exact Or.inl hb.2.2.1.2.2
    · exact Or.inl hb.2.2.2.2.2
  · have hpair : ∀ {a b : Fin 4}, ({a, b} : Finset (Fin 4)) ⊆ {0, 1, 2} ∨
        ({a, b} : Finset (Fin 4)) ⊆ {0, 1, 3} → ({a, b} : Finset (Fin 4)) ∈ exampleKSec2 := by
      rintro a b (h | h)
      · exact ⟨Finset.insert_nonempty _ _, {0, 1, 2}, Or.inl rfl, h⟩
      · exact ⟨Finset.insert_nonempty _ _, {0, 1, 3}, Or.inr rfl, h⟩
    have htri : ∀ {a b c : Fin 4}, ({a, b, c} : Finset (Fin 4)) = {0, 1, 2} ∨
        ({a, b, c} : Finset (Fin 4)) = {0, 1, 3} →
        ({a, b, c} : Finset (Fin 4)) ∈ exampleKSec2 := by
      rintro a b c (h | h)
      · exact ⟨Finset.insert_nonempty _ _, {0, 1, 2}, Or.inl rfl, h.le⟩
      · exact ⟨Finset.insert_nonempty _ _, {0, 1, 3}, Or.inr rfl, h.le⟩
    dsimp only
    fin_cases v
    · refine ⟨[⟨3, by decide, hpair (Or.inr (by decide))⟩,
        ⟨1, by decide, hpair (Or.inl (by decide))⟩,
        ⟨2, by decide, hpair (Or.inl (by decide))⟩], List.cons_ne_nil _ _, by simp,
        fun ⟨u, hu, _⟩ ↦ ?_, ?_⟩
      · fin_cases u
        · exact absurd rfl hu
        · simp
        · simp
        · simp
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, simplicialVertexLink,
          ne_eq, Subtype.mk.injEq]
        exact ⟨⟨by decide, htri (Or.inr (by decide))⟩, ⟨by decide, htri (Or.inl (by decide))⟩⟩
    · refine ⟨[⟨3, by decide, hpair (Or.inr (by decide))⟩,
        ⟨0, by decide, hpair (Or.inl (by decide))⟩,
        ⟨2, by decide, hpair (Or.inl (by decide))⟩], List.cons_ne_nil _ _, by simp,
        fun ⟨u, hu, _⟩ ↦ ?_, ?_⟩
      · fin_cases u
        · simp
        · exact absurd rfl hu
        · simp
        · simp
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, simplicialVertexLink,
          ne_eq, Subtype.mk.injEq]
        exact ⟨⟨by decide, htri (Or.inr (by decide))⟩, ⟨by decide, htri (Or.inl (by decide))⟩⟩
    · refine ⟨[⟨0, by decide, hpair (Or.inl (by decide))⟩,
        ⟨1, by decide, hpair (Or.inl (by decide))⟩], List.cons_ne_nil _ _, by simp,
        fun ⟨u, hu, hmem⟩ ↦ ?_, ?_⟩
      · fin_cases u
        · simp
        · simp
        · exact absurd rfl hu
        · exfalso
          obtain ⟨_, s, hs, hsub⟩ := hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with rfl | rfl <;> exact absurd hsub (by decide)
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, simplicialVertexLink,
          ne_eq, Subtype.mk.injEq]
        exact ⟨by decide, htri (Or.inl (by decide))⟩
    · refine ⟨[⟨0, by decide, hpair (Or.inr (by decide))⟩,
        ⟨1, by decide, hpair (Or.inr (by decide))⟩], List.cons_ne_nil _ _, by simp,
        fun ⟨u, hu, hmem⟩ ↦ ?_, ?_⟩
      · fin_cases u
        · simp
        · simp
        · exfalso
          obtain ⟨_, s, hs, hsub⟩ := hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
          rcases hs with rfl | rfl <;> exact absurd hsub (by decide)
        · exact absurd rfl hu
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, simplicialVertexLink,
          ne_eq, Subtype.mk.injEq]
        exact ⟨by decide, htri (Or.inr (by decide))⟩

/-- **Section 2 Worked Example (`atids3.tex:161`)**: The boundary graph of `exampleKSec2` is
connected (forming the single boundary cycle `[0, 2, 1, 3]`). -/
theorem exampleKSec2_boundary_connected :
    (simplicialBoundaryGraph exampleKSec2).Connected := by
  have hb := exampleKSec2_boundary_edges
  let v0 : { v : Fin 4 // ∃ w : Fin 4, IsBoundaryEdge exampleKSec2 {v, w} } := ⟨0, 2, hb.1⟩
  let v2 : { v : Fin 4 // ∃ w : Fin 4, IsBoundaryEdge exampleKSec2 {v, w} } := ⟨2, 1, hb.2.1⟩
  have _ : Nonempty { v : Fin 4 // ∃ w : Fin 4, IsBoundaryEdge exampleKSec2 {v, w} } := ⟨v0⟩
  have hreach : ∀ x : { v : Fin 4 // ∃ w : Fin 4, IsBoundaryEdge exampleKSec2 {v, w} },
      (simplicialBoundaryGraph exampleKSec2).Reachable v0 x := by
    rintro ⟨x, hx⟩
    have hadj02 : (simplicialBoundaryGraph exampleKSec2).Adj v0 v2 :=
      ⟨fun h ↦ by have := congrArg Subtype.val h; simp [v0, v2] at this, hb.1⟩
    fin_cases x
    · exact Reachable.refl _
    · exact hadj02.reachable.trans (Adj.reachable
        ⟨fun h ↦ by have := congrArg Subtype.val h; simp [v2] at this, hb.2.1⟩)
    · exact hadj02.reachable
    · exact Adj.reachable
        ⟨fun h ↦ by have := congrArg Subtype.val h; simp [v0] at this,
          by rw [Finset.pair_comm]; exact hb.2.2.2⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- A filled `3`-simplex (`Δ³` on `Fin 4`) fails `IsLocallyPlanar2D` because it contains a
`4`-vertex face, violating the 2D dimension bound (`s.card ≤ 3`). -/
theorem not_isLocallyPlanar2D_simplex3 :
    ¬ IsLocallyPlanar2D (simplicialClosure ({Finset.univ} : Set (Finset (Fin 4)))) := by
  rintro ⟨hdim, _, _⟩
  have hmem : (Finset.univ : Finset (Fin 4)) ∈
      (simplicialClosure ({Finset.univ} : Set (Finset (Fin 4)))).faces :=
    ⟨Finset.univ_nonempty, Finset.univ, Set.mem_singleton _, Finset.Subset.rfl⟩
  have hle := hdim Finset.univ hmem
  simp at hle

end WorkedExampleSec2

end Papers.arxiv_2502_09958
