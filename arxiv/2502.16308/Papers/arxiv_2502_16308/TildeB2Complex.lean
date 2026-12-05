module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Barré, Mikaël Pichot, "On the
   classification of CW complexes with prescribed links", arXiv:2502.16308,
   https://arxiv.org/abs/2502.16308v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.GeneralizedPolygon.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Papers.arxiv_2502_16308.WiredComplex

import Mathlib.Tactic.FinCases

/-!
# The $7$-Vertex, $45$-Face Euclidean Building Example of Type $\tilde B_2$

This module formalizes the $7$-vertex, $45$-edge, $45$-face triangular complex of type
$\tilde B_2$ from §3 of `arXiv:2502.16308v1` in Lean with standard
axioms:

1. **Exact presentation and combinatorial structure (Figure 2)**:
   Vertices `TildeB2Vertex` (`black`, `red`, `blue`, `green`, `violet`, `orange`, `teal`), $45$
   edges (`tildeB2EdgeEnds`), $45$ triangular faces (`tildeB2Triangles`), the presentation complex
   `tildeB2PresentationComplex` realized as `tildeB2Complex : TauCeti.PolygonalComplex`, exact
   cardinalities ($7$ vertices, $90$ darts, $45$ geometric edges, $45$ faces, Euler characteristic
   $7$), `IsTriangleComplex`, `HasAllSidesInOrientation`, `AdmitsPositiveOrientation`,
   `IsPathConnected`, and topological CW realization `tildeB2GeometricRealization`.
2. **Vertex-link isomorphisms and spherical building link invariants**:
   Identification of the `black` and `red` links with the generalized quadrangle $W(2)$ Levi graph
   `symplecticQuadrangleGraph` (`30` vertices, `45` edges, $3$-regular, bipartite, connected,
   extended girth $8$, extended diameter $4$, and `Configuration.IsGeneralizedQuadrangle`), and
   of the $5$ color links (`blue`, `green`, `violet`, `orange`, `teal`) with
   `completeBipartiteGraph (Fin 3) (Fin 3)` ($K_{3,3}$: `6` vertices, `9` edges, $3$-regular,
   bipartite, connected, extended girth $4$, extended diameter $2$), proving
   `isPolygonalLComplex_tildeB2Complex`.
3. **Consistency with the Figure 1 wired complex**:
   Exact bijection between the $90$ Figure 1 germs `(center, other, label)` and the $90$ darts
   of `tildeB2Complex`, verifying verbatim equality with all $135$ Figure 1 link segments.

## Main declarations

- `TildeB2Vertex`, `tildeB2EdgeEnds`, `tildeB2Triangles`, `tildeB2PresentationComplex`,
  `tildeB2Complex`, `tildeB2GeometricRealization`.
- `card_vertex_tildeB2Complex`, `card_dart_tildeB2Complex`, `card_geomEdge_tildeB2Complex`,
  `card_face_tildeB2Complex`, `eulerChar_tildeB2Complex`, `isTriangleComplex_tildeB2Complex`,
  `hasAllSidesInOrientation_tildeB2Complex`, `admitsPositiveOrientation_tildeB2Complex`,
  `isPathConnected_tildeB2Complex`.
- `symplecticQuadrangleGraph`, `tildeB2LinkIso_black`, `tildeB2LinkIso_red`,
  `tildeB2LinkIso_color`, `tildeB2LinkFamily`, `isPolygonalLComplex_tildeB2Complex`.
- `card_symplecticQuadrangleGraph_verts`, `card_neighborSet_symplecticQuadrangleGraph`,
  `card_edgeSet_symplecticQuadrangleGraph`, `isBipartite_symplecticQuadrangleGraph`,
  `isGeneralizedQuadrangle_symplecticTwo`, `connected_symplecticQuadrangleGraph`,
  `egirth_symplecticQuadrangleGraph`, `girth_symplecticQuadrangleGraph`,
  `ediam_symplecticQuadrangleGraph`, `diam_symplecticQuadrangleGraph`.
- `card_k33_verts`, `card_neighborSet_k33`, `card_edgeSet_k33`, `isBipartite_k33`,
  `connected_k33`, `egirth_k33`, `girth_k33`, `ediam_k33`, `diam_k33`.
- `TildeB2Germ`, `tildeB2DartToGerm`, `tildeB2Fig1Segment`, `tildeB2_fig1_fig2_consistent`.

## Source correspondence

Corresponds to §3 (`\label{S - tilde b2}`, Figure 1 wired links and Figure 2 standard
presentation complex) of `arXiv:2502.16308v1`. Note that Figure 2 draws the $4$ non-blue
$K_{3,3}$ vertices with TikZ colors `violet!90!yellow` (= `green` in Figure 1), `teal`
(= `violet` in Figure 1), `black!10!green` (= `orange` in Figure 1), and `cyan!70!white`
(= `teal` in Figure 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_16308

section ComplexDefinition

/-- The $7$ vertices of the $\tilde B_2$ complex in §3 of `arXiv:2502.16308v1`: two $W(2)$
vertices (`black`, `red`) and five $K_{3,3}$ vertices (`blue`, `green`, `violet`, `orange`,
`teal`). -/
inductive TildeB2Vertex : Type
  | black | red | blue | green | violet | orange | teal
  deriving DecidableEq

/-- Explicit equivalence `TildeB2Vertex ≃ Fin 7`. -/
@[expose] def tildeB2VertexEquivFin : TildeB2Vertex ≃ Fin 7 where
  toFun
    | .black => 0 | .red => 1 | .blue => 2 | .green => 3
    | .violet => 4 | .orange => 5 | .teal => 6
  invFun := ![.black, .red, .blue, .green, .violet, .orange, .teal]
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite type instance on `TildeB2Vertex`. -/
instance instFintypeTildeB2Vertex : Fintype TildeB2Vertex :=
  Fintype.ofEquiv (Fin 7) tildeB2VertexEquivFin.symm

/-- Endpoints `(src, tgt)` of the $45$ oriented geometric edges `0..44` (matching Figure 2 edge
numbers `1..45` via `e ↦ e + 1`). -/
@[expose] def tildeB2EdgeEnds : Fin 45 → TildeB2Vertex × TildeB2Vertex :=
  ![ (.black, .red), (.red, .blue), (.blue, .black), (.black, .red), (.red, .blue),
     (.black, .red), (.red, .blue), (.black, .red), (.blue, .black), (.black, .red),
     (.black, .red), (.blue, .black), (.black, .red), (.red, .green), (.green, .black),
     (.black, .red), (.red, .green), (.black, .red), (.red, .green), (.green, .black),
     (.black, .red), (.black, .red), (.green, .black), (.red, .violet), (.violet, .black),
     (.red, .violet), (.black, .red), (.red, .violet), (.black, .red), (.violet, .black),
     (.black, .red), (.violet, .black), (.red, .orange), (.orange, .black), (.red, .orange),
     (.red, .orange), (.orange, .black), (.black, .red), (.orange, .black), (.red, .teal),
     (.teal, .black), (.red, .teal), (.red, .teal), (.teal, .black), (.teal, .black) ]

/-- The $45$ oriented triangle faces of Figure 2 (`0..44`), each given by its three forward edge
indices `(e₀, e₁, e₂)` in cyclic order `black → red → color → black`. -/
@[expose] def tildeB2Triangles (f : Fin 45) (i : Fin 3) : Fin 45 :=
  let t :=
    (![ (0, 1, 2), (3, 4, 2), (5, 6, 2), (7, 1, 8), (0, 4, 8),
        (9, 6, 8), (10, 1, 11), (12, 4, 11), (3, 6, 11), (5, 13, 14),
        (15, 16, 14), (17, 18, 14), (10, 13, 19), (20, 16, 19), (15, 18, 19),
        (21, 13, 22), (9, 16, 22), (12, 18, 22), (10, 23, 24), (7, 25, 24),
        (26, 27, 24), (28, 23, 29), (30, 25, 29), (3, 27, 29), (15, 23, 31),
        (9, 25, 31), (28, 27, 31), (7, 32, 33), (17, 34, 33), (30, 35, 33),
        (17, 32, 36), (37, 34, 36), (12, 35, 36), (26, 32, 38), (5, 34, 38),
        (21, 35, 38), (37, 39, 40), (20, 41, 40), (0, 42, 40), (30, 39, 43),
        (21, 41, 43), (20, 42, 43), (28, 39, 44), (26, 41, 44), (37, 42, 44) ] :
      Fin 45 → Fin 45 × Fin 45 × Fin 45) f
  match i with
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2

private lemma tildeB2_closed_fin (k : Fin 45) (i : Fin 3) :
    (tildeB2EdgeEnds (tildeB2Triangles k i)).2 =
      (tildeB2EdgeEnds (tildeB2Triangles k (finRotate 3 i))).1 := by
  revert k i; decide

/-- Oriented presentation complex for the $7$-vertex, $45$-edge, $45$-face $\tilde B_2$ complex
of Figure 2. -/
@[expose] def tildeB2PresentationComplex : PresentationComplex TildeB2Vertex 45 where
  src e := (tildeB2EdgeEnds e).1
  tgt e := (tildeB2EdgeEnds e).2
  faces := List.ofFn fun f : Fin 45 ↦ fun i : Fin 3 ↦ (tildeB2Triangles f i, true)
  closed := by
    intro f hf i
    obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hf
    exact tildeB2_closed_fin k i

/-- The $\tilde B_2$ polygonal complex realized as a `TauCeti.PolygonalComplex`. -/
@[expose] def tildeB2Complex : TauCeti.PolygonalComplex.{0, 0, 0} :=
  tildeB2PresentationComplex.toPolygonalComplex

private lemma tildeB2Complex_side_eq (f : Fin 45) (i : Fin 3) :
    tildeB2Complex.side ⟨f.1, f.2⟩ i = (tildeB2Triangles f i, true) :=
  congrArg (· i) (List.getElem_ofFn (i := f.1)
    (f := fun g : Fin 45 ↦ fun j : Fin 3 ↦ (tildeB2Triangles g j, true)) (by simp))

private lemma tildeB2Complex_outgoing_eq (f : Fin 45) (i : Fin 3) :
    tildeB2Complex.outgoing ⟨⟨f.1, f.2⟩, i⟩ = (tildeB2Triangles f i, true) := by
  rw [TauCeti.PolygonalComplex.outgoing_def]
  exact tildeB2Complex_side_eq f i

private lemma tildeB2Complex_rev_incoming_eq (f : Fin 45) (i : Fin 3) :
    tildeB2Complex.graph.rev (tildeB2Complex.incoming ⟨⟨f.1, f.2⟩, i⟩) =
      (tildeB2Triangles f ((finRotate 3).symm i), false) := by
  rw [TauCeti.PolygonalComplex.incoming_def]
  have hs := tildeB2Complex_side_eq f ((finRotate 3).symm i)
  change tildeB2Complex.side ⟨f.1, f.2⟩ ((finRotate 3).symm i) = _ at hs
  change ((tildeB2Complex.side ⟨f.1, f.2⟩ ((finRotate 3).symm i)).1,
    !(tildeB2Complex.side ⟨f.1, f.2⟩ ((finRotate 3).symm i)).2) = _
  rw [hs]
  rfl

/-- Number of vertices of `tildeB2Complex` ($7$). -/
theorem card_vertex_tildeB2Complex : Nat.card tildeB2Complex.graph.V = 7 := by
  change Nat.card TildeB2Vertex = 7
  rw [Nat.card_eq_fintype_card, Fintype.card_congr tildeB2VertexEquivFin, Fintype.card_fin]

/-- Number of oriented darts of `tildeB2Complex` ($90$). -/
theorem card_dart_tildeB2Complex : Nat.card tildeB2Complex.graph.E = 90 := by
  change Nat.card (Fin 45 × Bool) = 90
  rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- Number of geometric edges of `tildeB2Complex` ($45$). -/
theorem card_geomEdge_tildeB2Complex : Nat.card tildeB2Complex.graph.GeomEdge = 45 := by
  have h := card_dart_tildeB2Complex
  rw [TauCeti.SerreGraph.natCard_dart_eq_two_mul_geomEdge] at h
  omega

/-- Number of triangular faces of `tildeB2Complex` ($45$). -/
theorem card_face_tildeB2Complex : Nat.card tildeB2Complex.Face = 45 := by
  change Nat.card (Fin tildeB2PresentationComplex.faces.length) = 45
  rw [Nat.card_fin]
  rfl

/-- Euler characteristic of `tildeB2Complex` ($7 - 45 + 45 = 7$). -/
theorem eulerChar_tildeB2Complex : tildeB2Complex.eulerChar = 7 := by
  rw [TauCeti.PolygonalComplex.eulerChar_def, card_vertex_tildeB2Complex,
    card_geomEdge_tildeB2Complex, card_face_tildeB2Complex]
  norm_num

/-- Every face of `tildeB2Complex` is a triangle ($3$ sides). -/
theorem isTriangleComplex_tildeB2Complex : IsTriangleComplex tildeB2Complex :=
  fun _ ↦ rfl

/-- All $45 \times 3 = 135$ face sides of `tildeB2Complex` lie in the forward orientation of its
$1$-skeleton. -/
theorem hasAllSidesInOrientation_tildeB2Complex : HasAllSidesInOrientation tildeB2Complex := by
  refine ⟨{d | d.2 = true}, ?_, fun ⟨⟨f, hf⟩, i⟩ ↦ ?_⟩
  · rw [TauCeti.SerreGraph.isOrientation_iff]
    rintro ⟨e, _ | _⟩
    · change (false = true) ↔ ¬ (true = true); decide
    · change (true = true) ↔ ¬ (false = true); decide
  · change (tildeB2Complex.outgoing ⟨⟨f, hf⟩, i⟩).2 = true
    rw [tildeB2Complex_outgoing_eq ⟨f, hf⟩ i]

/-- `tildeB2Complex` admits a positive orientation. -/
theorem admitsPositiveOrientation_tildeB2Complex : AdmitsPositiveOrientation tildeB2Complex :=
  hasAllSidesInOrientation_tildeB2Complex.admitsPositiveOrientation

private lemma path_black_to_vertex (v : TildeB2Vertex) :
    Nonempty (tildeB2Complex.graph.Path .black v) := by
  cases v
  · exact ⟨.nil⟩
  · exact ⟨Quiver.Hom.toPath ⟨(0, true), rfl, rfl⟩⟩
  · exact ⟨Quiver.Hom.toPath ⟨(2, false), rfl, rfl⟩⟩
  · exact ⟨Quiver.Hom.toPath ⟨(14, false), rfl, rfl⟩⟩
  · exact ⟨Quiver.Hom.toPath ⟨(24, false), rfl, rfl⟩⟩
  · exact ⟨Quiver.Hom.toPath ⟨(33, false), rfl, rfl⟩⟩
  · exact ⟨Quiver.Hom.toPath ⟨(40, false), rfl, rfl⟩⟩

/-- `tildeB2Complex` is path-connected. -/
theorem isPathConnected_tildeB2Complex : tildeB2Complex.IsPathConnected := by
  refine ⟨⟨.black⟩, fun u v ↦ ?_⟩
  obtain ⟨pu⟩ := path_black_to_vertex u
  obtain ⟨pv⟩ := path_black_to_vertex v
  exact ⟨pu.reverse.comp pv⟩

/-- Topological $2$-dimensional CW realization of `tildeB2Complex`. -/
noncomputable abbrev tildeB2GeometricRealization : Type :=
  tildeB2Complex.Realization

end ComplexDefinition

section CanonicalLinkGraphs

/-- Canonical Levi incidence graph of the symplectic generalized quadrangle $W(2)$ over
`Configuration.SymplecticTwoPoint` and `Configuration.SymplecticTwoLine`. -/
abbrev symplecticQuadrangleGraph :
    SimpleGraph (Configuration.SymplecticTwoPoint ⊕ Configuration.SymplecticTwoLine) :=
  Configuration.leviGraph Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine

private def sympTwoVertexEquivFin30 :
    (Configuration.SymplecticTwoPoint ⊕ Configuration.SymplecticTwoLine) ≃ Fin 30 where
  toFun
    | .inl p => ⟨p.1, by omega⟩
    | .inr l => ⟨l.idx.1 + 15, by omega⟩
  invFun x :=
    if h : x.1 < 15 then .inl ⟨x.1, h⟩
    else .inr ⟨⟨x.1 - 15, by omega⟩⟩
  left_inv u := by
    rcases u with p | ⟨l⟩
    · simp [p.isLt]
    · simp
  right_inv x := by
    by_cases h : x.1 < 15
    · simp [h]
    · dsimp only
      simp only [h, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      omega

private def sympTwoAdjBool (u v : Fin 30) : Bool :=
  if h1 : u.1 < 15 then
    if _ : v.1 < 15 then false
    else Configuration.symplecticTwoInc ⟨u.1, h1⟩ ⟨v.1 - 15, by omega⟩
  else
    if h2 : v.1 < 15 then Configuration.symplecticTwoInc ⟨v.1, h2⟩ ⟨u.1 - 15, by omega⟩
    else false

private lemma sympTwoAdj_iff_sympTwoAdjBool (u v : Fin 30) :
    symplecticQuadrangleGraph.Adj (sympTwoVertexEquivFin30.symm u)
      (sympTwoVertexEquivFin30.symm v) ↔ sympTwoAdjBool u v = true := by
  by_cases hu : u.1 < 15 <;> by_cases hv : v.1 < 15
  · simp [sympTwoVertexEquivFin30, hu, hv, sympTwoAdjBool]
  · simp [sympTwoVertexEquivFin30, hu, hv, sympTwoAdjBool,
      Configuration.leviGraph_adj_inl_inr, Membership.mem]
  · simp [sympTwoVertexEquivFin30, hu, hv, sympTwoAdjBool,
      Configuration.leviGraph_adj_inr_inl, Membership.mem]
  · simp [sympTwoVertexEquivFin30, hu, hv, sympTwoAdjBool]

private def sympTwoFin30Graph : SimpleGraph (Fin 30) where
  Adj u v := sympTwoAdjBool u v = true
  symm := ⟨fun {u v} h ↦ by revert h; fin_cases u <;> revert v <;> decide⟩
  loopless := ⟨fun u h ↦ by revert h; fin_cases u <;> decide⟩

private local instance instDecidableRelSympTwoFin30GraphAdj : DecidableRel sympTwoFin30Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (sympTwoAdjBool u v = true))

private def sympTwoGraphIsoFin30 : symplecticQuadrangleGraph ≃g sympTwoFin30Graph where
  toEquiv := sympTwoVertexEquivFin30
  map_rel_iff' {u v} := by
    have h := (sympTwoAdj_iff_sympTwoAdjBool (sympTwoVertexEquivFin30 u)
      (sympTwoVertexEquivFin30 v)).symm
    simpa [sympTwoFin30Graph] using h

private lemma sympTwoFin30_degree (v : Fin 30) : sympTwoFin30Graph.degree v = 3 := by
  fin_cases v <;> decide

/-- `symplecticQuadrangleGraph` has $30$ vertices. -/
theorem card_symplecticQuadrangleGraph_verts :
    Nat.card (Configuration.SymplecticTwoPoint ⊕ Configuration.SymplecticTwoLine) = 30 := by
  rw [Nat.card_congr sympTwoVertexEquivFin30, Nat.card_fin]

/-- Every vertex of `symplecticQuadrangleGraph` has degree $3$ (neighborhood cardinality $3$). -/
theorem card_neighborSet_symplecticQuadrangleGraph
    (u : Configuration.SymplecticTwoPoint ⊕ Configuration.SymplecticTwoLine) :
    Nat.card (symplecticQuadrangleGraph.neighborSet u) = 3 := by
  rw [Nat.card_congr (sympTwoGraphIsoFin30.mapNeighborSet u), Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree, sympTwoFin30_degree]

/-- `symplecticQuadrangleGraph` has $45$ edges. -/
theorem card_edgeSet_symplecticQuadrangleGraph :
    Nat.card symplecticQuadrangleGraph.edgeSet = 45 := by
  rw [Nat.card_congr sympTwoGraphIsoFin30.mapEdgeSet]
  have hsum := sympTwoFin30Graph.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ u : Fin 30, sympTwoFin30Graph.degree u = 90 := by
    simp_rw [sympTwoFin30_degree, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [hdeg, ← SimpleGraph.card_edgeSet] at hsum
  rw [Nat.card_eq_fintype_card]
  omega

/-- `symplecticQuadrangleGraph` is bipartite. -/
theorem isBipartite_symplecticQuadrangleGraph : symplecticQuadrangleGraph.IsBipartite :=
  Configuration.isBipartite_leviGraph _ _

/-- `symplecticQuadrangleGraph` is a thick generalized quadrangle (`W(2)`). -/
theorem isGeneralizedQuadrangle_symplecticTwo :
    Configuration.IsGeneralizedQuadrangle
      Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine :=
  inferInstance

/-- `symplecticQuadrangleGraph` is connected. -/
theorem connected_symplecticQuadrangleGraph : symplecticQuadrangleGraph.Connected :=
  (Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
    (P := Configuration.SymplecticTwoPoint)
    (L := Configuration.SymplecticTwoLine)).connected_leviGraph

/-- `symplecticQuadrangleGraph` has extended girth $8$. -/
theorem egirth_symplecticQuadrangleGraph : symplecticQuadrangleGraph.egirth = 8 :=
  (Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
    (P := Configuration.SymplecticTwoPoint)
    (L := Configuration.SymplecticTwoLine)).egirth_leviGraph

/-- `symplecticQuadrangleGraph` has girth $8$. -/
theorem girth_symplecticQuadrangleGraph : symplecticQuadrangleGraph.girth = 8 := by
  rw [SimpleGraph.girth, egirth_symplecticQuadrangleGraph]; rfl

/-- `symplecticQuadrangleGraph` has extended diameter $4$. -/
theorem ediam_symplecticQuadrangleGraph : symplecticQuadrangleGraph.ediam = 4 :=
  (Configuration.IsGeneralizedQuadrangle.isGeneralizedPolygon_four
    (P := Configuration.SymplecticTwoPoint)
    (L := Configuration.SymplecticTwoLine)).ediam_leviGraph

/-- `symplecticQuadrangleGraph` has diameter $4$. -/
theorem diam_symplecticQuadrangleGraph : symplecticQuadrangleGraph.diam = 4 := by
  rw [SimpleGraph.diam, ediam_symplecticQuadrangleGraph]; rfl

/-- `completeBipartiteGraph (Fin 3) (Fin 3)` ($K_{3,3}$) has $6$ vertices. -/
theorem card_k33_verts : Nat.card (Fin 3 ⊕ Fin 3) = 6 := by
  rw [Nat.card_sum, Nat.card_fin]

/-- Every vertex of `completeBipartiteGraph (Fin 3) (Fin 3)` has degree $3$ (neighborhood
cardinality $3$). -/
theorem card_neighborSet_k33 (v : Fin 3 ⊕ Fin 3) :
    Nat.card ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet v) = 3 := by
  rcases v with i | j
  · have e : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (.inl i) ≃ Fin 3 :=
      { toFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl _ => False.elim (by simp at hx)
          | .inr j => j
        invFun := fun j ↦ ⟨.inr j, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with x | j
          · exact False.elim (by simp at hx)
          · rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_fin]
  · have e : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (.inr j) ≃ Fin 3 :=
      { toFun := fun ⟨x, hx⟩ ↦ match x with
          | .inl i => i
          | .inr _ => False.elim (by simp at hx)
        invFun := fun i ↦ ⟨.inl i, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with i | x
          · rfl
          · exact False.elim (by simp at hx)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_fin]

/-- `completeBipartiteGraph (Fin 3) (Fin 3)` has $9$ undirected edges. -/
theorem card_edgeSet_k33 :
    Nat.card (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet = 9 := by
  classical
  have hsum := (completeBipartiteGraph (Fin 3) (Fin 3)).sum_degrees_eq_twice_card_edges
  have hdeg_v : ∀ v : Fin 3 ⊕ Fin 3,
      (completeBipartiteGraph (Fin 3) (Fin 3)).degree v = 3 := fun v ↦ by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      card_neighborSet_k33 v]
  have hdeg : ∑ v : Fin 3 ⊕ Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).degree v = 18 := by
    simp_rw [hdeg_v, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    rfl
  rw [hdeg, ← Fintype.card_coe] at hsum
  have hcard : Fintype.card (completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset =
      Fintype.card (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ SimpleGraph.mem_edgeFinset)
  rw [Nat.card_eq_fintype_card]
  omega

/-- `completeBipartiteGraph (Fin 3) (Fin 3)` is bipartite. -/
theorem isBipartite_k33 : (completeBipartiteGraph (Fin 3) (Fin 3)).IsBipartite :=
  SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3)

/-- `completeBipartiteGraph (Fin 3) (Fin 3)` is connected. -/
theorem connected_k33 : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl 0, fun v ↦ ?_⟩
  rcases v with i | j
  · exact ⟨.cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 0) (.inr 0))
      (.cons (by simp) .nil)⟩
  · exact ⟨.cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 0) (.inr j))
      .nil⟩

private lemma k33_even_walk {u : Fin 3 ⊕ Fin 3}
    (w : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk u u) : Even w.length :=
  ((SimpleGraph.CompleteBipartiteGraph.bicoloring (Fin 3) (Fin 3)).even_length_iff_congr w).mpr
    (by simp)

/-- `completeBipartiteGraph (Fin 3) (Fin 3)` has extended girth $4$. -/
theorem egirth_k33 : (completeBipartiteGraph (Fin 3) (Fin 3)).egirth = 4 := by
  refine le_antisymm ?_ (SimpleGraph.le_egirth.mpr fun u w hw ↦ ?_)
  · let w₄ : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk (.inl 0) (.inl 0) :=
      .cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 0) (.inr 0)) <|
      .cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr 0) (.inl 1)) <|
      .cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 1) (.inr 1)) <|
      .cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr 1) (.inl 0)) .nil
    have hc : w₄.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by rw [SimpleGraph.Walk.isPath_def]; decide, by simp [w₄]⟩
    exact hc.egirth_le_length
  · have h3 := hw.three_le_length
    obtain ⟨m, hm⟩ := k33_even_walk w
    exact_mod_cast (by omega : 4 ≤ w.length)

/-- `completeBipartiteGraph (Fin 3) (Fin 3)` has girth $4$. -/
theorem girth_k33 : (completeBipartiteGraph (Fin 3) (Fin 3)).girth = 4 := by
  rw [SimpleGraph.girth, egirth_k33]; rfl

/-- `completeBipartiteGraph (Fin 3) (Fin 3)` has extended diameter $2$. -/
theorem ediam_k33 : (completeBipartiteGraph (Fin 3) (Fin 3)).ediam = 2 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · rcases u with i | i <;> rcases v with j | j
    · exact (SimpleGraph.Walk.cons
        (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr 0))
        (.cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr 0) (.inl j))
          .nil)).edist_le.trans (by simp)
    · exact (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j)
        ).toWalk.edist_le.trans (by simp)
    · exact (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr i) (.inl j)
        ).toWalk.edist_le.trans (by simp)
    · exact (SimpleGraph.Walk.cons
        (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inr i) (.inl 0))
        (.cons (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 0) (.inr j))
          .nil)).edist_le.trans (by simp)
  · have hnd : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 0) (.inl 1) := by simp
    obtain ⟨w, hw⟩ := connected_k33.exists_walk_length_eq_edist (.inl 0) (.inl 1)
    have h0 : w.length ≠ 0 := fun h ↦ by cases SimpleGraph.Walk.eq_of_length_eq_zero h
    have h1 : w.length ≠ 1 := fun h ↦ hnd (w.adj_of_length_eq_one h)
    exact (Nat.cast_le.mpr (by omega : 2 ≤ w.length)).trans
      (hw.trans_le SimpleGraph.edist_le_ediam)

/-- `completeBipartiteGraph (Fin 3) (Fin 3)` has diameter $2$. -/
theorem diam_k33 : (completeBipartiteGraph (Fin 3) (Fin 3)).diam = 2 := by
  rw [SimpleGraph.diam, ediam_k33]; rfl

end CanonicalLinkGraphs

section LinkIsomorphisms

private noncomputable def serreGraphIsoOfCornerBijection
    {C : TauCeti.PolygonalComplex.{0, 0, 0}} {v : C.graph.V} {W : Type} {G : SimpleGraph W}
    {CornerIdx : Type} [Fintype CornerIdx] [Fintype G.Dart]
    (φV : (C.vertexLink v).V ≃ W) (φC : CornerIdx ≃ {c : C.Corner // C.cornerVertex c = v})
    (hcard : Fintype.card G.Dart = 2 * Fintype.card CornerIdx)
    (hadj : ∀ k : CornerIdx,
      G.Adj (φV ⟨C.outgoing (φC k).1, (C.src_outgoing _).symm ▸ (φC k).2⟩)
        (φV ⟨C.graph.rev (C.incoming (φC k).1), by
          have ht := C.tgt_incoming (φC k).1
          rw [TauCeti.SerreGraph.tgt_def] at ht
          exact ht.trans (φC k).2⟩))
    (hinj : Function.Injective fun k : CornerIdx ↦
      s(φV ⟨C.outgoing (φC k).1, (C.src_outgoing _).symm ▸ (φC k).2⟩,
        φV ⟨C.graph.rev (C.incoming (φC k).1), by
          have ht := C.tgt_incoming (φC k).1
          rw [TauCeti.SerreGraph.tgt_def] at ht
          exact ht.trans (φC k).2⟩)) :
    TauCeti.SerreGraph.Iso (C.vertexLink v) G.toSerreGraph := by
  let a (k : CornerIdx) : W :=
    φV ⟨C.outgoing (φC k).1, (C.src_outgoing _).symm ▸ (φC k).2⟩
  let b (k : CornerIdx) : W :=
    φV ⟨C.graph.rev (C.incoming (φC k).1), by
      have ht := C.tgt_incoming (φC k).1
      rw [TauCeti.SerreGraph.tgt_def] at ht
      exact ht.trans (φC k).2⟩
  let toDart (p : CornerIdx × Bool) : G.Dart :=
    if p.2 then ⟨(a p.1, b p.1), hadj p.1⟩ else ⟨(b p.1, a p.1), (hadj p.1).symm⟩
  have htoDart_inj : Function.Injective toDart := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h
    have hs2 : s((toDart (k₁, b₁)).fst, (toDart (k₁, b₁)).snd) =
        s((toDart (k₂, b₂)).fst, (toDart (k₂, b₂)).snd) := by rw [h]
    have hpair : ∀ k d, s((toDart (k, d)).fst, (toDart (k, d)).snd) = s(a k, b k) := by
      intro k d; cases d <;> dsimp [toDart]
      exact Sym2.eq_swap
    rw [hpair, hpair] at hs2
    obtain rfl : k₁ = k₂ := hinj hs2
    cases b₁ <;> cases b₂
    · rfl
    · exfalso
      have hf := congrArg (fun d : G.Dart ↦ d.fst) h
      dsimp [toDart] at hf
      exact (hadj k₁).ne hf.symm
    · exfalso
      have hf := congrArg (fun d : G.Dart ↦ d.fst) h
      dsimp [toDart] at hf
      exact (hadj k₁).ne hf
    · rfl
  have hbij : Function.Bijective toDart :=
    (Fintype.bijective_iff_injective_and_card toDart).mpr
      ⟨htoDart_inj, by rw [Fintype.card_prod, Fintype.card_bool, mul_comm, hcard]⟩
  let equivE : (C.vertexLink v).E ≃ G.toSerreGraph.E :=
    (Equiv.prodCongr φC.symm (Equiv.refl Bool)).trans (Equiv.ofBijective toDart hbij)
  have heq : ∀ (k : CornerIdx) (d : Bool), equivE (φC k, d) = toDart (k, d) := fun k d ↦
    congrArg (Equiv.ofBijective toDart hbij) (Prod.ext (φC.symm_apply_apply k) rfl)
  refine
    { equivV := φV
      equivE := equivE
      map_src := fun d ↦ ?_
      map_rev := fun d ↦ ?_ }
  · rcases d with ⟨c, dir⟩
    obtain ⟨k, rfl⟩ := φC.surjective c
    cases dir
    · rw [heq k false]
      exact (congrArg φV (Subtype.ext (C.vertexLink_src_false (φC k)))).symm
    · rw [heq k true]
      exact (congrArg φV (Subtype.ext (C.vertexLink_src_true (φC k)))).symm
  · rcases d with ⟨c, dir⟩
    obtain ⟨k, rfl⟩ := φC.surjective c
    have hsymm : toDart (k, !dir) = (toDart (k, dir)).symm := by
      cases dir <;> exact SimpleGraph.Dart.ext _ _ rfl
    change equivE (φC k, !dir) = (equivE (φC k, dir)).symm
    rw [heq k (!dir), heq k dir, hsymm]

private def blackVertexInv : Fin 30 → Fin 45 × Bool :=
  ![ (2, false), (22, false), (24, false), (8, false), (40, false),
     (31, false), (33, false), (11, false), (29, false), (36, false),
     (19, false), (38, false), (14, false), (43, false), (44, false),
     (0, true), (12, true), (28, true), (3, true), (5, true),
     (10, true), (30, true), (9, true), (7, true), (21, true),
     (15, true), (37, true), (20, true), (17, true), (26, true) ]

private def blackIdxOfEdge : Fin 45 → Fin 30 :=
  ![ 15, 0, 0, 18, 0, 19, 0, 23, 3, 22, 20, 7, 16, 0, 12,
     25, 0, 28, 0, 10, 27, 24, 1, 0, 2, 0, 29, 0, 17, 8,
     21, 5, 0, 6, 0, 0, 9, 26, 11, 0, 4, 0, 0, 13, 14 ]

private def redVertexInv : Fin 30 → Fin 45 × Bool :=
  ![ (0, false), (17, false), (30, false), (7, false), (10, false),
     (26, false), (9, false), (12, false), (3, false), (15, false),
     (21, false), (37, false), (20, false), (5, false), (28, false),
     (1, true), (18, true), (27, true), (4, true), (42, true),
     (35, true), (6, true), (32, true), (25, true), (34, true),
     (41, true), (23, true), (13, true), (16, true), (39, true) ]

private def redIdxOfEdge : Fin 45 → Fin 30 :=
  ![ 0, 15, 0, 8, 18, 13, 21, 3, 0, 6, 4, 0, 7, 27, 0,
     9, 28, 1, 16, 0, 12, 10, 0, 26, 0, 23, 5, 17, 14, 0,
     2, 0, 22, 0, 24, 20, 0, 11, 0, 29, 0, 25, 19, 0, 0 ]

private def sympTwoDartEquiv : symplecticQuadrangleGraph.Dart ≃ sympTwoFin30Graph.Dart where
  toFun d := ⟨(sympTwoGraphIsoFin30 d.fst, sympTwoGraphIsoFin30 d.snd),
    sympTwoGraphIsoFin30.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨(sympTwoGraphIsoFin30.symm d.fst, sympTwoGraphIsoFin30.symm d.snd),
    sympTwoGraphIsoFin30.symm.map_adj_iff.mpr d.adj⟩
  left_inv _ := SimpleGraph.Dart.ext _ _ (Prod.ext (by simp) (by simp))
  right_inv _ := SimpleGraph.Dart.ext _ _ (Prod.ext (by simp) (by simp))

private lemma card_dart_sympTwo :
    let _ : DecidableRel sympTwoFin30Graph.Adj := instDecidableRelSympTwoFin30GraphAdj
    let _ : Fintype symplecticQuadrangleGraph.Dart :=
      Fintype.ofEquiv sympTwoFin30Graph.Dart sympTwoDartEquiv.symm
    Fintype.card symplecticQuadrangleGraph.Dart = 90 := by
  intro _ _
  rw [Fintype.card_congr sympTwoDartEquiv, SimpleGraph.dart_card_eq_sum_degrees]
  simp [sympTwoFin30_degree]

private def dartSrcBool (d : Fin 45 × Bool) : TildeB2Vertex :=
  if d.2 then (tildeB2EdgeEnds d.1).1 else (tildeB2EdgeEnds d.1).2

private lemma black_inv_src (i : Fin 30) : dartSrcBool (blackVertexInv i) = .black := by
  revert i; decide

private lemma black_left_inv (e : Fin 45) (b : Bool) :
    dartSrcBool (e, b) = .black → blackVertexInv (blackIdxOfEdge e) = (e, b) := by
  cases b <;> revert e <;> decide

private lemma black_right_inv (i : Fin 30) : blackIdxOfEdge (blackVertexInv i).1 = i := by
  revert i; decide

private lemma black_corner_side (f : Fin 45) (i : Fin 3) :
    dartSrcBool (tildeB2Triangles f i, true) = .black ↔ i = 0 := by
  revert f i; decide

private lemma black_corner_adj (f : Fin 45) :
    sympTwoAdjBool (blackIdxOfEdge (tildeB2Triangles f 0))
      (blackIdxOfEdge (tildeB2Triangles f 2)) = true := by
  revert f; decide

private lemma black_corner_inj (f₁ f₂ : Fin 45) :
    s(blackIdxOfEdge (tildeB2Triangles f₁ 0), blackIdxOfEdge (tildeB2Triangles f₁ 2)) =
      s(blackIdxOfEdge (tildeB2Triangles f₂ 0), blackIdxOfEdge (tildeB2Triangles f₂ 2)) →
      f₁ = f₂ := by
  fin_cases f₁ <;> revert f₂ <;> decide

private lemma red_inv_src (i : Fin 30) : dartSrcBool (redVertexInv i) = .red := by
  revert i; decide

private lemma red_left_inv (e : Fin 45) (b : Bool) :
    dartSrcBool (e, b) = .red → redVertexInv (redIdxOfEdge e) = (e, b) := by
  cases b <;> revert e <;> decide

private lemma red_right_inv (i : Fin 30) : redIdxOfEdge (redVertexInv i).1 = i := by
  revert i; decide

private lemma red_corner_side (f : Fin 45) (i : Fin 3) :
    dartSrcBool (tildeB2Triangles f i, true) = .red ↔ i = 1 := by
  revert f i; decide

private lemma red_corner_adj (f : Fin 45) :
    sympTwoAdjBool (redIdxOfEdge (tildeB2Triangles f 1))
      (redIdxOfEdge (tildeB2Triangles f 0)) = true := by
  revert f; decide

private lemma red_corner_inj (f₁ f₂ : Fin 45) :
    s(redIdxOfEdge (tildeB2Triangles f₁ 1), redIdxOfEdge (tildeB2Triangles f₁ 0)) =
      s(redIdxOfEdge (tildeB2Triangles f₂ 1), redIdxOfEdge (tildeB2Triangles f₂ 0)) →
      f₁ = f₂ := by
  fin_cases f₁ <;> revert f₂ <;> decide

/-- The link of vertex `.black` in `tildeB2Complex` is isomorphic to `symplecticQuadrangleGraph`
(the Levi graph of $W(2)$). -/
theorem tildeB2LinkIso_black :
    Nonempty (TauCeti.SerreGraph.Iso (tildeB2Complex.vertexLink .black)
      symplecticQuadrangleGraph.toSerreGraph) := by
  let _ : DecidableRel sympTwoFin30Graph.Adj := instDecidableRelSympTwoFin30GraphAdj
  let φV : (tildeB2Complex.vertexLink .black).V ≃
      (Configuration.SymplecticTwoPoint ⊕ Configuration.SymplecticTwoLine) :=
    { toFun := fun d ↦ sympTwoVertexEquivFin30.symm (blackIdxOfEdge d.1.1)
      invFun := fun u ↦ ⟨blackVertexInv (sympTwoVertexEquivFin30 u), black_inv_src _⟩
      left_inv := fun ⟨⟨e, b⟩, hd⟩ ↦ Subtype.ext (by
        dsimp only; rw [Equiv.apply_symm_apply]; exact black_left_inv e b hd)
      right_inv := fun u ↦ by dsimp only; rw [black_right_inv, Equiv.symm_apply_apply] }
  let φC : Fin 45 ≃ {c : tildeB2Complex.Corner // tildeB2Complex.cornerVertex c = .black} :=
    { toFun := fun f ↦ ⟨⟨⟨f.1, f.2⟩, (0 : Fin 3)⟩, by
        rw [← TauCeti.PolygonalComplex.src_outgoing, tildeB2Complex_outgoing_eq]
        exact (black_corner_side f 0).mpr rfl⟩
      invFun := fun ⟨⟨⟨f, hf⟩, _⟩, _⟩ ↦ ⟨f, hf⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨f, hf⟩, side⟩, hc⟩ ↦ Subtype.ext (by
        rw [← TauCeti.PolygonalComplex.src_outgoing, TauCeti.PolygonalComplex.outgoing_def] at hc
        change tildeB2Complex.graph.src (tildeB2Complex.side ⟨f, hf⟩ side) = .black at hc
        rw [tildeB2Complex_side_eq ⟨f, hf⟩ side] at hc
        have hside : (side : Fin 3) = (0 : Fin 3) := (black_corner_side ⟨f, hf⟩ side).mp hc
        have hside' : side = finCongr rfl (0 : Fin 3) := Fin.ext (congrArg Fin.val hside)
        subst hside'; rfl) }
  have h1 : ∀ f : Fin 45, φV ⟨tildeB2Complex.outgoing (φC f).1,
      (tildeB2Complex.src_outgoing _).symm ▸ (φC f).2⟩ =
      sympTwoVertexEquivFin30.symm (blackIdxOfEdge (tildeB2Triangles f 0)) := fun f ↦ by
    change sympTwoVertexEquivFin30.symm
      (blackIdxOfEdge (tildeB2Complex.outgoing ⟨⟨f.1, f.2⟩, (0 : Fin 3)⟩).1) = _
    rw [tildeB2Complex_outgoing_eq f 0]
  have h2 : ∀ f : Fin 45, φV ⟨tildeB2Complex.graph.rev (tildeB2Complex.incoming (φC f).1), by
      have ht := tildeB2Complex.tgt_incoming (φC f).1
      rw [TauCeti.SerreGraph.tgt_def] at ht
      exact ht.trans (φC f).2⟩ =
      sympTwoVertexEquivFin30.symm (blackIdxOfEdge (tildeB2Triangles f 2)) := fun f ↦ by
    change sympTwoVertexEquivFin30.symm
      (blackIdxOfEdge (tildeB2Complex.graph.rev
        (tildeB2Complex.incoming ⟨⟨f.1, f.2⟩, (0 : Fin 3)⟩)).1) = _
    rw [tildeB2Complex_rev_incoming_eq f 0]
    rfl
  have hadj : ∀ f : Fin 45,
      symplecticQuadrangleGraph.Adj
        (φV ⟨tildeB2Complex.outgoing (φC f).1, (tildeB2Complex.src_outgoing _).symm ▸ (φC f).2⟩)
        (φV ⟨tildeB2Complex.graph.rev (tildeB2Complex.incoming (φC f).1), by
          have ht := tildeB2Complex.tgt_incoming (φC f).1
          rw [TauCeti.SerreGraph.tgt_def] at ht
          exact ht.trans (φC f).2⟩) := fun f ↦ by
    rw [h1 f, h2 f, sympTwoAdj_iff_sympTwoAdjBool]
    exact black_corner_adj f
  have hinj : Function.Injective fun f : Fin 45 ↦
      s(φV ⟨tildeB2Complex.outgoing (φC f).1, (tildeB2Complex.src_outgoing _).symm ▸ (φC f).2⟩,
        φV ⟨tildeB2Complex.graph.rev (tildeB2Complex.incoming (φC f).1), by
          have ht := tildeB2Complex.tgt_incoming (φC f).1
          rw [TauCeti.SerreGraph.tgt_def] at ht
          exact ht.trans (φC f).2⟩) := by
    intro f₁ f₂ h
    dsimp only at h
    rw [h1 f₁, h2 f₁, h1 f₂, h2 f₂] at h
    have hidx : s(blackIdxOfEdge (tildeB2Triangles f₁ 0),
        blackIdxOfEdge (tildeB2Triangles f₁ 2)) =
        s(blackIdxOfEdge (tildeB2Triangles f₂ 0),
        blackIdxOfEdge (tildeB2Triangles f₂ 2)) := by
      simpa using congrArg (Sym2.map sympTwoVertexEquivFin30) h
    exact black_corner_inj f₁ f₂ hidx
  let _ : Fintype symplecticQuadrangleGraph.Dart :=
    Fintype.ofEquiv sympTwoFin30Graph.Dart sympTwoDartEquiv.symm
  exact ⟨serreGraphIsoOfCornerBijection φV φC
    (by rw [card_dart_sympTwo, Fintype.card_fin]) hadj hinj⟩

/-- The link of vertex `.red` in `tildeB2Complex` is isomorphic to `symplecticQuadrangleGraph`
(the Levi graph of $W(2)$). -/
theorem tildeB2LinkIso_red :
    Nonempty (TauCeti.SerreGraph.Iso (tildeB2Complex.vertexLink .red)
      symplecticQuadrangleGraph.toSerreGraph) := by
  let _ : DecidableRel sympTwoFin30Graph.Adj := instDecidableRelSympTwoFin30GraphAdj
  let φV : (tildeB2Complex.vertexLink .red).V ≃
      (Configuration.SymplecticTwoPoint ⊕ Configuration.SymplecticTwoLine) :=
    { toFun := fun d ↦ sympTwoVertexEquivFin30.symm (redIdxOfEdge d.1.1)
      invFun := fun u ↦ ⟨redVertexInv (sympTwoVertexEquivFin30 u), red_inv_src _⟩
      left_inv := fun ⟨⟨e, b⟩, hd⟩ ↦ Subtype.ext (by
        dsimp only; rw [Equiv.apply_symm_apply]; exact red_left_inv e b hd)
      right_inv := fun u ↦ by dsimp only; rw [red_right_inv, Equiv.symm_apply_apply] }
  let φC : Fin 45 ≃ {c : tildeB2Complex.Corner // tildeB2Complex.cornerVertex c = .red} :=
    { toFun := fun f ↦ ⟨⟨⟨f.1, f.2⟩, (1 : Fin 3)⟩, by
        rw [← TauCeti.PolygonalComplex.src_outgoing, tildeB2Complex_outgoing_eq]
        exact (red_corner_side f 1).mpr rfl⟩
      invFun := fun ⟨⟨⟨f, hf⟩, _⟩, _⟩ ↦ ⟨f, hf⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨f, hf⟩, side⟩, hc⟩ ↦ Subtype.ext (by
        rw [← TauCeti.PolygonalComplex.src_outgoing, TauCeti.PolygonalComplex.outgoing_def] at hc
        change tildeB2Complex.graph.src (tildeB2Complex.side ⟨f, hf⟩ side) = .red at hc
        rw [tildeB2Complex_side_eq ⟨f, hf⟩ side] at hc
        have hside : (side : Fin 3) = (1 : Fin 3) := (red_corner_side ⟨f, hf⟩ side).mp hc
        have hside' : side = finCongr rfl (1 : Fin 3) := Fin.ext (congrArg Fin.val hside)
        subst hside'; rfl) }
  have h1 : ∀ f : Fin 45, φV ⟨tildeB2Complex.outgoing (φC f).1,
      (tildeB2Complex.src_outgoing _).symm ▸ (φC f).2⟩ =
      sympTwoVertexEquivFin30.symm (redIdxOfEdge (tildeB2Triangles f 1)) := fun f ↦ by
    change sympTwoVertexEquivFin30.symm
      (redIdxOfEdge (tildeB2Complex.outgoing ⟨⟨f.1, f.2⟩, (1 : Fin 3)⟩).1) = _
    rw [tildeB2Complex_outgoing_eq f 1]
  have h2 : ∀ f : Fin 45, φV ⟨tildeB2Complex.graph.rev (tildeB2Complex.incoming (φC f).1), by
      have ht := tildeB2Complex.tgt_incoming (φC f).1
      rw [TauCeti.SerreGraph.tgt_def] at ht
      exact ht.trans (φC f).2⟩ =
      sympTwoVertexEquivFin30.symm (redIdxOfEdge (tildeB2Triangles f 0)) := fun f ↦ by
    change sympTwoVertexEquivFin30.symm
      (redIdxOfEdge (tildeB2Complex.graph.rev
        (tildeB2Complex.incoming ⟨⟨f.1, f.2⟩, (1 : Fin 3)⟩)).1) = _
    rw [tildeB2Complex_rev_incoming_eq f 1]
    rfl
  have hadj : ∀ f : Fin 45,
      symplecticQuadrangleGraph.Adj
        (φV ⟨tildeB2Complex.outgoing (φC f).1, (tildeB2Complex.src_outgoing _).symm ▸ (φC f).2⟩)
        (φV ⟨tildeB2Complex.graph.rev (tildeB2Complex.incoming (φC f).1), by
          have ht := tildeB2Complex.tgt_incoming (φC f).1
          rw [TauCeti.SerreGraph.tgt_def] at ht
          exact ht.trans (φC f).2⟩) := fun f ↦ by
    rw [h1 f, h2 f, sympTwoAdj_iff_sympTwoAdjBool]
    exact red_corner_adj f
  have hinj : Function.Injective fun f : Fin 45 ↦
      s(φV ⟨tildeB2Complex.outgoing (φC f).1, (tildeB2Complex.src_outgoing _).symm ▸ (φC f).2⟩,
        φV ⟨tildeB2Complex.graph.rev (tildeB2Complex.incoming (φC f).1), by
          have ht := tildeB2Complex.tgt_incoming (φC f).1
          rw [TauCeti.SerreGraph.tgt_def] at ht
          exact ht.trans (φC f).2⟩) := by
    intro f₁ f₂ h
    dsimp only at h
    rw [h1 f₁, h2 f₁, h1 f₂, h2 f₂] at h
    have hidx : s(redIdxOfEdge (tildeB2Triangles f₁ 1),
        redIdxOfEdge (tildeB2Triangles f₁ 0)) =
        s(redIdxOfEdge (tildeB2Triangles f₂ 1),
        redIdxOfEdge (tildeB2Triangles f₂ 0)) := by
      simpa using congrArg (Sym2.map sympTwoVertexEquivFin30) h
    exact red_corner_inj f₁ f₂ hidx
  let _ : Fintype symplecticQuadrangleGraph.Dart :=
    Fintype.ofEquiv sympTwoFin30Graph.Dart sympTwoDartEquiv.symm
  exact ⟨serreGraphIsoOfCornerBijection φV φC
    (by rw [card_dart_sympTwo, Fintype.card_fin]) hadj hinj⟩

private def colorOutEdge (k : Fin 5) (i : Fin 3) : Fin 45 :=
  match k with
  | 0 => ![2, 8, 11] i | 1 => ![14, 19, 22] i | 2 => ![24, 29, 31] i
  | 3 => ![33, 36, 38] i | 4 => ![40, 43, 44] i

private def colorInEdge (k : Fin 5) (j : Fin 3) : Fin 45 :=
  match k with
  | 0 => ![1, 4, 6] j | 1 => ![13, 16, 18] j | 2 => ![23, 25, 27] j
  | 3 => ![32, 34, 35] j | 4 => ![39, 41, 42] j

private def colorEdgeToK33 (k : Fin 5) (e : Fin 45) : Fin 3 ⊕ Fin 3 :=
  if e = colorOutEdge k 0 then .inl 0
  else if e = colorOutEdge k 1 then .inl 1
  else if e = colorOutEdge k 2 then .inl 2
  else if e = colorInEdge k 0 then .inr 0
  else if e = colorInEdge k 1 then .inr 1
  else .inr 2

/-- Map block index `0..4` to the $5$ color vertices (`blue`, `green`, `violet`, `orange`, `teal`).
-/
@[expose] def colorVertexOfBlock : Fin 5 → TildeB2Vertex
  | 0 => .blue | 1 => .green | 2 => .violet | 3 => .orange | 4 => .teal

private def colorBlockInv (k : Fin 5) : Fin 3 ⊕ Fin 3 → Fin 45 × Bool
  | .inl i => (colorOutEdge k i, true)
  | .inr j => (colorInEdge k j, false)

private lemma color_inv_src_inl (k : Fin 5) (i : Fin 3) :
    dartSrcBool (colorBlockInv k (.inl i)) = colorVertexOfBlock k := by
  revert k i; decide

private lemma color_inv_src_inr (k : Fin 5) (j : Fin 3) :
    dartSrcBool (colorBlockInv k (.inr j)) = colorVertexOfBlock k := by
  revert k j; decide

private lemma color_inv_src (k : Fin 5) (u : Fin 3 ⊕ Fin 3) :
    dartSrcBool (colorBlockInv k u) = colorVertexOfBlock k := by
  rcases u with i | j
  · exact color_inv_src_inl k i
  · exact color_inv_src_inr k j

private lemma color_left_inv (k : Fin 5) (e : Fin 45) (b : Bool) :
    dartSrcBool (e, b) = colorVertexOfBlock k → colorBlockInv k (colorEdgeToK33 k e) = (e, b) := by
  cases b <;> revert k e <;> decide

private lemma color_right_inv_inl (k : Fin 5) (i : Fin 3) :
    colorEdgeToK33 k (colorBlockInv k (.inl i)).1 = .inl i := by
  revert k i; decide

private lemma color_right_inv_inr (k : Fin 5) (j : Fin 3) :
    colorEdgeToK33 k (colorBlockInv k (.inr j)).1 = .inr j := by
  revert k j; decide

private lemma color_right_inv (k : Fin 5) (u : Fin 3 ⊕ Fin 3) :
    colorEdgeToK33 k (colorBlockInv k u).1 = u := by
  rcases u with i | j
  · exact color_right_inv_inl k i
  · exact color_right_inv_inr k j

private lemma color_face_vert (k : Fin 5) (i j : Fin 3) :
    dartSrcBool (tildeB2Triangles ⟨9 * k.1 + 3 * i.1 + j.1, by omega⟩ 2, true) =
      colorVertexOfBlock k := by
  revert k i j; decide

private lemma color_corner_only (k : Fin 5) (f : Fin 45) (side : Fin 3) :
    dartSrcBool (tildeB2Triangles f side, true) = colorVertexOfBlock k →
      side = 2 ∧ f.1 / 9 = k.1 := by
  revert k f side; decide

private lemma color_side2 (k : Fin 5) (i j : Fin 3) :
    tildeB2Triangles ⟨9 * k.1 + 3 * i.1 + j.1, by omega⟩ 2 = colorOutEdge k i := by
  revert k i j; decide

private lemma color_side1 (k : Fin 5) (i j : Fin 3) :
    tildeB2Triangles ⟨9 * k.1 + 3 * i.1 + j.1, by omega⟩ 1 = colorInEdge k j := by
  revert k i j; decide

private lemma card_dart_k33 :
    let _ : Fintype (completeBipartiteGraph (Fin 3) (Fin 3)).Dart := by
      classical
      exact inferInstance
    Fintype.card (completeBipartiteGraph (Fin 3) (Fin 3)).Dart = 18 := by
  intro _
  classical
  rw [SimpleGraph.dart_card_eq_sum_degrees]
  have hdeg : ∀ v : Fin 3 ⊕ Fin 3,
      (completeBipartiteGraph (Fin 3) (Fin 3)).degree v = 3 := fun v ↦ by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      card_neighborSet_k33 v]
  simp [hdeg]

private lemma tildeB2LinkIso_colorBlock (k : Fin 5) :
    HasLinkGraph tildeB2Complex (colorVertexOfBlock k)
      (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  let v := colorVertexOfBlock k
  let φV : (tildeB2Complex.vertexLink v).V ≃ Fin 3 ⊕ Fin 3 :=
    { toFun := fun d ↦ colorEdgeToK33 k d.1.1
      invFun := fun u ↦ ⟨colorBlockInv k u, color_inv_src k u⟩
      left_inv := fun ⟨⟨e, b⟩, hd⟩ ↦ Subtype.ext (color_left_inv k e b hd)
      right_inv := fun u ↦ color_right_inv k u }
  let faceOf (p : Fin 3 × Fin 3) : Fin 45 := ⟨9 * k.1 + 3 * p.1.1 + p.2.1, by omega⟩
  let φC : Fin 3 × Fin 3 ≃ {c : tildeB2Complex.Corner // tildeB2Complex.cornerVertex c = v} :=
    { toFun := fun p ↦ ⟨⟨⟨(faceOf p).1, (faceOf p).2⟩, (2 : Fin 3)⟩, by
        rw [← TauCeti.PolygonalComplex.src_outgoing, tildeB2Complex_outgoing_eq]
        exact color_face_vert k p.1 p.2⟩
      invFun := fun ⟨⟨⟨f, _⟩, _⟩, _⟩ ↦ (⟨(f % 9) / 3, by omega⟩, ⟨f % 3, by omega⟩)
      left_inv := fun ⟨i, j⟩ ↦ Prod.ext (Fin.ext (by simp [faceOf]; omega))
        (Fin.ext (by simp [faceOf]; omega))
      right_inv := fun ⟨⟨⟨f, hf⟩, side⟩, hc⟩ ↦ Subtype.ext (by
        have hfl : f < 45 := hf
        rw [← TauCeti.PolygonalComplex.src_outgoing, TauCeti.PolygonalComplex.outgoing_def] at hc
        change tildeB2Complex.graph.src (tildeB2Complex.side ⟨f, hf⟩ side) = v at hc
        rw [tildeB2Complex_side_eq ⟨f, hf⟩ side] at hc
        obtain ⟨hs, hk⟩ := color_corner_only k ⟨f, hf⟩ side hc
        change f / 9 = k.1 at hk
        have hfeq : (faceOf (⟨(f % 9) / 3, by omega⟩, ⟨f % 3, by omega⟩)).1 = f := by
          change 9 * k.1 + 3 * ((f % 9) / 3) + f % 3 = f
          omega
        exact Sigma.ext (Fin.ext hfeq)
          ((Fin.heq_ext_iff rfl).mpr (by simpa using congrArg Fin.val hs.symm))) }
  have h1 : ∀ i j : Fin 3, φV ⟨tildeB2Complex.outgoing (φC (i, j)).1,
      (tildeB2Complex.src_outgoing _).symm ▸ (φC (i, j)).2⟩ = .inl i := fun i j ↦ by
    change colorEdgeToK33 k (tildeB2Complex.outgoing ⟨⟨(faceOf (i, j)).1, _⟩, (2 : Fin 3)⟩).1 = _
    rw [tildeB2Complex_outgoing_eq, color_side2 k i j]
    exact color_right_inv_inl k i
  have h2 : ∀ i j : Fin 3, φV ⟨tildeB2Complex.graph.rev (tildeB2Complex.incoming (φC (i, j)).1),
      by
        have ht := tildeB2Complex.tgt_incoming (φC (i, j)).1
        rw [TauCeti.SerreGraph.tgt_def] at ht
        exact ht.trans (φC (i, j)).2⟩ = .inr j := fun i j ↦ by
    change colorEdgeToK33 k (tildeB2Complex.graph.rev
      (tildeB2Complex.incoming ⟨⟨(faceOf (i, j)).1, _⟩, (2 : Fin 3)⟩)).1 = _
    rw [tildeB2Complex_rev_incoming_eq]
    change colorEdgeToK33 k (tildeB2Triangles (faceOf (i, j)) 1) = .inr j
    rw [color_side1 k i j]
    exact color_right_inv_inr k j
  have hadj : ∀ p : Fin 3 × Fin 3,
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
        (φV ⟨tildeB2Complex.outgoing (φC p).1, (tildeB2Complex.src_outgoing _).symm ▸ (φC p).2⟩)
        (φV ⟨tildeB2Complex.graph.rev (tildeB2Complex.incoming (φC p).1), by
          have ht := tildeB2Complex.tgt_incoming (φC p).1
          rw [TauCeti.SerreGraph.tgt_def] at ht
          exact ht.trans (φC p).2⟩) := fun ⟨i, j⟩ ↦ by
    rw [h1 i j, h2 i j]; simp
  have hinj : Function.Injective fun p : Fin 3 × Fin 3 ↦
      s(φV ⟨tildeB2Complex.outgoing (φC p).1, (tildeB2Complex.src_outgoing _).symm ▸ (φC p).2⟩,
        φV ⟨tildeB2Complex.graph.rev (tildeB2Complex.incoming (φC p).1), by
          have ht := tildeB2Complex.tgt_incoming (φC p).1
          rw [TauCeti.SerreGraph.tgt_def] at ht
          exact ht.trans (φC p).2⟩) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    dsimp only at h
    rw [h1 i₁ j₁, h2 i₁ j₁, h1 i₂ j₂, h2 i₂ j₂, Sym2.eq_iff] at h
    rcases h with ⟨ha, hb⟩ | ⟨ha, _⟩
    · exact Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hb)
    · cases ha
  exact ⟨serreGraphIsoOfCornerBijection φV φC
    (by rw [card_dart_k33, Fintype.card_prod, Fintype.card_fin]) hadj hinj⟩

/-- Each of the $5$ color vertices (`blue`, `green`, `violet`, `orange`, `teal`) of
`tildeB2Complex` has link graph isomorphic to
$K_{3,3} = \mathrm{completeBipartiteGraph}\ 3\ 3$. -/
theorem tildeB2LinkIso_color (v : TildeB2Vertex) (hv : v ≠ .black ∧ v ≠ .red) :
    HasLinkGraph tildeB2Complex v (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  cases v
  · exact absurd rfl hv.1
  · exact absurd rfl hv.2
  · exact tildeB2LinkIso_colorBlock 0
  · exact tildeB2LinkIso_colorBlock 1
  · exact tildeB2LinkIso_colorBlock 2
  · exact tildeB2LinkIso_colorBlock 3
  · exact tildeB2LinkIso_colorBlock 4

/-- Indexed vertex type for the $\tilde B_2$ link family `L = {W(2), K_{3,3}}`. -/
@[expose] def tildeB2LinkVertex (b : Bool) : Type :=
  if b then Configuration.SymplecticTwoPoint ⊕ Configuration.SymplecticTwoLine
  else Fin 3 ⊕ Fin 3

/-- The two-graph link family `{W(2), K_{3,3}}` (`true ↦ symplecticQuadrangleGraph`,
`false ↦ completeBipartiteGraph (Fin 3) (Fin 3)`). -/
@[expose] def tildeB2LinkFamily : ∀ b : Bool, SimpleGraph (tildeB2LinkVertex b)
  | true => symplecticQuadrangleGraph
  | false => completeBipartiteGraph (Fin 3) (Fin 3)

/-- **Main Theorem (§3)**: `tildeB2Complex` is a polygonal $L$-complex for the link family
`L = {W(2), K_{3,3}}`. -/
theorem isPolygonalLComplex_tildeB2Complex :
    IsPolygonalLComplex tildeB2Complex tildeB2LinkFamily := by
  refine ⟨⟨.black⟩, fun v ↦ ?_⟩
  cases v
  · exact ⟨true, tildeB2LinkIso_black⟩
  · exact ⟨true, tildeB2LinkIso_red⟩
  · exact ⟨false, tildeB2LinkIso_color .blue ⟨by decide, by decide⟩⟩
  · exact ⟨false, tildeB2LinkIso_color .green ⟨by decide, by decide⟩⟩
  · exact ⟨false, tildeB2LinkIso_color .violet ⟨by decide, by decide⟩⟩
  · exact ⟨false, tildeB2LinkIso_color .orange ⟨by decide, by decide⟩⟩
  · exact ⟨false, tildeB2LinkIso_color .teal ⟨by decide, by decide⟩⟩

end LinkIsomorphisms

section Figure1Consistency

/-- A Figure 1 link-vertex germ `(center, other, label)` drawn in §3 of `arXiv:2502.16308v1`. -/
structure TildeB2Germ where
  /-- Link center vertex containing the germ. -/
  center : TildeB2Vertex
  /-- Opposite endpoint color of the germ in Figure 1. -/
  other : TildeB2Vertex
  /-- Numeric label printed on the ball in Figure 1. -/
  label : ℕ
  deriving DecidableEq

/-- The Figure 1 germ associated to a dart `(e, forward?)` of `tildeB2Complex`. -/
@[expose] def tildeB2DartToGerm (d : Fin 45 × Bool) : TildeB2Germ :=
  let fwd : Fin 45 → TildeB2Vertex × ℕ :=
    ![ (.red, 2), (.blue, 4), (.black, 1), (.red, 4), (.blue, 5),
       (.red, 6), (.blue, 6), (.red, 30), (.black, 3), (.red, 28),
       (.red, 14), (.black, 13), (.red, 24), (.green, 4), (.black, 29),
       (.red, 26), (.green, 5), (.red, 8), (.green, 6), (.black, 27),
       (.red, 18), (.red, 16), (.black, 11), (.violet, 4), (.black, 25),
       (.violet, 5), (.red, 10), (.violet, 6), (.red, 12), (.black, 15),
       (.red, 22), (.black, 5), (.orange, 4), (.black, 23), (.orange, 5),
       (.orange, 6), (.black, 21), (.red, 20), (.black, 9), (.teal, 4),
       (.black, 19), (.teal, 5), (.teal, 6), (.black, 17), (.black, 7) ]
  let rev : Fin 45 → TildeB2Vertex × ℕ :=
    ![ (.black, 2), (.red, 1), (.blue, 1), (.black, 14), (.red, 3),
       (.black, 30), (.red, 5), (.black, 24), (.blue, 2), (.black, 4),
       (.black, 26), (.blue, 3), (.black, 12), (.red, 15), (.green, 1),
       (.black, 28), (.red, 27), (.black, 22), (.red, 25), (.green, 2),
       (.black, 18), (.black, 10), (.green, 3), (.red, 13), (.violet, 1),
       (.red, 29), (.black, 8), (.red, 11), (.black, 6), (.violet, 2),
       (.black, 16), (.violet, 3), (.red, 9), (.orange, 1), (.red, 7),
       (.red, 23), (.orange, 2), (.black, 20), (.orange, 3), (.red, 21),
       (.teal, 1), (.red, 17), (.red, 19), (.teal, 2), (.teal, 3) ]
  if d.2 then
    let g := fwd d.1
    ⟨(tildeB2EdgeEnds d.1).1, g.1, g.2⟩
  else
    let g := rev d.1
    ⟨(tildeB2EdgeEnds d.1).2, g.1, g.2⟩

/-- Figure 1 link segment associated to corner `(f, i)` of `tildeB2Complex`: center vertex
together with the unordered pair of endpoint germs. -/
@[expose] def tildeB2CornerToFig1Segment (c : tildeB2Complex.Corner) :
    TildeB2Vertex × Sym2 TildeB2Germ :=
  (tildeB2Complex.cornerVertex c,
    s(tildeB2DartToGerm (tildeB2Complex.outgoing c),
      tildeB2DartToGerm (tildeB2Complex.graph.rev (tildeB2Complex.incoming c))))

/-- Unordered Figure 1 segment `(center, s(g₁, g₂))` drawn for face `f : Fin 45` at corner
`i : Fin 3` in the TikZ diagram of Figure 1 (`main.tex`,
lines 542–1283). -/
@[expose] def tildeB2Fig1Segment (f : Fin 45) (i : Fin 3) : TildeB2Vertex × Sym2 TildeB2Germ :=
  let e₀ := tildeB2Triangles f 0
  let e₁ := tildeB2Triangles f 1
  let e₂ := tildeB2Triangles f 2
  match i with
  | 0 => (.black, s(tildeB2DartToGerm (e₀, true), tildeB2DartToGerm (e₂, false)))
  | 1 => (.red, s(tildeB2DartToGerm (e₁, true), tildeB2DartToGerm (e₀, false)))
  | 2 => (colorVertexOfBlock ⟨f.1 / 9, by omega⟩,
      s(tildeB2DartToGerm (e₂, true), tildeB2DartToGerm (e₁, false)))

private lemma tildeB2DartToGerm_inj_ff (e₁ e₂ : Fin 45) :
    tildeB2DartToGerm (e₁, false) = tildeB2DartToGerm (e₂, false) → e₁ = e₂ := by
  fin_cases e₁ <;> revert e₂ <;> decide

private lemma tildeB2DartToGerm_inj_ft (e₁ e₂ : Fin 45) :
    tildeB2DartToGerm (e₁, false) ≠ tildeB2DartToGerm (e₂, true) := by
  fin_cases e₁ <;> revert e₂ <;> decide

private lemma tildeB2DartToGerm_inj_tt (e₁ e₂ : Fin 45) :
    tildeB2DartToGerm (e₁, true) = tildeB2DartToGerm (e₂, true) → e₁ = e₂ := by
  fin_cases e₁ <;> revert e₂ <;> decide

private lemma tildeB2CornerPair_inj (f₁ f₂ : Fin 45) (i₁ i₂ : Fin 3) :
    s((tildeB2Triangles f₁ i₁, true), (tildeB2Triangles f₁ ((finRotate 3).symm i₁), false)) =
      s((tildeB2Triangles f₂ i₂, true), (tildeB2Triangles f₂ ((finRotate 3).symm i₂), false)) →
      f₁ = f₂ ∧ i₁ = i₂ := by
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases f₁ <;> revert f₂ <;> decide

private lemma tildeB2DartToGerm_ends (e : Fin 45) (b : Bool) :
    (tildeB2DartToGerm (e, b)).center = dartSrcBool (e, b) ∧
      (tildeB2DartToGerm (e, b)).other = dartSrcBool (e, !b) := by
  cases b <;> revert e <;> decide

/-- All $90$ darts `(e, b)` of `tildeB2Complex` map injectively to Figure 1 germs, and every
germ's center equals the dart's source vertex while its ball color equals the dart's target
vertex. -/
theorem tildeB2DartToGerm_injective_and_ends :
    Function.Injective tildeB2DartToGerm ∧
      ∀ d : Fin 45 × Bool,
        (tildeB2DartToGerm d).center = tildeB2Complex.graph.src d ∧
        (tildeB2DartToGerm d).other = tildeB2Complex.graph.tgt d := by
  refine ⟨?_, fun ⟨e, b⟩ ↦ tildeB2DartToGerm_ends e b⟩
  rintro ⟨e₁, _ | _⟩ ⟨e₂, _ | _⟩ h
  · exact congrArg (·, false) (tildeB2DartToGerm_inj_ff e₁ e₂ h)
  · exact absurd h (tildeB2DartToGerm_inj_ft e₁ e₂)
  · exact absurd h.symm (tildeB2DartToGerm_inj_ft e₂ e₁)
  · exact congrArg (·, true) (tildeB2DartToGerm_inj_tt e₁ e₂ h)

/-- Consistency of Figure 1 and Figure 2: all $90$ darts injectively match the $90$ Figure 1
germs, all $135$ corners of `tildeB2Complex` map injectively to Figure 1 segments and match
`tildeB2Fig1Segment` verbatim ($45$ at `black`, $45$ at `red`, and $9$ at each of the $5$ color
vertices). -/
theorem tildeB2_fig1_fig2_consistent :
    (∀ c₁ c₂ : tildeB2Complex.Corner,
      tildeB2CornerToFig1Segment c₁ = tildeB2CornerToFig1Segment c₂ → c₁ = c₂) ∧
    (∀ (f : Fin 45) (i : Fin 3),
      tildeB2CornerToFig1Segment ⟨⟨f.1, f.2⟩, i⟩ = tildeB2Fig1Segment f i) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨f₁, h₁⟩, i₁⟩ ⟨⟨f₂, h₂⟩, i₂⟩ h
    have hinj := tildeB2DartToGerm_injective_and_ends.1
    have hpair : s(tildeB2Complex.outgoing ⟨⟨f₁, h₁⟩, i₁⟩,
          tildeB2Complex.graph.rev (tildeB2Complex.incoming ⟨⟨f₁, h₁⟩, i₁⟩)) =
        s(tildeB2Complex.outgoing ⟨⟨f₂, h₂⟩, i₂⟩,
          tildeB2Complex.graph.rev (tildeB2Complex.incoming ⟨⟨f₂, h₂⟩, i₂⟩)) :=
      Sym2.map.injective hinj (congrArg Prod.snd h)
    let j₁ : Fin 3 := i₁
    let j₂ : Fin 3 := i₂
    rw [tildeB2Complex_outgoing_eq ⟨f₁, h₁⟩ j₁, tildeB2Complex_rev_incoming_eq ⟨f₁, h₁⟩ j₁,
      tildeB2Complex_outgoing_eq ⟨f₂, h₂⟩ j₂, tildeB2Complex_rev_incoming_eq ⟨f₂, h₂⟩ j₂]
      at hpair
    obtain ⟨hf, hi⟩ := tildeB2CornerPair_inj ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ j₁ j₂ hpair
    obtain rfl : f₁ = f₂ := congrArg Fin.val hf
    have hj : j₁ = j₂ := hi
    subst hj
    rfl
  · intro f i
    have hv : tildeB2Complex.cornerVertex ⟨⟨f.1, f.2⟩, i⟩ = (tildeB2Fig1Segment f i).1 := by
      rw [← TauCeti.PolygonalComplex.src_outgoing, tildeB2Complex_outgoing_eq f i]
      fin_cases i
      · exact (black_corner_side f 0).mpr rfl
      · exact (red_corner_side f 1).mpr rfl
      · have hcf := color_face_vert ⟨f.1 / 9, by omega⟩
          ⟨(f.1 % 9) / 3, by omega⟩ ⟨f.1 % 3, by omega⟩
        have heq : (⟨9 * (f.1 / 9) + 3 * ((f.1 % 9) / 3) + f.1 % 3, by omega⟩ : Fin 45) = f := by
          apply Fin.ext; dsimp only; omega
        rwa [heq] at hcf
    refine Prod.ext hv ?_
    change s(tildeB2DartToGerm (tildeB2Complex.outgoing ⟨⟨f.1, f.2⟩, i⟩),
        tildeB2DartToGerm (tildeB2Complex.graph.rev
          (tildeB2Complex.incoming ⟨⟨f.1, f.2⟩, i⟩))) =
      (tildeB2Fig1Segment f i).2
    rw [tildeB2Complex_outgoing_eq f i, tildeB2Complex_rev_incoming_eq f i]
    fin_cases i <;> rfl

end Figure1Consistency

end Papers.arxiv_2502_16308
