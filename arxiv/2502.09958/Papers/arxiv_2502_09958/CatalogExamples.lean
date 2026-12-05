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

public import Papers.arxiv_2502_09958.RotationChord
public import Papers.arxiv_2502_09958.StratifiedSets
public import Papers.arxiv_2502_09958.SurfaceClassification

/-!
# Section 9 Regular Cell Complexes and Non-Vacuity Witnesses

This module formalizes Section 9 of Alexandr Prishlyak, *"Algorithms and topological invariants
for dynamic systems. III. Algorithms for Recognition and Classification of 2-Dimensional
Surfaces"* (`arXiv:2502.09958v1`, `atids3.tex:426-450`), together with intended-domain
non-vacuity witnesses for the main surface, SLW-graph, and chord-diagram structures:

1. **Generic finite `simpleSerreGraph` `PolygonalComplex` and `SurfaceModel` verification**:
   - `simpleSerreGraph`, `simpleSerreGraphGeomEdgeEquiv`, `simplePolygonalComplex_eulerChar`,
     and `mkSimpleRCC`.
   - Decidable verification helpers for 1-skeleton connectivity
     (`simpleSerreGraph_connected_of_rank`), edge local planarity and closedness
     (`simpleEdgeCornerCount`, `simple_isPolygonalEdgeLocallyPlanar`, `simple_isClosed`),
     vertex-link connectivity (`checkAllVertexLinks`, `simple_isPolygonalVertexLocallyPlanar`),
     and exact boundary component counts (`simple_boundaryComponentCount_of_coloring`).
2. **All 9 Section 9 explicit regular cell complexes (`atids3.tex:431-450`)**, upgraded to full
   `TauCeti.SurfaceModel` instances with verified closedness / `boundaryComponentCount`,
   `eulerChar`, orientability, `genusWithBoundary`, and `surfaceTopologicalType`:
   - Closed surfaces: sphere `rccS2Model` (`⟨true, 0, 0⟩`), torus `rccT2Model` (`⟨true, 1, 0⟩`),
     real projective plane `rccRP2Model` (`⟨false, 1, 0⟩`), and Klein bottle `rccKlModel`
     (`⟨false, 2, 0⟩`).
   - Surfaces with boundary: cylinder `rccCylinderModel` (`⟨true, 0, 2⟩`), literal Section 9b
     text complex `rccSec9bTextModel` (`⟨true, 0, 2⟩`, counterexample noted in `README.md`),
     repaired Möbius strip `rccMobiusRepairedModel` (`⟨false, 1, 1⟩`), sphere with three holes
     `rccF03Model` (`⟨true, 0, 3⟩`), and torus with one hole `rccF11Model` (`⟨true, 1, 1⟩`),
     together with topological-type separation and agreement theorems.
3. **Intended-domain non-vacuity witnesses**:
   - `sphere_nonvacuity`, `disc_nonvacuity`, `torus_nonvacuity`, `projectivePlane_nonvacuity`,
     `kleinBottle_nonvacuity` on `TauCeti.SurfaceModel`, `slwGraph_nonvacuity` on
     `slwSphereTwoEdges`, and `chordDiagramGraph_nonvacuity` on `k4ChordDiagramGraph` and
     `singleChordDiagramGraph`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2502_09958

open TauCeti TauCeti.PolygonalComplex

/-! ### 1. Generic Finite Simple-Graph Polygonal Complex & `SurfaceModel` Helpers -/

section SimpleRCC

/-- Construct a `SerreGraph` on `Fin nV` from a table `edges : Fin nE → Fin nV × Fin nV` of
undirected edges `(u, v)`, where `(i, true)` runs `u → v` and `(i, false)` runs `v → u`. -/
def simpleSerreGraph {nV nE : ℕ} (edges : Fin nE → Fin nV × Fin nV) : SerreGraph.{0, 0} where
  V := Fin nV
  E := Fin nE × Bool
  src d := cond d.2 (edges d.1).1 (edges d.1).2
  rev d := (d.1, !d.2)
  rev_rev d := by simp
  rev_ne d := by simp [Prod.ext_iff]

/-- Canonical bijection between undirected edges of `simpleSerreGraph edges` and `Fin nE`. -/
def simpleSerreGraphGeomEdgeEquiv {nV nE : ℕ} (edges : Fin nE → Fin nV × Fin nV) :
    (simpleSerreGraph edges).GeomEdge ≃ Fin nE where
  toFun := SerreGraph.GeomEdge.lift (simpleSerreGraph edges) Prod.fst (fun _ ↦ rfl)
  invFun i := (simpleSerreGraph edges).toGeomEdge (i, true)
  left_inv x := by
    obtain ⟨⟨i, _ | _⟩, rfl⟩ := (simpleSerreGraph edges).toGeomEdge_surjective x
    · exact (congrArg (fun k ↦ (simpleSerreGraph edges).toGeomEdge (k, true))
        (SerreGraph.GeomEdge.lift_toGeomEdge (simpleSerreGraph edges) Prod.fst
          (fun _ ↦ rfl) (i, false))).trans
        (((simpleSerreGraph edges).toGeomEdge_eq_toGeomEdge_iff).2 (Or.inr rfl))
    · exact congrArg (fun k ↦ (simpleSerreGraph edges).toGeomEdge (k, true))
        (SerreGraph.GeomEdge.lift_toGeomEdge (simpleSerreGraph edges) Prod.fst
          (fun _ ↦ rfl) (i, true))
  right_inv i :=
    SerreGraph.GeomEdge.lift_toGeomEdge (simpleSerreGraph edges) Prod.fst (fun _ ↦ rfl) (i, true)

/-- Euler characteristic of any `PolygonalComplex` built over `simpleSerreGraph edges` with
`Face = Fin nF` is `nV - nE + nF`. -/
theorem simplePolygonalComplex_eulerChar {nV nE nF : ℕ}
    (edges : Fin nE → Fin nV × Fin nV)
    (C : PolygonalComplex.{0, 0, 0})
    (hgraph : C.graph = simpleSerreGraph edges)
    (hface : C.Face = Fin nF) :
    C.eulerChar = (nV : ℤ) - (nE : ℤ) + (nF : ℤ) := by
  rw [C.eulerChar_def, hgraph, hface]
  have hV : Nat.card (simpleSerreGraph edges).V = nV := by
    change Nat.card (Fin nV) = nV
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_fin nV
  have hE : Nat.card (simpleSerreGraph edges).GeomEdge = nE := by
    rw [Nat.card_congr (simpleSerreGraphGeomEdgeEquiv edges), Nat.card_eq_fintype_card]
    exact Fintype.card_fin nE
  have hF : Nat.card (Fin nF) = nF := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_fin nF
  rw [hV, hE, hF]

/-- Constructor abbreviation for a finite `PolygonalComplex` over `simpleSerreGraph edges` with
`Face = Fin nF`. -/
abbrev mkSimpleRCC {nV nE nF : ℕ}
    (edges : Fin nE → Fin nV × Fin nV)
    (sides : Fin nF → ℕ) (sides_pos : ∀ f, 0 < sides f)
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E)
    (tgt_side : ∀ (f : Fin nF) (i : Fin (sides f)),
      (simpleSerreGraph edges).tgt (side f i) =
        (simpleSerreGraph edges).src (side f (finRotate (sides f) i))) :
    PolygonalComplex.{0, 0, 0} where
  graph := simpleSerreGraph edges
  Face := Fin nF
  sides := sides
  sides_pos := sides_pos
  side := side
  tgt_side := tgt_side

/-- Connectedness of `simpleSerreGraph edges` from a vertex rank decreasing along an incident
edge at every vertex `v ≠ 0`. -/
theorem simpleSerreGraph_connected_of_rank {nV nE : ℕ} (hnV : 0 < nV)
    (edges : Fin nE → Fin nV × Fin nV) (rank : Fin nV → ℕ)
    (hstep : ∀ v : Fin nV, v = ⟨0, hnV⟩ ∨
      ∃ i : Fin nE,
        ((edges i).1 = v ∧ rank (edges i).2 < rank v) ∨
        ((edges i).2 = v ∧ rank (edges i).1 < rank v)) :
    (simpleSerreGraph edges).Connected := by
  let Γ := simpleSerreGraph edges
  rw [SerreGraph.connected_iff]
  refine ⟨⟨⟨0, hnV⟩⟩, SerreGraph.preconnected_of_forall_nonempty_path Γ ⟨0, hnV⟩ fun v ↦ ?_⟩
  suffices h : ∀ n (w : Fin nV), rank w = n → Nonempty (Γ.Path ⟨0, hnV⟩ w) from
    h (rank v) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw
    rcases hstep w with rfl | ⟨i, ⟨h1, hlt⟩ | ⟨h2, hlt⟩⟩
    · exact ⟨Quiver.Path.nil⟩
    · obtain ⟨p⟩ := ih (rank (edges i).2) (hw ▸ hlt) (edges i).2 rfl
      let d : Γ.E := (i, false)
      have hsrc : Γ.src d = (edges i).2 := rfl
      have htgt : Γ.tgt d = w := (Γ.tgt_def d).trans h1
      exact ⟨p.cons ⟨d, hsrc, htgt⟩⟩
    · obtain ⟨p⟩ := ih (rank (edges i).1) (hw ▸ hlt) (edges i).1 rfl
      let d : Γ.E := (i, true)
      have hsrc : Γ.src d = (edges i).1 := rfl
      have htgt : Γ.tgt d = w := (Γ.tgt_def d).trans h2
      exact ⟨p.cons ⟨d, hsrc, htgt⟩⟩

/-- Computable number of face corners incident to geometric edge `i` in a finite complex over
`simpleSerreGraph edges`. -/
def simpleEdgeCornerCount {nV nE nF : ℕ} {edges : Fin nE → Fin nV × Fin nV}
    {sides : Fin nF → ℕ}
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E)
    (i : Fin nE) : ℕ :=
  ((List.finRange nF).map fun f ↦
    ((List.finRange (sides f)).filter fun k ↦ (side f k).1 == i).length).sum

private theorem card_sigma_filter_eq_simpleEdgeCornerCount {nV nE nF : ℕ}
    {edges : Fin nE → Fin nV × Fin nV} {sides : Fin nF → ℕ}
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E)
    (i : Fin nE) :
    (Finset.univ.filter fun c : Sigma fun f : Fin nF ↦ Fin (sides f) ↦
      (side c.1 c.2).1 = i).card = simpleEdgeCornerCount side i := by
  have h1 : (Finset.univ.filter fun c : Sigma fun f : Fin nF ↦ Fin (sides f) ↦
      (side c.1 c.2).1 = i) =
      Finset.univ.sigma fun f : Fin nF ↦
        Finset.univ.filter fun k : Fin (sides f) ↦ (side f k).1 = i := by
    ext ⟨f, k⟩; simp
  rw [h1, Finset.card_sigma, simpleEdgeCornerCount]
  have hsum : ∀ (l : List (Fin nF)), l.Nodup →
      ∑ f ∈ l.toFinset, (Finset.univ.filter fun k : Fin (sides f) ↦ (side f k).1 = i).card =
      (l.map fun f ↦ ((List.finRange (sides f)).filter fun k ↦ (side f k).1 == i).length).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), List.map_cons, List.sum_cons,
        ih hl.2]
      congr 1
  have huniv : (List.finRange nF).toFinset = (Finset.univ : Finset (Fin nF)) := by
    ext f; simp
  rw [← huniv]
  exact hsum (List.finRange nF) (List.nodup_finRange nF)

/-- On `mkSimpleRCC`, the total side multiplicity `sideCount (rev e) + sideCount e` equals the
computable corner count `simpleEdgeCornerCount side e.1`. -/
theorem simple_sideCount_rev_add_sideCount {nV nE nF : ℕ}
    (edges : Fin nE → Fin nV × Fin nV)
    (sides : Fin nF → ℕ) (sides_pos : ∀ f, 0 < sides f)
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E)
    (tgt_side : ∀ (f : Fin nF) (i : Fin (sides f)),
      (simpleSerreGraph edges).tgt (side f i) =
        (simpleSerreGraph edges).src (side f (finRotate (sides f) i)))
    (e : (simpleSerreGraph edges).E) :
    (mkSimpleRCC edges sides sides_pos side tgt_side).sideCount
        ((mkSimpleRCC edges sides sides_pos side tgt_side).graph.rev e) +
      (mkSimpleRCC edges sides sides_pos side tgt_side).sideCount e =
      simpleEdgeCornerCount side e.1 := by
  classical
  let C := mkSimpleRCC edges sides sides_pos side tgt_side
  change C.sideCount (C.graph.rev e) + C.sideCount e = simpleEdgeCornerCount side e.1
  rw [C.sideCount_def, C.sideCount_def]
  rcases e with ⟨i, b⟩
  let _ : Fintype C.Corner := inferInstanceAs (Fintype (Sigma fun f : Fin nF ↦ Fin (sides f)))
  have h1 : Nat.card { c : C.Corner // C.outgoing c = C.graph.rev (i, b) } =
      (Finset.univ.filter fun c : Sigma fun f : Fin nF ↦ Fin (sides f) ↦
        (side c.1 c.2 : Fin nE × Bool) = (i, !b)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [C.outgoing_def]; rfl
  have h2 : Nat.card { c : C.Corner // C.outgoing c = (i, b) } =
      (Finset.univ.filter fun c : Sigma fun f : Fin nF ↦ Fin (sides f) ↦
        (side c.1 c.2 : Fin nE × Bool) = (i, b)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [C.outgoing_def]
  rw [h1, h2, ← Finset.card_union_of_disjoint, ← card_sigma_filter_eq_simpleEdgeCornerCount]
  · congr 1; ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact congrArg Prod.fst h
    · intro h
      cases hb' : (side c.1 c.2).2 <;> cases b
      · exact Or.inr (Prod.ext h hb')
      · exact Or.inl (Prod.ext h hb')
      · exact Or.inl (Prod.ext h hb')
      · exact Or.inr (Prod.ext h hb')
  · rw [Finset.disjoint_left]
    intro c hc1 hc2
    have he1 := (Finset.mem_filter.mp hc1).2
    have he2 := (Finset.mem_filter.mp hc2).2
    have : (i, !b) = (i, b) := he1.symm.trans he2
    cases b <;> simp at this

/-- Decidable reduction of `IsPolygonalEdgeLocallyPlanar` to `simpleEdgeCornerCount ∈ {1, 2}`. -/
theorem simple_isPolygonalEdgeLocallyPlanar {nV nE nF : ℕ}
    (edges : Fin nE → Fin nV × Fin nV)
    (sides : Fin nF → ℕ) (sides_pos : ∀ f, 0 < sides f)
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E)
    (tgt_side : ∀ (f : Fin nF) (i : Fin (sides f)),
      (simpleSerreGraph edges).tgt (side f i) =
        (simpleSerreGraph edges).src (side f (finRotate (sides f) i)))
    (h : ∀ i : Fin nE, simpleEdgeCornerCount side i = 1 ∨ simpleEdgeCornerCount side i = 2) :
    IsPolygonalEdgeLocallyPlanar (mkSimpleRCC edges sides sides_pos side tgt_side) := fun e ↦ by
  rw [simple_sideCount_rev_add_sideCount]
  exact h e.1

/-- Decidable reduction of `SurfaceModel.IsClosed` to `simpleEdgeCornerCount = 2`. -/
theorem simple_isClosed {nV nE nF : ℕ}
    (edges : Fin nE → Fin nV × Fin nV)
    (sides : Fin nF → ℕ) (sides_pos : ∀ f, 0 < sides f)
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E)
    (tgt_side : ∀ (f : Fin nF) (i : Fin (sides f)),
      (simpleSerreGraph edges).tgt (side f i) =
        (simpleSerreGraph edges).src (side f (finRotate (sides f) i)))
    (hconn : (mkSimpleRCC edges sides sides_pos side tgt_side).graph.Connected)
    (hedge : IsPolygonalEdgeLocallyPlanar (mkSimpleRCC edges sides sides_pos side tgt_side))
    (hvert : IsPolygonalVertexLocallyPlanar (mkSimpleRCC edges sides sides_pos side tgt_side))
    (h : ∀ i : Fin nE, simpleEdgeCornerCount side i = 2) :
    (surfaceModelOfLocallyPlanar (mkSimpleRCC edges sides sides_pos side tgt_side)
      hconn hedge hvert).IsClosed := by
  rw [SurfaceModel.isClosed_iff_forall_sideCount_rev_add_sideCount_eq_two]
  intro e
  exact (simple_sideCount_rev_add_sideCount edges sides sides_pos side tgt_side e).trans (h e.1)

/-- All outgoing darts `(i, b)` of `simpleSerreGraph edges` with source vertex `v`. -/
def simpleOutDarts {nV nE : ℕ} (edges : Fin nE → Fin nV × Fin nV) (v : Fin nV) :
    List (Fin nE × Bool) :=
  ((List.finRange nE).flatMap fun i ↦ [(i, true), (i, false)]).filter
    fun d ↦ cond d.2 (edges d.1).1 (edges d.1).2 == v

/-- All corner dart-pairs `(outgoing c, rev (incoming c))` incident to vertex `v`. -/
def simpleVertexCorners {nV nE nF : ℕ} (edges : Fin nE → Fin nV × Fin nV)
    (sides : Fin nF → ℕ)
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E)
    (v : Fin nV) : List ((Fin nE × Bool) × (Fin nE × Bool)) :=
  (List.finRange nF).flatMap fun f ↦
    (List.finRange (sides f)).filterMap fun k ↦
      let out : Fin nE × Bool := side f k
      if cond out.2 (edges out.1).1 (edges out.1).2 == v then
        let inc : Fin nE × Bool := side f ((finRotate (sides f)).symm k)
        some (out, (inc.1, !inc.2))
      else none

/-- Breadth-first reachability closure in a finite vertex link given its outgoing darts and
corner adjacency pairs. -/
def simpleLinkBFS {nE : ℕ} (outDarts : List (Fin nE × Bool))
    (corners : List ((Fin nE × Bool) × (Fin nE × Bool))) :
    ℕ → List (Fin nE × Bool) → List (Fin nE × Bool)
  | 0, vis => vis
  | k + 1, vis =>
    let next := outDarts.filter fun d ↦
      vis.contains d || corners.any fun p ↦
        (vis.contains p.1 && p.2 == d) || (vis.contains p.2 && p.1 == d)
    simpleLinkBFS outDarts corners k next

/-- Computable certificate checking that every vertex link of `mkSimpleRCC` is nonempty and
connected. -/
def checkAllVertexLinks {nV nE nF : ℕ} (edges : Fin nE → Fin nV × Fin nV)
    (sides : Fin nF → ℕ)
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E) : Bool :=
  (List.finRange nV).all fun v ↦
    match simpleOutDarts edges v with
    | [] => false
    | d₀ :: rest =>
      let corners := simpleVertexCorners edges sides side v
      let reached := simpleLinkBFS (d₀ :: rest) corners rest.length [d₀]
      (d₀ :: rest).all fun d ↦ reached.contains d

private theorem mem_simpleOutDarts_iff {nV nE : ℕ} (edges : Fin nE → Fin nV × Fin nV)
    (v : Fin nV) (d : Fin nE × Bool) :
    d ∈ simpleOutDarts edges v ↔ (simpleSerreGraph edges).src d = v := by
  simp only [simpleOutDarts, simpleSerreGraph, List.mem_filter, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq,
    and_iff_right_iff_imp]
  intro _
  rcases d with ⟨i, _ | _⟩
  · exact ⟨i, Or.inr rfl⟩
  · exact ⟨i, Or.inl rfl⟩

private theorem mem_simpleVertexCorners_path {nV nE nF : ℕ}
    (edges : Fin nE → Fin nV × Fin nV)
    (sides : Fin nF → ℕ) (sides_pos : ∀ f, 0 < sides f)
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E)
    (tgt_side : ∀ (f : Fin nF) (i : Fin (sides f)),
      (simpleSerreGraph edges).tgt (side f i) =
        (simpleSerreGraph edges).src (side f (finRotate (sides f) i)))
    (v : Fin nV) {p₁ p₂ : Fin nE × Bool}
    (hp : (p₁, p₂) ∈ simpleVertexCorners edges sides side v) :
    let C := mkSimpleRCC edges sides sides_pos side tgt_side
    ∀ (x y : (C.vertexLink v).V),
      (x.1 = p₁ ∧ y.1 = p₂) ∨ (x.1 = p₂ ∧ y.1 = p₁) →
      Nonempty ((C.vertexLink v).Path x y) := by
  intro C x y hxy
  simp only [simpleVertexCorners, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_filterMap] at hp
  obtain ⟨f, k, hopt⟩ := hp
  split at hopt
  · rename_i hsrc_eq
    have hsrc : cond (side f k).2 (edges (side f k).1).1 (edges (side f k).1).2 = v :=
      beq_iff_eq.mp hsrc_eq
    have hpair := Option.some.inj hopt
    have hp1 : side f k = p₁ := congrArg Prod.fst hpair
    have hp2 : ((side f ((finRotate (sides f)).symm k)).1,
        !(side f ((finRotate (sides f)).symm k)).2) = p₂ := congrArg Prod.snd hpair
    have hcv : C.cornerVertex ⟨f, k⟩ = v := by
      rw [← C.src_outgoing ⟨f, k⟩, C.outgoing_def]
      exact hsrc
    let c : { c : C.Corner // C.cornerVertex c = v } := ⟨⟨f, k⟩, hcv⟩
    have hout : C.outgoing c.1 = p₁ := by rw [C.outgoing_def]; exact hp1
    have hinc : C.graph.rev (C.incoming c.1) = p₂ := by rw [C.incoming_def]; exact hp2
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact C.nonempty_vertexLink_path c (hx.trans hout.symm) (hy.trans hinc.symm)
    · have hd_src : (C.vertexLink v).src (c, false) = x :=
        Subtype.ext ((C.vertexLink_src_false c).trans (hinc.trans hx.symm))
      have hd_tgt : (C.vertexLink v).tgt (c, false) = y :=
        (C.vertexLink_tgt (v := v) (c, false)).trans
          (Subtype.ext ((C.vertexLink_src_true c).trans (hout.trans hy.symm)))
      exact ⟨Quiver.Path.nil.cons ⟨(c, false), hd_src, hd_tgt⟩⟩
  · cases hopt

/-- Decidable reduction of `IsPolygonalVertexLocallyPlanar` to `checkAllVertexLinks = true`. -/
theorem simple_isPolygonalVertexLocallyPlanar {nV nE nF : ℕ}
    (edges : Fin nE → Fin nV × Fin nV)
    (sides : Fin nF → ℕ) (sides_pos : ∀ f, 0 < sides f)
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E)
    (tgt_side : ∀ (f : Fin nF) (i : Fin (sides f)),
      (simpleSerreGraph edges).tgt (side f i) =
        (simpleSerreGraph edges).src (side f (finRotate (sides f) i)))
    (h : checkAllVertexLinks edges sides side = true) :
    IsPolygonalVertexLocallyPlanar (mkSimpleRCC edges sides sides_pos side tgt_side) := by
  let C := mkSimpleRCC edges sides sides_pos side tgt_side
  intro v
  have hv_all := List.all_eq_true.mp h v (List.mem_finRange v)
  dsimp only at hv_all
  cases hout : simpleOutDarts edges v with
  | nil => rw [hout] at hv_all; cases hv_all
  | cons d₀ rest =>
    rw [hout] at hv_all
    have hd₀ : (simpleSerreGraph edges).src d₀ = v :=
      (mem_simpleOutDarts_iff edges v d₀).mp (hout ▸ List.mem_cons_self)
    let a₀ : (C.vertexLink v).V := ⟨d₀, hd₀⟩
    have hbfs : ∀ k (vis : List (Fin nE × Bool)),
        (∀ d ∈ vis, ∃ hd : (simpleSerreGraph edges).src d = v,
          Nonempty ((C.vertexLink v).Path a₀ ⟨d, hd⟩)) →
        ∀ d ∈ simpleLinkBFS (d₀ :: rest) (simpleVertexCorners edges sides side v) k vis,
          ∃ hd : (simpleSerreGraph edges).src d = v,
            Nonempty ((C.vertexLink v).Path a₀ ⟨d, hd⟩) := by
      intro k
      induction k with
      | zero => intro vis hvis; exact hvis
      | succ k ih =>
        intro vis hvis
        apply ih
        intro d hd_mem
        rw [List.mem_filter] at hd_mem
        obtain ⟨hd_out, hd_cond⟩ := hd_mem
        have hd_src : (simpleSerreGraph edges).src d = v :=
          (mem_simpleOutDarts_iff edges v d).mp (hout ▸ hd_out)
        rw [Bool.or_eq_true] at hd_cond
        rcases hd_cond with hvis_d | hcorn
        · exact hvis d (List.mem_of_elem_eq_true hvis_d)
        · rw [List.any_eq_true] at hcorn
          obtain ⟨⟨p₁, p₂⟩, hp_mem, hp_cond⟩ := hcorn
          rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hp_cond
          rcases hp_cond with ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩
          · obtain ⟨hu_src, ⟨pu⟩⟩ := hvis p₁ (List.mem_of_elem_eq_true hp1)
            obtain ⟨pstep⟩ := mem_simpleVertexCorners_path edges sides sides_pos side tgt_side
              v hp_mem ⟨p₁, hu_src⟩ ⟨d, hd_src⟩ (Or.inl ⟨rfl, (beq_iff_eq.mp hp2).symm⟩)
            exact ⟨hd_src, ⟨pu.comp pstep⟩⟩
          · obtain ⟨hu_src, ⟨pu⟩⟩ := hvis p₂ (List.mem_of_elem_eq_true hp2)
            obtain ⟨pstep⟩ := mem_simpleVertexCorners_path edges sides sides_pos side tgt_side
              v hp_mem ⟨p₂, hu_src⟩ ⟨d, hd_src⟩ (Or.inr ⟨rfl, (beq_iff_eq.mp hp1).symm⟩)
            exact ⟨hd_src, ⟨pu.comp pstep⟩⟩
    rw [SerreGraph.connected_iff]
    refine ⟨⟨a₀⟩, SerreGraph.preconnected_of_forall_nonempty_path (C.vertexLink v) a₀ fun x ↦ ?_⟩
    let dx : Fin nE × Bool := x.1
    have hx_out : dx ∈ d₀ :: rest := hout ▸ (mem_simpleOutDarts_iff edges v dx).mpr x.2
    have hx_reach : dx ∈ simpleLinkBFS (d₀ :: rest) (simpleVertexCorners edges sides side v)
        rest.length [d₀] :=
      List.mem_of_elem_eq_true (List.all_eq_true.mp hv_all dx hx_out)
    have hbase : ∀ d ∈ ([d₀] : List (Fin nE × Bool)),
        ∃ hd : (simpleSerreGraph edges).src d = v, Nonempty ((C.vertexLink v).Path a₀ ⟨d, hd⟩) := by
      intro d hd
      rw [List.mem_singleton] at hd
      subst hd
      exact ⟨hd₀, ⟨Quiver.Path.nil⟩⟩
    obtain ⟨_, hpath⟩ := hbfs rest.length [d₀] hbase dx hx_reach
    exact hpath

/-- Exact `boundaryComponentCount = b` for a `SurfaceModel` built on `mkSimpleRCC`, verified from
a component coloring `col`, boundary base vertices `base`, and a rank function `rank` decreasing
along boundary edges toward `base (col v)`. -/
theorem simple_boundaryComponentCount_of_coloring {nV nE nF b : ℕ}
    (edges : Fin nE → Fin nV × Fin nV)
    (sides : Fin nF → ℕ) (sides_pos : ∀ f, 0 < sides f)
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E)
    (tgt_side : ∀ (f : Fin nF) (i : Fin (sides f)),
      (simpleSerreGraph edges).tgt (side f i) =
        (simpleSerreGraph edges).src (side f (finRotate (sides f) i)))
    (hconn : (mkSimpleRCC edges sides sides_pos side tgt_side).graph.Connected)
    (hedge : IsPolygonalEdgeLocallyPlanar (mkSimpleRCC edges sides sides_pos side tgt_side))
    (hvert : IsPolygonalVertexLocallyPlanar (mkSimpleRCC edges sides sides_pos side tgt_side))
    (col : Fin nV → Fin b) (base : Fin b → Fin nV) (rank : Fin nV → ℕ)
    (hcol_edge : ∀ i : Fin nE, simpleEdgeCornerCount side i = 1 →
      col (edges i).1 = col (edges i).2)
    (hbase_col : ∀ k : Fin b, col (base k) = k)
    (hbase_bdry : ∀ k : Fin b, ∃ i : Fin nE, simpleEdgeCornerCount side i = 1 ∧
      ((edges i).1 = base k ∨ (edges i).2 = base k))
    (hreach : ∀ v : Fin nV,
      (∃ i : Fin nE, simpleEdgeCornerCount side i = 1 ∧
        ((edges i).1 = v ∨ (edges i).2 = v)) →
      v = base (col v) ∨
        ∃ i : Fin nE, simpleEdgeCornerCount side i = 1 ∧
          (((edges i).1 = v ∧ rank (edges i).2 < rank v) ∨
           ((edges i).2 = v ∧ rank (edges i).1 < rank v))) :
    boundaryComponentCount
      (surfaceModelOfLocallyPlanar (mkSimpleRCC edges sides sides_pos side tgt_side)
        hconn hedge hvert) = b := by
  let C := mkSimpleRCC edges sides sides_pos side tgt_side
  let S := surfaceModelOfLocallyPlanar C hconn hedge hvert
  change boundaryComponentCount S = b
  have hmem_bdry : ∀ e : S.graph.E,
      e ∈ S.boundaryDarts ↔ simpleEdgeCornerCount side e.1 = 1 := fun e ↦ by
    rw [S.mem_boundaryDarts_iff]
    exact Iff.of_eq (congrArg (· = 1)
      (simple_sideCount_rev_add_sideCount edges sides sides_pos side tgt_side e))
  have hbdry_vert : ∀ v : Fin nV,
      (S.boundaryGerms v).Nonempty ↔
        ∃ i : Fin nE, simpleEdgeCornerCount side i = 1 ∧ ((edges i).1 = v ∨ (edges i).2 = v) := by
    intro v
    constructor
    · rintro ⟨e, hmem⟩
      obtain ⟨hbd, hsrc⟩ := S.mem_boundaryGerms_iff.mp hmem
      have hi : simpleEdgeCornerCount side e.1 = 1 := (hmem_bdry e).mp hbd
      rcases e with ⟨i, dir⟩
      refine ⟨i, hi, ?_⟩
      cases dir
      · exact Or.inr hsrc
      · exact Or.inl hsrc
    · rintro ⟨i, hi, h1 | h2⟩
      · exact ⟨(i, true), S.mem_boundaryGerms_iff.mpr ⟨(hmem_bdry (i, true)).mpr hi, h1⟩⟩
      · exact ⟨(i, false), S.mem_boundaryGerms_iff.mpr ⟨(hmem_bdry (i, false)).mpr hi, h2⟩⟩
  have hstep_col : ∀ {u v : (boundarySerreGraph S).V},
      ((boundarySerreGraph S).toQuiver.Hom u v) → col u.1 = col v.1 := by
    intro u v d
    rcases d with ⟨⟨e, hbd⟩, hsrc, htgt⟩
    have hi : simpleEdgeCornerCount side e.1 = 1 := (hmem_bdry e).mp hbd
    have hu : S.graph.src e = u.1 := congrArg Subtype.val hsrc
    have hv : S.graph.src (S.graph.rev e) = v.1 :=
      (congrArg Subtype.val ((boundarySerreGraph S).tgt_def ⟨e, hbd⟩)).symm.trans
        (congrArg Subtype.val htgt)
    rcases e with ⟨i, dir⟩
    cases dir
    · rw [← hu, ← hv]; exact (hcol_edge i hi).symm
    · rw [← hu, ← hv]; exact hcol_edge i hi
  have hpath_col : ∀ {u v : (boundarySerreGraph S).V},
      @Quiver.Path (Quiver.Symmetrify (boundarySerreGraph S).V) _ u v → col u.1 = col v.1 := by
    intro u v p
    induction p with
    | nil => rfl
    | cons _ e ih =>
      rcases e with d | d
      · exact ih.trans (hstep_col d)
      · exact ih.trans (hstep_col d).symm
  let eqv : Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V ≃ Fin b :=
    { toFun := Quotient.lift (fun v : (boundarySerreGraph S).V ↦ col v.1)
        (fun _ _ ⟨p⟩ ↦ hpath_col p)
      invFun := fun k ↦ Quiver.WeaklyConnectedComponent.mk
        ⟨base k, (hbdry_vert (base k)).mpr (hbase_bdry k)⟩
      left_inv := fun x ↦ Quotient.inductionOn x fun v ↦ by
        suffices h : ∀ n (w : (boundarySerreGraph S).V), rank w.1 = n →
            Quiver.WeaklyConnectedComponent.mk
              ⟨base (col w.1), (hbdry_vert (base (col w.1))).mpr (hbase_bdry (col w.1))⟩ =
              Quiver.WeaklyConnectedComponent.mk w from h (rank v.1) v rfl
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro w hw
          rcases hreach w.1 ((hbdry_vert w.1).mp w.2) with hbase_eq | ⟨i, hi, ⟨h1, hlt⟩ | ⟨h2, hlt⟩⟩
          · congr 1; exact Subtype.ext hbase_eq.symm
          · let u : (boundarySerreGraph S).V :=
              ⟨(edges i).2, (hbdry_vert (edges i).2).mpr ⟨i, hi, Or.inr rfl⟩⟩
            have hcu : col u.1 = col w.1 := by
              change col (edges i).2 = col w.1
              rw [← h1]; exact (hcol_edge i hi).symm
            have hih := ih (rank u.1) (hw ▸ hlt) u rfl
            have hbase_same :
                (⟨base (col w.1), (hbdry_vert (base (col w.1))).mpr (hbase_bdry (col w.1))⟩ :
                  (boundarySerreGraph S).V) =
                ⟨base (col u.1), (hbdry_vert (base (col u.1))).mpr (hbase_bdry (col u.1))⟩ :=
              Subtype.ext (congrArg base hcu.symm)
            rw [hbase_same, hih]
            refine (Quiver.WeaklyConnectedComponent.eq u w).mpr ?_
            let d : S.graph.E := (i, false)
            have hd_bd : d ∈ S.boundaryDarts := (hmem_bdry d).mpr hi
            have hd_src : (boundarySerreGraph S).src ⟨d, hd_bd⟩ = u := Subtype.ext rfl
            have hd_tgt : (boundarySerreGraph S).tgt ⟨d, hd_bd⟩ = w :=
              ((boundarySerreGraph S).tgt_def ⟨d, hd_bd⟩).trans (Subtype.ext h1)
            exact ⟨Quiver.Path.nil.cons (Sum.inl ⟨⟨d, hd_bd⟩, hd_src, hd_tgt⟩)⟩
          · let u : (boundarySerreGraph S).V :=
              ⟨(edges i).1, (hbdry_vert (edges i).1).mpr ⟨i, hi, Or.inl rfl⟩⟩
            have hcu : col u.1 = col w.1 := by
              change col (edges i).1 = col w.1
              rw [← h2]; exact hcol_edge i hi
            have hih := ih (rank u.1) (hw ▸ hlt) u rfl
            have hbase_same :
                (⟨base (col w.1), (hbdry_vert (base (col w.1))).mpr (hbase_bdry (col w.1))⟩ :
                  (boundarySerreGraph S).V) =
                ⟨base (col u.1), (hbdry_vert (base (col u.1))).mpr (hbase_bdry (col u.1))⟩ :=
              Subtype.ext (congrArg base hcu.symm)
            rw [hbase_same, hih]
            refine (Quiver.WeaklyConnectedComponent.eq u w).mpr ?_
            let d : S.graph.E := (i, true)
            have hd_bd : d ∈ S.boundaryDarts := (hmem_bdry d).mpr hi
            have hd_src : (boundarySerreGraph S).src ⟨d, hd_bd⟩ = u := Subtype.ext rfl
            have hd_tgt : (boundarySerreGraph S).tgt ⟨d, hd_bd⟩ = w :=
              ((boundarySerreGraph S).tgt_def ⟨d, hd_bd⟩).trans (Subtype.ext h2)
            exact ⟨Quiver.Path.nil.cons (Sum.inl ⟨⟨d, hd_bd⟩, hd_src, hd_tgt⟩)⟩
      right_inv := fun k ↦ hbase_col k }
  change Nat.card (Quiver.WeaklyConnectedComponent (boundarySerreGraph S).V) = b
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem surfaceTopologicalType_of_isOrientable {S : SurfaceModel} {g b : ℕ}
    (ho : S.IsOrientable) (hg : genusWithBoundary S = g) (hb : boundaryComponentCount S = b) :
    surfaceTopologicalType S = ⟨true, g, b⟩ := by
  change SurfaceTopologicalType.mk (@decide S.IsOrientable (Classical.propDecidable _))
      (genusWithBoundary S) (boundaryComponentCount S) = ⟨true, g, b⟩
  rw [@decide_eq_true S.IsOrientable (Classical.propDecidable _) ho, hg, hb]

private theorem surfaceTopologicalType_of_not_isOrientable {S : SurfaceModel} {g b : ℕ}
    (hno : ¬ S.IsOrientable) (hg : genusWithBoundary S = g)
    (hb : boundaryComponentCount S = b) :
    surfaceTopologicalType S = ⟨false, g, b⟩ := by
  change SurfaceTopologicalType.mk (@decide S.IsOrientable (Classical.propDecidable _))
      (genusWithBoundary S) (boundaryComponentCount S) = ⟨false, g, b⟩
  rw [@decide_eq_false S.IsOrientable (Classical.propDecidable _) hno, hg, hb]

end SimpleRCC

/-! ### 2. Explicit Regular Cell Complexes (`atids3.tex:431-450`) -/

section ExplicitRCCs

/-- Helper proving `IsOrientable` for a finite `PolygonalComplex` over `simpleSerreGraph` with
`Face = Fin nF` from a witness `σ : Fin nF → Bool` verified by `decide`. -/
private theorem simple_isOrientable_of_witness {nV nE nF : ℕ}
    (edges : Fin nE → Fin nV × Fin nV)
    (sides : Fin nF → ℕ)
    (sides_pos : ∀ f, 0 < sides f)
    (side : (f : Fin nF) → Fin (sides f) → (simpleSerreGraph edges).E)
    (tgt_side : ∀ (f : Fin nF) (i : Fin (sides f)),
      (simpleSerreGraph edges).tgt (side f i) =
        (simpleSerreGraph edges).src (side f (finRotate (sides f) i)))
    (σ : Fin nF → Bool)
    (h : ∀ (f₁ : Fin nF) (i₁ : Fin (sides f₁)) (f₂ : Fin nF) (i₂ : Fin (sides f₂)),
      (⟨f₁, i₁⟩ : Sigma fun f ↦ Fin (sides f)) ≠ ⟨f₂, i₂⟩ →
      (side f₁ i₁).1 = (side f₂ i₂).1 →
      (if σ f₂ then (side f₂ i₂).2 else !(side f₂ i₂).2) =
        !(if σ f₁ then (side f₁ i₁).2 else !(side f₁ i₁).2)) :
    PolygonalComplex.IsOrientable (mkSimpleRCC edges sides sides_pos side tgt_side) := by
  let C := mkSimpleRCC edges sides sides_pos side tgt_side
  change C.IsOrientable
  rw [isOrientable_iff_exists_isConsistentOrientation]
  refine ⟨σ, fun c₁ c₂ hne hgeom ↦ ?_⟩
  rcases c₁ with ⟨f₁, i₁⟩; rcases c₂ with ⟨f₂, i₂⟩
  have hedge : (side f₁ i₁).1 = (side f₂ i₂).1 := by
    have hge : (simpleSerreGraph edges).toGeomEdge (side f₁ i₁) =
        (simpleSerreGraph edges).toGeomEdge (side f₂ i₂) := by
      simpa only [outgoing_def] using hgeom
    rcases (simpleSerreGraph edges).toGeomEdge_eq_toGeomEdge_iff.mp hge with h' | h'
    · exact (congrArg Prod.fst h').symm
    · exact (congrArg Prod.fst h').symm
  have hdir := h f₁ i₁ f₂ i₂ hne hedge
  have hori : ∀ (f : Fin nF) (i : Fin (sides f)),
      C.orientedSide σ ⟨f, i⟩ = ((side f i).1, if σ f then (side f i).2 else !(side f i).2) := by
    intro f i
    cases hs : σ f
    · rw [C.orientedSide_of_eq_false hs, outgoing_def]
      simp [C, simpleSerreGraph]
    · rw [C.orientedSide_of_eq_true hs, outgoing_def]
      simp [C]
      rfl
  rw [hori f₁ i₁, hori f₂ i₂]
  change ((side f₂ i₂).1, if σ f₂ then (side f₂ i₂).2 else !(side f₂ i₂).2) =
    ((side f₁ i₁).1, !(if σ f₁ then (side f₁ i₁).2 else !(side f₁ i₁).2))
  exact Prod.ext hedge.symm hdir

/-! #### 2a. Sphere `S² = ⟨012, 023, 031, 132⟩` (`atids3.tex:431`) -/

/-- Undirected edge table of the 2-sphere regular cell complex `rccS2` (`atids3.tex:431`). -/
def rccS2Edges : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 0)
  | 3 => (2, 3) | 4 => (3, 0) | 5 => (3, 1)

/-- Oriented face-side incidence table of `rccS2` (`atids3.tex:431`). -/
def rccS2Side : Fin 4 → Fin 3 → (simpleSerreGraph rccS2Edges).E
  | 0, 0 => (0, true)  | 0, 1 => (1, true)  | 0, 2 => (2, true)
  | 1, 0 => (2, false) | 1, 1 => (3, true)  | 1, 2 => (4, true)
  | 2, 0 => (4, false) | 2, 1 => (5, true)  | 2, 2 => (0, false)
  | 3, 0 => (5, false) | 3, 1 => (3, false) | 3, 2 => (1, false)

/-- **Section 9a (`atids3.tex:431`)**: Regular cell complex for the 2-sphere
`S² = ⟨012, 023, 031, 132⟩` (`V = 4, E = 6, F = 4, χ = 2`). -/
abbrev rccS2 : PolygonalComplex.{0, 0, 0} where
  graph := simpleSerreGraph rccS2Edges
  Face := Fin 4
  sides _ := 3
  sides_pos _ := by decide
  side := rccS2Side
  tgt_side f i := by fin_cases f <;> fin_cases i <;> rfl

theorem rccS2_eulerChar : rccS2.eulerChar = 2 :=
  simplePolygonalComplex_eulerChar rccS2Edges rccS2 rfl rfl

theorem rccS2_isOrientable : rccS2.IsOrientable :=
  simple_isOrientable_of_witness rccS2Edges _ _ rccS2Side rccS2.tgt_side (fun _ ↦ true) (by decide)

/-- `TauCeti.SurfaceModel` upgrade of `rccS2` (`S²`). -/
def rccS2Model : SurfaceModel.{0, 0, 0} :=
  surfaceModelOfLocallyPlanar rccS2
    (simpleSerreGraph_connected_of_rank (by decide) rccS2Edges Fin.val (by decide))
    (simple_isPolygonalEdgeLocallyPlanar rccS2Edges _ _ rccS2Side rccS2.tgt_side (by decide))
    (simple_isPolygonalVertexLocallyPlanar rccS2Edges _ _ rccS2Side rccS2.tgt_side (by decide))

theorem rccS2_isClosed : rccS2Model.IsClosed :=
  simple_isClosed rccS2Edges _ _ rccS2Side rccS2.tgt_side _ _ _ (by decide)

theorem rccS2_boundaryComponentCount : boundaryComponentCount rccS2Model = 0 :=
  boundaryComponentCount_eq_zero_of_isClosed rccS2_isClosed

theorem rccS2_genus : genusWithBoundary rccS2Model = 0 := by
  have h := two_mul_genusWithBoundary_of_isOrientable rccS2Model rccS2_isOrientable
  have hχ : rccS2Model.eulerChar = 2 := rccS2_eulerChar
  have hb := rccS2_boundaryComponentCount
  omega

theorem rccS2_topologicalType : surfaceTopologicalType rccS2Model = ⟨true, 0, 0⟩ :=
  surfaceTopologicalType_of_isOrientable rccS2_isOrientable rccS2_genus
    rccS2_boundaryComponentCount

/-! #### 2b. Torus `T² = ⟨0153, 0284, 0362, 0471, 1265, 1782, 3486, 3574, 5687⟩`
(`atids3.tex:433`) -/

/-- Undirected edge table of the torus regular cell complex `rccT2` (`atids3.tex:433`). -/
def rccT2Edges : Fin 18 → Fin 9 × Fin 9
  | ⟨0, _⟩ => (0, 1)  | ⟨1, _⟩ => (1, 5)  | ⟨2, _⟩ => (5, 3)  | ⟨3, _⟩ => (3, 0)
  | ⟨4, _⟩ => (0, 2)  | ⟨5, _⟩ => (2, 8)  | ⟨6, _⟩ => (8, 4)  | ⟨7, _⟩ => (4, 0)
  | ⟨8, _⟩ => (3, 6)  | ⟨9, _⟩ => (6, 2)  | ⟨10, _⟩ => (4, 7) | ⟨11, _⟩ => (7, 1)
  | ⟨12, _⟩ => (1, 2) | ⟨13, _⟩ => (6, 5) | ⟨14, _⟩ => (7, 8) | ⟨15, _⟩ => (3, 4)
  | ⟨16, _⟩ => (8, 6) | _ => (5, 7)

/-- Oriented face-side incidence table of `rccT2` (`atids3.tex:433`). -/
def rccT2Side : Fin 9 → Fin 4 → (simpleSerreGraph rccT2Edges).E
  | 0, 0 => (0, true)   | 0, 1 => (1, true)   | 0, 2 => (2, true)   | 0, 3 => (3, true)
  | 1, 0 => (4, true)   | 1, 1 => (5, true)   | 1, 2 => (6, true)   | 1, 3 => (7, true)
  | 2, 0 => (3, false)  | 2, 1 => (8, true)   | 2, 2 => (9, true)   | 2, 3 => (4, false)
  | 3, 0 => (7, false)  | 3, 1 => (10, true)  | 3, 2 => (11, true)  | 3, 3 => (0, false)
  | 4, 0 => (12, true)  | 4, 1 => (9, false)  | 4, 2 => (13, true)  | 4, 3 => (1, false)
  | 5, 0 => (11, false) | 5, 1 => (14, true)  | 5, 2 => (5, false)  | 5, 3 => (12, false)
  | 6, 0 => (15, true)  | 6, 1 => (6, false)  | 6, 2 => (16, true)  | 6, 3 => (8, false)
  | 7, 0 => (2, false)  | 7, 1 => (17, true)  | 7, 2 => (10, false) | 7, 3 => (15, false)
  | 8, 0 => (13, false) | 8, 1 => (16, false) | 8, 2 => (14, false) | 8, 3 => (17, false)

/-- **Section 9b (`atids3.tex:433`)**: Regular cell complex for the torus
`T² = ⟨0153, 0284, 0362, 0471, 1265, 1782, 3486, 3574, 5687⟩` (`V = 9, E = 18, F = 9, χ = 0`). -/
abbrev rccT2 : PolygonalComplex.{0, 0, 0} where
  graph := simpleSerreGraph rccT2Edges
  Face := Fin 9
  sides _ := 4
  sides_pos _ := by decide
  side := rccT2Side
  tgt_side f i := by fin_cases f <;> fin_cases i <;> rfl

theorem rccT2_eulerChar : rccT2.eulerChar = 0 :=
  simplePolygonalComplex_eulerChar rccT2Edges rccT2 rfl rfl

theorem rccT2_isOrientable : rccT2.IsOrientable :=
  simple_isOrientable_of_witness rccT2Edges _ _ rccT2Side rccT2.tgt_side (fun _ ↦ true) (by decide)

/-- `TauCeti.SurfaceModel` upgrade of `rccT2` (`T²`). -/
def rccT2Model : SurfaceModel.{0, 0, 0} :=
  surfaceModelOfLocallyPlanar rccT2
    (simpleSerreGraph_connected_of_rank (by decide) rccT2Edges Fin.val (by decide))
    (simple_isPolygonalEdgeLocallyPlanar rccT2Edges _ _ rccT2Side rccT2.tgt_side (by decide))
    (simple_isPolygonalVertexLocallyPlanar rccT2Edges _ _ rccT2Side rccT2.tgt_side (by decide))

theorem rccT2_isClosed : rccT2Model.IsClosed :=
  simple_isClosed rccT2Edges _ _ rccT2Side rccT2.tgt_side _ _ _ (by decide)

theorem rccT2_boundaryComponentCount : boundaryComponentCount rccT2Model = 0 :=
  boundaryComponentCount_eq_zero_of_isClosed rccT2_isClosed

theorem rccT2_genus : genusWithBoundary rccT2Model = 1 := by
  have h := two_mul_genusWithBoundary_of_isOrientable rccT2Model rccT2_isOrientable
  have hχ : rccT2Model.eulerChar = 0 := rccT2_eulerChar
  have hb := rccT2_boundaryComponentCount
  omega

theorem rccT2_topologicalType : surfaceTopologicalType rccT2Model = ⟨true, 1, 0⟩ :=
  surfaceTopologicalType_of_isOrientable rccT2_isOrientable rccT2_genus
    rccT2_boundaryComponentCount

/-! #### 2c. Real Projective Plane `ℝP² = ⟨013, 0154, 024, 0253, 125, 1243, 345⟩`
(`atids3.tex:436`) -/

/-- Undirected edge table of the projective plane complex `rccRP2` (`atids3.tex:436`). -/
def rccRP2Edges : Fin 12 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (1, 3) | 2 => (3, 0)
  | 3 => (1, 5) | 4 => (5, 4) | 5 => (4, 0)
  | 6 => (0, 2) | 7 => (2, 4) | 8 => (2, 5)
  | 9 => (5, 3) | 10 => (1, 2) | 11 => (4, 3)

/-- Face side-count table (`3` or `4`) of `rccRP2` (`atids3.tex:436`). -/
def rccRP2Sides : Fin 7 → ℕ
  | 0 => 3 | 1 => 4 | 2 => 3 | 3 => 4 | 4 => 3 | 5 => 4 | 6 => 3

/-- Oriented face-side incidence table of `rccRP2` (`atids3.tex:436`). -/
def rccRP2Side : (f : Fin 7) → Fin (rccRP2Sides f) → (simpleSerreGraph rccRP2Edges).E
  | 0, ⟨0, _⟩ => (0, true)  | 0, ⟨1, _⟩ => (1, true)  | 0, ⟨2, _⟩ => (2, true)
  | 1, ⟨0, _⟩ => (0, true)  | 1, ⟨1, _⟩ => (3, true)  | 1, ⟨2, _⟩ => (4, true)
  | 1, ⟨3, _⟩ => (5, true)
  | 2, ⟨0, _⟩ => (6, true)  | 2, ⟨1, _⟩ => (7, true)  | 2, ⟨2, _⟩ => (5, true)
  | 3, ⟨0, _⟩ => (6, true)  | 3, ⟨1, _⟩ => (8, true)  | 3, ⟨2, _⟩ => (9, true)
  | 3, ⟨3, _⟩ => (2, true)
  | 4, ⟨0, _⟩ => (10, true) | 4, ⟨1, _⟩ => (8, true)  | 4, ⟨2, _⟩ => (3, false)
  | 5, ⟨0, _⟩ => (10, true) | 5, ⟨1, _⟩ => (7, true)  | 5, ⟨2, _⟩ => (11, true)
  | 5, ⟨3, _⟩ => (1, false)
  | 6, ⟨0, _⟩ => (11, false) | 6, ⟨1, _⟩ => (4, false) | 6, ⟨2, _⟩ => (9, true)

/-- **Section 9c (`atids3.tex:436`)**: Regular cell complex for the real projective plane
`ℝP² = ⟨013, 0154, 024, 0253, 125, 1243, 345⟩` (`V = 6, E = 12, F = 7, χ = 1`). -/
abbrev rccRP2 : PolygonalComplex.{0, 0, 0} where
  graph := simpleSerreGraph rccRP2Edges
  Face := Fin 7
  sides := rccRP2Sides
  sides_pos f := by fin_cases f <;> decide
  side := rccRP2Side
  tgt_side f i := by fin_cases f <;> fin_cases i <;> rfl

theorem rccRP2_eulerChar : rccRP2.eulerChar = 1 :=
  simplePolygonalComplex_eulerChar rccRP2Edges rccRP2 rfl rfl

/-- `rccRP2` is non-orientable: faces `1, 6, 3, 0` form an orientation-reversing cycle across
shared edges `{4,5}`, `{3,5}`, `{0,3}`, `{0,1}`. -/
theorem not_isOrientable_rccRP2 : ¬ rccRP2.IsOrientable := by
  rw [isOrientable_iff_exists_isConsistentOrientation]
  rintro ⟨σ, hσ⟩
  have h16 : rccRP2.orientedSide σ ⟨6, ⟨1, by decide⟩⟩ =
      rccRP2.graph.rev (rccRP2.orientedSide σ ⟨1, ⟨2, by decide⟩⟩) :=
    hσ ⟨1, ⟨2, by decide⟩⟩ ⟨6, ⟨1, by decide⟩⟩ (by decide) (by
      rw [outgoing_def, outgoing_def]
      exact (rccRP2.graph.toGeomEdge_eq_toGeomEdge_iff).2 (Or.inr rfl))
  have h63 : rccRP2.orientedSide σ ⟨3, ⟨2, by decide⟩⟩ =
      rccRP2.graph.rev (rccRP2.orientedSide σ ⟨6, ⟨2, by decide⟩⟩) :=
    hσ ⟨6, ⟨2, by decide⟩⟩ ⟨3, ⟨2, by decide⟩⟩ (by decide)
      (congrArg rccRP2.graph.toGeomEdge (by rw [outgoing_def, outgoing_def]; rfl))
  have h30 : rccRP2.orientedSide σ ⟨0, ⟨2, by decide⟩⟩ =
      rccRP2.graph.rev (rccRP2.orientedSide σ ⟨3, ⟨3, by decide⟩⟩) :=
    hσ ⟨3, ⟨3, by decide⟩⟩ ⟨0, ⟨2, by decide⟩⟩ (by decide)
      (congrArg rccRP2.graph.toGeomEdge (by rw [outgoing_def, outgoing_def]; rfl))
  have h01 : rccRP2.orientedSide σ ⟨1, ⟨0, by decide⟩⟩ =
      rccRP2.graph.rev (rccRP2.orientedSide σ ⟨0, ⟨0, by decide⟩⟩) :=
    hσ ⟨0, ⟨0, by decide⟩⟩ ⟨1, ⟨0, by decide⟩⟩ (by decide)
      (congrArg rccRP2.graph.toGeomEdge (by rw [outgoing_def, outgoing_def]; rfl))
  cases hs0 : σ 0 <;> cases hs1 : σ 1 <;> cases hs3 : σ 3 <;> cases hs6 : σ 6 <;>
    simp [hs0, hs1, hs3, hs6, rccRP2Side, simpleSerreGraph, outgoing_def] at h16 h63 h30 h01

/-- `TauCeti.SurfaceModel` upgrade of `rccRP2` (`ℝP²`). -/
def rccRP2Model : SurfaceModel.{0, 0, 0} :=
  surfaceModelOfLocallyPlanar rccRP2
    (simpleSerreGraph_connected_of_rank (by decide) rccRP2Edges Fin.val (by decide))
    (simple_isPolygonalEdgeLocallyPlanar rccRP2Edges rccRP2Sides _ rccRP2Side rccRP2.tgt_side
      (by decide))
    (simple_isPolygonalVertexLocallyPlanar rccRP2Edges rccRP2Sides _ rccRP2Side rccRP2.tgt_side
      (by decide))

theorem rccRP2_isClosed : rccRP2Model.IsClosed :=
  simple_isClosed rccRP2Edges rccRP2Sides _ rccRP2Side rccRP2.tgt_side _ _ _ (by decide)

theorem rccRP2_boundaryComponentCount : boundaryComponentCount rccRP2Model = 0 :=
  boundaryComponentCount_eq_zero_of_isClosed rccRP2_isClosed

theorem rccRP2_genus : genusWithBoundary rccRP2Model = 1 := by
  have h := genusWithBoundary_of_not_isOrientable rccRP2Model not_isOrientable_rccRP2
  have hχ : rccRP2Model.eulerChar = 1 := rccRP2_eulerChar
  have hb := rccRP2_boundaryComponentCount
  omega

theorem rccRP2_topologicalType : surfaceTopologicalType rccRP2Model = ⟨false, 1, 0⟩ :=
  surfaceTopologicalType_of_not_isOrientable not_isOrientable_rccRP2 rccRP2_genus
    rccRP2_boundaryComponentCount

/-! #### 2d. Klein Bottle `Kl = ⟨0153, 0184, 0362, 0472, 1265, 1278, 3486, 3574, 5687⟩`
(`atids3.tex:438`) -/

/-- Undirected edge table of the Klein bottle complex `rccKl` (`atids3.tex:438`). -/
def rccKlEdges : Fin 18 → Fin 9 × Fin 9
  | ⟨0, _⟩ => (0, 1)  | ⟨1, _⟩ => (1, 5)  | ⟨2, _⟩ => (5, 3)  | ⟨3, _⟩ => (3, 0)
  | ⟨4, _⟩ => (1, 8)  | ⟨5, _⟩ => (8, 4)  | ⟨6, _⟩ => (4, 0)  | ⟨7, _⟩ => (3, 6)
  | ⟨8, _⟩ => (6, 2)  | ⟨9, _⟩ => (2, 0)  | ⟨10, _⟩ => (4, 7) | ⟨11, _⟩ => (7, 2)
  | ⟨12, _⟩ => (1, 2) | ⟨13, _⟩ => (6, 5) | ⟨14, _⟩ => (7, 8) | ⟨15, _⟩ => (3, 4)
  | ⟨16, _⟩ => (8, 6) | _ => (5, 7)

/-- Oriented face-side incidence table of `rccKl` (`atids3.tex:438`). -/
def rccKlSide : Fin 9 → Fin 4 → (simpleSerreGraph rccKlEdges).E
  | 0, 0 => (0, true)   | 0, 1 => (1, true)   | 0, 2 => (2, true)   | 0, 3 => (3, true)
  | 1, 0 => (0, true)   | 1, 1 => (4, true)   | 1, 2 => (5, true)   | 1, 3 => (6, true)
  | 2, 0 => (3, false)  | 2, 1 => (7, true)   | 2, 2 => (8, true)   | 2, 3 => (9, true)
  | 3, 0 => (6, false)  | 3, 1 => (10, true)  | 3, 2 => (11, true)  | 3, 3 => (9, true)
  | 4, 0 => (12, true)  | 4, 1 => (8, false)  | 4, 2 => (13, true)  | 4, 3 => (1, false)
  | 5, 0 => (12, true)  | 5, 1 => (11, false) | 5, 2 => (14, true)  | 5, 3 => (4, false)
  | 6, 0 => (15, true)  | 6, 1 => (5, false)  | 6, 2 => (16, true)  | 6, 3 => (7, false)
  | 7, 0 => (2, false)  | 7, 1 => (17, true)  | 7, 2 => (10, false) | 7, 3 => (15, false)
  | 8, 0 => (13, false) | 8, 1 => (16, false) | 8, 2 => (14, false) | 8, 3 => (17, false)

/-- **Section 9d (`atids3.tex:438`)**: Regular cell complex for the Klein bottle
`Kl = ⟨0153, 0184, 0362, 0472, 1265, 1278, 3486, 3574, 5687⟩` (`V = 9, E = 18, F = 9, χ = 0`). -/
abbrev rccKl : PolygonalComplex.{0, 0, 0} where
  graph := simpleSerreGraph rccKlEdges
  Face := Fin 9
  sides _ := 4
  sides_pos _ := by decide
  side := rccKlSide
  tgt_side f i := by fin_cases f <;> fin_cases i <;> rfl

theorem rccKl_eulerChar : rccKl.eulerChar = 0 :=
  simplePolygonalComplex_eulerChar rccKlEdges rccKl rfl rfl

/-- `rccKl` is non-orientable: faces `4, 5, 8` form an orientation-reversing cycle across shared
edges `{1,2}` (edge `12`), `{7,8}` (edge `14`), and `{5,6}` (edge `13`). -/
theorem not_isOrientable_rccKl : ¬ rccKl.IsOrientable := by
  rw [isOrientable_iff_exists_isConsistentOrientation]
  rintro ⟨σ, hσ⟩
  have h45 : rccKl.orientedSide σ ⟨5, 0⟩ = rccKl.graph.rev (rccKl.orientedSide σ ⟨4, 0⟩) :=
    hσ ⟨4, 0⟩ ⟨5, 0⟩ (by decide)
      (congrArg rccKl.graph.toGeomEdge (by rw [outgoing_def, outgoing_def]; rfl))
  have h58 : rccKl.orientedSide σ ⟨8, 2⟩ = rccKl.graph.rev (rccKl.orientedSide σ ⟨5, 2⟩) :=
    hσ ⟨5, 2⟩ ⟨8, 2⟩ (by decide) (by
      rw [outgoing_def, outgoing_def]
      exact (rccKl.graph.toGeomEdge_eq_toGeomEdge_iff).2 (Or.inr rfl))
  have h84 : rccKl.orientedSide σ ⟨4, 2⟩ = rccKl.graph.rev (rccKl.orientedSide σ ⟨8, 0⟩) :=
    hσ ⟨8, 0⟩ ⟨4, 2⟩ (by decide) (by
      rw [outgoing_def, outgoing_def]
      exact (rccKl.graph.toGeomEdge_eq_toGeomEdge_iff).2 (Or.inr rfl))
  cases hs4 : σ 4 <;> cases hs5 : σ 5 <;> cases hs8 : σ 8 <;>
    simp [hs4, hs5, hs8, rccKlSide, simpleSerreGraph, outgoing_def] at h45 h58 h84

/-- `TauCeti.SurfaceModel` upgrade of `rccKl` (`Kl`). -/
def rccKlModel : SurfaceModel.{0, 0, 0} :=
  surfaceModelOfLocallyPlanar rccKl
    (simpleSerreGraph_connected_of_rank (by decide) rccKlEdges Fin.val (by decide))
    (simple_isPolygonalEdgeLocallyPlanar rccKlEdges _ _ rccKlSide rccKl.tgt_side (by decide))
    (simple_isPolygonalVertexLocallyPlanar rccKlEdges _ _ rccKlSide rccKl.tgt_side (by decide))

theorem rccKl_isClosed : rccKlModel.IsClosed :=
  simple_isClosed rccKlEdges _ _ rccKlSide rccKl.tgt_side _ _ _ (by decide)

theorem rccKl_boundaryComponentCount : boundaryComponentCount rccKlModel = 0 :=
  boundaryComponentCount_eq_zero_of_isClosed rccKl_isClosed

theorem rccKl_genus : genusWithBoundary rccKlModel = 2 := by
  have h := genusWithBoundary_of_not_isOrientable rccKlModel not_isOrientable_rccKl
  have hχ : rccKlModel.eulerChar = 0 := rccKl_eulerChar
  have hb := rccKl_boundaryComponentCount
  omega

theorem rccKl_topologicalType : surfaceTopologicalType rccKlModel = ⟨false, 2, 0⟩ :=
  surfaceTopologicalType_of_not_isOrientable not_isOrientable_rccKl rccKl_genus
    rccKl_boundaryComponentCount

/-! #### 2e. Surfaces with Boundary (`atids3.tex:443-450`) -/

/-- Undirected edge table of the cylinder complex `rccCylinder` (`atids3.tex:443`). -/
def rccCylinderEdges : Fin 9 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (1, 5) | 2 => (5, 4) | 3 => (4, 0)
  | 4 => (0, 2) | 5 => (2, 3) | 6 => (3, 1) | 7 => (2, 4) | 8 => (5, 3)

/-- Oriented face-side incidence table of `rccCylinder` (`atids3.tex:443`). -/
def rccCylinderSide : Fin 3 → Fin 4 → (simpleSerreGraph rccCylinderEdges).E
  | 0, 0 => (0, true)  | 0, 1 => (1, true)  | 0, 2 => (2, true)  | 0, 3 => (3, true)
  | 1, 0 => (4, true)  | 1, 1 => (5, true)  | 1, 2 => (6, true)  | 1, 3 => (0, false)
  | 2, 0 => (7, true)  | 2, 1 => (2, false) | 2, 2 => (8, true)  | 2, 3 => (5, false)

/-- **Section 9 Bounded a (`atids3.tex:443`)**: Regular cell complex for the cylinder
`S¹ × [0,1] = ⟨0154, 0231, 2453⟩` (`V = 6, E = 9, F = 3, χ = 0, b = 2`). -/
abbrev rccCylinder : PolygonalComplex.{0, 0, 0} where
  graph := simpleSerreGraph rccCylinderEdges
  Face := Fin 3
  sides _ := 4
  sides_pos _ := by decide
  side := rccCylinderSide
  tgt_side f i := by fin_cases f <;> fin_cases i <;> rfl

theorem rccCylinder_eulerChar : rccCylinder.eulerChar = 0 :=
  simplePolygonalComplex_eulerChar rccCylinderEdges rccCylinder rfl rfl

theorem rccCylinder_isOrientable : rccCylinder.IsOrientable :=
  simple_isOrientable_of_witness rccCylinderEdges _ _ rccCylinderSide rccCylinder.tgt_side
    (fun _ ↦ true) (by decide)

/-- `TauCeti.SurfaceModel` upgrade of `rccCylinder` (`S¹ × [0,1]`). -/
def rccCylinderModel : SurfaceModel.{0, 0, 0} :=
  surfaceModelOfLocallyPlanar rccCylinder
    (simpleSerreGraph_connected_of_rank (by decide) rccCylinderEdges Fin.val (by decide))
    (simple_isPolygonalEdgeLocallyPlanar rccCylinderEdges _ _ rccCylinderSide rccCylinder.tgt_side
      (by decide))
    (simple_isPolygonalVertexLocallyPlanar rccCylinderEdges _ _ rccCylinderSide rccCylinder.tgt_side
      (by decide))

theorem rccCylinder_boundaryComponentCount : boundaryComponentCount rccCylinderModel = 2 :=
  simple_boundaryComponentCount_of_coloring rccCylinderEdges _ _ rccCylinderSide
    rccCylinder.tgt_side _ _ _
    (fun v : Fin 6 ↦ ⟨v.val % 2, by omega⟩) ![0, 1] Fin.val
    (by decide) (by decide) (by decide) (by decide)

theorem rccCylinder_genus : genusWithBoundary rccCylinderModel = 0 := by
  have h := two_mul_genusWithBoundary_of_isOrientable rccCylinderModel rccCylinder_isOrientable
  have hχ : rccCylinderModel.eulerChar = 0 := rccCylinder_eulerChar
  have hb := rccCylinder_boundaryComponentCount
  omega

theorem rccCylinder_topologicalType : surfaceTopologicalType rccCylinderModel = ⟨true, 0, 2⟩ :=
  surfaceTopologicalType_of_isOrientable rccCylinder_isOrientable rccCylinder_genus
    rccCylinder_boundaryComponentCount

/-! ##### Section 9 Bounded b (`atids3.tex:445`): Counterexample to literal text & sharp repair -/

/-- Undirected edge table of the literal Section 9b text complex (`atids3.tex:445`). -/
def rccSec9bTextEdges : Fin 9 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (1, 3) | 2 => (3, 2) | 3 => (2, 0)
  | 4 => (1, 5) | 5 => (5, 4) | 6 => (4, 0) | 7 => (3, 5) | 8 => (4, 2)

/-- Oriented face-side incidence table of the literal Section 9b text complex
(`atids3.tex:445`). -/
def rccSec9bTextSide : Fin 3 → Fin 4 → (simpleSerreGraph rccSec9bTextEdges).E
  | 0, 0 => (0, true)  | 0, 1 => (1, true)  | 0, 2 => (2, true)  | 0, 3 => (3, true)
  | 1, 0 => (0, true)  | 1, 1 => (4, true)  | 1, 2 => (5, true)  | 1, 3 => (6, true)
  | 2, 0 => (2, false) | 2, 1 => (7, true)  | 2, 2 => (5, true)  | 2, 3 => (8, true)

/-- **Literal Section 9b text complex (`atids3.tex:445`)**: `⟨0132, 0154, 2354⟩`.
See `README.md` (`## Formalization Notes`): swapping `(2 ↔ 4, 3 ↔ 5)` maps this complex onto the
cylinder `rccCylinder`; it is orientable (`σ = ![true, false, true]`) with `2` boundary components
rather than a Möbius strip. -/
abbrev rccSec9bText : PolygonalComplex.{0, 0, 0} where
  graph := simpleSerreGraph rccSec9bTextEdges
  Face := Fin 3
  sides _ := 4
  sides_pos _ := by decide
  side := rccSec9bTextSide
  tgt_side f i := by fin_cases f <;> fin_cases i <;> rfl

theorem rccSec9bText_eulerChar : rccSec9bText.eulerChar = 0 :=
  simplePolygonalComplex_eulerChar rccSec9bTextEdges rccSec9bText rfl rfl

/-- Counterexample witness (documented under `## Formalization Notes` in `README.md`): the literal
complex `⟨0132, 0154, 2354⟩` printed in Section 9b (`atids3.tex:445`) is orientable
(`σ = ![true, false, true]`), hence represents a cylinder rather than a Möbius strip. -/
theorem rccSec9bText_isOrientable : rccSec9bText.IsOrientable :=
  simple_isOrientable_of_witness rccSec9bTextEdges _ _ rccSec9bTextSide rccSec9bText.tgt_side
    (fun f ↦ match f with | 0 => true | 1 => false | 2 => true) (by decide)

/-- `TauCeti.SurfaceModel` upgrade of the literal Section 9b text complex `rccSec9bText`. -/
def rccSec9bTextModel : SurfaceModel.{0, 0, 0} :=
  surfaceModelOfLocallyPlanar rccSec9bText
    (simpleSerreGraph_connected_of_rank (by decide) rccSec9bTextEdges Fin.val (by decide))
    (simple_isPolygonalEdgeLocallyPlanar rccSec9bTextEdges _ _ rccSec9bTextSide
      rccSec9bText.tgt_side (by decide))
    (simple_isPolygonalVertexLocallyPlanar rccSec9bTextEdges _ _ rccSec9bTextSide
      rccSec9bText.tgt_side (by decide))

theorem rccSec9bText_boundaryComponentCount : boundaryComponentCount rccSec9bTextModel = 2 :=
  simple_boundaryComponentCount_of_coloring rccSec9bTextEdges _ _ rccSec9bTextSide
    rccSec9bText.tgt_side _ _ _
    (fun v : Fin 6 ↦ ⟨v.val % 2, by omega⟩) ![0, 1] Fin.val
    (by decide) (by decide) (by decide) (by decide)

theorem rccSec9bText_genus : genusWithBoundary rccSec9bTextModel = 0 := by
  have h := two_mul_genusWithBoundary_of_isOrientable rccSec9bTextModel rccSec9bText_isOrientable
  have hχ : rccSec9bTextModel.eulerChar = 0 := rccSec9bText_eulerChar
  have hb := rccSec9bText_boundaryComponentCount
  omega

theorem rccSec9bText_topologicalType :
    surfaceTopologicalType rccSec9bTextModel = ⟨true, 0, 2⟩ :=
  surfaceTopologicalType_of_isOrientable rccSec9bText_isOrientable rccSec9bText_genus
    rccSec9bText_boundaryComponentCount

/-- Undirected edge table of the repaired Möbius strip `rccMobiusRepaired` (`atids3.tex:445`). -/
def rccMobiusRepairedEdges : Fin 9 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (1, 3) | 2 => (3, 2) | 3 => (2, 0)
  | 4 => (1, 5) | 5 => (5, 4) | 6 => (4, 0) | 7 => (3, 4) | 8 => (5, 2)

/-- Oriented face-side table of `rccMobiusRepaired` (`atids3.tex:445`). -/
def rccMobiusRepairedSide : Fin 3 → Fin 4 → (simpleSerreGraph rccMobiusRepairedEdges).E
  | 0, 0 => (0, true)  | 0, 1 => (1, true)  | 0, 2 => (2, true)  | 0, 3 => (3, true)
  | 1, 0 => (0, true)  | 1, 1 => (4, true)  | 1, 2 => (5, true)  | 1, 3 => (6, true)
  | 2, 0 => (2, false) | 2, 1 => (7, true)  | 2, 2 => (5, false) | 2, 3 => (8, true)

/-- **Repaired Section 9b Möbius strip (`atids3.tex:445`)**: Swapping the last two vertices of
the third face gives `Mo = ⟨0132, 0154, 2345⟩` (`V = 6, E = 9, F = 3, χ = 0`), which is
non-orientable with a single `6`-edge boundary cycle `0-2-5-1-3-4-0`. -/
abbrev rccMobiusRepaired : PolygonalComplex.{0, 0, 0} where
  graph := simpleSerreGraph rccMobiusRepairedEdges
  Face := Fin 3
  sides _ := 4
  sides_pos _ := by decide
  side := rccMobiusRepairedSide
  tgt_side f i := by fin_cases f <;> fin_cases i <;> rfl

theorem rccMobiusRepaired_eulerChar : rccMobiusRepaired.eulerChar = 0 :=
  simplePolygonalComplex_eulerChar rccMobiusRepairedEdges rccMobiusRepaired rfl rfl

theorem not_isOrientable_rccMobiusRepaired : ¬ rccMobiusRepaired.IsOrientable := by
  rw [isOrientable_iff_exists_isConsistentOrientation]
  rintro ⟨σ, hσ⟩
  have h01 : rccMobiusRepaired.orientedSide σ ⟨1, 0⟩ =
      rccMobiusRepaired.graph.rev (rccMobiusRepaired.orientedSide σ ⟨0, 0⟩) :=
    hσ ⟨0, 0⟩ ⟨1, 0⟩ (by decide)
      (congrArg rccMobiusRepaired.graph.toGeomEdge (by rw [outgoing_def, outgoing_def]; rfl))
  have h12 : rccMobiusRepaired.orientedSide σ ⟨2, 2⟩ =
      rccMobiusRepaired.graph.rev (rccMobiusRepaired.orientedSide σ ⟨1, 2⟩) :=
    hσ ⟨1, 2⟩ ⟨2, 2⟩ (by decide) (by
      rw [outgoing_def, outgoing_def]
      exact (rccMobiusRepaired.graph.toGeomEdge_eq_toGeomEdge_iff).2 (Or.inr rfl))
  have h20 : rccMobiusRepaired.orientedSide σ ⟨0, 2⟩ =
      rccMobiusRepaired.graph.rev (rccMobiusRepaired.orientedSide σ ⟨2, 0⟩) :=
    hσ ⟨2, 0⟩ ⟨0, 2⟩ (by decide) (by
      rw [outgoing_def, outgoing_def]
      exact (rccMobiusRepaired.graph.toGeomEdge_eq_toGeomEdge_iff).2 (Or.inr rfl))
  cases hs0 : σ 0 <;> cases hs1 : σ 1 <;> cases hs2 : σ 2 <;>
    simp [hs0, hs1, hs2, rccMobiusRepairedSide, simpleSerreGraph, outgoing_def] at h01 h12 h20

/-- `TauCeti.SurfaceModel` upgrade of the repaired Möbius strip `rccMobiusRepaired`. -/
def rccMobiusRepairedModel : SurfaceModel.{0, 0, 0} :=
  surfaceModelOfLocallyPlanar rccMobiusRepaired
    (simpleSerreGraph_connected_of_rank (by decide) rccMobiusRepairedEdges Fin.val (by decide))
    (simple_isPolygonalEdgeLocallyPlanar rccMobiusRepairedEdges _ _ rccMobiusRepairedSide
      rccMobiusRepaired.tgt_side (by decide))
    (simple_isPolygonalVertexLocallyPlanar rccMobiusRepairedEdges _ _ rccMobiusRepairedSide
      rccMobiusRepaired.tgt_side (by decide))

theorem rccMobiusRepaired_boundaryComponentCount :
    boundaryComponentCount rccMobiusRepairedModel = 1 :=
  simple_boundaryComponentCount_of_coloring rccMobiusRepairedEdges _ _ rccMobiusRepairedSide
    rccMobiusRepaired.tgt_side _ _ _
    (fun _ ↦ (0 : Fin 1)) (fun _ ↦ (0 : Fin 6)) ![0, 3, 1, 2, 1, 2]
    (by decide) (by decide) (by decide) (by decide)

theorem rccMobiusRepaired_genus : genusWithBoundary rccMobiusRepairedModel = 1 := by
  have h := genusWithBoundary_of_not_isOrientable rccMobiusRepairedModel
    not_isOrientable_rccMobiusRepaired
  have hχ : rccMobiusRepairedModel.eulerChar = 0 := rccMobiusRepaired_eulerChar
  have hb := rccMobiusRepaired_boundaryComponentCount
  omega

theorem rccMobiusRepaired_topologicalType :
    surfaceTopologicalType rccMobiusRepairedModel = ⟨false, 1, 1⟩ :=
  surfaceTopologicalType_of_not_isOrientable not_isOrientable_rccMobiusRepaired
    rccMobiusRepaired_genus rccMobiusRepaired_boundaryComponentCount

/-- The literal Section 9b text complex has the same complete topological type as the cylinder. -/
theorem rccSec9bText_eq_rccCylinder_topologicalType :
    surfaceTopologicalType rccSec9bTextModel = surfaceTopologicalType rccCylinderModel := by
  rw [rccSec9bText_topologicalType, rccCylinder_topologicalType]

/-- The literal Section 9b text complex and the repaired Möbius strip have distinct topological
types (`⟨true, 0, 2⟩ ≠ ⟨false, 1, 1⟩`). -/
theorem rccSec9bText_ne_rccMobiusRepaired_topologicalType :
    surfaceTopologicalType rccSec9bTextModel ≠ surfaceTopologicalType rccMobiusRepairedModel := by
  rw [rccSec9bText_topologicalType, rccMobiusRepaired_topologicalType]
  decide

/-! ##### Section 9 Bounded c & d (`atids3.tex:447-449`): `F_{0,3}` and `F_{1,1}` -/

/-- Undirected edge table of `F_{0,3}` (`rccF03`, `atids3.tex:447`). -/
def rccF03Edges : Fin 15 → Fin 10 × Fin 10
  | 0 => (0, 1)  | 1 => (1, 2)  | 2 => (2, 3)  | 3 => (3, 9)  | 4 => (9, 4)
  | 5 => (4, 0)  | 6 => (0, 5)  | 7 => (5, 6)  | 8 => (6, 1)  | 9 => (2, 7)
  | 10 => (7, 8) | 11 => (8, 3) | 12 => (9, 8) | 13 => (7, 6) | 14 => (5, 4)

/-- Face side-count table (`6, 4, 4, 6`) of `rccF03` and `rccF11` (`atids3.tex:447-449`). -/
def rccF03Sides : Fin 4 → ℕ
  | 0 => 6 | 1 => 4 | 2 => 4 | 3 => 6

/-- Oriented face-side incidence table of `rccF03` (`atids3.tex:447`). -/
def rccF03Side : (f : Fin 4) → Fin (rccF03Sides f) → (simpleSerreGraph rccF03Edges).E
  | 0, ⟨0, _⟩ => (0, true)  | 0, ⟨1, _⟩ => (1, true)  | 0, ⟨2, _⟩ => (2, true)
  | 0, ⟨3, _⟩ => (3, true)  | 0, ⟨4, _⟩ => (4, true)  | 0, ⟨5, _⟩ => (5, true)
  | 1, ⟨0, _⟩ => (6, true)  | 1, ⟨1, _⟩ => (7, true)  | 1, ⟨2, _⟩ => (8, true)
  | 1, ⟨3, _⟩ => (0, false)
  | 2, ⟨0, _⟩ => (9, true)  | 2, ⟨1, _⟩ => (10, true) | 2, ⟨2, _⟩ => (11, true)
  | 2, ⟨3, _⟩ => (2, false)
  | 3, ⟨0, _⟩ => (4, false) | 3, ⟨1, _⟩ => (12, true) | 3, ⟨2, _⟩ => (10, false)
  | 3, ⟨3, _⟩ => (13, true) | 3, ⟨4, _⟩ => (7, false) | 3, ⟨5, _⟩ => (14, true)

/-- **Section 9 Bounded c (`atids3.tex:447`)**: Regular cell complex for the sphere with three
holes `F_{0,3} = ⟨0123X5, 0671, 2893, 5X9876⟩` indexed on `Fin 10` (`0,1,2,3,5,6,7,8,9,X`,
`V = 10, E = 15, F = 4, χ = -1`). -/
abbrev rccF03 : PolygonalComplex.{0, 0, 0} where
  graph := simpleSerreGraph rccF03Edges
  Face := Fin 4
  sides := rccF03Sides
  sides_pos f := by fin_cases f <;> decide
  side := rccF03Side
  tgt_side f i := by fin_cases f <;> fin_cases i <;> rfl

theorem rccF03_eulerChar : rccF03.eulerChar = -1 :=
  simplePolygonalComplex_eulerChar rccF03Edges rccF03 rfl rfl

theorem rccF03_isOrientable : rccF03.IsOrientable :=
  simple_isOrientable_of_witness rccF03Edges rccF03Sides _ rccF03Side rccF03.tgt_side
    (fun _ ↦ true) (by decide)

/-- `TauCeti.SurfaceModel` upgrade of `rccF03` (`F_{0,3}`). -/
def rccF03Model : SurfaceModel.{0, 0, 0} :=
  surfaceModelOfLocallyPlanar rccF03
    (simpleSerreGraph_connected_of_rank (by decide) rccF03Edges Fin.val (by decide))
    (simple_isPolygonalEdgeLocallyPlanar rccF03Edges rccF03Sides _ rccF03Side rccF03.tgt_side
      (by decide))
    (simple_isPolygonalVertexLocallyPlanar rccF03Edges rccF03Sides _ rccF03Side rccF03.tgt_side
      (by decide))

theorem rccF03_boundaryComponentCount : boundaryComponentCount rccF03Model = 3 :=
  simple_boundaryComponentCount_of_coloring rccF03Edges rccF03Sides _ rccF03Side
    rccF03.tgt_side _ _ _
    ![(0 : Fin 3), 1, 1, 2, 0, 0, 1, 1, 2, 2] ![(0 : Fin 10), 1, 3] Fin.val
    (by decide) (by decide) (by decide) (by decide)

theorem rccF03_genus : genusWithBoundary rccF03Model = 0 := by
  have h := two_mul_genusWithBoundary_of_isOrientable rccF03Model rccF03_isOrientable
  have hχ : rccF03Model.eulerChar = -1 := rccF03_eulerChar
  have hb := rccF03_boundaryComponentCount
  omega

theorem rccF03_topologicalType : surfaceTopologicalType rccF03Model = ⟨true, 0, 3⟩ :=
  surfaceTopologicalType_of_isOrientable rccF03_isOrientable rccF03_genus
    rccF03_boundaryComponentCount

/-- Undirected edge table of `F_{1,1}` (`rccF11`, `atids3.tex:449`). -/
def rccF11Edges : Fin 15 → Fin 10 × Fin 10
  | 0 => (0, 1)  | 1 => (1, 9)  | 2 => (9, 4)  | 3 => (4, 2)  | 4 => (2, 3)
  | 5 => (3, 0)  | 6 => (0, 5)  | 7 => (5, 6)  | 8 => (6, 1)  | 9 => (2, 7)
  | 10 => (7, 8) | 11 => (8, 3) | 12 => (9, 8) | 13 => (7, 6) | 14 => (5, 4)

/-- Oriented face-side incidence table of `rccF11` (`atids3.tex:449`). -/
def rccF11Side : (f : Fin 4) → Fin (rccF03Sides f) → (simpleSerreGraph rccF11Edges).E
  | 0, ⟨0, _⟩ => (0, true)  | 0, ⟨1, _⟩ => (1, true)  | 0, ⟨2, _⟩ => (2, true)
  | 0, ⟨3, _⟩ => (3, true)  | 0, ⟨4, _⟩ => (4, true)  | 0, ⟨5, _⟩ => (5, true)
  | 1, ⟨0, _⟩ => (6, true)  | 1, ⟨1, _⟩ => (7, true)  | 1, ⟨2, _⟩ => (8, true)
  | 1, ⟨3, _⟩ => (0, false)
  | 2, ⟨0, _⟩ => (9, true)  | 2, ⟨1, _⟩ => (10, true) | 2, ⟨2, _⟩ => (11, true)
  | 2, ⟨3, _⟩ => (4, false)
  | 3, ⟨0, _⟩ => (2, false) | 3, ⟨1, _⟩ => (12, true) | 3, ⟨2, _⟩ => (10, false)
  | 3, ⟨3, _⟩ => (13, true) | 3, ⟨4, _⟩ => (7, false) | 3, ⟨5, _⟩ => (14, true)

/-- **Section 9 Bounded d (`atids3.tex:449`)**: Regular cell complex for the torus with one hole
`F_{1,1} = ⟨01X523, 0671, 2893, 5X9876⟩` indexed on `Fin 10` (`0,1,2,3,5,6,7,8,9,X`,
`V = 10, E = 15, F = 4, χ = -1`). -/
abbrev rccF11 : PolygonalComplex.{0, 0, 0} where
  graph := simpleSerreGraph rccF11Edges
  Face := Fin 4
  sides := rccF03Sides
  sides_pos f := by fin_cases f <;> decide
  side := rccF11Side
  tgt_side f i := by fin_cases f <;> fin_cases i <;> rfl

theorem rccF11_eulerChar : rccF11.eulerChar = -1 :=
  simplePolygonalComplex_eulerChar rccF11Edges rccF11 rfl rfl

theorem rccF11_isOrientable : rccF11.IsOrientable :=
  simple_isOrientable_of_witness rccF11Edges rccF03Sides _ rccF11Side rccF11.tgt_side
    (fun _ ↦ true) (by decide)

/-- `TauCeti.SurfaceModel` upgrade of `rccF11` (`F_{1,1}`). -/
def rccF11Model : SurfaceModel.{0, 0, 0} :=
  surfaceModelOfLocallyPlanar rccF11
    (simpleSerreGraph_connected_of_rank (by decide) rccF11Edges
      ![0, 1, 2, 1, 2, 1, 2, 3, 2, 2] (by decide))
    (simple_isPolygonalEdgeLocallyPlanar rccF11Edges rccF03Sides _ rccF11Side rccF11.tgt_side
      (by decide))
    (simple_isPolygonalVertexLocallyPlanar rccF11Edges rccF03Sides _ rccF11Side rccF11.tgt_side
      (by decide))

theorem rccF11_boundaryComponentCount : boundaryComponentCount rccF11Model = 1 :=
  simple_boundaryComponentCount_of_coloring rccF11Edges rccF03Sides _ rccF11Side
    rccF11.tgt_side _ _ _
    (fun _ ↦ (0 : Fin 1)) (fun _ ↦ (0 : Fin 10)) ![0, 4, 3, 1, 2, 1, 5, 4, 2, 3]
    (by decide) (by decide) (by decide) (by decide)

theorem rccF11_genus : genusWithBoundary rccF11Model = 1 := by
  have h := two_mul_genusWithBoundary_of_isOrientable rccF11Model rccF11_isOrientable
  have hχ : rccF11Model.eulerChar = -1 := rccF11_eulerChar
  have hb := rccF11_boundaryComponentCount
  omega

theorem rccF11_topologicalType : surfaceTopologicalType rccF11Model = ⟨true, 1, 1⟩ :=
  surfaceTopologicalType_of_isOrientable rccF11_isOrientable rccF11_genus
    rccF11_boundaryComponentCount

/-- Although `F_{0,3}` and `F_{1,1}` share `χ = -1` and orientability, their boundary counts
(`3 ≠ 1`) and genera (`0 ≠ 1`) distinguish their topological types. -/
theorem rccF03_ne_rccF11_topologicalType :
    surfaceTopologicalType rccF03Model ≠ surfaceTopologicalType rccF11Model := by
  rw [rccF03_topologicalType, rccF11_topologicalType]
  decide

end ExplicitRCCs

/-! ### 3. Intended-Domain Non-Vacuity Witnesses (`SurfaceModel`, `SLWGraph`,
`ChordDiagramGraph`) -/

section NonVacuityWitnesses

/-- Non-vacuity check of `sphereRecognition_polygonal` on `TauCeti.SurfaceModel.sphere`:
the canonical 2-sphere model is closed, orientable, and has `genusWithBoundary = 0`. -/
theorem sphere_nonvacuity :
    SurfaceModel.sphere.IsClosed ∧
      SurfaceModel.sphere.IsOrientable ∧
      genusWithBoundary SurfaceModel.sphere = 0 :=
  (sphereRecognition_polygonal SurfaceModel.sphere).mp SurfaceModel.eulerChar_sphere

/-- Non-vacuity check of `diskRecognition_polygonal_iff` on `TauCeti.SurfaceModel.disc`:
the canonical 2-disk model is orientable, has `genusWithBoundary = 0`, and has
`boundaryComponentCount = 1`. -/
theorem disc_nonvacuity :
    SurfaceModel.disc.IsOrientable ∧
      genusWithBoundary SurfaceModel.disc = 0 ∧
      boundaryComponentCount SurfaceModel.disc = 1 :=
  (diskRecognition_polygonal_iff SurfaceModel.disc
    (Set.nonempty_iff_ne_empty.mpr
      (SurfaceModel.isClosed_iff.not.mp SurfaceModel.not_isClosed_disc))).mp
    SurfaceModel.eulerChar_disc

/-- Non-vacuity check on `TauCeti.SurfaceModel.torus`: closed, orientable, and
`genusWithBoundary = 1`. -/
theorem torus_nonvacuity :
    SurfaceModel.torus.IsClosed ∧
      SurfaceModel.torus.IsOrientable ∧
      genusWithBoundary SurfaceModel.torus = 1 := by
  refine ⟨SurfaceModel.isClosed_torus, SurfaceModel.isOrientable_torus, ?_⟩
  have h := two_mul_genusWithBoundary_of_isOrientable SurfaceModel.torus
    SurfaceModel.isOrientable_torus
  have hχ := SurfaceModel.eulerChar_torus
  have hb := boundaryComponentCount_eq_zero_of_isClosed SurfaceModel.isClosed_torus
  omega

/-- Non-vacuity check on `TauCeti.SurfaceModel.projectivePlane`: closed, non-orientable, and
`genusWithBoundary = 1`. -/
theorem projectivePlane_nonvacuity :
    SurfaceModel.projectivePlane.IsClosed ∧
      ¬ SurfaceModel.projectivePlane.IsOrientable ∧
      genusWithBoundary SurfaceModel.projectivePlane = 1 := by
  refine ⟨SurfaceModel.isClosed_projectivePlane, SurfaceModel.not_isOrientable_projectivePlane, ?_⟩
  have h := genusWithBoundary_of_not_isOrientable SurfaceModel.projectivePlane
    SurfaceModel.not_isOrientable_projectivePlane
  have hχ := SurfaceModel.eulerChar_projectivePlane
  have hb := boundaryComponentCount_eq_zero_of_isClosed SurfaceModel.isClosed_projectivePlane
  omega

/-- Non-vacuity check on `TauCeti.SurfaceModel.kleinBottle`: closed, non-orientable, and
`genusWithBoundary = 2`. -/
theorem kleinBottle_nonvacuity :
    SurfaceModel.kleinBottle.IsClosed ∧
      ¬ SurfaceModel.kleinBottle.IsOrientable ∧
      genusWithBoundary SurfaceModel.kleinBottle = 2 := by
  refine ⟨SurfaceModel.isClosed_kleinBottle, SurfaceModel.not_isOrientable_kleinBottle, ?_⟩
  have h := genusWithBoundary_of_not_isOrientable SurfaceModel.kleinBottle
    SurfaceModel.not_isOrientable_kleinBottle
  have hχ := SurfaceModel.eulerChar_kleinBottle
  have hb := boundaryComponentCount_eq_zero_of_isClosed SurfaceModel.isClosed_kleinBottle
  omega

/-- Non-vacuity check on `SLWGraph`: `slwSphereTwoEdges` satisfies the closed-surface SLW
criterion and has Euler characteristic `2`. -/
theorem slwGraph_nonvacuity :
    slwSphereTwoEdges.IsClosedSurfaceSLW ∧ slwSphereTwoEdges.eulerChar = 2 :=
  ⟨slwSphereTwoEdges_isClosedSurfaceSLW, slwSphereTwoEdges_eulerChar⟩

/-- Non-vacuity check on `ChordDiagramGraph`: both `k4ChordDiagramGraph` (simple-graph model on
`K₄`) and `singleChordDiagramGraph` (multigraph model with `n = 1`) instantiate `IsIsomorphic`. -/
theorem chordDiagramGraph_nonvacuity :
    k4ChordDiagramGraph.IsIsomorphic k4ChordDiagramGraph ∧
      singleChordDiagramGraph.IsIsomorphic singleChordDiagramGraph :=
  ⟨ChordDiagramGraph.isIsomorphic_refl k4ChordDiagramGraph,
    ChordDiagramGraph.isIsomorphic_refl singleChordDiagramGraph⟩

end NonVacuityWitnesses

end Papers.arxiv_2502_09958
