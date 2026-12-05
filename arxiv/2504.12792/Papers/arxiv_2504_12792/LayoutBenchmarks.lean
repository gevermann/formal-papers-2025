module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mahdi Shavarani, Bela Vizvari, Kovacs
   Gergely, "Open Loop Layout Optimization: Feasible Path Planning and Exact Door-to-Door
   Distance Calculation", arXiv:2504.12792 (v1), https://arxiv.org/abs/2504.12792v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2504_12792.CellGeometry
public import Papers.arxiv_2504_12792.EvolutionaryLayout
public import Papers.arxiv_2504_12792.GraphRouting
public import Papers.arxiv_2504_12792.OrientationVisibility

/-!
# OLLP Visibility Network Unification, Exact Door-to-Door Routing, and Layout Benchmarks

This module unifies the cell geometry, visibility graph, mixed-integer flow routing, Floyd–Warshall
all-pairs shortest-path computation, and evolutionary layout optimization for the Open Loop Layout
Problem (OLLP) with exact Euclidean door-to-door distances under standard Lean axioms, and
establishes the exact path-planning and centroid-suboptimality benchmark theorems.

## Main declarations

* `Papers.arxiv_2504_12792.CritVertex`, `Papers.arxiv_2504_12792.critVertexEquiv`,
  `Papers.arxiv_2504_12792.IsCritArcFeasible`,
  `Papers.arxiv_2504_12792.IsFeasibleLayout.isSegmentFeasible_of_isCritArcFeasible`, and
  `Papers.arxiv_2504_12792.walkMidpoints`: the $5n$-vertex critical-point visibility network and
  soundness of feasible critical walks as obstacle-avoiding planar polygonal paths.
* `Papers.arxiv_2504_12792.ollpEdgeWeight`, `Papers.arxiv_2504_12792.doorEDist`,
  `Papers.arxiv_2504_12792.doorDist`, `Papers.arxiv_2504_12792.ollpEObjective`,
  `Papers.arxiv_2504_12792.ollpObjective`, and `Papers.arxiv_2504_12792.ollpModelArcCost`:
  exact extended-real and real door-to-door shortest-path distances, flow-weighted OLLP objectives,
  and the Big-$M$ penalized critical-arc cost matrix.
* `Papers.arxiv_2504_12792.exists_polyPath_eq_doorDist`,
  `Papers.arxiv_2504_12792.dist_le_doorDist`,
  `Papers.arxiv_2504_12792.doorDist_eq_dist_of_isSegmentFeasible`, and
  `Papers.arxiv_2504_12792.dist_lt_doorDist_of_not_isSegmentFeasible`: polygonal attainment,
  Euclidean straight-line lower bound, unobstructed equality, and strict detour inequality for
  obstructed door pairs.
* `Papers.arxiv_2504_12792.minWalkDist_ollpModelArcCost_eq_doorDist` and
  `Papers.arxiv_2504_12792.isLeast_ollpFlowLP_eq_ollpObjective`: exact equivalence between the
  node–arc incidence flow LP with Big-$M$ obstacle penalties, `ollpObjective`, and the
  Floyd–Warshall critical-graph shortest-path evaluation.
* `Papers.arxiv_2504_12792.chromFitness`,
  `Papers.arxiv_2504_12792.chromFitness_pipeline_bounds`, and
  `Papers.arxiv_2504_12792.repaired_minlp_joint_nonvacuity`: end-to-end chromosome decoding and
  evolutionary optimization monotonicity (PSO, DE/SADE, elitist SGA), together with joint
  intended-domain non-vacuity of the repaired full MINLP on `diagCounterexampleLayout`.
* `Papers.arxiv_2504_12792.fig4_exact_l2_path_benchmark`,
  `Papers.arxiv_2504_12792.centroidObjective`, `Papers.arxiv_2504_12792.unitOffDiagFlow`,
  `Papers.arxiv_2504_12792.megoldasOptimalLayout`,
  `Papers.arxiv_2504_12792.megoldasSuboptimalLayout`, and
  `Papers.arxiv_2504_12792.megoldas_centroid_suboptimality`: exact feasible $l_2$ routing on
  `fig4Layout` and quantitative reversal between centroid-based and exact door-to-door $l_2$
  objectives (with strict hull-efficiency gap `< 1`).

## Source correspondence

* `main.tex`, and
  `Figs/megoldas.tex`: suboptimality of
  centroid-based layout objectives versus exact door-to-door Euclidean path planning.
* `Figs/L2_Distance.tex`:
  three-rectangle layout with obstructed direct door-to-door line and four-segment feasible $l_2$
  detour around intermediate cell corners.
* `main.tex`, and `\label{experimental_results}`: unification of the multi-commodity
  node–arc flow model, Floyd–Warshall door-to-door evaluation, constructive chromosome decoding,
  evolutionary metaheuristics, and hull/perimeter efficiency metrics.

## Formalization Notes

In `ollpModelArcCost`, inter-cell critical-arc costs integrate the repaired obstacle-feasibility
penalty `exactInterCellDist` from `OrientationVisibility`, avoiding the parallel-line infeasibility
and corner-to-corner diagonal zero-penalty edge cases of `\label{2cell20}`–`\label{2cell34}` in
`arXiv:2504.12792v1` while agreeing with the algebraic edge-crossing system on general-position
non-parallel layouts (`repaired_minlp_joint_nonvacuity`).
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2504_12792

/-! ### Critical-Point Visibility Network and Walk-to-Polygonal-Path Soundness -/

/-- Critical vertex type pairing a cell index in `ι` with one of its five critical nodes
(`0..3` for the four corners and `4 = nodeDoor` for the pick-up point). -/
abbrev CritVertex (ι : Type*) : Type _ := ι × Fin 5

/-- Canonical equivalence indexing the $5n$ critical vertices of an $n$-cell layout by
`Fin (n * 5)`. -/
def critVertexEquiv (n : ℕ) : CritVertex (Fin n) ≃ Fin (n * 5) := finProdFinEquiv

/-- Feasibility predicate for a directed arc `u → v` in the critical-point visibility network of
layout `L`: trivial zero-step self-arcs, intra-cell boundary/active-door arcs on the same cell, or
obstacle-free inter-cell visibility segments between distinct cells. -/
def IsCritArcFeasible {ι : Type*} (L : ι → PlacedCell) (u v : CritVertex ι) : Prop :=
  u = v ∨ (u.1 = v.1 ∧ (L u.1).intraCellAdj u.2 v.2) ∨
    (u.1 ≠ v.1 ∧ IsSegmentFeasible L ((L u.1).node u.2) ((L v.1).node v.2))

theorem isCritArcFeasible_def {ι : Type*} (L : ι → PlacedCell) (u v : CritVertex ι) :
    IsCritArcFeasible L u v ↔ u = v ∨ (u.1 = v.1 ∧ (L u.1).intraCellAdj u.2 v.2) ∨
      (u.1 ≠ v.1 ∧ IsSegmentFeasible L ((L u.1).node u.2) ((L v.1).node v.2)) := Iff.rfl

@[simp, grind =]
theorem isCritArcFeasible_iff {ι : Type*} {L : ι → PlacedCell} {u v : CritVertex ι} :
    IsCritArcFeasible L u v ↔ u = v ∨ (u.1 = v.1 ∧ (L u.1).intraCellAdj u.2 v.2) ∨
      (u.1 ≠ v.1 ∧ IsSegmentFeasible L ((L u.1).node u.2) ((L v.1).node v.2)) := Iff.rfl

/-- Reflexivity of `IsCritArcFeasible`. -/
theorem isCritArcFeasible_refl {ι : Type*} (L : ι → PlacedCell) (u : CritVertex ι) :
    IsCritArcFeasible L u u := Or.inl rfl

/-- Symmetry of `IsCritArcFeasible` in the critical-point endpoints. -/
theorem IsCritArcFeasible.symm {ι : Type*} {L : ι → PlacedCell} {u v : CritVertex ι}
    (h : IsCritArcFeasible L u v) : IsCritArcFeasible L v u := by
  rw [isCritArcFeasible_iff] at h ⊢
  rcases h with rfl | ⟨h1, hadj⟩ | ⟨hne, hseg⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨h1.symm, h1 ▸ PlacedCell.intraCellAdj_symm hadj⟩)
  · exact Or.inr (Or.inr ⟨hne.symm, hseg.symm⟩)

private lemma critNode_notMem_openRect {ι : Type*} {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) (u : CritVertex ι) (p : ι) : (L u.1).node u.2 ∉ (L p).openRect := by
  obtain ⟨hWF, hPair⟩ := isFeasibleLayout_iff.mp hL
  by_cases hup : u.1 = p
  · subst hup; exact (hWF u.1).node_notMem_openRect u.2
  · exact Set.disjoint_left.mp
      ((hWF u.1).closure_openRect ▸ (hPair hup).closure_left (L p).isOpen_openRect)
      ((hWF u.1).node_mem_closedRect u.2)

/-- In any feasible layout `L`, every feasible critical arc `IsCritArcFeasible L u v` induces an
obstacle-feasible open line segment between `(L u.1).node u.2` and `(L v.1).node v.2`. -/
theorem IsFeasibleLayout.isSegmentFeasible_of_isCritArcFeasible {ι : Type*} {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) {u v : CritVertex ι} (h : IsCritArcFeasible L u v) :
    IsSegmentFeasible L ((L u.1).node u.2) ((L v.1).node v.2) := by
  rw [isCritArcFeasible_iff] at h
  rcases h with rfl | ⟨h1, hadj⟩ | ⟨-, hseg⟩
  · rw [isSegmentFeasible_iff]; intro p
    rw [openSegment_same, Set.disjoint_singleton_left]; exact critNode_notMem_openRect hL u p
  · rcases u with ⟨iu, ku⟩; rcases v with ⟨iv, kv⟩; dsimp only at h1 hadj ⊢
    subst h1; exact isSegmentFeasible_intraCellAdj hL hadj
  · exact hseg

private lemma polyPathLength_nil (P Q : Plane) : polyPathLength P [] Q = dist P Q := rfl
private lemma polyPathLength_cons (P R : Plane) (rs : List Plane) (Q : Plane) :
    polyPathLength P (R :: rs) Q = dist P R + polyPathLength R rs Q := rfl
private lemma isPolyPathFeasible_nil {ι : Type*} (L : ι → PlacedCell) (P Q : Plane) :
    IsPolyPathFeasible L P [] Q ↔ IsSegmentFeasible L P Q := Iff.rfl
private lemma isPolyPathFeasible_cons {ι : Type*} (L : ι → PlacedCell) (P R : Plane)
    (rs : List Plane) (Q : Plane) :
    IsPolyPathFeasible L P (R :: rs) Q ↔
      IsSegmentFeasible L P R ∧ IsPolyPathFeasible L R rs Q := Iff.rfl

/-- Sequence of intermediate planar waypoints visited along a directed critical-vertex walk `W`. -/
noncomputable def walkMidpoints {ι : Type*} (L : ι → PlacedCell) :
    ∀ {u v : CritVertex ι}, DirWalk (CritVertex ι) u v → List Plane
  | _, _, DirWalk.nil _ => []
  | _, _, DirWalk.cons _ (DirWalk.nil _) => []
  | _, _, DirWalk.cons _ (DirWalk.cons w rest) =>
      (L w.1).node w.2 :: walkMidpoints L (DirWalk.cons w rest)

@[simp] theorem walkMidpoints_nil {ι : Type*} (L : ι → PlacedCell) (u : CritVertex ι) :
    walkMidpoints L (DirWalk.nil u) = [] := rfl
@[simp] theorem walkMidpoints_cons_nil {ι : Type*} (L : ι → PlacedCell) (u v : CritVertex ι) :
    walkMidpoints L (DirWalk.cons u (DirWalk.nil v)) = [] := rfl
@[simp] theorem walkMidpoints_cons_cons {ι : Type*} (L : ι → PlacedCell) (u w : CritVertex ι)
    {x z : CritVertex ι} (rest : DirWalk (CritVertex ι) x z) :
    walkMidpoints L (DirWalk.cons u (DirWalk.cons w rest)) =
      (L w.1).node w.2 :: walkMidpoints L (DirWalk.cons w rest) := rfl

/-- The polygonal path length along `walkMidpoints L W` equals the Euclidean step-sum cost of `W`.
-/
theorem polyPathLength_walkMidpoints {ι : Type*} (L : ι → PlacedCell) :
    ∀ {u v : CritVertex ι} (W : DirWalk (CritVertex ι) u v),
      polyPathLength ((L u.1).node u.2) (walkMidpoints L W) ((L v.1).node v.2) =
        W.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2))
  | _, _, DirWalk.nil _ => by
      rw [walkMidpoints_nil, polyPathLength_nil, dist_self, DirWalk.cost_nil]
  | _, _, DirWalk.cons _ (DirWalk.nil _) => by
      rw [walkMidpoints_cons_nil, polyPathLength_nil, DirWalk.cost_cons, DirWalk.cost_nil, add_zero]
  | _, _, DirWalk.cons _ (DirWalk.cons w rest) => by
      rw [walkMidpoints_cons_cons, polyPathLength_cons,
        polyPathLength_walkMidpoints L (DirWalk.cons w rest)]; rfl

/-- Walk-to-polygonal-path soundness: in any feasible layout `L`, every directed walk `W` whose
arcs satisfy `IsCritArcFeasible L` induces an obstacle-feasible polygonal path `walkMidpoints L W`
with Euclidean length equal to the walk's Euclidean edge cost. -/
theorem IsFeasibleLayout.isPolyPathFeasible_walkMidpoints {ι : Type*} {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) :
    ∀ {u v : CritVertex ι} {W : DirWalk (CritVertex ι) u v},
      W.AllEdges (IsCritArcFeasible L) →
        IsPolyPathFeasible L ((L u.1).node u.2) (walkMidpoints L W) ((L v.1).node v.2) ∧
          polyPathLength ((L u.1).node u.2) (walkMidpoints L W) ((L v.1).node v.2) =
            W.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2))
  | u, _, DirWalk.nil _, _ =>
      ⟨(isPolyPathFeasible_nil L _ _).mpr
        (hL.isSegmentFeasible_of_isCritArcFeasible (isCritArcFeasible_refl L u)),
       polyPathLength_walkMidpoints L (DirWalk.nil u)⟩
  | _, _, DirWalk.cons u (DirWalk.nil v), hW =>
      ⟨(isPolyPathFeasible_nil L _ _).mpr
        (hL.isSegmentFeasible_of_isCritArcFeasible ((DirWalk.allEdges_cons _ _ _).mp hW).1),
       polyPathLength_walkMidpoints L (DirWalk.cons u (DirWalk.nil v))⟩
  | _, _, DirWalk.cons u (DirWalk.cons w rest), hW => by
      obtain ⟨huw, hrest⟩ := (DirWalk.allEdges_cons _ _ _).mp hW
      exact ⟨(isPolyPathFeasible_cons L _ _ _ _).mpr ⟨hL.isSegmentFeasible_of_isCritArcFeasible huw,
        (hL.isPolyPathFeasible_walkMidpoints hrest).1⟩,
        polyPathLength_walkMidpoints L (DirWalk.cons u (DirWalk.cons w rest))⟩

/-! ### Exact Door-to-Door Distances, OLLP Objectives, and Unification Theorems -/

/-- Extended-nonnegative-real edge weight on the critical-point visibility network of layout `L`,
equal to the Euclidean distance on feasible critical arcs and `⊤` on infeasible arcs. -/
noncomputable def ollpEdgeWeight {ι : Type*} (L : ι → PlacedCell) (u v : CritVertex ι) : ℝ≥0∞ := by
  classical exact if IsCritArcFeasible L u v then
    ENNReal.ofReal (dist ((L u.1).node u.2) ((L v.1).node v.2)) else ⊤

theorem ollpEdgeWeight_def {ι : Type*} (L : ι → PlacedCell) (u v : CritVertex ι) :
    ollpEdgeWeight L u v = by
      classical exact if IsCritArcFeasible L u v then
        ENNReal.ofReal (dist ((L u.1).node u.2) ((L v.1).node v.2)) else ⊤ := rfl

theorem ollpEdgeWeight_of_feasible {ι : Type*} {L : ι → PlacedCell} {u v : CritVertex ι}
    (h : IsCritArcFeasible L u v) :
    ollpEdgeWeight L u v = ENNReal.ofReal (dist ((L u.1).node u.2) ((L v.1).node v.2)) := by
  classical rw [ollpEdgeWeight_def]; split_ifs; rfl

theorem ollpEdgeWeight_of_not_feasible {ι : Type*} {L : ι → PlacedCell} {u v : CritVertex ι}
    (h : ¬ IsCritArcFeasible L u v) : ollpEdgeWeight L u v = ⊤ := by
  classical rw [ollpEdgeWeight_def]; split_ifs; rfl

theorem ollpEdgeWeight_symm {ι : Type*} (L : ι → PlacedCell) (u v : CritVertex ι) :
    ollpEdgeWeight L u v = ollpEdgeWeight L v u := by
  by_cases h : IsCritArcFeasible L u v
  · rw [ollpEdgeWeight_of_feasible h, ollpEdgeWeight_of_feasible h.symm, dist_comm]
  · rw [ollpEdgeWeight_of_not_feasible h, ollpEdgeWeight_of_not_feasible fun h' ↦ h h'.symm]

/-- Exact `ℝ≥0∞` shortest critical-walk distance between the doors of cells `i` and `j`. -/
noncomputable def doorEDist {ι : Type*} (L : ι → PlacedCell) (i j : ι) : ℝ≥0∞ :=
  minWalkEDist (ollpEdgeWeight L) (i, nodeDoor) (j, nodeDoor)

theorem doorEDist_def {ι : Type*} (L : ι → PlacedCell) (i j : ι) :
    doorEDist L i j = minWalkEDist (ollpEdgeWeight L) (i, nodeDoor) (j, nodeDoor) := rfl

/-- Real-valued shortest critical-walk distance between the doors of cells `i` and `j`. -/
noncomputable def doorDist {ι : Type*} (L : ι → PlacedCell) (i j : ι) : ℝ :=
  (doorEDist L i j).toReal

theorem doorDist_def {ι : Type*} (L : ι → PlacedCell) (i j : ι) :
    doorDist L i j = (doorEDist L i j).toReal := rfl

/-- Extended-nonnegative-real flow-weighted door-to-door OLLP objective. -/
noncomputable def ollpEObjective {ι : Type*} [Fintype ι] (F : ι → ι → ℝ≥0∞)
    (L : ι → PlacedCell) : ℝ≥0∞ := ∑ i : ι, ∑ j : ι, F i j * doorEDist L i j

theorem ollpEObjective_def {ι : Type*} [Fintype ι] (F : ι → ι → ℝ≥0∞) (L : ι → PlacedCell) :
    ollpEObjective F L = ∑ i : ι, ∑ j : ι, F i j * doorEDist L i j := rfl

/-- Real-valued flow-weighted exact Euclidean door-to-door OLLP transportation objective. -/
noncomputable def ollpObjective {ι : Type*} [Fintype ι] (F : ι → ι → ℝ)
    (L : ι → PlacedCell) : ℝ := ∑ i : ι, ∑ j : ι, F i j * doorDist L i j

theorem ollpObjective_def {ι : Type*} [Fintype ι] (F : ι → ι → ℝ) (L : ι → PlacedCell) :
    ollpObjective F L = ∑ i : ι, ∑ j : ι, F i j * doorDist L i j := rfl

/-- Repaired Big-$M$ critical-arc cost matrix combining `intraCellModelDist` within each cell and
`exactInterCellDist` between distinct cells. -/
noncomputable def ollpModelArcCost {ι : Type*} (L : ι → PlacedCell) (M : ℝ)
    (u v : CritVertex ι) : ℝ := by
  classical exact if u.1 = v.1 then (L u.1).intraCellModelDist M u.2 v.2
    else exactInterCellDist L M ((L u.1).node u.2) ((L v.1).node v.2)

theorem ollpModelArcCost_def {ι : Type*} (L : ι → PlacedCell) (M : ℝ) (u v : CritVertex ι) :
    ollpModelArcCost L M u v = by
      classical exact if u.1 = v.1 then (L u.1).intraCellModelDist M u.2 v.2
        else exactInterCellDist L M ((L u.1).node u.2) ((L v.1).node v.2) := rfl

@[simp, grind =] theorem doorEDist_self {ι : Type*} (L : ι → PlacedCell) (i : ι) :
    doorEDist L i i = 0 := by rw [doorEDist_def, minWalkEDist_self]

@[simp, grind =] theorem doorDist_self {ι : Type*} (L : ι → PlacedCell) (i : ι) :
    doorDist L i i = 0 := by rw [doorDist_def, doorEDist_self, ENNReal.toReal_zero]

theorem doorDist_nonneg {ι : Type*} (L : ι → PlacedCell) (i j : ι) : 0 ≤ doorDist L i j :=
  ENNReal.toReal_nonneg

/-- Triangle inequality for `doorEDist`. -/
theorem doorEDist_triangle {ι : Type*} (L : ι → PlacedCell) (i j k : ι) :
    doorEDist L i k ≤ doorEDist L i j + doorEDist L j k :=
  minWalkEDist_triangle (ollpEdgeWeight L) (i, nodeDoor) (j, nodeDoor) (k, nodeDoor)

/-- Guarded real triangle inequality for `doorDist` when the two intermediate door distances are
finite (`≠ ⊤`). -/
theorem doorDist_triangle {ι : Type*} {L : ι → PlacedCell} {i j k : ι}
    (hij : doorEDist L i j ≠ ⊤) (hjk : doorEDist L j k ≠ ⊤) :
    doorDist L i k ≤ doorDist L i j + doorDist L j k := by
  rw [doorDist_def, doorDist_def, doorDist_def, ← ENNReal.toReal_add hij hjk]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hij, hjk⟩) (doorEDist_triangle L i j k)

private def reverseDirWalk {V : Type*} : ∀ {u v : V}, DirWalk V u v → DirWalk V v u
  | _, _, DirWalk.nil u => DirWalk.nil u
  | _, _, DirWalk.cons u rest => (reverseDirWalk rest).append (DirWalk.single _ u)

private lemma ecost_reverseDirWalk {V : Type*} {w : V → V → ℝ≥0∞} (hsym : ∀ x y, w x y = w y x) :
    ∀ {u v : V} (W : DirWalk V u v), (reverseDirWalk W).ecost w = W.ecost w
  | _, _, DirWalk.nil _ => rfl
  | _, _, DirWalk.cons u (v := y) rest => by
      change ((reverseDirWalk rest).append (DirWalk.single y u)).ecost w =
        (DirWalk.cons u rest).ecost w
      rw [DirWalk.ecost_append, DirWalk.ecost_single, DirWalk.ecost_cons,
        ecost_reverseDirWalk hsym rest, hsym y u, add_comm]

/-- Symmetry of `doorEDist`. -/
theorem doorEDist_symm {ι : Type*} (L : ι → PlacedCell) (i j : ι) :
    doorEDist L i j = doorEDist L j i := by
  have hle : ∀ a b : ι, doorEDist L a b ≤ doorEDist L b a := fun a b ↦ by
    rw [doorEDist_def, doorEDist_def, minWalkEDist_def]
    exact le_iInf fun W ↦ ecost_reverseDirWalk (ollpEdgeWeight_symm L) W ▸
      minWalkEDist_le_ecost (ollpEdgeWeight L) (reverseDirWalk W)
  exact le_antisymm (hle i j) (hle j i)

/-- Symmetry of `doorDist`. -/
theorem doorDist_symm {ι : Type*} (L : ι → PlacedCell) (i j : ι) :
    doorDist L i j = doorDist L j i := by rw [doorDist_def, doorDist_def, doorEDist_symm]

private lemma ecost_ollpEdgeWeight_of_allEdges {ι : Type*} (L : ι → PlacedCell) :
    ∀ {u v : CritVertex ι} {W : DirWalk (CritVertex ι) u v},
      W.AllEdges (IsCritArcFeasible L) →
        W.ecost (ollpEdgeWeight L) =
          ENNReal.ofReal (W.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2)))
  | _, _, DirWalk.nil _, _ => by rw [DirWalk.ecost_nil, DirWalk.cost_nil, ENNReal.ofReal_zero]
  | _, _, DirWalk.cons _ rest, hW => by
      obtain ⟨hu, hr⟩ := (DirWalk.allEdges_cons _ _ _).mp hW
      rw [DirWalk.ecost_cons, DirWalk.cost_cons, ollpEdgeWeight_of_feasible hu,
        ecost_ollpEdgeWeight_of_allEdges L hr,
        ENNReal.ofReal_add dist_nonneg (DirWalk.cost_nonneg (fun _ _ ↦ dist_nonneg) rest)]

private lemma allEdges_of_ecost_ollpEdgeWeight_ne_top {ι : Type*} (L : ι → PlacedCell) :
    ∀ {u v : CritVertex ι} {W : DirWalk (CritVertex ι) u v},
      W.ecost (ollpEdgeWeight L) ≠ ⊤ → W.AllEdges (IsCritArcFeasible L)
  | _, _, DirWalk.nil _, _ => trivial
  | _, _, DirWalk.cons _ rest, hne => by
      rw [DirWalk.ecost_cons, ENNReal.add_ne_top] at hne
      exact (DirWalk.allEdges_cons _ _ _).mpr
        ⟨by by_contra hi; exact hne.1 (ollpEdgeWeight_of_not_feasible hi),
         allEdges_of_ecost_ollpEdgeWeight_ne_top L hne.2⟩

/-- Every feasible critical walk from `(i, nodeDoor)` to `(j, nodeDoor)` upper-bounds `doorEDist`,
certifies `doorEDist L i j ≠ ⊤`, and upper-bounds `doorDist L i j`. -/
theorem doorDist_le_of_critWalk {ι : Type*} {L : ι → PlacedCell} {i j : ι}
    {W : DirWalk (CritVertex ι) (i, nodeDoor) (j, nodeDoor)}
    (hW : W.AllEdges (IsCritArcFeasible L)) :
    doorEDist L i j ≠ ⊤ ∧
      doorDist L i j ≤ W.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2)) := by
  have hle : doorEDist L i j ≤
      ENNReal.ofReal (W.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2))) := by
    rw [doorEDist_def, ← ecost_ollpEdgeWeight_of_allEdges L hW]
    exact minWalkEDist_le_ecost (ollpEdgeWeight L) W
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, doorDist_def L i j ▸
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (DirWalk.cost_nonneg (fun _ _ ↦ dist_nonneg) W))⟩

private lemma dist_le_polyPathLength (P : Plane) (mids : List Plane) (Q : Plane) :
    dist P Q ≤ polyPathLength P mids Q := by
  induction mids generalizing P with
  | nil => rw [polyPathLength_nil]
  | cons R _ ih =>
      rw [polyPathLength_cons]
      exact (dist_triangle P R Q).trans (add_le_add_right (ih R) _)

private lemma ofReal_dist_le_doorEDist {ι : Type*} (L : ι → PlacedCell) (i j : ι) :
    ENNReal.ofReal (dist (L i).door (L j).door) ≤ doorEDist L i j := by
  rw [doorEDist_def, minWalkEDist_def]; refine le_iInf fun W ↦ ?_
  by_cases hfin : W.ecost (ollpEdgeWeight L) = ⊤
  · rw [hfin]; exact le_top
  · rw [ecost_ollpEdgeWeight_of_allEdges L (allEdges_of_ecost_ollpEdgeWeight_ne_top L hfin)]
    exact ENNReal.ofReal_le_ofReal (polyPathLength_walkMidpoints L W ▸
      dist_le_polyPathLength (L i).door (walkMidpoints L W) (L j).door)

/-- Euclidean lower bound: whenever `doorEDist L i j ≠ ⊤`, the straight-line Euclidean distance
between `(L i).door` and `(L j).door` is at most `doorDist L i j`. -/
theorem dist_le_doorDist {ι : Type*} {L : ι → PlacedCell} {i j : ι}
    (hfin : doorEDist L i j ≠ ⊤) : dist (L i).door (L j).door ≤ doorDist L i j := by
  rw [doorDist_def, ← ENNReal.toReal_ofReal (dist_nonneg (x := (L i).door) (y := (L j).door))]
  exact ENNReal.toReal_mono hfin (ofReal_dist_le_doorEDist L i j)

/-- Unobstructed door-to-door equality: when the open segment between `(L i).door` and `(L j).door`
is obstacle-feasible, `doorEDist` and `doorDist` equal the straight-line Euclidean distance. -/
theorem doorEDist_eq_of_isSegmentFeasible {ι : Type*} {L : ι → PlacedCell} {i j : ι}
    (hseg : IsSegmentFeasible L (L i).door (L j).door) :
    doorEDist L i j = ENNReal.ofReal (dist (L i).door (L j).door) ∧
      doorEDist L i j ≠ ⊤ ∧ doorDist L i j = dist (L i).door (L j).door := by
  have harc : IsCritArcFeasible L (i, nodeDoor) (j, nodeDoor) := by
    by_cases hij : i = j
    · exact hij ▸ isCritArcFeasible_refl L (i, nodeDoor)
    · exact isCritArcFeasible_iff.mpr (Or.inr (Or.inr ⟨hij, hseg⟩))
  have heq : doorEDist L i j = ENNReal.ofReal (dist (L i).door (L j).door) :=
    le_antisymm (doorEDist_def L i j ▸ (minWalkEDist_le_edge (ollpEdgeWeight L) _ _).trans_eq
      (ollpEdgeWeight_of_feasible harc)) (ofReal_dist_le_doorEDist L i j)
  exact ⟨heq, heq ▸ ENNReal.ofReal_ne_top,
    by rw [doorDist_def, heq, ENNReal.toReal_ofReal dist_nonneg]⟩

/-- Real-valued unobstructed door-to-door distance equality. -/
theorem doorDist_eq_dist_of_isSegmentFeasible {ι : Type*} {L : ι → PlacedCell} {i j : ι}
    (hseg : IsSegmentFeasible L (L i).door (L j).door) :
    doorDist L i j = dist (L i).door (L j).door := (doorEDist_eq_of_isSegmentFeasible hseg).2.2

/-- Polygonal attainment of `doorDist`: on a finite feasible layout `L`, whenever
`doorEDist L i j ≠ ⊤`, there exists an obstacle-feasible polygonal path from `(L i).door` to
`(L j).door` whose Euclidean length equals `doorDist L i j`. -/
theorem exists_polyPath_eq_doorDist {ι : Type*} [Finite ι] {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) {i j : ι} (hfin : doorEDist L i j ≠ ⊤) :
    ∃ mids : List Plane, IsPolyPathFeasible L (L i).door mids (L j).door ∧
      polyPathLength (L i).door mids (L j).door = doorDist L i j := by
  let _ := Fintype.ofFinite ι
  obtain ⟨W, -, hW_eq⟩ :=
    exists_dirWalk_ecost_eq_minWalkEDist (ollpEdgeWeight L) (i, nodeDoor) (j, nodeDoor)
  have hW_edges := allEdges_of_ecost_ollpEdgeWeight_ne_top L (by rwa [hW_eq, ← doorEDist_def])
  obtain ⟨hpoly, hlen⟩ := hL.isPolyPathFeasible_walkMidpoints hW_edges
  exact ⟨walkMidpoints L W, hpoly, by
    rw [hlen, doorDist_def, doorEDist_def, ← hW_eq, ecost_ollpEdgeWeight_of_allEdges L hW_edges,
      ENNReal.toReal_ofReal (DirWalk.cost_nonneg (fun _ _ ↦ dist_nonneg) W)]⟩

/-- Strict detour inequality: on a finite feasible layout `L`, if `doorEDist L i j ≠ ⊤` and the
direct open segment between `(L i).door` and `(L j).door` is obstructed, then
`dist (L i).door (L j).door < doorDist L i j`. -/
theorem dist_lt_doorDist_of_not_isSegmentFeasible {ι : Type*} [Finite ι] {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) {i j : ι} (hfin : doorEDist L i j ≠ ⊤)
    (hnseg : ¬ IsSegmentFeasible L (L i).door (L j).door) :
    dist (L i).door (L j).door < doorDist L i j := by
  obtain ⟨mids, hpoly, hlen⟩ := exists_polyPath_eq_doorDist hL hfin
  exact hlen ▸ dist_lt_polyPathLength_of_not_isSegmentFeasible hnseg hpoly

private lemma ollpModelArcCost_eq_dist_of_feasible {ι : Type*} {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) (M : ℝ) {u v : CritVertex ι} (h : IsCritArcFeasible L u v) :
    ollpModelArcCost L M u v = dist ((L u.1).node u.2) ((L v.1).node v.2) := by
  classical
  have hWF := (isFeasibleLayout_iff.mp hL).1
  rw [ollpModelArcCost_def]; rw [isCritArcFeasible_iff] at h
  rcases h with rfl | ⟨h1, hadj⟩ | ⟨hne, hseg⟩
  · split_ifs with heq
    · rw [PlacedCell.intraCellModelDist_self, dist_self]
    · exact absurd rfl heq
  · split_ifs
    rw [(hWF u.1).intraCellModelDist_eq_dist_of_adj M hadj, h1]
  · split_ifs with heq
    · exact absurd heq hne
    · exact exactInterCellDist_of_feasible hseg

private lemma le_ollpModelArcCost_of_not_feasible {ι : Type*} {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) (M : ℝ) {u v : CritVertex ι} (h : ¬ IsCritArcFeasible L u v) :
    M ≤ ollpModelArcCost L M u v := by
  classical
  have hWF := (isFeasibleLayout_iff.mp hL).1
  rw [ollpModelArcCost_def]; rw [isCritArcFeasible_iff] at h
  split_ifs with h1
  · rw [(hWF u.1).intraCellModelDist_eq_M_of_not_adj M (fun h2 ↦ h (Or.inl (Prod.ext h1 h2)))
      (fun hadj ↦ h (Or.inr (Or.inl ⟨h1, hadj⟩)))]
  · exact le_exactInterCellDist_of_not_feasible fun hseg ↦ h (Or.inr (Or.inr ⟨h1, hseg⟩))

/-- Big-$M$ critical-graph shortest-walk unification: on a finite feasible layout `L`, whenever
doors `i` and `j` are connected by a feasible critical walk of Euclidean cost strictly below `M`,
`doorEDist L i j ≠ ⊤` and `minWalkDist (ollpModelArcCost L M) (i, nodeDoor) (j, nodeDoor)` equals
`doorDist L i j`. -/
theorem minWalkDist_ollpModelArcCost_eq_doorDist {ι : Type*} [Fintype ι] {L : ι → PlacedCell}
    (hL : IsFeasibleLayout L) {M : ℝ} {i j : ι}
    (hreach : ∃ W : DirWalk (CritVertex ι) (i, nodeDoor) (j, nodeDoor),
      W.AllEdges (IsCritArcFeasible L) ∧
        W.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2)) < M) :
    doorEDist L i j ≠ ⊤ ∧
      minWalkDist (ollpModelArcCost L M) (i, nodeDoor) (j, nodeDoor) = doorDist L i j := by
  obtain ⟨-, hofReal⟩ := minWalkDist_eq_of_bigM_penalty (feas := IsCritArcFeasible L)
    (d₀ := fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2))
    (d := ollpModelArcCost L M) (M := M) (fun _ _ ↦ dist_nonneg)
    (fun _ _ hxy ↦ ollpModelArcCost_eq_dist_of_feasible hL M hxy)
    (fun _ _ hxy ↦ le_ollpModelArcCost_of_not_feasible hL M hxy) hreach
  have heq : ENNReal.ofReal (minWalkDist (ollpModelArcCost L M) (i, nodeDoor) (j, nodeDoor)) =
      doorEDist L i j := hofReal
  obtain ⟨W₀, -, hW₀_lt⟩ := hreach
  have hM_nn : 0 ≤ M := (DirWalk.cost_nonneg (fun _ _ ↦ dist_nonneg) W₀).trans hW₀_lt.le
  have hd_nn : ∀ x y : CritVertex ι, 0 ≤ ollpModelArcCost L M x y := fun x y ↦ by
    by_cases hxy : IsCritArcFeasible L x y
    · exact ollpModelArcCost_eq_dist_of_feasible hL M hxy ▸ dist_nonneg
    · exact hM_nn.trans (le_ollpModelArcCost_of_not_feasible hL M hxy)
  exact ⟨heq ▸ ENNReal.ofReal_ne_top,
    by rw [doorDist_def, ← heq, ENNReal.toReal_ofReal (minWalkDist_nonneg hd_nn _ _)]⟩

/-- Floyd–Warshall evaluation of `doorEDist` on an $n$-cell layout via `critVertexEquiv n`. -/
theorem floydWarshall_ollpEdgeWeight_eq_doorEDist {n : ℕ} (L : Fin n → PlacedCell)
    (i j : Fin n) :
    floydWarshallEquiv (critVertexEquiv n) (ollpEdgeWeight L) (i, nodeDoor) (j, nodeDoor) =
      doorEDist L i j := by rw [floydWarshallEquiv_eq_minWalkEDist, doorEDist_def]

/-- Exact unification of the multi-commodity node–arc incidence flow LP, `ollpObjective`, and
Floyd–Warshall all-pairs shortest-path evaluation on any feasible $n$-cell layout `L` whose
pairwise shortest feasible door walks have Euclidean length strictly below `M`. -/
theorem isLeast_ollpFlowLP_eq_ollpObjective {n : ℕ} {L : Fin n → PlacedCell}
    (hL : IsFeasibleLayout L) {F : Fin n → Fin n → ℝ} (hF : ∀ i j, 0 ≤ F i j) {M : ℝ}
    (hreach : ∀ i j : Fin n, ∃ W : DirWalk (CritVertex (Fin n)) (i, nodeDoor) (j, nodeDoor),
      W.AllEdges (IsCritArcFeasible L) ∧
        W.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2)) < M) :
    (∀ i j : Fin n, doorEDist L i j ≠ ⊤) ∧
      IsLeast {val : ℝ | ∃ g : Fin n → Fin n → CritVertex (Fin n) → CritVertex (Fin n) → ℝ,
        (∀ i j, IsFeasibleArcFlow (i, nodeDoor) (j, nodeDoor) (g i j)) ∧
          val = ∑ i : Fin n, ∑ j : Fin n, F i j * arcFlowCost (ollpModelArcCost L M) (g i j)}
        (ollpObjective F L) ∧
      ollpObjective F L = ∑ i : Fin n, ∑ j : Fin n, F i j *
        (floydWarshallEquiv (critVertexEquiv n) (ollpEdgeWeight L)
          (i, nodeDoor) (j, nodeDoor)).toReal := by
  have hpair := fun i j ↦ minWalkDist_ollpModelArcCost_eq_doorDist hL (hreach i j)
  have hd_nn : ∀ x y : CritVertex (Fin n), 0 ≤ ollpModelArcCost L M x y := fun x y ↦ by
    obtain ⟨W₀, -, hW₀_lt⟩ := hreach x.1 x.1
    have hM_nn : 0 ≤ M := (DirWalk.cost_nonneg (fun _ _ ↦ dist_nonneg) W₀).trans hW₀_lt.le
    by_cases hxy : IsCritArcFeasible L x y
    · exact ollpModelArcCost_eq_dist_of_feasible hL M hxy ▸ dist_nonneg
    · exact hM_nn.trans (le_ollpModelArcCost_of_not_feasible hL M hxy)
  have hleast := isLeast_weightedFlowObjective (doorOf := fun i : Fin n ↦ (i, nodeDoor)) hd_nn hF
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n,
      F i j * minWalkDist (ollpModelArcCost L M) (i, nodeDoor) (j, nodeDoor)) =
      ollpObjective F L := by
    rw [ollpObjective_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [(hpair i j).2]
  refine ⟨fun i j ↦ (hpair i j).1, hsum_eq ▸ hleast, ?_⟩
  rw [ollpObjective_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [floydWarshall_ollpEdgeWeight_eq_doorEDist, doorDist_def]

/-! ### End-to-End Chromosome Decoding and Evolutionary Optimization Pipeline -/

/-- Exact OLLP chromosome fitness evaluating `ollpObjective F` on the constructively decoded
non-overlapping layout `decodeChromosome s t δ (Chromosome.vecEquiv n x)`. -/
noncomputable def chromFitness {n : ℕ} (F : Fin n → Fin n → ℝ) (s t : Fin n → ℝ) (δ : ℝ)
    (x : Fin (3 * n) → ℝ) : ℝ :=
  ollpObjective F (decodeChromosome s t δ (Chromosome.vecEquiv n x))

theorem chromFitness_def {n : ℕ} (F : Fin n → Fin n → ℝ) (s t : Fin n → ℝ) (δ : ℝ)
    (x : Fin (3 * n) → ℝ) : chromFitness F s t δ x =
      ollpObjective F (decodeChromosome s t δ (Chromosome.vecEquiv n x)) := rfl

/-- End-to-end chromosome decoding and evolutionary optimization pipeline: for `n + 1` cells with
positive dimensions `s, t > 0`, step `δ > 0`, and nonnegative flows `F ≥ 0`, every search vector
decodes to a feasible layout with `0 < hullEfficiency ≤ 1`, isoperimetric perimeter efficiency
bounds, and nonnegative `chromFitness`, while PSO, DE/SADE, and elitist SGA trajectories produce
monotonically non-increasing best exact door-to-door transportation costs across generations. -/
theorem chromFitness_pipeline_bounds {n N : ℕ} [NeZero N]
    {F : Fin (n + 1) → Fin (n + 1) → ℝ} (hF : ∀ i j, 0 ≤ F i j)
    {s t : Fin (n + 1) → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) {δ : ℝ} (hδ : 0 < δ) :
    (∀ x : Fin (3 * (n + 1)) → ℝ,
      let L := decodeChromosome s t δ (Chromosome.vecEquiv (n + 1) x)
      IsFeasibleLayout L ∧ (0 < hullEfficiency L ∧ hullEfficiency L ≤ 1) ∧
        (0 < perimeterEfficiency L ∧ 4 / Real.sqrt (occupiedArea L) ≤ perimeterEfficiency L) ∧
        0 ≤ chromFitness F s t δ x ∧
        ((∀ i j, doorEDist L i j ≠ ⊤) →
          ∑ i, ∑ j, F i j * dist (L i).door (L j).door ≤ chromFitness F s t δ x)) ∧
    (∀ (w c₁ c₂ : ℝ) (r₁ r₂ : ℕ → Fin N → ℝ) (init : PSOState N (3 * (n + 1))),
      Antitone (fun g ↦
        chromFitness F s t δ ((psoIter (chromFitness F s t δ) w c₁ c₂ r₁ r₂ init g).gbest))) ∧
    (∀ (F_seq CR_seq : ℕ → Fin N → ℝ) (donors : ℕ → Fin N → Fin 3 → Fin N)
        (jRand : ℕ → Fin N → Fin (3 * (n + 1))) (rand : ℕ → Fin N → Fin (3 * (n + 1)) → ℝ)
        (pop₀ : Fin N → Fin (3 * (n + 1)) → ℝ),
      Antitone (fun g ↦ popBestFitness (chromFitness F s t δ)
        (sadeTrajectory (chromFitness F s t δ) F_seq CR_seq donors jRand rand pop₀ g))) ∧
    (∀ (p_c p_m : ℝ) (tour₁ tour₂ : ℕ → Fin N → Fin N × Fin N)
        (rCross rMut uMut : ℕ → Fin N → Fin (3 * (n + 1)) → ℝ)
        (pop₀ : Fin N → Fin (3 * (n + 1)) → ℝ),
      Antitone (fun g ↦ popBestFitness (chromFitness F s t δ)
        (sgaElitistTrajectory (chromFitness F s t δ)
          p_c p_m tour₁ tour₂ rCross rMut uMut pop₀ g))) := by
  refine ⟨fun x ↦ ?_,
    fun w c₁ c₂ r₁ r₂ init ↦ antitone_f_gbest_psoIter (chromFitness F s t δ) w c₁ c₂ r₁ r₂ init,
    fun F_seq CR_seq donors jRand rand pop₀ ↦ antitone_popBestFitness_sadeTrajectory
      (chromFitness F s t δ) F_seq CR_seq donors jRand rand pop₀,
    fun p_c p_m tour₁ tour₂ rCross rMut uMut pop₀ ↦ antitone_popBestFitness_sgaElitistTrajectory
      (chromFitness F s t δ) p_c p_m tour₁ tour₂ rCross rMut uMut pop₀⟩
  let L := decodeChromosome s t δ (Chromosome.vecEquiv (n + 1) x)
  have hL := isFeasibleLayout_decodeChromosome hs ht hδ (Chromosome.vecEquiv (n + 1) x)
  refine ⟨hL, hL.hullEfficiency_bounds,
    ⟨hL.perimeterEfficiency_pos.2, hL.four_div_sqrt_occupiedArea_le_perimeterEfficiency⟩,
    ?_, fun hfin ↦ ?_⟩
  · rw [chromFitness_def, ollpObjective_def]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hF i j) (doorDist_nonneg L i j)
  · rw [chromFitness_def, ollpObjective_def]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (dist_le_doorDist (hfin i j)) (hF i j)

/-! ### Geometry Helpers for Concrete Multi-Cell Benchmarks -/

/-- Unit off-diagonal inter-cell flow matrix (`1` for `i ≠ j` and `0` on the diagonal). -/
def unitOffDiagFlow {ι : Type*} [DecidableEq ι] (i j : ι) : ℝ := if i = j then 0 else 1

theorem unitOffDiagFlow_def {ι : Type*} [DecidableEq ι] (i j : ι) :
    unitOffDiagFlow i j = if i = j then 0 else 1 := rfl

theorem unitOffDiagFlow_nonneg {ι : Type*} [DecidableEq ι] (i j : ι) : 0 ≤ unitOffDiagFlow i j := by
  rw [unitOffDiagFlow_def]; split_ifs <;> norm_num

/-- Centroid-based flow-weighted Euclidean layout objective approximating each cell by its center.
-/
noncomputable def centroidObjective {ι : Type*} [Fintype ι] (F : ι → ι → ℝ)
    (L : ι → PlacedCell) : ℝ := ∑ i : ι, ∑ j : ι, F i j * dist (L i).center (L j).center

theorem centroidObjective_def {ι : Type*} [Fintype ι] (F : ι → ι → ℝ) (L : ι → PlacedCell) :
    centroidObjective F L = ∑ i : ι, ∑ j : ι, F i j * dist (L i).center (L j).center := rfl

private lemma sum_unitOffDiagFlow_fin3 {d : Fin 3 → Fin 3 → ℝ} (hsym : ∀ i j, d i j = d j i) :
    (∑ i : Fin 3, ∑ j : Fin 3, unitOffDiagFlow i j * d i j) = 2 * (d 0 1 + d 0 2 + d 1 2) := by
  simp only [Fin.sum_univ_three, unitOffDiagFlow_def]
  have h10 := hsym 1 0; have h20 := hsym 2 0; have h21 := hsym 2 1
  norm_num [Fin.ext_iff, h10, h20, h21]; ring

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2]

private lemma pairwise_fin3 {R : Fin 3 → Fin 3 → Prop} (hsym : ∀ {i j}, R i j → R j i)
    (h01 : R 0 1) (h02 : R 0 2) (h12 : R 1 2) : Pairwise R :=
  forall_fin3 (forall_fin3 (fun h ↦ absurd rfl h) (fun _ ↦ h01) (fun _ ↦ h02))
    (forall_fin3 (fun _ ↦ hsym h01) (fun h ↦ absurd rfl h) (fun _ ↦ h12))
    (forall_fin3 (fun _ ↦ hsym h02) (fun _ ↦ hsym h12) (fun h ↦ absurd rfl h))

private lemma disjoint_openSegment_openRect_of_sep {c : PlacedCell} {P Q : Plane}
    (h : (P 0 ≤ c.xMin ∧ Q 0 ≤ c.xMin) ∨ (c.xMax ≤ P 0 ∧ c.xMax ≤ Q 0) ∨
      (P 1 ≤ c.yMin ∧ Q 1 ≤ c.yMin) ∨ (c.yMax ≤ P 1 ∧ c.yMax ≤ Q 1)) :
    Disjoint (openSegment ℝ P Q) c.openRect := by
  rw [Set.disjoint_left]; intro X hX ho
  rw [openSegment_eq_image] at hX; rcases hX with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [PlacedCell.mem_openRect_iff] at ho
  have hx : ((1 - t) • P + t • Q) 0 = (1 - t) * P 0 + t * Q 0 := rfl
  have hy : ((1 - t) • P + t • Q) 1 = (1 - t) * P 1 + t * Q 1 := rfl
  rw [hx, hy] at ho
  rcases h with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;>
    nlinarith [ho.1.1, ho.1.2, ho.2.1, ho.2.2]

private lemma disjoint_closedRect_of_sep {c₁ c₂ : PlacedCell}
    (h : c₁.xMax < c₂.xMin ∨ c₂.xMax < c₁.xMin ∨ c₁.yMax < c₂.yMin ∨ c₂.yMax < c₁.yMin) :
    Disjoint c₁.closedRect c₂.closedRect := by
  rw [Set.disjoint_left]; intro p hp1 hp2
  rw [PlacedCell.mem_closedRect_iff] at hp1 hp2
  rcases h with h1 | h2 | h3 | h4 <;>
    linarith [hp1.1.1, hp1.1.2, hp1.2.1, hp1.2.2, hp2.1.1, hp2.1.2, hp2.2.1, hp2.2.2]

private lemma orientVertFlag_qRight : orientVertFlag qRight = 1 := by
  change (if (1 : Fin 4) = 1 ∨ (1 : Fin 4) = 3 then (1 : ℝ) else 0) = 1; norm_num

private lemma orientVertFlag_qLeft : orientVertFlag qLeft = 1 := by
  change (if (3 : Fin 4) = 1 ∨ (3 : Fin 4) = 3 then (1 : ℝ) else 0) = 1; norm_num

private lemma orientVertFlag_qTop : orientVertFlag qTop = 0 := rfl

private lemma orientVertFlag_qBottom : orientVertFlag qBottom = 0 := rfl

private lemma cell_bounds_and_nodes (c : PlacedCell) {w h x0 x1 y0 y1 dx dy : ℝ}
    (hw : (1 - c.z) * c.t + c.z * c.s = w) (hh : (1 - c.z) * c.s + c.z * c.t = h)
    (hx0 : c.a - w / 2 = x0) (hx1 : c.a + w / 2 = x1)
    (hy0 : c.b - h / 2 = y0) (hy1 : c.b + h / 2 = y1)
    (hdx : c.a + (c.lam qRight - c.lam qLeft) * (c.s / 2) = dx)
    (hdy : c.b + (c.lam qTop - c.lam qBottom) * (c.s / 2) = dy) :
    c.width = w ∧ c.height = h ∧
      c.xMin = x0 ∧ c.xMax = x1 ∧ c.yMin = y0 ∧ c.yMax = y1 ∧
      c.center = pt c.a c.b ∧ c.door = pt dx dy ∧
      c.node nodeUL = pt x0 y1 ∧ c.node nodeUR = pt x1 y1 := by
  have hw' : c.width = w := hw
  have hh' : c.height = h := hh
  refine ⟨hw', hh',
    by change c.a - c.width / 2 = x0; rw [hw', hx0],
    by change c.a + c.width / 2 = x1; rw [hw', hx1],
    by change c.b - c.height / 2 = y0; rw [hh', hy0],
    by change c.b + c.height / 2 = y1; rw [hh', hy1],
    rfl, plane_ext hdx hdy, ?_, ?_⟩
  · apply plane_ext
    · change c.a - (1 - c.z) / 2 * c.t - c.z / 2 * c.s = x0
      linarith
    · change c.b + (1 - c.z) / 2 * c.s + c.z / 2 * c.t = y1
      linarith
  · apply plane_ext
    · change c.a + (1 - c.z) / 2 * c.t + c.z / 2 * c.s = x1
      linarith
    · change c.b + (1 - c.z) / 2 * c.s + c.z / 2 * c.t = y1
      linarith

private lemma vert_qRight_bounds (c : PlacedCell) {x0 x1 y0 y1 : ℝ}
    (hz : c.z = orientVertFlag qRight) (hlam : c.lam = orientVec qRight)
    (hx0 : c.a - c.s / 2 = x0) (hx1 : c.a + c.s / 2 = x1)
    (hy0 : c.b - c.t / 2 = y0) (hy1 : c.b + c.t / 2 = y1) :
    c.width = c.s ∧ c.height = c.t ∧
      c.xMin = x0 ∧ c.xMax = x1 ∧ c.yMin = y0 ∧ c.yMax = y1 ∧
      c.center = pt c.a c.b ∧ c.door = pt x1 c.b ∧
      c.node nodeUL = pt x0 y1 ∧ c.node nodeUR = pt x1 y1 ∧
      c.intraCellAdj nodeDoor nodeUR ∧ c.intraCellAdj nodeUR nodeDoor := by
  have hR : c.lam qRight = 1 := by rw [hlam]; rfl
  have hL : c.lam qLeft = 0 := by rw [hlam]; rfl
  have hT : c.lam qTop = 0 := by rw [hlam]; rfl
  have hB : c.lam qBottom = 0 := by rw [hlam]; rfl
  obtain ⟨hw, hh, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    cell_bounds_and_nodes c (dx := x1) (dy := c.b)
      (by rw [hz, orientVertFlag_qRight]; ring) (by rw [hz, orientVertFlag_qRight]; ring)
      hx0 hx1 hy0 hy1 (by rw [hR, hL]; linarith) (by rw [hT, hB]; ring)
  exact ⟨hw, hh, h1, h2, h3, h4, h5, h6, h7, h8,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 1, rfl, Or.inl hR⟩)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 1, rfl, Or.inl hR⟩))))⟩

private lemma vert_qLeft_bounds (c : PlacedCell) {x0 x1 y0 y1 : ℝ}
    (hz : c.z = orientVertFlag qLeft) (hlam : c.lam = orientVec qLeft)
    (hx0 : c.a - c.s / 2 = x0) (hx1 : c.a + c.s / 2 = x1)
    (hy0 : c.b - c.t / 2 = y0) (hy1 : c.b + c.t / 2 = y1) :
    c.width = c.s ∧ c.height = c.t ∧
      c.xMin = x0 ∧ c.xMax = x1 ∧ c.yMin = y0 ∧ c.yMax = y1 ∧
      c.center = pt c.a c.b ∧ c.door = pt x0 c.b ∧
      c.node nodeUL = pt x0 y1 ∧ c.node nodeUR = pt x1 y1 ∧
      c.intraCellAdj nodeDoor nodeUL ∧ c.intraCellAdj nodeUL nodeDoor := by
  have hR : c.lam qRight = 0 := by rw [hlam]; rfl
  have hL : c.lam qLeft = 1 := by rw [hlam]; rfl
  have hT : c.lam qTop = 0 := by rw [hlam]; rfl
  have hB : c.lam qBottom = 0 := by rw [hlam]; rfl
  obtain ⟨hw, hh, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    cell_bounds_and_nodes c (dx := x0) (dy := c.b)
      (by rw [hz, orientVertFlag_qLeft]; ring) (by rw [hz, orientVertFlag_qLeft]; ring)
      hx0 hx1 hy0 hy1 (by rw [hR, hL]; linarith) (by rw [hT, hB]; ring)
  exact ⟨hw, hh, h1, h2, h3, h4, h5, h6, h7, h8,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 0, rfl, Or.inr hL⟩)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 0, rfl, Or.inr hL⟩))))⟩

private lemma horiz_qTop_bounds (c : PlacedCell) {x0 x1 y0 y1 : ℝ}
    (hz : c.z = orientVertFlag qTop) (hlam : c.lam = orientVec qTop)
    (hx0 : c.a - c.t / 2 = x0) (hx1 : c.a + c.t / 2 = x1)
    (hy0 : c.b - c.s / 2 = y0) (hy1 : c.b + c.s / 2 = y1) :
    c.width = c.t ∧ c.height = c.s ∧
      c.xMin = x0 ∧ c.xMax = x1 ∧ c.yMin = y0 ∧ c.yMax = y1 ∧
      c.center = pt c.a c.b ∧ c.door = pt c.a y1 := by
  have hR : c.lam qRight = 0 := by rw [hlam]; rfl
  have hL : c.lam qLeft = 0 := by rw [hlam]; rfl
  have hT : c.lam qTop = 1 := by rw [hlam]; rfl
  have hB : c.lam qBottom = 0 := by rw [hlam]; rfl
  obtain ⟨hw, hh, h1, h2, h3, h4, h5, h6, -, -⟩ :=
    cell_bounds_and_nodes c (dx := c.a) (dy := y1)
      (by rw [hz, orientVertFlag_qTop]; ring) (by rw [hz, orientVertFlag_qTop]; ring)
      hx0 hx1 hy0 hy1 (by rw [hR, hL]; ring) (by rw [hT, hB]; linarith)
  exact ⟨hw, hh, h1, h2, h3, h4, h5, h6⟩

private lemma intraCellAdj_nodeUL_nodeUR (c : PlacedCell) : c.intraCellAdj nodeUL nodeUR :=
  Or.inl ⟨rfl, Or.inl rfl⟩

private lemma doorEDist_ne_top_fin3_of_adj {L : Fin 3 → PlacedCell}
    (h01 : doorEDist L 0 1 ≠ ⊤) (h12 : doorEDist L 1 2 ≠ ⊤) :
    ∀ i j : Fin 3, doorEDist L i j ≠ ⊤ := by
  have h10 : doorEDist L 1 0 ≠ ⊤ := doorEDist_symm L 0 1 ▸ h01
  have h21 : doorEDist L 2 1 ≠ ⊤ := doorEDist_symm L 1 2 ▸ h12
  have h02 : doorEDist L 0 2 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h01, h12⟩) (doorEDist_triangle L 0 1 2)
  have h20 : doorEDist L 2 0 ≠ ⊤ := doorEDist_symm L 0 2 ▸ h02
  exact forall_fin3 (forall_fin3 (by simp) h01 h02) (forall_fin3 h10 (by simp) h12)
    (forall_fin3 h20 h21 (by simp))

private lemma allEdges_reverseDirWalk {V : Type*} {P : V → V → Prop}
    (hsym : ∀ {x y}, P x y → P y x) :
    ∀ {u v : V} {W : DirWalk V u v}, W.AllEdges P → (reverseDirWalk W).AllEdges P
  | _, _, DirWalk.nil _, _ => trivial
  | _, _, DirWalk.cons u (v := y) rest, hW => by
      obtain ⟨huy, hr⟩ := (DirWalk.allEdges_cons P u rest).mp hW
      change ((reverseDirWalk rest).append (DirWalk.single y u)).AllEdges P
      rw [DirWalk.allEdges_append, DirWalk.allEdges_single]
      exact ⟨allEdges_reverseDirWalk hsym hr, hsym huy⟩

private lemma cost_reverseDirWalk {V : Type*} {d : V → V → ℝ} (hsym : ∀ x y, d x y = d y x) :
    ∀ {u v : V} (W : DirWalk V u v), (reverseDirWalk W).cost d = W.cost d
  | _, _, DirWalk.nil _ => rfl
  | _, _, DirWalk.cons u (v := y) rest => by
      change ((reverseDirWalk rest).append (DirWalk.single y u)).cost d =
        (DirWalk.cons u rest).cost d
      rw [DirWalk.cost_append, DirWalk.cost_single, DirWalk.cost_cons,
        cost_reverseDirWalk hsym rest, hsym y u, add_comm]

private lemma reach_fin3_of_two_walks {L : Fin 3 → PlacedCell} {M : ℝ} (hM : 0 < M)
    {W02 : DirWalk (CritVertex (Fin 3)) (0, nodeDoor) (2, nodeDoor)}
    {W21 : DirWalk (CritVertex (Fin 3)) (2, nodeDoor) (1, nodeDoor)}
    (hW02 : W02.AllEdges (IsCritArcFeasible L))
    (hW21 : W21.AllEdges (IsCritArcFeasible L))
    (hc02 : W02.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2)) < M / 2)
    (hc21 : W21.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2)) < M / 2) :
    ∀ i j : Fin 3, ∃ W : DirWalk (CritVertex (Fin 3)) (i, nodeDoor) (j, nodeDoor),
      W.AllEdges (IsCritArcFeasible L) ∧
        W.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2)) < M := by
  let d₀ : CritVertex (Fin 3) → CritVertex (Fin 3) → ℝ :=
    fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2)
  have hd_sym : ∀ a b, d₀ a b = d₀ b a := fun _ _ ↦ dist_comm _ _
  have h20 : (reverseDirWalk W02).AllEdges (IsCritArcFeasible L) ∧
      (reverseDirWalk W02).cost d₀ < M / 2 :=
    ⟨allEdges_reverseDirWalk (fun h ↦ h.symm) hW02,
     (cost_reverseDirWalk hd_sym W02).trans_lt hc02⟩
  have h12 : (reverseDirWalk W21).AllEdges (IsCritArcFeasible L) ∧
      (reverseDirWalk W21).cost d₀ < M / 2 :=
    ⟨allEdges_reverseDirWalk (fun h ↦ h.symm) hW21,
     (cost_reverseDirWalk hd_sym W21).trans_lt hc21⟩
  have hself : ∀ i : Fin 3, ∃ W : DirWalk (CritVertex (Fin 3)) (i, nodeDoor) (i, nodeDoor),
      W.AllEdges (IsCritArcFeasible L) ∧ W.cost d₀ < M :=
    fun i ↦ ⟨DirWalk.nil (i, nodeDoor), trivial, by rw [DirWalk.cost_nil]; exact hM⟩
  exact forall_fin3
    (forall_fin3 (hself 0)
      ⟨W02.append W21, (DirWalk.allEdges_append _ _ _).mpr ⟨hW02, hW21⟩,
       by rw [DirWalk.cost_append]; linarith⟩
      ⟨W02, hW02, by linarith⟩)
    (forall_fin3
      ⟨(reverseDirWalk W21).append (reverseDirWalk W02),
       (DirWalk.allEdges_append _ _ _).mpr ⟨h12.1, h20.1⟩,
       by rw [DirWalk.cost_append]; linarith [h12.2, h20.2]⟩
      (hself 1)
      ⟨reverseDirWalk W21, h12.1, by linarith [h12.2]⟩)
    (forall_fin3
      ⟨reverseDirWalk W02, h20.1, by linarith [h20.2]⟩
      ⟨W21, hW21, by linarith⟩
      (hself 2))

/-! ### Joint Intended-Domain Non-Vacuity of the Repaired Full MINLP -/

/-- Joint intended-domain non-vacuity of the repaired full MINLP on `diagCounterexampleLayout`
(`M = 100`, `F = unitOffDiagFlow`): all non-overlapping constraints, unique non-parallel edge-line
intersections across all cells/nodes/edges, finite critical-graph door distances, exact equivalence
between the multi-commodity node–arc flow LP minimum, `ollpObjective`, and Floyd–Warshall, and
strict interior-obstacle detour `√90 < doorDist diagCounterexampleLayout 0 1` hold simultaneously.
-/
theorem repaired_minlp_joint_nonvacuity :
    let L := diagCounterexampleLayout
    IsFeasibleLayout L ∧
      (∀ i j : Fin 3, i ≠ j → ∃ e f g h alpha beta mu,
        NonOverlapConstraints 100 (L i) (L j) e f g h alpha beta mu) ∧
      (∀ i j : Fin 3, i ≠ j → ∀ (p : Fin 3) (k l : Fin 5) (r : Fin 4),
        ∃! gd : ℝ × ℝ, EdgeLineEqs ((L i).node k) ((L j).node l) (L p) r gd.1 gd.2) ∧
      (∀ i j : Fin 3, doorEDist L i j ≠ ⊤) ∧
      IsLeast
        {val : ℝ | ∃ g : Fin 3 → Fin 3 → CritVertex (Fin 3) → CritVertex (Fin 3) → ℝ,
          (∀ i j, IsFeasibleArcFlow (i, nodeDoor) (j, nodeDoor) (g i j)) ∧
            val = ∑ i : Fin 3, ∑ j : Fin 3,
              unitOffDiagFlow i j * arcFlowCost (ollpModelArcCost L 100) (g i j)}
        (ollpObjective unitOffDiagFlow L) ∧
      ollpObjective unitOffDiagFlow L =
        ∑ i : Fin 3, ∑ j : Fin 3, unitOffDiagFlow i j *
          (floydWarshallEquiv (critVertexEquiv 3) (ollpEdgeWeight L)
            (i, nodeDoor) (j, nodeDoor)).toReal ∧
      Real.sqrt 90 < doorDist L 0 1 := by
  intro L
  obtain ⟨hL, -, hnonpar, hcenter, -, hdist01, -⟩ := erratum_diagonal_interior_zero_penalty
  obtain ⟨hWF, hPair⟩ := isFeasibleLayout_iff.mp hL
  obtain ⟨hw0, hh0, hx00, hx01, hy00, hy01, -, hd0_raw, -, -⟩ := vert_qRight_bounds (L 0) rfl rfl
    (show (-1 / 2 : ℝ) - 1 / 2 = -1 by norm_num) (show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num)
    (show (6 : ℝ) - (7 / 5) / 2 = 53 / 10 by norm_num)
    (show (6 : ℝ) + (7 / 5) / 2 = 67 / 10 by norm_num)
  obtain ⟨hw1, hh1, hx10, hx11, hy10, hy11, -, hd1_raw, -, -⟩ := vert_qLeft_bounds (L 1) rfl rfl
    (show (7 / 2 : ℝ) - 1 / 2 = 3 by norm_num) (show (7 / 2 : ℝ) + 1 / 2 = 4 by norm_num)
    (show (-3 : ℝ) - (7 / 5) / 2 = -37 / 10 by norm_num)
    (show (-3 : ℝ) + (7 / 5) / 2 = -23 / 10 by norm_num)
  obtain ⟨hw2, hh2, hx20, hx21, hy20, hy21, -, hd2_raw, -, hUR2, -, hadjUR2⟩ :=
    vert_qRight_bounds (L 2) rfl rfl
      (show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num) (show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num)
      (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  have hd0 : (L 0).door = pt 0 6 := hd0_raw
  have hd1 : (L 1).door = pt 3 (-3) := hd1_raw
  have hd2 : (L 2).door = pt 2 (3 / 2) := hd2_raw
  have hbd_a : ∀ i : Fin 3, |(L i).a| ≤ 4 ∧ (L i).width ≤ 3 :=
    forall_fin3 ⟨by change |-1 / 2| ≤ (4 : ℝ); norm_num, by rw [hw0]; change (1 : ℝ) ≤ 3; norm_num⟩
      ⟨by change |7 / 2| ≤ (4 : ℝ); norm_num, by rw [hw1]; change (1 : ℝ) ≤ 3; norm_num⟩
      ⟨by change |3 / 2| ≤ (4 : ℝ); norm_num, by rw [hw2]; change (1 : ℝ) ≤ 3; norm_num⟩
  have hbd_b : ∀ i : Fin 3, |(L i).b| ≤ 6 ∧ (L i).height ≤ 3 :=
    forall_fin3
      ⟨by change |(6 : ℝ)| ≤ 6; norm_num, by rw [hh0]; change (7 / 5 : ℝ) ≤ 3; norm_num⟩
      ⟨by change |(-3 : ℝ)| ≤ 6; norm_num, by rw [hh1]; change (7 / 5 : ℝ) ≤ 3; norm_num⟩
      ⟨by change |3 / 2| ≤ (6 : ℝ); norm_num, by rw [hh2]; change (3 : ℝ) ≤ 3; norm_num⟩
  have hnono : ∀ i j : Fin 3, i ≠ j → ∃ e f g h alpha beta mu,
      NonOverlapConstraints 100 (L i) (L j) e f g h alpha beta mu := fun i j hij ↦ by
    rw [exists_nonOverlapConstraints_iff_disjoint_openRect (hWF i) (hWF j)]
    · exact hPair hij
    · linarith [(hbd_a i).1, (hbd_a j).1, (hbd_a i).2, (hbd_a j).2,
        abs_sub (L i).a (L j).a]
    · linarith [(hbd_b i).1, (hbd_b j).1, (hbd_b i).2, (hbd_b j).2,
        abs_sub (L i).b (L j).b]
  have hedge : ∀ i j : Fin 3, i ≠ j → ∀ (p : Fin 3) (k l : Fin 5) (r : Fin 4),
      ∃! gd : ℝ × ℝ, EdgeLineEqs ((L i).node k) ((L j).node l) (L p) r gd.1 gd.2 := by
    intro i j hij p k l r
    obtain ⟨hx, hy⟩ := hnonpar i j hij k l
    have hx' : ((L i).node k) 0 ≠ ((L j).node l) 0 := hx
    have hy' : ((L i).node k) 1 ≠ ((L j).node l) 1 := hy
    fin_cases r
    · exact (existsUnique_edgeLineEqs_vertical (hWF p) (Or.inl rfl) hx').1
    · exact (existsUnique_edgeLineEqs_horizontal (hWF p) (Or.inl rfl) hy').1
    · exact (existsUnique_edgeLineEqs_vertical (hWF p) (Or.inr rfl) hx').1
    · exact (existsUnique_edgeLineEqs_horizontal (hWF p) (Or.inr rfl) hy').1
  have hseg_0_UR2 : IsSegmentFeasible L (L 0).door ((L 2).node nodeUR) := by
    rw [isSegmentFeasible_iff, hd0, hUR2]
    exact forall_fin3
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inl (by rw [hx01]; norm_num))))
      (disjoint_openSegment_openRect_of_sep (Or.inl (by rw [hx10]; norm_num)))
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inr (Or.inr (by rw [hy21]; norm_num)))))
  have hseg_2_1 : IsSegmentFeasible L (L 2).door (L 1).door := by
    rw [isSegmentFeasible_iff, hd2, hd1]
    exact forall_fin3
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inl (by rw [hx01]; norm_num))))
      (disjoint_openSegment_openRect_of_sep (Or.inl (by rw [hx10]; norm_num)))
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inl (by rw [hx21]; norm_num))))
  let W02 : DirWalk (CritVertex (Fin 3)) (0, nodeDoor) (2, nodeDoor) :=
    DirWalk.cons (0, nodeDoor) (DirWalk.cons (2, nodeUR) (DirWalk.nil (2, nodeDoor)))
  let W21 : DirWalk (CritVertex (Fin 3)) (2, nodeDoor) (1, nodeDoor) :=
    DirWalk.single (2, nodeDoor) (1, nodeDoor)
  have hW02_feas : W02.AllEdges (IsCritArcFeasible L) := by
    simp only [W02, DirWalk.allEdges_cons, DirWalk.allEdges_nil, and_true]
    exact ⟨isCritArcFeasible_iff.mpr (Or.inr (Or.inr ⟨by decide, hseg_0_UR2⟩)),
      isCritArcFeasible_iff.mpr (Or.inr (Or.inl ⟨rfl, hadjUR2⟩))⟩
  have hW21_feas : W21.AllEdges (IsCritArcFeasible L) := by
    rw [DirWalk.allEdges_single]
    exact isCritArcFeasible_iff.mpr (Or.inr (Or.inr ⟨by decide, hseg_2_1⟩))
  have hW02_cost :
      W02.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2)) < 100 / 2 := by
    simp only [W02, DirWalk.cost_cons, DirWalk.cost_nil, add_zero]
    change dist (L 0).door ((L 2).node nodeUR) + dist ((L 2).node nodeUR) (L 2).door < 100 / 2
    rw [hd0, hUR2, hd2, dist_pt_eq_sqrt, dist_pt_eq_sqrt]
    calc Real.sqrt ((0 - 2 : ℝ) ^ 2 + (6 - 3) ^ 2) +
          Real.sqrt ((2 - 2 : ℝ) ^ 2 + (3 - 3 / 2) ^ 2)
        < 4 + 2 := add_lt_add ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
            ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
      _ < 100 / 2 := by norm_num
  have hW21_cost :
      W21.cost (fun a b ↦ dist ((L a.1).node a.2) ((L b.1).node b.2)) < 100 / 2 := by
    rw [DirWalk.cost_single]
    change dist (L 2).door (L 1).door < 100 / 2
    rw [hd2, hd1, dist_pt_eq_sqrt]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hreach := reach_fin3_of_two_walks (M := 100) (by norm_num)
    hW02_feas hW21_feas hW02_cost hW21_cost
  obtain ⟨hfin, hleast, hfw⟩ := isLeast_ollpFlowLP_eq_ollpObjective hL
    (fun i j ↦ unitOffDiagFlow_nonneg i j) hreach
  have hinfeas01 : ¬ IsSegmentFeasible L (L 0).door (L 1).door := fun hf ↦
    Set.disjoint_left.mp (isSegmentFeasible_iff.mp hf 2) hcenter.1 hcenter.2
  have hlt01 : Real.sqrt 90 < doorDist L 0 1 :=
    hdist01 ▸ dist_lt_doorDist_of_not_isSegmentFeasible hL (hfin 0 1) hinfeas01
  exact ⟨hL, hnono, hedge, hfin, hleast, hfw, hlt01⟩

/-! ### Benchmark 1: Exact Feasible $l_2$ Path on `fig4Layout` -/

/-- Four-arc critical-point walk `(0, nodeDoor) → (0, nodeUL) → (0, nodeUR) → (1, nodeUR) →
(2, nodeDoor)` routing around the intermediate obstacle cells of `fig4Layout`. -/
def fig4Walk02 : DirWalk (CritVertex (Fin 3)) (0, nodeDoor) (2, nodeDoor) :=
  DirWalk.cons (0, nodeDoor)
    (DirWalk.cons (0, nodeUL)
      (DirWalk.cons (0, nodeUR)
        (DirWalk.cons (1, nodeUR)
          (DirWalk.nil (2, nodeDoor)))))

/-- Exact feasibility and Euclidean cost `9 / 2 + √(13 / 4)` of `fig4Walk02` on `fig4Layout`. -/
theorem fig4Walk02_feasible_and_cost :
    fig4Walk02.AllEdges (IsCritArcFeasible fig4Layout) ∧
      fig4Walk02.cost (fun a b ↦ dist ((fig4Layout a.1).node a.2) ((fig4Layout b.1).node b.2)) =
        9 / 2 + Real.sqrt (13 / 4) := by
  let L := fig4Layout
  obtain ⟨-, -, hx00, hx01, -, hy01, -, hd0_raw, hUL0, hUR0, hadj0, -⟩ :=
    vert_qLeft_bounds (L 0) rfl rfl
      (show (5 / 2 : ℝ) - 1 / 2 = 2 by norm_num) (show (5 / 2 : ℝ) + 1 / 2 = 3 by norm_num)
      (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  obtain ⟨-, -, -, hx11, -, hy11, -, -, -, hUR1, -, -⟩ := vert_qRight_bounds (L 1) rfl rfl
    (show (9 / 2 : ℝ) - 1 / 2 = 4 by norm_num) (show (9 / 2 : ℝ) + 1 / 2 = 5 by norm_num)
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  obtain ⟨-, -, hx20, -, -, hy21, -, hd2_raw, -, -, -, -⟩ := vert_qLeft_bounds (L 2) rfl rfl
    (show (13 / 2 : ℝ) - 1 / 2 = 6 by norm_num) (show (13 / 2 : ℝ) + 1 / 2 = 7 by norm_num)
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  have hd0 : (L 0).door = pt 2 (3 / 2) := hd0_raw
  have hd2 : (L 2).door = pt 6 (3 / 2) := hd2_raw
  have hseg_top : IsSegmentFeasible L ((L 0).node nodeUR) ((L 1).node nodeUR) := by
    rw [isSegmentFeasible_iff, hUR0, hUR1]
    exact forall_fin3
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inr (Or.inr (by rw [hy01]; norm_num)))))
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inr (Or.inr (by rw [hy11]; norm_num)))))
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inr (Or.inr (by rw [hy21]; norm_num)))))
  have hseg_diag : IsSegmentFeasible L ((L 1).node nodeUR) (L 2).door := by
    rw [isSegmentFeasible_iff, hUR1, hd2]
    exact forall_fin3
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inl (by rw [hx01]; norm_num))))
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inl (by rw [hx11]; norm_num))))
      (disjoint_openSegment_openRect_of_sep (Or.inl (by rw [hx20]; norm_num)))
  refine ⟨?_, ?_⟩
  · simp only [fig4Walk02, DirWalk.allEdges_cons, DirWalk.allEdges_nil, and_true]
    exact ⟨isCritArcFeasible_iff.mpr (Or.inr (Or.inl ⟨rfl, hadj0⟩)),
      isCritArcFeasible_iff.mpr (Or.inr (Or.inl ⟨rfl, intraCellAdj_nodeUL_nodeUR (L 0)⟩)),
      isCritArcFeasible_iff.mpr (Or.inr (Or.inr ⟨by decide, hseg_top⟩)),
      isCritArcFeasible_iff.mpr (Or.inr (Or.inr ⟨by decide, hseg_diag⟩))⟩
  · simp only [fig4Walk02, DirWalk.cost_cons, DirWalk.cost_nil, add_zero]
    change dist (L 0).door ((L 0).node nodeUL) +
      (dist ((L 0).node nodeUL) ((L 0).node nodeUR) +
        (dist ((L 0).node nodeUR) ((L 1).node nodeUR) +
          dist ((L 1).node nodeUR) (L 2).door)) = 9 / 2 + Real.sqrt (13 / 4)
    rw [hd0, hUL0, hUR0, hUR1, hd2, dist_pt_eq_sqrt, dist_pt_eq_sqrt, dist_pt_eq_sqrt,
      dist_pt_eq_sqrt]
    have h1 : Real.sqrt ((2 - 2 : ℝ) ^ 2 + (3 / 2 - 3) ^ 2) = 3 / 2 := by
      rw [show (2 - 2 : ℝ) ^ 2 + (3 / 2 - 3) ^ 2 = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h2 : Real.sqrt ((2 - 3 : ℝ) ^ 2 + (3 - 3) ^ 2) = 1 := by norm_num
    have h3 : Real.sqrt ((3 - 5 : ℝ) ^ 2 + (3 - 3) ^ 2) = 2 := by
      rw [show (3 - 5 : ℝ) ^ 2 + (3 - 3) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4 : (5 - 6 : ℝ) ^ 2 + (3 - 3 / 2) ^ 2 = 13 / 4 := by norm_num
    rw [h1, h2, h3, h4]
    ring

/-- Complete exact $l_2$ routing theorem for `fig4Layout`: all pairwise door distances are finite,
the direct segment between `(fig4Layout 0).door = (2, 3/2)` and `(fig4Layout 2).door = (6, 3/2)`
cuts through the open interiors of both cell `0` and cell `1` (hence is infeasible),
`doorDist fig4Layout 1 2 = 1`, and `4 < doorDist fig4Layout 0 2 ≤ 9 / 2 + √(13 / 4)`. -/
theorem fig4_exact_l2_path_benchmark :
    (∀ i j : Fin 3, doorEDist fig4Layout i j ≠ ⊤) ∧
      pt (5 / 2) (3 / 2) ∈
        openSegment ℝ (fig4Layout 0).door (fig4Layout 2).door ∩ (fig4Layout 0).openRect ∧
      pt (9 / 2) (3 / 2) ∈
        openSegment ℝ (fig4Layout 0).door (fig4Layout 2).door ∩ (fig4Layout 1).openRect ∧
      ¬ IsSegmentFeasible fig4Layout (fig4Layout 0).door (fig4Layout 2).door ∧
      doorDist fig4Layout 1 2 = 1 ∧
      (4 < doorDist fig4Layout 0 2 ∧ doorDist fig4Layout 0 2 ≤ 9 / 2 + Real.sqrt (13 / 4)) := by
  let L := fig4Layout
  have hL : IsFeasibleLayout L := isFeasibleLayout_fig4Layout.1
  obtain ⟨-, -, hx00, hx01, hy00, hy01, -, hd0_raw, -, -, -, -⟩ := vert_qLeft_bounds (L 0) rfl rfl
    (show (5 / 2 : ℝ) - 1 / 2 = 2 by norm_num) (show (5 / 2 : ℝ) + 1 / 2 = 3 by norm_num)
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  obtain ⟨-, -, hx10, hx11, hy10, hy11, -, hd1_raw, -, -, -, -⟩ := vert_qRight_bounds (L 1) rfl rfl
    (show (9 / 2 : ℝ) - 1 / 2 = 4 by norm_num) (show (9 / 2 : ℝ) + 1 / 2 = 5 by norm_num)
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  obtain ⟨-, -, hx20, -, -, -, -, hd2_raw, -, -, -, -⟩ := vert_qLeft_bounds (L 2) rfl rfl
    (show (13 / 2 : ℝ) - 1 / 2 = 6 by norm_num) (show (13 / 2 : ℝ) + 1 / 2 = 7 by norm_num)
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  have hd0 : (L 0).door = pt 2 (3 / 2) := hd0_raw
  have hd1 : (L 1).door = pt 5 (3 / 2) := hd1_raw
  have hd2 : (L 2).door = pt 6 (3 / 2) := hd2_raw
  have hseg12 : IsSegmentFeasible L (L 1).door (L 2).door := by
    rw [isSegmentFeasible_iff, hd1, hd2]
    exact forall_fin3
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inl (by rw [hx01]; norm_num))))
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inl (by rw [hx11]; norm_num))))
      (disjoint_openSegment_openRect_of_sep (Or.inl (by rw [hx20]; norm_num)))
  obtain ⟨hW02_feas, hW02_cost⟩ := fig4Walk02_feasible_and_cost
  obtain ⟨hfin02, hle02⟩ := doorDist_le_of_critWalk hW02_feas
  obtain ⟨-, hfin12, hd12_eq⟩ := doorEDist_eq_of_isSegmentFeasible hseg12
  have hfin01 : doorEDist L 0 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin02, doorEDist_symm L 1 2 ▸ hfin12⟩)
      (doorEDist_triangle L 0 2 1)
  have hfin_all := doorEDist_ne_top_fin3_of_adj hfin01 hfin12
  have hp0 : pt (5 / 2) (3 / 2) ∈ openSegment ℝ (L 0).door (L 2).door ∩ (L 0).openRect := by
    refine ⟨?_, ?_⟩
    · rw [hd0, hd2, openSegment_eq_image]
      refine ⟨1 / 8, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp only; rw [pt_smul, pt_smul, pt_add]; apply plane_ext <;> norm_num
    · rw [PlacedCell.mem_openRect_iff, pt_x, pt_y, hx00, hx01, hy00, hy01]; norm_num
  have hp1 : pt (9 / 2) (3 / 2) ∈ openSegment ℝ (L 0).door (L 2).door ∩ (L 1).openRect := by
    refine ⟨?_, ?_⟩
    · rw [hd0, hd2, openSegment_eq_image]
      refine ⟨5 / 8, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp only; rw [pt_smul, pt_smul, pt_add]; apply plane_ext <;> norm_num
    · rw [PlacedCell.mem_openRect_iff, pt_x, pt_y, hx10, hx11, hy10, hy11]; norm_num
  have hnseg02 : ¬ IsSegmentFeasible L (L 0).door (L 2).door := fun hf ↦
    Set.disjoint_left.mp (isSegmentFeasible_iff.mp hf 1) hp1.1 hp1.2
  have hdist02 : dist (L 0).door (L 2).door = 4 := by
    rw [hd0, hd2, dist_pt_eq_sqrt, show (2 - 6 : ℝ) ^ 2 + (3 / 2 - 3 / 2) ^ 2 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hdist12 : dist (L 1).door (L 2).door = 1 := by
    rw [hd1, hd2, dist_pt_eq_sqrt]; norm_num
  exact ⟨hfin_all, hp0, hp1, hnseg02, hd12_eq.trans hdist12,
    ⟨hdist02 ▸ dist_lt_doorDist_of_not_isSegmentFeasible hL hfin02 hnseg02,
     hle02.trans_eq hW02_cost⟩⟩

/-! ### Benchmark 2: Suboptimality of Centroid-Based Methods -/

/-- Three-cell layout with unobstructed central door corridor `[1.4, 1.6] × [0.9, 2.5]` connecting
two vertical `[0.4, 1.4] × [1, 4]` and `[1.6, 2.6] × [1, 4]` cells above a horizontal
`[0, 3] × [-0.1, 0.9]` cell. -/
noncomputable def megoldasOptimalLayout : Fin 3 → PlacedCell
  | 0 => { s := 1, t := 3, a := 9 / 10, b := 5 / 2,
           z := orientVertFlag qRight, lam := orientVec qRight }
  | 1 => { s := 1, t := 3, a := 21 / 10, b := 5 / 2,
           z := orientVertFlag qLeft, lam := orientVec qLeft }
  | 2 => { s := 1, t := 3, a := 3 / 2, b := 2 / 5,
           z := orientVertFlag qTop, lam := orientVec qTop }

/-- Side-by-side three-cell layout `[-0.1, 0.9] × [0, 3]`, `[1, 2] × [0, 3]`, `[2.1, 3.1] × [0, 3]`
having smaller pairwise centroid distances than `megoldasOptimalLayout` while obstructing paths to
cell `2`'s door with cell `1`. -/
noncomputable def megoldasSuboptimalLayout : Fin 3 → PlacedCell
  | 0 => { s := 1, t := 3, a := 2 / 5, b := 3 / 2,
           z := orientVertFlag qRight, lam := orientVec qRight }
  | 1 => { s := 1, t := 3, a := 3 / 2, b := 3 / 2,
           z := orientVertFlag qLeft, lam := orientVec qLeft }
  | 2 => { s := 1, t := 3, a := 13 / 5, b := 3 / 2,
           z := orientVertFlag qLeft, lam := orientVec qLeft }

private lemma exists_x_cross_segment {ι : Type*} {L : ι → PlacedCell} (p : ι) (x₀ : ℝ)
    {A B : Plane} (hAB : IsSegmentFeasible L A B) (hA : A 0 ≤ x₀) (hB : x₀ ≤ B 0) :
    ∃ X : Plane, X 0 = x₀ ∧ X ∉ (L p).openRect ∧ dist A X + dist X B = dist A B := by
  have hdisj_seg : Disjoint (segment ℝ A B) (L p).openRect :=
    (((isSegmentFeasible_iff.mp hAB p).closure_left (L p).isOpen_openRect).mono_left
      segment_subset_closure_openSegment)
  by_cases hABx : A 0 = B 0
  · have hAx : A 0 = x₀ := le_antisymm hA (hABx ▸ hB)
    exact ⟨A, hAx, Set.disjoint_left.mp hdisj_seg (left_mem_segment ℝ A B),
      by rw [dist_self, zero_add]⟩
  · have hlt : A 0 < B 0 := lt_of_le_of_ne (hA.trans hB) hABx
    have hpos : 0 < B 0 - A 0 := sub_pos.mpr hlt
    let t := (x₀ - A 0) / (B 0 - A 0)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hA) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    let X : Plane := (1 - t) • A + t • B
    have hXseg : X ∈ segment ℝ A B := by
      rw [segment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hXx : X 0 = x₀ := by
      change (1 - t) * A 0 + t * B 0 = x₀
      simp only [t]; field_simp [hpos.ne']; ring
    exact ⟨X, hXx, Set.disjoint_left.mp hdisj_seg hXseg,
      (dist_add_dist_eq_iff_mem_segment A X B).mpr hXseg⟩

private lemma exists_x_cross_polyPath {ι : Type*} {L : ι → PlacedCell} (p : ι) (x₀ : ℝ) :
    ∀ {P Q : Plane} {mids : List Plane},
      IsPolyPathFeasible L P mids Q → P 0 ≤ x₀ → x₀ ≤ Q 0 →
        ∃ X : Plane, X 0 = x₀ ∧ X ∉ (L p).openRect ∧
          dist P X + dist X Q ≤ polyPathLength P mids Q
  | P, Q, [], hpath, hP, hQ => by
      obtain ⟨X, hXx, hXnot, hdist⟩ :=
        exists_x_cross_segment p x₀ ((isPolyPathFeasible_nil L P Q).mp hpath) hP hQ
      exact ⟨X, hXx, hXnot, by rw [polyPathLength_nil, hdist]⟩
  | P, Q, R :: rs, hpath, hP, hQ => by
      obtain ⟨hPR, hrs⟩ := (isPolyPathFeasible_cons L P R rs Q).mp hpath
      rcases le_or_gt x₀ (R 0) with hR | hR
      · obtain ⟨X, hXx, hXnot, hdist⟩ := exists_x_cross_segment p x₀ hPR hP hR
        refine ⟨X, hXx, hXnot, ?_⟩
        rw [polyPathLength_cons]
        linarith [dist_triangle X R Q, dist_le_polyPathLength R rs Q]
      · obtain ⟨X, hXx, hXnot, hdist⟩ := exists_x_cross_polyPath p x₀ hrs hR.le hQ
        refine ⟨X, hXx, hXnot, ?_⟩
        rw [polyPathLength_cons]
        linarith [dist_triangle P R X]

private lemma isFeasibleLayout_fin3_of_sep {L : Fin 3 → PlacedCell}
    (hs : ∀ i, (L i).s = 1 ∧ (L i).t = 3)
    (horient : ∀ i, ∃ q, (L i).z = orientVertFlag q ∧ (L i).lam = orientVec q)
    (h01 : Disjoint (L 0).closedRect (L 1).closedRect)
    (h02 : Disjoint (L 0).closedRect (L 2).closedRect)
    (h12 : Disjoint (L 1).closedRect (L 2).closedRect) :
    IsFeasibleLayout L := by
  have hWF : ∀ i : Fin 3, (L i).IsWellFormed := fun i ↦ by
    obtain ⟨q, hzq, hlamq⟩ := horient i
    exact PlacedCell.isWellFormed_iff.mpr
      ⟨by rw [(hs i).1]; norm_num, by rw [(hs i).2]; norm_num,
       hzq ▸ hlamq ▸ isCellOrientation_orientVec q⟩
  have hcl := pairwise_fin3 (R := fun i j ↦ Disjoint (L i).closedRect (L j).closedRect)
    (fun h ↦ h.symm) h01 h02 h12
  exact isFeasibleLayout_iff.mpr ⟨hWF, fun i j hij ↦
    (hcl hij).mono (L i).openRect_subset_closedRect (L j).openRect_subset_closedRect⟩

private lemma isFeasibleLayout_megoldasOptimal : IsFeasibleLayout megoldasOptimalLayout := by
  let L := megoldasOptimalLayout
  obtain ⟨-, -, -, hx01, hy00, -, -, -, -, -, -, -⟩ := vert_qRight_bounds (L 0) rfl rfl
    (show (9 / 10 : ℝ) - 1 / 2 = 2 / 5 by norm_num)
    (show (9 / 10 : ℝ) + 1 / 2 = 7 / 5 by norm_num)
    (show (5 / 2 : ℝ) - 3 / 2 = 1 by norm_num) (show (5 / 2 : ℝ) + 3 / 2 = 4 by norm_num)
  obtain ⟨-, -, hx10, -, hy10, -, -, -, -, -, -, -⟩ := vert_qLeft_bounds (L 1) rfl rfl
    (show (21 / 10 : ℝ) - 1 / 2 = 8 / 5 by norm_num)
    (show (21 / 10 : ℝ) + 1 / 2 = 13 / 5 by norm_num)
    (show (5 / 2 : ℝ) - 3 / 2 = 1 by norm_num) (show (5 / 2 : ℝ) + 3 / 2 = 4 by norm_num)
  obtain ⟨-, -, -, -, -, hy21, -, -⟩ := horiz_qTop_bounds (L 2) rfl rfl
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
    (show (2 / 5 : ℝ) - 1 / 2 = -1 / 10 by norm_num)
    (show (2 / 5 : ℝ) + 1 / 2 = 9 / 10 by norm_num)
  exact isFeasibleLayout_fin3_of_sep
    (forall_fin3 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (forall_fin3 ⟨qRight, rfl, rfl⟩ ⟨qLeft, rfl, rfl⟩ ⟨qTop, rfl, rfl⟩)
    (disjoint_closedRect_of_sep (Or.inl (by rw [hx01, hx10]; norm_num)))
    (disjoint_closedRect_of_sep (Or.inr (Or.inr (Or.inr (by rw [hy21, hy00]; norm_num)))))
    (disjoint_closedRect_of_sep (Or.inr (Or.inr (Or.inr (by rw [hy21, hy10]; norm_num)))))

private lemma isFeasibleLayout_megoldasSuboptimal : IsFeasibleLayout megoldasSuboptimalLayout := by
  let L := megoldasSuboptimalLayout
  obtain ⟨-, -, -, hx01, -, -, -, -, -, -, -, -⟩ := vert_qRight_bounds (L 0) rfl rfl
    (show (2 / 5 : ℝ) - 1 / 2 = -1 / 10 by norm_num)
    (show (2 / 5 : ℝ) + 1 / 2 = 9 / 10 by norm_num)
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  obtain ⟨-, -, hx10, hx11, -, -, -, -, -, -, -, -⟩ := vert_qLeft_bounds (L 1) rfl rfl
    (show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num) (show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num)
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  obtain ⟨-, -, hx20, -, -, -, -, -, -, -, -, -⟩ := vert_qLeft_bounds (L 2) rfl rfl
    (show (13 / 5 : ℝ) - 1 / 2 = 21 / 10 by norm_num)
    (show (13 / 5 : ℝ) + 1 / 2 = 31 / 10 by norm_num)
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  exact isFeasibleLayout_fin3_of_sep
    (forall_fin3 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (forall_fin3 ⟨qRight, rfl, rfl⟩ ⟨qLeft, rfl, rfl⟩ ⟨qLeft, rfl, rfl⟩)
    (disjoint_closedRect_of_sep (Or.inl (by rw [hx01, hx10]; norm_num)))
    (disjoint_closedRect_of_sep (Or.inl (by rw [hx01, hx20]; norm_num)))
    (disjoint_closedRect_of_sep (Or.inl (by rw [hx11, hx20]; norm_num)))

/-- The convex hull of `megoldasOptimalLayout` strictly omits the upper-left corner of its minimal
axis-aligned bounding box, yielding `hullEfficiency megoldasOptimalLayout < 1`. -/
theorem hullEfficiency_megoldasOptimalLayout_lt_one :
    hullEfficiency megoldasOptimalLayout < 1 := by
  let L := megoldasOptimalLayout
  have hL := isFeasibleLayout_megoldasOptimal
  obtain ⟨-, -, hx00, -, -, hy01, -, -, -, -, -, -⟩ := vert_qRight_bounds (L 0) rfl rfl
    (show (9 / 10 : ℝ) - 1 / 2 = 2 / 5 by norm_num)
    (show (9 / 10 : ℝ) + 1 / 2 = 7 / 5 by norm_num)
    (show (5 / 2 : ℝ) - 3 / 2 = 1 by norm_num) (show (5 / 2 : ℝ) + 3 / 2 = 4 by norm_num)
  obtain ⟨-, -, hx10, -, -, hy11, -, -, -, -, -, -⟩ := vert_qLeft_bounds (L 1) rfl rfl
    (show (21 / 10 : ℝ) - 1 / 2 = 8 / 5 by norm_num)
    (show (21 / 10 : ℝ) + 1 / 2 = 13 / 5 by norm_num)
    (show (5 / 2 : ℝ) - 3 / 2 = 1 by norm_num) (show (5 / 2 : ℝ) + 3 / 2 = 4 by norm_num)
  obtain ⟨-, -, hx20, hx21, hy20, hy21, -, -⟩ := horiz_qTop_bounds (L 2) rfl rfl
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
    (show (2 / 5 : ℝ) - 1 / 2 = -1 / 10 by norm_num)
    (show (2 / 5 : ℝ) + 1 / 2 = 9 / 10 by norm_num)
  let corner := mkCellAt 1 (1 / 5) qBottom (pt (1 / 10) (7 / 2))
  have hcor_wf : corner.IsWellFormed :=
    isWellFormed_mkCellAt zero_lt_one (by norm_num) qBottom (pt (1 / 10) (7 / 2))
  obtain ⟨-, -, hcor_xMin, hcor_xMax, hcor_yMin, hcor_yMax, -, -, -, -⟩ :=
    cell_bounds_and_nodes corner (w := 1 / 5) (h := 1) (dx := 1 / 10) (dy := 3)
      (by change (1 - 0 : ℝ) * (1 / 5) + 0 * 1 = 1 / 5; ring)
      (by change (1 - 0 : ℝ) * 1 + 0 * (1 / 5) = 1; ring)
      (by change (1 / 10 : ℝ) - (1 / 5) / 2 = 0; norm_num)
      (by change (1 / 10 : ℝ) + (1 / 5) / 2 = 1 / 5; norm_num)
      (by change (7 / 2 : ℝ) - 1 / 2 = 3; norm_num)
      (by change (7 / 2 : ℝ) + 1 / 2 = 4; norm_num)
      (by change (1 / 10 : ℝ) + (0 - 0) * (1 / 2) = 1 / 10; norm_num)
      (by change (7 / 2 : ℝ) + (0 - 1) * (1 / 2) = 3; norm_num)
  let H : Set Plane := {p : Plane | p 1 - 10 * p 0 ≤ 1}
  have hH_conv : Convex ℝ H := fun p hp q hq u v hu hv huv ↦ by
    have hx : (u • p + v • q) 0 = u * p 0 + v * q 0 := rfl
    have hy : (u • p + v • q) 1 = u * p 1 + v * q 1 := rfl
    change (u • p + v • q) 1 - 10 * (u • p + v • q) 0 ≤ 1
    rw [hx, hy]
    change p 1 - 10 * p 0 ≤ 1 at hp; change q 1 - 10 * q 0 ≤ 1 at hq
    nlinarith
  have hreg_sub_H : layoutRegion L ⊆ H := by
    intro p hp
    obtain ⟨i, hpi⟩ := mem_layoutRegion_iff.mp hp
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl <;>
      rw [PlacedCell.mem_closedRect_iff] at hpi <;>
      change p 1 - 10 * p 0 ≤ 1
    · linarith [hpi.1.1, hpi.2.2, hx00, hy01]
    · linarith [hpi.1.1, hpi.2.2, hx10, hy11]
    · linarith [hpi.1.1, hpi.2.2, hx20, hy21]
  have hcor_sub_box : corner.openRect ⊆ minBoundingBox L := fun p hp ↦ by
    rw [PlacedCell.mem_openRect_iff, hcor_xMin, hcor_xMax, hcor_yMin, hcor_yMax] at hp
    exact mem_minBoundingBox_iff.mpr
      ⟨⟨by linarith [layoutXMin_le L 2, hp.1.1], by linarith [le_layoutXMax L 2, hp.1.2]⟩,
       ⟨by linarith [layoutYMin_le L 2, hp.2.1], by linarith [le_layoutYMax L 0, hp.2.2]⟩⟩
  have hdisj : Disjoint (convexHull ℝ (layoutRegion L)) corner.openRect := by
    rw [Set.disjoint_left]
    intro p hp_hull hp_cor
    have hpH : p 1 - 10 * p 0 ≤ 1 := convexHull_min hreg_sub_H hH_conv hp_hull
    rw [PlacedCell.mem_openRect_iff, hcor_xMin, hcor_xMax, hcor_yMin, hcor_yMax] at hp_cor
    linarith [hp_cor.1.2, hp_cor.2.1]
  have hsub_diff : convexHull ℝ (layoutRegion L) ⊆ minBoundingBox L \ corner.openRect :=
    Set.subset_sdiff.mpr ⟨convexHull_layoutRegion_subset_minBoundingBox L, hdisj⟩
  have hvol_cor : MeasureTheory.volume corner.openRect = ENNReal.ofReal (1 / 5) := by
    rw [hcor_wf.volume_openRect, mkCellAt_s, mkCellAt_t, one_mul]
  have hvol_cor_pos : 0 < MeasureTheory.volume corner.openRect := by
    rw [hvol_cor]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hvol_box_fin : MeasureTheory.volume (minBoundingBox L) ≠ ⊤ := by
    rw [hL.volume_minBoundingBox]; exact ENNReal.ofReal_ne_top
  have hle_diff : MeasureTheory.volume (convexHull ℝ (layoutRegion L)) ≤
      MeasureTheory.volume (minBoundingBox L) - MeasureTheory.volume corner.openRect :=
    (MeasureTheory.measure_mono hsub_diff).trans_eq
      (MeasureTheory.measure_sdiff hcor_sub_box corner.measurableSet_openRect.nullMeasurableSet
        (by rw [hvol_cor]; exact ENNReal.ofReal_ne_top))
  have hstrict : MeasureTheory.volume (convexHull ℝ (layoutRegion L)) <
      MeasureTheory.volume (minBoundingBox L) :=
    lt_of_le_of_lt hle_diff (ENNReal.sub_lt_self hvol_box_fin
      (ne_of_gt (lt_of_lt_of_le hvol_cor_pos (MeasureTheory.measure_mono hcor_sub_box)))
      hvol_cor_pos.ne')
  have hhull_lt_box : hullArea L < minBoundingBoxArea L := by
    rw [hullArea_def, minBoundingBoxArea_def]
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hstrict) hvol_box_fin).mpr hstrict
  rw [hullEfficiency_def]
  exact (div_lt_one hL.minBoundingBoxArea_pos).mpr hhull_lt_box

private lemma dist_plane_eq_sqrt (A B : Plane) :
    dist A B = Real.sqrt ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) := by
  have hA : A = pt (A 0) (A 1) := plane_ext rfl rfl
  have hB : B = pt (B 0) (B 1) := plane_ext rfl rfl
  conv_lhs => rw [hA, hB, dist_pt_eq_sqrt]

private lemma megoldas_centroid_stats :
    centroidObjective unitOffDiagFlow megoldasSuboptimalLayout = 44 / 5 ∧
      centroidObjective unitOffDiagFlow megoldasOptimalLayout =
        2 * (6 / 5 + 2 * Real.sqrt (477 / 100)) ∧
      centroidObjective unitOffDiagFlow megoldasSuboptimalLayout <
        centroidObjective unitOffDiagFlow megoldasOptimalLayout := by
  have hcs0 : (megoldasSuboptimalLayout 0).center = pt (2 / 5) (3 / 2) := rfl
  have hcs1 : (megoldasSuboptimalLayout 1).center = pt (3 / 2) (3 / 2) := rfl
  have hcs2 : (megoldasSuboptimalLayout 2).center = pt (13 / 5) (3 / 2) := rfl
  have hco0 : (megoldasOptimalLayout 0).center = pt (9 / 10) (5 / 2) := rfl
  have hco1 : (megoldasOptimalLayout 1).center = pt (21 / 10) (5 / 2) := rfl
  have hco2 : (megoldasOptimalLayout 2).center = pt (3 / 2) (2 / 5) := rfl
  have hsub : centroidObjective unitOffDiagFlow megoldasSuboptimalLayout = 44 / 5 := by
    rw [centroidObjective_def, sum_unitOffDiagFlow_fin3 (fun _ _ ↦ dist_comm _ _),
      hcs0, hcs1, hcs2, dist_pt_eq_sqrt, dist_pt_eq_sqrt, dist_pt_eq_sqrt,
      show (2 / 5 - 3 / 2 : ℝ) ^ 2 + (3 / 2 - 3 / 2) ^ 2 = (11 / 10) ^ 2 by norm_num,
      show (2 / 5 - 13 / 5 : ℝ) ^ 2 + (3 / 2 - 3 / 2) ^ 2 = (11 / 5) ^ 2 by norm_num,
      show (3 / 2 - 13 / 5 : ℝ) ^ 2 + (3 / 2 - 3 / 2) ^ 2 = (11 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have hopt : centroidObjective unitOffDiagFlow megoldasOptimalLayout =
      2 * (6 / 5 + 2 * Real.sqrt (477 / 100)) := by
    rw [centroidObjective_def, sum_unitOffDiagFlow_fin3 (fun _ _ ↦ dist_comm _ _),
      hco0, hco1, hco2, dist_pt_eq_sqrt, dist_pt_eq_sqrt, dist_pt_eq_sqrt,
      show (9 / 10 - 21 / 10 : ℝ) ^ 2 + (5 / 2 - 5 / 2) ^ 2 = (6 / 5) ^ 2 by norm_num,
      show (9 / 10 - 3 / 2 : ℝ) ^ 2 + (5 / 2 - 2 / 5) ^ 2 = 477 / 100 by norm_num,
      show (21 / 10 - 3 / 2 : ℝ) ^ 2 + (5 / 2 - 2 / 5) ^ 2 = 477 / 100 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  refine ⟨hsub, hopt, ?_⟩
  rw [hsub, hopt]
  linarith [(Real.lt_sqrt (by norm_num)).mpr (show (21 / 10 : ℝ) ^ 2 < 477 / 100 by norm_num)]

private lemma megoldasOptimal_ollp_stats :
    (∀ i j : Fin 3, doorEDist megoldasOptimalLayout i j ≠ ⊤) ∧
      ollpObjective unitOffDiagFlow megoldasOptimalLayout =
        2 * (1 / 5 + 2 * Real.sqrt (257 / 100)) ∧
      ollpObjective unitOffDiagFlow megoldasOptimalLayout < 36 / 5 := by
  let Lopt := megoldasOptimalLayout
  obtain ⟨-, -, -, hxo01, -, -, -, hdo0, -, -, -, -⟩ := vert_qRight_bounds (Lopt 0) rfl rfl
    (show (9 / 10 : ℝ) - 1 / 2 = 2 / 5 by norm_num)
    (show (9 / 10 : ℝ) + 1 / 2 = 7 / 5 by norm_num)
    (show (5 / 2 : ℝ) - 3 / 2 = 1 by norm_num) (show (5 / 2 : ℝ) + 3 / 2 = 4 by norm_num)
  obtain ⟨-, -, hxo10, -, -, -, -, hdo1, -, -, -, -⟩ := vert_qLeft_bounds (Lopt 1) rfl rfl
    (show (21 / 10 : ℝ) - 1 / 2 = 8 / 5 by norm_num)
    (show (21 / 10 : ℝ) + 1 / 2 = 13 / 5 by norm_num)
    (show (5 / 2 : ℝ) - 3 / 2 = 1 by norm_num) (show (5 / 2 : ℝ) + 3 / 2 = 4 by norm_num)
  obtain ⟨-, -, -, -, -, hyo21, -, hdo2⟩ := horiz_qTop_bounds (Lopt 2) rfl rfl
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
    (show (2 / 5 : ℝ) - 1 / 2 = -1 / 10 by norm_num)
    (show (2 / 5 : ℝ) + 1 / 2 = 9 / 10 by norm_num)
  have hcorridor : ∀ {P Q : Plane},
      (7 / 5 ≤ P 0 ∧ P 0 ≤ 8 / 5 ∧ 9 / 10 ≤ P 1) →
      (7 / 5 ≤ Q 0 ∧ Q 0 ≤ 8 / 5 ∧ 9 / 10 ≤ Q 1) → IsSegmentFeasible Lopt P Q := by
    rintro P Q ⟨hPx1, hPx2, hPy⟩ ⟨hQx1, hQx2, hQy⟩
    rw [isSegmentFeasible_iff]
    exact forall_fin3
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inl (by rw [hxo01]; exact ⟨hPx1, hQx1⟩))))
      (disjoint_openSegment_openRect_of_sep (Or.inl (by rw [hxo10]; exact ⟨hPx2, hQx2⟩)))
      (disjoint_openSegment_openRect_of_sep
        (Or.inr (Or.inr (Or.inr (by rw [hyo21]; exact ⟨hPy, hQy⟩)))))
  have hdo0' : (Lopt 0).door = pt (7 / 5) (5 / 2) := hdo0
  have hdo1' : (Lopt 1).door = pt (8 / 5) (5 / 2) := hdo1
  have hdo2' : (Lopt 2).door = pt (3 / 2) (9 / 10) := hdo2
  obtain ⟨-, hfin_o01, hdo_dist01⟩ :=
    doorEDist_eq_of_isSegmentFeasible (L := Lopt) (i := 0) (j := 1)
      (by rw [hdo0', hdo1']; exact hcorridor (by norm_num) (by norm_num))
  obtain ⟨-, -, hdo_dist02⟩ :=
    doorEDist_eq_of_isSegmentFeasible (L := Lopt) (i := 0) (j := 2)
      (by rw [hdo0', hdo2']; exact hcorridor (by norm_num) (by norm_num))
  obtain ⟨-, hfin_o12, hdo_dist12⟩ :=
    doorEDist_eq_of_isSegmentFeasible (L := Lopt) (i := 1) (j := 2)
      (by rw [hdo1', hdo2']; exact hcorridor (by norm_num) (by norm_num))
  have hollp_opt : ollpObjective unitOffDiagFlow Lopt =
      2 * (1 / 5 + 2 * Real.sqrt (257 / 100)) := by
    rw [ollpObjective_def, sum_unitOffDiagFlow_fin3 (doorDist_symm Lopt),
      hdo_dist01, hdo_dist02, hdo_dist12, hdo0', hdo1', hdo2',
      dist_pt_eq_sqrt, dist_pt_eq_sqrt, dist_pt_eq_sqrt,
      show (7 / 5 - 8 / 5 : ℝ) ^ 2 + (5 / 2 - 5 / 2) ^ 2 = (1 / 5) ^ 2 by norm_num,
      show (7 / 5 - 3 / 2 : ℝ) ^ 2 + (5 / 2 - 9 / 10) ^ 2 = 257 / 100 by norm_num,
      show (8 / 5 - 3 / 2 : ℝ) ^ 2 + (5 / 2 - 9 / 10) ^ 2 = 257 / 100 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  refine ⟨doorEDist_ne_top_fin3_of_adj hfin_o01 hfin_o12, hollp_opt, ?_⟩
  rw [hollp_opt]
  linarith [(Real.sqrt_lt' (by norm_num)).mpr (show (257 / 100 : ℝ) < (17 / 10) ^ 2 by norm_num)]

private lemma megoldasSuboptimal_ollp_stats :
    (∀ i j : Fin 3, doorEDist megoldasSuboptimalLayout i j ≠ ⊤) ∧
      63 / 5 < ollpObjective unitOffDiagFlow megoldasSuboptimalLayout := by
  let Lsub := megoldasSuboptimalLayout
  have hLsub := isFeasibleLayout_megoldasSuboptimal
  obtain ⟨-, -, -, hxs01, -, -, -, hds0, -, -, -, -⟩ := vert_qRight_bounds (Lsub 0) rfl rfl
    (show (2 / 5 : ℝ) - 1 / 2 = -1 / 10 by norm_num)
    (show (2 / 5 : ℝ) + 1 / 2 = 9 / 10 by norm_num)
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  obtain ⟨-, -, hxs10, hxs11, hys10, hys11, -, hds1, -, hURs1, hadjs1, -⟩ :=
    vert_qLeft_bounds (Lsub 1) rfl rfl
      (show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num) (show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num)
      (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  obtain ⟨-, -, hxs20, -, -, -, -, hds2, -, -, -, -⟩ := vert_qLeft_bounds (Lsub 2) rfl rfl
    (show (13 / 5 : ℝ) - 1 / 2 = 21 / 10 by norm_num)
    (show (13 / 5 : ℝ) + 1 / 2 = 31 / 10 by norm_num)
    (show (3 / 2 : ℝ) - 3 / 2 = 0 by norm_num) (show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num)
  have hds0' : (Lsub 0).door = pt (9 / 10) (3 / 2) := hds0
  have hds1' : (Lsub 1).door = pt 1 (3 / 2) := hds1
  have hds2' : (Lsub 2).door = pt (21 / 10) (3 / 2) := hds2
  have hseg_s01 : IsSegmentFeasible Lsub (Lsub 0).door (Lsub 1).door := by
    rw [isSegmentFeasible_iff, hds0', hds1']
    exact forall_fin3
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inl (by rw [hxs01]; norm_num))))
      (disjoint_openSegment_openRect_of_sep (Or.inl (by rw [hxs10]; norm_num)))
      (disjoint_openSegment_openRect_of_sep (Or.inl (by rw [hxs20]; norm_num)))
  have hseg_s_UR1_2 : IsSegmentFeasible Lsub ((Lsub 1).node nodeUR) (Lsub 2).door := by
    rw [isSegmentFeasible_iff, hURs1, hds2']
    exact forall_fin3
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inl (by rw [hxs01]; norm_num))))
      (disjoint_openSegment_openRect_of_sep (Or.inr (Or.inl (by rw [hxs11]; norm_num))))
      (disjoint_openSegment_openRect_of_sep (Or.inl (by rw [hxs20]; norm_num)))
  let Ws12 : DirWalk (CritVertex (Fin 3)) (1, nodeDoor) (2, nodeDoor) :=
    DirWalk.cons (1, nodeDoor)
      (DirWalk.cons (1, nodeUL) (DirWalk.cons (1, nodeUR) (DirWalk.nil (2, nodeDoor))))
  have hWs12_feas : Ws12.AllEdges (IsCritArcFeasible Lsub) := by
    simp only [Ws12, DirWalk.allEdges_cons, DirWalk.allEdges_nil, and_true]
    exact ⟨isCritArcFeasible_iff.mpr (Or.inr (Or.inl ⟨rfl, hadjs1⟩)),
      isCritArcFeasible_iff.mpr (Or.inr (Or.inl ⟨rfl, intraCellAdj_nodeUL_nodeUR (Lsub 1)⟩)),
      isCritArcFeasible_iff.mpr (Or.inr (Or.inr ⟨by decide, hseg_s_UR1_2⟩))⟩
  obtain ⟨-, hfin_s01, hds_dist01⟩ := doorEDist_eq_of_isSegmentFeasible hseg_s01
  obtain ⟨hfin_s12, -⟩ := doorDist_le_of_critWalk hWs12_feas
  have hfin_sub := doorEDist_ne_top_fin3_of_adj hfin_s01 hfin_s12
  have hdetour : ∀ i : Fin 3, (Lsub i).door 0 ≤ 1 → (Lsub i).door 1 = 3 / 2 →
      31 / 10 < doorDist Lsub i 2 := by
    intro i hix hiy
    obtain ⟨mids, hpoly, hlen⟩ := exists_polyPath_eq_doorDist hLsub (hfin_sub i 2)
    obtain ⟨X, hXx, hXnot, hdist_le⟩ := exists_x_cross_polyPath (L := Lsub) 1 (3 / 2) hpoly
      (by linarith) (by rw [hds2', pt_x]; norm_num)
    have hXy_out : ¬ (0 < X 1 ∧ X 1 < 3) := fun hy_in ↦ hXnot <| by
      rw [PlacedCell.mem_openRect_iff, hxs10, hxs11, hys10, hys11, hXx]
      exact ⟨by norm_num, hy_in⟩
    have hXy_sq : (3 / 2 : ℝ) ^ 2 ≤ (X 1 - 3 / 2) ^ 2 := by
      have : X 1 ≤ 0 ∨ 3 ≤ X 1 := by by_contra h; push Not at h; exact hXy_out h
      rcases this with hle | hge <;> nlinarith
    have hdPX : 3 / 2 < dist (Lsub i).door X := by
      rw [dist_plane_eq_sqrt, hiy, hXx]
      exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
    have hdXQ : 8 / 5 < dist X (Lsub 2).door := by
      rw [dist_plane_eq_sqrt, hds2', hXx, pt_x, pt_y]
      exact (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
    linarith
  have hd02_gt := hdetour 0 (by rw [hds0', pt_x]; norm_num) (by rw [hds0', pt_y])
  have hd12_gt := hdetour 1 (by rw [hds1', pt_x]) (by rw [hds1', pt_y])
  have hd01_val : doorDist Lsub 0 1 = 1 / 10 := by
    rw [hds_dist01, hds0', hds1', dist_pt_eq_sqrt,
      show (9 / 10 - 1 : ℝ) ^ 2 + (3 / 2 - 3 / 2) ^ 2 = (1 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨hfin_sub, ?_⟩
  rw [ollpObjective_def, sum_unitOffDiagFlow_fin3 (doorDist_symm Lsub), hd01_val]
  linarith

/-- Quantitative reversal between centroid-based and exact door-to-door Euclidean layout objectives:
`megoldasOptimalLayout` and `megoldasSuboptimalLayout` are both feasible layouts of three identical
$1 \times 3$ cells with finite pairwise door distances; `megoldasSuboptimalLayout` achieves a
strictly smaller centroid objective (`44 / 5 < 2 * (6 / 5 + 2 * √(477 / 100))`), whereas
`megoldasOptimalLayout` achieves a strictly smaller exact door-to-door $l_2$ objective
(`2 * (1 / 5 + 2 * √(257 / 100)) < 36 / 5 < 63 / 5 < ollpObjective ... megoldasSuboptimalLayout`)
together with `hullEfficiency megoldasOptimalLayout < 1`. -/
theorem megoldas_centroid_suboptimality :
    IsFeasibleLayout megoldasOptimalLayout ∧
      IsFeasibleLayout megoldasSuboptimalLayout ∧
      (∀ i : Fin 3,
        ((megoldasOptimalLayout i).s = 1 ∧ (megoldasOptimalLayout i).t = 3) ∧
          ((megoldasSuboptimalLayout i).s = 1 ∧ (megoldasSuboptimalLayout i).t = 3)) ∧
      (∀ i j : Fin 3,
        doorEDist megoldasOptimalLayout i j ≠ ⊤ ∧
          doorEDist megoldasSuboptimalLayout i j ≠ ⊤) ∧
      (centroidObjective unitOffDiagFlow megoldasSuboptimalLayout = 44 / 5 ∧
        centroidObjective unitOffDiagFlow megoldasOptimalLayout =
          2 * (6 / 5 + 2 * Real.sqrt (477 / 100)) ∧
        centroidObjective unitOffDiagFlow megoldasSuboptimalLayout <
          centroidObjective unitOffDiagFlow megoldasOptimalLayout) ∧
      (ollpObjective unitOffDiagFlow megoldasOptimalLayout =
          2 * (1 / 5 + 2 * Real.sqrt (257 / 100)) ∧
        ollpObjective unitOffDiagFlow megoldasOptimalLayout < 36 / 5 ∧
        63 / 5 < ollpObjective unitOffDiagFlow megoldasSuboptimalLayout ∧
        ollpObjective unitOffDiagFlow megoldasOptimalLayout <
          ollpObjective unitOffDiagFlow megoldasSuboptimalLayout) ∧
      hullEfficiency megoldasOptimalLayout < 1 := by
  obtain ⟨hfin_opt, hollp_opt, hollp_opt_lt⟩ := megoldasOptimal_ollp_stats
  obtain ⟨hfin_sub, hollp_sub_gt⟩ := megoldasSuboptimal_ollp_stats
  exact ⟨isFeasibleLayout_megoldasOptimal, isFeasibleLayout_megoldasSuboptimal,
    forall_fin3 ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    fun i j ↦ ⟨hfin_opt i j, hfin_sub i j⟩,
    megoldas_centroid_stats,
    ⟨hollp_opt, hollp_opt_lt, hollp_sub_gt, by linarith⟩,
    hullEfficiency_megoldasOptimalLayout_lt_one⟩

end Papers.arxiv_2504_12792
