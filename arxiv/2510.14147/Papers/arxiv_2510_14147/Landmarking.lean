module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Raulet, Dmitriy Morozov, Aydin
   Buluc, Katherine Yelick, "Distributed-Memory Parallel Algorithms for Fixed-Radius Near
   Neighbor Graph Construction", arXiv:2510.14147, https://arxiv.org/abs/2510.14147. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines
public import CslibFrontier.Algorithms.Lean.Scheduling.LPT
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2510_14147.Defs
public import Papers.arxiv_2510_14147.Systolic
public import Papers.arxiv_2510_14147.VertexSplit

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Landmarking Distributed Near-Neighbor Graph Construction, Lemma 1, and Algorithms 5 & 6

Formalization of Section 4.4–4.5, **Lemma 1** (`ghostlemma`, `main.tex:488-502`), Algorithm 5
(`alg:inside`, `main.tex:376-416`), Graham's `4/3`-approximate multiway number partitioning load
balancing (`main.tex:484`, recalling `CslibFrontier.Algorithms.Lean.Scheduling.LPT`), Algorithm 6
(`alg:landmark_coll`, `main.tex:417-460, 507-509`), and Ring Ghost Queries (`landmark-ring`,
`main.tex:510-511`) of `arXiv:2510.14147`, under standard Lean axioms.

## Main definitions

- `ghostPoints`: the set `G^ε_i = {p ∈ P \ V_i : d(p, c_i) ≤ d(p, C) + 2ε}` (`main.tex:504`).
- `localVoronoiSection`, `coalescedVoronoiCell`, `assignedCenters`, `intraCellProcEdges`:
  Voronoi coalescing and intra-cell querying (Algorithm 5, `alg:inside`).
- `voronoiCellWeights`, `voronoiLptAssignment`: Graham LPT multiway number partitioning of
  Voronoi cell sizes across `N` processors (`main.tex:484`, via `CslibFrontier`).
- `repQueryCenters`, `sentGhostSection`, `coalescedGhostPoints`, `collectiveGhostProcEdges`:
  collective ghost querying via the replication tree `T_rep = T(C)` (Algorithm 6,
  `alg:landmark_coll`).
- `ringGhostProcEdges`, `ringGhostLiteralInitialProcEdges`: ring ghost querying using assigned
  centers `C^(j)` vs. the literal initial-chunk centers `C ∩ P^(j)` of `main.tex:511`.

## Main results

- `ghost_lemma` (**Lemma 1**, `main.tex:488-502`): if `p ∈ V_j` has an `ε`-neighbor `q ∈ V_i`,
  then `d(p, c_i) ≤ d(p, c_j) + 2ε` (plus `ghost_lemma_infDist` and `ghost_cellRadius_bound`).
- `mem_ghostPoints_of_interCell_neighbor`: every inter-cell `ε`-neighbor of `V_i` lies in `G^ε_i`.
- `coalescedVoronoiCell_eq`, `intraCell_exact`: exactness of Algorithm 5.
- `voronoiLptAssignment_makespan_le`, `voronoiLptAssignment_four_thirds`: `(4/3 - 1/(3N))` and
  `4/3` makespan approximation bounds for Voronoi cell load balancing (`main.tex:484`).
- `coalescedGhostPoints_eq_ghostPoints`, `landmarkColl_exact`, `landmarkColl_disjoint`:
  exact, duplicate-free recovery of `epsilonEdgeSet P ε` by Algorithms 5 and 6 (`landmark-coll`).
- `landmarkRing_exact`: exact recovery of `epsilonEdgeSet P ε` by Algorithm 5 + Ring Ghost
  Queries using assigned-center trees `T(C^(j))`.
- `counterexample_ringGhost_initialCenters_incomplete`: concrete 2-processor witness showing that
  querying `T(C ∩ P^(j))` literally as written at `main.tex:511` misses inter-cell `ε`-neighbors
  when a center assigned to processor `j` did not initially start in `P^(j)`.
-/

public section

namespace Papers.arxiv_2510_14147

/-! ### Lemma 1 (`ghostlemma`, `main.tex:488-502`) and Ghost Point Sets -/

section GhostLemma

variable {X : Type*} [PseudoMetricSpace X]

/-- **Lemma 1** (`ghostlemma`, `main.tex:488-502`): if `p ∈ V_j` has an `ε`-neighbor `q ∈ V_i` in
a Voronoi partition `V` induced by centers `c`, then `d(p, c_i) ≤ d(p, c_j) + 2ε`. (The proof
does not require `i ≠ j` and holds in any pseudometric space.) -/
theorem ghost_lemma {P : Finset X} {m : ℕ} {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) {i j : Fin m} {p q : X} {ε : ℝ}
    (hq : q ∈ V i) (hd : dist p q ≤ ε) :
    dist p (c i) ≤ dist p (c j) + 2 * ε := by
  have hqi : dist q (c i) ≤ dist q (c j) := hV.nearest i q hq j
  calc
    dist p (c i) ≤ dist p q + dist q (c i) := dist_triangle p q (c i)
    _ ≤ dist p q + dist q (c j) := add_le_add le_rfl hqi
    _ ≤ dist p q + (dist q p + dist p (c j)) := add_le_add le_rfl (dist_triangle q p (c j))
    _ = dist p (c j) + 2 * dist p q := by rw [dist_comm q p]; ring
    _ ≤ dist p (c j) + 2 * ε := by linarith

/-- Corollary of Lemma 1 in terms of `d(p, C) = Metric.infDist p (Set.range c)`
(`main.tex:504`). -/
theorem ghost_lemma_infDist {P : Finset X} {m : ℕ} {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) {i j : Fin m} {p q : X} {ε : ℝ}
    (hp : p ∈ V j) (hq : q ∈ V i) (hd : dist p q ≤ ε) :
    dist p (c i) ≤ Metric.infDist p (Set.range c) + 2 * ε := by
  rw [← hV.dist_eq_infDist hp]
  exact ghost_lemma hV hq hd

/-- Cell-radius necessary condition illustrated in Figure 1 (`main.tex:519`): if `p` has an
`ε`-neighbor `q ∈ V_i`, then `d(p, c_i) ≤ r_i + ε` where `r_i = voronoiCellRadius (V i) (c i)`. -/
theorem ghost_cellRadius_bound {V : Finset X} {c_i p q : X} {ε : ℝ}
    (hq : q ∈ V) (hd : dist p q ≤ ε) :
    dist p c_i ≤ voronoiCellRadius V c_i + ε := by
  calc
    dist p c_i ≤ dist p q + dist q c_i := dist_triangle p q c_i
    _ ≤ ε + voronoiCellRadius V c_i := add_le_add hd (dist_le_voronoiCellRadius hq)
    _ = voronoiCellRadius V c_i + ε := add_comm _ _

/-- The set `G^ε_i = {p ∈ P \ V_i : d(p, c_i) ≤ d(p, C) + 2ε}` of `ε`-ghost points for Voronoi
cell `V_i` (`main.tex:504`). -/
noncomputable def ghostPoints (P : Finset X) {m : ℕ} (c : Fin m → X) (V : Fin m → Finset X)
    (ε : ℝ) (i : Fin m) : Finset X := by
  classical
  exact (P \ V i).filter fun p ↦ dist p (c i) ≤ Metric.infDist p (Set.range c) + 2 * ε

/-- Membership characterization for `ghostPoints`. -/
lemma mem_ghostPoints_iff {P : Finset X} {m : ℕ} {c : Fin m → X} {V : Fin m → Finset X}
    {ε : ℝ} {i : Fin m} {p : X} :
    p ∈ ghostPoints P c V ε i ↔
      p ∈ P ∧ p ∉ V i ∧ dist p (c i) ≤ Metric.infDist p (Set.range c) + 2 * ε := by
  classical
  simp [ghostPoints, and_assoc]

/-- Completeness of `ghostPoints` via Lemma 1: any point `p ∈ P \ V_i` having an `ε`-neighbor
`q ∈ V_i` belongs to `G^ε_i`. -/
theorem mem_ghostPoints_of_interCell_neighbor {P : Finset X} {m : ℕ} {c : Fin m → X}
    {V : Fin m → Finset X} (hV : IsVoronoiPartition P c V) {i : Fin m} {p q : X} {ε : ℝ}
    (hpP : p ∈ P) (hpNot : p ∉ V i) (hq : q ∈ V i) (hd : dist p q ≤ ε) :
    p ∈ ghostPoints P c V ε i := by
  obtain ⟨j, hpj⟩ := hV.cover p hpP
  exact mem_ghostPoints_iff.mpr ⟨hpP, hpNot, ghost_lemma_infDist hV hpj hq hd⟩

end GhostLemma

/-! ### Multiway Number Partitioning Load Balancing via `CslibFrontier` (`main.tex:484`) -/

section LoadBalancing

variable {X : Type*}

/-- Rational job weights `w_i = |V_i|` for multiway number partitioning of Voronoi cell sizes
across `N` processors (`main.tex:484`). -/
def voronoiCellWeights {m : ℕ} (V : Fin m → Finset X) : Fin m → ℚ :=
  fun i ↦ ((V i).card : ℚ)

/-- Graham's LPT assignment `f : Fin m → Fin N` of Voronoi cells to processors, directly reusing
`Cslib.Algorithms.Lean.Scheduling.lptSchedule` (`main.tex:484`). -/
noncomputable def voronoiLptAssignment {m : ℕ} (N : ℕ) [NeZero N] (V : Fin m → Finset X) :
    Fin m → Fin N :=
  Cslib.Algorithms.Lean.Scheduling.lptSchedule (m := N) (voronoiCellWeights V)

/-- Graham's sharp `(4/3 - 1/(3N))`-approximation bound for Voronoi cell load balancing
(`main.tex:484`), directly recalling `Cslib.Algorithms.Lean.Scheduling.makespan_lptSchedule_le`. -/
theorem voronoiLptAssignment_makespan_le {m : ℕ} (N : ℕ) [NeZero N] (V : Fin m → Finset X) :
    Cslib.Algorithms.Lean.Scheduling.makespan (voronoiCellWeights V)
        (voronoiLptAssignment N V) ≤
      (4 / 3 - 1 / (3 * (N : ℚ))) *
        Cslib.Algorithms.Lean.Scheduling.optMakespan N (voronoiCellWeights V) :=
  Cslib.Algorithms.Lean.Scheduling.makespan_lptSchedule_le (voronoiCellWeights V)
    fun i ↦ Nat.cast_nonneg (V i).card

/-- The `4/3`-approximation makespan bound cited at `main.tex:484`. -/
theorem voronoiLptAssignment_four_thirds {m : ℕ} (N : ℕ) [NeZero N] (V : Fin m → Finset X) :
    Cslib.Algorithms.Lean.Scheduling.makespan (voronoiCellWeights V)
        (voronoiLptAssignment N V) ≤
      (4 / 3 : ℚ) * Cslib.Algorithms.Lean.Scheduling.optMakespan N (voronoiCellWeights V) := by
  have hsharp := voronoiLptAssignment_makespan_le N V
  have hoptNonneg : 0 ≤ Cslib.Algorithms.Lean.Scheduling.optMakespan N (voronoiCellWeights V) := by
    obtain ⟨σ, hσ⟩ := Cslib.Algorithms.Lean.Scheduling.exists_makespan_eq_optMakespan
      (m := N) (voronoiCellWeights V)
    rw [← hσ]
    have h0 : 0 ≤
        Cslib.Algorithms.Lean.Scheduling.load (voronoiCellWeights V) σ ⟨0, NeZero.pos N⟩ := by
      rw [Cslib.Algorithms.Lean.Scheduling.load_def]
      exact Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (V i).card
    exact h0.trans (Cslib.Algorithms.Lean.Scheduling.load_le_makespan _ _ _)
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hcoeff : (4 / 3 - 1 / (3 * (N : ℚ))) ≤ (4 / 3 : ℚ) := by
    have hterm : (0 : ℚ) ≤ 1 / (3 * (N : ℚ)) := by positivity
    linarith
  exact hsharp.trans (mul_le_mul_of_nonneg_right hcoeff hoptNonneg)

end LoadBalancing

/-! ### Algorithms 5 & 6 (`landmark-coll`) and Ring Ghost Queries (`landmark-ring`) -/

section LandmarkingAlgorithms

variable {X : Type*} [MetricSpace X]

/-- Local Voronoi cell section `V^(k)_i = V_i ∩ P^(k)` held by processor `k` (`main.tex:474`). -/
noncomputable def localVoronoiSection {N m : ℕ} (chunks : Fin N → Finset X)
    (V : Fin m → Finset X) (i : Fin m) (k : Fin N) : Finset X := by
  classical exact V i ∩ chunks k

/-- Coalesced Voronoi cell `Ṽ_i = ⋃_{k=0}^{N-1} V^(k)_i` assembled in Algorithm 5
(`alg:inside`, `main.tex:409`). -/
noncomputable def coalescedVoronoiCell {N m : ℕ} (chunks : Fin N → Finset X)
    (V : Fin m → Finset X) (i : Fin m) : Finset X := by
  classical exact Finset.univ.biUnion fun k : Fin N ↦ localVoronoiSection chunks V i k

omit [MetricSpace X] in
/-- Exactness of Voronoi cell coalescing (`main.tex:409`): for any processor partition of `P` and
cell `V_i ⊆ P`, `Ṽ_i = V_i`. -/
theorem coalescedVoronoiCell_eq {P : Finset X} {N m : ℕ} {chunks : Fin N → Finset X}
    (hPart : IsProcessorPartition P chunks) {V : Fin m → Finset X}
    (hsub : ∀ i, V i ⊆ P) (i : Fin m) :
    coalescedVoronoiCell chunks V i = V i := by
  classical
  ext p
  simp only [coalescedVoronoiCell, localVoronoiSection, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_inter]
  constructor
  · rintro ⟨_, hpV, _⟩
    exact hpV
  · intro hpV
    obtain ⟨k, hpk⟩ := hPart.cover p (hsub i hpV)
    exact ⟨k, hpV, hpk⟩

/-- Voronoi center indices `C^(j) = f⁻¹(j)` assigned to processor `j` (`main.tex:391`). -/
def assignedCenters {N m : ℕ} (f : Fin m → Fin N) (j : Fin N) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ f i = j

/-- Intra-cell `ε`-neighbors computed by processor `j` in Algorithm 5 (`alg:inside`,
`main.tex:393, 408-414`): for each assigned cell `i ∈ f⁻¹(j)`, queries every `p ∈ Ṽ_i` against
the local cover tree `cellTrees i`. -/
def intraCellProcEdges {N m : ℕ} (chunks : Fin N → Finset X) (V : Fin m → Finset X)
    (f : Fin m → Fin N) (cellTrees : Fin m → Option (RadiusTree X)) (ε : ℝ)
    (j : Fin N) : Set (X × X) :=
  {pq | ∃ i ∈ assignedCenters f j,
    pq.2 ∈ coalescedVoronoiCell chunks V i ∧ pq.1 ∈ queryLocalTree (cellTrees i) pq.2 ε}

/-- Exactness of Algorithm 5 (`alg:inside`, `main.tex:376-416`): across all processors `j`, the
intra-cell phase computes exactly all same-cell `ε`-neighbor pairs. -/
theorem intraCell_exact {P : Finset X} {N m : ℕ} {chunks : Fin N → Finset X}
    (hPart : IsProcessorPartition P chunks) {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) (f : Fin m → Fin N)
    {cellTrees : Fin m → Option (RadiusTree X)}
    (hTrees : ∀ i, IsValidLocalTree (cellTrees i) (coalescedVoronoiCell chunks V i)) (ε : ℝ) :
    (⋃ j : Fin N, intraCellProcEdges chunks V f cellTrees ε j) =
      {pq | ∃ i : Fin m, pq.1 ∈ V i ∧ pq.2 ∈ V i ∧ dist pq.1 pq.2 ≤ ε} := by
  ext ⟨p, q⟩
  simp only [Set.mem_iUnion, intraCellProcEdges, assignedCenters, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, i, _, hqCoal, hpQuery⟩
    rw [coalescedVoronoiCell_eq hPart hV.subset i] at hqCoal
    rw [queryLocalTree_eq_ballIn (hTrees i), coalescedVoronoiCell_eq hPart hV.subset i,
      mem_ballIn_iff] at hpQuery
    exact ⟨i, hpQuery.1, hqCoal, by simpa [dist_comm] using hpQuery.2⟩
  · rintro ⟨i, hpV, hqV, hdpq⟩
    refine ⟨f i, i, rfl, ?_, ?_⟩
    · rwa [coalescedVoronoiCell_eq hPart hV.subset i]
    · rw [queryLocalTree_eq_ballIn (hTrees i), coalescedVoronoiCell_eq hPart hV.subset i,
        mem_ballIn_iff]
      exact ⟨hpV, by simpa [dist_comm] using hdpq⟩

/-- Replication-tree query `G(p) = B(p, d(p, C) + 2ε) ∩ C` in Algorithm 6
(`alg:landmark_coll`, `main.tex:435`). -/
noncomputable def repQueryCenters {m : ℕ} (repTree : Option (RadiusTree X))
    (c : Fin m → X) (ε : ℝ) (p : X) : Finset X :=
  queryLocalTree repTree p (Metric.infDist p (Set.range c) + 2 * ε)

/-- Points in processor `k`'s initial chunk `P^(k)` identified as `ε`-ghosts for cell `i` via
`repTree` (`main.tex:434-448`). -/
noncomputable def sentGhostSection {N m : ℕ} (chunks : Fin N → Finset X) (c : Fin m → X)
    (V : Fin m → Finset X) (repTree : Option (RadiusTree X)) (ε : ℝ)
    (i : Fin m) (k : Fin N) : Finset X := by
  classical
  exact (chunks k).filter fun p ↦ p ∉ V i ∧ c i ∈ repQueryCenters repTree c ε p

/-- Coalesced ghost set `G^ε_i` assembled on processor `f(i)` in Algorithm 6
(`alg:landmark_coll`, `main.tex:453`). -/
noncomputable def coalescedGhostPoints {N m : ℕ} (chunks : Fin N → Finset X) (c : Fin m → X)
    (V : Fin m → Finset X) (repTree : Option (RadiusTree X)) (ε : ℝ) (i : Fin m) : Finset X := by
  classical
  exact Finset.univ.biUnion fun k : Fin N ↦ sentGhostSection chunks c V repTree ε i k

/-- Exactness of collective ghost-point coalescing (`main.tex:433-453`): when `repTree` is a valid
cover tree on `C = {c_1, …, c_m}`, the coalesced ghost set equals `G^ε_i`. -/
theorem coalescedGhostPoints_eq_ghostPoints {P : Finset X} {N m : ℕ}
    {chunks : Fin N → Finset X} (hPart : IsProcessorPartition P chunks)
    {c : Fin m → X} {V : Fin m → Finset X} {repTree : Option (RadiusTree X)}
    (hRep : IsValidLocalTree repTree (by classical exact Finset.univ.image c))
    (ε : ℝ) (i : Fin m) :
    coalescedGhostPoints chunks c V repTree ε i = ghostPoints P c V ε i := by
  classical
  ext p
  simp only [coalescedGhostPoints, sentGhostSection, repQueryCenters, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_filter, queryLocalTree_eq_ballIn hRep, mem_ballIn_iff,
    Finset.mem_image, mem_ghostPoints_iff]
  constructor
  · rintro ⟨k, hpk, hpNotV, ⟨_, hdist⟩⟩
    exact ⟨hPart.subset k hpk, hpNotV, hdist⟩
  · rintro ⟨hpP, hpNotV, hdist⟩
    obtain ⟨k, hpk⟩ := hPart.cover p hpP
    exact ⟨k, hpk, hpNotV, ⟨⟨i, rfl⟩, hdist⟩⟩

/-- Inter-cell `ε`-neighbors computed by processor `j` in Algorithm 6 (`alg:landmark_coll`,
`main.tex:431, 452-457`): for each assigned cell `i ∈ f⁻¹(j)`, queries every ghost point
`p ∈ G^ε_i` against `cellTrees i` to find `(q, p) ∈ Ṽ_i × G^ε_i` with `d(q, p) ≤ ε`. -/
def collectiveGhostProcEdges {N m : ℕ} (chunks : Fin N → Finset X) (c : Fin m → X)
    (V : Fin m → Finset X) (f : Fin m → Fin N) (repTree : Option (RadiusTree X))
    (cellTrees : Fin m → Option (RadiusTree X)) (ε : ℝ) (j : Fin N) : Set (X × X) :=
  {qp | ∃ i ∈ assignedCenters f j,
    qp.2 ∈ coalescedGhostPoints chunks c V repTree ε i ∧
    qp.1 ∈ queryLocalTree (cellTrees i) qp.2 ε}

/-- **End-to-End Exactness of `landmark-coll`** (Algorithms 5 and 6, `main.tex:376-460, 469-509`):
the union of intra-cell edges from Algorithm 5 and collective ghost edges from Algorithm 6 across
all processors recovers the exact full `ε`-near neighbor graph `epsilonEdgeSet P ε`. -/
theorem landmarkColl_exact {P : Finset X} {N m : ℕ} {chunks : Fin N → Finset X}
    (hPart : IsProcessorPartition P chunks) {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) (f : Fin m → Fin N)
    {repTree : Option (RadiusTree X)}
    (hRep : IsValidLocalTree repTree (by classical exact Finset.univ.image c))
    {cellTrees : Fin m → Option (RadiusTree X)}
    (hTrees : ∀ i, IsValidLocalTree (cellTrees i) (coalescedVoronoiCell chunks V i)) (ε : ℝ) :
    (⋃ j : Fin N, intraCellProcEdges chunks V f cellTrees ε j) ∪
      (⋃ j : Fin N, collectiveGhostProcEdges chunks c V f repTree cellTrees ε j) =
      epsilonEdgeSet P ε := by
  ext ⟨q, p⟩
  rw [Set.mem_union, intraCell_exact hPart hV f hTrees ε]
  simp only [Set.mem_iUnion, collectiveGhostProcEdges, assignedCenters, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    coalescedGhostPoints_eq_ghostPoints hPart hRep ε,
    queryLocalTree_eq_ballIn (hTrees _), coalescedVoronoiCell_eq hPart hV.subset,
    mem_ballIn_iff, mem_ghostPoints_iff, mem_epsilonEdgeSet_iff]
  constructor
  · rintro (⟨i, hqV, hpV, hqp⟩ | ⟨_, i, _, ⟨hpP, _, _⟩, hqV, hpq⟩)
    · exact ⟨hV.subset i hqV, hV.subset i hpV, hqp⟩
    · exact ⟨hV.subset i hqV, hpP, by simpa [dist_comm] using hpq⟩
  · rintro ⟨hqP, hpP, hqp⟩
    obtain ⟨i, hqi⟩ := hV.cover q hqP
    by_cases hpi : p ∈ V i
    · exact Or.inl ⟨i, hqi, hpi, hqp⟩
    · refine Or.inr ⟨f i, i, rfl, ?_, hqi, by simpa [dist_comm] using hqp⟩
      have hghost := mem_ghostPoints_of_interCell_neighbor hV hpP hpi hqi
        (by simpa [dist_comm] using hqp)
      exact mem_ghostPoints_iff.mp hghost

/-- Intra-cell edges (Algorithm 5) and collective ghost edges (Algorithm 6) are pairwise disjoint:
every edge `(q, p) ∈ epsilonEdgeSet P ε` is reported in exactly one phase. -/
theorem landmarkColl_disjoint {P : Finset X} {N m : ℕ} {chunks : Fin N → Finset X}
    (hPart : IsProcessorPartition P chunks) {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) (f : Fin m → Fin N)
    {repTree : Option (RadiusTree X)}
    (hRep : IsValidLocalTree repTree (by classical exact Finset.univ.image c))
    {cellTrees : Fin m → Option (RadiusTree X)}
    (hTrees : ∀ i, IsValidLocalTree (cellTrees i) (coalescedVoronoiCell chunks V i)) (ε : ℝ) :
    Disjoint (⋃ j : Fin N, intraCellProcEdges chunks V f cellTrees ε j)
      (⋃ j : Fin N, collectiveGhostProcEdges chunks c V f repTree cellTrees ε j) := by
  rw [Set.disjoint_left]
  rintro ⟨q, p⟩ hIntra hGhost
  rw [intraCell_exact hPart hV f hTrees ε] at hIntra
  obtain ⟨i, hqi, hpi, _⟩ := hIntra
  simp only [Set.mem_iUnion, collectiveGhostProcEdges, assignedCenters, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    coalescedGhostPoints_eq_ghostPoints hPart hRep ε,
    queryLocalTree_eq_ballIn (hTrees _), coalescedVoronoiCell_eq hPart hV.subset,
    mem_ballIn_iff, mem_ghostPoints_iff] at hGhost
  obtain ⟨_, l, _, ⟨_, hpNotVl, _⟩, hql, _⟩ := hGhost
  have hil : i = l := by
    by_contra hne
    exact Finset.disjoint_left.mp (hV.disjoint hne) hqi hql
  subst hil
  exact hpNotVl hpi

/-- Set of Voronoi center points `{c_i : f(i) = j}` assigned to processor `j`
(`C^(j)` at `main.tex:391`). -/
noncomputable def assignedCenterPoints {N m : ℕ} (c : Fin m → X) (f : Fin m → Fin N)
    (j : Fin N) : Finset X := by
  classical exact (assignedCenters f j).image c

/-- Inter-cell `ε`-neighbors computed by processor `j` in Ring Ghost Queries (`landmark-ring`,
`main.tex:510-511`, repaired to query against the assigned-center tree `T(C^(j))` over all `N`
ring shifts). -/
def ringGhostProcEdges {N m : ℕ} (hN : 0 < N) (chunks : Fin N → Finset X) (c : Fin m → X)
    (V : Fin m → Finset X) (f : Fin m → Fin N)
    (centerTrees : Fin N → Option (RadiusTree X))
    (cellTrees : Fin m → Option (RadiusTree X)) (ε : ℝ) (j : Fin N) : Set (X × X) :=
  ⋃ step ∈ Finset.range N,
    {qp | qp.2 ∈ ringState hN chunks step j ∧
      ∃ i ∈ assignedCenters f j,
        qp.2 ∉ V i ∧
        c i ∈ queryLocalTree (centerTrees j) qp.2 (Metric.infDist qp.2 (Set.range c) + 2 * ε) ∧
        qp.1 ∈ queryLocalTree (cellTrees i) qp.2 ε}

/-- **End-to-End Exactness of `landmark-ring`** (`main.tex:510-511`, repaired to use assigned
centers `C^(j)`): combining Algorithm 5 and Ring Ghost Queries over `N` shifts recovers the exact
full `ε`-near neighbor graph `epsilonEdgeSet P ε`. -/
theorem landmarkRing_exact {P : Finset X} {N m : ℕ} (hN : 0 < N) {chunks : Fin N → Finset X}
    (hPart : IsProcessorPartition P chunks) {c : Fin m → X} {V : Fin m → Finset X}
    (hV : IsVoronoiPartition P c V) (f : Fin m → Fin N)
    {centerTrees : Fin N → Option (RadiusTree X)}
    (hCenters : ∀ j, IsValidLocalTree (centerTrees j) (assignedCenterPoints c f j))
    {cellTrees : Fin m → Option (RadiusTree X)}
    (hTrees : ∀ i, IsValidLocalTree (cellTrees i) (coalescedVoronoiCell chunks V i)) (ε : ℝ) :
    (⋃ j : Fin N, intraCellProcEdges chunks V f cellTrees ε j) ∪
      (⋃ j : Fin N, ringGhostProcEdges hN chunks c V f centerTrees cellTrees ε j) =
      epsilonEdgeSet P ε := by
  classical
  ext ⟨q, p⟩
  rw [Set.mem_union, intraCell_exact hPart hV f hTrees ε]
  simp only [Set.mem_iUnion, ringGhostProcEdges, Finset.mem_range, Set.mem_ofPred_eq,
    ringState_eq_chunk hN chunks, queryLocalTree_eq_ballIn (hCenters _),
    queryLocalTree_eq_ballIn (hTrees _), coalescedVoronoiCell_eq hPart hV.subset,
    mem_ballIn_iff, assignedCenterPoints, assignedCenters, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_epsilonEdgeSet_iff]
  constructor
  · rintro (⟨i, hqV, hpV, hqp⟩ | ⟨_, _, _, hpChunk, i, _, _, _, hqV, hpq⟩)
    · exact ⟨hV.subset i hqV, hV.subset i hpV, hqp⟩
    · exact ⟨hV.subset i hqV, hPart.subset _ hpChunk, by simpa [dist_comm] using hpq⟩
  · rintro ⟨hqP, hpP, hqp⟩
    obtain ⟨i, hqi⟩ := hV.cover q hqP
    by_cases hpi : p ∈ V i
    · exact Or.inl ⟨i, hqi, hpi, hqp⟩
    · obtain ⟨k, hpk⟩ := hPart.cover p hpP
      let j : Fin N := f i
      let step : ℕ := (k.val + N - j.val) % N
      have hstepLt : step < N := Nat.mod_lt _ hN
      have hidx : ringChunkIdx N hN step j = k := ringChunkIdx_sub_add hN j k
      have hghost := mem_ghostPoints_of_interCell_neighbor hV hpP hpi hqi
        (by simpa [dist_comm] using hqp)
      have hdist := (mem_ghostPoints_iff.mp hghost).2.2
      exact Or.inr ⟨j, step, hstepLt, by rwa [hidx], i, rfl, hpi, ⟨⟨i, rfl, rfl⟩, hdist⟩, hqi,
        by simpa [dist_comm] using hqp⟩

/-- Concrete 2-processor witness of the center-set discrepancy at `main.tex:511`: using the literal
initial-chunk intersection `C ∩ P^(j)` instead of assigned centers `C^(j)` to build processor
`j`'s local center tree causes `landmark-ring` to miss the inter-cell `ε`-neighbor `(2, 3)`. -/
theorem counterexample_ringGhost_initialCenters_incomplete :
    let P : Finset ℝ := {0, 1, 2, 3}
    let chunks : Fin 2 → Finset ℝ := ![{0, 1}, {2, 3}]
    let c : Fin 2 → ℝ := ![2, 3]
    let V : Fin 2 → Finset ℝ := voronoiCell P c
    let f : Fin 2 → Fin 2 := id
    let initCenterTrees : Fin 2 → Option (RadiusTree ℝ) := fun j ↦
      buildLocalTree (Finset.univ.image c ∩ chunks j) 1 le_rfl
    let cellTrees : Fin 2 → Option (RadiusTree ℝ) := fun i ↦
      buildLocalTree (coalescedVoronoiCell chunks V i) 1 le_rfl
    IsProcessorPartition P chunks ∧
    IsVoronoiPartition P c V ∧
    ((2 : ℝ), (3 : ℝ)) ∈ epsilonEdgeSet P 1 ∧
    ((2 : ℝ), (3 : ℝ)) ∉ (⋃ j : Fin 2, intraCellProcEdges chunks V f cellTrees 1 j) ∪
      (⋃ j : Fin 2, ringGhostProcEdges (by decide : 0 < 2) chunks c V f initCenterTrees
        cellTrees 1 j) := by
  intro P chunks c V f initCenterTrees cellTrees
  have hPart : IsProcessorPartition P chunks := {
    subset := by
      intro j
      fin_cases j <;> simp [P, chunks, Finset.subset_iff]
    disjoint := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [chunks] at hij ⊢
    cover := by
      intro p hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp [chunks]⟩
      · exact ⟨0, by simp [chunks]⟩
      · exact ⟨1, by simp [chunks]⟩
      · exact ⟨1, by simp [chunks]⟩
  }
  have hV : IsVoronoiPartition P c V := isVoronoiPartition_voronoiCell P (by decide) c
  have hTrees : ∀ i, IsValidLocalTree (cellTrees i) (coalescedVoronoiCell chunks V i) :=
    fun i ↦ buildLocalTree_isValid _ 1 le_rfl
  have hInitTrees : ∀ j, IsValidLocalTree (initCenterTrees j) (Finset.univ.image c ∩ chunks j) :=
    fun j ↦ buildLocalTree_isValid _ 1 le_rfl
  have h2V0 : (2 : ℝ) ∈ V 0 := by
    refine mem_voronoiCell_iff.mpr ⟨by simp [P], fun j ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j <;> norm_num [c, Real.dist_eq]
    · exact (Nat.not_lt_zero j.val hj).elim
  have h3V1 : (3 : ℝ) ∈ V 1 := by
    refine mem_voronoiCell_iff.mpr ⟨by simp [P], fun j ↦ ?_, fun j hj ↦ ?_⟩
    · fin_cases j <;> norm_num [c, Real.dist_eq]
    · have hj0 : j = 0 := by ext; omega
      subst hj0
      norm_num [c, Real.dist_eq]
  have h3NotV0 : (3 : ℝ) ∉ V 0 := Finset.disjoint_right.mp (hV.disjoint (by decide)) h3V1
  have h2NotV1 : (2 : ℝ) ∉ V 1 := Finset.disjoint_left.mp (hV.disjoint (by decide)) h2V0
  refine ⟨hPart, hV, ?_, ?_⟩
  · refine mem_epsilonEdgeSet_iff.mpr ⟨by simp [P], by simp [P], ?_⟩
    norm_num [Real.dist_eq]
  · rintro (hIntra | hGhost)
    · rw [intraCell_exact hPart hV f hTrees 1] at hIntra
      obtain ⟨i, h2i, h3i, _⟩ := hIntra
      fin_cases i
      · exact h3NotV0 h3i
      · exact h2NotV1 h2i
    · simp only [Set.mem_iUnion, ringGhostProcEdges, Finset.mem_range, Set.mem_ofPred_eq,
        queryLocalTree_eq_ballIn (hInitTrees _), queryLocalTree_eq_ballIn (hTrees _),
        coalescedVoronoiCell_eq hPart hV.subset, mem_ballIn_iff, assignedCenters,
        Finset.mem_filter, Finset.mem_univ, true_and, f, id_eq] at hGhost
      obtain ⟨j, _, _, _, i, hij, _, ⟨hmemInter, _⟩, h2i, _⟩ := hGhost
      subst hij
      fin_cases i
      · have h2Chunk0 : (2 : ℝ) ∈ chunks 0 := (Finset.mem_inter.mp hmemInter).2
        simp [chunks] at h2Chunk0
      · exact h2NotV1 h2i

end LandmarkingAlgorithms

end Papers.arxiv_2510_14147
