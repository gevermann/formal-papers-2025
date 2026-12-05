module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenxin Li, Shuibing He, Jiahao Guo,
   Xuechen Zhang, Xian-He Sun, Gang Chen, "CRouting: Reducing Expensive Distance Calls in
   Graph-Based Approximate Nearest Neighbor Search", arXiv:2509.00365,
   https://arxiv.org/abs/2509.00365. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2509_00365.Geometry

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph-Based Greedy Search and CRouting Algorithms (Algorithms 1 & 2)

This module formalizes Algorithm 1 (`alg:search`, Section 2.1, `main.tex:487-518`), the
pruning-only variant `CRouting_O` (Section 5.1, `main.tex:1023`), and Algorithm 2
(`alg:search_ours`, Section 4.2, `main.tex:861-900`) of
*CRouting: Reducing Expensive Distance Calls in Graph-Based Approximate Nearest Neighbor Search*
(`arXiv:2509.00365`).

## Main definitions

* `Papers.arxiv_2509_00365.ProximityGraph`: finite proximity graph `(V, pos, neighbors)`
  embedding vertices into a metric/Euclidean space `E`.
* `Papers.arxiv_2509_00365.SearchState`: mutable state `(candidates, topResults, visited,
  pruned, distCalls, prunedCount)` of greedy / CRouting search.
* `Papers.arxiv_2509_00365.greedySearch`: Algorithm 1 (Greedy Search, `alg:search`).
* `Papers.arxiv_2509_00365.croutingSearch`: Algorithm 2 (CRouting with pruning and error
  correction, `alg:search_ours`).
* `Papers.arxiv_2509_00365.croutingPruneOnlySearch`: pruning-only variant `CRouting_O`.

## Main results

* `Papers.arxiv_2509_00365.greedySearch_terminates`,
  `Papers.arxiv_2509_00365.croutingSearch_terminates`:
  termination of Algorithms 1 and 2 on any finite proximity graph within `Fintype.card V`
  outer iterations, with exact distance-call accounting `distCalls + 1 = visited.card`.
* `Papers.arxiv_2509_00365.crouting_error_correction_revisit`:
  error-correction guarantee (`main.tex:836-843, 852-855`): any previously pruned, unvisited
  vertex is never pruned a second time when reached along an alternative path; it is marked
  visited and evaluated using its exact distance.
* `Papers.arxiv_2509_00365.crouting_eq_greedy_of_lowerBound`,
  `Papers.arxiv_2509_00365.crouting_triangle_eq_greedy`:
  exact lockstep simulation theorem — whenever the distance estimator is a valid lower bound
  (in particular, `cosineEst 0`, the triangle-inequality estimator of Equation 2), Algorithm 2
  returns the identical top-results set `T` as Algorithm 1 while performing
  `distCalls_CRouting = distCalls_Greedy - |pruned \ visited| ≤ distCalls_Greedy` exact
  distance calls.
* `Papers.arxiv_2509_00365.witness_triangle_strict_savings`,
  `Papers.arxiv_2509_00365.witness_error_correction_recovers_nearest`:
  concrete non-degenerate Euclidean witnesses in `EuclideanSpace ℝ (Fin 2)` demonstrating
  (1) strict distance-call reduction with `Recall@1 = 1` and (2) false-negative pruning by
  `CRouting_O` (`Recall@1 = 0`) vs. full recovery (`Recall@1 = 1`) with strictly fewer
  distance calls than Greedy Search by `CRouting` (Algorithm 2).
-/

public section

namespace Papers.arxiv_2509_00365

open scoped RealInnerProductSpace

/-! ### Proximity Graphs, Search State, and Deterministic Priority-Queue Operations -/

/-- A proximity graph with vertex set `V`, embedding `pos : V → E`, and adjacency list
`neighbors : V → List V`. -/
@[ext]
structure ProximityGraph (V E : Type*) where
  /-- Feature-vector embedding of each vertex into `E`. -/
  pos : V → E
  /-- Outgoing neighbor list of each vertex. -/
  neighbors : V → List V

/-- State of graph-based ANNS greedy search (Algorithms 1 & 2, `main.tex:487-518, 861-900`). -/
@[ext]
structure SearchState (V : Type*) where
  /-- Candidate priority queue `C` of vertices awaiting expansion. -/
  candidates : Finset V
  /-- Top-results priority queue `T` of the closest vertices found so far. -/
  topResults : Finset V
  /-- Set of vertices whose exact distance to the query has been evaluated (plus seed `p`). -/
  visited : Finset V
  /-- Set of vertices pruned by CRouting's estimator (`alg:search_ours`, line 12). -/
  pruned : Finset V
  /-- Count of exact neighbor-to-query distance computations executed in the search loop. -/
  distCalls : ℕ
  /-- Count of pruning events executed by the routing strategy. -/
  prunedCount : ℕ

/-- Initial state `{p}` for both Algorithm 1 (`alg:search`, line 1) and Algorithm 2
(`alg:search_ours`, line 1). -/
def initSearchState {V : Type*} (p : V) : SearchState V where
  candidates := {p}
  topResults := {p}
  visited := {p}
  pruned := ∅
  distCalls := 0
  prunedCount := 0

section PriorityQueueOps

variable {V E : Type*} [LinearOrder V] [PseudoMetricSpace E]

/-- Lexicographic key `(dist (pos v) q, v)` used for deterministic min/max extraction from
priority queues `C` and `T`. -/
noncomputable def distKey (pos : V → E) (q : E) (v : V) : ℝ ×ₗ V :=
  toLex (dist (pos v) q, v)

/-- Nearest vertex to `q` in a nonempty finite set `s`, breaking ties by vertex order. -/
noncomputable def nearestVertex (pos : V → E) (q : E) (s : Finset V) (hs : s.Nonempty) : V := by
  classical
  exact (ofLex ((s.image (distKey pos q)).min' (hs.image _))).2

/-- Farthest vertex from `q` in a nonempty finite set `s`, breaking ties by vertex order. -/
noncomputable def farthestVertex (pos : V → E) (q : E) (s : Finset V) (hs : s.Nonempty) : V := by
  classical
  exact (ofLex ((s.image (distKey pos q)).max' (hs.image _))).2

/-- Current upper bound `upper_bound` equal to the farthest distance to `q` in `T`
(`alg:search` line 4, `alg:search_ours` line 4). Defaults to `0` if `T` is empty. -/
noncomputable def upperBound (pos : V → E) (q : E) (T : Finset V) : ℝ :=
  if h : T.Nonempty then dist (pos (farthestVertex pos q T h)) q else 0

/-- Resizes `T` to capacity `efs` by removing its farthest vertex when `|T| > efs`
(`alg:search` lines 12-13, `alg:search_ours` lines 16-17). -/
noncomputable def resizeTopResults (pos : V → E) (q : E) (efs : ℕ) (T : Finset V) : Finset V :=
  if h : efs < T.card ∧ T.Nonempty then
    T.erase (farthestVertex pos q T h.2)
  else
    T

/-- `nearestVertex` belongs to `s`. -/
theorem nearestVertex_mem (pos : V → E) (q : E) (s : Finset V) (hs : s.Nonempty) :
    nearestVertex pos q s hs ∈ s := by
  classical
  unfold nearestVertex
  have hmem : (s.image (distKey pos q)).min' (hs.image _) ∈ s.image (distKey pos q) :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
  have hu_eq : u = (ofLex ((s.image (distKey pos q)).min' (hs.image _))).2 := by
    rw [← heq]; rfl
  exact hu_eq ▸ hu

/-- Every element of `s` has distance to `q` at least that of `nearestVertex`. -/
theorem dist_nearestVertex_le (pos : V → E) (q : E) (s : Finset V) (hs : s.Nonempty)
    {v : V} (hv : v ∈ s) :
    dist (pos (nearestVertex pos q s hs)) q ≤ dist (pos v) q := by
  classical
  set m := (s.image (distKey pos q)).min' (hs.image _)
  have hmem : m ∈ s.image (distKey pos q) := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨u, _, heq⟩
  have hu : nearestVertex pos q s hs = u := by
    unfold nearestVertex
    change (ofLex m).2 = u
    rw [← heq]; rfl
  rw [hu]
  have hle : distKey pos q u ≤ distKey pos q v := by
    rw [heq]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)
  rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heqd, _⟩
  · exact hlt.le
  · exact heqd.le

/-- `farthestVertex` belongs to `s`. -/
theorem farthestVertex_mem (pos : V → E) (q : E) (s : Finset V) (hs : s.Nonempty) :
    farthestVertex pos q s hs ∈ s := by
  classical
  unfold farthestVertex
  have hmem : (s.image (distKey pos q)).max' (hs.image _) ∈ s.image (distKey pos q) :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
  have hu_eq : u = (ofLex ((s.image (distKey pos q)).max' (hs.image _))).2 := by
    rw [← heq]; rfl
  exact hu_eq ▸ hu

/-- Every element of `s` has distance to `q` at most that of `farthestVertex`. -/
theorem le_dist_farthestVertex (pos : V → E) (q : E) (s : Finset V) (hs : s.Nonempty)
    {v : V} (hv : v ∈ s) :
    dist (pos v) q ≤ dist (pos (farthestVertex pos q s hs)) q := by
  classical
  set m := (s.image (distKey pos q)).max' (hs.image _)
  have hmem : m ∈ s.image (distKey pos q) := Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨u, _, heq⟩
  have hu : farthestVertex pos q s hs = u := by
    unfold farthestVertex
    change (ofLex m).2 = u
    rw [← heq]; rfl
  rw [hu]
  have hle : distKey pos q v ≤ distKey pos q u := by
    rw [heq]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hv)
  rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heqd, _⟩
  · exact hlt.le
  · exact heqd.le

/-- Every element of `T` has distance to `q` at most `upperBound pos q T`. -/
theorem dist_le_upperBound (pos : V → E) (q : E) {T : Finset V} {v : V} (hv : v ∈ T) :
    dist (pos v) q ≤ upperBound pos q T := by
  have hT : T.Nonempty := ⟨v, hv⟩
  unfold upperBound
  simp only [hT, ↓reduceDIte]
  exact le_dist_farthestVertex pos q T hT hv

/-- On a singleton `{p}`, `upperBound pos q {p} = dist (pos p) q`. -/
theorem upperBound_singleton (pos : V → E) (q : E) (p : V) :
    upperBound pos q {p} = dist (pos p) q := by
  unfold upperBound
  have hne : ({p} : Finset V).Nonempty := Finset.singleton_nonempty p
  simp only [hne, ↓reduceDIte]
  have hmem := farthestVertex_mem pos q {p} hne
  rw [Finset.mem_singleton.mp hmem]

/-- On a singleton `{p}`, `nearestVertex` returns `p`. -/
theorem nearestVertex_singleton (pos : V → E) (q : E) (p : V) :
    nearestVertex pos q {p} (Finset.singleton_nonempty p) = p :=
  Finset.mem_singleton.mp (nearestVertex_mem pos q {p} (Finset.singleton_nonempty p))

/-- `resizeTopResults` always returns a subset of `T`. -/
theorem resizeTopResults_subset (pos : V → E) (q : E) (efs : ℕ) (T : Finset V) :
    resizeTopResults pos q efs T ⊆ T := by
  unfold resizeTopResults
  split_ifs with h
  · exact Finset.erase_subset _ _
  · exact Finset.Subset.rfl

/-- Inserting `n` into a nonempty set `T` and resizing to `efs ≥ 1` preserves nonemptiness. -/
theorem resizeTopResults_insert_nonempty (pos : V → E) (q : E) {efs : ℕ} (hefs : 1 ≤ efs)
    (T : Finset V) (n : V) : (resizeTopResults pos q efs (insert n T)).Nonempty := by
  unfold resizeTopResults
  split_ifs with h
  · have hmem : farthestVertex pos q (insert n T) h.2 ∈ insert n T :=
      farthestVertex_mem pos q (insert n T) h.2
    have hcard : 0 < ((insert n T).erase (farthestVertex pos q (insert n T) h.2)).card := by
      rw [Finset.card_erase_of_mem hmem]
      omega
    exact Finset.card_pos.mp hcard
  · exact Finset.insert_nonempty n T

/-- If `T.card ≤ efs`, then `(resizeTopResults pos q efs (insert n T)).card ≤ efs`. -/
theorem card_resizeTopResults_insert_le (pos : V → E) (q : E) {efs : ℕ}
    {T : Finset V} (hT : T.card ≤ efs) (n : V) :
    (resizeTopResults pos q efs (insert n T)).card ≤ efs := by
  unfold resizeTopResults
  split_ifs with h
  · have hmem := farthestVertex_mem pos q (insert n T) h.2
    rw [Finset.card_erase_of_mem hmem]
    have hle : (insert n T).card ≤ T.card + 1 := Finset.card_insert_le n T
    omega
  · exact le_of_not_gt fun hgt ↦ h ⟨hgt, Finset.insert_nonempty n T⟩

/-- Once `efs ≤ T.card`, inserting `n` and resizing preserves `efs ≤ card`. -/
theorem le_card_resizeTopResults_insert (pos : V → E) (q : E) {efs : ℕ}
    {T : Finset V} (hT : efs ≤ T.card) (n : V) :
    efs ≤ (resizeTopResults pos q efs (insert n T)).card := by
  unfold resizeTopResults
  split_ifs with h
  · have hmem := farthestVertex_mem pos q (insert n T) h.2
    rw [Finset.card_erase_of_mem hmem]
    omega
  · exact hT.trans (Finset.card_le_card (Finset.subset_insert n T))

/-- Monotonicity of `upperBound` when inserting a closer node `n` and resizing `T`:
if `dist (pos n) q ≤ upperBound pos q T`, then
`upperBound pos q (resizeTopResults pos q efs (insert n T)) ≤ upperBound pos q T`. -/
theorem upperBound_resizeTopResults_insert_le (pos : V → E) (q : E) {efs : ℕ} (hefs : 1 ≤ efs)
    {T : Finset V} (n : V) (hn : dist (pos n) q ≤ upperBound pos q T) :
    upperBound pos q (resizeTopResults pos q efs (insert n T)) ≤ upperBound pos q T := by
  set T' := resizeTopResults pos q efs (insert n T)
  have hT' : T'.Nonempty := resizeTopResults_insert_nonempty pos q hefs T n
  unfold upperBound
  simp only [hT', ↓reduceDIte]
  have hmem : farthestVertex pos q T' hT' ∈ insert n T :=
    resizeTopResults_subset pos q efs (insert n T) (farthestVertex_mem pos q T' hT')
  rcases Finset.mem_insert.mp hmem with heq | hmemT
  · rw [heq]; exact hn
  · exact dist_le_upperBound pos q hmemT

/-- Inserting a strictly closer vertex `n` (`dist (pos n) q < upperBound pos q T`) into a
nonempty `T` ensures `n` survives `resizeTopResults`. -/
theorem mem_resizeTopResults_insert_of_lt (pos : V → E) (q : E) (efs : ℕ)
    {T : Finset V} (hT : T.Nonempty) {n : V} (hn : dist (pos n) q < upperBound pos q T) :
    n ∈ resizeTopResults pos q efs (insert n T) := by
  unfold resizeTopResults
  split_ifs with h
  · rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_insert_self n T⟩
    intro heq
    have hfar_T : farthestVertex pos q T hT ∈ insert n T :=
      Finset.mem_insert_of_mem (farthestVertex_mem pos q T hT)
    have hle := le_dist_farthestVertex pos q (insert n T) h.2 hfar_T
    rw [← heq] at hle
    have hub : upperBound pos q T = dist (pos (farthestVertex pos q T hT)) q := by
      unfold upperBound
      simp only [hT, ↓reduceDIte]
    linarith
  · exact Finset.mem_insert_self n T

end PriorityQueueOps

/-! ### Algorithms 1 & 2 (`alg:search`, `alg:search_ours`, and `CRouting_O`) -/

section SearchAlgorithms

variable {V E : Type*} [LinearOrder V] [PseudoMetricSpace E]

/-- Neighbor-processing step of Algorithm 1 (`alg:search`, `main.tex:503-514`). -/
noncomputable def greedyNeighborStep (G : ProximityGraph V E) (q : E) (efs : ℕ)
    (_c : V) (st : SearchState V) (n : V) : SearchState V :=
  if n ∈ st.visited then
    st
  else
    let ub := upperBound G.pos q st.topResults
    let stVis : SearchState V :=
      { st with visited := insert n st.visited, distCalls := st.distCalls + 1 }
    if dist (G.pos n) q < ub ∨ st.topResults.card < efs then
      let T' := resizeTopResults G.pos q efs (insert n st.topResults)
      { stVis with candidates := insert n stVis.candidates, topResults := T' }
    else
      stVis

/-- Neighbor-processing step of Algorithm 2 (`alg:search_ours`, `main.tex:877-896`),
parameterized by the approximate distance estimator `appx c n`. -/
noncomputable def croutingNeighborStep (appx : V → V → ℝ) (G : ProximityGraph V E)
    (q : E) (efs : ℕ) (c : V) (st : SearchState V) (n : V) : SearchState V :=
  if n ∈ st.visited then
    st
  else
    let ub := upperBound G.pos q st.topResults
    if n ∉ st.pruned ∧ efs ≤ st.topResults.card ∧ ub ≤ appx c n then
      { st with pruned := insert n st.pruned, prunedCount := st.prunedCount + 1 }
    else
      let stVis : SearchState V :=
        { st with visited := insert n st.visited, distCalls := st.distCalls + 1 }
      if dist (G.pos n) q < ub ∨ st.topResults.card < efs then
        let T' := resizeTopResults G.pos q efs (insert n st.topResults)
        { stVis with candidates := insert n stVis.candidates, topResults := T' }
      else
        stVis

/-- Neighbor-processing step of the pruning-only ablation `CRouting_O`
(Section 5.1, `main.tex:1023`), where pruned nodes are permanently discarded (`visited`). -/
noncomputable def pruneOnlyNeighborStep (appx : V → V → ℝ) (G : ProximityGraph V E)
    (q : E) (efs : ℕ) (c : V) (st : SearchState V) (n : V) : SearchState V :=
  if n ∈ st.visited then
    st
  else
    let ub := upperBound G.pos q st.topResults
    if efs ≤ st.topResults.card ∧ ub ≤ appx c n then
      { st with
        visited := insert n st.visited
        pruned := insert n st.pruned
        prunedCount := st.prunedCount + 1 }
    else
      let stVis : SearchState V :=
        { st with visited := insert n st.visited, distCalls := st.distCalls + 1 }
      if dist (G.pos n) q < ub ∨ st.topResults.card < efs then
        let T' := resizeTopResults G.pos q efs (insert n st.topResults)
        { stVis with candidates := insert n stVis.candidates, topResults := T' }
      else
        stVis

/-- Stopping predicate of the outer while loop (`alg:search` lines 2 & 5-6; `alg:search_ours`
lines 2 & 5-6): either `C` is empty or the nearest candidate in `C` is strictly farther from `q`
than `upper_bound`. -/
def isHalted (G : ProximityGraph V E) (q : E) (st : SearchState V) : Prop :=
  ∀ hC : st.candidates.Nonempty,
    upperBound G.pos q st.topResults < dist (G.pos (nearestVertex G.pos q st.candidates hC)) q

/-- One outer while-loop iteration (`alg:search` lines 2-14, `alg:search_ours` lines 2-17). -/
noncomputable def outerStep
    (neighborStep : ProximityGraph V E → E → ℕ → V → SearchState V → V → SearchState V)
    (G : ProximityGraph V E) (q : E) (efs : ℕ) (st : SearchState V) : SearchState V :=
  if hC : st.candidates.Nonempty then
    let c := nearestVertex G.pos q st.candidates hC
    let ub := upperBound G.pos q st.topResults
    if ub < dist (G.pos c) q then
      st
    else
      let stPop : SearchState V := { st with candidates := st.candidates.erase c }
      (G.neighbors c).foldl (neighborStep G q efs c) stPop
  else
    st

/-- `outerStep` is a fixed point on halted states. -/
theorem outerStep_of_isHalted
    (neighborStep : ProximityGraph V E → E → ℕ → V → SearchState V → V → SearchState V)
    (G : ProximityGraph V E) (q : E) (efs : ℕ) {st : SearchState V}
    (h : isHalted G q st) : outerStep neighborStep G q efs st = st := by
  unfold outerStep
  split_ifs with hC
  · dsimp only
    have hlt := h hC
    simp only [hlt, ↓reduceIte]
  · rfl

/-- Iterating `outerStep` on a halted state does not change the state. -/
theorem outerStep_iterate_of_isHalted
    (neighborStep : ProximityGraph V E → E → ℕ → V → SearchState V → V → SearchState V)
    (G : ProximityGraph V E) (q : E) (efs : ℕ) {st : SearchState V}
    (h : isHalted G q st) (k : ℕ) : (outerStep neighborStep G q efs)^[k] st = st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, outerStep_of_isHalted _ _ _ _ h, ih]

/-- Algorithm 1 (`alg:search`, `main.tex:487-518`): Greedy Search on a finite proximity graph,
running for `Fintype.card V` outer iterations (proved sufficient for termination). -/
noncomputable def greedySearch [Fintype V] (G : ProximityGraph V E) (q : E) (p : V) (efs : ℕ) :
    SearchState V :=
  (outerStep greedyNeighborStep G q efs)^[Fintype.card V] (initSearchState p)

/-- Algorithm 2 (`alg:search_ours`, `main.tex:861-900`): CRouting Graph Search with estimator
`appx` and error correction on a finite proximity graph. -/
noncomputable def croutingSearch [Fintype V] (appx : V → V → ℝ) (G : ProximityGraph V E)
    (q : E) (p : V) (efs : ℕ) : SearchState V :=
  (outerStep (croutingNeighborStep appx) G q efs)^[Fintype.card V] (initSearchState p)

/-- CRouting Graph Search instantiated with CRouting's Law-of-Cosines estimator `cosineEst θ`
(Sections 3.3 and 4.2, `main.tex:753-755, 801-810, 883`). -/
noncomputable def croutingCosineSearch [Fintype V] (θ : ℝ) (G : ProximityGraph V E)
    (q : E) (p : V) (efs : ℕ) : SearchState V :=
  croutingSearch (fun c n ↦ cosineEst θ (G.pos c) (G.pos n) q) G q p efs

/-- Pruning-only variant `CRouting_O` (Section 5.1, `main.tex:1023`) on a finite proximity graph. -/
noncomputable def croutingPruneOnlySearch [Fintype V] (appx : V → V → ℝ) (G : ProximityGraph V E)
    (q : E) (p : V) (efs : ℕ) : SearchState V :=
  (outerStep (pruneOnlyNeighborStep appx) G q efs)^[Fintype.card V] (initSearchState p)

/-! ### Error-Correction Guarantee (Section 4.2, `main.tex:836-843, 852-855`) -/

/-- Error-correction revisit theorem (`main.tex:836-843, 852-855, 882-895`):
if a vertex `n` was previously marked `pruned` (`n ∈ st.pruned`) and has not yet been
exact-evaluated (`n ∉ st.visited`), then on its next encounter from any expanded node `c`,
`croutingNeighborStep` never prunes `n` again; it unconditionally marks `n` as `visited`,
increments `distCalls` by `1`, and inserts `n` into `C` and `T` whenever
`dist (G.pos n) q < upperBound G.pos q st.topResults ∨ st.topResults.card < efs`. -/
theorem crouting_error_correction_revisit (appx : V → V → ℝ) (G : ProximityGraph V E)
    (q : E) (efs : ℕ) (c : V) (st : SearchState V) {n : V}
    (hnotvis : n ∉ st.visited) (hpruned : n ∈ st.pruned) :
    let st' := croutingNeighborStep appx G q efs c st n
    n ∈ st'.visited ∧
    st'.distCalls = st.distCalls + 1 ∧
    st'.prunedCount = st.prunedCount ∧
    ((dist (G.pos n) q < upperBound G.pos q st.topResults ∨ st.topResults.card < efs) →
      n ∈ st'.candidates ∧
      st'.topResults = resizeTopResults G.pos q efs (insert n st.topResults)) := by
  dsimp only
  unfold croutingNeighborStep
  simp only [hnotvis, ↓reduceIte]
  have hcond : ¬ (n ∉ st.pruned ∧ efs ≤ st.topResults.card ∧
      upperBound G.pos q st.topResults ≤ appx c n) := fun h ↦ h.1 hpruned
  simp only [hcond, ↓reduceIte]
  split_ifs with hgood
  · exact ⟨Finset.mem_insert_self n st.visited, rfl, rfl,
      fun _ ↦ ⟨Finset.mem_insert_self n st.candidates, rfl⟩⟩
  · exact ⟨Finset.mem_insert_self n st.visited, rfl, rfl, fun h ↦ absurd h hgood⟩

/-! ### Structural Invariants and Termination of Algorithms 1 and 2 -/

/-- Core structural invariant satisfied throughout Algorithms 1 and 2. -/
private structure CoreInv (efs : ℕ) (st : SearchState V) : Prop where
  cand_sub_vis : st.candidates ⊆ st.visited
  top_sub_vis : st.topResults ⊆ st.visited
  top_nonempty : st.topResults.Nonempty
  top_card_le : st.topResults.card ≤ efs
  distCalls_eq : st.distCalls + 1 = st.visited.card

omit [LinearOrder V] in
private theorem coreInv_init {efs : ℕ} (hefs : 1 ≤ efs) (p : V) :
    CoreInv efs (initSearchState p) where
  cand_sub_vis := Finset.Subset.rfl
  top_sub_vis := Finset.Subset.rfl
  top_nonempty := Finset.singleton_nonempty p
  top_card_le := by simpa [initSearchState] using hefs
  distCalls_eq := by simp [initSearchState]

private theorem sdiff_subset_insert_self {s t : Finset V} {n : V} (hn : n ∉ s) :
    s \ t ⊆ insert n s \ insert n t := by
  intro x hx
  rw [Finset.mem_sdiff] at hx ⊢
  refine ⟨Finset.mem_insert_of_mem hx.1, ?_⟩
  intro hmem
  rcases Finset.mem_insert.mp hmem with rfl | hxt
  · exact hn hx.1
  · exact hx.2 hxt

private theorem greedyNeighborStep_preserves (G : ProximityGraph V E) (q : E) {efs : ℕ}
    (hefs : 1 ≤ efs) (c : V) {st : SearchState V} (hinv : CoreInv efs st) (n : V) :
    let st' := greedyNeighborStep G q efs c st n
    CoreInv efs st' ∧
      st.visited \ st.candidates ⊆ st'.visited \ st'.candidates ∧
      st.visited ⊆ st'.visited := by
  dsimp only
  unfold greedyNeighborStep
  split_ifs with hvis
  · exact ⟨hinv, Finset.Subset.rfl, Finset.Subset.rfl⟩
  · dsimp only
    split_ifs with hgood
    · refine ⟨?_, sdiff_subset_insert_self hvis, Finset.subset_insert n st.visited⟩
      refine ⟨?_, ?_, resizeTopResults_insert_nonempty G.pos q hefs st.topResults n,
        card_resizeTopResults_insert_le G.pos q hinv.top_card_le n, ?_⟩
      · exact Finset.insert_subset_insert n hinv.cand_sub_vis
      · exact (resizeTopResults_subset G.pos q efs _).trans
          (Finset.insert_subset_insert n hinv.top_sub_vis)
      · rw [Finset.card_insert_of_notMem hvis, ← hinv.distCalls_eq]
    · refine ⟨?_, ?_, Finset.subset_insert n st.visited⟩
      · refine ⟨hinv.cand_sub_vis.trans (Finset.subset_insert n st.visited),
          hinv.top_sub_vis.trans (Finset.subset_insert n st.visited),
          hinv.top_nonempty, hinv.top_card_le, ?_⟩
        rw [Finset.card_insert_of_notMem hvis, ← hinv.distCalls_eq]
      · exact Finset.sdiff_subset_sdiff (Finset.subset_insert n st.visited) Finset.Subset.rfl

private theorem croutingNeighborStep_preserves (appx : V → V → ℝ) (G : ProximityGraph V E)
    (q : E) {efs : ℕ} (hefs : 1 ≤ efs) (c : V) {st : SearchState V} (hinv : CoreInv efs st)
    (n : V) :
    let st' := croutingNeighborStep appx G q efs c st n
    CoreInv efs st' ∧
      st.visited \ st.candidates ⊆ st'.visited \ st'.candidates ∧
      st.visited ⊆ st'.visited := by
  dsimp only
  unfold croutingNeighborStep
  by_cases hvis : n ∈ st.visited
  · simp only [hvis, ↓reduceIte]
    exact ⟨hinv, Finset.Subset.rfl, Finset.Subset.rfl⟩
  · simp only [hvis, ↓reduceIte]
    by_cases hprune : n ∉ st.pruned ∧ efs ≤ st.topResults.card ∧
        upperBound G.pos q st.topResults ≤ appx c n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hprune)]
      exact ⟨⟨hinv.cand_sub_vis, hinv.top_sub_vis, hinv.top_nonempty, hinv.top_card_le,
        hinv.distCalls_eq⟩, Finset.Subset.rfl, Finset.Subset.rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hprune)]
      by_cases hgood : dist (G.pos n) q < upperBound G.pos q st.topResults ∨
          st.topResults.card < efs
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hgood)]
        refine ⟨?_, sdiff_subset_insert_self hvis, Finset.subset_insert n st.visited⟩
        refine ⟨?_, ?_, resizeTopResults_insert_nonempty G.pos q hefs st.topResults n,
          card_resizeTopResults_insert_le G.pos q hinv.top_card_le n, ?_⟩
        · exact Finset.insert_subset_insert n hinv.cand_sub_vis
        · exact (resizeTopResults_subset G.pos q efs _).trans
            (Finset.insert_subset_insert n hinv.top_sub_vis)
        · rw [Finset.card_insert_of_notMem hvis, ← hinv.distCalls_eq]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hgood)]
        refine ⟨?_, ?_, Finset.subset_insert n st.visited⟩
        · refine ⟨hinv.cand_sub_vis.trans (Finset.subset_insert n st.visited),
            hinv.top_sub_vis.trans (Finset.subset_insert n st.visited),
            hinv.top_nonempty, hinv.top_card_le, ?_⟩
          rw [Finset.card_insert_of_notMem hvis, ← hinv.distCalls_eq]
        · exact Finset.sdiff_subset_sdiff (Finset.subset_insert n st.visited) Finset.Subset.rfl

omit [PseudoMetricSpace E] in
private theorem foldl_preserves
    {step : ProximityGraph V E → E → ℕ → V → SearchState V → V → SearchState V}
    (G : ProximityGraph V E) (q : E) (efs : ℕ) (c : V)
    (hstep : ∀ st, CoreInv efs st → ∀ n,
      let st' := step G q efs c st n
      CoreInv efs st' ∧ st.visited \ st.candidates ⊆ st'.visited \ st'.candidates ∧
        st.visited ⊆ st'.visited)
    (ns : List V) :
    ∀ st, CoreInv efs st →
      let st' := ns.foldl (step G q efs c) st
      CoreInv efs st' ∧ st.visited \ st.candidates ⊆ st'.visited \ st'.candidates ∧
        st.visited ⊆ st'.visited := by
  induction ns with
  | nil =>
    intro st hinv
    exact ⟨hinv, Finset.Subset.rfl, Finset.Subset.rfl⟩
  | cons n ns ih =>
    intro st hinv
    rcases hstep st hinv n with ⟨h1, h2, h3⟩
    rcases ih (step G q efs c st n) h1 with ⟨h4, h5, h6⟩
    exact ⟨h4, h2.trans h5, h3.trans h6⟩

private theorem outerStep_progress
    {step : ProximityGraph V E → E → ℕ → V → SearchState V → V → SearchState V}
    (G : ProximityGraph V E) (q : E) (efs : ℕ)
    (hstep : ∀ c st, CoreInv efs st → ∀ n,
      let st' := step G q efs c st n
      CoreInv efs st' ∧ st.visited \ st.candidates ⊆ st'.visited \ st'.candidates ∧
        st.visited ⊆ st'.visited)
    {st : SearchState V} (hinv : CoreInv efs st) :
    let st' := outerStep step G q efs st
    CoreInv efs st' ∧
      (¬ isHalted G q st →
        (st.visited \ st.candidates).card + 1 ≤ (st'.visited \ st'.candidates).card) := by
  dsimp only
  unfold outerStep
  split_ifs with hC
  · dsimp only
    split_ifs with hlt
    · refine ⟨hinv, fun hnot ↦ ?_⟩
      exfalso
      apply hnot
      intro hC'
      exact hlt
    · set c := nearestVertex G.pos q st.candidates hC
      have hc_cand : c ∈ st.candidates := nearestVertex_mem G.pos q st.candidates hC
      have hc_vis : c ∈ st.visited := hinv.cand_sub_vis hc_cand
      set stPop : SearchState V := { st with candidates := st.candidates.erase c }
      have hpop_inv : CoreInv efs stPop :=
        ⟨(Finset.erase_subset c st.candidates).trans hinv.cand_sub_vis,
          hinv.top_sub_vis, hinv.top_nonempty, hinv.top_card_le, hinv.distCalls_eq⟩
      have hpop_sdiff :
          stPop.visited \ stPop.candidates = insert c (st.visited \ st.candidates) := by
        ext x
        simp only [stPop, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        by_cases hxc : x = c
        · subst hxc; simp [hc_vis]
        · simp [hxc]
      have hc_not_sdiff : c ∉ st.visited \ st.candidates := by
        simp [hc_cand]
      rcases foldl_preserves G q efs c (hstep c) (G.neighbors c) stPop hpop_inv with
        ⟨hinv', hsdiff', _⟩
      refine ⟨hinv', fun _ ↦ ?_⟩
      have hcard_le : (stPop.visited \ stPop.candidates).card ≤
          (((G.neighbors c).foldl (step G q efs c) stPop).visited \
            ((G.neighbors c).foldl (step G q efs c) stPop).candidates).card :=
        Finset.card_le_card hsdiff'
      rw [hpop_sdiff, Finset.card_insert_of_notMem hc_not_sdiff] at hcard_le
      exact hcard_le
  · refine ⟨hinv, fun hnot ↦ ?_⟩
    exfalso
    exact hnot (fun hC' ↦ absurd hC' hC)

private theorem outerStep_iterate_terminates [Fintype V]
    {step : ProximityGraph V E → E → ℕ → V → SearchState V → V → SearchState V}
    (G : ProximityGraph V E) (q : E) {efs : ℕ} (hefs : 1 ≤ efs) (p : V)
    (hstep : ∀ c st, CoreInv efs st → ∀ n,
      let st' := step G q efs c st n
      CoreInv efs st' ∧ st.visited \ st.candidates ⊆ st'.visited \ st'.candidates ∧
        st.visited ⊆ st'.visited) :
    let stF := (outerStep step G q efs)^[Fintype.card V] (initSearchState p)
    CoreInv efs stF ∧ isHalted G q stF := by
  have haux : ∀ k : ℕ,
      let stk := (outerStep step G q efs)^[k] (initSearchState p)
      CoreInv efs stk ∧ (isHalted G q stk ∨ k ≤ (stk.visited \ stk.candidates).card) := by
    intro k
    induction k with
    | zero =>
      exact ⟨coreInv_init hefs p, Or.inr (Nat.zero_le _)⟩
    | succ k ih =>
      rcases ih with ⟨hinv_k, hhalt_k | hcard_k⟩
      · rw [Function.iterate_succ_apply', outerStep_of_isHalted _ _ _ _ hhalt_k]
        exact ⟨hinv_k, Or.inl hhalt_k⟩
      · rw [Function.iterate_succ_apply']
        rcases outerStep_progress G q efs hstep hinv_k with ⟨hinv_next, hprog⟩
        by_cases hhalt_k : isHalted G q ((outerStep step G q efs)^[k] (initSearchState p))
        · rw [outerStep_of_isHalted _ _ _ _ hhalt_k]
          exact ⟨hinv_k, Or.inl hhalt_k⟩
        · exact ⟨hinv_next, Or.inr (by linarith [hprog hhalt_k])⟩
  rcases haux (Fintype.card V) with ⟨hinvF, hhaltF | hcardF⟩
  · exact ⟨hinvF, hhaltF⟩
  · refine ⟨hinvF, ?_⟩
    intro hC
    exfalso
    rcases hC with ⟨c, hc⟩
    set stF := (outerStep step G q efs)^[Fintype.card V] (initSearchState p)
    have hc_vis : c ∈ stF.visited := hinvF.cand_sub_vis hc
    have hlt : (stF.visited \ stF.candidates).card < stF.visited.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro heq
      have hmem : c ∈ stF.visited \ stF.candidates := by
        rw [heq]; exact hc_vis
      exact (Finset.mem_sdiff.mp hmem).2 hc
    have hle_all := Finset.card_le_univ stF.visited
    omega

/-- Termination and distance-call accounting for Algorithm 1 (`alg:search`, `main.tex:487-518`):
for `1 ≤ efs`, `greedySearch` reaches a halting state within `Fintype.card V` outer iterations,
maintains `|T| ≤ efs` and `T.Nonempty`, and satisfies `distCalls + 1 = visited.card ≤ |V|`. -/
theorem greedySearch_terminates [Fintype V] (G : ProximityGraph V E) (q : E) (p : V)
    {efs : ℕ} (hefs : 1 ≤ efs) :
    let st := greedySearch G q p efs
    isHalted G q st ∧
      st.topResults.Nonempty ∧
      st.topResults.card ≤ efs ∧
      st.distCalls + 1 = st.visited.card ∧
      ∀ k ≥ Fintype.card V,
        (outerStep greedyNeighborStep G q efs)^[k] (initSearchState p) = st := by
  have h := outerStep_iterate_terminates G q hefs p
    (fun c st hinv n ↦ greedyNeighborStep_preserves G q hefs c hinv n)
  rcases h with ⟨hinv, hhalt⟩
  refine ⟨hhalt, hinv.top_nonempty, hinv.top_card_le, hinv.distCalls_eq, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + Fintype.card V := ⟨k - Fintype.card V, by omega⟩
  rw [Function.iterate_add_apply]
  exact outerStep_iterate_of_isHalted _ _ _ _ hhalt m

/-- Termination and distance-call accounting for Algorithm 2 (`alg:search_ours`,
`main.tex:861-900`): for `1 ≤ efs` and any distance estimator `appx`, `croutingSearch` reaches
a halting state within `Fintype.card V` outer iterations, maintains `|T| ≤ efs` and `T.Nonempty`,
and satisfies `distCalls + 1 = visited.card ≤ |V|`. -/
theorem croutingSearch_terminates [Fintype V] (appx : V → V → ℝ) (G : ProximityGraph V E)
    (q : E) (p : V) {efs : ℕ} (hefs : 1 ≤ efs) :
    let st := croutingSearch appx G q p efs
    isHalted G q st ∧
      st.topResults.Nonempty ∧
      st.topResults.card ≤ efs ∧
      st.distCalls + 1 = st.visited.card ∧
      ∀ k ≥ Fintype.card V,
        (outerStep (croutingNeighborStep appx) G q efs)^[k] (initSearchState p) = st := by
  have h := outerStep_iterate_terminates G q hefs p
    (fun c st hinv n ↦ croutingNeighborStep_preserves appx G q hefs c hinv n)
  rcases h with ⟨hinv, hhalt⟩
  refine ⟨hhalt, hinv.top_nonempty, hinv.top_card_le, hinv.distCalls_eq, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + Fintype.card V := ⟨k - Fintype.card V, by omega⟩
  rw [Function.iterate_add_apply]
  exact outerStep_iterate_of_isHalted _ _ _ _ hhalt m

/-! ### Exact Lockstep Simulation & Distance-Call Savings Under Valid Lower Bounds -/

/-- Lockstep simulation invariant coupling Algorithm 1 (`stG`) and Algorithm 2 (`stC`)
whenever `appx` is a valid lower bound on exact distances. -/
private structure SimRel (G : ProximityGraph V E) (q : E) (efs : ℕ)
    (stG stC : SearchState V) : Prop where
  cand_eq : stG.candidates = stC.candidates
  top_eq : stG.topResults = stC.topResults
  vis_eq : stG.visited = stC.visited ∪ stC.pruned
  pruned_far : ∀ v ∈ stC.pruned, v ∉ stC.visited →
    efs ≤ stC.topResults.card ∧ upperBound G.pos q stC.topResults ≤ dist (G.pos v) q

private theorem simRel_init (G : ProximityGraph V E) (q : E) (efs : ℕ) (p : V) :
    SimRel G q efs (initSearchState p) (initSearchState p) where
  cand_eq := rfl
  top_eq := rfl
  vis_eq := by simp [initSearchState]
  pruned_far := by simp [initSearchState]

private theorem simRel_neighborStep (appx : V → V → ℝ) (G : ProximityGraph V E) (q : E)
    {efs : ℕ} (hefs : 1 ≤ efs)
    (hlb : ∀ c n, appx c n ≤ dist (G.pos n) q)
    (c : V) {stG stC : SearchState V} (hsim : SimRel G q efs stG stC) (n : V) :
    SimRel G q efs (greedyNeighborStep G q efs c stG n)
      (croutingNeighborStep appx G q efs c stC n) := by
  unfold greedyNeighborStep croutingNeighborStep
  by_cases hn_visC : n ∈ stC.visited
  · have hn_visG : n ∈ stG.visited := by
      rw [hsim.vis_eq]; exact Finset.mem_union_left _ hn_visC
    simp only [hn_visG, hn_visC, ↓reduceIte]
    exact hsim
  · simp only [hn_visC, ↓reduceIte]
    by_cases hn_pr : n ∈ stC.pruned
    · -- Case 2: `n ∈ stC.pruned \ stC.visited`, hence `n ∈ stG.visited`.
      have hn_visG : n ∈ stG.visited := by
        rw [hsim.vis_eq]; exact Finset.mem_union_right _ hn_pr
      have hnot_prune : ¬ (n ∉ stC.pruned ∧ efs ≤ stC.topResults.card ∧
          upperBound G.pos q stC.topResults ≤ appx c n) := fun h ↦ h.1 hn_pr
      rcases hsim.pruned_far n hn_pr hn_visC with ⟨hcard, hub⟩
      have hnot_good : ¬ (dist (G.pos n) q < upperBound G.pos q stC.topResults ∨
          stC.topResults.card < efs) := by
        intro h
        rcases h with hlt | hlt
        · exact not_lt.mpr hub hlt
        · exact not_lt.mpr hcard hlt
      simp only [hn_visG, hnot_prune, hnot_good, ↓reduceIte]
      refine ⟨hsim.cand_eq, hsim.top_eq, ?_, ?_⟩
      · rw [hsim.vis_eq]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rintro ((rfl | h) | h)
          · exact Or.inr hn_pr
          · exact Or.inl h
          · exact Or.inr h
      · intro v hv hnot
        exact hsim.pruned_far v hv (fun hv' ↦ hnot (Finset.mem_insert_of_mem hv'))
    · -- Case 3: `n ∉ stC.visited` and `n ∉ stC.pruned`, hence `n ∉ stG.visited`.
      have hn_not_visG : n ∉ stG.visited := by
        rw [hsim.vis_eq]; simp [hn_visC, hn_pr]
      simp only [hn_not_visG, ↓reduceIte]
      by_cases hprune_cond : n ∉ stC.pruned ∧ efs ≤ stC.topResults.card ∧
          upperBound G.pos q stC.topResults ≤ appx c n
      · -- Subcase 3a: CRouting prunes `n`; by lower-bound soundness, Greedy discards `n`.
        rcases hprune_cond with ⟨hnp, hcard, happx⟩
        have hdist_ge : upperBound G.pos q stC.topResults ≤ dist (G.pos n) q :=
          happx.trans (hlb c n)
        have hnot_good : ¬ (dist (G.pos n) q < upperBound G.pos q stG.topResults ∨
            stG.topResults.card < efs) := by
          rw [hsim.top_eq]
          intro h
          rcases h with hlt | hlt
          · exact not_lt.mpr hdist_ge hlt
          · exact not_lt.mpr hcard hlt
        have hpc : n ∉ stC.pruned ∧ efs ≤ stC.topResults.card ∧
            upperBound G.pos q stC.topResults ≤ appx c n := ⟨hnp, hcard, happx⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hpc),
          ite_eq_right_of_eq_false _ _ (eq_false hnot_good)]
        refine ⟨hsim.cand_eq, hsim.top_eq, ?_, ?_⟩
        · rw [hsim.vis_eq, Finset.union_insert]
        · intro v hv hnot
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact ⟨hcard, hdist_ge⟩
          · exact hsim.pruned_far v hv' hnot
      · -- Subcase 3b: Neither prunes `n`; both update `C` and `T` identically.
        simp only [hprune_cond, hsim.top_eq, ↓reduceIte]
        by_cases hgood : dist (G.pos n) q < upperBound G.pos q stC.topResults ∨
            stC.topResults.card < efs
        · simp only [hgood, ↓reduceIte]
          refine ⟨by simp [hsim.cand_eq], rfl, ?_, ?_⟩
          · rw [hsim.vis_eq, Finset.insert_union]
          · intro v hv hnot
            have hv_not_old : v ∉ stC.visited := fun h ↦ hnot (Finset.mem_insert_of_mem h)
            rcases hsim.pruned_far v hv hv_not_old with ⟨hcard_old, hub_old⟩
            have hlt_ub : dist (G.pos n) q < upperBound G.pos q stC.topResults := by
              rcases hgood with hlt | hlt
              · exact hlt
              · exact absurd hlt (not_lt.mpr hcard_old)
            refine ⟨le_card_resizeTopResults_insert G.pos q hcard_old n, ?_⟩
            exact (upperBound_resizeTopResults_insert_le G.pos q hefs n hlt_ub.le).trans hub_old
        · simp only [hgood, ↓reduceIte]
          refine ⟨hsim.cand_eq, rfl, ?_, ?_⟩
          · rw [hsim.vis_eq, Finset.insert_union]
          · intro v hv hnot
            exact hsim.pruned_far v hv (fun h ↦ hnot (Finset.mem_insert_of_mem h))

private theorem simRel_foldl (appx : V → V → ℝ) (G : ProximityGraph V E) (q : E)
    {efs : ℕ} (hefs : 1 ≤ efs) (hlb : ∀ c n, appx c n ≤ dist (G.pos n) q)
    (c : V) (ns : List V) :
    ∀ {stG stC : SearchState V}, SimRel G q efs stG stC →
      SimRel G q efs
        (ns.foldl (greedyNeighborStep G q efs c) stG)
        (ns.foldl (croutingNeighborStep appx G q efs c) stC) := by
  induction ns with
  | nil => intro _ _ hsim; exact hsim
  | cons n ns ih =>
    intro stG stC hsim
    exact ih (simRel_neighborStep appx G q hefs hlb c hsim n)

private theorem simRel_outerStep (appx : V → V → ℝ) (G : ProximityGraph V E) (q : E)
    {efs : ℕ} (hefs : 1 ≤ efs) (hlb : ∀ c n, appx c n ≤ dist (G.pos n) q)
    {stG stC : SearchState V} (hsim : SimRel G q efs stG stC) :
    SimRel G q efs
      (outerStep greedyNeighborStep G q efs stG)
      (outerStep (croutingNeighborStep appx) G q efs stC) := by
  unfold outerStep
  by_cases hC : stC.candidates.Nonempty
  · have hCG : stG.candidates.Nonempty := hsim.cand_eq.symm ▸ hC
    simp only [hCG, hC, ↓reduceDIte]
    have hc_eq : nearestVertex G.pos q stG.candidates hCG =
        nearestVertex G.pos q stC.candidates hC := by
      congr 1; exact hsim.cand_eq
    rw [hc_eq, hsim.top_eq]
    by_cases hlt : upperBound G.pos q stC.topResults <
        dist (G.pos (nearestVertex G.pos q stC.candidates hC)) q
    · simp only [hlt, ↓reduceIte]
      exact hsim
    · simp only [hlt, ↓reduceIte]
      apply simRel_foldl appx G q hefs hlb
      exact ⟨by simp [hsim.cand_eq], rfl, hsim.vis_eq, hsim.pruned_far⟩
  · have hCG : ¬ stG.candidates.Nonempty := hsim.cand_eq.symm ▸ hC
    simp only [hCG, hC, ↓reduceDIte]
    exact hsim

/-- Exact lockstep simulation & distance-call savings theorem for Algorithm 2 vs. Algorithm 1:
whenever `appx` is a valid lower bound (`∀ c n, appx c n ≤ dist (G.pos n) q`) and `1 ≤ efs`,
`croutingSearch` returns the **exact same** top-results set `T` as `greedySearch`, performs at
most as many exact distance calls, and satisfies the exact savings identity
`distCalls_Greedy = distCalls_CRouting + |pruned \ visited|`. -/
theorem crouting_eq_greedy_of_lowerBound [Fintype V] (appx : V → V → ℝ)
    (G : ProximityGraph V E) (q : E) (p : V) {efs : ℕ} (hefs : 1 ≤ efs)
    (hlb : ∀ c n, appx c n ≤ dist (G.pos n) q) :
    let stG := greedySearch G q p efs
    let stC := croutingSearch appx G q p efs
    stC.topResults = stG.topResults ∧
      stC.distCalls ≤ stG.distCalls ∧
      stG.distCalls = stC.distCalls + (stC.pruned \ stC.visited).card := by
  have hsim_iter : ∀ k : ℕ,
      SimRel G q efs
        ((outerStep greedyNeighborStep G q efs)^[k] (initSearchState p))
        ((outerStep (croutingNeighborStep appx) G q efs)^[k] (initSearchState p)) := by
    intro k
    induction k with
    | zero => exact simRel_init G q efs p
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact simRel_outerStep appx G q hefs hlb ih
  have hsim : SimRel G q efs (greedySearch G q p efs) (croutingSearch appx G q p efs) :=
    hsim_iter (Fintype.card V)
  have hG := greedySearch_terminates G q p hefs
  have hC := croutingSearch_terminates appx G q p hefs
  have hcard_union :
      (greedySearch G q p efs).visited.card =
        (croutingSearch appx G q p efs).visited.card +
          ((croutingSearch appx G q p efs).pruned \
            (croutingSearch appx G q p efs).visited).card := by
    have hEq : (greedySearch G q p efs).visited =
        (croutingSearch appx G q p efs).visited ∪
          ((croutingSearch appx G q p efs).pruned \
            (croutingSearch appx G q p efs).visited) := by
      rw [hsim.vis_eq, Finset.union_sdiff_self_eq_union]
    rw [hEq, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
  refine ⟨hsim.top_eq.symm, ?_, ?_⟩
  · omega
  · omega

/-- Exactness of triangle-inequality pruning (`θ = 0`, Section 3.2, Equation 2):
`croutingCosineSearch 0` returns the identical top-results set as `greedySearch` on any
proximity graph while saving `|pruned \ visited|` exact distance computations. -/
theorem crouting_triangle_eq_greedy [Fintype V] (G : ProximityGraph V E) (q : E) (p : V)
    {efs : ℕ} (hefs : 1 ≤ efs) :
    let stG := greedySearch G q p efs
    let stC := croutingCosineSearch 0 G q p efs
    stC.topResults = stG.topResults ∧
      stC.distCalls ≤ stG.distCalls ∧
      stG.distCalls = stC.distCalls + (stC.pruned \ stC.visited).card := by
  apply crouting_eq_greedy_of_lowerBound
  · exact hefs
  · intro c n
    rw [cosineEst_zero]
    exact reverse_triangle_lower_bound (G.pos c) (G.pos n) q

end SearchAlgorithms

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

/-- Helper constructing a 2D point in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private theorem dist_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [pt2, Real.dist_eq, sq_abs]

private theorem dist_pt2_zero (x y : ℝ) :
    dist (pt2 x y) (pt2 0 0) = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [dist_pt2]
  ring_nf

private theorem sqrt_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : b = a ^ 2) :
    Real.sqrt b = a := by
  rw [hab, Real.sqrt_sq ha]

/-- Concrete 3-vertex proximity graph in `ℝ²` witnessing strict distance-call savings under
triangle-inequality pruning (`θ = 0`) with identical top-1 result (`Recall@1 = 1`). -/
private noncomputable def savingsGraph : ProximityGraph (Fin 3) (EuclideanSpace ℝ (Fin 2)) where
  pos := fun
    | 0 => pt2 2 0
    | 1 => pt2 1 0
    | 2 => pt2 5 0
  neighbors := fun
    | 0 => [1, 2]
    | 1 => []
    | 2 => []

/-- Concrete Witness 1 (Strict Distance-Call Savings with 100% Recall):
there exists a non-degenerate 3-vertex Euclidean proximity graph `G` in `EuclideanSpace ℝ (Fin 2)`
and query `q` such that `croutingCosineSearch 0` returns the exact nearest neighbor `{1}`
(`Recall@1 = 1`), matching `greedySearch`, while executing strictly fewer exact distance calls
(`1 < 2`). -/
theorem witness_triangle_strict_savings :
    ∃ (G : ProximityGraph (Fin 3) (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2)),
      let stG := greedySearch G q 0 1
      let stC := croutingCosineSearch 0 G q 0 1
      stC.topResults = {1} ∧
        stG.topResults = {1} ∧
        recallAtK 1 stC.topResults {1} = 1 ∧
        stC.distCalls = 1 ∧
        stG.distCalls = 2 ∧
        stC.distCalls < stG.distCalls := by
  refine ⟨savingsGraph, pt2 0 0, ?_⟩
  dsimp only
  set q := pt2 0 0
  have hd0 : dist (savingsGraph.pos 0) q = 2 := by
    change dist (pt2 2 0) (pt2 0 0) = 2
    rw [dist_pt2_zero]; exact sqrt_sq_of_nonneg (by norm_num) (by norm_num)
  have hd1 : dist (savingsGraph.pos 1) q = 1 := by
    change dist (pt2 1 0) (pt2 0 0) = 1
    rw [dist_pt2_zero]; exact sqrt_sq_of_nonneg (by norm_num) (by norm_num)
  have hd01 : dist (savingsGraph.pos 0) (savingsGraph.pos 1) = 1 := by
    change dist (pt2 2 0) (pt2 1 0) = 1
    rw [dist_pt2]; exact sqrt_sq_of_nonneg (by norm_num) (by norm_num)
  have hd02 : dist (savingsGraph.pos 0) (savingsGraph.pos 2) = 3 := by
    change dist (pt2 2 0) (pt2 5 0) = 3
    rw [dist_pt2]; exact sqrt_sq_of_nonneg (by norm_num) (by norm_num)
  have hresize01 : resizeTopResults savingsGraph.pos q 1 ({1, 0} : Finset (Fin 3)) = {1} := by
    unfold resizeTopResults
    have hcond : 1 < ({1, 0} : Finset (Fin 3)).card ∧ ({1, 0} : Finset (Fin 3)).Nonempty :=
      ⟨by decide, by decide⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hfar : farthestVertex savingsGraph.pos q {1, 0} hcond.2 = 0 := by
      have hmem := farthestVertex_mem savingsGraph.pos q {1, 0} hcond.2
      have hge := le_dist_farthestVertex savingsGraph.pos q {1, 0} hcond.2
        (by decide : (0 : Fin 3) ∈ ({1, 0} : Finset (Fin 3)))
      rcases Finset.mem_insert.mp hmem with h1 | h0
      · rw [h1, hd0, hd1] at hge; linarith
      · exact Finset.mem_singleton.mp h0
    rw [hfar]
    decide
  set appx : Fin 3 → Fin 3 → ℝ :=
    fun c n ↦ cosineEst 0 (savingsGraph.pos c) (savingsGraph.pos n) q
  have happx01 : appx 0 1 = 1 := by
    simp only [appx, cosineEst_zero, hd01, hd0]; norm_num
  have happx02 : appx 0 2 = 1 := by
    simp only [appx, cosineEst_zero, hd02, hd0]; norm_num
  have hC1 : outerStep (croutingNeighborStep appx) savingsGraph q 1 (initSearchState 0) =
      SearchState.mk {1} {1} {1, 0} {2} 1 1 := by
    unfold outerStep
    have hinit : initSearchState (0 : Fin 3) = SearchState.mk {0} {0} {0} ∅ 0 0 := rfl
    rw [hinit]
    have hne0 : ({0} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty 0
    simp only [hne0, ↓reduceDIte, nearestVertex_singleton, upperBound_singleton, lt_irrefl,
      ↓reduceIte]
    change List.foldl (croutingNeighborStep appx savingsGraph q 1 0)
      (SearchState.mk (({0} : Finset (Fin 3)).erase 0) {0} {0} ∅ 0 0) [1, 2] = _
    simp only [List.foldl_cons, List.foldl_nil, Finset.erase_singleton]
    have hstep1 :
        croutingNeighborStep appx savingsGraph q 1 0
          (SearchState.mk ∅ {0} {0} ∅ 0 0) 1 =
        SearchState.mk {1} {1} {1, 0} ∅ 1 0 := by
      unfold croutingNeighborStep
      have h10 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
      simp only [h10, ↓reduceIte, upperBound_singleton, hd0, happx01]
      have hnp : ¬ ((1 : Fin 3) ∉ (∅ : Finset (Fin 3)) ∧ 1 ≤ ({0} : Finset (Fin 3)).card ∧
          (2 : ℝ) ≤ 1) := by intro h; linarith [h.2.2]
      have hlt1 : dist (savingsGraph.pos 1) q < 2 ∨ ({0} : Finset (Fin 3)).card < 1 :=
        Or.inl (by linarith [hd1])
      simp only [hnp, hlt1, ↓reduceIte]
      have hres : resizeTopResults savingsGraph.pos q 1 (insert 1 {0}) = {1} := hresize01
      simp [hres]
    rw [hstep1]
    unfold croutingNeighborStep
    have h2v : (2 : Fin 3) ∉ ({1, 0} : Finset (Fin 3)) := by decide
    simp only [h2v, ↓reduceIte, upperBound_singleton, hd1, happx02]
    have hpr : (2 : Fin 3) ∉ (∅ : Finset (Fin 3)) ∧ 1 ≤ ({1} : Finset (Fin 3)).card ∧
        (1 : ℝ) ≤ 1 := ⟨by decide, by decide, le_rfl⟩
    simp [hpr]
  have hC2 : outerStep (croutingNeighborStep appx) savingsGraph q 1
      (SearchState.mk {1} {1} {1, 0} {2} 1 1) =
      SearchState.mk ∅ {1} {1, 0} {2} 1 1 := by
    unfold outerStep
    have hne1 : ({1} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty 1
    simp only [hne1, ↓reduceDIte, nearestVertex_singleton, upperBound_singleton, lt_irrefl,
      ↓reduceIte]
    simp [savingsGraph]
  have hC3 : outerStep (croutingNeighborStep appx) savingsGraph q 1
      (SearchState.mk ∅ {1} {1, 0} {2} 1 1) =
      SearchState.mk ∅ {1} {1, 0} {2} 1 1 := by
    unfold outerStep
    simp only [Finset.not_nonempty_empty, ↓reduceDIte]
  have hstC : croutingCosineSearch 0 savingsGraph q 0 1 =
      SearchState.mk ∅ {1} {1, 0} {2} 1 1 := by
    change (outerStep (croutingNeighborStep appx) savingsGraph q 1)^[3] (initSearchState 0) = _
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [hC1, hC2, hC3]
  have hsim := crouting_triangle_eq_greedy savingsGraph q 0 (efs := 1) le_rfl
  have htopC : (croutingCosineSearch 0 savingsGraph q 0 1).topResults = {1} := by rw [hstC]
  have hcallsC : (croutingCosineSearch 0 savingsGraph q 0 1).distCalls = 1 := by rw [hstC]
  have hsaved : ((croutingCosineSearch 0 savingsGraph q 0 1).pruned \
      (croutingCosineSearch 0 savingsGraph q 0 1).visited).card = 1 := by
    rw [hstC]
    decide
  have htopG : (greedySearch savingsGraph q 0 1).topResults = {1} :=
    hsim.1.symm.trans htopC
  have hcallsG : (greedySearch savingsGraph q 0 1).distCalls = 2 := by
    rw [hsim.2.2, hcallsC, hsaved]
  refine ⟨htopC, htopG, ?_, hcallsC, hcallsG, by omega⟩
  rw [htopC]
  exact (recallAtK_eq_one_iff (K := 1) Nat.one_pos {1} {1} (by decide)).mpr Finset.Subset.rfl

/-- Concrete 4-vertex proximity graph in `ℝ²` modeling Figure 1 (`E → F → G`) and Figure 7
(`fig:corrective`, `main.tex:830-843`): node `1 = (1, 0)` is the unique nearest neighbor to
`q = (0, 0)` aligned at angle `0` from `0 = (4, 0)`, node `2 = (0, 3)` provides an alternative
path `0 → 2 → 1`, and node `3 = (8, 0)` is a distant negative neighbor. -/
private noncomputable def correctiveGraph : ProximityGraph (Fin 4) (EuclideanSpace ℝ (Fin 2)) where
  pos := fun
    | 0 => pt2 4 0
    | 1 => pt2 1 0
    | 2 => pt2 0 3
    | 3 => pt2 8 0
  neighbors := fun
    | 0 => [2, 1, 3]
    | 1 => []
    | 2 => [1]
    | 3 => []

/-- Concrete Witness 2 (False-Negative Pruning in `CRouting_O` vs. Error-Correction Recovery
and Distance-Call Savings in `CRouting` Algorithm 2, Figures `fig:anns` & `fig:corrective`,
`main.tex:826-843, 1023`):
there exists a non-degenerate 4-vertex Euclidean proximity graph `G` in `EuclideanSpace ℝ (Fin 2)`
and query `q` with `efs = 2` and orthogonal pruning threshold `θ = π / 2` such that:
* `CRouting_O` falsely prunes the true nearest neighbor `1` when expanding `0` and never recovers
  it (`1 ∉ T_O`, `Recall@1 = 0`).
* `CRouting` (Algorithm 2) initially prunes `1` from `0`, then revisits `1` from `2`, triggers
  error correction, recovers `T_C = {1, 2}` (`Recall@1 = 1`, matching `greedySearch`), and
  simultaneously keeps negative node `3` pruned so `distCalls_C = 2 < 3 = distCalls_Greedy`. -/
theorem witness_error_correction_recovers_nearest :
    ∃ (G : ProximityGraph (Fin 4) (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2)),
      let appx : Fin 4 → Fin 4 → ℝ :=
        fun c n ↦ cosineEst (Real.pi / 2) (G.pos c) (G.pos n) q
      let stG := greedySearch G q 0 2
      let stO := croutingPruneOnlySearch appx G q 0 2
      let stC := croutingCosineSearch (Real.pi / 2) G q 0 2
      (1 : Fin 4) ∉ stO.topResults ∧
        recallAtK 1 stO.topResults {1} = 0 ∧
        stC.topResults = {1, 2} ∧
        stG.topResults = {1, 2} ∧
        recallAtK 1 stC.topResults {1} = 1 ∧
        stC.distCalls = 2 ∧
        stG.distCalls = 3 ∧
        stC.distCalls < stG.distCalls := by
  refine ⟨correctiveGraph, pt2 0 0, ?_⟩
  dsimp only
  set q := pt2 0 0
  set appx : Fin 4 → Fin 4 → ℝ :=
    fun c n ↦ cosineEst (Real.pi / 2) (correctiveGraph.pos c) (correctiveGraph.pos n) q
  have hd0 : dist (correctiveGraph.pos 0) q = 4 := by
    change dist (pt2 4 0) (pt2 0 0) = 4
    rw [dist_pt2_zero]; exact sqrt_sq_of_nonneg (by norm_num) (by norm_num)
  have hd1 : dist (correctiveGraph.pos 1) q = 1 := by
    change dist (pt2 1 0) (pt2 0 0) = 1
    rw [dist_pt2_zero]; exact sqrt_sq_of_nonneg (by norm_num) (by norm_num)
  have hd2 : dist (correctiveGraph.pos 2) q = 3 := by
    change dist (pt2 0 3) (pt2 0 0) = 3
    rw [dist_pt2_zero]; exact sqrt_sq_of_nonneg (by norm_num) (by norm_num)
  have hd3 : dist (correctiveGraph.pos 3) q = 8 := by
    change dist (pt2 8 0) (pt2 0 0) = 8
    rw [dist_pt2_zero]; exact sqrt_sq_of_nonneg (by norm_num) (by norm_num)
  have hd01 : dist (correctiveGraph.pos 0) (correctiveGraph.pos 1) = 3 := by
    change dist (pt2 4 0) (pt2 1 0) = 3
    rw [dist_pt2]; exact sqrt_sq_of_nonneg (by norm_num) (by norm_num)
  have hd03 : dist (correctiveGraph.pos 0) (correctiveGraph.pos 3) = 4 := by
    change dist (pt2 4 0) (pt2 8 0) = 4
    rw [dist_pt2]; exact sqrt_sq_of_nonneg (by norm_num) (by norm_num)
  have happx01 : appx 0 1 = 5 := by
    simp only [appx, cosineEst_pi_div_two, hd01, hd0]
    exact sqrt_sq_of_nonneg (by norm_num) (by norm_num)
  have happx03_ge : (4 : ℝ) ≤ appx 0 3 := by
    simp only [appx, cosineEst_pi_div_two, hd03, hd0]
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hub20 : upperBound correctiveGraph.pos q ({2, 0} : Finset (Fin 4)) = 4 := by
    have hne : ({2, 0} : Finset (Fin 4)).Nonempty := by decide
    unfold upperBound
    simp only [hne, ↓reduceDIte]
    have hfar : farthestVertex correctiveGraph.pos q {2, 0} hne = 0 := by
      have hmem := farthestVertex_mem correctiveGraph.pos q {2, 0} hne
      have hge := le_dist_farthestVertex correctiveGraph.pos q {2, 0} hne
        (by decide : (0 : Fin 4) ∈ ({2, 0} : Finset (Fin 4)))
      rcases Finset.mem_insert.mp hmem with h2 | h0
      · rw [h2, hd0, hd2] at hge; linarith
      · exact Finset.mem_singleton.mp h0
    rw [hfar, hd0]
  have hub12 : upperBound correctiveGraph.pos q ({1, 2} : Finset (Fin 4)) = 3 := by
    have hne : ({1, 2} : Finset (Fin 4)).Nonempty := by decide
    unfold upperBound
    simp only [hne, ↓reduceDIte]
    have hfar : farthestVertex correctiveGraph.pos q {1, 2} hne = 2 := by
      have hmem := farthestVertex_mem correctiveGraph.pos q {1, 2} hne
      have hge := le_dist_farthestVertex correctiveGraph.pos q {1, 2} hne
        (by decide : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)))
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · rw [h1, hd1, hd2] at hge; linarith
      · exact Finset.mem_singleton.mp h2
    rw [hfar, hd2]
  have hnear12 : nearestVertex correctiveGraph.pos q ({1, 2} : Finset (Fin 4)) (by decide) = 1 := by
    have hne : ({1, 2} : Finset (Fin 4)).Nonempty := by decide
    have hmem := nearestVertex_mem correctiveGraph.pos q {1, 2} hne
    have hle := dist_nearestVertex_le correctiveGraph.pos q {1, 2} hne
      (by decide : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)))
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact h1
    · rw [Finset.mem_singleton.mp h2, hd1, hd2] at hle; linarith
  have hresize120 : resizeTopResults correctiveGraph.pos q 2 ({1, 2, 0} : Finset (Fin 4)) =
      {1, 2} := by
    unfold resizeTopResults
    have hcond : 2 < ({1, 2, 0} : Finset (Fin 4)).card ∧ ({1, 2, 0} : Finset (Fin 4)).Nonempty :=
      ⟨by decide, by decide⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hfar : farthestVertex correctiveGraph.pos q {1, 2, 0} hcond.2 = 0 := by
      have hmem := farthestVertex_mem correctiveGraph.pos q {1, 2, 0} hcond.2
      have hge := le_dist_farthestVertex correctiveGraph.pos q {1, 2, 0} hcond.2
        (by decide : (0 : Fin 4) ∈ ({1, 2, 0} : Finset (Fin 4)))
      rcases Finset.mem_insert.mp hmem with h1 | h20
      · rw [h1, hd0, hd1] at hge; linarith
      · rcases Finset.mem_insert.mp h20 with h2 | h0
        · rw [h2, hd0, hd2] at hge; linarith
        · exact Finset.mem_singleton.mp h0
    rw [hfar]
    decide
  have hresize20 : resizeTopResults correctiveGraph.pos q 2 ({2, 0} : Finset (Fin 4)) = {2, 0} := by
    unfold resizeTopResults
    have hnc : ¬ (2 < ({2, 0} : Finset (Fin 4)).card ∧ ({2, 0} : Finset (Fin 4)).Nonempty) :=
      fun h ↦ absurd h.1 (by decide)
    simp only [hnc, ↓reduceDIte]
  -- 1. Trace `CRouting_O` (pruning-only ablation).
  have hO1 : outerStep (pruneOnlyNeighborStep appx) correctiveGraph q 2 (initSearchState 0) =
      SearchState.mk {2} {2, 0} {3, 1, 2, 0} {3, 1} 1 2 := by
    unfold outerStep
    have hinit : initSearchState (0 : Fin 4) = SearchState.mk {0} {0} {0} ∅ 0 0 := rfl
    rw [hinit]
    have hne0 : ({0} : Finset (Fin 4)).Nonempty := Finset.singleton_nonempty 0
    simp only [hne0, ↓reduceDIte, nearestVertex_singleton, upperBound_singleton, lt_irrefl,
      ↓reduceIte]
    change List.foldl (pruneOnlyNeighborStep appx correctiveGraph q 2 0)
      (SearchState.mk (({0} : Finset (Fin 4)).erase 0) {0} {0} ∅ 0 0) [2, 1, 3] = _
    simp only [List.foldl_cons, List.foldl_nil, Finset.erase_singleton]
    have hs2 : pruneOnlyNeighborStep appx correctiveGraph q 2 0
        (SearchState.mk ∅ {0} {0} ∅ 0 0) 2 =
        SearchState.mk {2} {2, 0} {2, 0} ∅ 1 0 := by
      unfold pruneOnlyNeighborStep
      have h20 : (2 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
      have hnp : ¬ (2 ≤ ({0} : Finset (Fin 4)).card ∧
          upperBound correctiveGraph.pos q {0} ≤ appx 0 2) := fun h ↦ absurd h.1 (by decide)
      have hlt : dist (correctiveGraph.pos 2) q < upperBound correctiveGraph.pos q {0} ∨
          ({0} : Finset (Fin 4)).card < 2 := Or.inr (by decide)
      simp only [h20, hnp, hlt, ↓reduceIte]
      have hres : resizeTopResults correctiveGraph.pos q 2 (insert 2 {0}) = {2, 0} := hresize20
      simp [hres]
    rw [hs2]
    have hs1 : pruneOnlyNeighborStep appx correctiveGraph q 2 0
        (SearchState.mk {2} {2, 0} {2, 0} ∅ 1 0) 1 =
        SearchState.mk {2} {2, 0} {1, 2, 0} {1} 1 1 := by
      unfold pruneOnlyNeighborStep
      have h120 : (1 : Fin 4) ∉ ({2, 0} : Finset (Fin 4)) := by decide
      simp only [h120, ↓reduceIte, hub20, happx01]
      have hpr : 2 ≤ ({2, 0} : Finset (Fin 4)).card ∧ (4 : ℝ) ≤ 5 := ⟨by decide, by norm_num⟩
      simp [hpr]
    rw [hs1]
    unfold pruneOnlyNeighborStep
    have h3 : (3 : Fin 4) ∉ ({1, 2, 0} : Finset (Fin 4)) := by decide
    simp only [h3, ↓reduceIte, hub20]
    have hpr : 2 ≤ ({2, 0} : Finset (Fin 4)).card ∧ (4 : ℝ) ≤ appx 0 3 := ⟨by decide, happx03_ge⟩
    simp [hpr]
  have hO2 : outerStep (pruneOnlyNeighborStep appx) correctiveGraph q 2
      (SearchState.mk {2} {2, 0} {3, 1, 2, 0} {3, 1} 1 2) =
      SearchState.mk ∅ {2, 0} {3, 1, 2, 0} {3, 1} 1 2 := by
    unfold outerStep
    have hne2 : ({2} : Finset (Fin 4)).Nonempty := Finset.singleton_nonempty 2
    have hnlt : ¬ (4 : ℝ) < 3 := by norm_num
    simp only [hne2, ↓reduceDIte, nearestVertex_singleton, hub20, hd2, hnlt, ↓reduceIte]
    change List.foldl (pruneOnlyNeighborStep appx correctiveGraph q 2 2)
      (SearchState.mk (({2} : Finset (Fin 4)).erase 2) {2, 0} {3, 1, 2, 0} {3, 1} 1 2) [1] = _
    simp only [List.foldl_cons, List.foldl_nil, Finset.erase_singleton]
    unfold pruneOnlyNeighborStep
    have h1mem : (1 : Fin 4) ∈ ({3, 1, 2, 0} : Finset (Fin 4)) := by decide
    simp only [h1mem, ↓reduceIte]
  have hO_halt : outerStep (pruneOnlyNeighborStep appx) correctiveGraph q 2
      (SearchState.mk ∅ {2, 0} {3, 1, 2, 0} {3, 1} 1 2) =
      SearchState.mk ∅ {2, 0} {3, 1, 2, 0} {3, 1} 1 2 := by
    unfold outerStep; simp only [Finset.not_nonempty_empty, ↓reduceDIte]
  have hstO : croutingPruneOnlySearch appx correctiveGraph q 0 2 =
      SearchState.mk ∅ {2, 0} {3, 1, 2, 0} {3, 1} 1 2 := by
    change (outerStep (pruneOnlyNeighborStep appx) correctiveGraph q 2)^[4] (initSearchState 0) = _
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [hO1, hO2, hO_halt, hO_halt]
  -- 2. Trace `CRouting` (Algorithm 2 with error correction).
  have hC1 : outerStep (croutingNeighborStep appx) correctiveGraph q 2 (initSearchState 0) =
      SearchState.mk {2} {2, 0} {2, 0} {3, 1} 1 2 := by
    unfold outerStep
    have hinit : initSearchState (0 : Fin 4) = SearchState.mk {0} {0} {0} ∅ 0 0 := rfl
    rw [hinit]
    have hne0 : ({0} : Finset (Fin 4)).Nonempty := Finset.singleton_nonempty 0
    simp only [hne0, ↓reduceDIte, nearestVertex_singleton, upperBound_singleton, lt_irrefl,
      ↓reduceIte]
    change List.foldl (croutingNeighborStep appx correctiveGraph q 2 0)
      (SearchState.mk (({0} : Finset (Fin 4)).erase 0) {0} {0} ∅ 0 0) [2, 1, 3] = _
    simp only [List.foldl_cons, List.foldl_nil, Finset.erase_singleton]
    have hs2 : croutingNeighborStep appx correctiveGraph q 2 0
        (SearchState.mk ∅ {0} {0} ∅ 0 0) 2 =
        SearchState.mk {2} {2, 0} {2, 0} ∅ 1 0 := by
      unfold croutingNeighborStep
      have h20 : (2 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
      have hnp : ¬ ((2 : Fin 4) ∉ (∅ : Finset (Fin 4)) ∧ 2 ≤ ({0} : Finset (Fin 4)).card ∧
          upperBound correctiveGraph.pos q {0} ≤ appx 0 2) := fun h ↦ absurd h.2.1 (by decide)
      have hlt : dist (correctiveGraph.pos 2) q < upperBound correctiveGraph.pos q {0} ∨
          ({0} : Finset (Fin 4)).card < 2 := Or.inr (by decide)
      simp only [h20, hnp, hlt, ↓reduceIte]
      have hres : resizeTopResults correctiveGraph.pos q 2 (insert 2 {0}) = {2, 0} := hresize20
      simp [hres]
    rw [hs2]
    have hs1 : croutingNeighborStep appx correctiveGraph q 2 0
        (SearchState.mk {2} {2, 0} {2, 0} ∅ 1 0) 1 =
        SearchState.mk {2} {2, 0} {2, 0} {1} 1 1 := by
      unfold croutingNeighborStep
      have h120 : (1 : Fin 4) ∉ ({2, 0} : Finset (Fin 4)) := by decide
      simp only [h120, ↓reduceIte, hub20, happx01]
      have hpr : (1 : Fin 4) ∉ (∅ : Finset (Fin 4)) ∧ 2 ≤ ({2, 0} : Finset (Fin 4)).card ∧
          (4 : ℝ) ≤ 5 := ⟨by decide, by decide, by norm_num⟩
      simp [hpr]
    rw [hs1]
    unfold croutingNeighborStep
    have h3 : (3 : Fin 4) ∉ ({2, 0} : Finset (Fin 4)) := by decide
    simp only [h3, ↓reduceIte, hub20]
    have hpr : (3 : Fin 4) ∉ ({1} : Finset (Fin 4)) ∧ 2 ≤ ({2, 0} : Finset (Fin 4)).card ∧
        (4 : ℝ) ≤ appx 0 3 := ⟨by decide, by decide, happx03_ge⟩
    simp [hpr]
  have hC2 : outerStep (croutingNeighborStep appx) correctiveGraph q 2
      (SearchState.mk {2} {2, 0} {2, 0} {3, 1} 1 2) =
      SearchState.mk {1} {1, 2} {1, 2, 0} {3, 1} 2 2 := by
    unfold outerStep
    have hne2 : ({2} : Finset (Fin 4)).Nonempty := Finset.singleton_nonempty 2
    have hnlt : ¬ (4 : ℝ) < 3 := by norm_num
    simp only [hne2, ↓reduceDIte, nearestVertex_singleton, hub20, hd2, hnlt, ↓reduceIte]
    change List.foldl (croutingNeighborStep appx correctiveGraph q 2 2)
      (SearchState.mk (({2} : Finset (Fin 4)).erase 2) {2, 0} {2, 0} {3, 1} 1 2) [1] = _
    simp only [List.foldl_cons, List.foldl_nil, Finset.erase_singleton]
    unfold croutingNeighborStep
    have h120 : (1 : Fin 4) ∉ ({2, 0} : Finset (Fin 4)) := by decide
    simp only [h120, ↓reduceIte, hub20]
    have hnp : ¬ ((1 : Fin 4) ∉ ({3, 1} : Finset (Fin 4)) ∧ 2 ≤ ({2, 0} : Finset (Fin 4)).card ∧
        (4 : ℝ) ≤ appx 2 1) := fun h ↦ h.1 (by decide)
    have hlt : dist (correctiveGraph.pos 1) q < 4 ∨ ({2, 0} : Finset (Fin 4)).card < 2 :=
      Or.inl (by linarith [hd1])
    simp only [hnp, hlt, ↓reduceIte]
    have hres : resizeTopResults correctiveGraph.pos q 2 (insert 1 {2, 0}) = {1, 2} := hresize120
    simp [hres]
  have hC3 : outerStep (croutingNeighborStep appx) correctiveGraph q 2
      (SearchState.mk {1} {1, 2} {1, 2, 0} {3, 1} 2 2) =
      SearchState.mk ∅ {1, 2} {1, 2, 0} {3, 1} 2 2 := by
    unfold outerStep
    have hne1 : ({1} : Finset (Fin 4)).Nonempty := Finset.singleton_nonempty 1
    have hnlt : ¬ (3 : ℝ) < 1 := by norm_num
    simp only [hne1, ↓reduceDIte, nearestVertex_singleton, hub12, hd1, hnlt, ↓reduceIte]
    simp [correctiveGraph]
  have hC4 : outerStep (croutingNeighborStep appx) correctiveGraph q 2
      (SearchState.mk ∅ {1, 2} {1, 2, 0} {3, 1} 2 2) =
      SearchState.mk ∅ {1, 2} {1, 2, 0} {3, 1} 2 2 := by
    unfold outerStep; simp only [Finset.not_nonempty_empty, ↓reduceDIte]
  have hstC : croutingCosineSearch (Real.pi / 2) correctiveGraph q 0 2 =
      SearchState.mk ∅ {1, 2} {1, 2, 0} {3, 1} 2 2 := by
    change (outerStep (croutingNeighborStep appx) correctiveGraph q 2)^[4] (initSearchState 0) = _
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [hC1, hC2, hC3, hC4]
  -- 3. Trace `greedySearch` (Algorithm 1).
  have hG1 : outerStep greedyNeighborStep correctiveGraph q 2 (initSearchState 0) =
      SearchState.mk {1, 2} {1, 2} {3, 1, 2, 0} ∅ 3 0 := by
    unfold outerStep
    have hinit : initSearchState (0 : Fin 4) = SearchState.mk {0} {0} {0} ∅ 0 0 := rfl
    rw [hinit]
    have hne0 : ({0} : Finset (Fin 4)).Nonempty := Finset.singleton_nonempty 0
    simp only [hne0, ↓reduceDIte, nearestVertex_singleton, upperBound_singleton, lt_irrefl,
      ↓reduceIte]
    change List.foldl (greedyNeighborStep correctiveGraph q 2 0)
      (SearchState.mk (({0} : Finset (Fin 4)).erase 0) {0} {0} ∅ 0 0) [2, 1, 3] = _
    simp only [List.foldl_cons, List.foldl_nil, Finset.erase_singleton]
    have hs2 : greedyNeighborStep correctiveGraph q 2 0
        (SearchState.mk ∅ {0} {0} ∅ 0 0) 2 =
        SearchState.mk {2} {2, 0} {2, 0} ∅ 1 0 := by
      unfold greedyNeighborStep
      have h20 : (2 : Fin 4) ∉ ({0} : Finset (Fin 4)) := by decide
      have hlt : dist (correctiveGraph.pos 2) q < upperBound correctiveGraph.pos q {0} ∨
          ({0} : Finset (Fin 4)).card < 2 := Or.inr (by decide)
      simp only [h20, hlt, ↓reduceIte]
      have hres : resizeTopResults correctiveGraph.pos q 2 (insert 2 {0}) = {2, 0} := hresize20
      simp [hres]
    rw [hs2]
    have hs1 : greedyNeighborStep correctiveGraph q 2 0
        (SearchState.mk {2} {2, 0} {2, 0} ∅ 1 0) 1 =
        SearchState.mk {1, 2} {1, 2} {1, 2, 0} ∅ 2 0 := by
      unfold greedyNeighborStep
      have h120 : (1 : Fin 4) ∉ ({2, 0} : Finset (Fin 4)) := by decide
      simp only [h120, ↓reduceIte, hub20]
      have hlt : dist (correctiveGraph.pos 1) q < 4 ∨ ({2, 0} : Finset (Fin 4)).card < 2 :=
        Or.inl (by linarith [hd1])
      simp only [hlt, ↓reduceIte]
      have hres : resizeTopResults correctiveGraph.pos q 2 (insert 1 {2, 0}) = {1, 2} := hresize120
      simp [hres]
    rw [hs1]
    unfold greedyNeighborStep
    have h3 : (3 : Fin 4) ∉ ({1, 2, 0} : Finset (Fin 4)) := by decide
    simp only [h3, ↓reduceIte, hub12, hd3]
    have hng : ¬ ((8 : ℝ) < 3 ∨ ({1, 2} : Finset (Fin 4)).card < 2) := by
      intro h; rcases h with hlt | hlt
      · linarith
      · exact absurd hlt (by decide)
    simp only [hng, ↓reduceIte]
  have hG2 : outerStep greedyNeighborStep correctiveGraph q 2
      (SearchState.mk {1, 2} {1, 2} {3, 1, 2, 0} ∅ 3 0) =
      SearchState.mk {2} {1, 2} {3, 1, 2, 0} ∅ 3 0 := by
    unfold outerStep
    have hne12 : ({1, 2} : Finset (Fin 4)).Nonempty := by decide
    have hnlt : ¬ (3 : ℝ) < 1 := by norm_num
    simp only [hne12, ↓reduceDIte, hnear12, hub12, hd1, hnlt, ↓reduceIte]
    have herase : ({1, 2} : Finset (Fin 4)).erase 1 = {2} := by decide
    simp [correctiveGraph, herase]
  have hG3 : outerStep greedyNeighborStep correctiveGraph q 2
      (SearchState.mk {2} {1, 2} {3, 1, 2, 0} ∅ 3 0) =
      SearchState.mk ∅ {1, 2} {3, 1, 2, 0} ∅ 3 0 := by
    unfold outerStep
    have hne2 : ({2} : Finset (Fin 4)).Nonempty := Finset.singleton_nonempty 2
    simp only [hne2, ↓reduceDIte, nearestVertex_singleton, hub12, hd2, lt_irrefl, ↓reduceIte]
    change List.foldl (greedyNeighborStep correctiveGraph q 2 2)
      (SearchState.mk (({2} : Finset (Fin 4)).erase 2) {1, 2} {3, 1, 2, 0} ∅ 3 0) [1] = _
    simp only [List.foldl_cons, List.foldl_nil, Finset.erase_singleton]
    unfold greedyNeighborStep
    have h1mem : (1 : Fin 4) ∈ ({3, 1, 2, 0} : Finset (Fin 4)) := by decide
    simp only [h1mem, ↓reduceIte]
  have hG4 : outerStep greedyNeighborStep correctiveGraph q 2
      (SearchState.mk ∅ {1, 2} {3, 1, 2, 0} ∅ 3 0) =
      SearchState.mk ∅ {1, 2} {3, 1, 2, 0} ∅ 3 0 := by
    unfold outerStep; simp only [Finset.not_nonempty_empty, ↓reduceDIte]
  have hstG : greedySearch correctiveGraph q 0 2 =
      SearchState.mk ∅ {1, 2} {3, 1, 2, 0} ∅ 3 0 := by
    change (outerStep greedyNeighborStep correctiveGraph q 2)^[4] (initSearchState 0) = _
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [hG1, hG2, hG3, hG4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstO]; decide
  · rw [hstO]
    exact recallAtK_eq_zero_of_disjoint 1 (by decide)
  · rw [hstC]
  · rw [hstG]
  · rw [hstC]
    exact (recallAtK_eq_one_iff (K := 1) Nat.one_pos {1, 2} {1} (by decide)).mpr (by decide)
  · rw [hstC]
  · rw [hstG]
  · rw [hstC, hstG]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2509_00365

end
