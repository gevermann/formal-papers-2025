module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Songyu Liu, Ioannis
   Panageas, "Exact Learning of Weighted Graphs Using Composite Queries", arXiv:2511.14882,
   https://arxiv.org/abs/2511.14882, DOI: https://doi.org/10.1007/978-3-031-98740-3_8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Graph Reconstruction via Composite Queries: Core Definitions

Core mathematical definitions and query-model infrastructure for the formalization of
Michael T. Goodrich, Songyu Liu, and Ioannis Panageas, *"Exact Learning of Weighted Graphs Using
Composite Queries"* (`arXiv:2511.14882`).

## Main definitions

* `WeightedSimpleGraph`: undirected simple graph with edge weights in `[1, ∞)` and `0` on
  non-edges (§1.1, §2).
* `WeightedSimpleGraph.layer`: the weight-threshold subgraph `G[w ≥ W_thr]` (§1.1, §2).
* `WeightedSimpleGraph.layerDist`, `WeightedSimpleGraph.layerDistSet`: shortest weighted path
  distance in `G[w ≥ W_thr]` valued in `WithTop ℝ`, returning `⊤` (`+∞`) when unreachable (§1.1).
* `WeightedSimpleGraph.IsTransitiveEdge`: transitive edges (Definition 1, `def:transitive`,
  `main.tex:295-302`), together with distance-oracle indistinguishability (`fig:transitive`).
* `twoHopNeighborhood`, `weightedClosedBall`, `voronoiCluster`, `extendedVoronoiCell`,
  `ntExtendedVoronoiCell`: hop neighborhoods, closed metric balls, Voronoi clusters `C(b)`, and
  extended Voronoi cells `D_a` (§2, §3, §A).
* `CompositeQuery`, `NoThresholdQuery`, `RandFreeM`, `retryDist`: adaptive randomized oracle query
  programs on top of `Cslib.FreeM` and Las Vegas geometric retry distributions.
-/

public section

open scoped ENNReal NNReal
open Finset SimpleGraph

namespace Papers.arxiv_2511_14882

/-! ### Weighted simple graphs and weight-threshold layers -/

/-- An undirected weighted simple graph `G = (V, E, w)` whose edge weights satisfy `w(u, v) ≥ 1`
for edges `uv ∈ E` and `w(u, v) = 0` for non-edges (§1.1, §2 of `arXiv:2511.14882`). -/
@[ext]
public structure WeightedSimpleGraph (V : Type*) where
  /-- The underlying simple graph `(V, E)`. -/
  graph : SimpleGraph V
  /-- Edge-weight function on unordered vertex pairs `Sym2 V`. -/
  weight : Sym2 V → ℝ
  /-- Every edge has weight at least `1`. -/
  weight_ge_one : ∀ ⦃u v : V⦄, graph.Adj u v → 1 ≤ weight s(u, v)
  /-- Non-edges have weight `0`. -/
  weight_zero_of_not_adj : ∀ ⦃u v : V⦄, ¬ graph.Adj u v → weight s(u, v) = 0

namespace WeightedSimpleGraph

variable {V : Type*} (G : WeightedSimpleGraph V)

/-- Edge weights of adjacent vertices are strictly positive. -/
public theorem weight_pos {u v : V} (h : G.graph.Adj u v) : 0 < G.weight s(u, v) :=
  lt_of_lt_of_le zero_lt_one (G.weight_ge_one h)

/-- Edge weights are nonnegative on all pairs of vertices. -/
public theorem weight_nonneg (u v : V) : 0 ≤ G.weight s(u, v) := by
  by_cases h : G.graph.Adj u v
  · exact (G.weight_pos h).le
  · rw [G.weight_zero_of_not_adj h]

/-- `G.weight s(u, v) ≠ 0` characterizes adjacency in `G.graph`. -/
public theorem weight_ne_zero_iff (u v : V) : G.weight s(u, v) ≠ 0 ↔ G.graph.Adj u v := by
  constructor
  · intro hne
    by_contra h
    exact hne (G.weight_zero_of_not_adj h)
  · intro h
    exact (G.weight_pos h).ne'

/-- The maximum edge weight `W_max` of a finite weighted graph, defaulting to `1` on an edgeless
graph so that all edge weights lie in `[1, W_max]` (§1.3, §2). -/
public noncomputable def maxWeight [Fintype V] (G : WeightedSimpleGraph V) : ℝ := by
  classical
  exact if h : G.graph.edgeFinset.Nonempty then
    (G.graph.edgeFinset.image G.weight).max' (h.image _)
  else 1

/-- The maximum weight `W_max` is always at least `1`. -/
public theorem one_le_maxWeight [Fintype V] : 1 ≤ G.maxWeight := by
  classical
  unfold maxWeight
  split_ifs with h
  · obtain ⟨e, he⟩ := h
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.graph.Adj u v := G.graph.mem_edgeFinset.mp he
      exact (G.weight_ge_one hadj).trans
        (Finset.le_max' _ _ (Finset.mem_image_of_mem G.weight he))
  · exact le_rfl

/-- Every edge weight is bounded above by `G.maxWeight`. -/
public theorem weight_le_maxWeight [Fintype V] {u v : V} (h : G.graph.Adj u v) :
    G.weight s(u, v) ≤ G.maxWeight := by
  classical
  have hmem : s(u, v) ∈ G.graph.edgeFinset := G.graph.mem_edgeFinset.mpr h
  have hne : G.graph.edgeFinset.Nonempty := ⟨s(u, v), hmem⟩
  unfold maxWeight
  rw [dite_eq_left hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem G.weight hmem)

/-- `G.maxWeight ≤ B` whenever `1 ≤ B` and every edge has weight `≤ B`. -/
public theorem maxWeight_le_of_forall_le [Fintype V] {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ ⦃u v : V⦄, G.graph.Adj u v → G.weight s(u, v) ≤ B) : G.maxWeight ≤ B := by
  classical
  unfold maxWeight
  split_ifs with hne
  · refine Finset.max'_le _ _ _ fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    induction e using Sym2.ind with
    | _ u v => exact hB (G.graph.mem_edgeFinset.mp he)
  · exact hB1

/-- On an edgeless graph, `G.maxWeight = 1`. -/
public theorem maxWeight_eq_one_of_not_nonempty [Fintype V] [DecidableRel G.graph.Adj]
    (h : ¬ G.graph.edgeFinset.Nonempty) : G.maxWeight = 1 :=
  le_antisymm
    (G.maxWeight_le_of_forall_le le_rfl fun u v huv =>
      absurd ⟨s(u, v), G.graph.mem_edgeFinset.mpr huv⟩ h)
    G.one_le_maxWeight

/-- Layer `G[w ≥ W_thr]`: the subgraph on `V` retaining edges of weight at least `thr` (§1.1). -/
public def layer (G : WeightedSimpleGraph V) (thr : ℝ) : SimpleGraph V where
  Adj u v := G.graph.Adj u v ∧ thr ≤ G.weight s(u, v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun v h => G.graph.loopless.irrefl v h.1⟩

/-- Adjacency characterization for the threshold layer `G[w ≥ thr]`. -/
public theorem layer_adj_iff (thr : ℝ) (u v : V) :
    (G.layer thr).Adj u v ↔ G.graph.Adj u v ∧ thr ≤ G.weight s(u, v) := Iff.rfl

/-- Every layer `G[w ≥ thr]` is a subgraph of `G.graph`. -/
public theorem layer_le (thr : ℝ) : G.layer thr ≤ G.graph :=
  fun _ _ h => h.1

/-- Monotonicity of layers: if `thr₁ ≤ thr₂`, then `G[w ≥ thr₂] ⊆ G[w ≥ thr₁]` (§1.1). -/
public theorem layer_anti {thr₁ thr₂ : ℝ} (h : thr₁ ≤ thr₂) : G.layer thr₂ ≤ G.layer thr₁ :=
  fun _ _ huv => ⟨huv.1, h.trans huv.2⟩

/-- When `thr ≤ 1`, the threshold layer `G[w ≥ thr]` coincides with `G.graph` (§1.1). -/
public theorem layer_eq_graph_of_le_one {thr : ℝ} (h : thr ≤ 1) : G.layer thr = G.graph := by
  ext u v
  exact ⟨fun huv => huv.1, fun huv => ⟨huv, h.trans (G.weight_ge_one huv)⟩⟩

/-- Setting `thr = 1` recovers the original graph `G.graph`. -/
@[simp]
public theorem layer_one : G.layer 1 = G.graph :=
  G.layer_eq_graph_of_le_one le_rfl

/-- Vertex degrees in a layer `G[w ≥ thr]` do not exceed degrees in `G.graph`. -/
public theorem layer_degree_le [Fintype V] (thr : ℝ) [DecidableRel (G.layer thr).Adj]
    [DecidableRel G.graph.Adj] (v : V) :
    (G.layer thr).degree v ≤ G.graph.degree v :=
  SimpleGraph.degree_le_of_le (G.layer_le thr)

/-- Every edge of `G.layer thr` has weight at least `max 1 thr`. -/
public theorem layer_weight_ge_thr {thr : ℝ} {u v : V} (h : (G.layer thr).Adj u v) :
    thr ≤ G.weight s(u, v) := h.2

/-- Every edge of `G.layer thr` has weight at least `1`. -/
public theorem layer_weight_ge_one {thr : ℝ} {u v : V} (h : (G.layer thr).Adj u v) :
    1 ≤ G.weight s(u, v) := G.weight_ge_one h.1

/-- Every edge of `G.layer thr` has strictly positive weight. -/
public theorem layer_weight_pos {thr : ℝ} {u v : V} (h : (G.layer thr).Adj u v) :
    0 < G.weight s(u, v) := G.weight_pos h.1

/-- Any walk in `G.layer thr` has weighted length at least `p.length * thr` when `0 ≤ thr`. -/
public theorem walkLength_ge_length_mul_thr {thr : ℝ} {u v : V} (p : (G.layer thr).Walk u v) :
    (p.length : ℝ) * thr ≤ SimpleGraph.walkLength G.weight p := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      SimpleGraph.walkLength_cons]
    linarith [h.2]

/-- Any walk in `G.layer thr` has weighted length at least its hop length `p.length`. -/
public theorem walkLength_ge_length {thr : ℝ} {u v : V} (p : (G.layer thr).Walk u v) :
    (p.length : ℝ) ≤ SimpleGraph.walkLength G.weight p := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, SimpleGraph.walkLength_cons]
    linarith [G.weight_ge_one h.1]

/-- Shortest weighted path distance `q_d(u, v, thr)` in `G[w ≥ thr]`, returning `⊤` (`+∞`) when
`u` and `v` are in different connected components (§1.1). -/
public noncomputable def layerDist (G : WeightedSimpleGraph V) (thr : ℝ) (u v : V) : WithTop ℝ := by
  classical
  exact if (G.layer thr).Reachable u v then
    (SimpleGraph.vertexDist (G.layer thr) G.weight u v : WithTop ℝ)
  else ⊤

/-- For reachable vertices, `layerDist` equals `SimpleGraph.vertexDist` coerced to `WithTop ℝ`. -/
public theorem layerDist_of_reachable {thr : ℝ} {u v : V} (h : (G.layer thr).Reachable u v) :
    G.layerDist thr u v = (SimpleGraph.vertexDist (G.layer thr) G.weight u v : WithTop ℝ) := by
  classical
  simp [layerDist, h]

/-- For unreachable vertices, `layerDist` equals `⊤`. -/
public theorem layerDist_of_not_reachable {thr : ℝ} {u v : V}
    (h : ¬ (G.layer thr).Reachable u v) :
    G.layerDist thr u v = ⊤ := by
  classical
  simp [layerDist, h]

/-- `layerDist` is finite iff `u` and `v` are reachable in `G.layer thr`. -/
public theorem layerDist_ne_top_iff {thr : ℝ} {u v : V} :
    G.layerDist thr u v ≠ ⊤ ↔ (G.layer thr).Reachable u v := by
  classical
  by_cases h : (G.layer thr).Reachable u v
  · simp [layerDist, h]
  · simp [layerDist, h]

/-- Distance from a vertex to itself is `0`. -/
@[simp]
public theorem layerDist_self (thr : ℝ) (u : V) : G.layerDist thr u u = 0 := by
  rw [G.layerDist_of_reachable (SimpleGraph.Reachable.refl u)]
  exact congrArg WithTop.some
    (SimpleGraph.vertexDist_self (fun _ _ h => (G.layer_weight_pos h).le) u)

/-- Layer distance is symmetric. -/
public theorem layerDist_comm (thr : ℝ) (u v : V) :
    G.layerDist thr u v = G.layerDist thr v u := by
  classical
  by_cases h : (G.layer thr).Reachable u v
  · rw [G.layerDist_of_reachable h, G.layerDist_of_reachable h.symm,
      SimpleGraph.vertexDist_comm]
  · have h' : ¬ (G.layer thr).Reachable v u := fun hvu => h hvu.symm
    rw [G.layerDist_of_not_reachable h, G.layerDist_of_not_reachable h']

/-- Layer distance satisfies the triangle inequality unconditionally in `WithTop ℝ` (§1.1). -/
public theorem layerDist_triangle (thr : ℝ) (u v x : V) :
    G.layerDist thr u x ≤ G.layerDist thr u v + G.layerDist thr v x := by
  classical
  by_cases huv : (G.layer thr).Reachable u v
  · by_cases hvx : (G.layer thr).Reachable v x
    · have hux : (G.layer thr).Reachable u x := huv.trans hvx
      rw [G.layerDist_of_reachable hux, G.layerDist_of_reachable huv,
        G.layerDist_of_reachable hvx, ← WithTop.coe_add, WithTop.coe_le_coe]
      exact SimpleGraph.vertexDist_triangle
        (fun _ _ h => (G.layer_weight_pos h).le) huv hvx
    · rw [G.layerDist_of_not_reachable hvx, WithTop.add_top]
      exact le_top
  · rw [G.layerDist_of_not_reachable huv, WithTop.top_add]
    exact le_top

/-- Adjacent vertices in `G.layer thr` have layer distance at most their edge weight. -/
public theorem layerDist_adj_le {thr : ℝ} {u v : V} (h : (G.layer thr).Adj u v) :
    G.layerDist thr u v ≤ (G.weight s(u, v) : WithTop ℝ) := by
  rw [G.layerDist_of_reachable h.reachable, WithTop.coe_le_coe]
  exact SimpleGraph.vertexDist_adj_le (fun _ _ hab => (G.layer_weight_pos hab).le) h

/-- For any edge `uv` in `G.layer thr` with `w(u, v) < 2 * thr` (where `thr > 0`), the shortest
weighted path between `u` and `v` in `G.layer thr` has length exactly `w(u, v)` (`main.tex:697`). -/
public theorem vertexDist_eq_weight_of_lt_two_mul [Finite V] {thr : ℝ} {u v : V}
    (hthr : 0 < thr) (h : (G.layer thr).Adj u v) (hlt : G.weight s(u, v) < 2 * thr) :
    SimpleGraph.vertexDist (G.layer thr) G.weight u v = G.weight s(u, v) := by
  have hw : ∀ ⦃a b : V⦄, (G.layer thr).Adj a b → 0 ≤ G.weight s(a, b) :=
    fun _ _ hab => (G.layer_weight_pos hab).le
  apply le_antisymm (SimpleGraph.vertexDist_adj_le hw h)
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw h.reachable
  rw [← hp]
  cases p with
  | nil => exact absurd rfl h.ne
  | cons hadj q =>
    cases q with
    | nil =>
      rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil, add_zero]
    | cons hadj2 q2 =>
      have hlen : 2 * thr ≤ SimpleGraph.walkLength G.weight (Walk.cons hadj (Walk.cons hadj2 q2)) :=
        by
          have hge := G.walkLength_ge_length_mul_thr (Walk.cons hadj (Walk.cons hadj2 q2))
          have h2 : (2 : ℝ) ≤ ((Walk.cons hadj (Walk.cons hadj2 q2)).length : ℝ) := by
            simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
            linarith
          nlinarith
      linarith

/-- Distance `d(A, v) = min_{a ∈ A} d(a, v)` from a finite vertex subset `A` to `v` in
`G[w ≥ thr]`, returning `⊤` when `A = ∅` (§2). -/
public noncomputable def layerDistSet (G : WeightedSimpleGraph V) (thr : ℝ) (A : Finset V)
    (v : V) : WithTop ℝ :=
  A.inf (fun a => G.layerDist thr a v)

/-- `d(∅, v) = ⊤`. -/
@[simp]
public theorem layerDistSet_empty (thr : ℝ) (v : V) : G.layerDistSet thr ∅ v = ⊤ := by
  simp [layerDistSet]

/-- `d(A, v) ≤ d(a, v)` for every `a ∈ A`. -/
public theorem layerDistSet_le (thr : ℝ) {A : Finset V} {a : V} (ha : a ∈ A) (v : V) :
    G.layerDistSet thr A v ≤ G.layerDist thr a v :=
  Finset.inf_le ha

/-- Monotonicity of `d(A, v)` in `A`: larger sets have smaller distances. -/
public theorem layerDistSet_anti (thr : ℝ) {A₁ A₂ : Finset V} (h : A₁ ⊆ A₂) (v : V) :
    G.layerDistSet thr A₂ v ≤ G.layerDistSet thr A₁ v :=
  Finset.inf_mono h

/-- `d(A, v)` is attained by some element `a ∈ A` whenever `A` is nonempty. -/
public theorem exists_layerDist_eq_layerDistSet (thr : ℝ) {A : Finset V} (hA : A.Nonempty)
    (v : V) : ∃ a ∈ A, G.layerDist thr a v = G.layerDistSet thr A v := by
  classical
  obtain ⟨a, ha, hmin⟩ := A.exists_min_image (fun x => G.layerDist thr x v) hA
  refine ⟨a, ha, le_antisymm ?_ (G.layerDistSet_le thr ha v)⟩
  exact Finset.le_inf fun x hx => hmin x hx

/-- `layerDistSet` union formula: `d(A ∪ B, v) = min (d(A, v)) (d(B, v))`. -/
public theorem layerDistSet_union [DecidableEq V] (thr : ℝ) (A B : Finset V) (v : V) :
    G.layerDistSet thr (A ∪ B) v = min (G.layerDistSet thr A v) (G.layerDistSet thr B v) :=
  Finset.inf_union

/-! ### Definition 1: Transitive edges and distance-oracle indistinguishability -/

/-- **Definition 1 (`def:transitive`, `main.tex:295-302`)**: An edge `uv` of `G` is *transitive* if
there exists an alternate path between `u` and `v` (not using the edge `uv`) whose weighted length
is at most `w(u, v)`. -/
public def IsTransitiveEdge (G : WeightedSimpleGraph V) (u v : V) : Prop :=
  G.graph.Adj u v ∧
    ∃ p : (G.graph.deleteEdges {s(u, v)}).Walk u v,
      SimpleGraph.walkLength G.weight p ≤ G.weight s(u, v)

private theorem walkLength_mapLe {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (w : Sym2 V → ℝ) {u v : V} (p : G₁.Walk u v) :
    SimpleGraph.walkLength w (p.mapLe h) = SimpleGraph.walkLength w p := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp [Walk.mapLe, SimpleGraph.walkLength_cons, ih]

private theorem walkLength_transfer {V : Type*} {G₁ G₂ : SimpleGraph V}
    (w : Sym2 V → ℝ) {u v : V} (p : G₁.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ G₂.edgeSet) :
    SimpleGraph.walkLength w (p.transfer G₂ hp) = SimpleGraph.walkLength w p := by
  simp [SimpleGraph.walkLength, Walk.edges_transfer]

private theorem walkLength_toDeleteEdges {V : Type*} {G : SimpleGraph V} (s : Set (Sym2 V))
    (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∉ s) :
    SimpleGraph.walkLength w (p.toDeleteEdges s hp) = SimpleGraph.walkLength w p :=
  walkLength_transfer w p _

/-- Because every edge has weight at least `1 > 0`, an edge `uv` is transitive if and only if
there exists a walk of hop-length at least `2` between `u` and `v` in `G` with weighted length at
most `w(u, v)`. -/
public theorem isTransitiveEdge_iff_exists_walk_length_ge_two {u v : V} :
    G.IsTransitiveEdge u v ↔
      G.graph.Adj u v ∧
        ∃ p : G.graph.Walk u v, 2 ≤ p.length ∧
          SimpleGraph.walkLength G.weight p ≤ G.weight s(u, v) := by
  constructor
  · rintro ⟨hadj, p, hp⟩
    refine ⟨hadj, p.mapLe (SimpleGraph.deleteEdges_le _), ?_, ?_⟩
    · have hne : u ≠ v := hadj.ne
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ w _ h1 q =>
        cases q with
        | nil =>
          exfalso
          have hdel := SimpleGraph.deleteEdges_adj.mp h1
          exact hdel.2 (Set.mem_singleton s(u, v))
        | cons h2 q2 =>
          simp only [Walk.length_mapLe, Walk.length_cons]
          omega
    · rwa [walkLength_mapLe]
  · rintro ⟨hadj, p, hlen, hp⟩
    refine ⟨hadj, ?_⟩
    have hnotmem : ∀ e ∈ p.edges, e ∉ ({s(u, v)} : Set (Sym2 V)) := by
      intro e he hmem_set
      have hmem : s(u, v) ∈ p.edges := by
        rw [Set.mem_singleton_iff] at hmem_set
        rwa [← hmem_set]
      have hsum_ge : G.weight s(u, v) + 1 ≤ SimpleGraph.walkLength G.weight p := by
        have hlen_edges : 2 ≤ p.edges.length := by simpa [Walk.length_edges] using hlen
        have hpos_edges : ∀ e ∈ p.edges, (1 : ℝ) ≤ G.weight e := by
          intro e he
          induction e using Sym2.ind with
          | _ a b => exact G.weight_ge_one (p.edges_subset_edgeSet he)
        obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hmem
        have hl_len : 1 ≤ l₁.length + l₂.length := by
          have : p.edges.length = l₁.length + 1 + l₂.length := by
            rw [heq, List.length_append, List.length_cons]
            omega
          omega
        have hmap : (p.edges.map G.weight).sum =
            (l₁.map G.weight).sum + G.weight s(u, v) + (l₂.map G.weight).sum := by
          rw [heq, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          ring
        have hge1 : (l₁.length : ℝ) ≤ (l₁.map G.weight).sum := by
          have := List.sum_le_sum (f := fun _ => (1 : ℝ)) (g := G.weight) (l := l₁)
            (fun e he => hpos_edges e (by rw [heq]; simp [he]))
          simpa using this
        have hge2 : (l₂.length : ℝ) ≤ (l₂.map G.weight).sum := by
          have := List.sum_le_sum (f := fun _ => (1 : ℝ)) (g := G.weight) (l := l₂)
            (fun e he => hpos_edges e (by rw [heq]; simp [he]))
          simpa using this
        have hcast : (1 : ℝ) ≤ (l₁.length : ℝ) + (l₂.length : ℝ) := by exact_mod_cast hl_len
        unfold SimpleGraph.walkLength
        linarith
      linarith
    refine ⟨p.toDeleteEdges {s(u, v)} hnotmem, ?_⟩
    rwa [walkLength_toDeleteEdges]

/-- Deleting a single edge `uv` from a weighted simple graph. -/
public noncomputable def deleteEdge (G : WeightedSimpleGraph V) (u v : V) :
    WeightedSimpleGraph V where
  graph := G.graph.deleteEdges {s(u, v)}
  weight e := by
    classical
    exact if e = s(u, v) then 0 else G.weight e
  weight_ge_one a b hab := by
    classical
    have hdel := SimpleGraph.deleteEdges_adj.mp hab
    have hne : s(a, b) ≠ s(u, v) := fun heq => hdel.2 (Set.mem_singleton_iff.mpr heq)
    simp only [hne, ↓reduceIte]
    exact G.weight_ge_one hdel.1
  weight_zero_of_not_adj a b hnot := by
    classical
    by_cases heq : s(a, b) = s(u, v)
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      refine G.weight_zero_of_not_adj (fun hadj => hnot ?_)
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hadj, fun hmem => heq (Set.mem_singleton_iff.mp hmem)⟩

/-- **Indistinguishability under `q_d` alone (`main.tex:287-303`, Figure 2)**: removing a transitive
edge `uv` leaves all shortest-path distance queries `q_d(x, y, 1)` completely unchanged. -/
public theorem layerDist_deleteEdge_eq_of_isTransitiveEdge [Finite V] {u v : V}
    (htr : G.IsTransitiveEdge u v) (x y : V) :
    (G.deleteEdge u v).layerDist 1 x y = G.layerDist 1 x y := by
  classical
  obtain ⟨hadj, q_uv, hq_uv⟩ := htr
  have hG1 : (G.deleteEdge u v).layer 1 = G.graph.deleteEdges {s(u, v)} := by
    rw [WeightedSimpleGraph.layer_one]
    rfl
  have hG2 : G.layer 1 = G.graph := G.layer_one
  have hwt_del : ∀ {a b : V} (p : (G.graph.deleteEdges {s(u, v)}).Walk a b),
      SimpleGraph.walkLength (G.deleteEdge u v).weight p = SimpleGraph.walkLength G.weight p := by
    intro a b p
    induction p with
    | nil => rfl
    | cons h r ih =>
      rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons, ih]
      have hdel := SimpleGraph.deleteEdges_adj.mp h
      have hne : s(_, _) ≠ s(u, v) := fun heq => hdel.2 (Set.mem_singleton_iff.mpr heq)
      simp [deleteEdge, hne]
  have hreplace : ∀ {a b : V} (p : G.graph.Walk a b),
      ∃ p' : (G.graph.deleteEdges {s(u, v)}).Walk a b,
        SimpleGraph.walkLength G.weight p' ≤ SimpleGraph.walkLength G.weight p := by
    intro a b p
    induction p with
    | nil => exact ⟨Walk.nil, le_rfl⟩
    | @cons a c b h r ih =>
      obtain ⟨r', hr'⟩ := ih
      by_cases heq : s(a, c) = s(u, v)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨q_uv.append r', ?_⟩
          rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_cons]
          linarith
        · refine ⟨q_uv.reverse.append r', ?_⟩
          have hswap : G.weight s(a, c) = G.weight s(c, a) := by rw [Sym2.eq_swap]
          rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_reverse,
            SimpleGraph.walkLength_cons, hswap]
          linarith
      · have hdel : (G.graph.deleteEdges {s(u, v)}).Adj a c := by
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨h, fun hmem => heq (Set.mem_singleton_iff.mp hmem)⟩
        refine ⟨Walk.cons hdel r', ?_⟩
        rw [SimpleGraph.walkLength_cons, SimpleGraph.walkLength_cons]
        linarith
  have hreach : (G.graph.deleteEdges {s(u, v)}).Reachable x y ↔ G.graph.Reachable x y := by
    constructor
    · rintro ⟨p⟩; exact ⟨p.mapLe (SimpleGraph.deleteEdges_le _)⟩
    · rintro ⟨p⟩; obtain ⟨p', -⟩ := hreplace p; exact ⟨p'⟩
  by_cases hxy : G.graph.Reachable x y
  · have hxy' : ((G.deleteEdge u v).layer 1).Reachable x y := by rw [hG1]; exact hreach.mpr hxy
    have hxy2 : (G.layer 1).Reachable x y := by rw [hG2]; exact hxy
    rw [(G.deleteEdge u v).layerDist_of_reachable hxy', G.layerDist_of_reachable hxy2]
    congr 1
    simp only [hG1, hG2]
    have hw1 : ∀ ⦃a b : V⦄, (G.graph.deleteEdges {s(u, v)}).Adj a b →
        0 ≤ (G.deleteEdge u v).weight s(a, b) :=
      fun _ _ h => ((G.deleteEdge u v).weight_pos h).le
    have hw2 : ∀ ⦃a b : V⦄, G.graph.Adj a b → 0 ≤ G.weight s(a, b) :=
      fun _ _ h => (G.weight_pos h).le
    apply le_antisymm
    · obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw2 hxy
      obtain ⟨p', hp'⟩ := hreplace p
      exact (SimpleGraph.vertexDist_le hw1 p').trans (by rw [hwt_del p', ← hp]; exact hp')
    · obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw1 (hreach.mpr hxy)
      rw [← hp, hwt_del p]
      exact (SimpleGraph.vertexDist_le hw2 (p.mapLe (SimpleGraph.deleteEdges_le _))).trans_eq
        (walkLength_mapLe _ _ p)
  · have hxy' : ¬ ((G.deleteEdge u v).layer 1).Reachable x y := by
      rw [hG1]; exact fun h => hxy (hreach.mp h)
    have hxy2 : ¬ (G.layer 1).Reachable x y := by rw [hG2]; exact hxy
    rw [(G.deleteEdge u v).layerDist_of_not_reachable hxy', G.layerDist_of_not_reachable hxy2]

/-- Concrete 3-vertex example matching Figure 2 (`fig:transitive`, `main.tex:283`): two distinct
weighted graphs on `Fin 3` (`0—1—2` with weights `1, 1` vs adding transitive edge `0—2` of weight
`3`) produce identical distance queries `q_d(x, y, 1)` for every pair of vertices. -/
public theorem exists_distinct_graphs_same_layerDist :
    ∃ G₁ G₂ : WeightedSimpleGraph (Fin 3),
      G₁.graph ≠ G₂.graph ∧ ∀ x y : Fin 3, G₁.layerDist 1 x y = G₂.layerDist 1 x y := by
  let G₂ : WeightedSimpleGraph (Fin 3) := {
    graph := ⊤
    weight := fun e =>
      if e = s((0 : Fin 3), 2) then 3
      else if e = s(0, 1) ∨ e = s(1, 2) then 1
      else 0
    weight_ge_one := fun u v h => by
      fin_cases u <;> fin_cases v <;> simp_all
    weight_zero_of_not_adj := fun u v h => by
      fin_cases u <;> fin_cases v <;> simp_all
  }
  have htr : G₂.IsTransitiveEdge 0 2 := by
    refine ⟨by decide, ?_⟩
    have h01 : (G₂.graph.deleteEdges {s((0 : Fin 3), 2)}).Adj 0 1 := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨by decide, by simp⟩
    have h12 : (G₂.graph.deleteEdges {s((0 : Fin 3), 2)}).Adj 1 2 := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨by decide, by simp⟩
    refine ⟨Walk.cons h01 (Walk.cons h12 Walk.nil), ?_⟩
    simp [SimpleGraph.walkLength, G₂]
    norm_num
  refine ⟨G₂.deleteEdge 0 2, G₂, ?_,
    fun x y => G₂.layerDist_deleteEdge_eq_of_isTransitiveEdge htr x y⟩
  intro heq
  have h1 : (G₂.deleteEdge 0 2).graph.Adj 0 2 := by
    rw [heq]
    decide
  exact (SimpleGraph.deleteEdges_adj.mp h1).2 (Set.mem_singleton s((0 : Fin 3), 2))

end WeightedSimpleGraph

/-! ### Neighborhoods, closed balls, Voronoi clusters, and extended Voronoi cells -/

section Voronoi

variable {V : Type*} [Fintype V]

/-- Closed 1-hop neighborhood `N(v) = {u ∈ V : δ(u, v) ≤ 1}` in a simple graph (§2). -/
public noncomputable def hopNeighborhood (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => G.edist v u ≤ 1)

/-- Closed 2-hop neighborhood `N_2(v) = {u ∈ V : δ(u, v) ≤ 2}` in a simple graph (§2). -/
public noncomputable def twoHopNeighborhood (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => G.edist v u ≤ 2)

/-- Membership characterization for `twoHopNeighborhood`. -/
public theorem mem_twoHopNeighborhood_iff (G : SimpleGraph V) (v u : V) :
    u ∈ twoHopNeighborhood G v ↔ G.edist v u ≤ 2 := by
  classical
  simp [twoHopNeighborhood]

/-- Every vertex belongs to its own 2-hop neighborhood. -/
public theorem self_mem_twoHopNeighborhood (G : SimpleGraph V) (v : V) :
    v ∈ twoHopNeighborhood G v := by
  rw [mem_twoHopNeighborhood_iff, SimpleGraph.edist_self]
  exact bot_le

/-- Every neighbor of `v` belongs to `twoHopNeighborhood G v`. -/
public theorem adj_mem_twoHopNeighborhood {G : SimpleGraph V} {v u : V} (h : G.Adj v u) :
    u ∈ twoHopNeighborhood G v := by
  rw [mem_twoHopNeighborhood_iff, SimpleGraph.edist_eq_one_iff_adj.mpr h]
  exact one_le_two

/-- Every neighbor of a neighbor of `v` belongs to `twoHopNeighborhood G v`. -/
public theorem two_step_mem_twoHopNeighborhood {G : SimpleGraph V} {v w u : V}
    (h1 : G.Adj v w) (h2 : G.Adj w u) : u ∈ twoHopNeighborhood G v := by
  rw [mem_twoHopNeighborhood_iff]
  calc G.edist v u ≤ G.edist v w + G.edist w u := G.edist_triangle
    _ = 1 + 1 := by rw [SimpleGraph.edist_eq_one_iff_adj.mpr h1,
        SimpleGraph.edist_eq_one_iff_adj.mpr h2]
    _ = 2 := by norm_num

/-- Closed weighted metric ball `B̄(a, r) = {v ∈ V : d(a, v) ≤ r}` in `G[w ≥ thr]` (§A.1). -/
public noncomputable def weightedClosedBall (G : WeightedSimpleGraph V) (thr : ℝ) (a : V)
    (r : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.layerDist thr a v ≤ (r : WithTop ℝ))

/-- Membership characterization for `weightedClosedBall`. -/
public theorem mem_weightedClosedBall_iff (G : WeightedSimpleGraph V) (thr : ℝ) (a : V)
    (r : ℝ) (v : V) :
    v ∈ weightedClosedBall G thr a r ↔ G.layerDist thr a v ≤ (r : WithTop ℝ) := by
  classical
  simp [weightedClosedBall]

/-- Voronoi cluster `C(b) = {v ∈ V : d(b, v) < d(A, v)}` relative to centers `A` (§3, §A). -/
public noncomputable def voronoiCluster (G : WeightedSimpleGraph V) (thr : ℝ) (A : Finset V)
    (b : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.layerDist thr b v < G.layerDistSet thr A v)

/-- Membership characterization for `voronoiCluster`. -/
public theorem mem_voronoiCluster_iff (G : WeightedSimpleGraph V) (thr : ℝ) (A : Finset V)
    (b v : V) :
    v ∈ voronoiCluster G thr A b ↔ G.layerDist thr b v < G.layerDistSet thr A v := by
  classical
  simp [voronoiCluster]

/-- Monotonicity of `voronoiCluster`: adding more centers shrinks `C(b)`. -/
public theorem voronoiCluster_anti (G : WeightedSimpleGraph V) (thr : ℝ) {A₁ A₂ : Finset V}
    (h : A₁ ⊆ A₂) (b : V) :
    voronoiCluster G thr A₂ b ⊆ voronoiCluster G thr A₁ b := by
  intro v hv
  rw [mem_voronoiCluster_iff] at hv ⊢
  exact lt_of_lt_of_le hv (G.layerDistSet_anti thr h v)

/-- Extended Voronoi cell `D_a = N_2(a) ∪ ⋃_{b ∈ N_2(a)} C(b)` used by `RECONSTRUCT-SUB` (§3). -/
public noncomputable def extendedVoronoiCell (G : WeightedSimpleGraph V) (thr : ℝ) (A : Finset V)
    (a : V) : Finset V := by
  classical
  exact twoHopNeighborhood (G.layer thr) a ∪
    (twoHopNeighborhood (G.layer thr) a).biUnion (voronoiCluster G thr A)

/-- Membership characterization for `extendedVoronoiCell`. -/
public theorem mem_extendedVoronoiCell_iff (G : WeightedSimpleGraph V) (thr : ℝ) (A : Finset V)
    (a v : V) :
    v ∈ extendedVoronoiCell G thr A a ↔
      v ∈ twoHopNeighborhood (G.layer thr) a ∨
        ∃ b ∈ twoHopNeighborhood (G.layer thr) a, v ∈ voronoiCluster G thr A b := by
  classical
  simp [extendedVoronoiCell]

/-- Extended Voronoi cell `D_a = B̄(a, r) ∪ ⋃_{b ∈ B̄(a, r)} C(b)` used by `NT-RS` (§A.1). -/
public noncomputable def ntExtendedVoronoiCell (G : WeightedSimpleGraph V) (A : Finset V)
    (r : ℝ) (a : V) : Finset V := by
  classical
  exact weightedClosedBall G 1 a r ∪
    (weightedClosedBall G 1 a r).biUnion (voronoiCluster G 1 A)

/-- Membership characterization for `ntExtendedVoronoiCell`. -/
public theorem mem_ntExtendedVoronoiCell_iff (G : WeightedSimpleGraph V) (A : Finset V)
    (r : ℝ) (a v : V) :
    v ∈ ntExtendedVoronoiCell G A r a ↔
      v ∈ weightedClosedBall G 1 a r ∨
        ∃ b ∈ weightedClosedBall G 1 a r, v ∈ voronoiCluster G 1 A b := by
  classical
  simp [ntExtendedVoronoiCell]

end Voronoi

/-! ### Composite query signatures, adaptive randomized query programs, and Las Vegas retry -/

/-- Composite query signature `(q_w, q_d, q_c)` with a weight threshold `W_thr` (§1.1). -/
public inductive CompositeQuery (V : Type) : Type → Type
  /-- Edge-weight query `q_w(u, v, W_thr)` returning `w(u, v)` in `G[w ≥ W_thr]` and `0` else. -/
  | edgeWeight (u v : V) (thr : ℝ) : CompositeQuery V ℝ
  /-- Distance query `q_d(u, v, W_thr)` returning shortest path length in `G[w ≥ W_thr]` or `⊤`. -/
  | dist (u v : V) (thr : ℝ) : CompositeQuery V (WithTop ℝ)
  /-- Component query `q_c(u, S, W_thr)` testing if `u` reaches some vertex in `S`. -/
  | comp (u : V) (S : Finset V) (thr : ℝ) : CompositeQuery V Bool

/-- No-threshold query signature `(q_w(·,·,1), q_d(·,·,1))` used in Appendix A (§A). -/
public inductive NoThresholdQuery (V : Type) : Type → Type
  /-- Edge-weight query `q_w(u, v, 1)` on the original graph `G`. -/
  | edgeWeight (u v : V) : NoThresholdQuery V ℝ
  /-- Distance query `q_d(u, v, 1)` on the original graph `G`. -/
  | dist (u v : V) : NoThresholdQuery V (WithTop ℝ)

/-- Canonical composite oracle answering `CompositeQuery V` for a weighted graph `G`. -/
public noncomputable def WeightedSimpleGraph.compositeOracle {V : Type}
    (G : WeightedSimpleGraph V) : {ι : Type} → CompositeQuery V ι → ι
  | _, .edgeWeight u v thr => by
      classical
      exact if (G.layer thr).Adj u v then G.weight s(u, v) else 0
  | _, .dist u v thr => G.layerDist thr u v
  | _, .comp u S thr => by
      classical
      exact decide (∃ v ∈ S, (G.layer thr).Reachable u v)

/-- Canonical no-threshold oracle answering `NoThresholdQuery V` for a weighted graph `G`. -/
public noncomputable def WeightedSimpleGraph.noThresholdOracle {V : Type}
    (G : WeightedSimpleGraph V) : {ι : Type} → NoThresholdQuery V ι → ι
  | _, .edgeWeight u v => G.compositeOracle (.edgeWeight u v 1)
  | _, .dist u v => G.compositeOracle (.dist u v 1)

/-- Semantic characterization of `compositeOracle` on edge-weight queries when adjacent. -/
public theorem WeightedSimpleGraph.compositeOracle_edgeWeight_of_adj {V : Type}
    (G : WeightedSimpleGraph V) {u v : V} {thr : ℝ} (h : (G.layer thr).Adj u v) :
    G.compositeOracle (.edgeWeight u v thr) = G.weight s(u, v) := by
  classical
  simp [compositeOracle, h]

/-- Semantic characterization of `compositeOracle` on edge-weight queries when non-adjacent. -/
public theorem WeightedSimpleGraph.compositeOracle_edgeWeight_of_not_adj {V : Type}
    (G : WeightedSimpleGraph V) {u v : V} {thr : ℝ} (h : ¬ (G.layer thr).Adj u v) :
    G.compositeOracle (.edgeWeight u v thr) = 0 := by
  classical
  simp [compositeOracle, h]

/-- `q_w(u, v, thr) ≠ 0` characterizes adjacency in `G[w ≥ thr]`. -/
public theorem WeightedSimpleGraph.compositeOracle_edgeWeight_ne_zero_iff {V : Type}
    (G : WeightedSimpleGraph V) (u v : V) (thr : ℝ) :
    G.compositeOracle (.edgeWeight u v thr) ≠ 0 ↔ (G.layer thr).Adj u v := by
  by_cases h : (G.layer thr).Adj u v
  · rw [G.compositeOracle_edgeWeight_of_adj h]
    exact ⟨fun _ => h, fun _ => (G.layer_weight_pos h).ne'⟩
  · rw [G.compositeOracle_edgeWeight_of_not_adj h]
    simp [h]

/-- `compositeOracle` on distance queries returns `G.layerDist thr u v`. -/
public theorem WeightedSimpleGraph.compositeOracle_dist {V : Type}
    (G : WeightedSimpleGraph V) (u v : V) (thr : ℝ) :
    G.compositeOracle (.dist u v thr) = G.layerDist thr u v := by
  simp [compositeOracle]

/-- `compositeOracle` on component queries returns `true` iff `u` reaches some `v ∈ S`. -/
public theorem WeightedSimpleGraph.compositeOracle_comp_eq_true_iff {V : Type}
    (G : WeightedSimpleGraph V) (u : V) (S : Finset V) (thr : ℝ) :
    G.compositeOracle (.comp u S thr) = true ↔ ∃ v ∈ S, (G.layer thr).Reachable u v := by
  classical
  simp [compositeOracle]

/-- `noThresholdOracle` on edge-weight queries equals `compositeOracle` at threshold `1`. -/
public theorem WeightedSimpleGraph.noThresholdOracle_edgeWeight {V : Type}
    (G : WeightedSimpleGraph V) (u v : V) :
    G.noThresholdOracle (.edgeWeight u v) = G.compositeOracle (.edgeWeight u v 1) := by
  simp [noThresholdOracle]

/-- `noThresholdOracle` on distance queries equals `G.layerDist 1 u v`. -/
public theorem WeightedSimpleGraph.noThresholdOracle_dist {V : Type}
    (G : WeightedSimpleGraph V) (u v : V) :
    G.noThresholdOracle (.dist u v) = G.layerDist 1 u v := by
  simp [noThresholdOracle, compositeOracle]

/-- Adaptive randomized query algorithms over query signature `Q`, alternating deterministic oracle
queries with finite random draws from `PMF` distributions. -/
public inductive RandFreeM (Q : Type → Type) : Type → Type 1
  /-- Return a value without making further queries. -/
  | pure {α : Type} (a : α) : RandFreeM Q α
  /-- Issue an oracle query `q` and branch on its answer. -/
  | query {ι α : Type} (q : Q ι) (k : ι → RandFreeM Q α) : RandFreeM Q α
  /-- Draw from a finite probability distribution `μ` and continue adaptively. -/
  | sample {β α : Type} [Fintype β] (μ : PMF β) (k : β → RandFreeM Q α) : RandFreeM Q α

namespace RandFreeM

variable {Q : Type → Type}

private theorem sum_pmf_toReal_eq_one {β : Type*} [Fintype β] (μ : PMF β) :
    ∑ b : β, (μ b).toReal = 1 := by
  have h1 : ∑ b : β, μ b = 1 := (hasSum_fintype μ).unique μ.2
  rw [← ENNReal.toReal_sum (fun b _ => μ.apply_ne_top b), h1, ENNReal.toReal_one]

/-- Sequential composition of adaptive randomized query algorithms. -/
public def bind {α β : Type} : RandFreeM Q α → (α → RandFreeM Q β) → RandFreeM Q β
  | .pure a, f => f a
  | .query q k, f => .query q (fun r => bind (k r) f)
  | @sample _ γ _ inst μ k, f => @sample _ γ _ inst μ (fun b => bind (k b) f)

/-- Map a function over the return value of a randomized query algorithm. -/
public def map {α β : Type} (f : α → β) (p : RandFreeM Q α) : RandFreeM Q β :=
  bind p (fun a => .pure (f a))

/-- Lift a single query into `RandFreeM`. -/
public def ask {ι : Type} (q : Q ι) : RandFreeM Q ι :=
  .query q .pure

/-- Lift a deterministic `Cslib.FreeM Q α` query algorithm into `RandFreeM Q α`. -/
public def ofFreeM {α : Type} : Cslib.FreeM Q α → RandFreeM Q α
  | .pure a => .pure a
  | .liftBind q k => .query q (fun r => ofFreeM (k r))

/-- Execute a randomized query algorithm against an oracle, returning the joint distribution over
`(output, query_count)`. -/
public noncomputable def eval {α : Type} (oracle : {ι : Type} → Q ι → ι) :
    RandFreeM Q α → PMF (α × ℕ)
  | .pure a => PMF.pure (a, 0)
  | .query q k => PMF.map (fun p => (p.1, p.2 + 1)) (eval oracle (k (oracle q)))
  | @sample _ _ _ _ μ k => μ.bind (fun b => eval oracle (k b))

/-- Exact real-valued expected number of oracle queries issued by a `RandFreeM` program. -/
public noncomputable def expectedQueries {α : Type} (oracle : {ι : Type} → Q ι → ι) :
    RandFreeM Q α → ℝ
  | .pure _ => 0
  | .query q k => 1 + expectedQueries oracle (k (oracle q))
  | @sample _ _ _ _ μ k =>
      Finset.univ.sum (fun b => (μ b).toReal * expectedQueries oracle (k b))

/-- Constructor equation lemma for `RandFreeM.eval` on `pure`. -/
@[simp]
public theorem eval_pure {α : Type} (oracle : {ι : Type} → Q ι → ι) (a : α) :
    (RandFreeM.pure a : RandFreeM Q α).eval oracle = PMF.pure (a, 0) := by
  simp [eval]

/-- Constructor equation lemma for `RandFreeM.eval` on `query`. -/
@[simp]
public theorem eval_query {ι α : Type} (oracle : {ι : Type} → Q ι → ι)
    (q : Q ι) (k : ι → RandFreeM Q α) :
    (RandFreeM.query q k).eval oracle =
      PMF.map (fun p => (p.1, p.2 + 1)) ((k (oracle q)).eval oracle) := by
  simp [eval]

/-- Constructor equation lemma for `RandFreeM.eval` on `sample`. -/
@[simp]
public theorem eval_sample {β α : Type} [Fintype β] (oracle : {ι : Type} → Q ι → ι)
    (μ : PMF β) (k : β → RandFreeM Q α) :
    (RandFreeM.sample μ k).eval oracle = μ.bind (fun b => (k b).eval oracle) := by
  simp [eval]

/-- Constructor equation lemma for `RandFreeM.expectedQueries` on `pure`. -/
@[simp]
public theorem expectedQueries_pure {α : Type} (oracle : {ι : Type} → Q ι → ι) (a : α) :
    (RandFreeM.pure a : RandFreeM Q α).expectedQueries oracle = 0 := by
  simp [expectedQueries]

/-- Constructor equation lemma for `RandFreeM.expectedQueries` on `query`. -/
@[simp]
public theorem expectedQueries_query {ι α : Type} (oracle : {ι : Type} → Q ι → ι)
    (q : Q ι) (k : ι → RandFreeM Q α) :
    (RandFreeM.query q k).expectedQueries oracle =
      1 + (k (oracle q)).expectedQueries oracle := by
  simp [expectedQueries]

/-- Constructor equation lemma for `RandFreeM.expectedQueries` on `sample`. -/
@[simp]
public theorem expectedQueries_sample {β α : Type} [Fintype β] (oracle : {ι : Type} → Q ι → ι)
    (μ : PMF β) (k : β → RandFreeM Q α) :
    (RandFreeM.sample μ k).expectedQueries oracle =
      ∑ b : β, (μ b).toReal * (k b).expectedQueries oracle := by
  simp [expectedQueries]

/-- Evaluating `bind` composes the output distributions and adds query counts. -/
public theorem eval_bind {α β : Type} (oracle : {ι : Type} → Q ι → ι)
    (p : RandFreeM Q α) (f : α → RandFreeM Q β) :
    (p.bind f).eval oracle =
      (p.eval oracle).bind
        (fun x => PMF.map (fun y => (y.1, x.2 + y.2)) ((f x.1).eval oracle)) := by
  induction p with
  | pure a =>
    simp only [bind, eval, PMF.pure_bind, zero_add]
    exact (PMF.map_id _).symm
  | query q k ih =>
    simp only [bind, eval, ih, PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    simp only [PMF.map_comp]
    refine congrArg (fun g => PMF.map g _) (funext fun y => ?_)
    dsimp only [Function.comp_apply]
    exact Prod.ext rfl (by omega)
  | @sample γ _ inst μ k ih =>
    simp only [bind, eval, PMF.bind_bind]
    exact congrArg (PMF.bind μ) (funext fun b => ih b f)

/-- Evaluating `map` maps the output component and preserves the query count. -/
public theorem eval_map {α β : Type} (oracle : {ι : Type} → Q ι → ι)
    (f : α → β) (p : RandFreeM Q α) :
    (p.map f).eval oracle = PMF.map (fun x => (f x.1, x.2)) (p.eval oracle) := by
  unfold map
  rw [eval_bind]
  simp only [eval_pure, PMF.map, PMF.pure_bind, Function.comp_apply, add_zero]
  rfl

/-- Evaluating `ofFreeM` produces the exact deterministic result and `countQueries`. -/
public theorem eval_ofFreeM {α : Type} (oracle : {ι : Type} → Q ι → ι) :
    ∀ (p : Cslib.FreeM Q α),
      (ofFreeM p).eval oracle = PMF.pure (p.eval oracle, p.countQueries oracle)
  | .pure a => by
    change PMF.pure (a, 0) = PMF.pure _
    rw [show (Cslib.FreeM.pure a : Cslib.FreeM Q α) = Pure.pure a from rfl,
      Cslib.FreeM.eval_pure, Cslib.FreeM.countQueries_pure]
  | .liftBind q k => by
    have ih := eval_ofFreeM oracle (k (oracle q))
    change PMF.map (fun p => (p.1, p.2 + 1)) ((ofFreeM (k (oracle q))).eval oracle) = _
    rw [ih]
    have hmap : PMF.map (fun p : α × ℕ => (p.1, p.2 + 1))
        (PMF.pure ((k (oracle q)).eval oracle, (k (oracle q)).countQueries oracle)) =
        PMF.pure ((k (oracle q)).eval oracle, (k (oracle q)).countQueries oracle + 1) := by
      simp [PMF.map]
    rw [hmap]
    have heq : (Cslib.FreeM.liftBind q k : Cslib.FreeM Q α) = Cslib.FreeM.lift q >>= k := rfl
    rw [heq, Cslib.FreeM.eval_liftBind, Cslib.FreeM.countQueries_liftBind, Nat.add_comm]

/-- Expected queries of `ofFreeM p` equals `p.countQueries oracle`. -/
public theorem expectedQueries_ofFreeM {α : Type} (oracle : {ι : Type} → Q ι → ι) :
    ∀ (p : Cslib.FreeM Q α),
      (ofFreeM p).expectedQueries oracle = (p.countQueries oracle : ℝ)
  | .pure a => by
    change (0 : ℝ) = _
    rw [show (Cslib.FreeM.pure a : Cslib.FreeM Q α) = Pure.pure a from rfl,
      Cslib.FreeM.countQueries_pure, Nat.cast_zero]
  | .liftBind q k => by
    have ih := expectedQueries_ofFreeM oracle (k (oracle q))
    change 1 + (ofFreeM (k (oracle q))).expectedQueries oracle = _
    rw [ih]
    have heq : (Cslib.FreeM.liftBind q k : Cslib.FreeM Q α) = Cslib.FreeM.lift q >>= k := rfl
    rw [heq, Cslib.FreeM.countQueries_liftBind, Nat.cast_add, Nat.cast_one]

/-- Expected queries are always nonnegative. -/
public theorem expectedQueries_nonneg {α : Type} (oracle : {ι : Type} → Q ι → ι)
    (p : RandFreeM Q α) : 0 ≤ p.expectedQueries oracle := by
  induction p with
  | pure _ =>
    simp only [expectedQueries, le_refl]
  | query q k ih =>
    simp only [expectedQueries]
    linarith [ih (oracle q)]
  | @sample γ _ inst μ k ih =>
    simp only [expectedQueries]
    exact Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (ih b)

/-- Linearity of `expectedQueries` under `bind` when every continuation has bounded expectation. -/
public theorem expectedQueries_bind_le {α β : Type} (oracle : {ι : Type} → Q ι → ι)
    (p : RandFreeM Q α) (f : α → RandFreeM Q β) {B : ℝ}
    (hf : ∀ a, (f a).expectedQueries oracle ≤ B) :
    (p.bind f).expectedQueries oracle ≤ p.expectedQueries oracle + B := by
  induction p with
  | pure a =>
    simpa [bind, expectedQueries] using hf a
  | query q k ih =>
    simp only [bind, expectedQueries]
    linarith [ih (oracle q) f hf]
  | @sample γ _ inst μ k ih =>
    simp only [bind, expectedQueries]
    have hsum1 : ∑ b : γ, (μ b).toReal = 1 := sum_pmf_toReal_eq_one μ
    calc ∑ b : γ, (μ b).toReal * ((k b).bind f).expectedQueries oracle
        ≤ ∑ b : γ, (μ b).toReal * ((k b).expectedQueries oracle + B) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih b f hf) ENNReal.toReal_nonneg
      _ = (∑ b : γ, (μ b).toReal * (k b).expectedQueries oracle) +
            (∑ b : γ, (μ b).toReal) * B := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ = (∑ b : γ, (μ b).toReal * (k b).expectedQueries oracle) + B := by rw [hsum1, one_mul]

/-- Truncate a randomized query algorithm at hard query budget `budget`, returning `none` if the
execution attempts to exceed `budget` queries (Algorithm 6, `main.tex:657-660`). -/
public def truncate {α : Type} : ℕ → RandFreeM Q α → RandFreeM Q (Option α)
  | _, .pure a => .pure (some a)
  | 0, .query _ _ => .pure none
  | b + 1, .query q k => .query q (fun r => truncate b (k r))
  | b, @sample _ γ _ inst μ k => @sample _ γ _ inst μ (fun x => truncate b (k x))

/-- Every outcome in the support of `truncate budget p` uses at most `budget` queries. -/
public theorem truncate_queries_le {α : Type} (oracle : {ι : Type} → Q ι → ι)
    (budget : ℕ) (p : RandFreeM Q α) {res : Option α} {q : ℕ}
    (hmem : (res, q) ∈ ((p.truncate budget).eval oracle).support) : q ≤ budget := by
  induction p generalizing budget q with
  | pure a =>
    simp only [truncate, eval, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    omega
  | query qu k ih =>
    cases budget with
    | zero =>
      simp only [truncate, eval, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      omega
    | succ b =>
      simp only [truncate, eval, PMF.support_map, Set.mem_image, Prod.exists] at hmem
      obtain ⟨r', q', hmem', heq⟩ := hmem
      have hq' : q' ≤ b := ih (oracle qu) b hmem'
      cases heq
      omega
  | @sample γ _ inst μ k ih =>
    simp only [truncate, eval, PMF.support_bind, Set.mem_iUnion] at hmem
    obtain ⟨x, _, hmem'⟩ := hmem
    exact ih x budget hmem'

/-- Expected queries of `truncate budget p` are at most `budget`. -/
public theorem truncate_expectedQueries_le {α : Type} (oracle : {ι : Type} → Q ι → ι)
    (budget : ℕ) (p : RandFreeM Q α) :
    (p.truncate budget).expectedQueries oracle ≤ (budget : ℝ) := by
  induction p generalizing budget with
  | pure a =>
    simp [truncate]
  | query qu k ih =>
    cases budget with
    | zero => simp [truncate]
    | succ b =>
      simp only [truncate, expectedQueries, Nat.cast_add, Nat.cast_one]
      linarith [ih (oracle qu) b]
  | @sample γ _ inst μ k ih =>
    simp only [truncate, expectedQueries]
    have hsum1 : ∑ x : γ, (μ x).toReal = 1 := sum_pmf_toReal_eq_one μ
    calc ∑ x : γ, (μ x).toReal * ((k x).truncate budget).expectedQueries oracle
        ≤ ∑ x : γ, (μ x).toReal * (budget : ℝ) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih x budget) ENNReal.toReal_nonneg
      _ = (∑ x : γ, (μ x).toReal) * (budget : ℝ) := by rw [Finset.sum_mul]
      _ = (budget : ℝ) := by rw [hsum1, one_mul]

/-- Any `some a` outcome of `truncate budget p` is a genuine outcome of `p` with the same query
count `q ≤ budget`. -/
public theorem truncate_some_mem_support {α : Type} (oracle : {ι : Type} → Q ι → ι)
    (budget : ℕ) (p : RandFreeM Q α) {a : α} {q : ℕ}
    (hmem : (some a, q) ∈ ((p.truncate budget).eval oracle).support) :
    (a, q) ∈ (p.eval oracle).support ∧ q ≤ budget := by
  refine ⟨?_, truncate_queries_le oracle budget p hmem⟩
  induction p generalizing budget q with
  | pure a' =>
    simp only [truncate, eval, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq,
      Option.some.injEq] at hmem ⊢
    exact hmem
  | query qu k ih =>
    cases budget with
    | zero =>
      simp [truncate] at hmem
    | succ b =>
      simp only [truncate, eval, PMF.support_map, Set.mem_image, Prod.exists] at hmem ⊢
      obtain ⟨r', q', hmem', heq⟩ := hmem
      cases heq
      exact ⟨a, q', ih (oracle qu) b hmem', rfl⟩
  | @sample γ _ inst μ k ih =>
    simp only [truncate, eval, PMF.support_bind, Set.mem_iUnion] at hmem ⊢
    obtain ⟨x, hx, hmem'⟩ := hmem
    exact ⟨x, hx, ih x budget hmem'⟩

/-- Truncating `p` at `budget` preserves exact probability mass on every outcome `(a, q)` with
`q ≤ budget`. -/
public theorem truncate_eval_some_eq {α : Type} (oracle : {ι : Type} → Q ι → ι)
    (budget : ℕ) (p : RandFreeM Q α) (a : α) {q : ℕ} (hq : q ≤ budget) :
    (p.truncate budget).eval oracle (some a, q) = p.eval oracle (a, q) := by
  induction p generalizing budget q with
  | pure a' =>
    simp only [truncate, eval, PMF.pure_apply]
    by_cases h : a = a' ∧ q = 0
    · simp [h]
    · have h1 : ¬ ((some a, q) = (some a', 0)) := by simpa [Prod.mk.injEq] using h
      have h2 : ¬ ((a, q) = (a', 0)) := by simpa [Prod.mk.injEq] using h
      simp [h1, h2]
  | query qu k ih =>
    cases budget with
    | zero =>
      have hq0 : q = 0 := Nat.eq_zero_of_le_zero hq
      subst hq0
      simp only [truncate, eval, PMF.pure_apply, Prod.mk.injEq, reduceCtorEq, false_and,
        ↓reduceIte, PMF.map_apply]
      symm
      rw [tsum_eq_zero_iff]
      intro x
      split_ifs with h
      · exact absurd (congrArg Prod.snd h).symm (Nat.succ_ne_zero _)
      · rfl
    | succ b =>
      simp only [truncate, eval, PMF.map_apply]
      cases q with
      | zero =>
        trans 0
        · rw [tsum_eq_zero_iff]
          intro x
          split_ifs with h
          · exact absurd (congrArg Prod.snd h).symm (Nat.succ_ne_zero _)
          · rfl
        · symm
          rw [tsum_eq_zero_iff]
          intro x
          split_ifs with h
          · exact absurd (congrArg Prod.snd h).symm (Nat.succ_ne_zero _)
          · rfl
      | succ q' =>
        have hq' : q' ≤ b := Nat.succ_le_succ_iff.mp hq
        rw [tsum_eq_single (some a, q') (fun x hx => by
          rw [ite_eq_right]; intro h; exact hx (Prod.ext (congrArg Prod.fst h).symm
            (Nat.succ.inj (congrArg Prod.snd h).symm)))]
        rw [tsum_eq_single (a, q') (fun x hx => by
          rw [ite_eq_right]; intro h; exact hx (Prod.ext (congrArg Prod.fst h).symm
            (Nat.succ.inj (congrArg Prod.snd h).symm)))]
        simp only [↓reduceIte]
        exact ih (oracle qu) b a hq'
  | @sample γ _ inst μ k ih =>
    simp only [truncate, eval, PMF.bind_apply]
    congr 1
    ext x
    rw [ih x budget a hq]

/-- Probability of `truncate budget p` returning `some _` is at least the probability that `p`
terminates within `budget` queries. -/
public theorem prob_truncate_isSome_ge {α : Type} (oracle : {ι : Type} → Q ι → ι)
    (budget : ℕ) (p : RandFreeM Q α) :
    (p.eval oracle).toOuterMeasure {x | x.2 ≤ budget} ≤
      ((p.truncate budget).eval oracle).toOuterMeasure {x | x.1.isSome} := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  let f : α × ℕ → Option α × ℕ := fun x => (some x.1, x.2)
  have hinj : Function.Injective f := by
    intro x y h
    simp only [f, Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 h.2
  calc ∑' x, ({x : α × ℕ | x.2 ≤ budget}).indicator (p.eval oracle) x
      = ∑' x, ({y : Option α × ℕ | y.1.isSome ∧ y.2 ≤ budget}).indicator
          ((p.truncate budget).eval oracle) (f x) := by
        congr 1
        ext ⟨a, q⟩
        by_cases hq : q ≤ budget
        · simp [f, Set.indicator, hq, truncate_eval_some_eq oracle budget p a hq]
        · simp [f, Set.indicator, hq]
    _ ≤ ∑' y, ({y : Option α × ℕ | y.1.isSome ∧ y.2 ≤ budget}).indicator
          ((p.truncate budget).eval oracle) y :=
        tsum_comp_le_tsum_of_injective hinj _
    _ ≤ ∑' y, ({y : Option α × ℕ | y.1.isSome}).indicator
          ((p.truncate budget).eval oracle) y := by
        refine tsum_le_tsum fun y => ?_
        by_cases hy : y.1.isSome ∧ y.2 ≤ budget
        · simp [Set.indicator, hy.1, hy.2]
        · simp [Set.indicator, hy]

/-- Lift a `NoThresholdQuery V` program into `CompositeQuery V` by fixing `W_thr = 1`. -/
public def liftNoThreshold {V α : Type} :
    RandFreeM (NoThresholdQuery V) α → RandFreeM (CompositeQuery V) α
  | .pure a => .pure a
  | .query (.edgeWeight u v) k => .query (.edgeWeight u v 1) (fun r => liftNoThreshold (k r))
  | .query (.dist u v) k => .query (.dist u v 1) (fun r => liftNoThreshold (k r))
  | @sample _ γ _ inst μ k => @sample _ γ _ inst μ (fun x => liftNoThreshold (k x))

/-- Lifting a `NoThresholdQuery` program preserves its exact evaluation on `G`. -/
public theorem eval_liftNoThreshold {V α : Type} (G : WeightedSimpleGraph V)
    (p : RandFreeM (NoThresholdQuery V) α) :
    (liftNoThreshold p).eval G.compositeOracle = p.eval G.noThresholdOracle := by
  induction p with
  | pure a => rfl
  | query q k ih =>
    cases q with
    | edgeWeight u v =>
      simp only [liftNoThreshold, eval, WeightedSimpleGraph.noThresholdOracle]
      rw [ih]
    | dist u v =>
      simp only [liftNoThreshold, eval, WeightedSimpleGraph.noThresholdOracle]
      rw [ih]
  | @sample γ _ inst μ k ih =>
    simp only [liftNoThreshold, eval]
    exact congrArg (PMF.bind μ) (funext ih)

/-- Lifting a `NoThresholdQuery` program preserves its exact expected query complexity. -/
public theorem expectedQueries_liftNoThreshold {V α : Type} (G : WeightedSimpleGraph V)
    (p : RandFreeM (NoThresholdQuery V) α) :
    (liftNoThreshold p).expectedQueries G.compositeOracle =
      p.expectedQueries G.noThresholdOracle := by
  induction p with
  | pure a => rfl
  | query q k ih =>
    cases q with
    | edgeWeight u v =>
      simp only [liftNoThreshold, expectedQueries, WeightedSimpleGraph.noThresholdOracle]
      rw [ih]
    | dist u v =>
      simp only [liftNoThreshold, expectedQueries, WeightedSimpleGraph.noThresholdOracle]
      rw [ih]
  | @sample γ _ inst μ k ih =>
    simp only [liftNoThreshold, expectedQueries]
    congr 1
    ext x
    rw [ih]

end RandFreeM

/-! ### Las Vegas geometric retry distribution (Algorithm 6 / `NT-R`) -/

section Retry

variable {α : Type}

/-- Conditional distribution of the query count of a failed (`none`) trial. -/
private noncomputable def failQueryPMF (μ : PMF (Option α × ℕ))
    (hfail : ∃ q, (none, q) ∈ μ.support) : PMF ℕ :=
  (μ.filter {x | x.1 = none} (by
    obtain ⟨q, hq⟩ := hfail
    exact ⟨(none, q), rfl, hq⟩)).map Prod.snd

/-- Conditional distribution of `(output, queries)` of a successful (`some`) trial. -/
private noncomputable def succPMF (μ : PMF (Option α × ℕ))
    (hsucc : ∃ a q, (some a, q) ∈ μ.support) : PMF (α × ℕ) := by
  classical
  have hex : ∃ x ∈ {x : Option α × ℕ | x.1.isSome}, x ∈ μ.support := by
    obtain ⟨a, q, h⟩ := hsucc
    exact ⟨(some a, q), rfl, h⟩
  let a₀ : α := hsucc.choose
  exact (μ.filter {x | x.1.isSome} hex).map (fun x => (x.1.getD a₀, x.2))

/-- Sum of `t` independent draws from a query-count PMF `ν : PMF ℕ`. -/
private noncomputable def repeatAddPMF (ν : PMF ℕ) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | t + 1 => ν.bind (fun q₁ => (repeatAddPMF ν t).map (fun q₂ => q₁ + q₂))

/-- Geometric distribution `Geom(p)` on `ℕ` (number of failed trials before first success)
with success probability `p = 1 - q ∈ (0, 1]`. -/
private noncomputable def geomPMF (p : ℝ≥0∞) (hp0 : p ≠ 0) (hp1 : p ≤ 1) : PMF ℕ :=
  ⟨fun t => p * (1 - p) ^ t, by
    rw [CompleteLattice.summable.hasSum_iff, ENNReal.tsum_mul_left, ENNReal.tsum_geometric (1 - p),
      ENNReal.sub_sub_cancel ENNReal.one_ne_top hp1,
      ENNReal.mul_inv_cancel hp0 (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)]⟩

/-- Las Vegas retry distribution: repeatedly executes an independent trial `μ : PMF (Option α × ℕ)`
until a `some a` outcome occurs, accumulating total queries across all failed attempts plus the
final successful attempt (Algorithm 6, `main.tex:650-665`). -/
public noncomputable def retryDist (μ : PMF (Option α × ℕ))
    (hsucc : ∃ a q, (some a, q) ∈ μ.support) : PMF (α × ℕ) := by
  classical
  let p : ℝ≥0∞ := μ.toOuterMeasure {x | x.1.isSome}
  have hp0 : p ≠ 0 := by
    obtain ⟨a, q, h⟩ := hsucc
    intro hz
    have hle : μ (some a, q) ≤ μ.toOuterMeasure {x | x.1.isSome} := by
      rw [PMF.toOuterMeasure_apply]
      have := le_tsum (f := ({x : Option α × ℕ | x.1.isSome}).indicator μ) (some a, q)
      simpa [Set.indicator] using this
    change μ (some a, q) ≤ p at hle
    rw [hz, nonpos_iff_eq_zero] at hle
    exact h hle
  have hp1 : p ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_le_one μ _
  by_cases hfail : ∃ q, (none, q) ∈ μ.support
  · exact (geomPMF p hp0 hp1).bind fun t =>
      (repeatAddPMF (failQueryPMF μ hfail) t).bind fun qf =>
        (succPMF μ hsucc).map fun y => (y.1, qf + y.2)
  · exact succPMF μ hsucc

/-- Every output `a` in the support of `retryDist μ hsucc` comes from a genuine `some a` outcome
in the support of `μ`. -/
public theorem retryDist_support_output (μ : PMF (Option α × ℕ))
    (hsucc : ∃ a q, (some a, q) ∈ μ.support) {a : α} {q : ℕ}
    (hmem : (a, q) ∈ (retryDist μ hsucc).support) :
    ∃ q', (some a, q') ∈ μ.support := by
  classical
  have hsucc_supp : ∀ {a' q'}, (a', q') ∈ (succPMF μ hsucc).support →
      (some a', q') ∈ μ.support := by
    intro a' q' h
    unfold succPMF at h
    simp only [PMF.support_map, Set.mem_image, Prod.exists] at h
    obtain ⟨o, q₀, ho, heq⟩ := h
    rw [PMF.mem_support_filter_iff] at ho
    cases o with
    | none => simp at ho
    | some a₀ =>
      simp only [Option.getD_some, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ho.2
  unfold retryDist at hmem
  dsimp only at hmem
  split_ifs at hmem with hfail
  · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image, Prod.exists]
      at hmem
    obtain ⟨t, _, qf, _, a', q', h', heq⟩ := hmem
    cases heq
    exact ⟨q', hsucc_supp h'⟩
  · exact ⟨q, hsucc_supp hmem⟩

/-- Extended-real expected query count of a `PMF (α × ℕ)`. -/
public noncomputable def pmfExpectedQueries {α : Type} (ν : PMF (α × ℕ)) : ℝ≥0∞ :=
  ∑' x, ν x * (x.2 : ℝ≥0∞)

/-- Expected query count of a deterministic point mass `PMF.pure (a, q)`. -/
public theorem pmfExpectedQueries_pure {α : Type} (a : α) (q : ℕ) :
    pmfExpectedQueries (PMF.pure (a, q)) = (q : ℝ≥0∞) := by
  unfold pmfExpectedQueries
  rw [tsum_eq_single (a, q) (fun x hx => by simp [PMF.pure_apply, hx])]
  simp

/-- Expected query count under shifting the query count by a constant `k`. -/
public theorem pmfExpectedQueries_map_add {α β : Type} (μ : PMF (α × ℕ)) (f : α → β) (k : ℕ) :
    pmfExpectedQueries (μ.map (fun x => (f x.1, k + x.2))) =
      (k : ℝ≥0∞) + pmfExpectedQueries μ := by
  unfold pmfExpectedQueries
  rw [Cslib.Probability.PMF.tsum_map_mul]
  simp_rw [Nat.cast_add, mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Additivity of `pmfExpectedQueries` over independent sequential composition. -/
public theorem pmfExpectedQueries_bind_map_add {α β γ : Type} (μ : PMF (α × ℕ))
    (ν : PMF (β × ℕ)) (combine : α → β → γ) :
    pmfExpectedQueries (μ.bind fun x => ν.map fun y => (combine x.1 y.1, x.2 + y.2)) =
      pmfExpectedQueries μ + pmfExpectedQueries ν := by
  unfold pmfExpectedQueries
  rw [Cslib.Probability.PMF.tsum_bind_mul]
  have hinner : ∀ x : α × ℕ,
      ∑' z, (ν.map fun y => (combine x.1 y.1, x.2 + y.2)) z * (z.2 : ℝ≥0∞) =
        (x.2 : ℝ≥0∞) + ∑' y, ν y * (y.2 : ℝ≥0∞) := by
    intro x
    rw [Cslib.Probability.PMF.tsum_map_mul]
    simp_rw [Nat.cast_add, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  simp_rw [hinner, mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Pointwise upper bound for `pmfExpectedQueries` over `PMF.bind`. -/
public theorem pmfExpectedQueries_bind_le {α β : Type} (μ : PMF α) (f : α → PMF (β × ℕ))
    {B : ℝ≥0∞} (hf : ∀ a ∈ μ.support, pmfExpectedQueries (f a) ≤ B) :
    pmfExpectedQueries (μ.bind f) ≤ B := by
  unfold pmfExpectedQueries at hf ⊢
  rw [Cslib.Probability.PMF.tsum_bind_mul]
  calc ∑' a, μ a * ∑' b, f a b * (b.2 : ℝ≥0∞)
      ≤ ∑' a, μ a * B := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ μ.support
        · exact mul_le_mul_right (hf a ha) _
        · rw [PMF.mem_support_iff, not_not] at ha
          simp [ha]
    _ = B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Extended-real expected query count of `RandFreeM.eval` matches `expectedQueries`. -/
public theorem pmfExpectedQueries_eval {Q : Type → Type} {α : Type}
    (oracle : {ι : Type} → Q ι → ι) (p : RandFreeM Q α) :
    pmfExpectedQueries (p.eval oracle) = ENNReal.ofReal (p.expectedQueries oracle) := by
  induction p with
  | pure a =>
    simp [pmfExpectedQueries, RandFreeM.eval, RandFreeM.expectedQueries]
  | query q k ih =>
    simp only [pmfExpectedQueries, RandFreeM.eval, RandFreeM.expectedQueries]
    rw [Cslib.Probability.PMF.tsum_map_mul]
    simp_rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [tsum_add, PMF.tsum_coe]
    have hnn := RandFreeM.expectedQueries_nonneg oracle (k (oracle q))
    rw [ENNReal.ofReal_add zero_le_one hnn, ENNReal.ofReal_one, add_comm]
    exact congrArg (1 + ·) (ih (oracle q))
  | @sample γ _ inst μ k ih =>
    simp only [pmfExpectedQueries, RandFreeM.eval, RandFreeM.expectedQueries]
    rw [Cslib.Probability.PMF.tsum_bind_mul]
    rw [tsum_eq_sum (s := Finset.univ) (fun b hb => absurd (Finset.mem_univ b) hb),
      ENNReal.ofReal_sum_of_nonneg (fun b _ =>
        mul_nonneg ENNReal.toReal_nonneg (RandFreeM.expectedQueries_nonneg oracle (k b)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hih : ∑' x, (RandFreeM.eval oracle (k b)) x * (x.2 : ℝ≥0∞) =
        ENNReal.ofReal ((k b).expectedQueries oracle) := ih b
    rw [hih, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top b)]

/-- Helper: expected value of `repeatAddPMF ν t` is `t` times the expected value of `ν`. -/
private theorem tsum_repeatAddPMF_mul (ν : PMF ℕ) (t : ℕ) :
    ∑' q, repeatAddPMF ν t q * (q : ℝ≥0∞) = (t : ℝ≥0∞) * ∑' q, ν q * (q : ℝ≥0∞) := by
  induction t with
  | zero =>
    simp [repeatAddPMF]
  | succ t ih =>
    simp only [repeatAddPMF, Cslib.Probability.PMF.tsum_bind_mul,
      Cslib.Probability.PMF.tsum_map_mul]
    simp_rw [Nat.cast_add, mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe,
      one_mul, ih, mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [Nat.cast_one, add_mul, one_mul, add_comm]

/-- Helper: geometric series identity `∑' t : ℕ, (t : ℝ≥0∞) * r ^ t = r * ((1 - r)⁻¹) ^ 2` for
`r < 1`. -/
private theorem tsum_nat_mul_pow_ennreal {r : ℝ≥0∞} (hr : r < 1) :
    ∑' t : ℕ, (t : ℝ≥0∞) * r ^ t = r * ((1 - r)⁻¹) ^ 2 := by
  have hr_ne_top : r ≠ ⊤ := ne_top_of_lt hr
  lift r to ℝ≥0 using hr_ne_top
  have hr1 : r < 1 := by exact_mod_cast hr
  have hreal : HasSum (fun t : ℕ => ((t : ℝ) * (r : ℝ) ^ t))
      ((r : ℝ) * ((1 - (r : ℝ))⁻¹) ^ 2) := by
    have hlt : ‖(r : ℝ)‖ < 1 := by
      rw [Real.norm_of_nonneg r.coe_nonneg]
      exact_mod_cast hr1
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hlt
    have hdiv : (r : ℝ) / (1 - (r : ℝ)) ^ 2 = (r : ℝ) * ((1 - (r : ℝ))⁻¹) ^ 2 := by
      rw [div_eq_mul_inv, inv_pow]
    rwa [hdiv] at h1
  have hnn : HasSum (fun t : ℕ => (t : ℝ≥0) * r ^ t) (r * ((1 - r)⁻¹) ^ 2) := by
    rw [← NNReal.hasSum_coe]
    have hsub : ((1 - r : ℝ≥0) : ℝ) = 1 - (r : ℝ) := NNReal.coe_sub hr1.le
    simpa [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, hsub] using hreal
  have henn := ENNReal.hasSum_coe.mpr hnn
  have hsub_enn : (1 : ℝ≥0∞) - (r : ℝ≥0∞) = ((1 - r : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_sub).symm
  rw [hsub_enn]
  have hne0 : (1 - r : ℝ≥0) ≠ 0 := tsub_pos_of_lt hr1 |>.ne'
  have hinv : (((1 - r : ℝ≥0) : ℝ≥0∞))⁻¹ = (((1 - r)⁻¹ : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.coe_inv hne0).symm
  rw [hinv, ← ENNReal.coe_pow, ← ENNReal.coe_mul]
  simpa [ENNReal.coe_mul, ENNReal.coe_pow] using henn.tsum_eq

/-- **Wald's identity for Las Vegas geometric retry**: if every attempt `μ` succeeds with
probability `p = μ {x | x.1.isSome} > 0` and uses at most `B` queries per attempt, then
`retryDist μ hsucc` has expected total query count at most `B / p`
(`main.tex:678`, `main.tex:1048`). -/
public theorem pmfExpectedQueries_retryDist_le (μ : PMF (Option α × ℕ))
    (hsucc : ∃ a q, (some a, q) ∈ μ.support) {B : ℝ≥0∞}
    (hB : ∀ x ∈ μ.support, (x.2 : ℝ≥0∞) ≤ B) :
    pmfExpectedQueries (retryDist μ hsucc) ≤ B / μ.toOuterMeasure {x | x.1.isSome} := by
  classical
  set p : ℝ≥0∞ := μ.toOuterMeasure {x | x.1.isSome}
  have hp0 : p ≠ 0 := by
    obtain ⟨a, q, h⟩ := hsucc
    intro hz
    have hle : μ (some a, q) ≤ μ.toOuterMeasure {x | x.1.isSome} := by
      rw [PMF.toOuterMeasure_apply]
      have := le_tsum (f := ({x : Option α × ℕ | x.1.isSome}).indicator μ) (some a, q)
      simpa [Set.indicator] using this
    change μ (some a, q) ≤ p at hle
    rw [hz, nonpos_iff_eq_zero] at hle
    exact h hle
  have hp1 : p ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_le_one μ _
  have hsucc_bound' : ∑' y, succPMF μ hsucc y * (y.2 : ℝ≥0∞) ≤ B := by
    calc ∑' y, succPMF μ hsucc y * (y.2 : ℝ≥0∞)
        ≤ ∑' y, succPMF μ hsucc y * B := by
          refine tsum_le_tsum fun y => ?_
          by_cases hy : y ∈ (succPMF μ hsucc).support
          · refine mul_le_mul_right ?_ _
            unfold succPMF at hy
            simp only [PMF.support_map, Set.mem_image, Prod.exists] at hy
            obtain ⟨o, q₀, ho, heq⟩ := hy
            rw [PMF.mem_support_filter_iff] at ho
            have hq : y.2 = q₀ := by cases heq; rfl
            rw [hq]
            exact hB (o, q₀) ho.2
          · rw [PMF.mem_support_iff, not_not] at hy
            simp [hy]
      _ = B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  unfold pmfExpectedQueries retryDist
  dsimp only
  split_ifs with hfail
  · have hfail_bound : ∑' q, failQueryPMF μ hfail q * (q : ℝ≥0∞) ≤ B := by
      calc ∑' q, failQueryPMF μ hfail q * (q : ℝ≥0∞)
          ≤ ∑' q, failQueryPMF μ hfail q * B := by
            refine tsum_le_tsum fun q => ?_
            by_cases hq : q ∈ (failQueryPMF μ hfail).support
            · refine mul_le_mul_right ?_ _
              unfold failQueryPMF at hq
              simp only [PMF.support_map, Set.mem_image, Prod.exists] at hq
              obtain ⟨o, q₀, ho, rfl⟩ := hq
              rw [PMF.mem_support_filter_iff] at ho
              exact hB (o, q₀) ho.2
            · rw [PMF.mem_support_iff, not_not] at hq
              simp [hq]
        _ = B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp only [Cslib.Probability.PMF.tsum_bind_mul, Cslib.Probability.PMF.tsum_map_mul]
    have hinner : ∀ t : ℕ,
        ∑' qf, repeatAddPMF (failQueryPMF μ hfail) t qf *
          ∑' y, succPMF μ hsucc y * ((qf + y.2 : ℕ) : ℝ≥0∞) ≤ ((t : ℝ≥0∞) + 1) * B := by
      intro t
      simp_rw [Nat.cast_add, mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe,
        one_mul]
      calc ∑' qf, repeatAddPMF (failQueryPMF μ hfail) t qf *
              ((qf : ℝ≥0∞) + ∑' y, succPMF μ hsucc y * (y.2 : ℝ≥0∞))
          = (∑' qf, repeatAddPMF (failQueryPMF μ hfail) t qf * (qf : ℝ≥0∞)) +
              (∑' y, succPMF μ hsucc y * (y.2 : ℝ≥0∞)) := by
            simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ = (t : ℝ≥0∞) * (∑' q, failQueryPMF μ hfail q * (q : ℝ≥0∞)) +
              (∑' y, succPMF μ hsucc y * (y.2 : ℝ≥0∞)) := by
            rw [tsum_repeatAddPMF_mul]
        _ ≤ (t : ℝ≥0∞) * B + B :=
            add_le_add (mul_le_mul_right hfail_bound _) hsucc_bound'
        _ = ((t : ℝ≥0∞) + 1) * B := by ring
    calc ∑' t, geomPMF p hp0 hp1 t *
            ∑' qf, repeatAddPMF (failQueryPMF μ hfail) t qf *
              ∑' y, succPMF μ hsucc y * ((qf + y.2 : ℕ) : ℝ≥0∞)
        ≤ ∑' t, geomPMF p hp0 hp1 t * (((t : ℝ≥0∞) + 1) * B) :=
          tsum_le_tsum fun t => mul_le_mul_right (hinner t) _
      _ = (∑' t, geomPMF p hp0 hp1 t * ((t : ℝ≥0∞) + 1)) * B := by
          simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
      _ = B / p := by
          have hgeom : ∑' t, geomPMF p hp0 hp1 t * ((t : ℝ≥0∞) + 1) = p⁻¹ := by
            have hlt : 1 - p < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp0
            have hsub : 1 - (1 - p) = p := ENNReal.sub_sub_cancel ENNReal.one_ne_top hp1
            have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
            simp_rw [mul_add, mul_one, tsum_add, PMF.tsum_coe]
            have h1 : ∑' t, geomPMF p hp0 hp1 t * (t : ℝ≥0∞) = (1 - p) * p⁻¹ := by
              change ∑' t : ℕ, (p * (1 - p) ^ t) * (t : ℝ≥0∞) = (1 - p) * p⁻¹
              have hrearr : ∀ t : ℕ, p * (1 - p) ^ t * (t : ℝ≥0∞) =
                  p * ((t : ℝ≥0∞) * (1 - p) ^ t) := fun t => by ring
              simp_rw [hrearr, ENNReal.tsum_mul_left, tsum_nat_mul_pow_ennreal hlt, hsub]
              rw [sq, ← mul_assoc, mul_comm p (1 - p), mul_assoc (1 - p) p,
                ← mul_assoc p p⁻¹, ENNReal.mul_inv_cancel hp0 hp_top, one_mul]
            rw [h1]
            have hsum_p : (1 - p) * p⁻¹ + 1 = (1 - p + p) * p⁻¹ := by
              rw [add_mul, ENNReal.mul_inv_cancel hp0 hp_top]
            rw [hsum_p, tsub_add_cancel_of_le hp1, one_mul]
          rw [hgeom, div_eq_mul_inv, mul_comm]
  · calc ∑' y, succPMF μ hsucc y * (y.2 : ℝ≥0∞)
        ≤ B := hsucc_bound'
      _ = B / 1 := (div_one B).symm
      _ ≤ B / p := ENNReal.div_le_div_left hp1 B

end Retry

end Papers.arxiv_2511_14882
