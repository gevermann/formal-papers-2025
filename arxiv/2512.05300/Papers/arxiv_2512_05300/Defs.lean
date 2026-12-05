module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonggang Jiang, Yaowei Long, Thatchaphol
   Saranurak, Benyu Wang, "Approximating Directed Minimum Cut and Arborescence Packing via
   Directed Expander Hierarchies", arXiv:2512.05300, https://arxiv.org/abs/2512.05300. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Relation

import CslibFrontier.Algorithms.Lean.DFS.SCC
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Directed Expander Hierarchies, Min-Cuts, and Arborescence Packing

Core definitions and basic API lemmas for the formalization of
"Approximating Directed Minimum Cut and Arborescence Packing via Directed Expander Hierarchies"
(`arXiv:2512.05300`, Section 2 and Definition 3.1).

## Main definitions

* `WeightedDigraph`: finite-capacity loopless directed graph `G = (V, E, c)` with edge capacities
  bounded by `maxCap` (`W`), together with `WeightedDigraph.unweighted`, `reverse`, and
  `deleteIncoming`.
* `outEdges`, `inEdges`, `outCutSize` (`δ`), `inCutSize` (`ρ`), `outDeg`, `inDeg`, `deg`, `vol`,
  `globalMinCut`, and `rootedMinCut`: directed cuts, degrees, volumes, and connectivities.
* `deleteEdges`, `SameSCC`, `sccOf`, `sccs`, and `IsTopologicalSCCOrder`: strongly connected
  components and condensation topological order, constructed via `Cslib.Algorithms.Lean.DFS.sccs`.
* `IsArborescencePacking`: `k`-arborescence packing with congestion `γ`, built on
  `Digraph.IsOutArborescence`.
* `SimplePath`, `Demand`, `Routing`, `CanRoute`, and `IsFlowExpanding`: demands, simple-path
  routings, and `[G \ B]`-component-constrained `φ`-flow-expansion (Section 2.2).
* `ExpanderHierarchy` and `ExpanderHierarchy.IsExpanding`: `L`-level `φ`-expanding hierarchy
  (Definition 3.1, `def:hier`).

## Main results

* `globalMinCut_eq_min_rootedMinCut_reverse` and `rootedMinCut_deleteIncoming_eq`: Section 2
  reduction from global to `s`-rooted min-cut and invariance under deleting incoming edges to `s`.
* `exists_topologicalSCCOrder`: existence of a topological condensation order on `[G]` via Kosaraju
  SCC decomposition.
* `sccOf_deleteEdges_subset_of_subset` and `sccOf_eq_singleton_of_no_inEdges`: laminarity of
  hierarchy SCCs and singleton-`{s}` property (Section 3).
* `rootedMinCut_mul_congestion_ge`: lower-bound certification of `s`-rooted connectivity by an
  arborescence packing with congestion `γ`.
-/

public section

namespace Papers.arxiv_2512_05300

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Weighted Directed Graphs -/

/-- A loopless directed graph `G = (V, E, c)` with positive integer capacities on edges, bounded
above by `maxCap` (`W`), and capacity `0` on non-edges (Section 2.3). -/
@[ext]
structure WeightedDigraph (V : Type*) where
  /-- Underlying directed graph. -/
  digraph : Digraph V
  /-- Edge capacity function (`0` on non-edges, positive on edges). -/
  cap : V → V → ℕ
  /-- Upper bound `W` on edge capacities. -/
  maxCap : ℕ
  /-- The graph has no self-loops. -/
  loopless : ∀ v, ¬ digraph.Adj v v
  /-- Positive capacity coincides with adjacency. -/
  cap_pos_iff : ∀ u v, 0 < cap u v ↔ digraph.Adj u v
  /-- Every edge capacity is bounded by `maxCap`. -/
  cap_le : ∀ u v, cap u v ≤ maxCap

namespace WeightedDigraph

variable {V : Type*}

/-- Decidable adjacency derived from positivity of the capacity function. -/
instance instDecidableAdj (G : WeightedDigraph V) : DecidableRel G.digraph.Adj :=
  fun u v ↦ decidable_of_iff (0 < G.cap u v) (G.cap_pos_iff u v)

/-- Non-edges have zero capacity. -/
theorem cap_eq_zero_of_not_adj (G : WeightedDigraph V) {u v : V} (h : ¬ G.digraph.Adj u v) :
    G.cap u v = 0 := by
  by_contra hne
  exact h ((G.cap_pos_iff u v).mp (Nat.pos_of_ne_zero hne))

/-- Self-loops have zero capacity. -/
@[simp]
theorem cap_self (G : WeightedDigraph V) (v : V) : G.cap v v = 0 :=
  G.cap_eq_zero_of_not_adj (G.loopless v)

/-- Capacity is zero iff the arc is absent. -/
theorem cap_eq_zero_iff (G : WeightedDigraph V) (u v : V) :
    G.cap u v = 0 ↔ ¬ G.digraph.Adj u v := by
  rw [← G.cap_pos_iff u v]
  omega

/-- Adjacent vertices are distinct. -/
theorem ne_of_adj (G : WeightedDigraph V) {u v : V} (h : G.digraph.Adj u v) : u ≠ v := by
  rintro rfl
  exact G.loopless u h

/-- View a loopless digraph as an unweighted `WeightedDigraph` with unit capacities (`W = 1`). -/
def unweighted (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v) :
    WeightedDigraph V where
  digraph := G
  cap u v := if G.Adj u v then 1 else 0
  maxCap := 1
  loopless := hloop
  cap_pos_iff u v := by by_cases h : G.Adj u v <;> simp [h]
  cap_le u v := by by_cases h : G.Adj u v <;> simp [h]

@[simp]
theorem unweighted_digraph (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v) :
    (unweighted G hloop).digraph = G := by
  unfold unweighted; rfl

@[simp]
theorem unweighted_cap (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v) (u v : V) :
    (unweighted G hloop).cap u v = if G.Adj u v then 1 else 0 := by
  unfold unweighted; rfl

@[simp]
theorem unweighted_maxCap (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v) :
    (unweighted G hloop).maxCap = 1 := by
  unfold unweighted; rfl

/-- The reversed weighted directed graph `G^R` obtained by inverting all edge orientations. -/
def reverse (G : WeightedDigraph V) : WeightedDigraph V where
  digraph := G.digraph.reverse
  cap u v := G.cap v u
  maxCap := G.maxCap
  loopless v := G.loopless v
  cap_pos_iff u v := G.cap_pos_iff v u
  cap_le u v := G.cap_le v u

@[simp]
theorem reverse_digraph (G : WeightedDigraph V) : G.reverse.digraph = G.digraph.reverse := by
  unfold reverse; rfl

@[simp]
theorem reverse_cap (G : WeightedDigraph V) (u v : V) : G.reverse.cap u v = G.cap v u := by
  unfold reverse; rfl

@[simp]
theorem reverse_maxCap (G : WeightedDigraph V) : G.reverse.maxCap = G.maxCap := by
  unfold reverse; rfl

/-- Reversing a weighted digraph twice returns the original digraph. -/
@[simp]
theorem reverse_reverse (G : WeightedDigraph V) : G.reverse.reverse = G := by
  ext <;> simp [reverse]

/-- Delete all incoming edges to a designated source vertex `s` (`E^-(s) = ∅`). -/
def deleteIncoming [DecidableEq V] (G : WeightedDigraph V) (s : V) : WeightedDigraph V where
  digraph := ⟨fun u v ↦ G.digraph.Adj u v ∧ v ≠ s⟩
  cap u v := if v = s then 0 else G.cap u v
  maxCap := G.maxCap
  loopless v h := G.loopless v h.1
  cap_pos_iff u v := by
    by_cases hvs : v = s
    · simp [hvs]
    · simp [hvs, G.cap_pos_iff u v]
  cap_le u v := by
    by_cases hvs : v = s
    · simp [hvs]
    · simp [hvs, G.cap_le u v]

@[simp]
theorem deleteIncoming_adj [DecidableEq V] (G : WeightedDigraph V) (s u v : V) :
    (G.deleteIncoming s).digraph.Adj u v ↔ G.digraph.Adj u v ∧ v ≠ s := by
  unfold deleteIncoming; rfl

@[simp]
theorem deleteIncoming_cap [DecidableEq V] (G : WeightedDigraph V) (s u v : V) :
    (G.deleteIncoming s).cap u v = if v = s then 0 else G.cap u v := by
  unfold deleteIncoming; rfl

/-- The source vertex has no incoming edges after `deleteIncoming`. -/
theorem deleteIncoming_no_inEdge [DecidableEq V] (G : WeightedDigraph V) (s u : V) :
    ¬ (G.deleteIncoming s).digraph.Adj u s := fun h ↦ h.2 rfl

/-! ### Edge Weights, Degrees, and Volumes -/

/-- Total capacity `c(X) = ∑_{e ∈ X} c(e)` of an edge subset `X`. -/
def edgeWeight (G : WeightedDigraph V) (X : Finset (V × V)) : ℕ :=
  ∑ e ∈ X, G.cap e.1 e.2

/-- Formula for `edgeWeight` as a finset sum of capacities. -/
theorem edgeWeight_eq_sum (G : WeightedDigraph V) (X : Finset (V × V)) :
    G.edgeWeight X = ∑ e ∈ X, G.cap e.1 e.2 := by
  unfold edgeWeight; rfl

@[simp]
theorem edgeWeight_empty (G : WeightedDigraph V) : G.edgeWeight ∅ = 0 := by
  simp [edgeWeight]

/-- Monotonicity of `edgeWeight` under finset inclusion. -/
@[gcongr]
theorem edgeWeight_mono (G : WeightedDigraph V) {X Y : Finset (V × V)} (h : X ⊆ Y) :
    G.edgeWeight X ≤ G.edgeWeight Y :=
  Finset.sum_le_sum_of_subset h

/-- Subadditivity of `edgeWeight` over unions. -/
theorem edgeWeight_union_le [DecidableEq V] (G : WeightedDigraph V) (X Y : Finset (V × V)) :
    G.edgeWeight (X ∪ Y) ≤ G.edgeWeight X + G.edgeWeight Y := by
  unfold edgeWeight
  have h := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := fun e : V × V ↦ G.cap e.1 e.2)
  omega

/-- Additivity of `edgeWeight` on disjoint edge sets. -/
theorem edgeWeight_union_of_disjoint [DecidableEq V] (G : WeightedDigraph V) {X Y : Finset (V × V)}
    (h : Disjoint X Y) : G.edgeWeight (X ∪ Y) = G.edgeWeight X + G.edgeWeight Y :=
  Finset.sum_union h

/-- Edge weight upper bound `c(X) ≤ |X| · W`. -/
theorem edgeWeight_le_card_mul_maxCap (G : WeightedDigraph V) (X : Finset (V × V)) :
    G.edgeWeight X ≤ X.card * G.maxCap := by
  calc G.edgeWeight X
      = ∑ e ∈ X, G.cap e.1 e.2 := rfl
    _ ≤ ∑ _e ∈ X, G.maxCap := Finset.sum_le_sum fun e _ ↦ G.cap_le e.1 e.2
    _ = X.card * G.maxCap := by simp

/-- Incoming edges of `v` inside an edge subset `X`: `X^-(v)`. -/
def inEdgesAt [DecidableEq V] (X : Finset (V × V)) (v : V) : Finset (V × V) :=
  X.filter fun e ↦ e.2 = v

/-- Outgoing edges of `v` inside an edge subset `X`: `X^+(v)`. -/
def outEdgesAt [DecidableEq V] (X : Finset (V × V)) (v : V) : Finset (V × V) :=
  X.filter fun e ↦ e.1 = v

/-- Outgoing degree `deg^+_X(v)` of `v` with respect to edge set `X`. -/
def outDeg [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V)) (v : V) : ℕ :=
  G.edgeWeight (outEdgesAt X v)

/-- Incoming degree `deg^-_X(v)` of `v` with respect to edge set `X`. -/
def inDeg [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V)) (v : V) : ℕ :=
  G.edgeWeight (inEdgesAt X v)

/-- Total degree `deg_X(v) = deg^+_X(v) + deg^-_X(v)` of `v` with respect to edge set `X`. -/
def deg [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V)) (v : V) : ℕ :=
  G.outDeg X v + G.inDeg X v

/-- Volume `vol_X(S) = ∑_{v ∈ S} deg_X(v)` of vertex subset `S` with respect to edge set `X`. -/
def vol [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V)) (S : Finset V) : ℕ :=
  ∑ v ∈ S, G.deg X v

/-- Membership characterization for `inEdgesAt`. -/
@[simp]
theorem mem_inEdgesAt [DecidableEq V] (X : Finset (V × V)) (v : V) (e : V × V) :
    e ∈ inEdgesAt X v ↔ e ∈ X ∧ e.2 = v := by
  simp [inEdgesAt]

/-- Membership characterization for `outEdgesAt`. -/
@[simp]
theorem mem_outEdgesAt [DecidableEq V] (X : Finset (V × V)) (v : V) (e : V × V) :
    e ∈ outEdgesAt X v ↔ e ∈ X ∧ e.1 = v := by
  simp [outEdgesAt]

/-- Formula for `deg` as sum of out-degree and in-degree. -/
theorem deg_eq [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V)) (v : V) :
    G.deg X v = G.outDeg X v + G.inDeg X v := by
  unfold deg; rfl

/-- Formula for `inDeg` as weight of `inEdgesAt`. -/
theorem inDeg_eq [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V)) (v : V) :
    G.inDeg X v = G.edgeWeight (inEdgesAt X v) := by
  unfold inDeg; rfl

/-- Formula for `outDeg` as weight of `outEdgesAt`. -/
theorem outDeg_eq [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V)) (v : V) :
    G.outDeg X v = G.edgeWeight (outEdgesAt X v) := by
  unfold outDeg; rfl

/-- Formula for `vol` as sum of degrees over `S`. -/
theorem vol_eq_sum [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V)) (S : Finset V) :
    G.vol X S = ∑ v ∈ S, G.deg X v := by
  unfold vol; rfl

/-- Additivity of `vol` on disjoint vertex sets. -/
theorem vol_union_of_disjoint [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V))
    {A B : Finset V} (h : Disjoint A B) : G.vol X (A ∪ B) = G.vol X A + G.vol X B :=
  Finset.sum_union h

/-- Edges of `X` with both endpoints inside `C`: `X[C]`. -/
def inducedEdges [DecidableEq V] (X : Finset (V × V)) (C : Finset V) : Finset (V × V) :=
  X.filter fun e ↦ e.1 ∈ C ∧ e.2 ∈ C

@[simp]
theorem mem_inducedEdges [DecidableEq V] (X : Finset (V × V)) (C : Finset V) (e : V × V) :
    e ∈ inducedEdges X C ↔ e ∈ X ∧ e.1 ∈ C ∧ e.2 ∈ C := by
  simp [inducedEdges]

/-- Monotonicity of `vol` in the vertex subset. -/
@[gcongr]
theorem vol_mono_subset [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V))
    {S T : Finset V} (h : S ⊆ T) : G.vol X S ≤ G.vol X T :=
  Finset.sum_le_sum_of_subset h

/-- Monotonicity of `deg` in the edge set. -/
@[gcongr]
theorem deg_mono_edges [DecidableEq V] (G : WeightedDigraph V) {X Y : Finset (V × V)}
    (h : X ⊆ Y) (v : V) : G.deg X v ≤ G.deg Y v := by
  unfold deg outDeg inDeg outEdgesAt inEdgesAt
  exact Nat.add_le_add
    (G.edgeWeight_mono (Finset.filter_subset_filter _ h))
    (G.edgeWeight_mono (Finset.filter_subset_filter _ h))

/-- Sum of `outDeg` over `S` equals the weight of edges in `X` whose tail lies in `S`. -/
theorem sum_outDeg [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V)) (S : Finset V) :
    ∑ v ∈ S, G.outDeg X v = G.edgeWeight (X.filter fun e ↦ e.1 ∈ S) := by
  unfold outDeg outEdgesAt edgeWeight
  rw [← Finset.sum_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, heX, rfl⟩
      exact ⟨heX, hv⟩
    · rintro ⟨heX, hv⟩
      exact ⟨e.1, hv, heX, rfl⟩
  · intro u _ v _ huv
    exact Finset.disjoint_left.mpr fun e heu hev ↦ by
      simp only [Finset.mem_filter] at heu hev
      exact huv (heu.2.symm.trans hev.2)

/-- Sum of `inDeg` over `S` equals the weight of edges in `X` whose head lies in `S`. -/
theorem sum_inDeg [DecidableEq V] (G : WeightedDigraph V) (X : Finset (V × V)) (S : Finset V) :
    ∑ v ∈ S, G.inDeg X v = G.edgeWeight (X.filter fun e ↦ e.2 ∈ S) := by
  unfold inDeg inEdgesAt edgeWeight
  rw [← Finset.sum_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, heX, rfl⟩
      exact ⟨heX, hv⟩
    · rintro ⟨heX, hv⟩
      exact ⟨e.2, hv, heX, rfl⟩
  · intro u _ v _ huv
    exact Finset.disjoint_left.mpr fun e heu hev ↦ by
      simp only [Finset.mem_filter] at heu hev
      exact huv (heu.2.symm.trans hev.2)

/-- Twice the weight of induced edges `X[C]` is at most `vol_X(C)`. -/
theorem two_mul_edgeWeight_inducedEdges_le_vol [DecidableEq V] (G : WeightedDigraph V)
    (X : Finset (V × V)) (C : Finset V) :
    2 * G.edgeWeight (inducedEdges X C) ≤ G.vol X C := by
  have h1 : G.edgeWeight (inducedEdges X C) ≤ ∑ v ∈ C, G.outDeg X v := by
    rw [G.sum_outDeg X C]
    exact G.edgeWeight_mono fun e he ↦ by
      simp only [mem_inducedEdges] at he
      simp [he.1, he.2.1]
  have h2 : G.edgeWeight (inducedEdges X C) ≤ ∑ v ∈ C, G.inDeg X v := by
    rw [G.sum_inDeg X C]
    exact G.edgeWeight_mono fun e he ↦ by
      simp only [mem_inducedEdges] at he
      simp [he.1, he.2.2]
  unfold vol deg
  rw [Finset.sum_add_distrib]
  omega

/-- Every edge set entering `S` from `X` has total weight at most `vol_X(S)`. -/
theorem edgeWeight_filter_snd_mem_le_vol [DecidableEq V] (G : WeightedDigraph V)
    (X : Finset (V × V)) (S : Finset V) :
    G.edgeWeight (X.filter fun e ↦ e.2 ∈ S) ≤ G.vol X S := by
  rw [← G.sum_inDeg X S]
  unfold vol deg
  exact Finset.sum_le_sum fun v _ ↦ Nat.le_add_left _ _

/-! ### Finite-Vertex Edge Sets, Cuts, and Minimum Cuts (Section 2) -/

section FintypeGraph

variable [Fintype V]

/-- The finset of all directed edges `E(G)` of `G`. -/
def edgeFinset (G : WeightedDigraph V) : Finset (V × V) :=
  Finset.univ.filter fun e ↦ G.digraph.Adj e.1 e.2

@[simp]
theorem mem_edgeFinset (G : WeightedDigraph V) (e : V × V) :
    e ∈ G.edgeFinset ↔ G.digraph.Adj e.1 e.2 := by
  simp [edgeFinset]

/-- In an unweighted graph, `edgeWeight X` equals `X.card` for `X ⊆ E(G)`. -/
theorem unweighted_edgeWeight_eq_card (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) {X : Finset (V × V)}
    (hX : X ⊆ (unweighted G hloop).edgeFinset) :
    (unweighted G hloop).edgeWeight X = X.card := by
  unfold edgeWeight
  calc ∑ e ∈ X, (unweighted G hloop).cap e.1 e.2
      = ∑ _e ∈ X, 1 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hadj : G.Adj e.1 e.2 := (mem_edgeFinset _ e).mp (hX he)
        simp [unweighted_cap, hadj]
    _ = X.card := by simp

/-- For `X ⊆ E(G)`, zero weight forces `X = ∅`. -/
theorem eq_empty_of_edgeWeight_eq_zero (G : WeightedDigraph V) {X : Finset (V × V)}
    (hX : X ⊆ G.edgeFinset) (hw : G.edgeWeight X = 0) : X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  have hpos : 0 < G.cap e.1 e.2 := (G.cap_pos_iff e.1 e.2).mpr ((G.mem_edgeFinset e).mp (hX he))
  have hle : G.cap e.1 e.2 ≤ G.edgeWeight X :=
    Finset.single_le_sum (f := fun x : V × V ↦ G.cap x.1 x.2) (fun _ _ ↦ Nat.zero_le _) he
  omega

/-- Total edge weight is at most `n² · W`. -/
theorem edgeWeight_edgeFinset_le (G : WeightedDigraph V) :
    G.edgeWeight G.edgeFinset ≤ Fintype.card V * Fintype.card V * G.maxCap := by
  calc G.edgeWeight G.edgeFinset
      ≤ G.edgeFinset.card * G.maxCap := G.edgeWeight_le_card_mul_maxCap G.edgeFinset
    _ ≤ (Finset.univ : Finset (V × V)).card * G.maxCap :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.subset_univ _))
    _ = Fintype.card V * Fintype.card V * G.maxCap := by simp [Fintype.card_prod]

section DecidableCuts

variable [DecidableEq V]

/-- Sum of `outDeg` over all vertices equals `edgeWeight X`. -/
theorem sum_outDeg_univ (G : WeightedDigraph V) (X : Finset (V × V)) :
    ∑ v : V, G.outDeg X v = G.edgeWeight X := by
  rw [G.sum_outDeg X Finset.univ]
  simp

/-- Sum of `inDeg` over all vertices equals `edgeWeight X`. -/
theorem sum_inDeg_univ (G : WeightedDigraph V) (X : Finset (V × V)) :
    ∑ v : V, G.inDeg X v = G.edgeWeight X := by
  rw [G.sum_inDeg X Finset.univ]
  simp

/-- Directed handshaking lemma: `vol_X(V) = 2 · c(X)`. -/
theorem vol_univ (G : WeightedDigraph V) (X : Finset (V × V)) :
    G.vol X Finset.univ = 2 * G.edgeWeight X := by
  unfold vol deg
  rw [Finset.sum_add_distrib, G.sum_outDeg_univ X, G.sum_inDeg_univ X, two_mul]

/-- Edges leaving `S`: `E^+(S) = {(u, v) ∈ E(G) | u ∈ S, v ∉ S}`. -/
def outEdges (G : WeightedDigraph V) (S : Finset V) : Finset (V × V) :=
  G.edgeFinset.filter fun e ↦ e.1 ∈ S ∧ e.2 ∉ S

/-- Edges entering `S`: `E^-(S) = {(u, v) ∈ E(G) | u ∉ S, v ∈ S}`. -/
def inEdges (G : WeightedDigraph V) (S : Finset V) : Finset (V × V) :=
  G.edgeFinset.filter fun e ↦ e.1 ∉ S ∧ e.2 ∈ S

@[simp]
theorem mem_outEdges (G : WeightedDigraph V) (S : Finset V) (e : V × V) :
    e ∈ G.outEdges S ↔ G.digraph.Adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S := by
  simp [outEdges]

@[simp]
theorem mem_inEdges (G : WeightedDigraph V) (S : Finset V) (e : V × V) :
    e ∈ G.inEdges S ↔ G.digraph.Adj e.1 e.2 ∧ e.1 ∉ S ∧ e.2 ∈ S := by
  simp [inEdges]

/-- Outgoing cut capacity `δ_G(S) = c(E^+(S))`. -/
def outCutSize (G : WeightedDigraph V) (S : Finset V) : ℕ :=
  G.edgeWeight (G.outEdges S)

/-- Incoming cut capacity `ρ_G(S) = c(E^-(S))`. -/
def inCutSize (G : WeightedDigraph V) (S : Finset V) : ℕ :=
  G.edgeWeight (G.inEdges S)

/-- Formula for `outCutSize` via `edgeWeight` and `outEdges`. -/
theorem outCutSize_eq (G : WeightedDigraph V) (S : Finset V) :
    G.outCutSize S = G.edgeWeight (G.outEdges S) := by
  unfold outCutSize; rfl

/-- Formula for `inCutSize` via `edgeWeight` and `inEdges`. -/
theorem inCutSize_eq (G : WeightedDigraph V) (S : Finset V) :
    G.inCutSize S = G.edgeWeight (G.inEdges S) := by
  unfold inCutSize; rfl

/-- Out-cut of `S` equals in-cut of `Sᶜ`. -/
theorem outCutSize_eq_inCutSize_compl (G : WeightedDigraph V) (S : Finset V) :
    G.outCutSize S = G.inCutSize Sᶜ := by
  unfold outCutSize inCutSize
  congr 1
  ext e
  simp [and_comm]

/-- In-cut of `S` equals out-cut of `Sᶜ`. -/
theorem inCutSize_eq_outCutSize_compl (G : WeightedDigraph V) (S : Finset V) :
    G.inCutSize S = G.outCutSize Sᶜ := by
  rw [outCutSize_eq_inCutSize_compl, compl_compl]

/-- In-cut in `G^R` equals out-cut in `G`. -/
theorem inCutSize_reverse (G : WeightedDigraph V) (S : Finset V) :
    G.reverse.inCutSize S = G.outCutSize S := by
  unfold inCutSize outCutSize edgeWeight
  refine Finset.sum_bij (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_inEdges, reverse_digraph, Digraph.reverse_adj] at he
    simp [mem_outEdges, he]
  · intro e₁ _ e₂ _ h
    ext
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  · intro e he
    simp only [mem_outEdges] at he
    exact ⟨(e.2, e.1), by simp [mem_inEdges, he], rfl⟩
  · intro e _
    exact G.reverse_cap e.1 e.2

/-- Deleting incoming edges to `s` does not alter `inCutSize` of any set not containing `s`. -/
theorem inCutSize_deleteIncoming_of_not_mem (G : WeightedDigraph V) {s : V} {S : Finset V}
    (hs : s ∉ S) : (G.deleteIncoming s).inCutSize S = G.inCutSize S := by
  unfold inCutSize edgeWeight
  have hEq : (G.deleteIncoming s).inEdges S = G.inEdges S := by
    ext e
    simp only [mem_inEdges, deleteIncoming_adj]
    constructor
    · rintro ⟨⟨hadj, _⟩, h1, h2⟩
      exact ⟨hadj, h1, h2⟩
    · rintro ⟨hadj, h1, h2⟩
      exact ⟨⟨hadj, fun h ↦ hs (h ▸ h2)⟩, h1, h2⟩
  rw [hEq]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hne : e.2 ≠ s := fun h ↦ hs (h ▸ ((G.mem_inEdges S e).mp he).2.2)
  simp [deleteIncoming_cap, hne]

/-- Non-trivial cuts `∅ ≠ S ⊊ α`. -/
def properCuts (α : Type*) [Fintype α] [DecidableEq α] : Finset (Finset α) :=
  Finset.univ.filter fun S : Finset α ↦ S.Nonempty ∧ S ≠ Finset.univ

/-- Valid `s`-rooted cuts `∅ ≠ T ⊆ α \ {s}`. -/
def rootedCuts (α : Type*) [Fintype α] [DecidableEq α] (s : α) : Finset (Finset α) :=
  Finset.univ.filter fun T : Finset α ↦ T.Nonempty ∧ s ∉ T

/-- When `2 ≤ |V|`, there exists a valid `s`-rooted cut. -/
theorem rootedCuts_nonempty {s : V} (hcard : 2 ≤ Fintype.card V) :
    (rootedCuts V s).Nonempty := by
  have hne : ∃ v : V, v ≠ s := by
    by_contra hall
    push Not at hall
    have : Fintype.card V ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
    omega
  obtain ⟨v, hv⟩ := hne
  exact ⟨{v}, by simp [rootedCuts, hv.symm]⟩

/-- When `2 ≤ |V|`, there exists a proper cut. -/
theorem properCuts_nonempty (hcard : 2 ≤ Fintype.card V) :
    (properCuts V).Nonempty := by
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨s⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨T, hT⟩ := rootedCuts_nonempty (V := V) (s := s) hcard
  simp only [rootedCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  refine ⟨T, ?_⟩
  simp only [properCuts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hT.1, fun hU ↦ hT.2 (hU ▸ Finset.mem_univ s)⟩

/-- Global directed minimum cut `min_{∅ ≠ S ⊊ V} ρ_G(S)` (returns `0` when `|V| < 2`). -/
def globalMinCut (G : WeightedDigraph V) : ℕ :=
  if h : (properCuts V).Nonempty then
    (properCuts V).inf' h G.inCutSize
  else 0

/-- The `s`-rooted minimum cut `λ_s(G) = min_{∅ ≠ T ⊆ V \ {s}} ρ_G(T)`
(returns `0` when `|V| < 2`). -/
def rootedMinCut (G : WeightedDigraph V) (s : V) : ℕ :=
  if h : (rootedCuts V s).Nonempty then
    (rootedCuts V s).inf' h G.inCutSize
  else 0

/-- Every valid `s`-rooted cut has size at least `rootedMinCut G s`. -/
theorem rootedMinCut_le (G : WeightedDigraph V) {s : V} {T : Finset V}
    (hne : T.Nonempty) (hs : s ∉ T) : G.rootedMinCut s ≤ G.inCutSize T := by
  have hmem : T ∈ rootedCuts V s := by simp [rootedCuts, hne, hs]
  have hne' : (rootedCuts V s).Nonempty := ⟨T, hmem⟩
  unfold rootedMinCut
  simp only [hne', ↓reduceDIte]
  exact Finset.inf'_le _ hmem

/-- When `2 ≤ |V|`, there exists a minimizer `∅ ≠ T ⊆ V \ {s}` achieving `rootedMinCut G s`. -/
theorem exists_rootedMinCut (G : WeightedDigraph V) {s : V} (hcard : 2 ≤ Fintype.card V) :
    ∃ T : Finset V, T.Nonempty ∧ s ∉ T ∧ G.inCutSize T = G.rootedMinCut s := by
  have hne := rootedCuts_nonempty (V := V) (s := s) hcard
  obtain ⟨T, hT, hmin⟩ := Finset.exists_mem_eq_inf' hne G.inCutSize
  simp only [rootedCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  refine ⟨T, hT.1, hT.2, ?_⟩
  unfold rootedMinCut
  simp [hne, hmin]

/-- Every proper cut has size at least `globalMinCut G`. -/
theorem globalMinCut_le (G : WeightedDigraph V) {S : Finset V}
    (hne : S.Nonempty) (hproper : S ≠ Finset.univ) : G.globalMinCut ≤ G.inCutSize S := by
  have hmem : S ∈ properCuts V := by simp [properCuts, hne, hproper]
  have hne' : (properCuts V).Nonempty := ⟨S, hmem⟩
  unfold globalMinCut
  simp only [hne', ↓reduceDIte]
  exact Finset.inf'_le _ hmem

/-- Section 2 observation (`main.tex:250`): global min-cut equals the minimum of `s`-rooted min-cut
in `G` and `s`-rooted min-cut in `G^R`. -/
theorem globalMinCut_eq_min_rootedMinCut_reverse (G : WeightedDigraph V) {s : V}
    (hcard : 2 ≤ Fintype.card V) :
    G.globalMinCut = min (G.rootedMinCut s) (G.reverse.rootedMinCut s) := by
  apply le_antisymm
  · apply le_min
    · obtain ⟨T, hne, hs, hval⟩ := G.exists_rootedMinCut hcard
      rw [← hval]
      exact G.globalMinCut_le hne fun hU ↦ hs (hU ▸ Finset.mem_univ s)
    · obtain ⟨T, hne, hs, hval⟩ := G.reverse.exists_rootedMinCut hcard
      rw [← hval, G.inCutSize_reverse, G.outCutSize_eq_inCutSize_compl]
      refine G.globalMinCut_le ⟨s, Finset.mem_compl.mpr hs⟩ ?_
      intro hU
      obtain ⟨v, hv⟩ := hne
      have : v ∈ Tᶜ := hU ▸ Finset.mem_univ v
      exact (Finset.mem_compl.mp this) hv
  · have hne := properCuts_nonempty (V := V) hcard
    obtain ⟨S, hS, hmin⟩ := Finset.exists_mem_eq_inf' hne G.inCutSize
    have hglob : G.globalMinCut = G.inCutSize S := by
      unfold globalMinCut
      simp [hne, hmin]
    rw [hglob]
    simp only [properCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    by_cases hs : s ∈ S
    · apply min_le_of_right_le
      have hne' : Sᶜ.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
        exact hS.2 hempty
      have hns : s ∉ Sᶜ := by simp [hs]
      calc G.reverse.rootedMinCut s
          ≤ G.reverse.inCutSize Sᶜ := G.reverse.rootedMinCut_le hne' hns
        _ = G.outCutSize Sᶜ := G.inCutSize_reverse Sᶜ
        _ = G.inCutSize S := (G.inCutSize_eq_outCutSize_compl S).symm
    · exact min_le_of_left_le (G.rootedMinCut_le hS.1 hs)

/-- Section 2 observation (`main.tex:250`): deleting all incoming edges to `s` does not change
the `s`-rooted minimum cut value. -/
theorem rootedMinCut_deleteIncoming_eq (G : WeightedDigraph V) (s : V) :
    (G.deleteIncoming s).rootedMinCut s = G.rootedMinCut s := by
  unfold rootedMinCut
  split_ifs with h
  · refine Finset.inf'_congr h rfl fun T hT ↦ ?_
    simp only [rootedCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact G.inCutSize_deleteIncoming_of_not_mem hT.2
  · rfl

end DecidableCuts

end FintypeGraph

end WeightedDigraph

/-! ### Edge Deletion, Strongly Connected Components, and Condensation Order -/

section SCC

variable {V : Type*}

/-- Remove a finite set `B` of directed edges from a digraph `G` (`G \ B`). -/
def deleteEdges (G : Digraph V) (B : Finset (V × V)) : Digraph V where
  Adj u v := G.Adj u v ∧ (u, v) ∉ B

@[simp]
theorem deleteEdges_adj (G : Digraph V) (B : Finset (V × V)) (u v : V) :
    (deleteEdges G B).Adj u v ↔ G.Adj u v ∧ (u, v) ∉ B := by
  unfold deleteEdges; rfl

/-- Removing no edges returns `G`. -/
@[simp]
theorem deleteEdges_empty (G : Digraph V) : deleteEdges G ∅ = G := by
  ext u v
  simp

/-- Removing a larger edge set yields a subgraph. -/
theorem deleteEdges_le_of_subset (G : Digraph V) {B₁ B₂ : Finset (V × V)} (h : B₂ ⊆ B₁) :
    deleteEdges G B₁ ≤ deleteEdges G B₂ :=
  fun _ _ huv ↦ ⟨huv.1, fun hb ↦ huv.2 (h hb)⟩

/-- Mutual reachability in a digraph `G` (equivalence relation of SCCs `[G]`). -/
def SameSCC (G : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v ∧ Relation.ReflTransGen G.Adj v u

/-- Characterization of `SameSCC` by bidirectional reachability. -/
theorem sameSCC_iff (G : Digraph V) (u v : V) :
    SameSCC G u v ↔ Relation.ReflTransGen G.Adj u v ∧ Relation.ReflTransGen G.Adj v u := by
  unfold SameSCC; rfl

/-- Forward reachability from `SameSCC`. -/
theorem SameSCC.reach {G : Digraph V} {u v : V} (h : SameSCC G u v) :
    Relation.ReflTransGen G.Adj u v := h.1

/-- Reverse reachability from `SameSCC`. -/
theorem SameSCC.reach_symm {G : Digraph V} {u v : V} (h : SameSCC G u v) :
    Relation.ReflTransGen G.Adj v u := h.2

theorem sameSCC_refl (G : Digraph V) (v : V) : SameSCC G v v := ⟨.refl, .refl⟩

theorem sameSCC_symm {G : Digraph V} {u v : V} (h : SameSCC G u v) : SameSCC G v u :=
  ⟨h.2, h.1⟩

theorem sameSCC_trans {G : Digraph V} {u v w : V} (h₁ : SameSCC G u v) (h₂ : SameSCC G v w) :
    SameSCC G u w :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Subgraph inclusion preserves `SameSCC`. -/
theorem sameSCC_mono {G H : Digraph V} (hGH : G ≤ H) {u v : V} (h : SameSCC G u v) :
    SameSCC H u v :=
  ⟨Relation.ReflTransGen.mono (fun _ _ hab ↦ hGH hab) _ _ h.1,
   Relation.ReflTransGen.mono (fun _ _ hab ↦ hGH hab) _ _ h.2⟩

section FintypeSCC

variable [Fintype V]

/-- The unique strongly connected component `C ∈ [G]` containing `v`. -/
noncomputable def sccOf (G : Digraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ SameSCC G v w

/-- Membership in `sccOf G v` is mutual reachability with `v`. -/
theorem mem_sccOf_iff (G : Digraph V) (v w : V) : w ∈ sccOf G v ↔ SameSCC G v w := by
  classical
  simp [sccOf]

/-- Every vertex belongs to its own SCC. -/
@[simp]
theorem self_mem_sccOf (G : Digraph V) (v : V) : v ∈ sccOf G v :=
  (mem_sccOf_iff G v v).mpr (sameSCC_refl G v)

/-- Two vertices have equal SCCs iff they are mutually reachable. -/
theorem sccOf_eq_iff (G : Digraph V) (u v : V) : sccOf G u = sccOf G v ↔ SameSCC G u v := by
  constructor
  · intro h
    have : v ∈ sccOf G u := h ▸ self_mem_sccOf G v
    exact (mem_sccOf_iff G u v).mp this
  · intro h
    ext w
    simp only [mem_sccOf_iff]
    exact ⟨fun huw ↦ sameSCC_trans (sameSCC_symm h) huw, fun hvw ↦ sameSCC_trans h hvw⟩

/-- Two SCCs are either equal or disjoint. -/
theorem sccOf_disjoint_of_ne (G : Digraph V) {u v : V} (hne : sccOf G u ≠ sccOf G v) :
    Disjoint (sccOf G u) (sccOf G v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  apply hne
  rw [sccOf_eq_iff]
  exact sameSCC_trans ((mem_sccOf_iff G u w).mp hwu)
    (sameSCC_symm ((mem_sccOf_iff G v w).mp hwv))

/-- Laminarity (Section 3, `main.tex:311`): deleting more edges refines every SCC. -/
theorem sccOf_deleteEdges_subset_of_subset (G : Digraph V) {B₁ B₂ : Finset (V × V)}
    (h : B₂ ⊆ B₁) (v : V) :
    sccOf (deleteEdges G B₁) v ⊆ sccOf (deleteEdges G B₂) v := by
  intro w hw
  rw [mem_sccOf_iff] at hw ⊢
  exact sameSCC_mono (deleteEdges_le_of_subset G h) hw

/-- If `s` has no incoming edges in `G`, then `{s}` is a singleton SCC in `[G]`
(Section 3, `main.tex:311`). -/
theorem sccOf_eq_singleton_of_no_inEdges (G : Digraph V) {s : V} (hs : ∀ u, ¬ G.Adj u s) :
    sccOf G s = {s} := by
  ext w
  simp only [mem_sccOf_iff, Finset.mem_singleton]
  constructor
  · intro ⟨_, hws⟩
    rcases Relation.ReflTransGen.cases_tail hws with rfl | ⟨x, _, hxs⟩
    · rfl
    · exact absurd hxs (hs x)
  · rintro rfl
    exact sameSCC_refl G w

/-- When all edges are deleted (`G \ E(G)`), every SCC is a singleton `{v}`. -/
theorem sccOf_deleteEdges_edgeFinset (G : WeightedDigraph V) (v : V) :
    sccOf (deleteEdges G.digraph G.edgeFinset) v = {v} := by
  refine sccOf_eq_singleton_of_no_inEdges _ fun u h ↦ ?_
  exact h.2 ((G.mem_edgeFinset (u, v)).mpr h.1)

/-- The collection `[G]` of all strongly connected components of `G`. -/
noncomputable def sccs (G : Digraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.image (sccOf G)

theorem sccOf_mem_sccs (G : Digraph V) (v : V) : sccOf G v ∈ sccs G := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_univ v)

theorem mem_sccs_iff (G : Digraph V) (C : Finset V) :
    C ∈ sccs G ↔ ∃ v : V, sccOf G v = C := by
  classical
  simp [sccs]

/-- Every SCC `C ∈ [G]` equals `sccOf G v` for any `v ∈ C`. -/
theorem sccOf_eq_of_mem_sccs {G : Digraph V} {C : Finset V} (hC : C ∈ sccs G) {v : V}
    (hv : v ∈ C) : sccOf G v = C := by
  obtain ⟨u, rfl⟩ := (mem_sccs_iff G C).mp hC
  exact (sccOf_eq_iff G v u).mpr (sameSCC_symm ((mem_sccOf_iff G u v).mp hv))

/-- A topological ordering `ord` of the SCCs `[G]`: `ord` lists each SCC in `[G]` exactly once
so that every directed edge `u → v` goes from an earlier (or equal) SCC to a later one. -/
structure IsTopologicalSCCOrder (G : Digraph V) (ord : List (Finset V)) : Prop where
  /-- Distinct SCCs appear without repetition. -/
  nodup : ord.Nodup
  /-- The list contains precisely the SCCs of `G`. -/
  mem_iff : ∀ C, C ∈ ord ↔ C ∈ sccs G
  /-- Every edge respects the topological order on SCCs. -/
  le_of_adj : ∀ {i j : ℕ} (hi : i < ord.length) (hj : j < ord.length) {u v : V},
    u ∈ ord[i] → v ∈ ord[j] → G.Adj u v → i ≤ j

/-- Existence of a topological SCC condensation order, proved directly via Kosaraju's algorithm
`Cslib.Algorithms.Lean.DFS.sccs`. -/
theorem exists_topologicalSCCOrder (G : Digraph V) :
    ∃ ord : List (Finset V), IsTopologicalSCCOrder G ord := by
  classical
  let adj : V → List V := fun u ↦ (Finset.univ.filter fun v ↦ G.Adj u v).toList
  have hadj : ∀ u v, Cslib.Algorithms.Lean.DFS.Edge adj u v ↔ G.Adj u v := fun u v ↦ by
    simp [Cslib.Algorithms.Lean.DFS.Edge, adj]
  have hsc : ∀ u v, Cslib.Algorithms.Lean.DFS.StronglyConnected adj u v ↔ SameSCC G u v := by
    intro u v
    unfold Cslib.Algorithms.Lean.DFS.StronglyConnected SameSCC
    have hrel : Cslib.Algorithms.Lean.DFS.Edge adj = G.Adj := by
      funext a b
      exact propext (hadj a b)
    rw [hrel]
  let vs : List V := Finset.univ.toList
  have hvs : ∀ v : V, v ∈ vs := fun v ↦ by simp [vs]
  let comps := Cslib.Algorithms.Lean.DFS.sccs adj vs
  have hcond := Cslib.Algorithms.Lean.DFS.isSCCCondensation_sccs (adj := adj) hvs
  have hdisj : comps.Pairwise List.Disjoint := (List.nodup_flatten.mp hcond.nodup_flatten).2
  let ord : List (Finset V) := comps.map List.toFinset
  have hcomp_eq : ∀ c ∈ comps, ∀ v ∈ c, c.toFinset = sccOf G v := by
    intro c hc v hv
    ext w
    simp only [List.mem_toFinset, mem_sccOf_iff, ← hsc]
    constructor
    · intro hw
      exact (hcond.same_comp_iff v w).mp ⟨c, hc, hv, hw⟩
    · intro hvw
      obtain ⟨c', hc', hv', hw'⟩ := (hcond.same_comp_iff v w).mpr hvw
      have hcc' : c' = c := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
        have hij : j = i := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hdisj j i hj hi hlt) hv' hv
          · exact (List.pairwise_iff_getElem.mp hdisj i j hi hj hgt) hv hv'
        subst hij; rfl
      exact hcc' ▸ hw'
  refine ⟨ord, ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < comps.length := by simpa [ord] using hi
    have hj' : j < comps.length := by simpa [ord] using hj
    have hci : comps[i] ≠ [] := hcond.ne_nil _ (List.getElem_mem hi')
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hci
    have hv_fin : v ∈ comps[j].toFinset := by
      have : comps[i].toFinset = comps[j].toFinset := by simpa [ord] using heq
      rw [← this]
      exact List.mem_toFinset.mpr hv
    have hvj : v ∈ comps[j] := List.mem_toFinset.mp hv_fin
    by_contra hne
    have hne' : i ≠ j := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hdisj i j hi' hj' hlt) hv hvj
    · exact (List.pairwise_iff_getElem.mp hdisj j i hj' hi' hgt) hvj hv
  · intro C
    constructor
    · intro hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hcond.ne_nil c hc)
      rw [hcomp_eq c hc v hv]
      exact sccOf_mem_sccs G v
    · intro hC
      obtain ⟨v, rfl⟩ := (mem_sccs_iff G C).mp hC
      obtain ⟨c, hc, hv⟩ := List.mem_flatten.mp (hcond.mem_flatten v)
      exact List.mem_map.mpr ⟨c, hc, hcomp_eq c hc v hv⟩
  · intro i j hi hj u v hu hv huv
    have hi' : i < comps.length := by simpa [ord] using hi
    have hj' : j < comps.length := by simpa [ord] using hj
    have hu' : u ∈ comps[i] := by simpa [ord] using hu
    have hv' : v ∈ comps[j] := by simpa [ord] using hv
    exact hcond.condensation_le hi' hj' hu' hv' ((hadj u v).mpr huv)

end FintypeSCC

end SCC

/-! ### Arborescence Packing and Connectivity Certification (Section 2.1) -/

section ArborescencePacking

variable {V : Type*}

/-- A `k`-arborescence packing rooted at `s` in `G` with congestion at most `γ` (Section 2.1,
`main.tex:265`): `k` spanning out-arborescences `T_i ≤ G` rooted at `s` such that every arc of `G`
appears in at most `γ` of them. -/
structure IsArborescencePacking (G : Digraph V) (s : V) (k γ : ℕ)
    (Ts : Fin k → Digraph V) : Prop where
  /-- Every arborescence is a subgraph of `G`. -/
  subdigraph : ∀ i, Ts i ≤ G
  /-- Every `T_i` is a spanning out-arborescence rooted at `s`. -/
  isOutArb : ∀ i, (Ts i).IsOutArborescence s
  /-- Every directed edge appears in at most `γ` arborescences. -/
  congestion : ∀ u v, ∃ S : Finset (Fin k), S.card ≤ γ ∧ ∀ i, (Ts i).Adj u v → i ∈ S

/-- Every `s`-rooted out-arborescence contains an edge entering any nonempty set `T`
avoiding `s`. -/
theorem exists_inEdge_of_isOutArborescence {G T : Digraph V} {s : V}
    (hsub : T ≤ G) (harb : T.IsOutArborescence s) {S : Finset V}
    (hne : S.Nonempty) (hs : s ∉ S) :
    ∃ u v, T.Adj u v ∧ G.Adj u v ∧ u ∉ S ∧ v ∈ S := by
  obtain ⟨t, ht⟩ := hne
  have hreach : Relation.ReflTransGen T.Adj s t :=
    (Digraph.isOutArborescence_iff.mp harb).2.2 t
  obtain ⟨p, hhead, hlast, harcs⟩ := exists_list_of_reflTransGen hreach
  obtain ⟨e, he, h1, h2⟩ := exists_mem_pathArcs_boundary (fun v ↦ v ∉ S) hhead hlast hs
    (not_not.mpr ht)
  have hTadj : T.Adj e.1 e.2 := harcs e he
  exact ⟨e.1, e.2, hTadj, hsub hTadj, h1, not_not.mp h2⟩

/-- Congestion-`γ` `k`-arborescence packing certifies `s`-rooted connectivity `λ_s(G) ≥ k / γ`
(expressed without division as `k ≤ γ · λ_s(G)` — Theorem 1.2, `main.tex:227`). -/
theorem rootedMinCut_mul_congestion_ge [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v)
    {s : V} {k γ : ℕ} {Ts : Fin k → Digraph V}
    (hpack : IsArborescencePacking G s k γ Ts) (hcard : 2 ≤ Fintype.card V) :
    k ≤ γ * (WeightedDigraph.unweighted G hloop).rootedMinCut s := by
  classical
  obtain ⟨T, hne, hs, hval⟩ := (WeightedDigraph.unweighted G hloop).exists_rootedMinCut hcard
  rw [← hval]
  let Gw := WeightedDigraph.unweighted G hloop
  have hcut : Gw.inCutSize T = (Gw.inEdges T).card :=
    WeightedDigraph.unweighted_edgeWeight_eq_card G hloop (Finset.filter_subset _ _)
  rw [hcut]
  have hhit : ∀ i : Fin k, ∃ e ∈ Gw.inEdges T, (Ts i).Adj e.1 e.2 := by
    intro i
    obtain ⟨u, v, hTadj, hGadj, hu, hv⟩ :=
      exists_inEdge_of_isOutArborescence (hpack.subdigraph i) (hpack.isOutArb i) hne hs
    exact ⟨(u, v), (Gw.mem_inEdges T (u, v)).mpr ⟨hGadj, hu, hv⟩, hTadj⟩
  have hcov : (Finset.univ : Finset (Fin k)) ⊆
      (Gw.inEdges T).biUnion fun e ↦ Finset.univ.filter fun i : Fin k ↦ (Ts i).Adj e.1 e.2 := by
    intro i _
    obtain ⟨e, he, hadj⟩ := hhit i
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩⟩
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ ≤ ((Gw.inEdges T).biUnion
          fun e ↦ Finset.univ.filter fun i : Fin k ↦ (Ts i).Adj e.1 e.2).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ e ∈ Gw.inEdges T, (Finset.univ.filter fun i : Fin k ↦ (Ts i).Adj e.1 e.2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ Gw.inEdges T, γ := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        obtain ⟨S, hScard, hSmem⟩ := hpack.congestion e.1 e.2
        calc (Finset.univ.filter fun i : Fin k ↦ (Ts i).Adj e.1 e.2).card
            ≤ S.card := Finset.card_le_card fun i hi ↦
              hSmem i (Finset.mem_filter.mp hi).2
          _ ≤ γ := hScard
    _ = γ * (Gw.inEdges T).card := by simp [Nat.mul_comm]

/-- A cut `(S, V \ S)` with `s ∈ S ⊊ V` and `|E^+(S)| < k` certifies that no edge-disjoint
(`γ = 1`) `k`-arborescence packing exists (Theorem 5.2, `main.tex:476`). -/
theorem not_exists_unit_arborescencePacking_of_small_cut [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v)
    {s : V} {k : ℕ} {S : Finset V} (hs : s ∈ S) (hproper : S ≠ Finset.univ)
    (hsmall : (WeightedDigraph.unweighted G hloop).outCutSize S < k) :
    ¬ ∃ Ts : Fin k → Digraph V, IsArborescencePacking G s k 1 Ts := by
  rintro ⟨Ts, hpack⟩
  have hne : Sᶜ.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
    exact hproper hempty
  obtain ⟨t, ht⟩ := hne
  have hst : t ≠ s := fun h ↦ (Finset.mem_compl.mp ht) (h ▸ hs)
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨t, s, hst⟩
  have h1 := rootedMinCut_mul_congestion_ge hloop hpack hcard
  have h2 : (WeightedDigraph.unweighted G hloop).rootedMinCut s ≤
      (WeightedDigraph.unweighted G hloop).outCutSize S := by
    rw [WeightedDigraph.outCutSize_eq_inCutSize_compl]
    exact (WeightedDigraph.unweighted G hloop).rootedMinCut_le ⟨t, ht⟩ (by simp [hs])
  omega

end ArborescencePacking

/-! ### Simple Paths, Demands, Routings, and Weak Flow Expansion (Section 2.2) -/

section FlowExpansion

variable {V : Type*}

/-- A simple directed path in `G`: a duplicate-free nonempty list of vertices whose consecutive
pairs are arcs of `G` (Section 2.2, `main.tex:275`). -/
@[ext]
structure SimplePath (G : Digraph V) where
  /-- Sequence of vertices along the path. -/
  vertices : List V
  /-- Vertices are pairwise distinct. -/
  nodup : vertices.Nodup
  /-- The path contains at least one vertex. -/
  nonempty : vertices ≠ []
  /-- Every consecutive pair is an edge of `G`. -/
  adj : ∀ e ∈ pathArcs vertices, G.Adj e.1 e.2

namespace SimplePath

/-- Starting vertex of a simple path. -/
def start {G : Digraph V} (p : SimplePath G) : V :=
  p.vertices.head p.nonempty

/-- Ending vertex of a simple path. -/
def finish {G : Digraph V} (p : SimplePath G) : V :=
  p.vertices.getLast p.nonempty

/-- Express `start` as `List.head`. -/
theorem start_eq_head {G : Digraph V} (p : SimplePath G) :
    p.start = p.vertices.head p.nonempty := by
  unfold start; rfl

/-- Express `finish` as `List.getLast`. -/
theorem finish_eq_getLast {G : Digraph V} (p : SimplePath G) :
    p.finish = p.vertices.getLast p.nonempty := by
  unfold finish; rfl

theorem head?_eq_some_start {G : Digraph V} (p : SimplePath G) :
    p.vertices.head? = some p.start :=
  List.head?_eq_some_head p.nonempty

theorem getLast?_eq_some_finish {G : Digraph V} (p : SimplePath G) :
    p.vertices.getLast? = some p.finish :=
  List.getLast?_eq_some_getLast p.nonempty

/-- The trivial zero-edge simple path `[v]` from `v` to `v`. -/
def trivial (G : Digraph V) (v : V) : SimplePath G where
  vertices := [v]
  nodup := List.nodup_singleton v
  nonempty := List.cons_ne_nil v []
  adj _ h := by simp at h

@[simp]
theorem trivial_start (G : Digraph V) (v : V) : (trivial G v).start = v := by
  unfold trivial start; rfl

@[simp]
theorem trivial_finish (G : Digraph V) (v : V) : (trivial G v).finish = v := by
  unfold trivial finish; rfl

@[simp]
theorem trivial_vertices (G : Digraph V) (v : V) : (trivial G v).vertices = [v] := by
  unfold trivial; rfl

/-- Embed a simple path of a subgraph `H ≤ G` into `G`. -/
def lift {H G : Digraph V} (hsub : H ≤ G) (p : SimplePath H) : SimplePath G where
  vertices := p.vertices
  nodup := p.nodup
  nonempty := p.nonempty
  adj e he := hsub (p.adj e he)

@[simp]
theorem lift_vertices {H G : Digraph V} (hsub : H ≤ G) (p : SimplePath H) :
    (p.lift hsub).vertices = p.vertices := by
  unfold lift; rfl

@[simp]
theorem lift_start {H G : Digraph V} (hsub : H ≤ G) (p : SimplePath H) :
    (p.lift hsub).start = p.start := by
  unfold lift start; rfl

@[simp]
theorem lift_finish {H G : Digraph V} (hsub : H ≤ G) (p : SimplePath H) :
    (p.lift hsub).finish = p.finish := by
  unfold lift finish; rfl

/-- Every finite digraph has finitely many simple paths. -/
instance instFinite [Finite V] (G : Digraph V) : Finite (SimplePath G) := by
  have := Fintype.ofFinite V
  let f : SimplePath G → (Fin (Fintype.card V + 1) → Option V) :=
    fun p i ↦ p.vertices[i.1]?
  refine Finite.of_injective f ?_
  intro p q hpq
  apply SimplePath.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < Fintype.card V + 1
  · exact congrFun hpq ⟨i, hi⟩
  · have hp : p.vertices.length ≤ i := by
      have := p.nodup.length_le_card; omega
    have hq : q.vertices.length ≤ i := by
      have := q.nodup.length_le_card; omega
    rw [List.getElem?_eq_none hp, List.getElem?_eq_none hq]

end SimplePath

/-- A demand `D : V × V → ℝ≥0` assigning a nonnegative real demand to every ordered vertex pair
(Section 2.2, `main.tex:269`). -/
@[ext]
structure Demand (V : Type*) where
  /-- Demand value on ordered pairs `(u, v)`. -/
  val : V → V → ℝ
  /-- All demand entries are nonnegative. -/
  nonneg : ∀ u v, 0 ≤ val u v

namespace Demand

/-- A demand `D` is `[G \ B]`-component-constrained if `D(u, v) = 0` whenever `u` and `v` lie in
different SCCs of `G \ B` (Section 2.2, `main.tex:271`). -/
def IsComponentConstrained (G : Digraph V) (B : Finset (V × V)) (D : Demand V) : Prop :=
  ∀ u v, ¬ SameSCC (deleteEdges G B) u v → D.val u v = 0

/-- Characterization of component-constrained demands. -/
theorem isComponentConstrained_iff (G : Digraph V) (B : Finset (V × V)) (D : Demand V) :
    D.IsComponentConstrained G B ↔ ∀ u v, ¬ SameSCC (deleteEdges G B) u v → D.val u v = 0 := by
  unfold IsComponentConstrained; rfl

/-- Monotonicity: if `B₂ ⊆ B₁`, any `[G \ B₁]`-component-constrained demand is also
`[G \ B₂]`-component-constrained. -/
theorem IsComponentConstrained.mono_edges {G : Digraph V} {B₁ B₂ : Finset (V × V)}
    (h : B₂ ⊆ B₁) {D : Demand V} (hD : D.IsComponentConstrained G B₁) :
    D.IsComponentConstrained G B₂ :=
  fun u v hnot ↦ hD u v fun hsame ↦ hnot (sameSCC_mono (deleteEdges_le_of_subset G h) hsame)

/-- A demand `D` is `d`-respecting if `∑_u (D(u, v) + D(v, u)) ≤ d(v)` for every vertex `v`
(Section 2.2, `main.tex:272`). -/
def IsRespecting [Fintype V] (d : V → ℝ) (D : Demand V) : Prop :=
  ∀ v : V, ∑ u : V, (D.val u v + D.val v u) ≤ d v

/-- Characterization of `d`-respecting demands. -/
theorem isRespecting_iff [Fintype V] (d : V → ℝ) (D : Demand V) :
    D.IsRespecting d ↔ ∀ v : V, ∑ u : V, (D.val u v + D.val v u) ≤ d v := by
  unfold IsRespecting; rfl

end Demand

/-- A fractional routing `R : 𝒫 → ℝ≥0` assigning nonnegative flow to every simple path in `G`
(Section 2.2, `main.tex:275`). -/
@[ext]
structure Routing (G : Digraph V) where
  /-- Flow weight on each simple path. -/
  val : SimplePath G → ℝ
  /-- Flow weights are nonnegative. -/
  nonneg : ∀ p, 0 ≤ val p

namespace Routing

/-- A routing `R` routes a demand `D` if the total weight of simple paths from `u` to `v` equals
`D(u, v)` for every pair `(u, v)` (Section 2.2, `main.tex:275`). -/
def Routes {G : Digraph V} (R : Routing G) (D : Demand V) : Prop :=
  ∀ u v : V,
    (∑ᶠ p : SimplePath G, @ite ℝ (p.start = u ∧ p.finish = v) (Classical.propDecidable _)
      (R.val p) 0) = D.val u v

/-- Characterization of `Routing.Routes`. -/
theorem routes_iff {G : Digraph V} (R : Routing G) (D : Demand V) :
    R.Routes D ↔ ∀ u v : V,
      (∑ᶠ p : SimplePath G, @ite ℝ (p.start = u ∧ p.finish = v) (Classical.propDecidable _)
        (R.val p) 0) = D.val u v := by
  unfold Routes; rfl

/-- A routing `R` has congestion `γ` in weighted digraph `G` if the total flow traversing any edge
`(u, v) ∈ E(G)` is at most `γ · c(u, v)` (Section 2.2 & 2.3). -/
def HasCongestion (G : WeightedDigraph V) (γ : ℝ) (R : Routing G.digraph) : Prop :=
  ∀ u v : V, G.digraph.Adj u v →
    (∑ᶠ p : SimplePath G.digraph,
      @ite ℝ ((u, v) ∈ pathArcs p.vertices) (Classical.propDecidable _) (R.val p) 0) ≤
      γ * (G.cap u v : ℝ)

/-- Characterization of `Routing.HasCongestion`. -/
theorem hasCongestion_iff (G : WeightedDigraph V) (γ : ℝ) (R : Routing G.digraph) :
    R.HasCongestion G γ ↔ ∀ u v : V, G.digraph.Adj u v →
      (∑ᶠ p : SimplePath G.digraph,
        @ite ℝ ((u, v) ∈ pathArcs p.vertices) (Classical.propDecidable _) (R.val p) 0) ≤
        γ * (G.cap u v : ℝ) := by
  unfold HasCongestion; rfl

end Routing

/-- Demand `D` can be routed in `G` with congestion `γ` (Section 2.2, `main.tex:275`). -/
def CanRoute (G : WeightedDigraph V) (D : Demand V) (γ : ℝ) : Prop :=
  ∃ R : Routing G.digraph, R.Routes D ∧ R.HasCongestion G γ

/-- Characterization of `CanRoute`. -/
theorem canRoute_iff (G : WeightedDigraph V) (D : Demand V) (γ : ℝ) :
    CanRoute G D γ ↔ ∃ R : Routing G.digraph, R.Routes D ∧ R.HasCongestion G γ := by
  unfold CanRoute; rfl

/-- Weak flow expansion (Section 2.2, `main.tex:277`): `E*` is `[G \ B]`-component-constrained
`φ`-expanding in `G` (`φ > 0`) if every `deg_{E*}`-respecting `[G \ B]`-component-constrained
demand can be routed in `G` with congestion `1 / φ`. -/
def IsFlowExpanding [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (E_star B : Finset (V × V)) (φ : ℝ) : Prop :=
  0 < φ ∧ ∀ D : Demand V,
    D.IsComponentConstrained G.digraph B →
    D.IsRespecting (fun v ↦ (G.deg E_star v : ℝ)) →
    CanRoute G D (1 / φ)

/-- Characterization of `IsFlowExpanding`. -/
theorem isFlowExpanding_iff [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (E_star B : Finset (V × V)) (φ : ℝ) :
    IsFlowExpanding G E_star B φ ↔
      0 < φ ∧ ∀ D : Demand V,
        D.IsComponentConstrained G.digraph B →
        D.IsRespecting (fun v ↦ (G.deg E_star v : ℝ)) →
        CanRoute G D (1 / φ) := by
  unfold IsFlowExpanding; rfl

/-- Expansion parameter `φ` of a flow-expanding edge set is strictly positive. -/
theorem IsFlowExpanding.phi_pos [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {E_star B : Finset (V × V)} {φ : ℝ} (hexp : IsFlowExpanding G E_star B φ) : 0 < φ :=
  hexp.1

/-- Any `deg_{E*}`-respecting `[G \ B]`-component-constrained demand routes with
congestion `1 / φ`. -/
theorem IsFlowExpanding.canRoute [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {E_star B : Finset (V × V)} {φ : ℝ} (hexp : IsFlowExpanding G E_star B φ)
    {D : Demand V} (hcc : D.IsComponentConstrained G.digraph B)
    (hresp : D.IsRespecting (fun v ↦ (G.deg E_star v : ℝ))) :
    CanRoute G D (1 / φ) :=
  hexp.2 D hcc hresp

/-- Deleting more cut edges preserves `[G \ B]`-component-constrained `φ`-expansion
(used in Theorem 3.4, `main.tex:352`). -/
theorem IsFlowExpanding.mono_cut [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {E_star B₁ B₂ : Finset (V × V)} {φ : ℝ} (hsub : B₂ ⊆ B₁)
    (hexp : IsFlowExpanding G E_star B₂ φ) :
    IsFlowExpanding G E_star B₁ φ :=
  ⟨hexp.1, fun D hcc hresp ↦ hexp.2 D (hcc.mono_edges hsub) hresp⟩

/-- Decreasing `φ` preserves `φ`-expansion (`0 < φ' ≤ φ`). -/
theorem IsFlowExpanding.mono_phi [Fintype V] [DecidableEq V] {G : WeightedDigraph V}
    {E_star B : Finset (V × V)} {φ φ' : ℝ} (hpos : 0 < φ') (hle : φ' ≤ φ)
    (hexp : IsFlowExpanding G E_star B φ) :
    IsFlowExpanding G E_star B φ' := by
  refine ⟨hpos, fun D hcc hresp ↦ ?_⟩
  obtain ⟨R, hroutes, hcong⟩ := hexp.2 D hcc hresp
  refine ⟨R, hroutes, fun u v hadj ↦ (hcong u v hadj).trans ?_⟩
  have hinv : 1 / φ ≤ 1 / φ' := one_div_le_one_div_of_le hpos hle
  exact mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)

/-! ### Weak Expander Hierarchy (Definition 3.1, `def:hier`) -/

/-- An `L`-level expander hierarchy `ℋ = {E_1, …, E_L}` of `G` covering `E(G)`
(Definition 3.1, `main.tex:306–309`). Index `i : Fin L` represents level `i + 1 ∈ {1, …, L}`. -/
@[ext]
structure ExpanderHierarchy [Fintype V] (G : WeightedDigraph V) (L : ℕ) where
  /-- Level-`i+1` edge set `E_{i+1} ⊆ E(G)`. -/
  level : Fin L → Finset (V × V)
  /-- Every level consists of edges of `G`. -/
  level_subset : ∀ i, level i ⊆ G.edgeFinset
  /-- The union of all levels covers `E(G)`. -/
  cover : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ level i

namespace ExpanderHierarchy

variable [Fintype V]

/-- Upper-level edges `E_{>i} = ⋃_{j > i} E_j` (where `i : ℕ` is 1-based, so `aboveEdges 0 = E(G)`
and `aboveEdges L = ∅`). -/
def aboveEdges [DecidableEq V] {G : WeightedDigraph V} {L : ℕ} (H : ExpanderHierarchy G L)
    (i : ℕ) : Finset (V × V) :=
  (Finset.univ.filter fun j : Fin L ↦ i < j.1 + 1).biUnion H.level

@[simp]
theorem mem_aboveEdges [DecidableEq V] {G : WeightedDigraph V} {L : ℕ} (H : ExpanderHierarchy G L)
    (i : ℕ) (e : V × V) :
    e ∈ H.aboveEdges i ↔ ∃ j : Fin L, i < j.1 + 1 ∧ e ∈ H.level j := by
  simp [aboveEdges]

/-- `E_{>0} = E(G)`. -/
theorem aboveEdges_zero [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) : H.aboveEdges 0 = G.edgeFinset := by
  ext e
  simp only [mem_aboveEdges]
  constructor
  · rintro ⟨j, _, hj⟩
    exact H.level_subset j hj
  · intro he
    obtain ⟨j, hj⟩ := H.cover e he
    exact ⟨j, Nat.succ_pos j.1, hj⟩

/-- `E_{>L} = ∅`. -/
theorem aboveEdges_top [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) : H.aboveEdges L = ∅ := by
  ext e
  simp only [mem_aboveEdges, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro j hlt
  omega

/-- `E_{>j} ⊆ E_{>i}` whenever `i ≤ j`. -/
theorem aboveEdges_subset_of_le [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) {i j : ℕ} (hij : i ≤ j) :
    H.aboveEdges j ⊆ H.aboveEdges i := by
  intro e he
  obtain ⟨k, hk, hek⟩ := (H.mem_aboveEdges j e).mp he
  exact (H.mem_aboveEdges i e).mpr ⟨k, lt_of_le_of_lt hij hk, hek⟩

/-- `E_{>i-1} = E_i ∪ E_{>i}` for every `1 ≤ i ≤ L` (indexed by `k : Fin L` with `i = k.1 + 1`). -/
theorem aboveEdges_eq_level_union [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) (k : Fin L) :
    H.aboveEdges k.1 = H.level k ∪ H.aboveEdges (k.1 + 1) := by
  ext e
  simp only [mem_aboveEdges, Finset.mem_union]
  constructor
  · rintro ⟨j, hj, hej⟩
    by_cases hjk : j.1 = k.1
    · left
      have : j = k := Fin.ext hjk
      exact this ▸ hej
    · right
      exact ⟨j, by omega, hej⟩
  · rintro (hek | ⟨j, hj, hej⟩)
    · exact ⟨k, Nat.lt_succ_self k.1, hek⟩
    · exact ⟨j, by omega, hej⟩

/-- Every `E_{>i}` is a subset of `E(G)`. -/
theorem aboveEdges_subset_edgeFinset [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) (i : ℕ) : H.aboveEdges i ⊆ G.edgeFinset := by
  rw [← H.aboveEdges_zero]
  exact H.aboveEdges_subset_of_le (Nat.zero_le i)

/-- A hierarchy `ℋ` is `φ`-expanding if every level `E_i` is `[G \ E_{>i}]`-component-constrained
`φ`-expanding in `G` (Definition 3.1, `main.tex:308`). -/
def IsExpanding [DecidableEq V] {G : WeightedDigraph V} {L : ℕ} (H : ExpanderHierarchy G L)
    (φ : ℝ) : Prop :=
  0 < φ ∧ ∀ i : Fin L, IsFlowExpanding G (H.level i) (H.aboveEdges (i.1 + 1)) φ

/-- Characterization of `ExpanderHierarchy.IsExpanding`. -/
theorem isExpanding_iff [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) (φ : ℝ) :
    H.IsExpanding φ ↔
      0 < φ ∧ ∀ i : Fin L, IsFlowExpanding G (H.level i) (H.aboveEdges (i.1 + 1)) φ := by
  unfold IsExpanding; rfl

/-- Positive expansion parameter of an expanding hierarchy. -/
theorem IsExpanding.phi_pos [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    {H : ExpanderHierarchy G L} {φ : ℝ} (hexp : H.IsExpanding φ) : 0 < φ := hexp.1

/-- Flow expansion at level `i` of an expanding hierarchy. -/
theorem IsExpanding.level_expanding [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    {H : ExpanderHierarchy G L} {φ : ℝ} (hexp : H.IsExpanding φ) (i : Fin L) :
    IsFlowExpanding G (H.level i) (H.aboveEdges (i.1 + 1)) φ := hexp.2 i

/-- Decreasing `φ` preserves `IsExpanding`. -/
theorem IsExpanding.mono_phi [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    {H : ExpanderHierarchy G L} {φ φ' : ℝ} (hpos : 0 < φ') (hle : φ' ≤ φ)
    (hexp : H.IsExpanding φ) : H.IsExpanding φ' :=
  ⟨hpos, fun i ↦ (hexp.2 i).mono_phi hpos hle⟩

/-- Level-`i` SCC of `v`: the unique SCC in `[G \ E_{>i}]` containing `v` (`C_{i, v}`). -/
noncomputable def levelSCC [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) (i : ℕ) (v : V) : Finset V :=
  sccOf (deleteEdges G.digraph (H.aboveEdges i)) v

/-- Formula for `levelSCC` via `sccOf` and `deleteEdges`. -/
theorem levelSCC_eq [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) (i : ℕ) (v : V) :
    H.levelSCC i v = sccOf (deleteEdges G.digraph (H.aboveEdges i)) v := by
  unfold levelSCC; rfl

/-- Laminarity across hierarchy levels: `C_{i, v} ⊆ C_{j, v}` whenever `i ≤ j`. -/
theorem levelSCC_subset_of_le [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) {i j : ℕ} (hij : i ≤ j) (v : V) :
    H.levelSCC i v ⊆ H.levelSCC j v :=
  sccOf_deleteEdges_subset_of_subset G.digraph (H.aboveEdges_subset_of_le hij) v

/-- At level `0`, every SCC is a singleton `{v}` (`main.tex:376,515`). -/
theorem levelSCC_zero [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) (v : V) : H.levelSCC 0 v = {v} := by
  unfold levelSCC
  rw [H.aboveEdges_zero]
  exact sccOf_deleteEdges_edgeFinset G v

/-- At level `L`, the SCCs are those of `G` itself (`G \ E_{>L} = G`). -/
theorem levelSCC_top [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) (v : V) : H.levelSCC L v = sccOf G.digraph v := by
  unfold levelSCC
  rw [H.aboveEdges_top, deleteEdges_empty]

/-- If `s` has no incoming edges in `G`, then `C_{i, s} = {s}` at every level `i`. -/
theorem levelSCC_source_eq_singleton [DecidableEq V] {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) {s : V} (hs : ∀ u, ¬ G.digraph.Adj u s) (i : ℕ) :
    H.levelSCC i s = {s} :=
  sccOf_eq_singleton_of_no_inEdges _ fun u h ↦ hs u h.1

end ExpanderHierarchy

end FlowExpansion

end Papers.arxiv_2512_05300
