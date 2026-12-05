module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Lienkamp, Mike Hewitt, Axel
   Parmentier, Maximilian Schiffer, "Operational route planning under uncertainty for Demand
   Adaptive Systems", arXiv:2503.07812, https://arxiv.org/abs/2503.07812. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.WithBot
public import PaperLib.Combinatorics.Digraph.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Demand Adaptive Systems: Network, Requests, and Full-Information MILP

Core mathematical structures and mixed-integer linear programming formulations for the Demand
Adaptive Systems (DAS) operational route planning problem from Lienkamp, Hewitt, Parmentier,
and Schiffer, *Operational route planning under uncertainty for Demand Adaptive Systems*
(`arXiv:2503.07812`, Section 3.1 and Section 4.1.1).

## Main declarations

- `Papers.arxiv_2503_07812.DASNetwork`: Segmented directed graph `G = ⨆ h, G_h` on Mathlib's
  `Digraph V`, compulsory stops `f_1, ..., f_{n+1}` with time windows `[a_h, b_h]`, mutually
  disjoint optional stop sets `F_h`, and positive arc travel costs and travel times.
- `Papers.arxiv_2503_07812.DASRequest`: Passenger request `r = ⟨s(r), d(r)⟩` with positive
  utility `u(r) > 0` and segment precedence between optional on- and off-boarding stops.
- `Papers.arxiv_2503_07812.RouteFeasible`: Feasibility of binary arc variables `x` and
  compulsory-stop departure times `t` under flow conservation (1d), arrival-time recursion
  (1e), time windows (1f), and subtour elimination (1g).
- `Papers.arxiv_2503_07812.FullInfoFeasible` and `Papers.arxiv_2503_07812.fullInfoOptVal`:
  The full-information MILP (Problem 1) and its optimal value in `WithBot ℝ`.
- `Papers.arxiv_2503_07812.SubproblemFeasible` and
  `Papers.arxiv_2503_07812.SubproblemFeasibleCompiled`: Repaired (with subtour elimination)
  and literal compiled (omitting subtour elimination) formulations of Problem (8).
- `Papers.arxiv_2503_07812.exists_compulsoryTimes_iff`: Exact earliest-arrival characterization
  of time-window feasibility for a route vector `x`.
- `Papers.arxiv_2503_07812.exists_fullInfo_optimal`: Existence of an optimal solution whenever
  the full-information MILP is feasible.
-/

namespace Papers.arxiv_2503_07812

open scoped BigOperators

public section

/-- A Demand Adaptive System (DAS) network with `n` segments connecting `n + 1` compulsory stops
`f_1, ..., f_{n+1}` and mutually disjoint optional stop sets `F_h` (Section 3.1). -/
structure DASNetwork (V : Type*) [Fintype V] (n : ℕ) where
  /-- Compulsory stops `f_1, ..., f_{n+1}` as an injection `Fin (n + 1) ↪ V`. -/
  compStop : Fin (n + 1) ↪ V
  /-- Earliest departure times `a_h` at compulsory stops `f_h`. -/
  earliest : Fin (n + 1) → ℝ
  /-- Latest departure times `b_h` at compulsory stops `f_h`. -/
  latest : Fin (n + 1) → ℝ
  /-- Nonempty time windows `a_h ≤ b_h` at every compulsory stop. -/
  timeWindow_le : ∀ h : Fin (n + 1), earliest h ≤ latest h
  /-- Optional stops `F_h` assigned to segment `h`. -/
  optStops : Fin n → Finset V
  /-- Optional stop sets `F_h` are mutually disjoint across distinct segments. -/
  optStops_pairwise_disjoint :
    ∀ h₁ h₂ : Fin n, h₁ ≠ h₂ → Disjoint (optStops h₁) (optStops h₂)
  /-- Optional stops are disjoint from all compulsory stops. -/
  optStops_disjoint_comp : ∀ (h : Fin n) (k : Fin (n + 1)), compStop k ∉ optStops h
  /-- Segment directed graphs `G_h = (N_h, A_h)` on canonical Mathlib `Digraph V`. -/
  segGraph : Fin n → Digraph V
  /-- Segment directed graphs have no self-loops. -/
  segGraph_loopless : ∀ h : Fin n, (segGraph h).IsLoopless
  /-- Every arc in segment `h` leaves `f_h` or an optional stop in `F_h`. -/
  segGraph_adj_src :
    ∀ (h : Fin n) (u v : V), (segGraph h).Adj u v → u = compStop h.castSucc ∨ u ∈ optStops h
  /-- Every arc in segment `h` enters an optional stop in `F_h` or `f_{h+1}`. -/
  segGraph_adj_dst :
    ∀ (h : Fin n) (u v : V), (segGraph h).Adj u v → v ∈ optStops h ∨ v = compStop h.succ
  /-- Arc travel costs `c_{ij}`. -/
  cost : V → V → ℝ
  /-- Arc travel times `τ_{ij}` (including service time at `i`). -/
  travelTime : V → V → ℝ
  /-- Travel costs are strictly positive on all segment arcs. -/
  cost_pos : ∀ (h : Fin n) (u v : V), (segGraph h).Adj u v → 0 < cost u v
  /-- Travel times are strictly positive on all segment arcs. -/
  travelTime_pos : ∀ (h : Fin n) (u v : V), (segGraph h).Adj u v → 0 < travelTime u v

namespace DASNetwork

variable {V : Type*} [Fintype V] {n : ℕ}

/-- The full directed graph `G = ⋃_h G_h` of the DAS network. -/
noncomputable def graph (N : DASNetwork V n) : Digraph V :=
  ⨆ h : Fin n, N.segGraph h

lemma graph_def (N : DASNetwork V n) : N.graph = ⨆ h : Fin n, N.segGraph h := by rfl

@[simp] lemma graph_adj_iff (N : DASNetwork V n) (u v : V) :
    N.graph.Adj u v ↔ ∃ h : Fin n, (N.segGraph h).Adj u v := by
  simp [graph]

/-- The node set `N_h = F_h ∪ {f_h, f_{h+1}}` of segment `h`. -/
noncomputable def segNodes (N : DASNetwork V n) (h : Fin n) : Finset V := by
  classical
  exact N.optStops h ∪ {N.compStop h.castSucc, N.compStop h.succ}

@[simp] lemma mem_segNodes_iff (N : DASNetwork V n) (h : Fin n) (v : V) :
    v ∈ N.segNodes h ↔
      v ∈ N.optStops h ∨ v = N.compStop h.castSucc ∨ v = N.compStop h.succ := by
  classical
  simp only [segNodes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

/-- The set `H = {f_1, ..., f_{n+1}}` of all compulsory stops. -/
noncomputable def compStops (N : DASNetwork V n) : Finset V := by
  classical
  exact Finset.univ.image N.compStop

@[simp] lemma mem_compStops_iff (N : DASNetwork V n) (v : V) :
    v ∈ N.compStops ↔ ∃ k : Fin (n + 1), N.compStop k = v := by
  classical
  simp [compStops]

/-- The set `N = ⋃_h N_h` of all stops belonging to the network (compulsory or optional). -/
noncomputable def allNodes (N : DASNetwork V n) : Finset V := by
  classical
  exact N.compStops ∪ Finset.univ.biUnion N.optStops

@[simp] lemma mem_allNodes_iff (N : DASNetwork V n) (v : V) :
    v ∈ N.allNodes ↔ (∃ k : Fin (n + 1), N.compStop k = v) ∨ ∃ h : Fin n, v ∈ N.optStops h := by
  classical
  simp [allNodes, compStops]

/-- Every node of segment `h` belongs to `N.allNodes`. -/
lemma segNodes_subset_allNodes (N : DASNetwork V n) (h : Fin n) :
    N.segNodes h ⊆ N.allNodes := by
  intro v hv
  rw [mem_segNodes_iff] at hv
  rw [mem_allNodes_iff]
  rcases hv with hv | rfl | rfl
  · exact Or.inr ⟨h, hv⟩
  · exact Or.inl ⟨h.castSucc, rfl⟩
  · exact Or.inl ⟨h.succ, rfl⟩

/-- The finite set of directed arcs `A_h` in segment `h`. -/
noncomputable def segArcs (N : DASNetwork V n) (h : Fin n) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => (N.segGraph h).Adj e.1 e.2

@[simp] lemma mem_segArcs_iff (N : DASNetwork V n) (h : Fin n) (e : V × V) :
    e ∈ N.segArcs h ↔ (N.segGraph h).Adj e.1 e.2 := by
  classical
  simp [segArcs]

/-- Arcs of segment `h` with both endpoints in `Q`. -/
noncomputable def segArcsIn (N : DASNetwork V n) (h : Fin n) (Q : Finset V) : Finset (V × V) := by
  classical
  exact (N.segArcs h).filter fun e => e.1 ∈ Q ∧ e.2 ∈ Q

@[simp] lemma mem_segArcsIn_iff (N : DASNetwork V n) (h : Fin n) (Q : Finset V) (e : V × V) :
    e ∈ N.segArcsIn h Q ↔ (N.segGraph h).Adj e.1 e.2 ∧ e.1 ∈ Q ∧ e.2 ∈ Q := by
  classical
  simp [segArcsIn]

/-- The finite set of all directed arcs `A = ⋃_h A_h` of the network. -/
noncomputable def arcs (N : DASNetwork V n) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => N.graph.Adj e.1 e.2

@[simp] lemma mem_arcs_iff (N : DASNetwork V n) (e : V × V) :
    e ∈ N.arcs ↔ N.graph.Adj e.1 e.2 := by
  classical
  simp [arcs]

/-- Out-neighbors `N^+(i)` of node `i` in `G`. -/
noncomputable def outNeighbors (N : DASNetwork V n) (i : V) : Finset V := by
  classical
  exact Finset.univ.filter fun j => N.graph.Adj i j

@[simp] lemma mem_outNeighbors_iff (N : DASNetwork V n) (i j : V) :
    j ∈ N.outNeighbors i ↔ N.graph.Adj i j := by
  classical
  simp [outNeighbors]

/-- In-neighbors `N^-(i)` of node `i` in `G`. -/
noncomputable def inNeighbors (N : DASNetwork V n) (i : V) : Finset V := by
  classical
  exact Finset.univ.filter fun j => N.graph.Adj j i

@[simp] lemma mem_inNeighbors_iff (N : DASNetwork V n) (i j : V) :
    j ∈ N.inNeighbors i ↔ N.graph.Adj j i := by
  classical
  simp [inNeighbors]

/-- Distinct segments have disjoint arc sets `A_{h₁} ∩ A_{h₂} = ∅`. -/
theorem segGraph_adj_unique (N : DASNetwork V n) {h₁ h₂ : Fin n} {u v : V}
    (hadj₁ : (N.segGraph h₁).Adj u v) (hadj₂ : (N.segGraph h₂).Adj u v) : h₁ = h₂ := by
  by_contra hne
  rcases N.segGraph_adj_src h₁ u v hadj₁ with rfl | hu₁
  · rcases N.segGraph_adj_src h₂ _ v hadj₂ with heq | hu₂
    · exact hne (Fin.castSucc_inj.mp (N.compStop.injective heq))
    · exact N.optStops_disjoint_comp h₂ h₁.castSucc hu₂
  · rcases N.segGraph_adj_src h₂ u v hadj₂ with rfl | hu₂
    · exact N.optStops_disjoint_comp h₁ h₂.castSucc hu₁
    · exact Finset.disjoint_left.mp (N.optStops_pairwise_disjoint h₁ h₂ hne) hu₁ hu₂

/-- Distinct segments have disjoint finite arc sets. -/
theorem segArcs_pairwise_disjoint (N : DASNetwork V n) {h₁ h₂ : Fin n} (hne : h₁ ≠ h₂) :
    Disjoint (N.segArcs h₁) (N.segArcs h₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_segArcs_iff] at he₁ he₂
  exact hne (N.segGraph_adj_unique he₁ he₂)

/-- The full arc set is the disjoint union of segment arc sets. -/
theorem arcs_eq_biUnion_segArcs [DecidableEq V] (N : DASNetwork V n) :
    N.arcs = Finset.univ.biUnion N.segArcs := by
  ext e
  simp

/-- The full graph `G` is loopless. -/
theorem graph_loopless (N : DASNetwork V n) : N.graph.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v hv
  rw [graph_adj_iff] at hv
  rcases hv with ⟨h, hadj⟩
  exact (N.segGraph_loopless h).not_adj_self v hadj

/-- Every arc of `G` has strictly positive cost. -/
theorem graph_cost_pos (N : DASNetwork V n) {u v : V} (huv : N.graph.Adj u v) :
    0 < N.cost u v := by
  rw [graph_adj_iff] at huv
  rcases huv with ⟨h, hadj⟩
  exact N.cost_pos h u v hadj

/-- Every arc of `G` has strictly positive travel time. -/
theorem graph_travelTime_pos (N : DASNetwork V n) {u v : V} (huv : N.graph.Adj u v) :
    0 < N.travelTime u v := by
  rw [graph_adj_iff] at huv
  rcases huv with ⟨h, hadj⟩
  exact N.travelTime_pos h u v hadj

/-- For nodes `u, v ∈ N_h`, adjacency in the full graph `G` coincides with adjacency in `G_h`. -/
theorem graph_adj_iff_segGraph_of_mem_segNodes (N : DASNetwork V n) {h : Fin n} {u v : V}
    (hu : u ∈ N.segNodes h) (hv : v ∈ N.segNodes h) :
    N.graph.Adj u v ↔ (N.segGraph h).Adj u v := by
  constructor
  · intro hadj
    rw [graph_adj_iff] at hadj
    rcases hadj with ⟨h', hadj'⟩
    have hh : h' = h := by
      rcases N.segGraph_adj_src h' u v hadj' with rfl | hu'
      · rw [mem_segNodes_iff] at hu
        rcases hu with hu_opt | hu_eq | hu_eq
        · exact False.elim (N.optStops_disjoint_comp h h'.castSucc hu_opt)
        · exact Fin.castSucc_inj.mp (N.compStop.injective hu_eq)
        · have hsucc : h'.castSucc = h.succ := N.compStop.injective hu_eq
          rcases N.segGraph_adj_dst h' _ v hadj' with hv' | rfl
          · rw [mem_segNodes_iff] at hv
            rcases hv with hv_opt | hv_eq | hv_eq
            · have hne : h' ≠ h := by
                intro heq
                subst heq
                have hv0 := congrArg Fin.val hsucc
                simp only [Fin.val_castSucc, Fin.val_succ] at hv0
                omega
              exact False.elim
                (Finset.disjoint_left.mp (N.optStops_pairwise_disjoint h' h hne) hv' hv_opt)
            · exact False.elim (N.optStops_disjoint_comp h' h.castSucc (hv_eq ▸ hv'))
            · exact False.elim (N.optStops_disjoint_comp h' h.succ (hv_eq ▸ hv'))
          · rw [mem_segNodes_iff] at hv
            rcases hv with hv_opt | hv_eq | hv_eq
            · exact False.elim (N.optStops_disjoint_comp h h'.succ hv_opt)
            · have hlt : h'.succ.val = h.castSucc.val :=
                congrArg Fin.val (N.compStop.injective hv_eq)
              have hlt' : h'.castSucc.val = h.succ.val := congrArg Fin.val hsucc
              simp only [Fin.val_succ, Fin.val_castSucc] at hlt hlt'
              omega
            · have hlt : h'.succ.val = h.succ.val :=
                congrArg Fin.val (N.compStop.injective hv_eq)
              have hlt' : h'.castSucc.val = h.succ.val := congrArg Fin.val hsucc
              simp only [Fin.val_succ, Fin.val_castSucc] at hlt hlt'
              omega
      · rw [mem_segNodes_iff] at hu
        rcases hu with hu_opt | hu_eq | hu_eq
        · by_contra hne
          exact Finset.disjoint_left.mp (N.optStops_pairwise_disjoint h' h hne) hu' hu_opt
        · exact False.elim (N.optStops_disjoint_comp h' h.castSucc (hu_eq ▸ hu'))
        · exact False.elim (N.optStops_disjoint_comp h' h.succ (hu_eq ▸ hu'))
    rwa [hh] at hadj'
  · intro hadj
    rw [graph_adj_iff]
    exact ⟨h, hadj⟩

/-- Flow demand `d_i`: `1` at `f_1`, `-1` at `f_{n+1}` (when `n > 0`), and `0` otherwise
(Section 3.1). -/
noncomputable def flowDemand (N : DASNetwork V n) (i : V) : ℝ := by
  classical
  exact if i = N.compStop 0 then
    if (0 : Fin (n + 1)) = Fin.last n then 0 else 1
  else if i = N.compStop (Fin.last n) then -1
  else 0

/-- When `n > 0`, `d_{f_1} = 1`. -/
@[simp] lemma flowDemand_first (N : DASNetwork V n) [NeZero n] :
    N.flowDemand (N.compStop 0) = 1 := by
  classical
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    exact NeZero.ne n hv.symm
  simp [flowDemand, hne]

/-- When `n > 0`, `d_{f_{n+1}} = -1`. -/
@[simp] lemma flowDemand_last (N : DASNetwork V n) [NeZero n] :
    N.flowDemand (N.compStop (Fin.last n)) = -1 := by
  classical
  have hne : (Fin.last n : Fin (n + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    exact NeZero.ne n hv
  have hneV : N.compStop (Fin.last n) ≠ N.compStop 0 := fun h => hne (N.compStop.injective h)
  simp [flowDemand, hneV]

/-- At any node other than `f_1` and `f_{n+1}`, `d_i = 0`. -/
lemma flowDemand_other (N : DASNetwork V n) {i : V}
    (h0 : i ≠ N.compStop 0) (hlast : i ≠ N.compStop (Fin.last n)) :
    N.flowDemand i = 0 := by
  classical
  simp [flowDemand, h0, hlast]

end DASNetwork

/-- A passenger request `r = ⟨s(r), d(r)⟩` with positive utility `u(r) > 0` and segment
precedence `h(n_1) < h(n_2)` for optional on- and off-boarding stops (Section 3.1). -/
@[ext]
structure DASRequest {V : Type*} [Fintype V] {n : ℕ} (N : DASNetwork V n) where
  /-- Set `s(r)` of admissible on-boarding stops. -/
  originStops : Finset V
  /-- Set `d(r)` of admissible off-boarding stops. -/
  destStops : Finset V
  /-- All on-boarding stops belong to the network. -/
  originStops_subset : originStops ⊆ N.allNodes
  /-- All off-boarding stops belong to the network. -/
  destStops_subset : destStops ⊆ N.allNodes
  /-- Positive utility `u(r) > 0` earned when the request is served. -/
  utility : ℝ
  /-- Utility is strictly positive. -/
  utility_pos : 0 < utility
  /-- Optional on-boarding stops precede optional off-boarding stops strictly across segments. -/
  optional_precedence :
    ∀ (h₁ h₂ : Fin n) (v₁ v₂ : V),
      v₁ ∈ originStops → v₁ ∈ N.optStops h₁ →
      v₂ ∈ destStops → v₂ ∈ N.optStops h₂ → h₁ < h₂

section MILPConstraints

variable {V : Type*} [Fintype V] {n : ℕ} {R : Type*}

/-- Binary integrality constraint `x_{ij} ∈ {0, 1}` for all arcs `(i, j) ∈ A` (1i). -/
def IsBinaryArcVar (N : DASNetwork V n) (x : V → V → ℝ) : Prop :=
  ∀ e ∈ N.arcs, x e.1 e.2 = 0 ∨ x e.1 e.2 = 1

lemma isBinaryArcVar_def (N : DASNetwork V n) (x : V → V → ℝ) :
    IsBinaryArcVar N x = ∀ e ∈ N.arcs, x e.1 e.2 = 0 ∨ x e.1 e.2 = 1 := by rfl

@[simp] lemma isBinaryArcVar_iff (N : DASNetwork V n) (x : V → V → ℝ) :
    IsBinaryArcVar N x ↔ ∀ e ∈ N.arcs, x e.1 e.2 = 0 ∨ x e.1 e.2 = 1 := by
  exact Iff.rfl

/-- Binary arc variables are nonnegative on all arcs. -/
lemma IsBinaryArcVar.nonneg {N : DASNetwork V n} {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) {i j : V} (hij : N.graph.Adj i j) : 0 ≤ x i j := by
  rcases hx (i, j) ((N.mem_arcs_iff (i, j)).mpr hij) with h0 | h1 <;> linarith

/-- Binary integrality constraint `y_r ∈ {0, 1}` for all requests `r ∈ reqs` (1h). -/
def IsBinaryReqVar (reqs : Finset R) (y : R → ℝ) : Prop :=
  ∀ r ∈ reqs, y r = 0 ∨ y r = 1

lemma isBinaryReqVar_def (reqs : Finset R) (y : R → ℝ) :
    IsBinaryReqVar reqs y = ∀ r ∈ reqs, y r = 0 ∨ y r = 1 := by rfl

@[simp] lemma isBinaryReqVar_iff (reqs : Finset R) (y : R → ℝ) :
    IsBinaryReqVar reqs y ↔ ∀ r ∈ reqs, y r = 0 ∨ y r = 1 := by
  exact Iff.rfl

/-- Flow conservation constraint (1d):
`∑_{j ∈ N^+(i)} x_{ij} - ∑_{j ∈ N^-(i)} x_{ji} = d_i` for all `i ∈ N`. -/
def FlowConservation (N : DASNetwork V n) (x : V → V → ℝ) : Prop :=
  ∀ i ∈ N.allNodes,
    (∑ j ∈ N.outNeighbors i, x i j) - (∑ j ∈ N.inNeighbors i, x j i) = N.flowDemand i

lemma flowConservation_def (N : DASNetwork V n) (x : V → V → ℝ) :
    FlowConservation N x =
      ∀ i ∈ N.allNodes,
        (∑ j ∈ N.outNeighbors i, x i j) - (∑ j ∈ N.inNeighbors i, x j i) = N.flowDemand i := by
  rfl

@[simp] lemma flowConservation_iff (N : DASNetwork V n) (x : V → V → ℝ) :
    FlowConservation N x ↔
      ∀ i ∈ N.allNodes,
        (∑ j ∈ N.outNeighbors i, x i j) - (∑ j ∈ N.inNeighbors i, x j i) = N.flowDemand i := by
  exact Iff.rfl

/-- Segment travel duration `∑_{(i,j) ∈ A_h} τ_{ij} x_{ij}` on segment `h`. -/
noncomputable def segDuration (N : DASNetwork V n) (x : V → V → ℝ) (h : Fin n) : ℝ :=
  ∑ e ∈ N.segArcs h, N.travelTime e.1 e.2 * x e.1 e.2

lemma segDuration_def (N : DASNetwork V n) (x : V → V → ℝ) (h : Fin n) :
    segDuration N x h = ∑ e ∈ N.segArcs h, N.travelTime e.1 e.2 * x e.1 e.2 := by rfl

/-- Departure-time recursion (1e) and compulsory time-window constraints (1f). -/
def CompulsoryTimes (N : DASNetwork V n) (x : V → V → ℝ) (t : Fin (n + 1) → ℝ) : Prop :=
  (∀ h : Fin n, t h.castSucc + segDuration N x h ≤ t h.succ) ∧
  (∀ h : Fin (n + 1), N.earliest h ≤ t h ∧ t h ≤ N.latest h)

lemma compulsoryTimes_def (N : DASNetwork V n) (x : V → V → ℝ) (t : Fin (n + 1) → ℝ) :
    CompulsoryTimes N x t =
      ((∀ h : Fin n, t h.castSucc + segDuration N x h ≤ t h.succ) ∧
        (∀ h : Fin (n + 1), N.earliest h ≤ t h ∧ t h ≤ N.latest h)) := by rfl

@[simp] lemma compulsoryTimes_iff (N : DASNetwork V n) (x : V → V → ℝ) (t : Fin (n + 1) → ℝ) :
    CompulsoryTimes N x t ↔
      (∀ h : Fin n, t h.castSucc + segDuration N x h ≤ t h.succ) ∧
      (∀ h : Fin (n + 1), N.earliest h ≤ t h ∧ t h ≤ N.latest h) := by
  exact Iff.rfl

/-- Earliest feasible departure time at compulsory stop `k` given segment durations. -/
noncomputable def earliestArrival (N : DASNetwork V n) (x : V → V → ℝ) : Fin (n + 1) → ℝ :=
  Fin.induction (N.earliest 0)
    (fun h prev => max (N.earliest h.succ) (prev + segDuration N x h))

@[simp] lemma earliestArrival_zero (N : DASNetwork V n) (x : V → V → ℝ) :
    earliestArrival N x 0 = N.earliest 0 := by
  simp [earliestArrival]

@[simp] lemma earliestArrival_succ (N : DASNetwork V n) (x : V → V → ℝ) (h : Fin n) :
    earliestArrival N x h.succ =
      max (N.earliest h.succ) (earliestArrival N x h.castSucc + segDuration N x h) := by
  simp [earliestArrival]

/-- Every compulsory-stop time schedule `t` is pointwise bounded below by `earliestArrival`. -/
theorem earliestArrival_le_of_compulsoryTimes {N : DASNetwork V n} {x : V → V → ℝ}
    {t : Fin (n + 1) → ℝ} (ht : CompulsoryTimes N x t) (k : Fin (n + 1)) :
    earliestArrival N x k ≤ t k := by
  induction k using Fin.induction with
  | zero =>
    rw [earliestArrival_zero]
    exact (ht.2 0).1
  | succ h ih =>
    rw [earliestArrival_succ]
    exact max_le (ht.2 h.succ).1 (by linarith [ht.1 h])

/-- Exact characterization of time-window feasibility: there exists a schedule `t` satisfying
(1e)–(1f) if and only if the earliest-arrival recursion stays within `[a_k, b_k]` at every
compulsory stop `k`. -/
theorem exists_compulsoryTimes_iff (N : DASNetwork V n) (x : V → V → ℝ) :
    (∃ t : Fin (n + 1) → ℝ, CompulsoryTimes N x t) ↔
      ∀ k : Fin (n + 1), earliestArrival N x k ≤ N.latest k := by
  constructor
  · rintro ⟨t, ht⟩ k
    exact (earliestArrival_le_of_compulsoryTimes ht k).trans (ht.2 k).2
  · intro hle
    refine ⟨earliestArrival N x, ?_, ?_⟩
    · intro h
      rw [earliestArrival_succ]
      exact le_max_right _ _
    · intro k
      refine ⟨?_, hle k⟩
      cases k using Fin.cases with
      | zero =>
        rw [earliestArrival_zero]
      | succ h =>
        rw [earliestArrival_succ]
        exact le_max_left _ _

/-- Subtour elimination constraints (1g): for every segment `h` and every subset `Q ⊆ N_h` with
`|Q| ≥ 2`, the total arc flow inside `Q` in segment `h` is at most `|Q| - 1`. -/
def SubtourElim (N : DASNetwork V n) (x : V → V → ℝ) : Prop :=
  ∀ (h : Fin n) (Q : Finset V), Q ⊆ N.segNodes h → 2 ≤ Q.card →
    ∑ e ∈ N.segArcsIn h Q, x e.1 e.2 ≤ (Q.card : ℝ) - 1

lemma subtourElim_def (N : DASNetwork V n) (x : V → V → ℝ) :
    SubtourElim N x =
      ∀ (h : Fin n) (Q : Finset V), Q ⊆ N.segNodes h → 2 ≤ Q.card →
        ∑ e ∈ N.segArcsIn h Q, x e.1 e.2 ≤ (Q.card : ℝ) - 1 := by rfl

@[simp] lemma subtourElim_iff (N : DASNetwork V n) (x : V → V → ℝ) :
    SubtourElim N x ↔
      ∀ (h : Fin n) (Q : Finset V), Q ⊆ N.segNodes h → 2 ≤ Q.card →
        ∑ e ∈ N.segArcsIn h Q, x e.1 e.2 ≤ (Q.card : ℝ) - 1 := by
  exact Iff.rfl

/-- Equivalence of `∑ e ∈ N.segArcsIn h Q, x e.1 e.2` with the paper's explicit double sum
`∑_{i ∈ Q} ∑_{j ∈ Q, j ≠ i} x_{ij}` restricted to arcs of `G_h`. -/
theorem sum_segArcsIn_eq_double_sum [DecidableEq V] (N : DASNetwork V n) (h : Fin n)
    [DecidableRel (N.segGraph h).Adj] (Q : Finset V) (x : V → V → ℝ) :
    ∑ e ∈ N.segArcsIn h Q, x e.1 e.2 =
      ∑ i ∈ Q, ∑ j ∈ Q.erase i, if (N.segGraph h).Adj i j then x i j else 0 := by
  have h1 :
      ∑ e ∈ N.segArcsIn h Q, x e.1 e.2 =
        ∑ e ∈ Q ×ˢ Q, if (N.segGraph h).Adj e.1 e.2 then x e.1 e.2 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ⟨u, v⟩
    simp only [DASNetwork.mem_segArcsIn_iff, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [h1, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.add_sum_erase Q _ hi]
  have hloop : ¬ (N.segGraph h).Adj i i := (N.segGraph_loopless h).not_adj_self i
  simp [hloop]

/-- A feasible DAS route `(x, t)` satisfying binary arc integrality (1i), flow conservation (1d),
time windows (1e)–(1f), and subtour elimination (1g). -/
def RouteFeasible (N : DASNetwork V n) (x : V → V → ℝ) (t : Fin (n + 1) → ℝ) : Prop :=
  IsBinaryArcVar N x ∧ FlowConservation N x ∧ CompulsoryTimes N x t ∧ SubtourElim N x

lemma routeFeasible_def (N : DASNetwork V n) (x : V → V → ℝ) (t : Fin (n + 1) → ℝ) :
    RouteFeasible N x t =
      (IsBinaryArcVar N x ∧ FlowConservation N x ∧ CompulsoryTimes N x t ∧ SubtourElim N x) := by
  rfl

@[simp] lemma routeFeasible_iff (N : DASNetwork V n) (x : V → V → ℝ) (t : Fin (n + 1) → ℝ) :
    RouteFeasible N x t ↔
      IsBinaryArcVar N x ∧ FlowConservation N x ∧ CompulsoryTimes N x t ∧ SubtourElim N x := by
  exact Iff.rfl

/-- Relaxed route feasibility omitting subtour elimination (1g), matching the literal compiled
formulation of Problem (8) (`contents/methodology.tex:147`). -/
def RouteFeasibleNoSubtour (N : DASNetwork V n) (x : V → V → ℝ) (t : Fin (n + 1) → ℝ) : Prop :=
  IsBinaryArcVar N x ∧ FlowConservation N x ∧ CompulsoryTimes N x t

lemma routeFeasibleNoSubtour_def (N : DASNetwork V n) (x : V → V → ℝ) (t : Fin (n + 1) → ℝ) :
    RouteFeasibleNoSubtour N x t =
      (IsBinaryArcVar N x ∧ FlowConservation N x ∧ CompulsoryTimes N x t) := by rfl

@[simp] lemma routeFeasibleNoSubtour_iff (N : DASNetwork V n) (x : V → V → ℝ)
    (t : Fin (n + 1) → ℝ) :
    RouteFeasibleNoSubtour N x t ↔
      IsBinaryArcVar N x ∧ FlowConservation N x ∧ CompulsoryTimes N x t := by
  exact Iff.rfl

/-- Total outgoing arc flow from on-boarding stops `s(r)` of request `r` (RHS of 1b):
`∑_{i ∈ N} ∑_{j ∈ N^+(i)} δ_{s(r)}^i x_{ij} = ∑_{i ∈ s(r)} ∑_{j ∈ N^+(i)} x_{ij}`. -/
noncomputable def originFlow (N : DASNetwork V n) (r : DASRequest N) (x : V → V → ℝ) : ℝ :=
  ∑ i ∈ r.originStops, ∑ j ∈ N.outNeighbors i, x i j

lemma originFlow_def (N : DASNetwork V n) (r : DASRequest N) (x : V → V → ℝ) :
    originFlow N r x = ∑ i ∈ r.originStops, ∑ j ∈ N.outNeighbors i, x i j := by rfl

/-- Exact match between `originFlow` and the indicator sum in constraint (1b). -/
theorem originFlow_eq_indicator_sum [DecidableEq V] (N : DASNetwork V n) (r : DASRequest N)
    (x : V → V → ℝ) :
    originFlow N r x =
      ∑ i ∈ N.allNodes, ∑ j ∈ N.outNeighbors i,
        (if i ∈ r.originStops then (1 : ℝ) else 0) * x i j := by
  rw [originFlow_def, ← Finset.sum_subset r.originStops_subset]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi]
  · intro i _ hi
    simp [hi]

/-- Total incoming arc flow to off-boarding stops `d(r)` of request `r` (RHS of 1c):
`∑_{j ∈ N} ∑_{i ∈ N^-(j)} δ_{d(r)}^j x_{ij} = ∑_{j ∈ d(r)} ∑_{i ∈ N^-(j)} x_{ij}`. -/
noncomputable def destFlow (N : DASNetwork V n) (r : DASRequest N) (x : V → V → ℝ) : ℝ :=
  ∑ j ∈ r.destStops, ∑ i ∈ N.inNeighbors j, x i j

lemma destFlow_def (N : DASNetwork V n) (r : DASRequest N) (x : V → V → ℝ) :
    destFlow N r x = ∑ j ∈ r.destStops, ∑ i ∈ N.inNeighbors j, x i j := by rfl

/-- Exact match between `destFlow` and the indicator sum in constraint (1c). -/
theorem destFlow_eq_indicator_sum [DecidableEq V] (N : DASNetwork V n) (r : DASRequest N)
    (x : V → V → ℝ) :
    destFlow N r x =
      ∑ j ∈ N.allNodes, ∑ i ∈ N.inNeighbors j,
        (if j ∈ r.destStops then (1 : ℝ) else 0) * x i j := by
  rw [destFlow_def, ← Finset.sum_subset r.destStops_subset]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp [hj]
  · intro j _ hj
    simp [hj]

/-- For binary arc variables `x`, `originFlow N r x ≥ 0`. -/
lemma originFlow_nonneg {N : DASNetwork V n} {r : DASRequest N} {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) : 0 ≤ originFlow N r x := by
  rw [originFlow_def]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
  exact hx.nonneg ((N.mem_outNeighbors_iff i j).mp hj)

/-- For binary arc variables `x`, `destFlow N r x ≥ 0`. -/
lemma destFlow_nonneg {N : DASNetwork V n} {r : DASRequest N} {x : V → V → ℝ}
    (hx : IsBinaryArcVar N x) : 0 ≤ destFlow N r x := by
  rw [destFlow_def]
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i hi => ?_
  exact hx.nonneg ((N.mem_inNeighbors_iff j i).mp hi)

/-- Request service constraints (1b)–(1c): `y_r ≤ originFlow` and `y_r ≤ destFlow` for all
`r ∈ reqs`. -/
def RequestService (N : DASNetwork V n) (req : R → DASRequest N) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) : Prop :=
  ∀ r ∈ reqs, y r ≤ originFlow N (req r) x ∧ y r ≤ destFlow N (req r) x

lemma requestService_def (N : DASNetwork V n) (req : R → DASRequest N) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) :
    RequestService N req reqs x y =
      ∀ r ∈ reqs, y r ≤ originFlow N (req r) x ∧ y r ≤ destFlow N (req r) x := by rfl

@[simp] lemma requestService_iff (N : DASNetwork V n) (req : R → DASRequest N) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) :
    RequestService N req reqs x y ↔
      ∀ r ∈ reqs, y r ≤ originFlow N (req r) x ∧ y r ≤ destFlow N (req r) x := by
  exact Iff.rfl

/-- Feasibility for the full-information MILP (Problem 1, constraints 1b–1i) over request set
`reqs`. -/
def FullInfoFeasible (N : DASNetwork V n) (req : R → DASRequest N) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) : Prop :=
  RouteFeasible N x t ∧ IsBinaryReqVar reqs y ∧ RequestService N req reqs x y

lemma fullInfoFeasible_def (N : DASNetwork V n) (req : R → DASRequest N) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) :
    FullInfoFeasible N req reqs x y t =
      (RouteFeasible N x t ∧ IsBinaryReqVar reqs y ∧ RequestService N req reqs x y) := by rfl

@[simp] lemma fullInfoFeasible_iff (N : DASNetwork V n) (req : R → DASRequest N) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) :
    FullInfoFeasible N req reqs x y t ↔
      RouteFeasible N x t ∧ IsBinaryReqVar reqs y ∧ RequestService N req reqs x y := by
  exact Iff.rfl

/-- A route `(x, t)` serves every request in a set `S` (used in the MDP action space `A(χ_θ)`
and terminal action space `A_T(χ_T)`). -/
def RouteServesSet (N : DASNetwork V n) (req : R → DASRequest N) (S : Finset R)
    (x : V → V → ℝ) (t : Fin (n + 1) → ℝ) : Prop :=
  RouteFeasible N x t ∧ ∀ r ∈ S, 1 ≤ originFlow N (req r) x ∧ 1 ≤ destFlow N (req r) x

lemma routeServesSet_def (N : DASNetwork V n) (req : R → DASRequest N) (S : Finset R)
    (x : V → V → ℝ) (t : Fin (n + 1) → ℝ) :
    RouteServesSet N req S x t =
      (RouteFeasible N x t ∧ ∀ r ∈ S, 1 ≤ originFlow N (req r) x ∧ 1 ≤ destFlow N (req r) x) := by
  rfl

@[simp] lemma routeServesSet_iff (N : DASNetwork V n) (req : R → DASRequest N) (S : Finset R)
    (x : V → V → ℝ) (t : Fin (n + 1) → ℝ) :
    RouteServesSet N req S x t ↔
      RouteFeasible N x t ∧ ∀ r ∈ S, 1 ≤ originFlow N (req r) x ∧ 1 ≤ destFlow N (req r) x := by
  exact Iff.rfl

/-- Feasibility of Problem (8) (repaired with subtour elimination, matching Problems 1, 5, 6)
with previously accepted requests `S`, current request `r₀`, fixed decision `y₀ ∈ {0, 1}`,
and scenario request set `reqs`. -/
def SubproblemFeasible (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (y₀ : Bool) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) : Prop :=
  FullInfoFeasible N req reqs x y t ∧
  (∀ r ∈ S, y r = 1) ∧
  y r₀ = if y₀ then 1 else 0

lemma subproblemFeasible_def (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (y₀ : Bool) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) :
    SubproblemFeasible N req S r₀ y₀ reqs x y t =
      (FullInfoFeasible N req reqs x y t ∧
        (∀ r ∈ S, y r = 1) ∧ y r₀ = if y₀ then 1 else 0) := by rfl

@[simp] lemma subproblemFeasible_iff (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (y₀ : Bool) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) :
    SubproblemFeasible N req S r₀ y₀ reqs x y t ↔
      FullInfoFeasible N req reqs x y t ∧
      (∀ r ∈ S, y r = 1) ∧
      y r₀ = if y₀ then 1 else 0 := by
  exact Iff.rfl

/-- Feasibility of the literal compiled Problem (8) (`contents/methodology.tex:135-152`),
which omits subtour elimination (commented out at line 147). -/
def SubproblemFeasibleCompiled (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (y₀ : Bool) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) : Prop :=
  RouteFeasibleNoSubtour N x t ∧
  IsBinaryReqVar reqs y ∧
  RequestService N req reqs x y ∧
  (∀ r ∈ S, y r = 1) ∧
  y r₀ = if y₀ then 1 else 0

lemma subproblemFeasibleCompiled_def (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (y₀ : Bool) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) :
    SubproblemFeasibleCompiled N req S r₀ y₀ reqs x y t =
      (RouteFeasibleNoSubtour N x t ∧ IsBinaryReqVar reqs y ∧ RequestService N req reqs x y ∧
        (∀ r ∈ S, y r = 1) ∧ y r₀ = if y₀ then 1 else 0) := by rfl

@[simp] lemma subproblemFeasibleCompiled_iff (N : DASNetwork V n) (req : R → DASRequest N)
    (S : Finset R) (r₀ : R) (y₀ : Bool) (reqs : Finset R)
    (x : V → V → ℝ) (y : R → ℝ) (t : Fin (n + 1) → ℝ) :
    SubproblemFeasibleCompiled N req S r₀ y₀ reqs x y t ↔
      RouteFeasibleNoSubtour N x t ∧ IsBinaryReqVar reqs y ∧ RequestService N req reqs x y ∧
      (∀ r ∈ S, y r = 1) ∧ y r₀ = if y₀ then 1 else 0 := by
  exact Iff.rfl

/-- Route travel cost `∑_{(i,j) ∈ A} c_{ij} x_{ij}`. -/
noncomputable def routeCost (N : DASNetwork V n) (x : V → V → ℝ) : ℝ :=
  ∑ e ∈ N.arcs, N.cost e.1 e.2 * x e.1 e.2

lemma routeCost_def (N : DASNetwork V n) (x : V → V → ℝ) :
    routeCost N x = ∑ e ∈ N.arcs, N.cost e.1 e.2 * x e.1 e.2 := by rfl

/-- Profit objective function (1a) / (5a) / (8a):
`∑_{r ∈ reqs} u(r) y_r - ∑_{(i,j) ∈ A} c_{ij} x_{ij}`. -/
noncomputable def fullInfoObjective (N : DASNetwork V n) (req : R → DASRequest N)
    (reqs : Finset R) (x : V → V → ℝ) (y : R → ℝ) : ℝ :=
  (∑ r ∈ reqs, (req r).utility * y r) - routeCost N x

lemma fullInfoObjective_def (N : DASNetwork V n) (req : R → DASRequest N)
    (reqs : Finset R) (x : V → V → ℝ) (y : R → ℝ) :
    fullInfoObjective N req reqs x y =
      (∑ r ∈ reqs, (req r).utility * y r) - routeCost N x := by rfl

/-- The set of real objective values achieved by binary `(x, y)` pairs satisfying predicate `P`. -/
def objectiveValues (N : DASNetwork V n) (req : R → DASRequest N) (reqs : Finset R)
    (P : (V → V → ℝ) → (R → ℝ) → (Fin (n + 1) → ℝ) → Prop) : Set ℝ :=
  { v : ℝ | ∃ x y t, P x y t ∧ fullInfoObjective N req reqs x y = v }

lemma mem_objectiveValues_iff (N : DASNetwork V n) (req : R → DASRequest N) (reqs : Finset R)
    (P : (V → V → ℝ) → (R → ℝ) → (Fin (n + 1) → ℝ) → Prop) (v : ℝ) :
    v ∈ objectiveValues N req reqs P ↔
      ∃ x y t, P x y t ∧ fullInfoObjective N req reqs x y = v := by
  exact Iff.rfl

/-- Any predicate `P` enforcing binary arc and request integrality produces a finite set of
objective values. -/
theorem finite_objectiveValues {N : DASNetwork V n} {req : R → DASRequest N} {reqs : Finset R}
    {P : (V → V → ℝ) → (R → ℝ) → (Fin (n + 1) → ℝ) → Prop}
    (hbin : ∀ x y t, P x y t → IsBinaryArcVar N x ∧ IsBinaryReqVar reqs y) :
    (objectiveValues N req reqs P).Finite := by
  classical
  let f : ((N.arcs → Bool) × (reqs → Bool)) → ℝ := fun p =>
    (∑ r : reqs, (req r.1).utility * (if p.2 r then 1 else 0)) -
    (∑ e : N.arcs, N.cost e.1.1 e.1.2 * (if p.1 e then 1 else 0))
  refine (Set.finite_range f).subset ?_
  rintro v ⟨x, y, t, hP, rfl⟩
  obtain ⟨hx, hy⟩ := hbin x y t hP
  refine ⟨(fun e => decide (x e.1.1 e.1.2 = 1), fun r => decide (y r.1 = 1)), ?_⟩
  rw [fullInfoObjective_def, routeCost_def]
  change (∑ r : reqs, (req r.1).utility * (if decide (y r.1 = 1) then (1 : ℝ) else 0)) -
    (∑ e : N.arcs, N.cost e.1.1 e.1.2 * (if decide (x e.1.1 e.1.2 = 1) then (1 : ℝ) else 0)) =
    (∑ r ∈ reqs, (req r).utility * y r) - ∑ e ∈ N.arcs, N.cost e.1 e.2 * x e.1 e.2
  have hreq :
      (∑ r : reqs, (req r.1).utility * (if decide (y r.1 = 1) then (1 : ℝ) else 0)) =
      ∑ r ∈ reqs, (req r).utility * y r := by
    rw [← Finset.sum_attach reqs (fun r => (req r).utility * y r)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rcases hy r.1 r.2 with h0 | h1
    · simp [h0]
    · simp [h1]
  have harc :
      (∑ e : N.arcs, N.cost e.1.1 e.1.2 * (if decide (x e.1.1 e.1.2 = 1) then (1 : ℝ) else 0)) =
      ∑ e ∈ N.arcs, N.cost e.1 e.2 * x e.1 e.2 := by
    rw [← Finset.sum_attach N.arcs (fun e => N.cost e.1 e.2 * x e.1 e.2)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases hx e.1 e.2 with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hreq, harc]

/-- Optimal value in `WithBot ℝ` of maximizing `fullInfoObjective` over `P` (`⊥` if infeasible). -/
noncomputable def optValWithBot (N : DASNetwork V n) (req : R → DASRequest N) (reqs : Finset R)
    (P : (V → V → ℝ) → (R → ℝ) → (Fin (n + 1) → ℝ) → Prop) : WithBot ℝ :=
  @ite (WithBot ℝ) (∃ x y t, P x y t) (Classical.propDecidable _)
    ((sSup (objectiveValues N req reqs P) : ℝ) : WithBot ℝ) ⊥

/-- `optValWithBot` equals `⊥` if and only if the feasible set is empty. -/
theorem optValWithBot_eq_bot_iff {N : DASNetwork V n} {req : R → DASRequest N} {reqs : Finset R}
    {P : (V → V → ℝ) → (R → ℝ) → (Fin (n + 1) → ℝ) → Prop} :
    optValWithBot N req reqs P = ⊥ ↔ ¬ ∃ x y t, P x y t := by
  classical
  unfold optValWithBot
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Whenever `P` is feasible and binary-constrained, `optValWithBot` is attained by a feasible
solution `(x*, y*, t*)`. -/
theorem exists_optimal_of_feasible {N : DASNetwork V n} {req : R → DASRequest N} {reqs : Finset R}
    {P : (V → V → ℝ) → (R → ℝ) → (Fin (n + 1) → ℝ) → Prop}
    (hbin : ∀ x y t, P x y t → IsBinaryArcVar N x ∧ IsBinaryReqVar reqs y)
    (hfeas : ∃ x y t, P x y t) :
    ∃ x y t, P x y t ∧
      optValWithBot N req reqs P = (fullInfoObjective N req reqs x y : WithBot ℝ) ∧
      ∀ x' y' t', P x' y' t' →
        fullInfoObjective N req reqs x' y' ≤ fullInfoObjective N req reqs x y := by
  classical
  have hfin : (objectiveValues N req reqs P).Finite := finite_objectiveValues hbin
  have hne : (objectiveValues N req reqs P).Nonempty := by
    rcases hfeas with ⟨x, y, t, hP⟩
    exact ⟨fullInfoObjective N req reqs x y, x, y, t, hP, rfl⟩
  let Sfin : Finset ℝ := hfin.toFinset
  have hSne : Sfin.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hcoe : (Sfin : Set ℝ) = objectiveValues N req reqs P := hfin.coe_toFinset
  have hsSup : sSup (objectiveValues N req reqs P) = Sfin.max' hSne :=
    le_antisymm
      (csSup_le hne fun v hv => Finset.le_max' Sfin v (Finset.mem_coe.mp (hcoe.symm ▸ hv)))
      (le_csSup hfin.bddAbove (hcoe ▸ Finset.mem_coe.mpr (Finset.max'_mem Sfin hSne)))
  have hmem : sSup (objectiveValues N req reqs P) ∈ objectiveValues N req reqs P := by
    rw [hsSup, ← hcoe]
    exact Finset.mem_coe.mpr (Finset.max'_mem Sfin hSne)
  rcases hmem with ⟨x, y, t, hP, hval⟩
  refine ⟨x, y, t, hP, ?_, ?_⟩
  · unfold optValWithBot
    simp [hfeas, hval]
  · intro x' y' t' hP'
    rw [hval]
    exact le_csSup hfin.bddAbove ⟨x', y', t', hP', rfl⟩

/-- Every feasible solution's objective is bounded above by `optValWithBot`. -/
theorem fullInfoObjective_le_optValWithBot {N : DASNetwork V n} {req : R → DASRequest N}
    {reqs : Finset R} {P : (V → V → ℝ) → (R → ℝ) → (Fin (n + 1) → ℝ) → Prop}
    (hbin : ∀ x y t, P x y t → IsBinaryArcVar N x ∧ IsBinaryReqVar reqs y)
    {x y t} (hP : P x y t) :
    (fullInfoObjective N req reqs x y : WithBot ℝ) ≤ optValWithBot N req reqs P := by
  classical
  have hfeas : ∃ x y t, P x y t := ⟨x, y, t, hP⟩
  unfold optValWithBot
  simp only [hfeas, ↓reduceIte]
  exact WithBot.coe_le_coe.mpr
    (le_csSup (finite_objectiveValues hbin).bddAbove ⟨x, y, t, hP, rfl⟩)

/-- Optimal value in `WithBot ℝ` of the full-information MILP (Problem 1). -/
noncomputable def fullInfoOptVal (N : DASNetwork V n) (req : R → DASRequest N)
    (reqs : Finset R) : WithBot ℝ :=
  optValWithBot N req reqs (FullInfoFeasible N req reqs)

lemma fullInfoOptVal_def (N : DASNetwork V n) (req : R → DASRequest N) (reqs : Finset R) :
    fullInfoOptVal N req reqs = optValWithBot N req reqs (FullInfoFeasible N req reqs) := by rfl

/-- Existence of an optimal solution for the full-information MILP (Problem 1) when feasible. -/
theorem exists_fullInfo_optimal {N : DASNetwork V n} {req : R → DASRequest N} {reqs : Finset R}
    (hfeas : ∃ x y t, FullInfoFeasible N req reqs x y t) :
    ∃ x y t, FullInfoFeasible N req reqs x y t ∧
      fullInfoOptVal N req reqs = (fullInfoObjective N req reqs x y : WithBot ℝ) ∧
      ∀ x' y' t', FullInfoFeasible N req reqs x' y' t' →
        fullInfoObjective N req reqs x' y' ≤ fullInfoObjective N req reqs x y :=
  exists_optimal_of_feasible (fun _ _ _ h => ⟨h.1.1, h.2.1⟩) hfeas

end MILPConstraints

end

end Papers.arxiv_2503_07812
