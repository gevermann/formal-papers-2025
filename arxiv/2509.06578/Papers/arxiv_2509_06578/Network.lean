module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnuan Tian, Rob Shone, "Stochastic
   dynamic job scheduling with interruptible setup and processing times: An approach based on
   queueing control", arXiv:2509.06578, https://arxiv.org/abs/2509.06578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Network Queueing Control Model, State Space, and Holding Costs

Graph parameters, countable state space, shortest-path tie-breaking, and linear holding cost
function for stochastic dynamic job scheduling (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.SchedulingNetwork`: connected network $G = (V, E)$ with demand points
  $D$, arrival rates $\lambda_i > 0$, service rates $\mu_i > 0$, holding costs $c_i > 0$, and
  switching rate $\tau > 0$.
* `Papers.arxiv_2509_06578.State`: countable state space $S = V \times (D \to \mathbb{N})$.
* `Papers.arxiv_2509_06578.SchedulingNetwork.shortestPathNext`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.holdingCostFn`: tie-broken shortest-path step and
  single-step holding cost $f(\mathbf{x}) = \sum_{i \in D} c_i x_i$.

## Source correspondence

* Section 2, Equations `\label{Delta_eqn}` and
  `\label{cost_formulation}` of `Tian_Shone_2025.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open SimpleGraph

section NetworkModel

/-- Stochastic job scheduling problem parameters on a finite connected network $G = (V, E)$ with
designated demand points $D \subseteq V$, Poisson arrival rates $\lambda_i > 0$, exponential
processing rates $\mu_i > 0$, linear holding costs $c_i > 0$, and exponential adjacent-node
switching rate $\tau > 0$. -/
structure SchedulingNetwork (V : Type*) [Fintype V] where
  /-- Underlying undirected network graph $G = (V, E)$. -/
  graph : SimpleGraph V
  /-- Connectedness of the network graph $G$. -/
  connected : graph.Connected
  /-- Subset $D \subseteq V$ of demand points at which jobs arrive and are processed. -/
  demandPoints : Finset V
  /-- Non-emptiness of the set of demand points $D$. -/
  demandPoints_nonempty : demandPoints.Nonempty
  /-- Poisson job arrival rate $\lambda_i$ at node $i$. -/
  arrivalRate : V → ℝ
  /-- Exponential service completion rate $\mu_i$ at node $i$. -/
  serviceRate : V → ℝ
  /-- Linear holding cost rate $c_i$ per job per unit time at node $i$. -/
  holdingCost : V → ℝ
  /-- Exponential switching rate $\tau$ between adjacent nodes in $G$. -/
  switchRate : ℝ
  /-- Strict positivity of arrival rates at all demand points. -/
  arrivalRate_pos : ∀ i ∈ demandPoints, 0 < arrivalRate i
  /-- Strict positivity of service rates at all demand points. -/
  serviceRate_pos : ∀ i ∈ demandPoints, 0 < serviceRate i
  /-- Strict positivity of holding cost rates at all demand points. -/
  holdingCost_pos : ∀ i ∈ demandPoints, 0 < holdingCost i
  /-- Strict positivity of the adjacent-node switching rate $\tau$. -/
  switchRate_pos : 0 < switchRate

variable {V : Type*} [Fintype V]

/-- Subtype of demand points $D \subseteq V$ of a scheduling network. -/
abbrev SchedulingNetwork.DemandPoint (P : SchedulingNetwork V) : Type _ :=
  {v : V // v ∈ P.demandPoints}

/-- Non-emptiness instance on demand points $D$. -/
instance instNonemptyDemandPoint (P : SchedulingNetwork V) : Nonempty P.DemandPoint :=
  P.demandPoints_nonempty.to_subtype

/-- Intermediate stages $N = V \setminus D$ of the network. -/
noncomputable def SchedulingNetwork.intermediateStages (P : SchedulingNetwork V) : Finset V :=
  (Set.univ \ (P.demandPoints : Set V)).toFinite.toFinset

@[simp]
lemma SchedulingNetwork.mem_intermediateStages_iff (P : SchedulingNetwork V) {v : V} :
    v ∈ P.intermediateStages ↔ v ∉ P.demandPoints := by
  simp [SchedulingNetwork.intermediateStages]

/-- Number of demand points $d = |D|$. -/
def SchedulingNetwork.numDemandPoints (P : SchedulingNetwork V) : ℕ :=
  P.demandPoints.card

lemma SchedulingNetwork.numDemandPoints_def (P : SchedulingNetwork V) :
    P.numDemandPoints = P.demandPoints.card := by
  rfl

lemma SchedulingNetwork.numDemandPoints_pos (P : SchedulingNetwork V) :
    0 < P.numDemandPoints :=
  Finset.card_pos.mpr P.demandPoints_nonempty

/-- Number of intermediate stages $n = |N|$. -/
noncomputable def SchedulingNetwork.numIntermediateStages (P : SchedulingNetwork V) : ℕ :=
  P.intermediateStages.card

lemma SchedulingNetwork.numIntermediateStages_def (P : SchedulingNetwork V) :
    P.numIntermediateStages = P.intermediateStages.card := by
  rfl

/-- Maximum shortest-path distance $M = \max_{i \in N, j \in D} \delta(i, j)$ between any
intermediate stage $i \in N$ and demand point $j \in D$ ($0$ when $N = \emptyset$). -/
noncomputable def SchedulingNetwork.maxIntermDist (P : SchedulingNetwork V) : ℕ :=
  (P.intermediateStages ×ˢ P.demandPoints).sup (fun p ↦ P.graph.dist p.1 p.2)

lemma SchedulingNetwork.maxIntermDist_def (P : SchedulingNetwork V) :
    P.maxIntermDist =
      (P.intermediateStages ×ˢ P.demandPoints).sup (fun p ↦ P.graph.dist p.1 p.2) := by
  rfl

lemma SchedulingNetwork.dist_le_maxIntermDist (P : SchedulingNetwork V) {u w : V}
    (hu : u ∈ P.intermediateStages) (hw : w ∈ P.demandPoints) :
    P.graph.dist u w ≤ P.maxIntermDist := by
  unfold SchedulingNetwork.maxIntermDist
  exact Finset.le_sup (f := fun p : V × V ↦ P.graph.dist p.1 p.2) (b := (u, w))
    (Finset.mem_product.mpr ⟨hu, hw⟩)

lemma SchedulingNetwork.one_le_maxIntermDist_of_mem_intermediateStages (P : SchedulingNetwork V)
    {u : V} (hu : u ∈ P.intermediateStages) : 1 ≤ P.maxIntermDist := by
  obtain ⟨w, hw⟩ := P.demandPoints_nonempty
  have hne : u ≠ w := fun h ↦ (P.mem_intermediateStages_iff.mp hu) (h ▸ hw)
  obtain ⟨p, hp⟩ := P.connected.exists_walk_length_eq_dist u w
  have hpos : 1 ≤ P.graph.dist u w := by
    cases p with
    | nil => exact absurd rfl hne
    | cons _ _ =>
      simp only [Walk.length_cons] at hp
      omega
  exact le_trans hpos (P.dist_le_maxIntermDist hu hw)

/-- Arrival rate $\lambda_i > 0$ restricted to a demand point $i \in D$. -/
def SchedulingNetwork.lam (P : SchedulingNetwork V) (i : P.DemandPoint) : ℝ :=
  P.arrivalRate i.1

lemma SchedulingNetwork.lam_def (P : SchedulingNetwork V) (i : P.DemandPoint) :
    P.lam i = P.arrivalRate i.1 := by
  rfl

@[simp]
lemma SchedulingNetwork.lam_mk (P : SchedulingNetwork V) (v : V) (hv : v ∈ P.demandPoints) :
    P.lam ⟨v, hv⟩ = P.arrivalRate v := by
  rfl

lemma SchedulingNetwork.lam_pos (P : SchedulingNetwork V) (i : P.DemandPoint) : 0 < P.lam i :=
  P.arrivalRate_pos i.1 i.2

/-- Service rate $\mu_i > 0$ restricted to a demand point $i \in D$. -/
def SchedulingNetwork.mu (P : SchedulingNetwork V) (i : P.DemandPoint) : ℝ :=
  P.serviceRate i.1

lemma SchedulingNetwork.mu_def (P : SchedulingNetwork V) (i : P.DemandPoint) :
    P.mu i = P.serviceRate i.1 := by
  rfl

@[simp]
lemma SchedulingNetwork.mu_mk (P : SchedulingNetwork V) (v : V) (hv : v ∈ P.demandPoints) :
    P.mu ⟨v, hv⟩ = P.serviceRate v := by
  rfl

lemma SchedulingNetwork.mu_pos (P : SchedulingNetwork V) (i : P.DemandPoint) : 0 < P.mu i :=
  P.serviceRate_pos i.1 i.2

/-- Holding cost rate $c_i > 0$ restricted to a demand point $i \in D$. -/
def SchedulingNetwork.cost (P : SchedulingNetwork V) (i : P.DemandPoint) : ℝ :=
  P.holdingCost i.1

lemma SchedulingNetwork.cost_def (P : SchedulingNetwork V) (i : P.DemandPoint) :
    P.cost i = P.holdingCost i.1 := by
  rfl

@[simp]
lemma SchedulingNetwork.cost_mk (P : SchedulingNetwork V) (v : V) (hv : v ∈ P.demandPoints) :
    P.cost ⟨v, hv⟩ = P.holdingCost v := by
  rfl

lemma SchedulingNetwork.cost_pos (P : SchedulingNetwork V) (i : P.DemandPoint) : 0 < P.cost i :=
  P.holdingCost_pos i.1 i.2

/-- Aggregate job arrival rate $\Lambda = \sum_{i \in D} \lambda_i$. -/
noncomputable def SchedulingNetwork.totalArrivalRate (P : SchedulingNetwork V) : ℝ :=
  ∑ i : P.DemandPoint, P.lam i

lemma SchedulingNetwork.totalArrivalRate_def (P : SchedulingNetwork V) :
    P.totalArrivalRate = ∑ i : P.DemandPoint, P.lam i := by
  rfl

lemma SchedulingNetwork.totalArrivalRate_pos (P : SchedulingNetwork V) :
    0 < P.totalArrivalRate :=
  Finset.sum_pos (fun i _ ↦ P.lam_pos i) Finset.univ_nonempty

/-- System traffic intensity $\rho = \sum_{i \in D} \lambda_i / \mu_i$. -/
noncomputable def SchedulingNetwork.trafficIntensity (P : SchedulingNetwork V) : ℝ :=
  ∑ i : P.DemandPoint, P.lam i / P.mu i

lemma SchedulingNetwork.trafficIntensity_def (P : SchedulingNetwork V) :
    P.trafficIntensity = ∑ i : P.DemandPoint, P.lam i / P.mu i := by
  rfl

lemma SchedulingNetwork.trafficIntensity_pos (P : SchedulingNetwork V) :
    0 < P.trafficIntensity :=
  Finset.sum_pos (fun i _ ↦ div_pos (P.lam_pos i) (P.mu_pos i)) Finset.univ_nonempty

lemma SchedulingNetwork.lam_div_mu_le_trafficIntensity (P : SchedulingNetwork V)
    (i : P.DemandPoint) : P.lam i / P.mu i ≤ P.trafficIntensity := by
  classical
  exact Finset.single_le_sum (fun j _ ↦ le_of_lt (div_pos (P.lam_pos j) (P.mu_pos j)))
    (Finset.mem_univ i)

lemma SchedulingNetwork.lam_lt_mu_of_trafficIntensity_lt_one {P : SchedulingNetwork V}
    (hρ : P.trafficIntensity < 1) (i : P.DemandPoint) : P.lam i < P.mu i := by
  have hle : P.lam i / P.mu i < 1 := lt_of_le_of_lt (P.lam_div_mu_le_trafficIntensity i) hρ
  exact (div_lt_one (P.mu_pos i)).mp hle

/-- Maximum service-or-switching rate $\max(\max_{i \in D} \mu_i, \tau)$. -/
noncomputable def SchedulingNetwork.maxServiceSwitchRate (P : SchedulingNetwork V) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty P.mu) P.switchRate

lemma SchedulingNetwork.maxServiceSwitchRate_def (P : SchedulingNetwork V) :
    P.maxServiceSwitchRate = max (Finset.univ.sup' Finset.univ_nonempty P.mu) P.switchRate := by
  rfl

lemma SchedulingNetwork.mu_le_maxServiceSwitchRate (P : SchedulingNetwork V)
    (i : P.DemandPoint) : P.mu i ≤ P.maxServiceSwitchRate :=
  le_trans (Finset.le_sup' P.mu (Finset.mem_univ i)) (le_max_left _ _)

lemma SchedulingNetwork.switchRate_le_maxServiceSwitchRate (P : SchedulingNetwork V) :
    P.switchRate ≤ P.maxServiceSwitchRate :=
  le_max_right _ _

lemma SchedulingNetwork.maxServiceSwitchRate_pos (P : SchedulingNetwork V) :
    0 < P.maxServiceSwitchRate :=
  lt_of_lt_of_le P.switchRate_pos P.switchRate_le_maxServiceSwitchRate

/-- Uniformization time step
$\Delta = (\sum_{i \in D} \lambda_i + \max\{\mu_1,\dots,\mu_d,\tau\})^{-1}$. -/
noncomputable def SchedulingNetwork.uniformizationStep (P : SchedulingNetwork V) : ℝ :=
  (P.totalArrivalRate + P.maxServiceSwitchRate)⁻¹

lemma SchedulingNetwork.uniformizationStep_def (P : SchedulingNetwork V) :
    P.uniformizationStep = (P.totalArrivalRate + P.maxServiceSwitchRate)⁻¹ := by
  rfl

lemma SchedulingNetwork.uniformizationStep_pos (P : SchedulingNetwork V) :
    0 < P.uniformizationStep :=
  inv_pos.mpr (add_pos P.totalArrivalRate_pos P.maxServiceSwitchRate_pos)

lemma SchedulingNetwork.rate_sum_mul_uniformizationStep (P : SchedulingNetwork V) :
    (P.totalArrivalRate + P.maxServiceSwitchRate) * P.uniformizationStep = 1 :=
  mul_inv_cancel₀ (ne_of_gt (add_pos P.totalArrivalRate_pos P.maxServiceSwitchRate_pos))

/-- State $\mathbf{x} = (v(\mathbf{x}), (x_i)_{i \in D}) \in S$ of the scheduling network MDP,
recording the server's current node `loc` and the queue lengths `queue` at demand points. -/
@[ext]
structure State (P : SchedulingNetwork V) where
  /-- Current node $v(\mathbf{x}) \in V$ occupied by the server. -/
  loc : V
  /-- Queue length $x_i \in \mathbb{N}$ of waiting or in-service jobs at demand point $i \in D$. -/
  queue : P.DemandPoint → ℕ

/-- Equivalence between `State P` and `V × (P.DemandPoint → ℕ)`. -/
def State.equivProd (P : SchedulingNetwork V) : State P ≃ V × (P.DemandPoint → ℕ) where
  toFun x := (x.loc, x.queue)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

/-- Countability of the MDP state space $S$. -/
instance instCountableState (P : SchedulingNetwork V) : Countable (State P) := by
  have _ : Finite V := Finite.of_fintype V
  have _ : Finite P.DemandPoint := Finite.of_fintype P.DemandPoint
  exact (State.equivProd P).injective.countable

/-- Inhabitation of the MDP state space $S$ (anchored at an empty demand point). -/
instance instNonemptyState (P : SchedulingNetwork V) : Nonempty (State P) :=
  let ⟨v, _⟩ := P.demandPoints_nonempty
  ⟨⟨v, 0⟩⟩

/-- Decidable equality on `State P` when `V` has decidable equality. -/
instance instDecidableEqState [DecidableEq V] (P : SchedulingNetwork V) :
    DecidableEq (State P) :=
  fun x y ↦ decidable_of_iff ((State.equivProd P) x = (State.equivProd P) y)
    (State.equivProd P).injective.eq_iff

/-- Canonical discrete measurable space on the countable MDP state space `State P`. -/
instance instMeasurableSpaceState (P : SchedulingNetwork V) : MeasurableSpace (State P) := ⊤

/-- Discrete measurable space instance on `State P`. -/
instance instDiscreteMeasurableSpaceState (P : SchedulingNetwork V) :
    DiscreteMeasurableSpace (State P) :=
  ⟨fun _ ↦ trivial⟩

/-- State obtained from `x` by adding one job at demand point `i` ($\mathbf{x}^{i+}$). -/
noncomputable def State.incrQueue (P : SchedulingNetwork V) (x : State P)
    (i : P.DemandPoint) : State P := by
  classical
  exact ⟨x.loc, Function.update x.queue i (x.queue i + 1)⟩

@[simp]
lemma State.incrQueue_loc (P : SchedulingNetwork V) (x : State P) (i : P.DemandPoint) :
    (x.incrQueue P i).loc = x.loc := by
  simp [State.incrQueue]

@[simp]
lemma State.incrQueue_queue_same (P : SchedulingNetwork V) (x : State P) (i : P.DemandPoint) :
    (x.incrQueue P i).queue i = x.queue i + 1 := by
  classical
  simp [State.incrQueue]

lemma State.incrQueue_queue_ne (P : SchedulingNetwork V) (x : State P) {i j : P.DemandPoint}
    (h : j ≠ i) : (x.incrQueue P i).queue j = x.queue j := by
  classical
  simp [State.incrQueue, h]

/-- State obtained from `x` by completing one job at demand point `i`. -/
noncomputable def State.decrQueue (P : SchedulingNetwork V) (x : State P)
    (i : P.DemandPoint) : State P := by
  classical
  exact ⟨x.loc, Function.update x.queue i (x.queue i - 1)⟩

@[simp]
lemma State.decrQueue_loc (P : SchedulingNetwork V) (x : State P) (i : P.DemandPoint) :
    (x.decrQueue P i).loc = x.loc := by
  simp [State.decrQueue]

@[simp]
lemma State.decrQueue_queue_same (P : SchedulingNetwork V) (x : State P) (i : P.DemandPoint) :
    (x.decrQueue P i).queue i = x.queue i - 1 := by
  classical
  simp [State.decrQueue]

lemma State.decrQueue_queue_ne (P : SchedulingNetwork V) (x : State P) {i j : P.DemandPoint}
    (h : j ≠ i) : (x.decrQueue P i).queue j = x.queue j := by
  classical
  simp [State.decrQueue, h]

/-- State obtained from `x` by relocating the server to node `u` while keeping queues unchanged. -/
def State.moveTo (P : SchedulingNetwork V) (x : State P) (u : V) : State P :=
  ⟨u, x.queue⟩

@[simp]
lemma State.moveTo_loc (P : SchedulingNetwork V) (x : State P) (u : V) :
    (x.moveTo P u).loc = u := by
  rfl

@[simp]
lemma State.moveTo_queue (P : SchedulingNetwork V) (x : State P) (u : V) :
    (x.moveTo P u).queue = x.queue := by
  rfl

@[simp]
lemma State.moveTo_moveTo (P : SchedulingNetwork V) (x : State P) (u w : V) :
    (x.moveTo P u).moveTo P w = x.moveTo P w := by
  rfl

@[simp]
lemma State.moveTo_loc_self (P : SchedulingNetwork V) (x : State P) :
    x.moveTo P x.loc = x := by
  cases x; rfl

/-- Set $R(v)$ of nodes adjacent to $v$ in the network $G$ (excluding $v$ itself). -/
noncomputable def SchedulingNetwork.neighborNodes (P : SchedulingNetwork V) (v : V) : Finset V :=
  (P.graph.neighborSet v).toFinite.toFinset

@[simp]
lemma SchedulingNetwork.mem_neighborNodes_iff (P : SchedulingNetwork V) {v u : V} :
    u ∈ P.neighborNodes v ↔ P.graph.Adj v u := by
  simp [SchedulingNetwork.neighborNodes]

lemma SchedulingNetwork.self_notMem_neighborNodes (P : SchedulingNetwork V) (v : V) :
    v ∉ P.neighborNodes v := by
  simp

/-- Action set $A_{\mathbf{x}} = \{v(\mathbf{x})\} \cup R(\mathbf{x})$ available at state `x`. -/
noncomputable def SchedulingNetwork.actionSet (P : SchedulingNetwork V) (x : State P) : Finset V :=
  (insert x.loc (P.graph.neighborSet x.loc)).toFinite.toFinset

@[simp]
lemma SchedulingNetwork.mem_actionSet_iff (P : SchedulingNetwork V) {x : State P} {a : V} :
    a ∈ P.actionSet x ↔ a = x.loc ∨ P.graph.Adj x.loc a := by
  simp [SchedulingNetwork.actionSet]

lemma SchedulingNetwork.loc_mem_actionSet (P : SchedulingNetwork V) (x : State P) :
    x.loc ∈ P.actionSet x := by
  simp

lemma SchedulingNetwork.actionSet_nonempty (P : SchedulingNetwork V) (x : State P) :
    (P.actionSet x).Nonempty :=
  ⟨x.loc, P.loc_mem_actionSet x⟩

private lemma exists_shortestPath_neighbor (P : SchedulingNetwork V) {u w : V} (h : u ≠ w) :
    ∃ z ∈ P.neighborNodes u, P.graph.dist z w + 1 = P.graph.dist u w := by
  obtain ⟨p, hp⟩ := P.connected.exists_walk_length_eq_dist u w
  cases p with
  | nil => exact absurd rfl h
  | @cons _ y _ hadj tail =>
    refine ⟨y, (P.mem_neighborNodes_iff).mpr hadj, ?_⟩
    have hle1 : P.graph.dist y w ≤ tail.length := SimpleGraph.dist_le tail
    have htri : P.graph.dist u w ≤ P.graph.dist u y + P.graph.dist y w :=
      P.connected.dist_triangle
    have hadj_dist : P.graph.dist u y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    simp only [Walk.length_cons] at hp
    omega

private noncomputable def shortestPathCandidates (P : SchedulingNetwork V) (u w : V) :
    Finset V := by
  classical
  exact (P.neighborNodes u).filter (fun z ↦ P.graph.dist z w + 1 = P.graph.dist u w)

private lemma shortestPathCandidates_nonempty (P : SchedulingNetwork V) {u w : V} (h : u ≠ w) :
    (shortestPathCandidates P u w).Nonempty := by
  classical
  obtain ⟨z, hz1, hz2⟩ := exists_shortestPath_neighbor P h
  exact ⟨z, Finset.mem_filter.mpr ⟨hz1, hz2⟩⟩

private lemma mem_shortestPathCandidates_iff (P : SchedulingNetwork V) {u w z : V} :
    z ∈ shortestPathCandidates P u w ↔
      P.graph.Adj u z ∧ P.graph.dist z w + 1 = P.graph.dist u w := by
  classical
  simp [shortestPathCandidates]

/-- Canonical next node on a shortest path from `u` to `w` in `P.graph`, breaking ties among
shortest-path neighbors via the priority linear order on `V` (and returning `u` when `u = w`). -/
noncomputable def SchedulingNetwork.shortestPathNext [LinearOrder V] (P : SchedulingNetwork V)
    (u w : V) : V :=
  if h : u = w then u
  else (shortestPathCandidates P u w).min' (shortestPathCandidates_nonempty P h)

@[simp]
lemma SchedulingNetwork.shortestPathNext_self [LinearOrder V] (P : SchedulingNetwork V) (u : V) :
    P.shortestPathNext u u = u := by
  simp [SchedulingNetwork.shortestPathNext]

lemma SchedulingNetwork.adj_shortestPathNext_of_ne [LinearOrder V] (P : SchedulingNetwork V)
    {u w : V} (h : u ≠ w) : P.graph.Adj u (P.shortestPathNext u w) := by
  unfold SchedulingNetwork.shortestPathNext
  rw [dite_eq_right h]
  exact ((mem_shortestPathCandidates_iff P).mp
    (Finset.min'_mem (shortestPathCandidates P u w) (shortestPathCandidates_nonempty P h))).1

lemma SchedulingNetwork.dist_shortestPathNext_add_one [LinearOrder V] (P : SchedulingNetwork V)
    {u w : V} (h : u ≠ w) :
    P.graph.dist (P.shortestPathNext u w) w + 1 = P.graph.dist u w := by
  unfold SchedulingNetwork.shortestPathNext
  rw [dite_eq_right h]
  exact ((mem_shortestPathCandidates_iff P).mp
    (Finset.min'_mem (shortestPathCandidates P u w) (shortestPathCandidates_nonempty P h))).2

lemma SchedulingNetwork.shortestPathNext_le_of_adj_of_dist [LinearOrder V]
    (P : SchedulingNetwork V) {u w z : V} (h : u ≠ w) (hadj : P.graph.Adj u z)
    (hdist : P.graph.dist z w + 1 = P.graph.dist u w) :
    P.shortestPathNext u w ≤ z := by
  unfold SchedulingNetwork.shortestPathNext
  rw [dite_eq_right h]
  exact Finset.min'_le _ z ((mem_shortestPathCandidates_iff P).mpr ⟨hadj, hdist⟩)

lemma SchedulingNetwork.shortestPathNext_mem_actionSet [LinearOrder V] (P : SchedulingNetwork V)
    (x : State P) (w : V) : P.shortestPathNext x.loc w ∈ P.actionSet x := by
  by_cases h : x.loc = w
  · simp [h]
  · exact (P.mem_actionSet_iff).mpr (Or.inr (P.adj_shortestPathNext_of_ne h))

/-- Single-step holding cost $f(\mathbf{x}) = \sum_{i \in D} c_i x_i$. -/
noncomputable def SchedulingNetwork.holdingCostFn (P : SchedulingNetwork V) (x : State P) : ℝ :=
  ∑ i : P.DemandPoint, P.cost i * (x.queue i : ℝ)

lemma SchedulingNetwork.holdingCostFn_def (P : SchedulingNetwork V) (x : State P) :
    P.holdingCostFn x = ∑ i : P.DemandPoint, P.cost i * (x.queue i : ℝ) := by
  rfl

lemma SchedulingNetwork.holdingCostFn_nonneg (P : SchedulingNetwork V) (x : State P) :
    0 ≤ P.holdingCostFn x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_of_lt (P.cost_pos i)) (Nat.cast_nonneg _)

@[simp]
lemma SchedulingNetwork.holdingCostFn_moveTo (P : SchedulingNetwork V) (x : State P) (u : V) :
    P.holdingCostFn (x.moveTo P u) = P.holdingCostFn x := by
  rfl

lemma SchedulingNetwork.holdingCostFn_incrQueue (P : SchedulingNetwork V) (x : State P)
    (i : P.DemandPoint) :
    P.holdingCostFn (x.incrQueue P i) = P.holdingCostFn x + P.cost i := by
  classical
  simp only [SchedulingNetwork.holdingCostFn]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, P.cost j * ((x.incrQueue P i).queue j : ℝ) =
      ∑ j ∈ Finset.univ.erase i, P.cost j * (x.queue j : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [State.incrQueue_queue_ne P x (Finset.ne_of_mem_erase hj)]
  rw [hrest, State.incrQueue_queue_same, Nat.cast_add, Nat.cast_one]
  ring

lemma SchedulingNetwork.holdingCostFn_decrQueue (P : SchedulingNetwork V) (x : State P)
    {i : P.DemandPoint} (hpos : 1 ≤ x.queue i) :
    P.holdingCostFn (x.decrQueue P i) = P.holdingCostFn x - P.cost i := by
  classical
  simp only [SchedulingNetwork.holdingCostFn]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, P.cost j * ((x.decrQueue P i).queue j : ℝ) =
      ∑ j ∈ Finset.univ.erase i, P.cost j * (x.queue j : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [State.decrQueue_queue_ne P x (Finset.ne_of_mem_erase hj)]
  rw [hrest, State.decrQueue_queue_same, Nat.cast_sub hpos, Nat.cast_one]
  ring


end NetworkModel

end Papers.arxiv_2509_06578
