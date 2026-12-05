module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loaie Solyman, Aamir Ahmad, Ayman
   El-Badawy, "A Lyapunov-based MPC for Distributed Multi Agent Systems with Time Delays and
   Packet Dropouts using Hidden Markov Models", arXiv:2512.03708 (arXiv:2512.03708v1),
   https://arxiv.org/abs/2512.03708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import PaperLib.LinearAlgebra.Matrix.ConsensusProjection

/-!
# Undirected Communication Graphs, Local Consensus Points, and Laplacian Error Decomposition

This module formalizes (inside `namespace Papers.«arxiv-2512.03708»`) the graph-theoretic consensus
and delayed-packet state-prediction foundations of `arXiv:2512.03708` (`arXiv:2512.03708v1`) for
distributed multi-agent control over undirected communication networks:

1. **Guarded Hadamard inverse**: entrywise reciprocal `hadamardInv` ($A^{\circ(-1)} = (1 / a_{ij})$)
   paired with Mathlib's `Matrix.hadamard` (`⊙`) for strictly-positive-entry cancellation and
   involution laws.
2. **Closed neighborhoods and spanning trees**: closed agent neighborhoods `closedNeighborhood`
   ($\mathcal{N}_i = \{i\} \cup \{j \mid j \sim i\}$), degree-plus-one cardinality identities, and
   equivalence between root reachability, graph connectedness, and existence of a spanning tree
   (`exists_root_reachable_iff_connected`, `connected_iff_exists_spanning_tree`).
3. **Heterogeneous linear agent dynamics and delayed-packet state prediction**: discrete-time
   state update `agentStep`, open-loop packet roll-out predictor `predictNeighborState`, network
   prediction error `networkPredictionError`, and exact state recovery when the predicted delay
   matches the true packet delay.
4. **Local consensus points, errors, spread $\delta_{\max}$, and finite-horizon cost**:
   `localConsensusPoint`, `localConsensusError`, pairwise Euclidean spread `maxConsensusPointDiff`,
   and quadratic horizon cost `agentHorizonCost`.
5. **Exact Laplacian error decomposition and global consensus theorems**: exact decomposition
   `card_smul_localConsensusError_eq_lapMatrix_add_sum_networkPredictionError` separating the
   graph-Laplacian topological term from neighbor prediction errors, exact and asymptotic global
   consensus equivalences on connected graphs without boundedness assumptions on trajectories, and
   a disconnected counterexample demonstrating sharpness of the spanning-tree hypothesis.
6. **Concrete benchmark topologies**: the 3-agent topology `tableOneGraph`, the 9-agent
   centralized star topology `exampleOneStarGraph`, and the 7-agent distributed cycle topology
   `exampleTwoDistributedGraph`.

## Main declarations

* `hadamardInv`, `hadamard_hadamardInv`, `hadamardInv_hadamard`, `hadamardInv_hadamardInv`.
* `closedNeighborhood`, `card_closedNeighborhood_eq_degree_add_one`,
  `exists_root_reachable_iff_connected`, `connected_iff_exists_spanning_tree`.
* `agentStep`, `predictNeighborState`, `networkPredictionError`,
  `predictNeighborState_eq_controlTrajectory_of_eq_delay`,
  `networkPredictionError_eq_zero_of_eq_delay`.
* `localConsensusPoint`, `localConsensusError`, `maxConsensusPointDiff`, `agentHorizonCost`,
  `agentHorizonCost_nonneg`, `agentHorizonCost_eq_zero_iff`.
* `card_smul_localConsensusError_eq_lapMatrix_add_sum_networkPredictionError`,
  `forall_localConsensusError_eq_zero_iff`, `exists_disconnected_localConsensusError_zero_ne`,
  `tendsto_sub_zero_and_maxConsensusPointDiff_zero_of_tendsto_localConsensusError`.
* `tableOneGraph`, `exampleOneStarGraph`, `exampleTwoDistributedGraph`.

## Source correspondence

Corresponds to `arXiv:2512.03708` (`arXiv:2512.03708v1`, `bare_jrnl_new_sample4.tex`):
* Section I.A (Preliminaries): `hadamardInv`, `hadamard_hadamardInv`, `hadamardInv_hadamard`,
  `hadamardInv_hadamardInv`, `exists_root_reachable_iff_connected`,
  `connected_iff_exists_spanning_tree`.
* `\eqref{eq1}` and `\eqref{eq1002}`: `agentStep`, `controlTrajectory_succ_eq_agentStep`,
  `predictNeighborState`, `networkPredictionError`,
  `predictNeighborState_eq_controlTrajectory_of_eq_delay`,
  `networkPredictionError_eq_zero_of_eq_delay`.
* Section III.A (`\eqref{eq81}`, `\eqref{eq1000}`, `\eqref{eq1001}`): `closedNeighborhood`,
  `localConsensusPoint`, `localConsensusError`, `maxConsensusPointDiff`, `agentHorizonCost`,
  `card_smul_localConsensusError_eq_lapMatrix_add_sum_networkPredictionError`,
  `forall_localConsensusError_eq_zero_iff`, `exists_disconnected_localConsensusError_zero_ne`,
  `tendsto_sub_zero_and_maxConsensusPointDiff_zero_of_tendsto_localConsensusError`.
* `\label{fig1}`, `\label{tab1}`, `\label{q1}`, `\label{q2}`: `tableOneGraph`,
  `exampleOneStarGraph`, `exampleTwoDistributedGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2512_03708

open scoped InnerProductSpace Matrix

/-! ### 1. Guarded Hadamard Inverse -/

section Hadamard

variable {m n : Type*}

/-- Entrywise (Hadamard) reciprocal $A^{\circ(-1)} = (a_{ij}^{-1})$ of a real $m \times n$
matrix. Mathematically intended for strictly positive entries $a_{ij} > 0$. -/
noncomputable def hadamardInv (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (A i j)⁻¹

/-- Defining representation of `hadamardInv`. -/
theorem hadamardInv_def (A : Matrix m n ℝ) :
    hadamardInv A = Matrix.of fun i j ↦ (A i j)⁻¹ := rfl

@[simp, grind =]
theorem hadamardInv_apply (A : Matrix m n ℝ) (i : m) (j : n) :
    hadamardInv A i j = (A i j)⁻¹ := rfl

/-- If every entry of $A$ is strictly positive, every entry of its Hadamard inverse $A^{\circ(-1)}$
is strictly positive. -/
theorem hadamardInv_pos {A : Matrix m n ℝ} (hA : ∀ i j, 0 < A i j) (i : m) (j : n) :
    0 < hadamardInv A i j :=
  inv_pos.mpr (hA i j)

/-- Right Hadamard cancellation $A \odot A^{\circ(-1)} = 1_{m \times n}$ (`Matrix.hadamard`) for a
matrix with strictly positive entries. -/
theorem hadamard_hadamardInv {A : Matrix m n ℝ} (hA : ∀ i j, 0 < A i j) :
    A ⊙ hadamardInv A = Matrix.of fun _ _ ↦ 1 := by
  ext i j
  exact mul_inv_cancel₀ (hA i j).ne'

/-- Left Hadamard cancellation $A^{\circ(-1)} \odot A = 1_{m \times n}$ (`Matrix.hadamard`) for a
matrix with strictly positive entries. -/
theorem hadamardInv_hadamard {A : Matrix m n ℝ} (hA : ∀ i j, 0 < A i j) :
    hadamardInv A ⊙ A = Matrix.of fun _ _ ↦ 1 := by
  ext i j
  exact inv_mul_cancel₀ (hA i j).ne'

/-- Involution $(A^{\circ(-1)})^{\circ(-1)} = A$ for a matrix with strictly positive entries. -/
theorem hadamardInv_hadamardInv {A : Matrix m n ℝ} (hA : ∀ i j, 0 < A i j) :
    hadamardInv (hadamardInv A) = A := by
  ext i j
  exact inv_eq_of_mul_eq_one_right (inv_mul_cancel₀ (hA i j).ne')

end Hadamard

/-! ### 2. Closed Neighborhoods and Spanning-Tree Characterizations -/

section ClosedNeighborhood

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Closed neighborhood $\mathcal{N}_i = \{i\} \cup \{j \in V \mid G.\mathrm{Adj}\ i\ j\}$ grouping
agent $i$ together with its immediate neighbors in $G$. -/
def closedNeighborhood (i : V) : Finset V :=
  insert i (G.neighborFinset i)

/-- Defining representation of `closedNeighborhood`. -/
theorem closedNeighborhood_def (i : V) :
    closedNeighborhood G i = insert i (G.neighborFinset i) := rfl

@[simp, grind =]
theorem mem_closedNeighborhood_iff {i j : V} :
    j ∈ closedNeighborhood G i ↔ j = i ∨ G.Adj i j := by
  simp [closedNeighborhood]

/-- Every agent belongs to its own closed neighborhood. -/
theorem self_mem_closedNeighborhood (i : V) : i ∈ closedNeighborhood G i :=
  Finset.mem_insert_self i (G.neighborFinset i)

/-- Every immediate neighbor of agent $i$ belongs to `closedNeighborhood G i`. -/
theorem neighbor_mem_closedNeighborhood {i j : V} (h : G.Adj i j) :
    j ∈ closedNeighborhood G i :=
  (mem_closedNeighborhood_iff G).mpr (Or.inr h)

/-- The cardinality of the closed neighborhood $\mathcal{N}_i$ equals $\deg_G(i) + 1$. -/
theorem card_closedNeighborhood_eq_degree_add_one (i : V) :
    (closedNeighborhood G i).card = G.degree i + 1 := by
  rw [closedNeighborhood, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self i),
    G.card_neighborFinset_eq_degree]

/-- Every closed neighborhood has strictly positive cardinality. -/
theorem card_closedNeighborhood_pos (i : V) : 0 < (closedNeighborhood G i).card := by
  rw [card_closedNeighborhood_eq_degree_add_one]
  omega

end ClosedNeighborhood

section SpanningTree

variable {V : Type*} {G : SimpleGraph V}

/-- An undirected simple graph $G$ admits a root vertex reaching every vertex via undirected paths
if and only if $G$ is connected. -/
theorem exists_root_reachable_iff_connected :
    (∃ r : V, ∀ v : V, G.Reachable r v) ↔ G.Connected := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hG ↦ ?_⟩
  · have : Nonempty V := ⟨r⟩
    exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
  · obtain ⟨r⟩ := hG.nonempty
    exact ⟨r, fun v ↦ hG r v⟩

/-- An undirected simple graph $G$ is connected if and only if it contains a spanning tree
$T \le G$. -/
theorem connected_iff_exists_spanning_tree :
    G.Connected ↔ ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree :=
  ⟨SimpleGraph.Connected.exists_isTree_le, fun ⟨_, hTG, hT⟩ ↦ hT.connected.mono hTG⟩

end SpanningTree

/-! ### 3. Heterogeneous Agent Dynamics and Delayed-Packet State Prediction -/

section AgentDynamics

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Single-step linear state transition $A x + B u$ for an agent with state matrix
$A \in \mathbb{R}^{n \times n}$ and input matrix $B \in \mathbb{R}^{n \times m}$. -/
def agentStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) : n → ℝ :=
  A *ᵥ x + B *ᵥ u

/-- Defining representation of `agentStep`. -/
theorem agentStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) :
    agentStep A B x u = A *ᵥ x + B *ᵥ u := rfl

@[simp, grind =]
theorem agentStep_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u : m → ℝ) (c : n) :
    agentStep A B x u c = (A *ᵥ x) c + (B *ᵥ u) c := rfl

/-- One-step recursion of `Matrix.controlTrajectory` expressed via `agentStep`:
$x(k + 1) = A x(k) + B u(k)$. -/
theorem controlTrajectory_succ_eq_agentStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    Matrix.controlTrajectory A B x₀ u (k + 1) =
      agentStep A B (Matrix.controlTrajectory A B x₀ u k) (u k) := by
  rw [Matrix.controlTrajectory_succ, agentStep_def]

/-- Open-loop packet roll-out predictor propagating a delayed neighbor state $x_{\mathrm{del}}$
forward across $\hat{\tau}$ steps under the buffered control sequence $u_{\mathrm{pkt}}$ and known
neighbor matrices $(A_j, B_j)$. -/
def predictNeighborState (A_j : Matrix n n ℝ) (B_j : Matrix n m ℝ) (xDelayed : n → ℝ)
    (uPacket : ℕ → m → ℝ) (τHat : ℕ) : n → ℝ :=
  Matrix.controlTrajectory A_j B_j xDelayed uPacket τHat

/-- Defining representation of `predictNeighborState`. -/
theorem predictNeighborState_def (A_j : Matrix n n ℝ) (B_j : Matrix n m ℝ) (xDelayed : n → ℝ)
    (uPacket : ℕ → m → ℝ) (τHat : ℕ) :
    predictNeighborState A_j B_j xDelayed uPacket τHat =
      Matrix.controlTrajectory A_j B_j xDelayed uPacket τHat := rfl

@[simp, grind =]
theorem predictNeighborState_zero (A_j : Matrix n n ℝ) (B_j : Matrix n m ℝ) (xDelayed : n → ℝ)
    (uPacket : ℕ → m → ℝ) :
    predictNeighborState A_j B_j xDelayed uPacket 0 = xDelayed :=
  Matrix.controlTrajectory_zero A_j B_j xDelayed uPacket

@[simp, grind =]
theorem predictNeighborState_succ (A_j : Matrix n n ℝ) (B_j : Matrix n m ℝ) (xDelayed : n → ℝ)
    (uPacket : ℕ → m → ℝ) (τHat : ℕ) :
    predictNeighborState A_j B_j xDelayed uPacket (τHat + 1) =
      agentStep A_j B_j (predictNeighborState A_j B_j xDelayed uPacket τHat) (uPacket τHat) :=
  controlTrajectory_succ_eq_agentStep A_j B_j xDelayed uPacket τHat

end AgentDynamics

section NetworkPredictionError

variable {n m : Type*}

/-- Network-induced state prediction error $E_{ij}(k) = x_j(k) - \hat{x}_j(k)$ between the true
neighbor state and its local prediction. -/
def networkPredictionError (xTrue xHat : n → ℝ) : n → ℝ :=
  xTrue - xHat

/-- Defining representation of `networkPredictionError`. -/
theorem networkPredictionError_def (xTrue xHat : n → ℝ) :
    networkPredictionError xTrue xHat = xTrue - xHat := rfl

@[simp, grind =]
theorem networkPredictionError_apply (xTrue xHat : n → ℝ) (c : n) :
    networkPredictionError xTrue xHat c = xTrue c - xHat c := rfl

@[simp, grind =]
theorem networkPredictionError_self (x : n → ℝ) :
    networkPredictionError x x = 0 :=
  sub_self x

@[simp, grind =]
theorem networkPredictionError_eq_zero_iff {xTrue xHat : n → ℝ} :
    networkPredictionError xTrue xHat = 0 ↔ xTrue = xHat :=
  sub_eq_zero

/-- Exact delay-compensation state recovery: when a neighbor evolves via
$x_j = \mathrm{controlTrajectory}(A_j, B_j, x_0, u_j)$, the packet received at step $k \ge \tau$
contains $x_j(k - \tau)$ and the shifted input schedule $s \mapsto u_j(k - \tau + s)$, and the
predicted delay $\hat{\tau}$ equals $\tau$, the predictor recovers $x_j(k)$ exactly. -/
theorem predictNeighborState_eq_controlTrajectory_of_eq_delay [Fintype n] [Fintype m]
    {A_j : Matrix n n ℝ} {B_j : Matrix n m ℝ} {x₀ : n → ℝ} {u_j : ℕ → m → ℝ}
    {x_j : ℕ → n → ℝ} (hx_j : x_j = Matrix.controlTrajectory A_j B_j x₀ u_j)
    {k τ : ℕ} (hτ : τ ≤ k) {xDelayed : n → ℝ} (hxDelayed : xDelayed = x_j (k - τ))
    {uPacket : ℕ → m → ℝ} (huPacket : uPacket = fun s ↦ u_j (k - τ + s))
    {τHat : ℕ} (hτHat : τHat = τ) :
    predictNeighborState A_j B_j xDelayed uPacket τHat = x_j k := by
  subst hx_j hxDelayed huPacket hτHat
  rw [predictNeighborState_def, ← Matrix.controlTrajectory_add_time, Nat.sub_add_cancel hτ]

/-- When the predicted delay $\hat{\tau}$ matches the true packet delay $\tau \le k$ and the packet
carries the true delayed state and actuated inputs, the network prediction error $E_{ij}(k)$ is
identically zero. -/
theorem networkPredictionError_eq_zero_of_eq_delay [Fintype n] [Fintype m]
    {A_j : Matrix n n ℝ} {B_j : Matrix n m ℝ} {x₀ : n → ℝ} {u_j : ℕ → m → ℝ}
    {x_j : ℕ → n → ℝ} (hx_j : x_j = Matrix.controlTrajectory A_j B_j x₀ u_j)
    {k τ : ℕ} (hτ : τ ≤ k) {xDelayed : n → ℝ} (hxDelayed : xDelayed = x_j (k - τ))
    {uPacket : ℕ → m → ℝ} (huPacket : uPacket = fun s ↦ u_j (k - τ + s))
    {τHat : ℕ} (hτHat : τHat = τ) :
    networkPredictionError (x_j k) (predictNeighborState A_j B_j xDelayed uPacket τHat) = 0 := by
  rw [networkPredictionError_eq_zero_iff,
    predictNeighborState_eq_controlTrajectory_of_eq_delay hx_j hτ hxDelayed huPacket hτHat]

end NetworkPredictionError

/-! ### 4. Local Consensus Point, Error, Spread $\delta_{\max}$, and Horizon Cost -/

section LocalConsensus

variable {V n : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Local consensus point
$\delta_i = |\mathcal{N}_i|^{-1} (x_i + \sum_{j \in N_G(i)} \hat{x}_{ij})$ computed by agent $i$
from its own state $x_i$ and its predictions $\hat{x}_{ij}$ of neighboring states. -/
noncomputable def localConsensusPoint (x : V → n → ℝ) (xHat : V → V → n → ℝ) (i : V) : n → ℝ :=
  ((closedNeighborhood G i).card : ℝ)⁻¹ • (x i + ∑ j ∈ G.neighborFinset i, xHat i j)

/-- Defining representation of `localConsensusPoint`. -/
theorem localConsensusPoint_def (x : V → n → ℝ) (xHat : V → V → n → ℝ) (i : V) :
    localConsensusPoint G x xHat i =
      ((closedNeighborhood G i).card : ℝ)⁻¹ • (x i + ∑ j ∈ G.neighborFinset i, xHat i j) := rfl

@[simp, grind =]
theorem localConsensusPoint_apply (x : V → n → ℝ) (xHat : V → V → n → ℝ) (i : V) (c : n) :
    localConsensusPoint G x xHat i c =
      ((closedNeighborhood G i).card : ℝ)⁻¹ * (x i c + ∑ j ∈ G.neighborFinset i, xHat i j c) := by
  simp [localConsensusPoint]

/-- Local consensus error $e_i = x_i - \delta_i$ between agent $i$'s state and its local consensus
point. -/
noncomputable def localConsensusError (x : V → n → ℝ) (xHat : V → V → n → ℝ) (i : V) : n → ℝ :=
  x i - localConsensusPoint G x xHat i

/-- Defining representation of `localConsensusError`. -/
theorem localConsensusError_def (x : V → n → ℝ) (xHat : V → V → n → ℝ) (i : V) :
    localConsensusError G x xHat i = x i - localConsensusPoint G x xHat i := rfl

@[simp, grind =]
theorem localConsensusError_apply (x : V → n → ℝ) (xHat : V → V → n → ℝ) (i : V) (c : n) :
    localConsensusError G x xHat i c = x i c - localConsensusPoint G x xHat i c := rfl

@[simp, grind =]
theorem localConsensusError_eq_zero_iff {x : V → n → ℝ} {xHat : V → V → n → ℝ} {i : V} :
    localConsensusError G x xHat i = 0 ↔ x i = localConsensusPoint G x xHat i :=
  sub_eq_zero

end LocalConsensus

section MaxConsensusPointDiff

variable {V n : Type*} (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableEq V]
  [DecidableRel G.Adj] [Fintype n]

/-- Maximum pairwise Euclidean distance
$\delta_{\max} = \max_{r, s \in V} \|\delta_r - \delta_s\|_2$ between local consensus points across
all agents in the network. -/
noncomputable def maxConsensusPointDiff (x : V → n → ℝ) (xHat : V → V → n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
    ‖WithLp.toLp 2 (localConsensusPoint G x xHat p.1 - localConsensusPoint G x xHat p.2)‖

/-- Defining representation of `maxConsensusPointDiff`. -/
theorem maxConsensusPointDiff_def (x : V → n → ℝ) (xHat : V → V → n → ℝ) :
    maxConsensusPointDiff G x xHat =
      Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
        ‖WithLp.toLp 2 (localConsensusPoint G x xHat p.1 - localConsensusPoint G x xHat p.2)‖ := rfl

/-- Every pairwise Euclidean distance $\|\delta_r - \delta_s\|_2$ is bounded above by
`maxConsensusPointDiff G x xHat`. -/
theorem norm_localConsensusPoint_sub_le_maxConsensusPointDiff (x : V → n → ℝ)
    (xHat : V → V → n → ℝ) (r s : V) :
    ‖WithLp.toLp 2 (localConsensusPoint G x xHat r - localConsensusPoint G x xHat s)‖ ≤
      maxConsensusPointDiff G x xHat :=
  Finset.le_sup'
    (f := fun p : V × V ↦
      ‖WithLp.toLp 2 (localConsensusPoint G x xHat p.1 - localConsensusPoint G x xHat p.2)‖)
    (Finset.mem_univ (r, s))

@[simp, grind =]
theorem maxConsensusPointDiff_le_iff {x : V → n → ℝ} {xHat : V → V → n → ℝ} {b : ℝ} :
    maxConsensusPointDiff G x xHat ≤ b ↔
      ∀ r s : V,
        ‖WithLp.toLp 2 (localConsensusPoint G x xHat r - localConsensusPoint G x xHat s)‖ ≤ b := by
  simp [maxConsensusPointDiff, Prod.forall]

/-- The maximum pairwise consensus-point spread $\delta_{\max}$ is nonnegative. -/
theorem maxConsensusPointDiff_nonneg (x : V → n → ℝ) (xHat : V → V → n → ℝ) :
    0 ≤ maxConsensusPointDiff G x xHat := by
  obtain ⟨r⟩ := ‹Nonempty V›
  exact (norm_nonneg _).trans (norm_localConsensusPoint_sub_le_maxConsensusPointDiff G x xHat r r)

/-- $\delta_{\max} = 0$ if and only if all agents share the exact same local consensus point. -/
theorem maxConsensusPointDiff_eq_zero_iff {x : V → n → ℝ} {xHat : V → V → n → ℝ} :
    maxConsensusPointDiff G x xHat = 0 ↔
      ∀ r s : V, localConsensusPoint G x xHat r = localConsensusPoint G x xHat s := by
  rw [le_antisymm_iff, and_iff_left (maxConsensusPointDiff_nonneg G x xHat),
    maxConsensusPointDiff_le_iff]
  refine forall₂_congr fun r s ↦ ?_
  rw [norm_le_zero_iff, WithLp.toLp_eq_zero, sub_eq_zero]

end MaxConsensusPointDiff

section AgentHorizonCost

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Finite-horizon quadratic MPC cost
$j_i(k) = \sum_{p=1}^{N_\alpha} (e_i(k+p)^\top P e_i(k+p) + u_i(k+p)^\top Q u_i(k+p))$ over
prediction steps $p \in [1, N_\alpha]$. -/
def agentHorizonCost (P : Matrix n n ℝ) (Q : Matrix m m ℝ) (e : ℕ → n → ℝ) (u : ℕ → m → ℝ)
    (k N_α : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 1 N_α,
    (e (k + p) ⬝ᵥ (P *ᵥ e (k + p)) + u (k + p) ⬝ᵥ (Q *ᵥ u (k + p)))

/-- Defining representation of `agentHorizonCost`. -/
theorem agentHorizonCost_def (P : Matrix n n ℝ) (Q : Matrix m m ℝ) (e : ℕ → n → ℝ)
    (u : ℕ → m → ℝ) (k N_α : ℕ) :
    agentHorizonCost P Q e u k N_α =
      ∑ p ∈ Finset.Icc 1 N_α,
        (e (k + p) ⬝ᵥ (P *ᵥ e (k + p)) + u (k + p) ⬝ᵥ (Q *ᵥ u (k + p))) := rfl

@[simp, grind =]
theorem agentHorizonCost_zero_horizon (P : Matrix n n ℝ) (Q : Matrix m m ℝ) (e : ℕ → n → ℝ)
    (u : ℕ → m → ℝ) (k : ℕ) :
    agentHorizonCost P Q e u k 0 = 0 := by
  simp [agentHorizonCost]

/-- For positive semidefinite weighting matrices $P$ and $Q$, the finite-horizon agent cost
`agentHorizonCost P Q e u k N_α` is nonnegative. -/
theorem agentHorizonCost_nonneg {P : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (e : ℕ → n → ℝ) (u : ℕ → m → ℝ) (k N_α : ℕ) :
    0 ≤ agentHorizonCost P Q e u k N_α := by
  refine Finset.sum_nonneg fun p _ ↦ add_nonneg ?_ ?_
  · simpa [star_trivial] using hP.dotProduct_mulVec_nonneg (e (k + p))
  · simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (u (k + p))

/-- For positive definite weighting matrices $P$ and $Q$, the finite-horizon agent cost vanishes
if and only if both the error $e(k + p)$ and control input $u(k + p)$ vanish at every horizon step
$p \in [1, N_\alpha]$. -/
theorem agentHorizonCost_eq_zero_iff {P : Matrix n n ℝ} {Q : Matrix m m ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (e : ℕ → n → ℝ) (u : ℕ → m → ℝ) (k N_α : ℕ) :
    agentHorizonCost P Q e u k N_α = 0 ↔
      ∀ p ∈ Finset.Icc 1 N_α, e (k + p) = 0 ∧ u (k + p) = 0 := by
  have he_nn : ∀ p, 0 ≤ e (k + p) ⬝ᵥ (P *ᵥ e (k + p)) := fun p ↦ by
    simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (e (k + p))
  have hu_nn : ∀ p, 0 ≤ u (k + p) ⬝ᵥ (Q *ᵥ u (k + p)) := fun p ↦ by
    simpa [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (u (k + p))
  rw [agentHorizonCost_def,
    Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ add_nonneg (he_nn p) (hu_nn p)]
  refine forall₂_congr fun p _ ↦ ?_
  rw [add_eq_zero_iff_of_nonneg (he_nn p) (hu_nn p)]
  refine and_congr ?_ ?_
  · refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by simp [h]⟩
    have hpos : 0 < e (k + p) ⬝ᵥ (P *ᵥ e (k + p)) := by
      simpa [star_trivial] using hP.dotProduct_mulVec_pos hne
    linarith
  · refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by simp [h]⟩
    have hpos : 0 < u (k + p) ⬝ᵥ (Q *ᵥ u (k + p)) := by
      simpa [star_trivial] using hQ.dotProduct_mulVec_pos hne
    linarith

end AgentHorizonCost

/-! ### 5. Exact Laplacian Decomposition and Global Consensus Theorems -/

section LaplacianDecomposition

variable {V n : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Exact separation of topological disagreement and network prediction errors: scaling the local
consensus error $e_i$ by $|\mathcal{N}_i|$ equals the $i$-th row of the graph Laplacian applied to
$x$ plus the sum of neighbor prediction errors $E_{ij} = x_j - \hat{x}_{ij}$. -/
theorem card_smul_localConsensusError_eq_lapMatrix_add_sum_networkPredictionError
    (x : V → n → ℝ) (xHat : V → V → n → ℝ) (i : V) :
    ((closedNeighborhood G i).card : ℝ) • localConsensusError G x xHat i =
      (fun c ↦ (G.lapMatrix ℝ *ᵥ fun j ↦ x j c) i) +
        ∑ j ∈ G.neighborFinset i, networkPredictionError (x j) (xHat i j) := by
  have hcard_ne : ((closedNeighborhood G i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_closedNeighborhood_pos G i).ne'
  have hcard_eq : ((closedNeighborhood G i).card : ℝ) = (G.degree i : ℝ) + 1 := by
    exact_mod_cast card_closedNeighborhood_eq_degree_add_one G i
  ext c
  simp only [Pi.smul_apply, smul_eq_mul, localConsensusError_apply, localConsensusPoint_apply,
    Pi.add_apply, SimpleGraph.lapMatrix_mulVec_apply, Finset.sum_apply,
    networkPredictionError_apply, Finset.sum_sub_distrib]
  rw [mul_sub, mul_inv_cancel_left₀ hcard_ne, hcard_eq]
  ring

variable {G}

/-- When neighbor state predictions are exact on edges of a connected graph $G$, every agent's local
consensus error vanishes if and only if all agents share a single global consensus state. -/
theorem forall_localConsensusError_eq_zero_iff {x : V → n → ℝ} {xHat : V → V → n → ℝ}
    (hPred : ∀ i : V, ∀ j ∈ G.neighborFinset i, xHat i j = x j) (hG : G.Connected) :
    (∀ i : V, localConsensusError G x xHat i = 0) ↔ ∀ r s : V, x r = x s := by
  refine ⟨fun he r s ↦ ?_, fun hx i ↦ ?_⟩
  · ext c
    have hLap : G.lapMatrix ℝ *ᵥ (fun j ↦ x j c) = 0 := by
      ext i
      have hdecomp := congrFun
        (card_smul_localConsensusError_eq_lapMatrix_add_sum_networkPredictionError G x xHat i) c
      have hsum : ∑ j ∈ G.neighborFinset i, networkPredictionError (x j) (xHat i j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hPred i j hj, networkPredictionError_self]
      simpa [he i, hsum] using hdecomp.symm
    exact (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hLap) r s (hG r s)
  · have hcard_ne : ((closedNeighborhood G i).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_closedNeighborhood_pos G i).ne'
    have hdecomp :=
      card_smul_localConsensusError_eq_lapMatrix_add_sum_networkPredictionError G x xHat i
    have hsum : ∑ j ∈ G.neighborFinset i, networkPredictionError (x j) (xHat i j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hPred i j hj, networkPredictionError_self]
    have hLap : (fun c ↦ (G.lapMatrix ℝ *ᵥ fun j ↦ x j c) i) = 0 := by
      ext c
      rw [SimpleGraph.lapMatrix_mulVec_apply']
      exact Finset.sum_eq_zero fun j _ ↦ sub_eq_zero.mpr (congrFun (hx i j) c)
    rw [hLap, hsum, add_zero] at hdecomp
    exact (smul_eq_zero.mp hdecomp).resolve_left hcard_ne

/-- If agent $r$ has zero local consensus error, its local consensus point $\delta_r$ equals its
state $x_r$. -/
theorem localConsensusPoint_eq_self_of_localConsensusError_eq_zero {x : V → n → ℝ}
    {xHat : V → V → n → ℝ} {r : V} (hr : localConsensusError G x xHat r = 0) :
    localConsensusPoint G x xHat r = x r :=
  (localConsensusError_eq_zero_iff G).mp hr |>.symm

/-- Under exact neighbor predictions on a connected graph, vanishing of all local consensus errors
implies both $\delta_r = x_r$ for every agent $r$ and $\delta_{\max} = 0$. -/
theorem maxConsensusPointDiff_eq_zero_of_forall_localConsensusError_eq_zero [Nonempty V] [Fintype n]
    {x : V → n → ℝ} {xHat : V → V → n → ℝ}
    (hPred : ∀ i : V, ∀ j ∈ G.neighborFinset i, xHat i j = x j) (hG : G.Connected)
    (he : ∀ i : V, localConsensusError G x xHat i = 0) :
    (∀ r : V, localConsensusPoint G x xHat r = x r) ∧ maxConsensusPointDiff G x xHat = 0 := by
  have hself : ∀ r : V, localConsensusPoint G x xHat r = x r :=
    fun r ↦ localConsensusPoint_eq_self_of_localConsensusError_eq_zero (he r)
  have hglob : ∀ r s : V, x r = x s :=
    (forall_localConsensusError_eq_zero_iff hPred hG).mp he
  refine ⟨hself, (maxConsensusPointDiff_eq_zero_iff G).mpr fun r s ↦ ?_⟩
  rw [hself r, hself s, hglob r s]

end LaplacianDecomposition

section SharpnessAndAsymptoticConsensus

/-- Sharpness of the spanning-tree hypothesis: on the disconnected two-agent graph $\bot$, there
exist distinct agent states with exact neighbor predictions for which every local consensus error
vanishes identically while global consensus fails and $\delta_{\max} > 0$. -/
theorem exists_disconnected_localConsensusError_zero_ne :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧
      ∃ x : Fin 2 → Fin 1 → ℝ,
        (∀ i : Fin 2, localConsensusError (⊥ : SimpleGraph (Fin 2)) x (fun _ j ↦ x j) i = 0) ∧
          x 0 ≠ x 1 ∧
            0 < maxConsensusPointDiff (⊥ : SimpleGraph (Fin 2)) x (fun _ j ↦ x j) := by
  refine ⟨fun hconn ↦ ?_, ⟨fun i _ ↦ (i.val : ℝ), ?_, ?_, ?_⟩⟩
  · have h01 : (0 : Fin 2) = 1 := SimpleGraph.reachable_bot.mp (hconn 0 1)
    exact Fin.zero_ne_one h01
  · intro i
    ext c
    simp [closedNeighborhood]
  · intro h01
    have h := congrFun h01 0
    norm_num at h
  · set G₀ : SimpleGraph (Fin 2) := ⊥
    set x : Fin 2 → Fin 1 → ℝ := fun i _ ↦ (i.val : ℝ)
    refine lt_of_le_of_ne' (maxConsensusPointDiff_nonneg G₀ x (fun _ j ↦ x j)) fun hzero ↦ ?_
    have h01 := (maxConsensusPointDiff_eq_zero_iff G₀).mp hzero 0 1
    have hval := congrFun h01 0
    simp [G₀, x, closedNeighborhood] at hval

private lemma tendsto_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ a ∈ s, f a k) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_norm_toLp_zero_of_tendsto_zero {α : Type*} [Fintype α] {f : ℕ → α → ℝ}
    (hf : ∀ a : α, Filter.Tendsto (fun k ↦ f k a) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ‖WithLp.toLp 2 (f k)‖) Filter.atTop (nhds 0) := by
  have hsum : Filter.Tendsto (fun k ↦ ∑ a : α, ‖f k a‖ ^ 2) Filter.atTop (nhds 0) :=
    tendsto_sum_zero Finset.univ fun a _ ↦ by
      simpa using ((hf a).norm.pow 2)
  have hsqrt : Filter.Tendsto (fun k ↦ √(∑ a : α, ‖f k a‖ ^ 2)) Filter.atTop (nhds 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hsum
    rwa [Real.sqrt_zero, Function.comp_def] at hc
  refine hsqrt.congr fun k ↦ ?_
  rw [PiLp.norm_eq_of_L2]

private lemma tendsto_coord_zero_of_tendsto_norm_toLp_zero {α : Type*} [Fintype α] {f : ℕ → α → ℝ}
    (hf : Filter.Tendsto (fun k ↦ ‖WithLp.toLp 2 (f k)‖) Filter.atTop (nhds 0)) (a : α) :
    Filter.Tendsto (fun k ↦ f k a) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ PiLp.norm_apply_le (WithLp.toLp 2 (f k)) a) hf

private lemma tendsto_sub_zero_of_tendsto_lapMatrix_mulVec {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {z : ℕ → V → ℝ}
    (hLap : Filter.Tendsto (fun k ↦ G.lapMatrix ℝ *ᵥ z k) Filter.atTop (nhds 0)) (r s : V) :
    Filter.Tendsto (fun k ↦ z k r - z k s) Filter.atTop (nhds 0) := by
  by_cases hcard : 2 ≤ Fintype.card V
  · let L : Matrix V V ℝ := G.lapMatrix ℝ
    have hL_psd : L.PosSemidef := SimpleGraph.posSemidef_lapMatrix ℝ G
    have hL1 : L *ᵥ (fun _ ↦ 1) = 0 := SimpleGraph.lapMatrix_mulVec_one_eq_zero ℝ G
    have hL_ker : ∀ v : V → ℝ, L *ᵥ v = 0 → ∀ i j : V, v i = v j := fun v hv i j ↦
      (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hv) i j (hG i j)
    obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis (ι := V)
    let lam₂ : ℝ := Matrix.secondSmallestEigenvalue hL_psd.isHermitian hcard
    have hlam₂_pos : 0 < lam₂ := Matrix.secondSmallestEigenvalue_pos hL_psd hL1 hL_ker hcard
    let w : ℕ → Fin (Fintype.card V - 1) → ℝ := fun k ↦ Rᵀ *ᵥ z k
    let y : ℕ → V → ℝ := fun k ↦ R *ᵥ w k
    have hy_proj : ∀ k, y k = Matrix.consensusProjMatrix V *ᵥ z k :=
      fun k ↦ hR.mulVec_transpose_mulVec (z k)
    have hLy : ∀ k, L *ᵥ y k = L *ᵥ z k := fun k ↦ by
      have hy_sub : y k = z k - ((∑ j, z k j) / Fintype.card V) • fun _ ↦ 1 := by
        ext i
        rw [hy_proj k, Matrix.consensusProjMatrix_mulVec_apply]
        simp
      rw [hy_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, hL1, smul_zero, sub_zero]
    have hy_bound : ∀ k, ‖WithLp.toLp 2 (y k)‖ ≤ lam₂⁻¹ * ‖WithLp.toLp 2 (L *ᵥ z k)‖ := fun k ↦ by
      by_cases hynz : ‖WithLp.toLp 2 (y k)‖ = 0
      · rw [hynz]; positivity
      · have hray := (Matrix.reducedMatrix_rayleigh_sandwich hL_psd hL1 hL_ker hcard hR (w k)).1
        have hquad : w k ⬝ᵥ ((Rᵀ * L * R) *ᵥ w k) = y k ⬝ᵥ (L *ᵥ z k) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          change y k ⬝ᵥ (L *ᵥ y k) = y k ⬝ᵥ (L *ᵥ z k)
          rw [hLy k]
        have hww : w k ⬝ᵥ w k = ‖WithLp.toLp 2 (y k)‖ ^ 2 := by
          rw [← hR.dotProduct_mulVec_self (w k), PiLp.norm_sq_eq_of_L2]
          simp [y, dotProduct, sq]
        have hcs : y k ⬝ᵥ (L *ᵥ z k) ≤ ‖WithLp.toLp 2 (y k)‖ * ‖WithLp.toLp 2 (L *ᵥ z k)‖ := by
          have hinner : y k ⬝ᵥ (L *ᵥ z k) =
              @inner ℝ (EuclideanSpace ℝ V) _ (WithLp.toLp 2 (y k))
                (WithLp.toLp 2 (L *ᵥ z k)) := by
            simp [PiLp.inner_apply, dotProduct, mul_comm]
          rw [hinner]
          exact real_inner_le_norm _ _
        rw [hquad, hww] at hray
        have hy_pos : 0 < ‖WithLp.toLp 2 (y k)‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hynz)
        have hmul : lam₂ * ‖WithLp.toLp 2 (y k)‖ ≤ ‖WithLp.toLp 2 (L *ᵥ z k)‖ := by
          nlinarith [hray.trans hcs]
        exact (le_inv_mul_iff₀ hlam₂_pos).mpr hmul
    have hLz_norm : Filter.Tendsto (fun k ↦ ‖WithLp.toLp 2 (L *ᵥ z k)‖)
        Filter.atTop (nhds 0) :=
      tendsto_norm_toLp_zero_of_tendsto_zero (tendsto_pi_nhds.mp hLap)
    have hy_norm : Filter.Tendsto (fun k ↦ ‖WithLp.toLp 2 (y k)‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hy_bound ?_
      simpa using hLz_norm.const_mul lam₂⁻¹
    have hyr := tendsto_coord_zero_of_tendsto_norm_toLp_zero hy_norm r
    have hys := tendsto_coord_zero_of_tendsto_norm_toLp_zero hy_norm s
    have hdiff_eq : ∀ k, z k r - z k s = y k r - y k s := fun k ↦ by
      rw [hy_proj k, Matrix.consensusProjMatrix_mulVec_apply,
        Matrix.consensusProjMatrix_mulVec_apply]
      ring
    simpa [hdiff_eq] using hyr.sub hys
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hrs : r = s := Subsingleton.elim r s
    subst hrs
    simp

private lemma sub_eq_of_eq_add_real {a b c : ℝ} (h : a = b + c) : a - c = b := by
  linarith

private lemma sub_sub_add_sub_cancel_real (a b d₁ d₂ : ℝ) :
    (a - b) - (a - d₁) + (b - d₂) = d₁ - d₂ := by
  ring

private lemma tendsto_coord_sub_zero_of_tendsto_errors {V n : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (x : ℕ → V → n → ℝ) (xHat : ℕ → V → V → n → ℝ)
    (he : ∀ i : V, Filter.Tendsto (fun k ↦ localConsensusError G (x k) (xHat k) i)
      Filter.atTop (nhds 0))
    (hE : ∀ i : V, ∀ j ∈ G.neighborFinset i,
      Filter.Tendsto (fun k ↦ networkPredictionError (x k j) (xHat k i j))
        Filter.atTop (nhds 0))
    (r s : V) (c : n) :
    Filter.Tendsto (fun k ↦ x k r c - x k s c) Filter.atTop (nhds 0) := by
  have hLap : Filter.Tendsto (fun k ↦ G.lapMatrix ℝ *ᵥ fun j ↦ x k j c)
      Filter.atTop (nhds 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simp only [Pi.zero_apply]
    have hc : Filter.Tendsto (fun k ↦ localConsensusError G (x k) (xHat k) i c)
        Filter.atTop (nhds 0) := by
      have h0 := (tendsto_pi_nhds.mp (he i)) c
      rwa [Pi.zero_apply] at h0
    have hei : Filter.Tendsto
        (fun k ↦ ((closedNeighborhood G i).card : ℝ) * localConsensusError G (x k) (xHat k) i c)
        Filter.atTop (nhds 0) := by
      have hm := hc.const_mul ((closedNeighborhood G i).card : ℝ)
      rwa [mul_zero] at hm
    have hEi : Filter.Tendsto
        (fun k ↦ ∑ j ∈ G.neighborFinset i, networkPredictionError (x k j) (xHat k i j) c)
        Filter.atTop (nhds 0) :=
      tendsto_sum_zero (G.neighborFinset i) fun j hj ↦ by
        have h0 := (tendsto_pi_nhds.mp (hE i j hj)) c
        rwa [Pi.zero_apply] at h0
    have hsub_tendsto : Filter.Tendsto
        (fun k ↦ ((closedNeighborhood G i).card : ℝ) * localConsensusError G (x k) (xHat k) i c -
          ∑ j ∈ G.neighborFinset i, networkPredictionError (x k j) (xHat k i j) c)
        Filter.atTop (nhds 0) := by
      have hs := hei.sub hEi
      rwa [sub_zero] at hs
    refine hsub_tendsto.congr fun k ↦ ?_
    have hdecomp := congrFun
      (card_smul_localConsensusError_eq_lapMatrix_add_sum_networkPredictionError
        G (x k) (xHat k) i) c
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply] at hdecomp
    exact sub_eq_of_eq_add_real hdecomp
  exact tendsto_sub_zero_of_tendsto_lapMatrix_mulVec hG hLap r s

private lemma tendsto_sup'_zero {α : Type*} (s : Finset α) (hs : s.Nonempty) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ s.sup' hs fun a ↦ f a k) Filter.atTop (nhds 0) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have ha_tendsto := hf a (Finset.mem_cons_self a t)
    have ht_tendsto := ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)
    have hmax := ha_tendsto.max ht_tendsto
    rw [max_self] at hmax
    exact hmax.congr fun k ↦ (Finset.sup'_cons ht (fun b ↦ f b k)).symm

private lemma tendsto_maxConsensusPointDiff_zero_of_tendsto_coord {V n : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] [Fintype n] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : ℕ → V → n → ℝ) (xHat : ℕ → V → V → n → ℝ)
    (hx_coord : ∀ (r s : V) (c : n), Filter.Tendsto (fun k ↦ x k r c - x k s c)
      Filter.atTop (nhds 0))
    (he : ∀ i : V, Filter.Tendsto (fun k ↦ localConsensusError G (x k) (xHat k) i)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ maxConsensusPointDiff G (x k) (xHat k)) Filter.atTop (nhds 0) := by
  refine tendsto_sup'_zero Finset.univ Finset.univ_nonempty fun p _ ↦ ?_
  refine tendsto_norm_toLp_zero_of_tendsto_zero fun c ↦ ?_
  have hxd := hx_coord p.1 p.2 c
  have he1 : Filter.Tendsto (fun k ↦ localConsensusError G (x k) (xHat k) p.1 c)
      Filter.atTop (nhds 0) := by
    have h0 := (tendsto_pi_nhds.mp (he p.1)) c
    rwa [Pi.zero_apply] at h0
  have he2 : Filter.Tendsto (fun k ↦ localConsensusError G (x k) (xHat k) p.2 c)
      Filter.atTop (nhds 0) := by
    have h0 := (tendsto_pi_nhds.mp (he p.2)) c
    rwa [Pi.zero_apply] at h0
  have hlin : Filter.Tendsto
      (fun k ↦ (x k p.1 c - x k p.2 c) - localConsensusError G (x k) (xHat k) p.1 c +
        localConsensusError G (x k) (xHat k) p.2 c)
      Filter.atTop (nhds 0) := by
    have ha := (hxd.sub he1).add he2
    rwa [sub_zero, add_zero] at ha
  refine hlin.congr fun k ↦ ?_
  simp only [Pi.sub_apply, localConsensusError_apply]
  exact sub_sub_add_sub_cancel_real _ _ _ _

/-- Asymptotic global consensus on a connected graph: if every agent's local consensus error
$e_i(k) \to 0$ and every neighbor state prediction error $E_{ij}(k) \to 0$ as $k \to \infty$, then
all pairwise state differences $x_r(k) - x_s(k) \to 0$ and the consensus-point spread
$\delta_{\max}(k) \to 0$ (without assuming boundedness of the individual trajectories $x_i(k)$). -/
theorem tendsto_sub_zero_and_maxConsensusPointDiff_zero_of_tendsto_localConsensusError
    {V n : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [Fintype n]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (x : ℕ → V → n → ℝ) (xHat : ℕ → V → V → n → ℝ)
    (he : ∀ i : V, Filter.Tendsto (fun k ↦ localConsensusError G (x k) (xHat k) i)
      Filter.atTop (nhds 0))
    (hE : ∀ i : V, ∀ j ∈ G.neighborFinset i,
      Filter.Tendsto (fun k ↦ networkPredictionError (x k j) (xHat k i j))
        Filter.atTop (nhds 0)) :
    (∀ r s : V, Filter.Tendsto (fun k ↦ x k r - x k s) Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun k ↦ maxConsensusPointDiff G (x k) (xHat k)) Filter.atTop (nhds 0) := by
  have hx_coord := tendsto_coord_sub_zero_of_tendsto_errors G hG x xHat he hE
  refine ⟨fun r s ↦ tendsto_pi_nhds.mpr fun c ↦ ?_,
    tendsto_maxConsensusPointDiff_zero_of_tendsto_coord G x xHat hx_coord he⟩
  rw [Pi.zero_apply]
  exact (hx_coord r s c).congr fun k ↦ (Pi.sub_apply (x k r) (x k s) c).symm

end SharpnessAndAsymptoticConsensus

/-! ### 6. Concrete Benchmark Graphs from the Paper -/

section BenchmarkGraphs

/-- Three-agent communication graph on `Fin 3` with hub `0` adjacent to `1` and `2`
(`\label{fig1}`, `\label{tab1}`). -/
def tableOneGraph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i _ ↦ i = 0

/-- Defining representation of `tableOneGraph`. -/
theorem tableOneGraph_def :
    tableOneGraph = SimpleGraph.fromRel fun i _ ↦ i = 0 := rfl

/-- Decidable adjacency relation on `tableOneGraph`. -/
instance instDecidableRelTableOneGraphAdj : DecidableRel tableOneGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun i _ : Fin 3 ↦ i = 0).Adj)

@[simp, grind =]
theorem tableOneGraph_adj (u v : Fin 3) :
    tableOneGraph.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) :=
  Iff.rfl

/-- `tableOneGraph` is connected. -/
theorem tableOneGraph_connected : tableOneGraph.Connected :=
  exists_root_reachable_iff_connected.mp ⟨0, fun v ↦ by
    by_cases hv : v = 0
    · subst hv; exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ⟨Ne.symm hv, Or.inl rfl⟩⟩

/-- Closed neighborhood $\mathcal{N}_1 = \{0, 1, 2\}$ of agent `0` in `tableOneGraph`. -/
theorem closedNeighborhood_tableOneGraph_zero :
    closedNeighborhood tableOneGraph 0 = {0, 1, 2} := by
  decide

/-- Closed neighborhood $\mathcal{N}_2 = \{0, 1\}$ of agent `1` in `tableOneGraph`. -/
theorem closedNeighborhood_tableOneGraph_one :
    closedNeighborhood tableOneGraph 1 = {0, 1} := by
  decide

/-- Closed neighborhood $\mathcal{N}_3 = \{0, 2\}$ of agent `2` in `tableOneGraph`. -/
theorem closedNeighborhood_tableOneGraph_two :
    closedNeighborhood tableOneGraph 2 = {0, 2} := by
  decide

/-- Centralized 9-agent star graph on `Fin 9` with hub `0` adjacent to every agent `j ≠ 0`
(`\label{q1}`). -/
def exampleOneStarGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun i _ ↦ i = 0

/-- Defining representation of `exampleOneStarGraph`. -/
theorem exampleOneStarGraph_def :
    exampleOneStarGraph = SimpleGraph.fromRel fun i _ ↦ i = 0 := rfl

/-- Decidable adjacency relation on `exampleOneStarGraph`. -/
instance instDecidableRelExampleOneStarGraphAdj : DecidableRel exampleOneStarGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun i _ : Fin 9 ↦ i = 0).Adj)

@[simp, grind =]
theorem exampleOneStarGraph_adj (u v : Fin 9) :
    exampleOneStarGraph.Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) :=
  Iff.rfl

/-- The centralized 9-agent star graph `exampleOneStarGraph` is connected. -/
theorem exampleOneStarGraph_connected : exampleOneStarGraph.Connected :=
  exists_root_reachable_iff_connected.mp ⟨0, fun v ↦ by
    by_cases hv : v = 0
    · subst hv; exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ⟨Ne.symm hv, Or.inl rfl⟩⟩

/-- In the centralized star graph `exampleOneStarGraph`, the hub `0` observes the entire network
(`closedNeighborhood exampleOneStarGraph 0 = Finset.univ`). -/
theorem closedNeighborhood_exampleOneStarGraph_zero :
    closedNeighborhood exampleOneStarGraph 0 = Finset.univ := by
  ext v
  by_cases hv : v = 0 <;> simp [hv, eq_comm]

/-- Distributed 7-agent cycle graph on `Fin 7` in which each agent communicates only with its two
adjacent cycle neighbors (`\label{q2}`). -/
def exampleTwoDistributedGraph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun i j : Fin 7 ↦ (i.val + 1) % 7 = j.val

/-- Defining representation of `exampleTwoDistributedGraph`. -/
theorem exampleTwoDistributedGraph_def :
    exampleTwoDistributedGraph =
      SimpleGraph.fromRel fun i j : Fin 7 ↦ (i.val + 1) % 7 = j.val := rfl

/-- Decidable adjacency relation on `exampleTwoDistributedGraph`. -/
instance instDecidableRelExampleTwoDistributedGraphAdj :
    DecidableRel exampleTwoDistributedGraph.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromRel fun i j : Fin 7 ↦ (i.val + 1) % 7 = j.val).Adj)

@[simp, grind =]
theorem exampleTwoDistributedGraph_adj (i j : Fin 7) :
    exampleTwoDistributedGraph.Adj i j ↔
      (i.val + 1) % 7 = j.val ∨ (j.val + 1) % 7 = i.val := by
  simp only [exampleTwoDistributedGraph, SimpleGraph.fromRel_adj, ne_eq, and_iff_right_iff_imp]
  rintro (h | h) rfl <;> omega

/-- The distributed 7-agent cycle graph `exampleTwoDistributedGraph` is connected. -/
theorem exampleTwoDistributedGraph_connected : exampleTwoDistributedGraph.Connected := by
  refine exists_root_reachable_iff_connected.mp ⟨0, fun ⟨m, hm⟩ ↦ ?_⟩
  induction m with
  | zero => exact SimpleGraph.Reachable.refl 0
  | succ m ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    rw [exampleTwoDistributedGraph_adj]
    left
    simp only
    omega

/-- Genuine distributedness of `exampleTwoDistributedGraph`: no single agent's closed neighborhood
contains all 7 agents (`closedNeighborhood exampleTwoDistributedGraph i ≠ Finset.univ`). -/
theorem closedNeighborhood_exampleTwoDistributedGraph_ne_univ (i : Fin 7) :
    closedNeighborhood exampleTwoDistributedGraph i ≠ Finset.univ := by
  intro h
  let j : Fin 7 := ⟨(i.val + 3) % 7, Nat.mod_lt _ (by omega)⟩
  have hj : j ∈ closedNeighborhood exampleTwoDistributedGraph i := h ▸ Finset.mem_univ j
  rw [mem_closedNeighborhood_iff, exampleTwoDistributedGraph_adj, Fin.ext_iff] at hj
  simp only [j] at hj
  omega

end BenchmarkGraphs

end Papers.arxiv_2512_03708
