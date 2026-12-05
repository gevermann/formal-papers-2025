module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2512_18540.SequenceOperators
public import Papers.arxiv_2512_18540.GraphNeuralNetwork
public import Papers.arxiv_2512_18540.DisturbanceFeedback
public import Papers.arxiv_2512_18540.GNNPerturbation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Networked Nonlinear Control, Distributed Stochastic Policies, and GNN Receptive Fields

Formalizes the remaining components of the networked nonlinear control and reinforcement learning
setup from John Cao and Luca Furieri, *"Distributed Control of Network Systems in the Space of
Stabilizing Graph Neural Network Policies"* (`arXiv:2512.18540v2`):

## Main declarations

- **Horizontal matrix stacking and $L$-hop receptive field**:
  `horizStack`, `horizStack_def`, `horizStack_apply`, `horizStack_perm_equivariant`,
  `elemNorm_horizStack_rpow`, `graphBall`, `mem_graphBall_zero`, `mem_graphBall_succ`,
  `self_mem_graphBall`, `closedNeighbors_subset_graphBall_one`, `graphBall_mono`,
  `gnnLayer_eq_of_closedNeighbors_eq`, `gnnHidden_eq_of_graphBall_eq`,
  `gnnForward_eq_of_graphBall_eq`.
- **Networked nonlinear subsystems and open-loop $\mathcal{L}_p$-stability**:
  `networkTransition`, `networkTransition_def`, `networkTransition_apply`, `networkPlantOp`,
  `networkPlantOp_def`, `isStrictlyCausalPlant_networkPlantOp`,
  `plantTrajectory_networkPlantOp_zero`, `plantTrajectory_networkPlantOp_succ`, `localPlantOp`,
  `localPlantOp_strictlyCausal`, `plantTrajectory_networkPlantOp_coord_eq`, `IsOpenLoopLpStable`,
  `isOpenLoopLpStable_def`, `isOpenLoopLpStable_iff`.
- **Distributed stochastic policies and closed-loop trajectory measure**:
  `CommHistory`, `GlobalHistory`, `commHistoryOfGlobal`, `DistributedPolicy`, `kernelPi`,
  `globalPolicyKernel`, `closedLoopStepKernel`, `closedLoopTrajMeasure`,
  `additiveNoiseStateKernel`, `discountedReturn`, `expectedDiscountedReturn`.
- **Multi-agent particle environment setup**:
  `AgentState2D`, `AgentState2D.pos`, `AgentState2D.vel`, `euclidDist2D`, `radiusCommGraph`,
  `agentStageReward`, `networkStageReward`, `baseProportionalControl`,
  `networkedControl_nonvacuity_witness`.

## Source correspondence

Compiled TeX (`ifacconf.tex`, `arXiv:2512.18540v2`):
- Section 1.3 & Section 2.3 (eq. (8)): `horizStack`, `elemNorm_horizStack_rpow`,
  `horizStack_perm_equivariant`, `graphBall`, `gnnForward_eq_of_graphBall_eq`.
- Section 2.1 (eqs. (1)–(4), Assumption 1 `\label{ass:open_loop stability}`):
  `networkTransition`, `networkPlantOp`, `localPlantOp`, `IsOpenLoopLpStable`.
- Section 2.2 (eqs. (5)–(7)): `CommHistory`, `DistributedPolicy`, `globalPolicyKernel`,
  `closedLoopStepKernel`, `closedLoopTrajMeasure`, `discountedReturn`, `expectedDiscountedReturn`.
- Section 4.1 (*Environment and Setup*): `AgentState2D`, `radiusCommGraph`, `agentStageReward`,
  `networkStageReward`, `baseProportionalControl`.
-/

@[expose] public section

open Finset Function Matrix MeasurableSpace MeasureTheory ProbabilityTheory Set

open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_18540

/-! ### 1. Horizontal matrix stacking and L-hop receptive field -/

section ReceptiveField

/-- Zero-padded horizontal stacking of heterogeneous node feature vectors `x i : Fin (n i) → ℝ`
into a matrix of dimension `V × Fin dMax` whenever `∀ i, n i ≤ dMax`. -/
def horizStack {V : Type*} {n : V → ℕ} {dMax : ℕ} (hn : ∀ i, n i ≤ dMax)
    (x : (i : V) → Fin (n i) → ℝ) : Matrix V (Fin dMax) ℝ :=
  Matrix.of fun i k ↦ ∑ m : Fin (n i), if Fin.castLE (hn i) m = k then x i m else 0

/-- Entrywise evaluation of `horizStack`. -/
@[simp, grind =]
theorem horizStack_apply {V : Type*} {n : V → ℕ} {dMax : ℕ} (hn : ∀ i, n i ≤ dMax)
    (x : (i : V) → Fin (n i) → ℝ) (i : V) (k : Fin dMax) :
    horizStack hn x i k = if h : k.val < n i then x i ⟨k.val, h⟩ else 0 := by
  change (∑ m : Fin (n i), if Fin.castLE (hn i) m = k then x i m else 0) = _
  by_cases hk : k.val < n i
  · rw [dite_eq_left hk]
    have hiff : ∀ m : Fin (n i), (Fin.castLE (hn i) m = k) ↔ (m = ⟨k.val, hk⟩) := by
      intro m
      simp [Fin.ext_iff]
    simp_rw [hiff]
    simp
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : Fin.castLE (hn i) m ≠ k := by
      intro heq
      have hval : m.val = k.val := congrArg Fin.val heq
      exact hk (hval ▸ m.isLt)
    simp [hne]

/-- Definitional equation for `horizStack`. -/
theorem horizStack_def {V : Type*} {n : V → ℕ} {dMax : ℕ} (hn : ∀ i, n i ≤ dMax)
    (x : (i : V) → Fin (n i) → ℝ) :
    horizStack hn x =
      Matrix.of fun i k ↦ if h : k.val < n i then x i ⟨k.val, h⟩ else 0 := by
  ext i k
  exact horizStack_apply hn x i k

/-- Horizontal stacking is equivariant under vertex permutations when all node dimensions agree
(`∀ i, n i = d`). -/
theorem horizStack_perm_equivariant {V : Type*} [Fintype V] [DecidableEq V]
    {n : V → ℕ} {d dMax : ℕ} (hnd : ∀ i, n i = d) (hn : ∀ i, n i ≤ dMax)
    (x : (i : V) → Fin (n i) → ℝ) (π : Equiv.Perm V) :
    Equiv.Perm.permMatrix ℝ π * horizStack hn x =
      horizStack hn (fun i k ↦ x (π i) (k.cast (by rw [hnd i, hnd (π i)]))) := by
  ext i j
  rw [permMatrix_mul_apply, horizStack_apply, horizStack_apply]
  by_cases hj : j.val < n i
  · have hj' : j.val < n (π i) := by rw [hnd (π i), ← hnd i]; exact hj
    rw [dite_eq_left hj', dite_eq_left hj]
    rfl
  · have hj' : ¬ j.val < n (π i) := by rw [hnd (π i), ← hnd i]; exact hj
    rw [dite_eq_right hj', dite_eq_right hj]

/-- The `p`-th power of the element-wise `p`-norm of `horizStack hn x` equals the sum of
`|x i k| ^ p` over all nodes and valid coordinates for `p ≠ 0`. -/
theorem elemNorm_horizStack_rpow {V : Type*} [Fintype V] {n : V → ℕ} {dMax : ℕ}
    (hn : ∀ i, n i ≤ dMax) (x : (i : V) → Fin (n i) → ℝ) {p : ℝ} (hp : p ≠ 0) :
    (elemNorm p (horizStack hn x)) ^ p = ∑ i : V, ∑ k : Fin (n i), |x i k| ^ p := by
  rw [elemNorm_def]
  have hnonneg : 0 ≤ ∑ i : V, ∑ j : Fin dMax, |horizStack hn x i j| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hp, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry : ∀ j : Fin dMax, |horizStack hn x i j| ^ p =
      ∑ k : Fin (n i), if Fin.castLE (hn i) k = j then |x i k| ^ p else 0 := by
    intro j
    rw [horizStack_apply]
    by_cases hj : j.val < n i
    · rw [dite_eq_left hj]
      have hiff : ∀ k : Fin (n i), (Fin.castLE (hn i) k = j) ↔ (k = ⟨j.val, hj⟩) := by
        intro k
        simp [Fin.ext_iff]
      simp_rw [hiff]
      simp
    · rw [dite_eq_right hj]
      simp only [abs_zero, Real.zero_rpow hp]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      have hne : Fin.castLE (hn i) k ≠ j := by
        intro heq
        exact hj ((congrArg Fin.val heq) ▸ k.isLt)
      simp [hne]
  simp_rw [hentry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- The `k`-hop closed neighborhood ball `graphBall G k i` around vertex `i` in `G`. -/
def graphBall {V : Type*} (G : SimpleGraph V) : ℕ → V → Set V
  | 0, i => {i}
  | k + 1, i => {j | ∃ u ∈ graphBall G k i, j = u ∨ G.Adj u j}

/-- Membership characterization of `graphBall G 0 i`. -/
@[simp, grind =]
theorem mem_graphBall_zero {V : Type*} (G : SimpleGraph V) (i j : V) :
    j ∈ graphBall G 0 i ↔ j = i := Iff.rfl

/-- Membership characterization of `graphBall G (k + 1) i`. -/
@[simp, grind =]
theorem mem_graphBall_succ {V : Type*} (G : SimpleGraph V) (k : ℕ) (i j : V) :
    j ∈ graphBall G (k + 1) i ↔ ∃ u ∈ graphBall G k i, j = u ∨ G.Adj u j := Iff.rfl

/-- Every vertex belongs to its own `k`-hop ball for every `k`. -/
theorem self_mem_graphBall {V : Type*} (G : SimpleGraph V) (k : ℕ) (i : V) :
    i ∈ graphBall G k i := by
  induction k with
  | zero => exact rfl
  | succ k ih => exact ⟨i, ih, Or.inl rfl⟩

/-- The `1`-hop closed neighborhood `closedNeighbors G i` is contained in `graphBall G 1 i`. -/
theorem closedNeighbors_subset_graphBall_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) :
    (closedNeighbors G i : Set V) ⊆ graphBall G 1 i := by
  intro j hj
  rw [Finset.mem_coe, mem_closedNeighbors_iff] at hj
  exact ⟨i, self_mem_graphBall G 0 i, hj⟩

/-- Monotonicity of `graphBall` in the hop radius:
`k ≤ m` implies `graphBall G k i ⊆ graphBall G m i`. -/
theorem graphBall_mono {V : Type*} (G : SimpleGraph V) {k m : ℕ} (hkm : k ≤ m) (i : V) :
    graphBall G k i ⊆ graphBall G m i := by
  induction hkm with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    intro j hj
    exact ⟨j, ih hj, Or.inl rfl⟩

private theorem graphBall_trans {V : Type*} (G : SimpleGraph V) {k m : ℕ} {i u j : V}
    (hu : u ∈ graphBall G k i) (hj : j ∈ graphBall G m u) :
    j ∈ graphBall G (k + m) i := by
  induction m generalizing j with
  | zero =>
    rw [mem_graphBall_zero] at hj
    simpa [hj] using hu
  | succ m ih =>
    rw [mem_graphBall_succ] at hj
    obtain ⟨v, hv, hjv⟩ := hj
    exact ⟨v, ih hv, hjv⟩

/-- Symmetry of `k`-hop reachability on an undirected simple graph:
`j ∈ graphBall G k i ↔ i ∈ graphBall G k j`. -/
theorem mem_graphBall_comm {V : Type*} (G : SimpleGraph V) (k : ℕ) (i j : V) :
    j ∈ graphBall G k i ↔ i ∈ graphBall G k j := by
  have hdir : ∀ a b : V, b ∈ graphBall G k a → a ∈ graphBall G k b := by
    induction k with
    | zero =>
      intro a b hab
      rw [mem_graphBall_zero] at hab ⊢
      exact hab.symm
    | succ k ih =>
      intro a b hab
      rw [mem_graphBall_succ] at hab
      obtain ⟨u, hu, hbu⟩ := hab
      have hu1 : u ∈ graphBall G 1 b :=
        ⟨b, self_mem_graphBall G 0 b, hbu.imp Eq.symm fun h ↦ (G.adj_comm u b).mp h⟩
      have ha : a ∈ graphBall G (1 + k) b := graphBall_trans G hu1 (ih a u hu)
      simpa [Nat.add_comm] using ha
  exact ⟨hdir i j, hdir j i⟩

/-- A single GNN layer output at node `i` depends only on the hidden features in
`closedNeighbors G i` whenever `S` has graph support `G`. -/
theorem gnnLayer_eq_of_closedNeighbors_eq {V : Type*} [Fintype V] [DecidableEq V]
    {d₁ d₂ : ℕ} (σ : ℝ → ℝ) (G : SimpleGraph V) {S : Matrix V V ℝ}
    (hS : IsGraphSupport G S) (W B : Matrix (Fin d₁) (Fin d₂) ℝ)
    (H₁ H₂ : Matrix V (Fin d₁) ℝ) (i : V)
    (hH : ∀ j ∈ closedNeighbors G i, H₁ j = H₂ j) :
    gnnLayer σ S W B H₁ i = gnnLayer σ S W B H₂ i := by
  ext c
  rw [gnnLayer_apply, gnnLayer_apply]
  congr 1
  simp only [Matrix.add_apply, Matrix.mul_apply]
  have hself : H₁ i = H₂ i := hH i (self_mem_closedNeighbors G i)
  have hB : (∑ k : Fin d₁, H₁ i k * B k c) = ∑ k : Fin d₁, H₂ i k * B k c := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [congrFun hself k]
  have hW : (∑ k : Fin d₁, (∑ j : V, S i j * H₁ j k) * W k c) =
      ∑ k : Fin d₁, (∑ j : V, S i j * H₂ j k) * W k c := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ closedNeighbors G i
    · rw [congrFun (hH j hj) k]
    · rw [(isGraphSupport_def G S).mp hS i j hj, zero_mul, zero_mul]
  rw [hW, hB]

/-- The `l`-th hidden layer embedding at node `i` of an `L`-layer GNN depends only on input features
within `graphBall G l.val i`. -/
theorem gnnHidden_eq_of_graphBall_eq {V : Type*} [Fintype V] [DecidableEq V]
    (σ : ℝ → ℝ) (G : SimpleGraph V) {S : Matrix V V ℝ} (hS : IsGraphSupport G S)
    {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    (X₁ X₂ : Matrix V (Fin (F 0)) ℝ) (l : Fin (L + 1)) (i : V)
    (hX : ∀ j ∈ graphBall G l.val i, X₁ j = X₂ j) :
    gnnHidden σ S θ X₁ l i = gnnHidden σ S θ X₂ l i := by
  induction l using Fin.induction generalizing i with
  | zero =>
    rw [gnnHidden_zero, gnnHidden_zero]
    exact hX i (self_mem_graphBall G 0 i)
  | succ l ih =>
    rw [gnnHidden_succ, gnnHidden_succ]
    refine gnnLayer_eq_of_closedNeighbors_eq σ G hS (θ.weights l) (θ.biases l) _ _ i
      fun u hu ↦ ?_
    refine ih u fun j hj ↦ hX j ?_
    have hu1 : u ∈ graphBall G 1 i := closedNeighbors_subset_graphBall_one G i hu
    have hj' : j ∈ graphBall G (1 + l.castSucc.val) i := graphBall_trans G hu1 hj
    simpa [Nat.add_comm] using hj'

/-- Receptive-field locality of an `L`-layer GNN: if `S` has graph support `G` and two input
feature matrices `X₁` and `X₂` agree on `graphBall G L i`, then `gnnForward σ S θ X₁ i` equals
`gnnForward σ S θ X₂ i`. -/
theorem gnnForward_eq_of_graphBall_eq {V : Type*} [Fintype V] [DecidableEq V]
    (σ : ℝ → ℝ) (G : SimpleGraph V) {S : Matrix V V ℝ} (hS : IsGraphSupport G S)
    {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    (X₁ X₂ : Matrix V (Fin (F 0)) ℝ) (i : V)
    (hX : ∀ j ∈ graphBall G L i, X₁ j = X₂ j) :
    gnnForward σ S θ X₁ i = gnnForward σ S θ X₂ i :=
  gnnHidden_eq_of_graphBall_eq σ G hS θ X₁ X₂ (Fin.last L) i hX

end ReceptiveField

/-! ### 2. Networked nonlinear subsystems and open-loop L_p-stability -/

section NetworkedPlant

/-- Global one-step transition function induced by local subsystem maps `fLoc` coupled via the
dynamical graph `Gd`. -/
def networkTransition {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*}
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i)
    (x : (i : Vd) → X i) (u : (i : Vd) → U i) (i : Vd) : X i :=
  fLoc i (fun j ↦ x j.1) (u i)

/-- Definitional equation for `networkTransition`. -/
theorem networkTransition_def {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*}
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i)
    (x : (i : Vd) → X i) (u : (i : Vd) → U i) :
    networkTransition Gd fLoc x u = fun i ↦ fLoc i (fun j ↦ x j.1) (u i) := rfl

/-- Pointwise evaluation of `networkTransition`. -/
@[simp, grind =]
theorem networkTransition_apply {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*}
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i)
    (x : (i : Vd) → X i) (u : (i : Vd) → U i) (i : Vd) :
    networkTransition Gd fLoc x u i = fLoc i (fun j ↦ x j.1) (u i) := rfl

/-- Strictly causal global nonlinear plant operator induced by local subsystem dynamics `fLoc` on
the dynamical coupling graph `Gd`. -/
def networkPlantOp {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*} [∀ i, Zero (X i)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i) :
    (ℕ → (i : Vd) → X i) → (ℕ → (i : Vd) → U i) → (ℕ → (i : Vd) → X i) :=
  shiftDynamicsOp (fun _ ↦ networkTransition Gd fLoc)

/-- Definitional equation for `networkPlantOp`. -/
theorem networkPlantOp_def {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*} [∀ i, Zero (X i)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i) :
    networkPlantOp Gd fLoc = shiftDynamicsOp (fun _ ↦ networkTransition Gd fLoc) := rfl

/-- `networkPlantOp Gd fLoc` is a strictly causal plant. -/
theorem isStrictlyCausalPlant_networkPlantOp {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*} [∀ i, Zero (X i)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i) :
    IsStrictlyCausalPlant (networkPlantOp Gd fLoc) :=
  isStrictlyCausalPlant_shiftDynamicsOp _

/-- Initial condition `x 0 i = w 0 i` of the networked plant trajectory. -/
theorem plantTrajectory_networkPlantOp_zero {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*} [∀ i, AddZeroClass (X i)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i)
    (u : ℕ → (i : Vd) → U i) (w : ℕ → (i : Vd) → X i) (i : Vd) :
    plantTrajectory (networkPlantOp Gd fLoc) u w 0 i = w 0 i := by
  rw [networkPlantOp_def, plantTrajectory_shiftDynamicsOp_eq_stateRollout,
    PaperLib.Dynamics.stateRollout_zero]

/-- One-step local subsystem transition `x (t + 1) i = fLoc i (fun j ↦ x t j.1) (u t i) +
w (t + 1) i` of the networked plant trajectory. -/
theorem plantTrajectory_networkPlantOp_succ {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*} [∀ i, AddZeroClass (X i)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i)
    (u : ℕ → (i : Vd) → U i) (w : ℕ → (i : Vd) → X i) (t : ℕ) (i : Vd) :
    plantTrajectory (networkPlantOp Gd fLoc) u w (t + 1) i =
      fLoc i (fun j ↦ plantTrajectory (networkPlantOp Gd fLoc) u w t j.1) (u t i) +
        w (t + 1) i := by
  rw [networkPlantOp_def, plantTrajectory_shiftDynamicsOp_eq_stateRollout,
    PaperLib.Dynamics.stateRollout_succ]
  rfl

/-- Global operator identity `x = F(x, u) + w` for the networked plant trajectory. -/
theorem plantTrajectory_networkPlantOp_eq {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*} [∀ i, AddZeroClass (X i)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i)
    (u : ℕ → (i : Vd) → U i) (w : ℕ → (i : Vd) → X i) (t : ℕ) :
    plantTrajectory (networkPlantOp Gd fLoc) u w t =
      networkPlantOp Gd fLoc (plantTrajectory (networkPlantOp Gd fLoc) u w) u t + w t :=
  plantTrajectory_eq (isStrictlyCausalPlant_networkPlantOp Gd fLoc) u w t

/-- Strictly causal local subsystem sequence operator `F^[i]` acting on neighborhood state
trajectories and local control sequences. -/
def localPlantOp {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*} [∀ i, Zero (X i)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i) (i : Vd)
    (xLoc : ℕ → (j : closedNeighbors Gd i) → X j) (ui : ℕ → U i) : ℕ → X i
  | 0 => 0
  | k + 1 => fLoc i (xLoc k) (ui k)

/-- Initial value of `localPlantOp` at `t = 0`. -/
@[simp, grind =]
theorem localPlantOp_zero {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*} [∀ i, Zero (X i)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i) (i : Vd)
    (xLoc : ℕ → (j : closedNeighbors Gd i) → X j) (ui : ℕ → U i) :
    localPlantOp Gd fLoc i xLoc ui 0 = 0 := rfl

/-- One-step evaluation of `localPlantOp` at `t = k + 1`. -/
@[simp, grind =]
theorem localPlantOp_succ {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*} [∀ i, Zero (X i)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i) (i : Vd)
    (xLoc : ℕ → (j : closedNeighbors Gd i) → X j) (ui : ℕ → U i) (k : ℕ) :
    localPlantOp Gd fLoc i xLoc ui (k + 1) = fLoc i (xLoc k) (ui k) := rfl

/-- Each local subsystem sequence operator `localPlantOp Gd fLoc i` is strictly causal. -/
theorem localPlantOp_strictlyCausal {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*} [∀ i, Zero (X i)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i) (i : Vd) :
    ∀ x₁ x₂ u₁ u₂ t,
      (∀ s < t, x₁ s = x₂ s) → (∀ s < t, u₁ s = u₂ s) →
        localPlantOp Gd fLoc i x₁ u₁ t = localPlantOp Gd fLoc i x₂ u₂ t := by
  intro x₁ x₂ u₁ u₂ t hx hu
  cases t with
  | zero => rfl
  | succ k =>
    simp only [localPlantOp]
    rw [hx k (Nat.lt_succ_self k), hu k (Nat.lt_succ_self k)]

/-- Subsystem operator identity `x^[i] = F^[i](x^[N_{i,d}], u^[i]) + w^[i]` for every subsystem
`i : Vd` and time `t : ℕ`. -/
theorem plantTrajectory_networkPlantOp_coord_eq {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) {X U : Vd → Type*} [∀ i, AddZeroClass (X i)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X j) → U i → X i)
    (u : ℕ → (i : Vd) → U i) (w : ℕ → (i : Vd) → X i) (t : ℕ) (i : Vd) :
    let x := plantTrajectory (networkPlantOp Gd fLoc) u w
    x t i = localPlantOp Gd fLoc i (fun s j ↦ x s j.1) (fun s ↦ u s i) t + w t i := by
  intro x
  cases t with
  | zero =>
    simp [x, plantTrajectory_networkPlantOp_zero, localPlantOp]
  | succ k =>
    simp [x, plantTrajectory_networkPlantOp_succ, localPlantOp]

/-- Open-loop $\mathcal{L}_p$-stability of a plant `F`: the map `(u, w) ↦ plantTrajectory F u w`
is `IsLpStable p`. -/
def IsOpenLoopLpStable {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]
    (p : ℝ) (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) : Prop :=
  IsLpStable p (fun uw : ℕ → U × X ↦ plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw))

/-- Definitional equation for `IsOpenLoopLpStable`. -/
theorem isOpenLoopLpStable_def {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]
    (p : ℝ) (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) :
    IsOpenLoopLpStable p F =
      IsLpStable p (fun uw : ℕ → U × X ↦ plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw)) :=
  rfl

/-- Characterization of `IsOpenLoopLpStable`. -/
@[simp, grind =]
theorem isOpenLoopLpStable_iff {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]
    (p : ℝ) (F : (ℕ → X) → (ℕ → U) → (ℕ → X)) :
    IsOpenLoopLpStable p F ↔
      IsLpStable p (fun uw : ℕ → U × X ↦ plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw)) :=
  Iff.rfl

/-- Under `IsOpenLoopLpStable p F`, causal stabilizing state-feedback controllers are equivalent
at the trajectory level to `IsLpStable p` disturbance-feedback operators. -/
theorem theorem_1_of_isOpenLoopLpStable {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]
    {p : ℝ} {F : (ℕ → X) → (ℕ → U) → (ℕ → X)} (hF : IsStrictlyCausalPlant F)
    (hPlant : IsOpenLoopLpStable p F) (Φ : (ℕ → X) → (ℕ → X × U)) :
    (∃ π : (ℕ → X) → (ℕ → U), IsCausal π ∧
      IsLpStable p
        (fun w t ↦ (closedLoopState F π w t, π (closedLoopState F π w) t)) ∧
      ∀ w, Φ w = fun t ↦ (closedLoopState F π w t, π (closedLoopState F π w) t)) ↔
    (∃ M : (ℕ → X) → (ℕ → U), IsLpStable p M ∧
      ∀ w, Φ w = fun t ↦ (plantTrajectory F (M w) w t, M w t)) :=
  theorem_1_iff hF ((isOpenLoopLpStable_iff p F).mp hPlant) Φ

end NetworkedPlant

/-! ### 3. Distributed stochastic policies and closed-loop optimal control -/

section DistributedStochasticControl

/-- Local communication neighborhood history `(x_{t:0}^{N_i}, u_{t-1:0}^{N_i})` available to
node `i` in communication graph `Gc` at time `t`. -/
abbrev CommHistory {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    (Gc : SimpleGraph Vc) (X : Vc → Type*) (U : Vc → Type*) (t : ℕ) (i : Vc) : Type _ :=
  (Fin (t + 1) → (j : closedNeighbors Gc i) → X j) ×
    (Fin t → (j : closedNeighbors Gc i) → U j)

/-- Global trajectory history `(x_{t:0}, u_{t-1:0})` across all communication nodes `Vc` at time
`t`. -/
abbrev GlobalHistory {Vc : Type*} (X : Vc → Type*) (U : Vc → Type*) (t : ℕ) : Type _ :=
  (Fin (t + 1) → (j : Vc) → X j) × (Fin t → (j : Vc) → U j)

/-- Restriction of a global trajectory history at time `t` to the closed communication neighborhood
of node `i` in `Gc`. -/
def commHistoryOfGlobal {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    (Gc : SimpleGraph Vc) (X : Vc → Type*) (U : Vc → Type*) (t : ℕ) (i : Vc)
    (h : GlobalHistory X U t) : CommHistory Gc X U t i :=
  (fun s j ↦ h.1 s j.1, fun s j ↦ h.2 s j.1)

/-- Definitional equation for `commHistoryOfGlobal`. -/
theorem commHistoryOfGlobal_def {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    (Gc : SimpleGraph Vc) (X : Vc → Type*) (U : Vc → Type*) (t : ℕ) (i : Vc) :
    commHistoryOfGlobal Gc X U t i =
      fun h ↦ (fun s j ↦ h.1 s j.1, fun s j ↦ h.2 s j.1) := rfl

/-- `commHistoryOfGlobal` is measurable with respect to the product and Pi $\sigma$-algebras. -/
@[fun_prop]
theorem measurable_commHistoryOfGlobal {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    (Gc : SimpleGraph Vc) (X : Vc → Type*) (U : Vc → Type*)
    [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (U j)] (t : ℕ) (i : Vc) :
    Measurable (commHistoryOfGlobal Gc X U t i) := by
  rw [commHistoryOfGlobal_def]
  fun_prop

/-- A distributed stochastic policy over communication graph `Gc`: at each time `t` and node `i`,
a Markov kernel mapping local neighborhood history `CommHistory Gc X U t i` to a probability
distribution over `U i`. -/
structure DistributedPolicy {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    (Gc : SimpleGraph Vc) (X : Vc → Type*) (U : Vc → Type*)
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (U i)] where
  /-- Local stochastic control kernel for node `i` at time `t`. -/
  nodeKernel : (t : ℕ) → (i : Vc) → Kernel (CommHistory Gc X U t i) (U i)
  /-- Each local node policy kernel is a Markov kernel. -/
  [isMarkov : ∀ t i, IsMarkovKernel (nodeKernel t i)]

attribute [local instance] DistributedPolicy.isMarkov

/-- Product Markov kernel `a ↦ Measure.pi (fun i ↦ κ i a)` over a finite index type `ι`. -/
noncomputable def kernelPi {α ι : Type*} {β : ι → Type*} [Fintype ι]
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : (i : ι) → Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel α ((i : ι) → β i) where
  toFun a := Measure.pi (fun i ↦ κ i a)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    refine MeasurableSpace.induction_on_inter generateFrom_pi.symm isPiSystem_pi
      (by simp) ?_ ?_ ?_ s hs
    · rintro _ ⟨r, hr, rfl⟩
      have hpi : (fun a ↦ Measure.pi (fun i ↦ κ i a) (Set.pi Set.univ r)) =
          fun a ↦ ∏ i : ι, κ i a (r i) :=
        funext fun a ↦ Measure.pi_pi _ _
      rw [hpi]
      exact Finset.measurable_prod Finset.univ fun i _ ↦
        Kernel.measurable_coe (κ i) (hr i (Set.mem_univ i))
    · intro t mt ht
      have hcompl : (fun a ↦ Measure.pi (fun i ↦ κ i a) tᶜ) =
          fun a ↦ 1 - Measure.pi (fun i ↦ κ i a) t := by
        ext a
        rw [measure_compl mt (measure_ne_top (Measure.pi fun i ↦ κ i a) t), measure_univ]
      rw [hcompl]
      exact ht.const_sub 1
    · intro f disf mf hf
      have hunion : (fun a ↦ Measure.pi (fun i ↦ κ i a) (⋃ n, f n)) =
          fun a ↦ ∑' n, Measure.pi (fun i ↦ κ i a) (f n) :=
        funext fun a ↦ measure_iUnion disf mf
      rw [hunion]
      exact Measurable.tsum hf

/-- Pointwise evaluation of `kernelPi`. -/
@[simp]
theorem kernelPi_apply {α ι : Type*} {β : ι → Type*} [Fintype ι]
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : (i : ι) → Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] (a : α) :
    kernelPi κ a = Measure.pi (fun i ↦ κ i a) := rfl

instance instIsMarkovKernelKernelPi {α ι : Type*} {β : ι → Type*} [Fintype ι]
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : (i : ι) → Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (kernelPi κ) :=
  ⟨fun _ ↦ Measure.pi.instIsProbabilityMeasure _⟩

/-- Rectangle measure evaluation of `kernelPi`. -/
theorem kernelPi_pi {α ι : Type*} {β : ι → Type*} [Fintype ι]
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : (i : ι) → Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)]
    (a : α) (s : (i : ι) → Set (β i)) :
    kernelPi κ a (Set.pi Set.univ s) = ∏ i : ι, κ i a (s i) :=
  Measure.pi_pi _ _

/-- Global stochastic policy kernel at time `t` induced by a `DistributedPolicy` via `Kernel.comap`
onto local communication neighborhoods and `kernelPi` across all nodes `i : Vc`. -/
noncomputable def globalPolicyKernel {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    {Gc : SimpleGraph Vc} {X : Vc → Type*} {U : Vc → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (U i)]
    (π : DistributedPolicy Gc X U) (t : ℕ) :
    Kernel (GlobalHistory X U t) ((i : Vc) → U i) :=
  kernelPi fun i ↦
    (π.nodeKernel t i).comap (commHistoryOfGlobal Gc X U t i)
      (measurable_commHistoryOfGlobal Gc X U t i)

instance instIsMarkovKernelGlobalPolicyKernel {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    {Gc : SimpleGraph Vc} {X : Vc → Type*} {U : Vc → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (U i)]
    (π : DistributedPolicy Gc X U) (t : ℕ) :
    IsMarkovKernel (globalPolicyKernel π t) := by
  rw [globalPolicyKernel]
  exact instIsMarkovKernelKernelPi _

/-- Pointwise evaluation of `globalPolicyKernel`. -/
theorem globalPolicyKernel_apply {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    {Gc : SimpleGraph Vc} {X : Vc → Type*} {U : Vc → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (U i)]
    (π : DistributedPolicy Gc X U) (t : ℕ) (h : GlobalHistory X U t) :
    globalPolicyKernel π t h =
      Measure.pi (fun i ↦ π.nodeKernel t i (commHistoryOfGlobal Gc X U t i h)) := by
  ext s hs
  rw [globalPolicyKernel, kernelPi_apply]
  congr 1 with i

/-- Rectangle probability factorization of `globalPolicyKernel`. -/
theorem globalPolicyKernel_pi {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    {Gc : SimpleGraph Vc} {X : Vc → Type*} {U : Vc → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (U i)]
    (π : DistributedPolicy Gc X U) (t : ℕ) (h : GlobalHistory X U t)
    (s : (i : Vc) → Set (U i)) :
    globalPolicyKernel π t h (Set.pi Set.univ s) =
      ∏ i : Vc, π.nodeKernel t i (commHistoryOfGlobal Gc X U t i h) (s i) := by
  rw [globalPolicyKernel_apply, Measure.pi_pi]

/-- Extend a finite trajectory prefix up to time `n` with the next global state `x_{n+1}` to form
a `GlobalHistory X U (n + 1)`. -/
def extendGlobalHistory {Vc : Type*} (X U : Vc → Type*) (n : ℕ)
    (p : (Π _ : Finset.Iic n, ((i : Vc) → X i) × ((i : Vc) → U i)) × ((i : Vc) → X i)) :
    GlobalHistory X U (n + 1) :=
  (fun s ↦ if h : s.val ≤ n then (p.1 ⟨s.val, Finset.mem_Iic.mpr h⟩).1 else p.2,
   fun s ↦ (p.1 ⟨s.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp s.isLt)⟩).2)

/-- Measurability of `extendGlobalHistory`. -/
@[fun_prop]
theorem measurable_extendGlobalHistory {Vc : Type*} (X U : Vc → Type*)
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (U i)] (n : ℕ) :
    Measurable (extendGlobalHistory X U n) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun s ↦ ?_) (measurable_pi_iff.mpr fun s ↦ ?_)
  · by_cases hs : s.val ≤ n
    · have hfn : (fun p :
          (Π _ : Finset.Iic n, ((i : Vc) → X i) × ((i : Vc) → U i)) × ((i : Vc) → X i) ↦
          if h : s.val ≤ n then (p.1 ⟨s.val, Finset.mem_Iic.mpr h⟩).1 else p.2) =
          fun p ↦ (p.1 ⟨s.val, Finset.mem_Iic.mpr hs⟩).1 :=
        funext fun _ ↦ dite_eq_left hs
      rw [hfn]
      exact measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst)
    · have hfn : (fun p :
          (Π _ : Finset.Iic n, ((i : Vc) → X i) × ((i : Vc) → U i)) × ((i : Vc) → X i) ↦
          if h : s.val ≤ n then (p.1 ⟨s.val, Finset.mem_Iic.mpr h⟩).1 else p.2) =
          fun p ↦ p.2 :=
        funext fun _ ↦ dite_eq_right hs
      rw [hfn]
      exact measurable_snd
  · exact measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst)

/-- Embed an initial global state `x₀` into `GlobalHistory X U 0`. -/
def initGlobalHistory {Vc : Type*} (X U : Vc → Type*) (x₀ : (i : Vc) → X i) :
    GlobalHistory X U 0 :=
  (fun _ ↦ x₀, Fin.elim0)

/-- Measurability of `initGlobalHistory`. -/
@[fun_prop]
theorem measurable_initGlobalHistory {Vc : Type*} (X U : Vc → Type*)
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (U i)] :
    Measurable (initGlobalHistory X U) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_id)
    (measurable_pi_iff.mpr fun s ↦ s.elim0)

/-- One-step closed-loop transition kernel from trajectory prefix up to time `n` to the state-action
pair `(x_{n+1}, u_{n+1})` at time `n + 1`. -/
noncomputable def closedLoopStepKernel {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    {Gc : SimpleGraph Vc} {X : Vc → Type*} {U : Vc → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (U i)]
    (stateKernel : Kernel (((i : Vc) → X i) × ((i : Vc) → U i)) ((i : Vc) → X i))
    (π : DistributedPolicy Gc X U) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, ((i : Vc) → X i) × ((i : Vc) → U i))
      (((i : Vc) → X i) × ((i : Vc) → U i)) :=
  (stateKernel.comap (fun h ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)) ⊗ₖ
    ((globalPolicyKernel π (n + 1)).comap (extendGlobalHistory X U n)
      (measurable_extendGlobalHistory X U n))

instance instIsMarkovKernelClosedLoopStepKernel {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    {Gc : SimpleGraph Vc} {X : Vc → Type*} {U : Vc → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (U i)]
    (stateKernel : Kernel (((i : Vc) → X i) × ((i : Vc) → U i)) ((i : Vc) → X i))
    [IsMarkovKernel stateKernel]
    (π : DistributedPolicy Gc X U) (n : ℕ) :
    IsMarkovKernel (closedLoopStepKernel stateKernel π n) := by
  rw [closedLoopStepKernel]
  exact Kernel.IsMarkovKernel.compProd _ _

/-- Ionescu–Tulcea closed-loop trajectory probability measure on `ℕ → ((i : Vc) → X i) ×
((i : Vc) → U i)` induced by initial state distribution `μX₀`, state transition kernel
`stateKernel`, and distributed stochastic policy `π`. -/
noncomputable def closedLoopTrajMeasure {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    {Gc : SimpleGraph Vc} {X : Vc → Type*} {U : Vc → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (U i)]
    (μX₀ : Measure ((i : Vc) → X i))
    (stateKernel : Kernel (((i : Vc) → X i) × ((i : Vc) → U i)) ((i : Vc) → X i))
    [IsMarkovKernel stateKernel]
    (π : DistributedPolicy Gc X U) :
    Measure (ℕ → ((i : Vc) → X i) × ((i : Vc) → U i)) :=
  let initAction : Kernel ((i : Vc) → X i) ((i : Vc) → U i) :=
    (globalPolicyKernel π 0).comap (initGlobalHistory X U) (measurable_initGlobalHistory X U)
  ProbabilityTheory.Kernel.trajMeasure (μX₀ ⊗ₘ initAction) (closedLoopStepKernel stateKernel π)

instance instIsProbabilityMeasureClosedLoopTrajMeasure {Vc : Type*} [Fintype Vc] [DecidableEq Vc]
    {Gc : SimpleGraph Vc} {X : Vc → Type*} {U : Vc → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (U i)]
    (μX₀ : Measure ((i : Vc) → X i)) [IsProbabilityMeasure μX₀]
    (stateKernel : Kernel (((i : Vc) → X i) × ((i : Vc) → U i)) ((i : Vc) → X i))
    [IsMarkovKernel stateKernel]
    (π : DistributedPolicy Gc X U) :
    IsProbabilityMeasure (closedLoopTrajMeasure μX₀ stateKernel π) := by
  rw [closedLoopTrajMeasure]
  infer_instance

/-- State transition Markov kernel induced by a measurable deterministic transition `f` and
additive process noise distributed according to `μW`. -/
noncomputable def additiveNoiseStateKernel {S A : Type*} [Add S] [MeasurableSpace S]
    [MeasurableSpace A] (f : S → A → S)
    (hf : Measurable (Function.uncurry f)) (μW : Measure S) :
    Kernel (S × A) S :=
  ((Kernel.deterministic (Function.uncurry f) hf) ×ₖ (Kernel.const (S × A) μW)).map
    (fun p ↦ p.1 + p.2)

instance instIsMarkovKernelAdditiveNoiseStateKernel {S A : Type*} [Add S] [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableAdd₂ S] (f : S → A → S)
    (hf : Measurable (Function.uncurry f)) (μW : Measure S) [IsProbabilityMeasure μW] :
    IsMarkovKernel (additiveNoiseStateKernel f hf μW) := by
  rw [additiveNoiseStateKernel]
  exact Kernel.IsMarkovKernel.map _ measurable_add

/-- Global state transition over communication vertices `Vc` induced by local subsystem dynamics
`fLoc` on an embedded dynamical graph `Gd` (`embed : Vd ↪ Vc`) together with sensor update laws
`fSensor` on vertices outside the range of `embed`. -/
noncomputable def coupledSensorTransition {Vd Vc : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) (embed : Vd ↪ Vc) {X U : Vc → Type*}
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X (embed j)) →
      U (embed i) → X (embed i))
    (fSensor : (v : Vc) → ((j : Vc) → X j) → ((j : Vc) → U j) → X v)
    (x : (v : Vc) → X v) (u : (v : Vc) → U v) (v : Vc) : X v :=
  let _ := Classical.propDecidable
  if hv : ∃ i : Vd, embed i = v then
    hv.choose_spec ▸ fLoc hv.choose (fun j ↦ x (embed j.1)) (u (embed hv.choose))
  else
    fSensor v x u

private theorem eqRec_embed_apply {Vd Vc : Type*} {X : Vc → Type*} (embed : Vd ↪ Vc)
    (f : (k : Vd) → X (embed k)) {k i : Vd} (hk : embed k = embed i) :
    (hk ▸ f k : X (embed i)) = f i := by
  obtain rfl := embed.injective hk
  rfl

/-- On embedded dynamical subsystems `embed i`, `coupledSensorTransition` agrees with `fLoc i`. -/
theorem coupledSensorTransition_embed {Vd Vc : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) (embed : Vd ↪ Vc) {X U : Vc → Type*}
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X (embed j)) →
      U (embed i) → X (embed i))
    (fSensor : (v : Vc) → ((j : Vc) → X j) → ((j : Vc) → U j) → X v)
    (x : (v : Vc) → X v) (u : (v : Vc) → U v) (i : Vd) :
    coupledSensorTransition Gd embed fLoc fSensor x u (embed i) =
      fLoc i (fun j ↦ x (embed j.1)) (u (embed i)) := by
  classical
  have hv : ∃ k : Vd, embed k = embed i := ⟨i, rfl⟩
  rw [coupledSensorTransition, dite_eq_left hv]
  exact eqRec_embed_apply embed (fun k ↦ fLoc k (fun j ↦ x (embed j.1)) (u (embed k)))
    hv.choose_spec

/-- On pure sensor vertices `v ∉ Set.range embed`, `coupledSensorTransition` evaluates `fSensor`. -/
theorem coupledSensorTransition_sensor {Vd Vc : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) (embed : Vd ↪ Vc) {X U : Vc → Type*}
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X (embed j)) →
      U (embed i) → X (embed i))
    (fSensor : (v : Vc) → ((j : Vc) → X j) → ((j : Vc) → U j) → X v)
    (x : (v : Vc) → X v) (u : (v : Vc) → U v) {v : Vc} (hv : v ∉ Set.range embed) :
    coupledSensorTransition Gd embed fLoc fSensor x u v = fSensor v x u := by
  classical
  have hnot : ¬ ∃ i : Vd, embed i = v := fun ⟨i, hi⟩ ↦ hv ⟨i, hi⟩
  rw [coupledSensorTransition, dite_eq_right hnot]

/-- Markov state transition kernel over `Vc` combining dynamical subsystems on `Gd` and sensor
nodes outside `Gd` with additive process noise `μW`. -/
noncomputable def coupledSensorStateKernel {Vd Vc : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) (embed : Vd ↪ Vc) {X U : Vc → Type*}
    [∀ v, Add (X v)] [∀ v, MeasurableSpace (X v)] [∀ v, MeasurableSpace (U v)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X (embed j)) →
      U (embed i) → X (embed i))
    (fSensor : (v : Vc) → ((j : Vc) → X j) → ((j : Vc) → U j) → X v)
    (hf : Measurable (Function.uncurry (coupledSensorTransition Gd embed fLoc fSensor)))
    (μW : Measure ((v : Vc) → X v)) :
    Kernel (((v : Vc) → X v) × ((v : Vc) → U v)) ((v : Vc) → X v) :=
  additiveNoiseStateKernel (coupledSensorTransition Gd embed fLoc fSensor) hf μW

instance instIsMarkovKernelCoupledSensorStateKernel {Vd Vc : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) (embed : Vd ↪ Vc) {X U : Vc → Type*}
    [∀ v, Add (X v)] [∀ v, MeasurableSpace (X v)] [∀ v, MeasurableSpace (U v)]
    [MeasurableAdd₂ ((v : Vc) → X v)]
    (fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → X (embed j)) →
      U (embed i) → X (embed i))
    (fSensor : (v : Vc) → ((j : Vc) → X j) → ((j : Vc) → U j) → X v)
    (hf : Measurable (Function.uncurry (coupledSensorTransition Gd embed fLoc fSensor)))
    (μW : Measure ((v : Vc) → X v)) [IsProbabilityMeasure μW] :
    IsMarkovKernel (coupledSensorStateKernel Gd embed fLoc fSensor hf μW) := by
  rw [coupledSensorStateKernel]
  infer_instance

/-- Infinite-horizon discounted cumulative return `∑' t : ℕ, γ ^ t * R (τ t).1 (τ t).2` along a
state-action trajectory `τ`. -/
noncomputable def discountedReturn {S A : Type*} (γ : ℝ) (R : S → A → ℝ)
    (τ : ℕ → S × A) : ℝ :=
  ∑' t : ℕ, γ ^ t * R (τ t).1 (τ t).2

/-- Definitional equation for `discountedReturn`. -/
theorem discountedReturn_def {S A : Type*} (γ : ℝ) (R : S → A → ℝ) (τ : ℕ → S × A) :
    discountedReturn γ R τ = ∑' t : ℕ, γ ^ t * R (τ t).1 (τ t).2 := rfl

/-- Nonnegativity of `discountedReturn` when `0 ≤ γ` and `R` is nonnegative. -/
theorem discountedReturn_nonneg {S A : Type*} {γ : ℝ} (hγ : 0 ≤ γ)
    {R : S → A → ℝ} (hR : ∀ x u, 0 ≤ R x u) (τ : ℕ → S × A) :
    0 ≤ discountedReturn γ R τ :=
  tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ t) (hR (τ t).1 (τ t).2)

/-- Summability of the discounted reward series for `0 ≤ γ < 1` and uniformly bounded `R`. -/
theorem summable_discountedReturn_of_bounded {S A : Type*} {γ M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {R : S → A → ℝ} (hR : ∀ x u, |R x u| ≤ M)
    (τ : ℕ → S × A) :
    Summable (fun t : ℕ ↦ γ ^ t * R (τ t).1 (τ t).2) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_left M) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t), mul_comm]
  exact mul_le_mul_of_nonneg_right (hR (τ t).1 (τ t).2) (pow_nonneg hγ0 t)

/-- Uniform geometric bound `|discountedReturn γ R τ| ≤ M / (1 - γ)` for `0 ≤ γ < 1` and
`|R x u| ≤ M`. -/
theorem abs_discountedReturn_le {S A : Type*} {γ M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {R : S → A → ℝ} (hR : ∀ x u, |R x u| ≤ M)
    (τ : ℕ → S × A) :
    |discountedReturn γ R τ| ≤ M / (1 - γ) := by
  have hsum := summable_discountedReturn_of_bounded hγ0 hγ1 hR τ
  have hgeom : Summable (fun t : ℕ ↦ M * γ ^ t) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_left M
  rw [discountedReturn_def]
  calc
    |∑' t : ℕ, γ ^ t * R (τ t).1 (τ t).2|
        ≤ ∑' t : ℕ, |γ ^ t * R (τ t).1 (τ t).2| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' t : ℕ, M * γ ^ t := by
      refine hsum.abs.tsum_le_tsum (fun t ↦ ?_) hgeom
      rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 t), mul_comm]
      exact mul_le_mul_of_nonneg_right (hR (τ t).1 (τ t).2) (pow_nonneg hγ0 t)
    _ = M / (1 - γ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_mul_inv]

/-- One-step Bellman decomposition of `discountedReturn` for summable trajectories. -/
theorem discountedReturn_succ {S A : Type*} (γ : ℝ) (R : S → A → ℝ) (τ : ℕ → S × A)
    (hsum : Summable (fun t : ℕ ↦ γ ^ t * R (τ t).1 (τ t).2)) :
    discountedReturn γ R τ =
      R (τ 0).1 (τ 0).2 + γ * discountedReturn γ R (fun t ↦ τ (t + 1)) := by
  rw [discountedReturn_def, hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, pow_succ', mul_assoc, tsum_mul_left, discountedReturn_def]

/-- Measurability of `discountedReturn γ R` when `Function.uncurry R` is measurable. -/
@[fun_prop]
theorem measurable_discountedReturn {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (γ : ℝ) {R : S → A → ℝ} (hR : Measurable (Function.uncurry R)) :
    Measurable (discountedReturn γ R) := by
  refine Measurable.tsum fun t ↦ measurable_const.mul ?_
  have hpair : Measurable (fun τ : ℕ → S × A ↦ ((τ t).1, (τ t).2)) := by fun_prop
  exact hR.comp hpair

/-- Expected discounted cumulative return `∫ τ, discountedReturn γ R τ ∂μ` under trajectory
measure `μ`. -/
noncomputable def expectedDiscountedReturn {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (γ : ℝ) (R : S → A → ℝ) (μ : Measure (ℕ → S × A)) : ℝ :=
  ∫ τ, discountedReturn γ R τ ∂μ

/-- Definitional equation for `expectedDiscountedReturn`. -/
theorem expectedDiscountedReturn_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (γ : ℝ) (R : S → A → ℝ) (μ : Measure (ℕ → S × A)) :
    expectedDiscountedReturn γ R μ = ∫ τ, discountedReturn γ R τ ∂μ := rfl

/-- Integrability of `discountedReturn γ R` under any probability measure when `0 ≤ γ < 1`, `R` is
measurable, and `R` is uniformly bounded. -/
theorem integrable_discountedReturn_of_bounded {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {γ M : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {R : S → A → ℝ}
    (hRm : Measurable (Function.uncurry R)) (hRb : ∀ x u, |R x u| ≤ M)
    (μ : Measure (ℕ → S × A)) [IsProbabilityMeasure μ] :
    Integrable (discountedReturn γ R) μ :=
  Integrable.of_bound (measurable_discountedReturn γ hRm).aestronglyMeasurable (M / (1 - γ))
    (ae_of_all μ fun τ ↦ by simpa [Real.norm_eq_abs] using abs_discountedReturn_le hγ0 hγ1 hRb τ)

/-- Uniform bound on `|expectedDiscountedReturn γ R μ|` under a probability measure for `0 ≤ γ < 1`
and `|R x u| ≤ M`. -/
theorem abs_expectedDiscountedReturn_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {γ M : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {R : S → A → ℝ}
    (hRm : Measurable (Function.uncurry R)) (hRb : ∀ x u, |R x u| ≤ M)
    (μ : Measure (ℕ → S × A)) [IsProbabilityMeasure μ] :
    |expectedDiscountedReturn γ R μ| ≤ M / (1 - γ) := by
  have hint := integrable_discountedReturn_of_bounded hγ0 hγ1 hRm hRb μ
  calc
    |expectedDiscountedReturn γ R μ|
        = ‖∫ τ, discountedReturn γ R τ ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ τ, ‖discountedReturn γ R τ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, M / (1 - γ) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all μ fun _ ↦ norm_nonneg _)
        (integrable_const _) (ae_of_all μ fun τ ↦ ?_)
      simpa [Real.norm_eq_abs] using abs_discountedReturn_le hγ0 hγ1 hRb τ
    _ = M / (1 - γ) := by simp

end DistributedStochasticControl

/-! ### 4. Multi-agent particle environment setup -/

section MultiAgentParticleEnv

/-- Planar 2D integrator agent state `x^[i] = [vx, vy, px, py]`. -/
@[ext]
structure AgentState2D where
  /-- Velocity along the x-axis. -/
  vx : ℝ
  /-- Velocity along the y-axis. -/
  vy : ℝ
  /-- Position along the x-axis. -/
  px : ℝ
  /-- Position along the y-axis. -/
  py : ℝ

namespace AgentState2D

/-- 2D position vector `[px, py]` of the agent. -/
def pos (x : AgentState2D) : Fin 2 → ℝ := ![x.px, x.py]

/-- Definitional equation for `AgentState2D.pos`. -/
theorem pos_def (x : AgentState2D) : x.pos = ![x.px, x.py] := rfl

/-- 2D velocity vector `[vx, vy]` of the agent. -/
def vel (x : AgentState2D) : Fin 2 → ℝ := ![x.vx, x.vy]

/-- Definitional equation for `AgentState2D.vel`. -/
theorem vel_def (x : AgentState2D) : x.vel = ![x.vx, x.vy] := rfl

/-- Coordinate vector `[vx, vy, px, py]` in `Fin 4 → ℝ`. -/
def toVec (x : AgentState2D) : Fin 4 → ℝ := ![x.vx, x.vy, x.px, x.py]

/-- Construct an `AgentState2D` from a coordinate vector `[vx, vy, px, py]`. -/
def ofVec (v : Fin 4 → ℝ) : AgentState2D := ⟨v 0, v 1, v 2, v 3⟩

@[simp]
theorem ofVec_toVec (x : AgentState2D) : ofVec (toVec x) = x := by
  ext <;> rfl

@[simp]
theorem toVec_ofVec (v : Fin 4 → ℝ) : toVec (ofVec v) = v := by
  ext i
  fin_cases i <;> rfl

instance : Zero AgentState2D := ⟨⟨0, 0, 0, 0⟩⟩

instance : Add AgentState2D :=
  ⟨fun a b ↦ ⟨a.vx + b.vx, a.vy + b.vy, a.px + b.px, a.py + b.py⟩⟩

instance : Neg AgentState2D := ⟨fun a ↦ ⟨-a.vx, -a.vy, -a.px, -a.py⟩⟩

instance : Sub AgentState2D :=
  ⟨fun a b ↦ ⟨a.vx - b.vx, a.vy - b.vy, a.px - b.px, a.py - b.py⟩⟩

instance : SMul ℕ AgentState2D :=
  ⟨fun n a ↦ ⟨n • a.vx, n • a.vy, n • a.px, n • a.py⟩⟩

instance : SMul ℤ AgentState2D :=
  ⟨fun n a ↦ ⟨n • a.vx, n • a.vy, n • a.px, n • a.py⟩⟩

instance : SMul ℝ AgentState2D :=
  ⟨fun c a ↦ ⟨c * a.vx, c * a.vy, c * a.px, c * a.py⟩⟩

instance : AddCommGroup AgentState2D where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

instance : MeasurableSpace AgentState2D :=
  MeasurableSpace.comap toVec inferInstance

/-- Measurable equivalence between `AgentState2D` and `Fin 4 → ℝ`. -/
def measurableEquivVec : AgentState2D ≃ᵐ (Fin 4 → ℝ) where
  toFun := toVec
  invFun := ofVec
  left_inv := ofVec_toVec
  right_inv := toVec_ofVec
  measurable_toFun := measurable_iff_comap_le.mpr le_rfl
  measurable_invFun := by
    rw [measurable_iff_comap_le]
    change (MeasurableSpace.pi.comap toVec).comap ofVec ≤ MeasurableSpace.pi
    rw [MeasurableSpace.comap_comp]
    have hid : toVec ∘ ofVec = id := funext toVec_ofVec
    rw [hid, MeasurableSpace.comap_id]

end AgentState2D

/-- Planar Euclidean distance `‖p - q‖₂` between two 2D points. -/
noncomputable def euclidDist2D (p q : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)

/-- Definitional equation for `euclidDist2D`. -/
theorem euclidDist2D_def (p q : Fin 2 → ℝ) :
    euclidDist2D p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := rfl

/-- Nonnegativity of `euclidDist2D`. -/
theorem euclidDist2D_nonneg (p q : Fin 2 → ℝ) : 0 ≤ euclidDist2D p q :=
  Real.sqrt_nonneg _

/-- Zero self-distance for `euclidDist2D`. -/
@[simp]
theorem euclidDist2D_self (p : Fin 2 → ℝ) : euclidDist2D p p = 0 := by
  simp [euclidDist2D_def]

/-- Symmetry of `euclidDist2D`. -/
theorem euclidDist2D_symm (p q : Fin 2 → ℝ) : euclidDist2D p q = euclidDist2D q p := by
  simp only [euclidDist2D_def]
  ring_nf

/-- Proximity communication graph connecting distinct agents whose 2D positions lie within
communication radius `r`. -/
def radiusCommGraph {V : Type*} (r : ℝ) (pos : V → Fin 2 → ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ euclidDist2D (pos i) (pos j) ≤ r
  symm := ⟨fun _ _ ⟨hne, hle⟩ ↦ ⟨hne.symm, (euclidDist2D_symm _ _).trans_le hle⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional equation for `radiusCommGraph`. -/
theorem radiusCommGraph_def {V : Type*} (r : ℝ) (pos : V → Fin 2 → ℝ) :
    radiusCommGraph r pos =
      ({ Adj := fun i j ↦ i ≠ j ∧ euclidDist2D (pos i) (pos j) ≤ r
         symm := ⟨fun _ _ ⟨hne, hle⟩ ↦ ⟨hne.symm, (euclidDist2D_symm _ _).trans_le hle⟩⟩
         loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } : SimpleGraph V) := rfl

/-- Adjacency characterization for `radiusCommGraph`. -/
@[simp, grind =]
theorem radiusCommGraph_adj {V : Type*} (r : ℝ) (pos : V → Fin 2 → ℝ) (i j : V) :
    (radiusCommGraph r pos).Adj i j ↔ i ≠ j ∧ euclidDist2D (pos i) (pos j) ≤ r := Iff.rfl

/-- Permutation equivariance of `radiusCommGraph`: permuting agent positions comaps the proximity
graph. -/
theorem radiusCommGraph_comap {V : Type*} (r : ℝ) (pos : V → Fin 2 → ℝ) (π : Equiv.Perm V) :
    radiusCommGraph r (pos ∘ π) = (radiusCommGraph r pos).comap π := by
  ext i j
  simp [π.injective.ne_iff]

/-- Per-agent stage reward `r(x^[i]) = -‖p^[i] - p_goal^[i]‖₂ + r_coll^[i] + r_goal^[i]` with
collision penalty `-5` and goal-vicinity bonus `+5`. -/
noncomputable def agentStageReward (x : AgentState2D) (pGoal : Fin 2 → ℝ)
    (colliding inGoal : Bool) : ℝ :=
  -euclidDist2D x.pos pGoal + (if colliding then -5 else 0) + (if inGoal then 5 else 0)

/-- Definitional equation for `agentStageReward`. -/
theorem agentStageReward_def (x : AgentState2D) (pGoal : Fin 2 → ℝ)
    (colliding inGoal : Bool) :
    agentStageReward x pGoal colliding inGoal =
      -euclidDist2D x.pos pGoal + (if colliding then -5 else 0) + (if inGoal then 5 else 0) :=
  rfl

/-- Upper bound `agentStageReward x pGoal colliding inGoal ≤ 5`. -/
theorem agentStageReward_le (x : AgentState2D) (pGoal : Fin 2 → ℝ)
    (colliding inGoal : Bool) :
    agentStageReward x pGoal colliding inGoal ≤ 5 := by
  rw [agentStageReward_def]
  have hdist : 0 ≤ euclidDist2D x.pos pGoal := euclidDist2D_nonneg _ _
  cases colliding <;> cases inGoal <;> norm_num <;> linarith

/-- Global multi-agent stage reward `R(x) = ∑ i, r(x^[i])`. -/
noncomputable def networkStageReward {V : Type*} [Fintype V] (x : V → AgentState2D)
    (pGoal : V → Fin 2 → ℝ) (colliding inGoal : V → Bool) : ℝ :=
  ∑ i : V, agentStageReward (x i) (pGoal i) (colliding i) (inGoal i)

/-- Definitional equation for `networkStageReward`. -/
theorem networkStageReward_def {V : Type*} [Fintype V] (x : V → AgentState2D)
    (pGoal : V → Fin 2 → ℝ) (colliding inGoal : V → Bool) :
    networkStageReward x pGoal colliding inGoal =
      ∑ i : V, agentStageReward (x i) (pGoal i) (colliding i) (inGoal i) := rfl

/-- Upper bound `networkStageReward ≤ 5 * Fintype.card V`. -/
theorem networkStageReward_le {V : Type*} [Fintype V] (x : V → AgentState2D)
    (pGoal : V → Fin 2 → ℝ) (colliding inGoal : V → Bool) :
    networkStageReward x pGoal colliding inGoal ≤ 5 * (Fintype.card V : ℝ) := by
  rw [networkStageReward_def]
  calc
    (∑ i : V, agentStageReward (x i) (pGoal i) (colliding i) (inGoal i))
        ≤ ∑ _i : V, (5 : ℝ) := Finset.sum_le_sum fun i _ ↦ agentStageReward_le _ _ _ _
    _ = 5 * (Fintype.card V : ℝ) := by simp [mul_comm]

/-- Permutation invariance of `networkStageReward`. -/
theorem networkStageReward_perm {V : Type*} [Fintype V] (x : V → AgentState2D)
    (pGoal : V → Fin 2 → ℝ) (colliding inGoal : V → Bool) (π : Equiv.Perm V) :
    networkStageReward (x ∘ π) (pGoal ∘ π) (colliding ∘ π) (inGoal ∘ π) =
      networkStageReward x pGoal colliding inGoal :=
  Equiv.sum_comp π fun i ↦ agentStageReward (x i) (pGoal i) (colliding i) (inGoal i)

/-- Pre-stabilizing base proportional controller `u_base^[i] = K^[i] *ᵥ (p^[i] - p_goal^[i])`. -/
def baseProportionalControl {m : ℕ} (K : Matrix (Fin m) (Fin 2) ℝ)
    (x : AgentState2D) (pGoal : Fin 2 → ℝ) : Fin m → ℝ :=
  K *ᵥ (x.pos - pGoal)

/-- Definitional equation for `baseProportionalControl`. -/
theorem baseProportionalControl_def {m : ℕ} (K : Matrix (Fin m) (Fin 2) ℝ)
    (x : AgentState2D) (pGoal : Fin 2 → ℝ) :
    baseProportionalControl K x pGoal = K *ᵥ (x.pos - pGoal) := rfl

/-- Entrywise evaluation of `baseProportionalControl`. -/
@[simp, grind =]
theorem baseProportionalControl_apply {m : ℕ} (K : Matrix (Fin m) (Fin 2) ℝ)
    (x : AgentState2D) (pGoal : Fin 2 → ℝ) (a : Fin m) :
    baseProportionalControl K x pGoal a =
      K a 0 * (x.px - pGoal 0) + K a 1 * (x.py - pGoal 1) := by
  simp [baseProportionalControl_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    AgentState2D.pos]

/-- `baseProportionalControl` vanishes when the agent position equals the goal position. -/
theorem baseProportionalControl_at_goal {m : ℕ} (K : Matrix (Fin m) (Fin 2) ℝ)
    (x : AgentState2D) (pGoal : Fin 2 → ℝ) (hgoal : x.pos = pGoal) :
    baseProportionalControl K x pGoal = 0 := by
  simp [baseProportionalControl_def, hgoal]

/-- Diagonal proportional gain reduces `baseProportionalControl` to scalar position error. -/
theorem baseProportionalControl_diagonal (k : ℝ) (x : AgentState2D) (pGoal : Fin 2 → ℝ) :
    baseProportionalControl (Matrix.diagonal fun _ : Fin 2 ↦ k) x pGoal =
      k • (x.pos - pGoal) := by
  ext a
  simp only [baseProportionalControl_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    AgentState2D.pos]
  fin_cases a <;> simp

private theorem memℓp_two_of_damped_recur {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (d : ℕ → ℝ) (hx0 : ‖x 0‖ ≤ d 0)
    (hstep : ∀ t, ‖x (t + 1)‖ ≤ (1 / 2 : ℝ) * ‖x t‖ + d (t + 1))
    (hdSum : Summable (fun t : ℕ ↦ d t ^ 2)) :
    Memℓp x (ENNReal.ofReal 2) := by
  rw [memℓp_iff_summable_rpow (by norm_num : (0 : ℝ) < 2)]
  set e : ℕ → ℝ := fun t ↦ match t with
    | 0 => d 0 ^ 2
    | k + 1 => 4 * d (k + 1) ^ 2
  have he_nonneg : ∀ t, 0 ≤ e t := by
    intro t
    cases t <;> positivity
  have he_sum : Summable e := by
    rw [← summable_nat_add_iff 1]
    simpa [e, smul_eq_mul] using (hdSum.comp_injective Nat.succ_injective).const_smul (4 : ℝ)
  have hs0 : ‖x 0‖ ^ 2 ≤ e 0 := by
    simpa [e] using pow_le_pow_left₀ (norm_nonneg _) hx0 2
  have hs_step : ∀ t, ‖x (t + 1)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x t‖ ^ 2 + e (t + 1) := by
    intro t
    have ht := hstep t
    have hsq1 : ‖x (t + 1)‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x t‖ + d (t + 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ht 2
    have hsq2 : ((1 / 2 : ℝ) * ‖x t‖ + d (t + 1)) ^ 2 ≤
        2 * ((1 / 2 : ℝ) * ‖x t‖) ^ 2 + 2 * d (t + 1) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖x t‖ - d (t + 1))]
    have hd_le : 2 * d (t + 1) ^ 2 ≤ e (t + 1) := by
      dsimp only [e]
      nlinarith [sq_nonneg (d (t + 1))]
    calc
      ‖x (t + 1)‖ ^ 2 ≤ 2 * ((1 / 2 : ℝ) * ‖x t‖) ^ 2 + 2 * d (t + 1) ^ 2 := hsq1.trans hsq2
      _ = (1 / 2 : ℝ) * ‖x t‖ ^ 2 + 2 * d (t + 1) ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x t‖ ^ 2 + e (t + 1) := by gcongr
  have hrange : ∀ N : ℕ, ∑ t ∈ Finset.range (N + 1), ‖x t‖ ^ 2 ≤ 2 * ∑' t : ℕ, e t := by
    intro N
    have hlin : ∑ t ∈ Finset.range (N + 1), ‖x t‖ ^ 2 ≤
        e 0 + ((1 / 2 : ℝ) * ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 +
          ∑ t ∈ Finset.range N, e (t + 1)) := by
      induction N with
      | zero => simpa using hs0
      | succ k ih =>
        rw [Finset.sum_range_succ (fun t ↦ ‖x t‖ ^ 2) k] at ih
        rw [Finset.sum_range_succ (fun t ↦ ‖x t‖ ^ 2) (k + 1),
          Finset.sum_range_succ (fun t ↦ ‖x t‖ ^ 2) k,
          Finset.sum_range_succ (fun t ↦ e (t + 1)) k, mul_add]
        linarith [hs_step k]
    have hleN : ∑ t ∈ Finset.range N, ‖x t‖ ^ 2 ≤ ∑ t ∈ Finset.range (N + 1), ‖x t‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        fun _ _ _ ↦ sq_nonneg _
    have he_le : e 0 + ∑ t ∈ Finset.range N, e (t + 1) ≤ ∑' t : ℕ, e t := by
      have hsplit : ∑ t ∈ Finset.range (N + 1), e t =
          e 0 + ∑ t ∈ Finset.range N, e (t + 1) := by
        rw [Finset.sum_range_succ']
        ring
      rw [← hsplit]
      exact he_sum.sum_le_tsum (Finset.range (N + 1)) fun t _ ↦ he_nonneg t
    linarith
  have hsum2 : Summable (fun t : ℕ ↦ ‖x t‖ ^ 2) :=
    summable_of_sum_range_le (c := 2 * ∑' t : ℕ, e t) (fun _ ↦ sq_nonneg _) fun N ↦ by
      cases N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact mul_nonneg (by norm_num) (tsum_nonneg he_nonneg)
      | succ k => exact hrange k
  simpa using hsum2

private theorem abs_expectedDiscountedReturn_const_one {S A : Type*}
    [MeasurableSpace S] [MeasurableSpace A]
    (μ : Measure (ℕ → S × A)) [IsProbabilityMeasure μ] :
    |expectedDiscountedReturn (1 / 2) (fun (_ : S) (_ : A) ↦ (1 : ℝ)) μ| ≤ 2 := by
  have h : |expectedDiscountedReturn (1 / 2) (fun (_ : S) (_ : A) ↦ (1 : ℝ)) μ| ≤
      (1 : ℝ) / (1 - (1 / 2 : ℝ)) :=
    abs_expectedDiscountedReturn_le (by norm_num) (by norm_num)
      measurable_const (fun _ _ ↦ by norm_num) μ
  linarith

private theorem sq_add_le_two_mul_sq_add_two_mul_sq (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private theorem isOpenLoopLpStable_two_damped_network {Vd : Type*} [Fintype Vd] [DecidableEq Vd]
    (Gd : SimpleGraph Vd) :
    let fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → (Fin 4 → ℝ)) →
        (Fin 2 → ℝ) → (Fin 4 → ℝ) :=
      fun i xLoc u k ↦
        (1 / 2 : ℝ) * xLoc ⟨i, self_mem_closedNeighbors Gd i⟩ k +
          if h : k.val < 2 then u ⟨k.val, h⟩ else 0
    IsOpenLoopLpStable 2
      (networkPlantOp (X := fun _ ↦ Fin 4 → ℝ) (U := fun _ ↦ Fin 2 → ℝ) Gd fLoc) := by
  intro fLoc
  set F := networkPlantOp (X := fun _ ↦ Fin 4 → ℝ) (U := fun _ ↦ Fin 2 → ℝ) Gd fLoc
  have hF : IsStrictlyCausalPlant F :=
    isStrictlyCausalPlant_networkPlantOp (X := fun _ ↦ Fin 4 → ℝ) (U := fun _ ↦ Fin 2 → ℝ) Gd fLoc
  refine ⟨isCausal_plantTrajectory hF, fun uw huw ↦ ?_⟩
  let x := plantTrajectory F (Prod.fst ∘ uw) (Prod.snd ∘ uw)
  let d : ℕ → ℝ := fun t ↦ match t with
    | 0 => ‖(uw 0).2‖
    | k + 1 => ‖(uw k).1‖ + ‖(uw (k + 1)).2‖
  have hd0 : ∀ t, 0 ≤ d t := fun t ↦ by cases t <;> positivity
  have hx0 : ‖x 0‖ ≤ d 0 := by
    rw [pi_norm_le_iff_of_nonneg (hd0 0)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (hd0 0)]
    intro k
    have h0 : x 0 i k = (uw 0).2 i k := by
      simpa [x, F] using congrFun
        (plantTrajectory_networkPlantOp_zero Gd fLoc (Prod.fst ∘ uw) (Prod.snd ∘ uw) i) k
    rw [h0, Real.norm_eq_abs]
    exact (norm_le_pi_norm ((uw 0).2 i) k).trans (norm_le_pi_norm (uw 0).2 i)
  have hstep : ∀ t, ‖x (t + 1)‖ ≤ (1 / 2 : ℝ) * ‖x t‖ + d (t + 1) := by
    intro t
    have hrhs : 0 ≤ (1 / 2 : ℝ) * ‖x t‖ + d (t + 1) := by positivity
    rw [pi_norm_le_iff_of_nonneg hrhs]
    intro i
    rw [pi_norm_le_iff_of_nonneg hrhs]
    intro k
    have hs : x (t + 1) i k = (1 / 2 : ℝ) * x t i k +
        (if h : k.val < 2 then (uw t).1 i ⟨k.val, h⟩ else 0) + (uw (t + 1)).2 i k := by
      simpa [x, F, fLoc] using congrFun
        (plantTrajectory_networkPlantOp_succ Gd fLoc (Prod.fst ∘ uw) (Prod.snd ∘ uw) t i) k
    rw [hs, Real.norm_eq_abs]
    have hx_le : |x t i k| ≤ ‖x t‖ :=
      (norm_le_pi_norm (x t i) k).trans (norm_le_pi_norm (x t) i)
    have hu_le : |(if h : k.val < 2 then (uw t).1 i ⟨k.val, h⟩ else (0 : ℝ))| ≤ ‖(uw t).1‖ := by
      split_ifs with hk
      · exact (norm_le_pi_norm ((uw t).1 i) ⟨k.val, hk⟩).trans (norm_le_pi_norm (uw t).1 i)
      · simp
    have hw_le : |(uw (t + 1)).2 i k| ≤ ‖(uw (t + 1)).2‖ :=
      (norm_le_pi_norm ((uw (t + 1)).2 i) k).trans (norm_le_pi_norm (uw (t + 1)).2 i)
    calc
      |(1 / 2 : ℝ) * x t i k +
          (if h : k.val < 2 then (uw t).1 i ⟨k.val, h⟩ else 0) + (uw (t + 1)).2 i k|
          ≤ |(1 / 2 : ℝ) * x t i k + (if h : k.val < 2 then (uw t).1 i ⟨k.val, h⟩ else 0)| +
            |(uw (t + 1)).2 i k| := abs_add_le _ _
      _ ≤ |(1 / 2 : ℝ) * x t i k| + |(if h : k.val < 2 then (uw t).1 i ⟨k.val, h⟩ else 0)| +
            |(uw (t + 1)).2 i k| := by gcongr; exact abs_add_le _ _
      _ = (1 / 2 : ℝ) * |x t i k| + |(if h : k.val < 2 then (uw t).1 i ⟨k.val, h⟩ else 0)| +
            |(uw (t + 1)).2 i k| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * ‖x t‖ + ‖(uw t).1‖ + ‖(uw (t + 1)).2‖ := by gcongr
      _ = (1 / 2 : ℝ) * ‖x t‖ + d (t + 1) := by simp [d, add_assoc]
  have hdSum : Summable (fun t : ℕ ↦ d t ^ 2) := by
    have hu1 : Summable (fun t : ℕ ↦ ‖(uw t).1‖ ^ 2) := by
      simpa using (memℓp_iff_summable_rpow (by norm_num : (0 : ℝ) < 2) _).mp
        (huw.mono' fun t ↦ (le_max_left _ _).trans_eq (Prod.norm_mk _ _).symm)
    have hu2 : Summable (fun t : ℕ ↦ ‖(uw t).2‖ ^ 2) := by
      simpa using (memℓp_iff_summable_rpow (by norm_num : (0 : ℝ) < 2) _).mp
        (huw.mono' fun t ↦ (le_max_right _ _).trans_eq (Prod.norm_mk _ _).symm)
    have hshift : Summable (fun k : ℕ ↦ 2 * ‖(uw k).1‖ ^ 2 + 2 * ‖(uw (k + 1)).2‖ ^ 2) := by
      simpa [smul_eq_mul] using
        (hu1.const_smul (2 : ℝ)).add (((summable_nat_add_iff 1).mpr hu2).const_smul (2 : ℝ))
    rw [← summable_nat_add_iff 1]
    refine hshift.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    exact sq_add_le_two_mul_sq_add_two_mul_sq ‖(uw k).1‖ ‖(uw (k + 1)).2‖
  exact memℓp_two_of_damped_recur x d hx0 hstep hdSum

/-- Non-vacuity witness: instantiates a `3`-agent dynamical network (`Vd = Fin 3`) coupled to a
`4`-node proximity communication graph (`Vc = Fin 4`, with node `3` acting as an external sensor
node not in `Vd`), horizontal feature stacking, `1`-hop GNN receptive-field locality, open-loop
$\mathcal{L}_2$-stability (`IsOpenLoopLpStable 2`), a distributed stochastic policy, and the
expected discounted return under the Ionescu–Tulcea closed-loop trajectory measure. -/
theorem networkedControl_nonvacuity_witness :
    let Vd := Fin 3
    let Vc := Fin 4
    let Gd : SimpleGraph Vd := ⊤
    let pos : Vc → Fin 2 → ℝ := ![ ![0, 0], ![1, 0], ![3, 0], ![0, 1] ]
    let Gc : SimpleGraph Vc := radiusCommGraph 1 pos
    let fLoc : (i : Vd) → ((j : closedNeighbors Gd i) → (Fin 4 → ℝ)) →
        (Fin 2 → ℝ) → (Fin 4 → ℝ) :=
      fun i xLoc u k ↦
        (1 / 2 : ℝ) * xLoc ⟨i, self_mem_closedNeighbors Gd i⟩ k +
          if h : k.val < 2 then u ⟨k.val, h⟩ else 0
    let F := networkPlantOp (X := fun _ ↦ Fin 4 → ℝ) (U := fun _ ↦ Fin 2 → ℝ) Gd fLoc
    let X₁ : Matrix Vc (Fin 4) ℝ := horizStack (fun _ ↦ le_rfl) fun i ↦ ![0, 0, pos i 0, pos i 1]
    let θ : GNNParams 1 ![2, 2] := ⟨fin1Matrix rfl rfl 1, fun _ ↦ 0⟩
    let X₁' : Matrix Vc (Fin 2) ℝ := horizStack (fun _ ↦ le_rfl) pos
    let X₂' : Matrix Vc (Fin 2) ℝ :=
      horizStack (fun _ ↦ le_rfl) fun i ↦ if i = 2 then ![9, 9] else pos i
    let π : DistributedPolicy Gc (fun _ ↦ Fin 4 → ℝ) (fun _ ↦ Fin 2 → ℝ) :=
      { nodeKernel := fun _ _ ↦ Kernel.deterministic (fun _ ↦ 0) measurable_const }
    let stateKernel : Kernel ((Vc → Fin 4 → ℝ) × (Vc → Fin 2 → ℝ)) (Vc → Fin 4 → ℝ) :=
      Kernel.deterministic (fun xu ↦ xu.1) measurable_fst
    let μX₀ : Measure (Vc → Fin 4 → ℝ) := Measure.dirac (fun _ ↦ 0)
    let R : (Vc → Fin 4 → ℝ) → (Vc → Fin 2 → ℝ) → ℝ := fun _ _ ↦ 1
    IsOpenLoopLpStable 2 F ∧
      (elemNorm 2 X₁) ^ 2 = ∑ i : Vc, ∑ k : Fin 4, |X₁ i k| ^ 2 ∧
      gnnForward id (closedAdjMatrix Gc) θ X₁' 0 = gnnForward id (closedAdjMatrix Gc) θ X₂' 0 ∧
      |expectedDiscountedReturn (1 / 2) R (closedLoopTrajMeasure μX₀ stateKernel π)| ≤ 2 := by
  intro Vd Vc Gd pos Gc fLoc F X₁ θ X₁' X₂' π stateKernel μX₀ R
  refine ⟨isOpenLoopLpStable_two_damped_network Gd, ?_, ?_,
    abs_expectedDiscountedReturn_const_one (closedLoopTrajMeasure μX₀ stateKernel π)⟩
  · simpa [X₁] using elemNorm_horizStack_rpow (fun _ ↦ le_rfl)
      (fun i ↦ (![0, 0, pos i 0, pos i 1] : Fin 4 → ℝ)) (by norm_num : (2 : ℝ) ≠ 0)
  · refine gnnForward_eq_of_graphBall_eq id Gc (isGraphSupport_closedAdjMatrix Gc) θ X₁' X₂' 0 ?_
    intro j hj
    rw [mem_graphBall_succ] at hj
    obtain ⟨u, hu, hju⟩ := hj
    rw [mem_graphBall_zero] at hu
    subst hu
    have hjne : j ≠ 2 := by
      intro hj2
      subst hj2
      rcases hju with h0 | hadj
      · exact absurd h0 (by decide)
      · rw [radiusCommGraph_adj] at hadj
        have hdist : euclidDist2D (pos 0) (pos 2) = 3 := by
          simp [euclidDist2D_def, pos]
        linarith [hadj.2]
    ext k
    simp [X₁', X₂', hjne]

end MultiAgentParticleEnv

end Papers.arxiv_2512_18540
