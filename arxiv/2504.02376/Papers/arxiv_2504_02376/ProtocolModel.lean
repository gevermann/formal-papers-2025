module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutao Chen, Wei Chen, "An Efficient
   Reservation Protocol for Medium Access: When Tree Splitting Meets Reinforcement Learning",
   arXiv:2504.02376 (v1), https://arxiv.org/abs/2504.02376v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Tree-Splitting Reservation Protocol & Goal-POMDP Dynamics

This module formalizes the system model, channel feedback operator, per-terminal tree-splitting
status updates, and the underlying Goal-POMDP state, action, transition, observation, and cost
model from Sections II and III-A of Chen and Chen (`arXiv:2504.02376v1`).

## Main declarations

* `ChannelFeedback`: ternary channel feedback alphabet $\mathcal{O} = \{0, 1, e\}$.
* `channelFeedbackOp`: aggregate channel feedback $\bigoplus_{i=1}^N A_{i,t}$ (Eq. 1).
* `nextClusterCount`, `TerminalStatus`, `terminalStep`: cluster-count evolution and per-terminal
  status updates (Eqs. 2–3), with cluster consensus and decision-history grouping invariants.
* `ClusterState`: cluster occupancy state $s \in \mathcal{S} \cup \mathcal{T}$ with $s_M \ge 1$
  clusters and $s_N = \sum_{i=1}^{s_M} \eta_s^i$ active terminals (Eqs. 4–5).
* `IsValidAction`, `transitionProb`, `observationProb`, `stateCost`: Goal-POMDP action space,
  transition kernel $P(s' \mid s, \mathbf{p}^s)$, observation kernel $Q(o \mid s, s')$, and stage
  cost $C(s)$ (Eqs. 6–12).
* `sum_transitionProb_eq_one`: verification that $P(\cdot \mid s, \mathbf{p})$ is a probability
  distribution over the finite set `reachableStates s` for every state $s$ and valid action
  $\mathbf{p}$.

## Source correspondence

* Section II-B (`sec:InformationTheorticModel`), Eq. 1: `ChannelFeedback`, `channelFeedbackOp`.
* Section II-C (`sec:ReservationProtocol`), Eqs. 2–3: `nextClusterCount`, `TerminalStatus`,
  `terminalStep`, `history_cluster_invariant`.
* Section III-A (`sec:POMDP`), Eqs. 4–12: `ClusterState`, `IsNonTarget`, `IsTarget`,
  `IsValidAction`, `transitionProb`, `observationProb`, `stateCost`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02376

open Finset BigOperators

/-! ### Channel Feedback & Per-Terminal Tree-Splitting Protocol (Section II) -/

/-- Ternary channel feedback alphabet $\mathcal{O} = \{0, 1, e\}$ indicating no transmission (`0`),
a single successful reservation (`1`), or a collision (`e`). -/
inductive ChannelFeedback : Type
  | idle : ChannelFeedback
  | success : ChannelFeedback
  | collision : ChannelFeedback
  deriving DecidableEq, Repr

instance : Fintype ChannelFeedback where
  elems := {.idle, .success, .collision}
  complete x := by cases x <;> simp

/-- Aggregate channel feedback $\bigoplus_{i=1}^N A_i$ produced by binary transmission decisions
`a : Fin N → Bool` (Eq. 1). -/
def channelFeedbackOp {N : ℕ} (a : Fin N → Bool) : ChannelFeedback :=
  match (Finset.univ.filter (fun i ↦ a i = true)).card with
  | 0 => .idle
  | 1 => .success
  | _ => .collision

@[simp]
theorem channelFeedbackOp_eq_idle_iff {N : ℕ} (a : Fin N → Bool) :
    channelFeedbackOp a = .idle ↔ ∀ i, a i = false := by
  unfold channelFeedbackOp
  cases h : (Finset.univ.filter (fun i ↦ a i = true)).card with
  | zero =>
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    simp only [true_iff]
    intro i
    have := h (Finset.mem_univ i)
    simpa using this
  | succ n =>
    have hpos : 0 < (Finset.univ.filter (fun i ↦ a i = true)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
    have hai : a i = true := (Finset.mem_filter.mp hi).2
    cases n <;> simp only [reduceCtorEq, false_iff, not_forall] <;>
      exact ⟨i, by simp [hai]⟩

@[simp]
theorem channelFeedbackOp_eq_success_iff {N : ℕ} (a : Fin N → Bool) :
    channelFeedbackOp a = .success ↔ (Finset.univ.filter (fun i ↦ a i = true)).card = 1 := by
  unfold channelFeedbackOp
  cases h : (Finset.univ.filter (fun i ↦ a i = true)).card with
  | zero => simp
  | succ n => cases n <;> simp

@[simp]
theorem channelFeedbackOp_eq_collision_iff {N : ℕ} (a : Fin N → Bool) :
    channelFeedbackOp a = .collision ↔ 2 ≤ (Finset.univ.filter (fun i ↦ a i = true)).card := by
  unfold channelFeedbackOp
  cases h : (Finset.univ.filter (fun i ↦ a i = true)).card with
  | zero => simp
  | succ n => cases n <;> simp

/-- Deterministic evolution of the total cluster count $M_{t+1}$ from $M_t$ and channel feedback
$c_t$ (Eq. 2). -/
def nextClusterCount (M : ℕ) (c : ChannelFeedback) : ℕ :=
  match c with
  | .collision => M + 1
  | .idle | .success => M

@[simp]
theorem nextClusterCount_idle (M : ℕ) : nextClusterCount M .idle = M := rfl

@[simp]
theorem nextClusterCount_success (M : ℕ) : nextClusterCount M .success = M := rfl

@[simp]
theorem nextClusterCount_collision (M : ℕ) : nextClusterCount M .collision = M + 1 := rfl

/-- Observable cluster coordinates $(M_t, j_t)$ of an active terminal at time slot $t$, tracking
the current number of clusters $M_t \ge 1$ and the terminal's cluster index $j_t < M_t$. -/
@[ext]
structure TerminalStatus where
  /-- Current number of clusters $M_t$. -/
  numClusters : ℕ
  /-- Zero-based cluster index $j_t \in \{0, \dots, M_t - 1\}$. -/
  clusterIdx : ℕ
  /-- Positivity of the number of clusters. -/
  numClusters_pos : 0 < numClusters
  /-- Validity of the terminal's cluster index. -/
  clusterIdx_lt : clusterIdx < numClusters
  deriving DecidableEq

/-- Initial terminal status $(1, 1)$ at the start of a reservation cycle. -/
def TerminalStatus.init : TerminalStatus where
  numClusters := 1
  clusterIdx := 0
  numClusters_pos := Nat.zero_lt_one
  clusterIdx_lt := Nat.zero_lt_one

/-- Per-terminal status update under local transmission decision `transmitted` ($A_t \in \{0, 1\}$)
and broadcast channel feedback `c` ($c_t \in \mathcal{O}$). Returns `none` when the terminal wins
contention ($A_t = 1, c_t = 1$) and becomes inactive (Eq. 3). -/
def terminalStep (θ : TerminalStatus) (transmitted : Bool) (c : ChannelFeedback) :
    Option TerminalStatus :=
  match transmitted, c with
  | true, .success => none
  | true, .collision =>
    some ⟨θ.numClusters + 1, θ.numClusters, Nat.succ_pos _, Nat.lt_succ_self _⟩
  | true, .idle =>
    some θ
  | false, .idle =>
    some ⟨θ.numClusters, θ.clusterIdx, θ.numClusters_pos, θ.clusterIdx_lt⟩
  | false, .success =>
    some ⟨θ.numClusters, θ.clusterIdx, θ.numClusters_pos, θ.clusterIdx_lt⟩
  | false, .collision =>
    some ⟨θ.numClusters + 1, θ.clusterIdx, Nat.succ_pos _, Nat.lt_succ_of_lt θ.clusterIdx_lt⟩

/-- Multi-step status evolution of a terminal along a sequence of `(decision, feedback)` pairs. -/
def terminalRun : List (Bool × ChannelFeedback) → Option TerminalStatus
  | [] => some TerminalStatus.init
  | (a, c) :: rest => (terminalRun rest).bind (fun θ ↦ terminalStep θ a c)

/-- Active terminals receiving the same broadcast feedback sequence share the exact same total
cluster count $M_t$ and belong to the same cluster index $j_t$ whenever they share identical
transmission decision histories (Section II-C). -/
theorem history_cluster_invariant (hist₁ hist₂ : List (Bool × ChannelFeedback))
    (hfb : hist₁.map Prod.snd = hist₂.map Prod.snd)
    {θ₁ θ₂ : TerminalStatus} (h₁ : terminalRun hist₁ = some θ₁)
    (h₂ : terminalRun hist₂ = some θ₂) :
    θ₁.numClusters = θ₂.numClusters ∧
      (hist₁.map Prod.fst = hist₂.map Prod.fst → θ₁.clusterIdx = θ₂.clusterIdx) := by
  induction hist₁ generalizing hist₂ θ₁ θ₂ with
  | nil =>
    cases hist₂ with
    | nil =>
      simp only [terminalRun, Option.some.injEq] at h₁ h₂
      subst h₁; subst h₂
      exact ⟨rfl, fun _ ↦ rfl⟩
    | cons _ _ => simp at hfb
  | cons hd₁ tl₁ ih =>
    cases hist₂ with
    | nil => simp at hfb
    | cons hd₂ tl₂ =>
      simp only [List.map_cons, List.cons.injEq] at hfb
      rcases hfb with ⟨hc, hfb_tl⟩
      simp only [terminalRun, Option.bind_eq_some_iff] at h₁ h₂
      rcases h₁ with ⟨θ₁', h₁', hs₁⟩
      rcases h₂ with ⟨θ₂', h₂', hs₂⟩
      rcases ih tl₂ hfb_tl h₁' h₂' with ⟨hM_eq, hj_eq⟩
      obtain ⟨a₁, c₁⟩ := hd₁
      obtain ⟨a₂, c₂⟩ := hd₂
      subst hc
      have hM_step : ∀ (θ : TerminalStatus) (a : Bool) (θ' : TerminalStatus),
          terminalStep θ a c₁ = some θ' → θ'.numClusters = nextClusterCount θ.numClusters c₁ := by
        intro θ a θ' hstep
        cases a <;> cases c₁ <;>
          simp only [terminalStep, Option.some.injEq, reduceCtorEq] at hstep <;>
          subst hstep <;> rfl
      refine ⟨?_, ?_⟩
      · rw [hM_step θ₁' a₁ θ₁ hs₁, hM_step θ₂' a₂ θ₂ hs₂, hM_eq]
      · intro ha
        simp only [List.map_cons, List.cons.injEq] at ha
        rcases ha with ⟨ha_hd, ha_tl⟩
        subst ha_hd
        have hj' := hj_eq ha_tl
        have hθ_eq : θ₁' = θ₂' := TerminalStatus.ext hM_eq hj'
        subst hθ_eq
        rw [hs₁] at hs₂
        exact Option.some.inj hs₂ ▸ rfl

/-! ### Goal-POMDP State, Action, Transition, Observation & Cost Model (Section III-A) -/

/-- State $s \in \mathcal{S} \cup \mathcal{T}$ of the Goal-POMDP, recording the number of clusters
$s_M \ge 1$ and the number of active terminals $\eta_s^i$ in each cluster $i$ (Eqs. 4–5). -/
@[ext]
structure ClusterState where
  /-- Number of clusters $s_M \ge 1$. -/
  numClusters : ℕ
  /-- Positivity of $s_M$. -/
  numClusters_pos : 0 < numClusters
  /-- Number of active terminals $\eta_s^i$ in cluster $i$. -/
  counts : Fin numClusters → ℕ
  deriving DecidableEq

namespace ClusterState

/-- Total number of active terminals $s_N = \sum_{i=1}^{s_M} \eta_s^i$. -/
def activeTerminals (s : ClusterState) : ℕ :=
  ∑ i : Fin s.numClusters, s.counts i

theorem activeTerminals_def (s : ClusterState) :
    s.activeTerminals = ∑ i : Fin s.numClusters, s.counts i := rfl

/-- Non-target state predicate $s \in \mathcal{S} \iff s_N \ge 1$ (Eq. 4). -/
def IsNonTarget (s : ClusterState) : Prop :=
  0 < s.activeTerminals

theorem isNonTarget_def (s : ClusterState) : s.IsNonTarget ↔ 0 < s.activeTerminals := Iff.rfl

/-- Target state predicate $s \in \mathcal{T} \iff s_N = 0$ (Eq. 5). -/
def IsTarget (s : ClusterState) : Prop :=
  s.activeTerminals = 0

theorem isTarget_def (s : ClusterState) : s.IsTarget ↔ s.activeTerminals = 0 := Iff.rfl

instance (s : ClusterState) : Decidable s.IsNonTarget :=
  inferInstanceAs (Decidable (0 < s.activeTerminals))

instance (s : ClusterState) : Decidable s.IsTarget :=
  inferInstanceAs (Decidable (s.activeTerminals = 0))

@[simp]
theorem not_isNonTarget_iff (s : ClusterState) : ¬ s.IsNonTarget ↔ s.IsTarget := by
  simp [IsNonTarget, IsTarget]

@[simp]
theorem not_isTarget_iff (s : ClusterState) : ¬ s.IsTarget ↔ s.IsNonTarget := by
  simp [IsNonTarget, IsTarget]

theorem isTarget_iff_forall_zero (s : ClusterState) :
    s.IsTarget ↔ ∀ i : Fin s.numClusters, s.counts i = 0 := by
  simp [IsTarget, activeTerminals, Finset.sum_eq_zero_iff]

/-- Initial single-cluster state in $G^N_1$ with $N$ active terminals in cluster `0`. -/
def singleCluster (N : ℕ) : ClusterState where
  numClusters := 1
  numClusters_pos := Nat.zero_lt_one
  counts := fun _ ↦ N

theorem singleCluster_def (N : ℕ) :
    singleCluster N = ⟨1, Nat.zero_lt_one, fun _ ↦ N⟩ := rfl

@[simp]
theorem singleCluster_numClusters (N : ℕ) : (singleCluster N).numClusters = 1 := rfl

@[simp]
theorem singleCluster_counts (N : ℕ) (i : Fin 1) : (singleCluster N).counts i = N := rfl

@[simp]
theorem singleCluster_activeTerminals (N : ℕ) : (singleCluster N).activeTerminals = N := by
  rw [activeTerminals, singleCluster, Fin.sum_univ_one]

end ClusterState

/-- Feasible action $\mathbf{p}^s \in \mathcal{A}^s = [0, 1]^{s_M}$ at state $s$ (Eq. 6). -/
def IsValidAction (s : ClusterState) (p : Fin s.numClusters → ℝ) : Prop :=
  ∀ i : Fin s.numClusters, p i ∈ Set.Icc (0 : ℝ) 1

theorem isValidAction_def (s : ClusterState) (p : Fin s.numClusters → ℝ) :
    IsValidAction s p ↔ ∀ i : Fin s.numClusters, p i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Policy action selecting all clusters to transmit with probability $1$ (Theorem 1). -/
def allTransmitAction (s : ClusterState) : Fin s.numClusters → ℝ :=
  fun _ ↦ 1

theorem isValidAction_allTransmit (s : ClusterState) : IsValidAction s (allTransmitAction s) :=
  fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- Uniform transmission action assigning probability $p \in [0, 1]$ to every cluster. -/
def uniformAction (s : ClusterState) (p : ℝ) : Fin s.numClusters → ℝ :=
  fun _ ↦ p

theorem uniformAction_def (s : ClusterState) (p : ℝ) :
    uniformAction s p = fun _ ↦ p := rfl

theorem isValidAction_uniform {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : ClusterState) :
    IsValidAction s (uniformAction s p) :=
  fun _ ↦ hp

/-- Single-cluster deterministic action transmitting with probability $1$ in cluster $k$ and $0$
elsewhere (Theorem 3, Eq. 50). -/
def singleClusterAction (s : ClusterState) (k : Fin s.numClusters) : Fin s.numClusters → ℝ :=
  fun i ↦ if i = k then 1 else 0

theorem singleClusterAction_def (s : ClusterState) (k : Fin s.numClusters) :
    singleClusterAction s k = fun i ↦ if i = k then 1 else 0 := rfl

theorem isValidAction_singleCluster (s : ClusterState) (k : Fin s.numClusters) :
    IsValidAction s (singleClusterAction s k) := by
  intro i
  by_cases hik : i = k <;> simp [singleClusterAction, hik]

/-- Product factor $\prod_{i=1}^{s_M} \binom{\eta_s^i}{\eta_{s'}^i} (1 - p_i)^{\eta_{s'}^i}
p_i^{\eta_s^i - \eta_{s'}^i}$ appearing in Eq. 7, written with `Fin.cast` when $s'_M = s_M$ or
$s'_M = s_M + 1$. -/
def transitionProd (s : ClusterState) (p : Fin s.numClusters → ℝ)
    (nextCount : Fin s.numClusters → ℕ) : ℝ :=
  ∏ i : Fin s.numClusters,
    (Nat.choose (s.counts i) (nextCount i) : ℝ) *
      (1 - p i) ^ (nextCount i) * (p i) ^ (s.counts i - nextCount i)

theorem transitionProd_def (s : ClusterState) (p : Fin s.numClusters → ℝ)
    (nextCount : Fin s.numClusters → ℕ) :
    transitionProd s p nextCount =
      ∏ i : Fin s.numClusters,
        (Nat.choose (s.counts i) (nextCount i) : ℝ) *
          (1 - p i) ^ (nextCount i) * (p i) ^ (s.counts i - nextCount i) := rfl

/-- State transition probability $P(s' \mid s, \mathbf{p}^s)$ (Eqs. 7–8). -/
noncomputable def transitionProb (s : ClusterState) (p : Fin s.numClusters → ℝ)
    (s' : ClusterState) : ℝ :=
  if h1 : s'.numClusters = s.numClusters + 1 then
    let c' : Fin s.numClusters → ℕ := fun i ↦ s'.counts (i.castSucc.cast h1.symm)
    if s'.activeTerminals = s.activeTerminals ∧
        1 < ∑ i : Fin s.numClusters, (s.counts i - c' i) then
      transitionProd s p c'
    else
      0
  else if h2 : s'.numClusters = s.numClusters then
    let c' : Fin s.numClusters → ℕ := fun i ↦ s'.counts (i.cast h2.symm)
    if (s'.activeTerminals + 1 = s.activeTerminals ∧
          ∑ i : Fin s.numClusters, (s.counts i - c' i) = 1) ∨ s' = s then
      transitionProd s p c'
    else
      0
  else
    0

theorem transitionProb_def (s : ClusterState) (p : Fin s.numClusters → ℝ)
    (s' : ClusterState) :
    transitionProb s p s' =
      if h1 : s'.numClusters = s.numClusters + 1 then
        let c' : Fin s.numClusters → ℕ := fun i ↦ s'.counts (i.castSucc.cast h1.symm)
        if s'.activeTerminals = s.activeTerminals ∧
            1 < ∑ i : Fin s.numClusters, (s.counts i - c' i) then
          transitionProd s p c'
        else
          0
      else if h2 : s'.numClusters = s.numClusters then
        let c' : Fin s.numClusters → ℕ := fun i ↦ s'.counts (i.cast h2.symm)
        if (s'.activeTerminals + 1 = s.activeTerminals ∧
              ∑ i : Fin s.numClusters, (s.counts i - c' i) = 1) ∨ s' = s then
          transitionProd s p c'
        else
          0
      else
        0 := rfl

/-- Observation probability $Q(o \mid s, s')$ (Eqs. 9–11). -/
def observationProb (o : ChannelFeedback) (s s' : ClusterState) : ℝ :=
  match o with
  | .idle => if s' = s then 1 else 0
  | .success => if s'.activeTerminals + 1 = s.activeTerminals ∧ s'.numClusters = s.numClusters
      then 1 else 0
  | .collision => if s'.activeTerminals = s.activeTerminals ∧ s'.numClusters = s.numClusters + 1
      then 1 else 0

/-- Stage cost $C(s)$ equal to $1$ on non-target states $s \in \mathcal{S}$ and $0$ on target
states $s \in \mathcal{T}$ (Eq. 12). -/
def stateCost (s : ClusterState) : ℝ :=
  if s.IsNonTarget then 1 else 0

@[simp]
theorem stateCost_of_isNonTarget {s : ClusterState} (hs : s.IsNonTarget) : stateCost s = 1 := by
  simp [stateCost, hs]

@[simp]
theorem stateCost_of_isTarget {s : ClusterState} (hs : s.IsTarget) : stateCost s = 0 := by
  simp [stateCost, hs]

theorem stateCost_nonneg (s : ClusterState) : 0 ≤ stateCost s := by
  unfold stateCost; split_ifs <;> norm_num

/-! ### Basic Properties of the Transition & Observation Kernels -/

theorem transitionProd_nonneg {s : ClusterState} {p : Fin s.numClusters → ℝ}
    (hp : IsValidAction s p) (c' : Fin s.numClusters → ℕ) :
    0 ≤ transitionProd s p c' := by
  unfold transitionProd
  refine Finset.prod_induction _ (fun x ↦ 0 ≤ x) (fun _ _ ha hb ↦ mul_nonneg ha hb) zero_le_one ?_
  intro i _
  rcases hp i with ⟨hp0, hp1⟩
  have h1p : 0 ≤ 1 - p i := sub_nonneg.mpr hp1
  positivity

theorem transitionProb_nonneg {s : ClusterState} {p : Fin s.numClusters → ℝ}
    (hp : IsValidAction s p) (s' : ClusterState) :
    0 ≤ transitionProb s p s' := by
  unfold transitionProb
  by_cases h1 : s'.numClusters = s.numClusters + 1
  · rw [dite_eq_left h1]
    dsimp only
    split_ifs
    · exact transitionProd_nonneg hp _
    · exact le_rfl
  · rw [dite_eq_right h1]
    by_cases h2 : s'.numClusters = s.numClusters
    · rw [dite_eq_left h2]
      dsimp only
      split_ifs
      · exact transitionProd_nonneg hp _
      · exact le_rfl
    · rw [dite_eq_right h2]

/-- If `transitionProb s p s' ≠ 0` under a valid action, then `s'.counts i ≤ s.counts i` for every
existing cluster `i < s.numClusters` (since `Nat.choose (s.counts i) (s'.counts i) = 0` when
`s.counts i < s'.counts i`). -/
theorem transitionProb_ne_zero_counts_le {s : ClusterState} {p : Fin s.numClusters → ℝ}
    {s' : ClusterState} (h : transitionProb s p s' ≠ 0) :
    (∀ h1 : s'.numClusters = s.numClusters + 1, ∀ i : Fin s.numClusters,
      s'.counts (i.castSucc.cast h1.symm) ≤ s.counts i) ∧
    (∀ h2 : s'.numClusters = s.numClusters, ∀ i : Fin s.numClusters,
      s'.counts (i.cast h2.symm) ≤ s.counts i) := by
  unfold transitionProb at h
  by_cases h1 : s'.numClusters = s.numClusters + 1
  · rw [dite_eq_left h1] at h
    dsimp only at h
    split_ifs at h with hcond1
    · refine ⟨fun h1' i ↦ ?_, fun h2' _ ↦ by omega⟩
      by_contra hlt
      push Not at hlt
      apply h
      unfold transitionProd
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hch : Nat.choose (s.counts i) (s'.counts (i.castSucc.cast h1'.symm)) = 0 :=
        Nat.choose_eq_zero_of_lt hlt
      simp [hch]
    · exact (h rfl).elim
  · rw [dite_eq_right h1] at h
    by_cases h2 : s'.numClusters = s.numClusters
    · rw [dite_eq_left h2] at h
      dsimp only at h
      split_ifs at h with hcond2
      · refine ⟨fun h1' _ ↦ by omega, fun h2' i ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        apply h
        unfold transitionProd
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        have hch : Nat.choose (s.counts i) (s'.counts (i.cast h2'.symm)) = 0 :=
          Nat.choose_eq_zero_of_lt hlt
        simp [hch]
      · exact (h rfl).elim
    · rw [dite_eq_right h2] at h
      exact (h rfl).elim

/-- Under any valid action, active terminal count cannot increase and drops by at most `1` in a
single step. -/
theorem transitionProb_ne_zero_activeTerminals {s : ClusterState} {p : Fin s.numClusters → ℝ}
    {s' : ClusterState} (h : transitionProb s p s' ≠ 0) :
    s'.activeTerminals ≤ s.activeTerminals ∧ s.activeTerminals ≤ s'.activeTerminals + 1 := by
  unfold transitionProb at h
  by_cases h1 : s'.numClusters = s.numClusters + 1
  · rw [dite_eq_left h1] at h
    dsimp only at h
    split_ifs at h with hcond1
    · omega
    · exact (h rfl).elim
  · rw [dite_eq_right h1] at h
    by_cases h2 : s'.numClusters = s.numClusters
    · rw [dite_eq_left h2] at h
      dsimp only at h
      split_ifs at h with hcond2
      · rcases hcond2 with ⟨hsucc, _⟩ | rfl <;> omega
      · exact (h rfl).elim
    · rw [dite_eq_right h2] at h
      exact (h rfl).elim

/-- Target states ($s_N = 0$) are absorbing with probability $1$ under every valid action. -/
theorem transitionProb_of_isTarget {s : ClusterState} (hs : s.IsTarget)
    (p : Fin s.numClusters → ℝ) (s' : ClusterState) :
    transitionProb s p s' = if s' = s then 1 else 0 := by
  have hz : ∀ i : Fin s.numClusters, s.counts i = 0 :=
    (ClusterState.isTarget_iff_forall_zero s).mp hs
  by_cases heq : s' = s
  · subst s'
    have hne : s.numClusters ≠ s.numClusters + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
    unfold transitionProb
    rw [dite_eq_right hne, dite_eq_left rfl]
    simp [transitionProd, hz]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
    unfold transitionProb
    by_cases h1 : s'.numClusters = s.numClusters + 1
    · rw [dite_eq_left h1]
      dsimp only
      split_ifs with hcond1
      · rcases hcond1 with ⟨_, hgt⟩
        have hsum0 : ∑ i : Fin s.numClusters,
            (s.counts i - s'.counts (i.castSucc.cast h1.symm)) = 0 := by
          apply Finset.sum_eq_zero; intro i _; simp [hz i]
        omega
      · rfl
    · rw [dite_eq_right h1]
      by_cases h2 : s'.numClusters = s.numClusters
      · rw [dite_eq_left h2]
        dsimp only
        split_ifs with hcond2
        · rcases hcond2 with ⟨hsucc, _⟩ | rfl
          · rw [hs] at hsucc; omega
          · exact (heq rfl).elim
        · rfl
      · rw [dite_eq_right h2]

/-- Finite support set of states `s'` reachable in one step from `s` under any action:
either `s'_M = s_M` with `s'.counts i ≤ s.counts i` (idle or success), or
`s'_M = s_M + 1` with `s'.counts i ≤ s.counts i` for `i < s_M` and
`s'.counts s_M = ∑ i, (s.counts i - s'.counts i)` (collision). -/
def reachableStates (s : ClusterState) : Finset ClusterState :=
  let sameM : Finset ClusterState :=
    (Fintype.piFinset (fun i : Fin s.numClusters ↦ Finset.range (s.counts i + 1))).image
      (fun c ↦ ⟨s.numClusters, s.numClusters_pos, c⟩)
  let nextM : Finset ClusterState :=
    (Fintype.piFinset (fun i : Fin s.numClusters ↦ Finset.range (s.counts i + 1))).image
      (fun c ↦ ⟨s.numClusters + 1, Nat.succ_pos _,
        Fin.snoc c (∑ i : Fin s.numClusters, (s.counts i - c i))⟩)
  sameM ∪ nextM

theorem reachableStates_def (s : ClusterState) :
    reachableStates s =
      ((Fintype.piFinset (fun i : Fin s.numClusters ↦ Finset.range (s.counts i + 1))).image
        (fun c ↦ ⟨s.numClusters, s.numClusters_pos, c⟩)) ∪
      ((Fintype.piFinset (fun i : Fin s.numClusters ↦ Finset.range (s.counts i + 1))).image
        (fun c ↦ ⟨s.numClusters + 1, Nat.succ_pos _,
          Fin.snoc c (∑ i : Fin s.numClusters, (s.counts i - c i))⟩)) := rfl

theorem mem_reachableStates_of_transitionProb_ne_zero {s : ClusterState}
    {p : Fin s.numClusters → ℝ} {s' : ClusterState} (h : transitionProb s p s' ≠ 0) :
    s' ∈ reachableStates s := by
  have ⟨hle1, hle2⟩ := transitionProb_ne_zero_counts_le h
  unfold transitionProb at h
  simp only [reachableStates, Finset.mem_union, Finset.mem_image,
    Fintype.mem_piFinset, Finset.mem_range]
  by_cases h1 : s'.numClusters = s.numClusters + 1
  · rw [dite_eq_left h1] at h
    dsimp only at h
    split_ifs at h with hcond1
    · right
      obtain ⟨M', hM', d'⟩ := s'
      dsimp only at h1 hle1
      subst M'
      let c : Fin s.numClusters → ℕ := fun i ↦ d' i.castSucc
      refine ⟨c, fun i ↦ Nat.lt_succ_of_le (hle1 rfl i), ?_⟩
      congr 1
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last]
        have hsum_eq : (⟨s.numClusters + 1, hM', d'⟩ : ClusterState).activeTerminals =
            (∑ i : Fin s.numClusters, c i) + d' (Fin.last s.numClusters) := by
          unfold ClusterState.activeTerminals
          rw [Fin.sum_univ_castSucc]
        have htot : (∑ i : Fin s.numClusters, (s.counts i - c i)) +
            ∑ i : Fin s.numClusters, c i = s.activeTerminals := by
          rw [← Finset.sum_add_distrib]
          unfold ClusterState.activeTerminals
          refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle1 rfl i)
        omega
      · intro i
        rw [Fin.snoc_castSucc]
    · exact (h rfl).elim
  · rw [dite_eq_right h1] at h
    by_cases h2 : s'.numClusters = s.numClusters
    · rw [dite_eq_left h2] at h
      dsimp only at h
      split_ifs at h with hcond2
      · rcases hcond2 with ⟨_, _⟩ | rfl
        · left
          obtain ⟨M', hM', d'⟩ := s'
          dsimp only at h2 hle2
          subst M'
          refine ⟨d', fun i ↦ Nat.lt_succ_of_le (hle2 rfl i), rfl⟩
        · left
          obtain ⟨M', hM', d'⟩ := s'
          refine ⟨d', fun i ↦ Nat.lt_succ_self _, rfl⟩
      · exact (h rfl).elim
    · rw [dite_eq_right h2] at h
      exact (h rfl).elim

/-- Binomial expansion of `∑ c ∈ piFinset (range (n + 1)), transitionProd s p c = 1`. -/
theorem sum_transitionProd_eq_one (s : ClusterState) (p : Fin s.numClusters → ℝ) :
    ∑ c ∈ Fintype.piFinset (fun i : Fin s.numClusters ↦ Finset.range (s.counts i + 1)),
      transitionProd s p c = 1 := by
  unfold transitionProd
  have hprod := Finset.prod_univ_sum
    (t := fun i : Fin s.numClusters ↦ Finset.range (s.counts i + 1))
    (f := fun i k ↦ (Nat.choose (s.counts i) k : ℝ) * (1 - p i) ^ k * (p i) ^ (s.counts i - k))
  rw [← hprod]
  apply Finset.prod_eq_one
  intro i _
  rw [Finset.sum_range_succ']
  have hbin : ∑ k ∈ Finset.range (s.counts i + 1),
      (Nat.choose (s.counts i) k : ℝ) * (1 - p i) ^ k * (p i) ^ (s.counts i - k) =
      ((1 - p i) + p i) ^ (s.counts i) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hbin' : (∑ k ∈ Finset.range (s.counts i),
      (Nat.choose (s.counts i) (k + 1) : ℝ) * (1 - p i) ^ (k + 1) *
        (p i) ^ (s.counts i - (k + 1))) +
      (Nat.choose (s.counts i) 0 : ℝ) * (1 - p i) ^ 0 * (p i) ^ (s.counts i - 0) =
      ((1 - p i) + p i) ^ (s.counts i) := by
    rw [← Finset.sum_range_succ' (fun k ↦
      (Nat.choose (s.counts i) k : ℝ) * (1 - p i) ^ k * (p i) ^ (s.counts i - k)), hbin]
  simpa using hbin'

/-- Fundamental probability normalization: for every state $s$ and action $\mathbf{p}$,
the transition probabilities sum to $1$ over `reachableStates s`. -/
theorem sum_transitionProb_eq_one (s : ClusterState) (p : Fin s.numClusters → ℝ) :
    ∑ s' ∈ reachableStates s, transitionProb s p s' = 1 := by
  let dom := Fintype.piFinset (fun i : Fin s.numClusters ↦ Finset.range (s.counts i + 1))
  let fSame : (Fin s.numClusters → ℕ) → ClusterState :=
    fun c ↦ ⟨s.numClusters, s.numClusters_pos, c⟩
  let fNext : (Fin s.numClusters → ℕ) → ClusterState :=
    fun c ↦ ⟨s.numClusters + 1, Nat.succ_pos _,
      Fin.snoc c (∑ i : Fin s.numClusters, (s.counts i - c i))⟩
  have hinjSame : Function.Injective fSame :=
    fun _ _ h ↦ eq_of_heq (ClusterState.mk.inj h).2
  have hinjNext : Function.Injective fNext := by
    intro c₁ c₂ h
    have hc := eq_of_heq (ClusterState.mk.inj h).2
    funext i
    have := congrFun hc i.castSucc
    simpa [Fin.snoc_castSucc] using this
  have hdisj : Disjoint (dom.image fSame) (dom.image fNext) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨c₂, _, hc⟩
    have hnum : (fNext c₂).numClusters = (fSame c₁).numClusters :=
      congrArg ClusterState.numClusters hc
    simp [fNext, fSame] at hnum
  have hsame : ∀ c ∈ dom, transitionProb s p (fSame c) =
      if ∑ i : Fin s.numClusters, (s.counts i - c i) ≤ 1 then transitionProd s p c else 0 := by
    intro c hc
    have hle : ∀ i, c i ≤ s.counts i := by
      intro i
      have := (Fintype.mem_piFinset.mp hc) i
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
    have hsum_add : (∑ i : Fin s.numClusters, (s.counts i - c i)) +
        (fSame c).activeTerminals = s.activeTerminals := by
      unfold ClusterState.activeTerminals fSame
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    have hne : (fSame c).numClusters ≠ s.numClusters + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
    unfold transitionProb
    rw [dite_eq_right hne, dite_eq_left rfl]
    dsimp only
    have h0_iff : ∑ i : Fin s.numClusters, (s.counts i - c i) = 0 ↔ c = s.counts := by
      rw [Finset.sum_eq_zero_iff]
      constructor
      · intro h0
        funext i
        have := h0 i (Finset.mem_univ i)
        have hlei := hle i
        omega
      · rintro rfl i _; simp
    by_cases hle1 : ∑ i : Fin s.numClusters, (s.counts i - c i) ≤ 1
    · have hcond : ((fSame c).activeTerminals + 1 = s.activeTerminals ∧
          ∑ i : Fin s.numClusters, (s.counts i - (fSame c).counts (i.cast rfl)) = 1) ∨
          fSame c = s := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · right
          have hc_eq := h0_iff.mp h0
          subst hc_eq; rfl
        · left
          refine ⟨by omega, h1⟩
      rw [ite_eq_left_of_eq_true (h := eq_true hle1), ite_eq_left_of_eq_true (h := eq_true hcond)]
      rfl
    · have hncond : ¬ (((fSame c).activeTerminals + 1 = s.activeTerminals ∧
          ∑ i : Fin s.numClusters, (s.counts i - (fSame c).counts (i.cast rfl)) = 1) ∨
          fSame c = s) := by
        rintro (⟨_, h1⟩ | hcfg)
        · omega
        · have hc_eq : c = s.counts := eq_of_heq (ClusterState.mk.inj hcfg).2
          have h0 := h0_iff.mpr hc_eq
          omega
      rw [ite_eq_right_of_eq_false (h := eq_false hle1),
        ite_eq_right_of_eq_false (h := eq_false hncond)]
  have hnext : ∀ c ∈ dom, transitionProb s p (fNext c) =
      if 1 < ∑ i : Fin s.numClusters, (s.counts i - c i) then transitionProd s p c else 0 := by
    intro c hc
    have hle : ∀ i, c i ≤ s.counts i := by
      intro i
      have := (Fintype.mem_piFinset.mp hc) i
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
    have hact : (fNext c).activeTerminals = s.activeTerminals := by
      unfold ClusterState.activeTerminals fNext
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    unfold transitionProb
    rw [dite_eq_left rfl]
    dsimp only [fNext] at hact ⊢
    rw [hact]
    simp only [Fin.cast_refl, id_eq, Fin.snoc_castSucc, true_and]
  have hreach : reachableStates s = dom.image fSame ∪ dom.image fNext := rfl
  rw [hreach, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinjSame h),
    Finset.sum_image (fun _ _ _ _ h ↦ hinjNext h), ← Finset.sum_add_distrib]
  have hcomb : ∑ c ∈ dom, (transitionProb s p (fSame c) + transitionProb s p (fNext c)) =
      ∑ c ∈ dom, transitionProd s p c := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [hsame c hc, hnext c hc]
    split_ifs <;> linarith
  rw [hcomb, sum_transitionProd_eq_one]

end Papers.arxiv_2504_02376
