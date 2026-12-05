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

public import Papers.arxiv_2504_02376.ProtocolModel
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.Real

/-!
# Equivalent Belief MDP, Optimal Policy on $\mathcal{B}_1$, and Initial Poisson Belief

This module formalizes Section III-B (`Equivalent Belief MDP`, Eqs. 14–28, Theorem 1
`thm:OptimalActionBeliefMDP`) and the Section V Poisson/Binomial initial belief distribution
(Eqs. 54–55) of Chen and Chen (`arXiv:2504.02376v1`).

## Main declarations

* `BeliefState`: probability distribution $b$ over $\mathcal{S} \cup \mathcal{T}$ whose supported
  states share a common cluster count $b_M \ge 1$.
* `IsTargetBelief`, `IsSingleTerminalBelief`: target belief set $\mathcal{T}_{\mathrm{bel}}$ and
  at-most-one-active-terminal belief set $\mathcal{B}_1$.
* `IsValidBeliefAction`, `jointStateObsProb`, `obsProb`, `beliefUpdate`: feasible belief action
  space $\mathcal{A}^b = [0, 1]^{b_M}$ (Eq. 14), joint state-observation probability
  $b_{\mathbf{p}}(s, o)$ (Eq. 16), observation probability $b_{\mathbf{p}}(o)$ (Eq. 17), and
  Bayes belief transition $b_{\mathbf{p}}^o$ (Eq. 15).
* `beliefCost`, `expectedStateCost`, `beliefBellmanOp`, `beliefVIAIter`: belief stage cost
  $C^b(b)$ (Eq. 19), Bellman optimality operator (Eq. 20), and VIA iterates $V_i(b)$ (Eq. 23).
* `theorem_1_optimal_via`, `theorem_1_bellman_fixed_point`, `theorem_1_reachability`: Theorem 1
  (`thm:OptimalActionBeliefMDP`), establishing that transmitting with probability $1$ in every
  cluster achieves value $1$ on $\mathcal{B}_1 \setminus \mathcal{T}_{\mathrm{bel}}$ in every VIA
  iteration and at every non-negative Bellman fixed point, and that $\mathcal{B}_1$ is reachable
  with strictly positive probability from a bounded single-cluster initial belief.
* `poissonArrivalProb`, `activeTerminalInitProb`, `poissonInitialBelief`: Section V initial
  Poisson packet-arrival and Binomial active-terminal belief distribution (Eqs. 54–55).

## Source correspondence

* Section III-B, Eqs. 14–23 & Theorem 1 (`thm:OptimalActionBeliefMDP`).
* Section V (`sec:NumericalResults`), Eqs. 54–55.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02376

open Finset BigOperators

private theorem isNonTarget_iff_pos (s : ClusterState) :
    s.IsNonTarget ↔ 0 < s.activeTerminals := Iff.rfl

private theorem activeTerminals_eq_sum (s : ClusterState) :
    s.activeTerminals = ∑ i : Fin s.numClusters, s.counts i := rfl

private theorem singleCluster_eq_mk (N : ℕ) :
    ClusterState.singleCluster N = ⟨1, Nat.zero_lt_one, fun _ ↦ N⟩ := rfl

private theorem observationProb_idle (s s' : ClusterState) :
    observationProb .idle s s' = if s' = s then 1 else 0 := rfl

private theorem observationProb_success (s s' : ClusterState) :
    observationProb .success s s' =
      if s'.activeTerminals + 1 = s.activeTerminals ∧ s'.numClusters = s.numClusters
      then 1 else 0 := rfl

private theorem observationProb_collision (s s' : ClusterState) :
    observationProb .collision s s' =
      if s'.activeTerminals = s.activeTerminals ∧ s'.numClusters = s.numClusters + 1
      then 1 else 0 := rfl

private theorem stateCost_le_one (s : ClusterState) : stateCost s ≤ 1 := by
  by_cases h : s.IsNonTarget
  · rw [stateCost_of_isNonTarget h]
  · rw [ClusterState.not_isNonTarget_iff] at h
    rw [stateCost_of_isTarget h]
    exact zero_le_one

private theorem transitionProd_eq (s : ClusterState) (p : Fin s.numClusters → ℝ)
    (nextCount : Fin s.numClusters → ℕ) :
    transitionProd s p nextCount = ∏ i : Fin s.numClusters,
      (Nat.choose (s.counts i) (nextCount i) : ℝ) *
        (1 - p i) ^ (nextCount i) * (p i) ^ (s.counts i - nextCount i) := rfl

private theorem transitionProb_of_succ {s s' : ClusterState} (p : Fin s.numClusters → ℝ)
    (h1 : s'.numClusters = s.numClusters + 1) :
    transitionProb s p s' =
      if s'.activeTerminals = s.activeTerminals ∧
          1 < ∑ i : Fin s.numClusters, (s.counts i - s'.counts (i.castSucc.cast h1.symm)) then
        transitionProd s p (fun i ↦ s'.counts (i.castSucc.cast h1.symm))
      else 0 :=
  dite_eq_left h1

private theorem transitionProb_of_same {s s' : ClusterState} (p : Fin s.numClusters → ℝ)
    (h2 : s'.numClusters = s.numClusters) :
    transitionProb s p s' =
      if (s'.activeTerminals + 1 = s.activeTerminals ∧
            ∑ i : Fin s.numClusters, (s.counts i - s'.counts (i.cast h2.symm)) = 1) ∨ s' = s then
        transitionProd s p (fun i ↦ s'.counts (i.cast h2.symm))
      else 0 := by
  have hne : s'.numClusters ≠ s.numClusters + 1 := by omega
  exact (dite_eq_right hne).trans (dite_eq_left h2)

private theorem transitionProb_of_ne {s s' : ClusterState} (p : Fin s.numClusters → ℝ)
    (h1 : s'.numClusters ≠ s.numClusters + 1) (h2 : s'.numClusters ≠ s.numClusters) :
    transitionProb s p s' = 0 :=
  (dite_eq_right h1).trans (dite_eq_right h2)

/-! ### Belief States & Subsets $\mathcal{T}_{\mathrm{bel}}, \mathcal{B}_1$ (Section III-B) -/

/-- A belief state $b \in \mathcal{B}$ over $\mathcal{S} \cup \mathcal{T}$: a finitely supported
probability distribution whose supported states share a consistent cluster count $b_M \ge 1$. -/
@[ext]
structure BeliefState where
  /-- Probability mass function $b(s)$ over cluster states. -/
  prob : ClusterState →₀ ℝ
  /-- Non-negativity of belief probabilities. -/
  nonneg : ∀ s : ClusterState, 0 ≤ prob s
  /-- Total probability mass equals $1$. -/
  sum_one : prob.sum (fun _ v ↦ v) = 1
  /-- All states with positive probability share the same cluster count $s_M$. -/
  clusterConsistent : ∀ s₁ s₂ : ClusterState,
    0 < prob s₁ → 0 < prob s₂ → s₁.numClusters = s₂.numClusters

namespace BeliefState

theorem support_nonempty (b : BeliefState) : b.prob.support.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have h0 : b.prob.sum (fun _ v ↦ v) = 0 := by
    rw [Finsupp.sum, hempty, Finset.sum_empty]
  linarith [b.sum_one]

/-- Common cluster count $b_M \ge 1$ shared by all states with positive probability under `b`. -/
noncomputable def numClusters (b : BeliefState) : ℕ :=
  b.support_nonempty.choose.numClusters

theorem numClusters_pos (b : BeliefState) : 0 < b.numClusters :=
  b.support_nonempty.choose.numClusters_pos

theorem numClusters_eq_of_pos {b : BeliefState} {s : ClusterState} (hs : 0 < b.prob s) :
    s.numClusters = b.numClusters := by
  have hmem : b.support_nonempty.choose ∈ b.prob.support := b.support_nonempty.choose_spec
  have hpos : 0 < b.prob b.support_nonempty.choose :=
    lt_of_le_of_ne (b.nonneg _) (Finsupp.mem_support_iff.mp hmem).symm
  exact b.clusterConsistent s _ hs hpos

theorem prob_eq_zero_of_numClusters_ne {b : BeliefState} {s : ClusterState}
    (hne : s.numClusters ≠ b.numClusters) : b.prob s = 0 := by
  by_contra hnz
  have hpos : 0 < b.prob s := lt_of_le_of_ne (b.nonneg s) (Ne.symm hnz)
  exact hne (numClusters_eq_of_pos hpos)

/-- Point-mass belief concentrated on a single cluster state `s`. -/
noncomputable def single (s : ClusterState) : BeliefState where
  prob := Finsupp.single s 1
  nonneg s' := by
    by_cases h : s = s'
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
  sum_one := Finsupp.sum_single_index (by simp)
  clusterConsistent s₁ s₂ h1 h2 := by
    have hs1 : s = s₁ := by
      by_contra h
      rw [Finsupp.single_eq_of_ne (Ne.symm h)] at h1
      exact lt_irrefl 0 h1
    have hs2 : s = s₂ := by
      by_contra h
      rw [Finsupp.single_eq_of_ne (Ne.symm h)] at h2
      exact lt_irrefl 0 h2
    subst hs1; subst hs2; rfl

@[simp]
theorem single_prob (s : ClusterState) : (single s).prob = Finsupp.single s 1 := rfl

@[simp]
theorem single_numClusters (s : ClusterState) : (single s).numClusters = s.numClusters := by
  symm
  apply numClusters_eq_of_pos
  simp

end BeliefState

/-- Target belief state predicate $b \in \mathcal{T}_{\mathrm{bel}}$: every non-target state has
probability $0$ (Section III-B). -/
def IsTargetBelief (b : BeliefState) : Prop :=
  ∀ s : ClusterState, s.IsNonTarget → b.prob s = 0

/-- Belief state subset $\mathcal{B}_1$: every state with $s_N > 1$ active terminals has
probability $0$ (Theorem 1). -/
def IsSingleTerminalBelief (b : BeliefState) : Prop :=
  ∀ s : ClusterState, 1 < s.activeTerminals → b.prob s = 0

theorem isTargetBelief_single_zero :
    IsTargetBelief (BeliefState.single (ClusterState.singleCluster 0)) := by
  intro s hs
  have hne : ClusterState.singleCluster 0 ≠ s := by
    intro heq
    subst heq
    rw [isNonTarget_iff_pos, ClusterState.singleCluster_activeTerminals] at hs
    exact Nat.lt_irrefl 0 hs
  exact Finsupp.single_eq_of_ne (Ne.symm hne)

/-! ### Belief Actions, Joint Observation Probabilities & Bayes Update (Eqs. 14–18) -/

/-- Feasible action $\mathbf{p}^b \in \mathcal{A}^b = [0, 1]^{b_M}$ at belief state `b` (Eq. 14). -/
def IsValidBeliefAction (b : BeliefState) (p : Fin b.numClusters → ℝ) : Prop :=
  ∀ i : Fin b.numClusters, p i ∈ Set.Icc (0 : ℝ) 1

/-- Policy action selecting all $b_M$ clusters to transmit with probability $1$ (Theorem 1). -/
noncomputable def beliefAllTransmitAction (b : BeliefState) : Fin b.numClusters → ℝ :=
  fun _ ↦ 1

theorem isValidBeliefAction_allTransmit (b : BeliefState) :
    IsValidBeliefAction b (beliefAllTransmitAction b) :=
  fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- Uniform belief action assigning transmission probability `p` to all $b_M$ clusters. -/
noncomputable def beliefUniformAction (b : BeliefState) (p : ℝ) : Fin b.numClusters → ℝ :=
  fun _ ↦ p

theorem isValidBeliefAction_uniform {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : BeliefState) :
    IsValidBeliefAction b (beliefUniformAction b p) :=
  fun _ ↦ hp

/-- Re-indexes a belief action `p : Fin b.numClusters → ℝ` to a state `s'` when
`s'.numClusters = b.numClusters`, and defaults to `0` otherwise. -/
noncomputable def castBeliefAction (b : BeliefState) (p : Fin b.numClusters → ℝ)
    (s' : ClusterState) : Fin s'.numClusters → ℝ :=
  if h : s'.numClusters = b.numClusters then fun i ↦ p (i.cast h) else fun _ ↦ 0

theorem castBeliefAction_of_eq {b : BeliefState} (p : Fin b.numClusters → ℝ)
    {s' : ClusterState} (h : s'.numClusters = b.numClusters) :
    castBeliefAction b p s' = fun i ↦ p (i.cast h) :=
  dite_eq_left h

theorem isValidAction_castBeliefAction {b : BeliefState} {p : Fin b.numClusters → ℝ}
    (hp : IsValidBeliefAction b p) {s' : ClusterState} (h : s'.numClusters = b.numClusters) :
    IsValidAction s' (castBeliefAction b p s') := by
  rw [castBeliefAction_of_eq p h]
  intro i
  exact hp (i.cast h)

/-- Finite superset of states reachable in one step from the support of `b`. -/
def nextSupport (b : BeliefState) : Finset ClusterState :=
  b.prob.support.biUnion reachableStates

/-- Joint probability $b_{\mathbf{p}}(s, o) = \sum_{s'} Q(o \mid s', s) P(s \mid s', \mathbf{p})
b(s')$ of transitioning to state `s` and observing channel feedback `o` (Eq. 16). -/
noncomputable def jointStateObsProb (b : BeliefState) (p : Fin b.numClusters → ℝ)
    (s : ClusterState) (o : ChannelFeedback) : ℝ :=
  ∑ s' ∈ b.prob.support,
    observationProb o s' s * transitionProb s' (castBeliefAction b p s') s * b.prob s'

theorem jointStateObsProb_nonneg {b : BeliefState} {p : Fin b.numClusters → ℝ}
    (hp : IsValidBeliefAction b p) (s : ClusterState) (o : ChannelFeedback) :
    0 ≤ jointStateObsProb b p s o := by
  unfold jointStateObsProb
  refine Finset.sum_nonneg fun s' hs' ↦ ?_
  have hpos : 0 < b.prob s' :=
    lt_of_le_of_ne (b.nonneg s') (Finsupp.mem_support_iff.mp hs').symm
  have hM : s'.numClusters = b.numClusters := BeliefState.numClusters_eq_of_pos hpos
  have hact : IsValidAction s' (castBeliefAction b p s') := isValidAction_castBeliefAction hp hM
  have hobs : 0 ≤ observationProb o s' s := by
    cases o
    · rw [observationProb_idle]; split_ifs <;> norm_num
    · rw [observationProb_success]; split_ifs <;> norm_num
    · rw [observationProb_collision]; split_ifs <;> norm_num
  have htr : 0 ≤ transitionProb s' (castBeliefAction b p s') s := transitionProb_nonneg hact s
  exact mul_nonneg (mul_nonneg hobs htr) (b.nonneg s')

theorem jointStateObsProb_eq_zero_of_not_mem_nextSupport {b : BeliefState}
    (p : Fin b.numClusters → ℝ) {s : ClusterState} (hs : s ∉ nextSupport b)
    (o : ChannelFeedback) : jointStateObsProb b p s o = 0 := by
  unfold jointStateObsProb
  refine Finset.sum_eq_zero fun s' hs' ↦ ?_
  have hnot : s ∉ reachableStates s' := fun hmem ↦
    hs (Finset.mem_biUnion.mpr ⟨s', hs', hmem⟩)
  have htr0 : transitionProb s' (castBeliefAction b p s') s = 0 := by
    by_contra hnz
    exact hnot (mem_reachableStates_of_transitionProb_ne_zero hnz)
  simp [htr0]

/-- Probability $b_{\mathbf{p}}(o) = \sum_{s \in \mathrm{nextSupport}\,b} b_{\mathbf{p}}(s, o)$ of
observing channel feedback `o` after taking action `p` at belief `b` (Eq. 17). -/
noncomputable def obsProb (b : BeliefState) (p : Fin b.numClusters → ℝ)
    (o : ChannelFeedback) : ℝ :=
  ∑ s ∈ nextSupport b, jointStateObsProb b p s o

theorem obsProb_nonneg {b : BeliefState} {p : Fin b.numClusters → ℝ}
    (hp : IsValidBeliefAction b p) (o : ChannelFeedback) : 0 ≤ obsProb b p o :=
  Finset.sum_nonneg fun s _ ↦ jointStateObsProb_nonneg hp s o

theorem sum_observationProb_of_transitionProb_ne_zero {s' s : ClusterState}
    {p' : Fin s'.numClusters → ℝ} (htr : transitionProb s' p' s ≠ 0) :
    ∑ o : ChannelFeedback, observationProb o s' s = 1 := by
  have hchan : (∑ o : ChannelFeedback, observationProb o s' s) =
      observationProb .idle s' s + observationProb .success s' s +
        observationProb .collision s' s := by
    have huniv : (Finset.univ : Finset ChannelFeedback) =
        {.idle, .success, .collision} := rfl
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton, add_assoc]
  rw [hchan, observationProb_idle, observationProb_success, observationProb_collision]
  by_cases h1 : s.numClusters = s'.numClusters + 1
  · rw [transitionProb_of_succ p' h1] at htr
    split_ifs at htr with hcond1
    · rcases hcond1 with ⟨hact, _⟩
      have hne : s ≠ s' := by intro heq; subst heq; omega
      simp [h1, hact, hne]
    · exact (htr rfl).elim
  · by_cases h2 : s.numClusters = s'.numClusters
    · rw [transitionProb_of_same p' h2] at htr
      split_ifs at htr with hcond2
      · rcases hcond2 with ⟨hact, _⟩ | rfl
        · have hne : s ≠ s' := by intro heq; subst heq; omega
          simp [h2, hact, hne]
        · simp
      · exact (htr rfl).elim
    · exact (htr (transitionProb_of_ne p' h1 h2)).elim

/-- Observation probabilities sum to $1$ across $\mathcal{O} = \{0, 1, e\}$ for every belief
state and valid belief action. -/
theorem sum_obsProb_eq_one (b : BeliefState) (p : Fin b.numClusters → ℝ) :
    ∑ o : ChannelFeedback, obsProb b p o = 1 := by
  unfold obsProb jointStateObsProb
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  have hinner : ∀ s' ∈ b.prob.support,
      ∑ s ∈ nextSupport b, ∑ o : ChannelFeedback,
        observationProb o s' s * transitionProb s' (castBeliefAction b p s') s * b.prob s' =
      b.prob s' := by
    intro s' hs'
    have hsub : reachableStates s' ⊆ nextSupport b :=
      Finset.subset_biUnion_of_mem reachableStates hs'
    have h1 : ∀ s ∈ nextSupport b,
        (∑ o : ChannelFeedback,
          observationProb o s' s * transitionProb s' (castBeliefAction b p s') s * b.prob s') =
        transitionProb s' (castBeliefAction b p s') s * b.prob s' := by
      intro s _
      simp_rw [← Finset.sum_mul]
      by_cases htr : transitionProb s' (castBeliefAction b p s') s = 0
      · simp [htr]
      · rw [sum_observationProb_of_transitionProb_ne_zero htr, one_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    rw [← Finset.sum_subset hsub (fun s _ hnot ↦ by
      have htr0 : transitionProb s' (castBeliefAction b p s') s = 0 := by
        by_contra hnz
        exact hnot (mem_reachableStates_of_transitionProb_ne_zero hnz)
      simp [htr0])]
    rw [sum_transitionProb_eq_one, one_mul]
  rw [Finset.sum_congr rfl hinner]
  exact b.sum_one

/-- Posterior probability distribution $b_{\mathbf{p}}^o$ when $b_{\mathbf{p}}(o) > 0$. -/
noncomputable def bayesPosteriorFinsupp (b : BeliefState)
    (p : Fin b.numClusters → ℝ) (o : ChannelFeedback) : ClusterState →₀ ℝ :=
  Finsupp.onFinset (nextSupport b)
    (fun s ↦ jointStateObsProb b p s o / obsProb b p o)
    (fun s hnz ↦ by
      by_contra hnot
      rw [jointStateObsProb_eq_zero_of_not_mem_nextSupport p hnot o, zero_div] at hnz
      exact hnz rfl)

theorem bayesPosteriorFinsupp_apply (b : BeliefState)
    (p : Fin b.numClusters → ℝ) (o : ChannelFeedback) (s : ClusterState) :
    bayesPosteriorFinsupp b p o s = jointStateObsProb b p s o / obsProb b p o :=
  Finsupp.onFinset_apply

/-- Bayes belief update $b_{\mathbf{p}}^o$ upon observing `o` after action `p` at belief `b`
(Eq. 15). When $b_{\mathbf{p}}(o) = 0$, returns the canonical target belief concentrated on
`ClusterState.singleCluster 0`. -/
noncomputable def beliefUpdate (b : BeliefState) (p : Fin b.numClusters → ℝ)
    (hp : IsValidBeliefAction b p) (o : ChannelFeedback) : BeliefState where
  prob := if 0 < obsProb b p o then bayesPosteriorFinsupp b p o
    else Finsupp.single (ClusterState.singleCluster 0) 1
  nonneg s := by
    split_ifs with hpos
    · rw [bayesPosteriorFinsupp_apply]
      exact div_nonneg (jointStateObsProb_nonneg hp s o) (le_of_lt hpos)
    · exact (BeliefState.single (ClusterState.singleCluster 0)).nonneg s
  sum_one := by
    split_ifs with hpos
    · rw [bayesPosteriorFinsupp,
        Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ rfl)]
      simp_rw [Finsupp.onFinset_apply, div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (ne_of_gt hpos)
    · exact (BeliefState.single (ClusterState.singleCluster 0)).sum_one
  clusterConsistent s₁ s₂ hs1 hs2 := by
    split_ifs at hs1 hs2 with hpos
    · rw [bayesPosteriorFinsupp_apply] at hs1 hs2
      have hj1 : 0 < jointStateObsProb b p s₁ o := (div_pos_iff_of_pos_right hpos).mp hs1
      have hj2 : 0 < jointStateObsProb b p s₂ o := (div_pos_iff_of_pos_right hpos).mp hs2
      have hM_eq : ∀ s : ClusterState, 0 < jointStateObsProb b p s o →
          s.numClusters = nextClusterCount b.numClusters o := by
        intro s hj
        unfold jointStateObsProb at hj
        obtain ⟨s', hs', hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hj)
        have hprob_pos : 0 < b.prob s' :=
          lt_of_le_of_ne (b.nonneg s') (Finsupp.mem_support_iff.mp hs').symm
        have hM' : s'.numClusters = b.numClusters := BeliefState.numClusters_eq_of_pos hprob_pos
        have hobs_nz : observationProb o s' s ≠ 0 := by
          intro h0; simp [h0] at hterm
        cases o with
        | idle =>
          rw [observationProb_idle] at hobs_nz
          split_ifs at hobs_nz with heq
          · subst heq; exact hM'
          · exact (hobs_nz rfl).elim
        | success =>
          rw [observationProb_success] at hobs_nz
          split_ifs at hobs_nz with hcond
          · rw [hcond.2, hM']; rfl
          · exact (hobs_nz rfl).elim
        | collision =>
          rw [observationProb_collision] at hobs_nz
          split_ifs at hobs_nz with hcond
          · rw [hcond.2, hM']; rfl
          · exact (hobs_nz rfl).elim
      rw [hM_eq s₁ hj1, hM_eq s₂ hj2]
    · exact (BeliefState.single (ClusterState.singleCluster 0)).clusterConsistent s₁ s₂ hs1 hs2

theorem beliefUpdate_prob_of_obsProb_pos {b : BeliefState} {p : Fin b.numClusters → ℝ}
    (hp : IsValidBeliefAction b p) {o : ChannelFeedback} (hpos : 0 < obsProb b p o)
    (s : ClusterState) :
    (beliefUpdate b p hp o).prob s = jointStateObsProb b p s o / obsProb b p o := by
  unfold beliefUpdate
  dsimp only
  rw [ite_eq_left_of_eq_true (h := eq_true hpos)]
  exact bayesPosteriorFinsupp_apply b p o s

theorem isTargetBelief_beliefUpdate_of_obsProb_eq_zero {b : BeliefState}
    {p : Fin b.numClusters → ℝ} (hp : IsValidBeliefAction b p) {o : ChannelFeedback}
    (h0 : obsProb b p o = 0) :
    IsTargetBelief (beliefUpdate b p hp o) := by
  intro s hs
  have hnot : ¬ (0 < obsProb b p o) := by rw [h0]; exact lt_irrefl 0
  unfold beliefUpdate
  dsimp only
  rw [ite_eq_right_of_eq_false (h := eq_false hnot)]
  exact isTargetBelief_single_zero s hs

theorem isTargetBelief_iff_support (b : BeliefState) :
    IsTargetBelief b ↔ ∀ s ∈ b.prob.support, ¬ s.IsNonTarget := by
  constructor
  · intro ht s hs hnon
    exact Finsupp.mem_support_iff.mp hs (ht s hnon)
  · intro hall s hnon
    by_contra hnz
    exact hall s (Finsupp.mem_support_iff.mpr hnz) hnon

instance (b : BeliefState) : Decidable (IsTargetBelief b) :=
  decidable_of_iff (∀ s ∈ b.prob.support, ¬ s.IsNonTarget) (isTargetBelief_iff_support b).symm

/-! ### Belief Stage Cost, Bellman Equation & Value Iteration (Eqs. 19–23) -/

/-- Stage cost $C^b(b)$ of the belief MDP: $0$ on $\mathcal{T}_{\mathrm{bel}}$ and $1$ otherwise
(Eq. 19). -/
noncomputable def beliefCost (b : BeliefState) : ℝ :=
  if IsTargetBelief b then 0 else 1

/-- Expected POMDP state cost $\sum_{s} C(s) b(s)$ under belief distribution `b`. -/
noncomputable def expectedStateCost (b : BeliefState) : ℝ :=
  b.prob.sum (fun s v ↦ stateCost s * v)

theorem beliefCost_nonneg (b : BeliefState) : 0 ≤ beliefCost b := by
  unfold beliefCost; split_ifs <;> norm_num

theorem expectedStateCost_le_beliefCost (b : BeliefState) :
    expectedStateCost b ≤ beliefCost b := by
  unfold expectedStateCost beliefCost
  by_cases ht : IsTargetBelief b
  · rw [ite_eq_left_of_eq_true (h := eq_true ht)]
    apply le_of_eq
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hpos : 0 < b.prob s :=
      lt_of_le_of_ne (b.nonneg s) (Finsupp.mem_support_iff.mp hs).symm
    have hnt : ¬ s.IsNonTarget := fun hnon ↦ ne_of_gt hpos (ht s hnon)
    rw [ClusterState.not_isNonTarget_iff] at hnt
    simp [hnt]
  · rw [ite_eq_right_of_eq_false (h := eq_false ht), ← b.sum_one]
    unfold Finsupp.sum
    refine Finset.sum_le_sum fun s _ ↦ ?_
    exact mul_le_of_le_one_left (b.nonneg s) (stateCost_le_one s)

/-- Bellman objective $C^b(b) + \sum_{o \in \mathcal{O}} b_{\mathbf{p}}(o) W(b_{\mathbf{p}}^o)$
for value function `W` at belief `b` under valid action `p` (Eq. 20). -/
noncomputable def beliefBellmanObjective (W : BeliefState → ℝ) (b : BeliefState)
    (p : Fin b.numClusters → ℝ) (hp : IsValidBeliefAction b p) : ℝ :=
  beliefCost b + ∑ o : ChannelFeedback, obsProb b p o * W (beliefUpdate b p hp o)

/-- Belief MDP Bellman optimality operator (Eq. 20). -/
noncomputable def beliefBellmanOp (W : BeliefState → ℝ) (b : BeliefState) : ℝ :=
  if IsTargetBelief b then 0
  else sInf {val : ℝ | ∃ (p : Fin b.numClusters → ℝ) (hp : IsValidBeliefAction b p),
    val = beliefBellmanObjective W b p hp}

/-- Interim value function $V_i(b)$ at iteration $i$ of the Value Iteration Algorithm (VIA) for
the belief MDP, initialized at $V_0 \equiv 0$ (Eq. 23). -/
noncomputable def beliefVIAIter : ℕ → BeliefState → ℝ
  | 0, _ => 0
  | i + 1, b => beliefBellmanOp (beliefVIAIter i) b

theorem beliefBellmanObjective_ge_beliefCost {W : BeliefState → ℝ} (hW : ∀ b', 0 ≤ W b')
    (b : BeliefState) (p : Fin b.numClusters → ℝ) (hp : IsValidBeliefAction b p) :
    beliefCost b ≤ beliefBellmanObjective W b p hp := by
  unfold beliefBellmanObjective
  have hsum : 0 ≤ ∑ o : ChannelFeedback, obsProb b p o * W (beliefUpdate b p hp o) :=
    Finset.sum_nonneg fun o _ ↦ mul_nonneg (obsProb_nonneg hp o) (hW _)
  linarith

theorem beliefBellmanOp_nonneg {W : BeliefState → ℝ} (hW : ∀ b', 0 ≤ W b') (b : BeliefState) :
    0 ≤ beliefBellmanOp W b := by
  unfold beliefBellmanOp
  by_cases ht : IsTargetBelief b
  · rw [ite_eq_left_of_eq_true (h := eq_true ht)]
  · rw [ite_eq_right_of_eq_false (h := eq_false ht)]
    refine le_csInf ⟨_, beliefAllTransmitAction b, isValidBeliefAction_allTransmit b, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact le_trans (beliefCost_nonneg b) (beliefBellmanObjective_ge_beliefCost hW b p hp)

theorem beliefVIAIter_nonneg (i : ℕ) (b : BeliefState) : 0 ≤ beliefVIAIter i b := by
  induction i generalizing b with
  | zero => exact le_rfl
  | succ i ih => exact beliefBellmanOp_nonneg ih b

theorem beliefVIAIter_of_isTargetBelief (i : ℕ) {b : BeliefState} (hb : IsTargetBelief b) :
    beliefVIAIter i b = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    unfold beliefVIAIter beliefBellmanOp
    rw [ite_eq_left_of_eq_true (h := eq_true hb)]

/-! ### Theorem 1: Optimal Policy on $\mathcal{B}_1$ & Reachability -/

/-- Applying `beliefAllTransmitAction` at any belief $b \in \mathcal{B}_1$ transitions to a
target belief $b_{\mathbf{p}}^o \in \mathcal{T}_{\mathrm{bel}}$ for every observation $o$. -/
theorem isTargetBelief_beliefUpdate_allTransmit_of_isSingleTerminalBelief {b : BeliefState}
    (hb1 : IsSingleTerminalBelief b) (o : ChannelFeedback) :
    IsTargetBelief (beliefUpdate b (beliefAllTransmitAction b)
      (isValidBeliefAction_allTransmit b) o) := by
  let p₁ := beliefAllTransmitAction b
  let hp₁ := isValidBeliefAction_allTransmit b
  by_cases hobs : 0 < obsProb b p₁ o
  · intro s hs_non
    rw [beliefUpdate_prob_of_obsProb_pos hp₁ hobs s]
    suffices h0 : jointStateObsProb b p₁ s o = 0 by rw [h0, zero_div]
    unfold jointStateObsProb
    refine Finset.sum_eq_zero fun s' hs' ↦ ?_
    have hprob_pos : 0 < b.prob s' :=
      lt_of_le_of_ne (b.nonneg s') (Finsupp.mem_support_iff.mp hs').symm
    have hM' : s'.numClusters = b.numClusters := BeliefState.numClusters_eq_of_pos hprob_pos
    have hact_le1 : s'.activeTerminals ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact ne_of_gt hprob_pos (hb1 s' hgt)
    suffices htr0 : transitionProb s' (castBeliefAction b p₁ s') s = 0 by simp [htr0]
    by_contra htr_nz
    have hprod_zero : ∀ c' : Fin s'.numClusters → ℕ, (∃ i, c' i ≠ 0) →
        transitionProd s' (castBeliefAction b p₁ s') c' = 0 := by
      rintro c' ⟨i, hi⟩
      rw [transitionProd_eq]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have h1m : 1 - (castBeliefAction b p₁ s') i = 0 := by
        rw [castBeliefAction_of_eq p₁ hM']; simp [p₁, beliefAllTransmitAction]
      rw [h1m, zero_pow hi]
      simp
    by_cases h1 : s.numClusters = s'.numClusters + 1
    · rw [transitionProb_of_succ _ h1] at htr_nz
      split_ifs at htr_nz with hcond1
      · rcases hcond1 with ⟨_, hsum_gt⟩
        have hle_sum : ∑ i : Fin s'.numClusters,
            (s'.counts i - s.counts (i.castSucc.cast h1.symm)) ≤ s'.activeTerminals := by
          rw [activeTerminals_eq_sum]
          exact Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _
        omega
      · exact (htr_nz rfl).elim
    · by_cases h2 : s.numClusters = s'.numClusters
      · rw [transitionProb_of_same _ h2] at htr_nz
        split_ifs at htr_nz with hcond2
        · have hex : ∃ i : Fin s'.numClusters, s.counts (i.cast h2.symm) ≠ 0 := by
            by_contra hall0
            push Not at hall0
            have hs_act0 : s.activeTerminals = 0 := by
              rw [activeTerminals_eq_sum]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hj : j = (j.cast h2).cast h2.symm := by ext; rfl
              rw [hj]
              exact hall0 (j.cast h2)
            rw [isNonTarget_iff_pos, hs_act0] at hs_non
            exact Nat.lt_irrefl 0 hs_non
          exact htr_nz (hprod_zero _ hex)
        · exact (htr_nz rfl).elim
      · exact (htr_nz (transitionProb_of_ne _ h1 h2)).elim
  · have h0 : obsProb b p₁ o = 0 :=
      le_antisymm (not_lt.mp hobs) (obsProb_nonneg hp₁ o)
    exact isTargetBelief_beliefUpdate_of_obsProb_eq_zero hp₁ h0

theorem beliefBellmanOp_eq_one_of_isSingleTerminalBelief {W : BeliefState → ℝ}
    (hW_nonneg : ∀ b', 0 ≤ W b') (hW_target : ∀ b', IsTargetBelief b' → W b' = 0)
    {b : BeliefState} (hb_non : ¬ IsTargetBelief b) (hb1 : IsSingleTerminalBelief b) :
    beliefBellmanOp W b = 1 ∧
      beliefBellmanObjective W b (beliefAllTransmitAction b)
        (isValidBeliefAction_allTransmit b) = 1 := by
  let p₁ := beliefAllTransmitAction b
  let hp₁ := isValidBeliefAction_allTransmit b
  have hobj : beliefBellmanObjective W b p₁ hp₁ = 1 := by
    unfold beliefBellmanObjective beliefCost
    rw [ite_eq_right_of_eq_false (h := eq_false hb_non)]
    have hsum0 : ∑ o : ChannelFeedback, obsProb b p₁ o * W (beliefUpdate b p₁ hp₁ o) = 0 := by
      refine Finset.sum_eq_zero fun o _ ↦ ?_
      rw [hW_target _ (isTargetBelief_beliefUpdate_allTransmit_of_isSingleTerminalBelief hb1 o),
        mul_zero]
    linarith
  have hcost1 : beliefCost b = 1 := by
    unfold beliefCost; rw [ite_eq_right_of_eq_false (h := eq_false hb_non)]
  have hbdd : BddBelow {val : ℝ | ∃ (p : Fin b.numClusters → ℝ)
      (hp : IsValidBeliefAction b p), val = beliefBellmanObjective W b p hp} := by
    refine ⟨beliefCost b, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact beliefBellmanObjective_ge_beliefCost hW_nonneg b p hp
  have hle : beliefBellmanOp W b ≤ 1 := by
    unfold beliefBellmanOp
    rw [ite_eq_right_of_eq_false (h := eq_false hb_non)]
    exact (csInf_le hbdd ⟨p₁, hp₁, rfl⟩).trans (le_of_eq hobj)
  have hge : 1 ≤ beliefBellmanOp W b := by
    unfold beliefBellmanOp
    rw [ite_eq_right_of_eq_false (h := eq_false hb_non)]
    rw [← hcost1]
    refine le_csInf ⟨_, p₁, hp₁, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact beliefBellmanObjective_ge_beliefCost hW_nonneg b p hp
  exact ⟨le_antisymm hle hge, hobj⟩

/-- **Theorem 1 (VIA optimality on $\mathcal{B}_1$, `thm:OptimalActionBeliefMDP`)**: for every
non-target belief state $b \in \mathcal{B}_1 \setminus \mathcal{T}_{\mathrm{bel}}$ and every
VIA iteration $i \ge 0$, transmitting with probability $1$ in all clusters achieves the optimal
interim value $V_{i+1}(b) = 1$. -/
theorem theorem_1_optimal_via (i : ℕ) {b : BeliefState}
    (hb_non : ¬ IsTargetBelief b) (hb1 : IsSingleTerminalBelief b) :
    beliefVIAIter (i + 1) b = 1 ∧
      beliefBellmanObjective (beliefVIAIter i) b (beliefAllTransmitAction b)
        (isValidBeliefAction_allTransmit b) = 1 :=
  beliefBellmanOp_eq_one_of_isSingleTerminalBelief
    (beliefVIAIter_nonneg i) (fun _ ht ↦ beliefVIAIter_of_isTargetBelief i ht) hb_non hb1

/-- **Theorem 1 (Bellman fixed-point optimality on $\mathcal{B}_1$, `thm:OptimalActionBeliefMDP`)**:
for any non-negative Bellman fixed point $V = T_{\mathrm{bel}} V$ and every
$b \in \mathcal{B}_1 \setminus \mathcal{T}_{\mathrm{bel}}$, $V(b) = 1$ and the all-transmit
action attains the Bellman minimum. -/
theorem theorem_1_bellman_fixed_point {V : BeliefState → ℝ}
    (hV_nonneg : ∀ b', 0 ≤ V b') (hV_fp : V = beliefBellmanOp V)
    {b : BeliefState} (hb_non : ¬ IsTargetBelief b) (hb1 : IsSingleTerminalBelief b) :
    V b = 1 ∧
      beliefBellmanObjective V b (beliefAllTransmitAction b)
        (isValidBeliefAction_allTransmit b) = 1 := by
  have hV_target : ∀ b', IsTargetBelief b' → V b' = 0 := by
    intro b' hb'
    rw [hV_fp]
    unfold beliefBellmanOp
    rw [ite_eq_left_of_eq_true (h := eq_true hb')]
  have h := beliefBellmanOp_eq_one_of_isSingleTerminalBelief hV_nonneg hV_target hb_non hb1
  rw [← hV_fp] at h
  exact h

/-- Cumulative probability of observing `ChannelFeedback.success` for `k` consecutive steps under
uniform transmission probability `p`. -/
noncomputable def successRunProb :
    (k : ℕ) → (b : BeliefState) → (p : ℝ) → p ∈ Set.Icc (0 : ℝ) 1 → ℝ
  | 0, _, _, _ => 1
  | k + 1, b, p, hp =>
    obsProb b (beliefUniformAction b p) .success *
      successRunProb k
        (beliefUpdate b (beliefUniformAction b p) (isValidBeliefAction_uniform hp b) .success)
        p hp

/-- Belief state reached after `k` consecutive `ChannelFeedback.success` observations under
uniform transmission probability `p`. -/
noncomputable def successRunBelief :
    (k : ℕ) → (b : BeliefState) → (p : ℝ) → p ∈ Set.Icc (0 : ℝ) 1 → BeliefState
  | 0, b, _, _ => b
  | k + 1, b, p, hp =>
    successRunBelief k
      (beliefUpdate b (beliefUniformAction b p) (isValidBeliefAction_uniform hp b) .success)
      p hp

private theorem clusterState_eq_singleCluster_of_numClusters_eq_one {s : ClusterState}
    (h1 : s.numClusters = 1) : s = ClusterState.singleCluster s.activeTerminals := by
  rw [singleCluster_eq_mk]
  obtain ⟨M, hM, counts⟩ := s
  dsimp only at h1
  subst M
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [activeTerminals_eq_sum, Fin.sum_univ_one]

private theorem success_step_singleCluster {b : BeliefState} (hbM : b.numClusters = 1)
    {M : ℕ} (hM2 : 2 ≤ M)
    (hb_bound : ∀ s : ClusterState, 0 < b.prob s → s.activeTerminals ≤ M)
    (hb_pos : 0 < b.prob (ClusterState.singleCluster M))
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let hp_icc : p ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hp
    let b' := beliefUpdate b (beliefUniformAction b p)
      (isValidBeliefAction_uniform hp_icc b) .success
    0 < obsProb b (beliefUniformAction b p) .success ∧
      b'.numClusters = 1 ∧
      (∀ s : ClusterState, 0 < b'.prob s → s.activeTerminals ≤ M - 1) ∧
      0 < b'.prob (ClusterState.singleCluster (M - 1)) := by
  intro hp_icc b'
  let u := beliefUniformAction b p
  have hu : IsValidBeliefAction b u := isValidBeliefAction_uniform hp_icc b
  have hj_formula : ∀ s : ClusterState, s.numClusters = 1 →
      jointStateObsProb b u s .success =
        ((s.activeTerminals + 1 : ℝ) * (1 - p) ^ s.activeTerminals * p) *
          b.prob (ClusterState.singleCluster (s.activeTerminals + 1)) := by
    intro s hs1
    have hs_eq : s = ClusterState.singleCluster s.activeTerminals :=
      clusterState_eq_singleCluster_of_numClusters_eq_one hs1
    generalize hm : s.activeTerminals = m at hs_eq ⊢
    subst s
    let s_prev := ClusterState.singleCluster (m + 1)
    have htr_prev : transitionProb s_prev (castBeliefAction b u s_prev)
        (ClusterState.singleCluster m) = ((m + 1 : ℝ) * (1 - p) ^ m * p) := by
      have hM_prev : s_prev.numClusters = b.numClusters := hbM.symm
      rw [castBeliefAction_of_eq u hM_prev]
      dsimp only [s_prev]
      have heq : (ClusterState.singleCluster m).numClusters =
          (ClusterState.singleCluster (m + 1)).numClusters := rfl
      rw [transitionProb_of_same _ heq]
      have hcond : ((ClusterState.singleCluster m).activeTerminals + 1 =
            (ClusterState.singleCluster (m + 1)).activeTerminals ∧
            ∑ i : Fin (ClusterState.singleCluster (m + 1)).numClusters,
              ((ClusterState.singleCluster (m + 1)).counts i -
                (ClusterState.singleCluster m).counts (i.cast heq.symm)) = 1) ∨
            ClusterState.singleCluster m = ClusterState.singleCluster (m + 1) :=
        Or.inl ⟨by simp, by change (m + 1) - m = 1; omega⟩
      rw [ite_eq_left_of_eq_true (h := eq_true hcond), transitionProd_eq]
      change (∏ _i : Fin 1, (Nat.choose (m + 1) m : ℝ) * (1 - p) ^ m * p ^ (m + 1 - m)) =
        ((m : ℝ) + 1) * (1 - p) ^ m * p
      rw [Fin.prod_univ_one]
      simp [Nat.choose_succ_self_right]
    by_cases hmem : s_prev ∈ b.prob.support
    · unfold jointStateObsProb
      rw [Finset.sum_eq_single s_prev]
      · have hobs1 : observationProb .success s_prev (ClusterState.singleCluster m) = 1 := by
          rw [observationProb_success]
          simp [s_prev]
        rw [hobs1, one_mul, htr_prev]
      · intro s' _ hne'
        suffices hobs0 : observationProb .success s' (ClusterState.singleCluster m) = 0 by
          simp [hobs0]
        rw [observationProb_success]
        split_ifs with hcond
        · exfalso
          apply hne'
          have hs'1 : s'.numClusters = 1 := hcond.2.symm
          rw [clusterState_eq_singleCluster_of_numClusters_eq_one hs'1, ← hcond.1]
          rfl
        · rfl
      · intro hnot; exact (hnot hmem).elim
    · have hb0 : b.prob s_prev = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hb0, mul_zero]
      unfold jointStateObsProb
      refine Finset.sum_eq_zero fun s' hs' ↦ ?_
      have hpos' : 0 < b.prob s' :=
        lt_of_le_of_ne (b.nonneg s') (Finsupp.mem_support_iff.mp hs').symm
      have hs'1 : s'.numClusters = 1 := (BeliefState.numClusters_eq_of_pos hpos').trans hbM
      by_cases hact' : (ClusterState.singleCluster m).activeTerminals + 1 = s'.activeTerminals
      · have heq' : s' = s_prev := by
          rw [clusterState_eq_singleCluster_of_numClusters_eq_one hs'1, ← hact']
          rfl
        subst heq'; simp [hb0]
      · rw [observationProb_success]
        simp only [ClusterState.singleCluster_activeTerminals] at hact'
        simp [hact']
  have hj_zero_of_ne : ∀ s : ClusterState, s.numClusters ≠ 1 →
      jointStateObsProb b u s .success = 0 := by
    intro s hne1
    unfold jointStateObsProb
    refine Finset.sum_eq_zero fun s' hs' ↦ ?_
    have hpos' : 0 < b.prob s' :=
      lt_of_le_of_ne (b.nonneg s') (Finsupp.mem_support_iff.mp hs').symm
    have hs'1 : s'.numClusters = 1 := (BeliefState.numClusters_eq_of_pos hpos').trans hbM
    have hne_M : s.numClusters ≠ s'.numClusters := by omega
    rw [observationProb_success]
    simp [hne_M]
  let s_tgt := ClusterState.singleCluster (M - 1)
  have hsub_add : M - 1 + 1 = M := Nat.sub_add_cancel (by omega)
  have hj_tgt_pos : 0 < jointStateObsProb b u s_tgt .success := by
    rw [hj_formula s_tgt rfl]
    have hact_tgt : s_tgt.activeTerminals = M - 1 :=
      ClusterState.singleCluster_activeTerminals (M - 1)
    rw [hact_tgt, hsub_add]
    rcases hp with ⟨hp0, hp1⟩
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hM_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) + 1 := by positivity
    exact mul_pos (mul_pos (mul_pos hM_pos (pow_pos h1p _)) hp0) hb_pos
  have hmem_next : s_tgt ∈ nextSupport b := by
    by_contra hnot
    rw [jointStateObsProb_eq_zero_of_not_mem_nextSupport u hnot .success] at hj_tgt_pos
    exact lt_irrefl 0 hj_tgt_pos
  have hobs_pos : 0 < obsProb b u .success := by
    unfold obsProb
    exact lt_of_lt_of_le hj_tgt_pos
      (Finset.single_le_sum (fun s _ ↦ jointStateObsProb_nonneg hu s .success) hmem_next)
  have hb'_tgt : 0 < b'.prob s_tgt := by
    change 0 < (beliefUpdate b u hu .success).prob s_tgt
    rw [beliefUpdate_prob_of_obsProb_pos hu hobs_pos]
    exact div_pos hj_tgt_pos hobs_pos
  have hb'M : b'.numClusters = 1 :=
    (BeliefState.numClusters_eq_of_pos hb'_tgt).symm
  have hb'_bound : ∀ s : ClusterState, 0 < b'.prob s → s.activeTerminals ≤ M - 1 := by
    intro s hs_pos
    change 0 < (beliefUpdate b u hu .success).prob s at hs_pos
    rw [beliefUpdate_prob_of_obsProb_pos hu hobs_pos] at hs_pos
    have hj_pos : 0 < jointStateObsProb b u s .success :=
      (div_pos_iff_of_pos_right hobs_pos).mp hs_pos
    have hs1 : s.numClusters = 1 := by
      by_contra hne1
      rw [hj_zero_of_ne s hne1] at hj_pos
      exact lt_irrefl 0 hj_pos
    rw [hj_formula s hs1] at hj_pos
    have hprob_succ : 0 < b.prob (ClusterState.singleCluster (s.activeTerminals + 1)) := by
      by_contra hle0
      have heq0 : b.prob (ClusterState.singleCluster (s.activeTerminals + 1)) = 0 :=
        le_antisymm (not_lt.mp hle0) (b.nonneg _)
      rw [heq0, mul_zero] at hj_pos
      exact lt_irrefl 0 hj_pos
    have hleM := hb_bound _ hprob_succ
    rw [ClusterState.singleCluster_activeTerminals] at hleM
    omega
  exact ⟨hobs_pos, hb'M, hb'_bound, hb'_tgt⟩

private theorem successRun_invariant :
    ∀ (k : ℕ) (b : BeliefState) (N : ℕ),
      k + 1 ≤ N →
      b.numClusters = 1 →
      (∀ s : ClusterState, 0 < b.prob s → s.activeTerminals ≤ N) →
      0 < b.prob (ClusterState.singleCluster N) →
      let p : ℝ := 1 / 2
      have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      0 < successRunProb k b p hp ∧
        (successRunBelief k b p hp).numClusters = 1 ∧
        (∀ s : ClusterState, 0 < (successRunBelief k b p hp).prob s → s.activeTerminals ≤ N - k) ∧
        0 < (successRunBelief k b p hp).prob (ClusterState.singleCluster (N - k)) := by
  intro k
  induction k with
  | zero =>
    intro b N _ hbM hb_bound hb_pos p hp
    exact ⟨zero_lt_one, hbM, hb_bound, hb_pos⟩
  | succ k ih =>
    intro b N hkN hbM hb_bound hb_pos p hp
    have hN2 : 2 ≤ N := by omega
    have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨hobs, hb'M, hb'_bound, hb'_pos⟩ :=
      success_step_singleCluster hbM hN2 hb_bound hb_pos hp_ioo
    have hkN' : k + 1 ≤ N - 1 := by omega
    obtain ⟨hprob_rec, hM_rec, hbound_rec, hpos_rec⟩ :=
      ih _ (N - 1) hkN' hb'M hb'_bound hb'_pos
    have hsub_eq : N - 1 - k = N - (k + 1) := by omega
    rw [hsub_eq] at hbound_rec hpos_rec
    refine ⟨mul_pos hobs hprob_rec, hM_rec, hbound_rec, hpos_rec⟩

/-- **Theorem 1 (Reachability of $\mathcal{B}_1 \setminus \mathcal{T}_{\mathrm{bel}}$,
`thm:OptimalActionBeliefMDP`)**: starting from any single-cluster initial belief $b_0$ supported
on $s_N \le N_{\max}$ with $b_0(G_1^{N_{\max}}) > 0$ ($N_{\max} \ge 1$), after $N_{\max} - 1$
steps of uniform transmission ($p = 1/2$ when $N_{\max} \ge 2$, and $0$ steps when $N_{\max} = 1$)
with `ChannelFeedback.success` observations, the resulting belief $b$ is reached with strictly
positive probability and satisfies $b \in \mathcal{B}_1 \setminus \mathcal{T}_{\mathrm{bel}}$. -/
theorem theorem_1_reachability {Nmax : ℕ} (hN : 1 ≤ Nmax) {b₀ : BeliefState}
    (hbM : b₀.numClusters = 1)
    (hb_bound : ∀ s : ClusterState, 0 < b₀.prob s → s.activeTerminals ≤ Nmax)
    (hb_pos : 0 < b₀.prob (ClusterState.singleCluster Nmax)) :
    let p : ℝ := 1 / 2
    have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let b := successRunBelief (Nmax - 1) b₀ p hp
    0 < successRunProb (Nmax - 1) b₀ p hp ∧
      ¬ IsTargetBelief b ∧
      IsSingleTerminalBelief b := by
  intro p hp b
  have hkN : (Nmax - 1) + 1 ≤ Nmax := by omega
  obtain ⟨hprob, _, hbound_end, hpos_end⟩ :=
    successRun_invariant (Nmax - 1) b₀ Nmax hkN hbM hb_bound hb_pos
  have hsub1 : Nmax - (Nmax - 1) = 1 := by omega
  rw [hsub1] at hbound_end hpos_end
  refine ⟨hprob, ?_, ?_⟩
  · intro htarget
    have hnon : (ClusterState.singleCluster 1).IsNonTarget := by
      rw [isNonTarget_iff_pos, ClusterState.singleCluster_activeTerminals]
      exact Nat.zero_lt_one
    exact ne_of_gt hpos_end (htarget _ hnon)
  · intro s hs_gt
    by_contra hnz
    have hpos_s : 0 < b.prob s := lt_of_le_of_ne (b.nonneg s) (Ne.symm hnz)
    have hle1 := hbound_end s hpos_s
    omega

/-! ### Section V Initial Poisson / Binomial Belief Distribution (Eqs. 54–55) -/

/-- Poisson packet-arrival probability $\Pr(\Lambda^T = k) = \frac{\mu^k e^{-\mu}}{k!}$ for a
single terminal with frame arrival mean $\mu = \lambda' T$ (Eq. 54). -/
noncomputable def poissonArrivalProb (mean : ℝ) (k : ℕ) : ℝ :=
  mean ^ k * Real.exp (-mean) / (Nat.factorial k : ℝ)

theorem poissonArrivalProb_nonneg {mean : ℝ} (hmean : 0 ≤ mean) (k : ℕ) :
    0 ≤ poissonArrivalProb mean k := by
  unfold poissonArrivalProb
  positivity

@[simp]
theorem poissonArrivalProb_zero (mean : ℝ) :
    poissonArrivalProb mean 0 = Real.exp (-mean) := by
  simp [poissonArrivalProb]

/-- Binomial active-terminal distribution $\Pr(\Gamma^T = k) = \binom{N_{\max}}{k}
(1 - e^{-\mu})^k e^{-\mu (N_{\max} - k)}$ at frame start with $\mu = \lambda' T$ (Eq. 55). -/
noncomputable def activeTerminalInitProb (Nmax : ℕ) (mean : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose Nmax k : ℝ) * (1 - Real.exp (-mean)) ^ k * Real.exp (-mean) ^ (Nmax - k)

theorem activeTerminalInitProb_eq_exp_sub (Nmax : ℕ) (mean : ℝ) (k : ℕ) :
    activeTerminalInitProb Nmax mean k =
      (Nat.choose Nmax k : ℝ) * (1 - Real.exp (-mean)) ^ k *
        Real.exp (-mean * ((Nmax - k : ℕ) : ℝ)) := by
  unfold activeTerminalInitProb
  rw [← Real.exp_nat_mul]
  congr 1; congr 1
  ring

theorem activeTerminalInitProb_nonneg (Nmax : ℕ) {mean : ℝ} (hmean : 0 ≤ mean) (k : ℕ) :
    0 ≤ activeTerminalInitProb Nmax mean k := by
  unfold activeTerminalInitProb
  have hexp_le : Real.exp (-mean) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1m : 0 ≤ 1 - Real.exp (-mean) := sub_nonneg.mpr hexp_le
  positivity

/-- Normalization of the Section V Binomial initial active-terminal distribution over
$k \in \{0, \dots, N_{\max}\}$ (Eq. 55). -/
theorem sum_activeTerminalInitProb_eq_one (Nmax : ℕ) (mean : ℝ) :
    ∑ k ∈ Finset.range (Nmax + 1), activeTerminalInitProb Nmax mean k = 1 := by
  unfold activeTerminalInitProb
  calc ∑ k ∈ Finset.range (Nmax + 1),
        (Nat.choose Nmax k : ℝ) * (1 - Real.exp (-mean)) ^ k * Real.exp (-mean) ^ (Nmax - k)
      = ∑ k ∈ Finset.range (Nmax + 1),
          (1 - Real.exp (-mean)) ^ k * Real.exp (-mean) ^ (Nmax - k) * (Nat.choose Nmax k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ((1 - Real.exp (-mean)) + Real.exp (-mean)) ^ Nmax := (add_pow _ _ Nmax).symm
    _ = 1 := by simp

/-- Initial single-cluster belief state $b_0$ induced by Poisson arrivals with per-terminal frame
mean $\mu = \lambda' T \ge 0$, assigning $b_0(G_1^k) = \Pr(\Gamma^T = k)$ for
$0 \le k \le N_{\max}$ (Eq. 55). -/
noncomputable def poissonInitialBelief (Nmax : ℕ) (mean : ℝ) (hmean : 0 ≤ mean) :
    BeliefState where
  prob := Finsupp.onFinset ((Finset.range (Nmax + 1)).image ClusterState.singleCluster)
    (fun s ↦ if s.numClusters = 1 then activeTerminalInitProb Nmax mean s.activeTerminals else 0)
    (fun s hnz ↦ by
      simp only [Finset.mem_image, Finset.mem_range]
      by_cases h1 : s.numClusters = 1
      · refine ⟨s.activeTerminals, ?_,
          (clusterState_eq_singleCluster_of_numClusters_eq_one h1).symm⟩
        by_contra hge
        push Not at hge
        have hch : Nat.choose Nmax s.activeTerminals = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, activeTerminalInitProb, hch] at hnz
      · simp [h1] at hnz)
  nonneg s := by
    rw [Finsupp.onFinset_apply]
    split_ifs
    · exact activeTerminalInitProb_nonneg Nmax hmean _
    · exact le_rfl
  sum_one := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ rfl)]
    have hinj : Set.InjOn ClusterState.singleCluster (Finset.range (Nmax + 1)) := by
      intro k₁ _ k₂ _ heq
      have hact := congrArg ClusterState.activeTerminals heq
      simpa using hact
    rw [Finset.sum_image hinj]
    simp only [Finsupp.onFinset_apply, ClusterState.singleCluster_numClusters, ↓reduceIte,
      ClusterState.singleCluster_activeTerminals]
    exact sum_activeTerminalInitProb_eq_one Nmax mean
  clusterConsistent s₁ s₂ hs1 hs2 := by
    rw [Finsupp.onFinset_apply] at hs1 hs2
    have h1 : s₁.numClusters = 1 := by
      by_contra hne
      rw [ite_eq_right_of_eq_false (h := eq_false hne)] at hs1
      exact lt_irrefl 0 hs1
    have h2 : s₂.numClusters = 1 := by
      by_contra hne
      rw [ite_eq_right_of_eq_false (h := eq_false hne)] at hs2
      exact lt_irrefl 0 hs2
    exact h1.trans h2.symm

@[simp]
theorem poissonInitialBelief_apply_singleCluster (Nmax : ℕ) {mean : ℝ} (hmean : 0 ≤ mean)
    (k : ℕ) :
    (poissonInitialBelief Nmax mean hmean).prob (ClusterState.singleCluster k) =
      activeTerminalInitProb Nmax mean k := by
  unfold poissonInitialBelief
  rw [Finsupp.onFinset_apply]
  simp

theorem poissonInitialBelief_numClusters (Nmax : ℕ) {mean : ℝ} (hmean : 0 ≤ mean) :
    (poissonInitialBelief Nmax mean hmean).numClusters = 1 := by
  change (poissonInitialBelief Nmax mean hmean).support_nonempty.choose.numClusters = 1
  generalize hs : (poissonInitialBelief Nmax mean hmean).support_nonempty.choose = s
  have hmem : s ∈ (poissonInitialBelief Nmax mean hmean).prob.support :=
    hs ▸ (poissonInitialBelief Nmax mean hmean).support_nonempty.choose_spec
  have hpos : 0 < (poissonInitialBelief Nmax mean hmean).prob s :=
    lt_of_le_of_ne ((poissonInitialBelief Nmax mean hmean).nonneg s)
      (Finsupp.mem_support_iff.mp hmem).symm
  by_contra hne
  have h0 : (poissonInitialBelief Nmax mean hmean).prob s = 0 := by
    unfold poissonInitialBelief
    rw [Finsupp.onFinset_apply, ite_eq_right_of_eq_false (h := eq_false hne)]
  linarith

theorem poissonInitialBelief_activeTerminals_le (Nmax : ℕ) {mean : ℝ} (hmean : 0 ≤ mean)
    {s : ClusterState} (hs : 0 < (poissonInitialBelief Nmax mean hmean).prob s) :
    s.activeTerminals ≤ Nmax := by
  unfold poissonInitialBelief at hs
  rw [Finsupp.onFinset_apply] at hs
  by_cases h1 : s.numClusters = 1
  · simp only [h1, ↓reduceIte] at hs
    by_contra hgt
    push Not at hgt
    have hch : Nat.choose Nmax s.activeTerminals = 0 := Nat.choose_eq_zero_of_lt hgt
    simp [activeTerminalInitProb, hch] at hs
  · simp [h1] at hs

theorem poissonInitialBelief_pos_singleCluster (Nmax : ℕ) {mean : ℝ} (hmean : 0 < mean) :
    0 < (poissonInitialBelief Nmax mean (le_of_lt hmean)).prob
      (ClusterState.singleCluster Nmax) := by
  rw [poissonInitialBelief_apply_singleCluster]
  unfold activeTerminalInitProb
  have hexp_lt : Real.exp (-mean) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1m : 0 < 1 - Real.exp (-mean) := sub_pos.mpr hexp_lt
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  exact pow_pos h1m Nmax

/-! ### RTDP-Bel Quantization & Action Discretization (Section III-B, Eqs. 23–24) -/

/-- Belief probability quantization $q(b(s)) = \frac{\lfloor b(s)\cdot q\rceil}{q}$ for a
quantization level $q \in \mathbb{Z}^+$ (Eq. 23). -/
noncomputable def quantizeProb (q : ℕ) (p : ℝ) : ℝ :=
  (round (p * (q : ℝ)) : ℝ) / (q : ℝ)

theorem quantizeProb_nonneg {q : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ quantizeProb q p := by
  unfold quantizeProb
  have hfloor : (0 : ℤ) ≤ round (p * (q : ℝ)) := by
    rw [round_eq, Int.floor_nonneg]
    positivity
  have hround : (0 : ℝ) ≤ (round (p * (q : ℝ)) : ℝ) := by
    exact_mod_cast hfloor
  exact div_nonneg hround (Nat.cast_nonneg q)

theorem quantizeProb_le_one {q : ℕ} (hq : 0 < q) {p : ℝ} (hp1 : p ≤ 1) :
    quantizeProb q p ≤ 1 := by
  unfold quantizeProb
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [div_le_one hq_pos]
  have hfloor : round (p * (q : ℝ)) ≤ (q : ℤ) := by
    rw [round_eq, Int.floor_le_iff]
    push_cast
    nlinarith
  exact_mod_cast hfloor

/-- Discrete action grid predicate $\mathbf{p}^b_i \in \{k/d \mid k \in \{0, \dots, d\}\}$ for
discretization level $d \in \mathbb{Z}^+$ (Eq. 24). -/
def IsDiscreteGridAction (d : ℕ) (s : ClusterState) (p : Fin s.numClusters → ℝ) : Prop :=
  ∀ i : Fin s.numClusters, ∃ k ≤ d, p i = (k : ℝ) / (d : ℝ)

theorem isValidAction_of_isDiscreteGridAction {d : ℕ} (hd : 0 < d) {s : ClusterState}
    {p : Fin s.numClusters → ℝ} (hp : IsDiscreteGridAction d s p) :
    IsValidAction s p := by
  intro i
  obtain ⟨k, hkd, hpi⟩ := hp i
  rw [hpi]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hd_pos), ?_⟩
  rw [div_le_one hd_pos]
  exact Nat.cast_le.mpr hkd

end Papers.arxiv_2504_02376
