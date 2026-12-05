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

public import Papers.arxiv_2504_02376.BeliefMDP
public import Papers.arxiv_2504_02376.ClusterSymmetry
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Tactic.FinCases

/-!
# Reduced Goal-MDP $\mathcal{M}^-$, Special States $\mathcal{G}$, and Modified VIA

This module formalizes Section IV-B (`thm:OptimalPolicyReducedMDP`, Eqs. 43–46) and Section IV-C
(`lem:SpecialState`, `Alg:ModifiedVIA`, Eqs. 47–53) of Chen and Chen (`arXiv:2504.02376v1`):

* Canonical reduction operator $\mathscr{F}$ (`canonicalReduce`), reduced state predicate
  `IsReducedState`, reduced transition kernel $P^-(s' \mid s, \mathbf{p}^s)$
  (`reducedTransitionProb`, Eq. 43), and reduced VIA (`reducedVIAIter`, Eq. 45).
* **Theorem 2 (`thm:OptimalPolicyReducedMDP`)**: value function transfer
  $V(s) = V^-(\mathscr{F}(s))$ (`theorem_2_value_transfer`, Eq. 44) and optimal policy transfer
  (`theorem_2_policy_transfer`, Eq. 46).
* Singleton-cluster set $N_c(s)$ (`singletonClusters`), special state set
  $\mathcal{G} = \{s \in \mathcal{S}^- \mid |N_c(s)| \ge s_N\}$ (`IsSpecialState`), lower bound
  $V^-(s) \ge s_N$ (`reducedValueFunction_ge_activeTerminals`, Eq. 48), and **Theorem 3
  (`lem:SpecialState`)** proving $V^-(s) = s_N$ and optimality of deterministic single-cluster
  transmission (`theorem_3_specialState_value`, `theorem_3_specialState_optimal`, Eqs. 46–47).
* Modified VIA (`modifiedVIAIter`, `Alg:ModifiedVIA`, Eq. 53) fixing $V^-_i(s) = s_N$ on
  $s \in \mathcal{G}$ and converging to $V^-(s)$ (`tendsto_modifiedVIAIter`).
-/

@[expose] public section

namespace Papers.arxiv_2504_02376

open Finset BigOperators Filter Topology

/-! ### Canonical Reduction Operator $\mathscr{F}$ and Reduced States $\mathcal{S}^-$ -/

/-- Sort the clusters of state $u$ in ascending order of active terminal counts. -/
def sortClusters (u : ClusterState) : ClusterState :=
  permuteClusters u (Tuple.sort u.counts).symm

@[simp]
theorem sortClusters_numClusters (u : ClusterState) :
    (sortClusters u).numClusters = u.numClusters := rfl

@[simp]
theorem sortClusters_counts (u : ClusterState) (i : Fin (sortClusters u).numClusters) :
    (sortClusters u).counts i = u.counts (Tuple.sort u.counts i) := rfl

theorem sortClusters_monotone (u : ClusterState) :
    Monotone (sortClusters u).counts := by
  intro i j hij
  rw [sortClusters_counts, sortClusters_counts]
  exact Tuple.monotone_sort u.counts hij

theorem sortClusters_of_monotone {u : ClusterState} (hu : Monotone u.counts) :
    sortClusters u = u := by
  refine clusterState_eq_of_cast rfl fun i ↦ ?_
  rw [sortClusters_counts]
  have hsort_eq : u.counts ∘ ⇑(Tuple.sort u.counts) = u.counts ∘ ⇑(Equiv.refl _) :=
    Tuple.unique_monotone (Tuple.monotone_sort u.counts)
      (show Monotone (u.counts ∘ Equiv.refl _) from hu)
  exact congrFun hsort_eq i

theorem sortClusters_activeTerminals (u : ClusterState) :
    (sortClusters u).activeTerminals = u.activeTerminals :=
  permuteClusters_activeTerminals u _

@[simp]
theorem sortClusters_isTarget_iff (u : ClusterState) :
    (sortClusters u).IsTarget ↔ u.IsTarget :=
  permuteClusters_isTarget_iff u _

theorem genieVIAIter_sortClusters (i : ℕ) (u : ClusterState) :
    genieVIAIter i (sortClusters u) = genieVIAIter i u :=
  lemma_2_permuteClusters_via i u _

/-- Canonical reduction operator $\mathscr{F}(s)$: remove empty clusters and sort the remaining
clusters in ascending order of active terminal counts. -/
def canonicalReduce (s : ClusterState) : ClusterState :=
  sortClusters (removeZeros s)

theorem canonicalReduce_activeTerminals (s : ClusterState) :
    (canonicalReduce s).activeTerminals = s.activeTerminals := by
  unfold canonicalReduce
  rw [sortClusters_activeTerminals, removeZeros_activeTerminals]

@[simp]
theorem canonicalReduce_isTarget_iff (s : ClusterState) :
    (canonicalReduce s).IsTarget ↔ s.IsTarget := by
  simp only [ClusterState.isTarget_def, canonicalReduce_activeTerminals]

theorem canonicalReduce_monotone (s : ClusterState) :
    Monotone (canonicalReduce s).counts :=
  sortClusters_monotone (removeZeros s)

theorem canonicalReduce_counts_pos {s : ClusterState} (hs : s.IsNonTarget)
    (i : Fin (canonicalReduce s).numClusters) :
    0 < (canonicalReduce s).counts i := by
  change 0 < (sortClusters (removeZeros s)).counts (i.cast rfl)
  rw [sortClusters_counts]
  exact removeZeros_counts_pos hs _

theorem canonicalReduce_of_isTarget {s : ClusterState} (hs : s.IsTarget) :
    canonicalReduce s = ClusterState.singleCluster 0 := by
  unfold canonicalReduce
  rw [removeZeros_of_isTarget hs]
  exact sortClusters_of_monotone (fun _ _ _ ↦ le_rfl)

theorem genieVIAIter_canonicalReduce (i : ℕ) (s : ClusterState) :
    genieVIAIter i (canonicalReduce s) = genieVIAIter i s := by
  unfold canonicalReduce
  rw [genieVIAIter_sortClusters, lemma_1_removeZeros_via]

theorem genieValueFunction_canonicalReduce (s : ClusterState) :
    genieValueFunction (canonicalReduce s) = genieValueFunction s := by
  simp_rw [genieValueFunction_def, genieVIAIter_canonicalReduce]

theorem removeZeros_of_counts_pos {u : ClusterState} (hu : ∀ i, 0 < u.counts i) :
    removeZeros u = u := by
  have : Nonempty (Fin u.numClusters) := Fin.pos_iff_nonempty.mp u.numClusters_pos
  have hnon : u.IsNonTarget := by
    rw [ClusterState.isNonTarget_def, ClusterState.activeTerminals_def]
    exact Finset.sum_pos (fun i _ ↦ hu i) Finset.univ_nonempty
  have hfilt : nonZeroClusters u = Finset.univ := by
    ext i
    simp [nonZeroClusters_def, hu i]
  have hcard : (nonZeroClusters u).card = u.numClusters := by
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hr_eq := removeZeros_eq_orderIso hnon
  dsimp only at hr_eq
  rw [hr_eq]
  refine clusterState_eq_of_cast hcard fun j ↦ ?_
  dsimp only
  congr 1
  let e := (nonZeroClusters u).orderIsoOfFin rfl
  have he_mono : StrictMono (fun k : Fin (nonZeroClusters u).card ↦ (e k).1) :=
    fun a b hab ↦ e.strictMono hab
  have hid_mono : StrictMono (fun k : Fin (nonZeroClusters u).card ↦ k.cast hcard) :=
    fun a b hab ↦ hab
  have hrange : Set.range (fun k : Fin (nonZeroClusters u).card ↦ (e k).1) =
      Set.range (fun k : Fin (nonZeroClusters u).card ↦ k.cast hcard) := by
    ext i
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨((e k).1.cast hcard.symm), by ext; rfl⟩
    · rintro ⟨k, rfl⟩
      have hmem : k.cast hcard ∈ nonZeroClusters u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu _⟩
      exact ⟨e.symm ⟨k.cast hcard, hmem⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have heq_fn := he_mono.range_inj_of_wellFoundedLT hid_mono |>.mp hrange
  exact congrFun heq_fn j

/-- Idempotence of canonical reduction: $\mathscr{F}(\mathscr{F}(s)) = \mathscr{F}(s)$. -/
theorem canonicalReduce_idem (s : ClusterState) :
    canonicalReduce (canonicalReduce s) = canonicalReduce s := by
  by_cases hs : s.IsTarget
  · rw [canonicalReduce_of_isTarget hs]
    exact canonicalReduce_of_isTarget
      (by simp [ClusterState.isTarget_def, ClusterState.singleCluster_def,
        ClusterState.activeTerminals_def])
  · have hnon : s.IsNonTarget := (ClusterState.not_isTarget_iff s).mp hs
    change sortClusters (removeZeros (canonicalReduce s)) = canonicalReduce s
    rw [removeZeros_of_counts_pos (canonicalReduce_counts_pos hnon)]
    exact sortClusters_of_monotone (canonicalReduce_monotone s)

/-- Predicate characterizing the reduced state space $\mathcal{S}^- \cup \mathcal{T}^-$. -/
def IsReducedState (s : ClusterState) : Prop :=
  canonicalReduce s = s

theorem isReducedState_canonicalReduce (s : ClusterState) :
    IsReducedState (canonicalReduce s) :=
  canonicalReduce_idem s

theorem isReducedState_singleCluster_zero :
    IsReducedState (ClusterState.singleCluster 0) :=
  canonicalReduce_of_isTarget (by simp [ClusterState.isTarget_def, ClusterState.singleCluster_def,
    ClusterState.activeTerminals_def])

theorem IsReducedState.counts_pos {s : ClusterState} (hr : IsReducedState s)
    (hs : s.IsNonTarget) (i : Fin s.numClusters) :
    0 < s.counts i := by
  have hpos : ∀ t : ClusterState, t = canonicalReduce s →
      ∀ j : Fin t.numClusters, 0 < t.counts j := by
    rintro t rfl j
    exact canonicalReduce_counts_pos hs j
  exact hpos s hr.symm i

theorem IsReducedState.monotone {s : ClusterState} (hr : IsReducedState s) :
    Monotone s.counts := by
  rw [← hr]
  exact canonicalReduce_monotone s

/-! ### Reduced Goal-MDP $\mathcal{M}^-$ (Eq. 43) & Theorem 2 (`thm:OptimalPolicyReducedMDP`) -/

/-- Reduced transition kernel $P^-(s' \mid s, \mathbf{p}^s) = \sum_{u \in \mathcal{F}(s')}
P(u \mid s, \mathbf{p}^s)$ (Eq. 43). -/
noncomputable def reducedTransitionProb (s : ClusterState) (p : Fin s.numClusters → ℝ)
    (s' : ClusterState) : ℝ :=
  ∑ u ∈ (reachableStates s).filter (fun u ↦ canonicalReduce u = s'), transitionProb s p u

/-- Image of `reachableStates s` under $\mathscr{F}$, forming the finite support of
$P^-(\cdot \mid s, \mathbf{p}^s)$. -/
def reducedReachableStates (s : ClusterState) : Finset ClusterState :=
  (reachableStates s).image canonicalReduce

theorem reducedTransitionProb_nonneg (s : ClusterState) (p : Fin s.numClusters → ℝ)
    (hp : IsValidAction s p) (s' : ClusterState) :
    0 ≤ reducedTransitionProb s p s' :=
  Finset.sum_nonneg fun u _ ↦ transitionProb_nonneg hp u

theorem sum_reducedTransitionProb_mul (s : ClusterState) (p : Fin s.numClusters → ℝ)
    (f : ClusterState → ℝ) :
    ∑ s' ∈ reducedReachableStates s, reducedTransitionProb s p s' * f s' =
      ∑ u ∈ reachableStates s, transitionProb s p u * f (canonicalReduce u) := by
  unfold reducedTransitionProb reducedReachableStates
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := canonicalReduce)
    (fun u hu ↦ Finset.mem_image_of_mem _ hu)
    (fun u ↦ transitionProb s p u * f (canonicalReduce u))]
  refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
  rw [(Finset.mem_filter.mp hu).2]

theorem sum_reducedTransitionProb_eq_one (s : ClusterState) (p : Fin s.numClusters → ℝ) :
    ∑ s' ∈ reducedReachableStates s, reducedTransitionProb s p s' = 1 := by
  have h := sum_reducedTransitionProb_mul s p (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h]
  exact sum_transitionProb_eq_one s p

/-- Reduced Bellman backup set for state $s$ and value function $V^-$. -/
def reducedBackupSet (V : ClusterState → ℝ) (s : ClusterState) : Set ℝ :=
  {x : ℝ | ∃ p : Fin s.numClusters → ℝ, IsValidAction s p ∧
    x = stateCost s + ∑ s' ∈ reducedReachableStates s, reducedTransitionProb s p s' * V s'}

/-- Reduced Bellman optimality operator $T^- V^-$ (Eq. 45). -/
noncomputable def reducedBellmanOp (V : ClusterState → ℝ) (s : ClusterState) : ℝ :=
  if s.IsTarget then 0 else sInf (reducedBackupSet V s)

/-- $i$-th value iteration iterate $V^-_i$ of the reduced Goal-MDP $\mathcal{M}^-$ (Eq. 45). -/
noncomputable def reducedVIAIter : ℕ → ClusterState → ℝ
  | 0, _ => 0
  | i + 1, s => reducedBellmanOp (reducedVIAIter i) s

/-- Converged value function $V^-(s) = \sup_{i \ge 0} V^-_i(s)$ of $\mathcal{M}^-$. -/
noncomputable def reducedValueFunction (s : ClusterState) : ℝ :=
  ⨆ i : ℕ, reducedVIAIter i s

theorem reducedBellmanOp_of_isTarget (V : ClusterState → ℝ) {s : ClusterState} (hs : s.IsTarget) :
    reducedBellmanOp V s = 0 := by
  unfold reducedBellmanOp
  exact ite_eq_left hs

theorem reducedBellmanOp_of_isNonTarget (V : ClusterState → ℝ) {s : ClusterState}
    (hs : s.IsNonTarget) :
    reducedBellmanOp V s = sInf (reducedBackupSet V s) := by
  unfold reducedBellmanOp
  exact ite_eq_right ((ClusterState.not_isTarget_iff s).mpr hs)

/-- Exact equivalence of VIA iterates between $\mathcal{M}^-$ and $\mathcal{M}$:
$V^-_i(s) = V_i(s)$ for all $i \ge 0$ and all states $s$. -/
theorem reducedVIAIter_eq_genieVIAIter (i : ℕ) (s : ClusterState) :
    reducedVIAIter i s = genieVIAIter i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    by_cases hs : s.IsTarget
    · rw [reducedVIAIter, reducedBellmanOp_of_isTarget _ hs, genieVIAIter_of_isTarget (i + 1) hs]
    · have hnon : s.IsNonTarget := (ClusterState.not_isTarget_iff s).mp hs
      rw [reducedVIAIter, reducedBellmanOp_of_isNonTarget _ hnon,
        genieVIAIter_succ, genieBellmanOp_of_isNonTarget _ hnon]
      congr 1
      ext x
      simp only [reducedBackupSet, genieBackupSet_def, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨p, hp, ?_⟩
        rw [sum_reducedTransitionProb_mul]
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ih, genieVIAIter_canonicalReduce]
      · rintro ⟨p, hp, rfl⟩
        refine ⟨p, hp, ?_⟩
        rw [sum_reducedTransitionProb_mul]
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ih, genieVIAIter_canonicalReduce]

theorem reducedValueFunction_eq_genieValueFunction (s : ClusterState) :
    reducedValueFunction s = genieValueFunction s := by
  unfold reducedValueFunction
  rw [genieValueFunction_def]
  simp_rw [reducedVIAIter_eq_genieVIAIter]

/-- **Theorem 2 (`thm:OptimalPolicyReducedMDP`, Eq. 44)**: For every state $s \in \mathcal{S} \cup
\mathcal{T}$, the value function $V(s)$ of $\mathcal{M}$ equals $V^-(\mathscr{F}(s))$. -/
theorem theorem_2_value_transfer (s : ClusterState) :
    genieValueFunction s = reducedValueFunction (canonicalReduce s) := by
  rw [reducedValueFunction_eq_genieValueFunction, genieValueFunction_canonicalReduce]

/-- Optimality predicate for an action $\mathbf{p}$ at state $s$ in $\mathcal{M}$ (Eq. 33). -/
def IsGenieOptimalAction (s : ClusterState) (p : Fin s.numClusters → ℝ) : Prop :=
  IsValidAction s p ∧
    stateCost s + ∑ s' ∈ reachableStates s,
      transitionProb s p s' * genieValueFunction s' = genieValueFunction s

/-- Optimality predicate for an action $\mathbf{q}$ at state $s$ in $\mathcal{M}^-$ (Eq. 46). -/
def IsReducedOptimalAction (s : ClusterState) (q : Fin s.numClusters → ℝ) : Prop :=
  IsValidAction s q ∧
    stateCost s + ∑ s' ∈ reducedReachableStates s,
      reducedTransitionProb s q s' * reducedValueFunction s' = reducedValueFunction s

/-- Lift an action $\mathbf{q}$ on $\mathscr{F}(s)$ back to an action on $s$ by inverting the
ascending sort on $\mathscr{R}(s)$ and assigning probability $0$ to empty clusters of $s$. -/
def liftReducedAction (s : ClusterState) (hs : s.IsNonTarget)
    (q : Fin (canonicalReduce s).numClusters → ℝ) : Fin s.numClusters → ℝ :=
  extendActionWithZeros s hs (permuteAction (removeZeros s) (Tuple.sort (removeZeros s).counts) q)

theorem isValidAction_liftReducedAction {s : ClusterState} (hs : s.IsNonTarget)
    {q : Fin (canonicalReduce s).numClusters → ℝ} (hq : IsValidAction (canonicalReduce s) q) :
    IsValidAction s (liftReducedAction s hs q) :=
  isValidAction_extendActionWithZeros hs (isValidAction_permuteAction _ hq)

private theorem genieObjective_permuteClusters (r : ClusterState)
    (σ : Equiv.Perm (Fin r.numClusters)) (q : Fin (permuteClusters r σ.symm).numClusters → ℝ) :
    stateCost r + ∑ u ∈ reachableStates r,
      transitionProb r (permuteAction r σ q) u * genieValueFunction u =
    stateCost (permuteClusters r σ.symm) +
      ∑ u' ∈ reachableStates (permuteClusters r σ.symm),
        transitionProb (permuteClusters r σ.symm) q u' * genieValueFunction u' := by
  by_cases hr : r.IsTarget
  · have hp : (permuteClusters r σ.symm).IsTarget := (permuteClusters_isTarget_iff r σ.symm).mpr hr
    rw [stateCost_of_isTarget hr, stateCost_of_isTarget hp]
    have hsum1 : ∑ u ∈ reachableStates r,
        transitionProb r (permuteAction r σ q) u * genieValueFunction u = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases h0 : transitionProb r (permuteAction r σ q) u = 0
      · simp [h0]
      · have hact := transitionProb_ne_zero_activeTerminals h0
        have hu_t : u.IsTarget := by rw [ClusterState.isTarget_def] at hr ⊢; omega
        rw [genieValueFunction_of_isTarget hu_t, mul_zero]
    have hsum2 : ∑ u' ∈ reachableStates (permuteClusters r σ.symm),
        transitionProb (permuteClusters r σ.symm) q u' * genieValueFunction u' = 0 := by
      refine Finset.sum_eq_zero fun u' _ ↦ ?_
      by_cases h0 : transitionProb (permuteClusters r σ.symm) q u' = 0
      · simp [h0]
      · have hact := transitionProb_ne_zero_activeTerminals h0
        have hu_t : u'.IsTarget := by rw [ClusterState.isTarget_def] at hp ⊢; omega
        rw [genieValueFunction_of_isTarget hu_t, mul_zero]
    rw [hsum1, hsum2]
  · have hr_non : r.IsNonTarget := (ClusterState.not_isTarget_iff r).mp hr
    have hp_non : (permuteClusters r σ.symm).IsNonTarget :=
      (ClusterState.not_isTarget_iff _).mp (mt (permuteClusters_isTarget_iff r σ.symm).mp hr)
    rw [stateCost_of_isNonTarget hr_non, stateCost_of_isNonTarget hp_non]
    congr 1
    have hact_inv : permuteAction r σ.symm (permuteAction r σ q) = q := by
      funext i
      exact congrArg q (Equiv.symm_apply_apply σ i)
    let S₁ := (reachableStates r).filter
      (fun u ↦ transitionProb r (permuteAction r σ q) u ≠ 0)
    let S₂ := (reachableStates (permuteClusters r σ.symm)).filter
      (fun u' ↦ transitionProb (permuteClusters r σ.symm) q u' ≠ 0)
    have hsum1 : ∑ u ∈ reachableStates r,
        transitionProb r (permuteAction r σ q) u * genieValueFunction u =
        ∑ u ∈ S₁, transitionProb r (permuteAction r σ q) u * genieValueFunction u := by
      symm
      exact Finset.sum_filter_of_ne fun u _ hne ↦ by intro h0; exact hne (by simp [h0])
    have hsum2 : ∑ u' ∈ reachableStates (permuteClusters r σ.symm),
        transitionProb (permuteClusters r σ.symm) q u' * genieValueFunction u' =
        ∑ u' ∈ S₂, transitionProb (permuteClusters r σ.symm) q u' * genieValueFunction u' := by
      symm
      exact Finset.sum_filter_of_ne fun u' _ hne ↦ by intro h0; exact hne (by simp [h0])
    rw [hsum1, hsum2]
    refine Finset.sum_nbij'
      (fun u ↦ permuteClusters u (extendPermState r σ.symm u))
      (fun u' ↦ permuteClusters u' (extendPermState r σ.symm u').symm)
      ?_ ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_r, hu_p⟩
      have hprob_eq : transitionProb (permuteClusters r σ.symm) q
          (permuteClusters u (extendPermState r σ.symm u)) =
          transitionProb r (permuteAction r σ q) u := by
        have h := transitionProb_permuteClusters r σ.symm (permuteAction r σ q) u
        rwa [hact_inv] at h
      refine Finset.mem_filter.mpr ⟨mem_reachableStates_permuteClusters σ.symm hu_r, ?_⟩
      rwa [hprob_eq]
    · intro u' hu'
      rcases Finset.mem_filter.mp hu' with ⟨_, hu'_p⟩
      have hinv_back :
          permuteClusters (permuteClusters u' (extendPermState r σ.symm u').symm)
            (extendPermState r σ.symm
              (permuteClusters u' (extendPermState r σ.symm u').symm)) = u' := by
        have heq_ext :
            extendPermState r σ.symm
              (permuteClusters u' (extendPermState r σ.symm u').symm) =
            extendPermState r σ.symm u' := by
          rw [extendPermState_def]; dsimp only [permuteClusters_numClusters]; rfl
        rw [heq_ext]
        exact permuteClusters_apply_symm u' (extendPermState r σ.symm u')
      have hprob_back : transitionProb r (permuteAction r σ q)
          (permuteClusters u' (extendPermState r σ.symm u').symm) =
          transitionProb (permuteClusters r σ.symm) q u' := by
        have h := transitionProb_permuteClusters r σ.symm (permuteAction r σ q)
          (permuteClusters u' (extendPermState r σ.symm u').symm)
        rw [hact_inv, hinv_back] at h
        exact h.symm
      refine Finset.mem_filter.mpr
        ⟨@mem_reachableStates_of_transitionProb_ne_zero r (permuteAction r σ q)
          (permuteClusters u' (extendPermState r σ.symm u').symm)
          (by rwa [hprob_back]), ?_⟩
      rwa [hprob_back]
    · intro u _
      have heq_ext : extendPermState r σ.symm (permuteClusters u (extendPermState r σ.symm u)) =
          extendPermState r σ.symm u := by
        rw [extendPermState_def]; dsimp only [permuteClusters_numClusters]; rfl
      rw [heq_ext]
      exact permuteClusters_symm_apply u (extendPermState r σ.symm u)
    · intro u' _
      have heq_ext :
          extendPermState r σ.symm
            (permuteClusters u' (extendPermState r σ.symm u').symm) =
          extendPermState r σ.symm u' := by
        rw [extendPermState_def]; dsimp only [permuteClusters_numClusters]; rfl
      rw [heq_ext]
      exact permuteClusters_apply_symm u' (extendPermState r σ.symm u')
    · intro u _
      have hprob_eq : transitionProb (permuteClusters r σ.symm) q
          (permuteClusters u (extendPermState r σ.symm u)) =
          transitionProb r (permuteAction r σ q) u := by
        have h := transitionProb_permuteClusters r σ.symm (permuteAction r σ q) u
        rwa [hact_inv] at h
      rw [hprob_eq]
      congr 1
      simp_rw [genieValueFunction_def, lemma_2_permuteClusters_via]

private theorem genieObjective_extendActionWithZeros {s : ClusterState} (hs : s.IsNonTarget)
    (p_r : Fin (removeZeros s).numClusters → ℝ) :
    stateCost s +
      ∑ s' ∈ reachableStates s,
        transitionProb s (extendActionWithZeros s hs p_r) s' * genieValueFunction s' =
    stateCost (removeZeros s) +
      ∑ u ∈ reachableStates (removeZeros s),
        transitionProb (removeZeros s) p_r u * genieValueFunction u := by
  have hr_non : (removeZeros s).IsNonTarget :=
    (ClusterState.not_isTarget_iff _).mp (mt (removeZeros_isTarget_iff s).mp
      ((ClusterState.not_isTarget_iff s).mpr hs))
  rw [stateCost_of_isNonTarget hs, stateCost_of_isNonTarget hr_non]
  congr 1
  let S₁ := (reachableStates (removeZeros s)).filter
    (fun u ↦ transitionProb (removeZeros s) p_r u ≠ 0)
  let S₂ := (reachableStates s).filter
    (fun s' ↦ transitionProb s (extendActionWithZeros s hs p_r) s' ≠ 0)
  have hsum1 : ∑ u ∈ reachableStates (removeZeros s),
      transitionProb (removeZeros s) p_r u * genieValueFunction u =
      ∑ u ∈ S₁, transitionProb (removeZeros s) p_r u * genieValueFunction u := by
    symm
    exact Finset.sum_filter_of_ne fun u _ hne ↦ by intro h0; exact hne (by simp [h0])
  have hsum2 : ∑ s' ∈ reachableStates s,
      transitionProb s (extendActionWithZeros s hs p_r) s' * genieValueFunction s' =
      ∑ s' ∈ S₂,
        transitionProb s (extendActionWithZeros s hs p_r) s' * genieValueFunction s' := by
    symm
    exact Finset.sum_filter_of_ne fun s' _ hne ↦ by intro h0; exact hne (by simp [h0])
  rw [hsum1, hsum2]
  symm
  refine Finset.sum_nbij'
    (fun u ↦ padZerosOutsideSupport s hs u)
    (fun s' ↦ projectToSupport s hs s')
    ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_r, hu_p⟩
    obtain ⟨hprob_eq, hpad_r, _⟩ := lemma_1_transitionProb_pad hs p_r hu_r
    refine Finset.mem_filter.mpr ⟨hpad_r, ?_⟩
    rwa [hprob_eq]
  · intro s' hs'
    rcases Finset.mem_filter.mp hs' with ⟨_, hs'_p⟩
    have hs'_r := padZerosOutsideSupport_projectToSupport hs hs'_p
    obtain ⟨_, hproj_r⟩ := lemma_1_transitionProb_project hs hs'_p
    obtain ⟨hprob_eq, _, _⟩ := lemma_1_transitionProb_pad hs p_r hproj_r
    refine Finset.mem_filter.mpr ⟨hproj_r, ?_⟩
    rw [← hprob_eq, hs'_r]
    exact hs'_p
  · intro u hu
    exact projectToSupport_padZerosOutsideSupport hs (Finset.mem_filter.mp hu).1
  · intro s' hs'
    exact padZerosOutsideSupport_projectToSupport hs (Finset.mem_filter.mp hs').2
  · intro u hu
    have hu_r := (Finset.mem_filter.mp hu).1
    obtain ⟨hprob_eq, _, hrem_eq⟩ := lemma_1_transitionProb_pad hs p_r hu_r
    rw [hprob_eq]
    congr 1
    calc genieValueFunction u
        = genieValueFunction (removeZeros u) := (lemma_1_removeZeros_value u).symm
      _ = genieValueFunction (removeZeros (padZerosOutsideSupport s hs u)) := by rw [hrem_eq]
      _ = genieValueFunction (padZerosOutsideSupport s hs u) := lemma_1_removeZeros_value _

/-- **Theorem 2 (`thm:OptimalPolicyReducedMDP`, Eq. 46)**: Lifting an optimal action
$\mathbf{q}^* = \pi^{-,*}(\mathscr{F}(s))$ of $\mathcal{M}^-$ produces an optimal action
$\pi^*(s)$ of $\mathcal{M}$ attaining $V(s)$. -/
theorem theorem_2_policy_transfer {s : ClusterState} (hs : s.IsNonTarget)
    {q : Fin (canonicalReduce s).numClusters → ℝ}
    (hq : IsReducedOptimalAction (canonicalReduce s) q) :
    IsGenieOptimalAction s (liftReducedAction s hs q) := by
  obtain ⟨hq_valid, hq_att⟩ := hq
  refine ⟨isValidAction_liftReducedAction hs hq_valid, ?_⟩
  have hq_genie : stateCost (canonicalReduce s) +
      ∑ u' ∈ reachableStates (canonicalReduce s),
        transitionProb (canonicalReduce s) q u' * genieValueFunction u' =
      genieValueFunction (canonicalReduce s) := by
    rw [← reducedValueFunction_eq_genieValueFunction, ← hq_att, sum_reducedTransitionProb_mul]
    congr 1
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [reducedValueFunction_eq_genieValueFunction, genieValueFunction_canonicalReduce]
  calc stateCost s +
        ∑ s' ∈ reachableStates s,
          transitionProb s (liftReducedAction s hs q) s' * genieValueFunction s'
      = stateCost (removeZeros s) +
          ∑ u ∈ reachableStates (removeZeros s),
            transitionProb (removeZeros s)
              (permuteAction (removeZeros s) (Tuple.sort (removeZeros s).counts) q) u *
              genieValueFunction u :=
        genieObjective_extendActionWithZeros hs _
    _ = stateCost (canonicalReduce s) +
          ∑ u' ∈ reachableStates (canonicalReduce s),
            transitionProb (canonicalReduce s) q u' * genieValueFunction u' :=
        genieObjective_permuteClusters (removeZeros s) (Tuple.sort (removeZeros s).counts) q
    _ = genieValueFunction (canonicalReduce s) := hq_genie
    _ = genieValueFunction s := genieValueFunction_canonicalReduce s

/-! ### Special States $\mathcal{G}$, Theorem 3 (`lem:SpecialState`), and Modified VIA -/

/-- Set $N_c(s)$ of clusters containing exactly one active terminal in state $s$. -/
def singletonClusters (s : ClusterState) : Finset (Fin s.numClusters) :=
  Finset.univ.filter (fun i ↦ s.counts i = 1)

/-- Set $\mathcal{G}$ of special reduced non-target states $s \in \mathcal{S}^-$ satisfying
$|N_c(s)| \ge s_N$. -/
def IsSpecialState (s : ClusterState) : Prop :=
  IsReducedState s ∧ s.IsNonTarget ∧ s.activeTerminals ≤ (singletonClusters s).card

instance (s : ClusterState) : Decidable (IsSpecialState s) :=
  inferInstanceAs (Decidable
    (canonicalReduce s = s ∧ s.IsNonTarget ∧ s.activeTerminals ≤ (singletonClusters s).card))

private theorem genieVIAIter_le_genieValueFunction (i : ℕ) (s : ClusterState) :
    genieVIAIter i s ≤ genieValueFunction s :=
  le_ciSup (genieVIAIter_bddAbove s) i

/-- Eq. (48): For every state $s$, the value function satisfies $V^-(s) \ge s_N$. -/
theorem reducedValueFunction_ge_activeTerminals (s : ClusterState) :
    (s.activeTerminals : ℝ) ≤ reducedValueFunction s := by
  rw [reducedValueFunction_eq_genieValueFunction]
  have hiter : ∀ (i : ℕ) (t : ClusterState),
      min (i : ℝ) (t.activeTerminals : ℝ) ≤ genieVIAIter i t := by
    intro i
    induction i with
    | zero =>
      intro t
      rw [genieVIAIter_zero, Nat.cast_zero]
      exact min_le_left (0 : ℝ) (t.activeTerminals : ℝ)
    | succ i ih =>
      intro t
      by_cases ht : t.IsTarget
      · rw [genieVIAIter_of_isTarget (i + 1) ht, ht, Nat.cast_zero]
        exact min_le_right (((i + 1 : ℕ) : ℝ)) (0 : ℝ)
      · have hnon : t.IsNonTarget := (ClusterState.not_isTarget_iff t).mp ht
        rw [genieVIAIter_succ, genieBellmanOp_of_isNonTarget _ hnon]
        refine le_csInf (genieBackupSet_nonempty _ t) ?_
        rintro val ⟨p, hp, rfl⟩
        rw [stateCost_of_isNonTarget hnon]
        have hmin_step : min ((i + 1 : ℕ) : ℝ) (t.activeTerminals : ℝ) ≤
            1 + min (i : ℝ) ((t.activeTerminals : ℝ) - 1) := by
          push_cast
          rcases le_total (i : ℝ) ((t.activeTerminals : ℝ) - 1) with hle | hge
          · rw [min_eq_left hle]
            linarith [min_le_left ((i : ℝ) + 1) (t.activeTerminals : ℝ)]
          · rw [min_eq_right hge]
            linarith [min_le_right ((i : ℝ) + 1) (t.activeTerminals : ℝ)]
        have hsum_ge : min (i : ℝ) ((t.activeTerminals : ℝ) - 1) ≤
            ∑ s' ∈ reachableStates t, transitionProb t p s' * genieVIAIter i s' := by
          calc min (i : ℝ) ((t.activeTerminals : ℝ) - 1)
              = ∑ s' ∈ reachableStates t,
                  transitionProb t p s' * min (i : ℝ) ((t.activeTerminals : ℝ) - 1) := by
                  rw [← Finset.sum_mul, sum_transitionProb_eq_one t p, one_mul]
            _ ≤ ∑ s' ∈ reachableStates t, transitionProb t p s' * genieVIAIter i s' := by
                  refine Finset.sum_le_sum fun s' _ ↦ ?_
                  by_cases hp0 : transitionProb t p s' = 0
                  · simp [hp0]
                  · have hact := transitionProb_ne_zero_activeTerminals hp0
                    have hpos_t : 1 ≤ t.activeTerminals := hnon
                    have hsub_le : t.activeTerminals - 1 ≤ s'.activeTerminals := by omega
                    have hcast_sub : (t.activeTerminals : ℝ) - 1 ≤ (s'.activeTerminals : ℝ) := by
                      have h1 : ((t.activeTerminals - 1 : ℕ) : ℝ) ≤ (s'.activeTerminals : ℝ) :=
                        Nat.cast_le.mpr hsub_le
                      rwa [Nat.cast_sub hpos_t, Nat.cast_one] at h1
                    have hstep : min (i : ℝ) ((t.activeTerminals : ℝ) - 1) ≤ genieVIAIter i s' :=
                      (min_le_min_left (i : ℝ) hcast_sub).trans (ih s')
                    exact mul_le_mul_of_nonneg_left hstep (transitionProb_nonneg hp s')
        linarith
  have hdiag : (s.activeTerminals : ℝ) ≤ genieVIAIter s.activeTerminals s := by
    simpa using hiter s.activeTerminals s
  exact hdiag.trans (genieVIAIter_le_genieValueFunction s.activeTerminals s)

/-- Helper state obtained from $s$ by clearing singleton cluster $k$ to $0$. -/
def clearClusterState (s : ClusterState) (k : Fin s.numClusters) : ClusterState :=
  ⟨s.numClusters, s.numClusters_pos, fun i ↦ if i = k then 0 else s.counts i⟩

theorem transitionProb_singleClusterAction_of_count_one {s : ClusterState}
    {k : Fin s.numClusters} (hk : s.counts k = 1) :
    transitionProb s (singleClusterAction s k) (clearClusterState s k) = 1 ∧
    (clearClusterState s k).activeTerminals + 1 = s.activeTerminals ∧
    (∀ s' ≠ clearClusterState s k, transitionProb s (singleClusterAction s k) s' = 0) := by
  have hact_clear : (clearClusterState s k).activeTerminals + 1 = s.activeTerminals := by
    unfold clearClusterState
    rw [ClusterState.activeTerminals_def, ClusterState.activeTerminals_def]
    dsimp only
    have hsplit_s := Finset.add_sum_erase Finset.univ s.counts (Finset.mem_univ k)
    have hsplit_c := Finset.add_sum_erase Finset.univ
      (fun i ↦ if i = k then 0 else s.counts i) (Finset.mem_univ k)
    have herase_eq : ∑ i ∈ Finset.univ.erase k, (if i = k then 0 else s.counts i) =
        ∑ i ∈ Finset.univ.erase k, s.counts i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_erase.mp hi).1]
    simp only [↓reduceIte, zero_add] at hsplit_c
    omega
  have hne_self : clearClusterState s k ≠ s := by
    intro heq
    have hcnt := congrArg (fun st : ClusterState ↦
      if h : st.numClusters = s.numClusters then st.counts (k.cast h.symm) else 0) heq
    simp only [clearClusterState, ↓reduceDIte, Fin.cast_eq_self, ↓reduceIte] at hcnt
    omega
  have hprob_one : transitionProb s (singleClusterAction s k) (clearClusterState s k) = 1 := by
    unfold clearClusterState
    rw [transitionProb_def]
    dsimp only
    rw [dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _)), dite_eq_left rfl]
    have hdiff : ∑ i : Fin s.numClusters,
        (s.counts i - (if i.cast rfl = k then 0 else s.counts (i.cast rfl))) = 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i ↦ s.counts i - (if i.cast rfl = k then 0 else s.counts (i.cast rfl)))
        (Finset.mem_univ k)
      have herase_zero : ∑ i ∈ Finset.univ.erase k,
          (s.counts i - (if i.cast rfl = k then 0 else s.counts (i.cast rfl))) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne_i : i ≠ k := (Finset.mem_erase.mp hi).1
        simp [hne_i]
      rw [herase_zero, add_zero] at hsplit
      simp [hk] at hsplit
      exact hsplit.symm
    rw [ite_eq_left (Or.inl ⟨hact_clear, hdiff⟩)]
    rw [transitionProd_def]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      simp [singleClusterAction_def, hk]
    · simp [singleClusterAction_def, hik]
  refine ⟨hprob_one, hact_clear, ?_⟩
  intro s' hs'_ne
  by_cases hs'_reach : s' ∈ reachableStates s
  · have hsum := sum_transitionProb_eq_one s (singleClusterAction s k)
    have hmem_clear : clearClusterState s k ∈ reachableStates s :=
      mem_reachableStates_of_transitionProb_ne_zero (by rw [hprob_one]; exact one_ne_zero)
    have hsplit := Finset.add_sum_erase (reachableStates s)
      (fun u ↦ transitionProb s (singleClusterAction s k) u) hmem_clear
    rw [hprob_one, hsum] at hsplit
    have hzero : ∑ u ∈ (reachableStates s).erase (clearClusterState s k),
        transitionProb s (singleClusterAction s k) u = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦
      transitionProb_nonneg (isValidAction_singleCluster s k) u)] at hzero
    exact hzero s' (Finset.mem_erase.mpr ⟨hs'_ne, hs'_reach⟩)
  · by_contra hne0
    exact hs'_reach (mem_reachableStates_of_transitionProb_ne_zero hne0)

theorem canonicalReduce_clearClusterState_isSpecial {s : ClusterState} (hs : IsSpecialState s)
    {k : Fin s.numClusters} (hk : k ∈ singletonClusters s) (hgt : 1 < s.activeTerminals) :
    IsSpecialState (canonicalReduce (clearClusterState s k)) := by
  obtain ⟨hred, hnon, hcard_ge⟩ := hs
  have hk1 : s.counts k = 1 := (Finset.mem_filter.mp hk).2
  obtain ⟨_, hact_clear, _⟩ := transitionProb_singleClusterAction_of_count_one hk1
  have hclear_non : (clearClusterState s k).IsNonTarget := by
    rw [ClusterState.isNonTarget_def]
    omega
  have hcr_non : (canonicalReduce (clearClusterState s k)).IsNonTarget :=
    (ClusterState.not_isTarget_iff _).mp (mt (canonicalReduce_isTarget_iff _).mp
      ((ClusterState.not_isTarget_iff _).mpr hclear_non))
  refine ⟨isReducedState_canonicalReduce _, hcr_non, ?_⟩
  rw [canonicalReduce_activeTerminals]
  have hsing_clear : (singletonClusters (clearClusterState s k)).card + 1 =
      (singletonClusters s).card := by
    unfold singletonClusters clearClusterState
    rw [Finset.card_filter, Finset.card_filter]
    dsimp only
    have hsplit_s := Finset.add_sum_erase Finset.univ
      (fun i : Fin s.numClusters ↦ if s.counts i = 1 then 1 else 0) (Finset.mem_univ k)
    have hsplit_c := Finset.add_sum_erase Finset.univ
      (fun i : Fin s.numClusters ↦ if (if i = k then 0 else s.counts i) = 1 then 1 else 0)
      (Finset.mem_univ k)
    have herase_eq :
        ∑ i ∈ Finset.univ.erase k,
          (if (if i = k then 0 else s.counts i) = 1 then 1 else 0) =
        ∑ i ∈ Finset.univ.erase k, (if s.counts i = 1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_erase.mp hi).1]
    simp only [↓reduceIte, zero_ne_one, zero_add, hk1] at hsplit_c hsplit_s
    omega
  have hsing_cr : (singletonClusters (canonicalReduce (clearClusterState s k))).card =
      (singletonClusters (clearClusterState s k)).card := by
    unfold canonicalReduce sortClusters
    have hperm : ∀ (u : ClusterState) (σ : Equiv.Perm (Fin u.numClusters)),
        (singletonClusters (permuteClusters u σ)).card = (singletonClusters u).card := by
      intro u σ
      unfold singletonClusters
      rw [Finset.card_filter, Finset.card_filter]
      exact Equiv.sum_comp σ.symm (fun i ↦ if u.counts i = 1 then 1 else 0)
    rw [hperm]
    have hcard_nz : ∀ t : ClusterState, t = removeZeros (clearClusterState s k) →
        (singletonClusters t).card = (singletonClusters (clearClusterState s k)).card := by
      rintro t rfl
      have hr_eq := removeZeros_eq_orderIso hclear_non
      dsimp only at hr_eq
      generalize removeZeros (clearClusterState s k) = r at hr_eq ⊢
      subst hr_eq
      unfold singletonClusters
      dsimp only
      let e := (nonZeroClusters (clearClusterState s k)).orderIsoOfFin rfl
      refine Finset.card_bij (fun j _ ↦ (e j).1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ heq
        exact e.injective (Subtype.ext heq)
      · intro i hi
        have hi1 : (clearClusterState s k).counts i = 1 := (Finset.mem_filter.mp hi).2
        have himem : i ∈ nonZeroClusters (clearClusterState s k) := by
          simp [nonZeroClusters_def, hi1]
        refine ⟨e.symm ⟨i, himem⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨i, himem⟩)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hek : (e (e.symm ⟨i, himem⟩)).1 = i :=
          congrArg Subtype.val (e.apply_symm_apply ⟨i, himem⟩)
        rw [hek, hi1]
    exact hcard_nz _ rfl
  omega

/-- **Theorem 3 (`lem:SpecialState`, Eq. 47)**: For every special state $s \in \mathcal{G}$, the
reduced value function is $V^-(s) = s_N$. -/
theorem theorem_3_specialState_value {s : ClusterState} (hs : IsSpecialState s) :
    reducedValueFunction s = (s.activeTerminals : ℝ) := by
  suffices h : ∀ (N : ℕ) (t : ClusterState), IsSpecialState t → t.activeTerminals = N →
      reducedValueFunction t = (N : ℝ) from h s.activeTerminals s hs rfl
  intro N
  induction N with
  | zero =>
    intro t ht h0
    exfalso
    have hpos : 0 < t.activeTerminals := ht.2.1
    omega
  | succ N ih =>
    intro t ht htN
    apply le_antisymm _ (htN ▸ reducedValueFunction_ge_activeTerminals t)
    have hsing_pos : 0 < (singletonClusters t).card := by
      have := ht.2.2
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hsing_pos
    have hk1 : t.counts k = 1 := (Finset.mem_filter.mp hk).2
    have ⟨hprob1, hact_clear, hprob_other⟩ :=
      transitionProb_singleClusterAction_of_count_one hk1
    rw [reducedValueFunction_eq_genieValueFunction, genieValueFunction_bellman,
      genieBellmanOp_of_isNonTarget _ ht.2.1]
    refine (csInf_le (genieBackupSet_bddBelow genieValueFunction_nonneg t)
      ⟨singleClusterAction t k, isValidAction_singleCluster t k, rfl⟩).trans (le_of_eq ?_)
    rw [stateCost_of_isNonTarget ht.2.1]
    have hmem_clear : clearClusterState t k ∈ reachableStates t :=
      mem_reachableStates_of_transitionProb_ne_zero (by rw [hprob1]; exact one_ne_zero)
    have hsum_single : ∑ s' ∈ reachableStates t,
        transitionProb t (singleClusterAction t k) s' * genieValueFunction s' =
        genieValueFunction (clearClusterState t k) := by
      rw [Finset.sum_eq_single (clearClusterState t k)]
      · rw [hprob1, one_mul]
      · intro s' _ hs'_ne
        rw [hprob_other s' hs'_ne, zero_mul]
      · intro hnot
        exact absurd hmem_clear hnot
    rw [hsum_single]
    cases N with
    | zero =>
      have hclear_tgt : (clearClusterState t k).IsTarget := by
        rw [ClusterState.isTarget_def]
        omega
      rw [genieValueFunction_of_isTarget hclear_tgt]
      norm_num
    | succ N' =>
      have hgt : 1 < t.activeTerminals := by omega
      have hcr_spec := canonicalReduce_clearClusterState_isSpecial ht hk hgt
      have hcr_act : (canonicalReduce (clearClusterState t k)).activeTerminals = N' + 1 := by
        rw [canonicalReduce_activeTerminals]
        omega
      rw [← genieValueFunction_canonicalReduce (clearClusterState t k),
        ← reducedValueFunction_eq_genieValueFunction,
        ih (canonicalReduce (clearClusterState t k)) hcr_spec hcr_act]
      push_cast
      ring

/-- **Theorem 3 (`lem:SpecialState`, Eq. 46)**: For any special state $s \in \mathcal{G}$ and any
singleton cluster $k \in N_c(s)$, deterministic single-cluster transmission
`singleClusterAction s k` is optimal in $\mathcal{M}^-$. -/
theorem theorem_3_specialState_optimal {s : ClusterState} (hs : IsSpecialState s)
    {k : Fin s.numClusters} (hk : k ∈ singletonClusters s) :
    IsReducedOptimalAction s (singleClusterAction s k) := by
  have hk1 : s.counts k = 1 := (Finset.mem_filter.mp hk).2
  have ⟨hprob1, hact_clear, hprob_other⟩ :=
    transitionProb_singleClusterAction_of_count_one hk1
  refine ⟨isValidAction_singleCluster s k, ?_⟩
  rw [sum_reducedTransitionProb_mul, stateCost_of_isNonTarget hs.2.1,
    theorem_3_specialState_value hs]
  have hmem_clear : clearClusterState s k ∈ reachableStates s :=
    mem_reachableStates_of_transitionProb_ne_zero (by rw [hprob1]; exact one_ne_zero)
  rw [Finset.sum_eq_single (clearClusterState s k)]
  · rw [hprob1, one_mul]
    by_cases h1 : s.activeTerminals = 1
    · have hclear_tgt : (clearClusterState s k).IsTarget := by
        rw [ClusterState.isTarget_def]; omega
      rw [reducedValueFunction_eq_genieValueFunction, genieValueFunction_canonicalReduce,
        genieValueFunction_of_isTarget hclear_tgt, h1]
      norm_num
    · have hgt : 1 < s.activeTerminals := by
        have := hs.2.1
        rw [ClusterState.isNonTarget_def] at this
        omega
      have hcr_spec := canonicalReduce_clearClusterState_isSpecial hs hk hgt
      rw [theorem_3_specialState_value hcr_spec, canonicalReduce_activeTerminals]
      have hcast : ((clearClusterState s k).activeTerminals : ℝ) + 1 = (s.activeTerminals : ℝ) := by
        exact_mod_cast hact_clear
      linarith
  · intro s' _ hs'_ne
    rw [hprob_other s' hs'_ne, zero_mul]
  · intro hnot
    exact absurd hmem_clear hnot

/-! ### Modified Value Iteration Algorithm (`Alg:ModifiedVIA`, Eq. 53) -/

/-- Modified VIA iterate $V^-_i$ (`Alg:ModifiedVIA`, Eq. 53): special states $s \in \mathcal{G}$
are fixed analytically to $V^-_i(s) = s_N$ at every iteration $i \ge 0$, while non-special
states apply the reduced Bellman operator $T^-$. -/
noncomputable def modifiedVIAIter : ℕ → ClusterState → ℝ
  | 0, s => if IsSpecialState s then (s.activeTerminals : ℝ) else 0
  | i + 1, s =>
    if IsSpecialState s then (s.activeTerminals : ℝ) else reducedBellmanOp (modifiedVIAIter i) s

/-- Eq. (53): At every Modified VIA iteration $i \ge 0$, $V^-_i(s) = s_N$ for
$s \in \mathcal{G}$. -/
theorem modifiedVIAIter_of_isSpecialState (i : ℕ) {s : ClusterState} (hs : IsSpecialState s) :
    modifiedVIAIter i s = (s.activeTerminals : ℝ) := by
  cases i <;> simp [modifiedVIAIter, hs]

theorem modifiedVIAIter_nonneg (i : ℕ) (s : ClusterState) :
    0 ≤ modifiedVIAIter i s := by
  classical
  induction i generalizing s with
  | zero =>
    unfold modifiedVIAIter
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  | succ i ih =>
    unfold modifiedVIAIter
    split_ifs with hspec
    · exact Nat.cast_nonneg _
    · by_cases ht : s.IsTarget
      · rw [reducedBellmanOp_of_isTarget _ ht]
      · have hnon : s.IsNonTarget := (ClusterState.not_isTarget_iff s).mp ht
        rw [reducedBellmanOp_of_isNonTarget _ hnon]
        refine le_csInf ⟨_, allTransmitAction s, isValidAction_allTransmit s, rfl⟩ ?_
        rintro x ⟨p, hp, rfl⟩
        rw [stateCost_of_isNonTarget hnon]
        have hsum : 0 ≤ ∑ s' ∈ reducedReachableStates s,
            reducedTransitionProb s p s' * modifiedVIAIter i s' :=
          Finset.sum_nonneg fun s' _ ↦
            mul_nonneg (reducedTransitionProb_nonneg s p hp s') (ih s')
        linarith

/-- Modified VIA iterates dominate standard VIA iterates at every iteration $i \ge 0$. -/
theorem genieVIAIter_le_modifiedVIAIter (i : ℕ) (s : ClusterState) :
    genieVIAIter i s ≤ modifiedVIAIter i s := by
  induction i generalizing s with
  | zero =>
    rw [genieVIAIter_zero]
    exact modifiedVIAIter_nonneg 0 s
  | succ i ih =>
    rw [← reducedVIAIter_eq_genieVIAIter]
    unfold modifiedVIAIter
    split_ifs with hspec
    · rw [reducedVIAIter_eq_genieVIAIter, ← theorem_3_specialState_value hspec,
        reducedValueFunction_eq_genieValueFunction]
      exact genieVIAIter_le_genieValueFunction (i + 1) s
    · by_cases ht : s.IsTarget
      · rw [reducedVIAIter, reducedBellmanOp_of_isTarget _ ht, reducedBellmanOp_of_isTarget _ ht]
      · have hnon : s.IsNonTarget := (ClusterState.not_isTarget_iff s).mp ht
        rw [reducedVIAIter, reducedBellmanOp_of_isNonTarget _ hnon,
          reducedBellmanOp_of_isNonTarget _ hnon]
        refine le_csInf ⟨_, allTransmitAction s, isValidAction_allTransmit s, rfl⟩ ?_
        rintro x ⟨p, hp, rfl⟩
        refine (csInf_le ?_ (⟨p, hp, rfl⟩ : _ ∈ reducedBackupSet (reducedVIAIter i) s)).trans ?_
        · refine ⟨0, ?_⟩
          rintro y ⟨q, hq, rfl⟩
          rw [stateCost_of_isNonTarget hnon]
          have hsum : 0 ≤ ∑ s' ∈ reducedReachableStates s,
              reducedTransitionProb s q s' * reducedVIAIter i s' := by
            refine Finset.sum_nonneg fun s' _ ↦
              mul_nonneg (reducedTransitionProb_nonneg s q hq s') ?_
            rw [reducedVIAIter_eq_genieVIAIter]
            exact genieVIAIter_nonneg i s'
          linarith
        · refine add_le_add_right (Finset.sum_le_sum fun s' _ ↦ ?_) (stateCost s)
          refine mul_le_mul_of_nonneg_left ?_ (reducedTransitionProb_nonneg s p hp s')
          rw [reducedVIAIter_eq_genieVIAIter]
          exact ih s'

/-- Modified VIA iterates never overshoot the converged reduced value function $V^-(s)$. -/
theorem modifiedVIAIter_le_reducedValueFunction (i : ℕ) (s : ClusterState) :
    modifiedVIAIter i s ≤ reducedValueFunction s := by
  induction i generalizing s with
  | zero =>
    unfold modifiedVIAIter
    split_ifs with hspec
    · rw [theorem_3_specialState_value hspec]
    · rw [reducedValueFunction_eq_genieValueFunction]
      exact genieValueFunction_nonneg s
  | succ i ih =>
    unfold modifiedVIAIter
    split_ifs with hspec
    · rw [theorem_3_specialState_value hspec]
    · by_cases ht : s.IsTarget
      · rw [reducedBellmanOp_of_isTarget _ ht, reducedValueFunction_eq_genieValueFunction,
          genieValueFunction_of_isTarget ht]
      · have hnon : s.IsNonTarget := (ClusterState.not_isTarget_iff s).mp ht
        rw [reducedBellmanOp_of_isNonTarget _ hnon, reducedValueFunction_eq_genieValueFunction,
          genieValueFunction_bellman, genieBellmanOp_of_isNonTarget _ hnon]
        refine le_csInf (genieBackupSet_nonempty _ s) ?_
        rintro x ⟨p, hp, rfl⟩
        refine (csInf_le ?_ (⟨p, hp, rfl⟩ : _ ∈ reducedBackupSet (modifiedVIAIter i) s)).trans ?_
        · refine ⟨0, ?_⟩
          rintro y ⟨q, hq, rfl⟩
          rw [stateCost_of_isNonTarget hnon]
          have hsum : 0 ≤ ∑ s' ∈ reducedReachableStates s,
              reducedTransitionProb s q s' * modifiedVIAIter i s' :=
            Finset.sum_nonneg fun s' _ ↦
              mul_nonneg (reducedTransitionProb_nonneg s q hq s') (modifiedVIAIter_nonneg i s')
          linarith
        · rw [sum_reducedTransitionProb_mul]
          refine add_le_add_right (Finset.sum_le_sum fun u _ ↦ ?_) (stateCost s)
          refine mul_le_mul_of_nonneg_left ?_ (transitionProb_nonneg hp u)
          calc modifiedVIAIter i (canonicalReduce u)
              ≤ reducedValueFunction (canonicalReduce u) := ih (canonicalReduce u)
            _ = genieValueFunction u := (theorem_2_value_transfer u).symm

/-- Convergence of Modified VIA (`Alg:ModifiedVIA`): $\lim_{i \to \infty} V^-_i(s) = V^-(s)$ for
every state $s$. -/
theorem tendsto_modifiedVIAIter (s : ClusterState) :
    Tendsto (fun i ↦ modifiedVIAIter i s) atTop (nhds (reducedValueFunction s)) := by
  have hlow : Tendsto (fun i ↦ genieVIAIter i s) atTop (nhds (reducedValueFunction s)) := by
    rw [reducedValueFunction_eq_genieValueFunction]
    exact tendsto_genieVIAIter s
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun i ↦ genieVIAIter_le_modifiedVIAIter i s)
    (fun i ↦ modifiedVIAIter_le_reducedValueFunction i s)

/-! ### Genie-Aided Pre-Training Initialization for RTDP-Bel (Section IV, Eq. 41) -/

/-- Pre-training initialization $\tilde{V}(b) = \sum_{s \in \mathcal{S}} b(s) V^-(\mathscr{F}(s))$
for RTDP-Bel using the converged reduced Goal-MDP value function (Section IV, Eq. 41). -/
noncomputable def preTrainedBeliefValue (b : BeliefState) : ℝ :=
  b.prob.sum fun s p ↦ p * reducedValueFunction (canonicalReduce s)

theorem preTrainedBeliefValue_eq_genie (b : BeliefState) :
    preTrainedBeliefValue b = b.prob.sum fun s p ↦ p * genieValueFunction s := by
  unfold preTrainedBeliefValue Finsupp.sum
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only
  rw [← theorem_2_value_transfer s]

theorem preTrainedBeliefValue_nonneg (b : BeliefState) :
    0 ≤ preTrainedBeliefValue b := by
  rw [preTrainedBeliefValue_eq_genie]
  unfold Finsupp.sum
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (b.nonneg s) (genieValueFunction_nonneg s)

end Papers.arxiv_2504_02376
