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

public import Papers.arxiv_2509_06578.PollingStability

/-!
# Foster-Lyapunov Drift and Reachability Rank for Cyclic Exhaustive Polling

Closed-form quadratic-linear Foster-Lyapunov potential on $\tilde{S}$, filtered polling generator
drift inequality under $\rho < 1$, uniform transition-rate bounds, and integer reachability rank
strictly decreasing towards $\mathbf{z} = (1, 1, \mathbf{0})$ (`arXiv:2509.06578`, Appendix A).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open SimpleGraph

section PollingDriftBasic
variable {V : Type*} [Fintype V]
/-- Remaining service workload $W(\tilde{\mathbf{x}}) = \sum_{j \in D} x_j / \mu_j$. -/
noncomputable def SchedulingNetwork.augWorkload (P : SchedulingNetwork V)
    (s : AugmentedState P) : ℝ := ∑ j : P.DemandPoint, (s.queue j : ℝ) / P.mu j
lemma SchedulingNetwork.augWorkload_def (P : SchedulingNetwork V) (s : AugmentedState P) :
    P.augWorkload s = ∑ j : P.DemandPoint, (s.queue j : ℝ) / P.mu j := by rfl
lemma SchedulingNetwork.augWorkload_nonneg (P : SchedulingNetwork V) (s : AugmentedState P) :
    0 ≤ P.augWorkload s :=
  Finset.sum_nonneg fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (P.mu_pos j).le
lemma SchedulingNetwork.augWorkload_incrQueue (P : SchedulingNetwork V) (s : AugmentedState P)
    (i : P.DemandPoint) : P.augWorkload (s.incrQueue P i) = P.augWorkload s + 1 / P.mu i := by
  classical
  simp only [SchedulingNetwork.augWorkload]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, ((s.incrQueue P i).queue j : ℝ) / P.mu j =
      ∑ j ∈ Finset.univ.erase i, (s.queue j : ℝ) / P.mu j := Finset.sum_congr rfl fun j hj ↦ by
    simp [State.incrQueue_queue_ne P s.toState (Finset.ne_of_mem_erase hj)]
  rw [hrest]; simp only [AugmentedState.incrQueue_queue, State.incrQueue_queue_same,
    AugmentedState.toState_queue, Nat.cast_add, Nat.cast_one]; ring
lemma SchedulingNetwork.graph_dist_le_card (P : SchedulingNetwork V) (u z : V) :
    P.graph.dist u z ≤ Fintype.card V := by
  classical
  obtain ⟨p, _⟩ := P.connected.exists_walk_length_eq_dist u z
  obtain ⟨q, hq⟩ := p.toPath; exact le_trans (SimpleGraph.dist_le q) hq.length_lt.le
/-- Minimum job arrival rate $\lambda_{\min} = \min_{i \in D} \lambda_i > 0$. -/
noncomputable def SchedulingNetwork.minArrivalRate (P : SchedulingNetwork V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty P.lam
lemma SchedulingNetwork.minArrivalRate_pos (P : SchedulingNetwork V) : 0 < P.minArrivalRate :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ P.lam_pos i
lemma SchedulingNetwork.minArrivalRate_le_lam (P : SchedulingNetwork V) (i : P.DemandPoint) :
    P.minArrivalRate ≤ P.lam i := Finset.inf'_le P.lam (Finset.mem_univ i)
private noncomputable def arrQuadTerm (P : SchedulingNetwork V) (j : P.DemandPoint) : ℝ :=
  P.lam j * (1 / (2 * (P.mu j) ^ 2) +
    ((P.numDemandPoints + 1) * Fintype.card V : ℝ) / (P.switchRate * P.mu j))
/-- Uniform constant bounding the positive part of the one-step generator of `lyapunovInv`. -/
noncomputable def SchedulingNetwork.lyapunovConst (P : SchedulingNetwork V) : ℝ :=
  (∑ j : P.DemandPoint, arrQuadTerm P j) + (∑ j : P.DemandPoint, 1 / (2 * P.mu j)) +
  (∑ j : P.DemandPoint, 2 * P.lam j / (P.minArrivalRate * (P.mu j) ^ 2)) +
  (4 * P.trafficIntensity / P.minArrivalRate + 1) ^ 2 / 4
lemma SchedulingNetwork.lyapunovConst_pos (P : SchedulingNetwork V) : 0 < P.lyapunovConst := by
  unfold SchedulingNetwork.lyapunovConst
  have h1 : 0 ≤ ∑ j : P.DemandPoint, arrQuadTerm P j := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (P.lam_pos j).le (add_nonneg (by have := P.mu_pos j; positivity)
      (div_nonneg (by positivity) (mul_pos P.switchRate_pos (P.mu_pos j)).le))
  have h2 : 0 < ∑ j : P.DemandPoint, 1 / (2 * P.mu j) :=
    Finset.sum_pos (fun j _ ↦ by have := P.mu_pos j; positivity) Finset.univ_nonempty
  have h3 : 0 ≤ ∑ j : P.DemandPoint, 2 * P.lam j / (P.minArrivalRate * (P.mu j) ^ 2) :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg zero_le_two (P.lam_pos j).le)
      (by have := P.minArrivalRate_pos; have := P.mu_pos j; positivity)
  linarith [show 0 ≤ (4 * P.trafficIntensity / P.minArrivalRate + 1) ^ 2 / 4 by positivity]
/-- Minimum positive transition rate $\min(\lambda_{\min}, \min_i \mu_i, \tau) > 0$. -/
noncomputable def SchedulingNetwork.minTransRate (P : SchedulingNetwork V) : ℝ :=
  min P.minArrivalRate (min (Finset.univ.inf' Finset.univ_nonempty P.mu) P.switchRate)
lemma SchedulingNetwork.minTransRate_def (P : SchedulingNetwork V) : P.minTransRate =
    min P.minArrivalRate (min (Finset.univ.inf' Finset.univ_nonempty P.mu) P.switchRate) := by rfl
lemma SchedulingNetwork.minTransRate_pos (P : SchedulingNetwork V) : 0 < P.minTransRate :=
  lt_min P.minArrivalRate_pos (lt_min ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun i _ ↦ P.mu_pos i) P.switchRate_pos)
/-- Lower bound $p_0 = r_{\min} \Delta \in (0, 1)$ on any active transition probability. -/
noncomputable def SchedulingNetwork.minStepProb (P : SchedulingNetwork V) : ℝ :=
  P.minTransRate * P.uniformizationStep
lemma SchedulingNetwork.minStepProb_def (P : SchedulingNetwork V) :
    P.minStepProb = P.minTransRate * P.uniformizationStep := by rfl
lemma SchedulingNetwork.minStepProb_pos (P : SchedulingNetwork V) : 0 < P.minStepProb :=
  mul_pos P.minTransRate_pos P.uniformizationStep_pos
lemma SchedulingNetwork.minStepProb_lt_one (P : SchedulingNetwork V) : P.minStepProb < 1 := by
  obtain ⟨i⟩ := instNonemptyDemandPoint P
  have hr : P.minTransRate ≤ P.totalArrivalRate :=
    le_trans (min_le_left _ _) (le_trans (P.minArrivalRate_le_lam i) (by
      rw [P.totalArrivalRate_def]
      exact Finset.single_le_sum (fun j _ ↦ (P.lam_pos j).le) (Finset.mem_univ i)))
  calc P.minStepProb = P.minTransRate * P.uniformizationStep := rfl
    _ < (P.totalArrivalRate + P.maxServiceSwitchRate) * P.uniformizationStep :=
        mul_lt_mul_of_pos_right (lt_of_le_of_lt hr (lt_add_of_pos_right _
          P.maxServiceSwitchRate_pos)) P.uniformizationStep_pos
    _ = 1 := P.rate_sum_mul_uniformizationStep
/-- Total number of jobs $\sum_{j \in D} x_j$ in an augmented state. -/
def SchedulingNetwork.augTotalJobs (P : SchedulingNetwork V) (s : AugmentedState P) : ℕ :=
  ∑ j : P.DemandPoint, s.queue j
lemma SchedulingNetwork.augTotalJobs_def (P : SchedulingNetwork V) (s : AugmentedState P) :
    P.augTotalJobs s = ∑ j : P.DemandPoint, s.queue j := by rfl
/-- Maximum cost-weighted service rate $\max_{j \in D} c_j \mu_j > 0$. -/
noncomputable def SchedulingNetwork.maxCostMu (P : SchedulingNetwork V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ P.cost j * P.mu j)
lemma SchedulingNetwork.maxCostMu_pos (P : SchedulingNetwork V) : 0 < P.maxCostMu := by
  obtain ⟨j⟩ := instNonemptyDemandPoint P
  exact lt_of_lt_of_le (mul_pos (P.cost_pos j) (P.mu_pos j))
    (Finset.le_sup' (fun k ↦ P.cost k * P.mu k) (Finset.mem_univ j))
lemma SchedulingNetwork.holdingCostFn_le_maxCostMu_mul_workload (P : SchedulingNetwork V)
    (s : AugmentedState P) : P.holdingCostFn s.toState ≤ P.maxCostMu * P.augWorkload s := by
  rw [P.holdingCostFn_def, P.augWorkload_def, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [AugmentedState.toState_queue, show P.cost j * (s.queue j : ℝ) =
    (P.cost j * P.mu j) * ((s.queue j : ℝ) / P.mu j) by field_simp [(P.mu_pos j).ne']]
  exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun k ↦ P.cost k * P.mu k) (Finset.mem_univ j))
    (div_nonneg (Nat.cast_nonneg _) (P.mu_pos j).le)
/-- Maximum service rate $\max_{j \in D} \mu_j$. -/
noncomputable def SchedulingNetwork.maxMu (P : SchedulingNetwork V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty P.mu
lemma SchedulingNetwork.augTotalJobs_le_maxMu_mul_workload (P : SchedulingNetwork V)
    (s : AugmentedState P) : (P.augTotalJobs s : ℝ) ≤ P.maxMu * P.augWorkload s := by
  rw [P.augTotalJobs_def, P.augWorkload_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  conv_lhs => rw [show (s.queue j : ℝ) =
    P.mu j * ((s.queue j : ℝ) / P.mu j) by field_simp [(P.mu_pos j).ne']]
  exact mul_le_mul_of_nonneg_right (Finset.le_sup' P.mu (Finset.mem_univ j))
    (div_nonneg (Nat.cast_nonneg _) (P.mu_pos j).le)
end PollingDriftBasic
section PollingDriftLinear
variable {V : Type*} [Fintype V] [LinearOrder V]
@[simp] lemma SchedulingNetwork.augWorkload_refAugState (P : SchedulingNetwork V) :
    P.augWorkload P.refAugState = 0 := by simp [SchedulingNetwork.augWorkload]
lemma SchedulingNetwork.augWorkload_serviceNext (P : SchedulingNetwork V) (s : AugmentedState P)
    {i : P.DemandPoint} (hpos : 1 ≤ s.queue i) :
    P.augWorkload (s.serviceNext P i) = P.augWorkload s - 1 / P.mu i := by
  classical
  simp only [SchedulingNetwork.augWorkload]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, ((s.serviceNext P i).queue j : ℝ) / P.mu j =
      ∑ j ∈ Finset.univ.erase i, (s.queue j : ℝ) / P.mu j := Finset.sum_congr rfl fun j hj ↦ by
    simp [State.decrQueue_queue_ne P s.toState (Finset.ne_of_mem_erase hj)]
  rw [hrest]; simp only [AugmentedState.serviceNext_queue, State.decrQueue_queue_same,
    AugmentedState.toState_queue, Nat.cast_sub hpos, Nat.cast_one]; ring
@[simp] lemma SchedulingNetwork.augWorkload_switchNext (P : SchedulingNetwork V)
    (s : AugmentedState P) (a : V) : P.augWorkload (s.switchNext P a) = P.augWorkload s := by
  simp [SchedulingNetwork.augWorkload]
/-- Demand point visited at step `r` along the polling cycle starting from `nextDemandPoint w`. -/
noncomputable def SchedulingNetwork.cycleStop (P : SchedulingNetwork V) (w : P.DemandPoint)
    (r : ℕ) : P.DemandPoint :=
  P.demandOrderIso ⟨((P.demandOrderIso.symm w).1 + 1 + r) % P.numDemandPoints,
    Nat.mod_lt _ P.numDemandPoints_pos⟩
@[simp] lemma SchedulingNetwork.cycleStop_zero (P : SchedulingNetwork V) (w : P.DemandPoint) :
    P.cycleStop w 0 = P.nextDemandPoint w := by
  simp [SchedulingNetwork.cycleStop, SchedulingNetwork.nextDemandPoint_def]
lemma SchedulingNetwork.cycleStop_one (P : SchedulingNetwork V) (w : P.DemandPoint) :
    P.cycleStop w 1 = P.nextDemandPoint (P.nextDemandPoint w) := by
  simp only [SchedulingNetwork.cycleStop, SchedulingNetwork.nextDemandPoint_def,
    OrderIso.symm_apply_apply]; congr 1; apply Fin.ext; simp [Nat.add_mod]
lemma SchedulingNetwork.cycleStop_next (P : SchedulingNetwork V) (w : P.DemandPoint) (r : ℕ) :
    P.cycleStop (P.nextDemandPoint w) r = P.cycleStop w (r + 1) := by
  simp only [SchedulingNetwork.cycleStop, SchedulingNetwork.nextDemandPoint_def,
    OrderIso.symm_apply_apply]
  congr 1; apply Fin.ext; dsimp; rw [Nat.add_assoc (_ % _), Nat.mod_add_mod]; congr 1; omega

/-- Cyclic offset $r \in \{0, \dots, d - 1\}$ of demand point `j` from `nextDemandPoint w`. -/
noncomputable def SchedulingNetwork.cycleRank (P : SchedulingNetwork V) (w j : P.DemandPoint) : ℕ :=
  (P.numDemandPoints + (P.demandOrderIso.symm j).1 -
    ((P.demandOrderIso.symm w).1 + 1) % P.numDemandPoints) % P.numDemandPoints
lemma SchedulingNetwork.cycleRank_lt (P : SchedulingNetwork V) (w j : P.DemandPoint) :
    P.cycleRank w j < P.numDemandPoints := Nat.mod_lt _ P.numDemandPoints_pos
@[simp] lemma SchedulingNetwork.cycleRank_next_self (P : SchedulingNetwork V) (w : P.DemandPoint) :
    P.cycleRank w (P.nextDemandPoint w) = 0 := by
  unfold SchedulingNetwork.cycleRank; rw [P.nextDemandPoint_def, OrderIso.symm_apply_apply]
  have := Nat.mod_lt ((P.demandOrderIso.symm w).1 + 1) P.numDemandPoints_pos
  rw [show P.numDemandPoints + ((P.demandOrderIso.symm w).1 + 1) % P.numDemandPoints -
      ((P.demandOrderIso.symm w).1 + 1) % P.numDemandPoints = P.numDemandPoints by omega,
    Nat.mod_self]
lemma SchedulingNetwork.cycleRank_of_ne_next (P : SchedulingNetwork V) {w j : P.DemandPoint}
    (hne : j ≠ P.nextDemandPoint w) :
    P.cycleRank w j = P.cycleRank (P.nextDemandPoint w) j + 1 := by
  unfold SchedulingNetwork.cycleRank; rw [P.nextDemandPoint_def, OrderIso.symm_apply_apply]
  let d := P.numDemandPoints; let b := (P.demandOrderIso.symm j).1
  let a := ((P.demandOrderIso.symm w).1 + 1) % d; have hb : b < d := (P.demandOrderIso.symm j).2
  have ha : a < d := Nat.mod_lt _ P.numDemandPoints_pos
  have hba : b ≠ a := fun heq ↦ hne (by
    simpa [SchedulingNetwork.nextDemandPoint_def, a] using
      congr_arg P.demandOrderIso (Fin.ext heq : P.demandOrderIso.symm j = ⟨a, ha⟩))
  change (d + b - a) % d = (d + b - (a + 1) % d) % d + 1
  by_cases ha1 : a + 1 < d
  · rw [Nat.mod_eq_of_lt ha1]; by_cases hlt : a < b
    · rw [show d + b - a = d + (b - a) by omega, show d + b - (a + 1) = d + (b - a - 1) by omega,
        Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show a + 1 = d by omega, Nat.mod_self, show d + b - a = b + 1 by omega,
      show d + b - 0 = d + b by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hb]
lemma SchedulingNetwork.cycleRank_first_self (P : SchedulingNetwork V)
    (hd : P.numDemandPoints ≠ 1) :
    P.cycleRank P.firstDemandPoint P.firstDemandPoint = P.numDemandPoints - 1 := by
  unfold SchedulingNetwork.cycleRank; rw [P.firstDemandPoint_def, OrderIso.symm_apply_apply]
  simp only [zero_add, add_zero]; have hd_pos := P.numDemandPoints_pos
  rw [Nat.mod_eq_of_lt (by omega : 1 < P.numDemandPoints), Nat.mod_eq_of_lt (by omega)]

/-- Shortest-path switching distance $D_{\mathrm{to}}(v, w, j)$ along the polling route. -/
noncomputable def SchedulingNetwork.distAlongCycle (P : SchedulingNetwork V) (v : V)
    (w j : P.DemandPoint) : ℕ := P.graph.dist v (P.nextDemandPoint w).1 +
  ∑ r ∈ Finset.range (P.cycleRank w j), P.graph.dist (P.cycleStop w r).1 (P.cycleStop w (r + 1)).1
@[simp] lemma SchedulingNetwork.distAlongCycle_next_self (P : SchedulingNetwork V)
    (w : P.DemandPoint) : P.distAlongCycle (P.nextDemandPoint w).1 w (P.nextDemandPoint w) = 0 := by
  simp [SchedulingNetwork.distAlongCycle]
lemma SchedulingNetwork.distAlongCycle_next_eq (P : SchedulingNetwork V) {w j : P.DemandPoint}
    (hne : j ≠ P.nextDemandPoint w) :
    P.distAlongCycle (P.nextDemandPoint w).1 (P.nextDemandPoint w) j =
      P.distAlongCycle (P.nextDemandPoint w).1 w j := by
  unfold SchedulingNetwork.distAlongCycle
  rw [SimpleGraph.dist_self, zero_add, P.cycleRank_of_ne_next hne, Finset.sum_range_succ',
    P.cycleStop_zero, P.cycleStop_one, add_comm]
  exact congr_arg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by
    rw [P.cycleStop_next, P.cycleStop_next])
lemma SchedulingNetwork.distAlongCycle_le (P : SchedulingNetwork V) (v : V) (w j : P.DemandPoint) :
    P.distAlongCycle v w j ≤ (P.numDemandPoints + 1) * Fintype.card V := by
  unfold SchedulingNetwork.distAlongCycle
  have h1 := P.graph_dist_le_card v (P.nextDemandPoint w).1
  have h2 : ∑ r ∈ Finset.range (P.cycleRank w j),
      P.graph.dist (P.cycleStop w r).1 (P.cycleStop w (r + 1)).1 ≤
      P.numDemandPoints * Fintype.card V :=
    le_trans (Finset.sum_le_sum fun _ _ ↦ P.graph_dist_le_card _ _)
      (by simpa using Nat.mul_le_mul_right _ (P.cycleRank_lt w j).le)
  linarith

/-- Linear switching-distance potential $\Phi(\tilde{\mathbf{x}})$. -/
noncomputable def SchedulingNetwork.pollingPhi (P : SchedulingNetwork V) (s : AugmentedState P) :
    ℝ := ∑ j : P.DemandPoint,
      (P.distAlongCycle s.loc s.lastEmpty j : ℝ) * ((s.queue j : ℝ) / P.mu j)
lemma SchedulingNetwork.pollingPhi_nonneg (P : SchedulingNetwork V) (s : AugmentedState P) :
    0 ≤ P.pollingPhi s := Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
  (div_nonneg (Nat.cast_nonneg _) (P.mu_pos j).le)
@[simp] lemma SchedulingNetwork.pollingPhi_refAugState (P : SchedulingNetwork V) :
    P.pollingPhi P.refAugState = 0 := by simp [SchedulingNetwork.pollingPhi]
lemma SchedulingNetwork.pollingPhi_incrQueue (P : SchedulingNetwork V) (s : AugmentedState P)
    (i : P.DemandPoint) : P.pollingPhi (s.incrQueue P i) =
      P.pollingPhi s + (P.distAlongCycle s.loc s.lastEmpty i : ℝ) / P.mu i := by
  classical
  simp only [SchedulingNetwork.pollingPhi, AugmentedState.incrQueue_loc,
    AugmentedState.incrQueue_lastEmpty]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      (P.distAlongCycle s.loc s.lastEmpty j : ℝ) * (((s.incrQueue P i).queue j : ℝ) / P.mu j) =
      ∑ j ∈ Finset.univ.erase i,
        (P.distAlongCycle s.loc s.lastEmpty j : ℝ) * ((s.queue j : ℝ) / P.mu j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [State.incrQueue_queue_ne P s.toState (Finset.ne_of_mem_erase hj)]
  rw [hrest]; simp only [AugmentedState.incrQueue_queue, State.incrQueue_queue_same,
    AugmentedState.toState_queue, Nat.cast_add, Nat.cast_one]; ring
lemma SchedulingNetwork.pollingPhi_serviceNext_target (P : SchedulingNetwork V)
    (s : AugmentedState P) (hloc : s.loc = (P.nextDemandPoint s.lastEmpty).1) :
    P.pollingPhi (s.serviceNext P (P.nextDemandPoint s.lastEmpty)) = P.pollingPhi s := by
  unfold SchedulingNetwork.pollingPhi; let i₀ := P.nextDemandPoint s.lastEmpty
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i₀
  · subst hj; rw [AugmentedState.serviceNext_loc, hloc, P.distAlongCycle_next_self]
    by_cases hq1 : s.queue i₀ = 1
    · rw [show (s.serviceNext P i₀).queue i₀ = 0 by simp [AugmentedState.serviceNext_queue, hq1]]
      simp
    · rw [s.serviceNext_lastEmpty_of_not P (by simp [i₀, hq1]), P.distAlongCycle_next_self]; simp
  · have hq_eq : (s.serviceNext P i₀).queue j = s.queue j := by
      simp [State.decrQueue_queue_ne P s.toState hj]
    rw [AugmentedState.serviceNext_loc, hloc, hq_eq]
    by_cases hq1 : s.queue i₀ = 1
    · rw [s.serviceNext_lastEmpty_of_eq P rfl hq1, P.distAlongCycle_next_eq hj]
    · rw [s.serviceNext_lastEmpty_of_not P (by simp [i₀, hq1])]
lemma SchedulingNetwork.pollingPhi_switchNext_pollingAction (P : SchedulingNetwork V)
    (s : AugmentedState P) (hne : s.loc ≠ (P.nextDemandPoint s.lastEmpty).1) :
    P.pollingPhi (s.switchNext P (P.pollingAction s)) = P.pollingPhi s - P.augWorkload s := by
  unfold SchedulingNetwork.pollingPhi SchedulingNetwork.augWorkload; rw [← Finset.sum_sub_distrib]
  let i₀ := P.nextDemandPoint s.lastEmpty
  have hdist_step : P.graph.dist (P.pollingAction s) i₀.1 + 1 = P.graph.dist s.loc i₀.1 := by
    rw [P.pollingAction_def]; exact P.dist_shortestPathNext_add_one hne
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [AugmentedState.switchNext_loc, AugmentedState.switchNext_queue]
  by_cases hcond : P.pollingAction s = i₀.1 ∧ s.queue i₀ = 0
  · rw [s.switchNext_lastEmpty_of_target_zero P hcond]
    by_cases hj : j = i₀; · subst hj; simp [hcond.2]
    · rw [hcond.1]
      have hdist1 : P.graph.dist s.loc i₀.1 = 1 := by
        rw [hcond.1, SimpleGraph.dist_self] at hdist_step; omega
      have hda : P.distAlongCycle i₀.1 i₀ j + 1 = P.distAlongCycle s.loc s.lastEmpty j := by
        rw [P.distAlongCycle_next_eq hj]; unfold SchedulingNetwork.distAlongCycle
        change P.graph.dist i₀.1 i₀.1 + _ + 1 = P.graph.dist s.loc i₀.1 + _
        rw [SimpleGraph.dist_self, hdist1]; omega
      have hdaR : (P.distAlongCycle i₀.1 i₀ j : ℝ) + 1 =
          (P.distAlongCycle s.loc s.lastEmpty j : ℝ) := by exact_mod_cast hda
      rw [show (P.distAlongCycle i₀.1 i₀ j : ℝ) =
        (P.distAlongCycle s.loc s.lastEmpty j : ℝ) - 1 by linarith]; ring
  · rw [s.switchNext_lastEmpty_of_not P hcond]
    have hda : P.distAlongCycle (P.pollingAction s) s.lastEmpty j + 1 =
        P.distAlongCycle s.loc s.lastEmpty j := by
      unfold SchedulingNetwork.distAlongCycle
      change P.graph.dist (P.pollingAction s) i₀.1 + _ + 1 = P.graph.dist s.loc i₀.1 + _; omega
    have hdaR : (P.distAlongCycle (P.pollingAction s) s.lastEmpty j : ℝ) + 1 =
        (P.distAlongCycle s.loc s.lastEmpty j : ℝ) := by exact_mod_cast hda
    rw [show (P.distAlongCycle (P.pollingAction s) s.lastEmpty j : ℝ) =
      (P.distAlongCycle s.loc s.lastEmpty j : ℝ) - 1 by linarith]; ring
lemma SchedulingNetwork.queue_target_pos_of_invariant (P : SchedulingNetwork V)
    {s : AugmentedState P} (hinv : P.pollingInvariant s) (hs_ne : s ≠ P.refAugState)
    (hloc : s.loc = (P.nextDemandPoint s.lastEmpty).1) :
    1 ≤ s.queue (P.nextDemandPoint s.lastEmpty) := by
  rcases (P.pollingInvariant_iff s).mp hinv hloc with hq | hd; · exact hq
  by_contra hlt; apply hs_ne
  have huniq (j : P.DemandPoint) : j = P.firstDemandPoint :=
    P.demandOrderIso.symm.injective (Fin.ext (by
      have := (P.demandOrderIso.symm j).2
      rw [P.firstDemandPoint_def, OrderIso.symm_apply_apply]; dsimp; omega))
  ext
  · rw [hloc, huniq (P.nextDemandPoint s.lastEmpty), SchedulingNetwork.refAugState_loc]
  · rw [huniq s.lastEmpty, SchedulingNetwork.refAugState_lastEmpty]
  · rename_i j; rw [huniq j, ← huniq (P.nextDemandPoint s.lastEmpty)]; simp; omega

/-- Quadratic-linear Foster-Lyapunov function on $\tilde{S}$. -/
noncomputable def SchedulingNetwork.lyapunovInv (P : SchedulingNetwork V) (s : AugmentedState P) :
    ℝ := by classical exact (1 / 2 : ℝ) * (P.augWorkload s) ^ 2 + P.pollingPhi s / P.switchRate +
  if P.pollingInvariant s then 0 else (2 / P.minArrivalRate) * (P.augWorkload s + 1) ^ 2
lemma SchedulingNetwork.lyapunovInv_nonneg (P : SchedulingNetwork V) (s : AugmentedState P) :
    0 ≤ P.lyapunovInv s := by
  classical
  have := P.minArrivalRate_pos; unfold SchedulingNetwork.lyapunovInv
  refine add_nonneg (add_nonneg (by positivity)
    (div_nonneg (P.pollingPhi_nonneg s) P.switchRate_pos.le)) ?_; split_ifs <;> positivity
@[simp] lemma SchedulingNetwork.lyapunovInv_refAugState (P : SchedulingNetwork V) :
    P.lyapunovInv P.refAugState = 0 := by
  classical exact by simp [SchedulingNetwork.lyapunovInv, P.pollingInvariant_refAugState]
lemma SchedulingNetwork.lyapunovInv_le_incrQueue (P : SchedulingNetwork V) (s : AugmentedState P)
    (j : P.DemandPoint) (hj : ¬ P.pollingInvariant s → j ≠ P.nextDemandPoint s.lastEmpty) :
    P.lyapunovInv s ≤ P.lyapunovInv (s.incrQueue P j) := by
  classical
  have hW := P.augWorkload_nonneg s; have hmu := P.mu_pos j
  have htau := P.switchRate_pos; have hmin := P.minArrivalRate_pos
  have hW_inc := P.augWorkload_incrQueue s j
  have hPhi_le : P.pollingPhi s / P.switchRate ≤ P.pollingPhi (s.incrQueue P j) / P.switchRate := by
    rw [P.pollingPhi_incrQueue]; exact div_le_div_of_nonneg_right
      (by linarith [div_nonneg (Nat.cast_nonneg (P.distAlongCycle s.loc s.lastEmpty j)) hmu.le])
      htau.le
  have hW_sq : (1 / 2 : ℝ) * (P.augWorkload s) ^ 2 ≤
      (1 / 2 : ℝ) * (P.augWorkload (s.incrQueue P j)) ^ 2 := by
    rw [hW_inc]; have hp : 0 ≤ 1 / P.mu j := div_nonneg zero_le_one hmu.le; nlinarith
  unfold SchedulingNetwork.lyapunovInv
  by_cases hs : P.pollingInvariant s
  · rw [ite_eq_left hs, ite_eq_left (P.pollingInvariant_incrQueue hs j)]; linarith
  · have hns' : ¬ P.pollingInvariant (s.incrQueue P j) := fun hinv' ↦ hs
      ((P.pollingInvariant_iff s).mpr fun hloc ↦ by
        rcases (P.pollingInvariant_iff _).mp hinv' (by simpa using hloc) with hq' | hd
        · exact Or.inl (by simpa [State.incrQueue_queue_ne P s.toState (hj hs).symm] using hq')
        · exact Or.inr hd)
    rw [ite_eq_right hs, ite_eq_right hns']
    have hp : 0 ≤ 1 / P.mu j := div_nonneg zero_le_one hmu.le
    have hpen : (2 / P.minArrivalRate) * (P.augWorkload s + 1) ^ 2 ≤
        (2 / P.minArrivalRate) * (P.augWorkload (s.incrQueue P j) + 1) ^ 2 := by
      rw [hW_inc]; exact mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg zero_le_two hmin.le)
    linarith

/-- Filtered polling generator under an active arrival set `S_arr`. -/
noncomputable def SchedulingNetwork.filteredPollingGen (P : SchedulingNetwork V)
    (s : AugmentedState P) (S_arr : Finset P.DemandPoint) (g : AugmentedState P → ℝ) : ℝ :=
  (∑ i ∈ S_arr, P.lam i * (g (s.incrQueue P i) - g s)) +
    P.serviceOutTerm s.toState (P.pollingAction s) (fun i ↦ g (s.serviceNext P i) - g s) +
    P.switchOutTerm s.toState (P.pollingAction s) (g (s.switchNext P (P.pollingAction s)) - g s)
lemma SchedulingNetwork.filteredPollingGen_def (P : SchedulingNetwork V) (s : AugmentedState P)
    (S_arr : Finset P.DemandPoint) (g : AugmentedState P → ℝ) :
    P.filteredPollingGen s S_arr g = (∑ i ∈ S_arr, P.lam i * (g (s.incrQueue P i) - g s)) +
      P.serviceOutTerm s.toState (P.pollingAction s) (fun i ↦ g (s.serviceNext P i) - g s) +
      P.switchOutTerm s.toState (P.pollingAction s)
        (g (s.switchNext P (P.pollingAction s)) - g s) := by rfl
lemma SchedulingNetwork.filteredPollingGen_linear (P : SchedulingNetwork V) (s : AugmentedState P)
    (S_arr : Finset P.DemandPoint) (c : ℝ) (g₁ g₂ : AugmentedState P → ℝ) :
    P.filteredPollingGen s S_arr (fun t ↦ c * g₁ t + g₂ t) =
      c * P.filteredPollingGen s S_arr g₁ + P.filteredPollingGen s S_arr g₂ := by
  unfold SchedulingNetwork.filteredPollingGen
  have harr : ∑ i ∈ S_arr, P.lam i * ((c * g₁ (s.incrQueue P i) + g₂ (s.incrQueue P i)) -
      (c * g₁ s + g₂ s)) = c * (∑ i ∈ S_arr, P.lam i * (g₁ (s.incrQueue P i) - g₁ s)) +
      (∑ i ∈ S_arr, P.lam i * (g₂ (s.incrQueue P i) - g₂ s)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hserv : P.serviceOutTerm s.toState (P.pollingAction s) (fun i ↦
      (c * g₁ (s.serviceNext P i) + g₂ (s.serviceNext P i)) - (c * g₁ s + g₂ s)) =
      c * P.serviceOutTerm s.toState (P.pollingAction s) (fun i ↦ g₁ (s.serviceNext P i) - g₁ s) +
      P.serviceOutTerm s.toState (P.pollingAction s) (fun i ↦ g₂ (s.serviceNext P i) - g₂ s) := by
    by_cases hD : s.loc ∈ P.demandPoints
    · by_cases hc : P.pollingAction s = s.loc ∧ 0 < s.queue ⟨s.loc, hD⟩
      · rw [P.serviceOutTerm_of_serve hD hc.1 hc.2, P.serviceOutTerm_of_serve hD hc.1 hc.2,
          P.serviceOutTerm_of_serve hD hc.1 hc.2]; ring
      · by_cases ha : P.pollingAction s = s.loc
        · have hq0 := Nat.eq_zero_of_not_pos fun hp ↦ hc ⟨ha, hp⟩
          rw [P.serviceOutTerm_of_queue_zero _ hD hq0, P.serviceOutTerm_of_queue_zero _ hD hq0,
            P.serviceOutTerm_of_queue_zero _ hD hq0]; ring
        · rw [P.serviceOutTerm_of_ne_loc ha, P.serviceOutTerm_of_ne_loc ha,
            P.serviceOutTerm_of_ne_loc ha]; ring
    · rw [P.serviceOutTerm_of_notMem _ hD, P.serviceOutTerm_of_notMem _ hD,
        P.serviceOutTerm_of_notMem _ hD]; ring
  have hsw : P.switchOutTerm s.toState (P.pollingAction s)
      ((c * g₁ (s.switchNext P (P.pollingAction s)) + g₂ (s.switchNext P (P.pollingAction s))) -
        (c * g₁ s + g₂ s)) =
      c * P.switchOutTerm s.toState (P.pollingAction s)
        (g₁ (s.switchNext P (P.pollingAction s)) - g₁ s) +
      P.switchOutTerm s.toState (P.pollingAction s)
        (g₂ (s.switchNext P (P.pollingAction s)) - g₂ s) := by
    by_cases hadj : P.graph.Adj s.loc (P.pollingAction s)
    · rw [P.switchOutTerm_of_adj hadj, P.switchOutTerm_of_adj hadj, P.switchOutTerm_of_adj hadj]
      ring
    · rw [P.switchOutTerm_of_not_adj hadj, P.switchOutTerm_of_not_adj hadj,
        P.switchOutTerm_of_not_adj hadj]; ring
  rw [harr, hserv, hsw]; ring

/-- Generator bound for `lyapunovInv` under any subset `S_arr` of active arrivals containing the
target demand point whenever its queue is empty (covering $\Psi$ and $\Psi_m$ for $m \ge 1$). -/
lemma SchedulingNetwork.filteredGenerator_lyapunovInv_le (P : SchedulingNetwork V)
    (hρ : P.trafficIntensity < 1) {s : AugmentedState P} (hs_ne : s ≠ P.refAugState)
    (S_arr : Finset P.DemandPoint)
    (hS : s.queue (P.nextDemandPoint s.lastEmpty) = 0 → P.nextDemandPoint s.lastEmpty ∈ S_arr) :
    P.filteredPollingGen s S_arr P.lyapunovInv ≤
      -(1 - P.trafficIntensity) * P.augWorkload s + P.lyapunovConst := by
  classical
  unfold SchedulingNetwork.filteredPollingGen
  let i₀ := P.nextDemandPoint s.lastEmpty; let W := P.augWorkload s
  have hW_nonneg : 0 ≤ W := P.augWorkload_nonneg s
  have htau := P.switchRate_pos; have hmin := P.minArrivalRate_pos
  have h2_nn : 0 ≤ ∑ j : P.DemandPoint, 1 / (2 * P.mu j) :=
    Finset.sum_nonneg fun j _ ↦ by have := P.mu_pos j; positivity
  have h3_nn : 0 ≤ ∑ j : P.DemandPoint, 2 * P.lam j / (P.minArrivalRate * (P.mu j) ^ 2) :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg zero_le_two (P.lam_pos j).le)
      (by have := P.minArrivalRate_pos; have := P.mu_pos j; positivity)
  have h4_nn : 0 ≤ (4 * P.trafficIntensity / P.minArrivalRate + 1) ^ 2 / 4 := by positivity
  have hCarr (j : P.DemandPoint) :
      P.lam j * (((1 / 2 : ℝ) * (P.augWorkload (s.incrQueue P j)) ^ 2 +
        P.pollingPhi (s.incrQueue P j) / P.switchRate) -
        ((1 / 2 : ℝ) * W ^ 2 + P.pollingPhi s / P.switchRate)) ≤
      (P.lam j / P.mu j) * W + arrQuadTerm P j := by
    rw [P.augWorkload_incrQueue, P.pollingPhi_incrQueue]
    have hd_le : (P.distAlongCycle s.loc s.lastEmpty j : ℝ) ≤
        ((P.numDemandPoints + 1) * Fintype.card V : ℝ) := by
      exact_mod_cast P.distAlongCycle_le s.loc s.lastEmpty j
    have hdiv : ((P.distAlongCycle s.loc s.lastEmpty j : ℝ) / P.mu j) / P.switchRate ≤
        ((P.numDemandPoints + 1) * Fintype.card V : ℝ) / (P.switchRate * P.mu j) := by
      rw [div_div, mul_comm (P.mu j) P.switchRate]
      exact div_le_div_of_nonneg_right hd_le (mul_pos htau (P.mu_pos j)).le
    have halg : P.lam j * (((1 / 2 : ℝ) * (W + 1 / P.mu j) ^ 2 +
        (P.pollingPhi s + (P.distAlongCycle s.loc s.lastEmpty j : ℝ) / P.mu j) / P.switchRate) -
        ((1 / 2 : ℝ) * W ^ 2 + P.pollingPhi s / P.switchRate)) =
        (P.lam j / P.mu j) * W + P.lam j * (1 / (2 * (P.mu j) ^ 2)) +
        P.lam j * (((P.distAlongCycle s.loc s.lastEmpty j : ℝ) / P.mu j) / P.switchRate) := by ring
    rw [halg]; unfold arrQuadTerm; linarith [mul_le_mul_of_nonneg_left hdiv (P.lam_pos j).le]
  by_cases hinv : P.pollingInvariant s
  · have harr_le : ∑ i ∈ S_arr, P.lam i * (P.lyapunovInv (s.incrQueue P i) - P.lyapunovInv s) ≤
        P.trafficIntensity * W + ∑ j : P.DemandPoint, arrQuadTerm P j := by
      refine le_trans (Finset.sum_le_univ_sum_of_nonneg (s := S_arr) fun i ↦ mul_nonneg
        (P.lam_pos i).le
        (sub_nonneg.mpr (P.lyapunovInv_le_incrQueue s i fun hn ↦ absurd hinv hn))) ?_
      calc ∑ j : P.DemandPoint, P.lam j * (P.lyapunovInv (s.incrQueue P j) - P.lyapunovInv s)
          ≤ ∑ j : P.DemandPoint, ((P.lam j / P.mu j) * W + arrQuadTerm P j) :=
            Finset.sum_le_sum fun j _ ↦ by
              simpa [SchedulingNetwork.lyapunovInv, ite_eq_left hinv,
                ite_eq_left (P.pollingInvariant_incrQueue hinv j), W] using hCarr j
        _ = P.trafficIntensity * W + ∑ j : P.DemandPoint, arrQuadTerm P j := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.trafficIntensity_def]
    by_cases hloc : s.loc = i₀.1
    · have hqpos := P.queue_target_pos_of_invariant hinv hs_ne hloc
      have ha : P.pollingAction s = s.loc := by simp [SchedulingNetwork.pollingAction_def, i₀, hloc]
      have hnadj : ¬ P.graph.Adj s.loc (P.pollingAction s) := ha ▸ P.graph.loopless.irrefl s.loc
      have hD : s.loc ∈ P.demandPoints := hloc ▸ i₀.2
      have hi_eq : (⟨s.loc, hD⟩ : P.DemandPoint) = i₀ := Subtype.ext hloc
      have hqpos_loc : 0 < s.toState.queue ⟨s.toState.loc, hD⟩ := by
        change 0 < s.queue ⟨s.loc, hD⟩; rwa [hi_eq]
      have hserv_inv : P.pollingInvariant (s.serviceNext P i₀) :=
        hi_eq ▸ P.pollingInvariant_serviceNext hD ha hqpos_loc
      have hserv_eq : P.serviceOutTerm s.toState (P.pollingAction s)
          (fun i ↦ P.lyapunovInv (s.serviceNext P i) - P.lyapunovInv s) =
          -W + 1 / (2 * P.mu i₀) := by
        rw [P.serviceOutTerm_of_serve hD ha hqpos_loc]
        change P.mu ⟨s.loc, hD⟩ *
          (P.lyapunovInv (s.serviceNext P ⟨s.loc, hD⟩) - P.lyapunovInv s) = _
        rw [hi_eq]; unfold SchedulingNetwork.lyapunovInv
        rw [ite_eq_left hserv_inv, ite_eq_left hinv, P.augWorkload_serviceNext s hqpos,
          P.pollingPhi_serviceNext_target s hloc]
        change P.mu i₀ * (((1 / 2 : ℝ) * (W - 1 / P.mu i₀) ^ 2 +
          P.pollingPhi s / P.switchRate + 0) -
          ((1 / 2 : ℝ) * W ^ 2 + P.pollingPhi s / P.switchRate + 0)) = -W + 1 / (2 * P.mu i₀)
        field_simp [(P.mu_pos i₀).ne']; ring
      rw [hserv_eq, P.switchOutTerm_of_not_adj hnadj]
      have hmu_sum : 1 / (2 * P.mu i₀) ≤ ∑ j : P.DemandPoint, 1 / (2 * P.mu j) :=
        Finset.single_le_sum (f := fun j : P.DemandPoint ↦ 1 / (2 * P.mu j))
          (fun j _ ↦ by have := P.mu_pos j; positivity) (Finset.mem_univ i₀)
      unfold SchedulingNetwork.lyapunovConst; linarith
    · have hadj : P.graph.Adj s.loc (P.pollingAction s) := by
        rw [P.pollingAction_def]; exact P.adj_shortestPathNext_of_ne hloc
      have hne_act : P.pollingAction s ≠ s.loc := fun h ↦ P.graph.loopless.irrefl _ (h ▸ hadj)
      have hsw_eq : P.switchOutTerm s.toState (P.pollingAction s)
          (P.lyapunovInv (s.switchNext P (P.pollingAction s)) - P.lyapunovInv s) = -W := by
        rw [P.switchOutTerm_of_adj hadj]; unfold SchedulingNetwork.lyapunovInv
        rw [ite_eq_left (P.pollingInvariant_switchNext s), ite_eq_left hinv,
          P.augWorkload_switchNext, P.pollingPhi_switchNext_pollingAction s hloc]
        change P.switchRate * (((1 / 2 : ℝ) * W ^ 2 + (P.pollingPhi s - W) / P.switchRate + 0) -
          ((1 / 2 : ℝ) * W ^ 2 + P.pollingPhi s / P.switchRate + 0)) = -W
        field_simp [htau.ne']; ring
      rw [P.serviceOutTerm_of_ne_loc hne_act, hsw_eq]; unfold SchedulingNetwork.lyapunovConst
      linarith
  · have hnot : s.loc = i₀.1 ∧ s.queue i₀ = 0 ∧ P.numDemandPoints ≠ 1 := by
      have hinv' := mt (P.pollingInvariant_iff s).mpr hinv; push Not at hinv'
      exact ⟨hinv'.1, Nat.lt_one_iff.mp hinv'.2.1, hinv'.2.2⟩
    have ha : P.pollingAction s = s.loc := by simp [SchedulingNetwork.pollingAction_def, i₀, hnot.1]
    have hnadj : ¬ P.graph.Adj s.loc (P.pollingAction s) := ha ▸ P.graph.loopless.irrefl s.loc
    have hD : s.loc ∈ P.demandPoints := hnot.1 ▸ i₀.2
    have hi_eq : (⟨s.loc, hD⟩ : P.DemandPoint) = i₀ := Subtype.ext hnot.1
    have hq0_loc : s.toState.queue ⟨s.toState.loc, hD⟩ = 0 := by
      change s.queue ⟨s.loc, hD⟩ = 0; rw [hi_eq]; exact hnot.2.1
    rw [P.serviceOutTerm_of_queue_zero _ hD hq0_loc, P.switchOutTerm_of_not_adj hnadj,
      add_zero, add_zero, ← Finset.sum_erase_add _ _ (hS hnot.2.1)]
    have hi₀_inv : P.pollingInvariant (s.incrQueue P i₀) :=
      (P.pollingInvariant_iff _).mpr fun _ ↦ Or.inl (by simp [i₀])
    have hi₀_term : P.lam i₀ * (P.lyapunovInv (s.incrQueue P i₀) - P.lyapunovInv s) ≤
        (P.lam i₀ / P.mu i₀) * W + arrQuadTerm P i₀ - 2 * (W + 1) ^ 2 := by
      have hbase := hCarr i₀
      have hdiv : 1 ≤ P.lam i₀ / P.minArrivalRate :=
        (one_le_div hmin).mpr (P.minArrivalRate_le_lam i₀)
      have hpen : P.lam i₀ * (-(2 / P.minArrivalRate) * (W + 1) ^ 2) ≤ -2 * (W + 1) ^ 2 := by
        rw [show P.lam i₀ * (-(2 / P.minArrivalRate) * (W + 1) ^ 2) =
          -2 * (P.lam i₀ / P.minArrivalRate) * (W + 1) ^ 2 by ring]
        nlinarith [sq_nonneg (W + 1)]
      unfold SchedulingNetwork.lyapunovInv; rw [ite_eq_left hi₀_inv, ite_eq_right hinv]
      change P.lam i₀ * (((1 / 2 : ℝ) * (P.augWorkload (s.incrQueue P i₀)) ^ 2 +
        P.pollingPhi (s.incrQueue P i₀) / P.switchRate + 0) -
        ((1 / 2 : ℝ) * W ^ 2 + P.pollingPhi s / P.switchRate +
          2 / P.minArrivalRate * (W + 1) ^ 2)) ≤ _; linarith
    let penTerm (j : P.DemandPoint) : ℝ :=
      (4 * P.lam j / (P.minArrivalRate * P.mu j)) * (W + 1) +
        2 * P.lam j / (P.minArrivalRate * (P.mu j) ^ 2)
    have herase_le : ∑ j ∈ S_arr.erase i₀,
          P.lam j * (P.lyapunovInv (s.incrQueue P j) - P.lyapunovInv s) ≤
        ∑ j ∈ (Finset.univ : Finset P.DemandPoint).erase i₀,
          ((P.lam j / P.mu j) * W + arrQuadTerm P j + penTerm j) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase i₀ (Finset.subset_univ S_arr)) fun j hj _ ↦ mul_nonneg
          (P.lam_pos j).le (sub_nonneg.mpr
            (P.lyapunovInv_le_incrQueue s j fun _ ↦ Finset.ne_of_mem_erase hj)))
        (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj_ne : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hnj_inv : ¬ P.pollingInvariant (s.incrQueue P j) := fun hinv' ↦ by
        rcases (P.pollingInvariant_iff _).mp hinv' (by simpa using hnot.1) with hq' | hd
        · rw [AugmentedState.incrQueue_lastEmpty, AugmentedState.incrQueue_queue,
            State.incrQueue_queue_ne P s.toState hj_ne, AugmentedState.toState_queue] at hq'
          have hq0_i₀ : s.queue (P.nextDemandPoint s.lastEmpty) = 0 := hnot.2.1; omega
        · exact hnot.2.2 hd
      have hbase := hCarr j
      have hpen_eq : P.lam j * ((2 / P.minArrivalRate) *
          (P.augWorkload (s.incrQueue P j) + 1) ^ 2 -
          (2 / P.minArrivalRate) * (W + 1) ^ 2) = penTerm j := by
        rw [P.augWorkload_incrQueue]; unfold penTerm
        change P.lam j * (2 / P.minArrivalRate * (W + 1 / P.mu j + 1) ^ 2 -
          2 / P.minArrivalRate * (W + 1) ^ 2) = _; field_simp [hmin.ne', (P.mu_pos j).ne']; ring
      unfold SchedulingNetwork.lyapunovInv; rw [ite_eq_right hnj_inv, ite_eq_right hinv]
      change P.lam j * (((1 / 2 : ℝ) * (P.augWorkload (s.incrQueue P j)) ^ 2 +
        P.pollingPhi (s.incrQueue P j) / P.switchRate +
          2 / P.minArrivalRate * (P.augWorkload (s.incrQueue P j) + 1) ^ 2) -
        ((1 / 2 : ℝ) * W ^ 2 + P.pollingPhi s / P.switchRate +
          2 / P.minArrivalRate * (W + 1) ^ 2)) ≤ _; linarith
    rw [Finset.sum_add_distrib] at herase_le
    have hsum_full : (∑ j ∈ (Finset.univ : Finset P.DemandPoint).erase i₀,
          ((P.lam j / P.mu j) * W + arrQuadTerm P j)) +
        ((P.lam i₀ / P.mu i₀) * W + arrQuadTerm P i₀) =
        P.trafficIntensity * W + ∑ j : P.DemandPoint, arrQuadTerm P j := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ i₀), Finset.sum_add_distrib,
        ← Finset.sum_mul, P.trafficIntensity_def]
    have hpen_le : ∑ j ∈ (Finset.univ : Finset P.DemandPoint).erase i₀, penTerm j ≤
        (4 * P.trafficIntensity / P.minArrivalRate) * (W + 1) +
          ∑ j : P.DemandPoint, 2 * P.lam j / (P.minArrivalRate * (P.mu j) ^ 2) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i₀ Finset.univ)
        fun j _ _ ↦ by unfold penTerm; have := P.lam_pos j; have := P.mu_pos j; positivity) ?_
      unfold penTerm; rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [show ∑ j : P.DemandPoint, 4 * P.lam j / (P.minArrivalRate * P.mu j) =
          4 * P.trafficIntensity / P.minArrivalRate by
        rw [P.trafficIntensity_def, mul_comm 4 _, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    let Klin := 4 * P.trafficIntensity / P.minArrivalRate + 1
    have hsq1 : -(W + 1) ^ 2 + Klin * (W + 1) ≤ Klin ^ 2 / 4 := by
      nlinarith [sq_nonneg ((W + 1) - Klin / 2)]
    have hsq2 : -(W + 1) ^ 2 + P.trafficIntensity * W ≤ -(1 - P.trafficIntensity) * W := by
      have := P.trafficIntensity_pos; nlinarith [sq_nonneg W]
    unfold SchedulingNetwork.lyapunovConst; linarith

/-- Canonical next augmented state on a positive-probability trajectory towards $\mathbf{z}$. -/
noncomputable def SchedulingNetwork.goodNext (P : SchedulingNetwork V)
    (s : AugmentedState P) : AugmentedState P := by
  classical exact if s = P.refAugState then P.refAugState
    else if ¬ P.pollingInvariant s then s.incrQueue P (P.nextDemandPoint s.lastEmpty)
    else if s.loc = (P.nextDemandPoint s.lastEmpty).1 then
      s.serviceNext P (P.nextDemandPoint s.lastEmpty) else s.switchNext P (P.pollingAction s)
lemma SchedulingNetwork.goodNext_of_not_invariant (P : SchedulingNetwork V) {s : AugmentedState P}
    (hs : s ≠ P.refAugState) (hinv : ¬ P.pollingInvariant s) :
    P.goodNext s = s.incrQueue P (P.nextDemandPoint s.lastEmpty) := by
  classical exact by unfold SchedulingNetwork.goodNext; rw [ite_eq_right hs, ite_eq_left hinv]
lemma SchedulingNetwork.goodNext_of_serve (P : SchedulingNetwork V) {s : AugmentedState P}
    (hs : s ≠ P.refAugState) (hinv : P.pollingInvariant s)
    (hloc : s.loc = (P.nextDemandPoint s.lastEmpty).1) :
    P.goodNext s = s.serviceNext P (P.nextDemandPoint s.lastEmpty) := by
  classical exact by unfold SchedulingNetwork.goodNext; simp [hs, hinv, hloc]
lemma SchedulingNetwork.goodNext_of_switch (P : SchedulingNetwork V) {s : AugmentedState P}
    (hs : s ≠ P.refAugState) (hinv : P.pollingInvariant s)
    (hloc : s.loc ≠ (P.nextDemandPoint s.lastEmpty).1) :
    P.goodNext s = s.switchNext P (P.pollingAction s) := by
  classical exact by unfold SchedulingNetwork.goodNext; simp [hs, hinv, hloc]
private noncomputable def remEmptyStops (P : SchedulingNetwork V) (w : P.DemandPoint) : ℕ := by
  classical exact if w = P.firstDemandPoint then P.numDemandPoints
    else P.cycleRank w P.firstDemandPoint + 1
private noncomputable def cycleJobSum (P : SchedulingNetwork V) (s : AugmentedState P) : ℕ :=
  ∑ j : P.DemandPoint, s.queue j * P.cycleRank s.lastEmpty j
private lemma cycleJobSum_le (P : SchedulingNetwork V) (s : AugmentedState P) :
    cycleJobSum P s ≤ P.augTotalJobs s * P.numDemandPoints := by
  rw [SchedulingNetwork.augTotalJobs_def, cycleJobSum, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (P.cycleRank_lt _ _).le
private def rankJobCoeff (d J : ℕ) : ℕ := J * (J * d + d + 1)
private lemma rankJobCoeff_mono {d J₁ J₂ : ℕ} (h : J₁ ≤ J₂) :
    rankJobCoeff d J₁ ≤ rankJobCoeff d J₂ :=
  Nat.mul_le_mul h (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right d h) d) 1)

/-- Integer reachability rank strictly decreasing along `goodNext` towards $\mathbf{z}$. -/
noncomputable def SchedulingNetwork.rankToZ (P : SchedulingNetwork V) (s : AugmentedState P) : ℕ :=
  by classical exact if s = P.refAugState then 0
    else if ¬ P.pollingInvariant s then rankJobCoeff P.numDemandPoints (P.augTotalJobs s + 1) *
      (Fintype.card V + 1) + cycleJobSum P s * (Fintype.card V + 1) + 1
    else if P.augTotalJobs s = 0 then remEmptyStops P s.lastEmpty * (Fintype.card V + 1) +
      P.graph.dist s.loc (P.nextDemandPoint s.lastEmpty).1
    else rankJobCoeff P.numDemandPoints (P.augTotalJobs s) * (Fintype.card V + 1) +
      cycleJobSum P s * (Fintype.card V + 1) + P.graph.dist s.loc (P.nextDemandPoint s.lastEmpty).1
@[simp] lemma SchedulingNetwork.rankToZ_refAugState (P : SchedulingNetwork V) :
    P.rankToZ P.refAugState = 0 := by classical exact by simp [SchedulingNetwork.rankToZ]
lemma SchedulingNetwork.one_le_rankToZ_of_ne (P : SchedulingNetwork V) {s : AugmentedState P}
    (hs : s ≠ P.refAugState) : 1 ≤ P.rankToZ s := by
  classical
  unfold SchedulingNetwork.rankToZ; rw [ite_eq_right hs]
  by_cases hinv : ¬ P.pollingInvariant s; · rw [ite_eq_left hinv]; omega
  rw [ite_eq_right hinv]; by_cases hjobs : P.augTotalJobs s = 0
  · rw [ite_eq_left hjobs]
    have : 1 ≤ remEmptyStops P s.lastEmpty := by
      unfold remEmptyStops; split_ifs; exacts [P.numDemandPoints_pos, by omega]
    nlinarith
  · rw [ite_eq_right hjobs]; unfold rankJobCoeff
    have := Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hjobs)
      (by omega : 0 < P.augTotalJobs s * P.numDemandPoints + P.numDemandPoints + 1))
      (by omega : 0 < Fintype.card V + 1); omega
lemma SchedulingNetwork.rankToZ_le_of_totalJobs_le (P : SchedulingNetwork V) (s : AugmentedState P)
    {M : ℕ} (hM : P.augTotalJobs s ≤ M) : P.rankToZ s ≤
      (M + 1) * ((M + 1) * P.numDemandPoints + 2 * P.numDemandPoints + 2) *
        (Fintype.card V + 1) + 1 := by
  classical
  have hd_le := P.graph_dist_le_card s.loc (P.nextDemandPoint s.lastEmpty).1
  have hc_le := (cycleJobSum_le P s).trans (Nat.mul_le_mul_right _ hM)
  have hJ1 : rankJobCoeff P.numDemandPoints (P.augTotalJobs s + 1) ≤
      (M + 1) * ((M + 1) * P.numDemandPoints + P.numDemandPoints + 1) :=
    rankJobCoeff_mono (Nat.succ_le_succ hM)
  have hJ0 := rankJobCoeff_mono (d := P.numDemandPoints) (Nat.le_succ (P.augTotalJobs s))
  unfold SchedulingNetwork.rankToZ
  by_cases hz : s = P.refAugState; · rw [ite_eq_left hz]; omega
  rw [ite_eq_right hz]; by_cases hinv : ¬ P.pollingInvariant s; · rw [ite_eq_left hinv]; nlinarith
  rw [ite_eq_right hinv]; by_cases hjobs : P.augTotalJobs s = 0
  · rw [ite_eq_left hjobs]
    have : remEmptyStops P s.lastEmpty ≤ P.numDemandPoints := by
      unfold remEmptyStops; split_ifs; exacts [le_rfl, P.cycleRank_lt _ _]
    nlinarith
  · rw [ite_eq_right hjobs]; nlinarith
lemma SchedulingNetwork.rankToZ_goodNext_lt (P : SchedulingNetwork V) {s : AugmentedState P}
    (hs : s ≠ P.refAugState) : P.rankToZ (P.goodNext s) < P.rankToZ s := by
  classical
  let i₀ := P.nextDemandPoint s.lastEmpty; have hd_pos := P.numDemandPoints_pos
  have hrem_le (w) : remEmptyStops P w ≤ P.numDemandPoints := by
    unfold remEmptyStops; split_ifs; exacts [le_rfl, P.cycleRank_lt _ _]
  by_cases hinv : ¬ P.pollingInvariant s
  · rw [P.goodNext_of_not_invariant hs hinv]
    have hnot : s.loc = i₀.1 ∧ s.queue i₀ = 0 ∧ P.numDemandPoints ≠ 1 := by
      have h' := mt (P.pollingInvariant_iff s).mpr hinv; push Not at h'
      exact ⟨h'.1, Nat.lt_one_iff.mp h'.2.1, h'.2.2⟩
    let t := s.incrQueue P i₀
    have ht_inv : P.pollingInvariant t :=
      (P.pollingInvariant_iff _).mpr fun _ ↦ Or.inl (by simp [t, i₀])
    have hr : ∑ j ∈ Finset.univ.erase i₀, t.queue j = ∑ j ∈ Finset.univ.erase i₀, s.queue j :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [t, State.incrQueue_queue_ne P s.toState (Finset.ne_of_mem_erase hj)]
    have ht_jobs : P.augTotalJobs t = P.augTotalJobs s + 1 := by
      rw [P.augTotalJobs_def, P.augTotalJobs_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
        ← Finset.sum_erase_add (f := s.queue) _ (Finset.mem_univ i₀), hr]
      simp only [t, AugmentedState.incrQueue_queue, State.incrQueue_queue_same,
        AugmentedState.toState_queue]; omega
    have ht_ne : t ≠ P.refAugState := fun heq ↦ by
      have hq := congr_fun (congr_arg AugmentedState.queue heq) i₀; simp [t] at hq
    have ht_cyc : cycleJobSum P t = cycleJobSum P s := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j = i₀; · subst hj; simp [t, i₀]
      · rw [AugmentedState.incrQueue_queue, State.incrQueue_queue_ne P s.toState hj,
          AugmentedState.toState_queue, AugmentedState.incrQueue_lastEmpty]
    change P.rankToZ t < P.rankToZ s; unfold SchedulingNetwork.rankToZ
    rw [ite_eq_right ht_ne, ite_eq_right (not_not.mpr ht_inv), ite_eq_right (by omega),
      ite_eq_right hs, ite_eq_left hinv, ht_jobs, ht_cyc,
      show P.graph.dist t.loc (P.nextDemandPoint t.lastEmpty).1 = 0 by simp [t, i₀, hnot.1]]; omega
  · have hs_inv : P.pollingInvariant s := not_not.mp hinv
    by_cases hloc : s.loc = i₀.1
    · rw [P.goodNext_of_serve hs hs_inv hloc]
      have hqpos : 1 ≤ s.queue i₀ := P.queue_target_pos_of_invariant hs_inv hs hloc
      let t := s.serviceNext P i₀; have hD : s.loc ∈ P.demandPoints := hloc ▸ i₀.2
      have hi_eq : (⟨s.loc, hD⟩ : P.DemandPoint) = i₀ := Subtype.ext hloc
      have ht_inv : P.pollingInvariant t := by
        dsimp [t]; rw [← hi_eq]; exact P.pollingInvariant_serviceNext hD
          (by simp [SchedulingNetwork.pollingAction_def, i₀, hloc]) (by rw [hi_eq]; exact hqpos)
      have hr : ∑ j ∈ Finset.univ.erase i₀, t.queue j = ∑ j ∈ Finset.univ.erase i₀, s.queue j :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [t, State.decrQueue_queue_ne P s.toState (Finset.ne_of_mem_erase hj)]
      have ht_jobs : P.augTotalJobs t + 1 = P.augTotalJobs s := by
        rw [P.augTotalJobs_def, P.augTotalJobs_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
          ← Finset.sum_erase_add (f := s.queue) _ (Finset.mem_univ i₀), hr]
        simp only [t, AugmentedState.serviceNext_queue, State.decrQueue_queue_same,
          AugmentedState.toState_queue]
        have : 1 ≤ s.queue (P.nextDemandPoint s.lastEmpty) := hqpos; omega
      by_cases ht_eq : t = P.refAugState
      · change P.rankToZ t < P.rankToZ s; rw [ht_eq, P.rankToZ_refAugState]
        exact P.one_le_rankToZ_of_ne hs
      · change P.rankToZ t < P.rankToZ s; unfold SchedulingNetwork.rankToZ
        rw [ite_eq_right ht_eq, ite_eq_right (not_not.mpr ht_inv), ite_eq_right hs,
          ite_eq_right hinv, ite_eq_right (show P.augTotalJobs s ≠ 0 by omega)]
        have hd_t := P.graph_dist_le_card t.loc (P.nextDemandPoint t.lastEmpty).1
        by_cases htj : P.augTotalJobs t = 0
        · rw [ite_eq_left htj, show P.augTotalJobs s = 1 by omega]
          have := hrem_le t.lastEmpty; unfold rankJobCoeff; nlinarith
        · rw [ite_eq_right htj, ← ht_jobs]; have := cycleJobSum_le P t; unfold rankJobCoeff
          nlinarith
    · rw [P.goodNext_of_switch hs hs_inv hloc]
      let a := P.pollingAction s; let t := s.switchNext P a
      have ht_inv : P.pollingInvariant t := P.pollingInvariant_switchNext s
      have ht_jobs : P.augTotalJobs t = P.augTotalJobs s := by
        simp [SchedulingNetwork.augTotalJobs_def, t]
      have hdist_step : P.graph.dist a i₀.1 + 1 = P.graph.dist s.loc i₀.1 := by
        dsimp [a]; rw [P.pollingAction_def]; exact P.dist_shortestPathNext_add_one hloc
      by_cases ht_eq : t = P.refAugState
      · change P.rankToZ t < P.rankToZ s; rw [ht_eq, P.rankToZ_refAugState]
        exact P.one_le_rankToZ_of_ne hs
      · change P.rankToZ t < P.rankToZ s; unfold SchedulingNetwork.rankToZ
        rw [ite_eq_right ht_eq, ite_eq_right (not_not.mpr ht_inv), ite_eq_right hs,
          ite_eq_right hinv, ht_jobs]
        have hd_t := P.graph_dist_le_card t.loc (P.nextDemandPoint t.lastEmpty).1
        by_cases hJ0 : P.augTotalJobs s = 0
        · rw [ite_eq_left hJ0, ite_eq_left hJ0]
          by_cases hcond : a = i₀.1 ∧ s.queue i₀ = 0
          · have hlast : t.lastEmpty = i₀ := s.switchNext_lastEmpty_of_target_zero P hcond
            have hi₀_ne_z : i₀ ≠ P.firstDemandPoint := fun hz ↦ ht_eq (by
              ext; exacts [by simp [t, hcond.1, hz], by simp [hlast, hz], by
                rename_i j; rw [P.augTotalJobs_def] at hJ0
                simpa [t] using Nat.eq_zero_of_le_zero ((Finset.single_le_sum
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hJ0.le)])
            have hrem_dec : remEmptyStops P i₀ + 1 ≤ remEmptyStops P s.lastEmpty := by
              unfold remEmptyStops; rw [ite_eq_right hi₀_ne_z]
              by_cases hw_z : s.lastEmpty = P.firstDemandPoint
              · rw [ite_eq_left hw_z]
                have hd_ne1 : P.numDemandPoints ≠ 1 := fun hd1 ↦
                  hi₀_ne_z (hw_z ▸ (P.nextDemandPoint_eq_self_iff _).mpr hd1)
                have h1 := P.cycleRank_of_ne_next (w := P.firstDemandPoint) fun heq ↦
                  hi₀_ne_z (by dsimp [i₀]; rw [hw_z]; exact heq.symm)
                have h0 := P.cycleRank_first_self hd_ne1; dsimp [i₀] at *; rw [hw_z] at *; omega
              · rw [ite_eq_right hw_z, P.cycleRank_of_ne_next hi₀_ne_z.symm]
            rw [hlast] at hd_t ⊢; nlinarith
          · rw [s.switchNext_lastEmpty_of_not P hcond, s.switchNext_loc P a]
            dsimp [i₀] at hdist_step ⊢; omega
        · rw [ite_eq_right hJ0, ite_eq_right hJ0]
          by_cases hcond : a = i₀.1 ∧ s.queue i₀ = 0
          · have hlast : t.lastEmpty = i₀ := s.switchNext_lastEmpty_of_target_zero P hcond
            have hcyc_dec : cycleJobSum P t + P.augTotalJobs s = cycleJobSum P s := by
              rw [P.augTotalJobs_def]; unfold cycleJobSum; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [congr_fun (s.switchNext_queue P a) j, hlast]
              by_cases hj : j = i₀; · subst hj; simp [hcond.2]
              · rw [P.cycleRank_of_ne_next hj]; ring
            have : 1 ≤ P.augTotalJobs s := Nat.pos_of_ne_zero hJ0; rw [hlast] at hd_t ⊢; nlinarith
          · have hlast : t.lastEmpty = s.lastEmpty := s.switchNext_lastEmpty_of_not P hcond
            have hcyc_eq : cycleJobSum P t = cycleJobSum P s := by
              unfold cycleJobSum; simp [t, hlast]
            rw [hcyc_eq, hlast, s.switchNext_loc P a]; dsimp [i₀] at hdist_step ⊢; omega
end PollingDriftLinear
end Papers.arxiv_2509_06578
