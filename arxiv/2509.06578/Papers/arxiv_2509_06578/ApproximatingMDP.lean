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

public import Papers.arxiv_2509_06578.PollingDrift

/-!
# Polling Superharmonic Potential and Finite-Buffer Approximating MDPs $\Psi_m$

Global superharmonic potential $V_{\mathrm{full}}$ under $\rho < 1$, finite-buffer approximating
MDPs $\Psi_m$ on $\tilde{S}_m$, structural Properties 1–4 (`stab_prop1`–`stab_prop4`, Eqs. 17–20),
and discounted Bellman optimality for $V_{m,\alpha}$ (`arXiv:2509.06578`, Appendix A).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open SimpleGraph

section SuperharmonicPotential
variable {V : Type*} [Fintype V] [LinearOrder V]

private noncomputable def lyapunovScale (P : SchedulingNetwork V) : ℝ :=
  (P.maxCostMu + 1) / ((1 - P.trafficIntensity) * P.uniformizationStep)
private noncomputable def workloadRadius (P : SchedulingNetwork V) : ℝ :=
  lyapunovScale P * P.uniformizationStep * P.lyapunovConst + 1
private noncomputable def ballRankBound (P : SchedulingNetwork V) : ℕ :=
  (Nat.ceil (P.maxMu * workloadRadius P) + 1) * ((Nat.ceil (P.maxMu * workloadRadius P) + 1) *
    P.numDemandPoints + 2 * P.numDemandPoints + 2) * (Fintype.card V + 1) + 1
private noncomputable def ballNum (P : SchedulingNetwork V) : ℝ :=
  lyapunovScale P * P.uniformizationStep * P.lyapunovConst + P.maxCostMu * workloadRadius P + 1
private noncomputable def ballPotentialScale (P : SchedulingNetwork V) : ℝ :=
  ballNum P / (P.minStepProb / 2) ^ ballRankBound P
omit [LinearOrder V] in
private lemma scale_bounds_pos (P : SchedulingNetwork V) (hρ : P.trafficIntensity < 1) :
    0 < lyapunovScale P ∧ 0 < workloadRadius P ∧ 0 < ballNum P ∧ 0 < ballPotentialScale P := by
  have hcmax := P.maxCostMu_pos; have := P.lyapunovConst_pos
  have := P.uniformizationStep_pos; have := P.minStepProb_pos
  have hKL : 0 < lyapunovScale P :=
    div_pos (by linarith) (mul_pos (by linarith) P.uniformizationStep_pos)
  have hB : 0 < workloadRadius P := by unfold workloadRadius; positivity
  have hN : 0 < ballNum P := by unfold ballNum; positivity
  refine ⟨hKL, hB, hN, ?_⟩; unfold ballPotentialScale; positivity
private noncomputable def ballPotential (P : SchedulingNetwork V) (s : AugmentedState P) : ℝ :=
  if P.rankToZ s ≤ ballRankBound P then
    ballPotentialScale P * (1 - (P.minStepProb / 2) ^ P.rankToZ s) else ballPotentialScale P

/-- Global nonnegative superharmonic bound $V_{\mathrm{full}}(\tilde{\mathbf{x}})$ for exhaustive
polling under $\rho < 1$. -/
noncomputable def SchedulingNetwork.pollingSuperharmonic (P : SchedulingNetwork V)
    (s : AugmentedState P) : ℝ := lyapunovScale P * P.lyapunovInv s + ballPotential P s

lemma SchedulingNetwork.pollingSuperharmonic_nonneg (P : SchedulingNetwork V)
    (hρ : P.trafficIntensity < 1) (s : AugmentedState P) : 0 ≤ P.pollingSuperharmonic s := by
  obtain ⟨hKL, _, _, hM0⟩ := scale_bounds_pos P hρ
  have hp0 := P.minStepProb_pos; have hp1 := P.minStepProb_lt_one
  unfold SchedulingNetwork.pollingSuperharmonic ballPotential
  refine add_nonneg (mul_nonneg hKL.le (P.lyapunovInv_nonneg s)) ?_; split_ifs
  · have hpow : (P.minStepProb / 2) ^ P.rankToZ s ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    exact mul_nonneg hM0.le (by linarith)
  · exact hM0.le
@[simp] lemma SchedulingNetwork.pollingSuperharmonic_refAugState (P : SchedulingNetwork V) :
    P.pollingSuperharmonic P.refAugState = 0 := by
  unfold SchedulingNetwork.pollingSuperharmonic ballPotential; simp

private lemma filteredPollingGen_le_goodNext_save (P : SchedulingNetwork V) {s : AugmentedState P}
    (hs_ne : s ≠ P.refAugState) (S_arr : Finset P.DemandPoint)
    (hS : s.queue (P.nextDemandPoint s.lastEmpty) = 0 → P.nextDemandPoint s.lastEmpty ∈ S_arr)
    {U : AugmentedState P → ℝ} {M₀ : ℝ} (hU : ∀ t, U t ≤ M₀) : P.uniformizationStep *
      P.filteredPollingGen s S_arr U ≤ (M₀ - U s) - P.minStepProb * (M₀ - U (P.goodNext s)) := by
  classical
  rw [P.filteredPollingGen_def]; have hgap : ∀ t, 0 ≤ M₀ - U t := fun t ↦ sub_nonneg.mpr (hU t)
  have harr_eq : ∑ i ∈ S_arr, P.lam i * (U (s.incrQueue P i) - U s) ≤
      P.totalArrivalRate * (M₀ - U s) - ∑ i ∈ S_arr, P.lam i * (M₀ - U (s.incrQueue P i)) := by
    have h1 : ∑ i ∈ S_arr, P.lam i * (U (s.incrQueue P i) - U s) = (∑ i ∈ S_arr, P.lam i) *
        (M₀ - U s) - ∑ i ∈ S_arr, P.lam i * (M₀ - U (s.incrQueue P i)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ i ∈ S_arr, P.lam i ≤ P.totalArrivalRate := by
      rw [P.totalArrivalRate_def]; exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ (P.lam_pos i).le
    linarith [mul_le_mul_of_nonneg_right h2 (hgap s)]
  have hserv : P.serviceOutTerm s.toState (P.pollingAction s) (fun i ↦ U (s.serviceNext P i) - U s)
      = P.serviceOutTerm s.toState (P.pollingAction s) (fun _ ↦ 1) * (M₀ - U s) -
          P.serviceOutTerm s.toState (P.pollingAction s) (fun i ↦ M₀ - U (s.serviceNext P i)) ∧
      0 ≤ P.serviceOutTerm s.toState (P.pollingAction s) (fun i ↦ M₀ - U (s.serviceNext P i)) := by
    by_cases hD : s.toState.loc ∈ P.demandPoints
    · by_cases hc : P.pollingAction s = s.toState.loc ∧ 0 < s.toState.queue ⟨s.toState.loc, hD⟩
      · rw [P.serviceOutTerm_of_serve hD hc.1 hc.2, P.serviceOutTerm_of_serve hD hc.1 hc.2,
          P.serviceOutTerm_of_serve hD hc.1 hc.2]
        exact ⟨by ring, mul_nonneg (P.mu_pos _).le (hgap _)⟩
      · by_cases ha : P.pollingAction s = s.toState.loc
        · have hq0 := Nat.eq_zero_of_not_pos fun hp ↦ hc ⟨ha, hp⟩
          rw [P.serviceOutTerm_of_queue_zero _ hD hq0, P.serviceOutTerm_of_queue_zero _ hD hq0,
            P.serviceOutTerm_of_queue_zero _ hD hq0]; exact ⟨by ring, le_rfl⟩
        · rw [P.serviceOutTerm_of_ne_loc ha, P.serviceOutTerm_of_ne_loc ha,
            P.serviceOutTerm_of_ne_loc ha]; exact ⟨by ring, le_rfl⟩
    · rw [P.serviceOutTerm_of_notMem _ hD, P.serviceOutTerm_of_notMem _ hD,
        P.serviceOutTerm_of_notMem _ hD]; exact ⟨by ring, le_rfl⟩
  have hsw : P.switchOutTerm s.toState (P.pollingAction s)
        (U (s.switchNext P (P.pollingAction s)) - U s) =
      P.switchOutTerm s.toState (P.pollingAction s) 1 * (M₀ - U s) - P.switchOutTerm s.toState
        (P.pollingAction s) (M₀ - U (s.switchNext P (P.pollingAction s))) ∧
      0 ≤ P.switchOutTerm s.toState (P.pollingAction s)
        (M₀ - U (s.switchNext P (P.pollingAction s))) := by
    by_cases hadj : P.graph.Adj s.toState.loc (P.pollingAction s)
    · rw [P.switchOutTerm_of_adj hadj, P.switchOutTerm_of_adj hadj, P.switchOutTerm_of_adj hadj]
      exact ⟨by ring, mul_nonneg P.switchRate_pos.le (hgap _)⟩
    · rw [P.switchOutTerm_of_not_adj hadj, P.switchOutTerm_of_not_adj hadj,
        P.switchOutTerm_of_not_adj hadj]; exact ⟨by ring, le_rfl⟩
  have harr_nn : 0 ≤ ∑ i ∈ S_arr, P.lam i * (M₀ - U (s.incrQueue P i)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.lam_pos i).le (hgap _)
  have hsave : P.minTransRate * (M₀ - U (P.goodNext s)) ≤
      (∑ i ∈ S_arr, P.lam i * (M₀ - U (s.incrQueue P i))) +
      P.serviceOutTerm s.toState (P.pollingAction s) (fun i ↦ M₀ - U (s.serviceNext P i)) +
      P.switchOutTerm s.toState (P.pollingAction s)
        (M₀ - U (s.switchNext P (P.pollingAction s))) := by
    let i₀ := P.nextDemandPoint s.lastEmpty
    by_cases hinv : ¬ P.pollingInvariant s
    · rw [P.goodNext_of_not_invariant hs_ne hinv]
      have hq0 : s.queue i₀ = 0 := by
        have h' := mt (P.pollingInvariant_iff s).mpr hinv; push Not at h'
        exact Nat.lt_one_iff.mp h'.2.1
      have hr : P.minTransRate ≤ P.lam i₀ := by
        rw [P.minTransRate_def]; exact (min_le_left _ _).trans (P.minArrivalRate_le_lam i₀)
      linarith [Finset.single_le_sum (fun j _ ↦ mul_nonneg (P.lam_pos j).le
        (hgap (s.incrQueue P j))) (hS hq0), mul_le_mul_of_nonneg_right hr (hgap (s.incrQueue P i₀))]
    · have hs_inv : P.pollingInvariant s := not_not.mp hinv
      by_cases hloc : s.loc = i₀.1
      · rw [P.goodNext_of_serve hs_ne hs_inv hloc]
        have hD : s.loc ∈ P.demandPoints := hloc ▸ i₀.2
        have hi_eq : (⟨s.loc, hD⟩ : P.DemandPoint) = i₀ := Subtype.ext hloc
        have ha : P.pollingAction s = s.loc := by
          simp [SchedulingNetwork.pollingAction_def, i₀, hloc]
        have hqpos : 0 < s.toState.queue ⟨s.toState.loc, hD⟩ := by
          change 0 < s.queue ⟨s.loc, hD⟩; rw [hi_eq]
          exact P.queue_target_pos_of_invariant hs_inv hs_ne hloc
        have hr : P.minTransRate ≤ P.mu i₀ := by
          rw [P.minTransRate_def]; exact (min_le_right _ _).trans
            ((min_le_left _ _).trans (Finset.inf'_le P.mu (Finset.mem_univ i₀)))
        rw [P.serviceOutTerm_of_serve hD ha hqpos]
        change _ ≤ _ + P.mu ⟨s.loc, hD⟩ * (M₀ - U (s.serviceNext P ⟨s.loc, hD⟩)) + _
        rw [hi_eq]; linarith [mul_le_mul_of_nonneg_right hr (hgap (s.serviceNext P i₀))]
      · rw [P.goodNext_of_switch hs_ne hs_inv hloc, P.switchOutTerm_of_adj
          (by rw [P.pollingAction_def]; exact P.adj_shortestPathNext_of_ne hloc)]
        have hr : P.minTransRate ≤ P.switchRate := by
          rw [P.minTransRate_def]; exact (min_le_right _ _).trans (min_le_right _ _)
        linarith [mul_le_mul_of_nonneg_right hr (hgap (s.switchNext P (P.pollingAction s)))]
  have hgen : (∑ i ∈ S_arr, P.lam i * (U (s.incrQueue P i) - U s)) +
      P.serviceOutTerm s.toState (P.pollingAction s) (fun i ↦ U (s.serviceNext P i) - U s) +
      P.switchOutTerm s.toState (P.pollingAction s)
        (U (s.switchNext P (P.pollingAction s)) - U s) ≤
      P.totalOutRate s.toState (P.pollingAction s) * (M₀ - U s) -
        P.minTransRate * (M₀ - U (P.goodNext s)) := by
    rw [P.totalOutRate_def]; linarith [hserv.1, hserv.2, hsw.1, hsw.2]
  have hmul := mul_le_mul_of_nonneg_left hgen P.uniformizationStep_pos.le
  have hq_le1 : P.uniformizationStep * P.totalOutRate s.toState (P.pollingAction s) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (P.totalOutRate_le s.toState (P.pollingAction s))
      P.uniformizationStep_pos.le; rw [P.rate_sum_mul_uniformizationStep] at this; linarith
  rw [P.minStepProb_def]; nlinarith [hgap s]

/-- Superharmonic generator inequality for `pollingSuperharmonic` under any active arrival subset
`S_arr` containing empty target queues (covering $\Psi$ and $\Psi_m$ for $m \ge 1$). -/
theorem SchedulingNetwork.filteredGenerator_pollingSuperharmonic_le (P : SchedulingNetwork V)
    (hρ : P.trafficIntensity < 1) {s : AugmentedState P} (hs_ne : s ≠ P.refAugState)
    (S_arr : Finset P.DemandPoint)
    (hS : s.queue (P.nextDemandPoint s.lastEmpty) = 0 → P.nextDemandPoint s.lastEmpty ∈ S_arr) :
    P.holdingCostFn s.toState + P.pollingSuperharmonic s +
      P.uniformizationStep * P.filteredPollingGen s S_arr P.pollingSuperharmonic ≤
      P.pollingSuperharmonic s := by
  have hcmax := P.maxCostMu_pos; obtain ⟨hKL_pos, hB, hN, hM₀⟩ := scale_bounds_pos P hρ
  have hp0 := P.minStepProb_pos; have hp1 := P.minStepProb_lt_one; let M₀ := ballPotentialScale P
  have hU_le : ∀ t : AugmentedState P, ballPotential P t ≤ M₀ := fun t ↦ by
    dsimp [M₀]; unfold ballPotential; split_ifs
    · have : 0 ≤ (P.minStepProb / 2) ^ P.rankToZ t := by positivity
      nlinarith
    · exact le_rfl
  have hU_save := filteredPollingGen_le_goodNext_save P hs_ne S_arr hS hU_le
  have hL := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (P.filteredGenerator_lyapunovInv_le hρ hs_ne S_arr hS) P.uniformizationStep_pos.le) hKL_pos.le
  rw [show P.uniformizationStep * P.filteredPollingGen s S_arr P.pollingSuperharmonic =
      lyapunovScale P * (P.uniformizationStep * P.filteredPollingGen s S_arr P.lyapunovInv) +
      P.uniformizationStep * P.filteredPollingGen s S_arr (ballPotential P) by
    change P.uniformizationStep * P.filteredPollingGen s S_arr
      (fun t ↦ lyapunovScale P * P.lyapunovInv t + ballPotential P t) = _
    rw [P.filteredPollingGen_linear]; ring]
  have hKL_cancel : lyapunovScale P * P.uniformizationStep * (1 - P.trafficIntensity) =
      P.maxCostMu + 1 := by
    unfold lyapunovScale
    field_simp [(by linarith : 1 - P.trafficIntensity ≠ 0), P.uniformizationStep_pos.ne']
  have hf_le := P.holdingCostFn_le_maxCostMu_mul_workload s; have hW_nn := P.augWorkload_nonneg s
  have hU_cases : P.uniformizationStep * P.filteredPollingGen s S_arr (ballPotential P) ≤
      if P.rankToZ s ≤ ballRankBound P then -ballNum P else 0 := by
    by_cases hH : P.rankToZ s ≤ ballRankBound P
    · rw [ite_eq_left hH]; let k := P.rankToZ s
      have hk_pos : 1 ≤ k := P.one_le_rankToZ_of_ne hs_ne
      have hgood_lt : P.rankToZ (P.goodNext s) ≤ k - 1 := by
        have := P.rankToZ_goodNext_lt hs_ne; dsimp [k] at *; omega
      have hgood_le_H : P.rankToZ (P.goodNext s) ≤ ballRankBound P :=
        hgood_lt.trans ((Nat.sub_le k 1).trans hH)
      have hgap : M₀ - ballPotential P s = M₀ * (P.minStepProb / 2) ^ k := by
        dsimp [M₀, k]; unfold ballPotential; rw [ite_eq_left hH]; ring
      have hgood_gap : M₀ * (P.minStepProb / 2) ^ (k - 1) ≤
          M₀ - ballPotential P (P.goodNext s) := by
        rw [show M₀ - ballPotential P (P.goodNext s) =
            M₀ * (P.minStepProb / 2) ^ P.rankToZ (P.goodNext s) by
          dsimp [M₀]; unfold ballPotential; rw [ite_eq_left hgood_le_H]; ring]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by linarith) (by linarith) hgood_lt) hM₀.le
      have hpow_split : (P.minStepProb / 2) ^ k =
          (P.minStepProb / 2) * (P.minStepProb / 2) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hpow_H : (P.minStepProb / 2) ^ ballRankBound P ≤ (P.minStepProb / 2) ^ k :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hH
      have hM₀_cancel : M₀ * (P.minStepProb / 2) ^ ballRankBound P = ballNum P := by
        dsimp [M₀]; unfold ballPotentialScale; exact div_mul_cancel₀ _ (pow_ne_zero _ (by linarith))
      rw [hgap] at hU_save; nlinarith [mul_le_mul_of_nonneg_left hgood_gap hp0.le, hpow_split]
    · rw [ite_eq_right hH]
      have hUs : ballPotential P s = M₀ := by dsimp [M₀]; unfold ballPotential; rw [ite_eq_right hH]
      rw [hUs] at hU_save; nlinarith [sub_nonneg.mpr (hU_le (P.goodNext s))]
  by_cases hW : P.augWorkload s ≤ workloadRadius P
  · have hjobs_le : P.augTotalJobs s ≤ Nat.ceil (P.maxMu * workloadRadius P) := by
      by_cases hJ : P.augTotalJobs s = 0; · rw [hJ]; exact Nat.zero_le _
      have hJ_pos : (0 : ℝ) < P.augTotalJobs s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ)
      have h1 := P.augTotalJobs_le_maxMu_mul_workload s
      exact (Nat.cast_le (α := ℝ)).mp
        ((h1.trans (mul_le_mul_of_nonneg_left hW (by nlinarith))).trans (Nat.le_ceil _))
    have hH : P.rankToZ s ≤ ballRankBound P := P.rankToZ_le_of_totalJobs_le s hjobs_le
    rw [ite_eq_left hH] at hU_cases; unfold ballNum at hU_cases
    nlinarith [hf_le.trans (mul_le_mul_of_nonneg_left hW hcmax.le), hKL_cancel]
  · push Not at hW
    have hU_nonpos : (if P.rankToZ s ≤ ballRankBound P then -ballNum P else 0) ≤ 0 := by
      split_ifs; exacts [by linarith, le_rfl]
    unfold workloadRadius at hW; nlinarith [hKL_cancel]

/-- One-step superharmonic inequality $f(\tilde{\mathbf{x}}) + (\mathcal{P}_{\theta^{[P]}}
V_{\mathrm{full}})(\tilde{\mathbf{x}}) \le V_{\mathrm{full}}(\tilde{\mathbf{x}})$ for
$\tilde{\mathbf{x}} \neq \mathbf{z}$. -/
theorem SchedulingNetwork.augStepExpect_pollingSuperharmonic_le (P : SchedulingNetwork V)
    (hρ : P.trafficIntensity < 1) {s : AugmentedState P} (hs_ne : s ≠ P.refAugState) :
    P.holdingCostFn s.toState +
      P.augStepExpect s (P.pollingAction s) P.pollingSuperharmonic ≤ P.pollingSuperharmonic s := by
  rw [P.augStepExpect_eq]; simpa [SchedulingNetwork.filteredPollingGen_def, add_assoc] using
    P.filteredGenerator_pollingSuperharmonic_le hρ hs_ne Finset.univ (fun _ ↦ Finset.mem_univ _)
end SuperharmonicPotential

/-- Finite-buffer state space $\tilde{S}_m$ of the $m$-th approximating MDP $\Psi_m$. -/
@[ext] structure TruncAugState {V : Type*} [Fintype V] (P : SchedulingNetwork V) (m : ℕ) where
  /-- Underlying augmented state $\tilde{\mathbf{x}} \in \tilde{S}$. -/
  toAug : AugmentedState P
  /-- Capacity bound $x_i \le m$ for every demand point $i \in D$. -/
  queue_le : ∀ i : P.DemandPoint, toAug.queue i ≤ m

section TruncatedMDPBasic
variable {V : Type*} [Fintype V]

/-- Finite-product equivalence for `TruncAugState P m`. -/
def TruncAugState.equivFin {P : SchedulingNetwork V} {m : ℕ} :
    TruncAugState P m ≃ V × P.DemandPoint × (P.DemandPoint → Fin (m + 1)) where
  toFun s := (s.toAug.loc, s.toAug.lastEmpty,
    fun i ↦ ⟨s.toAug.queue i, Nat.lt_succ_of_le (s.queue_le i)⟩)
  invFun p := ⟨⟨p.1, p.2.1, fun i ↦ (p.2.2 i).1⟩, fun i ↦ Nat.le_of_lt_succ (p.2.2 i).2⟩
  left_inv s := by ext <;> rfl
  right_inv p := by ext <;> rfl
noncomputable instance instFintypeTruncAugState (P : SchedulingNetwork V) (m : ℕ) :
    Fintype (TruncAugState P m) := by classical exact Fintype.ofEquiv _ TruncAugState.equivFin.symm

/-- Clamping projection $\tilde{S} \to \tilde{S}_m$ truncating every queue at capacity $m$. -/
@[expose] def AugmentedState.clamp {P : SchedulingNetwork V} (s : AugmentedState P) (m : ℕ) :
    TruncAugState P m := ⟨⟨s.loc, s.lastEmpty, fun i ↦ min (s.queue i) m⟩, fun _ ↦ min_le_right _ _⟩
@[simp] lemma AugmentedState.clamp_loc {P : SchedulingNetwork V} (s : AugmentedState P) (m : ℕ) :
    (s.clamp m).toAug.loc = s.loc := by rfl
@[simp] lemma AugmentedState.clamp_lastEmpty {P : SchedulingNetwork V} (s : AugmentedState P)
    (m : ℕ) : (s.clamp m).toAug.lastEmpty = s.lastEmpty := by rfl
@[simp] lemma AugmentedState.clamp_queue {P : SchedulingNetwork V} (s : AugmentedState P) (m : ℕ)
    (i : P.DemandPoint) : (s.clamp m).toAug.queue i = min (s.queue i) m := by rfl
lemma AugmentedState.clamp_toAug_of_le {P : SchedulingNetwork V} {y : AugmentedState P} {m : ℕ}
    (hy : ∀ i, y.queue i ≤ m) : (y.clamp m).toAug = y := by
  ext; exacts [rfl, rfl, min_eq_left (hy _)]
@[simp] lemma TruncAugState.clamp_toAug {P : SchedulingNetwork V} {m : ℕ} (s : TruncAugState P m) :
    s.toAug.clamp m = s := TruncAugState.ext (AugmentedState.clamp_toAug_of_le s.queue_le)
instance instNonemptyTruncAugState (P : SchedulingNetwork V) (m : ℕ) :
    Nonempty (TruncAugState P m) := let ⟨s⟩ := instNonemptyAugmentedState P; ⟨s.clamp m⟩

/-- Inclusion $\tilde{S}_m \hookrightarrow \tilde{S}_{m+1}$. -/
@[expose] def TruncAugState.castSucc {P : SchedulingNetwork V} {m : ℕ} (s : TruncAugState P m) :
    TruncAugState P (m + 1) := ⟨s.toAug, fun i ↦ Nat.le_succ_of_le (s.queue_le i)⟩

/-- State $\tilde{\mathbf{x}}^{i+} \in \tilde{S}_m$ adding one job at `i` when $x_i < m$. -/
noncomputable def TruncAugState.incrQueue {P : SchedulingNetwork V} {m : ℕ} (s : TruncAugState P m)
    (i : P.DemandPoint) (hi : s.toAug.queue i < m) : TruncAugState P m where
  toAug := s.toAug.incrQueue P i
  queue_le j := by
    by_cases hj : j = i; · subst hj; simp only [AugmentedState.incrQueue_queue,
      State.incrQueue_queue_same, AugmentedState.toState_queue]; omega
    · simp [State.incrQueue_queue_ne P s.toAug.toState hj, s.queue_le j]
@[simp] lemma TruncAugState.incrQueue_toAug {P : SchedulingNetwork V} {m : ℕ}
    (s : TruncAugState P m) (i : P.DemandPoint) (hi : s.toAug.queue i < m) :
    (s.incrQueue i hi).toAug = s.toAug.incrQueue P i := by rfl

private lemma state_queue_incr {P : SchedulingNetwork V} [DecidableEq P.DemandPoint]
    (x : State P) (i k : P.DemandPoint) :
    (x.incrQueue P i).queue k = x.queue k + if k = i then 1 else 0 := by
  by_cases hk : k = i; · subst hk; simp
  · rw [State.incrQueue_queue_ne P x hk, ite_eq_right hk, Nat.add_zero]
private lemma state_queue_decr {P : SchedulingNetwork V} [DecidableEq P.DemandPoint]
    (x : State P) (i k : P.DemandPoint) :
    (x.decrQueue P i).queue k = x.queue k - if k = i then 1 else 0 := by
  by_cases hk : k = i; · subst hk; simp
  · rw [State.decrQueue_queue_ne P x hk, ite_eq_right hk, Nat.sub_zero]

/-- Coupling monotonicity of `stepExpect` when adding one job at `j` under queue-monotone `G`. -/
lemma SchedulingNetwork.stepExpect_mono_incrQueue (P : SchedulingNetwork V) (x : State P)
    (j : P.DemandPoint) (a : V) {G : State P → ℝ} (hG : ∀ y, G y ≤ G (y.incrQueue P j)) :
    P.stepExpect x a G ≤ P.stepExpect (x.incrQueue P j) a G := by
  classical
  let x' := x.incrQueue P j; let D : State P → ℝ := fun y ↦ G (y.incrQueue P j) - G y
  have hD_nn : ∀ y, 0 ≤ D y := fun y ↦ sub_nonneg.mpr (hG y)
  have hloc_eq : x'.loc = x.loc := State.incrQueue_loc P x j; rw [P.stepExpect_eq, P.stepExpect_eq]
  have harr : -P.totalArrivalRate * D x ≤
      (∑ i, P.lam i * (G (x'.incrQueue P i) - G x')) -
        (∑ i, P.lam i * (G (x.incrQueue P i) - G x)) := by
    have heq : (∑ i, P.lam i * (G (x'.incrQueue P i) - G x')) -
        (∑ i, P.lam i * (G (x.incrQueue P i) - G x)) =
        (∑ i, P.lam i * D (x.incrQueue P i)) - P.totalArrivalRate * D x := by
      rw [P.totalArrivalRate_def, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcomm : (x.incrQueue P j).incrQueue P i = (x.incrQueue P i).incrQueue P j := by
        ext; exacts [by simp, by simp only [state_queue_incr]; omega]
      dsimp [x', D]; rw [hcomm]; ring
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (P.lam_pos i).le (hD_nn (x.incrQueue P i))]
  have hsw : -P.switchOutTerm x a 1 * D x ≤
      P.switchOutTerm x' a (G (x'.moveTo P a) - G x') -
        P.switchOutTerm x a (G (x.moveTo P a) - G x) ∧
      P.switchOutTerm x a 1 ≤ P.maxServiceSwitchRate := by
    by_cases hadj : P.graph.Adj x.loc a
    · have hadj' : P.graph.Adj x'.loc a := hloc_eq ▸ hadj
      have hmv : x'.moveTo P a = (x.moveTo P a).incrQueue P j := by
        ext <;> simp [x', state_queue_incr]
      simp only [P.switchOutTerm_of_adj hadj', P.switchOutTerm_of_adj hadj, hmv]
      refine ⟨by
          dsimp only [x', D]; linarith [mul_nonneg P.switchRate_pos.le (hD_nn (x.moveTo P a))],
        by rw [mul_one]; exact P.switchRate_le_maxServiceSwitchRate⟩
    · have hnadj' : ¬ P.graph.Adj x'.loc a := hloc_eq ▸ hadj
      simp only [P.switchOutTerm_of_not_adj hnadj', P.switchOutTerm_of_not_adj hadj]
      exact ⟨by linarith, P.maxServiceSwitchRate_pos.le⟩
  have hserv_sw : -P.maxServiceSwitchRate * D x ≤
      (P.serviceOutTerm x' a (fun i ↦ G (x'.decrQueue P i) - G x') -
        P.serviceOutTerm x a (fun i ↦ G (x.decrQueue P i) - G x)) +
      (P.switchOutTerm x' a (G (x'.moveTo P a) - G x') -
        P.switchOutTerm x a (G (x.moveTo P a) - G x)) := by
    by_cases hDloc : x.loc ∈ P.demandPoints
    · have hDloc' : x'.loc ∈ P.demandPoints := hloc_eq ▸ hDloc
      let p₀ : P.DemandPoint := ⟨x.loc, hDloc⟩; let p₀' : P.DemandPoint := ⟨x'.loc, hDloc'⟩
      have hpt_eq : p₀' = p₀ := Subtype.ext hloc_eq
      by_cases ha : a = x.loc
      · have ha' : a = x'.loc := hloc_eq ▸ ha
        have hsw1 : P.switchOutTerm x a 1 = 0 := by
          rw [ha]; exact P.switchOutTerm_of_not_adj (P.graph.loopless.irrefl _) 1
        have hmu_le := mul_le_mul_of_nonneg_right (P.mu_le_maxServiceSwitchRate p₀) (hD_nn x)
        by_cases hq : 0 < x.queue p₀
        · have hq' : 0 < x'.queue p₀' := by rw [hpt_eq]; dsimp [x']; rw [state_queue_incr]; omega
          have hdecr : x'.decrQueue P p₀' = (x.decrQueue P p₀).incrQueue P j := by
            rw [hpt_eq]; ext; · simp [x']
            · rename_i k; dsimp [x']
              rw [state_queue_decr, state_queue_incr, state_queue_incr, state_queue_decr]
              split_ifs <;> subst_vars <;> omega
          rw [P.serviceOutTerm_of_serve hDloc' ha' hq', P.serviceOutTerm_of_serve hDloc ha hq]
          change _ ≤ (P.mu p₀' * (G (x'.decrQueue P p₀') - G x') -
            P.mu p₀ * (G (x.decrQueue P p₀) - G x)) + _
          rw [hdecr, hpt_eq]; rw [hsw1] at hsw
          have := mul_nonneg (P.mu_pos p₀).le (hD_nn (x.decrQueue P p₀))
          dsimp [x', D] at *; linarith [hsw.1]
        · rw [P.serviceOutTerm_of_queue_zero a hDloc (Nat.eq_zero_of_not_pos hq)]
          rw [hsw1] at hsw
          by_cases hj : p₀ = j
          · have hq' : 0 < x'.queue p₀' := by rw [hpt_eq, hj]; simp [x']
            have hdx : x'.decrQueue P p₀' = x := by
              rw [hpt_eq, hj]; ext <;> simp [x', state_queue_incr, state_queue_decr]
            rw [P.serviceOutTerm_of_serve hDloc' ha' hq']
            change _ ≤ (P.mu p₀' * (G (x'.decrQueue P p₀') - G x') - 0) + _
            rw [hdx, hpt_eq]; dsimp [x', D] at *; linarith [hsw.1]
          · have hq0' : x'.queue p₀' = 0 := by
              rw [hpt_eq]; simp [x', State.incrQueue_queue_ne P x hj, Nat.eq_zero_of_not_pos hq]
            rw [P.serviceOutTerm_of_queue_zero a hDloc' hq0']
            linarith [hsw.1, mul_nonneg P.maxServiceSwitchRate_pos.le (hD_nn x)]
      · rw [P.serviceOutTerm_of_ne_loc (hloc_eq ▸ ha), P.serviceOutTerm_of_ne_loc ha]
        linarith [hsw.1, mul_le_mul_of_nonneg_right hsw.2 (hD_nn x)]
    · rw [P.serviceOutTerm_of_notMem a (hloc_eq ▸ hDloc), P.serviceOutTerm_of_notMem a hDloc]
      linarith [hsw.1, mul_le_mul_of_nonneg_right hsw.2 (hD_nn x)]
  have hmul := mul_le_mul_of_nonneg_left (add_le_add harr hserv_sw) P.uniformizationStep_pos.le
  have h1 : P.uniformizationStep * (-P.totalArrivalRate * D x + -P.maxServiceSwitchRate * D x) =
      -D x := by
    calc P.uniformizationStep * (-P.totalArrivalRate * D x + -P.maxServiceSwitchRate * D x)
        = -((P.totalArrivalRate + P.maxServiceSwitchRate) * P.uniformizationStep) * D x := by ring
      _ = -D x := by rw [P.rate_sum_mul_uniformizationStep]; ring
  dsimp only [x', D] at h1 hmul ⊢; linarith

private lemma state_le_of_incrQueue {P : SchedulingNetwork V} {Φ : State P → ℝ}
    (hΦ : ∀ z j, Φ z ≤ Φ (z.incrQueue P j)) {x y : State P}
    (hloc : x.loc = y.loc) (hq : ∀ j, x.queue j ≤ y.queue j) : Φ x ≤ Φ y := by
  classical
  suffices key : ∀ (n : ℕ) {u : State P}, u.loc = y.loc → (∀ j, u.queue j ≤ y.queue j) →
      ∑ j, (y.queue j - u.queue j) = n → Φ u ≤ Φ y from key _ hloc hq rfl
  intro n; induction n with
  | zero =>
    intro u hlu hqu hsum; refine le_of_eq (congr_arg Φ ?_); ext; · exact hlu
    · rename_i j; have := hqu j
      have := Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum.le); omega
  | succ n ih =>
    intro u hlu hqu hsum
    obtain ⟨j, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by omega : ∑ j, (y.queue j - u.queue j) ≠ 0)
    refine (hΦ u j).trans (ih (by simpa using hlu) (fun k ↦ ?_) ?_)
    · rw [state_queue_incr]; split_ifs <;> [subst_vars; skip] <;> [omega; exact hqu k]
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hsum ⊢
      have he : ∑ k ∈ Finset.univ.erase j, (y.queue k - (u.incrQueue P j).queue k) =
          ∑ k ∈ Finset.univ.erase j, (y.queue k - u.queue k) := Finset.sum_congr rfl fun k hk ↦ by
        rw [State.incrQueue_queue_ne P u (Finset.ne_of_mem_erase hk)]
      rw [he, State.incrQueue_queue_same]; omega

lemma SchedulingNetwork.stepExpect_mono_queue_le (P : SchedulingNetwork V) {x y : State P}
    (hloc : x.loc = y.loc) (hq : ∀ j, x.queue j ≤ y.queue j) (a : V) {G : State P → ℝ}
    (hG : ∀ z j, G z ≤ G (z.incrQueue P j)) : P.stepExpect x a G ≤ P.stepExpect y a G :=
  state_le_of_incrQueue (fun z j ↦ P.stepExpect_mono_incrQueue z j a (hG · j)) hloc hq
end TruncatedMDPBasic

section TruncatedMDPLinear
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Reference empty state $\mathbf{z} = (1, 1, \mathbf{0})$ inside $\tilde{S}_m$. -/
noncomputable def SchedulingNetwork.refTruncState (P : SchedulingNetwork V) (m : ℕ) :
    TruncAugState P m := ⟨P.refAugState, fun _ ↦ by simp⟩
@[simp] lemma SchedulingNetwork.refTruncState_toAug (P : SchedulingNetwork V) (m : ℕ) :
    (P.refTruncState m).toAug = P.refAugState := by rfl

/-- Single-step transition probability $p^{(m)}_{\tilde{\mathbf{x}}, \tilde{\mathbf{y}}}(a)$ in
$\Psi_m$. -/
noncomputable def SchedulingNetwork.truncStepProb (P : SchedulingNetwork V) (m : ℕ)
    (s : TruncAugState P m) (a : V) (t : TruncAugState P m) : ℝ := by
  classical exact ∑ y ∈ (P.augStepSupport s.toAug a).filter (fun y ↦ y.clamp m = t),
    P.augStepProb s.toAug a y
lemma SchedulingNetwork.truncStepProb_nonneg (P : SchedulingNetwork V) (m : ℕ)
    (s : TruncAugState P m) (a : V) (t : TruncAugState P m) : 0 ≤ P.truncStepProb m s a t := by
  classical exact Finset.sum_nonneg fun y _ ↦ P.augStepProb_nonneg s.toAug a y

/-- Single-step expected value in $\Psi_m$. -/
noncomputable def SchedulingNetwork.truncStepExpect (P : SchedulingNetwork V) (m : ℕ)
    (s : TruncAugState P m) (a : V) (g : TruncAugState P m → ℝ) : ℝ :=
  ∑ t : TruncAugState P m, P.truncStepProb m s a t * g t
lemma SchedulingNetwork.truncStepExpect_def (P : SchedulingNetwork V) (m : ℕ)
    (s : TruncAugState P m) (a : V) (g : TruncAugState P m → ℝ) :
    P.truncStepExpect m s a g = ∑ t : TruncAugState P m, P.truncStepProb m s a t * g t := by rfl
lemma SchedulingNetwork.truncStepExpect_eq_augStepExpect (P : SchedulingNetwork V) (m : ℕ)
    (s : TruncAugState P m) (a : V) (g : TruncAugState P m → ℝ) :
    P.truncStepExpect m s a g = P.augStepExpect s.toAug a (fun y ↦ g (y.clamp m)) := by
  classical
  unfold SchedulingNetwork.truncStepExpect SchedulingNetwork.truncStepProb
  rw [P.augStepExpect_def]; simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : AugmentedState P ↦ y.clamp m)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hy ↦ by
    rw [(Finset.mem_filter.mp hy).2]
@[simp] lemma SchedulingNetwork.sum_truncStepProb_univ (P : SchedulingNetwork V) (m : ℕ)
    (s : TruncAugState P m) (a : V) : ∑ t : TruncAugState P m, P.truncStepProb m s a t = 1 := by
  simpa [SchedulingNetwork.truncStepExpect] using P.truncStepExpect_eq_augStepExpect m s a fun _ ↦ 1
@[simp] lemma SchedulingNetwork.truncStepExpect_const (P : SchedulingNetwork V) (m : ℕ)
    (s : TruncAugState P m) (a : V) (c : ℝ) : P.truncStepExpect m s a (fun _ ↦ c) = c := by
  rw [P.truncStepExpect_eq_augStepExpect, P.augStepExpect_const]
lemma SchedulingNetwork.truncStepExpect_add_const (P : SchedulingNetwork V) (m : ℕ)
    (s : TruncAugState P m) (a : V) (g : TruncAugState P m → ℝ) (c : ℝ) :
    P.truncStepExpect m s a (fun t ↦ g t + c) = P.truncStepExpect m s a g + c := by
  simp only [SchedulingNetwork.truncStepExpect_def, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, P.sum_truncStepProb_univ, one_mul]
lemma SchedulingNetwork.truncStepExpect_mono (P : SchedulingNetwork V) (m : ℕ)
    (s : TruncAugState P m) (a : V) {g₁ g₂ : TruncAugState P m → ℝ} (hle : ∀ t, g₁ t ≤ g₂ t) :
    P.truncStepExpect m s a g₁ ≤ P.truncStepExpect m s a g₂ := by
  rw [P.truncStepExpect_eq_augStepExpect, P.truncStepExpect_eq_augStepExpect]
  exact P.augStepExpect_mono _ _ fun y ↦ hle (y.clamp m)

/-- Projection of a $w$-independent function on $\tilde{S}_m$ to a clamped function on `State P`. -/
lemma SchedulingNetwork.truncStepExpect_eq_stepExpect_of_wIndep (P : SchedulingNetwork V) (m : ℕ)
    {g : TruncAugState P m → ℝ}
    (hw : ∀ t₁ t₂ : TruncAugState P m, t₁.toAug.toState = t₂.toAug.toState → g t₁ = g t₂)
    (s : TruncAugState P m) (a : V) : P.truncStepExpect m s a g = P.stepExpect s.toAug.toState a
      (fun x ↦ g ((⟨x.loc, P.firstDemandPoint, x.queue⟩ : AugmentedState P).clamp m)) := by
  rw [P.truncStepExpect_eq_augStepExpect, ← P.augStepExpect_comp_toState,
    P.augStepExpect_def, P.augStepExpect_def]
  exact Finset.sum_congr rfl fun y _ ↦ congr_arg (P.augStepProb s.toAug a y * ·)
    (hw _ _ (by ext <;> rfl))

/-- Superharmonic inequality for `pollingSuperharmonic` on $\Psi_m$ for $m \ge 1$. -/
theorem SchedulingNetwork.truncStepExpect_pollingSuperharmonic_le (P : SchedulingNetwork V)
    (hρ : P.trafficIntensity < 1) {m : ℕ} (hm : 1 ≤ m) {s : TruncAugState P m}
    (hs : s ≠ P.refTruncState m) : P.holdingCostFn s.toAug.toState +
      P.truncStepExpect m s (P.pollingAction s.toAug) (fun t ↦ P.pollingSuperharmonic t.toAug) ≤
      P.pollingSuperharmonic s.toAug := by
  classical
  have hs_ne : s.toAug ≠ P.refAugState := fun heq ↦ hs (TruncAugState.ext heq)
  rw [P.truncStepExpect_eq_augStepExpect, P.augStepExpect_eq, s.clamp_toAug]
  have hserv (i) : ((s.toAug.serviceNext P i).clamp m).toAug = s.toAug.serviceNext P i :=
    AugmentedState.clamp_toAug_of_le fun j ↦ by
      by_cases hj : j = i; · subst hj; simpa using (Nat.sub_le _ 1).trans (s.queue_le j)
      · simpa [State.decrQueue_queue_ne P s.toAug.toState hj] using s.queue_le j
  have hsw (a) : ((s.toAug.switchNext P a).clamp m).toAug = s.toAug.switchNext P a :=
    AugmentedState.clamp_toAug_of_le fun j ↦ by simpa using s.queue_le j
  have harr : (∑ i : P.DemandPoint, P.lam i *
      (P.pollingSuperharmonic ((s.toAug.incrQueue P i).clamp m).toAug -
        P.pollingSuperharmonic s.toAug)) =
      ∑ i ∈ Finset.univ.filter (fun i : P.DemandPoint ↦ s.toAug.queue i < m), P.lam i *
        (P.pollingSuperharmonic (s.toAug.incrQueue P i) - P.pollingSuperharmonic s.toAug) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : s.toAug.queue i < m
    · rw [ite_eq_left hi, show ((s.toAug.incrQueue P i).clamp m).toAug = s.toAug.incrQueue P i from
        (s.incrQueue i hi).clamp_toAug ▸ rfl]
    · rw [ite_eq_right hi]
      have hq : s.toAug.queue i = m := le_antisymm (s.queue_le i) (Nat.not_lt.mp hi)
      have hcl : ((s.toAug.incrQueue P i).clamp m).toAug = s.toAug := by
        ext; exacts [by simp, by simp, by
          rename_i j; by_cases hj : j = i
          · subst hj; simp [hq]
          · simp [State.incrQueue_queue_ne P s.toAug.toState hj, min_eq_left (s.queue_le j)]]
      rw [hcl, sub_self, mul_zero]
  simp_rw [hserv, hsw, harr]
  simpa [SchedulingNetwork.filteredPollingGen_def, add_assoc] using
    P.filteredGenerator_pollingSuperharmonic_le hρ hs_ne
      (Finset.univ.filter fun i ↦ s.toAug.queue i < m)
      (fun hq0 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)

/-- At $\mathbf{z} = (1, 1, \mathbf{0})$ with $m \ge 1$, the $\Psi_m$ one-step polling expectation
equals the uncapacitated $\Psi$ one-step polling expectation. -/
lemma SchedulingNetwork.truncStepExpect_refTruncState_pollingSuperharmonic (P : SchedulingNetwork V)
    {m : ℕ} (hm : 1 ≤ m) :
    P.truncStepExpect m (P.refTruncState m) (P.pollingAction P.refAugState)
      (fun t ↦ P.pollingSuperharmonic t.toAug) =
      P.augStepExpect P.refAugState (P.pollingAction P.refAugState) P.pollingSuperharmonic := by
  rw [P.truncStepExpect_eq_augStepExpect, P.refTruncState_toAug, P.augStepExpect_eq,
    P.augStepExpect_eq]
  have hz : (P.refAugState.clamp m).toAug = P.refAugState :=
    AugmentedState.clamp_toAug_of_le fun _ ↦ by simp
  have hserv (i) : ((P.refAugState.serviceNext P i).clamp m).toAug = P.refAugState.serviceNext P i
      := AugmentedState.clamp_toAug_of_le fun j ↦ by
    by_cases hj : j = i; exacts [by subst hj; simp,
      by simp [State.decrQueue_queue_ne P P.refAugState.toState hj]]
  have hsw (a) : ((P.refAugState.switchNext P a).clamp m).toAug = P.refAugState.switchNext P a :=
    AugmentedState.clamp_toAug_of_le fun _ ↦ by simp
  have harr (i) : ((P.refAugState.incrQueue P i).clamp m).toAug = P.refAugState.incrQueue P i :=
    AugmentedState.clamp_toAug_of_le fun j ↦ by
      by_cases hj : j = i; exacts [by subst hj; simpa using hm,
        by simp [State.incrQueue_queue_ne P P.refAugState.toState hj]]
  simp_rw [hz, hserv, hsw, harr]

/-- Discounted finite-horizon value iteration $v_{m,\alpha}^{(k)}(\tilde{\mathbf{x}})$ for
$\Psi_m$. -/
noncomputable def SchedulingNetwork.truncDiscIter (P : SchedulingNetwork V) (m : ℕ) (α : ℝ) :
    ℕ → TruncAugState P m → ℝ
  | 0, _ => 0
  | k + 1, s => P.holdingCostFn s.toAug.toState + α * (P.actionSet s.toAug.toState).inf'
      (P.actionSet_nonempty _) (fun a ↦ P.truncStepExpect m s a (P.truncDiscIter m α k))
@[simp] lemma SchedulingNetwork.truncDiscIter_zero (P : SchedulingNetwork V) (m : ℕ) (α : ℝ)
    (s : TruncAugState P m) : P.truncDiscIter m α 0 s = 0 := by rfl
lemma SchedulingNetwork.truncDiscIter_succ (P : SchedulingNetwork V) (m : ℕ) (α : ℝ) (k : ℕ)
    (s : TruncAugState P m) : P.truncDiscIter m α (k + 1) s = P.holdingCostFn s.toAug.toState +
      α * (P.actionSet s.toAug.toState).inf' (P.actionSet_nonempty _)
        (fun a ↦ P.truncStepExpect m s a (P.truncDiscIter m α k)) := by rfl

/-- Undiscounted finite-horizon optimal value function $v_m^{(k)}(\tilde{\mathbf{x}})$ for
$\Psi_m$. -/
noncomputable def SchedulingNetwork.truncValIter (P : SchedulingNetwork V) (m k : ℕ)
    (s : TruncAugState P m) : ℝ := P.truncDiscIter m 1 k s
@[simp] lemma SchedulingNetwork.truncValIter_zero (P : SchedulingNetwork V) (m : ℕ)
    (s : TruncAugState P m) : P.truncValIter m 0 s = 0 := by rfl
lemma SchedulingNetwork.truncValIter_succ (P : SchedulingNetwork V) (m k : ℕ)
    (s : TruncAugState P m) : P.truncValIter m (k + 1) s = P.holdingCostFn s.toAug.toState +
      (P.actionSet s.toAug.toState).inf' (P.actionSet_nonempty _)
        (fun a ↦ P.truncStepExpect m s a (P.truncValIter m k)) := by
  unfold SchedulingNetwork.truncValIter; simp [SchedulingNetwork.truncDiscIter]

lemma SchedulingNetwork.truncDiscIter_wIndep (P : SchedulingNetwork V) (m : ℕ) (α : ℝ) (k : ℕ)
    (s₁ s₂ : TruncAugState P m) (hstate : s₁.toAug.toState = s₂.toAug.toState) :
    P.truncDiscIter m α k s₁ = P.truncDiscIter m α k s₂ := by
  induction k generalizing s₁ s₂ with
  | zero => rfl
  | succ k ih =>
    simp only [SchedulingNetwork.truncDiscIter]; congr 1; · rw [hstate]
    congr 1
    have hexp (a) : P.truncStepExpect m s₁ a (P.truncDiscIter m α k) =
        P.truncStepExpect m s₂ a (P.truncDiscIter m α k) := by
      rw [P.truncStepExpect_eq_stepExpect_of_wIndep m (ih · ·),
        P.truncStepExpect_eq_stepExpect_of_wIndep m (ih · ·), hstate]
    exact le_antisymm
      ((Finset.le_inf'_iff _ _).mpr fun a ha ↦ by
        rw [← hexp a]; exact Finset.inf'_le _ (hstate ▸ ha))
      ((Finset.le_inf'_iff _ _).mpr fun a ha ↦ by
        rw [hexp a]; exact Finset.inf'_le _ (hstate ▸ ha))

/-- **Property 4** (`\label{stab_prop4}`, Eq. 20): $v_m^{(k)}(\tilde{\mathbf{x}})$ is independent
of the auxiliary last-empty coordinate $w \in D$. -/
theorem stab_prop4 (P : SchedulingNetwork V) (m k : ℕ) (s₁ s₂ : TruncAugState P m)
    (hstate : s₁.toAug.toState = s₂.toAug.toState) :
    P.truncValIter m k s₁ = P.truncValIter m k s₂ := P.truncDiscIter_wIndep m 1 k s₁ s₂ hstate

lemma SchedulingNetwork.truncDiscIter_mono_horizon (P : SchedulingNetwork V) (m : ℕ) {α : ℝ}
    (hα : 0 ≤ α) (k : ℕ) (s : TruncAugState P m) :
    P.truncDiscIter m α k s ≤ P.truncDiscIter m α (k + 1) s := by
  induction k generalizing s with
  | zero =>
    simp only [SchedulingNetwork.truncDiscIter, P.truncStepExpect_const, Finset.inf'_const,
      mul_zero, add_zero]; exact P.holdingCostFn_nonneg _
  | succ k ih =>
    simp only [SchedulingNetwork.truncDiscIter]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ((Finset.le_inf'_iff _ _).mpr fun a ha ↦
      (Finset.inf'_le _ ha).trans (P.truncStepExpect_mono m s a fun t ↦ ih t)) hα) _

/-- **Property 1** (`\label{stab_prop1}`, Eq. 17): $v_m^{(k)}(\tilde{\mathbf{x}}) \le
v_m^{(k+1)}(\tilde{\mathbf{x}})$. -/
theorem stab_prop1 (P : SchedulingNetwork V) (m k : ℕ) (s : TruncAugState P m) :
    P.truncValIter m k s ≤ P.truncValIter m (k + 1) s :=
  P.truncDiscIter_mono_horizon m zero_le_one k s

/-- Clamping embedding of an unaugmented `State P` into `TruncAugState P m`. -/
@[expose] noncomputable def SchedulingNetwork.clampState (P : SchedulingNetwork V) (x : State P)
    (m : ℕ) : TruncAugState P m := (⟨x.loc, P.firstDemandPoint, x.queue⟩ : AugmentedState P).clamp m
@[simp] lemma SchedulingNetwork.clampState_loc (P : SchedulingNetwork V) (x : State P) (m : ℕ) :
    (P.clampState x m).toAug.loc = x.loc := by rfl
@[simp] lemma SchedulingNetwork.clampState_lastEmpty (P : SchedulingNetwork V) (x : State P)
    (m : ℕ) : (P.clampState x m).toAug.lastEmpty = P.firstDemandPoint := by rfl
@[simp] lemma SchedulingNetwork.clampState_queue (P : SchedulingNetwork V) (x : State P) (m : ℕ)
    (i : P.DemandPoint) : (P.clampState x m).toAug.queue i = min (x.queue i) m := by rfl

lemma SchedulingNetwork.clampState_incrQueue_cases (P : SchedulingNetwork V) (y : State P) (m : ℕ)
    (i : P.DemandPoint) :
    (∃ hi : (P.clampState y m).toAug.queue i < m,
      P.clampState (y.incrQueue P i) m = (P.clampState y m).incrQueue i hi) ∨
    P.clampState (y.incrQueue P i) m = P.clampState y m := by
  classical
  by_cases hy : y.queue i < m
  · refine Or.inl ⟨by simpa [min_eq_left hy.le] using hy, ?_⟩
    ext; exacts [by simp, by simp, by
      rename_i j; simp only [clampState_queue, TruncAugState.incrQueue_toAug,
        AugmentedState.incrQueue_queue, AugmentedState.toState_queue, state_queue_incr]
      split_ifs with hj
      · subst hj; simp [min_eq_left hy.le, min_eq_left (Nat.succ_le_of_lt hy)]
      · simp]
  · refine Or.inr ?_; ext; exacts [by simp, by simp, by
      rename_i j; simp only [clampState_queue, state_queue_incr]
      split_ifs with hj
      · subst hj
        simp [min_eq_right (Nat.not_lt.mp hy), min_eq_right (by omega : m ≤ y.queue j + 1)]
      · simp]

lemma SchedulingNetwork.truncDiscIter_mono_incrQueue (P : SchedulingNetwork V) (m : ℕ) {α : ℝ}
    (hα : 0 ≤ α) (k : ℕ) (s : TruncAugState P m) (i : P.DemandPoint) (hi : s.toAug.queue i < m) :
    P.truncDiscIter m α k s ≤ P.truncDiscIter m α k (s.incrQueue i hi) := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    simp only [SchedulingNetwork.truncDiscIter]
    have hf : P.holdingCostFn s.toAug.toState ≤
        P.holdingCostFn (s.incrQueue i hi).toAug.toState := by
      rw [s.incrQueue_toAug, AugmentedState.incrQueue_toState, P.holdingCostFn_incrQueue]
      linarith [P.cost_pos i]
    refine add_le_add hf (mul_le_mul_of_nonneg_left ((Finset.le_inf'_iff _ _).mpr fun a ha ↦
      (Finset.inf'_le _ (by simpa [P.mem_actionSet_iff] using ha)).trans ?_) hα)
    rw [P.truncStepExpect_eq_stepExpect_of_wIndep m (P.truncDiscIter_wIndep m α k),
      P.truncStepExpect_eq_stepExpect_of_wIndep m (P.truncDiscIter_wIndep m α k),
      s.incrQueue_toAug, AugmentedState.incrQueue_toState]
    refine P.stepExpect_mono_incrQueue s.toAug.toState i a fun y ↦ ?_
    rcases P.clampState_incrQueue_cases y m i with ⟨hi', heq⟩ | heq
    · exact (ih (P.clampState y m) i hi').trans_eq (congr_arg _ heq.symm)
    · exact le_of_eq (congr_arg _ heq.symm)

/-- **Property 2** (`\label{stab_prop2}`, Eq. 18): $v_m^{(k)}(\tilde{\mathbf{x}}) \le
v_m^{(k)}(\tilde{\mathbf{x}}^{i+})$ whenever $x_i < m$. -/
theorem stab_prop2 (P : SchedulingNetwork V) (m k : ℕ) (s : TruncAugState P m)
    (i : P.DemandPoint) (hi : s.toAug.queue i < m) :
    P.truncValIter m k s ≤ P.truncValIter m k (s.incrQueue i hi) :=
  P.truncDiscIter_mono_incrQueue m zero_le_one k s i hi

lemma SchedulingNetwork.truncDiscIter_mono_queue_le (P : SchedulingNetwork V) (m : ℕ) {α : ℝ}
    (hα : 0 ≤ α) (k : ℕ) {s₁ s₂ : TruncAugState P m} (hloc : s₁.toAug.loc = s₂.toAug.loc)
    (hq : ∀ j, s₁.toAug.queue j ≤ s₂.toAug.queue j) :
    P.truncDiscIter m α k s₁ ≤ P.truncDiscIter m α k s₂ := by
  have hcl (s : TruncAugState P m) :
      P.truncDiscIter m α k s = P.truncDiscIter m α k (P.clampState s.toAug.toState m) :=
    P.truncDiscIter_wIndep m α k s _ (by ext; exacts [rfl, by simp [s.queue_le _]])
  rw [hcl s₁, hcl s₂]
  exact state_le_of_incrQueue (Φ := fun u ↦ P.truncDiscIter m α k (P.clampState u m))
    (fun z j ↦ by
      rcases P.clampState_incrQueue_cases z m j with ⟨hj, heq⟩ | heq
      · exact (P.truncDiscIter_mono_incrQueue m hα k _ j hj).trans_eq (congr_arg _ heq.symm)
      · exact le_of_eq (congr_arg _ heq.symm)) hloc hq

/-- **Property 3** (`\label{stab_prop3}`, Eq. 19): $v_m^{(k)}(\tilde{\mathbf{x}}) \le
v_{m+1}^{(k)}(\tilde{\mathbf{x}})$ for all $\tilde{\mathbf{x}} \in \tilde{S}_m$. -/
theorem stab_prop3 (P : SchedulingNetwork V) (m k : ℕ) (s : TruncAugState P m) :
    P.truncValIter m k s ≤ P.truncValIter (m + 1) k s.castSucc := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [P.truncValIter_succ, P.truncValIter_succ]
    refine add_le_add_right
      ((Finset.le_inf'_iff _ _).mpr fun a ha ↦ (Finset.inf'_le _ ha).trans ?_) _
    rw [P.truncStepExpect_eq_augStepExpect, P.truncStepExpect_eq_augStepExpect]
    exact P.augStepExpect_mono s.toAug a fun y ↦ (ih (y.clamp m)).trans
      (P.truncDiscIter_mono_queue_le (m + 1) zero_le_one k rfl
        fun _ ↦ min_le_min_left _ (Nat.le_succ m))

/-- Infinite-horizon $\alpha$-discounted optimal value $V_{m,\alpha}(\tilde{\mathbf{x}})$ for
$\Psi_m$. -/
@[expose] noncomputable def SchedulingNetwork.truncDiscVal (P : SchedulingNetwork V) (m : ℕ)
    (α : ℝ) (s : TruncAugState P m) : ℝ := ⨆ k : ℕ, P.truncDiscIter m α k s

lemma SchedulingNetwork.bddAbove_truncDiscIter (P : SchedulingNetwork V) (m : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (s : TruncAugState P m) :
    BddAbove (Set.range fun k ↦ P.truncDiscIter m α k s) := by
  let C := Finset.univ.sup' Finset.univ_nonempty
    (fun t : TruncAugState P m ↦ P.holdingCostFn t.toAug.toState)
  have hC : 0 ≤ C := (P.holdingCostFn_nonneg s.toAug.toState).trans
    (Finset.le_sup' (fun t : TruncAugState P m ↦ P.holdingCostFn t.toAug.toState)
      (Finset.mem_univ s))
  refine ⟨C / (1 - α), Set.forall_mem_range.mpr fun k ↦ ?_⟩
  induction k generalizing s with
  | zero => rw [P.truncDiscIter_zero]; exact div_nonneg hC (by linarith)
  | succ k ih =>
    rw [P.truncDiscIter_succ]; obtain ⟨a, ha⟩ := P.actionSet_nonempty s.toAug.toState
    have h1 : (P.actionSet s.toAug.toState).inf' (P.actionSet_nonempty _)
        (fun b ↦ P.truncStepExpect m s b (P.truncDiscIter m α k)) ≤ C / (1 - α) :=
      (Finset.inf'_le _ ha).trans (by
        rw [← P.truncStepExpect_const m s a (C / (1 - α))]
        exact P.truncStepExpect_mono m s a fun t ↦ ih t)
    have hf : P.holdingCostFn s.toAug.toState ≤ C :=
      Finset.le_sup' (fun t : TruncAugState P m ↦ P.holdingCostFn t.toAug.toState)
        (Finset.mem_univ s)
    have hcancel : C + α * (C / (1 - α)) = C / (1 - α) := by
      field_simp [(by linarith : 1 - α ≠ 0)]; ring
    linarith [mul_le_mul_of_nonneg_left h1 hα0]

lemma SchedulingNetwork.truncDiscVal_nonneg (P : SchedulingNetwork V) (m : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (s : TruncAugState P m) : 0 ≤ P.truncDiscVal m α s :=
  le_ciSup_of_le (P.bddAbove_truncDiscIter m hα0 hα1 s) 0 (by rw [P.truncDiscIter_zero])
lemma SchedulingNetwork.truncDiscVal_wIndep (P : SchedulingNetwork V) (m : ℕ) (α : ℝ)
    {s₁ s₂ : TruncAugState P m} (h : s₁.toAug.toState = s₂.toAug.toState) :
    P.truncDiscVal m α s₁ = P.truncDiscVal m α s₂ :=
  iSup_congr fun k ↦ P.truncDiscIter_wIndep m α k s₁ s₂ h
lemma SchedulingNetwork.truncDiscVal_mono_queue_le (P : SchedulingNetwork V) (m : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {s₁ s₂ : TruncAugState P m} (hloc : s₁.toAug.loc = s₂.toAug.loc)
    (hq : ∀ j, s₁.toAug.queue j ≤ s₂.toAug.queue j) :
    P.truncDiscVal m α s₁ ≤ P.truncDiscVal m α s₂ :=
  ciSup_mono (P.bddAbove_truncDiscIter m hα0 hα1 s₂) fun k ↦
    P.truncDiscIter_mono_queue_le m hα0 k hloc hq
end TruncatedMDPLinear

lemma tendsto_sum_finset {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ S, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ S, f i n) Filter.atTop (nhds (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a B)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma exists_mem_frequently_of_forall {α : Type*} {A : Finset α} :
    ∀ {Q : ℕ → α → Prop}, (∀ n, ∃ a ∈ A, Q n a) → ∃ a ∈ A, ∃ᶠ n in Filter.atTop, Q n a := by
  classical
  induction A using Finset.induction_on with
  | empty => intro Q h; obtain ⟨a, ha, _⟩ := h 0; simp at ha
  | @insert b B _ ih =>
    intro Q h; by_cases hfb : ∃ᶠ n in Filter.atTop, Q n b
    · exact ⟨b, Finset.mem_insert_self b B, hfb⟩
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.not_frequently.mp hfb)
      obtain ⟨a, ha, hfa⟩ := ih (Q := fun k c ↦ Q (k + N) c) fun k ↦ by
        obtain ⟨c, hc, hck⟩ := h (k + N); rcases Finset.mem_insert.mp hc with rfl | hcB
        exacts [False.elim (hN (k + N) (by omega) hck), ⟨c, hcB, hck⟩]
      refine ⟨a, Finset.mem_insert_of_mem ha, Filter.frequently_atTop.mpr fun M ↦ ?_⟩
      obtain ⟨k, _, hka⟩ := Filter.frequently_atTop.mp hfa M; exact ⟨k + N, by omega, hka⟩
end Papers.arxiv_2509_06578
