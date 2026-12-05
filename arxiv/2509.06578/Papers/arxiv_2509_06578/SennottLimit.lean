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

public import Papers.arxiv_2509_06578.ApproximatingMDP
public import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Sennott Vanishing-Discount Limit and Stability Theorem (Theorem 2.2)

Finiteness of $J_{\theta^{[P]}}(\tilde{\mathbf{x}}, \mathbf{z}) < \infty$, Sennott's conditions
`(AC1)`–`(AC4)` (Eq. 16), and **Theorem 2.2** (`SchedulingNetwork.stability_theorem`,
`arXiv:2509.06578`, Section 2 & Appendix A).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

private lemma lintegral_shift_markovChainLaw {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (x : S)
    {F : (ℕ → S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (TauCeti.Probability.shift S ω)
      ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) κ) =
      ∫⁻ y, (∫⁻ ω, F ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac y) κ)) ∂(κ x) := by
  have h1 := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ 1
  rw [← lintegral_map hF TauCeti.Probability.measurable_shift,
    ← Function.iterate_one (TauCeti.Probability.shift S), h1, pow_one,
    Measure.dirac_bind (Kernel.measurable _), Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind (Kernel.measurable _).aemeasurable hF.aemeasurable]
  exact lintegral_congr fun y ↦ by
    rw [Measure.markovChainLaw_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
private lemma tsum_pmf_ofReal {S : Type*} (p : PMF S) (supp : Finset S)
    (q : S → ℝ) (hq_nn : ∀ z, 0 ≤ q z) (hp : ∀ z, p z = ENNReal.ofReal (q z))
    (hsupp : ∀ z ∉ supp, q z = 0) {g : S → ℝ} (hg : ∀ z, 0 ≤ g z) :
    (∑' z, ENNReal.ofReal (g z) * p z) = ENNReal.ofReal (∑ z ∈ supp, q z * g z) := by
  classical
  rw [tsum_eq_sum (s := supp) fun z hz ↦ by rw [hp, hsupp z hz, ENNReal.ofReal_zero, mul_zero],
    ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg (hq_nn z) (hg z)]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [hp, mul_comm, ENNReal.ofReal_mul (hq_nn z)]

section PollingHittingCost
variable {V : Type*} [Fintype V] [LinearOrder V]
/-- Homogeneous Markov transition kernel on `AugmentedState P` induced by $\theta^{[P]}$. -/
noncomputable def SchedulingNetwork.augPollingKernel (P : SchedulingNetwork V) :
    Kernel (AugmentedState P) (AugmentedState P) :=
  Kernel.ofPMF (fun s ↦ P.augStepPMF s (P.pollingAction s))
instance instIsMarkovKernelAugPolling (P : SchedulingNetwork V) :
    IsMarkovKernel P.augPollingKernel := inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Trajectory probability measure on $\mathbb{N} \to \tilde{S}$ under $\theta^{[P]}$. -/
noncomputable def SchedulingNetwork.augPollingTrajMeasure (P : SchedulingNetwork V)
    (s : AugmentedState P) : Measure (ℕ → AugmentedState P) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac s) P.augPollingKernel
instance instIsProbabilityMeasureAugPollingTraj (P : SchedulingNetwork V) (s : AugmentedState P) :
    IsProbabilityMeasure (P.augPollingTrajMeasure s) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw _ _))

/-- Expected cumulative holding cost $J_{\theta^{[P]}}(\tilde{\mathbf{x}}, \mathbf{z})$ incurred
before first hitting $\mathbf{z} = (1, 1, \mathbf{0})$. -/
noncomputable def SchedulingNetwork.pollingHittingCost (P : SchedulingNetwork V)
    (s : AugmentedState P) : ℝ≥0∞ := by
  classical exact ∫⁻ ω, ∑' t : ℕ,
    (if ∀ u ≤ t, ω u ≠ P.refAugState then ENNReal.ofReal (P.holdingCostFn (ω t).toState) else 0)
    ∂(P.augPollingTrajMeasure s)
private noncomputable def hitStageSum (P : SchedulingNetwork V) :
    ℕ → (ℕ → AugmentedState P) → ℝ≥0∞
  | 0, _ => 0
  | N + 1, ω => by
      classical exact if ω 0 = P.refAugState then 0
        else ENNReal.ofReal (P.holdingCostFn (ω 0).toState) +
          hitStageSum P N (TauCeti.Probability.shift (AugmentedState P) ω)
private lemma measurable_hitStageSum (P : SchedulingNetwork V) :
    ∀ N : ℕ, Measurable (hitStageSum P N)
  | 0 => measurable_const
  | N + 1 => by
      classical
      exact Measurable.ite
        ((measurableSet_singleton P.refAugState).preimage (measurable_pi_apply 0))
        measurable_const (((measurable_of_countable fun s : AugmentedState P ↦
          ENNReal.ofReal (P.holdingCostFn s.toState)).comp (measurable_pi_apply 0)).add
            ((measurable_hitStageSum P N).comp TauCeti.Probability.measurable_shift))
private lemma hitStageSum_eq_sum (P : SchedulingNetwork V) :
    ∀ (N : ℕ) (ω : ℕ → AugmentedState P), hitStageSum P N ω = ∑ t ∈ Finset.range N,
      if ∀ u ≤ t, ω u ≠ P.refAugState then ENNReal.ofReal (P.holdingCostFn (ω t).toState) else 0
  | 0, _ => by simp [hitStageSum]
  | N + 1, ω => by
      classical
      let sh := TauCeti.Probability.shift (AugmentedState P)
      rw [Finset.sum_range_succ', hitStageSum]
      by_cases h0 : ω 0 = P.refAugState
      · rw [ite_eq_left h0]; symm; refine add_eq_zero.mpr ⟨Finset.sum_eq_zero fun k _ ↦ ?_, ?_⟩
        · split_ifs with hall; exacts [absurd h0 (hall 0 (Nat.zero_le _)), rfl]
        · split_ifs with hall; exacts [absurd h0 (hall 0 le_rfl), rfl]
      · rw [ite_eq_right h0, hitStageSum_eq_sum P N]
        have hsum_eq : (∑ t ∈ Finset.range N, if ∀ u ≤ t, sh ω u ≠ P.refAugState then
            ENNReal.ofReal (P.holdingCostFn (sh ω t).toState) else 0) =
            ∑ k ∈ Finset.range N, if ∀ u ≤ k + 1, ω u ≠ P.refAugState then
              ENNReal.ofReal (P.holdingCostFn (ω (k + 1)).toState) else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hiff : (∀ u ≤ k, sh ω u ≠ P.refAugState) ↔ ∀ u ≤ k + 1, ω u ≠ P.refAugState :=
              ⟨fun h u hu ↦ by
                cases u with
                | zero => exact h0
                | succ v => simpa [sh, TauCeti.Probability.shift_apply] using h v (by omega),
               fun h u hu ↦ by
                simpa [sh, TauCeti.Probability.shift_apply] using h (u + 1) (by omega)⟩
            by_cases hk : ∀ u ≤ k + 1, ω u ≠ P.refAugState
            · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]; rfl
            · rw [ite_eq_right (mt hiff.mp hk), ite_eq_right hk]
        rw [hsum_eq, ite_eq_left fun u hu ↦ by obtain rfl := Nat.le_zero.mp hu; exact h0, add_comm]

/-- Under $\rho < 1$,
$J_{\theta^{[P]}}(\tilde{\mathbf{x}}, \mathbf{z}) \le V_{\mathrm{full}}(\tilde{\mathbf{x}})$. -/
theorem SchedulingNetwork.pollingHittingCost_le_pollingSuperharmonic (P : SchedulingNetwork V)
    (hρ : P.trafficIntensity < 1) (s : AugmentedState P) :
    P.pollingHittingCost s ≤ ENNReal.ofReal (P.pollingSuperharmonic s) := by
  classical
  have hstage (N : ℕ) (x : AugmentedState P) :
      ∫⁻ ω, hitStageSum P N ω ∂(P.augPollingTrajMeasure x) ≤
        ENNReal.ofReal (P.pollingSuperharmonic x) := by
    induction N generalizing x with
    | zero => simp [hitStageSum]
    | succ N ih =>
      have hae0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero P.augPollingKernel x
      by_cases hx : x = P.refAugState
      · rw [lintegral_congr_ae (show hitStageSum P (N + 1) =ᵐ[P.augPollingTrajMeasure x]
            (fun _ ↦ (0 : ℝ≥0∞)) from hae0.mono fun ω hω ↦ by simp [hitStageSum, hω, hx])]; simp
      · rw [lintegral_congr_ae (show hitStageSum P (N + 1) =ᵐ[P.augPollingTrajMeasure x] fun ω ↦
            ENNReal.ofReal (P.holdingCostFn x.toState) +
              hitStageSum P N (TauCeti.Probability.shift (AugmentedState P) ω) from
            hae0.mono fun ω hω ↦ by simp [hitStageSum, hω, hx]),
          lintegral_add_left measurable_const,
          show ∫⁻ _, ENNReal.ofReal (P.holdingCostFn x.toState) ∂(P.augPollingTrajMeasure x) =
            ENNReal.ofReal (P.holdingCostFn x.toState) by simp]
        have htail : ∫⁻ ω, hitStageSum P N (TauCeti.Probability.shift (AugmentedState P) ω)
            ∂(P.augPollingTrajMeasure x) ≤
            ENNReal.ofReal (P.augStepExpect x (P.pollingAction x) P.pollingSuperharmonic) := by
          rw [SchedulingNetwork.augPollingTrajMeasure,
            lintegral_shift_markovChainLaw P.augPollingKernel x (measurable_hitStageSum P N)]
          refine (lintegral_mono fun y ↦ ih y).trans_eq ?_
          rw [SchedulingNetwork.augPollingKernel, Kernel.ofPMF_apply, lintegral_countable',
            P.augStepExpect_def]
          simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
          exact tsum_pmf_ofReal _ _ _ (P.augStepProb_nonneg x _) (P.augStepPMF_apply x _)
            (fun _ ↦ P.augStepProb_eq_zero_of_notMem_augStepSupport)
            (P.pollingSuperharmonic_nonneg hρ)
        exact (add_le_add_right htail _).trans ((ENNReal.ofReal_add (P.holdingCostFn_nonneg _)
          (by rw [← P.augStepExpect_const x (P.pollingAction x) 0]
              exact P.augStepExpect_mono _ _ (P.pollingSuperharmonic_nonneg hρ))).symm.le.trans
          (ENNReal.ofReal_le_ofReal (P.augStepExpect_pollingSuperharmonic_le hρ hx)))
  unfold SchedulingNetwork.pollingHittingCost
  simp_rw [fun ω ↦ ENNReal.tsum_eq_iSup_nat.trans
    (iSup_congr fun N ↦ (hitStageSum_eq_sum P N ω).symm)]
  rw [lintegral_iSup (measurable_hitStageSum P) fun _ _ hab ω ↦ by
    dsimp; rw [hitStageSum_eq_sum, hitStageSum_eq_sum]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)]
  exact iSup_le fun N ↦ hstage N s

/-- Finiteness of $J_{\theta^{[P]}}(\tilde{\mathbf{x}}, \mathbf{z}) < \infty$ under $\rho < 1$. -/
theorem SchedulingNetwork.pollingHittingCost_lt_top (P : SchedulingNetwork V)
    (hρ : P.trafficIntensity < 1) (s : AugmentedState P) : P.pollingHittingCost s < ⊤ :=
  lt_of_le_of_lt (P.pollingHittingCost_le_pollingSuperharmonic hρ s) ENNReal.ofReal_lt_top
end PollingHittingCost

section SennottConditions
variable {V : Type*} [Fintype V] [LinearOrder V]
private lemma tendsto_truncStepExpect (P : SchedulingNetwork V) (m : ℕ) (s : TruncAugState P m)
    (a : V) {f : ℕ → TruncAugState P m → ℝ} {g : TruncAugState P m → ℝ}
    (hf : ∀ t, Filter.Tendsto (fun k ↦ f k t) Filter.atTop (nhds (g t))) :
    Filter.Tendsto (fun k ↦ P.truncStepExpect m s a (f k)) Filter.atTop
      (nhds (P.truncStepExpect m s a g)) := by
  simp only [SchedulingNetwork.truncStepExpect_def]
  exact tendsto_sum_finset Finset.univ fun t _ ↦ tendsto_const_nhds.mul (hf t)

/-- Discounted Bellman optimality equation for $V_{m,\alpha}$ on $\tilde{S}_m$. -/
theorem SchedulingNetwork.truncDiscVal_eq_bellman (P : SchedulingNetwork V) (m : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (s : TruncAugState P m) :
    P.truncDiscVal m α s = P.holdingCostFn s.toAug.toState +
      α * (P.actionSet s.toAug.toState).inf' (P.actionSet_nonempty _)
        (fun a ↦ P.truncStepExpect m s a (P.truncDiscVal m α)) := by
  classical
  have htend (t : TruncAugState P m) : Filter.Tendsto (fun k ↦ P.truncDiscIter m α k t)
      Filter.atTop (nhds (P.truncDiscVal m α t)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun r ↦ P.truncDiscIter_mono_horizon m hα0 r t)
      (P.bddAbove_truncDiscIter m hα0 hα1 t)
  refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
  · cases k with
    | zero =>
      rw [P.truncDiscIter_zero]
      have hnn : 0 ≤ (P.actionSet s.toAug.toState).inf' (P.actionSet_nonempty _)
          (fun b ↦ P.truncStepExpect m s b (P.truncDiscVal m α)) :=
        (Finset.le_inf'_iff _ _).mpr fun b _ ↦ by
          rw [← P.truncStepExpect_const m s b 0]
          exact P.truncStepExpect_mono m s b (P.truncDiscVal_nonneg m hα0 hα1)
      linarith [P.holdingCostFn_nonneg s.toAug.toState, mul_nonneg hα0 hnn]
    | succ k =>
      rw [P.truncDiscIter_succ]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ((Finset.le_inf'_iff _ _).mpr fun a ha ↦
        (Finset.inf'_le _ ha).trans (P.truncStepExpect_mono m s a fun t ↦
          le_ciSup (P.bddAbove_truncDiscIter m hα0 hα1 t) k)) hα0) _
  · obtain ⟨a, ha, hfreq⟩ := exists_mem_frequently_of_forall (A := P.actionSet s.toAug.toState)
      (Q := fun k a ↦ P.holdingCostFn s.toAug.toState +
        α * P.truncStepExpect m s a (P.truncDiscIter m α k) ≤ P.truncDiscVal m α s) fun k ↦ by
      obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' (P.actionSet_nonempty s.toAug.toState)
        (fun b ↦ P.truncStepExpect m s b (P.truncDiscIter m α k))
      have hle := le_ciSup (P.bddAbove_truncDiscIter m hα0 hα1 s) (k + 1)
      rw [P.truncDiscIter_succ, hmin] at hle; exact ⟨a, ha, hle⟩
    have hlim := (tendsto_const_nhds (x := P.holdingCostFn s.toAug.toState)).add
      ((tendsto_truncStepExpect P m s a htend).const_mul α)
    linarith [le_of_tendsto_of_frequently hlim hfreq, mul_le_mul_of_nonneg_left
      (Finset.inf'_le (f := fun b ↦ P.truncStepExpect m s b (P.truncDiscVal m α)) ha) hα0]

/-- Uniform upper bound $g_{\mathrm{bound}}$ on $(1 - \alpha) V_{m,\alpha}(\mathbf{z})$. -/
noncomputable def SchedulingNetwork.pollingGainBound (P : SchedulingNetwork V) : ℝ :=
  P.augStepExpect P.refAugState (P.pollingAction P.refAugState) P.pollingSuperharmonic

/-- **Condition (AC2)**: uniform upper bounds on $h_{m,\alpha}(\tilde{\mathbf{x}})$ and
$(1 - \alpha) V_{m,\alpha}(\mathbf{z})$ for $m \ge 1$ and $\alpha \in (0, 1)$. -/
theorem SchedulingNetwork.sennott_ac2 (P : SchedulingNetwork V) (hρ : P.trafficIntensity < 1)
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ s : TruncAugState P m,
      P.truncDiscVal m α s - P.truncDiscVal m α (P.refTruncState m) ≤
        P.pollingSuperharmonic s.toAug) ∧
    (1 - α) * P.truncDiscVal m α (P.refTruncState m) ≤ P.pollingGainBound := by
  let z := P.refTruncState m
  have hupper (s : TruncAugState P m) :
      P.truncDiscVal m α s - P.truncDiscVal m α z ≤ P.pollingSuperharmonic s.toAug := by
    let φ := fun t : TruncAugState P m ↦
      P.truncDiscVal m α t - P.truncDiscVal m α z - P.pollingSuperharmonic t.toAug
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_max_image Finset.univ φ Finset.univ_nonempty
    have hM_le : φ s₀ ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hs₀_ne : s₀ ≠ z := fun heq ↦ by subst heq; simp [φ, z] at hpos
      have ha : P.pollingAction s₀.toAug ∈ P.actionSet s₀.toAug.toState := by
        rw [P.pollingAction_def]; exact P.shortestPathNext_mem_actionSet s₀.toAug.toState _
      have hbell : P.truncDiscVal m α s₀ ≤ P.holdingCostFn s₀.toAug.toState +
          α * P.truncStepExpect m s₀ (P.pollingAction s₀.toAug) (P.truncDiscVal m α) := by
        rw [P.truncDiscVal_eq_bellman m hα0.le hα1 s₀]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.inf'_le _ ha) hα0.le) _
      have hexp : P.truncStepExpect m s₀ (P.pollingAction s₀.toAug) (P.truncDiscVal m α) ≤
          P.truncStepExpect m s₀ (P.pollingAction s₀.toAug)
            (fun t ↦ P.pollingSuperharmonic t.toAug) + P.truncDiscVal m α z + φ s₀ := by
        rw [← P.truncStepExpect_add_const, ← P.truncStepExpect_add_const]
        exact P.truncStepExpect_mono m s₀ _ fun t ↦ by
          have := hs₀ t (Finset.mem_univ t); dsimp [φ] at this ⊢; linarith
      have hEV_nn : 0 ≤ P.truncStepExpect m s₀ (P.pollingAction s₀.toAug)
          (fun t ↦ P.pollingSuperharmonic t.toAug) := by
        rw [← P.truncStepExpect_const m s₀ _ 0]
        exact P.truncStepExpect_mono m s₀ _ fun t ↦ P.pollingSuperharmonic_nonneg hρ t.toAug
      have hVz_nn := P.truncDiscVal_nonneg m hα0.le hα1 z
      have hsup := P.truncStepExpect_pollingSuperharmonic_le hρ hm hs₀_ne
      dsimp [φ] at hpos hexp; nlinarith
    have := (hs₀ s (Finset.mem_univ s)).trans hM_le; dsimp [φ] at this; linarith
  refine ⟨hupper, ?_⟩
  have ha : P.pollingAction z.toAug ∈ P.actionSet z.toAug.toState := by
    rw [P.pollingAction_def]; exact P.shortestPathNext_mem_actionSet z.toAug.toState _
  have hbell : P.truncDiscVal m α z ≤
      α * P.truncStepExpect m z (P.pollingAction z.toAug) (P.truncDiscVal m α) := by
    have hf0 : P.holdingCostFn z.toAug.toState = 0 := by simp [z, P.holdingCostFn_def]
    rw [P.truncDiscVal_eq_bellman m hα0.le hα1 z, hf0, zero_add]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ ha) hα0.le
  have hexp : P.truncStepExpect m z (P.pollingAction z.toAug) (P.truncDiscVal m α) ≤
      P.pollingGainBound + P.truncDiscVal m α z := by
    have hbg : P.pollingGainBound = P.truncStepExpect m z (P.pollingAction z.toAug)
        (fun t ↦ P.pollingSuperharmonic t.toAug) := by
      simp [z, SchedulingNetwork.pollingGainBound,
        P.truncStepExpect_refTruncState_pollingSuperharmonic hm]
    rw [hbg, ← P.truncStepExpect_add_const]
    exact P.truncStepExpect_mono m z _ fun t ↦ by linarith [hupper t]
  have hg_nn : 0 ≤ P.pollingGainBound := by
    unfold SchedulingNetwork.pollingGainBound; rw [← P.augStepExpect_const P.refAugState _ 0]
    exact P.augStepExpect_mono _ _ (P.pollingSuperharmonic_nonneg hρ)
  nlinarith [mul_le_mul_of_nonneg_left hexp hα0.le]
private noncomputable def maxEmptyUnitBound (P : SchedulingNetwork V) : ℝ :=
  (Finset.univ : Finset (V × P.DemandPoint)).sup'
    ⟨(P.firstDemandPoint.1, P.firstDemandPoint), Finset.mem_univ _⟩ fun p ↦ P.pollingSuperharmonic
      ((⟨p.1, P.firstDemandPoint, fun _ ↦ 0⟩ : AugmentedState P).incrQueue P p.2)
private noncomputable def lowerBoundSeq (P : SchedulingNetwork V) : ℕ → ℝ
  | 0 => 0
  | d + 1 => (2 / (P.switchRate * P.uniformizationStep)) *
      (2 * lowerBoundSeq P d + maxEmptyUnitBound P)

/-- Uniform constant $Q \ge 0$ in Sennott's condition `(AC3)`. -/
noncomputable def SchedulingNetwork.sennottLowerBound (P : SchedulingNetwork V) : ℝ :=
  lowerBoundSeq P (Fintype.card V)

/-- **Condition (AC3)**: uniform lower bound $h_{m,\alpha}(\tilde{\mathbf{x}}) \ge -Q$ for $m \ge 1$
and $\alpha \in [1/2, 1)$. -/
theorem SchedulingNetwork.sennott_ac3 (P : SchedulingNetwork V) (hρ : P.trafficIntensity < 1)
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) (s : TruncAugState P m) :
    -P.sennottLowerBound ≤ P.truncDiscVal m α s - P.truncDiscVal m α (P.refTruncState m) := by
  classical
  have hα0 : 0 < α := by linarith
  have hac2 := (P.sennott_ac2 hρ hm hα0 hα1).1
  let z := P.refTruncState m; let M := maxEmptyUnitBound P; let L := lowerBoundSeq P
  let τΔ := P.switchRate * P.uniformizationStep
  let emp : V → TruncAugState P m := fun v ↦ ⟨⟨v, P.firstDemandPoint, fun _ ↦ 0⟩, fun _ ↦ by simp⟩
  let h : TruncAugState P m → ℝ := fun t ↦ P.truncDiscVal m α t - P.truncDiscVal m α z
  have hM_nn : 0 ≤ M := (P.pollingSuperharmonic_nonneg hρ _).trans (Finset.le_sup'
    (f := fun p : V × P.DemandPoint ↦ P.pollingSuperharmonic
      ((⟨p.1, P.firstDemandPoint, fun _ ↦ 0⟩ : AugmentedState P).incrQueue P p.2))
    (Finset.mem_univ (P.firstDemandPoint.1, P.firstDemandPoint)))
  have hseq_nn (d) : 0 ≤ L d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      dsimp [L]; unfold lowerBoundSeq
      have := P.switchRate_pos; have := P.uniformizationStep_pos; positivity
  have htd_pos : 0 < τΔ := mul_pos P.switchRate_pos P.uniformizationStep_pos
  have htd_le1 : τΔ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.switchRate_le_maxServiceSwitchRate
      P.uniformizationStep_pos.le
    dsimp [τΔ]; linarith [P.rate_sum_mul_uniformizationStep,
      mul_pos P.totalArrivalRate_pos P.uniformizationStep_pos]
  have hlam_le1 : P.totalArrivalRate * P.uniformizationStep ≤ 1 := by
    linarith [P.rate_sum_mul_uniformizationStep,
      mul_pos P.maxServiceSwitchRate_pos P.uniformizationStep_pos]
  have hseq_mono : Monotone L := monotone_nat_of_le_succ fun d ↦ by
    have hge1 : 1 ≤ 2 / τΔ := (le_div_iff₀ htd_pos).mpr (by linarith)
    change L d ≤ (2 / τΔ) * (2 * L d + M); nlinarith [hseq_nn d, hM_nn]
  have hdist (d : ℕ) (v : V) (hv : P.graph.dist v P.firstDemandPoint.1 = d) : -L d ≤ h (emp v) := by
    induction d generalizing v with
    | zero =>
      have hemp : emp v = z := by ext <;> simp [emp, z, P.connected.dist_eq_zero_iff.mp hv]
      rw [hemp]; simp [h, L, lowerBoundSeq]
    | succ d ih =>
      have hv_ne : v ≠ P.firstDemandPoint.1 := fun heq ↦ by simp [heq] at hv
      let u := P.shortestPathNext v P.firstDemandPoint.1
      have hadj : P.graph.Adj u v := (P.adj_shortestPathNext_of_ne hv_ne).symm
      have hihu := ih u (by have := P.dist_shortestPathNext_add_one hv_ne; dsimp [u] at *; omega)
      have hv_mem : v ∈ P.actionSet (emp u).toAug.toState := P.mem_actionSet_iff.mpr (Or.inr hadj)
      have hbell : h (emp u) ≤ α * P.truncStepExpect m (emp u) v h := by
        have hb := P.truncDiscVal_eq_bellman m hα0.le hα1 (emp u)
        have hf0 : P.holdingCostFn (emp u).toAug.toState = 0 := by simp [emp, P.holdingCostFn_def]
        have hexp_h : P.truncStepExpect m (emp u) v h =
            P.truncStepExpect m (emp u) v (P.truncDiscVal m α) - P.truncDiscVal m α z := by
          simpa [h, sub_eq_add_neg] using
            P.truncStepExpect_add_const m (emp u) v (P.truncDiscVal m α) (-P.truncDiscVal m α z)
        have hVz_nn := P.truncDiscVal_nonneg m hα0.le hα1 z
        have hinf := mul_le_mul_of_nonneg_left (Finset.inf'_le
          (f := fun b ↦ P.truncStepExpect m (emp u) b (P.truncDiscVal m α)) hv_mem) hα0.le
        dsimp [h]; rw [hexp_h]; nlinarith
      have hexp : P.truncStepExpect m (emp u) v h ≤ h (emp u) + P.uniformizationStep *
          (P.totalArrivalRate * (M + L d) + P.switchRate * (h (emp v) - h (emp u))) := by
        rw [P.truncStepExpect_eq_augStepExpect, P.augStepExpect_eq, (emp u).clamp_toAug,
          P.serviceOutTerm_of_ne_loc hadj.ne.symm, add_zero, P.switchOutTerm_of_adj hadj,
          show h (((emp u).toAug.switchNext P v).clamp m) = h (emp v) from
            congr_arg (· - P.truncDiscVal m α z)
              (P.truncDiscVal_wIndep m α (by ext <;> simp [emp]))]
        refine add_le_add_right
          (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) P.uniformizationStep_pos.le) _
        rw [P.totalArrivalRate_def, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (P.lam_pos j).le
        have hcl : (((emp u).toAug.incrQueue P j).clamp m).toAug = (emp u).toAug.incrQueue P j :=
          AugmentedState.clamp_toAug_of_le fun r ↦ by
            by_cases hr : r = j
            · subst hr; simpa [emp] using hm
            · simp [emp, State.incrQueue_queue_ne P _ hr]
        have hub : h (((emp u).toAug.incrQueue P j).clamp m) ≤ M :=
          (hac2 _).trans (by rw [hcl]; exact Finset.le_sup' (f := fun p : V × P.DemandPoint ↦
            P.pollingSuperharmonic ((⟨p.1, P.firstDemandPoint, fun _ ↦ 0⟩ :
              AugmentedState P).incrQueue P p.2)) (Finset.mem_univ (u, j)))
        linarith
      have hstep := hbell.trans (mul_le_mul_of_nonneg_left hexp hα0.le)
      have hc_hu : -L d ≤ (1 - α + α * τΔ) * h (emp u) := by
        have h1 : 0 ≤ 1 - α + α * τΔ := by nlinarith
        have h2 : 1 - α + α * τΔ ≤ 1 := by nlinarith
        have h3 : (1 - α + α * τΔ) * (-L d) ≤ (1 - α + α * τΔ) * h (emp u) :=
          mul_le_mul_of_nonneg_left hihu h1
        have h4 : -L d ≤ (1 - α + α * τΔ) * (-L d) := by nlinarith [hseq_nn d]
        exact h4.trans h3
      have hlam_bd : α * (P.uniformizationStep * (P.totalArrivalRate * (M + L d))) ≤ M + L d := by
        have h1 := mul_le_mul_of_nonneg_right hlam_le1 (add_nonneg hM_nn (hseq_nn d))
        calc α * (P.uniformizationStep * (P.totalArrivalRate * (M + L d)))
            = α * ((P.totalArrivalRate * P.uniformizationStep) * (M + L d)) := by ring
          _ ≤ α * (1 * (M + L d)) := mul_le_mul_of_nonneg_left h1 hα0.le
          _ ≤ M + L d := by nlinarith [hα1.le, hM_nn, hseq_nn d]
      have hmain : -(2 * L d + M) ≤ h (emp v) * (α * τΔ) := by dsimp [τΔ] at *; linarith
      have hdiv := (div_le_iff₀ (mul_pos hα0 htd_pos)).mpr hmain
      have hfrac : (2 * L d + M) / (α * τΔ) ≤ 2 / τΔ * (2 * L d + M) :=
        (div_le_div_of_nonneg_left (by linarith [hseq_nn d]) (by positivity)
          (mul_le_mul_of_nonneg_right hα_half htd_pos.le)).trans_eq (by field_simp [htd_pos.ne'])
      rw [neg_div] at hdiv; change -((2 / τΔ) * (2 * L d + M)) ≤ _; linarith
  have hle_card := hseq_mono (P.graph_dist_le_card s.toAug.loc P.firstDemandPoint.1)
  have hemp_le := P.truncDiscVal_mono_queue_le m hα0.le hα1 (s₁ := emp s.toAug.loc) (s₂ := s) rfl
    fun _ ↦ Nat.zero_le _
  unfold SchedulingNetwork.sennottLowerBound; linarith [hdist _ s.toAug.loc rfl]

/-- **Condition (AC1)** (Eq. 16): average-cost optimality equation and $K$-step lower bound on
$\Psi_m$ for every $m \ge 1$. -/
theorem SchedulingNetwork.sennott_ac1 (P : SchedulingNetwork V) (hρ : P.trafficIntensity < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (g_m : ℝ) (h_m : TruncAugState P m → ℝ),
      0 ≤ g_m ∧ g_m ≤ P.pollingGainBound ∧
      (∀ s₁ s₂ : TruncAugState P m, s₁.toAug.toState = s₂.toAug.toState → h_m s₁ = h_m s₂) ∧
      (∀ s : TruncAugState P m,
        -P.sennottLowerBound ≤ h_m s ∧ h_m s ≤ P.pollingSuperharmonic s.toAug) ∧
      (∀ s : TruncAugState P m, g_m + h_m s = P.holdingCostFn s.toAug.toState +
        (P.actionSet s.toAug.toState).inf' (P.actionSet_nonempty _)
          (fun a ↦ P.truncStepExpect m s a h_m)) ∧
      (∃ C_m : ℝ, ∀ (K : ℕ) (s : TruncAugState P m),
        (K : ℝ) * g_m - C_m ≤ P.truncValIter m K s) := by
  classical
  let αseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n + 2 : ℕ) : ℝ)
  have hα_half (n) : 1 / 2 ≤ αseq n := by
    dsimp [αseq]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) by exact_mod_cast Nat.le_add_left 2 n)]
  have hα1 (n) : αseq n < 1 := by
    dsimp [αseq]; linarith [one_div_pos.mpr (show (0 : ℝ) < ((n + 2 : ℕ) : ℝ) by positivity)]
  have hα0 (n) : 0 < αseq n := by linarith [hα_half n]
  have hα_lim : Filter.Tendsto αseq Filter.atTop (nhds 1) := by
    simpa [αseq, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 2)))
  let z := P.refTruncState m
  let X := Set.Icc (0 : ℝ) P.pollingGainBound ×
    (∀ s : TruncAugState P m, Set.Icc (-P.sennottLowerBound) (P.pollingSuperharmonic s.toAug))
  let seq : ℕ → X := fun n ↦
    (⟨(1 - αseq n) * P.truncDiscVal m (αseq n) z,
      ⟨mul_nonneg (by linarith [hα1 n]) (P.truncDiscVal_nonneg m (hα0 n).le (hα1 n) z),
        (P.sennott_ac2 hρ hm (hα0 n) (hα1 n)).2⟩⟩,
     fun s ↦ ⟨P.truncDiscVal m (αseq n) s - P.truncDiscVal m (αseq n) z,
      ⟨P.sennott_ac3 hρ hm (hα_half n) (hα1 n) s, (P.sennott_ac2 hρ hm (hα0 n) (hα1 n)).1 s⟩⟩)
  obtain ⟨⟨g_sub, h_sub⟩, φ, hφ_mono, hφ_lim⟩ := SeqCompactSpace.tendsto_subseq seq
  let g_m : ℝ := g_sub.1; let h_m : TruncAugState P m → ℝ := fun s ↦ (h_sub s).1
  let αk (k : ℕ) : ℝ := αseq (φ k)
  let hk (k : ℕ) (t : TruncAugState P m) : ℝ :=
    P.truncDiscVal m (αk k) t - P.truncDiscVal m (αk k) z
  have hg_lim : Filter.Tendsto (fun k ↦ (1 - αk k) * P.truncDiscVal m (αk k) z)
      Filter.atTop (nhds g_m) :=
    (continuous_subtype_val.comp continuous_fst).tendsto _ |>.comp hφ_lim
  have hh_lim (s) : Filter.Tendsto (fun k ↦ hk k s) Filter.atTop (nhds (h_m s)) :=
    ((continuous_subtype_val.comp ((continuous_apply s).comp continuous_snd) :
      Continuous fun p : X ↦ (p.2 s).1).tendsto (g_sub, h_sub)).comp hφ_lim
  have hαφ_lim : Filter.Tendsto αk Filter.atTop (nhds 1) := hα_lim.comp hφ_mono.tendsto_atTop
  have hw (s₁ s₂ : TruncAugState P m) (hs : s₁.toAug.toState = s₂.toAug.toState) :
      h_m s₁ = h_m s₂ := tendsto_nhds_unique (hh_lim s₁)
    (by simpa only [hk, P.truncDiscVal_wIndep m _ hs] using hh_lim s₂)
  have hacoe (s : TruncAugState P m) : g_m + h_m s = P.holdingCostFn s.toAug.toState +
      (P.actionSet s.toAug.toState).inf' (P.actionSet_nonempty _)
        (fun a ↦ P.truncStepExpect m s a h_m) := by
    have hrel (k) : (1 - αk k) * P.truncDiscVal m (αk k) z + hk k s =
        P.holdingCostFn s.toAug.toState + αk k * (P.actionSet s.toAug.toState).inf'
          (P.actionSet_nonempty _) (fun a ↦ P.truncStepExpect m s a (hk k)) := by
      have hb := P.truncDiscVal_eq_bellman m (hα0 (φ k)).le (hα1 (φ k)) s
      have hexp_sub (a) : P.truncStepExpect m s a (hk k) =
          P.truncStepExpect m s a (P.truncDiscVal m (αk k)) - P.truncDiscVal m (αk k) z := by
        simpa [hk, sub_eq_add_neg] using P.truncStepExpect_add_const m s a
          (P.truncDiscVal m (αk k)) (-P.truncDiscVal m (αk k) z)
      simp_rw [hexp_sub]
      have hinf_sub : (P.actionSet s.toAug.toState).inf' (P.actionSet_nonempty _)
          (fun a ↦ P.truncStepExpect m s a (P.truncDiscVal m (αk k)) - P.truncDiscVal m (αk k) z) =
          (P.actionSet s.toAug.toState).inf' (P.actionSet_nonempty _)
            (fun a ↦ P.truncStepExpect m s a (P.truncDiscVal m (αk k))) -
            P.truncDiscVal m (αk k) z := by
        refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun a ha ↦
          sub_le_sub_right (Finset.inf'_le _ ha) _)
        obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' (P.actionSet_nonempty s.toAug.toState)
          (fun b ↦ P.truncStepExpect m s b (P.truncDiscVal m (αk k)))
        rw [hmin]; exact Finset.inf'_le _ ha
      rw [hinf_sub]; dsimp [hk, αk] at *; linarith
    have hlhs := hg_lim.add (hh_lim s)
    have hrhs (a) : Filter.Tendsto
        (fun k ↦ P.holdingCostFn s.toAug.toState + αk k * P.truncStepExpect m s a (hk k))
        Filter.atTop (nhds (P.holdingCostFn s.toAug.toState + P.truncStepExpect m s a h_m)) := by
      simpa [one_mul] using
        tendsto_const_nhds.add (hαφ_lim.mul (tendsto_truncStepExpect P m s a hh_lim))
    refine le_antisymm ?_ ?_
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' (P.actionSet_nonempty s.toAug.toState)
        (fun b ↦ P.truncStepExpect m s b h_m); rw [hmin]
      exact le_of_tendsto_of_tendsto hlhs (hrhs a) (Filter.Eventually.of_forall fun k ↦ by
        dsimp only; rw [hrel k]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (Finset.inf'_le _ ha) (hα0 (φ k)).le) _)
    · obtain ⟨a, ha, hfreq⟩ := exists_mem_frequently_of_forall (A := P.actionSet s.toAug.toState)
        (Q := fun k a ↦ (1 - αk k) * P.truncDiscVal m (αk k) z + hk k s =
          P.holdingCostFn s.toAug.toState + αk k * P.truncStepExpect m s a (hk k)) fun k ↦ by
        obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' (P.actionSet_nonempty s.toAug.toState)
          (fun b ↦ P.truncStepExpect m s b (hk k))
        exact ⟨a, ha, by rw [hrel k, hmin]⟩
      linarith [sub_nonpos.mp (le_of_tendsto_of_frequently ((hrhs a).sub hlhs)
        (hfreq.mono fun _ h_eq ↦ sub_nonpos.mpr h_eq.symm.le)),
        Finset.inf'_le (f := fun b ↦ P.truncStepExpect m s b h_m) ha]
  let hmax := Finset.univ.sup' Finset.univ_nonempty h_m
  let hmin := Finset.univ.inf' Finset.univ_nonempty h_m
  refine ⟨g_m, h_m, g_sub.2.1, g_sub.2.2, hw, fun s ↦ (h_sub s).2, hacoe, ⟨hmax - hmin, ?_⟩⟩
  have hK (K : ℕ) (s : TruncAugState P m) :
      (K : ℝ) * g_m + (h_m s - hmax) ≤ P.truncValIter m K s := by
    induction K generalizing s with
    | zero => simp [hmax, sub_nonpos.mpr (Finset.le_sup' h_m (Finset.mem_univ s))]
    | succ K ih =>
      rw [P.truncValIter_succ]
      obtain ⟨a, ha, hmin_a⟩ := Finset.exists_mem_eq_inf' (P.actionSet_nonempty s.toAug.toState)
        (fun b ↦ P.truncStepExpect m s b (P.truncValIter m K)); rw [hmin_a]
      have hexp : P.truncStepExpect m s a h_m + ((K : ℝ) * g_m - hmax) ≤
          P.truncStepExpect m s a (P.truncValIter m K) := by
        rw [← P.truncStepExpect_add_const]
        exact P.truncStepExpect_mono m s a fun t ↦ by linarith [ih t]
      have := Finset.inf'_le (f := fun b ↦ P.truncStepExpect m s b h_m) ha; have := hacoe s
      push_cast; linarith
  intro K s; linarith [hK K s, Finset.inf'_le h_m (Finset.mem_univ s)]
end SennottConditions

section StabilityTheorem
variable {V : Type*} [Fintype V]
private lemma stationaryAvgCost_le_of_acoe (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    {g : ℝ} (hg : 0 ≤ g) {h : State P → ℝ} (hh : ∀ x, 0 ≤ h x)
    (hacoe : ∀ x, g + h x = P.holdingCostFn x + P.stepExpect x (θ x) h) (x : State P) :
    P.stationaryAvgCost θ x ≤ ENNReal.ofReal g := by
  let law (y : State P) := TauCeti.Probability.markovChainLaw (Measure.dirac y) (P.policyKernel θ)
  have hm_cost (k : ℕ) : Measurable fun ω : ℕ → State P ↦ ENNReal.ofReal (P.holdingCostFn (ω k)) :=
    (measurable_of_countable fun z : State P ↦ ENNReal.ofReal (P.holdingCostFn z)).comp
      (measurable_pi_apply k)
  have hT (T : ℕ) (y : State P) :
      ∫⁻ ω, ∑ t ∈ Finset.range T, ENNReal.ofReal (P.holdingCostFn (ω t)) ∂(law y) ≤
        (T : ℝ≥0∞) * ENNReal.ofReal g + ENNReal.ofReal (h y) := by
    induction T generalizing y with
    | zero => simp
    | succ T ih =>
      have hae0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (P.policyKernel θ) y
      have haes : (fun ω : ℕ → State P ↦
          ∑ t ∈ Finset.range (T + 1), ENNReal.ofReal (P.holdingCostFn (ω t))) =ᵐ[law y]
          fun ω ↦ ENNReal.ofReal (P.holdingCostFn y) + ∑ k ∈ Finset.range T,
            ENNReal.ofReal (P.holdingCostFn (TauCeti.Probability.shift (State P) ω k)) :=
        hae0.mono fun ω hω ↦ by
          dsimp only; rw [Finset.sum_range_succ', hω, add_comm]
          simp [TauCeti.Probability.shift_apply]
      rw [lintegral_congr_ae haes, lintegral_add_left measurable_const,
        show ∫⁻ _, ENNReal.ofReal (P.holdingCostFn y) ∂(law y) =
          ENNReal.ofReal (P.holdingCostFn y) by simp]
      have htail : ∫⁻ ω, ∑ k ∈ Finset.range T,
          ENNReal.ofReal (P.holdingCostFn (TauCeti.Probability.shift (State P) ω k)) ∂(law y) ≤
          (T : ℝ≥0∞) * ENNReal.ofReal g + ENNReal.ofReal (P.stepExpect y (θ y) h) := by
        rw [lintegral_shift_markovChainLaw (P.policyKernel θ) y
          (Finset.measurable_sum _ fun k _ ↦ hm_cost k)]
        refine (lintegral_mono fun z ↦ ih z).trans_eq ?_
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; congr 1
        rw [P.policyKernel_def, Kernel.ofPMF_apply, lintegral_countable', P.stepExpect_def]
        simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        exact tsum_pmf_ofReal _ _ _ (P.stepProb_nonneg y _) (P.stepPMF_apply y _)
          (fun _ ↦ P.stepProb_eq_zero_of_notMem_stepSupport) hh
      calc ENNReal.ofReal (P.holdingCostFn y) + _
          ≤ ENNReal.ofReal (P.holdingCostFn y) +
              ((T : ℝ≥0∞) * ENNReal.ofReal g + ENNReal.ofReal (P.stepExpect y (θ y) h)) :=
            add_le_add_right htail _
        _ = (T : ℝ≥0∞) * ENNReal.ofReal g +
              ENNReal.ofReal (P.holdingCostFn y + P.stepExpect y (θ y) h) := by
            rw [← add_assoc, add_comm (ENNReal.ofReal (P.holdingCostFn y)) _, add_assoc,
              ← ENNReal.ofReal_add (P.holdingCostFn_nonneg y)
                (by rw [← P.stepExpect_const y (θ y) 0]; exact P.stepExpect_mono _ _ hh)]
        _ = ((T + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal g + ENNReal.ofReal (h y) := by
            rw [← hacoe y, ENNReal.ofReal_add hg (hh y), Nat.cast_add, Nat.cast_one]; ring
  rw [P.stationaryAvgCost_def, P.avgCost_def]
  have hlim_rhs : Filter.Tendsto (fun T : ℕ ↦ ENNReal.ofReal g + ENNReal.ofReal (h x / (T : ℝ)))
      Filter.atTop (nhds (ENNReal.ofReal g)) := by
    simpa [Function.comp_def] using tendsto_const_nhds.add
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (show Filter.Tendsto (fun T : ℕ ↦ h x / (T : ℝ)) Filter.atTop (nhds 0) from
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  refine (Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨1, fun T hT1 ↦ ?_⟩)).trans
    hlim_rhs.liminf_eq.le
  rw [P.finiteHorizonCost_def, P.policyTrajMeasure_toAdmissible_eq_markovChainLaw]
  calc (∫⁻ ω, ∑ t ∈ Finset.range T, ENNReal.ofReal (P.holdingCostFn (ω t)) ∂(law x)) / (T : ℝ≥0∞)
      ≤ ((T : ℝ≥0∞) * ENNReal.ofReal g + ENNReal.ofReal (h x)) / (T : ℝ≥0∞) :=
        ENNReal.div_le_div_right (hT T x) _
    _ = ENNReal.ofReal g + ENNReal.ofReal (h x / (T : ℝ)) := by
        rw [ENNReal.add_div, mul_comm (T : ℝ≥0∞),
          ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top T),
          ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < T), ENNReal.ofReal_natCast]
private lemma finiteHorizonCost_ge_of_dp (P : SchedulingNetwork V) (π : AdmissiblePolicy P)
    (W : ℕ → State P → ℝ) (hW0 : ∀ y, W 0 y = 0) (hW_nn : ∀ k y, 0 ≤ W k y)
    (hdp : ∀ k y, ∀ a ∈ P.actionSet y, W (k + 1) y ≤ P.holdingCostFn y + P.stepExpect y a (W k))
    (K : ℕ) (x : State P) : ENNReal.ofReal (W K x) ≤ P.finiteHorizonCost π K x := by
  classical
  let μ := P.policyTrajMeasure π x
  let R (t : ℕ) : ℝ≥0∞ := (∫⁻ ω, ∑ s ∈ Finset.range t, ENNReal.ofReal (P.holdingCostFn (ω s)) ∂μ) +
    ∫⁻ ω, ENNReal.ofReal (W (K - t) (ω t)) ∂μ
  have hstep (t : ℕ) (ht : t < K) : R t ≤ R (t + 1) := by
    let k := K - (t + 1); dsimp [R]; simp_rw [Finset.sum_range_succ, show K - t = k + 1 by omega]
    have hm_sum : Measurable fun ω : ℕ → State P ↦
        ∑ s ∈ Finset.range t, ENNReal.ofReal (P.holdingCostFn (ω s)) :=
      Finset.measurable_sum _ fun s _ ↦ (measurable_of_countable fun z : State P ↦
        ENNReal.ofReal (P.holdingCostFn z)).comp (measurable_pi_apply s)
    rw [lintegral_add_left hm_sum, add_assoc]; refine add_le_add_right ?_ _
    have hbind (h : Finset.Iic t → State P) :
        ENNReal.ofReal (W (k + 1) (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) ≤
          ENNReal.ofReal (P.holdingCostFn (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) +
            ∫⁻ z, ENNReal.ofReal (W k z) ∂(π.stepKernel t h) := by
      let y := h ⟨t, Finset.mem_Iic.mpr le_rfl⟩; let p := π.rule t h
      have hkern : ∫⁻ z, ENNReal.ofReal (W k z) ∂(π.stepKernel t h) =
          ∑ a : {a : V // a ∈ P.actionSet y}, p a * ENNReal.ofReal (P.stepExpect y a.1 (W k)) := by
        rw [π.stepKernel_def, Kernel.ofPMF_apply, lintegral_countable']
        have h1 (z : State P) :
            ENNReal.ofReal (W k z) * (p.bind fun a ↦ P.stepPMF y a.1).toMeasure {z} =
            ∑ a : {a : V // a ∈ P.actionSet y},
              p a * (ENNReal.ofReal (W k z) * (P.stepPMF y a.1) z) := by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bind_apply,
            tsum_fintype, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [tsum_congr h1, Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [ENNReal.tsum_mul_left, P.stepExpect_def, tsum_pmf_ofReal _ _ _ (P.stepProb_nonneg y _)
          (P.stepPMF_apply y _) (fun _ ↦ P.stepProb_eq_zero_of_notMem_stepSupport) (hW_nn k)]
      have hp1 : ∑ a : {a : V // a ∈ P.actionSet y}, p a = 1 := by
        have hs := p.tsum_coe; rwa [tsum_fintype] at hs
      rw [hkern, ← mul_one (ENNReal.ofReal (W (k + 1) y)),
        ← mul_one (ENNReal.ofReal (P.holdingCostFn y)), ← hp1, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [mul_comm _ (p a), mul_comm (ENNReal.ofReal (P.holdingCostFn y)) (p a), ← mul_add,
        ← ENNReal.ofReal_add (P.holdingCostFn_nonneg y)
          (by rw [← P.stepExpect_const y a.1 0]; exact P.stepExpect_mono _ _ (hW_nn k))]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hdp k y a.1 a.2)) zero_le
    have hjoint : ∫⁻ ω, ENNReal.ofReal (W k (ω (t + 1))) ∂μ =
        ∫⁻ h, ∫⁻ z, ENNReal.ofReal (W k z) ∂(π.stepKernel t h)
          ∂(μ.map (Preorder.frestrictLe t)) := by
      have hmap := lintegral_map (μ := μ)
        (f := fun q : (Finset.Iic t → State P) × State P ↦ ENNReal.ofReal (W k q.2))
        (measurable_of_countable _)
        ((Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1)))
      rw [← hmap]; dsimp [μ]; rw [P.policyTrajMeasure_def,
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.lintegral_compProd (measurable_of_countable _)]
    have heval (F : State P → ℝ≥0∞) : ∫⁻ ω, F (ω t) ∂μ =
        ∫⁻ h, F (h ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ∂(μ.map (Preorder.frestrictLe t)) := by
      rw [lintegral_map (measurable_of_countable _) (Preorder.measurable_frestrictLe t)]; rfl
    rw [heval (fun y ↦ ENNReal.ofReal (W (k + 1) y)),
      heval (fun y ↦ ENNReal.ofReal (P.holdingCostFn y)), hjoint,
      ← lintegral_add_left (measurable_of_countable _)]; exact lintegral_mono hbind
  have h0K : R 0 ≤ R K := by
    suffices ∀ n ≤ K, R 0 ≤ R n from this K le_rfl
    intro n hn; induction n with
    | zero => exact le_rfl
    | succ n ih => exact (ih (by omega)).trans (hstep n (by omega))
  have hR0 : R 0 = ENNReal.ofReal (W K x) := by
    have hmap := (lintegral_map (f := fun z : State P ↦ ENNReal.ofReal (W K z))
      (measurable_of_countable _) (measurable_pi_apply 0) (μ := μ)).symm
    rw [P.policyTrajMeasure_map_eval_zero, lintegral_dirac] at hmap; simpa [R] using hmap
  rw [← hR0, ← (by simp [R, μ, hW0, P.finiteHorizonCost_def] : R K = P.finiteHorizonCost π K x)]
  exact h0K
private theorem stability_theorem_of_linearOrder [LinearOrder V] (P : SchedulingNetwork V)
    (hρ : P.trafficIntensity < 1) :
    ∃ θ : StationaryPolicy P, P.IsStablePolicy θ ∧ P.IsOptimalStationaryPolicy θ := by
  classical
  choose gSeq hTrunc hspec using fun n : ℕ ↦ P.sennott_ac1 hρ (Nat.le_add_left 1 n)
  let HSeq (n : ℕ) (x : State P) : ℝ := hTrunc n (P.clampState x (n + 1))
  let U_bound (x : State P) : ℝ :=
    (insert (⟨x.loc, P.firstDemandPoint, x.queue⟩ : AugmentedState P)
      ((Finset.range (∑ j, x.queue j + 1)).image fun k ↦ (P.clampState x (k + 1)).toAug)).sup'
      (Finset.insert_nonempty _ _) P.pollingSuperharmonic
  have hH_bounds (n) (x) : -P.sennottLowerBound ≤ HSeq n x ∧ HSeq n x ≤ U_bound x := by
    refine ⟨((hspec n).2.2.2.1 (P.clampState x (n + 1))).1,
      ((hspec n).2.2.2.1 (P.clampState x (n + 1))).2.trans (Finset.le_sup' _ ?_)⟩
    by_cases hn : n < ∑ j, x.queue j + 1
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
    · have hle_j : ∀ j : P.DemandPoint, x.queue j ≤ n + 1 := fun j ↦
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans (by omega)
      have heq : (P.clampState x (n + 1)).toAug = ⟨x.loc, P.firstDemandPoint, x.queue⟩ :=
        AugmentedState.clamp_toAug_of_le hle_j
      rw [heq]; exact Finset.mem_insert_self _ _
  let eAct (x : State P) := Fintype.equivFin {a : V // a ∈ P.actionSet x}
  have ha_ex (n : ℕ) (x : State P) : ∃ a : {a : V // a ∈ P.actionSet x},
      gSeq n + HSeq n x = P.holdingCostFn (P.clampState x (n + 1)).toAug.toState +
        P.stepExpect (P.clampState x (n + 1)).toAug.toState a.1 (HSeq n) := by
    let s := P.clampState x (n + 1)
    obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' (P.actionSet_nonempty s.toAug.toState)
      (fun b ↦ P.truncStepExpect (n + 1) s b (hTrunc n))
    refine ⟨⟨a, by simpa [s, P.mem_actionSet_iff] using ha⟩, ?_⟩; change gSeq n + hTrunc n s = _
    rw [(hspec n).2.2.2.2.1 s, hmin,
      P.truncStepExpect_eq_stepExpect_of_wIndep (n + 1) (hspec n).2.2.1]; rfl
  choose aSeq haSeq using ha_ex
  let Ω := Set.Icc (0 : ℝ) P.pollingGainBound ×
    (∀ x : State P, Set.Icc (-P.sennottLowerBound) (U_bound x)) ×
    (∀ x : State P, Fin (Fintype.card {a : V // a ∈ P.actionSet x}))
  let diagSeq : ℕ → Ω := fun n ↦ (⟨gSeq n, ⟨(hspec n).1, (hspec n).2.1⟩⟩,
    fun x ↦ ⟨HSeq n x, hH_bounds n x⟩, fun x ↦ eAct x (aSeq n x))
  obtain ⟨⟨g_lim, h_lim, idx_lim⟩, ψ, hψ_mono, hψ_lim⟩ := SeqCompactSpace.tendsto_subseq diagSeq
  let gStar : ℝ := g_lim.1; let hStar (x : State P) : ℝ := (h_lim x).1
  let θStar : StationaryPolicy P :=
    ⟨fun x ↦ ((eAct x).symm (idx_lim x)).1, fun x ↦ ((eAct x).symm (idx_lim x)).2⟩
  have hg_tend : Filter.Tendsto (fun j ↦ gSeq (ψ j)) Filter.atTop (nhds gStar) :=
    (continuous_subtype_val.comp continuous_fst).tendsto _ |>.comp hψ_lim
  have hh_tend (x) : Filter.Tendsto (fun j ↦ HSeq (ψ j) x) Filter.atTop (nhds (hStar x)) :=
    ((continuous_subtype_val.comp ((continuous_apply x).comp (continuous_fst.comp continuous_snd)) :
      Continuous fun ω : Ω ↦ (ω.2.1 x).1).tendsto (g_lim, h_lim, idx_lim)).comp hψ_lim
  have hact_ev (x) : ∀ᶠ j in Filter.atTop, (aSeq (ψ j) x).1 = θStar x := by
    have hp : Continuous fun ω : Ω ↦ ω.2.2 x :=
      (continuous_apply x).comp (continuous_snd.comp continuous_snd)
    refine (((hp.tendsto (g_lim, h_lim, idx_lim)).comp hψ_lim).eventually
      ((isOpen_discrete ({idx_lim x} : Set _)).mem_nhds rfl)).mono fun j hj ↦ ?_
    simpa [θStar] using congr_arg Subtype.val ((eAct x).eq_symm_apply.mpr hj)
  have hacoe_star (x : State P) :
      gStar + hStar x = P.holdingCostFn x + P.stepExpect x (θStar x) hStar := by
    have hev : ∀ᶠ j in Filter.atTop, gSeq (ψ j) + HSeq (ψ j) x =
        P.holdingCostFn x + P.stepExpect x (θStar x) (HSeq (ψ j)) := by
      filter_upwards [hact_ev x, Filter.eventually_ge_atTop (∑ i, x.queue i)] with j hj hM
      have hψj : j ≤ ψ j := hψ_mono.id_le j
      have hle_k : ∀ k : P.DemandPoint, x.queue k ≤ ψ j + 1 := fun k ↦
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans (by omega)
      have hcl : (P.clampState x (ψ j + 1)).toAug.toState = x := by
        ext; exacts [rfl, min_eq_left (hle_k _)]
      have heq := haSeq (ψ j) x; rw [hcl, hj] at heq; exact heq
    have hrhs_lim : Filter.Tendsto
        (fun j ↦ P.holdingCostFn x + P.stepExpect x (θStar x) (HSeq (ψ j))) Filter.atTop
        (nhds (P.holdingCostFn x + P.stepExpect x (θStar x) hStar)) := by
      simp only [P.stepExpect_def]
      exact tendsto_const_nhds.add (tendsto_sum_finset (P.stepSupport x (θStar x)) fun y _ ↦
        tendsto_const_nhds.mul (hh_tend y))
    exact tendsto_nhds_unique (hg_tend.add (hh_tend x))
      (hrhs_lim.congr' (hev.mono fun _ h ↦ h.symm))
  have hub_star (x : State P) : P.stationaryAvgCost θStar x ≤ ENNReal.ofReal gStar :=
    stationaryAvgCost_le_of_acoe P θStar g_lim.2.1 (h := fun y ↦ hStar y + P.sennottLowerBound)
      (fun y ↦ by linarith [(h_lim y).2.1])
      (fun y ↦ by rw [P.stepExpect_add, P.stepExpect_const]; linarith [hacoe_star y]) x
  have hlb_star (π : AdmissiblePolicy P) (x : State P) :
      ENNReal.ofReal gStar ≤ P.avgCost π x := by
    have hlb_n (n : ℕ) : ENNReal.ofReal (gSeq n) ≤ P.avgCost π x := by
      let m := n + 1; let W (k : ℕ) (y : State P) : ℝ := P.truncValIter m k (P.clampState y m)
      have hW_nn (k) (y) : 0 ≤ W k y := by
        induction k with | zero => simp [W] | succ k ih => exact ih.trans (stab_prop1 P m k _)
      have hW_mono (k) (z) (i) : W k z ≤ W k (z.incrQueue P i) := by
        rcases P.clampState_incrQueue_cases z m i with ⟨hi, heq⟩ | heq <;> dsimp [W] <;> rw [heq]
        exact stab_prop2 P m k (P.clampState z m) i hi
      have hdp (k) (y) (a) (ha : a ∈ P.actionSet y) :
          W (k + 1) y ≤ P.holdingCostFn y + P.stepExpect y a (W k) := by
        dsimp [W]; rw [P.truncValIter_succ]
        have hf : P.holdingCostFn (P.clampState y m).toAug.toState ≤ P.holdingCostFn y := by
          rw [P.holdingCostFn_def, P.holdingCostFn_def]
          exact Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) (P.cost_pos i).le
        refine add_le_add hf ((Finset.inf'_le _ (by simpa [P.mem_actionSet_iff] using ha)).trans ?_)
        rw [P.truncStepExpect_eq_stepExpect_of_wIndep m (fun t₁ t₂ h ↦ stab_prop4 P m k t₁ t₂ h)]
        exact P.stepExpect_mono_queue_le (x := (P.clampState y m).toAug.toState) (y := y) rfl
          (fun _ ↦ min_le_left _ _) a (hW_mono k)
      obtain ⟨C_n, hC_n⟩ := (hspec n).2.2.2.2.2
      have hlim_lhs : Filter.Tendsto (fun K : ℕ ↦ ENNReal.ofReal (gSeq n - C_n / (K : ℝ)))
          Filter.atTop (nhds (ENNReal.ofReal (gSeq n))) := by
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
      rw [P.avgCost_def, ← hlim_lhs.liminf_eq]
      refine Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨1, fun K _ ↦ ?_⟩)
      have hK_pos : (0 : ℝ) < K := by positivity
      calc ENNReal.ofReal (gSeq n - C_n / (K : ℝ))
          = ENNReal.ofReal (((K : ℝ) * gSeq n - C_n) / (K : ℝ)) := by
            congr 1; field_simp [hK_pos.ne']
        _ = ENNReal.ofReal ((K : ℝ) * gSeq n - C_n) / (K : ℝ≥0∞) := by
            rw [ENNReal.ofReal_div_of_pos hK_pos, ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (W K x) / (K : ℝ≥0∞) :=
            ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (hC_n K (P.clampState x m))) _
        _ ≤ P.finiteHorizonCost π K x / (K : ℝ≥0∞) :=
            ENNReal.div_le_div_right (finiteHorizonCost_ge_of_dp P π W
              (fun y ↦ P.truncValIter_zero m (P.clampState y m)) hW_nn hdp K x) _
    exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg_tend)
      (Filter.Eventually.of_forall fun j ↦ hlb_n (ψ j))
  refine ⟨θStar,
    (P.isStablePolicy_iff θStar).mpr ⟨gStar, g_lim.2.1, fun x ↦ le_antisymm (hub_star x) ?_⟩,
    (P.isOptimalStationaryPolicy_iff θStar).mpr fun π x ↦ (hub_star x).trans (hlb_star π x)⟩
  rw [P.stationaryAvgCost_def]; exact hlb_star θStar.toAdmissible x
end StabilityTheorem

/-- **Theorem 2.2**: under the natural stability condition
$\rho = \sum_{i \in D} \lambda_i / \mu_i < 1$, there exists a deterministic stationary policy
$\theta^*$ that stabilizes the system and is long-run average-cost optimal among all admissible
policies. -/
theorem SchedulingNetwork.stability_theorem {V : Type*} [Fintype V]
    (P : SchedulingNetwork V) (hρ : P.trafficIntensity < 1) :
    ∃ θ : StationaryPolicy P, P.IsStablePolicy θ ∧ P.IsOptimalStationaryPolicy θ := by
  classical
  exact @stability_theorem_of_linearOrder V _
    (LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective) P hρ
end Papers.arxiv_2509_06578
