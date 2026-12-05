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

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import Papers.arxiv_2509_06578.HeuristicDefs

/-!
# Stationary Trajectory Expectations and Reset-Rank Switching-Time Bounds

One-step expectation recurrences along stationary Markov chain trajectories and superharmonic
hitting-time upper and exact bounds for demand-point arrival times (`arXiv:2509.06578`).

## Main declarations

* `Papers.arxiv_2509_06578.SchedulingNetwork.integrable_eval_stationary`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.integral_eval_zero_stationary`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.integral_eval_succ_stationary`: finite-support
  integrability and one-step expectation recurrence under stationary policies.
* `Papers.arxiv_2509_06578.SchedulingNetwork.demandHittingSteps`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.expectedSwitchTime`: discrete demand-point hitting
  step count and expected continuous switching time under the $K$-stop heuristic.
* `Papers.arxiv_2509_06578.SchedulingNetwork.expectedPolicySwitchTime_le_of_rank`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.expectedPolicySwitchTime_lt_of_rank_two_le`,
  `Papers.arxiv_2509_06578.SchedulingNetwork.expectedPolicySwitchTime_eq_inv_switchRate`:
  reset-rank hitting-time upper bound, strictness for $R \ge 2$, and exact value at $R = 1$.

## Source correspondence

* Section 3.2, Corollary `\label{pathwise_corollary}`, and Appendix D.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06578

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Topology

section StationaryExpectation

variable {V : Type*} [Fintype V]

private noncomputable def iterStepSupport (P : SchedulingNetwork V) (θ : StationaryPolicy P) :
    ℕ → State P → Finset (State P)
  | 0, x => by classical exact {x}
  | t + 1, x => by classical exact (iterStepSupport P θ t x).biUnion fun y ↦ P.stepSupport y (θ y)

private lemma map_eval_singleton_eq_zero_of_notMem (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) :
    ∀ (t : ℕ) (z : State P), z ∉ iterStepSupport P θ t x →
      ((P.policyTrajMeasure θ.toAdmissible x).map (fun ω ↦ ω t)) {z} = 0
  | 0, z, hz => by
    classical
    rw [P.policyTrajMeasure_map_eval_zero]
    simp [show z ≠ x from fun h ↦ hz (by simp [iterStepSupport, h])]
  | t + 1, z, hz => by
    classical
    rw [P.policyTrajMeasure_toAdmissible_eq_markovChainLaw,
      TauCeti.Probability.markovChainLaw_map_eval_succ,
      ← P.policyTrajMeasure_toAdmissible_eq_markovChainLaw,
      Measure.bind_apply (measurableSet_singleton z) (Kernel.aemeasurable _), lintegral_countable']
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    by_cases hy : y ∈ iterStepSupport P θ t x
    · rw [P.policyKernel_apply_singleton, P.stepProb_eq_zero_of_notMem_stepSupport
        (fun hm ↦ hz (Finset.mem_biUnion.mpr ⟨y, hy, hm⟩)), ENNReal.ofReal_zero, zero_mul]
    · rw [map_eval_singleton_eq_zero_of_notMem P θ x t y hy, mul_zero]

private lemma integrable_and_integral_finset_sum {ι Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (S : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ y ∈ S, Integrable (f y) ν) :
    Integrable (fun z ↦ ∑ y ∈ S, f y z) ν ∧ ∫ z, (∑ y ∈ S, f y z) ∂ν = ∑ y ∈ S, ∫ z, f y z ∂ν := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs := ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)
    have h1 := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]; exact ⟨h1.add hs.1, by rw [integral_add h1 hs.1, hs.2]⟩

private lemma integrable_and_integral_of_supported {P : SchedulingNetwork V}
    {S : Finset (State P)} {ν : Measure (State P)} [IsFiniteMeasure ν]
    (hsupp : ∀ z ∉ S, ν {z} = 0) (g : State P → ℝ) :
    Integrable g ν ∧ ∫ z, g z ∂ν = ∑ y ∈ S, (ν {y}).toReal * g y := by
  classical
  let gS : State P → ℝ := fun z ↦ ∑ y ∈ S, ({y} : Set (State P)).indicator (fun _ ↦ g y) z
  have hcompl : ν (S : Set (State P))ᶜ = 0 := by
    rw [← lintegral_indicator_one (MeasurableSet.compl S.measurableSet), lintegral_countable']
    exact tsum_eq_zero_iff.mpr fun z ↦ by by_cases hz : z ∈ S <;> simp [hz, hsupp z]
  have hae : g =ᵐ[ν] gS := by
    change ∀ᵐ z ∂ν, g z = gS z; rw [ae_iff]; refine measure_mono_null (fun z hz ↦ ?_) hcompl
    by_contra hmem; apply hz; simp only [gS, Set.indicator_apply, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq S z, ite_eq_left (Finset.mem_coe.mp (Set.not_notMem.mp hmem))]
  have hsum := integrable_and_integral_finset_sum (ν := ν) S
    (fun y ↦ ({y} : Set (State P)).indicator (fun _ ↦ g y))
    (fun y _ ↦ (integrable_const (g y)).indicator (measurableSet_singleton y))
  refine ⟨hsum.1.congr hae.symm, (integral_congr_ae hae).trans (hsum.2.trans ?_)⟩
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [integral_indicator_const _ (measurableSet_singleton y), smul_eq_mul, Measure.real]

/-- Finite-support integrability of any observable $g(\mathbf{x}(t))$ under a stationary policy. -/
lemma SchedulingNetwork.integrable_eval_stationary (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) (t : ℕ) (g : State P → ℝ) :
    Integrable (fun ω ↦ g (ω t)) (P.policyTrajMeasure θ.toAdmissible x) :=
  (integrable_map_measure (measurable_of_countable g).aestronglyMeasurable
    (measurable_pi_apply t).aemeasurable).mp
    (integrable_and_integral_of_supported (map_eval_singleton_eq_zero_of_notMem P θ x t) g).1

/-- Time-zero expectation $\mathbb{E}_\theta[g(\mathbf{x}(0)) \mid \mathbf{x}(0) = \mathbf{x}] =
g(\mathbf{x})$. -/
lemma SchedulingNetwork.integral_eval_zero_stationary (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) (g : State P → ℝ) :
    ∫ ω, g (ω 0) ∂(P.policyTrajMeasure θ.toAdmissible x) = g x := by
  rw [← integral_map (measurable_pi_apply 0).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable, P.policyTrajMeasure_map_eval_zero,
    integral_dirac]

/-- One-step expectation recurrence $\mathbb{E}_\theta[g(\mathbf{x}(t + 1))] =
\mathbb{E}_\theta[(\mathcal{P}_\theta g)(\mathbf{x}(t))]$ under a stationary policy. -/
lemma SchedulingNetwork.integral_eval_succ_stationary (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) (t : ℕ) (g : State P → ℝ) :
    ∫ ω, g (ω (t + 1)) ∂(P.policyTrajMeasure θ.toAdmissible x) =
      ∫ ω, P.stepExpect (ω t) (θ (ω t)) g ∂(P.policyTrajMeasure θ.toAdmissible x) := by
  classical
  let μ := P.policyTrajMeasure θ.toAdmissible x
  let νt := μ.map (fun ω ↦ ω t); let νs := μ.map (fun ω ↦ ω (t + 1))
  have hInt_t := integrable_and_integral_of_supported
    (map_eval_singleton_eq_zero_of_notMem P θ x t) (fun y ↦ P.stepExpect y (θ y) g)
  have hInt_s := integrable_and_integral_of_supported
    (map_eval_singleton_eq_zero_of_notMem P θ x (t + 1)) g
  have hm_s : Measurable (fun ω : ℕ → State P ↦ ω (t + 1)) := measurable_pi_apply (t + 1)
  have hm_t : Measurable (fun ω : ℕ → State P ↦ ω t) := measurable_pi_apply t
  rw [(integral_map hm_s.aemeasurable (measurable_of_countable g).aestronglyMeasurable).symm,
    (integral_map hm_t.aemeasurable
      (measurable_of_countable (fun y ↦ P.stepExpect y (θ y) g)).aestronglyMeasurable).symm,
    hInt_s.2, hInt_t.2]
  have hνs_apply : ∀ z : State P, (νs {z}).toReal =
      ∑ y ∈ iterStepSupport P θ t x, (νt {y}).toReal * P.stepProb y (θ y) z := fun z ↦ by
    have hbind : νs {z} = ∑ y ∈ iterStepSupport P θ t x,
        νt {y} * ENNReal.ofReal (P.stepProb y (θ y) z) := by
      change ((P.policyTrajMeasure θ.toAdmissible x).map (fun ω ↦ ω (t + 1))) {z} = _
      rw [P.policyTrajMeasure_toAdmissible_eq_markovChainLaw,
        TauCeti.Probability.markovChainLaw_map_eval_succ,
        ← P.policyTrajMeasure_toAdmissible_eq_markovChainLaw,
        Measure.bind_apply (measurableSet_singleton z) (Kernel.aemeasurable _),
        lintegral_countable', tsum_eq_sum]
      · exact Finset.sum_congr rfl fun y _ ↦ by rw [P.policyKernel_apply_singleton, mul_comm]
      · intro y hy; rw [map_eval_singleton_eq_zero_of_notMem P θ x t y hy, mul_zero]
    rw [hbind, ENNReal.toReal_sum (fun y _ ↦
      ENNReal.mul_ne_top (measure_ne_top νt {y}) ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (P.stepProb_nonneg y (θ y) z)]
  change ∑ z ∈ iterStepSupport P θ (t + 1) x, (νs {z}).toReal * g z =
    ∑ y ∈ iterStepSupport P θ t x, (νt {y}).toReal * P.stepExpect y (θ y) g
  simp_rw [hνs_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [P.stepExpect_def, Finset.mul_sum, Finset.sum_congr rfl fun z _ ↦ (mul_assoc _ _ _).symm]
  exact (Finset.sum_subset (fun z hz ↦ Finset.mem_biUnion.mpr ⟨y, hy, hz⟩) fun z _ hz ↦ by
    rw [P.stepProb_eq_zero_of_notMem_stepSupport hz]; ring).symm

end StationaryExpectation

section HittingTimeBound

variable {V : Type*} [Fintype V]

/-- Discrete number of uniformized steps until the server first occupies a demand point $j \in D$,
valued in $\mathbb{N}_\infty$. -/
noncomputable def SchedulingNetwork.demandHittingSteps (P : SchedulingNetwork V)
    (ω : ℕ → State P) : ℕ∞ :=
  ⨅ t ∈ {t : ℕ | (ω t).loc ∈ P.demandPoints}, (t : ℕ∞)

lemma SchedulingNetwork.demandHittingSteps_def (P : SchedulingNetwork V) (ω : ℕ → State P) :
    P.demandHittingSteps ω = ⨅ t ∈ {t : ℕ | (ω t).loc ∈ P.demandPoints}, (t : ℕ∞) := by
  rfl

/-- Expected continuous time $\mathbb{E}_\theta[T_{\mathrm{switch}}]$ until hitting $D$ under a
stationary policy $\theta$. -/
noncomputable def SchedulingNetwork.expectedPolicySwitchTime (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) : ℝ≥0∞ :=
  ENNReal.ofReal P.uniformizationStep *
    ∫⁻ ω, (P.demandHittingSteps ω : ℝ≥0∞) ∂(P.policyTrajMeasure θ.toAdmissible x)

lemma SchedulingNetwork.expectedPolicySwitchTime_def (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) :
    P.expectedPolicySwitchTime θ x = ENNReal.ofReal P.uniformizationStep *
      ∫⁻ ω, (P.demandHittingSteps ω : ℝ≥0∞) ∂(P.policyTrajMeasure θ.toAdmissible x) := by
  rfl

/-- Expected continuous time $\mathbb{E}[T_{\mathrm{switch}}]$ until the server reaches a demand
point under the $K$-stop heuristic policy (Corollary 3.4). -/
noncomputable def SchedulingNetwork.expectedSwitchTime [LinearOrder V] (P : SchedulingNetwork V)
    (K : ℕ) (x : State P) : ℝ≥0∞ :=
  ENNReal.ofReal P.uniformizationStep *
    ∫⁻ ω, (P.demandHittingSteps ω : ℝ≥0∞)
      ∂(P.policyTrajMeasure (P.kStopPolicy K).toAdmissible x)

lemma SchedulingNetwork.expectedSwitchTime_def [LinearOrder V] (P : SchedulingNetwork V) (K : ℕ)
    (x : State P) :
    P.expectedSwitchTime K x = ENNReal.ofReal P.uniformizationStep *
      ∫⁻ ω, (P.demandHittingSteps ω : ℝ≥0∞)
        ∂(P.policyTrajMeasure (P.kStopPolicy K).toAdmissible x) := by
  rfl

lemma SchedulingNetwork.expectedSwitchTime_eq_expectedPolicySwitchTime [LinearOrder V]
    (P : SchedulingNetwork V) (K : ℕ) (x : State P) :
    P.expectedSwitchTime K x = P.expectedPolicySwitchTime (P.kStopPolicy K) x := by
  rfl

private noncomputable def demandHittingStepsTrunc (P : SchedulingNetwork V) :
    ℕ → (ℕ → State P) → ℕ
  | 0, _ => 0
  | n + 1, ω => by
    classical
    exact if (ω 0).loc ∈ P.demandPoints then 0
      else 1 + demandHittingStepsTrunc P n (TauCeti.Probability.shift (State P) ω)

private lemma demandHittingStepsTrunc_succ (P : SchedulingNetwork V) (n : ℕ) (ω : ℕ → State P) :
    demandHittingStepsTrunc P (n + 1) ω = by
      classical
      exact if (ω 0).loc ∈ P.demandPoints then 0
        else 1 + demandHittingStepsTrunc P n (TauCeti.Probability.shift (State P) ω) := by
  rfl

private lemma measurable_demandHittingStepsTrunc (P : SchedulingNetwork V) :
    ∀ n : ℕ, Measurable (demandHittingStepsTrunc P n)
  | 0 => measurable_const
  | n + 1 => by
    classical
    have hm0 : Measurable (fun ω : ℕ → State P ↦ ω 0) := measurable_pi_apply 0
    have hset : MeasurableSet {ω : ℕ → State P | (ω 0).loc ∈ P.demandPoints} :=
      hm0 (.of_discrete : MeasurableSet {x : State P | x.loc ∈ P.demandPoints})
    exact Measurable.ite hset measurable_const
      (measurable_const.add ((measurable_demandHittingStepsTrunc P n).comp
        TauCeti.Probability.measurable_shift))

private lemma demandHittingStepsTrunc_le_succ (P : SchedulingNetwork V) :
    ∀ (n : ℕ) (ω : ℕ → State P),
      demandHittingStepsTrunc P n ω ≤ demandHittingStepsTrunc P (n + 1) ω
  | 0, _ => Nat.zero_le _
  | n + 1, ω => by
    classical
    rw [demandHittingStepsTrunc_succ P (n + 1) ω, demandHittingStepsTrunc_succ P n ω]
    split_ifs
    · exact le_rfl
    · exact Nat.add_le_add_left (demandHittingStepsTrunc_le_succ P n _) 1

private lemma demandHittingStepsTrunc_mono (P : SchedulingNetwork V) :
    Monotone (demandHittingStepsTrunc P) :=
  monotone_nat_of_le_succ fun n ω ↦ demandHittingStepsTrunc_le_succ P n ω

private lemma demandHittingStepsTrunc_le (P : SchedulingNetwork V) :
    ∀ (n : ℕ) (ω : ℕ → State P), demandHittingStepsTrunc P n ω ≤ n
  | 0, _ => le_rfl
  | n + 1, ω => by
    classical
    rw [demandHittingStepsTrunc_succ]
    split_ifs
    · exact Nat.zero_le _
    · have := demandHittingStepsTrunc_le P n (TauCeti.Probability.shift (State P) ω); omega

private lemma cast_demandHittingStepsTrunc_le (P : SchedulingNetwork V) :
    ∀ (n : ℕ) (ω : ℕ → State P), (demandHittingStepsTrunc P n ω : ℕ∞) ≤ P.demandHittingSteps ω := by
  intro n ω; rw [P.demandHittingSteps_def]; refine le_iInf₂ fun t ht ↦ ?_
  induction n generalizing ω t with
  | zero => simp [demandHittingStepsTrunc]
  | succ n ih =>
    classical
    rw [demandHittingStepsTrunc_succ]
    split_ifs with h0
    · simp
    · cases t with
      | zero => exact absurd ht h0
      | succ t' =>
        have ht' : (TauCeti.Probability.shift (State P) ω t').loc ∈ P.demandPoints := by
          simpa [TauCeti.Probability.shift_apply] using ht
        have hle := ih (TauCeti.Probability.shift (State P) ω) t' ht'
        calc ((1 + demandHittingStepsTrunc P n (TauCeti.Probability.shift (State P) ω) : ℕ) : ℕ∞)
            = 1 + (demandHittingStepsTrunc P n (TauCeti.Probability.shift (State P) ω) : ℕ∞) := by
              push_cast; rfl
          _ ≤ 1 + (t' : ℕ∞) := add_le_add_right hle 1
          _ = ((t' + 1 : ℕ) : ℕ∞) := by push_cast; ring

private lemma demandHittingStepsTrunc_eq_of_first_hit (P : SchedulingNetwork V) :
    ∀ (k : ℕ) (ω : ℕ → State P), (ω k).loc ∈ P.demandPoints →
      (∀ s < k, (ω s).loc ∉ P.demandPoints) → demandHittingStepsTrunc P (k + 1) ω = k
  | 0, ω, hk, _ => by
    classical rw [demandHittingStepsTrunc_succ, ite_eq_left hk]
  | k + 1, ω, hk, hprev => by
    classical
    rw [demandHittingStepsTrunc_succ P (k + 1) ω, ite_eq_right (hprev 0 (Nat.zero_lt_succ k))]
    have hk' : (TauCeti.Probability.shift (State P) ω k).loc ∈ P.demandPoints := by
      simpa [TauCeti.Probability.shift_apply] using hk
    have hprev' : ∀ s < k, (TauCeti.Probability.shift (State P) ω s).loc ∉ P.demandPoints :=
      fun s hs ↦ by simpa [TauCeti.Probability.shift_apply] using hprev (s + 1) (by omega)
    rw [demandHittingStepsTrunc_eq_of_first_hit P k _ hk' hprev']; omega

private lemma demandHittingStepsTrunc_eq_self_of_never (P : SchedulingNetwork V) :
    ∀ (n : ℕ) (ω : ℕ → State P), (∀ s, (ω s).loc ∉ P.demandPoints) →
      demandHittingStepsTrunc P n ω = n
  | 0, _, _ => rfl
  | n + 1, ω, hnever => by
    classical
    rw [demandHittingStepsTrunc_succ, ite_eq_right (hnever 0),
      demandHittingStepsTrunc_eq_self_of_never P n _ fun s ↦ by
        simpa [TauCeti.Probability.shift_apply] using hnever (s + 1)]
    omega

private lemma iSup_demandHittingStepsTrunc_eq (P : SchedulingNetwork V) (ω : ℕ → State P) :
    (⨆ n : ℕ, (demandHittingStepsTrunc P n ω : ℝ≥0∞)) = (P.demandHittingSteps ω : ℝ≥0∞) := by
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · simpa only [ENat.toENNReal_coe] using
      ENat.toENNReal_mono (cast_demandHittingStepsTrunc_le P n ω)
  · classical
    by_cases hex : ∃ t : ℕ, (ω t).loc ∈ P.demandPoints
    · let t₀ := Nat.find hex
      have ht₀ : (ω t₀).loc ∈ P.demandPoints := Nat.find_spec hex
      have hprev : ∀ s < t₀, (ω s).loc ∉ P.demandPoints := fun s hs ↦ Nat.find_min hex hs
      have hle_t₀ : P.demandHittingSteps ω ≤ (t₀ : ℕ∞) := by
        rw [P.demandHittingSteps_def]; exact biInf_le _ ht₀
      calc (P.demandHittingSteps ω : ℝ≥0∞)
          ≤ ((t₀ : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono hle_t₀
        _ = (demandHittingStepsTrunc P (t₀ + 1) ω : ℝ≥0∞) := by
          rw [ENat.toENNReal_coe, demandHittingStepsTrunc_eq_of_first_hit P t₀ ω ht₀ hprev]
        _ ≤ ⨆ n : ℕ, (demandHittingStepsTrunc P n ω : ℝ≥0∞) :=
          le_iSup (fun n : ℕ ↦ (demandHittingStepsTrunc P n ω : ℝ≥0∞)) (t₀ + 1)
    · push Not at hex
      have hsup : (⨆ n : ℕ, (demandHittingStepsTrunc P n ω : ℝ≥0∞)) = ⊤ := by
        simp_rw [demandHittingStepsTrunc_eq_self_of_never P _ ω hex]
        exact ENNReal.iSup_natCast
      rw [hsup]; exact le_top

private noncomputable def truncHittingLintegral (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (n : ℕ) (x : State P) : ℝ≥0∞ :=
  ∫⁻ ω, (demandHittingStepsTrunc P n ω : ℝ≥0∞) ∂(P.policyTrajMeasure θ.toAdmissible x)

private lemma truncHittingLintegral_ne_top (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (n : ℕ) (x : State P) : truncHittingLintegral P θ n x ≠ ⊤ := by
  have hle : truncHittingLintegral P θ n x ≤ n := by
    calc ∫⁻ ω, (demandHittingStepsTrunc P n ω : ℝ≥0∞) ∂(P.policyTrajMeasure θ.toAdmissible x)
        ≤ ∫⁻ _, (n : ℝ≥0∞) ∂(P.policyTrajMeasure θ.toAdmissible x) :=
          lintegral_mono fun ω ↦ Nat.cast_le.mpr (demandHittingStepsTrunc_le P n ω)
      _ = n := by simp
  exact (lt_of_le_of_lt hle (ENNReal.natCast_lt_top n)).ne

private noncomputable def truncHittingExpect (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (n : ℕ) (x : State P) : ℝ :=
  (truncHittingLintegral P θ n x).toReal

private lemma measurable_coe_demandHittingStepsTrunc (P : SchedulingNetwork V) (n : ℕ) :
    Measurable fun ω : ℕ → State P ↦ (demandHittingStepsTrunc P n ω : ℝ≥0∞) :=
  (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_demandHittingStepsTrunc P n)

private lemma expectedPolicySwitchTime_eq_iSup (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) :
    P.expectedPolicySwitchTime θ x =
      ⨆ n : ℕ, ENNReal.ofReal (P.uniformizationStep * truncHittingExpect P θ n x) := by
  rw [P.expectedPolicySwitchTime_def]
  simp_rw [← iSup_demandHittingStepsTrunc_eq P]
  rw [lintegral_iSup (measurable_coe_demandHittingStepsTrunc P)
    (fun m n hmn ω ↦ Nat.cast_le.mpr (demandHittingStepsTrunc_mono P hmn ω)), ENNReal.mul_iSup]
  refine iSup_congr fun n ↦ ?_
  rw [ENNReal.ofReal_mul P.uniformizationStep_pos.le, truncHittingExpect,
    ENNReal.ofReal_toReal (truncHittingLintegral_ne_top P θ n x)]; rfl

private lemma lintegral_shift_stationary (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) {f : (ℕ → State P) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (TauCeti.Probability.shift (State P) ω)
        ∂(P.policyTrajMeasure θ.toAdmissible x)) =
      ∑ y ∈ P.stepSupport x (θ x), ENNReal.ofReal (P.stepProb x (θ x) y) *
        ∫⁻ ω, f ω ∂(P.policyTrajMeasure θ.toAdmissible y) := by
  classical
  rw [← lintegral_map hf TauCeti.Probability.measurable_shift,
    P.policyTrajMeasure_toAdmissible_eq_markovChainLaw]
  change (∫⁻ ω, f ω ∂((TauCeti.Probability.markovChainLaw (Measure.dirac x) (P.policyKernel θ)).map
    (TauCeti.Probability.shift (State P))^[1])) = _
  rw [Measure.markovChainLaw_map_shift_iterate (ν := Measure.dirac x) (κ := P.policyKernel θ) 1,
    pow_one, Measure.dirac_bind (Kernel.measurable _) x, Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable, lintegral_countable',
    tsum_eq_sum]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Kernel.markovChainKernel_apply, ← P.policyTrajMeasure_toAdmissible_eq_markovChainLaw,
      P.policyKernel_apply_singleton, mul_comm]
  · intro y hy
    rw [P.policyKernel_apply_singleton, P.stepProb_eq_zero_of_notMem_stepSupport hy,
      ENNReal.ofReal_zero, mul_zero]

private lemma truncHittingExpect_zero (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (x : State P) : truncHittingExpect P θ 0 x = 0 := by
  simp [truncHittingExpect, truncHittingLintegral, demandHittingStepsTrunc]

private lemma truncHittingExpect_succ_of_mem (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (n : ℕ) {x : State P} (hx : x.loc ∈ P.demandPoints) :
    truncHittingExpect P θ (n + 1) x = 0 := by
  classical
  have hae : ∀ᵐ ω ∂(P.policyTrajMeasure θ.toAdmissible x),
      (demandHittingStepsTrunc P (n + 1) ω : ℝ≥0∞) = 0 := by
    rw [P.policyTrajMeasure_toAdmissible_eq_markovChainLaw]
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (P.policyKernel θ) x]
      with ω hω
    rw [demandHittingStepsTrunc_succ, hω, ite_eq_left hx, Nat.cast_zero]
  simp only [truncHittingExpect, truncHittingLintegral, lintegral_congr_ae hae, lintegral_zero,
    ENNReal.toReal_zero]

private lemma truncHittingExpect_succ_of_notMem (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (n : ℕ) {x : State P} (hx : x.loc ∉ P.demandPoints) :
    truncHittingExpect P θ (n + 1) x = 1 + P.stepExpect x (θ x) (truncHittingExpect P θ n) := by
  classical
  have hae : ∀ᵐ ω ∂(P.policyTrajMeasure θ.toAdmissible x),
      (demandHittingStepsTrunc P (n + 1) ω : ℝ≥0∞) =
        1 + (demandHittingStepsTrunc P n (TauCeti.Probability.shift (State P) ω) : ℝ≥0∞) := by
    rw [P.policyTrajMeasure_toAdmissible_eq_markovChainLaw]
    filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (P.policyKernel θ) x]
      with ω hω
    rw [demandHittingStepsTrunc_succ, hω, ite_eq_right hx, Nat.cast_add, Nat.cast_one]
  have hl : truncHittingLintegral P θ (n + 1) x = 1 +
      ∑ y ∈ P.stepSupport x (θ x),
        ENNReal.ofReal (P.stepProb x (θ x) y) * truncHittingLintegral P θ n y := by
    rw [truncHittingLintegral, lintegral_congr_ae hae, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one,
      lintegral_shift_stationary P θ x (measurable_coe_demandHittingStepsTrunc P n)]
    rfl
  have hsum_ne : (∑ y ∈ P.stepSupport x (θ x),
      ENNReal.ofReal (P.stepProb x (θ x) y) * truncHittingLintegral P θ n y) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun y _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (truncHittingLintegral_ne_top P θ n y)
  rw [truncHittingExpect, hl, ENNReal.toReal_add ENNReal.one_ne_top hsum_ne, ENNReal.toReal_one,
    ENNReal.toReal_sum (fun y _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (truncHittingLintegral_ne_top P θ n y)),
    P.stepExpect_def]
  congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (P.stepProb_nonneg x (θ x) y), truncHittingExpect]

/-- Exact superharmonic reset-rank potential $u_R(k) = \frac{1}{\tau} \sum_{j = R - k}^{R - 1}
\left(\frac{\Lambda + \tau}{\tau}\right)^j$. -/
noncomputable def SchedulingNetwork.resetSwitchPotential (P : SchedulingNetwork V)
    (R k : ℕ) : ℝ :=
  (1 / P.switchRate) *
    ∑ j ∈ Finset.Ico (R - k) R, ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ j

lemma SchedulingNetwork.resetSwitchPotential_def (P : SchedulingNetwork V) (R k : ℕ) :
    P.resetSwitchPotential R k = (1 / P.switchRate) *
      ∑ j ∈ Finset.Ico (R - k) R, ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ j := by
  rfl

/-- Closed-form switching-time bound $B(R) = \frac{R}{\tau}
\left(\frac{\Lambda + \tau}{\tau}\right)^{2(R - 1)}$. -/
noncomputable def SchedulingNetwork.switchTimeUpperBound (P : SchedulingNetwork V) (R : ℕ) : ℝ :=
  (R : ℝ) / P.switchRate * ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1))

lemma SchedulingNetwork.switchTimeUpperBound_def (P : SchedulingNetwork V) (R : ℕ) :
    P.switchTimeUpperBound R = (R : ℝ) / P.switchRate *
      ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1)) := by
  rfl

private lemma one_lt_switchRatio (P : SchedulingNetwork V) :
    1 < (P.totalArrivalRate + P.switchRate) / P.switchRate := by
  rw [one_lt_div P.switchRate_pos]; linarith [P.totalArrivalRate_pos]

private lemma resetSwitchPotential_nonneg (P : SchedulingNetwork V) (R k : ℕ) :
    0 ≤ P.resetSwitchPotential R k := by
  rw [P.resetSwitchPotential_def]
  exact mul_nonneg (one_div_nonneg.mpr P.switchRate_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith [one_lt_switchRatio P]) _)

private lemma resetSwitchPotential_mono (P : SchedulingNetwork V) (R : ℕ) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) : P.resetSwitchPotential R k₁ ≤ P.resetSwitchPotential R k₂ := by
  rw [P.resetSwitchPotential_def, P.resetSwitchPotential_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
      fun _ _ _ ↦ pow_nonneg (by linarith [one_lt_switchRatio P]) _)
    (one_div_nonneg.mpr P.switchRate_pos.le)

private lemma geom_Ico_mul_sub_one (q : ℝ) {a : ℕ} :
    ∀ {b : ℕ}, a ≤ b → (q - 1) * (∑ j ∈ Finset.Ico a b, q ^ j) = q ^ b - q ^ a
  | 0, ha => by simp [Nat.le_zero.mp ha]
  | b + 1, ha => by
    rcases eq_or_lt_of_le ha with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), mul_add, geom_Ico_mul_sub_one q (by omega)]; ring

private lemma resetSwitchPotential_recurrence (P : SchedulingNetwork V) {R k : ℕ}
    (hk1 : 1 ≤ k) (hkR : k ≤ R) :
    (P.totalArrivalRate + P.switchRate) * P.resetSwitchPotential R k =
      1 + P.switchRate * P.resetSwitchPotential R (k - 1) +
        P.totalArrivalRate * P.resetSwitchPotential R R := by
  let Λ := P.totalArrivalRate; let τ := P.switchRate; let q := (Λ + τ) / τ
  have hτ : τ ≠ 0 := P.switchRate_pos.ne'
  have hq_sub : q - 1 = Λ / τ := by dsimp [q]; field_simp [hτ]; ring
  have hmul : ∀ m ≤ R, Λ * P.resetSwitchPotential R m = q ^ R - q ^ (R - m) := fun m hm ↦ by
    calc Λ * P.resetSwitchPotential R m
        = (q - 1) * ∑ j ∈ Finset.Ico (R - m) R, q ^ j := by
          rw [P.resetSwitchPotential_def, hq_sub]; dsimp [Λ, τ, q]; field_simp [hτ]
      _ = q ^ R - q ^ (R - m) := geom_Ico_mul_sub_one q (by omega)
  apply mul_left_cancel₀ P.totalArrivalRate_pos.ne'
  have hΛ : Λ = τ * (q - 1) := by rw [hq_sub]; field_simp [hτ]
  have hpow : q ^ (R - (k - 1)) = q * q ^ (R - k) := by
    rw [show R - (k - 1) = R - k + 1 by omega, pow_succ']
  calc Λ * ((Λ + τ) * P.resetSwitchPotential R k)
      = (Λ + τ) * (Λ * P.resetSwitchPotential R k) := by ring
    _ = (τ * (q - 1) + τ) * (q ^ R - q ^ (R - k)) := by rw [hmul k hkR, ← hΛ]
    _ = τ * (q - 1) + τ * (q ^ R - q * q ^ (R - k)) + τ * (q - 1) * (q ^ R - q ^ (R - R)) := by
      rw [Nat.sub_self, pow_zero]; ring
    _ = Λ * (1 + τ * P.resetSwitchPotential R (k - 1) + Λ * P.resetSwitchPotential R R) := by
      have hk_sub := hmul (k - 1) (by omega)
      have hRR := hmul R le_rfl
      rw [hpow] at hk_sub
      calc τ * (q - 1) + τ * (q ^ R - q * q ^ (R - k)) + τ * (q - 1) * (q ^ R - q ^ (R - R))
          = Λ + τ * (Λ * P.resetSwitchPotential R (k - 1)) +
              Λ * (Λ * P.resetSwitchPotential R R) := by rw [hk_sub, hRR, ← hΛ]
        _ = Λ * (1 + τ * P.resetSwitchPotential R (k - 1) + Λ * P.resetSwitchPotential R R) := by
          ring

/-- Superharmonic reset-rank bound $\mathbb{E}_\theta[T_{\mathrm{switch}}] \le u_R(r(\mathbf{x}))$
for any rank $r \le R$ decreasing along intermediate-stage transitions. -/
theorem SchedulingNetwork.expectedPolicySwitchTime_le_resetSwitchPotential
    (P : SchedulingNetwork V) (θ : StationaryPolicy P) (R : ℕ) (r : State P → ℕ)
    (hr_le : ∀ y : State P, r y ≤ R)
    (hr_step : ∀ y : State P, y.loc ∈ P.intermediateStages →
      1 ≤ r y ∧ P.graph.Adj y.loc (θ y) ∧ r (y.moveTo P (θ y)) ≤ r y - 1)
    (x : State P) :
    P.expectedPolicySwitchTime θ x ≤ ENNReal.ofReal (P.resetSwitchPotential R (r x)) := by
  rw [expectedPolicySwitchTime_eq_iSup]
  refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
  suffices h : ∀ y : State P,
      P.uniformizationStep * truncHittingExpect P θ n y ≤ P.resetSwitchPotential R (r y) from h x
  induction n with
  | zero =>
    intro y; rw [truncHittingExpect_zero, mul_zero]; exact resetSwitchPotential_nonneg P R (r y)
  | succ n ih =>
    intro y
    by_cases hy : y.loc ∈ P.demandPoints
    · rw [truncHittingExpect_succ_of_mem P θ n hy, mul_zero]
      exact resetSwitchPotential_nonneg P R (r y)
    · have hy_int : y.loc ∈ P.intermediateStages := P.mem_intermediateStages_iff.mpr hy
      rcases hr_step y hy_int with ⟨hr1, hadj, hmove⟩
      rw [truncHittingExpect_succ_of_notMem P θ n hy, mul_add, mul_one, ← P.stepExpect_smul]
      have hmono := P.stepExpect_mono y (θ y) ih
      have hexp := P.stepExpect_eq y (θ y) (fun z ↦ P.resetSwitchPotential R (r z))
      rw [P.serviceOutTerm_of_notMem (θ y) hy, add_zero, P.switchOutTerm_of_adj hadj] at hexp
      have harr : ∑ i : P.DemandPoint,
            P.lam i * (P.resetSwitchPotential R (r (y.incrQueue P i)) -
              P.resetSwitchPotential R (r y)) ≤
          P.totalArrivalRate * (P.resetSwitchPotential R R - P.resetSwitchPotential R (r y)) := by
        rw [P.totalArrivalRate_def, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (sub_le_sub_right (resetSwitchPotential_mono P R (hr_le _)) _) (P.lam_pos i).le
      have hsw : P.switchRate * (P.resetSwitchPotential R (r (y.moveTo P (θ y))) -
            P.resetSwitchPotential R (r y)) ≤
          P.switchRate * (P.resetSwitchPotential R (r y - 1) - P.resetSwitchPotential R (r y)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (resetSwitchPotential_mono P R hmove) _)
          P.switchRate_pos.le
      have hrec := resetSwitchPotential_recurrence P hr1 (hr_le y)
      have hΔ := P.uniformizationStep_pos
      nlinarith

/-- Comparison $u_R(k) \le \frac{R}{\tau} \left(\frac{\Lambda + \tau}{\tau}\right)^{2(R - 1)}$
for all $k \le R$. -/
lemma SchedulingNetwork.resetSwitchPotential_le_switchTimeUpperBound (P : SchedulingNetwork V)
    (R : ℕ) {k : ℕ} (hk : k ≤ R) :
    P.resetSwitchPotential R k ≤ P.switchTimeUpperBound R := by
  refine (resetSwitchPotential_mono P R hk).trans ?_
  rw [P.resetSwitchPotential_def, Nat.sub_self, P.switchTimeUpperBound_def]
  have hq := (one_lt_switchRatio P).le
  have hsum : ∑ j ∈ Finset.Ico 0 R, ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ j ≤
      (R : ℝ) * ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1)) := by
    calc ∑ j ∈ Finset.Ico 0 R, ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ j
        ≤ ∑ _ ∈ Finset.Ico 0 R,
            ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1)) :=
          Finset.sum_le_sum fun j hj ↦
            pow_le_pow_right₀ hq (by have := (Finset.mem_Ico.mp hj).2; omega)
      _ = (R : ℝ) * ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1)) := by
        simp
  have hmul := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr P.switchRate_pos.le)
  have heq : (1 / P.switchRate) *
      ((R : ℝ) * ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1))) =
      (R : ℝ) / P.switchRate *
        ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1)) := by ring
  linarith

/-- Strict inequality $u_R(k) < \frac{R}{\tau}
\left(\frac{\Lambda + \tau}{\tau}\right)^{2(R - 1)}$ whenever $R \ge 2$ and $k \le R$. -/
lemma SchedulingNetwork.resetSwitchPotential_lt_switchTimeUpperBound (P : SchedulingNetwork V)
    {R : ℕ} (hR : 2 ≤ R) {k : ℕ} (hk : k ≤ R) :
    P.resetSwitchPotential R k < P.switchTimeUpperBound R := by
  refine lt_of_le_of_lt (resetSwitchPotential_mono P R hk) ?_
  rw [P.resetSwitchPotential_def, Nat.sub_self, P.switchTimeUpperBound_def]
  have hq := one_lt_switchRatio P
  have hne : (Finset.Ico 0 R).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hsum : ∑ j ∈ Finset.Ico 0 R, ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ j <
      (R : ℝ) * ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1)) := by
    calc ∑ j ∈ Finset.Ico 0 R, ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ j
        < ∑ _ ∈ Finset.Ico 0 R,
            ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1)) :=
          Finset.sum_lt_sum_of_nonempty hne fun j hj ↦
            pow_lt_pow_right₀ hq (by have := (Finset.mem_Ico.mp hj).2; omega)
      _ = (R : ℝ) * ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1)) := by
        simp
  have hmul := mul_lt_mul_of_pos_left hsum (one_div_pos.mpr P.switchRate_pos)
  have heq : (1 / P.switchRate) *
      ((R : ℝ) * ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1))) =
      (R : ℝ) / P.switchRate *
        ((P.totalArrivalRate + P.switchRate) / P.switchRate) ^ (2 * (R - 1)) := by ring
  linarith

/-- Reset-rank upper bound $\mathbb{E}_\theta[T_{\mathrm{switch}}] \le \frac{R}{\tau}
\left(\frac{\Lambda + \tau}{\tau}\right)^{2(R - 1)}$. -/
theorem SchedulingNetwork.expectedPolicySwitchTime_le_of_rank
    (P : SchedulingNetwork V) (θ : StationaryPolicy P) (R : ℕ) (r : State P → ℕ)
    (hr_le : ∀ y : State P, r y ≤ R)
    (hr_step : ∀ y : State P, y.loc ∈ P.intermediateStages →
      1 ≤ r y ∧ P.graph.Adj y.loc (θ y) ∧ r (y.moveTo P (θ y)) ≤ r y - 1)
    (x : State P) :
    P.expectedPolicySwitchTime θ x ≤ ENNReal.ofReal (P.switchTimeUpperBound R) :=
  (P.expectedPolicySwitchTime_le_resetSwitchPotential θ R r hr_le hr_step x).trans
    (ENNReal.ofReal_le_ofReal (P.resetSwitchPotential_le_switchTimeUpperBound R (hr_le x)))

/-- Strict reset-rank upper bound $\mathbb{E}_\theta[T_{\mathrm{switch}}] < \frac{R}{\tau}
\left(\frac{\Lambda + \tau}{\tau}\right)^{2(R - 1)}$ whenever $R \ge 2$. -/
theorem SchedulingNetwork.expectedPolicySwitchTime_lt_of_rank_two_le
    (P : SchedulingNetwork V) (θ : StationaryPolicy P) {R : ℕ} (hR : 2 ≤ R) (r : State P → ℕ)
    (hr_le : ∀ y : State P, r y ≤ R)
    (hr_step : ∀ y : State P, y.loc ∈ P.intermediateStages →
      1 ≤ r y ∧ P.graph.Adj y.loc (θ y) ∧ r (y.moveTo P (θ y)) ≤ r y - 1)
    (x : State P) :
    P.expectedPolicySwitchTime θ x < ENNReal.ofReal (P.switchTimeUpperBound R) := by
  have hlt := P.resetSwitchPotential_lt_switchTimeUpperBound hR (hr_le x)
  have hpos : 0 < P.switchTimeUpperBound R :=
    lt_of_le_of_lt (resetSwitchPotential_nonneg P R (r x)) hlt
  exact lt_of_le_of_lt (P.expectedPolicySwitchTime_le_resetSwitchPotential θ R r hr_le hr_step x)
    ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt)

/-- Exact expected switching time $\mathbb{E}_\theta[T_{\mathrm{switch}}] = 1 / \tau$ whenever
every intermediate-stage action moves directly to an adjacent demand point. -/
theorem SchedulingNetwork.expectedPolicySwitchTime_eq_inv_switchRate
    (P : SchedulingNetwork V) (θ : StationaryPolicy P)
    (hstep : ∀ y : State P, y.loc ∈ P.intermediateStages →
      P.graph.Adj y.loc (θ y) ∧ θ y ∈ P.demandPoints)
    {x : State P} (hx : x.loc ∈ P.intermediateStages) :
    P.expectedPolicySwitchTime θ x = ENNReal.ofReal (1 / P.switchRate) := by
  let Δ := P.uniformizationStep; let τ := P.switchRate; let q := 1 - τ * Δ
  have hτΔ_lt : τ * Δ < 1 := by
    nlinarith [P.rate_sum_mul_uniformizationStep, P.switchRate_le_maxServiceSwitchRate,
      P.totalArrivalRate_pos, P.uniformizationStep_pos]
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith [mul_pos P.switchRate_pos P.uniformizationStep_pos]
  have htrunc : ∀ (n : ℕ) {y : State P}, y.loc ∈ P.intermediateStages →
      P.uniformizationStep * truncHittingExpect P θ n y = (1 / τ) * (1 - q ^ n) := by
    intro n; induction n with
    | zero => intro y _; rw [truncHittingExpect_zero]; simp
    | succ n ih =>
      intro y hy
      have hyD : y.loc ∉ P.demandPoints := P.mem_intermediateStages_iff.mp hy
      rcases hstep y hy with ⟨hadj, hθD⟩
      rw [truncHittingExpect_succ_of_notMem P θ n hyD, mul_add, mul_one, ← P.stepExpect_smul,
        P.stepExpect_eq, P.serviceOutTerm_of_notMem (θ y) hyD, add_zero,
        P.switchOutTerm_of_adj hadj]
      have harr_sum : ∑ i : P.DemandPoint,
          P.lam i * (P.uniformizationStep * truncHittingExpect P θ n (y.incrQueue P i) -
            P.uniformizationStep * truncHittingExpect P θ n y) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [ih (by simpa using hy), ih hy, sub_self, mul_zero]
      have hmove : truncHittingExpect P θ n (y.moveTo P (θ y)) = 0 := by
        cases n with
        | zero => exact truncHittingExpect_zero P θ _
        | succ m =>
          exact truncHittingExpect_succ_of_mem P θ m (by rw [State.moveTo_loc]; exact hθD)
      rw [harr_sum, zero_add, hmove, mul_zero, zero_sub, ih hy]
      dsimp [q, Δ, τ]; field_simp [P.switchRate_pos.ne']; ring
  rw [expectedPolicySwitchTime_eq_iSup]
  simp_rw [htrunc _ hx]
  have hmono : Monotone (fun n : ℕ ↦ ENNReal.ofReal ((1 / τ) * (1 - q ^ n))) :=
    fun m n hmn ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_of_le_one hq0 hq1.le hmn) 1)
      (one_div_nonneg.mpr P.switchRate_pos.le))
  have htend_real : Tendsto (fun n : ℕ ↦ (1 / τ) * (1 - q ^ n)) atTop (𝓝 ((1 / τ) * (1 - 0))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)).const_mul (1 / τ)
  rw [sub_zero, mul_one] at htend_real
  exact iSup_eq_of_tendsto hmono (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real)

/-- Almost-sure support invariant for sample paths under a stationary policy. -/
lemma SchedulingNetwork.ae_policyTrajMeasure_mem_stepSupport (P : SchedulingNetwork V)
    (θ : StationaryPolicy P) (x : State P) :
    ∀ᵐ ω ∂(P.policyTrajMeasure θ.toAdmissible x),
      ω 0 = x ∧ ∀ t : ℕ, ω (t + 1) ∈ P.stepSupport (ω t) (θ (ω t)) := by
  classical
  rw [P.policyTrajMeasure_toAdmissible_eq_markovChainLaw, eventually_and, ae_all_iff]
  refine ⟨TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (P.policyKernel θ) x, fun t ↦ ?_⟩
  let S : Set (State P × State P) := {p | p.2 ∉ P.stepSupport p.1 (θ p.1)}
  have hS : MeasurableSet S := .of_discrete
  have hm : Measurable (fun ω : ℕ → State P ↦ (ω t, ω (t + 1))) :=
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  rw [ae_iff]
  change (TauCeti.Probability.markovChainLaw (Measure.dirac x) (P.policyKernel θ))
    ((fun ω ↦ (ω t, ω (t + 1))) ⁻¹' S) = 0
  rw [← Measure.map_apply hm hS, TauCeti.Probability.markovChainLaw_map_pair_succ,
    Measure.compProd_apply hS]
  refine (lintegral_eq_zero_iff .of_discrete).mpr (ae_of_all _ fun y ↦ ?_)
  change (P.policyKernel θ y) (Prod.mk y ⁻¹' S) = 0
  rw [← lintegral_indicator_one .of_discrete, lintegral_countable']
  exact tsum_eq_zero_iff.mpr fun z ↦ by
    by_cases hz : z ∈ P.stepSupport y (θ y) <;>
      simp [S, hz, P.policyKernel_apply_singleton, P.stepProb_eq_zero_of_notMem_stepSupport]

lemma SchedulingNetwork.eq_or_moveTo_of_mem_stepSupport_eq_queue (P : SchedulingNetwork V)
    {z y : State P} {a : V} (hmem : y ∈ P.stepSupport z a) (hq : y.queue = z.queue) :
    y = z ∨ y = z.moveTo P a := by
  rcases P.mem_stepSupport_iff.mp hmem with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl (State.ext (State.incrQueue_loc P z i) hq)
  · exact Or.inl (State.ext (State.decrQueue_loc P z i) hq)

/-- Candidate pools coincide across all intermediate stages. -/
lemma SchedulingNetwork.candidateSeqs_eq_of_mem_intermediateStages (P : SchedulingNetwork V) (K : ℕ)
    {x z : State P} (hx : x.loc ∈ P.intermediateStages) (hz : z.loc ∈ P.intermediateStages) :
    P.candidateSeqs K z = P.candidateSeqs K x := by
  have hxD := P.mem_intermediateStages_iff.mp hx; have hzD := P.mem_intermediateStages_iff.mp hz
  ext s; rw [P.mem_candidateSeqs_iff, P.mem_candidateSeqs_iff]
  exact ⟨fun ⟨h1, hK, hnd, _⟩ ↦ ⟨h1, hK, hnd, fun i _ heq ↦ hxD (heq ▸ i.2)⟩,
    fun ⟨h1, hK, hnd, _⟩ ↦ ⟨h1, hK, hnd, fun i _ heq ↦ hzD (heq ▸ i.2)⟩⟩

/-- Deterministic arrival-free trajectory under `kStopPolicy K` starting from `x`. -/
@[expose]
noncomputable def SchedulingNetwork.arrivalFreeTraj [LinearOrder V] (P : SchedulingNetwork V)
    (K : ℕ) (x : State P) : ℕ → State P
  | 0 => x
  | n + 1 => (P.arrivalFreeTraj K x n).moveTo P (P.kStopPolicy K (P.arrivalFreeTraj K x n))

@[simp]
lemma SchedulingNetwork.arrivalFreeTraj_zero [LinearOrder V] (P : SchedulingNetwork V) (K : ℕ)
    (x : State P) : P.arrivalFreeTraj K x 0 = x := by rfl

lemma SchedulingNetwork.arrivalFreeTraj_succ [LinearOrder V] (P : SchedulingNetwork V) (K : ℕ)
    (x : State P) (n : ℕ) :
    P.arrivalFreeTraj K x (n + 1) =
      (P.arrivalFreeTraj K x n).moveTo P (P.kStopPolicy K (P.arrivalFreeTraj K x n)) := by rfl

lemma SchedulingNetwork.arrivalFreeTraj_add [LinearOrder V] (P : SchedulingNetwork V) (K : ℕ)
    (x : State P) (a : ℕ) :
    ∀ b : ℕ, P.arrivalFreeTraj K x (a + b) = P.arrivalFreeTraj K (P.arrivalFreeTraj K x a) b
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc, P.arrivalFreeTraj_succ, P.arrivalFreeTraj_add K x a b,
      P.arrivalFreeTraj_succ]

lemma SchedulingNetwork.arrivalFreeTraj_queue [LinearOrder V] (P : SchedulingNetwork V) (K : ℕ)
    (x : State P) : ∀ n : ℕ, (P.arrivalFreeTraj K x n).queue = x.queue
  | 0 => rfl
  | n + 1 => by rw [P.arrivalFreeTraj_succ, State.moveTo_queue, P.arrivalFreeTraj_queue K x n]

lemma SchedulingNetwork.dist_bounds_of_adj (P : SchedulingNetwork V) {u v₁ w : V}
    (hadj : P.graph.Adj u v₁) :
    P.graph.dist v₁ w ≤ P.graph.dist u w + 1 ∧ P.graph.dist u w ≤ P.graph.dist v₁ w + 1 := by
  have h1 := P.connected.dist_triangle (u := v₁) (v := u) (w := w)
  have h2 := P.connected.dist_triangle (u := u) (v := v₁) (w := w)
  have hd1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
  have hd2 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  omega

end HittingTimeBound

end Papers.arxiv_2509_06578
