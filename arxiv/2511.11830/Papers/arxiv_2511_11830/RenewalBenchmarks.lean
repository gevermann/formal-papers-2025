module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barış Ata, Wouter van Eekelen, Yuan Zhong,
   "A Computational Method for Solving the Stochastic Joint Replenishment Problem in High
   Dimensions", arXiv:2511.11830 (v2), https://arxiv.org/abs/2511.11830. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2511_11830.MethodDefs
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Renewal.Basic

/-!
# `(Q, S)` Renewal Benchmarks and 1D Sulem Validation (`arXiv:2511.11830v2`)

Formalization of the `(Q, S)` random-review benchmark theory (`app:C2`) and 1D Sulem diffusion
validation (`app:D`) from `minor1.tex` (`arXiv:2511.11830v2`):

* `(Q, S)` stopping time `eq:R_Q` (`qsAggregateStoppingTime_nonempty_of_tendsto`,
  `ae_qsAggregateStoppingTime_nonempty_of_iid`, `integral_pow_qsStopping_lt_one`);
* Discounted renewal-reward construction (`cycleStart`, `exp_gamma_cycleStart_eq_pow`,
  `qs_renewal_reward_recursion`, `qs_renewal_reward_identity`, `hasLaw_cycleStart_gammas`,
  `prop_QS_fixed_cost_infinitePi`, `prop_QS_fixed_cost_of_qsPolicy`, `prop_QS_item_cost`)
  proving `prop:QS` (`eq:QS_fixed_cost`, `eq:QS_item_cost`);
* Base-stock reduction `eq:optimalbasestock_QS` (`qsOptimalBaseStockObj_isMinOn_iff`), `(Q, S)`
  witnesses (`atkinsTwoDim_qs_renewal_witness`, `atkinsTwoDim_qs_random_cycle_witness`), and 1D
  Sulem benchmark (`sulemOneDimCosts_admissible`, `sulemOneDim_reference_logNormal`,
  `impulseDiscountedCost_nonneg`, `sulemOneDim_continuous_benchmark_pos`).

## Source correspondence

* `minor1.tex` (`arXiv:2511.11830v2`): App. C.2 (`eq:R_Q`,
  `prop:QS`, `eq:QS_fixed_cost`, `eq:QS_item_cost`, `eq:optimalbasestock_QS`), App. D
  (`tab:lowtestbed`, `eq:discountedinventorycont`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2511_11830

/-! ### `(Q, S)` Random Review Stopping Time (`eq:R_Q`, App. C.2) -/

section StoppingTime

/-- Whenever cumulative aggregate demand `D` tends to `∞`, the stopping set
`{r : ℕ | 1 ≤ r ∧ Q ≤ D r}` for `eq:R_Q` is nonempty. -/
theorem qsAggregateStoppingTime_nonempty_of_tendsto {D : ℕ → ℝ} (Q : ℝ)
    (hD : Tendsto D atTop atTop) :
    {r : ℕ | 1 ≤ r ∧ Q ≤ D r}.Nonempty := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hD.eventually_ge_atTop Q)
  exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

/-- Under `Tendsto D atTop atTop`, the `(Q, S)` stopping time satisfies `1 ≤ R_Q`. -/
theorem one_le_qsAggregateStoppingTime_of_tendsto {D : ℕ → ℝ} (Q : ℝ)
    (hD : Tendsto D atTop atTop) :
    1 ≤ qsAggregateStoppingTime D Q :=
  one_le_qsAggregateStoppingTime (qsAggregateStoppingTime_nonempty_of_tendsto Q hD)

/-- Under `Tendsto D atTop atTop`, cumulative demand at `R_Q` reaches at least `Q`. -/
theorem le_eval_qsAggregateStoppingTime_of_tendsto {D : ℕ → ℝ} (Q : ℝ)
    (hD : Tendsto D atTop atTop) :
    Q ≤ D (qsAggregateStoppingTime D Q) :=
  le_eval_qsAggregateStoppingTime (qsAggregateStoppingTime_nonempty_of_tendsto Q hD)

/-- Measurability of the `(Q, S)` review stopping time `eq:R_Q` when each cumulative demand
functional `D r` is measurable. -/
theorem measurable_qsAggregateStoppingTime {Ω : Type*} [MeasurableSpace Ω] {D : ℕ → Ω → ℝ}
    (hD : ∀ r, Measurable (D r)) (Q : ℝ) :
    Measurable (fun ω ↦ qsAggregateStoppingTime (fun r ↦ D r ω) Q) := by
  refine measurable_to_countable' fun r ↦ ?_
  rcases r with _ | m
  · have hpre : (fun ω ↦ qsAggregateStoppingTime (fun k ↦ D k ω) Q) ⁻¹' {0} =
        ⋂ k : {k : ℕ // 1 ≤ k}, {ω | D k.1 ω < Q} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h0 ⟨k, hk⟩ ↦ ?_, fun hlt ↦ ?_⟩
      · by_contra! hQ
        have hpos : 1 ≤ qsAggregateStoppingTime (fun j ↦ D j ω) Q :=
          one_le_qsAggregateStoppingTime ⟨k, hk, hQ⟩
        omega
      · have hempty : {k : ℕ | 1 ≤ k ∧ Q ≤ D k ω} = ∅ := by
          ext k
          simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
          exact fun hk ↦ hlt ⟨k, hk⟩
        rw [qsAggregateStoppingTime_def, hempty, Nat.sInf_empty]
    rw [hpre]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt (hD k.1) measurable_const
  · have hpre : (fun ω ↦ qsAggregateStoppingTime (fun k ↦ D k ω) Q) ⁻¹' {m + 1} =
        {ω | Q ≤ D (m + 1) ω} ∩ ⋂ k ∈ Finset.Ico 1 (m + 1), {ω | D k ω < Q} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_inter_iff, mem_iInter,
        Finset.mem_Ico, Set.mem_ofPred_eq]
      refine ⟨fun hm ↦ ?_, fun ⟨hQ, hlt⟩ ↦ ?_⟩
      · have hne : {k : ℕ | 1 ≤ k ∧ Q ≤ D k ω}.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          rw [qsAggregateStoppingTime_def, hempty, Nat.sInf_empty] at hm
          exact Nat.succ_ne_zero m hm.symm
        have hmem := Nat.sInf_mem hne
        rw [← qsAggregateStoppingTime_def, hm] at hmem
        refine ⟨hmem.2, fun k ⟨hk1, hkm⟩ ↦ ?_⟩
        by_contra! hQ
        have hle : qsAggregateStoppingTime (fun j ↦ D j ω) Q ≤ k :=
          qsAggregateStoppingTime_le hk1 hQ
        omega
      · have hle : qsAggregateStoppingTime (fun k ↦ D k ω) Q ≤ m + 1 :=
          qsAggregateStoppingTime_le (Nat.succ_pos m) hQ
        have hne : {k : ℕ | 1 ≤ k ∧ Q ≤ D k ω}.Nonempty := ⟨m + 1, Nat.succ_pos m, hQ⟩
        have h1 := one_le_qsAggregateStoppingTime hne
        have hQ' := le_eval_qsAggregateStoppingTime hne
        have hge : m + 1 ≤ qsAggregateStoppingTime (fun k ↦ D k ω) Q := by
          by_contra! hlt_r
          exact (hlt _ ⟨h1, hlt_r⟩).not_ge hQ'
        omega
    rw [hpre]
    exact (measurableSet_le measurable_const (hD (m + 1))).inter
      (MeasurableSet.biInter (Finset.Ico 1 (m + 1)).countable_toSet fun k _ ↦
        measurableSet_lt (hD k) measurable_const)

/-- Almost-sure nonemptiness of the `(Q, S)` stopping set `eq:R_Q` for i.i.d. nonnegative weekly
aggregate demands `ξ` that are not almost surely zero, via `ae_tendsto_arrival_atTop`. -/
theorem ae_qsAggregateStoppingTime_nonempty_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ≥0} (Q : ℝ) (hindep : iIndepFun ξ P)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (hzero : P {ω | ξ 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, ∃ r ≥ 1, Q ≤ ∑ k ∈ Finset.range r, (ξ k ω : ℝ) := by
  filter_upwards [ae_tendsto_arrival_atTop hindep hid hzero] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.eventually_ge_atTop (Real.toNNReal Q))
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have hle : (Real.toNNReal Q : ℝ) ≤ (arrival ξ (max N 1) ω : ℝ) := by
    exact_mod_cast hN (max N 1) (le_max_left N 1)
  rw [arrival_def, NNReal.coe_sum] at hle
  exact (Real.le_coe_toNNReal Q).trans hle

/-- Almost surely `1 ≤ R_Q` for i.i.d. nonnegative weekly aggregate demands not a.s. zero. -/
theorem ae_one_le_qsAggregateStoppingTime_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ≥0} (Q : ℝ) (hindep : iIndepFun ξ P)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (hzero : P {ω | ξ 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, 1 ≤ qsAggregateStoppingTime (fun r ↦ ∑ k ∈ Finset.range r, (ξ k ω : ℝ)) Q := by
  filter_upwards [ae_qsAggregateStoppingTime_nonempty_of_iid Q hindep hid hzero] with ω hω
  exact one_le_qsAggregateStoppingTime hω

/-- Multi-item form of `eq:R_Q`: for i.i.d. nonnegative weekly demand vectors
`ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)` whose aggregate weekly demand is not a.s. zero,
`1 ≤ qsAggregateStoppingTime (fun r ↦ ∑ i, discreteCumulativeDemand ξ r ω i) Q` holds a.s. -/
theorem ae_one_le_qsAggregateStoppingTime_euclid {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (Q : ℝ)
    (hξ_nn : ∀ n ω, ξ n ω ∈ nonnegOrderSet d) (hindep : iIndepFun ξ P)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    (hzero : P {ω | ∑ i : Fin d, ξ 0 ω i = 0} < 1) :
    ∀ᵐ ω ∂P, 1 ≤ qsAggregateStoppingTime
      (fun r ↦ ∑ i : Fin d, discreteCumulativeDemand ξ r ω i) Q := by
  let agg : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun v ↦ Real.toNNReal (∑ i : Fin d, v i)
  have hagg_meas : Measurable agg :=
    measurable_real_toNNReal.comp (Finset.measurable_fun_sum _ fun i _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable)
  let η : ℕ → Ω → ℝ≥0 := fun n ω ↦ agg (ξ n ω)
  have hzeroη : P {ω | η 0 ω = 0} < 1 := by
    refine (measure_mono fun ω hω ↦ ?_).trans_lt hzero
    simp only [Set.mem_ofPred_eq, η, agg, Real.toNNReal_eq_zero] at hω
    exact le_antisymm hω (Finset.sum_nonneg fun i _ ↦ (mem_nonnegOrderSet.mp (hξ_nn 0 ω)) i)
  filter_upwards [ae_one_le_qsAggregateStoppingTime_of_iid Q
    (hindep.comp (fun _ ↦ agg) fun _ ↦ hagg_meas) (fun n ↦ (hid n).comp hagg_meas) hzeroη]
    with ω hω
  have hfun : (fun r ↦ ∑ i : Fin d, discreteCumulativeDemand ξ r ω i) =
      fun r ↦ ∑ k ∈ Finset.range r, (η k ω : ℝ) := by
    ext r
    simp only [discreteCumulativeDemand_def, WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnn : 0 ≤ ∑ i : Fin d, ξ k ω i :=
      Finset.sum_nonneg fun i _ ↦ (mem_nonnegOrderSet.mp (hξ_nn k ω)) i
    simp [η, agg, Real.coe_toNNReal _ hnn]
  rwa [hfun]

private lemma integrable_pow_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {R : Ω → ℕ} (hR_meas : Measurable R) :
    Integrable (fun ω ↦ γ ^ R ω) P := by
  refine Integrable.of_bound (measurable_from_top.comp hR_meas).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg hγ0 _)]
  exact pow_le_one₀ hγ0 hγ1

/-- For `0 < γ < 1` and a measurable stopping time `R_Q ≥ 1` a.s., `0 ≤ E[γ^{R_Q}] ≤ γ < 1`. -/
theorem integral_pow_qsStopping_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {R_Q : Ω → ℕ} (hR_meas : Measurable R_Q) (hR_pos : ∀ᵐ ω ∂P, 1 ≤ R_Q ω) :
    0 ≤ ∫ ω, γ ^ R_Q ω ∂P ∧ ∫ ω, γ ^ R_Q ω ∂P ≤ γ ∧ ∫ ω, γ ^ R_Q ω ∂P < 1 := by
  have hnonneg : 0 ≤ ∫ ω, γ ^ R_Q ω ∂P := integral_nonneg fun ω ↦ pow_nonneg hγ0.le (R_Q ω)
  have hle_ae : ∀ᵐ ω ∂P, γ ^ R_Q ω ≤ γ := by
    filter_upwards [hR_pos] with ω hω
    simpa using pow_le_pow_of_le_one hγ0.le hγ1.le hω
  have hle : ∫ ω, γ ^ R_Q ω ∂P ≤ γ := by
    calc
      ∫ ω, γ ^ R_Q ω ∂P ≤ ∫ _, γ ∂P :=
        integral_mono_ae (integrable_pow_nat hγ0.le hγ1.le hR_meas) (integrable_const γ) hle_ae
      _ = γ := by simp
  exact ⟨hnonneg, hle, hle.trans_lt hγ1⟩

end StoppingTime

/-! ### Discounted Renewal-Reward Construction and Proof of `prop:QS` (`app:C2`) -/

section RenewalRewardAndPropQS

/-- Cycle start times `T_0 = 0`, `T_{k+1} = T_k + R_k` for a sequence of cycle lengths `R`. -/
def cycleStart {Ω : Type*} (R : ℕ → Ω → ℕ) : ℕ → Ω → ℕ
  | 0, _ => 0
  | k + 1, ω => cycleStart R k ω + R k ω

/-- Definitional unfolding lemma for `cycleStart`. -/
theorem cycleStart_def {Ω : Type*} (R : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    cycleStart R k ω = match k with | 0 => 0 | j + 1 => cycleStart R j ω + R j ω := by
  cases k <;> rfl

@[simp, grind =]
theorem cycleStart_zero {Ω : Type*} (R : ℕ → Ω → ℕ) (ω : Ω) : cycleStart R 0 ω = 0  := by rfl

/-- Step recurrence `T_{k+1} = T_k + R_k` for `cycleStart`. -/
theorem cycleStart_succ {Ω : Type*} (R : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    cycleStart R (k + 1) ω = cycleStart R k ω + R k ω  := by rfl

/-- Closed-form sum representation `T_k = ∑_{j < k} R_j`. -/
theorem cycleStart_eq_sum {Ω : Type*} (R : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    cycleStart R k ω = ∑ j ∈ Finset.range k, R j ω := by
  induction k with
  | zero => simp
  | succ k ih => rw [cycleStart_succ, ih, Finset.sum_range_succ]

/-- Restart shift formula `T_{k+1}(R) = R_0 + T_k(R ∘ succ)`. -/
theorem cycleStart_succ_shift {Ω : Type*} (R : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    cycleStart R (k + 1) ω = R 0 ω + cycleStart (fun j ↦ R (j + 1)) k ω := by
  induction k with
  | zero => simp [cycleStart_succ]
  | succ k ih => rw [cycleStart_succ, ih, cycleStart_succ]; abel

/-- Measurability of `cycleStart R k` when each cycle length `R j` is measurable. -/
theorem measurable_cycleStart {Ω : Type*} [MeasurableSpace Ω] {R : ℕ → Ω → ℕ}
    (hR : ∀ j, Measurable (R j)) (k : ℕ) : Measurable (cycleStart R k) := by
  induction k with
  | zero => change Measurable fun _ ↦ (0 : ℕ); exact measurable_const
  | succ k ih => exact ih.add (hR k)

/-- Geometric moment factorization for independent identically distributed cycle lengths:
`E[γ^{T_k}] = (E[γ^{R_0}])^k`. -/
theorem exp_gamma_cycleStart_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℕ → Ω → ℕ} (γ : ℝ) (k : ℕ) (hR_meas : ∀ j, Measurable (R j))
    (hindep : iIndepFun R P) (hid : ∀ j, IdentDistrib (R j) (R 0) P P) :
    ∫ ω, γ ^ cycleStart R k ω ∂P = (∫ ω, γ ^ R 0 ω ∂P) ^ k := by
  have hfun : (fun ω ↦ γ ^ cycleStart R k ω) =
      fun ω ↦ ∏ j : Fin k, (fun n : ℕ ↦ γ ^ n) (R j.1 ω) := by
    ext ω
    rw [cycleStart_eq_sum, ← Finset.prod_pow_eq_pow_sum, Finset.prod_range]
  rw [hfun]
  rw [(hindep.precomp Fin.val_injective).integral_fun_prod_comp
    (fun j ↦ (hR_meas j.1).aemeasurable)
    (fun _ ↦ (measurable_from_top (α := ℕ) (β := ℝ)).aestronglyMeasurable)]
  have hterm : ∀ j : Fin k,
      ∫ ω, (fun n : ℕ ↦ γ ^ n) (R j.1 ω) ∂P = ∫ ω, γ ^ R 0 ω ∂P := fun j ↦
    ((hid j.1).comp (measurable_from_top (α := ℕ) (β := ℝ))).integral_eq
  simp [hterm]

/-- Sum-indexed form of `exp_gamma_cycleStart_eq_pow`:
`E[γ^{∑_{j < k} R_j}] = (E[γ^{R_0}])^k`. -/
theorem exp_gamma_sum_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℕ → Ω → ℕ} (γ : ℝ) (k : ℕ) (hR_meas : ∀ j, Measurable (R j))
    (hindep : iIndepFun R P) (hid : ∀ j, IdentDistrib (R j) (R 0) P P) :
    ∫ ω, γ ^ (∑ j ∈ Finset.range k, R j ω) ∂P = (∫ ω, γ ^ R 0 ω ∂P) ^ k := by
  simp_rw [← cycleStart_eq_sum]
  exact exp_gamma_cycleStart_eq_pow γ k hR_meas hindep hid

private lemma indepFun_gamma_cycleStart_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℕ → Ω → ℕ} {C : ℕ → Ω → ℝ} (γ : ℝ) (k : ℕ)
    (hR_meas : ∀ j, Measurable (R j)) (hC_meas : ∀ j, Measurable (C j))
    (hindep : iIndepFun (fun j ω ↦ (R j ω, C j ω)) P) :
    IndepFun (fun ω ↦ γ ^ cycleStart R k ω) (C k) P := by
  have hindep_set := hindep.indepFun_finset (Finset.range k) {k} (by simp)
    (fun j ↦ (hR_meas j).prodMk (hC_meas j))
  let φ : (Finset.range k → ℕ × ℝ) → ℝ := fun g ↦ γ ^ (∑ j : Finset.range k, (g j).1)
  let ψ : (({k} : Finset ℕ) → ℕ × ℝ) → ℝ := fun g ↦ (g ⟨k, Finset.mem_singleton_self k⟩).2
  have hφ : Measurable φ :=
    measurable_from_top.comp (Finset.measurable_fun_sum _ fun j _ ↦
      measurable_fst.comp (measurable_pi_apply j))
  have hψ : Measurable ψ := measurable_snd.comp (measurable_pi_apply _)
  have hcomp := hindep_set.comp hφ hψ
  have hleft :
      (φ ∘ fun a (i : Finset.range k) ↦ (R i a, C i a)) = fun ω ↦ γ ^ cycleStart R k ω := by
    ext ω
    simp only [Function.comp_apply, φ, cycleStart_eq_sum]
    congr 1
    exact Finset.sum_coe_sort (Finset.range k) (fun j ↦ R j ω)
  rwa [hleft] at hcomp

private lemma lintegral_tsum_enorm_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ → Ω → ℝ} (hF_int : ∀ k, Integrable (F k) P)
    (hF_sum : Summable fun k ↦ ∫ ω, ‖F k ω‖ ∂P) :
    ∫⁻ ω, ∑' k : ℕ, ‖F k ω‖ₑ ∂P < ⊤ := by
  have hl : ∑' k : ℕ, ∫⁻ ω, ‖F k ω‖ₑ ∂P ≠ ∞ := by
    have hterm : ∀ k, ∫⁻ ω, ‖F k ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, ‖F k ω‖ ∂P) := fun k ↦
      (ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)).symm
    simp_rw [hterm]
    exact hF_sum.tsum_ofReal_ne_top
  rw [lintegral_tsum fun k ↦ (hF_int k).1.eNorm]
  exact lt_top_iff_ne_top.mpr hl

private lemma integrable_tsum_of_summable_integral_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : ℕ → Ω → ℝ} (hF_int : ∀ k, Integrable (F k) P)
    (hF_sum : Summable fun k ↦ ∫ ω, ‖F k ω‖ ∂P) :
    Integrable (fun ω ↦ ∑' k : ℕ, F k ω) P := by
  have hlt := lintegral_tsum_enorm_lt_top hF_int hF_sum
  have hsum_ae : ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ ‖F k ω‖ := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦ (hF_int k).1.eNorm) hlt.ne] with ω hω
    exact tsum_eNorm_ne_top_iff_summable_norm.1 hω.ne
  refine ⟨(AEMeasurable.tsum fun k ↦ (hF_int k).aemeasurable).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono_ae ?_) hlt⟩
  filter_upwards [hsum_ae] with ω hω
  calc
    ‖∑' k : ℕ, F k ω‖ₑ = ENNReal.ofReal ‖∑' k : ℕ, F k ω‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (∑' k : ℕ, ‖F k ω‖) := ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hω)
    _ = ∑' k : ℕ, ‖F k ω‖ₑ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hω]
      exact tsum_congr fun k ↦ ofReal_norm (F k ω)

private lemma term_integrable_and_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℕ → Ω → ℕ} {C : ℕ → Ω → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hR_meas : ∀ j, Measurable (R j)) (hC_meas : ∀ j, Measurable (C j))
    (hindep : iIndepFun (fun j ω ↦ (R j ω, C j ω)) P)
    (hid : ∀ j, IdentDistrib (fun ω ↦ (R j ω, C j ω)) (fun ω ↦ (R 0 ω, C 0 ω)) P P)
    (hC_int : Integrable (C 0) P) (hexp_lt : ∫ ω, γ ^ R 0 ω ∂P < 1) :
    (∀ k, Integrable (fun ω ↦ γ ^ cycleStart R k ω * C k ω) P) ∧
      Summable (fun k ↦ ∫ ω, ‖γ ^ cycleStart R k ω * C k ω‖ ∂P) ∧
      (∀ k, ∫ ω, γ ^ cycleStart R k ω * C k ω ∂P =
        (∫ ω, γ ^ R 0 ω ∂P) ^ k * ∫ ω, C 0 ω ∂P) := by
  have := hindep.isProbabilityMeasure
  have hindepR : iIndepFun R P := hindep.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
  have hidR : ∀ j, IdentDistrib (R j) (R 0) P P := fun j ↦ (hid j).comp measurable_fst
  have hidC : ∀ j, IdentDistrib (C j) (C 0) P P := fun j ↦ (hid j).comp measurable_snd
  have hF_int : ∀ k, Integrable (fun ω ↦ γ ^ cycleStart R k ω * C k ω) P := fun k ↦
    (indepFun_gamma_cycleStart_pair γ k hR_meas hC_meas hindep).integrable_mul
      (integrable_pow_nat hγ0 hγ1 (measurable_cycleStart hR_meas k))
      ((hidC k).symm.integrable_snd hC_int)
  have hF_eq : ∀ k, ∫ ω, γ ^ cycleStart R k ω * C k ω ∂P =
      (∫ ω, γ ^ R 0 ω ∂P) ^ k * ∫ ω, C 0 ω ∂P := fun k ↦ by
    have hind := indepFun_gamma_cycleStart_pair γ k hR_meas hC_meas hindep
    rw [hind.integral_fun_mul_eq_mul_integral
        (measurable_from_top.comp (measurable_cycleStart hR_meas k)).aestronglyMeasurable
        (hC_meas k).aestronglyMeasurable,
      exp_gamma_cycleStart_eq_pow γ k hR_meas hindepR hidR, (hidC k).integral_eq]
  have hF_norm : ∀ k, ∫ ω, ‖γ ^ cycleStart R k ω * C k ω‖ ∂P =
      (∫ ω, γ ^ R 0 ω ∂P) ^ k * ∫ ω, ‖C 0 ω‖ ∂P := fun k ↦ by
    have hnorm_eq : (fun ω ↦ ‖γ ^ cycleStart R k ω * C k ω‖) =
        fun ω ↦ γ ^ cycleStart R k ω * ‖C k ω‖ := by
      ext ω
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ0 _)]
    have hind := (indepFun_gamma_cycleStart_pair γ k hR_meas hC_meas hindep).comp
      measurable_id measurable_norm
    have hind_eq := hind.integral_fun_mul_eq_mul_integral
      (measurable_from_top.comp (measurable_cycleStart hR_meas k)).aestronglyMeasurable
      (hC_meas k).norm.aestronglyMeasurable
    simp only [Function.comp_apply, id_eq] at hind_eq
    rw [hnorm_eq, hind_eq, exp_gamma_cycleStart_eq_pow γ k hR_meas hindepR hidR,
      (hidC k).norm.integral_eq]
  have hq0 : 0 ≤ ∫ ω, γ ^ R 0 ω ∂P := integral_nonneg fun ω ↦ pow_nonneg hγ0 _
  exact ⟨hF_int, by simp_rw [hF_norm]; exact (summable_geometric_of_lt_one hq0 hexp_lt).mul_right _,
    hF_eq⟩

/-- Integrability of the infinite-horizon renewal-reward series `∑' k, γ^{T_k} C_k`. -/
theorem qs_renewal_reward_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℕ → Ω → ℕ} {C : ℕ → Ω → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hR_meas : ∀ j, Measurable (R j)) (hC_meas : ∀ j, Measurable (C j))
    (hindep : iIndepFun (fun j ω ↦ (R j ω, C j ω)) P)
    (hid : ∀ j, IdentDistrib (fun ω ↦ (R j ω, C j ω)) (fun ω ↦ (R 0 ω, C 0 ω)) P P)
    (hC_int : Integrable (C 0) P) (hexp_lt : ∫ ω, γ ^ R 0 ω ∂P < 1) :
    Integrable (fun ω ↦ ∑' k : ℕ, γ ^ cycleStart R k ω * C k ω) P :=
  let ⟨hF_int, hsum, _⟩ := term_integrable_and_summable hγ0 hγ1 hR_meas hC_meas hindep hid
    hC_int hexp_lt
  integrable_tsum_of_summable_integral_norm hF_int hsum

/-- Renewal-reward Bellman recursion (`prop:QS` proof, `minor1.tex` lines 3096–3115):
`J(S) = E[C_cycle] + E[γ^{R_Q}] * J(S)`, proved by decomposing the first cycle `k = 0`
from the shifted tail process. -/
theorem qs_renewal_reward_recursion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℕ → Ω → ℕ} {C : ℕ → Ω → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hR_meas : ∀ j, Measurable (R j)) (hC_meas : ∀ j, Measurable (C j))
    (hindep : iIndepFun (fun j ω ↦ (R j ω, C j ω)) P)
    (hid : ∀ j, IdentDistrib (fun ω ↦ (R j ω, C j ω)) (fun ω ↦ (R 0 ω, C 0 ω)) P P)
    (hC_int : Integrable (C 0) P) (hexp_lt : ∫ ω, γ ^ R 0 ω ∂P < 1) :
    ∫ ω, (∑' k : ℕ, γ ^ cycleStart R k ω * C k ω) ∂P =
      ∫ ω, C 0 ω ∂P +
        (∫ ω, γ ^ R 0 ω ∂P) * ∫ ω, (∑' k : ℕ, γ ^ cycleStart R k ω * C k ω) ∂P := by
  have := hindep.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ ∑' k : ℕ, γ ^ cycleStart R k ω * C k ω
  let Z_shift : Ω → ℝ := fun ω ↦
    ∑' k : ℕ, γ ^ cycleStart (fun j ↦ R (j + 1)) k ω * C (k + 1) ω
  let evalSum : (ℕ → ℕ × ℝ) → ℝ := fun w ↦
    ∑' k : ℕ, γ ^ cycleStart (fun j (u : ℕ → ℕ × ℝ) ↦ (u j).1) k w * (w k).2
  have heval_meas : Measurable evalSum :=
    Measurable.tsum fun k ↦ (measurable_from_top.comp (measurable_cycleStart
      (fun j ↦ measurable_fst.comp (measurable_pi_apply j)) k)).mul
      (measurable_snd.comp (measurable_pi_apply k))
  have hm0 : Measurable (fun ω j ↦ (R j ω, C j ω)) :=
    measurable_pi_iff.2 fun j ↦ (hR_meas j).prodMk (hC_meas j)
  have hm1 : Measurable (fun ω j ↦ (R (j + 1) ω, C (j + 1) ω)) :=
    measurable_pi_iff.2 fun j ↦ (hR_meas (j + 1)).prodMk (hC_meas (j + 1))
  have hmap0 : P.map (fun ω j ↦ (R j ω, C j ω)) =
      Measure.infinitePi (fun _ : ℕ ↦ P.map (fun ω ↦ (R 0 ω, C 0 ω))) := by
    rw [hindep.map_fun_eq_infinitePi_map (fun j ↦ (hR_meas j).prodMk (hC_meas j))]
    exact congr_arg Measure.infinitePi (funext fun j ↦ (hid j).map_eq)
  have hmap1 : P.map (fun ω j ↦ (R (j + 1) ω, C (j + 1) ω)) =
      Measure.infinitePi (fun _ : ℕ ↦ P.map (fun ω ↦ (R 0 ω, C 0 ω))) := by
    rw [(hindep.precomp Nat.succ_injective).map_fun_eq_infinitePi_map
      (fun j ↦ (hR_meas (j + 1)).prodMk (hC_meas (j + 1)))]
    exact congr_arg Measure.infinitePi (funext fun j ↦ (hid (j + 1)).map_eq)
  have hZ_eq : Z = evalSum ∘ (fun ω j ↦ (R j ω, C j ω)) := by
    ext ω; simp only [Z, Function.comp_apply, evalSum, cycleStart_eq_sum]
  have hZs_eq : Z_shift = evalSum ∘ (fun ω j ↦ (R (j + 1) ω, C (j + 1) ω)) := by
    ext ω; simp only [Z_shift, Function.comp_apply, evalSum, cycleStart_eq_sum]
  have hidZ : IdentDistrib Z_shift Z P P := by
    rw [hZs_eq, hZ_eq]
    refine ⟨(heval_meas.comp hm1).aemeasurable, (heval_meas.comp hm0).aemeasurable, ?_⟩
    rw [← Measure.map_map heval_meas hm1, ← Measure.map_map heval_meas hm0, hmap1, hmap0]
  have hind_shift : IndepFun (fun ω ↦ γ ^ R 0 ω) Z_shift P := by
    have hind_set := hindep.indepFun_set {0} (Set.Ici 1)
      (Set.disjoint_singleton_left.mpr (by simp)) (fun j ↦ (hR_meas j).prodMk (hC_meas j))
    let φ : (({0} : Set ℕ) → ℕ × ℝ) → ℝ := fun g ↦ γ ^ (g ⟨0, rfl⟩).1
    let ψ : ((Set.Ici 1 : Set ℕ) → ℕ × ℝ) → ℝ := fun g ↦
      ∑' k : ℕ, γ ^ cycleStart (fun j (u : (Set.Ici 1 : Set ℕ) → ℕ × ℝ) ↦
        (u ⟨j + 1, Nat.succ_le_succ (Nat.zero_le j)⟩).1) k g *
          (g ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k)⟩).2
    have hψ : Measurable ψ := Measurable.tsum fun k ↦ (measurable_from_top.comp
      (measurable_cycleStart (fun j ↦ measurable_fst.comp (measurable_pi_apply _)) k)).mul
      (measurable_snd.comp (measurable_pi_apply _))
    have hφ : Measurable φ := measurable_from_top.comp (measurable_fst.comp (measurable_pi_apply _))
    have hcomp := hind_set.comp hφ hψ
    have hr : (ψ ∘ fun a (i : (Set.Ici 1 : Set ℕ)) ↦ (R i a, C i a)) = Z_shift := by
      ext ω; simp only [Function.comp_apply, ψ, Z_shift, cycleStart_eq_sum]
    rwa [hr] at hcomp
  obtain ⟨hF_int, hF_sum, _⟩ := term_integrable_and_summable hγ0 hγ1 hR_meas hC_meas
    hindep hid hC_int hexp_lt
  have hsummable_ae : ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ γ ^ cycleStart R k ω * C k ω := by
    have hlt := lintegral_tsum_enorm_lt_top hF_int hF_sum
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦ (hF_int k).1.eNorm) hlt.ne] with ω hω
    exact Summable.of_norm (tsum_eNorm_ne_top_iff_summable_norm.1 hω.ne)
  have hsplit_ae : Z =ᵐ[P] fun ω ↦ C 0 ω + γ ^ R 0 ω * Z_shift ω := by
    filter_upwards [hsummable_ae] with ω hω
    dsimp only [Z, Z_shift]
    rw [hω.tsum_eq_zero_add, cycleStart_zero, pow_zero, one_mul, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun k ↦ by rw [cycleStart_succ_shift, pow_add, mul_assoc]
  have hZs_int : Integrable Z_shift P := hidZ.symm.integrable_snd
    (qs_renewal_reward_integrable hγ0 hγ1 hR_meas hC_meas hindep hid hC_int hexp_lt)
  calc
    ∫ ω, Z ω ∂P = ∫ ω, C 0 ω + γ ^ R 0 ω * Z_shift ω ∂P := integral_congr_ae hsplit_ae
    _ = ∫ ω, C 0 ω ∂P + ∫ ω, γ ^ R 0 ω * Z_shift ω ∂P :=
      integral_add hC_int (hind_shift.integrable_mul (integrable_pow_nat hγ0 hγ1 (hR_meas 0))
        hZs_int)
    _ = ∫ ω, C 0 ω ∂P + (∫ ω, γ ^ R 0 ω ∂P) * ∫ ω, Z ω ∂P := by
      rw [hind_shift.integral_fun_mul_eq_mul_integral
        (measurable_from_top.comp (hR_meas 0)).aestronglyMeasurable hZs_int.1, hidZ.integral_eq]

/-- Closed-form discounted renewal-reward identity (`prop:QS`, `minor1.tex` line 3114):
`E[∑_{k=0}^∞ γ^{T_k} C_k] = E[C_0] / (1 - E[γ^{R_0}])`. -/
theorem qs_renewal_reward_identity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℕ → Ω → ℕ} {C : ℕ → Ω → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hR_meas : ∀ j, Measurable (R j)) (hC_meas : ∀ j, Measurable (C j))
    (hindep : iIndepFun (fun j ω ↦ (R j ω, C j ω)) P)
    (hid : ∀ j, IdentDistrib (fun ω ↦ (R j ω, C j ω)) (fun ω ↦ (R 0 ω, C 0 ω)) P P)
    (hC_int : Integrable (C 0) P) (hexp_lt : ∫ ω, γ ^ R 0 ω ∂P < 1) :
    ∫ ω, (∑' k : ℕ, γ ^ cycleStart R k ω * C k ω) ∂P =
      (∫ ω, C 0 ω ∂P) / (1 - ∫ ω, γ ^ R 0 ω ∂P) := by
  have hrec := qs_renewal_reward_recursion hγ0 hγ1 hR_meas hC_meas hindep hid hC_int hexp_lt
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hexp_lt.ne') (by linarith)

private lemma identDistrib_infinitePi_eval {Ω₀ β : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace β] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {f : Ω₀ → β} (hf : Measurable f) (j : ℕ) :
    IdentDistrib (fun w : ℕ → Ω₀ ↦ f (w j)) (fun w : ℕ → Ω₀ ↦ f (w 0))
      (Measure.infinitePi fun _ : ℕ ↦ P₀) (Measure.infinitePi fun _ : ℕ ↦ P₀) := by
  refine ⟨(hf.comp (measurable_pi_apply j)).aemeasurable,
    (hf.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
  change Measure.map (f ∘ fun w : ℕ → Ω₀ ↦ w j) _ = Measure.map (f ∘ fun w : ℕ → Ω₀ ↦ w 0) _
  rw [← Measure.map_map hf (measurable_pi_apply j),
    ← Measure.map_map hf (measurable_pi_apply 0),
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

private lemma integral_infinitePi_eval {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {f : Ω₀ → ℝ} (hf : Measurable f) :
    ∫ w : ℕ → Ω₀, f (w 0) ∂(Measure.infinitePi fun _ : ℕ ↦ P₀) = ∫ w₀ : Ω₀, f w₀ ∂P₀ := by
  rw [← integral_map (φ := fun x : ℕ → Ω₀ ↦ x 0) (measurable_pi_apply 0).aemeasurable
    hf.aestronglyMeasurable, Measure.infinitePi_map_eval]

/-- Product-space geometric moment factorization on `Measure.infinitePi (fun _ : ℕ ↦ P₀)`. -/
theorem hasLaw_cycleStart_gammas {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (len : Ω₀ → ℕ)
    (hlen : Measurable len) (γ : ℝ) (k : ℕ) :
    ∫ w : ℕ → Ω₀, γ ^ cycleStart (fun j w' ↦ len (w' j)) k w
        ∂(Measure.infinitePi fun _ : ℕ ↦ P₀) =
      (∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀) ^ k := by
  rw [exp_gamma_cycleStart_eq_pow (R := fun j (w : ℕ → Ω₀) ↦ len (w j)) γ k
      (fun j ↦ hlen.comp (measurable_pi_apply j)) (iIndepFun_infinitePi fun _ ↦ hlen)
      (identDistrib_infinitePi_eval P₀ hlen),
    integral_infinitePi_eval P₀ (f := fun w₀ ↦ γ ^ len w₀) (measurable_from_top.comp hlen)]

/-- Proposition `prop:QS`(a) (`eq:QS_fixed_cost`) on `Measure.infinitePi`:
the expected discounted stream of fixed costs `c₀` paid at every renewal epoch `T_k` equals
`qsFixedCostFormula c₀ (∫ w₀, γ ^ len w₀ ∂P₀) = c₀ / (1 - E[γ^{R_Q}])`. -/
theorem prop_QS_fixed_cost_infinitePi {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (len : Ω₀ → ℕ)
    (hlen : Measurable len) {γ c₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlen_pos : ∀ᵐ w₀ ∂P₀, 1 ≤ len w₀) :
    ∫ w : ℕ → Ω₀, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ len (w' j)) k w * c₀)
        ∂(Measure.infinitePi fun _ : ℕ ↦ P₀) =
      qsFixedCostFormula c₀ (∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀) := by
  let PInf : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ P₀
  let fpair : Ω₀ → ℕ × ℝ := fun w₀ ↦ (len w₀, c₀)
  have hpair : Measurable fpair := hlen.prodMk measurable_const
  have h0_eq : ∫ w : ℕ → Ω₀, γ ^ len (w 0) ∂PInf = ∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀ :=
    integral_infinitePi_eval P₀ (measurable_from_top.comp hlen)
  have hlt : ∫ w : ℕ → Ω₀, γ ^ len (w 0) ∂PInf < 1 := by
    rw [h0_eq]
    exact (integral_pow_qsStopping_lt_one hγ0 hγ1 hlen hlen_pos).2.2
  rw [qs_renewal_reward_identity (R := fun j (w : ℕ → Ω₀) ↦ len (w j))
      (C := fun _ _ ↦ c₀) hγ0.le hγ1.le (fun j ↦ hlen.comp (measurable_pi_apply j))
      (fun _ ↦ measurable_const) (iIndepFun_infinitePi fun _ ↦ hpair)
      (identDistrib_infinitePi_eval P₀ hpair) (integrable_const c₀) hlt,
    integral_const, probReal_univ, smul_eq_mul, one_mul, h0_eq, qsFixedCostFormula_def]

/-- Policy-level Proposition `prop:QS`(a) (`eq:QS_fixed_cost`): under a `(Q, S)` policy with
`S ≥ 0`, `∃ i, S_i > 0`, threshold `Q > 0`, and single-cycle aggregate demand `D_agg ≥ Q` a.s.,
an order of strictly positive total quantity is placed at every epoch `T_k`, yielding expected
discounted fixed cost `qsFixedCostFormula C.fixedCost (E[γ^{R_Q}])`. -/
theorem prop_QS_fixed_cost_of_qsPolicy {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (C : SJRPCosts d)
    (S : EuclideanSpace ℝ (Fin d)) (hS_nn : S ∈ nonnegOrderSet d)
    (hS_pos : ∃ i : Fin d, 0 < S i) {Q γ : ℝ} (hQ : 0 < Q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (len : Ω₀ → ℕ) (hlen : Measurable len) (D_agg : Ω₀ → ℝ)
    (hcycle : ∀ᵐ w₀ ∂P₀, 1 ≤ len w₀ ∧ Q ≤ D_agg w₀) :
    let PInf : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ P₀
    let fixedAt : ℕ → (ℕ → Ω₀) → ℝ := fun k w ↦
      if 0 < (if k = 0 then ∑ i : Fin d, S i else D_agg (w (k - 1))) then C.fixedCost else 0
    ∫ w : ℕ → Ω₀, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ len (w' j)) k w * fixedAt k w) ∂PInf =
      qsFixedCostFormula C.fixedCost (∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀) := by
  dsimp only
  let PInf : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ P₀
  have hS_sum : 0 < ∑ i : Fin d, S i := by
    obtain ⟨i₀, hi₀⟩ := hS_pos
    exact Finset.sum_pos' (fun i _ ↦ (mem_nonnegOrderSet.mp hS_nn) i)
      ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hD_all : ∀ᵐ w : ℕ → Ω₀ ∂PInf, ∀ k : ℕ, Q ≤ D_agg (w k) := by
    rw [ae_all_iff]
    exact fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P₀) k).quasiMeasurePreserving.ae
      (hcycle.mono fun _ hw ↦ hw.2)
  have hcongr : (fun w : ℕ → Ω₀ ↦
      ∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ len (w' j)) k w *
        (if 0 < (if k = 0 then ∑ i : Fin d, S i else D_agg (w (k - 1)))
          then C.fixedCost else 0)) =ᵐ[PInf]
      fun w : ℕ → Ω₀ ↦
        ∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ len (w' j)) k w * C.fixedCost := by
    filter_upwards [hD_all] with w hw
    congr 1 with k
    rcases k with _ | k
    · simp [hS_sum]
    · simp [hQ.trans_le (hw k)]
  rw [integral_congr_ae hcongr]
  exact prop_QS_fixed_cost_infinitePi P₀ len hlen hγ0 hγ1 (hcycle.mono fun _ hw ↦ hw.1)

private lemma measurable_range_sum {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {len : Ω₀ → ℕ} {f : ℕ → Ω₀ → ℝ} (hlen : Measurable len) (hf : ∀ r, Measurable (f r)) :
    Measurable fun w₀ ↦ ∑ r ∈ Finset.range (len w₀), f r w₀ := by
  have hfun : (fun w₀ ↦ ∑ r ∈ Finset.range (len w₀), f r w₀) =
      fun w₀ ↦ ∑' r : ℕ, if r < len w₀ then f r w₀ else 0 := by
    ext w₀
    calc
      ∑ r ∈ Finset.range (len w₀), f r w₀ =
          ∑ r ∈ Finset.range (len w₀), if r < len w₀ then f r w₀ else 0 :=
        Finset.sum_congr rfl fun r hr ↦ (ite_eq_left (Finset.mem_range.mp hr)).symm
      _ = ∑' r : ℕ, if r < len w₀ then f r w₀ else 0 :=
        (tsum_eq_sum fun r hr ↦ ite_eq_right (by simpa using hr)).symm
  rw [hfun]
  exact Measurable.tsum fun r ↦
    Measurable.ite (measurableSet_lt measurable_const hlen) (hf r) measurable_const

private lemma measurable_eval_at_nat {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {len : Ω₀ → ℕ} {f : ℕ → Ω₀ → ℝ} (hlen : Measurable len) (hf : ∀ r, Measurable (f r)) :
    Measurable fun w₀ ↦ f (len w₀) w₀ := by
  have hfun : (fun w₀ ↦ f (len w₀) w₀) =
      fun w₀ ↦ ∑' r : ℕ, if len w₀ = r then f r w₀ else 0 := by
    ext w₀
    rw [tsum_eq_single (len w₀) (fun r hr ↦ ite_eq_right hr.symm), ite_eq_left rfl]
  rw [hfun]
  exact Measurable.tsum fun r ↦
    Measurable.ite (measurableSet_eq_fun hlen measurable_const) (hf r) measurable_const

/-- Proposition `prop:QS`(b) (`eq:QS_item_cost`) on `Measure.infinitePi`:
adding initial variable ordering cost `c_i S_i` at `t = 0` to the infinite-horizon discounted
renewal sum of single-cycle holding/backlogging and cycle-end variable ordering costs yields
`qsItemCostFormula`. -/
theorem prop_QS_item_cost {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (len : Ω₀ → ℕ) (Dᵢ : ℕ → Ω₀ → ℝ)
    (cᵢ Sᵢ γ hᵢ pᵢ : ℝ) (hlen : Measurable len) (hD : ∀ r, Measurable (Dᵢ r))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlen_pos : ∀ᵐ w₀ ∂P₀, 1 ≤ len w₀)
    (hInt_state : Integrable (fun w₀ ↦
      ∑ r ∈ Finset.range (len w₀), γ ^ r * sjrpItemStateCost hᵢ pᵢ (Sᵢ - Dᵢ (r + 1) w₀)) P₀)
    (hInt_dem : Integrable (fun w₀ ↦ γ ^ len w₀ * Dᵢ (len w₀) w₀) P₀) :
    let PInf : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ P₀
    let cycleItemCost : Ω₀ → ℝ := fun w₀ ↦
      (∑ r ∈ Finset.range (len w₀), γ ^ r * sjrpItemStateCost hᵢ pᵢ (Sᵢ - Dᵢ (r + 1) w₀)) +
        γ ^ len w₀ * (cᵢ * Dᵢ (len w₀) w₀)
    cᵢ * Sᵢ + ∫ w : ℕ → Ω₀,
        (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ len (w' j)) k w * cycleItemCost (w k)) ∂PInf =
      qsItemCostFormula cᵢ Sᵢ (∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀)
        (∫ w₀ : Ω₀,
          ∑ r ∈ Finset.range (len w₀), γ ^ r * sjrpItemStateCost hᵢ pᵢ (Sᵢ - Dᵢ (r + 1) w₀) ∂P₀)
        (∫ w₀ : Ω₀, γ ^ len w₀ * Dᵢ (len w₀) w₀ ∂P₀) := by
  dsimp only
  let PInf : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ P₀
  let stateCost : Ω₀ → ℝ := fun w₀ ↦
    ∑ r ∈ Finset.range (len w₀), γ ^ r * sjrpItemStateCost hᵢ pᵢ (Sᵢ - Dᵢ (r + 1) w₀)
  let cycleItemCost : Ω₀ → ℝ := fun w₀ ↦ stateCost w₀ + γ ^ len w₀ * (cᵢ * Dᵢ (len w₀) w₀)
  have hcost : Measurable (sjrpItemStateCost hᵢ pᵢ) := by
    simp_rw [funext (sjrpItemStateCost_def hᵢ pᵢ)]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hstate_meas : Measurable stateCost := measurable_range_sum hlen fun r ↦
    measurable_const.mul (hcost.comp (measurable_const.sub (hD (r + 1))))
  have hcycle_meas : Measurable cycleItemCost := hstate_meas.add
    ((measurable_from_top.comp hlen).mul (measurable_const.mul (measurable_eval_at_nat hlen hD)))
  have hcycle_eq : cycleItemCost = fun w₀ ↦ stateCost w₀ + cᵢ * (γ ^ len w₀ * Dᵢ (len w₀) w₀) := by
    ext w₀; dsimp only [cycleItemCost]; ring
  have hcycle_int : Integrable cycleItemCost P₀ :=
    hcycle_eq ▸ hInt_state.add (hInt_dem.const_mul cᵢ)
  have hC0_eq : ∫ w : ℕ → Ω₀, cycleItemCost (w 0) ∂PInf = ∫ w₀ : Ω₀, cycleItemCost w₀ ∂P₀ :=
    integral_infinitePi_eval P₀ hcycle_meas
  have hR0_eq : ∫ w : ℕ → Ω₀, γ ^ len (w 0) ∂PInf = ∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀ :=
    integral_infinitePi_eval P₀ (measurable_from_top.comp hlen)
  have hlt : ∫ w : ℕ → Ω₀, γ ^ len (w 0) ∂PInf < 1 := by
    rw [hR0_eq]
    exact (integral_pow_qsStopping_lt_one hγ0 hγ1 hlen hlen_pos).2.2
  have hC0_int : Integrable (fun w : ℕ → Ω₀ ↦ cycleItemCost (w 0)) PInf :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P₀) 0).integrable_comp_of_integrable hcycle_int
  have hrew := qs_renewal_reward_identity (R := fun j (w : ℕ → Ω₀) ↦ len (w j))
    (C := fun j (w : ℕ → Ω₀) ↦ cycleItemCost (w j)) hγ0.le hγ1.le
    (fun j ↦ hlen.comp (measurable_pi_apply j))
    (fun j ↦ hcycle_meas.comp (measurable_pi_apply j))
    (iIndepFun_infinitePi fun _ ↦ hlen.prodMk hcycle_meas)
    (identDistrib_infinitePi_eval P₀ (hlen.prodMk hcycle_meas)) hC0_int hlt
  have hcycle_integral : ∫ w₀ : Ω₀, cycleItemCost w₀ ∂P₀ =
      ∫ w₀ : Ω₀, stateCost w₀ ∂P₀ + cᵢ * ∫ w₀ : Ω₀, γ ^ len w₀ * Dᵢ (len w₀) w₀ ∂P₀ := by
    rw [hcycle_eq, integral_add hInt_state (hInt_dem.const_mul cᵢ), integral_const_mul]
  rw [hrew, hC0_eq, hR0_eq, hcycle_integral, qsItemCostFormula_def]

end RenewalRewardAndPropQS

/-! ### Optimal Base-Stock Reduction (`eq:optimalbasestock_QS`) & `(Q, S)` Witnesses -/

section OptimalBaseStockAndWitness

/-- Exact positive affine relation between `qsItemCostFormula` and `qsOptimalBaseStockObj`
(`eq:optimalbasestock_QS`, `minor1.tex` line 3148). -/
theorem qsOptimalBaseStockObj_eq_affine_itemCost {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (cᵢ γ hᵢ pᵢ : ℝ)
    (R_Q : Ω → ℕ) (Dᵢ : ℕ → Ω → ℝ) (expDiscDemand y : ℝ)
    (hIntG : Integrable (fun ω ↦ γ ^ R_Q ω) P)
    (hIntS : Integrable (fun ω ↦
      ∑ r ∈ Finset.range (R_Q ω), γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω)) P)
    (hlt : ∫ ω, γ ^ R_Q ω ∂P < 1) :
    (1 - ∫ ω, γ ^ R_Q ω ∂P) *
        qsItemCostFormula cᵢ y (∫ ω, γ ^ R_Q ω ∂P)
          (∫ ω, ∑ r ∈ Finset.range (R_Q ω),
            γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω) ∂P)
          expDiscDemand =
      qsOptimalBaseStockObj P cᵢ γ hᵢ pᵢ R_Q Dᵢ y + cᵢ * expDiscDemand := by
  have hne : 1 - ∫ ω, γ ^ R_Q ω ∂P ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hInt1 : Integrable (fun ω ↦ (1 - γ ^ R_Q ω) * cᵢ * y) P :=
    (((integrable_const 1).sub hIntG).mul_const cᵢ).mul_const y
  rw [qsItemCostFormula_def, qsOptimalBaseStockObj_def, integral_add hInt1 hIntS,
    integral_mul_const, integral_mul_const, integral_sub (integrable_const 1) hIntG,
    integral_const, probReal_univ, smul_eq_mul, mul_one]
  field_simp [hne]
  ring

/-- Base-stock optimization equivalence (`eq:optimalbasestock_QS`): minimizing the per-item
`(Q, S)` discounted cost `qsItemCostFormula` over `y ∈ Ici 0` is equivalent (`IsMinOn`) to
minimizing `qsOptimalBaseStockObj P cᵢ γ hᵢ pᵢ R_Q Dᵢ` over `y ∈ Ici 0`. -/
theorem qsOptimalBaseStockObj_isMinOn_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (cᵢ γ hᵢ pᵢ : ℝ)
    (R_Q : Ω → ℕ) (Dᵢ : ℕ → Ω → ℝ) (expDiscDemand : ℝ)
    (hIntG : Integrable (fun ω ↦ γ ^ R_Q ω) P)
    (hIntS : ∀ y : ℝ, Integrable (fun ω ↦
      ∑ r ∈ Finset.range (R_Q ω), γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω)) P)
    (hlt : ∫ ω, γ ^ R_Q ω ∂P < 1) (y₀ : ℝ) :
    IsMinOn (fun y ↦ qsItemCostFormula cᵢ y (∫ ω, γ ^ R_Q ω ∂P)
        (∫ ω, ∑ r ∈ Finset.range (R_Q ω),
          γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω) ∂P)
        expDiscDemand) (Ici (0 : ℝ)) y₀ ↔
      IsMinOn (qsOptimalBaseStockObj P cᵢ γ hᵢ pᵢ R_Q Dᵢ) (Ici (0 : ℝ)) y₀ := by
  have hpos : 0 < 1 - ∫ ω, γ ^ R_Q ω ∂P := sub_pos.mpr hlt
  simp only [isMinOn_iff]
  refine ⟨fun hmin y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left (hmin y hy) hpos.le
    rw [qsOptimalBaseStockObj_eq_affine_itemCost P cᵢ γ hᵢ pᵢ R_Q Dᵢ expDiscDemand y₀
        hIntG (hIntS y₀) hlt,
      qsOptimalBaseStockObj_eq_affine_itemCost P cᵢ γ hᵢ pᵢ R_Q Dᵢ expDiscDemand y
        hIntG (hIntS y) hlt] at hmul
    linarith
  · have hadd : qsOptimalBaseStockObj P cᵢ γ hᵢ pᵢ R_Q Dᵢ y₀ + cᵢ * expDiscDemand ≤
        qsOptimalBaseStockObj P cᵢ γ hᵢ pᵢ R_Q Dᵢ y + cᵢ * expDiscDemand := by linarith [hmin y hy]
    rw [← qsOptimalBaseStockObj_eq_affine_itemCost P cᵢ γ hᵢ pᵢ R_Q Dᵢ expDiscDemand y₀
        hIntG (hIntS y₀) hlt,
      ← qsOptimalBaseStockObj_eq_affine_itemCost P cᵢ γ hᵢ pᵢ R_Q Dᵢ expDiscDemand y
        hIntG (hIntS y) hlt] at hadd
    exact le_of_mul_le_mul_left hadd hpos

/-- Stopping-time form of `qsOptimalBaseStockObj_isMinOn_iff` deriving integrability and
`E[γ^{R_Q}] < 1` from `0 < γ < 1`, `Measurable R_Q`, and `1 ≤ R_Q` a.s. -/
theorem qsOptimalBaseStockObj_isMinOn_iff_of_stopping {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (cᵢ γ hᵢ pᵢ : ℝ)
    (R_Q : Ω → ℕ) (Dᵢ : ℕ → Ω → ℝ) (expDiscDemand : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hR_meas : Measurable R_Q) (hR_pos : ∀ᵐ ω ∂P, 1 ≤ R_Q ω)
    (hIntS : ∀ y : ℝ, Integrable (fun ω ↦
      ∑ r ∈ Finset.range (R_Q ω), γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω)) P)
    (y₀ : ℝ) :
    IsMinOn (fun y ↦ qsItemCostFormula cᵢ y (∫ ω, γ ^ R_Q ω ∂P)
        (∫ ω, ∑ r ∈ Finset.range (R_Q ω),
          γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω) ∂P)
        expDiscDemand) (Ici (0 : ℝ)) y₀ ↔
      IsMinOn (qsOptimalBaseStockObj P cᵢ γ hᵢ pᵢ R_Q Dᵢ) (Ici (0 : ℝ)) y₀ :=
  qsOptimalBaseStockObj_isMinOn_iff P cᵢ γ hᵢ pᵢ R_Q Dᵢ expDiscDemand
    (integrable_pow_nat hγ0.le hγ1.le hR_meas) hIntS
    (integral_pow_qsStopping_lt_one hγ0 hγ1 hR_meas hR_pos).2.2 y₀

/-- Non-vacuous `(Q, S)` witness on `atkinsTwoDimBaseCosts` (`tab:atkins12item_description`):
under weekly demand `![0.5, 0.5]` (aggregate `1` per week) on `Measure.infinitePi` with `Q = 2`,
the stopping time is `R_Q = 2`, `E[γ^{R_Q}] = γ^2 < 1`, and both `eq:QS_fixed_cost` and
`eq:QS_item_cost` evaluate exactly. -/
theorem atkinsTwoDim_qs_renewal_witness :
    let P₀ : Measure Unit := Measure.dirac ()
    let PInf : Measure (ℕ → Unit) := Measure.infinitePi fun _ : ℕ ↦ P₀
    let ξ₀ : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![0.5, 0.5]
    let D_agg : ℕ → Unit → ℝ := fun r u ↦ ∑ i : Fin 2, discreteCumulativeDemand ξ₀ r u i
    let R_Q : Unit → ℕ := fun u ↦ qsAggregateStoppingTime (fun r ↦ D_agg r u) 2
    let γ : ℝ := atkinsTwoDimBaseCosts.discount
    let D₀ : ℕ → Unit → ℝ := fun r u ↦ discreteCumulativeDemand ξ₀ r u 0
    let cycleItem₀ : Unit → ℝ := fun u ↦
      (∑ r ∈ Finset.range (R_Q u), γ ^ r *
        sjrpItemStateCost (atkinsTwoDimBaseCosts.holdCost 0)
          (atkinsTwoDimBaseCosts.penaltyCost 0) (2 - D₀ (r + 1) u)) +
      γ ^ R_Q u * (atkinsTwoDimBaseCosts.varCost 0 * D₀ (R_Q u) u)
    R_Q () = 2 ∧
      ∫ u, γ ^ R_Q u ∂P₀ = 0.05 ^ 2 ∧
      ∫ u, γ ^ R_Q u ∂P₀ < 1 ∧
      ∫ w, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ R_Q (w' j)) k w *
          atkinsTwoDimBaseCosts.fixedCost) ∂PInf =
        qsFixedCostFormula 50 (0.05 ^ 2) ∧
      atkinsTwoDimBaseCosts.varCost 0 * 2 +
          ∫ w, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ R_Q (w' j)) k w *
            cycleItem₀ (w k)) ∂PInf =
        qsItemCostFormula 0.1 2 (0.05 ^ 2) 3.1 (0.05 ^ 2) := by
  dsimp only
  let P₀ : Measure Unit := Measure.dirac ()
  let PInf : Measure (ℕ → Unit) := Measure.infinitePi fun _ : ℕ ↦ P₀
  let ξ₀ : ℕ → Unit → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![0.5, 0.5]
  let D_agg : ℕ → Unit → ℝ := fun r u ↦ ∑ i : Fin 2, discreteCumulativeDemand ξ₀ r u i
  let R_Q : Unit → ℕ := fun u ↦ qsAggregateStoppingTime (fun r ↦ D_agg r u) 2
  let γ : ℝ := atkinsTwoDimBaseCosts.discount
  let D₀ : ℕ → Unit → ℝ := fun r u ↦ discreteCumulativeDemand ξ₀ r u 0
  have hDagg : ∀ r u, D_agg r u = (r : ℝ) := fun r u ↦ by
    dsimp only [D_agg]
    simp_rw [discreteCumulativeDemand_def, WithLp.ofLp_sum, Finset.sum_apply, ξ₀, Fin.sum_univ_two]
    norm_num
    ring
  have hD₀ : ∀ r u, D₀ r u = 0.5 * (r : ℝ) := fun r u ↦ by
    dsimp only [D₀]
    simp_rw [discreteCumulativeDemand_def, WithLp.ofLp_sum, Finset.sum_apply, ξ₀]
    norm_num
    ring
  have hR_eq : ∀ u, R_Q u = 2 := fun u ↦ by
    have hle : R_Q u ≤ 2 := qsAggregateStoppingTime_le (by omega) (by rw [hDagg]; norm_num)
    have hne : {r : ℕ | 1 ≤ r ∧ (2 : ℝ) ≤ D_agg r u}.Nonempty :=
      ⟨2, by omega, by rw [hDagg]; norm_num⟩
    have h1 : 1 ≤ R_Q u := one_le_qsAggregateStoppingTime hne
    have hQ : 2 ≤ D_agg (R_Q u) u := le_eval_qsAggregateStoppingTime hne
    rw [hDagg] at hQ
    have hge : 2 ≤ R_Q u := by
      by_contra! hlt
      have hr1 : R_Q u = 1 := by omega
      rw [hr1] at hQ
      norm_num at hQ
    omega
  have hγ_eq : γ = 0.05 := atkinsTwoDimBaseCosts_discount
  have hγ0 : 0 < γ := by rw [hγ_eq]; norm_num
  have hγ1 : γ < 1 := by rw [hγ_eq]; norm_num
  have hexp : ∫ u, γ ^ R_Q u ∂P₀ = 0.05 ^ 2 := by rw [integral_dirac, hR_eq (), hγ_eq]
  have hfixed : ∫ w, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ R_Q (w' j)) k w *
        atkinsTwoDimBaseCosts.fixedCost) ∂PInf = qsFixedCostFormula 50 (0.05 ^ 2) := by
    rw [prop_QS_fixed_cost_infinitePi P₀ R_Q measurable_from_top hγ0 hγ1
      (Eventually.of_forall fun u ↦ by rw [hR_eq u]; norm_num),
      hexp, atkinsTwoDimBaseCosts_fixedCost]
  have hstate_val : (∫ u, ∑ r ∈ Finset.range (R_Q u), γ ^ r *
      sjrpItemStateCost (atkinsTwoDimBaseCosts.holdCost 0)
        (atkinsTwoDimBaseCosts.penaltyCost 0) (2 - D₀ (r + 1) u) ∂P₀) = 3.1 := by
    rw [integral_dirac, hR_eq (), Finset.sum_range_succ, Finset.sum_range_one,
      atkinsTwoDimBaseCosts_def, hD₀ 1 (), hD₀ 2 (), hγ_eq]
    simp only [Fin.isValue, Matrix.cons_val_zero]
    rw [sjrpItemStateCost_of_nonneg (by norm_num), sjrpItemStateCost_of_nonneg (by norm_num)]
    norm_num
  have hdem_val : (∫ u, γ ^ R_Q u * D₀ (R_Q u) u ∂P₀) = 0.05 ^ 2 := by
    rw [integral_dirac, hR_eq (), hD₀ 2 (), hγ_eq]
    norm_num
  have hitem := prop_QS_item_cost P₀ R_Q D₀ (atkinsTwoDimBaseCosts.varCost 0) 2 γ
    (atkinsTwoDimBaseCosts.holdCost 0) (atkinsTwoDimBaseCosts.penaltyCost 0)
    measurable_from_top (fun _ ↦ measurable_from_top) hγ0 hγ1
    (Eventually.of_forall fun u ↦ by rw [hR_eq u]; norm_num)
    Integrable.of_finite Integrable.of_finite
  rw [hexp, hstate_val, hdem_val] at hitem
  have hvar0 : atkinsTwoDimBaseCosts.varCost 0 = 0.1 := by rw [atkinsTwoDimBaseCosts_def]; simp
  refine ⟨hR_eq (), hexp, by rw [hexp]; norm_num, hfixed, ?_⟩
  simpa only [hvar0] using hitem

/-- Non-degenerate random `(Q, S)` witness with non-constant stopping time `R_Q ∈ {1, 2}`:
on `Bool` with fair coin law `P₀`, cycle demand `![1, 1]` on `true` (`R_Q = 1`) and
`![0.5, 0.5]` on `false` (`R_Q = 2`) with `Q = 2` yields `E[γ^{R_Q}] = (γ + γ^2) / 2 < 1`
and exact `eq:QS_fixed_cost` on `Measure.infinitePi`. -/
theorem atkinsTwoDim_qs_random_cycle_witness :
    let P₀ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let PInf : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ P₀
    let ξ₀ : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun n b ↦
      if n = 0 ∧ b = true then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![0.5, 0.5]
    let D_agg : ℕ → Bool → ℝ := fun r b ↦ ∑ i : Fin 2, discreteCumulativeDemand ξ₀ r b i
    let R_Q : Bool → ℕ := fun b ↦ qsAggregateStoppingTime (fun r ↦ D_agg r b) 2
    let γ : ℝ := atkinsTwoDimBaseCosts.discount
    R_Q true = 1 ∧ R_Q false = 2 ∧
      ∫ b, γ ^ R_Q b ∂P₀ = (0.05 + 0.05 ^ 2) / 2 ∧
      ∫ w, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ R_Q (w' j)) k w *
          atkinsTwoDimBaseCosts.fixedCost) ∂PInf =
        qsFixedCostFormula 50 ((0.05 + 0.05 ^ 2) / 2) := by
  dsimp only
  let P₀ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP₀ : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    simp only [P₀, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  let PInf : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ P₀
  let ξ₀ : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun n b ↦
    if n = 0 ∧ b = true then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![0.5, 0.5]
  let D_agg : ℕ → Bool → ℝ := fun r b ↦ ∑ i : Fin 2, discreteCumulativeDemand ξ₀ r b i
  let R_Q : Bool → ℕ := fun b ↦ qsAggregateStoppingTime (fun r ↦ D_agg r b) 2
  let γ : ℝ := atkinsTwoDimBaseCosts.discount
  have hD_true1 : D_agg 1 true = 2 := by
    simp only [D_agg, discreteCumulativeDemand_def, Finset.range_one, Finset.sum_singleton,
      ξ₀, and_self, ↓reduceIte, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hD_false1 : D_agg 1 false = 1 := by
    simp only [D_agg, discreteCumulativeDemand_def, Finset.range_one, Finset.sum_singleton,
      ξ₀, Bool.false_eq_true, and_false, ↓reduceIte, Fin.sum_univ_two, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hD_false2 : D_agg 2 false = 2 := by
    simp only [D_agg, discreteCumulativeDemand_def, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, WithLp.ofLp_add, Pi.add_apply, ξ₀, Bool.false_eq_true, and_false,
      ↓reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hRt : R_Q true = 1 := by
    have hle : R_Q true ≤ 1 := qsAggregateStoppingTime_le (le_refl 1) hD_true1.ge
    have h1 : 1 ≤ R_Q true := one_le_qsAggregateStoppingTime ⟨1, le_refl 1, hD_true1.ge⟩
    omega
  have hRf : R_Q false = 2 := by
    have hle : R_Q false ≤ 2 := qsAggregateStoppingTime_le (by omega) hD_false2.ge
    have hne : {r : ℕ | 1 ≤ r ∧ (2 : ℝ) ≤ D_agg r false}.Nonempty := ⟨2, by omega, hD_false2.ge⟩
    have h1 : 1 ≤ R_Q false := one_le_qsAggregateStoppingTime hne
    have hQ : 2 ≤ D_agg (R_Q false) false := le_eval_qsAggregateStoppingTime hne
    have hge : 2 ≤ R_Q false := by
      by_contra! hlt
      have hr1 : R_Q false = 1 := by omega
      rw [hr1, hD_false1] at hQ
      norm_num at hQ
    omega
  have hγ_eq : γ = 0.05 := atkinsTwoDimBaseCosts_discount
  have hint_eval : ∫ b, γ ^ R_Q b ∂P₀ = (0.05 + 0.05 ^ 2) / 2 := by
    have ht : Integrable (fun b ↦ γ ^ R_Q b) ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      Integrable.of_finite.smul_measure (by simp)
    have hf : Integrable (fun b ↦ γ ^ R_Q b) ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      Integrable.of_finite.smul_measure (by simp)
    dsimp only [P₀]
    rw [integral_add_measure ht hf, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, hRt, hRf, hγ_eq]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, pow_one]
    ring
  have hlen_pos : ∀ᵐ b ∂P₀, 1 ≤ R_Q b := Eventually.of_forall fun b ↦ by
    cases b <;> simp [hRt, hRf]
  have hfixed : ∫ w, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ R_Q (w' j)) k w *
        atkinsTwoDimBaseCosts.fixedCost) ∂PInf = qsFixedCostFormula 50 ((0.05 + 0.05 ^ 2) / 2) := by
    rw [prop_QS_fixed_cost_infinitePi P₀ R_Q measurable_from_top
        (by rw [hγ_eq]; norm_num) (by rw [hγ_eq]; norm_num) hlen_pos,
      hint_eval, atkinsTwoDimBaseCosts_fixedCost]
  exact ⟨hRt, hRf, hint_eval, hfixed⟩

end OptimalBaseStockAndWitness

/-! ### 1-Dimensional Sulem Diffusion Benchmark Validation (`app:D`, `tab:lowtestbed`) -/

section SulemOneDimBenchmark

/-- Parameter validation for the 1D Sulem benchmark (`tab:lowtestbed`, App. D):
$c_0 = 1.5$, $c_1 = 1$, $h = 0.5$, $p = 2$, $r = 0.05$, all strictly positive with $r < 1$. -/
theorem sulemOneDimCosts_admissible :
    sulemOneDimCosts.fixedCost = 1.5 ∧
      sulemOneDimCosts.varCost 0 = 1 ∧
      sulemOneDimCosts.holdCost 0 = 0.5 ∧
      sulemOneDimCosts.penaltyCost 0 = 2 ∧
      sulemOneDimCosts.discount = 0.05 ∧
      0 < sulemOneDimCosts.fixedCost ∧
      (∀ i : Fin 1, 0 < sulemOneDimCosts.varCost i) ∧
      (∀ i : Fin 1, 0 < sulemOneDimCosts.holdCost i) ∧
      (∀ i : Fin 1, 0 < sulemOneDimCosts.penaltyCost i) ∧
      (0 < sulemOneDimCosts.discount ∧ sulemOneDimCosts.discount < 1) := by
  rw [sulemOneDimCosts_def]
  refine ⟨rfl, by simp, by simp, by simp, rfl, by norm_num, ?_, ?_, ?_, by norm_num⟩ <;>
    exact fun i ↦ by fin_cases i; norm_num

/-- Exact moment matching for the 1D Sulem lognormal reference jump size (`app:D`, `minor1.tex`
line 3595): with `v = Real.log (5 / 4)` and `m = Real.log 2 - v / 2`, `logNormalMeasure m v` has
mean `2` and variance `1`, is non-degenerate (`v ≠ 0`), and has strictly positive density on
`(0, ∞)`. -/
theorem sulemOneDim_reference_logNormal :
    let v : ℝ≥0 := ⟨Real.log (5 / 4), Real.log_nonneg (by norm_num)⟩
    let m : ℝ := Real.log 2 - (v : ℝ) / 2
    ∫ x, x ∂logNormalMeasure m v = 2 ∧
      Var[id; logNormalMeasure m v] = 1 ∧
      v ≠ 0 ∧
      ∀ x : ℝ, 0 < x → 0 < logNormalPDFReal m v x := by
  dsimp only
  let v : ℝ≥0 := ⟨Real.log (5 / 4), Real.log_nonneg (by norm_num)⟩
  let m : ℝ := Real.log 2 - (v : ℝ) / 2
  have hv_pos : (0 : ℝ) < (v : ℝ) := Real.log_pos (by norm_num)
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, NNReal.coe_zero] at hv_pos; exact lt_irrefl 0 hv_pos
  have hmean : ∫ x, x ∂logNormalMeasure m v = 2 := by
    rw [integral_id_logNormalMeasure, show m + (v : ℝ) / 2 = Real.log 2 by dsimp only [m]; ring,
      Real.exp_log (by norm_num)]
  have hvar : Var[id; logNormalMeasure m v] = 1 := by
    rw [variance_id_logNormalMeasure, show Real.exp (v : ℝ) = 5 / 4 from Real.exp_log (by norm_num)]
    have hexp2 : Real.exp (2 * m + (v : ℝ)) = 4 := by
      rw [show 2 * m + (v : ℝ) = ((2 : ℕ) : ℝ) * Real.log 2 by dsimp only [m]; push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    rw [hexp2]
    norm_num
  exact ⟨hmean, hvar, hv_ne, fun x hx ↦ logNormalPDFReal_pos m hv_ne hx⟩

private lemma sjrpOrderCost_nonneg_of_mem {d : ℕ} {C : SJRPCosts d} {y : EuclideanSpace ℝ (Fin d)}
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i : Fin d, 0 ≤ C.varCost i) (hy : y ∈ nonnegOrderSet d) :
    0 ≤ sjrpOrderCost C y := by
  rw [sjrpOrderCost_def]
  rw [mem_nonnegOrderSet] at hy
  split_ifs
  · exact add_nonneg hc₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hy i))
  · exact le_rfl

/-- Nonnegativity of the continuous-time impulse-control objective (`eq:discountedinventorycont`)
whenever cost parameters and all impulse order vectors are nonnegative. -/
theorem impulseDiscountedCost_nonneg {d d' : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : SJRPCosts d) (μ : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d') ℝ) (B : ℝ → Ω → EuclideanSpace ℝ (Fin d'))
    (x : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Ω → ℝ)
    (y : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hc₀ : 0 ≤ C.fixedCost) (hc : ∀ i : Fin d, 0 ≤ C.varCost i)
    (hh : ∀ i : Fin d, 0 ≤ C.holdCost i) (hp : ∀ i : Fin d, 0 ≤ C.penaltyCost i)
    (hy : ∀ j ω, y j ω ∈ nonnegOrderSet d) :
    0 ≤ impulseDiscountedCost P C μ σ B x τ y := by
  rw [impulseDiscountedCost_def]
  refine integral_nonneg fun ω ↦ add_nonneg ?_ ?_
  · exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦
      mul_nonneg (Real.exp_pos _).le (sjrpStateCost_nonneg C hh hp _)
  · exact tsum_nonneg fun j ↦
      mul_nonneg (Real.exp_pos _).le (sjrpOrderCost_nonneg_of_mem hc₀ hc (hy j ω))

/-- 1-dimensional Sulem continuous-time benchmark validation (`app:D`, `tab:lowtestbed`,
`eq:discountedinventorycont`):
(1) `impulseDiscountedCost` is nonnegative for arbitrary nonnegative impulse orders on
`sulemOneDimCosts`;
(2) with `tab:lowtestbed` drift `μ = ![1]` and volatility `σ = ![0.2]` under deterministic zero
noise and zero orders from `x = 0`, `impulseDiscountedCost` evaluates exactly to `800 > 0`;
(3) `sulemOneDimHyperparameters` satisfies step size `0.8 / 200 = 0.004 ≤ 0.005` and total
iterations `5000 + 5000 + 5000 = 15000`. -/
theorem sulemOneDim_continuous_benchmark_pos :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (μ : EuclideanSpace ℝ (Fin 1)) (σ : Matrix (Fin 1) (Fin 1) ℝ)
      (B : ℝ → Ω → EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 1))
      (τ : ℕ → Ω → ℝ) (y : ℕ → Ω → EuclideanSpace ℝ (Fin 1)),
      (∀ j ω, y j ω ∈ nonnegOrderSet 1) →
      0 ≤ impulseDiscountedCost P sulemOneDimCosts μ σ B x τ y) ∧
      (impulseDiscountedCost (Measure.dirac ()) sulemOneDimCosts
          (WithLp.toLp 2 ![1]) (Matrix.of (fun _ _ ↦ (0.2 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ)
          (fun _ _ ↦ 0) 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) = 800 ∧
        0 < impulseDiscountedCost (Measure.dirac ()) sulemOneDimCosts
          (WithLp.toLp 2 ![1]) (Matrix.of (fun _ _ ↦ (0.2 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ)
          (fun _ _ ↦ 0) 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)) ∧
      ((0.8 : ℝ) / (sulemOneDimHyperparameters.timeIntervals : ℝ) = 0.004 ∧
        (0.8 : ℝ) / (sulemOneDimHyperparameters.timeIntervals : ℝ) ≤ 0.005 ∧
        5000 + 5000 + 5000 = sulemOneDimHyperparameters.numIterations) := by
  have hadm := sulemOneDimCosts_admissible
  have hval : impulseDiscountedCost (Measure.dirac ()) sulemOneDimCosts
      (WithLp.toLp 2 ![1]) (Matrix.of (fun _ _ ↦ (0.2 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ _ ↦ 0) 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) = 800 := by
    rw [impulseDiscountedCost_def, integral_dirac]
    simp only [sjrpOrderCost_zero, mul_zero, tsum_zero, add_zero, sulemOneDimCosts_discount]
    have hcongr : EqOn (fun t : ℝ ↦ Real.exp (-0.05 * t) *
        sjrpStateCost sulemOneDimCosts (impulseControlledState (WithLp.toLp 2 ![1])
          (Matrix.of (fun _ _ ↦ (0.2 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ ↦ 0) 0
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) t ()))
        (fun t : ℝ ↦ 2 * (t ^ (1 : ℝ) * Real.exp (-0.05 * t ^ (1 : ℝ)))) (Ioi 0) := by
      intro t ht
      dsimp only
      let X0 := impulseControlledState (WithLp.toLp 2 ![1])
        (Matrix.of (fun _ _ ↦ (0.2 : ℝ)) : Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ ↦ 0) 0
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) t ()
      have hcoord : X0 0 = -t := by
        simp [X0, impulseControlledState_def, brownianCumulativeDemand_def]
      have hneg : X0 0 < 0 := by rw [hcoord]; exact neg_lt_zero.mpr ht
      rw [sjrpStateCost_def, Fin.sum_univ_one]
      change Real.exp (-0.05 * t) * sjrpItemStateCost (sulemOneDimCosts.holdCost 0)
        (sulemOneDimCosts.penaltyCost 0) (X0 0) = _
      rw [sjrpItemStateCost_of_neg hneg, hcoord, hadm.2.2.2.1, Real.rpow_one]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_rpow one_pos (by norm_num) (by norm_num),
      show (0.05 : ℝ) ^ (-((1 : ℝ) + 1) / 1) = 400 by norm_num [Real.rpow_neg],
      show Real.Gamma (((1 : ℝ) + 1) / 1) = 1 by norm_num [Real.Gamma_two]]
    norm_num
  have hhyp : (0.8 : ℝ) / (sulemOneDimHyperparameters.timeIntervals : ℝ) = 0.004 ∧
      (0.8 : ℝ) / (sulemOneDimHyperparameters.timeIntervals : ℝ) ≤ 0.005 ∧
      5000 + 5000 + 5000 = sulemOneDimHyperparameters.numIterations := by
    rw [sulemOneDimHyperparameters_def]
    norm_num
  refine ⟨fun P μ σ B x τ y hy ↦ impulseDiscountedCost_nonneg P sulemOneDimCosts μ σ B x τ y
    hadm.2.2.2.2.2.1.le (fun i ↦ (hadm.2.2.2.2.2.2.1 i).le)
    (fun i ↦ (hadm.2.2.2.2.2.2.2.1 i).le) (fun i ↦ (hadm.2.2.2.2.2.2.2.2.1 i).le) hy,
    ⟨hval, by rw [hval]; norm_num⟩, hhyp⟩

end SulemOneDimBenchmark

end Papers.arxiv_2511_11830

end
