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
public import Papers.arxiv_2511_11830.RenewalBenchmarks

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Renewal.Basic

/-!
# Hybrid `(R, Q, S)` Renewal Benchmarks (`arXiv:2511.11830v2`)

Formalization of the hybrid `(R, Q, S)` random-review benchmark theory from App. C.2 of
`minor1.tex` (`arXiv:2511.11830v2`, lines 3216–3265), building on
the `(Q, S)` discounted renewal-reward framework in `Papers.«arxiv-2511.11830».RenewalBenchmarks`:

## Main results

* Hybrid capped stopping time $\tilde{R} = \min\{R_Q, R\}$ (`rqsAggregateStoppingTime_le_left`,
  `rqsAggregateStoppingTime_le_qs`, `one_le_rqsAggregateStoppingTime`,
  `one_le_rqsAggregateStoppingTime_of_tendsto`, `rqsAggregateStoppingTime_eq_qs_of_le`,
  `rqsAggregateStoppingTime_eq_cap_of_lt`, `measurable_rqsAggregateStoppingTime`,
  `ae_one_le_rqsAggregateStoppingTime_of_iid`, `ae_one_le_rqsAggregateStoppingTime_euclid`,
  `integral_pow_rqsStopping_lt_one`);
* Proposition `prop:RQS` (`minor1.tex` lines 3233–3254): discounted fixed ordering cost under
  constant-cycle or a.s. positive cycle demand (`prop_RQS_fixed_cost_infinitePi`,
  `prop_RQS_fixed_cost_of_pos_demand` yielding `rqsFixedCostFormula`), contrasted with the exact
  `sjrpOrderCost` indicator formula `rqsFixedCostExact` (`prop_RQS_fixed_cost_exact`, which
  charges `C.fixedCost` at subsequent cycles only when `0 < D_agg`, and satisfies
  `rqsFixedCostExact_lt_formula` strictly whenever zero-demand cycles occur with positive
  probability), together with the per-item holding, backlogging, and variable ordering cost
  identity (`prop_RQS_item_cost`);
* Optimal base-stock reduction `eq:optimalbasestock_RQS` (`minor1.tex` lines 3256–3265):
  `rqsOptimalBaseStockObj_eq_affine_itemCost`, `rqsOptimalBaseStockObj_isMinOn_iff`, and
  `rqsOptimalBaseStockObj_isMinOn_iff_of_stopping`;
* Concrete two-item witnesses on `atkinsTwoDimBaseCosts`: `atkinsTwoDim_rqs_witness` (uniform
  `Fin 3` law separating `rqsFixedCostExact` from `rqsFixedCostFormula` and verifying
  `prop_RQS_item_cost`), `atkinsTwoDim_rqs_posDemand_witness` (fair-coin `Bool` law verifying
  `prop_RQS_fixed_cost_of_pos_demand`), and `prop_RQS_fixed_cost_iid_counterexample` (genuine
  i.i.d. weekly demand process on `ℕ → Fin 3` with positive-definite covariance strictly separating
  `rqsFixedCostExact` from `rqsFixedCostFormula` in `prop:RQS`(a)).

## References

* `minor1.tex` (`arXiv:2511.11830v2`), App. C.2, lines 3216–3265
  (`prop:RQS`, `eq:optimalbasestock_RQS`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2511_11830

private lemma integrable_pow_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {R : Ω → ℕ} (hR_meas : Measurable R) :
    Integrable (fun ω ↦ γ ^ R ω) P := by
  refine Integrable.of_bound (measurable_from_top.comp hR_meas).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg hγ0 _)]
  exact pow_le_one₀ hγ0 hγ1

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

/-! ### Hybrid `(R, Q, S)` Renewal Benchmarks (`prop:RQS`, `eq:optimalbasestock_RQS`, App. C.2) -/

section HybridRQS

/-- `(R, Q, S)` stopping time `rqsAggregateStoppingTime R D Q` is at most `R`. -/
theorem rqsAggregateStoppingTime_le_left (R : ℕ) (D : ℕ → ℝ) (Q : ℝ) :
    rqsAggregateStoppingTime R D Q ≤ R := rqsAggregateStoppingTime_def R D Q ▸ min_le_left _ _

/-- `(R, Q, S)` stopping time `rqsAggregateStoppingTime R D Q` is at most `R_Q`. -/
theorem rqsAggregateStoppingTime_le_qs (R : ℕ) (D : ℕ → ℝ) (Q : ℝ) :
    rqsAggregateStoppingTime R D Q ≤ qsAggregateStoppingTime D Q :=
  rqsAggregateStoppingTime_def R D Q ▸ min_le_right _ _

/-- If `1 ≤ R` and the `(Q, S)` stopping set is nonempty, `1 ≤ rqsAggregateStoppingTime R D Q`. -/
theorem one_le_rqsAggregateStoppingTime {R : ℕ} (hR : 1 ≤ R) {D : ℕ → ℝ} {Q : ℝ}
    (hne : {r : ℕ | 1 ≤ r ∧ Q ≤ D r}.Nonempty) : 1 ≤ rqsAggregateStoppingTime R D Q :=
  rqsAggregateStoppingTime_def R D Q ▸ le_min hR (one_le_qsAggregateStoppingTime hne)

/-- Under `1 ≤ R` and `Tendsto D atTop atTop`, `1 ≤ rqsAggregateStoppingTime R D Q`. -/
theorem one_le_rqsAggregateStoppingTime_of_tendsto {R : ℕ} (hR : 1 ≤ R) {D : ℕ → ℝ} (Q : ℝ)
    (hD : Tendsto D atTop atTop) : 1 ≤ rqsAggregateStoppingTime R D Q :=
  one_le_rqsAggregateStoppingTime hR (qsAggregateStoppingTime_nonempty_of_tendsto Q hD)

/-- When `R_Q ≤ R`, `rqsAggregateStoppingTime R D Q = qsAggregateStoppingTime D Q`. -/
theorem rqsAggregateStoppingTime_eq_qs_of_le {R : ℕ} {D : ℕ → ℝ} {Q : ℝ}
    (h : qsAggregateStoppingTime D Q ≤ R) :
    rqsAggregateStoppingTime R D Q = qsAggregateStoppingTime D Q :=
  rqsAggregateStoppingTime_def R D Q ▸ min_eq_right h

/-- When `R ≤ R_Q`, `rqsAggregateStoppingTime R D Q = R`. -/
theorem rqsAggregateStoppingTime_eq_cap_of_lt {R : ℕ} {D : ℕ → ℝ} {Q : ℝ}
    (h : R ≤ qsAggregateStoppingTime D Q) : rqsAggregateStoppingTime R D Q = R :=
  rqsAggregateStoppingTime_def R D Q ▸ min_eq_left h

/-- Measurability of `rqsAggregateStoppingTime` when each `D r` is measurable. -/
theorem measurable_rqsAggregateStoppingTime {Ω : Type*} [MeasurableSpace Ω] {D : ℕ → Ω → ℝ}
    (hD : ∀ r, Measurable (D r)) (R : ℕ) (Q : ℝ) :
    Measurable (fun ω ↦ rqsAggregateStoppingTime R (fun r ↦ D r ω) Q) := by
  have hfun : (fun ω ↦ rqsAggregateStoppingTime R (fun r ↦ D r ω) Q) =
      fun ω ↦ min R (qsAggregateStoppingTime (fun r ↦ D r ω) Q) :=
    funext fun ω ↦ rqsAggregateStoppingTime_def R (fun r ↦ D r ω) Q
  rw [hfun]
  exact measurable_const.min (measurable_qsAggregateStoppingTime hD Q)

/-- Almost surely `1 ≤ rqsAggregateStoppingTime R ... ≤ R` for i.i.d. nonnegative weekly
aggregate demands not a.s. zero when `1 ≤ R`. -/
theorem ae_one_le_rqsAggregateStoppingTime_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ≥0} {R : ℕ} (hR : 1 ≤ R) (Q : ℝ) (hindep : iIndepFun ξ P)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (hzero : P {ω | ξ 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, 1 ≤ rqsAggregateStoppingTime R (fun r ↦ ∑ k ∈ Finset.range r, (ξ k ω : ℝ)) Q ∧
      rqsAggregateStoppingTime R (fun r ↦ ∑ k ∈ Finset.range r, (ξ k ω : ℝ)) Q ≤ R :=
  (ae_one_le_qsAggregateStoppingTime_of_iid Q hindep hid hzero).mono fun _ hω ↦
    ⟨rqsAggregateStoppingTime_def R _ Q ▸ le_min hR hω, rqsAggregateStoppingTime_le_left _ _ _⟩

/-- Multi-item form of `ae_one_le_rqsAggregateStoppingTime_of_iid` for `1 ≤ R`. -/
theorem ae_one_le_rqsAggregateStoppingTime_euclid {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {R : ℕ} (hR : 1 ≤ R) (Q : ℝ)
    (hξ_nn : ∀ n ω, ξ n ω ∈ nonnegOrderSet d) (hindep : iIndepFun ξ P)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    (hzero : P {ω | ∑ i : Fin d, ξ 0 ω i = 0} < 1) :
    ∀ᵐ ω ∂P, 1 ≤ rqsAggregateStoppingTime R
          (fun r ↦ ∑ i : Fin d, discreteCumulativeDemand ξ r ω i) Q ∧
        rqsAggregateStoppingTime R
          (fun r ↦ ∑ i : Fin d, discreteCumulativeDemand ξ r ω i) Q ≤ R :=
  (ae_one_le_qsAggregateStoppingTime_euclid Q hξ_nn hindep hid hzero).mono fun _ hω ↦
    ⟨rqsAggregateStoppingTime_def R _ Q ▸ le_min hR hω, rqsAggregateStoppingTime_le_left _ _ _⟩

/-- For `0 < γ < 1` and measurable `R_tilde ≥ 1` a.s., `0 ≤ E[γ^{R_tilde}] ≤ γ < 1`. -/
theorem integral_pow_rqsStopping_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {R_tilde : Ω → ℕ} (hR_meas : Measurable R_tilde) (hR_pos : ∀ᵐ ω ∂P, 1 ≤ R_tilde ω) :
    0 ≤ ∫ ω, γ ^ R_tilde ω ∂P ∧ ∫ ω, γ ^ R_tilde ω ∂P ≤ γ ∧ ∫ ω, γ ^ R_tilde ω ∂P < 1 :=
  integral_pow_qsStopping_lt_one hγ0 hγ1 hR_meas hR_pos

/-- Proposition `prop:RQS`(a) (`minor1.tex:3239`) on `Measure.infinitePi`. -/
theorem prop_RQS_fixed_cost_infinitePi {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (len : Ω₀ → ℕ)
    (hlen : Measurable len) {γ c₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlen_pos : ∀ᵐ w₀ ∂P₀, 1 ≤ len w₀) :
    ∫ w : ℕ → Ω₀, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ len (w' j)) k w * c₀)
        ∂(Measure.infinitePi fun _ : ℕ ↦ P₀) =
      rqsFixedCostFormula c₀ (∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀) := by
  rw [prop_QS_fixed_cost_infinitePi P₀ len hlen hγ0 hγ1 hlen_pos, qsFixedCostFormula_def,
    rqsFixedCostFormula_def]

/-- Positive-demand Proposition `prop:RQS`(a): under `sjrpOrderCost` with `S ≥ 0`, `∃ i, 0 < S i`,
`1 ≤ len` a.s., and `0 < D_agg` a.s., fixed cost equals `rqsFixedCostFormula`. -/
theorem prop_RQS_fixed_cost_of_pos_demand {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (C : SJRPCosts d)
    (S : EuclideanSpace ℝ (Fin d)) (hS_nn : S ∈ nonnegOrderSet d)
    (hS_pos : ∃ i : Fin d, 0 < S i) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (len : Ω₀ → ℕ) (hlen : Measurable len) (D_agg : Ω₀ → ℝ)
    (hcycle : ∀ᵐ w₀ ∂P₀, 1 ≤ len w₀ ∧ 0 < D_agg w₀) :
    let PInf : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ P₀
    let fixedAt : ℕ → (ℕ → Ω₀) → ℝ := fun k w ↦
      if 0 < (if k = 0 then ∑ i : Fin d, S i else D_agg (w (k - 1))) then C.fixedCost else 0
    ∫ w : ℕ → Ω₀, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ len (w' j)) k w * fixedAt k w) ∂PInf =
      rqsFixedCostFormula C.fixedCost (∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀) := by
  intro PInf fixedAt; obtain ⟨i₀, hi₀⟩ := hS_pos
  have hS_sum : 0 < ∑ i : Fin d, S i :=
    Finset.sum_pos' (fun i _ ↦ (mem_nonnegOrderSet.mp hS_nn) i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hD_all : ∀ᵐ w : ℕ → Ω₀ ∂PInf, ∀ k : ℕ, 0 < D_agg (w k) := ae_all_iff.mpr fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P₀) k).quasiMeasurePreserving.ae
      (hcycle.mono fun _ hw ↦ hw.2)
  have hcongr : (fun w : ℕ → Ω₀ ↦
      ∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ len (w' j)) k w * fixedAt k w) =ᵐ[PInf]
      fun w : ℕ → Ω₀ ↦ ∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ len (w' j)) k w * C.fixedCost :=
    hD_all.mono fun w hw ↦ tsum_congr fun k ↦ by
      rcases k with _ | k <;> simp [fixedAt, hS_sum, hw]
  rw [integral_congr_ae hcongr]
  exact prop_RQS_fixed_cost_infinitePi P₀ len hlen hγ0 hγ1 (hcycle.mono fun _ hw ↦ hw.1)

/-- Exact Proposition `prop:RQS`(a) under `sjrpOrderCost` (`S ≥ 0`, `∃ i, 0 < S i`): subsequent
cycles pay `C.fixedCost` iff `0 < D_agg`, yielding `rqsFixedCostExact`. -/
theorem prop_RQS_fixed_cost_exact {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (C : SJRPCosts d)
    (S : EuclideanSpace ℝ (Fin d)) (hS_nn : S ∈ nonnegOrderSet d)
    (hS_pos : ∃ i : Fin d, 0 < S i) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (len : Ω₀ → ℕ) (hlen : Measurable len) (D_agg : Ω₀ → ℝ) (hD_meas : Measurable D_agg)
    (hlen_pos : ∀ᵐ w₀ ∂P₀, 1 ≤ len w₀) :
    let PInf : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ : ℕ ↦ P₀
    let fixedAt : ℕ → (ℕ → Ω₀) → ℝ := fun k w ↦
      if 0 < (if k = 0 then ∑ i : Fin d, S i else D_agg (w (k - 1))) then C.fixedCost else 0
    ∫ w : ℕ → Ω₀, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ len (w' j)) k w * fixedAt k w) ∂PInf =
      rqsFixedCostExact C.fixedCost (∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀)
        (∫ w₀ : Ω₀, (if 0 < D_agg w₀ then γ ^ len w₀ else 0) ∂P₀) := by
  intro PInf fixedAt
  let R_seq : ℕ → (ℕ → Ω₀) → ℕ := fun j w ↦ len (w j)
  let indPow : Ω₀ → ℝ := fun w₀ ↦ if 0 < D_agg w₀ then γ ^ len w₀ else 0
  let C_seq : ℕ → (ℕ → Ω₀) → ℝ := fun k w ↦ indPow (w k) * C.fixedCost
  obtain ⟨i₀, hi₀⟩ := hS_pos
  have hS_sum : 0 < ∑ i : Fin d, S i :=
    Finset.sum_pos' (fun i _ ↦ (mem_nonnegOrderSet.mp hS_nn) i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hindPow : Measurable indPow := Measurable.ite
    (measurableSet_lt measurable_const hD_meas) (measurable_from_top.comp hlen) measurable_const
  have hC_meas : ∀ k, Measurable (C_seq k) := fun k ↦
    (hindPow.comp (measurable_pi_apply k)).mul_const C.fixedCost
  have hC0_int : Integrable (C_seq 0) PInf :=
    Integrable.of_bound (hC_meas 0).aestronglyMeasurable |C.fixedCost| <|
      Eventually.of_forall fun w ↦ by
        rw [norm_mul, Real.norm_eq_abs]; refine mul_le_of_le_one_left (abs_nonneg _) ?_
        dsimp only [indPow]; split_ifs
        · rw [abs_of_nonneg (pow_nonneg hγ0.le _)]; exact pow_le_one₀ hγ0.le hγ1.le
        · norm_num
  have hlen_all : ∀ᵐ w : ℕ → Ω₀ ∂PInf, ∀ k : ℕ, 1 ≤ len (w k) := ae_all_iff.mpr fun k ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P₀) k).quasiMeasurePreserving.ae hlen_pos
  have hsplit_ae : (fun w : ℕ → Ω₀ ↦ ∑' k : ℕ, γ ^ cycleStart R_seq k w * fixedAt k w) =ᵐ[PInf]
      fun w : ℕ → Ω₀ ↦ C.fixedCost + ∑' k : ℕ, γ ^ cycleStart R_seq k w * C_seq k w := by
    refine hlen_all.mono fun w hw ↦ ?_
    dsimp only
    have hle_T : ∀ k : ℕ, k ≤ cycleStart R_seq k w := Nat.rec (Nat.zero_le _) fun k ih ↦
      (cycleStart_succ _ k w).symm ▸ Nat.add_le_add ih (hw k)
    have hsum_w : Summable fun k : ℕ ↦ γ ^ cycleStart R_seq k w * fixedAt k w :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0.le hγ1).mul_right |C.fixedCost|)
        fun k ↦ by
          rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ0.le _)]
          refine mul_le_mul (pow_le_pow_of_le_one hγ0.le hγ1.le (hle_T k)) ?_
            (norm_nonneg _) (pow_nonneg hγ0.le _)
          dsimp only [fixedAt]
          split_ifs <;> simp [Real.norm_eq_abs]
    rw [hsum_w.tsum_eq_zero_add, cycleStart_zero, pow_zero, one_mul,
      show fixedAt 0 w = C.fixedCost by simp [fixedAt, hS_sum]]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [cycleStart_succ, pow_add]; dsimp only [fixedAt, C_seq, R_seq, indPow]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hpos : 0 < D_agg (w k)
    · simp [hpos]; ring
    · simp [hpos]
  have hR0_eq : ∫ w : ℕ → Ω₀, γ ^ len (w 0) ∂PInf = ∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀ :=
    integral_infinitePi_eval P₀ (measurable_from_top.comp hlen)
  have hlt : ∫ w : ℕ → Ω₀, γ ^ R_seq 0 w ∂PInf < 1 := by
    change ∫ w : ℕ → Ω₀, γ ^ len (w 0) ∂PInf < 1
    rw [hR0_eq]; exact (integral_pow_rqsStopping_lt_one hγ0 hγ1 hlen hlen_pos).2.2
  have hindep : iIndepFun (fun j (w : ℕ → Ω₀) ↦ (R_seq j w, C_seq j w)) PInf :=
    iIndepFun_infinitePi fun _ ↦ hlen.prodMk (hindPow.mul_const C.fixedCost)
  have hid := identDistrib_infinitePi_eval P₀ (hlen.prodMk (hindPow.mul_const C.fixedCost))
  have hrew := qs_renewal_reward_identity (R := R_seq) (C := C_seq) hγ0.le hγ1.le
    (fun j ↦ hlen.comp (measurable_pi_apply j)) hC_meas hindep hid hC0_int hlt
  have hint_sum := qs_renewal_reward_integrable (R := R_seq) (C := C_seq) hγ0.le hγ1.le
    (fun j ↦ hlen.comp (measurable_pi_apply j)) hC_meas hindep hid hC0_int hlt
  have hC0_eq : ∫ w : ℕ → Ω₀, C_seq 0 w ∂PInf = C.fixedCost * ∫ w₀ : Ω₀, indPow w₀ ∂P₀ := by
    rw [integral_infinitePi_eval P₀ (hindPow.mul_const C.fixedCost), integral_mul_const, mul_comm]
  rw [integral_congr_ae hsplit_ae, integral_add (integrable_const C.fixedCost) hint_sum,
    integral_const, probReal_univ, smul_eq_mul, one_mul, hrew, hC0_eq, hR0_eq,
    rqsFixedCostExact_def]

/-- When `0 < c₀`, `0 < γ < 1`, `1 ≤ len` a.s., and `0 < P₀ {w₀ | ¬ (0 < D_agg w₀)}`,
`rqsFixedCostExact` is strictly smaller than `rqsFixedCostFormula`. -/
theorem rqsFixedCostExact_lt_formula {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (len : Ω₀ → ℕ) (D_agg : Ω₀ → ℝ) {c₀ γ : ℝ}
    (hc₀ : 0 < c₀) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlen : Measurable len)
    (hD_meas : Measurable D_agg) (hlen_pos : ∀ᵐ w₀ ∂P₀, 1 ≤ len w₀)
    (hzero_pos : 0 < P₀ {w₀ | ¬ (0 < D_agg w₀)}) :
    rqsFixedCostExact c₀ (∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀)
        (∫ w₀ : Ω₀, (if 0 < D_agg w₀ then γ ^ len w₀ else 0) ∂P₀) <
      rqsFixedCostFormula c₀ (∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀) := by
  let a : ℝ := ∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀
  let b : ℝ := ∫ w₀ : Ω₀, (if 0 < D_agg w₀ then γ ^ len w₀ else 0) ∂P₀
  let diff : Ω₀ → ℝ := fun w₀ ↦ if 0 < D_agg w₀ then 0 else γ ^ len w₀
  have hden_pos : 0 < 1 - a :=
    sub_pos.mpr (integral_pow_rqsStopping_lt_one hγ0 hγ1 hlen hlen_pos).2.2
  have hg_int := integrable_pow_nat (P := P₀) hγ0.le hγ1.le hlen
  have hf_int : Integrable (fun w₀ ↦ if 0 < D_agg w₀ then γ ^ len w₀ else 0) P₀ :=
    Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const hD_meas)
      (measurable_from_top.comp hlen) measurable_const).aestronglyMeasurable 1 <|
      Eventually.of_forall fun w₀ ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (pow_nonneg hγ0.le _)]; exact pow_le_one₀ hγ0.le hγ1.le
        · norm_num
  have hdiff_eq : (fun w₀ ↦ γ ^ len w₀ - if 0 < D_agg w₀ then γ ^ len w₀ else 0) = diff := by
    ext w₀; dsimp only [diff]; split_ifs <;> ring
  have hdiff_nn : 0 ≤ᵐ[P₀] diff := Eventually.of_forall fun w₀ ↦ by
    dsimp only [diff]
    split_ifs
    · exact le_rfl
    · exact pow_nonneg hγ0.le _
  have hsupp : Function.support diff = {w₀ | ¬ (0 < D_agg w₀)} := by
    ext w₀; simp only [Function.mem_support, Set.mem_ofPred_eq, diff]
    split_ifs with h <;> [simp [h]; exact ⟨fun _ ↦ h, fun _ ↦ (pow_pos hγ0 _).ne'⟩]
  have hba : b < a := by
    have : 0 < a - b := by
      rw [← integral_sub hg_int hf_int, hdiff_eq,
        integral_pos_iff_support_of_nonneg_ae hdiff_nn (hdiff_eq ▸ hg_int.sub hf_int), hsupp]
      exact hzero_pos
    linarith
  rw [rqsFixedCostExact_def, rqsFixedCostFormula_def]
  have hdiv := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hba hc₀) hden_pos
  have hform : c₀ + c₀ * a / (1 - a) = c₀ / (1 - a) := by field_simp [hden_pos.ne']; ring
  linarith

/-- Proposition `prop:RQS`(b) (`minor1.tex:3241-3245`): per-item expected discounted holding,
backlogging, and variable ordering cost under `(R, Q, S)` equals `rqsItemCostFormula`. -/
theorem prop_RQS_item_cost {Ω₀ : Type*} [MeasurableSpace Ω₀]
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
      rqsItemCostFormula cᵢ Sᵢ (∫ w₀ : Ω₀, γ ^ len w₀ ∂P₀)
        (∫ w₀ : Ω₀,
          ∑ r ∈ Finset.range (len w₀), γ ^ r * sjrpItemStateCost hᵢ pᵢ (Sᵢ - Dᵢ (r + 1) w₀) ∂P₀)
        (∫ w₀ : Ω₀, γ ^ len w₀ * Dᵢ (len w₀) w₀ ∂P₀) :=
  prop_QS_item_cost P₀ len Dᵢ cᵢ Sᵢ γ hᵢ pᵢ hlen hD hγ0 hγ1 hlen_pos hInt_state hInt_dem

/-- Affine relation between `rqsItemCostFormula` and `rqsOptimalBaseStockObj`
(`eq:optimalbasestock_RQS`, `minor1.tex:3261`). -/
theorem rqsOptimalBaseStockObj_eq_affine_itemCost {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (cᵢ γ hᵢ pᵢ : ℝ) (R_tilde : Ω → ℕ)
    (Dᵢ : ℕ → Ω → ℝ) (expDiscDemand y : ℝ) (hIntG : Integrable (fun ω ↦ γ ^ R_tilde ω) P)
    (hIntS : Integrable (fun ω ↦
      ∑ r ∈ Finset.range (R_tilde ω), γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω)) P)
    (hlt : ∫ ω, γ ^ R_tilde ω ∂P < 1) :
    (1 - ∫ ω, γ ^ R_tilde ω ∂P) *
        rqsItemCostFormula cᵢ y (∫ ω, γ ^ R_tilde ω ∂P)
          (∫ ω, ∑ r ∈ Finset.range (R_tilde ω),
            γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω) ∂P)
          expDiscDemand =
      rqsOptimalBaseStockObj P cᵢ γ hᵢ pᵢ R_tilde Dᵢ y + cᵢ * expDiscDemand :=
  qsOptimalBaseStockObj_eq_affine_itemCost P cᵢ γ hᵢ pᵢ R_tilde Dᵢ expDiscDemand y
    hIntG hIntS hlt

/-- Base-stock optimization equivalence (`eq:optimalbasestock_RQS`, `minor1.tex:3261`). -/
theorem rqsOptimalBaseStockObj_isMinOn_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (cᵢ γ hᵢ pᵢ : ℝ) (R_tilde : Ω → ℕ)
    (Dᵢ : ℕ → Ω → ℝ) (expDiscDemand : ℝ) (hIntG : Integrable (fun ω ↦ γ ^ R_tilde ω) P)
    (hIntS : ∀ y : ℝ, Integrable (fun ω ↦
      ∑ r ∈ Finset.range (R_tilde ω), γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω)) P)
    (hlt : ∫ ω, γ ^ R_tilde ω ∂P < 1) (y₀ : ℝ) :
    IsMinOn (fun y ↦ rqsItemCostFormula cᵢ y (∫ ω, γ ^ R_tilde ω ∂P)
        (∫ ω, ∑ r ∈ Finset.range (R_tilde ω),
          γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω) ∂P)
        expDiscDemand) (Ici (0 : ℝ)) y₀ ↔
      IsMinOn (rqsOptimalBaseStockObj P cᵢ γ hᵢ pᵢ R_tilde Dᵢ) (Ici (0 : ℝ)) y₀ :=
  qsOptimalBaseStockObj_isMinOn_iff P cᵢ γ hᵢ pᵢ R_tilde Dᵢ expDiscDemand hIntG hIntS hlt y₀

/-- Stopping-time form of `rqsOptimalBaseStockObj_isMinOn_iff`. -/
theorem rqsOptimalBaseStockObj_isMinOn_iff_of_stopping {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (cᵢ γ hᵢ pᵢ : ℝ) (R_tilde : Ω → ℕ)
    (Dᵢ : ℕ → Ω → ℝ) (expDiscDemand : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hR_meas : Measurable R_tilde) (hR_pos : ∀ᵐ ω ∂P, 1 ≤ R_tilde ω)
    (hIntS : ∀ y : ℝ, Integrable (fun ω ↦
      ∑ r ∈ Finset.range (R_tilde ω), γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω)) P)
    (y₀ : ℝ) :
    IsMinOn (fun y ↦ rqsItemCostFormula cᵢ y (∫ ω, γ ^ R_tilde ω ∂P)
        (∫ ω, ∑ r ∈ Finset.range (R_tilde ω),
          γ ^ r * sjrpItemStateCost hᵢ pᵢ (y - Dᵢ (r + 1) ω) ∂P)
        expDiscDemand) (Ici (0 : ℝ)) y₀ ↔
      IsMinOn (rqsOptimalBaseStockObj P cᵢ γ hᵢ pᵢ R_tilde Dᵢ) (Ici (0 : ℝ)) y₀ :=
  qsOptimalBaseStockObj_isMinOn_iff_of_stopping P cᵢ γ hᵢ pᵢ R_tilde Dᵢ expDiscDemand
    hγ0 hγ1 hR_meas hR_pos hIntS y₀

private lemma integral_fin3_uniform (f : Fin 3 → ℝ) :
    ∫ u : Fin 3, f u ∂((1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 3 : ℝ≥0∞) • Measure.dirac 1 + (1 / 3 : ℝ≥0∞) • Measure.dirac 2) =
      (f 0 + f 1 + f 2) / 3 := by
  have hi : ∀ j : Fin 3, Integrable f ((1 / 3 : ℝ≥0∞) • Measure.dirac j) := fun j ↦
    Integrable.of_finite.smul_measure (by simp)
  rw [integral_add_measure ((hi 0).add_measure (hi 1)) (hi 2),
    integral_add_measure (hi 0) (hi 1), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring

private lemma atkins_rqs_stop_val {D : ℕ → ℝ} {Q : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hQ : Q ≤ D k) (hlt : ∀ j, 1 ≤ j → j < k → D j < Q) : qsAggregateStoppingTime D Q = k := by
  have hle := qsAggregateStoppingTime_le hk hQ
  have hne : {r : ℕ | 1 ≤ r ∧ Q ≤ D r}.Nonempty := ⟨k, hk, hQ⟩
  have h1 := one_le_qsAggregateStoppingTime hne; have hQk := le_eval_qsAggregateStoppingTime hne
  have hge : k ≤ qsAggregateStoppingTime D Q := by
    by_contra! hlt'; exact (hlt _ h1 hlt').not_ge hQk
  omega

/-- Concrete `(R, Q, S)` witness on `atkinsTwoDimBaseCosts` (`R = 2`, `Q = 3`) over uniform
`Fin 3`: outcome `0` hits `Q` at week `1` (`\tilde{R} = 1`, `D = 3`), `1` at week `2`
(`\tilde{R} = 2`, `D = 3`), and `2` has 0 demand in weeks 1–2 and `3` in week 3 (`R_Q = 3`,
`\tilde{R} = 2`, `D = 0`), verifying `prop_RQS_fixed_cost_exact`, `prop_RQS_item_cost`, and
`rqsFixedCostExact_lt_formula`. -/
theorem atkinsTwoDim_rqs_witness :
    let P₀ : Measure (Fin 3) := (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 3 : ℝ≥0∞) • Measure.dirac 1 + (1 / 3 : ℝ≥0∞) • Measure.dirac 2
    let PInf : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ : ℕ ↦ P₀
    let ξ₀ : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun n u ↦
      if u = 0 then WithLp.toLp 2 ![2, 1]
      else if u = 1 then WithLp.toLp 2 ![1, 0.5]
      else if n < 2 then 0 else WithLp.toLp 2 ![2, 1]
    let D_agg : ℕ → Fin 3 → ℝ := fun r u ↦ ∑ i : Fin 2, discreteCumulativeDemand ξ₀ r u i
    let R_Q : Fin 3 → ℕ := fun u ↦ qsAggregateStoppingTime (fun r ↦ D_agg r u) 3
    let rqsLen : Fin 3 → ℕ := fun u ↦ rqsAggregateStoppingTime 2 (fun r ↦ D_agg r u) 3
    let D_cycle : Fin 3 → ℝ := fun u ↦ D_agg (rqsLen u) u
    let S : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let fixedAt : ℕ → (ℕ → Fin 3) → ℝ := fun k w ↦
      if 0 < (if k = 0 then ∑ i : Fin 2, S i else D_cycle (w (k - 1)))
        then atkinsTwoDimBaseCosts.fixedCost else 0
    let γ : ℝ := atkinsTwoDimBaseCosts.discount
    let D₀ : ℕ → Fin 3 → ℝ := fun r u ↦ discreteCumulativeDemand ξ₀ r u 0
    let cycleItem₀ : Fin 3 → ℝ := fun u ↦
      (∑ r ∈ Finset.range (rqsLen u), γ ^ r *
        sjrpItemStateCost (atkinsTwoDimBaseCosts.holdCost 0)
          (atkinsTwoDimBaseCosts.penaltyCost 0) (2 - D₀ (r + 1) u)) +
      γ ^ rqsLen u * (atkinsTwoDimBaseCosts.varCost 0 * D₀ (rqsLen u) u)
    R_Q 2 = 3 ∧ rqsLen 0 = 1 ∧ rqsLen 1 = 2 ∧ rqsLen 2 = 2 ∧
      (∀ u, 1 ≤ rqsLen u ∧ rqsLen u ≤ 2) ∧
      D_cycle 0 = 3 ∧ D_cycle 1 = 3 ∧ D_cycle 2 = 0 ∧
      ∫ w, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ rqsLen (w' j)) k w * fixedAt k w) ∂PInf =
        rqsFixedCostExact 50 (11 / 600) (7 / 400) ∧
      atkinsTwoDimBaseCosts.varCost 0 * 2 +
          ∫ w, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ rqsLen (w' j)) k w *
            cycleItem₀ (w k)) ∂PInf =
        rqsItemCostFormula 0.1 2 (11 / 600) (31 / 15) (7 / 200) ∧
      rqsFixedCostExact 50 (11 / 600) (7 / 400) < rqsFixedCostFormula 50 (11 / 600) := by
  intro P₀ PInf ξ₀ D_agg R_Q rqsLen D_cycle S fixedAt γ D₀ cycleItem₀
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by
    simp only [P₀, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.add_div, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hDagg : ∀ r u, D_agg r u = ∑ k ∈ Finset.range r, (ξ₀ k u 0 + ξ₀ k u 1) := fun r u ↦ by
    simp only [D_agg, discreteCumulativeDemand_def, WithLp.ofLp_sum, Finset.sum_apply,
      Fin.sum_univ_two, Finset.sum_add_distrib]
  have hDv : D_agg 1 0 = 3 ∧ D_agg 1 1 = 1.5 ∧ D_agg 2 1 = 3 ∧
      D_agg 1 2 = 0 ∧ D_agg 2 2 = 0 ∧ D_agg 3 2 = 3 := by
    simp only [hDagg, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, ξ₀]
    norm_num
  have hRQ0 : R_Q 0 = 1 := atkins_rqs_stop_val le_rfl hDv.1.ge fun _ _ _ ↦ by omega
  have hRQ1 : R_Q 1 = 2 := atkins_rqs_stop_val (by omega) hDv.2.2.1.ge fun j _ _ ↦ by
    have hj1 : j = 1 := by omega
    rw [hj1, hDv.2.1]
    norm_num
  have hRQ2 : R_Q 2 = 3 := atkins_rqs_stop_val (by omega) hDv.2.2.2.2.2.ge fun j _ _ ↦ by
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;>
      [rw [hDv.2.2.2.1]; rw [hDv.2.2.2.2.1]] <;> norm_num
  have hL0 : rqsLen 0 = 1 := by
    dsimp only [rqsLen]; rw [rqsAggregateStoppingTime_def]
    change min 2 (R_Q 0) = 1; rw [hRQ0]; norm_num
  have hL1 : rqsLen 1 = 2 := by
    dsimp only [rqsLen]; rw [rqsAggregateStoppingTime_def]
    change min 2 (R_Q 1) = 2; rw [hRQ1]; norm_num
  have hL2 : rqsLen 2 = 2 := by
    dsimp only [rqsLen]; rw [rqsAggregateStoppingTime_def]
    change min 2 (R_Q 2) = 2; rw [hRQ2]; norm_num
  have hLb : ∀ u, 1 ≤ rqsLen u ∧ rqsLen u ≤ 2 := fun u ↦ by fin_cases u <;> simp [hL0, hL1, hL2]
  have hDc0 : D_cycle 0 = 3 := by simp [D_cycle, hL0, hDv.1]
  have hDc1 : D_cycle 1 = 3 := by simp [D_cycle, hL1, hDv.2.2.1]
  have hDc2 : D_cycle 2 = 0 := by simp [D_cycle, hL2, hDv.2.2.2.2.1]
  have hγ : γ = 0.05 := atkinsTwoDimBaseCosts_discount
  have hγ0 : 0 < γ := by rw [hγ]; norm_num
  have hγ1 : γ < 1 := by rw [hγ]; norm_num
  have hexp_len : ∫ u, γ ^ rqsLen u ∂P₀ = 11 / 600 := by
    rw [integral_fin3_uniform, hL0, hL1, hL2, hγ]; norm_num
  have hexp_pos : ∫ u, (if 0 < D_cycle u then γ ^ rqsLen u else 0) ∂P₀ = 7 / 400 := by
    rw [integral_fin3_uniform, hDc0, hDc1, hDc2, hL0, hL1, hγ]; norm_num
  have hS_nn : S ∈ nonnegOrderSet 2 := by
    rw [mem_nonnegOrderSet]; intro i; dsimp only [S]
    fin_cases i <;> norm_num
  have hlen_pos : ∀ᵐ u ∂P₀, 1 ≤ rqsLen u := Eventually.of_forall fun u ↦ (hLb u).1
  have hfixed := prop_RQS_fixed_cost_exact P₀ atkinsTwoDimBaseCosts S hS_nn ⟨0, by simp [S]⟩
    hγ0 hγ1 rqsLen measurable_from_top D_cycle measurable_from_top hlen_pos
  rw [hexp_len, hexp_pos] at hfixed
  have hD₀v : D₀ 1 0 = 2 ∧ D₀ 1 1 = 1 ∧ D₀ 2 1 = 2 ∧ D₀ 1 2 = 0 ∧ D₀ 2 2 = 0 := by
    simp only [D₀, discreteCumulativeDemand_def, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, ξ₀]; norm_num
  have hstate : (∫ u, ∑ r ∈ Finset.range (rqsLen u), γ ^ r *
      sjrpItemStateCost (atkinsTwoDimBaseCosts.holdCost 0)
        (atkinsTwoDimBaseCosts.penaltyCost 0) (2 - D₀ (r + 1) u) ∂P₀) = 31 / 15 := by
    rw [integral_fin3_uniform, hL0, hL1, hL2]
    simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [atkinsTwoDimBaseCosts_def, hD₀v.1, hD₀v.2.1, hD₀v.2.2.1, hD₀v.2.2.2.1, hD₀v.2.2.2.2, hγ]
    simp only [Fin.isValue, Matrix.cons_val_zero]
    rw [sjrpItemStateCost_of_nonneg (by norm_num), sjrpItemStateCost_of_nonneg (by norm_num),
      sjrpItemStateCost_of_nonneg (by norm_num)]; norm_num
  have hdem : (∫ u, γ ^ rqsLen u * D₀ (rqsLen u) u ∂P₀) = 7 / 200 := by
    rw [integral_fin3_uniform, hL0, hL1, hL2, hD₀v.1, hD₀v.2.2.1, hD₀v.2.2.2.2, hγ]; norm_num
  have hitem := prop_RQS_item_cost P₀ rqsLen D₀ (atkinsTwoDimBaseCosts.varCost 0) 2 γ
    (atkinsTwoDimBaseCosts.holdCost 0) (atkinsTwoDimBaseCosts.penaltyCost 0)
    measurable_from_top (fun _ ↦ measurable_from_top) hγ0 hγ1 hlen_pos
    Integrable.of_finite Integrable.of_finite
  rw [hexp_len, hstate, hdem] at hitem
  have hvar0 : atkinsTwoDimBaseCosts.varCost 0 = 0.1 := by rw [atkinsTwoDimBaseCosts_def]; simp
  have hzero_pos : 0 < P₀ {u | ¬ (0 < D_cycle u)} :=
    calc (0 : ℝ≥0∞) < 1 / 3 := by norm_num
      _ ≤ P₀ {2} := by simp [P₀]
      _ ≤ P₀ {u | ¬ (0 < D_cycle u)} :=
        measure_mono (Set.singleton_subset_iff.mpr (by simp [hDc2]))
  have hlt := rqsFixedCostExact_lt_formula P₀ rqsLen D_cycle (c₀ := 50) (by norm_num) hγ0 hγ1
    measurable_from_top measurable_from_top hlen_pos hzero_pos
  rw [hexp_len, hexp_pos] at hlt
  refine ⟨hRQ2, hL0, hL1, hL2, hLb, hDc0, hDc1, hDc2, ?_, ?_, hlt⟩
  · dsimp only [fixedAt, PInf]; simpa only [atkinsTwoDimBaseCosts_fixedCost] using hfixed
  · dsimp only [cycleItem₀, PInf]; simpa only [hvar0] using hitem

/-- Concrete positive-demand `(R, Q, S)` witness on `atkinsTwoDimBaseCosts` (`R = 2`, `Q = 2`)
over fair coin `Bool` (`R_Q true = 1`, `R_Q false = 3`), verifying
`prop_RQS_fixed_cost_of_pos_demand`. -/
theorem atkinsTwoDim_rqs_posDemand_witness :
    let P₀ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let PInf : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ P₀
    let ξ₀ : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun _ b ↦
      if b then WithLp.toLp 2 ![1, 1] else WithLp.toLp 2 ![0.5, 0.25]
    let D_agg : ℕ → Bool → ℝ := fun r b ↦ ∑ i : Fin 2, discreteCumulativeDemand ξ₀ r b i
    let R_Q : Bool → ℕ := fun b ↦ qsAggregateStoppingTime (fun r ↦ D_agg r b) 2
    let rqsLen : Bool → ℕ := fun b ↦ rqsAggregateStoppingTime 2 (fun r ↦ D_agg r b) 2
    let D_cycle : Bool → ℝ := fun b ↦ D_agg (rqsLen b) b
    let S : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let fixedAt : ℕ → (ℕ → Bool) → ℝ := fun k w ↦
      if 0 < (if k = 0 then ∑ i : Fin 2, S i else D_cycle (w (k - 1)))
        then atkinsTwoDimBaseCosts.fixedCost else 0
    let γ : ℝ := atkinsTwoDimBaseCosts.discount
    R_Q true = 1 ∧ R_Q false = 3 ∧ rqsLen true = 1 ∧ rqsLen false = 2 ∧
      (∀ b, 1 ≤ rqsLen b ∧ rqsLen b ≤ 2 ∧ 0 < D_cycle b) ∧
      ∫ w, (∑' k : ℕ, γ ^ cycleStart (fun j w' ↦ rqsLen (w' j)) k w * fixedAt k w) ∂PInf =
        rqsFixedCostFormula 50 ((0.05 + 0.05 ^ 2) / 2) := by
  intro P₀ PInf ξ₀ D_agg R_Q rqsLen D_cycle S fixedAt γ
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by
    simp only [P₀, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1⟩
  have hDt : ∀ r : ℕ, D_agg r true = 2 * (r : ℝ) := fun r ↦ by
    simp only [D_agg, discreteCumulativeDemand_def, WithLp.ofLp_sum, Finset.sum_apply, ξ₀,
      ↓reduceIte, Fin.sum_univ_two]; norm_num; ring
  have hDf : ∀ r : ℕ, D_agg r false = 0.75 * (r : ℝ) := fun r ↦ by
    simp only [D_agg, discreteCumulativeDemand_def, WithLp.ofLp_sum, Finset.sum_apply, ξ₀,
      Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_two]; norm_num; ring
  have hRt : R_Q true = 1 :=
    atkins_rqs_stop_val le_rfl (by rw [hDt]; norm_num) fun _ _ _ ↦ by omega
  have hRf : R_Q false = 3 := atkins_rqs_stop_val (by omega) (by rw [hDf]; norm_num) fun j _ _ ↦ by
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> rw [hDf] <;> norm_num
  have hLt : rqsLen true = 1 := by
    dsimp only [rqsLen]; rw [rqsAggregateStoppingTime_def]
    change min 2 (R_Q true) = 1; rw [hRt]; norm_num
  have hLf : rqsLen false = 2 := by
    dsimp only [rqsLen]; rw [rqsAggregateStoppingTime_def]
    change min 2 (R_Q false) = 2; rw [hRf]; norm_num
  have hbounds : ∀ b, 1 ≤ rqsLen b ∧ rqsLen b ≤ 2 ∧ 0 < D_cycle b := fun b ↦ by
    cases b <;> simp only [D_cycle, hLt, hLf, hDt, hDf] <;> norm_num
  have hγ : γ = 0.05 := atkinsTwoDimBaseCosts_discount
  have hγ0 : 0 < γ := by rw [hγ]; norm_num
  have hγ1 : γ < 1 := by rw [hγ]; norm_num
  have hint_eval : ∫ b, γ ^ rqsLen b ∂P₀ = (0.05 + 0.05 ^ 2) / 2 := by
    have ht : Integrable (fun b ↦ γ ^ rqsLen b) ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      Integrable.of_finite.smul_measure (by simp)
    have hf : Integrable (fun b ↦ γ ^ rqsLen b) ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      Integrable.of_finite.smul_measure (by simp)
    rw [integral_add_measure ht hf, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, hLt, hLf, hγ]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul, pow_one]
    ring
  have hS_nn : S ∈ nonnegOrderSet 2 := by
    rw [mem_nonnegOrderSet]; intro i; dsimp only [S]
    fin_cases i <;> norm_num
  have hfixed := prop_RQS_fixed_cost_of_pos_demand P₀ atkinsTwoDimBaseCosts S hS_nn
    ⟨0, by simp [S]⟩ hγ0 hγ1 rqsLen measurable_from_top
    D_cycle (Eventually.of_forall fun b ↦ ⟨(hbounds b).1, (hbounds b).2.2⟩)
  rw [hint_eval] at hfixed
  refine ⟨hRt, hRf, hLt, hLf, hbounds, ?_⟩
  dsimp only [fixedAt, PInf]; simpa only [atkinsTwoDimBaseCosts_fixedCost] using hfixed

/-- Standing-hypothesis i.i.d. counterexample to `prop:RQS`(a) on `atkinsTwoDimBaseCosts`
(`R = 2`, `Q = 3`, `S = ![2, 2]`): weekly demands on `Ω₀ := ℕ → Fin 3` are i.i.d., nonnegative,
and have positive-definite covariance (`Var[⟪v, ξ₀⟫] = (v 0 - v 1)^2 + v 0^2 + v 1^2 > 0`),
while two consecutive zero-demand weeks occur with probability `1 / 9`, producing a zero-demand
capped cycle (`D_cycle = 0`, `\tilde{R} = 2`) with positive probability and making the exact
discounted fixed cost `rqsFixedCostExact` strictly smaller than `rqsFixedCostFormula`. -/
theorem prop_RQS_fixed_cost_iid_counterexample :
    let P_w : Measure (Fin 3) := (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 3 : ℝ≥0∞) • Measure.dirac 1 + (1 / 3 : ℝ≥0∞) • Measure.dirac 2
    let P₀ : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ : ℕ ↦ P_w
    let PInf : Measure (ℕ → (ℕ → Fin 3)) := Measure.infinitePi fun _ : ℕ ↦ P₀
    let ξ_week : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun u ↦
      if u = 0 then WithLp.toLp 2 ![3, 0]
      else if u = 1 then WithLp.toLp 2 ![0, 3]
      else WithLp.toLp 2 ![0, 0]
    let ξ : ℕ → (ℕ → Fin 3) → EuclideanSpace ℝ (Fin 2) := fun n w₀ ↦ ξ_week (w₀ n)
    let D_agg : ℕ → (ℕ → Fin 3) → ℝ := fun r w₀ ↦
      ∑ i : Fin 2, discreteCumulativeDemand ξ r w₀ i
    let rqsLen : (ℕ → Fin 3) → ℕ := fun w₀ ↦
      rqsAggregateStoppingTime 2 (fun r ↦ D_agg r w₀) 3
    let D_cycle : (ℕ → Fin 3) → ℝ := fun w₀ ↦ D_agg (rqsLen w₀) w₀
    let S : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let fixedAt : ℕ → (ℕ → (ℕ → Fin 3)) → ℝ := fun k w ↦
      if 0 < (if k = 0 then ∑ i : Fin 2, S i else D_cycle (w (k - 1)))
        then atkinsTwoDimBaseCosts.fixedCost else 0
    iIndepFun ξ P₀ ∧
      (∀ n : ℕ, IdentDistrib (ξ n) (ξ 0) P₀ P₀) ∧
      (∀ n w₀, ξ n w₀ ∈ nonnegOrderSet 2) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < Var[fun w₀ ↦ inner ℝ v (ξ 0 w₀); P₀]) ∧
      (∀ᵐ w₀ ∂P₀, 1 ≤ rqsLen w₀ ∧ rqsLen w₀ ≤ 2) ∧
      (1 / 9 : ℝ≥0∞) ≤ P₀ {w₀ | ¬ (0 < D_cycle w₀)} ∧
      0 < P₀ {w₀ | ¬ (0 < D_cycle w₀)} ∧
      ∫ w, (∑' k : ℕ, atkinsTwoDimBaseCosts.discount ^
          cycleStart (fun j w' ↦ rqsLen (w' j)) k w * fixedAt k w) ∂PInf =
        rqsFixedCostExact 50 (∫ w₀, atkinsTwoDimBaseCosts.discount ^ rqsLen w₀ ∂P₀)
          (∫ w₀, (if 0 < D_cycle w₀ then atkinsTwoDimBaseCosts.discount ^ rqsLen w₀ else 0)
            ∂P₀) ∧
      rqsFixedCostExact 50 (∫ w₀, atkinsTwoDimBaseCosts.discount ^ rqsLen w₀ ∂P₀)
          (∫ w₀, (if 0 < D_cycle w₀ then atkinsTwoDimBaseCosts.discount ^ rqsLen w₀ else 0)
            ∂P₀) <
        rqsFixedCostFormula 50 (∫ w₀, atkinsTwoDimBaseCosts.discount ^ rqsLen w₀ ∂P₀) := by
  intro P_w P₀ PInf ξ_week ξ D_agg rqsLen D_cycle S fixedAt
  have hP_w : IsProbabilityMeasure P_w := ⟨by
    simp only [P_w, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.add_div, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hP₀ : IsProbabilityMeasure P₀ := inferInstance
  have hindep : iIndepFun ξ P₀ :=
    iIndepFun_infinitePi (X := fun _ ↦ ξ_week) fun _ ↦ measurable_from_top
  have hid : ∀ n : ℕ, IdentDistrib (ξ n) (ξ 0) P₀ P₀ :=
    identDistrib_infinitePi_eval P_w measurable_from_top
  have hξ_nn : ∀ n w₀, ξ n w₀ ∈ nonnegOrderSet 2 := by
    intro n w₀
    rw [mem_nonnegOrderSet]
    intro i
    dsimp only [ξ, ξ_week]
    split_ifs <;> fin_cases i <;> norm_num
  have hξ0 : ξ_week 0 = WithLp.toLp 2 ![3, 0] := by simp [ξ_week]
  have hξ1 : ξ_week 1 = WithLp.toLp 2 ![0, 3] := by simp [ξ_week]
  have hξ2 : ξ_week 2 = WithLp.toLp 2 ![0, 0] := by simp [ξ_week]
  have hvar : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      0 < Var[fun w₀ ↦ inner ℝ v (ξ 0 w₀); P₀] := by
    intro v hv
    let g : Fin 3 → ℝ := fun u ↦ inner ℝ v (ξ_week u)
    have hcomp : Var[fun w₀ ↦ inner ℝ v (ξ 0 w₀); P₀] = Var[g; P_w] := by
      change Var[fun w₀ ↦ g (Function.eval 0 w₀); P₀] = Var[g; P_w]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P_w) 0).variance_fun_comp
        (measurable_from_top (α := Fin 3)).aemeasurable
    have hg0 : g 0 = 3 * v 0 := by
      dsimp only [g]
      rw [hξ0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, star_trivial]
      change 3 * v 0 + 0 * v 1 = 3 * v 0
      ring
    have hg1 : g 1 = 3 * v 1 := by
      dsimp only [g]
      rw [hξ1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, star_trivial]
      change 0 * v 0 + 3 * v 1 = 3 * v 1
      ring
    have hg2 : g 2 = 0 := by
      dsimp only [g]
      rw [hξ2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, star_trivial]
      change 0 * v 0 + 0 * v 1 = 0
      ring
    have hg_mean : ∫ u, g u ∂P_w = v 0 + v 1 := by
      rw [integral_fin3_uniform, hg0, hg1, hg2]
      ring
    have hg_var : Var[g; P_w] = (v 0 - v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      rw [variance_eq_integral (measurable_from_top (α := Fin 3)).aemeasurable]
      change ∫ u, (g u - ∫ u', g u' ∂P_w) ^ 2 ∂P_w = _
      rw [hg_mean, integral_fin3_uniform, hg0, hg1, hg2]
      ring
    rw [hcomp, hg_var]
    have hsq0 : 0 ≤ (v 0 - v 1) ^ 2 := sq_nonneg _
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! hzero
      exact hv (by ext i; fin_cases i <;> [exact hzero.1; exact hzero.2])
    rcases hv01 with h0 | h1
    · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
      have : 0 ≤ v 1 ^ 2 := sq_nonneg _
      linarith
    · have : 0 ≤ v 0 ^ 2 := sq_nonneg _
      have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
      linarith
  have hPw2 : P_w {2} = 1 / 3 := by
    simp [P_w]
  have hξ_meas : ∀ n, Measurable (ξ n) := fun n ↦
    (measurable_from_top : Measurable ξ_week).comp (measurable_pi_apply n)
  have hD_agg_meas : ∀ r, Measurable (D_agg r) := fun r ↦ by
    have hfun : D_agg r = fun w₀ ↦ ∑ i : Fin 2, ∑ k ∈ Finset.range r, ξ k w₀ i := by
      ext w₀
      simp only [D_agg, discreteCumulativeDemand_def, WithLp.ofLp_sum, Finset.sum_apply]
    rw [hfun]
    refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun k _ ↦ ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.comp (hξ_meas k)
  have hrqsLen_meas : Measurable rqsLen :=
    measurable_rqsAggregateStoppingTime hD_agg_meas 2 3
  have hD_cycle_meas : Measurable D_cycle := by
    have hfun : D_cycle = fun w₀ ↦
        ∑ r ∈ Finset.range 3, if rqsLen w₀ = r then D_agg r w₀ else 0 := by
      ext w₀
      have hle : rqsLen w₀ ≤ 2 := rqsAggregateStoppingTime_le_left _ _ _
      symm
      calc ∑ r ∈ Finset.range 3, (if rqsLen w₀ = r then D_agg r w₀ else 0)
          = if rqsLen w₀ = rqsLen w₀ then D_agg (rqsLen w₀) w₀ else 0 :=
            Finset.sum_eq_single (rqsLen w₀)
              (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr)
              (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)
        _ = D_cycle w₀ := ite_eq_left rfl
    rw [hfun]
    exact Finset.measurable_fun_sum _ fun r _ ↦
      Measurable.ite (hrqsLen_meas (MeasurableSet.singleton r)) (hD_agg_meas r) measurable_const
  have hzero_lt : P₀ {w₀ | ∑ i : Fin 2, ξ 0 w₀ i = 0} < 1 := by
    have hsub : {w₀ : ℕ → Fin 3 | ∑ i : Fin 2, ξ 0 w₀ i = 0} ⊆
        Set.pi ({0} : Finset ℕ) (fun _ ↦ ({2} : Set (Fin 3))) := by
      intro w₀ hw₀
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, ξ] at hw₀
      have h0 : w₀ 0 ≠ 0 := by
        intro h
        rw [h, hξ0] at hw₀
        simp at hw₀
      have h1 : w₀ 0 ≠ 1 := by
        intro h
        rw [h, hξ1] at hw₀
        simp at hw₀
      have hw0_2 : w₀ 0 = 2 := by
        apply Fin.ext
        have hlt : (w₀ 0).val < 3 := (w₀ 0).isLt
        have hn0 : (w₀ 0).val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
        have hn1 : (w₀ 0).val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
        omega
      intro i hi
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hi
      subst hi
      simpa using hw0_2
    calc P₀ {w₀ | ∑ i : Fin 2, ξ 0 w₀ i = 0}
        ≤ P₀ (Set.pi ({0} : Finset ℕ) (fun _ ↦ ({2} : Set (Fin 3)))) := measure_mono hsub
      _ = P_w {2} := by
        rw [Measure.infinitePi_pi (fun _ : ℕ ↦ P_w) fun _ _ ↦ MeasurableSet.singleton 2,
          Finset.prod_singleton]
      _ = 1 / 3 := hPw2
      _ < 1 := by norm_num
  have h_ae_bounds : ∀ᵐ w₀ ∂P₀, 1 ≤ rqsLen w₀ ∧ rqsLen w₀ ≤ 2 :=
    ae_one_le_rqsAggregateStoppingTime_euclid (R := 2) (by omega) 3 hξ_nn hindep hid hzero_lt
  have hzero_ge : (1 / 9 : ℝ≥0∞) ≤ P₀ {w₀ | ¬ (0 < D_cycle w₀)} := by
    let S₂ : Set (ℕ → Fin 3) := Set.pi ({0, 1} : Finset ℕ) (fun _ ↦ ({2} : Set (Fin 3)))
    have hDagg : ∀ r w₀, D_agg r w₀ = ∑ k ∈ Finset.range r, (ξ k w₀ 0 + ξ k w₀ 1) :=
      fun r w₀ ↦ by
        simp only [D_agg, discreteCumulativeDemand_def, WithLp.ofLp_sum, Finset.sum_apply,
          Fin.sum_univ_two, Finset.sum_add_distrib]
    have hsub : S₂ ⊆ {w₀ | ¬ (0 < D_cycle w₀)} := by
      intro w₀ hw₀
      have hw0 : w₀ 0 = 2 := hw₀ 0 (by simp)
      have hw1 : w₀ 1 = 2 := hw₀ 1 (by simp)
      have h0 : D_agg 0 w₀ = 0 := by simp [hDagg]
      have h1 : D_agg 1 w₀ = 0 := by
        simp only [hDagg, Finset.range_one, Finset.sum_singleton, ξ, hw0, hξ2]
        norm_num
      have h2 : D_agg 2 w₀ = 0 := by
        simp only [hDagg, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          ξ, hw0, hw1, hξ2]
        norm_num
      have hle : rqsLen w₀ ≤ 2 := rqsAggregateStoppingTime_le_left _ _ _
      have hDc0 : D_cycle w₀ = 0 := by
        dsimp only [D_cycle]
        rcases (by omega : rqsLen w₀ = 0 ∨ rqsLen w₀ = 1 ∨ rqsLen w₀ = 2) with h | h | h <;>
          rw [h] <;> [exact h0; exact h1; exact h2]
      simp [hDc0]
    have hmeas : P₀ S₂ = 1 / 9 := by
      rw [Measure.infinitePi_pi (fun _ : ℕ ↦ P_w) fun _ _ ↦ MeasurableSet.singleton 2,
        Finset.prod_pair (by decide : (0 : ℕ) ≠ 1), hPw2, one_div, ← sq, ← ENNReal.inv_pow]
      norm_num
    exact hmeas ▸ measure_mono hsub
  have hzero_pos : 0 < P₀ {w₀ | ¬ (0 < D_cycle w₀)} :=
    lt_of_lt_of_le (by norm_num) hzero_ge
  have hS_nn : S ∈ nonnegOrderSet 2 := by
    rw [mem_nonnegOrderSet]
    intro i
    dsimp only [S]
    fin_cases i <;> norm_num
  have hγ0 : 0 < atkinsTwoDimBaseCosts.discount := by
    rw [atkinsTwoDimBaseCosts_discount]; norm_num
  have hγ1 : atkinsTwoDimBaseCosts.discount < 1 := by
    rw [atkinsTwoDimBaseCosts_discount]; norm_num
  have hlen_pos : ∀ᵐ w₀ ∂P₀, 1 ≤ rqsLen w₀ := h_ae_bounds.mono fun _ h ↦ h.1
  have hfixed := prop_RQS_fixed_cost_exact P₀ atkinsTwoDimBaseCosts S hS_nn
    ⟨0, by simp [S]⟩ hγ0 hγ1 rqsLen hrqsLen_meas D_cycle hD_cycle_meas hlen_pos
  have hlt := rqsFixedCostExact_lt_formula P₀ rqsLen D_cycle (c₀ := 50) (by norm_num) hγ0 hγ1
    hrqsLen_meas hD_cycle_meas hlen_pos hzero_pos
  refine ⟨hindep, hid, hξ_nn, hvar, h_ae_bounds, hzero_ge, hzero_pos, ?_, hlt⟩
  dsimp only [fixedAt, PInf]
  simpa only [atkinsTwoDimBaseCosts_fixedCost] using hfixed

end HybridRQS

end Papers.arxiv_2511_11830

end
