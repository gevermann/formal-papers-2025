module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songita Das and Gourab Ghatak, "Analysis of Age-Energy Trade-off in IoT Networks Using Stochastic
Geometry", arXiv:2501.10743 (v1), https://arxiv.org/abs/2501.10743. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_10743.DiskFadingBridge
public import Papers.arxiv_2501_10743.PeakAoI
public import Papers.arxiv_2501_10743.PreemptiveQueueProcess

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ExtendFrom

/-!
# Analytical Existence of Optimal Slot-Partitioning Factor (`arXiv:2501.10743v1`)

This module formalizes the Section V analytical existence of an optimal slot-partitioning factor
$\xi^* \in (0, 1)$ that maximizes the Joint Success Probability (JSP) bounds and simultaneously
minimizes both the non-preemptive and preemptive Peak Age of Information (PAoI) upper bounds:

1. **Boundary Behavior and Continuity of Conditional Fading Success Probabilities**:
   - `continuousOn_condFadingProbLower_slotFraction`,
     `tendsto_condFadingProbLower_slotFraction_zero`,
     `tendsto_condFadingProbLower_slotFraction_one` (and similarly for `Upper` and `CaseC`):
     as $\xi \to 0^+$, the harvested-energy threshold diverges to $+\infty$, whereas as
     $\xi \to 1^-$, the Shannon SIR threshold $\beta(\xi) = 2^{\sigma/((1-\xi)\tau B)} - 1 \to
     +\infty$; on $(0, 1)$, null-boundary dominated convergence yields continuity in $\xi$.
2. **Boundary Behavior and Continuity of Planar-Network JSP Series**:
   - `continuousOn_repairedJspLowerCaseB_slotFraction`,
     `tendsto_repairedJspLowerCaseB_slotFraction_zero`,
     `tendsto_repairedJspLowerCaseB_slotFraction_one` (and similarly for `Upper` and `CaseC`),
     plus `continuousOn_jointSuccessProb_planarNetwork_slotFraction` and the squeeze boundary
     limits `tendsto_jointSuccessProb_planarNetwork_slotFraction_zero`,
     `tendsto_jointSuccessProb_planarNetwork_slotFraction_one` for the actual planar JSP
     $\mu_\phi(\xi)$.
3. **Existence of Optimal Slot-Partitioning Factor $\xi^* \in (0, 1)$**:
   - `exists_isMaxOn_repairedJspLowerCaseB_Ioo`, `exists_isMaxOn_repairedJspUpper_Ioo`,
     `exists_isMaxOn_repairedJspLowerCaseC_Ioo`,
     `exists_isMaxOn_jointSuccessProb_planarNetwork_Ioo`:
     compact extension by $0$ to $[0, 1]$ attains a strictly positive maximum on $[0, 1]$, which
     necessarily lies in $(0, 1)$.
   - `exists_optimal_slotFraction_planarNetwork`,
     `exists_optimal_slotFraction_defaultNetworkParams`,
     `exists_optimal_actual_slotFraction_planarNetwork`, and
     `exists_optimal_actual_slotFraction_defaultNetworkParams`: simultaneous existence of
     $\xi^* \in (0, 1)$ maximizing `jointSuccessProbLower` (resp. `jointSuccessProb`) and
     minimizing both non-preemptive and preemptive PAoI for every $p_a \in [0, 1]$, together with
     non-vacuity witnesses on `defaultNetworkParams`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_10743

open Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### Continuous Dependence and Boundary Limits of Threshold Functions in $\xi$ -/

private lemma continuousOn_sirThreshold_slotFraction {p : NetworkParams} (hp : p.IsPositive) :
    ContinuousOn (fun ξ : ℝ ↦ sirThreshold (p.withSlotFraction ξ)) (Set.Ioo (0 : ℝ) 1) := by
  have hτ : p.slotDuration ≠ 0 := hp.2.2.2.2.2.2.1.ne'
  have hB : p.bandwidth ≠ 0 := hp.2.2.2.2.2.2.2.2.2.1.ne'
  have heq : (fun ξ : ℝ ↦ sirThreshold (p.withSlotFraction ξ)) =
      fun ξ : ℝ ↦ (2 : ℝ) ^ (p.packetBits / ((1 - ξ) * p.slotDuration) / p.bandwidth) - 1 := by
    ext ξ
    rw [sirThreshold_def, requiredRate_def]
    simp
  rw [heq]
  refine ContinuousOn.sub ?_ continuousOn_const
  refine ContinuousOn.rpow continuousOn_const ?_ (fun _ _ ↦ Or.inl (by norm_num))
  refine ContinuousOn.div ?_ continuousOn_const (fun _ _ ↦ hB)
  refine ContinuousOn.div continuousOn_const
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const) ?_
  intro ξ hξ
  exact mul_ne_zero (sub_ne_zero.mpr hξ.2.ne') hτ

private lemma continuousAt_sirThreshold_slotFraction {p : NetworkParams} (hp : p.IsPositive)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (fun ξ : ℝ ↦ sirThreshold (p.withSlotFraction ξ)) ξ₀ :=
  (continuousOn_sirThreshold_slotFraction hp ξ₀ hξ₀).continuousAt
    (Ioo_mem_nhds hξ₀.1 hξ₀.2)

private lemma continuousOn_theta1_slotFraction {p : NetworkParams} (hp : p.IsPositive)
    (d₁ dK z : ℝ) :
    ContinuousOn (fun ξ : ℝ ↦ theta1 (p.withSlotFraction ξ) d₁ dK z) (Set.Ioo (0 : ℝ) 1) := by
  have hPt : p.txPower ≠ 0 := hp.2.2.2.1.ne'
  have hη : p.efficiency ≠ 0 := hp.2.2.2.2.1.ne'
  have hτ : p.slotDuration ≠ 0 := hp.2.2.2.2.2.2.1.ne'
  have heq : (fun ξ : ℝ ↦ theta1 (p.withSlotFraction ξ) d₁ dK z) =
      fun ξ : ℝ ↦ d₁ ^ p.pathLoss *
        (p.energyThreshold / (p.efficiency * ξ * p.slotDuration * p.txPower) -
          dK ^ (-p.pathLoss) * z) := by
    ext ξ
    rw [theta1_def]
    simp
  rw [heq]
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ continuousOn_const)
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).mul
      continuousOn_const)
  · intro ξ hξ
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hη hξ.1.ne') hτ) hPt

private lemma continuousAt_theta1_slotFraction {p : NetworkParams} (hp : p.IsPositive)
    (d₁ dK z : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (fun ξ : ℝ ↦ theta1 (p.withSlotFraction ξ) d₁ dK z) ξ₀ :=
  (continuousOn_theta1_slotFraction hp d₁ dK z ξ₀ hξ₀).continuousAt
    (Ioo_mem_nhds hξ₀.1 hξ₀.2)

private lemma continuousAt_theta3_slotFraction {p : NetworkParams} (hp : p.IsPositive)
    (d₁ z : ℝ) {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (fun ξ : ℝ ↦ theta3 (p.withSlotFraction ξ) d₁ z) ξ₀ := by
  have heq : (fun ξ : ℝ ↦ theta3 (p.withSlotFraction ξ) d₁ z) =
      fun ξ : ℝ ↦ theta1 (p.withSlotFraction ξ) d₁ d₁ z := by
    ext ξ
    rw [theta3_def, theta1_def]
  rw [heq]
  exact continuousAt_theta1_slotFraction hp d₁ d₁ z hξ₀

private lemma tendsto_sirThreshold_slotFraction_one {p : NetworkParams} (hp : p.IsPositive) :
    Tendsto (fun ξ : ℝ ↦ sirThreshold (p.withSlotFraction ξ)) (𝓝[<] (1 : ℝ)) atTop := by
  have hτ : 0 < p.slotDuration := hp.2.2.2.2.2.2.1
  have hB : 0 < p.bandwidth := hp.2.2.2.2.2.2.2.2.2.1
  have hσ : 0 < p.packetBits := hp.2.2.2.2.2.2.2.2.2.2.1
  have hsub : Tendsto (fun ξ : ℝ ↦ 1 - ξ) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun ξ : ℝ ↦ (1 : ℝ) - ξ) := continuous_const.sub continuous_id
      have h1 : Tendsto (fun ξ : ℝ ↦ (1 : ℝ) - ξ) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
        hcont.continuousAt.tendsto
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact sub_pos.mpr hξ
  have hinv : Tendsto (fun ξ : ℝ ↦ (1 - ξ)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hc : 0 < p.packetBits / (p.slotDuration * p.bandwidth) := by positivity
  have hexp : Tendsto (fun ξ : ℝ ↦ requiredRate (p.withSlotFraction ξ) / p.bandwidth)
      (𝓝[<] (1 : ℝ)) atTop := by
    have heq : (fun ξ : ℝ ↦ requiredRate (p.withSlotFraction ξ) / p.bandwidth) =
        fun ξ : ℝ ↦ (p.packetBits / (p.slotDuration * p.bandwidth)) * (1 - ξ)⁻¹ := by
      ext ξ
      rw [requiredRate_def]
      simp only [NetworkParams.withSlotFraction_packetBits,
        NetworkParams.withSlotFraction_slotFraction, NetworkParams.withSlotFraction_slotDuration]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
      ring
    rw [heq]
    exact hinv.const_mul_atTop hc
  have hrpow : Tendsto (fun ξ : ℝ ↦ (2 : ℝ) ^ (requiredRate (p.withSlotFraction ξ) / p.bandwidth))
      (𝓝[<] (1 : ℝ)) atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hexp
  have heq2 : (fun ξ : ℝ ↦ sirThreshold (p.withSlotFraction ξ)) =
      fun ξ : ℝ ↦ (2 : ℝ) ^ (requiredRate (p.withSlotFraction ξ) / p.bandwidth) + (-1 : ℝ) := by
    ext ξ
    rw [sirThreshold_def]
    simp only [NetworkParams.withSlotFraction_bandwidth]
    ring
  rw [heq2]
  exact hrpow.atTop_add tendsto_const_nhds

private lemma tendsto_theta1_slotFraction_zero {p : NetworkParams} (hp : p.IsPositive)
    {d₁ : ℝ} (hd₁ : 0 < d₁) (dK z : ℝ) :
    Tendsto (fun ξ : ℝ ↦ theta1 (p.withSlotFraction ξ) d₁ dK z) (𝓝[>] (0 : ℝ)) atTop := by
  have hPt : 0 < p.txPower := hp.2.2.2.1
  have hη : 0 < p.efficiency := hp.2.2.2.2.1
  have hτ : 0 < p.slotDuration := hp.2.2.2.2.2.2.1
  have hEth : 0 < p.energyThreshold := hp.2.2.2.2.2.2.2.2.2.2.2
  have hd₁_pow : 0 < d₁ ^ p.pathLoss := Real.rpow_pos_of_pos hd₁ _
  have hinv : Tendsto (fun ξ : ℝ ↦ ξ⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hc : 0 < d₁ ^ p.pathLoss * p.energyThreshold /
      (p.efficiency * p.slotDuration * p.txPower) := by
    positivity
  have hterm : Tendsto (fun ξ : ℝ ↦
      (d₁ ^ p.pathLoss * p.energyThreshold / (p.efficiency * p.slotDuration * p.txPower)) * ξ⁻¹)
      (𝓝[>] (0 : ℝ)) atTop :=
    hinv.const_mul_atTop hc
  have heq : (fun ξ : ℝ ↦ theta1 (p.withSlotFraction ξ) d₁ dK z) =
      fun ξ : ℝ ↦
        (d₁ ^ p.pathLoss * p.energyThreshold / (p.efficiency * p.slotDuration * p.txPower)) * ξ⁻¹ +
          (-(d₁ ^ p.pathLoss * (dK ^ (-p.pathLoss) * z))) := by
    ext ξ
    rw [theta1_def]
    simp only [NetworkParams.withSlotFraction_pathLoss,
      NetworkParams.withSlotFraction_energyThreshold, NetworkParams.withSlotFraction_efficiency,
      NetworkParams.withSlotFraction_slotFraction, NetworkParams.withSlotFraction_slotDuration,
      NetworkParams.withSlotFraction_txPower]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
    ring
  rw [heq]
  exact hterm.atTop_add tendsto_const_nhds

private lemma tendsto_theta3_slotFraction_zero {p : NetworkParams} (hp : p.IsPositive)
    {d₁ : ℝ} (hd₁ : 0 < d₁) (z : ℝ) :
    Tendsto (fun ξ : ℝ ↦ theta3 (p.withSlotFraction ξ) d₁ z) (𝓝[>] (0 : ℝ)) atTop := by
  have heq : (fun ξ : ℝ ↦ theta3 (p.withSlotFraction ξ) d₁ z) =
      fun ξ : ℝ ↦ theta1 (p.withSlotFraction ξ) d₁ d₁ z := by
    ext ξ
    rw [theta3_def, theta1_def]
  rw [heq]
  exact tendsto_theta1_slotFraction_zero hp hd₁ d₁ z

/-! ### Measure-Zero Boundary and Dominated Convergence on Product Fading Space -/

private lemma prod_measure_graph_zero {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ)
    (hf : Measurable f) :
    ((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)) {q : ℝ × ℝ | q.1 = f q.2} = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 = f q.2} :=
    measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  rw [Measure.prod_apply_symm hS]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)).mpr ?_
  filter_upwards with z
  have hpre : (fun x : ℝ ↦ (x, z)) ⁻¹' {q : ℝ × ℝ | q.1 = f q.2} = {f z} := by
    ext x
    simp
  rw [hpre, measure_singleton]
  rfl

private lemma ae_ne_graph_prod {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ) (hf : Measurable f) :
    ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)), q.1 ≠ f q.2 := by
  rw [ae_iff]
  have hset : {q : ℝ × ℝ | ¬ q.1 ≠ f q.2} = {q : ℝ × ℝ | q.1 = f q.2} := by
    ext q
    simp
  rw [hset]
  exact prod_measure_graph_zero hm f hf

private lemma ae_ne_theta_lower (p : NetworkParams) {m : ℕ} (hm : 1 ≤ m) (d₁ dK : ℝ) (ξ₀ : ℝ) :
    ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)),
      0 < q.2 ∧ q.1 ≠ theta1 (p.withSlotFraction ξ₀) d₁ dK q.2 ∧
        q.1 ≠ theta2 (p.withSlotFraction ξ₀) q.2 := by
  have hpos2 : ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)), 0 < q.2 := by
    filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
      with q hq
    exact hq.2
  have h1 : ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)),
      q.1 ≠ theta1 (p.withSlotFraction ξ₀) d₁ dK q.2 := by
    refine ae_ne_graph_prod hm _ ?_
    have heq : theta1 (p.withSlotFraction ξ₀) d₁ dK =
        fun z : ℝ ↦ (p.withSlotFraction ξ₀).pathLoss |> fun α ↦
          d₁ ^ α * ((p.withSlotFraction ξ₀).energyThreshold /
            ((p.withSlotFraction ξ₀).efficiency * (p.withSlotFraction ξ₀).slotFraction *
              (p.withSlotFraction ξ₀).slotDuration * (p.withSlotFraction ξ₀).txPower) -
            dK ^ (-α) * z) := by
      ext z
      exact theta1_def (p.withSlotFraction ξ₀) d₁ dK z
    rw [heq]
    fun_prop
  have h2 : ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)),
      q.1 ≠ theta2 (p.withSlotFraction ξ₀) q.2 := by
    refine ae_ne_graph_prod hm _ ?_
    have heq : theta2 (p.withSlotFraction ξ₀) =
        fun z : ℝ ↦ sirThreshold (p.withSlotFraction ξ₀) * z := by
      ext z
      exact theta2_def (p.withSlotFraction ξ₀) z
    rw [heq]
    fun_prop
  filter_upwards [hpos2, h1, h2] with q hq0 hq1 hq2
  exact ⟨hq0, hq1, hq2⟩

private lemma ae_ne_theta_upper (p : NetworkParams) {m : ℕ} (hm : 1 ≤ m) (d₁ dK : ℝ) (ξ₀ : ℝ) :
    ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)),
      0 < q.2 ∧ q.1 ≠ theta3 (p.withSlotFraction ξ₀) d₁ q.2 ∧
        q.1 ≠ theta4 (p.withSlotFraction ξ₀) d₁ dK q.2 := by
  have hpos2 : ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)), 0 < q.2 := by
    filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
      with q hq
    exact hq.2
  have h3 : ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)),
      q.1 ≠ theta3 (p.withSlotFraction ξ₀) d₁ q.2 := by
    refine ae_ne_graph_prod hm _ ?_
    have heq : theta3 (p.withSlotFraction ξ₀) d₁ =
        fun z : ℝ ↦ (p.withSlotFraction ξ₀).pathLoss |> fun α ↦
          d₁ ^ α * ((p.withSlotFraction ξ₀).energyThreshold /
            ((p.withSlotFraction ξ₀).efficiency * (p.withSlotFraction ξ₀).slotFraction *
              (p.withSlotFraction ξ₀).slotDuration * (p.withSlotFraction ξ₀).txPower) -
            d₁ ^ (-α) * z) := by
      ext z
      exact theta3_def (p.withSlotFraction ξ₀) d₁ z
    rw [heq]
    fun_prop
  have h4 : ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)),
      q.1 ≠ theta4 (p.withSlotFraction ξ₀) d₁ dK q.2 := by
    refine ae_ne_graph_prod hm _ ?_
    have heq : theta4 (p.withSlotFraction ξ₀) d₁ dK =
        fun z : ℝ ↦ sirThreshold (p.withSlotFraction ξ₀) *
          d₁ ^ (p.withSlotFraction ξ₀).pathLoss * dK ^ (-(p.withSlotFraction ξ₀).pathLoss) * z := by
      ext z
      exact theta4_def (p.withSlotFraction ξ₀) d₁ dK z
    rw [heq]
    fun_prop
  filter_upwards [hpos2, h3, h4] with q hq0 hq3 hq4
  exact ⟨hq0, hq3, hq4⟩

private lemma ae_ne_theta_caseC (p : NetworkParams) {m : ℕ} (hm : 1 ≤ m) (d₁ : ℝ) (ξ₀ : ℝ) :
    ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)),
      0 < q.2 ∧ q.1 ≠ theta5 (p.withSlotFraction ξ₀) d₁ q.2 ∧
        q.1 ≠ theta6 (p.withSlotFraction ξ₀) q.2 := by
  simp_rw [theta5_def, theta6_def]
  exact ae_ne_theta_lower p hm d₁ d₁ ξ₀

private lemma tendsto_indicator_of_eventually {ι : Type*} {l : Filter ι} {P : ι → Prop} {P₀ : Prop}
    (h1 : P₀ → ∀ᶠ i in l, P i) (h0 : ¬ P₀ → ∀ᶠ i in l, ¬ P i) :
    Tendsto (fun i ↦ by classical exact if P i then (1 : ℝ) else 0) l
      (𝓝 (by classical exact if P₀ then (1 : ℝ) else 0)) := by
  classical
  by_cases hP : P₀
  · rw [ite_eq_left hP]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1 hP] with i hi
    exact (ite_eq_left hi).symm
  · rw [ite_eq_right hP]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h0 hP] with i hi
    exact (ite_eq_right hi).symm

private lemma measureReal_prod_exp_gamma_eq_integral (m : ℕ)
    {P : (ℝ × ℝ) → Prop} (hP_meas : MeasurableSet {q : ℝ × ℝ | P q}) :
    ((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real {q : ℝ × ℝ | P q} =
      ∫ q : ℝ × ℝ, (by classical exact if P q then (1 : ℝ) else 0)
        ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)) := by
  classical
  let μ : Measure (ℝ × ℝ) := (expMeasure 1).prod (gammaMeasure (m : ℝ) 1)
  rw [← MeasureTheory.integral_indicator_one hP_meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  by_cases hq : P q
  · have hmem : q ∈ {q : ℝ × ℝ | P q} := hq
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    exact (ite_eq_left hq).symm
  · have hmem : q ∉ {q : ℝ × ℝ | P q} := hq
    rw [Set.indicator_of_notMem hmem]
    exact (ite_eq_right hq).symm

private lemma tendsto_measureReal_prod_exp_gamma_of_ae {m : ℕ} (hm : 1 ≤ m)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P : ι → (ℝ × ℝ) → Prop} (hP_meas : ∀ i, MeasurableSet {q : ℝ × ℝ | P i q})
    {P₀ : (ℝ × ℝ) → Prop} (hP₀_meas : MeasurableSet {q : ℝ × ℝ | P₀ q})
    (hlim : ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)),
      Tendsto (fun i ↦ by classical exact if P i q then (1 : ℝ) else 0) l
        (𝓝 (by classical exact if P₀ q then (1 : ℝ) else 0))) :
    Tendsto (fun i ↦ ((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real {q : ℝ × ℝ | P i q})
      l (𝓝 (((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real {q : ℝ × ℝ | P₀ q})) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let μ : Measure (ℝ × ℝ) := (expMeasure 1).prod (gammaMeasure (m : ℝ) 1)
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  let _ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  rw [measureReal_prod_exp_gamma_eq_integral m hP₀_meas]
  have heq_fn : (fun i ↦ μ.real {q : ℝ × ℝ | P i q}) =
      fun i ↦ ∫ q : ℝ × ℝ, (by classical exact if P i q then (1 : ℝ) else 0) ∂μ :=
    funext fun i ↦ measureReal_prod_exp_gamma_eq_integral m (hP_meas i)
  rw [heq_fn]
  refine MeasureTheory.tendsto_integral_filter_of_norm_le_const
    (Filter.Eventually.of_forall fun i ↦
      (Measurable.ite (hP_meas i) measurable_const measurable_const).aestronglyMeasurable)
    ⟨1, Filter.Eventually.of_forall fun i ↦ Filter.Eventually.of_forall fun q ↦ by
      split_ifs <;> simp⟩ hlim

private lemma tendsto_measureReal_prod_exp_gamma_zero {m : ℕ} (hm : 1 ≤ m)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P : ι → (ℝ × ℝ) → Prop} (hP_meas : ∀ i, MeasurableSet {q : ℝ × ℝ | P i q})
    (hev_not : ∀ᵐ q : ℝ × ℝ ∂((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)),
      ∀ᶠ i in l, ¬ P i q) :
    Tendsto (fun i ↦ ((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real {q : ℝ × ℝ | P i q})
      l (𝓝 0) := by
  classical
  have hP₀_meas : MeasurableSet {q : ℝ × ℝ | False} := by
    simp
  have h0 : ((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real {q : ℝ × ℝ | False} = 0 := by
    have hempty : {q : ℝ × ℝ | False} = (∅ : Set (ℝ × ℝ)) := rfl
    rw [hempty, measureReal_empty]
  rw [← h0]
  refine tendsto_measureReal_prod_exp_gamma_of_ae hm hP_meas hP₀_meas ?_
  filter_upwards [hev_not] with q hq
  rw [ite_eq_right (not_false)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hq] with i hi
  exact (ite_eq_right hi).symm

private lemma measurableSet_condLowerEvent (p : NetworkParams) (d₁ dK : ℝ) :
    MeasurableSet {q : ℝ × ℝ |
      p.energyThreshold < minHarvestedEnergyRadial p d₁ dK q.1 q.2 ∧
        sirThreshold p < minSirRadial q.1 q.2} := by
  simp_rw [minHarvestedEnergyRadial_def, minSirRadial_def]
  exact (measurableSet_lt measurable_const
    (measurable_const.mul ((measurable_fst.mul measurable_const).add
      (measurable_const.mul measurable_snd)))).inter
    (measurableSet_lt measurable_const (measurable_fst.div measurable_snd))

private lemma measurableSet_condUpperEvent (p : NetworkParams) (d₁ dK : ℝ) :
    MeasurableSet {q : ℝ × ℝ |
      p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
        sirThreshold p < maxSirRadial p d₁ dK q.1 q.2} := by
  simp_rw [maxHarvestedEnergyRadial_def, maxSirRadial_def]
  exact (measurableSet_lt measurable_const
    (measurable_const.mul ((measurable_fst.mul measurable_const).add
      (measurable_const.mul measurable_snd)))).inter
    (measurableSet_lt measurable_const
      ((measurable_fst.mul measurable_const).div (measurable_const.mul measurable_snd)))

private lemma measurableSet_condCaseCEvent (p : NetworkParams) (d₁ : ℝ) :
    MeasurableSet {q : ℝ × ℝ |
      p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
        sirThreshold p < minSirRadial q.1 q.2} := by
  simp_rw [maxHarvestedEnergyRadial_def, minSirRadial_def]
  exact (measurableSet_lt measurable_const
    (measurable_const.mul ((measurable_fst.mul measurable_const).add
      (measurable_const.mul measurable_snd)))).inter
    (measurableSet_lt measurable_const (measurable_fst.div measurable_snd))

/-! ### Continuity and Boundary Limits of `condFadingProb*` in $\xi$ -/

/-- Continuity of `condFadingProbLower (p.withSlotFraction ·) m d₁ dK` on `(0, 1)` for
`0 < d₁`. -/
theorem continuousOn_condFadingProbLower_slotFraction {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {d₁ : ℝ} (hd₁ : 0 < d₁) (dK : ℝ) :
    ContinuousOn (fun ξ : ℝ ↦ condFadingProbLower (p.withSlotFraction ξ) m d₁ dK)
      (Set.Ioo (0 : ℝ) 1) := by
  classical
  rw [isOpen_Ioo.continuousOn_iff]
  intro ξ₀ hξ₀
  have hp₀ : (p.withSlotFraction ξ₀).IsPositive := hp.withSlotFraction hξ₀.1 hξ₀.2
  simp_rw [condFadingProbLower_def]
  refine tendsto_measureReal_prod_exp_gamma_of_ae hm
    (fun ξ ↦ measurableSet_condLowerEvent (p.withSlotFraction ξ) d₁ dK)
    (measurableSet_condLowerEvent (p.withSlotFraction ξ₀) d₁ dK) ?_
  filter_upwards [ae_ne_theta_lower p hm d₁ dK ξ₀] with q ⟨hq0, hq1, hq2⟩
  refine tendsto_indicator_of_eventually (fun hP₀ ↦ ?_) (fun hP₀ ↦ ?_)
  · rw [minHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff hp₀ hd₁ hq0, max_lt_iff] at hP₀
    have hcont1 := (continuousAt_theta1_slotFraction hp d₁ dK q.2 hξ₀).tendsto
    have hcont2 : Tendsto (fun ξ : ℝ ↦ theta2 (p.withSlotFraction ξ) q.2) (𝓝 ξ₀)
        (𝓝 (theta2 (p.withSlotFraction ξ₀) q.2)) := by
      simp_rw [theta2_def]
      exact (continuousAt_sirThreshold_slotFraction hp hξ₀).tendsto.mul_const q.2
    have hev1 : ∀ᶠ ξ in 𝓝 ξ₀, theta1 (p.withSlotFraction ξ) d₁ dK q.2 < q.1 :=
      hcont1.eventually (Iio_mem_nhds hP₀.1)
    have hev2 : ∀ᶠ ξ in 𝓝 ξ₀, theta2 (p.withSlotFraction ξ) q.2 < q.1 :=
      hcont2.eventually (Iio_mem_nhds hP₀.2)
    filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2, hev1, hev2] with ξ hξ h1 h2
    exact (minHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff
      (hp.withSlotFraction hξ.1 hξ.2) hd₁ hq0).mpr (max_lt h1 h2)
  · rw [minHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff hp₀ hd₁ hq0, max_lt_iff,
      not_and_or, not_lt, not_lt] at hP₀
    rcases hP₀ with hlt1 | hlt2
    · have hgt1 : q.1 < theta1 (p.withSlotFraction ξ₀) d₁ dK q.2 := lt_of_le_of_ne hlt1 hq1
      have hcont1 := (continuousAt_theta1_slotFraction hp d₁ dK q.2 hξ₀).tendsto
      have hev1 : ∀ᶠ ξ in 𝓝 ξ₀, q.1 < theta1 (p.withSlotFraction ξ) d₁ dK q.2 :=
        hcont1.eventually (Ioi_mem_nhds hgt1)
      filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2, hev1] with ξ hξ h1 hP
      rw [minHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff
        (hp.withSlotFraction hξ.1 hξ.2) hd₁ hq0, max_lt_iff] at hP
      exact absurd hP.1 (not_lt_of_gt h1)
    · have hgt2 : q.1 < theta2 (p.withSlotFraction ξ₀) q.2 := lt_of_le_of_ne hlt2 hq2
      have hcont2 : Tendsto (fun ξ : ℝ ↦ theta2 (p.withSlotFraction ξ) q.2) (𝓝 ξ₀)
          (𝓝 (theta2 (p.withSlotFraction ξ₀) q.2)) := by
        simp_rw [theta2_def]
        exact (continuousAt_sirThreshold_slotFraction hp hξ₀).tendsto.mul_const q.2
      have hev2 : ∀ᶠ ξ in 𝓝 ξ₀, q.1 < theta2 (p.withSlotFraction ξ) q.2 :=
        hcont2.eventually (Ioi_mem_nhds hgt2)
      filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2, hev2] with ξ hξ h2 hP
      rw [minHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff
        (hp.withSlotFraction hξ.1 hξ.2) hd₁ hq0, max_lt_iff] at hP
      exact absurd hP.2 (not_lt_of_gt h2)

/-- Right-hand limit of `condFadingProbLower (p.withSlotFraction ·) m d₁ dK` as $\xi \to 0^+$
is `0`. -/
theorem tendsto_condFadingProbLower_slotFraction_zero {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {d₁ : ℝ} (hd₁ : 0 < d₁) (dK : ℝ) :
    Tendsto (fun ξ : ℝ ↦ condFadingProbLower (p.withSlotFraction ξ) m d₁ dK)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp_rw [condFadingProbLower_def]
  refine tendsto_measureReal_prod_exp_gamma_zero hm
    (fun ξ ↦ measurableSet_condLowerEvent (p.withSlotFraction ξ) d₁ dK) ?_
  filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
    with q ⟨_, hq0⟩
  have hlim : Tendsto (fun ξ : ℝ ↦ theta1 (p.withSlotFraction ξ) d₁ dK q.2)
      (𝓝[>] (0 : ℝ)) atTop := tendsto_theta1_slotFraction_zero hp hd₁ dK q.2
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hmem, hlim.eventually_gt_atTop q.1] with ξ hξ hgt ⟨hE, hS⟩
  have hpξ := hp.withSlotFraction hξ.1 hξ.2
  have hlt := (minHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff hpξ hd₁ hq0).mp ⟨hE, hS⟩
  have hlt1 : theta1 (p.withSlotFraction ξ) d₁ dK q.2 < q.1 := (max_lt_iff.mp hlt).1
  exact absurd hlt1 (not_lt_of_gt hgt)

/-- Left-hand limit of `condFadingProbLower (p.withSlotFraction ·) m d₁ dK` as $\xi \to 1^-$
is `0`. -/
theorem tendsto_condFadingProbLower_slotFraction_one {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) (d₁ dK : ℝ) :
    Tendsto (fun ξ : ℝ ↦ condFadingProbLower (p.withSlotFraction ξ) m d₁ dK)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  simp_rw [condFadingProbLower_def]
  refine tendsto_measureReal_prod_exp_gamma_zero hm
    (fun ξ ↦ measurableSet_condLowerEvent (p.withSlotFraction ξ) d₁ dK) ?_
  filter_upwards with q
  have hlim : Tendsto (fun ξ : ℝ ↦ sirThreshold (p.withSlotFraction ξ))
      (𝓝[<] (1 : ℝ)) atTop := tendsto_sirThreshold_slotFraction_one hp
  filter_upwards [hlim.eventually_ge_atTop (minSirRadial q.1 q.2)] with ξ hge ⟨_, hS⟩
  exact absurd hS (not_lt_of_ge hge)

/-- Continuity of `condFadingProbUpper (p.withSlotFraction ·) m d₁ dK` on `(0, 1)` for
`0 < d₁` and `0 < dK`. -/
theorem continuousOn_condFadingProbUpper_slotFraction {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) :
    ContinuousOn (fun ξ : ℝ ↦ condFadingProbUpper (p.withSlotFraction ξ) m d₁ dK)
      (Set.Ioo (0 : ℝ) 1) := by
  classical
  rw [isOpen_Ioo.continuousOn_iff]
  intro ξ₀ hξ₀
  have hp₀ : (p.withSlotFraction ξ₀).IsPositive := hp.withSlotFraction hξ₀.1 hξ₀.2
  simp_rw [condFadingProbUpper_def]
  refine tendsto_measureReal_prod_exp_gamma_of_ae hm
    (fun ξ ↦ measurableSet_condUpperEvent (p.withSlotFraction ξ) d₁ dK)
    (measurableSet_condUpperEvent (p.withSlotFraction ξ₀) d₁ dK) ?_
  filter_upwards [ae_ne_theta_upper p hm d₁ dK ξ₀] with q ⟨hq0, hq3, hq4⟩
  refine tendsto_indicator_of_eventually (fun hP₀ ↦ ?_) (fun hP₀ ↦ ?_)
  · rw [maxHarvestedEnergyRadial_gt_and_maxSirRadial_gt_iff hp₀ hd₁ hdK hq0, max_lt_iff] at hP₀
    have hcont3 := (continuousAt_theta3_slotFraction hp d₁ q.2 hξ₀).tendsto
    have hcont4 : Tendsto (fun ξ : ℝ ↦ theta4 (p.withSlotFraction ξ) d₁ dK q.2) (𝓝 ξ₀)
        (𝓝 (theta4 (p.withSlotFraction ξ₀) d₁ dK q.2)) := by
      simp_rw [theta4_def]
      exact (((continuousAt_sirThreshold_slotFraction hp hξ₀).tendsto.mul_const
        (d₁ ^ p.pathLoss)).mul_const (dK ^ (-p.pathLoss))).mul_const q.2
    have hev3 : ∀ᶠ ξ in 𝓝 ξ₀, theta3 (p.withSlotFraction ξ) d₁ q.2 < q.1 :=
      hcont3.eventually (Iio_mem_nhds hP₀.1)
    have hev4 : ∀ᶠ ξ in 𝓝 ξ₀, theta4 (p.withSlotFraction ξ) d₁ dK q.2 < q.1 :=
      hcont4.eventually (Iio_mem_nhds hP₀.2)
    filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2, hev3, hev4] with ξ hξ h3 h4
    exact (maxHarvestedEnergyRadial_gt_and_maxSirRadial_gt_iff
      (hp.withSlotFraction hξ.1 hξ.2) hd₁ hdK hq0).mpr (max_lt h3 h4)
  · rw [maxHarvestedEnergyRadial_gt_and_maxSirRadial_gt_iff hp₀ hd₁ hdK hq0, max_lt_iff,
      not_and_or, not_lt, not_lt] at hP₀
    rcases hP₀ with hlt3 | hlt4
    · have hgt3 : q.1 < theta3 (p.withSlotFraction ξ₀) d₁ q.2 := lt_of_le_of_ne hlt3 hq3
      have hcont3 := (continuousAt_theta3_slotFraction hp d₁ q.2 hξ₀).tendsto
      have hev3 : ∀ᶠ ξ in 𝓝 ξ₀, q.1 < theta3 (p.withSlotFraction ξ) d₁ q.2 :=
        hcont3.eventually (Ioi_mem_nhds hgt3)
      filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2, hev3] with ξ hξ h3 hP
      rw [maxHarvestedEnergyRadial_gt_and_maxSirRadial_gt_iff
        (hp.withSlotFraction hξ.1 hξ.2) hd₁ hdK hq0, max_lt_iff] at hP
      exact absurd hP.1 (not_lt_of_gt h3)
    · have hgt4 : q.1 < theta4 (p.withSlotFraction ξ₀) d₁ dK q.2 := lt_of_le_of_ne hlt4 hq4
      have hcont4 : Tendsto (fun ξ : ℝ ↦ theta4 (p.withSlotFraction ξ) d₁ dK q.2) (𝓝 ξ₀)
          (𝓝 (theta4 (p.withSlotFraction ξ₀) d₁ dK q.2)) := by
        simp_rw [theta4_def]
        exact (((continuousAt_sirThreshold_slotFraction hp hξ₀).tendsto.mul_const
          (d₁ ^ p.pathLoss)).mul_const (dK ^ (-p.pathLoss))).mul_const q.2
      have hev4 : ∀ᶠ ξ in 𝓝 ξ₀, q.1 < theta4 (p.withSlotFraction ξ) d₁ dK q.2 :=
        hcont4.eventually (Ioi_mem_nhds hgt4)
      filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2, hev4] with ξ hξ h4 hP
      rw [maxHarvestedEnergyRadial_gt_and_maxSirRadial_gt_iff
        (hp.withSlotFraction hξ.1 hξ.2) hd₁ hdK hq0, max_lt_iff] at hP
      exact absurd hP.2 (not_lt_of_gt h4)

/-- Right-hand limit of `condFadingProbUpper (p.withSlotFraction ·) m d₁ dK` as $\xi \to 0^+$
is `0`. -/
theorem tendsto_condFadingProbUpper_slotFraction_zero {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {d₁ : ℝ} (hd₁ : 0 < d₁) (dK : ℝ) :
    Tendsto (fun ξ : ℝ ↦ condFadingProbUpper (p.withSlotFraction ξ) m d₁ dK)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp_rw [condFadingProbUpper_def]
  refine tendsto_measureReal_prod_exp_gamma_zero hm
    (fun ξ ↦ measurableSet_condUpperEvent (p.withSlotFraction ξ) d₁ dK) ?_
  filter_upwards with q
  have hlim : Tendsto (fun ξ : ℝ ↦ theta3 (p.withSlotFraction ξ) d₁ q.2)
      (𝓝[>] (0 : ℝ)) atTop := tendsto_theta3_slotFraction_zero hp hd₁ q.2
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hmem, hlim.eventually_gt_atTop q.1] with ξ hξ hgt ⟨hE, _⟩
  have hpξ := hp.withSlotFraction hξ.1 hξ.2
  have hlt3 : theta3 (p.withSlotFraction ξ) d₁ q.2 < q.1 := by
    rw [maxHarvestedEnergyRadial_def, theta3_def] at *
    have hc : 0 < (p.withSlotFraction ξ).efficiency * (p.withSlotFraction ξ).slotFraction *
        (p.withSlotFraction ξ).slotDuration * (p.withSlotFraction ξ).txPower := by
      rcases hpξ with ⟨_, _, _, hPt, hη, _, hτ, hξ0, _, _, _, _⟩
      positivity
    have hd₁_pos : 0 < d₁ ^ p.pathLoss := Real.rpow_pos_of_pos hd₁ _
    have hd₁_neg : 0 < d₁ ^ (-p.pathLoss) := Real.rpow_pos_of_pos hd₁ _
    have hd₁_mul : d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss) = 1 := by
      rw [← Real.rpow_add hd₁, add_neg_cancel, Real.rpow_zero]
    rw [← div_lt_iff₀' hc, sub_lt_iff_lt_add.symm] at hE
    have hmul := mul_lt_mul_of_pos_left hE hd₁_pos
    calc d₁ ^ p.pathLoss *
          (p.energyThreshold /
            ((p.withSlotFraction ξ).efficiency * (p.withSlotFraction ξ).slotFraction *
              (p.withSlotFraction ξ).slotDuration * (p.withSlotFraction ξ).txPower) -
            d₁ ^ (-p.pathLoss) * q.2)
        < d₁ ^ p.pathLoss * (q.1 * d₁ ^ (-p.pathLoss)) := hmul
      _ = q.1 * (d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss)) := by ring
      _ = q.1 := by rw [hd₁_mul, mul_one]
  exact absurd hlt3 (not_lt_of_gt hgt)

/-- Left-hand limit of `condFadingProbUpper (p.withSlotFraction ·) m d₁ dK` as $\xi \to 1^-$
is `0`. -/
theorem tendsto_condFadingProbUpper_slotFraction_one {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) (d₁ dK : ℝ) :
    Tendsto (fun ξ : ℝ ↦ condFadingProbUpper (p.withSlotFraction ξ) m d₁ dK)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  simp_rw [condFadingProbUpper_def]
  refine tendsto_measureReal_prod_exp_gamma_zero hm
    (fun ξ ↦ measurableSet_condUpperEvent (p.withSlotFraction ξ) d₁ dK) ?_
  filter_upwards with q
  have hlim : Tendsto (fun ξ : ℝ ↦ sirThreshold (p.withSlotFraction ξ))
      (𝓝[<] (1 : ℝ)) atTop := tendsto_sirThreshold_slotFraction_one hp
  filter_upwards [hlim.eventually_ge_atTop
    ((q.1 * d₁ ^ (-p.pathLoss)) / (dK ^ (-p.pathLoss) * q.2))] with ξ hge ⟨_, hS⟩
  rw [maxSirRadial_def] at hS
  exact absurd hS (not_lt_of_ge hge)

/-- Continuity of `condFadingProbCaseC (p.withSlotFraction ·) m d₁` on `(0, 1)` for `0 < d₁`. -/
theorem continuousOn_condFadingProbCaseC_slotFraction {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {d₁ : ℝ} (hd₁ : 0 < d₁) :
    ContinuousOn (fun ξ : ℝ ↦ condFadingProbCaseC (p.withSlotFraction ξ) m d₁)
      (Set.Ioo (0 : ℝ) 1) := by
  classical
  rw [isOpen_Ioo.continuousOn_iff]
  intro ξ₀ hξ₀
  have hp₀ : (p.withSlotFraction ξ₀).IsPositive := hp.withSlotFraction hξ₀.1 hξ₀.2
  simp_rw [condFadingProbCaseC_def]
  refine tendsto_measureReal_prod_exp_gamma_of_ae hm
    (fun ξ ↦ measurableSet_condCaseCEvent (p.withSlotFraction ξ) d₁)
    (measurableSet_condCaseCEvent (p.withSlotFraction ξ₀) d₁) ?_
  filter_upwards [ae_ne_theta_caseC p hm d₁ ξ₀] with q ⟨hq0, hq5, hq6⟩
  refine tendsto_indicator_of_eventually (fun hP₀ ↦ ?_) (fun hP₀ ↦ ?_)
  · rw [maxHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff hp₀ hd₁ hq0, max_lt_iff] at hP₀
    have hcont5 : Tendsto (fun ξ : ℝ ↦ theta5 (p.withSlotFraction ξ) d₁ q.2) (𝓝 ξ₀)
        (𝓝 (theta5 (p.withSlotFraction ξ₀) d₁ q.2)) := by
      simp_rw [theta5_def]
      exact (continuousAt_theta3_slotFraction hp d₁ q.2 hξ₀).tendsto
    have hcont6 : Tendsto (fun ξ : ℝ ↦ theta6 (p.withSlotFraction ξ) q.2) (𝓝 ξ₀)
        (𝓝 (theta6 (p.withSlotFraction ξ₀) q.2)) := by
      simp_rw [theta6_def, theta2_def]
      exact (continuousAt_sirThreshold_slotFraction hp hξ₀).tendsto.mul_const q.2
    have hev5 : ∀ᶠ ξ in 𝓝 ξ₀, theta5 (p.withSlotFraction ξ) d₁ q.2 < q.1 :=
      hcont5.eventually (Iio_mem_nhds hP₀.1)
    have hev6 : ∀ᶠ ξ in 𝓝 ξ₀, theta6 (p.withSlotFraction ξ) q.2 < q.1 :=
      hcont6.eventually (Iio_mem_nhds hP₀.2)
    filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2, hev5, hev6] with ξ hξ h5 h6
    exact (maxHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff
      (hp.withSlotFraction hξ.1 hξ.2) hd₁ hq0).mpr (max_lt h5 h6)
  · rw [maxHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff hp₀ hd₁ hq0, max_lt_iff,
      not_and_or, not_lt, not_lt] at hP₀
    rcases hP₀ with hlt5 | hlt6
    · have hgt5 : q.1 < theta5 (p.withSlotFraction ξ₀) d₁ q.2 := lt_of_le_of_ne hlt5 hq5
      have hcont5 : Tendsto (fun ξ : ℝ ↦ theta5 (p.withSlotFraction ξ) d₁ q.2) (𝓝 ξ₀)
          (𝓝 (theta5 (p.withSlotFraction ξ₀) d₁ q.2)) := by
        simp_rw [theta5_def]
        exact (continuousAt_theta3_slotFraction hp d₁ q.2 hξ₀).tendsto
      have hev5 : ∀ᶠ ξ in 𝓝 ξ₀, q.1 < theta5 (p.withSlotFraction ξ) d₁ q.2 :=
        hcont5.eventually (Ioi_mem_nhds hgt5)
      filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2, hev5] with ξ hξ h5 hP
      rw [maxHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff
        (hp.withSlotFraction hξ.1 hξ.2) hd₁ hq0, max_lt_iff] at hP
      exact absurd hP.1 (not_lt_of_gt h5)
    · have hgt6 : q.1 < theta6 (p.withSlotFraction ξ₀) q.2 := lt_of_le_of_ne hlt6 hq6
      have hcont6 : Tendsto (fun ξ : ℝ ↦ theta6 (p.withSlotFraction ξ) q.2) (𝓝 ξ₀)
          (𝓝 (theta6 (p.withSlotFraction ξ₀) q.2)) := by
        simp_rw [theta6_def, theta2_def]
        exact (continuousAt_sirThreshold_slotFraction hp hξ₀).tendsto.mul_const q.2
      have hev6 : ∀ᶠ ξ in 𝓝 ξ₀, q.1 < theta6 (p.withSlotFraction ξ) q.2 :=
        hcont6.eventually (Ioi_mem_nhds hgt6)
      filter_upwards [Ioo_mem_nhds hξ₀.1 hξ₀.2, hev6] with ξ hξ h6 hP
      rw [maxHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff
        (hp.withSlotFraction hξ.1 hξ.2) hd₁ hq0, max_lt_iff] at hP
      exact absurd hP.2 (not_lt_of_gt h6)

/-- Right-hand limit of `condFadingProbCaseC (p.withSlotFraction ·) m d₁` as $\xi \to 0^+$
is `0`. -/
theorem tendsto_condFadingProbCaseC_slotFraction_zero {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {d₁ : ℝ} (hd₁ : 0 < d₁) :
    Tendsto (fun ξ : ℝ ↦ condFadingProbCaseC (p.withSlotFraction ξ) m d₁)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp_rw [condFadingProbCaseC_def]
  refine tendsto_measureReal_prod_exp_gamma_zero hm
    (fun ξ ↦ measurableSet_condCaseCEvent (p.withSlotFraction ξ) d₁) ?_
  filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
    with q ⟨_, hq0⟩
  have hlim : Tendsto (fun ξ : ℝ ↦ theta3 (p.withSlotFraction ξ) d₁ q.2)
      (𝓝[>] (0 : ℝ)) atTop := tendsto_theta3_slotFraction_zero hp hd₁ q.2
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hmem, hlim.eventually_gt_atTop q.1] with ξ hξ hgt ⟨hE, hS⟩
  have hpξ := hp.withSlotFraction hξ.1 hξ.2
  have hlt := (maxHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff hpξ hd₁ hq0).mp ⟨hE, hS⟩
  have hlt3 : theta3 (p.withSlotFraction ξ) d₁ q.2 < q.1 := by
    rw [← theta5_def]
    exact (max_lt_iff.mp hlt).1
  exact absurd hlt3 (not_lt_of_gt hgt)

/-- Left-hand limit of `condFadingProbCaseC (p.withSlotFraction ·) m d₁` as $\xi \to 1^-$
is `0`. -/
theorem tendsto_condFadingProbCaseC_slotFraction_one {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) (d₁ : ℝ) :
    Tendsto (fun ξ : ℝ ↦ condFadingProbCaseC (p.withSlotFraction ξ) m d₁)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  simp_rw [condFadingProbCaseC_def]
  refine tendsto_measureReal_prod_exp_gamma_zero hm
    (fun ξ ↦ measurableSet_condCaseCEvent (p.withSlotFraction ξ) d₁) ?_
  filter_upwards with q
  have hlim : Tendsto (fun ξ : ℝ ↦ sirThreshold (p.withSlotFraction ξ))
      (𝓝[<] (1 : ℝ)) atTop := tendsto_sirThreshold_slotFraction_one hp
  filter_upwards [hlim.eventually_ge_atTop (minSirRadial q.1 q.2)] with ξ hge ⟨_, hS⟩
  exact absurd hS (not_lt_of_ge hge)

/-! ### Continuity and Boundary Limits of Planar-Network JSP Series in $\xi$ -/

private lemma ae_pos_nearestOfVec_disk {R : ℝ} (hR : 0 < R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 0 < k) :
    ∀ᵐ z ∂diskSampleMeasure s₁ R k, 0 < nearestOfVec s₁ hk z := by
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ R) :=
    isProbabilityMeasure_uniformDiskMeasure s₁ hR
  have hae : ∀ᵐ z ∂diskSampleMeasure s₁ R k, ∀ i : Fin k,
      0 < dist s₁ (z i) ∧ dist s₁ (z i) ≤ R := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin k ↦ uniformDiskMeasure s₁ R) i
      ).quasiMeasurePreserving.ae (ae_pos_and_le_uniformDiskMeasure hR s₁)
  filter_upwards [hae] with z hz
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) (fun j ↦ dist s₁ (z j))
  rw [nearestOfVec_eq_inf', hi₀]
  exact (hz i₀).1

private lemma tendsto_diskSample_series_of_pointwise {p : NetworkParams} (hp : p.IsPositive)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (s₁ : EuclideanSpace ℝ (Fin 2))
    (g : ℝ → (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (hg_meas : ∀ ξ k, 2 ≤ k → AEStronglyMeasurable (g ξ k) (diskSampleMeasure s₁ p.radius k))
    (hg_bound : ∀ ξ k, 2 ≤ k → ∀ z, 0 ≤ g ξ k z ∧ g ξ k z ≤ 1)
    {ξOf : ι → ℝ} (hξ_mem : ∀ᶠ i in l, ξOf i ∈ Set.Ioo (0 : ℝ) 1)
    {limK : (k : ℕ) → 2 ≤ k → (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hlimK : ∀ k (hk : 2 ≤ k),
      ∀ᵐ z ∂diskSampleMeasure s₁ p.radius k,
        Tendsto (fun i ↦ g (ξOf i) k z) l (𝓝 (limK k hk z))) :
    Tendsto (fun i ↦ ∑' k : ℕ,
        if _ : 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ z, g (ξOf i) k z ∂diskSampleMeasure s₁ p.radius k
        else 0)
      l
      (𝓝 (∑' k : ℕ,
        if h : 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ z, limK k h z ∂diskSampleMeasure s₁ p.radius k
        else 0)) := by
  have hR : 0 < p.radius := hp.2.1
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ p.radius) :=
    isProbabilityMeasure_uniformDiskMeasure s₁ hR
  refine tendsto_tsum_of_dominated_convergence
    (summable_diskPoissonPMF_ge_two hp.1.le p.radius) ?_ ?_
  · intro k
    by_cases hk : 2 ≤ k
    · simp_rw [dite_eq_left hk]
      refine Tendsto.const_mul _ ?_
      let _ : IsProbabilityMeasure (diskSampleMeasure s₁ p.radius k) :=
        isProbabilityMeasure_diskSampleMeasure hR s₁ k
      refine MeasureTheory.tendsto_integral_filter_of_norm_le_const
        (Filter.Eventually.of_forall fun i ↦ hg_meas (ξOf i) k hk)
        ⟨1, Filter.Eventually.of_forall fun i ↦ Filter.Eventually.of_forall fun z ↦ by
          have hb := hg_bound (ξOf i) k hk z
          rw [Real.norm_of_nonneg hb.1]
          exact hb.2⟩
        (hlimK k hk)
    · simp_rw [dite_eq_right hk]
      exact tendsto_const_nhds
  · filter_upwards [hξ_mem] with i _ k
    by_cases hk : 2 ≤ k
    · rw [dite_eq_left hk, ite_eq_left hk]
      let _ : IsProbabilityMeasure (diskSampleMeasure s₁ p.radius k) :=
        isProbabilityMeasure_diskSampleMeasure hR s₁ k
      have hint_nonneg : 0 ≤ ∫ z, g (ξOf i) k z ∂diskSampleMeasure s₁ p.radius k :=
        integral_nonneg fun z ↦ (hg_bound (ξOf i) k hk z).1
      have hint_le : (∫ z, g (ξOf i) k z ∂diskSampleMeasure s₁ p.radius k) ≤ 1 := by
        calc ∫ z, g (ξOf i) k z ∂diskSampleMeasure s₁ p.radius k
            ≤ ∫ _, (1 : ℝ) ∂diskSampleMeasure s₁ p.radius k := by
              refine integral_mono ?_ (integrable_const 1) fun z ↦
                (hg_bound (ξOf i) k hk z).2
              exact Integrable.of_bound (hg_meas (ξOf i) k hk) 1
                (Filter.Eventually.of_forall fun z ↦ by
                  have hb := hg_bound (ξOf i) k hk z
                  rw [Real.norm_of_nonneg hb.1]
                  exact hb.2)
          _ = 1 := by simp
      rw [Real.norm_of_nonneg (mul_nonneg (diskPoissonPMF_nonneg hp.1.le p.radius k) hint_nonneg)]
      exact mul_le_of_le_one_right (diskPoissonPMF_nonneg hp.1.le p.radius k) hint_le
    · rw [dite_eq_right hk, ite_eq_right hk, norm_zero]

private lemma tendsto_diskSample_series_zero {p : NetworkParams} (hp : p.IsPositive)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (s₁ : EuclideanSpace ℝ (Fin 2))
    (g : ℝ → (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ)
    (hg_meas : ∀ ξ k, 2 ≤ k → AEStronglyMeasurable (g ξ k) (diskSampleMeasure s₁ p.radius k))
    (hg_bound : ∀ ξ k, 2 ≤ k → ∀ z, 0 ≤ g ξ k z ∧ g ξ k z ≤ 1)
    {ξOf : ι → ℝ} (hξ_mem : ∀ᶠ i in l, ξOf i ∈ Set.Ioo (0 : ℝ) 1)
    (hlim : ∀ k, 2 ≤ k →
      ∀ᵐ z ∂diskSampleMeasure s₁ p.radius k,
        Tendsto (fun i ↦ g (ξOf i) k z) l (𝓝 0)) :
    Tendsto (fun i ↦ ∑' k : ℕ,
        if _ : 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ z, g (ξOf i) k z ∂diskSampleMeasure s₁ p.radius k
        else 0)
      l (𝓝 0) := by
  have h := tendsto_diskSample_series_of_pointwise hp s₁ g hg_meas hg_bound hξ_mem
    (limK := fun _ _ _ ↦ 0) hlim
  simpa using h

private def diskCondLowerFun (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    (ξ : ℝ) (k : ℕ) (z : Fin k → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if hk : 2 ≤ k then
    condFadingProbLower (p.withSlotFraction ξ) (k - 1)
      (nearestOfVec s₁ (by omega) z) (farthestOfVec s₁ (by omega) z)
  else 0

private lemma aestronglyMeasurable_diskCondLowerFun (p : NetworkParams)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    AEStronglyMeasurable (diskCondLowerFun p s₁ ξ k) (diskSampleMeasure s₁ p.radius k) := by
  have heq : diskCondLowerFun p s₁ ξ k =
      fun z ↦ condFadingProbLower (p.withSlotFraction ξ) (k - 1)
        (nearestOfVec s₁ (by omega) z) (farthestOfVec s₁ (by omega) z) := by
    ext z
    exact dite_eq_left hk
  rw [heq]
  exact ((measurable_uncurry_condFadingProbLower (p.withSlotFraction ξ) (by omega)).comp
    ((measurable_nearestOfVec s₁ (by omega)).prodMk
      (measurable_farthestOfVec s₁ (by omega)))).aestronglyMeasurable

private lemma diskCondLowerFun_bounds (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    (ξ : ℝ) {k : ℕ} (hk : 2 ≤ k) (z : Fin k → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ diskCondLowerFun p s₁ ξ k z ∧ diskCondLowerFun p s₁ ξ k z ≤ 1 := by
  rw [diskCondLowerFun, dite_eq_left hk]
  exact ⟨(condFadingProb_bounds (p.withSlotFraction ξ) (by omega) _ _).1,
    (condFadingProb_bounds (p.withSlotFraction ξ) (by omega) _ _).2.1⟩

private def diskCondUpperFun (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    (ξ : ℝ) (k : ℕ) (z : Fin k → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if hk : 2 ≤ k then
    condFadingProbUpper (p.withSlotFraction ξ) (k - 1)
      (nearestOfVec s₁ (by omega) z) (farthestOfVec s₁ (by omega) z)
  else 0

private lemma aestronglyMeasurable_diskCondUpperFun (p : NetworkParams)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    AEStronglyMeasurable (diskCondUpperFun p s₁ ξ k) (diskSampleMeasure s₁ p.radius k) := by
  have heq : diskCondUpperFun p s₁ ξ k =
      fun z ↦ condFadingProbUpper (p.withSlotFraction ξ) (k - 1)
        (nearestOfVec s₁ (by omega) z) (farthestOfVec s₁ (by omega) z) := by
    ext z
    exact dite_eq_left hk
  rw [heq]
  exact ((measurable_uncurry_condFadingProbUpper (p.withSlotFraction ξ) (by omega)).comp
    ((measurable_nearestOfVec s₁ (by omega)).prodMk
      (measurable_farthestOfVec s₁ (by omega)))).aestronglyMeasurable

private lemma diskCondUpperFun_bounds (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    (ξ : ℝ) {k : ℕ} (hk : 2 ≤ k) (z : Fin k → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ diskCondUpperFun p s₁ ξ k z ∧ diskCondUpperFun p s₁ ξ k z ≤ 1 := by
  rw [diskCondUpperFun, dite_eq_left hk]
  exact ⟨(condFadingProb_bounds (p.withSlotFraction ξ) (by omega) _ _).2.2.1,
    (condFadingProb_bounds (p.withSlotFraction ξ) (by omega) _ _).2.2.2.1⟩

private def diskCondCaseCFun (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    (ξ : ℝ) (k : ℕ) (z : Fin k → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if hk : 2 ≤ k then
    condFadingProbCaseC (p.withSlotFraction ξ) (k - 1) (nearestOfVec s₁ (by omega) z)
  else 0

private lemma aestronglyMeasurable_diskCondCaseCFun (p : NetworkParams)
    (s₁ : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    AEStronglyMeasurable (diskCondCaseCFun p s₁ ξ k) (diskSampleMeasure s₁ p.radius k) := by
  have heq : diskCondCaseCFun p s₁ ξ k =
      fun z ↦ condFadingProbCaseC (p.withSlotFraction ξ) (k - 1)
        (nearestOfVec s₁ (by omega) z) := by
    ext z
    exact dite_eq_left hk
  rw [heq]
  exact ((measurable_condFadingProbCaseC (p.withSlotFraction ξ) (by omega)).comp
    (measurable_nearestOfVec s₁ (by omega))).aestronglyMeasurable

private lemma diskCondCaseCFun_bounds (p : NetworkParams) (s₁ : EuclideanSpace ℝ (Fin 2))
    (ξ : ℝ) {k : ℕ} (hk : 2 ≤ k) (z : Fin k → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ diskCondCaseCFun p s₁ ξ k z ∧ diskCondCaseCFun p s₁ ξ k z ≤ 1 := by
  rw [diskCondCaseCFun, dite_eq_left hk]
  exact ⟨(condFadingProb_bounds (p.withSlotFraction ξ) (by omega) _ 0).2.2.2.2.1,
    (condFadingProb_bounds (p.withSlotFraction ξ) (by omega) _ 0).2.2.2.2.2⟩

private lemma repairedJspLowerCaseB_eq_diskCondLowerFun {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    repairedJspLowerCaseB (p.withSlotFraction ξ) = ∑' k : ℕ,
      if _ : 2 ≤ k then
        diskPoissonPMF p.lam p.radius k *
          ∫ z, diskCondLowerFun p s₁ ξ k z ∂diskSampleMeasure s₁ p.radius k
      else 0 := by
  rw [repairedJspLowerCaseB_eq_tsum_diskSampleMeasure (hp.withSlotFraction hξ.1 hξ.2) s₁]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : 2 ≤ k
  · simp only [dite_eq_left hk, diskCondLowerFun, NetworkParams.withSlotFraction_lam,
      NetworkParams.withSlotFraction_radius]
  · simp only [dite_eq_right hk]

private lemma repairedJspUpper_eq_diskCondUpperFun {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    repairedJspUpper (p.withSlotFraction ξ) = ∑' k : ℕ,
      if _ : 2 ≤ k then
        diskPoissonPMF p.lam p.radius k *
          ∫ z, diskCondUpperFun p s₁ ξ k z ∂diskSampleMeasure s₁ p.radius k
      else 0 := by
  rw [repairedJspUpper_eq_tsum_diskSampleMeasure (hp.withSlotFraction hξ.1 hξ.2) s₁]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : 2 ≤ k
  · simp only [dite_eq_left hk, diskCondUpperFun, NetworkParams.withSlotFraction_lam,
      NetworkParams.withSlotFraction_radius]
  · simp only [dite_eq_right hk]

private lemma repairedJspLowerCaseC_eq_diskCondCaseCFun {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    repairedJspLowerCaseC (p.withSlotFraction ξ) = ∑' k : ℕ,
      if _ : 2 ≤ k then
        diskPoissonPMF p.lam p.radius k *
          ∫ z, diskCondCaseCFun p s₁ ξ k z ∂diskSampleMeasure s₁ p.radius k
      else 0 := by
  rw [repairedJspLowerCaseC_eq_tsum_diskSampleMeasure (hp.withSlotFraction hξ.1 hξ.2) s₁]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : 2 ≤ k
  · simp only [dite_eq_left hk, diskCondCaseCFun, NetworkParams.withSlotFraction_lam,
      NetworkParams.withSlotFraction_radius]
  · simp only [dite_eq_right hk]

/-- Continuity of `repairedJspLowerCaseB (p.withSlotFraction ·)` on `(0, 1)` when
`p.IsPositive`. -/
theorem continuousOn_repairedJspLowerCaseB_slotFraction {p : NetworkParams} (hp : p.IsPositive) :
    ContinuousOn (fun ξ : ℝ ↦ repairedJspLowerCaseB (p.withSlotFraction ξ))
      (Set.Ioo (0 : ℝ) 1) := by
  have hR : 0 < p.radius := hp.2.1
  let s₁ : EuclideanSpace ℝ (Fin 2) := 0
  rw [continuousOn_congr (fun _ hξ ↦ repairedJspLowerCaseB_eq_diskCondLowerFun hp s₁ hξ),
    isOpen_Ioo.continuousOn_iff]
  intro ξ₀ hξ₀
  refine tendsto_diskSample_series_of_pointwise hp s₁ (diskCondLowerFun p s₁)
    (fun ξ _ hk ↦ aestronglyMeasurable_diskCondLowerFun p s₁ ξ hk)
    (fun ξ _ hk z ↦ diskCondLowerFun_bounds p s₁ ξ hk z)
    (Ioo_mem_nhds hξ₀.1 hξ₀.2) (limK := fun k _ ↦ diskCondLowerFun p s₁ ξ₀ k) fun k hk ↦ ?_
  filter_upwards [ae_pos_nearestOfVec_disk hR s₁ (by omega)] with z hd₁
  have hk1 : 1 ≤ k - 1 := by omega
  simp_rw [diskCondLowerFun, dite_eq_left hk]
  exact ((continuousOn_condFadingProbLower_slotFraction hp hk1 hd₁ _ ξ₀ hξ₀).continuousAt
    (Ioo_mem_nhds hξ₀.1 hξ₀.2)).tendsto

/-- Right-hand limit of `repairedJspLowerCaseB (p.withSlotFraction ·)` as $\xi \to 0^+$ is `0`. -/
theorem tendsto_repairedJspLowerCaseB_slotFraction_zero {p : NetworkParams} (hp : p.IsPositive) :
    Tendsto (fun ξ : ℝ ↦ repairedJspLowerCaseB (p.withSlotFraction ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hR : 0 < p.radius := hp.2.1
  let s₁ : EuclideanSpace ℝ (Fin 2) := 0
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  rw [tendsto_congr' (eventually_of_mem hmem fun _ hξ ↦
    repairedJspLowerCaseB_eq_diskCondLowerFun hp s₁ hξ)]
  refine tendsto_diskSample_series_zero hp s₁ (diskCondLowerFun p s₁)
    (fun ξ _ hk ↦ aestronglyMeasurable_diskCondLowerFun p s₁ ξ hk)
    (fun ξ _ hk z ↦ diskCondLowerFun_bounds p s₁ ξ hk z) hmem fun k hk ↦ ?_
  filter_upwards [ae_pos_nearestOfVec_disk hR s₁ (by omega)] with z hd₁
  have hk1 : 1 ≤ k - 1 := by omega
  simp_rw [diskCondLowerFun, dite_eq_left hk]
  exact tendsto_condFadingProbLower_slotFraction_zero hp hk1 hd₁ _

/-- Left-hand limit of `repairedJspLowerCaseB (p.withSlotFraction ·)` as $\xi \to 1^-$ is `0`. -/
theorem tendsto_repairedJspLowerCaseB_slotFraction_one {p : NetworkParams} (hp : p.IsPositive) :
    Tendsto (fun ξ : ℝ ↦ repairedJspLowerCaseB (p.withSlotFraction ξ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  let s₁ : EuclideanSpace ℝ (Fin 2) := 0
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  rw [tendsto_congr' (eventually_of_mem hmem fun _ hξ ↦
    repairedJspLowerCaseB_eq_diskCondLowerFun hp s₁ hξ)]
  refine tendsto_diskSample_series_zero hp s₁ (diskCondLowerFun p s₁)
    (fun ξ _ hk ↦ aestronglyMeasurable_diskCondLowerFun p s₁ ξ hk)
    (fun ξ _ hk z ↦ diskCondLowerFun_bounds p s₁ ξ hk z) hmem fun k hk ↦ ?_
  filter_upwards with z
  have hk1 : 1 ≤ k - 1 := by omega
  simp_rw [diskCondLowerFun, dite_eq_left hk]
  exact tendsto_condFadingProbLower_slotFraction_one hp hk1 _ _

/-- Continuity of `repairedJspUpper (p.withSlotFraction ·)` on `(0, 1)` when `p.IsPositive`. -/
theorem continuousOn_repairedJspUpper_slotFraction {p : NetworkParams} (hp : p.IsPositive) :
    ContinuousOn (fun ξ : ℝ ↦ repairedJspUpper (p.withSlotFraction ξ))
      (Set.Ioo (0 : ℝ) 1) := by
  have hR : 0 < p.radius := hp.2.1
  let s₁ : EuclideanSpace ℝ (Fin 2) := 0
  rw [continuousOn_congr (fun _ hξ ↦ repairedJspUpper_eq_diskCondUpperFun hp s₁ hξ),
    isOpen_Ioo.continuousOn_iff]
  intro ξ₀ hξ₀
  refine tendsto_diskSample_series_of_pointwise hp s₁ (diskCondUpperFun p s₁)
    (fun ξ _ hk ↦ aestronglyMeasurable_diskCondUpperFun p s₁ ξ hk)
    (fun ξ _ hk z ↦ diskCondUpperFun_bounds p s₁ ξ hk z)
    (Ioo_mem_nhds hξ₀.1 hξ₀.2) (limK := fun k _ ↦ diskCondUpperFun p s₁ ξ₀ k) fun k hk ↦ ?_
  filter_upwards [ae_pos_nearestOfVec_disk hR s₁ (by omega)] with z hd₁
  have hdK : 0 < farthestOfVec s₁ (by omega) z :=
    hd₁.trans_le (nearestOfVec_le_farthestOfVec s₁ (by omega) z)
  have hk1 : 1 ≤ k - 1 := by omega
  simp_rw [diskCondUpperFun, dite_eq_left hk]
  exact ((continuousOn_condFadingProbUpper_slotFraction hp hk1 hd₁ hdK ξ₀ hξ₀).continuousAt
    (Ioo_mem_nhds hξ₀.1 hξ₀.2)).tendsto

/-- Right-hand limit of `repairedJspUpper (p.withSlotFraction ·)` as $\xi \to 0^+$ is `0`. -/
theorem tendsto_repairedJspUpper_slotFraction_zero {p : NetworkParams} (hp : p.IsPositive) :
    Tendsto (fun ξ : ℝ ↦ repairedJspUpper (p.withSlotFraction ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hR : 0 < p.radius := hp.2.1
  let s₁ : EuclideanSpace ℝ (Fin 2) := 0
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  rw [tendsto_congr' (eventually_of_mem hmem fun _ hξ ↦
    repairedJspUpper_eq_diskCondUpperFun hp s₁ hξ)]
  refine tendsto_diskSample_series_zero hp s₁ (diskCondUpperFun p s₁)
    (fun ξ _ hk ↦ aestronglyMeasurable_diskCondUpperFun p s₁ ξ hk)
    (fun ξ _ hk z ↦ diskCondUpperFun_bounds p s₁ ξ hk z) hmem fun k hk ↦ ?_
  filter_upwards [ae_pos_nearestOfVec_disk hR s₁ (by omega)] with z hd₁
  have hk1 : 1 ≤ k - 1 := by omega
  simp_rw [diskCondUpperFun, dite_eq_left hk]
  exact tendsto_condFadingProbUpper_slotFraction_zero hp hk1 hd₁ _

/-- Left-hand limit of `repairedJspUpper (p.withSlotFraction ·)` as $\xi \to 1^-$ is `0`. -/
theorem tendsto_repairedJspUpper_slotFraction_one {p : NetworkParams} (hp : p.IsPositive) :
    Tendsto (fun ξ : ℝ ↦ repairedJspUpper (p.withSlotFraction ξ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  let s₁ : EuclideanSpace ℝ (Fin 2) := 0
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  rw [tendsto_congr' (eventually_of_mem hmem fun _ hξ ↦
    repairedJspUpper_eq_diskCondUpperFun hp s₁ hξ)]
  refine tendsto_diskSample_series_zero hp s₁ (diskCondUpperFun p s₁)
    (fun ξ _ hk ↦ aestronglyMeasurable_diskCondUpperFun p s₁ ξ hk)
    (fun ξ _ hk z ↦ diskCondUpperFun_bounds p s₁ ξ hk z) hmem fun k hk ↦ ?_
  filter_upwards with z
  have hk1 : 1 ≤ k - 1 := by omega
  simp_rw [diskCondUpperFun, dite_eq_left hk]
  exact tendsto_condFadingProbUpper_slotFraction_one hp hk1 _ _

/-- Continuity of `repairedJspLowerCaseC (p.withSlotFraction ·)` on `(0, 1)` when
`p.IsPositive`. -/
theorem continuousOn_repairedJspLowerCaseC_slotFraction {p : NetworkParams} (hp : p.IsPositive) :
    ContinuousOn (fun ξ : ℝ ↦ repairedJspLowerCaseC (p.withSlotFraction ξ))
      (Set.Ioo (0 : ℝ) 1) := by
  have hR : 0 < p.radius := hp.2.1
  let s₁ : EuclideanSpace ℝ (Fin 2) := 0
  rw [continuousOn_congr (fun _ hξ ↦ repairedJspLowerCaseC_eq_diskCondCaseCFun hp s₁ hξ),
    isOpen_Ioo.continuousOn_iff]
  intro ξ₀ hξ₀
  refine tendsto_diskSample_series_of_pointwise hp s₁ (diskCondCaseCFun p s₁)
    (fun ξ _ hk ↦ aestronglyMeasurable_diskCondCaseCFun p s₁ ξ hk)
    (fun ξ _ hk z ↦ diskCondCaseCFun_bounds p s₁ ξ hk z)
    (Ioo_mem_nhds hξ₀.1 hξ₀.2) (limK := fun k _ ↦ diskCondCaseCFun p s₁ ξ₀ k) fun k hk ↦ ?_
  filter_upwards [ae_pos_nearestOfVec_disk hR s₁ (by omega)] with z hd₁
  have hk1 : 1 ≤ k - 1 := by omega
  simp_rw [diskCondCaseCFun, dite_eq_left hk]
  exact ((continuousOn_condFadingProbCaseC_slotFraction hp hk1 hd₁ ξ₀ hξ₀).continuousAt
    (Ioo_mem_nhds hξ₀.1 hξ₀.2)).tendsto

/-- Right-hand limit of `repairedJspLowerCaseC (p.withSlotFraction ·)` as $\xi \to 0^+$ is `0`. -/
theorem tendsto_repairedJspLowerCaseC_slotFraction_zero {p : NetworkParams} (hp : p.IsPositive) :
    Tendsto (fun ξ : ℝ ↦ repairedJspLowerCaseC (p.withSlotFraction ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hR : 0 < p.radius := hp.2.1
  let s₁ : EuclideanSpace ℝ (Fin 2) := 0
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  rw [tendsto_congr' (eventually_of_mem hmem fun _ hξ ↦
    repairedJspLowerCaseC_eq_diskCondCaseCFun hp s₁ hξ)]
  refine tendsto_diskSample_series_zero hp s₁ (diskCondCaseCFun p s₁)
    (fun ξ _ hk ↦ aestronglyMeasurable_diskCondCaseCFun p s₁ ξ hk)
    (fun ξ _ hk z ↦ diskCondCaseCFun_bounds p s₁ ξ hk z) hmem fun k hk ↦ ?_
  filter_upwards [ae_pos_nearestOfVec_disk hR s₁ (by omega)] with z hd₁
  have hk1 : 1 ≤ k - 1 := by omega
  simp_rw [diskCondCaseCFun, dite_eq_left hk]
  exact tendsto_condFadingProbCaseC_slotFraction_zero hp hk1 hd₁

/-- Left-hand limit of `repairedJspLowerCaseC (p.withSlotFraction ·)` as $\xi \to 1^-$ is `0`. -/
theorem tendsto_repairedJspLowerCaseC_slotFraction_one {p : NetworkParams} (hp : p.IsPositive) :
    Tendsto (fun ξ : ℝ ↦ repairedJspLowerCaseC (p.withSlotFraction ξ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  let s₁ : EuclideanSpace ℝ (Fin 2) := 0
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  rw [tendsto_congr' (eventually_of_mem hmem fun _ hξ ↦
    repairedJspLowerCaseC_eq_diskCondCaseCFun hp s₁ hξ)]
  refine tendsto_diskSample_series_zero hp s₁ (diskCondCaseCFun p s₁)
    (fun ξ _ hk ↦ aestronglyMeasurable_diskCondCaseCFun p s₁ ξ hk)
    (fun ξ _ hk z ↦ diskCondCaseCFun_bounds p s₁ ξ hk z) hmem fun k hk ↦ ?_
  filter_upwards with z
  have hk1 : 1 ≤ k - 1 := by omega
  simp_rw [diskCondCaseCFun, dite_eq_left hk]
  exact tendsto_condFadingProbCaseC_slotFraction_one hp hk1 _

/-- Continuity of the actual planar-network JSP `jointSuccessProb` as a function of the
slot-partitioning factor $\xi$ on `(0, 1)` when `p.IsPositive`. -/
theorem continuousOn_jointSuccessProb_planarNetwork_slotFraction {p : NetworkParams}
    (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun ξ : ℝ ↦
        jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
          (planarNetworkState s₁) (p.withSlotFraction ξ))
      (Set.Ioo (0 : ℝ) 1) := by
  let g : ℝ → (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun ξ k x ↦ if hk : 2 ≤ k then
      condFadingProbActual (p.withSlotFraction ξ) s₁ k (by omega) x
    else 0
  have heq : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
      jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
          (planarNetworkState s₁) (p.withSlotFraction ξ) =
        ∑' k : ℕ, if _ : 2 ≤ k then
          diskPoissonPMF p.lam p.radius k *
            ∫ x, g ξ k x ∂diskSampleMeasure s₁ p.radius k
        else 0 := by
    intro ξ hξ
    rw [jointSuccessProb_planarNetwork_eq_tsum (hp.withSlotFraction hξ.1 hξ.2) s₁]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : 2 ≤ k
    · simp only [dite_eq_left hk, g, NetworkParams.withSlotFraction_lam,
        NetworkParams.withSlotFraction_radius]
    · simp only [dite_eq_right hk]
  rw [continuousOn_congr heq, isOpen_Ioo.continuousOn_iff]
  intro ξ₀ hξ₀
  refine tendsto_diskSample_series_of_pointwise hp s₁ g ?_ ?_ (Ioo_mem_nhds hξ₀.1 hξ₀.2)
    (limK := fun k _ ↦ g ξ₀ k) fun k hk ↦ ?_
  · intro ξ k hk
    have hgk : g ξ k = fun x ↦ condFadingProbActual (p.withSlotFraction ξ) s₁ k (by omega) x :=
      funext fun x ↦ dite_eq_left hk
    rw [hgk]
    exact (measurable_condFadingProbActual (p.withSlotFraction ξ) s₁
      (by omega)).aestronglyMeasurable
  · intro ξ k hk x
    dsimp only [g]
    rw [dite_eq_left hk]
    exact condFadingProbActual_bounds (p.withSlotFraction ξ) s₁ (by omega) x
  · filter_upwards [ae_pos_and_le_diskSampleMeasure hp.2.1 s₁ k] with x hx
    simp_rw [show ∀ ξ, g ξ k x =
        condFadingProbActual (p.withSlotFraction ξ) s₁ k (by omega) x from
      fun ξ ↦ dite_eq_left hk]
    exact (continuousAt_condFadingProbActual_slotFraction hp s₁ hk (fun i ↦ (hx i).1) hξ₀).tendsto

/-- Right-hand limit of the actual planar-network JSP `jointSuccessProb` as $\xi \to 0^+$ is `0`
(by squeeze between `0` and `repairedJspUpper`). -/
theorem tendsto_jointSuccessProb_planarNetwork_slotFraction_zero {p : NetworkParams}
    (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ξ : ℝ ↦
        jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
          (planarNetworkState s₁) (p.withSlotFraction ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_repairedJspUpper_slotFraction_zero hp)
    (Filter.Eventually.of_forall fun _ ↦ by rw [jointSuccessProb_def]; exact measureReal_nonneg) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ξ hξ
  exact (jointSuccessProb_planarNetwork_sandwich (hp.withSlotFraction hξ.1 hξ.2) s₁).2

/-- Left-hand limit of the actual planar-network JSP `jointSuccessProb` as $\xi \to 1^-$ is `0`
(by squeeze between `0` and `repairedJspUpper`). -/
theorem tendsto_jointSuccessProb_planarNetwork_slotFraction_one {p : NetworkParams}
    (hp : p.IsPositive) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun ξ : ℝ ↦
        jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
          (planarNetworkState s₁) (p.withSlotFraction ξ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_repairedJspUpper_slotFraction_one hp)
    (Filter.Eventually.of_forall fun _ ↦ by rw [jointSuccessProb_def]; exact measureReal_nonneg) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ξ hξ
  exact (jointSuccessProb_planarNetwork_sandwich (hp.withSlotFraction hξ.1 hξ.2) s₁).2

/-! ### Existence of Optimal Slot-Partitioning Factor $\xi^* \in (0, 1)$ -/

private lemma exists_isMaxOn_Ioo_of_continuousOn_zero_ends {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioo (0 : ℝ) 1))
    (h0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0))
    (h1 : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 0))
    (hpos : 0 < f (1 / 2)) :
    ∃ ξ_star ∈ Set.Ioo (0 : ℝ) 1, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, f ξ ≤ f ξ_star := by
  let g : ℝ → ℝ := extendFrom (Set.Ioo (0 : ℝ) 1) f
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    continuousOn_Icc_extendFrom_Ioo hcont h0 h1
  have hg_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num⟩
  obtain ⟨ξ_star, hmem_Icc, hmax⟩ := isCompact_Icc.exists_isMaxOn hg_ne hg_cont
  have hg_ext : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, g ξ = f ξ := extendFrom_extends hcont
  have hg0 : g 0 = 0 := eq_lim_at_left_extendFrom_Ioo zero_lt_one h0
  have hg1 : g 1 = 0 := eq_lim_at_right_extendFrom_Ioo zero_lt_one h1
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hhalf_le : g (1 / 2) ≤ g ξ_star := hmax (Ioo_subset_Icc_self hhalf_mem)
  rw [hg_ext (1 / 2) hhalf_mem] at hhalf_le
  have hstar_pos : 0 < g ξ_star := hpos.trans_le hhalf_le
  have hne0 : ξ_star ≠ 0 := by rintro rfl; linarith [hg0]
  have hne1 : ξ_star ≠ 1 := by rintro rfl; linarith [hg1]
  have hstar_Ioo : ξ_star ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hmem_Icc.1 (Ne.symm hne0), lt_of_le_of_ne hmem_Icc.2 hne1⟩
  refine ⟨ξ_star, hstar_Ioo, fun ξ hξ ↦ ?_⟩
  rw [← hg_ext ξ hξ, ← hg_ext ξ_star hstar_Ioo]
  exact hmax (Ioo_subset_Icc_self hξ)

/-- Existence of an optimal slot-partitioning factor $\xi^* \in (0, 1)$ maximizing the repaired
Theorem 1 lower bound `repairedJspLowerCaseB (p.withSlotFraction ·)` over `(0, 1)`. -/
theorem exists_isMaxOn_repairedJspLowerCaseB_Ioo {p : NetworkParams} (hp : p.IsPositive) :
    ∃ ξ_star ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        repairedJspLowerCaseB (p.withSlotFraction ξ) ≤
          repairedJspLowerCaseB (p.withSlotFraction ξ_star) :=
  exists_isMaxOn_Ioo_of_continuousOn_zero_ends
    (continuousOn_repairedJspLowerCaseB_slotFraction hp)
    (tendsto_repairedJspLowerCaseB_slotFraction_zero hp)
    (tendsto_repairedJspLowerCaseB_slotFraction_one hp)
    (repairedJspLowerCaseB_pos (hp.withSlotFraction (by norm_num) (by norm_num)))

/-- Existence of an optimal slot-partitioning factor $\xi^* \in (0, 1)$ maximizing the repaired
Theorem 2 upper bound `repairedJspUpper (p.withSlotFraction ·)` over `(0, 1)`. -/
theorem exists_isMaxOn_repairedJspUpper_Ioo {p : NetworkParams} (hp : p.IsPositive) :
    ∃ ξ_star ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        repairedJspUpper (p.withSlotFraction ξ) ≤
          repairedJspUpper (p.withSlotFraction ξ_star) := by
  have hp_half := hp.withSlotFraction (ξ := 1 / 2) (by norm_num) (by norm_num)
  have hs := repairedJsp_sandwich hp_half
  have hpos : 0 < repairedJspUpper (p.withSlotFraction (1 / 2)) :=
    (repairedJspLowerCaseB_pos hp_half).trans_le (hs.2.1.trans hs.2.2.1)
  exact exists_isMaxOn_Ioo_of_continuousOn_zero_ends
    (continuousOn_repairedJspUpper_slotFraction hp)
    (tendsto_repairedJspUpper_slotFraction_zero hp)
    (tendsto_repairedJspUpper_slotFraction_one hp) hpos

/-- Existence of an optimal slot-partitioning factor $\xi^* \in (0, 1)$ maximizing the repaired
Theorem 3 Case C lower bound `repairedJspLowerCaseC (p.withSlotFraction ·)` over `(0, 1)`. -/
theorem exists_isMaxOn_repairedJspLowerCaseC_Ioo {p : NetworkParams} (hp : p.IsPositive) :
    ∃ ξ_star ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        repairedJspLowerCaseC (p.withSlotFraction ξ) ≤
          repairedJspLowerCaseC (p.withSlotFraction ξ_star) := by
  have hp_half := hp.withSlotFraction (ξ := 1 / 2) (by norm_num) (by norm_num)
  have hs := repairedJsp_sandwich hp_half
  have hpos : 0 < repairedJspLowerCaseC (p.withSlotFraction (1 / 2)) :=
    (repairedJspLowerCaseB_pos hp_half).trans_le hs.2.1
  exact exists_isMaxOn_Ioo_of_continuousOn_zero_ends
    (continuousOn_repairedJspLowerCaseC_slotFraction hp)
    (tendsto_repairedJspLowerCaseC_slotFraction_zero hp)
    (tendsto_repairedJspLowerCaseC_slotFraction_one hp) hpos

/-- Existence of an optimal slot-partitioning factor $\xi^* \in (0, 1)$ maximizing the actual
planar-network JSP `jointSuccessProb` over `(0, 1)`. -/
theorem exists_isMaxOn_jointSuccessProb_planarNetwork_Ioo {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∃ ξ_star ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ) ≤
          jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ_star) := by
  have hp_half := hp.withSlotFraction (ξ := 1 / 2) (by norm_num) (by norm_num)
  have hpos : 0 < jointSuccessProb (planarNetworkMeasure (p.withSlotFraction (1 / 2)) s₁)
      (planarNetworkState s₁) (p.withSlotFraction (1 / 2)) :=
    (repairedJspLowerCaseB_pos hp_half).trans_le
      (jointSuccessProb_planarNetwork_sandwich hp_half s₁).1
  exact exists_isMaxOn_Ioo_of_continuousOn_zero_ends
    (continuousOn_jointSuccessProb_planarNetwork_slotFraction hp s₁)
    (tendsto_jointSuccessProb_planarNetwork_slotFraction_zero hp s₁)
    (tendsto_jointSuccessProb_planarNetwork_slotFraction_one hp s₁) hpos

/-- Main Section V existence theorem (`arXiv:2501.10743v1`, Section V, lines 453–462, and
Conclusion, line 508): for every positive parameter configuration `p` and receiver position `s₁`,
there exists an optimal slot-partitioning factor $\xi^* \in (0, 1)$ that simultaneously maximizes
the JSP lower bound `jointSuccessProbLower` and minimizes both the non-preemptive PAoI upper
bound `paoiNonPreemptiveUpper` and (for every $p_a \in [0, 1]$) the preemptive PAoI upper bound
`paoiPreemptiveUpper` over $(0, 1)$. -/
theorem exists_optimal_slotFraction_planarNetwork {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∃ ξ_star ∈ Set.Ioo (0 : ℝ) 1,
      (∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        jointSuccessProbLower (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ) ≤
          jointSuccessProbLower (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ_star)) ∧
      (∀ pa : ℝ, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        paoiNonPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ_star) pa ≤
          paoiNonPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ) pa) ∧
      (∀ pa : ℝ, 0 ≤ pa → pa ≤ 1 → ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        paoiPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ_star) pa ≤
          paoiPreemptiveUpper (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ) pa) := by
  obtain ⟨ξ_star, hstar, hmax_rep⟩ := exists_isMaxOn_repairedJspLowerCaseB_Ioo hp
  have hmax_jsp : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
      jointSuccessProbLower (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
          (planarNetworkState s₁) (p.withSlotFraction ξ) ≤
        jointSuccessProbLower (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
          (planarNetworkState s₁) (p.withSlotFraction ξ_star) := by
    intro ξ hξ
    rw [jointSuccessProbLower_planarNetwork_eq (hp.withSlotFraction hξ.1 hξ.2) s₁,
      jointSuccessProbLower_planarNetwork_eq (hp.withSlotFraction hstar.1 hstar.2) s₁]
    exact hmax_rep ξ hξ
  refine ⟨ξ_star, hstar, hmax_jsp, ?_, ?_⟩
  · intro pa
    exact (isMinOn_paoiNonPreemptiveUpper_planarNetwork_iff_isMaxOn hp s₁ Subset.rfl hstar pa).mpr
      hmax_jsp
  · intro pa hpa0 hpa1
    exact (isMinOn_paoiPreemptiveUpper_planarNetwork_iff_isMaxOn hp s₁ Subset.rfl hstar hpa0
      hpa1).mpr hmax_jsp

/-- Non-vacuity witness for Section V slot-partitioning optimization: on `defaultNetworkParams`,
there exists $\xi^* \in (0, 1)$ achieving a strictly positive optimal JSP lower bound while
simultaneously minimizing both non-preemptive and preemptive PAoI upper bounds. -/
theorem exists_optimal_slotFraction_defaultNetworkParams (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∃ ξ_star ∈ Set.Ioo (0 : ℝ) 1,
      0 < jointSuccessProbLower (planarNetworkMeasure
          (defaultNetworkParams.withSlotFraction ξ_star) s₁)
        (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ_star) ∧
      (∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        jointSuccessProbLower (planarNetworkMeasure (defaultNetworkParams.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ) ≤
          jointSuccessProbLower (planarNetworkMeasure
              (defaultNetworkParams.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ_star)) ∧
      (∀ pa : ℝ, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        paoiNonPreemptiveUpper (planarNetworkMeasure
            (defaultNetworkParams.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ_star) pa ≤
          paoiNonPreemptiveUpper (planarNetworkMeasure
              (defaultNetworkParams.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ) pa) ∧
      (∀ pa : ℝ, 0 ≤ pa → pa ≤ 1 → ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        paoiPreemptiveUpper (planarNetworkMeasure
            (defaultNetworkParams.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ_star) pa ≤
          paoiPreemptiveUpper (planarNetworkMeasure
              (defaultNetworkParams.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ) pa) := by
  obtain ⟨ξ_star, hstar, hmax, hmin_np, hmin_p⟩ :=
    exists_optimal_slotFraction_planarNetwork defaultNetworkParams_isPositive s₁
  have hp_star := defaultNetworkParams_isPositive.withSlotFraction hstar.1 hstar.2
  have hpos : 0 < jointSuccessProbLower (planarNetworkMeasure
      (defaultNetworkParams.withSlotFraction ξ_star) s₁)
      (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ_star) := by
    rw [jointSuccessProbLower_planarNetwork_eq hp_star s₁]
    exact repairedJspLowerCaseB_pos hp_star
  exact ⟨ξ_star, hstar, hpos, hmax, hmin_np, hmin_p⟩

/-- Actual-JSP Section V existence theorem: for every positive parameter configuration `p` and
receiver position `s₁`, there exists an optimal slot-partitioning factor $\xi^* \in (0, 1)$ that
simultaneously maximizes the actual planar-network JSP `jointSuccessProb` and minimizes both
`paoiNonPreemptive (jointSuccessProb ...)` and (for every $p_a \in [0, 1]$)
`paoiPreemptive (jointSuccessProb ...)` over $(0, 1)$. -/
theorem exists_optimal_actual_slotFraction_planarNetwork {p : NetworkParams} (hp : p.IsPositive)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∃ ξ_star ∈ Set.Ioo (0 : ℝ) 1,
      (∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ) ≤
          jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (p.withSlotFraction ξ_star)) ∧
      (∀ pa : ℝ, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        paoiNonPreemptive
            (jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
              (planarNetworkState s₁) (p.withSlotFraction ξ_star)) pa ≤
          paoiNonPreemptive
            (jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
              (planarNetworkState s₁) (p.withSlotFraction ξ)) pa) ∧
      (∀ pa : ℝ, 0 ≤ pa → pa ≤ 1 → ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        paoiPreemptive
            (jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ_star) s₁)
              (planarNetworkState s₁) (p.withSlotFraction ξ_star)) pa ≤
          paoiPreemptive
            (jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
              (planarNetworkState s₁) (p.withSlotFraction ξ)) pa) := by
  obtain ⟨ξ_star, hstar, hmax⟩ := exists_isMaxOn_jointSuccessProb_planarNetwork_Ioo hp s₁
  have hpos : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
      0 < jointSuccessProb (planarNetworkMeasure (p.withSlotFraction ξ) s₁)
        (planarNetworkState s₁) (p.withSlotFraction ξ) := fun ξ hξ ↦
    (repairedJspLowerCaseB_pos (hp.withSlotFraction hξ.1 hξ.2)).trans_le
      (jointSuccessProb_planarNetwork_sandwich (hp.withSlotFraction hξ.1 hξ.2) s₁).1
  refine ⟨ξ_star, hstar, hmax, ?_, ?_⟩
  · intro pa
    exact (isMinOn_paoiNonPreemptive_iff_isMaxOn hpos hstar pa).mpr hmax
  · intro pa hpa0 hpa1
    exact (isMinOn_paoiPreemptive_iff_isMaxOn hpos hstar hpa0 hpa1).mpr hmax

/-- Non-vacuity witness for actual-JSP Section V slot-partitioning optimization: on
`defaultNetworkParams`, there exists $\xi^* \in (0, 1)$ achieving a strictly positive optimal
actual JSP while simultaneously minimizing both `paoiNonPreemptive` and `paoiPreemptive`. -/
theorem exists_optimal_actual_slotFraction_defaultNetworkParams
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∃ ξ_star ∈ Set.Ioo (0 : ℝ) 1,
      0 < jointSuccessProb (planarNetworkMeasure
          (defaultNetworkParams.withSlotFraction ξ_star) s₁)
        (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ_star) ∧
      (∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        jointSuccessProb (planarNetworkMeasure (defaultNetworkParams.withSlotFraction ξ) s₁)
            (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ) ≤
          jointSuccessProb (planarNetworkMeasure
              (defaultNetworkParams.withSlotFraction ξ_star) s₁)
            (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ_star)) ∧
      (∀ pa : ℝ, ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        paoiNonPreemptive
            (jointSuccessProb (planarNetworkMeasure
                (defaultNetworkParams.withSlotFraction ξ_star) s₁)
              (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ_star)) pa ≤
          paoiNonPreemptive
            (jointSuccessProb (planarNetworkMeasure
                (defaultNetworkParams.withSlotFraction ξ) s₁)
              (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ)) pa) ∧
      (∀ pa : ℝ, 0 ≤ pa → pa ≤ 1 → ∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
        paoiPreemptive
            (jointSuccessProb (planarNetworkMeasure
                (defaultNetworkParams.withSlotFraction ξ_star) s₁)
              (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ_star)) pa ≤
          paoiPreemptive
            (jointSuccessProb (planarNetworkMeasure
                (defaultNetworkParams.withSlotFraction ξ) s₁)
              (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ)) pa) := by
  obtain ⟨ξ_star, hstar, hmax, hmin_np, hmin_p⟩ :=
    exists_optimal_actual_slotFraction_planarNetwork defaultNetworkParams_isPositive s₁
  have hp_star := defaultNetworkParams_isPositive.withSlotFraction hstar.1 hstar.2
  have hpos : 0 < jointSuccessProb (planarNetworkMeasure
      (defaultNetworkParams.withSlotFraction ξ_star) s₁)
      (planarNetworkState s₁) (defaultNetworkParams.withSlotFraction ξ_star) :=
    (repairedJspLowerCaseB_pos hp_star).trans_le
      (jointSuccessProb_planarNetwork_sandwich hp_star s₁).1
  exact ⟨ξ_star, hstar, hpos, hmax, hmin_np, hmin_p⟩

end Papers.arxiv_2501_10743
