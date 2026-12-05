module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh Srivastava,
   and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See Papers/arxiv_2501_13086/README.md. -/

public import Papers.arxiv_2501_13086.Footnote1Coupling
public import Papers.arxiv_2501_13086.PercolationEquivalence

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Equilibrium Truthful Proportion, Jensen Bounds, and 1-Hop Lower Bounds

Section IV of `arXiv:2501.13086v1` (standard Lean axioms only):
`expectedTruthfulProp`, `limitingTruthfulProp`, `forwardExpectedTruthfulProp`, eq. (9) limit
(`tendsto_expectedTruthfulProp_atTop`), Jensen bounds, and regular-graph 1-hop lower bounds
(`div_card_add_one_mul_le_forwardExpectedTruthfulProp`). -/

public section

namespace Papers.arxiv_2501_13086

open Filter Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Nat NNReal Topology

/-! ### 1. Expected Truthful Proportion and Equilibrium Limit -/

section EquilibriumTruthfulProportion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Expected truthful proportion $\mathbb{E}[P_G(t)]$ under `gossipQualityProb`. -/
noncomputable def expectedTruthfulProp (rate p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, gossipQualityProb G rate (misinfoChain p hp0 hp1) i t (some 0)

lemma expectedTruthfulProp_def (rate p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    expectedTruthfulProp G rate p hp0 hp1 t = (Fintype.card V : ℝ)⁻¹ *
      ∑ i : V, gossipQualityProb G rate (misinfoChain p hp0 hp1) i t (some 0) := (rfl)

theorem expectedTruthfulProp_eq_sum_integral (rate p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    expectedTruthfulProp G rate p hp0 hp1 t = (Fintype.card V : ℝ)⁻¹ *
      ∑ i : V, ∫ ω, (if auxPassageTime G i ω ≤ t then p ^ (auxHopCount G i ω) else 0)
        ∂(auxWeightMeasure G rate) := by simp [expectedTruthfulProp_def, gossipQualityProb_some]

/-- Equilibrium truthful proportion $P(G) = \frac{1}{n} \sum_i \mathbb{E}[p^{H(i, n_0)}]$
(`\label{eq:percentage}`, eq. (9)). -/
noncomputable def limitingTruthfulProp (rate p : ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∫ ω, p ^ (auxHopCount G i ω) ∂(auxWeightMeasure G rate)

lemma limitingTruthfulProp_def (rate p : ℝ) :
    limitingTruthfulProp G rate p = (Fintype.card V : ℝ)⁻¹ *
      ∑ i : V, ∫ ω, p ^ (auxHopCount G i ω) ∂(auxWeightMeasure G rate) := (rfl)

/-- Expected truthful proportion at time $t$ under `forwardPoissonMeasure G rate`. -/
noncomputable def forwardExpectedTruthfulProp (rate p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : ℝ≥0) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, forwardQualityProb G rate (misinfoChain p hp0 hp1) i t (some 0)

lemma forwardExpectedTruthfulProp_def (rate p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ≥0) :
    forwardExpectedTruthfulProp G rate p hp0 hp1 t = (Fintype.card V : ℝ)⁻¹ *
      ∑ i : V, forwardQualityProb G rate (misinfoChain p hp0 hp1) i t (some 0) := (rfl)

theorem expectedTruthfulProp_le_limitingTruthfulProp {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    expectedTruthfulProp G rate p hp0 hp1 t ≤ limitingTruthfulProp G rate p := by
  rw [expectedTruthfulProp_eq_sum_integral, limitingTruthfulProp_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ integral_mono ?_
    (integrable_comp_auxHopCount G hrate i (fun m ↦ p ^ m))
    fun ω ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hp0 _]) (by positivity)
  simpa using integrable_condGossipQualityProb G hrate (misinfoChain p hp0 hp1) i t (some 0)

theorem abs_limitingTruthfulProp_sub_expectedTruthfulProp_le [Nonempty V] {rate : ℝ}
    (hrate : 0 < rate) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |limitingTruthfulProp G rate p - expectedTruthfulProp G rate p hp0 hp1 t| ≤
      Real.exp (-(rate / (Fintype.card V : ℝ) * t)) := by
  have := isProbabilityMeasure_auxWeightMeasure G hrate
  have hle := expectedTruthfulProp_le_limitingTruthfulProp G hrate hp0 hp1 t
  rw [abs_of_nonneg (sub_nonneg.mpr hle), limitingTruthfulProp_def,
    expectedTruthfulProp_eq_sum_integral, ← mul_sub, ← Finset.sum_sub_distrib]
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hterm (i : V) : (∫ ω, p ^ (auxHopCount G i ω) ∂(auxWeightMeasure G rate)) -
      (∫ ω, (if auxPassageTime G i ω ≤ t then p ^ (auxHopCount G i ω) else 0)
        ∂(auxWeightMeasure G rate)) ≤ Real.exp (-(rate / (Fintype.card V : ℝ) * t)) := by
    have hmeas : MeasurableSet {ω : AuxEdge G → ℝ | t < auxPassageTime G i ω} :=
      measurableSet_lt measurable_const (measurable_auxPassageTime G i)
    have hint1 := integrable_comp_auxHopCount G hrate i (fun m ↦ p ^ m)
    have hint2 : Integrable (fun ω ↦ if auxPassageTime G i ω ≤ t then p ^ (auxHopCount G i ω)
        else 0) (auxWeightMeasure G rate) := by
      simpa using integrable_condGossipQualityProb G hrate (misinfoChain p hp0 hp1) i t (some 0)
    rw [← integral_sub hint1 hint2]
    refine (integral_mono (hint1.sub hint2) ((integrable_const (1 : ℝ)).indicator hmeas)
      fun ω ↦ by by_cases h : auxPassageTime G i ω ≤ t <;>
        simp [h, not_lt.mpr, not_le.mp, Set.indicator_of_mem, pow_le_one₀ hp0 hp1]).trans ?_
    rw [integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one]
    have hm := (hasLaw_auxEdgeWeight G hrate (AuxEdge.toSource G i)).measureReal_eq
      (p := fun y : ℝ ↦ t < y) measurableSet_Ioi; rw [auxEdgeRate_toSource] at hm
    exact (hm.trans ((measureReal_Ioi_expMeasure (div_pos hrate hcard) t).trans (ite_eq_left ht))) ▸
      measureReal_mono fun ω hω ↦ lt_of_lt_of_le hω (auxPassageTime_le_toSource G i ω)
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne'])

/-- **Equilibrium Convergence (`\label{eq:percentage}`, eq. (9))**:
$\lim_{t \to \infty} \mathbb{E}[P_G(t)] = P(G)$. -/
theorem tendsto_expectedTruthfulProp_atTop [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (expectedTruthfulProp G rate p hp0 hp1) atTop (𝓝 (limitingTruthfulProp G rate p)) := by
  have hc : 0 < rate / (Fintype.card V : ℝ) := div_pos hrate (Nat.cast_pos.mpr Fintype.card_pos)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; rw [Real.norm_eq_abs, abs_sub_comm]
  exact abs_limitingTruthfulProp_sub_expectedTruthfulProp_le G hrate hp0 hp1 ht

end EquilibriumTruthfulProportion

/-! ### 2. Hopcount Expectation and Jensen Lower Bound -/

section HopCountAndJensen

private lemma rpow_mul_one_add_sub_mul_log_le {p : ℝ} (hp : 0 < p) (m x : ℝ) :
    p ^ m * (1 + (x - m) * Real.log p) ≤ p ^ x := by
  have hexp : 1 + (x - m) * Real.log p ≤ p ^ (x - m) := by
    rw [Real.rpow_def_of_pos hp, mul_comm (Real.log p) (x - m)]
    linarith [Real.add_one_le_exp ((x - m) * Real.log p)]
  exact (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hp.le m)).trans_eq
    (by rw [← Real.rpow_add hp, add_sub_cancel])

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Expected hopcount $\mathbb{E}[H(i, n_0)]$ under `auxWeightMeasure G rate`. -/
noncomputable def expectedAuxHopCount (rate : ℝ) (i : V) : ℝ :=
  ∫ ω, (auxHopCount G i ω : ℝ) ∂(auxWeightMeasure G rate)

lemma expectedAuxHopCount_def (rate : ℝ) (i : V) :
    expectedAuxHopCount G rate i = ∫ ω, (auxHopCount G i ω : ℝ) ∂(auxWeightMeasure G rate) := (rfl)

theorem rpow_expectedAuxHopCount_le {rate : ℝ} (hrate : 0 < rate) {p : ℝ} (hp0 : 0 < p) (i : V) :
    p ^ (expectedAuxHopCount G rate i) ≤
      ∫ ω, p ^ (auxHopCount G i ω) ∂(auxWeightMeasure G rate) := by
  have := isProbabilityMeasure_auxWeightMeasure G hrate; let m := expectedAuxHopCount G rate i
  have hint_hop := integrable_comp_auxHopCount G hrate i (fun k ↦ (k : ℝ))
  have hint_mul : Integrable (fun ω ↦ ((auxHopCount G i ω : ℝ) - m) * Real.log p)
      (auxWeightMeasure G rate) := (hint_hop.sub (integrable_const m)).mul_const (Real.log p)
  have hint_lin : Integrable (fun ω ↦ p ^ m * (1 + ((auxHopCount G i ω : ℝ) - m) * Real.log p))
      (auxWeightMeasure G rate) := ((integrable_const 1).add hint_mul).const_mul (p ^ m)
  have heval : ∫ ω, p ^ m * (1 + ((auxHopCount G i ω : ℝ) - m) * Real.log p)
      ∂(auxWeightMeasure G rate) = p ^ m := by
    rw [integral_const_mul, integral_add (integrable_const 1) hint_mul, integral_mul_const,
      integral_sub hint_hop (integrable_const m), integral_const, integral_const]
    simp [m, expectedAuxHopCount_def, Measure.real, measure_univ]
  rw [← heval]; exact integral_mono hint_lin (integrable_comp_auxHopCount G hrate i
    (fun k ↦ p ^ k)) fun ω ↦ (Real.rpow_natCast p (auxHopCount G i ω)) ▸
      rpow_mul_one_add_sub_mul_log_le hp0 m (auxHopCount G i ω : ℝ)

theorem rpow_expectedHopCount_le_limitingTruthfulProp [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ} (hp0 : 0 < p) :
    p ^ ((Fintype.card V : ℝ)⁻¹ * ∑ i : V, expectedAuxHopCount G rate i) ≤
      limitingTruthfulProp G rate p := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let mAvg := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, expectedAuxHopCount G rate i
  have hsum : (Fintype.card V : ℝ)⁻¹ *
      ∑ i : V, p ^ mAvg * (1 + (expectedAuxHopCount G rate i - mAvg) * Real.log p) = p ^ mAvg := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_inv_cancel_left₀ hcard.ne', sub_self, zero_mul, add_zero,
      mul_comm (p ^ mAvg), inv_mul_cancel_left₀ hcard.ne']
  rw [← hsum, limitingTruthfulProp_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (rpow_mul_one_add_sub_mul_log_le hp0
    mAvg (expectedAuxHopCount G rate i)).trans (rpow_expectedAuxHopCount_le G hrate hp0 i))
    (by positivity)

end HopCountAndJensen

/-! ### 3. Regular-Graph Direct 1-Hop Lower Bounds in Auxiliary and Forward Models -/

section RegularDirectOneHopBounds

section OutgoingEdges

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma outgoingInternalEdges_inj (i : V) :
    Function.Injective (fun j : G.neighborFinset i ↦
      AuxEdge.internal ((mem_neighborFinset G i j.1).mp j.2)) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
  Subtype.ext (by simpa [AuxEdge.internal_val] using congrArg (fun e : AuxEdge G ↦ e.val.2) h)

/-- Outgoing internal edges $\{(\mathrm{some}\, i, \mathrm{some}\, j) \mid j \in N_G(i)\}$. -/
def outgoingInternalEdges (i : V) : Finset (AuxEdge G) :=
  (G.neighborFinset i).attach.map ⟨_, outgoingInternalEdges_inj G i⟩

@[simp] lemma card_outgoingInternalEdges (i : V) : (outgoingInternalEdges G i).card = G.degree i :=
  by simp [outgoingInternalEdges]

@[simp] lemma toSource_not_mem_outgoingInternalEdges (i : V) :
    AuxEdge.toSource G i ∉ outgoingInternalEdges G i := by
  simp only [outgoingInternalEdges, Finset.mem_map, Finset.mem_attach, true_and, not_exists]
  exact fun j ↦ AuxEdge.internal_ne_toSource ((mem_neighborFinset G i j.1).mp j.2)

theorem sum_outgoingInternalEdges_auxEdgeRate {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 0 < d) (rate : ℝ) (i : V) :
    ∑ e ∈ outgoingInternalEdges G i, auxEdgeRate G rate e = rate := by
  rw [outgoingInternalEdges, Finset.sum_map]; dsimp only [Function.Embedding.coeFn_mk]
  simp_rw [auxEdgeRate_internal, hreg _, Finset.sum_const, Finset.card_attach,
    card_neighborFinset_eq_degree, hreg i, nsmul_eq_mul,
    mul_div_cancel₀ rate (Nat.cast_ne_zero.mpr hd.ne')]

end OutgoingEdges

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma auxHopCount_eq_one_of_toSource_lt_outgoing (i : V) {ω : AuxEdge G → ℝ}
    (hpos : ∀ e, 0 < ω e)
    (hlt : ∀ e ∈ outgoingInternalEdges G i, ω (AuxEdge.toSource G i) < ω e) :
    auxHopCount G i ω = 1 := by
  rw [auxHopCount_def, auxMinimizingPath_eq_of_unique G i ω (AuxSourcePath.direct G i)
    fun γ _ ↦ ?_, AuxSourcePath.hopLength_direct]
  by_contra hne
  have hlt' : auxSourcePathTime ω (AuxSourcePath.direct G i) < auxSourcePathTime ω γ := by
    rcases γ with ⟨w, ⟨p, hp⟩⟩; cases p with
    | nil => exact False.elim (hne rfl)
    | @cons _ j _ hadj q =>
      rw [auxSourcePathTime_direct, auxSourcePathTime_def, AuxSourcePath.toAuxWalk_def,
        AuxWalk.ofSimpleGraphWalk_cons, auxWalkTime_cons, show (⟨(some i, some j),
          (isAuxEdge_some_some G i j).mpr hadj.symm⟩ : AuxEdge G) = AuxEdge.internal hadj from
          Subtype.ext (AuxEdge.internal_val hadj).symm]
      exact lt_of_lt_of_le (hlt _ (by simp only [outgoingInternalEdges, Finset.mem_map,
        Finset.mem_attach, true_and]; exact ⟨⟨j, (mem_neighborFinset G i j).mpr hadj⟩, rfl⟩))
        (le_add_of_nonneg_right (auxWalkTime_nonneg (fun e ↦ (hpos e).le) _))
  linarith [auxPassageTime_le G i ω (AuxSourcePath.direct G i)]

theorem one_div_card_add_one_le_prob_auxHopCount_eq_one {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 0 < d) {rate : ℝ} (hrate : 0 < rate) (i : V) :
    1 / ((Fintype.card V : ℝ) + 1) ≤
      (auxWeightMeasure G rate).real {ω | auxHopCount G i ω = 1} := by
  have : Nonempty V := ⟨i⟩; have := isProbabilityMeasure_auxWeightMeasure G hrate
  let S : Finset (AuxEdge G) := insert (AuxEdge.toSource G i) (outgoingInternalEdges G i)
  let e₀ : S := ⟨AuxEdge.toSource G i, Finset.mem_insert_self _ _⟩; have : Nonempty S := ⟨e₀⟩
  let W : S → (AuxEdge G → ℝ) → ℝ := fun e ω ↦ ω e.1
  have hr : ∀ e : S, 0 < auxEdgeRate G rate e.1 := fun e ↦ auxEdgeRate_pos G hrate e.1
  have hindep : iIndepFun W (auxWeightMeasure G rate) :=
    (iIndepFun_auxEdgeWeight G hrate).precomp Subtype.val_injective
  have hlaw : ∀ e : S, HasLaw (W e) (expMeasure (auxEdgeRate G rate e.1))
      (auxWeightMeasure G rate) := fun e ↦ hasLaw_auxEdgeWeight G hrate e.1
  have hratio : auxEdgeRate G rate e₀.1 / ∑ e : S, auxEdgeRate G rate e.1 =
      1 / ((Fintype.card V : ℝ) + 1) := by
    rw [Finset.sum_coe_sort S (fun e ↦ auxEdgeRate G rate e), Finset.sum_insert
      (toSource_not_mem_outgoingInternalEdges G i), auxEdgeRate_toSource,
      sum_outgoingInternalEdges_auxEdgeRate G hreg hd rate i]
    field_simp [hrate.ne', (Nat.cast_ne_zero.mpr Fintype.card_pos.ne' : (Fintype.card V : ℝ) ≠ 0)]
    ring
  rw [← hratio, ← measureReal_expArgmin_eq hr hindep hlaw e₀]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_expArgmin_eq_iff hr hindep hlaw e₀,
    ae_forall_pos_auxWeightMeasure G hrate] with ω heq hpos hmin
  exact auxHopCount_eq_one_of_toSource_lt_outgoing G i hpos fun e he ↦
    (heq.mp hmin) ⟨e, Finset.mem_insert_of_mem he⟩ fun h ↦ by
      have hv : e = AuxEdge.toSource G i := congrArg Subtype.val h
      exact toSource_not_mem_outgoingInternalEdges G i (hv ▸ he)

theorem div_card_add_one_le_limitingTruthfulProp [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ} (hp0 : 0 ≤ p) : p / ((Fintype.card V : ℝ) + 1) ≤ limitingTruthfulProp G rate p := by
  have := isProbabilityMeasure_auxWeightMeasure G hrate
  have hnode (i : V) : p / ((Fintype.card V : ℝ) + 1) ≤
      ∫ ω, p ^ (auxHopCount G i ω) ∂(auxWeightMeasure G rate) := by
    have hmeas1 := measurable_auxHopCount G i (MeasurableSingletonClass.measurableSet_singleton 1)
    have hle_int := integral_mono ((integrable_const p).indicator hmeas1)
      (integrable_comp_auxHopCount G hrate i (fun m ↦ p ^ m)) fun ω ↦ by
        by_cases h1 : auxHopCount G i ω = 1 <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, pow_nonneg hp0]
    rw [integral_indicator_const p hmeas1, smul_eq_mul, mul_comm] at hle_int
    exact ((mul_le_mul_of_nonneg_left (one_div_card_add_one_le_prob_auxHopCount_eq_one G hreg hd
      hrate i) hp0).trans hle_int).trans_eq' (by ring)
  rw [limitingTruthfulProp_def]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hnode i) (by positivity)).trans_eq'
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')])

omit [Fintype V] [DecidableRel G.Adj] in
private lemma freshStep_apply_of_target_ne (st : V → FreshNodeState) :
    ∀ (ev : ℝ≥0 × FwdEdge G) {i : V}, ev.2.val.2 ≠ some i → freshStep G st ev i = st i
  | ⟨τ, e⟩, i, hne => fwdEdge_cases G (P := fun e ↦ e.val.2 ≠ some i → freshStep G st (τ, e) i =
      st i) (fun v hv ↦ by
    rw [FwdEdge.fromSource_val, ne_eq, Option.some.injEq] at hv; rw [freshStep_fromSource]
    split_ifs <;> simp [Function.update_of_ne (Ne.symm hv)]) (fun u v h hv ↦ by
    rw [FwdEdge.internal_val, ne_eq, Option.some.injEq] at hv; rw [freshStep_internal]
    split_ifs <;> simp [Function.update_of_ne (Ne.symm hv)]) e hne

omit [Fintype V] [DecidableRel G.Adj] in
private lemma freshRun_ofFn_last_fromSource :
    ∀ {m : ℕ} (i : V) (es : Fin m → FwdEdge G) (j₀ : Fin m),
      es j₀ = FwdEdge.fromSource G i → (∀ j : Fin m, j₀ < j → (es j).val.2 ≠ some i) →
      freshRun G (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es j)) freshInit i =
        (((j₀.1 : ℝ) + 1), 1)
  | 0, _, _, j₀, _, _ => Fin.elim0 j₀
  | m + 1, i, es, j₀, hes₀, hlast => by
    rw [List.ofFn_succ', List.concat_eq_append, freshRun_append, freshRun_cons, freshRun_nil]
    cases j₀ using Fin.lastCases with
    | last =>
      have hpre := freshRun_ts_le_max G (List.ofFn fun j : Fin m ↦ (((j.castSucc.1 : ℝ≥0) + 1),
        es j.castSucc)) freshInit (m : ℝ) (fun _ ↦ Nat.cast_nonneg _) (fun ev hev ↦ by
          rcases List.mem_ofFn.mp hev with ⟨k, rfl⟩
          simpa using (by exact_mod_cast k.isLt : (k.1 : ℝ) + 1 ≤ (m : ℝ))) i
      rw [hes₀, freshStep_fromSource]; split_ifs with hlt
      · rw [Function.update_self]; simp
      · exact absurd (by simpa [Fin.val_last] using lt_of_le_of_lt hpre (lt_add_one (m : ℝ))) hlt
    | cast j₀ =>
      rw [freshStep_apply_of_target_ne G _ _ (hlast (Fin.last m) (Fin.castSucc_lt_last j₀))]
      simpa only [Fin.val_castSucc] using freshRun_ofFn_last_fromSource i (fun j ↦ es j.castSucc)
        j₀ hes₀ fun j hj ↦ hlast j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)

private def fwdIncomingEdges (i : V) : Finset (FwdEdge G) :=
  Finset.univ.filter fun e ↦ e.val.2 = some i

private lemma sum_fwdIncomingEdges_rate [Nonempty V] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 0 < d) (rate : ℝ) (i : V) :
    ∑ e ∈ fwdIncomingEdges G i, fwdEdgeRate G rate e =
      ((Fintype.card V : ℝ) + 1) / (Fintype.card V : ℝ) * rate := by
  let f : Unit ⊕ G.neighborFinset i → FwdEdge G := Sum.elim (fun _ ↦ FwdEdge.fromSource G i)
    fun u ↦ FwdEdge.internal ((mem_neighborFinset G i u.1).mp u.2).symm
  trans ∑ x : Unit ⊕ G.neighborFinset i, fwdEdgeRate G rate (f x)
  · refine (Finset.sum_bij (fun x _ ↦ f x) (fun x _ ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
    · rcases x with ⟨⟩ | u <;> simp [f, fwdIncomingEdges, FwdEdge.fromSource_val,
        FwdEdge.internal_val]
    · rcases x₁ with ⟨⟩ | u₁ <;> rcases x₂ with ⟨⟩ | u₂ <;> first
        | rfl | exact False.elim (FwdEdge.fromSource_ne_internal _ h)
        | exact False.elim (FwdEdge.fromSource_ne_internal _ h.symm)
        | exact congrArg Sum.inr (Subtype.ext (by
            simpa [f, FwdEdge.internal_val] using congrArg (fun e : FwdEdge G ↦ e.val.1) h))
    · simp only [fwdIncomingEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine fwdEdge_cases G (P := fun e ↦ e.val.2 = some i → ∃ x, ∃ (_ : x ∈ Finset.univ),
        f x = e) (fun v hv ↦ by
        have hvi : v = i := (by simpa [FwdEdge.fromSource_val] using hv)
        subst v; exact ⟨Sum.inl (), Finset.mem_univ _, rfl⟩) (fun u v h hv ↦ by
        have hvi : v = i := (by simpa [FwdEdge.internal_val] using hv)
        subst v; exact ⟨Sum.inr ⟨u, (mem_neighborFinset G i u).mpr h.symm⟩, Finset.mem_univ _,
          rfl⟩) e he
  · rw [Fintype.sum_sum_type, Fintype.sum_unique]; dsimp only [f]
    rw [Sum.elim_inl, fwdEdgeRate_fromSource]
    simp_rw [Sum.elim_inr, fwdEdgeRate_internal, hreg _, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, card_neighborFinset_eq_degree, hreg i, nsmul_eq_mul,
      mul_div_cancel₀ rate (Nat.cast_ne_zero.mpr hd.ne')]
    field_simp [(Nat.cast_ne_zero.mpr Fintype.card_pos.ne' : (Fintype.card V : ℝ) ≠ 0)]; ring

private lemma prod_fin_ite_lt (m : ℕ) (j₀ : Fin m) (a q : ℝ) :
    (∏ j : Fin m, if j = j₀ then a else if j₀ < j then q else 1) = a * q ^ (m - 1 - j₀.1) := by
  induction m with | zero => exact Fin.elim0 j₀ | succ m ih => cases j₀ using Fin.lastCases with
    | last => rw [Fin.prod_univ_castSucc, ite_eq_left rfl, Finset.prod_eq_one fun j _ ↦ by
        rw [ite_eq_right (Fin.castSucc_lt_last j).ne,
          ite_eq_right (not_lt.mpr (Fin.castSucc_lt_last j).le)]]; simp
    | cast j₀ =>
      rw [Fin.prod_univ_castSucc, ite_eq_right (Fin.castSucc_lt_last j₀).ne',
        ite_eq_left (Fin.castSucc_lt_last j₀), show (∏ j : Fin m, if j.castSucc = j₀.castSucc then
          a else if j₀.castSucc < j.castSucc then q else 1) = ∏ j : Fin m, if j = j₀ then a else
          if j₀ < j then q else 1 from Finset.prod_congr rfl fun j _ ↦ by simp only
            [Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff], ih j₀, mul_assoc, ← pow_succ]
      congr 2; simp only [Fin.val_castSucc]; omega

private lemma geom_fin_sum_eq (m : ℕ) (q : ℝ) :
    (1 - q) * ∑ j₀ : Fin m, q ^ (m - 1 - j₀.1) = 1 - q ^ m := by
  induction m with | zero => simp | succ m ih =>
    rw [Fin.sum_univ_succ]; simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, Fin.val_succ,
      show (∑ x : Fin m, q ^ (m - (x.1 + 1))) = ∑ x : Fin m, q ^ (m - 1 - x.1) from
        Finset.sum_congr rfl fun x _ ↦ congrArg (q ^ ·) (by omega)]; rw [mul_add, ih]; ring

private lemma forwardDiscreteQualityCoeff_misinfo_ge [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : V) (m : ℕ) :
    (p / ((Fintype.card V : ℝ) + 1)) * (1 - (1 - (((Fintype.card V : ℝ) + 1) /
        (Fintype.card V : ℝ) * rate) / fwdTotalRate G rate) ^ m) ≤
      forwardDiscreteQualityCoeff G rate (misinfoChain p hp0 hp1) i (some 0) m := by
  let R := fwdTotalRate G rate; have hR_pos : 0 < R := fwdTotalRate_pos G hrate
  let r_in := ((Fintype.card V : ℝ) + 1) / (Fintype.card V : ℝ) * rate
  let q := 1 - r_in / R; let w : FwdEdge G → ℝ := fun e ↦ fwdEdgeRate G rate e / R
  have hw_sum : ∑ e : FwdEdge G, w e = 1 := by
    simp only [w, ← Finset.sum_div, ← fwdTotalRate_def]; exact div_self hR_pos.ne'
  have hsum_out : ∑ e ∈ Finset.univ \ fwdIncomingEdges G i, w e = q := by
    have hs := Finset.sum_sdiff (Finset.subset_univ (fwdIncomingEdges G i)) (f := w)
    rw [show ∑ e ∈ fwdIncomingEdges G i, w e = r_in / R from by
      simp only [w, r_in, ← Finset.sum_div, sum_fwdIncomingEdges_rate G hreg hd rate i],
      hw_sum] at hs; linarith
  let lastSrc (es : Fin m → FwdEdge G) (j₀ : Fin m) : Prop :=
    es j₀ = FwdEdge.fromSource G i ∧ ∀ j : Fin m, j₀ < j → (es j).val.2 ≠ some i
  let f (j₀ j : Fin m) (e : FwdEdge G) : ℝ := if j = j₀ then
    (if e = FwdEdge.fromSource G i then w e else 0) else
    if j₀ < j then (if e ∉ fwdIncomingEdges G i then w e else 0) else w e
  have hind_eval (j₀ es) :
      (∏ j : Fin m, f j₀ j (es j)) = if lastSrc es j₀ then ∏ j : Fin m, w (es j) else 0 := by
    dsimp only [f]; by_cases h : lastSrc es j₀
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp_all [lastSrc, fwdIncomingEdges]
    · rw [ite_eq_right h]; by_cases hs : es j₀ = FwdEdge.fromSource G i
      · obtain ⟨j, hj⟩ := not_forall.mp fun hf ↦ h ⟨hs, hf⟩; rw [not_imp, not_not] at hj
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by
          rw [ite_eq_right hj.1.ne', ite_eq_left hj.1, ite_eq_right]; simp [fwdIncomingEdges, hj.2])
      · exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [ite_eq_left rfl, ite_eq_right hs])
  have hind_prod (j₀ : Fin m) : ∑ es : Fin m → FwdEdge G, (∏ j, f j₀ j (es j)) =
      (rate / (Fintype.card V : ℝ) / R) * q ^ (m - 1 - j₀.1) := by
    rw [← Fintype.prod_sum (f j₀)]
    have hfac (j : Fin m) : ∑ e : FwdEdge G, f j₀ j e =
        if j = j₀ then rate / (Fintype.card V : ℝ) / R else if j₀ < j then q else 1 := by
      dsimp only [f]; split_ifs <;> [simp [w, fwdEdgeRate_fromSource];
        (rw [← Finset.sum_filter]; convert hsum_out using 2; ext e; simp); exact hw_sum]
    simp_rw [hfac]; exact prod_fin_ite_lt m j₀ _ q
  have hpoint (es : Fin m → FwdEdge G) : (∑ j₀ : Fin m, ∏ j, f j₀ j (es j)) * p ≤
      (∏ j, w (es j)) * ((freshQualityStatePMF G (misinfoChain p hp0 hp1)
        (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es j))).map (· i) (some 0)).toReal := by
    by_cases hex : ∃ j₀ : Fin m, lastSrc es j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      have huniq : ∀ j₁ ≠ j₀, ¬ lastSrc es j₁ := fun j₁ hne h₁ ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hlt <;>
          [exact h₁.2 j₀ hlt (hj₀.1 ▸ by simp [FwdEdge.fromSource_val]);
           exact hj₀.2 j₁ hlt (h₁.1 ▸ by simp [FwdEdge.fromSource_val])]
      rw [Finset.sum_eq_single j₀ (fun j₁ _ hne ↦ by rw [hind_eval, ite_eq_right (huniq j₁ hne)])
          (fun h ↦ absurd (Finset.mem_univ j₀) h), hind_eval, ite_eq_left hj₀,
        freshQualityStatePMF_marginal_apply_some, freshRun_ofFn_last_fromSource G i es j₀ hj₀.1
        hj₀.2, ite_eq_left (by positivity : (0 : ℝ) < (j₀.1 : ℝ) + 1),
        misinfoChain_qualityDist_true, pow_one, ENNReal.toReal_ofReal hp0]
    · rw [Finset.sum_eq_zero fun j₀ _ ↦ by rw [hind_eval, ite_eq_right (fun h ↦ hex ⟨j₀, h⟩)],
        zero_mul]; exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ div_nonneg
          (fwdEdgeRate_pos G hrate _).le hR_pos.le) ENNReal.toReal_nonneg
  have hsum_ineq := Finset.sum_le_sum fun es (_ : es ∈ Finset.univ) ↦ hpoint es
  rw [← Finset.sum_mul, Finset.sum_comm] at hsum_ineq; simp_rw [hind_prod] at hsum_ineq
  rw [← Finset.mul_sum, show rate / (Fintype.card V : ℝ) / R = (1 / ((Fintype.card V : ℝ) + 1)) *
      (1 - q) from by dsimp [q, r_in]; field_simp [(Nat.cast_ne_zero.mpr Fintype.card_pos.ne' :
        (Fintype.card V : ℝ) ≠ 0), hR_pos.ne']; ring,
    mul_assoc (1 / ((Fintype.card V : ℝ) + 1)), geom_fin_sum_eq m q,
    show (1 / ((Fintype.card V : ℝ) + 1)) * (1 - q ^ m) * p =
      (p / ((Fintype.card V : ℝ) + 1)) * (1 - q ^ m) by ring] at hsum_ineq
  rw [forwardDiscreteQualityCoeff_def, discreteJumpCoeff_def]; simp_rw [← fwdTotalRate_def]
  exact hsum_ineq

/-- **Direct Theorem-1-Free Forward Gossip 1-Hop Lower Bound**:
$\frac{p}{n + 1}(1 - e^{-\frac{n + 1}{n}\lambda t}) \le
\mathrm{forwardExpectedTruthfulProp}\, G\, \mathrm{rate}\, p\, hp_0\, hp_1\, t$. -/
theorem div_card_add_one_mul_le_forwardExpectedTruthfulProp [Nonempty V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {rate : ℝ} (hrate : 0 < rate)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ≥0) :
    (p / ((Fintype.card V : ℝ) + 1)) *
        (1 - Real.exp (-(((Fintype.card V : ℝ) + 1) / (Fintype.card V : ℝ) * rate * (t : ℝ)))) ≤
      forwardExpectedTruthfulProp G rate p hp0 hp1 t := by
  let R := fwdTotalRate G rate; have hR_pos : 0 < R := fwdTotalRate_pos G hrate
  let r_in := ((Fintype.card V : ℝ) + 1) / (Fintype.card V : ℝ) * rate
  let q := 1 - r_in / R; let x := R * (t : ℝ); let c := p / ((Fintype.card V : ℝ) + 1)
  have hexp_sum (y : ℝ) : (∑' m : ℕ, y ^ m / (m ! : ℝ)) = Real.exp y := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp y).tsum_eq
  have hnode (i : V) : c * (1 - Real.exp (-(r_in * (t : ℝ)))) ≤
      forwardQualityProb G rate (misinfoChain p hp0 hp1) i t (some 0) := by
    rw [forwardQualityProb_eq_tsum_poisson G hrate (misinfoChain p hp0 hp1) i t (some 0)]
    have hcoeff_bd (m : ℕ) :
        |forwardDiscreteQualityCoeff G rate (misinfoChain p hp0 hp1) i (some 0) m| ≤ 1 := by
      rw [forwardDiscreteQualityCoeff_def]; have : Nonempty (FwdEdge G) := ⟨FwdEdge.fromSource G i⟩
      exact discreteJumpCoeff_abs_le (fwdEdgeRate G rate) (fwdEdgeRate_pos G hrate) _ 1 (fun _ ↦
        (abs_of_nonneg ENNReal.toReal_nonneg).trans_le ((ENNReal.toReal_mono ENNReal.one_ne_top
          (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one)) m
    have hsumm_rhs : Summable fun m : ℕ ↦ Real.exp (-x) * (x ^ m / (m ! : ℝ)) *
        forwardDiscreteQualityCoeff G rate (misinfoChain p hp0 hp1) i (some 0) m :=
      Summable.of_norm_bounded (g := fun m ↦ Real.exp (-x) * (x ^ m / (m ! : ℝ)))
        ((Real.summable_pow_div_factorial x).mul_left _) fun m ↦ by
          have hnn : 0 ≤ Real.exp (-x) * (x ^ m / (m ! : ℝ)) := by dsimp [x]; positivity
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact (mul_le_mul_of_nonneg_left (hcoeff_bd m) hnn).trans_eq (mul_one _)
    let f1 : ℕ → ℝ := fun m ↦ (c * Real.exp (-x)) * (x ^ m / (m ! : ℝ))
    let f2 : ℕ → ℝ := fun m ↦ (c * Real.exp (-x)) * ((q * x) ^ m / (m ! : ℝ))
    have hf1 := (Real.summable_pow_div_factorial x).mul_left (c * Real.exp (-x))
    have hf2 := (Real.summable_pow_div_factorial (q * x)).mul_left (c * Real.exp (-x))
    have htsum_eval : ∑' m : ℕ, (f1 m - f2 m) = c * (1 - Real.exp (-(r_in * (t : ℝ)))) := by
      rw [hf1.tsum_sub hf2, tsum_mul_left, tsum_mul_left, hexp_sum x, hexp_sum (q * x),
        mul_assoc c, mul_assoc c, ← mul_sub, show Real.exp (-x) * Real.exp x = 1 from by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero], show Real.exp (-x) *
          Real.exp (q * x) = Real.exp (-(r_in * (t : ℝ))) from by
            rw [← Real.exp_add]; congr 1; dsimp [q, x]; field_simp [hR_pos.ne']; ring]
    refine htsum_eval ▸ (hf1.sub hf2).tsum_le_tsum (fun m ↦ ?_) hsumm_rhs
    rw [show f1 m - f2 m = Real.exp (-x) * (x ^ m / (m ! : ℝ)) * (c * (1 - q ^ m)) by
      dsimp [f1, f2, x]; rw [mul_pow, mul_pow]; ring]
    exact mul_le_mul_of_nonneg_left (forwardDiscreteQualityCoeff_misinfo_ge G hreg hd hrate hp0 hp1
      i m) (by dsimp [x]; positivity)
  rw [forwardExpectedTruthfulProp_def]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hnode i) (by positivity)).trans_eq'
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')])

end RegularDirectOneHopBounds

end Papers.arxiv_2501_13086
