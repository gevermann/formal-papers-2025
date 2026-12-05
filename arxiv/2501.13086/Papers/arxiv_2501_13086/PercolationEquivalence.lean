module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2501_13086.ForwardShiftCoupling

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.CDF
import TauCeti.Probability.PointProcess.Poisson.Finite

/-!
# First-Passage Percolation Equivalence for Age of Information and Quality Formulas

This module completes the continuous-time distributional AoI equivalence (`\label{thm:aoi}`,
equation (4)) between the genuine forward Poisson gossip process `forwardAgeProcess` and
$\min\{T(i, n_0), t\}$ under `auxWeightMeasure G rate`, proves measurability and integrability of
`auxHopCount`, and develops the FPP quality-of-information formula (`condGossipQualityProb`,
`gossipQualityProb`) from Section II-B (`\label{thm:general}`, equation (3)) together with the
sound `none` and `idChain` equivalences:

1. **Continuous AoI process & Theorem 2 (`hasLaw_forwardAgeProcess`)**:
   - `freshestPacketTimestamp`, `continuousAgeProcess`, `continuousAgeProcess_eq_min`,
     `measurable_continuousAgeProcess`, `hasLaw_continuousAgeProcess`.
   - `hasLaw_forwardAgeProcess`: exact distributional equality
     `(forwardPoissonMeasure G rate).map (forwardAgeProcess G i t) =
      (auxWeightMeasure G rate).map (fun ω ↦ min (auxPassageTime G i ω) (t : ℝ))`.
2. **Measurability & integrability of `auxHopCount`**:
   - `measurable_auxHopCount`, `measurable_comp_auxHopCount`, `integrable_comp_auxHopCount`.
3. **Quality-of-information FPP formula & valid `none` / `idChain` branches**:
   - `condGossipQualityProb`, `gossipQualityProb`, `sum_gossipQualityProb_eq_one`,
     `gossipQualityProb_none`, `gossipQualityProb_some`, `gossipQualityProb_idChain_zero`.
   - `forwardQualityProb_none_eq_gossipQualityProb_none`,
     `forwardQualityProb_idChain_eq_gossipQualityProb`.

## Main declarations

* `Papers.arxiv_2501_13086.freshestPacketTimestamp`
* `Papers.arxiv_2501_13086.continuousAgeProcess`
* `Papers.arxiv_2501_13086.continuousAgeProcess_eq_min`
* `Papers.arxiv_2501_13086.hasLaw_continuousAgeProcess`
* `Papers.arxiv_2501_13086.hasLaw_forwardAgeProcess`
* `Papers.arxiv_2501_13086.hasLaw_forwardAgeProcess_continuousAgeProcess`
* `Papers.arxiv_2501_13086.measurable_auxHopCount`
* `Papers.arxiv_2501_13086.measurable_comp_auxHopCount`
* `Papers.arxiv_2501_13086.integrable_comp_auxHopCount`
* `Papers.arxiv_2501_13086.condGossipQualityProb`
* `Papers.arxiv_2501_13086.gossipQualityProb`
* `Papers.arxiv_2501_13086.gossipQualityProb_none`
* `Papers.arxiv_2501_13086.gossipQualityProb_some`
* `Papers.arxiv_2501_13086.forwardQualityProb_none_eq_gossipQualityProb_none`
* `Papers.arxiv_2501_13086.forwardQualityProb_idChain_eq_gossipQualityProb`

## Source correspondence

* Section III, `\label{thm:aoi}` (equation (4), lines 151--183):
  `freshestPacketTimestamp`, `continuousAgeProcess`, `continuousAgeProcess_eq_min`,
  `hasLaw_continuousAgeProcess`, `hasLaw_forwardAgeProcess`.
* Section II-B, `\label{thm:general}` (equation (3), lines 124--146):
  `condGossipQualityProb`, `gossipQualityProb`, `gossipQualityProb_none`, `gossipQualityProb_some`,
  `forwardQualityProb_none_eq_gossipQualityProb_none`.

## Formalization notes

Under a finite source update rate ($\lambda_e < \infty$ in Section II-A, line 108), Theorem 1
fails in general on the `some s` branch for non-absorbing quality chains
`M` (`Theorem1K2Finite.lean`: `not_thm_general_finiteRate` and
`not_thm_general_finiteRate_zeroStep`). Under the Section III fresh-timestamp limit
($\lambda_e = \infty$, lines 153--185), the `none` branch and `QualityChain.idChain` equivalence
hold and are proved here (`forwardQualityProb_none_eq_gossipQualityProb_none`,
`forwardQualityProb_idChain_eq_gossipQualityProb`), while the `some s` branch still fails for
general graphs and non-trivial Markov chains (`Theorem1FreshRefutation.lean`).
-/

public section

namespace Papers.arxiv_2501_13086

open Filter Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Nat Topology

/-! ### 1. Continuous AoI Process and Theorem 2 (`hasLaw_forwardAgeProcess`) -/

section ContinuousAgeAndTheorem2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The exact generation timestamp $N_i(t) := \max(0, t - T(i, n_0))$ on the auxiliary weight
space. -/
def freshestPacketTimestamp (i : V) (t : ℝ) (ω : AuxEdge G → ℝ) : ℝ :=
  max 0 (t - auxPassageTime G i ω)

lemma freshestPacketTimestamp_def (i : V) (t : ℝ) (ω : AuxEdge G → ℝ) :
    freshestPacketTimestamp G i t ω = max 0 (t - auxPassageTime G i ω) := (rfl)

/-- The continuous AoI process $\tilde{X}_i(t) := t - N_i(t)$ on the auxiliary weight space. -/
def continuousAgeProcess (i : V) (t : ℝ) (ω : AuxEdge G → ℝ) : ℝ :=
  t - freshestPacketTimestamp G i t ω

lemma continuousAgeProcess_def (i : V) (t : ℝ) (ω : AuxEdge G → ℝ) :
    continuousAgeProcess G i t ω = t - freshestPacketTimestamp G i t ω := (rfl)

/-- Pointwise identity $\tilde{X}_i(t) = \min\{T(i, n_0), t\}$ (`\label{thm:aoi}`, eq. (4)). -/
@[simp, grind =]
theorem continuousAgeProcess_eq_min (i : V) (t : ℝ) (ω : AuxEdge G → ℝ) :
    continuousAgeProcess G i t ω = min (auxPassageTime G i ω) t := by
  rw [continuousAgeProcess_def, freshestPacketTimestamp_def]
  rcases le_total (auxPassageTime G i ω) t with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), min_eq_left h]
    ring
  · rw [max_eq_left (sub_nonpos.mpr h), min_eq_right h, sub_zero]

theorem measurable_continuousAgeProcess (i : V) (t : ℝ) :
    Measurable (continuousAgeProcess G i t) := by
  have h : continuousAgeProcess G i t = fun ω ↦ min (auxPassageTime G i ω) t :=
    funext (continuousAgeProcess_eq_min G i t)
  rw [h]
  exact (measurable_auxPassageTime G i).min measurable_const

theorem hasLaw_continuousAgeProcess (rate : ℝ) (i : V) (t : ℝ) :
    HasLaw (continuousAgeProcess G i t)
      ((auxWeightMeasure G rate).map fun ω ↦ min (auxPassageTime G i ω) t)
      (auxWeightMeasure G rate) := by
  refine ⟨(measurable_continuousAgeProcess G i t).aemeasurable, ?_⟩
  congr 1
  ext ω
  exact continuousAgeProcess_eq_min G i t ω

private lemma measurable_measure_add_local {X : Type*} [MeasurableSpace X] :
    Measurable fun p : Measure X × Measure X ↦ p.1 + p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hfun : (fun p : Measure X × Measure X ↦ (p.1 + p.2) s) =
      fun p ↦ p.1 s + p.2 s := funext fun p ↦ by simp
  rw [hfun]
  exact ((Measure.measurable_coe hs).comp measurable_fst).add
    ((Measure.measurable_coe hs).comp measurable_snd)

private lemma forward_gt_timestamp_prob_eq_one_sub_fwdCutSurvProb [Nonempty V]
    {rate : ℝ} (hrate : 0 < rate) (i : V) {u b t : ℝ≥0}
    (hu : 0 < u) (hb : 0 < b) (ht : u + b = t) :
    (forwardPoissonMeasure G rate).real {η | (u : ℝ) < forwardFreshestTimestamp G i t η} =
      1 - fwdCutSurvProb G rate {i} b := by
  let r := fwdEdgeRate G rate
  have hr : ∀ e, 0 < r e := fwdEdgeRate_pos G hrate
  have : Nonempty (FwdEdge G) := ⟨FwdEdge.fromSource G (Classical.arbitrary V)⟩
  let f_obs : (FwdEdge G → Measure ℝ≥0) → ℝ := fun η ↦
    if (u : ℝ) < (freshRun G (orderedChannelEventsOn 0 t η) freshInit i).1 then 1 else 0
  have hf_meas : Measurable f_obs := by
    have hset : MeasurableSet
        {η : FwdEdge G → Measure ℝ≥0 |
          (u : ℝ) < (freshRun G (orderedChannelEventsOn 0 t η) freshInit i).1} := by
      have heq :
          {η : FwdEdge G → Measure ℝ≥0 |
            (u : ℝ) < (freshRun G (orderedChannelEventsOn 0 t η) freshInit i).1} =
            {η | (u : ℝ) < (freshRun G (orderedTimedEventsOn G 0 t η) freshInit i).1} := by
        ext η; simp [orderedChannelEventsOn_fwdEdge_eq]
      rw [heq]
      exact measurableSet_lt measurable_const (measurable_freshRun_orderedTimedEventsOn G 0 t i).1
    have hfun : f_obs = Set.indicator {η | (u : ℝ) <
        (freshRun G (orderedChannelEventsOn 0 t η) freshInit i).1} 1 := by
      ext η; simp [f_obs, Set.indicator_apply]
    rw [hfun]
    exact measurable_const.indicator hset
  have hlhs_int :
      (forwardPoissonMeasure G rate).real {η | (u : ℝ) < forwardFreshestTimestamp G i t η} =
        ∫ η, f_obs (fun e ↦ (η e).restrict (Ioc 0 t)) ∂(poissonPiMeasure r) := by
    have hmeas_lhs : MeasurableSet
        {η : FwdEdge G → Measure ℝ≥0 | (u : ℝ) < forwardFreshestTimestamp G i t η} :=
      measurableSet_lt measurable_const (measurable_forwardFreshestTimestamp G i t)
    rw [forwardPoissonMeasure_eq_poissonPiMeasure, ← integral_indicator_one hmeas_lhs]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, f_obs,
      forwardFreshestTimestamp_def, orderedTimedEvents_def]
    rw [← orderedChannelEventsOn_fwdEdge_eq, orderedChannelEventsOn_restrict_Ioc]
  have hid := identDistrib_split_unifChannelMeasure r hr hu hb ht
  have hid_int := (hid.comp hf_meas).integral_eq
  simp only [Function.comp_def] at hid_int
  rw [hlhs_int, hid_int]
  let P_inf : Measure (ℕ → ℝ≥0 × FwdEdge G) := Measure.infinitePi fun _ ↦ unifSpaceMeasure r hr
  let Φ : ℕ × (ℕ → ℝ≥0 × FwdEdge G) → Measure (ℝ≥0 × FwdEdge G) :=
    fun mp ↦ ∑ j ∈ Finset.range mp.1, Measure.dirac (mp.2 j)
  have hΦ_meas : Measurable Φ :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun j _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply j)
  let ν₁ : Measure (ℕ × (ℕ → ℝ≥0 × FwdEdge G)) :=
    (poissonMeasure (unifTotalRate r hr u)).prod P_inf
  let ν₂ : Measure (ℕ × (ℕ → ℝ≥0 × FwdEdge G)) :=
    (poissonMeasure (unifTotalRate r hr b)).prod P_inf
  have hμ_u : unifChannelMeasure r hr u = ν₁.map Φ := by
    rw [unifChannelMeasure_def, finitePoissonLaw_eq_map_prod_infinitePi]
  have hμ_b : unifChannelMeasure r hr b = ν₂.map Φ := by
    rw [unifChannelMeasure_def, finitePoissonLaw_eq_map_prod_infinitePi]
  have hm_unif : Measurable fun p : Measure (ℝ≥0 × FwdEdge G) × Measure (ℝ≥0 × FwdEdge G) ↦
      f_obs (fun e ↦ unifToChannels u p.1 e + (unifToChannels b p.2 e).map (fun τ ↦ τ + u)) := by
    have hm1 : ∀ e, Measurable fun p : Measure (ℝ≥0 × FwdEdge G) × Measure (ℝ≥0 × FwdEdge G) ↦
        unifToChannels u p.1 e := fun e ↦
      ((measurable_pi_apply e).comp (measurable_unifToChannels u)).comp measurable_fst
    have hm2 : ∀ e, Measurable fun p : Measure (ℝ≥0 × FwdEdge G) × Measure (ℝ≥0 × FwdEdge G) ↦
        (unifToChannels b p.2 e).map (fun τ ↦ τ + u) := fun e ↦
      (Measure.measurable_map _ (measurable_id.add measurable_const)).comp
        (((measurable_pi_apply e).comp (measurable_unifToChannels b)).comp measurable_snd)
    have hmap_meas : Measurable fun p : Measure (ℝ≥0 × FwdEdge G) × Measure (ℝ≥0 × FwdEdge G) ↦
        fun e ↦ unifToChannels u p.1 e + (unifToChannels b p.2 e).map (fun τ ↦ τ + u) :=
      measurable_pi_iff.mpr fun e ↦ measurable_measure_add_local.comp ((hm1 e).prodMk (hm2 e))
    exact hf_meas.comp hmap_meas
  have hprod_map : (unifChannelMeasure r hr u).prod (unifChannelMeasure r hr b) =
      (ν₁.prod ν₂).map (Prod.map Φ Φ) := by
    rw [hμ_u, hμ_b, Measure.map_prod_map _ _ hΦ_meas hΦ_meas]
  rw [hprod_map, integral_map (hΦ_meas.prodMap hΦ_meas).aemeasurable hm_unif.aestronglyMeasurable]
  let g_rhs : Measure (ℝ≥0 × FwdEdge G) → ℝ := fun ξ₂ ↦
    if (freshRun G (orderedChannelEventsOn 0 b (unifToChannels b ξ₂)) freshInit i).1 = 0 then
      0 else 1
  have hg_rhs_meas : Measurable g_rhs := by
    have hset : MeasurableSet
        {ξ₂ : Measure (ℝ≥0 × FwdEdge G) |
          (freshRun G (orderedChannelEventsOn 0 b (unifToChannels b ξ₂)) freshInit i).1 = 0} := by
      have heq :
          {ξ₂ : Measure (ℝ≥0 × FwdEdge G) |
            (freshRun G (orderedChannelEventsOn 0 b (unifToChannels b ξ₂)) freshInit i).1 = 0} =
            (unifToChannels b) ⁻¹'
              {η | (freshRun G (orderedTimedEventsOn G 0 b η) freshInit i).1 = 0} := by
        ext ξ₂; simp [orderedChannelEventsOn_fwdEdge_eq]
      rw [heq]
      exact (measurable_unifToChannels b)
        ((measurable_freshRun_orderedTimedEventsOn G 0 b i).1
          (MeasurableSingletonClass.measurableSet_singleton 0))
    exact Measurable.ite hset measurable_const measurable_const
  have hae_p1 : ∀ᵐ q ∂(ν₁.prod ν₂),
      (∀ j : ℕ, 0 < (q.1.2 j).1 ∧ (q.1.2 j).1 ≤ 1) ∧
        (∀ a c : ℕ, a ≠ c → (q.1.2 a).1 ≠ (q.1.2 c).1) := by
    have hmap : (ν₁.prod ν₂).map (fun q ↦ q.1.2) = P_inf := by
      change (ν₁.prod ν₂).map (Prod.snd ∘ Prod.fst) = P_inf
      rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
    have hae : ∀ᵐ p ∂P_inf, (∀ j : ℕ, 0 < (p j).1 ∧ (p j).1 ≤ 1) ∧
        (∀ a c : ℕ, a ≠ c → (p a).1 ≠ (p c).1) :=
      ae_distinct_mem_Ioc_infinitePi_split r hr
    rw [← hmap] at hae
    exact ae_of_ae_map (measurable_snd.comp measurable_fst).aemeasurable hae
  have hae_p2 : ∀ᵐ q ∂(ν₁.prod ν₂),
      (∀ j : ℕ, 0 < (q.2.2 j).1 ∧ (q.2.2 j).1 ≤ 1) ∧
        (∀ a c : ℕ, a ≠ c → (q.2.2 a).1 ≠ (q.2.2 c).1) := by
    have hmap : (ν₁.prod ν₂).map (fun q ↦ q.2.2) = P_inf := by
      change (ν₁.prod ν₂).map (Prod.snd ∘ Prod.snd) = P_inf
      rw [← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
    have hae : ∀ᵐ p ∂P_inf, (∀ j : ℕ, 0 < (p j).1 ∧ (p j).1 ≤ 1) ∧
        (∀ a c : ℕ, a ≠ c → (p a).1 ≠ (p c).1) :=
      ae_distinct_mem_Ioc_infinitePi_split r hr
    rw [← hmap] at hae
    exact ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable hae
  have hae_congr :
      (fun q : (ℕ × (ℕ → ℝ≥0 × FwdEdge G)) × (ℕ × (ℕ → ℝ≥0 × FwdEdge G)) ↦
        f_obs (fun e ↦ unifToChannels u (Φ q.1) e +
          (unifToChannels b (Φ q.2) e).map (fun τ ↦ τ + u)))
      =ᵐ[ν₁.prod ν₂] fun q ↦ g_rhs (Φ q.2) := by
    filter_upwards [hae_p1, hae_p2] with ⟨⟨m₁, p₁⟩, ⟨m₂, p₂⟩⟩ ⟨hp1_m, hp1_i⟩ ⟨hp2_m, hp2_i⟩
    dsimp only [f_obs, g_rhs, Prod.map_apply]
    have hsplit := orderedChannelEventsOn_split_dirac hu hb ht m₁ m₂ p₁ p₂
      (fun j _ ↦ hp1_m j) (fun a _ c _ h ↦ hp1_i a c h)
      (fun j _ ↦ hp2_m j) (fun a _ c _ h ↦ hp2_i a c h)
    dsimp only at hsplit
    rw [hsplit, freshRun_append]
    let l₁ := orderedChannelEventsOn 0 u (unifToChannels u (Φ (m₁, p₁)))
    let l₂ := orderedChannelEventsOn 0 b (unifToChannels b (Φ (m₂, p₂)))
    let l₂' := l₂.map (fun r ↦ (r.1 + u, r.2))
    have hl₁_le : ∀ ev ∈ l₁, (ev.1 : ℝ) ≤ (u : ℝ) := fun ev hev ↦ by
      have hev' : ev ∈ orderedTimedEventsOn G 0 u (unifToChannels u (Φ (m₁, p₁))) := by
        simpa [l₁, orderedChannelEventsOn_fwdEdge_eq] using hev
      exact_mod_cast (mem_orderedTimedEventsOn_Ioc G 0 u _ hev').2
    have hl₂_pos : ∀ ev ∈ l₂, 0 < ev.1 := fun ev hev ↦ by
      have hev' : ev ∈ orderedTimedEventsOn G 0 b (unifToChannels b (Φ (m₂, p₂))) := by
        simpa [l₂, orderedChannelEventsOn_fwdEdge_eq] using hev
      exact (mem_orderedTimedEventsOn_Ioc G 0 b _ hev').1
    have hl₂'_gt : ∀ ev ∈ l₂', (u : ℝ) < (ev.1 : ℝ) := fun ev hev ↦ by
      rcases List.mem_map.mp hev with ⟨ev₀, hev₀, rfl⟩
      have hpos : (0 : ℝ) < (ev₀.1 : ℝ) := hl₂_pos ev₀ hev₀
      dsimp only
      rw [NNReal.coe_add]
      linarith
    have hst₁_le : ∀ v : V, (freshRun G l₁ freshInit v).1 ≤ (u : ℝ) :=
      freshRun_ts_le_max G l₁ freshInit (u : ℝ) (fun _ ↦ u.coe_nonneg) hl₁_le
    have hcongr := freshRun_congr_of_gt G (u : ℝ) l₂' hl₂'_gt
      (freshRun G l₁ freshInit) freshInit
      (fun v ↦ by
        simp only [freshInit_apply]
        exact ⟨fun h ↦ absurd h (not_lt.mpr (hst₁_le v)),
          fun h ↦ absurd h (not_lt.mpr u.coe_nonneg)⟩)
      (fun v h ↦ absurd h (not_lt.mpr (hst₁_le v)))
    have hshift := freshRun_shift_add G u l₂ hl₂_pos freshInit freshInit
      (fun _ ↦ le_rfl)
      (fun _ ↦ by simp [freshInit_apply, not_lt.mpr u.coe_nonneg])
      (fun _ h ↦ absurd h (by simp [freshInit_apply, not_lt.mpr u.coe_nonneg]))
      (fun _ h ↦ absurd h (by simp [freshInit_apply, not_lt.mpr u.coe_nonneg]))
    have hiff :
        (u : ℝ) < (freshRun G l₂' (freshRun G l₁ freshInit) i).1 ↔
          (freshRun G l₂ freshInit i).1 ≠ 0 := by
      rw [hcongr.1 i]
      constructor
      · intro h h0
        exact ((hshift.2.1 i).mp h0) h
      · intro hne
        by_contra hnot
        exact hne ((hshift.2.1 i).mpr hnot)
    by_cases hzero : (freshRun G l₂ freshInit i).1 = 0
    · have hnot : ¬ ((u : ℝ) < (freshRun G l₂' (freshRun G l₁ freshInit) i).1) :=
        fun h ↦ absurd hzero (hiff.mp h)
      dsimp only [l₁, l₂, l₂', Φ] at hnot hzero ⊢
      simp [hnot, hzero]
    · have hlt : (u : ℝ) < (freshRun G l₂' (freshRun G l₁ freshInit) i).1 :=
        hiff.mpr hzero
      dsimp only [l₁, l₂, l₂', Φ] at hlt hzero ⊢
      simp [hlt, hzero]
  simp only [Prod.map_fst, Prod.map_snd]
  rw [integral_congr_ae hae_congr]
  change (∫ q : (ℕ × (ℕ → ℝ≥0 × FwdEdge G)) × (ℕ × (ℕ → ℝ≥0 × FwdEdge G)),
      g_rhs ((Φ ∘ Prod.snd) q) ∂(ν₁.prod ν₂)) = _
  rw [← integral_map (hΦ_meas.comp measurable_snd).aemeasurable hg_rhs_meas.aestronglyMeasurable,
    ← Measure.map_map hΦ_meas measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, ← hμ_b]
  have hid_b := identDistrib_restrict_Ioc_unifChannelMeasure r hr hb
  let f_b : (FwdEdge G → Measure ℝ≥0) → ℝ := fun η ↦
    if (freshRun G (orderedChannelEventsOn 0 b η) freshInit i).1 = 0 then 0 else 1
  have hf_b_meas : Measurable f_b := by
    have hset : MeasurableSet
        {η : FwdEdge G → Measure ℝ≥0 |
          (freshRun G (orderedChannelEventsOn 0 b η) freshInit i).1 = 0} := by
      have heq :
          {η : FwdEdge G → Measure ℝ≥0 |
            (freshRun G (orderedChannelEventsOn 0 b η) freshInit i).1 = 0} =
            {η | (freshRun G (orderedTimedEventsOn G 0 b η) freshInit i).1 = 0} := by
        ext η; simp [orderedChannelEventsOn_fwdEdge_eq]
      rw [heq]
      exact (measurable_freshRun_orderedTimedEventsOn G 0 b i).1
        (MeasurableSingletonClass.measurableSet_singleton 0)
    exact Measurable.ite hset measurable_const measurable_const
  have hg_comp : g_rhs = f_b ∘ unifToChannels b := by
    ext ξ₂; rfl
  rw [hg_comp, ← (hid_b.comp hf_b_meas).integral_eq]
  dsimp only [Function.comp_apply]
  have hcongr_b : ∀ η : FwdEdge G → Measure ℝ≥0,
      f_b (fun e ↦ (η e).restrict (Ioc 0 b)) =
        1 - Set.indicator
          {η : FwdEdge G → Measure ℝ≥0 | (freshRun G (orderedTimedEvents G b η) freshInit i).1 = 0}
          (fun _ ↦ (1 : ℝ)) η := by
    intro η
    simp only [f_b, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [orderedChannelEventsOn_restrict_Ioc, orderedChannelEventsOn_fwdEdge_eq,
      ← orderedTimedEvents_def]
    split_ifs <;> norm_num
  have hmeas_zero : MeasurableSet
      {η : FwdEdge G → Measure ℝ≥0 |
        (freshRun G (orderedTimedEvents G b η) freshInit i).1 = 0} := by
    simp_rw [orderedTimedEvents_def]
    exact (measurable_freshRun_orderedTimedEventsOn G 0 b i).1
      (MeasurableSingletonClass.measurableSet_singleton 0)
  simp_rw [hcongr_b]
  rw [integral_sub (integrable_const (1 : ℝ))
    ((integrable_const (1 : ℝ)).indicator hmeas_zero),
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  rw [show (fun _ : FwdEdge G → Measure ℝ≥0 ↦ (1 : ℝ)) = 1 from rfl,
    integral_indicator_one hmeas_zero, ← forwardPoissonMeasure_eq_poissonPiMeasure,
    fwdCutSurvProb_def]
  have hsub_eq :
      {η : FwdEdge G → Measure ℝ≥0 | ∀ v ∈ ({i} : Finset V),
        (freshRun G (orderedTimedEvents G b η) freshInit v).1 = 0} =
      {η : FwdEdge G → Measure ℝ≥0 |
        (freshRun G (orderedTimedEvents G b η) freshInit i).1 = 0} := by
    ext η; simp
  rw [hsub_eq]

/-- **Theorem 2 (`\label{thm:aoi}`, eq. (4))**:
For any graph `G`, `rate > 0`, vertex `i`, and horizon `t ≥ 0`, the genuine continuous-time forward
gossip age $\tilde{X}_i(t)$ under `forwardPoissonMeasure G rate` has exact law equal to
$\min\{T(i, n_0), t\}$ under `auxWeightMeasure G rate`. -/
theorem hasLaw_forwardAgeProcess [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (i : V) (t : ℝ≥0) :
    HasLaw (forwardAgeProcess G i t)
      ((auxWeightMeasure G rate).map fun ω ↦ min (auxPassageTime G i ω) (t : ℝ))
      (forwardPoissonMeasure G rate) := by
  have : IsProbabilityMeasure (auxWeightMeasure G rate) :=
    isProbabilityMeasure_auxWeightMeasure G hrate
  refine ⟨(measurable_forwardAgeProcess G i t).aemeasurable, ?_⟩
  let μ₁ : Measure ℝ := (forwardPoissonMeasure G rate).map (forwardAgeProcess G i t)
  let μ₂ : Measure ℝ := (auxWeightMeasure G rate).map fun ω ↦ min (auxPassageTime G i ω) (t : ℝ)
  have hm₁ : Measurable (forwardAgeProcess G i t) := measurable_forwardAgeProcess G i t
  have hm₂ : Measurable fun ω : AuxEdge G → ℝ ↦ min (auxPassageTime G i ω) (t : ℝ) :=
    (measurable_auxPassageTime G i).min measurable_const
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).mpr inferInstance
  rcases eq_or_ne t 0 with rfl | ht_ne
  · have hμ₁ : μ₁ = Measure.dirac 0 := by
      have hconst : forwardAgeProcess G i 0 = fun _ ↦ 0 := by
        funext η
        exact le_antisymm (by simpa using forwardAgeProcess_le G i 0 η)
          (forwardAgeProcess_nonneg G i 0 η)
      dsimp only [μ₁]
      rw [hconst, Measure.map_const, measure_univ, one_smul]
    have hμ₂ : μ₂ = Measure.dirac 0 := by
      have hae : (fun ω ↦ min (auxPassageTime G i ω) ((0 : ℝ≥0) : ℝ)) =ᵐ[auxWeightMeasure G rate]
          fun _ ↦ 0 := by
        filter_upwards [ae_auxPassageTime_pos G hrate i] with ω hω
        simp [min_eq_right hω.le]
      dsimp only [μ₂]
      rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
    exact hμ₁.trans hμ₂.symm
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht_ne
    have hIio_eq_Iic : ∀ x : ℝ, x ≠ (t : ℝ) → μ₁ (Set.Iio x) = μ₂ (Set.Iic x) := by
      intro x hx_ne
      by_cases hx0 : x ≤ 0
      · have h1 : μ₁ (Set.Iio x) = 0 := by
          rw [Measure.map_apply hm₁ measurableSet_Iio]
          have hempty : forwardAgeProcess G i t ⁻¹' Set.Iio x = ∅ := by
            ext η
            simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
            exact hx0.trans (forwardAgeProcess_nonneg G i t η)
          rw [hempty, measure_empty]
        have h2 : μ₂ (Set.Iic x) = 0 := by
          rw [Measure.map_apply hm₂ measurableSet_Iic]
          refine measure_mono_null ?_ (ae_iff.mp (ae_auxPassageTime_pos G hrate i))
          intro ω hω
          simp only [Set.mem_preimage, Set.mem_Iic] at hω
          simp only [Set.mem_ofPred_eq, not_lt]
          by_contra hpos
          have ht_r : (0 : ℝ) < (t : ℝ) := ht_pos
          have hmin_pos : 0 < min (auxPassageTime G i ω) (t : ℝ) := lt_min (not_le.mp hpos) ht_r
          linarith
        exact h1.trans h2.symm
      · push Not at hx0
        rcases lt_or_gt_of_ne hx_ne with hxt | htx
        · have hb_pos : 0 < (⟨x, hx0.le⟩ : ℝ≥0) := hx0
          let b : ℝ≥0 := ⟨x, hx0.le⟩
          have hbt : b < t := hxt
          let u : ℝ≥0 := t - b
          have hu_pos : 0 < u := tsub_pos_of_lt hbt
          have hub : u + b = t := tsub_add_cancel_of_le hbt.le
          have hreal_1 : μ₁.real (Set.Iio x) = 1 - fwdCutSurvProb G rate {i} b := by
            rw [Measure.real_def, Measure.map_apply hm₁ measurableSet_Iio, ← Measure.real_def]
            have hpre : forwardAgeProcess G i t ⁻¹' Set.Iio x =
                {η | (u : ℝ) < forwardFreshestTimestamp G i t η} := by
              ext η
              simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, forwardAgeProcess_def]
              have hu_coe : (u : ℝ) = (t : ℝ) - x := by
                change ((t - b : ℝ≥0) : ℝ) = (t : ℝ) - (b : ℝ)
                exact NNReal.coe_sub hbt.le
              rw [hu_coe]
              constructor <;> intro h <;> linarith
            rw [hpre]
            exact forward_gt_timestamp_prob_eq_one_sub_fwdCutSurvProb G hrate i hu_pos hb_pos hub
          have hreal_2 : μ₂.real (Set.Iic x) =
              1 - auxCutSurvProb G rate {i} (Finset.singleton_nonempty i) x := by
            rw [Measure.real_def, Measure.map_apply hm₂ measurableSet_Iic, ← Measure.real_def,
              auxCutSurvProb_def]
            have hpre : (fun ω ↦ min (auxPassageTime G i ω) (t : ℝ)) ⁻¹' Set.Iic x =
                ({ω | x < auxPassageTime G i ω})ᶜ := by
              ext ω
              simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff, Set.mem_ofPred_eq,
                not_lt]
              constructor
              · intro h
                rcases min_cases (auxPassageTime G i ω) (t : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
                · linarith
                · exfalso; linarith
              · intro h
                exact (min_le_left _ _).trans h
            have hmeas_gt : MeasurableSet {ω : AuxEdge G → ℝ | x < auxPassageTime G i ω} :=
              measurableSet_lt measurable_const (measurable_auxPassageTime G i)
            rw [hpre, measureReal_compl hmeas_gt, probReal_univ]
            rw [show {ω : AuxEdge G → ℝ |
                  x < cutPassageTime G {i} (Finset.singleton_nonempty i) ω} =
                {ω : AuxEdge G → ℝ | x < auxPassageTime G i ω} from by ext ω; simp]
          have hsurv : fwdCutSurvProb G rate {i} b =
              auxCutSurvProb G rate {i} (Finset.singleton_nonempty i) x := by
            change fwdCutSurvProb G rate {i} b =
              auxCutSurvProb G rate {i} (Finset.singleton_nonempty i) (b : ℝ)
            exact fwdCutSurvProb_eq_auxCutSurvProb G hrate {i} (Finset.singleton_nonempty i) b
          have hreal_eq : μ₁.real (Set.Iio x) = μ₂.real (Set.Iic x) := by
            rw [hreal_1, hreal_2, hsurv]
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ (Set.Iio x)),
            ← ENNReal.ofReal_toReal (measure_ne_top μ₂ (Set.Iic x))]
          change ENNReal.ofReal (μ₁.real (Set.Iio x)) = ENNReal.ofReal (μ₂.real (Set.Iic x))
          rw [hreal_eq]
        · have h1 : μ₁ (Set.Iio x) = 1 := by
            rw [Measure.map_apply hm₁ measurableSet_Iio]
            have huniv : forwardAgeProcess G i t ⁻¹' Set.Iio x = Set.univ := by
              ext η
              simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
              exact (forwardAgeProcess_le G i t η).trans_lt htx
            rw [huniv, measure_univ]
          have h2 : μ₂ (Set.Iic x) = 1 := by
            rw [Measure.map_apply hm₂ measurableSet_Iic]
            have huniv :
                (fun ω ↦ min (auxPassageTime G i ω) (t : ℝ)) ⁻¹' Set.Iic x = Set.univ := by
              ext ω
              simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
              exact (min_le_right _ _).trans htx.le
            rw [huniv, measure_univ]
          exact h1.trans h2.symm
    refine Measure.eq_of_cdf μ₁ μ₂ ?_
    ext y
    let s₁ : ℕ → Set ℝ := fun n ↦ Set.Iio (y + 1 / ((n + 1 : ℕ) : ℝ))
    let s₂ : ℕ → Set ℝ := fun n ↦ Set.Iic (y + 1 / ((n + 1 : ℕ) : ℝ))
    have hs₁_anti : Antitone s₁ := fun a b hab ↦ Set.Iio_subset_Iio <| by
      refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast Nat.add_le_add_right hab 1
    have hs₂_anti : Antitone s₂ := fun a b hab ↦ Set.Iic_subset_Iic.mpr <| by
      refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast Nat.add_le_add_right hab 1
    have hs₁_inter : (⋂ n : ℕ, s₁ n) = Set.Iic y := by
      ext z
      simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_Iic, s₁]
      constructor
      · intro hz
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hn' : 1 / ((n + 1 : ℕ) : ℝ) < z - y := by push_cast; exact hn
        linarith [hz n]
      · intro hzy n
        have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
    have hs₂_inter : (⋂ n : ℕ, s₂ n) = Set.Iic y := by
      ext z
      simp only [Set.mem_iInter, Set.mem_Iic, s₂]
      constructor
      · intro hz
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hn' : 1 / ((n + 1 : ℕ) : ℝ) < z - y := by push_cast; exact hn
        linarith [hz n]
      · intro hzy n
        have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
    have hten₁ : Tendsto (fun n ↦ μ₁ (s₁ n)) atTop (𝓝 (μ₁ (Set.Iic y))) := by
      rw [← hs₁_inter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iio.nullMeasurableSet)
        hs₁_anti ⟨0, measure_ne_top _ _⟩
    have hten₂ : Tendsto (fun n ↦ μ₂ (s₂ n)) atTop (𝓝 (μ₂ (Set.Iic y))) := by
      rw [← hs₂_inter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
        hs₂_anti ⟨0, measure_ne_top _ _⟩
    have hev_eq : ∀ᶠ n : ℕ in atTop, μ₁ (s₁ n) = μ₂ (s₂ n) := by
      by_cases hgt : y < (t : ℝ)
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        have hN' : 1 / ((N + 1 : ℕ) : ℝ) < (t : ℝ) - y := by push_cast; exact hN
        filter_upwards [eventually_ge_atTop N] with n hn
        refine hIio_eq_Iic (y + 1 / ((n + 1 : ℕ) : ℝ)) ?_
        have hle : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        linarith
      · filter_upwards [atTop.univ_mem] with n _
        refine hIio_eq_Iic (y + 1 / ((n + 1 : ℕ) : ℝ)) ?_
        have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith [not_lt.mp hgt]
    have heq_Iic : μ₁ (Set.Iic y) = μ₂ (Set.Iic y) :=
      tendsto_nhds_unique hten₁ (hten₂.congr' (hev_eq.mono fun _ h ↦ h.symm))
    rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def, heq_Iic]

/-- Reformulation of Theorem 2: `forwardAgeProcess G i t` under
`forwardPoissonMeasure G rate` has the exact same law as `continuousAgeProcess G i (t : ℝ)` under
`auxWeightMeasure G rate`. -/
theorem hasLaw_forwardAgeProcess_continuousAgeProcess [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (i : V) (t : ℝ≥0) :
    HasLaw (forwardAgeProcess G i t)
      ((auxWeightMeasure G rate).map (continuousAgeProcess G i (t : ℝ)))
      (forwardPoissonMeasure G rate) := by
  have h1 := hasLaw_forwardAgeProcess G hrate i t
  have h2 := hasLaw_continuousAgeProcess G rate i (t : ℝ)
  rwa [← h2.map_eq] at h1

end ContinuousAgeAndTheorem2

/-! ### 2. Measurability and Integrability of `auxHopCount` -/

section AuxHopCountMeasurability

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma measurable_selectMinSourcePath_aux (i : V) (l : List (AuxSourcePath G i)) :
    (Measurable fun ω : AuxEdge G → ℝ ↦
      auxSourcePathTime ω (selectMinSourcePath G i ω l)) ∧
    ∀ γ₀ : AuxSourcePath G i,
      MeasurableSet {ω : AuxEdge G → ℝ | selectMinSourcePath G i ω l = γ₀} := by
  classical
  induction l with
  | nil =>
    refine ⟨?_, fun γ₀ ↦ ?_⟩
    · simp_rw [selectMinSourcePath_nil, auxSourcePathTime_direct]
      exact measurable_pi_apply (AuxEdge.toSource G i)
    · simp_rw [selectMinSourcePath_nil]
      by_cases h : AuxSourcePath.direct G i = γ₀ <;> simp [h]
  | cons γ rest ih =>
    let S : Set (AuxEdge G → ℝ) :=
      {ω | auxSourcePathTime ω γ ≤ auxSourcePathTime ω (selectMinSourcePath G i ω rest)}
    have hm_γ : Measurable fun ω : AuxEdge G → ℝ ↦ auxSourcePathTime ω γ := by
      simp_rw [auxSourcePathTime_eq_darts_sum]
      refine Measurable.add ?_ (measurable_pi_apply (AuxEdge.toSource G γ.1))
      induction γ.2.1.darts with
      | nil => simp
      | cons d ds ihd =>
        simp only [List.map_cons, List.sum_cons]
        exact (measurable_pi_apply (AuxEdge.internal d.adj)).add ihd
    have hS : MeasurableSet S := measurableSet_le hm_γ ih.1
    refine ⟨?_, fun γ₀ ↦ ?_⟩
    · have hfun : (fun ω : AuxEdge G → ℝ ↦
          auxSourcePathTime ω (selectMinSourcePath G i ω (γ :: rest))) =
          fun ω ↦ if ω ∈ S then auxSourcePathTime ω γ
            else auxSourcePathTime ω (selectMinSourcePath G i ω rest) := by
        funext ω
        rw [selectMinSourcePath_cons]
        simp only [S, Set.mem_ofPred_eq]
        split_ifs <;> rfl
      rw [hfun]
      exact Measurable.ite hS hm_γ ih.1
    · by_cases hγ : γ = γ₀
      · subst hγ
        have hset :
            {ω : AuxEdge G → ℝ | selectMinSourcePath G i ω (γ :: rest) = γ} =
              S ∪ (Sᶜ ∩ {ω | selectMinSourcePath G i ω rest = γ}) := by
          ext ω
          simp only [Set.mem_ofPred_eq, selectMinSourcePath_cons, Set.mem_union,
            Set.mem_inter_iff, Set.mem_compl_iff, S]
          split_ifs with hle <;> simp [hle]
        rw [hset]
        exact hS.union (hS.compl.inter (ih.2 γ))
      · have hset :
            {ω : AuxEdge G → ℝ | selectMinSourcePath G i ω (γ :: rest) = γ₀} =
              Sᶜ ∩ {ω | selectMinSourcePath G i ω rest = γ₀} := by
          ext ω
          simp only [Set.mem_ofPred_eq, selectMinSourcePath_cons, Set.mem_inter_iff,
            Set.mem_compl_iff, S]
          split_ifs with hle
          · simp [hle, hγ]
          · simp [hle]
        rw [hset]
        exact hS.compl.inter (ih.2 γ₀)

/-- The minimizing source path hopcount $H(i, n_0)$ is measurable on `AuxEdge G → ℝ`. -/
theorem measurable_auxHopCount (i : V) : Measurable (auxHopCount G i) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : auxHopCount G i ⁻¹' {m} =
      ⋃ γ₀ ∈ (Finset.univ : Finset (AuxSourcePath G i)).filter (fun γ ↦ γ.hopLength = m),
        {ω | auxMinimizingPath G i ω = γ₀} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, auxHopCount_def, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun hm ↦ ⟨auxMinimizingPath G i ω, hm, rfl⟩,
      fun ⟨_, hlen, heq⟩ ↦ heq ▸ hlen⟩
  rw [hpre]
  refine Finset.measurableSet_biUnion _ fun γ₀ _ ↦ ?_
  simp_rw [auxMinimizingPath_def]
  exact (measurable_selectMinSourcePath_aux G i _).2 γ₀

/-- Any measurable composition `f ∘ auxHopCount G i` is measurable on `AuxEdge G → ℝ`. -/
theorem measurable_comp_auxHopCount {α : Type*} [MeasurableSpace α] (i : V) (f : ℕ → α) :
    Measurable fun ω : AuxEdge G → ℝ ↦ f (auxHopCount G i ω) :=
  (measurable_from_top : Measurable f).comp (measurable_auxHopCount G i)

/-- Any function of the bounded hopcount `auxHopCount G i` is integrable under
`auxWeightMeasure G rate` ($\lambda > 0$). -/
theorem integrable_comp_auxHopCount {rate : ℝ} (hrate : 0 < rate) (i : V) (f : ℕ → ℝ) :
    Integrable (fun ω : AuxEdge G → ℝ ↦ f (auxHopCount G i ω)) (auxWeightMeasure G rate) := by
  have : IsProbabilityMeasure (auxWeightMeasure G rate) :=
    isProbabilityMeasure_auxWeightMeasure G hrate
  let C : ℝ := ∑ m ∈ Finset.range (Fintype.card V + 1), ‖f m‖
  refine Integrable.of_bound
    (measurable_comp_auxHopCount G i f).aestronglyMeasurable C (ae_of_all _ fun ω ↦ ?_)
  exact Finset.single_le_sum (fun m _ ↦ norm_nonneg (f m))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (auxHopCount_le_card G i ω)))

end AuxHopCountMeasurability

/-! ### 3. Quality-of-Information FPP Formula and Sound `none`/`idChain` Bridges -/

section QualityOfInformationDistribution

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k : ℕ} [NeZero k]

/-- Conditional quality-of-information distribution at node $i \in \mathcal{N}$ at time $t$ given
the auxiliary edge weights $\omega : \mathrm{AuxEdge}\, G \to \mathbb{R}$ (`\label{thm:general}`,
eq. (3)). -/
noncomputable def condGossipQualityProb (M : QualityChain k) (i : V) (t : ℝ)
    (ω : AuxEdge G → ℝ) : Option (Fin k) → ℝ
  | none => if t < auxPassageTime G i ω then 1 else 0
  | some s => if auxPassageTime G i ω ≤ t then M.qualityDist 0 (auxHopCount G i ω) s else 0

@[simp, grind =]
lemma condGossipQualityProb_none (M : QualityChain k) (i : V) (t : ℝ)
    (ω : AuxEdge G → ℝ) :
    condGossipQualityProb G M i t ω none = if t < auxPassageTime G i ω then 1 else 0 := (rfl)

@[simp, grind =]
lemma condGossipQualityProb_some (M : QualityChain k) (i : V) (t : ℝ)
    (ω : AuxEdge G → ℝ) (s : Fin k) :
    condGossipQualityProb G M i t ω (some s) =
      if auxPassageTime G i ω ≤ t then M.qualityDist 0 (auxHopCount G i ω) s else 0 := (rfl)

theorem condGossipQualityProb_of_gt (M : QualityChain k) (i : V) {t : ℝ}
    {ω : AuxEdge G → ℝ} (h : t < auxPassageTime G i ω) (q : Option (Fin k)) :
    condGossipQualityProb G M i t ω q = if q = none then 1 else 0 := by
  cases q with
  | none => simp [condGossipQualityProb_none, h]
  | some s => simp [condGossipQualityProb_some, not_le.mpr h]

theorem condGossipQualityProb_of_le (M : QualityChain k) (i : V) {t : ℝ}
    {ω : AuxEdge G → ℝ} (h : auxPassageTime G i ω ≤ t) :
    condGossipQualityProb G M i t ω none = 0 ∧
      ∀ s : Fin k, condGossipQualityProb G M i t ω (some s) =
        M.qualityDist 0 (auxHopCount G i ω) s :=
  ⟨by simp [condGossipQualityProb_none, not_lt.mpr h],
   fun s ↦ by simp [condGossipQualityProb_some, h]⟩

theorem condGossipQualityProb_nonneg (M : QualityChain k) (i : V) (t : ℝ)
    (ω : AuxEdge G → ℝ) (q : Option (Fin k)) :
    0 ≤ condGossipQualityProb G M i t ω q := by
  cases q with
  | none =>
    rw [condGossipQualityProb_none]
    split_ifs <;> norm_num
  | some s =>
    rw [condGossipQualityProb_some]
    split_ifs
    · exact M.qualityDist_nonneg 0 (auxHopCount G i ω) s
    · exact le_rfl

theorem sum_condGossipQualityProb_eq_one (M : QualityChain k) (i : V) (t : ℝ)
    (ω : AuxEdge G → ℝ) :
    ∑ q : Option (Fin k), condGossipQualityProb G M i t ω q = 1 := by
  rw [Fintype.sum_option]
  by_cases h : auxPassageTime G i ω ≤ t
  · have hnot : ¬ t < auxPassageTime G i ω := not_lt.mpr h
    simp [condGossipQualityProb_none, condGossipQualityProb_some, h, hnot]
  · have hlt : t < auxPassageTime G i ω := not_le.mp h
    simp [condGossipQualityProb_none, condGossipQualityProb_some, h, hlt]

theorem measurable_condGossipQualityProb (M : QualityChain k) (i : V) (t : ℝ)
    (q : Option (Fin k)) :
    Measurable fun ω : AuxEdge G → ℝ ↦ condGossipQualityProb G M i t ω q := by
  cases q with
  | none =>
    exact Measurable.ite
      (measurableSet_lt measurable_const (measurable_auxPassageTime G i))
      measurable_const measurable_const
  | some s =>
    exact Measurable.ite
      (measurableSet_le (measurable_auxPassageTime G i) measurable_const)
      (measurable_comp_auxHopCount G i (fun m ↦ M.qualityDist 0 m s))
      measurable_const

theorem integrable_condGossipQualityProb {rate : ℝ} (hrate : 0 < rate) (M : QualityChain k)
    (i : V) (t : ℝ) (q : Option (Fin k)) :
    Integrable (fun ω : AuxEdge G → ℝ ↦ condGossipQualityProb G M i t ω q)
      (auxWeightMeasure G rate) := by
  have : IsProbabilityMeasure (auxWeightMeasure G rate) :=
    isProbabilityMeasure_auxWeightMeasure G hrate
  refine Integrable.of_bound
    (measurable_condGossipQualityProb G M i t q).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun ω ↦ ?_
  have hnn := condGossipQualityProb_nonneg G M i t ω q
  have hle : condGossipQualityProb G M i t ω q ≤ 1 := by
    rw [← sum_condGossipQualityProb_eq_one G M i t ω]
    exact Finset.single_le_sum (fun q' _ ↦ condGossipQualityProb_nonneg G M i t ω q')
      (Finset.mem_univ q)
  rw [Real.norm_of_nonneg hnn]
  exact hle

/-- First-passage percolation quality-of-information formula from `\label{thm:general}`
(eq. (3)). -/
noncomputable def gossipQualityProb (rate : ℝ) (M : QualityChain k) (i : V) (t : ℝ)
    (q : Option (Fin k)) : ℝ :=
  ∫ ω, condGossipQualityProb G M i t ω q ∂(auxWeightMeasure G rate)

lemma gossipQualityProb_def (rate : ℝ) (M : QualityChain k) (i : V) (t : ℝ)
    (q : Option (Fin k)) :
    gossipQualityProb G rate M i t q =
      ∫ ω, condGossipQualityProb G M i t ω q ∂(auxWeightMeasure G rate) := (rfl)

theorem sum_gossipQualityProb_eq_one {rate : ℝ} (hrate : 0 < rate) (M : QualityChain k)
    (i : V) (t : ℝ) :
    ∑ q : Option (Fin k), gossipQualityProb G rate M i t q = 1 := by
  have : IsProbabilityMeasure (auxWeightMeasure G rate) :=
    isProbabilityMeasure_auxWeightMeasure G hrate
  simp_rw [gossipQualityProb_def]
  rw [← integral_finsetSum Finset.univ
    (fun q _ ↦ integrable_condGossipQualityProb G hrate M i t q)]
  simp_rw [sum_condGossipQualityProb_eq_one, integral_const, Measure.real,
    measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]

theorem gossipQualityProb_none {rate : ℝ} (hrate : 0 < rate) (M : QualityChain k)
    (i : V) (t : ℝ) :
    gossipQualityProb G rate M i t none =
      (auxWeightMeasure G rate).real {ω | t < auxPassageTime G i ω} := by
  have : IsProbabilityMeasure (auxWeightMeasure G rate) :=
    isProbabilityMeasure_auxWeightMeasure G hrate
  rw [gossipQualityProb_def]
  have h1 : (fun ω : AuxEdge G → ℝ ↦ condGossipQualityProb G M i t ω none) =
      Set.indicator {ω | t < auxPassageTime G i ω} (1 : (AuxEdge G → ℝ) → ℝ) := by
    ext ω
    simp [condGossipQualityProb_none, Set.indicator_apply]
  have hmeas : MeasurableSet {ω : AuxEdge G → ℝ | t < auxPassageTime G i ω} :=
    measurableSet_lt measurable_const (measurable_auxPassageTime G i)
  rw [h1, integral_indicator_one hmeas]

theorem gossipQualityProb_some (rate : ℝ) (M : QualityChain k) (i : V) (t : ℝ)
    (s : Fin k) :
    gossipQualityProb G rate M i t (some s) =
      ∫ ω, (if auxPassageTime G i ω ≤ t then M.qualityDist 0 (auxHopCount G i ω) s else 0)
        ∂(auxWeightMeasure G rate) := by
  rw [gossipQualityProb_def]
  simp_rw [condGossipQualityProb_some]

theorem gossipQualityProb_idChain_zero {rate : ℝ} (hrate : 0 < rate)
    (i : V) (t : ℝ) :
    gossipQualityProb G rate (QualityChain.idChain k) i t (some 0) =
      (auxWeightMeasure G rate).real {ω | auxPassageTime G i ω ≤ t} := by
  have : IsProbabilityMeasure (auxWeightMeasure G rate) :=
    isProbabilityMeasure_auxWeightMeasure G hrate
  rw [gossipQualityProb_some]
  have h1 : (fun ω : AuxEdge G → ℝ ↦
      if auxPassageTime G i ω ≤ t then
        (QualityChain.idChain k).qualityDist 0 (auxHopCount G i ω) 0
      else 0) =
      Set.indicator {ω | auxPassageTime G i ω ≤ t} (1 : (AuxEdge G → ℝ) → ℝ) := by
    ext ω
    simp [QualityChain.idChain_qualityDist, Set.indicator_apply]
  have hmeas : MeasurableSet {ω : AuxEdge G → ℝ | auxPassageTime G i ω ≤ t} :=
    measurableSet_le (measurable_auxPassageTime G i) measurable_const
  rw [h1, integral_indicator_one hmeas]

/-- **Valid `none` Branch of `\label{thm:general}` (eq. (3))**:
for every graph `G`, `rate > 0`, quality chain `M`, vertex `i`, and horizon `t ≥ 0`, the genuine
forward gossip probability `forwardQualityProb G rate M i t none` equals
`gossipQualityProb G rate M i (t : ℝ) none = P(T(i, n_0) > t)`. -/
theorem forwardQualityProb_none_eq_gossipQualityProb_none {rate : ℝ} (hrate : 0 < rate)
    (M : QualityChain k) (i : V) (t : ℝ≥0) :
    forwardQualityProb G rate M i t none = gossipQualityProb G rate M i (t : ℝ) none := by
  rw [forwardQualityProb_none_eq, gossipQualityProb_none G hrate]
  have hfwd :
      (forwardPoissonMeasure G rate).real
          {η | (freshRun G (orderedTimedEvents G t η) freshInit i).1 = 0} =
        fwdCutSurvProb G rate {i} t := by
    rw [fwdCutSurvProb_def]
    congr 2
    ext η
    simp
  rw [hfwd, fwdCutSurvProb_eq_auxCutSurvProb G hrate {i} (Finset.singleton_nonempty i) t,
    auxCutSurvProb_def]
  congr 2
  ext ω
  simp

/-- **Valid `idChain` (Zero-Degradation) Specialization of `\label{thm:general}`**:
for the identity chain `QualityChain.idChain k`, `forwardQualityProb` and `gossipQualityProb` agree
on every state `q : Option (Fin k)`. -/
theorem forwardQualityProb_idChain_eq_gossipQualityProb {rate : ℝ} (hrate : 0 < rate)
    (i : V) (t : ℝ≥0) (q : Option (Fin k)) :
    forwardQualityProb G rate (QualityChain.idChain k) i t q =
      gossipQualityProb G rate (QualityChain.idChain k) i (t : ℝ) q := by
  cases q with
  | none => exact forwardQualityProb_none_eq_gossipQualityProb_none G hrate _ i t
  | some s =>
    by_cases hs : s = 0
    · subst hs
      have hsum_f := sum_forwardQualityProb_eq_one G rate (QualityChain.idChain k) i t
      have hsum_g := sum_gossipQualityProb_eq_one G hrate (QualityChain.idChain k) i (t : ℝ)
      have hnone := forwardQualityProb_none_eq_gossipQualityProb_none G hrate
        (QualityChain.idChain k) i t
      have hf_other : ∀ s' : Fin k, s' ≠ 0 →
          forwardQualityProb G rate (QualityChain.idChain k) i t (some s') = 0 := by
        intro s' hs'
        rw [forwardQualityProb_some_eq]
        simp [QualityChain.idChain_qualityDist, hs'.symm]
      have hg_other : ∀ s' : Fin k, s' ≠ 0 →
          gossipQualityProb G rate (QualityChain.idChain k) i (t : ℝ) (some s') = 0 := by
        intro s' hs'
        rw [gossipQualityProb_some]
        simp [QualityChain.idChain_qualityDist, hs'.symm]
      rw [Fintype.sum_option] at hsum_f hsum_g
      have hf_sum : ∑ s' : Fin k,
          forwardQualityProb G rate (QualityChain.idChain k) i t (some s') =
          forwardQualityProb G rate (QualityChain.idChain k) i t (some 0) :=
        Finset.sum_eq_single 0 (fun s' _ hs' ↦ hf_other s' hs') (by simp)
      have hg_sum : ∑ s' : Fin k,
          gossipQualityProb G rate (QualityChain.idChain k) i (t : ℝ) (some s') =
          gossipQualityProb G rate (QualityChain.idChain k) i (t : ℝ) (some 0) :=
        Finset.sum_eq_single 0 (fun s' _ hs' ↦ hg_other s' hs') (by simp)
      linarith
    · rw [forwardQualityProb_some_eq, gossipQualityProb_some]
      simp [QualityChain.idChain_qualityDist, Ne.symm hs]

end QualityOfInformationDistribution

end Papers.arxiv_2501_13086
