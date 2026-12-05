module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_13086.ReversedCutVolterra
public import Papers.arxiv_2501_13086.Uniformization

/-!
# Forward Subset Survival Uniformization and 5-Case Step Recurrence

This module defines the forward subset flooding survival probability and its Poisson uniformized
jump coefficients, proving the 5-case discrete boundary recurrence used to establish equivalence
with `auxCutSurvProb` in Section III of `arXiv:2501.13086v1`:

1. `fwdCutDiscreteCoeff`, `fwdCutSurvProb`, and `fwdCutSurvProb_eq_tsum_poisson`.
2. `fwdCutDiscreteCoeff_succ`: exact 5-case transition step recurrence relating
   `fwdCutDiscreteCoeff G rate S (m + 1)` to `fwdCutDiscreteCoeff G rate S m` and
   `fwdCutDiscreteCoeff G rate (insert v S) m` across `cutOutIntEdges G S`.

## Main declarations

* `Papers.arxiv_2501_13086.fwdCutDiscreteCoeff`
* `Papers.arxiv_2501_13086.fwdCutSurvProb`
* `Papers.arxiv_2501_13086.fwdCutSurvProb_eq_tsum_poisson`
* `Papers.arxiv_2501_13086.fwdCutDiscreteCoeff_succ`

## Source correspondence

* Section III (`\label{sec:general_proof}`, lines 166--183):
  `fwdCutSurvProb_eq_tsum_poisson`, `fwdCutDiscreteCoeff_succ`.

## Formalization notes

None in this subset flooding recurrence.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Nat Topology

section ForwardSubsetFlooding

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Discrete uniformized probability coefficient that no node in `S : Finset V` has received
any packet after `m` forward Poisson jumps. -/
noncomputable def fwdCutDiscreteCoeff (rate : ℝ) (S : Finset V) (m : ℕ) : ℝ :=
  discreteJumpCoeff (fwdEdgeRate G rate)
    (fun l ↦ if ∀ i ∈ S, (freshRun G l freshInit i).1 = 0 then (1 : ℝ) else 0) m

lemma fwdCutDiscreteCoeff_def (rate : ℝ) (S : Finset V) (m : ℕ) :
    fwdCutDiscreteCoeff G rate S m =
      discreteJumpCoeff (fwdEdgeRate G rate)
        (fun l ↦ if ∀ i ∈ S, (freshRun G l freshInit i).1 = 0 then (1 : ℝ) else 0) m := (rfl)

lemma fwdCutDiscreteCoeff_zero (rate : ℝ) (S : Finset V) :
    fwdCutDiscreteCoeff G rate S 0 = 1 := by
  rw [fwdCutDiscreteCoeff_def, discreteJumpCoeff_zero, freshRun_nil]
  simp [freshInit_apply]

lemma fwdCutDiscreteCoeff_abs_le [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (m : ℕ) :
    |fwdCutDiscreteCoeff G rate S m| ≤ 1 := by
  have : Nonempty (FwdEdge G) := ⟨FwdEdge.fromSource G (Classical.arbitrary V)⟩
  exact discreteJumpCoeff_abs_le (fwdEdgeRate G rate) (fwdEdgeRate_pos G hrate) _ 1
    (fun l ↦ by split_ifs <;> norm_num) m

/-- Forward survival probability $\mathbb{P}_{\mathrm{fwd}}(\forall i \in S,\, N_i(t) = 0)$ that
no vertex in `S : Finset V` has received a fresh packet by time `t : ℝ≥0`. -/
noncomputable def fwdCutSurvProb (rate : ℝ) (S : Finset V) (t : ℝ≥0) : ℝ :=
  (forwardPoissonMeasure G rate).real
    {η | ∀ i ∈ S, (freshRun G (orderedTimedEvents G t η) freshInit i).1 = 0}

lemma fwdCutSurvProb_def (rate : ℝ) (S : Finset V) (t : ℝ≥0) :
    fwdCutSurvProb G rate S t =
      (forwardPoissonMeasure G rate).real
        {η | ∀ i ∈ S, (freshRun G (orderedTimedEvents G t η) freshInit i).1 = 0} := (rfl)

/-- **Poisson Uniformization of Forward Subset Survival**:
expresses `fwdCutSurvProb G rate S t` as a convergent Poisson series with coefficients
`fwdCutDiscreteCoeff G rate S m`. -/
theorem fwdCutSurvProb_eq_tsum_poisson [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (t : ℝ≥0) :
    fwdCutSurvProb G rate S t =
      ∑' m : ℕ,
        Real.exp (-(fwdTotalRate G rate * (t : ℝ))) *
          ((fwdTotalRate G rate * (t : ℝ)) ^ m / (m ! : ℝ)) *
          fwdCutDiscreteCoeff G rate S m := by
  let f : List (ℝ≥0 × FwdEdge G) → ℝ :=
    fun l ↦ if ∀ i ∈ S, (freshRun G l freshInit i).1 = 0 then 1 else 0
  have hf_bound : ∀ l, |f l| ≤ 1 := fun l ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hf_scale : ∀ gtime : ℝ≥0 → ℝ≥0, gtime 0 = 0 → StrictMono gtime →
      ∀ l, f (l.map fun p ↦ (gtime p.1, p.2)) = f l := by
    intro gtime hg0 hg l
    have hrun := (freshRun_map_time_freshInit G gtime hg0 hg l).2
    dsimp only [f]
    simp_rw [hrun]
  have hf_meas : ∀ s : ℝ≥0,
      Measurable fun η : FwdEdge G → Measure ℝ≥0 ↦ f (orderedChannelEventsOn 0 s η) := by
    intro s
    have hset : MeasurableSet
        {η : FwdEdge G → Measure ℝ≥0 |
          ∀ i ∈ S, (freshRun G (orderedChannelEventsOn 0 s η) freshInit i).1 = 0} := by
      have heq :
          {η : FwdEdge G → Measure ℝ≥0 |
            ∀ i ∈ S, (freshRun G (orderedChannelEventsOn 0 s η) freshInit i).1 = 0} =
            ⋂ i ∈ S, {η | (freshRun G (orderedTimedEventsOn G 0 s η) freshInit i).1 = 0} := by
        ext η
        simp [orderedChannelEventsOn_fwdEdge_eq]
      rw [heq]
      exact Finset.measurableSet_biInter S fun i _ ↦
        (measurable_freshRun_orderedTimedEventsOn G 0 s i).1 (measurableSet_singleton 0)
    have hfun : (fun η : FwdEdge G → Measure ℝ≥0 ↦ f (orderedChannelEventsOn 0 s η)) =
        Set.indicator {η | ∀ i ∈ S,
          (freshRun G (orderedChannelEventsOn 0 s η) freshInit i).1 = 0} 1 := by
      ext η; simp [f, Set.indicator_apply]
    rw [hfun]
    exact measurable_const.indicator hset
  have : Nonempty (FwdEdge G) := ⟨FwdEdge.fromSource G (Classical.arbitrary V)⟩
  have hmain := integral_orderedChannelEventsOn_poissonPiMeasure
    (fwdEdgeRate G rate) (fwdEdgeRate_pos G hrate) f 1 hf_bound hf_scale hf_meas t
  have hset : MeasurableSet
      {η : FwdEdge G → Measure ℝ≥0 |
        ∀ i ∈ S, (freshRun G (orderedTimedEvents G t η) freshInit i).1 = 0} := by
    have heq :
        {η : FwdEdge G → Measure ℝ≥0 |
          ∀ i ∈ S, (freshRun G (orderedTimedEvents G t η) freshInit i).1 = 0} =
          ⋂ i ∈ S, {η | (freshRun G (orderedTimedEventsOn G 0 t η) freshInit i).1 = 0} := by
      ext η; simp [orderedTimedEvents_def]
    rw [heq]
    exact Finset.measurableSet_biInter S fun i _ ↦
      (measurable_freshRun_orderedTimedEventsOn G 0 t i).1 (measurableSet_singleton 0)
  have hlhs : (∫ η : FwdEdge G → Measure ℝ≥0, f (orderedChannelEventsOn 0 t η)
      ∂(poissonPiMeasure (fwdEdgeRate G rate))) = fwdCutSurvProb G rate S t := by
    rw [← forwardPoissonMeasure_eq_poissonPiMeasure, fwdCutSurvProb_def,
      ← integral_indicator_one hset]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    simp only [f, orderedChannelEventsOn_fwdEdge_eq, orderedTimedEvents_def, Set.indicator_apply,
      Set.mem_ofPred_eq, Pi.one_apply]
  rw [hlhs] at hmain
  have hcoeff : ∀ m : ℕ, discreteJumpCoeff (fwdEdgeRate G rate) f m =
      fwdCutDiscreteCoeff G rate S m := fun m ↦ by
    rw [fwdCutDiscreteCoeff_def]
  simp_rw [← fwdTotalRate_def, hcoeff] at hmain
  exact hmain

omit [Fintype V] in
private lemma ite_update_ts_zero_eq_of_notMem {st : V → FreshNodeState} {S : Finset V}
    {v : V} (hv : v ∉ S) (c : Prop) [Decidable c] (val : FreshNodeState) :
    (∀ i ∈ S, ((if c then Function.update st v val else st) i).1 = 0) ↔
      (∀ i ∈ S, (st i).1 = 0) := by
  constructor <;> intro h i hi
  · have hne : i ≠ v := fun heq ↦ hv (heq ▸ hi)
    have h1 := h i hi
    split_ifs at h1 with hc
    · simpa [Function.update_of_ne hne] using h1
    · exact h1
  · have hne : i ≠ v := fun heq ↦ hv (heq ▸ hi)
    split_ifs with hc
    · simp [Function.update_of_ne hne, h i hi]
    · exact h i hi

/-- **5-Case Forward Step Recurrence for `fwdCutDiscreteCoeff`**:
$$\mathrm{fwdTotalRate}\cdot a_{m + 1}(S) =
  (\mathrm{fwdTotalRate} - R_S)\, a_m(S) +
    \sum_{e \in \partial_{\mathrm{int}}(S)} r_e \, a_m(S \cup \{\mathrm{head}(e)\}).$$ -/
theorem fwdCutDiscreteCoeff_succ [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (m : ℕ) :
    fwdTotalRate G rate * fwdCutDiscreteCoeff G rate S (m + 1) =
      (fwdTotalRate G rate - cutTotalRate G rate S) * fwdCutDiscreteCoeff G rate S m +
        ∑ e ∈ cutOutIntEdges G S,
          auxEdgeRate G rate e *
            (match e.val.2 with
             | none => 0
             | some v => fwdCutDiscreteCoeff G rate (insert v S) m) := by
  let R := fwdTotalRate G rate
  have hR_pos : 0 < R := fwdTotalRate_pos G hrate
  let eqv : (Fin (m + 1) → FwdEdge G) ≃ (Fin m → FwdEdge G) × FwdEdge G :=
    { toFun := fun es ↦ (fun j ↦ es j.castSucc, es (Fin.last m))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun es ↦ Fin.snoc_init_self es
      right_inv := fun p ↦ by ext <;> simp }
  have hcoeff_split : fwdCutDiscreteCoeff G rate S (m + 1) =
      ∑ e : FwdEdge G, (fwdEdgeRate G rate e / R) *
        discreteJumpCoeff (fwdEdgeRate G rate) (fun l ↦
          if ∀ i ∈ S, (freshStep G (freshRun G l freshInit) (((m : ℝ≥0) + 1), e) i).1 = 0 then
            (1 : ℝ) else 0) m := by
    rw [fwdCutDiscreteCoeff_def, discreteJumpCoeff_def]
    rw [Fintype.sum_equiv eqv _ (fun p ↦
        (fwdEdgeRate G rate p.2 / R) *
          ((∏ j : Fin m, fwdEdgeRate G rate (p.1 j) / R) *
            if ∀ i ∈ S,
              (freshStep G (freshRun G
                (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), p.1 j)) freshInit)
                (((m : ℝ≥0) + 1), p.2) i).1 = 0 then (1 : ℝ) else 0)) ?_]
    · rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [discreteJumpCoeff_def]
      simp_rw [← fwdTotalRate_def]
      rfl
    · intro es
      rw [← fwdTotalRate_def]
      change (∏ j : Fin (m + 1), fwdEdgeRate G rate (es j) / R) *
          (if ∀ i ∈ S, (freshRun G (List.ofFn fun j : Fin (m + 1) ↦
            (((j.1 : ℝ≥0) + 1), es j)) freshInit i).1 = 0 then (1 : ℝ) else 0) =
        (fwdEdgeRate G rate (es (Fin.last m)) / R) *
          ((∏ j : Fin m, fwdEdgeRate G rate (es j.castSucc) / R) *
            if ∀ i ∈ S,
              (freshStep G (freshRun G
                (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es j.castSucc)) freshInit)
                (((m : ℝ≥0) + 1), es (Fin.last m)) i).1 = 0 then (1 : ℝ) else 0)
      rw [Fin.prod_univ_castSucc]
      have hrun_eq :
          freshRun G (List.ofFn fun j : Fin (m + 1) ↦ (((j.1 : ℝ≥0) + 1), es j)) freshInit =
            freshStep G (freshRun G
              (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es j.castSucc)) freshInit)
              (((m : ℝ≥0) + 1), es (Fin.last m)) := by
        rw [List.ofFn_succ', List.concat_eq_append, freshRun_append, freshRun_cons, freshRun_nil]
        rfl
      rw [hrun_eq]
      ring
  have hstep_case : ∀ (e : FwdEdge G),
      discreteJumpCoeff (fwdEdgeRate G rate) (fun l ↦
        if ∀ i ∈ S, (freshStep G (freshRun G l freshInit) (((m : ℝ≥0) + 1), e) i).1 = 0 then
          (1 : ℝ) else 0) m =
      if fwdToAux G e ∈ cutOutEdges G S then
        match (fwdToAux G e).val.2 with
        | none => 0
        | some u => fwdCutDiscreteCoeff G rate (insert u S) m
      else fwdCutDiscreteCoeff G rate S m := by
    intro e
    refine fwdEdge_cases G (P := fun e ↦
      discreteJumpCoeff (fwdEdgeRate G rate) (fun l ↦
        if ∀ i ∈ S, (freshStep G (freshRun G l freshInit) (((m : ℝ≥0) + 1), e) i).1 = 0 then
          (1 : ℝ) else 0) m =
      if fwdToAux G e ∈ cutOutEdges G S then
        match (fwdToAux G e).val.2 with
        | none => 0
        | some u => fwdCutDiscreteCoeff G rate (insert u S) m
      else fwdCutDiscreteCoeff G rate S m) ?_ ?_ e
    · intro v
      rw [fwdToAux_fromSource, AuxEdge.toSource_val]
      by_cases hv : v ∈ S
      · have hmem : AuxEdge.toSource G v ∈ cutOutEdges G S := toSource_mem_cutOutEdges G hv
        rw [ite_eq_left hmem]
        simp only [discreteJumpCoeff_def, freshStep_fromSource]
        refine Finset.sum_eq_zero fun es' _ ↦ ?_
        have hle_m : ∀ w, (freshRun G (List.ofFn fun j : Fin m ↦
            (((j.1 : ℝ≥0) + 1), es' j)) freshInit w).1 ≤ (m : ℝ) := by
          refine freshRun_ts_le_max G _ freshInit m (fun _ ↦ Nat.cast_nonneg m) fun ev hev ↦ ?_
          rw [List.mem_ofFn] at hev
          rcases hev with ⟨j, rfl⟩
          simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
          exact_mod_cast j.isLt
        let st := freshRun G (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es' j)) freshInit
        have hlt_m : (st v).1 < ((m : ℝ) + 1) :=
          lt_of_le_of_lt (hle_m v) (lt_add_one (m : ℝ))
        have hcond : (st v).1 < ((((m : ℝ≥0) + 1 : ℝ≥0) : ℝ)) := by
          simpa using hlt_m
        have hnot : ¬ ∀ i ∈ S,
            ((if (st v).1 < ((((m : ℝ≥0) + 1 : ℝ≥0) : ℝ))
              then Function.update st v (((((m : ℝ≥0) + 1 : ℝ≥0) : ℝ), 1)) else st) i).1 = 0 := by
          intro hforall
          have hv0 := hforall v hv
          rw [ite_eq_left hcond, Function.update_self] at hv0
          simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at hv0
          linarith
        change (∏ j : Fin m, fwdEdgeRate G rate (es' j) / ∑ e, fwdEdgeRate G rate e) *
          (if ∀ i ∈ S, ((if (st v).1 < ((((m : ℝ≥0) + 1 : ℝ≥0) : ℝ))
            then Function.update st v (((((m : ℝ≥0) + 1 : ℝ≥0) : ℝ), 1)) else st) i).1 = 0
            then (1 : ℝ) else 0) = 0
        rw [ite_eq_right hnot, mul_zero]
      · have hnmem : AuxEdge.toSource G v ∉ cutOutEdges G S := by
          rw [mem_cutOutEdges_iff]
          rintro ⟨⟨u, huS, hu_eq⟩, _⟩
          have huv : u = v := Option.some.inj (by simpa using hu_eq.symm)
          exact hv (huv ▸ huS)
        rw [ite_eq_right hnmem, fwdCutDiscreteCoeff_def, discreteJumpCoeff_def,
          discreteJumpCoeff_def]
        refine Finset.sum_congr rfl fun es' _ ↦ ?_
        congr 1
        simp only [freshStep_fromSource]
        have hiff := ite_update_ts_zero_eq_of_notMem hv
          ((freshRun G (List.ofFn fun j : Fin m ↦
            (((j.1 : ℝ≥0) + 1), es' j)) freshInit v).1 < ((((m : ℝ≥0) + 1 : ℝ≥0) : ℝ)))
          (((((m : ℝ≥0) + 1 : ℝ≥0) : ℝ), 1))
          (st := freshRun G (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es' j)) freshInit)
        exact if_congr hiff rfl rfl
    · intro u v hadj
      rw [fwdToAux_internal]
      by_cases hv : v ∈ S
      · by_cases hu : u ∈ S
        · have hnmem : AuxEdge.internal hadj.symm ∉ cutOutEdges G S := by
            rw [mem_cutOutEdges_iff]
            intro h
            exact h.2 u hu (by simp)
          rw [ite_eq_right hnmem, fwdCutDiscreteCoeff_def, discreteJumpCoeff_def,
            discreteJumpCoeff_def]
          refine Finset.sum_congr rfl fun es' _ ↦ ?_
          congr 1
          simp only [freshStep_internal]
          let st := freshRun G (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es' j)) freshInit
          have hnn : ∀ w, 0 ≤ (st w).1 :=
            freshRun_ts_nonneg G _ freshInit (fun _ ↦ le_rfl)
          have hiff :
              (∀ i ∈ S, ((if (st v).1 < (st u).1 then
                  Function.update st v ((st u).1, (st u).2 + 1) else st) i).1 = 0) ↔
                (∀ i ∈ S, (st i).1 = 0) := by
            constructor
            · intro h i hi
              by_cases hiv : i = v
              · subst hiv
                have hv0 := h i hi
                split_ifs at hv0 with hlt
                · rw [Function.update_self] at hv0
                  have hlt' : (st i).1 < (st u).1 := hlt
                  linarith [hnn i]
                · exact hv0
              · have hi0 := h i hi
                split_ifs at hi0 with hlt
                · simpa [Function.update_of_ne hiv] using hi0
                · exact hi0
            · intro h i hi
              have hnot : ¬ (st v).1 < (st u).1 := by rw [h v hv, h u hu]; exact lt_irrefl 0
              rw [ite_eq_right hnot]
              exact h i hi
          exact if_congr hiff rfl rfl
        · have hmem : AuxEdge.internal hadj.symm ∈ cutOutEdges G S := by
            rw [mem_cutOutEdges_iff]
            refine ⟨⟨v, hv, rfl⟩, fun z hz hval ↦ ?_⟩
            have hzu : u = z := Option.some.inj (by simpa using hval)
            exact hu (hzu ▸ hz)
          rw [ite_eq_left hmem]
          simp only [AuxEdge.internal_val, fwdCutDiscreteCoeff_def, discreteJumpCoeff_def]
          refine Finset.sum_congr rfl fun es' _ ↦ ?_
          congr 1
          simp only [freshStep_internal]
          let st := freshRun G (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es' j)) freshInit
          have hnn : ∀ w, 0 ≤ (st w).1 :=
            freshRun_ts_nonneg G _ freshInit (fun _ ↦ le_rfl)
          have hiff :
              (∀ i ∈ S, ((if (st v).1 < (st u).1 then
                  Function.update st v ((st u).1, (st u).2 + 1) else st) i).1 = 0) ↔
                (∀ i ∈ insert u S, (st i).1 = 0) := by
            constructor
            · intro h i hi
              rcases Finset.mem_insert.mp hi with rfl | hiS
              · have hv0 := h v hv
                split_ifs at hv0 with hlt
                · simpa [Function.update_self] using hv0
                · linarith [not_lt.mp hlt, hnn i, hv0]
              · by_cases hiv : i = v
                · subst hiv
                  have hv0 := h i hiS
                  split_ifs at hv0 with hlt
                  · rw [Function.update_self] at hv0
                    linarith [hnn i, hlt]
                  · exact hv0
                · have hi0 := h i hiS
                  split_ifs at hi0 with hlt
                  · simpa [Function.update_of_ne hiv] using hi0
                  · exact hi0
            · intro h i hi
              have hnot : ¬ (st v).1 < (st u).1 := by
                rw [h v (Finset.mem_insert_of_mem hv), h u (Finset.mem_insert_self u S)]
                exact lt_irrefl 0
              rw [ite_eq_right hnot]
              exact h i (Finset.mem_insert_of_mem hi)
          exact if_congr hiff rfl rfl
      · have hnmem : AuxEdge.internal hadj.symm ∉ cutOutEdges G S := by
          rw [mem_cutOutEdges_iff]
          rintro ⟨⟨w, hwS, hw_eq⟩, _⟩
          have hwv : w = v := Option.some.inj (by simpa using hw_eq.symm)
          exact hv (hwv ▸ hwS)
        rw [ite_eq_right hnmem, fwdCutDiscreteCoeff_def, discreteJumpCoeff_def,
          discreteJumpCoeff_def]
        refine Finset.sum_congr rfl fun es' _ ↦ ?_
        congr 1
        simp only [freshStep_internal]
        let st := freshRun G (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es' j)) freshInit
        have hiff := ite_update_ts_zero_eq_of_notMem hv ((st v).1 < (st u).1)
          ((st u).1, (st u).2 + 1) (st := st)
        exact if_congr hiff rfl rfl
  change R * fwdCutDiscreteCoeff G rate S (m + 1) = _
  rw [hcoeff_split]
  simp_rw [hstep_case, Finset.mul_sum]
  have hmul_div : ∀ e : FwdEdge G,
      R * (fwdEdgeRate G rate e / R *
        (if fwdToAux G e ∈ cutOutEdges G S then
            match (fwdToAux G e).val.2 with
            | none => 0
            | some u => fwdCutDiscreteCoeff G rate (insert u S) m
          else fwdCutDiscreteCoeff G rate S m)) =
      auxEdgeRate G rate (fwdToAux G e) *
        (if fwdToAux G e ∈ cutOutEdges G S then
            match (fwdToAux G e).val.2 with
            | none => 0
            | some u => fwdCutDiscreteCoeff G rate (insert u S) m
          else fwdCutDiscreteCoeff G rate S m) := by
    intro e
    rw [fwdEdgeRate_eq_auxEdgeRate, ← mul_assoc, mul_div_cancel₀ _ hR_pos.ne']
  simp_rw [hmul_div]
  rw [Fintype.sum_equiv (fwdToAux G) _ (fun a : AuxEdge G ↦
      auxEdgeRate G rate a *
        (if a ∈ cutOutEdges G S then
            match a.val.2 with
            | none => 0
            | some u => fwdCutDiscreteCoeff G rate (insert u S) m
          else fwdCutDiscreteCoeff G rate S m)) (fun _ ↦ rfl)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (AuxEdge G))
    (· ∈ cutOutEdges G S)]
  have hflt1 : Finset.univ.filter (· ∈ cutOutEdges G S) = cutOutEdges G S := by
    ext e; simp
  have hflt2 : Finset.univ.filter (· ∉ cutOutEdges G S) =
      (Finset.univ : Finset (AuxEdge G)) \ cutOutEdges G S := by
    ext e; simp
  rw [hflt1, hflt2]
  have hcut_sum :
      (∑ e ∈ cutOutEdges G S, auxEdgeRate G rate e *
          (if e ∈ cutOutEdges G S then
              match e.val.2 with
              | none => 0
              | some u => fwdCutDiscreteCoeff G rate (insert u S) m
            else fwdCutDiscreteCoeff G rate S m)) =
        ∑ e ∈ cutOutIntEdges G S, auxEdgeRate G rate e *
          (match e.val.2 with
           | none => 0
           | some v => fwdCutDiscreteCoeff G rate (insert v S) m) := by
    have h1 : ∀ e ∈ cutOutEdges G S,
        auxEdgeRate G rate e *
          (if e ∈ cutOutEdges G S then
              match e.val.2 with
              | none => 0
              | some u => fwdCutDiscreteCoeff G rate (insert u S) m
            else fwdCutDiscreteCoeff G rate S m) =
        auxEdgeRate G rate e *
          (match e.val.2 with
           | none => 0
           | some v => fwdCutDiscreteCoeff G rate (insert v S) m) := fun e he ↦ by
      rw [ite_eq_left he]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_sdiff (cutOutIntEdges_subset_cutOutEdges G S)]
    have hzero :
        (∑ e ∈ cutOutEdges G S \ cutOutIntEdges G S,
          auxEdgeRate G rate e *
            (match e.val.2 with
             | none => 0
             | some v => fwdCutDiscreteCoeff G rate (insert v S) m)) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
      have hnone : e.val.2 = none := by
        by_contra hne
        exact he2 ((mem_cutOutIntEdges_iff_mem_cutOutEdges_snd G e).mpr ⟨he1, hne⟩)
      simp [hnone]
    rw [hzero, zero_add]
  have hcomp_sum :
      (∑ e ∈ (Finset.univ : Finset (AuxEdge G)) \ cutOutEdges G S,
        auxEdgeRate G rate e *
          (if e ∈ cutOutEdges G S then
              match e.val.2 with
              | none => 0
              | some u => fwdCutDiscreteCoeff G rate (insert u S) m
            else fwdCutDiscreteCoeff G rate S m)) =
        (R - cutTotalRate G rate S) * fwdCutDiscreteCoeff G rate S m := by
    have h1 : ∀ e ∈ (Finset.univ : Finset (AuxEdge G)) \ cutOutEdges G S,
        auxEdgeRate G rate e *
          (if e ∈ cutOutEdges G S then
              match e.val.2 with
              | none => 0
              | some u => fwdCutDiscreteCoeff G rate (insert u S) m
            else fwdCutDiscreteCoeff G rate S m) =
        auxEdgeRate G rate e * fwdCutDiscreteCoeff G rate S m := fun e he ↦ by
      rw [ite_eq_right (Finset.mem_sdiff.mp he).2]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    congr 1
    have htot : ∑ e ∈ (Finset.univ : Finset (AuxEdge G)), auxEdgeRate G rate e = R := by
      rw [← Fintype.sum_equiv (fwdToAux G) _ _ (fun e ↦ fwdEdgeRate_eq_auxEdgeRate G rate e)]
      exact (fwdTotalRate_def G rate).symm
    have hsplit := Finset.sum_sdiff (cutOutEdges G S).subset_univ (f := auxEdgeRate G rate)
    rw [cutTotalRate_def G rate S]
    linarith
  rw [hcut_sum, hcomp_sum, add_comm]

end ForwardSubsetFlooding

end Papers.arxiv_2501_13086
