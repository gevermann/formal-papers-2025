module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kletzander, Tommaso Mannelli Mazzoli,
   Nysret Musliu, Pascal Van Hentenryck, "Integrating Column Generation and Large Neighborhood
   Search for Bus Driver Scheduling with Complex Break Constraints", arXiv:2505.02485v1,
   https://arxiv.org/abs/2505.02485v1, DOI: https://doi.org/10.1613/jair.1.19027. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02485.SubproblemDominance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subproblem Partitioning, Backward Cost Bound, and Exponential Arc Throttling

This module formalizes the graph-level pricing improvements in Sections 4.5.1–4.5.3 of
`arXiv:2505.02485v1` (`Subproblem Partitioning`, `Cost Bound`, and `Exponential Arc Throttling`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_02485.RestBreakRegime`, `shiftRegime`, `regimeCap`,
  `hasCenteredRest30_imp_hasRest30`, `unpaidCap_eq_regimeCap`,
  `allFeasibleShifts_partition_by_regime`: Disjoint three-way rest-break regime classification
  (`noRest30`, `uncenteredRest30`, `centeredRest30`) with unpaid caps `0`, `60`, and `90`.
* `Papers.arxiv_2505_02485.hasNoRest30Arc`, `IsNoRest30ValidLabel`, `AcceptsNoRest30Path`,
  `noRest30_subgraph_equivalence`: Sparse base-graph pricing without 30-minute rest arcs, ignoring
  all rest resources (`w < 360`, `cap = 0`, `ref = none`), and exact shift equivalence.
* `Papers.arxiv_2505_02485.AcceptsUncenteredGraphWalk`, `AcceptsCenteredGraphWalk`,
  `uncentered_subgraph_sound_and_exact`, `centered_subgraph_equivalence`,
  `partitioned_pricing_min_reducedCost_iff`, `staged_pricing_stopping_sound`: Soundness and
  exactness of the three-graph pricing decomposition (including the `bc30`-free `cap = 60` graph)
  and complexity-ordered staged multi-column stopping (`10`, `100`, `1000`).
* `Papers.arxiv_2505_02485.nodeRank`, `arcDeltaBeta`, `minSuffixDelta`, `nodeCostUpperBound`,
  `backward_cost_bound_discard_sound`, `exists_walk_eq_minSuffixDelta`: Exact backward dynamic
  programming reduced-cost upper bound on the acyclic RCSPP network, discarding soundness on both
  `RCSPPNode` and `ExtRCSPPNode`, and resource-unconstrained tightness.
* `Papers.arxiv_2505_02485.initArcThrottle`, `arcThrottleBound`, `hasThrottledArc`,
  `pure_30min_break_arcCost_le_initArcThrottle`, `hasThrottledArc_mono_stage`,
  `throttled_extWalk_sound`, `exists_stage_all_arcs_unthrottled`: Exponential arc-cost throttling
  (`100 * 2^k`), 30-minute break calibration, stage monotonicity, heuristic column soundness, and
  finite completeness.

## Source correspondence

* Section 4.5.1 (`Subproblem Partitioning`, `main_arxiv.tex` lines 711–722): `RestBreakRegime`,
  `hasNoRest30Arc`, `noRest30_subgraph_equivalence`, `uncentered_subgraph_sound_and_exact`,
  `centered_subgraph_equivalence`, `stagedColumnThreshold`, `staged_pricing_stopping_sound`.
* Section 4.5.2 (`Cost Bound`, `main_arxiv.tex` lines 723–726): `minSuffixDelta`,
  `nodeCostUpperBound`, `backward_cost_bound_discard_sound`, `exists_walk_eq_minSuffixDelta`.
* Section 4.5.3 (`Exponential Arc Throttling`, `main_arxiv.tex` lines 727–732): `initArcThrottle`,
  `arcThrottleBound`, `hasThrottledArc`, `pure_30min_break_arcCost_le_initArcThrottle`,
  `throttled_extWalk_sound`, `exists_stage_all_arcs_unthrottled`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02485

/-! ### 1. Subproblem Partitioning and Staged Multi-Column Pricing (Section 4.5.1) -/

/-- Disjoint three-way rest-break regime classified by the existence and centering of a 30-minute
rest break. -/
inductive RestBreakRegime : Type
  /-- No consecutive leg transition has at least 30 minutes of rest (`unpaidCap = 0`). -/
  | noRest30 : RestBreakRegime
  /-- At least one 30-minute rest break exists, none centered outside 3h boundaries (`60`). -/
  | uncenteredRest30 : RestBreakRegime
  /-- At least one centered 30-minute rest break exists (`unpaidCap = 90`). -/
  | centeredRest30 : RestBreakRegime
  deriving DecidableEq

/-- Unpaid-rest cap (`0`, `60`, or `90` minutes) associated with each `RestBreakRegime`. -/
@[simp] def regimeCap : RestBreakRegime → ℝ
  | .noRest30 => 0
  | .uncenteredRest30 => 60
  | .centeredRest30 => 90

/-- Every centered 30-minute rest break (`30 ≤ shiftPairTrimmedRest3h`) is in particular a
30-minute rest break (`30 ≤ legRest`), because boundary trimming only subtracts nonnegative
overlaps. -/
theorem hasCenteredRest30_imp_hasRest30 {I : BDSPInstance} {s : Finset I.legs}
    (hc : hasCenteredRest30 I s) : hasRest30 I s := by
  obtain ⟨p, hp, h30⟩ := (hasCenteredRest30_def I s).mp hc
  refine (hasRest30_def I s).mpr ⟨p, hp, ?_⟩
  have htrim : shiftPairTrimmedRest3h I s p =
      windowTrimmedRest 180 (p.1.1.endTime - shiftStartTime I s) p.1.1.endTime
        (legRest I p.1.1 p.2.1) (shiftLastLegEnd I s) := rfl
  rw [htrim, windowTrimmedRest_def] at h30
  linarith [le_max_right (180 - (p.1.1.endTime - shiftStartTime I s)) 0,
    le_max_right (p.1.1.endTime + legRest I p.1.1 p.2.1 - (shiftLastLegEnd I s - 180)) 0]

/-- Canonical rest-break regime assigned to any shift `s : Finset I.legs`. -/
noncomputable def shiftRegime (I : BDSPInstance) (s : Finset I.legs) : RestBreakRegime := by
  classical
  exact if ¬ hasRest30 I s then .noRest30
    else if hasCenteredRest30 I s then .centeredRest30 else .uncenteredRest30

/-- Exact agreement between `unpaidCap I s` and `regimeCap (shiftRegime I s)`. -/
theorem unpaidCap_eq_regimeCap (I : BDSPInstance) (s : Finset I.legs) :
    unpaidCap I s = regimeCap (shiftRegime I s) := by
  classical
  by_cases h30 : hasRest30 I s
  · by_cases hc30 : hasCenteredRest30 I s
    · rw [unpaidCap_eq_ninety_of_centered h30 hc30]
      simp [shiftRegime, h30, hc30]
    · rw [unpaidCap_eq_sixty_of_uncentered h30 hc30]
      simp [shiftRegime, h30, hc30]
  · rw [unpaidCap_eq_zero_of_not_hasRest30 h30]
    simp [shiftRegime, h30]

/-- Disjoint three-way partition of `allFeasibleShifts I` by `shiftRegime`. -/
theorem allFeasibleShifts_partition_by_regime (I : BDSPInstance) :
    let F := allFeasibleShifts I
    let F0 := by classical exact F.filter (fun s => shiftRegime I s = .noRest30)
    let F60 := by classical exact F.filter (fun s => shiftRegime I s = .uncenteredRest30)
    let F90 := by classical exact F.filter (fun s => shiftRegime I s = .centeredRest30)
    Disjoint F0 F60 ∧ Disjoint F0 F90 ∧ Disjoint F60 F90 ∧ F0 ∪ F60 ∪ F90 = F := by
  classical
  intro F F0 F60 F90
  refine ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by cases h1.symm.trans h2),
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by cases h1.symm.trans h2),
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by cases h1.symm.trans h2), ?_⟩
  ext s
  simp only [F0, F60, F90, Finset.mem_union, Finset.mem_filter]
  rcases h : shiftRegime I s with _ | _ | _ <;> tauto

/-- Sparse base-graph arc relation for the No-30-minute-rest subproblem: removes all arcs with
`arcRest ≥ 30` directly on `RCSPPNode I` without requiring the 3-hour shift-end graph extension. -/
def hasNoRest30Arc (I : BDSPInstance) (u v : RCSPPNode I) : Prop :=
  hasRCSPPArc I u v ∧ arcRest I u v < 30

theorem hasNoRest30Arc_def (I : BDSPInstance) (u v : RCSPPNode I) :
    hasNoRest30Arc I u v ↔ hasRCSPPArc I u v ∧ arcRest I u v < 30 := by rfl

/-- Shift paths in the sparse No-30-minute-rest base graph. -/
def IsNoRest30ShiftPath (I : BDSPInstance) (legs : List I.legs) : Prop :=
  (shiftPathNodes I legs).IsChain (hasNoRest30Arc I)

/-- Rest-ignoring label validity for the No-30-minute-rest subproblem: unpaid rest is guaranteed to
be `0`, so all rest-break resources (`r, b30, u, bc30`) are ignored and only `d, s, dc, w` are
checked (`w < restThreshold1 = 360`). -/
def IsNoRest30ValidLabel (x : RCSPPLabel) : Prop :=
  x.d ≤ maxDrive ∧ x.s ≤ maxSpan ∧ x.dc ≤ maxDriveBlock ∧ x.w < restThreshold1

theorem isNoRest30ValidLabel_def (x : RCSPPLabel) :
    IsNoRest30ValidLabel x ↔
      x.d ≤ maxDrive ∧ x.s ≤ maxSpan ∧ x.dc ≤ maxDriveBlock ∧ x.w < restThreshold1 := by rfl

/-- Conjunction of `IsNoRest30ValidLabel` at every node visited along `u :: vs`. -/
def AllLabelsNoRest30Valid {Node : Type*} (step : Node → Node → RCSPPLabel → RCSPPLabel) :
    Node → List Node → RCSPPLabel → Prop
  | _, [], x => IsNoRest30ValidLabel x
  | u, v :: vs, x => IsNoRest30ValidLabel x ∧ AllLabelsNoRest30Valid step v vs (step u v x)

/-- Acceptance of a leg sequence `legs` in the sparse No-30-minute-rest base graph (`cap = 0`,
`ref = none`, checking only `IsNoRest30ValidLabel`). -/
def AcceptsNoRest30Path (I : BDSPInstance) (dual : I.legs → ℝ) (legs : List I.legs) : Prop :=
  IsNoRest30ShiftPath I legs ∧
    AllLabelsNoRest30Valid (extendLabel I 0 dual none) .source
      (legs.map RCSPPNode.leg ++ [RCSPPNode.target]) initLabel

private theorem legs_chain_noRest30_iff {I : BDSPInstance} :
    ∀ (cur : I.legs) (rest : List I.legs),
      ((cur :: rest).map RCSPPNode.leg ++ [RCSPPNode.target]).IsChain (hasNoRest30Arc I) ↔
        (cur :: rest).IsChain (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1) ∧
          ∀ p ∈ (cur :: rest).zip rest, ¬ (30 ≤ legRest I p.1.1 p.2.1)
  | cur, [] => by
      simp only [List.map_singleton, List.singleton_append, List.isChain_cons_cons,
        List.isChain_singleton, List.zip_nil_right, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true, hasNoRest30Arc_def, hasRCSPPArc_leg_target, arcRest_leg_target]
      norm_num
  | cur, nxt :: tl => by
      rw [List.map_cons, List.map_cons, List.cons_append, List.cons_append,
        List.isChain_cons_cons, ← List.cons_append, ← List.map_cons,
        legs_chain_noRest30_iff nxt tl, List.isChain_cons_cons, List.zip_cons_cons,
        hasNoRest30Arc_def, hasRCSPPArc_leg_leg, arcRest_leg_leg]
      simp only [List.mem_cons, forall_eq_or_imp, not_le]
      tauto

/-- `IsNoRest30ShiftPath I legs` holds iff `legs` is a valid shift path whose shift has no
30-minute rest break (`¬ hasRest30 I legs.toFinset`). -/
theorem isNoRest30ShiftPath_iff (I : BDSPInstance) (legs : List I.legs) :
    IsNoRest30ShiftPath I legs ↔ IsRCSPPShiftPath I legs ∧ ¬ hasRest30 I legs.toFinset := by
  cases legs with
  | nil =>
      constructor
      · intro h
        rw [IsNoRest30ShiftPath, shiftPathNodes_def] at h
        simp only [List.map_nil, List.nil_append, List.isChain_cons_cons, hasNoRest30Arc_def,
          not_hasRCSPPArc_source_target, false_and] at h
      · rintro ⟨hp, _⟩; exact absurd rfl ((isRCSPPShiftPath_def I []).mp hp).1
  | cons l₀ rest =>
      have hsrc : hasNoRest30Arc I .source (.leg l₀) := by
        rw [hasNoRest30Arc_def, hasRCSPPArc_source_leg, arcRest_source_leg]; norm_num
      constructor
      · intro h
        rw [IsNoRest30ShiftPath, shiftPathNodes_def, List.map_cons, List.cons_append,
          List.isChain_cons_cons] at h
        obtain ⟨hc, hno⟩ := (legs_chain_noRest30_iff l₀ rest).mp h.2
        have hp : IsRCSPPShiftPath I (l₀ :: rest) :=
          (isRCSPPShiftPath_def I _).mpr ⟨List.cons_ne_nil _ _, hc⟩
        have hlist := shiftLegList_toFinset_of_isRCSPPShiftPath hp
        refine ⟨hp, fun hr => ?_⟩
        obtain ⟨p, hp_mem, h30⟩ := (hasRest30_def I _).mp hr
        rw [shiftConsecPairs_def, hlist, List.tail_cons] at hp_mem
        exact hno p hp_mem h30
      · rintro ⟨hp, hnr⟩
        obtain ⟨_, hc⟩ := (isRCSPPShiftPath_def I _).mp hp
        have hlist := shiftLegList_toFinset_of_isRCSPPShiftPath hp
        rw [IsNoRest30ShiftPath, shiftPathNodes_def, List.map_cons, List.cons_append,
          List.isChain_cons_cons]
        refine ⟨hsrc, (legs_chain_noRest30_iff l₀ rest).mpr ⟨hc, fun p hp_mem h30 => hnr ?_⟩⟩
        refine (hasRest30_def I _).mpr ⟨p, ?_, h30⟩
        rw [shiftConsecPairs_def, hlist, List.tail_cons]; exact hp_mem

private def SameCoreAtZero (x y : RCSPPLabel) : Prop :=
  x.d = y.d ∧ x.s = y.s ∧ x.dc = y.dc ∧ x.b15 = y.b15 ∧ x.b20 = y.b20 ∧
    x.w = y.w ∧ x.r = y.r ∧ x.b30 = y.b30 ∧ x.u = 0 ∧ y.u = 0 ∧
    x.cost' = y.cost' ∧ x.cost = y.cost

private theorem unpaidStep_nonneg' (r : ℝ) : 0 ≤ unpaidStep r := by
  classical
  change 0 ≤ if 15 ≤ r then r else 0; split_ifs with h <;> linarith

private theorem extendLabel_cap_zero_sameCore {I : BDSPInstance} (dual : I.legs → ℝ)
    (ref₁ ref₂ : Option ℝ) {u v : RCSPPNode I} (harc : hasRCSPPArc I u v)
    {x y : RCSPPLabel} (hxy : SameCoreAtZero x y) :
    SameCoreAtZero (extendLabel I 0 dual ref₁ u v x) (extendLabel I 0 dual ref₂ u v y) := by
  rcases hxy with ⟨hd, hs, hdc, hb15, hb20, hw, hr, hb30, hux, huy, hc', _⟩
  rcases u with _ | l₁ | _ <;> rcases v with _ | l₂ | _ <;> try exact False.elim harc
  · rw [extendLabel_source_leg, extendLabel_source_leg]
    dsimp only [SameCoreAtZero]
    rw [hux, huy, min_self]
    exact ⟨by rw [hd], by rw [hs], by rw [hdc], hb15, hb20, by rw [hw], by rw [hr], hb30,
      rfl, rfl, by rw [hc'], by rw [hc', hw]⟩
  · rw [extendLabel_leg_leg, extendLabel_leg_leg]
    have hu1 : min (x.u + unpaidStep (optWindowTrimmedRest 120 x.s l₁.1.endTime
        (legRest I l₁.1 l₂.1) ref₁)) 0 = 0 :=
      min_eq_right (by rw [hux, zero_add]; exact unpaidStep_nonneg' _)
    have hu2 : min (y.u + unpaidStep (optWindowTrimmedRest 120 y.s l₁.1.endTime
        (legRest I l₁.1 l₂.1) ref₂)) 0 = 0 :=
      min_eq_right (by rw [huy, zero_add]; exact unpaidStep_nonneg' _)
    dsimp only [SameCoreAtZero]
    rw [hu1, hu2, hux, huy]
    exact ⟨by rw [hd], by rw [hs], by rw [hb15, hb20, hdc], by rw [hb15, hb20],
      by rw [hb15, hb20], by rw [hw], by rw [hr], by rw [hb30], rfl, rfl,
      by rw [hc'], by rw [hc', hw]⟩
  · rw [extendLabel_leg_target, extendLabel_leg_target]
    dsimp only [SameCoreAtZero]
    rw [hux, huy, min_self]
    exact ⟨hd, by rw [hs], hdc, hb15, hb20, by rw [hw], by rw [hr], hb30,
      rfl, rfl, by rw [hc'], by rw [hc', hw]⟩

private theorem noRest30_walk_equiv {I : BDSPInstance} (dual : I.legs → ℝ) (ref : Option ℝ) :
    ∀ (u : RCSPPNode I) (vs : List (RCSPPNode I)) (x y : RCSPPLabel),
      (u :: vs).IsChain (hasRCSPPArc I) → SameCoreAtZero x y →
      let step0 := extendLabel I 0 dual none
      let stepR := extendLabel I 0 dual ref
      let zx := propagateWalk step0 u vs x
      let zy := propagateWalk stepR u vs y
      SameCoreAtZero zx zy ∧ y.w ≤ zy.w ∧
        (AllLabelsNoRest30Valid step0 u vs x ↔
          AllLabelsNodeValid stepR u vs y ∧ zy.w < restThreshold1)
  | u, [], x, y, _, hxy => by
      simp only [propagateWalk_nil, allLabelsNodeValid_nil, AllLabelsNoRest30Valid]
      refine ⟨hxy, le_rfl, ?_⟩
      rw [isNoRest30ValidLabel_def, isNodeValidLabel_def, hxy.1, hxy.2.1, hxy.2.2.1,
        hxy.2.2.2.2.2.1]
      have hrt1 : restThreshold1 ≤ maxWork := by simp; norm_num
      exact ⟨fun ⟨hd, hs, hdc, hw⟩ => ⟨⟨hd, hs, hdc, by linarith, fun h => by linarith⟩, hw⟩,
        fun ⟨⟨hd, hs, hdc, _, _⟩, hw⟩ => ⟨hd, hs, hdc, hw⟩⟩
  | u, v :: rest, x, y, hc, hxy => by
      obtain ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hc
      have hxy' := extendLabel_cap_zero_sameCore dual none ref huv hxy
      have hy_mono : y.w ≤ (extendLabel I 0 dual ref u v y).w :=
        (extendLabel_monotone_dsw (dual := dual) (ref := ref) huv
          (by linarith [hxy.2.2.2.2.2.2.2.2.2.1])).2.2
      obtain ⟨hcore, hw_rest, hiff⟩ := noRest30_walk_equiv dual ref v rest
        (extendLabel I 0 dual none u v x) (extendLabel I 0 dual ref u v y) hrest hxy'
      simp only [propagateWalk_cons, allLabelsNodeValid_cons, AllLabelsNoRest30Valid]
      refine ⟨hcore, le_trans hy_mono hw_rest, ?_⟩
      rw [hiff, isNoRest30ValidLabel_def, isNodeValidLabel_def, hxy.1, hxy.2.1, hxy.2.2.1,
        hxy.2.2.2.2.2.1]
      have hrt1 : restThreshold1 ≤ maxWork := by simp; norm_num
      exact ⟨fun ⟨⟨hd, hs, hdc, hw⟩, htl, hzw⟩ =>
          ⟨⟨⟨hd, hs, hdc, by linarith, fun h => by linarith⟩, htl⟩, hzw⟩,
        fun ⟨⟨⟨hd, hs, hdc, _, _⟩, htl⟩, hzw⟩ =>
          ⟨⟨hd, hs, hdc, by linarith⟩, htl, hzw⟩⟩

private theorem allLabelsNodeValid_propagateWalk {Node : Type*}
    (step : Node → Node → RCSPPLabel → RCSPPLabel) :
    ∀ (u : Node) (vs : List Node) (lbl : RCSPPLabel),
      AllLabelsNodeValid step u vs lbl → IsNodeValidLabel (propagateWalk step u vs lbl)
  | _, [], _, h => h
  | u, v :: tl, lbl, h => allLabelsNodeValid_propagateWalk step v tl (step u v lbl) h.2

private theorem noRest30_accepts_sound {I : BDSPInstance} {dual : I.legs → ℝ}
    {legs : List I.legs} (hacc0 : AcceptsNoRest30Path I dual legs) :
    IsFeasibleShift I legs.toFinset ∧ ¬ hasRest30 I legs.toFinset ∧
      (pathTargetLabel (extendLabel I 0 dual none) legs).cost =
        shiftReducedCost I dual legs.toFinset := by
  let t : Finset I.legs := legs.toFinset
  change IsFeasibleShift I t ∧ ¬ hasRest30 I t ∧
    (pathTargetLabel (extendLabel I 0 dual none) legs).cost = shiftReducedCost I dual t
  obtain ⟨hp, hnr⟩ := (isNoRest30ShiftPath_iff I legs).mp hacc0.1
  change ¬ hasRest30 I t at hnr
  have hlist : shiftLegList I t = legs := shiftLegList_toFinset_of_isRCSPPShiftPath hp
  obtain ⟨hs, hchain⟩ := (isRCSPPShiftPath_shiftLegList_iff I t).mp (hlist.symm ▸ hp)
  have hcap0 := unpaidCap_eq_zero_of_not_hasRest30 hnr
  have hc_nodes : (shiftPathNodes I legs).IsChain (hasRCSPPArc I) :=
    (shiftPathNodes_isChain_iff I legs).mpr hp
  rw [shiftPathNodes_def] at hc_nodes
  obtain ⟨hcore, _, hiff⟩ := noRest30_walk_equiv dual (some (shiftLastLegEnd I t)) .source
    (legs.map RCSPPNode.leg ++ [RCSPPNode.target]) initLabel initLabel hc_nodes
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hnv, hzw_lt⟩ := hiff.mp hacc0.2
  have htv : IsTargetValidLabel
      (pathTargetLabel (extendLabel I 0 dual (some (shiftLastLegEnd I t))) legs) := by
    rw [pathTargetLabel_def, isTargetValidLabel_def]
    have hnv_last := allLabelsNodeValid_propagateWalk _ _ _ _ hnv
    have hrt2 : restThreshold1 ≤ restThreshold2 := by simp; norm_num
    exact ⟨hnv_last, fun h => by linarith, fun h => by linarith⟩
  obtain ⟨_, _, _, _, hzc, hfeas_iff⟩ := pathTargetLabel_eq_shift_and_accepts_iff hs hchain dual
  have hacc : AcceptsShiftPath
      (extendLabel I (unpaidCap I t) dual (some (shiftLastLegEnd I t))) (shiftLegList I t) := by
    rw [hlist, hcap0, acceptsShiftPath_def]; exact ⟨hnv, htv⟩
  refine ⟨hfeas_iff.mp hacc, hnr, ?_⟩
  rw [hcap0, hlist, pathTargetLabel_def] at hzc
  rw [pathTargetLabel_def, hcore.2.2.2.2.2.2.2.2.2.2.2, shiftReducedCost_def]; exact hzc

/-- Exact pricing equivalence for the sparse No-30-minute-rest base graph: `s` is a feasible shift
with no 30-minute rest break iff its leg path is accepted on the sparse base graph (`cap = 0`,
`ref = none`, ignoring all rest resources), with terminal cost equal to
`shiftReducedCost I dual s`. -/
theorem noRest30_subgraph_equivalence (I : BDSPInstance) (dual : I.legs → ℝ)
    (s : Finset I.legs) :
    (IsFeasibleShift I s ∧ ¬ hasRest30 I s) ↔
      ∃ legs : List I.legs, legs.toFinset = s ∧ AcceptsNoRest30Path I dual legs ∧
        (pathTargetLabel (extendLabel I 0 dual none) legs).cost = shiftReducedCost I dual s := by
  constructor
  · rintro ⟨hfeas, hnr⟩
    obtain ⟨hs, hchain, _, _, _, _, _, hr30_req, _⟩ := (isFeasibleShift_def I s).mp hfeas
    have hw_lt : shiftWorkTime I s < restThreshold1 := by
      by_contra hge; exact hnr (hr30_req (not_lt.mp hge)).1
    have hp := (isRCSPPShiftPath_shiftLegList_iff I s).mpr ⟨hs, hchain⟩
    have hto : (shiftLegList I s).toFinset = s := by
      rw [shiftLegList_def]; exact s.sort_toFinset (· ≤ ·)
    have hnr_p : IsNoRest30ShiftPath I (shiftLegList I s) :=
      (isNoRest30ShiftPath_iff I _).mpr ⟨hp, hto.symm ▸ hnr⟩
    have hcap0 := unpaidCap_eq_zero_of_not_hasRest30 hnr
    obtain ⟨_, _, _, hzw, hzc, hacc⟩ := pathTargetLabel_eq_shift_and_accepts_iff hs hchain dual
    have hacc' := hacc.mpr hfeas
    rw [hcap0] at hzw hzc hacc'
    have hc_nodes : (shiftPathNodes I (shiftLegList I s)).IsChain (hasRCSPPArc I) :=
      (shiftPathNodes_isChain_iff I _).mpr hp
    rw [shiftPathNodes_def] at hc_nodes
    obtain ⟨hcore, _, hiff⟩ := noRest30_walk_equiv dual (some (shiftLastLegEnd I s)) .source
      ((shiftLegList I s).map RCSPPNode.leg ++ [RCSPPNode.target]) initLabel initLabel hc_nodes
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [acceptsShiftPath_def, pathTargetLabel_def] at hacc'
    rw [pathTargetLabel_def] at hzw hzc
    refine ⟨shiftLegList I s, hto, ⟨hnr_p, hiff.mpr ⟨hacc'.1, hzw ▸ hw_lt⟩⟩, ?_⟩
    rw [pathTargetLabel_def, hcore.2.2.2.2.2.2.2.2.2.2.2, shiftReducedCost_def]; exact hzc
  · rintro ⟨legs, rfl, hacc0, _⟩
    exact ⟨(noRest30_accepts_sound hacc0).1, (noRest30_accepts_sound hacc0).2.1⟩

/-- Accepted walks in the Uncentered 30-minute-rest subgraph: `cap = 60` and `b30 = true` at
`target` (without requiring `bc30` to be tracked or checked). -/
def AcceptsUncenteredGraphWalk (I : BDSPInstance) (dual : I.legs → ℝ)
    (w : List (ExtRCSPPNode I)) : Prop :=
  AcceptsExtWalk I 60 dual w ∧ (extWalkTargetLabel I 60 dual w).b30 = true

/-- Accepted walks in the Centered 30-minute-rest subgraph: `cap = 90` with `b30 = true` and
`bc30 = true` at `target`. -/
def AcceptsCenteredGraphWalk (I : BDSPInstance) (dual : I.legs → ℝ)
    (w : List (ExtRCSPPNode I)) : Prop :=
  AcceptsExtWalk I 90 dual w ∧ (extWalkTargetLabel I 90 dual w).b30 = true ∧
    (extWalkTargetLabel I 90 dual w).bc30 = true

private def CapComparison (cap₁ cap₂ : ℝ) (x₂ x₁ : RCSPPLabel) : Prop :=
  IsWellFormedLabel cap₂ x₂ ∧ IsWellFormedLabel cap₁ x₁ ∧
    x₂.d = x₁.d ∧ x₂.s = x₁.s ∧ x₂.dc = x₁.dc ∧ x₂.b15 = x₁.b15 ∧ x₂.b20 = x₁.b20 ∧
    x₂.r = x₁.r ∧ x₂.b30 = x₁.b30 ∧ x₂.bc30 = x₁.bc30 ∧
    x₁.u = min x₂.u cap₁ ∧ x₂.w + x₂.u = x₁.w + x₁.u ∧ labelBeta x₂ = labelBeta x₁

private theorem min_cap_step {u₂ Δ cap₁ cap₂ : ℝ} (hΔ : 0 ≤ Δ) (hc : cap₁ ≤ cap₂) :
    min (min u₂ cap₁ + Δ) cap₁ = min (min (u₂ + Δ) cap₂) cap₁ := by
  have hrhs : min (min (u₂ + Δ) cap₂) cap₁ = min (u₂ + Δ) cap₁ := by
    rw [min_assoc, min_eq_right hc]
  rw [hrhs]
  rcases le_total u₂ cap₁ with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, min_eq_right (by linarith), min_eq_right (by linarith)]

private theorem extendLabel_capComparison {I : BDSPInstance} {cap₁ cap₂ : ℝ}
    (hc₁ : 0 ≤ cap₁) (hc₁₂ : cap₁ ≤ cap₂) (dual : I.legs → ℝ) (ref : Option ℝ)
    {u v : RCSPPNode I} (harc : hasRCSPPArc I u v) {x₂ x₁ : RCSPPLabel}
    (hcmp : CapComparison cap₁ cap₂ x₂ x₁) :
    CapComparison cap₁ cap₂ (extendLabel I cap₂ dual ref u v x₂)
      (extendLabel I cap₁ dual ref u v x₁) := by
  rcases hcmp with ⟨hwf₂, hwf₁, hd, hs, hdc, hb15, hb20, hr, hb30, hbc30, hu₁, hwu, hbeta⟩
  let y₂ := extendLabel I cap₂ dual ref u v x₂
  let y₁ := extendLabel I cap₁ dual ref u v x₁
  have hwf₂' : IsWellFormedLabel cap₂ y₂ :=
    extendLabel_preserves_wellFormed (le_trans hc₁ hc₁₂) dual ref u v hwf₂
  have hwf₁' : IsWellFormedLabel cap₁ y₁ :=
    extendLabel_preserves_wellFormed hc₁ dual ref u v hwf₁
  have hbeta' : labelBeta y₂ = labelBeta y₁ := by
    dsimp only [y₂, y₁]; rw [labelBeta_extendLabel, labelBeta_extendLabel, hbeta]
  have hfields : y₂.d = y₁.d ∧ y₂.s = y₁.s ∧ y₂.dc = y₁.dc ∧ y₂.b15 = y₁.b15 ∧
      y₂.b20 = y₁.b20 ∧ y₂.r = y₁.r ∧ y₂.b30 = y₁.b30 ∧ y₂.bc30 = y₁.bc30 ∧
      y₁.u = min y₂.u cap₁ ∧ y₂.w + y₂.u = y₁.w + y₁.u := by
    rcases u with _ | l₁ | _ <;> rcases v with _ | l₂ | _ <;> try exact False.elim harc
    · dsimp only [y₂, y₁]; rw [extendLabel_source_leg, extendLabel_source_leg]
      dsimp only
      rw [min_eq_left hwf₂.2.2, min_eq_left hwf₁.2.2]
      exact ⟨by rw [hd], by rw [hs], by rw [hdc], hb15, hb20, by rw [hr], hb30, hbc30,
        hu₁, by linarith⟩
    · dsimp only [y₂, y₁]; rw [extendLabel_leg_leg, extendLabel_leg_leg]
      dsimp only
      have hΔ := unpaidStep_nonneg' (optWindowTrimmedRest 120 x₂.s l₁.1.endTime
        (legRest I l₁.1 l₂.1) ref)
      refine ⟨by rw [hd], by rw [hs], by rw [hb15, hb20, hdc], by rw [hb15, hb20],
        by rw [hb15, hb20], by rw [hr], by rw [hb30], by rw [hs, hbc30], ?_, by linarith⟩
      rw [← hs, hu₁]
      exact min_cap_step hΔ hc₁₂
    · dsimp only [y₂, y₁]; rw [extendLabel_leg_target, extendLabel_leg_target]
      dsimp only
      rw [min_eq_left hwf₂.2.2, min_eq_left hwf₁.2.2]
      exact ⟨hd, by rw [hs], hdc, hb15, hb20, by rw [hr], hb30, hbc30, hu₁, by linarith⟩
  rcases hfields with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩
  exact ⟨hwf₂', hwf₁', f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, hbeta'⟩

private theorem capComparison_imp_valid_and_cost {cap₁ cap₂ : ℝ} {x₂ x₁ : RCSPPLabel}
    (hcmp : CapComparison cap₁ cap₂ x₂ x₁) :
    x₂.w ≤ x₁.w ∧ x₂.cost ≤ x₁.cost ∧ (IsNodeValidLabel x₁ → IsNodeValidLabel x₂) ∧
      (IsTargetValidLabel x₁ → IsTargetValidLabel x₂) := by
  rcases hcmp with ⟨hwf₂, hwf₁, hd, hs, hdc, _, _, hr, hb30, _, hu₁, hwu, hbeta⟩
  have hu_le : x₁.u ≤ x₂.u := hu₁ ▸ min_le_left _ _
  have hw_le : x₂.w ≤ x₁.w := by linarith
  have hcost_le : x₂.cost ≤ x₁.cost := by
    rw [cost_eq_labelBeta_add_two_max hwf₂.1, cost_eq_labelBeta_add_two_max hwf₁.1, hbeta]
    have hmax : max x₂.w minPaidWork ≤ max x₁.w minPaidWork :=
      max_le_max_right minPaidWork hw_le
    linarith
  have hnv : IsNodeValidLabel x₁ → IsNodeValidLabel x₂ := by
    rw [isNodeValidLabel_def, isNodeValidLabel_def, hd, hs, hdc, hr]
    exact fun ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨h1, h2, h3, le_trans hw_le h4, fun hw => h5 (le_trans hw hw_le)⟩
  have htv : IsTargetValidLabel x₁ → IsTargetValidLabel x₂ := by
    rw [isTargetValidLabel_def, isTargetValidLabel_def, hr, hb30]
    exact fun ⟨h1, h2, h3⟩ =>
      ⟨hnv h1, fun hw => h2 (lt_of_lt_of_le hw hw_le), fun hw => h3 (le_trans hw hw_le)⟩
  exact ⟨hw_le, hcost_le, hnv, htv⟩

private theorem propagate_capComparison {I : BDSPInstance} {cap₁ cap₂ : ℝ}
    (hc₁ : 0 ≤ cap₁) (hc₁₂ : cap₁ ≤ cap₂) (dual : I.legs → ℝ) (ref : Option ℝ) :
    ∀ (u : RCSPPNode I) (vs : List (RCSPPNode I)) (x₂ x₁ : RCSPPLabel),
      (u :: vs).IsChain (hasRCSPPArc I) → CapComparison cap₁ cap₂ x₂ x₁ →
      CapComparison cap₁ cap₂ (propagateWalk (extendLabel I cap₂ dual ref) u vs x₂)
        (propagateWalk (extendLabel I cap₁ dual ref) u vs x₁) ∧
      (AllLabelsNodeValid (extendLabel I cap₁ dual ref) u vs x₁ →
        AllLabelsNodeValid (extendLabel I cap₂ dual ref) u vs x₂)
  | _, [], x₂, x₁, _, hcmp =>
      ⟨hcmp, (capComparison_imp_valid_and_cost hcmp).2.2.1⟩
  | u, v :: rest, x₂, x₁, hc, hcmp => by
      obtain ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hc
      have hcmp' := extendLabel_capComparison hc₁ hc₁₂ dual ref huv hcmp
      obtain ⟨hfin, hval⟩ := propagate_capComparison hc₁ hc₁₂ dual ref v rest _ _ hrest hcmp'
      exact ⟨hfin, fun ⟨hnv₁, htl₁⟩ =>
        ⟨(capComparison_imp_valid_and_cost hcmp).2.2.1 hnv₁, hval htl₁⟩⟩

private theorem extWalk_target_and_flags {I : BDSPInstance} (cap : ℝ) (dual : I.legs → ℝ)
    {w : List (ExtRCSPPNode I)} (hw : IsExtRCSPPShiftWalk I w) :
    let s := (extWalkLegs w).toFinset
    ∃ (legs : List I.legs) (hp : IsRCSPPShiftPath I legs),
      let hne := ((isRCSPPShiftPath_def I legs).mp hp).1
      w = liftPathToExt I legs hne ∧
      s.Nonempty ∧ (∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1) ∧
      shiftLegList I s = legs ∧
      extWalkTargetLabel I cap dual w =
        pathTargetLabel (extendLabel I cap dual (some (shiftLastLegEnd I s))) (shiftLegList I s) ∧
      (AllLabelsNodeValid (extendExtLabel I cap dual) .source w.tail initLabel ↔
        AllLabelsNodeValid (extendLabel I cap dual (some (shiftLastLegEnd I s))) .source
          ((shiftLegList I s).map RCSPPNode.leg ++ [RCSPPNode.target]) initLabel) ∧
      ((extWalkTargetLabel I cap dual w).b30 = true ↔ hasRest30 I s) ∧
      ((extWalkTargetLabel I cap dual w).bc30 = true ↔ hasCenteredRest30 I s) := by
  obtain ⟨legs, hp, rfl⟩ := (isExtRCSPPShiftWalk_iff I w).mp hw
  have hne := ((isRCSPPShiftPath_def I legs).mp hp).1
  let s := (extWalkLegs (liftPathToExt I legs hne)).toFinset
  have hs_eq : s = legs.toFinset := by
    dsimp only [s]; rw [extWalkLegs_liftPathToExt I legs hne]
  have hlist : shiftLegList I s = legs := by
    rw [hs_eq]; exact shiftLegList_toFinset_of_isRCSPPShiftPath hp
  obtain ⟨hs_ne, hchain⟩ := (isRCSPPShiftPath_shiftLegList_iff I s).mp (hlist.symm ▸ hp)
  have hgl_end : (legs.getLast hne).1.endTime = shiftLastLegEnd I s := by
    rw [shiftLegList_getLast_eq hs_ne hne hlist,
      show shiftLastLegEnd I s = (shiftLastLeg I s hs_ne).1.endTime from dite_eq_left hs_ne]
  obtain ⟨hprop, hval⟩ := propagate_liftPathToExt_eq cap dual hp
  rw [hgl_end] at hprop hval
  have hzt : extWalkTargetLabel I cap dual (liftPathToExt I legs hne) =
      pathTargetLabel (extendLabel I cap dual (some (shiftLastLegEnd I s))) (shiftLegList I s) := by
    change propagateWalk _ .source (liftPathToExt I legs hne).tail initLabel = _
    rw [liftPathToExt_def, List.tail_cons, hprop, hlist, pathTargetLabel_def]
  have hnv_iff : AllLabelsNodeValid (extendExtLabel I cap dual) .source
        (liftPathToExt I legs hne).tail initLabel ↔
      AllLabelsNodeValid (extendLabel I cap dual (some (shiftLastLegEnd I s))) .source
        ((shiftLegList I s).map RCSPPNode.leg ++ [RCSPPNode.target]) initLabel := by
    rw [liftPathToExt_def, List.tail_cons, hlist]; exact hval
  have hflags := pathTargetLabel_restFlags_iff hs_ne hchain cap dual
  exact ⟨legs, hp, rfl, hs_ne, hchain, hlist, hzt, hnv_iff, hzt ▸ hflags.1, hzt ▸ hflags.2⟩

/-- Soundness and regime-exactness of the `bc30`-free Uncentered 30-minute-rest subgraph:
1. Every walk accepted by `AcceptsUncenteredGraphWalk` (`cap = 60`, `b30 = true`) induces a
   globally feasible shift `IsFeasibleShift I s` with `hasRest30 I s` and upper-bounds its true
   shift reduced cost (`shiftReducedCost I dual s ≤ z.cost`).
2. Every feasible shift in the uncentered regime (`hasRest30 I s ∧ ¬ hasCenteredRest30 I s`) is
   accepted with **exact** reduced cost `z.cost = shiftReducedCost I dual s`. -/
theorem uncentered_subgraph_sound_and_exact (I : BDSPInstance) (dual : I.legs → ℝ) :
    (∀ w : List (ExtRCSPPNode I), AcceptsUncenteredGraphWalk I dual w →
      let s := (extWalkLegs w).toFinset
      IsFeasibleShift I s ∧ hasRest30 I s ∧
        shiftReducedCost I dual s ≤ (extWalkTargetLabel I 60 dual w).cost) ∧
    (∀ s : Finset I.legs, IsFeasibleShift I s → hasRest30 I s → ¬ hasCenteredRest30 I s →
      ∃ w : List (ExtRCSPPNode I), (extWalkLegs w).toFinset = s ∧
        AcceptsUncenteredGraphWalk I dual w ∧
        (extWalkTargetLabel I 60 dual w).cost = shiftReducedCost I dual s) := by
  constructor
  · intro w ⟨⟨hw_walk, hnv60, htv60⟩, hb30_w⟩
    let s := (extWalkLegs w).toFinset
    obtain ⟨legs, hp, _, hs_ne, hchain, hlist, hzt60, hnv_iff, hfb30, _⟩ :=
      extWalk_target_and_flags 60 dual hw_walk
    have hr30 : hasRest30 I s := hfb30.mp hb30_w
    have hcap_ge : 60 ≤ unpaidCap I s := by
      rcases Classical.em (hasCenteredRest30 I s) with hc30 | hc30
      · rw [unpaidCap_eq_ninety_of_centered hr30 hc30]; norm_num
      · rw [unpaidCap_eq_sixty_of_uncentered hr30 hc30]
    have hc_nodes : (shiftPathNodes I (shiftLegList I s)).IsChain (hasRCSPPArc I) :=
      (shiftPathNodes_isChain_iff I _).mpr (hlist.symm ▸ hp)
    rw [shiftPathNodes_def] at hc_nodes
    have hinit_cmp : CapComparison 60 (unpaidCap I s) initLabel initLabel :=
      ⟨isWellFormedLabel_initLabel (by linarith), isWellFormedLabel_initLabel (by norm_num),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (min_eq_left (by norm_num)).symm, rfl, rfl⟩
    obtain ⟨hcmp_end, hval_up⟩ := propagate_capComparison (by norm_num) hcap_ge dual
      (some (shiftLastLegEnd I s)) .source
      ((shiftLegList I s).map RCSPPNode.leg ++ [RCSPPNode.target]) initLabel initLabel hc_nodes
      hinit_cmp
    obtain ⟨_, hcost_le, _, htv_up⟩ := capComparison_imp_valid_and_cost hcmp_end
    have hacc_cap : AcceptsShiftPath
        (extendLabel I (unpaidCap I s) dual (some (shiftLastLegEnd I s))) (shiftLegList I s) := by
      rw [acceptsShiftPath_def, pathTargetLabel_def]
      exact ⟨hval_up (hnv_iff.mp hnv60), htv_up (by rwa [hzt60, pathTargetLabel_def] at htv60)⟩
    obtain ⟨_, _, _, _, hzc_eq, hfeas_iff⟩ :=
      pathTargetLabel_eq_shift_and_accepts_iff hs_ne hchain dual
    refine ⟨hfeas_iff.mp hacc_cap, hr30, ?_⟩
    rw [shiftReducedCost_def, ← hzc_eq, pathTargetLabel_def, hzt60, pathTargetLabel_def]
    exact hcost_le
  · intro s hfeas hr30 hnc30
    have hcap60 := unpaidCap_eq_sixty_of_uncentered hr30 hnc30
    obtain ⟨w, hto, hacc, hcost⟩ := (extRCSPP_shift_equivalence I dual s).mp hfeas
    rw [hcap60] at hacc hcost
    obtain ⟨_, _, _, _, _, _, _, _, hfb30, _⟩ := extWalk_target_and_flags 60 dual hacc.1
    refine ⟨w, hto, ⟨hacc, hfb30.mpr (hto.symm ▸ hr30)⟩, hcost⟩

private theorem centered_accepts_sound {I : BDSPInstance} {dual : I.legs → ℝ}
    {w : List (ExtRCSPPNode I)} (hacc90 : AcceptsCenteredGraphWalk I dual w) :
    let s := (extWalkLegs w).toFinset
    IsFeasibleShift I s ∧ hasCenteredRest30 I s ∧
      (extWalkTargetLabel I 90 dual w).cost = shiftReducedCost I dual s := by
  let s := (extWalkLegs w).toFinset
  obtain ⟨_, _, _, hs_ne, hchain, _, hzt, hnv_iff, hfb30, hfbc30⟩ :=
    extWalk_target_and_flags 90 dual hacc90.1.1
  have hr30 : hasRest30 I s := hfb30.mp hacc90.2.1
  have hc30 : hasCenteredRest30 I s := hfbc30.mp hacc90.2.2
  have hcap90 := unpaidCap_eq_ninety_of_centered hr30 hc30
  obtain ⟨_, _, _, _, hzc, hfeas_iff⟩ :=
    pathTargetLabel_eq_shift_and_accepts_iff hs_ne hchain dual
  have hacc_s : AcceptsShiftPath
      (extendLabel I (unpaidCap I s) dual (some (shiftLastLegEnd I s))) (shiftLegList I s) := by
    rw [hcap90, acceptsShiftPath_def]
    exact ⟨hnv_iff.mp hacc90.1.2.1, hzt ▸ hacc90.1.2.2⟩
  refine ⟨hfeas_iff.mp hacc_s, hc30, ?_⟩
  rw [hzt, ← hcap90, shiftReducedCost_def]; exact hzc

/-- Exact equivalence for the Centered 30-minute-rest subgraph: `s` is a feasible shift with a
centered 30-minute rest break iff it is accepted by `AcceptsCenteredGraphWalk` (`cap = 90`,
`b30 = true`, `bc30 = true`), with terminal cost equal to `shiftReducedCost I dual s`. -/
theorem centered_subgraph_equivalence (I : BDSPInstance) (dual : I.legs → ℝ)
    (s : Finset I.legs) :
    (IsFeasibleShift I s ∧ hasCenteredRest30 I s) ↔
      ∃ w : List (ExtRCSPPNode I), (extWalkLegs w).toFinset = s ∧
        AcceptsCenteredGraphWalk I dual w ∧
        (extWalkTargetLabel I 90 dual w).cost = shiftReducedCost I dual s := by
  constructor
  · rintro ⟨hfeas, hc30⟩
    have hr30 := hasCenteredRest30_imp_hasRest30 hc30
    have hcap90 := unpaidCap_eq_ninety_of_centered hr30 hc30
    obtain ⟨w, hto, hacc, hcost⟩ := (extRCSPP_shift_equivalence I dual s).mp hfeas
    rw [hcap90] at hacc hcost
    obtain ⟨_, _, _, _, _, _, _, _, hfb30, hfbc30⟩ := extWalk_target_and_flags 90 dual hacc.1
    exact ⟨w, hto, ⟨hacc, hfb30.mpr (hto.symm ▸ hr30), hfbc30.mpr (hto.symm ▸ hc30)⟩, hcost⟩
  · rintro ⟨w, rfl, hacc90, _⟩
    exact ⟨(centered_accepts_sound hacc90).1, (centered_accepts_sound hacc90).2.1⟩

/-- Combined exactness of the three partitioned subproblems: for any threshold `B : ℝ` (in
particular `B = 0`), some feasible shift in `allFeasibleShifts I` has
`shiftReducedCost I dual s < B` iff at least one of the three partitioned pricing subproblems
admits an accepted path/walk with terminal cost `< B`. -/
theorem partitioned_pricing_min_reducedCost_iff (I : BDSPInstance) (dual : I.legs → ℝ)
    (B : ℝ) :
    (∃ s ∈ allFeasibleShifts I, shiftReducedCost I dual s < B) ↔
      (∃ legs, AcceptsNoRest30Path I dual legs ∧
        (pathTargetLabel (extendLabel I 0 dual none) legs).cost < B) ∨
      (∃ w, AcceptsUncenteredGraphWalk I dual w ∧ (extWalkTargetLabel I 60 dual w).cost < B) ∨
      (∃ w, AcceptsCenteredGraphWalk I dual w ∧ (extWalkTargetLabel I 90 dual w).cost < B) := by
  constructor
  · rintro ⟨s, hs_mem, hlt⟩
    have hfeas := (mem_allFeasibleShifts_iff).mp hs_mem
    by_cases hr30 : hasRest30 I s
    · by_cases hc30 : hasCenteredRest30 I s
      · obtain ⟨w, _, hacc, hcost⟩ := (centered_subgraph_equivalence I dual s).mp ⟨hfeas, hc30⟩
        exact Or.inr (Or.inr ⟨w, hacc, hcost ▸ hlt⟩)
      · obtain ⟨w, _, hacc, hcost⟩ :=
          (uncentered_subgraph_sound_and_exact I dual).2 s hfeas hr30 hc30
        exact Or.inr (Or.inl ⟨w, hacc, hcost ▸ hlt⟩)
    · obtain ⟨legs, _, hacc, hcost⟩ := (noRest30_subgraph_equivalence I dual s).mp ⟨hfeas, hr30⟩
      exact Or.inl ⟨legs, hacc, hcost ▸ hlt⟩
  · rintro (⟨legs, hacc0, hlt⟩ | ⟨w, hacc60, hlt⟩ | ⟨w, hacc90, hlt⟩)
    · obtain ⟨hfeas, _, hcost⟩ := noRest30_accepts_sound hacc0
      exact ⟨legs.toFinset, (mem_allFeasibleShifts_iff).mpr hfeas, hcost ▸ hlt⟩
    · obtain ⟨hfeas, _, hle⟩ := (uncentered_subgraph_sound_and_exact I dual).1 w hacc60
      exact ⟨(extWalkLegs w).toFinset, (mem_allFeasibleShifts_iff).mpr hfeas,
        lt_of_le_of_lt hle hlt⟩
    · obtain ⟨hfeas, _, hcost⟩ := centered_accepts_sound hacc90
      exact ⟨(extWalkLegs w).toFinset, (mem_allFeasibleShifts_iff).mpr hfeas, hcost ▸ hlt⟩

/-- Maximum number of negative-reduced-cost columns added per pricing graph (`1000`). -/
@[simp] def maxColumnsPerGraph : ℕ := 1000

/-- Staged early-stopping column threshold (`10` normally, `100` after one stalled RMP objective
step, `1000` after repeated stalls). -/
@[simp] def stagedColumnThreshold : ℕ → ℕ
  | 0 => 10
  | 1 => 100
  | _ + 2 => 1000

/-- Soundness of complexity-ordered staged pricing: skipping more complex subgraphs while an
earlier subgraph still yields `≥ stagedColumnThreshold stallCount` negative columns never falsely
declares master optimality, because column generation terminates only when all three subgraphs
return fewer than `stagedColumnThreshold stallCount` negative columns (`0 < stagedColumnThreshold`),
at which point `∀ s ∈ allFeasibleShifts I, 0 ≤ shiftReducedCost I dual s`. -/
theorem staged_pricing_stopping_sound (I : BDSPInstance) (dual : I.legs → ℝ)
    (stallCount : ℕ)
    (h0 : ∀ legs, AcceptsNoRest30Path I dual legs →
      0 ≤ (pathTargetLabel (extendLabel I 0 dual none) legs).cost)
    (h60 : ∀ w, AcceptsUncenteredGraphWalk I dual w → 0 ≤ (extWalkTargetLabel I 60 dual w).cost)
    (h90 : ∀ w, AcceptsCenteredGraphWalk I dual w → 0 ≤ (extWalkTargetLabel I 90 dual w).cost) :
    0 < stagedColumnThreshold stallCount ∧
      ∀ s ∈ allFeasibleShifts I, 0 ≤ shiftReducedCost I dual s := by
  refine ⟨by rcases stallCount with _ | _ | _ <;> norm_num, fun s hs => ?_⟩
  by_contra hneg
  have hex : ∃ t ∈ allFeasibleShifts I, shiftReducedCost I dual t < 0 := ⟨s, hs, not_le.mp hneg⟩
  rcases (partitioned_pricing_min_reducedCost_iff I dual 0).mp hex with
    ⟨l, ha, hlt⟩ | ⟨w, ha, hlt⟩ | ⟨w, ha, hlt⟩
  · linarith [h0 l ha]
  · linarith [h60 w ha]
  · linarith [h90 w ha]

/-! ### 2. Backward Dynamic Programming Reduced-Cost Bound -/

/-- Strict reverse-topological rank on `RCSPPNode I`: `target ↦ 0`, `leg l ↦ 1 + #{k | l < k}`,
`source ↦ 2 + |I.legs|`. -/
noncomputable def nodeRank (I : BDSPInstance) : RCSPPNode I → ℕ
  | .target => 0
  | .leg l => 1 + (by classical exact (Finset.univ.filter (fun k : I.legs => l < k)).card)
  | .source => 2 + Fintype.card I.legs

/-- Every directed arc in `RCSPPNode I` strictly decreases `nodeRank`. -/
theorem nodeRank_lt_of_hasRCSPPArc {I : BDSPInstance} {u v : RCSPPNode I}
    (h : hasRCSPPArc I u v) : nodeRank I v < nodeRank I u := by
  classical
  rcases u with _ | l₁ | _ <;> rcases v with _ | l₂ | _ <;> try exact False.elim h
  · change 1 + (Finset.univ.filter (fun k : I.legs => l₂ < k)).card < 2 + Fintype.card I.legs
    have hle : (Finset.univ.filter (fun k : I.legs => l₂ < k)).card ≤
        (Finset.univ : Finset I.legs).card := Finset.card_filter_le _ _
    rw [Finset.card_univ] at hle; omega
  · have hlt := hasRCSPPArc_leg_lt h
    change 1 + (Finset.univ.filter (fun k : I.legs => l₂ < k)).card <
      1 + (Finset.univ.filter (fun k : I.legs => l₁ < k)).card
    have hssub : Finset.univ.filter (fun k : I.legs => l₂ < k) ⊂
        Finset.univ.filter (fun k : I.legs => l₁ < k) := by
      rw [Finset.ssubset_iff_of_subset (fun k hk => by
        rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, lt_trans hlt hk.2⟩)]
      exact ⟨l₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        fun hm => lt_irrefl l₂ (Finset.mem_filter.mp hm).2⟩
    exact Nat.add_lt_add_left (Finset.card_lt_card hssub) 1
  · change 0 < 1 + (Finset.univ.filter (fun k : I.legs => l₁ < k)).card
    omega

/-- Exact per-arc additive increment of `labelBeta`. -/
noncomputable def arcDeltaBeta (I : BDSPInstance) (dual : I.legs → ℝ)
    (u v : RCSPPNode I) : ℝ :=
  arcCost I u v + nodeCost I v - nodeDual dual v -
    2 * (arcRemain I u v + arcRide I u v + nodeLength I v)

/-- Total `arcDeltaBeta` accumulated along a node walk `u :: vs`. -/
noncomputable def walkDeltaBeta (I : BDSPInstance) (dual : I.legs → ℝ) :
    RCSPPNode I → List (RCSPPNode I) → ℝ
  | _, [] => 0
  | u, v :: vs => arcDeltaBeta I dual u v + walkDeltaBeta I dual v vs

/-- Finite set of outgoing arc neighbors of `u` in `RCSPPNode I`. -/
noncomputable def outNeighbors (I : BDSPInstance) (u : RCSPPNode I) : Finset (RCSPPNode I) := by
  classical exact Finset.univ.filter (fun v => hasRCSPPArc I u v)

private theorem mem_outNeighbors_iff {I : BDSPInstance} {u v : RCSPPNode I} :
    v ∈ outNeighbors I u ↔ hasRCSPPArc I u v := by
  classical simp [outNeighbors]

/-- Backward dynamic programming minimum suffix reduced-cost increment from `u` to `.target` on the
acyclic RCSPP graph (`0` when `u` has no outgoing arcs, notably at `.target`). -/
noncomputable def minSuffixDelta (I : BDSPInstance) (dual : I.legs → ℝ)
    (u : RCSPPNode I) : ℝ :=
  if h : (outNeighbors I u).Nonempty then
    ((outNeighbors I u).attach.image fun v =>
      arcDeltaBeta I dual u v.1 + minSuffixDelta I dual v.1).min' (by simp [h])
  else 0
termination_by nodeRank I u
decreasing_by
  exact nodeRank_lt_of_hasRCSPPArc (mem_outNeighbors_iff.mp v.2)

/-- Node-level reduced-cost upper bound `- minSuffixDelta I dual u`: any well-formed label `x` at
`u` with `nodeCostUpperBound ≤ x.cost` cannot reach `target` with negative reduced cost `< 0`. -/
noncomputable def nodeCostUpperBound (I : BDSPInstance) (dual : I.legs → ℝ)
    (u : RCSPPNode I) : ℝ :=
  - minSuffixDelta I dual u

@[simp] theorem minSuffixDelta_target (I : BDSPInstance) (dual : I.legs → ℝ) :
    minSuffixDelta I dual .target = 0 := by
  rw [minSuffixDelta]
  have hemp : ¬ (outNeighbors I .target).Nonempty := by
    rintro ⟨v, hv⟩; exact not_hasRCSPPArc_from_target I v (mem_outNeighbors_iff.mp hv)
  exact dite_eq_right hemp

/-- Bellman optimality inequality for `minSuffixDelta` along every outgoing arc `u → v`. -/
theorem minSuffixDelta_le_step {I : BDSPInstance} (dual : I.legs → ℝ) {u v : RCSPPNode I}
    (huv : hasRCSPPArc I u v) :
    minSuffixDelta I dual u ≤ arcDeltaBeta I dual u v + minSuffixDelta I dual v := by
  classical
  have hmem : v ∈ outNeighbors I u := mem_outNeighbors_iff.mpr huv
  have hne : (outNeighbors I u).Nonempty := ⟨v, hmem⟩
  rw [minSuffixDelta, dite_eq_left hne]
  exact Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨(⟨v, hmem⟩ : {w // w ∈ outNeighbors I u}), Finset.mem_attach _ _, rfl⟩)

/-- Universal lower bound `minSuffixDelta I dual u ≤ walkDeltaBeta I dual u vs` along every directed
walk `u →* .target` in `RCSPPNode I`. -/
theorem minSuffixDelta_le_walkDeltaBeta {I : BDSPInstance} (dual : I.legs → ℝ) :
    ∀ (u : RCSPPNode I) (vs : List (RCSPPNode I)),
      (u :: vs).IsChain (hasRCSPPArc I) →
      (u :: vs).getLast (List.cons_ne_nil u vs) = .target →
      minSuffixDelta I dual u ≤ walkDeltaBeta I dual u vs
  | u, [], _, hlast => by
      simp only [List.getLast_singleton] at hlast; subst hlast
      simp [walkDeltaBeta]
  | u, v :: rest, hc, hlast => by
      obtain ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hc
      have ih := minSuffixDelta_le_walkDeltaBeta dual v rest hrest hlast
      exact le_trans (minSuffixDelta_le_step dual huv) (by dsimp only [walkDeltaBeta]; linarith)

private theorem cost_step_ge_arcDeltaBeta {I : BDSPInstance} {cap : ℝ} (hcap : 0 ≤ cap)
    (dual : I.legs → ℝ) (ref : Option ℝ) {u v : RCSPPNode I} (huv : hasRCSPPArc I u v)
    {x : RCSPPLabel} (hwf : IsWellFormedLabel cap x) :
    let y := extendLabel I cap dual ref u v x
    IsWellFormedLabel cap y ∧ x.cost + arcDeltaBeta I dual u v ≤ y.cost := by
  have hwf' := extendLabel_preserves_wellFormed hcap dual ref u v hwf
  have hw_le : x.w ≤ (extendLabel I cap dual ref u v x).w :=
    (extendLabel_monotone_dsw (dual := dual) (ref := ref) huv hwf.2.2).2.2
  have hmax : max x.w minPaidWork ≤ max (extendLabel I cap dual ref u v x).w minPaidWork :=
    max_le_max_right minPaidWork hw_le
  refine ⟨hwf', ?_⟩
  rw [cost_eq_labelBeta_add_two_max hwf.1, cost_eq_labelBeta_add_two_max hwf'.1,
    labelBeta_extendLabel]
  dsimp only [arcDeltaBeta]; linarith

private theorem isChain_map_proj {I : BDSPInstance} :
    ∀ (xs : List (ExtRCSPPNode I)),
      xs.IsChain (hasExtRCSPPArc I) → (xs.map extNodeProj).IsChain (hasRCSPPArc I)
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: tl, hc => by
      obtain ⟨hab, htl⟩ := List.isChain_cons_cons.mp hc
      exact List.isChain_cons_cons.mpr ⟨hasRCSPPArc_of_hasExtRCSPPArc hab,
        isChain_map_proj (b :: tl) htl⟩

/-- Discarding soundness of `nodeCostUpperBound` on both `RCSPPNode I` and `ExtRCSPPNode I`: if a
well-formed label `x` (`0 ≤ cap`) satisfies `nodeCostUpperBound I dual u ≤ x.cost`, then no suffix
walk from `u` to `.target` can ever produce a terminal label with negative reduced cost `< 0`. -/
theorem backward_cost_bound_discard_sound {I : BDSPInstance} {cap : ℝ} (hcap : 0 ≤ cap)
    (dual : I.legs → ℝ) :
    (∀ (ref : Option ℝ) (u : RCSPPNode I) (vs : List (RCSPPNode I)) (x : RCSPPLabel),
      IsWellFormedLabel cap x → (u :: vs).IsChain (hasRCSPPArc I) →
      (u :: vs).getLast (List.cons_ne_nil u vs) = .target →
      nodeCostUpperBound I dual u ≤ x.cost →
      0 ≤ (propagateWalk (extendLabel I cap dual ref) u vs x).cost) ∧
    (∀ (u : ExtRCSPPNode I) (vs : List (ExtRCSPPNode I)) (x : RCSPPLabel),
      IsWellFormedLabel cap x → (u :: vs).IsChain (hasExtRCSPPArc I) →
      (u :: vs).getLast (List.cons_ne_nil u vs) = .target →
      nodeCostUpperBound I dual (extNodeProj u) ≤ x.cost →
      0 ≤ (propagateWalk (extendExtLabel I cap dual) u vs x).cost) := by
  have hbase : ∀ (ref : Option ℝ) (u : RCSPPNode I) (vs : List (RCSPPNode I)) (x : RCSPPLabel),
      IsWellFormedLabel cap x → (u :: vs).IsChain (hasRCSPPArc I) →
      x.cost + walkDeltaBeta I dual u vs ≤
        (propagateWalk (extendLabel I cap dual ref) u vs x).cost := by
    intro ref u vs x hwf hc
    induction vs generalizing u x with
    | nil => simp [walkDeltaBeta]
    | cons v rest ih =>
        obtain ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hc
        obtain ⟨hwf', hst⟩ := cost_step_ge_arcDeltaBeta hcap dual ref huv hwf
        have htl := ih v _ hwf' hrest
        simp only [propagateWalk_cons, walkDeltaBeta]; linarith
  have hext : ∀ (u : ExtRCSPPNode I) (vs : List (ExtRCSPPNode I)) (x : RCSPPLabel),
      IsWellFormedLabel cap x → (u :: vs).IsChain (hasExtRCSPPArc I) →
      x.cost + walkDeltaBeta I dual (extNodeProj u) (vs.map extNodeProj) ≤
        (propagateWalk (extendExtLabel I cap dual) u vs x).cost := by
    intro u vs x hwf hc
    induction vs generalizing u x with
    | nil => simp [walkDeltaBeta]
    | cons v rest ih =>
        obtain ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hc
        have huv_p := hasRCSPPArc_of_hasExtRCSPPArc huv
        obtain ⟨hwf', hst⟩ :=
          cost_step_ge_arcDeltaBeta hcap dual (extNodeRefEnd v) huv_p hwf
        rw [← extendExtLabel_def] at hwf' hst
        have htl := ih v _ hwf' hrest
        simp only [propagateWalk_cons, List.map_cons, walkDeltaBeta]; linarith
  refine ⟨fun ref u vs x hwf hc hlast hge => ?_, fun u vs x hwf hc hlast hge => ?_⟩
  · have h1 := hbase ref u vs x hwf hc
    have h2 := minSuffixDelta_le_walkDeltaBeta dual u vs hc hlast
    dsimp only [nodeCostUpperBound] at hge; linarith
  · have hc_p : ((extNodeProj u) :: vs.map extNodeProj).IsChain (hasRCSPPArc I) :=
      isChain_map_proj (u :: vs) hc
    have hlast_p : ((extNodeProj u) :: vs.map extNodeProj).getLast
        (List.cons_ne_nil _ _) = .target := by
      have hgl : ((u :: vs).map extNodeProj).getLast (by simp) =
          extNodeProj ((u :: vs).getLast (List.cons_ne_nil u vs)) := List.getLast_map (by simp)
      simpa only [List.map_cons, hlast, extNodeProj_target] using hgl
    have h1 := hext u vs x hwf hc
    have h2 := minSuffixDelta_le_walkDeltaBeta dual (extNodeProj u) (vs.map extNodeProj)
      hc_p hlast_p
    dsimp only [nodeCostUpperBound] at hge; linarith

/-- Tightness of `minSuffixDelta` when disregarding resource constraints: from `.target`, from
every `.leg l`, and (whenever `I.legs` is nonempty) from `.source`, there exists a directed walk to
`.target` whose `walkDeltaBeta` equals `minSuffixDelta I dual u`. -/
theorem exists_walk_eq_minSuffixDelta (I : BDSPInstance) (dual : I.legs → ℝ)
    (u : RCSPPNode I) (hu : u ≠ .source ∨ Nonempty I.legs) :
    ∃ vs : List (RCSPPNode I), (u :: vs).IsChain (hasRCSPPArc I) ∧
      (u :: vs).getLast (List.cons_ne_nil u vs) = .target ∧
      walkDeltaBeta I dual u vs = minSuffixDelta I dual u := by
  have haux : ∀ (n : ℕ) (w : RCSPPNode I), nodeRank I w = n →
      (w ≠ .source ∨ Nonempty I.legs) →
      ∃ vs : List (RCSPPNode I), (w :: vs).IsChain (hasRCSPPArc I) ∧
        (w :: vs).getLast (List.cons_ne_nil w vs) = .target ∧
        walkDeltaBeta I dual w vs = minSuffixDelta I dual w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro w hrank hw
        rcases w with _ | l | _
        · rcases hw with hne | hnon
          · exact absurd rfl hne
          · obtain ⟨l₀⟩ := hnon
            have hne_out : (outNeighbors I .source).Nonempty :=
              ⟨.leg l₀, mem_outNeighbors_iff.mpr ((hasRCSPPArc_source_leg I l₀).mpr trivial)⟩
            have hmin_mem := Finset.min'_mem
              ((outNeighbors I .source).attach.image fun v =>
                arcDeltaBeta I dual .source v.1 + minSuffixDelta I dual v.1) (by simp [hne_out])
            obtain ⟨⟨v, hv_mem⟩, _, hv_eq⟩ := Finset.mem_image.mp hmin_mem
            have huv := mem_outNeighbors_iff.mp hv_mem
            obtain ⟨rest, hc_r, hl_r, hdel_r⟩ :=
              ih (nodeRank I v) (hrank ▸ nodeRank_lt_of_hasRCSPPArc huv) v rfl (Or.inr ⟨l₀⟩)
            refine ⟨v :: rest, List.isChain_cons_cons.mpr ⟨huv, hc_r⟩, hl_r, ?_⟩
            rw [minSuffixDelta, dite_eq_left hne_out, ← hv_eq]
            dsimp only [walkDeltaBeta]; linarith
        · have hne_out : (outNeighbors I (.leg l)).Nonempty :=
            ⟨.target, mem_outNeighbors_iff.mpr ((hasRCSPPArc_leg_target I l).mpr trivial)⟩
          have hmin_mem := Finset.min'_mem
            ((outNeighbors I (.leg l)).attach.image fun v =>
              arcDeltaBeta I dual (.leg l) v.1 + minSuffixDelta I dual v.1) (by simp [hne_out])
          obtain ⟨⟨v, hv_mem⟩, _, hv_eq⟩ := Finset.mem_image.mp hmin_mem
          have huv := mem_outNeighbors_iff.mp hv_mem
          obtain ⟨rest, hc_r, hl_r, hdel_r⟩ :=
            ih (nodeRank I v) (hrank ▸ nodeRank_lt_of_hasRCSPPArc huv) v rfl (Or.inr ⟨l⟩)
          refine ⟨v :: rest, List.isChain_cons_cons.mpr ⟨huv, hc_r⟩, hl_r, ?_⟩
          rw [minSuffixDelta, dite_eq_left hne_out, ← hv_eq]
          dsimp only [walkDeltaBeta]; linarith
        · exact ⟨[], List.isChain_singleton _, rfl, by simp [walkDeltaBeta]⟩
  exact haux (nodeRank I u) u rfl hu

/-! ### 3. Exponential Arc Throttling -/

/-- Initial arc-cost throttling cap (`100`, just enough for a 30-minute break). -/
@[simp] def initArcThrottle : ℝ := 100

/-- Stage-`k` exponential arc-cost throttling bound `100 * 2^k`. -/
noncomputable def arcThrottleBound (stage : ℕ) : ℝ :=
  initArcThrottle * (2 : ℝ) ^ stage

theorem arcThrottleBound_def (stage : ℕ) :
    arcThrottleBound stage = initArcThrottle * (2 : ℝ) ^ stage := by rfl

@[simp] theorem arcThrottleBound_zero : arcThrottleBound 0 = 100 := by
  rw [arcThrottleBound_def]; norm_num

theorem arcThrottleBound_succ (stage : ℕ) :
    arcThrottleBound (stage + 1) = 2 * arcThrottleBound stage := by
  rw [arcThrottleBound_def, arcThrottleBound_def, pow_succ]; ring

/-- Throttled arc relation retaining only valid RCSPP arcs with `arcCost I u v ≤ B`. -/
def hasThrottledArc (I : BDSPInstance) (B : ℝ) (u v : RCSPPNode I) : Prop :=
  hasRCSPPArc I u v ∧ arcCost I u v ≤ B

/-- Throttled extended arc relation on `ExtRCSPPNode I`. -/
def hasThrottledExtArc (I : BDSPInstance) (B : ℝ) (u v : ExtRCSPPNode I) : Prop :=
  hasExtRCSPPArc I u v ∧ arcCost I (extNodeProj u) (extNodeProj v) ≤ B

/-- Calibration of `initArcThrottle = 100`: a pure 30-minute break between consecutive legs on the
same vehicle tour (`l₁.tour = l₂.tour`) at the same position (`l₁.endPos = l₂.startPos`) has
`arcCost = 90 ≤ initArcThrottle`. -/
theorem pure_30min_break_arcCost_le_initArcThrottle {I : BDSPInstance} {l₁ l₂ : I.legs}
    (htour : l₁.1.tour = l₂.1.tour) (hpos : l₁.1.endPos = l₂.1.startPos)
    (hgap : legGap l₁.1 l₂.1 = 30) :
    arcCost I (.leg l₁) (.leg l₂) = 90 ∧
      arcCost I (.leg l₁) (.leg l₂) ≤ initArcThrottle := by
  have hpr : legPassiveRide I l₁.1 l₂.1 = 0 := legPassiveRide_same_pos I hpos
  have hnsp : ¬ IsLegSplit I l₁.1 l₂.1 := fun hs => by
    have h180 := (isLegSplit_def I l₁.1 l₂.1).mp hs; linarith
  have hrem : legRemain I l₁.1 l₂.1 = 30 := by
    rw [legRemain_def, ite_eq_right hnsp, hpr, hgap]; ring
  have htc : legTourChange l₁.1 l₂.1 = 0 := by
    rw [legTourChange_def]; simp [htour]
  have hc : arcCost I (.leg l₁) (.leg l₂) = 90 := by
    rw [arcCost_leg_leg, hrem, hpr, htc, legSplitInd_def, ite_eq_right hnsp, hgap]
    norm_num
  exact ⟨hc, by rw [hc]; norm_num⟩

/-- Monotonicity of throttled subgraphs across doubling stages `k₁ ≤ k₂`. -/
theorem hasThrottledArc_mono_stage {I : BDSPInstance} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {u v : RCSPPNode I} (h : hasThrottledArc I (arcThrottleBound k₁) u v) :
    hasThrottledArc I (arcThrottleBound k₂) u v := by
  refine ⟨h.1, le_trans h.2 ?_⟩
  rw [arcThrottleBound_def, arcThrottleBound_def, initArcThrottle]
  have hp : (2 : ℝ) ^ k₁ ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hk
  linarith

/-- Heuristic column soundness during throttled stages: any extended walk using `hasThrottledExtArc`
that satisfies node and target validity at `unpaidCap` yields a genuinely feasible shift in
`allFeasibleShifts I`. -/
theorem throttled_extWalk_sound {I : BDSPInstance} {B : ℝ} {dual : I.legs → ℝ}
    {w : List (ExtRCSPPNode I)}
    (hne : w ≠ []) (hhead : w.head hne = .source) (hlast : w.getLast hne = .target)
    (hc : w.IsChain (hasThrottledExtArc I B))
    (hnv : AllLabelsNodeValid (extendExtLabel I (unpaidCap I (extWalkLegs w).toFinset) dual)
      .source w.tail initLabel)
    (htv : IsTargetValidLabel
      (extWalkTargetLabel I (unpaidCap I (extWalkLegs w).toFinset) dual w)) :
    (extWalkLegs w).toFinset ∈ allFeasibleShifts I := by
  let s := (extWalkLegs w).toFinset
  have hw : IsExtRCSPPShiftWalk I w := ⟨hne, hhead, hlast, hc.imp fun _ _ h => h.1⟩
  obtain ⟨_, _, _, hs_ne, hchain, _, hzt, hnv_iff, _, _⟩ :=
    extWalk_target_and_flags (unpaidCap I s) dual hw
  have hacc_s : AcceptsShiftPath
      (extendLabel I (unpaidCap I s) dual (some (shiftLastLegEnd I s))) (shiftLegList I s) := by
    rw [acceptsShiftPath_def]
    exact ⟨hnv_iff.mp hnv, hzt ▸ htv⟩
  exact (mem_allFeasibleShifts_iff).mpr
    ((pathTargetLabel_eq_shift_and_accepts_iff hs_ne hchain dual).2.2.2.2.2.mp hacc_s)

private theorem nat_cast_le_two_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := nat_cast_le_two_pow n
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      push_cast; rw [pow_succ]; linarith

/-- Finite completeness of exponential arc throttling: for every `BDSPInstance`, there exists a
stage `K : ℕ` above which every arc of `RCSPPNode I` and `ExtRCSPPNode I` is included. -/
theorem exists_stage_all_arcs_unthrottled (I : BDSPInstance) :
    ∃ K : ℕ, ∀ k ≥ K,
      (∀ u v : RCSPPNode I, hasThrottledArc I (arcThrottleBound k) u v ↔ hasRCSPPArc I u v) ∧
      (∀ u v : ExtRCSPPNode I,
        hasThrottledExtArc I (arcThrottleBound k) u v ↔ hasExtRCSPPArc I u v) := by
  classical
  let costs : Finset ℝ :=
    (Finset.univ : Finset (RCSPPNode I × RCSPPNode I)).image fun p => arcCost I p.1 p.2
  have hne : costs.Nonempty :=
    ⟨arcCost I .source .source, Finset.mem_image.mpr ⟨(.source, .source), Finset.mem_univ _, rfl⟩⟩
  let M := costs.max' hne
  obtain ⟨K, hK⟩ := exists_nat_gt M
  have hpow := nat_cast_le_two_pow K
  have hM_le : M ≤ arcThrottleBound K := by
    rw [arcThrottleBound_def, initArcThrottle]; linarith
  refine ⟨K, fun k hk => ⟨fun u v => ?_, fun u v => ?_⟩⟩
  · refine ⟨fun h => h.1, fun harc => ⟨harc, ?_⟩⟩
    have hu_le : arcCost I u v ≤ M :=
      Finset.le_max' costs _ (Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩)
    rw [arcThrottleBound_def, initArcThrottle] at hM_le ⊢
    have hp : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  · refine ⟨fun h => h.1, fun harc => ⟨harc, ?_⟩⟩
    have hu_le : arcCost I (extNodeProj u) (extNodeProj v) ≤ M :=
      Finset.le_max' costs _
        (Finset.mem_image.mpr ⟨(extNodeProj u, extNodeProj v), Finset.mem_univ _, rfl⟩)
    rw [arcThrottleBound_def, initArcThrottle] at hM_le ⊢
    have hp : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith

end Papers.arxiv_2505_02485
