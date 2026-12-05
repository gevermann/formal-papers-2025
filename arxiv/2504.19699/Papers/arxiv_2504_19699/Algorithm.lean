module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Sonja Wogrin, "Optimal
   Virtual Power Plant Investment Planning via Time Series Aggregation with Bounded Error",
   arXiv:2504.19699, https://arxiv.org/abs/2504.19699. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19699.Defs

import Papers.arxiv_2504_19699.FullScale
import Papers.arxiv_2504_19699.AggregationBounds
import Papers.arxiv_2504_19699.OperationalOptimization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convergence Guarantees and Bound Properties of Algorithm 1 (Iterative TSA)

Formalization of the iterative Time Series Aggregation (TSA) method of Section 2.4, Equation
`(7)`, and Algorithm 1, together with the `0 ≤ d^{ns}` constrained variant:

1. **Loop control, optimality gap, and cluster-budget updates**: non-vacuous entry into iteration
   `0`, monotonicity and positivity-guarded properties of `clusterCountUpdate`, and bridges from
   `tsaRelGap` to `Optimization.relativeOptimalityGap` and
   `Optimization.eps_optimal_of_relativeOptimalityGap_le`.
2. **Per-step validity regardless of clustering**: every step `IsTsaStep` (resp.
   `IsTsaNonnegNsStep`) yields a full-scale feasible schedule, valid lower and upper bounds
   bracketing `fullScaleOptVal inst` (resp. `fullScaleNonnegNsOptVal inst`), monotonic tightening
   after iteration `0`, exact zero-gap recovery when the singleton partition `⊥` is chosen, and
   unconditional step existence under `0 ≤ F_{g,t}` and `0 ≤ \underline{X}_g` (plus `0 ≤ D_t` for
   `0 ≤ d^{ns}`).
3. **Full execution trace theorems (`IsTsaRun` and `IsTsaNonnegNsRun`)**: iteration counter
   tracking, hard bound `n ≤ params.maxIter + 1`, automatic positivity `0 < n` on termination,
   monotone lower bounds, antitone upper bounds, antitone relative optimality gaps, monotone
   cluster counts, termination case split (tolerance reached vs. iteration cap exhausted),
   `ε`-optimality certificates, and existence of finite terminal runs for arbitrary clustering
   schedules `pickPart`.

## Main declarations

- **Loop guard, gap, and cluster updates**: `tsaLoopCond_init`,
  `clusterCountUpdate_eq_self_of_nonneg_lt_one`, `clusters_le_clusterCountUpdate`,
  `clusters_lt_clusterCountUpdate`, `tsaRelGap_nonneg`, `tsaRelGap_self`, `tsaRelGap_le_iff`.
- **Single-step theorems (`IsTsaStep`)**: `tsaStep_iter`, `tsaStep_gap`, `tsaStep_clusters`,
  `tsaStep_subproblem_bounds`, `tsaStep_bounds`, `tsaStep_lb_le`, `tsaStep_ub_le`,
  `tsaStep_bot_exact`, `exists_tsaStep`.
- **Single-step theorems (`IsTsaNonnegNsStep`)**: `tsaNonnegNsStep_iter`, `tsaNonnegNsStep_gap`,
  `tsaNonnegNsStep_clusters`, `tsaNonnegNsStep_subproblem_bounds`, `tsaNonnegNsStep_bounds`,
  `tsaNonnegNsStep_lb_le`, `tsaNonnegNsStep_ub_le`, `tsaNonnegNsStep_bot_exact`,
  `exists_tsaNonnegNsStep`.
- **Trace theorems (`IsTsaRun`)**: `tsaRun_iter`, `tsaRun_length_le`, `tsaRun_terminal_pos`,
  `tsaRun_gap_eq`, `tsaRun_bounds`, `tsaRun_terminal_bounds`, `tsaRun_feasible_schedules`,
  `tsaRun_lb_mono`, `tsaRun_ub_antitone`, `tsaRun_relGap_antitone`, `tsaRun_clusters_mono`,
  `tsaRun_terminal_cases`, `tsaRun_eps_optimal`, `tsaRun_eps_optimal_of_early_stop`,
  `exists_terminal_tsaRun`.
- **Trace theorems (`IsTsaNonnegNsRun`)**: `tsaNonnegNsRun_iter`, `tsaNonnegNsRun_length_le`,
  `tsaNonnegNsRun_terminal_pos`, `tsaNonnegNsRun_gap_eq`, `tsaNonnegNsRun_bounds`,
  `tsaNonnegNsRun_terminal_bounds`, `tsaNonnegNsRun_feasible_schedules`,
  `tsaNonnegNsRun_lb_mono`, `tsaNonnegNsRun_ub_antitone`, `tsaNonnegNsRun_relGap_antitone`,
  `tsaNonnegNsRun_clusters_mono`, `tsaNonnegNsRun_terminal_cases`,
  `tsaNonnegNsRun_eps_optimal`, `tsaNonnegNsRun_eps_optimal_of_early_stop`,
  `exists_terminal_tsaNonnegNsRun`.

## Source correspondence

- Section 2.4, Equation `(7)`,
  and Algorithm 1: clustering-independent lower/upper bound validity
  (`tsaStep_bounds`, `tsaRun_bounds`), guaranteed full-scale feasibility at every iteration
  (`tsaStep_subproblem_bounds`, `tsaRun_feasible_schedules`), monotone bound and gap tightening
  (`tsaRun_lb_mono`, `tsaRun_ub_antitone`, `tsaRun_relGap_antitone`), finite termination and
  `ε`-optimality certificates (`tsaRun_terminal_cases`, `tsaRun_eps_optimal`,
  `exists_terminal_tsaRun`), and exact convergence at full temporal resolution `⊥`
  (`tsaStep_bot_exact`), together with their `0 ≤ d^{ns}` counterparts.

## Formalization Notes

None.
-/

@[expose] public section

namespace VppPlanning

/-! ### 1. Loop guard, optimality gap, and cluster-count updates -/

section LoopGapAndClusters

/-- The initial state `initTsaState params` always enters the `while` loop of Algorithm 1 because
its optimality gap is `+∞` and `0 ≤ params.maxIter`. -/
theorem tsaLoopCond_init (params : TsaParams) :
    tsaLoopCond params (initTsaState params) := by
  rw [tsaLoopCond_iff, initTsaState_gap, initTsaState_iter]
  exact ⟨WithTop.coe_lt_top _, Nat.zero_le _⟩

/-- When `0 ≤ gapVal < 1`, the adaptive cluster update `K^{i+1} = K^i + α ⌊gapVal⌋` leaves `K^i`
unchanged. -/
theorem clusterCountUpdate_eq_self_of_nonneg_lt_one (clusters alpha : ℕ) {gapVal : ℝ}
    (hNonneg : 0 ≤ gapVal) (hLt : gapVal < 1) :
    clusterCountUpdate clusters alpha gapVal = clusters := by
  have hFlNonneg : 0 ≤ ⌊gapVal⌋ := Int.floor_nonneg.mpr hNonneg
  have hFlLt : ⌊gapVal⌋ < 1 := Int.floor_lt.mpr (by simpa using hLt)
  have hFlZero : ⌊gapVal⌋ = 0 := by omega
  rw [clusterCountUpdate_apply, hFlZero, mul_zero, add_zero, Int.toNat_natCast]

/-- Whenever `0 ≤ gapVal`, updating the cluster count cannot decrease the cluster budget. -/
theorem clusters_le_clusterCountUpdate (clusters alpha : ℕ) {gapVal : ℝ} (hNonneg : 0 ≤ gapVal) :
    clusters ≤ clusterCountUpdate clusters alpha gapVal := by
  have hFlNonneg : 0 ≤ ⌊gapVal⌋ := Int.floor_nonneg.mpr hNonneg
  have hProd : (0 : ℤ) ≤ (alpha : ℤ) * ⌊gapVal⌋ := mul_nonneg (Nat.cast_nonneg _) hFlNonneg
  rw [clusterCountUpdate_apply]
  omega

/-- Whenever `0 < alpha` and `1 ≤ gapVal`, updating the cluster count strictly increases the
cluster budget. -/
theorem clusters_lt_clusterCountUpdate {clusters alpha : ℕ} {gapVal : ℝ} (hAlpha : 0 < alpha)
    (hOne : 1 ≤ gapVal) :
    clusters < clusterCountUpdate clusters alpha gapVal := by
  have hFlOne : (1 : ℤ) ≤ ⌊gapVal⌋ := Int.le_floor.mpr (by simpa using hOne)
  have hProd : (alpha : ℤ) ≤ (alpha : ℤ) * ⌊gapVal⌋ := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hFlOne (Nat.cast_nonneg alpha)
  rw [clusterCountUpdate_apply]
  omega

/-- For `0 < ub` and `lb ≤ ub`, the relative optimality gap `tsaRelGap ub lb` is nonnegative. -/
theorem tsaRelGap_nonneg {ub lb : ℝ} (hPos : 0 < ub) (hLe : lb ≤ ub) :
    0 ≤ tsaRelGap ub lb := by
  rw [tsaRelGap_def]
  exact Optimization.relativeOptimalityGap_nonneg hPos hLe

/-- When `ub = lb`, the relative optimality gap vanishes unconditionally. -/
theorem tsaRelGap_self (ub : ℝ) : tsaRelGap ub ub = 0 := by
  rw [tsaRelGap_apply, sub_self, zero_div]

/-- For `0 < ub`, `tsaRelGap ub lb ≤ ε` holds iff `(1 - ε) * ub ≤ lb`. -/
theorem tsaRelGap_le_iff {ub lb ε : ℝ} (hPos : 0 < ub) :
    tsaRelGap ub lb ≤ ε ↔ (1 - ε) * ub ≤ lb := by
  rw [tsaRelGap_def]
  exact Optimization.relativeOptimalityGap_le_iff hPos

end LoopGapAndClusters

/-! ### 2. Single-iteration analysis of `IsTsaStep` and `IsTsaNonnegNsStep` -/

section SingleStep

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]

/-- Every transition `IsTsaStep` increments the iteration counter `iter` by `1`. -/
theorem tsaStep_iter {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaStep inst params P s s') :
    s'.iter = s.iter + 1 := by
  obtain ⟨_, _, _, _, _, hEq⟩ := isTsaStep_iff.mp hStep
  subst hEq
  rfl

/-- Every transition `IsTsaStep` stores `(tsaRelGap s'.ub s'.lb : WithTop ℝ)` in `s'.gap`. -/
theorem tsaStep_gap {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaStep inst params P s s') :
    s'.gap = (tsaRelGap s'.ub s'.lb : WithTop ℝ) := by
  obtain ⟨_, _, _, _, _, hEq⟩ := isTsaStep_iff.mp hStep
  subst hEq
  rfl

/-- Every transition `IsTsaStep` updates `clusters` using `clusterCountUpdate`. -/
theorem tsaStep_clusters {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaStep inst params P s s') :
    s'.clusters = clusterCountUpdate s.clusters params.alpha (tsaRelGap s'.ub s'.lb) := by
  obtain ⟨_, _, _, _, _, hEq⟩ := isTsaStep_iff.mp hStep
  subst hEq
  rfl

/-- Extracts the aggregated and operational solutions witnessing `IsTsaStep inst params P s s'`,
together with full-scale feasibility of the lifted dispatch, optimality identities, bound
inequalities, and exact `s'.lb` / `s'.ub` update equations. -/
theorem tsaStep_subproblem_bounds {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaStep inst params P s s') :
    ∃ (zHat : VppSchedule G P.parts) (disp : T → PeriodDispatch G),
      IsAggFeasible inst P zHat ∧
      IsOpFeasible inst (FirstStageInv.ofSchedule zHat) disp ∧
      VppSchedule.ofStages (FirstStageInv.ofSchedule zHat) disp ∈ fullScaleFeasibleSet inst ∧
      aggObj inst P zHat = aggOptVal inst P ∧
      opObj inst (FirstStageInv.ofSchedule zHat) disp =
        opOptVal inst (FirstStageInv.ofSchedule zHat) ∧
      aggObj inst P zHat ≤ fullScaleOptVal inst ∧
      fullScaleOptVal inst ≤ opObj inst (FirstStageInv.ofSchedule zHat) disp ∧
      (s.iter = 0 →
        s'.lb = aggObj inst P zHat ∧ s'.ub = opObj inst (FirstStageInv.ofSchedule zHat) disp) ∧
      (s.iter ≠ 0 →
        s'.lb = max s.lb (aggObj inst P zHat) ∧
        s'.ub = min s.ub (opObj inst (FirstStageInv.ofSchedule zHat) disp)) := by
  obtain ⟨zHat, disp, hzMem, hzMin, hDispAll, hEq⟩ := isTsaStep_iff.mp hStep
  let inv := FirstStageInv.ofSchedule zHat
  have hzFeas : IsAggFeasible inst P zHat := mem_aggFeasibleSet_iff.mp hzMem
  have hInv : IsInvFeasible inst inv := isInvFeasible_ofSchedule_of_isAggFeasible inst P hzFeas
  have hDispSet : disp ∈ opFeasibleSet inst inv := by
    rw [opFeasibleSet_eq_pi]
    exact fun t _ ↦ (hDispAll t).1
  have hOpFeas : IsOpFeasible inst inv disp := mem_opFeasibleSet_iff.mp hDispSet
  have hFullMem : VppSchedule.ofStages inv disp ∈ fullScaleFeasibleSet inst :=
    ofStages_mem_fullScaleFeasibleSet inst inv hInv hDispSet
  have hAggEq : aggObj inst P zHat = aggOptVal inst P :=
    (isMinOn_agg_iff_obj_eq_optVal inst P hzMem).mp hzMin
  have hOpMin : IsMinOn (opObj inst inv) (opFeasibleSet inst inv) disp :=
    (isMinOn_op_iff_forall_isMinOn_periodOp inst inv hDispSet).mpr fun t ↦ (hDispAll t).2
  have hOpEq : opObj inst inv disp = opOptVal inst inv :=
    (isMinOn_op_iff_obj_eq_optVal inst inv hDispSet).mp hOpMin
  have hLbLe : aggObj inst P zHat ≤ fullScaleOptVal inst := by
    rw [hAggEq]
    exact aggOptVal_le_fullScaleOptVal inst P
  have hLeUb : fullScaleOptVal inst ≤ opObj inst inv disp :=
    fullScaleOptVal_le_opObj inst inv hInv hDispSet
  refine ⟨zHat, disp, hzFeas, hOpFeas, hFullMem, hAggEq, hOpEq, hLbLe, hLeUb, ?_, ?_⟩
  · intro h0
    rw [hEq]
    simp [h0]
  · intro hne
    rw [hEq]
    simp [hne]

/-- If `s.iter = 0` or `s.lb ≤ fullScaleOptVal inst ≤ s.ub`, then the successor state `s'` of any
`IsTsaStep` (for any clustering partition `P`) satisfies `s'.lb ≤ fullScaleOptVal inst ≤ s'.ub`. -/
theorem tsaStep_bounds {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaStep inst params P s s')
    (hPrev : s.iter = 0 ∨ (s.lb ≤ fullScaleOptVal inst ∧ fullScaleOptVal inst ≤ s.ub)) :
    s'.lb ≤ fullScaleOptVal inst ∧ fullScaleOptVal inst ≤ s'.ub := by
  obtain ⟨_, _, _, _, _, _, _, hLbLe, hLeUb, hZero, hPos⟩ := tsaStep_subproblem_bounds hStep
  by_cases h0 : s.iter = 0
  · obtain ⟨hLbEq, hUbEq⟩ := hZero h0
    rw [hLbEq, hUbEq]
    exact ⟨hLbLe, hLeUb⟩
  · have hBounds := hPrev.resolve_left h0
    obtain ⟨hLbEq, hUbEq⟩ := hPos h0
    rw [hLbEq, hUbEq]
    exact ⟨max_le hBounds.1 hLbLe, le_min hBounds.2 hLeUb⟩

/-- After initialization (`s.iter ≠ 0`), any `IsTsaStep` cannot decrease the lower bound `lb`. -/
theorem tsaStep_lb_le {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaStep inst params P s s') (hne : s.iter ≠ 0) :
    s.lb ≤ s'.lb := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hPos⟩ := tsaStep_subproblem_bounds hStep
  rw [(hPos hne).1]
  exact le_max_left _ _

/-- After initialization (`s.iter ≠ 0`), any `IsTsaStep` cannot increase the upper bound `ub`. -/
theorem tsaStep_ub_le {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaStep inst params P s s') (hne : s.iter ≠ 0) :
    s'.ub ≤ s.ub := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hPos⟩ := tsaStep_subproblem_bounds hStep
  rw [(hPos hne).2]
  exact min_le_left _ _

/-- Exactness at full temporal resolution: if `IsTsaStep` is executed with the discrete singleton
partition `⊥` from an initial or valid-bound state, then both `s'.lb` and `s'.ub` equal
`fullScaleOptVal inst` and the relative optimality gap vanishes. -/
theorem tsaStep_bot_exact {inst : VppInstance G T} {params : TsaParams} {s s' : TsaState}
    (hStep : IsTsaStep inst params ⊥ s s')
    (hPrev : s.iter = 0 ∨ (s.lb ≤ fullScaleOptVal inst ∧ fullScaleOptVal inst ≤ s.ub)) :
    s'.lb = fullScaleOptVal inst ∧ s'.ub = fullScaleOptVal inst ∧
      s'.gap = ((0 : ℝ) : WithTop ℝ) := by
  obtain ⟨zHat, disp, hzMem, hzMin, hDispAll, hEq⟩ := isTsaStep_iff.mp hStep
  let inv := FirstStageInv.ofSchedule zHat
  have hzFeas : IsAggFeasible inst ⊥ zHat := mem_aggFeasibleSet_iff.mp hzMem
  have hInv : IsInvFeasible inst inv := isInvFeasible_ofSchedule_of_isAggFeasible inst ⊥ hzFeas
  have hDispSet : disp ∈ opFeasibleSet inst inv := by
    rw [opFeasibleSet_eq_pi]
    exact fun t _ ↦ (hDispAll t).1
  have hOpMin : IsMinOn (opObj inst inv) (opFeasibleSet inst inv) disp :=
    (isMinOn_op_iff_forall_isMinOn_periodOp inst inv hDispSet).mpr fun t ↦ (hDispAll t).2
  have hTildeLb : aggObj inst ⊥ zHat = fullScaleOptVal inst :=
    ((isMinOn_agg_iff_obj_eq_optVal inst ⊥ hzMem).mp hzMin).trans
      (aggOptVal_bot_eq_fullScaleOptVal inst)
  let zFull := liftBotAggSchedule zHat
  have hzFull : IsFullScaleFeasible inst zFull := liftBotAggSchedule_isFullScaleFeasible inst hzFeas
  have hInvFull : FirstStageInv.ofSchedule zFull = inv := by
    ext g <;> simp [inv, zFull, liftBotAggSchedule_cap, liftBotAggSchedule_built]
  have hzDisp : zFull.periodDispatch ∈ opFeasibleSet inst inv := by
    rw [mem_opFeasibleSet_iff, ← hInvFull]
    exact (isFullScaleFeasible_iff_inv_and_op inst zFull).mp hzFull |>.2
  have hOpLe : opObj inst inv disp ≤ fullScaleOptVal inst := calc
    opObj inst inv disp ≤ opObj inst inv zFull.periodDispatch := hOpMin hzDisp
    _ = fullScaleObj inst zFull := by rw [← hInvFull, ← fullScaleObj_eq_opObj]
    _ = aggObj inst ⊥ zHat := fullScaleObj_liftBotAggSchedule inst zHat
    _ = fullScaleOptVal inst := hTildeLb
  have hTildeUb : opObj inst inv disp = fullScaleOptVal inst :=
    le_antisymm hOpLe (fullScaleOptVal_le_opObj inst inv hInv hDispSet)
  have hBounds : s'.lb = fullScaleOptVal inst ∧ s'.ub = fullScaleOptVal inst := by
    rw [hEq]
    dsimp only
    by_cases h0 : s.iter = 0
    · simp only [h0, ↓reduceIte]
      exact ⟨hTildeLb, hTildeUb⟩
    · have hP := hPrev.resolve_left h0
      simp only [h0, ↓reduceIte]
      exact ⟨(max_eq_right (hTildeLb ▸ hP.1)).trans hTildeLb,
        (min_eq_right (hTildeUb ▸ hP.2)).trans hTildeUb⟩
  refine ⟨hBounds.1, hBounds.2, ?_⟩
  rw [tsaStep_gap hStep, hBounds.1, hBounds.2, tsaRelGap_self]

/-- Existence of a transition `IsTsaStep` for any partition `P` and state `s`, under nonnegative
capacity factors `0 ≤ F_{g,t}` and nonnegative minimum capacities `0 ≤ \underline{X}_g`. -/
theorem exists_tsaStep (inst : VppInstance G T) (params : TsaParams)
    (P : Finpartition (Finset.univ : Finset T)) (s : TsaState)
    (hFac : ∀ g : G, ∀ t : T, 0 ≤ inst.capFactor g t) (hCapMin : ∀ g : G, 0 ≤ inst.capMin g) :
    ∃ s' : TsaState, IsTsaStep inst params P s s' := by
  obtain ⟨zHat, hzMem, hzMin⟩ := exists_isMinOn_agg inst P
  have hzFeas : IsAggFeasible inst P zHat := mem_aggFeasibleSet_iff.mp hzMem
  obtain ⟨disp, hDisp, _, hPerMin, _, _⟩ :=
    exists_op_min_of_isAggFeasible inst P hFac hCapMin hzFeas
  rw [opFeasibleSet_eq_pi] at hDisp
  let tildeLB := aggObj inst P zHat
  let tildeUB := opObj inst (FirstStageInv.ofSchedule zHat) disp
  let lb' := if s.iter = 0 then tildeLB else max s.lb tildeLB
  let ub' := if s.iter = 0 then tildeUB else min s.ub tildeUB
  let eps' := tsaRelGap ub' lb'
  refine ⟨⟨s.iter + 1, clusterCountUpdate s.clusters params.alpha eps', lb', ub',
    (eps' : WithTop ℝ)⟩, ?_⟩
  exact isTsaStep_iff.mpr ⟨zHat, disp, hzMem, hzMin, fun t ↦ ⟨hDisp t trivial, hPerMin t⟩, rfl⟩

/-- Every transition `IsTsaNonnegNsStep` increments the iteration counter `iter` by `1`. -/
theorem tsaNonnegNsStep_iter {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaNonnegNsStep inst params P s s') :
    s'.iter = s.iter + 1 := by
  obtain ⟨_, _, _, _, _, hEq⟩ := isTsaNonnegNsStep_iff.mp hStep
  subst hEq
  rfl

/-- Every transition `IsTsaNonnegNsStep` stores `(tsaRelGap s'.ub s'.lb : WithTop ℝ)` in
`s'.gap`. -/
theorem tsaNonnegNsStep_gap {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaNonnegNsStep inst params P s s') :
    s'.gap = (tsaRelGap s'.ub s'.lb : WithTop ℝ) := by
  obtain ⟨_, _, _, _, _, hEq⟩ := isTsaNonnegNsStep_iff.mp hStep
  subst hEq
  rfl

/-- Every transition `IsTsaNonnegNsStep` updates `clusters` using `clusterCountUpdate`. -/
theorem tsaNonnegNsStep_clusters {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaNonnegNsStep inst params P s s') :
    s'.clusters = clusterCountUpdate s.clusters params.alpha (tsaRelGap s'.ub s'.lb) := by
  obtain ⟨_, _, _, _, _, hEq⟩ := isTsaNonnegNsStep_iff.mp hStep
  subst hEq
  rfl

/-- Extracts the aggregated and operational solutions witnessing `IsTsaNonnegNsStep`, together
with `0 ≤ d^{ns}` full-scale feasibility of the lifted dispatch, optimality identities, bound
inequalities, and exact `s'.lb` / `s'.ub` update equations. -/
theorem tsaNonnegNsStep_subproblem_bounds {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaNonnegNsStep inst params P s s') :
    ∃ (zHat : VppSchedule G P.parts) (disp : T → PeriodDispatch G),
      IsAggNonnegNsFeasible inst P zHat ∧
      IsOpNonnegNsFeasible inst (FirstStageInv.ofSchedule zHat) disp ∧
      VppSchedule.ofStages (FirstStageInv.ofSchedule zHat) disp ∈
        fullScaleNonnegNsFeasibleSet inst ∧
      aggObj inst P zHat = aggNonnegNsOptVal inst P ∧
      opObj inst (FirstStageInv.ofSchedule zHat) disp =
        opNonnegNsOptVal inst (FirstStageInv.ofSchedule zHat) ∧
      aggObj inst P zHat ≤ fullScaleNonnegNsOptVal inst ∧
      fullScaleNonnegNsOptVal inst ≤ opObj inst (FirstStageInv.ofSchedule zHat) disp ∧
      (s.iter = 0 →
        s'.lb = aggObj inst P zHat ∧ s'.ub = opObj inst (FirstStageInv.ofSchedule zHat) disp) ∧
      (s.iter ≠ 0 →
        s'.lb = max s.lb (aggObj inst P zHat) ∧
        s'.ub = min s.ub (opObj inst (FirstStageInv.ofSchedule zHat) disp)) := by
  obtain ⟨zHat, disp, hzMem, hzMin, hDispAll, hEq⟩ := isTsaNonnegNsStep_iff.mp hStep
  let inv := FirstStageInv.ofSchedule zHat
  have hzFeas : IsAggNonnegNsFeasible inst P zHat := mem_aggNonnegNsFeasibleSet_iff.mp hzMem
  have hInv : IsInvFeasible inst inv :=
    isInvFeasible_ofSchedule_of_isAggNonnegNsFeasible inst P hzFeas
  have hDispSet : disp ∈ opNonnegNsFeasibleSet inst inv := by
    rw [opNonnegNsFeasibleSet_eq_pi]
    exact fun t _ ↦ (hDispAll t).1
  have hOpFeas : IsOpNonnegNsFeasible inst inv disp := mem_opNonnegNsFeasibleSet_iff.mp hDispSet
  have hFullMem : VppSchedule.ofStages inv disp ∈ fullScaleNonnegNsFeasibleSet inst :=
    ofStages_mem_fullScaleNonnegNsFeasibleSet inst inv hInv hDispSet
  have hAggEq : aggObj inst P zHat = aggNonnegNsOptVal inst P := by
    rw [aggNonnegNsOptVal_apply]
    exact (Optimization.sInf_eq_value_of_isMinOn hzMin hzMem).symm
  have hOpMin : IsMinOn (opObj inst inv) (opNonnegNsFeasibleSet inst inv) disp :=
    (isMinOn_opNonnegNs_iff_forall_isMinOn_periodOpNonnegNs inst inv hDispSet).mpr
      fun t ↦ (hDispAll t).2
  have hOpEq : opObj inst inv disp = opNonnegNsOptVal inst inv :=
    (isMinOn_opNonnegNs_iff_obj_eq_optVal inst inv hDispSet).mp hOpMin
  have hLbLe : aggObj inst P zHat ≤ fullScaleNonnegNsOptVal inst := by
    rw [fullScaleNonnegNsOptVal_apply]
    refine le_csInf ⟨fullScaleObj inst (VppSchedule.ofStages inv disp),
      VppSchedule.ofStages inv disp, hFullMem, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [← aggObj_aggregateSchedule inst P z]
    exact hzMin
      (proposition_one_nonnegNs_feasible inst P (mem_fullScaleNonnegNsFeasibleSet_iff.mp hz))
  have hLeUb : fullScaleNonnegNsOptVal inst ≤ opObj inst inv disp :=
    fullScaleNonnegNsOptVal_le_opObj inst inv hInv hDispSet
  refine ⟨zHat, disp, hzFeas, hOpFeas, hFullMem, hAggEq, hOpEq, hLbLe, hLeUb, ?_, ?_⟩
  · intro h0
    rw [hEq]
    simp [h0]
  · intro hne
    rw [hEq]
    simp [hne]

/-- If `s.iter = 0` or `s.lb ≤ fullScaleNonnegNsOptVal inst ≤ s.ub`, then the successor state `s'`
of any `IsTsaNonnegNsStep` brackets `fullScaleNonnegNsOptVal inst`. -/
theorem tsaNonnegNsStep_bounds {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaNonnegNsStep inst params P s s')
    (hPrev : s.iter = 0 ∨
      (s.lb ≤ fullScaleNonnegNsOptVal inst ∧ fullScaleNonnegNsOptVal inst ≤ s.ub)) :
    s'.lb ≤ fullScaleNonnegNsOptVal inst ∧ fullScaleNonnegNsOptVal inst ≤ s'.ub := by
  obtain ⟨_, _, _, _, _, _, _, hLbLe, hLeUb, hZero, hPos⟩ := tsaNonnegNsStep_subproblem_bounds hStep
  by_cases h0 : s.iter = 0
  · obtain ⟨hLbEq, hUbEq⟩ := hZero h0
    rw [hLbEq, hUbEq]
    exact ⟨hLbLe, hLeUb⟩
  · have hBounds := hPrev.resolve_left h0
    obtain ⟨hLbEq, hUbEq⟩ := hPos h0
    rw [hLbEq, hUbEq]
    exact ⟨max_le hBounds.1 hLbLe, le_min hBounds.2 hLeUb⟩

/-- After initialization (`s.iter ≠ 0`), any `IsTsaNonnegNsStep` cannot decrease `lb`. -/
theorem tsaNonnegNsStep_lb_le {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaNonnegNsStep inst params P s s') (hne : s.iter ≠ 0) :
    s.lb ≤ s'.lb := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hPos⟩ := tsaNonnegNsStep_subproblem_bounds hStep
  rw [(hPos hne).1]
  exact le_max_left _ _

/-- After initialization (`s.iter ≠ 0`), any `IsTsaNonnegNsStep` cannot increase `ub`. -/
theorem tsaNonnegNsStep_ub_le {inst : VppInstance G T} {params : TsaParams}
    {P : Finpartition (Finset.univ : Finset T)} {s s' : TsaState}
    (hStep : IsTsaNonnegNsStep inst params P s s') (hne : s.iter ≠ 0) :
    s'.ub ≤ s.ub := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hPos⟩ := tsaNonnegNsStep_subproblem_bounds hStep
  rw [(hPos hne).2]
  exact min_le_left _ _

/-- Exactness at full temporal resolution for `0 ≤ d^{ns}`: executing `IsTsaNonnegNsStep` with
the discrete singleton partition `⊥` collapses `s'.lb = s'.ub = fullScaleNonnegNsOptVal inst` and
yields zero optimality gap. -/
theorem tsaNonnegNsStep_bot_exact {inst : VppInstance G T} {params : TsaParams} {s s' : TsaState}
    (hStep : IsTsaNonnegNsStep inst params ⊥ s s')
    (hPrev : s.iter = 0 ∨
      (s.lb ≤ fullScaleNonnegNsOptVal inst ∧ fullScaleNonnegNsOptVal inst ≤ s.ub)) :
    s'.lb = fullScaleNonnegNsOptVal inst ∧ s'.ub = fullScaleNonnegNsOptVal inst ∧
      s'.gap = ((0 : ℝ) : WithTop ℝ) := by
  obtain ⟨zHat, disp, hzMem, hzMin, hDispAll, hEq⟩ := isTsaNonnegNsStep_iff.mp hStep
  let inv := FirstStageInv.ofSchedule zHat
  have hzFeas : IsAggNonnegNsFeasible inst ⊥ zHat := mem_aggNonnegNsFeasibleSet_iff.mp hzMem
  have hInv : IsInvFeasible inst inv :=
    isInvFeasible_ofSchedule_of_isAggNonnegNsFeasible inst ⊥ hzFeas
  have hDispSet : disp ∈ opNonnegNsFeasibleSet inst inv := by
    rw [opNonnegNsFeasibleSet_eq_pi]
    exact fun t _ ↦ (hDispAll t).1
  have hOpMin : IsMinOn (opObj inst inv) (opNonnegNsFeasibleSet inst inv) disp :=
    (isMinOn_opNonnegNs_iff_forall_isMinOn_periodOpNonnegNs inst inv hDispSet).mpr
      fun t ↦ (hDispAll t).2
  have hTildeLb : aggObj inst ⊥ zHat = fullScaleNonnegNsOptVal inst := by
    calc
      aggObj inst ⊥ zHat = aggNonnegNsOptVal inst ⊥ := by
        rw [aggNonnegNsOptVal_apply]
        exact (Optimization.sInf_eq_value_of_isMinOn hzMin hzMem).symm
      _ = fullScaleNonnegNsOptVal inst := aggNonnegNsOptVal_bot_eq_fullScaleNonnegNsOptVal inst
  let zFull := liftBotAggSchedule zHat
  have hzFull : IsFullScaleNonnegNsFeasible inst zFull := by
    refine ⟨liftBotAggSchedule_isFullScaleFeasible inst (isAggNonnegNsFeasible_iff.mp hzFeas).1,
      fun t ↦ ?_⟩
    rw [liftBotAggSchedule_unserved]
    exact (isAggNonnegNsFeasible_iff.mp hzFeas).2 _
  have hInvFull : FirstStageInv.ofSchedule zFull = inv := by
    ext g <;> simp [inv, zFull, liftBotAggSchedule_cap, liftBotAggSchedule_built]
  have hzDisp : zFull.periodDispatch ∈ opNonnegNsFeasibleSet inst inv := by
    rw [mem_opNonnegNsFeasibleSet_iff, ← hInvFull]
    exact (isFullScaleNonnegNsFeasible_iff_inv_and_op inst zFull).mp hzFull |>.2
  have hOpLe : opObj inst inv disp ≤ fullScaleNonnegNsOptVal inst := calc
    opObj inst inv disp ≤ opObj inst inv zFull.periodDispatch := hOpMin hzDisp
    _ = fullScaleObj inst zFull := by rw [← hInvFull, ← fullScaleObj_eq_opObj]
    _ = aggObj inst ⊥ zHat := fullScaleObj_liftBotAggSchedule inst zHat
    _ = fullScaleNonnegNsOptVal inst := hTildeLb
  have hTildeUb : opObj inst inv disp = fullScaleNonnegNsOptVal inst :=
    le_antisymm hOpLe (fullScaleNonnegNsOptVal_le_opObj inst inv hInv hDispSet)
  have hBounds : s'.lb = fullScaleNonnegNsOptVal inst ∧ s'.ub = fullScaleNonnegNsOptVal inst := by
    rw [hEq]
    dsimp only
    by_cases h0 : s.iter = 0
    · simp only [h0, ↓reduceIte]
      exact ⟨hTildeLb, hTildeUb⟩
    · have hP := hPrev.resolve_left h0
      simp only [h0, ↓reduceIte]
      exact ⟨(max_eq_right (hTildeLb ▸ hP.1)).trans hTildeLb,
        (min_eq_right (hTildeUb ▸ hP.2)).trans hTildeUb⟩
  refine ⟨hBounds.1, hBounds.2, ?_⟩
  rw [tsaNonnegNsStep_gap hStep, hBounds.1, hBounds.2, tsaRelGap_self]

/-- Existence of a transition `IsTsaNonnegNsStep` for any partition `P` and state `s`, under
`0 ≤ F_{g,t}`, `0 ≤ \underline{X}_g`, and `0 ≤ D_t`. -/
theorem exists_tsaNonnegNsStep (inst : VppInstance G T) (params : TsaParams)
    (P : Finpartition (Finset.univ : Finset T)) (s : TsaState)
    (hFac : ∀ g : G, ∀ t : T, 0 ≤ inst.capFactor g t) (hCapMin : ∀ g : G, 0 ≤ inst.capMin g)
    (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    ∃ s' : TsaState, IsTsaNonnegNsStep inst params P s s' := by
  obtain ⟨zHat, hzMem, hzMin⟩ := exists_isMinOn_aggNonnegNs inst P hDem
  have hzFeas : IsAggNonnegNsFeasible inst P zHat := mem_aggNonnegNsFeasibleSet_iff.mp hzMem
  obtain ⟨disp, hDisp, _, hPerMin, _, _⟩ :=
    exists_opNonnegNs_min_of_isAggNonnegNsFeasible inst P hFac hCapMin hDem hzFeas
  rw [opNonnegNsFeasibleSet_eq_pi] at hDisp
  let tildeLB := aggObj inst P zHat
  let tildeUB := opObj inst (FirstStageInv.ofSchedule zHat) disp
  let lb' := if s.iter = 0 then tildeLB else max s.lb tildeLB
  let ub' := if s.iter = 0 then tildeUB else min s.ub tildeUB
  let eps' := tsaRelGap ub' lb'
  refine ⟨⟨s.iter + 1, clusterCountUpdate s.clusters params.alpha eps', lb', ub',
    (eps' : WithTop ℝ)⟩, ?_⟩
  exact isTsaNonnegNsStep_iff.mpr
    ⟨zHat, disp, hzMem, hzMin, fun t ↦ ⟨hDisp t trivial, hPerMin t⟩, rfl⟩

end SingleStep

/-! ### 3. Generic trace helpers (shared across unconstrained and `0 ≤ d^{ns}` runs) -/

section GenericTraceHelpers

private lemma trace_iter {T : Type*} [Fintype T] [DecidableEq T]
    {params : TsaParams} {Step : Finpartition (Finset.univ : Finset T) → TsaState → TsaState → Prop}
    {n : ℕ} {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState}
    (h0 : states 0 = initTsaState params)
    (hSteps : ∀ k : Fin n, tsaLoopCond params (states k.castSucc) ∧
      Step (parts k) (states k.castSucc) (states k.succ))
    (hIter : ∀ P s s', Step P s s' → s'.iter = s.iter + 1) :
    ∀ k : Fin (n + 1), (states k).iter = k.1 := by
  have hAux : ∀ (m : ℕ) (hm : m < n + 1), (states ⟨m, hm⟩).iter = m := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hZero : (⟨0, hm⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
      rw [hZero, h0, initTsaState_iter]
    | succ m ih =>
      intro hm
      have hmLt : m < n := Nat.lt_of_succ_lt_succ hm
      let p : Fin n := ⟨m, hmLt⟩
      have hpSucc : p.succ = ⟨m + 1, hm⟩ := Fin.ext rfl
      rw [← hpSucc, hIter _ _ _ (hSteps p).2]
      have hpCast : p.castSucc = ⟨m, Nat.lt_trans hmLt (Nat.lt_succ_self n)⟩ := Fin.ext rfl
      rw [hpCast, ih (Nat.lt_trans hmLt (Nat.lt_succ_self n))]
  intro k
  exact hAux k.1 k.2

private lemma trace_length_le {T : Type*} [Fintype T] [DecidableEq T]
    {params : TsaParams} {Step : Finpartition (Finset.univ : Finset T) → TsaState → TsaState → Prop}
    {n : ℕ} {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState}
    (h0 : states 0 = initTsaState params)
    (hSteps : ∀ k : Fin n, tsaLoopCond params (states k.castSucc) ∧
      Step (parts k) (states k.castSucc) (states k.succ))
    (hIter : ∀ P s s', Step P s s' → s'.iter = s.iter + 1) :
    n ≤ params.maxIter + 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    let k : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hLoop := (tsaLoopCond_iff).mp (hSteps k).1
    have hkIter : (states k.castSucc).iter = m := by
      simpa [k] using trace_iter h0 hSteps hIter k.castSucc
    omega

private lemma trace_terminal_pos
    {params : TsaParams} {n : ℕ} {states : Fin (n + 1) → TsaState}
    (h0 : states 0 = initTsaState params)
    (hTerm : ¬ tsaLoopCond params (states (Fin.last n))) :
    0 < n := by
  by_contra hZero
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hZero
  subst hn0
  have hLast : (Fin.last 0 : Fin 1) = 0 := Fin.ext rfl
  rw [hLast, h0] at hTerm
  exact hTerm (tsaLoopCond_init params)

private lemma trace_gap_eq {T : Type*} [Fintype T] [DecidableEq T]
    {params : TsaParams} {Step : Finpartition (Finset.univ : Finset T) → TsaState → TsaState → Prop}
    {n : ℕ} {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState}
    (hSteps : ∀ k : Fin n, tsaLoopCond params (states k.castSucc) ∧
      Step (parts k) (states k.castSucc) (states k.succ))
    (hGap : ∀ P s s', Step P s s' → s'.gap = (tsaRelGap s'.ub s'.lb : WithTop ℝ))
    {k : Fin (n + 1)} (hk : k.1 ≠ 0) :
    (states k).gap = (tsaRelGap (states k).ub (states k).lb : WithTop ℝ) := by
  have hkPos : 0 < k.1 := Nat.pos_of_ne_zero hk
  let p : Fin n := ⟨k.1 - 1, by omega⟩
  have hp : p.succ = k := Fin.ext (by simp [p]; omega)
  rw [← hp]
  exact hGap _ _ _ (hSteps p).2

private lemma trace_bounds {T : Type*} [Fintype T] [DecidableEq T]
    {params : TsaParams} {Step : Finpartition (Finset.univ : Finset T) → TsaState → TsaState → Prop}
    {v : ℝ} {n : ℕ} {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState}
    (h0 : states 0 = initTsaState params)
    (hSteps : ∀ k : Fin n, tsaLoopCond params (states k.castSucc) ∧
      Step (parts k) (states k.castSucc) (states k.succ))
    (hIter : ∀ P s s', Step P s s' → s'.iter = s.iter + 1)
    (hBounds : ∀ P s s', Step P s s' → (s.iter = 0 ∨ (s.lb ≤ v ∧ v ≤ s.ub)) →
      s'.lb ≤ v ∧ v ≤ s'.ub) :
    ∀ {k : Fin (n + 1)}, k.1 ≠ 0 → (states k).lb ≤ v ∧ v ≤ (states k).ub := by
  have hAux : ∀ (m : ℕ) (hm : m < n + 1), m ≠ 0 →
      (states ⟨m, hm⟩).lb ≤ v ∧ v ≤ (states ⟨m, hm⟩).ub := by
    intro m
    induction m with
    | zero => intro _ hne; exact absurd rfl hne
    | succ m ih =>
      intro hm _
      have hmLt : m < n := Nat.lt_of_succ_lt_succ hm
      let p : Fin n := ⟨m, hmLt⟩
      have hpSucc : p.succ = ⟨m + 1, hm⟩ := Fin.ext rfl
      have hpCast : p.castSucc = ⟨m, Nat.lt_trans hmLt (Nat.lt_succ_self n)⟩ := Fin.ext rfl
      rw [← hpSucc]
      refine hBounds _ _ _ (hSteps p).2 ?_
      by_cases hm0 : m = 0
      · left
        rw [trace_iter h0 hSteps hIter p.castSucc]
        exact hm0
      · right
        rw [hpCast]
        exact ih (Nat.lt_trans hmLt (Nat.lt_succ_self n)) hm0
  intro k hk
  exact hAux k.1 k.2 hk

private lemma fin_mono_of_step {n : ℕ} {α : Type*} [Preorder α] {f : Fin (n + 1) → α}
    {j k : Fin (n + 1)} (hjk : j ≤ k)
    (hStep : ∀ p : Fin n, j.1 ≤ p.1 → f p.castSucc ≤ f p.succ) :
    f j ≤ f k := by
  have hAux : ∀ m (hLe : j.1 ≤ m) (hm : m < n + 1), f j ≤ f ⟨m, hm⟩ := by
    intro m hLe
    induction m, hLe using Nat.le_induction with
    | base =>
      intro hm
      have hjEq : (⟨j.1, hm⟩ : Fin (n + 1)) = j := Fin.ext rfl
      rw [hjEq]
    | succ m hjm ih =>
      intro hm
      have hmLt : m < n := Nat.lt_of_succ_lt_succ hm
      let p : Fin n := ⟨m, hmLt⟩
      have hpSucc : p.succ = ⟨m + 1, hm⟩ := Fin.ext rfl
      have hpCast : p.castSucc = ⟨m, Nat.lt_trans hmLt (Nat.lt_succ_self n)⟩ := Fin.ext rfl
      rw [← hpSucc]
      exact le_trans (ih (Nat.lt_trans hmLt (Nat.lt_succ_self n))) (hpCast ▸ hStep p hjm)
  exact hAux k.1 hjk k.2

private lemma trace_lb_mono {T : Type*} [Fintype T] [DecidableEq T]
    {params : TsaParams} {Step : Finpartition (Finset.univ : Finset T) → TsaState → TsaState → Prop}
    {n : ℕ} {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState}
    (h0 : states 0 = initTsaState params)
    (hSteps : ∀ k : Fin n, tsaLoopCond params (states k.castSucc) ∧
      Step (parts k) (states k.castSucc) (states k.succ))
    (hIter : ∀ P s s', Step P s s' → s'.iter = s.iter + 1)
    (hLbLe : ∀ P s s', Step P s s' → s.iter ≠ 0 → s.lb ≤ s'.lb)
    {j k : Fin (n + 1)} (hj : 1 ≤ j.1) (hjk : j ≤ k) :
    (states j).lb ≤ (states k).lb := by
  refine fin_mono_of_step (f := fun i ↦ (states i).lb) hjk fun p hjm ↦ ?_
  refine hLbLe _ _ _ (hSteps p).2 ?_
  rw [trace_iter h0 hSteps hIter p.castSucc]
  exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hjm)

private lemma trace_ub_antitone {T : Type*} [Fintype T] [DecidableEq T]
    {params : TsaParams} {Step : Finpartition (Finset.univ : Finset T) → TsaState → TsaState → Prop}
    {n : ℕ} {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState}
    (h0 : states 0 = initTsaState params)
    (hSteps : ∀ k : Fin n, tsaLoopCond params (states k.castSucc) ∧
      Step (parts k) (states k.castSucc) (states k.succ))
    (hIter : ∀ P s s', Step P s s' → s'.iter = s.iter + 1)
    (hUbLe : ∀ P s s', Step P s s' → s.iter ≠ 0 → s'.ub ≤ s.ub)
    {j k : Fin (n + 1)} (hj : 1 ≤ j.1) (hjk : j ≤ k) :
    (states k).ub ≤ (states j).ub := by
  have hNeg := fin_mono_of_step (f := fun i ↦ -(states i).ub) hjk fun p hjm ↦ by
    refine neg_le_neg (hUbLe _ _ _ (hSteps p).2 ?_)
    rw [trace_iter h0 hSteps hIter p.castSucc]
    exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hjm)
  exact neg_le_neg_iff.mp hNeg

private lemma trace_relGap_antitone {T : Type*} [Fintype T] [DecidableEq T]
    {params : TsaParams} {Step : Finpartition (Finset.univ : Finset T) → TsaState → TsaState → Prop}
    {n : ℕ} {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState}
    (h0 : states 0 = initTsaState params)
    (hSteps : ∀ k : Fin n, tsaLoopCond params (states k.castSucc) ∧
      Step (parts k) (states k.castSucc) (states k.succ))
    (hIter : ∀ P s s', Step P s s' → s'.iter = s.iter + 1)
    (hLbLe : ∀ P s s', Step P s s' → s.iter ≠ 0 → s.lb ≤ s'.lb)
    (hUbLe : ∀ P s s', Step P s s' → s.iter ≠ 0 → s'.ub ≤ s.ub)
    {j k : Fin (n + 1)} (hj : 1 ≤ j.1) (hjk : j ≤ k)
    (hjLb : 0 ≤ (states j).lb) (hkUb : 0 < (states k).ub) :
    tsaRelGap (states k).ub (states k).lb ≤ tsaRelGap (states j).ub (states j).lb := by
  have hLbMono : (states j).lb ≤ (states k).lb :=
    trace_lb_mono h0 hSteps hIter hLbLe hj hjk
  have hUbAnti : (states k).ub ≤ (states j).ub :=
    trace_ub_antitone h0 hSteps hIter hUbLe hj hjk
  let inc : Bool → ℝ := fun b ↦ if b then (states k).ub else (states j).ub
  let lb : Bool → ℝ := fun b ↦ if b then (states k).lb else (states j).lb
  have hIncAnti : Antitone inc := by
    intro a b hab
    cases a <;> cases b <;>
      first | exact le_rfl | exact hUbAnti | exact absurd hab (by decide)
  have hLbMon : Monotone lb := by
    intro a b hab
    cases a <;> cases b <;>
      first | exact le_rfl | exact hLbMono | exact absurd hab (by decide)
  have hIncPos : ∀ b : Bool, 0 < inc b := fun b ↦ by cases b <;> simp [inc] <;> linarith
  have hLbNonneg : ∀ b : Bool, 0 ≤ lb b := fun b ↦ by cases b <;> simp [lb] <;> linarith
  have hAnti := Optimization.antitone_relativeOptimalityGap_of_antitone_monotone
    hIncAnti hLbMon hIncPos hLbNonneg (by decide : false ≤ true)
  simpa [tsaRelGap_def, inc, lb] using hAnti

private lemma trace_clusters_mono {T : Type*} [Fintype T] [DecidableEq T]
    {params : TsaParams} {Step : Finpartition (Finset.univ : Finset T) → TsaState → TsaState → Prop}
    {v : ℝ} {n : ℕ} {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState}
    (h0 : states 0 = initTsaState params)
    (hSteps : ∀ k : Fin n, tsaLoopCond params (states k.castSucc) ∧
      Step (parts k) (states k.castSucc) (states k.succ))
    (hIter : ∀ P s s', Step P s s' → s'.iter = s.iter + 1)
    (hClust : ∀ P s s', Step P s s' →
      s'.clusters = clusterCountUpdate s.clusters params.alpha (tsaRelGap s'.ub s'.lb))
    (hBounds : ∀ P s s', Step P s s' → (s.iter = 0 ∨ (s.lb ≤ v ∧ v ≤ s.ub)) →
      s'.lb ≤ v ∧ v ≤ s'.ub)
    (hUbPos : ∀ i : Fin n, 0 < (states i.succ).ub)
    {j k : Fin (n + 1)} (hjk : j ≤ k) :
    (states j).clusters ≤ (states k).clusters := by
  refine fin_mono_of_step (f := fun i ↦ (states i).clusters) hjk fun p _ ↦ ?_
  have hB : (states p.succ).lb ≤ v ∧ v ≤ (states p.succ).ub :=
    trace_bounds h0 hSteps hIter hBounds (k := p.succ) (by simp)
  have hGapNonneg : 0 ≤ tsaRelGap (states p.succ).ub (states p.succ).lb :=
    tsaRelGap_nonneg (hUbPos p) (le_trans hB.1 hB.2)
  rw [hClust _ _ _ (hSteps p).2]
  exact clusters_le_clusterCountUpdate _ _ hGapNonneg

private lemma trace_terminal_cases {T : Type*} [Fintype T] [DecidableEq T]
    {params : TsaParams} {Step : Finpartition (Finset.univ : Finset T) → TsaState → TsaState → Prop}
    {n : ℕ} {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState}
    (h0 : states 0 = initTsaState params)
    (hSteps : ∀ k : Fin n, tsaLoopCond params (states k.castSucc) ∧
      Step (parts k) (states k.castSucc) (states k.succ))
    (hIter : ∀ P s s', Step P s s' → s'.iter = s.iter + 1)
    (hGap : ∀ P s s', Step P s s' → s'.gap = (tsaRelGap s'.ub s'.lb : WithTop ℝ))
    (hTerm : ¬ tsaLoopCond params (states (Fin.last n))) :
    tsaRelGap (states (Fin.last n)).ub (states (Fin.last n)).lb ≤ params.epsThr ∨
      n = params.maxIter + 1 := by
  have hnPos : 0 < n := trace_terminal_pos h0 hTerm
  have hnLe : n ≤ params.maxIter + 1 := trace_length_le h0 hSteps hIter
  have hIterLast : (states (Fin.last n)).iter = n := trace_iter h0 hSteps hIter (Fin.last n)
  have hGapLast :
      (states (Fin.last n)).gap =
        (tsaRelGap (states (Fin.last n)).ub (states (Fin.last n)).lb : WithTop ℝ) :=
    trace_gap_eq hSteps hGap (Nat.ne_of_gt hnPos)
  rw [tsaLoopCond_iff, hIterLast, hGapLast] at hTerm
  push Not at hTerm
  by_cases hn : n ≤ params.maxIter
  · left
    by_contra hGt
    exact absurd (hTerm (WithTop.coe_lt_coe.mpr (not_le.mp hGt))) (not_lt.mpr hn)
  · exact Or.inr (by omega)

private lemma exists_terminal_trace {T : Type*} [Fintype T] [DecidableEq T]
    (params : TsaParams)
    (Step : Finpartition (Finset.univ : Finset T) → TsaState → TsaState → Prop)
    (pickPart : ℕ → TsaState → Finpartition (Finset.univ : Finset T))
    (hIter : ∀ P s s', Step P s s' → s'.iter = s.iter + 1)
    (hTotal : ∀ P s, ∃ s', Step P s s') :
    ∃ (n : ℕ) (parts : Fin n → Finpartition (Finset.univ : Finset T))
      (states : Fin (n + 1) → TsaState),
      0 < n ∧ n ≤ params.maxIter + 1 ∧
      states 0 = initTsaState params ∧
      (∀ k : Fin n, tsaLoopCond params (states k.castSucc) ∧
        Step (parts k) (states k.castSucc) (states k.succ)) ∧
      ¬ tsaLoopCond params (states (Fin.last n)) := by
  classical
  let nextState (i : ℕ) (s : TsaState) : TsaState :=
    Classical.choose (hTotal (pickPart i s) s)
  have hNext : ∀ i s, Step (pickPart i s) s (nextState i s) :=
    fun i s ↦ Classical.choose_spec (hTotal (pickPart i s) s)
  let seq : ℕ → TsaState := Nat.rec (initTsaState params) (fun i s ↦ nextState i s)
  have hSeqIter : ∀ i : ℕ, (seq i).iter = i := by
    intro i
    induction i with
    | zero => exact initTsaState_iter params
    | succ i ih => exact (hIter _ _ _ (hNext i (seq i))).trans (congrArg (· + 1) ih)
  have hM : ¬ tsaLoopCond params (seq (params.maxIter + 1)) := by
    have hLastIter := hSeqIter (params.maxIter + 1)
    rw [tsaLoopCond_iff, hLastIter]
    omega
  have hEx : ∃ m : ℕ, ¬ tsaLoopCond params (seq m) := ⟨params.maxIter + 1, hM⟩
  let n : ℕ := Nat.find hEx
  have hnLe : n ≤ params.maxIter + 1 := Nat.find_le hM
  have hnStop : ¬ tsaLoopCond params (seq n) := Nat.find_spec hEx
  have hnLoop : ∀ i : ℕ, i < n → tsaLoopCond params (seq i) :=
    fun i hi ↦ not_not.mp (Nat.find_min hEx hi)
  have hnPos : 0 < n := by
    by_contra hZero
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hZero
    simp only [n, hn0, seq] at hnStop
    exact hnStop (tsaLoopCond_init params)
  let parts : Fin n → Finpartition (Finset.univ : Finset T) := fun k ↦ pickPart k.1 (seq k.1)
  let states : Fin (n + 1) → TsaState := fun k ↦ seq k.1
  refine ⟨n, parts, states, hnPos, hnLe, rfl, fun k ↦ ⟨hnLoop k.1 k.2, hNext k.1 (seq k.1)⟩, ?_⟩
  simpa [states] using hnStop

end GenericTraceHelpers

/-! ### 4. Multi-iteration guarantees for `IsTsaRun` -/

section TsaRunTheorems

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]

/-- Along any `IsTsaRun`, state `k` has iteration counter `(states k).iter = k.1`. -/
theorem tsaRun_iter {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states) (k : Fin (n + 1)) :
    (states k).iter = k.1 := by
  obtain ⟨h0, hSteps⟩ := isTsaRun_iff.mp hRun
  exact trace_iter h0 hSteps (fun _ _ _ ↦ tsaStep_iter) k

/-- Every `IsTsaRun` has length `n ≤ params.maxIter + 1`. -/
theorem tsaRun_length_le {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states) :
    n ≤ params.maxIter + 1 := by
  obtain ⟨h0, hSteps⟩ := isTsaRun_iff.mp hRun
  exact trace_length_le h0 hSteps (fun _ _ _ ↦ tsaStep_iter)

/-- Any terminal `IsTsaRun` executes at least one iteration (`0 < n`). -/
theorem tsaRun_terminal_pos {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states)
    (hTerm : ¬ tsaLoopCond params (states (Fin.last n))) :
    0 < n :=
  trace_terminal_pos (isTsaRun_iff.mp hRun).1 hTerm

/-- For every positive step `k.1 ≠ 0` of an `IsTsaRun`, `(states k).gap` equals the evaluated
relative optimality gap `(tsaRelGap (states k).ub (states k).lb : WithTop ℝ)`. -/
theorem tsaRun_gap_eq {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states) {k : Fin (n + 1)} (hk : k.1 ≠ 0) :
    (states k).gap = (tsaRelGap (states k).ub (states k).lb : WithTop ℝ) :=
  trace_gap_eq (isTsaRun_iff.mp hRun).2 (fun _ _ _ ↦ tsaStep_gap) hk

/-- Clustering-independent bound validity: after every iteration `k.1 ≠ 0` of `IsTsaRun`, the
running bounds bracket the full-scale optimal objective value:
`(states k).lb ≤ fullScaleOptVal inst ≤ (states k).ub`. -/
theorem tsaRun_bounds {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states) {k : Fin (n + 1)} (hk : k.1 ≠ 0) :
    (states k).lb ≤ fullScaleOptVal inst ∧ fullScaleOptVal inst ≤ (states k).ub := by
  obtain ⟨h0, hSteps⟩ := isTsaRun_iff.mp hRun
  exact trace_bounds h0 hSteps (fun _ _ _ ↦ tsaStep_iter) (fun _ _ _ ↦ tsaStep_bounds) hk

/-- At termination of any `IsTsaRun`, the output bounds bracket `fullScaleOptVal inst`. -/
theorem tsaRun_terminal_bounds {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states)
    (hTerm : ¬ tsaLoopCond params (states (Fin.last n))) :
    (states (Fin.last n)).lb ≤ fullScaleOptVal inst ∧
      fullScaleOptVal inst ≤ (states (Fin.last n)).ub :=
  tsaRun_bounds hRun (Nat.ne_of_gt (tsaRun_terminal_pos hRun hTerm))

/-- Guaranteed full-scale feasibility at every iteration `k : Fin n` of `IsTsaRun`: regardless of
the clustering partitions `parts`, solving the operational problem yields a schedule in
`fullScaleFeasibleSet inst` whose objective lies between `fullScaleOptVal inst` and
`(states k.succ).ub`. -/
theorem tsaRun_feasible_schedules {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states) (k : Fin n) :
    ∃ (inv : FirstStageInv G) (disp : T → PeriodDispatch G),
      IsInvFeasible inst inv ∧ IsOpFeasible inst inv disp ∧
      VppSchedule.ofStages inv disp ∈ fullScaleFeasibleSet inst ∧
      (states k.succ).lb ≤ fullScaleOptVal inst ∧
      fullScaleOptVal inst ≤ opObj inst inv disp ∧
      (states k.succ).ub ≤ opObj inst inv disp := by
  obtain ⟨h0, hSteps⟩ := isTsaRun_iff.mp hRun
  obtain ⟨zHat, disp, hzFeas, hOpFeas, hFullMem, _, _, _, hLeUb, hZero, hPos⟩ :=
    tsaStep_subproblem_bounds (hSteps k).2
  let inv := FirstStageInv.ofSchedule zHat
  have hInv : IsInvFeasible inst inv := isInvFeasible_ofSchedule_of_isAggFeasible inst _ hzFeas
  have hBounds := tsaRun_bounds hRun (k := k.succ) (by simp)
  have hUbLeCand : (states k.succ).ub ≤ opObj inst inv disp := by
    by_cases h0Iter : (states k.castSucc).iter = 0
    · rw [(hZero h0Iter).2]
    · rw [(hPos h0Iter).2]
      exact min_le_right _ _
  exact ⟨inv, disp, hInv, hOpFeas, hFullMem, hBounds.1, hLeUb, hUbLeCand⟩

/-- Along any `IsTsaRun`, the lower bound sequence `lb` is monotonically nondecreasing from
iteration `1` onward. -/
theorem tsaRun_lb_mono {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states) {j k : Fin (n + 1)} (hj : 1 ≤ j.1) (hjk : j ≤ k) :
    (states j).lb ≤ (states k).lb := by
  obtain ⟨h0, hSteps⟩ := isTsaRun_iff.mp hRun
  exact trace_lb_mono h0 hSteps (fun _ _ _ ↦ tsaStep_iter) (fun _ _ _ ↦ tsaStep_lb_le) hj hjk

/-- Along any `IsTsaRun`, the upper bound sequence `ub` is monotonically nonincreasing from
iteration `1` onward. -/
theorem tsaRun_ub_antitone {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states) {j k : Fin (n + 1)} (hj : 1 ≤ j.1) (hjk : j ≤ k) :
    (states k).ub ≤ (states j).ub := by
  obtain ⟨h0, hSteps⟩ := isTsaRun_iff.mp hRun
  exact trace_ub_antitone h0 hSteps (fun _ _ _ ↦ tsaStep_iter) (fun _ _ _ ↦ tsaStep_ub_le) hj hjk

/-- Along any `IsTsaRun`, when `0 ≤ (states j).lb` and `0 < (states k).ub` for `1 ≤ j.1` and
`j ≤ k`, the relative optimality gap `tsaRelGap` is antitone. -/
theorem tsaRun_relGap_antitone {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states) {j k : Fin (n + 1)} (hj : 1 ≤ j.1) (hjk : j ≤ k)
    (hjLb : 0 ≤ (states j).lb) (hkUb : 0 < (states k).ub) :
    tsaRelGap (states k).ub (states k).lb ≤ tsaRelGap (states j).ub (states j).lb := by
  obtain ⟨h0, hSteps⟩ := isTsaRun_iff.mp hRun
  exact trace_relGap_antitone h0 hSteps (fun _ _ _ ↦ tsaStep_iter)
    (fun _ _ _ ↦ tsaStep_lb_le) (fun _ _ _ ↦ tsaStep_ub_le) hj hjk hjLb hkUb

/-- Along any `IsTsaRun` with strictly positive updated upper bounds `0 < (states i.succ).ub`, the
cluster budget `clusters` is monotonically nondecreasing. -/
theorem tsaRun_clusters_mono {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states) (hUbPos : ∀ i : Fin n, 0 < (states i.succ).ub)
    {j k : Fin (n + 1)} (hjk : j ≤ k) :
    (states j).clusters ≤ (states k).clusters := by
  obtain ⟨h0, hSteps⟩ := isTsaRun_iff.mp hRun
  exact trace_clusters_mono h0 hSteps (fun _ _ _ ↦ tsaStep_iter)
    (fun _ _ _ ↦ tsaStep_clusters) (fun _ _ _ ↦ tsaStep_bounds) hUbPos hjk

/-- Upon termination of any `IsTsaRun`, either the relative optimality gap meets the tolerance
`tsaRelGap ub lb ≤ params.epsThr` or the iteration limit is exhausted (`n = params.maxIter + 1`). -/
theorem tsaRun_terminal_cases {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states)
    (hTerm : ¬ tsaLoopCond params (states (Fin.last n))) :
    tsaRelGap (states (Fin.last n)).ub (states (Fin.last n)).lb ≤ params.epsThr ∨
      n = params.maxIter + 1 := by
  obtain ⟨h0, hSteps⟩ := isTsaRun_iff.mp hRun
  exact trace_terminal_cases h0 hSteps (fun _ _ _ ↦ tsaStep_iter) (fun _ _ _ ↦ tsaStep_gap) hTerm

/-- Relative `ε`-optimality certificate for `IsTsaRun`: whenever `0 < (states k).ub` and
`tsaRelGap (states k).ub (states k).lb ≤ ε` at step `k.1 ≠ 0`, `fullScaleOptVal inst` is
bracketed within `ε * (states k).ub` of `(states k).ub`. -/
theorem tsaRun_eps_optimal {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states) {k : Fin (n + 1)} (hk : k.1 ≠ 0) {ε : ℝ}
    (hUbPos : 0 < (states k).ub) (hGap : tsaRelGap (states k).ub (states k).lb ≤ ε) :
    (1 - ε) * (states k).ub ≤ fullScaleOptVal inst ∧
      (states k).ub - fullScaleOptVal inst ≤ ε * (states k).ub ∧
      0 ≤ (states k).ub - fullScaleOptVal inst ∧
      (states k).ub - (states k).lb ≤ ε * (states k).ub := by
  obtain ⟨hLb, hUb⟩ := tsaRun_bounds hRun hk
  have hDiff : (1 - ε) * (states k).ub ≤ (states k).lb := (tsaRelGap_le_iff hUbPos).mp hGap
  rw [tsaRelGap_def] at hGap
  have hCert := Optimization.eps_optimal_of_relativeOptimalityGap_le hUbPos hLb hUb hGap
  exact ⟨hCert.1, hCert.2.1, hCert.2.2, by linarith⟩

/-- Terminal `ε`-optimality certificate when `IsTsaRun` terminates prior to exhausting `maxIter`
(`n ≤ params.maxIter`) with strictly positive terminal upper bound
`0 < (states (Fin.last n)).ub`. -/
theorem tsaRun_eps_optimal_of_early_stop {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaRun inst params parts states)
    (hTerm : ¬ tsaLoopCond params (states (Fin.last n))) (hn : n ≤ params.maxIter)
    (hUbPos : 0 < (states (Fin.last n)).ub) :
    (1 - params.epsThr) * (states (Fin.last n)).ub ≤ fullScaleOptVal inst ∧
      (states (Fin.last n)).ub - fullScaleOptVal inst ≤
        params.epsThr * (states (Fin.last n)).ub ∧
      0 ≤ (states (Fin.last n)).ub - fullScaleOptVal inst ∧
      (states (Fin.last n)).ub - (states (Fin.last n)).lb ≤
        params.epsThr * (states (Fin.last n)).ub := by
  have hGap : tsaRelGap (states (Fin.last n)).ub (states (Fin.last n)).lb ≤ params.epsThr := by
    rcases tsaRun_terminal_cases hRun hTerm with hLe | hMax
    · exact hLe
    · exact absurd hMax (by omega)
  exact tsaRun_eps_optimal hRun (Nat.ne_of_gt (tsaRun_terminal_pos hRun hTerm)) hUbPos hGap

/-- Finite termination for any clustering schedule `pickPart`: under `0 ≤ F_{g,t}` and
`0 ≤ \underline{X}_g`, there exists a finite terminal `IsTsaRun` of length `0 < n ≤ maxIter + 1`. -/
theorem exists_terminal_tsaRun (inst : VppInstance G T) (params : TsaParams)
    (pickPart : ℕ → TsaState → Finpartition (Finset.univ : Finset T))
    (hFac : ∀ g : G, ∀ t : T, 0 ≤ inst.capFactor g t) (hCapMin : ∀ g : G, 0 ≤ inst.capMin g) :
    ∃ (n : ℕ) (parts : Fin n → Finpartition (Finset.univ : Finset T))
      (states : Fin (n + 1) → TsaState),
      0 < n ∧ n ≤ params.maxIter + 1 ∧
      IsTsaRun inst params parts states ∧
      ¬ tsaLoopCond params (states (Fin.last n)) := by
  obtain ⟨n, parts, states, hnPos, hnLe, h0, hSteps, hTerm⟩ :=
    exists_terminal_trace params (IsTsaStep inst params) pickPart
      (fun _ _ _ ↦ tsaStep_iter) (fun P s ↦ exists_tsaStep inst params P s hFac hCapMin)
  exact ⟨n, parts, states, hnPos, hnLe, isTsaRun_iff.mpr ⟨h0, hSteps⟩, hTerm⟩

end TsaRunTheorems

/-! ### 5. Multi-iteration guarantees for `IsTsaNonnegNsRun` (`0 ≤ d^{ns}`) -/

section TsaNonnegNsRunTheorems

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]

/-- Along any `IsTsaNonnegNsRun`, state `k` has iteration counter `(states k).iter = k.1`. -/
theorem tsaNonnegNsRun_iter {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states) (k : Fin (n + 1)) :
    (states k).iter = k.1 := by
  obtain ⟨h0, hSteps⟩ := isTsaNonnegNsRun_iff.mp hRun
  exact trace_iter h0 hSteps (fun _ _ _ ↦ tsaNonnegNsStep_iter) k

/-- Every `IsTsaNonnegNsRun` has length `n ≤ params.maxIter + 1`. -/
theorem tsaNonnegNsRun_length_le {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states) :
    n ≤ params.maxIter + 1 := by
  obtain ⟨h0, hSteps⟩ := isTsaNonnegNsRun_iff.mp hRun
  exact trace_length_le h0 hSteps (fun _ _ _ ↦ tsaNonnegNsStep_iter)

/-- Any terminal `IsTsaNonnegNsRun` executes at least one iteration (`0 < n`). -/
theorem tsaNonnegNsRun_terminal_pos {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states)
    (hTerm : ¬ tsaLoopCond params (states (Fin.last n))) :
    0 < n :=
  trace_terminal_pos (isTsaNonnegNsRun_iff.mp hRun).1 hTerm

/-- For every positive step `k.1 ≠ 0` of an `IsTsaNonnegNsRun`, `(states k).gap` equals the
evaluated relative optimality gap `(tsaRelGap (states k).ub (states k).lb : WithTop ℝ)`. -/
theorem tsaNonnegNsRun_gap_eq {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states) {k : Fin (n + 1)} (hk : k.1 ≠ 0) :
    (states k).gap = (tsaRelGap (states k).ub (states k).lb : WithTop ℝ) :=
  trace_gap_eq (isTsaNonnegNsRun_iff.mp hRun).2 (fun _ _ _ ↦ tsaNonnegNsStep_gap) hk

/-- Clustering-independent bound validity for `0 ≤ d^{ns}`: after every iteration `k.1 ≠ 0`,
`(states k).lb ≤ fullScaleNonnegNsOptVal inst ≤ (states k).ub`. -/
theorem tsaNonnegNsRun_bounds {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states) {k : Fin (n + 1)} (hk : k.1 ≠ 0) :
    (states k).lb ≤ fullScaleNonnegNsOptVal inst ∧
      fullScaleNonnegNsOptVal inst ≤ (states k).ub := by
  obtain ⟨h0, hSteps⟩ := isTsaNonnegNsRun_iff.mp hRun
  exact trace_bounds h0 hSteps (fun _ _ _ ↦ tsaNonnegNsStep_iter)
    (fun _ _ _ ↦ tsaNonnegNsStep_bounds) hk

/-- At termination of any `IsTsaNonnegNsRun`, the output bounds bracket
`fullScaleNonnegNsOptVal inst`. -/
theorem tsaNonnegNsRun_terminal_bounds {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states)
    (hTerm : ¬ tsaLoopCond params (states (Fin.last n))) :
    (states (Fin.last n)).lb ≤ fullScaleNonnegNsOptVal inst ∧
      fullScaleNonnegNsOptVal inst ≤ (states (Fin.last n)).ub :=
  tsaNonnegNsRun_bounds hRun (Nat.ne_of_gt (tsaNonnegNsRun_terminal_pos hRun hTerm))

/-- Guaranteed `0 ≤ d^{ns}` full-scale feasibility at every iteration `k : Fin n` of
`IsTsaNonnegNsRun` regardless of clustering. -/
theorem tsaNonnegNsRun_feasible_schedules {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states) (k : Fin n) :
    ∃ (inv : FirstStageInv G) (disp : T → PeriodDispatch G),
      IsInvFeasible inst inv ∧ IsOpNonnegNsFeasible inst inv disp ∧
      VppSchedule.ofStages inv disp ∈ fullScaleNonnegNsFeasibleSet inst ∧
      (states k.succ).lb ≤ fullScaleNonnegNsOptVal inst ∧
      fullScaleNonnegNsOptVal inst ≤ opObj inst inv disp ∧
      (states k.succ).ub ≤ opObj inst inv disp := by
  obtain ⟨_, hSteps⟩ := isTsaNonnegNsRun_iff.mp hRun
  obtain ⟨zHat, disp, hzFeas, hOpFeas, hFullMem, _, _, _, hLeUb, hZero, hPos⟩ :=
    tsaNonnegNsStep_subproblem_bounds (hSteps k).2
  let inv := FirstStageInv.ofSchedule zHat
  have hInv : IsInvFeasible inst inv :=
    isInvFeasible_ofSchedule_of_isAggNonnegNsFeasible inst _ hzFeas
  have hBounds := tsaNonnegNsRun_bounds hRun (k := k.succ) (by simp)
  have hUbLeCand : (states k.succ).ub ≤ opObj inst inv disp := by
    by_cases h0Iter : (states k.castSucc).iter = 0
    · rw [(hZero h0Iter).2]
    · rw [(hPos h0Iter).2]
      exact min_le_right _ _
  exact ⟨inv, disp, hInv, hOpFeas, hFullMem, hBounds.1, hLeUb, hUbLeCand⟩

/-- Along any `IsTsaNonnegNsRun`, the lower bound sequence `lb` is monotonically nondecreasing from
iteration `1` onward. -/
theorem tsaNonnegNsRun_lb_mono {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states) {j k : Fin (n + 1)}
    (hj : 1 ≤ j.1) (hjk : j ≤ k) :
    (states j).lb ≤ (states k).lb := by
  obtain ⟨h0, hSteps⟩ := isTsaNonnegNsRun_iff.mp hRun
  exact trace_lb_mono h0 hSteps (fun _ _ _ ↦ tsaNonnegNsStep_iter)
    (fun _ _ _ ↦ tsaNonnegNsStep_lb_le) hj hjk

/-- Along any `IsTsaNonnegNsRun`, the upper bound sequence `ub` is monotonically nonincreasing from
iteration `1` onward. -/
theorem tsaNonnegNsRun_ub_antitone {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states) {j k : Fin (n + 1)}
    (hj : 1 ≤ j.1) (hjk : j ≤ k) :
    (states k).ub ≤ (states j).ub := by
  obtain ⟨h0, hSteps⟩ := isTsaNonnegNsRun_iff.mp hRun
  exact trace_ub_antitone h0 hSteps (fun _ _ _ ↦ tsaNonnegNsStep_iter)
    (fun _ _ _ ↦ tsaNonnegNsStep_ub_le) hj hjk

/-- Along any `IsTsaNonnegNsRun`, when `0 ≤ (states j).lb` and `0 < (states k).ub` for `1 ≤ j.1`
and `j ≤ k`, the relative optimality gap `tsaRelGap` is antitone. -/
theorem tsaNonnegNsRun_relGap_antitone {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states) {j k : Fin (n + 1)}
    (hj : 1 ≤ j.1) (hjk : j ≤ k) (hjLb : 0 ≤ (states j).lb) (hkUb : 0 < (states k).ub) :
    tsaRelGap (states k).ub (states k).lb ≤ tsaRelGap (states j).ub (states j).lb := by
  obtain ⟨h0, hSteps⟩ := isTsaNonnegNsRun_iff.mp hRun
  exact trace_relGap_antitone h0 hSteps (fun _ _ _ ↦ tsaNonnegNsStep_iter)
    (fun _ _ _ ↦ tsaNonnegNsStep_lb_le) (fun _ _ _ ↦ tsaNonnegNsStep_ub_le) hj hjk hjLb hkUb

/-- Along any `IsTsaNonnegNsRun` with strictly positive updated upper bounds, the cluster budget
`clusters` is monotonically nondecreasing. -/
theorem tsaNonnegNsRun_clusters_mono {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states)
    (hUbPos : ∀ i : Fin n, 0 < (states i.succ).ub) {j k : Fin (n + 1)} (hjk : j ≤ k) :
    (states j).clusters ≤ (states k).clusters := by
  obtain ⟨h0, hSteps⟩ := isTsaNonnegNsRun_iff.mp hRun
  exact trace_clusters_mono h0 hSteps (fun _ _ _ ↦ tsaNonnegNsStep_iter)
    (fun _ _ _ ↦ tsaNonnegNsStep_clusters) (fun _ _ _ ↦ tsaNonnegNsStep_bounds) hUbPos hjk

/-- Upon termination of any `IsTsaNonnegNsRun`, either `tsaRelGap ub lb ≤ params.epsThr` or
`n = params.maxIter + 1`. -/
theorem tsaNonnegNsRun_terminal_cases {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states)
    (hTerm : ¬ tsaLoopCond params (states (Fin.last n))) :
    tsaRelGap (states (Fin.last n)).ub (states (Fin.last n)).lb ≤ params.epsThr ∨
      n = params.maxIter + 1 := by
  obtain ⟨h0, hSteps⟩ := isTsaNonnegNsRun_iff.mp hRun
  exact trace_terminal_cases h0 hSteps (fun _ _ _ ↦ tsaNonnegNsStep_iter)
    (fun _ _ _ ↦ tsaNonnegNsStep_gap) hTerm

/-- Relative `ε`-optimality certificate for `IsTsaNonnegNsRun`. -/
theorem tsaNonnegNsRun_eps_optimal {inst : VppInstance G T} {params : TsaParams} {n : ℕ}
    {parts : Fin n → Finpartition (Finset.univ : Finset T)} {states : Fin (n + 1) → TsaState}
    (hRun : IsTsaNonnegNsRun inst params parts states) {k : Fin (n + 1)} (hk : k.1 ≠ 0) {ε : ℝ}
    (hUbPos : 0 < (states k).ub) (hGap : tsaRelGap (states k).ub (states k).lb ≤ ε) :
    (1 - ε) * (states k).ub ≤ fullScaleNonnegNsOptVal inst ∧
      (states k).ub - fullScaleNonnegNsOptVal inst ≤ ε * (states k).ub ∧
      0 ≤ (states k).ub - fullScaleNonnegNsOptVal inst ∧
      (states k).ub - (states k).lb ≤ ε * (states k).ub := by
  obtain ⟨hLb, hUb⟩ := tsaNonnegNsRun_bounds hRun hk
  have hDiff : (1 - ε) * (states k).ub ≤ (states k).lb := (tsaRelGap_le_iff hUbPos).mp hGap
  rw [tsaRelGap_def] at hGap
  have hCert := Optimization.eps_optimal_of_relativeOptimalityGap_le hUbPos hLb hUb hGap
  exact ⟨hCert.1, hCert.2.1, hCert.2.2, by linarith⟩

/-- Terminal `ε`-optimality certificate when `IsTsaNonnegNsRun` terminates prior to exhausting
`maxIter` (`n ≤ params.maxIter`) with strictly positive terminal upper bound. -/
theorem tsaNonnegNsRun_eps_optimal_of_early_stop {inst : VppInstance G T} {params : TsaParams}
    {n : ℕ} {parts : Fin n → Finpartition (Finset.univ : Finset T)}
    {states : Fin (n + 1) → TsaState} (hRun : IsTsaNonnegNsRun inst params parts states)
    (hTerm : ¬ tsaLoopCond params (states (Fin.last n))) (hn : n ≤ params.maxIter)
    (hUbPos : 0 < (states (Fin.last n)).ub) :
    (1 - params.epsThr) * (states (Fin.last n)).ub ≤ fullScaleNonnegNsOptVal inst ∧
      (states (Fin.last n)).ub - fullScaleNonnegNsOptVal inst ≤
        params.epsThr * (states (Fin.last n)).ub ∧
      0 ≤ (states (Fin.last n)).ub - fullScaleNonnegNsOptVal inst ∧
      (states (Fin.last n)).ub - (states (Fin.last n)).lb ≤
        params.epsThr * (states (Fin.last n)).ub := by
  have hGap : tsaRelGap (states (Fin.last n)).ub (states (Fin.last n)).lb ≤ params.epsThr := by
    rcases tsaNonnegNsRun_terminal_cases hRun hTerm with hLe | hMax
    · exact hLe
    · exact absurd hMax (by omega)
  exact tsaNonnegNsRun_eps_optimal hRun (Nat.ne_of_gt (tsaNonnegNsRun_terminal_pos hRun hTerm))
    hUbPos hGap

/-- Finite termination for `0 ≤ d^{ns}` under `0 ≤ F_{g,t}`, `0 ≤ \underline{X}_g`, and
`0 ≤ D_t`. -/
theorem exists_terminal_tsaNonnegNsRun (inst : VppInstance G T) (params : TsaParams)
    (pickPart : ℕ → TsaState → Finpartition (Finset.univ : Finset T))
    (hFac : ∀ g : G, ∀ t : T, 0 ≤ inst.capFactor g t) (hCapMin : ∀ g : G, 0 ≤ inst.capMin g)
    (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    ∃ (n : ℕ) (parts : Fin n → Finpartition (Finset.univ : Finset T))
      (states : Fin (n + 1) → TsaState),
      0 < n ∧ n ≤ params.maxIter + 1 ∧
      IsTsaNonnegNsRun inst params parts states ∧
      ¬ tsaLoopCond params (states (Fin.last n)) := by
  obtain ⟨n, parts, states, hnPos, hnLe, h0, hSteps, hTerm⟩ :=
    exists_terminal_trace params (IsTsaNonnegNsStep inst params) pickPart
      (fun _ _ _ ↦ tsaNonnegNsStep_iter)
      (fun P s ↦ exists_tsaNonnegNsStep inst params P s hFac hCapMin hDem)
  exact ⟨n, parts, states, hnPos, hnLe, isTsaNonnegNsRun_iff.mpr ⟨h0, hSteps⟩, hTerm⟩

end TsaNonnegNsRunTheorems

end VppPlanning
