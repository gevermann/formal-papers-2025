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
public import Papers.arxiv_2504_19699.OperationalOptimization

import Papers.arxiv_2504_19699.FullScale
import Papers.arxiv_2504_19699.AggregationBounds
import Papers.arxiv_2504_19699.Algorithm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete VPP Benchmarks, Multi-Step Algorithm Runs, and Sharpness Witnesses

Instantiates the VPP MILP models, aggregation bounds, operational subproblems, and Algorithm 1
convergence guarantees on concrete two-generator, two-period instances calibrated to the cost and
capacity parameters of Section 3:

1. **Case A (`caseAInst`, exact 1-step convergence)**: Section-3 cost and capacity regime where
   thermal/renewable mix `(1, 1)` attains `fullScaleOptVal = fullScaleNonnegNsOptVal = 81054`
   and Algorithm 1 converges in 1 step at `P = ⊤` with zero gap (`0 ≤ 0.01`).
2. **Case B (`caseBInst`, strict separation & 2-step convergence)**: Same Section-3 generator
   parameters with reduced demand `8` MWh and renewable availability `3/5` at `t = 1`, witnessing:
   - unconstrained `d^{ns} < 0` artifact: `fullScaleOptVal caseBInst = -28952`,
   - strict `0 ≤ d^{ns}` hierarchy: `aggNonnegNsOptVal ⊤ = 30048 < fullScaleNonnegNsOptVal =
     32800 < opNonnegNsOptVal (inv(zHat*)) = 40042`,
   - a complete 2-step terminal `IsTsaNonnegNsRun` with `parts = ![⊤, ⊥]` exhibiting strict bound
     tightening (`30048 < 32800` and `40042 > 32800`) and gap reduction (`4997 / 20021 → 0`).
3. **Sharpness witnesses**: non-surjectivity of Proposition 1 (`caseBAggSchedule` has no
   `0 ≤ d^{ns}` full-scale preimage and its constant disaggregation fails `(2b)`), and failure of
   `zeroPeriodDispatch` feasibility when `F_{g,t} < 0` and `x_g > 0`.

## Main declarations

- **Case A (`81054`, 1-step run)**: `caseAInst`, `caseAInst_physical_params`, `caseASchedule`,
  `caseASchedule_isFullScaleNonnegNsFeasible`, `fullScaleObj_caseASchedule`,
  `caseAInst_aggTop_ge`, `caseAInst_optVals`, `caseParams`, `caseATerminalRun`,
  `caseATerminalNonnegNsRun`.
- **Case B (`-28952 < 30048 < 32800 < 40042`, 2-step run)**: `caseBInst`,
  `caseBInst_physical_params`, `caseBAggSchedule`, `caseBAggSchedule_isAggNonnegNsFeasible`,
  `aggObj_caseBAggSchedule`, `caseBInst_aggTop_nonnegNs_ge`, `aggNonnegNsOptVal_caseBInst_top`,
  `caseBOpDispatch₀`, `caseBOpDispatch₀_isPeriodOpNonnegNs_min`, `opObj_caseBOpDispatch₀`,
  `opNonnegNsOptVal_caseBInst_inv₀`, `caseBFullSchedule`,
  `caseBFullSchedule_isFullScaleNonnegNsFeasible`, `fullScaleObj_caseBFullSchedule`,
  `caseBInst_fullScaleNonnegNs_ge`, `fullScaleNonnegNsOptVal_caseBInst`,
  `caseBNegNsSchedule`, `caseBNegNsSchedule_isFullScaleFeasible`, `fullScaleObj_caseBNegNsSchedule`,
  `caseBInst_aggTop_unconstrained_ge`, `caseBInst_unconstrained_optVals`,
  `caseBInst_optVal_strict_chain`, `caseBStates`, `caseB_twoStep_tsaNonnegNsRun`.
- **Sharpness witnesses**: `caseBConstantDisagg`,
  `caseBConstantDisagg_not_fullScaleNonnegNsFeasible`, `exists_aggNonnegNsFeasible_not_preimage`,
  `negCapFactorInst`, `negCapFactorInst_zeroPeriodDispatch_infeasible`.

## Source correspondence

- Section 3, Section 2.3,
  and Section 2.4, verifying non-vacuity of all model,
  partition-bound, operational, and Algorithm 1 hypotheses on genuine VPP instances.

## Formalization Notes

None.
-/

@[expose] public section

namespace VppPlanning

/-! ### 1. Helpers for `⊤ : Finpartition (Finset.univ : Finset (Fin 2))` and `Fin 2` -/

section TopPartitionHelpers

private lemma topPart_val_eq
    {k : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts} :
    k.1 = Finset.univ :=
  Finset.mem_singleton.mp (Finpartition.parts_top_subset _ k.2)

private lemma univ_mem_top_parts :
    (Finset.univ : Finset (Fin 2)) ∈ (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts := by
  obtain ⟨p, hp, _⟩ :=
    (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).exists_mem (Finset.mem_univ 0)
  rwa [Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hp)] at hp

private def topUnivPart : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts :=
  ⟨Finset.univ, univ_mem_top_parts⟩

private lemma topPart_eq_topUnivPart
    (k : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts) :
    k = topUnivPart :=
  Subtype.ext topPart_val_eq

private lemma sum_top_parts {M : Type*} [AddCommMonoid M]
    (f : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts → M) :
    (∑ k : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts, f k) = f topUnivPart := by
  refine Fintype.sum_eq_single topUnivPart fun k hk ↦ ?_
  exact absurd (topPart_eq_topUnivPart k) hk

private lemma isBinaryVec_pair {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    Optimization.IsBinaryVec ![a, b] := by
  rw [Optimization.isBinaryVec_iff]
  intro g
  fin_cases g <;> simpa [Optimization.isBinary_iff]

end TopPartitionHelpers

/-! ### 2. Case A: Section-3-calibrated VPP instance and 1-step exact run -/

section CaseABenchmark

/-- Two-generator (thermal + renewable), two-period VPP instance calibrated to the cost and
capacity parameters of Section 3 (`C^{inv} = (40000, 30000)`, `C^{op} = (50, 3)`, `C^{ns} = 5000`,
`\underline{X} = 0.1`, `\overline{X} = 1`, `Δ = 10`, `D = (20, 20)`). -/
noncomputable def caseAInst : VppInstance (Fin 2) (Fin 2) where
  invCost := ![40000, 30000]
  opCost := ![50, 3]
  nsCost := 5000
  capFactor := ![![1, 1], ![1, 4 / 5]]
  demand := ![20, 20]
  capMin := ![1 / 10, 1 / 10]
  capMax := ![1, 1]
  delta := 10

/-- `caseAInst` satisfies all standard Section-3 physical parameter bounds (`0 ≤ F_{g,t} ≤ 1`,
`0 ≤ \underline{X}_g ≤ \overline{X}_g`, `0 ≤ D_t`, `0 < Δ`, and nonnegative costs). -/
theorem caseAInst_physical_params :
    (∀ g t, 0 ≤ caseAInst.capFactor g t ∧ caseAInst.capFactor g t ≤ 1) ∧
    (∀ g, 0 ≤ caseAInst.capMin g ∧ caseAInst.capMin g ≤ caseAInst.capMax g) ∧
    (∀ t, 0 ≤ caseAInst.demand t) ∧
    0 < caseAInst.delta ∧
    (∀ g, 0 ≤ caseAInst.invCost g) ∧
    (∀ g, 0 ≤ caseAInst.opCost g) ∧
    0 ≤ caseAInst.nsCost := by
  refine ⟨fun g t ↦ ?_, fun g ↦ ?_, fun t ↦ ?_, ?_, fun g ↦ ?_, fun g ↦ ?_, ?_⟩
  · fin_cases g <;> fin_cases t <;> norm_num [caseAInst]
  · fin_cases g <;> norm_num [caseAInst]
  · fin_cases t <;> norm_num [caseAInst]
  · norm_num [caseAInst]
  · fin_cases g <;> norm_num [caseAInst]
  · fin_cases g <;> norm_num [caseAInst]
  · norm_num [caseAInst]

/-- Optimal full-scale schedule for `caseAInst` building both generators at maximum capacity `1` MW
and supplying all available energy before shedding `2` MWh in period `1`. -/
noncomputable def caseASchedule : VppSchedule (Fin 2) (Fin 2) where
  cap := ![1, 1]
  built := ![1, 1]
  power := ![![1, 1], ![1, 4 / 5]]
  unserved := ![0, 2]

/-- `caseASchedule` is both full-scale feasible and `0 ≤ d^{ns}` full-scale feasible for
`caseAInst`. -/
theorem caseASchedule_isFullScaleNonnegNsFeasible :
    IsFullScaleNonnegNsFeasible caseAInst caseASchedule := by
  rw [isFullScaleNonnegNsFeasible_iff, isFullScaleFeasible_iff]
  refine ⟨⟨fun t ↦ ?_, fun g t ↦ ?_, ?_⟩, fun t ↦ ?_⟩
  · fin_cases t <;> norm_num [Fin.sum_univ_two, caseASchedule, caseAInst]
  · fin_cases g <;> fin_cases t <;> norm_num [caseASchedule, caseAInst]
  · rw [isInvFeasible_iff]
    refine ⟨isBinaryVec_pair (Or.inr rfl) (Or.inr rfl), fun g ↦ ?_⟩
    fin_cases g <;> norm_num [caseASchedule, caseAInst]
  · fin_cases t <;> norm_num [caseASchedule]

/-- The objective value of `caseASchedule` on `caseAInst` equals `81054`. -/
theorem fullScaleObj_caseASchedule : fullScaleObj caseAInst caseASchedule = 81054 := by
  rw [fullScaleObj_apply, invCostTerm_apply]
  norm_num [Fin.sum_univ_two, caseAInst, caseASchedule]

/-- Every `⊤`-aggregated feasible schedule for `caseAInst` has objective at least `81054`. -/
theorem caseAInst_aggTop_ge {zHat : VppSchedule (Fin 2)
    (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts}
    (hz : zHat ∈ aggFeasibleSet caseAInst ⊤) :
    81054 ≤ aggObj caseAInst ⊤ zHat := by
  rw [mem_aggFeasibleSet_iff, isAggFeasible_iff, isInvFeasible_iff] at hz
  obtain ⟨hBal, hPow, hBin, hCap⟩ := hz
  have hBalT := hBal topUnivPart
  have hPow0 := hPow 0 topUnivPart
  have hPow1 := hPow 1 topUnivPart
  have hCap0 := hCap 0
  have hCap1 := hCap 1
  have hb0 : zHat.built 0 ≤ 1 := ((Optimization.isBinaryVec_iff.mp hBin) 0).mem_Icc.2
  have hb1 : zHat.built 1 ≤ 1 := ((Optimization.isBinaryVec_iff.mp hBin) 1).mem_Icc.2
  norm_num [aggDemand_apply, aggCapFactor_apply, topUnivPart, Finset.card_univ,
    Fintype.card_fin, Fin.sum_univ_two, caseAInst, FirstStageInv.ofSchedule_cap,
    FirstStageInv.ofSchedule_built] at hBalT hPow0 hPow1 hCap0 hCap1
  rw [aggObj_apply, invCostTerm_apply, sum_top_parts]
  norm_num [topUnivPart, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, caseAInst]
  linarith

/-- All optimal objective values of `caseAInst` (full-scale and aggregated, with and without
`0 ≤ d^{ns}`, across every temporal partition `P`) collapse to `81054`. -/
theorem caseAInst_optVals :
    fullScaleOptVal caseAInst = 81054 ∧
    fullScaleNonnegNsOptVal caseAInst = 81054 ∧
    (∀ P : Finpartition (Finset.univ : Finset (Fin 2)), aggOptVal caseAInst P = 81054) ∧
    (∀ P : Finpartition (Finset.univ : Finset (Fin 2)),
      aggNonnegNsOptVal caseAInst P = 81054) := by
  have hDem : ∀ t : Fin 2, 0 ≤ caseAInst.demand t := caseAInst_physical_params.2.2.1
  have hTop : 81054 ≤ aggOptVal caseAInst ⊤ :=
    le_aggOptVal caseAInst ⊤ fun _ hz ↦ caseAInst_aggTop_ge hz
  have hFullUb : fullScaleOptVal caseAInst ≤ 81054 := by
    rw [← fullScaleObj_caseASchedule]
    exact fullScaleOptVal_le caseAInst caseASchedule_isFullScaleNonnegNsFeasible.1
  have hFullNnUb : fullScaleNonnegNsOptVal caseAInst ≤ 81054 := by
    rw [← fullScaleObj_caseASchedule]
    exact fullScaleNonnegNsOptVal_le caseAInst hDem caseASchedule_isFullScaleNonnegNsFeasible
  have hFullEq : fullScaleOptVal caseAInst = 81054 :=
    le_antisymm hFullUb (le_trans hTop (aggOptVal_le_fullScaleOptVal caseAInst ⊤))
  have hFullNnEq : fullScaleNonnegNsOptVal caseAInst = 81054 :=
    le_antisymm hFullNnUb
      (hFullEq ▸ fullScaleOptVal_le_fullScaleNonnegNsOptVal caseAInst hDem)
  refine ⟨hFullEq, hFullNnEq, fun P ↦ ?_, fun P ↦ ?_⟩
  · exact le_antisymm
      (hFullEq ▸ aggOptVal_le_fullScaleOptVal caseAInst P)
      (le_trans hTop (aggOptVal_top_le caseAInst P))
  · exact le_antisymm
      (hFullNnEq ▸ aggNonnegNsOptVal_le_fullScaleNonnegNsOptVal caseAInst P hDem)
      (le_trans (le_trans hTop (aggOptVal_top_le caseAInst P))
        (aggOptVal_le_aggNonnegNsOptVal caseAInst P hDem))

/-- Algorithm 1 parameters calibrated to Section 3 (`α = 100`, `ε^{thr} = 0.01`, starting from
`K^0 = 1` cluster with `maxIter = 10`). -/
noncomputable def caseParams : TsaParams where
  initClusters := 1
  alpha := 100
  epsThr := 1 / 100
  maxIter := 10

private lemma caseA_step0_shared :
    let zHat := aggregateSchedule (P := (⊤ : Finpartition (Finset.univ : Finset (Fin 2))))
      caseASchedule
    let disp := caseASchedule.periodDispatch
    let inv := FirstStageInv.ofSchedule zHat
    IsFullScaleNonnegNsFeasible caseAInst caseASchedule ∧
    aggObj caseAInst ⊤ zHat = 81054 ∧
    opObj caseAInst inv disp = 81054 ∧
    (∀ t : Fin 2, ∀ d : PeriodDispatch (Fin 2), d ∈ periodOpFeasibleSet caseAInst inv t →
      periodOpObj caseAInst (disp t) ≤ periodOpObj caseAInst d) := by
  have hFs := caseASchedule_isFullScaleNonnegNsFeasible
  have hAggEq : aggObj caseAInst ⊤ (aggregateSchedule (P := ⊤) caseASchedule) = 81054 :=
    (aggObj_aggregateSchedule caseAInst ⊤ caseASchedule).trans fullScaleObj_caseASchedule
  have hOpEq : opObj caseAInst (FirstStageInv.ofSchedule (aggregateSchedule (P := ⊤) caseASchedule))
      caseASchedule.periodDispatch = 81054 := by
    have hInvEq : FirstStageInv.ofSchedule (aggregateSchedule (P := ⊤) caseASchedule) =
        FirstStageInv.ofSchedule caseASchedule := by
      ext g <;> simp
    rw [hInvEq, ← fullScaleObj_eq_opObj]
    exact fullScaleObj_caseASchedule
  refine ⟨hFs, hAggEq, hOpEq, fun t d hd ↦ ?_⟩
  rw [mem_periodOpFeasibleSet_iff, isPeriodOpFeasible_iff] at hd
  obtain ⟨hBal, hPow⟩ := hd
  have hp0 := hPow 0
  have hp1 := hPow 1
  fin_cases t <;>
  · norm_num [FirstStageInv.ofSchedule_cap, aggregateSchedule_cap, caseASchedule, caseAInst,
      Fin.sum_univ_two] at hp0 hp1 hBal
    rw [periodOpObj_apply, periodOpObj_apply]
    norm_num [VppSchedule.periodDispatch_power, VppSchedule.periodDispatch_unserved,
      Fin.sum_univ_two, caseAInst, caseASchedule]
    linarith

private lemma caseA_state1_eq (tildeLB tildeUB : ℝ)
    (hLb : tildeLB = 81054) (hUb : tildeUB = 81054) :
    (⟨1, 1, 81054, 81054, ((0 : ℝ) : WithTop ℝ)⟩ : TsaState) =
      let lb' := if (initTsaState caseParams).iter = 0 then tildeLB
        else max (initTsaState caseParams).lb tildeLB
      let ub' := if (initTsaState caseParams).iter = 0 then tildeUB
        else min (initTsaState caseParams).ub tildeUB
      let eps' := tsaRelGap ub' lb'
      ⟨(initTsaState caseParams).iter + 1,
        clusterCountUpdate (initTsaState caseParams).clusters caseParams.alpha eps',
        lb', ub', (eps' : WithTop ℝ)⟩ := by
  dsimp only
  have hIter0 : (initTsaState caseParams).iter = 0 := initTsaState_iter caseParams
  have hClust0 : (initTsaState caseParams).clusters = 1 := rfl
  have hC : clusterCountUpdate 1 caseParams.alpha 0 = 1 := by
    simp [clusterCountUpdate_apply, caseParams]
  rw [hIter0, hClust0, hLb, hUb]
  simp only [↓reduceIte, tsaRelGap_self, hC]

/-- One-step terminal `IsTsaRun` on `caseAInst` with `P = ⊤`, achieving exact `81054` bounds and
zero relative optimality gap in iteration `1`. -/
theorem caseATerminalRun :
    let states : Fin 2 → TsaState :=
      ![initTsaState caseParams, ⟨1, 1, 81054, 81054, ((0 : ℝ) : WithTop ℝ)⟩]
    IsTsaRun caseAInst caseParams ![⊤] states ∧
      ¬ tsaLoopCond caseParams (states (Fin.last 1)) := by
  intro states
  obtain ⟨hFs, hAggEq, hOpEq, hMinPer⟩ := caseA_step0_shared
  let zHat := aggregateSchedule (P := (⊤ : Finpartition (Finset.univ : Finset (Fin 2))))
    caseASchedule
  let disp := caseASchedule.periodDispatch
  have hInvEq : FirstStageInv.ofSchedule zHat = FirstStageInv.ofSchedule caseASchedule := by
    ext g <;> simp [zHat]
  have hStep : IsTsaStep caseAInst caseParams ⊤ (states 0) (states 1) := by
    rw [isTsaStep_iff]
    refine ⟨zHat, disp, proposition_one_feasible caseAInst ⊤ hFs.1, ?_, fun t ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [isMinOn_iff]
      intro z' hz'
      rw [hAggEq]
      exact caseAInst_aggTop_ge hz'
    · rw [mem_periodOpFeasibleSet_iff, hInvEq]
      exact ((isFullScaleFeasible_iff_inv_and_op caseAInst caseASchedule).mp hFs.1).2 t
    · rw [isMinOn_iff]
      intro d hd
      exact hMinPer t d hd
    · exact caseA_state1_eq (aggObj caseAInst ⊤ zHat)
        (opObj caseAInst (FirstStageInv.ofSchedule zHat) disp) hAggEq hOpEq
  refine ⟨isTsaRun_iff.mpr ⟨rfl, fun k ↦ ?_⟩, ?_⟩
  · fin_cases k
    exact ⟨tsaLoopCond_init caseParams, hStep⟩
  · rw [tsaLoopCond_iff]
    norm_num [Fin.last, states, caseParams]

/-- One-step terminal `IsTsaNonnegNsRun` on `caseAInst` with `P = ⊤`, achieving exact `81054`
bounds and zero gap in iteration `1`. -/
theorem caseATerminalNonnegNsRun :
    let states : Fin 2 → TsaState :=
      ![initTsaState caseParams, ⟨1, 1, 81054, 81054, ((0 : ℝ) : WithTop ℝ)⟩]
    IsTsaNonnegNsRun caseAInst caseParams ![⊤] states ∧
      ¬ tsaLoopCond caseParams (states (Fin.last 1)) := by
  intro states
  obtain ⟨hFs, hAggEq, hOpEq, hMinPer⟩ := caseA_step0_shared
  let zHat := aggregateSchedule (P := (⊤ : Finpartition (Finset.univ : Finset (Fin 2))))
    caseASchedule
  let disp := caseASchedule.periodDispatch
  have hInvEq : FirstStageInv.ofSchedule zHat = FirstStageInv.ofSchedule caseASchedule := by
    ext g <;> simp [zHat]
  have hStep : IsTsaNonnegNsStep caseAInst caseParams ⊤ (states 0) (states 1) := by
    rw [isTsaNonnegNsStep_iff]
    refine ⟨zHat, disp, proposition_one_nonnegNs_feasible caseAInst ⊤ hFs, ?_,
      fun t ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [isMinOn_iff]
      intro z' hz'
      rw [hAggEq]
      exact caseAInst_aggTop_ge hz'.1
    · rw [mem_periodOpNonnegNsFeasibleSet_iff, hInvEq]
      exact ((isFullScaleNonnegNsFeasible_iff_inv_and_op caseAInst caseASchedule).mp hFs).2 t
    · rw [isMinOn_iff]
      intro d hd
      exact hMinPer t d hd.1
    · exact caseA_state1_eq (aggObj caseAInst ⊤ zHat)
        (opObj caseAInst (FirstStageInv.ofSchedule zHat) disp) hAggEq hOpEq
  refine ⟨isTsaNonnegNsRun_iff.mpr ⟨rfl, fun k ↦ ?_⟩, ?_⟩
  · fin_cases k
    exact ⟨tsaLoopCond_init caseParams, hStep⟩
  · rw [tsaLoopCond_iff]
    norm_num [Fin.last, states, caseParams]

end CaseABenchmark

/-! ### 3. Case B: Strict bound separation, `0 ≤ d^{ns}` contrast, and 2-step TSA run -/

section CaseBBenchmark

/-- Two-generator, two-period VPP instance using Section-3 generator costs/bounds with
demand `D = (8, 8)` and renewable capacity factors `(1, 3/5)`, exhibiting strict bound separation
and contrasting the unconstrained vs. `0 ≤ d^{ns}` models. -/
noncomputable def caseBInst : VppInstance (Fin 2) (Fin 2) where
  invCost := ![40000, 30000]
  opCost := ![50, 3]
  nsCost := 5000
  capFactor := ![![1, 1], ![1, 3 / 5]]
  demand := ![8, 8]
  capMin := ![1 / 10, 1 / 10]
  capMax := ![1, 1]
  delta := 10

/-- `caseBInst` satisfies all standard Section-3 physical parameter bounds. -/
theorem caseBInst_physical_params :
    (∀ g t, 0 ≤ caseBInst.capFactor g t ∧ caseBInst.capFactor g t ≤ 1) ∧
    (∀ g, 0 ≤ caseBInst.capMin g ∧ caseBInst.capMin g ≤ caseBInst.capMax g) ∧
    (∀ t, 0 ≤ caseBInst.demand t) ∧
    0 < caseBInst.delta ∧
    (∀ g, 0 ≤ caseBInst.invCost g) ∧
    (∀ g, 0 ≤ caseBInst.opCost g) ∧
    0 ≤ caseBInst.nsCost := by
  refine ⟨fun g t ↦ ?_, fun g ↦ ?_, fun t ↦ ?_, ?_, fun g ↦ ?_, fun g ↦ ?_, ?_⟩
  · fin_cases g <;> fin_cases t <;> norm_num [caseBInst]
  · fin_cases g <;> norm_num [caseBInst]
  · fin_cases t <;> norm_num [caseBInst]
  · norm_num [caseBInst]
  · fin_cases g <;> norm_num [caseBInst]
  · fin_cases g <;> norm_num [caseBInst]
  · norm_num [caseBInst]

/-- Optimal `⊤`-aggregated schedule for `caseBInst` under `0 ≤ d^{ns}`, building only the
renewable generator (`b = (0, 1)`, `x = (0, 1)`) at average output `4/5` MW. -/
noncomputable def caseBAggSchedule :
    VppSchedule (Fin 2) (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts where
  cap := ![0, 1]
  built := ![0, 1]
  power g _ := ![0, 4 / 5] g
  unserved _ := 0

/-- `caseBAggSchedule` is `0 ≤ d^{ns}`-feasible in the `⊤`-aggregated model of `caseBInst`. -/
theorem caseBAggSchedule_isAggNonnegNsFeasible :
    IsAggNonnegNsFeasible caseBInst ⊤ caseBAggSchedule := by
  rw [isAggNonnegNsFeasible_iff, isAggFeasible_iff]
  refine ⟨⟨fun k ↦ ?_, fun g k ↦ ?_, ?_⟩, fun k ↦ ?_⟩
  · rw [topPart_val_eq]
    norm_num [aggDemand_apply, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two,
      caseBAggSchedule, caseBInst]
  · rw [topPart_val_eq]
    fin_cases g <;> norm_num [aggCapFactor_apply, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_two, caseBAggSchedule, caseBInst]
  · rw [isInvFeasible_iff]
    refine ⟨isBinaryVec_pair (Or.inl rfl) (Or.inr rfl), fun g ↦ ?_⟩
    fin_cases g <;> norm_num [caseBAggSchedule, caseBInst]
  · norm_num [caseBAggSchedule]

/-- The aggregated objective of `caseBAggSchedule` on `caseBInst` equals `30048`. -/
theorem aggObj_caseBAggSchedule : aggObj caseBInst ⊤ caseBAggSchedule = 30048 := by
  rw [aggObj_apply, invCostTerm_apply, sum_top_parts]
  norm_num [topUnivPart, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two,
    caseBAggSchedule, caseBInst]

/-- Every `0 ≤ d^{ns}`-feasible `⊤`-aggregated schedule for `caseBInst` has objective at least
`30048`. -/
theorem caseBInst_aggTop_nonnegNs_ge
    {zHat : VppSchedule (Fin 2) (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts}
    (hz : zHat ∈ aggNonnegNsFeasibleSet caseBInst ⊤) :
    30048 ≤ aggObj caseBInst ⊤ zHat := by
  rw [mem_aggNonnegNsFeasibleSet_iff, isAggNonnegNsFeasible_iff, isAggFeasible_iff,
    isInvFeasible_iff] at hz
  obtain ⟨⟨hBal, hPow, _, hCap⟩, hNs⟩ := hz
  have hBalT := hBal topUnivPart
  have hPow0 := hPow 0 topUnivPart
  have hPow1 := hPow 1 topUnivPart
  have hNsT := hNs topUnivPart
  norm_num [aggDemand_apply, aggCapFactor_apply, topUnivPart, Finset.card_univ,
    Fintype.card_fin, Fin.sum_univ_two, caseBInst, FirstStageInv.ofSchedule_cap]
    at hBalT hPow0 hPow1 hNsT
  rw [aggObj_apply, invCostTerm_apply, sum_top_parts]
  norm_num [topUnivPart, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, caseBInst]
  linarith

/-- The `0 ≤ d^{ns}` `⊤`-aggregated optimal value of `caseBInst` equals `30048`. -/
theorem aggNonnegNsOptVal_caseBInst_top : aggNonnegNsOptVal caseBInst ⊤ = 30048 := by
  have hMin : IsMinOn (aggObj caseBInst ⊤) (aggNonnegNsFeasibleSet caseBInst ⊤)
      caseBAggSchedule :=
    isMinOn_iff.mpr fun _ hz ↦ aggObj_caseBAggSchedule ▸ caseBInst_aggTop_nonnegNs_ge hz
  rw [aggNonnegNsOptVal_apply,
    Optimization.sInf_eq_value_of_isMinOn hMin caseBAggSchedule_isAggNonnegNsFeasible]
  exact aggObj_caseBAggSchedule

/-- Optimal `0 ≤ d^{ns}` operational dispatch for the first-stage investments
`x = (0, 1)` extracted from `caseBAggSchedule`. -/
noncomputable def caseBOpDispatch₀ : Fin 2 → PeriodDispatch (Fin 2) :=
  ![⟨![0, 4 / 5], 0⟩, ⟨![0, 3 / 5], 2⟩]

/-- For fixed investment `inv = FirstStageInv.ofSchedule caseBAggSchedule`, `caseBOpDispatch₀ t`
is `0 ≤ d^{ns}` operationally feasible and minimizes `periodOpObj caseBInst` at every period
`t ∈ Fin 2`. -/
theorem caseBOpDispatch₀_isPeriodOpNonnegNs_min (t : Fin 2) :
    caseBOpDispatch₀ t ∈
      periodOpNonnegNsFeasibleSet caseBInst (FirstStageInv.ofSchedule caseBAggSchedule) t ∧
    IsMinOn (periodOpObj caseBInst)
      (periodOpNonnegNsFeasibleSet caseBInst (FirstStageInv.ofSchedule caseBAggSchedule) t)
      (caseBOpDispatch₀ t) := by
  refine ⟨?_, isMinOn_iff.mpr fun d hd ↦ ?_⟩
  · rw [mem_periodOpNonnegNsFeasibleSet_iff, isPeriodOpNonnegNsFeasible_iff,
      isPeriodOpFeasible_iff]
    fin_cases t <;>
    · refine ⟨⟨by norm_num [Fin.sum_univ_two, caseBOpDispatch₀, caseBInst], fun g ↦ ?_⟩,
        by norm_num [caseBOpDispatch₀]⟩
      fin_cases g <;> norm_num [caseBOpDispatch₀, caseBAggSchedule, caseBInst]
  · rw [mem_periodOpNonnegNsFeasibleSet_iff, isPeriodOpNonnegNsFeasible_iff,
      isPeriodOpFeasible_iff] at hd
    obtain ⟨⟨hBal, hPow⟩, hNs⟩ := hd
    have hp0 := hPow 0
    have hp1 := hPow 1
    fin_cases t <;>
    · norm_num [Fin.sum_univ_two, caseBInst, caseBAggSchedule, FirstStageInv.ofSchedule_cap]
        at hp0 hp1 hBal
      rw [periodOpObj_apply, periodOpObj_apply]
      norm_num [Fin.sum_univ_two, caseBOpDispatch₀, caseBInst]
      linarith

/-- Total cost `opObj` of `(FirstStageInv.ofSchedule caseBAggSchedule, caseBOpDispatch₀)` equals
`40042`. -/
theorem opObj_caseBOpDispatch₀ :
    opObj caseBInst (FirstStageInv.ofSchedule caseBAggSchedule) caseBOpDispatch₀ = 40042 := by
  rw [opObj_apply, invCostTerm_apply]
  norm_num [Fin.sum_univ_two, periodOpObj_apply, caseBOpDispatch₀, caseBAggSchedule, caseBInst]

/-- The `0 ≤ d^{ns}` operational optimal value for `FirstStageInv.ofSchedule caseBAggSchedule`
equals `40042`. -/
theorem opNonnegNsOptVal_caseBInst_inv₀ :
    opNonnegNsOptVal caseBInst (FirstStageInv.ofSchedule caseBAggSchedule) = 40042 := by
  let inv := FirstStageInv.ofSchedule caseBAggSchedule
  have hMem : caseBOpDispatch₀ ∈ opNonnegNsFeasibleSet caseBInst inv := by
    rw [opNonnegNsFeasibleSet_eq_pi]
    exact fun t _ ↦ (caseBOpDispatch₀_isPeriodOpNonnegNs_min t).1
  have hMin : IsMinOn (opObj caseBInst inv) (opNonnegNsFeasibleSet caseBInst inv)
      caseBOpDispatch₀ :=
    (isMinOn_opNonnegNs_iff_forall_isMinOn_periodOpNonnegNs caseBInst inv hMem).mpr
      fun t ↦ (caseBOpDispatch₀_isPeriodOpNonnegNs_min t).2
  exact ((isMinOn_opNonnegNs_iff_obj_eq_optVal caseBInst inv hMem).mp hMin).symm.trans
    opObj_caseBOpDispatch₀

/-- True global `0 ≤ d^{ns}` full-scale optimum for `caseBInst`, investing solely in thermal
capacity `x = (4/5, 0)` and dispatching `4/5` MW in both periods (`J* = 32800`). -/
noncomputable def caseBFullSchedule : VppSchedule (Fin 2) (Fin 2) where
  cap := ![4 / 5, 0]
  built := ![1, 0]
  power := ![![4 / 5, 4 / 5], ![0, 0]]
  unserved := ![0, 0]

/-- `caseBFullSchedule` is `0 ≤ d^{ns}` full-scale feasible for `caseBInst`. -/
theorem caseBFullSchedule_isFullScaleNonnegNsFeasible :
    IsFullScaleNonnegNsFeasible caseBInst caseBFullSchedule := by
  rw [isFullScaleNonnegNsFeasible_iff, isFullScaleFeasible_iff]
  refine ⟨⟨fun t ↦ ?_, fun g t ↦ ?_, ?_⟩, fun t ↦ ?_⟩
  · fin_cases t <;> norm_num [Fin.sum_univ_two, caseBFullSchedule, caseBInst]
  · fin_cases g <;> fin_cases t <;> norm_num [caseBFullSchedule, caseBInst]
  · rw [isInvFeasible_iff]
    refine ⟨isBinaryVec_pair (Or.inr rfl) (Or.inl rfl), fun g ↦ ?_⟩
    fin_cases g <;> norm_num [caseBFullSchedule, caseBInst]
  · fin_cases t <;> norm_num [caseBFullSchedule]

/-- The full-scale objective of `caseBFullSchedule` on `caseBInst` equals `32800`. -/
theorem fullScaleObj_caseBFullSchedule : fullScaleObj caseBInst caseBFullSchedule = 32800 := by
  rw [fullScaleObj_apply, invCostTerm_apply]
  norm_num [Fin.sum_univ_two, caseBFullSchedule, caseBInst]

/-- Every `0 ≤ d^{ns}` full-scale feasible schedule for `caseBInst` has objective at least
`32800` (proved via an explicit LP dual combination of period balances, generation bounds,
and `0 ≤ x_1`). -/
theorem caseBInst_fullScaleNonnegNs_ge {z : VppSchedule (Fin 2) (Fin 2)}
    (hz : z ∈ fullScaleNonnegNsFeasibleSet caseBInst) :
    32800 ≤ fullScaleObj caseBInst z := by
  rw [mem_fullScaleNonnegNsFeasibleSet_iff, isFullScaleNonnegNsFeasible_iff,
    isFullScaleFeasible_iff] at hz
  obtain ⟨⟨hBal, hPow, hInv⟩, hNs⟩ := hz
  have hCap1 : 0 ≤ z.cap 1 :=
    invFeasible_cap_nonneg caseBInst (fun g ↦ caseBInst_physical_params.2.1 g |>.1) hInv 1
  have hBal0 := hBal 0
  have hBal1 := hBal 1
  have hP01 := (hPow 0 1).2
  have hP10 := (hPow 1 0).2
  have hP11 := (hPow 1 1).2
  have hU0 := hNs 0
  have hU1 := hNs 1
  norm_num [Fin.sum_univ_two, caseBInst] at hBal0 hBal1 hP01 hP10 hP11
  rw [fullScaleObj_apply, invCostTerm_apply]
  norm_num [Fin.sum_univ_two, caseBInst]
  linarith

/-- The `0 ≤ d^{ns}` full-scale optimal objective value of `caseBInst` equals `32800`. -/
theorem fullScaleNonnegNsOptVal_caseBInst : fullScaleNonnegNsOptVal caseBInst = 32800 := by
  have hDem := caseBInst_physical_params.2.2.1
  refine le_antisymm ?_ ?_
  · rw [← fullScaleObj_caseBFullSchedule]
    exact fullScaleNonnegNsOptVal_le caseBInst hDem caseBFullSchedule_isFullScaleNonnegNsFeasible
  · rw [fullScaleNonnegNsOptVal_apply]
    refine le_csInf ((fullScaleNonnegNsFeasibleSet_nonempty caseBInst hDem).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact caseBInst_fullScaleNonnegNs_ge hz

/-- Full-scale schedule for `caseBInst` exploiting negative unserved demand `d^{ns} = (-12, -8)`
(phantom surplus sale at `5000` €/MWh), achieving unconstrained cost `-28952`. -/
noncomputable def caseBNegNsSchedule : VppSchedule (Fin 2) (Fin 2) where
  cap := ![1, 1]
  built := ![1, 1]
  power := ![![1, 1], ![1, 3 / 5]]
  unserved := ![-12, -8]

/-- `caseBNegNsSchedule` is feasible in the literal unconstrained-`d^{ns}` model `(2)` of
`caseBInst`. -/
theorem caseBNegNsSchedule_isFullScaleFeasible :
    IsFullScaleFeasible caseBInst caseBNegNsSchedule := by
  rw [isFullScaleFeasible_iff]
  refine ⟨fun t ↦ ?_, fun g t ↦ ?_, ?_⟩
  · fin_cases t <;> norm_num [Fin.sum_univ_two, caseBNegNsSchedule, caseBInst]
  · fin_cases g <;> fin_cases t <;> norm_num [caseBNegNsSchedule, caseBInst]
  · rw [isInvFeasible_iff]
    refine ⟨isBinaryVec_pair (Or.inr rfl) (Or.inr rfl), fun g ↦ ?_⟩
    fin_cases g <;> norm_num [caseBNegNsSchedule, caseBInst]

/-- The full-scale objective of `caseBNegNsSchedule` on `caseBInst` equals `-28952`. -/
theorem fullScaleObj_caseBNegNsSchedule :
    fullScaleObj caseBInst caseBNegNsSchedule = -28952 := by
  rw [fullScaleObj_apply, invCostTerm_apply]
  norm_num [Fin.sum_univ_two, caseBNegNsSchedule, caseBInst]

/-- Every unconstrained `⊤`-aggregated feasible schedule for `caseBInst` has objective at least
`-28952`. -/
theorem caseBInst_aggTop_unconstrained_ge
    {zHat : VppSchedule (Fin 2) (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts}
    (hz : zHat ∈ aggFeasibleSet caseBInst ⊤) :
    -28952 ≤ aggObj caseBInst ⊤ zHat := by
  rw [mem_aggFeasibleSet_iff, isAggFeasible_iff, isInvFeasible_iff] at hz
  obtain ⟨hBal, hPow, hBin, hCap⟩ := hz
  have hBalT := hBal topUnivPart
  have hPow0 := hPow 0 topUnivPart
  have hPow1 := hPow 1 topUnivPart
  have hCap0 := hCap 0
  have hCap1 := hCap 1
  have hb0 : zHat.built 0 ≤ 1 := ((Optimization.isBinaryVec_iff.mp hBin) 0).mem_Icc.2
  have hb1 : zHat.built 1 ≤ 1 := ((Optimization.isBinaryVec_iff.mp hBin) 1).mem_Icc.2
  norm_num [aggDemand_apply, aggCapFactor_apply, topUnivPart, Finset.card_univ,
    Fintype.card_fin, Fin.sum_univ_two, caseBInst, FirstStageInv.ofSchedule_cap,
    FirstStageInv.ofSchedule_built] at hBalT hPow0 hPow1 hCap0 hCap1
  rw [aggObj_apply, invCostTerm_apply, sum_top_parts]
  norm_num [topUnivPart, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, caseBInst]
  linarith

/-- In the unconstrained-`d^{ns}` model of `caseBInst`, both `fullScaleOptVal` and `aggOptVal P`
equal `-28952` for every partition `P`. -/
theorem caseBInst_unconstrained_optVals :
    fullScaleOptVal caseBInst = -28952 ∧
    ∀ P : Finpartition (Finset.univ : Finset (Fin 2)), aggOptVal caseBInst P = -28952 := by
  have hTop : -28952 ≤ aggOptVal caseBInst ⊤ :=
    le_aggOptVal caseBInst ⊤ fun _ hz ↦ caseBInst_aggTop_unconstrained_ge hz
  have hFullUb : fullScaleOptVal caseBInst ≤ -28952 := by
    rw [← fullScaleObj_caseBNegNsSchedule]
    exact fullScaleOptVal_le caseBInst caseBNegNsSchedule_isFullScaleFeasible
  have hFullEq : fullScaleOptVal caseBInst = -28952 :=
    le_antisymm hFullUb (le_trans hTop (aggOptVal_le_fullScaleOptVal caseBInst ⊤))
  refine ⟨hFullEq, fun P ↦ le_antisymm ?_ ?_⟩
  · rw [← hFullEq]
    exact aggOptVal_le_fullScaleOptVal caseBInst P
  · exact le_trans hTop (aggOptVal_top_le caseBInst P)

/-- Strict separation chain on `caseBInst`:
`fullScaleOptVal < aggNonnegNsOptVal ⊤ < fullScaleNonnegNsOptVal < opNonnegNsOptVal (inv₀)`
(`-28952 < 30048 < 32800 < 40042`). -/
theorem caseBInst_optVal_strict_chain :
    fullScaleOptVal caseBInst < aggNonnegNsOptVal caseBInst ⊤ ∧
    aggNonnegNsOptVal caseBInst ⊤ < fullScaleNonnegNsOptVal caseBInst ∧
    fullScaleNonnegNsOptVal caseBInst <
      opNonnegNsOptVal caseBInst (FirstStageInv.ofSchedule caseBAggSchedule) := by
  rw [caseBInst_unconstrained_optVals.1, aggNonnegNsOptVal_caseBInst_top,
    fullScaleNonnegNsOptVal_caseBInst, opNonnegNsOptVal_caseBInst_inv₀]
  norm_num

/-- Two-step Algorithm 1 state trace for `caseBInst` under `caseParams` with partition schedule
`![⊤, ⊥]`: step `1` yields `[30048, 40042]` (`gap = 9994 / 40042 > 0.01`), and step `2` tightens
to exact `[32800, 32800]` (`gap = 0 ≤ 0.01`). -/
noncomputable def caseBStates : Fin 3 → TsaState :=
  ![initTsaState caseParams,
    ⟨1, 1, 30048, 40042, (tsaRelGap 40042 30048 : WithTop ℝ)⟩,
    ⟨2, 1, 32800, 32800, ((0 : ℝ) : WithTop ℝ)⟩]

/-- Complete 2-step terminal `IsTsaNonnegNsRun` on `caseBInst` demonstrating loop continuation
after iteration `1`, strict improvement of both `lb` and `ub`, and exact termination at
iteration `2`. -/
theorem caseB_twoStep_tsaNonnegNsRun :
    IsTsaNonnegNsRun caseBInst caseParams ![⊤, ⊥] caseBStates ∧
    tsaLoopCond caseParams (caseBStates 1) ∧
    (caseBStates 1).lb < (caseBStates 2).lb ∧
    (caseBStates 2).ub < (caseBStates 1).ub ∧
    ¬ tsaLoopCond caseParams (caseBStates (Fin.last 2)) := by
  have hStep0 : IsTsaNonnegNsStep caseBInst caseParams ⊤ (caseBStates 0) (caseBStates 1) := by
    rw [isTsaNonnegNsStep_iff]
    refine ⟨caseBAggSchedule, caseBOpDispatch₀, caseBAggSchedule_isAggNonnegNsFeasible,
      isMinOn_iff.mpr fun _ hz ↦ aggObj_caseBAggSchedule ▸ caseBInst_aggTop_nonnegNs_ge hz,
      caseBOpDispatch₀_isPeriodOpNonnegNs_min, ?_⟩
    dsimp only
    have hIter0 : (caseBStates 0).iter = 0 := rfl
    have hClust0 : (caseBStates 0).clusters = 1 := rfl
    have hGapBounds : 0 ≤ tsaRelGap 40042 30048 ∧ tsaRelGap 40042 30048 < 1 := by
      rw [tsaRelGap_apply]
      constructor <;> norm_num
    have hClust : clusterCountUpdate 1 caseParams.alpha (tsaRelGap 40042 30048) = 1 :=
      clusterCountUpdate_eq_self_of_nonneg_lt_one _ _ hGapBounds.1 hGapBounds.2
    rw [hIter0, hClust0, aggObj_caseBAggSchedule, opObj_caseBOpDispatch₀]
    simp only [↓reduceIte, hClust]
    rfl
  have hStep1 : IsTsaNonnegNsStep caseBInst caseParams ⊥ (caseBStates 1) (caseBStates 2) := by
    let zHat₁ := aggregateSchedule (P := (⊥ : Finpartition (Finset.univ : Finset (Fin 2))))
      caseBFullSchedule
    let disp₁ := caseBFullSchedule.periodDispatch
    have hInvEq : FirstStageInv.ofSchedule zHat₁ = FirstStageInv.ofSchedule caseBFullSchedule := by
      ext g <;> simp [zHat₁]
    have hAgg₁ : aggObj caseBInst ⊥ zHat₁ = 32800 :=
      (aggObj_aggregateSchedule caseBInst ⊥ caseBFullSchedule).trans
        fullScaleObj_caseBFullSchedule
    have hOp₁ : opObj caseBInst (FirstStageInv.ofSchedule zHat₁) disp₁ = 32800 := by
      rw [hInvEq, ← fullScaleObj_eq_opObj]
      exact fullScaleObj_caseBFullSchedule
    rw [isTsaNonnegNsStep_iff]
    refine ⟨zHat₁, disp₁,
      proposition_one_nonnegNs_feasible caseBInst ⊥ caseBFullSchedule_isFullScaleNonnegNsFeasible,
      isMinOn_iff.mpr fun z' hz' ↦ ?_, fun t ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [hAgg₁, ← fullScaleNonnegNsOptVal_caseBInst,
        ← aggNonnegNsOptVal_bot_eq_fullScaleNonnegNsOptVal]
      exact aggNonnegNsOptVal_le caseBInst ⊥ caseBInst_physical_params.2.2.1 hz'
    · rw [mem_periodOpNonnegNsFeasibleSet_iff, hInvEq]
      exact ((isFullScaleNonnegNsFeasible_iff_inv_and_op caseBInst caseBFullSchedule).mp
        caseBFullSchedule_isFullScaleNonnegNsFeasible).2 t
    · rw [isMinOn_iff]
      intro d hd
      rw [mem_periodOpNonnegNsFeasibleSet_iff, isPeriodOpNonnegNsFeasible_iff,
        isPeriodOpFeasible_iff, hInvEq] at hd
      obtain ⟨⟨hBal, hPow⟩, hNs⟩ := hd
      have hp0 := hPow 0
      have hp1 := hPow 1
      fin_cases t <;>
      · norm_num [FirstStageInv.ofSchedule_cap, caseBFullSchedule, caseBInst, Fin.sum_univ_two]
          at hp0 hp1 hBal
        rw [periodOpObj_apply, periodOpObj_apply]
        norm_num [Fin.sum_univ_two, disp₁, caseBFullSchedule, caseBInst]
        linarith
    · dsimp only
      have hIter1 : (caseBStates 1).iter = 1 := rfl
      have hClust1 : (caseBStates 1).clusters = 1 := rfl
      have hLb1 : (caseBStates 1).lb = 30048 := rfl
      have hUb1 : (caseBStates 1).ub = 40042 := rfl
      have hLbMax : max (30048 : ℝ) 32800 = 32800 := by norm_num
      have hUbMin : min (40042 : ℝ) 32800 = 32800 := by norm_num
      have hClust : clusterCountUpdate 1 caseParams.alpha 0 = 1 := by
        simp [clusterCountUpdate_apply, caseParams]
      rw [hIter1, hClust1, hLb1, hUb1, hAgg₁, hOp₁]
      simp only [Nat.one_ne_zero, ↓reduceIte, hLbMax, hUbMin, tsaRelGap_self, hClust]
      rfl
  have hLoop1 : tsaLoopCond caseParams (caseBStates 1) := by
    rw [tsaLoopCond_iff]
    refine ⟨WithTop.coe_lt_coe.mpr ?_, ?_⟩
    · rw [tsaRelGap_apply]
      change caseParams.epsThr < (40042 - 30048) / 40042
      norm_num [caseParams]
    · simp only [caseBStates, Matrix.cons_val_one, caseParams]
      norm_num
  have hNoLoop2 : ¬ tsaLoopCond caseParams (caseBStates (Fin.last 2)) := by
    rw [tsaLoopCond_iff]
    norm_num [Fin.last, caseBStates, caseParams]
  refine ⟨isTsaNonnegNsRun_iff.mpr ⟨rfl, fun k ↦ ?_⟩, hLoop1, ?_, ?_, hNoLoop2⟩
  · fin_cases k
    · exact ⟨tsaLoopCond_init caseParams, hStep0⟩
    · exact ⟨hLoop1, hStep1⟩
  · change (30048 : ℝ) < 32800
    norm_num
  · change (32800 : ℝ) < 40042
    norm_num

end CaseBBenchmark

/-! ### 4. Negative and sharpness witnesses -/

section SharpnessWitnesses

/-- Constant-in-time disaggregation of `caseBAggSchedule` (holding `p_{1,t} = 4/5` across all
periods), illustrating how naively lifting an aggregated schedule violates `(2b)`. -/
noncomputable def caseBConstantDisagg : VppSchedule (Fin 2) (Fin 2) where
  cap := ![0, 1]
  built := ![0, 1]
  power g _ := ![0, 4 / 5] g
  unserved _ := 0

/-- `caseBConstantDisagg` fails full-scale feasibility `(2b)` at `g = 1, t = 1`
(`4/5 > 3/5 * 1`). -/
theorem caseBConstantDisagg_not_fullScaleNonnegNsFeasible :
    ¬ IsFullScaleNonnegNsFeasible caseBInst caseBConstantDisagg := by
  intro hFeas
  have hPow11 := ((isFullScaleFeasible_iff.mp hFeas.1).2.1 1 1).2
  norm_num [caseBConstantDisagg, caseBInst] at hPow11

/-- Failure of Proposition 1's converse under `0 ≤ d^{ns}`: `caseBAggSchedule` is
`0 ≤ \hat{d}^{ns}`-feasible in the aggregated model of `caseBInst`, yet admits no
`0 ≤ d^{ns}`-feasible full-scale schedule `z` satisfying `aggregateSchedule (P := ⊤) z = zHat`. -/
theorem exists_aggNonnegNsFeasible_not_preimage :
    ∃ (P : Finpartition (Finset.univ : Finset (Fin 2)))
      (zHat : VppSchedule (Fin 2) P.parts),
      IsAggNonnegNsFeasible caseBInst P zHat ∧
      ¬ ∃ z : VppSchedule (Fin 2) (Fin 2),
        IsFullScaleNonnegNsFeasible caseBInst z ∧ aggregateSchedule (P := P) z = zHat := by
  refine ⟨⊤, caseBAggSchedule, caseBAggSchedule_isAggNonnegNsFeasible, ?_⟩
  rintro ⟨z, hzFeas, hzEq⟩
  have hObj : fullScaleObj caseBInst z = 30048 := by
    rw [← aggObj_aggregateSchedule caseBInst ⊤ z, hzEq, aggObj_caseBAggSchedule]
  have hLe : 32800 ≤ fullScaleObj caseBInst z := caseBInst_fullScaleNonnegNs_ge hzFeas
  linarith

/-- One-generator, one-period instance with negative capacity factor `F_{0,0} = -1`, demonstrating
why `0 ≤ F_{g,t}` is sharp for `zeroPeriodDispatch_isPeriodOpFeasible_of_inv`. -/
noncomputable def negCapFactorInst : VppInstance (Fin 1) (Fin 1) where
  invCost := ![1]
  opCost := ![1]
  nsCost := 1
  capFactor _ _ := -1
  demand _ := 0
  capMin := ![1]
  capMax := ![1]
  delta := 1

/-- Under `F_{0,0} = -1` and investment-feasible `x_0 = 1`, `zeroPeriodDispatch` violates `0 ≤ F x`
and fails `IsPeriodOpFeasible`. -/
theorem negCapFactorInst_zeroPeriodDispatch_infeasible :
    let inv : FirstStageInv (Fin 1) := ⟨![1], ![1]⟩
    IsInvFeasible negCapFactorInst inv ∧
      ¬ IsPeriodOpFeasible negCapFactorInst inv 0 (zeroPeriodDispatch negCapFactorInst 0) := by
  intro inv
  refine ⟨?_, ?_⟩
  · rw [isInvFeasible_iff]
    refine ⟨?_, fun g ↦ ?_⟩
    · rw [Optimization.isBinaryVec_iff]
      intro g
      fin_cases g
      simp [inv]
    · fin_cases g
      norm_num [inv, negCapFactorInst]
  · intro hFeas
    have hPow := ((isPeriodOpFeasible_iff.mp hFeas).2 0).2
    norm_num [inv, negCapFactorInst, zeroPeriodDispatch_power] at hPow

end SharpnessWitnesses

end VppPlanning
