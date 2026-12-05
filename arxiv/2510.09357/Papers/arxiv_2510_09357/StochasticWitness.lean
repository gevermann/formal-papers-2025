module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Bettina Klinz, Sonja
   Wogrin, "What Are We Clustering For? Establishing Performance Guarantees for Time Series
   Aggregation in Generation Expansion Planning", arXiv:2510.09357,
   https://arxiv.org/abs/2510.09357v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2510_09357.InfiniteHorizon

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stochastic Infinite-Horizon GEP Witnesses and TSA-Loop SLLN Verification

Constructs explicit non-degenerate infinite-horizon stochastic Generation Expansion Planning (GEP)
instances on the infinite product probability space `stochGEPMeasure` (`Measure.infinitePi`) to
demonstrate joint satisfiability of the SLLN and TSA-loop infinite-horizon theorems under standard
Lean axioms:

1. **I.i.d. stochastic GEP instance**: `stochCoinMeasure`, `stochGEPMeasure`, `stochGEPProgram`,
   `stochGEPDecision`, `stochGEPZRef`, and `isFullFeasible_stochGEPDecision`, yielding concrete SLLN
   limits for both MILP (`tendsto_perPeriodMILPObj_stochGEP_ae`) and MIQP
   (`tendsto_perPeriodMIQPObj_stochGEP_ae`).
2. **Global-optimality & end-to-end TSA-loop witness**: `stochOptProgram`, `stochOptDecision`,
   `isFullFeasible_stochOptDecision`, `isMinOn_stochOptDecision`, and
   `long_term_operational_bounds_stochOpt_tsaRun_witness`, jointly discharging every hypothesis of
   `long_term_operational_bounds_milp_tsaRun`.

## Main declarations

- **Stochastic product space & SLLN limits**: `stochCoinMeasure`, `stochGEPMeasure`,
  `stochGEPProgram`, `stochGEPDispatchP`, `stochGEPDecision`, `stochGEPZRef`,
  `isFullFeasible_stochGEPDecision`, `tendsto_perPeriodMILPObj_stochGEP_ae`,
  `tendsto_perPeriodMIQPObj_stochGEP_ae`.
- **TSA-loop joint witness**: `stochOptProgram`, `stochOptDispatchP`, `stochOptDecision`,
  `isFullFeasible_stochOptDecision`, `isMinOn_stochOptDecision`,
  `long_term_operational_bounds_stochOpt_tsaRun_witness`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Section 2.7: `\label{prop:long_term_operational_bounds}`, and
`\label{MIQP_inf_bounds}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

open Filter MeasureTheory ProbabilityTheory
open scoped Topology MeasureTheory ProbabilityTheory ENNReal Function

section StochasticWitness

/-- Fair Bernoulli(1/2) probability measure on `Bool`. -/
noncomputable def stochCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance isProbabilityMeasure_stochCoinMeasure : IsProbabilityMeasure stochCoinMeasure := by
  rw [isProbabilityMeasure_iff]
  simp only [stochCoinMeasure, add_apply, smul_apply, Measure.dirac_apply, Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- Infinite i.i.d. product probability measure on `ℕ → Bool`. -/
noncomputable def stochGEPMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ stochCoinMeasure)

instance isProbabilityMeasure_stochGEPMeasure : IsProbabilityMeasure stochGEPMeasure := by
  rw [stochGEPMeasure]; infer_instance

/-- Stochastic horizon program (`G = 2`, `N = 1`) with i.i.d. demand and wind availability. -/
noncomputable def stochGEPProgram (T : ℕ) (ω : ℕ → Bool) : GEPProgram 2 1 T :=
  { cInv := ![40000, 30000, 35000], cP := ![50, 3], cNs := 5000, delta := 1,
    etaC := ![9 / 10], etaD := ![11 / 10], sInit := ![0], pCLower := ![0], pCUpper := ![1],
    pDLower := ![0], pDUpper := ![1], xLower := ![1, 1, 1], xUpper := ![10, 10, 10],
    demand := fun t ↦ if ω t.1 then 6 else 4,
    capFactor := fun t ↦ ![1, if ω t.1 then 1 else 0] }

/-- Stochastic generator dispatch trajectory `p t ω` in `Fin 2 → ℝ`. -/
noncomputable def stochGEPDispatchP (t : ℕ) (ω : ℕ → Bool) : Fin 2 → ℝ :=
  ![4, if ω t then 2 else 0]

/-- Stochastic full-scale GEP schedule restricting `stochGEPDispatchP` to `Fin T`. -/
noncomputable def stochGEPDecision (T : ℕ) (ω : ℕ → Bool) : FullDecision 2 1 T :=
  { xP := ![5, 2], xS := ![1], b := ![1, 1, 1], p := fun t ↦ stochGEPDispatchP t.1 ω,
    s := fun _ ↦ ![0], pC := fun _ ↦ ![0], pD := fun _ ↦ ![0], dNs := fun _ ↦ 0 }

/-- Stochastic reference trajectory `Z^ref` for the storage-state penalty matrix. -/
noncomputable def stochGEPZRef (t : ℕ) (ω : ℕ → Bool) : Fin 1 → ℝ := ![if ω t then 1 else 0]

/-- Joint feasibility of `stochGEPDecision T ω` for `stochGEPProgram T ω` across all `T` and `ω`. -/
theorem isFullFeasible_stochGEPDecision (T : ℕ) (ω : ℕ → Bool) :
    IsFullFeasible (stochGEPProgram T ω) (stochGEPDecision T ω) := by
  rw [isFullFeasible_iff]
  refine ⟨?_, fun i ↦ by fin_cases i <;> exact Optimization.isBinary_one⟩
  constructor
  · intro g; fin_cases g <;> norm_num [stochGEPDecision]
  · intro n; fin_cases n; norm_num [stochGEPDecision]
  · intro i; fin_cases i <;> norm_num [stochGEPDecision]
  · intro t n; fin_cases n; norm_num [stochGEPDecision]
  · intro t n; fin_cases n; norm_num [stochGEPDecision]
  · intro t; norm_num [stochGEPDecision]
  · intro t; by_cases ht : ω t.1
    · simp [Fin.sum_univ_two, stochGEPProgram, stochGEPDecision, stochGEPDispatchP, ht]; norm_num
    · simp [Fin.sum_univ_two, stochGEPProgram, stochGEPDecision, stochGEPDispatchP, ht]
  · intro t; ext n; fin_cases n; simp [stochGEPProgram, stochGEPDecision]
  · ext n; fin_cases n; simp [stochGEPProgram, stochGEPDecision]
  · intro t
    rw [GEPProgram.pSLower_def, GEPProgram.pSUpper_def, FullDecision.pS_def,
      concatStoPower_le_concatStoPower_iff, concatStoPower_le_concatStoPower_iff]
    refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩ <;>
      (fin_cases n; norm_num [stochGEPProgram, stochGEPDecision])
  · intro t; refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      (fin_cases n; norm_num [stochGEPProgram, stochGEPDecision])
  · intro t; refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;>
      (fin_cases g <;> by_cases ht : ω t.1 <;>
        norm_num [stochGEPProgram, stochGEPDecision, stochGEPDispatchP, ht])
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      (fin_cases i <;>
        norm_num [FullDecision.x_def, concatCap_def, Fin.append, Fin.addCases, stochGEPProgram,
          stochGEPDecision])

private lemma stochCoin_coord_process_props (f : Bool → ℝ) :
    Integrable (fun ω : ℕ → Bool ↦ f (ω 0)) stochGEPMeasure ∧
      Pairwise ((· ⟂ᵢ[stochGEPMeasure] ·) on fun t (ω : ℕ → Bool) ↦ f (ω t)) ∧
      (∀ t : ℕ, IdentDistrib (fun ω : ℕ → Bool ↦ f (ω t))
        (fun ω : ℕ → Bool ↦ f (ω 0)) stochGEPMeasure stochGEPMeasure) ∧
      (∫ ω : ℕ → Bool, f (ω 0) ∂stochGEPMeasure) = (f false + f true) / 2 := by
  have hm : Measurable f := measurable_of_countable f
  have hEvalMeas : ∀ t : ℕ, Measurable (fun ω : ℕ → Bool ↦ f (ω t)) :=
    fun t ↦ hm.comp (measurable_pi_apply t)
  have hInt : Integrable (fun ω : ℕ → Bool ↦ f (ω 0)) stochGEPMeasure := by
    refine Integrable.of_bound (hEvalMeas 0).aestronglyMeasurable
      (max |f false| |f true|) (Eventually.of_forall fun ω ↦ ?_)
    by_cases h0 : ω 0 <;> simp [Real.norm_eq_abs, h0]
  have hIndep : Pairwise ((· ⟂ᵢ[stochGEPMeasure] ·) on fun t (ω : ℕ → Bool) ↦ f (ω t)) :=
    fun _ _ hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ stochCoinMeasure)
      (X := fun _ b ↦ f b) (fun _ ↦ hm)).indepFun hij
  have hIdent : ∀ t : ℕ, IdentDistrib (fun ω : ℕ → Bool ↦ f (ω t))
      (fun ω : ℕ → Bool ↦ f (ω 0)) stochGEPMeasure stochGEPMeasure := fun t ↦ by
    refine ⟨(hEvalMeas t).aemeasurable, (hEvalMeas 0).aemeasurable, ?_⟩
    have hMap : ∀ k : ℕ, Measure.map (fun ω : ℕ → Bool ↦ f (ω k)) stochGEPMeasure =
        Measure.map f stochCoinMeasure := fun k ↦ by
      have hComp : (fun ω : ℕ → Bool ↦ f (ω k)) = f ∘ Function.eval k := rfl
      rw [hComp, ← Measure.map_map hm (measurable_pi_apply k), stochGEPMeasure,
        Measure.infinitePi_map_eval]
    rw [hMap t, hMap 0]
  have hExp : (∫ ω : ℕ → Bool, f (ω 0) ∂stochGEPMeasure) = (f false + f true) / 2 := by
    have hMap0 : Measure.map (Function.eval 0) stochGEPMeasure = stochCoinMeasure := by
      rw [stochGEPMeasure]; exact Measure.infinitePi_map_eval _ 0
    have hEval : (∫ ω : ℕ → Bool, f (ω 0) ∂stochGEPMeasure) =
        ∫ b : Bool, f b ∂stochCoinMeasure := by
      rw [← hMap0, integral_map (measurable_pi_apply 0).aemeasurable
        (by rw [hMap0]; exact hm.aestronglyMeasurable)]
    have hIntF : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      Integrable.of_finite.smul_measure (by simp)
    have hIntT : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      Integrable.of_finite.smul_measure (by simp)
    rw [hEval]
    change ∫ b, f b ∂((1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true) = _
    rw [integral_add_measure hIntF hIntT, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num; ring
  exact ⟨hInt, hIndep, hIdent, hExp⟩

/-- Concrete SLLN operational limit theorem on `stochGEPMeasure` for the MILP formulation. -/
theorem tendsto_perPeriodMILPObj_stochGEP_ae :
    ∀ᵐ ω ∂stochGEPMeasure,
      Tendsto (fun T : ℕ ↦ perPeriodMILPObj (stochGEPProgram T ω) (stochGEPDecision T ω))
        atTop (𝓝 203) := by
  let f : Bool → ℝ := fun b ↦ if b then 206 else 200
  obtain ⟨hInt, hIndep, hIdent, hExp⟩ := stochCoin_coord_process_props f
  have hOpEq : stochPeriodOpCost ![50, 3] 1 5000 stochGEPDispatchP (fun _ _ ↦ 0) =
      fun t ω ↦ f (ω t) := by
    ext t ω; by_cases ht : ω t <;>
      (simp [stochPeriodOpCost_apply, stochGEPDispatchP, Fin.sum_univ_two, dotProduct, f, ht];
        norm_num)
  have hMain := tendsto_perPeriodMILPObj_ae_of_isFullFeasible stochGEPProgram stochGEPDecision
    ![40000, 30000, 35000] ![10, 10, 10] ![50, 3] 1 5000 stochGEPDispatchP (fun _ _ ↦ 0)
    (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl, rfl⟩) isFullFeasible_stochGEPDecision
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (by simpa [hOpEq] using hInt) (by simpa [hOpEq] using hIndep)
    (fun t ↦ by simpa [hOpEq] using hIdent t)
  have hExpVal :
      (∫ ω', stochPeriodOpCost ![50, 3] 1 5000 stochGEPDispatchP (fun _ _ ↦ 0) 0 ω'
        ∂stochGEPMeasure) = 203 := by
    rw [hOpEq, hExp]; norm_num [f]
  rw [hExpVal] at hMain; exact hMain

/-- Concrete SLLN operational limit theorem on `stochGEPMeasure` for the MIQP formulation. -/
theorem tendsto_perPeriodMIQPObj_stochGEP_ae :
    ∀ᵐ ω ∂stochGEPMeasure, Tendsto (fun T : ℕ ↦
      perPeriodMIQPObj (stochGEPProgram T ω) (storagePenaltyMatrix 2 1)
        (fun t ↦ stochGEPZRef t.1 ω) (stochGEPDecision T ω)) atTop (𝓝 (407 / 2)) := by
  let f : Bool → ℝ := fun b ↦ if b then 207 else 200
  let fOp : Bool → ℝ := fun b ↦ if b then 206 else 200
  let fQuad : Bool → ℝ := fun b ↦ if b then 1 else 0
  obtain ⟨_, hIndep, hIdent, hExp⟩ := stochCoin_coord_process_props f
  obtain ⟨hIntOp, _, _, _⟩ := stochCoin_coord_process_props fOp
  obtain ⟨hIntQuad, _, _, _⟩ := stochCoin_coord_process_props fQuad
  have hOpEq : stochPeriodOpCost ![50, 3] 1 5000 stochGEPDispatchP (fun _ _ ↦ 0) =
      fun t ω ↦ fOp (ω t) := by
    ext t ω; by_cases ht : ω t <;>
      (simp [stochPeriodOpCost_apply, stochGEPDispatchP, Fin.sum_univ_two, dotProduct, fOp, ht];
        norm_num)
  have hQuadEq : stochPeriodQuadPenalty (storagePenaltyMatrix 2 1) stochGEPDispatchP
      (fun _ _ ↦ 0) (fun _ _ ↦ ![0]) (fun _ _ ↦ ![0]) (fun _ _ ↦ ![0]) stochGEPZRef =
      fun t ω ↦ fQuad (ω t) := by
    ext t ω
    rw [stochPeriodQuadPenalty_apply, storagePenaltyMatrix_mulVec_opVec, norm_toLp_two_sq,
      Fin.sum_univ_one]
    by_cases ht : ω t <;> simp [stochGEPZRef, fQuad, ht]
  have hMIQPEq : stochPeriodMIQPCost ![50, 3] 1 5000 (storagePenaltyMatrix 2 1) stochGEPDispatchP
      (fun _ _ ↦ 0) (fun _ _ ↦ ![0]) (fun _ _ ↦ ![0]) (fun _ _ ↦ ![0]) stochGEPZRef =
      fun t ω ↦ f (ω t) := by
    ext t ω; rw [stochPeriodMIQPCost_apply, hOpEq, hQuadEq]
    by_cases ht : ω t <;> simp [f, fOp, fQuad, ht]; norm_num
  have hMain := tendsto_perPeriodMIQPObj_ae_of_isFullFeasible stochGEPProgram stochGEPDecision
    ![40000, 30000, 35000] ![10, 10, 10] ![50, 3] 1 5000 (storagePenaltyMatrix 2 1)
    stochGEPDispatchP (fun _ _ ↦ 0) (fun _ _ ↦ ![0]) (fun _ _ ↦ ![0]) (fun _ _ ↦ ![0])
    stochGEPZRef (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    isFullFeasible_stochGEPDecision (fun _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (by simpa [hOpEq] using hIntOp) (by simpa [hQuadEq] using hIntQuad)
    (by simpa [hMIQPEq] using hIndep) (fun t ↦ by simpa [hMIQPEq] using hIdent t)
  have hExpVal :
      (∫ ω', stochPeriodOpCost ![50, 3] 1 5000 stochGEPDispatchP (fun _ _ ↦ 0) 0 ω'
          ∂stochGEPMeasure) +
        (∫ ω', stochPeriodQuadPenalty (storagePenaltyMatrix 2 1) stochGEPDispatchP (fun _ _ ↦ 0)
          (fun _ _ ↦ ![0]) (fun _ _ ↦ ![0]) (fun _ _ ↦ ![0]) stochGEPZRef 0 ω'
          ∂stochGEPMeasure) = 407 / 2 := by
    rw [← integral_add (by simpa [hOpEq] using hIntOp) (by simpa [hQuadEq] using hIntQuad)]
    have hSum : (fun ω' ↦ stochPeriodOpCost ![50, 3] 1 5000 stochGEPDispatchP (fun _ _ ↦ 0) 0 ω' +
        stochPeriodQuadPenalty (storagePenaltyMatrix 2 1) stochGEPDispatchP (fun _ _ ↦ 0)
          (fun _ _ ↦ ![0]) (fun _ _ ↦ ![0]) (fun _ _ ↦ ![0]) stochGEPZRef 0 ω') =
        fun ω' ↦ f (ω' 0) := by
      ext ω'; rw [← stochPeriodMIQPCost_apply, hMIQPEq]
    rw [hSum, hExp]; norm_num [f]
  rw [hExpVal] at hMain; exact hMain

/-- Stochastic GEP program (`G = 2`, `N = 1`) admitting an explicit universal global minimizer
`stochOptDecision T ω` for every positive horizon `T ≥ 1` and every sample path `ω`. -/
noncomputable def stochOptProgram (T : ℕ) (ω : ℕ → Bool) : GEPProgram 2 1 T :=
  { cInv := ![10, 1000, 1000], cP := ![3, 50], cNs := 5000, delta := 1,
    etaC := ![9 / 10], etaD := ![11 / 10], sInit := ![0], pCLower := ![0], pCUpper := ![1],
    pDLower := ![0], pDUpper := ![1], xLower := ![6, 1, 1], xUpper := ![10, 10, 10],
    demand := fun t ↦ if ω t.1 then 6 else 4,
    capFactor := fun t ↦ ![1, if ω t.1 then 1 else 0] }

/-- Dispatch sequence `t ↦ ![if ω t then 6 else 4, 0]` for `stochOptDecision`. -/
noncomputable def stochOptDispatchP (t : ℕ) (ω : ℕ → Bool) : Fin 2 → ℝ :=
  ![if ω t then 6 else 4, 0]

/-- Explicit global MILP minimizer for `stochOptProgram T ω` when `T ≥ 1`. -/
noncomputable def stochOptDecision (T : ℕ) (ω : ℕ → Bool) : FullDecision 2 1 T :=
  { xP := ![6, 0], xS := ![0], b := ![1, 0, 0], p := fun t ↦ stochOptDispatchP t.1 ω,
    s := fun _ ↦ ![0], pC := fun _ ↦ ![0], pD := fun _ ↦ ![0], dNs := fun _ ↦ 0 }

/-- Feasibility of `stochOptDecision T ω` for `stochOptProgram T ω` across all `T` and `ω`. -/
theorem isFullFeasible_stochOptDecision (T : ℕ) (ω : ℕ → Bool) :
    IsFullFeasible (stochOptProgram T ω) (stochOptDecision T ω) := by
  rw [isFullFeasible_iff]
  refine ⟨?_, fun i ↦ by fin_cases i <;> [exact Optimization.isBinary_one;
    exact Optimization.isBinary_zero; exact Optimization.isBinary_zero]⟩
  constructor
  · intro g; fin_cases g <;> norm_num [stochOptDecision]
  · intro n; fin_cases n; norm_num [stochOptDecision]
  · intro i; fin_cases i <;> norm_num [stochOptDecision]
  · intro t n; fin_cases n; norm_num [stochOptDecision]
  · intro t n; fin_cases n; norm_num [stochOptDecision]
  · intro t; norm_num [stochOptDecision]
  · intro t; by_cases ht : ω t.1 <;>
      simp [Fin.sum_univ_two, stochOptProgram, stochOptDecision, stochOptDispatchP, ht]
  · intro t; ext n; fin_cases n; simp [stochOptProgram, stochOptDecision]
  · ext n; fin_cases n; simp [stochOptProgram, stochOptDecision]
  · intro t
    rw [GEPProgram.pSLower_def, GEPProgram.pSUpper_def, FullDecision.pS_def,
      concatStoPower_le_concatStoPower_iff, concatStoPower_le_concatStoPower_iff]
    refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩ <;>
      (fin_cases n; norm_num [stochOptProgram, stochOptDecision])
  · intro t; refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      (fin_cases n; norm_num [stochOptProgram, stochOptDecision])
  · intro t; refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;>
      (fin_cases g <;> by_cases ht : ω t.1 <;>
        norm_num [stochOptProgram, stochOptDecision, stochOptDispatchP, ht])
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      (fin_cases i <;>
        norm_num [FullDecision.x_def, concatCap_def, Fin.append, Fin.addCases, stochOptProgram,
          stochOptDecision])

private lemma fin_sum_castSucc_sub_succ (n : ℕ) (g : Fin (n + 1) → ℝ) :
    (∑ t : Fin n, (g t.castSucc - g t.succ)) = g 0 - g (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih (fun k ↦ g k.castSucc)]
    change g 0 - g (Fin.last n).castSucc + (g (Fin.last n).castSucc - g (Fin.last (n + 1))) =
      g 0 - g (Fin.last (n + 1))
    ring

/-- Global MILP optimality of `stochOptDecision T ω` on `stochOptProgram T ω` for `1 ≤ T`. -/
theorem isMinOn_stochOptDecision {T : ℕ} (hT : 0 < T) (ω : ℕ → Bool) :
    IsMinOn (fullMILPObj (stochOptProgram T ω)) (fullFeasibleSet (stochOptProgram T ω))
      (stochOptDecision T ω) := by
  intro z hz
  change fullMILPObj (stochOptProgram T ω) (stochOptDecision T ω) ≤
    fullMILPObj (stochOptProgram T ω) z
  rcases hz with ⟨hz1, hz2⟩
  have hInvOpt : fullInvCost (stochOptProgram T ω) (stochOptDecision T ω) = 60 := by
    simp [fullInvCost_apply, dotProduct, Fin.sum_univ_three, FullDecision.x_def, concatCap_def,
      Fin.append, Fin.addCases, stochOptProgram, stochOptDecision]; norm_num
  have hOpOpt : fullOpCost (stochOptProgram T ω) (stochOptDecision T ω) =
      ∑ t : Fin T, 3 * (stochOptProgram T ω).demand t := by
    rw [fullOpCost_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : ω t.1 <;>
      simp [dotProduct, Fin.sum_univ_two, stochOptProgram, stochOptDecision,
        stochOptDispatchP, ht]
  rw [fullMILPObj_eq_invCost_add_opCost, fullMILPObj_eq_invCost_add_opCost, hInvOpt, hOpOpt]
  have hBalSum : ∑ t : Fin T, (z.p t 0 + z.p t 1 + z.dNs t) =
      (∑ t : Fin T, (stochOptProgram T ω).demand t) - ∑ t : Fin T, (z.pD t 0 - z.pC t 0) := by
    have hEq : ∀ t : Fin T, z.p t 0 + z.p t 1 + z.dNs t =
        (stochOptProgram T ω).demand t - (z.pD t 0 - z.pC t 0) := fun t ↦ by
      have hb := hz1.power_balance t
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, stochOptProgram, mul_one] at hb ⊢
      linarith
    simp_rw [hEq, Finset.sum_sub_distrib]
  have hStoNonpos : ∑ t : Fin T, (z.pD t 0 - z.pC t 0) ≤ 0 := by
    have hStep : ∀ t : Fin T,
        (11 / 10 : ℝ) * (z.pD t 0 - z.pC t 0) ≤ z.s t.castSucc 0 - z.s t.succ 0 := fun t ↦ by
      have hs := congrFun (hz1.storage_state t) 0
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul,
        stochOptProgram, one_mul] at hs
      have hpc : 0 ≤ z.pC t 0 := hz1.pC_nonneg t 0
      change z.s t.succ 0 = z.s t.castSucc 0 + ((9 / 10 : ℝ) * z.pC t 0 -
        (11 / 10 : ℝ) * z.pD t 0) at hs
      linarith
    have hSumLe : (11 / 10 : ℝ) * ∑ t : Fin T, (z.pD t 0 - z.pC t 0) ≤
        ∑ t : Fin T, (z.s t.castSucc 0 - z.s t.succ 0) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ hStep t
    have hTel := fin_sum_castSucc_sub_succ T (fun i ↦ z.s i 0)
    have hS0 : z.s 0 0 = 0 := by simpa [stochOptProgram] using congrFun hz1.storage_init 0
    have hSL : 0 ≤ z.s (Fin.last T) 0 := (hz1.storage_limits (Fin.last T)).1 0
    linarith
  have hOpTerm : ∀ t : Fin T,
      3 * (z.p t 0 + z.p t 1 + z.dNs t) + 47 * z.p t 1 + 4997 * z.dNs t =
        dotProduct (stochOptProgram T ω).cP (z.p t) * (stochOptProgram T ω).delta +
          (stochOptProgram T ω).cNs * z.dNs t := fun t ↦ by
    simp [dotProduct, Fin.sum_univ_two, stochOptProgram]; ring
  let t0 : Fin T := ⟨0, hT⟩
  have hOpGe : (∑ t : Fin T, 3 * (stochOptProgram T ω).demand t) +
      (47 * z.p t0 1 + 4997 * z.dNs t0) ≤ fullOpCost (stochOptProgram T ω) z := by
    rw [fullOpCost_apply]
    simp_rw [← hOpTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hSingle : 47 * z.p t0 1 + 4997 * z.dNs t0 ≤
        47 * ∑ t : Fin T, z.p t 1 + 4997 * ∑ t : Fin T, z.dNs t := by
      have hp1 : z.p t0 1 ≤ ∑ t : Fin T, z.p t 1 :=
        Finset.single_le_sum (fun t _ ↦ (hz1.gen_limits t).1 1) (Finset.mem_univ t0)
      have hd : z.dNs t0 ≤ ∑ t : Fin T, z.dNs t :=
        Finset.single_le_sum (fun t _ ↦ hz1.dNs_nonneg t) (Finset.mem_univ t0)
      linarith
    linarith [hBalSum, hStoNonpos]
  have hInvEq : fullInvCost (stochOptProgram T ω) z =
      10 * z.xP 0 + 1000 * z.xP 1 + 1000 * z.xS 0 := by
    have hx0 : z.x 0 = z.xP 0 := FullDecision.x_castAdd z 0
    have hx1 : z.x 1 = z.xP 1 := FullDecision.x_castAdd z 1
    have hx2 : z.x 2 = z.xS 0 := FullDecision.x_natAdd z 0
    simp [fullInvCost_apply, dotProduct, Fin.sum_univ_three, stochOptProgram, hx0, hx1, hx2]
  have hBase : 60 ≤ fullInvCost (stochOptProgram T ω) z + (47 * z.p t0 1 + 4997 * z.dNs t0) := by
    have hxP0 : 0 ≤ z.xP 0 := hz1.xP_nonneg 0
    have hxP1 : 0 ≤ z.xP 1 := hz1.xP_nonneg 1
    have hxS0 : 0 ≤ z.xS 0 := hz1.xS_nonneg 0
    have hp1Ge : 0 ≤ z.p t0 1 := (hz1.gen_limits t0).1 1
    have hdGe : 0 ≤ z.dNs t0 := hz1.dNs_nonneg t0
    rcases hz2 0 with hb0 | hb0
    · have hxP0Up : z.xP 0 ≤ z.b 0 * 10 := by
        have h := hz1.inv_limits.2 (Fin.castAdd 1 0)
        rw [FullDecision.x_castAdd] at h
        simpa [stochOptProgram] using h
      have hxP00 : z.xP 0 = 0 := le_antisymm (by rw [hb0, zero_mul] at hxP0Up; exact hxP0Up) hxP0
      have hp00 : z.p t0 0 = 0 := by
        have hGe := (hz1.gen_limits t0).1 0
        have hLe : z.p t0 0 ≤ (stochOptProgram T ω).capFactor t0 0 * z.xP 0 :=
          (hz1.gen_limits t0).2 0
        rw [hxP00, mul_zero] at hLe; exact le_antisymm hLe hGe
      have hs0 : z.s t0.castSucc 0 = 0 := by
        change z.s 0 0 = 0; simpa [stochOptProgram] using congrFun hz1.storage_init 0
      have hs1 : 0 ≤ z.s t0.succ 0 := (hz1.storage_limits t0.succ).1 0
      have hStep0 := congrFun (hz1.storage_state t0) 0
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul,
        stochOptProgram, one_mul] at hStep0
      norm_num at hStep0
      have hpc0 : 0 ≤ z.pC t0 0 := hz1.pC_nonneg t0 0
      have hBal0 := hz1.power_balance t0
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, stochOptProgram, mul_one, hp00, zero_add]
        at hBal0
      have hDem0 : (4 : ℝ) ≤ if ω t0.1 = true then 6 else 4 := by
        by_cases ht : ω t0.1 <;> simp [ht]; norm_num
      rcases hz2 1 with hb1 | hb1
      · have hxP1Up : z.xP 1 ≤ z.b 1 * 10 := by
          have h := hz1.inv_limits.2 (Fin.castAdd 1 1)
          rw [FullDecision.x_castAdd] at h
          simpa [stochOptProgram] using h
        have hxP10 : z.xP 1 = 0 := le_antisymm (by rw [hb1, zero_mul] at hxP1Up; exact hxP1Up) hxP1
        have hp10 : z.p t0 1 = 0 := by
          have hGe := (hz1.gen_limits t0).1 1
          have hLe : z.p t0 1 ≤ (stochOptProgram T ω).capFactor t0 1 * z.xP 1 :=
            (hz1.gen_limits t0).2 1
          rw [hxP10, mul_zero] at hLe; exact le_antisymm hLe hGe
        linarith
      · have hxP1Low : z.b 1 * 1 ≤ z.xP 1 := by
          have h := hz1.inv_limits.1 (Fin.castAdd 1 1)
          rw [FullDecision.x_castAdd] at h
          simpa [stochOptProgram] using h
        rw [hb1, one_mul] at hxP1Low
        linarith
    · have hxP0Low : z.b 0 * 6 ≤ z.xP 0 := by
        have h := hz1.inv_limits.1 (Fin.castAdd 1 0)
        rw [FullDecision.x_castAdd] at h
        simpa [stochOptProgram] using h
      rw [hb0, one_mul] at hxP0Low; linarith
  linarith

/-- End-to-end joint witness of `long_term_operational_bounds_milp_tsaRun` on `stochGEPMeasure`
with singleton clustering (`K0 = T`, `rho = 0`) and expected per-period cost `15`. -/
theorem long_term_operational_bounds_stochOpt_tsaRun_witness :
    (15 : ℝ) ≤ (∫ ω', stochPeriodOpCost ![3, 50] 1 5000 stochOptDispatchP (fun _ _ ↦ 0) 0 ω'
      ∂stochGEPMeasure) ∧
      (∫ ω', stochPeriodOpCost ![3, 50] 1 5000 stochOptDispatchP (fun _ _ ↦ 0) 0 ω'
        ∂stochGEPMeasure) ≤ 15 := by
  let cl : ∀ T : ℕ, (ℕ → Bool) → (i : ℕ) → Fin (T + i * 0) → Finset (Fin T) :=
    fun T _ _ k ↦ {⟨k.1, by omega⟩}
  have hC : ∀ T ω i, IsChronologicalClustering (cl T ω i) := fun T ω i ↦
    { nonempty := fun k ↦ Finset.singleton_nonempty _
      cover := fun t ↦ ⟨⟨t.1, by omega⟩, by dsimp [cl]; simp⟩
      chronological := fun k₁ k₂ hk t₁ ht₁ t₂ ht₂ ↦ by
        dsimp only [cl] at ht₁ ht₂
        simp only [Finset.mem_singleton] at ht₁ ht₂
        subst ht₁ ht₂; exact hk }
  let zHat : ∀ T : ℕ, (ℕ → Bool) → (i : ℕ) → AggDecision 2 1 (T + i * 0) :=
    fun T ω i ↦ aggregateDecision (cl T ω i) (hC T ω i) (stochOptDecision T ω)
  have hzHat : ∀ T ω i, zHat T ω i ∈ aggFeasibleSet (stochOptProgram T ω) (cl T ω i) :=
    fun T ω i ↦ aggregateDecision_mem_aggFeasibleSet (hC T ω i)
      (isFullFeasible_stochOptDecision T ω)
  have hMinAgg : ∀ᶠ T in atTop, ∀ ω i, IsMinOn (aggMILPObj (stochOptProgram T ω) (cl T ω i))
      (aggFeasibleSet (stochOptProgram T ω) (cl T ω i)) (zHat T ω i) := by
    refine eventually_atTop.mpr ⟨1, fun T hT ω i w hw ↦ ?_⟩
    change aggMILPObj (stochOptProgram T ω) (cl T ω i) (zHat T ω i) ≤
      aggMILPObj (stochOptProgram T ω) (cl T ω i) w
    dsimp only [zHat]
    rw [aggMILPObj_aggregateDecision_eq]
    have hIso : IsAggContinuousFeasible (stochOptProgram T ω) (cl T ω i) w :=
      ((mem_aggFeasibleSet_iff).mp hw).1
    let wFull : FullDecision 2 1 T :=
      { xP := w.xP, xS := w.xS, b := w.b, p := fun t ↦ w.p ⟨t.1, by omega⟩,
        s := fun t ↦ w.s ⟨t.1, by omega⟩, pC := fun t ↦ w.pC ⟨t.1, by omega⟩,
        pD := fun t ↦ w.pD ⟨t.1, by omega⟩, dNs := fun t ↦ w.dNs ⟨t.1, by omega⟩ }
    have hwFull : wFull ∈ fullFeasibleSet (stochOptProgram T ω) := by
      rw [mem_fullFeasibleSet_iff, isFullFeasible_iff]
      refine ⟨?_, ((mem_aggFeasibleSet_iff).mp hw).2⟩
      constructor
      · exact hIso.xP_nonneg
      · exact hIso.xS_nonneg
      · exact hIso.b_nonneg
      · intro t; exact hIso.pC_nonneg ⟨t.1, by omega⟩
      · intro t; exact hIso.pD_nonneg ⟨t.1, by omega⟩
      · intro t; exact hIso.dNs_nonneg ⟨t.1, by omega⟩
      · intro t
        have hb := hIso.power_balance ⟨t.1, by omega⟩
        have hAvg : clusterAvg (cl T ω i) (stochOptProgram T ω).demand ⟨t.1, by omega⟩ =
            (stochOptProgram T ω).demand t := by
          simp [clusterAvg_apply, clusterSize_apply, cl]
        rw [hAvg] at hb; exact hb
      · intro t
        have hs := hIso.storage_state ⟨t.1, by omega⟩
        have hSz : (clusterSize (cl T ω i) ⟨t.1, by omega⟩ : ℝ) = 1 := by
          simp [clusterSize_apply, cl]
        rw [hSz, one_mul] at hs; exact hs
      · exact hIso.storage_init
      · intro t; exact hIso.storage_power_limits ⟨t.1, by omega⟩
      · intro t; exact hIso.storage_limits ⟨t.1, by omega⟩
      · intro t
        have hg := hIso.gen_limits ⟨t.1, by omega⟩
        have hAvg : clusterAvg (cl T ω i) (stochOptProgram T ω).capFactor ⟨t.1, by omega⟩ =
            (stochOptProgram T ω).capFactor t := by
          simp [clusterAvg_apply, clusterSize_apply, cl]
        rw [hAvg] at hg
        simpa [wFull, mul_comm] using hg
      · exact hIso.inv_limits
    have hObjEq : fullMILPObj (stochOptProgram T ω) wFull =
        aggMILPObj (stochOptProgram T ω) (cl T ω i) w := by
      rw [fullMILPObj_apply, aggMILPObj_apply]
      congr 1
      refine Finset.sum_bij (fun (t : Fin T) _ ↦ (⟨t.1, by omega⟩ : Fin (T + i * 0)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun t _ ↦ ?_
      have hSz : (clusterSize (cl T ω i) ⟨t.1, by omega⟩ : ℝ) = 1 := by
        simp [clusterSize_apply, cl]
      rw [hSz, one_mul]
    rw [← hObjEq]; exact isMinOn_stochOptDecision hT ω hwFull
  have hzSub : ∀ᶠ T in atTop, ∀ ω i, stochOptDecision T ω ∈
      fullFixedBinaryFeasibleSet (stochOptProgram T ω) (zHat T ω i).b :=
    Eventually.of_forall fun T ω i ↦ ⟨(isFullFeasible_stochOptDecision T ω).1, rfl⟩
  let f : Bool → ℝ := fun b ↦ if b then 18 else 12
  obtain ⟨hInt, hIndep, hIdent, hExp⟩ := stochCoin_coord_process_props f
  have hOpEq : stochPeriodOpCost ![3, 50] 1 5000 stochOptDispatchP (fun _ _ ↦ 0) =
      fun t ω ↦ f (ω t) := by
    ext t ω; by_cases ht : ω t <;>
      (simp [stochPeriodOpCost_apply, stochOptDispatchP, Fin.sum_univ_two, dotProduct, f, ht];
        norm_num)
  have hExpVal : (∫ ω', stochPeriodOpCost ![3, 50] 1 5000 stochOptDispatchP (fun _ _ ↦ 0)
      0 ω' ∂stochGEPMeasure) = 15 := by
    rw [hOpEq, hExp]; norm_num [f]
  have hTendsto : ∀ᵐ ω ∂stochGEPMeasure, Tendsto (fun T : ℕ ↦
      perPeriodMILPObj (stochOptProgram T ω) (stochOptDecision T ω)) atTop (𝓝 15) := by
    have hMain := tendsto_perPeriodMILPObj_ae_of_isFullFeasible stochOptProgram stochOptDecision
      ![10, 1000, 1000] ![10, 10, 10] ![3, 50] 1 5000 stochOptDispatchP (fun _ _ ↦ 0)
      (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl, rfl⟩) isFullFeasible_stochOptDecision
      (fun _ _ _ ↦ ⟨rfl, rfl⟩) (by simpa [hOpEq] using hInt) (by simpa [hOpEq] using hIndep)
      (fun t ↦ by simpa [hOpEq] using hIdent t)
    rw [hExpVal] at hMain; exact hMain
  have hEqLB : ∀ (T : ℕ) (ω : ℕ → Bool), (1 / (T : ℝ)) * (tsaRun (fullMILPObj (stochOptProgram T ω))
      T 0 (fun i ↦ aggMILPObj (stochOptProgram T ω) (cl T ω i) (zHat T ω i))
      (fun _ ↦ stochOptDecision T ω) 1).lb =
      perPeriodMILPObj (stochOptProgram T ω) (stochOptDecision T ω) := fun T ω ↦ by
    rw [(tsaRun_one _ _ _ _ _).1, perPeriodMILPObj_apply]
    dsimp only [zHat]
    rw [aggMILPObj_aggregateDecision_eq]
  have hEqUB : ∀ (T : ℕ) (ω : ℕ → Bool), (1 / (T : ℝ)) * (tsaRun (fullMILPObj (stochOptProgram T ω))
      T 0 (fun i ↦ aggMILPObj (stochOptProgram T ω) (cl T ω i) (zHat T ω i))
      (fun _ ↦ stochOptDecision T ω) 1).ub =
      perPeriodMILPObj (stochOptProgram T ω) (stochOptDecision T ω) := fun T ω ↦ by
    rw [(tsaRun_one _ _ _ _ _).2.1, perPeriodMILPObj_apply]
  exact long_term_operational_bounds_milp_tsaRun stochOptProgram stochOptDecision
    (fun T _ ↦ T) (fun _ _ ↦ 0) (fun _ _ ↦ 1) cl (Eventually.of_forall hC) zHat
    (Eventually.of_forall hzHat) hMinAgg (fun T ω _ ↦ stochOptDecision T ω) hzSub
    (Eventually.of_forall fun T ω ↦ isFullFeasible_stochOptDecision T ω)
    (eventually_atTop.mpr ⟨1, fun T hT ω ↦ isMinOn_stochOptDecision hT ω⟩)
    (Eventually.of_forall fun _ _ ↦ Nat.one_pos) ![3, 50] 1 5000 stochOptDispatchP
    (fun _ _ ↦ 0) 15 15 (fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (Eventually.of_forall fun ω ↦ ⟨∑ i : Fin 3, |![10, 1000, 1000] i| * max (![10, 10, 10] i) 0,
      fun T ↦ (isFullFeasible_stochOptDecision T ω).abs_fullInvCost_le⟩)
    (by simpa [hOpEq] using hInt) (by simpa [hOpEq] using hIndep)
    (fun t ↦ by simpa [hOpEq] using hIdent t)
    (hTendsto.mono fun ω h ↦ h.congr fun T ↦ (hEqLB T ω).symm)
    (hTendsto.mono fun ω h ↦ h.congr fun T ↦ (hEqUB T ω).symm)

end StochasticWitness

end Papers.arxiv_2510_09357
