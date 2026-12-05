module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Sonja Wogrin,
   "Distributed Stochastic Model Predictive Control with Temporal Aggregation for the Joint
   Dispatch of Cascaded Hydropower and Renewables", arXiv:2510.11998,
   https://arxiv.org/abs/2510.11998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11998.DistributedADMM
public import Papers.arxiv_2510_11998.UpperBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Temporally Aggregated Distributed Stochastic MPC Control Algorithm and Performance Guarantee

Formalizes Section 2.5, Algorithm 1, equation `(eq:opt_gap)`, and Figure 1 of
`cas-sc-template.tex` (`arXiv:2510.11998`) under
standard Lean axioms.

## Main declarations & source correspondence

- **Relative optimality gap**: `optimalityGap`, `optimalityGap_nonneg`,
  `sub_opt_le_optimalityGap_mul`, `rel_gap_le_optimalityGap`, `sub_opt_le_of_optimalityGap_le`,
  `rel_gap_le_of_optimalityGap_le`, `optimalityGap_mono`.
- **Algorithm 1 outer step & stopping**: `IsAdmmStop`,
  `isAdmmStop_iff_not_while`, `IsOuterStop`, `ControlOuterStep` (`.uH`, `.uVRES`, `.lowerBound`,
  `.upperBound`, `.gap`), `IsControlOuterStep`, `ControlAlgorithmOutput`.
- **Performance guarantees (`\label{subsec:obj_fun_bounds}`, Figure 1)**:
  `controlOuterStep_feasible`, `controlOuterStep_bounds`, `controlOuterStep_sandwich`,
  `controlOuterStep_performance_guarantee`, `controlOuterStep_certified_eps`, `runningBestLB`,
  `runningBestUB`, `runningBestGap`, `runningBestLB_monotone`, `runningBestUB_antitone`,
  `runningBestGap_antitone`, `runningBest_performance_guarantee`, `runningBest_certified_eps`,
  `controlTrace_terminal_guarantee`, `controlTrace_terminal_certified_eps`.

## Formalization Notes

None in Section 2.5.
-/

public section

namespace Papers.arxiv_2510_11998

open Optimization

/-! ### 1. Relative optimality gap -/

section OptimalityGap

/-- Relative optimality gap `\epsilon = 100 * (F^{\mathrm{UB}} - F^{\mathrm{LB}}) /
\max\{F^{\mathrm{UB}}, 1\}`. -/
noncomputable def optimalityGap (fUB fLB : ℝ) : ℝ := 100 * (fUB - fLB) / max fUB 1
lemma optimalityGap_def : optimalityGap = fun fUB fLB ↦ 100 * (fUB - fLB) / max fUB 1 := by rfl
@[simp, grind =] lemma optimalityGap_apply (fUB fLB : ℝ) :
    optimalityGap fUB fLB = 100 * (fUB - fLB) / max fUB 1 := by rfl
/-- Nonnegativity of `optimalityGap` whenever `fLB ≤ fUB`. -/
theorem optimalityGap_nonneg {fUB fLB : ℝ} (h : fLB ≤ fUB) : 0 ≤ optimalityGap fUB fLB := by
  rw [optimalityGap_apply]
  have hDen : 0 ≤ max fUB 1 := le_trans zero_le_one (le_max_right fUB 1)
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) hDen
/-- Suboptimality bound `F^{\mathrm{UB}} - F^\star \le (\epsilon / 100)
\max\{F^{\mathrm{UB}}, 1\}` for `fLB ≤ fStar`. -/
theorem sub_opt_le_optimalityGap_mul {fUB fLB fStar : ℝ} (hLB : fLB ≤ fStar) :
    fUB - fStar ≤ (optimalityGap fUB fLB / 100) * max fUB 1 := by
  rw [optimalityGap_apply]
  have hDen : max fUB 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right fUB 1)).ne'
  have hEq : (100 * (fUB - fLB) / max fUB 1 / 100) * max fUB 1 = fUB - fLB := by
    rw [div_div, mul_comm (max fUB 1) 100, ← div_div,
      mul_div_cancel_left₀ _ (by positivity : (100 : ℝ) ≠ 0), div_mul_cancel₀ _ hDen]
  rw [hEq]; linarith
/-- Normalized suboptimality bound `(F^{\mathrm{UB}} - F^\star) / F^{\mathrm{UB}} \le
\epsilon / 100` for `fLB ≤ fStar` when `1 ≤ F^{\mathrm{UB}}`. -/
theorem rel_gap_le_optimalityGap {fUB fLB fStar : ℝ} (hLB : fLB ≤ fStar) (h1 : 1 ≤ fUB) :
    (fUB - fStar) / fUB ≤ optimalityGap fUB fLB / 100 := by
  rw [optimalityGap_apply, max_eq_left h1]
  have hPos : 0 < fUB := lt_of_lt_of_le zero_lt_one h1
  have hEq : 100 * (fUB - fLB) / fUB / 100 = (fUB - fLB) / fUB := by
    rw [div_div, mul_comm fUB 100, ← div_div,
      mul_div_cancel_left₀ _ (by positivity : (100 : ℝ) ≠ 0)]
  rw [hEq]; exact div_le_div_of_nonneg_right (by linarith) hPos.le
/-- Certified suboptimality bound when `fLB ≤ fStar` and `optimalityGap fUB fLB ≤ εThr`. -/
theorem sub_opt_le_of_optimalityGap_le {fUB fLB fStar εThr : ℝ} (hLB : fLB ≤ fStar)
    (hGap : optimalityGap fUB fLB ≤ εThr) :
    fUB - fStar ≤ (εThr / 100) * max fUB 1 := by
  have hDen : 0 ≤ max fUB 1 := le_trans zero_le_one (le_max_right fUB 1)
  exact (sub_opt_le_optimalityGap_mul hLB).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hGap (by positivity)) hDen)
/-- Certified relative suboptimality bound when `fLB ≤ fStar`, `1 ≤ fUB`, and
`optimalityGap fUB fLB ≤ εThr`. -/
theorem rel_gap_le_of_optimalityGap_le {fUB fLB fStar εThr : ℝ} (hLB : fLB ≤ fStar)
    (h1 : 1 ≤ fUB) (hGap : optimalityGap fUB fLB ≤ εThr) :
    (fUB - fStar) / fUB ≤ εThr / 100 :=
  (rel_gap_le_optimalityGap hLB h1).trans (div_le_div_of_nonneg_right hGap (by positivity))
/-- Monotonicity of `optimalityGap` under `0 ≤ fLB ≤ fLB'` and `fUB' ≤ fUB`. -/
theorem optimalityGap_mono {fUB fUB' fLB fLB' : ℝ} (hfLB : 0 ≤ fLB) (hLB : fLB ≤ fLB')
    (hUB : fUB' ≤ fUB) : optimalityGap fUB' fLB' ≤ optimalityGap fUB fLB := by
  rw [optimalityGap_apply, optimalityGap_apply]
  have hDen' : 0 < max fUB' 1 := lt_of_lt_of_le zero_lt_one (le_max_right fUB' 1)
  have hDen : 0 < max fUB 1 := lt_of_lt_of_le zero_lt_one (le_max_right fUB 1)
  rw [div_le_div_iff₀ hDen' hDen]
  have hStep1 : 100 * (fUB' - fLB') * max fUB 1 ≤ 100 * (fUB' - fLB) * max fUB 1 := by
    have : fUB' - fLB' ≤ fUB' - fLB := by linarith
    nlinarith [hDen.le]
  refine hStep1.trans ?_
  rcases le_or_gt fUB 1 with hU1 | h1U
  · rw [max_eq_right hU1, max_eq_right (hUB.trans hU1)]; linarith
  · rcases le_or_gt fUB' 1 with hU'1 | h1U'
    · rw [max_eq_left h1U.le, max_eq_right hU'1]; nlinarith
    · rw [max_eq_left h1U.le, max_eq_left h1U'.le]; nlinarith

end OptimalityGap

/-! ### 2. Algorithm 1 stopping condition and outer iteration record -/

section ControlStep

variable {N Ω K : ℕ}

/-- Stopping condition of the lower-layer consensus ADMM loop in Algorithm 1: either primal or
dual residual squared norm meets its threshold, or `maxI < i`. -/
def IsAdmmStop (rPSq rDSq εPThr εDThr : ℝ) (i maxI : ℕ) : Prop :=
  (rPSq ≤ εPThr ∨ rDSq ≤ εDThr) ∨ maxI < i
lemma isAdmmStop_def (rPSq rDSq εPThr εDThr : ℝ) (i maxI : ℕ) : IsAdmmStop rPSq rDSq εPThr
    εDThr i maxI = ((rPSq ≤ εPThr ∨ rDSq ≤ εDThr) ∨ maxI < i) := by rfl
@[simp, grind =] lemma isAdmmStop_iff {rPSq rDSq εPThr εDThr : ℝ} {i maxI : ℕ} : IsAdmmStop rPSq
    rDSq εPThr εDThr i maxI ↔ (rPSq ≤ εPThr ∨ rDSq ≤ εDThr) ∨ maxI < i := by exact Iff.rfl
/-- `IsAdmmStop` is the exact logical negation of the Algorithm 1 inner `while` loop guard. -/
theorem isAdmmStop_iff_not_while {rPSq rDSq εPThr εDThr : ℝ} {i maxI : ℕ} :
    IsAdmmStop rPSq rDSq εPThr εDThr i maxI ↔ ¬ (εPThr < rPSq ∧ εDThr < rDSq ∧ i ≤ maxI) := by
  rw [isAdmmStop_iff]; constructor
  · rintro ((hP | hD) | hI) ⟨hP', hD', hI'⟩ <;> linarith
  · intro hNot; by_cases hI : maxI < i
    · exact Or.inr hI
    · by_cases hP : rPSq ≤ εPThr
      · exact Or.inl (Or.inl hP)
      · by_cases hD : rDSq ≤ εDThr
        · exact Or.inl (Or.inr hD)
        · exact absurd ⟨lt_of_not_ge hP, lt_of_not_ge hD, Nat.le_of_not_lt hI⟩ hNot
/-- Stopping condition of the outer temporal-aggregation loop in Algorithm 1: either the
optimality gap meets `εThr` or `maxJ < j`. -/
def IsOuterStop (ε εThr : ℝ) (j maxJ : ℕ) : Prop := ε ≤ εThr ∨ maxJ < j
lemma isOuterStop_def (ε εThr : ℝ) (j maxJ : ℕ) :
    IsOuterStop ε εThr j maxJ = (ε ≤ εThr ∨ maxJ < j) := by rfl
@[simp, grind =] lemma isOuterStop_iff {ε εThr : ℝ} {j maxJ : ℕ} :
    IsOuterStop ε εThr j maxJ ↔ ε ≤ εThr ∨ maxJ < j := by exact Iff.rfl

/-- Record of a single outer iteration of Algorithm 1: cluster count `R` (`0 < R`), partition
`clusters`, inner ADMM trajectories `admmSeq` and `admmScens`, termination index `innerI`, and
fixed-first-stage full-scale feasible decision `zFeas`. -/
@[ext]
structure ControlOuterStep (N Ω K : ℕ) where
  /-- Number of representative temporal clusters `R`. -/
  R : ℕ
  /-- Positivity of the cluster count `0 < R`. -/
  hr : 0 < R
  /-- Chronological partition `K_r ⊆ Fin K`. -/
  clusters : Fin R → Finset (Fin K)
  /-- Inner ADMM iterate sequence. -/
  admmSeq : ℕ → AdmmIterate N Ω
  /-- Inner ADMM scenario subproblem minimizer sequence. -/
  admmScens : ℕ → Fin Ω → AggregatedScenarioDecision N R
  /-- Inner ADMM termination iteration index `i`. -/
  innerI : ℕ
  /-- Feasible full-scale decision `z^{\mathrm{f}}` for the fixed first-stage controls. -/
  zFeas : FullScaleDecision N Ω K

/-- First-stage hydropower control action `u^{\mathrm{h}}` extracted at `step.innerI`. -/
noncomputable def ControlOuterStep.uH (step : ControlOuterStep N Ω K) : Fin N → ℝ × ℝ :=
  (step.admmSeq step.innerI).uH
lemma ControlOuterStep.uH_def : (ControlOuterStep.uH (N := N) (Ω := Ω) (K := K)) =
    fun step ↦ (step.admmSeq step.innerI).uH := by rfl
@[simp, grind =] lemma ControlOuterStep.uH_apply (step : ControlOuterStep N Ω K) :
    step.uH = (step.admmSeq step.innerI).uH := by rfl
/-- First-stage vRES control action `u^{\mathrm{vRES}}` extracted at `step.innerI`. -/
noncomputable def ControlOuterStep.uVRES (step : ControlOuterStep N Ω K) : ℝ × ℝ :=
  (step.admmSeq step.innerI).uVRES
lemma ControlOuterStep.uVRES_def : (ControlOuterStep.uVRES (N := N) (Ω := Ω) (K := K)) =
    fun step ↦ (step.admmSeq step.innerI).uVRES := by rfl
@[simp, grind =] lemma ControlOuterStep.uVRES_apply (step : ControlOuterStep N Ω K) :
    step.uVRES = (step.admmSeq step.innerI).uVRES := by rfl
/-- Outer-step lower bound `F^{\mathrm{LB}}` obtained from ADMM Step VI at `step.innerI`. -/
noncomputable def ControlOuterStep.lowerBound (d : CascadeDispatch N Ω K)
    (step : ControlOuterStep N Ω K) : ℝ :=
  admmLagrangianLB d step.clusters step.hr
    (step.admmSeq step.innerI).lamH (step.admmSeq step.innerI).lamVRES
lemma ControlOuterStep.lowerBound_def (d : CascadeDispatch N Ω K) :
    ControlOuterStep.lowerBound d = fun step : ControlOuterStep N Ω K ↦
      admmLagrangianLB d step.clusters step.hr
        (step.admmSeq step.innerI).lamH (step.admmSeq step.innerI).lamVRES := by rfl
@[simp, grind =] lemma ControlOuterStep.lowerBound_apply (d : CascadeDispatch N Ω K)
    (step : ControlOuterStep N Ω K) : step.lowerBound d = admmLagrangianLB d step.clusters
      step.hr (step.admmSeq step.innerI).lamH (step.admmSeq step.innerI).lamVRES := by rfl
/-- Outer-step upper bound `F^{\mathrm{UB}} = F(z^{\mathrm{f}})`. -/
noncomputable def ControlOuterStep.upperBound (d : CascadeDispatch N Ω K)
    (step : ControlOuterStep N Ω K) : ℝ := fullScaleObj d step.zFeas
lemma ControlOuterStep.upperBound_def (d : CascadeDispatch N Ω K) :
    ControlOuterStep.upperBound d = fun step : ControlOuterStep N Ω K ↦
      fullScaleObj d step.zFeas := by rfl
@[simp, grind =] lemma ControlOuterStep.upperBound_apply (d : CascadeDispatch N Ω K)
    (step : ControlOuterStep N Ω K) : step.upperBound d = fullScaleObj d step.zFeas := by rfl
/-- Outer-step relative optimality gap `\epsilon`. -/
noncomputable def ControlOuterStep.gap (d : CascadeDispatch N Ω K)
    (step : ControlOuterStep N Ω K) : ℝ := optimalityGap (step.upperBound d) (step.lowerBound d)
lemma ControlOuterStep.gap_def (d : CascadeDispatch N Ω K) : ControlOuterStep.gap d =
    fun step : ControlOuterStep N Ω K ↦
      optimalityGap (step.upperBound d) (step.lowerBound d) := by rfl
@[simp, grind =] lemma ControlOuterStep.gap_apply (d : CascadeDispatch N Ω K)
    (step : ControlOuterStep N Ω K) :
    step.gap d = optimalityGap (step.upperBound d) (step.lowerBound d) := by rfl

/-- Predicate expressing that `step` satisfies all conditions of an outer iteration of
Algorithm 1: chronological clustering with singleton endpoints (`A1`–`A2`), a well-formed ADMM
trajectory, and fixed-first-stage full-scale feasibility of `step.zFeas`. -/
def IsControlOuterStep (d : CascadeDispatch N Ω K) (τ μ ρ₀ : ℝ)
    (step : ControlOuterStep N Ω K) : Prop :=
  IsChronologicalPartition step.clusters ∧ HasSingletonEndpoints step.clusters ∧
    AdmmSequence d step.clusters step.hr τ μ ρ₀ step.admmSeq step.admmScens ∧
    IsFixedFirstStageFeasible d step.uH step.uVRES step.zFeas
lemma isControlOuterStep_def (d : CascadeDispatch N Ω K) (τ μ ρ₀ : ℝ)
    (step : ControlOuterStep N Ω K) : IsControlOuterStep d τ μ ρ₀ step =
      (IsChronologicalPartition step.clusters ∧ HasSingletonEndpoints step.clusters ∧
        AdmmSequence d step.clusters step.hr τ μ ρ₀ step.admmSeq step.admmScens ∧
        IsFixedFirstStageFeasible d step.uH step.uVRES step.zFeas) := by rfl
@[simp, grind =] lemma isControlOuterStep_iff {d : CascadeDispatch N Ω K} {τ μ ρ₀ : ℝ}
    {step : ControlOuterStep N Ω K} : IsControlOuterStep d τ μ ρ₀ step ↔
      IsChronologicalPartition step.clusters ∧ HasSingletonEndpoints step.clusters ∧
        AdmmSequence d step.clusters step.hr τ μ ρ₀ step.admmSeq step.admmScens ∧
        IsFixedFirstStageFeasible d step.uH step.uVRES step.zFeas := by exact Iff.rfl

section StepProjections
variable {d : CascadeDispatch N Ω K} {τ μ ρ₀ : ℝ} {step : ControlOuterStep N Ω K}
lemma IsControlOuterStep.chronological (h : IsControlOuterStep d τ μ ρ₀ step) :
    IsChronologicalPartition step.clusters := (isControlOuterStep_iff.mp h).1
lemma IsControlOuterStep.singletonEndpoints (h : IsControlOuterStep d τ μ ρ₀ step) :
    HasSingletonEndpoints step.clusters := (isControlOuterStep_iff.mp h).2.1
lemma IsControlOuterStep.admmSequence (h : IsControlOuterStep d τ μ ρ₀ step) :
    AdmmSequence d step.clusters step.hr τ μ ρ₀ step.admmSeq step.admmScens :=
  (isControlOuterStep_iff.mp h).2.2.1
lemma IsControlOuterStep.fixedFirstStage (h : IsControlOuterStep d τ μ ρ₀ step) :
    IsFixedFirstStageFeasible d step.uH step.uVRES step.zFeas :=
  (isControlOuterStep_iff.mp h).2.2.2
end StepProjections

/-- Outputs returned upon termination of Algorithm 1: optimal first-stage control decisions
`u^{\mathrm{h}\star}`, `u^{\mathrm{vRES}\star}`, feasible full-scale solution `z^{\mathrm{f}}`,
and objective bounds `F^{\mathrm{UB}\star}` and `F^{\mathrm{LB}\star}`. -/
@[ext]
structure ControlAlgorithmOutput (N Ω K : ℕ) where
  /-- Returned first-stage hydropower control action `u^{\mathrm{h}\star}_{n,t|t}`. -/
  uH : Fin N → ℝ × ℝ
  /-- Returned first-stage vRES control action `u^{\mathrm{vRES}\star}_{t|t}`. -/
  uVRES : ℝ × ℝ
  /-- Returned feasible full-scale dispatch solution `z^{\mathrm{f}}`. -/
  zFeas : FullScaleDecision N Ω K
  /-- Returned upper bound `F^{\mathrm{UB}\star}`. -/
  fUB : ℝ
  /-- Returned lower bound `F^{\mathrm{LB}\star}`. -/
  fLB : ℝ

/-- Builds a `ControlAlgorithmOutput` from an outer step. -/
noncomputable def ControlAlgorithmOutput.ofStep (d : CascadeDispatch N Ω K)
    (step : ControlOuterStep N Ω K) : ControlAlgorithmOutput N Ω K where
  uH := step.uH; uVRES := step.uVRES; zFeas := step.zFeas
  fUB := step.upperBound d; fLB := step.lowerBound d
lemma ControlAlgorithmOutput.ofStep_def (d : CascadeDispatch N Ω K) :
    ControlAlgorithmOutput.ofStep d = fun step : ControlOuterStep N Ω K ↦
      ⟨step.uH, step.uVRES, step.zFeas, step.upperBound d, step.lowerBound d⟩ := by rfl
@[simp, grind =] lemma ControlAlgorithmOutput.ofStep_apply (d : CascadeDispatch N Ω K)
    (step : ControlOuterStep N Ω K) : ControlAlgorithmOutput.ofStep d step =
      ⟨step.uH, step.uVRES, step.zFeas, step.upperBound d, step.lowerBound d⟩ := by rfl
/-- Terminal `ControlAlgorithmOutput` from an outer-iteration trace of length `J + 1`. -/
noncomputable def ControlAlgorithmOutput.ofTrace (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) : ControlAlgorithmOutput N Ω K :=
  ControlAlgorithmOutput.ofStep d (steps (Fin.last J))
lemma ControlAlgorithmOutput.ofTrace_def (d : CascadeDispatch N Ω K) {J : ℕ} :
    ControlAlgorithmOutput.ofTrace d (J := J) =
      fun steps ↦ ControlAlgorithmOutput.ofStep d (steps (Fin.last J)) := by rfl
@[simp, grind =] lemma ControlAlgorithmOutput.ofTrace_apply (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) : ControlAlgorithmOutput.ofTrace d steps =
      ControlAlgorithmOutput.ofStep d (steps (Fin.last J)) := by rfl
/-- Relative optimality gap of a `ControlAlgorithmOutput`. -/
noncomputable def ControlAlgorithmOutput.gap (out : ControlAlgorithmOutput N Ω K) : ℝ :=
  optimalityGap out.fUB out.fLB
lemma ControlAlgorithmOutput.gap_def :
    (ControlAlgorithmOutput.gap (N := N) (Ω := Ω) (K := K)) =
      fun out ↦ optimalityGap out.fUB out.fLB := by rfl
@[simp, grind =] lemma ControlAlgorithmOutput.gap_apply (out : ControlAlgorithmOutput N Ω K) :
    out.gap = optimalityGap out.fUB out.fLB := by rfl

end ControlStep

/-! ### 3. Single-step performance guarantees -/

section SingleStepGuarantees

variable {N Ω K : ℕ}

/-- Any valid outer step produces a full-scale feasible solution `step.zFeas`. -/
theorem controlOuterStep_feasible {d : CascadeDispatch N Ω K} {τ μ ρ₀ : ℝ}
    {step : ControlOuterStep N Ω K} (hStep : IsControlOuterStep d τ μ ρ₀ step) :
    IsFullScaleFeasible d step.zFeas :=
  isFullScaleFeasible_of_fixedFirstStage hStep.fixedFirstStage
/-- Three-tier objective bound chain for any valid outer step:
`step.lowerBound d ≤ tsaOptVal d step.clusters ≤ fullScaleOptVal d ≤ step.upperBound d`. -/
theorem controlOuterStep_bounds {d : CascadeDispatch N Ω K} {τ μ ρ₀ : ℝ}
    {step : ControlOuterStep N Ω K} (hd : IsPhysicalDispatch d) (hρ : 0 < ρ₀) (hτ : 1 < τ)
    (hStep : IsControlOuterStep d τ μ ρ₀ step) :
    step.lowerBound d ≤ tsaOptVal d step.clusters ∧
      tsaOptVal d step.clusters ≤ fullScaleOptVal d ∧ fullScaleOptVal d ≤ step.upperBound d := by
  have hFeas : IsFullScaleFeasible d step.zFeas := controlOuterStep_feasible hStep
  have hFullNe : (fullScaleFeasibleSet d).Nonempty :=
    ⟨step.zFeas, mem_fullScaleFeasibleSet_iff.mpr hFeas⟩
  obtain ⟨hTsaFeas, _⟩ :=
    proposition_main_result hd hStep.chronological hStep.singletonEndpoints hFeas
  have hTsaNe : (tsaFeasibleSet d step.clusters).Nonempty :=
    ⟨aggregateDecision step.clusters hStep.chronological.nonempty step.zFeas,
      mem_tsaFeasibleSet_iff.mpr hTsaFeas⟩
  have hLB : step.lowerBound d ≤ tsaOptVal d step.clusters := by
    rw [ControlOuterStep.lowerBound_apply]
    exact admmLagrangianLB_le_tsaOptVal step.hr
      (isTsaDualBalanced_of_admmSequence hStep.admmSequence step.innerI)
      (bddBelow_admmLagrangianSubproblem_of_admmSequence hρ hτ hd.pi_nonneg
        hStep.admmSequence step.innerI) hTsaNe
  have hMid : tsaOptVal d step.clusters ≤ fullScaleOptVal d :=
    tsaOptVal_le_fullScaleOptVal hd hStep.chronological hStep.singletonEndpoints hFullNe
  have hUB : fullScaleOptVal d ≤ step.upperBound d := by
    rw [ControlOuterStep.upperBound_apply]
    exact fullScaleOptVal_le_of_fixedFirstStage hd.pi_nonneg hStep.fixedFirstStage
  exact ⟨hLB, hMid, hUB⟩
/-- Full-scale sandwich `F^{\mathrm{LB}} \le F^\star \le F^{\mathrm{UB}}` for any outer step. -/
theorem controlOuterStep_sandwich {d : CascadeDispatch N Ω K} {τ μ ρ₀ : ℝ}
    {step : ControlOuterStep N Ω K} (hd : IsPhysicalDispatch d) (hρ : 0 < ρ₀) (hτ : 1 < τ)
    (hStep : IsControlOuterStep d τ μ ρ₀ step) :
    step.lowerBound d ≤ fullScaleOptVal d ∧ fullScaleOptVal d ≤ step.upperBound d := by
  obtain ⟨hLB, hMid, hUB⟩ := controlOuterStep_bounds hd hρ hτ hStep; exact ⟨hLB.trans hMid, hUB⟩
/-- Combined feasibility, sandwich, nonnegative optimality gap, and suboptimality certificate for
any valid outer step of Algorithm 1 (`\label{subsec:obj_fun_bounds}`, Figure 1). -/
theorem controlOuterStep_performance_guarantee {d : CascadeDispatch N Ω K} {τ μ ρ₀ : ℝ}
    {step : ControlOuterStep N Ω K} (hd : IsPhysicalDispatch d) (hρ : 0 < ρ₀) (hτ : 1 < τ)
    (hStep : IsControlOuterStep d τ μ ρ₀ step) :
    IsFullScaleFeasible d step.zFeas ∧
      step.lowerBound d ≤ fullScaleOptVal d ∧ fullScaleOptVal d ≤ step.upperBound d ∧
      0 ≤ step.gap d ∧
      fullScaleObj d step.zFeas - fullScaleOptVal d ≤
        (step.gap d / 100) * max (step.upperBound d) 1 := by
  have hFeas : IsFullScaleFeasible d step.zFeas := controlOuterStep_feasible hStep
  obtain ⟨hLB, hUB⟩ := controlOuterStep_sandwich hd hρ hτ hStep
  have hGapNonneg : 0 ≤ step.gap d := by
    rw [ControlOuterStep.gap_apply]; exact optimalityGap_nonneg (hLB.trans hUB)
  have hSubOpt : fullScaleObj d step.zFeas - fullScaleOptVal d ≤
      (step.gap d / 100) * max (step.upperBound d) 1 := by
    rw [ControlOuterStep.gap_apply, ← ControlOuterStep.upperBound_apply d step]
    exact sub_opt_le_optimalityGap_mul hLB
  exact ⟨hFeas, hLB, hUB, hGapNonneg, hSubOpt⟩
/-- Certified `\epsilon^{\mathrm{thr}}`-suboptimality when `step.gap d ≤ εThr`. -/
theorem controlOuterStep_certified_eps {d : CascadeDispatch N Ω K} {τ μ ρ₀ εThr : ℝ}
    {step : ControlOuterStep N Ω K} (hd : IsPhysicalDispatch d) (hρ : 0 < ρ₀) (hτ : 1 < τ)
    (hStep : IsControlOuterStep d τ μ ρ₀ step) (hGap : step.gap d ≤ εThr) :
    (fullScaleObj d step.zFeas - fullScaleOptVal d ≤
        (εThr / 100) * max (step.upperBound d) 1) ∧
      (1 ≤ step.upperBound d →
        (fullScaleObj d step.zFeas - fullScaleOptVal d) / step.upperBound d ≤ εThr / 100) := by
  have hLB := (controlOuterStep_sandwich hd hρ hτ hStep).1
  rw [ControlOuterStep.gap_apply] at hGap; rw [← ControlOuterStep.upperBound_apply d step]
  exact ⟨sub_opt_le_of_optimalityGap_le hLB hGap,
    fun h1 ↦ rel_gap_le_of_optimalityGap_le hLB h1 hGap⟩

end SingleStepGuarantees

/-! ### 4. Multi-iteration trace and running best-bounds envelope (Figure 1) -/

section MultiIterationEnvelope

variable {N Ω K : ℕ}

/-- Best (largest) lower bound observed over outer iterations `0 ≤ j' ≤ j`. -/
noncomputable def runningBestLB (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) (j : Fin (J + 1)) : ℝ :=
  (Finset.Iic j).sup' ⟨j, Finset.mem_Iic.mpr le_rfl⟩ fun j' ↦ (steps j').lowerBound d
lemma runningBestLB_def (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) : runningBestLB d steps = fun j ↦
      (Finset.Iic j).sup' ⟨j, Finset.mem_Iic.mpr le_rfl⟩ fun j' ↦ (steps j').lowerBound d := by
  rfl
@[simp, grind =] lemma runningBestLB_apply (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) (j : Fin (J + 1)) : runningBestLB d steps j =
      (Finset.Iic j).sup' ⟨j, Finset.mem_Iic.mpr le_rfl⟩ fun j' ↦ (steps j').lowerBound d := by
  rfl
/-- Best (smallest) upper bound observed over outer iterations `0 ≤ j' ≤ j`. -/
noncomputable def runningBestUB (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) (j : Fin (J + 1)) : ℝ :=
  (Finset.Iic j).inf' ⟨j, Finset.mem_Iic.mpr le_rfl⟩ fun j' ↦ (steps j').upperBound d
lemma runningBestUB_def (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) : runningBestUB d steps = fun j ↦
      (Finset.Iic j).inf' ⟨j, Finset.mem_Iic.mpr le_rfl⟩ fun j' ↦ (steps j').upperBound d := by
  rfl
@[simp, grind =] lemma runningBestUB_apply (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) (j : Fin (J + 1)) : runningBestUB d steps j =
      (Finset.Iic j).inf' ⟨j, Finset.mem_Iic.mpr le_rfl⟩ fun j' ↦ (steps j').upperBound d := by
  rfl
/-- Relative optimality gap formed from the running best upper and lower bounds up to `j`. -/
noncomputable def runningBestGap (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) (j : Fin (J + 1)) : ℝ :=
  optimalityGap (runningBestUB d steps j) (runningBestLB d steps j)
lemma runningBestGap_def (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) : runningBestGap d steps =
      fun j ↦ optimalityGap (runningBestUB d steps j) (runningBestLB d steps j) := by rfl
@[simp, grind =] lemma runningBestGap_apply (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) (j : Fin (J + 1)) : runningBestGap d steps j =
      optimalityGap (runningBestUB d steps j) (runningBestLB d steps j) := by rfl

/-- Every earlier lower bound `j' ≤ j` is bounded above by `runningBestLB d steps j`. -/
theorem lowerBound_le_runningBestLB (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) {j' j : Fin (J + 1)} (hle : j' ≤ j) :
    (steps j').lowerBound d ≤ runningBestLB d steps j :=
  Finset.le_sup' (fun k ↦ (steps k).lowerBound d) (Finset.mem_Iic.mpr hle)
/-- `runningBestUB d steps j` is bounded above by every earlier upper bound `j' ≤ j`. -/
theorem runningBestUB_le_upperBound (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) {j' j : Fin (J + 1)} (hle : j' ≤ j) :
    runningBestUB d steps j ≤ (steps j').upperBound d :=
  Finset.inf'_le (fun k ↦ (steps k).upperBound d) (Finset.mem_Iic.mpr hle)
/-- `runningBestLB d steps` is monotone nondecreasing in `j` (Figure 1). -/
theorem runningBestLB_monotone (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) : Monotone (runningBestLB d steps) := by
  intro j₁ j₂ hle; rw [runningBestLB_apply]
  exact Finset.sup'_le _ _ fun j' hj' ↦
    lowerBound_le_runningBestLB d steps ((Finset.mem_Iic.mp hj').trans hle)
/-- `runningBestUB d steps` is antitone nonincreasing in `j` (Figure 1). -/
theorem runningBestUB_antitone (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) : Antitone (runningBestUB d steps) := by
  intro j₁ j₂ hle; rw [runningBestUB_apply]
  exact Finset.le_inf' _ _ fun j' hj' ↦
    runningBestUB_le_upperBound d steps ((Finset.mem_Iic.mp hj').trans hle)
/-- Nonincreasing monotonicity of `runningBestGap d steps` on `j₁ ≤ j₂` once `0 ≤ runningBestLB d
steps j₁`. -/
theorem runningBestGap_antitone (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) {j₁ j₂ : Fin (J + 1)}
    (hNonneg : 0 ≤ runningBestLB d steps j₁) (hle : j₁ ≤ j₂) :
    runningBestGap d steps j₂ ≤ runningBestGap d steps j₁ :=
  optimalityGap_mono hNonneg (runningBestLB_monotone d steps hle)
    (runningBestUB_antitone d steps hle)
/-- The running best lower bound up to `j` remains below `fullScaleOptVal d`. -/
theorem runningBestLB_le_fullScaleOptVal {d : CascadeDispatch N Ω K} {τ μ ρ₀ : ℝ} {J : ℕ}
    {steps : Fin (J + 1) → ControlOuterStep N Ω K} (hd : IsPhysicalDispatch d) (hρ : 0 < ρ₀)
    (hτ : 1 < τ) {j : Fin (J + 1)}
    (hSteps : ∀ j' ≤ j, IsControlOuterStep d τ μ ρ₀ (steps j')) :
    runningBestLB d steps j ≤ fullScaleOptVal d := by
  rw [runningBestLB_apply]
  exact Finset.sup'_le _ _ fun j' hj' ↦
    (controlOuterStep_sandwich hd hρ hτ (hSteps j' (Finset.mem_Iic.mp hj'))).1
/-- `fullScaleOptVal d` remains below the running best upper bound up to `j`. -/
theorem fullScaleOptVal_le_runningBestUB {d : CascadeDispatch N Ω K} {τ μ ρ₀ : ℝ} {J : ℕ}
    {steps : Fin (J + 1) → ControlOuterStep N Ω K} (hd : IsPhysicalDispatch d) (hρ : 0 < ρ₀)
    (hτ : 1 < τ) {j : Fin (J + 1)}
    (hSteps : ∀ j' ≤ j, IsControlOuterStep d τ μ ρ₀ (steps j')) :
    fullScaleOptVal d ≤ runningBestUB d steps j := by
  rw [runningBestUB_apply]
  exact Finset.le_inf' _ _ fun j' hj' ↦
    (controlOuterStep_sandwich hd hρ hτ (hSteps j' (Finset.mem_Iic.mp hj'))).2
/-- Existence of an incumbent outer iteration `jBest ≤ j` attaining `runningBestUB d steps j`. -/
theorem exists_incumbent_runningBestUB (d : CascadeDispatch N Ω K) {J : ℕ}
    (steps : Fin (J + 1) → ControlOuterStep N Ω K) (j : Fin (J + 1)) :
    ∃ jBest ≤ j, runningBestUB d steps j = (steps jBest).upperBound d := by
  rw [runningBestUB_apply]
  obtain ⟨jBest, hjBest, hEq⟩ := Finset.exists_mem_eq_inf'
    ⟨j, Finset.mem_Iic.mpr le_rfl⟩ (fun j' ↦ (steps j').upperBound d)
  exact ⟨jBest, Finset.mem_Iic.mp hjBest, hEq⟩
/-- Envelope performance guarantee for the running best bounds at outer iteration `j`:
`runningBestLB ≤ F^\star ≤ runningBestUB`, nonnegative gap, suboptimality bound, and existence
of a feasible full-scale incumbent attaining `runningBestUB`. -/
theorem runningBest_performance_guarantee {d : CascadeDispatch N Ω K} {τ μ ρ₀ : ℝ} {J : ℕ}
    {steps : Fin (J + 1) → ControlOuterStep N Ω K} (hd : IsPhysicalDispatch d) (hρ : 0 < ρ₀)
    (hτ : 1 < τ) {j : Fin (J + 1)}
    (hSteps : ∀ j' ≤ j, IsControlOuterStep d τ μ ρ₀ (steps j')) :
    runningBestLB d steps j ≤ fullScaleOptVal d ∧
      fullScaleOptVal d ≤ runningBestUB d steps j ∧ 0 ≤ runningBestGap d steps j ∧
      runningBestUB d steps j - fullScaleOptVal d ≤
        (runningBestGap d steps j / 100) * max (runningBestUB d steps j) 1 ∧
      ∃ jBest ≤ j, IsFullScaleFeasible d (steps jBest).zFeas ∧
        fullScaleObj d (steps jBest).zFeas = runningBestUB d steps j := by
  have hLB := runningBestLB_le_fullScaleOptVal hd hρ hτ hSteps
  have hUB := fullScaleOptVal_le_runningBestUB hd hρ hτ hSteps
  have hGapNonneg : 0 ≤ runningBestGap d steps j := by
    rw [runningBestGap_apply]; exact optimalityGap_nonneg (hLB.trans hUB)
  have hSubOpt : runningBestUB d steps j - fullScaleOptVal d ≤
      (runningBestGap d steps j / 100) * max (runningBestUB d steps j) 1 := by
    rw [runningBestGap_apply]; exact sub_opt_le_optimalityGap_mul hLB
  obtain ⟨jBest, hjBest, hEq⟩ := exists_incumbent_runningBestUB d steps j
  refine ⟨hLB, hUB, hGapNonneg, hSubOpt, jBest, hjBest,
    controlOuterStep_feasible (hSteps jBest hjBest), ?_⟩
  rw [← ControlOuterStep.upperBound_apply d (steps jBest), hEq]
/-- Certified `\epsilon^{\mathrm{thr}}`-suboptimality for the running best-bounds envelope. -/
theorem runningBest_certified_eps {d : CascadeDispatch N Ω K} {τ μ ρ₀ εThr : ℝ} {J : ℕ}
    {steps : Fin (J + 1) → ControlOuterStep N Ω K} (hd : IsPhysicalDispatch d) (hρ : 0 < ρ₀)
    (hτ : 1 < τ) {j : Fin (J + 1)}
    (hSteps : ∀ j' ≤ j, IsControlOuterStep d τ μ ρ₀ (steps j'))
    (hGap : runningBestGap d steps j ≤ εThr) :
    (runningBestUB d steps j - fullScaleOptVal d ≤
        (εThr / 100) * max (runningBestUB d steps j) 1) ∧
      (1 ≤ runningBestUB d steps j →
        (runningBestUB d steps j - fullScaleOptVal d) / runningBestUB d steps j ≤
          εThr / 100) := by
  have hLB := runningBestLB_le_fullScaleOptVal hd hρ hτ hSteps
  rw [runningBestGap_apply] at hGap
  exact ⟨sub_opt_le_of_optimalityGap_le hLB hGap,
    fun h1 ↦ rel_gap_le_of_optimalityGap_le hLB h1 hGap⟩
/-- Performance guarantee for the terminal `ControlAlgorithmOutput.ofTrace d steps` produced by
Algorithm 1 after outer iterations `0, ..., J`. -/
theorem controlTrace_terminal_guarantee {d : CascadeDispatch N Ω K} {τ μ ρ₀ : ℝ} {J : ℕ}
    {steps : Fin (J + 1) → ControlOuterStep N Ω K} (hd : IsPhysicalDispatch d) (hρ : 0 < ρ₀)
    (hτ : 1 < τ) (hSteps : ∀ j : Fin (J + 1), IsControlOuterStep d τ μ ρ₀ (steps j)) :
    let out := ControlAlgorithmOutput.ofTrace d steps
    IsFullScaleFeasible d out.zFeas ∧
      out.fLB ≤ fullScaleOptVal d ∧ fullScaleOptVal d ≤ out.fUB ∧ 0 ≤ out.gap ∧
      fullScaleObj d out.zFeas - fullScaleOptVal d ≤ (out.gap / 100) * max out.fUB 1 :=
  controlOuterStep_performance_guarantee hd hρ hτ (hSteps (Fin.last J))
/-- Certified `\epsilon^{\mathrm{thr}}`-suboptimality for `ControlAlgorithmOutput.ofTrace`. -/
theorem controlTrace_terminal_certified_eps {d : CascadeDispatch N Ω K} {τ μ ρ₀ εThr : ℝ}
    {J : ℕ} {steps : Fin (J + 1) → ControlOuterStep N Ω K} (hd : IsPhysicalDispatch d)
    (hρ : 0 < ρ₀) (hτ : 1 < τ)
    (hSteps : ∀ j : Fin (J + 1), IsControlOuterStep d τ μ ρ₀ (steps j))
    (hGap : (ControlAlgorithmOutput.ofTrace d steps).gap ≤ εThr) :
    let out := ControlAlgorithmOutput.ofTrace d steps
    (fullScaleObj d out.zFeas - fullScaleOptVal d ≤ (εThr / 100) * max out.fUB 1) ∧
      (1 ≤ out.fUB → (fullScaleObj d out.zFeas - fullScaleOptVal d) / out.fUB ≤ εThr / 100) :=
  controlOuterStep_certified_eps hd hρ hτ (hSteps (Fin.last J)) hGap

end MultiIterationEnvelope

end Papers.arxiv_2510_11998
