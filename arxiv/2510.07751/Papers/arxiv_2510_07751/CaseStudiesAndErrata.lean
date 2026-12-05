module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoze Li, Junhao Wu, Zhibin Deng,
   "Variable aggregation-based formulations for pumped storage hydro model in the day-ahead unit
   commitment problem", arXiv:2510.07751, https://arxiv.org/abs/2510.07751v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07751.AggregatedPsh
public import Papers.arxiv_2510_07751.PresolvedPsh

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Case Studies, Illustrative Examples, and Source Discrepancies

Formalization of the Section 3.2 illustrative examples, Section 4 case-study unit and reservoir
parameters (Tables 1, 2, and 3; Equations `(34)` and `(35)`), common-point interval count bounds,
non-degenerate multi-unit day-ahead unit commitment witnesses across all three formulations, and
formal counterexamples with repaired statements for source discrepancies in Li, Wu, and Deng
(`arXiv:2510.07751`) under standard Lean axioms.

## Main declarations

- **Case-study parameters and interval count bounds**:
  `Papers.arxiv_2510_07751.table1Unit`, `Papers.arxiv_2510_07751.table2Reservoir`,
  `Papers.arxiv_2510_07751.table3Units`,
  `Papers.arxiv_2510_07751.table1_mergedGen_length_le`,
  `Papers.arxiv_2510_07751.table1_mergedPump_length_le`,
  `Papers.arxiv_2510_07751.table3_mergedGen_length_le`,
  `Papers.arxiv_2510_07751.table3_mergedPump_length_le`.
- **Erratum 1 (omitted mode-count nonnegativity and Equation `(34)` upper bound)**:
  `Papers.arxiv_2510_07751.exists_literalAggregated_not_recoverable`,
  `Papers.arxiv_2510_07751.table1_isLiteralAggregated_iff_isAggregated`,
  `Papers.arxiv_2510_07751.IsLiteralEx34AggregatedFeasible`,
  `Papers.arxiv_2510_07751.exists_literalEx34_not_recoverable`.
- **Erratum 2 (misprinted selector indicators in Equation `(35)`)**:
  `Papers.arxiv_2510_07751.IsLiteralEx35PresolvedFeasible`,
  `Papers.arxiv_2510_07751.IsEx35PresolvedFeasible`,
  `Papers.arxiv_2510_07751.literalEx35_pumping_impossible`,
  `Papers.arxiv_2510_07751.exists_ex35_pumping_feasible`,
  `Papers.arxiv_2510_07751.exists_ex35_pumping_feasible_two_period`.
- **Joint day-ahead unit commitment non-vacuity witness**:
  `Papers.arxiv_2510_07751.exists_nontrivial_uc_feasible_all_three`.

## Source correspondence

- Section 3.2:
  - Table 1 -> `table1Unit`, `table1_mergedGen_length_le`,
    `table1_mergedPump_length_le`.
  - Table 2 -> `table2Reservoir`.
  - Equation `(34)` -> `IsLiteralEx34AggregatedFeasible`,
    `exists_literalEx34_not_recoverable`.
  - Equation `(35)` -> `IsLiteralEx35PresolvedFeasible`,
    `IsEx35PresolvedFeasible`, `literalEx35_pumping_impossible`,
    `exists_ex35_pumping_feasible`, `exists_ex35_pumping_feasible_two_period`.
- Section 4.2: Table 3 -> `table3Units`, `table3_mergedGen_length_le`,
  `table3_mergedPump_length_le`.

## Formalization Notes

- Equation `(19)` in Section 3.1 omits explicit nonnegativity bounds on the integer unit-mode
  counts `U^{\mathrm{gen}}_{r,t}, U^{\mathrm{pump}}_{r,t}, U^{\mathrm{off}}_{r,t}`. On fixed-speed
  pumping units (`\underline{p}^{\mathrm{pump}}_r = \bar{p}^{\mathrm{pump}}_r`), this admits
  negative pumping counts (`exists_literalAggregated_not_recoverable`). On `table1Unit`, strict
  power intervals (`100 < 200` and `195 < 205`) prevent negative `U^{\mathrm{gen}}` and
  `U^{\mathrm{pump}}` in Equation `(19)` (`table1_isLiteralAggregated_iff_isAggregated`), but
  Equation `(34)` writes `U^{\mathrm{pump}}_{r,t} \le 4 w^{\mathrm{pump}}_{r,t}`
  and `U^{\mathrm{gen}}_{r,t} \le 4 w^{\mathrm{gen}}_{r,t}` with coefficient `4` instead of
  `n_r = 3` and omits `U^{\mathrm{off}}_{r,t} \ge 0`, admitting unrecoverable schedules with
  `U^{\mathrm{pump}}_{r,t} = 4` and `U^{\mathrm{off}}_{r,t} = -1`
  (`exists_literalEx34_not_recoverable`).
- Equation `(35)` in Section 3.2 writes the upper bounds of the three pumping
  intervals using `z^{\mathrm{gen}}_{r,t,1}`, `z^{\mathrm{gen}}_{r,t,2}`, and
  `z^{\mathrm{gen}}_{r,t,3}` instead of `z^{\mathrm{pump}}_{r,t,1}`, `z^{\mathrm{pump}}_{r,t,2}`,
  and `z^{\mathrm{pump}}_{r,t,3}` (where only one generating interval `k'_r = 1` exists). Combined
  with plant-level mutual exclusivity `w^{\mathrm{pump}}_{r,t} + w^{\mathrm{gen}}_{r,t} \le 1`,
  this forces `w^{\mathrm{pump}}_{r,t} = 0` in every period (`literalEx35_pumping_impossible`),
  whereas replacing `z^{\mathrm{gen}}` by `z^{\mathrm{pump}}` restores pumping feasibility
  (`exists_ex35_pumping_feasible`).
-/

@[expose] public section

namespace Papers.arxiv_2510_07751

/-! ### Case-study parameters (Tables 1, 2, 3) and interval count bounds -/

/-- Benchmark identical PSH unit parameters: generating range `[100, 200]` MW, pumping range
`[195, 205]` MW, and efficiencies `alpha = beta = 0.9`. -/
noncomputable def table1Unit : PshUnit := ⟨100, 200, 195, 205, 9 / 10, 9 / 10⟩

theorem table1Unit_def : table1Unit = ⟨100, 200, 195, 205, 9 / 10, 9 / 10⟩ := rfl

/-- Benchmark reservoir parameters: SOC bounds `[1000, 3500]` MWh and initial/final SOC
`2600` MWh. -/
def table2Reservoir : Reservoir := ⟨1000, 3500, 2600, 2600⟩

theorem table2Reservoir_def : table2Reservoir = ⟨1000, 3500, 2600, 2600⟩ := rfl

/-- Benchmark family of four nonidentical PSH units sharing efficiencies `alpha = beta = 0.9`. -/
noncomputable def table3Units : Fin 4 → PshUnit
  | ⟨0, _⟩ => ⟨95, 195, 195, 205, 9 / 10, 9 / 10⟩
  | ⟨1, _⟩ => ⟨100, 200, 193, 208, 9 / 10, 9 / 10⟩
  | ⟨2, _⟩ => ⟨105, 205, 192, 204, 9 / 10, 9 / 10⟩
  | ⟨3, _⟩ => ⟨110, 210, 197, 210, 9 / 10, 9 / 10⟩

@[simp]
theorem table3Units_zero : table3Units 0 = ⟨95, 195, 195, 205, 9 / 10, 9 / 10⟩ := rfl

@[simp]
theorem table3Units_one : table3Units 1 = ⟨100, 200, 193, 208, 9 / 10, 9 / 10⟩ := rfl

@[simp]
theorem table3Units_two : table3Units 2 = ⟨105, 205, 192, 204, 9 / 10, 9 / 10⟩ := rfl

@[simp]
theorem table3Units_three : table3Units 3 = ⟨110, 210, 197, 210, 9 / 10, 9 / 10⟩ := rfl

/-- Common-point interval count bound for 3 identical `table1Unit` units in generating mode. -/
theorem table1_mergedGen_length_le :
    (mergedGenIntervals (fun _ : Fin 3 ↦ table1Unit)).length ≤ 3 := by
  simpa using length_mergedGenIntervals_le_card_of_common_point
    (fun _ : Fin 3 ↦ table1Unit) ⟨150, fun _ ↦ by rw [table1Unit_def]; norm_num⟩

/-- Common-point interval count bound for 3 identical `table1Unit` units in pumping mode. -/
theorem table1_mergedPump_length_le :
    (mergedPumpIntervals (fun _ : Fin 3 ↦ table1Unit)).length ≤ 3 := by
  simpa using length_mergedPumpIntervals_le_card_of_common_point
    (fun _ : Fin 3 ↦ table1Unit) ⟨200, fun _ ↦ by rw [table1Unit_def]; norm_num⟩

/-- Common-point interval count bound for the 4 nonidentical `table3Units` in generating mode. -/
theorem table3_mergedGen_length_le :
    (mergedGenIntervals table3Units).length ≤ 4 := by
  simpa using length_mergedGenIntervals_le_card_of_common_point
    table3Units ⟨150, fun g ↦ by fin_cases g <;> simp <;> norm_num⟩

/-- Common-point interval count bound for the 4 nonidentical `table3Units` in pumping mode. -/
theorem table3_mergedPump_length_le :
    (mergedPumpIntervals table3Units).length ≤ 4 := by
  simpa using length_mergedPumpIntervals_le_card_of_common_point
    table3Units ⟨200, fun g ↦ by fin_cases g <;> simp <;> norm_num⟩

/-! ### Erratum 1: omitted mode-count nonnegativity and Equation (34) upper bound -/

/-- Counterexample on a 3-unit fixed-speed-pumping plant with `table2Reservoir` over `T = 3`
periods showing that `IsLiteralAggregatedPshFeasible` admits a negative pumping-count schedule
(`uPump 0 = -1`, `uOff 0 = 4`, `pPump 0 = -200`) that is neither feasible in
`IsAggregatedPshFeasible` nor recoverable from any standard schedule. -/
theorem exists_literalAggregated_not_recoverable :
    ∃ (unit : PshUnit) (sol : AggregatedPshVars 3),
      IsLiteralAggregatedPshFeasible 3 unit table2Reservoir 0 0 sol ∧
        ¬ IsAggregatedPshFeasible 3 unit table2Reservoir 0 0 sol ∧
        ¬ ∃ v : StandardPshVars (Fin 3) 3,
          IsStandardPshFeasible (fun _ : Fin 3 ↦ unit) table2Reservoir
            (fun _ ↦ 0) (fun _ ↦ 0) v ∧ aggregatePshVars v = sol := by
  let unit : PshUnit := ⟨100, 200, 200, 200, 9 / 10, 9 / 10⟩
  let sol : AggregatedPshVars 3 :=
    { uGen := fun _ ↦ 0, uPump := ![(-1 : ℤ), 1, 0], uOff := ![(4 : ℤ), 2, 3]
      pGen := fun _ ↦ 0, pPump := ![(-200 : ℝ), 200, 0]
      soc := ![2600, 2600, 2420, 2600], wGen := fun _ ↦ 0, wPump := ![(0 : ℝ), 1, 0] }
  have hLit : IsLiteralAggregatedPshFeasible 3 unit table2Reservoir 0 0 sol := by
    have hlin : ∀ t : Fin 3,
        (sol.uGen t + sol.uPump t + sol.uOff t = 3) ∧
        (unit.pGenMin * (sol.uGen t : ℝ) ≤ sol.pGen t ∧
          sol.pGen t ≤ unit.pGenMax * (sol.uGen t : ℝ)) ∧
        (unit.pPumpMin * (sol.uPump t : ℝ) ≤ sol.pPump t ∧
          sol.pPump t ≤ unit.pPumpMax * (sol.uPump t : ℝ)) ∧
        (sol.wPump t + sol.wGen t ≤ 1) ∧
        ((sol.uPump t : ℝ) ≤ 3 * sol.wPump t ∧ (sol.uGen t : ℝ) ≤ 3 * sol.wGen t) := by
      intro t; fin_cases t <;> dsimp [unit, sol] <;> norm_num
    rw [isLiteralAggregatedPshFeasible_iff]
    refine ⟨fun t ↦ (hlin t).1, fun t ↦ (hlin t).2.1, fun t ↦ (hlin t).2.2.1,
      fun t ↦ (hlin t).2.2.2.1, fun t ↦ (hlin t).2.2.2.2,
      fun t ↦ ?_, by rw [table2Reservoir_def]; exact ⟨rfl, rfl⟩, fun t ↦ ?_,
      fun t ↦ by fin_cases t <;> exact isBinaryVal_zero,
      fun t ↦ by fin_cases t <;> first | exact isBinaryVal_zero | exact isBinaryVal_one⟩
    · fin_cases t
      · simp [prevAggPower_zero_eq, unit, sol]
      · rw [prevAggPower_succ, prevAggPower_succ]; simp [unit, sol]; norm_num
      · rw [prevAggPower_succ, prevAggPower_succ]; simp [unit, sol]; norm_num
    · fin_cases t
      · simp [prevAggPower_zero_eq, table2Reservoir_def, unit, sol]; norm_num
      · rw [prevAggPower_succ, prevAggPower_succ]; simp [table2Reservoir_def, unit, sol]; norm_num
      · rw [prevAggPower_succ, prevAggPower_succ]; simp [table2Reservoir_def, unit, sol]; norm_num
  have hNotAgg : ¬ IsAggregatedPshFeasible 3 unit table2Reservoir 0 0 sol := by
    intro hAgg
    rw [isAggregatedPshFeasible_iff] at hAgg
    have h0 := (hAgg.2 0).2.1
    dsimp [sol] at h0
    norm_num at h0
  refine ⟨unit, sol, hLit, hNotAgg, ?_⟩
  rintro ⟨v, hv, hagg⟩
  rw [← hagg] at hNotAgg
  exact hNotAgg (by simpa using isAggregatedPshFeasible_aggregatePshVars (fun _ ↦ rfl) hv)

/-- On `table1Unit`, strict power-bound widths (`100 < 200` and `195 < 205`) together with
plant-level mode exclusivity imply nonnegativity of `uGen`, `uPump`, and `uOff` automatically in
`IsLiteralAggregatedPshFeasible 3 table1Unit`. -/
theorem table1_isLiteralAggregated_iff_isAggregated {T : ℕ} (res : Reservoir)
    (pGenInit pPumpInit : ℝ) (sol : AggregatedPshVars T) :
    IsLiteralAggregatedPshFeasible 3 table1Unit res pGenInit pPumpInit sol ↔
      IsAggregatedPshFeasible 3 table1Unit res pGenInit pPumpInit sol := by
  rw [isAggregatedPshFeasible_iff]
  refine ⟨fun h ↦ ⟨h, fun t ↦ ?_⟩, And.left⟩
  rw [isLiteralAggregatedPshFeasible_iff] at h
  rcases h with ⟨hsum, hpG, hpP, hw, huw, -⟩
  have hpGt := hpG t
  have hpPt := hpP t
  have huPw := (huw t).1
  have huGw := (huw t).2
  rw [table1Unit_def] at hpGt hpPt
  dsimp only at hpGt hpPt
  norm_num at huPw huGw
  have huG_nonneg : (0 : ℝ) ≤ (sol.uGen t : ℝ) := by linarith
  have huP_nonneg : (0 : ℝ) ≤ (sol.uPump t : ℝ) := by linarith
  have hsum_cast : (sol.uGen t : ℝ) + (sol.uPump t : ℝ) + (sol.uOff t : ℝ) = 3 := by
    exact_mod_cast hsum t
  have huO_nonneg : (0 : ℝ) ≤ (sol.uOff t : ℝ) := by linarith [hw t]
  exact ⟨by exact_mod_cast huG_nonneg, by exact_mod_cast huP_nonneg,
    by exact_mod_cast huO_nonneg⟩

/-- Literal 3-unit aggregated feasibility predicate with upper-bound linking coefficient `4`
instead of `3` on `wPump` and `wGen` and no explicit nonnegativity on `uOff`. -/
def IsLiteralEx34AggregatedFeasible {T : ℕ} (res : Reservoir) (pGenInit pPumpInit : ℝ)
    (sol : AggregatedPshVars T) : Prop :=
  (∀ t : Fin T, sol.uGen t + sol.uPump t + sol.uOff t = 3) ∧
    (∀ t : Fin T, 100 * (sol.uGen t : ℝ) ≤ sol.pGen t ∧
      sol.pGen t ≤ 200 * (sol.uGen t : ℝ)) ∧
    (∀ t : Fin T, 195 * (sol.uPump t : ℝ) ≤ sol.pPump t ∧
      sol.pPump t ≤ 205 * (sol.uPump t : ℝ)) ∧
    (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
    (∀ t : Fin T, (sol.uPump t : ℝ) ≤ 4 * sol.wPump t ∧
      (sol.uGen t : ℝ) ≤ 4 * sol.wGen t) ∧
    (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
      (9 / 10 : ℝ) * prevAggPower pPumpInit sol.pPump t -
      (9 / 10 : ℝ) * prevAggPower pGenInit sol.pGen t) ∧
    (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
    (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
        (9 / 10 : ℝ) * prevAggPower pPumpInit sol.pPump t ≤ res.socMax ∧
      res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
        (9 / 10 : ℝ) * prevAggPower pGenInit sol.pGen t) ∧
    (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧ (∀ t : Fin T, IsBinaryVal (sol.wPump t))

theorem isLiteralEx34AggregatedFeasible_def {T : ℕ} (res : Reservoir) (pGenInit pPumpInit : ℝ)
    (sol : AggregatedPshVars T) :
    IsLiteralEx34AggregatedFeasible res pGenInit pPumpInit sol ↔
      (∀ t : Fin T, sol.uGen t + sol.uPump t + sol.uOff t = 3) ∧
        (∀ t : Fin T, 100 * (sol.uGen t : ℝ) ≤ sol.pGen t ∧
          sol.pGen t ≤ 200 * (sol.uGen t : ℝ)) ∧
        (∀ t : Fin T, 195 * (sol.uPump t : ℝ) ≤ sol.pPump t ∧
          sol.pPump t ≤ 205 * (sol.uPump t : ℝ)) ∧
        (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ t : Fin T, (sol.uPump t : ℝ) ≤ 4 * sol.wPump t ∧
          (sol.uGen t : ℝ) ≤ 4 * sol.wGen t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          (9 / 10 : ℝ) * prevAggPower pPumpInit sol.pPump t -
          (9 / 10 : ℝ) * prevAggPower pGenInit sol.pGen t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
            (9 / 10 : ℝ) * prevAggPower pPumpInit sol.pPump t ≤ res.socMax ∧
          res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
            (9 / 10 : ℝ) * prevAggPower pGenInit sol.pGen t) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wPump t)) := Iff.rfl

@[simp, grind =]
theorem isLiteralEx34AggregatedFeasible_iff {T : ℕ} (res : Reservoir) (pGenInit pPumpInit : ℝ)
    (sol : AggregatedPshVars T) :
    IsLiteralEx34AggregatedFeasible res pGenInit pPumpInit sol ↔
      (∀ t : Fin T, sol.uGen t + sol.uPump t + sol.uOff t = 3) ∧
        (∀ t : Fin T, 100 * (sol.uGen t : ℝ) ≤ sol.pGen t ∧
          sol.pGen t ≤ 200 * (sol.uGen t : ℝ)) ∧
        (∀ t : Fin T, 195 * (sol.uPump t : ℝ) ≤ sol.pPump t ∧
          sol.pPump t ≤ 205 * (sol.uPump t : ℝ)) ∧
        (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ t : Fin T, (sol.uPump t : ℝ) ≤ 4 * sol.wPump t ∧
          (sol.uGen t : ℝ) ≤ 4 * sol.wGen t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          (9 / 10 : ℝ) * prevAggPower pPumpInit sol.pPump t -
          (9 / 10 : ℝ) * prevAggPower pGenInit sol.pGen t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
            (9 / 10 : ℝ) * prevAggPower pPumpInit sol.pPump t ≤ res.socMax ∧
          res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
            (9 / 10 : ℝ) * prevAggPower pGenInit sol.pGen t) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wPump t)) := Iff.rfl

/-- Counterexample on `table1Unit` and `table2Reservoir` over `T = 3` periods showing that
`IsLiteralEx34AggregatedFeasible` admits `uPump 0 = 4, uOff 0 = -1, pPump 0 = 800`, which is
infeasible in `IsAggregatedPshFeasible 3 table1Unit` and unrecoverable from any 3-unit standard
schedule. -/
theorem exists_literalEx34_not_recoverable :
    ∃ sol : AggregatedPshVars 3,
      IsLiteralEx34AggregatedFeasible table2Reservoir 0 0 sol ∧
        ¬ IsAggregatedPshFeasible 3 table1Unit table2Reservoir 0 0 sol ∧
        ¬ ∃ v : StandardPshVars (Fin 3) 3,
          IsStandardPshFeasible (fun _ : Fin 3 ↦ table1Unit) table2Reservoir
            (fun _ ↦ 0) (fun _ ↦ 0) v ∧ aggregatePshVars v = sol := by
  let sol : AggregatedPshVars 3 :=
    { uGen := ![(0 : ℤ), 4, 0], uPump := ![(4 : ℤ), 0, 0], uOff := ![(-1 : ℤ), -1, 3]
      pGen := ![(0 : ℝ), 800, 0], pPump := ![(800 : ℝ), 0, 0]
      soc := ![2600, 2600, 3320, 2600], wGen := ![(0 : ℝ), 1, 0], wPump := ![(1 : ℝ), 0, 0] }
  have hLit : IsLiteralEx34AggregatedFeasible table2Reservoir 0 0 sol := by
    have hlin : ∀ t : Fin 3,
        (sol.uGen t + sol.uPump t + sol.uOff t = 3) ∧
        (100 * (sol.uGen t : ℝ) ≤ sol.pGen t ∧ sol.pGen t ≤ 200 * (sol.uGen t : ℝ)) ∧
        (195 * (sol.uPump t : ℝ) ≤ sol.pPump t ∧ sol.pPump t ≤ 205 * (sol.uPump t : ℝ)) ∧
        (sol.wPump t + sol.wGen t ≤ 1) ∧
        ((sol.uPump t : ℝ) ≤ 4 * sol.wPump t ∧ (sol.uGen t : ℝ) ≤ 4 * sol.wGen t) := by
      intro t; fin_cases t <;> dsimp [sol] <;> norm_num
    rw [isLiteralEx34AggregatedFeasible_iff]
    refine ⟨fun t ↦ (hlin t).1, fun t ↦ (hlin t).2.1, fun t ↦ (hlin t).2.2.1,
      fun t ↦ (hlin t).2.2.2.1, fun t ↦ (hlin t).2.2.2.2,
      fun t ↦ ?_, by rw [table2Reservoir_def]; exact ⟨rfl, rfl⟩, fun t ↦ ?_,
      fun t ↦ by fin_cases t <;> first | exact isBinaryVal_zero | exact isBinaryVal_one,
      fun t ↦ by fin_cases t <;> first | exact isBinaryVal_one | exact isBinaryVal_zero⟩
    · fin_cases t
      · simp [prevAggPower_zero_eq, sol]
      · rw [prevAggPower_succ, prevAggPower_succ]; simp [sol]; norm_num
      · rw [prevAggPower_succ, prevAggPower_succ]; simp [sol]; norm_num
    · fin_cases t
      · simp [prevAggPower_zero_eq, table2Reservoir_def, sol]; norm_num
      · rw [prevAggPower_succ, prevAggPower_succ]; simp [table2Reservoir_def, sol]; norm_num
      · rw [prevAggPower_succ, prevAggPower_succ]; simp [table2Reservoir_def, sol]; norm_num
  have hNotAgg : ¬ IsAggregatedPshFeasible 3 table1Unit table2Reservoir 0 0 sol := by
    intro hAgg
    rw [isAggregatedPshFeasible_iff] at hAgg
    have h0 := (hAgg.2 0).2.2
    dsimp [sol] at h0
    norm_num at h0
  refine ⟨sol, hLit, hNotAgg, ?_⟩
  rintro ⟨v, hv, hagg⟩
  rw [← hagg] at hNotAgg
  exact hNotAgg (by simpa using isAggregatedPshFeasible_aggregatePshVars (fun _ ↦ rfl) hv)

/-! ### Erratum 2: misprinted selector indicators in Equation (35) -/

/-- Literal 3-unit presolved feasibility predicate where the upper bounds of the three pumping
intervals `[195, 205]`, `[390, 410]`, and `[585, 615]` use `zGen` instead of `zPump` (with only
one generating interval `zGen · 0` present). -/
def IsLiteralEx35PresolvedFeasible {T : ℕ} (res : Reservoir) (pGenInit pPumpInit : ℝ)
    (sol : PresolvedPshVars T 3 1) : Prop :=
  (∀ t : Fin T, sol.pGen t = sol.xGen t 0) ∧
    (∀ t : Fin T, 100 * sol.zGen t 0 ≤ sol.xGen t 0 ∧
      sol.xGen t 0 ≤ 600 * sol.zGen t 0) ∧
    (∀ t : Fin T, sol.pPump t = sol.xPump t 0 + sol.xPump t 1 + sol.xPump t 2) ∧
    (∀ t : Fin T,
      (195 * sol.zPump t 0 ≤ sol.xPump t 0 ∧ sol.xPump t 0 ≤ 205 * sol.zGen t 0) ∧
      (390 * sol.zPump t 1 ≤ sol.xPump t 1 ∧ sol.xPump t 1 ≤ 410 * 0) ∧
      (585 * sol.zPump t 2 ≤ sol.xPump t 2 ∧ sol.xPump t 2 ≤ 615 * 0)) ∧
    (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
    (∀ t : Fin T, sol.zGen t 0 = sol.wGen t) ∧
    (∀ t : Fin T, sol.zPump t 0 + sol.zPump t 1 + sol.zPump t 2 = sol.wPump t) ∧
    (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
      (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t -
      (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
    (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
    (∀ t : Fin T,
      sol.soc ⟨t.val, by omega⟩ +
        (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t ≤ res.socMax ∧
      res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
        (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
    (∀ t : Fin T, IsBinaryVal (sol.zGen t 0)) ∧
    (∀ t : Fin T, ∀ i : Fin 3, IsBinaryVal (sol.zPump t i)) ∧
    (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧
    (∀ t : Fin T, IsBinaryVal (sol.wPump t))

theorem isLiteralEx35PresolvedFeasible_def {T : ℕ} (res : Reservoir) (pGenInit pPumpInit : ℝ)
    (sol : PresolvedPshVars T 3 1) :
    IsLiteralEx35PresolvedFeasible res pGenInit pPumpInit sol ↔
      (∀ t : Fin T, sol.pGen t = sol.xGen t 0) ∧
        (∀ t : Fin T, 100 * sol.zGen t 0 ≤ sol.xGen t 0 ∧
          sol.xGen t 0 ≤ 600 * sol.zGen t 0) ∧
        (∀ t : Fin T, sol.pPump t = sol.xPump t 0 + sol.xPump t 1 + sol.xPump t 2) ∧
        (∀ t : Fin T,
          (195 * sol.zPump t 0 ≤ sol.xPump t 0 ∧ sol.xPump t 0 ≤ 205 * sol.zGen t 0) ∧
          (390 * sol.zPump t 1 ≤ sol.xPump t 1 ∧ sol.xPump t 1 ≤ 410 * 0) ∧
          (585 * sol.zPump t 2 ≤ sol.xPump t 2 ∧ sol.xPump t 2 ≤ 615 * 0)) ∧
        (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ t : Fin T, sol.zGen t 0 = sol.wGen t) ∧
        (∀ t : Fin T, sol.zPump t 0 + sol.zPump t 1 + sol.zPump t 2 = sol.wPump t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t -
          (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T,
          sol.soc ⟨t.val, by omega⟩ +
            (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t ≤ res.socMax ∧
          res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
            (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
        (∀ t : Fin T, IsBinaryVal (sol.zGen t 0)) ∧
        (∀ t : Fin T, ∀ i : Fin 3, IsBinaryVal (sol.zPump t i)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wPump t)) := Iff.rfl

@[simp, grind =]
theorem isLiteralEx35PresolvedFeasible_iff {T : ℕ} (res : Reservoir) (pGenInit pPumpInit : ℝ)
    (sol : PresolvedPshVars T 3 1) :
    IsLiteralEx35PresolvedFeasible res pGenInit pPumpInit sol ↔
      (∀ t : Fin T, sol.pGen t = sol.xGen t 0) ∧
        (∀ t : Fin T, 100 * sol.zGen t 0 ≤ sol.xGen t 0 ∧
          sol.xGen t 0 ≤ 600 * sol.zGen t 0) ∧
        (∀ t : Fin T, sol.pPump t = sol.xPump t 0 + sol.xPump t 1 + sol.xPump t 2) ∧
        (∀ t : Fin T,
          (195 * sol.zPump t 0 ≤ sol.xPump t 0 ∧ sol.xPump t 0 ≤ 205 * sol.zGen t 0) ∧
          (390 * sol.zPump t 1 ≤ sol.xPump t 1 ∧ sol.xPump t 1 ≤ 410 * 0) ∧
          (585 * sol.zPump t 2 ≤ sol.xPump t 2 ∧ sol.xPump t 2 ≤ 615 * 0)) ∧
        (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ t : Fin T, sol.zGen t 0 = sol.wGen t) ∧
        (∀ t : Fin T, sol.zPump t 0 + sol.zPump t 1 + sol.zPump t 2 = sol.wPump t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t -
          (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T,
          sol.soc ⟨t.val, by omega⟩ +
            (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t ≤ res.socMax ∧
          res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
            (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
        (∀ t : Fin T, IsBinaryVal (sol.zGen t 0)) ∧
        (∀ t : Fin T, ∀ i : Fin 3, IsBinaryVal (sol.zPump t i)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wPump t)) := Iff.rfl

/-- Repaired 3-unit presolved feasibility predicate using the pumping interval selectors
`zPump · 0`, `zPump · 1`, and `zPump · 2` in the pumping disaggregation upper bounds. -/
def IsEx35PresolvedFeasible {T : ℕ} (res : Reservoir) (pGenInit pPumpInit : ℝ)
    (sol : PresolvedPshVars T 3 1) : Prop :=
  (∀ t : Fin T, sol.pGen t = sol.xGen t 0) ∧
    (∀ t : Fin T, 100 * sol.zGen t 0 ≤ sol.xGen t 0 ∧
      sol.xGen t 0 ≤ 600 * sol.zGen t 0) ∧
    (∀ t : Fin T, sol.pPump t = sol.xPump t 0 + sol.xPump t 1 + sol.xPump t 2) ∧
    (∀ t : Fin T,
      (195 * sol.zPump t 0 ≤ sol.xPump t 0 ∧ sol.xPump t 0 ≤ 205 * sol.zPump t 0) ∧
      (390 * sol.zPump t 1 ≤ sol.xPump t 1 ∧ sol.xPump t 1 ≤ 410 * sol.zPump t 1) ∧
      (585 * sol.zPump t 2 ≤ sol.xPump t 2 ∧ sol.xPump t 2 ≤ 615 * sol.zPump t 2)) ∧
    (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
    (∀ t : Fin T, sol.zGen t 0 = sol.wGen t) ∧
    (∀ t : Fin T, sol.zPump t 0 + sol.zPump t 1 + sol.zPump t 2 = sol.wPump t) ∧
    (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
      (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t -
      (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
    (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
    (∀ t : Fin T,
      sol.soc ⟨t.val, by omega⟩ +
        (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t ≤ res.socMax ∧
      res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
        (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
    (∀ t : Fin T, IsBinaryVal (sol.zGen t 0)) ∧
    (∀ t : Fin T, ∀ i : Fin 3, IsBinaryVal (sol.zPump t i)) ∧
    (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧
    (∀ t : Fin T, IsBinaryVal (sol.wPump t))

theorem isEx35PresolvedFeasible_def {T : ℕ} (res : Reservoir) (pGenInit pPumpInit : ℝ)
    (sol : PresolvedPshVars T 3 1) :
    IsEx35PresolvedFeasible res pGenInit pPumpInit sol ↔
      (∀ t : Fin T, sol.pGen t = sol.xGen t 0) ∧
        (∀ t : Fin T, 100 * sol.zGen t 0 ≤ sol.xGen t 0 ∧
          sol.xGen t 0 ≤ 600 * sol.zGen t 0) ∧
        (∀ t : Fin T, sol.pPump t = sol.xPump t 0 + sol.xPump t 1 + sol.xPump t 2) ∧
        (∀ t : Fin T,
          (195 * sol.zPump t 0 ≤ sol.xPump t 0 ∧ sol.xPump t 0 ≤ 205 * sol.zPump t 0) ∧
          (390 * sol.zPump t 1 ≤ sol.xPump t 1 ∧ sol.xPump t 1 ≤ 410 * sol.zPump t 1) ∧
          (585 * sol.zPump t 2 ≤ sol.xPump t 2 ∧ sol.xPump t 2 ≤ 615 * sol.zPump t 2)) ∧
        (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ t : Fin T, sol.zGen t 0 = sol.wGen t) ∧
        (∀ t : Fin T, sol.zPump t 0 + sol.zPump t 1 + sol.zPump t 2 = sol.wPump t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t -
          (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T,
          sol.soc ⟨t.val, by omega⟩ +
            (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t ≤ res.socMax ∧
          res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
            (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
        (∀ t : Fin T, IsBinaryVal (sol.zGen t 0)) ∧
        (∀ t : Fin T, ∀ i : Fin 3, IsBinaryVal (sol.zPump t i)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wPump t)) := Iff.rfl

@[simp, grind =]
theorem isEx35PresolvedFeasible_iff {T : ℕ} (res : Reservoir) (pGenInit pPumpInit : ℝ)
    (sol : PresolvedPshVars T 3 1) :
    IsEx35PresolvedFeasible res pGenInit pPumpInit sol ↔
      (∀ t : Fin T, sol.pGen t = sol.xGen t 0) ∧
        (∀ t : Fin T, 100 * sol.zGen t 0 ≤ sol.xGen t 0 ∧
          sol.xGen t 0 ≤ 600 * sol.zGen t 0) ∧
        (∀ t : Fin T, sol.pPump t = sol.xPump t 0 + sol.xPump t 1 + sol.xPump t 2) ∧
        (∀ t : Fin T,
          (195 * sol.zPump t 0 ≤ sol.xPump t 0 ∧ sol.xPump t 0 ≤ 205 * sol.zPump t 0) ∧
          (390 * sol.zPump t 1 ≤ sol.xPump t 1 ∧ sol.xPump t 1 ≤ 410 * sol.zPump t 1) ∧
          (585 * sol.zPump t 2 ≤ sol.xPump t 2 ∧ sol.xPump t 2 ≤ 615 * sol.zPump t 2)) ∧
        (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ t : Fin T, sol.zGen t 0 = sol.wGen t) ∧
        (∀ t : Fin T, sol.zPump t 0 + sol.zPump t 1 + sol.zPump t 2 = sol.wPump t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t -
          (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T,
          sol.soc ⟨t.val, by omega⟩ +
            (9 / 10 : ℝ) * prevPresolvedPower pPumpInit sol.pPump t ≤ res.socMax ∧
          res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
            (9 / 10 : ℝ) * prevPresolvedPower pGenInit sol.pGen t) ∧
        (∀ t : Fin T, IsBinaryVal (sol.zGen t 0)) ∧
        (∀ t : Fin T, ∀ i : Fin 3, IsBinaryVal (sol.zPump t i)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wPump t)) := Iff.rfl

/-- Under `IsLiteralEx35PresolvedFeasible`, pumping is impossible in every period
(`sol.wPump t = 0`). -/
theorem literalEx35_pumping_impossible {T : ℕ} (res : Reservoir) (pGenInit pPumpInit : ℝ)
    (sol : PresolvedPshVars T 3 1)
    (h : IsLiteralEx35PresolvedFeasible res pGenInit pPumpInit sol) :
    ∀ t : Fin T, sol.wPump t = 0 := by
  rw [isLiteralEx35PresolvedFeasible_iff] at h
  rcases h with ⟨_, _, _, hpumpB, hwExcl, hzGenEq, hzPumpSum, _, _, _, _, hzPumpBin, hwGenBin,
    hwPumpBin⟩
  intro t
  rcases isBinaryVal_iff.mp (hwPumpBin t) with hwP0 | hwP1
  · exact hwP0
  · have hwG0 : sol.wGen t = 0 := by
      rcases isBinaryVal_iff.mp (hwGenBin t) with hwG0 | hwG1
      · exact hwG0
      · linarith [hwExcl t]
    have hzG0 : sol.zGen t 0 = 0 := (hzGenEq t).trans hwG0
    have hz0 : sol.zPump t 0 = 0 := by
      rcases isBinaryVal_iff.mp (hzPumpBin t 0) with h0 | h1
      · exact h0
      · linarith [(hpumpB t).1.1, (hpumpB t).1.2]
    have hz1 : sol.zPump t 1 = 0 := by
      rcases isBinaryVal_iff.mp (hzPumpBin t 1) with h0 | h1
      · exact h0
      · linarith [(hpumpB t).2.1.1, (hpumpB t).2.1.2]
    have hz2 : sol.zPump t 2 = 0 := by
      rcases isBinaryVal_iff.mp (hzPumpBin t 2) with h0 | h1
      · exact h0
      · linarith [(hpumpB t).2.2.1, (hpumpB t).2.2.2]
    linarith [hzPumpSum t]

/-- Pumping witness on `table2Reservoir` over `T = 3` periods with zero initial powers:
pumping `400` MW in period `0`, generating `400` MW in period `1`, and off in period `2`
(`soc = ![2600, 2600, 2960, 2600]`) is feasible in `IsEx35PresolvedFeasible` with `wPump 0 = 1`,
while violating `IsLiteralEx35PresolvedFeasible`. -/
theorem exists_ex35_pumping_feasible :
    ∃ sol : PresolvedPshVars 3 3 1,
      sol.wPump 0 = 1 ∧
        IsEx35PresolvedFeasible table2Reservoir 0 0 sol ∧
        ¬ IsLiteralEx35PresolvedFeasible table2Reservoir 0 0 sol := by
  let sol : PresolvedPshVars 3 3 1 :=
    { pGen := ![0, 400, 0], pPump := ![400, 0, 0]
      xPump := ![![0, 400, 0], ![0, 0, 0], ![0, 0, 0]], xGen := ![![0], ![400], ![0]]
      zPump := ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]], zGen := ![![0], ![1], ![0]]
      soc := ![2600, 2600, 2960, 2600], wGen := ![0, 1, 0], wPump := ![1, 0, 0] }
  have hEx35 : IsEx35PresolvedFeasible table2Reservoir 0 0 sol := by
    have hlin : ∀ t : Fin 3,
        sol.pGen t = sol.xGen t 0 ∧
        (100 * sol.zGen t 0 ≤ sol.xGen t 0 ∧ sol.xGen t 0 ≤ 600 * sol.zGen t 0) ∧
        sol.pPump t = sol.xPump t 0 + sol.xPump t 1 + sol.xPump t 2 ∧
        ((195 * sol.zPump t 0 ≤ sol.xPump t 0 ∧ sol.xPump t 0 ≤ 205 * sol.zPump t 0) ∧
         (390 * sol.zPump t 1 ≤ sol.xPump t 1 ∧ sol.xPump t 1 ≤ 410 * sol.zPump t 1) ∧
         (585 * sol.zPump t 2 ≤ sol.xPump t 2 ∧ sol.xPump t 2 ≤ 615 * sol.zPump t 2)) ∧
        sol.wPump t + sol.wGen t ≤ 1 ∧ sol.zGen t 0 = sol.wGen t ∧
        sol.zPump t 0 + sol.zPump t 1 + sol.zPump t 2 = sol.wPump t := by
      intro t; fin_cases t <;> dsimp [sol] <;> norm_num
    rw [isEx35PresolvedFeasible_iff]
    refine ⟨fun t ↦ (hlin t).1, fun t ↦ (hlin t).2.1, fun t ↦ (hlin t).2.2.1,
      fun t ↦ (hlin t).2.2.2.1, fun t ↦ (hlin t).2.2.2.2.1,
      fun t ↦ (hlin t).2.2.2.2.2.1, fun t ↦ (hlin t).2.2.2.2.2.2,
      fun t ↦ ?_, by rw [table2Reservoir_def]; exact ⟨rfl, rfl⟩, fun t ↦ ?_,
      fun t ↦ by fin_cases t <;> first | exact isBinaryVal_zero | exact isBinaryVal_one,
      fun t i ↦ by fin_cases t <;> fin_cases i <;> dsimp [sol] <;>
        first | exact isBinaryVal_zero | exact isBinaryVal_one,
      fun t ↦ by fin_cases t <;> first | exact isBinaryVal_zero | exact isBinaryVal_one,
      fun t ↦ by fin_cases t <;> first | exact isBinaryVal_one | exact isBinaryVal_zero⟩
    · fin_cases t
      · simp [prevPresolvedPower_zero_eq, sol]
      · rw [prevPresolvedPower_succ, prevPresolvedPower_succ]; simp [sol]; norm_num
      · rw [prevPresolvedPower_succ, prevPresolvedPower_succ]; simp [sol]; norm_num
    · fin_cases t
      · simp [prevPresolvedPower_zero_eq, table2Reservoir_def, sol]; norm_num
      · rw [prevPresolvedPower_succ, prevPresolvedPower_succ]
        simp [table2Reservoir_def, sol]; norm_num
      · rw [prevPresolvedPower_succ, prevPresolvedPower_succ]
        simp [table2Reservoir_def, sol]; norm_num
  refine ⟨sol, rfl, hEx35, fun hLit ↦ ?_⟩
  have h0 := literalEx35_pumping_impossible table2Reservoir 0 0 sol hLit 0
  dsimp [sol] at h0
  norm_num at h0

/-- Two-period pumping witness on `table2Reservoir` with initial generation `400` MW: pumping
`400` MW in period `0` and generating `400` MW in period `1` (`soc = ![2600, 2240, 2600]`) is
feasible in `IsEx35PresolvedFeasible` with `wPump 0 = 1`, while violating
`IsLiteralEx35PresolvedFeasible`. -/
theorem exists_ex35_pumping_feasible_two_period :
    ∃ sol : PresolvedPshVars 2 3 1,
      sol.wPump 0 = 1 ∧
        IsEx35PresolvedFeasible table2Reservoir 400 0 sol ∧
        ¬ IsLiteralEx35PresolvedFeasible table2Reservoir 400 0 sol := by
  let sol : PresolvedPshVars 2 3 1 :=
    { pGen := ![0, 400], pPump := ![400, 0]
      xPump := ![![0, 400, 0], ![0, 0, 0]], xGen := ![![0], ![400]]
      zPump := ![![0, 1, 0], ![0, 0, 0]], zGen := ![![0], ![1]]
      soc := ![2600, 2240, 2600], wGen := ![0, 1], wPump := ![1, 0] }
  have hEx35 : IsEx35PresolvedFeasible table2Reservoir 400 0 sol := by
    have hlin : ∀ t : Fin 2,
        sol.pGen t = sol.xGen t 0 ∧
        (100 * sol.zGen t 0 ≤ sol.xGen t 0 ∧ sol.xGen t 0 ≤ 600 * sol.zGen t 0) ∧
        sol.pPump t = sol.xPump t 0 + sol.xPump t 1 + sol.xPump t 2 ∧
        ((195 * sol.zPump t 0 ≤ sol.xPump t 0 ∧ sol.xPump t 0 ≤ 205 * sol.zPump t 0) ∧
         (390 * sol.zPump t 1 ≤ sol.xPump t 1 ∧ sol.xPump t 1 ≤ 410 * sol.zPump t 1) ∧
         (585 * sol.zPump t 2 ≤ sol.xPump t 2 ∧ sol.xPump t 2 ≤ 615 * sol.zPump t 2)) ∧
        sol.wPump t + sol.wGen t ≤ 1 ∧ sol.zGen t 0 = sol.wGen t ∧
        sol.zPump t 0 + sol.zPump t 1 + sol.zPump t 2 = sol.wPump t := by
      intro t; fin_cases t <;> dsimp [sol] <;> norm_num
    rw [isEx35PresolvedFeasible_iff]
    refine ⟨fun t ↦ (hlin t).1, fun t ↦ (hlin t).2.1, fun t ↦ (hlin t).2.2.1,
      fun t ↦ (hlin t).2.2.2.1, fun t ↦ (hlin t).2.2.2.2.1,
      fun t ↦ (hlin t).2.2.2.2.2.1, fun t ↦ (hlin t).2.2.2.2.2.2,
      fun t ↦ ?_, by rw [table2Reservoir_def]; exact ⟨rfl, rfl⟩, fun t ↦ ?_,
      fun t ↦ by fin_cases t <;> first | exact isBinaryVal_zero | exact isBinaryVal_one,
      fun t i ↦ by fin_cases t <;> fin_cases i <;> dsimp [sol] <;>
        first | exact isBinaryVal_zero | exact isBinaryVal_one,
      fun t ↦ by fin_cases t <;> first | exact isBinaryVal_zero | exact isBinaryVal_one,
      fun t ↦ by fin_cases t <;> first | exact isBinaryVal_one | exact isBinaryVal_zero⟩
    · fin_cases t
      · simp [prevPresolvedPower_zero_eq, sol]; norm_num
      · rw [prevPresolvedPower_succ, prevPresolvedPower_succ]; simp [sol]; norm_num
    · fin_cases t
      · simp [prevPresolvedPower_zero_eq, table2Reservoir_def, sol]; norm_num
      · rw [prevPresolvedPower_succ, prevPresolvedPower_succ]
        simp [table2Reservoir_def, sol]; norm_num
  refine ⟨sol, rfl, hEx35, fun hLit ↦ ?_⟩
  have h0 := literalEx35_pumping_impossible table2Reservoir 400 0 sol hLit 0
  dsimp [sol] at h0
  norm_num at h0

/-! ### Joint multi-unit, multi-period Day-Ahead UC non-vacuity witness -/

/-- Joint 2-thermal-generator (`Fin 2`), 1-reservoir (`Unit`) with 3 identical `table1Unit` PSH
units (`Fin 3`), 2-period (`T = 2`) day-ahead unit commitment non-vacuity witness with positive
thermal costs, active minimum up-time (`minUp = 2` on unit 0) and minimum down-time (`minDown = 2`
on unit 1), active pumping (`400` MW) in period `0` and active generation (`400` MW) in period
`1`, and non-constant reservoir SOC trajectory `![2600, 2240, 2600]`, simultaneously feasible in
`IsStandardUcFeasible`, `IsAggregatedUcFeasible`, and `IsPresolvedUcFeasible`. -/
theorem exists_nontrivial_uc_feasible_all_three :
    ∃ (thermalUnits : Fin 2 → ThermalUnit)
      (pGenInit pPumpInit : Unit → Fin 3 → ℝ)
      (demand : Fin 2 → ℝ)
      (thermalSol : Fin 2 → ThermalUnitVars 2)
      (stdPsh : Unit → StandardPshVars (Fin 3) 2)
      (aggPsh : Unit → AggregatedPshVars 2)
      (presPsh : Unit → PresolvedPshVars 2
        (mergedPumpIntervals (fun _ : Fin 3 ↦ table1Unit)).length
        (mergedGenIntervals (fun _ : Fin 3 ↦ table1Unit)).length),
      IsStandardUcFeasible thermalUnits (fun _ _ ↦ table1Unit)
        (fun _ ↦ table2Reservoir) pGenInit pPumpInit demand thermalSol stdPsh ∧
      IsAggregatedUcFeasible thermalUnits (fun _ ↦ 3) (fun _ ↦ table1Unit)
        (fun _ ↦ table2Reservoir) (fun r ↦ ∑ g : Fin 3, pGenInit r g)
        (fun r ↦ ∑ g : Fin 3, pPumpInit r g) demand thermalSol aggPsh ∧
      IsPresolvedUcFeasible thermalUnits (fun _ _ ↦ table1Unit)
        (fun _ ↦ table2Reservoir) (fun r ↦ ∑ g : Fin 3, pGenInit r g)
        (fun r ↦ ∑ g : Fin 3, pPumpInit r g) demand thermalSol presPsh ∧
      (∑ g : Fin 3, (stdPsh ()).pPump g 0) = 400 ∧
      (∑ g : Fin 3, (stdPsh ()).pGen g 1) = 400 ∧
      (stdPsh ()).soc = ![2600, 2240, 2600] ∧
      0 < ucTotalCost thermalUnits thermalSol := by
  let thermalUnits : Fin 2 → ThermalUnit
    | ⟨0, _⟩ => ⟨100, 500, 300, 300, 500, 500, 1 / 100, 20, 100, 200, 0, 0, 2, 1, -2⟩
    | ⟨1, _⟩ => ⟨50, 300, 200, 200, 250, 250, 1 / 50, 25, 80, 150, 200, 1, 1, 2, 2⟩
  let thermalSol : Fin 2 → ThermalUnitVars 2
    | ⟨0, _⟩ => { x := ![1, 1], v := ![1, 0], w := ![0, 0], q := ![500, 200] }
    | ⟨1, _⟩ => { x := ![0, 0], v := ![0, 0], w := ![1, 0], q := ![0, 0] }
  let pGenInit : Unit → Fin 3 → ℝ := fun _ g ↦ if g = 2 then 0 else 200
  let pPumpInit : Unit → Fin 3 → ℝ := fun _ _ ↦ 0
  let demand : Fin 2 → ℝ := ![100, 600]
  let psh0 : StandardPshVars (Fin 3) 2 :=
    { uGen := fun g t ↦ if t = 1 ∧ g ≠ 2 then 1 else 0
      uPump := fun g t ↦ if t = 0 ∧ g ≠ 2 then 1 else 0
      uOff := fun g _ ↦ if g = 2 then 1 else 0
      pGen := fun g t ↦ if t = 1 ∧ g ≠ 2 then 200 else 0
      pPump := fun g t ↦ if t = 0 ∧ g ≠ 2 then 200 else 0
      soc := ![2600, 2240, 2600], wGen := ![0, 1], wPump := ![1, 0] }
  let stdPsh : Unit → StandardPshVars (Fin 3) 2 := fun _ ↦ psh0
  have hPsh : IsStandardPshFeasible (fun _ : Fin 3 ↦ table1Unit) table2Reservoir
      (pGenInit ()) (pPumpInit ()) psh0 := by
    have hlin : ∀ (g : Fin 3) (t : Fin 2),
        (psh0.uGen g t + psh0.uPump g t + psh0.uOff g t = 1) ∧
        (table1Unit.pGenMin * psh0.uGen g t ≤ psh0.pGen g t ∧
          psh0.pGen g t ≤ table1Unit.pGenMax * psh0.uGen g t) ∧
        (table1Unit.pPumpMin * psh0.uPump g t ≤ psh0.pPump g t ∧
          psh0.pPump g t ≤ table1Unit.pPumpMax * psh0.uPump g t) ∧
        (psh0.wPump t + psh0.wGen t ≤ 1) ∧
        (psh0.uPump g t ≤ psh0.wPump t ∧ psh0.uGen g t ≤ psh0.wGen t) := by
      intro g t; fin_cases g <;> fin_cases t <;> simp [table1Unit_def, psh0] <;> norm_num
    have hbin : ∀ (g : Fin 3) (t : Fin 2), IsBinaryVal (psh0.uGen g t) ∧
        IsBinaryVal (psh0.uPump g t) ∧ IsBinaryVal (psh0.uOff g t) := by
      intro g t; fin_cases g <;> fin_cases t <;> dsimp [psh0] <;> simp
    rw [isStandardPshFeasible_iff]
    refine ⟨fun g t ↦ (hlin g t).1, fun g t ↦ (hlin g t).2.1, fun g t ↦ (hlin g t).2.2.1,
      fun t ↦ (hlin 0 t).2.2.2.1, fun g t ↦ (hlin g t).2.2.2.2,
      fun t ↦ ?_, by rw [table2Reservoir_def]; exact ⟨rfl, rfl⟩, fun t ↦ ?_,
      fun g t ↦ (hbin g t).1, fun g t ↦ (hbin g t).2.1, fun g t ↦ (hbin g t).2.2,
      fun t ↦ by fin_cases t <;> first | exact isBinaryVal_zero | exact isBinaryVal_one,
      fun t ↦ by fin_cases t <;> first | exact isBinaryVal_one | exact isBinaryVal_zero⟩
    · fin_cases t
      · simp [Fin.sum_univ_three, prevUnitPower_zero_eq, table1Unit_def, pGenInit, pPumpInit,
          psh0]; norm_num
      · simp only [Fin.sum_univ_three]; repeat rw [prevUnitPower_succ]
        simp [table1Unit_def, psh0]; norm_num
    · fin_cases t
      · simp [Fin.sum_univ_three, prevUnitPower_zero_eq, table1Unit_def, table2Reservoir_def,
          pGenInit, pPumpInit, psh0]; norm_num
      · simp only [Fin.sum_univ_three]; repeat rw [prevUnitPower_succ]
        simp [table1Unit_def, table2Reservoir_def, psh0]; norm_num
  have hTherm : ∀ g : Fin 2, IsThermalUnitFeasible (thermalUnits g) (thermalSol g) := by
    intro g
    rw [isThermalUnitFeasible_iff]
    fin_cases g
    · refine ⟨fun t ↦ by fin_cases t <;> dsimp [thermalUnits, thermalSol] <;> norm_num,
        fun t ↦ by fin_cases t <;> [simp [prevThermalVal_zero_eq, thermalUnits, thermalSol];
          (rw [prevThermalVal_succ]; simp [thermalSol])],
        fun t ht ↦ by fin_cases t <;> [simp [thermalUnits] at ht;
          simp [Finset.sum_filter, Fin.sum_univ_two, thermalUnits, thermalSol]],
        fun t _ ↦ by fin_cases t <;> simp [Finset.sum_filter, thermalUnits, thermalSol],
        fun hinit ↦ by dsimp [thermalUnits] at hinit; omega,
        fun hinit ↦ by dsimp [thermalUnits] at hinit; omega,
        fun t ↦ by fin_cases t <;> [simp [prevThermalVal_zero_eq, thermalUnits, thermalSol];
          (rw [prevThermalVal_succ, prevThermalVal_succ]; simp [thermalUnits, thermalSol];
            norm_num)],
        fun t ↦ by fin_cases t <;>
          [(simp [prevThermalVal_zero_eq, thermalUnits, thermalSol]; norm_num);
           (rw [prevThermalVal_succ]; simp [thermalUnits, thermalSol]; norm_num)],
        fun t ↦ by fin_cases t <;> exact isBinaryVal_one,
        fun t ↦ by fin_cases t <;> first | exact isBinaryVal_one | exact isBinaryVal_zero,
        fun t ↦ by fin_cases t <;> exact isBinaryVal_zero⟩
    · refine ⟨fun t ↦ by fin_cases t <;> dsimp [thermalUnits, thermalSol] <;> norm_num,
        fun t ↦ by fin_cases t <;> [simp [prevThermalVal_zero_eq, thermalUnits, thermalSol];
          (rw [prevThermalVal_succ]; simp [thermalSol])],
        fun t _ ↦ by fin_cases t <;> simp [Finset.sum_filter, thermalUnits, thermalSol],
        fun t ht ↦ by fin_cases t <;> [simp [thermalUnits] at ht;
          simp [Finset.sum_filter, Fin.sum_univ_two, thermalUnits, thermalSol]],
        fun hinit ↦ by dsimp [thermalUnits] at hinit; omega,
        fun hinit ↦ by dsimp [thermalUnits] at hinit; omega,
        fun t ↦ by fin_cases t <;> [simp [prevThermalVal_zero_eq, thermalUnits, thermalSol];
          (rw [prevThermalVal_succ, prevThermalVal_succ]; simp [thermalUnits, thermalSol])],
        fun t ↦ by fin_cases t <;>
          [(simp [prevThermalVal_zero_eq, thermalUnits, thermalSol]; norm_num);
           (rw [prevThermalVal_succ]; simp [thermalUnits, thermalSol])],
        fun t ↦ by fin_cases t <;> exact isBinaryVal_zero,
        fun t ↦ by fin_cases t <;> exact isBinaryVal_zero,
        fun t ↦ by fin_cases t <;> first | exact isBinaryVal_one | exact isBinaryVal_zero⟩
  have hStd : IsStandardUcFeasible thermalUnits (fun _ _ ↦ table1Unit)
      (fun _ ↦ table2Reservoir) pGenInit pPumpInit demand thermalSol stdPsh := by
    rw [isStandardUcFeasible_iff]
    refine ⟨fun t ↦ ?_, fun _ ↦ hPsh, hTherm⟩
    fin_cases t <;> simp [Fin.sum_univ_two, Fin.sum_univ_three, thermalSol, stdPsh, psh0, demand]
      <;> norm_num
  have hAgg := (ucStandard_iff_ucAggregated thermalUnits (fun _ ↦ table1Unit)
    (fun _ ↦ table2Reservoir) pGenInit pPumpInit demand thermalSol
    (fun r ↦ aggregatePshVars (stdPsh r))).mp ⟨stdPsh, hStd, fun _ ↦ rfl⟩
  obtain ⟨pres0, hPres0, hpG0, hpP0, _⟩ :=
    exists_presolved_of_isStandardPshFeasible (alpha := 9 / 10) (beta := 9 / 10)
      (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ by rw [table1Unit_def]; norm_num) hPsh
  have hPres : IsPresolvedUcFeasible thermalUnits (fun _ _ ↦ table1Unit)
      (fun _ ↦ table2Reservoir) (fun r ↦ ∑ g : Fin 3, pGenInit r g)
      (fun r ↦ ∑ g : Fin 3, pPumpInit r g) demand thermalSol (fun _ ↦ pres0) := by
    rw [isPresolvedUcFeasible_iff]
    refine ⟨fun t ↦ ?_, fun _ ↦ hPres0, hTherm⟩
    rw [isStandardUcFeasible_iff] at hStd
    simpa [hpG0 t, hpP0 t, Finset.sum_sub_distrib, stdPsh] using hStd.1 t
  exact ⟨thermalUnits, pGenInit, pPumpInit, demand, thermalSol, stdPsh,
    fun r ↦ aggregatePshVars (stdPsh r), fun _ ↦ pres0,
    hStd, by simpa using hAgg, hPres,
    by simp [Fin.sum_univ_three, stdPsh, psh0]; norm_num,
    by simp [Fin.sum_univ_three, stdPsh, psh0]; norm_num, rfl,
    by rw [ucTotalCost_eq]
       simp only [thermalUnitCost_eq, Fin.sum_univ_two, thermalUnits, thermalSol]
       norm_num⟩

end Papers.arxiv_2510_07751
