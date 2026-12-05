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

public import PaperLib.Order.Interval.Merge
public import Papers.arxiv_2510_07751.StandardPsh
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aggregated Pumped Storage Hydro Formulation for Identical Units

Formalization of Section 3.1 (the variable-aggregated PSH formulation for reservoirs with
identical units, recovery of individual-unit schedules, symmetry-breaking fiber cardinalities,
and day-ahead unit commitment coupling) of Li, Wu, and Deng (`arXiv:2510.07751`) in Lean with
standard axioms.

## Main declarations

- **Aggregated variables and helpers**: `Papers.arxiv_2510_07751.AggregatedPshVars`,
  `Papers.arxiv_2510_07751.prevAggPower`, `Papers.arxiv_2510_07751.binaryToInt`,
  `Papers.arxiv_2510_07751.coe_binaryToInt_of_isBinaryVal`,
  `Papers.arxiv_2510_07751.aggregatePshVars`.
- **Aggregated PSH and UC feasibility**:
  `Papers.arxiv_2510_07751.IsLiteralAggregatedPshFeasible`,
  `Papers.arxiv_2510_07751.IsAggregatedPshFeasible`,
  `Papers.arxiv_2510_07751.IsAggregatedUcFeasible`,
  `Papers.arxiv_2510_07751.exists_literalAggregated_not_feasible`.
- **Projection and individual-unit recovery**:
  `Papers.arxiv_2510_07751.isAggregatedPshFeasible_aggregatePshVars`,
  `Papers.arxiv_2510_07751.exists_standard_of_isAggregatedPshFeasible`,
  `Papers.arxiv_2510_07751.isAggregatedPshFeasible_iff_exists_standard`.
- **Symmetry-breaking fiber cardinalities**:
  `Papers.arxiv_2510_07751.PeriodModeFiber`,
  `Papers.arxiv_2510_07751.ScheduleModeFiber`,
  `Papers.arxiv_2510_07751.scheduleModeFiberEquiv`,
  `Papers.arxiv_2510_07751.card_periodModeFiber`,
  `Papers.arxiv_2510_07751.card_scheduleModeFiber`,
  `Papers.arxiv_2510_07751.card_scheduleModeFiber_of_feasible`.
- **Day-ahead UC equivalence**:
  `Papers.arxiv_2510_07751.ucStandard_iff_ucAggregated`,
  `Papers.arxiv_2510_07751.ucStandard_objImage_eq_ucAggregated`,
  `Papers.arxiv_2510_07751.exists_aggregatedPsh_benchmark.

## Source correspondence

- Section 3.1 (`A Formulation for Identical Units in One Reservoir`):
  - Equations `(12)`–`(18)`: `AggregatedPshVars`, `prevAggPower`, `binaryToInt`, `aggregatePshVars`.
  - Equation `(19)`: `IsLiteralAggregatedPshFeasible`, `IsAggregatedPshFeasible`,
    `isAggregatedPshFeasible_aggregatePshVars`.
  - Equations `(20)`–`(21)` and recovery procedure: `exists_standard_of_isAggregatedPshFeasible`,
    `isAggregatedPshFeasible_iff_exists_standard`, `PeriodModeFiber`, `ScheduleModeFiber`,
    `card_periodModeFiber`, `card_scheduleModeFiber`.
  - Equation `(22)`: `IsAggregatedUcFeasible`, `ucStandard_iff_ucAggregated`,
    `ucStandard_objImage_eq_ucAggregated`.

## Formalization Notes

- Equation `(19)` in Section 3.1 writes `\mathbf{U}_r \in \mathbb{Z}^{3T}` without explicit
  nonnegativity bounds `U^{\mathrm{gen}}_{r,t}, U^{\mathrm{pump}}_{r,t}, U^{\mathrm{off}}_{r,t}
  \ge 0`. When `\underline{p}^{\mathrm{pump}}_r = \bar{p}^{\mathrm{pump}}_r` or
  `\underline{p}^{\mathrm{gen}}_r = \bar{p}^{\mathrm{gen}}_r`, the literal system admits
  solutions with negative integer mode counts (`exists_literalAggregated_not_feasible`).
  `IsLiteralAggregatedPshFeasible` formalizes Equation `(19)` verbatim, while
  `IsAggregatedPshFeasible` conjoins nonnegativity so that aggregated feasibility is equivalent to
  the projection of the standard formulation.
-/

@[expose] public section

namespace Papers.arxiv_2510_07751

/-! ### Aggregated decision variables and indexing helpers -/

/-- Decision variables of the aggregated PSH formulation for a reservoir of identical units over
horizon `T`. -/
@[ext]
structure AggregatedPshVars (T : ℕ) where
  /-- Total number of units in generating mode. -/
  uGen : Fin T → ℤ
  /-- Total number of units in pumping mode. -/
  uPump : Fin T → ℤ
  /-- Total number of off-line units. -/
  uOff : Fin T → ℤ
  /-- Total generating power output [MW]. -/
  pGen : Fin T → ℝ
  /-- Total pumping power load [MW]. -/
  pPump : Fin T → ℝ
  /-- Reservoir state of charge at period boundaries [MWh]. -/
  soc : Fin (T + 1) → ℝ
  /-- Binary plant-level generating-mode indicator. -/
  wGen : Fin T → ℝ
  /-- Binary plant-level pumping-mode indicator. -/
  wPump : Fin T → ℝ

/-- Previous-period aggregated power of a PSH plant, returning `pInit` at period `0` and `p k` at
period `k + 1`. -/
def prevAggPower {T : ℕ} (pInit : ℝ) (p : Fin T → ℝ) (t : Fin T) : ℝ :=
  match t with
  | ⟨0, _⟩ => pInit
  | ⟨k + 1, hk⟩ => p ⟨k, Nat.lt_of_succ_lt hk⟩

theorem prevAggPower_def {T : ℕ} (pInit : ℝ) (p : Fin T → ℝ) (t : Fin T) :
    prevAggPower pInit p t =
      match t with | ⟨0, _⟩ => pInit | ⟨k + 1, hk⟩ => p ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl

@[simp] theorem prevAggPower_zero {T : ℕ} (pInit : ℝ) (p : Fin T → ℝ) (h : 0 < T) :
    prevAggPower pInit p ⟨0, h⟩ = pInit := rfl

@[simp] theorem prevAggPower_zero_eq {n : ℕ} (pInit : ℝ) (p : Fin (n + 1) → ℝ) :
    prevAggPower pInit p 0 = pInit := rfl

@[simp] theorem prevAggPower_succ {T : ℕ} (pInit : ℝ) (p : Fin T → ℝ) {k : ℕ} (hk : k + 1 < T) :
    prevAggPower pInit p ⟨k + 1, hk⟩ = p ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl

private lemma sum_prevUnitPower_eq {G : Type*} [Fintype G] {T : ℕ}
    (pInit : G → ℝ) (p : G → Fin T → ℝ) (t : Fin T) :
    (∑ g : G, prevUnitPower pInit p g t) =
      prevAggPower (∑ g : G, pInit g) (fun s ↦ ∑ g : G, p g s) t := by
  rcases t with ⟨k, hk⟩
  cases k with
  | zero => simp [prevUnitPower_zero]
  | succ k => simp [prevUnitPower_succ]

/-- Converts a real-valued binary indicator `x` to `1 : ℤ` if `x = 1` and `0 : ℤ` otherwise. -/
noncomputable def binaryToInt (x : ℝ) : ℤ :=
  if x = 1 then 1 else 0

theorem binaryToInt_def (x : ℝ) : binaryToInt x = if x = 1 then 1 else 0 := rfl

@[simp]
theorem binaryToInt_zero : binaryToInt 0 = 0 := by
  rw [binaryToInt_def]
  exact ite_eq_right zero_ne_one

@[simp]
theorem binaryToInt_one : binaryToInt 1 = 1 := by
  rw [binaryToInt_def]
  exact ite_eq_left rfl

/-- Casting `binaryToInt x` back to `ℝ` recovers `x` whenever `IsBinaryVal x` holds. -/
theorem coe_binaryToInt_of_isBinaryVal {x : ℝ} (hx : IsBinaryVal x) :
    (binaryToInt x : ℝ) = x := by
  rw [isBinaryVal_iff] at hx
  rcases hx with rfl | rfl <;> simp

private lemma binaryToInt_nonneg (x : ℝ) : 0 ≤ binaryToInt x := by
  rw [binaryToInt_def]
  split_ifs <;> norm_num

private lemma eq_zero_of_isBinaryVal_of_binaryToInt_eq_zero {x : ℝ}
    (hx : IsBinaryVal x) (h : binaryToInt x = 0) : x = 0 := by
  rw [isBinaryVal_iff] at hx
  rcases hx with rfl | rfl
  · rfl
  · simp at h

private lemma sum_binaryToInt_ite_mem {G : Type*} [Fintype G] [DecidableEq G] (S : Finset G) :
    (∑ g : G, binaryToInt (if g ∈ S then (1 : ℝ) else 0)) = (S.card : ℤ) := by
  have hcongr : (∑ g : G, binaryToInt (if g ∈ S then (1 : ℝ) else 0)) =
      ∑ g : G, if g ∈ S then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun g _ ↦ by by_cases hg : g ∈ S <;> simp [hg]
  rw [hcongr, Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Aggregates individual-unit PSH variables `v : StandardPshVars G T` into plant-level mode counts
and total generation/pumping powers while preserving `soc`, `wGen`, and `wPump`. -/
noncomputable def aggregatePshVars {G : Type*} [Fintype G] {T : ℕ}
    (v : StandardPshVars G T) : AggregatedPshVars T where
  uGen t := ∑ g : G, binaryToInt (v.uGen g t)
  uPump t := ∑ g : G, binaryToInt (v.uPump g t)
  uOff t := ∑ g : G, binaryToInt (v.uOff g t)
  pGen t := ∑ g : G, v.pGen g t
  pPump t := ∑ g : G, v.pPump g t
  soc := v.soc
  wGen := v.wGen
  wPump := v.wPump

theorem aggregatePshVars_def {G : Type*} [Fintype G] {T : ℕ} (v : StandardPshVars G T) :
    aggregatePshVars v =
      { uGen := fun t ↦ ∑ g : G, binaryToInt (v.uGen g t)
        uPump := fun t ↦ ∑ g : G, binaryToInt (v.uPump g t)
        uOff := fun t ↦ ∑ g : G, binaryToInt (v.uOff g t)
        pGen := fun t ↦ ∑ g : G, v.pGen g t
        pPump := fun t ↦ ∑ g : G, v.pPump g t
        soc := v.soc, wGen := v.wGen, wPump := v.wPump } := rfl

@[simp] theorem aggregatePshVars_uGen {G : Type*} [Fintype G] {T : ℕ}
    (v : StandardPshVars G T) (t : Fin T) :
    (aggregatePshVars v).uGen t = ∑ g : G, binaryToInt (v.uGen g t) := rfl

@[simp] theorem aggregatePshVars_uPump {G : Type*} [Fintype G] {T : ℕ}
    (v : StandardPshVars G T) (t : Fin T) :
    (aggregatePshVars v).uPump t = ∑ g : G, binaryToInt (v.uPump g t) := rfl

@[simp] theorem aggregatePshVars_uOff {G : Type*} [Fintype G] {T : ℕ}
    (v : StandardPshVars G T) (t : Fin T) :
    (aggregatePshVars v).uOff t = ∑ g : G, binaryToInt (v.uOff g t) := rfl

@[simp] theorem aggregatePshVars_pGen {G : Type*} [Fintype G] {T : ℕ}
    (v : StandardPshVars G T) (t : Fin T) :
    (aggregatePshVars v).pGen t = ∑ g : G, v.pGen g t := rfl

@[simp] theorem aggregatePshVars_pPump {G : Type*} [Fintype G] {T : ℕ}
    (v : StandardPshVars G T) (t : Fin T) :
    (aggregatePshVars v).pPump t = ∑ g : G, v.pPump g t := rfl

@[simp] theorem aggregatePshVars_soc {G : Type*} [Fintype G] {T : ℕ}
    (v : StandardPshVars G T) : (aggregatePshVars v).soc = v.soc := rfl

@[simp] theorem aggregatePshVars_wGen {G : Type*} [Fintype G] {T : ℕ}
    (v : StandardPshVars G T) : (aggregatePshVars v).wGen = v.wGen := rfl

@[simp] theorem aggregatePshVars_wPump {G : Type*} [Fintype G] {T : ℕ}
    (v : StandardPshVars G T) : (aggregatePshVars v).wPump = v.wPump := rfl

/-! ### Aggregated PSH and unit commitment feasibility predicates -/

section AggregatedPredicates
variable {T : ℕ} (n : ℕ) (unit : PshUnit) (res : Reservoir) (pGenInit pPumpInit : ℝ)
  (sol : AggregatedPshVars T)

/-- Literal feasibility predicate of the aggregated PSH formulation over `n` identical units
(without explicit nonnegativity bounds on the integer mode counts `uGen`, `uPump`, `uOff`). -/
def IsLiteralAggregatedPshFeasible : Prop :=
  (∀ t : Fin T, sol.uGen t + sol.uPump t + sol.uOff t = (n : ℤ)) ∧
    (∀ t : Fin T, unit.pGenMin * (sol.uGen t : ℝ) ≤ sol.pGen t ∧
      sol.pGen t ≤ unit.pGenMax * (sol.uGen t : ℝ)) ∧
    (∀ t : Fin T, unit.pPumpMin * (sol.uPump t : ℝ) ≤ sol.pPump t ∧
      sol.pPump t ≤ unit.pPumpMax * (sol.uPump t : ℝ)) ∧
    (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
    (∀ t : Fin T, (sol.uPump t : ℝ) ≤ (n : ℝ) * sol.wPump t ∧
      (sol.uGen t : ℝ) ≤ (n : ℝ) * sol.wGen t) ∧
    (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
      unit.alpha * prevAggPower pPumpInit sol.pPump t -
      unit.beta * prevAggPower pGenInit sol.pGen t) ∧
    (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
    (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
        unit.alpha * prevAggPower pPumpInit sol.pPump t ≤ res.socMax ∧
      res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
        unit.beta * prevAggPower pGenInit sol.pGen t) ∧
    (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧ (∀ t : Fin T, IsBinaryVal (sol.wPump t))

theorem isLiteralAggregatedPshFeasible_def :
    IsLiteralAggregatedPshFeasible n unit res pGenInit pPumpInit sol ↔
      (∀ t : Fin T, sol.uGen t + sol.uPump t + sol.uOff t = (n : ℤ)) ∧
        (∀ t : Fin T, unit.pGenMin * (sol.uGen t : ℝ) ≤ sol.pGen t ∧
          sol.pGen t ≤ unit.pGenMax * (sol.uGen t : ℝ)) ∧
        (∀ t : Fin T, unit.pPumpMin * (sol.uPump t : ℝ) ≤ sol.pPump t ∧
          sol.pPump t ≤ unit.pPumpMax * (sol.uPump t : ℝ)) ∧
        (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ t : Fin T, (sol.uPump t : ℝ) ≤ (n : ℝ) * sol.wPump t ∧
          (sol.uGen t : ℝ) ≤ (n : ℝ) * sol.wGen t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          unit.alpha * prevAggPower pPumpInit sol.pPump t -
          unit.beta * prevAggPower pGenInit sol.pGen t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T,
          sol.soc ⟨t.val, by omega⟩ + unit.alpha * prevAggPower pPumpInit sol.pPump t ≤
            res.socMax ∧
          res.socMin ≤
            sol.soc ⟨t.val, by omega⟩ - unit.beta * prevAggPower pGenInit sol.pGen t) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wPump t)) := Iff.rfl

@[simp, grind =]
theorem isLiteralAggregatedPshFeasible_iff :
    IsLiteralAggregatedPshFeasible n unit res pGenInit pPumpInit sol ↔
      (∀ t : Fin T, sol.uGen t + sol.uPump t + sol.uOff t = (n : ℤ)) ∧
        (∀ t : Fin T, unit.pGenMin * (sol.uGen t : ℝ) ≤ sol.pGen t ∧
          sol.pGen t ≤ unit.pGenMax * (sol.uGen t : ℝ)) ∧
        (∀ t : Fin T, unit.pPumpMin * (sol.uPump t : ℝ) ≤ sol.pPump t ∧
          sol.pPump t ≤ unit.pPumpMax * (sol.uPump t : ℝ)) ∧
        (∀ t : Fin T, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ t : Fin T, (sol.uPump t : ℝ) ≤ (n : ℝ) * sol.wPump t ∧
          (sol.uGen t : ℝ) ≤ (n : ℝ) * sol.wGen t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          unit.alpha * prevAggPower pPumpInit sol.pPump t -
          unit.beta * prevAggPower pGenInit sol.pGen t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T,
          sol.soc ⟨t.val, by omega⟩ + unit.alpha * prevAggPower pPumpInit sol.pPump t ≤
            res.socMax ∧
          res.socMin ≤
            sol.soc ⟨t.val, by omega⟩ - unit.beta * prevAggPower pGenInit sol.pGen t) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wGen t)) ∧
        (∀ t : Fin T, IsBinaryVal (sol.wPump t)) := Iff.rfl

/-- Repaired feasibility predicate of the aggregated PSH formulation over `n` identical units,
conjoining literal aggregated feasibility with nonnegativity of the integer mode counts `uGen`,
`uPump`, and `uOff`. -/
def IsAggregatedPshFeasible : Prop :=
  IsLiteralAggregatedPshFeasible n unit res pGenInit pPumpInit sol ∧
    (∀ t : Fin T, 0 ≤ sol.uGen t ∧ 0 ≤ sol.uPump t ∧ 0 ≤ sol.uOff t)

theorem isAggregatedPshFeasible_def :
    IsAggregatedPshFeasible n unit res pGenInit pPumpInit sol ↔
      IsLiteralAggregatedPshFeasible n unit res pGenInit pPumpInit sol ∧
        (∀ t : Fin T, 0 ≤ sol.uGen t ∧ 0 ≤ sol.uPump t ∧ 0 ≤ sol.uOff t) := Iff.rfl

@[simp, grind =]
theorem isAggregatedPshFeasible_iff :
    IsAggregatedPshFeasible n unit res pGenInit pPumpInit sol ↔
      IsLiteralAggregatedPshFeasible n unit res pGenInit pPumpInit sol ∧
        (∀ t : Fin T, 0 ≤ sol.uGen t ∧ 0 ≤ sol.uPump t ∧ 0 ≤ sol.uOff t) := Iff.rfl

end AggregatedPredicates

section AggregatedUc
variable {GTherm R : Type*} [Fintype GTherm] [Fintype R] {T : ℕ}
  (thermalUnits : GTherm → ThermalUnit) (nUnits : R → ℕ) (pshUnit : R → PshUnit)
  (reservoirs : R → Reservoir) (pGenInit pPumpInit : R → ℝ) (demand : Fin T → ℝ)
  (thermalSol : GTherm → ThermalUnitVars T) (pshSol : R → AggregatedPshVars T)

/-- System-wide feasibility of the day-ahead unit commitment problem with aggregated identical-unit
PSH plants: system power balance at every period, reservoir-by-reservoir aggregated PSH
feasibility, and unit-by-unit 3-bin thermal feasibility. -/
def IsAggregatedUcFeasible : Prop :=
  (∀ t : Fin T, (∑ g : GTherm, (thermalSol g).q t) +
      (∑ r : R, ((pshSol r).pGen t - (pshSol r).pPump t)) = demand t) ∧
    (∀ r : R, IsAggregatedPshFeasible (nUnits r) (pshUnit r) (reservoirs r)
      (pGenInit r) (pPumpInit r) (pshSol r)) ∧
    (∀ g : GTherm, IsThermalUnitFeasible (thermalUnits g) (thermalSol g))

theorem isAggregatedUcFeasible_def :
    IsAggregatedUcFeasible thermalUnits nUnits pshUnit reservoirs pGenInit pPumpInit demand
      thermalSol pshSol ↔
      (∀ t : Fin T, (∑ g : GTherm, (thermalSol g).q t) +
          (∑ r : R, ((pshSol r).pGen t - (pshSol r).pPump t)) = demand t) ∧
        (∀ r : R, IsAggregatedPshFeasible (nUnits r) (pshUnit r) (reservoirs r)
          (pGenInit r) (pPumpInit r) (pshSol r)) ∧
        (∀ g : GTherm, IsThermalUnitFeasible (thermalUnits g) (thermalSol g)) := Iff.rfl

@[simp, grind =]
theorem isAggregatedUcFeasible_iff :
    IsAggregatedUcFeasible thermalUnits nUnits pshUnit reservoirs pGenInit pPumpInit demand
      thermalSol pshSol ↔
      (∀ t : Fin T, (∑ g : GTherm, (thermalSol g).q t) +
          (∑ r : R, ((pshSol r).pGen t - (pshSol r).pPump t)) = demand t) ∧
        (∀ r : R, IsAggregatedPshFeasible (nUnits r) (pshUnit r) (reservoirs r)
          (pGenInit r) (pPumpInit r) (pshSol r)) ∧
        (∀ g : GTherm, IsThermalUnitFeasible (thermalUnits g) (thermalSol g)) := Iff.rfl

end AggregatedUc

/-- Witness on a 2-unit, 1-period fixed-speed-pump plant showing that literal aggregated
feasibility without nonnegativity on integer mode counts admits negative mode counts (`uPump = -1`)
excluded by `IsAggregatedPshFeasible`. -/
theorem exists_literalAggregated_not_feasible :
    ∃ (unit : PshUnit) (res : Reservoir) (sol : AggregatedPshVars 1),
      IsLiteralAggregatedPshFeasible 2 unit res 0 0 sol ∧
        ¬ IsAggregatedPshFeasible 2 unit res 0 0 sol := by
  let unit : PshUnit := ⟨100, 200, 200, 200, 9 / 10, 9 / 10⟩
  let res : Reservoir := ⟨1000, 3500, 2600, 2600⟩
  let sol : AggregatedPshVars 1 :=
    { uGen := fun _ ↦ 2, uPump := fun _ ↦ -1, uOff := fun _ ↦ 1
      pGen := fun _ ↦ 200, pPump := fun _ ↦ -200, soc := fun _ ↦ 2600
      wGen := fun _ ↦ 1, wPump := fun _ ↦ 0 }
  refine ⟨unit, res, sol, ?_, ?_⟩
  · rw [isLiteralAggregatedPshFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩ <;> intro t <;>
      fin_cases t <;> (simp only [prevAggPower_def, isBinaryVal_iff, unit, res, sol]; norm_num)
  · intro h
    rw [isAggregatedPshFeasible_iff] at h
    have hnonneg := (h.2 0).2.1
    simp [sol] at hnonneg

/-! ### Projection and individual-unit schedule recovery -/

/-- Under full symmetric structure `∀ g, units g = unit`, the aggregation `aggregatePshVars v` of
any standard feasible schedule `v` is feasible for the aggregated PSH formulation. -/
theorem isAggregatedPshFeasible_aggregatePshVars {G : Type*} [Fintype G] {T : ℕ}
    {units : G → PshUnit} {unit : PshUnit} {res : Reservoir} {pGenInit pPumpInit : G → ℝ}
    {v : StandardPshVars G T} (hunits : ∀ g : G, units g = unit)
    (hv : IsStandardPshFeasible units res pGenInit pPumpInit v) :
    IsAggregatedPshFeasible (Fintype.card G) unit res
      (∑ g : G, pGenInit g) (∑ g : G, pPumpInit g) (aggregatePshVars v) := by
  rw [isStandardPshFeasible_iff] at hv
  rcases hv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  have huG_cast : ∀ t : Fin T,
      ((aggregatePshVars v).uGen t : ℝ) = ∑ g : G, v.uGen g t := fun t ↦ by
    simp [coe_binaryToInt_of_isBinaryVal (h9 _ t)]
  have huP_cast : ∀ t : Fin T,
      ((aggregatePshVars v).uPump t : ℝ) = ∑ g : G, v.uPump g t := fun t ↦ by
    simp [coe_binaryToInt_of_isBinaryVal (h10 _ t)]
  have huO_cast : ∀ t : Fin T,
      ((aggregatePshVars v).uOff t : ℝ) = ∑ g : G, v.uOff g t := fun t ↦ by
    simp [coe_binaryToInt_of_isBinaryVal (h11 _ t)]
  rw [isAggregatedPshFeasible_iff, isLiteralAggregatedPshFeasible_iff]
  refine ⟨⟨?_, ?_, ?_, h4, ?_, ?_, h7, ?_, h12, h13⟩, ?_⟩
  · intro t
    have hreal : ((aggregatePshVars v).uGen t + (aggregatePshVars v).uPump t +
        (aggregatePshVars v).uOff t : ℝ) = ((Fintype.card G : ℤ) : ℝ) := by
      push_cast
      rw [huG_cast t, huP_cast t, huO_cast t, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      simp [h1 _ t]
    exact_mod_cast hreal
  · intro t
    rw [huG_cast t, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun g _ ↦ ?_, Finset.sum_le_sum fun g _ ↦ ?_⟩
    · simpa [hunits g] using (h2 g t).1
    · simpa [hunits g] using (h2 g t).2
  · intro t
    rw [huP_cast t, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun g _ ↦ ?_, Finset.sum_le_sum fun g _ ↦ ?_⟩
    · simpa [hunits g] using (h3 g t).1
    · simpa [hunits g] using (h3 g t).2
  · intro t
    rw [huP_cast t, huG_cast t]
    refine ⟨(Finset.sum_le_sum fun g _ ↦ (h5 g t).1).trans (by simp),
      (Finset.sum_le_sum fun g _ ↦ (h5 g t).2).trans (by simp)⟩
  · intro t
    have hrec := h6 t
    simp only [hunits, ← Finset.mul_sum, sum_prevUnitPower_eq] at hrec
    exact hrec
  · intro t
    have hti := h8 t
    simp only [hunits, ← Finset.mul_sum, sum_prevUnitPower_eq] at hti
    exact hti
  · intro t
    exact ⟨Finset.sum_nonneg fun g _ ↦ binaryToInt_nonneg _,
      Finset.sum_nonneg fun g _ ↦ binaryToInt_nonneg _,
      Finset.sum_nonneg fun g _ ↦ binaryToInt_nonneg _⟩

private lemma agg_mode_excl {n : ℕ} {uG uP : ℤ} {wG wP : ℝ}
    (huG : 0 ≤ uG) (huP : 0 ≤ uP) (hw : wP + wG ≤ 1)
    (huPw : (uP : ℝ) ≤ (n : ℝ) * wP) (huGw : (uG : ℝ) ≤ (n : ℝ) * wG)
    (hwG : IsBinaryVal wG) (hwP : IsBinaryVal wP) :
    uP = 0 ∨ uG = 0 := by
  rw [isBinaryVal_iff] at hwG hwP
  rcases hwP with rfl | rfl
  · exact Or.inl (le_antisymm (by exact_mod_cast (by simpa using huPw : (uP : ℝ) ≤ 0)) huP)
  · have hwG0 : wG = 0 := by rcases hwG with rfl | rfl <;> [rfl; linarith]
    exact Or.inr (le_antisymm (by exact_mod_cast (by simpa [hwG0] using huGw : (uG : ℝ) ≤ 0)) huG)

private lemma unit_ind_le_plant {G : Type*} [Fintype G] [DecidableEq G]
    {S : Finset G} {u : ℤ} {w : ℝ} (hu : 0 ≤ u) (hcard : S.card = u.toNat)
    (huw : (u : ℝ) ≤ (Fintype.card G : ℝ) * w) (hw : IsBinaryVal w) (g : G) :
    (if g ∈ S then (1 : ℝ) else 0) ≤ w := by
  by_cases hg : g ∈ S
  · have hpos : 0 < S.card := Finset.card_pos.2 ⟨g, hg⟩
    have hu_ne : u ≠ 0 := by omega
    have hw1 : w = 1 := by
      rcases isBinaryVal_iff.1 hw with rfl | rfl
      · exact absurd (le_antisymm (by exact_mod_cast (by simpa using huw : (u : ℝ) ≤ 0)) hu) hu_ne
      · rfl
    simp [hg, hw1]
  · simp [hg, hw.nonneg]

private lemma exists_period_recovery {G : Type*} [Fintype G]
    (unit : PshUnit) (uG uP uO : ℤ) (pG pP wG wP : ℝ)
    (huG : 0 ≤ uG) (huP : 0 ≤ uP) (huO : 0 ≤ uO)
    (hsum : uG + uP + uO = (Fintype.card G : ℤ))
    (hpG : unit.pGenMin * (uG : ℝ) ≤ pG ∧ pG ≤ unit.pGenMax * (uG : ℝ))
    (hpP : unit.pPumpMin * (uP : ℝ) ≤ pP ∧ pP ≤ unit.pPumpMax * (uP : ℝ))
    (hw : wP + wG ≤ 1)
    (huPw : (uP : ℝ) ≤ (Fintype.card G : ℝ) * wP)
    (huGw : (uG : ℝ) ≤ (Fintype.card G : ℝ) * wG)
    (hwG : IsBinaryVal wG) (hwP : IsBinaryVal wP) :
    ∃ (uGen uPump uOff pGen pPump : G → ℝ),
      (∀ g, uGen g + uPump g + uOff g = 1) ∧
      (∀ g, unit.pGenMin * uGen g ≤ pGen g ∧ pGen g ≤ unit.pGenMax * uGen g) ∧
      (∀ g, unit.pPumpMin * uPump g ≤ pPump g ∧ pPump g ≤ unit.pPumpMax * uPump g) ∧
      (∀ g, uPump g ≤ wP ∧ uGen g ≤ wG) ∧
      (∀ g, IsBinaryVal (uGen g) ∧ IsBinaryVal (uPump g) ∧ IsBinaryVal (uOff g)) ∧
      (∑ g, binaryToInt (uGen g)) = uG ∧
      (∑ g, binaryToInt (uPump g)) = uP ∧
      (∑ g, binaryToInt (uOff g)) = uO ∧
      (∑ g, pGen g) = pG ∧
      (∑ g, pPump g) = pP := by
  classical
  have hkG_le : uG.toNat ≤ Fintype.card G := by omega
  have hkP_le : uP.toNat ≤ Fintype.card G := by omega
  have hkG_cast : ((uG.toNat : ℕ) : ℝ) = (uG : ℝ) := by exact_mod_cast Int.toNat_of_nonneg huG
  have hkP_cast : ((uP.toNat : ℕ) : ℝ) = (uP : ℝ) := by exact_mod_cast Int.toNat_of_nonneg huP
  obtain ⟨SGen, pGen, hSGen_card, hpGen_mem, hpGen_zero, hpGen_sum⟩ :=
    @Order.exists_uniform_subset_sum_eq G _ _ ℝ _ _ _ uG.toNat hkG_le
      unit.pGenMin unit.pGenMax pG
      (by rw [hkG_cast, mul_comm]; exact hpG.1) (by rw [hkG_cast, mul_comm]; exact hpG.2)
  obtain ⟨SPump, pPump, hSPump_card, hpPump_mem, hpPump_zero, hpPump_sum⟩ :=
    @Order.exists_uniform_subset_sum_eq G _ _ ℝ _ _ _ uP.toNat hkP_le
      unit.pPumpMin unit.pPumpMax pP
      (by rw [hkP_cast, mul_comm]; exact hpP.1) (by rw [hkP_cast, mul_comm]; exact hpP.2)
  have hdisj : Disjoint SGen SPump := by
    rcases agg_mode_excl huG huP hw huPw huGw hwG hwP with rfl | rfl
    · simp [Finset.card_eq_zero.1 (by simpa using hSPump_card)]
    · simp [Finset.card_eq_zero.1 (by simpa using hSGen_card)]
  have huG_sum : (∑ g : G, binaryToInt (if g ∈ SGen then 1 else 0)) = uG := by
    rw [sum_binaryToInt_ite_mem, hSGen_card]; exact Int.toNat_of_nonneg huG
  have huP_sum : (∑ g : G, binaryToInt (if g ∈ SPump then 1 else 0)) = uP := by
    rw [sum_binaryToInt_ite_mem, hSPump_card]; exact Int.toNat_of_nonneg huP
  refine ⟨fun g ↦ if g ∈ SGen then 1 else 0, fun g ↦ if g ∈ SPump then 1 else 0,
    fun g ↦ if g ∈ SGen ∨ g ∈ SPump then 0 else 1, pGen, pPump,
    ?_, ?_, ?_, ?_, ?_, huG_sum, huP_sum, ?_, hpGen_sum, hpPump_sum⟩
  · intro g
    by_cases hgG : g ∈ SGen
    · simp [hgG, Finset.disjoint_left.1 hdisj hgG]
    · by_cases hgP : g ∈ SPump <;> simp [hgG, hgP]
  · intro g
    by_cases hgG : g ∈ SGen
    · simpa [hgG] using hpGen_mem g hgG
    · simp [hgG, hpGen_zero g (Finset.mem_sdiff.2 ⟨Finset.mem_univ g, hgG⟩)]
  · intro g
    by_cases hgP : g ∈ SPump
    · simpa [hgP] using hpPump_mem g hgP
    · simp [hgP, hpPump_zero g (Finset.mem_sdiff.2 ⟨Finset.mem_univ g, hgP⟩)]
  · exact fun g ↦ ⟨unit_ind_le_plant huP hSPump_card huPw hwP g,
      unit_ind_le_plant huG hSGen_card huGw hwG g⟩
  · intro g
    dsimp only
    refine ⟨by split_ifs <;> simp, by split_ifs <;> simp, by split_ifs <;> simp⟩
  · dsimp only
    have hsum_one : ∑ g : G, (binaryToInt (if g ∈ SGen then 1 else 0) +
        binaryToInt (if g ∈ SPump then 1 else 0) +
        binaryToInt (if g ∈ SGen ∨ g ∈ SPump then 0 else 1)) = (Fintype.card G : ℤ) := by
      refine (Finset.sum_eq_card_nsmul (b := (1 : ℤ)) fun g _ ↦ ?_).trans (by simp)
      by_cases hgG : g ∈ SGen
      · simp [hgG, Finset.disjoint_left.1 hdisj hgG]
      · by_cases hgP : g ∈ SPump <;> simp [hgG, hgP]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, huG_sum, huP_sum] at hsum_one
    omega

/-- Given any aggregated feasible solution `sol` over `Fintype.card G` identical units, one can
recover an individual-unit standard feasible schedule `v : StandardPshVars G T` whose aggregation
equals `sol`. -/
theorem exists_standard_of_isAggregatedPshFeasible {G : Type*} [Fintype G] {T : ℕ}
    {unit : PshUnit} {res : Reservoir} {pGenInit pPumpInit : G → ℝ}
    {sol : AggregatedPshVars T}
    (hsol : IsAggregatedPshFeasible (Fintype.card G) unit res
      (∑ g : G, pGenInit g) (∑ g : G, pPumpInit g) sol) :
    ∃ v : StandardPshVars G T,
      IsStandardPshFeasible (fun _ ↦ unit) res pGenInit pPumpInit v ∧
        aggregatePshVars v = sol := by
  classical
  rw [isAggregatedPshFeasible_iff, isLiteralAggregatedPshFeasible_iff] at hsol
  rcases hsol with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hnonneg⟩
  have hper : ∀ t : Fin T, ∃ (uGen uPump uOff pGen pPump : G → ℝ),
      (∀ g, uGen g + uPump g + uOff g = 1) ∧
      (∀ g, unit.pGenMin * uGen g ≤ pGen g ∧ pGen g ≤ unit.pGenMax * uGen g) ∧
      (∀ g, unit.pPumpMin * uPump g ≤ pPump g ∧ pPump g ≤ unit.pPumpMax * uPump g) ∧
      (∀ g, uPump g ≤ sol.wPump t ∧ uGen g ≤ sol.wGen t) ∧
      (∀ g, IsBinaryVal (uGen g) ∧ IsBinaryVal (uPump g) ∧ IsBinaryVal (uOff g)) ∧
      (∑ g, binaryToInt (uGen g)) = sol.uGen t ∧
      (∑ g, binaryToInt (uPump g)) = sol.uPump t ∧
      (∑ g, binaryToInt (uOff g)) = sol.uOff t ∧
      (∑ g, pGen g) = sol.pGen t ∧
      (∑ g, pPump g) = sol.pPump t := fun t ↦
    exists_period_recovery unit (sol.uGen t) (sol.uPump t) (sol.uOff t)
      (sol.pGen t) (sol.pPump t) (sol.wGen t) (sol.wPump t)
      (hnonneg t).1 (hnonneg t).2.1 (hnonneg t).2.2 (h1 t) (h2 t) (h3 t) (h4 t)
      (h5 t).1 (h5 t).2 (h9 t) (h10 t)
  choose uGen uPump uOff pGen pPump hsum hpG hpP hw hbin huGs huPs huOs hpGs hpPs using hper
  let v : StandardPshVars G T :=
    { uGen := fun g t ↦ uGen t g, uPump := fun g t ↦ uPump t g, uOff := fun g t ↦ uOff t g
      pGen := fun g t ↦ pGen t g, pPump := fun g t ↦ pPump t g, soc := sol.soc
      wGen := sol.wGen, wPump := sol.wPump }
  have hpGs_fun : (fun s ↦ ∑ g : G, v.pGen g s) = sol.pGen := funext hpGs
  have hpPs_fun : (fun s ↦ ∑ g : G, v.pPump g s) = sol.pPump := funext hpPs
  refine ⟨v, ?_, ?_⟩
  · rw [isStandardPshFeasible_iff]
    refine ⟨fun g t ↦ hsum t g, fun g t ↦ hpG t g, fun g t ↦ hpP t g, h4,
      fun g t ↦ hw t g, ?_, h7, ?_, fun g t ↦ (hbin t g).1, fun g t ↦ (hbin t g).2.1,
      fun g t ↦ (hbin t g).2.2, h9, h10⟩
    · intro t
      have hrec := h6 t
      simp only [← hpGs_fun, ← hpPs_fun, ← sum_prevUnitPower_eq, Finset.mul_sum] at hrec
      exact hrec
    · intro t
      have hti := h8 t
      simp only [← hpGs_fun, ← hpPs_fun, ← sum_prevUnitPower_eq, Finset.mul_sum] at hti
      exact hti
  · exact AggregatedPshVars.ext (funext huGs) (funext huPs) (funext huOs) (funext hpGs)
      (funext hpPs) rfl rfl rfl

/-- Exact projection equivalence: an aggregated schedule `sol` is feasible for
`IsAggregatedPshFeasible` if and only if it is the aggregation `aggregatePshVars v` of some
standard feasible schedule `v`. -/
theorem isAggregatedPshFeasible_iff_exists_standard {G : Type*} [Fintype G] {T : ℕ}
    {unit : PshUnit} {res : Reservoir} {pGenInit pPumpInit : G → ℝ}
    {sol : AggregatedPshVars T} :
    IsAggregatedPshFeasible (Fintype.card G) unit res
        (∑ g : G, pGenInit g) (∑ g : G, pPumpInit g) sol ↔
      ∃ v : StandardPshVars G T,
        IsStandardPshFeasible (fun _ ↦ unit) res pGenInit pPumpInit v ∧
          aggregatePshVars v = sol := by
  refine ⟨exists_standard_of_isAggregatedPshFeasible, ?_⟩
  rintro ⟨v, hv, rfl⟩
  exact isAggregatedPshFeasible_aggregatePshVars (fun _ ↦ rfl) hv

/-! ### Symmetry-breaking fiber cardinalities -/

/-- Period-level symmetry-breaking fiber of binary unit mode assignments `(uGen, uPump, uOff)`
over unit index type `G` that aggregate to `(uG, uP, uO)`. -/
def PeriodModeFiber (G : Type*) [Fintype G] (uG uP uO : ℤ) : Type _ :=
  { m : G → ℝ × ℝ × ℝ //
    (∀ g, IsBinaryVal (m g).1 ∧ IsBinaryVal (m g).2.1 ∧ IsBinaryVal (m g).2.2 ∧
      (m g).1 + (m g).2.1 + (m g).2.2 = 1) ∧
    (∑ g : G, binaryToInt (m g).1) = uG ∧
    (∑ g : G, binaryToInt (m g).2.1) = uP ∧
    (∑ g : G, binaryToInt (m g).2.2) = uO }

noncomputable instance instFintypePeriodModeFiber (G : Type*) [Fintype G] (uG uP uO : ℤ) :
    Fintype (PeriodModeFiber G uG uP uO) := by
  classical
  refine Fintype.ofEquiv
    { b : G → Bool × Bool × Bool //
      (∀ g, (if (b g).1 then (1 : ℝ) else 0) + (if (b g).2.1 then 1 else 0) +
        (if (b g).2.2 then 1 else 0) = 1) ∧
      (∑ g : G, if (b g).1 then (1 : ℤ) else 0) = uG ∧
      (∑ g : G, if (b g).2.1 then (1 : ℤ) else 0) = uP ∧
      (∑ g : G, if (b g).2.2 then (1 : ℤ) else 0) = uO }
    { toFun := fun b ↦
        ⟨fun g ↦ (if (b.1 g).1 then 1 else 0, if (b.1 g).2.1 then 1 else 0,
            if (b.1 g).2.2 then 1 else 0),
          fun g ↦ ⟨by cases (b.1 g).1 <;> simp, by cases (b.1 g).2.1 <;> simp,
            by cases (b.1 g).2.2 <;> simp, b.2.1 g⟩,
          Eq.trans (Finset.sum_congr rfl fun g _ ↦ by cases h : (b.1 g).1 <;> simp [h]) b.2.2.1,
          Eq.trans (Finset.sum_congr rfl fun g _ ↦ by cases h : (b.1 g).2.1 <;> simp [h])
            b.2.2.2.1,
          Eq.trans (Finset.sum_congr rfl fun g _ ↦ by cases h : (b.1 g).2.2 <;> simp [h])
            b.2.2.2.2⟩
      invFun := fun m ↦
        ⟨fun g ↦ (decide ((m.1 g).1 = 1), decide ((m.1 g).2.1 = 1), decide ((m.1 g).2.2 = 1)),
          fun g ↦ by
            obtain ⟨h1, h2, h3, hsum⟩ := m.2.1 g
            rcases isBinaryVal_iff.1 h1 with h1 | h1 <;>
              rcases isBinaryVal_iff.1 h2 with h2 | h2 <;>
              rcases isBinaryVal_iff.1 h3 with h3 | h3 <;>
              simp [h1, h2, h3] at hsum ⊢,
          Eq.trans (Finset.sum_congr rfl fun g _ ↦ by
            rcases isBinaryVal_iff.1 (m.2.1 g).1 with h | h <;> simp [h]) m.2.2.1,
          Eq.trans (Finset.sum_congr rfl fun g _ ↦ by
            rcases isBinaryVal_iff.1 (m.2.1 g).2.1 with h | h <;> simp [h]) m.2.2.2.1,
          Eq.trans (Finset.sum_congr rfl fun g _ ↦ by
            rcases isBinaryVal_iff.1 (m.2.1 g).2.2.1 with h | h <;> simp [h]) m.2.2.2.2⟩
      left_inv := fun b ↦ Subtype.ext <| funext fun g ↦ Prod.ext
        (by cases h : (b.1 g).1 <;> simp [h])
        (Prod.ext (by cases h : (b.1 g).2.1 <;> simp [h])
          (by cases h : (b.1 g).2.2 <;> simp [h]))
      right_inv := fun m ↦ Subtype.ext <| funext fun g ↦ Prod.ext
        (by rcases isBinaryVal_iff.1 (m.2.1 g).1 with h | h <;> simp [h])
        (Prod.ext (by rcases isBinaryVal_iff.1 (m.2.1 g).2.1 with h | h <;> simp [h])
          (by rcases isBinaryVal_iff.1 (m.2.1 g).2.2.1 with h | h <;> simp [h])) }

/-- Horizon-wide symmetry-breaking fiber of binary unit mode schedules `(uGen, uPump, uOff)`
over unit index type `G` and horizon `T` that aggregate to `(uG, uP, uO)` at every period. -/
def ScheduleModeFiber (G : Type*) [Fintype G] (T : ℕ) (uG uP uO : Fin T → ℤ) : Type _ :=
  { m : Fin T → G → ℝ × ℝ × ℝ //
    (∀ t g, IsBinaryVal (m t g).1 ∧ IsBinaryVal (m t g).2.1 ∧ IsBinaryVal (m t g).2.2 ∧
      (m t g).1 + (m t g).2.1 + (m t g).2.2 = 1) ∧
    (∀ t, (∑ g : G, binaryToInt (m t g).1) = uG t) ∧
    (∀ t, (∑ g : G, binaryToInt (m t g).2.1) = uP t) ∧
    (∀ t, (∑ g : G, binaryToInt (m t g).2.2) = uO t) }

/-- Decomposition equivalence between a horizon-wide `ScheduleModeFiber` and a dependent family of
per-period `PeriodModeFiber`s. -/
def scheduleModeFiberEquiv (G : Type*) [Fintype G] (T : ℕ) (uG uP uO : Fin T → ℤ) :
    ScheduleModeFiber G T uG uP uO ≃ ∀ t : Fin T, PeriodModeFiber G (uG t) (uP t) (uO t) where
  toFun m t := ⟨m.1 t, m.2.1 t, m.2.2.1 t, m.2.2.2.1 t, m.2.2.2.2 t⟩
  invFun f := ⟨fun t ↦ (f t).1, fun t ↦ (f t).2.1, fun t ↦ (f t).2.2.1,
    fun t ↦ (f t).2.2.2.1, fun t ↦ (f t).2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem scheduleModeFiberEquiv_apply (G : Type*) [Fintype G] (T : ℕ) (uG uP uO : Fin T → ℤ)
    (m : ScheduleModeFiber G T uG uP uO) (t : Fin T) :
    scheduleModeFiberEquiv G T uG uP uO m t =
      ⟨m.1 t, m.2.1 t, m.2.2.1 t, m.2.2.2.1 t, m.2.2.2.2 t⟩ := rfl

@[simp]
theorem scheduleModeFiberEquiv_symm_apply (G : Type*) [Fintype G] (T : ℕ)
    (uG uP uO : Fin T → ℤ) (f : ∀ t : Fin T, PeriodModeFiber G (uG t) (uP t) (uO t)) :
    (scheduleModeFiberEquiv G T uG uP uO).symm f =
      ⟨fun t ↦ (f t).1, fun t ↦ (f t).2.1, fun t ↦ (f t).2.2.1,
        fun t ↦ (f t).2.2.2.1, fun t ↦ (f t).2.2.2.2⟩ := rfl

noncomputable instance instFintypeScheduleModeFiber (G : Type*) [Fintype G] (T : ℕ)
    (uG uP uO : Fin T → ℤ) : Fintype (ScheduleModeFiber G T uG uP uO) :=
  Fintype.ofEquiv (∀ t : Fin T, PeriodModeFiber G (uG t) (uP t) (uO t))
    (scheduleModeFiberEquiv G T uG uP uO).symm

private lemma sum_binaryToInt_eq_zero_imp {G : Type*} [Fintype G] (f : G → ℝ)
    (hbin : ∀ g, IsBinaryVal (f g)) (hsum : (∑ g : G, binaryToInt (f g)) = 0) (g : G) :
    f g = 0 := by
  have hzero : binaryToInt (f g) = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ binaryToInt_nonneg (f x)) |>.1 hsum g
      (Finset.mem_univ g)
  exact eq_zero_of_isBinaryVal_of_binaryToInt_eq_zero (hbin g) hzero

private lemma card_periodModeFiber_pumpZero (G : Type*) [Fintype G]
    {uG uO : ℤ} (huG : 0 ≤ uG) (hsum : uG + 0 + uO = (Fintype.card G : ℤ)) :
    Fintype.card (PeriodModeFiber G uG 0 uO) = Nat.choose (Fintype.card G) uG.toNat := by
  classical
  let e : PeriodModeFiber G uG 0 uO ≃
      Finset.powersetCard uG.toNat (Finset.univ : Finset G) :=
    { toFun := fun m ↦ ⟨Finset.univ.filter (fun g : G ↦ (m.1 g).1 = 1), by
        refine Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩
        have hcard : ((Finset.univ.filter (fun g : G ↦ (m.1 g).1 = 1)).card : ℤ) = uG := by
          refine Eq.trans ?_ m.2.2.1
          have hcongr : (∑ g : G, if (m.1 g).1 = 1 then (1 : ℤ) else 0) =
              ∑ g : G, binaryToInt (m.1 g).1 :=
            Finset.sum_congr rfl fun g _ ↦ (binaryToInt_def _).symm
          rw [← hcongr, ← Finset.sum_filter]
          simp
        exact_mod_cast (hcard.trans (Int.toNat_of_nonneg huG).symm)⟩
      invFun := fun S ↦
        ⟨fun g ↦ if g ∈ S.1 then (1, 0, 0) else (0, 0, 1),
          fun g ↦ by dsimp only; split_ifs <;> simp,
          by
            dsimp only
            simp only [apply_ite Prod.fst, sum_binaryToInt_ite_mem,
              (Finset.mem_powersetCard.1 S.2).2, Int.toNat_of_nonneg huG],
          by
            dsimp only
            exact Finset.sum_eq_zero fun g _ ↦ by split_ifs <;> simp,
          by
            dsimp only
            have h1 : (∑ g : G, binaryToInt (if g ∈ S.1 then ((1, 0, 0) : ℝ × ℝ × ℝ) else
                (0, 0, 1)).1) = uG := by
              simp only [apply_ite Prod.fst, sum_binaryToInt_ite_mem,
                (Finset.mem_powersetCard.1 S.2).2, Int.toNat_of_nonneg huG]
            have htot : (∑ g : G, binaryToInt (if g ∈ S.1 then ((1, 0, 0) : ℝ × ℝ × ℝ) else
                (0, 0, 1)).2.2) + (∑ g : G, binaryToInt (if g ∈ S.1 then
                ((1, 0, 0) : ℝ × ℝ × ℝ) else (0, 0, 1)).1) = (Fintype.card G : ℤ) := by
              rw [← Finset.sum_add_distrib]
              refine (Finset.sum_eq_card_nsmul (b := (1 : ℤ)) fun g _ ↦ ?_).trans (by simp)
              split_ifs <;> simp
            omega⟩
      left_inv := fun m ↦ by
        have hp0 : ∀ g : G, (m.1 g).2.1 = 0 := fun g ↦
          sum_binaryToInt_eq_zero_imp (fun x ↦ (m.1 x).2.1) (fun x ↦ (m.2.1 x).2.1)
            m.2.2.2.1 g
        refine Subtype.ext <| funext fun g ↦ Prod.ext ?_ (Prod.ext ?_ ?_)
        · by_cases hg : (m.1 g).1 = 1
          · simp [hg]
          · simp [(isBinaryVal_iff.1 (m.2.1 g).1).resolve_right hg]
        · by_cases hg : (m.1 g).1 = 1 <;> simp [hg, hp0 g]
        · have hsum1 := (m.2.1 g).2.2.2
          have hpg := hp0 g
          by_cases hg : (m.1 g).1 = 1
          · simp [hg, (by linarith : (m.1 g).2.2 = 0)]
          · have hg0 : (m.1 g).1 = 0 := (isBinaryVal_iff.1 (m.2.1 g).1).resolve_right hg
            simp [hg, (by linarith : (m.1 g).2.2 = 1)]
      right_inv := fun S ↦ by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, apply_ite Prod.fst]
        by_cases hg : g ∈ S.1 <;> simp [hg] }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

private def swapGenPumpFiber {G : Type*} [Fintype G] (uG uP uO : ℤ) :
    PeriodModeFiber G uG uP uO ≃ PeriodModeFiber G uP uG uO :=
  let f : ∀ {a b c : ℤ}, PeriodModeFiber G a b c → PeriodModeFiber G b a c := fun m ↦
    ⟨fun g ↦ ((m.1 g).2.1, (m.1 g).1, (m.1 g).2.2),
      fun g ↦ ⟨(m.2.1 g).2.1, (m.2.1 g).1, (m.2.1 g).2.2.1, by linarith [(m.2.1 g).2.2.2]⟩,
      m.2.2.2.1, m.2.2.1, m.2.2.2.2⟩
  { toFun := f, invFun := f, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Exact symmetry-breaking fiber cardinality for a single period: the number of binary unit mode
assignments over `G` aggregating to `(uG, uP, uO)` equals `Nat.choose (Fintype.card G)
(uP + uG).toNat`. -/
theorem card_periodModeFiber (G : Type*) [Fintype G] {uG uP uO : ℤ}
    (huG : 0 ≤ uG) (huP : 0 ≤ uP)
    (hsum : uG + uP + uO = (Fintype.card G : ℤ)) (hexcl : uP = 0 ∨ uG = 0) :
    Fintype.card (PeriodModeFiber G uG uP uO) =
      Nat.choose (Fintype.card G) (uP + uG).toNat := by
  rcases hexcl with rfl | rfl
  · simp only [zero_add]
    exact card_periodModeFiber_pumpZero G huG hsum
  · simp only [add_zero]
    rw [Fintype.card_congr (swapGenPumpFiber 0 uP uO)]
    exact card_periodModeFiber_pumpZero G huP (by omega)

/-- Exact symmetry-breaking fiber cardinality over horizon `T`: the number of binary unit mode
schedules over `G` aggregating to `(uG, uP, uO)` equals
`∏ t : Fin T, Nat.choose (Fintype.card G) (uP t + uG t).toNat`. -/
theorem card_scheduleModeFiber (G : Type*) [Fintype G] (T : ℕ) (uG uP uO : Fin T → ℤ)
    (huG : ∀ t, 0 ≤ uG t) (huP : ∀ t, 0 ≤ uP t)
    (hsum : ∀ t, uG t + uP t + uO t = (Fintype.card G : ℤ))
    (hexcl : ∀ t, uP t = 0 ∨ uG t = 0) :
    Fintype.card (ScheduleModeFiber G T uG uP uO) =
      ∏ t : Fin T, Nat.choose (Fintype.card G) (uP t + uG t).toNat := by
  rw [Fintype.card_congr (scheduleModeFiberEquiv G T uG uP uO), Fintype.card_pi]
  exact Finset.prod_congr rfl fun t _ ↦
    card_periodModeFiber G (huG t) (huP t) (hsum t) (hexcl t)

/-- Symmetry-breaking fiber cardinality evaluated at any aggregated feasible solution `sol`. -/
theorem card_scheduleModeFiber_of_feasible {G : Type*} [Fintype G] {T : ℕ}
    {unit : PshUnit} {res : Reservoir} {pGenInit pPumpInit : ℝ}
    {sol : AggregatedPshVars T}
    (hsol : IsAggregatedPshFeasible (Fintype.card G) unit res pGenInit pPumpInit sol) :
    Fintype.card (ScheduleModeFiber G T sol.uGen sol.uPump sol.uOff) =
      ∏ t : Fin T, Nat.choose (Fintype.card G) (sol.uPump t + sol.uGen t).toNat := by
  rw [isAggregatedPshFeasible_iff, isLiteralAggregatedPshFeasible_iff] at hsol
  rcases hsol with ⟨⟨h1, _, _, h4, h5, _, _, _, h9, h10⟩, hnonneg⟩
  exact card_scheduleModeFiber G T sol.uGen sol.uPump sol.uOff
    (fun t ↦ (hnonneg t).1) (fun t ↦ (hnonneg t).2.1) h1
    (fun t ↦ agg_mode_excl (hnonneg t).1 (hnonneg t).2.1 (h4 t) (h5 t).1 (h5 t).2
      (h9 t) (h10 t))

/-! ### Day-ahead unit commitment equivalence -/

/-- Projection equivalence between standard day-ahead unit commitment with identical-unit PSH
plants and the aggregated day-ahead unit commitment formulation. -/
theorem ucStandard_iff_ucAggregated
    {GTherm R : Type*} [Fintype GTherm] [Fintype R] {G : R → Type*} [∀ r, Fintype (G r)]
    {T : ℕ} (thermalUnits : GTherm → ThermalUnit) (pshUnit : R → PshUnit)
    (reservoirs : R → Reservoir) (pGenInit pPumpInit : ∀ r, G r → ℝ) (demand : Fin T → ℝ)
    (thermalSol : GTherm → ThermalUnitVars T) (pshSol : R → AggregatedPshVars T) :
    (∃ v : ∀ r, StandardPshVars (G r) T,
      IsStandardUcFeasible thermalUnits (fun r _ ↦ pshUnit r) reservoirs pGenInit pPumpInit
        demand thermalSol v ∧
      (∀ r, aggregatePshVars (v r) = pshSol r)) ↔
    IsAggregatedUcFeasible thermalUnits (fun r ↦ Fintype.card (G r)) pshUnit reservoirs
      (fun r ↦ ∑ g : G r, pGenInit r g) (fun r ↦ ∑ g : G r, pPumpInit r g)
      demand thermalSol pshSol := by
  constructor
  · rintro ⟨v, hvStd, hvAgg⟩
    rw [isStandardUcFeasible_iff] at hvStd
    rcases hvStd with ⟨hbal, hpsh, htherm⟩
    rw [isAggregatedUcFeasible_iff]
    refine ⟨fun t ↦ ?_, fun r ↦ ?_, htherm⟩
    · have hsum : (∑ r : R, ((pshSol r).pGen t - (pshSol r).pPump t)) =
          ∑ r : R, ∑ g : G r, ((v r).pGen g t - (v r).pPump g t) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [← hvAgg r, aggregatePshVars_pGen, aggregatePshVars_pPump, Finset.sum_sub_distrib]
      rw [hsum]; exact hbal t
    · rw [← hvAgg r]
      exact isAggregatedPshFeasible_aggregatePshVars (fun _ ↦ rfl) (hpsh r)
  · intro hAgg
    rw [isAggregatedUcFeasible_iff] at hAgg
    rcases hAgg with ⟨hbal, hpsh, htherm⟩
    have hrec : ∀ r : R, ∃ vr : StandardPshVars (G r) T,
        IsStandardPshFeasible (fun _ ↦ pshUnit r) (reservoirs r) (pGenInit r) (pPumpInit r) vr ∧
          aggregatePshVars vr = pshSol r :=
      fun r ↦ exists_standard_of_isAggregatedPshFeasible (hpsh r)
    choose v hvPsh hvAgg using hrec
    refine ⟨v, ?_, hvAgg⟩
    rw [isStandardUcFeasible_iff]
    refine ⟨fun t ↦ ?_, hvPsh, htherm⟩
    have hsum : (∑ r : R, ∑ g : G r, ((v r).pGen g t - (v r).pPump g t)) =
        ∑ r : R, ((pshSol r).pGen t - (pshSol r).pPump t) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [← hvAgg r, aggregatePshVars_pGen, aggregatePshVars_pPump, Finset.sum_sub_distrib]
    rw [hsum]; exact hbal t

/-- Exact equality of achievable objective value sets between the standard day-ahead unit
commitment problem with identical-unit PSH plants and the aggregated formulation. -/
theorem ucStandard_objImage_eq_ucAggregated
    {GTherm R : Type*} [Fintype GTherm] [Fintype R] {G : R → Type*} [∀ r, Fintype (G r)]
    {T : ℕ} (thermalUnits : GTherm → ThermalUnit) (pshUnit : R → PshUnit)
    (reservoirs : R → Reservoir) (pGenInit pPumpInit : ∀ r, G r → ℝ) (demand : Fin T → ℝ) :
    { c : ℝ | ∃ (thermalSol : GTherm → ThermalUnitVars T) (v : ∀ r, StandardPshVars (G r) T),
      IsStandardUcFeasible thermalUnits (fun r _ ↦ pshUnit r) reservoirs pGenInit pPumpInit
        demand thermalSol v ∧
      ucTotalCost thermalUnits thermalSol = c } =
    { c : ℝ | ∃ (thermalSol : GTherm → ThermalUnitVars T) (pshSol : R → AggregatedPshVars T),
      IsAggregatedUcFeasible thermalUnits (fun r ↦ Fintype.card (G r)) pshUnit reservoirs
        (fun r ↦ ∑ g : G r, pGenInit r g) (fun r ↦ ∑ g : G r, pPumpInit r g)
        demand thermalSol pshSol ∧
      ucTotalCost thermalUnits thermalSol = c } := by
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨thermalSol, v, hStd, rfl⟩
    refine ⟨thermalSol, fun r ↦ aggregatePshVars (v r), ?_, rfl⟩
    exact (ucStandard_iff_ucAggregated thermalUnits pshUnit reservoirs pGenInit pPumpInit demand
      thermalSol (fun r ↦ aggregatePshVars (v r))).mp ⟨v, hStd, fun _ ↦ rfl⟩
  · rintro ⟨thermalSol, pshSol, hAgg, rfl⟩
    obtain ⟨v, hStd, _⟩ := (ucStandard_iff_ucAggregated thermalUnits pshUnit reservoirs pGenInit
      pPumpInit demand thermalSol pshSol).mpr hAgg
    exact ⟨thermalSol, v, hStd, rfl⟩

/-- Concrete non-vacuity benchmark on a 3-unit, 2-period identical-unit PSH plant (with unit
parameters `pGenMin = 100`, `pGenMax = 200`, `pPumpMin = 195`, `pPumpMax = 205`,
`alpha = beta = 0.9` and reservoir limits `[1000, 3500]`): exhibits a feasible aggregated
schedule, a recovered standard schedule, and its period-0 symmetry-breaking fiber cardinality
`Nat.choose 3 2 = 3`. -/
theorem exists_aggregatedPsh_benchmark :
    ∃ (unit : PshUnit) (res : Reservoir) (sol : AggregatedPshVars 2)
      (v : StandardPshVars (Fin 3) 2),
      IsAggregatedPshFeasible 3 unit res 0 0 sol ∧
        IsStandardPshFeasible (fun _ ↦ unit) res (fun _ ↦ 0) (fun _ ↦ 0) v ∧
        aggregatePshVars v = sol ∧
        Fintype.card (PeriodModeFiber (Fin 3) (sol.uGen 0) (sol.uPump 0) (sol.uOff 0)) = 3 := by
  let unit : PshUnit := ⟨100, 200, 195, 205, 9 / 10, 9 / 10⟩
  let res : Reservoir := ⟨1000, 3500, 2600, 2240⟩
  let sol : AggregatedPshVars 2 :=
    { uGen := fun t ↦ if t = 0 then 2 else 0, uPump := fun t ↦ if t = 0 then 0 else 2
      uOff := fun _ ↦ 1, pGen := fun t ↦ if t = 0 then 400 else 0
      pPump := fun t ↦ if t = 0 then 0 else 400, soc := ![2600, 2600, 2240]
      wGen := fun t ↦ if t = 0 then 1 else 0, wPump := fun t ↦ if t = 0 then 0 else 1 }
  have hsol : IsAggregatedPshFeasible 3 unit res 0 0 sol := by
    rw [isAggregatedPshFeasible_iff, isLiteralAggregatedPshFeasible_iff]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩, ?_⟩ <;> intro t <;>
      fin_cases t <;> simp [prevAggPower_def, unit, res, sol] <;> norm_num
  obtain ⟨v, hv, hagg⟩ := exists_standard_of_isAggregatedPshFeasible (G := Fin 3)
    (pGenInit := fun _ ↦ 0) (pPumpInit := fun _ ↦ 0) (by
      simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_zero] using hsol)
  have hcard : Fintype.card (PeriodModeFiber (Fin 3) (sol.uGen 0) (sol.uPump 0) (sol.uOff 0)) =
      3 := by
    rw [card_periodModeFiber (Fin 3) (by norm_num [sol]) (by norm_num [sol])
      (by norm_num [sol]) (Or.inl (by norm_num [sol]))]
    norm_num [sol]
  exact ⟨unit, res, sol, v, hsol, hv, hagg, hcard⟩

end Papers.arxiv_2510_07751
