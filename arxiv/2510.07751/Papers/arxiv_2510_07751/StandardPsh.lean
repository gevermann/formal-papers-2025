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

public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MinUpDown
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.Linarith

/-!
# Standard Pumped Storage Hydro and Thermal Unit Commitment Formulations

Formalization of Section 2 (the standard individual-unit pumped storage hydro formulation and its
coupling into day-ahead unit commitment) and the Appendix (the 3-bin thermal unit commitment
formulation and production cost) of Li, Wu, and Deng (`arXiv:2510.07751`) in Lean with standard
axioms.

## Main declarations

- **Data carriers**: `Papers.arxiv_2510_07751.PshUnit`, `Papers.arxiv_2510_07751.Reservoir`,
  `Papers.arxiv_2510_07751.StandardPshVars`, `Papers.arxiv_2510_07751.ThermalUnit`,
  `Papers.arxiv_2510_07751.ThermalUnitVars`.
- **Helpers**: `Papers.arxiv_2510_07751.IsBinaryVal`,
  `Papers.arxiv_2510_07751.prevUnitPower`, `Papers.arxiv_2510_07751.prevThermalVal`.
- **PSH feasibility and SOC tightening**: `Papers.arxiv_2510_07751.IsStandardPshFeasible`,
  `Papers.arxiv_2510_07751.IsStandardPshWeakSocFeasible`,
  `Papers.arxiv_2510_07751.IsStandardPshRelaxedFeasible`,
  `Papers.arxiv_2510_07751.IsStandardPshWeakRelaxedFeasible`,
  `Papers.arxiv_2510_07751.isStandardPshWeakRelaxedFeasible_of_relaxed`,
  `Papers.arxiv_2510_07751.isStandardPshWeakSocFeasible_of_feasible`,
  `Papers.arxiv_2510_07751.isStandardPshFeasible_iff_weakSoc`,
  `Papers.arxiv_2510_07751.exists_relaxed_weakSoc_not_tight`.
- **Thermal 3-bin unit commitment and system coupling**:
  `Papers.arxiv_2510_07751.IsThermalUnitFeasible`,
  `Papers.arxiv_2510_07751.thermalUnitCost`,
  `Papers.arxiv_2510_07751.IsStandardUcFeasible`, `Papers.arxiv_2510_07751.ucTotalCost`,
  `Papers.arxiv_2510_07751.isThermalUnitFeasible_minUp_windowSum_iff`.

## Source correspondence

- Section 2: `PshUnit`, `Reservoir`, `StandardPshVars`,
  `IsStandardPshFeasible`, `IsStandardPshWeakSocFeasible`, `IsStandardPshRelaxedFeasible`,
  `IsStandardPshWeakRelaxedFeasible`, `isStandardPshWeakRelaxedFeasible_of_relaxed`,
  `isStandardPshWeakSocFeasible_of_feasible`, `isStandardPshFeasible_iff_weakSoc`,
  `exists_relaxed_weakSoc_not_tight`, `IsStandardUcFeasible`, `ucTotalCost`.
- Appendix (`Formulations of the unit commitment problem`): `ThermalUnit`, `ThermalUnitVars`,
  `IsThermalUnitFeasible`, `thermalUnitCost`, `isThermalUnitFeasible_minUp_windowSum_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_07751

open PaperLib

/-! ### Data carriers for PSH units, reservoirs, and thermal generators -/

/-- Technical parameters of an individual pumped storage hydro (PSH) unit. -/
@[ext]
structure PshUnit where
  /-- Minimum generating power [MW]. -/
  pGenMin : ℝ
  /-- Maximum generating power [MW]. -/
  pGenMax : ℝ
  /-- Minimum pumping power [MW]. -/
  pPumpMin : ℝ
  /-- Maximum pumping power [MW]. -/
  pPumpMax : ℝ
  /-- Pumping efficiency factor. -/
  alpha : ℝ
  /-- Generating efficiency factor. -/
  beta : ℝ

/-- Technical parameters of a PSH reservoir. -/
@[ext]
structure Reservoir where
  /-- Minimum allowable reservoir state of charge [MWh]. -/
  socMin : ℝ
  /-- Maximum allowable reservoir state of charge [MWh]. -/
  socMax : ℝ
  /-- Initial reservoir state of charge [MWh]. -/
  socInit : ℝ
  /-- Target final reservoir state of charge [MWh]. -/
  socFinal : ℝ

/-- Decision variables of the standard individual-unit PSH formulation for unit index type `G`
over horizon `T`. -/
@[ext]
structure StandardPshVars (G : Type*) (T : ℕ) where
  /-- Binary unit generating-mode indicator. -/
  uGen : G → Fin T → ℝ
  /-- Binary unit pumping-mode indicator. -/
  uPump : G → Fin T → ℝ
  /-- Binary unit off-line indicator. -/
  uOff : G → Fin T → ℝ
  /-- Unit generating power [MW]. -/
  pGen : G → Fin T → ℝ
  /-- Unit pumping load [MW]. -/
  pPump : G → Fin T → ℝ
  /-- Reservoir state of charge at period boundaries [MWh]. -/
  soc : Fin (T + 1) → ℝ
  /-- Binary plant-level generating-mode indicator. -/
  wGen : Fin T → ℝ
  /-- Binary plant-level pumping-mode indicator. -/
  wPump : Fin T → ℝ

/-- Technical, cost, and initial-state parameters of a thermal generating unit in the 3-bin
unit commitment formulation. -/
@[ext]
structure ThermalUnit where
  /-- Minimum generating power [MW]. -/
  qMin : ℝ
  /-- Maximum generating power [MW]. -/
  qMax : ℝ
  /-- Ramp-up limit [MW]. -/
  rampUp : ℝ
  /-- Ramp-down limit [MW]. -/
  rampDown : ℝ
  /-- Start-up power limit [MW]. -/
  startLimit : ℝ
  /-- Shut-down power limit [MW]. -/
  shutLimit : ℝ
  /-- Quadratic production cost coefficient. -/
  costQuad : ℝ
  /-- Linear production cost coefficient. -/
  costLin : ℝ
  /-- No-load fixed cost coefficient. -/
  costNoLoad : ℝ
  /-- Start-up cost coefficient. -/
  costStart : ℝ
  /-- Initial generation power before period 0 [MW]. -/
  qInit : ℝ
  /-- Initial commitment indicator before period 0. -/
  xInit : ℝ
  /-- Minimum consecutive up-time periods. -/
  minUp : ℕ
  /-- Minimum consecutive down-time periods. -/
  minDown : ℕ
  /-- Signed initial status duration (`> 0` if on, `≤ 0` if off). -/
  initStatus : ℤ

/-- Decision variables of a thermal generating unit over horizon `T` in the 3-bin formulation. -/
@[ext]
structure ThermalUnitVars (T : ℕ) where
  /-- Binary commitment status indicator. -/
  x : Fin T → ℝ
  /-- Binary start-up indicator. -/
  v : Fin T → ℝ
  /-- Binary shut-down indicator. -/
  w : Fin T → ℝ
  /-- Generating power output [MW]. -/
  q : Fin T → ℝ

/-! ### Binary predicate and previous-period indexing helpers -/

/-- Predicate asserting that a real-valued decision variable takes values in `{0, 1}`. -/
def IsBinaryVal (x : ℝ) : Prop := x = 0 ∨ x = 1

theorem isBinaryVal_def (x : ℝ) : IsBinaryVal x ↔ x = 0 ∨ x = 1 := Iff.rfl

@[simp, grind =]
theorem isBinaryVal_iff {x : ℝ} : IsBinaryVal x ↔ x = 0 ∨ x = 1 := Iff.rfl

theorem isBinaryVal_zero : IsBinaryVal 0 := Or.inl rfl

theorem isBinaryVal_one : IsBinaryVal 1 := Or.inr rfl

theorem IsBinaryVal.nonneg {x : ℝ} (hx : IsBinaryVal x) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

theorem IsBinaryVal.le_one {x : ℝ} (hx : IsBinaryVal x) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

theorem IsBinaryVal.relaxed {x : ℝ} (hx : IsBinaryVal x) : 0 ≤ x ∧ x ≤ 1 :=
  ⟨hx.nonneg, hx.le_one⟩

/-- Previous-period power of PSH unit `g`, returning `pInit g` at period `0` and `p g k` at
period `k + 1`. -/
def prevUnitPower {G : Type*} {T : ℕ} (pInit : G → ℝ) (p : G → Fin T → ℝ) (g : G) (t : Fin T) :
    ℝ :=
  match t with
  | ⟨0, _⟩ => pInit g
  | ⟨k + 1, hk⟩ => p g ⟨k, Nat.lt_of_succ_lt hk⟩

theorem prevUnitPower_def {G : Type*} {T : ℕ} (pInit : G → ℝ) (p : G → Fin T → ℝ) (g : G)
    (t : Fin T) : prevUnitPower pInit p g t =
      match t with | ⟨0, _⟩ => pInit g | ⟨k + 1, hk⟩ => p g ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl

@[simp]
theorem prevUnitPower_zero {G : Type*} {T : ℕ} (pInit : G → ℝ) (p : G → Fin T → ℝ) (g : G)
    (h : 0 < T) : prevUnitPower pInit p g ⟨0, h⟩ = pInit g := rfl

@[simp]
theorem prevUnitPower_zero_eq {G : Type*} {n : ℕ} (pInit : G → ℝ) (p : G → Fin (n + 1) → ℝ)
    (g : G) : prevUnitPower pInit p g 0 = pInit g := rfl

@[simp]
theorem prevUnitPower_succ {G : Type*} {T : ℕ} (pInit : G → ℝ) (p : G → Fin T → ℝ) (g : G)
    {k : ℕ} (hk : k + 1 < T) :
    prevUnitPower pInit p g ⟨k + 1, hk⟩ = p g ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl

/-- Previous-period value of a thermal trajectory `val`, returning `valInit` at period `0` and
`val k` at period `k + 1`. -/
def prevThermalVal {T : ℕ} (valInit : ℝ) (val : Fin T → ℝ) (t : Fin T) : ℝ :=
  match t with
  | ⟨0, _⟩ => valInit
  | ⟨k + 1, hk⟩ => val ⟨k, Nat.lt_of_succ_lt hk⟩

theorem prevThermalVal_def {T : ℕ} (valInit : ℝ) (val : Fin T → ℝ) (t : Fin T) :
    prevThermalVal valInit val t =
      match t with | ⟨0, _⟩ => valInit | ⟨k + 1, hk⟩ => val ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl

@[simp]
theorem prevThermalVal_zero {T : ℕ} (valInit : ℝ) (val : Fin T → ℝ) (h : 0 < T) :
    prevThermalVal valInit val ⟨0, h⟩ = valInit := rfl

@[simp]
theorem prevThermalVal_zero_eq {n : ℕ} (valInit : ℝ) (val : Fin (n + 1) → ℝ) :
    prevThermalVal valInit val 0 = valInit := rfl

@[simp]
theorem prevThermalVal_succ {T : ℕ} (valInit : ℝ) (val : Fin T → ℝ) {k : ℕ} (hk : k + 1 < T) :
    prevThermalVal valInit val ⟨k + 1, hk⟩ = val ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl

/-! ### Standard PSH formulation, weak-SOC variant, and LP relaxations -/

section PshPredicates
variable {G : Type*} [Fintype G] {T : ℕ} (units : G → PshUnit) (res : Reservoir)
  (pGenInit pPumpInit : G → ℝ) (sol : StandardPshVars G T)

/-- Feasibility of `sol` in the standard individual-unit PSH formulation with tightened SOC
bounds, plant-level mode exclusivity, SOC state recursion, and binary mode variables. -/
def IsStandardPshFeasible : Prop :=
  (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
    (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
      sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
    (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
      sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
    (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
    (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
    (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
      ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
      ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
    (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
    (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
        ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t ≤ res.socMax ∧
      res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
        ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
    (∀ g t, IsBinaryVal (sol.uGen g t)) ∧ (∀ g t, IsBinaryVal (sol.uPump g t)) ∧
    (∀ g t, IsBinaryVal (sol.uOff g t)) ∧
    (∀ t, IsBinaryVal (sol.wGen t)) ∧ (∀ t, IsBinaryVal (sol.wPump t))

theorem isStandardPshFeasible_def : IsStandardPshFeasible units res pGenInit pPumpInit sol ↔
    (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
      (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
        sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
      (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
        sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
      (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
      (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
      (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
        ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
        ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
      (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
      (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
          ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t ≤ res.socMax ∧
        res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
          ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
      (∀ g t, IsBinaryVal (sol.uGen g t)) ∧ (∀ g t, IsBinaryVal (sol.uPump g t)) ∧
      (∀ g t, IsBinaryVal (sol.uOff g t)) ∧
      (∀ t, IsBinaryVal (sol.wGen t)) ∧ (∀ t, IsBinaryVal (sol.wPump t)) := Iff.rfl

@[simp, grind =]
theorem isStandardPshFeasible_iff : IsStandardPshFeasible units res pGenInit pPumpInit sol ↔
    (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
      (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
        sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
      (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
        sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
      (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
      (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
      (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
        ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
        ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
      (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
      (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
          ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t ≤ res.socMax ∧
        res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
          ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
      (∀ g t, IsBinaryVal (sol.uGen g t)) ∧ (∀ g t, IsBinaryVal (sol.uPump g t)) ∧
      (∀ g t, IsBinaryVal (sol.uOff g t)) ∧
      (∀ t, IsBinaryVal (sol.wGen t)) ∧ (∀ t, IsBinaryVal (sol.wPump t)) := Iff.rfl

/-- Feasibility of `sol` in the standard PSH formulation with direct SOC bounds
`res.socMin ≤ soc (t + 1) ≤ res.socMax` in place of the tightened SOC bounds. -/
def IsStandardPshWeakSocFeasible : Prop :=
  (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
    (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
      sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
    (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
      sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
    (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
    (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
    (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
      ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
      ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
    (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
    (∀ t : Fin T, res.socMin ≤ sol.soc ⟨t.val + 1, by omega⟩ ∧
      sol.soc ⟨t.val + 1, by omega⟩ ≤ res.socMax) ∧
    (∀ g t, IsBinaryVal (sol.uGen g t)) ∧ (∀ g t, IsBinaryVal (sol.uPump g t)) ∧
    (∀ g t, IsBinaryVal (sol.uOff g t)) ∧
    (∀ t, IsBinaryVal (sol.wGen t)) ∧ (∀ t, IsBinaryVal (sol.wPump t))

theorem isStandardPshWeakSocFeasible_def :
    IsStandardPshWeakSocFeasible units res pGenInit pPumpInit sol ↔
      (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
        (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
          sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
        (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
          sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
        (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
          ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T, res.socMin ≤ sol.soc ⟨t.val + 1, by omega⟩ ∧
          sol.soc ⟨t.val + 1, by omega⟩ ≤ res.socMax) ∧
        (∀ g t, IsBinaryVal (sol.uGen g t)) ∧ (∀ g t, IsBinaryVal (sol.uPump g t)) ∧
        (∀ g t, IsBinaryVal (sol.uOff g t)) ∧
        (∀ t, IsBinaryVal (sol.wGen t)) ∧ (∀ t, IsBinaryVal (sol.wPump t)) := Iff.rfl

@[simp, grind =]
theorem isStandardPshWeakSocFeasible_iff :
    IsStandardPshWeakSocFeasible units res pGenInit pPumpInit sol ↔
      (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
        (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
          sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
        (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
          sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
        (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
          ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T, res.socMin ≤ sol.soc ⟨t.val + 1, by omega⟩ ∧
          sol.soc ⟨t.val + 1, by omega⟩ ≤ res.socMax) ∧
        (∀ g t, IsBinaryVal (sol.uGen g t)) ∧ (∀ g t, IsBinaryVal (sol.uPump g t)) ∧
        (∀ g t, IsBinaryVal (sol.uOff g t)) ∧
        (∀ t, IsBinaryVal (sol.wGen t)) ∧ (∀ t, IsBinaryVal (sol.wPump t)) := Iff.rfl

/-- Continuous LP relaxation of the standard PSH formulation with tightened SOC bounds, relaxing
binary variables to `[0, 1]`. -/
def IsStandardPshRelaxedFeasible : Prop :=
  (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
    (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
      sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
    (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
      sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
    (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
    (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
    (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
      ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
      ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
    (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
    (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
        ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t ≤ res.socMax ∧
      res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
        ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
    (∀ g t, 0 ≤ sol.uGen g t ∧ sol.uGen g t ≤ 1) ∧ (∀ g t, 0 ≤ sol.uPump g t ∧ sol.uPump g t ≤ 1) ∧
    (∀ g t, 0 ≤ sol.uOff g t ∧ sol.uOff g t ≤ 1) ∧
    (∀ t, 0 ≤ sol.wGen t ∧ sol.wGen t ≤ 1) ∧ (∀ t, 0 ≤ sol.wPump t ∧ sol.wPump t ≤ 1)

theorem isStandardPshRelaxedFeasible_def :
    IsStandardPshRelaxedFeasible units res pGenInit pPumpInit sol ↔
      (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
        (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
          sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
        (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
          sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
        (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
          ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
            ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t ≤ res.socMax ∧
          res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
            ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
        (∀ g t, 0 ≤ sol.uGen g t ∧ sol.uGen g t ≤ 1) ∧
        (∀ g t, 0 ≤ sol.uPump g t ∧ sol.uPump g t ≤ 1) ∧
        (∀ g t, 0 ≤ sol.uOff g t ∧ sol.uOff g t ≤ 1) ∧
        (∀ t, 0 ≤ sol.wGen t ∧ sol.wGen t ≤ 1) ∧
        (∀ t, 0 ≤ sol.wPump t ∧ sol.wPump t ≤ 1) := Iff.rfl

@[simp, grind =]
theorem isStandardPshRelaxedFeasible_iff :
    IsStandardPshRelaxedFeasible units res pGenInit pPumpInit sol ↔
      (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
        (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
          sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
        (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
          sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
        (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
          ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
            ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t ≤ res.socMax ∧
          res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
            ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
        (∀ g t, 0 ≤ sol.uGen g t ∧ sol.uGen g t ≤ 1) ∧
        (∀ g t, 0 ≤ sol.uPump g t ∧ sol.uPump g t ≤ 1) ∧
        (∀ g t, 0 ≤ sol.uOff g t ∧ sol.uOff g t ≤ 1) ∧
        (∀ t, 0 ≤ sol.wGen t ∧ sol.wGen t ≤ 1) ∧
        (∀ t, 0 ≤ sol.wPump t ∧ sol.wPump t ≤ 1) := Iff.rfl

/-- Continuous LP relaxation of the standard PSH formulation with direct SOC bounds
`res.socMin ≤ soc (t + 1) ≤ res.socMax`. -/
def IsStandardPshWeakRelaxedFeasible : Prop :=
  (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
    (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
      sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
    (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
      sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
    (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
    (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
    (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
      ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
      ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
    (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
    (∀ t : Fin T, res.socMin ≤ sol.soc ⟨t.val + 1, by omega⟩ ∧
      sol.soc ⟨t.val + 1, by omega⟩ ≤ res.socMax) ∧
    (∀ g t, 0 ≤ sol.uGen g t ∧ sol.uGen g t ≤ 1) ∧ (∀ g t, 0 ≤ sol.uPump g t ∧ sol.uPump g t ≤ 1) ∧
    (∀ g t, 0 ≤ sol.uOff g t ∧ sol.uOff g t ≤ 1) ∧
    (∀ t, 0 ≤ sol.wGen t ∧ sol.wGen t ≤ 1) ∧ (∀ t, 0 ≤ sol.wPump t ∧ sol.wPump t ≤ 1)

theorem isStandardPshWeakRelaxedFeasible_def :
    IsStandardPshWeakRelaxedFeasible units res pGenInit pPumpInit sol ↔
      (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
        (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
          sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
        (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
          sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
        (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
          ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T, res.socMin ≤ sol.soc ⟨t.val + 1, by omega⟩ ∧
          sol.soc ⟨t.val + 1, by omega⟩ ≤ res.socMax) ∧
        (∀ g t, 0 ≤ sol.uGen g t ∧ sol.uGen g t ≤ 1) ∧
        (∀ g t, 0 ≤ sol.uPump g t ∧ sol.uPump g t ≤ 1) ∧
        (∀ g t, 0 ≤ sol.uOff g t ∧ sol.uOff g t ≤ 1) ∧
        (∀ t, 0 ≤ sol.wGen t ∧ sol.wGen t ≤ 1) ∧
        (∀ t, 0 ≤ sol.wPump t ∧ sol.wPump t ≤ 1) := Iff.rfl

@[simp, grind =]
theorem isStandardPshWeakRelaxedFeasible_iff :
    IsStandardPshWeakRelaxedFeasible units res pGenInit pPumpInit sol ↔
      (∀ g t, sol.uGen g t + sol.uPump g t + sol.uOff g t = 1) ∧
        (∀ g t, (units g).pGenMin * sol.uGen g t ≤ sol.pGen g t ∧
          sol.pGen g t ≤ (units g).pGenMax * sol.uGen g t) ∧
        (∀ g t, (units g).pPumpMin * sol.uPump g t ≤ sol.pPump g t ∧
          sol.pPump g t ≤ (units g).pPumpMax * sol.uPump g t) ∧
        (∀ t, sol.wPump t + sol.wGen t ≤ 1) ∧
        (∀ g t, sol.uPump g t ≤ sol.wPump t ∧ sol.uGen g t ≤ sol.wGen t) ∧
        (∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
          ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
          ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) ∧
        (sol.soc 0 = res.socInit ∧ sol.soc (Fin.last T) = res.socFinal) ∧
        (∀ t : Fin T, res.socMin ≤ sol.soc ⟨t.val + 1, by omega⟩ ∧
          sol.soc ⟨t.val + 1, by omega⟩ ≤ res.socMax) ∧
        (∀ g t, 0 ≤ sol.uGen g t ∧ sol.uGen g t ≤ 1) ∧
        (∀ g t, 0 ≤ sol.uPump g t ∧ sol.uPump g t ≤ 1) ∧
        (∀ g t, 0 ≤ sol.uOff g t ∧ sol.uOff g t ≤ 1) ∧
        (∀ t, 0 ≤ sol.wGen t ∧ sol.wGen t ≤ 1) ∧
        (∀ t, 0 ≤ sol.wPump t ∧ sol.wPump t ≤ 1) := Iff.rfl

end PshPredicates

private lemma sum_weighted_prev_nonneg {G : Type*} [Fintype G] {T : ℕ}
    {weight pInit : G → ℝ} {u p : G → Fin T → ℝ} {pMin : G → ℝ}
    (hw : ∀ g, 0 ≤ weight g) (hpMin : ∀ g, 0 ≤ pMin g) (hpInit : ∀ g, 0 ≤ pInit g)
    (hu : ∀ g t, 0 ≤ u g t) (hp : ∀ g t, pMin g * u g t ≤ p g t) (t : Fin T) :
    0 ≤ ∑ g : G, weight g * prevUnitPower pInit p g t := by
  refine Finset.sum_nonneg fun g _ ↦ mul_nonneg (hw g) ?_
  rcases t with ⟨k, hk⟩
  cases k with
  | zero => exact hpInit g
  | succ k =>
    rw [prevUnitPower_succ]
    exact le_trans (mul_nonneg (hpMin g) (hu g ⟨k, Nat.lt_of_succ_lt hk⟩))
      (hp g ⟨k, Nat.lt_of_succ_lt hk⟩)

private lemma soc_bounds_of_tight {G : Type*} [Fintype G] {T : ℕ}
    {units : G → PshUnit} {res : Reservoir} {pGenInit pPumpInit : G → ℝ}
    {sol : StandardPshVars G T}
    (hrec : ∀ t : Fin T, sol.soc ⟨t.val + 1, by omega⟩ = sol.soc ⟨t.val, by omega⟩ +
      ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t -
      ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t)
    (htight : ∀ t : Fin T, sol.soc ⟨t.val, by omega⟩ +
        ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t ≤ res.socMax ∧
      res.socMin ≤ sol.soc ⟨t.val, by omega⟩ -
        ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t)
    (hpumpNonneg : ∀ t : Fin T,
      0 ≤ ∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t)
    (hgenNonneg : ∀ t : Fin T,
      0 ≤ ∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t) :
    ∀ t : Fin T, res.socMin ≤ sol.soc ⟨t.val + 1, by omega⟩ ∧
      sol.soc ⟨t.val + 1, by omega⟩ ≤ res.socMax := fun t ↦
  ⟨by linarith [hrec t, (htight t).2, hpumpNonneg t],
   by linarith [hrec t, (htight t).1, hgenNonneg t]⟩

/-- Every solution feasible for the standard binary PSH formulation is also feasible for its
continuous LP relaxation. -/
theorem isStandardPshRelaxedFeasible_of_feasible {G : Type*} [Fintype G] {T : ℕ}
    {units : G → PshUnit} {res : Reservoir} {pGenInit pPumpInit : G → ℝ}
    {sol : StandardPshVars G T}
    (h : IsStandardPshFeasible units res pGenInit pPumpInit sol) :
    IsStandardPshRelaxedFeasible units res pGenInit pPumpInit sol := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun g t ↦ (h9 g t).relaxed,
    fun g t ↦ (h10 g t).relaxed, fun g t ↦ (h11 g t).relaxed,
    fun t ↦ (h12 t).relaxed, fun t ↦ (h13 t).relaxed⟩

/-- Every solution feasible for the tightened LP relaxation is also feasible for the weak-SOC
LP relaxation under nonnegative efficiencies and minimum/initial powers. -/
theorem isStandardPshWeakRelaxedFeasible_of_relaxed {G : Type*} [Fintype G] {T : ℕ}
    {units : G → PshUnit} {res : Reservoir} {pGenInit pPumpInit : G → ℝ}
    {sol : StandardPshVars G T}
    (halpha : ∀ g, 0 ≤ (units g).alpha) (hbeta : ∀ g, 0 ≤ (units g).beta)
    (hpGenMin : ∀ g, 0 ≤ (units g).pGenMin) (hpPumpMin : ∀ g, 0 ≤ (units g).pPumpMin)
    (hpGenInit : ∀ g, 0 ≤ pGenInit g) (hpPumpInit : ∀ g, 0 ≤ pPumpInit g)
    (h : IsStandardPshRelaxedFeasible units res pGenInit pPumpInit sol) :
    IsStandardPshWeakRelaxedFeasible units res pGenInit pPumpInit sol := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, h11, h12, h13⟩
  exact soc_bounds_of_tight h6 h8
    (sum_weighted_prev_nonneg halpha hpPumpMin hpPumpInit (fun g t ↦ (h10 g t).1)
      (fun g t ↦ (h3 g t).1))
    (sum_weighted_prev_nonneg hbeta hpGenMin hpGenInit (fun g t ↦ (h9 g t).1)
      (fun g t ↦ (h2 g t).1))

/-- Every solution feasible for the standard binary PSH formulation is also feasible for the
weak-SOC binary PSH formulation under nonnegative efficiencies and minimum/initial powers. -/
theorem isStandardPshWeakSocFeasible_of_feasible {G : Type*} [Fintype G] {T : ℕ}
    {units : G → PshUnit} {res : Reservoir} {pGenInit pPumpInit : G → ℝ}
    {sol : StandardPshVars G T}
    (halpha : ∀ g, 0 ≤ (units g).alpha) (hbeta : ∀ g, 0 ≤ (units g).beta)
    (hpGenMin : ∀ g, 0 ≤ (units g).pGenMin) (hpPumpMin : ∀ g, 0 ≤ (units g).pPumpMin)
    (hpGenInit : ∀ g, 0 ≤ pGenInit g) (hpPumpInit : ∀ g, 0 ≤ pPumpInit g)
    (h : IsStandardPshFeasible units res pGenInit pPumpInit sol) :
    IsStandardPshWeakSocFeasible units res pGenInit pPumpInit sol := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, h11, h12, h13⟩
  exact soc_bounds_of_tight h6 h8
    (sum_weighted_prev_nonneg halpha hpPumpMin hpPumpInit (fun g t ↦ (h10 g t).nonneg)
      (fun g t ↦ (h3 g t).1))
    (sum_weighted_prev_nonneg hbeta hpGenMin hpGenInit (fun g t ↦ (h9 g t).nonneg)
      (fun g t ↦ (h2 g t).1))

private lemma sum_weighted_eq_zero_of_plant_zero {G : Type*} [Fintype G] {T : ℕ}
    {wPlant : ℝ} {weight : G → ℝ} {u p : G → Fin T → ℝ} {pMin pMax : G → ℝ} (t : Fin T)
    (hw0 : wPlant = 0) (hu_le : ∀ g, u g t ≤ wPlant) (hu_nonneg : ∀ g, 0 ≤ u g t)
    (hp_bounds : ∀ g, pMin g * u g t ≤ p g t ∧ p g t ≤ pMax g * u g t) :
    ∑ g : G, weight g * p g t = 0 := by
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  have hu0 : u g t = 0 := le_antisymm (by simpa [hw0] using hu_le g) (hu_nonneg g)
  have hp_lo : 0 ≤ p g t := by simpa [hu0] using (hp_bounds g).1
  have hp_hi : p g t ≤ 0 := by simpa [hu0] using (hp_bounds g).2
  simp [le_antisymm hp_hi hp_lo]

/-- Equivalence of the tightened and weak-SOC standard binary PSH formulations under valid
initial SOC bounds, nonnegative efficiencies and minimum/initial powers, and initial plant-level
mutual exclusivity. -/
theorem isStandardPshFeasible_iff_weakSoc {G : Type*} [Fintype G] {T : ℕ}
    {units : G → PshUnit} {res : Reservoir} {pGenInit pPumpInit : G → ℝ}
    {sol : StandardPshVars G T}
    (hsocInit : res.socMin ≤ res.socInit ∧ res.socInit ≤ res.socMax)
    (halpha : ∀ g, 0 ≤ (units g).alpha) (hbeta : ∀ g, 0 ≤ (units g).beta)
    (hpGenMin : ∀ g, 0 ≤ (units g).pGenMin) (hpPumpMin : ∀ g, 0 ≤ (units g).pPumpMin)
    (hpGenInit : ∀ g, 0 ≤ pGenInit g) (hpPumpInit : ∀ g, 0 ≤ pPumpInit g)
    (hinitExcl : (∀ g, pPumpInit g = 0) ∨ (∀ g, pGenInit g = 0)) :
    IsStandardPshFeasible units res pGenInit pPumpInit sol ↔
      IsStandardPshWeakSocFeasible units res pGenInit pPumpInit sol := by
  refine ⟨isStandardPshWeakSocFeasible_of_feasible halpha hbeta hpGenMin hpPumpMin hpGenInit
    hpPumpInit, fun hweak ↦ ?_⟩
  rcases hweak with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun t ↦ ?_, h9, h10, h11, h12, h13⟩
  have hsoc_t : res.socMin ≤ sol.soc ⟨t.val, by omega⟩ ∧
      sol.soc ⟨t.val, by omega⟩ ≤ res.socMax := by
    rcases t with ⟨k, hk⟩
    cases k with
    | zero =>
      have h0 : (⟨0, by omega⟩ : Fin (T + 1)) = 0 := rfl
      rw [h0, h7.1]; exact hsocInit
    | succ k => exact h8 ⟨k, Nat.lt_of_succ_lt hk⟩
  have hexcl_sum :
      (∑ g : G, (units g).alpha * prevUnitPower pPumpInit sol.pPump g t = 0) ∨
      (∑ g : G, (units g).beta * prevUnitPower pGenInit sol.pGen g t = 0) := by
    rcases t with ⟨k, hk⟩
    cases k with
    | zero =>
      rcases hinitExcl with hp | hg
      · exact Or.inl (Finset.sum_eq_zero fun g _ ↦ by simp [hp g])
      · exact Or.inr (Finset.sum_eq_zero fun g _ ↦ by simp [hg g])
    | succ k =>
      let tPrev : Fin T := ⟨k, Nat.lt_of_succ_lt hk⟩
      simp only [prevUnitPower_succ]
      rcases h13 tPrev with hwp0 | hwp1
      · exact Or.inl (sum_weighted_eq_zero_of_plant_zero tPrev hwp0 (fun g ↦ (h5 g tPrev).1)
          (fun g ↦ (h10 g tPrev).nonneg) (fun g ↦ h3 g tPrev))
      · have hwg0 : sol.wGen tPrev = 0 := by
          rcases h12 tPrev with h0 | h1'
          · exact h0
          · linarith [h4 tPrev]
        exact Or.inr (sum_weighted_eq_zero_of_plant_zero tPrev hwg0 (fun g ↦ (h5 g tPrev).2)
          (fun g ↦ (h9 g tPrev).nonneg) (fun g ↦ h2 g tPrev))
  rcases hexcl_sum with hp0 | hg0 <;>
    exact ⟨by linarith [h6 t, h8 t, hsoc_t.2], by linarith [h6 t, h8 t, hsoc_t.1]⟩

/-- Witness on a 1-unit, 1-period system showing that the tightened SOC bounds strictly tighten
the continuous LP relaxation compared with the weak SOC bounds. -/
theorem exists_relaxed_weakSoc_not_tight :
    ∃ (units : Unit → PshUnit) (res : Reservoir) (pGenInit pPumpInit : Unit → ℝ)
      (sol : StandardPshVars Unit 1),
      IsStandardPshWeakRelaxedFeasible units res pGenInit pPumpInit sol ∧
        ¬ IsStandardPshRelaxedFeasible units res pGenInit pPumpInit sol := by
  let sol : StandardPshVars Unit 1 :=
    { uGen := fun _ _ ↦ 0, uPump := fun _ _ ↦ 0, uOff := fun _ _ ↦ 1
      pGen := fun _ _ ↦ 0, pPump := fun _ _ ↦ 0, soc := fun _ ↦ 1
      wGen := fun _ ↦ 0, wPump := fun _ ↦ 0 }
  refine ⟨fun _ ↦ ⟨1, 2, 1, 2, 1, 1⟩, ⟨0, 3 / 2, 1, 1⟩, fun _ ↦ 1, fun _ ↦ 1, sol, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_, ⟨rfl, rfl⟩, fun _ ↦ by norm_num,
      fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    intro t; fin_cases t; simp [sol]
  · intro htight
    have h0 := (htight.2.2.2.2.2.2.2.1 0).1
    simp [sol] at h0
    linarith

/-! ### 3-bin thermal unit commitment formulation and day-ahead UC coupling -/

section ThermalPredicates
variable {T : ℕ} (unit : ThermalUnit) (sol : ThermalUnitVars T)

/-- Feasibility of `sol` for a thermal generating unit `unit` in the 3-bin formulation: power
limits, state-transition balance, minimum up/down time window inequalities, initial up/down
status fixing, ramp-up/start-up and ramp-down/shut-down limits, and binary indicators. -/
def IsThermalUnitFeasible : Prop :=
  (∀ t : Fin T, unit.qMin * sol.x t ≤ sol.q t ∧ sol.q t ≤ unit.qMax * sol.x t) ∧
    (∀ t : Fin T, sol.x t - prevThermalVal unit.xInit sol.x t = sol.v t - sol.w t) ∧
    (∀ t : Fin T, unit.minUp ≤ t.val + 1 → (∑ s ∈ Finset.univ.filter
      (fun s : Fin T ↦ t.val + 1 - unit.minUp ≤ s.val ∧ s.val ≤ t.val), sol.v s) ≤ sol.x t) ∧
    (∀ t : Fin T, unit.minDown ≤ t.val + 1 → (∑ s ∈ Finset.univ.filter
      (fun s : Fin T ↦ t.val + 1 - unit.minDown ≤ s.val ∧ s.val ≤ t.val), sol.w s) ≤
      1 - sol.x t) ∧
    (1 < unit.initStatus ∧ unit.initStatus < (unit.minUp : ℤ) →
      ∀ t : Fin T, (t.val + 1 : ℤ) ≤ (unit.minUp : ℤ) - unit.initStatus → sol.x t = 1) ∧
    (1 < -unit.initStatus ∧ -unit.initStatus < (unit.minDown : ℤ) →
      ∀ t : Fin T, (t.val + 1 : ℤ) ≤ (unit.minDown : ℤ) + unit.initStatus → sol.x t = 0) ∧
    (∀ t : Fin T, sol.q t - prevThermalVal unit.qInit sol.q t ≤
      unit.rampUp * prevThermalVal unit.xInit sol.x t + unit.startLimit * sol.v t) ∧
    (∀ t : Fin T, prevThermalVal unit.qInit sol.q t - sol.q t ≤
      unit.rampDown * sol.x t + unit.shutLimit * sol.w t) ∧
    (∀ t : Fin T, IsBinaryVal (sol.x t)) ∧ (∀ t : Fin T, IsBinaryVal (sol.v t)) ∧
    (∀ t : Fin T, IsBinaryVal (sol.w t))

theorem isThermalUnitFeasible_def : IsThermalUnitFeasible unit sol ↔
    (∀ t : Fin T, unit.qMin * sol.x t ≤ sol.q t ∧ sol.q t ≤ unit.qMax * sol.x t) ∧
      (∀ t : Fin T, sol.x t - prevThermalVal unit.xInit sol.x t = sol.v t - sol.w t) ∧
      (∀ t : Fin T, unit.minUp ≤ t.val + 1 → (∑ s ∈ Finset.univ.filter
        (fun s : Fin T ↦ t.val + 1 - unit.minUp ≤ s.val ∧ s.val ≤ t.val), sol.v s) ≤
        sol.x t) ∧
      (∀ t : Fin T, unit.minDown ≤ t.val + 1 → (∑ s ∈ Finset.univ.filter
        (fun s : Fin T ↦ t.val + 1 - unit.minDown ≤ s.val ∧ s.val ≤ t.val), sol.w s) ≤
        1 - sol.x t) ∧
      (1 < unit.initStatus ∧ unit.initStatus < (unit.minUp : ℤ) →
        ∀ t : Fin T, (t.val + 1 : ℤ) ≤ (unit.minUp : ℤ) - unit.initStatus → sol.x t = 1) ∧
      (1 < -unit.initStatus ∧ -unit.initStatus < (unit.minDown : ℤ) →
        ∀ t : Fin T, (t.val + 1 : ℤ) ≤ (unit.minDown : ℤ) + unit.initStatus → sol.x t = 0) ∧
      (∀ t : Fin T, sol.q t - prevThermalVal unit.qInit sol.q t ≤
        unit.rampUp * prevThermalVal unit.xInit sol.x t + unit.startLimit * sol.v t) ∧
      (∀ t : Fin T, prevThermalVal unit.qInit sol.q t - sol.q t ≤
        unit.rampDown * sol.x t + unit.shutLimit * sol.w t) ∧
      (∀ t : Fin T, IsBinaryVal (sol.x t)) ∧ (∀ t : Fin T, IsBinaryVal (sol.v t)) ∧
      (∀ t : Fin T, IsBinaryVal (sol.w t)) := Iff.rfl

@[simp, grind =]
theorem isThermalUnitFeasible_iff : IsThermalUnitFeasible unit sol ↔
    (∀ t : Fin T, unit.qMin * sol.x t ≤ sol.q t ∧ sol.q t ≤ unit.qMax * sol.x t) ∧
      (∀ t : Fin T, sol.x t - prevThermalVal unit.xInit sol.x t = sol.v t - sol.w t) ∧
      (∀ t : Fin T, unit.minUp ≤ t.val + 1 → (∑ s ∈ Finset.univ.filter
        (fun s : Fin T ↦ t.val + 1 - unit.minUp ≤ s.val ∧ s.val ≤ t.val), sol.v s) ≤
        sol.x t) ∧
      (∀ t : Fin T, unit.minDown ≤ t.val + 1 → (∑ s ∈ Finset.univ.filter
        (fun s : Fin T ↦ t.val + 1 - unit.minDown ≤ s.val ∧ s.val ≤ t.val), sol.w s) ≤
        1 - sol.x t) ∧
      (1 < unit.initStatus ∧ unit.initStatus < (unit.minUp : ℤ) →
        ∀ t : Fin T, (t.val + 1 : ℤ) ≤ (unit.minUp : ℤ) - unit.initStatus → sol.x t = 1) ∧
      (1 < -unit.initStatus ∧ -unit.initStatus < (unit.minDown : ℤ) →
        ∀ t : Fin T, (t.val + 1 : ℤ) ≤ (unit.minDown : ℤ) + unit.initStatus → sol.x t = 0) ∧
      (∀ t : Fin T, sol.q t - prevThermalVal unit.qInit sol.q t ≤
        unit.rampUp * prevThermalVal unit.xInit sol.x t + unit.startLimit * sol.v t) ∧
      (∀ t : Fin T, prevThermalVal unit.qInit sol.q t - sol.q t ≤
        unit.rampDown * sol.x t + unit.shutLimit * sol.w t) ∧
      (∀ t : Fin T, IsBinaryVal (sol.x t)) ∧ (∀ t : Fin T, IsBinaryVal (sol.v t)) ∧
      (∀ t : Fin T, IsBinaryVal (sol.w t)) := Iff.rfl

end ThermalPredicates

private lemma filter_sub_eq_backwardWindow (T m : ℕ) (t : Fin T) :
    Finset.univ.filter (fun s : Fin T ↦ t.val + 1 - m ≤ s.val ∧ s.val ≤ t.val) =
      UnitCommitment.backwardWindow T m t := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, UnitCommitment.backwardWindow_def]
  omega

/-- Bridge between the 1-based backward start-up sum in `IsThermalUnitFeasible` and
`UnitCommitment.windowSum`. -/
theorem isThermalUnitFeasible_minUp_windowSum_iff {T : ℕ} (unit : ThermalUnit)
    (sol : ThermalUnitVars T) :
    (∀ t : Fin T, unit.minUp ≤ t.val + 1 → (∑ s ∈ Finset.univ.filter
      (fun s : Fin T ↦ t.val + 1 - unit.minUp ≤ s.val ∧ s.val ≤ t.val), sol.v s) ≤ sol.x t) ↔
      (∀ t : Fin T, unit.minUp ≤ t.val + 1 →
        UnitCommitment.windowSum unit.minUp sol.v t ≤ sol.x t) := by
  simp_rw [UnitCommitment.windowSum_def, filter_sub_eq_backwardWindow]

/-- Bridge between the 1-based backward shut-down sum in `IsThermalUnitFeasible` and
`UnitCommitment.windowSum`. -/
theorem isThermalUnitFeasible_minDown_windowSum_iff {T : ℕ} (unit : ThermalUnit)
    (sol : ThermalUnitVars T) :
    (∀ t : Fin T, unit.minDown ≤ t.val + 1 → (∑ s ∈ Finset.univ.filter
      (fun s : Fin T ↦ t.val + 1 - unit.minDown ≤ s.val ∧ s.val ≤ t.val), sol.w s) ≤
      1 - sol.x t) ↔
      (∀ t : Fin T, unit.minDown ≤ t.val + 1 →
        UnitCommitment.windowSum unit.minDown sol.w t ≤ 1 - sol.x t) := by
  simp_rw [UnitCommitment.windowSum_def, filter_sub_eq_backwardWindow]

/-- Projection of the minimum up-time window bound from `IsThermalUnitFeasible`. -/
theorem IsThermalUnitFeasible.windowSum_minUp_le {T : ℕ} {unit : ThermalUnit}
    {sol : ThermalUnitVars T} (h : IsThermalUnitFeasible unit sol) (t : Fin T)
    (ht : unit.minUp ≤ t.val + 1) :
    UnitCommitment.windowSum unit.minUp sol.v t ≤ sol.x t :=
  (isThermalUnitFeasible_minUp_windowSum_iff unit sol).mp h.2.2.1 t ht

/-- Projection of the minimum down-time window bound from `IsThermalUnitFeasible`. -/
theorem IsThermalUnitFeasible.windowSum_minDown_le {T : ℕ} {unit : ThermalUnit}
    {sol : ThermalUnitVars T} (h : IsThermalUnitFeasible unit sol) (t : Fin T)
    (ht : unit.minDown ≤ t.val + 1) :
    UnitCommitment.windowSum unit.minDown sol.w t ≤ 1 - sol.x t :=
  (isThermalUnitFeasible_minDown_windowSum_iff unit sol).mp h.2.2.2.1 t ht

/-- Total production, no-load, and start-up cost of thermal unit `unit` over horizon `T`. -/
def thermalUnitCost {T : ℕ} (unit : ThermalUnit) (sol : ThermalUnitVars T) : ℝ :=
  ∑ t : Fin T, (unit.costQuad * (sol.q t) ^ 2 + unit.costLin * sol.q t +
    unit.costNoLoad * sol.x t + unit.costStart * sol.v t)

theorem thermalUnitCost_def {T : ℕ} (unit : ThermalUnit) (sol : ThermalUnitVars T) :
    thermalUnitCost unit sol = ∑ t : Fin T, (unit.costQuad * (sol.q t) ^ 2 +
      unit.costLin * sol.q t + unit.costNoLoad * sol.x t + unit.costStart * sol.v t) := rfl

@[simp, grind =]
theorem thermalUnitCost_eq {T : ℕ} (unit : ThermalUnit) (sol : ThermalUnitVars T) :
    thermalUnitCost unit sol = ∑ t : Fin T, (unit.costQuad * (sol.q t) ^ 2 +
      unit.costLin * sol.q t + unit.costNoLoad * sol.x t + unit.costStart * sol.v t) := rfl

section SystemUc
variable {GTherm R : Type*} [Fintype GTherm] [Fintype R] {G : R → Type*} [∀ r, Fintype (G r)]
  {T : ℕ} (thermalUnits : GTherm → ThermalUnit) (pshUnits : ∀ r, G r → PshUnit)
  (reservoirs : R → Reservoir) (pGenInit pPumpInit : ∀ r, G r → ℝ) (demand : Fin T → ℝ)
  (thermalSol : GTherm → ThermalUnitVars T) (pshSol : ∀ r, StandardPshVars (G r) T)

/-- System-wide feasibility of the day-ahead unit commitment problem with standard PSH plants:
system power balance at every period, reservoir-by-reservoir standard PSH feasibility, and
unit-by-unit 3-bin thermal feasibility. -/
def IsStandardUcFeasible : Prop :=
  (∀ t : Fin T, (∑ g : GTherm, (thermalSol g).q t) +
      (∑ r : R, ∑ g : G r, ((pshSol r).pGen g t - (pshSol r).pPump g t)) = demand t) ∧
    (∀ r : R,
      IsStandardPshFeasible (pshUnits r) (reservoirs r) (pGenInit r) (pPumpInit r) (pshSol r)) ∧
    (∀ g : GTherm, IsThermalUnitFeasible (thermalUnits g) (thermalSol g))

theorem isStandardUcFeasible_def :
    IsStandardUcFeasible thermalUnits pshUnits reservoirs pGenInit pPumpInit demand thermalSol
      pshSol ↔
      (∀ t : Fin T, (∑ g : GTherm, (thermalSol g).q t) +
          (∑ r : R, ∑ g : G r, ((pshSol r).pGen g t - (pshSol r).pPump g t)) = demand t) ∧
        (∀ r : R, IsStandardPshFeasible (pshUnits r) (reservoirs r) (pGenInit r) (pPumpInit r)
          (pshSol r)) ∧
        (∀ g : GTherm, IsThermalUnitFeasible (thermalUnits g) (thermalSol g)) := Iff.rfl

@[simp, grind =]
theorem isStandardUcFeasible_iff :
    IsStandardUcFeasible thermalUnits pshUnits reservoirs pGenInit pPumpInit demand thermalSol
      pshSol ↔
      (∀ t : Fin T, (∑ g : GTherm, (thermalSol g).q t) +
          (∑ r : R, ∑ g : G r, ((pshSol r).pGen g t - (pshSol r).pPump g t)) = demand t) ∧
        (∀ r : R, IsStandardPshFeasible (pshUnits r) (reservoirs r) (pGenInit r) (pPumpInit r)
          (pshSol r)) ∧
        (∀ g : GTherm, IsThermalUnitFeasible (thermalUnits g) (thermalSol g)) := Iff.rfl

end SystemUc

/-- Total system objective cost of the day-ahead unit commitment problem with PSH units, summing
`thermalUnitCost` over all thermal generating units. -/
def ucTotalCost {GTherm : Type*} [Fintype GTherm] {T : ℕ}
    (thermalUnits : GTherm → ThermalUnit) (thermalSol : GTherm → ThermalUnitVars T) : ℝ :=
  ∑ g : GTherm, thermalUnitCost (thermalUnits g) (thermalSol g)

theorem ucTotalCost_def {GTherm : Type*} [Fintype GTherm] {T : ℕ}
    (thermalUnits : GTherm → ThermalUnit) (thermalSol : GTherm → ThermalUnitVars T) :
    ucTotalCost thermalUnits thermalSol =
      ∑ g : GTherm, thermalUnitCost (thermalUnits g) (thermalSol g) := rfl

@[simp, grind =]
theorem ucTotalCost_eq {GTherm : Type*} [Fintype GTherm] {T : ℕ}
    (thermalUnits : GTherm → ThermalUnit) (thermalSol : GTherm → ThermalUnitVars T) :
    ucTotalCost thermalUnits thermalSol =
      ∑ g : GTherm, thermalUnitCost (thermalUnits g) (thermalSol g) := rfl

end Papers.arxiv_2510_07751
