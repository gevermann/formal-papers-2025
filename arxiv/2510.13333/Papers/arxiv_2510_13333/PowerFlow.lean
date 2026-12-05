module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Armin Nurkanović, Anton
   Pozharskiy, Alexis Montoison, and Sungho Shin, "An Augmented Lagrangian Method on GPU for
   Security-Constrained AC Optimal Power Flow", arXiv:2510.13333 (v1, 2025-10-15),
   https://arxiv.org/abs/2510.13333v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.ACPowerFlow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2510_13333.Defs

import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polar AC Power-Flow Equations, Coordinate SCOPF Assembly, and Complex Admittance Bridge

Concrete polar AC power-flow equations for corrective Security-Constrained Optimal Power Flow
(AC-SCOPF), assembly into `SCOPF.CoordProblem`, and exact algebraic bridge to
`Optimization.ACPowerFlow.ACNetwork`:

1. **Vector recourse complementarity and `CoordProblem` feasibility**:
   `SCOPF.IsDroopComplementarity`, `SCOPF.IsPVPQComplementarity`,
   `SCOPF.CoordProblem.IsBaseFeasible`, `SCOPF.CoordProblem.IsContingencySol`,
   `SCOPF.CoordProblem.IsFeasible`.
2. **Polar AC power flow and `CoordProblem` assembly**: `SCOPF.ACNetwork.busVoltage`,
   `SCOPF.ACNetwork.polarActiveInj`, `SCOPF.ACNetwork.polarReactiveInj`,
   `SCOPF.ACNetwork.IsPolarBaseFeasible`, `SCOPF.ACNetwork.IsPolarContSol`,
   `SCOPF.ACNetwork.toCoordProblem`, `isBaseFeasible_toCoordProblem_iff`,
   `isContingencySol_toCoordProblem_iff`, `isFeasible_toCoordProblem_iff`.
3. **Bridge to `Optimization.ACPowerFlow`**: `SCOPF.ACNetwork.polarComplexVoltage`,
   `SCOPF.ACNetwork.nodalAdmittance`, `SCOPF.ACNetwork.nodalConductance`,
   `SCOPF.ACNetwork.nodalSusceptance`, `SCOPF.ACNetwork.nodalOutActivePower_polarComplexVoltage`,
   `SCOPF.ACNetwork.nodalOutReactivePower_polarComplexVoltage`,
   `SCOPF.ACNetwork.isPowerBalance_polarComplexVoltage_iff`,
   `SCOPF.ACNetwork.isPolarBaseFeasible_iff_isPowerBalance`.

## Source correspondence

- `arxiv.tex` (`arXiv:2510.13333v1`):
  - Section II-A (`\label{eq:droopmpec}` Eq. 2, `\label{eq:pvpq}` Eq. 3):
    `IsDroopComplementarity`, `IsPVPQComplementarity`.
  - Section II-B (`\label{eq:scopf}` Eq. 4): `ACNetwork.busVoltage`,
    `ACNetwork.polarActiveInj`, `ACNetwork.polarReactiveInj`, `ACNetwork.IsPolarBaseFeasible`,
    `ACNetwork.IsPolarContSol`, `ACNetwork.toCoordProblem`,
    `ACNetwork.isFeasible_toCoordProblem_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13333

open scoped BigOperators

namespace SCOPF

/-! ### 1. Recourse Complementarity and `CoordProblem` Feasibility Predicates -/

section RecourseAndFeasibilityDefs

/-- Vector droop complementarity system across all generators `GIdx`. -/
def IsDroopComplementarity {GIdx : Type*}
    (p₀ α : GIdx → ℝ) (Δ : ℝ) (pMin pMax p πPlus πMinus : GIdx → ℝ) : Prop :=
  (∀ g, πPlus g - πMinus g = p g - (p₀ g + α g * Δ)) ∧
    VecComplements πMinus (pMax - p) ∧ VecComplements πPlus (p - pMin)

/-- Definitional unfolding of `SCOPF.IsDroopComplementarity`. -/
theorem isDroopComplementarity_def {GIdx : Type*}
    (p₀ α : GIdx → ℝ) (Δ : ℝ) (pMin pMax p πPlus πMinus : GIdx → ℝ) :
    IsDroopComplementarity p₀ α Δ pMin pMax p πPlus πMinus =
      ((∀ g, πPlus g - πMinus g = p g - (p₀ g + α g * Δ)) ∧
        VecComplements πMinus (pMax - p) ∧ VecComplements πPlus (p - pMin)) := rfl

/-- Vector PV/PQ voltage control switching system across PV buses `PVIdx`. -/
def IsPVPQComplementarity {PVIdx : Type*}
    (v₀ qMin qMax v q νPlus νMinus : PVIdx → ℝ) : Prop :=
  (∀ b, νPlus b - νMinus b = v b - v₀ b) ∧
    VecComplements νMinus (qMax - q) ∧ VecComplements νPlus (q - qMin)

/-- Definitional unfolding of `SCOPF.IsPVPQComplementarity`. -/
theorem isPVPQComplementarity_def {PVIdx : Type*}
    (v₀ qMin qMax v q νPlus νMinus : PVIdx → ℝ) :
    IsPVPQComplementarity v₀ qMin qMax v q νPlus νMinus =
      ((∀ b, νPlus b - νMinus b = v b - v₀ b) ∧
        VecComplements νMinus (qMax - q) ∧ VecComplements νPlus (q - qMin)) := rfl

namespace CoordProblem

variable {ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ : Type*}

/-- Base-case feasibility `g₀(x₀, u₀) = 0 ∧ h₀(x₀, u₀) ≤ 0`. -/
def IsBaseFeasible (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) : Prop :=
  (∀ i, P.baseEq x₀ u₀ i = 0) ∧ (∀ j, P.baseIneq x₀ u₀ j ≤ 0)

/-- Definitional unfolding of `CoordProblem.IsBaseFeasible`. -/
theorem isBaseFeasible_def (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) : P.IsBaseFeasible x₀ u₀ =
      ((∀ i, P.baseEq x₀ u₀ i = 0) ∧ (∀ j, P.baseIneq x₀ u₀ j ≤ 0)) := rfl

@[simp, grind =] theorem isBaseFeasible_iff
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) : P.IsBaseFeasible x₀ u₀ ↔
      (∀ i, P.baseEq x₀ u₀ i = 0) ∧ (∀ j, P.baseIneq x₀ u₀ j ≤ 0) := Iff.rfl

/-- Post-contingency feasibility of `(xₖ, uₖ)` in contingency `k` for fixed base control `u₀`. -/
def IsContingencySol (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (k : KIdx) (u₀ : ιU₀ → ℝ) (xₖ : ιXₖ → ℝ) (uₖ : ιUₖ → ℝ) : Prop :=
  (∀ i, P.contEq k u₀ xₖ uₖ i = 0) ∧ (∀ j, P.contIneq k xₖ uₖ j ≤ 0) ∧
    VecComplements (P.compG xₖ uₖ) (P.compH xₖ uₖ)

/-- Definitional unfolding of `CoordProblem.IsContingencySol`. -/
theorem isContingencySol_def (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (k : KIdx) (u₀ : ιU₀ → ℝ) (xₖ : ιXₖ → ℝ) (uₖ : ιUₖ → ℝ) : P.IsContingencySol k u₀ xₖ uₖ =
      ((∀ i, P.contEq k u₀ xₖ uₖ i = 0) ∧ (∀ j, P.contIneq k xₖ uₖ j ≤ 0) ∧
        VecComplements (P.compG xₖ uₖ) (P.compH xₖ uₖ)) := rfl

@[simp, grind =] theorem isContingencySol_iff
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (k : KIdx) (u₀ : ιU₀ → ℝ) (xₖ : ιXₖ → ℝ) (uₖ : ιUₖ → ℝ) : P.IsContingencySol k u₀ xₖ uₖ ↔
      (∀ i, P.contEq k u₀ xₖ uₖ i = 0) ∧ (∀ j, P.contIneq k xₖ uₖ j ≤ 0) ∧
        VecComplements (P.compG xₖ uₖ) (P.compH xₖ uₖ) := Iff.rfl

/-- Joint corrective SCOPF feasibility across the base case and all contingencies. -/
def IsFeasible (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ) : Prop :=
  P.IsBaseFeasible x₀ u₀ ∧ ∀ k, P.IsContingencySol k u₀ (x k) (u k)

/-- Definitional unfolding of `CoordProblem.IsFeasible`. -/
theorem isFeasible_def (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ) :
    P.IsFeasible x₀ u₀ x u =
      (P.IsBaseFeasible x₀ u₀ ∧ ∀ k, P.IsContingencySol k u₀ (x k) (u k)) := rfl

@[simp, grind =] theorem isFeasible_iff
    (P : CoordProblem ιX₀ ιU₀ ιXₖ ιUₖ KIdx Eq₀ Ineq₀ Eqₖ Ineqₖ Compₖ)
    (x₀ : ιX₀ → ℝ) (u₀ : ιU₀ → ℝ) (x : KIdx → ιXₖ → ℝ) (u : KIdx → ιUₖ → ℝ) :
    P.IsFeasible x₀ u₀ x u ↔
      P.IsBaseFeasible x₀ u₀ ∧ ∀ k, P.IsContingencySol k u₀ (x k) (u k) := Iff.rfl

end CoordProblem

end RecourseAndFeasibilityDefs

/-! ### 2. Concrete Polar AC Network Power-Flow Equations and `toCoordProblem` Assembly -/

namespace ACNetwork

section PolarPowerFlow

variable {PVIdx PQIdx GIdx LineIdx KIdx : Type*}

/-- Full bus voltage magnitude vector `v_b` assembled from PV voltage setpoints `vPV` and PQ
voltage magnitudes `vPQ`. -/
def busVoltage (vPV : PVIdx → ℝ) (vPQ : PQIdx → ℝ) : PVIdx ⊕ PQIdx → ℝ :=
  Sum.elim vPV vPQ

@[simp, grind =] theorem busVoltage_inl (vPV : PVIdx → ℝ) (vPQ : PQIdx → ℝ) (b : PVIdx) :
    busVoltage vPV vPQ (.inl b) = vPV b := rfl

@[simp, grind =] theorem busVoltage_inr (vPV : PVIdx → ℝ) (vPQ : PQIdx → ℝ) (b : PQIdx) :
    busVoltage vPV vPQ (.inr b) = vPQ b := rfl

/-- Polar AC nodal active power injection at bus `b`:
`v_b ∑_{m} v_m (G_{bm} cos(θ_b - θ_m) + B_{bm} sin(θ_b - θ_m))`. -/
noncomputable def polarActiveInj [Fintype PVIdx] [Fintype PQIdx]
    (G B : (PVIdx ⊕ PQIdx) → (PVIdx ⊕ PQIdx) → ℝ)
    (v theta : PVIdx ⊕ PQIdx → ℝ) (b : PVIdx ⊕ PQIdx) : ℝ :=
  v b * ∑ m : PVIdx ⊕ PQIdx,
    v m * (G b m * Real.cos (theta b - theta m) + B b m * Real.sin (theta b - theta m))

@[simp, grind =] theorem polarActiveInj_apply [Fintype PVIdx] [Fintype PQIdx]
    (G B : (PVIdx ⊕ PQIdx) → (PVIdx ⊕ PQIdx) → ℝ)
    (v theta : PVIdx ⊕ PQIdx → ℝ) (b : PVIdx ⊕ PQIdx) :
    polarActiveInj G B v theta b =
      v b * ∑ m : PVIdx ⊕ PQIdx,
        v m * (G b m * Real.cos (theta b - theta m) + B b m * Real.sin (theta b - theta m)) := rfl

/-- Polar AC nodal reactive power injection at bus `b`:
`v_b ∑_{m} v_m (G_{bm} sin(θ_b - θ_m) - B_{bm} cos(θ_b - θ_m))`. -/
noncomputable def polarReactiveInj [Fintype PVIdx] [Fintype PQIdx]
    (G B : (PVIdx ⊕ PQIdx) → (PVIdx ⊕ PQIdx) → ℝ)
    (v theta : PVIdx ⊕ PQIdx → ℝ) (b : PVIdx ⊕ PQIdx) : ℝ :=
  v b * ∑ m : PVIdx ⊕ PQIdx,
    v m * (G b m * Real.sin (theta b - theta m) - B b m * Real.cos (theta b - theta m))

@[simp, grind =] theorem polarReactiveInj_apply [Fintype PVIdx] [Fintype PQIdx]
    (G B : (PVIdx ⊕ PQIdx) → (PVIdx ⊕ PQIdx) → ℝ)
    (v theta : PVIdx ⊕ PQIdx → ℝ) (b : PVIdx ⊕ PQIdx) :
    polarReactiveInj G B v theta b =
      v b * ∑ m : PVIdx ⊕ PQIdx,
        v m * (G b m * Real.sin (theta b - theta m) - B b m * Real.cos (theta b - theta m)) := rfl

/-- Total active power generation injected at bus `b`. -/
def busGenP [Fintype GIdx] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : ACNetwork PVIdx PQIdx GIdx LineIdx KIdx) (pGen : GIdx → ℝ) (b : PVIdx ⊕ PQIdx) : ℝ :=
  ∑ g : GIdx, if net.genBus g = b then pGen g else 0

@[simp, grind =] theorem busGenP_apply [Fintype GIdx] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : ACNetwork PVIdx PQIdx GIdx LineIdx KIdx) (pGen : GIdx → ℝ) (b : PVIdx ⊕ PQIdx) :
    net.busGenP pGen b = ∑ g : GIdx, if net.genBus g = b then pGen g else 0 := rfl

/-- Total reactive power generation injected at bus `b`. -/
def busGenQ [Fintype GIdx] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : ACNetwork PVIdx PQIdx GIdx LineIdx KIdx) (qGen : GIdx → ℝ) (b : PVIdx ⊕ PQIdx) : ℝ :=
  ∑ g : GIdx, if net.genBus g = b then qGen g else 0

@[simp, grind =] theorem busGenQ_apply [Fintype GIdx] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : ACNetwork PVIdx PQIdx GIdx LineIdx KIdx) (qGen : GIdx → ℝ) (b : PVIdx ⊕ PQIdx) :
    net.busGenQ qGen b = ∑ g : GIdx, if net.genBus g = b then qGen g else 0 := rfl

/-- Physical polar base-case feasibility on `net`: active and reactive AC power balance at every
bus, generator active/reactive capacity bounds, bus voltage bounds, and line-flow limits. -/
def IsPolarBaseFeasible [Fintype PVIdx] [Fintype PQIdx] [Fintype GIdx]
    [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : ACNetwork PVIdx PQIdx GIdx LineIdx KIdx)
    (x₀ : BaseState PVIdx PQIdx GIdx) (u₀ : BaseControl GIdx PVIdx) : Prop :=
  let v₀ := busVoltage u₀.vPV x₀.vPQ
  (∀ b, net.busGenP u₀.pGen b - net.pLoad b -
      polarActiveInj net.baseCond net.baseSusc v₀ x₀.theta b = 0) ∧
    (∀ b, net.busGenQ x₀.qGen b - net.qLoad b -
      polarReactiveInj net.baseCond net.baseSusc v₀ x₀.theta b = 0) ∧
    (∀ g, net.pMin g ≤ u₀.pGen g ∧ u₀.pGen g ≤ net.pMax g) ∧
    (∀ g, net.qMin g ≤ x₀.qGen g ∧ x₀.qGen g ≤ net.qMax g) ∧
    (∀ b, net.vMin b ≤ v₀ b ∧ v₀ b ≤ net.vMax b) ∧
    (∀ ℓ, net.baseLineFlow x₀ u₀ ℓ ≤ 0)

/-- Physical polar post-contingency recourse feasibility in contingency `k` for base control `u₀`:
polar AC active/reactive power balance on `(G^k, B^k)`, voltage and line-flow bounds, AGC droop
complementarity `IsDroopComplementarity`, and PV/PQ voltage-switching complementarity
`IsPVPQComplementarity`. -/
def IsPolarContSol [Fintype PVIdx] [Fintype PQIdx] [Fintype GIdx]
    [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : ACNetwork PVIdx PQIdx GIdx LineIdx KIdx) (k : KIdx)
    (u₀ : BaseControl GIdx PVIdx) (xₖ : ContState PVIdx PQIdx GIdx)
    (uₖ : ContControl GIdx PVIdx) : Prop :=
  let vₖ := busVoltage uₖ.vPV xₖ.vPQ
  (∀ b, net.busGenP uₖ.pGen b - net.pLoad b -
      polarActiveInj (net.contCond k) (net.contSusc k) vₖ xₖ.theta b = 0) ∧
    (∀ b, net.busGenQ xₖ.qGen b - net.qLoad b -
      polarReactiveInj (net.contCond k) (net.contSusc k) vₖ xₖ.theta b = 0) ∧
    (∀ b, net.vMin b ≤ vₖ b ∧ vₖ b ≤ net.vMax b) ∧
    (∀ ℓ, net.contLineFlow k xₖ uₖ ℓ ≤ 0) ∧
    IsDroopComplementarity u₀.pGen net.alpha xₖ.delta net.pMin net.pMax
      uₖ.pGen xₖ.piPlus xₖ.piMinus ∧
    IsPVPQComplementarity u₀.vPV (fun b ↦ net.qMin (net.pvGen b))
      (fun b ↦ net.qMax (net.pvGen b)) uₖ.vPV (fun b ↦ xₖ.qGen (net.pvGen b))
      xₖ.nuPlus xₖ.nuMinus ∧
    (∀ g, net.qMin g ≤ xₖ.qGen g ∧ xₖ.qGen g ≤ net.qMax g)

/-- Coordinate index type for `BaseState`. -/
abbrev BaseXIdx (PVIdx PQIdx GIdx : Type*) := (PVIdx ⊕ PQIdx) ⊕ PQIdx ⊕ GIdx
/-- Coordinate index type for `BaseControl`. -/
abbrev BaseUIdx (GIdx PVIdx : Type*) := GIdx ⊕ PVIdx
/-- Coordinate index type for `ContState`. -/
abbrev ContXIdx (PVIdx PQIdx GIdx : Type*) :=
  (PVIdx ⊕ PQIdx) ⊕ PQIdx ⊕ GIdx ⊕ Unit ⊕ (GIdx ⊕ GIdx) ⊕ (PVIdx ⊕ PVIdx)
/-- Coordinate index type for `ContControl`. -/
abbrev ContUIdx (GIdx PVIdx : Type*) := GIdx ⊕ PVIdx

/-- Decode `BaseState` from coordinate vector `BaseXIdx → ℝ`. -/
def decodeBaseState (x₀ : BaseXIdx PVIdx PQIdx GIdx → ℝ) : BaseState PVIdx PQIdx GIdx :=
  ⟨fun b ↦ x₀ (.inl b), fun b ↦ x₀ (.inr (.inl b)), fun g ↦ x₀ (.inr (.inr g))⟩

/-- Encode `BaseState` into coordinate vector `BaseXIdx → ℝ`. -/
def encodeBaseState (x₀ : BaseState PVIdx PQIdx GIdx) : BaseXIdx PVIdx PQIdx GIdx → ℝ
  | .inl b => x₀.theta b | .inr (.inl b) => x₀.vPQ b | .inr (.inr g) => x₀.qGen g

/-- Decode `BaseControl` from coordinate vector `BaseUIdx → ℝ`. -/
def decodeBaseControl (u₀ : BaseUIdx GIdx PVIdx → ℝ) : BaseControl GIdx PVIdx :=
  ⟨fun g ↦ u₀ (.inl g), fun b ↦ u₀ (.inr b)⟩

/-- Encode `BaseControl` into coordinate vector `BaseUIdx → ℝ`. -/
def encodeBaseControl (u₀ : BaseControl GIdx PVIdx) : BaseUIdx GIdx PVIdx → ℝ
  | .inl g => u₀.pGen g | .inr b => u₀.vPV b

/-- Decode `ContState` from coordinate vector `ContXIdx → ℝ`. -/
def decodeContState (xₖ : ContXIdx PVIdx PQIdx GIdx → ℝ) : ContState PVIdx PQIdx GIdx :=
  ⟨fun b ↦ xₖ (.inl b), fun b ↦ xₖ (.inr (.inl b)), fun g ↦ xₖ (.inr (.inr (.inl g))),
   xₖ (.inr (.inr (.inr (.inl ())))),
   fun g ↦ xₖ (.inr (.inr (.inr (.inr (.inl (.inl g)))))),
   fun g ↦ xₖ (.inr (.inr (.inr (.inr (.inl (.inr g)))))),
   fun b ↦ xₖ (.inr (.inr (.inr (.inr (.inr (.inl b)))))),
   fun b ↦ xₖ (.inr (.inr (.inr (.inr (.inr (.inr b))))))⟩

/-- Encode `ContState` into coordinate vector `ContXIdx → ℝ`. -/
def encodeContState (xₖ : ContState PVIdx PQIdx GIdx) : ContXIdx PVIdx PQIdx GIdx → ℝ
  | .inl b => xₖ.theta b
  | .inr (.inl b) => xₖ.vPQ b
  | .inr (.inr (.inl g)) => xₖ.qGen g
  | .inr (.inr (.inr (.inl ()))) => xₖ.delta
  | .inr (.inr (.inr (.inr (.inl (.inl g))))) => xₖ.piPlus g
  | .inr (.inr (.inr (.inr (.inl (.inr g))))) => xₖ.piMinus g
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => xₖ.nuPlus b
  | .inr (.inr (.inr (.inr (.inr (.inr b))))) => xₖ.nuMinus b

/-- Decode `ContControl` from coordinate vector `ContUIdx → ℝ`. -/
def decodeContControl (uₖ : ContUIdx GIdx PVIdx → ℝ) : ContControl GIdx PVIdx :=
  ⟨fun g ↦ uₖ (.inl g), fun b ↦ uₖ (.inr b)⟩

/-- Encode `ContControl` into coordinate vector `ContUIdx → ℝ`. -/
def encodeContControl (uₖ : ContControl GIdx PVIdx) : ContUIdx GIdx PVIdx → ℝ
  | .inl g => uₖ.pGen g | .inr b => uₖ.vPV b

@[simp] theorem decode_encodeBaseState (x₀ : BaseState PVIdx PQIdx GIdx) :
    decodeBaseState (encodeBaseState x₀) = x₀ := by cases x₀; rfl

@[simp] theorem decode_encodeBaseControl (u₀ : BaseControl GIdx PVIdx) :
    decodeBaseControl (encodeBaseControl u₀) = u₀ := by cases u₀; rfl

@[simp] theorem decode_encodeContState (xₖ : ContState PVIdx PQIdx GIdx) :
    decodeContState (encodeContState xₖ) = xₖ := by cases xₖ; rfl

@[simp] theorem decode_encodeContControl (uₖ : ContControl GIdx PVIdx) :
    decodeContControl (encodeContControl uₖ) = uₖ := by cases uₖ; rfl

/-- Base equality index type: active and reactive AC power balance across all buses. -/
abbrev NetEq0 (PVIdx PQIdx : Type*) := (PVIdx ⊕ PQIdx) ⊕ (PVIdx ⊕ PQIdx)
/-- Base inequality index type: generator bounds, bus voltage bounds, and line thermal limits. -/
abbrev NetIneq0 (PVIdx PQIdx GIdx LineIdx : Type*) :=
  (GIdx ⊕ GIdx) ⊕ (GIdx ⊕ GIdx) ⊕ ((PVIdx ⊕ PQIdx) ⊕ (PVIdx ⊕ PQIdx)) ⊕ LineIdx
/-- Contingency equality index type: power balance plus linear AGC droop and PV/PQ equations. -/
abbrev NetEqK (PVIdx PQIdx GIdx : Type*) :=
  (PVIdx ⊕ PQIdx) ⊕ (PVIdx ⊕ PQIdx) ⊕ GIdx ⊕ PVIdx
/-- Contingency inequality index type: voltage bounds, reactive bounds, and line thermal limits. -/
abbrev NetIneqK (PVIdx PQIdx GIdx LineIdx : Type*) :=
  ((PVIdx ⊕ PQIdx) ⊕ (PVIdx ⊕ PQIdx)) ⊕ (GIdx ⊕ GIdx) ⊕ LineIdx
/-- Complementarity index type in each contingency: AGC droop pairs and PV/PQ switching pairs. -/
abbrev NetCompK (GIdx PVIdx : Type*) := (GIdx ⊕ GIdx) ⊕ (PVIdx ⊕ PVIdx)

/-- Assemble a concrete `ACNetwork` into a `SCOPF.CoordProblem` whose state/control coordinates,
polar AC power-flow equations, operational limits, and `(compG, compH)` recourse complementarity
maps match the corrective AC-SCOPF model. -/
noncomputable def toCoordProblem [Fintype PVIdx] [Fintype PQIdx] [Fintype GIdx]
    [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : ACNetwork PVIdx PQIdx GIdx LineIdx KIdx) :
    CoordProblem (BaseXIdx PVIdx PQIdx GIdx) (BaseUIdx GIdx PVIdx)
      (ContXIdx PVIdx PQIdx GIdx) (ContUIdx GIdx PVIdx) KIdx
      (NetEq0 PVIdx PQIdx) (NetIneq0 PVIdx PQIdx GIdx LineIdx)
      (NetEqK PVIdx PQIdx GIdx) (NetIneqK PVIdx PQIdx GIdx LineIdx)
      (NetCompK GIdx PVIdx) where
  obj x₀ u₀ := net.cost (decodeBaseState x₀) (decodeBaseControl u₀)
  baseEq x₀ u₀ :=
    let sx := decodeBaseState x₀; let su := decodeBaseControl u₀
    let v₀ := busVoltage su.vPV sx.vPQ
    fun
      | .inl b => net.busGenP su.pGen b - net.pLoad b -
          polarActiveInj net.baseCond net.baseSusc v₀ sx.theta b
      | .inr b => net.busGenQ sx.qGen b - net.qLoad b -
          polarReactiveInj net.baseCond net.baseSusc v₀ sx.theta b
  baseIneq x₀ u₀ :=
    let sx := decodeBaseState x₀; let su := decodeBaseControl u₀
    let v₀ := busVoltage su.vPV sx.vPQ
    fun
      | .inl (.inl g) => net.pMin g - su.pGen g
      | .inl (.inr g) => su.pGen g - net.pMax g
      | .inr (.inl (.inl g)) => net.qMin g - sx.qGen g
      | .inr (.inl (.inr g)) => sx.qGen g - net.qMax g
      | .inr (.inr (.inl (.inl b))) => net.vMin b - v₀ b
      | .inr (.inr (.inl (.inr b))) => v₀ b - net.vMax b
      | .inr (.inr (.inr ℓ)) => net.baseLineFlow sx su ℓ
  contEq k u₀ xₖ uₖ :=
    let su₀ := decodeBaseControl u₀; let sx := decodeContState xₖ; let su := decodeContControl uₖ
    let vₖ := busVoltage su.vPV sx.vPQ
    fun
      | .inl b => net.busGenP su.pGen b - net.pLoad b -
          polarActiveInj (net.contCond k) (net.contSusc k) vₖ sx.theta b
      | .inr (.inl b) => net.busGenQ sx.qGen b - net.qLoad b -
          polarReactiveInj (net.contCond k) (net.contSusc k) vₖ sx.theta b
      | .inr (.inr (.inl g)) =>
          (sx.piPlus g - sx.piMinus g) - (su.pGen g - (su₀.pGen g + net.alpha g * sx.delta))
      | .inr (.inr (.inr b)) =>
          (sx.nuPlus b - sx.nuMinus b) - (su.vPV b - su₀.vPV b)
  contIneq k xₖ uₖ :=
    let sx := decodeContState xₖ; let su := decodeContControl uₖ
    let vₖ := busVoltage su.vPV sx.vPQ
    fun
      | .inl (.inl b) => net.vMin b - vₖ b
      | .inl (.inr b) => vₖ b - net.vMax b
      | .inr (.inl (.inl g)) => net.qMin g - sx.qGen g
      | .inr (.inl (.inr g)) => sx.qGen g - net.qMax g
      | .inr (.inr ℓ) => net.contLineFlow k sx su ℓ
  compG xₖ _ :=
    let sx := decodeContState xₖ
    fun
      | .inl (.inl g) => sx.piMinus g | .inl (.inr g) => sx.piPlus g
      | .inr (.inl b) => sx.nuMinus b | .inr (.inr b) => sx.nuPlus b
  compH xₖ uₖ :=
    let sx := decodeContState xₖ; let su := decodeContControl uₖ
    fun
      | .inl (.inl g) => net.pMax g - su.pGen g
      | .inl (.inr g) => su.pGen g - net.pMin g
      | .inr (.inl b) => net.qMax (net.pvGen b) - sx.qGen (net.pvGen b)
      | .inr (.inr b) => sx.qGen (net.pvGen b) - net.qMin (net.pvGen b)

/-- **Exact equivalence of `net.toCoordProblem.IsBaseFeasible` with polar AC base feasibility**. -/
theorem isBaseFeasible_toCoordProblem_iff [Fintype PVIdx] [Fintype PQIdx] [Fintype GIdx]
    [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : ACNetwork PVIdx PQIdx GIdx LineIdx KIdx)
    (x₀ : BaseState PVIdx PQIdx GIdx) (u₀ : BaseControl GIdx PVIdx) :
    net.toCoordProblem.IsBaseFeasible (encodeBaseState x₀) (encodeBaseControl u₀) ↔
      net.IsPolarBaseFeasible x₀ u₀ := by
  simp only [CoordProblem.isBaseFeasible_iff, IsPolarBaseFeasible, toCoordProblem,
    decode_encodeBaseState, decode_encodeBaseControl]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨fun b ↦ heq (.inl b), fun b ↦ heq (.inr b),
      fun g ↦ ⟨by linarith [hineq (.inl (.inl g))], by linarith [hineq (.inl (.inr g))]⟩,
      fun g ↦ ⟨by linarith [hineq (.inr (.inl (.inl g)))],
        by linarith [hineq (.inr (.inl (.inr g)))]⟩,
      fun b ↦ ⟨by linarith [hineq (.inr (.inr (.inl (.inl b))))],
        by linarith [hineq (.inr (.inr (.inl (.inr b))))]⟩,
      fun ℓ ↦ hineq (.inr (.inr (.inr ℓ)))⟩
  · rintro ⟨hp, hq, hpbd, hqbd, hvbd, hline⟩
    refine ⟨?_, ?_⟩
    · rintro (b | b); exacts [hp b, hq b]
    · rintro ((g | g) | (g | g) | (b | b) | ℓ)
      · linarith [(hpbd g).1]
      · linarith [(hpbd g).2]
      · linarith [(hqbd g).1]
      · linarith [(hqbd g).2]
      · linarith [(hvbd b).1]
      · linarith [(hvbd b).2]
      · exact hline ℓ

/-- **Exact equivalence of `net.toCoordProblem.IsContingencySol` with polar AC post-contingency
power flow, AGC droop complementarity, and PV/PQ voltage-switching complementarity**. -/
theorem isContingencySol_toCoordProblem_iff [Fintype PVIdx] [Fintype PQIdx] [Fintype GIdx]
    [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : ACNetwork PVIdx PQIdx GIdx LineIdx KIdx) (k : KIdx)
    (u₀ : BaseControl GIdx PVIdx) (xₖ : ContState PVIdx PQIdx GIdx)
    (uₖ : ContControl GIdx PVIdx) :
    net.toCoordProblem.IsContingencySol k (encodeBaseControl u₀)
        (encodeContState xₖ) (encodeContControl uₖ) ↔
      net.IsPolarContSol k u₀ xₖ uₖ := by
  simp only [CoordProblem.isContingencySol_iff, IsPolarContSol, toCoordProblem,
    decode_encodeBaseControl, decode_encodeContState, decode_encodeContControl]
  constructor
  · rintro ⟨heq, hineq, hcomp⟩
    refine ⟨fun b ↦ heq (.inl b), fun b ↦ heq (.inr (.inl b)),
      fun b ↦ ⟨by linarith [hineq (.inl (.inl b))], by linarith [hineq (.inl (.inr b))]⟩,
      fun ℓ ↦ hineq (.inr (.inr ℓ)),
      ⟨fun g ↦ sub_eq_zero.mp (heq (.inr (.inr (.inl g)))),
        fun g ↦ hcomp (.inl (.inl g)), fun g ↦ hcomp (.inl (.inr g))⟩,
      ⟨fun b ↦ sub_eq_zero.mp (heq (.inr (.inr (.inr b)))),
        fun b ↦ hcomp (.inr (.inl b)), fun b ↦ hcomp (.inr (.inr b))⟩,
      fun g ↦ ⟨by linarith [hineq (.inr (.inl (.inl g)))],
        by linarith [hineq (.inr (.inl (.inr g)))]⟩⟩
  · rintro ⟨hp, hq, hvbd, hline, ⟨hd_eq, hd_m, hd_p⟩, ⟨hpv_eq, hpv_m, hpv_p⟩, hqbd⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro (b | b | g | b)
      exacts [hp b, hq b, sub_eq_zero.mpr (hd_eq g), sub_eq_zero.mpr (hpv_eq b)]
    · rintro ((b | b) | (g | g) | ℓ)
      · linarith [(hvbd b).1]
      · linarith [(hvbd b).2]
      · linarith [(hqbd g).1]
      · linarith [(hqbd g).2]
      · exact hline ℓ
    · rintro ((g | g) | (b | b)); exacts [hd_m g, hd_p g, hpv_m b, hpv_p b]

/-- **End-to-end equivalence between `net.toCoordProblem.IsFeasible` and joint polar AC-SCOPF
feasibility**. -/
theorem isFeasible_toCoordProblem_iff [Fintype PVIdx] [Fintype PQIdx] [Fintype GIdx]
    [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : ACNetwork PVIdx PQIdx GIdx LineIdx KIdx)
    (x₀ : BaseState PVIdx PQIdx GIdx) (u₀ : BaseControl GIdx PVIdx)
    (x : KIdx → ContState PVIdx PQIdx GIdx) (u : KIdx → ContControl GIdx PVIdx) :
    net.toCoordProblem.IsFeasible (encodeBaseState x₀) (encodeBaseControl u₀)
        (fun k ↦ encodeContState (x k)) (fun k ↦ encodeContControl (u k)) ↔
      net.IsPolarBaseFeasible x₀ u₀ ∧ ∀ k, net.IsPolarContSol k u₀ (x k) (u k) := by
  rw [CoordProblem.isFeasible_iff, isBaseFeasible_toCoordProblem_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun k ↦ isContingencySol_toCoordProblem_iff ..

end PolarPowerFlow

/-! ### 3. Bridge to Canonical `Optimization.ACPowerFlow.ACNetwork` -/

section ACPowerFlowBridge

open PaperLib

variable {PVIdx PQIdx E : Type*}

/-- Complex bus voltage phasor `v_b (cos θ_b + i sin θ_b)` assembled from polar voltage
magnitudes `v` and phase angles `theta`. -/
noncomputable def polarComplexVoltage (v theta : PVIdx ⊕ PQIdx → ℝ) (b : PVIdx ⊕ PQIdx) : ℂ :=
  (v b : ℂ) * (Real.cos (theta b) + Real.sin (theta b) * Complex.I)

/-- Definitional unfolding of `SCOPF.ACNetwork.polarComplexVoltage`. -/
theorem polarComplexVoltage_def (v theta : PVIdx ⊕ PQIdx → ℝ) (b : PVIdx ⊕ PQIdx) :
    polarComplexVoltage v theta b =
      (v b : ℂ) * (Real.cos (theta b) + Real.sin (theta b) * Complex.I) := rfl

@[simp, grind =] theorem polarComplexVoltage_re
    (v theta : PVIdx ⊕ PQIdx → ℝ) (b : PVIdx ⊕ PQIdx) :
    (polarComplexVoltage v theta b).re = v b * Real.cos (theta b) := by
  rw [polarComplexVoltage_def]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

@[simp, grind =] theorem polarComplexVoltage_im
    (v theta : PVIdx ⊕ PQIdx → ℝ) (b : PVIdx ⊕ PQIdx) :
    (polarComplexVoltage v theta b).im = v b * Real.sin (theta b) := by
  rw [polarComplexVoltage_def]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Nodal bus admittance matrix `Y_{bm}` induced by an `Optimization.ACPowerFlow.ACNetwork`:
each branch `e` contributes `+ net.admittance e` at `(src e, src e)` and `(dst e, dst e)`, and
`- net.admittance e` at `(src e, dst e)` and `(dst e, src e)`. -/
def nodalAdmittance [Fintype E] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : Optimization.ACPowerFlow.ACNetwork (PVIdx ⊕ PQIdx) E) (b m : PVIdx ⊕ PQIdx) : ℂ :=
  ∑ e : E,
    ((if b = net.src e ∧ m = net.src e then net.admittance e else 0) +
     (if b = net.dst e ∧ m = net.dst e then net.admittance e else 0) -
     (if b = net.src e ∧ m = net.dst e then net.admittance e else 0) -
     (if b = net.dst e ∧ m = net.src e then net.admittance e else 0))

/-- Definitional unfolding of `SCOPF.ACNetwork.nodalAdmittance`. -/
theorem nodalAdmittance_def [Fintype E] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : Optimization.ACPowerFlow.ACNetwork (PVIdx ⊕ PQIdx) E) (b m : PVIdx ⊕ PQIdx) :
    nodalAdmittance net b m =
      ∑ e : E,
        ((if b = net.src e ∧ m = net.src e then net.admittance e else 0) +
         (if b = net.dst e ∧ m = net.dst e then net.admittance e else 0) -
         (if b = net.src e ∧ m = net.dst e then net.admittance e else 0) -
         (if b = net.dst e ∧ m = net.src e then net.admittance e else 0)) := rfl

/-- Nodal conductance matrix `G_{bm} = Re(Y_{bm})` induced by `net`. -/
def nodalConductance [Fintype E] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : Optimization.ACPowerFlow.ACNetwork (PVIdx ⊕ PQIdx) E) (b m : PVIdx ⊕ PQIdx) : ℝ :=
  (nodalAdmittance net b m).re

@[simp, grind =] theorem nodalConductance_apply [Fintype E] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : Optimization.ACPowerFlow.ACNetwork (PVIdx ⊕ PQIdx) E) (b m : PVIdx ⊕ PQIdx) :
    nodalConductance net b m = (nodalAdmittance net b m).re := rfl

/-- Nodal susceptance matrix `B_{bm} = Im(Y_{bm})` induced by `net`. -/
def nodalSusceptance [Fintype E] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : Optimization.ACPowerFlow.ACNetwork (PVIdx ⊕ PQIdx) E) (b m : PVIdx ⊕ PQIdx) : ℝ :=
  (nodalAdmittance net b m).im

@[simp, grind =] theorem nodalSusceptance_apply [Fintype E] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : Optimization.ACPowerFlow.ACNetwork (PVIdx ⊕ PQIdx) E) (b m : PVIdx ⊕ PQIdx) :
    nodalSusceptance net b m = (nodalAdmittance net b m).im := rfl

private lemma sum_ite_and_eq_left {N : Type*} [Fintype N] [DecidableEq N]
    (p : Prop) [Decidable p] (a : N) (f : N → ℂ) :
    (∑ m : N, if p ∧ m = a then f m else 0) = if p then f a else 0 := by
  by_cases hp : p <;> simp [hp]

private lemma branch_admittance_sum_eq
    {N : Type*} [Fintype N] [DecidableEq N] (y : ℂ) (s d b : N) (V : N → ℂ) :
    (∑ m : N, V b * star
      ((if b = s ∧ m = s then y else 0) + (if b = d ∧ m = d then y else 0) -
       (if b = s ∧ m = d then y else 0) - (if b = d ∧ m = s then y else 0)) * star (V m)) =
      (if s = b then Optimization.ACPowerFlow.branchComplexPower y (V s) (V d) else 0) +
      (if d = b then Optimization.ACPowerFlow.branchComplexPower y (V d) (V s) else 0) := by
  have hterm : ∀ a c : N,
      (∑ m : N, V b * star (if b = a ∧ m = c then y else 0) * star (V m)) =
        if a = b then V b * star y * star (V c) else 0 := fun a c ↦ by
    have heq : (fun m : N ↦ V b * star (if b = a ∧ m = c then y else 0) * star (V m)) =
        fun m ↦ if b = a ∧ m = c then V b * star y * star (V m) else 0 := by
      ext m; split_ifs <;> simp
    rw [heq, sum_ite_and_eq_left]; simp only [@eq_comm _ b a]
  simp only [star_sub, star_add, mul_add, mul_sub, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hterm]
  by_cases hs : s = b <;> by_cases hd : d = b <;>
    simp [hs, hd, Optimization.ACPowerFlow.branchComplexPower_apply] <;> ring

/-- Complex outgoing power `nodalOutComplexPower net V b` expressed via `nodalAdmittance net`. -/
theorem nodalOutComplexPower_eq_sum_nodalAdmittance
    [Fintype PVIdx] [Fintype PQIdx] [Fintype E] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : Optimization.ACPowerFlow.ACNetwork (PVIdx ⊕ PQIdx) E)
    (V : PVIdx ⊕ PQIdx → ℂ) (b : PVIdx ⊕ PQIdx) :
    Optimization.ACPowerFlow.nodalOutComplexPower net V b =
      ∑ m : PVIdx ⊕ PQIdx, V b * star (nodalAdmittance net b m) * star (V m) := by
  classical
  simp only [Optimization.ACPowerFlow.nodalOutComplexPower_apply, nodalAdmittance_def,
    Complex.star_def, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simpa only [← Complex.star_def] using
    (branch_admittance_sum_eq (net.admittance e) (net.src e) (net.dst e) b V).symm

private lemma polarComplexVoltage_mul_star_admittance
    (y : ℂ) (vb vm θb θm : ℝ) :
    (vb : ℂ) * (Real.cos θb + Real.sin θb * Complex.I) * star y *
        star ((vm : ℂ) * (Real.cos θm + Real.sin θm * Complex.I)) =
      ⟨vb * (vm * (y.re * Real.cos (θb - θm) + y.im * Real.sin (θb - θm))),
       vb * (vm * (y.re * Real.sin (θb - θm) - y.im * Real.cos (θb - θm)))⟩ := by
  apply Complex.ext <;> rw [Real.cos_sub, Real.sin_sub] <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im] <;> ring

/-- **Exact active power identity**: outgoing active power in `Optimization.ACPowerFlow.ACNetwork`
at `polarComplexVoltage v theta` equals `polarActiveInj` on `nodalConductance` and
`nodalSusceptance`. -/
theorem nodalOutActivePower_polarComplexVoltage
    [Fintype PVIdx] [Fintype PQIdx] [Fintype E] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : Optimization.ACPowerFlow.ACNetwork (PVIdx ⊕ PQIdx) E)
    (v theta : PVIdx ⊕ PQIdx → ℝ) (b : PVIdx ⊕ PQIdx) :
    Optimization.ACPowerFlow.nodalOutActivePower net (polarComplexVoltage v theta) b =
      polarActiveInj (nodalConductance net) (nodalSusceptance net) v theta b := by
  rw [Optimization.ACPowerFlow.nodalOutActivePower_apply,
    nodalOutComplexPower_eq_sum_nodalAdmittance, Complex.re_sum, polarActiveInj_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simpa only [polarComplexVoltage_def, nodalConductance_apply, nodalSusceptance_apply] using
    congrArg Complex.re (polarComplexVoltage_mul_star_admittance (nodalAdmittance net b m)
      (v b) (v m) (theta b) (theta m))

/-- **Exact reactive power identity**: outgoing reactive power in
`Optimization.ACPowerFlow.ACNetwork` at `polarComplexVoltage v theta` equals
`polarReactiveInj (nodalConductance net) (nodalSusceptance net)`. -/
theorem nodalOutReactivePower_polarComplexVoltage
    [Fintype PVIdx] [Fintype PQIdx] [Fintype E] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : Optimization.ACPowerFlow.ACNetwork (PVIdx ⊕ PQIdx) E)
    (v theta : PVIdx ⊕ PQIdx → ℝ) (b : PVIdx ⊕ PQIdx) :
    Optimization.ACPowerFlow.nodalOutReactivePower net (polarComplexVoltage v theta) b =
      polarReactiveInj (nodalConductance net) (nodalSusceptance net) v theta b := by
  rw [Optimization.ACPowerFlow.nodalOutReactivePower_apply,
    nodalOutComplexPower_eq_sum_nodalAdmittance, Complex.im_sum, polarReactiveInj_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simpa only [polarComplexVoltage_def, nodalConductance_apply, nodalSusceptance_apply] using
    congrArg Complex.im (polarComplexVoltage_mul_star_admittance (nodalAdmittance net b m)
      (v b) (v m) (theta b) (theta m))

/-- **Exact AC power-balance equivalence**: complex power balance
`Optimization.ACPowerFlow.IsPowerBalance net (polarComplexVoltage v theta) sInj` holds iff polar
active and reactive power injections match `(sInj b).re` and `(sInj b).im` at every bus `b`. -/
theorem isPowerBalance_polarComplexVoltage_iff
    [Fintype PVIdx] [Fintype PQIdx] [Fintype E] [DecidableEq PVIdx] [DecidableEq PQIdx]
    (net : Optimization.ACPowerFlow.ACNetwork (PVIdx ⊕ PQIdx) E)
    (v theta : PVIdx ⊕ PQIdx → ℝ) (sInj : PVIdx ⊕ PQIdx → ℂ) :
    Optimization.ACPowerFlow.IsPowerBalance net (polarComplexVoltage v theta) sInj ↔
      (∀ b,
        polarActiveInj (nodalConductance net) (nodalSusceptance net) v theta b = (sInj b).re ∧
        polarReactiveInj (nodalConductance net) (nodalSusceptance net) v theta b =
          (sInj b).im) := by
  rw [Optimization.ACPowerFlow.isPowerBalance_iff]
  refine forall_congr' fun b ↦ ?_
  rw [Complex.ext_iff, ← Optimization.ACPowerFlow.nodalOutActivePower_apply,
    ← Optimization.ACPowerFlow.nodalOutReactivePower_apply,
    nodalOutActivePower_polarComplexVoltage, nodalOutReactivePower_polarComplexVoltage]

/-- **Bridge between `SCOPF.ACNetwork.IsPolarBaseFeasible` and
`Optimization.ACPowerFlow.IsPowerBalance`**: when `scopfNet`'s base-case conductance and
susceptance matrices equal `nodalConductance apfNet` and `nodalSusceptance apfNet`, base-case polar
feasibility is equivalent to complex nodal power balance on `apfNet` plus operational bounds. -/
theorem isPolarBaseFeasible_iff_isPowerBalance
    {GIdx LineIdx KIdx : Type*} [Fintype PVIdx] [Fintype PQIdx] [Fintype GIdx] [Fintype E]
    [DecidableEq PVIdx] [DecidableEq PQIdx]
    (scopfNet : ACNetwork PVIdx PQIdx GIdx LineIdx KIdx)
    (apfNet : Optimization.ACPowerFlow.ACNetwork (PVIdx ⊕ PQIdx) E)
    (hG : scopfNet.baseCond = nodalConductance apfNet)
    (hB : scopfNet.baseSusc = nodalSusceptance apfNet)
    (x₀ : BaseState PVIdx PQIdx GIdx) (u₀ : BaseControl GIdx PVIdx) :
    scopfNet.IsPolarBaseFeasible x₀ u₀ ↔
      Optimization.ACPowerFlow.IsPowerBalance apfNet
        (polarComplexVoltage (busVoltage u₀.vPV x₀.vPQ) x₀.theta)
        (fun b ↦ ⟨scopfNet.busGenP u₀.pGen b - scopfNet.pLoad b,
          scopfNet.busGenQ x₀.qGen b - scopfNet.qLoad b⟩) ∧
      (∀ g, scopfNet.pMin g ≤ u₀.pGen g ∧ u₀.pGen g ≤ scopfNet.pMax g) ∧
      (∀ g, scopfNet.qMin g ≤ x₀.qGen g ∧ x₀.qGen g ≤ scopfNet.qMax g) ∧
      (∀ b, scopfNet.vMin b ≤ busVoltage u₀.vPV x₀.vPQ b ∧
        busVoltage u₀.vPV x₀.vPQ b ≤ scopfNet.vMax b) ∧
      (∀ ℓ, scopfNet.baseLineFlow x₀ u₀ ℓ ≤ 0) := by
  rw [IsPolarBaseFeasible, isPowerBalance_polarComplexVoltage_iff, hG, hB]
  constructor
  · rintro ⟨hp, hq, h1, h2, h3, h4⟩
    exact ⟨fun b ↦ ⟨sub_eq_zero.mp (hp b) |>.symm, sub_eq_zero.mp (hq b) |>.symm⟩, h1, h2, h3, h4⟩
  · rintro ⟨hbal, h1, h2, h3, h4⟩
    exact ⟨fun b ↦ sub_eq_zero.mpr (hbal b).1.symm, fun b ↦ sub_eq_zero.mpr (hbal b).2.symm,
      h1, h2, h3, h4⟩

end ACPowerFlowBridge

end ACNetwork

end SCOPF

end Papers.arxiv_2510_13333
