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

public import Papers.arxiv_2505_02485.SubproblemGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pricing Subproblem Resources, Constraints, and Path-to-Shift Equivalence

This module formalizes the 11-dimensional label-setting resource extension functions of
`arXiv:2505.02485v1`, the additive non-work reduced-cost invariant `labelBeta`, per-node and
terminal label constraints, exact path-to-shift feasibility and reduced-cost equivalence on both the
base and 3-hour-extended RCSPP networks, and a genuine-instance shift-level counterexample for the
compiled Equation (15) driving-block reset formula under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_02485.RCSPPLabel`, `initLabel`, `IsWellFormedLabel`, `labelBeta`,
  `extendLabel`, `extendLabelLiteral`, `extendExtLabel`, `labelBeta_extendLabel`,
  `extendLabel_preserves_wellFormed`: 11-resource + reduced-cost label state, additive non-work
  cost invariant `cost' - 2 * w`, and resource extension functions.
* `Papers.arxiv_2505_02485.IsNodeValidLabel`, `IsTargetValidLabel`, `pathTargetLabel`,
  `AcceptsShiftPath`, `pathTargetLabel_restFlags_iff`, `pathTargetLabel_eq_shift_and_accepts_iff`,
  `extRCSPP_shift_equivalence`: Label feasibility constraints and exact equivalence with
  `IsFeasibleShift` and `shiftReducedCost`.
* `Papers.arxiv_2505_02485.eq15_literal_accepts_infeasible_shift`: Genuine-instance shift-level
  counterexample to compiled Equation (15) (`dc_y = 0` on driving-block reset).

## Source correspondence

* Section 4.2.2 (`Resources`), Equations (12)–(25) (`\label{eq:dy}`–`\label{eq:cost}`):
  `RCSPPLabel`, `initLabel`, `extendLabel`, `extendLabelLiteral`, `extendExtLabel`,
  `labelBeta_extendLabel`.
* Section 4.2.3 (`Constraints`): `IsNodeValidLabel`, `IsTargetValidLabel`,
  `pathTargetLabel_eq_shift_and_accepts_iff`, `extRCSPP_shift_equivalence`.

## Formalization Notes

* Section 4.2.2, Equation (15) (`\label{eq:dcy}`, `main_arxiv.tex` lines 561–564): Setting
  `dc_y = 0` on driving-block reset omits `drive_j` (`eq15_literal_accepts_infeasible_shift`);
  `extendLabel` resets `dc_y` to `drive_j`.
-/

@[expose] public section

namespace Papers.arxiv_2505_02485

/-! ### 1. 11-Resource Label State, Additive Beta Invariant, and Resource Extension -/

/-- Label state tracking the 11 resources `(d, s, dc, b15, b20, w, r, b30, u, bc30)` together with
pre-minimum-paid-work reduced cost `cost'` and terminal reduced cost `cost`. -/
@[ext] structure RCSPPLabel where
  /-- Cumulative bus-driving duration `d_x`. -/
  d : ℝ
  /-- Cumulative shift span `s_x`. -/
  s : ℝ
  /-- Driving duration `dc_x` in the current continuous driving block. -/
  dc : ℝ
  /-- Count `b15_x` of breaks `≥ 15` minutes in the current driving block. -/
  b15 : ℕ
  /-- Count `b20_x` of breaks `≥ 20` minutes in the current driving block. -/
  b20 : ℕ
  /-- Working duration `w_x` assuming all tracked `u_x` is unpaid. -/
  w : ℝ
  /-- Capped cumulative rest duration `r_x ≤ 45`. -/
  r : ℝ
  /-- Indicator `b30_x` of at least one rest break `≥ 30` minutes. -/
  b30 : Bool
  /-- Capped cumulative 2-hour-interior unpaid rest `u_x`. -/
  u : ℝ
  /-- Indicator `bc30_x` of at least one 3-hour-centered rest break `≥ 30` minutes. -/
  bc30 : Bool
  /-- Pre-minimum-paid-work reduced cost `cost'_x`. -/
  cost' : ℝ
  /-- Full reduced cost `cost_x = cost'_x + 2 * max (W_min - w_x, 0)`. -/
  cost : ℝ

/-- Initial label at `source` representing an empty prefix path with zero resource consumption. -/
def initLabel : RCSPPLabel := ⟨0, 0, 0, 0, 0, 0, 0, false, 0, false, 0, 2 * minPaidWork⟩

@[simp] theorem initLabel_d : initLabel.d = 0 := rfl
@[simp] theorem initLabel_s : initLabel.s = 0 := rfl
@[simp] theorem initLabel_dc : initLabel.dc = 0 := rfl
@[simp] theorem initLabel_b15 : initLabel.b15 = 0 := rfl
@[simp] theorem initLabel_b20 : initLabel.b20 = 0 := rfl
@[simp] theorem initLabel_w : initLabel.w = 0 := rfl
@[simp] theorem initLabel_r : initLabel.r = 0 := rfl
@[simp] theorem initLabel_b30 : initLabel.b30 = false := rfl
@[simp] theorem initLabel_u : initLabel.u = 0 := rfl
@[simp] theorem initLabel_bc30 : initLabel.bc30 = false := rfl
@[simp] theorem initLabel_cost' : initLabel.cost' = 0 := rfl
@[simp] theorem initLabel_cost : initLabel.cost = 2 * minPaidWork := rfl

/-- Well-formedness invariant on labels propagated under unpaid-rest cap `cap`: the soft-minimum
paid-work relation `x.cost = x.cost' + 2 * max (minPaidWork - x.w) 0` holds and `0 ≤ x.u ≤ cap`. -/
def IsWellFormedLabel (cap : ℝ) (x : RCSPPLabel) : Prop :=
  x.cost = x.cost' + 2 * max (minPaidWork - x.w) 0 ∧ 0 ≤ x.u ∧ x.u ≤ cap

theorem isWellFormedLabel_def (cap : ℝ) (x : RCSPPLabel) :
    IsWellFormedLabel cap x ↔
      x.cost = x.cost' + 2 * max (minPaidWork - x.w) 0 ∧ 0 ≤ x.u ∧ x.u ≤ cap := Iff.rfl

theorem isWellFormedLabel_initLabel {cap : ℝ} (hcap : 0 ≤ cap) :
    IsWellFormedLabel cap initLabel := by
  refine ⟨?_, le_rfl, hcap⟩
  change 2 * (390 : ℝ) = 0 + 2 * max (390 - 0) 0; norm_num

/-- Non-work reduced-cost component `x.cost' - 2 * x.w`, which evolves purely additively along
pricing arcs independently of unpaid-rest deductions. -/
def labelBeta (x : RCSPPLabel) : ℝ := x.cost' - 2 * x.w

theorem labelBeta_def (x : RCSPPLabel) : labelBeta x = x.cost' - 2 * x.w := rfl

@[simp] theorem labelBeta_initLabel : labelBeta initLabel = 0 := by
  simp [labelBeta]

/-- For any label satisfying `x.cost = x.cost' + 2 * max (minPaidWork - x.w) 0`, full reduced cost
equals `labelBeta x + 2 * max x.w minPaidWork`. -/
theorem cost_eq_labelBeta_add_two_max {x : RCSPPLabel}
    (hc : x.cost = x.cost' + 2 * max (minPaidWork - x.w) 0) :
    x.cost = labelBeta x + 2 * max x.w minPaidWork := by
  rw [hc, labelBeta_def]
  rcases le_total (minPaidWork - x.w) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- Parameterized resource extension core (`literalEq15 = false` resets `dc` to `nodeDrive`). -/
noncomputable def extendLabelCore (literalEq15 : Bool) (I : BDSPInstance) (cap : ℝ)
    (dual : I.legs → ℝ) (shiftRefEnd : Option ℝ) (uNode vNode : RCSPPNode I)
    (x : RCSPPLabel) : RCSPPLabel := by
  classical
  let (dc', b15', b20') : ℝ × ℕ × ℕ := match uNode, vNode with
    | .leg l₁, .leg l₂ =>
        let g := legGap l₁.1 l₂.1
        if resetsDriveBlock g x.b15 x.b20 then (if literalEq15 then 0 else l₂.1.duration, 0, 0)
        else (x.dc + l₂.1.duration, stepB15 g x.b15, stepB20 g x.b20)
    | _, _ => (x.dc + nodeDrive I vNode, x.b15, x.b20)
  let r_ij := arcRest I uNode vNode
  let (u', bc30') : ℝ × Bool := match uNode, vNode with
    | .leg l₁, .leg _ =>
        (min (x.u + unpaidStep (optWindowTrimmedRest 120 x.s l₁.1.endTime r_ij shiftRefEnd)) cap,
          x.bc30 || decide (30 ≤ optWindowTrimmedRest 180 x.s l₁.1.endTime r_ij shiftRefEnd))
    | _, _ => (min x.u cap, x.bc30)
  let w' := x.w + x.u - u' + arcRemain I uNode vNode + arcRide I uNode vNode + nodeLength I vNode
  let c' :=
    x.cost' + 2 * (x.u - u') + arcCost I uNode vNode + nodeCost I vNode - nodeDual dual vNode
  exact ⟨x.d + nodeDrive I vNode, x.s + arcLength I uNode vNode + nodeLength I vNode,
    dc', b15', b20', w', min (x.r + r_ij) 45, x.b30 || decide (30 ≤ r_ij), u', bc30', c',
    c' + 2 * max (minPaidWork - w') 0⟩

/-- Repaired resource extension function (`dc = drive_j` whenever `rd_y` resets the block). -/
noncomputable def extendLabel (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (shiftRefEnd : Option ℝ) (uNode vNode : RCSPPNode I) (x : RCSPPLabel) : RCSPPLabel :=
  extendLabelCore false I cap dual shiftRefEnd uNode vNode x

theorem extendLabel_def (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (shiftRefEnd : Option ℝ) (uNode vNode : RCSPPNode I) (x : RCSPPLabel) :
    extendLabel I cap dual shiftRefEnd uNode vNode x =
      extendLabelCore false I cap dual shiftRefEnd uNode vNode x := rfl

/-- Literal resource extension function setting `dc = 0` upon driving-block reset. -/
noncomputable def extendLabelLiteral (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (shiftRefEnd : Option ℝ) (uNode vNode : RCSPPNode I) (x : RCSPPLabel) : RCSPPLabel :=
  extendLabelCore true I cap dual shiftRefEnd uNode vNode x

theorem extendLabelLiteral_def (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (shiftRefEnd : Option ℝ) (uNode vNode : RCSPPNode I) (x : RCSPPLabel) :
    extendLabelLiteral I cap dual shiftRefEnd uNode vNode x =
      extendLabelCore true I cap dual shiftRefEnd uNode vNode x := rfl

/-- Resource extension on the shift-end-extended RCSPP graph. -/
noncomputable def extendExtLabel (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (uExt vExt : ExtRCSPPNode I) (x : RCSPPLabel) : RCSPPLabel :=
  extendLabel I cap dual (extNodeRefEnd vExt) (extNodeProj uExt) (extNodeProj vExt) x

theorem extendExtLabel_def (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (uExt vExt : ExtRCSPPNode I) (x : RCSPPLabel) :
    extendExtLabel I cap dual uExt vExt x =
      extendLabel I cap dual (extNodeRefEnd vExt) (extNodeProj uExt) (extNodeProj vExt) x := rfl

/-- Explicit reduction of `extendLabel` along an initial `.source → .leg l` arc. -/
theorem extendLabel_source_leg (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (ref : Option ℝ) (l : I.legs) (x : RCSPPLabel) :
    extendLabel I cap dual ref .source (.leg l) x =
      let u' := min x.u cap
      let w' := x.w + x.u - u' + I.startWork l.1.startPos + l.1.duration
      let c' := x.cost' + 2 * (x.u - u') + 3 * I.startWork l.1.startPos +
        3 * l.1.duration - dual l
      ⟨x.d + l.1.duration, x.s + I.startWork l.1.startPos + l.1.duration,
        x.dc + l.1.duration, x.b15, x.b20, w', min x.r 45, x.b30, u', x.bc30,
        c', c' + 2 * max (minPaidWork - w') 0⟩ := by
  classical
  dsimp only [extendLabel, extendLabelCore]
  simp only [arcLength_source_leg, arcRemain_source_leg, arcRide_source_leg, arcRest_source_leg,
    nodeDrive_leg, nodeLength_leg, nodeCost_leg, nodeDual_leg, arcCost_source_leg]
  ext <;> simp; norm_num

/-- Explicit reduction of `extendLabel` along a terminal `.leg l → .target` arc. -/
theorem extendLabel_leg_target (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (ref : Option ℝ) (l : I.legs) (x : RCSPPLabel) :
    extendLabel I cap dual ref (.leg l) .target x =
      let u' := min x.u cap
      let w' := x.w + x.u - u' + I.endWork l.1.endPos
      let c' := x.cost' + 2 * (x.u - u') + 3 * I.endWork l.1.endPos
      ⟨x.d, x.s + I.endWork l.1.endPos, x.dc, x.b15, x.b20, w', min x.r 45, x.b30,
        u', x.bc30, c', c' + 2 * max (minPaidWork - w') 0⟩ := by
  classical
  dsimp only [extendLabel, extendLabelCore]
  simp only [arcLength_leg_target, arcRemain_leg_target, arcRide_leg_target, arcRest_leg_target,
    nodeDrive_target, nodeLength_target, nodeCost_target, nodeDual_target, arcCost_leg_target]
  ext <;> simp; norm_num

/-- Explicit reduction of `extendLabel` along an inter-leg `.leg l₁ → .leg l₂` arc. -/
theorem extendLabel_leg_leg (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (ref : Option ℝ) (l₁ l₂ : I.legs) (x : RCSPPLabel) :
    extendLabel I cap dual ref (.leg l₁) (.leg l₂) x =
      by classical exact
        let g := legGap l₁.1 l₂.1
        let r_ij := legRest I l₁.1 l₂.1
        let dc' := if resetsDriveBlock g x.b15 x.b20 then l₂.1.duration else x.dc + l₂.1.duration
        let b15' := if resetsDriveBlock g x.b15 x.b20 then 0 else stepB15 g x.b15
        let b20' := if resetsDriveBlock g x.b15 x.b20 then 0 else stepB20 g x.b20
        let u' := min (x.u + unpaidStep (optWindowTrimmedRest 120 x.s l₁.1.endTime r_ij ref)) cap
        let bc30' := x.bc30 || decide (30 ≤ optWindowTrimmedRest 180 x.s l₁.1.endTime r_ij ref)
        let w' := x.w + x.u - u' + legRemain I l₁.1 l₂.1 +
          legPassiveRide I l₁.1 l₂.1 + l₂.1.duration
        let c' := x.cost' + 2 * (x.u - u') + arcCost I (.leg l₁) (.leg l₂) +
          3 * l₂.1.duration - dual l₂
        ⟨x.d + l₂.1.duration, x.s + g + l₂.1.duration, dc', b15', b20', w',
          min (x.r + r_ij) 45, x.b30 || decide (30 ≤ r_ij), u', bc30', c',
          c' + 2 * max (minPaidWork - w') 0⟩ := by
  classical
  dsimp only [extendLabel, extendLabelCore]
  simp only [arcLength_leg_leg, arcRemain_leg_leg, arcRide_leg_leg, arcRest_leg_leg, nodeDrive_leg,
    nodeLength_leg, nodeCost_leg, nodeDual_leg]
  by_cases hrd : resetsDriveBlock (legGap l₁.1 l₂.1) x.b15 x.b20 <;>
    simp only [hrd, ↓reduceIte] <;> rfl

/-- Purely additive arc-level step of `labelBeta` under `extendLabel`: the unpaid-rest delta
`x.u - u'` cancels identically between `cost'` and `2 * w`. -/
theorem labelBeta_extendLabel (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (ref : Option ℝ) (uNode vNode : RCSPPNode I) (x : RCSPPLabel) :
    labelBeta (extendLabel I cap dual ref uNode vNode x) =
      labelBeta x + arcCost I uNode vNode + nodeCost I vNode - nodeDual dual vNode -
        2 * (arcRemain I uNode vNode + arcRide I uNode vNode + nodeLength I vNode) := by
  classical
  dsimp only [labelBeta, extendLabel, extendLabelCore]
  ring

private theorem unpaidStep_nonneg (r : ℝ) : 0 ≤ unpaidStep r := by
  classical
  change 0 ≤ if 15 ≤ r then r else 0; split_ifs with h <;> linarith

/-- `extendLabel` preserves `IsWellFormedLabel cap` along any node pair whenever `0 ≤ cap`. -/
theorem extendLabel_preserves_wellFormed {I : BDSPInstance} {cap : ℝ} (hcap : 0 ≤ cap)
    (dual : I.legs → ℝ) (ref : Option ℝ) (uNode vNode : RCSPPNode I) {x : RCSPPLabel}
    (hx : IsWellFormedLabel cap x) :
    IsWellFormedLabel cap (extendLabel I cap dual ref uNode vNode x) := by
  classical
  refine ⟨rfl, ?_, ?_⟩
  · rcases uNode with _ | l₁ | _ <;> rcases vNode with _ | l₂ | _
    on_goal 5 => exact le_min (add_nonneg hx.2.1 (unpaidStep_nonneg _)) hcap
    all_goals exact le_min hx.2.1 hcap
  · rcases uNode with _ | l₁ | _ <;> rcases vNode with _ | l₂ | _
    all_goals exact min_le_right _ _

/-- Upper bound `unpaidStep (optWindowTrimmedRest ...) ≤ legRest` for any window and reference. -/
theorem unpaidStep_optWindowTrimmedRest_le_legRest {I : BDSPInstance} {l₁ l₂ : BusLeg}
    (w s_x end_i : ℝ) (ref : Option ℝ) :
    unpaidStep (optWindowTrimmedRest w s_x end_i (legRest I l₁ l₂) ref) ≤ legRest I l₁ l₂ := by
  classical
  have hle : optWindowTrimmedRest w s_x end_i (legRest I l₁ l₂) ref ≤ legRest I l₁ l₂ := by
    cases ref with
    | none => rw [optWindowTrimmedRest_none]; linarith [le_max_right (w - s_x) 0]
    | some E =>
        rw [optWindowTrimmedRest_some, windowTrimmedRest_def]
        linarith [le_max_right (w - s_x) 0, le_max_right (end_i + legRest I l₁ l₂ - (E - w)) 0]
  change (if 15 ≤ _ then _ else 0) ≤ _; split_ifs
  · exact hle
  · exact legRest_nonneg I l₁ l₂

/-- Upper bound `legRest ≤ legRemain` along any chained leg transition. -/
theorem legRest_le_legRemain_of_chain {I : BDSPInstance} {l₁ l₂ : BusLeg}
    (hc : CanChainLegs I l₁ l₂) : legRest I l₁ l₂ ≤ legRemain I l₁ l₂ := by
  classical
  rw [legRest_def]; split_ifs
  · exact le_rfl
  · exact legRemain_nonneg hc

/-- Along any valid arc of the RCSPP network (with `x.u ≤ cap`), `extendLabel` preserves `d, s, w`
monotonicity. -/
theorem extendLabel_monotone_dsw {I : BDSPInstance} {cap : ℝ} {dual : I.legs → ℝ}
    {ref : Option ℝ} {uNode vNode : RCSPPNode I} {x : RCSPPLabel}
    (harc : hasRCSPPArc I uNode vNode) (hu_cap : x.u ≤ cap) :
    let y := extendLabel I cap dual ref uNode vNode x
    x.d ≤ y.d ∧ x.s ≤ y.s ∧ x.w ≤ y.w := by
  classical
  rcases uNode with _ | l₁ | _ <;> rcases vNode with _ | l₂ | _ <;> try exact False.elim harc
  · dsimp only [extendLabel, extendLabelCore]
    simp only [nodeDrive_leg, nodeLength_leg, arcLength_source_leg, arcRemain_source_leg,
      arcRide_source_leg]
    rw [min_eq_left hu_cap]
    have hsw := I.startWork_nonneg _ (I.startPos_mem l₂.1 l₂.2)
    have hd := I.duration_pos l₂.2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [hasRCSPPArc_leg_leg] at harc
    have hgap : 0 ≤ legGap l₁.1 l₂.1 := sub_nonneg.mpr ((canChainLegs_def I l₁.1 l₂.1).mp harc).1
    have hd := I.duration_pos l₂.2
    have hride := legPassiveRide_nonneg I l₁.2 l₂.2
    have hst := (unpaidStep_optWindowTrimmedRest_le_legRest 120 x.s l₁.1.endTime ref).trans
      (legRest_le_legRemain_of_chain harc)
    have hmin := min_le_left (x.u + unpaidStep
      (optWindowTrimmedRest 120 x.s l₁.1.endTime (legRest I l₁.1 l₂.1) ref)) cap
    dsimp only [extendLabel, extendLabelCore]
    simp only [nodeDrive_leg, nodeLength_leg, arcLength_leg_leg, arcRemain_leg_leg,
      arcRide_leg_leg, arcRest_leg_leg]
    exact ⟨by linarith, by linarith, by linarith⟩
  · dsimp only [extendLabel, extendLabelCore]
    simp only [nodeDrive_target, nodeLength_target, arcLength_leg_target, arcRemain_leg_target,
      arcRide_leg_target]
    rw [min_eq_left hu_cap]
    have hew := I.endWork_nonneg _ (I.endPos_mem l₁.1 l₁.2)
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 2. Per-Node & Target Constraints, Walk Propagation, and Path-to-Shift Equivalence -/

/-- Per-node resource feasibility constraints required of every intermediate and target label. -/
def IsNodeValidLabel (x : RCSPPLabel) : Prop :=
  x.d ≤ maxDrive ∧ x.s ≤ maxSpan ∧ x.dc ≤ maxDriveBlock ∧ x.w ≤ maxWork ∧
    (restThreshold1 ≤ x.w → 15 ≤ x.r)

theorem isNodeValidLabel_def (x : RCSPPLabel) :
    IsNodeValidLabel x ↔
      x.d ≤ maxDrive ∧ x.s ≤ maxSpan ∧ x.dc ≤ maxDriveBlock ∧ x.w ≤ maxWork ∧
        (restThreshold1 ≤ x.w → 15 ≤ x.r) := Iff.rfl

/-- Complete resource feasibility constraints required of a label arriving at `target`. -/
def IsTargetValidLabel (x : RCSPPLabel) : Prop :=
  IsNodeValidLabel x ∧ (restThreshold2 < x.w → 45 ≤ x.r) ∧ (restThreshold1 ≤ x.w → x.b30 = true)

theorem isTargetValidLabel_def (x : RCSPPLabel) :
    IsTargetValidLabel x ↔
      IsNodeValidLabel x ∧ (restThreshold2 < x.w → 45 ≤ x.r) ∧
        (restThreshold1 ≤ x.w → x.b30 = true) := Iff.rfl

@[simp] theorem isNodeValidLabel_initLabel : IsNodeValidLabel initLabel := by
  change 0 ≤ (540 : ℝ) ∧ 0 ≤ (840 : ℝ) ∧ 0 ≤ (240 : ℝ) ∧ 0 ≤ (600 : ℝ) ∧
    ((360 : ℝ) ≤ 0 → (15 : ℝ) ≤ 0)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun h => by linarith⟩

/-- Forward propagation of a label `x` from start node `u` along target nodes `vs`. -/
def propagateWalk {Node : Type*} (step : Node → Node → RCSPPLabel → RCSPPLabel) :
    Node → List Node → RCSPPLabel → RCSPPLabel
  | _, [], x => x
  | u, v :: vs, x => propagateWalk step v vs (step u v x)

@[simp] theorem propagateWalk_nil {Node : Type*} (step : Node → Node → RCSPPLabel → RCSPPLabel)
    (u : Node) (x : RCSPPLabel) : propagateWalk step u [] x = x := rfl

@[simp] theorem propagateWalk_cons {Node : Type*} (step : Node → Node → RCSPPLabel → RCSPPLabel)
    (u v : Node) (vs : List Node) (x : RCSPPLabel) :
    propagateWalk step u (v :: vs) x = propagateWalk step v vs (step u v x) := rfl

/-- Conjunction of `IsNodeValidLabel` at every node visited along `u :: vs`. -/
def AllLabelsNodeValid {Node : Type*} (step : Node → Node → RCSPPLabel → RCSPPLabel) :
    Node → List Node → RCSPPLabel → Prop
  | _, [], x => IsNodeValidLabel x
  | u, v :: vs, x => IsNodeValidLabel x ∧ AllLabelsNodeValid step v vs (step u v x)

@[simp] theorem allLabelsNodeValid_nil {Node : Type*}
    (step : Node → Node → RCSPPLabel → RCSPPLabel) (u : Node) (x : RCSPPLabel) :
    AllLabelsNodeValid step u [] x ↔ IsNodeValidLabel x := Iff.rfl

@[simp] theorem allLabelsNodeValid_cons {Node : Type*}
    (step : Node → Node → RCSPPLabel → RCSPPLabel) (u v : Node) (vs : List Node) (x : RCSPPLabel) :
    AllLabelsNodeValid step u (v :: vs) x ↔
      IsNodeValidLabel x ∧ AllLabelsNodeValid step v vs (step u v x) := Iff.rfl

/-- Terminal label at `target` obtained along `source → legs → target`. -/
def pathTargetLabel {I : BDSPInstance} (step : RCSPPNode I → RCSPPNode I → RCSPPLabel → RCSPPLabel)
    (legs : List I.legs) : RCSPPLabel :=
  propagateWalk step .source (legs.map RCSPPNode.leg ++ [RCSPPNode.target]) initLabel

theorem pathTargetLabel_def {I : BDSPInstance}
    (step : RCSPPNode I → RCSPPNode I → RCSPPLabel → RCSPPLabel) (legs : List I.legs) :
    pathTargetLabel step legs =
      propagateWalk step .source (legs.map RCSPPNode.leg ++ [RCSPPNode.target]) initLabel := rfl

/-- Predicate that propagating `initLabel` along `source → legs → target` is node/target-valid. -/
def AcceptsShiftPath {I : BDSPInstance}
    (step : RCSPPNode I → RCSPPNode I → RCSPPLabel → RCSPPLabel) (legs : List I.legs) : Prop :=
  let nodes := legs.map RCSPPNode.leg ++ [RCSPPNode.target]
  AllLabelsNodeValid step .source nodes initLabel ∧
    IsTargetValidLabel (propagateWalk step .source nodes initLabel)

theorem acceptsShiftPath_def {I : BDSPInstance}
    (step : RCSPPNode I → RCSPPNode I → RCSPPLabel → RCSPPLabel) (legs : List I.legs) :
    AcceptsShiftPath step legs ↔
      AllLabelsNodeValid step .source (legs.map RCSPPNode.leg ++ [RCSPPNode.target]) initLabel ∧
        IsTargetValidLabel (pathTargetLabel step legs) := Iff.rfl

private theorem min_add_cap_of_nonneg {a b cap : ℝ} (hb : 0 ≤ b) :
    min (min a cap + b) cap = min (a + b) cap := by
  rcases le_total a cap with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, min_eq_right (by linarith), min_eq_right (by linarith)]

/-- Nonnegativity of `unpaidCap I s`. -/
theorem unpaidCap_nonneg (I : BDSPInstance) (s : Finset I.legs) : 0 ≤ unpaidCap I s := by
  classical
  change 0 ≤ if ¬ hasRest30 I s then (0 : ℝ) else if hasCenteredRest30 I s then 90 else 60
  split_ifs <;> norm_num

/-- `unpaidCap I s = 0` whenever `¬ hasRest30 I s`. -/
theorem unpaidCap_eq_zero_of_not_hasRest30 {I : BDSPInstance} {s : Finset I.legs}
    (h : ¬ hasRest30 I s) : unpaidCap I s = 0 := by
  classical
  change (if ¬ hasRest30 I s then (0 : ℝ) else _) = 0
  exact ite_eq_left h

/-- `unpaidCap I s = 60` whenever `hasRest30 I s ∧ ¬ hasCenteredRest30 I s`. -/
theorem unpaidCap_eq_sixty_of_uncentered {I : BDSPInstance} {s : Finset I.legs}
    (h30 : hasRest30 I s) (hnc : ¬ hasCenteredRest30 I s) : unpaidCap I s = 60 := by
  classical
  change (if ¬ hasRest30 I s then (0 : ℝ) else if hasCenteredRest30 I s then 90 else 60) = 60
  simp [h30, hnc]

/-- `unpaidCap I s = 90` whenever `hasRest30 I s ∧ hasCenteredRest30 I s`. -/
theorem unpaidCap_eq_ninety_of_centered {I : BDSPInstance} {s : Finset I.legs}
    (h30 : hasRest30 I s) (hc : hasCenteredRest30 I s) : unpaidCap I s = 90 := by
  classical
  change (if ¬ hasRest30 I s then (0 : ℝ) else if hasCenteredRest30 I s then 90 else 60) = 90
  simp [h30, hc]

/-- Propagating `extendExtLabel` along `liftPathToExt` matches `extendLabel` on the base graph. -/
theorem propagate_liftPathToExt_eq {I : BDSPInstance} (cap : ℝ) (dual : I.legs → ℝ)
    {legs : List I.legs} (hp : IsRCSPPShiftPath I legs) :
    let j := legs.getLast hp.1
    let extNodes := legs.map (liftLegNode I j) ++ [ExtRCSPPNode.target]
    let baseNodes := legs.map RCSPPNode.leg ++ [RCSPPNode.target]
    let baseStep := extendLabel I cap dual (some j.1.endTime)
    propagateWalk (extendExtLabel I cap dual) .source extNodes initLabel =
      propagateWalk baseStep .source baseNodes initLabel ∧
    (AllLabelsNodeValid (extendExtLabel I cap dual) .source extNodes initLabel ↔
      AllLabelsNodeValid baseStep .source baseNodes initLabel) := by
  classical
  intro j
  have hstep_leg : ∀ (i k : I.legs) (hik : CanChainLegs I i.1 k.1) (hkj : ReachesLeg I k j)
      (x : RCSPPLabel),
      extendExtLabel I cap dual (liftLegNode I j i) (liftLegNode I j k) x =
        extendLabel I cap dual (some j.1.endTime) (.leg i) (.leg k) x := by
    intro i k hik hkj x
    have h120 : optWindowTrimmedRest 120 x.s i.1.endTime (arcRest I (.leg i) (.leg k))
        (extNodeRefEnd (liftLegNode I j k)) =
      optWindowTrimmedRest 120 x.s i.1.endTime
        (arcRest I (.leg i) (.leg k)) (some j.1.endTime) := by
      rw [arcRest_leg_leg, optWindowTrimmedRest_some]
      exact extWindowRest_eq_exact hik hkj (by norm_num) x.s
    have h180 : optWindowTrimmedRest 180 x.s i.1.endTime (arcRest I (.leg i) (.leg k))
        (extNodeRefEnd (liftLegNode I j k)) =
      optWindowTrimmedRest 180 x.s i.1.endTime
        (arcRest I (.leg i) (.leg k)) (some j.1.endTime) := by
      rw [arcRest_leg_leg, optWindowTrimmedRest_some]
      exact extWindowRest_eq_exact hik hkj le_rfl x.s
    rw [extendExtLabel_def, extNodeProj_liftLegNode, extNodeProj_liftLegNode]
    dsimp only [extendLabel, extendLabelCore]
    rw [h120, h180]
  have htail : ∀ (cur : I.legs) (rest : List I.legs)
      (hc : (cur :: rest).IsChain (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1))
      (hlast : (cur :: rest).getLast (List.cons_ne_nil _ _) = j) (x : RCSPPLabel),
      propagateWalk (extendExtLabel I cap dual) (liftLegNode I j cur)
          (rest.map (liftLegNode I j) ++ [ExtRCSPPNode.target]) x =
        propagateWalk (extendLabel I cap dual (some j.1.endTime)) (.leg cur)
          (rest.map RCSPPNode.leg ++ [RCSPPNode.target]) x ∧
      (AllLabelsNodeValid (extendExtLabel I cap dual) (liftLegNode I j cur)
          (rest.map (liftLegNode I j) ++ [ExtRCSPPNode.target]) x ↔
        AllLabelsNodeValid (extendLabel I cap dual (some j.1.endTime)) (.leg cur)
          (rest.map RCSPPNode.leg ++ [RCSPPNode.target]) x) := by
    intro cur rest hc hlast x
    induction rest generalizing cur x with
    | nil =>
        have htarget : extendExtLabel I cap dual (liftLegNode I j cur) .target x =
            extendLabel I cap dual (some j.1.endTime) (.leg cur) .target x := by
          rw [extendExtLabel_def, extNodeProj_liftLegNode, extNodeProj_target, extNodeRefEnd_target]
          rfl
        simp only [List.map_nil, List.nil_append, propagateWalk, AllLabelsNodeValid]
        rw [htarget]; exact ⟨rfl, Iff.rfl⟩
    | cons nxt tail ih =>
        obtain ⟨hcn, hrest⟩ := List.isChain_cons_cons.mp hc
        have hlast' : (nxt :: tail).getLast (List.cons_ne_nil _ _) = j := hlast
        have hst := hstep_leg cur nxt hcn (hlast' ▸ reachesLeg_getLast_of_isChain
          (List.cons_ne_nil nxt tail) hrest nxt List.mem_cons_self) x
        obtain ⟨hp_eq, hv_iff⟩ := ih nxt hrest hlast'
          (extendLabel I cap dual (some j.1.endTime) (.leg cur) (.leg nxt) x)
        simp only [List.map_cons, List.cons_append, propagateWalk, AllLabelsNodeValid, hst]
        exact ⟨hp_eq, and_congr_right fun _ => hv_iff⟩
  have hhp := (isRCSPPShiftPath_def I legs).mp hp
  cases legs with
  | nil => exact absurd rfl hhp.1
  | cons l₀ rest =>
      have hsrc : extendExtLabel I cap dual .source (liftLegNode I j l₀) initLabel =
          extendLabel I cap dual (some j.1.endTime) .source (.leg l₀) initLabel := by
        rw [extendExtLabel_def, extNodeProj_source, extNodeProj_liftLegNode]; rfl
      obtain ⟨hp_eq, hv_iff⟩ := htail l₀ rest hhp.2 rfl
        (extendLabel I cap dual (some j.1.endTime) .source (.leg l₀) initLabel)
      simp only [List.map_cons, List.cons_append, propagateWalk, AllLabelsNodeValid, hsrc]
      exact ⟨hp_eq, and_congr_right fun _ => hv_iff⟩

private theorem xm_dc_le_of_validDriveBlocksAux {I : BDSPInstance} {cap : ℝ} {dual : I.legs → ℝ}
    {ref : Option ℝ} :
    ∀ (cur : I.legs) (tl : List I.legs) (lbl : RCSPPLabel),
      validDriveBlocksAux cur.1 lbl.dc lbl.b15 lbl.b20 (tl.map Subtype.val) →
      (propagateWalk (extendLabel I cap dual ref) (.leg cur) (tl.map RCSPPNode.leg) lbl).dc ≤
        maxDriveBlock
  | _, [], _, h => h
  | cur, nxt :: tail, lbl, ⟨_, hstep⟩ => by
      classical
      let lbl' := extendLabel I cap dual ref (.leg cur) (.leg nxt) lbl
      refine xm_dc_le_of_validDriveBlocksAux nxt tail lbl' ?_
      rcases hstep with ⟨hrd, htl⟩ | ⟨hnrd, htl⟩
      · have heq : lbl'.dc = nxt.1.duration ∧ lbl'.b15 = 0 ∧ lbl'.b20 = 0 := by
          dsimp only [lbl', extendLabel, extendLabelCore]
          rw [ite_eq_left hrd]; exact ⟨rfl, rfl, rfl⟩
        rwa [heq.1, heq.2.1, heq.2.2]
      · have heq : lbl'.dc = lbl.dc + nxt.1.duration ∧
            lbl'.b15 = stepB15 (legGap cur.1 nxt.1) lbl.b15 ∧
            lbl'.b20 = stepB20 (legGap cur.1 nxt.1) lbl.b20 := by
          dsimp only [lbl', extendLabel, extendLabelCore]
          rw [ite_eq_right hnrd]; exact ⟨rfl, rfl, rfl⟩
        rwa [heq.1, heq.2.1, heq.2.2]

private theorem legs_suffix_induction {I : BDSPInstance} (s : Finset I.legs)
    (cap : ℝ) (dual : I.legs → ℝ) :
    ∀ (cur : I.legs) (rest : List I.legs) (x : RCSPPLabel) (U R : ℝ),
      0 ≤ U → 0 ≤ R → x.u = min U cap → x.r = min R 45 →
      x.s = cur.1.endTime - shiftStartTime I s →
      (cur :: rest).IsChain (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1) →
      let step := extendLabel I cap dual (some (shiftLastLegEnd I s))
      let z := propagateWalk step (.leg cur) (rest.map RCSPPNode.leg) x
      let pairs := (cur :: rest).zip rest
      x.d ≤ z.d ∧ x.s ≤ z.s ∧ x.w ≤ z.w ∧
      z.d = x.d + (rest.map (fun l : I.legs => l.1.duration)).sum ∧
      z.s = ((cur :: rest).getLast (List.cons_ne_nil _ _)).1.endTime - shiftStartTime I s ∧
      z.u = min (U + (pairs.map (fun p => unpaidStep (shiftPairTrimmedRest2h I s p))).sum) cap ∧
      z.r = min (R + (pairs.map (fun p => legRest I p.1.1 p.2.1)).sum) 45 ∧
      (z.b30 = true ↔ x.b30 = true ∨ ∃ p ∈ pairs, 30 ≤ legRest I p.1.1 p.2.1) ∧
      (z.bc30 = true ↔ x.bc30 = true ∨ ∃ p ∈ pairs, 30 ≤ shiftPairTrimmedRest3h I s p) ∧
      z.w + z.u = x.w + x.u +
        (pairs.map (fun p => legRemain I p.1.1 p.2.1 + legPassiveRide I p.1.1 p.2.1)).sum +
        (rest.map (fun l : I.legs => l.1.duration)).sum ∧
      z.cost' + 2 * z.u = x.cost' + 2 * x.u +
        (pairs.map (fun p => arcCost I (.leg p.1) (.leg p.2))).sum +
        3 * (rest.map (fun l : I.legs => l.1.duration)).sum - (rest.map dual).sum ∧
      (AllLabelsNodeValid step (.leg cur) (rest.map RCSPPNode.leg) x ↔
        z.d ≤ maxDrive ∧ z.s ≤ maxSpan ∧ z.w ≤ maxWork ∧
          validDriveBlocksAux cur.1 x.dc x.b15 x.b20 (rest.map Subtype.val) ∧
          validPrefixRestAux I s cap cur x.w x.u x.r rest) := by
  intro cur rest
  induction rest generalizing cur with
  | nil =>
      intro x U R _ _ hxu hxr hxs _ step z pairs
      rw [show z = x from rfl, show pairs = [] from rfl]
      simp only [List.map_nil, List.sum_nil, mul_zero, add_zero, sub_zero, List.getLast_singleton,
        List.not_mem_nil, false_and, exists_false, or_false, AllLabelsNodeValid,
        isNodeValidLabel_def]
      exact ⟨le_rfl, le_rfl, le_rfl, trivial, hxs, hxu, hxr, trivial, trivial, trivial, trivial,
        ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h4, h3, h5⟩,
         fun ⟨h1, h2, h4, h3, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩⟩
  | cons nxt tail ih =>
      classical
      intro x U R hU hR hxu hxr hxs hc
      obtain ⟨hcn, hrest⟩ := List.isChain_cons_cons.mp hc
      let step := extendLabel I cap dual (some (shiftLastLegEnd I s))
      let y := step (.leg cur) (.leg nxt) x
      let dU := unpaidStep (shiftPairTrimmedRest2h I s (cur, nxt))
      let dR := legRest I cur.1 nxt.1
      have hdU : 0 ≤ dU := unpaidStep_nonneg _
      have hdR : 0 ≤ dR := legRest_nonneg I cur.1 nxt.1
      have hmono := extendLabel_monotone_dsw (dual := dual) (ref := some (shiftLastLegEnd I s))
        ((hasRCSPPArc_leg_leg I cur nxt).mpr hcn) (hxu ▸ min_le_right U cap)
      have hr2h : optWindowTrimmedRest 120 x.s cur.1.endTime dR (some (shiftLastLegEnd I s)) =
          shiftPairTrimmedRest2h I s (cur, nxt) := by
        rw [optWindowTrimmedRest_some, hxs]; rfl
      have hr3h : optWindowTrimmedRest 180 x.s cur.1.endTime dR (some (shiftLastLegEnd I s)) =
          shiftPairTrimmedRest3h I s (cur, nxt) := by
        rw [optWindowTrimmedRest_some, hxs]; rfl
      have hyu : y.u = min (U + dU) cap := by
        change min (x.u + unpaidStep (optWindowTrimmedRest 120 x.s cur.1.endTime dR
          (some (shiftLastLegEnd I s)))) cap = _
        rw [hr2h, hxu, min_add_cap_of_nonneg hdU]
      have hyr : y.r = min (R + dR) 45 := by
        change min (x.r + dR) 45 = _; rw [hxr, min_add_cap_of_nonneg hdR]
      have hys : y.s = nxt.1.endTime - shiftStartTime I s := by
        change x.s + legGap cur.1 nxt.1 + nxt.1.duration = _
        rw [hxs, legGap_def, BusLeg.duration_def]; ring
      have hyd : y.d = x.d + nxt.1.duration := rfl
      have hyw : y.w = x.w + x.u - y.u + legRemain I cur.1 nxt.1 +
          legPassiveRide I cur.1 nxt.1 + nxt.1.duration := rfl
      have hycost' : y.cost' + 2 * y.u =
          x.cost' + 2 * x.u + arcCost I (.leg cur) (.leg nxt) +
            3 * nxt.1.duration - dual nxt := by
        change (x.cost' + 2 * (x.u - y.u) + arcCost I (.leg cur) (.leg nxt) +
          3 * nxt.1.duration - dual nxt) + 2 * y.u = _
        ring
      have hyb30 : (y.b30 = true) ↔ (x.b30 = true ∨ 30 ≤ dR) := by
        change (x.b30 || decide (30 ≤ dR)) = true ↔ _; simp [Bool.or_eq_true]
      have hybc30 : (y.bc30 = true) ↔
          (x.bc30 = true ∨ 30 ≤ shiftPairTrimmedRest3h I s (cur, nxt)) := by
        change (x.bc30 || decide (30 ≤ optWindowTrimmedRest 180 x.s cur.1.endTime dR
          (some (shiftLastLegEnd I s)))) = true ↔ _
        rw [hr3h]; simp [Bool.or_eq_true]
      obtain ⟨ih_md, ih_ms, ih_mw, ih_d, ih_s, ih_u, ih_r, ih_b30, ih_bc30, ih_wu, ih_c,
        ih_val⟩ := ih nxt y (U + dU) (R + dR) (add_nonneg hU hdU) (add_nonneg hR hdR)
        hyu hyr hys hrest
      simp only [List.map_cons, propagateWalk, List.zip_cons_cons, List.sum_cons]
      refine ⟨hmono.1.trans ih_md, hmono.2.1.trans ih_ms, hmono.2.2.trans ih_mw,
        by linarith [ih_d, hyd], ih_s, by rw [ih_u]; dsimp only [dU]; ring_nf,
        by rw [ih_r]; dsimp only [dR]; ring_nf, ?_, ?_,
        by linarith [ih_wu, hyw], by linarith [ih_c, hycost'], ?_⟩
      · rw [ih_b30, hyb30]; dsimp only [dR]; simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
      · rw [ih_bc30, hybc30]; simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
      · simp only [AllLabelsNodeValid]; rw [ih_val, isNodeValidLabel_def]
        have hdc_iff : (x.dc ≤ maxDriveBlock ∧
            validDriveBlocksAux nxt.1 y.dc y.b15 y.b20 (tail.map Subtype.val)) ↔
            validDriveBlocksAux cur.1 x.dc x.b15 x.b20 (nxt.1 :: tail.map Subtype.val) := by
          refine and_congr_right fun _ => ?_
          by_cases hrd : resetsDriveBlock (legGap cur.1 nxt.1) x.b15 x.b20
          · have hydc : y.dc = nxt.1.duration ∧ y.b15 = 0 ∧ y.b20 = 0 := by
              dsimp only [y, step, extendLabel, extendLabelCore]; rw [ite_eq_left hrd]
              exact ⟨rfl, rfl, rfl⟩
            rw [hydc.1, hydc.2.1, hydc.2.2]
            exact ⟨fun h => Or.inl ⟨hrd, h⟩,
              fun h => h.elim And.right fun ⟨hn, _⟩ => absurd hrd hn⟩
          · have hydc : y.dc = x.dc + nxt.1.duration ∧
                y.b15 = stepB15 (legGap cur.1 nxt.1) x.b15 ∧
                y.b20 = stepB20 (legGap cur.1 nxt.1) x.b20 := by
              dsimp only [y, step, extendLabel, extendLabelCore]; rw [ite_eq_right hrd]
              exact ⟨rfl, rfl, rfl⟩
            rw [hydc.1, hydc.2.1, hydc.2.2]
            exact ⟨fun h => Or.inr ⟨hrd, h⟩,
              fun h => h.elim (fun ⟨hrd', _⟩ => absurd hrd' hrd) And.right⟩
        have hrest_iff : ((restThreshold1 ≤ x.w → 15 ≤ x.r) ∧
            validPrefixRestAux I s cap nxt y.w y.u y.r tail) ↔
            validPrefixRestAux I s cap cur x.w x.u x.r (nxt :: tail) := by
          have hyu' : y.u = min (x.u + dU) cap := by
            change min (x.u + unpaidStep (optWindowTrimmedRest 120 x.s cur.1.endTime dR
              (some (shiftLastLegEnd I s)))) cap = min (x.u + dU) cap
            rw [hr2h]
          change (_ ∧ validPrefixRestAux I s cap nxt y.w y.u (min (x.r + dR) 45) tail) ↔ _
          rw [hyw, hyu']; rfl
        exact ⟨fun ⟨⟨_, _, hxdc, _, hxr_req⟩, hzd, hzs, hzw, hydb, hypr⟩ =>
          ⟨hzd, hzs, hzw, hdc_iff.mp ⟨hxdc, hydb⟩, hrest_iff.mp ⟨hxr_req, hypr⟩⟩,
          fun ⟨hzd, hzs, hzw, hdb, hpr⟩ =>
            let ⟨hxdc, hydb⟩ := hdc_iff.mpr hdb
            let ⟨hxr_req, hypr⟩ := hrest_iff.mpr hpr
            ⟨⟨(hmono.1.trans ih_md).trans hzd, (hmono.2.1.trans ih_ms).trans hzs, hxdc,
              (hmono.2.2.trans ih_mw).trans hzw, hxr_req⟩, hzd, hzs, hzw, hydb, hypr⟩⟩

/-- The final element of a sorted shift leg list equals `shiftLastLeg`. -/
theorem shiftLegList_getLast_eq {I : BDSPInstance} {t : Finset I.legs} (ht : t.Nonempty)
    {legs : List I.legs} (hne : legs ≠ []) (hlist : shiftLegList I t = legs) :
    legs.getLast hne = shiftLastLeg I t ht := by
  have hmax : shiftLastLeg I t ht =
      (t.sort (· ≤ ·)).getLast (by rw [← shiftLegList_def, hlist]; exact hne) := by
    change t.max' ht = _; rw [List.getLast_eq_getElem]; exact Finset.max'_eq_sorted_last
  rw [hmax]; simp_rw [← shiftLegList_def, hlist]

/-- Rest-flag characterization at `target` for `extendLabel` under any cap `cap`: `b30` iff
`hasRest30 I s` and `bc30` iff `hasCenteredRest30 I s`. -/
theorem pathTargetLabel_restFlags_iff {I : BDSPInstance} {s : Finset I.legs}
    (hs : s.Nonempty) (hchain : ∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1)
    (cap : ℝ) (dual : I.legs → ℝ) :
    let step := extendLabel I cap dual (some (shiftLastLegEnd I s))
    let z := pathTargetLabel step (shiftLegList I s)
    (z.b30 = true ↔ hasRest30 I s) ∧ (z.bc30 = true ↔ hasCenteredRest30 I s) := by
  classical
  intro step
  have hp :=
    (isRCSPPShiftPath_def I _).mp ((isRCSPPShiftPath_shiftLegList_iff I s).mpr ⟨hs, hchain⟩)
  cases hlist : shiftLegList I s with
  | nil => exact absurd hlist hp.1
  | cons l₀ rest =>
      let z := pathTargetLabel step (l₀ :: rest)
      change (z.b30 = true ↔ hasRest30 I s) ∧ (z.bc30 = true ↔ hasCenteredRest30 I s)
      have hsort : s.sort (· ≤ ·) = l₀ :: rest := by rw [← shiftLegList_def, hlist]
      have hfirst : l₀ = shiftFirstLeg I s hs := by
        have hmin : shiftFirstLeg I s hs = (s.sort (· ≤ ·))[0]'(by rw [hsort]; simp) :=
          Finset.min'_eq_sorted_zero
        rw [hmin]; simp_rw [hsort]; rfl
      have hconsec : shiftConsecPairs I s = (l₀ :: rest).zip rest := by
        rw [shiftConsecPairs_def, hlist, List.tail_cons]
      have hc_cons : (l₀ :: rest).IsChain (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1) := by
        simpa [hlist] using hp.2
      let x₀ := step .source (.leg l₀) initLabel
      have hx₀_r : x₀.r = min 0 45 := by change min (0 + 0) 45 = min 0 45; rw [add_zero]
      have hx₀_s : x₀.s = l₀.1.endTime - shiftStartTime I s := by
        change 0 + I.startWork l₀.1.startPos + l₀.1.duration = l₀.1.endTime - shiftStartTime I s
        rw [show shiftStartTime I s = (shiftFirstLeg I s hs).1.startTime -
          I.startWork (shiftFirstLeg I s hs).1.startPos from dite_eq_left hs,
          ← hfirst, BusLeg.duration_def]; ring
      obtain ⟨_, _, _, _, _, _, _, hm_b30, hm_bc30, _, _, _⟩ :=
        legs_suffix_induction s cap dual l₀ rest x₀ 0 0 le_rfl le_rfl rfl hx₀_r hx₀_s hc_cons
      let xm := propagateWalk step (.leg l₀) (rest.map RCSPPNode.leg) x₀
      let last := (l₀ :: rest).getLast (List.cons_ne_nil l₀ rest)
      have hwalk_split : ∀ (u : RCSPPNode I) (xs : List (RCSPPNode I)) (lbl : RCSPPLabel),
          propagateWalk step u (xs ++ [RCSPPNode.target]) lbl =
            step ((u :: xs).getLast (List.cons_ne_nil u xs)) .target
              (propagateWalk step u xs lbl) :=
        fun u xs lbl => by
          induction xs generalizing u lbl with
          | nil => rfl
          | cons v tl ih => exact ih v (step u v lbl)
      have hz_eq : z = step (.leg last) .target xm := by
        change propagateWalk step .source
          ((l₀ :: rest).map RCSPPNode.leg ++ [RCSPPNode.target]) initLabel = _
        rw [List.map_cons, List.cons_append, propagateWalk, hwalk_split]
        have hgl : ((l₀ :: rest).map RCSPPNode.leg).getLast (by simp) = RCSPPNode.leg last :=
          List.getLast_map (by simp)
        exact congrArg (fun u => step u .target xm) hgl
      have hx₀_b30 : x₀.b30 = false := by
        change (false || decide (30 ≤ (0 : ℝ))) = false; norm_num
      have hx₀_bc30 : x₀.bc30 = false := rfl
      refine ⟨?_, ?_⟩
      · rw [hz_eq]; change (xm.b30 || decide (30 ≤ (0 : ℝ))) = true ↔ _
        rw [show decide (30 ≤ (0 : ℝ)) = false by norm_num, Bool.or_false, hm_b30, hx₀_b30,
          ← hconsec, hasRest30_def]; simp
      · rw [hz_eq]; change xm.bc30 = true ↔ _
        rw [hm_bc30, hx₀_bc30, ← hconsec, hasCenteredRest30_def]; simp

/-- Exact path-to-shift equivalence and reduced-cost telescoping identity for `extendLabel`. -/
theorem pathTargetLabel_eq_shift_and_accepts_iff {I : BDSPInstance} {s : Finset I.legs}
    (hs : s.Nonempty) (hchain : ∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1)
    (dual : I.legs → ℝ) :
    let step := extendLabel I (unpaidCap I s) dual (some (shiftLastLegEnd I s))
    let z := pathTargetLabel step (shiftLegList I s)
    z.d = shiftDriveTime I s ∧ z.s = shiftSpan I s ∧ z.u = shiftUnpaidRest I s ∧
      z.w = shiftWorkTime I s ∧ z.cost = shiftCost I s - ∑ l ∈ s, dual l ∧
      (AcceptsShiftPath step (shiftLegList I s) ↔ IsFeasibleShift I s) := by
  classical
  intro step
  have hp :=
    (isRCSPPShiftPath_def I _).mp ((isRCSPPShiftPath_shiftLegList_iff I s).mpr ⟨hs, hchain⟩)
  have hcap : 0 ≤ unpaidCap I s := unpaidCap_nonneg I s
  cases hlist : shiftLegList I s with
  | nil => exact absurd hlist hp.1
  | cons l₀ rest =>
      let z := pathTargetLabel step (l₀ :: rest)
      change z.d = shiftDriveTime I s ∧ z.s = shiftSpan I s ∧ z.u = shiftUnpaidRest I s ∧
        z.w = shiftWorkTime I s ∧ z.cost = shiftCost I s - ∑ l ∈ s, dual l ∧
        (AcceptsShiftPath step (l₀ :: rest) ↔ IsFeasibleShift I s)
      have hsort : s.sort (· ≤ ·) = l₀ :: rest := by rw [← shiftLegList_def, hlist]
      have hfirst : l₀ = shiftFirstLeg I s hs := by
        have hmin : shiftFirstLeg I s hs = (s.sort (· ≤ ·))[0]'(by rw [hsort]; simp) :=
          Finset.min'_eq_sorted_zero
        rw [hmin]; simp_rw [hsort]; rfl
      have hlast := shiftLegList_getLast_eq hs (List.cons_ne_nil l₀ rest) hlist
      have hconsec : shiftConsecPairs I s = (l₀ :: rest).zip rest := by
        rw [shiftConsecPairs_def, hlist, List.tail_cons]
      have hc_cons : (l₀ :: rest).IsChain (fun l₁ l₂ => CanChainLegs I l₁.1 l₂.1) := by
        simpa [hlist] using hp.2
      let x₀ := step .source (.leg l₀) initLabel
      have hx₀_u0 : x₀.u = 0 := min_eq_left hcap
      have hx₀_r : x₀.r = min 0 45 := by change min (0 + 0) 45 = min 0 45; rw [add_zero]
      have hx₀_s : x₀.s = l₀.1.endTime - shiftStartTime I s := by
        change 0 + I.startWork l₀.1.startPos + l₀.1.duration = l₀.1.endTime - shiftStartTime I s
        rw [show shiftStartTime I s = (shiftFirstLeg I s hs).1.startTime -
          I.startWork (shiftFirstLeg I s hs).1.startPos from dite_eq_left hs,
          ← hfirst, BusLeg.duration_def]; ring
      obtain ⟨_, _, _, hm_d, hm_s, hm_u, hm_r, hm_b30, _, hm_wu, hm_c, hm_val⟩ :=
        legs_suffix_induction s (unpaidCap I s) dual l₀ rest x₀ 0 0 le_rfl le_rfl
          rfl hx₀_r hx₀_s hc_cons
      let xm := propagateWalk step (.leg l₀) (rest.map RCSPPNode.leg) x₀
      let last := (l₀ :: rest).getLast (List.cons_ne_nil l₀ rest)
      have hwalk_split : ∀ (u : RCSPPNode I) (xs : List (RCSPPNode I)) (lbl : RCSPPLabel),
          propagateWalk step u (xs ++ [RCSPPNode.target]) lbl =
            step ((u :: xs).getLast (List.cons_ne_nil u xs)) .target
              (propagateWalk step u xs lbl) :=
        fun u xs lbl => by
          induction xs generalizing u lbl with
          | nil => rfl
          | cons v tl ih => exact ih v (step u v lbl)
      have hz_eq : z = step (.leg last) .target xm := by
        change propagateWalk step .source
          ((l₀ :: rest).map RCSPPNode.leg ++ [RCSPPNode.target]) initLabel = _
        rw [List.map_cons, List.cons_append, propagateWalk, hwalk_split]
        have hgl : ((l₀ :: rest).map RCSPPNode.leg).getLast (by simp) = RCSPPNode.leg last :=
          List.getLast_map (by simp)
        exact congrArg (fun u => step u .target xm) hgl
      have hxm_u_le : xm.u ≤ unpaidCap I s := hm_u ▸ min_le_right _ _
      have hzu_xm : z.u = xm.u := by rw [hz_eq]; exact min_eq_left hxm_u_le
      have hsum_legs : ∀ (f : I.legs → ℝ), f l₀ + (rest.map f).sum = ∑ l ∈ s, f l := fun f => by
        have hto : (shiftLegList I s).toFinset = s := by
          rw [shiftLegList_def]; exact s.sort_toFinset (· ≤ ·)
        rw [show f l₀ + (rest.map f).sum = ((shiftLegList I s).map f).sum by simp [hlist],
          ← List.sum_toFinset f (shiftLegList_nodup I s), hto]
      have hgw : shiftGrossWork I s = I.startWork (shiftFirstLeg I s hs).1.startPos +
          (∑ l ∈ s, l.1.duration) +
          ((shiftConsecPairs I s).map
            (fun p => legRemain I p.1.1 p.2.1 + legPassiveRide I p.1.1 p.2.1)).sum +
          I.endWork (shiftLastLeg I s hs).1.endPos := dite_eq_left hs
      have hzd : z.d = shiftDriveTime I s := by
        rw [hz_eq]; change xm.d + 0 = shiftDriveTime I s
        rw [add_zero, hm_d, shiftDriveTime_def, ← hsum_legs (fun l => l.1.duration)]
        change (0 + l₀.1.duration) + _ = _; ring
      have hzs : z.s = shiftSpan I s := by
        rw [hz_eq]; change xm.s + I.endWork last.1.endPos + 0 = shiftSpan I s
        rw [add_zero, hm_s, show last = shiftLastLeg I s hs from hlast, hlast,
          shiftSpan_eq_endTime_sub_startTime I hs,
          show shiftEndTime I s = (shiftLastLeg I s hs).1.endTime +
            I.endWork (shiftLastLeg I s hs).1.endPos from dite_eq_left hs]; ring
      have hzu : z.u = shiftUnpaidRest I s := by
        rw [hzu_xm, hm_u, zero_add, ← hconsec, shiftUnpaidRest_def]; rfl
      have hx₀_wu : x₀.w + x₀.u = I.startWork l₀.1.startPos + l₀.1.duration := by
        rw [hx₀_u0, add_zero]
        change 0 + 0 - min 0 (unpaidCap I s) + I.startWork l₀.1.startPos + 0 + l₀.1.duration = _
        rw [min_eq_left hcap]; ring
      have hzw : z.w = shiftWorkTime I s := by
        have hzw_u : z.w + z.u = shiftGrossWork I s := by
          rw [hzu_xm, hz_eq]
          change (xm.w + xm.u - min xm.u (unpaidCap I s) + I.endWork last.1.endPos + 0 + 0) +
            xm.u = shiftGrossWork I s
          rw [min_eq_left hxm_u_le, hm_wu, hx₀_wu, hgw, ← hfirst,
            show last = shiftLastLeg I s hs from hlast, ← hconsec,
            ← hsum_legs (fun l => l.1.duration)]; ring
        rw [shiftWorkTime_def, ← hzw_u, ← hzu]; ring
      have hzcost : z.cost = shiftCost I s - ∑ l ∈ s, dual l := by
        have hsum_arc : ∀ ps : List (I.legs × I.legs),
            (ps.map (fun p => arcCost I (.leg p.1) (.leg p.2))).sum =
              2 * (ps.map (fun p => legRemain I p.1.1 p.2.1 + legPassiveRide I p.1.1 p.2.1)).sum +
                (ps.map (fun p => legGap p.1.1 p.2.1)).sum +
                (ps.map (fun p => legPassiveRide I p.1.1 p.2.1)).sum +
                30 * (ps.map (fun p => legTourChange p.1.1 p.2.1)).sum +
                180 * (ps.map (fun p => legSplitInd I p.1.1 p.2.1)).sum := fun ps => by
          induction ps with
          | nil => simp
          | cons p tl ih =>
              simp only [List.map_cons, List.sum_cons]; rw [ih, arcCost_leg_leg]; ring
        have hx₀_c : x₀.cost' + 2 * x₀.u =
            3 * I.startWork l₀.1.startPos + 3 * l₀.1.duration - dual l₀ := by
          rw [hx₀_u0, mul_zero, add_zero]
          change 0 + 2 * (0 - min 0 (unpaidCap I s)) + arcCost I .source (.leg l₀) +
            nodeCost I (.leg l₀) - dual l₀ = _
          rw [min_eq_left hcap, arcCost_source_leg, nodeCost_leg]; ring
        have hzc'_u : z.cost' + 2 * z.u = xm.cost' + 2 * xm.u + 3 * I.endWork last.1.endPos := by
          rw [hzu_xm, hz_eq]
          change (xm.cost' + 2 * (xm.u - min xm.u (unpaidCap I s)) +
            arcCost I (.leg last) .target + nodeCost I .target - 0) + 2 * xm.u = _
          rw [min_eq_left hxm_u_le, arcCost_leg_target, nodeCost_target]; ring
        have hzc' : z.cost' = 2 * z.w + shiftSpan I s + shiftPassiveRide I s +
            30 * shiftTourChanges I s + 180 * shiftSplits I s - ∑ l ∈ s, dual l := by
          have h1 := hm_c; rw [hx₀_c, ← hconsec, hsum_arc] at h1
          rw [shiftPassiveRide_def, shiftTourChanges_def, shiftSplits_def, hzw, shiftWorkTime_def,
            ← hzu]
          linarith [hzc'_u, h1, hgw, shiftSpan_eq_sum I hs, hsum_legs (fun l => l.1.duration),
            hsum_legs dual, congrArg (fun l : I.legs => I.startWork l.1.startPos) hfirst,
            congrArg (fun l : I.legs => I.endWork l.1.endPos) hlast]
        have hmax_id : z.w + max (minPaidWork - z.w) 0 = shiftPaidWorkTime I s := by
          rw [hzw, shiftPaidWorkTime_def]
          rcases le_total (minPaidWork - shiftWorkTime I s) 0 with hle | hle
          · rw [max_eq_right hle, max_eq_left (by linarith), add_zero]
          · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
        rw [show z.cost = z.cost' + 2 * max (minPaidWork - z.w) 0 by rw [hz_eq]; rfl, hzc',
          shiftCost_def]
        linarith [hmax_id]
      refine ⟨hzd, hzs, hzu, hzw, hzcost, ?_⟩
      have hzr : z.r = min (shiftTotalRest I s) 45 := by
        rw [hz_eq]; change min (xm.r + 0) 45 = _
        rw [add_zero, hm_r, zero_add, min_eq_left (min_le_right _ _), ← hconsec,
          shiftTotalRest_def]
      have hx₀_b30 : x₀.b30 = false := by change (false || decide (30 ≤ (0 : ℝ))) = false; norm_num
      have hzb30 : (z.b30 = true) ↔ hasRest30 I s := by
        rw [hz_eq]; change (xm.b30 || decide (30 ≤ (0 : ℝ))) = true ↔ _
        rw [show decide (30 ≤ (0 : ℝ)) = false by norm_num, Bool.or_false, hm_b30, hx₀_b30,
          ← hconsec, hasRest30_def]; simp
      have hval_split : ∀ (u : RCSPPNode I) (xs : List (RCSPPNode I)) (lbl : RCSPPLabel),
          AllLabelsNodeValid step u (xs ++ [RCSPPNode.target]) lbl ↔
            AllLabelsNodeValid step u xs lbl ∧
              IsNodeValidLabel (propagateWalk step u (xs ++ [RCSPPNode.target]) lbl) := by
        intro u xs lbl
        induction xs generalizing u lbl with
        | nil => simp [AllLabelsNodeValid, propagateWalk]
        | cons v tl ih =>
            simp only [List.cons_append, AllLabelsNodeValid, propagateWalk, ih v (step u v lbl),
              and_assoc]
      have hxm_le_z : xm.d ≤ z.d ∧ xm.s ≤ z.s ∧ xm.w ≤ z.w := by
        rw [hz_eq]
        exact extendLabel_monotone_dsw ((hasRCSPPArc_leg_target I last).mpr trivial) hxm_u_le
      have hz_dc : z.dc = xm.dc := by rw [hz_eq]; change xm.dc + 0 = xm.dc; ring
      have hx₀_w : x₀.w = I.startWork l₀.1.startPos + l₀.1.duration := by linarith [hx₀_wu, hx₀_u0]
      have hx₀_dc : x₀.dc = l₀.1.duration := zero_add _
      have hx₀_r0 : x₀.r = 0 := by rw [hx₀_r]; norm_num
      change (AllLabelsNodeValid step .source ((l₀ :: rest).map RCSPPNode.leg ++ [RCSPPNode.target])
        initLabel ∧ IsTargetValidLabel z) ↔ IsFeasibleShift I s
      rw [List.map_cons, List.cons_append, AllLabelsNodeValid,
        and_iff_right isNodeValidLabel_initLabel, hval_split]
      change ((AllLabelsNodeValid step (.leg l₀) (rest.map RCSPPNode.leg) x₀ ∧
          IsNodeValidLabel z) ∧ IsTargetValidLabel z) ↔ IsFeasibleShift I s
      rw [hm_val, isTargetValidLabel_def, isNodeValidLabel_def, isFeasibleShift_def]
      constructor
      · rintro ⟨⟨⟨_, _, _, hvdb, hvpr⟩, _⟩, ⟨hzd_le, hzs_le, _, hzw_le, _⟩, hr45, hb30_req⟩
        rw [← hzd, ← hzs, ← hzw]
        refine ⟨hs, hchain, hzd_le, hzs_le, hzw_le, ?_, ?_, ?_, ?_⟩
        · rw [hlist, List.map_cons]; rwa [hx₀_dc] at hvdb
        · rw [hlist]; rwa [hx₀_w, hx₀_u0, hx₀_r0] at hvpr
        · intro hw1; rw [← hzw] at hw1
          have hb30 := hzb30.mp (hb30_req hw1)
          exact ⟨hb30, hasRest30_imp_thirty_le_shiftTotalRest hb30⟩
        · intro hw2; rw [← hzw] at hw2; exact le_trans (hzr ▸ hr45 hw2) (min_le_left _ _)
      · rintro ⟨_, _, hsd, hss, hsw, hvdb, hvpr, hr30_req, hr45_req⟩
        rw [← hzd] at hsd; rw [← hzs] at hss; rw [← hzw] at hsw
        have hvdb' : validDriveBlocksAux l₀.1 x₀.dc x₀.b15 x₀.b20 (rest.map Subtype.val) := by
          rw [hx₀_dc]; rw [hlist, List.map_cons] at hvdb; exact hvdb
        have hvpr' : validPrefixRestAux I s (unpaidCap I s) l₀ x₀.w x₀.u x₀.r rest := by
          rw [hx₀_w, hx₀_u0, hx₀_r0]; rwa [hlist] at hvpr
        have hz_nv : z.d ≤ maxDrive ∧ z.s ≤ maxSpan ∧ z.dc ≤ maxDriveBlock ∧ z.w ≤ maxWork ∧
            (restThreshold1 ≤ z.w → 15 ≤ z.r) :=
          ⟨hsd, hss, hz_dc ▸ xm_dc_le_of_validDriveBlocksAux l₀ rest x₀ hvdb', hsw, fun hw1 => by
            rw [hzw] at hw1; rw [hzr]; exact le_min (by linarith [(hr30_req hw1).2]) (by norm_num)⟩
        refine ⟨⟨⟨hxm_le_z.1.trans hsd, hxm_le_z.2.1.trans hss, hxm_le_z.2.2.trans hsw,
          hvdb', hvpr'⟩, hz_nv⟩, hz_nv, fun hw2 => ?_, fun hw1 => ?_⟩
        · rw [hzw] at hw2; rw [hzr]; exact le_min (hr45_req hw2) le_rfl
        · rw [hzw] at hw1; exact hzb30.mpr (hr30_req hw1).1

/-- Terminal label produced at `ExtRCSPPNode.target` along an extended walk `w`. -/
noncomputable def extWalkTargetLabel (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (w : List (ExtRCSPPNode I)) : RCSPPLabel :=
  propagateWalk (extendExtLabel I cap dual) .source w.tail initLabel

/-- Predicate that `w` is an accepted `source → ... → target` extended walk. -/
def AcceptsExtWalk (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (w : List (ExtRCSPPNode I)) : Prop :=
  IsExtRCSPPShiftWalk I w ∧
    AllLabelsNodeValid (extendExtLabel I cap dual) .source w.tail initLabel ∧
    IsTargetValidLabel (extWalkTargetLabel I cap dual w)

theorem acceptsExtWalk_def (I : BDSPInstance) (cap : ℝ) (dual : I.legs → ℝ)
    (w : List (ExtRCSPPNode I)) :
    AcceptsExtWalk I cap dual w ↔
      IsExtRCSPPShiftWalk I w ∧
        AllLabelsNodeValid (extendExtLabel I cap dual) .source w.tail initLabel ∧
        IsTargetValidLabel (extWalkTargetLabel I cap dual w) := Iff.rfl

/-- `IsFeasibleShift I s` holds iff an accepted extended walk `w` visits `s` with terminal cost
`shiftReducedCost I dual s`. -/
theorem extRCSPP_shift_equivalence (I : BDSPInstance) (dual : I.legs → ℝ) (s : Finset I.legs) :
    IsFeasibleShift I s ↔
      ∃ w : List (ExtRCSPPNode I), (extWalkLegs w).toFinset = s ∧
        AcceptsExtWalk I (unpaidCap I s) dual w ∧
        (extWalkTargetLabel I (unpaidCap I s) dual w).cost = shiftReducedCost I dual s := by
  have hgl_end : ∀ {t : Finset I.legs} (ht : t.Nonempty) {legs : List I.legs}
      (hp : IsRCSPPShiftPath I legs) (hlist : shiftLegList I t = legs),
      (legs.getLast ((isRCSPPShiftPath_def I legs).mp hp).1).1.endTime = shiftLastLegEnd I t :=
    fun {t} ht {legs} hp hlist => by
      rw [shiftLegList_getLast_eq ht ((isRCSPPShiftPath_def I legs).mp hp).1 hlist,
        show shiftLastLegEnd I t = (shiftLastLeg I t ht).1.endTime from dite_eq_left ht]
  constructor
  · intro hfeas
    obtain ⟨hs, hchain, _⟩ := (isFeasibleShift_def I s).mp hfeas
    have hp := (isRCSPPShiftPath_shiftLegList_iff I s).mpr ⟨hs, hchain⟩
    have hne := ((isRCSPPShiftPath_def I _).mp hp).1
    let w := liftPathToExt I (shiftLegList I s) hne
    have hw_walk := (isExtRCSPPShiftWalk_iff I w).mpr ⟨shiftLegList I s, hp, rfl⟩
    have hto : (extWalkLegs w).toFinset = s := by
      rw [show extWalkLegs w = shiftLegList I s from extWalkLegs_liftPathToExt I _ hne,
        shiftLegList_def]
      exact s.sort_toFinset (· ≤ ·)
    obtain ⟨hprop, hval⟩ := propagate_liftPathToExt_eq (unpaidCap I s) dual hp
    rw [hgl_end hs hp rfl] at hprop hval
    obtain ⟨_, _, _, _, hcost, hacc⟩ := pathTargetLabel_eq_shift_and_accepts_iff hs hchain dual
    obtain ⟨hnv, htv⟩ := hacc.mpr hfeas
    refine ⟨w, hto, ⟨hw_walk, ?_, ?_⟩, ?_⟩
    · dsimp only [w]; rw [liftPathToExt_def, List.tail_cons]; exact hval.mpr hnv
    · dsimp only [extWalkTargetLabel, w]; rw [liftPathToExt_def, List.tail_cons, hprop]; exact htv
    · dsimp only [extWalkTargetLabel, w]; rw [liftPathToExt_def, List.tail_cons, hprop,
        shiftReducedCost_def]; exact hcost
  · rintro ⟨w, rfl, ⟨hw_walk, hnv, htv⟩, _⟩
    obtain ⟨legs, hp, rfl⟩ := (isExtRCSPPShiftWalk_iff I w).mp hw_walk
    have hne := ((isRCSPPShiftPath_def I legs).mp hp).1
    rw [extWalkLegs_liftPathToExt I legs hne] at hnv htv ⊢
    have hlist := shiftLegList_toFinset_of_isRCSPPShiftPath hp
    obtain ⟨hs, hchain⟩ := (isRCSPPShiftPath_shiftLegList_iff I legs.toFinset).mp (hlist.symm ▸ hp)
    obtain ⟨hprop, hval⟩ := propagate_liftPathToExt_eq (unpaidCap I legs.toFinset) dual hp
    rw [hgl_end hs hp hlist] at hprop hval
    dsimp only [extWalkTargetLabel] at htv
    rw [liftPathToExt_def, List.tail_cons] at hnv htv
    rw [hprop] at htv
    have hacc : AcceptsShiftPath
        (extendLabel I (unpaidCap I legs.toFinset) dual (some (shiftLastLegEnd I legs.toFinset)))
        (shiftLegList I legs.toFinset) := by
      rw [hlist]; exact ⟨hval.mp hnv, htv⟩
    exact (pathTargetLabel_eq_shift_and_accepts_iff hs hchain dual).2.2.2.2.2.mp hacc

/-! ### 3. Genuine-Instance Counterexample to Compiled Equation (15) (`dc_y = 0` on Reset) -/

private noncomputable def mkZeroDepotInst (L : List BusLeg)
    (hdur : ∀ l ∈ L, l.startTime < l.endTime) (hpos : ∀ l ∈ L, l.startPos = 0 ∧ l.endPos = 0)
    (hpw : L.Pairwise (fun a b => a.tour = b.tour → a.endTime ≤ b.startTime)) : BDSPInstance where
  positions := {0}
  dist _ _ := 0
  startWork _ := 0
  endWork _ := 0
  legs := by classical exact L.toFinset
  startPos_mem l hl := by classical simp [(hpos l (List.mem_toFinset.mp hl)).1]
  endPos_mem l hl := by classical simp [(hpos l (List.mem_toFinset.mp hl)).2]
  startTime_lt_endTime l hl := by classical exact hdur l (List.mem_toFinset.mp hl)
  same_tour_disjoint l₁ h₁ l₂ h₂ hne ht := by
    classical
    let P : BusLeg → BusLeg → Prop := fun a b =>
      a.tour = b.tour → Disjoint (Set.Ioo a.startTime a.endTime) (Set.Ioo b.startTime b.endTime)
    have hP : L.Pairwise P := hpw.imp fun {a b} h hab => Set.disjoint_left.mpr fun t ha hb => by
      rw [Set.mem_Ioo] at ha hb; linarith [ha.2, hb.1, h hab]
    exact @List.Pairwise.forall _ P L ⟨fun _ _ h hab => (h hab.symm).symm⟩ hP
      _ (List.mem_toFinset.mp h₁) _ (List.mem_toFinset.mp h₂) hne ht
  startWork_nonneg _ _ := le_rfl
  endWork_nonneg _ _ := le_rfl
  dist_nonneg _ _ _ _ := le_rfl

private theorem rdb_iff (g : ℝ) (b15 b20 : ℕ) :
    resetsDriveBlock g b15 b20 ↔ 30 ≤ g ∨ (20 ≤ g ∧ 1 ≤ b20) ∨ (15 ≤ g ∧ 2 ≤ b15) := Iff.rfl
private theorem us_eq (r : ℝ) : unpaidStep r = by classical exact if 15 ≤ r then r else 0 := rfl

/-- Counterexample to setting `dc_y = 0` on driving-block reset on a globally feasible
`BDSPInstance`: every singleton shift is feasible (`IsFeasibleSolution I (singletonSolution I)`),
yet the 3-leg shift `[0, 60]`, `[90, 240]`, `[240, 390]` is accepted by `extendLabelLiteral`
(`dc` resets to `0` at `[90, 240]` and reaches `150 ≤ 240` at `[240, 390]`) while violating
`IsFeasibleShift` (`150 + 150 = 300 > 240` continuous driving in the second driving block). -/
theorem eq15_literal_accepts_infeasible_shift :
    ∃ (I : BDSPInstance) (s : Finset I.legs),
      IsFeasibleSolution I (singletonSolution I) ∧ s.Nonempty ∧
        (∀ p ∈ shiftConsecPairs I s, CanChainLegs I p.1.1 p.2.1) ∧
        AcceptsShiftPath
          (extendLabelLiteral I (unpaidCap I s) 0 (some (shiftLastLegEnd I s)))
          (shiftLegList I s) ∧
        ¬ IsFeasibleShift I s := by
  let b1 : BusLeg := ⟨0, 0, 0, 0, 60⟩
  let b2 : BusLeg := ⟨0, 0, 0, 90, 240⟩
  let b3 : BusLeg := ⟨0, 0, 0, 240, 390⟩
  let I := mkZeroDepotInst [b1, b2, b3] (by simp [b1, b2, b3]; norm_num) (by simp [b1, b2, b3])
    (by simp [b1, b2, b3]; norm_num)
  have hsing : IsFeasibleSolution I (singletonSolution I) := by
    refine isFeasibleSolution_singletonSolution (fun l => ?_) (fun l => ?_)
    · have hl := l.2; simp only [I, mkZeroDepotInst, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false] at hl
      rcases hl with h | h | h <;> rw [h, BusLeg.duration_def] <;> norm_num [b1, b2, b3]
    · have hl := l.2; simp only [I, mkZeroDepotInst, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false] at hl
      rcases hl with h | h | h <;> rw [h, BusLeg.duration_def] <;>
        norm_num [I, mkZeroDepotInst, b1, b2, b3]
  let l₁ : I.legs := ⟨b1, by classical simp [I, mkZeroDepotInst]⟩
  let l₂ : I.legs := ⟨b2, by classical simp [I, mkZeroDepotInst]⟩
  let l₃ : I.legs := ⟨b3, by classical simp [I, mkZeroDepotInst]⟩
  have hp : IsRCSPPShiftPath I [l₁, l₂, l₃] := by
    refine ⟨List.cons_ne_nil _ _, List.isChain_cons_cons.mpr ⟨?_, List.isChain_cons_cons.mpr
      ⟨?_, .singleton _⟩⟩⟩ <;>
      { rw [canChainLegs_def]; norm_num [I, mkZeroDepotInst, l₁, l₂, l₃, b1, b2, b3] }
  let s : Finset I.legs := [l₁, l₂, l₃].toFinset
  have hs : s.Nonempty := ⟨l₁, by simp [s]⟩
  have hlist : shiftLegList I s = [l₁, l₂, l₃] := shiftLegList_toFinset_of_isRCSPPShiftPath hp
  have hchain := ((isRCSPPShiftPath_shiftLegList_iff I s).mp (hlist.symm ▸ hp)).2
  have hcap : 0 ≤ unpaidCap I s := unpaidCap_nonneg I s
  have hrd12 : resetsDriveBlock (legGap b1 b2) 0 0 := Or.inl (by rw [legGap_def]; norm_num [b1, b2])
  have hnrd23 : ¬ resetsDriveBlock (legGap b2 b3) 0 0 := by
    rw [rdb_iff, legGap_def]; norm_num [b2, b3]
  refine ⟨I, s, hsing, hs, hchain, ?_, ?_⟩
  · classical
    rw [hlist]
    let ref := some (shiftLastLegEnd I s)
    let step := extendLabelLiteral I (unpaidCap I s) 0 ref
    have hu0 : unpaidStep (optWindowTrimmedRest 120 60 60 30 ref) = 0 := by
      rw [us_eq]; refine ite_eq_right fun h => ?_
      dsimp only [ref] at h; rw [optWindowTrimmedRest_some, windowTrimmedRest_def] at h
      linarith [le_max_right (60 + 30 - (shiftLastLegEnd I s - 120)) 0,
        show max ((120 : ℝ) - 60) 0 = 60 by norm_num]
    have hmpw : minPaidWork = 390 := rfl
    let y₀ := step .source (.leg l₁) initLabel
    have hy₀ : y₀ = ⟨60, 60, 60, 0, 0, 60, 0, false, 0, false, 180, 840⟩ := by
      dsimp only [y₀, step, extendLabelLiteral, extendLabelCore, initLabel]
      simp only [arcLength_source_leg, arcRemain_source_leg, arcRide_source_leg,
        arcRest_source_leg, nodeDrive_leg, nodeLength_leg, nodeCost_leg, nodeDual_leg,
        arcCost_source_leg, hmpw]
      rw [min_eq_left hcap]
      ext <;> simp [I, mkZeroDepotInst, l₁, b1, BusLeg.duration_def] <;> norm_num
    let y₁ := step (.leg l₁) (.leg l₂) y₀
    let bc1 := false || decide (30 ≤ optWindowTrimmedRest 180 60 60 30 ref)
    have hy₁ : y₁ = ⟨210, 240, 0, 0, 0, 240, 30, true, 0, bc1, 720, 1020⟩ := by
      have hpr : legPassiveRide I b1 b2 = 0 := legPassiveRide_same_pos I rfl
      have hnsp : ¬ IsLegSplit I b1 b2 := fun h => by
        rw [isLegSplit_def, hpr, legGap_def] at h; norm_num [b1, b2] at h
      have hrem : legRemain I b1 b2 = 30 := by
        rw [legRemain_def, ite_eq_right hnsp, hpr, legGap_def]; norm_num [b1, b2]
      have hr : legRest I b1 b2 = 30 := by rw [legRest_def, hrem]; norm_num
      have harc : arcCost I (.leg l₁) (.leg l₂) = 90 := by
        rw [arcCost_leg_leg]; dsimp only [l₁, l₂]
        rw [hrem, hpr, legSplitInd_def, ite_eq_right hnsp, legGap_def, legTourChange_def]
        norm_num [b1, b2]
      dsimp only [y₁]; rw [hy₀]; dsimp only [step, extendLabelLiteral, extendLabelCore]
      simp only [arcLength_leg_leg, arcRemain_leg_leg, arcRide_leg_leg, arcRest_leg_leg,
        nodeDrive_leg, nodeLength_leg, nodeCost_leg, nodeDual_leg, harc, hmpw, l₁, l₂, hr, hrem,
        hpr, hrd12, ↓reduceIte]
      ext <;> simp only [legGap_def, BusLeg.duration_def, Pi.zero_apply] <;>
        norm_num [b1, b2, hu0, min_eq_left hcap, bc1]
    let y₂ := step (.leg l₂) (.leg l₃) y₁
    have hgap23 : legGap b2 b3 = 0 := by rw [legGap_def]; norm_num [b2, b3]
    have hy₂ : y₂ = ⟨360, 390, 150, 0, 0, 390, 30, true, 0, bc1, 1170, 1170⟩ := by
      have hpr : legPassiveRide I b2 b3 = 0 := legPassiveRide_same_pos I rfl
      have hnsp : ¬ IsLegSplit I b2 b3 := fun h => by
        rw [isLegSplit_def, hpr, hgap23] at h; norm_num at h
      have hrem : legRemain I b2 b3 = 0 := by
        rw [legRemain_def, ite_eq_right hnsp, hpr, hgap23]; norm_num
      have hr : legRest I b2 b3 = 0 := by rw [legRest_def, hrem]; norm_num
      have harc : arcCost I (.leg l₂) (.leg l₃) = 0 := by
        rw [arcCost_leg_leg]; dsimp only [l₂, l₃]
        rw [hrem, hpr, legSplitInd_def, ite_eq_right hnsp, hgap23, legTourChange_def]
        norm_num [b2, b3]
      have hu23 : unpaidStep (optWindowTrimmedRest 120 240 b2.endTime 0 ref) = 0 := by
        rw [us_eq]; refine ite_eq_right fun h => ?_
        dsimp only [ref] at h; rw [optWindowTrimmedRest_some, windowTrimmedRest_def] at h
        linarith [le_max_right ((120 : ℝ) - 240) 0,
          le_max_right (b2.endTime + 0 - (shiftLastLegEnd I s - 120)) 0]
      have hbc23 : decide (30 ≤ optWindowTrimmedRest 180 240 b2.endTime 0 ref) = false := by
        refine decide_eq_false (not_le.mpr ?_)
        dsimp only [ref]; rw [optWindowTrimmedRest_some, windowTrimmedRest_def]
        linarith [le_max_right ((180 : ℝ) - 240) 0,
          le_max_right (b2.endTime + 0 - (shiftLastLegEnd I s - 180)) 0]
      have hb15_23 : stepB15 (legGap b2 b3) 0 = 0 := by
        change (if 15 ≤ legGap b2 b3 then 1 else 0) = 0; rw [hgap23]; norm_num
      have hb20_23 : stepB20 (legGap b2 b3) 0 = 0 := by
        change (if 20 ≤ legGap b2 b3 then 1 else 0) = 0; rw [hgap23]; norm_num
      dsimp only [y₂]; rw [hy₁]; dsimp only [step, extendLabelLiteral, extendLabelCore]
      simp only [arcLength_leg_leg, arcRemain_leg_leg, arcRide_leg_leg, arcRest_leg_leg,
        nodeDrive_leg, nodeLength_leg, nodeCost_leg, nodeDual_leg, harc, hmpw, l₂, l₃, hr, hrem,
        hpr, hnrd23, ↓reduceIte, hb15_23, hb20_23, hu23, hbc23, Bool.or_false]
      ext <;> simp only [legGap_def, BusLeg.duration_def, Pi.zero_apply] <;>
        norm_num [b2, b3, min_eq_left hcap]
    have hy₃ : step (.leg l₃) .target y₂ =
        ⟨360, 390, 150, 0, 0, 390, 30, true, 0, bc1, 1170, 1170⟩ := by
      rw [hy₂]; dsimp only [step, extendLabelLiteral, extendLabelCore]
      simp only [arcLength_leg_target, arcRemain_leg_target, arcRide_leg_target,
        arcRest_leg_target, nodeDrive_target, nodeLength_target, nodeCost_target, nodeDual_target,
        arcCost_leg_target, hmpw]
      rw [min_eq_left hcap]
      ext <;> simp [I, mkZeroDepotInst, l₃, b3]; norm_num
    change (IsNodeValidLabel initLabel ∧ IsNodeValidLabel y₀ ∧ IsNodeValidLabel y₁ ∧
        IsNodeValidLabel y₂ ∧ IsNodeValidLabel (step (.leg l₃) .target y₂)) ∧
      IsTargetValidLabel (step (.leg l₃) .target y₂)
    rw [hy₃, hy₂, hy₁, hy₀]
    refine ⟨⟨isNodeValidLabel_initLabel, ?_, ?_, ?_, ?_⟩,
      ⟨?_, fun h => by norm_num at h, fun _ => rfl⟩⟩ <;>
      { rw [isNodeValidLabel_def]
        change _ ≤ (540 : ℝ) ∧ _ ≤ (840 : ℝ) ∧ _ ≤ (240 : ℝ) ∧ _ ≤ (600 : ℝ) ∧ ((360 : ℝ) ≤ _ → _)
        norm_num }
  · intro hfeas
    have hacc := (pathTargetLabel_eq_shift_and_accepts_iff hs hchain 0).2.2.2.2.2.mpr hfeas
    rw [hlist] at hacc
    let x₁ := extendLabel I (unpaidCap I s) 0 (some (shiftLastLegEnd I s)) (.leg l₁) (.leg l₂)
      (extendLabel I (unpaidCap I s) 0 (some (shiftLastLegEnd I s)) .source (.leg l₁) initLabel)
    let x₂ := extendLabel I (unpaidCap I s) 0 (some (shiftLastLegEnd I s)) (.leg l₂) (.leg l₃) x₁
    have hx₁_rest : x₁.dc = 150 ∧ x₁.b15 = 0 ∧ x₁.b20 = 0 := by
      dsimp only [x₁, extendLabel, extendLabelCore, initLabel, l₁]
      rw [ite_eq_left hrd12]; exact ⟨by norm_num [l₂, b2, BusLeg.duration_def], rfl, rfl⟩
    have hx₂_dc : x₂.dc = 300 := by
      dsimp only [x₂, extendLabel, extendLabelCore]
      rw [hx₁_rest.1, hx₁_rest.2.1, hx₁_rest.2.2, ite_eq_right hnrd23]
      norm_num [l₃, b3, BusLeg.duration_def]
    have hdc_le : x₂.dc ≤ 240 := (isNodeValidLabel_def x₂).mp hacc.1.2.2.2.1 |>.2.2.1
    linarith

end Papers.arxiv_2505_02485
