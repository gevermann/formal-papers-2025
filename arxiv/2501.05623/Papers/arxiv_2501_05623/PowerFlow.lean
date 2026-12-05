module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo E. Constante-Flores, Can Li, "A
   Quadratically-Constrained Convex Approximation for the AC Optimal Power Flow",
   arXiv:2501.05623, https://arxiv.org/abs/2501.05623. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05623.PowerFlowCore
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Topology.Order.Compact

/-!
# AC Optimal Power Flow Geometry, Circuit Identities, and Global Attainment

This module establishes the structural geometry, circuit physics, nonconvexity, compactness, and
global existence theory for the lifted rectangular AC-OPF formulation defined in
`Papers.«arxiv-2501.05623».PowerFlowCore`, under standard Lean axioms:

1. **Convexity and closedness of the linear-conic operational core**: every constraint in
   `IsLinearConicCore` (nodal active/reactive power balance, branch power flows, thermal disks,
   voltage bounds, and generation boxes) cuts out a closed convex subset of `ACState N G E`,
   proving `convex_linearConicCoreSet` and `isClosed_linearConicCoreSet` (together with the shared
   operational cores `branchOperationalCoreSet`, `activeOperationalCoreSet`, and
   `reactiveOperationalCoreSet`), and `convexOn_acObjective` for convex generation costs.
2. **Complex $\pi$-equivalent Ohm's law, Jabr polar lifting, and loss conservation**: complex
   nodal voltages `busComplexVoltage` and branch currents `branchFromCurrent`, `branchToCurrent`
   satisfy exact complex apparent-power Ohm's law, exact agreement with
   `ProperCone.polarLiftDiag`, `ProperCone.polarLiftCos`, and `ProperCone.polarLiftSin` under
   polar coordinates, Lagrange's quadratic consistency identity
   `cBranch ^ 2 + sBranch ^ 2 = cDiag_i * cDiag_j`, membership in
   `ProperCone.rotatedSecondOrderCone`, nonnegative branch resistive losses, and network-wide
   active/reactive power conservation.
3. **Voltage sign-reversal nonconvexity, compactness, and global attainment**: the involution
   `negateVoltages` preserves `acFeasibleSet` and `acObjective`, yielding
   `¬ Convex ℝ (acFeasibleSet grid)` whenever `acFeasibleSet grid` is nonempty and at least one
   bus has `0 < grid.vMin i`. Conversely, `acFeasibleSet grid` is unconditionally closed and
   compact, guaranteeing global optimal AC-OPF solutions whenever feasible and unit costs are
   continuous, instantiated unconditionally on a concrete two-bus resistive-inductive grid.

## Main declarations

- `Papers.«arxiv-2501.05623».convex_linearConicCoreSet`,
  `Papers.«arxiv-2501.05623».isClosed_linearConicCoreSet`,
  `Papers.«arxiv-2501.05623».convexOn_acObjective`.
- `Papers.«arxiv-2501.05623».busComplexVoltage`,
  `Papers.«arxiv-2501.05623».exactVoltageLift_eq_polarLift`,
  `Papers.«arxiv-2501.05623».cBranch_sq_add_sBranch_sq_of_isExactVoltageLift`,
  `Papers.«arxiv-2501.05623».polarLiftVec_mem_rotatedSecondOrderCone_of_isExactVoltageLift`,
  `Papers.«arxiv-2501.05623».branchFromApparentPower_eq_mul_star_current`,
  `Papers.«arxiv-2501.05623».branchToApparentPower_eq_mul_star_current`,
  `Papers.«arxiv-2501.05623».branchActiveLoss_eq_gSeries_mul_normSq`,
  `Papers.«arxiv-2501.05623».sum_pGen_sub_sum_pDemand_eq`,
  `Papers.«arxiv-2501.05623».sum_qGen_sub_sum_qDemand_add_shunt_eq`.
- `Papers.«arxiv-2501.05623».negateVoltages`,
  `Papers.«arxiv-2501.05623».not_convex_acFeasibleSet_of_pos_vMin`,
  `Papers.«arxiv-2501.05623».isClosed_acFeasibleSet`,
  `Papers.«arxiv-2501.05623».isCompact_acFeasibleSet`,
  `Papers.«arxiv-2501.05623».exists_isACOptimal_of_nonempty`,
  `Papers.«arxiv-2501.05623».twoBusGrid`, `Papers.«arxiv-2501.05623».twoBusDispatch`,
  `Papers.«arxiv-2501.05623».not_convex_acFeasibleSet_twoBusGrid`,
  `Papers.«arxiv-2501.05623».exists_isACOptimal_twoBusGrid`.

## Source correspondence

Formalizes the structural, physical, and geometric properties of Section II.A (`\label{eq:1}`,
`\label{eq:1a}`–`\label{eq:1n}`, lines 159–185) of `main.tex`:
- Convexity of the linear-conic operational core `\label{eq:1b}`–`\label{eq:1k}` (line 184):
  `convex_linearConicCoreSet`, `isClosed_linearConicCoreSet`, `convexOn_acObjective`.
- Nonconvexity of the quadratic lifting constraints `\label{eq:1l}`–`\label{eq:1n}` (line 184):
  `negateVoltages`, `not_convex_acFeasibleSet_of_pos_vMin`.
- Complex $\pi$-equivalent branch Ohm's law `\label{eq:1d}`–`\label{eq:1g}` and nodal power
  conservation `\label{eq:1b}`–`\label{eq:1c}`: `branchFromApparentPower_eq_mul_star_current`,
  `branchToApparentPower_eq_mul_star_current`, `branchActiveLoss_eq_gSeries_mul_normSq`,
  `sum_pGen_sub_sum_pDemand_eq`, `sum_qGen_sub_sum_qDemand_add_shunt_eq`,
  `exactVoltageLift_eq_polarLift`.
- Compactness and global existence for `\label{eq:1}`: `isClosed_acFeasibleSet`,
  `isCompact_acFeasibleSet`, `exists_isACOptimal_of_nonempty`, and `twoBusGrid` witness.
-/

@[expose] public section

namespace Papers.arxiv_2501_05623

/-! ### Convexity and closedness of the linear-conic operational core -/

section ConvexityAndClosedness

variable {N G E : Type*}

/-- Convexity of the nodal active power balance hyperplane intersection. -/
theorem convex_activePowerBalance [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    Convex ℝ {x : ACState N G E | IsActivePowerBalance grid x} := by
  intro x hx y hy a b _ _ hab i
  have hxi := hx i; have hyi := hy i
  simp only [ACState.add_pGen, ACState.smul_pGen, ACState.add_cDiag, ACState.smul_cDiag,
    ACState.add_pFr, ACState.smul_pFr, ACState.add_pTo, ACState.smul_pTo, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, nodalGenActive_add, nodalGenActive_smul,
    nodalBranchActiveOut_add, nodalBranchActiveOut_smul]
  calc
    a * nodalGenActive grid x.pGen i + b * nodalGenActive grid y.pGen i - grid.pDemand i -
        grid.gSh i * (a * x.cDiag i + b * y.cDiag i)
      = a * (nodalGenActive grid x.pGen i - grid.pDemand i - grid.gSh i * x.cDiag i) +
          b * (nodalGenActive grid y.pGen i - grid.pDemand i - grid.gSh i * y.cDiag i) +
          (a + b - 1) * grid.pDemand i := by ring
    _ = a * nodalBranchActiveOut grid x.pFr x.pTo i +
          b * nodalBranchActiveOut grid y.pFr y.pTo i := by rw [hxi, hyi, hab]; ring

/-- Closedness of the nodal active power balance constraint set. -/
theorem isClosed_activePowerBalance [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsClosed {x : ACState N G E | IsActivePowerBalance grid x} := by
  have hset : {x : ACState N G E | IsActivePowerBalance grid x} =
      ⋂ i : N, {x : ACState N G E |
        nodalGenActive grid x.pGen i - grid.pDemand i - grid.gSh i * x.cDiag i =
          nodalBranchActiveOut grid x.pFr x.pTo i} := by ext x; simp
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_eq ?_ (continuous_nodalBranchActiveOut grid i)
  exact (((continuous_nodalGenActive grid i).comp ACState.continuous_pGen).sub
    continuous_const).sub (continuous_const.mul (ACState.continuous_cDiag_apply i))

/-- Convexity of the nodal reactive power balance hyperplane intersection. -/
theorem convex_reactivePowerBalance [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    Convex ℝ {x : ACState N G E | IsReactivePowerBalance grid x} := by
  intro x hx y hy a b _ _ hab i
  have hxi := hx i; have hyi := hy i
  simp only [ACState.add_qGen, ACState.smul_qGen, ACState.add_cDiag, ACState.smul_cDiag,
    ACState.add_qFr, ACState.smul_qFr, ACState.add_qTo, ACState.smul_qTo, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, nodalGenReactive_add, nodalGenReactive_smul,
    nodalBranchReactiveOut_add, nodalBranchReactiveOut_smul]
  calc
    a * nodalGenReactive grid x.qGen i + b * nodalGenReactive grid y.qGen i - grid.qDemand i +
        grid.bSh i * (a * x.cDiag i + b * y.cDiag i)
      = a * (nodalGenReactive grid x.qGen i - grid.qDemand i + grid.bSh i * x.cDiag i) +
          b * (nodalGenReactive grid y.qGen i - grid.qDemand i + grid.bSh i * y.cDiag i) +
          (a + b - 1) * grid.qDemand i := by ring
    _ = a * nodalBranchReactiveOut grid x.qFr x.qTo i +
          b * nodalBranchReactiveOut grid y.qFr y.qTo i := by rw [hxi, hyi, hab]; ring

/-- Closedness of the nodal reactive power balance constraint set. -/
theorem isClosed_reactivePowerBalance [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsClosed {x : ACState N G E | IsReactivePowerBalance grid x} := by
  have hset : {x : ACState N G E | IsReactivePowerBalance grid x} =
      ⋂ i : N, {x : ACState N G E |
        nodalGenReactive grid x.qGen i - grid.qDemand i + grid.bSh i * x.cDiag i =
          nodalBranchReactiveOut grid x.qFr x.qTo i} := by ext x; simp
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_eq ?_ (continuous_nodalBranchReactiveOut grid i)
  exact (((continuous_nodalGenReactive grid i).comp ACState.continuous_qGen).sub
    continuous_const).add (continuous_const.mul (ACState.continuous_cDiag_apply i))

/-- Convexity of the linear branch power flow equations. -/
theorem convex_branchPowerFlow (grid : PowerGrid N G E) :
    Convex ℝ {x : ACState N G E | IsBranchPowerFlow grid x} := by
  rintro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b _ _ _
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · simp only [ACState.add_pFr, ACState.smul_pFr, ACState.add_cDiag, ACState.smul_cDiag,
      ACState.add_cBranch, ACState.smul_cBranch, ACState.add_sBranch, ACState.smul_sBranch,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx1 e, hy1 e, branchActiveFromVal_apply]; ring
  · simp only [ACState.add_pTo, ACState.smul_pTo, ACState.add_cDiag, ACState.smul_cDiag,
      ACState.add_cBranch, ACState.smul_cBranch, ACState.add_sBranch, ACState.smul_sBranch,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx2 e, hy2 e, branchActiveToVal_apply]; ring
  · simp only [ACState.add_qFr, ACState.smul_qFr, ACState.add_cDiag, ACState.smul_cDiag,
      ACState.add_cBranch, ACState.smul_cBranch, ACState.add_sBranch, ACState.smul_sBranch,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx3 e, hy3 e, branchReactiveFromVal_apply]; ring
  · simp only [ACState.add_qTo, ACState.smul_qTo, ACState.add_cDiag, ACState.smul_cDiag,
      ACState.add_cBranch, ACState.smul_cBranch, ACState.add_sBranch, ACState.smul_sBranch,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx4 e, hy4 e, branchReactiveToVal_apply]; ring

/-- Closedness of the linear branch power flow constraint set. -/
theorem isClosed_branchPowerFlow (grid : PowerGrid N G E) :
    IsClosed {x : ACState N G E | IsBranchPowerFlow grid x} := by
  have hset : {x : ACState N G E | IsBranchPowerFlow grid x} =
      (⋂ e : E, {x : ACState N G E |
        x.pFr e = branchActiveFromVal grid x.cDiag x.cBranch x.sBranch e}) ∩
      (⋂ e : E, {x : ACState N G E |
        x.pTo e = branchActiveToVal grid x.cDiag x.cBranch x.sBranch e}) ∩
      (⋂ e : E, {x : ACState N G E |
        x.qFr e = branchReactiveFromVal grid x.cDiag x.cBranch x.sBranch e}) ∩
      (⋂ e : E, {x : ACState N G E |
        x.qTo e = branchReactiveToVal grid x.cDiag x.cBranch x.sBranch e}) := by
    ext x; simp [and_assoc]
  rw [hset]
  refine (((isClosed_iInter fun e ↦ ?_).inter (isClosed_iInter fun e ↦ ?_)).inter
    (isClosed_iInter fun e ↦ ?_)).inter (isClosed_iInter fun e ↦ ?_)
  · simp only [branchActiveFromVal_apply]
    exact isClosed_eq (ACState.continuous_pFr_apply e)
      (((continuous_const.mul (ACState.continuous_cDiag_apply _)).sub
        (continuous_const.mul (ACState.continuous_cBranch_apply e))).add
        (continuous_const.mul (ACState.continuous_sBranch_apply e)))
  · simp only [branchActiveToVal_apply]
    exact isClosed_eq (ACState.continuous_pTo_apply e)
      (((continuous_const.mul (ACState.continuous_cDiag_apply _)).sub
        (continuous_const.mul (ACState.continuous_cBranch_apply e))).sub
        (continuous_const.mul (ACState.continuous_sBranch_apply e)))
  · simp only [branchReactiveFromVal_apply]
    exact isClosed_eq (ACState.continuous_qFr_apply e)
      (((continuous_const.mul (ACState.continuous_cDiag_apply _)).add
        (continuous_const.mul (ACState.continuous_sBranch_apply e))).add
        (continuous_const.mul (ACState.continuous_cBranch_apply e)))
  · simp only [branchReactiveToVal_apply]
    exact isClosed_eq (ACState.continuous_qTo_apply e)
      (((continuous_const.mul (ACState.continuous_cDiag_apply _)).sub
        (continuous_const.mul (ACState.continuous_sBranch_apply e))).add
        (continuous_const.mul (ACState.continuous_cBranch_apply e)))

/-- Convexity of the quadratic apparent-power thermal capacity constraints, proved via
`ProperCone.convex_quadraticDisk_fixedRadius`. -/
theorem convex_thermalBounded (grid : PowerGrid N G E) :
    Convex ℝ {x : ACState N G E | IsThermalBounded grid x} := by
  intro x hx y hy a b ha hb hab e
  obtain ⟨hxFr, hxTo⟩ := hx e; obtain ⟨hyFr, hyTo⟩ := hy e
  have hd := ProperCone.convex_quadraticDisk_fixedRadius (abs_nonneg (grid.sMax e))
  rw [sq_abs] at hd
  exact ⟨hd (x := (x.pFr e, x.qFr e)) hxFr (y := (y.pFr e, y.qFr e)) hyFr ha hb hab,
    hd (x := (x.pTo e, x.qTo e)) hxTo (y := (y.pTo e, y.qTo e)) hyTo ha hb hab⟩

/-- Closedness of the apparent-power thermal capacity constraint set. -/
theorem isClosed_thermalBounded (grid : PowerGrid N G E) :
    IsClosed {x : ACState N G E | IsThermalBounded grid x} := by
  have hset : {x : ACState N G E | IsThermalBounded grid x} =
      (⋂ e : E, {x : ACState N G E | x.pFr e ^ 2 + x.qFr e ^ 2 ≤ grid.sMax e ^ 2}) ∩
      (⋂ e : E, {x : ACState N G E | x.pTo e ^ 2 + x.qTo e ^ 2 ≤ grid.sMax e ^ 2}) := by
    ext x; simp [forall_and]
  rw [hset]
  exact (isClosed_iInter fun e ↦ isClosed_le
      (((ACState.continuous_pFr_apply e).pow 2).add ((ACState.continuous_qFr_apply e).pow 2))
      continuous_const).inter
    (isClosed_iInter fun e ↦ isClosed_le
      (((ACState.continuous_pTo_apply e).pow 2).add ((ACState.continuous_qTo_apply e).pow 2))
      continuous_const)

/-- Convexity of the squared nodal voltage magnitude box constraints. -/
theorem convex_voltageMagBounded (grid : PowerGrid N G E) :
    Convex ℝ {x : ACState N G E | IsVoltageMagBounded grid x} :=
  fun _ hx _ hy _ _ ha hb hab i ↦ (convex_Icc (grid.vMin i ^ 2) (grid.vMax i ^ 2))
    (hx i) (hy i) ha hb hab

/-- Closedness of the squared nodal voltage magnitude box constraints. -/
theorem isClosed_voltageMagBounded (grid : PowerGrid N G E) :
    IsClosed {x : ACState N G E | IsVoltageMagBounded grid x} := by
  have hset : {x : ACState N G E | IsVoltageMagBounded grid x} =
      ⋂ i : N, (fun x : ACState N G E ↦ x.cDiag i) ⁻¹'
        Set.Icc (grid.vMin i ^ 2) (grid.vMax i ^ 2) := by ext x; simp
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (ACState.continuous_cDiag_apply i)

/-- Convexity of the active power generation box constraints. -/
theorem convex_activeGenBounded (grid : PowerGrid N G E) :
    Convex ℝ {x : ACState N G E | IsActiveGenBounded grid x} :=
  fun _ hx _ hy _ _ ha hb hab k ↦ (convex_Icc (grid.pMin k) (grid.pMax k)) (hx k) (hy k) ha hb hab

/-- Closedness of the active power generation box constraints. -/
theorem isClosed_activeGenBounded (grid : PowerGrid N G E) :
    IsClosed {x : ACState N G E | IsActiveGenBounded grid x} := by
  have hset : {x : ACState N G E | IsActiveGenBounded grid x} =
      ⋂ k : G, (fun x : ACState N G E ↦ x.pGen k) ⁻¹' Set.Icc (grid.pMin k) (grid.pMax k) := by
    ext x; simp
  rw [hset]
  exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (ACState.continuous_pGen_apply k)

/-- Convexity of the reactive power generation box constraints. -/
theorem convex_reactiveGenBounded (grid : PowerGrid N G E) :
    Convex ℝ {x : ACState N G E | IsReactiveGenBounded grid x} :=
  fun _ hx _ hy _ _ ha hb hab k ↦ (convex_Icc (grid.qMin k) (grid.qMax k)) (hx k) (hy k) ha hb hab

/-- Closedness of the reactive power generation box constraints. -/
theorem isClosed_reactiveGenBounded (grid : PowerGrid N G E) :
    IsClosed {x : ACState N G E | IsReactiveGenBounded grid x} := by
  have hset : {x : ACState N G E | IsReactiveGenBounded grid x} =
      ⋂ k : G, (fun x : ACState N G E ↦ x.qGen k) ⁻¹' Set.Icc (grid.qMin k) (grid.qMax k) := by
    ext x; simp
  rw [hset]
  exact isClosed_iInter fun k ↦ isClosed_Icc.preimage (ACState.continuous_qGen_apply k)

/-- Convexity of `branchOperationalCoreSet grid`. -/
theorem convex_branchOperationalCoreSet (grid : PowerGrid N G E) :
    Convex ℝ (branchOperationalCoreSet grid) :=
  (convex_branchPowerFlow grid).inter ((convex_thermalBounded grid).inter
    ((convex_voltageMagBounded grid).inter
      ((convex_activeGenBounded grid).inter (convex_reactiveGenBounded grid))))

/-- Closedness of `branchOperationalCoreSet grid`. -/
theorem isClosed_branchOperationalCoreSet (grid : PowerGrid N G E) :
    IsClosed (branchOperationalCoreSet grid) :=
  (isClosed_branchPowerFlow grid).inter ((isClosed_thermalBounded grid).inter
    ((isClosed_voltageMagBounded grid).inter
      ((isClosed_activeGenBounded grid).inter (isClosed_reactiveGenBounded grid))))

/-- Convexity of `activeOperationalCoreSet grid`. -/
theorem convex_activeOperationalCoreSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    Convex ℝ (activeOperationalCoreSet grid) :=
  (convex_activePowerBalance grid).inter (convex_branchOperationalCoreSet grid)

/-- Closedness of `activeOperationalCoreSet grid`. -/
theorem isClosed_activeOperationalCoreSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsClosed (activeOperationalCoreSet grid) :=
  (isClosed_activePowerBalance grid).inter (isClosed_branchOperationalCoreSet grid)

/-- Convexity of `reactiveOperationalCoreSet grid`. -/
theorem convex_reactiveOperationalCoreSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    Convex ℝ (reactiveOperationalCoreSet grid) :=
  (convex_reactivePowerBalance grid).inter (convex_branchOperationalCoreSet grid)

/-- Closedness of `reactiveOperationalCoreSet grid`. -/
theorem isClosed_reactiveOperationalCoreSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsClosed (reactiveOperationalCoreSet grid) :=
  (isClosed_reactivePowerBalance grid).inter (isClosed_branchOperationalCoreSet grid)

/-- **Convexity of the linear-conic operational core**: all nonconvexities of the lifted
rectangular AC-OPF problem reside exclusively in `IsExactVoltageLift`. -/
theorem convex_linearConicCoreSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    Convex ℝ (linearConicCoreSet grid) :=
  (convex_activePowerBalance grid).inter
    ((convex_reactivePowerBalance grid).inter (convex_branchOperationalCoreSet grid))

/-- **Closedness of the linear-conic operational core**. -/
theorem isClosed_linearConicCoreSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsClosed (linearConicCoreSet grid) :=
  (isClosed_activePowerBalance grid).inter
    ((isClosed_reactivePowerBalance grid).inter (isClosed_branchOperationalCoreSet grid))

/-- Convexity of `acObjective` on any convex subset `S` where each unit cost is convex. -/
theorem convexOn_acObjective [Fintype G] {grid : PowerGrid N G E}
    {S : Set (ACState N G E)} (hS : Convex ℝ S)
    (hcost : ∀ k : G, ConvexOn ℝ (Set.Icc (grid.pMin k) (grid.pMax k)) (grid.genCost k))
    (hgen : ∀ x ∈ S, IsActiveGenBounded grid x) :
    ConvexOn ℝ S (acObjective grid) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [acObjective_apply, ACState.add_pGen, ACState.smul_pGen, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ (hcost k).2 (hgen x hx k) (hgen y hy k) ha hb hab

end ConvexityAndClosedness

/-! ### Complex $\pi$-equivalent Ohm's law, Jabr polar lifting, and loss conservation -/

section ComplexOhmAndPolarLift

variable {N G E : Type*}

/-- Complex nodal voltage phasor `V_i = v_i^re + j v_i^im`. -/
def busComplexVoltage (x : ACState N G E) (i : N) : ℂ := ⟨x.vRe i, x.vIm i⟩
lemma busComplexVoltage_def :
    busComplexVoltage (N := N) (G := G) (E := E) = fun x i ↦ ⟨x.vRe i, x.vIm i⟩ := rfl
@[simp, grind =] lemma busComplexVoltage_re (x : ACState N G E) (i : N) :
    (busComplexVoltage x i).re = x.vRe i := rfl
@[simp, grind =] lemma busComplexVoltage_im (x : ACState N G E) (i : N) :
    (busComplexVoltage x i).im = x.vIm i := rfl
@[simp, grind =] theorem normSq_busComplexVoltage (x : ACState N G E) (i : N) :
    Complex.normSq (busComplexVoltage x i) = x.vRe i ^ 2 + x.vIm i ^ 2 := by
  rw [Complex.normSq_apply]; simp [sq]

/-- Complex squared-modulus characterization of `IsDiagVoltageLift`. -/
theorem isDiagVoltageLift_iff_normSq (x : ACState N G E) :
    IsDiagVoltageLift x ↔ ∀ i : N, x.cDiag i = Complex.normSq (busComplexVoltage x i) := by
  simp [isDiagVoltageLift_iff]

/-- Complex Hermitian inner-product characterization of `IsCosVoltageLift ∧ IsSinVoltageLift`. -/
theorem isCosSinVoltageLift_iff_mul_star (grid : PowerGrid N G E) (x : ACState N G E) :
    (IsCosVoltageLift grid x ∧ IsSinVoltageLift grid x) ↔
      ∀ e : E, (⟨x.cBranch e, -x.sBranch e⟩ : ℂ) =
        busComplexVoltage x (grid.busFrom e) * star (busComplexVoltage x (grid.busTo e)) := by
  rw [isCosVoltageLift_iff, isSinVoltageLift_iff, ← forall_and]
  refine forall_congr' fun e ↦ ?_
  rw [Complex.ext_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    busComplexVoltage_re, busComplexVoltage_im]
  constructor <;> rintro ⟨hc, hs⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma polar_vRe_sq_add_vIm_sq (v θ : ℝ) :
    (v * Real.cos θ) ^ 2 + (v * Real.sin θ) ^ 2 = ProperCone.polarLiftDiag v := by
  rw [ProperCone.polarLiftDiag_apply, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

private lemma polar_vRe_vIm_cos (v₁ v₂ θ₁ θ₂ : ℝ) :
    (v₁ * Real.cos θ₁) * (v₂ * Real.cos θ₂) + (v₁ * Real.sin θ₁) * (v₂ * Real.sin θ₂) =
      ProperCone.polarLiftCos v₁ v₂ θ₁ θ₂ := by
  rw [ProperCone.polarLiftCos_apply, Real.cos_sub]; ring

private lemma polar_vRe_vIm_sin (v₁ v₂ θ₁ θ₂ : ℝ) :
    (v₁ * Real.cos θ₁) * (v₂ * Real.sin θ₂) - (v₂ * Real.cos θ₂) * (v₁ * Real.sin θ₁) =
      ProperCone.polarLiftSin v₁ v₂ θ₁ θ₂ := by
  rw [ProperCone.polarLiftSin_apply, Real.sin_sub]; ring

/-- **Polar-to-rectangular Jabr lifting bridge**. -/
theorem exactVoltageLift_eq_polarLift {grid : PowerGrid N G E} {x : ACState N G E}
    {vMag theta : N → ℝ} (hlift : IsExactVoltageLift grid x)
    (hvRe : ∀ i : N, x.vRe i = vMag i * Real.cos (theta i))
    (hvIm : ∀ i : N, x.vIm i = vMag i * Real.sin (theta i)) :
    (∀ i : N, x.cDiag i = ProperCone.polarLiftDiag (vMag i)) ∧
      (∀ e : E, x.cBranch e = ProperCone.polarLiftCos
        (vMag (grid.busFrom e)) (vMag (grid.busTo e))
        (theta (grid.busFrom e)) (theta (grid.busTo e))) ∧
      (∀ e : E, x.sBranch e = ProperCone.polarLiftSin
        (vMag (grid.busFrom e)) (vMag (grid.busTo e))
        (theta (grid.busFrom e)) (theta (grid.busTo e))) :=
  ⟨fun i ↦ by rw [hlift.1 i, hvRe i, hvIm i, polar_vRe_sq_add_vIm_sq],
   fun e ↦ by rw [hlift.2.1 e, hvRe, hvRe, hvIm, hvIm, polar_vRe_vIm_cos],
   fun e ↦ by rw [hlift.2.2 e, hvRe, hvIm, hvRe, hvIm, polar_vRe_vIm_sin]⟩

theorem cDiag_nonneg_of_isDiagVoltageLift {x : ACState N G E}
    (h : IsDiagVoltageLift x) (i : N) : 0 ≤ x.cDiag i := by rw [h i]; positivity

/-- **Lagrange quadratic consistency identity**: `c_{ij}^2 + s_{ij}^2 = c_{ii} c_{jj}`. -/
theorem cBranch_sq_add_sBranch_sq_of_isExactVoltageLift {grid : PowerGrid N G E}
    {x : ACState N G E} (hlift : IsExactVoltageLift grid x) (e : E) :
    x.cBranch e ^ 2 + x.sBranch e ^ 2 =
      x.cDiag (grid.busFrom e) * x.cDiag (grid.busTo e) := by
  rw [hlift.2.1 e, hlift.2.2 e, hlift.1 (grid.busFrom e), hlift.1 (grid.busTo e)]; ring

/-- Exact voltage lifts embed into `ProperCone.rotatedSecondOrderCone` via
`ProperCone.polarLiftVec`. -/
theorem polarLiftVec_mem_rotatedSecondOrderCone_of_isExactVoltageLift
    {grid : PowerGrid N G E} {x : ACState N G E}
    (hlift : IsExactVoltageLift grid x) (e : E) :
    ProperCone.polarLiftVec (x.cBranch e) (x.sBranch e)
        (x.cDiag (grid.busFrom e)) (x.cDiag (grid.busTo e)) ∈
      ProperCone.rotatedSecondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [ProperCone.mem_rotatedSecondOrderCone_polarLiftVec_iff]
  exact ⟨cDiag_nonneg_of_isDiagVoltageLift hlift.1 _,
    cDiag_nonneg_of_isDiagVoltageLift hlift.1 _,
    (cBranch_sq_add_sBranch_sq_of_isExactVoltageLift hlift e).le⟩

/-- Complex series admittance `Y_{ij}^s = G_{ij} + j B_{ij}` of branch `e`. -/
def branchSeriesAdmittance (grid : PowerGrid N G E) (e : E) : ℂ :=
  ⟨grid.gSeries e, grid.bSeries e⟩

/-- Complex per-end line-charging shunt admittance `Y_{ij}^sh = j B_{ij}^sh` of branch `e`. -/
def branchShuntAdmittance (grid : PowerGrid N G E) (e : E) : ℂ :=
  ⟨0, grid.bLineSh e⟩

/-- Complex current `I_{ij}` entering branch `e = (i, j)` from its sending bus `i`. -/
noncomputable def branchFromCurrent (grid : PowerGrid N G E) (x : ACState N G E) (e : E) : ℂ :=
  ((branchSeriesAdmittance grid e + branchShuntAdmittance grid e) / (grid.tap e : ℂ) ^ 2) *
      busComplexVoltage x (grid.busFrom e) -
    (branchSeriesAdmittance grid e / (grid.tap e : ℂ)) * busComplexVoltage x (grid.busTo e)

/-- Complex current `I_{ji}` entering branch `e = (i, j)` from its receiving bus `j`. -/
noncomputable def branchToCurrent (grid : PowerGrid N G E) (x : ACState N G E) (e : E) : ℂ :=
  (branchSeriesAdmittance grid e + branchShuntAdmittance grid e) *
      busComplexVoltage x (grid.busTo e) -
    (branchSeriesAdmittance grid e / (grid.tap e : ℂ)) * busComplexVoltage x (grid.busFrom e)

/-- **Sending-end complex apparent power Ohm's law**: `p_{ij} + j q_{ij} = V_i * conj(I_{ij})`. -/
theorem branchFromApparentPower_eq_mul_star_current {grid : PowerGrid N G E} {x : ACState N G E}
    (hflow : IsBranchPowerFlow grid x) (hlift : IsExactVoltageLift grid x)
    {e : E} (htap : grid.tap e ≠ 0) :
    (⟨x.pFr e, x.qFr e⟩ : ℂ) =
      busComplexVoltage x (grid.busFrom e) * star (branchFromCurrent grid x e) := by
  have hdiv1 : ∀ z : ℂ, z / (grid.tap e : ℂ) = z * (((grid.tap e)⁻¹ : ℝ) : ℂ) := by
    intro z; rw [div_eq_mul_inv, Complex.ofReal_inv]
  have hdiv2 : ∀ z : ℂ, z / (grid.tap e : ℂ) ^ 2 = z * (((grid.tap e ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro z; rw [div_eq_mul_inv, ← Complex.ofReal_pow, Complex.ofReal_inv]
  apply Complex.ext
  · simp only [branchFromCurrent, branchSeriesAdmittance, branchShuntAdmittance, hdiv1, hdiv2,
      hflow.1 e, branchActiveFromVal_apply, hlift.1 (grid.busFrom e), hlift.2.1 e, hlift.2.2 e,
      busComplexVoltage, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    field_simp [htap]; ring
  · simp only [branchFromCurrent, branchSeriesAdmittance, branchShuntAdmittance, hdiv1, hdiv2,
      hflow.2.2.1 e, branchReactiveFromVal_apply, hlift.1 (grid.busFrom e), hlift.2.1 e,
      hlift.2.2 e, busComplexVoltage, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    field_simp [htap]; ring

/-- **Receiving-end complex apparent power Ohm's law**: `p_{ji} + j q_{ji} = V_j * conj(I_{ji})`. -/
theorem branchToApparentPower_eq_mul_star_current {grid : PowerGrid N G E} {x : ACState N G E}
    (hflow : IsBranchPowerFlow grid x) (hlift : IsExactVoltageLift grid x)
    {e : E} (htap : grid.tap e ≠ 0) :
    (⟨x.pTo e, x.qTo e⟩ : ℂ) =
      busComplexVoltage x (grid.busTo e) * star (branchToCurrent grid x e) := by
  have hdiv1 : ∀ z : ℂ, z / (grid.tap e : ℂ) = z * (((grid.tap e)⁻¹ : ℝ) : ℂ) := by
    intro z; rw [div_eq_mul_inv, Complex.ofReal_inv]
  apply Complex.ext
  · simp only [branchToCurrent, branchSeriesAdmittance, branchShuntAdmittance, hdiv1,
      hflow.2.1 e, branchActiveToVal_apply, hlift.1 (grid.busTo e), hlift.2.1 e, hlift.2.2 e,
      busComplexVoltage, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    field_simp [htap]; ring
  · simp only [branchToCurrent, branchSeriesAdmittance, branchShuntAdmittance, hdiv1,
      hflow.2.2.2 e, branchReactiveToVal_apply, hlift.1 (grid.busTo e), hlift.2.1 e,
      hlift.2.2 e, busComplexVoltage, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    field_simp [htap]; ring

/-- **Branch active power loss identity**: `p_{ij} + p_{ji} = G_{ij} |V_i / T_{ij} - V_j|^2`. -/
theorem branchActiveLoss_eq_gSeries_mul_normSq {grid : PowerGrid N G E} {x : ACState N G E}
    (hflow : IsBranchPowerFlow grid x) (hlift : IsExactVoltageLift grid x)
    {e : E} (htap : grid.tap e ≠ 0) :
    x.pFr e + x.pTo e =
      grid.gSeries e * Complex.normSq
        (busComplexVoltage x (grid.busFrom e) / (grid.tap e : ℂ) -
          busComplexVoltage x (grid.busTo e)) := by
  have hdiv : busComplexVoltage x (grid.busFrom e) / (grid.tap e : ℂ) =
      busComplexVoltage x (grid.busFrom e) * (((grid.tap e)⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, Complex.ofReal_inv]
  rw [hdiv, Complex.normSq_apply, hflow.1 e, hflow.2.1 e, branchActiveFromVal_apply,
    branchActiveToVal_apply, hlift.1 (grid.busFrom e), hlift.1 (grid.busTo e), hlift.2.1 e]
  simp only [busComplexVoltage, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp [htap]; ring

theorem branchActiveLoss_nonneg {grid : PowerGrid N G E} {x : ACState N G E}
    (hflow : IsBranchPowerFlow grid x) (hlift : IsExactVoltageLift grid x)
    {e : E} (htap : grid.tap e ≠ 0) (hg : 0 ≤ grid.gSeries e) :
    0 ≤ x.pFr e + x.pTo e := by
  rw [branchActiveLoss_eq_gSeries_mul_normSq hflow hlift htap]
  exact mul_nonneg hg (Complex.normSq_nonneg _)

/-- **Network-wide active power conservation**. -/
theorem sum_pGen_sub_sum_pDemand_eq [Fintype N] [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {x : ACState N G E} (hbal : IsActivePowerBalance grid x) :
    (∑ k : G, x.pGen k) - (∑ i : N, grid.pDemand i) =
      (∑ i : N, grid.gSh i * x.cDiag i) + ∑ e : E, (x.pFr e + x.pTo e) := by
  have hsum : ∑ i : N, (nodalGenActive grid x.pGen i - grid.pDemand i -
      grid.gSh i * x.cDiag i) = ∑ i : N, nodalBranchActiveOut grid x.pFr x.pTo i :=
    Finset.sum_congr rfl fun i _ ↦ hbal i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_nodalGenActive,
    sum_nodalBranchActiveOut] at hsum
  linarith

/-- **Network-wide reactive power conservation**. -/
theorem sum_qGen_sub_sum_qDemand_add_shunt_eq [Fintype N] [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {x : ACState N G E} (hbal : IsReactivePowerBalance grid x) :
    (∑ k : G, x.qGen k) - (∑ i : N, grid.qDemand i) + (∑ i : N, grid.bSh i * x.cDiag i) =
      ∑ e : E, (x.qFr e + x.qTo e) := by
  have hsum : ∑ i : N, (nodalGenReactive grid x.qGen i - grid.qDemand i +
      grid.bSh i * x.cDiag i) = ∑ i : N, nodalBranchReactiveOut grid x.qFr x.qTo i :=
    Finset.sum_congr rfl fun i _ ↦ hbal i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_nodalGenReactive,
    sum_nodalBranchReactiveOut] at hsum
  exact hsum

end ComplexOhmAndPolarLift

/-! ### Voltage sign-reversal symmetry, nonconvexity, compactness, and global attainment -/

section NonconvexityAndCompactness

variable {N G E : Type*}

/-- Global voltage sign-reversal involution negating `(vRe, vIm)`. -/
def negateVoltages (x : ACState N G E) : ACState N G E :=
  { x with vRe := -x.vRe, vIm := -x.vIm }
lemma negateVoltages_def :
    negateVoltages (N := N) (G := G) (E := E) = fun x ↦ { x with vRe := -x.vRe, vIm := -x.vIm } :=
  rfl

@[simp, grind =] lemma negateVoltages_pGen (x : ACState N G E) : (negateVoltages x).pGen = x.pGen :=
  rfl
@[simp, grind =] lemma negateVoltages_qGen (x : ACState N G E) : (negateVoltages x).qGen = x.qGen :=
  rfl
@[simp, grind =] lemma negateVoltages_pFr (x : ACState N G E) :
    (negateVoltages x).pFr = x.pFr := rfl
@[simp, grind =] lemma negateVoltages_qFr (x : ACState N G E) :
    (negateVoltages x).qFr = x.qFr := rfl
@[simp, grind =] lemma negateVoltages_pTo (x : ACState N G E) :
    (negateVoltages x).pTo = x.pTo := rfl
@[simp, grind =] lemma negateVoltages_qTo (x : ACState N G E) :
    (negateVoltages x).qTo = x.qTo := rfl
@[simp, grind =] lemma negateVoltages_cDiag (x : ACState N G E) :
    (negateVoltages x).cDiag = x.cDiag := rfl
@[simp, grind =] lemma negateVoltages_cBranch (x : ACState N G E) :
    (negateVoltages x).cBranch = x.cBranch := rfl
@[simp, grind =] lemma negateVoltages_sBranch (x : ACState N G E) :
    (negateVoltages x).sBranch = x.sBranch := rfl
@[simp, grind =] lemma negateVoltages_vRe (x : ACState N G E) : (negateVoltages x).vRe = -x.vRe :=
  rfl
@[simp, grind =] lemma negateVoltages_vIm (x : ACState N G E) : (negateVoltages x).vIm = -x.vIm :=
  rfl
@[simp, grind =] theorem negateVoltages_negateVoltages (x : ACState N G E) :
    negateVoltages (negateVoltages x) = x := by ext <;> simp
@[fun_prop] theorem continuous_negateVoltages :
    Continuous (negateVoltages (N := N) (G := G) (E := E)) :=
  ACState.continuous_mk ACState.continuous_pGen ACState.continuous_qGen
    ACState.continuous_pFr ACState.continuous_qFr ACState.continuous_pTo ACState.continuous_qTo
    ACState.continuous_cDiag ACState.continuous_cBranch ACState.continuous_sBranch
    ACState.continuous_vRe.neg ACState.continuous_vIm.neg

@[simp, grind =] theorem acObjective_negateVoltages [Fintype G]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    acObjective grid (negateVoltages x) = acObjective grid x := rfl
@[grind =] theorem isLinearConicCore_negateVoltages_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsLinearConicCore grid (negateVoltages x) ↔ IsLinearConicCore grid x := Iff.rfl
@[grind =] theorem isExactVoltageLift_negateVoltages_iff
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsExactVoltageLift grid (negateVoltages x) ↔ IsExactVoltageLift grid x := by
  simp only [isExactVoltageLift_iff, isDiagVoltageLift_iff, isCosVoltageLift_iff,
    isSinVoltageLift_iff, negateVoltages_cDiag, negateVoltages_cBranch, negateVoltages_sBranch,
    negateVoltages_vRe, negateVoltages_vIm, Pi.neg_apply, neg_sq, neg_mul_neg]
@[grind =] theorem isACFeasible_negateVoltages_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    IsACFeasible grid (negateVoltages x) ↔ IsACFeasible grid x := by simp [isACFeasible_iff]
@[grind =] theorem mem_acFeasibleSet_negateVoltages_iff [Fintype G] [Fintype E]
    (grid : PowerGrid N G E) (x : ACState N G E) :
    negateVoltages x ∈ acFeasibleSet grid ↔ x ∈ acFeasibleSet grid :=
  isACFeasible_negateVoltages_iff grid x

/-- **Nonconvexity of the AC-OPF feasible region**: whenever `x ∈ acFeasibleSet grid` and
`grid.vMin i ≠ 0`, the midpoint between `x` and `negateVoltages x` violates `IsDiagVoltageLift`. -/
theorem not_convex_acFeasibleSet_of_ne_zero_vMin [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} {x : ACState N G E} (hx : x ∈ acFeasibleSet grid)
    {i : N} (hv : grid.vMin i ≠ 0) :
    ¬ Convex ℝ (acFeasibleSet grid) := by
  intro hconv
  have hneg : negateVoltages x ∈ acFeasibleSet grid :=
    (mem_acFeasibleSet_negateVoltages_iff grid x).mpr hx
  have hmid : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • negateVoltages x) ∈ acFeasibleSet grid :=
    hconv hx hneg (by norm_num) (by norm_num) (by norm_num)
  have hdiag := hmid.2.1 i
  simp only [ACState.add_cDiag, ACState.smul_cDiag, ACState.add_vRe, ACState.smul_vRe,
    ACState.add_vIm, ACState.smul_vIm, negateVoltages_cDiag, negateVoltages_vRe,
    negateVoltages_vIm, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hdiag
  have hpos : 0 < grid.vMin i ^ 2 := sq_pos_of_ne_zero hv
  have hle : grid.vMin i ^ 2 ≤ x.cDiag i := (hx.1.2.2.2.2.1 i).1
  linarith

theorem not_convex_acFeasibleSet_of_pos_vMin [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} (hne : (acFeasibleSet grid).Nonempty)
    (hv : ∃ i : N, 0 < grid.vMin i) :
    ¬ Convex ℝ (acFeasibleSet grid) := by
  obtain ⟨x, hx⟩ := hne; obtain ⟨i, hi⟩ := hv
  exact not_convex_acFeasibleSet_of_ne_zero_vMin hx hi.ne'

/-- Closedness of the exact quadratic voltage lifting manifold `{x | IsExactVoltageLift grid x}`. -/
theorem isClosed_exactVoltageLift (grid : PowerGrid N G E) :
    IsClosed {x : ACState N G E | IsExactVoltageLift grid x} := by
  have hset : {x : ACState N G E | IsExactVoltageLift grid x} =
      (⋂ i : N, {x : ACState N G E | x.cDiag i = x.vRe i ^ 2 + x.vIm i ^ 2}) ∩
      (⋂ e : E, {x : ACState N G E |
        x.cBranch e = x.vRe (grid.busFrom e) * x.vRe (grid.busTo e) +
          x.vIm (grid.busFrom e) * x.vIm (grid.busTo e)}) ∩
      (⋂ e : E, {x : ACState N G E |
        x.sBranch e = x.vRe (grid.busFrom e) * x.vIm (grid.busTo e) -
          x.vRe (grid.busTo e) * x.vIm (grid.busFrom e)}) := by ext x; simp [and_assoc]
  rw [hset]
  refine ((isClosed_iInter fun i ↦ isClosed_eq (ACState.continuous_cDiag_apply i)
      (((ACState.continuous_vRe_apply i).pow 2).add ((ACState.continuous_vIm_apply i).pow 2))).inter
    (isClosed_iInter fun e ↦ isClosed_eq (ACState.continuous_cBranch_apply e)
      (((ACState.continuous_vRe_apply _).mul (ACState.continuous_vRe_apply _)).add
        ((ACState.continuous_vIm_apply _).mul (ACState.continuous_vIm_apply _))))).inter
    (isClosed_iInter fun e ↦ isClosed_eq (ACState.continuous_sBranch_apply e)
      (((ACState.continuous_vRe_apply _).mul (ACState.continuous_vIm_apply _)).sub
        ((ACState.continuous_vRe_apply _).mul (ACState.continuous_vIm_apply _))))

/-- **Unconditional closedness of `acFeasibleSet grid`**. -/
theorem isClosed_acFeasibleSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsClosed (acFeasibleSet grid) :=
  (isClosed_linearConicCoreSet grid).inter (isClosed_exactVoltageLift grid)

private lemma mem_Icc_neg_abs_of_sq_add_sq_le {a b r : ℝ} (h : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    a ∈ Set.Icc (-|r|) |r| ∧ b ∈ Set.Icc (-|r|) |r| :=
  ⟨abs_le.mp (sq_le_sq.mp (by linarith [sq_nonneg b])),
   abs_le.mp (sq_le_sq.mp (by linarith [sq_nonneg a]))⟩

/-- **Unconditional compactness of `acFeasibleSet grid`**. -/
theorem isCompact_acFeasibleSet [Fintype G] [Fintype E] (grid : PowerGrid N G E) :
    IsCompact (acFeasibleSet grid) := by
  let cBnd : E → ℝ := fun e ↦ |grid.vMax (grid.busFrom e) * grid.vMax (grid.busTo e)|
  let boxCoord : Set (ACStateCoord N G E) :=
    (Set.univ.pi fun k : G ↦ Set.Icc (grid.pMin k) (grid.pMax k)) ×ˢ
    ((Set.univ.pi fun k : G ↦ Set.Icc (grid.qMin k) (grid.qMax k)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-|grid.sMax e|) |grid.sMax e|) ×ˢ
    ((Set.univ.pi fun i : N ↦ Set.Icc (grid.vMin i ^ 2) (grid.vMax i ^ 2)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
    ((Set.univ.pi fun e : E ↦ Set.Icc (-cBnd e) (cBnd e)) ×ˢ
    ((Set.univ.pi fun i : N ↦ Set.Icc (-|grid.vMax i|) |grid.vMax i|) ×ˢ
      (Set.univ.pi fun i : N ↦ Set.Icc (-|grid.vMax i|) |grid.vMax i|))))))))))
  have hbox_compact : IsCompact boxCoord :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))))))))))
  have hbox_state : IsCompact ((ACState.homeomorph N G E).symm '' boxCoord) :=
    hbox_compact.image (ACState.homeomorph N G E).symm.continuous
  refine hbox_state.of_isClosed_subset (isClosed_acFeasibleSet grid) fun x hx ↦ ?_
  refine ⟨ACState.homeomorph N G E x, ?_, (ACState.homeomorph N G E).symm_apply_apply x⟩
  obtain ⟨⟨_, _, _, htherm, hvmag, hpgen, hqgen⟩, hlift⟩ := hx
  have hv_bnd : ∀ i : N, x.vRe i ∈ Set.Icc (-|grid.vMax i|) |grid.vMax i| ∧
      x.vIm i ∈ Set.Icc (-|grid.vMax i|) |grid.vMax i| := fun i ↦
    mem_Icc_neg_abs_of_sq_add_sq_le (by linarith [hlift.1 i, (hvmag i).2])
  have hcs_bnd : ∀ e : E, x.cBranch e ∈ Set.Icc (-cBnd e) (cBnd e) ∧
      x.sBranch e ∈ Set.Icc (-cBnd e) (cBnd e) := by
    intro e
    refine mem_Icc_neg_abs_of_sq_add_sq_le ?_
    rw [cBranch_sq_add_sBranch_sq_of_isExactVoltageLift hlift e]
    have hc2 := cDiag_nonneg_of_isDiagVoltageLift hlift.1 (grid.busTo e)
    have hmul : x.cDiag (grid.busFrom e) * x.cDiag (grid.busTo e) ≤
        grid.vMax (grid.busFrom e) ^ 2 * grid.vMax (grid.busTo e) ^ 2 :=
      mul_le_mul (hvmag (grid.busFrom e)).2 (hvmag (grid.busTo e)).2 hc2 (sq_nonneg _)
    have hcb : cBnd e ^ 2 = grid.vMax (grid.busFrom e) ^ 2 * grid.vMax (grid.busTo e) ^ 2 := by
      dsimp only [cBnd]; rw [sq_abs, mul_pow]
    linarith [hmul, hcb]
  exact ⟨fun k _ ↦ hpgen k, fun k _ ↦ hqgen k,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le (htherm e).1).1,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le (htherm e).1).2,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le (htherm e).2).1,
    fun e _ ↦ (mem_Icc_neg_abs_of_sq_add_sq_le (htherm e).2).2,
    fun i _ ↦ hvmag i,
    fun e _ ↦ (hcs_bnd e).1, fun e _ ↦ (hcs_bnd e).2,
    fun i _ ↦ (hv_bnd i).1, fun i _ ↦ (hv_bnd i).2⟩

/-- Continuity of `acObjective grid` on `acFeasibleSet grid`. -/
theorem continuousOn_acObjective_acFeasibleSet [Fintype G] [Fintype E]
    {grid : PowerGrid N G E}
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ContinuousOn (acObjective grid) (acFeasibleSet grid) := by
  rw [acObjective_def]
  refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
  exact (hcost k).comp (ACState.continuous_pGen_apply k).continuousOn
    fun x hx ↦ hx.1.2.2.2.2.2.1 k

/-- **Global attainment of the AC-OPF problem**. -/
theorem exists_isACOptimal_of_nonempty [Fintype G] [Fintype E]
    {grid : PowerGrid N G E} (hne : (acFeasibleSet grid).Nonempty)
    (hcost : ∀ k : G, ContinuousOn (grid.genCost k) (Set.Icc (grid.pMin k) (grid.pMax k))) :
    ∃ xStar : ACState N G E, IsACOptimal grid xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ :=
    (isCompact_acFeasibleSet grid).exists_isMinOn hne
      (continuousOn_acObjective_acFeasibleSet hcost)
  exact ⟨xStar, hxStar, fun x hx ↦ hmin hx⟩

/-! ### Non-vacuity and unconditional nonconvexity witness on a two-bus AC transmission grid -/

/-- Concrete two-bus resistive-inductive AC network witness. -/
noncomputable def twoBusGrid : PowerGrid (Fin 2) Unit Unit where
  genBus _ := 0
  busFrom _ := 0
  busTo _ := 1
  gSh _ := 0
  bSh _ := 0
  pDemand i := if i = 0 then 0 else 6 / 25
  qDemand i := if i = 0 then 0 else -(8 / 25)
  vMin _ := 9 / 10
  vMax _ := 11 / 10
  gSeries _ := 1
  bSeries _ := -1
  bLineSh _ := 0
  tap _ := 1
  sMax _ := 2
  pMin _ := 0
  pMax _ := 2
  qMin _ := -2
  qMax _ := 2
  genCost _ p := p ^ 2 + 10 * p

/-- Non-degenerate AC-feasible operating point on `twoBusGrid` with `V_0 = 1`,
`V_1 = 24/25 - (7/25) j`. -/
noncomputable def twoBusDispatch : ACState (Fin 2) Unit Unit :=
  stateOfVoltages twoBusGrid (fun _ ↦ 8 / 25) (fun _ ↦ -(6 / 25))
    (fun i ↦ if i = 0 then 1 else 24 / 25) (fun i ↦ if i = 0 then 0 else -(7 / 25))

/-- `twoBusDispatch` satisfies all linear-conic and exact lifting constraints on `twoBusGrid`. -/
theorem twoBusDispatch_mem_acFeasibleSet : twoBusDispatch ∈ acFeasibleSet twoBusGrid := by
  refine ⟨⟨?_, ?_, isBranchPowerFlow_stateOfVoltages _ _ _ _ _, ?_, ?_, ?_, ?_⟩,
    isExactVoltageLift_stateOfVoltages _ _ _ _ _⟩
  · intro i
    rw [nodalGenActive_eq_sum_filter, nodalBranchActiveOut_eq_sum_filter]
    fin_cases i <;> simp [twoBusDispatch, twoBusGrid] <;> norm_num
  · intro i
    rw [nodalGenReactive_eq_sum_filter, nodalBranchReactiveOut_eq_sum_filter]
    fin_cases i <;> simp [twoBusDispatch, twoBusGrid] <;> norm_num
  · intro _
    simp [twoBusDispatch, twoBusGrid]
    norm_num
  · intro i; fin_cases i <;> simp [twoBusDispatch, twoBusGrid] <;> norm_num
  · intro _; simp [twoBusDispatch, twoBusGrid]; norm_num
  · intro _; simp [twoBusDispatch, twoBusGrid]; norm_num

theorem nonempty_acFeasibleSet_twoBusGrid : (acFeasibleSet twoBusGrid).Nonempty :=
  ⟨twoBusDispatch, twoBusDispatch_mem_acFeasibleSet⟩

theorem not_convex_acFeasibleSet_twoBusGrid : ¬ Convex ℝ (acFeasibleSet twoBusGrid) :=
  not_convex_acFeasibleSet_of_pos_vMin nonempty_acFeasibleSet_twoBusGrid
    ⟨0, by simp [twoBusGrid]⟩

theorem exists_isACOptimal_twoBusGrid : ∃ xStar, IsACOptimal twoBusGrid xStar :=
  exists_isACOptimal_of_nonempty nonempty_acFeasibleSet_twoBusGrid fun _ ↦
    ((continuous_pow 2).add (continuous_const.mul continuous_id)).continuousOn

end NonconvexityAndCompactness

end Papers.arxiv_2501_05623
