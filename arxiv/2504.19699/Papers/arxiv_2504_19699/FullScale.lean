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

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Feasibility, Compactness, and Global Optimality Attainment for the VPP MILP Models

Unconditional feasibility via the zero-investment schedule, continuity of objective functionals,
closedness and bounded-box compactness of feasible regions, and existence of global MILP
minimizers for both the full-scale model `(2)` and the cluster-aggregated model `(5)` (with and
without explicit nonnegativity of unserved demand `d^{ns}`).

## Main declarations

- **Unconditional feasibility**: `zeroDispatch_isFullScaleFeasible`,
  `fullScaleFeasibleSet_nonempty`, `aggZeroDispatch_isAggFeasible`, `aggFeasibleSet_nonempty`,
  `zeroDispatch_isFullScaleNonnegNsFeasible`, `fullScaleNonnegNsFeasibleSet_nonempty`,
  `aggZeroDispatch_isAggNonnegNsFeasible`, `aggNonnegNsFeasibleSet_nonempty`.
- **Objective continuity**: `continuous_invCostTerm`, `continuous_fullScaleObj`,
  `continuous_aggObj`, `continuous_periodOpObj`, `continuous_opObj`.
- **Compactness and attainment (full-scale)**: `isCompact_fullScaleFeasibleSet`,
  `exists_isMinOn_fullScale`, `bddBelow_fullScaleObj_image`, `fullScaleOptVal_le`,
  `le_fullScaleOptVal`, `isMinOn_fullScale_iff_obj_eq_optVal`.
- **Compactness and attainment (aggregated)**: `isCompact_aggFeasibleSet`,
  `exists_isMinOn_agg`, `bddBelow_aggObj_image`, `aggOptVal_le`, `le_aggOptVal`,
  `isMinOn_agg_iff_obj_eq_optVal`.
- **Nonnegative unserved-demand extensions**: `isCompact_fullScaleNonnegNsFeasibleSet`,
  `exists_isMinOn_fullScaleNonnegNs`, `bddBelow_fullScaleNonnegNsObj_image`,
  `fullScaleNonnegNsOptVal_le`, `isCompact_aggNonnegNsFeasibleSet`,
  `exists_isMinOn_aggNonnegNs`, `bddBelow_aggNonnegNsObj_image`, `aggNonnegNsOptVal_le`,
  `fullScaleOptVal_le_fullScaleNonnegNsOptVal`, `aggOptVal_le_aggNonnegNsOptVal`.

## Source correspondence

- Existence of optimal solutions `\boldsymbol{z}^\star` and `\hat{\boldsymbol{z}}^\star` for
  models `(2)` and `(5)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace VppPlanning

/-! ### 1. Zero-investment feasibility -/

section UnconditionalFeasibility

variable {G T : Type*}

/-- The zero-investment schedule `zeroDispatch inst` is unconditionally feasible in `(2)`. -/
theorem zeroDispatch_isFullScaleFeasible [Fintype G] (inst : VppInstance G T) :
    IsFullScaleFeasible inst (zeroDispatch inst) := by
  refine ⟨fun t ↦ by simp, fun g t ↦ by simp, ?_⟩
  simp only [isInvFeasible_iff, FirstStageInv.ofSchedule_built, FirstStageInv.ofSchedule_cap,
    zeroDispatch_built, zeroDispatch_cap]
  exact ⟨Optimization.isBinaryVec_zero, fun g ↦ by simp⟩

/-- The full-scale MILP feasible set is unconditionally nonempty. -/
theorem fullScaleFeasibleSet_nonempty [Fintype G] (inst : VppInstance G T) :
    (fullScaleFeasibleSet inst).Nonempty :=
  ⟨zeroDispatch inst, zeroDispatch_isFullScaleFeasible inst⟩

/-- Under nonnegative demand `0 ≤ D_t`, `zeroDispatch inst` satisfies `0 ≤ d^{ns}_t`. -/
theorem zeroDispatch_isFullScaleNonnegNsFeasible [Fintype G] (inst : VppInstance G T)
    (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    IsFullScaleNonnegNsFeasible inst (zeroDispatch inst) :=
  ⟨zeroDispatch_isFullScaleFeasible inst, fun t ↦ by simpa using hDem t⟩

/-- Under nonnegative demand `0 ≤ D_t`, the `0 ≤ d^{ns}` full-scale feasible set is nonempty. -/
theorem fullScaleNonnegNsFeasibleSet_nonempty [Fintype G] (inst : VppInstance G T)
    (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    (fullScaleNonnegNsFeasibleSet inst).Nonempty :=
  ⟨zeroDispatch inst, zeroDispatch_isFullScaleNonnegNsFeasible inst hDem⟩

/-- The zero-investment schedule `aggZeroDispatch inst P` is unconditionally feasible in `(5)`. -/
theorem aggZeroDispatch_isAggFeasible [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T)) :
    IsAggFeasible inst P (aggZeroDispatch inst P) := by
  refine ⟨fun k ↦ by simp, fun g k ↦ by simp, ?_⟩
  simp only [isInvFeasible_iff, FirstStageInv.ofSchedule_built, FirstStageInv.ofSchedule_cap,
    aggZeroDispatch_built, aggZeroDispatch_cap]
  exact ⟨Optimization.isBinaryVec_zero, fun g ↦ by simp⟩

/-- The aggregated MILP feasible set is unconditionally nonempty for every partition `P`. -/
theorem aggFeasibleSet_nonempty [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T)) :
    (aggFeasibleSet inst P).Nonempty :=
  ⟨aggZeroDispatch inst P, aggZeroDispatch_isAggFeasible inst P⟩

/-- Under nonnegative demand `0 ≤ D_t`, `aggZeroDispatch inst P` satisfies `0 ≤ \hat{d}^{ns}_k`. -/
theorem aggZeroDispatch_isAggNonnegNsFeasible [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T))
    (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    IsAggNonnegNsFeasible inst P (aggZeroDispatch inst P) := by
  refine ⟨aggZeroDispatch_isAggFeasible inst P, fun k ↦ ?_⟩
  simp only [aggZeroDispatch_unserved, aggDemand_apply]
  exact div_nonneg (Finset.sum_nonneg fun t _ ↦ hDem t) (Nat.cast_nonneg _)

/-- Under nonnegative demand `0 ≤ D_t`, the `0 ≤ \hat{d}^{ns}` aggregated feasible set is
nonempty. -/
theorem aggNonnegNsFeasibleSet_nonempty [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T))
    (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    (aggNonnegNsFeasibleSet inst P).Nonempty :=
  ⟨aggZeroDispatch inst P, aggZeroDispatch_isAggNonnegNsFeasible inst P hDem⟩

end UnconditionalFeasibility

/-! ### 2. Continuity of objectives -/

section Continuity

variable {G T : Type*}

/-- The capital investment cost functional `cap ↦ invCostTerm inst cap` is continuous. -/
theorem continuous_invCostTerm [Fintype G] (inst : VppInstance G T) :
    Continuous (fun cap : G → ℝ ↦ invCostTerm inst cap) := by
  simp only [invCostTerm_apply]
  exact continuous_finsetSum Finset.univ fun g _ ↦
    continuous_const.mul (continuous_apply g)

/-- The full-scale objective `fullScaleObj inst` is continuous on `VppSchedule G T`. -/
theorem continuous_fullScaleObj [Fintype G] [Fintype T] (inst : VppInstance G T) :
    Continuous (fullScaleObj inst) := by
  have hInv : Continuous (fun z : VppSchedule G T ↦ invCostTerm inst z.cap) :=
    (continuous_invCostTerm inst).comp
      (continuous_fst.comp VppSchedule.continuous_toProd)
  have hOp : Continuous (fun z : VppSchedule G T ↦
      ∑ t : T, ((∑ g : G, inst.opCost g * z.power g t * inst.delta) +
        inst.nsCost * z.unserved t)) := by
    refine continuous_finsetSum Finset.univ fun t _ ↦ ?_
    refine continuous_add.comp (Continuous.prodMk ?_
      (continuous_const.mul (VppSchedule.continuous_unserved t)))
    exact continuous_finsetSum Finset.univ fun g _ ↦
      (continuous_const.mul (VppSchedule.continuous_power g t)).mul continuous_const
  have hFun : fullScaleObj inst = fun z : VppSchedule G T ↦ invCostTerm inst z.cap +
      ∑ t : T, ((∑ g : G, inst.opCost g * z.power g t * inst.delta) +
        inst.nsCost * z.unserved t) :=
    funext (fullScaleObj_apply inst)
  rw [hFun]
  exact continuous_add.comp (hInv.prodMk hOp)

/-- The aggregated objective `aggObj inst P` is continuous on `VppSchedule G P.parts`. -/
theorem continuous_aggObj [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T)) :
    Continuous (aggObj inst P) := by
  have hInv : Continuous (fun zHat : VppSchedule G P.parts ↦ invCostTerm inst zHat.cap) :=
    (continuous_invCostTerm inst).comp
      (continuous_fst.comp VppSchedule.continuous_toProd)
  have hOp : Continuous (fun zHat : VppSchedule G P.parts ↦
      ∑ k : P.parts, (k.1.card : ℝ) *
        ((∑ g : G, inst.opCost g * zHat.power g k * inst.delta) +
          inst.nsCost * zHat.unserved k)) := by
    refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
    refine continuous_add.comp (Continuous.prodMk ?_
      (continuous_const.mul (VppSchedule.continuous_unserved k)))
    exact continuous_finsetSum Finset.univ fun g _ ↦
      (continuous_const.mul (VppSchedule.continuous_power g k)).mul continuous_const
  have hFun : aggObj inst P = fun zHat : VppSchedule G P.parts ↦ invCostTerm inst zHat.cap +
      ∑ k : P.parts, (k.1.card : ℝ) *
        ((∑ g : G, inst.opCost g * zHat.power g k * inst.delta) +
          inst.nsCost * zHat.unserved k) :=
    funext (aggObj_apply inst P)
  rw [hFun]
  exact continuous_add.comp (hInv.prodMk hOp)

/-- The single-period operational objective `periodOpObj inst` is continuous on
`PeriodDispatch G`. -/
theorem continuous_periodOpObj [Fintype G] (inst : VppInstance G T) :
    Continuous (periodOpObj inst) := by
  have hGen : Continuous (fun d : PeriodDispatch G ↦
      ∑ g : G, inst.opCost g * d.power g * inst.delta) :=
    continuous_finsetSum Finset.univ fun g _ ↦
      (continuous_const.mul (PeriodDispatch.continuous_power g)).mul continuous_const
  have hNs : Continuous (fun d : PeriodDispatch G ↦ inst.nsCost * d.unserved) :=
    continuous_const.mul PeriodDispatch.continuous_unserved
  have hFun : periodOpObj inst = fun d : PeriodDispatch G ↦
      (∑ g : G, inst.opCost g * d.power g * inst.delta) + inst.nsCost * d.unserved :=
    funext (periodOpObj_apply inst)
  rw [hFun]
  exact continuous_add.comp (hGen.prodMk hNs)

/-- The horizon-wide operational objective `opObj inst inv` is continuous on
`T → PeriodDispatch G`. -/
theorem continuous_opObj [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) :
    Continuous (opObj inst inv) := by
  have hSum : Continuous (fun disp : T → PeriodDispatch G ↦
      ∑ t : T, periodOpObj inst (disp t)) :=
    continuous_finsetSum Finset.univ fun t _ ↦
      (continuous_periodOpObj inst).comp (continuous_apply t)
  have hFun : opObj inst inv = fun disp : T → PeriodDispatch G ↦
      invCostTerm inst inv.cap + ∑ t : T, periodOpObj inst (disp t) :=
    funext (opObj_apply inst inv)
  rw [hFun]
  exact continuous_add.comp (continuous_const.prodMk hSum)

end Continuity

/-! ### 3. Generic closedness and box compactness for two-stage VPP MILP sets -/

section CompactnessHelpers

private lemma isClosed_vppFeasible {G ι T : Type*} [Fintype G]
    (inst : VppInstance G T) (rhs : ι → ℝ) (coeff : G → ι → ℝ) :
    IsClosed {z : VppSchedule G ι |
      (∀ i : ι, (∑ g : G, z.power g i * inst.delta) + z.unserved i = rhs i) ∧
      (∀ g : G, ∀ i : ι, 0 ≤ z.power g i ∧ z.power g i ≤ coeff g i * z.cap g) ∧
      IsInvFeasible inst (FirstStageInv.ofSchedule z)} := by
  have hBal : IsClosed {z : VppSchedule G ι |
      ∀ i : ι, (∑ g : G, z.power g i * inst.delta) + z.unserved i = rhs i} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    refine continuous_add.comp (Continuous.prodMk ?_ (VppSchedule.continuous_unserved i))
    exact continuous_finsetSum Finset.univ fun g _ ↦
      (VppSchedule.continuous_power g i).mul continuous_const
  have hPow : IsClosed {z : VppSchedule G ι |
      ∀ g : G, ∀ i : ι, 0 ≤ z.power g i ∧ z.power g i ≤ coeff g i * z.cap g} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun g ↦ ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ IsClosed.and ?_ ?_
    · exact isClosed_le continuous_const (VppSchedule.continuous_power g i)
    · exact isClosed_le (VppSchedule.continuous_power g i)
        (continuous_const.mul (VppSchedule.continuous_cap g))
  have hBin : IsClosed {z : VppSchedule G ι | Optimization.IsBinaryVec z.built} := by
    have hEq : {z : VppSchedule G ι | Optimization.IsBinaryVec z.built} =
        ⋂ g : G, {z | Optimization.IsBinary (z.built g)} := by
      ext z; simp only [Set.mem_ofPred_eq, Optimization.isBinaryVec_iff, Set.mem_iInter]
    rw [hEq]
    refine isClosed_iInter fun g ↦ ?_
    have hUnion : {z : VppSchedule G ι | Optimization.IsBinary (z.built g)} =
        {z | z.built g = 0} ∪ {z | z.built g = 1} := by
      ext z; simp [Optimization.isBinary_iff]
    rw [hUnion]
    exact (isClosed_eq (VppSchedule.continuous_built g) continuous_const).union
      (isClosed_eq (VppSchedule.continuous_built g) continuous_const)
  have hCap : IsClosed {z : VppSchedule G ι |
      ∀ g : G, z.built g * inst.capMin g ≤ z.cap g ∧ z.cap g ≤ z.built g * inst.capMax g} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun g ↦ IsClosed.and ?_ ?_
    · exact isClosed_le ((VppSchedule.continuous_built g).mul continuous_const)
        (VppSchedule.continuous_cap g)
    · exact isClosed_le (VppSchedule.continuous_cap g)
        ((VppSchedule.continuous_built g).mul continuous_const)
  have hInv : IsClosed {z : VppSchedule G ι |
      IsInvFeasible inst (FirstStageInv.ofSchedule z)} := by
    have hEq : {z : VppSchedule G ι | IsInvFeasible inst (FirstStageInv.ofSchedule z)} =
        {z | Optimization.IsBinaryVec z.built} ∩
          {z | ∀ g : G, z.built g * inst.capMin g ≤ z.cap g ∧
            z.cap g ≤ z.built g * inst.capMax g} := by
      ext z; simp only [Set.mem_ofPred_eq, isInvFeasible_iff, FirstStageInv.ofSchedule_built,
        FirstStageInv.ofSchedule_cap, Set.mem_inter_iff]
    rw [hEq]
    exact hBin.inter hCap
  exact hBal.and (hPow.and hInv)

private lemma isCompact_vppFeasible {G ι T : Type*} [Fintype G]
    (inst : VppInstance G T) (rhs : ι → ℝ) (coeff : G → ι → ℝ) :
    IsCompact {z : VppSchedule G ι |
      (∀ i : ι, (∑ g : G, z.power g i * inst.delta) + z.unserved i = rhs i) ∧
      (∀ g : G, ∀ i : ι, 0 ≤ z.power g i ∧ z.power g i ≤ coeff g i * z.cap g) ∧
      IsInvFeasible inst (FirstStageInv.ofSchedule z)} := by
  let cLo : G → ℝ := fun g ↦ min 0 (inst.capMin g)
  let cHi : G → ℝ := fun g ↦ max 0 (inst.capMax g)
  let cAbs : G → ℝ := fun g ↦ max |cLo g| |cHi g|
  let pHi : G → ι → ℝ := fun g i ↦ |coeff g i| * cAbs g
  let uHi : ι → ℝ := fun i ↦ |rhs i| + ∑ g : G, pHi g i * |inst.delta|
  let prodBox : Set ((G → ℝ) × (G → ℝ) × (G → ι → ℝ) × (ι → ℝ)) :=
    (Set.univ.pi fun g ↦ Set.Icc (cLo g) (cHi g)) ×ˢ
    (Set.univ.pi fun _ ↦ Set.Icc 0 1) ×ˢ
    (Set.univ.pi fun g ↦ Set.univ.pi fun i ↦ Set.Icc 0 (pHi g i)) ×ˢ
    (Set.univ.pi fun i ↦ Set.Icc (-uHi i) (uHi i))
  have hBoxProd : IsCompact prodBox := by
    refine (isCompact_univ_pi fun g ↦ isCompact_Icc).prod ?_
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod ?_
    refine (isCompact_univ_pi fun g ↦ isCompact_univ_pi fun i ↦ isCompact_Icc).prod ?_
    exact isCompact_univ_pi fun i ↦ isCompact_Icc
  have hBox : IsCompact ((vppScheduleHomeomorph G ι).symm '' prodBox) :=
    hBoxProd.image (vppScheduleHomeomorph G ι).symm.continuous
  refine hBox.of_isClosed_subset (isClosed_vppFeasible inst rhs coeff) ?_
  intro z ⟨hBal, hPow, hInv⟩
  have hInv' : Optimization.IsBinaryVec z.built ∧
      ∀ g : G, z.built g * inst.capMin g ≤ z.cap g ∧ z.cap g ≤ z.built g * inst.capMax g := by
    simpa only [isInvFeasible_iff, FirstStageInv.ofSchedule_built, FirstStageInv.ofSchedule_cap]
      using hInv
  have hCapMem : ∀ g : G, z.cap g ∈ Set.Icc (cLo g) (cHi g) := by
    intro g
    rcases hInv'.1 g with hb0 | hb1
    · have hc := hInv'.2 g
      rw [hb0, zero_mul, zero_mul] at hc
      exact ⟨le_trans (min_le_left _ _) hc.1, le_trans hc.2 (le_max_left _ _)⟩
    · have hc := hInv'.2 g
      rw [hb1, one_mul, one_mul] at hc
      exact ⟨le_trans (min_le_right _ _) hc.1, le_trans hc.2 (le_max_right _ _)⟩
  have hBuiltMem : ∀ g : G, z.built g ∈ Set.Icc (0 : ℝ) 1 :=
    fun g ↦ (hInv'.1 g).mem_Icc
  have hCapAbs : ∀ g : G, |z.cap g| ≤ cAbs g := by
    intro g
    have hc := hCapMem g
    have hcLoAbs : |cLo g| = -cLo g := abs_of_nonpos (min_le_left 0 (inst.capMin g))
    rw [abs_le]
    exact ⟨by linarith [le_max_left |cLo g| |cHi g|, hcLoAbs, hc.1],
      by linarith [le_abs_self (cHi g), le_max_right |cLo g| |cHi g|, hc.2]⟩
  have hPowMem : ∀ g : G, ∀ i : ι, z.power g i ∈ Set.Icc 0 (pHi g i) := by
    intro g i
    have hp := hPow g i
    refine ⟨hp.1, le_trans hp.2 ?_⟩
    calc
      coeff g i * z.cap g ≤ |coeff g i * z.cap g| := le_abs_self _
      _ = |coeff g i| * |z.cap g| := abs_mul _ _
      _ ≤ |coeff g i| * cAbs g :=
        mul_le_mul_of_nonneg_left (hCapAbs g) (abs_nonneg _)
  have hUnsMem : ∀ i : ι, z.unserved i ∈ Set.Icc (-uHi i) (uHi i) := by
    intro i
    have hEq : z.unserved i = rhs i - ∑ g : G, z.power g i * inst.delta := by
      linarith [hBal i]
    have hSumAbs : |∑ g : G, z.power g i * inst.delta| ≤ ∑ g : G, pHi g i * |inst.delta| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun g _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hPowMem g i).1]
      exact mul_le_mul_of_nonneg_right (hPowMem g i).2 (abs_nonneg _)
    have hAbs : |z.unserved i| ≤ uHi i := by
      rw [hEq]
      linarith [abs_sub (rhs i) (∑ g : G, z.power g i * inst.delta), hSumAbs]
    exact abs_le.mp hAbs
  refine ⟨z.toProd, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro g _; exact hCapMem g
    · intro g _; exact hBuiltMem g
    · intro g _ i _; exact hPowMem g i
    · intro i _; exact hUnsMem i
  · exact VppSchedule.ofProd_toProd z

end CompactnessHelpers

/-! ### 4. Compactness and global attainment for the full-scale and aggregated models -/

section Attainment

variable {G T : Type*}

/-- The full-scale MILP feasible set `(2)` is compact in `VppSchedule G T`. -/
theorem isCompact_fullScaleFeasibleSet [Fintype G] (inst : VppInstance G T) :
    IsCompact (fullScaleFeasibleSet inst) := by
  have hEq : fullScaleFeasibleSet inst = {z : VppSchedule G T |
      (∀ t : T, (∑ g : G, z.power g t * inst.delta) + z.unserved t = inst.demand t) ∧
      (∀ g : G, ∀ t : T, 0 ≤ z.power g t ∧ z.power g t ≤ inst.capFactor g t * z.cap g) ∧
      IsInvFeasible inst (FirstStageInv.ofSchedule z)} := by
    ext z; simp only [mem_fullScaleFeasibleSet_iff, isFullScaleFeasible_iff, Set.mem_ofPred_eq]
  rw [hEq]
  exact isCompact_vppFeasible inst inst.demand inst.capFactor

/-- Global optimality attainment for the full-scale MILP `(2)`: there unconditionally exists a
feasible schedule `z*` minimizing `fullScaleObj inst` over `fullScaleFeasibleSet inst`. -/
theorem exists_isMinOn_fullScale [Fintype G] [Fintype T] (inst : VppInstance G T) :
    ∃ zStar ∈ fullScaleFeasibleSet inst,
      IsMinOn (fullScaleObj inst) (fullScaleFeasibleSet inst) zStar :=
  (isCompact_fullScaleFeasibleSet inst).exists_isMinOn
    (fullScaleFeasibleSet_nonempty inst)
    (continuous_fullScaleObj inst).continuousOn

/-- The full-scale objective image is bounded below on `fullScaleFeasibleSet inst`. -/
theorem bddBelow_fullScaleObj_image [Fintype G] [Fintype T] (inst : VppInstance G T) :
    BddBelow (fullScaleObj inst '' fullScaleFeasibleSet inst) := by
  obtain ⟨zStar, hzStar, hMin⟩ := exists_isMinOn_fullScale inst
  exact ⟨fullScaleObj inst zStar, by rintro _ ⟨z, hz, rfl⟩; exact isMinOn_iff.mp hMin z hz⟩

/-- Every full-scale feasible schedule `z` satisfies
`fullScaleOptVal inst ≤ fullScaleObj inst z`. -/
theorem fullScaleOptVal_le [Fintype G] [Fintype T] (inst : VppInstance G T)
    {z : VppSchedule G T} (hz : z ∈ fullScaleFeasibleSet inst) :
    fullScaleOptVal inst ≤ fullScaleObj inst z := by
  rw [fullScaleOptVal_apply]
  exact csInf_le (bddBelow_fullScaleObj_image inst) ⟨z, hz, rfl⟩

/-- Any lower bound across `fullScaleFeasibleSet inst` bounds `fullScaleOptVal inst` below. -/
theorem le_fullScaleOptVal [Fintype G] [Fintype T] (inst : VppInstance G T) {m : ℝ}
    (hm : ∀ z ∈ fullScaleFeasibleSet inst, m ≤ fullScaleObj inst z) :
    m ≤ fullScaleOptVal inst := by
  rw [fullScaleOptVal_apply]
  exact le_csInf ((fullScaleFeasibleSet_nonempty inst).image _)
    (by rintro _ ⟨z, hz, rfl⟩; exact hm z hz)

/-- A feasible full-scale schedule minimizes `fullScaleObj inst` iff its objective equals
`fullScaleOptVal inst`. -/
theorem isMinOn_fullScale_iff_obj_eq_optVal [Fintype G] [Fintype T] (inst : VppInstance G T)
    {z : VppSchedule G T} (hz : z ∈ fullScaleFeasibleSet inst) :
    IsMinOn (fullScaleObj inst) (fullScaleFeasibleSet inst) z ↔
      fullScaleObj inst z = fullScaleOptVal inst := by
  constructor
  · intro hMin
    rw [fullScaleOptVal_apply, Optimization.sInf_eq_value_of_isMinOn hMin hz]
  · intro hEq
    rw [isMinOn_iff]
    intro z' hz'
    rw [hEq]
    exact fullScaleOptVal_le inst hz'

/-- The `0 ≤ d^{ns}_t` full-scale feasible set is compact in `VppSchedule G T`. -/
theorem isCompact_fullScaleNonnegNsFeasibleSet [Fintype G] (inst : VppInstance G T) :
    IsCompact (fullScaleNonnegNsFeasibleSet inst) := by
  have hClosedNs : IsClosed {z : VppSchedule G T | ∀ t : T, 0 ≤ z.unserved t} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t ↦ isClosed_le continuous_const (VppSchedule.continuous_unserved t)
  have hEq : fullScaleNonnegNsFeasibleSet inst =
      fullScaleFeasibleSet inst ∩ {z : VppSchedule G T | ∀ t : T, 0 ≤ z.unserved t} := by
    ext z; simp only [mem_fullScaleNonnegNsFeasibleSet_iff, isFullScaleNonnegNsFeasible_iff,
      Set.mem_inter_iff, mem_fullScaleFeasibleSet_iff, Set.mem_ofPred_eq]
  rw [hEq]
  exact (isCompact_fullScaleFeasibleSet inst).inter_right hClosedNs

/-- Under nonnegative demand `0 ≤ D_t`, there exists a global minimizer for the `0 ≤ d^{ns}`
full-scale MILP. -/
theorem exists_isMinOn_fullScaleNonnegNs [Fintype G] [Fintype T] (inst : VppInstance G T)
    (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    ∃ zStar ∈ fullScaleNonnegNsFeasibleSet inst,
      IsMinOn (fullScaleObj inst) (fullScaleNonnegNsFeasibleSet inst) zStar :=
  (isCompact_fullScaleNonnegNsFeasibleSet inst).exists_isMinOn
    (fullScaleNonnegNsFeasibleSet_nonempty inst hDem)
    (continuous_fullScaleObj inst).continuousOn

/-- Under nonnegative demand `0 ≤ D_t`, the `0 ≤ d^{ns}` full-scale objective image is bounded
below. -/
theorem bddBelow_fullScaleNonnegNsObj_image [Fintype G] [Fintype T] (inst : VppInstance G T)
    (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    BddBelow (fullScaleObj inst '' fullScaleNonnegNsFeasibleSet inst) := by
  obtain ⟨zStar, hzStar, hMin⟩ := exists_isMinOn_fullScaleNonnegNs inst hDem
  exact ⟨fullScaleObj inst zStar, by rintro _ ⟨z, hz, rfl⟩; exact isMinOn_iff.mp hMin z hz⟩

/-- Every `0 ≤ d^{ns}` full-scale feasible schedule satisfies
`fullScaleNonnegNsOptVal inst ≤ fullScaleObj inst z`. -/
theorem fullScaleNonnegNsOptVal_le [Fintype G] [Fintype T] (inst : VppInstance G T)
    (hDem : ∀ t : T, 0 ≤ inst.demand t) {z : VppSchedule G T}
    (hz : z ∈ fullScaleNonnegNsFeasibleSet inst) :
    fullScaleNonnegNsOptVal inst ≤ fullScaleObj inst z := by
  rw [fullScaleNonnegNsOptVal_apply]
  exact csInf_le (bddBelow_fullScaleNonnegNsObj_image inst hDem) ⟨z, hz, rfl⟩

/-- Restricting `d^{ns} ≥ 0` cannot decrease the full-scale optimal objective value when
`∀ t, 0 ≤ D_t`. -/
theorem fullScaleOptVal_le_fullScaleNonnegNsOptVal [Fintype G] [Fintype T]
    (inst : VppInstance G T) (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    fullScaleOptVal inst ≤ fullScaleNonnegNsOptVal inst := by
  rw [fullScaleOptVal_apply, fullScaleNonnegNsOptVal_apply]
  exact Optimization.csInf_le_csInf_of_relaxation
    (fun _ hz ↦ hz.1)
    (fullScaleNonnegNsFeasibleSet_nonempty inst hDem)
    (bddBelow_fullScaleObj_image inst)

section AggregatedAttainment

variable [Fintype T] [DecidableEq T]

/-- The aggregated MILP feasible set `(5)` is compact in `VppSchedule G P.parts`. -/
theorem isCompact_aggFeasibleSet [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    IsCompact (aggFeasibleSet inst P) := by
  have hEq : aggFeasibleSet inst P = {zHat : VppSchedule G P.parts |
      (∀ k : P.parts, (∑ g : G, zHat.power g k * inst.delta) + zHat.unserved k =
        aggDemand inst k.1) ∧
      (∀ g : G, ∀ k : P.parts,
        0 ≤ zHat.power g k ∧ zHat.power g k ≤ aggCapFactor inst g k.1 * zHat.cap g) ∧
      IsInvFeasible inst (FirstStageInv.ofSchedule zHat)} := by
    ext zHat
    simp only [mem_aggFeasibleSet_iff, isAggFeasible_iff, Set.mem_ofPred_eq,
      mul_comm (zHat.cap _)]
  rw [hEq]
  exact isCompact_vppFeasible inst (fun k : P.parts ↦ aggDemand inst k.1)
    (fun g (k : P.parts) ↦ aggCapFactor inst g k.1)

/-- Global optimality attainment for the aggregated MILP `(5)`: there unconditionally exists a
feasible aggregated schedule `\hat{z}^*` minimizing `aggObj inst P` over `aggFeasibleSet inst P`. -/
theorem exists_isMinOn_agg [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    ∃ zStar ∈ aggFeasibleSet inst P, IsMinOn (aggObj inst P) (aggFeasibleSet inst P) zStar :=
  (isCompact_aggFeasibleSet inst P).exists_isMinOn
    (aggFeasibleSet_nonempty inst P)
    (continuous_aggObj inst P).continuousOn

/-- The aggregated objective image is bounded below on `aggFeasibleSet inst P`. -/
theorem bddBelow_aggObj_image [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    BddBelow (aggObj inst P '' aggFeasibleSet inst P) := by
  obtain ⟨zStar, hzStar, hMin⟩ := exists_isMinOn_agg inst P
  exact ⟨aggObj inst P zStar, by rintro _ ⟨zHat, hz, rfl⟩; exact isMinOn_iff.mp hMin zHat hz⟩

/-- Every aggregated feasible schedule `\hat{z}` satisfies
`aggOptVal inst P ≤ aggObj inst P \hat{z}`. -/
theorem aggOptVal_le [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) {zHat : VppSchedule G P.parts}
    (hz : zHat ∈ aggFeasibleSet inst P) :
    aggOptVal inst P ≤ aggObj inst P zHat := by
  rw [aggOptVal_apply]
  exact csInf_le (bddBelow_aggObj_image inst P) ⟨zHat, hz, rfl⟩

/-- Any lower bound across `aggFeasibleSet inst P` bounds `aggOptVal inst P` below. -/
theorem le_aggOptVal [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) {m : ℝ}
    (hm : ∀ zHat ∈ aggFeasibleSet inst P, m ≤ aggObj inst P zHat) :
    m ≤ aggOptVal inst P := by
  rw [aggOptVal_apply]
  exact le_csInf ((aggFeasibleSet_nonempty inst P).image _)
    (by rintro _ ⟨zHat, hz, rfl⟩; exact hm zHat hz)

/-- A feasible aggregated schedule minimizes `aggObj inst P` iff its objective equals
`aggOptVal inst P`. -/
theorem isMinOn_agg_iff_obj_eq_optVal [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) {zHat : VppSchedule G P.parts}
    (hz : zHat ∈ aggFeasibleSet inst P) :
    IsMinOn (aggObj inst P) (aggFeasibleSet inst P) zHat ↔
      aggObj inst P zHat = aggOptVal inst P := by
  constructor
  · intro hMin
    rw [aggOptVal_apply, Optimization.sInf_eq_value_of_isMinOn hMin hz]
  · intro hEq
    rw [isMinOn_iff]
    intro z' hz'
    rw [hEq]
    exact aggOptVal_le inst P hz'

/-- The `0 ≤ \hat{d}^{ns}_k` aggregated feasible set is compact in `VppSchedule G P.parts`. -/
theorem isCompact_aggNonnegNsFeasibleSet [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    IsCompact (aggNonnegNsFeasibleSet inst P) := by
  have hClosedNs : IsClosed
      {zHat : VppSchedule G P.parts | ∀ k : P.parts, 0 ≤ zHat.unserved k} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const (VppSchedule.continuous_unserved k)
  have hEq : aggNonnegNsFeasibleSet inst P =
      aggFeasibleSet inst P ∩
        {zHat : VppSchedule G P.parts | ∀ k : P.parts, 0 ≤ zHat.unserved k} := by
    ext zHat; simp only [mem_aggNonnegNsFeasibleSet_iff, isAggNonnegNsFeasible_iff,
      Set.mem_inter_iff, mem_aggFeasibleSet_iff, Set.mem_ofPred_eq]
  rw [hEq]
  exact (isCompact_aggFeasibleSet inst P).inter_right hClosedNs

/-- Under nonnegative demand `0 ≤ D_t`, there exists a global minimizer for the `0 ≤ \hat{d}^{ns}`
aggregated MILP. -/
theorem exists_isMinOn_aggNonnegNs [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    ∃ zStar ∈ aggNonnegNsFeasibleSet inst P,
      IsMinOn (aggObj inst P) (aggNonnegNsFeasibleSet inst P) zStar :=
  (isCompact_aggNonnegNsFeasibleSet inst P).exists_isMinOn
    (aggNonnegNsFeasibleSet_nonempty inst P hDem)
    (continuous_aggObj inst P).continuousOn

/-- Under nonnegative demand `0 ≤ D_t`, the `0 ≤ \hat{d}^{ns}` aggregated objective image is
bounded below. -/
theorem bddBelow_aggNonnegNsObj_image [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    BddBelow (aggObj inst P '' aggNonnegNsFeasibleSet inst P) := by
  obtain ⟨zStar, hzStar, hMin⟩ := exists_isMinOn_aggNonnegNs inst P hDem
  exact ⟨aggObj inst P zStar, by rintro _ ⟨zHat, hz, rfl⟩; exact isMinOn_iff.mp hMin zHat hz⟩

/-- Every `0 ≤ \hat{d}^{ns}` aggregated feasible schedule satisfies
`aggNonnegNsOptVal inst P ≤ aggObj inst P \hat{z}`. -/
theorem aggNonnegNsOptVal_le [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (hDem : ∀ t : T, 0 ≤ inst.demand t)
    {zHat : VppSchedule G P.parts} (hz : zHat ∈ aggNonnegNsFeasibleSet inst P) :
    aggNonnegNsOptVal inst P ≤ aggObj inst P zHat := by
  rw [aggNonnegNsOptVal_apply]
  exact csInf_le (bddBelow_aggNonnegNsObj_image inst P hDem) ⟨zHat, hz, rfl⟩

/-- Restricting `\hat{d}^{ns} ≥ 0` cannot decrease the aggregated optimal objective value when
`∀ t, 0 ≤ D_t`. -/
theorem aggOptVal_le_aggNonnegNsOptVal [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    aggOptVal inst P ≤ aggNonnegNsOptVal inst P := by
  rw [aggOptVal_apply, aggNonnegNsOptVal_apply]
  exact Optimization.csInf_le_csInf_of_relaxation
    (fun _ hz ↦ hz.1)
    (aggNonnegNsFeasibleSet_nonempty inst P hDem)
    (bddBelow_aggObj_image inst P)

end AggregatedAttainment

end Attainment

end VppPlanning
