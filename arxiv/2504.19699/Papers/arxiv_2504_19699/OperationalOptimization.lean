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

import Papers.arxiv_2504_19699.FullScale
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Operational Optimization, Parallel Period Decomposition, and Full-Scale Upper Bounds

Formalizes the second-stage operational optimization problem obtained by fixing first-stage
investment variables `(x, b)` in the Virtual Power Plant (VPP) MILP planning model, its parallel
decomposition across time periods `t ∈ T`, and the guaranteed full-scale feasibility and upper
bound certificates produced by Algorithm 1 (both without and with explicit `0 ≤ d^{ns}` bounds).

## Main declarations

- **Two-stage decomposition bridges**: `isFullScaleFeasible_ofStages_iff`,
  `isFullScaleFeasible_iff_inv_and_op`, `fullScaleObj_ofStages`, `fullScaleObj_eq_opObj`,
  `isFullScaleNonnegNsFeasible_ofStages_iff`, `isFullScaleNonnegNsFeasible_iff_inv_and_op`.
- **Single-period operational subproblem**: `zeroPeriodDispatch`, `zeroPeriodDispatch_def`,
  `zeroPeriodDispatch_power`, `zeroPeriodDispatch_unserved`, `invFeasible_cap_nonneg`,
  `zeroPeriodDispatch_isPeriodOpFeasible`, `zeroPeriodDispatch_isPeriodOpFeasible_of_inv`,
  `isCompact_periodOpFeasibleSet`, `exists_isMinOn_periodOp`, `exists_isMinOn_periodOp_of_inv`,
  `bddBelow_periodOpObj_image`, `periodOpOptVal_le`, `le_periodOpOptVal`,
  `isMinOn_periodOp_iff_obj_eq_optVal`.
- **Parallel time-period decomposition**: `opFeasibleSet_eq_pi`, `opFeasibleSet_nonempty_iff`,
  `isCompact_opFeasibleSet`, `exists_isMinOn_op`, `isMinOn_op_iff_forall_isMinOn_periodOp`,
  `opOptVal_eq_invCost_add_sum_periodOpOptVal`, `bddBelow_opObj_image`, `opOptVal_le`,
  `le_opOptVal`, `isMinOn_op_iff_obj_eq_optVal`.
- **Full-scale upper bounds & feasibility**: `ofStages_mem_fullScaleFeasibleSet`,
  `isInvFeasible_ofSchedule_of_isAggFeasible`, `fullScaleOptVal_le_opObj`,
  `fullScaleOptVal_le_opOptVal`, `exists_op_min_of_isAggFeasible`.
- **Nonnegative unserved-demand extensions**: `zeroPeriodDispatch_isPeriodOpNonnegNsFeasible`,
  `zeroPeriodDispatch_isPeriodOpNonnegNsFeasible_of_inv`, `isCompact_periodOpNonnegNsFeasibleSet`,
  `exists_isMinOn_periodOpNonnegNs`, `exists_isMinOn_periodOpNonnegNs_of_inv`,
  `bddBelow_periodOpNonnegNsObj_image`, `periodOpNonnegNsOptVal_le`, `le_periodOpNonnegNsOptVal`,
  `isMinOn_periodOpNonnegNs_iff_obj_eq_optVal`, `opNonnegNsFeasibleSet_eq_pi`,
  `opNonnegNsFeasibleSet_nonempty_iff`, `isCompact_opNonnegNsFeasibleSet`,
  `exists_isMinOn_opNonnegNs`, `isMinOn_opNonnegNs_iff_forall_isMinOn_periodOpNonnegNs`,
  `opNonnegNsOptVal_eq_invCost_add_sum_periodOpNonnegNsOptVal`, `bddBelow_opNonnegNsObj_image`,
  `opNonnegNsOptVal_le`, `le_opNonnegNsOptVal`, `isMinOn_opNonnegNs_iff_obj_eq_optVal`,
  `ofStages_mem_fullScaleNonnegNsFeasibleSet`,
  `isInvFeasible_ofSchedule_of_isAggNonnegNsFeasible`, `fullScaleNonnegNsOptVal_le_opObj`,
  `fullScaleNonnegNsOptVal_le_opNonnegNsOptVal`, `exists_opNonnegNs_min_of_isAggNonnegNsFeasible`.

## Source correspondence

- Section 2.4: two-stage decomposition of `(1)`–`(2)` into
  first-stage investment variables `(x, b)` and second-stage operational subproblems solved in
  parallel across `t ∈ T` (Algorithm 1, line 6, `\Comment{In parallel ∀ t}`), together with
  guaranteed full-scale feasibility and upper bound `J^{UB}` (Algorithm 1, line 7, and concluding
  remarks of Section 2.4). Nonemptiness of the operational feasible set for fixed first-stage
  investments `(x, b)` holds under the physical parameter assumptions `0 ≤ F_{g,t}` and
  `0 ≤ \underline{X}_g` (together with `0 ≤ D_t` when `0 ≤ d^{ns}_t` is enforced).

## Formalization Notes

None.
-/

@[expose] public section

namespace VppPlanning

/-! ### 1. Two-stage decomposition bridges -/

section TwoStageDecomposition

variable {G T : Type*}

/-- Full-scale feasibility of `VppSchedule.ofStages inv disp` is equivalent to first-stage
investment feasibility `IsInvFeasible inst inv` together with horizon-wide operational feasibility
`IsOpFeasible inst inv disp`. -/
theorem isFullScaleFeasible_ofStages_iff [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (disp : T → PeriodDispatch G) :
    IsFullScaleFeasible inst (VppSchedule.ofStages inv disp) ↔
      IsInvFeasible inst inv ∧ IsOpFeasible inst inv disp := by
  simp only [isFullScaleFeasible_iff, isOpFeasible_iff, isPeriodOpFeasible_iff,
    FirstStageInv.ofSchedule_ofStages, VppSchedule.ofStages_power,
    VppSchedule.ofStages_unserved, VppSchedule.ofStages_cap]
  constructor
  · rintro ⟨hBal, hPow, hInv⟩
    exact ⟨hInv, fun t ↦ ⟨hBal t, fun g ↦ hPow g t⟩⟩
  · rintro ⟨hInv, hOp⟩
    exact ⟨fun t ↦ (hOp t).1, fun g t ↦ (hOp t).2 g, hInv⟩

/-- A full-scale schedule `z` is feasible in `(2)` iff its extracted first-stage investments are
investment-feasible and its extracted per-period dispatches are operationally feasible. -/
theorem isFullScaleFeasible_iff_inv_and_op [Fintype G] (inst : VppInstance G T)
    (z : VppSchedule G T) :
    IsFullScaleFeasible inst z ↔
      IsInvFeasible inst (FirstStageInv.ofSchedule z) ∧
        IsOpFeasible inst (FirstStageInv.ofSchedule z) z.periodDispatch := by
  have hRew : VppSchedule.ofStages (FirstStageInv.ofSchedule z) z.periodDispatch = z :=
    VppSchedule.ofStages_ofSchedule_periodDispatch z
  conv_lhs => rw [← hRew]
  exact isFullScaleFeasible_ofStages_iff inst (FirstStageInv.ofSchedule z) z.periodDispatch

/-- The full-scale objective `fullScaleObj inst` evaluated on `VppSchedule.ofStages inv disp`
coincides with the operational objective `opObj inst inv disp`. -/
theorem fullScaleObj_ofStages [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) (disp : T → PeriodDispatch G) :
    fullScaleObj inst (VppSchedule.ofStages inv disp) = opObj inst inv disp := by
  rw [fullScaleObj_apply, opObj_apply]
  simp only [periodOpObj_apply, VppSchedule.ofStages_cap, VppSchedule.ofStages_power,
    VppSchedule.ofStages_unserved]

/-- Two-stage objective identity for any full-scale schedule `z`: `fullScaleObj inst z` equals
`opObj inst (FirstStageInv.ofSchedule z) z.periodDispatch`. -/
theorem fullScaleObj_eq_opObj [Fintype G] [Fintype T] (inst : VppInstance G T)
    (z : VppSchedule G T) :
    fullScaleObj inst z = opObj inst (FirstStageInv.ofSchedule z) z.periodDispatch := by
  have hRew : VppSchedule.ofStages (FirstStageInv.ofSchedule z) z.periodDispatch = z :=
    VppSchedule.ofStages_ofSchedule_periodDispatch z
  conv_lhs => rw [← hRew]
  exact fullScaleObj_ofStages inst (FirstStageInv.ofSchedule z) z.periodDispatch

/-- Nonnegative-unserved full-scale feasibility of `VppSchedule.ofStages inv disp` decomposes into
`IsInvFeasible inst inv` and `IsOpNonnegNsFeasible inst inv disp`. -/
theorem isFullScaleNonnegNsFeasible_ofStages_iff [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (disp : T → PeriodDispatch G) :
    IsFullScaleNonnegNsFeasible inst (VppSchedule.ofStages inv disp) ↔
      IsInvFeasible inst inv ∧ IsOpNonnegNsFeasible inst inv disp := by
  rw [isFullScaleNonnegNsFeasible_iff, isFullScaleFeasible_ofStages_iff]
  simp only [isOpNonnegNsFeasible_iff, isPeriodOpNonnegNsFeasible_iff,
    VppSchedule.ofStages_unserved]
  exact ⟨fun ⟨⟨hInv, hOp⟩, hNs⟩ ↦ ⟨hInv, fun t ↦ ⟨hOp t, hNs t⟩⟩,
    fun ⟨hInv, hOp⟩ ↦ ⟨⟨hInv, fun t ↦ (hOp t).1⟩, fun t ↦ (hOp t).2⟩⟩

/-- Two-stage decomposition of nonnegative-unserved full-scale feasibility for any `z`. -/
theorem isFullScaleNonnegNsFeasible_iff_inv_and_op [Fintype G] (inst : VppInstance G T)
    (z : VppSchedule G T) :
    IsFullScaleNonnegNsFeasible inst z ↔
      IsInvFeasible inst (FirstStageInv.ofSchedule z) ∧
        IsOpNonnegNsFeasible inst (FirstStageInv.ofSchedule z) z.periodDispatch := by
  have hRew : VppSchedule.ofStages (FirstStageInv.ofSchedule z) z.periodDispatch = z :=
    VppSchedule.ofStages_ofSchedule_periodDispatch z
  conv_lhs => rw [← hRew]
  exact isFullScaleNonnegNsFeasible_ofStages_iff inst (FirstStageInv.ofSchedule z) z.periodDispatch

end TwoStageDecomposition

/-! ### 2. Private generic optimization and decomposition helpers -/

section PrivateHelpers

private lemma isMinOn_iff_eq_sInf_of_bddBelow {α : Type*} {f : α → ℝ} {S : Set α}
    (hBdd : BddBelow (f '' S)) {x : α} (hx : x ∈ S) :
    IsMinOn f S x ↔ f x = sInf (f '' S) := by
  constructor
  · intro hMin
    exact (Optimization.sInf_eq_value_of_isMinOn hMin hx).symm
  · intro hEq
    rw [isMinOn_iff]
    intro y hy
    rw [hEq]
    exact csInf_le hBdd ⟨y, hy, rfl⟩

private lemma isMinOn_pi_sum_iff {G T : Type*} [Fintype G] [Fintype T]
    (inst : VppInstance G T) (inv : FirstStageInv G)
    (S : T → Set (PeriodDispatch G)) {disp : T → PeriodDispatch G}
    (hDisp : disp ∈ Set.univ.pi S) :
    IsMinOn (opObj inst inv) (Set.univ.pi S) disp ↔
      ∀ t : T, IsMinOn (periodOpObj inst) (S t) (disp t) := by
  classical
  constructor
  · intro hMin t d' hd'
    let disp' : T → PeriodDispatch G := Function.update disp t d'
    have hDisp' : disp' ∈ Set.univ.pi S := by
      intro s _
      by_cases hst : s = t
      · subst hst; simpa [disp'] using hd'
      · simpa [disp', hst] using hDisp s trivial
    have hObjLe := isMinOn_iff.mp hMin disp' hDisp'
    rw [opObj_apply, opObj_apply] at hObjLe
    have hSumDisp : ∑ s : T, periodOpObj inst (disp s) =
        periodOpObj inst (disp t) + ∑ s ∈ Finset.univ.erase t, periodOpObj inst (disp s) :=
      (Finset.add_sum_erase Finset.univ (fun s ↦ periodOpObj inst (disp s))
        (Finset.mem_univ t)).symm
    have hSumDisp' : ∑ s : T, periodOpObj inst (disp' s) =
        periodOpObj inst (disp' t) + ∑ s ∈ Finset.univ.erase t, periodOpObj inst (disp' s) :=
      (Finset.add_sum_erase Finset.univ (fun s ↦ periodOpObj inst (disp' s))
        (Finset.mem_univ t)).symm
    have hEraseEq : ∑ s ∈ Finset.univ.erase t, periodOpObj inst (disp' s) =
        ∑ s ∈ Finset.univ.erase t, periodOpObj inst (disp s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hne : s ≠ t := Finset.ne_of_mem_erase hs
      simp [disp', hne]
    have hSelf : disp' t = d' := Function.update_self t d' disp
    rw [hSumDisp, hSumDisp', hEraseEq, hSelf] at hObjLe
    exact le_of_add_le_add_right (le_of_add_le_add_left hObjLe)
  · intro hAll
    rw [isMinOn_iff]
    intro disp' hDisp'
    rw [opObj_apply, opObj_apply]
    refine add_le_add_right (Finset.sum_le_sum fun t _ ↦ ?_) _
    exact isMinOn_iff.mp (hAll t) (disp' t) (hDisp' t trivial)

private lemma sInf_opObj_pi_eq {G T : Type*} [Fintype G] [Fintype T]
    (inst : VppInstance G T) (inv : FirstStageInv G) (S : T → Set (PeriodDispatch G))
    {dispStar : T → PeriodDispatch G} (hMem : dispStar ∈ Set.univ.pi S)
    (hMin : IsMinOn (opObj inst inv) (Set.univ.pi S) dispStar) :
    sInf (opObj inst inv '' Set.univ.pi S) =
      invCostTerm inst inv.cap + ∑ t : T, sInf (periodOpObj inst '' S t) := by
  have hPeriod := (isMinOn_pi_sum_iff inst inv S hMem).mp hMin
  rw [Optimization.sInf_eq_value_of_isMinOn hMin hMem, opObj_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact (Optimization.sInf_eq_value_of_isMinOn (hPeriod t) (hMem t trivial)).symm

private lemma isClosed_periodOpFeasibleSet {G T : Type*} [Fintype G]
    (inst : VppInstance G T) (inv : FirstStageInv G) (t : T) :
    IsClosed (periodOpFeasibleSet inst inv t) := by
  have hEq : periodOpFeasibleSet inst inv t =
      {d : PeriodDispatch G | (∑ g : G, d.power g * inst.delta) + d.unserved = inst.demand t} ∩
      {d : PeriodDispatch G |
        ∀ g : G, 0 ≤ d.power g ∧ d.power g ≤ inst.capFactor g t * inv.cap g} := by
    ext d
    simp only [mem_periodOpFeasibleSet_iff, isPeriodOpFeasible_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
  have hBal : IsClosed {d : PeriodDispatch G |
      (∑ g : G, d.power g * inst.delta) + d.unserved = inst.demand t} := by
    refine isClosed_eq ?_ continuous_const
    refine continuous_add.comp (Continuous.prodMk ?_ PeriodDispatch.continuous_unserved)
    exact continuous_finsetSum Finset.univ fun g _ ↦
      (PeriodDispatch.continuous_power g).mul continuous_const
  have hPow : IsClosed {d : PeriodDispatch G |
      ∀ g : G, 0 ≤ d.power g ∧ d.power g ≤ inst.capFactor g t * inv.cap g} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun g ↦ IsClosed.and ?_ ?_
    · exact isClosed_le continuous_const (PeriodDispatch.continuous_power g)
    · exact isClosed_le (PeriodDispatch.continuous_power g) continuous_const
  rw [hEq]
  exact hBal.inter hPow

end PrivateHelpers

/-! ### 3. Single-period operational subproblem -/

section SinglePeriodOp

variable {G T : Type*}

/-- Zero-generation dispatch at period `t` serving all demand via non-supplied energy `D_t`. -/
def zeroPeriodDispatch (inst : VppInstance G T) (t : T) : PeriodDispatch G :=
  ⟨0, inst.demand t⟩

lemma zeroPeriodDispatch_def (inst : VppInstance G T) (t : T) :
    zeroPeriodDispatch inst t = ⟨0, inst.demand t⟩ := rfl

@[simp, grind =] lemma zeroPeriodDispatch_power (inst : VppInstance G T) (t : T) :
    (zeroPeriodDispatch inst t).power = 0 := rfl

@[simp, grind =] lemma zeroPeriodDispatch_unserved (inst : VppInstance G T) (t : T) :
    (zeroPeriodDispatch inst t).unserved = inst.demand t := rfl

/-- If every generator has nonnegative minimum capacity `0 ≤ \underline{X}_g`, then any
investment-feasible first-stage plan satisfies `0 ≤ x_g` for all `g`. -/
theorem invFeasible_cap_nonneg (inst : VppInstance G T) {inv : FirstStageInv G}
    (hCapMin : ∀ g : G, 0 ≤ inst.capMin g) (hInv : IsInvFeasible inst inv) :
    ∀ g : G, 0 ≤ inv.cap g := by
  intro g
  have hInv' := isInvFeasible_iff.mp hInv
  have hc := hInv'.2 g
  rcases hInv'.1 g with hb0 | hb1
  · rw [hb0, zero_mul] at hc; exact hc.1
  · rw [hb1, one_mul] at hc; exact le_trans (hCapMin g) hc.1

/-- Zero-power dispatch is period-`t` operationally feasible whenever `0 ≤ F_{g,t} x_g` for
every generator `g`. -/
theorem zeroPeriodDispatch_isPeriodOpFeasible [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) (hCap : ∀ g : G, 0 ≤ inst.capFactor g t * inv.cap g) :
    IsPeriodOpFeasible inst inv t (zeroPeriodDispatch inst t) := by
  rw [isPeriodOpFeasible_iff]
  exact ⟨by simp, fun g ↦ ⟨by simp, by simpa using hCap g⟩⟩

/-- When `0 ≤ F_{g,t}` and `0 ≤ \underline{X}_g`, any investment-feasible `inv` admits
`zeroPeriodDispatch inst t` as a feasible period-`t` dispatch. -/
theorem zeroPeriodDispatch_isPeriodOpFeasible_of_inv [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) (hFac : ∀ g : G, 0 ≤ inst.capFactor g t)
    (hCapMin : ∀ g : G, 0 ≤ inst.capMin g) (hInv : IsInvFeasible inst inv) :
    IsPeriodOpFeasible inst inv t (zeroPeriodDispatch inst t) :=
  zeroPeriodDispatch_isPeriodOpFeasible inst inv t fun g ↦
    mul_nonneg (hFac g) (invFeasible_cap_nonneg inst hCapMin hInv g)

/-- The single-period operational feasible set `periodOpFeasibleSet inst inv t` is unconditionally
compact in `PeriodDispatch G`. -/
theorem isCompact_periodOpFeasibleSet [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) :
    IsCompact (periodOpFeasibleSet inst inv t) := by
  let pHi : G → ℝ := fun g ↦ max 0 (inst.capFactor g t * inv.cap g)
  let uHi : ℝ := |inst.demand t| + ∑ g : G, pHi g * |inst.delta|
  let prodBox : Set ((G → ℝ) × ℝ) :=
    (Set.univ.pi fun g ↦ Set.Icc (0 : ℝ) (pHi g)) ×ˢ Set.Icc (-uHi) uHi
  have hBoxProd : IsCompact prodBox :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hBox : IsCompact ((periodDispatchHomeomorph G).symm '' prodBox) :=
    hBoxProd.image (periodDispatchHomeomorph G).symm.continuous
  refine hBox.of_isClosed_subset (isClosed_periodOpFeasibleSet inst inv t) ?_
  intro d hd
  have hFd := mem_periodOpFeasibleSet_iff.mp hd
  rw [isPeriodOpFeasible_iff] at hFd
  have hPowMem : ∀ g : G, d.power g ∈ Set.Icc (0 : ℝ) (pHi g) := fun g ↦
    ⟨(hFd.2 g).1, le_trans (hFd.2 g).2 (le_max_right _ _)⟩
  have hEq : d.unserved = inst.demand t - ∑ g : G, d.power g * inst.delta := by
    linarith [hFd.1]
  have hSumAbs : |∑ g : G, d.power g * inst.delta| ≤ ∑ g : G, pHi g * |inst.delta| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun g _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hPowMem g).1]
    exact mul_le_mul_of_nonneg_right (hPowMem g).2 (abs_nonneg _)
  have hUnsAbs : |d.unserved| ≤ uHi := by
    rw [hEq]
    linarith [abs_sub (inst.demand t) (∑ g : G, d.power g * inst.delta), hSumAbs]
  refine ⟨d.toProd, ⟨fun g _ ↦ hPowMem g, abs_le.mp hUnsAbs⟩, ?_⟩
  exact PeriodDispatch.ofProd_toProd d

/-- Every nonempty single-period operational feasible set attains a global minimizer. -/
theorem exists_isMinOn_periodOp [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) (hNe : (periodOpFeasibleSet inst inv t).Nonempty) :
    ∃ dStar ∈ periodOpFeasibleSet inst inv t,
      IsMinOn (periodOpObj inst) (periodOpFeasibleSet inst inv t) dStar :=
  (isCompact_periodOpFeasibleSet inst inv t).exists_isMinOn hNe
    (continuous_periodOpObj inst).continuousOn

/-- Under `0 ≤ F_{g,t}` and `0 ≤ \underline{X}_g`, every investment-feasible `inv` admits a
period-`t` operational minimizer. -/
theorem exists_isMinOn_periodOp_of_inv [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) (hFac : ∀ g : G, 0 ≤ inst.capFactor g t)
    (hCapMin : ∀ g : G, 0 ≤ inst.capMin g) (hInv : IsInvFeasible inst inv) :
    ∃ dStar ∈ periodOpFeasibleSet inst inv t,
      IsMinOn (periodOpObj inst) (periodOpFeasibleSet inst inv t) dStar :=
  exists_isMinOn_periodOp inst inv t
    ⟨zeroPeriodDispatch inst t,
      zeroPeriodDispatch_isPeriodOpFeasible_of_inv inst inv t hFac hCapMin hInv⟩

/-- The period-`t` operational objective image is bounded below when feasible. -/
theorem bddBelow_periodOpObj_image [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) (hNe : (periodOpFeasibleSet inst inv t).Nonempty) :
    BddBelow (periodOpObj inst '' periodOpFeasibleSet inst inv t) := by
  obtain ⟨dStar, _, hMin⟩ := exists_isMinOn_periodOp inst inv t hNe
  exact ⟨periodOpObj inst dStar, by rintro _ ⟨d, hd, rfl⟩; exact isMinOn_iff.mp hMin d hd⟩

/-- Every period-`t` feasible dispatch satisfies
`periodOpOptVal inst inv t ≤ periodOpObj inst d`. -/
theorem periodOpOptVal_le [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) {d : PeriodDispatch G}
    (hd : d ∈ periodOpFeasibleSet inst inv t) :
    periodOpOptVal inst inv t ≤ periodOpObj inst d := by
  rw [periodOpOptVal_apply]
  exact csInf_le (bddBelow_periodOpObj_image inst inv t ⟨d, hd⟩) ⟨d, hd, rfl⟩

/-- Any lower bound on `periodOpObj inst` over a nonempty `periodOpFeasibleSet inst inv t` bounds
`periodOpOptVal inst inv t` below. -/
theorem le_periodOpOptVal [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) (hNe : (periodOpFeasibleSet inst inv t).Nonempty)
    {m : ℝ} (hm : ∀ d ∈ periodOpFeasibleSet inst inv t, m ≤ periodOpObj inst d) :
    m ≤ periodOpOptVal inst inv t := by
  rw [periodOpOptVal_apply]
  exact le_csInf (hNe.image _) (by rintro _ ⟨d, hd, rfl⟩; exact hm d hd)

/-- A period-`t` feasible dispatch minimizes `periodOpObj inst` iff its objective equals
`periodOpOptVal inst inv t`. -/
theorem isMinOn_periodOp_iff_obj_eq_optVal [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) {d : PeriodDispatch G}
    (hd : d ∈ periodOpFeasibleSet inst inv t) :
    IsMinOn (periodOpObj inst) (periodOpFeasibleSet inst inv t) d ↔
      periodOpObj inst d = periodOpOptVal inst inv t := by
  rw [periodOpOptVal_apply]
  exact isMinOn_iff_eq_sInf_of_bddBelow (bddBelow_periodOpObj_image inst inv t ⟨d, hd⟩) hd

end SinglePeriodOp

/-! ### 4. Parallel time-period decomposition -/

section ParallelDecomposition

variable {G T : Type*}

/-- The horizon-wide operational feasible set factors as the Cartesian product
`Set.univ.pi (fun t ↦ periodOpFeasibleSet inst inv t)`. -/
theorem opFeasibleSet_eq_pi [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G) :
    opFeasibleSet inst inv = Set.univ.pi (fun t ↦ periodOpFeasibleSet inst inv t) := by
  ext disp
  simp only [mem_opFeasibleSet_iff, isOpFeasible_iff, Set.mem_pi, Set.mem_univ,
    forall_true_left, mem_periodOpFeasibleSet_iff]

/-- The horizon-wide operational feasible set is nonempty iff every single-period operational
feasible set is nonempty. -/
theorem opFeasibleSet_nonempty_iff [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) :
    (opFeasibleSet inst inv).Nonempty ↔ ∀ t : T, (periodOpFeasibleSet inst inv t).Nonempty := by
  rw [opFeasibleSet_eq_pi, Set.univ_pi_nonempty_iff]

/-- The horizon-wide operational feasible set is compact in `T → PeriodDispatch G`. -/
theorem isCompact_opFeasibleSet [Fintype G] (inst : VppInstance G T) (inv : FirstStageInv G) :
    IsCompact (opFeasibleSet inst inv) := by
  rw [opFeasibleSet_eq_pi]
  exact isCompact_univ_pi (isCompact_periodOpFeasibleSet inst inv)

/-- If every period-`t` operational feasible set is nonempty, then the horizon-wide operational
problem attains a global minimizer. -/
theorem exists_isMinOn_op [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) (hNe : ∀ t : T, (periodOpFeasibleSet inst inv t).Nonempty) :
    ∃ dispStar ∈ opFeasibleSet inst inv,
      IsMinOn (opObj inst inv) (opFeasibleSet inst inv) dispStar :=
  (isCompact_opFeasibleSet inst inv).exists_isMinOn
    ((opFeasibleSet_nonempty_iff inst inv).mpr hNe)
    (continuous_opObj inst inv).continuousOn

/-- Parallel decomposition of operational optimality: a feasible dispatch `disp` minimizes
`opObj inst inv` over `opFeasibleSet inst inv` iff `disp t` minimizes `periodOpObj inst` over
`periodOpFeasibleSet inst inv t` for every `t : T`. -/
theorem isMinOn_op_iff_forall_isMinOn_periodOp [Fintype G] [Fintype T]
    (inst : VppInstance G T) (inv : FirstStageInv G) {disp : T → PeriodDispatch G}
    (hDisp : disp ∈ opFeasibleSet inst inv) :
    IsMinOn (opObj inst inv) (opFeasibleSet inst inv) disp ↔
      ∀ t : T, IsMinOn (periodOpObj inst) (periodOpFeasibleSet inst inv t) (disp t) := by
  rw [opFeasibleSet_eq_pi] at hDisp ⊢
  exact isMinOn_pi_sum_iff inst inv (fun t ↦ periodOpFeasibleSet inst inv t) hDisp

/-- Additive decomposition of the operational optimal value across time periods `t ∈ T`. -/
theorem opOptVal_eq_invCost_add_sum_periodOpOptVal [Fintype G] [Fintype T]
    (inst : VppInstance G T) (inv : FirstStageInv G)
    (hNe : ∀ t : T, (periodOpFeasibleSet inst inv t).Nonempty) :
    opOptVal inst inv = invCostTerm inst inv.cap + ∑ t : T, periodOpOptVal inst inv t := by
  obtain ⟨dispStar, hMem, hMin⟩ := exists_isMinOn_op inst inv hNe
  rw [opFeasibleSet_eq_pi] at hMem hMin
  rw [opOptVal_apply, opFeasibleSet_eq_pi]
  simp only [periodOpOptVal_apply]
  exact sInf_opObj_pi_eq inst inv (fun t ↦ periodOpFeasibleSet inst inv t) hMem hMin

/-- The operational objective image is bounded below on `opFeasibleSet inst inv`. -/
theorem bddBelow_opObj_image [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) :
    BddBelow (opObj inst inv '' opFeasibleSet inst inv) :=
  ((isCompact_opFeasibleSet inst inv).image (continuous_opObj inst inv)).bddBelow

/-- Every operationally feasible dispatch satisfies `opOptVal inst inv ≤ opObj inst inv disp`. -/
theorem opOptVal_le [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) {disp : T → PeriodDispatch G}
    (hDisp : disp ∈ opFeasibleSet inst inv) :
    opOptVal inst inv ≤ opObj inst inv disp := by
  rw [opOptVal_apply]
  exact csInf_le (bddBelow_opObj_image inst inv) ⟨disp, hDisp, rfl⟩

/-- Any lower bound on `opObj inst inv` over a nonempty `opFeasibleSet inst inv` bounds
`opOptVal inst inv` below. -/
theorem le_opOptVal [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) (hNe : (opFeasibleSet inst inv).Nonempty) {m : ℝ}
    (hm : ∀ disp ∈ opFeasibleSet inst inv, m ≤ opObj inst inv disp) :
    m ≤ opOptVal inst inv := by
  rw [opOptVal_apply]
  exact le_csInf (hNe.image _) (by rintro _ ⟨disp, hDisp, rfl⟩; exact hm disp hDisp)

/-- A feasible dispatch minimizes `opObj inst inv` iff its objective equals `opOptVal inst inv`. -/
theorem isMinOn_op_iff_obj_eq_optVal [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) {disp : T → PeriodDispatch G}
    (hDisp : disp ∈ opFeasibleSet inst inv) :
    IsMinOn (opObj inst inv) (opFeasibleSet inst inv) disp ↔
      opObj inst inv disp = opOptVal inst inv := by
  rw [opOptVal_apply]
  exact isMinOn_iff_eq_sInf_of_bddBelow (bddBelow_opObj_image inst inv) hDisp

end ParallelDecomposition

/-! ### 5. Full-scale upper bounds and guaranteed full-scale feasibility -/

section UpperBounds

variable {G T : Type*}

/-- Lifting an investment-feasible `inv` and an operationally feasible `disp` yields a feasible
full-scale schedule `VppSchedule.ofStages inv disp`. -/
theorem ofStages_mem_fullScaleFeasibleSet [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) {disp : T → PeriodDispatch G}
    (hInv : IsInvFeasible inst inv) (hDisp : disp ∈ opFeasibleSet inst inv) :
    VppSchedule.ofStages inv disp ∈ fullScaleFeasibleSet inst := by
  rw [mem_fullScaleFeasibleSet_iff, isFullScaleFeasible_ofStages_iff]
  exact ⟨hInv, mem_opFeasibleSet_iff.mp hDisp⟩

/-- Any aggregated-feasible schedule `zHat` induces investment-feasible first-stage decisions
`FirstStageInv.ofSchedule zHat`. -/
theorem isInvFeasible_ofSchedule_of_isAggFeasible [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T))
    {zHat : VppSchedule G P.parts} (hAgg : IsAggFeasible inst P zHat) :
    IsInvFeasible inst (FirstStageInv.ofSchedule zHat) :=
  (isAggFeasible_iff.mp hAgg).2.2

/-- Every pair `(inv, disp)` with `IsInvFeasible inst inv` and `disp ∈ opFeasibleSet inst inv`
gives a valid upper bound `fullScaleOptVal inst ≤ opObj inst inv disp`. -/
theorem fullScaleOptVal_le_opObj [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) {disp : T → PeriodDispatch G}
    (hInv : IsInvFeasible inst inv) (hDisp : disp ∈ opFeasibleSet inst inv) :
    fullScaleOptVal inst ≤ opObj inst inv disp := by
  rw [← fullScaleObj_ofStages inst inv disp]
  exact fullScaleOptVal_le inst (ofStages_mem_fullScaleFeasibleSet inst inv hInv hDisp)

/-- For any investment-feasible `inv` with nonempty operational feasible set, the operational
optimal value bounds `fullScaleOptVal inst` above. -/
theorem fullScaleOptVal_le_opOptVal [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) (hInv : IsInvFeasible inst inv)
    (hNe : (opFeasibleSet inst inv).Nonempty) :
    fullScaleOptVal inst ≤ opOptVal inst inv :=
  le_opOptVal inst inv hNe fun _ hDisp ↦ fullScaleOptVal_le_opObj inst inv hInv hDisp

/-- Under `0 ≤ F_{g,t}` and `0 ≤ \underline{X}_g`, solving the operational problem for the
first-stage investments extracted from any aggregated-feasible `zHat` yields an optimal
operational dispatch whose lift is full-scale feasible and upper-bounds `fullScaleOptVal inst`. -/
theorem exists_op_min_of_isAggFeasible [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T))
    {zHat : VppSchedule G P.parts}
    (hFac : ∀ g : G, ∀ t : T, 0 ≤ inst.capFactor g t)
    (hCapMin : ∀ g : G, 0 ≤ inst.capMin g)
    (hAgg : IsAggFeasible inst P zHat) :
    ∃ dispStar ∈ opFeasibleSet inst (FirstStageInv.ofSchedule zHat),
      IsMinOn (opObj inst (FirstStageInv.ofSchedule zHat))
        (opFeasibleSet inst (FirstStageInv.ofSchedule zHat)) dispStar ∧
      (∀ t : T, IsMinOn (periodOpObj inst)
        (periodOpFeasibleSet inst (FirstStageInv.ofSchedule zHat) t) (dispStar t)) ∧
      VppSchedule.ofStages (FirstStageInv.ofSchedule zHat) dispStar ∈ fullScaleFeasibleSet inst ∧
      fullScaleOptVal inst ≤
        fullScaleObj inst (VppSchedule.ofStages (FirstStageInv.ofSchedule zHat) dispStar) := by
  let inv := FirstStageInv.ofSchedule zHat
  have hInv : IsInvFeasible inst inv :=
    isInvFeasible_ofSchedule_of_isAggFeasible inst P hAgg
  have hNe : ∀ t : T, (periodOpFeasibleSet inst inv t).Nonempty := fun t ↦
    ⟨zeroPeriodDispatch inst t,
      zeroPeriodDispatch_isPeriodOpFeasible_of_inv inst inv t (fun g ↦ hFac g t) hCapMin hInv⟩
  obtain ⟨dispStar, hDisp, hMin⟩ := exists_isMinOn_op inst inv hNe
  have hPeriod := (isMinOn_op_iff_forall_isMinOn_periodOp inst inv hDisp).mp hMin
  have hFull := ofStages_mem_fullScaleFeasibleSet inst inv hInv hDisp
  exact ⟨dispStar, hDisp, hMin, hPeriod, hFull, fullScaleOptVal_le inst hFull⟩

end UpperBounds

/-! ### 6. Nonnegative unserved-demand (`0 ≤ d^{ns}`) operational counterparts -/

section NonnegNsOperational

variable {G T : Type*}

/-- Under `0 ≤ D_t` and `0 ≤ F_{g,t} x_g`, `zeroPeriodDispatch inst t` satisfies `0 ≤ d^{ns}`. -/
theorem zeroPeriodDispatch_isPeriodOpNonnegNsFeasible [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T)
    (hCap : ∀ g : G, 0 ≤ inst.capFactor g t * inv.cap g) (hDem : 0 ≤ inst.demand t) :
    IsPeriodOpNonnegNsFeasible inst inv t (zeroPeriodDispatch inst t) :=
  ⟨zeroPeriodDispatch_isPeriodOpFeasible inst inv t hCap, by simpa using hDem⟩

/-- Under `0 ≤ F_{g,t}`, `0 ≤ \underline{X}_g`, and `0 ≤ D_t`, any investment-feasible `inv`
admits `zeroPeriodDispatch inst t` in `periodOpNonnegNsFeasibleSet inst inv t`. -/
theorem zeroPeriodDispatch_isPeriodOpNonnegNsFeasible_of_inv [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) (hFac : ∀ g : G, 0 ≤ inst.capFactor g t)
    (hCapMin : ∀ g : G, 0 ≤ inst.capMin g) (hDem : 0 ≤ inst.demand t)
    (hInv : IsInvFeasible inst inv) :
    IsPeriodOpNonnegNsFeasible inst inv t (zeroPeriodDispatch inst t) :=
  ⟨zeroPeriodDispatch_isPeriodOpFeasible_of_inv inst inv t hFac hCapMin hInv, by simpa using hDem⟩

/-- The `0 ≤ d^{ns}` single-period operational feasible set is compact in `PeriodDispatch G`. -/
theorem isCompact_periodOpNonnegNsFeasibleSet [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) :
    IsCompact (periodOpNonnegNsFeasibleSet inst inv t) := by
  have hClosedNs : IsClosed {d : PeriodDispatch G | 0 ≤ d.unserved} :=
    isClosed_le continuous_const PeriodDispatch.continuous_unserved
  have hEq : periodOpNonnegNsFeasibleSet inst inv t =
      periodOpFeasibleSet inst inv t ∩ {d : PeriodDispatch G | 0 ≤ d.unserved} := by
    ext d
    simp only [mem_periodOpNonnegNsFeasibleSet_iff, isPeriodOpNonnegNsFeasible_iff,
      Set.mem_inter_iff, mem_periodOpFeasibleSet_iff, Set.mem_ofPred_eq]
  rw [hEq]
  exact (isCompact_periodOpFeasibleSet inst inv t).inter_right hClosedNs

/-- Every nonempty `0 ≤ d^{ns}` single-period operational feasible set attains a minimizer. -/
theorem exists_isMinOn_periodOpNonnegNs [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T)
    (hNe : (periodOpNonnegNsFeasibleSet inst inv t).Nonempty) :
    ∃ dStar ∈ periodOpNonnegNsFeasibleSet inst inv t,
      IsMinOn (periodOpObj inst) (periodOpNonnegNsFeasibleSet inst inv t) dStar :=
  (isCompact_periodOpNonnegNsFeasibleSet inst inv t).exists_isMinOn hNe
    (continuous_periodOpObj inst).continuousOn

/-- Under `0 ≤ F_{g,t}`, `0 ≤ \underline{X}_g`, and `0 ≤ D_t`, every investment-feasible `inv`
admits a `0 ≤ d^{ns}` period-`t` operational minimizer. -/
theorem exists_isMinOn_periodOpNonnegNs_of_inv [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) (hFac : ∀ g : G, 0 ≤ inst.capFactor g t)
    (hCapMin : ∀ g : G, 0 ≤ inst.capMin g) (hDem : 0 ≤ inst.demand t)
    (hInv : IsInvFeasible inst inv) :
    ∃ dStar ∈ periodOpNonnegNsFeasibleSet inst inv t,
      IsMinOn (periodOpObj inst) (periodOpNonnegNsFeasibleSet inst inv t) dStar :=
  exists_isMinOn_periodOpNonnegNs inst inv t
    ⟨zeroPeriodDispatch inst t,
      zeroPeriodDispatch_isPeriodOpNonnegNsFeasible_of_inv inst inv t hFac hCapMin hDem hInv⟩

/-- The `0 ≤ d^{ns}` period-`t` operational objective image is bounded below when feasible. -/
theorem bddBelow_periodOpNonnegNsObj_image [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T)
    (hNe : (periodOpNonnegNsFeasibleSet inst inv t).Nonempty) :
    BddBelow (periodOpObj inst '' periodOpNonnegNsFeasibleSet inst inv t) := by
  obtain ⟨dStar, _, hMin⟩ := exists_isMinOn_periodOpNonnegNs inst inv t hNe
  exact ⟨periodOpObj inst dStar, by rintro _ ⟨d, hd, rfl⟩; exact isMinOn_iff.mp hMin d hd⟩

/-- Every `0 ≤ d^{ns}` period-`t` feasible dispatch satisfies
`periodOpNonnegNsOptVal inst inv t ≤ periodOpObj inst d`. -/
theorem periodOpNonnegNsOptVal_le [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) {d : PeriodDispatch G}
    (hd : d ∈ periodOpNonnegNsFeasibleSet inst inv t) :
    periodOpNonnegNsOptVal inst inv t ≤ periodOpObj inst d := by
  rw [periodOpNonnegNsOptVal_apply]
  exact csInf_le (bddBelow_periodOpNonnegNsObj_image inst inv t ⟨d, hd⟩) ⟨d, hd, rfl⟩

/-- Any lower bound on `periodOpObj inst` over a nonempty `periodOpNonnegNsFeasibleSet inst inv t`
bounds `periodOpNonnegNsOptVal inst inv t` below. -/
theorem le_periodOpNonnegNsOptVal [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T)
    (hNe : (periodOpNonnegNsFeasibleSet inst inv t).Nonempty)
    {m : ℝ} (hm : ∀ d ∈ periodOpNonnegNsFeasibleSet inst inv t, m ≤ periodOpObj inst d) :
    m ≤ periodOpNonnegNsOptVal inst inv t := by
  rw [periodOpNonnegNsOptVal_apply]
  exact le_csInf (hNe.image _) (by rintro _ ⟨d, hd, rfl⟩; exact hm d hd)

/-- A `0 ≤ d^{ns}` period-`t` feasible dispatch minimizes `periodOpObj inst` iff its objective
equals `periodOpNonnegNsOptVal inst inv t`. -/
theorem isMinOn_periodOpNonnegNs_iff_obj_eq_optVal [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) (t : T) {d : PeriodDispatch G}
    (hd : d ∈ periodOpNonnegNsFeasibleSet inst inv t) :
    IsMinOn (periodOpObj inst) (periodOpNonnegNsFeasibleSet inst inv t) d ↔
      periodOpObj inst d = periodOpNonnegNsOptVal inst inv t := by
  rw [periodOpNonnegNsOptVal_apply]
  exact isMinOn_iff_eq_sInf_of_bddBelow (bddBelow_periodOpNonnegNsObj_image inst inv t ⟨d, hd⟩) hd

/-- The `0 ≤ d^{ns}` horizon-wide operational feasible set factors as a Cartesian product. -/
theorem opNonnegNsFeasibleSet_eq_pi [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) :
    opNonnegNsFeasibleSet inst inv =
      Set.univ.pi (fun t ↦ periodOpNonnegNsFeasibleSet inst inv t) := by
  ext disp
  simp only [mem_opNonnegNsFeasibleSet_iff, isOpNonnegNsFeasible_iff, Set.mem_pi,
    Set.mem_univ, forall_true_left, mem_periodOpNonnegNsFeasibleSet_iff]

/-- The `0 ≤ d^{ns}` horizon-wide operational feasible set is nonempty iff every single-period
`0 ≤ d^{ns}` operational feasible set is nonempty. -/
theorem opNonnegNsFeasibleSet_nonempty_iff [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) :
    (opNonnegNsFeasibleSet inst inv).Nonempty ↔
      ∀ t : T, (periodOpNonnegNsFeasibleSet inst inv t).Nonempty := by
  rw [opNonnegNsFeasibleSet_eq_pi, Set.univ_pi_nonempty_iff]

/-- The `0 ≤ d^{ns}` horizon-wide operational feasible set is compact in `T → PeriodDispatch G`. -/
theorem isCompact_opNonnegNsFeasibleSet [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) :
    IsCompact (opNonnegNsFeasibleSet inst inv) := by
  rw [opNonnegNsFeasibleSet_eq_pi]
  exact isCompact_univ_pi (isCompact_periodOpNonnegNsFeasibleSet inst inv)

/-- If every `0 ≤ d^{ns}` period-`t` feasible set is nonempty, then the `0 ≤ d^{ns}`
horizon-wide operational problem attains a global minimizer. -/
theorem exists_isMinOn_opNonnegNs [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G)
    (hNe : ∀ t : T, (periodOpNonnegNsFeasibleSet inst inv t).Nonempty) :
    ∃ dispStar ∈ opNonnegNsFeasibleSet inst inv,
      IsMinOn (opObj inst inv) (opNonnegNsFeasibleSet inst inv) dispStar :=
  (isCompact_opNonnegNsFeasibleSet inst inv).exists_isMinOn
    ((opNonnegNsFeasibleSet_nonempty_iff inst inv).mpr hNe)
    (continuous_opObj inst inv).continuousOn

/-- Parallel period decomposition of `0 ≤ d^{ns}` operational optimality. -/
theorem isMinOn_opNonnegNs_iff_forall_isMinOn_periodOpNonnegNs [Fintype G] [Fintype T]
    (inst : VppInstance G T) (inv : FirstStageInv G) {disp : T → PeriodDispatch G}
    (hDisp : disp ∈ opNonnegNsFeasibleSet inst inv) :
    IsMinOn (opObj inst inv) (opNonnegNsFeasibleSet inst inv) disp ↔
      ∀ t : T, IsMinOn (periodOpObj inst) (periodOpNonnegNsFeasibleSet inst inv t) (disp t) := by
  rw [opNonnegNsFeasibleSet_eq_pi] at hDisp ⊢
  exact isMinOn_pi_sum_iff inst inv (fun t ↦ periodOpNonnegNsFeasibleSet inst inv t) hDisp

/-- Additive decomposition of the `0 ≤ d^{ns}` operational optimal value across time periods. -/
theorem opNonnegNsOptVal_eq_invCost_add_sum_periodOpNonnegNsOptVal [Fintype G] [Fintype T]
    (inst : VppInstance G T) (inv : FirstStageInv G)
    (hNe : ∀ t : T, (periodOpNonnegNsFeasibleSet inst inv t).Nonempty) :
    opNonnegNsOptVal inst inv =
      invCostTerm inst inv.cap + ∑ t : T, periodOpNonnegNsOptVal inst inv t := by
  obtain ⟨dispStar, hMem, hMin⟩ := exists_isMinOn_opNonnegNs inst inv hNe
  rw [opNonnegNsFeasibleSet_eq_pi] at hMem hMin
  rw [opNonnegNsOptVal_apply, opNonnegNsFeasibleSet_eq_pi]
  simp only [periodOpNonnegNsOptVal_apply]
  exact sInf_opObj_pi_eq inst inv (fun t ↦ periodOpNonnegNsFeasibleSet inst inv t) hMem hMin

/-- The `0 ≤ d^{ns}` operational objective image is bounded below on
`opNonnegNsFeasibleSet inst inv`. -/
theorem bddBelow_opNonnegNsObj_image [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) :
    BddBelow (opObj inst inv '' opNonnegNsFeasibleSet inst inv) :=
  ((isCompact_opNonnegNsFeasibleSet inst inv).image (continuous_opObj inst inv)).bddBelow

/-- Every `0 ≤ d^{ns}` operationally feasible dispatch satisfies
`opNonnegNsOptVal inst inv ≤ opObj inst inv disp`. -/
theorem opNonnegNsOptVal_le [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) {disp : T → PeriodDispatch G}
    (hDisp : disp ∈ opNonnegNsFeasibleSet inst inv) :
    opNonnegNsOptVal inst inv ≤ opObj inst inv disp := by
  rw [opNonnegNsOptVal_apply]
  exact csInf_le (bddBelow_opNonnegNsObj_image inst inv) ⟨disp, hDisp, rfl⟩

/-- Any lower bound on `opObj inst inv` over a nonempty `opNonnegNsFeasibleSet inst inv` bounds
`opNonnegNsOptVal inst inv` below. -/
theorem le_opNonnegNsOptVal [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) (hNe : (opNonnegNsFeasibleSet inst inv).Nonempty) {m : ℝ}
    (hm : ∀ disp ∈ opNonnegNsFeasibleSet inst inv, m ≤ opObj inst inv disp) :
    m ≤ opNonnegNsOptVal inst inv := by
  rw [opNonnegNsOptVal_apply]
  exact le_csInf (hNe.image _) (by rintro _ ⟨disp, hDisp, rfl⟩; exact hm disp hDisp)

/-- A `0 ≤ d^{ns}` feasible dispatch minimizes `opObj inst inv` iff its objective equals
`opNonnegNsOptVal inst inv`. -/
theorem isMinOn_opNonnegNs_iff_obj_eq_optVal [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) {disp : T → PeriodDispatch G}
    (hDisp : disp ∈ opNonnegNsFeasibleSet inst inv) :
    IsMinOn (opObj inst inv) (opNonnegNsFeasibleSet inst inv) disp ↔
      opObj inst inv disp = opNonnegNsOptVal inst inv := by
  rw [opNonnegNsOptVal_apply]
  exact isMinOn_iff_eq_sInf_of_bddBelow (bddBelow_opNonnegNsObj_image inst inv) hDisp

/-- Lifting an investment-feasible `inv` and a `0 ≤ d^{ns}` operationally feasible `disp` yields
a `0 ≤ d^{ns}` full-scale feasible schedule. -/
theorem ofStages_mem_fullScaleNonnegNsFeasibleSet [Fintype G] (inst : VppInstance G T)
    (inv : FirstStageInv G) {disp : T → PeriodDispatch G}
    (hInv : IsInvFeasible inst inv) (hDisp : disp ∈ opNonnegNsFeasibleSet inst inv) :
    VppSchedule.ofStages inv disp ∈ fullScaleNonnegNsFeasibleSet inst := by
  rw [mem_fullScaleNonnegNsFeasibleSet_iff, isFullScaleNonnegNsFeasible_ofStages_iff]
  exact ⟨hInv, mem_opNonnegNsFeasibleSet_iff.mp hDisp⟩

/-- Any `0 ≤ d^{ns}` aggregated-feasible schedule `zHat` induces investment-feasible first-stage
decisions `FirstStageInv.ofSchedule zHat`. -/
theorem isInvFeasible_ofSchedule_of_isAggNonnegNsFeasible [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T))
    {zHat : VppSchedule G P.parts} (hAgg : IsAggNonnegNsFeasible inst P zHat) :
    IsInvFeasible inst (FirstStageInv.ofSchedule zHat) :=
  isInvFeasible_ofSchedule_of_isAggFeasible inst P (isAggNonnegNsFeasible_iff.mp hAgg).1

/-- Every pair `(inv, disp)` with `IsInvFeasible inst inv` and
`disp ∈ opNonnegNsFeasibleSet inst inv` yields
`fullScaleNonnegNsOptVal inst ≤ opObj inst inv disp`. -/
theorem fullScaleNonnegNsOptVal_le_opObj [Fintype G] [Fintype T] (inst : VppInstance G T)
    (inv : FirstStageInv G) {disp : T → PeriodDispatch G}
    (hInv : IsInvFeasible inst inv) (hDisp : disp ∈ opNonnegNsFeasibleSet inst inv) :
    fullScaleNonnegNsOptVal inst ≤ opObj inst inv disp := by
  have hBdd : BddBelow (fullScaleObj inst '' fullScaleNonnegNsFeasibleSet inst) :=
    ((isCompact_fullScaleNonnegNsFeasibleSet inst).image
      (continuous_fullScaleObj inst)).bddBelow
  rw [← fullScaleObj_ofStages inst inv disp, fullScaleNonnegNsOptVal_apply]
  exact csInf_le hBdd
    ⟨VppSchedule.ofStages inv disp,
      ofStages_mem_fullScaleNonnegNsFeasibleSet inst inv hInv hDisp, rfl⟩

/-- For any investment-feasible `inv` with nonempty `0 ≤ d^{ns}` operational feasible set,
`fullScaleNonnegNsOptVal inst ≤ opNonnegNsOptVal inst inv`. -/
theorem fullScaleNonnegNsOptVal_le_opNonnegNsOptVal [Fintype G] [Fintype T]
    (inst : VppInstance G T) (inv : FirstStageInv G) (hInv : IsInvFeasible inst inv)
    (hNe : (opNonnegNsFeasibleSet inst inv).Nonempty) :
    fullScaleNonnegNsOptVal inst ≤ opNonnegNsOptVal inst inv :=
  le_opNonnegNsOptVal inst inv hNe fun _ hDisp ↦
    fullScaleNonnegNsOptVal_le_opObj inst inv hInv hDisp

/-- Under `0 ≤ F_{g,t}`, `0 ≤ \underline{X}_g`, and `0 ≤ D_t`, solving the `0 ≤ d^{ns}`
operational problem for the first-stage investments extracted from any `0 ≤ d^{ns}`
aggregated-feasible `zHat` yields an optimal `0 ≤ d^{ns}` operational dispatch whose lift is
`0 ≤ d^{ns}` full-scale feasible and upper-bounds `fullScaleNonnegNsOptVal inst`. -/
theorem exists_opNonnegNs_min_of_isAggNonnegNsFeasible [Fintype G] [Fintype T] [DecidableEq T]
    (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T))
    {zHat : VppSchedule G P.parts}
    (hFac : ∀ g : G, ∀ t : T, 0 ≤ inst.capFactor g t)
    (hCapMin : ∀ g : G, 0 ≤ inst.capMin g)
    (hDem : ∀ t : T, 0 ≤ inst.demand t)
    (hAgg : IsAggNonnegNsFeasible inst P zHat) :
    ∃ dispStar ∈ opNonnegNsFeasibleSet inst (FirstStageInv.ofSchedule zHat),
      IsMinOn (opObj inst (FirstStageInv.ofSchedule zHat))
        (opNonnegNsFeasibleSet inst (FirstStageInv.ofSchedule zHat)) dispStar ∧
      (∀ t : T, IsMinOn (periodOpObj inst)
        (periodOpNonnegNsFeasibleSet inst (FirstStageInv.ofSchedule zHat) t) (dispStar t)) ∧
      VppSchedule.ofStages (FirstStageInv.ofSchedule zHat) dispStar ∈
        fullScaleNonnegNsFeasibleSet inst ∧
      fullScaleNonnegNsOptVal inst ≤
        fullScaleObj inst (VppSchedule.ofStages (FirstStageInv.ofSchedule zHat) dispStar) := by
  let inv := FirstStageInv.ofSchedule zHat
  have hInv : IsInvFeasible inst inv :=
    isInvFeasible_ofSchedule_of_isAggNonnegNsFeasible inst P hAgg
  have hNe : ∀ t : T, (periodOpNonnegNsFeasibleSet inst inv t).Nonempty := fun t ↦
    ⟨zeroPeriodDispatch inst t,
      zeroPeriodDispatch_isPeriodOpNonnegNsFeasible_of_inv inst inv t (fun g ↦ hFac g t)
        hCapMin (hDem t) hInv⟩
  obtain ⟨dispStar, hDisp, hMin⟩ := exists_isMinOn_opNonnegNs inst inv hNe
  have hPeriod := (isMinOn_opNonnegNs_iff_forall_isMinOn_periodOpNonnegNs inst inv hDisp).mp hMin
  have hFull := ofStages_mem_fullScaleNonnegNsFeasibleSet inst inv hInv hDisp
  exact ⟨dispStar, hDisp, hMin, hPeriod, hFull, fullScaleNonnegNsOptVal_le inst hDem hFull⟩

end NonnegNsOperational

end VppPlanning
