module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eléa Prat, Richard Martin Lusby, and Pierre
Pinson, "Sufficient A Priori Conditions for the Linear Relaxation of the Energy Storage Scheduling
Problem", arXiv:2508.12999 (v1), https://arxiv.org/abs/2508.12999v1. Original paper copyright
(c) 2025 Eléa Prat, Richard Martin Lusby, and Pierre Pinson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_12999.Cancellation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exactness in Ideal Regimes, Localization to Negative Prices, and Refined MILP

This module formalizes Section 3 and Appendix B of Eléa Prat, Richard Martin Lusby, and Pierre
Pinson (`arXiv:2508.12999v1`).

## Main declarations

- **Exactness under positive prices or lossless efficiency**:
  `Papers.arxiv_2508_12999.EnergyStorage.prop1_part1`,
  `Papers.arxiv_2508_12999.EnergyStorage.prop1_part1_isExactRelaxation`,
  `Papers.arxiv_2508_12999.EnergyStorage.prop1_part2_of_isLPFeasible`,
  `Papers.arxiv_2508_12999.EnergyStorage.prop1_part2_of_isLeakageRecoverable`,
  `Papers.arxiv_2508_12999.EnergyStorage.prop1_part2_of_sMin_eq_zero`,
  `Papers.arxiv_2508_12999.EnergyStorage.prop1_part3_of_isLPFeasible`,
  `Papers.arxiv_2508_12999.EnergyStorage.prop1_part3_of_isLeakageRecoverable`, and
  `Papers.arxiv_2508_12999.EnergyStorage.prop1_part3_of_sMin_eq_zero`, together with `T = 2`
  counterexamples `prop1_part2_literal_counterexample` and `prop1_part3_literal_counterexample`
  when LP feasibility is omitted.
- **Localization of simultaneous charge/discharge and refined MILP equivalence**:
  `Papers.arxiv_2508_12999.EnergyStorage.corol1`,
  `Papers.arxiv_2508_12999.EnergyStorage.corol1_zero_price_alt`,
  `Papers.arxiv_2508_12999.EnergyStorage.corol1_dichotomy`,
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isLPOptimal_no_simultaneous_on_nonneg`,
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isMILPOptimal_of_isRefinedMILPOptimal`, and
  `Papers.arxiv_2508_12999.EnergyStorage.exists_isRefinedMILPOptimal_and_isMILPOptimal`.

## Source correspondence

Anchored to `sections/sections.tex` (`arXiv:2508.12999v1`),
Section 3: Proposition 1, Assumption 2,
Corollary 1, and Refined MILP `\eqref{pb:opt_milp_2}`, together with
`sections/appendix.tex`, Sections A–B.

## Formalization Notes

Proposition 1(2)–(3) in `sections.tex:253-254` omit an explicit LP-feasibility (or Assumption 1)
hypothesis when `S̲ > 0` and `ρ < 1`; see `prop1_part2_literal_counterexample`,
`prop1_part3_literal_counterexample`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_12999.EnergyStorage

/-! ### Exactness under positive prices or lossless efficiency, and refined MILP equivalence -/

section Prop1AndCorol1

variable {T : ℕ} (S : EnergyStorage T)

/-- Under `η < 1`, no LP-optimal schedule exhibits simultaneous charge and discharge at any period
with strictly positive market price `0 < C t`. -/
theorem charge_or_discharge_eq_zero_of_isLPOptimal_of_pos {C : Fin T → ℝ}
    (hlossy : S.roundTripEff < 1) {x : StorageSchedule T} (hx : IsLPOptimal S C x)
    {t : Fin T} (hCt : 0 < C t) :
    x.charge t = 0 ∨ x.discharge t = 0 := by
  rw [isLPOptimal_def] at hx
  by_contra hboth
  push Not at hboth
  have hc : 0 < x.charge t :=
    lt_of_le_of_ne (hx.1.charge_nonneg t) (Ne.symm hboth.1)
  have hd : 0 < x.discharge t :=
    lt_of_le_of_ne (hx.1.discharge_nonneg t) (Ne.symm hboth.2)
  have hfeas' := cancelSimultaneousCD_isLPFeasible S (R := {t}) hx.1
  have hsim : HasSimultaneousCDAt x t := (hasSimultaneousCDAt_iff x t).mpr ⟨hc, hd⟩
  have hlt := profit_lt_profit_cancelSimultaneousCD_singleton S C hCt hlossy hsim
  have hle := hx.2 _ hfeas'
  linarith

/-- If `negPriceSet C ∪ zeroPriceSet C = ∅` (all prices are strictly positive) and `η < 1`, then
every LP-optimal schedule satisfies complementarity. -/
theorem prop1_part1 {C : Fin T → ℝ}
    (hpos : negPriceSet C ∪ zeroPriceSet C = ∅) (hlossy : S.roundTripEff < 1) :
    {x : StorageSchedule T | IsLPOptimal S C x ∧ IsCCFeasible S x} =
      {x : StorageSchedule T | IsLPOptimal S C x} := by
  ext x
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
  rw [isCCFeasible_def]
  refine ⟨(isLPOptimal_def S C x).mp hx |>.1, fun t ↦ ?_⟩
  have hCt : 0 < C t := (negPriceSet_union_zeroPriceSet_eq_empty_iff C).mp hpos t
  rcases charge_or_discharge_eq_zero_of_isLPOptimal_of_pos S hlossy hx hCt with h0 | h0 <;>
    simp [h0]

/-- If all market prices are strictly positive, `η < 1`, and the LP feasible set is nonempty, then
the linear relaxation is exact. -/
theorem prop1_part1_isExactRelaxation {C : Fin T → ℝ}
    (hpos : negPriceSet C ∪ zeroPriceSet C = ∅) (hlossy : S.roundTripEff < 1)
    (hfeas : ∃ x : StorageSchedule T, IsLPFeasible S x) :
    IsExactRelaxation S C := by
  obtain ⟨x, hxLP⟩ := exists_isLPOptimal_of_isLPFeasible S C hfeas
  have hmem : x ∈ {y : StorageSchedule T | IsLPOptimal S C y} := hxLP
  rw [← prop1_part1 S hpos hlossy] at hmem
  exact (isExactRelaxation_def S C).mpr ⟨x, hmem⟩

/-- Under lossless round-trip efficiency `η = 1` and nonempty LP feasible set, the linear
relaxation is exact. -/
theorem prop1_part2_of_isLPFeasible (C : Fin T → ℝ)
    (heta : S.roundTripEff = 1) (hfeas : ∃ x : StorageSchedule T, IsLPFeasible S x) :
    IsExactRelaxation S C := by
  obtain ⟨x, hx⟩ := exists_isLPOptimal_of_isLPFeasible S C hfeas
  rw [isLPOptimal_def] at hx
  let x' := cancelSimultaneousCD S Finset.univ x
  have hx'Feas : IsLPFeasible S x' := cancelSimultaneousCD_isLPFeasible S hx.1
  have hprofit : profit S C x ≤ profit S C x' :=
    profit_le_profit_cancelSimultaneousCD S C Finset.univ hx.1 fun _ _ ↦ by simp [heta]
  have hx'Opt : IsLPOptimal S C x' :=
    (isLPOptimal_def S C x').mpr ⟨hx'Feas, fun y hy ↦ (hx.2 y hy).trans hprofit⟩
  have hx'CC : IsCCFeasible S x' :=
    (isCCFeasible_def S x').mpr
      ⟨hx'Feas, fun t ↦ cancelSimultaneousCD_mul_eq_zero_of_mem S (Finset.mem_univ t)⟩
  exact (isExactRelaxation_def S C).mpr ⟨x', hx'Opt, hx'CC⟩

/-- Under lossless round-trip efficiency `η = 1` and `IsLeakageRecoverable`, the linear relaxation
is exact. -/
theorem prop1_part2_of_isLeakageRecoverable (C : Fin T → ℝ)
    (heta : S.roundTripEff = 1) (hrec : S.IsLeakageRecoverable) :
    IsExactRelaxation S C :=
  prop1_part2_of_isLPFeasible S C heta (exists_isLPFeasible_of_isLeakageRecoverable S hrec)

/-- Under lossless round-trip efficiency `η = 1` and `S̲ = 0`, the linear relaxation is exact. -/
theorem prop1_part2_of_sMin_eq_zero (C : Fin T → ℝ)
    (heta : S.roundTripEff = 1) (hsmin : S.sMin = 0) :
    IsExactRelaxation S C :=
  prop1_part2_of_isLPFeasible S C heta (exists_isLPFeasible_of_sMin_eq_zero S hsmin)

/-- Whenever `negPriceSet C = ∅` (all prices are nonnegative) and the LP feasible set is nonempty,
the linear relaxation is exact. -/
theorem prop1_part3_of_isLPFeasible {C : Fin T → ℝ}
    (hnonneg : negPriceSet C = ∅) (hfeas : ∃ x : StorageSchedule T, IsLPFeasible S x) :
    IsExactRelaxation S C := by
  obtain ⟨x, hx⟩ := exists_isLPOptimal_of_isLPFeasible S C hfeas
  rw [isLPOptimal_def] at hx
  have hC : ∀ t : Fin T, 0 ≤ C t := (negPriceSet_eq_empty_iff C).mp hnonneg
  let x' := cancelSimultaneousCD S Finset.univ x
  have hx'Feas : IsLPFeasible S x' := cancelSimultaneousCD_isLPFeasible S hx.1
  have hprofit : profit S C x ≤ profit S C x' :=
    profit_le_profit_cancelSimultaneousCD S C Finset.univ hx.1 fun t _ ↦
      mul_nonneg (hC t) (sub_nonneg.mpr S.roundTripEff_le_one)
  have hx'Opt : IsLPOptimal S C x' :=
    (isLPOptimal_def S C x').mpr ⟨hx'Feas, fun y hy ↦ (hx.2 y hy).trans hprofit⟩
  have hx'CC : IsCCFeasible S x' :=
    (isCCFeasible_def S x').mpr
      ⟨hx'Feas, fun t ↦ cancelSimultaneousCD_mul_eq_zero_of_mem S (Finset.mem_univ t)⟩
  exact (isExactRelaxation_def S C).mpr ⟨x', hx'Opt, hx'CC⟩

/-- Whenever `negPriceSet C = ∅` and `IsLeakageRecoverable` holds, the linear relaxation is
exact. -/
theorem prop1_part3_of_isLeakageRecoverable {C : Fin T → ℝ}
    (hnonneg : negPriceSet C = ∅) (hrec : S.IsLeakageRecoverable) :
    IsExactRelaxation S C :=
  prop1_part3_of_isLPFeasible S hnonneg (exists_isLPFeasible_of_isLeakageRecoverable S hrec)

/-- Whenever `negPriceSet C = ∅` and `S̲ = 0`, the linear relaxation is exact. -/
theorem prop1_part3_of_sMin_eq_zero {C : Fin T → ℝ}
    (hnonneg : negPriceSet C = ∅) (hsmin : S.sMin = 0) :
    IsExactRelaxation S C :=
  prop1_part3_of_isLPFeasible S hnonneg (exists_isLPFeasible_of_sMin_eq_zero S hsmin)

/-- Under `IsLossyAndNegPrice`, if an LP-optimal schedule exhibits simultaneous charge and
discharge in period `t`, then `t ∈ negPriceSet C ∪ zeroPriceSet C`. -/
theorem corol1 {C : Fin T → ℝ} (hass : S.IsLossyAndNegPrice C)
    {x : StorageSchedule T} (hx : IsLPOptimal S C x) {t : Fin T}
    (hsim : HasSimultaneousCDAt x t) :
    t ∈ negPriceSet C ∪ zeroPriceSet C := by
  rw [isLossyAndNegPrice_def] at hass
  rw [hasSimultaneousCDAt_def] at hsim
  rw [negPriceSet_union_zeroPriceSet_eq_nonpos]
  by_contra hpos
  rw [not_le] at hpos
  rcases charge_or_discharge_eq_zero_of_isLPOptimal_of_pos S hass.1 hx hpos with hc | hd
  · linarith [hsim.1]
  · linarith [hsim.2]

/-- Canceling simultaneous charge and discharge on `zeroPriceSet C` transforms any LP-optimal
schedule `x` into an alternative LP-optimal schedule `x'` with identical state trajectory, zero
simultaneous charge and discharge on `zeroPriceSet C`, and unchanged power flows where `C t ≠ 0`. -/
theorem corol1_zero_price_alt {C : Fin T → ℝ}
    {x : StorageSchedule T} (hx : IsLPOptimal S C x) :
    ∃ x' : StorageSchedule T,
      IsLPOptimal S C x' ∧
      x'.state = x.state ∧
      (∀ t : Fin T, C t = 0 → x'.charge t * x'.discharge t = 0) ∧
      (∀ t : Fin T, C t ≠ 0 → x'.charge t = x.charge t ∧ x'.discharge t = x.discharge t) := by
  rw [isLPOptimal_def] at hx
  let x' := cancelSimultaneousCD S (zeroPriceSet C) x
  have hfeas : IsLPFeasible S x' := cancelSimultaneousCD_isLPFeasible S hx.1
  have hprofit : profit S C x ≤ profit S C x' :=
    profit_le_profit_cancelSimultaneousCD S C (zeroPriceSet C) hx.1 fun t ht ↦ by
      have h0 : C t = 0 := (mem_zeroPriceSet C).mp ht
      simp [h0]
  have hx'Opt : IsLPOptimal S C x' :=
    (isLPOptimal_def S C x').mpr ⟨hfeas, fun y hy ↦ (hx.2 y hy).trans hprofit⟩
  have hstate : x'.state = x.state := by
    ext t
    exact cancelSimultaneousCD_state S (zeroPriceSet C) x t
  refine ⟨x', hx'Opt, hstate, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact cancelSimultaneousCD_mul_eq_zero_of_mem S ((mem_zeroPriceSet C).mpr ht)
  · have hnt : t ∉ zeroPriceSet C := fun hmem ↦ ht ((mem_zeroPriceSet C).mp hmem)
    exact cancelSimultaneousCD_charge_discharge_of_notMem S x hnt

/-- Combined dichotomy for LP-optimal schedules under `IsLossyAndNegPrice`: at each period `t`,
either `x` has no simultaneous charge and discharge, or `t ∈ negPriceSet C`, or `t ∈ zeroPriceSet C`
and there exists an alternative LP-optimal schedule without simultaneous charge and discharge at
`t`. -/
theorem corol1_dichotomy {C : Fin T → ℝ} (hass : S.IsLossyAndNegPrice C)
    {x : StorageSchedule T} (hx : IsLPOptimal S C x) (t : Fin T) :
    ¬ HasSimultaneousCDAt x t ∨
      t ∈ negPriceSet C ∨
      (t ∈ zeroPriceSet C ∧ ∃ x' : StorageSchedule T,
        IsLPOptimal S C x' ∧ ¬ HasSimultaneousCDAt x' t) := by
  by_cases hsim : HasSimultaneousCDAt x t
  · have hmem := corol1 S hass hx hsim
    rcases Finset.mem_union.mp hmem with hneg | hzero
    · exact Or.inr (Or.inl hneg)
    · obtain ⟨x', hx'opt, _, hx'0, _⟩ := corol1_zero_price_alt S hx
      have h0 : C t = 0 := (mem_zeroPriceSet C).mp hzero
      have hmul := hx'0 t h0
      refine Or.inr (Or.inr ⟨hzero, x', hx'opt, fun hsim' ↦ ?_⟩)
      rw [hasSimultaneousCDAt_def] at hsim'
      have hpos := mul_pos hsim'.1 hsim'.2
      linarith
  · exact Or.inl hsim

/-- Under `η < 1`, every LP-optimal schedule `x` can be replaced by an LP-optimal schedule `x'`
with identical state trajectory that has no simultaneous charge and discharge on `nonnegPriceSet C`
and agrees with `x` on `negPriceSet C`. -/
theorem exists_isLPOptimal_no_simultaneous_on_nonneg {C : Fin T → ℝ}
    (hlossy : S.roundTripEff < 1) {x : StorageSchedule T} (hx : IsLPOptimal S C x) :
    ∃ x' : StorageSchedule T,
      IsLPOptimal S C x' ∧
      x'.state = x.state ∧
      (∀ t : Fin T, 0 ≤ C t → x'.charge t * x'.discharge t = 0) ∧
      (∀ t : Fin T, C t < 0 → x'.charge t = x.charge t ∧ x'.discharge t = x.discharge t) := by
  obtain ⟨x', hx'opt, hstate, hx'0, hx'ne0⟩ := corol1_zero_price_alt S hx
  refine ⟨x', hx'opt, hstate, fun t ht ↦ ?_, fun t ht ↦ hx'ne0 t (ne_of_lt ht)⟩
  rcases eq_or_lt_of_le ht with h0 | hpos
  · exact hx'0 t h0.symm
  · rcases charge_or_discharge_eq_zero_of_isLPOptimal_of_pos S hlossy hx'opt hpos with hc | hd
    · simp [hc]
    · simp [hd]

/-- Under `η < 1`, every optimal solution `(x, uC, uD)` of the refined MILP relaxation yields an
optimal solution `(x', vC, vD)` of the full MILP formulation with equal arbitrage profit. -/
theorem exists_isMILPOptimal_of_isRefinedMILPOptimal {C : Fin T → ℝ}
    (hlossy : S.roundTripEff < 1) {x : StorageSchedule T} {uC uD : Fin T → ℕ}
    (hopt : IsRefinedMILPOptimal S C x uC uD) :
    ∃ (x' : StorageSchedule T) (vC vD : Fin T → ℕ),
      IsMILPOptimal S C x' vC vD ∧ profit S C x' = profit S C x := by
  rw [isRefinedMILPOptimal_def] at hopt
  obtain ⟨hxLP, hcomp⟩ := (exists_isRefinedMILPFeasible_iff S C x).mp ⟨uC, uD, hopt.1⟩
  let x' := cancelSimultaneousCD S (zeroPriceSet C) x
  have hx'LP : IsLPFeasible S x' := cancelSimultaneousCD_isLPFeasible S hxLP
  have hx'profit : profit S C x' = profit S C x := by
    apply sub_eq_zero.mp
    rw [profit_cancelSimultaneousCD_sub]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have h0 : C t = 0 := (mem_zeroPriceSet C).mp ht
    simp [h0]
  have hx'max : ∀ (y : StorageSchedule T) (wC wD : Fin T → ℕ),
      IsRefinedMILPFeasible S C y wC wD → profit S C y ≤ profit S C x' := by
    intro y wC wD hy
    rw [hx'profit]
    exact hopt.2 y wC wD hy
  have hx'CC : IsCCFeasible S x' := by
    rw [isCCFeasible_def]
    refine ⟨hx'LP, fun t ↦ ?_⟩
    by_cases hneg : C t < 0
    · have hnot : t ∉ zeroPriceSet C := fun hmem ↦ by
        have h0 : C t = 0 := (mem_zeroPriceSet C).mp hmem
        linarith
      have hcd := cancelSimultaneousCD_charge_discharge_of_notMem S x hnot
      rw [hcd.1, hcd.2]
      exact hcomp t hneg
    · by_cases hzero : C t = 0
      · exact cancelSimultaneousCD_mul_eq_zero_of_mem S ((mem_zeroPriceSet C).mpr hzero)
      · have hpos : 0 < C t := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hzero)
        by_contra hmul
        have hc : 0 < x'.charge t :=
          lt_of_le_of_ne (hx'LP.charge_nonneg t) (left_ne_zero_of_mul hmul).symm
        have hd : 0 < x'.discharge t :=
          lt_of_le_of_ne (hx'LP.discharge_nonneg t) (right_ne_zero_of_mul hmul).symm
        let y := cancelSimultaneousCD S {t} x'
        have hyLP : IsLPFeasible S y := cancelSimultaneousCD_isLPFeasible S hx'LP
        have hycomp : ∀ s : Fin T, C s < 0 → y.charge s * y.discharge s = 0 := by
          intro s hs
          by_cases hst : s = t
          · subst hst; linarith
          · have hsnt : s ∉ ({t} : Finset (Fin T)) := by simp [hst]
            have hcd := cancelSimultaneousCD_charge_discharge_of_notMem S x' hsnt
            rw [hcd.1, hcd.2]
            have hsnt0 : s ∉ zeroPriceSet C := fun hmem ↦ by
              have h0 : C s = 0 := (mem_zeroPriceSet C).mp hmem
              linarith
            have hcd0 := cancelSimultaneousCD_charge_discharge_of_notMem S x hsnt0
            rw [hcd0.1, hcd0.2]
            exact hcomp s hs
        obtain ⟨wC, wD, hyR⟩ := (exists_isRefinedMILPFeasible_iff S C y).mpr ⟨hyLP, hycomp⟩
        have hsim : HasSimultaneousCDAt x' t := (hasSimultaneousCDAt_iff x' t).mpr ⟨hc, hd⟩
        have hlt := profit_lt_profit_cancelSimultaneousCD_singleton S C hpos hlossy hsim
        have hle := hx'max y wC wD hyR
        linarith
  obtain ⟨vC, vD, hx'MILP⟩ := (exists_isMILPFeasible_iff_isCCFeasible S x').mpr hx'CC
  refine ⟨x', vC, vD, (isMILPOptimal_def S C x' vC vD).mpr ⟨hx'MILP, fun y wC wD hyMILP ↦ ?_⟩,
    hx'profit⟩
  exact hx'max y wC wD (hyMILP.isRefinedMILPFeasible S C)

/-- Whenever `η < 1` and the LP feasible set is nonempty, there exists a tuple `(x, vC, vD)`
simultaneously optimal for both the refined MILP relaxation and the full MILP formulation. -/
theorem exists_isRefinedMILPOptimal_and_isMILPOptimal {C : Fin T → ℝ}
    (hlossy : S.roundTripEff < 1) (hfeas : ∃ x : StorageSchedule T, IsLPFeasible S x) :
    ∃ (x : StorageSchedule T) (vC vD : Fin T → ℕ),
      IsRefinedMILPOptimal S C x vC vD ∧ IsMILPOptimal S C x vC vD := by
  obtain ⟨x0, hx0⟩ := hfeas
  let x1 := cancelSimultaneousCD S Finset.univ x0
  have hx1CC : IsCCFeasible S x1 :=
    (isCCFeasible_def S x1).mpr
      ⟨cancelSimultaneousCD_isLPFeasible S hx0,
        fun t ↦ cancelSimultaneousCD_mul_eq_zero_of_mem S (Finset.mem_univ t)⟩
  obtain ⟨uC0, uD0, hx1MILP⟩ := (exists_isMILPFeasible_iff_isCCFeasible S x1).mpr hx1CC
  have hrefFeas : ∃ (y : StorageSchedule T) (wC wD : Fin T → ℕ),
      IsRefinedMILPFeasible S C y wC wD :=
    ⟨x1, uC0, uD0, hx1MILP.isRefinedMILPFeasible S C⟩
  obtain ⟨x, uC, uD, hxRef⟩ := exists_isRefinedMILPOptimal_of_isRefinedMILPFeasible S C hrefFeas
  obtain ⟨x', vC, vD, hx'MILP, hprof⟩ :=
    exists_isMILPOptimal_of_isRefinedMILPOptimal S hlossy hxRef
  have hx'MILP_feas := (isMILPOptimal_def S C x' vC vD).mp hx'MILP |>.1
  have hxRef_max := (isRefinedMILPOptimal_def S C x uC uD).mp hxRef |>.2
  refine ⟨x', vC, vD,
    (isRefinedMILPOptimal_def S C x' vC vD).mpr
      ⟨hx'MILP_feas.isRefinedMILPFeasible S C, fun y wC wD hy ↦ ?_⟩,
    hx'MILP⟩
  rw [hprof]
  exact hxRef_max y wC wD hy

end Prop1AndCorol1

/-! ### Counterexamples when LP feasibility is omitted and non-vacuity check -/

section CounterexamplesAndNonVacuity

/-- Two-period storage device with `Δt = 1`, `S̲ = 1`, `S̄ = 2`, `S^{init} = 1`, `η^C = η^D = 1`,
`ρ = 1 / 2`, and `P̄^C = P̄^D = 1 / 5`, whose self-discharge from `s_0 = 1` exceeds maximum
charging (`s_1 ≤ 1/2 + 1/5 = 7/10 < 1 = S̲`). -/
noncomputable def prop1CounterexampleDevice : StorageDevice where
  dt := 1
  sMin := 1
  sMax := 2
  sInit := 1
  etaC := 1
  etaD := 1
  rho := 1 / 2
  pCMax := 1 / 5
  pDMax := 1 / 5

lemma prop1CounterexampleDevice_isAdmissible : prop1CounterexampleDevice.IsAdmissible 2 := by
  rw [StorageDevice.isAdmissible_iff]
  dsimp [prop1CounterexampleDevice]
  norm_num

/-- Admissible `T = 2` lossless storage device whose LP feasible set is empty. -/
noncomputable def prop1CounterexampleStorage : EnergyStorage 2 :=
  EnergyStorage.mk prop1CounterexampleDevice prop1CounterexampleDevice_isAdmissible

@[simp] lemma prop1CounterexampleStorage_roundTripEff :
    prop1CounterexampleStorage.roundTripEff = 1 := by
  simp [prop1CounterexampleStorage, prop1CounterexampleDevice]

/-- No dispatch schedule is LP-feasible for `prop1CounterexampleStorage`. -/
theorem prop1CounterexampleStorage_not_isLPFeasible (x : StorageSchedule 2) :
    ¬ IsLPFeasible prop1CounterexampleStorage x := by
  intro hx
  have hdyn := hx.state_eq 0
  have hprev : prevState prop1CounterexampleStorage x 0 = 1 := by
    rw [prevState_zero]
    simp [prop1CounterexampleStorage, prop1CounterexampleDevice]
  have hc : x.charge 0 ≤ 1 / 5 := by
    simpa [prop1CounterexampleStorage, prop1CounterexampleDevice] using hx.charge_le 0
  have hd : 0 ≤ x.discharge 0 := hx.discharge_nonneg 0
  have hs : 1 ≤ x.state 0 := by
    simpa [prop1CounterexampleStorage, prop1CounterexampleDevice] using hx.sMin_le_state 0
  have hrho : prop1CounterexampleStorage.rho = 1 / 2 := by
    simp [prop1CounterexampleStorage, prop1CounterexampleDevice]
  have hdt : prop1CounterexampleStorage.dt = 1 := by
    simp [prop1CounterexampleStorage, prop1CounterexampleDevice]
  have hetaC : prop1CounterexampleStorage.etaC = 1 := by
    simp [prop1CounterexampleStorage, prop1CounterexampleDevice]
  have hetaD : prop1CounterexampleStorage.etaD = 1 := by
    simp [prop1CounterexampleStorage, prop1CounterexampleDevice]
  rw [hprev, hrho, hdt, hetaC, hetaD] at hdyn
  linarith

/-- Counterexample showing that `η = 1` alone does not imply `IsExactRelaxation` when LP
feasibility (`IsLeakageRecoverable` or `S̲ = 0`) is omitted. -/
theorem prop1_part2_literal_counterexample :
    prop1CounterexampleStorage.roundTripEff = 1 ∧
      ¬ IsExactRelaxation prop1CounterexampleStorage (fun _ ↦ 1) := by
  refine ⟨prop1CounterexampleStorage_roundTripEff, fun hex ↦ ?_⟩
  obtain ⟨x, hxLP, _⟩ := (isExactRelaxation_def _ _).mp hex
  exact prop1CounterexampleStorage_not_isLPFeasible x ((isLPOptimal_def _ _ x).mp hxLP).1

/-- Counterexample showing that `negPriceSet C = ∅` alone does not imply `IsExactRelaxation` when
LP feasibility (`IsLeakageRecoverable` or `S̲ = 0`) is omitted. -/
theorem prop1_part3_literal_counterexample :
    negPriceSet (T := 2) (fun _ ↦ (1 : ℝ)) = ∅ ∧
      ¬ IsExactRelaxation prop1CounterexampleStorage (fun _ ↦ 1) := by
  refine ⟨(negPriceSet_eq_empty_iff _).mpr fun _ ↦ by norm_num, fun hex ↦ ?_⟩
  obtain ⟨x, hxLP, _⟩ := (isExactRelaxation_def _ _).mp hex
  exact prop1CounterexampleStorage_not_isLPFeasible x ((isLPOptimal_def _ _ x).mp hxLP).1

/-- Non-degenerate intended-domain inhabitation witness (`0 < S̲`, `ρ < 1`, `η < 1`) satisfying
both `IsLeakageRecoverable` and `negPriceSet C = ∅`, hence admitting an exact relaxation and joint
refined/full MILP optima. -/
theorem idealCases_nonvacuous :
    ∃ (S : EnergyStorage 2) (C : Fin 2 → ℝ),
      0 < S.sMin ∧ S.rho < 1 ∧ S.roundTripEff < 1 ∧
      S.IsLeakageRecoverable ∧ negPriceSet C = ∅ ∧
      IsExactRelaxation S C ∧
      ∃ (x : StorageSchedule 2) (vC vD : Fin 2 → ℕ),
        IsRefinedMILPOptimal S C x vC vD ∧ IsMILPOptimal S C x vC vD := by
  let dev : StorageDevice :=
    { dt := 1, sMin := 1 / 10, sMax := 1, sInit := 1 / 2,
      etaC := 9 / 10, etaD := 9 / 10, rho := 9 / 10, pCMax := 1, pDMax := 1 }
  have hadm : dev.IsAdmissible 2 := by
    rw [StorageDevice.isAdmissible_iff]
    dsimp [dev]
    norm_num
  let S : EnergyStorage 2 := EnergyStorage.mk dev hadm
  let C : Fin 2 → ℝ := ![0, 2]
  have hsmin : 0 < S.sMin := by simp [S, dev]
  have hrho : S.rho < 1 := by simp [S, dev]; norm_num
  have heta : S.roundTripEff < 1 := by simp [S, dev]; norm_num
  have hrec : S.IsLeakageRecoverable := by
    rw [isLeakageRecoverable_iff]
    simp [S, dev]
    norm_num
  have hnonneg : negPriceSet C = ∅ := by
    rw [negPriceSet_eq_empty_iff]
    rintro ⟨_ | _ | k, hk⟩
    · simp [C]
    · simp [C]
    · omega
  refine ⟨S, C, hsmin, hrho, heta, hrec, hnonneg,
    prop1_part3_of_isLeakageRecoverable S hnonneg hrec,
    exists_isRefinedMILPOptimal_and_isMILPOptimal S heta
      (exists_isLPFeasible_of_isLeakageRecoverable S hrec)⟩

end CounterexamplesAndNonVacuity

end Papers.arxiv_2508_12999.EnergyStorage
