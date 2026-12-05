module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Cheng, Liangqi Cheng, Xiwen Bai,
   "Dynamic Carbon Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market",
   arXiv:2511.14471, https://arxiv.org/abs/2511.14471v1, DOI:
   https://doi.org/10.1016/j.tra.2026.105059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Route Selection, Transition Matrices, and Flow Constraints

This module formalizes the single-stage vessel route selection and route transition subsystem of
the two-stage tramp shipping deployment model of Hanyu Cheng, Liangqi Cheng, and Xiwen Bai
(`arXiv:2511.14471v1`, Sections 4.1 and 4.2) in Lean with standard axioms.

Over a finite route type `R` and sailing-speed type `E`, a ship's single-stage routing plan is
represented by `StageRoutePlan`, whose real-valued binary indicators (`Optimization.IsBinary` from
`PaperLib.Optimization.BigM.IntervalIndicator`) collect route selection (`ySel`), initial
transfer (`yInit`), intra-stage transition (`yTrans`), and terminal route position (`yTerm`). From
any plan we form the initial transfer matrix `initMatrix`, the symmetric intra-stage transition
matrix `transMatrix`, and the incident transition degree `routeDegree`, define the separate-sum
stage-one and stage-two route flow predicates `IsStageRouteFlow` and `IsStageTwoRouteFlow`, prove
the algebraic bridge to the transition-count identity
`∑ r, ∑ r', transMatrix plan r r' = 2 * ((∑ r, plan.ySel r) - 1)`, instantiate the concrete
five-route transition plans of Tables 2 and 3, and establish concrete counterexamples clarifying
summation-prefix scoping and connectivity/support conditions in the printed constraints. The
induced transition graph and sharp bijection with nonempty duplicate-free route sequences live in
`Papers.arxiv_2511_14471.RouteTransitionBijection`.

## Main declarations

* `StageRoutePlan`, `initMatrix`, `transMatrix`, `routeDegree`, `IsStageTwoRouteFlow`,
  `IsStageRouteFlow`, `IsStageTwoRouteFlow.isBinary_transMatrix`,
  `sum_transMatrix_eq_of_isStageTwoRouteFlow`, `sum_transMatrix_eq_of_isStageRouteFlow` (using
  `Optimization.IsBinary` from `PaperLib.Optimization.BigM.IntervalIndicator`).
* `table2StageOnePlan`, `table3StageTwoPlan`, `isStageRouteFlow_table2StageOnePlan`,
  `isStageTwoRouteFlow_table3StageTwoPlan`, `eq_ite_of_table2StageOnePlan_terminal_bounds`.
* `literalPulledSumEq7`, `literalPulledBoundEq8`, `not_literalPulledSumEq7_table2StageOnePlan`,
  `not_literalPulledBoundEq8_table2StageOnePlan`, `subtourCounterexamplePlan`,
  `unselectedEdgeCounterexamplePlan`.

## Source correspondence

* `arXiv:2511.14471v1`, Section 4.1, `\label{tab:p1 route transition}` and
  `\label{tab:p2 route transition}`: `table2StageOnePlan`, `table3StageTwoPlan`,
  `isStageRouteFlow_table2StageOnePlan`, `isStageTwoRouteFlow_table3StageTwoPlan`,
  `eq_ite_of_table2StageOnePlan_terminal_bounds`.
* `arXiv:2511.14471v1`, Section 4.1, Equation (4): `initMatrix`,
  `transMatrix`, `sum_transMatrix_eq_of_isStageTwoRouteFlow`,
  `sum_transMatrix_eq_of_isStageRouteFlow`.
* `arXiv:2511.14471v1`, Section 4.2, Equations (8)–(20) (`\label{eq:route_select_3}` through
  `\label{eq:route_select_15}`) and `\label{eq:variable_2}`: `StageRoutePlan` (with
  `Optimization.IsBinary`), `routeDegree`, `IsStageRouteFlow`, `IsStageTwoRouteFlow`.

## Formalization notes

* Summation-prefix scoping in Equations (12), (13), (14), and (19) (`\label{eq:route_select_7}`,
  and `\label{eq:route_select_14}`,
  `arXiv:2511.14471v1`, lines 448, 451, 454, and 469): pulling the outer sums
  `∑ r, ∑ r', ∑ r'' ≠ r'` across both summands multiplies the initial transfer sum by `|R| - 1`
  and the intra-stage transition sum by `|R|`, which does not hold on the concrete five-route
  schedule in `\label{tab:p1 route transition}` (`14 ≠ 3` and `0 ≤ -7` at route 1; see
  `not_literalPulledSumEq7_table2StageOnePlan` and `not_literalPulledBoundEq8_table2StageOnePlan`).
  The prose explanation on line 530 and Equation (4) confirm the intended
  separate-sum formulation captured by `IsStageRouteFlow`.
* Connectivity and selected-route support around Equation (4) (`\label{eq:matrix1}`,
  lines 312–315) and Equations (8)–(20) (`\label{eq:route_select_3}`–`\label{eq:route_select_15}`):
  1. `subtourCounterexamplePlan` satisfies `IsStageRouteFlow`, `∑ r, y0 r = 1`, and Equation (4)
     (`\label{eq:matrix1}`, `6 = 2 * (4 - 1)`) on `Fin 5` by combining a zero-step stay at route `0`
     with a disconnected 3-cycle `1 — 2 — 3 — 1`, admitting no walk from the initial route through
     the selected routes.
  2. `unselectedEdgeCounterexamplePlan` satisfies `IsStageRouteFlow` with an acyclic transition
     graph by placing an edge `2 — 3` between two unselected routes (permitted by `1 - (0 - 0) = 1`
     in Equation (10)).
  Requiring both selected-route support (`transMatrix plan r r' ≤ plan.ySel r`) and acyclicity of
  `StageRoutePlan.toSimpleGraph` (`IsAcyclicSequentialPlan`, formalized in
  `Papers.arxiv_2511_14471.RouteTransitionBijection`) yields an exact bijection with nonempty
  duplicate-free route sequences (`isAcyclicSequentialPlan_planOfRouteSequence` and
  `existsUnique_routeSequence_of_isAcyclicSequentialPlan`).
-/

public section

namespace Papers.arxiv_2511_14471

/-! ### Finite binary sums -/

section BinarySums

variable {α : Type*} [Fintype α]

private lemma eq_zero_of_other_eq_one {f : α → ℝ} (hf : ∀ a, Optimization.IsBinary (f a))
    (hle : ∑ a : α, f a ≤ 1) {a₀ a : α} (ha₀ : f a₀ = 1) (hne : a ≠ a₀) : f a = 0 := by
  classical
  have hpair : ∑ x ∈ ({a₀, a} : Finset α), f x ≤ ∑ x : α, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ (hf x).nonneg
  rw [Finset.sum_pair hne.symm, ha₀] at hpair
  have hnn : 0 ≤ f a := (hf a).nonneg
  linarith

/-- If a finite family of binary real values has sum at most `1`, then its sum is binary. -/
theorem isBinary_sum_of_le_one {f : α → ℝ} (hf : ∀ a, Optimization.IsBinary (f a))
    (hle : ∑ a : α, f a ≤ 1) : Optimization.IsBinary (∑ a : α, f a) := by
  classical
  by_cases hall : ∀ a, f a = 0
  · rw [Finset.sum_eq_zero fun a _ ↦ hall a]
    exact Optimization.isBinary_zero
  · push Not at hall
    rcases hall with ⟨a₀, ha₀⟩
    have ha₀1 : f a₀ = 1 := (hf a₀).eq_one_of_ne_zero ha₀
    rw [Finset.sum_eq_single a₀ (fun a _ hne ↦ eq_zero_of_other_eq_one hf hle ha₀1 hne)
      (fun hmem ↦ absurd (Finset.mem_univ a₀) hmem), ha₀1]
    exact Optimization.isBinary_one

/-- A finite family of binary real values summing to `1` with value `1` at `a₀` equals
`if a = a₀ then 1 else 0` everywhere. -/
theorem eq_ite_of_isBinary_sum_eq_one [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, Optimization.IsBinary (f a)) (hsum : ∑ a : α, f a = 1) {a₀ : α} (ha₀ : f a₀ = 1)
    (a : α) : f a = if a = a₀ then 1 else 0 := by
  split_ifs with h
  · exact h ▸ ha₀
  · exact eq_zero_of_other_eq_one hf hsum.le ha₀ h

/-- If a finite family of binary real values sums to `1`, there is a unique index at which it takes
the value `1`. -/
theorem existsUnique_initRoute_of_binary_sum_eq_one {y0 : α → ℝ}
    (hy0_bin : ∀ r, Optimization.IsBinary (y0 r)) (hy0_sum : ∑ r : α, y0 r = 1) :
    ∃! r₀ : α, y0 r₀ = 1 := by
  have hex : ∃ r₀ : α, y0 r₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ r : α, y0 r = 0 := Finset.sum_eq_zero fun r _ ↦ hall r
    linarith
  rcases hex with ⟨r₀, hr₀⟩
  have hr₀1 : y0 r₀ = 1 := (hy0_bin r₀).eq_one_of_ne_zero hr₀
  refine ⟨r₀, hr₀1, fun r hr ↦ ?_⟩
  by_contra hne
  have h0 : y0 r = 0 := eq_zero_of_other_eq_one hy0_bin hy0_sum.le hr₀1 hne
  linarith

end BinarySums

/-! ### Stage route transition carrier, matrices, and flow constraints -/

/-- Single-stage route selection, initial transfer, intra-stage transition, and terminal route
variables for a vessel over route type `R` and sailing-speed type `E`. -/
@[ext]
structure StageRoutePlan (R E : Type*) where
  /-- Route selection indicator (`1` if route `r` is sailed during the stage, `0` otherwise). -/
  ySel : R → ℝ
  /-- Initial route transfer indicator from starting route `r` to first selected route `r'` at
  speed `e`. -/
  yInit : R → R → E → ℝ
  /-- Intra-stage route transition indicator between routes `r` and `r'` at speed `e`. -/
  yTrans : R → R → E → ℝ
  /-- Terminal route indicator recording whether the vessel ends the stage at route `r`. -/
  yTerm : R → ℝ

section Matrices

variable {R E : Type*} [Fintype E]

/-- Induced initial route transfer matrix `A_{r, r'} = ∑ e, plan.yInit r r' e`. -/
def initMatrix (plan : StageRoutePlan R E) (r r' : R) : ℝ :=
  ∑ e : E, plan.yInit r r' e

lemma initMatrix_def (plan : StageRoutePlan R E) (r r' : R) :
    initMatrix plan r r' = ∑ e : E, plan.yInit r r' e := by rfl

/-- Induced intra-stage route transition matrix `D_{r, r'} = ∑ e, plan.yTrans r r' e`. -/
def transMatrix (plan : StageRoutePlan R E) (r r' : R) : ℝ :=
  ∑ e : E, plan.yTrans r r' e

lemma transMatrix_def (plan : StageRoutePlan R E) (r r' : R) :
    transMatrix plan r r' = ∑ e : E, plan.yTrans r r' e := by rfl

end Matrices

section FlowConstraints

variable {R E : Type*} [Fintype R] [DecidableEq R] [Fintype E]

/-- Total incident route flow degree at route `r'`, summing incoming initial transfers and
off-diagonal intra-stage transitions. -/
def routeDegree (plan : StageRoutePlan R E) (r' : R) : ℝ :=
  (∑ r : R, initMatrix plan r r') + ∑ r'' ∈ Finset.univ.erase r', transMatrix plan r' r''

lemma routeDegree_def (plan : StageRoutePlan R E) (r' : R) :
    routeDegree plan r' =
      (∑ r : R, initMatrix plan r r') + ∑ r'' ∈ Finset.univ.erase r', transMatrix plan r' r'' := by
  rfl

/-- Intended separate-sum second-stage route flow feasibility from stage-two starting indicator
`y20`: binary domain on `ySel`, `yInit`, and `yTrans` with zero diagonal on `yTrans`, initial
transfer conservation and selection coupling, symmetric off-diagonal transition coupling, and
separate-sum transition balance. -/
def IsStageTwoRouteFlow (y20 : R → ℝ) (plan : StageRoutePlan R E) : Prop :=
  (∀ r, Optimization.IsBinary (plan.ySel r)) ∧
  (∀ r r' e, Optimization.IsBinary (plan.yInit r r' e)) ∧
  (∀ r r' e, Optimization.IsBinary (plan.yTrans r r' e)) ∧
  (∀ r e, plan.yTrans r r e = 0) ∧
  (∀ r, ∑ r' : R, ∑ e : E, plan.yInit r r' e = y20 r) ∧
  (∀ r', ∑ r : R, ∑ e : E, plan.yInit r r' e ≤ plan.ySel r') ∧
  (∀ r, ∀ r' ≠ r, transMatrix plan r r' ≤ 1 - (plan.ySel r - plan.ySel r')) ∧
  (∀ r, ∀ r' ≠ r, ∀ e, plan.yTrans r r' e = plan.yTrans r' r e) ∧
  (∑ r : R, ∑ r' : R, initMatrix plan r r') +
      (1 / 2 : ℝ) * (∑ r' : R, ∑ r'' ∈ Finset.univ.erase r', transMatrix plan r' r'') =
    ∑ r : R, plan.ySel r

lemma isStageTwoRouteFlow_def (y20 : R → ℝ) (plan : StageRoutePlan R E) :
    IsStageTwoRouteFlow y20 plan =
      ((∀ r, Optimization.IsBinary (plan.ySel r)) ∧
      (∀ r r' e, Optimization.IsBinary (plan.yInit r r' e)) ∧
      (∀ r r' e, Optimization.IsBinary (plan.yTrans r r' e)) ∧
      (∀ r e, plan.yTrans r r e = 0) ∧
      (∀ r, ∑ r' : R, ∑ e : E, plan.yInit r r' e = y20 r) ∧
      (∀ r', ∑ r : R, ∑ e : E, plan.yInit r r' e ≤ plan.ySel r') ∧
      (∀ r, ∀ r' ≠ r, transMatrix plan r r' ≤ 1 - (plan.ySel r - plan.ySel r')) ∧
      (∀ r, ∀ r' ≠ r, ∀ e, plan.yTrans r r' e = plan.yTrans r' r e) ∧
      (∑ r : R, ∑ r' : R, initMatrix plan r r') +
          (1 / 2 : ℝ) * (∑ r' : R, ∑ r'' ∈ Finset.univ.erase r', transMatrix plan r' r'') =
        ∑ r : R, plan.ySel r) := by rfl

/-- Intended separate-sum first-stage route flow feasibility from initial route indicator `y0`,
extending `IsStageTwoRouteFlow` with binary terminal route indicators `yTerm` constrained by the
incident `routeDegree` bounds and unit sum. -/
def IsStageRouteFlow (y0 : R → ℝ) (plan : StageRoutePlan R E) : Prop :=
  IsStageTwoRouteFlow y0 plan ∧ (∀ r, Optimization.IsBinary (plan.yTerm r)) ∧
  (∀ r', plan.yTerm r' ≤ 2 - routeDegree plan r') ∧
  (∀ r', plan.yTerm r' ≤ routeDegree plan r') ∧ ∑ r : R, plan.yTerm r = 1

lemma isStageRouteFlow_def (y0 : R → ℝ) (plan : StageRoutePlan R E) :
    IsStageRouteFlow y0 plan =
      (IsStageTwoRouteFlow y0 plan ∧ (∀ r, Optimization.IsBinary (plan.yTerm r)) ∧
      (∀ r', plan.yTerm r' ≤ 2 - routeDegree plan r') ∧
      (∀ r', plan.yTerm r' ≤ routeDegree plan r') ∧ ∑ r : R, plan.yTerm r = 1) := by rfl

/-- Every first-stage route flow satisfies the core route-selection and transition constraints of
`IsStageTwoRouteFlow`. -/
lemma IsStageRouteFlow.toIsStageTwoRouteFlow {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageRouteFlow y0 plan) : IsStageTwoRouteFlow y0 plan := h.1

lemma IsStageTwoRouteFlow.yTrans_symm {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageTwoRouteFlow y0 plan) (r r' : R) (e : E) :
    plan.yTrans r r' e = plan.yTrans r' r e := by
  by_cases hne : r' = r
  · subst hne; rfl
  · exact h.2.2.2.2.2.2.2.1 r r' hne e

/-- Diagonal entries of `transMatrix` vanish under `IsStageTwoRouteFlow`. -/
lemma IsStageTwoRouteFlow.transMatrix_self {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageTwoRouteFlow y0 plan) (r : R) : transMatrix plan r r = 0 := by
  simp [transMatrix_def, h.2.2.2.1]

/-- `transMatrix` is symmetric under `IsStageTwoRouteFlow`. -/
lemma IsStageTwoRouteFlow.transMatrix_symm {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageTwoRouteFlow y0 plan) (r r' : R) :
    transMatrix plan r r' = transMatrix plan r' r :=
  Finset.sum_congr rfl fun e _ ↦ h.yTrans_symm r r' e

/-- Entries of `initMatrix` are nonnegative under `IsStageTwoRouteFlow`. -/
lemma IsStageTwoRouteFlow.initMatrix_nonneg {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageTwoRouteFlow y0 plan) (r r' : R) : 0 ≤ initMatrix plan r r' :=
  Finset.sum_nonneg fun e _ ↦ (h.2.1 r r' e).nonneg

/-- Entries of `transMatrix` are nonnegative under `IsStageTwoRouteFlow`. -/
lemma IsStageTwoRouteFlow.transMatrix_nonneg {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageTwoRouteFlow y0 plan) (r r' : R) : 0 ≤ transMatrix plan r r' :=
  Finset.sum_nonneg fun e _ ↦ (h.2.2.1 r r' e).nonneg

/-- Combining symmetry with the opposing selection-difference bounds forces every entry of
`transMatrix` to be at most `1`. -/
lemma IsStageTwoRouteFlow.transMatrix_le_one {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageTwoRouteFlow y0 plan) (r r' : R) : transMatrix plan r r' ≤ 1 := by
  by_cases hne : r' = r
  · subst hne; rw [h.transMatrix_self]; norm_num
  · have h1 := h.2.2.2.2.2.2.1 r r' hne
    have h2 := h.2.2.2.2.2.2.1 r' r (Ne.symm hne)
    have hsymm := h.transMatrix_symm r' r
    linarith

/-- Every entry of `transMatrix` is binary (`0` or `1`) under `IsStageTwoRouteFlow`. -/
lemma IsStageTwoRouteFlow.isBinary_transMatrix {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageTwoRouteFlow y0 plan) (r r' : R) :
    Optimization.IsBinary (transMatrix plan r r') :=
  isBinary_sum_of_le_one (h.2.2.1 r r') (h.transMatrix_le_one r r')

/-- Because diagonal entries of `transMatrix` vanish, summing `transMatrix plan r'` over
`Finset.univ.erase r'` equals summing over all `R`. -/
lemma IsStageTwoRouteFlow.sum_erase_transMatrix_eq {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageTwoRouteFlow y0 plan) (r' : R) :
    ∑ r'' ∈ Finset.univ.erase r', transMatrix plan r' r'' = ∑ r'' : R, transMatrix plan r' r'' := by
  have hadd := Finset.add_sum_erase Finset.univ (transMatrix plan r') (Finset.mem_univ r')
  rw [h.transMatrix_self r', zero_add] at hadd
  exact hadd

/-- Exact bridge from `IsStageTwoRouteFlow` and single-initial-route normalization `∑ r, y20 r = 1`
to the transition-matrix identity `∑ r, ∑ r', transMatrix plan r r' = 2 * ((∑ r, plan.ySel r) - 1)`.
-/
theorem sum_transMatrix_eq_of_isStageTwoRouteFlow {y20 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageTwoRouteFlow y20 plan) (hy20 : ∑ r : R, y20 r = 1) :
    ∑ r : R, ∑ r' : R, transMatrix plan r r' = 2 * ((∑ r : R, plan.ySel r) - 1) := by
  have hinit : ∑ r : R, ∑ r' : R, initMatrix plan r r' = 1 :=
    (Finset.sum_congr rfl fun r _ ↦ h.2.2.2.2.1 r).trans hy20
  have htrans :
      ∑ r' : R, ∑ r'' ∈ Finset.univ.erase r', transMatrix plan r' r'' =
        ∑ r' : R, ∑ r'' : R, transMatrix plan r' r'' :=
    Finset.sum_congr rfl fun r' _ ↦ h.sum_erase_transMatrix_eq r'
  have hbal := h.2.2.2.2.2.2.2.2
  rw [hinit, htrans] at hbal
  linarith

/-- Exact bridge from `IsStageRouteFlow` and single-initial-route normalization `∑ r, y0 r = 1` to
the transition-matrix identity `∑ r, ∑ r', transMatrix plan r r' = 2 * ((∑ r, plan.ySel r) - 1)`. -/
theorem sum_transMatrix_eq_of_isStageRouteFlow {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageRouteFlow y0 plan) (hy0 : ∑ r : R, y0 r = 1) :
    ∑ r : R, ∑ r' : R, transMatrix plan r r' = 2 * ((∑ r : R, plan.ySel r) - 1) :=
  sum_transMatrix_eq_of_isStageTwoRouteFlow h.toIsStageTwoRouteFlow hy0

/-- Under `IsStageRouteFlow`, every route has incident `routeDegree` at most `2`. -/
lemma IsStageRouteFlow.routeDegree_le_two {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageRouteFlow y0 plan) (r' : R) : routeDegree plan r' ≤ 2 := by
  have h1 := h.2.2.1 r'
  have h0 := (h.2.1 r').nonneg
  linarith

/-- Under `IsStageRouteFlow`, any route with `yTerm r' = 1` has `routeDegree plan r' = 1`. -/
lemma IsStageRouteFlow.routeDegree_eq_one_of_yTerm_eq_one {y0 : R → ℝ} {plan : StageRoutePlan R E}
    (h : IsStageRouteFlow y0 plan) {r' : R} (ht : plan.yTerm r' = 1) :
    routeDegree plan r' = 1 := by
  have h1 := h.2.2.1 r'
  have h2 := h.2.2.2.1 r'
  linarith

end FlowConstraints

/-! ### Concrete five-route stage-one and stage-two plans -/

/-- Pre-planning initial route indicator for the five-route example (`1` at 0-indexed route `2`,
corresponding to 1-indexed route 3). -/
def table2InitRoute (r : Fin 5) : ℝ := if r = 2 then 1 else 0

lemma table2InitRoute_def (r : Fin 5) : table2InitRoute r = if r = 2 then 1 else 0 := by rfl

@[simp, grind =]
lemma sum_table2InitRoute : ∑ r : Fin 5, table2InitRoute r = 1 := by simp [table2InitRoute_def]

/-- Concrete first-stage five-route plan: starting from route `2` (1-indexed route 3), the vessel
transfers initially to `0` (route 1) and transitions sequentially along `0 → 3 → 4` (1-indexed
`1 → 4 → 5`), ending at route `4` (route 5). -/
def table2StageOnePlan : StageRoutePlan (Fin 5) Unit where
  ySel r := if r = 0 ∨ r = 3 ∨ r = 4 then 1 else 0
  yInit r r' _ := if r = 2 ∧ r' = 0 then 1 else 0
  yTrans r r' _ :=
    if (r = 0 ∧ r' = 3) ∨ (r = 3 ∧ r' = 0) ∨ (r = 3 ∧ r' = 4) ∨ (r = 4 ∧ r' = 3) then 1 else 0
  yTerm r := if r = 4 then 1 else 0

@[simp, grind =]
lemma ySel_table2StageOnePlan (r : Fin 5) :
    table2StageOnePlan.ySel r = if r = 0 ∨ r = 3 ∨ r = 4 then 1 else 0 := by rfl

@[simp, grind =]
lemma yInit_table2StageOnePlan (r r' : Fin 5) (e : Unit) :
    table2StageOnePlan.yInit r r' e = if r = 2 ∧ r' = 0 then 1 else 0 := by rfl

@[simp, grind =]
lemma yTrans_table2StageOnePlan (r r' : Fin 5) (e : Unit) :
    table2StageOnePlan.yTrans r r' e =
      if (r = 0 ∧ r' = 3) ∨ (r = 3 ∧ r' = 0) ∨ (r = 3 ∧ r' = 4) ∨ (r = 4 ∧ r' = 3) then 1
      else 0 := by rfl

@[simp, grind =]
lemma yTerm_table2StageOnePlan (r : Fin 5) :
    table2StageOnePlan.yTerm r = if r = 4 then 1 else 0 := by rfl

@[simp, grind =]
lemma initMatrix_table2StageOnePlan (r r' : Fin 5) :
    initMatrix table2StageOnePlan r r' = if r = 2 ∧ r' = 0 then 1 else 0 := by
  simp [initMatrix_def]

@[simp, grind =]
lemma transMatrix_table2StageOnePlan (r r' : Fin 5) :
    transMatrix table2StageOnePlan r r' =
      if (r = 0 ∧ r' = 3) ∨ (r = 3 ∧ r' = 0) ∨ (r = 3 ∧ r' = 4) ∨ (r = 4 ∧ r' = 3) then 1
      else 0 := by
  simp [transMatrix_def]

/-- Explicit incident `routeDegree` values of `table2StageOnePlan` across all five routes. -/
lemma routeDegree_table2StageOnePlan (r' : Fin 5) :
    routeDegree table2StageOnePlan r' =
      if r' = 4 then 1 else if r' = 0 ∨ r' = 3 then 2 else 0 := by
  rw [routeDegree_def, Finset.sum_erase_eq_sub (Finset.mem_univ r')]
  simp only [Fin.sum_univ_five]
  fin_cases r' <;> simp <;> norm_num

/-- The concrete five-route stage-one plan `table2StageOnePlan` satisfies `IsStageRouteFlow` from
`table2InitRoute`. -/
theorem isStageRouteFlow_table2StageOnePlan :
    IsStageRouteFlow table2InitRoute table2StageOnePlan := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro r; exact Optimization.isBinary_ite _
  · intro r r' _; exact Optimization.isBinary_ite _
  · intro r r' _; exact Optimization.isBinary_ite _
  · intro r _; fin_cases r <;> simp
  · intro r; fin_cases r <;> simp [table2InitRoute_def]
  · intro r'; fin_cases r' <;> simp
  · intro r r' hne; fin_cases r <;> fin_cases r' <;> simp_all
  · intro r r' _ _; fin_cases r <;> fin_cases r' <;> simp
  · simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five]
    simp; norm_num
  · intro r; exact Optimization.isBinary_ite _
  · intro r'; rw [routeDegree_table2StageOnePlan]; (fin_cases r' <;> simp); norm_num
  · intro r'; rw [routeDegree_table2StageOnePlan]; fin_cases r' <;> simp
  · simp

/-- On `table2StageOnePlan`, any terminal indicator `yTerm : Fin 5 → ℝ` satisfying the degree
bounds `yTerm r' ≤ 2 - routeDegree` and `yTerm r' ≤ routeDegree` together with `∑ r, yTerm r = 1`
is uniquely forced to equal `if r = 4 then 1 else 0` (1-indexed route 5). -/
theorem eq_ite_of_table2StageOnePlan_terminal_bounds (yTerm : Fin 5 → ℝ)
    (hUpper : ∀ r', yTerm r' ≤ 2 - routeDegree table2StageOnePlan r')
    (hLower : ∀ r', yTerm r' ≤ routeDegree table2StageOnePlan r')
    (hSum : ∑ r : Fin 5, yTerm r = 1) (r : Fin 5) :
    yTerm r = if r = 4 then 1 else 0 := by
  have h0 := hUpper 0; have h1 := hLower 1; have h2 := hLower 2
  have h3 := hUpper 3; have h4 := hLower 4
  rw [routeDegree_table2StageOnePlan] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  rw [Fin.sum_univ_five] at hSum
  fin_cases r <;> simp <;> linarith

/-- Concrete second-stage five-route plan: starting from route `4` (1-indexed route 5, the uniquely
forced terminal route of `table2StageOnePlan`), the vessel transfers initially to `3` (route 4) and
transitions sequentially along `3 → 1 → 2` (1-indexed `4 → 2 → 3`). -/
def table3StageTwoPlan : StageRoutePlan (Fin 5) Unit where
  ySel r := if r = 1 ∨ r = 2 ∨ r = 3 then 1 else 0
  yInit r r' _ := if r = 4 ∧ r' = 3 then 1 else 0
  yTrans r r' _ :=
    if (r = 3 ∧ r' = 1) ∨ (r = 1 ∧ r' = 3) ∨ (r = 1 ∧ r' = 2) ∨ (r = 2 ∧ r' = 1) then 1 else 0
  yTerm r := if r = 2 then 1 else 0

@[simp, grind =]
lemma ySel_table3StageTwoPlan (r : Fin 5) :
    table3StageTwoPlan.ySel r = if r = 1 ∨ r = 2 ∨ r = 3 then 1 else 0 := by rfl

@[simp, grind =]
lemma yInit_table3StageTwoPlan (r r' : Fin 5) (e : Unit) :
    table3StageTwoPlan.yInit r r' e = if r = 4 ∧ r' = 3 then 1 else 0 := by rfl

@[simp, grind =]
lemma yTrans_table3StageTwoPlan (r r' : Fin 5) (e : Unit) :
    table3StageTwoPlan.yTrans r r' e =
      if (r = 3 ∧ r' = 1) ∨ (r = 1 ∧ r' = 3) ∨ (r = 1 ∧ r' = 2) ∨ (r = 2 ∧ r' = 1) then 1
      else 0 := by rfl

@[simp, grind =]
lemma yTerm_table3StageTwoPlan (r : Fin 5) :
    table3StageTwoPlan.yTerm r = if r = 2 then 1 else 0 := by rfl

@[simp, grind =]
lemma initMatrix_table3StageTwoPlan (r r' : Fin 5) :
    initMatrix table3StageTwoPlan r r' = if r = 4 ∧ r' = 3 then 1 else 0 := by
  simp [initMatrix_def]

@[simp, grind =]
lemma transMatrix_table3StageTwoPlan (r r' : Fin 5) :
    transMatrix table3StageTwoPlan r r' =
      if (r = 3 ∧ r' = 1) ∨ (r = 1 ∧ r' = 3) ∨ (r = 1 ∧ r' = 2) ∨ (r = 2 ∧ r' = 1) then 1
      else 0 := by
  simp [transMatrix_def]

/-- The concrete five-route stage-two plan `table3StageTwoPlan` satisfies `IsStageTwoRouteFlow`
starting from the terminal route `table2StageOnePlan.yTerm` of Stage 1. -/
theorem isStageTwoRouteFlow_table3StageTwoPlan :
    IsStageTwoRouteFlow table2StageOnePlan.yTerm table3StageTwoPlan := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; exact Optimization.isBinary_ite _
  · intro r r' _; exact Optimization.isBinary_ite _
  · intro r r' _; exact Optimization.isBinary_ite _
  · intro r _; fin_cases r <;> simp [table3StageTwoPlan]
  · intro r; fin_cases r <;> simp [table3StageTwoPlan]
  · intro r'; fin_cases r' <;> simp [table3StageTwoPlan]
  · intro r r' hne; fin_cases r <;> fin_cases r' <;> simp_all
  · intro r r' _ _; fin_cases r <;> fin_cases r' <;> simp [table3StageTwoPlan]
  · simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five]
    simp; norm_num

/-! ### Statement and notation discrepancy counterexamples -/

section PulledSumDiscrepancy

variable {R E : Type*} [Fintype R] [DecidableEq R] [Fintype E]

/-- Pulled-prefix summation equation where `∑ r, ∑ r', ∑ r'' ≠ r', ∑ e` scopes simultaneously over
both `yInit` and `(1 / 2) * yTrans`. -/
def literalPulledSumEq7 (plan : StageRoutePlan R E) : Prop :=
  ∑ r : R, ∑ r' : R, ∑ r'' ∈ Finset.univ.erase r', ∑ e : E,
    (plan.yInit r r' e + (1 / 2 : ℝ) * plan.yTrans r' r'' e) =
    ∑ r : R, plan.ySel r

lemma literalPulledSumEq7_def (plan : StageRoutePlan R E) :
    literalPulledSumEq7 plan = (∑ r : R, ∑ r' : R, ∑ r'' ∈ Finset.univ.erase r', ∑ e : E,
      (plan.yInit r r' e + (1 / 2 : ℝ) * plan.yTrans r' r'' e) = ∑ r : R, plan.ySel r) := by rfl

@[simp, grind =]
lemma literalPulledSumEq7_iff (plan : StageRoutePlan R E) :
    literalPulledSumEq7 plan ↔ ∑ r : R, ∑ r' : R, ∑ r'' ∈ Finset.univ.erase r', ∑ e : E,
      (plan.yInit r r' e + (1 / 2 : ℝ) * plan.yTrans r' r'' e) = ∑ r : R, plan.ySel r := by
  exact Iff.rfl

/-- Pulled-prefix upper-bound inequality at route `r'` where `∑ r, ∑ r'' ≠ r', ∑ e` scopes
simultaneously over both `yInit` and `yTrans`. -/
def literalPulledBoundEq8 (plan : StageRoutePlan R E) (r' : R) : Prop :=
  plan.yTerm r' ≤ 2 - ∑ r : R, ∑ r'' ∈ Finset.univ.erase r', ∑ e : E,
    (plan.yInit r r' e + plan.yTrans r' r'' e)

lemma literalPulledBoundEq8_def (plan : StageRoutePlan R E) (r' : R) :
    literalPulledBoundEq8 plan r' = (plan.yTerm r' ≤ 2 - ∑ r : R, ∑ r'' ∈ Finset.univ.erase r',
      ∑ e : E, (plan.yInit r r' e + plan.yTrans r' r'' e)) := by rfl

@[simp, grind =]
lemma literalPulledBoundEq8_iff (plan : StageRoutePlan R E) (r' : R) :
    literalPulledBoundEq8 plan r' ↔ plan.yTerm r' ≤ 2 - ∑ r : R, ∑ r'' ∈ Finset.univ.erase r',
      ∑ e : E, (plan.yInit r r' e + plan.yTrans r' r'' e) := by exact Iff.rfl

/-- Algebraic expansion of the pulled-prefix sum in `literalPulledSumEq7`: the free `r''` index
multiplies `initMatrix` by `|R| - 1` and the free `r` index multiplies `transMatrix` by `|R|`. -/
theorem pulled_sum_eq7_lhs_eq (plan : StageRoutePlan R E) :
    ∑ r : R, ∑ r' : R, ∑ r'' ∈ Finset.univ.erase r', ∑ e : E,
      (plan.yInit r r' e + (1 / 2 : ℝ) * plan.yTrans r' r'' e) =
      ((Fintype.card R - 1 : ℕ) : ℝ) * (∑ r : R, ∑ r' : R, initMatrix plan r r') +
        (Fintype.card R : ℝ) *
          ((1 / 2 : ℝ) * ∑ r' : R, ∑ r'' ∈ Finset.univ.erase r', transMatrix plan r' r'') := by
  have hinner : ∀ r r' : R, ∑ r'' ∈ Finset.univ.erase r', ∑ e : E,
        (plan.yInit r r' e + (1 / 2 : ℝ) * plan.yTrans r' r'' e) =
      ((Fintype.card R - 1 : ℕ) : ℝ) * initMatrix plan r r' +
        (1 / 2 : ℝ) * ∑ r'' ∈ Finset.univ.erase r', transMatrix plan r' r'' := fun r r' ↦ by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← initMatrix_def, ← transMatrix_def,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ,
      nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; ring

/-- Algebraic expansion of the pulled-prefix sum in `literalPulledBoundEq8` at route `r'`. -/
theorem pulled_bound_eq8_sum_eq (plan : StageRoutePlan R E) (r' : R) :
    ∑ r : R, ∑ r'' ∈ Finset.univ.erase r', ∑ e : E,
      (plan.yInit r r' e + plan.yTrans r' r'' e) =
      ((Fintype.card R - 1 : ℕ) : ℝ) * (∑ r : R, initMatrix plan r r') +
        (Fintype.card R : ℝ) * (∑ r'' ∈ Finset.univ.erase r', transMatrix plan r' r'') := by
  have hinner : ∀ r : R, ∑ r'' ∈ Finset.univ.erase r', ∑ e : E,
      (plan.yInit r r' e + plan.yTrans r' r'' e) =
      ((Fintype.card R - 1 : ℕ) : ℝ) * initMatrix plan r r' +
        ∑ r'' ∈ Finset.univ.erase r', transMatrix plan r' r'' := fun r ↦ by
    simp_rw [Finset.sum_add_distrib, ← initMatrix_def, ← transMatrix_def, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ r'), Finset.card_univ, nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

end PulledSumDiscrepancy

/-- On the five-route stage-one plan `table2StageOnePlan`, the pulled-prefix equation
`literalPulledSumEq7` fails (`14 ≠ 3`). -/
theorem not_literalPulledSumEq7_table2StageOnePlan :
    ¬ literalPulledSumEq7 table2StageOnePlan := by
  rw [literalPulledSumEq7_iff, pulled_sum_eq7_lhs_eq]
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five]
  simp; norm_num

/-- On the five-route stage-one plan `table2StageOnePlan`, the pulled-prefix degree bound
`literalPulledBoundEq8` fails at route `0` (1-indexed route 1, where `2 - 9 = -7 < 0`). -/
theorem not_literalPulledBoundEq8_table2StageOnePlan :
    ¬ literalPulledBoundEq8 table2StageOnePlan 0 := by
  rw [literalPulledBoundEq8_iff, pulled_bound_eq8_sum_eq,
    Finset.sum_erase_eq_sub (Finset.mem_univ 0)]
  simp only [Fin.sum_univ_five]
  simp; norm_num

/-- Initial route indicator placing the vessel at route `0` (`Fin 5`) before planning. -/
def subtourInitRoute (r : Fin 5) : ℝ := if r = 0 then 1 else 0

lemma subtourInitRoute_def (r : Fin 5) : subtourInitRoute r = if r = 0 then 1 else 0 := by rfl

@[simp, grind =]
lemma sum_subtourInitRoute : ∑ r : Fin 5, subtourInitRoute r = 1 := by simp [subtourInitRoute_def]

/-- Disconnected-cycle (subtour) counterexample on `Fin 5`: the vessel starts and remains at route
`0` (`yInit 0 0 () = 1`, `yTerm 0 = 1`), selects the four routes `{0, 1, 2, 3}`, and places a
disconnected 3-cycle `1 — 2 — 3 — 1` in `yTrans`. -/
def subtourCounterexamplePlan : StageRoutePlan (Fin 5) Unit where
  ySel r := if r = 4 then 0 else 1
  yInit r r' _ := if r = 0 ∧ r' = 0 then 1 else 0
  yTrans r r' _ :=
    if (r = 1 ∧ r' = 2) ∨ (r = 2 ∧ r' = 1) ∨ (r = 2 ∧ r' = 3) ∨
       (r = 3 ∧ r' = 2) ∨ (r = 3 ∧ r' = 1) ∨ (r = 1 ∧ r' = 3) then 1 else 0
  yTerm r := if r = 0 then 1 else 0

@[simp, grind =]
lemma ySel_subtourCounterexamplePlan (r : Fin 5) :
    subtourCounterexamplePlan.ySel r = if r = 4 then 0 else 1 := by rfl

@[simp, grind =]
lemma yTerm_subtourCounterexamplePlan (r : Fin 5) :
    subtourCounterexamplePlan.yTerm r = if r = 0 then 1 else 0 := by rfl

@[simp, grind =]
lemma initMatrix_subtourCounterexamplePlan (r r' : Fin 5) :
    initMatrix subtourCounterexamplePlan r r' = if r = 0 ∧ r' = 0 then 1 else 0 := by
  simp [initMatrix_def, subtourCounterexamplePlan]

@[simp, grind =]
lemma transMatrix_subtourCounterexamplePlan (r r' : Fin 5) :
    transMatrix subtourCounterexamplePlan r r' =
      if (r = 1 ∧ r' = 2) ∨ (r = 2 ∧ r' = 1) ∨ (r = 2 ∧ r' = 3) ∨
         (r = 3 ∧ r' = 2) ∨ (r = 3 ∧ r' = 1) ∨ (r = 1 ∧ r' = 3) then 1 else 0 := by
  simp [transMatrix_def, subtourCounterexamplePlan]

/-- Incident `routeDegree` values of `subtourCounterexamplePlan`: `1` at `0`, `2` on the 3-cycle
`{1, 2, 3}`, and `0` at `4`. -/
lemma routeDegree_subtourCounterexamplePlan (r' : Fin 5) :
    routeDegree subtourCounterexamplePlan r' =
      if r' = 0 then 1 else if r' = 4 then 0 else 2 := by
  rw [routeDegree_def, Finset.sum_erase_eq_sub (Finset.mem_univ r')]
  simp only [Fin.sum_univ_five]
  fin_cases r' <;> simp <;> norm_num

/-- `subtourCounterexamplePlan` satisfies every constraint of `IsStageRouteFlow` (and therefore
`∑ r, ∑ r', transMatrix = 6 = 2 * (4 - 1)`), even with transitions restricted to selected routes. -/
theorem isStageRouteFlow_subtourCounterexamplePlan :
    IsStageRouteFlow subtourInitRoute subtourCounterexamplePlan := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro r; fin_cases r <;> simp
  · intro r r' _; exact Optimization.isBinary_ite _
  · intro r r' _; exact Optimization.isBinary_ite _
  · intro r _; fin_cases r <;> simp [subtourCounterexamplePlan]
  · intro r; fin_cases r <;> simp [subtourCounterexamplePlan, subtourInitRoute_def]
  · intro r'; fin_cases r' <;> simp [subtourCounterexamplePlan]
  · intro r r' hne; fin_cases r <;> fin_cases r' <;> simp_all
  · intro r r' _ _; fin_cases r <;> fin_cases r' <;> simp [subtourCounterexamplePlan]
  · simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five]
    simp; norm_num
  · intro r; exact Optimization.isBinary_ite _
  · intro r'; rw [routeDegree_subtourCounterexamplePlan]; (fin_cases r' <;> simp); norm_num
  · intro r'; rw [routeDegree_subtourCounterexamplePlan]; fin_cases r' <;> simp
  · simp

/-- All transitions in `subtourCounterexamplePlan` occur on selected routes, demonstrating that the
selected-route edge bound alone does not exclude disconnected cycles. -/
theorem transMatrix_le_ySel_subtourCounterexamplePlan (r r' : Fin 5) :
    transMatrix subtourCounterexamplePlan r r' ≤ subtourCounterexamplePlan.ySel r := by
  fin_cases r <;> fin_cases r' <;> simp

private lemma not_exists_walk_of_isolated_zero (plan : StageRoutePlan (Fin 5) Unit)
    (hinit0 : ∀ r', initMatrix plan 0 r' = 1 → r' = 0)
    (hiso0 : ∀ b, transMatrix plan 0 b ≠ 1) (hsel1 : plan.ySel 1 = 1) :
    ¬ ∃ (seq : List (Fin 5)) (hne : seq ≠ []),
        seq.Nodup ∧ initMatrix plan 0 (seq.head hne) = 1 ∧
        (∀ r, plan.ySel r = 1 ↔ r ∈ seq) ∧
        seq.IsChain (fun r r' ↦ transMatrix plan r r' = 1) := by
  rintro ⟨seq, hne, _, hinit, hsel, hchain⟩
  have hhead : seq.head hne = 0 := hinit0 _ hinit
  have h1mem : (1 : Fin 5) ∈ seq := (hsel 1).mp hsel1
  match seq with
  | [] => exact hne rfl
  | [a] =>
    simp only [List.head_cons] at hhead; subst hhead; simp at h1mem
  | a :: b :: tl =>
    simp only [List.head_cons] at hhead; subst hhead
    exact hiso0 b (List.isChain_cons_cons.mp hchain).1

/-- Despite satisfying `IsStageRouteFlow` and `∑ r, ∑ r', transMatrix = 2 * ((∑ ySel) - 1)`,
`subtourCounterexamplePlan` admits no walk starting from its initial target along `transMatrix`
that visits the selected routes `{0, 1, 2, 3}`. -/
theorem not_exists_sequentialWalk_subtourCounterexamplePlan :
    ¬ ∃ (seq : List (Fin 5)) (hne : seq ≠ []),
        seq.Nodup ∧
        initMatrix subtourCounterexamplePlan 0 (seq.head hne) = 1 ∧
        (∀ r, subtourCounterexamplePlan.ySel r = 1 ↔ r ∈ seq) ∧
        seq.IsChain (fun r r' ↦ transMatrix subtourCounterexamplePlan r r' = 1) := by
  refine not_exists_walk_of_isolated_zero subtourCounterexamplePlan ?_ ?_ (by simp)
  · intro r' h; fin_cases r' <;> simp at h ⊢
  · intro b; fin_cases b <;> simp

/-- Unselected-edge counterexample on `Fin 5`: the vessel starts and remains at route `0`, selects
the two routes `{0, 1}`, and places a single undirected edge `2 — 3` between the unselected routes
`{2, 3}` (where `1 - (0 - 0) = 1`). -/
def unselectedEdgeCounterexamplePlan : StageRoutePlan (Fin 5) Unit where
  ySel r := if r = 0 ∨ r = 1 then 1 else 0
  yInit r r' _ := if r = 0 ∧ r' = 0 then 1 else 0
  yTrans r r' _ := if (r = 2 ∧ r' = 3) ∨ (r = 3 ∧ r' = 2) then 1 else 0
  yTerm r := if r = 0 then 1 else 0

@[simp, grind =]
lemma ySel_unselectedEdgeCounterexamplePlan (r : Fin 5) :
    unselectedEdgeCounterexamplePlan.ySel r = if r = 0 ∨ r = 1 then 1 else 0 := by rfl

@[simp, grind =]
lemma yTerm_unselectedEdgeCounterexamplePlan (r : Fin 5) :
    unselectedEdgeCounterexamplePlan.yTerm r = if r = 0 then 1 else 0 := by rfl

@[simp, grind =]
lemma initMatrix_unselectedEdgeCounterexamplePlan (r r' : Fin 5) :
    initMatrix unselectedEdgeCounterexamplePlan r r' = if r = 0 ∧ r' = 0 then 1 else 0 := by
  simp [initMatrix_def, unselectedEdgeCounterexamplePlan]

@[simp, grind =]
lemma transMatrix_unselectedEdgeCounterexamplePlan (r r' : Fin 5) :
    transMatrix unselectedEdgeCounterexamplePlan r r' =
      if (r = 2 ∧ r' = 3) ∨ (r = 3 ∧ r' = 2) then 1 else 0 := by
  simp [transMatrix_def, unselectedEdgeCounterexamplePlan]

/-- Incident `routeDegree` values of `unselectedEdgeCounterexamplePlan`: `1` on `{0, 2, 3}` and `0`
on `{1, 4}`. -/
lemma routeDegree_unselectedEdgeCounterexamplePlan (r' : Fin 5) :
    routeDegree unselectedEdgeCounterexamplePlan r' =
      if r' = 0 ∨ r' = 2 ∨ r' = 3 then 1 else 0 := by
  rw [routeDegree_def, Finset.sum_erase_eq_sub (Finset.mem_univ r')]
  simp only [Fin.sum_univ_five]
  fin_cases r' <;> simp

/-- `unselectedEdgeCounterexamplePlan` satisfies every constraint of `IsStageRouteFlow`. -/
theorem isStageRouteFlow_unselectedEdgeCounterexamplePlan :
    IsStageRouteFlow subtourInitRoute unselectedEdgeCounterexamplePlan := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro r; exact Optimization.isBinary_ite _
  · intro r r' _; exact Optimization.isBinary_ite _
  · intro r r' _; exact Optimization.isBinary_ite _
  · intro r _; fin_cases r <;> simp [unselectedEdgeCounterexamplePlan]
  · intro r; fin_cases r <;> simp [unselectedEdgeCounterexamplePlan, subtourInitRoute_def]
  · intro r'; fin_cases r' <;> simp [unselectedEdgeCounterexamplePlan]
  · intro r r' hne; fin_cases r <;> fin_cases r' <;> simp_all
  · intro r r' _ _; fin_cases r <;> fin_cases r' <;> simp [unselectedEdgeCounterexamplePlan]
  · simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five]
    simp; norm_num
  · intro r; exact Optimization.isBinary_ite _
  · intro r'; rw [routeDegree_unselectedEdgeCounterexamplePlan]; (fin_cases r' <;> simp); norm_num
  · intro r'; rw [routeDegree_unselectedEdgeCounterexamplePlan]; fin_cases r' <;> simp
  · simp

/-- `unselectedEdgeCounterexamplePlan` admits no walk starting from `0` along `transMatrix` visiting
its selected routes `{0, 1}`. -/
theorem not_exists_sequentialWalk_unselectedEdgeCounterexamplePlan :
    ¬ ∃ (seq : List (Fin 5)) (hne : seq ≠ []),
        seq.Nodup ∧
        initMatrix unselectedEdgeCounterexamplePlan 0 (seq.head hne) = 1 ∧
        (∀ r, unselectedEdgeCounterexamplePlan.ySel r = 1 ↔ r ∈ seq) ∧
        seq.IsChain (fun r r' ↦ transMatrix unselectedEdgeCounterexamplePlan r r' = 1) := by
  refine not_exists_walk_of_isolated_zero unselectedEdgeCounterexamplePlan ?_ ?_ (by simp)
  · intro r' h; fin_cases r' <;> simp at h ⊢
  · intro b; fin_cases b <;> simp

end Papers.arxiv_2511_14471
