module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santolo Leveque, Yunhui He, Maxim
   Olshanskii, "An Augmented Lagrangian Preconditioner for Navier--Stokes Equations with
   Runge--Kutta in Time", arXiv:2506.04451, https://arxiv.org/abs/2506.04451. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Runge–Kutta Methods for Index-2 Differential–Algebraic Equations

Formalization of Section 2 of Leveque, He, and Olshanskii,
*"An Augmented Lagrangian Preconditioner for Navier--Stokes Equations with Runge--Kutta in Time"*
(`arXiv:2506.04451v1`), under standard Lean axioms.

## Main declarations

- **Index-2 DAE and consistent initial conditions**: `SolvesIndex2DAE`,
  `IsConsistentInitialCondition`, `isConsistentInitialCondition_continuousLinearMap_iff`,
  `isConsistentInitialCondition_continuousLinearMap_sub_iff`,
  `isConsistentInitialCondition_of_solvesIndex2DAE_const`.
- **ODE Runge–Kutta stages and tableau bridge**: `timeGrid`, `rkStageState`,
  `IsODEStageSolution`, `odeStepUpdate`, `IsODERKTrajectory`,
  `isStageSolution_rkStageState_of_isODEStageSolution`, `odeStepUpdate_eq_stageOut`,
  `isODEStageSolution_of_isStageSolution`, `odeStageSolutionEquivStageSolution`.
- **Index-2 DAE Runge–Kutta stages and `(Y^u, Y^p) ↔ (w^u, w^p)` equivalence**:
  `daeStageState`, `IsDAEStageSolution`, `daeStepUpdate`, `IsDAERKTrajectory`,
  `daeStepUpdate_eq_daeStageState_last_of_isStifflyAccurate`,
  `constraint_daeStepUpdate_eq_zero_of_isStifflyAccurate`, `IsDAEStageValueSolution`,
  `isDAEStageSolution_iff_isDAEStageValueSolution`, `daeStageSolutionEquivStageValue`,
  `isDAEStageValueSolution_iff_inv`, `daeStepUpdate_eq_stageValues`.
- **Repaired $L$-stability criteria and consistent 2-stage counterexamples**:
  `isLStable_of_isAStable_of_row_eq_weights`, `isLStable_of_isAStable_of_isStifflyAccurate`,
  `isLStable_of_isAStable_of_col_eq_weights`, `rowUnstableOrderTwoTableau`,
  `colUnstableOrderOneTableau`, `exists_orderTwo_stifflyAccurate_not_isLStable`,
  `exists_orderOne_col_eq_weights_not_isLStable`,
  `backwardEulerTableau_isUnit_matrix_det`, `dirk2Tableau_isUnit_matrix_det`.
- **Non-vacuity witness**: `linearIndex2F`, `linearIndex2G`, `linearIndex2DAE_solves`,
  `linearIndex2DAE_consistent_initial`, `linearIndex2DAE_backwardEuler_stage_sol`,
  `linearIndex2DAE_backwardEuler_step_update`, `exists_linearIndex2DAE_nonvacuity`.

## Source correspondence

- `AL_for_Navier-Stokes_with_RK_in_time.tex`:
  - `\label{general_DAE}`: `SolvesIndex2DAE`.
  - `\label{stages_Runge_Kutta}`: `timeGrid`, `IsODEStageSolution`, `odeStepUpdate`,
    `IsODERKTrajectory`.
  - Line 84 ($L$-stability under invertible $A_{\mathrm{RK}}$ and row/column condition):
    `isLStable_of_isAStable_of_row_eq_weights`, `isLStable_of_isAStable_of_col_eq_weights`,
    `rowUnstableOrderTwoTableau`, `colUnstableOrderOneTableau`,
    `exists_orderTwo_stifflyAccurate_not_isLStable`,
    `exists_orderOne_col_eq_weights_not_isLStable`.
  - `\label{wu_wp}`: `daeStageState`.
  - `\label{stages_Runge_Kutta_2}`: `IsDAEStageSolution`, `IsDAEStageValueSolution`,
    `daeStageSolutionEquivStageValue`.
  - `\label{DAE_RK_step}`: `daeStepUpdate`, `IsDAERKTrajectory`, `daeStepUpdate_eq_stageValues`.
  - `\label{consistent_initial_conditions}`: `IsConsistentInitialCondition`,
    `isConsistentInitialCondition_continuousLinearMap_iff`.

## Formalization Notes

- Section 2 (`arXiv:2506.04451v1`, line 84) states that for an implicit Runge–Kutta method with
  invertible $A_{\mathrm{RK}}$, if $a_{s,j} = b_j$ for all $j$ or $a_{i,1} = b_1$ for all $i$,
  then the method is $L$-stable, citing Hairer–Wanner Proposition IV.3.8. That proposition
  additionally requires $A$-stability (`ButcherTableau.IsAStable`). Without `IsAStable`, even
  consistent implicit tableaus with positive weights $b_i > 0$, nodes $c_i \in [0, 1]$, and
  invertible $A_{\mathrm{RK}}$ fail both $A$-stability and $L$-stability:
  `rowUnstableOrderTwoTableau` satisfies `IsNodeConsistent`, `IsOrderTwo`, stiff accuracy
  (`a_{1,j} = b_j`), and $\det A = -3/4$, yet has a left-half-plane pole at $z = -1$; and
  `colUnstableOrderOneTableau` satisfies `IsNodeConsistent`, `IsOrderOne`, the first-column
  condition (`a_{i,0} = b_0`), and $\det A = -1/4$, yet has a left-half-plane pole at $z = -2$.
- In `\eqref{stages_Runge_Kutta_2}` (line 96), the second equation is written with an unindexed
  time argument $\mathcal{G}(w^u_{i,n}, t) = 0$ rather than $\mathcal{G}(w^u_{i,n}, t_n + c_i
  \Delta t) = 0$; `IsDAEStageSolution` evaluates the algebraic constraint at the stage time
  $t_n + c_i \Delta t$ matching the first equation.
-/

@[expose] public section

open scoped Topology Matrix

namespace Papers.arxiv_2506_04451

/-! ### Index-2 Differential–Algebraic Equations and Consistent Initial Conditions -/

section Index2DAE

/-- A pair `(u, p)` solves the index-2 differential–algebraic equation
`u'(t) = F (u t, p t) t` and `G (u t) t = 0` on the open time interval `(0, T)`. -/
def SolvesIndex2DAE {U P C : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [Zero C]
    (F : U × P → ℝ → U) (G : U → ℝ → C) (T : ℝ) (u : ℝ → U) (p : ℝ → P) : Prop :=
  ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (F (u t, p t) t) t ∧ G (u t) t = 0

/-- Definitional unfolding of `SolvesIndex2DAE`. -/
lemma solvesIndex2DAE_def {U P C : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [Zero C]
    (F : U × P → ℝ → U) (G : U → ℝ → C) (T : ℝ) (u : ℝ → U) (p : ℝ → P) :
    SolvesIndex2DAE F G T u p =
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt u (F (u t, p t) t) t ∧ G (u t) t = 0) := rfl

/-- Characterization of `SolvesIndex2DAE` on `Set.Ioo 0 T`. -/
@[simp, grind =]
lemma solvesIndex2DAE_iff {U P C : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [Zero C]
    {F : U × P → ℝ → U} {G : U → ℝ → C} {T : ℝ} {u : ℝ → U} {p : ℝ → P} :
    SolvesIndex2DAE F G T u p ↔
      ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (F (u t, p t) t) t ∧ G (u t) t = 0 := Iff.rfl

/-- Derivative equation satisfied by any solution of `SolvesIndex2DAE` on `(0, T)`. -/
theorem SolvesIndex2DAE.hasDerivAt {U P C : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Zero C] {F : U × P → ℝ → U} {G : U → ℝ → C} {T : ℝ} {u : ℝ → U} {p : ℝ → P}
    (hsol : SolvesIndex2DAE F G T u p) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt u (F (u t, p t) t) t := (hsol t ht).1

/-- Algebraic constraint satisfied by any solution of `SolvesIndex2DAE` on `(0, T)`. -/
theorem SolvesIndex2DAE.constraint_eq_zero {U P C : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [Zero C] {F : U × P → ℝ → U} {G : U → ℝ → C} {T : ℝ} {u : ℝ → U} {p : ℝ → P}
    (hsol : SolvesIndex2DAE F G T u p) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    G (u t) t = 0 := (hsol t ht).2

/-- An initial state `(u₀, p₀)` at time `t₀` is consistent for the index-2 DAE `(F, G)` if
`u ↦ G u t₀` is differentiable at `u₀`, `D_u G(u₀, t₀) (F (u₀, p₀) t₀) = 0`, and `G u₀ t₀ = 0`.
-/
def IsConsistentInitialCondition {U P C : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (F : U × P → ℝ → U) (G : U → ℝ → C) (t₀ : ℝ) (u₀ : U) (p₀ : P) : Prop :=
  DifferentiableAt ℝ (fun u ↦ G u t₀) u₀ ∧
    fderiv ℝ (fun u ↦ G u t₀) u₀ (F (u₀, p₀) t₀) = 0 ∧ G u₀ t₀ = 0

/-- Definitional unfolding of `IsConsistentInitialCondition`. -/
lemma isConsistentInitialCondition_def {U P C : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (F : U × P → ℝ → U) (G : U → ℝ → C) (t₀ : ℝ) (u₀ : U) (p₀ : P) :
    IsConsistentInitialCondition F G t₀ u₀ p₀ =
      (DifferentiableAt ℝ (fun u ↦ G u t₀) u₀ ∧
        fderiv ℝ (fun u ↦ G u t₀) u₀ (F (u₀, p₀) t₀) = 0 ∧ G u₀ t₀ = 0) := rfl

/-- Characterization of `IsConsistentInitialCondition` via Fréchet differentiation of `G`. -/
@[simp, grind =]
lemma isConsistentInitialCondition_iff {U P C : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : U × P → ℝ → U} {G : U → ℝ → C} {t₀ : ℝ} {u₀ : U} {p₀ : P} :
    IsConsistentInitialCondition F G t₀ u₀ p₀ ↔
      DifferentiableAt ℝ (fun u ↦ G u t₀) u₀ ∧
        fderiv ℝ (fun u ↦ G u t₀) u₀ (F (u₀, p₀) t₀) = 0 ∧ G u₀ t₀ = 0 := Iff.rfl

/-- For a continuous linear constraint `G u _ = B u`, consistent initial conditions reduce to
`B (F (u₀, p₀) t₀) = 0` and `B u₀ = 0`. -/
theorem isConsistentInitialCondition_continuousLinearMap_iff {U P C : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (F : U × P → ℝ → U) (B : U →L[ℝ] C) (t₀ : ℝ) (u₀ : U) (p₀ : P) :
    IsConsistentInitialCondition F (fun u _ ↦ B u) t₀ u₀ p₀ ↔
      B (F (u₀, p₀) t₀) = 0 ∧ B u₀ = 0 := by
  rw [isConsistentInitialCondition_iff, B.hasFDerivAt.fderiv,
    and_iff_right B.differentiableAt]

/-- For an affine constraint `G u t = B u - g t` with `B` continuous linear, consistent initial
conditions reduce to `B (F (u₀, p₀) t₀) = 0` and `B u₀ - g t₀ = 0`. -/
theorem isConsistentInitialCondition_continuousLinearMap_sub_iff {U P C : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (F : U × P → ℝ → U) (B : U →L[ℝ] C) (g : ℝ → C) (t₀ : ℝ) (u₀ : U) (p₀ : P) :
    IsConsistentInitialCondition F (fun u t ↦ B u - g t) t₀ u₀ p₀ ↔
      B (F (u₀, p₀) t₀) = 0 ∧ B u₀ - g t₀ = 0 := by
  have hf : HasFDerivAt (fun u ↦ B u - g t₀) B u₀ := B.hasFDerivAt.sub_const (g t₀)
  rw [isConsistentInitialCondition_iff, hf.fderiv, and_iff_right hf.differentiableAt]

/-- Any solution `(u, p)` of `SolvesIndex2DAE` with a differentiable time-independent constraint
`G u _ = g u` satisfies `IsConsistentInitialCondition` at every interior time `t₀ ∈ (0, T)`. -/
theorem isConsistentInitialCondition_of_solvesIndex2DAE_const {U P C : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : U × P → ℝ → U} {g : U → C} {T : ℝ} {u : ℝ → U} {p : ℝ → P}
    (hsol : SolvesIndex2DAE F (fun x _ ↦ g x) T u p) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 T)
    (hg : DifferentiableAt ℝ g (u t₀)) :
    IsConsistentInitialCondition F (fun x _ ↦ g x) t₀ (u t₀) (p t₀) := by
  refine ⟨hg, ?_, hsol.constraint_eq_zero ht₀⟩
  have hcomp : HasDerivAt (fun t ↦ g (u t)) (fderiv ℝ g (u t₀) (F (u t₀, p t₀) t₀)) t₀ :=
    hg.hasFDerivAt.comp_hasDerivAt t₀ (hsol.hasDerivAt ht₀)
  have hev : (fun t ↦ g (u t)) =ᶠ[𝓝 t₀] fun _ ↦ (0 : C) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    exact hsol.constraint_eq_zero ht
  have hzero : HasDerivAt (fun t ↦ g (u t)) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : C)).congr_of_eventuallyEq hev
  exact hcomp.unique hzero

end Index2DAE

/-! ### Runge–Kutta ODE Stage Equations and Bridge to Butcher Tableaus -/

section ODEStages

/-- Uniform time-grid node `tₙ = n * Δt` at step index `n`. -/
def timeGrid (Δt : ℝ) (n : ℕ) : ℝ := (n : ℝ) * Δt

/-- Definitional unfolding of `timeGrid`. -/
lemma timeGrid_def (Δt : ℝ) (n : ℕ) : timeGrid Δt n = (n : ℝ) * Δt := rfl

/-- Initial time-grid node `t₀ = 0`. -/
@[simp, grind =] lemma timeGrid_zero (Δt : ℝ) : timeGrid Δt 0 = 0 := by simp [timeGrid]

/-- Step-advance identity `t_{n+1} = t_n + Δt` on the uniform time grid. -/
@[simp, grind =] lemma timeGrid_succ (Δt : ℝ) (n : ℕ) :
    timeGrid Δt (n + 1) = timeGrid Δt n + Δt := by
  simp [timeGrid, add_mul]

/-- Auxiliary Runge–Kutta stage state `zₙ + Δt • ∑ j, a_{ij} • Y j` built from slope stages
`Y : Fin s → E`. -/
def rkStageState {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (Δt : ℝ) (zₙ : E) (Y : Fin s → E) (i : Fin s) : E :=
  zₙ + Δt • ∑ j : Fin s, T.matrix i j • Y j

/-- Definitional unfolding of `rkStageState`. -/
lemma rkStageState_def {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (Δt : ℝ) (zₙ : E) (Y : Fin s → E) :
    rkStageState T Δt zₙ Y = fun i ↦ zₙ + Δt • ∑ j : Fin s, T.matrix i j • Y j := rfl

/-- Componentwise evaluation of `rkStageState`. -/
@[simp, grind =]
lemma rkStageState_apply {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : ButcherTableau s) (Δt : ℝ) (zₙ : E) (Y : Fin s → E) (i : Fin s) :
    rkStageState T Δt zₙ Y i = zₙ + Δt • ∑ j : Fin s, T.matrix i j • Y j := rfl

/-- A slope tuple `Y : Fin s → U` solves the non-autonomous ODE Runge–Kutta stage equations
`Y i = F (uₙ + Δt • ∑ j, a_{ij} • Y j) (tₙ + c_i * Δt)` for every `i : Fin s`. -/
def IsODEStageSolution {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (T : ButcherTableau s) (F : U → ℝ → U) (tₙ Δt : ℝ) (uₙ : U) (Y : Fin s → U) : Prop :=
  ∀ i : Fin s, Y i = F (rkStageState T Δt uₙ Y i) (tₙ + T.nodes i * Δt)

/-- Definitional unfolding of `IsODEStageSolution`. -/
lemma isODEStageSolution_def {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (T : ButcherTableau s) (F : U → ℝ → U) (tₙ Δt : ℝ) (uₙ : U) (Y : Fin s → U) :
    IsODEStageSolution T F tₙ Δt uₙ Y =
      (∀ i : Fin s, Y i = F (rkStageState T Δt uₙ Y i) (tₙ + T.nodes i * Δt)) := rfl

/-- Componentwise characterization of `IsODEStageSolution`. -/
@[simp, grind =]
lemma isODEStageSolution_iff {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    {T : ButcherTableau s} {F : U → ℝ → U} {tₙ Δt : ℝ} {uₙ : U} {Y : Fin s → U} :
    IsODEStageSolution T F tₙ Δt uₙ Y ↔
      ∀ i : Fin s, Y i = F (uₙ + Δt • ∑ j : Fin s, T.matrix i j • Y j)
        (tₙ + T.nodes i * Δt) := Iff.rfl

/-- One-step Runge–Kutta update `u_{n+1} = u_n + Δt • ∑ i, b_i • Y_i` from slope stages `Y`. -/
def odeStepUpdate {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (Y : Fin s → U) : U :=
  uₙ + Δt • ∑ i : Fin s, T.weights i • Y i

/-- Definitional unfolding of `odeStepUpdate`. -/
lemma odeStepUpdate_def {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (Y : Fin s → U) :
    odeStepUpdate T Δt uₙ Y = uₙ + Δt • ∑ i : Fin s, T.weights i • Y i := rfl

/-- Evaluation formula for `odeStepUpdate`. -/
@[simp, grind =]
lemma odeStepUpdate_apply {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (Y : Fin s → U) :
    odeStepUpdate T Δt uₙ Y = uₙ + Δt • ∑ i : Fin s, T.weights i • Y i := rfl

/-- An `n_t`-step Runge–Kutta ODE trajectory `u : ℕ → U` with stage slopes `Y : ℕ → Fin s → U`
on uniform step size `Δt`. -/
def IsODERKTrajectory {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (T : ButcherTableau s) (F : U → ℝ → U) (n_t : ℕ) (Δt : ℝ)
    (u : ℕ → U) (Y : ℕ → Fin s → U) : Prop :=
  ∀ n < n_t,
    IsODEStageSolution T F (timeGrid Δt n) Δt (u n) (Y n) ∧
      u (n + 1) = odeStepUpdate T Δt (u n) (Y n)

/-- Definitional unfolding of `IsODERKTrajectory`. -/
lemma isODERKTrajectory_def {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (T : ButcherTableau s) (F : U → ℝ → U) (n_t : ℕ) (Δt : ℝ)
    (u : ℕ → U) (Y : ℕ → Fin s → U) :
    IsODERKTrajectory T F n_t Δt u Y =
      (∀ n < n_t, IsODEStageSolution T F (timeGrid Δt n) Δt (u n) (Y n) ∧
        u (n + 1) = odeStepUpdate T Δt (u n) (Y n)) := rfl

/-- Characterization of `IsODERKTrajectory`. -/
@[simp, grind =]
lemma isODERKTrajectory_iff {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    {T : ButcherTableau s} {F : U → ℝ → U} {n_t : ℕ} {Δt : ℝ}
    {u : ℕ → U} {Y : ℕ → Fin s → U} :
    IsODERKTrajectory T F n_t Δt u Y ↔
      ∀ n < n_t,
        IsODEStageSolution T F (timeGrid Δt n) Δt (u n) (Y n) ∧
          u (n + 1) = odeStepUpdate T Δt (u n) (Y n) := Iff.rfl

/-- In the autonomous case `F u _ = f u`, the stage states `rkStageState T Δt uₙ Y` associated
with any slope solution `Y` satisfy `ButcherTableau.IsStageSolution`. -/
theorem isStageSolution_rkStageState_of_isODEStageSolution {s : ℕ} {U : Type*}
    [AddCommMonoid U] [Module ℝ U] {T : ButcherTableau s} {f : U → U} {tₙ Δt : ℝ} {uₙ : U}
    {Y : Fin s → U} (hY : IsODEStageSolution T (fun u _ ↦ f u) tₙ Δt uₙ Y) :
    T.IsStageSolution f Δt uₙ (rkStageState T Δt uₙ Y) := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  intro i
  rw [rkStageState_apply]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by
    have hj := hY j
    dsimp only at hj
    rw [← hj]

/-- In the autonomous case, `odeStepUpdate` from a slope solution `Y` equals
`ButcherTableau.stageOut` at the stage states `rkStageState T Δt uₙ Y`. -/
theorem odeStepUpdate_eq_stageOut {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    {T : ButcherTableau s} {f : U → U} {tₙ Δt : ℝ} {uₙ : U} {Y : Fin s → U}
    (hY : IsODEStageSolution T (fun u _ ↦ f u) tₙ Δt uₙ Y) :
    odeStepUpdate T Δt uₙ Y = T.stageOut f Δt uₙ (rkStageState T Δt uₙ Y) := by
  rw [odeStepUpdate_apply, ButcherTableau.stageOut_apply]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hi := hY i
    dsimp only at hi
    rw [← hi]

/-- Conversely, from any stage-state solution `Z` of `T.IsStageSolution f Δt uₙ Z`, the slopes
`fun i ↦ f (Z i)` solve `IsODEStageSolution` for `fun u _ ↦ f u`. -/
theorem isODEStageSolution_of_isStageSolution {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    {T : ButcherTableau s} {f : U → U} (tₙ : ℝ) {Δt : ℝ} {uₙ : U} {Z : Fin s → U}
    (hZ : T.IsStageSolution f Δt uₙ Z) :
    IsODEStageSolution T (fun u _ ↦ f u) tₙ Δt uₙ (fun i ↦ f (Z i)) := by
  rw [isODEStageSolution_iff]
  intro i
  have hi := ButcherTableau.isStageSolution_iff_forall.mp hZ i
  rw [hi]

/-- Under `T.IsStageSolution f Δt uₙ Z`, `odeStepUpdate` on `fun i ↦ f (Z i)` coincides with
`T.stageOut f Δt uₙ Z`. -/
theorem odeStepUpdate_of_isStageSolution_eq_stageOut {s : ℕ} {U : Type*}
    [AddCommMonoid U] [Module ℝ U] (T : ButcherTableau s) (f : U → U) (Δt : ℝ) (uₙ : U)
    (Z : Fin s → U) :
    odeStepUpdate T Δt uₙ (fun i ↦ f (Z i)) = T.stageOut f Δt uₙ Z := rfl

/-- Exact bijection between autonomous slope solutions `IsODEStageSolution T (fun u _ ↦ f u)` and
stage-value solutions `T.IsStageSolution f Δt uₙ`. -/
def odeStageSolutionEquivStageSolution {s : ℕ} {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (T : ButcherTableau s) (f : U → U) (tₙ Δt : ℝ) (uₙ : U) :
    { Y : Fin s → U // IsODEStageSolution T (fun u _ ↦ f u) tₙ Δt uₙ Y } ≃
      { Z : Fin s → U // T.IsStageSolution f Δt uₙ Z } where
  toFun Y := ⟨rkStageState T Δt uₙ Y.1, isStageSolution_rkStageState_of_isODEStageSolution Y.2⟩
  invFun Z := ⟨fun i ↦ f (Z.1 i), isODEStageSolution_of_isStageSolution tₙ Z.2⟩
  left_inv Y := Subtype.ext (funext fun i ↦ (Y.2 i).symm)
  right_inv Z := Subtype.ext (funext fun i ↦ ButcherTableau.isStageSolution_iff_forall.mp Z.2 i)

/-- Non-autonomous bridge: the stage states `rkStageState T Δt uₙ Y` associated with any
`IsODEStageSolution T F tₙ Δt uₙ Y` satisfy `ButcherTableau.IsStageSolutionNonauto`, and
`odeStepUpdate` equals `ButcherTableau.stageOutNonauto`. -/
theorem isStageSolutionNonauto_rkStageState_of_isODEStageSolution {s : ℕ} {U : Type*}
    [AddCommMonoid U] [Module ℝ U] {T : ButcherTableau s} {F : U → ℝ → U} {tₙ Δt : ℝ} {uₙ : U}
    {Y : Fin s → U} (hY : IsODEStageSolution T F tₙ Δt uₙ Y) :
    T.IsStageSolutionNonauto (fun t u ↦ F u t) tₙ Δt uₙ (rkStageState T Δt uₙ Y) ∧
      odeStepUpdate T Δt uₙ Y =
        T.stageOutNonauto (fun t u ↦ F u t) tₙ Δt uₙ (rkStageState T Δt uₙ Y) := by
  refine ⟨?_, ?_⟩
  · rw [ButcherTableau.isStageSolutionNonauto_iff_forall]
    intro i
    rw [rkStageState_apply]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hj := hY j
      rw [mul_comm Δt (T.nodes j), ← hj]
  · rw [odeStepUpdate_apply, ButcherTableau.stageOutNonauto_apply]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hi := hY i
      rw [mul_comm Δt (T.nodes i), ← hi]

end ODEStages

/-! ### Index-2 DAE Runge–Kutta Stage System and Equivalence with Stage States -/

section DAEStages

/-- Auxiliary DAE stage states `ŵ_i = (w^u_i, w^p_i)` defined from slope stages `(Yu, Yp)` by
`w^u_i = uₙ + Δt • ∑ j, a_{ij} • Yu j` and `w^p_i = pₙ + Δt • ∑ j, a_{ij} • Yp j`. -/
def daeStageState {s : ℕ} {U P : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P] (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (pₙ : P)
    (Yu : Fin s → U) (Yp : Fin s → P) (i : Fin s) : U × P :=
  (uₙ + Δt • ∑ j : Fin s, T.matrix i j • Yu j, pₙ + Δt • ∑ j : Fin s, T.matrix i j • Yp j)

/-- Definitional unfolding of `daeStageState`. -/
lemma daeStageState_def {s : ℕ} {U P : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P] (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (pₙ : P)
    (Yu : Fin s → U) (Yp : Fin s → P) :
    daeStageState T Δt uₙ pₙ Yu Yp = fun i ↦
      (uₙ + Δt • ∑ j : Fin s, T.matrix i j • Yu j,
       pₙ + Δt • ∑ j : Fin s, T.matrix i j • Yp j) := rfl

/-- Componentwise evaluation of `daeStageState`. -/
@[simp, grind =]
lemma daeStageState_apply {s : ℕ} {U P : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P] (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (pₙ : P)
    (Yu : Fin s → U) (Yp : Fin s → P) (i : Fin s) :
    daeStageState T Δt uₙ pₙ Yu Yp i =
      (uₙ + Δt • ∑ j : Fin s, T.matrix i j • Yu j,
       pₙ + Δt • ∑ j : Fin s, T.matrix i j • Yp j) := rfl

/-- First component `w^u_i` of `daeStageState`. -/
@[simp, grind =]
lemma daeStageState_fst {s : ℕ} {U P : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P] (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (pₙ : P)
    (Yu : Fin s → U) (Yp : Fin s → P) (i : Fin s) :
    (daeStageState T Δt uₙ pₙ Yu Yp i).1 = uₙ + Δt • ∑ j : Fin s, T.matrix i j • Yu j := rfl

/-- Second component `w^p_i` of `daeStageState`. -/
@[simp, grind =]
lemma daeStageState_snd {s : ℕ} {U P : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P] (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (pₙ : P)
    (Yu : Fin s → U) (Yp : Fin s → P) (i : Fin s) :
    (daeStageState T Δt uₙ pₙ Yu Yp i).2 = pₙ + Δt • ∑ j : Fin s, T.matrix i j • Yp j := rfl

/-- Stage slope pair `(Yu, Yp)` solves the index-2 DAE Runge–Kutta stage system for `(F, G)` at
`(tₙ, Δt, uₙ, pₙ)` if for each `i : Fin s`, `Yu i = F (ŵ_i) (tₙ + c_i * Δt)` and
`G (w^u_i) (tₙ + c_i * Δt) = 0`, where `ŵ_i = daeStageState T Δt uₙ pₙ Yu Yp i`. -/
def IsDAEStageSolution {s : ℕ} {U P C : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P] [Zero C]
    (T : ButcherTableau s) (F : U × P → ℝ → U) (G : U → ℝ → C) (tₙ Δt : ℝ)
    (uₙ : U) (pₙ : P) (Yu : Fin s → U) (Yp : Fin s → P) : Prop :=
  ∀ i : Fin s,
    let w := daeStageState T Δt uₙ pₙ Yu Yp i
    Yu i = F w (tₙ + T.nodes i * Δt) ∧ G w.1 (tₙ + T.nodes i * Δt) = 0

/-- Definitional unfolding of `IsDAEStageSolution`. -/
lemma isDAEStageSolution_def {s : ℕ} {U P C : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P] [Zero C]
    (T : ButcherTableau s) (F : U × P → ℝ → U) (G : U → ℝ → C) (tₙ Δt : ℝ)
    (uₙ : U) (pₙ : P) (Yu : Fin s → U) (Yp : Fin s → P) :
    IsDAEStageSolution T F G tₙ Δt uₙ pₙ Yu Yp =
      (∀ i : Fin s,
        Yu i = F (daeStageState T Δt uₙ pₙ Yu Yp i) (tₙ + T.nodes i * Δt) ∧
          G (daeStageState T Δt uₙ pₙ Yu Yp i).1 (tₙ + T.nodes i * Δt) = 0) := rfl

/-- Componentwise characterization of `IsDAEStageSolution`. -/
@[simp, grind =]
lemma isDAEStageSolution_iff {s : ℕ} {U P C : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P] [Zero C]
    {T : ButcherTableau s} {F : U × P → ℝ → U} {G : U → ℝ → C} {tₙ Δt : ℝ}
    {uₙ : U} {pₙ : P} {Yu : Fin s → U} {Yp : Fin s → P} :
    IsDAEStageSolution T F G tₙ Δt uₙ pₙ Yu Yp ↔
      ∀ i : Fin s,
        Yu i = F (daeStageState T Δt uₙ pₙ Yu Yp i) (tₙ + T.nodes i * Δt) ∧
          G (daeStageState T Δt uₙ pₙ Yu Yp i).1 (tₙ + T.nodes i * Δt) = 0 := Iff.rfl

/-- One-step Runge–Kutta update `(u_{n+1}, p_{n+1})` for the index-2 DAE from stage slopes
`(Yu, Yp)`. -/
def daeStepUpdate {s : ℕ} {U P : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P]
    (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (pₙ : P) (Yu : Fin s → U) (Yp : Fin s → P) :
    U × P :=
  (uₙ + Δt • ∑ i : Fin s, T.weights i • Yu i, pₙ + Δt • ∑ i : Fin s, T.weights i • Yp i)

/-- Definitional unfolding of `daeStepUpdate`. -/
lemma daeStepUpdate_def {s : ℕ} {U P : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P]
    (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (pₙ : P) (Yu : Fin s → U) (Yp : Fin s → P) :
    daeStepUpdate T Δt uₙ pₙ Yu Yp =
      (uₙ + Δt • ∑ i : Fin s, T.weights i • Yu i,
       pₙ + Δt • ∑ i : Fin s, T.weights i • Yp i) := rfl

/-- Evaluation formula for `daeStepUpdate`. -/
@[simp, grind =]
lemma daeStepUpdate_apply {s : ℕ} {U P : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P]
    (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (pₙ : P) (Yu : Fin s → U) (Yp : Fin s → P) :
    daeStepUpdate T Δt uₙ pₙ Yu Yp =
      (uₙ + Δt • ∑ i : Fin s, T.weights i • Yu i,
       pₙ + Δt • ∑ i : Fin s, T.weights i • Yp i) := rfl

/-- First component `u_{n+1}` of `daeStepUpdate`. -/
@[simp, grind =]
lemma daeStepUpdate_fst {s : ℕ} {U P : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P]
    (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (pₙ : P) (Yu : Fin s → U) (Yp : Fin s → P) :
    (daeStepUpdate T Δt uₙ pₙ Yu Yp).1 = odeStepUpdate T Δt uₙ Yu := rfl

/-- Second component `p_{n+1}` of `daeStepUpdate`. -/
@[simp, grind =]
lemma daeStepUpdate_snd {s : ℕ} {U P : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P]
    (T : ButcherTableau s) (Δt : ℝ) (uₙ : U) (pₙ : P) (Yu : Fin s → U) (Yp : Fin s → P) :
    (daeStepUpdate T Δt uₙ pₙ Yu Yp).2 = odeStepUpdate T Δt pₙ Yp := rfl

/-- An `n_t`-step Runge–Kutta trajectory `(u, p)` for the index-2 DAE `(F, G)` with stage slopes
`(Yu, Yp)` on uniform step size `Δt`. -/
def IsDAERKTrajectory {s : ℕ} {U P C : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P] [Zero C]
    (T : ButcherTableau s) (F : U × P → ℝ → U) (G : U → ℝ → C) (n_t : ℕ) (Δt : ℝ)
    (u : ℕ → U) (p : ℕ → P) (Yu : ℕ → Fin s → U) (Yp : ℕ → Fin s → P) : Prop :=
  ∀ n < n_t,
    IsDAEStageSolution T F G (timeGrid Δt n) Δt (u n) (p n) (Yu n) (Yp n) ∧
      (u (n + 1), p (n + 1)) = daeStepUpdate T Δt (u n) (p n) (Yu n) (Yp n)

/-- Definitional unfolding of `IsDAERKTrajectory`. -/
lemma isDAERKTrajectory_def {s : ℕ} {U P C : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P] [Zero C]
    (T : ButcherTableau s) (F : U × P → ℝ → U) (G : U → ℝ → C) (n_t : ℕ) (Δt : ℝ)
    (u : ℕ → U) (p : ℕ → P) (Yu : ℕ → Fin s → U) (Yp : ℕ → Fin s → P) :
    IsDAERKTrajectory T F G n_t Δt u p Yu Yp =
      (∀ n < n_t,
        IsDAEStageSolution T F G (timeGrid Δt n) Δt (u n) (p n) (Yu n) (Yp n) ∧
          (u (n + 1), p (n + 1)) = daeStepUpdate T Δt (u n) (p n) (Yu n) (Yp n)) := rfl

/-- Characterization of `IsDAERKTrajectory`. -/
@[simp, grind =]
lemma isDAERKTrajectory_iff {s : ℕ} {U P C : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid P] [Module ℝ P] [Zero C]
    {T : ButcherTableau s} {F : U × P → ℝ → U} {G : U → ℝ → C} {n_t : ℕ} {Δt : ℝ}
    {u : ℕ → U} {p : ℕ → P} {Yu : ℕ → Fin s → U} {Yp : ℕ → Fin s → P} :
    IsDAERKTrajectory T F G n_t Δt u p Yu Yp ↔
      ∀ n < n_t,
        IsDAEStageSolution T F G (timeGrid Δt n) Δt (u n) (p n) (Yu n) (Yp n) ∧
          (u (n + 1), p (n + 1)) = daeStepUpdate T Δt (u n) (p n) (Yu n) (Yp n) := Iff.rfl

/-- For a stiffly accurate `(s + 1)`-stage Butcher tableau, `daeStepUpdate` coincides with the
final auxiliary stage state `daeStageState ... (Fin.last s)`. -/
theorem daeStepUpdate_eq_daeStageState_last_of_isStifflyAccurate {s : ℕ} {U P : Type*}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid P] [Module ℝ P]
    {T : ButcherTableau (s + 1)} (hSA : T.IsStifflyAccurate)
    (Δt : ℝ) (uₙ : U) (pₙ : P) (Yu : Fin (s + 1) → U) (Yp : Fin (s + 1) → P) :
    daeStepUpdate T Δt uₙ pₙ Yu Yp = daeStageState T Δt uₙ pₙ Yu Yp (Fin.last s) := by
  rw [daeStepUpdate_apply, daeStageState_apply]
  have h1 : (∑ i : Fin (s + 1), T.weights i • Yu i) =
      ∑ j : Fin (s + 1), T.matrix (Fin.last s) j • Yu j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hSA j]
  have h2 : (∑ i : Fin (s + 1), T.weights i • Yp i) =
      ∑ j : Fin (s + 1), T.matrix (Fin.last s) j • Yp j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hSA j]
  rw [h1, h2]

/-- For a stiffly accurate `(s + 1)`-stage Butcher tableau with final node `c_last = 1`, the DAE
step update preserves the algebraic constraint `G u_{n+1} (tₙ + Δt) = 0`. -/
theorem constraint_daeStepUpdate_eq_zero_of_isStifflyAccurate {s : ℕ} {U P C : Type*}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid P] [Module ℝ P] [Zero C]
    {T : ButcherTableau (s + 1)} (hSA : T.IsStifflyAccurate) (hc : T.nodes (Fin.last s) = 1)
    {F : U × P → ℝ → U} {G : U → ℝ → C} {tₙ Δt : ℝ} {uₙ : U} {pₙ : P}
    {Yu : Fin (s + 1) → U} {Yp : Fin (s + 1) → P}
    (hsol : IsDAEStageSolution T F G tₙ Δt uₙ pₙ Yu Yp) :
    G (daeStepUpdate T Δt uₙ pₙ Yu Yp).1 (tₙ + Δt) = 0 := by
  rw [daeStepUpdate_eq_daeStageState_last_of_isStifflyAccurate hSA]
  simpa [hc] using (hsol (Fin.last s)).2

private def matAct {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → E) (i : Fin s) : E :=
  ∑ j : Fin s, M i j • v j

private lemma matAct_one {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (v : Fin s → E) :
    matAct (1 : Matrix (Fin s) (Fin s) ℝ) v = v := by
  ext i
  simp [matAct, Matrix.one_apply]

private lemma matAct_mul {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (M N : Matrix (Fin s) (Fin s) ℝ) (v : Fin s → E) :
    matAct (M * N) v = matAct M (matAct N v) := by
  ext i
  simp only [matAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

private lemma matAct_smul {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (M : Matrix (Fin s) (Fin s) ℝ) (a : ℝ) (v : Fin s → E) :
    matAct M (fun j ↦ a • v j) = fun i ↦ a • matAct M v i := by
  ext i
  simp only [matAct, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (M i j) a]

/-- Stage-value `(w^u, w^p)` formulation of the index-2 DAE Runge–Kutta stage system:
`w^u_i = uₙ + Δt • ∑ j, a_{ij} • F (w^u_j, w^p_j) (tₙ + c_j * Δt)` and
`G (w^u_i) (tₙ + c_i * Δt) = 0` for all `i : Fin s`. -/
def IsDAEStageValueSolution {s : ℕ} {U P C : Type*} [AddCommMonoid U] [Module ℝ U] [Zero C]
    (T : ButcherTableau s) (F : U × P → ℝ → U) (G : U → ℝ → C) (tₙ Δt : ℝ)
    (uₙ : U) (Wu : Fin s → U) (Wp : Fin s → P) : Prop :=
  ∀ i : Fin s,
    Wu i = uₙ + Δt • ∑ j : Fin s, T.matrix i j • F (Wu j, Wp j) (tₙ + T.nodes j * Δt) ∧
      G (Wu i) (tₙ + T.nodes i * Δt) = 0

/-- Definitional unfolding of `IsDAEStageValueSolution`. -/
lemma isDAEStageValueSolution_def {s : ℕ} {U P C : Type*} [AddCommMonoid U] [Module ℝ U] [Zero C]
    (T : ButcherTableau s) (F : U × P → ℝ → U) (G : U → ℝ → C) (tₙ Δt : ℝ)
    (uₙ : U) (Wu : Fin s → U) (Wp : Fin s → P) :
    IsDAEStageValueSolution T F G tₙ Δt uₙ Wu Wp =
      (∀ i : Fin s,
        Wu i = uₙ + Δt • ∑ j : Fin s, T.matrix i j • F (Wu j, Wp j) (tₙ + T.nodes j * Δt) ∧
          G (Wu i) (tₙ + T.nodes i * Δt) = 0) := rfl

/-- Componentwise characterization of `IsDAEStageValueSolution`. -/
@[simp, grind =]
lemma isDAEStageValueSolution_iff {s : ℕ} {U P C : Type*} [AddCommMonoid U] [Module ℝ U] [Zero C]
    {T : ButcherTableau s} {F : U × P → ℝ → U} {G : U → ℝ → C} {tₙ Δt : ℝ}
    {uₙ : U} {Wu : Fin s → U} {Wp : Fin s → P} :
    IsDAEStageValueSolution T F G tₙ Δt uₙ Wu Wp ↔
      ∀ i : Fin s,
        Wu i = uₙ + Δt • ∑ j : Fin s, T.matrix i j • F (Wu j, Wp j) (tₙ + T.nodes j * Δt) ∧
          G (Wu i) (tₙ + T.nodes i * Δt) = 0 := Iff.rfl

/-- Any slope stage solution `(Yu, Yp)` of `IsDAEStageSolution` induces a stage-value solution
`(Wu, Wp)` of `IsDAEStageValueSolution` via `daeStageState`. -/
theorem isDAEStageValueSolution_of_isDAEStageSolution {s : ℕ} {U P C : Type*}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid P] [Module ℝ P] [Zero C]
    {T : ButcherTableau s} {F : U × P → ℝ → U} {G : U → ℝ → C} {tₙ Δt : ℝ}
    {uₙ : U} {pₙ : P} {Yu : Fin s → U} {Yp : Fin s → P}
    (hsol : IsDAEStageSolution T F G tₙ Δt uₙ pₙ Yu Yp) :
    IsDAEStageValueSolution T F G tₙ Δt uₙ
      (fun i ↦ (daeStageState T Δt uₙ pₙ Yu Yp i).1)
      (fun i ↦ (daeStageState T Δt uₙ pₙ Yu Yp i).2) := by
  intro i
  refine ⟨?_, (hsol i).2⟩
  dsimp only
  rw [daeStageState_fst]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by
    have hj := (hsol j).1
    exact congrArg (fun x ↦ T.matrix i j • x) hj

/-- Under invertible `T.matrix` (`IsUnit T.matrix`) and nonzero step size `Δt ≠ 0`, any
stage-value solution `(Wu, Wp)` of `IsDAEStageValueSolution` yields a unique slope solution
`(Yu, Yp)` of `IsDAEStageSolution` with `daeStageState T Δt uₙ pₙ Yu Yp i = (Wu i, Wp i)`. -/
theorem isDAEStageSolution_of_isDAEStageValueSolution {s : ℕ} {U P C : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup P] [Module ℝ P] [Zero C]
    {T : ButcherTableau s} (hA : IsUnit T.matrix) {F : U × P → ℝ → U} {G : U → ℝ → C}
    {tₙ Δt : ℝ} (hΔt : Δt ≠ 0) (uₙ : U) (pₙ : P) {Wu : Fin s → U} {Wp : Fin s → P}
    (hw : IsDAEStageValueSolution T F G tₙ Δt uₙ Wu Wp) :
    let Yu : Fin s → U := fun i ↦ F (Wu i, Wp i) (tₙ + T.nodes i * Δt)
    let Yp : Fin s → P := fun i ↦ Δt⁻¹ • ∑ j : Fin s, T.matrix⁻¹ i j • (Wp j - pₙ)
    (∀ i : Fin s, daeStageState T Δt uₙ pₙ Yu Yp i = (Wu i, Wp i)) ∧
      IsDAEStageSolution T F G tₙ Δt uₙ pₙ Yu Yp := by
  intro Yu Yp
  have hdet : IsUnit T.matrix.det := (Matrix.isUnit_iff_isUnit_det T.matrix).mp hA
  have hmul : T.matrix * T.matrix⁻¹ = 1 := Matrix.mul_nonsing_inv T.matrix hdet
  have hstate : ∀ i : Fin s, daeStageState T Δt uₙ pₙ Yu Yp i = (Wu i, Wp i) := fun i ↦ by
    ext
    · rw [daeStageState_fst]
      exact (hw i).1.symm
    · rw [daeStageState_snd]
      have hact :
          (∑ j : Fin s, T.matrix i j • Yp j) =
            Δt⁻¹ • matAct (T.matrix * T.matrix⁻¹) (fun k ↦ Wp k - pₙ) i := by
        have h1 : (∑ j : Fin s, T.matrix i j • Yp j) =
            matAct T.matrix (fun j ↦ Δt⁻¹ • matAct T.matrix⁻¹ (fun k ↦ Wp k - pₙ) j) i := rfl
        rw [h1, matAct_smul, matAct_mul]
      rw [hact, hmul, matAct_one, smul_smul, mul_inv_cancel₀ hΔt, one_smul, add_sub_cancel]
  refine ⟨hstate, fun i ↦ ?_⟩
  rw [hstate i]
  exact ⟨rfl, (hw i).2⟩

/-- Pointwise equivalence between the `(Y^u, Y^p)` slope stage system and the `(w^u, w^p)`
stage-value system when `IsUnit T.matrix`, `Δt ≠ 0`, and `(Wu, Wp)` equals `daeStageState`. -/
theorem isDAEStageSolution_iff_isDAEStageValueSolution {s : ℕ} {U P C : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup P] [Module ℝ P] [Zero C]
    {T : ButcherTableau s} (hA : IsUnit T.matrix) {F : U × P → ℝ → U} {G : U → ℝ → C}
    {tₙ Δt : ℝ} (hΔt : Δt ≠ 0) {uₙ : U} {pₙ : P}
    {Yu : Fin s → U} {Yp : Fin s → P} {Wu : Fin s → U} {Wp : Fin s → P}
    (hrel : ∀ i : Fin s, daeStageState T Δt uₙ pₙ Yu Yp i = (Wu i, Wp i)) :
    IsDAEStageSolution T F G tₙ Δt uₙ pₙ Yu Yp ↔
      IsDAEStageValueSolution T F G tₙ Δt uₙ Wu Wp := by
  have hWu : Wu = fun i ↦ (daeStageState T Δt uₙ pₙ Yu Yp i).1 :=
    funext fun i ↦ congrArg Prod.fst (hrel i).symm
  have hWp : Wp = fun i ↦ (daeStageState T Δt uₙ pₙ Yu Yp i).2 :=
    funext fun i ↦ congrArg Prod.snd (hrel i).symm
  constructor
  · intro hsol
    rw [hWu, hWp]
    exact isDAEStageValueSolution_of_isDAEStageSolution hsol
  · intro hw
    have hdet : IsUnit T.matrix.det := (Matrix.isUnit_iff_isUnit_det T.matrix).mp hA
    have hinv_mul : T.matrix⁻¹ * T.matrix = 1 := Matrix.nonsing_inv_mul T.matrix hdet
    have hYu_eq : ∀ i : Fin s, Yu i = F (Wu i, Wp i) (tₙ + T.nodes i * Δt) := fun i ↦ by
      let dY : Fin s → U := fun j ↦ Yu j - F (Wu j, Wp j) (tₙ + T.nodes j * Δt)
      have hmat0 : ∀ k : Fin s, matAct T.matrix dY k = 0 := fun k ↦ by
        have hk1 : uₙ + Δt • matAct T.matrix Yu k = Wu k := by
          simpa [matAct] using congrArg Prod.fst (hrel k)
        have hk2 : Wu k = uₙ + Δt • matAct T.matrix (fun j ↦ F (Wu j, Wp j) (tₙ + T.nodes j * Δt))
            k := (hw k).1
        have heq : Δt • matAct T.matrix Yu k =
            Δt • matAct T.matrix (fun j ↦ F (Wu j, Wp j) (tₙ + T.nodes j * Δt)) k := by
          have hadd : uₙ + Δt • matAct T.matrix Yu k =
              uₙ + Δt • matAct T.matrix (fun j ↦ F (Wu j, Wp j) (tₙ + T.nodes j * Δt)) k :=
            hk1.trans hk2
          exact add_left_cancel hadd
        have hact_eq : matAct T.matrix Yu k =
            matAct T.matrix (fun j ↦ F (Wu j, Wp j) (tₙ + T.nodes j * Δt)) k := by
          have hsmul := congrArg (Δt⁻¹ • ·) heq
          simpa [smul_smul, inv_mul_cancel₀ hΔt] using hsmul
        simp only [matAct, dY, smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
        exact hact_eq
      have hdY : dY = 0 := by
        calc
          dY = matAct (1 : Matrix (Fin s) (Fin s) ℝ) dY := (matAct_one dY).symm
          _ = matAct (T.matrix⁻¹ * T.matrix) dY := by rw [hinv_mul]
          _ = matAct T.matrix⁻¹ (matAct T.matrix dY) := matAct_mul _ _ _
          _ = matAct T.matrix⁻¹ 0 := by congr 1; exact funext hmat0
          _ = 0 := by ext k; simp [matAct]
      exact sub_eq_zero.mp (congrFun hdY i)
    intro i
    rw [hrel i]
    exact ⟨hYu_eq i, (hw i).2⟩

/-- Explicit bijection between `(Y^u, Y^p)` solutions of `IsDAEStageSolution` and `(w^u, w^p)`
solutions of `IsDAEStageValueSolution` under `IsUnit T.matrix` and `Δt ≠ 0`. -/
noncomputable def daeStageSolutionEquivStageValue {s : ℕ} {U P C : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup P] [Module ℝ P] [Zero C]
    (T : ButcherTableau s) (hA : IsUnit T.matrix) (F : U × P → ℝ → U) (G : U → ℝ → C)
    (tₙ : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) (uₙ : U) (pₙ : P) :
    { q : (Fin s → U) × (Fin s → P) // IsDAEStageSolution T F G tₙ Δt uₙ pₙ q.1 q.2 } ≃
      { w : (Fin s → U) × (Fin s → P) // IsDAEStageValueSolution T F G tₙ Δt uₙ w.1 w.2 } where
  toFun q :=
    ⟨(fun i ↦ (daeStageState T Δt uₙ pₙ q.1.1 q.1.2 i).1,
      fun i ↦ (daeStageState T Δt uₙ pₙ q.1.1 q.1.2 i).2),
      isDAEStageValueSolution_of_isDAEStageSolution q.2⟩
  invFun w :=
    ⟨(fun i ↦ F (w.1.1 i, w.1.2 i) (tₙ + T.nodes i * Δt),
      fun i ↦ Δt⁻¹ • ∑ j : Fin s, T.matrix⁻¹ i j • (w.1.2 j - pₙ)),
      (isDAEStageSolution_of_isDAEStageValueSolution hA hΔt uₙ pₙ w.2).2⟩
  left_inv q := by
    have hdet : IsUnit T.matrix.det := (Matrix.isUnit_iff_isUnit_det T.matrix).mp hA
    have hinv_mul : T.matrix⁻¹ * T.matrix = 1 := Matrix.nonsing_inv_mul T.matrix hdet
    apply Subtype.ext
    ext i
    · exact (q.2 i).1.symm
    · simp only [daeStageState_snd, add_sub_cancel_left]
      have hact :
          (∑ j : Fin s, T.matrix⁻¹ i j • (Δt • ∑ k : Fin s, T.matrix j k • q.1.2 k)) =
            Δt • matAct (T.matrix⁻¹ * T.matrix) q.1.2 i := by
        have h1 : (∑ j : Fin s, T.matrix⁻¹ i j • (Δt • ∑ k : Fin s, T.matrix j k • q.1.2 k)) =
            matAct T.matrix⁻¹ (fun j ↦ Δt • matAct T.matrix q.1.2 j) i := rfl
        rw [h1, matAct_smul, matAct_mul]
      rw [hact, hinv_mul, matAct_one, smul_smul, inv_mul_cancel₀ hΔt, one_smul]
  right_inv w := by
    apply Subtype.ext
    have hs := (isDAEStageSolution_of_isDAEStageValueSolution hA hΔt uₙ pₙ w.2).1
    ext i
    · exact congrArg Prod.fst (hs i)
    · exact congrArg Prod.snd (hs i)

/-- Under `IsUnit T.matrix` and `Δt ≠ 0`, `IsDAEStageValueSolution` is equivalent to the inverted
stage system `Δt⁻¹ • ∑ j, A⁻¹_{ij} • (w^u_j - uₙ) = F (w^u_i, w^p_i) (tₙ + c_i * Δt)` together
with `G (w^u_i) (tₙ + c_i * Δt) = 0`. -/
theorem isDAEStageValueSolution_iff_inv {s : ℕ} {U P C : Type*}
    [AddCommGroup U] [Module ℝ U] [Zero C]
    {T : ButcherTableau s} (hA : IsUnit T.matrix) {F : U × P → ℝ → U} {G : U → ℝ → C}
    {tₙ Δt : ℝ} (hΔt : Δt ≠ 0) {uₙ : U} {Wu : Fin s → U} {Wp : Fin s → P} :
    IsDAEStageValueSolution T F G tₙ Δt uₙ Wu Wp ↔
      ∀ i : Fin s,
        Δt⁻¹ • ∑ j : Fin s, T.matrix⁻¹ i j • (Wu j - uₙ) =
            F (Wu i, Wp i) (tₙ + T.nodes i * Δt) ∧
          G (Wu i) (tₙ + T.nodes i * Δt) = 0 := by
  have hdet : IsUnit T.matrix.det := (Matrix.isUnit_iff_isUnit_det T.matrix).mp hA
  have hmul : T.matrix * T.matrix⁻¹ = 1 := Matrix.mul_nonsing_inv T.matrix hdet
  have hinv_mul : T.matrix⁻¹ * T.matrix = 1 := Matrix.nonsing_inv_mul T.matrix hdet
  constructor
  · intro hw i
    refine ⟨?_, (hw i).2⟩
    have hdiff : ∀ j : Fin s,
        Wu j - uₙ =
          Δt • ∑ k : Fin s, T.matrix j k • F (Wu k, Wp k) (tₙ + T.nodes k * Δt) :=
      fun j ↦ sub_eq_iff_eq_add'.mpr (hw j).1
    have hact :
        (∑ j : Fin s, T.matrix⁻¹ i j • (Wu j - uₙ)) =
          Δt • matAct (T.matrix⁻¹ * T.matrix)
            (fun k ↦ F (Wu k, Wp k) (tₙ + T.nodes k * Δt)) i := by
      have h1 : (∑ j : Fin s, T.matrix⁻¹ i j • (Wu j - uₙ)) =
          matAct T.matrix⁻¹
            (fun j ↦ Δt • matAct T.matrix (fun k ↦ F (Wu k, Wp k) (tₙ + T.nodes k * Δt)) j) i := by
        simp only [matAct]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hdiff j]
      rw [h1, matAct_smul, matAct_mul]
    rw [hact, hinv_mul, matAct_one, smul_smul, inv_mul_cancel₀ hΔt, one_smul]
  · intro hinv i
    refine ⟨?_, (hinv i).2⟩
    have hact :
        (∑ j : Fin s, T.matrix i j • F (Wu j, Wp j) (tₙ + T.nodes j * Δt)) =
          Δt⁻¹ • matAct (T.matrix * T.matrix⁻¹) (fun k ↦ Wu k - uₙ) i := by
      have h1 : (∑ j : Fin s, T.matrix i j • F (Wu j, Wp j) (tₙ + T.nodes j * Δt)) =
          matAct T.matrix (fun j ↦ Δt⁻¹ • matAct T.matrix⁻¹ (fun k ↦ Wu k - uₙ) j) i := by
        simp only [matAct]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [(hinv j).1]
      rw [h1, matAct_smul, matAct_mul]
    rw [hact, hmul, matAct_one, smul_smul, mul_inv_cancel₀ hΔt, one_smul, add_sub_cancel]

private lemma daeStepUpdate_comp_eq_stageValues {s : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] {T : ButcherTableau s} (hdet : IsUnit T.matrix.det)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (zₙ : E) (Y W : Fin s → E)
    (hW : ∀ i : Fin s, zₙ + Δt • ∑ j : Fin s, T.matrix i j • Y j = W i) :
    zₙ + Δt • ∑ i : Fin s, T.weights i • Y i =
      zₙ + ∑ i : Fin s, T.weights i • ∑ j : Fin s, T.matrix⁻¹ i j • (W j - zₙ) := by
  have hinv_mul : T.matrix⁻¹ * T.matrix = 1 := Matrix.nonsing_inv_mul T.matrix hdet
  have hY : ∀ i : Fin s, Y i = Δt⁻¹ • ∑ j : Fin s, T.matrix⁻¹ i j • (W j - zₙ) := fun i ↦ by
    have hsub : ∀ j : Fin s, W j - zₙ = Δt • ∑ k : Fin s, T.matrix j k • Y k := fun j ↦
      sub_eq_iff_eq_add'.mpr (hW j).symm
    have hact :
        (∑ j : Fin s, T.matrix⁻¹ i j • (W j - zₙ)) =
          Δt • matAct (T.matrix⁻¹ * T.matrix) Y i := by
      have h1 : (∑ j : Fin s, T.matrix⁻¹ i j • (W j - zₙ)) =
          matAct T.matrix⁻¹ (fun j ↦ Δt • matAct T.matrix Y j) i := by
        simp only [matAct]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hsub j]
      rw [h1, matAct_smul, matAct_mul]
    rw [hact, hinv_mul, matAct_one, smul_smul, inv_mul_cancel₀ hΔt, one_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hY i, smul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hΔt, one_mul]

/-- Expressing `daeStepUpdate` directly in terms of the auxiliary stage states `(Wu, Wp)` under
`IsUnit T.matrix` and `Δt ≠ 0` (the step size `Δt` cancels out). -/
theorem daeStepUpdate_eq_stageValues {s : ℕ} {U P : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup P] [Module ℝ P]
    {T : ButcherTableau s} (hA : IsUnit T.matrix) {Δt : ℝ} (hΔt : Δt ≠ 0)
    {uₙ : U} {pₙ : P} {Yu : Fin s → U} {Yp : Fin s → P} {Wu : Fin s → U} {Wp : Fin s → P}
    (hrel : ∀ i : Fin s, daeStageState T Δt uₙ pₙ Yu Yp i = (Wu i, Wp i)) :
    daeStepUpdate T Δt uₙ pₙ Yu Yp =
      (uₙ + ∑ i : Fin s, T.weights i • ∑ j : Fin s, T.matrix⁻¹ i j • (Wu j - uₙ),
       pₙ + ∑ i : Fin s, T.weights i • ∑ j : Fin s, T.matrix⁻¹ i j • (Wp j - pₙ)) := by
  have hdet : IsUnit T.matrix.det := (Matrix.isUnit_iff_isUnit_det T.matrix).mp hA
  rw [daeStepUpdate_apply]
  refine Prod.ext ?_ ?_
  · exact daeStepUpdate_comp_eq_stageValues hdet hΔt uₙ Yu Wu (fun i ↦ congrArg Prod.fst (hrel i))
  · exact daeStepUpdate_comp_eq_stageValues hdet hΔt pₙ Yp Wp (fun i ↦ congrArg Prod.snd (hrel i))

end DAEStages

/-! ### L-Stability Criteria, Counterexample, and Canonical Tableaus -/

section LStability

private lemma tendsto_stabilityFunction_cobounded_zero_of_lim {s : ℕ} (T : ButcherTableau s)
    (hA : IsUnit T.matrix.det)
    (hlim : 1 + dotProduct T.complexWeights ((-T.complexMatrix)⁻¹ *ᵥ 1) = 0) :
    Filter.Tendsto T.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0) := by
  let A := T.complexMatrix
  let b := T.complexWeights
  have hA_det_ne : A.det ≠ 0 := by
    have hmap : A = Complex.ofRealHom.mapMatrix T.matrix := rfl
    rw [hmap, ← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hA.ne_zero
  have hnegA_det : (-A).det ≠ 0 := by
    rw [Matrix.det_neg]
    exact mul_ne_zero (neg_one_pow_ne_zero _) hA_det_ne
  let Q : ℂ → Matrix (Fin s) (Fin s) ℂ := fun z ↦ z⁻¹ • (1 : Matrix (Fin s) (Fin s) ℂ) - A
  have hinv0 : Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded
  have hQ_tendsto : Filter.Tendsto Q (Bornology.cobounded ℂ) (𝓝 (-A)) := by
    simpa [Q, zero_smul, zero_sub] using
      (hinv0.smul_const (1 : Matrix (Fin s) (Fin s) ℂ)).sub_const A
  have hQ_det_ev : ∀ᶠ z in Bornology.cobounded ℂ, (Q z).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp hQ_tendsto).eventually_ne hnegA_det
  have hz_ne_ev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz h0
    subst h0
    norm_num at hz
  have hinv_cont : ContinuousAt Inv.inv (-A) := by
    refine continuousAt_matrix_inv (-A) ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hnegA_det
  have hQinv_tendsto : Filter.Tendsto (fun z ↦ (Q z)⁻¹) (Bornology.cobounded ℂ) (𝓝 (-A)⁻¹) :=
    hinv_cont.tendsto.comp hQ_tendsto
  have hfn_tendsto :
      Filter.Tendsto (fun z ↦ 1 + dotProduct b ((Q z)⁻¹ *ᵥ 1)) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [← hlim]
    have hm : Continuous fun M : Matrix (Fin s) (Fin s) ℂ ↦ 1 + dotProduct b (M *ᵥ 1) :=
      continuous_const.add
        (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
    exact hm.continuousAt.tendsto.comp hQinv_tendsto
  refine hfn_tendsto.congr' ?_
  filter_upwards [hQ_det_ev, hz_ne_ev] with z hQz hz
  have hPz : T.stabilityPencil z = z • Q z := by
    rw [ButcherTableau.stabilityPencil_def]
    dsimp only [Q, A]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hP_unit : IsUnit (T.stabilityPencil z).det := by
    rw [hPz, Matrix.det_smul, Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero s hz) hQz)
  have hP_inv : (T.stabilityPencil z)⁻¹ = z⁻¹ • (Q z)⁻¹ := by
    rw [hPz]
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQz)]
  rw [T.stabilityFunction_of_isUnit hP_unit, hP_inv, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- Repaired $L$-stability criterion (row condition): an $A$-stable Runge–Kutta tableau with
invertible coefficient matrix `T.matrix` and a row equal to the weights (`∀ j, a_{rj} = b_j`) is
$L$-stable. -/
theorem isLStable_of_isAStable_of_row_eq_weights {s : ℕ} (T : ButcherTableau s)
    (hA : T.IsAStable) (hdet : IsUnit T.matrix.det)
    (hrow : ∃ r : Fin s, ∀ j : Fin s, T.matrix r j = T.weights j) :
    T.IsLStable :=
  ⟨hA, T.tendsto_stabilityFunction_cobounded_zero hdet hrow⟩

/-- Stiffly accurate $A$-stable Runge–Kutta tableaus with invertible coefficient matrix are
$L$-stable. -/
theorem isLStable_of_isAStable_of_isStifflyAccurate {s : ℕ} (T : ButcherTableau (s + 1))
    (hA : T.IsAStable) (hdet : IsUnit T.matrix.det) (hSA : T.IsStifflyAccurate) :
    T.IsLStable :=
  isLStable_of_isAStable_of_row_eq_weights T hA hdet ⟨Fin.last s, hSA⟩

/-- Decay at infinity (`lim_{|z| → ∞} R_T(z) = 0`) when `0 < s`, `T.matrix` is invertible, and
the first column of `T.matrix` equals `T.weights 0` everywhere (`∀ i, a_{i,0} = b_0`). -/
theorem tendsto_stabilityFunction_cobounded_zero_of_col_eq_weights {s : ℕ}
    (T : ButcherTableau s) (hs : 0 < s) (hdet : IsUnit T.matrix.det)
    (hcol : ∀ i : Fin s, T.matrix i ⟨0, hs⟩ = T.weights ⟨0, hs⟩) :
    Filter.Tendsto T.stabilityFunction (Bornology.cobounded ℂ) (𝓝 0) := by
  let c0 : Fin s := ⟨0, hs⟩
  let A := T.complexMatrix
  let b := T.complexWeights
  have hA_det_ne : A.det ≠ 0 := by
    have hmap : A = Complex.ofRealHom.mapMatrix T.matrix := rfl
    rw [hmap, ← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hdet.ne_zero
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_det_ne
  have hAe : A *ᵥ Pi.single c0 (1 : ℂ) = b c0 • (1 : Fin s → ℂ) := by
    ext i
    have hi : T.matrix i c0 = T.weights c0 := hcol i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, A, b, hi]
  have hb0_ne : b c0 ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul] at hAe
    have hmul : A⁻¹ *ᵥ (A *ᵥ Pi.single c0 (1 : ℂ)) = 0 := by rw [hAe, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mulVec] at hmul
    have hc := congr_fun hmul c0
    simp at hc
  have hAinv1 : A⁻¹ *ᵥ (1 : Fin s → ℂ) = (b c0)⁻¹ • Pi.single c0 (1 : ℂ) := by
    have h1 : A⁻¹ *ᵥ (A *ᵥ Pi.single c0 (1 : ℂ)) = A⁻¹ *ᵥ (b c0 • (1 : Fin s → ℂ)) :=
      congrArg (A⁻¹ *ᵥ ·) hAe
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
    calc
      A⁻¹ *ᵥ (1 : Fin s → ℂ) = (b c0)⁻¹ • (b c0 • (A⁻¹ *ᵥ (1 : Fin s → ℂ))) := by
        rw [smul_smul, inv_mul_cancel₀ hb0_ne, one_smul]
      _ = (b c0)⁻¹ • Pi.single c0 (1 : ℂ) := by rw [← h1]
  have hneg_inv : (-A)⁻¹ = -(A⁻¹) :=
    Matrix.inv_eq_right_inv (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ hA_unit])
  have hlim : 1 + dotProduct b ((-A)⁻¹ *ᵥ 1) = 0 := by
    rw [hneg_inv, Matrix.neg_mulVec, dotProduct_neg, hAinv1, dotProduct_smul, smul_eq_mul,
      dotProduct_single, mul_one, inv_mul_cancel₀ hb0_ne, add_neg_cancel]
  exact tendsto_stabilityFunction_cobounded_zero_of_lim T hdet hlim

/-- Repaired $L$-stability criterion (first-column condition): an $A$-stable Runge–Kutta tableau
with `0 < s`, invertible coefficient matrix `T.matrix`, and constant first column equal to the
first weight (`∀ i, a_{i,0} = b_0`) is $L$-stable. -/
theorem isLStable_of_isAStable_of_col_eq_weights {s : ℕ} (T : ButcherTableau s) (hs : 0 < s)
    (hA : T.IsAStable) (hdet : IsUnit T.matrix.det)
    (hcol : ∀ i : Fin s, T.matrix i ⟨0, hs⟩ = T.weights ⟨0, hs⟩) :
    T.IsLStable :=
  ⟨hA, tendsto_stabilityFunction_cobounded_zero_of_col_eq_weights T hs hdet hcol⟩

/-- Consistent 2-stage, 2nd-order, stiffly accurate implicit Butcher tableau
`A = [[-3/4, 3/4], [1/2, 1/2]]`, `b = [1/2, 1/2]`, `c = [0, 1]` with `det(A) = -3/4 ≠ 0` and
stability pole `z = -1`, demonstrating that invertibility of `A` plus stiff accuracy
(`a_{s,j} = b_j`) does not imply $A$-stability or $L$-stability without assuming `IsAStable`. -/
noncomputable def rowUnstableOrderTwoTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -3 / 4
    | 0, 1 => 3 / 4
    | 1, 0 => 1 / 2
    | 1, 1 => 1 / 2
    | _, _ => 0
  weights := fun _ ↦ 1 / 2
  nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1

/-- Definitional unfolding of `rowUnstableOrderTwoTableau`. -/
lemma rowUnstableOrderTwoTableau_def :
    rowUnstableOrderTwoTableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 0, 0 => -3 / 4
          | 0, 1 => 3 / 4
          | 1, 0 => 1 / 2
          | 1, 1 => 1 / 2
          | _, _ => 0,
        fun _ ↦ 1 / 2, fun i ↦ match i.1 with | 0 => 0 | _ => 1⟩ := rfl

@[simp, grind =] lemma rowUnstableOrderTwoTableau_matrix_zero_zero :
    rowUnstableOrderTwoTableau.matrix 0 0 = -3 / 4 := rfl
@[simp, grind =] lemma rowUnstableOrderTwoTableau_matrix_zero_one :
    rowUnstableOrderTwoTableau.matrix 0 1 = 3 / 4 := rfl
@[simp, grind =] lemma rowUnstableOrderTwoTableau_matrix_one_zero :
    rowUnstableOrderTwoTableau.matrix 1 0 = 1 / 2 := rfl
@[simp, grind =] lemma rowUnstableOrderTwoTableau_matrix_one_one :
    rowUnstableOrderTwoTableau.matrix 1 1 = 1 / 2 := rfl
@[simp, grind =] lemma rowUnstableOrderTwoTableau_weights_apply (i : Fin 2) :
    rowUnstableOrderTwoTableau.weights i = 1 / 2 := rfl
@[simp, grind =] lemma rowUnstableOrderTwoTableau_nodes_zero :
    rowUnstableOrderTwoTableau.nodes 0 = 0 := rfl
@[simp, grind =] lemma rowUnstableOrderTwoTableau_nodes_one :
    rowUnstableOrderTwoTableau.nodes 1 = 1 := rfl

/-- `rowUnstableOrderTwoTableau` is implicit (`¬ IsExplicit`). -/
theorem not_rowUnstableOrderTwoTableau_isExplicit :
    ¬ rowUnstableOrderTwoTableau.IsExplicit := by
  intro h
  have h00 := h 0 0 le_rfl
  norm_num at h00

/-- `rowUnstableOrderTwoTableau` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem rowUnstableOrderTwoTableau_isNodeConsistent :
    rowUnstableOrderTwoTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num

/-- `rowUnstableOrderTwoTableau` satisfies the classical order-2 (and order-1) Butcher
conditions. -/
theorem rowUnstableOrderTwoTableau_isOrderTwo :
    rowUnstableOrderTwoTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_two, rowUnstableOrderTwoTableau_weights_apply,
    rowUnstableOrderTwoTableau_nodes_zero, rowUnstableOrderTwoTableau_nodes_one]
  norm_num

/-- `rowUnstableOrderTwoTableau` has strictly positive quadrature weights `b_i > 0` and nodes
in `[0, 1]`. -/
theorem rowUnstableOrderTwoTableau_pos_weights_and_nodes_mem_Icc :
    (∀ i : Fin 2, 0 < rowUnstableOrderTwoTableau.weights i) ∧
      ∀ i : Fin 2, rowUnstableOrderTwoTableau.nodes i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun _ ↦ by norm_num, fun i ↦ ?_⟩
  fin_cases i <;> norm_num

/-- The coefficient matrix of `rowUnstableOrderTwoTableau` has nonzero determinant `-3/4`. -/
theorem rowUnstableOrderTwoTableau_isUnit_matrix_det :
    IsUnit rowUnstableOrderTwoTableau.matrix.det := by
  rw [Matrix.det_fin_two]
  simp only [rowUnstableOrderTwoTableau_matrix_zero_zero,
    rowUnstableOrderTwoTableau_matrix_zero_one, rowUnstableOrderTwoTableau_matrix_one_zero,
    rowUnstableOrderTwoTableau_matrix_one_one]
  norm_num

/-- `rowUnstableOrderTwoTableau` is stiffly accurate (`a_{1,j} = b_j`). -/
theorem rowUnstableOrderTwoTableau_isStifflyAccurate :
    rowUnstableOrderTwoTableau.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> rfl

/-- Stability pencil determinant of `rowUnstableOrderTwoTableau`:
`det(I₂ - z A_ℂ) = (1 + z) * (1 - 3 z / 4)`. -/
theorem det_rowUnstableOrderTwoTableau_stabilityPencil (z : ℂ) :
    (rowUnstableOrderTwoTableau.stabilityPencil z).det =
      (1 + z) * (1 - (3 / 4 : ℂ) * z) := by
  rw [Matrix.det_fin_two]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, Fin.isValue,
    rowUnstableOrderTwoTableau_matrix_zero_zero, rowUnstableOrderTwoTableau_matrix_zero_one,
    rowUnstableOrderTwoTableau_matrix_one_zero, rowUnstableOrderTwoTableau_matrix_one_one]
  push_cast
  ring

/-- At `z = -1` in the closed left half-plane, `rowUnstableOrderTwoTableau` has a stability pole. -/
theorem det_rowUnstableOrderTwoTableau_stabilityPencil_neg_one :
    ((-1 : ℂ).re ≤ 0) ∧ (rowUnstableOrderTwoTableau.stabilityPencil (-1)).det = 0 := by
  constructor
  · simp
  · rw [det_rowUnstableOrderTwoTableau_stabilityPencil]
    ring

/-- `rowUnstableOrderTwoTableau` is NOT $A$-stable (pole at `z = -1`). -/
theorem not_rowUnstableOrderTwoTableau_isAStable :
    ¬ rowUnstableOrderTwoTableau.IsAStable := fun hA ↦
  (hA (-1) (by simp)).1 det_rowUnstableOrderTwoTableau_stabilityPencil_neg_one.2

/-- `rowUnstableOrderTwoTableau` is NOT $L$-stable. -/
theorem not_rowUnstableOrderTwoTableau_isLStable :
    ¬ rowUnstableOrderTwoTableau.IsLStable := fun hL ↦
  not_rowUnstableOrderTwoTableau_isAStable hL.isAStable

/-- Counterexample witness for the row condition (`a_{s,j} = b_j`): a node-consistent,
second-order, stiffly accurate implicit 2-stage RK tableau with `b_i > 0`, `c_i ∈ [0, 1]`, and
invertible `A_RK` can still fail $A$-stability and $L$-stability without `IsAStable`. -/
theorem exists_orderTwo_stifflyAccurate_not_isLStable :
    ∃ T : ButcherTableau 2,
      ¬ T.IsExplicit ∧ T.IsNodeConsistent ∧ T.IsOrderTwo ∧
        (∀ i : Fin 2, 0 < T.weights i) ∧ (∀ i : Fin 2, T.nodes i ∈ Set.Icc (0 : ℝ) 1) ∧
        IsUnit T.matrix.det ∧ T.IsStifflyAccurate ∧
        (∃ z : ℂ, z.re ≤ 0 ∧ (T.stabilityPencil z).det = 0) ∧
        ¬ T.IsAStable ∧ ¬ T.IsLStable :=
  ⟨rowUnstableOrderTwoTableau, not_rowUnstableOrderTwoTableau_isExplicit,
    rowUnstableOrderTwoTableau_isNodeConsistent, rowUnstableOrderTwoTableau_isOrderTwo,
    rowUnstableOrderTwoTableau_pos_weights_and_nodes_mem_Icc.1,
    rowUnstableOrderTwoTableau_pos_weights_and_nodes_mem_Icc.2,
    rowUnstableOrderTwoTableau_isUnit_matrix_det, rowUnstableOrderTwoTableau_isStifflyAccurate,
    ⟨-1, det_rowUnstableOrderTwoTableau_stabilityPencil_neg_one⟩,
    not_rowUnstableOrderTwoTableau_isAStable, not_rowUnstableOrderTwoTableau_isLStable⟩

/-- Consistent 2-stage, 1st-order implicit Butcher tableau
`A = [[1/4, 3/4], [1/4, -1/4]]`, `b = [1/4, 3/4]`, `c = [1, 0]` with `det(A) = -1/4 ≠ 0` and
stability pole `z = -2`, demonstrating that invertibility of `A` plus constant first column
(`a_{i,0} = b_0`) does not imply $A$-stability or $L$-stability without assuming `IsAStable`. -/
noncomputable def colUnstableOrderOneTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 / 4
    | 0, 1 => 3 / 4
    | 1, 0 => 1 / 4
    | 1, 1 => -1 / 4
    | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 4 | _ => 3 / 4
  nodes := fun i ↦ match i.1 with | 0 => 1 | _ => 0

/-- Definitional unfolding of `colUnstableOrderOneTableau`. -/
lemma colUnstableOrderOneTableau_def :
    colUnstableOrderOneTableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 0, 0 => 1 / 4
          | 0, 1 => 3 / 4
          | 1, 0 => 1 / 4
          | 1, 1 => -1 / 4
          | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 1 / 4 | _ => 3 / 4,
        fun i ↦ match i.1 with | 0 => 1 | _ => 0⟩ := rfl

@[simp, grind =] lemma colUnstableOrderOneTableau_matrix_zero_zero :
    colUnstableOrderOneTableau.matrix 0 0 = 1 / 4 := rfl
@[simp, grind =] lemma colUnstableOrderOneTableau_matrix_zero_one :
    colUnstableOrderOneTableau.matrix 0 1 = 3 / 4 := rfl
@[simp, grind =] lemma colUnstableOrderOneTableau_matrix_one_zero :
    colUnstableOrderOneTableau.matrix 1 0 = 1 / 4 := rfl
@[simp, grind =] lemma colUnstableOrderOneTableau_matrix_one_one :
    colUnstableOrderOneTableau.matrix 1 1 = -1 / 4 := rfl
@[simp, grind =] lemma colUnstableOrderOneTableau_weights_zero :
    colUnstableOrderOneTableau.weights 0 = 1 / 4 := rfl
@[simp, grind =] lemma colUnstableOrderOneTableau_weights_one :
    colUnstableOrderOneTableau.weights 1 = 3 / 4 := rfl
@[simp, grind =] lemma colUnstableOrderOneTableau_nodes_zero :
    colUnstableOrderOneTableau.nodes 0 = 1 := rfl
@[simp, grind =] lemma colUnstableOrderOneTableau_nodes_one :
    colUnstableOrderOneTableau.nodes 1 = 0 := rfl

/-- `colUnstableOrderOneTableau` is implicit (`¬ IsExplicit`). -/
theorem not_colUnstableOrderOneTableau_isExplicit :
    ¬ colUnstableOrderOneTableau.IsExplicit := by
  intro h
  have h00 := h 0 0 le_rfl
  norm_num at h00

/-- `colUnstableOrderOneTableau` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem colUnstableOrderOneTableau_isNodeConsistent :
    colUnstableOrderOneTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num

/-- `colUnstableOrderOneTableau` satisfies the classical order-1 Butcher condition (`∑ b_i = 1`). -/
theorem colUnstableOrderOneTableau_isOrderOne :
    colUnstableOrderOneTableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_two, colUnstableOrderOneTableau_weights_zero,
    colUnstableOrderOneTableau_weights_one]
  norm_num

/-- `colUnstableOrderOneTableau` has strictly positive quadrature weights `b_i > 0` and nodes
in `[0, 1]`. -/
theorem colUnstableOrderOneTableau_pos_weights_and_nodes_mem_Icc :
    (∀ i : Fin 2, 0 < colUnstableOrderOneTableau.weights i) ∧
      ∀ i : Fin 2, colUnstableOrderOneTableau.nodes i ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> intro i <;> fin_cases i <;> norm_num

/-- The coefficient matrix of `colUnstableOrderOneTableau` has nonzero determinant `-1/4`. -/
theorem colUnstableOrderOneTableau_isUnit_matrix_det :
    IsUnit colUnstableOrderOneTableau.matrix.det := by
  rw [Matrix.det_fin_two]
  simp only [colUnstableOrderOneTableau_matrix_zero_zero,
    colUnstableOrderOneTableau_matrix_zero_one, colUnstableOrderOneTableau_matrix_one_zero,
    colUnstableOrderOneTableau_matrix_one_one]
  norm_num

/-- `colUnstableOrderOneTableau` satisfies the first-column condition `a_{i,0} = b_0`. -/
theorem colUnstableOrderOneTableau_col_zero_eq_weights (i : Fin 2) :
    colUnstableOrderOneTableau.matrix i 0 = colUnstableOrderOneTableau.weights 0 := by
  fin_cases i <;> rfl

/-- Stability pencil determinant of `colUnstableOrderOneTableau`:
`det(I₂ - z A_ℂ) = (1 + z / 2) * (1 - z / 2)`. -/
theorem det_colUnstableOrderOneTableau_stabilityPencil (z : ℂ) :
    (colUnstableOrderOneTableau.stabilityPencil z).det =
      (1 + z / 2) * (1 - z / 2) := by
  rw [Matrix.det_fin_two]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, Fin.isValue,
    colUnstableOrderOneTableau_matrix_zero_zero, colUnstableOrderOneTableau_matrix_zero_one,
    colUnstableOrderOneTableau_matrix_one_zero, colUnstableOrderOneTableau_matrix_one_one]
  push_cast
  ring

/-- At `z = -2` in the closed left half-plane, `colUnstableOrderOneTableau` has a stability pole. -/
theorem det_colUnstableOrderOneTableau_stabilityPencil_neg_two :
    ((-2 : ℂ).re ≤ 0) ∧ (colUnstableOrderOneTableau.stabilityPencil (-2)).det = 0 := by
  constructor
  · norm_num
  · rw [det_colUnstableOrderOneTableau_stabilityPencil]
    ring

/-- `colUnstableOrderOneTableau` is NOT $A$-stable (pole at `z = -2`). -/
theorem not_colUnstableOrderOneTableau_isAStable :
    ¬ colUnstableOrderOneTableau.IsAStable := fun hA ↦
  (hA (-2) (by norm_num)).1 det_colUnstableOrderOneTableau_stabilityPencil_neg_two.2

/-- `colUnstableOrderOneTableau` is NOT $L$-stable. -/
theorem not_colUnstableOrderOneTableau_isLStable :
    ¬ colUnstableOrderOneTableau.IsLStable := fun hL ↦
  not_colUnstableOrderOneTableau_isAStable hL.isAStable

/-- Counterexample witness for the column condition (`a_{i,0} = b_0`): a node-consistent,
first-order implicit 2-stage RK tableau with `b_i > 0`, `c_i ∈ [0, 1]`, and invertible `A_RK`
satisfying `a_{i,0} = b_0` can still fail $A$-stability and $L$-stability without `IsAStable`. -/
theorem exists_orderOne_col_eq_weights_not_isLStable :
    ∃ T : ButcherTableau 2,
      ¬ T.IsExplicit ∧ T.IsNodeConsistent ∧ T.IsOrderOne ∧
        (∀ i : Fin 2, 0 < T.weights i) ∧ (∀ i : Fin 2, T.nodes i ∈ Set.Icc (0 : ℝ) 1) ∧
        IsUnit T.matrix.det ∧ (∀ i : Fin 2, T.matrix i 0 = T.weights 0) ∧
        (∃ z : ℂ, z.re ≤ 0 ∧ (T.stabilityPencil z).det = 0) ∧
        ¬ T.IsAStable ∧ ¬ T.IsLStable :=
  ⟨colUnstableOrderOneTableau, not_colUnstableOrderOneTableau_isExplicit,
    colUnstableOrderOneTableau_isNodeConsistent, colUnstableOrderOneTableau_isOrderOne,
    colUnstableOrderOneTableau_pos_weights_and_nodes_mem_Icc.1,
    colUnstableOrderOneTableau_pos_weights_and_nodes_mem_Icc.2,
    colUnstableOrderOneTableau_isUnit_matrix_det,
    colUnstableOrderOneTableau_col_zero_eq_weights,
    ⟨-2, det_colUnstableOrderOneTableau_stabilityPencil_neg_two⟩,
    not_colUnstableOrderOneTableau_isAStable, not_colUnstableOrderOneTableau_isLStable⟩

/-- The Backward Euler matrix has unit determinant `1`. -/
theorem backwardEulerTableau_isUnit_matrix_det : IsUnit backwardEulerTableau.matrix.det := by
  rw [Matrix.det_unique]
  simp

/-- The Backward Euler matrix is invertible (`IsUnit backwardEulerTableau.matrix`). -/
theorem backwardEulerTableau_isUnit_matrix : IsUnit backwardEulerTableau.matrix :=
  (Matrix.isUnit_iff_isUnit_det backwardEulerTableau.matrix).mpr
    backwardEulerTableau_isUnit_matrix_det

/-- Backward Euler is $L$-stable with invertible matrix (satisfying both row and column
criteria). -/
theorem backwardEulerTableau_isLStable_and_isUnit_det :
    backwardEulerTableau.IsLStable ∧ IsUnit backwardEulerTableau.matrix.det := by
  refine ⟨?_, backwardEulerTableau_isUnit_matrix_det⟩
  exact isLStable_of_isAStable_of_col_eq_weights backwardEulerTableau Nat.zero_lt_one
    backwardEulerTableau_isAStable backwardEulerTableau_isUnit_matrix_det fun _ ↦ rfl

/-- The 2-stage SDIRK matrix `dirk2Tableau.matrix` has unit determinant `dirk2Nu^2`. -/
theorem dirk2Tableau_isUnit_matrix_det : IsUnit dirk2Tableau.matrix.det := by
  rw [Matrix.det_fin_two]
  simp only [dirk2Tableau_matrix_zero_zero, dirk2Tableau_matrix_zero_one,
    dirk2Tableau_matrix_one_zero, dirk2Tableau_matrix_one_one, zero_mul, sub_zero]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero dirk2Nu_ne_zero dirk2Nu_ne_zero)

/-- The 2-stage SDIRK matrix `dirk2Tableau.matrix` is invertible (`IsUnit dirk2Tableau.matrix`). -/
theorem dirk2Tableau_isUnit_matrix : IsUnit dirk2Tableau.matrix :=
  (Matrix.isUnit_iff_isUnit_det dirk2Tableau.matrix).mpr dirk2Tableau_isUnit_matrix_det

/-- `dirk2Tableau` is $L$-stable with invertible matrix via stiff accuracy (`a_{1,j} = b_j`). -/
theorem dirk2Tableau_isLStable_and_isUnit_det :
    dirk2Tableau.IsLStable ∧ IsUnit dirk2Tableau.matrix.det :=
  ⟨isLStable_of_isAStable_of_isStifflyAccurate dirk2Tableau dirk2Tableau_isAStable
    dirk2Tableau_isUnit_matrix_det dirk2Tableau_isStifflyAccurate,
    dirk2Tableau_isUnit_matrix_det⟩

end LStability

/-! ### Non-Vacuity Witness on a Linear Index-2 DAE -/

section NonVacuityWitness

/-- Differential right-hand side `F ((u₁, u₂), p) t = (-u₁ + p + t, -u₂)` of a non-degenerate
linear index-2 DAE on `U = ℝ × ℝ` and `P = ℝ`. -/
def linearIndex2F (w : (ℝ × ℝ) × ℝ) (t : ℝ) : ℝ × ℝ :=
  (-w.1.1 + w.2 + t, -w.1.2)

/-- Definitional unfolding of `linearIndex2F`. -/
lemma linearIndex2F_def (w : (ℝ × ℝ) × ℝ) (t : ℝ) :
    linearIndex2F w t = (-w.1.1 + w.2 + t, -w.1.2) := rfl

/-- Evaluation formula for `linearIndex2F`. -/
@[simp, grind =] lemma linearIndex2F_apply (u₁ u₂ p t : ℝ) :
    linearIndex2F ((u₁, u₂), p) t = (-u₁ + p + t, -u₂) := rfl

/-- Linear algebraic constraint `G (u₁, u₂) _ = u₁` of the linear index-2 DAE. -/
def linearIndex2G (u : ℝ × ℝ) (_ : ℝ) : ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ u

/-- Definitional unfolding of `linearIndex2G`. -/
lemma linearIndex2G_def (u : ℝ × ℝ) (t : ℝ) :
    linearIndex2G u t = ContinuousLinearMap.fst ℝ ℝ ℝ u := rfl

/-- Evaluation formula for `linearIndex2G`. -/
@[simp, grind =] lemma linearIndex2G_apply (u₁ u₂ t : ℝ) :
    linearIndex2G (u₁, u₂) t = u₁ := rfl

/-- Analytic solution `u(t) = (0, exp(-t))`, `p(t) = -t` solving the linear index-2 DAE
`(linearIndex2F, linearIndex2G)` on `(0, T)` for any `T : ℝ`. -/
theorem linearIndex2DAE_solves (T : ℝ) :
    SolvesIndex2DAE linearIndex2F linearIndex2G T
      (fun t ↦ (0, Real.exp (-t))) (fun t ↦ -t) := by
  intro t _
  refine ⟨?_, by simp⟩
  have h1 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    have hneg := (hasDerivAt_id t).neg
    simpa [Function.comp_def] using hneg.exp
  have hp : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), Real.exp (-s))) (0, -Real.exp (-t)) t :=
    h1.prodMk h2
  exact hp.congr_deriv (by simp)

/-- Consistent initial condition at `t₀ = 0`, `u₀ = (0, 1)`, `p₀ = 0` for the linear index-2 DAE
`(linearIndex2F, linearIndex2G)`. -/
theorem linearIndex2DAE_consistent_initial :
    IsConsistentInitialCondition linearIndex2F linearIndex2G 0 (0, 1) 0 := by
  change IsConsistentInitialCondition linearIndex2F
    (fun u _ ↦ ContinuousLinearMap.fst ℝ ℝ ℝ u) 0 (0, 1) 0
  rw [isConsistentInitialCondition_continuousLinearMap_iff]
  simp

/-- Closed-form Backward Euler stage slopes `Yu = (0, -(1 + Δt)⁻¹)` and `Yp = -1` solving
`IsDAEStageSolution` on the linear index-2 DAE for every `Δt > 0`. -/
theorem linearIndex2DAE_backwardEuler_stage_sol {Δt : ℝ} (hΔt : 0 < Δt) :
    let Yu : Fin 1 → ℝ × ℝ := fun _ ↦ (0, -(1 + Δt)⁻¹)
    let Yp : Fin 1 → ℝ := fun _ ↦ -1
    IsDAEStageSolution backwardEulerTableau linearIndex2F linearIndex2G 0 Δt (0, 1) 0 Yu Yp := by
  intro Yu Yp i
  have h1 : 1 + Δt ≠ 0 := by linarith
  simp only [Fin.sum_univ_one, backwardEulerTableau_matrix_apply, backwardEulerTableau_nodes_apply,
    daeStageState_apply, one_smul, zero_add, one_mul, Prod.smul_mk, Prod.mk_add_mk, add_zero,
    smul_eq_mul, mul_zero, mul_neg, mul_one, Yu, Yp]
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · simp
  · simp only [linearIndex2F_apply]
    field_simp
    ring
  · simp

/-- Closed-form auxiliary stage state `daeStageState` and stage-value solution for Backward Euler
on the linear index-2 DAE at any `Δt > 0`. -/
theorem linearIndex2DAE_backwardEuler_stage_value_sol {Δt : ℝ} (hΔt : 0 < Δt) :
    let Wu : Fin 1 → ℝ × ℝ := fun _ ↦ (0, (1 + Δt)⁻¹)
    let Wp : Fin 1 → ℝ := fun _ ↦ -Δt
    (∀ i : Fin 1,
      daeStageState backwardEulerTableau Δt (0, 1) 0
        (fun _ ↦ (0, -(1 + Δt)⁻¹)) (fun _ ↦ -1) i = (Wu i, Wp i)) ∧
      IsDAEStageValueSolution backwardEulerTableau linearIndex2F linearIndex2G 0 Δt (0, 1)
        Wu Wp := by
  intro Wu Wp
  have h1 : 1 + Δt ≠ 0 := by linarith
  have hsnd : (1 : ℝ) + -(Δt * (1 + Δt)⁻¹) = (1 + Δt)⁻¹ := by
    field_simp
    ring
  have hrel : ∀ i : Fin 1,
      daeStageState backwardEulerTableau Δt (0, 1) 0
        (fun _ ↦ (0, -(1 + Δt)⁻¹)) (fun _ ↦ -1) i = (Wu i, Wp i) := fun i ↦ by
    simp only [Fin.sum_univ_one, backwardEulerTableau_matrix_apply, daeStageState_apply, one_smul,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, zero_add, mul_zero, mul_neg, mul_one, Wu, Wp]
    exact Prod.ext (Prod.ext rfl hsnd) rfl
  refine ⟨hrel, ?_⟩
  rw [← isDAEStageSolution_iff_isDAEStageValueSolution
    backwardEulerTableau_isUnit_matrix hΔt.ne' hrel]
  exact linearIndex2DAE_backwardEuler_stage_sol hΔt

/-- Closed-form Backward Euler step update `((0, (1 + Δt)⁻¹), -Δt)` on the linear index-2 DAE,
together with algebraic constraint preservation at time `Δt`. -/
theorem linearIndex2DAE_backwardEuler_step_update {Δt : ℝ} (hΔt : 0 < Δt) :
    let Yu : Fin 1 → ℝ × ℝ := fun _ ↦ (0, -(1 + Δt)⁻¹)
    let Yp : Fin 1 → ℝ := fun _ ↦ -1
    daeStepUpdate backwardEulerTableau Δt (0, 1) 0 Yu Yp = ((0, (1 + Δt)⁻¹), -Δt) ∧
      linearIndex2G (daeStepUpdate backwardEulerTableau Δt (0, 1) 0 Yu Yp).1 Δt = 0 := by
  intro Yu Yp
  have h1 : 1 + Δt ≠ 0 := by linarith
  have hsnd : (1 : ℝ) + -(Δt * (1 + Δt)⁻¹) = (1 + Δt)⁻¹ := by
    field_simp
    ring
  have hupd : daeStepUpdate backwardEulerTableau Δt (0, 1) 0 Yu Yp = ((0, (1 + Δt)⁻¹), -Δt) := by
    simp only [daeStepUpdate_apply, Fin.sum_univ_one, backwardEulerTableau_weights_apply, one_smul,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one,
      Yu, Yp]
    exact Prod.ext (Prod.ext rfl hsnd) rfl
  refine ⟨hupd, ?_⟩
  rw [hupd]
  simp

/-- Joint non-vacuity witness showing that `SolvesIndex2DAE`, `IsConsistentInitialCondition`,
`IsDAEStageSolution`, `IsDAEStageValueSolution`, and constraint-preserving `daeStepUpdate` are
simultaneously inhabited on a genuine linear index-2 DAE. -/
theorem exists_linearIndex2DAE_nonvacuity :
    ∃ (F : (ℝ × ℝ) × ℝ → ℝ → ℝ × ℝ) (G : (ℝ × ℝ) → ℝ → ℝ)
      (u : ℝ → ℝ × ℝ) (p : ℝ → ℝ) (Yu : Fin 1 → ℝ × ℝ) (Yp : Fin 1 → ℝ)
      (Wu : Fin 1 → ℝ × ℝ) (Wp : Fin 1 → ℝ),
      SolvesIndex2DAE F G 1 u p ∧
        IsConsistentInitialCondition F G 0 (u 0) (p 0) ∧
        IsDAEStageSolution backwardEulerTableau F G 0 1 (u 0) (p 0) Yu Yp ∧
        (∀ i : Fin 1, daeStageState backwardEulerTableau 1 (u 0) (p 0) Yu Yp i = (Wu i, Wp i)) ∧
        IsDAEStageValueSolution backwardEulerTableau F G 0 1 (u 0) Wu Wp ∧
        G (daeStepUpdate backwardEulerTableau 1 (u 0) (p 0) Yu Yp).1 1 = 0 := by
  refine ⟨linearIndex2F, linearIndex2G, fun t ↦ (0, Real.exp (-t)), fun t ↦ -t,
    fun _ ↦ (0, -(1 + 1 : ℝ)⁻¹), fun _ ↦ -1, fun _ ↦ (0, (1 + 1 : ℝ)⁻¹), fun _ ↦ -1,
    linearIndex2DAE_solves 1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using linearIndex2DAE_consistent_initial
  · simpa using linearIndex2DAE_backwardEuler_stage_sol zero_lt_one
  · simpa using (linearIndex2DAE_backwardEuler_stage_value_sol zero_lt_one).1
  · simpa using (linearIndex2DAE_backwardEuler_stage_value_sol zero_lt_one).2
  · simp

end NonVacuityWitness

end Papers.arxiv_2506_04451
