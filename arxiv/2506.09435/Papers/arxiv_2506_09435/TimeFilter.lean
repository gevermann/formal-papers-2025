module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Visbech, Anders Melander, Allan Peter
   Engsig-Karup, "FNPF-SEM: A parallel spectral element model in Firedrake for fully nonlinear
   water wave simulations", arXiv:2506.09435, https://arxiv.org/abs/2506.09435. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.ModalBasis
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2506_09435.Variational

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Explicit Runge-Kutta Time Integration, Modal Filtering, and Relaxation Zones

This module formalizes the temporal discretization, modal spectral element filtering, wave
generation and absorption relaxation zones, and complete computational workflow of the parallel
spectral element FNPF model in Lean with standard Lean axioms.

## Main declarations

* **ERK4 Butcher tableau and order conditions**: `erk4Tableau`, `erk4Tableau_isExplicit`,
  `erk4Tableau_isNodeConsistent`, `erk4Tableau_isOrderThree`, `IsButcherOrderFour`,
  `erk4Tableau_isOrderFour`.
* **Non-autonomous ERK4 time-stepping and CFL condition**: `erk4StageOne`, `erk4StageTwo`,
  `erk4StageThree`, `erk4StageFour`, `erk4Stages`, `erk4Step`, `erk4StateStages`,
  `erk4StateStages_isStageSolution`, `erk4Step_autonomous_eq_stageOut`,
  `erk4Step_linear_smul`, `erk4Step_linear_real`, `erk4Step_poly_four_exact`,
  `defaultCFL`, `cflTimeStep`, `cflTimeStep_pos`, `cflTimeStep_mono_dxMin`,
  `cflTimeStep_anti_uMax`, `courantNumber_cflTimeStep`.
* **Reference triangle and modal-nodal Vandermonde filtering**: `refTriangle`,
  `convex_refTriangle`, `isCompact_refTriangle`, `refTriangleVert0`, `refTriangleVert1`,
  `refTriangleVert2`, `refTriangle_nonempty`, `triangularNodeCount`, `modalOfNodal`,
  `nodalOfModal`, `nodalModalFilter`, `nodalModalFilter_eq_mulVec`,
  `nodalOfModal_modalOfNodal`, `modalOfNodal_nodalOfModal`, `nodalModalFilter_one`,
  `nodalModalFilter_mul`, `nodalModalFilter_nodalOfModal_of_mulVec_eq`,
  `sum_sq_diagonal_mulVec_le`, `sum_sq_modalOfNodal_nodalModalFilter_le`,
  `refTriangleP1Nodes`, `refTriangleP1Modes`, `refTriangleP1Vandermonde`,
  `det_refTriangleP1Vandermonde`, `isUnit_det_refTriangleP1Vandermonde`,
  `nodalModalFilter_refTriangleP1_cutoff_witness`.
* **Wave steepness, relaxation zones, and computational workflow**: `waveSteepness`,
  `relativeSteepness`, `relaxationBlend`, `generationRamp`, `applyRelaxationZone`,
  `relaxationBlend_zero`, `relaxationBlend_one`, `relaxationBlend_mem_Icc`,
  `abs_relaxationBlend_sub_eq`, `abs_relaxationBlend_sub_le`, `generationRamp_zero`,
  `generationRamp_of_nonpos`, `generationRamp_of_five_mul_le`, `generationRamp_mem_Icc`,
  `generationRamp_mono`, `rampedRelaxation_zero_time`, `rampedRelaxation_after_five_periods`,
  `zakharovStateTendency`, `zakharovStateTendency_zero`, `fnpfWorkflowStage`,
  `fnpfWorkflowStep`, `fnpfWorkflowStep_quiescent_invariant`,
  `fnpfWorkflowStep_targetZone_exact`.

## Source correspondence

* `Texts/Numerical_discretization.tex`, Section 3.2 (`\label{sec:num_dis}`, lines 86–90):
  classical explicit 4-stage, 4th-order Runge-Kutta (ERK4) scheme and CFL time-step formula
  $\Delta t = C_{\mathrm{CFL}} \Delta x_{\min} u_{\max}^{-1}$ with $C_{\mathrm{CFL}} = 0.95$.
* `Texts/Numerical_discretization.tex`, Section 3.2 (lines 92–106):
  reference triangle $\mathcal{R} = \{(r, s) \mid (r, s) \ge -1,\; r + s \le 0\}$, nodal count
  $n_p = (p + 1)(p + 2) / 2$, Vandermonde transform $\widehat{g}_n = \mathcal{V}^{-1} g_n$,
  modal filter $\widehat{g}_{n,\mathrm{filtered}} = \mathcal{F} \widehat{g}_n$, and nodal
  reconstruction $g_{n,\mathrm{filtered}} = \mathcal{V} \widehat{g}_{n,\mathrm{filtered}}$.
* `Texts/Numerical_discretization.tex`, Section 3.3 (lines 116–125):
  wave steepness $\varepsilon = H / L$, relative steepness $\varepsilon / \varepsilon_{\max}$,
  relaxation blending $f = (1 - C_r) f + C_r f_{\mathrm{true}}$, and five-period linear
  generation ramp.
* `Texts/Numerical_discretization.tex`, Section 3.4 (lines 138–170):
  semi-discrete computational workflow combining vertical mesh update, Dirichlet-Laplace
  vertical velocity recovery, surface extraction via $m$, Zakharov free-surface tendencies,
  ERK4 stage integration, relaxation zones, and element-wise modal filtering.

## Formalization Notes

None in Sections 3.2–3.4.
-/

public section

noncomputable section

open Filter Set
open scoped Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2506_09435

/-! ### 1. Classical 4-Stage, 4th-Order Explicit Runge-Kutta (ERK4) & CFL Condition -/

/-- Classical 4-stage, 4th-order explicit Runge-Kutta Butcher tableau with
$A = [[0,0,0,0],[1/2,0,0,0],[0,1/2,0,0],[0,0,1,0]]$, $b = [1/6,1/3,1/3,1/6]$,
and $c = [0,1/2,1/2,1]$. -/
def erk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 1 / 2
    | 2, 1 => 1 / 2
    | 3, 2 => 1
    | _, _ => 0
  weights := fun i ↦
    match i.1 with
    | 0 => 1 / 6
    | 1 => 1 / 3
    | 2 => 1 / 3
    | _ => 1 / 6
  nodes := fun i ↦
    match i.1 with
    | 0 => 0
    | 1 => 1 / 2
    | 2 => 1 / 2
    | _ => 1

/-- Definitional unfolding of `erk4Tableau`. -/
theorem erk4Tableau_def :
    erk4Tableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with
          | 1, 0 => 1 / 2
          | 2, 1 => 1 / 2
          | 3, 2 => 1
          | _, _ => 0,
        fun i ↦
          match i.1 with
          | 0 => 1 / 6
          | 1 => 1 / 3
          | 2 => 1 / 3
          | _ => 1 / 6,
        fun i ↦
          match i.1 with
          | 0 => 0
          | 1 => 1 / 2
          | 2 => 1 / 2
          | _ => 1⟩ := by rfl

/-- Upper-triangular entries `i ≤ j` of `erk4Tableau.matrix` vanish. -/
@[simp] theorem erk4Tableau_matrix_of_le {i j : Fin 4} (hij : i ≤ j) :
    erk4Tableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [erk4Tableau]

/-- Subdiagonal matrix entry `a_{10} = 1 / 2` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_matrix_one_zero : erk4Tableau.matrix 1 0 = 1 / 2 := by rfl
/-- Subdiagonal matrix entry `a_{20} = 0` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_matrix_two_zero : erk4Tableau.matrix 2 0 = 0 := by rfl
/-- Subdiagonal matrix entry `a_{21} = 1 / 2` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_matrix_two_one : erk4Tableau.matrix 2 1 = 1 / 2 := by rfl
/-- Subdiagonal matrix entry `a_{30} = 0` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_matrix_three_zero : erk4Tableau.matrix 3 0 = 0 := by rfl
/-- Subdiagonal matrix entry `a_{31} = 0` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_matrix_three_one : erk4Tableau.matrix 3 1 = 0 := by rfl
/-- Subdiagonal matrix entry `a_{32} = 1` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_matrix_three_two : erk4Tableau.matrix 3 2 = 1 := by rfl
/-- First quadrature weight `b_0 = 1 / 6` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_weights_zero : erk4Tableau.weights 0 = 1 / 6 := by rfl
/-- Second quadrature weight `b_1 = 1 / 3` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_weights_one : erk4Tableau.weights 1 = 1 / 3 := by rfl
/-- Third quadrature weight `b_2 = 1 / 3` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_weights_two : erk4Tableau.weights 2 = 1 / 3 := by rfl
/-- Fourth quadrature weight `b_3 = 1 / 6` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_weights_three : erk4Tableau.weights 3 = 1 / 6 := by rfl
/-- First stage node `c_0 = 0` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_nodes_zero : erk4Tableau.nodes 0 = 0 := by rfl
/-- Second stage node `c_1 = 1 / 2` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_nodes_one : erk4Tableau.nodes 1 = 1 / 2 := by rfl
/-- Third stage node `c_2 = 1 / 2` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_nodes_two : erk4Tableau.nodes 2 = 1 / 2 := by rfl
/-- Fourth stage node `c_3 = 1` of `erk4Tableau`. -/
@[simp] theorem erk4Tableau_nodes_three : erk4Tableau.nodes 3 = 1 := by rfl

/-- `erk4Tableau` is strictly lower-triangular (explicit). -/
theorem erk4Tableau_isExplicit : erk4Tableau.IsExplicit :=
  fun _ _ hij ↦ erk4Tableau_matrix_of_le hij

/-- `erk4Tableau` is node-consistent ($c_i = \sum_j a_{ij}$). -/
theorem erk4Tableau_isNodeConsistent : erk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num [erk4Tableau]

/-- `erk4Tableau` satisfies all classical order-1, order-2, and order-3 Butcher conditions. -/
theorem erk4Tableau_isOrderThree : erk4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]
  norm_num [erk4Tableau]

/-- Classical order-4 Butcher conditions for a Runge-Kutta tableau: order-3 consistency together
with the four fourth-order rooted-tree quadrature conditions. -/
def IsButcherOrderFour {s : ℕ} (T : ButcherTableau s) : Prop :=
  T.IsOrderThree ∧
    (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24

/-- Definitional unfolding of `IsButcherOrderFour`. -/
theorem isButcherOrderFour_def {s : ℕ} (T : ButcherTableau s) :
    IsButcherOrderFour T =
      (T.IsOrderThree ∧
        (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
        (∑ i : Fin s, ∑ j : Fin s,
          T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
        (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
          T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24) := by rfl

/-- Characterization of `IsButcherOrderFour`. -/
@[simp] theorem isButcherOrderFour_iff {s : ℕ} {T : ButcherTableau s} :
    IsButcherOrderFour T ↔
      T.IsOrderThree ∧
        (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
        (∑ i : Fin s, ∑ j : Fin s,
          T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
        (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
          T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 := Iff.rfl

/-- `erk4Tableau` satisfies all classical fourth-order Butcher conditions. -/
theorem erk4Tableau_isOrderFour : IsButcherOrderFour erk4Tableau := by
  refine ⟨erk4Tableau_isOrderThree, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Fin.sum_univ_four] <;> norm_num [erk4Tableau]

/-- First ERK4 slope stage $k_1 = f(t, y)$. -/
def erk4StageOne {E : Type*} (f : ℝ → E → E) (t : ℝ) (y : E) : E := f t y
/-- Definitional unfolding of `erk4StageOne`. -/
theorem erk4StageOne_def {E : Type*} : erk4StageOne (E := E) = fun f t y ↦ f t y := by rfl
/-- Evaluation of `erk4StageOne`. -/
@[simp] theorem erk4StageOne_apply {E : Type*} (f : ℝ → E → E) (t : ℝ) (y : E) :
    erk4StageOne f t y = f t y := by rfl

section ERK4Step

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Second ERK4 slope stage $k_2 = f(t + \Delta t / 2, y + (\Delta t / 2) k_1)$. -/
def erk4StageTwo (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) : E :=
  f (t + dt / 2) (y + (dt / 2) • erk4StageOne f t y)
/-- Definitional unfolding of `erk4StageTwo`. -/
theorem erk4StageTwo_def :
    erk4StageTwo (E := E) = fun f t y dt ↦ f (t + dt / 2) (y + (dt / 2) • erk4StageOne f t y) :=
  by rfl
/-- Evaluation of `erk4StageTwo`. -/
@[simp] theorem erk4StageTwo_apply (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) :
    erk4StageTwo f t y dt = f (t + dt / 2) (y + (dt / 2) • erk4StageOne f t y) := by rfl

/-- Third ERK4 slope stage $k_3 = f(t + \Delta t / 2, y + (\Delta t / 2) k_2)$. -/
def erk4StageThree (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) : E :=
  f (t + dt / 2) (y + (dt / 2) • erk4StageTwo f t y dt)
/-- Definitional unfolding of `erk4StageThree`. -/
theorem erk4StageThree_def :
    erk4StageThree (E := E) =
      fun f t y dt ↦ f (t + dt / 2) (y + (dt / 2) • erk4StageTwo f t y dt) := by rfl
/-- Evaluation of `erk4StageThree`. -/
@[simp] theorem erk4StageThree_apply (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) :
    erk4StageThree f t y dt = f (t + dt / 2) (y + (dt / 2) • erk4StageTwo f t y dt) := by rfl

/-- Fourth ERK4 slope stage $k_4 = f(t + \Delta t, y + \Delta t\, k_3)$. -/
def erk4StageFour (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) : E :=
  f (t + dt) (y + dt • erk4StageThree f t y dt)
/-- Definitional unfolding of `erk4StageFour`. -/
theorem erk4StageFour_def :
    erk4StageFour (E := E) = fun f t y dt ↦ f (t + dt) (y + dt • erk4StageThree f t y dt) := by rfl
/-- Evaluation of `erk4StageFour`. -/
@[simp] theorem erk4StageFour_apply (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) :
    erk4StageFour f t y dt = f (t + dt) (y + dt • erk4StageThree f t y dt) := by rfl

/-- Tuple of all four non-autonomous ERK4 slope stages $(k_1, k_2, k_3, k_4)$. -/
def erk4Stages (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) : Fin 4 → E
  | ⟨0, _⟩ => erk4StageOne f t y
  | ⟨1, _⟩ => erk4StageTwo f t y dt
  | ⟨2, _⟩ => erk4StageThree f t y dt
  | ⟨3, _⟩ => erk4StageFour f t y dt

/-- Definitional unfolding of `erk4Stages`. -/
theorem erk4Stages_def (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) :
    erk4Stages f t y dt = fun i ↦
      match i with
      | ⟨0, _⟩ => erk4StageOne f t y
      | ⟨1, _⟩ => erk4StageTwo f t y dt
      | ⟨2, _⟩ => erk4StageThree f t y dt
      | ⟨3, _⟩ => erk4StageFour f t y dt := by rfl

/-- Componentwise evaluation of `erk4Stages` at index `0`. -/
@[simp] theorem erk4Stages_zero (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) :
    erk4Stages f t y dt 0 = erk4StageOne f t y := by rfl
/-- Componentwise evaluation of `erk4Stages` at index `1`. -/
@[simp] theorem erk4Stages_one (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) :
    erk4Stages f t y dt 1 = erk4StageTwo f t y dt := by rfl
/-- Componentwise evaluation of `erk4Stages` at index `2`. -/
@[simp] theorem erk4Stages_two (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) :
    erk4Stages f t y dt 2 = erk4StageThree f t y dt := by rfl
/-- Componentwise evaluation of `erk4Stages` at index `3`. -/
@[simp] theorem erk4Stages_three (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) :
    erk4Stages f t y dt 3 = erk4StageFour f t y dt := by rfl

/-- One-step non-autonomous ERK4 update
$y_{n+1} = y_n + \frac{\Delta t}{6}(k_1 + 2 k_2 + 2 k_3 + k_4)$. -/
def erk4Step (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) : E :=
  y + (dt / 6) •
    (erk4StageOne f t y + 2 • erk4StageTwo f t y dt +
      2 • erk4StageThree f t y dt + erk4StageFour f t y dt)

/-- Definitional unfolding of `erk4Step`. -/
theorem erk4Step_def :
    erk4Step (E := E) = fun f t y dt ↦
      y + (dt / 6) •
        (erk4StageOne f t y + 2 • erk4StageTwo f t y dt +
          2 • erk4StageThree f t y dt + erk4StageFour f t y dt) := by rfl

/-- Evaluation formula for `erk4Step`. -/
@[simp] theorem erk4Step_apply (f : ℝ → E → E) (t : ℝ) (y : E) (dt : ℝ) :
    erk4Step f t y dt =
      y + (dt / 6) •
        (erk4StageOne f t y + 2 • erk4StageTwo f t y dt +
          2 • erk4StageThree f t y dt + erk4StageFour f t y dt) := by rfl

/-- Autonomous ERK4 intermediate state stages $(Y_0, Y_1, Y_2, Y_3)$ matching `ButcherTableau`. -/
def erk4StateStages (g : E → E) (dt : ℝ) (y : E) : Fin 4 → E
  | ⟨0, _⟩ => y
  | ⟨1, _⟩ => y + (dt / 2) • g y
  | ⟨2, _⟩ => y + (dt / 2) • g (y + (dt / 2) • g y)
  | ⟨3, _⟩ => y + dt • g (y + (dt / 2) • g (y + (dt / 2) • g y))

/-- Definitional unfolding of `erk4StateStages`. -/
theorem erk4StateStages_def (g : E → E) (dt : ℝ) (y : E) :
    erk4StateStages g dt y = fun i ↦
      match i with
      | ⟨0, _⟩ => y
      | ⟨1, _⟩ => y + (dt / 2) • g y
      | ⟨2, _⟩ => y + (dt / 2) • g (y + (dt / 2) • g y)
      | ⟨3, _⟩ => y + dt • g (y + (dt / 2) • g (y + (dt / 2) • g y)) := by rfl

/-- Evaluation of `erk4StateStages` at stage `0`. -/
@[simp] theorem erk4StateStages_zero (g : E → E) (dt : ℝ) (y : E) :
    erk4StateStages g dt y 0 = y := by rfl
/-- Evaluation of `erk4StateStages` at stage `1`. -/
@[simp] theorem erk4StateStages_one (g : E → E) (dt : ℝ) (y : E) :
    erk4StateStages g dt y 1 = y + (dt / 2) • g y := by rfl
/-- Evaluation of `erk4StateStages` at stage `2`. -/
@[simp] theorem erk4StateStages_two (g : E → E) (dt : ℝ) (y : E) :
    erk4StateStages g dt y 2 = y + (dt / 2) • g (y + (dt / 2) • g y) := by rfl
/-- Evaluation of `erk4StateStages` at stage `3`. -/
@[simp] theorem erk4StateStages_three (g : E → E) (dt : ℝ) (y : E) :
    erk4StateStages g dt y 3 = y + dt • g (y + (dt / 2) • g (y + (dt / 2) • g y)) := by rfl

/-- For any autonomous vector field `g`, `erk4StateStages g dt y` is a stage solution of
`erk4Tableau`. -/
theorem erk4StateStages_isStageSolution (g : E → E) (dt : ℝ) (y : E) :
    erk4Tableau.IsStageSolution g dt y (erk4StateStages g dt y) := by
  rw [ButcherTableau.isStageSolution_iff_forall]; intro i; rw [Fin.sum_univ_four]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    erk4Tableau_matrix_of_le (le_refl _), erk4Tableau_matrix_of_le (by decide : (0 : Fin 4) ≤ 1),
    erk4Tableau_matrix_of_le (by decide : (0 : Fin 4) ≤ 2),
    erk4Tableau_matrix_of_le (by decide : (0 : Fin 4) ≤ 3),
    erk4Tableau_matrix_of_le (by decide : (1 : Fin 4) ≤ 2),
    erk4Tableau_matrix_of_le (by decide : (1 : Fin 4) ≤ 3),
    erk4Tableau_matrix_of_le (by decide : (2 : Fin 4) ≤ 3),
    erk4Tableau_matrix_one_zero, erk4Tableau_matrix_two_zero, erk4Tableau_matrix_two_one,
    erk4Tableau_matrix_three_zero, erk4Tableau_matrix_three_one, erk4Tableau_matrix_three_two,
    erk4StateStages_zero, erk4StateStages_one, erk4StateStages_two, erk4StateStages_three,
    zero_smul, add_zero, zero_add] <;> module

/-- On any autonomous right-hand side `fun _ u ↦ g u`, `erk4Step` coincides with the Butcher
tableau stage readout `erk4Tableau.stageOut`. -/
theorem erk4Step_autonomous_eq_stageOut (g : E → E) (t dt : ℝ) (y : E) :
    erk4Step (fun _ u ↦ g u) t y dt =
      erk4Tableau.stageOut g dt y (erk4StateStages g dt y) := by
  rw [erk4Step_apply, ButcherTableau.stageOut_apply, Fin.sum_univ_four]
  simp only [erk4StageOne_apply, erk4StageTwo_apply, erk4StageThree_apply, erk4StageFour_apply,
    erk4Tableau_weights_zero, erk4Tableau_weights_one, erk4Tableau_weights_two,
    erk4Tableau_weights_three, erk4StateStages_zero, erk4StateStages_one,
    erk4StateStages_two, erk4StateStages_three]
  module

/-- **Linear stability polynomial**: on $y' = \lambda y$ in any $\mathbb{R}$-module `E`, one ERK4
step multiplies $y$ by the 4th-order Taylor polynomial $1 + z + z^2/2 + z^3/6 + z^4/24$ with
$z = \Delta t \lambda$. -/
theorem erk4Step_linear_smul (lam t dt : ℝ) (y : E) :
    erk4Step (fun _ u ↦ lam • u) t y dt =
      (1 + (dt * lam) + (dt * lam) ^ 2 / 2 + (dt * lam) ^ 3 / 6 + (dt * lam) ^ 4 / 24) • y := by
  simp only [erk4Step_apply, erk4StageOne_apply, erk4StageTwo_apply, erk4StageThree_apply,
    erk4StageFour_apply, smul_add, smul_smul]
  module

/-- Scalar specialization of `erk4Step_linear_smul` to $y' = \lambda y$ on $\mathbb{R}$. -/
theorem erk4Step_linear_real (lam t dt y : ℝ) :
    erk4Step (fun _ u ↦ lam * u) t y dt =
      (1 + (dt * lam) + (dt * lam) ^ 2 / 2 + (dt * lam) ^ 3 / 6 + (dt * lam) ^ 4 / 24) * y := by
  simpa [smul_eq_mul] using erk4Step_linear_smul lam t dt y

end ERK4Step

section PolynomialExactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma deriv_poly_four (c₀ c₁ c₂ c₃ c₄ : E) (s : ℝ) :
    deriv (fun τ : ℝ ↦ c₀ + τ • c₁ + τ ^ 2 • c₂ + τ ^ 3 • c₃ + τ ^ 4 • c₄) s =
      c₁ + (2 * s) • c₂ + (3 * s ^ 2) • c₃ + (4 * s ^ 3) • c₄ := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ c₀ + τ • c₁) c₁ s :=
    ((hasDerivAt_const s c₀).add ((hasDerivAt_id s).smul_const c₁)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 • c₂) ((2 * s) • c₂) s :=
    ((hasDerivAt_pow 2 s).smul_const c₂).congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun τ : ℝ ↦ τ ^ 3 • c₃) ((3 * s ^ 2) • c₃) s :=
    ((hasDerivAt_pow 3 s).smul_const c₃).congr_deriv (by norm_num)
  have h4 : HasDerivAt (fun τ : ℝ ↦ τ ^ 4 • c₄) ((4 * s ^ 3) • c₄) s :=
    ((hasDerivAt_pow 4 s).smul_const c₄).congr_deriv (by norm_num)
  exact (((h1.add h2).add h3).add h4).deriv

/-- **Exact fourth-order polynomial integration**: for every degree-$\le 4$ polynomial trajectory
$y(s) = c_0 + s c_1 + s^2 c_2 + s^3 c_3 + s^4 c_4$ in a real normed space `E`, one ERK4 step of
size $\Delta t$ from $t$ reproduces $y(t + \Delta t)$ without truncation error. -/
theorem erk4Step_poly_four_exact (c₀ c₁ c₂ c₃ c₄ : E) (t dt : ℝ) :
    let y : ℝ → E := fun s ↦ c₀ + s • c₁ + s ^ 2 • c₂ + s ^ 3 • c₃ + s ^ 4 • c₄
    erk4Step (fun s _ ↦ deriv y s) t (y t) dt = y (t + dt) := by
  dsimp only
  simp only [erk4Step_apply, erk4StageOne_apply, erk4StageTwo_apply, erk4StageThree_apply,
    erk4StageFour_apply, deriv_poly_four]
  module

end PolynomialExactness

/-- Default Courant-Friedrichs-Lewy (CFL) safety factor $C_{\mathrm{CFL}} = 0.95$. -/
def defaultCFL : ℝ := 0.95
/-- Definitional value of `defaultCFL`. -/
theorem defaultCFL_def : defaultCFL = 0.95 := by rfl
/-- Strict positivity of `defaultCFL`. -/
theorem defaultCFL_pos : 0 < defaultCFL := by rw [defaultCFL_def]; norm_num
/-- `defaultCFL` lies strictly below `1`. -/
theorem defaultCFL_lt_one : defaultCFL < 1 := by rw [defaultCFL_def]; norm_num

/-- CFL time step size $\Delta t = C_{\mathrm{CFL}} \Delta x_{\min} u_{\max}^{-1}$. -/
def cflTimeStep (cCFL dxMin uMax : ℝ) : ℝ := cCFL * dxMin * uMax⁻¹
/-- Definitional unfolding of `cflTimeStep`. -/
theorem cflTimeStep_def : cflTimeStep = fun cCFL dxMin uMax ↦ cCFL * dxMin * uMax⁻¹ := by rfl
/-- Evaluation formula for `cflTimeStep`. -/
@[simp] theorem cflTimeStep_apply (cCFL dxMin uMax : ℝ) :
    cflTimeStep cCFL dxMin uMax = cCFL * dxMin * uMax⁻¹ := by rfl

/-- Positivity of `cflTimeStep` when $C_{\mathrm{CFL}} > 0$, $\Delta x_{\min} > 0$, and
$u_{\max} > 0$. -/
theorem cflTimeStep_pos {cCFL dxMin uMax : ℝ}
    (hc : 0 < cCFL) (hdx : 0 < dxMin) (hu : 0 < uMax) :
    0 < cflTimeStep cCFL dxMin uMax := by
  rw [cflTimeStep_apply]
  exact mul_pos (mul_pos hc hdx) (inv_pos.mpr hu)

/-- Monotonicity of `cflTimeStep` in the minimum mesh spacing $\Delta x_{\min}$. -/
theorem cflTimeStep_mono_dxMin {cCFL dx₁ dx₂ uMax : ℝ}
    (hc : 0 ≤ cCFL) (hu : 0 ≤ uMax) (hdx : dx₁ ≤ dx₂) :
    cflTimeStep cCFL dx₁ uMax ≤ cflTimeStep cCFL dx₂ uMax := by
  rw [cflTimeStep_apply, cflTimeStep_apply]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx hc) (inv_nonneg.mpr hu)

/-- Antitonicity of `cflTimeStep` in the maximum velocity $u_{\max} > 0$. -/
theorem cflTimeStep_anti_uMax {cCFL dxMin u₁ u₂ : ℝ}
    (hc : 0 ≤ cCFL) (hdx : 0 ≤ dxMin) (hu₁ : 0 < u₁) (hu : u₁ ≤ u₂) :
    cflTimeStep cCFL dxMin u₂ ≤ cflTimeStep cCFL dxMin u₁ := by
  rw [cflTimeStep_apply, cflTimeStep_apply]
  exact mul_le_mul_of_nonneg_left ((inv_anti₀ hu₁ hu)) (mul_nonneg hc hdx)

/-- Exact Courant number identity $u_{\max} \Delta t / \Delta x_{\min} = C_{\mathrm{CFL}}$. -/
theorem courantNumber_cflTimeStep (cCFL : ℝ) {dxMin uMax : ℝ} (hdx : dxMin ≠ 0) (hu : uMax ≠ 0) :
    uMax * cflTimeStep cCFL dxMin uMax / dxMin = cCFL := by
  rw [cflTimeStep_apply]; field_simp

/-! ### 2. Reference Triangle $\mathcal{R}$ & Modal-Nodal Vandermonde Filtering -/

/-- Reference triangle $\mathcal{R} = \{\boldsymbol{r} = (r, s) \in \mathbb{R}^2 \mid
r \ge -1,\; s \ge -1,\; r + s \le 0\}$. -/
def refTriangle : Set HorizPoint :=
  { r | -1 ≤ r 0 ∧ -1 ≤ r 1 ∧ r 0 + r 1 ≤ 0 }

/-- Definitional unfolding of `refTriangle`. -/
theorem refTriangle_def :
    refTriangle = { r : HorizPoint | -1 ≤ r 0 ∧ -1 ≤ r 1 ∧ r 0 + r 1 ≤ 0 } := by rfl

/-- Membership characterization for `refTriangle`. -/
@[simp] theorem mem_refTriangle_iff {r : HorizPoint} :
    r ∈ refTriangle ↔ -1 ≤ r 0 ∧ -1 ≤ r 1 ∧ r 0 + r 1 ≤ 0 := Iff.rfl

/-- Convexity of the reference triangle `refTriangle`. -/
theorem convex_refTriangle : Convex ℝ refTriangle := by
  rintro x ⟨hx0, hx1, hx01⟩ y ⟨hy0, hy1, hy01⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith

private lemma isClosed_refTriangle : IsClosed refTriangle := by
  have heq : refTriangle =
      { r : HorizPoint | -1 ≤ r 0 } ∩ { r : HorizPoint | -1 ≤ r 1 } ∩
        { r : HorizPoint | r 0 + r 1 ≤ 0 } := by
    ext r
    simp [mem_refTriangle_iff, and_assoc]
  rw [heq]
  have h0 : IsClosed { r : HorizPoint | -1 ≤ r 0 } :=
    isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : IsClosed { r : HorizPoint | -1 ≤ r 1 } :=
    isClosed_Ici.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have h01 : IsClosed { r : HorizPoint | r 0 + r 1 ≤ 0 } :=
    isClosed_Iic.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.add
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  exact (h0.inter h1).inter h01

private lemma isBounded_refTriangle : Bornology.IsBounded refTriangle := by
  refine (Metric.isBounded_closedBall (x := (0 : HorizPoint)) (r := 2)).subset fun r hr ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [mem_refTriangle_iff] at hr
  have hr0 : |r 0| ≤ 1 := abs_le.mpr ⟨hr.1, by linarith [hr.2.1, hr.2.2]⟩
  have hr1 : |r 1| ≤ 1 := abs_le.mpr ⟨hr.2.1, by linarith [hr.1, hr.2.2]⟩
  have h0sq : r 0 ^ 2 ≤ 1 := by nlinarith [sq_abs (r 0)]
  have h1sq : r 1 ^ 2 ≤ 1 := by nlinarith [sq_abs (r 1)]
  have hsq : ‖r‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linarith
  nlinarith [norm_nonneg r]

/-- Compactness of the reference triangle `refTriangle`. -/
theorem isCompact_refTriangle : IsCompact refTriangle :=
  Metric.isCompact_of_isClosed_isBounded isClosed_refTriangle isBounded_refTriangle

/-- Lower-left vertex $(-1, -1)$ of `refTriangle`. -/
def refTriangleVert0 : HorizPoint := !₂[-1, -1]
/-- Definitional unfolding of `refTriangleVert0`. -/
theorem refTriangleVert0_def : refTriangleVert0 = !₂[-1, -1] := by rfl
/-- Lower-right vertex $(1, -1)$ of `refTriangle`. -/
def refTriangleVert1 : HorizPoint := !₂[1, -1]
/-- Definitional unfolding of `refTriangleVert1`. -/
theorem refTriangleVert1_def : refTriangleVert1 = !₂[1, -1] := by rfl
/-- Upper-left vertex $(-1, 1)$ of `refTriangle`. -/
def refTriangleVert2 : HorizPoint := !₂[-1, 1]
/-- Definitional unfolding of `refTriangleVert2`. -/
theorem refTriangleVert2_def : refTriangleVert2 = !₂[-1, 1] := by rfl

/-- The vertex $(-1, -1)$ lies in `refTriangle`. -/
theorem refTriangleVert0_mem_refTriangle : refTriangleVert0 ∈ refTriangle := by
  rw [mem_refTriangle_iff, refTriangleVert0_def]; norm_num
/-- The vertex $(1, -1)$ lies in `refTriangle`. -/
theorem refTriangleVert1_mem_refTriangle : refTriangleVert1 ∈ refTriangle := by
  rw [mem_refTriangle_iff, refTriangleVert1_def]; norm_num
/-- The vertex $(-1, 1)$ lies in `refTriangle`. -/
theorem refTriangleVert2_mem_refTriangle : refTriangleVert2 ∈ refTriangle := by
  rw [mem_refTriangle_iff, refTriangleVert2_def]; norm_num
/-- Nonemptiness of `refTriangle`. -/
theorem refTriangle_nonempty : refTriangle.Nonempty :=
  ⟨refTriangleVert0, refTriangleVert0_mem_refTriangle⟩

/-- Planar triangular nodal count $n_p = (p + 1)(p + 2) / 2$ for polynomial degree $p$. -/
def triangularNodeCount (p : ℕ) : ℕ := (p + 1) * (p + 2) / 2
/-- Definitional unfolding of `triangularNodeCount`. -/
theorem triangularNodeCount_def : triangularNodeCount = fun p ↦ (p + 1) * (p + 2) / 2 := by rfl
/-- Evaluation formula for `triangularNodeCount`. -/
@[simp] theorem triangularNodeCount_apply (p : ℕ) :
    triangularNodeCount p = (p + 1) * (p + 2) / 2 := by rfl

/-- `triangularNodeCount p` equals the binomial dimension $\binom{p + 2}{2}$ of $\mathbb{P}^p$. -/
theorem triangularNodeCount_eq_choose (p : ℕ) : triangularNodeCount p = Nat.choose (p + 2) 2 := by
  rw [triangularNodeCount_apply, Nat.choose_two_right, show p + 2 - 1 = p + 1 by omega]
  ring_nf

/-- Modal-to-nodal reconstruction $g = \mathcal{V} \widehat{g}$. -/
def nodalOfModal {ι : Type*} [Fintype ι] (V : Matrix ι ι ℝ) (gHat : ι → ℝ) : ι → ℝ :=
  V.mulVec gHat
/-- Definitional unfolding of `nodalOfModal`. -/
theorem nodalOfModal_def {ι : Type*} [Fintype ι] (V : Matrix ι ι ℝ) :
    nodalOfModal V = fun gHat ↦ V.mulVec gHat := by rfl
/-- Evaluation formula for `nodalOfModal`. -/
@[simp] theorem nodalOfModal_apply {ι : Type*} [Fintype ι] (V : Matrix ι ι ℝ) (gHat : ι → ℝ) :
    nodalOfModal V gHat = V.mulVec gHat := by rfl

section ModalFilter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nodal-to-modal transform $\widehat{g} = \mathcal{V}^{-1} g$. -/
def modalOfNodal (V : Matrix ι ι ℝ) (g : ι → ℝ) : ι → ℝ := V⁻¹.mulVec g
/-- Definitional unfolding of `modalOfNodal`. -/
theorem modalOfNodal_def (V : Matrix ι ι ℝ) : modalOfNodal V = fun g ↦ V⁻¹.mulVec g := by rfl
/-- Evaluation formula for `modalOfNodal`. -/
@[simp] theorem modalOfNodal_apply (V : Matrix ι ι ℝ) (g : ι → ℝ) :
    modalOfNodal V g = V⁻¹.mulVec g := by rfl

/-- Element-wise nodal modal filter $g_{\mathrm{filtered}} = \mathcal{V} \mathcal{F}
\mathcal{V}^{-1} g$. -/
def nodalModalFilter (V F : Matrix ι ι ℝ) (g : ι → ℝ) : ι → ℝ :=
  V.mulVec (F.mulVec (V⁻¹.mulVec g))
/-- Definitional unfolding of `nodalModalFilter`. -/
theorem nodalModalFilter_def (V F : Matrix ι ι ℝ) :
    nodalModalFilter V F = fun g ↦ V.mulVec (F.mulVec (V⁻¹.mulVec g)) := by rfl
/-- Evaluation formula for `nodalModalFilter`. -/
@[simp] theorem nodalModalFilter_apply (V F : Matrix ι ι ℝ) (g : ι → ℝ) :
    nodalModalFilter V F g = V.mulVec (F.mulVec (V⁻¹.mulVec g)) := by rfl

/-- Matrix-product form `nodalModalFilter V F g = (V * F * V⁻¹).mulVec g`. -/
theorem nodalModalFilter_eq_mulVec (V F : Matrix ι ι ℝ) (g : ι → ℝ) :
    nodalModalFilter V F g = (V * F * V⁻¹).mulVec g := by
  rw [nodalModalFilter_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Modal-to-nodal reconstruction inverts nodal-to-modal projection when `IsUnit V.det`. -/
theorem nodalOfModal_modalOfNodal {V : Matrix ι ι ℝ} (hV : IsUnit V.det) (g : ι → ℝ) :
    nodalOfModal V (modalOfNodal V g) = g := by
  rw [nodalOfModal_apply, modalOfNodal_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv V hV, Matrix.one_mulVec]

/-- Nodal-to-modal projection inverts modal-to-nodal reconstruction when `IsUnit V.det`. -/
theorem modalOfNodal_nodalOfModal {V : Matrix ι ι ℝ} (hV : IsUnit V.det) (gHat : ι → ℝ) :
    modalOfNodal V (nodalOfModal V gHat) = gHat := by
  rw [modalOfNodal_apply, nodalOfModal_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul V hV, Matrix.one_mulVec]

/-- Identity filter `F = 1` preserves all nodal vectors when `IsUnit V.det`. -/
theorem nodalModalFilter_one {V : Matrix ι ι ℝ} (hV : IsUnit V.det) (g : ι → ℝ) :
    nodalModalFilter V 1 g = g := by
  rw [nodalModalFilter_apply, Matrix.one_mulVec]
  exact nodalOfModal_modalOfNodal hV g

/-- Multiplicative similarity `nodalModalFilter V (F₁ * F₂) = nodalModalFilter V F₁ ∘
nodalModalFilter V F₂` when `IsUnit V.det`. -/
theorem nodalModalFilter_mul {V : Matrix ι ι ℝ} (hV : IsUnit V.det)
    (F₁ F₂ : Matrix ι ι ℝ) (g : ι → ℝ) :
    nodalModalFilter V (F₁ * F₂) g = nodalModalFilter V F₁ (nodalModalFilter V F₂ g) := by
  rw [nodalModalFilter_apply, nodalModalFilter_apply, nodalModalFilter_apply,
    ← Matrix.mulVec_mulVec (V⁻¹.mulVec g) F₁ F₂]
  congr 1; congr 1
  exact (modalOfNodal_nodalOfModal hV _).symm

/-- **Low-mode invariance**: any modal coefficient vector `gHat` fixed by `F` yields an invariant
nodal vector `V.mulVec gHat` under `nodalModalFilter V F` when `IsUnit V.det`. -/
theorem nodalModalFilter_nodalOfModal_of_mulVec_eq {V F : Matrix ι ι ℝ} {gHat : ι → ℝ}
    (hV : IsUnit V.det) (hfix : F.mulVec gHat = gHat) :
    nodalModalFilter V F (V.mulVec gHat) = V.mulVec gHat := by
  rw [nodalModalFilter_apply]
  have hinv : V⁻¹.mulVec (V.mulVec gHat) = gHat := modalOfNodal_nodalOfModal hV gHat
  rw [hinv, hfix]

/-- Modal $\ell^2$-energy contraction for a diagonal filter with weights $\sigma_j \in [0, 1]$. -/
theorem sum_sq_diagonal_mulVec_le {σ : ι → ℝ} (hσ : ∀ j, 0 ≤ σ j ∧ σ j ≤ 1) (gHat : ι → ℝ) :
    ∑ j : ι, ((Matrix.diagonal σ).mulVec gHat j) ^ 2 ≤ ∑ j : ι, (gHat j) ^ 2 := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  obtain ⟨h0, h1⟩ := hσ j
  have hsq : σ j ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (gHat j)]

/-- Modal $\ell^2$-energy contraction of `nodalModalFilter V (Matrix.diagonal σ)` when
`IsUnit V.det` and $\sigma_j \in [0, 1]$. -/
theorem sum_sq_modalOfNodal_nodalModalFilter_le {V : Matrix ι ι ℝ} (hV : IsUnit V.det)
    {σ : ι → ℝ} (hσ : ∀ j, 0 ≤ σ j ∧ σ j ≤ 1) (g : ι → ℝ) :
    ∑ j : ι, (modalOfNodal V (nodalModalFilter V (Matrix.diagonal σ) g) j) ^ 2 ≤
      ∑ j : ι, (modalOfNodal V g j) ^ 2 := by
  have hmod :
      modalOfNodal V (nodalModalFilter V (Matrix.diagonal σ) g) =
        (Matrix.diagonal σ).mulVec (modalOfNodal V g) := by
    rw [nodalModalFilter_apply, modalOfNodal_apply]
    exact modalOfNodal_nodalOfModal hV _
  rw [hmod]
  exact sum_sq_diagonal_mulVec_le hσ (modalOfNodal V g)

end ModalFilter

/-- Three vertex interpolation nodes `(-1, -1), (1, -1), (-1, 1)` on `refTriangle` for $p = 1$
($n_1 = 3$). -/
def refTriangleP1Nodes : Fin 3 → HorizPoint
  | ⟨0, _⟩ => refTriangleVert0
  | ⟨1, _⟩ => refTriangleVert1
  | ⟨2, _⟩ => refTriangleVert2

/-- Definitional unfolding of `refTriangleP1Nodes`. -/
theorem refTriangleP1Nodes_def :
    refTriangleP1Nodes = fun i : Fin 3 ↦
      match i with
      | ⟨0, _⟩ => refTriangleVert0
      | ⟨1, _⟩ => refTriangleVert1
      | ⟨2, _⟩ => refTriangleVert2 := by rfl

/-- Every node of `refTriangleP1Nodes` belongs to `refTriangle`. -/
theorem refTriangleP1Nodes_mem_refTriangle (i : Fin 3) :
    refTriangleP1Nodes i ∈ refTriangle := by
  fin_cases i
  · exact refTriangleVert0_mem_refTriangle
  · exact refTriangleVert1_mem_refTriangle
  · exact refTriangleVert2_mem_refTriangle

/-- Linear modal basis $\{1, r, s\}$ on `refTriangle` for polynomial degree $p = 1$. -/
def refTriangleP1Modes : Fin 3 → HorizPoint → ℝ
  | ⟨0, _⟩ => fun _ ↦ 1
  | ⟨1, _⟩ => fun r ↦ r 0
  | ⟨2, _⟩ => fun r ↦ r 1

/-- Definitional unfolding of `refTriangleP1Modes`. -/
theorem refTriangleP1Modes_def :
    refTriangleP1Modes = fun j : Fin 3 ↦
      match j with
      | ⟨0, _⟩ => fun _ ↦ 1
      | ⟨1, _⟩ => fun r ↦ r 0
      | ⟨2, _⟩ => fun r ↦ r 1 := by rfl

/-- Conforming $3 \times 3$ Vandermonde matrix
$\mathcal{V}_{ij} = \widehat{\psi}_j(\boldsymbol{r}_i)$ for $p = 1$ on `refTriangle`. -/
def refTriangleP1Vandermonde : Matrix (Fin 3) (Fin 3) ℝ :=
  NumericalAnalysis.DiscontinuousGalerkin.vandermondeMatrix refTriangleP1Modes refTriangleP1Nodes

/-- Definitional unfolding of `refTriangleP1Vandermonde`. -/
theorem refTriangleP1Vandermonde_def :
    refTriangleP1Vandermonde =
      NumericalAnalysis.DiscontinuousGalerkin.vandermondeMatrix
        refTriangleP1Modes refTriangleP1Nodes := by rfl

/-- Determinant of `refTriangleP1Vandermonde` equals `4`. -/
theorem det_refTriangleP1Vandermonde : refTriangleP1Vandermonde.det = 4 := by
  rw [refTriangleP1Vandermonde_def, Matrix.det_fin_three]
  simp only [NumericalAnalysis.DiscontinuousGalerkin.vandermondeMatrix_apply,
    refTriangleP1Modes, refTriangleP1Nodes, refTriangleVert0_def, refTriangleVert1_def,
    refTriangleVert2_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `refTriangleP1Vandermonde` is invertible (`IsUnit refTriangleP1Vandermonde.det`). -/
theorem isUnit_det_refTriangleP1Vandermonde : IsUnit refTriangleP1Vandermonde.det := by
  rw [det_refTriangleP1Vandermonde]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Concrete $p = 1$ modal-nodal filtering witness on `refTriangle`: nodal vector `![-2, 0, 4]`
(representing $2 + r + 3 s$) recovers modal coefficients `![2, 1, 3]` and filters under
`diag(1, 1, 0)` to nodal vector `![1, 3, 1]` (representing $2 + r$). -/
theorem nodalModalFilter_refTriangleP1_cutoff_witness :
    modalOfNodal refTriangleP1Vandermonde ![-2, 0, 4] = ![2, 1, 3] ∧
      nodalModalFilter refTriangleP1Vandermonde (Matrix.diagonal ![1, 1, 0]) ![-2, 0, 4] =
        ![1, 3, 1] := by
  have hnodal : nodalOfModal refTriangleP1Vandermonde ![2, 1, 3] = ![-2, 0, 4] := by
    ext i
    rw [nodalOfModal_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;>
      simp only [refTriangleP1Vandermonde_def,
        NumericalAnalysis.DiscontinuousGalerkin.vandermondeMatrix_apply,
        refTriangleP1Modes, refTriangleP1Nodes, refTriangleVert0_def, refTriangleVert1_def,
        refTriangleVert2_def, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hmodal : modalOfNodal refTriangleP1Vandermonde ![-2, 0, 4] = ![2, 1, 3] := by
    rw [← hnodal]
    exact modalOfNodal_nodalOfModal isUnit_det_refTriangleP1Vandermonde ![2, 1, 3]
  refine ⟨hmodal, ?_⟩
  rw [nodalModalFilter_apply, ← modalOfNodal_apply, hmodal]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;>
    simp only [refTriangleP1Vandermonde_def,
      NumericalAnalysis.DiscontinuousGalerkin.vandermondeMatrix_apply,
      refTriangleP1Modes, refTriangleP1Nodes, refTriangleVert0_def, refTriangleVert1_def,
      refTriangleVert2_def, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    norm_num

/-! ### 3. Wave Initialization, Relaxation Zones, and Computational Workflow -/

/-- Wave steepness $\varepsilon = H / L$ defined by wave height $H$ and wavelength $L$. -/
def waveSteepness (H L : ℝ) : ℝ := H / L
/-- Definitional unfolding of `waveSteepness`. -/
theorem waveSteepness_def : waveSteepness = fun H L ↦ H / L := by rfl
/-- Evaluation formula for `waveSteepness`. -/
@[simp] theorem waveSteepness_apply (H L : ℝ) : waveSteepness H L = H / L := by rfl

/-- Relative wave steepness $\varepsilon / \varepsilon_{\max}$ relative to breaking steepness
$\varepsilon_{\max}$. -/
def relativeSteepness (eps epsMax : ℝ) : ℝ := eps / epsMax
/-- Definitional unfolding of `relativeSteepness`. -/
theorem relativeSteepness_def : relativeSteepness = fun eps epsMax ↦ eps / epsMax := by rfl
/-- Evaluation formula for `relativeSteepness`. -/
@[simp] theorem relativeSteepness_apply (eps epsMax : ℝ) :
    relativeSteepness eps epsMax = eps / epsMax := by rfl

/-- Relaxation zone convex-blending formula $(1 - C_r) f + C_r f_{\mathrm{true}}$. -/
def relaxationBlend (Cr f fTrue : ℝ) : ℝ := (1 - Cr) * f + Cr * fTrue
/-- Definitional unfolding of `relaxationBlend`. -/
theorem relaxationBlend_def :
    relaxationBlend = fun Cr f fTrue ↦ (1 - Cr) * f + Cr * fTrue := by rfl
/-- Evaluation formula for `relaxationBlend`. -/
@[simp] theorem relaxationBlend_apply (Cr f fTrue : ℝ) :
    relaxationBlend Cr f fTrue = (1 - Cr) * f + Cr * fTrue := by rfl

/-- Linear five-period wave generation ramp $\min(1, \max(0, t / (5 T)))$ activating the
generation zone from $0\%$ to $100\%$ over five wave periods $5 T$. -/
def generationRamp (T t : ℝ) : ℝ := min 1 (max 0 (t / (5 * T)))
/-- Definitional unfolding of `generationRamp`. -/
theorem generationRamp_def : generationRamp = fun T t ↦ min 1 (max 0 (t / (5 * T))) := by rfl
/-- Evaluation formula for `generationRamp`. -/
@[simp] theorem generationRamp_apply (T t : ℝ) :
    generationRamp T t = min 1 (max 0 (t / (5 * T))) := by rfl

/-- Pointwise relaxation zone post-processing operator on scalar fields. -/
def applyRelaxationZone {X : Type*} (Cr f fTrue : X → ℝ) (x : X) : ℝ :=
  relaxationBlend (Cr x) (f x) (fTrue x)
/-- Definitional unfolding of `applyRelaxationZone`. -/
theorem applyRelaxationZone_def {X : Type*} (Cr f fTrue : X → ℝ) :
    applyRelaxationZone Cr f fTrue = fun x ↦ relaxationBlend (Cr x) (f x) (fTrue x) := by rfl
/-- Evaluation formula for `applyRelaxationZone`. -/
@[simp] theorem applyRelaxationZone_apply {X : Type*} (Cr f fTrue : X → ℝ) (x : X) :
    applyRelaxationZone Cr f fTrue x = relaxationBlend (Cr x) (f x) (fTrue x) := by rfl

/-- Target-zone invariance: when $C_r = 0$, `relaxationBlend` leaves $f$ unchanged. -/
theorem relaxationBlend_zero (f fTrue : ℝ) : relaxationBlend 0 f fTrue = f := by
  rw [relaxationBlend_apply]; ring

/-- Full generation/absorption enforcement: when $C_r = 1$, `relaxationBlend` sets the field to
$f_{\mathrm{true}}$. -/
theorem relaxationBlend_one (f fTrue : ℝ) : relaxationBlend 1 f fTrue = fTrue := by
  rw [relaxationBlend_apply]; ring

/-- Convex-hull bounds: for $C_r \in [0, 1]$ and $f, f_{\mathrm{true}} \in [a, b]$, the blended
value lies in $[a, b]$. -/
theorem relaxationBlend_mem_Icc {Cr f fTrue a b : ℝ}
    (hCr : Cr ∈ Set.Icc 0 1) (hf : f ∈ Set.Icc a b) (hfTrue : fTrue ∈ Set.Icc a b) :
    relaxationBlend Cr f fTrue ∈ Set.Icc a b := by
  rw [relaxationBlend_apply]
  obtain ⟨hCr0, hCr1⟩ := hCr
  have h1Cr : 0 ≤ 1 - Cr := sub_nonneg.mpr hCr1
  refine ⟨?_, ?_⟩ <;> nlinarith [hf.1, hf.2, hfTrue.1, hfTrue.2]

/-- Exact error identity $|(1 - C_r) f + C_r f_{\mathrm{true}} - f_{\mathrm{true}}| =
(1 - C_r) |f - f_{\mathrm{true}}|$ for $C_r \le 1$. -/
theorem abs_relaxationBlend_sub_eq {Cr f fTrue : ℝ} (hCr : Cr ≤ 1) :
    |relaxationBlend Cr f fTrue - fTrue| = (1 - Cr) * |f - fTrue| := by
  have hdiff : relaxationBlend Cr f fTrue - fTrue = (1 - Cr) * (f - fTrue) := by
    rw [relaxationBlend_apply]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hCr)]

/-- Error contraction toward $f_{\mathrm{true}}$ for $C_r \in [0, 1]$. -/
theorem abs_relaxationBlend_sub_le {Cr f fTrue : ℝ} (hCr : Cr ∈ Set.Icc 0 1) :
    |relaxationBlend Cr f fTrue - fTrue| ≤ |f - fTrue| := by
  rw [abs_relaxationBlend_sub_eq hCr.2]
  nlinarith [hCr.1, abs_nonneg (f - fTrue)]

/-- At $t = 0$, the five-period generation ramp vanishes for every period $T$. -/
theorem generationRamp_zero (T : ℝ) : generationRamp T 0 = 0 := by
  simp [generationRamp_apply]

/-- For non-positive times $t \le 0$ and $0 < T$, `generationRamp T t = 0`. -/
theorem generationRamp_of_nonpos {T t : ℝ} (hT : 0 < T) (ht : t ≤ 0) :
    generationRamp T t = 0 := by
  rw [generationRamp_apply]
  have hdiv : t / (5 * T) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht (by positivity)
  rw [max_eq_left hdiv]
  norm_num

/-- After five wave periods ($5 T \le t$, $0 < T$), `generationRamp T t = 1`. -/
theorem generationRamp_of_five_mul_le {T t : ℝ} (hT : 0 < T) (ht : 5 * T ≤ t) :
    generationRamp T t = 1 := by
  rw [generationRamp_apply]
  have hge : 1 ≤ t / (5 * T) := (one_le_div (by positivity)).mpr ht
  rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]

/-- The generation ramp always takes values in $[0, 1]$. -/
theorem generationRamp_mem_Icc (T t : ℝ) : generationRamp T t ∈ Set.Icc 0 1 := by
  rw [generationRamp_apply]
  refine ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

/-- Monotonicity of `generationRamp` in simulation time $t$ for $0 < T$. -/
theorem generationRamp_mono {T t₁ t₂ : ℝ} (hT : 0 < T) (ht : t₁ ≤ t₂) :
    generationRamp T t₁ ≤ generationRamp T t₂ := by
  rw [generationRamp_apply, generationRamp_apply]
  exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right ht (by positivity)))

/-- Absence of impulsive forcing at $t = 0$: ramped relaxation evaluates to $f$. -/
theorem rampedRelaxation_zero_time (T f fTrue : ℝ) :
    relaxationBlend (generationRamp T 0) f fTrue = f := by
  rw [generationRamp_zero, relaxationBlend_zero]

/-- Full wave generation activation for $t \ge 5 T$ ($0 < T$): ramped relaxation evaluates to
$f_{\mathrm{true}}$. -/
theorem rampedRelaxation_after_five_periods {T t : ℝ} (hT : 0 < T) (ht : 5 * T ≤ t)
    (f fTrue : ℝ) :
    relaxationBlend (generationRamp T t) f fTrue = fTrue := by
  rw [generationRamp_of_five_mul_le hT ht, relaxationBlend_one]

/-- Semi-discrete Zakharov free-surface state tendency $(\partial_t \eta, \partial_t \phi_\eta)$
evaluated from $(\eta, \phi_\eta)$ and the vertical free-surface velocity $w_\eta$. -/
def zakharovStateTendency (g : ℝ)
    (state : (HorizPoint → ℝ) × (HorizPoint → ℝ)) (wη : HorizPoint → ℝ) :
    (HorizPoint → ℝ) × (HorizPoint → ℝ) :=
  (fun x ↦ zakharovKinematicRHS (horizGrad state.1 x) (horizGrad state.2 x) (wη x),
   fun x ↦ zakharovDynamicRHS g (state.1 x) (horizGrad state.1 x) (horizGrad state.2 x) (wη x))

/-- Definitional unfolding of `zakharovStateTendency`. -/
theorem zakharovStateTendency_def (g : ℝ) :
    zakharovStateTendency g = fun state wη ↦
      (fun x ↦ zakharovKinematicRHS (horizGrad state.1 x) (horizGrad state.2 x) (wη x),
       fun x ↦
         zakharovDynamicRHS g (state.1 x) (horizGrad state.1 x) (horizGrad state.2 x) (wη x)) :=
  by rfl

/-- Evaluation formula for `zakharovStateTendency`. -/
@[simp] theorem zakharovStateTendency_apply (g : ℝ)
    (state : (HorizPoint → ℝ) × (HorizPoint → ℝ)) (wη : HorizPoint → ℝ) :
    zakharovStateTendency g state wη =
      (fun x ↦ zakharovKinematicRHS (horizGrad state.1 x) (horizGrad state.2 x) (wη x),
       fun x ↦
         zakharovDynamicRHS g (state.1 x) (horizGrad state.1 x) (horizGrad state.2 x) (wη x)) :=
  by rfl

/-- The trivial quiescent water state $(\eta, \phi_\eta, w_\eta) = (0, 0, 0)$ is an exact
equilibrium of `zakharovStateTendency`. -/
theorem zakharovStateTendency_zero (g : ℝ) :
    zakharovStateTendency g (0, 0) 0 = (0, 0) := by
  have hgrad0 : horizGrad (0 : HorizPoint → ℝ) = 0 := by
    ext x i
    fin_cases i
    · change partialHorizX (fun _ ↦ (0 : ℝ)) x = 0
      rw [partialHorizX_of_hasFDerivAt (hasFDerivAt_const (0 : ℝ) x)]; simp
    · change partialHorizY (fun _ ↦ (0 : ℝ)) x = 0
      rw [partialHorizY_of_hasFDerivAt (hasFDerivAt_const (0 : ℝ) x)]; simp
  ext x <;> simp [zakharovStateTendency_apply, hgrad0]

/-- Semi-discrete FNPF stage tendency operator (Steps 4.1–4.6): given the extruded-mesh
vertical velocity solver `vertVelSolver` (incorporating mesh update `verticalMeshUpdate`,
Dirichlet-Laplace solve, and gradient recovery), surface extraction `extractSurfaceField p Nz`,
and nodal-to-field interpolation `interpSurf`, evaluates the Zakharov free-surface tendencies. -/
def fnpfWorkflowStage {SurfIdx : Type*} (g : ℝ) (p Nz : ℕ)
    (vertVelSolver :
      (HorizPoint → ℝ) × (HorizPoint → ℝ) → ExtrudedNodeIndex SurfIdx p Nz → ℝ)
    (interpSurf : (SurfIdx → ℝ) → HorizPoint → ℝ)
    (_τ : ℝ) (state : (HorizPoint → ℝ) × (HorizPoint → ℝ)) :
    (HorizPoint → ℝ) × (HorizPoint → ℝ) :=
  zakharovStateTendency g state
    (interpSurf (extractSurfaceField p Nz (vertVelSolver state)))

/-- Definitional unfolding of `fnpfWorkflowStage`. -/
theorem fnpfWorkflowStage_def {SurfIdx : Type*} (g : ℝ) (p Nz : ℕ)
    (vertVelSolver :
      (HorizPoint → ℝ) × (HorizPoint → ℝ) → ExtrudedNodeIndex SurfIdx p Nz → ℝ)
    (interpSurf : (SurfIdx → ℝ) → HorizPoint → ℝ) :
    fnpfWorkflowStage g p Nz vertVelSolver interpSurf = fun _τ state ↦
      zakharovStateTendency g state
        (interpSurf (extractSurfaceField p Nz (vertVelSolver state))) := by rfl

/-- Evaluation formula for `fnpfWorkflowStage`. -/
@[simp] theorem fnpfWorkflowStage_apply {SurfIdx : Type*} (g : ℝ) (p Nz : ℕ)
    (vertVelSolver :
      (HorizPoint → ℝ) × (HorizPoint → ℝ) → ExtrudedNodeIndex SurfIdx p Nz → ℝ)
    (interpSurf : (SurfIdx → ℝ) → HorizPoint → ℝ)
    (τ : ℝ) (state : (HorizPoint → ℝ) × (HorizPoint → ℝ)) :
    fnpfWorkflowStage g p Nz vertVelSolver interpSurf τ state =
      zakharovStateTendency g state
        (interpSurf (extractSurfaceField p Nz (vertVelSolver state))) := by rfl

/-- Complete semi-discrete FNPF time step (Step 3 + Steps 4.1–4.7): advances $(\eta, \phi_\eta)$
over $[t, t + \Delta t]$ via ERK4, applies generation/absorption relaxation zone blending
against $(\eta_{\mathrm{true}}, \phi_{\eta,\mathrm{true}})$, and applies element-wise nodal
modal filtering `nodalModalFilter V F` on each free-surface element. -/
def fnpfWorkflowStep {SurfIdx ElemIdx NodeIdx : Type*}
    [Fintype NodeIdx] [DecidableEq NodeIdx]
    (g : ℝ) (p Nz : ℕ)
    (vertVelSolver :
      (HorizPoint → ℝ) × (HorizPoint → ℝ) → ExtrudedNodeIndex SurfIdx p Nz → ℝ)
    (interpSurf : (SurfIdx → ℝ) → HorizPoint → ℝ)
    (elemNode : ElemIdx → NodeIdx → HorizPoint)
    (Cr : HorizPoint → ℝ)
    (ηTrue φηTrue : ℝ → HorizPoint → ℝ)
    (V F : Matrix NodeIdx NodeIdx ℝ)
    (t dt : ℝ)
    (state : (HorizPoint → ℝ) × (HorizPoint → ℝ)) :
    ((HorizPoint → ℝ) × (HorizPoint → ℝ)) ×
      ((ElemIdx → NodeIdx → ℝ) × (ElemIdx → NodeIdx → ℝ)) :=
  let advanced := erk4Step (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t state dt
  let ηRelaxed := applyRelaxationZone Cr advanced.1 (ηTrue (t + dt))
  let φηRelaxed := applyRelaxationZone Cr advanced.2 (φηTrue (t + dt))
  let ηFiltered : ElemIdx → NodeIdx → ℝ :=
    fun e ↦ nodalModalFilter V F (fun i ↦ ηRelaxed (elemNode e i))
  let φηFiltered : ElemIdx → NodeIdx → ℝ :=
    fun e ↦ nodalModalFilter V F (fun i ↦ φηRelaxed (elemNode e i))
  ((ηRelaxed, φηRelaxed), (ηFiltered, φηFiltered))

/-- Definitional unfolding of `fnpfWorkflowStep`. -/
theorem fnpfWorkflowStep_def {SurfIdx ElemIdx NodeIdx : Type*}
    [Fintype NodeIdx] [DecidableEq NodeIdx]
    (g : ℝ) (p Nz : ℕ)
    (vertVelSolver :
      (HorizPoint → ℝ) × (HorizPoint → ℝ) → ExtrudedNodeIndex SurfIdx p Nz → ℝ)
    (interpSurf : (SurfIdx → ℝ) → HorizPoint → ℝ)
    (elemNode : ElemIdx → NodeIdx → HorizPoint)
    (Cr : HorizPoint → ℝ)
    (ηTrue φηTrue : ℝ → HorizPoint → ℝ)
    (V F : Matrix NodeIdx NodeIdx ℝ)
    (t dt : ℝ)
    (state : (HorizPoint → ℝ) × (HorizPoint → ℝ)) :
    fnpfWorkflowStep g p Nz vertVelSolver interpSurf elemNode Cr ηTrue φηTrue V F t dt state =
      (let advanced := erk4Step (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t state dt
       let ηRelaxed := applyRelaxationZone Cr advanced.1 (ηTrue (t + dt))
       let φηRelaxed := applyRelaxationZone Cr advanced.2 (φηTrue (t + dt))
       let ηFiltered : ElemIdx → NodeIdx → ℝ :=
         fun e ↦ nodalModalFilter V F (fun i ↦ ηRelaxed (elemNode e i))
       let φηFiltered : ElemIdx → NodeIdx → ℝ :=
         fun e ↦ nodalModalFilter V F (fun i ↦ φηRelaxed (elemNode e i))
       ((ηRelaxed, φηRelaxed), (ηFiltered, φηFiltered))) := by rfl

/-- **Preservation of the trivial quiescent equilibrium**: starting from
$(\eta, \phi_\eta) = (0, 0)$ with zero quiescent vertical velocity (`vertVelSolver (0, 0) = 0`,
`interpSurf 0 = 0`) and zero reference fields $(\eta_{\mathrm{true}}, \phi_{\eta,\mathrm{true}})
= (0, 0)$, one full FNPF workflow step preserves both the continuous fields and the element-wise
filtered nodal vectors at identically zero. -/
theorem fnpfWorkflowStep_quiescent_invariant {SurfIdx ElemIdx NodeIdx : Type*}
    [Fintype NodeIdx] [DecidableEq NodeIdx]
    (g : ℝ) (p Nz : ℕ)
    (vertVelSolver :
      (HorizPoint → ℝ) × (HorizPoint → ℝ) → ExtrudedNodeIndex SurfIdx p Nz → ℝ)
    (interpSurf : (SurfIdx → ℝ) → HorizPoint → ℝ)
    (elemNode : ElemIdx → NodeIdx → HorizPoint)
    (Cr : HorizPoint → ℝ)
    (V F : Matrix NodeIdx NodeIdx ℝ)
    (hvel : vertVelSolver (0, 0) = 0)
    (hinterp : interpSurf 0 = 0)
    (t dt : ℝ) :
    fnpfWorkflowStep g p Nz vertVelSolver interpSurf elemNode Cr
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) V F t dt (0, 0) =
      ((0, 0), (0, 0)) := by
  have hstage : ∀ τ : ℝ, fnpfWorkflowStage g p Nz vertVelSolver interpSurf τ (0, 0) = (0, 0) :=
    fun τ ↦ by
      rw [fnpfWorkflowStage_apply, hvel, map_zero, hinterp, zakharovStateTendency_zero]
  have hk1 : erk4StageOne (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t (0, 0) = (0, 0) :=
    hstage t
  have hk2 : erk4StageTwo (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t (0, 0) dt =
      (0, 0) := by
    rw [erk4StageTwo_apply, hk1]
    simp only [Prod.mk_zero_zero, smul_zero, add_zero]
    exact hstage _
  have hk3 : erk4StageThree (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t (0, 0) dt =
      (0, 0) := by
    rw [erk4StageThree_apply, hk2]
    simp only [Prod.mk_zero_zero, smul_zero, add_zero]
    exact hstage _
  have hk4 : erk4StageFour (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t (0, 0) dt =
      (0, 0) := by
    rw [erk4StageFour_apply, hk3]
    simp only [Prod.mk_zero_zero, smul_zero, add_zero]
    exact hstage _
  have herk : erk4Step (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t (0, 0) dt = (0, 0) :=
    by rw [erk4Step_apply, hk1, hk2, hk3, hk4]; simp
  rw [fnpfWorkflowStep_def]
  dsimp only
  rw [herk]
  have hrel : applyRelaxationZone Cr (0, 0).1 (fun _ ↦ 0) = 0 := by
    ext x
    simp [applyRelaxationZone_apply, relaxationBlend_apply]
  rw [hrel]
  have hzero : (fun _ : NodeIdx ↦ (0 : ℝ)) = 0 := rfl
  ext e i <;> simp only [nodalModalFilter_apply, hzero, Matrix.mulVec_zero, Pi.zero_apply]

/-- **Target-zone exactness**: at every point $x$ in the target zone where $C_r(x) = 0$, the
post-processed fields of `fnpfWorkflowStep` coincide identically with the raw ERK4-advanced
fields; and when $F = 1$ with `IsUnit V.det` on an element $e$ whose nodes lie in the target
zone, the filtered nodal vectors equal the raw ERK4-advanced nodal values. -/
theorem fnpfWorkflowStep_targetZone_exact {SurfIdx ElemIdx NodeIdx : Type*}
    [Fintype NodeIdx] [DecidableEq NodeIdx]
    (g : ℝ) (p Nz : ℕ)
    (vertVelSolver :
      (HorizPoint → ℝ) × (HorizPoint → ℝ) → ExtrudedNodeIndex SurfIdx p Nz → ℝ)
    (interpSurf : (SurfIdx → ℝ) → HorizPoint → ℝ)
    (elemNode : ElemIdx → NodeIdx → HorizPoint)
    (Cr : HorizPoint → ℝ)
    (ηTrue φηTrue : ℝ → HorizPoint → ℝ)
    (V : Matrix NodeIdx NodeIdx ℝ)
    (hV : IsUnit V.det)
    (t dt : ℝ)
    (state : (HorizPoint → ℝ) × (HorizPoint → ℝ)) :
    let res :=
      fnpfWorkflowStep g p Nz vertVelSolver interpSurf elemNode Cr ηTrue φηTrue V 1 t dt state
    let adv := erk4Step (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t state dt
    (∀ x : HorizPoint, Cr x = 0 → res.1.1 x = adv.1 x ∧ res.1.2 x = adv.2 x) ∧
      (∀ e : ElemIdx, (∀ i : NodeIdx, Cr (elemNode e i) = 0) →
        res.2.1 e = (fun i ↦ adv.1 (elemNode e i)) ∧
          res.2.2 e = (fun i ↦ adv.2 (elemNode e i))) := by
  dsimp only
  rw [fnpfWorkflowStep_def]
  dsimp only
  refine ⟨fun x hx ↦ ?_, fun e he ↦ ?_⟩
  · simp [applyRelaxationZone_apply, hx]
  · have h1 :
        (fun i : NodeIdx ↦
            applyRelaxationZone Cr
              (erk4Step (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t state dt).1
              (ηTrue (t + dt)) (elemNode e i)) =
          fun i ↦
            (erk4Step (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t state dt).1
              (elemNode e i) := by
      ext i
      simp [applyRelaxationZone_apply, he i]
    have h2 :
        (fun i : NodeIdx ↦
            applyRelaxationZone Cr
              (erk4Step (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t state dt).2
              (φηTrue (t + dt)) (elemNode e i)) =
          fun i ↦
            (erk4Step (fnpfWorkflowStage g p Nz vertVelSolver interpSurf) t state dt).2
              (elemNode e i) := by
      ext i
      simp [applyRelaxationZone_apply, he i]
    rw [h1, h2]
    exact ⟨nodalModalFilter_one hV _, nodalModalFilter_one hV _⟩

end Papers.arxiv_2506_09435
