module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linwan Feng, David Shirokoff, Wooyoung
   Choi, "Preconditioning and Linearly Implicit Time Integration for the Serre-Green-Naghdi
   Equations", arXiv:2506.16045v1, https://arxiv.org/abs/2506.16045v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import TauCeti.Topology.Instances.Matrix

/-!
# Explicit and Linearly Implicit Time-Stepping Schemes for Index-1 DAEs and SGN

This module formalizes the explicit Runge-Kutta, explicit Adams-Bashforth multistep, and linearly
implicit (ImEx-type) multistep time discretizations for index-1 differential-algebraic equations
and the constraint formulation of the Serre-Green-Naghdi equations in `arXiv:2506.16045v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_16045.rk4Tableau`, `Papers.arxiv_2506_16045.IsButcherOrderFour`,
  `Papers.arxiv_2506_16045.rk4Tableau_isButcherOrderFour`,
  `Papers.arxiv_2506_16045.rk4_polynomial_exactness`,
  `Papers.arxiv_2506_16045.IsERKDAEStageSolution`, `Papers.arxiv_2506_16045.IsSGNERK4Step`:
  classical 4-stage explicit Runge-Kutta tableau, 4th-order Butcher rooted-tree identities,
  exact integration of degree-at-most-4 polynomial trajectories, and unique stage solvability for
  index-1 DAEs and the Serre-Green-Naghdi constraint system.
* `Papers.arxiv_2506_16045.ab2Method`, `Papers.arxiv_2506_16045.ab3Method`,
  `Papers.arxiv_2506_16045.ab4Method`, `Papers.arxiv_2506_16045.IsExplicitMultistepDAEStep`,
  `Papers.arxiv_2506_16045.IsSGNExplicitMultistepStep`: explicit 2-, 3-, and 4-step
  Adams-Bashforth methods, exact consistency orders and leading error constants, Dahlquist root
  condition and zero-stability proofs, and explicit multistep DAE discretizations.
* `Papers.arxiv_2506_16045.ImExMultistepCoeffs`, `Papers.arxiv_2506_16045.sbdf1Coeffs`,
  `Papers.arxiv_2506_16045.sbdf2Coeffs`, `Papers.arxiv_2506_16045.sbdf3Coeffs`,
  `Papers.arxiv_2506_16045.IsImExDAEConstraintStep`, `Papers.arxiv_2506_16045.IsSGNImExStep`,
  `Papers.arxiv_2506_16045.IsSingularImExConstraintStep`,
  `Papers.arxiv_2506_16045.singularImEx_step_tendsto_zero`,
  `Papers.arxiv_2506_16045.IsImExConsistentOfOrder`: linearly implicit operator-splitting DAE
  step, unique single-linear-solve solvability, singular-perturbation `ε → 0` convergence, and
  exact ImEx consistency orders 1, 2, and 3 for SBDF1, SBDF2, and SBDF3.
* `Papers.arxiv_2506_16045.coeffPolyA`, `Papers.arxiv_2506_16045.coeffPolyB`,
  `Papers.arxiv_2506_16045.coeffPolyC`, `Papers.arxiv_2506_16045.charPolyDAE`,
  `Papers.arxiv_2506_16045.zeroStabilityRegion`,
  `Papers.arxiv_2506_16045.IsMatrixGenEigenpair`,
  `Papers.arxiv_2506_16045.IsZeroStabilityTrajectory`,
  `Papers.arxiv_2506_16045.IsLiteralZeroS2Trajectory`: generating polynomials, Dahlquist root
  condition for SBDF1/2/3, DAE characteristic polynomial, zero-stability region, generalized
  matrix eigenpairs, and zero-stability recurrence predicates.

## Source correspondence

* Section 5, Equations `(5.1)`–`(5.2)` (`Eq:DAE_DSWE`, `Eq:DAE`): `IsERKDAEStageSolution`,
  `IsExplicitMultistepDAEStep`, `IsImExDAEStep`, `IsSGNERK4Step`, `IsSGNExplicitMultistepStep`,
  `IsSGNImExStep`.
* Section 5.1, Equation `(5.3)` (`Eq:ERK`) and Remark 7 (`Rmk:OrderReduction`): `rk4Tableau`,
  `IsButcherOrderFour`, `rk4Tableau_isButcherOrderFour`, `rk4_polynomial_exactness`,
  `rk4_linear_operator_step`, `existsUnique_erk_dae_stages`, `existsUnique_rk4_sgn_step`.
* Section 5.2, Equations `(5.4)`–`(5.5)` (`Eq:LMM_DAE`, `Eq:AB`) and Table 1 (`Table:LMMCoeffs`):
  `ab2Method`, `ab3Method`, `ab4Method`, `isConsistentOfOrder_ab2`, `isConsistentOfOrder_ab3`,
  `isConsistentOfOrder_ab4`, `isZeroStable_ab2`, `isZeroStable_ab3`, `isZeroStable_ab4`.
* Section 5.3, Equations `(5.6)`–`(5.7)` (`Eq:SplitDAE1`–`Eq:MM`), Table 1, and Remark 8
  (`Rmk:SngLimit`, `Eq:SingularSys`): `ImExMultistepCoeffs`, `sbdf1Coeffs`, `sbdf2Coeffs`,
  `sbdf3Coeffs`, `IsImExDAEConstraintStep`, `isImExDAEConstraintStep_const_iff`,
  `existsUnique_imexDAE_constraint_step`, `IsSingularImExConstraintStep`,
  `singularImEx_step_tendsto_zero`, `IsImExConsistentOfOrder`, `isImExConsistentOfOrder_sbdf1`,
  `isImExConsistentOfOrder_sbdf2`, `isImExConsistentOfOrder_sbdf3`.
* Section 5.4, Equations `(5.9)`–`(5.14)` (`Eq:ZeroStability`–`Eq:CharEq`): `coeffPolyA`,
  `coeffPolyB`, `coeffPolyC`, `coeffPolyA_sbdf1_eq_bdfUnnormRho`,
  `coeffPolyA_sbdf2_eq_bdfUnnormRho`, `coeffPolyA_sbdf3_eq_bdfUnnormRho`,
  `satisfiesDahlquistRootCondition_coeffPolyA_sbdf1`,
  `satisfiesDahlquistRootCondition_coeffPolyA_sbdf2`,
  `satisfiesDahlquistRootCondition_coeffPolyA_sbdf3`, `charPolyDAE`, `zeroStabilityRegion`,
  `IsMatrixGenEigenpair`, `IsHomogeneousZeroS3Trajectory`, `IsZeroStabilityTrajectory`,
  `IsLiteralZeroS2Trajectory`.

## Formalization Notes

In `arXiv:2506.16045v1`, Section 5.4, Equations `(5.9b)` (`Eq:ZeroS2`) and `(5.11)` (`Eq:ZeroS3`),
the lower summation limit of the explicit extrapolation sum is printed as `j = 1` rather than
`j = 0` (compare Equation `(5.6)` `Eq:IMEX_DAE` and Equation `(5.10)` `Eq:PolynomialCoeff`, which
both start at `j = 0`). `IsZeroStabilityTrajectory` and `IsHomogeneousZeroS3Trajectory` use the
repaired `j = 0` lower summation index, while `IsLiteralZeroS2Trajectory` records the literal
`j = 1` lower summation index for the counterexample proved in `ZeroStability.lean`.
-/

public section

namespace Papers.arxiv_2506_16045

open Polynomial
open scoped Matrix

private theorem fst_finset_sum {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset ι) (f : ι → A × B) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (AddMonoidHom.fst A B) f s

private theorem snd_finset_sum {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset ι) (f : ι → A × B) : (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 :=
  map_sum (AddMonoidHom.snd A B) f s

/-! ## Section 1: Explicit RK4 Tableau, Butcher Trees, and Index-1 DAE Discretization -/

/-- Classical 4-stage explicit Runge-Kutta Butcher tableau (`RK4`). -/
noncomputable def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of ![![0, 0, 0, 0], ![1 / 2, 0, 0, 0], ![0, 1 / 2, 0, 0], ![0, 0, 1, 0]]
  weights := ![1 / 6, 1 / 3, 1 / 3, 1 / 6]
  nodes := ![0, 1 / 2, 1 / 2, 1]

theorem rk4Tableau_def :
    rk4Tableau =
      ⟨Matrix.of ![![0, 0, 0, 0], ![1 / 2, 0, 0, 0], ![0, 1 / 2, 0, 0], ![0, 0, 1, 0]],
        ![1 / 6, 1 / 3, 1 / 3, 1 / 6], ![0, 1 / 2, 1 / 2, 1]⟩ := by rfl
@[simp] theorem rk4Tableau_matrix_of_le {i j : Fin 4} (hij : i ≤ j) :
    rk4Tableau.matrix i j = 0 := by fin_cases i <;> fin_cases j <;> simp_all [rk4Tableau]
@[simp] theorem rk4Tableau_matrix_10 : rk4Tableau.matrix 1 0 = 1 / 2 := by rfl
@[simp] theorem rk4Tableau_matrix_20 : rk4Tableau.matrix 2 0 = 0 := by rfl
@[simp] theorem rk4Tableau_matrix_21 : rk4Tableau.matrix 2 1 = 1 / 2 := by rfl
@[simp] theorem rk4Tableau_matrix_30 : rk4Tableau.matrix 3 0 = 0 := by rfl
@[simp] theorem rk4Tableau_matrix_31 : rk4Tableau.matrix 3 1 = 0 := by rfl
@[simp] theorem rk4Tableau_matrix_32 : rk4Tableau.matrix 3 2 = 1 := by rfl
@[simp] theorem rk4Tableau_weights_0 : rk4Tableau.weights 0 = 1 / 6 := by rfl
@[simp] theorem rk4Tableau_weights_1 : rk4Tableau.weights 1 = 1 / 3 := by rfl
@[simp] theorem rk4Tableau_weights_2 : rk4Tableau.weights 2 = 1 / 3 := by rfl
@[simp] theorem rk4Tableau_weights_3 : rk4Tableau.weights 3 = 1 / 6 := by rfl
@[simp] theorem rk4Tableau_nodes_0 : rk4Tableau.nodes 0 = 0 := by rfl
@[simp] theorem rk4Tableau_nodes_1 : rk4Tableau.nodes 1 = 1 / 2 := by rfl
@[simp] theorem rk4Tableau_nodes_2 : rk4Tableau.nodes 2 = 1 / 2 := by rfl
@[simp] theorem rk4Tableau_nodes_3 : rk4Tableau.nodes 3 = 1 := by rfl

/-- The classical `RK4` Butcher tableau is strictly lower-triangular (explicit). -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit :=
  fun _ _ hij ↦ rk4Tableau_matrix_of_le hij

/-- The classical `RK4` Butcher tableau satisfies row-sum node consistency `c_i = ∑_j a_{ij}`. -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_four]
  fin_cases i <;> norm_num

/-- The classical `RK4` Butcher tableau satisfies the order-1 weight condition `∑_i b_i = 1`. -/
theorem rk4Tableau_isOrderOne : rk4Tableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]; norm_num

/-- The classical `RK4` Butcher tableau satisfies the order-2 Butcher conditions. -/
theorem rk4Tableau_isOrderTwo : rk4Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff]; refine ⟨rk4Tableau_isOrderOne, ?_⟩
  rw [Fin.sum_univ_four]; norm_num

/-- The classical `RK4` Butcher tableau satisfies all four order-3 Butcher conditions. -/
theorem rk4Tableau_isOrderThree : rk4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]
  refine ⟨rk4Tableau_isOrderTwo, by rw [Fin.sum_univ_four]; norm_num, ?_⟩
  simp only [Fin.sum_univ_four, rk4Tableau_def]; norm_num

/-- Classical 4th-order Butcher rooted-tree conditions for an `s`-stage Runge-Kutta tableau,
extending `ButcherTableau.IsOrderThree` with the four quartic tree equations. -/
def IsButcherOrderFour {s : ℕ} (T : ButcherTableau s) : Prop :=
  T.IsOrderThree ∧
    (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24

@[simp] theorem isButcherOrderFour_iff {s : ℕ} {T : ButcherTableau s} :
    IsButcherOrderFour T ↔
      T.IsOrderThree ∧
        (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
        (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
          T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 := by rfl

/-- Bushy quartic tree identity `∑_i b_i c_i^3 = 1 / 4` for `rk4Tableau`. -/
theorem rk4Tableau_bushy_tree :
    (∑ i : Fin 4, rk4Tableau.weights i * rk4Tableau.nodes i ^ 3) = 1 / 4 := by
  rw [Fin.sum_univ_four]; norm_num

/-- Forked quartic tree identity `∑_{i,j} b_i c_i a_{ij} c_j = 1 / 8` for `rk4Tableau`. -/
theorem rk4Tableau_forked_tree :
    (∑ i : Fin 4, ∑ j : Fin 4,
      rk4Tableau.weights i * rk4Tableau.nodes i * rk4Tableau.matrix i j * rk4Tableau.nodes j) =
      1 / 8 := by simp only [Fin.sum_univ_four, rk4Tableau_def]; norm_num

/-- Quadratic-branch quartic tree identity `∑_{i,j} b_i a_{ij} c_j^2 = 1 / 12` for `rk4Tableau`. -/
theorem rk4Tableau_quadratic_branch_tree :
    (∑ i : Fin 4, ∑ j : Fin 4,
      rk4Tableau.weights i * rk4Tableau.matrix i j * rk4Tableau.nodes j ^ 2) = 1 / 12 := by
  simp only [Fin.sum_univ_four, rk4Tableau_def]; norm_num

/-- Tall quartic tree identity `∑_{i,j,k} b_i a_{ij} a_{jk} c_k = 1 / 24` for `rk4Tableau`. -/
theorem rk4Tableau_tall_tree :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      rk4Tableau.weights i * rk4Tableau.matrix i j * rk4Tableau.matrix j k *
        rk4Tableau.nodes k) = 1 / 24 := by simp only [Fin.sum_univ_four, rk4Tableau_def]; norm_num

/-- The classical `RK4` Butcher tableau satisfies all 8 order-4 rooted-tree conditions. -/
theorem rk4Tableau_isButcherOrderFour : IsButcherOrderFour rk4Tableau :=
  ⟨rk4Tableau_isOrderThree, rk4Tableau_bushy_tree, rk4Tableau_forked_tree,
    rk4Tableau_quadratic_branch_tree, rk4Tableau_tall_tree⟩

/-- Exact 4th-order polynomial trajectory integration for `rk4Tableau`: for any real polynomial
`P` of degree at most `4`, applying one `RK4` step of size `Δt` from `(t₀, P(t₀))` to the
time-augmented ODE `(t', y') = (1, P'(t))` yields the exact stage times `t₀ + c_i Δt` and
recovers `P(t₀ + Δt)` with zero local truncation defect. -/
theorem rk4_polynomial_exactness {P : ℝ[X]} (hdeg : P.natDegree ≤ 4) (t₀ Δt : ℝ) :
    let F : ℝ × ℝ → ℝ × ℝ := fun ty ↦ (1, P.derivative.eval ty.1)
    let Y₀ : ℝ × ℝ := (t₀, P.eval t₀)
    let K₁ : ℝ × ℝ := F Y₀
    let K₂ : ℝ × ℝ := F (Y₀ + (Δt / 2) • K₁)
    let K₃ : ℝ × ℝ := F (Y₀ + (Δt / 2) • K₂)
    let stages : Fin 4 → ℝ × ℝ := ![Y₀, Y₀ + (Δt / 2) • K₁, Y₀ + (Δt / 2) • K₂, Y₀ + Δt • K₃]
    rk4Tableau.IsStageSolution F Δt Y₀ stages ∧
      (∀ i : Fin 4, (stages i).1 = t₀ + rk4Tableau.nodes i * Δt) ∧
      rk4Tableau.stageOut F Δt Y₀ stages = (t₀ + Δt, P.eval (t₀ + Δt)) := by
  intro F Y₀ K₁ K₂ K₃ stages
  have hexp : P = ∑ q ∈ Finset.range 5, C (P.coeff q) * X ^ q := by
    simpa [C_mul_X_pow_eq_monomial] using as_sum_range' P 5 (Nat.lt_succ_of_le hdeg)
  have hev : ∀ τ : ℝ, P.eval τ =
      P.coeff 0 + P.coeff 1 * τ + P.coeff 2 * τ ^ 2 + P.coeff 3 * τ ^ 3 + P.coeff 4 * τ ^ 4 := by
    intro τ; conv_lhs => rw [hexp]
    simp [Finset.sum_range_succ]
  have hdev : ∀ τ : ℝ, P.derivative.eval τ =
      P.coeff 1 + 2 * P.coeff 2 * τ + 3 * P.coeff 3 * τ ^ 2 + 4 * P.coeff 4 * τ ^ 3 := by
    intro τ; conv_lhs => rw [hexp]
    simp [Finset.sum_range_succ, derivative_add]; ring
  have hst_t : ∀ i : Fin 4, (stages i).1 = t₀ + rk4Tableau.nodes i * Δt := by
    intro i; fin_cases i <;> simp [stages, Y₀, K₁, K₂, K₃, F, div_eq_inv_mul]
  refine ⟨?_, hst_t, ?_⟩
  · rw [ButcherTableau.isStageSolution_iff_forall]; intro i
    fin_cases i <;>
      (ext <;> simp [stages, Y₀, K₁, K₂, K₃, F, Fin.sum_univ_four, rk4Tableau_def] <;> ring)
  · have hF1 : ∀ i : Fin 4, (F (stages i)).1 = 1 := fun _ ↦ rfl
    have hF2 : ∀ i : Fin 4, (F (stages i)).2 =
        P.derivative.eval (t₀ + rk4Tableau.nodes i * Δt) := fun i ↦ by dsimp [F]; rw [hst_t i]
    ext
    · simp [ButcherTableau.stageOut_apply, Fin.sum_univ_four, Y₀, hF1]; ring
    · simp only [ButcherTableau.stageOut_apply, Prod.snd_add, Prod.smul_snd, Fin.sum_univ_four,
        Y₀, hF2, rk4Tableau_weights_0, rk4Tableau_weights_1, rk4Tableau_weights_2,
        rk4Tableau_weights_3, rk4Tableau_nodes_0, rk4Tableau_nodes_1, rk4Tableau_nodes_2,
        rk4Tableau_nodes_3, smul_eq_mul, hev, hdev]
      ring

/-- Exact 4th-order Taylor expansion of one autonomous `RK4` step on any linear evolution equation
`w' = L w` over a real vector space `W`. -/
theorem rk4_linear_operator_step {W : Type*} [AddCommGroup W] [Module ℝ W]
    (L : W →ₗ[ℝ] W) (Δt : ℝ) (w₀ : W) :
    let w₁ := w₀ + (Δt / 2) • L w₀
    let w₂ := w₀ + (Δt / 2) • L w₁
    let w₃ := w₀ + Δt • L w₂
    let stages : Fin 4 → W := ![w₀, w₁, w₂, w₃]
    rk4Tableau.IsStageSolution L Δt w₀ stages ∧
      rk4Tableau.stageOut L Δt w₀ stages =
        w₀ + Δt • L w₀ + (Δt ^ 2 / 2) • L (L w₀) + (Δt ^ 3 / 6) • L (L (L w₀)) +
          (Δt ^ 4 / 24) • L (L (L (L w₀))) := by
  intro w₁ w₂ w₃ stages
  refine ⟨?_, ?_⟩
  · rw [ButcherTableau.isStageSolution_iff_forall]; intro i
    fin_cases i <;> simp [stages, w₁, w₂, w₃, Fin.sum_univ_four, rk4Tableau_def] <;> module
  · simp only [ButcherTableau.stageOut_apply, stages, w₁, w₂, w₃, Fin.sum_univ_four,
      rk4Tableau_weights_0, rk4Tableau_weights_1, rk4Tableau_weights_2, rk4Tableau_weights_3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, map_add, map_smul]
    module

/-- Explicit Runge-Kutta stage equations for an index-1 differential-algebraic system
`w_t = f(w, p)`, `g(w, p) = 0`. -/
def IsERKDAEStageSolution {s : ℕ} {W P Q : Type*} [AddCommGroup W] [Module ℝ W] [Zero Q]
    (T : ButcherTableau s) (f : W → P → W) (g : W → P → Q) (Δt : ℝ) (w₀ : W)
    (wStage : Fin s → W) (pStage : Fin s → P) : Prop :=
  (∀ i : Fin s, wStage i = w₀ + Δt • ∑ j : Fin s,
    (if j < i then T.matrix i j else 0) • f (wStage j) (pStage j)) ∧
    (∀ i : Fin s, g (wStage i) (pStage i) = 0)

@[simp] theorem isERKDAEStageSolution_iff {s : ℕ} {W P Q : Type*} [AddCommGroup W] [Module ℝ W]
    [Zero Q] {T : ButcherTableau s} {f : W → P → W} {g : W → P → Q} {Δt : ℝ} {w₀ : W}
    {wStage : Fin s → W} {pStage : Fin s → P} :
    IsERKDAEStageSolution T f g Δt w₀ wStage pStage ↔
      (∀ i : Fin s, wStage i = w₀ + Δt • ∑ j : Fin s,
        (if j < i then T.matrix i j else 0) • f (wStage j) (pStage j)) ∧
        (∀ i : Fin s, g (wStage i) (pStage i) = 0) := by rfl

/-- Complete explicit Runge-Kutta index-1 DAE step from `w₀` to `(w₁, p₁)` via internal stages
`(wStage, pStage)`. -/
def IsERKDAEStep {s : ℕ} {W P Q : Type*} [AddCommGroup W] [Module ℝ W] [Zero Q]
    (T : ButcherTableau s) (f : W → P → W) (g : W → P → Q) (Δt : ℝ) (w₀ w₁ : W) (p₁ : P)
    (wStage : Fin s → W) (pStage : Fin s → P) : Prop :=
  IsERKDAEStageSolution T f g Δt w₀ wStage pStage ∧
    w₁ = w₀ + Δt • ∑ j : Fin s, T.weights j • f (wStage j) (pStage j) ∧
    g w₁ p₁ = 0

@[simp] theorem isERKDAEStep_iff {s : ℕ} {W P Q : Type*} [AddCommGroup W] [Module ℝ W] [Zero Q]
    {T : ButcherTableau s} {f : W → P → W} {g : W → P → Q} {Δt : ℝ} {w₀ w₁ : W} {p₁ : P}
    {wStage : Fin s → W} {pStage : Fin s → P} :
    IsERKDAEStep T f g Δt w₀ w₁ p₁ wStage pStage ↔
      IsERKDAEStageSolution T f g Δt w₀ wStage pStage ∧
        w₁ = w₀ + Δt • ∑ j : Fin s, T.weights j • f (wStage j) (pStage j) ∧
        g w₁ p₁ = 0 := by rfl

/-- For an explicit Butcher tableau, the strictly lower-triangular stage sum agrees with the full
Butcher matrix sum on the reduced index-1 vector field `w ↦ f w (Φ w)`. -/
theorem isERKDAEStageSolution_iff_reduced_isStageSolution {s : ℕ} {W P Q : Type*}
    [AddCommGroup W] [Module ℝ W] [Zero Q] {T : ButcherTableau s} (hExp : T.IsExplicit)
    {f : W → P → W} {g : W → P → Q} {Φ : W → P} (hΦ : ∀ w p, g w p = 0 ↔ p = Φ w)
    (Δt : ℝ) (w₀ : W) (wStage : Fin s → W) (pStage : Fin s → P) :
    IsERKDAEStageSolution T f g Δt w₀ wStage pStage ↔
      T.IsStageSolution (fun w ↦ f w (Φ w)) Δt w₀ wStage ∧ pStage = fun i ↦ Φ (wStage i) := by
  rw [isERKDAEStageSolution_iff, ButcherTableau.isStageSolution_iff_forall]
  have hp_iff : (∀ i : Fin s, g (wStage i) (pStage i) = 0) ↔ pStage = fun i ↦ Φ (wStage i) := by
    simp only [hΦ, funext_iff]
  refine ⟨fun ⟨hw, hp⟩ ↦ ?_, fun ⟨hw, hp⟩ ↦ ?_⟩
  · have hp' := hp_iff.mp hp
    refine ⟨fun i ↦ ?_, hp'⟩
    rw [hw i, eq_comm]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hji
    · rw [hp']
    · rw [hExp i j (le_of_not_gt hji), zero_smul, zero_smul]
  · refine ⟨fun i ↦ ?_, hp_iff.mpr hp⟩
    rw [← hw i]; congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hji
    · rw [hp]
    · rw [hExp i j (le_of_not_gt hji), zero_smul, zero_smul]

/-- Unique stage solvability of any `s`-stage explicit Runge-Kutta DAE discretization whenever the
algebraic constraint `g(w, p) = 0` uniquely determines `p = Φ(w)`. -/
theorem existsUnique_erk_dae_stages {s : ℕ} {W P Q : Type*} [AddCommGroup W] [Module ℝ W]
    [Zero Q] (T : ButcherTableau s) (f : W → P → W) {g : W → P → Q} {Φ : W → P}
    (hΦ : ∀ w p, g w p = 0 ↔ p = Φ w) (Δt : ℝ) (w₀ : W) :
    ∃! sp : (Fin s → W) × (Fin s → P), IsERKDAEStageSolution T f g Δt w₀ sp.1 sp.2 := by
  have hex_prefix : ∀ k ≤ s, ∃ wStage : Fin s → W, ∀ i : Fin s, (i : ℕ) < k →
      wStage i = w₀ + Δt • ∑ j : Fin s,
        (if j < i then T.matrix i j else 0) • f (wStage j) (Φ (wStage j)) := by
    intro k hk; induction k with
    | zero => exact ⟨fun _ ↦ w₀, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨wPrev, hwPrev⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin s := ⟨k, hk⟩
      let val : W := w₀ + Δt • ∑ j : Fin s,
        (if j < i₀ then T.matrix i₀ j else 0) • f (wPrev j) (Φ (wPrev j))
      refine ⟨Function.update wPrev i₀ val, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i ≠ i₀ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
        rw [Function.update_of_ne hne, hwPrev i hlt]; congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hji
        · have hjne : j ≠ i₀ := fun h ↦ by subst h; exact Nat.not_lt.mpr (le_of_lt hlt) hji
          rw [Function.update_of_ne hjne]
        · rw [zero_smul, zero_smul]
      · have hi_eq : i = i₀ := Fin.ext heq
        subst hi_eq; rw [Function.update_self]; dsimp only [val]; congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hji
        · rw [Function.update_of_ne (ne_of_lt hji)]
        · rw [zero_smul, zero_smul]
  obtain ⟨wStage, hwStage⟩ := hex_prefix s le_rfl
  refine ⟨(wStage, fun i ↦ Φ (wStage i)), ⟨fun i ↦ hwStage i i.isLt, fun _ ↦ (hΦ _ _).mpr rfl⟩, ?_⟩
  rintro ⟨w', p'⟩ ⟨hw', hp'⟩
  dsimp only at hw' hp'
  have hp_eq : ∀ i, p' i = Φ (w' i) := fun i ↦ (hΦ _ _).mp (hp' i)
  have hw_eq : ∀ n < s, ∀ i : Fin s, (i : ℕ) = n → w' i = wStage i := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro _ i hin; rw [hw' i, hwStage i i.isLt]; congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hji
      · rw [hp_eq j, ih j (hin ▸ hji) j.isLt j rfl]
      · rw [zero_smul, zero_smul]
  have hw_fun : w' = wStage := funext fun i ↦ hw_eq i i.isLt i rfl
  ext i
  · exact congr_fun hw_fun i
  · dsimp; rw [hp_eq i, hw_fun]

/-- Explicit 4-stage `RK4` discretization of the Serre-Green-Naghdi constraint system
`(η_t, U_t) = (massRhs(η, u), momRhs(η, ζ, u))`, `ζ = η - h`, `G(η) u = U`. -/
def IsSGNERK4Step {Eta Vel : Type*} [AddCommGroup Eta] [Module ℝ Eta]
    [AddCommGroup Vel] [Module ℝ Vel] (h : Eta) (massRhs : Eta → Vel → Eta)
    (momRhs : Eta → Eta → Vel → Vel) (G_op : Eta → (Vel →ₗ[ℝ] Vel)) (Δt : ℝ)
    (η₀ η₁ : Eta) (U₀ U₁ u₁ : Vel) (ηStage : Fin 4 → Eta) (UStage uStage : Fin 4 → Vel) : Prop :=
  (∀ i : Fin 4, ηStage i = η₀ + Δt • ∑ j : Fin 4,
    (if j < i then rk4Tableau.matrix i j else 0) • massRhs (ηStage j) (uStage j)) ∧
  (∀ i : Fin 4, UStage i = U₀ + Δt • ∑ j : Fin 4,
    (if j < i then rk4Tableau.matrix i j else 0) •
      momRhs (ηStage j) (ηStage j - h) (uStage j)) ∧
  (∀ i : Fin 4, G_op (ηStage i) (uStage i) = UStage i) ∧
  η₁ = η₀ + Δt • ∑ j : Fin 4, rk4Tableau.weights j • massRhs (ηStage j) (uStage j) ∧
  U₁ = U₀ + Δt • ∑ j : Fin 4, rk4Tableau.weights j •
    momRhs (ηStage j) (ηStage j - h) (uStage j) ∧
  G_op η₁ u₁ = U₁

@[simp] theorem isSGNERK4Step_iff {Eta Vel : Type*} [AddCommGroup Eta] [Module ℝ Eta]
    [AddCommGroup Vel] [Module ℝ Vel] {h : Eta} {massRhs : Eta → Vel → Eta}
    {momRhs : Eta → Eta → Vel → Vel} {G_op : Eta → (Vel →ₗ[ℝ] Vel)} {Δt : ℝ}
    {η₀ η₁ : Eta} {U₀ U₁ u₁ : Vel} {ηStage : Fin 4 → Eta} {UStage uStage : Fin 4 → Vel} :
    IsSGNERK4Step h massRhs momRhs G_op Δt η₀ η₁ U₀ U₁ u₁ ηStage UStage uStage ↔
      (∀ i : Fin 4, ηStage i = η₀ + Δt • ∑ j : Fin 4,
          (if j < i then rk4Tableau.matrix i j else 0) • massRhs (ηStage j) (uStage j)) ∧
        (∀ i : Fin 4, UStage i = U₀ + Δt • ∑ j : Fin 4,
          (if j < i then rk4Tableau.matrix i j else 0) •
            momRhs (ηStage j) (ηStage j - h) (uStage j)) ∧
        (∀ i : Fin 4, G_op (ηStage i) (uStage i) = UStage i) ∧
        η₁ = η₀ + Δt • ∑ j : Fin 4, rk4Tableau.weights j • massRhs (ηStage j) (uStage j) ∧
        U₁ = U₀ + Δt • ∑ j : Fin 4, rk4Tableau.weights j •
          momRhs (ηStage j) (ηStage j - h) (uStage j) ∧
        G_op η₁ u₁ = U₁ := by rfl

/-- Unique solvability of all 4 explicit `RK4` stages and final update `(η₁, U₁, u₁)` for the
Serre-Green-Naghdi constraint system whenever each elliptic operator `G_op η` is invertible. -/
theorem existsUnique_rk4_sgn_step {Eta Vel : Type*} [AddCommGroup Eta] [Module ℝ Eta]
    [AddCommGroup Vel] [Module ℝ Vel] (h : Eta) (massRhs : Eta → Vel → Eta)
    (momRhs : Eta → Eta → Vel → Vel) (G_equiv : Eta → (Vel ≃ₗ[ℝ] Vel)) (Δt : ℝ)
    (η₀ : Eta) (U₀ : Vel) :
    ∃! out : Eta × Vel × Vel × (Fin 4 → Eta) × (Fin 4 → Vel) × (Fin 4 → Vel),
      IsSGNERK4Step h massRhs momRhs (fun η ↦ (G_equiv η).toLinearMap) Δt η₀ out.1 U₀
        out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2.1 out.2.2.2.2.2 := by
  let f : (Eta × Vel) → Vel → (Eta × Vel) := fun w u ↦
    (massRhs w.1 u, momRhs w.1 (w.1 - h) u)
  let g : (Eta × Vel) → Vel → Vel := fun w u ↦ G_equiv w.1 u - w.2
  let Φ : (Eta × Vel) → Vel := fun w ↦ (G_equiv w.1).symm w.2
  have hΦ : ∀ w u, g w u = 0 ↔ u = Φ w := fun w u ↦ by
    dsimp [g, Φ]; rw [sub_eq_zero]
    exact ⟨fun hu ↦ by rw [← hu, LinearEquiv.symm_apply_apply],
      fun hu ↦ by rw [hu, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨⟨wStage, uStage⟩, hsol, huniq⟩ :=
    existsUnique_erk_dae_stages rk4Tableau f hΦ Δt (η₀, U₀)
  let ηStage : Fin 4 → Eta := fun i ↦ (wStage i).1
  let UStage : Fin 4 → Vel := fun i ↦ (wStage i).2
  let η₁ : Eta := η₀ + Δt • ∑ j : Fin 4, rk4Tableau.weights j • massRhs (ηStage j) (uStage j)
  let U₁ : Vel := U₀ + Δt • ∑ j : Fin 4, rk4Tableau.weights j •
    momRhs (ηStage j) (ηStage j - h) (uStage j)
  let u₁ : Vel := (G_equiv η₁).symm U₁
  have hstep : IsSGNERK4Step h massRhs momRhs (fun η ↦ (G_equiv η).toLinearMap) Δt η₀ η₁ U₀ U₁ u₁
      ηStage UStage uStage := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ sub_eq_zero.mp (hsol.2 i), rfl, rfl,
      LinearEquiv.apply_symm_apply (G_equiv η₁) U₁⟩
    · have h1 := congr_arg Prod.fst (hsol.1 i)
      dsimp only [Prod.fst_add, Prod.smul_fst] at h1
      rw [fst_finset_sum] at h1; exact h1
    · have h2 := congr_arg Prod.snd (hsol.1 i)
      dsimp only [Prod.snd_add, Prod.smul_snd] at h2
      rw [snd_finset_sum] at h2; exact h2
  refine ⟨(η₁, U₁, u₁, ηStage, UStage, uStage), hstep, ?_⟩
  rintro ⟨η₁', U₁', u₁', ηStage', UStage', uStage'⟩ hstep'
  rcases hstep' with ⟨hηS, hUS, hGS, hη₁', hU₁', hG₁'⟩
  dsimp only at hηS hUS hGS hη₁' hU₁' hG₁'
  have hdae' : IsERKDAEStageSolution rk4Tableau f g Δt (η₀, U₀)
      (fun i ↦ (ηStage' i, UStage' i)) uStage' := by
    refine ⟨fun i ↦ Prod.ext ?_ ?_, fun i ↦ sub_eq_zero.mpr (hGS i)⟩
    · dsimp only [Prod.fst_add, Prod.smul_fst]
      rw [fst_finset_sum]; exact hηS i
    · dsimp only [Prod.snd_add, Prod.smul_snd]
      rw [snd_finset_sum]; exact hUS i
  have heq_sp := huniq ((fun i ↦ (ηStage' i, UStage' i)), uStage') hdae'
  have hη_eq : ηStage' = ηStage := funext fun i ↦
    congr_arg Prod.fst (congr_fun (congr_arg Prod.fst heq_sp) i)
  have hU_eq : UStage' = UStage := funext fun i ↦
    congr_arg Prod.snd (congr_fun (congr_arg Prod.fst heq_sp) i)
  have hu_eq : uStage' = uStage := congr_arg Prod.snd heq_sp
  have hη₁_eq : η₁' = η₁ := by rw [hη₁', hη_eq, hu_eq]
  have hU₁_eq : U₁' = U₁ := by rw [hU₁', hη_eq, hu_eq]
  have hu₁_eq : u₁' = u₁ := by
    dsimp [u₁]; rw [← hη₁_eq, ← hU₁_eq, ← hG₁']
    exact (LinearEquiv.symm_apply_apply (G_equiv η₁') u₁').symm
  rw [hη₁_eq, hU₁_eq, hu₁_eq, hη_eq, hU_eq, hu_eq]

/-! ## Section 2: Explicit Adams-Bashforth Multistep Schemes -/

/-- Explicit 2-step, 2nd-order Adams-Bashforth method (`AB2`). -/
noncomputable def ab2Method : LinearMultistep 2 := ⟨![0, -1, 1], ![-1 / 2, 3 / 2, 0]⟩
theorem ab2Method_def : ab2Method = ⟨![0, -1, 1], ![-1 / 2, 3 / 2, 0]⟩ := by rfl

/-- Explicit 3-step, 3rd-order Adams-Bashforth method (`AB3`). -/
noncomputable def ab3Method : LinearMultistep 3 :=
  ⟨![0, 0, -1, 1], ![5 / 12, -16 / 12, 23 / 12, 0]⟩
theorem ab3Method_def :
    ab3Method = ⟨![0, 0, -1, 1], ![5 / 12, -16 / 12, 23 / 12, 0]⟩ := by rfl

/-- Explicit 4-step, 4th-order Adams-Bashforth method (`AB4`). -/
noncomputable def ab4Method : LinearMultistep 4 :=
  ⟨![0, 0, 0, -1, 1], ![-9 / 24, 37 / 24, -59 / 24, 55 / 24, 0]⟩
theorem ab4Method_def :
    ab4Method = ⟨![0, 0, 0, -1, 1], ![-9 / 24, 37 / 24, -59 / 24, 55 / 24, 0]⟩ := by rfl

/-- `ab2Method` is normalized (`α_2 = 1`). -/
theorem isNormalized_ab2 : ab2Method.IsNormalized := by rfl
/-- `ab2Method` is explicit (`β_2 = 0`). -/
theorem isExplicit_ab2 : ab2Method.IsExplicit := by rfl
/-- `ab3Method` is normalized (`α_3 = 1`). -/
theorem isNormalized_ab3 : ab3Method.IsNormalized := by rfl
/-- `ab3Method` is explicit (`β_3 = 0`). -/
theorem isExplicit_ab3 : ab3Method.IsExplicit := by rfl
/-- `ab4Method` is normalized (`α_4 = 1`). -/
theorem isNormalized_ab4 : ab4Method.IsNormalized := by rfl
/-- `ab4Method` is explicit (`β_4 = 0`). -/
theorem isExplicit_ab4 : ab4Method.IsExplicit := by rfl

/-- `ab2Method` is consistent of order 2. -/
theorem isConsistentOfOrder_ab2 : ab2Method.IsConsistentOfOrder 2 := fun q hq ↦ by
  rcases q with _ | q
  · simp [ab2Method, Fin.sum_univ_three]
  · have hq' : q < 2 := by omega
    interval_cases q <;> (simp [ab2Method, Fin.sum_univ_three, Nat.factorial]; norm_num)

/-- Exact leading error constant `C_3(AB2) = 5 / 12`. -/
theorem errorConstant_three_ab2 : ab2Method.errorConstant 3 = 5 / 12 := by
  simp [ab2Method, Fin.sum_univ_three, Nat.factorial]; norm_num

/-- `ab2Method` is not consistent of order 3 (`C_3(AB2) ≠ 0`). -/
theorem not_isConsistentOfOrder_three_ab2 : ¬ ab2Method.IsConsistentOfOrder 3 := fun h ↦ by
  have h3 := h 3 le_rfl; rw [errorConstant_three_ab2] at h3; norm_num at h3

/-- `ab3Method` is consistent of order 3. -/
theorem isConsistentOfOrder_ab3 : ab3Method.IsConsistentOfOrder 3 := fun q hq ↦ by
  rcases q with _ | q
  · simp [ab3Method, Fin.sum_univ_four]
  · have hq' : q < 3 := by omega
    interval_cases q <;> (simp [ab3Method, Fin.sum_univ_four, Nat.factorial]; norm_num)

/-- Exact leading error constant `C_4(AB3) = 3 / 8`. -/
theorem errorConstant_four_ab3 : ab3Method.errorConstant 4 = 3 / 8 := by
  simp [ab3Method, Fin.sum_univ_four, Nat.factorial]; norm_num

/-- `ab3Method` is not consistent of order 4 (`C_4(AB3) ≠ 0`). -/
theorem not_isConsistentOfOrder_four_ab3 : ¬ ab3Method.IsConsistentOfOrder 4 := fun h ↦ by
  have h4 := h 4 le_rfl; rw [errorConstant_four_ab3] at h4; norm_num at h4

/-- `ab4Method` is consistent of order 4. -/
theorem isConsistentOfOrder_ab4 : ab4Method.IsConsistentOfOrder 4 := fun q hq ↦ by
  rcases q with _ | q
  · simp [ab4Method, Fin.sum_univ_five]
  · have hq' : q < 4 := by omega
    interval_cases q <;> (simp [ab4Method, Fin.sum_univ_five, Nat.factorial]; norm_num)

/-- Exact leading error constant `C_5(AB4) = 251 / 720`. -/
theorem errorConstant_five_ab4 : ab4Method.errorConstant 5 = 251 / 720 := by
  simp [ab4Method, Fin.sum_univ_five, Nat.factorial]; norm_num

/-- `ab4Method` is not consistent of order 5 (`C_5(AB4) ≠ 0`). -/
theorem not_isConsistentOfOrder_five_ab4 : ¬ ab4Method.IsConsistentOfOrder 5 := fun h ↦ by
  have h5 := h 5 le_rfl; rw [errorConstant_five_ab4] at h5; norm_num at h5

/-- The first generating polynomial `ρ(ζ) = ζ(ζ - 1)` of `ab2Method` satisfies the Dahlquist root
condition. -/
theorem satisfiesDahlquistRootCondition_ab2 :
    LinearMultistep.SatisfiesDahlquistRootCondition ab2Method.rhoPoly := by
  intro ζ hζ
  have heval : aeval ζ ab2Method.rhoPoly = ζ * (ζ - 1) := by
    simp [LinearMultistep.rhoPoly_def, ab2Method, Fin.sum_univ_three]; ring
  have hderiv : aeval ζ ab2Method.rhoPoly.derivative = 2 * ζ - 1 := by
    simp [LinearMultistep.rhoPoly_def, ab2Method, Fin.sum_univ_three, derivative_add]; ring
  rw [heval] at hζ
  rcases mul_eq_zero.mp hζ with rfl | h1
  · exact ⟨by simp, fun hnorm ↦ by simp at hnorm⟩
  · rcases sub_eq_zero.mp h1 with rfl
    refine ⟨by simp, fun _ hd ↦ ?_⟩; rw [hderiv] at hd; norm_num at hd

/-- `ab2Method` is zero-stable. -/
theorem isZeroStable_ab2 : ab2Method.IsZeroStable :=
  (LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition
    (by decide) isNormalized_ab2).mpr satisfiesDahlquistRootCondition_ab2

/-- The first generating polynomial `ρ(ζ) = ζ^2(ζ - 1)` of `ab3Method` satisfies the Dahlquist
root condition. -/
theorem satisfiesDahlquistRootCondition_ab3 :
    LinearMultistep.SatisfiesDahlquistRootCondition ab3Method.rhoPoly := by
  intro ζ hζ
  have heval : aeval ζ ab3Method.rhoPoly = ζ ^ 2 * (ζ - 1) := by
    simp [LinearMultistep.rhoPoly_def, ab3Method, Fin.sum_univ_four]; ring
  have hderiv : aeval ζ ab3Method.rhoPoly.derivative = 3 * ζ ^ 2 - 2 * ζ := by
    simp [LinearMultistep.rhoPoly_def, ab3Method, Fin.sum_univ_four, derivative_add]; ring
  rw [heval] at hζ
  rcases mul_eq_zero.mp hζ with h0 | h1
  · have hζ0 : ζ = 0 := eq_zero_of_pow_eq_zero h0
    subst hζ0; exact ⟨by simp, fun hnorm ↦ by simp at hnorm⟩
  · rcases sub_eq_zero.mp h1 with rfl
    refine ⟨by simp, fun _ hd ↦ ?_⟩; rw [hderiv] at hd; norm_num at hd

/-- `ab3Method` is zero-stable. -/
theorem isZeroStable_ab3 : ab3Method.IsZeroStable :=
  (LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition
    (by decide) isNormalized_ab3).mpr satisfiesDahlquistRootCondition_ab3

/-- The first generating polynomial `ρ(ζ) = ζ^3(ζ - 1)` of `ab4Method` satisfies the Dahlquist
root condition. -/
theorem satisfiesDahlquistRootCondition_ab4 :
    LinearMultistep.SatisfiesDahlquistRootCondition ab4Method.rhoPoly := by
  intro ζ hζ
  have heval : aeval ζ ab4Method.rhoPoly = ζ ^ 3 * (ζ - 1) := by
    simp [LinearMultistep.rhoPoly_def, ab4Method, Fin.sum_univ_five]; ring
  have hderiv : aeval ζ ab4Method.rhoPoly.derivative = 4 * ζ ^ 3 - 3 * ζ ^ 2 := by
    simp [LinearMultistep.rhoPoly_def, ab4Method, Fin.sum_univ_five, derivative_add]; ring
  rw [heval] at hζ
  rcases mul_eq_zero.mp hζ with h0 | h1
  · have hζ0 : ζ = 0 := eq_zero_of_pow_eq_zero h0
    subst hζ0; exact ⟨by simp, fun hnorm ↦ by simp at hnorm⟩
  · rcases sub_eq_zero.mp h1 with rfl
    refine ⟨by simp, fun _ hd ↦ ?_⟩; rw [hderiv] at hd; norm_num at hd

/-- `ab4Method` is zero-stable. -/
theorem isZeroStable_ab4 : ab4Method.IsZeroStable :=
  (LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition
    (by decide) isNormalized_ab4).mpr satisfiesDahlquistRootCondition_ab4

/-- Explicit `s`-step linear multistep discretization of an index-1 DAE
`w_t = f(w, p)`, `g(w, p) = 0` at step index `n`. -/
def IsExplicitMultistepDAEStep {s : ℕ} {W P Q : Type*} [AddCommGroup W] [Module ℝ W] [Zero Q]
    (M : LinearMultistep s) (f : W → P → W) (g : W → P → Q) (Δt : ℝ)
    (w : ℕ → W) (p : ℕ → P) (n : ℕ) : Prop :=
  (1 / Δt) • ∑ j : Fin (s + 1), M.alpha j • w (n + j) =
    ∑ j : Fin s, M.beta j.castSucc • f (w (n + j)) (p (n + j)) ∧
    ∀ j : Fin (s + 1), g (w (n + j)) (p (n + j)) = 0

@[simp] theorem isExplicitMultistepDAEStep_iff {s : ℕ} {W P Q : Type*} [AddCommGroup W]
    [Module ℝ W] [Zero Q] {M : LinearMultistep s} {f : W → P → W} {g : W → P → Q} {Δt : ℝ}
    {w : ℕ → W} {p : ℕ → P} {n : ℕ} :
    IsExplicitMultistepDAEStep M f g Δt w p n ↔
      (1 / Δt) • ∑ j : Fin (s + 1), M.alpha j • w (n + j) =
        ∑ j : Fin s, M.beta j.castSucc • f (w (n + j)) (p (n + j)) ∧
        ∀ j : Fin (s + 1), g (w (n + j)) (p (n + j)) = 0 := by rfl

/-- Explicit `s`-step linear multistep discretization of the Serre-Green-Naghdi constraint system
at step index `n`. -/
def IsSGNExplicitMultistepStep {s : ℕ} {Eta Vel : Type*} [AddCommGroup Eta] [Module ℝ Eta]
    [AddCommGroup Vel] [Module ℝ Vel] (M : LinearMultistep s) (h : Eta)
    (massRhs : Eta → Vel → Eta) (momRhs : Eta → Eta → Vel → Vel)
    (G_op : Eta → (Vel →ₗ[ℝ] Vel)) (Δt : ℝ) (η ζ : ℕ → Eta) (u U : ℕ → Vel) (n : ℕ) : Prop :=
  (∀ j : Fin (s + 1), ζ (n + j) = η (n + j) - h) ∧
  (1 / Δt) • ∑ j : Fin (s + 1), M.alpha j • η (n + j) =
    ∑ j : Fin s, M.beta j.castSucc • massRhs (η (n + j)) (u (n + j)) ∧
  (1 / Δt) • ∑ j : Fin (s + 1), M.alpha j • U (n + j) =
    ∑ j : Fin s, M.beta j.castSucc • momRhs (η (n + j)) (ζ (n + j)) (u (n + j)) ∧
  (∀ j : Fin (s + 1), G_op (η (n + j)) (u (n + j)) = U (n + j))

@[simp] theorem isSGNExplicitMultistepStep_iff {s : ℕ} {Eta Vel : Type*} [AddCommGroup Eta]
    [Module ℝ Eta] [AddCommGroup Vel] [Module ℝ Vel] {M : LinearMultistep s} {h : Eta}
    {massRhs : Eta → Vel → Eta} {momRhs : Eta → Eta → Vel → Vel}
    {G_op : Eta → (Vel →ₗ[ℝ] Vel)} {Δt : ℝ} {η ζ : ℕ → Eta} {u U : ℕ → Vel} {n : ℕ} :
    IsSGNExplicitMultistepStep M h massRhs momRhs G_op Δt η ζ u U n ↔
      (∀ j : Fin (s + 1), ζ (n + j) = η (n + j) - h) ∧
        (1 / Δt) • ∑ j : Fin (s + 1), M.alpha j • η (n + j) =
          ∑ j : Fin s, M.beta j.castSucc • massRhs (η (n + j)) (u (n + j)) ∧
        (1 / Δt) • ∑ j : Fin (s + 1), M.alpha j • U (n + j) =
          ∑ j : Fin s, M.beta j.castSucc • momRhs (η (n + j)) (ζ (n + j)) (u (n + j)) ∧
        (∀ j : Fin (s + 1), G_op (η (n + j)) (u (n + j)) = U (n + j)) := by rfl

/-! ## Section 3: Linearly Implicit Multistep Schemes, SBDF1/2/3, and Singular Limit -/

/-- Coefficient triple `(a, b, c)` of an `s`-step linearly implicit (ImEx) multistep scheme. -/
@[ext] structure ImExMultistepCoeffs (s : ℕ) where
  /-- Differential state multistep coefficients `(a_0, ..., a_s)`. -/
  a : Fin (s + 1) → ℝ
  /-- Explicit extrapolation coefficients `(b_0, ..., b_{s-1})`. -/
  b : Fin s → ℝ
  /-- Implicit constraint coefficients `(c_0, ..., c_s)`. -/
  c : Fin (s + 1) → ℝ

/-- First-order semi-implicit backward differentiation (`SBDF1`) coefficient triple. -/
noncomputable def sbdf1Coeffs : ImExMultistepCoeffs 1 := ⟨![-1, 1], ![1], ![0, 1]⟩
theorem sbdf1Coeffs_def : sbdf1Coeffs = ⟨![-1, 1], ![1], ![0, 1]⟩ := by rfl
@[simp] theorem sbdf1Coeffs_a_0 : sbdf1Coeffs.a 0 = -1 := by rfl
@[simp] theorem sbdf1Coeffs_a_1 : sbdf1Coeffs.a 1 = 1 := by rfl
@[simp] theorem sbdf1Coeffs_b_0 : sbdf1Coeffs.b 0 = 1 := by rfl
@[simp] theorem sbdf1Coeffs_c_0 : sbdf1Coeffs.c 0 = 0 := by rfl
@[simp] theorem sbdf1Coeffs_c_1 : sbdf1Coeffs.c 1 = 1 := by rfl

/-- Second-order semi-implicit backward differentiation (`SBDF2`) coefficient triple. -/
noncomputable def sbdf2Coeffs : ImExMultistepCoeffs 2 :=
  ⟨![1 / 2, -2, 3 / 2], ![-1, 2], ![0, 0, 1]⟩
theorem sbdf2Coeffs_def : sbdf2Coeffs = ⟨![1 / 2, -2, 3 / 2], ![-1, 2], ![0, 0, 1]⟩ := by rfl
@[simp] theorem sbdf2Coeffs_a_0 : sbdf2Coeffs.a 0 = 1 / 2 := by rfl
@[simp] theorem sbdf2Coeffs_a_1 : sbdf2Coeffs.a 1 = -2 := by rfl
@[simp] theorem sbdf2Coeffs_a_2 : sbdf2Coeffs.a 2 = 3 / 2 := by rfl
@[simp] theorem sbdf2Coeffs_b_0 : sbdf2Coeffs.b 0 = -1 := by rfl
@[simp] theorem sbdf2Coeffs_b_1 : sbdf2Coeffs.b 1 = 2 := by rfl
@[simp] theorem sbdf2Coeffs_c_0 : sbdf2Coeffs.c 0 = 0 := by rfl
@[simp] theorem sbdf2Coeffs_c_1 : sbdf2Coeffs.c 1 = 0 := by rfl
@[simp] theorem sbdf2Coeffs_c_2 : sbdf2Coeffs.c 2 = 1 := by rfl

/-- Third-order semi-implicit backward differentiation (`SBDF3`) coefficient triple. -/
noncomputable def sbdf3Coeffs : ImExMultistepCoeffs 3 :=
  ⟨![-1 / 3, 3 / 2, -3, 11 / 6], ![1, -3, 3], ![0, 0, 0, 1]⟩
theorem sbdf3Coeffs_def :
    sbdf3Coeffs = ⟨![-1 / 3, 3 / 2, -3, 11 / 6], ![1, -3, 3], ![0, 0, 0, 1]⟩ := by rfl
@[simp] theorem sbdf3Coeffs_a_0 : sbdf3Coeffs.a 0 = -1 / 3 := by rfl
@[simp] theorem sbdf3Coeffs_a_1 : sbdf3Coeffs.a 1 = 3 / 2 := by rfl
@[simp] theorem sbdf3Coeffs_a_2 : sbdf3Coeffs.a 2 = -3 := by rfl
@[simp] theorem sbdf3Coeffs_a_3 : sbdf3Coeffs.a 3 = 11 / 6 := by rfl
@[simp] theorem sbdf3Coeffs_b_0 : sbdf3Coeffs.b 0 = 1 := by rfl
@[simp] theorem sbdf3Coeffs_b_1 : sbdf3Coeffs.b 1 = -3 := by rfl
@[simp] theorem sbdf3Coeffs_b_2 : sbdf3Coeffs.b 2 = 3 := by rfl
@[simp] theorem sbdf3Coeffs_c_0 : sbdf3Coeffs.c 0 = 0 := by rfl
@[simp] theorem sbdf3Coeffs_c_1 : sbdf3Coeffs.c 1 = 0 := by rfl
@[simp] theorem sbdf3Coeffs_c_2 : sbdf3Coeffs.c 2 = 0 := by rfl
@[simp] theorem sbdf3Coeffs_c_3 : sbdf3Coeffs.c 3 = 1 := by rfl

/-- Linearly implicit multistep discretization of the algebraic constraint `g(w, p) = 0` via linear
preconditioner splitting `A`. -/
def IsImExDAEConstraintStep {s : ℕ} {W P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] (M : ImExMultistepCoeffs s) (A : P →ₗ[ℝ] Q) (g : W → P → Q)
    (w : ℕ → W) (p : ℕ → P) (n : ℕ) : Prop :=
  0 = ∑ j : Fin (s + 1), M.c j • A (p (n + j)) +
    ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A (p (n + j)))
@[simp] theorem isImExDAEConstraintStep_iff {s : ℕ} {W P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] {M : ImExMultistepCoeffs s} {A : P →ₗ[ℝ] Q} {g : W → P → Q}
    {w : ℕ → W} {p : ℕ → P} {n : ℕ} :
    IsImExDAEConstraintStep M A g w p n ↔
      0 = ∑ j : Fin (s + 1), M.c j • A (p (n + j)) +
        ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A (p (n + j))) := by rfl

/-- Full coupled linearly implicit multistep discretization of an index-1 DAE
`w_t = f(w, p)`, `g(w, p) = 0` at step index `n`. -/
def IsImExDAEStep {s : ℕ} {W P Q : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
    (M : ImExMultistepCoeffs s) (A : P →ₗ[ℝ] Q) (f : W → P → W) (g : W → P → Q) (Δt : ℝ)
    (w : ℕ → W) (p : ℕ → P) (n : ℕ) : Prop :=
  (1 / Δt) • ∑ j : Fin (s + 1), M.a j • w (n + j) =
    ∑ j : Fin s, M.b j • f (w (n + j)) (p (n + j)) ∧
    IsImExDAEConstraintStep M A g w p n

@[simp] theorem isImExDAEStep_iff {s : ℕ} {W P Q : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
    {M : ImExMultistepCoeffs s} {A : P →ₗ[ℝ] Q} {f : W → P → W} {g : W → P → Q} {Δt : ℝ}
    {w : ℕ → W} {p : ℕ → P} {n : ℕ} :
    IsImExDAEStep M A f g Δt w p n ↔
      (1 / Δt) • ∑ j : Fin (s + 1), M.a j • w (n + j) =
        ∑ j : Fin s, M.b j • f (w (n + j)) (p (n + j)) ∧
        IsImExDAEConstraintStep M A g w p n := by rfl

/-- Explicit single-linear-solve formula for the next algebraic iterate `p(n + s)` of the linearly
implicit DAE constraint step from the previous `s` states. -/
noncomputable def imexDAEConstraintSolve {s : ℕ} {W P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] (M : ImExMultistepCoeffs s) (A : P ≃ₗ[ℝ] Q) (g : W → P → Q)
    (wHist : Fin s → W) (pHist : Fin s → P) : P :=
  -(M.c (Fin.last s))⁻¹ • A.symm
    (∑ j : Fin s, M.c j.castSucc • A (pHist j) +
      ∑ j : Fin s, M.b j • (g (wHist j) (pHist j) - A (pHist j)))

theorem imexDAEConstraintSolve_def {s : ℕ} {W P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] (M : ImExMultistepCoeffs s) (A : P ≃ₗ[ℝ] Q) (g : W → P → Q)
    (wHist : Fin s → W) (pHist : Fin s → P) :
    imexDAEConstraintSolve M A g wHist pHist =
      -(M.c (Fin.last s))⁻¹ • A.symm
        (∑ j : Fin s, M.c j.castSucc • A (pHist j) +
          ∑ j : Fin s, M.b j • (g (wHist j) (pHist j) - A (pHist j))) := by rfl

/-- Unique solvability of the linearly implicit DAE constraint step via a single linear solve of `A`
whenever `M.c (Fin.last s) ≠ 0` and `A` is a linear equivalence. -/
theorem existsUnique_imexDAE_constraint_step {s : ℕ} {W P Q : Type*} [AddCommGroup P]
    [Module ℝ P] [AddCommGroup Q] [Module ℝ Q] (M : ImExMultistepCoeffs s)
    (hcs : M.c (Fin.last s) ≠ 0) (A : P ≃ₗ[ℝ] Q) (g : W → P → Q)
    (w : ℕ → W) (p : ℕ → P) (n : ℕ) :
    ∃! pNext : P,
      IsImExDAEConstraintStep M A.toLinearMap g w (Function.update p (n + s) pNext) n := by
  let wHist : Fin s → W := fun j ↦ w (n + j)
  let pHist : Fin s → P := fun j ↦ p (n + j)
  let rhs : Q := ∑ j : Fin s, M.c j.castSucc • A (pHist j) +
    ∑ j : Fin s, M.b j • (g (wHist j) (pHist j) - A (pHist j))
  have hiff : ∀ pNext : P,
      IsImExDAEConstraintStep M A.toLinearMap g w (Function.update p (n + s) pNext) n ↔
        pNext = imexDAEConstraintSolve M A g wHist pHist := by
    intro pNext
    rw [isImExDAEConstraintStep_iff, Fin.sum_univ_castSucc]
    have hsum_cast : (∑ j : Fin s, M.c j.castSucc •
        A.toLinearMap (Function.update p (n + s) pNext (n + (j.castSucc : ℕ)))) =
        ∑ j : Fin s, M.c j.castSucc • A (pHist j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_castSucc, Function.update_of_ne (by have := j.isLt; omega) pNext p]; rfl
    have hsum_b : (∑ j : Fin s, M.b j •
        (g (w (n + j)) (Function.update p (n + s) pNext (n + j)) -
          A.toLinearMap (Function.update p (n + s) pNext (n + j)))) =
        ∑ j : Fin s, M.b j • (g (wHist j) (pHist j) - A (pHist j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Function.update_of_ne (by have := j.isLt; omega) pNext p]; rfl
    have hlast : A.toLinearMap (Function.update p (n + s) pNext (n + (Fin.last s : ℕ))) =
        A pNext := by
      change A (Function.update p (n + s) pNext (n + s)) = A pNext
      rw [Function.update_self]
    rw [hsum_cast, hsum_b, hlast]
    have hlin : (0 = (∑ j : Fin s, M.c j.castSucc • A (pHist j)) + M.c (Fin.last s) • A pNext +
        ∑ j : Fin s, M.b j • (g (wHist j) (pHist j) - A (pHist j))) ↔
        M.c (Fin.last s) • A pNext = -rhs := by
      dsimp [rhs]
      exact ⟨fun h ↦ eq_neg_of_add_eq_zero_left (by abel_nf at h ⊢; exact h.symm),
        fun h ↦ by
          have h0 : M.c (Fin.last s) • A pNext + rhs = 0 := add_eq_zero_iff_eq_neg.mpr h
          dsimp [rhs] at h0; abel_nf at h0 ⊢; exact h0.symm⟩
    rw [hlin, imexDAEConstraintSolve_def]
    constructor
    · intro h
      have hAp : A pNext = -(M.c (Fin.last s))⁻¹ • rhs := by
        calc A pNext = (M.c (Fin.last s))⁻¹ • (M.c (Fin.last s) • A pNext) := by
              rw [smul_smul, inv_mul_cancel₀ hcs, one_smul]
          _ = -(M.c (Fin.last s))⁻¹ • rhs := by rw [h, smul_neg, neg_smul]
      calc pNext = A.symm (A pNext) := (A.symm_apply_apply pNext).symm
        _ = -(M.c (Fin.last s))⁻¹ • A.symm rhs := by rw [hAp, map_smul, neg_smul]
    · rintro rfl
      rw [map_smul, A.apply_symm_apply, smul_smul]
      have hmul : M.c (Fin.last s) * -(M.c (Fin.last s))⁻¹ = -1 := by field_simp [hcs]
      rw [hmul, neg_one_smul]
  exact ⟨imexDAEConstraintSolve M A g wHist pHist, (hiff _).mpr rfl, fun y hy ↦ (hiff y).mp hy⟩

/-- Linearly implicit `s`-step discretization of the Serre-Green-Naghdi constraint system with
constant-coefficient elliptic preconditioner `A_op`. -/
def IsSGNImExStep {s : ℕ} {Eta Vel : Type*} [AddCommGroup Eta] [Module ℝ Eta]
    [AddCommGroup Vel] [Module ℝ Vel] (M : ImExMultistepCoeffs s) (h : Eta)
    (massRhs : Eta → Vel → Eta) (momRhs : Eta → Eta → Vel → Vel)
    (A_op : Vel →ₗ[ℝ] Vel) (G_op : Eta → (Vel →ₗ[ℝ] Vel)) (Δt : ℝ)
    (η ζ : ℕ → Eta) (u U : ℕ → Vel) (n : ℕ) : Prop :=
  (∀ j : Fin (s + 1), ζ (n + j) = η (n + j) - h) ∧
  (1 / Δt) • ∑ j : Fin (s + 1), M.a j • η (n + j) =
    ∑ j : Fin s, M.b j • massRhs (η (n + j)) (u (n + j)) ∧
  (1 / Δt) • ∑ j : Fin (s + 1), M.a j • U (n + j) =
    ∑ j : Fin s, M.b j • momRhs (η (n + j)) (ζ (n + j)) (u (n + j)) ∧
  ∑ j : Fin (s + 1), M.c j • A_op (u (n + j)) =
    ∑ j : Fin s, M.b j • (A_op (u (n + j)) - G_op (η (n + j)) (u (n + j)) + U (n + j))

@[simp] theorem isSGNImExStep_iff {s : ℕ} {Eta Vel : Type*} [AddCommGroup Eta] [Module ℝ Eta]
    [AddCommGroup Vel] [Module ℝ Vel] {M : ImExMultistepCoeffs s} {h : Eta}
    {massRhs : Eta → Vel → Eta} {momRhs : Eta → Eta → Vel → Vel}
    {A_op : Vel →ₗ[ℝ] Vel} {G_op : Eta → (Vel →ₗ[ℝ] Vel)} {Δt : ℝ}
    {η ζ : ℕ → Eta} {u U : ℕ → Vel} {n : ℕ} :
    IsSGNImExStep M h massRhs momRhs A_op G_op Δt η ζ u U n ↔
      (∀ j : Fin (s + 1), ζ (n + j) = η (n + j) - h) ∧
        (1 / Δt) • ∑ j : Fin (s + 1), M.a j • η (n + j) =
          ∑ j : Fin s, M.b j • massRhs (η (n + j)) (u (n + j)) ∧
        (1 / Δt) • ∑ j : Fin (s + 1), M.a j • U (n + j) =
          ∑ j : Fin s, M.b j • momRhs (η (n + j)) (ζ (n + j)) (u (n + j)) ∧
        ∑ j : Fin (s + 1), M.c j • A_op (u (n + j)) =
          ∑ j : Fin s, M.b j •
            (A_op (u (n + j)) - G_op (η (n + j)) (u (n + j)) + U (n + j)) := by rfl

/-- Equivalence between the linearly implicit Serre-Green-Naghdi scheme and `IsImExDAEStep` on the
product differential space `Eta × Vel` with constraint `g((η, U), u) = G_op η u - U`. -/
theorem isSGNImExStep_iff_isImExDAEStep {s : ℕ} {Eta Vel : Type*} [AddCommGroup Eta]
    [Module ℝ Eta] [AddCommGroup Vel] [Module ℝ Vel] (M : ImExMultistepCoeffs s) (h : Eta)
    (massRhs : Eta → Vel → Eta) (momRhs : Eta → Eta → Vel → Vel)
    (A_op : Vel →ₗ[ℝ] Vel) (G_op : Eta → (Vel →ₗ[ℝ] Vel)) (Δt : ℝ)
    (η ζ : ℕ → Eta) (u U : ℕ → Vel) (n : ℕ) :
    IsSGNImExStep M h massRhs momRhs A_op G_op Δt η ζ u U n ↔
      (∀ j : Fin (s + 1), ζ (n + j) = η (n + j) - h) ∧
        IsImExDAEStep M A_op
          (fun w v ↦ (massRhs w.1 v, momRhs w.1 (w.1 - h) v))
          (fun w v ↦ G_op w.1 v - w.2) Δt (fun m ↦ (η m, U m)) u n := by
  rw [isSGNImExStep_iff, isImExDAEStep_iff, isImExDAEConstraintStep_iff]
  have hsum_neg : (∑ j : Fin s, M.b j • (G_op (η (n + j)) (u (n + j)) - U (n + j) -
      A_op (u (n + j)))) =
      -(∑ j : Fin s, M.b j • (A_op (u (n + j)) - G_op (η (n + j)) (u (n + j)) + U (n + j))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_neg]; congr 1; abel
  constructor
  · rintro ⟨hζ, hη, hU, hA⟩
    refine ⟨hζ, ⟨Prod.ext ?_ ?_, ?_⟩⟩
    · simpa [fst_finset_sum] using hη
    · have hζ' : ∀ j : Fin s, ζ (n + j) = η (n + j) - h := fun j ↦ hζ j.castSucc
      simpa [snd_finset_sum, hζ'] using hU
    · change 0 = (∑ j : Fin (s + 1), M.c j • A_op (u (n + j))) +
        ∑ j : Fin s, M.b j • (G_op (η (n + j)) (u (n + j)) - U (n + j) - A_op (u (n + j)))
      rw [hsum_neg, hA]; abel
  · rintro ⟨hζ, ⟨hw, hA⟩⟩
    have hη : (1 / Δt) • ∑ j : Fin (s + 1), M.a j • η (n + j) =
        ∑ j : Fin s, M.b j • massRhs (η (n + j)) (u (n + j)) := by
      simpa [fst_finset_sum] using congr_arg Prod.fst hw
    have hU : (1 / Δt) • ∑ j : Fin (s + 1), M.a j • U (n + j) =
        ∑ j : Fin s, M.b j • momRhs (η (n + j)) (ζ (n + j)) (u (n + j)) := by
      have hζ' : ∀ j : Fin s, η (n + j) - h = ζ (n + j) := fun j ↦ (hζ j.castSucc).symm
      simpa [snd_finset_sum, hζ'] using congr_arg Prod.snd hw
    refine ⟨hζ, hη, hU, ?_⟩
    change 0 = (∑ j : Fin (s + 1), M.c j • A_op (u (n + j))) +
      ∑ j : Fin s, M.b j • (G_op (η (n + j)) (u (n + j)) - U (n + j) - A_op (u (n + j))) at hA
    rw [hsum_neg] at hA
    exact sub_eq_zero.mp (by abel_nf at hA ⊢; exact hA.symm)

/-- Singularly perturbed ImEx multistep discretization of `ε p_t = A p + (g(w, p) - A p)` with
perturbation parameter `ε : ℝ` and step size `Δt : ℝ`. -/
def IsSingularImExConstraintStep {s : ℕ} {W P : Type*} [AddCommGroup P] [Module ℝ P]
    (M : ImExMultistepCoeffs s) (A : P →ₗ[ℝ] P) (g : W → P → P) (ε Δt : ℝ)
    (w : ℕ → W) (p : ℕ → P) (n : ℕ) : Prop :=
  (ε / Δt) • ∑ j : Fin (s + 1), M.a j • p (n + j) =
    ∑ j : Fin (s + 1), M.c j • A (p (n + j)) +
      ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A (p (n + j)))
@[simp] theorem isSingularImExConstraintStep_iff {s : ℕ} {W P : Type*} [AddCommGroup P]
    [Module ℝ P] {M : ImExMultistepCoeffs s} {A : P →ₗ[ℝ] P} {g : W → P → P} {ε Δt : ℝ}
    {w : ℕ → W} {p : ℕ → P} {n : ℕ} :
    IsSingularImExConstraintStep M A g ε Δt w p n ↔
      (ε / Δt) • ∑ j : Fin (s + 1), M.a j • p (n + j) =
        ∑ j : Fin (s + 1), M.c j • A (p (n + j)) +
          ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A (p (n + j))) := by rfl

/-- At `ε = 0`, the singularly perturbed ImEx constraint step coincides identically with the
linearly implicit DAE constraint step `IsImExDAEConstraintStep`. -/
theorem isSingularImExConstraintStep_zero_iff {s : ℕ} {W P : Type*} [AddCommGroup P]
    [Module ℝ P] (M : ImExMultistepCoeffs s) (A : P →ₗ[ℝ] P) (g : W → P → P) (Δt : ℝ)
    (w : ℕ → W) (p : ℕ → P) (n : ℕ) :
    IsSingularImExConstraintStep M A g 0 Δt w p n ↔ IsImExDAEConstraintStep M A g w p n := by
  rw [isSingularImExConstraintStep_iff, isImExDAEConstraintStep_iff, zero_div, zero_smul]

/-- Implicit step matrix `((ε / Δt) a_s) I - c_s A` governing `p(n + s)` in the singularly
perturbed ImEx scheme. -/
noncomputable def singularImExStepMatrix {s m : ℕ} (M : ImExMultistepCoeffs s)
    (A : Matrix (Fin m) (Fin m) ℝ) (ε Δt : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ((ε / Δt) * M.a (Fin.last s)) • (1 : Matrix (Fin m) (Fin m) ℝ) - M.c (Fin.last s) • A
theorem singularImExStepMatrix_def {s m : ℕ} (M : ImExMultistepCoeffs s)
    (A : Matrix (Fin m) (Fin m) ℝ) (ε Δt : ℝ) :
    singularImExStepMatrix M A ε Δt =
      ((ε / Δt) * M.a (Fin.last s)) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        M.c (Fin.last s) • A := by rfl

/-- Matrix-form solution formula `(singularImExStepMatrix M A ε Δt)⁻¹ *ᵥ rhs(ε)` for the next
iterate `p(n + s)` of the singularly perturbed ImEx scheme. -/
noncomputable def singularImExMatrixSolve {s m : ℕ} {W : Type*} (M : ImExMultistepCoeffs s)
    (A : Matrix (Fin m) (Fin m) ℝ) (g : W → (Fin m → ℝ) → (Fin m → ℝ)) (ε Δt : ℝ)
    (w : ℕ → W) (p : ℕ → (Fin m → ℝ)) (n : ℕ) : Fin m → ℝ :=
  (singularImExStepMatrix M A ε Δt)⁻¹ *ᵥ
    (∑ j : Fin s, M.c j.castSucc • (A *ᵥ p (n + j)) +
      ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A *ᵥ p (n + j)) -
      (ε / Δt) • ∑ j : Fin s, M.a j.castSucc • p (n + j))
theorem singularImExMatrixSolve_def {s m : ℕ} {W : Type*} (M : ImExMultistepCoeffs s)
    (A : Matrix (Fin m) (Fin m) ℝ) (g : W → (Fin m → ℝ) → (Fin m → ℝ)) (ε Δt : ℝ)
    (w : ℕ → W) (p : ℕ → (Fin m → ℝ)) (n : ℕ) :
    singularImExMatrixSolve M A g ε Δt w p n =
      (singularImExStepMatrix M A ε Δt)⁻¹ *ᵥ
        (∑ j : Fin s, M.c j.castSucc • (A *ᵥ p (n + j)) +
          ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A *ᵥ p (n + j)) -
          (ε / Δt) • ∑ j : Fin s, M.a j.castSucc • p (n + j)) := by rfl

/-- Singular-perturbation justification of the linearly implicit DAE step: for `Δt > 0`,
`M.c (Fin.last s) ≠ 0`, and invertible `A`, (1) the divided step coincides with the un-divided
singular ODE multistep equation, (2) `singularImExStepMatrix M A ε Δt` is invertible in a
neighborhood of `ε = 0` where `singularImExMatrixSolve` is the unique step solution, and
(3) as `ε → 0`, the unique singular-perturbation step solution converges to the `ε = 0` linearly
implicit DAE step solution. -/
theorem singularImEx_step_tendsto_zero {s m : ℕ} {W : Type*} (M : ImExMultistepCoeffs s)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) (hcs : M.c (Fin.last s) ≠ 0)
    (g : W → (Fin m → ℝ) → (Fin m → ℝ)) {Δt : ℝ} (hΔt : 0 < Δt)
    (w : ℕ → W) (p : ℕ → (Fin m → ℝ)) (n : ℕ) :
    (∀ ε : ℝ, IsSingularImExConstraintStep M A.mulVecLin g ε Δt w p n ↔
      ε • ∑ j : Fin (s + 1), M.a j • p (n + j) =
        Δt • (∑ j : Fin (s + 1), M.c j • (A *ᵥ p (n + j)) +
          ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A *ᵥ p (n + j)))) ∧
    (∀ᶠ ε in nhds (0 : ℝ), IsUnit (singularImExStepMatrix M A ε Δt) ∧
      ∀ pNext : Fin m → ℝ,
        IsSingularImExConstraintStep M A.mulVecLin g ε Δt w (Function.update p (n + s) pNext) n ↔
          pNext = singularImExMatrixSolve M A g ε Δt w p n) ∧
    IsImExDAEConstraintStep M A.mulVecLin g w
      (Function.update p (n + s) (singularImExMatrixSolve M A g 0 Δt w p n)) n ∧
    Filter.Tendsto (fun ε : ℝ ↦ singularImExMatrixSolve M A g ε Δt w p n)
      (nhds 0) (nhds (singularImExMatrixSolve M A g 0 Δt w p n)) := by
  have hΔt_ne : Δt ≠ 0 := hΔt.ne'
  have hdiv_iff : ∀ ε : ℝ, IsSingularImExConstraintStep M A.mulVecLin g ε Δt w p n ↔
      ε • ∑ j : Fin (s + 1), M.a j • p (n + j) =
        Δt • (∑ j : Fin (s + 1), M.c j • (A *ᵥ p (n + j)) +
          ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A *ᵥ p (n + j))) := by
    intro ε; rw [isSingularImExConstraintStep_iff]; simp only [Matrix.mulVecLin_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc ε • ∑ j : Fin (s + 1), M.a j • p (n + j)
          = Δt • ((ε / Δt) • ∑ j : Fin (s + 1), M.a j • p (n + j)) := by
              rw [smul_smul, mul_div_cancel₀ _ hΔt_ne]
        _ = _ := by rw [h]
    · calc (ε / Δt) • ∑ j : Fin (s + 1), M.a j • p (n + j)
          = Δt⁻¹ • (ε • ∑ j : Fin (s + 1), M.a j • p (n + j)) := by
              rw [smul_smul, div_eq_inv_mul]
        _ = _ := by rw [h, smul_smul, inv_mul_cancel₀ hΔt_ne, one_smul]
  have hS0_eq : singularImExStepMatrix M A 0 Δt = (-M.c (Fin.last s)) • A := by
    simp [singularImExStepMatrix_def, neg_smul]
  have hS0_unit : IsUnit (singularImExStepMatrix M A 0 Δt) := by
    rw [hS0_eq]
    have hc_unit : IsUnit (-M.c (Fin.last s)) := isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hcs)
    rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
    rw [Matrix.det_smul]; exact (hc_unit.pow _).mul hA
  have hS_cont : Continuous (fun ε : ℝ ↦ singularImExStepMatrix M A ε Δt) := by
    simp only [singularImExStepMatrix_def]; fun_prop
  have hdet0_ne : (singularImExStepMatrix M A 0 Δt).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hS0_unit).ne_zero
  have hev_unit : ∀ᶠ ε in nhds (0 : ℝ), IsUnit (singularImExStepMatrix M A ε Δt) := by
    have hdet_cont : Continuous (fun ε : ℝ ↦ (singularImExStepMatrix M A ε Δt).det) :=
      hS_cont.matrix_det
    exact (hdet_cont.continuousAt.eventually_ne hdet0_ne).mono fun ε hne ↦
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  have hsolve_iff : ∀ ε : ℝ, IsUnit (singularImExStepMatrix M A ε Δt) → ∀ pNext : Fin m → ℝ,
      IsSingularImExConstraintStep M A.mulVecLin g ε Δt w (Function.update p (n + s) pNext) n ↔
        pNext = singularImExMatrixSolve M A g ε Δt w p n := by
    intro ε hunit pNext
    rw [isSingularImExConstraintStep_iff, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum_a : (∑ j : Fin s, M.a j.castSucc •
        Function.update p (n + s) pNext (n + (j.castSucc : ℕ))) =
        ∑ j : Fin s, M.a j.castSucc • p (n + j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_castSucc, Function.update_of_ne (by have := j.isLt; omega) pNext p]
    have hsum_c : (∑ j : Fin s, M.c j.castSucc •
        A.mulVecLin (Function.update p (n + s) pNext (n + (j.castSucc : ℕ)))) =
        ∑ j : Fin s, M.c j.castSucc • (A *ᵥ p (n + j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_castSucc, Function.update_of_ne (by have := j.isLt; omega) pNext p]; rfl
    have hsum_b : (∑ j : Fin s, M.b j •
        (g (w (n + j)) (Function.update p (n + s) pNext (n + j)) -
          A.mulVecLin (Function.update p (n + s) pNext (n + j)))) =
        ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A *ᵥ p (n + j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Function.update_of_ne (by have := j.isLt; omega) pNext p]; rfl
    have hlast_p : Function.update p (n + s) pNext (n + (Fin.last s : ℕ)) = pNext := by
      change Function.update p (n + s) pNext (n + s) = pNext
      rw [Function.update_self]
    rw [hsum_a, hsum_c, hsum_b, hlast_p, smul_add]
    simp only [Matrix.mulVecLin_apply]
    let S := singularImExStepMatrix M A ε Δt
    let rhs := ∑ j : Fin s, M.c j.castSucc • (A *ᵥ p (n + j)) +
      ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A *ᵥ p (n + j)) -
      (ε / Δt) • ∑ j : Fin s, M.a j.castSucc • p (n + j)
    have hSp : S *ᵥ pNext = (ε / Δt) • (M.a (Fin.last s) • pNext) -
        M.c (Fin.last s) • (A *ᵥ pNext) := by
      simp [S, singularImExStepMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, smul_smul]
    have halg : ((ε / Δt) • ∑ j : Fin s, M.a j.castSucc • p (n + j) +
          (ε / Δt) • M.a (Fin.last s) • pNext =
        ((∑ j : Fin s, M.c j.castSucc • (A *ᵥ p (n + j))) + M.c (Fin.last s) • (A *ᵥ pNext)) +
          ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A *ᵥ p (n + j))) ↔
        S *ᵥ pNext = rhs := by
      rw [hSp]; dsimp [rhs]
      exact ⟨fun h ↦ funext fun i ↦ by
          have hi := congr_fun h i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith,
        fun h ↦ funext fun i ↦ by
          have hi := congr_fun h i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith⟩
    have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hunit
    have hsol_eq : singularImExMatrixSolve M A g ε Δt w p n = S⁻¹ *ᵥ rhs := by
      rw [singularImExMatrixSolve_def]
    rw [halg, hsol_eq]
    exact ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec],
      fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩
  have h0_dae : IsImExDAEConstraintStep M A.mulVecLin g w
      (Function.update p (n + s) (singularImExMatrixSolve M A g 0 Δt w p n)) n := by
    rw [← isSingularImExConstraintStep_zero_iff (Δt := Δt)]
    exact (hsolve_iff 0 hS0_unit _).mpr rfl
  have hrhs_cont : Continuous (fun ε : ℝ ↦
      ∑ j : Fin s, M.c j.castSucc • (A *ᵥ p (n + j)) +
        ∑ j : Fin s, M.b j • (g (w (n + j)) (p (n + j)) - A *ᵥ p (n + j)) -
        (ε / Δt) • ∑ j : Fin s, M.a j.castSucc • p (n + j)) := by fun_prop
  have hcont_solve : ContinuousAt (fun ε : ℝ ↦ singularImExMatrixSolve M A g ε Δt w p n) 0 := by
    rw [continuousAt_pi]
    intro i
    simp only [singularImExMatrixSolve_def, Matrix.mulVec, dotProduct]
    refine Finset.induction_on Finset.univ (by simpa using continuousAt_const) fun k s hks ih ↦ ?_
    simp only [Finset.sum_insert hks]
    exact ((ContinuousAt.matrix_inv_apply hS_cont.continuousAt hdet0_ne i k).mul
      ((continuous_apply k).comp hrhs_cont).continuousAt).add ih
  exact ⟨hdiv_iff, hev_unit.mono fun ε hε ↦ ⟨hε, hsolve_iff ε hε⟩, h0_dae, hcont_solve.tendsto⟩

/-- Ascher-Ruuth-Wetton order-`p` consistency conditions for an `s`-step linearly implicit (ImEx)
multistep coefficient triple `(a, b, c)` at target node `s`: order-`p` differential consistency of
`(a, b)` together with order-`p` polynomial extrapolation at `j = s` for both `c` and `b`. -/
def IsImExConsistentOfOrder {s : ℕ} (M : ImExMultistepCoeffs s) (p : ℕ) : Prop :=
  (∑ j : Fin (s + 1), M.a j = 0) ∧
  (∀ q : ℕ, 1 ≤ q → q ≤ p →
    ∑ j : Fin (s + 1), M.a j * ((j : ℕ) : ℝ) ^ q =
      (q : ℝ) * ∑ j : Fin s, M.b j * ((j : ℕ) : ℝ) ^ (q - 1)) ∧
  (∀ q : ℕ, q < p → ∑ j : Fin (s + 1), M.c j * ((j : ℕ) : ℝ) ^ q = (s : ℝ) ^ q) ∧
  (∀ q : ℕ, q < p → ∑ j : Fin s, M.b j * ((j : ℕ) : ℝ) ^ q = (s : ℝ) ^ q)

@[simp] theorem isImExConsistentOfOrder_iff {s : ℕ} {M : ImExMultistepCoeffs s} {p : ℕ} :
    IsImExConsistentOfOrder M p ↔
      (∑ j : Fin (s + 1), M.a j = 0) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ p →
          ∑ j : Fin (s + 1), M.a j * ((j : ℕ) : ℝ) ^ q =
            (q : ℝ) * ∑ j : Fin s, M.b j * ((j : ℕ) : ℝ) ^ (q - 1)) ∧
        (∀ q : ℕ, q < p → ∑ j : Fin (s + 1), M.c j * ((j : ℕ) : ℝ) ^ q = (s : ℝ) ^ q) ∧
        (∀ q : ℕ, q < p → ∑ j : Fin s, M.b j * ((j : ℕ) : ℝ) ^ q = (s : ℝ) ^ q) := by rfl

/-- Stationary operator-splitting equivalence: for any ImEx coefficient triple consistent of
order `p ≥ 1`, `IsImExDAEConstraintStep` at a constant state `(w₀, p₀)` is equivalent to the
split constraint `A p₀ - A p₀ + g(w₀, p₀) = 0` and `g(w₀, p₀) = 0`. -/
theorem isImExDAEConstraintStep_const_iff {s p : ℕ} {W P Q : Type*} [AddCommGroup P]
    [Module ℝ P] [AddCommGroup Q] [Module ℝ Q] {M : ImExMultistepCoeffs s}
    (hcons : IsImExConsistentOfOrder M p) (hp : 1 ≤ p) (A : P →ₗ[ℝ] Q) (g : W → P → Q)
    (w₀ : W) (p₀ : P) (n : ℕ) :
    IsImExDAEConstraintStep M A g (fun _ ↦ w₀) (fun _ ↦ p₀) n ↔
      A p₀ - A p₀ + g w₀ p₀ = 0 ∧ g w₀ p₀ = 0 := by
  have hc1 : ∑ j : Fin (s + 1), M.c j = 1 := by simpa using hcons.2.2.1 0 hp
  have hb1 : ∑ j : Fin s, M.b j = 1 := by simpa using hcons.2.2.2 0 hp
  have h1 : A p₀ + (g w₀ p₀ - A p₀) = g w₀ p₀ := by abel
  have h2 : A p₀ - A p₀ + g w₀ p₀ = g w₀ p₀ := by abel
  rw [isImExDAEConstraintStep_iff, ← Finset.sum_smul, ← Finset.sum_smul, hc1, hb1,
    one_smul, one_smul, h1, h2, eq_comm, and_self]

/-- `sbdf1Coeffs` satisfies the ImEx consistency conditions of order 1. -/
theorem isImExConsistentOfOrder_sbdf1 : IsImExConsistentOfOrder sbdf1Coeffs 1 := by
  rw [isImExConsistentOfOrder_iff]
  refine ⟨by simp [Fin.sum_univ_two], fun q hq1 hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · interval_cases q; simp [Fin.sum_univ_two]
  · interval_cases q; simp [Fin.sum_univ_two]
  · interval_cases q; simp

/-- `sbdf1Coeffs` is not ImEx-consistent of order 2. -/
theorem not_isImExConsistentOfOrder_two_sbdf1 : ¬ IsImExConsistentOfOrder sbdf1Coeffs 2 := by
  rw [isImExConsistentOfOrder_iff]; rintro ⟨_, _, _, hb⟩
  have h1 := hb 1 (by decide); simp at h1

/-- `sbdf2Coeffs` satisfies the ImEx consistency conditions of order 2. -/
theorem isImExConsistentOfOrder_sbdf2 : IsImExConsistentOfOrder sbdf2Coeffs 2 := by
  rw [isImExConsistentOfOrder_iff]
  refine ⟨by simp [Fin.sum_univ_three]; norm_num, fun q hq1 hq ↦ ?_,
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · interval_cases q <;> (simp [Fin.sum_univ_three, Fin.sum_univ_two]; norm_num)
  · interval_cases q <;> simp [Fin.sum_univ_three]
  · interval_cases q <;> norm_num [Fin.sum_univ_two, sbdf2Coeffs_b_0, sbdf2Coeffs_b_1]

/-- `sbdf2Coeffs` is not ImEx-consistent of order 3. -/
theorem not_isImExConsistentOfOrder_three_sbdf2 : ¬ IsImExConsistentOfOrder sbdf2Coeffs 3 := by
  rw [isImExConsistentOfOrder_iff]; rintro ⟨_, _, _, hb⟩
  have h2 := hb 2 (by decide); simp [Fin.sum_univ_two] at h2; norm_num at h2

/-- `sbdf3Coeffs` satisfies the ImEx consistency conditions of order 3. -/
theorem isImExConsistentOfOrder_sbdf3 : IsImExConsistentOfOrder sbdf3Coeffs 3 := by
  rw [isImExConsistentOfOrder_iff]
  refine ⟨by simp [Fin.sum_univ_four]; norm_num, fun q hq1 hq ↦ ?_,
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · interval_cases q <;> (simp [Fin.sum_univ_four, Fin.sum_univ_three]; norm_num)
  · interval_cases q <;> simp [Fin.sum_univ_four]
  · interval_cases q <;>
      norm_num [Fin.sum_univ_three, sbdf3Coeffs_b_0, sbdf3Coeffs_b_1, sbdf3Coeffs_b_2]

/-- `sbdf3Coeffs` is not ImEx-consistent of order 4. -/
theorem not_isImExConsistentOfOrder_four_sbdf3 : ¬ IsImExConsistentOfOrder sbdf3Coeffs 4 := by
  rw [isImExConsistentOfOrder_iff]; rintro ⟨_, _, _, hb⟩
  have h3 := hb 3 (by decide); simp [Fin.sum_univ_three] at h3; norm_num at h3

/-! ## Section 4: Generating Polynomials and Zero-Stability Definitions -/

/-- Differential multistep generating polynomial `a(z) = ∑_{j=0}^s a_j z^j`. -/
noncomputable def coeffPolyA {s : ℕ} (M : ImExMultistepCoeffs s) : ℝ[X] :=
  ∑ j : Fin (s + 1), C (M.a j) * X ^ (j : ℕ)
theorem coeffPolyA_def {s : ℕ} (M : ImExMultistepCoeffs s) :
    coeffPolyA M = ∑ j : Fin (s + 1), C (M.a j) * X ^ (j : ℕ) := by rfl

/-- Explicit extrapolation generating polynomial `b(z) = ∑_{j=0}^{s-1} b_j z^j`. -/
noncomputable def coeffPolyB {s : ℕ} (M : ImExMultistepCoeffs s) : ℝ[X] :=
  ∑ j : Fin s, C (M.b j) * X ^ (j : ℕ)
theorem coeffPolyB_def {s : ℕ} (M : ImExMultistepCoeffs s) :
    coeffPolyB M = ∑ j : Fin s, C (M.b j) * X ^ (j : ℕ) := by rfl

/-- Implicit constraint generating polynomial `c(z) = ∑_{j=0}^s c_j z^j`. -/
noncomputable def coeffPolyC {s : ℕ} (M : ImExMultistepCoeffs s) : ℝ[X] :=
  ∑ j : Fin (s + 1), C (M.c j) * X ^ (j : ℕ)
theorem coeffPolyC_def {s : ℕ} (M : ImExMultistepCoeffs s) :
    coeffPolyC M = ∑ j : Fin (s + 1), C (M.c j) * X ^ (j : ℕ) := by rfl

private theorem coeff_fin_sum {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n, C (v i) * X ^ (i : ℕ)).coeff (j : ℕ) = v j := by
  rw [Polynomial.finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [show (j : ℕ) ≠ (i : ℕ) from fun h ↦ hi (Fin.ext h.symm)]
  · intro h; exact (h (Finset.mem_univ j)).elim

private theorem coeff_fin_sum_of_ge {n m : ℕ} (v : Fin n → ℝ) (hm : n ≤ m) :
    (∑ i : Fin n, C (v i) * X ^ (i : ℕ)).coeff m = 0 := by
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ ↦ by
    simp [coeff_C_mul, coeff_X_pow, show m ≠ (i : ℕ) by have := i.isLt; omega]

/-- Degree-`j` coefficient of `coeffPolyA M` for `j : Fin (s + 1)`. -/
@[simp] theorem coeff_coeffPolyA {s : ℕ} (M : ImExMultistepCoeffs s) (j : Fin (s + 1)) :
    (coeffPolyA M).coeff (j : ℕ) = M.a j := coeff_fin_sum M.a j
/-- Vanishing of coefficients of `coeffPolyA M` above degree `s`. -/
theorem coeff_coeffPolyA_of_gt {s m : ℕ} (M : ImExMultistepCoeffs s) (hm : s < m) :
    (coeffPolyA M).coeff m = 0 := coeff_fin_sum_of_ge M.a hm
/-- Degree-`j` coefficient of `coeffPolyB M` for `j : Fin s`. -/
@[simp] theorem coeff_coeffPolyB {s : ℕ} (M : ImExMultistepCoeffs s) (j : Fin s) :
    (coeffPolyB M).coeff (j : ℕ) = M.b j := coeff_fin_sum M.b j
/-- Vanishing of coefficients of `coeffPolyB M` from degree `s` upward. -/
theorem coeff_coeffPolyB_of_ge {s m : ℕ} (M : ImExMultistepCoeffs s) (hm : s ≤ m) :
    (coeffPolyB M).coeff m = 0 := coeff_fin_sum_of_ge M.b hm
/-- Degree-`j` coefficient of `coeffPolyC M` for `j : Fin (s + 1)`. -/
@[simp] theorem coeff_coeffPolyC {s : ℕ} (M : ImExMultistepCoeffs s) (j : Fin (s + 1)) :
    (coeffPolyC M).coeff (j : ℕ) = M.c j := coeff_fin_sum M.c j
/-- Vanishing of coefficients of `coeffPolyC M` above degree `s`. -/
theorem coeff_coeffPolyC_of_gt {s m : ℕ} (M : ImExMultistepCoeffs s) (hm : s < m) :
    (coeffPolyC M).coeff m = 0 := coeff_fin_sum_of_ge M.c hm

/-- Complex evaluation of `coeffPolyA M`. -/
@[simp] theorem aeval_coeffPolyA {s : ℕ} (M : ImExMultistepCoeffs s) (z : ℂ) :
    aeval z (coeffPolyA M) = ∑ j : Fin (s + 1), (M.a j : ℂ) * z ^ (j : ℕ) := by
  simp [coeffPolyA_def, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
/-- Complex evaluation of `coeffPolyB M`. -/
@[simp] theorem aeval_coeffPolyB {s : ℕ} (M : ImExMultistepCoeffs s) (z : ℂ) :
    aeval z (coeffPolyB M) = ∑ j : Fin s, (M.b j : ℂ) * z ^ (j : ℕ) := by
  simp [coeffPolyB_def, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
/-- Complex evaluation of `coeffPolyC M`. -/
@[simp] theorem aeval_coeffPolyC {s : ℕ} (M : ImExMultistepCoeffs s) (z : ℂ) :
    aeval z (coeffPolyC M) = ∑ j : Fin (s + 1), (M.c j : ℂ) * z ^ (j : ℕ) := by
  simp [coeffPolyC_def, Algebra.algebraMap_eq_smul_one, Complex.real_smul]

/-- `coeffPolyA sbdf1Coeffs` coincides with the unnormalized 1-step BDF generating polynomial. -/
theorem coeffPolyA_sbdf1_eq_bdfUnnormRho :
    coeffPolyA sbdf1Coeffs = LinearMultistep.bdfUnnormRho 1 := by
  apply Polynomial.funext; intro x
  simp [coeffPolyA_def, Fin.sum_univ_two, LinearMultistep.bdfUnnormRho_def]; ring

/-- `coeffPolyA sbdf2Coeffs` coincides with the unnormalized 2-step BDF generating polynomial. -/
theorem coeffPolyA_sbdf2_eq_bdfUnnormRho :
    coeffPolyA sbdf2Coeffs = LinearMultistep.bdfUnnormRho 2 := by
  apply Polynomial.funext; intro x
  simp [coeffPolyA_def, Fin.sum_univ_three, LinearMultistep.bdfUnnormRho_def,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]; ring

/-- `coeffPolyA sbdf3Coeffs` coincides with the unnormalized 3-step BDF generating polynomial. -/
theorem coeffPolyA_sbdf3_eq_bdfUnnormRho :
    coeffPolyA sbdf3Coeffs = LinearMultistep.bdfUnnormRho 3 := by
  apply Polynomial.funext; intro x
  simp [coeffPolyA_def, Fin.sum_univ_four, LinearMultistep.bdfUnnormRho_def,
    show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]; ring

/-- `coeffPolyA sbdf1Coeffs` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_coeffPolyA_sbdf1 :
    LinearMultistep.SatisfiesDahlquistRootCondition (coeffPolyA sbdf1Coeffs) := by
  intro ζ hζ
  have hev : aeval ζ (coeffPolyA sbdf1Coeffs) = ζ - 1 := by simp [Fin.sum_univ_two]; ring
  rw [hev] at hζ; rcases sub_eq_zero.mp hζ with rfl
  exact ⟨by simp, fun _ ↦ by simp [coeffPolyA_def, Fin.sum_univ_two, derivative_add]⟩

/-- `coeffPolyA sbdf2Coeffs` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_coeffPolyA_sbdf2 :
    LinearMultistep.SatisfiesDahlquistRootCondition (coeffPolyA sbdf2Coeffs) := by
  intro ζ hζ
  have hev : aeval ζ (coeffPolyA sbdf2Coeffs) = (3 / 2 : ℂ) * (ζ - 1) * (ζ - 1 / 3) := by
    simp [Fin.sum_univ_three]; ring
  have hderiv : aeval ζ (coeffPolyA sbdf2Coeffs).derivative = 3 * ζ - 2 := by
    simp [coeffPolyA_def, Fin.sum_univ_three, derivative_add,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul]; ring
  rw [hev] at hζ
  rcases mul_eq_zero.mp hζ with h1 | h3
  · rcases mul_eq_zero.mp h1 with hc | hlin
    · norm_num at hc
    · rcases sub_eq_zero.mp hlin with rfl
      refine ⟨by simp, fun _ hd ↦ ?_⟩; rw [hderiv] at hd; norm_num at hd
  · rcases sub_eq_zero.mp h3 with rfl; exact ⟨by norm_num, fun h1 ↦ by norm_num at h1⟩

/-- `coeffPolyA sbdf3Coeffs` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_coeffPolyA_sbdf3 :
    LinearMultistep.SatisfiesDahlquistRootCondition (coeffPolyA sbdf3Coeffs) := by
  intro ζ hζ
  have hev : aeval ζ (coeffPolyA sbdf3Coeffs) =
      (1 / 6 : ℂ) * (ζ - 1) * (11 * ζ ^ 2 - 7 * ζ + 2) := by simp [Fin.sum_univ_four]; ring
  have hderiv : aeval ζ (coeffPolyA sbdf3Coeffs).derivative =
      (11 / 2 : ℂ) * ζ ^ 2 - 6 * ζ + 3 / 2 := by
    simp [coeffPolyA_def, Fin.sum_univ_four, derivative_add,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul]; ring
  rw [hev] at hζ
  rcases mul_eq_zero.mp hζ with h1 | hquad
  · rcases mul_eq_zero.mp h1 with hc | hlin
    · norm_num at hc
    · rcases sub_eq_zero.mp hlin with rfl
      refine ⟨by simp, fun _ hd ↦ ?_⟩; rw [hderiv] at hd; norm_num at hd
  · have hlt1 : ‖ζ‖ < 1 := by
      have hre := congr_arg Complex.re hquad; have him := congr_arg Complex.im hquad
      simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im] at hre him; norm_num at hre him
      have hre_val : ζ.re = 7 / 22 := by
        by_cases him0 : ζ.im = 0
        · exfalso; rw [him0, mul_zero, sub_zero] at hre; nlinarith [sq_nonneg (11 * ζ.re - 7 / 2)]
        · linarith [(mul_eq_zero.mp (by linarith : ζ.im * (22 * ζ.re - 7) = 0)).resolve_left him0]
      have hsq_eq : ζ.re ^ 2 + ζ.im ^ 2 = 2 / 11 := by rw [hre_val] at hre ⊢; linarith
      have hnorm_le : ‖ζ‖ ≤ 1 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), Complex.norm_def]
        exact Real.sqrt_le_sqrt (by simp [Complex.normSq_apply, sq]; linarith)
      linarith
    exact ⟨hlt1.le, fun h1 ↦ absurd h1 hlt1.ne⟩

/-- Characteristic polynomial `c(z) - b(z) + λ b(z) ∈ ℂ[X]` governing homogeneous zero-stability
modes for a generalized eigenvalue `λ ∈ ℂ`. -/
noncomputable def charPolyDAE {s : ℕ} (M : ImExMultistepCoeffs s) (lam : ℂ) : ℂ[X] :=
  (coeffPolyC M).map (algebraMap ℝ ℂ) - (coeffPolyB M).map (algebraMap ℝ ℂ) +
    lam • (coeffPolyB M).map (algebraMap ℝ ℂ)

/-- Decomposition `charPolyDAE M lam = c_ℂ(X) - b_ℂ(X) + lam • b_ℂ(X)`. -/
theorem charPolyDAE_eq_sub_add_smul {s : ℕ} (M : ImExMultistepCoeffs s) (lam : ℂ) :
    charPolyDAE M lam = (coeffPolyC M).map (algebraMap ℝ ℂ) -
      (coeffPolyB M).map (algebraMap ℝ ℂ) + lam • (coeffPolyB M).map (algebraMap ℝ ℂ) := by rfl

/-- Complex evaluation formula `(charPolyDAE M lam).eval z = c(z) - b(z) + lam * b(z)`. -/
@[simp] theorem eval_charPolyDAE {s : ℕ} (M : ImExMultistepCoeffs s) (lam z : ℂ) :
    (charPolyDAE M lam).eval z =
      aeval z (coeffPolyC M) - aeval z (coeffPolyB M) + lam * aeval z (coeffPolyB M) := by
  simp [charPolyDAE_eq_sub_add_smul, aeval_def, eval_map]

/-- Lower-degree coefficient `(charPolyDAE M lam).coeff j` for `j : Fin s`. -/
@[simp] theorem coeff_charPolyDAE_castSucc {s : ℕ} (M : ImExMultistepCoeffs s) (lam : ℂ)
    (j : Fin s) :
    (charPolyDAE M lam).coeff (j : ℕ) =
      (M.c j.castSucc : ℂ) - (M.b j : ℂ) + lam * (M.b j : ℂ) := by
  simp only [charPolyDAE_eq_sub_add_smul, coeff_add, coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
    coeff_map, smul_eq_mul]
  rw [show (j : ℕ) = (j.castSucc : ℕ) from rfl, coeff_coeffPolyC]
  simp [coeff_coeffPolyB, Algebra.algebraMap_eq_smul_one, Complex.real_smul]

/-- Degree-`s` coefficient `(charPolyDAE M lam).coeff s = c_s`. -/
@[simp] theorem coeff_charPolyDAE_self {s : ℕ} (M : ImExMultistepCoeffs s) (lam : ℂ) :
    (charPolyDAE M lam).coeff s = (M.c (Fin.last s) : ℂ) := by
  simp only [charPolyDAE_eq_sub_add_smul, coeff_add, coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
    coeff_map, coeff_coeffPolyB_of_ge M le_rfl, map_zero, smul_zero, sub_zero, add_zero]
  exact congr_arg (algebraMap ℝ ℂ) (coeff_coeffPolyC M (Fin.last s))

/-- Vanishing of coefficients of `charPolyDAE M lam` above degree `s`. -/
theorem coeff_charPolyDAE_of_gt {s m : ℕ} (M : ImExMultistepCoeffs s) (lam : ℂ) (hm : s < m) :
    (charPolyDAE M lam).coeff m = 0 := by
  simp [charPolyDAE_eq_sub_add_smul, coeff_coeffPolyC_of_gt M hm,
    coeff_coeffPolyB_of_ge M (le_of_lt hm)]

/-- When `c_s ≠ 0`, `charPolyDAE M lam` has exact `natDegree` equal to `s`. -/
theorem natDegree_charPolyDAE {s : ℕ} (M : ImExMultistepCoeffs s) (lam : ℂ)
    (hcs : M.c (Fin.last s) ≠ 0) :
    (charPolyDAE M lam).natDegree = s := by
  refine le_antisymm
    (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ coeff_charPolyDAE_of_gt M lam hm)
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_charPolyDAE_self]; exact Complex.ofReal_ne_zero.mpr hcs

/-- Zero-stability region `𝒟 ⊆ ℂ` of an `s`-step linearly implicit multistep scheme: the set of
complex parameters `lam` for which every root `z` of `charPolyDAE M lam` satisfies `‖z‖ < 1`. -/
def zeroStabilityRegion {s : ℕ} (M : ImExMultistepCoeffs s) : Set ℂ :=
  {lam : ℂ | ∀ z : ℂ, (charPolyDAE M lam).eval z = 0 → ‖z‖ < 1}
theorem zeroStabilityRegion_def {s : ℕ} (M : ImExMultistepCoeffs s) :
    zeroStabilityRegion M = {lam : ℂ | ∀ z : ℂ, (charPolyDAE M lam).eval z = 0 → ‖z‖ < 1} := by rfl
@[simp] theorem mem_zeroStabilityRegion_iff {s : ℕ} {M : ImExMultistepCoeffs s} {lam : ℂ} :
    lam ∈ zeroStabilityRegion M ↔ ∀ z : ℂ, (charPolyDAE M lam).eval z = 0 → ‖z‖ < 1 := by rfl

/-- Complex generalized matrix eigenpair `(pBar, lam)` for real `I × I` matrices `(A, G)`
satisfying `lam • A_ℂ pBar = G_ℂ pBar` with `A_ℂ pBar ≠ 0`. -/
def IsMatrixGenEigenpair {I : Type*} [Fintype I] (A G : Matrix I I ℝ)
    (pBar : I → ℂ) (lam : ℂ) : Prop :=
  lam • ((A.map (algebraMap ℝ ℂ)) *ᵥ pBar) = (G.map (algebraMap ℝ ℂ)) *ᵥ pBar ∧
    (A.map (algebraMap ℝ ℂ)) *ᵥ pBar ≠ 0
@[simp] theorem isMatrixGenEigenpair_iff {I : Type*} [Fintype I] {A G : Matrix I I ℝ}
    {pBar : I → ℂ} {lam : ℂ} :
    IsMatrixGenEigenpair A G pBar lam ↔
      lam • ((A.map (algebraMap ℝ ℂ)) *ᵥ pBar) = (G.map (algebraMap ℝ ℂ)) *ᵥ pBar ∧
        (A.map (algebraMap ℝ ℂ)) *ᵥ pBar ≠ 0 := by rfl

/-- Complex homogeneous algebraic recurrence (`w_n ≡ 0`, lower summation index `j = 0`) governing
zero-stability of the algebraic variable `p_n`. -/
def IsHomogeneousZeroS3Trajectory {s : ℕ} {I : Type*} [Fintype I]
    (M : ImExMultistepCoeffs s) (A G : Matrix I I ℝ) (p : ℕ → (I → ℂ)) : Prop :=
  ∀ n : ℕ, ∑ j : Fin (s + 1), (M.c j : ℂ) • ((A.map (algebraMap ℝ ℂ)) *ᵥ p (n + j)) =
    ∑ j : Fin s, (M.b j : ℂ) •
      ((A.map (algebraMap ℝ ℂ)) *ᵥ p (n + j) - (G.map (algebraMap ℝ ℂ)) *ᵥ p (n + j))
@[simp] theorem isHomogeneousZeroS3Trajectory_iff {s : ℕ} {I : Type*} [Fintype I]
    {M : ImExMultistepCoeffs s} {A G : Matrix I I ℝ} {p : ℕ → (I → ℂ)} :
    IsHomogeneousZeroS3Trajectory M A G p ↔
      ∀ n : ℕ, ∑ j : Fin (s + 1), (M.c j : ℂ) • ((A.map (algebraMap ℝ ℂ)) *ᵥ p (n + j)) =
        ∑ j : Fin s, (M.b j : ℂ) • ((A.map (algebraMap ℝ ℂ)) *ᵥ p (n + j) -
          (G.map (algebraMap ℝ ℂ)) *ᵥ p (n + j)) := by rfl

/-- Coupled `Δt = 0` zero-stability recurrence for `(w, p) : ℕ → EuclideanSpace ℝ (Fin m)` under
linear constraint `g(w, p) = G p - w`, with the `j = 0` lower summation index matching
`IsImExDAEConstraintStep`. -/
def IsZeroStabilityTrajectory {s m : ℕ} (M : ImExMultistepCoeffs s)
    (A G : Matrix (Fin m) (Fin m) ℝ) (w p : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ n : ℕ, ∑ j : Fin (s + 1), M.a j • w (n + j) = 0) ∧
  (∀ n : ℕ, ∑ j : Fin (s + 1), M.c j • (A *ᵥ (p (n + j)).ofLp) =
    ∑ j : Fin s, M.b j • (A *ᵥ (p (n + j)).ofLp - G *ᵥ (p (n + j)).ofLp + (w (n + j)).ofLp))
@[simp] theorem isZeroStabilityTrajectory_iff {s m : ℕ} {M : ImExMultistepCoeffs s}
    {A G : Matrix (Fin m) (Fin m) ℝ} {w p : ℕ → EuclideanSpace ℝ (Fin m)} :
    IsZeroStabilityTrajectory M A G w p ↔
      (∀ n : ℕ, ∑ j : Fin (s + 1), M.a j • w (n + j) = 0) ∧
        (∀ n : ℕ, ∑ j : Fin (s + 1), M.c j • (A *ᵥ (p (n + j)).ofLp) =
          ∑ j : Fin s, M.b j •
            (A *ᵥ (p (n + j)).ofLp - G *ᵥ (p (n + j)).ofLp + (w (n + j)).ofLp)) := by rfl

/-- Equivalence between `IsZeroStabilityTrajectory` and the `Δt = 0` homogeneous differential
recurrence paired with `IsImExDAEConstraintStep` for `g(w, p) = G p - w`. -/
theorem isZeroStabilityTrajectory_iff_imexDAEConstraintStep {s m : ℕ}
    (M : ImExMultistepCoeffs s) (A G : Matrix (Fin m) (Fin m) ℝ)
    (w p : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsZeroStabilityTrajectory M A G w p ↔
      (∀ n : ℕ, ∑ j : Fin (s + 1), M.a j • w (n + j) = 0) ∧
        (∀ n : ℕ, IsImExDAEConstraintStep M A.mulVecLin
          (fun w₀ p₀ ↦ G *ᵥ p₀ - w₀.ofLp) w (fun k ↦ (p k).ofLp) n) := by
  rw [isZeroStabilityTrajectory_iff]
  refine and_congr_right' (forall_congr' fun n ↦ ?_)
  rw [isImExDAEConstraintStep_iff]
  change (∑ j : Fin (s + 1), M.c j • (A *ᵥ (p (n + j)).ofLp) =
      ∑ j : Fin s, M.b j • (A *ᵥ (p (n + j)).ofLp - G *ᵥ (p (n + j)).ofLp + (w (n + j)).ofLp)) ↔
    0 = (∑ j : Fin (s + 1), M.c j • (A *ᵥ (p (n + j)).ofLp)) +
      ∑ j : Fin s, M.b j • (G *ᵥ (p (n + j)).ofLp - (w (n + j)).ofLp - A *ᵥ (p (n + j)).ofLp)
  have hsum_neg : (∑ j : Fin s, M.b j •
      (G *ᵥ (p (n + j)).ofLp - (w (n + j)).ofLp - A *ᵥ (p (n + j)).ofLp)) =
      -(∑ j : Fin s, M.b j •
        (A *ᵥ (p (n + j)).ofLp - G *ᵥ (p (n + j)).ofLp + (w (n + j)).ofLp)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_neg]; congr 1; abel
  rw [hsum_neg]
  exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ sub_eq_zero.mp (by abel_nf at h ⊢; exact h.symm)⟩

/-- Literal `j = 1` lower-summation-limit variant of the `Δt = 0` zero-stability recurrence
(omitting the `j = 0` explicit extrapolation term). -/
def IsLiteralZeroS2Trajectory {s m : ℕ} (M : ImExMultistepCoeffs s)
    (A G : Matrix (Fin m) (Fin m) ℝ) (w p : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ n : ℕ, ∑ j : Fin (s + 1), M.a j • w (n + j) = 0) ∧
  (∀ n : ℕ, ∑ j : Fin (s + 1), M.c j • (A *ᵥ (p (n + j)).ofLp) =
    ∑ j : Fin s, if (j : ℕ) = 0 then 0 else M.b j •
      (A *ᵥ (p (n + j)).ofLp - G *ᵥ (p (n + j)).ofLp + (w (n + j)).ofLp))
@[simp] theorem isLiteralZeroS2Trajectory_iff {s m : ℕ} {M : ImExMultistepCoeffs s}
    {A G : Matrix (Fin m) (Fin m) ℝ} {w p : ℕ → EuclideanSpace ℝ (Fin m)} :
    IsLiteralZeroS2Trajectory M A G w p ↔
      (∀ n : ℕ, ∑ j : Fin (s + 1), M.a j • w (n + j) = 0) ∧
        (∀ n : ℕ, ∑ j : Fin (s + 1), M.c j • (A *ᵥ (p (n + j)).ofLp) =
          ∑ j : Fin s, if (j : ℕ) = 0 then 0 else M.b j •
            (A *ᵥ (p (n + j)).ofLp - G *ᵥ (p (n + j)).ofLp + (w (n + j)).ofLp)) := by rfl

end Papers.arxiv_2506_16045
