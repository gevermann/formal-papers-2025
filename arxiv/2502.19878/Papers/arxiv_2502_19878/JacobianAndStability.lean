module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Nonlinear dynamics in pulse-modulated feedback drug dosing",
   arXiv:2502.19878 (v1), https://arxiv.org/abs/2502.19878. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2502_19878.MatrixExpDividedDiff
public import Papers.arxiv_2502_19878.PeriodicCycles

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Matrix

/-!
# Firing-Map Jacobian, Negative Feedback, and Orbital Stability of Periodic Cycles

This module formalizes the pointwise firing-map Jacobian, sensitivity sign properties, negative
feedback inequalities under standing condition **C2**, Schur spectral-radius stability criteria,
local asymptotic and hybrid orbital stability of `1`-cycles, and the `m`-cycle chain-rule Jacobian
from Section III of Medvedev, Proskurnikov, and Zhusubaliyev (`arXiv:2502.19878v1`), using
standard Lean axioms.

## Main declarations

- **Pointwise firing-map Jacobian**: `jacobianJ`, `jacobianD`, `jacobianW`, `jacobianK`,
  `firingMapJacobianAt`, `firingMapJacobian`, `firingMapJacobian_of_fixedPt`,
  `hasFDerivAt_firingMap`, `hasFDerivAt_firingMap_fixedPt`,
  `hasFDerivAt_firingMap_of_differentiableAt`, `fderiv_firingMap`.
- **Sensitivity signs and negative feedback**: `jacobianJ_pos`, `jacobianD_oneCyclePoint_distinct`,
  `jacobianD_oneCyclePoint_neg`, `jacobianD_fixedPt_neg`,
  `IsNegativeFeedbackModulation.deriv_F_nonpos`, `IsNegativeFeedbackModulation.deriv_Phi_nonneg`,
  `jacobianWK_nonpos`, `jacobianWK_neg_iff`, `jacobianWK_neg`,
  `exists_c1_c2_c3_smooth_jacobianWK_eq_zero`.
- **Schur stability, hybrid orbital convergence, and `m`-cycle chain rule**:
  `isSchurStable_of_weighted_row_sum_le`,
  `isSchurStable_firingMapJacobian_iff_spectralRadius_lt_one`,
  `isDiscreteLocallyAsymptoticallyStable_mulVec_iff_isSchurStable`,
  `isDiscreteLocallyAsymptoticallyStable_linearized_firingMap_iff`,
  `isDiscreteLocallyAsymptoticallyStable_firingMap`, `exists_exponential_bound_firingMap`,
  `tendsto_interFiringPeriod_of_tendsto_firingMap`, `tendsto_bolusWeight_of_tendsto_firingMap`,
  `tendsto_hybridTrajectory_uniform_on_Icc`, `mCycleJacobian`, `hasFDerivAt_iterate_firingMap`,
  `isDiscreteLocallyAsymptoticallyStable_mCycle`.

## Source correspondence

- `EMBC25.tex`, Section III (`Dynamics`, lines 218--266):
  - `\label{eq:jacobian}` (lines 218--228): `jacobianJ`, `jacobianD`, `jacobianW`, `jacobianK`,
    `firingMapJacobianAt`, `firingMapJacobian`, `firingMapJacobian_of_fixedPt`,
    `hasFDerivAt_firingMap`, `hasFDerivAt_firingMap_fixedPt`, `fderiv_firingMap`.
  - `\label{eq:Schur}` and transient convergence rate (lines 229--234, 263--264):
    `isSchurStable_firingMapJacobian_iff_spectralRadius_lt_one`,
    `isDiscreteLocallyAsymptoticallyStable_linearized_firingMap_iff`,
    `isDiscreteLocallyAsymptoticallyStable_firingMap`, `exists_exponential_bound_firingMap`,
    `tendsto_interFiringPeriod_of_tendsto_firingMap`, `tendsto_bolusWeight_of_tendsto_firingMap`,
    `tendsto_hybridTrajectory_uniform_on_Icc`.
  - Sensitivity inequalities `D < 0`, `J > 0` and `\label{eq:negative_feedback}` (lines 235--244):
    `jacobianJ_pos`, `jacobianD_oneCyclePoint_distinct`, `jacobianD_oneCyclePoint_neg`,
    `jacobianD_fixedPt_neg`, `jacobianWK_nonpos`, `jacobianWK_neg_iff`, `jacobianWK_neg`,
    `exists_c1_c2_c3_smooth_jacobianWK_eq_zero`.
  - `\label{eq:Q_m}`, `\label{eq:Q_m_prime}`, and `m`-cycle stability (lines 246--262):
    `mCycleJacobian`, `hasFDerivAt_iterate_firingMap`,
    `isSchurStable_mCycleJacobian_iff_spectralRadius_lt_one`,
    `isDiscreteLocallyAsymptoticallyStable_mCycle`.

## Formalization notes

1. **Strictness in `\label{eq:negative_feedback}` (`W K < 0`, Section III, lines 239--242)**:
   In `arXiv:2502.19878v1`, condition **C2** (`F` non-increasing and `Φ` non-decreasing on
   `[0, ∞)`) implies only `F'(ȳ₀) ≤ 0` and `0 ≤ Φ'(ȳ₀)`, hence non-strict `W K ≤ 0`
   (`jacobianWK_nonpos`). When both modulation functions have zero slope at `ȳ₀` (for example in a
   simultaneously saturated flat region or for smooth constant modulation `F ≡ 300`, `Φ ≡ 20` on
   `nmbMatrix alphaBar`, proved in `exists_c1_c2_c3_smooth_jacobianWK_eq_zero`), `W K = 0` rather
   than `W K < 0`. Strict coordinatewise negativity `W K < 0` holds if and only if
   `(F'(ȳ₀), Φ'(ȳ₀)) ≠ (0, 0)` (`jacobianWK_neg_iff`).
2. **Hyperbolicity convention in `\label{eq:Schur}` (`ρ(Q'(X)) < 1`, Section III, lines 229--233)**:
   In `arXiv:2502.19878v1`, `ρ(Q'(X)) < 1` is stated as both necessary and sufficient for orbital
   stability of a `1`-cycle. It is strictly necessary and sufficient for local asymptotic stability
   of the linearized Poincaré map `δX ↦ Q'(X) δX`
   (`isDiscreteLocallyAsymptoticallyStable_linearized_firingMap_iff`) and sufficient for nonlinear
   local asymptotic and continuous hybrid orbital stability
   (`isDiscreteLocallyAsymptoticallyStable_firingMap`, `tendsto_hybridTrajectory_uniform_on_Icc`),
   whereas at a non-hyperbolic supercritical flip point (`ρ(Q'(X)) = 1`) higher-order terms can
   still stabilize the nonlinear map.
-/

public section

open Filter intervalIntegral
open scoped Matrix Topology

namespace Papers.arxiv_2502_19878

/-! ### 1. Sensitivity vectors and Fréchet derivative of the firing map -/

/-- Impulse-weight sensitivity column vector `J = exp(T • A) *ᵥ B`. -/
noncomputable def jacobianJ (A : Matrix (Fin 3) (Fin 3) ℝ) (T : ℝ) : Fin 3 → ℝ :=
  NormedSpace.exp (T • A) *ᵥ inputVec

/-- Definitional expansion of `jacobianJ`. -/
theorem jacobianJ_def (A : Matrix (Fin 3) (Fin 3) ℝ) (T : ℝ) :
    jacobianJ A T = NormedSpace.exp (T • A) *ᵥ inputVec := by rfl

/-- Coordinate evaluation of `jacobianJ` as the first column of `exp(T • A)`. -/
@[simp, grind =]
theorem jacobianJ_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (T : ℝ) (i : Fin 3) :
    jacobianJ A T i = NormedSpace.exp (T • A) i 0 := by
  simp [jacobianJ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Period sensitivity column vector `D = A *ᵥ X`. -/
def jacobianD (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ := A *ᵥ X

/-- Definitional expansion of `jacobianD`. -/
theorem jacobianD_def (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Fin 3 → ℝ) :
    jacobianD A X = A *ᵥ X := by rfl

/-- Coordinate evaluation of `jacobianD`. -/
@[simp, grind =]
theorem jacobianD_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Fin 3 → ℝ) (i : Fin 3) :
    jacobianD A X i = (A *ᵥ X) i := by rfl

/-- The `3 × 2` sensitivity matrix `W = [J  D]` whose columns are `J` and `D`. -/
def jacobianW (J D : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ![J i, D i] j

/-- Definitional expansion of `jacobianW`. -/
theorem jacobianW_def (J D : Fin 3 → ℝ) :
    jacobianW J D = Matrix.of fun i j ↦ ![J i, D i] j := by rfl

/-- First column of `jacobianW J D` is `J`. -/
@[simp, grind =]
theorem jacobianW_apply_zero (J D : Fin 3 → ℝ) (i : Fin 3) :
    jacobianW J D i 0 = J i := by rfl

/-- Second column of `jacobianW J D` is `D`. -/
@[simp, grind =]
theorem jacobianW_apply_one (J D : Fin 3 → ℝ) (i : Fin 3) :
    jacobianW J D i 1 = D i := by rfl

/-- The `2 × 1` modulation slope vector `K = [F', Φ']ᵀ`. -/
def jacobianK (F' Φ' : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) ![F', Φ']

/-- Definitional expansion of `jacobianK`. -/
theorem jacobianK_def (F' Φ' : ℝ) :
    jacobianK F' Φ' = Matrix.replicateCol (Fin 1) ![F', Φ'] := by rfl

/-- First entry of `jacobianK F' Φ'` is `F'`. -/
@[simp, grind =]
theorem jacobianK_zero_zero (F' Φ' : ℝ) (j : Fin 1) : jacobianK F' Φ' 0 j = F' := by rfl

/-- Second entry of `jacobianK F' Φ'` is `Φ'`. -/
@[simp, grind =]
theorem jacobianK_one_zero (F' Φ' : ℝ) (j : Fin 1) : jacobianK F' Φ' 1 j = Φ' := by rfl

/-- Transpose `Kᵀ = [F'  Φ']` of `jacobianK`. -/
theorem jacobianK_transpose (F' Φ' : ℝ) :
    (jacobianK F' Φ')ᵀ = Matrix.replicateRow (Fin 1) ![F', Φ'] := by
  ext i j; fin_cases i; fin_cases j <;> rfl

/-- Entrywise formula `(W * K)_{i,0} = J_i F' + D_i Φ'` for the sensitivity-gain product. -/
@[simp, grind =]
theorem jacobianW_mul_jacobianK_apply (J D : Fin 3 → ℝ) (F' Φ' : ℝ) (i : Fin 3) (j : Fin 1) :
    (jacobianW J D * jacobianK F' Φ') i j = J i * F' + D i * Φ' := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Action of the rank-one feedback term `(W * K * C) *ᵥ h` on a perturbation vector `h`. -/
theorem jacobianW_mul_jacobianK_mul_outputMatrix_mulVec (J D : Fin 3 → ℝ) (F' Φ' : ℝ)
    (h : Fin 3 → ℝ) (i : Fin 3) :
    ((jacobianW J D * jacobianK F' Φ' * outputMatrix) *ᵥ h) i =
      (J i * F' + D i * Φ') * linearOutput h := by
  simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_three]

private lemma hasFDerivAt_linearOutput (X : Fin 3 → ℝ) :
    HasFDerivAt linearOutput
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) X := by
  have heq : linearOutput = fun x : Fin 3 → ℝ ↦ x 2 := funext linearOutput_apply
  rw [heq]; exact hasFDerivAt_apply 2 X

private lemma exp_smul_mul_self_eq (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) :=
  ((Commute.refl A).smul_left t).exp_left

/-- Pointwise firing-map Jacobian matrix `A_Φ + W * K * C` evaluated at state `X` with explicit
scalar modulation derivatives `(F', Φ')`. -/
noncomputable def firingMapJacobianAt (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (F' Φ' : ℝ) (X : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (Φ (linearOutput X) • A) +
    jacobianW (jacobianJ A (Φ (linearOutput X))) (jacobianD A (firingMap A F Φ X)) *
      jacobianK F' Φ' * outputMatrix

/-- Definitional expansion of `firingMapJacobianAt`. -/
theorem firingMapJacobianAt_def (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (F' Φ' : ℝ) (X : Fin 3 → ℝ) :
    firingMapJacobianAt A F Φ F' Φ' X =
      NormedSpace.exp (Φ (linearOutput X) • A) +
        jacobianW (jacobianJ A (Φ (linearOutput X))) (jacobianD A (firingMap A F Φ X)) *
          jacobianK F' Φ' * outputMatrix := by rfl

/-- At a fixed point `firingMap A F Φ X = X`, `firingMapJacobianAt` simplifies to
`exp(Φ(C X) • A) + W(J, A *ᵥ X) * K * C`. -/
theorem firingMapJacobianAt_of_fixedPt {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ}
    (F' Φ' : ℝ) {X : Fin 3 → ℝ} (hfix : firingMap A F Φ X = X) :
    firingMapJacobianAt A F Φ F' Φ' X =
      NormedSpace.exp (Φ (linearOutput X) • A) +
        jacobianW (jacobianJ A (Φ (linearOutput X))) (jacobianD A X) *
          jacobianK F' Φ' * outputMatrix := by
  rw [firingMapJacobianAt_def, hfix]

/-- Pointwise firing-map Jacobian matrix `Q'(X)` using `deriv F (C X)` and `deriv Φ (C X)`. -/
noncomputable def firingMapJacobian (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (X : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  firingMapJacobianAt A F Φ (deriv F (linearOutput X)) (deriv Φ (linearOutput X)) X

/-- Definitional expansion of `firingMapJacobian`. -/
theorem firingMapJacobian_def (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ)
    (X : Fin 3 → ℝ) :
    firingMapJacobian A F Φ X =
      firingMapJacobianAt A F Φ (deriv F (linearOutput X)) (deriv Φ (linearOutput X)) X := by rfl

/-- Fixed-point Jacobian formula `Q'(X) = exp(Φ(ȳ₀) • A) + W * K * C` with `D = A *ᵥ X`. -/
theorem firingMapJacobian_of_fixedPt {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ}
    {X : Fin 3 → ℝ} (hfix : firingMap A F Φ X = X) :
    firingMapJacobian A F Φ X =
      NormedSpace.exp (Φ (linearOutput X) • A) +
        jacobianW (jacobianJ A (Φ (linearOutput X))) (jacobianD A X) *
          jacobianK (deriv F (linearOutput X)) (deriv Φ (linearOutput X)) * outputMatrix := by
  rw [firingMapJacobian_def, firingMapJacobianAt_of_fixedPt _ _ hfix]

/-- **Fréchet derivative of the pointwise firing map `firingMap`**: whenever `F` and `Φ` have
scalar derivatives `F'` and `Φ'` at `linearOutput X`, `firingMap A F Φ` has Fréchet derivative
given by multiplication by `firingMapJacobianAt A F Φ F' Φ' X`. -/
theorem hasFDerivAt_firingMap {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ}
    {F' Φ' : ℝ} {X : Fin 3 → ℝ}
    (hF : HasDerivAt F F' (linearOutput X)) (hΦ : HasDerivAt Φ Φ' (linearOutput X)) :
    HasFDerivAt (firingMap A F Φ)
      (Matrix.mulVecLin (firingMapJacobianAt A F Φ F' Φ' X)).toContinuousLinearMap X := by
  let Lout : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  have hout : HasFDerivAt linearOutput Lout X := hasFDerivAt_linearOutput X
  have hF_fd : HasFDerivAt (fun x ↦ F (linearOutput x)) (F' • Lout) X :=
    HasDerivAt.comp_hasFDerivAt (h₂ := F) X hF hout
  have hΦ_fd : HasFDerivAt (fun x ↦ Φ (linearOutput x)) (Φ' • Lout) X :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Φ) X hΦ hout
  rw [hasFDerivAt_pi']
  intro i
  have hterm : ∀ j : Fin 3,
      HasFDerivAt
        (fun x : Fin 3 → ℝ ↦
          NormedSpace.exp (Φ (linearOutput x) • A) i j *
            (x j + F (linearOutput x) * inputVec j))
        (NormedSpace.exp (Φ (linearOutput X) • A) i j •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j +
              inputVec j • (F' • Lout)) +
          (X j + F (linearOutput X) * inputVec j) •
            ((NormedSpace.exp (Φ (linearOutput X) • A) * A) i j • (Φ' • Lout))) X := by
    intro j
    have hexp_ij :
        HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
          ((NormedSpace.exp (Φ (linearOutput X) • A) * A) i j) (Φ (linearOutput X)) :=
      Matrix.hasDerivAt_exp_smul_const_apply A (Φ (linearOutput X)) i j
    have hexp_fd :
        HasFDerivAt (fun x : Fin 3 → ℝ ↦ NormedSpace.exp (Φ (linearOutput x) • A) i j)
          (((NormedSpace.exp (Φ (linearOutput X) • A) * A) i j) • (Φ' • Lout)) X :=
      HasDerivAt.comp_hasFDerivAt
        (h₂ := fun u : ℝ ↦ NormedSpace.exp (u • A) i j) X hexp_ij hΦ_fd
    have hx_j : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) X :=
      hasFDerivAt_apply j X
    have hF_mul : HasFDerivAt (fun x : Fin 3 → ℝ ↦ F (linearOutput x) * inputVec j)
        (inputVec j • (F' • Lout)) X :=
      hF_fd.mul_const (inputVec j)
    exact hexp_fd.mul (hx_j.add hF_mul)
  have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) ↦ hterm j
  have hfun : (fun x : Fin 3 → ℝ ↦ firingMap A F Φ x i) =
      fun x : Fin 3 → ℝ ↦ ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        NormedSpace.exp (Φ (linearOutput x) • A) i j *
          (x j + F (linearOutput x) * inputVec j) := by
    funext x
    simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  have hEA : NormedSpace.exp (Φ (linearOutput X) • A) * A =
      A * NormedSpace.exp (Φ (linearOutput X) • A) :=
    exp_smul_mul_self_eq A (Φ (linearOutput X))
  have hD : ∑ j : Fin 3,
      (NormedSpace.exp (Φ (linearOutput X) • A) * A) i j *
        (X j + F (linearOutput X) * inputVec j) =
      jacobianD A (firingMap A F Φ X) i := by
    rw [hEA, firingMap_apply, jacobianD_apply]
    change ((A * NormedSpace.exp (Φ (linearOutput X) • A)) *ᵥ
        (X + F (linearOutput X) • inputVec)) i =
      (A *ᵥ (NormedSpace.exp (Φ (linearOutput X) • A) *ᵥ
        (X + F (linearOutput X) • inputVec))) i
    rw [Matrix.mulVec_mulVec]
  have hJ : ∑ j : Fin 3, NormedSpace.exp (Φ (linearOutput X) • A) i j * inputVec j =
      jacobianJ A (Φ (linearOutput X)) i := by
    simp [Fin.sum_univ_three]
  have hEh : ∑ j : Fin 3, NormedSpace.exp (Φ (linearOutput X) • A) i j * h j =
      (NormedSpace.exp (Φ (linearOutput X) • A) *ᵥ h) i := by
    simp [Matrix.mulVec, dotProduct]
  rw [firingMapJacobianAt_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.add_mulVec,
    Pi.add_apply, jacobianW_mul_jacobianK_mul_outputMatrix_mulVec, sum_apply, add_apply,
    smul_apply, smul_eq_mul, Lout]
  rw [← linearOutput_apply h]
  calc (∑ j : Fin 3,
          (NormedSpace.exp (Φ (linearOutput X) • A) i j *
              (h j + inputVec j * (F' * linearOutput h)) +
            (X j + F (linearOutput X) * inputVec j) *
              ((NormedSpace.exp (Φ (linearOutput X) • A) * A) i j * (Φ' * linearOutput h))))
      = (∑ j : Fin 3, NormedSpace.exp (Φ (linearOutput X) • A) i j * h j) +
          F' * linearOutput h *
            (∑ j : Fin 3, NormedSpace.exp (Φ (linearOutput X) • A) i j * inputVec j) +
          Φ' * linearOutput h *
            (∑ j : Fin 3, (NormedSpace.exp (Φ (linearOutput X) • A) * A) i j *
              (X j + F (linearOutput X) * inputVec j)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (NormedSpace.exp (Φ (linearOutput X) • A) *ᵥ h) i +
          (jacobianJ A (Φ (linearOutput X)) i * F' +
            jacobianD A (firingMap A F Φ X) i * Φ') * linearOutput h := by
          rw [hEh, hJ, hD]; ring

/-- Fixed-point specialization of `hasFDerivAt_firingMap` using `D = A *ᵥ X`. -/
theorem hasFDerivAt_firingMap_fixedPt {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ}
    {F' Φ' : ℝ} {X : Fin 3 → ℝ} (hfix : firingMap A F Φ X = X)
    (hF : HasDerivAt F F' (linearOutput X)) (hΦ : HasDerivAt Φ Φ' (linearOutput X)) :
    HasFDerivAt (firingMap A F Φ)
      (Matrix.mulVecLin
        (NormedSpace.exp (Φ (linearOutput X) • A) +
          jacobianW (jacobianJ A (Φ (linearOutput X))) (jacobianD A X) *
            jacobianK F' Φ' * outputMatrix)).toContinuousLinearMap X := by
  rw [← firingMapJacobianAt_of_fixedPt F' Φ' hfix]
  exact hasFDerivAt_firingMap hF hΦ

/-- Differentiability specialization of `hasFDerivAt_firingMap` in terms of `firingMapJacobian`. -/
theorem hasFDerivAt_firingMap_of_differentiableAt {A : Matrix (Fin 3) (Fin 3) ℝ}
    {F Φ : ℝ → ℝ} {X : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F (linearOutput X))
    (hΦ : DifferentiableAt ℝ Φ (linearOutput X)) :
    HasFDerivAt (firingMap A F Φ)
      (Matrix.mulVecLin (firingMapJacobian A F Φ X)).toContinuousLinearMap X :=
  hasFDerivAt_firingMap hF.hasDerivAt hΦ.hasDerivAt

/-- Explicit `fderiv` formula for `firingMap A F Φ` at a point where `F` and `Φ` are differentiable
at `linearOutput X`. -/
theorem fderiv_firingMap {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ} {X : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F (linearOutput X))
    (hΦ : DifferentiableAt ℝ Φ (linearOutput X)) :
    fderiv ℝ (firingMap A F Φ) X =
      (Matrix.mulVecLin (firingMapJacobian A F Φ X)).toContinuousLinearMap :=
  (hasFDerivAt_firingMap_of_differentiableAt hF hΦ).fderiv

/-! ### 2. Strict sensitivity signs `J > 0`, `D < 0`, and negative feedback `W K` -/

/-- **Strict coordinatewise positivity of the impulse-weight sensitivity vector `J > 0`**: for
positive compartmental gains `0 < g₁`, `0 < g₂` and strictly positive firing interval `0 < T`,
every coordinate of `jacobianJ (wienerMatrix a₁ a₂ a₃ g₁ g₂) T` is strictly positive. -/
theorem jacobianJ_pos (a₁ a₂ a₃ : ℝ) {g₁ g₂ T : ℝ}
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) (i : Fin 3) :
    0 < jacobianJ (wienerMatrix a₁ a₂ a₃ g₁ g₂) T i := by
  rw [jacobianJ_apply]
  exact exp_smul_wienerMatrix_col0_pos a₁ a₂ a₃ hg₁ hg₂ hT i

private noncomputable def bernGen (s : ℝ) : ℝ :=
  s / (Real.exp s - 1)

private noncomputable def bernGen' (s : ℝ) : ℝ :=
  ((1 - s) * Real.exp s - 1) / (Real.exp s - 1) ^ 2

private noncomputable def bernGen'' (s : ℝ) : ℝ :=
  Real.exp s * ((s - 2) * Real.exp s + s + 2) / (Real.exp s - 1) ^ 3

private lemma hasDerivAt_bernGen {s : ℝ} (hs : 0 < s) :
    HasDerivAt bernGen (bernGen' s) s := by
  have hne : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  have hden : HasDerivAt (fun u : ℝ ↦ Real.exp u - 1) (Real.exp s) s :=
    (Real.hasDerivAt_exp s).sub_const 1
  refine ((hasDerivAt_id' s).div hden hne).congr_deriv ?_
  dsimp only [bernGen']
  field_simp
  ring

private lemma hasDerivAt_bernGen' {s : ℝ} (hs : 0 < s) :
    HasDerivAt bernGen' (bernGen'' s) s := by
  have hne : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  have hnum : HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.exp u - 1) (-s * Real.exp s) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s :=
      ((hasDerivAt_id' s).const_sub 1).congr_deriv (by ring)
    exact ((h1.mul (Real.hasDerivAt_exp s)).sub_const 1).congr_deriv (by ring)
  have hsub : HasDerivAt (fun u : ℝ ↦ Real.exp u - 1) (Real.exp s) s :=
    (Real.hasDerivAt_exp s).sub_const 1
  have hden : HasDerivAt (fun u : ℝ ↦ (Real.exp u - 1) ^ 2)
      (Real.exp s * (Real.exp s - 1) + (Real.exp s - 1) * Real.exp s) s := by
    have heq : (fun u : ℝ ↦ (Real.exp u - 1) ^ 2) =
        fun u : ℝ ↦ (Real.exp u - 1) * (Real.exp u - 1) := by
      funext u; ring
    rw [heq]
    exact hsub.fun_mul hsub
  refine (hnum.div hden (pow_ne_zero 2 hne)).congr_deriv ?_
  dsimp only [bernGen'']
  field_simp
  ring

private lemma one_sub_mul_exp_lt_one {s : ℝ} (hs : 0 < s) :
    (1 - s) * Real.exp s < 1 := by
  have hexp : -s + 1 < Real.exp (-s) := Real.add_one_lt_exp (neg_ne_zero.mpr hs.ne')
  calc (1 - s) * Real.exp s
      = (-s + 1) * Real.exp s := by ring
    _ < Real.exp (-s) * Real.exp s := mul_lt_mul_of_pos_right hexp (Real.exp_pos s)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma bernGen'_neg {s : ℝ} (hs : 0 < s) : bernGen' s < 0 := by
  have he : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  dsimp [bernGen']
  exact div_neg_of_neg_of_pos (sub_neg.mpr (one_sub_mul_exp_lt_one hs))
    (pow_pos (sub_pos.mpr he) 2)

private lemma bernGen''_pos {s : ℝ} (hs : 0 < s) : 0 < bernGen'' s := by
  have he : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
  dsimp [bernGen'']
  refine div_pos (mul_pos (Real.exp_pos s) ?_) (pow_pos (sub_pos.mpr he) 3)
  let q : ℝ → ℝ := fun u ↦ (u - 2) * Real.exp u + u + 2
  let q' : ℝ → ℝ := fun u ↦ (u - 1) * Real.exp u + 1
  have hdq : ∀ u : ℝ, HasDerivAt q (q' u) u := by
    intro u
    have h1 : HasDerivAt (fun r : ℝ ↦ r - 2) 1 u := (hasDerivAt_id' u).sub_const 2
    refine (((h1.mul (Real.hasDerivAt_exp u)).add (hasDerivAt_id' u)).add_const 2).congr_deriv ?_
    dsimp only [q']
    ring
  have hmono : StrictMonoOn q (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hdq u).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [interior_Ici] at hu
        rw [(hdq u).deriv]
        dsimp [q']
        linarith [one_sub_mul_exp_lt_one hu])
  have hq0 : q 0 = 0 := by dsimp [q]; norm_num
  simpa [q, hq0] using hmono (le_rfl : (0 : ℝ) ≤ 0) hs.le hs

private noncomputable def simplexCombo (a₁ a₂ a₃ s t : ℝ) : ℝ :=
  a₁ + s * (a₂ - a₁) + t * (a₃ - a₁)

private lemma simplexCombo_pos {a₁ a₂ a₃ s t : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hst : s + t ≤ 1) :
    0 < simplexCombo a₁ a₂ a₃ s t := by
  have hrew : simplexCombo a₁ a₂ a₃ s t = (1 - s - t) * a₁ + s * a₂ + t * a₃ := by
    dsimp [simplexCombo]; ring
  rw [hrew]
  have h1 : 0 ≤ (1 - s - t) * a₁ := mul_nonneg (by linarith) ha₁.le
  have h2 : 0 ≤ s * a₂ := mul_nonneg hs0 ha₂.le
  have h3 : 0 ≤ t * a₃ := mul_nonneg ht0 ha₃.le
  by_cases hs : 0 < s
  · linarith [mul_pos hs ha₂]
  · by_cases ht : 0 < t
    · linarith [mul_pos ht ha₃]
    · have hst' : 0 < 1 - s - t := by linarith
      linarith [mul_pos hst' ha₁]

private noncomputable def clampedCombo (a₁ a₂ a₃ s t : ℝ) : ℝ :=
  let s' := max 0 (min 1 s)
  let t' := max 0 (min (1 - s') t)
  simplexCombo a₁ a₂ a₃ s' t'

private lemma clampedCombo_eq {a₁ a₂ a₃ s t : ℝ}
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hst : s + t ≤ 1) :
    clampedCombo a₁ a₂ a₃ s t = simplexCombo a₁ a₂ a₃ s t := by
  have hs1 : s ≤ 1 := by linarith
  have ht1 : t ≤ 1 - s := by linarith
  simp [clampedCombo, min_eq_right hs1, max_eq_right hs0, min_eq_right ht1, max_eq_right ht0]

private lemma clampedCombo_pos {a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (s t : ℝ) :
    0 < clampedCombo a₁ a₂ a₃ s t := by
  dsimp [clampedCombo]
  set s' := max 0 (min 1 s)
  set t' := max 0 (min (1 - s') t)
  have hs0 : 0 ≤ s' := le_max_left _ _
  have hs1 : s' ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have ht0 : 0 ≤ t' := le_max_left _ _
  have ht1 : t' ≤ 1 - s' := max_le (sub_nonneg.mpr hs1) (min_le_left _ _)
  exact simplexCombo_pos ha₁ ha₂ ha₃ hs0 ht0 (by linarith)

private noncomputable def intD1 (a₁ a₂ g₁ T : ℝ) : ℝ :=
  g₁ * ∫ s in (0 : ℝ)..1, bernGen' (clampedCombo a₁ a₂ a₁ s 0 * T)

private noncomputable def intD2 (a₁ a₂ a₃ g₁ g₂ T : ℝ) : ℝ :=
  -g₁ * g₂ * T * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s),
    bernGen'' (clampedCombo a₁ a₂ a₃ s t * T)

private lemma continuous_clampedCombo_pair {a₁ a₂ a₃ T : ℝ} :
    Continuous (fun r : ℝ × ℝ ↦ clampedCombo a₁ a₂ a₃ r.1 r.2 * T) := by
  dsimp [clampedCombo, simplexCombo]
  have hs : Continuous (fun r : ℝ × ℝ ↦ max 0 (min 1 r.1)) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have ht : Continuous (fun r : ℝ × ℝ ↦ max 0 (min (1 - max 0 (min 1 r.1)) r.2)) :=
    continuous_const.max ((continuous_const.sub hs).min continuous_snd)
  exact ((continuous_const.add (hs.mul continuous_const)).add
    (ht.mul continuous_const)).mul continuous_const

private lemma continuousOn_bernGen' : ContinuousOn bernGen' (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_bernGen' hx).continuousAt.continuousWithinAt

private lemma continuousOn_bernGen'' : ContinuousOn bernGen'' (Set.Ioi 0) := by
  have hnum : ContinuousOn (fun x : ℝ ↦ Real.exp x * ((x - 2) * Real.exp x + x + 2))
      (Set.Ioi 0) :=
    (Real.continuous_exp.mul
      (((continuous_id.sub continuous_const).mul Real.continuous_exp).add continuous_id |>.add
        continuous_const)).continuousOn
  have hden : ContinuousOn (fun x : ℝ ↦ (Real.exp x - 1) ^ 3) (Set.Ioi 0) :=
    ((Real.continuous_exp.sub continuous_const).pow 3).continuousOn
  exact hnum.div hden fun _ hx ↦
    pow_ne_zero 3 (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'

private lemma intD1_neg {a₁ a₂ g₁ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hg₁ : 0 < g₁) (hT : 0 < T) :
    intD1 a₁ a₂ g₁ T < 0 := by
  dsimp [intD1]
  refine mul_neg_of_pos_of_neg hg₁ ?_
  have hcont_f : Continuous (fun s : ℝ ↦ -bernGen' (clampedCombo a₁ a₂ a₁ s 0 * T)) :=
    (continuousOn_bernGen'.comp_continuous
      (continuous_clampedCombo_pair.comp (continuous_id.prodMk continuous_const))
      fun s ↦ mul_pos (clampedCombo_pos ha₁ ha₂ ha₁ s 0) hT).neg
  have hpos : 0 < ∫ s in (0 : ℝ)..1, -bernGen' (clampedCombo a₁ a₂ a₁ s 0 * T) :=
    intervalIntegral.intervalIntegral_pos_of_pos (hcont_f.intervalIntegrable 0 1)
      (fun s ↦ neg_pos.mpr (bernGen'_neg (mul_pos (clampedCombo_pos ha₁ ha₂ ha₁ s 0) hT)))
      zero_lt_one
  rw [intervalIntegral.integral_neg] at hpos
  linarith

private lemma intD2_neg {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) :
    intD2 a₁ a₂ a₃ g₁ g₂ T < 0 := by
  dsimp [intD2]
  have hcoef : -g₁ * g₂ * T < 0 := by linarith [mul_pos (mul_pos hg₁ hg₂) hT]
  refine mul_neg_of_neg_of_pos hcoef ?_
  have hcont_2d : Continuous (fun r : ℝ × ℝ ↦ bernGen'' (clampedCombo a₁ a₂ a₃ r.1 r.2 * T)) :=
    continuousOn_bernGen''.comp_continuous continuous_clampedCombo_pair fun r ↦
      mul_pos (clampedCombo_pos ha₁ ha₂ ha₃ r.1 r.2) hT
  have hcont_outer : Continuous (fun s : ℝ ↦
      ∫ t in (0 : ℝ)..(1 - s), bernGen'' (clampedCombo a₁ a₂ a₃ s t * T)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun s t ↦ bernGen'' (clampedCombo a₁ a₂ a₃ s t * T))
      hcont_2d (continuous_const.sub continuous_id)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (hcont_outer.intervalIntegrable 0 1) (fun s hs ↦ ?_) zero_lt_one
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((hcont_2d.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (1 - s))
    (fun t ↦ bernGen''_pos (mul_pos (clampedCombo_pos ha₁ ha₂ ha₃ s t) hT))
    (sub_pos.mpr hs.2)

private lemma intDVec_distinct_eq {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) (hT : 0 < T) :
    intD1 a₁ a₂ g₁ T =
        g₁ * (1 / (Real.exp (a₁ * T) - 1)) -
          a₂ * (g₁ * (1 / ((a₂ - a₁) * (Real.exp (a₁ * T) - 1)) +
            1 / ((a₁ - a₂) * (Real.exp (a₂ * T) - 1)))) ∧
      intD2 a₁ a₂ a₃ g₁ g₂ T =
        g₂ * (g₁ * (1 / ((a₂ - a₁) * (Real.exp (a₁ * T) - 1)) +
            1 / ((a₁ - a₂) * (Real.exp (a₂ * T) - 1)))) -
          a₃ * (g₁ * g₂ * (1 / ((a₂ - a₁) * (a₃ - a₁) * (Real.exp (a₁ * T) - 1)) +
            1 / ((a₁ - a₂) * (a₃ - a₂) * (Real.exp (a₂ * T) - 1)) +
            1 / ((a₁ - a₃) * (a₂ - a₃) * (Real.exp (a₃ * T) - 1)))) ∧
      intD2 a₁ a₂ a₃ g₁ g₂ T =
        -g₁ * g₂ * Lagrange.dividedDiff ![a₁, a₂, a₃] (fun a ↦ a / (Real.exp (a * T) - 1)) := by
  have h12 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha₁₂
  have h13 : a₁ - a₃ ≠ 0 := sub_ne_zero.mpr ha₁₃
  have h23 : a₂ - a₃ ≠ 0 := sub_ne_zero.mpr ha₂₃
  have h21 : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr ha₁₂.symm
  have h31 : a₃ - a₁ ≠ 0 := sub_ne_zero.mpr ha₁₃.symm
  have h32 : a₃ - a₂ ≠ 0 := sub_ne_zero.mpr ha₂₃.symm
  have hT_ne : T ≠ 0 := hT.ne'
  have he1 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₁ hT))).ne'
  have he2 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₂ hT))).ne'
  have he3 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₃ hT))).ne'
  have hint1 : ∫ s in (0 : ℝ)..1, bernGen' (clampedCombo a₁ a₂ a₁ s 0 * T) =
      (bernGen (a₂ * T) - bernGen (a₁ * T)) / ((a₂ - a₁) * T) := by
    rw [integral_congr (g := fun s : ℝ ↦ bernGen' (simplexCombo a₁ a₂ a₁ s 0 * T)) fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs
      dsimp only; rw [clampedCombo_eq hs.1 le_rfl (by linarith [hs.2])]]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ bernGen (simplexCombo a₁ a₂ a₁ r 0 * T) / ((a₂ - a₁) * T))
          (bernGen' (simplexCombo a₁ a₂ a₁ s 0 * T)) s := by
      intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
      have hr := mul_pos (simplexCombo_pos ha₁ ha₂ ha₁ hs.1 le_rfl (by linarith [hs.2])) hT
      have hlin : HasDerivAt (fun r : ℝ ↦ simplexCombo a₁ a₂ a₁ r 0 * T) ((a₂ - a₁) * T) s := by
        simpa [simplexCombo] using
          ((((hasDerivAt_id' s).mul_const (a₂ - a₁)).const_add a₁).add_const
            (0 * (a₁ - a₁))).mul_const T
      exact (((hasDerivAt_bernGen hr).scomp s hlin).div_const ((a₂ - a₁) * T)).congr_deriv
        (by simp only [smul_eq_mul]; field_simp)
    have hint_able : IntervalIntegrable
        (fun s : ℝ ↦ bernGen' (simplexCombo a₁ a₂ a₁ s 0 * T)) MeasureTheory.volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        (continuousOn_bernGen'.comp (((continuous_const.add
          (continuous_id.mul continuous_const)).add continuous_const).mul
          continuous_const).continuousOn
          fun s hs ↦ mul_pos (simplexCombo_pos ha₁ ha₂ ha₁ hs.1 le_rfl (by linarith [hs.2])) hT)
    rw [integral_eq_sub_of_hasDerivAt hd hint_able]
    simp only [simplexCombo, one_mul, zero_mul, add_zero, add_sub_cancel]; ring
  have hint2_inner : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..(1 - s), bernGen'' (clampedCombo a₁ a₂ a₃ s t * T) =
        (bernGen' (simplexCombo a₁ a₂ a₃ s (1 - s) * T) -
          bernGen' (simplexCombo a₁ a₂ a₃ s 0 * T)) / ((a₃ - a₁) * T) := by
    intro s hs
    rw [integral_congr (g := fun t : ℝ ↦ bernGen'' (simplexCombo a₁ a₂ a₃ s t * T)) fun t ht ↦ by
      rw [Set.uIcc_of_le (sub_nonneg.mpr hs.2)] at ht
      dsimp only; rw [clampedCombo_eq hs.1 ht.1 (by linarith [ht.2])]]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - s),
        HasDerivAt (fun r : ℝ ↦ bernGen' (simplexCombo a₁ a₂ a₃ s r * T) / ((a₃ - a₁) * T))
          (bernGen'' (simplexCombo a₁ a₂ a₃ s t * T)) t := by
      intro t ht; rw [Set.uIcc_of_le (sub_nonneg.mpr hs.2)] at ht
      have hr := mul_pos (simplexCombo_pos ha₁ ha₂ ha₃ hs.1 ht.1 (by linarith [ht.2])) hT
      have hlin : HasDerivAt (fun r : ℝ ↦ simplexCombo a₁ a₂ a₃ s r * T) ((a₃ - a₁) * T) t := by
        simpa [simplexCombo] using
          (((hasDerivAt_id' t).mul_const (a₃ - a₁)).const_add
            (a₁ + s * (a₂ - a₁))).mul_const T
      exact (((hasDerivAt_bernGen' hr).scomp t hlin).div_const ((a₃ - a₁) * T)).congr_deriv
        (by simp only [smul_eq_mul]; field_simp)
    have hint_able : IntervalIntegrable
        (fun t : ℝ ↦ bernGen'' (simplexCombo a₁ a₂ a₃ s t * T))
        MeasureTheory.volume 0 (1 - s) :=
      ContinuousOn.intervalIntegrable_of_Icc (sub_nonneg.mpr hs.2)
        (continuousOn_bernGen''.comp (((continuous_const.add
          (continuous_id.mul continuous_const)).mul continuous_const)).continuousOn
          fun t ht ↦ mul_pos (simplexCombo_pos ha₁ ha₂ ha₃ hs.1 ht.1 (by linarith [ht.2])) hT)
    rw [integral_eq_sub_of_hasDerivAt hd hint_able, sub_div]
  have hint2 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s),
      bernGen'' (clampedCombo a₁ a₂ a₃ s t * T) =
      (1 / T) * Lagrange.dividedDiff ![a₁, a₂, a₃] (fun a ↦ a / (Real.exp (a * T) - 1)) := by
    rw [integral_congr (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hint2_inner)]
    let prim : ℝ → ℝ := fun r ↦
      bernGen (simplexCombo a₁ a₂ a₃ r (1 - r) * T) / ((a₃ - a₁) * (a₂ - a₃) * T ^ 2) -
        bernGen (simplexCombo a₁ a₂ a₃ r 0 * T) / ((a₃ - a₁) * (a₂ - a₁) * T ^ 2)
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt prim ((bernGen' (simplexCombo a₁ a₂ a₃ s (1 - s) * T) -
          bernGen' (simplexCombo a₁ a₂ a₃ s 0 * T)) / ((a₃ - a₁) * T)) s := by
      intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
      have hr1 := mul_pos (simplexCombo_pos ha₁ ha₂ ha₃ hs.1 (sub_nonneg.mpr hs.2) (by linarith)) hT
      have hr0 := mul_pos (simplexCombo_pos ha₁ ha₂ ha₃ hs.1 le_rfl (by linarith [hs.2])) hT
      have hlin1 : HasDerivAt (fun r : ℝ ↦ simplexCombo a₁ a₂ a₃ r (1 - r) * T)
          ((a₂ - a₃) * T) s := by
        have heq : (fun r : ℝ ↦ simplexCombo a₁ a₂ a₃ r (1 - r) * T) =
            fun r : ℝ ↦ (a₃ + r * (a₂ - a₃)) * T := by funext r; dsimp [simplexCombo]; ring
        rw [heq]
        exact ((((hasDerivAt_id' s).mul_const (a₂ - a₃)).const_add a₃).mul_const T).congr_deriv
          (by ring)
      have hlin0 : HasDerivAt (fun r : ℝ ↦ simplexCombo a₁ a₂ a₃ r 0 * T) ((a₂ - a₁) * T) s := by
        simpa [simplexCombo] using
          ((((hasDerivAt_id' s).mul_const (a₂ - a₁)).const_add a₁).add_const
            (0 * (a₃ - a₁))).mul_const T
      exact ((((hasDerivAt_bernGen hr1).scomp s hlin1).div_const
          ((a₃ - a₁) * (a₂ - a₃) * T ^ 2)).sub
        (((hasDerivAt_bernGen hr0).scomp s hlin0).div_const
          ((a₃ - a₁) * (a₂ - a₁) * T ^ 2))).congr_deriv (by simp only [smul_eq_mul]; field_simp)
    have hint_able : IntervalIntegrable
        (fun s : ℝ ↦ (bernGen' (simplexCombo a₁ a₂ a₃ s (1 - s) * T) -
          bernGen' (simplexCombo a₁ a₂ a₃ s 0 * T)) / ((a₃ - a₁) * T))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        ((ContinuousOn.sub ?_ ?_).div_const _)
      · exact continuousOn_bernGen'.comp ((((continuous_const.add
          (continuous_id.mul continuous_const)).add
            ((continuous_const.sub continuous_id).mul continuous_const)).mul
            continuous_const)).continuousOn
          fun s hs ↦ mul_pos (simplexCombo_pos ha₁ ha₂ ha₃ hs.1 (sub_nonneg.mpr hs.2)
            (by linarith)) hT
      · exact continuousOn_bernGen'.comp (((continuous_const.add
          (continuous_id.mul continuous_const)).add continuous_const).mul
          continuous_const).continuousOn
          fun s hs ↦ mul_pos (simplexCombo_pos ha₁ ha₂ ha₃ hs.1 le_rfl (by linarith [hs.2])) hT
    rw [integral_eq_sub_of_hasDerivAt hd hint_able, dividedDiff_triple_eq_sum]
    simp only [prim, simplexCombo, one_mul, zero_mul, sub_self, add_zero, sub_zero,
      add_sub_cancel, bernGen]
    field_simp; ring
  refine ⟨by dsimp only [intD1, bernGen] at *; rw [hint1]; field_simp; ring,
    by dsimp only [intD2]; rw [hint2, dividedDiff_triple_eq_sum]; field_simp; ring,
    by dsimp only [intD2]; rw [hint2, mul_assoc (-g₁ * g₂), ← mul_assoc T,
      mul_one_div_cancel hT_ne, one_mul]⟩

/-- Under `AntitoneOn F (Set.Ici 0)`, the derivative of `F` at any strictly positive point
`0 < yBar` is nonpositive. -/
theorem hasDerivAt_nonpos_of_antitoneOn_Ici {F : ℝ → ℝ} {yBar F' : ℝ}
    (hanti : AntitoneOn F (Set.Ici 0)) (hy : 0 < yBar) (hF : HasDerivAt F F' yBar) :
    F' ≤ 0 := by
  have hsl : Tendsto (fun z : ℝ ↦ slope F yBar z) (𝓝[>] yBar) (𝓝 F') :=
    (hasDerivAt_iff_tendsto_slope.mp hF).mono_left
      (nhdsWithin_mono yBar fun z (hz : yBar < z) ↦ hz.ne')
  refine le_of_tendsto hsl ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : yBar < z)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti hy.le (hy.trans hz).le hz.le))
    (sub_pos.mpr hz).le

/-- Under `MonotoneOn Φ (Set.Ici 0)`, the derivative of `Φ` at any strictly positive point
`0 < yBar` is nonnegative. -/
theorem hasDerivAt_nonneg_of_monotoneOn_Ici {Φ : ℝ → ℝ} {yBar Φ' : ℝ}
    (hmono : MonotoneOn Φ (Set.Ici 0)) (hy : 0 < yBar) (hΦ : HasDerivAt Φ Φ' yBar) :
    0 ≤ Φ' :=
  neg_nonpos.mp (hasDerivAt_nonpos_of_antitoneOn_Ici hmono.neg hy hΦ.neg)

/-- Under standing condition **C2** (`IsNegativeFeedbackModulation F Φ`), `deriv F yBar ≤ 0` at
every strictly positive output `0 < yBar`. -/
theorem IsNegativeFeedbackModulation.deriv_F_nonpos {F Φ : ℝ → ℝ}
    (hc2 : IsNegativeFeedbackModulation F Φ) {yBar : ℝ} (hy : 0 < yBar) :
    deriv F yBar ≤ 0 := by
  rw [isNegativeFeedbackModulation_iff] at hc2
  by_cases hd : DifferentiableAt ℝ F yBar
  · exact hasDerivAt_nonpos_of_antitoneOn_Ici hc2.1 hy hd.hasDerivAt
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- Under standing condition **C2** (`IsNegativeFeedbackModulation F Φ`), `0 ≤ deriv Φ yBar` at
every strictly positive output `0 < yBar`. -/
theorem IsNegativeFeedbackModulation.deriv_Phi_nonneg {F Φ : ℝ → ℝ}
    (hc2 : IsNegativeFeedbackModulation F Φ) {yBar : ℝ} (hy : 0 < yBar) :
    0 ≤ deriv Φ yBar := by
  rw [isNegativeFeedbackModulation_iff] at hc2
  by_cases hd : DifferentiableAt ℝ Φ yBar
  · exact hasDerivAt_nonneg_of_monotoneOn_Ici hc2.2 hy hd.hasDerivAt
  · rw [deriv_zero_of_not_differentiableAt hd]

private lemma continuous_wienerMatrix_triple (g₁ g₂ : ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    wienerMatrix_zero_zero, wienerMatrix_zero_one, wienerMatrix_zero_two,
    wienerMatrix_one_zero, wienerMatrix_one_one, wienerMatrix_one_two,
    wienerMatrix_two_zero, wienerMatrix_two_one, wienerMatrix_two_two] <;>
    first | exact continuous_const | exact continuous_fst.neg |
      exact (continuous_fst.comp continuous_snd).neg |
      exact (continuous_snd.comp continuous_snd).neg

private lemma jacobianD_oneCyclePoint_eq_intD {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hT : 0 < T) :
    jacobianD (wienerMatrix a₁ a₂ a₃ g₁ g₂)
        (oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T 1) =
      ![-a₁ / (Real.exp (a₁ * T) - 1), intD1 a₁ a₂ g₁ T, intD2 a₁ a₂ a₃ g₁ g₂ T] := by
  let P : Set (ℝ × ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0 ×ˢ Set.Ioi 0
  let lhs : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun q ↦
    jacobianD (wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂)
      (oneCyclePoint (wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) T 1)
  let rhs : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun q ↦
    ![-q.1 / (Real.exp (q.1 * T) - 1), intD1 q.1 q.2.1 g₁ T, intD2 q.1 q.2.1 q.2.2 g₁ g₂ T]
  have hW_cont := continuous_wienerMatrix_triple g₁ g₂
  have hcont_lhs : ContinuousOn lhs P := by
    intro p hp
    have hmat_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦
        NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1) := by
      simpa [Function.comp_def, Pi.sub_def] using
        (continuous_exp_matrix3.comp (hW_cont.const_smul (-T))).sub
          (continuous_const (y := (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    have hdet_ne := ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_exp_neg_smul_wienerMatrix_sub_one hp.1 hp.2.1 hp.2.2 hT g₁ g₂)).ne_zero
    have hinv_cont : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦
        (NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1)⁻¹) p := by
      have hEq : (fun q : ℝ × ℝ × ℝ ↦
          (NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1)⁻¹) =
          fun q ↦ (NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1).det⁻¹ •
            (NormedSpace.exp ((-T) • wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) - 1).adjugate := by
        funext q; rw [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [hEq]
      exact (hmat_cont.matrix_det.continuousAt.inv₀ hdet_ne).smul
        hmat_cont.matrix_adjugate.continuousAt
    have hocp_cont : ∀ j : Fin 3, ContinuousAt
        (fun q : ℝ × ℝ × ℝ ↦ oneCyclePoint (wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂) T 1 j) p := by
      intro j
      simp only [oneCyclePoint_apply, Pi.smul_apply, one_smul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      have hij := fun k : Fin 3 ↦ (continuous_apply_apply j k).continuousAt.comp hinv_cont
      exact (((hij 0).tendsto.mul tendsto_const_nhds).add
        ((hij 1).tendsto.mul tendsto_const_nhds)).add ((hij 2).tendsto.mul tendsto_const_nhds)
    refine (continuousAt_pi.mpr fun i ↦ ?_).continuousWithinAt
    simp only [lhs, jacobianD_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hwij : ∀ j : Fin 3,
        ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ wienerMatrix q.1 q.2.1 q.2.2 g₁ g₂ i j) p :=
      fun j ↦ ((continuous_apply_apply i j).comp hW_cont).continuousAt
    exact (((hwij 0).tendsto.mul (hocp_cont 0).tendsto).add
      ((hwij 1).tendsto.mul (hocp_cont 1).tendsto)).add
      ((hwij 2).tendsto.mul (hocp_cont 2).tendsto)
  have hcont_clamp : Continuous (fun r : P × ℝ × ℝ ↦
      clampedCombo r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.2.1 r.2.2 * T) := by
    dsimp [clampedCombo, simplexCombo]
    have hsub : Continuous (fun r : P × ℝ × ℝ ↦ (r.1 : ℝ × ℝ × ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h1 := continuous_fst.comp hsub
    have h2 := continuous_fst.comp (continuous_snd.comp hsub)
    have h3 := continuous_snd.comp (continuous_snd.comp hsub)
    have hs : Continuous (fun r : P × ℝ × ℝ ↦ max (0 : ℝ) (min 1 r.2.1)) :=
      continuous_const.max (continuous_const.min (continuous_fst.comp continuous_snd))
    have ht : Continuous (fun r : P × ℝ × ℝ ↦
        max (0 : ℝ) (min (1 - max (0 : ℝ) (min 1 r.2.1)) r.2.2)) :=
      continuous_const.max ((continuous_const.sub hs).min (continuous_snd.comp continuous_snd))
    exact ((h1.add (hs.mul (h2.sub h1))).add (ht.mul (h3.sub h1))).mul continuous_const
  have hcont_rhs : ContinuousOn rhs P := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    match i with
    | 0 =>
      dsimp [rhs]
      exact continuous_fst.neg.continuousOn.div
        ((Real.continuous_exp.comp (continuous_fst.mul continuous_const)).sub
          continuous_const).continuousOn
        fun q hq ↦ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hq.1 hT))).ne'
    | 1 =>
      dsimp [rhs, intD1]
      refine continuousOn_const.mul (continuousOn_iff_continuous_domRestrict.mpr ?_)
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : P) (s : ℝ) ↦ bernGen' (clampedCombo q.1.1 q.1.2.1 q.1.1 s 0 * T)) ?_ 0 1
      refine continuousOn_bernGen'.comp_continuous ?_ fun ⟨q, s⟩ ↦
        mul_pos (clampedCombo_pos q.2.1 q.2.2.1 q.2.1 s 0) hT
      have hmap : (fun r : P × ℝ ↦ clampedCombo r.1.1.1 r.1.1.2.1 r.1.1.1 r.2 0 * T) =
          (fun r : P × ℝ × ℝ ↦ clampedCombo r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.2.1 r.2.2 * T) ∘
            fun r : P × ℝ ↦ (⟨(r.1.1.1, r.1.1.2.1, r.1.1.1),
              ⟨r.1.2.1, r.1.2.2.1, r.1.2.1⟩⟩, (r.2, 0)) := rfl
      rw [hmap]
      refine hcont_clamp.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _)
        (continuous_snd.prodMk continuous_const))
      exact (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_fst.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
    | 2 =>
      dsimp [rhs, intD2]
      refine continuousOn_const.mul (continuousOn_iff_continuous_domRestrict.mpr ?_)
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : P) (s : ℝ) ↦ ∫ t in (0 : ℝ)..(1 - s),
          bernGen'' (clampedCombo q.1.1 q.1.2.1 q.1.2.2 s t * T)) ?_ 0 1
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (r : P × ℝ) (t : ℝ) ↦
          bernGen'' (clampedCombo r.1.1.1 r.1.1.2.1 r.1.1.2.2 r.2 t * T))
        (continuousOn_bernGen''.comp_continuous
          (hcont_clamp.comp ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
          fun ⟨⟨q, s⟩, t⟩ ↦ mul_pos (clampedCombo_pos q.2.1 q.2.2.1 q.2.2.2 s t) hT)
        (continuous_const.sub continuous_snd)
  let seq : ℕ → ℝ × ℝ × ℝ := fun n ↦
    (a₁ + 1 / ((n : ℝ) + 1), a₂ + 2 / ((n : ℝ) + 1), a₃ + 3 / ((n : ℝ) + 1))
  have hseq_mem : ∀ n : ℕ, seq n ∈ P := fun n ↦
    ⟨add_pos ha₁ (div_pos zero_lt_one (by positivity)),
      add_pos ha₂ (div_pos zero_lt_two (by positivity)),
      add_pos ha₃ (div_pos (by norm_num) (by positivity))⟩
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ ↦ a₁ + 1 / ((n : ℝ) + 1)) atTop (𝓝 a₁) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (hinv.const_mul 1)
  have h2 : Tendsto (fun n : ℕ ↦ a₂ + 2 / ((n : ℝ) + 1)) atTop (𝓝 a₂) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (hinv.const_mul 2)
  have h3 : Tendsto (fun n : ℕ ↦ a₃ + 3 / ((n : ℝ) + 1)) atTop (𝓝 a₃) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (hinv.const_mul 3)
  have hev_ne : ∀ (a b c d : ℝ), c ≠ d →
      Tendsto (fun n : ℕ ↦ a + c / ((n : ℝ) + 1)) atTop (𝓝 a) →
      Tendsto (fun n : ℕ ↦ b + d / ((n : ℝ) + 1)) atTop (𝓝 b) →
      ∀ᶠ n : ℕ in atTop, a + c / ((n : ℝ) + 1) ≠ b + d / ((n : ℝ) + 1) := by
    intro a b c d hcd hta htb
    by_cases hab : a = b
    · subst hab; refine Eventually.of_forall fun n heq ↦ hcd ?_
      exact (div_left_inj₀ (by positivity : ((n : ℝ) + 1) ≠ 0)).mp (add_left_cancel heq)
    · filter_upwards [(hta.sub htb).eventually_ne (sub_ne_zero.mpr hab)] with n hn heq
      exact hn (sub_eq_zero.mpr heq)
  have hseq_eq : ∀ᶠ n : ℕ in atTop, (lhs ∘ seq) n = (rhs ∘ seq) n := by
    filter_upwards [hev_ne a₁ a₂ 1 2 (by norm_num) h1 h2,
      hev_ne a₁ a₃ 1 3 (by norm_num) h1 h3,
      hev_ne a₂ a₃ 2 3 (by norm_num) h2 h3] with n hd12 hd13 hd23
    have hmem := hseq_mem n
    have hx0 := oneCyclePoint_zero_apply (g₁ := g₁) (g₂ := g₂) (lam := 1)
      hmem.1 hmem.2.1 hmem.2.2 hd12 hd13 hd23 hT
    have hx1 := oneCyclePoint_one_apply (g₁ := g₁) (g₂ := g₂) (lam := 1)
      hmem.1 hmem.2.1 hmem.2.2 hd12 hd13 hd23 hT
    have hx2 := oneCyclePoint_two_apply (g₁ := g₁) (g₂ := g₂) (lam := 1)
      hmem.1 hmem.2.1 hmem.2.2 hd12 hd13 hd23 hT
    rw [one_mul] at hx1 hx2
    obtain ⟨hd1, hd2, _⟩ :=
      intDVec_distinct_eq (g₁ := g₁) (g₂ := g₂) hmem.1 hmem.2.1 hmem.2.2 hd12 hd13 hd23 hT
    ext i; fin_cases i
    · simp only [Function.comp_apply, lhs, rhs, Fin.zero_eta, jacobianD_apply,
        wienerMatrix_mulVec_zero, hx0, Matrix.cons_val_zero]; ring
    · simp only [Function.comp_apply, lhs, rhs, Fin.mk_one, jacobianD_apply,
        wienerMatrix_mulVec_one, hx0, hx1, hd1, Matrix.cons_val_one, Matrix.cons_val_zero]
    · simp only [Function.comp_apply, lhs, rhs, Fin.reduceFinMk, jacobianD_apply,
        wienerMatrix_mulVec_two, hx1, hx2, hd2, Matrix.cons_val_two, Matrix.vecTail,
        Matrix.vecHead]; rfl
  have htend_within : Tendsto seq atTop (𝓝[P] (a₁, a₂, a₃)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq
      (h1.prodMk_nhds (h2.prodMk_nhds h3)) (Eventually.of_forall hseq_mem)
  exact tendsto_nhds_unique
    ((hcont_lhs (a₁, a₂, a₃) ⟨ha₁, ha₂, ha₃⟩).tendsto.comp htend_within)
    (((hcont_rhs (a₁, a₂, a₃) ⟨ha₁, ha₂, ha₃⟩).tendsto.comp htend_within).congr'
      (hseq_eq.mono fun _ h ↦ h.symm))

/-- Closed-form divided-difference formulas for the period sensitivity vector
`D = A *ᵥ oneCyclePoint A T lam` when the decay rates `a₁, a₂, a₃` are pairwise distinct. -/
theorem jacobianD_oneCyclePoint_distinct {a₁ a₂ a₃ g₁ g₂ T lam : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃) (hT : 0 < T) :
    let A := wienerMatrix a₁ a₂ a₃ g₁ g₂
    jacobianD A (oneCyclePoint A T lam) 0 = -lam * a₁ / (Real.exp (a₁ * T) - 1) ∧
      jacobianD A (oneCyclePoint A T lam) 1 =
        lam * g₁ * Lagrange.dividedDiff ![a₁, a₂] (fun a ↦ a / (Real.exp (a * T) - 1)) ∧
      jacobianD A (oneCyclePoint A T lam) 2 =
        -lam * g₁ * g₂ *
          Lagrange.dividedDiff ![a₁, a₂, a₃] (fun a ↦ a / (Real.exp (a * T) - 1)) := by
  dsimp only
  set A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  have hsmul : jacobianD A (oneCyclePoint A T lam) = lam • jacobianD A (oneCyclePoint A T 1) := by
    rw [oneCyclePoint_smul, jacobianD_def, jacobianD_def, Matrix.mulVec_smul]
  have hint := jacobianD_oneCyclePoint_eq_intD (g₁ := g₁) (g₂ := g₂) ha₁ ha₂ ha₃ hT
  obtain ⟨hd1, _, hd2⟩ :=
    intDVec_distinct_eq (g₁ := g₁) (g₂ := g₂) ha₁ ha₂ ha₃ ha₁₂ ha₁₃ ha₂₃ hT
  refine ⟨?_, ?_, ?_⟩
  · rw [hsmul, Pi.smul_apply, smul_eq_mul, hint]
    change lam * (-a₁ / (Real.exp (a₁ * T) - 1)) = _
    ring
  · rw [hsmul, Pi.smul_apply, smul_eq_mul, hint, dividedDiff_pair_eq]
    change lam * intD1 a₁ a₂ g₁ T = _
    rw [hd1]
    have h12 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha₁₂
    have h21 : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr ha₁₂.symm
    have he1 : Real.exp (a₁ * T) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₁ hT))).ne'
    have he2 : Real.exp (a₂ * T) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₂ hT))).ne'
    field_simp; ring
  · rw [hsmul, Pi.smul_apply, smul_eq_mul, hint]
    change lam * intD2 a₁ a₂ a₃ g₁ g₂ T = _
    rw [hd2]; ring

/-- **Strict coordinatewise negativity of the period sensitivity vector `D = A *ᵥ X < 0`**: for
arbitrary positive decay rates `0 < a₁, a₂, a₃` (without any distinctness restriction), positive
compartmental gains `0 < g₁, g₂`, positive period `0 < T`, and positive impulse weight `0 < lam`,
every coordinate of `jacobianD A (oneCyclePoint A T lam)` is strictly negative. -/
theorem jacobianD_oneCyclePoint_neg {a₁ a₂ a₃ g₁ g₂ T lam : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) (hlam : 0 < lam) (i : Fin 3) :
    jacobianD (wienerMatrix a₁ a₂ a₃ g₁ g₂)
      (oneCyclePoint (wienerMatrix a₁ a₂ a₃ g₁ g₂) T lam) i < 0 := by
  set A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  have hsmul : jacobianD A (oneCyclePoint A T lam) i =
      lam * jacobianD A (oneCyclePoint A T 1) i := by
    rw [oneCyclePoint_smul, jacobianD_apply, jacobianD_apply, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul]
  rw [hsmul]
  refine mul_neg_of_pos_of_neg hlam ?_
  rw [jacobianD_oneCyclePoint_eq_intD ha₁ ha₂ ha₃ hT]
  fin_cases i
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ha₁)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₁ hT)))
  · exact intD1_neg ha₁ ha₂ hg₁ hT
  · exact intD2_neg ha₁ ha₂ ha₃ hg₁ hg₂ hT

/-- At any nonnegative fixed point `X` of `firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ` under
standing condition **C3**, every coordinate of `jacobianD A X = A *ᵥ X` is strictly negative. -/
theorem jacobianD_fixedPt_neg {a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    {X : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    (hX_nonneg : ∀ j, 0 ≤ X j)
    (hfix : firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X = X) (i : Fin 3) :
    jacobianD (wienerMatrix a₁ a₂ a₃ g₁ g₂) X i < 0 := by
  have hout : 0 ≤ linearOutput X := linearOutput_apply X ▸ hX_nonneg 2
  obtain ⟨hΦ_pos, hF_pos⟩ := hc3.pos_of_nonneg hout
  rw [(firingMap_eq_self_iff_oneCyclePoint g₁ g₂ ha₁ ha₂ ha₃ hΦ_pos).mp hfix]
  exact jacobianD_oneCyclePoint_neg ha₁ ha₂ ha₃ hg₁ hg₂ hΦ_pos hF_pos i

/-- Coordinatewise nonpositivity `(W * K)_{i,0} ≤ 0` whenever `J > 0`, `D < 0`, `F' ≤ 0`, and
`0 ≤ Φ'`. -/
theorem jacobianWK_nonpos_of_signs {J D : Fin 3 → ℝ} {F' Φ' : ℝ}
    (hJ : ∀ i, 0 < J i) (hD : ∀ i, D i < 0) (hF' : F' ≤ 0) (hΦ' : 0 ≤ Φ')
    (i : Fin 3) (j : Fin 1) :
    (jacobianW J D * jacobianK F' Φ') i j ≤ 0 := by
  rw [jacobianW_mul_jacobianK_apply]
  linarith [mul_nonpos_of_nonneg_of_nonpos (hJ i).le hF',
    mul_nonpos_of_nonpos_of_nonneg (hD i).le hΦ']

/-- Necessary and sufficient condition `(F', Φ') ≠ (0, 0)` for strict coordinatewise negativity
`(W * K)_{i,0} < 0` when `J > 0`, `D < 0`, `F' ≤ 0`, and `0 ≤ Φ'`. -/
theorem jacobianWK_neg_iff_of_signs {J D : Fin 3 → ℝ} {F' Φ' : ℝ}
    (hJ : ∀ i, 0 < J i) (hD : ∀ i, D i < 0) (hF' : F' ≤ 0) (hΦ' : 0 ≤ Φ') :
    (∀ (i : Fin 3) (j : Fin 1), (jacobianW J D * jacobianK F' Φ') i j < 0) ↔
      (F' ≠ 0 ∨ Φ' ≠ 0) := by
  constructor
  · intro hlt
    by_contra hboth
    push Not at hboth
    have h0 := hlt 0 0
    rw [jacobianW_mul_jacobianK_apply, hboth.1, hboth.2, mul_zero, mul_zero, add_zero] at h0
    exact lt_irrefl 0 h0
  · intro hne i j
    rw [jacobianW_mul_jacobianK_apply]
    rcases hne with hF_ne | hΦ_ne
    · linarith [mul_neg_of_pos_of_neg (hJ i) (lt_of_le_of_ne hF' hF_ne),
        mul_nonpos_of_nonpos_of_nonneg (hD i).le hΦ']
    · linarith [mul_nonpos_of_nonneg_of_nonpos (hJ i).le hF',
        mul_neg_of_neg_of_pos (hD i) (lt_of_le_of_ne hΦ' hΦ_ne.symm)]

private lemma fixedPt_pos_output {a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    {X : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    (hX_nonneg : ∀ k, 0 ≤ X k)
    (hfix : firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X = X) :
    0 < Φ (linearOutput X) ∧ 0 < linearOutput X := by
  obtain ⟨hΦ_pos, hF_pos⟩ := hc3.pos_of_nonneg (linearOutput_apply X ▸ hX_nonneg 2)
  have hfp := (firingMap_eq_self_iff_oneCyclePoint g₁ g₂ ha₁ ha₂ ha₃ hΦ_pos).mp hfix
  refine ⟨hΦ_pos, ?_⟩
  rw [linearOutput_apply, hfp]
  exact oneCyclePoint_pos ha₁ ha₂ ha₃ hg₁ hg₂ hΦ_pos hF_pos 2

/-- **Nonpositivity of `W K` under C2 and C3**: at any nonnegative fixed point `X` of
`firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ`, standing conditions **C2** and **C3** imply
`(W * K)_{i,0} = J_i F'(ȳ₀) + D_i Φ'(ȳ₀) ≤ 0` for every coordinate `i`. -/
theorem jacobianWK_nonpos {a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    {X : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hc2 : IsNegativeFeedbackModulation F Φ)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    (hX_nonneg : ∀ k, 0 ≤ X k)
    (hfix : firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X = X) (i : Fin 3) (j : Fin 1) :
    (jacobianW (jacobianJ (wienerMatrix a₁ a₂ a₃ g₁ g₂) (Φ (linearOutput X)))
        (jacobianD (wienerMatrix a₁ a₂ a₃ g₁ g₂) X) *
      jacobianK (deriv F (linearOutput X)) (deriv Φ (linearOutput X))) i j ≤ 0 := by
  obtain ⟨hΦ_pos, hy_pos⟩ := fixedPt_pos_output ha₁ ha₂ ha₃ hg₁ hg₂ hc3 hX_nonneg hfix
  exact jacobianWK_nonpos_of_signs (jacobianJ_pos a₁ a₂ a₃ hg₁ hg₂ hΦ_pos)
    (jacobianD_fixedPt_neg ha₁ ha₂ ha₃ hg₁ hg₂ hc3 hX_nonneg hfix)
    (hc2.deriv_F_nonpos hy_pos) (hc2.deriv_Phi_nonneg hy_pos) i j

/-- **Necessary and sufficient condition for strict negative feedback `W K < 0` under C2 and C3**:
at any nonnegative fixed point `X`, `(W * K)_{i,0} < 0` for all `i` if and only if at least one
modulation derivative at `ȳ₀ = linearOutput X` is nonzero (`(F'(ȳ₀), Φ'(ȳ₀)) ≠ (0, 0)`). -/
theorem jacobianWK_neg_iff {a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    {X : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hc2 : IsNegativeFeedbackModulation F Φ)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    (hX_nonneg : ∀ k, 0 ≤ X k)
    (hfix : firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X = X) :
    (∀ (i : Fin 3) (j : Fin 1),
      (jacobianW (jacobianJ (wienerMatrix a₁ a₂ a₃ g₁ g₂) (Φ (linearOutput X)))
          (jacobianD (wienerMatrix a₁ a₂ a₃ g₁ g₂) X) *
        jacobianK (deriv F (linearOutput X)) (deriv Φ (linearOutput X))) i j < 0) ↔
      (deriv F (linearOutput X) ≠ 0 ∨ deriv Φ (linearOutput X) ≠ 0) := by
  obtain ⟨hΦ_pos, hy_pos⟩ := fixedPt_pos_output ha₁ ha₂ ha₃ hg₁ hg₂ hc3 hX_nonneg hfix
  exact jacobianWK_neg_iff_of_signs (jacobianJ_pos a₁ a₂ a₃ hg₁ hg₂ hΦ_pos)
    (jacobianD_fixedPt_neg ha₁ ha₂ ha₃ hg₁ hg₂ hc3 hX_nonneg hfix)
    (hc2.deriv_F_nonpos hy_pos) (hc2.deriv_Phi_nonneg hy_pos)

/-- Strict negative feedback `W K < 0` holds whenever `deriv F (linearOutput X) < 0` or
`0 < deriv Φ (linearOutput X)` under **C2** and **C3**. -/
theorem jacobianWK_neg {a₁ a₂ a₃ g₁ g₂ F₁ F₂ Φ₁ Φ₂ : ℝ} {F Φ : ℝ → ℝ}
    {X : Fin 3 → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hc2 : IsNegativeFeedbackModulation F Φ)
    (hc3 : IsBoundedPositiveModulation F Φ F₁ F₂ Φ₁ Φ₂)
    (hX_nonneg : ∀ k, 0 ≤ X k)
    (hfix : firingMap (wienerMatrix a₁ a₂ a₃ g₁ g₂) F Φ X = X)
    (hstrict : deriv F (linearOutput X) < 0 ∨ 0 < deriv Φ (linearOutput X))
    (i : Fin 3) (j : Fin 1) :
    (jacobianW (jacobianJ (wienerMatrix a₁ a₂ a₃ g₁ g₂) (Φ (linearOutput X)))
        (jacobianD (wienerMatrix a₁ a₂ a₃ g₁ g₂) X) *
      jacobianK (deriv F (linearOutput X)) (deriv Φ (linearOutput X))) i j < 0 :=
  (jacobianWK_neg_iff ha₁ ha₂ ha₃ hg₁ hg₂ hc2 hc3 hX_nonneg hfix).mpr
    (hstrict.imp ne_of_lt ne_of_gt) i j

/-- **Smooth C1--C3 counterexample on the nominal NMB plant when both slopes vanish**: constant
`C^∞` modulation functions `F ≡ 300` and `Φ ≡ 20` on `nmbMatrix alphaBar` satisfy **C1**, **C2**,
and **C3**, possess a unique strictly positive `1`-cycle `X`, yet satisfy `W K = 0` rather than
`W K < 0` because `(F'(ȳ₀), Φ'(ȳ₀)) = (0, 0)`. -/
theorem exists_c1_c2_c3_smooth_jacobianWK_eq_zero :
    ∃ (F Φ : ℝ → ℝ) (X : Fin 3 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) F ∧ ContDiff ℝ (⊤ : ℕ∞) Φ ∧
      IsContinuousMonotoneModulation F Φ ∧
      IsNegativeFeedbackModulation F Φ ∧
      IsBoundedPositiveModulation F Φ 150 400 11 50 ∧
      (∀ i, 0 < X i) ∧
      firingMap (nmbMatrix alphaBar) F Φ X = X ∧
      jacobianW (jacobianJ (nmbMatrix alphaBar) (Φ (linearOutput X)))
          (jacobianD (nmbMatrix alphaBar) X) *
        jacobianK (deriv F (linearOutput X)) (deriv Φ (linearOutput X)) = 0 := by
  let F : ℝ → ℝ := fun _ ↦ 300
  let Φ : ℝ → ℝ := fun _ ↦ 20
  let X : Fin 3 → ℝ := oneCyclePoint (nmbMatrix alphaBar) 20 300
  have hc2 : IsNegativeFeedbackModulation F Φ :=
    isNegativeFeedbackModulation_iff.mpr ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl⟩
  have hc1 : IsContinuousMonotoneModulation F Φ :=
    hc2.isContinuousMonotoneModulation continuousOn_const continuousOn_const
  have hc3 : IsBoundedPositiveModulation F Φ 150 400 11 50 := by
    rw [isBoundedPositiveModulation_iff]; norm_num [F, Φ]
  obtain ⟨ha₁, ha₁₂, ha₂₃⟩ := nmb_decay_rates_strict_chain alphaBar_pos
  obtain ⟨hg₁, hg₂⟩ := nmb_gains_pos alphaBar_pos
  have hX_pos : ∀ i, 0 < X i := fun i ↦ by
    dsimp [X]; rw [nmbMatrix_def]
    exact oneCyclePoint_pos ha₁ (ha₁.trans ha₁₂) ((ha₁.trans ha₁₂).trans ha₂₃) hg₁ hg₂
      (by norm_num) (by norm_num) i
  have hfix : firingMap (nmbMatrix alphaBar) F Φ X = X := by
    rw [nmbMatrix_def]
    exact (firingMap_eq_self_iff_oneCyclePoint _ _ ha₁ (ha₁.trans ha₁₂)
      ((ha₁.trans ha₁₂).trans ha₂₃) (by norm_num [Φ])).mpr rfl
  have hdF : deriv F (linearOutput X) = 0 := (hasDerivAt_const (linearOutput X) (300 : ℝ)).deriv
  have hdΦ : deriv Φ (linearOutput X) = 0 := (hasDerivAt_const (linearOutput X) (20 : ℝ)).deriv
  refine ⟨F, Φ, X, contDiff_const, contDiff_const, hc1, hc2, hc3, hX_pos, hfix, ?_⟩
  ext i j
  rw [jacobianW_mul_jacobianK_apply, hdF, hdΦ, mul_zero, mul_zero, add_zero]
  rfl

/-! ### 3. Weighted row-sum Schur stability and linearized N&S criterion -/

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

/-- **Weighted row-sum (`ℓ^∞`) Schur stability criterion**: if a positive weight vector `w > 0`
satisfies `∑ j, |M i j| * w j ≤ γ * w i` for every row `i` with `0 ≤ γ < 1`, then `M` is
Schur-stable (`M ^ k → 0` as `k → ∞`). -/
theorem isSchurStable_of_weighted_row_sum_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {w : n → ℝ} {γ : ℝ}
    (hw : ∀ i, 0 < w i) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hrow : ∀ i, ∑ j, |M i j| * w j ≤ γ * w i) :
    M.IsSchurStable := by
  have hpow : ∀ (k : ℕ) (i : n), ∑ j, |(M ^ k) i j| * w j ≤ γ ^ k * w i := by
    intro k; induction k with
    | zero =>
      intro i
      have hsum1 : ∑ j : n, |(1 : Matrix n n ℝ) i j| * w j = w i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Matrix.one_apply_ne' hji]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      simp [pow_zero, hsum1]
    | succ k ih =>
      intro i; rw [pow_succ']
      calc ∑ j, |(M * M ^ k) i j| * w j
          ≤ ∑ j, (∑ l, |M i l| * |(M ^ k) l j|) * w j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              (by
                rw [Matrix.mul_apply]
                exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
                  (Finset.sum_congr rfl fun l _ ↦ abs_mul _ _)) (hw j).le
        _ = ∑ l, |M i l| * (∑ j, |(M ^ k) l j| * w j) := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ l, |M i l| * (γ ^ k * w l) :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (ih l) (abs_nonneg _)
        _ = γ ^ k * (∑ l, |M i l| * w l) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ ≤ γ ^ k * (γ * w i) := mul_le_mul_of_nonneg_left (hrow i) (pow_nonneg hγ0 k)
        _ = γ ^ (k + 1) * w i := by rw [pow_succ]; ring
  refine tendsto_matrix_iff.mpr fun i j ↦ ?_
  have hzero : Tendsto (fun k : ℕ ↦ (w i / w j) * γ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul (w i / w j)
  refine squeeze_zero_norm' (Eventually.of_forall fun k ↦ ?_) hzero
  rw [Real.norm_eq_abs]
  have hle : |(M ^ k) i j| * w j ≤ γ ^ k * w i :=
    (Finset.single_le_sum (f := fun l ↦ |(M ^ k) i l| * w l)
      (fun l _ ↦ mul_nonneg (abs_nonneg _) (hw l).le)
      (Finset.mem_univ j)).trans (hpow k i)
  exact ((le_div_iff₀ (hw j)).mpr hle).trans_eq (by ring)

/-- Spectral-radius corollary of `isSchurStable_of_weighted_row_sum_le`. -/
theorem spectralRadius_lt_one_of_weighted_row_sum_le {n : Type*} [Fintype n]
    [Nonempty n] {M : Matrix n n ℝ} {w : n → ℝ} {γ : ℝ}
    (hw : ∀ i, 0 < w i) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hrow : ∀ i, ∑ j, |M i j| * w j ≤ γ * w i) :
    spectralRadius ℂ (M.map Complex.ofRealHom) < 1 := by
  classical
  exact Matrix.isSchurStable_iff_spectralRadius_lt_one.mp
    (isSchurStable_of_weighted_row_sum_le hw hγ0 hγ1 hrow)

private lemma iterate_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) (v : Fin 3 → ℝ) :
    (fun x : Fin 3 → ℝ ↦ M *ᵥ x)^[k] v = (M ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- **Necessary and sufficient Schur condition for linearized discrete dynamics**: the origin is
locally asymptotically stable for `v ↦ M *ᵥ v` on `Fin 3 → ℝ` if and only if `M.IsSchurStable`. -/
theorem isDiscreteLocallyAsymptoticallyStable_mulVec_iff_isSchurStable
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (fun v : Fin 3 → ℝ ↦ M *ᵥ v) 0 ↔
      M.IsSchurStable := by
  constructor
  · intro hstab
    obtain ⟨_, r, hr_pos, hattr⟩ :=
      (Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm.mp hstab)
    rw [Matrix.isSchurStable_iff]
    refine tendsto_matrix_iff.mpr fun i j ↦ ?_
    let c : ℝ := r / 2
    have hc_pos : 0 < c := half_pos hr_pos
    let ej : Fin 3 → ℝ := Pi.single j c
    have hej_norm : ‖ej - 0‖ < r := by
      rw [sub_zero, pi_norm_lt_iff hr_pos]; intro l
      by_cases hlj : l = j
      · subst hlj; simp [ej, c, Real.norm_eq_abs, abs_of_pos hr_pos]; linarith
      · simpa [ej, Pi.single_eq_of_ne hlj] using hr_pos
    have hcoord : ∀ k : ℕ, |c * (M ^ k) i j| ≤ ‖(fun v : Fin 3 → ℝ ↦ M *ᵥ v)^[k] ej - 0‖ := by
      intro k; rw [sub_zero, iterate_mulVec]
      have hval : ((M ^ k) *ᵥ ej) i = c * (M ^ k) i j := by
        simp only [ej, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [← hval, ← Real.norm_eq_abs]; exact norm_le_pi_norm ((M ^ k) *ᵥ ej) i
    simpa [mul_zero, inv_mul_cancel_left₀ hc_pos.ne'] using
      (squeeze_zero_norm hcoord (hattr ej hej_norm)).const_mul c⁻¹
  · intro hschur
    have hfd : HasFDerivAt (fun v : Fin 3 → ℝ ↦ M *ᵥ v)
        (Matrix.mulVecLin M).toContinuousLinearMap 0 :=
      ContinuousLinearMap.hasFDerivAt (Matrix.mulVecLin M).toContinuousLinearMap
    exact Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
      (Matrix.mulVec_zero M) hfd hschur

/-- Spectral-radius form of `isDiscreteLocallyAsymptoticallyStable_mulVec_iff_isSchurStable`. -/
theorem isDiscreteLocallyAsymptoticallyStable_mulVec_iff_spectralRadius_lt_one
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (fun v : Fin 3 → ℝ ↦ M *ᵥ v) 0 ↔
      spectralRadius ℂ (M.map Complex.ofRealHom) < 1 :=
  (isDiscreteLocallyAsymptoticallyStable_mulVec_iff_isSchurStable M).trans
    Matrix.isSchurStable_iff_spectralRadius_lt_one

/-- Equivalence between `IsSchurStable` and `spectralRadius < 1` for `firingMapJacobian`. -/
theorem isSchurStable_firingMapJacobian_iff_spectralRadius_lt_one
    (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ) (X : Fin 3 → ℝ) :
    (firingMapJacobian A F Φ X).IsSchurStable ↔
      spectralRadius ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom) < 1 :=
  Matrix.isSchurStable_iff_spectralRadius_lt_one

/-- **Necessary and sufficient spectral-radius condition for the linearized Poincaré map**: the
linearized perturbation dynamics `δX ↦ Q'(X) *ᵥ δX` is locally asymptotically stable at `0` if and
only if `spectralRadius ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom) < 1`. -/
theorem isDiscreteLocallyAsymptoticallyStable_linearized_firingMap_iff
    (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ) (X : Fin 3 → ℝ) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (fun v : Fin 3 → ℝ ↦ firingMapJacobian A F Φ X *ᵥ v) 0 ↔
      spectralRadius ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom) < 1 :=
  isDiscreteLocallyAsymptoticallyStable_mulVec_iff_spectralRadius_lt_one
    (firingMapJacobian A F Φ X)

/-- **Local asymptotic stability of a `1`-cycle**: if `X` is a fixed point of `firingMap A F Φ`,
`F` and `Φ` are differentiable at `linearOutput X`, and `spectralRadius (Q'(X)) < 1`, then `X` is
locally asymptotically stable for `firingMap A F Φ`. -/
theorem isDiscreteLocallyAsymptoticallyStable_firingMap
    {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ} {X : Fin 3 → ℝ}
    (hfix : firingMap A F Φ X = X)
    (hF : DifferentiableAt ℝ F (linearOutput X))
    (hΦ : DifferentiableAt ℝ Φ (linearOutput X))
    (hρ : spectralRadius ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom) < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (firingMap A F Φ) X :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable hfix
    (hasFDerivAt_firingMap_of_differentiableAt hF hΦ)
    (Matrix.isSchurStable_iff_spectralRadius_lt_one.mpr hρ)

/-- **Local geometric transient convergence rate to a `1`-cycle**: when `spectralRadius (Q'(X)) < 1`
at a differentiable fixed point `X`, nearby discrete pre-firing states converge exponentially
`‖(firingMap A F Φ)^[n] X₀ - X‖ ≤ C * γ ^ n * ‖X₀ - X‖` for some `γ ∈ (0, 1)`. -/
theorem exists_exponential_bound_firingMap
    {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ} {X : Fin 3 → ℝ}
    (hfix : firingMap A F Φ X = X)
    (hF : DifferentiableAt ℝ F (linearOutput X))
    (hΦ : DifferentiableAt ℝ Φ (linearOutput X))
    (hρ : spectralRadius ℂ ((firingMapJacobian A F Φ X).map Complex.ofRealHom) < 1) :
    ∃ δ > 0, ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ X₀ : Fin 3 → ℝ, ‖X₀ - X‖ < δ → ∀ n : ℕ,
        ‖(firingMap A F Φ)^[n] X₀ - X‖ ≤ C * γ ^ n * ‖X₀ - X‖ :=
  Dynamics.exists_norm_iterate_sub_le_of_isSchurStable hfix
    (hasFDerivAt_firingMap_of_differentiableAt hF hΦ)
    (Matrix.isSchurStable_iff_spectralRadius_lt_one.mpr hρ)

private lemma tendsto_linearOutput_of_tendsto {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ}
    {X₀ X : Fin 3 → ℝ}
    (htend : Tendsto (fun n : ℕ ↦ (firingMap A F Φ)^[n] X₀) atTop (𝓝 X)) :
    Tendsto (fun n : ℕ ↦ linearOutput ((firingMap A F Φ)^[n] X₀))
      atTop (𝓝 (linearOutput X)) := by
  have heq : (fun n : ℕ ↦ linearOutput ((firingMap A F Φ)^[n] X₀)) =
      fun n : ℕ ↦ (firingMap A F Φ)^[n] X₀ 2 := funext fun _ ↦ linearOutput_apply _
  rw [heq, linearOutput_apply]
  exact (continuous_apply 2).continuousAt.tendsto.comp htend

/-- Convergence of the inter-firing intervals `t_{n+1} - t_n` to the stationary period
`Φ (linearOutput X)` along any orbit converging to `X`. -/
theorem tendsto_interFiringPeriod_of_tendsto_firingMap
    (A : Matrix (Fin 3) (Fin 3) ℝ) {F Φ : ℝ → ℝ} {X₀ X : Fin 3 → ℝ} (t₀ : ℝ)
    (hΦ_cont : ContinuousAt Φ (linearOutput X))
    (htend : Tendsto (fun n : ℕ ↦ (firingMap A F Φ)^[n] X₀) atTop (𝓝 X)) :
    Tendsto (fun n : ℕ ↦ firingTimes A F Φ X₀ t₀ (n + 1) - firingTimes A F Φ X₀ t₀ n)
      atTop (𝓝 (Φ (linearOutput X))) := by
  have hper : (fun n : ℕ ↦ firingTimes A F Φ X₀ t₀ (n + 1) - firingTimes A F Φ X₀ t₀ n) =
      fun n : ℕ ↦ Φ (linearOutput ((firingMap A F Φ)^[n] X₀)) := by funext n; simp
  rw [hper]
  exact hΦ_cont.tendsto.comp (tendsto_linearOutput_of_tendsto htend)

/-- Convergence of the bolus weights `λ_n = F (C X_n)` to `F (linearOutput X)` along any orbit
converging to `X`. -/
theorem tendsto_bolusWeight_of_tendsto_firingMap
    (A : Matrix (Fin 3) (Fin 3) ℝ) {F Φ : ℝ → ℝ} {X₀ X : Fin 3 → ℝ}
    (hF_cont : ContinuousAt F (linearOutput X))
    (htend : Tendsto (fun n : ℕ ↦ (firingMap A F Φ)^[n] X₀) atTop (𝓝 X)) :
    Tendsto (fun n : ℕ ↦ F (linearOutput ((firingMap A F Φ)^[n] X₀)))
      atTop (𝓝 (F (linearOutput X))) :=
  hF_cont.tendsto.comp (tendsto_linearOutput_of_tendsto htend)

private lemma norm_mulVec_le_entrySum (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    ‖M *ᵥ v‖ ≤ (∑ i : Fin 3, ∑ j : Fin 3, |M i j|) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    (norm_nonneg v))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : Fin 3, M i j * v j|
      ≤ ∑ j : Fin 3, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 3, |M i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin 3, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin 3, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ l : Fin 3, ∑ j : Fin 3, |M l j|) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun l : Fin 3 ↦ ∑ j : Fin 3, |M l j|)
            (fun l _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
          (norm_nonneg v)

private lemma continuous_exp_smul_entrySum (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (fun τ : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3, |NormedSpace.exp (τ • A) i j|) := by
  refine continuous_iff_continuousAt.mpr fun τ ↦ ?_
  have h : ∀ i j : Fin 3, ContinuousAt (fun s : ℝ ↦ |NormedSpace.exp (s • A) i j|) τ :=
    fun i j ↦ (Matrix.hasDerivAt_exp_smul_const_apply A τ i j).continuousAt.abs
  simp only [Fin.sum_univ_three]
  exact (((h 0 0).tendsto.add (h 0 1).tendsto).add (h 0 2).tendsto).add
    (((h 1 0).tendsto.add (h 1 1).tendsto).add (h 1 2).tendsto) |>.add
    (((h 2 0).tendsto.add (h 2 1).tendsto).add (h 2 2).tendsto)

/-- **Uniform inter-firing hybrid trajectory convergence (orbital stability)**: along any discrete
orbit `(firingMap A F Φ)^[n] X₀ → X` with `F` continuous at `linearOutput X`, the continuous-time
inter-firing trajectory segments `τ ↦ hybridTrajectory A F Φ X₀ t₀ n (t_n + τ)` converge uniformly
on `[0, T_max]` to the stationary `1`-cycle segment
`τ ↦ wienerTrajectory A 0 (X + F(C X) • B) τ`. -/
theorem tendsto_hybridTrajectory_uniform_on_Icc
    (A : Matrix (Fin 3) (Fin 3) ℝ) {F Φ : ℝ → ℝ} {X₀ X : Fin 3 → ℝ} (t₀ T_max : ℝ)
    (hF_cont : ContinuousAt F (linearOutput X))
    (htend : Tendsto (fun n : ℕ ↦ (firingMap A F Φ)^[n] X₀) atTop (𝓝 X))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ τ ∈ Set.Icc (0 : ℝ) T_max,
      ‖hybridTrajectory A F Φ X₀ t₀ n (firingTimes A F Φ X₀ t₀ n + τ) -
          wienerTrajectory A 0 (X + F (linearOutput X) • inputVec) τ‖ < ε := by
  have hjump : Tendsto
      (fun n : ℕ ↦ (firingMap A F Φ)^[n] X₀ +
        F (linearOutput ((firingMap A F Φ)^[n] X₀)) • inputVec)
      atTop (𝓝 (X + F (linearOutput X) • inputVec)) :=
    htend.add ((tendsto_bolusWeight_of_tendsto_firingMap A hF_cont htend).smul_const inputVec)
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc 0 T_max)
    (continuous_exp_smul_entrySum A).continuousOn
  let K' : ℝ := max K 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hdist := (tendsto_iff_norm_sub_tendsto_zero.mp hjump).eventually
    (gt_mem_nhds (div_pos hε hK'_pos))
  filter_upwards [hdist] with n hn τ hτ
  have hdiff : hybridTrajectory A F Φ X₀ t₀ n (firingTimes A F Φ X₀ t₀ n + τ) -
      wienerTrajectory A 0 (X + F (linearOutput X) • inputVec) τ =
      NormedSpace.exp (τ • A) *ᵥ
        (((firingMap A F Φ)^[n] X₀ +
            F (linearOutput ((firingMap A F Φ)^[n] X₀)) • inputVec) -
          (X + F (linearOutput X) • inputVec)) := by
    simp [hybridTrajectory_def, wienerTrajectory_def, Matrix.mulVec_sub]
  rw [hdiff]
  have hsum_le : ∑ i : Fin 3, ∑ j : Fin 3, |NormedSpace.exp (τ • A) i j| ≤ K' :=
    (hK ⟨τ, hτ, rfl⟩).trans (le_max_left K 1)
  exact (norm_mulVec_le_entrySum _ _).trans_lt
    ((mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hn hK'_pos).trans_eq (mul_div_cancel₀ ε hK'_pos.ne')))

/-! ### 4. `m`-cycle chain-rule Jacobian and `m`-cycle local asymptotic stability -/

/-- Recursive matrix product `(Q^{(m)})'(X) = Q'(Q^{(m-1)}(X)) ⋯ Q'(Q(X)) Q'(X)` representing the
Jacobian of the `m`-fold iterate `(firingMap A F Φ)^[m]` at `X`. -/
noncomputable def mCycleJacobian (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ) :
    ℕ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ
  | 0, _ => 1
  | m + 1, X =>
      firingMapJacobian A F Φ ((firingMap A F Φ)^[m] X) * mCycleJacobian A F Φ m X

/-- Base case `mCycleJacobian A F Φ 0 X = 1`. -/
@[simp, grind =]
theorem mCycleJacobian_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ) (X : Fin 3 → ℝ) :
    mCycleJacobian A F Φ 0 X = 1 := by rfl

/-- Recursive step `mCycleJacobian A F Φ (m + 1) X = Q'(Q^[m](X)) * mCycleJacobian A F Φ m X`. -/
@[simp, grind =]
theorem mCycleJacobian_succ (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ) (m : ℕ)
    (X : Fin 3 → ℝ) :
    mCycleJacobian A F Φ (m + 1) X =
      firingMapJacobian A F Φ ((firingMap A F Φ)^[m] X) * mCycleJacobian A F Φ m X := by rfl

/-- For `m = 1`, `mCycleJacobian A F Φ 1 X` equals `firingMapJacobian A F Φ X`. -/
theorem mCycleJacobian_one (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ) (X : Fin 3 → ℝ) :
    mCycleJacobian A F Φ 1 X = firingMapJacobian A F Φ X := by simp

/-- **Chain-rule Jacobian of the `m`-fold firing map `(firingMap A F Φ)^[m]`**: when `F` and `Φ`
are differentiable at `linearOutput ((firingMap A F Φ)^[k] X)` for all `0 ≤ k < m`, the `m`-fold
iterate has Fréchet derivative `mCycleJacobian A F Φ m X` at `X`. -/
theorem hasFDerivAt_iterate_firingMap {A : Matrix (Fin 3) (Fin 3) ℝ}
    {F Φ : ℝ → ℝ} (m : ℕ) {X : Fin 3 → ℝ}
    (hdiff : ∀ k < m,
      DifferentiableAt ℝ F (linearOutput ((firingMap A F Φ)^[k] X)) ∧
        DifferentiableAt ℝ Φ (linearOutput ((firingMap A F Φ)^[k] X))) :
    HasFDerivAt ((firingMap A F Φ)^[m])
      (Matrix.mulVecLin (mCycleJacobian A F Φ m X)).toContinuousLinearMap X := by
  induction m with
  | zero =>
    exact (hasFDerivAt_id X).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  | succ m ih =>
    obtain ⟨hFm, hΦm⟩ := hdiff m (Nat.lt_succ_self m)
    rw [Function.iterate_succ']
    exact ((hasFDerivAt_firingMap_of_differentiableAt (A := A) hFm hΦm).comp X
      (ih fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec])

/-- Equivalence between `IsSchurStable` and `spectralRadius < 1` for `mCycleJacobian`. -/
theorem isSchurStable_mCycleJacobian_iff_spectralRadius_lt_one
    (A : Matrix (Fin 3) (Fin 3) ℝ) (F Φ : ℝ → ℝ) (m : ℕ) (X : Fin 3 → ℝ) :
    (mCycleJacobian A F Φ m X).IsSchurStable ↔
      spectralRadius ℂ ((mCycleJacobian A F Φ m X).map Complex.ofRealHom) < 1 :=
  Matrix.isSchurStable_iff_spectralRadius_lt_one

/-- **Local asymptotic stability of an `m`-cycle**: if `IsMCycle A F Φ m X`, `F` and `Φ` are
differentiable along the `m`-cycle outputs `linearOutput ((firingMap A F Φ)^[k] X)` (`k < m`), and
`spectralRadius ℂ ((mCycleJacobian A F Φ m X).map Complex.ofRealHom) < 1`, then `X` is locally
asymptotically stable for `(firingMap A F Φ)^[m]`. -/
theorem isDiscreteLocallyAsymptoticallyStable_mCycle
    {A : Matrix (Fin 3) (Fin 3) ℝ} {F Φ : ℝ → ℝ} {m : ℕ} {X : Fin 3 → ℝ}
    (hcyc : IsMCycle A F Φ m X)
    (hdiff : ∀ k < m,
      DifferentiableAt ℝ F (linearOutput ((firingMap A F Φ)^[k] X)) ∧
        DifferentiableAt ℝ Φ (linearOutput ((firingMap A F Φ)^[k] X)))
    (hρ : spectralRadius ℂ ((mCycleJacobian A F Φ m X).map Complex.ofRealHom) < 1) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable ((firingMap A F Φ)^[m]) X :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable (isMCycle_iff.mp hcyc).2
    (hasFDerivAt_iterate_firingMap m hdiff)
    (Matrix.isSchurStable_iff_spectralRadius_lt_one.mpr hρ)

end Papers.arxiv_2502_19878
