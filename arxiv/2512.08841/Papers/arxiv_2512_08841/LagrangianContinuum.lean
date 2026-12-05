module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukthesh Mahadev, Marc Gerritsma,
   "Space-time discretization for barotropic flow stemming from a multisymplectic variational
   formulation", arXiv:2512.08841 (v1), https://arxiv.org/abs/2512.08841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lagrangian Continuum Formulation of Barotropic Flow

This module formalizes (under standard Lean axioms) the continuum Lagrangian variational
formulation for inviscid compressible barotropic flow from Mukthesh Mahadev and Marc Gerritsma,
*"Space-time discretization for barotropic flow stemming from a multisymplectic variational
formulation"*, `arXiv:2512.08841v1` (Section 2 and the continuous gauge-pressure reduction in
Section 5.1).

## Main declarations

- **Kinematics and mass conservation**: `deformedConfig`, `materialVelocity`, `materialAccel`,
  `spatialGradVec`, `deformGrad`, `jacobianDet`, `deformedDensity`,
  `jacobianDet_eq_ref_div_deformed`.
- **Thermodynamics, Jacobi's determinant derivative, and Piola–Kirchhoff stress**:
  `materialPressure`, `materialPressure_eq_barotropicPressure`, `matInner`,
  `det_smul_inv_transpose_eq_adjugate_transpose`, `adjugate_transpose_fin_two`,
  `hasDerivAt_matrix_det`, `piolaKirchhoffStress`, `piolaKirchhoffStress_eq_inv_transpose`,
  `hasDerivAt_neg_internalEnergy_det`.
- **Action functional and Euler–Lagrange equivalence**: `kineticDensity`, `potentialDensity`,
  `lagrangianDensity`, `barotropicAction`, `eulerLagrangeResidual`, `actionVariationIntegrand`,
  `weakActionVariation`, `hasDerivAt_lagrangianDensity_variation`,
  `weakActionVariation_eq_neg_eulerLagrangeResidual`.
- **Two-field canonical momentum weak formulations and 2D Piola reduction**:
  `IsPreFinalWeakSolution`, `isPreFinalWeakSolution_of_eulerLagrangeResidual_eq_zero`,
  `rectBoundaryTractionIntegral`, `IsFinalWeakSolution`, `IsGaugeWeakSolution`,
  `piola_identity_2d`, `rectBoundaryTractionIntegral_const_eq_matInner`,
  `isFinalWeakSolution_iff_isGaugeWeakSolution`.

## Source correspondence

- `main.tex`, Section 2:
  - `\label{eq:Jacobian_determinant}`: `deformedDensity`, `jacobianDet_eq_ref_div_deformed`.
  - `\label{eq:material_pressure}`: `materialPressure`, `materialPressure_eq_barotropicPressure`.
  - `\label{eq:lagrangian}`: `kineticDensity`, `potentialDensity`, `lagrangianDensity`,
    `barotropicAction`.
  - `\label{eq:euler-lagrange}`,
    `\label{eq:weak_form}` (L157): `hasDerivAt_matrix_det`, `piolaKirchhoffStress`,
    `eulerLagrangeResidual`, `weakActionVariation`,
    `weakActionVariation_eq_neg_eulerLagrangeResidual`.
  - `\label{eq:pre_final_weak_formulation}`: `IsPreFinalWeakSolution`,
    `isPreFinalWeakSolution_of_eulerLagrangeResidual_eq_zero`.
  - `\label{eq:final_weak_formulation}`: `rectBoundaryTractionIntegral`, `IsFinalWeakSolution`.
- `main.tex`, Section 5.1:
  `IsGaugeWeakSolution`, `piola_identity_2d`, `rectBoundaryTractionIntegral_const_eq_matInner`,
  `isFinalWeakSolution_iff_isGaugeWeakSolution`.

## Source discrepancies

None in Section 2 or in the continuous gauge-pressure reduction `\label{eq:weak_form_start}`
(see `Papers/arxiv_2512_08841/README.md` under `## Formalization Notes` for Section 5–6 discrete
sign/transpose and energy discrepancies).
-/

namespace Papers.arxiv_2512_08841

open Matrix MeasureTheory Set
open scoped Interval ContDiff

public section

/-! ## 1. Kinematics, Deformation Gradient, and Mass Conservation -/

/-- Deformed spatial configuration occupied at time `t` by a reference domain `B` under `φ`. -/
def deformedConfig {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (B : Set (Fin n → ℝ)) (t : ℝ) :
    Set (Fin n → ℝ) := φ t '' B

theorem deformedConfig_def {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (B : Set (Fin n → ℝ)) :
    deformedConfig φ B = fun t ↦ φ t '' B := by rfl

@[simp, grind =]
theorem deformedConfig_apply {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (B : Set (Fin n → ℝ)) (t : ℝ) : deformedConfig φ B t = φ t '' B := by rfl

/-- Material velocity of particle label `X` at time `t` along the flow map `φ`. -/
noncomputable def materialVelocity {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (X : Fin n → ℝ) : Fin n → ℝ := fun i ↦ deriv (fun s ↦ φ s X i) t

theorem materialVelocity_def {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    materialVelocity φ = fun t X i ↦ deriv (fun s ↦ φ s X i) t := by rfl

@[simp, grind =]
theorem materialVelocity_apply {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (X : Fin n → ℝ) (i : Fin n) :
    materialVelocity φ t X i = deriv (fun s ↦ φ s X i) t := by rfl

/-- Material acceleration of particle label `X` at time `t` along the flow map `φ`. -/
noncomputable def materialAccel {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (X : Fin n → ℝ) : Fin n → ℝ := fun i ↦ deriv (fun s ↦ materialVelocity φ s X i) t

theorem materialAccel_def {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    materialAccel φ = fun t X i ↦ deriv (fun s ↦ materialVelocity φ s X i) t := by rfl

@[simp, grind =]
theorem materialAccel_apply {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (X : Fin n → ℝ) (i : Fin n) :
    materialAccel φ t X i = deriv (fun s ↦ deriv (fun τ ↦ φ τ X i) s) t := by rfl

/-- Spatial gradient matrix `(∇ψ)ᵢⱼ = ∂ψᵢ/∂Xⱼ` of a vector field `ψ` at `X`. -/
noncomputable def spatialGradVec {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (X : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun Y ↦ ψ Y i) X (Pi.single j 1)

theorem spatialGradVec_def {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ)) :
    spatialGradVec ψ =
      fun X ↦ Matrix.of fun i j ↦ fderiv ℝ (fun Y ↦ ψ Y i) X (Pi.single j 1) := by rfl

@[simp, grind =]
theorem spatialGradVec_apply {n : ℕ} (ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (X : Fin n → ℝ) (i j : Fin n) :
    spatialGradVec ψ X i j = fderiv ℝ (fun Y ↦ ψ Y i) X (Pi.single j 1) := by rfl

/-- Deformation gradient tensor `F(t, X) = ∇_X φ(t, X)` of the flow map `φ`. -/
noncomputable def deformGrad {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (X : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := spatialGradVec (φ t) X

theorem deformGrad_def {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    deformGrad φ = fun t X ↦ spatialGradVec (φ t) X := by rfl

@[simp, grind =]
theorem deformGrad_apply {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (X : Fin n → ℝ) (i j : Fin n) :
    deformGrad φ t X i j = fderiv ℝ (fun Y ↦ φ t Y i) X (Pi.single j 1) := by rfl

/-- Jacobian determinant `J(t, X) = det(∇_X φ(t, X))` measuring local volume ratio. -/
noncomputable def jacobianDet {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (X : Fin n → ℝ) : ℝ := (deformGrad φ t X).det

theorem jacobianDet_def {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    jacobianDet φ = fun t X ↦ (deformGrad φ t X).det := by rfl

@[simp, grind =]
theorem jacobianDet_apply {n : ℕ} (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (X : Fin n → ℝ) : jacobianDet φ t X = (deformGrad φ t X).det := by rfl

/-- Deformed mass density `ρ(t, X) = ρ₀(X) / J(t, X)` determined by mass conservation. -/
noncomputable def deformedDensity {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ)
    (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (X : Fin n → ℝ) : ℝ :=
  ρ₀ X / jacobianDet φ t X

theorem deformedDensity_def {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ)
    (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    deformedDensity ρ₀ φ = fun t X ↦ ρ₀ X / jacobianDet φ t X := by rfl

@[simp, grind =]
theorem deformedDensity_apply {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ)
    (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (X : Fin n → ℝ) :
    deformedDensity ρ₀ φ t X = ρ₀ X / (deformGrad φ t X).det := by rfl

/-- Lagrangian conservation of mass: for nonzero reference density and nondegenerate Jacobian
determinant, `J = ρ₀ / ρ` and `ρ * J = ρ₀`. -/
theorem jacobianDet_eq_ref_div_deformed {n : ℕ} {ρ₀ : (Fin n → ℝ) → ℝ}
    {φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {X : Fin n → ℝ}
    (hρ : ρ₀ X ≠ 0) (hJ : jacobianDet φ t X ≠ 0) :
    jacobianDet φ t X = ρ₀ X / deformedDensity ρ₀ φ t X ∧
      deformedDensity ρ₀ φ t X * jacobianDet φ t X = ρ₀ X := by
  simp only [deformedDensity_apply, jacobianDet_apply] at hJ ⊢
  exact ⟨(div_div_cancel₀ hρ).symm, div_mul_cancel₀ (ρ₀ X) hJ⟩

/-! ## 2. Thermodynamics, Jacobi's Determinant Formula, and First Piola–Kirchhoff Stress -/

/-- Work-conjugate material pressure `P_W(r, J) = -r ∂W(r, J)/∂J`. -/
noncomputable def materialPressure (W : ℝ → ℝ → ℝ) (r J : ℝ) : ℝ := -r * deriv (W r) J

theorem materialPressure_def (W : ℝ → ℝ → ℝ) :
    materialPressure W = fun r J ↦ -r * deriv (W r) J := by rfl

@[simp, grind =]
theorem materialPressure_apply (W : ℝ → ℝ → ℝ) (r J : ℝ) :
    materialPressure W r J = -(r * deriv (W r) J) := neg_mul r (deriv (W r) J)

/-- First-law thermodynamic consistency: when `W r J = w (r / J)` with `dw/dρ = p(ρ) / ρ²`, the
work-conjugate material pressure equals the barotropic fluid pressure `p (r / J)`. -/
theorem materialPressure_eq_barotropicPressure {W : ℝ → ℝ → ℝ} {w p : ℝ → ℝ}
    {r J : ℝ} (hW : ∀ K, W r K = w (r / K)) (hr : r ≠ 0) (hJ : J ≠ 0)
    (hw : HasDerivAt w (p (r / J) / (r / J) ^ 2) (r / J)) :
    materialPressure W r J = p (r / J) := by
  have hdiv : HasDerivAt (fun K : ℝ ↦ r / K) (r * (-(J ^ 2)⁻¹)) J := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hJ).const_mul r
  have hcomp : HasDerivAt (W r) ((p (r / J) / (r / J) ^ 2) * (r * (-(J ^ 2)⁻¹))) J := by
    rw [funext hW]; exact hw.comp J hdiv
  rw [materialPressure_apply, hcomp.deriv]; field_simp [hr, hJ]

/-- Frobenius inner product `A : B = ∑ᵢ ∑ⱼ Aᵢⱼ Bᵢⱼ` on real `m × n` matrices. -/
def matInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

theorem matInner_def {m n : ℕ} :
    matInner (m := m) (n := n) = fun A B ↦ ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by rfl

@[simp, grind =]
theorem matInner_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by rfl

theorem matInner_smul_left {m n : ℕ} (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) :
    matInner (c • A) B = c * matInner A B := by
  simp_rw [matInner_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem matInner_sub_left {m n : ℕ} (A₁ A₂ B : Matrix (Fin m) (Fin n) ℝ) :
    matInner (A₁ - A₂) B = matInner A₁ B - matInner A₂ B := by
  simp_rw [matInner_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Cofactor identity relating `det(F) • (F⁻¹)ᵀ` to `(F.adjugate)ᵀ` for nonsingular `F`. -/
theorem det_smul_inv_transpose_eq_adjugate_transpose {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℝ) (hF : IsUnit F.det) : F.det • (F⁻¹)ᵀ = F.adjugateᵀ := by
  have hadj : F.det • F⁻¹ = F.adjugate := by
    calc F.det • F⁻¹ = F⁻¹ * (F.det • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [Matrix.mul_smul, Matrix.mul_one]
      _ = (F⁻¹ * F) * F.adjugate := by rw [← Matrix.mul_adjugate, Matrix.mul_assoc]
      _ = F.adjugate := by rw [Matrix.nonsing_inv_mul _ hF, Matrix.one_mul]
  rw [← Matrix.transpose_smul, hadj]

/-- Explicit `2 × 2` cofactor matrix formula for `(F.adjugate)ᵀ`. -/
theorem adjugate_transpose_fin_two (F : Matrix (Fin 2) (Fin 2) ℝ) :
    F.adjugateᵀ = !![F 1 1, -F 1 0; -F 0 1, F 0 0] := by
  rw [Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma adjugate_transpose_apply_eq_det_updateCol {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    A.adjugateᵀ i j = (A.updateCol j (Pi.single i 1)).det := by
  rw [Matrix.adjugate_transpose, Matrix.adjugate_apply,
    ← Matrix.det_transpose (A.updateCol j (Pi.single i 1))]
  congr 1; ext r c; simp [Matrix.updateRow_apply, Matrix.updateCol_apply]

/-- Jacobi's formula: `d/dt det(F(t)) = (adj F(t))ᵀ : F'(t)` for a differentiable matrix curve. -/
theorem hasDerivAt_matrix_det {n : ℕ} {F F' : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' t i j) t) :
    HasDerivAt (fun s ↦ (F s).det) (matInner (F t).adjugateᵀ (F' t)) t := by
  have hdet_fun : (fun s ↦ (F s).det) = fun s ↦
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, F s (σ j) j :=
    funext fun s ↦ Matrix.det_apply' (F s)
  rw [hdet_fun]
  have hraw : HasDerivAt
      (fun s ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, F s (σ j) j)
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ j : Fin n, (∏ k ∈ Finset.univ.erase j, F t (σ k) k) * F' t (σ j) j) t := by
    refine HasDerivAt.fun_sum fun σ _ ↦ ?_
    simpa only [smul_eq_mul] using
      (HasDerivAt.fun_finsetProd fun j _ ↦ hF (σ j) j).const_mul (Equiv.Perm.sign σ : ℝ)
  convert hraw using 1
  have hcol : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n),
      (∏ k : Fin n, (F t).updateCol j (Pi.single i 1) (σ k) k) =
        (if σ j = i then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase j, F t (σ k) k := by
    intro σ i j
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [Matrix.updateCol_self, Pi.single_apply, eq_comm]
    · exact Finset.prod_congr rfl fun k hk ↦ Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)
  calc matInner (F t).adjugateᵀ (F' t)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℝ) *
            ((if σ j = i then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase j, F t (σ k) k)) *
            F' t i j := by
        rw [matInner_apply]
        simp_rw [adjugate_transpose_apply_eq_det_updateCol, Matrix.det_apply', Finset.sum_mul,
          hcol]
    _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
          ((Equiv.Perm.sign σ : ℝ) *
            ((if σ j = i then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase j, F t (σ k) k)) *
            F' t i j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ((∏ k ∈ Finset.univ.erase j, F t (σ k) k) * F' t (σ j) j) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.sum_eq_single (σ j)]
        · simp [mul_assoc]
        · intro i _ hi; simp [hi.symm]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∑ j : Fin n, (∏ k ∈ Finset.univ.erase j, F t (σ k) k) * F' t (σ j) j := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

/-- First Piola–Kirchhoff stress tensor `P = P_W(r, det F) (adj F)ᵀ`. -/
noncomputable def piolaKirchhoffStress {n : ℕ} (W : ℝ → ℝ → ℝ) (r : ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  materialPressure W r F.det • F.adjugateᵀ

theorem piolaKirchhoffStress_def {n : ℕ} (W : ℝ → ℝ → ℝ) :
    piolaKirchhoffStress (n := n) W = fun r F ↦ materialPressure W r F.det • F.adjugateᵀ := by
  rfl

@[simp, grind =]
theorem piolaKirchhoffStress_apply {n : ℕ} (W : ℝ → ℝ → ℝ) (r : ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    piolaKirchhoffStress W r F i j = -(r * deriv (W r) F.det) * F.adjugate j i := by
  simp [piolaKirchhoffStress]

/-- For nonsingular deformation gradients, `piolaKirchhoffStress` equals `(P_W * J) • (F⁻¹)ᵀ`. -/
theorem piolaKirchhoffStress_eq_inv_transpose {n : ℕ} (W : ℝ → ℝ → ℝ) (r : ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (hF : IsUnit F.det) :
    piolaKirchhoffStress W r F = (materialPressure W r F.det * F.det) • (F⁻¹)ᵀ := by
  rw [congrFun₂ (piolaKirchhoffStress_def W) r F,
    ← det_smul_inv_transpose_eq_adjugate_transpose F hF, smul_smul]

/-- Chain-rule derivative of `-r W(r, det F(s))` in terms of the first Piola–Kirchhoff stress. -/
theorem hasDerivAt_neg_internalEnergy_det {n : ℕ} {W : ℝ → ℝ → ℝ} {r : ℝ}
    {F F' : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hF : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' t i j) t)
    (hW : DifferentiableAt ℝ (W r) (F t).det) :
    HasDerivAt (fun s ↦ -r * W r (F s).det)
      (matInner (piolaKirchhoffStress W r (F t)) (F' t)) t := by
  have hcomp : HasDerivAt (fun s ↦ W r (F s).det)
      (deriv (W r) (F t).det * matInner (F t).adjugateᵀ (F' t)) t :=
    hW.hasDerivAt.comp t (hasDerivAt_matrix_det hF)
  convert hcomp.const_mul (-r) using 1
  rw [congrFun₂ (piolaKirchhoffStress_def W) r (F t), matInner_smul_left, materialPressure_apply]
  ring

/-! ## 3. Lagrangian Density, Action, First Variation, and Euler–Lagrange Equations -/

/-- Kinetic energy density `(1 / 2) ρ₀(X) |φ̇(t, X)|²` using Euclidean inner product `v ⬝ᵥ v`. -/
noncomputable def kineticDensity {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ)
    (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (X : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ρ₀ X * (materialVelocity φ t X ⬝ᵥ materialVelocity φ t X)

theorem kineticDensity_def {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ)
    (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    kineticDensity ρ₀ φ =
      fun t X ↦ (1 / 2 : ℝ) * ρ₀ X * (materialVelocity φ t X ⬝ᵥ materialVelocity φ t X) := by rfl

@[simp, grind =]
theorem kineticDensity_apply {n : ℕ} (ρ₀ : (Fin n → ℝ) → ℝ)
    (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (X : Fin n → ℝ) :
    kineticDensity ρ₀ φ t X =
      2⁻¹ * ρ₀ X * ∑ i : Fin n, deriv (fun s ↦ φ s X i) t * deriv (fun s ↦ φ s X i) t := by
  simp [kineticDensity, dotProduct]

/-- Potential energy density `ρ₀(X) W(ρ₀(X), J(t, X)) + ρ₀(X) U(φ(t, X))`. -/
noncomputable def potentialDensity {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (X : Fin n → ℝ) : ℝ :=
  ρ₀ X * W (ρ₀ X) (jacobianDet φ t X) + ρ₀ X * U (φ t X)

theorem potentialDensity_def {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    potentialDensity W U ρ₀ φ =
      fun t X ↦ ρ₀ X * W (ρ₀ X) (jacobianDet φ t X) + ρ₀ X * U (φ t X) := by rfl

@[simp, grind =]
theorem potentialDensity_apply {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (X : Fin n → ℝ) :
    potentialDensity W U ρ₀ φ t X =
      ρ₀ X * W (ρ₀ X) (deformGrad φ t X).det + ρ₀ X * U (φ t X) := by rfl

/-- Full Lagrangian density `ℒ = T - V` of compressible barotropic flow. -/
noncomputable def lagrangianDensity {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (X : Fin n → ℝ) : ℝ :=
  kineticDensity ρ₀ φ t X - potentialDensity W U ρ₀ φ t X

theorem lagrangianDensity_def {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    lagrangianDensity W U ρ₀ φ =
      fun t X ↦ kineticDensity ρ₀ φ t X - potentialDensity W U ρ₀ φ t X := by rfl

@[simp, grind =]
theorem lagrangianDensity_apply {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (X : Fin n → ℝ) :
    lagrangianDensity W U ρ₀ φ t X =
      2⁻¹ * ρ₀ X * (∑ i : Fin n, deriv (fun s ↦ φ s X i) t * deriv (fun s ↦ φ s X i) t) -
        (ρ₀ X * W (ρ₀ X) (deformGrad φ t X).det + ρ₀ X * U (φ t X)) := by
  simp [lagrangianDensity]

/-- Barotropic action functional `𝒜(φ) = ∫₀ᵀ ∫_B ℒ(φ) dX dt`. -/
noncomputable def barotropicAction {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (B : Set (Fin n → ℝ)) (T : ℝ)
    (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : ℝ :=
  ∫ t in 0..T, ∫ X in B, lagrangianDensity W U ρ₀ φ t X

theorem barotropicAction_def {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (B : Set (Fin n → ℝ)) (T : ℝ) :
    barotropicAction W U ρ₀ B T =
      fun φ ↦ ∫ t in 0..T, ∫ X in B, lagrangianDensity W U ρ₀ φ t X := by rfl

@[simp, grind =]
theorem barotropicAction_apply {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (B : Set (Fin n → ℝ)) (T : ℝ)
    (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    barotropicAction W U ρ₀ B T φ =
      ∫ t in 0..T, ∫ X in B, lagrangianDensity W U ρ₀ φ t X := by rfl

/-- Strong-form Euler–Lagrange momentum balance residual
`ρ₀ φ̈ᵢ + ∑ⱼ ∂(P_W J F⁻ᵀ)ᵢⱼ/∂Xⱼ + ρ₀ ∂U/∂φᵢ`. -/
noncomputable def eulerLagrangeResidual {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (X : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ρ₀ X * materialAccel φ t X i +
    (∑ j : Fin n,
      fderiv ℝ (fun Y ↦ piolaKirchhoffStress W (ρ₀ Y) (deformGrad φ t Y) i j) X (Pi.single j 1)) +
    ρ₀ X * fderiv ℝ U (φ t X) (Pi.single i 1)

theorem eulerLagrangeResidual_def {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    eulerLagrangeResidual W U ρ₀ φ = fun t X i ↦
      ρ₀ X * materialAccel φ t X i +
        (∑ j : Fin n, fderiv ℝ (fun Y ↦ piolaKirchhoffStress W (ρ₀ Y) (deformGrad φ t Y) i j) X
          (Pi.single j 1)) +
        ρ₀ X * fderiv ℝ U (φ t X) (Pi.single i 1) := by rfl

@[simp, grind =]
theorem eulerLagrangeResidual_apply {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (X : Fin n → ℝ) (i : Fin n) :
    eulerLagrangeResidual W U ρ₀ φ t X i =
      ρ₀ X * deriv (fun s ↦ deriv (fun τ ↦ φ τ X i) s) t +
        (∑ j : Fin n, fderiv ℝ
          (fun Y ↦ -(ρ₀ Y * deriv (W (ρ₀ Y)) (deformGrad φ t Y).det) *
            (deformGrad φ t Y).adjugate j i) X (Pi.single j 1)) +
        ρ₀ X * fderiv ℝ U (φ t X) (Pi.single i 1) := by
  simp [eulerLagrangeResidual]

/-- Pointwise directional variation integrand of the barotropic action along `δφ`. -/
noncomputable def actionVariationIntegrand {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ δφ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t : ℝ) (X : Fin n → ℝ) : ℝ :=
  ρ₀ X * (materialVelocity φ t X ⬝ᵥ materialVelocity δφ t X) +
    matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X)) (spatialGradVec (δφ t) X) -
    ρ₀ X * ((fun i ↦ fderiv ℝ U (φ t X) (Pi.single i 1)) ⬝ᵥ δφ t X)

theorem actionVariationIntegrand_def {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ δφ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    actionVariationIntegrand W U ρ₀ φ δφ = fun t X ↦
      ρ₀ X * (materialVelocity φ t X ⬝ᵥ materialVelocity δφ t X) +
        matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X)) (spatialGradVec (δφ t) X) -
        ρ₀ X * ((fun i ↦ fderiv ℝ U (φ t X) (Pi.single i 1)) ⬝ᵥ δφ t X) := by rfl

@[simp, grind =]
theorem actionVariationIntegrand_apply {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (φ δφ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (X : Fin n → ℝ) :
    actionVariationIntegrand W U ρ₀ φ δφ t X =
      ρ₀ X * (materialVelocity φ t X ⬝ᵥ materialVelocity δφ t X) +
        matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X)) (spatialGradVec (δφ t) X) -
        ρ₀ X * ((fun i ↦ fderiv ℝ U (φ t X) (Pi.single i 1)) ⬝ᵥ δφ t X) := by rfl

/-- Weak first variation `δ𝒜(φ; δφ)` of the barotropic action over `[0, T] × B`. -/
noncomputable def weakActionVariation {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (B : Set (Fin n → ℝ)) (T : ℝ)
    (φ δφ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : ℝ :=
  ∫ t in 0..T, ∫ X in B, actionVariationIntegrand W U ρ₀ φ δφ t X

theorem weakActionVariation_def {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (B : Set (Fin n → ℝ)) (T : ℝ) :
    weakActionVariation W U ρ₀ B T =
      fun φ δφ ↦ ∫ t in 0..T, ∫ X in B, actionVariationIntegrand W U ρ₀ φ δφ t X := by rfl

@[simp, grind =]
theorem weakActionVariation_apply {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (B : Set (Fin n → ℝ)) (T : ℝ)
    (φ δφ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    weakActionVariation W U ρ₀ B T φ δφ =
      ∫ t in 0..T, ∫ X in B, actionVariationIntegrand W U ρ₀ φ δφ t X := by rfl

private lemma clm_apply_eq_dotProduct {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    L v = (fun i ↦ L (Pi.single i 1)) ⬝ᵥ v := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]; simp [dotProduct, mul_comm]

/-- Directional first variation of the Lagrangian density along `φ + ε • δφ` at `ε = 0`. -/
theorem hasDerivAt_lagrangianDensity_variation {n : ℕ} {W : ℝ → ℝ → ℝ}
    {U : (Fin n → ℝ) → ℝ} {ρ₀ : (Fin n → ℝ) → ℝ}
    {φ δφ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {X : Fin n → ℝ}
    (hφ_t : ∀ i, DifferentiableAt ℝ (fun s ↦ φ s X i) t)
    (hδφ_t : ∀ i, DifferentiableAt ℝ (fun s ↦ δφ s X i) t)
    (hφ_X : ∀ i, DifferentiableAt ℝ (fun Y ↦ φ t Y i) X)
    (hδφ_X : ∀ i, DifferentiableAt ℝ (fun Y ↦ δφ t Y i) X)
    (hW : DifferentiableAt ℝ (W (ρ₀ X)) (jacobianDet φ t X))
    (hU : DifferentiableAt ℝ U (φ t X)) :
    HasDerivAt (fun ε : ℝ ↦ lagrangianDensity W U ρ₀ (φ + ε • δφ) t X)
      (actionVariationIntegrand W U ρ₀ φ δφ t X) 0 := by
  have hvel_lin : ∀ (ε : ℝ) (i : Fin n), materialVelocity (φ + ε • δφ) t X i =
      materialVelocity φ t X i + ε * materialVelocity δφ t X i := fun ε i ↦ by
    simp only [materialVelocity_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [deriv_fun_add (hφ_t i) ((hδφ_t i).const_mul ε), deriv_const_mul ε (hδφ_t i)]
  have hgrad_lin : ∀ (ε : ℝ) (i j : Fin n), deformGrad (φ + ε • δφ) t X i j =
      deformGrad φ t X i j + ε * spatialGradVec (δφ t) X i j := fun ε i j ↦ by
    simp only [deformGrad_apply, spatialGradVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [fderiv_fun_add (hφ_X i) ((hδφ_X i).const_mul ε), fderiv_const_mul (hδφ_X i) ε,
      add_apply, smul_apply, smul_eq_mul]
  have hkin : HasDerivAt (fun ε : ℝ ↦ kineticDensity ρ₀ (φ + ε • δφ) t X)
      (ρ₀ X * (materialVelocity φ t X ⬝ᵥ materialVelocity δφ t X)) 0 := by
    have hfun : (fun ε : ℝ ↦ kineticDensity ρ₀ (φ + ε • δφ) t X) = fun ε ↦ (1 / 2 : ℝ) * ρ₀ X *
        ∑ i : Fin n, (materialVelocity φ t X i + ε * materialVelocity δφ t X i) *
          (materialVelocity φ t X i + ε * materialVelocity δφ t X i) := by
      ext ε
      simp only [congrFun₂ (kineticDensity_def ρ₀ (φ + ε • δφ)) t X, dotProduct, hvel_lin]
    rw [hfun]
    have hsum : HasDerivAt
        (fun ε : ℝ ↦ ∑ i : Fin n, (materialVelocity φ t X i + ε * materialVelocity δφ t X i) *
          (materialVelocity φ t X i + ε * materialVelocity δφ t X i))
        (∑ i : Fin n, 2 * (materialVelocity φ t X i * materialVelocity δφ t X i)) 0 := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hlin : HasDerivAt
          (fun ε : ℝ ↦ materialVelocity φ t X i + ε * materialVelocity δφ t X i)
          (materialVelocity δφ t X i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (materialVelocity δφ t X i)).const_add
          (materialVelocity φ t X i)
      convert hlin.mul hlin using 1; ring
    convert hsum.const_mul ((1 / 2 : ℝ) * ρ₀ X) using 1
    dsimp only [dotProduct]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint : HasDerivAt (fun ε : ℝ ↦ -ρ₀ X * W (ρ₀ X) (jacobianDet (φ + ε • δφ) t X))
      (matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X)) (spatialGradVec (δφ t) X))
      0 := by
    have hF0 : deformGrad (φ + (0 : ℝ) • δφ) t X = deformGrad φ t X := by
      ext i j; simp
    have hF_d : ∀ i j : Fin n, HasDerivAt (fun ε : ℝ ↦ deformGrad (φ + ε • δφ) t X i j)
        (spatialGradVec (δφ t) X i j) 0 := fun i j ↦ by
      simp_rw [hgrad_lin]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (spatialGradVec (δφ t) X i j)).const_add
        (deformGrad φ t X i j)
    have hW0 : DifferentiableAt ℝ (W (ρ₀ X)) (deformGrad (φ + (0 : ℝ) • δφ) t X).det := by
      rwa [hF0]
    simpa [jacobianDet_apply, hF0] using
      hasDerivAt_neg_internalEnergy_det (F' := fun _ ↦ spatialGradVec (δφ t) X) hF_d hW0
  have hext : HasDerivAt (fun ε : ℝ ↦ ρ₀ X * U ((φ + ε • δφ) t X))
      (ρ₀ X * ((fun i ↦ fderiv ℝ U (φ t X) (Pi.single i 1)) ⬝ᵥ δφ t X)) 0 := by
    have hcurve : HasDerivAt (fun ε : ℝ ↦ φ t X + ε • δφ t X) (δφ t X) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δφ t X)).const_add (φ t X)
    have hU0 : HasFDerivAt U (fderiv ℝ U (φ t X + (0 : ℝ) • δφ t X)) (φ t X + (0 : ℝ) • δφ t X) :=
      by simpa using hU.hasFDerivAt
    have hcomp : HasDerivAt (fun ε : ℝ ↦ ρ₀ X * U ((φ + ε • δφ) t X))
        (ρ₀ X * (fderiv ℝ U (φ t X + (0 : ℝ) • δφ t X)) (δφ t X)) 0 :=
      (hU0.comp_hasDerivAt 0 hcurve).const_mul (ρ₀ X)
    rw [zero_smul, add_zero, clm_apply_eq_dotProduct] at hcomp
    exact hcomp
  have hrew : (fun ε : ℝ ↦ lagrangianDensity W U ρ₀ (φ + ε • δφ) t X) = fun ε ↦
      kineticDensity ρ₀ (φ + ε • δφ) t X + (-ρ₀ X * W (ρ₀ X) (jacobianDet (φ + ε • δφ) t X)) -
        ρ₀ X * U ((φ + ε • δφ) t X) := by
    ext ε; simp only [lagrangianDensity, potentialDensity]; ring
  rw [hrew, congrFun₂ (actionVariationIntegrand_def W U ρ₀ φ δφ) t X]
  exact (hkin.add hint).sub hext

/-! ### Private Regularity and Divergence Helpers -/

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  exact Finset.induction_on Finset.univ (by simpa using continuous_const) fun i s hi ih ↦ by
    simp_rw [Finset.sum_insert hi]; exact (hf i).add ih

private lemma hasDerivAt_uncurry_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × E → ℝ} (hu : Differentiable ℝ u) (t : ℝ) (X : E) :
    HasDerivAt (fun s ↦ u (s, X)) (fderiv ℝ u (t, X) (1, 0)) t := by
  have hemb : HasDerivAt (fun s : ℝ ↦ (s, X)) ((1 : ℝ), (0 : E)) t :=
    HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t X)
  exact (hu (t, X)).hasFDerivAt.comp_hasDerivAt t hemb

private lemma deriv_uncurry_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × E → ℝ} (hu : Differentiable ℝ u) (t : ℝ) (X : E) :
    deriv (fun s ↦ u (s, X)) t = fderiv ℝ u (t, X) (1, 0) :=
  (hasDerivAt_uncurry_fst hu t X).deriv

private lemma deriv_uncurry_snd_real_at {u : ℝ × ℝ → ℝ} {r J : ℝ}
    (hu : DifferentiableAt ℝ u (r, J)) :
    deriv (fun s ↦ u (r, s)) J = fderiv ℝ u (r, J) (0, 1) := by
  have hemb : HasDerivAt (fun s : ℝ ↦ (r, s)) ((0 : ℝ), (1 : ℝ)) J :=
    HasDerivAt.prodMk (hasDerivAt_const J r) (hasDerivAt_id J)
  exact (hu.hasFDerivAt.comp_hasDerivAt J hemb).deriv

private lemma fderiv_uncurry_snd_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × E → ℝ} {t : ℝ} {X : E} (hu : DifferentiableAt ℝ u (t, X)) (v : E) :
    fderiv ℝ (fun Y ↦ u (t, Y)) X v = fderiv ℝ u (t, X) (0, v) := by
  have hcomp := hu.hasFDerivAt.comp X ((hasFDerivAt_const t X).prodMk (hasFDerivAt_id X))
  exact congr($(hcomp.fderiv) v)

private lemma fderiv_uncurry_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × E → ℝ} (hu : Differentiable ℝ u) (t : ℝ) (X v : E) :
    fderiv ℝ (fun Y ↦ u (t, Y)) X v = fderiv ℝ u (t, X) (0, v) :=
  fderiv_uncurry_snd_at (hu (t, X)) v

private lemma contDiff_fderiv_apply_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {u : E → ℝ} (hu : ContDiff ℝ (k + 1) u) (v : E) :
    ContDiff ℝ k (fun x ↦ fderiv ℝ u x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (contDiff_succ_iff_fderiv.mp hu).2.2

private lemma continuous_fderiv_apply_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (v : E) : Continuous (fun x ↦ fderiv ℝ u x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hu.continuous_fderiv one_ne_zero)

private lemma contDiff_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {m : ℕ∞ω} {f : E → Fin n → ℝ} (hf : ContDiff ℝ m f) (i : Fin n) :
    ContDiff ℝ m (fun x ↦ f x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp hf

private lemma continuous_velocity_coord {n : ℕ} {ψ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (i : Fin n) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ materialVelocity ψ p.1 p.2 i) := by
  have hi := contDiff_coord hψ i
  have hfun : (fun p : ℝ × (Fin n → ℝ) ↦ materialVelocity ψ p.1 p.2 i) =
      fun p ↦ fderiv ℝ (fun q : ℝ × (Fin n → ℝ) ↦ ψ q.1 q.2 i) p (1, 0) :=
    funext fun p ↦ deriv_uncurry_fst (hi.differentiable one_ne_zero) p.1 p.2
  rw [hfun]; exact continuous_fderiv_apply_const hi (1, 0)

private lemma contDiff_deformGrad_entry {n : ℕ} {φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (i j : Fin n) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ deformGrad φ p.1 p.2 i j) := by
  have hi := contDiff_coord hφ i
  have hfun : (fun p : ℝ × (Fin n → ℝ) ↦ deformGrad φ p.1 p.2 i j) =
      fun p ↦ fderiv ℝ (fun q : ℝ × (Fin n → ℝ) ↦ φ q.1 q.2 i) p (0, Pi.single j 1) :=
    funext fun p ↦ fderiv_uncurry_snd (hi.differentiable (by norm_num)) p.1 p.2 (Pi.single j 1)
  rw [hfun]; exact contDiff_fderiv_apply_const (k := 1) hi (0, Pi.single j 1)

private lemma continuous_spatialGradVec_entry {n : ℕ} {ψ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (i j : Fin n) :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ spatialGradVec (ψ p.1) p.2 i j) := by
  have hi := contDiff_coord hψ i
  have hfun : (fun p : ℝ × (Fin n → ℝ) ↦ spatialGradVec (ψ p.1) p.2 i j) =
      fun p ↦ fderiv ℝ (fun q : ℝ × (Fin n → ℝ) ↦ ψ q.1 q.2 i) p (0, Pi.single j 1) :=
    funext fun p ↦ fderiv_uncurry_snd (hi.differentiable one_ne_zero) p.1 p.2 (Pi.single j 1)
  rw [hfun]; exact continuous_fderiv_apply_const hi (0, Pi.single j 1)

private lemma contDiff_det_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {m : ℕ∞ω} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ m (fun x ↦ M x i j)) : ContDiff ℝ m (fun x ↦ (M x).det) := by
  have hfun : (fun x ↦ (M x).det) = fun x ↦
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, M x (σ j) j :=
    funext fun x ↦ Matrix.det_apply' (M x)
  rw [hfun]
  exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun j _ ↦ hM (σ j) j)

private lemma contDiff_adjugate_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {m : ℕ∞ω} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ m (fun x ↦ M x i j)) (i j : Fin n) :
    ContDiff ℝ m (fun x ↦ (M x).adjugate i j) := by
  have hfun : (fun x ↦ (M x).adjugate i j) = fun x ↦ ((M x).updateRow j (Pi.single i 1)).det :=
    funext fun x ↦ Matrix.adjugate_apply (M x) i j
  rw [hfun]; refine contDiff_det_matrix fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simpa [Matrix.updateRow_self] using (contDiff_const : ContDiff ℝ m fun _ : E ↦ _)
  · simpa [Matrix.updateRow_ne hr] using hM r c

private lemma hasFDerivAt_matTraction {n : ℕ}
    {P : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {v : (Fin n → ℝ) → (Fin n → ℝ)}
    {X : Fin n → ℝ} (hP : ∀ i j, DifferentiableAt ℝ (fun Y ↦ P Y i j) X)
    (hv : ∀ i, DifferentiableAt ℝ (fun Y ↦ v Y i) X) (j : Fin n) :
    HasFDerivAt (fun Y ↦ ∑ i : Fin n, P Y i j * v Y i)
      (∑ i : Fin n,
        (P X i j • fderiv ℝ (fun Y ↦ v Y i) X + v X i • fderiv ℝ (fun Y ↦ P Y i j) X)) X := by
  have hfun : (fun Y ↦ ∑ i : Fin n, P Y i j * v Y i) =
      ∑ i : Fin n, (fun Y ↦ P Y i j) * (fun Y ↦ v Y i) := by ext Y; simp
  rw [hfun]
  exact HasFDerivAt.sum fun i _ ↦ (hP i j).hasFDerivAt.mul (hv i).hasFDerivAt

private lemma matTraction_divergence_eq {n : ℕ}
    (P : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (v : (Fin n → ℝ) → (Fin n → ℝ))
    (X : Fin n → ℝ) :
    (∑ j : Fin n, (∑ i : Fin n,
      (P X i j • fderiv ℝ (fun Y ↦ v Y i) X + v X i • fderiv ℝ (fun Y ↦ P Y i j) X))
        (Pi.single j 1)) =
      matInner (P X) (spatialGradVec v X) +
        (fun i ↦ ∑ j : Fin n, fderiv ℝ (fun Y ↦ P Y i j) X (Pi.single j 1)) ⬝ᵥ v X := by
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma insertNth_mem_frontier_Icc {m : ℕ} {a b : Fin (m + 1) → ℝ} (hab : a ≤ b)
    (j : Fin (m + 1)) {x : Fin m → ℝ}
    (hx : x ∈ Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove)) :
    j.insertNth (b j) x ∈ frontier (Set.Icc a b) ∧
      j.insertNth (a j) x ∈ frontier (Set.Icc a b) := by
  have hcl : closure (Set.Icc a b) = Set.Icc a b := isClosed_Icc.closure_eq
  have hint : interior (Set.Icc a b) = Set.univ.pi fun k ↦ Set.Ioo (a k) (b k) := by
    rw [← Set.pi_univ_Icc, interior_pi_set Set.finite_univ]; simp [interior_Icc]
  rw [frontier, hcl, hint]
  constructor
  · refine ⟨⟨j.forall_iff_succAbove.mpr ⟨?_, fun k ↦ ?_⟩,
        j.forall_iff_succAbove.mpr ⟨?_, fun k ↦ ?_⟩⟩, fun hmem ↦ ?_⟩
    · simp [hab j]
    · simpa using hx.1 k
    · simp
    · simpa using hx.2 k
    · have hlt := (hmem j trivial).2; simp at hlt
  · refine ⟨⟨j.forall_iff_succAbove.mpr ⟨?_, fun k ↦ ?_⟩,
        j.forall_iff_succAbove.mpr ⟨?_, fun k ↦ ?_⟩⟩, fun hmem ↦ ?_⟩
    · simp
    · simpa using hx.1 k
    · simp [hab j]
    · simpa using hx.2 k
    · have hlt := (hmem j trivial).1; simp at hlt

private lemma integrable_prod_Ioc_Icc {n : ℕ} {a b : Fin n → ℝ} {T : ℝ}
    {f : ℝ × (Fin n → ℝ) → ℝ} (hf : ContinuousOn f (Set.uIcc 0 T ×ˢ Set.Icc a b)) :
    Integrable f ((volume.restrict (Set.uIoc 0 T)).prod (volume.restrict (Set.Icc a b))) := by
  rw [Measure.prod_restrict]
  exact (hf.integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Subset.rfl)

private lemma isOpen_pos_pair : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
  (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)

private lemma contDiffOn_deriv_snd_pos {W : ℝ → ℝ → ℝ} {k : ℕ}
    (hW : ContDiffOn ℝ (k + 1) (Function.uncurry W) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}) :
    ContDiffOn ℝ k (fun q : ℝ × ℝ ↦ deriv (W q.1) q.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  have hf : ContDiffOn ℝ k (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry W) q (0, 1))
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (hW.fderiv_of_isOpen isOpen_pos_pair (by simp))
  exact hf.congr fun q hq ↦ deriv_uncurry_snd_real_at
    ((hW.contDiffAt (isOpen_pos_pair.mem_nhds hq)).differentiableAt (by simp))

/-- Space-time integration-by-parts theorem on `Set.Icc a b` and `[0, T]`: for smooth fields
with positive density `ρ₀` and Jacobian `J` on `[0, T] × Set.Icc a b`, `W` of class `C²` on
`(0, ∞) × (0, ∞)`, and variations `δφ` vanishing at `t = 0, T` and on `frontier (Set.Icc a b)`,
the weak action variation equals `-∫₀ᵀ ∫_{Icc a b} (eulerLagrangeResidual ⬝ᵥ δφ)`. -/
theorem weakActionVariation_eq_neg_eulerLagrangeResidual {n : ℕ}
    {W : ℝ → ℝ → ℝ} {U : (Fin n → ℝ) → ℝ} {ρ₀ : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} {T : ℝ} {φ δφ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hab : a ≤ b) (hT : 0 ≤ T)
    (hW : ContDiffOn ℝ 2 (Function.uncurry W) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hU : ContDiff ℝ 1 U) (hρ₀ : ContDiff ℝ 1 ρ₀)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hδφ : ContDiff ℝ 1 (Function.uncurry δφ))
    (hρ_pos : ∀ X ∈ Set.Icc a b, 0 < ρ₀ X)
    (hJ_pos : ∀ t ∈ Set.Icc 0 T, ∀ X ∈ Set.Icc a b, 0 < jacobianDet φ t X)
    (hδφ_zero : ∀ X ∈ Set.Icc a b, δφ 0 X = 0)
    (hδφ_T : ∀ X ∈ Set.Icc a b, δφ T X = 0)
    (hδφ_bdry : ∀ t ∈ Set.Icc 0 T, ∀ X ∈ frontier (Set.Icc a b), δφ t X = 0) :
    weakActionVariation W U ρ₀ (Set.Icc a b) T φ δφ =
      -∫ t in 0..T, ∫ X in Set.Icc a b, eulerLagrangeResidual W U ρ₀ φ t X ⬝ᵥ δφ t X := by
  cases n with
  | zero => simp [dotProduct]
  | succ m =>
    have huφ_i := contDiff_coord hφ
    have huδφ_i := contDiff_coord hδφ
    have hvel_cd : ∀ i : Fin (m + 1),
        ContDiff ℝ 1 (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ materialVelocity φ p.1 p.2 i) := fun i ↦ by
      have hfun : (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ materialVelocity φ p.1 p.2 i) =
          fun p ↦ fderiv ℝ (fun q : ℝ × (Fin (m + 1) → ℝ) ↦ φ q.1 q.2 i) p (1, 0) :=
        funext fun p ↦ deriv_uncurry_fst ((huφ_i i).differentiable (by norm_num)) p.1 p.2
      rw [hfun]; exact contDiff_fderiv_apply_const (k := 1) (huφ_i i) (1, 0)
    have haccel_cont : ∀ i : Fin (m + 1),
        Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ materialAccel φ p.1 p.2 i) := fun i ↦ by
      have hfun : (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ materialAccel φ p.1 p.2 i) = fun p ↦
          fderiv ℝ (fun q : ℝ × (Fin (m + 1) → ℝ) ↦ materialVelocity φ q.1 q.2 i) p (1, 0) :=
        funext fun p ↦ deriv_uncurry_fst ((hvel_cd i).differentiable one_ne_zero) p.1 p.2
      rw [hfun]; exact continuous_fderiv_apply_const (hvel_cd i) (1, 0)
    have hgrad_cd := contDiff_deformGrad_entry hφ
    let D : Set (ℝ × (Fin (m + 1) → ℝ)) := {p | 0 < ρ₀ p.2 ∧ 0 < jacobianDet φ p.1 p.2}
    have hJ_cont : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ jacobianDet φ p.1 p.2) := by
      have hfun : (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ jacobianDet φ p.1 p.2) =
          fun p ↦ (deformGrad φ p.1 p.2).det := funext fun p ↦ jacobianDet_apply _ _ _
      rw [hfun]; exact (contDiff_det_matrix hgrad_cd).continuous
    have hD_open : IsOpen D :=
      (isOpen_Ioi.preimage (hρ₀.continuous.comp continuous_snd)).inter
        (isOpen_Ioi.preimage hJ_cont)
    have hIcc_sub_D : Set.Icc 0 T ×ˢ Set.Icc a b ⊆ D := fun ⟨t, X⟩ ⟨ht, hX⟩ ↦
      ⟨hρ_pos X hX, hJ_pos t ht X hX⟩
    have huIcc_sub_D : Set.uIcc 0 T ×ˢ Set.Icc a b ⊆ D := by
      rwa [Set.uIcc_of_le hT]
    have hPK_cd : ∀ i j : Fin (m + 1), ContDiffOn ℝ 1
        (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
          piolaKirchhoffStress W (ρ₀ p.2) (deformGrad φ p.1 p.2) i j) D := fun i j ↦ by
      have hW_d : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ deriv (W q.1) q.2)
          {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
        contDiffOn_deriv_snd_pos (k := 1) (by simpa [one_add_one_eq_two] using hW)
      have hρ_s : ContDiff ℝ 1 (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ ρ₀ p.2) := hρ₀.comp contDiff_snd
      have hfun : (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
            piolaKirchhoffStress W (ρ₀ p.2) (deformGrad φ p.1 p.2) i j) =
          fun p ↦ -(ρ₀ p.2 * deriv (W (ρ₀ p.2)) (deformGrad φ p.1 p.2).det) *
            (deformGrad φ p.1 p.2).adjugate j i :=
        funext fun p ↦ piolaKirchhoffStress_apply _ _ _ _ _
      rw [hfun]
      have hpair : ContDiffOn ℝ 1 (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
          (ρ₀ p.2, (deformGrad φ p.1 p.2).det)) D :=
        (hρ_s.prodMk (contDiff_det_matrix hgrad_cd)).contDiffOn
      exact ((hρ_s.contDiffOn.mul (hW_d.comp hpair fun p hp ↦ hp)).neg).mul
        (contDiff_adjugate_entry hgrad_cd j i).contDiffOn
    have hdivPK_cont : ∀ i j : Fin (m + 1), ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
        fderiv ℝ (fun Y ↦ piolaKirchhoffStress W (ρ₀ Y) (deformGrad φ p.1 Y) i j) p.2
          (Pi.single j 1)) D := fun i j ↦ by
      have hf : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ fderiv ℝ
          (fun q : ℝ × (Fin (m + 1) → ℝ) ↦
            piolaKirchhoffStress W (ρ₀ q.2) (deformGrad φ q.1 q.2) i j) p (0, Pi.single j 1))
          D :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), Pi.single j 1)).continuous.comp_continuousOn
          ((hPK_cd i j).continuousOn_fderiv_of_isOpen hD_open le_rfl)
      exact hf.congr fun p hp ↦ fderiv_uncurry_snd_at
        (((hPK_cd i j).contDiffAt (hD_open.mem_nhds hp)).differentiableAt one_ne_zero)
        (Pi.single j 1)
    let K₁ : ℝ × (Fin (m + 1) → ℝ) → ℝ :=
      fun p ↦ ρ₀ p.2 * (materialVelocity φ p.1 p.2 ⬝ᵥ materialVelocity δφ p.1 p.2)
    let K₂ : ℝ × (Fin (m + 1) → ℝ) → ℝ := fun p ↦ ρ₀ p.2 * (materialAccel φ p.1 p.2 ⬝ᵥ δφ p.1 p.2)
    let S₁ : ℝ × (Fin (m + 1) → ℝ) → ℝ := fun p ↦ matInner
      (piolaKirchhoffStress W (ρ₀ p.2) (deformGrad φ p.1 p.2)) (spatialGradVec (δφ p.1) p.2)
    let S₂ : ℝ × (Fin (m + 1) → ℝ) → ℝ := fun p ↦
      (fun i ↦ ∑ j : Fin (m + 1), fderiv ℝ
        (fun Y ↦ piolaKirchhoffStress W (ρ₀ Y) (deformGrad φ p.1 Y) i j) p.2 (Pi.single j 1)) ⬝ᵥ
        δφ p.1 p.2
    let P_u : ℝ × (Fin (m + 1) → ℝ) → ℝ :=
      fun p ↦ ρ₀ p.2 * ((fun i ↦ fderiv ℝ U (φ p.1 p.2) (Pi.single i 1)) ⬝ᵥ δφ p.1 p.2)
    have hK₁_c : Continuous K₁ := (hρ₀.continuous.comp continuous_snd).mul
      (continuous_sum_univ fun i ↦ (hvel_cd i).continuous.mul (continuous_velocity_coord hδφ i))
    have hK₂_c : Continuous K₂ := (hρ₀.continuous.comp continuous_snd).mul
      (continuous_sum_univ fun i ↦ (haccel_cont i).mul (huδφ_i i).continuous)
    have hS₁_c : ContinuousOn S₁ D := continuousOn_finsetSum _ fun i _ ↦
      continuousOn_finsetSum _ fun j _ ↦
        (hPK_cd i j).continuousOn.mul (continuous_spatialGradVec_entry hδφ i j).continuousOn
    have hS₂_c : ContinuousOn S₂ D := continuousOn_finsetSum _ fun i _ ↦
      (continuousOn_finsetSum _ fun j _ ↦ hdivPK_cont i j).mul
        (huδφ_i i).continuous.continuousOn
    have hPu_c : Continuous P_u := (hρ₀.continuous.comp continuous_snd).mul
      (continuous_sum_univ fun i ↦
        ((continuous_fderiv_apply_const hU (Pi.single i 1)).comp hφ.continuous).mul
          (huδφ_i i).continuous)
    have htime_ibp : (∫ t in 0..T, ∫ X in Set.Icc a b, K₁ (t, X)) =
        -∫ t in 0..T, ∫ X in Set.Icc a b, K₂ (t, X) := by
      rw [MeasureTheory.intervalIntegral_integral_swap (integrable_prod_Ioc_Icc hK₁_c.continuousOn),
        MeasureTheory.intervalIntegral_integral_swap (integrable_prod_Ioc_Icc hK₂_c.continuousOn),
        ← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun X hX ↦ ?_
      have hd : ∀ t ∈ Set.uIcc 0 T, HasDerivAt
          (fun s ↦ ρ₀ X * (materialVelocity φ s X ⬝ᵥ δφ s X)) (K₂ (t, X) + K₁ (t, X)) t := by
        intro t _
        have hs : HasDerivAt (fun s ↦ ∑ i : Fin (m + 1), materialVelocity φ s X i * δφ s X i)
            (∑ i : Fin (m + 1),
              (materialAccel φ t X i * δφ t X i +
                materialVelocity φ t X i * materialVelocity δφ t X i)) t := by
          refine HasDerivAt.fun_sum fun i _ ↦ ?_
          have hv : HasDerivAt (fun s ↦ materialVelocity φ s X i) (materialAccel φ t X i) t := by
            have heq : materialAccel φ t X i =
                fderiv ℝ (fun p ↦ materialVelocity φ p.1 p.2 i) (t, X) (1, 0) :=
              deriv_uncurry_fst ((hvel_cd i).differentiable one_ne_zero) t X
            rw [heq]; exact hasDerivAt_uncurry_fst ((hvel_cd i).differentiable one_ne_zero) t X
          have hδ : HasDerivAt (fun s ↦ δφ s X i) (materialVelocity δφ t X i) t := by
            have heq : materialVelocity δφ t X i =
                fderiv ℝ (fun p ↦ δφ p.1 p.2 i) (t, X) (1, 0) :=
              deriv_uncurry_fst ((huδφ_i i).differentiable one_ne_zero) t X
            rw [heq]; exact hasDerivAt_uncurry_fst ((huδφ_i i).differentiable one_ne_zero) t X
          exact hv.mul hδ
        have hderiv_eq : ρ₀ X * ∑ i : Fin (m + 1),
            (materialAccel φ t X i * δφ t X i +
              materialVelocity φ t X i * materialVelocity δφ t X i) = K₂ (t, X) + K₁ (t, X) := by
          change _ = ρ₀ X * ∑ i, materialAccel φ t X i * δφ t X i +
            ρ₀ X * ∑ i, materialVelocity φ t X i * materialVelocity δφ t X i
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        exact hderiv_eq ▸ hs.const_mul (ρ₀ X)
      have hi₁ : IntervalIntegrable (fun s ↦ K₁ (s, X)) volume 0 T :=
        (hK₁_c.comp (Continuous.prodMk_left X)).intervalIntegrable 0 T
      have hi₂ : IntervalIntegrable (fun s ↦ K₂ (s, X)) volume 0 T :=
        (hK₂_c.comp (Continuous.prodMk_left X)).intervalIntegrable 0 T
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi₂.add hi₁)
      simp only [hδφ_T X hX, hδφ_zero X hX, dotProduct_zero, mul_zero, sub_self,
        intervalIntegral.integral_add hi₂ hi₁] at hftc
      linarith
    have hspace_ibp : ∀ t ∈ Set.Icc 0 T,
        (∫ X in Set.Icc a b, S₁ (t, X)) = -∫ X in Set.Icc a b, S₂ (t, X) := fun t ht ↦ by
      let P_t : (Fin (m + 1) → ℝ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        fun Y ↦ piolaKirchhoffStress W (ρ₀ Y) (deformGrad φ t Y)
      let q : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
        fun j Y ↦ ∑ i : Fin (m + 1), P_t Y i j * δφ t Y i
      let q' : Fin (m + 1) → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] ℝ := fun j X ↦
        ∑ i : Fin (m + 1), (P_t X i j • fderiv ℝ (fun Y ↦ δφ t Y i) X +
          δφ t X i • fderiv ℝ (fun Y ↦ P_t Y i j) X)
      have hq_c : ∀ j, ContinuousOn (q j) (Set.Icc a b) := fun j ↦
        continuousOn_finsetSum _ fun i _ ↦
          ((hPK_cd i j).continuousOn.comp (Continuous.prodMk_right t).continuousOn
            fun Y hY ↦ hIcc_sub_D ⟨ht, hY⟩).mul
            ((huδφ_i i).continuous.comp (Continuous.prodMk_right t)).continuousOn
      have hfun : (fun X ↦ ∑ j : Fin (m + 1), q' j X (Pi.single j 1)) =
          fun X ↦ S₁ (t, X) + S₂ (t, X) := funext fun X ↦ matTraction_divergence_eq P_t (δφ t) X
      have hP_d : ∀ X ∈ Set.Icc a b, ∀ i j, DifferentiableAt ℝ (fun Y ↦ P_t Y i j) X :=
        fun X hX i j ↦
          (((hPK_cd i j).contDiffAt (hD_open.mem_nhds (hIcc_sub_D ⟨ht, hX⟩))).differentiableAt
            one_ne_zero).comp X ((differentiableAt_const t).prodMk differentiableAt_id)
      have hv_d : ∀ X i, DifferentiableAt ℝ (fun Y ↦ δφ t Y i) X := fun X i ↦
        ((huδφ_i i).differentiable one_ne_zero (t, X)).comp X
          ((differentiableAt_const t).prodMk differentiableAt_id)
      have hiS₁ : IntegrableOn (fun X ↦ S₁ (t, X)) (Set.Icc a b) :=
        (hS₁_c.comp (Continuous.prodMk_right t).continuousOn
          fun X hX ↦ hIcc_sub_D ⟨ht, hX⟩).integrableOn_Icc
      have hiS₂ : IntegrableOn (fun X ↦ S₂ (t, X)) (Set.Icc a b) :=
        (hS₂_c.comp (Continuous.prodMk_right t).continuousOn
          fun X hX ↦ hIcc_sub_D ⟨ht, hX⟩).integrableOn_Icc
      have hdiv_i : IntegrableOn (fun X ↦ ∑ j : Fin (m + 1), q' j X (Pi.single j 1))
          (Set.Icc a b) := by rw [hfun]; exact hiS₁.add hiS₂
      have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hab q q' ∅
        Set.countable_empty hq_c
        (fun X hX j ↦ hasFDerivAt_matTraction (hP_d X
          ⟨fun k ↦ (hX.1 k trivial).1.le, fun k ↦ (hX.1 k trivial).2.le⟩) (hv_d X) j) hdiv_i
      have hbdry : (∑ j : Fin (m + 1),
          ((∫ x in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove), q j (j.insertNth (b j) x)) -
            ∫ x in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
              q j (j.insertNth (a j) x))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hf :
            ∫ x in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove), q j (j.insertNth (b j) x) = 0 :=
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
            simp [q, hδφ_bdry t ht _ (insertNth_mem_frontier_Icc hab j hx).1]
        have hb :
            ∫ x in Set.Icc (a ∘ j.succAbove) (b ∘ j.succAbove), q j (j.insertNth (a j) x) = 0 :=
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
            simp [q, hδφ_bdry t ht _ (insertNth_mem_frontier_Icc hab j hx).2]
        rw [hf, hb, sub_self]
      rw [hbdry, hfun, MeasureTheory.integral_add hiS₁ hiS₂] at hdiv; linarith
    have hspace_time : (∫ t in 0..T, ∫ X in Set.Icc a b, S₁ (t, X)) =
        -∫ t in 0..T, ∫ X in Set.Icc a b, S₂ (t, X) := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← MeasureTheory.integral_neg]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        hspace_ibp t (Set.Ioc_subset_Icc_self ht)
    have hiK₁ := integrable_prod_Ioc_Icc (a := a) (b := b) (T := T) hK₁_c.continuousOn
    have hiK₂ := integrable_prod_Ioc_Icc (a := a) (b := b) (T := T) hK₂_c.continuousOn
    have hiS₁ := integrable_prod_Ioc_Icc (a := a) (b := b) (T := T) (hS₁_c.mono huIcc_sub_D)
    have hiS₂ := integrable_prod_Ioc_Icc (a := a) (b := b) (T := T) (hS₂_c.mono huIcc_sub_D)
    have hiPu := integrable_prod_Ioc_Icc (a := a) (b := b) (T := T) hPu_c.continuousOn
    rw [congrFun₂ (weakActionVariation_def W U ρ₀ (Set.Icc a b) T) φ δφ,
      intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    have hlhs :
        (∫ t in Set.Ioc 0 T, ∫ X in Set.Icc a b, actionVariationIntegrand W U ρ₀ φ δφ t X) =
        (∫ t in Set.Ioc 0 T, ∫ X in Set.Icc a b, K₁ (t, X)) +
          (∫ t in Set.Ioc 0 T, ∫ X in Set.Icc a b, S₁ (t, X)) -
          ∫ t in Set.Ioc 0 T, ∫ X in Set.Icc a b, P_u (t, X) := by
      have h1 := MeasureTheory.integral_integral_sub (hiK₁.add hiS₁) hiPu
      have h2 := MeasureTheory.integral_integral_add hiK₁ hiS₁
      simp only [Set.uIoc_of_le hT] at h1 h2
      exact h1.trans (congrArg (· - _) h2)
    have hrhs :
        (∫ t in Set.Ioc 0 T, ∫ X in Set.Icc a b, eulerLagrangeResidual W U ρ₀ φ t X ⬝ᵥ δφ t X) =
        (∫ t in Set.Ioc 0 T, ∫ X in Set.Icc a b, K₂ (t, X)) +
          (∫ t in Set.Ioc 0 T, ∫ X in Set.Icc a b, S₂ (t, X)) +
          ∫ t in Set.Ioc 0 T, ∫ X in Set.Icc a b, P_u (t, X) := by
      have hpt : ∀ (t : ℝ) (X : Fin (m + 1) → ℝ), eulerLagrangeResidual W U ρ₀ φ t X ⬝ᵥ δφ t X =
          (K₂ (t, X) + S₂ (t, X)) + P_u (t, X) := by
        intro t X
        simp only [K₂, S₂, P_u, dotProduct, eulerLagrangeResidual, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hpt]
      have h1 := MeasureTheory.integral_integral_add (hiK₂.add hiS₂) hiPu
      have h2 := MeasureTheory.integral_integral_add hiK₂ hiS₂
      simp only [Set.uIoc_of_le hT] at h1 h2
      exact h1.trans (congrArg (· + _) h2)
    simp only [intervalIntegral.integral_of_le hT] at htime_ibp hspace_time
    rw [hlhs, hrhs, htime_ibp, hspace_time]; ring

/-! ## 4. Two-Field Canonical Momentum Weak Formulations and 2D Piola Reduction -/

/-- Two-field pre-final variational formulation on non-empty spatial domain `B` over `[0, T]`
(`0 ≤ T`), pairing canonical momentum `π_tilde` and flow map `φ` against smooth test variations
`δφ` vanishing at `t = 0, T` and on `frontier B`, together with continuous `δπ`. -/
def IsPreFinalWeakSolution {n : ℕ}
    (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ) (ρ₀ : (Fin n → ℝ) → ℝ)
    (B : Set (Fin n → ℝ)) (T : ℝ) (φ π_tilde : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  0 ≤ T ∧ B.Nonempty ∧
  (∀ δφ : ℝ → (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ 1 (Function.uncurry δφ) →
    (∀ X ∈ B, δφ 0 X = 0) → (∀ X ∈ B, δφ T X = 0) →
    (∀ t ∈ Set.Icc 0 T, ∀ X ∈ frontier B, δφ t X = 0) →
    (∫ t in 0..T, ∫ X in B, (π_tilde t X ⬝ᵥ materialVelocity δφ t X +
      matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X)) (spatialGradVec (δφ t) X) -
      ρ₀ X * ((fun i ↦ fderiv ℝ U (φ t X) (Pi.single i 1)) ⬝ᵥ δφ t X))) = 0) ∧
  (∀ δπ : ℝ → (Fin n → ℝ) → (Fin n → ℝ), Continuous (Function.uncurry δπ) →
    (∫ t in 0..T, ∫ X in B,
      (π_tilde t X ⬝ᵥ δπ t X - ρ₀ X * (materialVelocity φ t X ⬝ᵥ δπ t X))) = 0)

theorem isPreFinalWeakSolution_def {n : ℕ} (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ)
    (ρ₀ : (Fin n → ℝ) → ℝ) (B : Set (Fin n → ℝ)) (T : ℝ) :
    IsPreFinalWeakSolution W U ρ₀ B T = fun φ π_tilde ↦
      0 ≤ T ∧ B.Nonempty ∧
      (∀ δφ : ℝ → (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ 1 (Function.uncurry δφ) →
        (∀ X ∈ B, δφ 0 X = 0) → (∀ X ∈ B, δφ T X = 0) →
        (∀ t ∈ Set.Icc 0 T, ∀ X ∈ frontier B, δφ t X = 0) →
        (∫ t in 0..T, ∫ X in B, (π_tilde t X ⬝ᵥ materialVelocity δφ t X +
          matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X)) (spatialGradVec (δφ t) X) -
          ρ₀ X * ((fun i ↦ fderiv ℝ U (φ t X) (Pi.single i 1)) ⬝ᵥ δφ t X))) = 0) ∧
      (∀ δπ : ℝ → (Fin n → ℝ) → (Fin n → ℝ), Continuous (Function.uncurry δπ) →
        (∫ t in 0..T, ∫ X in B,
          (π_tilde t X ⬝ᵥ δπ t X - ρ₀ X * (materialVelocity φ t X ⬝ᵥ δπ t X))) = 0) := by rfl

@[simp, grind =]
theorem isPreFinalWeakSolution_iff {n : ℕ}
    (W : ℝ → ℝ → ℝ) (U : (Fin n → ℝ) → ℝ) (ρ₀ : (Fin n → ℝ) → ℝ)
    (B : Set (Fin n → ℝ)) (T : ℝ) (φ π_tilde : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsPreFinalWeakSolution W U ρ₀ B T φ π_tilde ↔
      0 ≤ T ∧ B.Nonempty ∧
      (∀ δφ : ℝ → (Fin n → ℝ) → (Fin n → ℝ), ContDiff ℝ 1 (Function.uncurry δφ) →
        (∀ X ∈ B, δφ 0 X = 0) → (∀ X ∈ B, δφ T X = 0) →
        (∀ t ∈ Set.Icc 0 T, ∀ X ∈ frontier B, δφ t X = 0) →
        (∫ t in 0..T, ∫ X in B, (π_tilde t X ⬝ᵥ materialVelocity δφ t X +
          matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X)) (spatialGradVec (δφ t) X) -
          ρ₀ X * ((fun i ↦ fderiv ℝ U (φ t X) (Pi.single i 1)) ⬝ᵥ δφ t X))) = 0) ∧
      (∀ δπ : ℝ → (Fin n → ℝ) → (Fin n → ℝ), Continuous (Function.uncurry δπ) →
        (∫ t in 0..T, ∫ X in B,
          (π_tilde t X ⬝ᵥ δπ t X - ρ₀ X * (materialVelocity φ t X ⬝ᵥ δπ t X))) = 0) := by rfl

/-- Any strong solution of `eulerLagrangeResidual = 0` paired with canonical momentum
`π_tilde = ρ₀ • materialVelocity φ` satisfies `IsPreFinalWeakSolution` on `[0, T] × Set.Icc a b`.
-/
theorem isPreFinalWeakSolution_of_eulerLagrangeResidual_eq_zero {n : ℕ}
    {W : ℝ → ℝ → ℝ} {U : (Fin n → ℝ) → ℝ} {ρ₀ : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} {T : ℝ} {φ π_tilde : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hab : a ≤ b) (hT : 0 ≤ T)
    (hW : ContDiffOn ℝ 2 (Function.uncurry W) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hU : ContDiff ℝ 1 U) (hρ₀ : ContDiff ℝ 1 ρ₀)
    (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hρ_pos : ∀ X ∈ Set.Icc a b, 0 < ρ₀ X)
    (hJ_pos : ∀ t ∈ Set.Icc 0 T, ∀ X ∈ Set.Icc a b, 0 < jacobianDet φ t X)
    (hconst : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Set.Icc a b,
      π_tilde t X = ρ₀ X • materialVelocity φ t X)
    (hel : ∀ t ∈ Set.uIcc 0 T, ∀ X ∈ Set.Icc a b, eulerLagrangeResidual W U ρ₀ φ t X = 0) :
    IsPreFinalWeakSolution W U ρ₀ (Set.Icc a b) T φ π_tilde := by
  rw [isPreFinalWeakSolution_iff]
  refine ⟨hT, Set.nonempty_Icc.mpr hab, fun δφ hδφ hz hT0 hbdry ↦ ?_, fun δπ _ ↦ ?_⟩
  · have hibp := weakActionVariation_eq_neg_eulerLagrangeResidual hab hT hW hU hρ₀ hφ hδφ
      hρ_pos hJ_pos hz hT0 hbdry
    have hvar_eq : (∫ t in 0..T, ∫ X in Set.Icc a b, (π_tilde t X ⬝ᵥ materialVelocity δφ t X +
          matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X)) (spatialGradVec (δφ t) X) -
          ρ₀ X * ((fun i ↦ fderiv ℝ U (φ t X) (Pi.single i 1)) ⬝ᵥ δφ t X))) =
        weakActionVariation W U ρ₀ (Set.Icc a b) T φ δφ := by
      rw [weakActionVariation_apply]
      refine intervalIntegral.integral_congr fun t ht ↦
        MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun X hX ↦ ?_
      rw [hconst t ht X hX, smul_dotProduct, smul_eq_mul, actionVariationIntegrand_apply]
    have hel_zero : (∫ t in 0..T, ∫ X in Set.Icc a b,
        eulerLagrangeResidual W U ρ₀ φ t X ⬝ᵥ δφ t X) = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun X hX ↦ by
            rw [hel t ht X hX, zero_dotProduct],
        intervalIntegral.integral_zero]
    rw [hvar_eq, hibp, hel_zero, neg_zero]
  · rw [intervalIntegral.integral_congr fun t ht ↦
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun X hX ↦ by
          rw [hconst t ht X hX, smul_dotProduct, smul_eq_mul, sub_self],
      intervalIntegral.integral_zero]

/-- Boundary traction integral `∫_{∂B} (P̂_ext J F⁻ᵀ n, v) d(∂B)` along the four faces of the
planar rectangle `B = [a₀, b₀] × [a₁, b₁]` with outward unit normals `(±1, 0)` and `(0, ±1)`. -/
noncomputable def rectBoundaryTractionIntegral
    (a b : Fin 2 → ℝ) (P_ext_hat : (Fin 2 → ℝ) → ℝ)
    (F : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ :=
  (∫ y in a 1..b 1, ((P_ext_hat ![b 0, y] • (F ![b 0, y]).adjugateᵀ) *ᵥ ![1, 0]) ⬝ᵥ v ![b 0, y]) +
    (∫ y in a 1..b 1,
      ((P_ext_hat ![a 0, y] • (F ![a 0, y]).adjugateᵀ) *ᵥ ![-1, 0]) ⬝ᵥ v ![a 0, y]) +
    (∫ x in a 0..b 0,
      ((P_ext_hat ![x, b 1] • (F ![x, b 1]).adjugateᵀ) *ᵥ ![0, 1]) ⬝ᵥ v ![x, b 1]) +
    (∫ x in a 0..b 0,
      ((P_ext_hat ![x, a 1] • (F ![x, a 1]).adjugateᵀ) *ᵥ ![0, -1]) ⬝ᵥ v ![x, a 1])

theorem rectBoundaryTractionIntegral_def (a b : Fin 2 → ℝ) (P_ext_hat : (Fin 2 → ℝ) → ℝ) :
    rectBoundaryTractionIntegral a b P_ext_hat = fun F v ↦
      (∫ y in a 1..b 1,
          ((P_ext_hat ![b 0, y] • (F ![b 0, y]).adjugateᵀ) *ᵥ ![1, 0]) ⬝ᵥ v ![b 0, y]) +
        (∫ y in a 1..b 1,
          ((P_ext_hat ![a 0, y] • (F ![a 0, y]).adjugateᵀ) *ᵥ ![-1, 0]) ⬝ᵥ v ![a 0, y]) +
        (∫ x in a 0..b 0,
          ((P_ext_hat ![x, b 1] • (F ![x, b 1]).adjugateᵀ) *ᵥ ![0, 1]) ⬝ᵥ v ![x, b 1]) +
        (∫ x in a 0..b 0,
          ((P_ext_hat ![x, a 1] • (F ![x, a 1]).adjugateᵀ) *ᵥ ![0, -1]) ⬝ᵥ v ![x, a 1]) := by rfl

@[simp, grind =]
theorem rectBoundaryTractionIntegral_apply (a b : Fin 2 → ℝ) (P_ext_hat : (Fin 2 → ℝ) → ℝ)
    (F : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    rectBoundaryTractionIntegral a b P_ext_hat F v =
      (∫ y in a 1..b 1,
          ((P_ext_hat ![b 0, y] • (F ![b 0, y]).adjugateᵀ) *ᵥ ![1, 0]) ⬝ᵥ v ![b 0, y]) +
        (∫ y in a 1..b 1,
          ((P_ext_hat ![a 0, y] • (F ![a 0, y]).adjugateᵀ) *ᵥ ![-1, 0]) ⬝ᵥ v ![a 0, y]) +
        (∫ x in a 0..b 0,
          ((P_ext_hat ![x, b 1] • (F ![x, b 1]).adjugateᵀ) *ᵥ ![0, 1]) ⬝ᵥ v ![x, b 1]) +
        (∫ x in a 0..b 0,
          ((P_ext_hat ![x, a 1] • (F ![x, a 1]).adjugateᵀ) *ᵥ ![0, -1]) ⬝ᵥ v ![x, a 1]) := by rfl

/-- Two-field final weak formulation on non-empty `B = Set.Icc a b` (`a ≤ b`) over `[0, T]`
(`0 ≤ T`) with zero body potential, temporal boundary trace pairing, and external pressure traction
`P̂_ext` along `∂B`. -/
def IsFinalWeakSolution
    (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ) (a b : Fin 2 → ℝ) (T : ℝ)
    (P_ext_hat : ℝ → (Fin 2 → ℝ) → ℝ) (φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  0 ≤ T ∧ a ≤ b ∧
  (∀ δφ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 (Function.uncurry δφ) →
    (∫ t in 0..T, ∫ X in Set.Icc a b, (π_tilde t X ⬝ᵥ materialVelocity δφ t X +
      matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X)) (spatialGradVec (δφ t) X))) -
    ((∫ X in Set.Icc a b, π_tilde T X ⬝ᵥ δφ T X) - ∫ X in Set.Icc a b, π_tilde 0 X ⬝ᵥ δφ 0 X) =
    ∫ t in 0..T, rectBoundaryTractionIntegral a b (P_ext_hat t) (deformGrad φ t) (δφ t)) ∧
  (∀ δπ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous (Function.uncurry δπ) →
    (∫ t in 0..T, ∫ X in Set.Icc a b,
      (π_tilde t X ⬝ᵥ δπ t X - ρ₀ X * (materialVelocity φ t X ⬝ᵥ δπ t X))) = 0)

theorem isFinalWeakSolution_def (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (a b : Fin 2 → ℝ) (T : ℝ) (P_ext_hat : ℝ → (Fin 2 → ℝ) → ℝ) :
    IsFinalWeakSolution W ρ₀ a b T P_ext_hat = fun φ π_tilde ↦
      0 ≤ T ∧ a ≤ b ∧
      (∀ δφ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 (Function.uncurry δφ) →
        (∫ t in 0..T, ∫ X in Set.Icc a b, (π_tilde t X ⬝ᵥ materialVelocity δφ t X +
          matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X))
            (spatialGradVec (δφ t) X))) -
        ((∫ X in Set.Icc a b, π_tilde T X ⬝ᵥ δφ T X) -
          ∫ X in Set.Icc a b, π_tilde 0 X ⬝ᵥ δφ 0 X) =
        ∫ t in 0..T, rectBoundaryTractionIntegral a b (P_ext_hat t) (deformGrad φ t) (δφ t)) ∧
      (∀ δπ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous (Function.uncurry δπ) →
        (∫ t in 0..T, ∫ X in Set.Icc a b,
          (π_tilde t X ⬝ᵥ δπ t X - ρ₀ X * (materialVelocity φ t X ⬝ᵥ δπ t X))) = 0) := by rfl

@[simp, grind =]
theorem isFinalWeakSolution_iff (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (a b : Fin 2 → ℝ) (T : ℝ) (P_ext_hat : ℝ → (Fin 2 → ℝ) → ℝ)
    (φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    IsFinalWeakSolution W ρ₀ a b T P_ext_hat φ π_tilde ↔
      0 ≤ T ∧ a ≤ b ∧
      (∀ δφ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 (Function.uncurry δφ) →
        (∫ t in 0..T, ∫ X in Set.Icc a b, (π_tilde t X ⬝ᵥ materialVelocity δφ t X +
          matInner (piolaKirchhoffStress W (ρ₀ X) (deformGrad φ t X))
            (spatialGradVec (δφ t) X))) -
        ((∫ X in Set.Icc a b, π_tilde T X ⬝ᵥ δφ T X) -
          ∫ X in Set.Icc a b, π_tilde 0 X ⬝ᵥ δφ 0 X) =
        ∫ t in 0..T, rectBoundaryTractionIntegral a b (P_ext_hat t) (deformGrad φ t) (δφ t)) ∧
      (∀ δπ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous (Function.uncurry δπ) →
        (∫ t in 0..T, ∫ X in Set.Icc a b,
          (π_tilde t X ⬝ᵥ δπ t X - ρ₀ X * (materialVelocity φ t X ⬝ᵥ δπ t X))) = 0) := by rfl

/-- Gauge-pressure two-field weak formulation on non-empty `Set.Icc a b` (`a ≤ b`) over `[0, T]`
(`0 ≤ T`), contracting constant external pressure `P_ext` with `P_W`. -/
def IsGaugeWeakSolution (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (a b : Fin 2 → ℝ) (T P_ext : ℝ) (φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  0 ≤ T ∧ a ≤ b ∧
  (∀ δφ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 (Function.uncurry δφ) →
    (∫ t in 0..T, ∫ X in Set.Icc a b, π_tilde t X ⬝ᵥ materialVelocity δφ t X) -
    (∫ X in Set.Icc a b, π_tilde T X ⬝ᵥ δφ T X) +
    (∫ X in Set.Icc a b, π_tilde 0 X ⬝ᵥ δφ 0 X) +
    (∫ t in 0..T, ∫ X in Set.Icc a b,
      matInner ((materialPressure W (ρ₀ X) (jacobianDet φ t X) - P_ext) •
        (deformGrad φ t X).adjugateᵀ) (spatialGradVec (δφ t) X)) = 0) ∧
  (∀ δπ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous (Function.uncurry δπ) →
    (∫ t in 0..T, ∫ X in Set.Icc a b,
      (π_tilde t X ⬝ᵥ δπ t X - ρ₀ X * (materialVelocity φ t X ⬝ᵥ δπ t X))) = 0)

theorem isGaugeWeakSolution_def (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (a b : Fin 2 → ℝ) (T P_ext : ℝ) :
    IsGaugeWeakSolution W ρ₀ a b T P_ext = fun φ π_tilde ↦
      0 ≤ T ∧ a ≤ b ∧
      (∀ δφ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 (Function.uncurry δφ) →
        (∫ t in 0..T, ∫ X in Set.Icc a b, π_tilde t X ⬝ᵥ materialVelocity δφ t X) -
        (∫ X in Set.Icc a b, π_tilde T X ⬝ᵥ δφ T X) +
        (∫ X in Set.Icc a b, π_tilde 0 X ⬝ᵥ δφ 0 X) +
        (∫ t in 0..T, ∫ X in Set.Icc a b,
          matInner ((materialPressure W (ρ₀ X) (jacobianDet φ t X) - P_ext) •
            (deformGrad φ t X).adjugateᵀ) (spatialGradVec (δφ t) X)) = 0) ∧
      (∀ δπ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous (Function.uncurry δπ) →
        (∫ t in 0..T, ∫ X in Set.Icc a b,
          (π_tilde t X ⬝ᵥ δπ t X - ρ₀ X * (materialVelocity φ t X ⬝ᵥ δπ t X))) = 0) := by rfl

@[simp, grind =]
theorem isGaugeWeakSolution_iff (W : ℝ → ℝ → ℝ) (ρ₀ : (Fin 2 → ℝ) → ℝ)
    (a b : Fin 2 → ℝ) (T P_ext : ℝ) (φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    IsGaugeWeakSolution W ρ₀ a b T P_ext φ π_tilde ↔
      0 ≤ T ∧ a ≤ b ∧
      (∀ δφ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), ContDiff ℝ 1 (Function.uncurry δφ) →
        (∫ t in 0..T, ∫ X in Set.Icc a b, π_tilde t X ⬝ᵥ materialVelocity δφ t X) -
        (∫ X in Set.Icc a b, π_tilde T X ⬝ᵥ δφ T X) +
        (∫ X in Set.Icc a b, π_tilde 0 X ⬝ᵥ δφ 0 X) +
        (∫ t in 0..T, ∫ X in Set.Icc a b,
          matInner ((materialPressure W (ρ₀ X) (jacobianDet φ t X) - P_ext) •
            (deformGrad φ t X).adjugateᵀ) (spatialGradVec (δφ t) X)) = 0) ∧
      (∀ δπ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ), Continuous (Function.uncurry δπ) →
        (∫ t in 0..T, ∫ X in Set.Icc a b,
          (π_tilde t X ⬝ᵥ δπ t X - ρ₀ X * (materialVelocity φ t X ⬝ᵥ δπ t X))) = 0) := by rfl

/-- Planar Piola identity: for any `C²` planar deformation `ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ)`, the
row-wise spatial divergence of `(spatialGradVec ψ X).adjugateᵀ` vanishes identically. -/
theorem piola_identity_2d {ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hψ : ContDiff ℝ 2 ψ)
    (X : Fin 2 → ℝ) (i : Fin 2) :
    (∑ j : Fin 2,
      fderiv ℝ (fun Y ↦ (spatialGradVec ψ Y).adjugateᵀ i j) X (Pi.single j 1)) = 0 := by
  have hcomp := contDiff_coord hψ
  have hsymm : ∀ (k : Fin 2) (v w : Fin 2 → ℝ),
      fderiv ℝ (fun Y ↦ fderiv ℝ (fun Z ↦ ψ Z k) Y w) X v =
        fderiv ℝ (fun Y ↦ fderiv ℝ (fun Z ↦ ψ Z k) Y v) X w := fun k v w ↦ by
    have hdf : Differentiable ℝ (fderiv ℝ (fun Z ↦ ψ Z k)) :=
      (contDiff_succ_iff_fderiv.mp (hcomp k)).2.2.differentiable one_ne_zero
    have heval : ∀ u : Fin 2 → ℝ, fderiv ℝ (fun Y ↦ fderiv ℝ (fun Z ↦ ψ Z k) Y u) X =
        (ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ (fun Z ↦ ψ Z k)) X) := fun u ↦
      ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp X (hdf X).hasFDerivAt).fderiv
    have his : IsSymmSndFDerivAt ℝ (fun Z ↦ ψ Z k) X :=
      (hcomp k).contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    rw [heval w, heval v]; exact his.eq v w
  rw [Fin.sum_univ_two]
  fin_cases i
  · change fderiv ℝ (fun Y ↦ (spatialGradVec ψ Y).adjugateᵀ 0 0) X (Pi.single 0 1) +
        fderiv ℝ (fun Y ↦ (spatialGradVec ψ Y).adjugateᵀ 0 1) X (Pi.single 1 1) = 0
    have h00 : (fun Y ↦ (spatialGradVec ψ Y).adjugateᵀ 0 0) =
        fun Y ↦ fderiv ℝ (fun Z ↦ ψ Z 1) Y (Pi.single 1 1) := by
      ext Y; simp [Matrix.adjugate_fin_two]
    have h01 : (fun Y ↦ (spatialGradVec ψ Y).adjugateᵀ 0 1) =
        -(fun Y ↦ fderiv ℝ (fun Z ↦ ψ Z 1) Y (Pi.single 0 1)) := by
      ext Y; simp [Matrix.adjugate_fin_two]
    rw [h00, h01, fderiv_neg, neg_apply,
      hsymm 1 (Pi.single 0 1) (Pi.single 1 1), add_neg_cancel]
  · change fderiv ℝ (fun Y ↦ (spatialGradVec ψ Y).adjugateᵀ 1 0) X (Pi.single 0 1) +
        fderiv ℝ (fun Y ↦ (spatialGradVec ψ Y).adjugateᵀ 1 1) X (Pi.single 1 1) = 0
    have h10 : (fun Y ↦ (spatialGradVec ψ Y).adjugateᵀ 1 0) =
        -(fun Y ↦ fderiv ℝ (fun Z ↦ ψ Z 0) Y (Pi.single 1 1)) := by
      ext Y; simp [Matrix.adjugate_fin_two]
    have h11 : (fun Y ↦ (spatialGradVec ψ Y).adjugateᵀ 1 1) =
        fun Y ↦ fderiv ℝ (fun Z ↦ ψ Z 0) Y (Pi.single 0 1) := by
      ext Y; simp [Matrix.adjugate_fin_two]
    rw [h10, h11, fderiv_neg, neg_apply,
      hsymm 0 (Pi.single 0 1) (Pi.single 1 1), neg_add_cancel]

private lemma integral_Icc_fin_one {a b : Fin 1 → ℝ} (f : (Fin 1 → ℝ) → ℝ) :
    ∫ x in Set.Icc a b, f x = ∫ t in Set.Icc (a 0) (b 0), f (fun _ ↦ t) := by
  convert! (((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) f (Set.Icc a b)).symm
  exact ((OrderIso.funUnique (Fin 1) ℝ).symm.preimage_Icc a b).symm

/-- Spatial divergence reduction on `[a₀, b₀] × [a₁, b₁]` under constant external pressure. -/
theorem rectBoundaryTractionIntegral_const_eq_matInner
    {a b : Fin 2 → ℝ} (hab : a ≤ b) (P_ext : ℝ) {ψ v : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hψ : ContDiff ℝ 2 ψ) (hv : ContDiff ℝ 1 v) :
    rectBoundaryTractionIntegral a b (fun _ ↦ P_ext) (spatialGradVec ψ) v =
      ∫ X in Set.Icc a b,
        matInner (P_ext • (spatialGradVec ψ X).adjugateᵀ) (spatialGradVec v X) := by
  let P : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun Y ↦ P_ext • (spatialGradVec ψ Y).adjugateᵀ
  have hgrad_cd : ∀ i j : Fin 2, ContDiff ℝ 1 (fun Y ↦ spatialGradVec ψ Y i j) := fun i j ↦
    contDiff_fderiv_apply_const (k := 1) (contDiff_coord hψ i) (Pi.single j 1)
  have hP_cd : ∀ i j : Fin 2, ContDiff ℝ 1 (fun Y ↦ P Y i j) := fun i j ↦ by
    have hfun : (fun Y ↦ P Y i j) = fun Y ↦ P_ext * (spatialGradVec ψ Y).adjugate j i := by
      ext Y; simp [P]
    rw [hfun]; exact contDiff_const.mul (contDiff_adjugate_entry hgrad_cd j i)
  have hv_cd := contDiff_coord hv
  let q : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j Y ↦ ∑ i : Fin 2, P Y i j * v Y i
  let q' : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun j X ↦
    ∑ i : Fin 2, (P X i j • fderiv ℝ (fun Y ↦ v Y i) X + v X i • fderiv ℝ (fun Y ↦ P Y i j) X)
  have hq_c : ∀ j : Fin 2, Continuous (q j) := fun j ↦
    continuous_sum_univ fun i ↦ (hP_cd i j).continuous.mul (hv_cd i).continuous
  have hdiv_eq : ∀ X : Fin 2 → ℝ,
      (∑ j : Fin 2, q' j X (Pi.single j 1)) = matInner (P X) (spatialGradVec v X) := fun X ↦ by
    rw [matTraction_divergence_eq P v X]
    have hpiola :
        (fun i : Fin 2 ↦ ∑ j : Fin 2, fderiv ℝ (fun Y ↦ P Y i j) X (Pi.single j 1)) = 0 := by
      ext i
      have hsmul : ∀ j : Fin 2, fderiv ℝ (fun Y ↦ P Y i j) X (Pi.single j 1) =
          P_ext * fderiv ℝ (fun Y ↦ (spatialGradVec ψ Y).adjugateᵀ i j) X (Pi.single j 1) := by
        intro j
        have hd : DifferentiableAt ℝ (fun Y ↦ (spatialGradVec ψ Y).adjugateᵀ i j) X :=
          (contDiff_adjugate_entry hgrad_cd j i).differentiable one_ne_zero X
        change fderiv ℝ (fun Y ↦ P_ext * (spatialGradVec ψ Y).adjugateᵀ i j) X (Pi.single j 1) = _
        rw [fderiv_const_mul hd P_ext, smul_apply, smul_eq_mul]
      simp_rw [hsmul, ← Finset.mul_sum, piola_identity_2d hψ X i, mul_zero, Pi.zero_apply]
    rw [hpiola, zero_dotProduct, add_zero]
  have hdiv_c : Continuous (fun X ↦ matInner (P X) (spatialGradVec v X)) :=
    continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦
      (hP_cd i j).continuous.mul (continuous_fderiv_apply_const (hv_cd i) (Pi.single j 1))
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hab q q'
    ∅ Set.countable_empty (fun j ↦ (hq_c j).continuousOn)
    (fun X _ j ↦ hasFDerivAt_matTraction (fun i k ↦ (hP_cd i k).differentiable one_ne_zero X)
      (fun i ↦ (hv_cd i).differentiable one_ne_zero X) j)
    (by simpa only [hdiv_eq] using hdiv_c.integrableOn_Icc)
  simp_rw [hdiv_eq] at hdiv
  rw [hdiv, Fin.sum_univ_two, integral_Icc_fin_one, integral_Icc_fin_one,
    integral_Icc_fin_one, integral_Icc_fin_one]
  have h0_ab : ∀ w : Fin 2 → ℝ, (w ∘ (0 : Fin 2).succAbove) 0 = w 1 := fun _ ↦ rfl
  have h1_ab : ∀ w : Fin 2 → ℝ, (w ∘ (1 : Fin 2).succAbove) 0 = w 0 := fun _ ↦ rfl
  have hins0 : ∀ c y : ℝ, (0 : Fin 2).insertNth c (fun _ : Fin 1 ↦ y) = ![c, y] := fun c y ↦ by
    ext k; fin_cases k <;> rfl
  have hins1 : ∀ c x : ℝ, (1 : Fin 2).insertNth c (fun _ : Fin 1 ↦ x) = ![x, c] := fun c x ↦ by
    ext k; fin_cases k <;> rfl
  simp only [h0_ab, h1_ab, hins0, hins1, ← MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (hab 1), ← intervalIntegral.integral_of_le (hab 0)]
  rw [congrFun₂ (rectBoundaryTractionIntegral_def a b _) (spatialGradVec ψ) v]
  have h0p : ∀ X : Fin 2 → ℝ,
      ((P_ext • (spatialGradVec ψ X).adjugateᵀ) *ᵥ ![1, 0]) ⬝ᵥ v X = q 0 X := fun X ↦ by
    simp [q, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h0n : ∀ X : Fin 2 → ℝ,
      ((P_ext • (spatialGradVec ψ X).adjugateᵀ) *ᵥ ![-1, 0]) ⬝ᵥ v X = -q 0 X := fun X ↦ by
    simp [q, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1p : ∀ X : Fin 2 → ℝ,
      ((P_ext • (spatialGradVec ψ X).adjugateᵀ) *ᵥ ![0, 1]) ⬝ᵥ v X = q 1 X := fun X ↦ by
    simp [q, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1n : ∀ X : Fin 2 → ℝ,
      ((P_ext • (spatialGradVec ψ X).adjugateᵀ) *ᵥ ![0, -1]) ⬝ᵥ v X = -q 1 X := fun X ↦ by
    simp [q, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp_rw [h0p, h0n, h1p, h1n, intervalIntegral.integral_neg]
  ring

/-- Constant external pressure reduction: when `P_ext_hat = fun _ _ ↦ P_ext` is constant,
`IsFinalWeakSolution` is equivalent to `IsGaugeWeakSolution` whenever `W` is `C¹` on
`(0, ∞) × (0, ∞)` and `ρ₀, J > 0` on `[0, T] × Set.Icc a b`. -/
theorem isFinalWeakSolution_iff_isGaugeWeakSolution
    {W : ℝ → ℝ → ℝ} {ρ₀ : (Fin 2 → ℝ) → ℝ} {a b : Fin 2 → ℝ} {T P_ext : ℝ}
    {φ π_tilde : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hW : ContDiffOn ℝ 1 (Function.uncurry W) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2})
    (hρ₀ : Continuous ρ₀) (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hπ : Continuous (Function.uncurry π_tilde))
    (hρ_pos : ∀ X ∈ Set.Icc a b, 0 < ρ₀ X)
    (hJ_pos : ∀ t ∈ Set.Icc 0 T, ∀ X ∈ Set.Icc a b, 0 < jacobianDet φ t X) :
    IsFinalWeakSolution W ρ₀ a b T (fun _ _ ↦ P_ext) φ π_tilde ↔
      IsGaugeWeakSolution W ρ₀ a b T P_ext φ π_tilde := by
  rw [isFinalWeakSolution_iff, isGaugeWeakSolution_iff]
  refine and_congr_right fun hT ↦ and_congr_right fun hab ↦
    and_congr (forall_congr' fun δφ ↦ imp_congr_right fun hδφ ↦ ?_) Iff.rfl
  have hgrad_cd := contDiff_deformGrad_entry hφ
  have hsub : Set.uIcc 0 T ×ˢ Set.Icc a b ⊆
      {p : ℝ × (Fin 2 → ℝ) | 0 < ρ₀ p.2 ∧ 0 < jacobianDet φ p.1 p.2} := by
    rw [Set.uIcc_of_le hT]
    exact fun ⟨t, X⟩ ⟨ht, hX⟩ ↦ ⟨hρ_pos X hX, hJ_pos t ht X hX⟩
  have hPW_c : ContinuousOn
      (fun p : ℝ × (Fin 2 → ℝ) ↦ materialPressure W (ρ₀ p.2) (jacobianDet φ p.1 p.2))
      (Set.uIcc 0 T ×ˢ Set.Icc a b) := by
    have hW_d : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (W q.1) q.2)
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (contDiffOn_deriv_snd_pos (k := 0) (by simpa using hW)).continuousOn
    have hfun : (fun p : ℝ × (Fin 2 → ℝ) ↦ materialPressure W (ρ₀ p.2) (jacobianDet φ p.1 p.2)) =
        fun p ↦ -(ρ₀ p.2 * deriv (W (ρ₀ p.2)) (jacobianDet φ p.1 p.2)) :=
      funext fun _ ↦ materialPressure_apply _ _ _
    have hJ_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ jacobianDet φ p.1 p.2) := by
      have hf : (fun p : ℝ × (Fin 2 → ℝ) ↦ jacobianDet φ p.1 p.2) =
          fun p ↦ (deformGrad φ p.1 p.2).det := funext fun p ↦ jacobianDet_apply _ _ _
      rw [hf]; exact (contDiff_det_matrix hgrad_cd).continuous
    rw [hfun]
    exact ((hρ₀.comp continuous_snd).continuousOn.mul
      (hW_d.comp ((hρ₀.comp continuous_snd).prodMk hJ_cont).continuousOn hsub)).neg
  let A_kin : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ π_tilde p.1 p.2 ⬝ᵥ materialVelocity δφ p.1 p.2
  let A_pk : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ matInner
    (piolaKirchhoffStress W (ρ₀ p.2) (deformGrad φ p.1 p.2)) (spatialGradVec (δφ p.1) p.2)
  let A_ext : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦
    matInner (P_ext • (deformGrad φ p.1 p.2).adjugateᵀ) (spatialGradVec (δφ p.1) p.2)
  have hA_kin_c : Continuous A_kin := continuous_sum_univ fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).continuous.comp hπ).mul
      (continuous_velocity_coord hδφ i)
  have hA_pk_c : ContinuousOn A_pk (Set.uIcc 0 T ×ˢ Set.Icc a b) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ by
      have hp_ij : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) ↦
          piolaKirchhoffStress W (ρ₀ p.2) (deformGrad φ p.1 p.2) i j)
          (Set.uIcc 0 T ×ˢ Set.Icc a b) := by
        have hfun : (fun p : ℝ × (Fin 2 → ℝ) ↦
              piolaKirchhoffStress W (ρ₀ p.2) (deformGrad φ p.1 p.2) i j) =
            fun p ↦ materialPressure W (ρ₀ p.2) (jacobianDet φ p.1 p.2) *
              (deformGrad φ p.1 p.2).adjugate j i := by
          ext p; simp [piolaKirchhoffStress, jacobianDet_apply]
        rw [hfun]
        exact hPW_c.mul (contDiff_adjugate_entry hgrad_cd j i).continuous.continuousOn
      exact hp_ij.mul (continuous_spatialGradVec_entry hδφ i j).continuousOn
  have hA_ext_c : Continuous A_ext := continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦
    (continuous_const.mul (contDiff_adjugate_entry hgrad_cd j i).continuous).mul
      (continuous_spatialGradVec_entry hδφ i j)
  have hbdry_eq :
      (∫ t in 0..T, rectBoundaryTractionIntegral a b (fun _ ↦ P_ext) (deformGrad φ t) (δφ t)) =
        ∫ t in 0..T, ∫ X in Set.Icc a b, A_ext (t, X) :=
    intervalIntegral.integral_congr fun t _ ↦
      rectBoundaryTractionIntegral_const_eq_matInner hab P_ext
        (hφ.comp (contDiff_const.prodMk contDiff_id))
        (hδφ.comp (contDiff_const.prodMk contDiff_id))
  have hi_kin : IntervalIntegrable (fun t ↦ ∫ X in Set.Icc a b, A_kin (t, X)) volume 0 T :=
    intervalIntegrable_iff.mpr (integrable_prod_Ioc_Icc hA_kin_c.continuousOn).integral_prod_left
  have hi_pk : IntervalIntegrable (fun t ↦ ∫ X in Set.Icc a b, A_pk (t, X)) volume 0 T :=
    intervalIntegrable_iff.mpr (integrable_prod_Ioc_Icc hA_pk_c).integral_prod_left
  have hi_ext : IntervalIntegrable (fun t ↦ ∫ X in Set.Icc a b, A_ext (t, X)) volume 0 T :=
    intervalIntegrable_iff.mpr (integrable_prod_Ioc_Icc hA_ext_c.continuousOn).integral_prod_left
  have hsplit : (∫ t in 0..T, ∫ X in Set.Icc a b, (A_kin (t, X) + A_pk (t, X))) =
      (∫ t in 0..T, ∫ X in Set.Icc a b, A_kin (t, X)) +
        ∫ t in 0..T, ∫ X in Set.Icc a b, A_pk (t, X) := by
    rw [← intervalIntegral.integral_add hi_kin hi_pk]
    exact intervalIntegral.integral_congr fun t ht ↦ MeasureTheory.integral_add
      ((hA_kin_c.comp (Continuous.prodMk_right t)).integrableOn_Icc)
      ((hA_pk_c.comp (Continuous.prodMk_right t).continuousOn
        fun X hX ↦ ⟨ht, hX⟩).integrableOn_Icc)
  have hcomb : (∫ t in 0..T, ∫ X in Set.Icc a b,
      matInner ((materialPressure W (ρ₀ X) (jacobianDet φ t X) - P_ext) •
        (deformGrad φ t X).adjugateᵀ) (spatialGradVec (δφ t) X)) =
      (∫ t in 0..T, ∫ X in Set.Icc a b, A_pk (t, X)) -
        ∫ t in 0..T, ∫ X in Set.Icc a b, A_ext (t, X) := by
    have hpt : ∀ (t : ℝ) (X : Fin 2 → ℝ),
        matInner ((materialPressure W (ρ₀ X) (jacobianDet φ t X) - P_ext) •
          (deformGrad φ t X).adjugateᵀ) (spatialGradVec (δφ t) X) = A_pk (t, X) - A_ext (t, X) :=
      fun t X ↦ by rw [sub_smul, matInner_sub_left]; rfl
    simp_rw [hpt]; rw [← intervalIntegral.integral_sub hi_pk hi_ext]
    exact intervalIntegral.integral_congr fun t ht ↦ MeasureTheory.integral_sub
      ((hA_pk_c.comp (Continuous.prodMk_right t).continuousOn
        fun X hX ↦ ⟨ht, hX⟩).integrableOn_Icc)
      ((hA_ext_c.comp (Continuous.prodMk_right t)).integrableOn_Icc)
  rw [hbdry_eq]
  change (∫ t in 0..T, ∫ X in Set.Icc a b, (A_kin (t, X) + A_pk (t, X))) - _ = _ ↔ _
  rw [hsplit, hcomb]; constructor <;> intro h <;> linarith

end

end Papers.arxiv_2512_08841
