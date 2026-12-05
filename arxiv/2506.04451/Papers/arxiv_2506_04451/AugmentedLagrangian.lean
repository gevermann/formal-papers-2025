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

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSplitting
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES
public import PaperLib.NumericalAnalysis.SaddlePoint.AugmentedLagrangian
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Augmented Lagrangian Preconditioner for Runge--Kutta Saddle-Point Systems

Formalization under standard Lean axioms of Section 4 (`\label{sec_4}`, lines 291--418) of
Leveque, He, and Olshanskii, *"An Augmented Lagrangian Preconditioner for Navier--Stokes Equations
with Runge--Kutta in Time"* (`arXiv:2506.04451v1`).

## Main declarations

- **Saddle-point & ideal preconditioners**: `genSaddleMatrix`, `schurComplement`,
  `idealUpperPrecond`, `approxUpperPrecond`, `idealLowerPrecond`, `idealUpperPrecond_inv_eq`,
  `idealUpperPrecond_inv_mul_genSaddleMatrix_sub_one_sq`,
  `spectrum_idealUpperPrecond_inv_mul_eq_one`,
  `minpoly_idealUpperPrecond_inv_mul_natDegree_le_two`, `gmres_idealUpperPrecond_two_steps`,
  `idealLowerPrecond_inv_mul_genSaddleMatrix_sub_one_sq`.
- **Augmented system, RK weights & AL preconditioner**: `alAugBlock`, `alAugSystem`, `alRhsU`,
  `alAugSystem_mulVec_iff`, `rkWeightMatrix`, `rkWeightMatrix_inv`, `alSchurComplement`,
  `alPrecondOp`, `gmres_alPrecondOp_two_steps`.
- **Sharp SMW & Schur approximation**: `alSchurComplement_inv_eq`,
  `not_isUnit_psi1_mul_inv_mul_psi2_of_card_lt`, `innerSchurComplement`, `psi2_inv_mul_psi1_eq`,
  `psi2_inv_mul_psi1_inv_eq`, `approxInnerSchurInv`, `approxALSchurInv`.
- **Grad-div, bridges & witness**: `gradDivAugSystem`, `psi1_mul_rkWeight_inv_mul_psi2`,
  `alAugSystem_eq_gradDiv`, `reindex_alAugBlock_one_stage_eq_alAugMatrix`, `alBlockFGS`,
  `isFlexibleArnoldi_alAugSystem_of_varPrecond`, `exists_dirk2_al_nonvacuity_witness`.

## Source correspondence (`AL_for_Navier-Stokes_with_RK_in_time.tex`)

- `\eqref{generalized_saddle_point_problem}`, `\eqref{optimal_preconditioner}`, footnote 1,
  `\eqref{approx_preconditioner}`, `\eqref{augmented_system}`, `\eqref{mathcal_W}`,
  `\eqref{AL_preconditioner}`, `\eqref{S_tilde}`, `\eqref{Schur_approx}`, lines 383--456:
  `genSaddleMatrix`, `schurComplement`, `idealUpperPrecond`, `idealLowerPrecond`,
  `approxUpperPrecond`, `alAugBlock`, `alAugSystem`, `rkWeightMatrix`, `alSchurComplement`,
  `alPrecondOp`, `alBlockFGS`, `alSchurComplement_inv_eq`, `innerSchurComplement`,
  `approxInnerSchurInv`, `approxALSchurInv`, `gradDivAugSystem`,
  `isFlexibleArnoldi_alAugSystem_of_varPrecond`.

## Formalization Notes

- Section 4 (`arXiv:2506.04451v1`, lines 385--388) states $S_\gamma^{-1} = \gamma \mathcal{W}^{-1}
  + (\Psi_2 \Phi^{-1} \Psi_1)^{-1}$ assuming $\Psi_1 \mathcal{W}^{-1} \Psi_2$ is invertible, which
  fails whenever $s \ge 1$ and $n_p < n_u$ (`not_isUnit_psi1_mul_inv_mul_psi2_of_card_lt`,
  `exists_singular_psi1_mul_inv_mul_psi2_smw_witness`). Yet `alSchurComplement_inv_eq` holds
  assuming only invertibility of $\Phi$, $\Phi + \gamma \Psi_1 \mathcal{W}^{-1} \Psi_2$, and
  $\Psi_2 \Phi^{-1} \Psi_1$.
-/

@[expose] public section

open Filter Polynomial
open scoped Kronecker Matrix

namespace Papers.arxiv_2506_04451

/-! ### Private Algebraic and Spectral Helpers -/

private lemma fromBlocks_sub {n l m o α : Type*} [AddGroup α]
    (A A' : Matrix n l α) (B B' : Matrix n m α) (C C' : Matrix o l α) (D D' : Matrix o m α) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> simp [sub_eq_add_neg]

private lemma unipotent_spectrum_eq_one {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {M : Matrix I I K} (hsq : (M - 1) ^ 2 = 0) {μ : K} (hμ : μ ∈ spectrum K M) : μ = 1 := by
  obtain ⟨v, hv, hMv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have h1 : (M - 1) *ᵥ v = (μ - 1) • v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hMv, sub_smul, one_smul]
  have h2 : ((M - 1) ^ 2) *ᵥ v = (μ - 1) ^ 2 • v := by
    rw [sq, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul, ← sq]
  rw [hsq, Matrix.zero_mulVec] at h2
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((smul_eq_zero.mp h2.symm).resolve_right hv))

private lemma unipotent_spectrum_eq_singleton {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] [Nonempty I] {M : Matrix I I K} (hsq : (M - 1) ^ 2 = 0) :
    spectrum K M = {1} := by
  ext μ; simp only [Set.mem_singleton_iff]
  refine ⟨unipotent_spectrum_eq_one hsq, fun hμ ↦ ?_⟩
  subst hμ; rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let v₀ : I → K := Pi.single i₀ 1
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 i₀; simp [v₀] at this
  by_cases hw : (M - 1) *ᵥ v₀ = 0
  · exact ⟨v₀, hv₀, by simpa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] using hw⟩
  · refine ⟨(M - 1) *ᵥ v₀, hw, ?_⟩
    have h2 : (M - 1) *ᵥ ((M - 1) *ᵥ v₀) = 0 := by
      rw [Matrix.mulVec_mulVec, ← sq, hsq, Matrix.zero_mulVec]
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] using h2

private lemma precond_gmres_two_steps {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {P A : Matrix I I 𝕜} (hP : IsUnit P) (hA : IsUnit A) (hsq : (P⁻¹ * A - 1) ^ 2 = 0)
    (b x₀ : EuclideanSpace 𝕜 I) :
    b - A.toEuclideanLin ((P⁻¹ * A).gmresIterate (P⁻¹.toEuclideanLin b) x₀ 2) = 0 ∧
      (P⁻¹ * A).gmresIterate (P⁻¹.toEuclideanLin b) x₀ 2 = A⁻¹.toEuclideanLin b := by
  let M := P⁻¹ * A
  have hM : IsUnit M := (Matrix.isUnit_nonsing_inv_iff.mpr hP).mul hA
  obtain ⟨_, hsol⟩ :=
    Matrix.gmresIterate_two_eq_inv_of_sub_one_sq_eq_zero hM hsq (P⁻¹.toEuclideanLin b) x₀
  have hPdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hM_inv : M⁻¹ * P⁻¹ = A⁻¹ := by
    change (P⁻¹ * A)⁻¹ * P⁻¹ = A⁻¹
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hPdet, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P hPdet, Matrix.mul_one]
  have hsol' : M.gmresIterate (P⁻¹.toEuclideanLin b) x₀ 2 = A⁻¹.toEuclideanLin b := by
    rw [hsol, ← hM_inv]; apply WithLp.ofLp_injective 2
    change M⁻¹ *ᵥ (P⁻¹ *ᵥ b.ofLp) = (M⁻¹ * P⁻¹) *ᵥ b.ofLp; exact Matrix.mulVec_mulVec _ _ _
  have hres' : b - A.toEuclideanLin (M.gmresIterate (P⁻¹.toEuclideanLin b) x₀ 2) = 0 := by
    rw [hsol']; apply WithLp.ofLp_injective 2; change b.ofLp - A *ᵥ (A⁻¹ *ᵥ b.ofLp) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec, sub_self]
  exact ⟨hres', hsol'⟩

/-! ### 1. Generalized Saddle-Point Problem and Ideal Preconditioners -/

section GeneralizedSaddlePoint

section Defs
variable {U P R : Type*}
/-- Generalized $2 \times 2$ block saddle-point matrix `[[Φ, Ψ₁], [Ψ₂, -Θ]]`. -/
def genSaddleMatrix [Neg R] (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (Θ : Matrix P P R) : Matrix (U ⊕ P) (U ⊕ P) R := Matrix.fromBlocks Φ Ψ₁ Ψ₂ (-Θ)
/-- Definitional unfolding of `genSaddleMatrix`. -/
theorem genSaddleMatrix_def [Neg R] (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (Θ : Matrix P P R) : genSaddleMatrix Φ Ψ₁ Ψ₂ Θ = Matrix.fromBlocks Φ Ψ₁ Ψ₂ (-Θ) := rfl
/-- Block matrix-vector product for `genSaddleMatrix`. -/
theorem genSaddleMatrix_mulVec_sumElim [Fintype U] [Fintype P] [NonUnitalNonAssocRing R]
    (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R) (Θ : Matrix P P R)
    (y₁ : U → R) (y₂ : P → R) :
    genSaddleMatrix Φ Ψ₁ Ψ₂ Θ *ᵥ Sum.elim y₁ y₂ =
      Sum.elim (Φ *ᵥ y₁ + Ψ₁ *ᵥ y₂) (Ψ₂ *ᵥ y₁ + (-Θ) *ᵥ y₂) := by
  rw [genSaddleMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
/-- Practical block upper-triangular approximate preconditioner `[[Φ̂, Ψ₁], [0, -Ŝ]]`. -/
def approxUpperPrecond [Zero R] [Neg R] (Φhat : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Shat : Matrix P P R) : Matrix (U ⊕ P) (U ⊕ P) R := Matrix.fromBlocks Φhat Ψ₁ 0 (-Shat)
/-- Definitional unfolding of `approxUpperPrecond`. -/
theorem approxUpperPrecond_def [Zero R] [Neg R] (Φhat : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Shat : Matrix P P R) :
    approxUpperPrecond Φhat Ψ₁ Shat = Matrix.fromBlocks Φhat Ψ₁ 0 (-Shat) := rfl
/-- Lower-left zero block of `approxUpperPrecond`. -/
@[simp, grind =] theorem approxUpperPrecond_apply₂₁ [Zero R] [Neg R] (Φhat : Matrix U U R)
    (Ψ₁ : Matrix U P R) (Shat : Matrix P P R) (i : P) (j : U) :
    approxUpperPrecond Φhat Ψ₁ Shat (Sum.inr i) (Sum.inl j) = 0 := rfl

section CommRingDefs
variable [Fintype U] [DecidableEq U] [CommRing R]
/-- Schur complement `S := Θ + Ψ₂ * Φ⁻¹ * Ψ₁` of `genSaddleMatrix Φ Ψ₁ Ψ₂ Θ`. -/
noncomputable def schurComplement (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) (Θ : Matrix P P R) : Matrix P P R := Θ + Ψ₂ * Φ⁻¹ * Ψ₁
/-- Definitional unfolding of `schurComplement`. -/
theorem schurComplement_def (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (Θ : Matrix P P R) : schurComplement Φ Ψ₁ Ψ₂ Θ = Θ + Ψ₂ * Φ⁻¹ * Ψ₁ := rfl
/-- Entrywise formula for `schurComplement`. -/
@[simp, grind =] theorem schurComplement_apply (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) (Θ : Matrix P P R) (i j : P) :
    schurComplement Φ Ψ₁ Ψ₂ Θ i j = Θ i j + (Ψ₂ * Φ⁻¹ * Ψ₁) i j := rfl
/-- When `Θ = 0`, `schurComplement` reduces to `Ψ₂ * Φ⁻¹ * Ψ₁`. -/
@[simp, grind =] theorem schurComplement_zero_right (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) : schurComplement Φ Ψ₁ Ψ₂ 0 = Ψ₂ * Φ⁻¹ * Ψ₁ := by
  rw [schurComplement_def, zero_add]
/-- Ideal block upper-triangular preconditioner `[[Φ, Ψ₁], [0, -S]]`. -/
noncomputable def idealUpperPrecond (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) (Θ : Matrix P P R) : Matrix (U ⊕ P) (U ⊕ P) R :=
  Matrix.fromBlocks Φ Ψ₁ 0 (-schurComplement Φ Ψ₁ Ψ₂ Θ)
/-- Definitional unfolding of `idealUpperPrecond`. -/
theorem idealUpperPrecond_def (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (Θ : Matrix P P R) :
    idealUpperPrecond Φ Ψ₁ Ψ₂ Θ = Matrix.fromBlocks Φ Ψ₁ 0 (-schurComplement Φ Ψ₁ Ψ₂ Θ) := rfl
/-- Lower-left zero block of `idealUpperPrecond`. -/
@[simp, grind =] theorem idealUpperPrecond_apply₂₁ (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) (Θ : Matrix P P R) (i : P) (j : U) :
    idealUpperPrecond Φ Ψ₁ Ψ₂ Θ (Sum.inr i) (Sum.inl j) = 0 := rfl
/-- Ideal block lower-triangular preconditioner `[[Φ, 0], [Ψ₂, -S]]`. -/
noncomputable def idealLowerPrecond (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) (Θ : Matrix P P R) : Matrix (U ⊕ P) (U ⊕ P) R :=
  Matrix.fromBlocks Φ 0 Ψ₂ (-schurComplement Φ Ψ₁ Ψ₂ Θ)
/-- Definitional unfolding of `idealLowerPrecond`. -/
theorem idealLowerPrecond_def (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (Θ : Matrix P P R) :
    idealLowerPrecond Φ Ψ₁ Ψ₂ Θ = Matrix.fromBlocks Φ 0 Ψ₂ (-schurComplement Φ Ψ₁ Ψ₂ Θ) := rfl
/-- Upper-right zero block of `idealLowerPrecond`. -/
@[simp, grind =] theorem idealLowerPrecond_apply₁₂ (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) (Θ : Matrix P P R) (i : U) (j : P) :
    idealLowerPrecond Φ Ψ₁ Ψ₂ Θ (Sum.inl i) (Sum.inr j) = 0 := rfl
end CommRingDefs
end Defs

section IdealPrecondRing
variable {U P R : Type*} [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P] [CommRing R]
variable {Φ : Matrix U U R} {Ψ₁ : Matrix U P R} {Ψ₂ : Matrix P U R} {Θ : Matrix P P R}
/-- `approxUpperPrecond Φhat Ψ₁ Shat` is invertible iff both `Φhat` and `Shat` are units. -/
@[simp, grind =] theorem isUnit_approxUpperPrecond_iff {Φhat : Matrix U U R} {Shat : Matrix P P R} :
    IsUnit (approxUpperPrecond Φhat Ψ₁ Shat) ↔ IsUnit Φhat ∧ IsUnit Shat := by
  rw [approxUpperPrecond_def, Matrix.isUnit_fromBlocks_zero₂₁, IsUnit.neg_iff]
/-- `idealUpperPrecond Φ Ψ₁ Ψ₂ Θ` is invertible iff `Φ` and `schurComplement` are units. -/
@[simp, grind =] theorem isUnit_idealUpperPrecond_iff :
    IsUnit (idealUpperPrecond Φ Ψ₁ Ψ₂ Θ) ↔ IsUnit Φ ∧ IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ) := by
  rw [idealUpperPrecond_def, Matrix.isUnit_fromBlocks_zero₂₁, IsUnit.neg_iff]
/-- Invertibility of `idealUpperPrecond` when `Φ` and the Schur complement are units. -/
theorem isUnit_idealUpperPrecond (hΦ : IsUnit Φ) (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ)) :
    IsUnit (idealUpperPrecond Φ Ψ₁ Ψ₂ Θ) := isUnit_idealUpperPrecond_iff.mpr ⟨hΦ, hS⟩
/-- Explicit block inverse of `idealUpperPrecond`. -/
theorem idealUpperPrecond_inv_eq (hΦ : IsUnit Φ) (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ)) :
    (idealUpperPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ = Matrix.fromBlocks Φ⁻¹
      (Φ⁻¹ * Ψ₁ * (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹) 0 (-(schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹) := by
  have hΦmul : Φ * Φ⁻¹ = 1 := Matrix.mul_nonsing_inv Φ (Φ.isUnit_iff_isUnit_det.mp hΦ)
  have hSmul : schurComplement Φ Ψ₁ Ψ₂ Θ * (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((schurComplement Φ Ψ₁ Ψ₂ Θ).isUnit_iff_isUnit_det.mp hS)
  refine Matrix.inv_eq_right_inv ?_; rw [idealUpperPrecond_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hΦmul, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, hSmul]
  rw [Matrix.mul_assoc Φ⁻¹ Ψ₁ _, ← Matrix.mul_assoc Φ Φ⁻¹ _, hΦmul, Matrix.one_mul,
    add_neg_cancel, Matrix.fromBlocks_one]
/-- Block formula for `(idealUpperPrecond)⁻¹ * genSaddleMatrix`. -/
theorem idealUpperPrecond_inv_mul_genSaddleMatrix_eq (hΦ : IsUnit Φ)
    (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ)) : let S := schurComplement Φ Ψ₁ Ψ₂ Θ
    (idealUpperPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ * genSaddleMatrix Φ Ψ₁ Ψ₂ Θ = Matrix.fromBlocks
      (1 + Φ⁻¹ * Ψ₁ * S⁻¹ * Ψ₂) (Φ⁻¹ * Ψ₁ * S⁻¹ * (Ψ₂ * Φ⁻¹ * Ψ₁)) (-(S⁻¹ * Ψ₂))
      (1 - S⁻¹ * Ψ₂ * Φ⁻¹ * Ψ₁) := by
  intro S
  have hΦinv : Φ⁻¹ * Φ = 1 := Matrix.nonsing_inv_mul Φ (Φ.isUnit_iff_isUnit_det.mp hΦ)
  have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS)
  have hSΘ : S⁻¹ * Θ = 1 - S⁻¹ * (Ψ₂ * Φ⁻¹ * Ψ₁) := by
    rw [show Θ = S - Ψ₂ * Φ⁻¹ * Ψ₁ by
      dsimp only [S]; rw [schurComplement_def, add_sub_cancel_right], Matrix.mul_sub, hSinv]
  rw [idealUpperPrecond_inv_eq hΦ hS, genSaddleMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, zero_add, hΦinv, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  refine Matrix.fromBlocks_inj.mpr ⟨rfl, ?_, rfl, ?_⟩
  · rw [Matrix.mul_assoc (Φ⁻¹ * Ψ₁) S⁻¹ Θ, hSΘ, Matrix.mul_sub, Matrix.mul_one]
    simp only [Matrix.mul_assoc]; abel
  · rw [hSΘ]; simp only [Matrix.mul_assoc]
/-- Quadratic minimal-polynomial annihilation `((P⁻¹ * A - 1) ^ 2 = 0)` for `idealUpperPrecond`. -/
theorem idealUpperPrecond_inv_mul_genSaddleMatrix_sub_one_sq (hΦ : IsUnit Φ)
    (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ)) :
    ((idealUpperPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ * genSaddleMatrix Φ Ψ₁ Ψ₂ Θ - 1) ^ 2 = 0 := by
  rw [idealUpperPrecond_inv_mul_genSaddleMatrix_eq hΦ hS, ← Matrix.fromBlocks_one, fromBlocks_sub,
    add_sub_cancel_left, sub_zero, sub_zero, sub_sub_cancel_left, sq, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, add_neg_cancel,
    neg_add_cancel, Matrix.fromBlocks_zero]
/-- Right-preconditioned block formula `genSaddleMatrix * (idealUpperPrecond)⁻¹`. -/
theorem genSaddleMatrix_mul_idealUpperPrecond_inv_eq (hΦ : IsUnit Φ)
    (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ)) :
    genSaddleMatrix Φ Ψ₁ Ψ₂ Θ * (idealUpperPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ =
      Matrix.fromBlocks 1 0 (Ψ₂ * Φ⁻¹) 1 := by
  have hΦmul : Φ * Φ⁻¹ = 1 := Matrix.mul_nonsing_inv Φ (Φ.isUnit_iff_isUnit_det.mp hΦ)
  have hSmul : schurComplement Φ Ψ₁ Ψ₂ Θ * (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((schurComplement Φ Ψ₁ Ψ₂ Θ).isUnit_iff_isUnit_det.mp hS)
  rw [genSaddleMatrix_def, idealUpperPrecond_inv_eq hΦ hS, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, hΦmul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  refine Matrix.fromBlocks_inj.mpr ⟨rfl, ?_, rfl, ?_⟩
  · rw [Matrix.mul_assoc Φ⁻¹ Ψ₁ _, ← Matrix.mul_assoc Φ Φ⁻¹ _, hΦmul, Matrix.one_mul,
      add_neg_cancel]
  · rw [show Ψ₂ * (Φ⁻¹ * Ψ₁ * (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹) +
        Θ * (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ = schurComplement Φ Ψ₁ Ψ₂ Θ *
        (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ by
      rw [schurComplement_def, Matrix.add_mul, add_comm]; simp only [Matrix.mul_assoc]]; exact hSmul
/-- Right-preconditioned nilpotence `(A * P⁻¹ - 1) ^ 2 = 0` for `idealUpperPrecond`. -/
theorem genSaddleMatrix_mul_idealUpperPrecond_inv_sub_one_sq (hΦ : IsUnit Φ)
    (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ)) :
    (genSaddleMatrix Φ Ψ₁ Ψ₂ Θ * (idealUpperPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ - 1) ^ 2 = 0 := by
  rw [genSaddleMatrix_mul_idealUpperPrecond_inv_eq hΦ hS, ← Matrix.fromBlocks_one, fromBlocks_sub,
    sub_self, sub_zero, sq, Matrix.fromBlocks_multiply]; simp
/-- When `Φ` is a unit, `genSaddleMatrix Φ Ψ₁ Ψ₂ Θ` is a unit iff its Schur complement is. -/
theorem isUnit_genSaddleMatrix_iff_of_isUnit (hΦ : IsUnit Φ) :
    IsUnit (genSaddleMatrix Φ Ψ₁ Ψ₂ Θ) ↔ IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ) := by
  obtain ⟨_⟩ := hΦ.nonempty_invertible
  rw [genSaddleMatrix_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
    Matrix.invOf_eq_nonsing_inv,
    show -Θ - Ψ₂ * Φ⁻¹ * Ψ₁ = -schurComplement Φ Ψ₁ Ψ₂ Θ by rw [schurComplement_def]; abel,
    IsUnit.neg_iff]
/-- Nonsingularity of `genSaddleMatrix` from invertibility of `Φ` and `schurComplement`. -/
theorem isUnit_genSaddleMatrix_of_isUnit_schur (hΦ : IsUnit Φ)
    (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ)) : IsUnit (genSaddleMatrix Φ Ψ₁ Ψ₂ Θ) :=
  (isUnit_genSaddleMatrix_iff_of_isUnit hΦ).mpr hS
/-- Invertibility of `schurComplement` from invertibility of `Φ` and `genSaddleMatrix`. -/
theorem isUnit_schurComplement_of_isUnit_genSaddleMatrix (hΦ : IsUnit Φ)
    (hA : IsUnit (genSaddleMatrix Φ Ψ₁ Ψ₂ Θ)) : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ) :=
  (isUnit_genSaddleMatrix_iff_of_isUnit hΦ).mp hA
/-- `idealLowerPrecond Φ Ψ₁ Ψ₂ Θ` is invertible iff `Φ` and `schurComplement` are units. -/
@[simp, grind =] theorem isUnit_idealLowerPrecond_iff :
    IsUnit (idealLowerPrecond Φ Ψ₁ Ψ₂ Θ) ↔ IsUnit Φ ∧ IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ) := by
  rw [idealLowerPrecond_def, Matrix.isUnit_fromBlocks_zero₁₂, IsUnit.neg_iff]
/-- Invertibility of `idealLowerPrecond` when `Φ` and the Schur complement are units. -/
theorem isUnit_idealLowerPrecond (hΦ : IsUnit Φ) (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ)) :
    IsUnit (idealLowerPrecond Φ Ψ₁ Ψ₂ Θ) := isUnit_idealLowerPrecond_iff.mpr ⟨hΦ, hS⟩
/-- Explicit block inverse of the block lower-triangular preconditioner `idealLowerPrecond`. -/
theorem idealLowerPrecond_inv_eq (hΦ : IsUnit Φ) (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ)) :
    (idealLowerPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ = Matrix.fromBlocks Φ⁻¹ 0
      ((schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ * Ψ₂ * Φ⁻¹) (-(schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹) := by
  have hΦmul : Φ * Φ⁻¹ = 1 := Matrix.mul_nonsing_inv Φ (Φ.isUnit_iff_isUnit_det.mp hΦ)
  have hSmul : schurComplement Φ Ψ₁ Ψ₂ Θ * (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((schurComplement Φ Ψ₁ Ψ₂ Θ).isUnit_iff_isUnit_det.mp hS)
  refine Matrix.inv_eq_right_inv ?_; rw [idealLowerPrecond_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hΦmul, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, neg_zero, hSmul]
  rw [← Matrix.mul_assoc _ ((schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ * Ψ₂) Φ⁻¹,
    ← Matrix.mul_assoc _ (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ Ψ₂, hSmul, Matrix.one_mul,
    add_neg_cancel, Matrix.fromBlocks_one]
/-- Block formula for `(idealLowerPrecond)⁻¹ * genSaddleMatrix`. -/
theorem idealLowerPrecond_inv_mul_genSaddleMatrix_eq (hΦ : IsUnit Φ)
    (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ)) :
    (idealLowerPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ * genSaddleMatrix Φ Ψ₁ Ψ₂ Θ =
      Matrix.fromBlocks 1 (Φ⁻¹ * Ψ₁) 0 1 := by
  have hΦinv : Φ⁻¹ * Φ = 1 := Matrix.nonsing_inv_mul Φ (Φ.isUnit_iff_isUnit_det.mp hΦ)
  have hSinv : (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ * schurComplement Φ Ψ₁ Ψ₂ Θ = 1 :=
    Matrix.nonsing_inv_mul _ ((schurComplement Φ Ψ₁ Ψ₂ Θ).isUnit_iff_isUnit_det.mp hS)
  rw [idealLowerPrecond_inv_eq hΦ hS, genSaddleMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, hΦinv, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero]
  refine Matrix.fromBlocks_inj.mpr ⟨rfl, rfl, ?_, ?_⟩
  · rw [Matrix.mul_assoc ((schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ * Ψ₂) Φ⁻¹ Φ, hΦinv, Matrix.mul_one,
      add_neg_cancel]
  · rw [show (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ * Ψ₂ * Φ⁻¹ * Ψ₁ + (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ * Θ =
        (schurComplement Φ Ψ₁ Ψ₂ Θ)⁻¹ * schurComplement Φ Ψ₁ Ψ₂ Θ by
      rw [schurComplement_def, Matrix.mul_add, add_comm]; simp only [Matrix.mul_assoc]]; exact hSinv
/-- Footnote lower-triangular quadratic nilpotence: `((P_L⁻¹ * A - 1) ^ 2 = 0)`. -/
theorem idealLowerPrecond_inv_mul_genSaddleMatrix_sub_one_sq (hΦ : IsUnit Φ)
    (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ)) :
    ((idealLowerPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ * genSaddleMatrix Φ Ψ₁ Ψ₂ Θ - 1) ^ 2 = 0 := by
  rw [idealLowerPrecond_inv_mul_genSaddleMatrix_eq hΦ hS, ← Matrix.fromBlocks_one, fromBlocks_sub,
    sub_self, sub_zero, sq, Matrix.fromBlocks_multiply]; simp
end IdealPrecondRing

section IdealPrecondField
variable {U P K : Type*} [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P] [Field K]
variable {Φ : Matrix U U K} {Ψ₁ : Matrix U P K} {Ψ₂ : Matrix P U K} {Θ : Matrix P P K}
variable (hΦ : IsUnit Φ) (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ))
include hΦ hS
/-- Every element of `spectrum K ((idealUpperPrecond)⁻¹ * genSaddleMatrix)` equals `1`. -/
theorem spectrum_idealUpperPrecond_inv_mul_eq_one {μ : K}
    (hμ : μ ∈ spectrum K ((idealUpperPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ * genSaddleMatrix Φ Ψ₁ Ψ₂ Θ)) : μ = 1 :=
  unipotent_spectrum_eq_one (idealUpperPrecond_inv_mul_genSaddleMatrix_sub_one_sq hΦ hS) hμ
/-- When `U ⊕ P` is nonempty, `spectrum K ((idealUpperPrecond)⁻¹ * genSaddleMatrix) = {1}`. -/
theorem spectrum_idealUpperPrecond_inv_mul_eq_singleton [Nonempty (U ⊕ P)] :
    spectrum K ((idealUpperPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ * genSaddleMatrix Φ Ψ₁ Ψ₂ Θ) = {1} :=
  unipotent_spectrum_eq_singleton (idealUpperPrecond_inv_mul_genSaddleMatrix_sub_one_sq hΦ hS)
/-- Minimal polynomial degree bound `(minpoly K (P⁻¹ * A)).natDegree ≤ 2`. -/
theorem minpoly_idealUpperPrecond_inv_mul_natDegree_le_two :
    (minpoly K ((idealUpperPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ * genSaddleMatrix Φ Ψ₁ Ψ₂ Θ)).natDegree ≤ 2 :=
  Matrix.minpoly_natDegree_le_two_of_sub_one_sq_eq_zero
    (idealUpperPrecond_inv_mul_genSaddleMatrix_sub_one_sq hΦ hS)
/-- When `Ψ₂ ≠ 0`, the minimal polynomial of `P⁻¹ * A` has degree exactly `2`. -/
theorem minpoly_idealUpperPrecond_inv_mul_natDegree_eq_two (hΨ₂ : Ψ₂ ≠ 0) :
    (minpoly K ((idealUpperPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ * genSaddleMatrix Φ Ψ₁ Ψ₂ Θ)).natDegree = 2 := by
  refine Matrix.minpoly_natDegree_eq_two_of_sub_one_sq_eq_zero_of_ne_one
    (idealUpperPrecond_inv_mul_genSaddleMatrix_sub_one_sq hΦ hS) fun h1 ↦ hΨ₂ ?_
  have h21 := congr_arg Matrix.toBlocks₂₁ h1
  rw [idealUpperPrecond_inv_mul_genSaddleMatrix_eq hΦ hS, Matrix.toBlocks_fromBlocks₂₁,
    ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₁, neg_eq_zero] at h21
  have hSmul := congr_arg (schurComplement Φ Ψ₁ Ψ₂ Θ * ·) h21
  rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((schurComplement Φ Ψ₁ Ψ₂ Θ).isUnit_iff_isUnit_det.mp hS),
    Matrix.one_mul, Matrix.mul_zero] at hSmul
/-- Every element of `spectrum K ((idealLowerPrecond)⁻¹ * genSaddleMatrix)` equals `1`. -/
theorem spectrum_idealLowerPrecond_inv_mul_eq_one {μ : K}
    (hμ : μ ∈ spectrum K ((idealLowerPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ * genSaddleMatrix Φ Ψ₁ Ψ₂ Θ)) : μ = 1 :=
  unipotent_spectrum_eq_one (idealLowerPrecond_inv_mul_genSaddleMatrix_sub_one_sq hΦ hS) hμ
/-- Minimal polynomial degree bound `(minpoly K (P_L⁻¹ * A)).natDegree ≤ 2`. -/
theorem minpoly_idealLowerPrecond_inv_mul_natDegree_le_two :
    (minpoly K ((idealLowerPrecond Φ Ψ₁ Ψ₂ Θ)⁻¹ * genSaddleMatrix Φ Ψ₁ Ψ₂ Θ)).natDegree ≤ 2 :=
  Matrix.minpoly_natDegree_le_two_of_sub_one_sq_eq_zero
    (idealLowerPrecond_inv_mul_genSaddleMatrix_sub_one_sq hΦ hS)
end IdealPrecondField

section IdealPrecondGMRES
variable {U P 𝕜 : Type*} [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P] [RCLike 𝕜]
variable {Φ : Matrix U U 𝕜} {Ψ₁ : Matrix U P 𝕜} {Ψ₂ : Matrix P U 𝕜} {Θ : Matrix P P 𝕜}
variable (hΦ : IsUnit Φ) (hS : IsUnit (schurComplement Φ Ψ₁ Ψ₂ Θ))
include hΦ hS
/-- Exact 2-step GMRES termination for `genSaddleMatrix` preconditioned by `idealUpperPrecond`. -/
theorem gmres_idealUpperPrecond_two_steps (b x₀ : EuclideanSpace 𝕜 (U ⊕ P)) :
    let P_id := idealUpperPrecond Φ Ψ₁ Ψ₂ Θ; let A := genSaddleMatrix Φ Ψ₁ Ψ₂ Θ
    let M := P_id⁻¹ * A
    b - A.toEuclideanLin (M.gmresIterate (P_id⁻¹.toEuclideanLin b) x₀ 2) = 0 ∧
      M.gmresIterate (P_id⁻¹.toEuclideanLin b) x₀ 2 = A⁻¹.toEuclideanLin b :=
  precond_gmres_two_steps (isUnit_idealUpperPrecond hΦ hS)
    (isUnit_genSaddleMatrix_of_isUnit_schur hΦ hS)
    (idealUpperPrecond_inv_mul_genSaddleMatrix_sub_one_sq hΦ hS) b x₀
/-- Exact 2-step GMRES termination for `genSaddleMatrix` preconditioned by `idealLowerPrecond`. -/
theorem gmres_idealLowerPrecond_two_steps (b x₀ : EuclideanSpace 𝕜 (U ⊕ P)) :
    let P_L := idealLowerPrecond Φ Ψ₁ Ψ₂ Θ; let A := genSaddleMatrix Φ Ψ₁ Ψ₂ Θ
    let M := P_L⁻¹ * A
    b - A.toEuclideanLin (M.gmresIterate (P_L⁻¹.toEuclideanLin b) x₀ 2) = 0 ∧
      M.gmresIterate (P_L⁻¹.toEuclideanLin b) x₀ 2 = A⁻¹.toEuclideanLin b :=
  precond_gmres_two_steps (isUnit_idealLowerPrecond hΦ hS)
    (isUnit_genSaddleMatrix_of_isUnit_schur hΦ hS)
    (idealLowerPrecond_inv_mul_genSaddleMatrix_sub_one_sq hΦ hS) b x₀
end IdealPrecondGMRES

end GeneralizedSaddlePoint

/-! ### 2. Augmented System, Runge--Kutta Weight Matrix, and AL Preconditioner -/

section AugmentedSystem

section RKWeightDef
variable {S P R : Type*}
/-- Runge--Kutta block weight matrix `W_RK = (Δt • A_RK) ⊗ₖ W`. -/
def rkWeightMatrix [Semiring R] (Δt : R) (A_RK : Matrix S S R)
    (W : Matrix P P R) : Matrix (S × P) (S × P) R := (Δt • A_RK) ⊗ₖ W
/-- Definitional unfolding of `rkWeightMatrix`. -/
theorem rkWeightMatrix_def [Semiring R] (Δt : R) (A_RK : Matrix S S R) (W : Matrix P P R) :
    rkWeightMatrix Δt A_RK W = (Δt • A_RK) ⊗ₖ W := rfl
/-- Entrywise formula for `rkWeightMatrix`. -/
@[simp, grind =] theorem rkWeightMatrix_apply [Semiring R] (Δt : R)
    (A_RK : Matrix S S R) (W : Matrix P P R) (i j : S × P) :
    rkWeightMatrix Δt A_RK W i j = (Δt * A_RK i.1 j.1) * W i.2 j.2 := rfl
/-- Scalar-pulled form `rkWeightMatrix Δt A_RK W = Δt • (A_RK ⊗ₖ W)`. -/
theorem rkWeightMatrix_eq_smul [CommSemiring R] (Δt : R) (A_RK : Matrix S S R) (W : Matrix P P R) :
    rkWeightMatrix Δt A_RK W = Δt • (A_RK ⊗ₖ W) := by rw [rkWeightMatrix_def, Matrix.smul_kronecker]
end RKWeightDef

section Defs
variable {U P R : Type*} [Fintype P] [DecidableEq P] [CommRing R]
/-- Augmented `(1, 1)` block `Φ + γ • (Ψ₁ * W⁻¹ * Ψ₂)`. -/
noncomputable def alAugBlock (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (W : Matrix P P R) (γ : R) : Matrix U U R := Φ + γ • (Ψ₁ * W⁻¹ * Ψ₂)
/-- Definitional unfolding of `alAugBlock`. -/
theorem alAugBlock_def (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (W : Matrix P P R) (γ : R) : alAugBlock Φ Ψ₁ Ψ₂ W γ = Φ + γ • (Ψ₁ * W⁻¹ * Ψ₂) := rfl
/-- Entrywise formula for `alAugBlock`. -/
@[simp, grind =] theorem alAugBlock_apply (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) (W : Matrix P P R) (γ : R) (i j : U) :
    alAugBlock Φ Ψ₁ Ψ₂ W γ i j = Φ i j + γ * (Ψ₁ * W⁻¹ * Ψ₂) i j := rfl
/-- At `γ = 0`, `alAugBlock` reduces to `Φ`. -/
@[simp, grind =] theorem alAugBlock_zero_param (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) (W : Matrix P P R) : alAugBlock Φ Ψ₁ Ψ₂ W 0 = Φ := by
  rw [alAugBlock_def, zero_smul, add_zero]
/-- Augmented saddle-point system matrix `[[Φ + γ Ψ₁ W⁻¹ Ψ₂, Ψ₁], [Ψ₂, 0]]`. -/
noncomputable def alAugSystem (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (W : Matrix P P R) (γ : R) : Matrix (U ⊕ P) (U ⊕ P) R :=
  genSaddleMatrix (alAugBlock Φ Ψ₁ Ψ₂ W γ) Ψ₁ Ψ₂ 0
/-- Definitional unfolding of `alAugSystem`. -/
theorem alAugSystem_def (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (W : Matrix P P R) (γ : R) :
    alAugSystem Φ Ψ₁ Ψ₂ W γ = genSaddleMatrix (alAugBlock Φ Ψ₁ Ψ₂ W γ) Ψ₁ Ψ₂ 0 := rfl
/-- Block representation of `alAugSystem`. -/
theorem alAugSystem_eq_fromBlocks (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (W : Matrix P P R) (γ : R) :
    alAugSystem Φ Ψ₁ Ψ₂ W γ = Matrix.fromBlocks (alAugBlock Φ Ψ₁ Ψ₂ W γ) Ψ₁ Ψ₂ 0 := by
  rw [alAugSystem_def, genSaddleMatrix_def, neg_zero]
/-- Augmented velocity right-hand side `b_u + γ • (Ψ₁ *ᵥ (W⁻¹ *ᵥ b_p))`. -/
noncomputable def alRhsU (Ψ₁ : Matrix U P R) (W : Matrix P P R) (γ : R)
    (b_u : U → R) (b_p : P → R) : U → R := b_u + γ • (Ψ₁ *ᵥ (W⁻¹ *ᵥ b_p))
/-- Definitional unfolding of `alRhsU`. -/
theorem alRhsU_def (Ψ₁ : Matrix U P R) (W : Matrix P P R) (γ : R) (b_u : U → R) (b_p : P → R) :
    alRhsU Ψ₁ W γ b_u b_p = b_u + γ • (Ψ₁ *ᵥ (W⁻¹ *ᵥ b_p)) := rfl
/-- Entrywise formula for `alRhsU`. -/
@[simp, grind =] theorem alRhsU_apply (Ψ₁ : Matrix U P R) (W : Matrix P P R) (γ : R)
    (b_u : U → R) (b_p : P → R) (i : U) :
    alRhsU Ψ₁ W γ b_u b_p i = b_u i + γ * (Ψ₁ *ᵥ (W⁻¹ *ᵥ b_p)) i := rfl

section WithU
variable [Fintype U]
/-- Block matrix-vector product for `alAugSystem`. -/
theorem alAugSystem_mulVec_sumElim (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) (W : Matrix P P R) (γ : R) (y_u : U → R) (y_p : P → R) :
    alAugSystem Φ Ψ₁ Ψ₂ W γ *ᵥ Sum.elim y_u y_p =
      Sum.elim (alAugBlock Φ Ψ₁ Ψ₂ W γ *ᵥ y_u + Ψ₁ *ᵥ y_p) (Ψ₂ *ᵥ y_u) := by
  rw [alAugSystem_def, genSaddleMatrix_mulVec_sumElim, neg_zero, Matrix.zero_mulVec, add_zero]
/-- Equivalence between the augmented system and unaugmented saddle-point system via `(W⁻¹ *ᵥ b_p)`
since `Ψ₂ *ᵥ y_u = b_p` cancels the augmentation term on both sides. -/
theorem alAugSystem_mulVec_iff {Φ : Matrix U U R} {Ψ₁ : Matrix U P R} {Ψ₂ : Matrix P U R}
    {W : Matrix P P R} (γ : R) (y_u : U → R) (y_p : P → R) (b_u : U → R) (b_p : P → R) :
    alAugSystem Φ Ψ₁ Ψ₂ W γ *ᵥ Sum.elim y_u y_p = Sum.elim (alRhsU Ψ₁ W γ b_u b_p) b_p ↔
      genSaddleMatrix Φ Ψ₁ Ψ₂ 0 *ᵥ Sum.elim y_u y_p = Sum.elim b_u b_p := by
  rw [alAugSystem_mulVec_sumElim, genSaddleMatrix_mulVec_sumElim, neg_zero, Matrix.zero_mulVec,
    add_zero]
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun i ↦ ?_, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun i ↦ ?_, h₂⟩⟩
  · have h₂' : Ψ₂ *ᵥ y_u = b_p := funext h₂; have hi := h₁ i; rw [alAugBlock_def] at hi
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← Matrix.mulVec_mulVec, h₂', alRhsU_apply] at hi ⊢
    exact add_right_cancel (by linear_combination hi)
  · have h₂' : Ψ₂ *ᵥ y_u = b_p := funext h₂; rw [alAugBlock_def]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← Matrix.mulVec_mulVec, h₂', alRhsU_apply]
    have hi := h₁ i; simp only [Pi.add_apply] at hi; linear_combination hi
section DecU
variable [DecidableEq U]
/-- Augmented Schur complement `S_γ := Ψ₂ * (alAugBlock Φ Ψ₁ Ψ₂ W γ)⁻¹ * Ψ₁`. -/
noncomputable def alSchurComplement (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) (W : Matrix P P R) (γ : R) : Matrix P P R :=
  Ψ₂ * (alAugBlock Φ Ψ₁ Ψ₂ W γ)⁻¹ * Ψ₁
/-- Definitional unfolding of `alSchurComplement`. -/
theorem alSchurComplement_def (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (W : Matrix P P R) (γ : R) :
    alSchurComplement Φ Ψ₁ Ψ₂ W γ = Ψ₂ * (alAugBlock Φ Ψ₁ Ψ₂ W γ)⁻¹ * Ψ₁ := rfl
/-- Identification of `alSchurComplement` with `schurComplement` of the augmented system. -/
theorem alSchurComplement_eq_schurComplement (Φ : Matrix U U R) (Ψ₁ : Matrix U P R)
    (Ψ₂ : Matrix P U R) (W : Matrix P P R) (γ : R) :
    alSchurComplement Φ Ψ₁ Ψ₂ W γ = schurComplement (alAugBlock Φ Ψ₁ Ψ₂ W γ) Ψ₁ Ψ₂ 0 := by
  rw [alSchurComplement_def, schurComplement_zero_right]
/-- Ideal augmented Lagrangian preconditioner `[[Φ + γ Ψ₁ W⁻¹ Ψ₂, Ψ₁], [0, -S_γ]]`. -/
noncomputable def alPrecondOp (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (W : Matrix P P R) (γ : R) : Matrix (U ⊕ P) (U ⊕ P) R :=
  idealUpperPrecond (alAugBlock Φ Ψ₁ Ψ₂ W γ) Ψ₁ Ψ₂ 0
/-- Definitional unfolding of `alPrecondOp`. -/
theorem alPrecondOp_def (Φ : Matrix U U R) (Ψ₁ : Matrix U P R) (Ψ₂ : Matrix P U R)
    (W : Matrix P P R) (γ : R) :
    alPrecondOp Φ Ψ₁ Ψ₂ W γ = idealUpperPrecond (alAugBlock Φ Ψ₁ Ψ₂ W γ) Ψ₁ Ψ₂ 0 := rfl
end DecU
end WithU
end Defs

section RKWeightInv
variable {S P K : Type*} [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P] [Field K]
/-- Right-inverse identity `(rkWeightMatrix Δt A_RK W) * (Δt⁻¹ • (A_RK⁻¹ ⊗ₖ W⁻¹)) = 1`. -/
theorem rkWeightMatrix_mul_inv {Δt : K} (hΔt : Δt ≠ 0) {A_RK : Matrix S S K} (hA : IsUnit A_RK)
    {W : Matrix P P K} (hW : IsUnit W) :
    rkWeightMatrix Δt A_RK W * (Δt⁻¹ • (A_RK⁻¹ ⊗ₖ W⁻¹)) = 1 := by
  rw [rkWeightMatrix_eq_smul, smul_mul_smul_comm, mul_inv_cancel₀ hΔt, one_smul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ (A_RK.isUnit_iff_isUnit_det.mp hA),
    Matrix.mul_nonsing_inv _ (W.isUnit_iff_isUnit_det.mp hW), Matrix.one_kronecker_one]
/-- Nonsingularity of `rkWeightMatrix Δt A_RK W` for `Δt ≠ 0` and invertible `A_RK`, `W`. -/
theorem isUnit_rkWeightMatrix {Δt : K} (hΔt : Δt ≠ 0) {A_RK : Matrix S S K} (hA : IsUnit A_RK)
    {W : Matrix P P K} (hW : IsUnit W) : IsUnit (rkWeightMatrix Δt A_RK W) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (rkWeightMatrix_mul_inv hΔt hA hW))
/-- Explicit Kronecker inverse `(rkWeightMatrix Δt A_RK W)⁻¹ = Δt⁻¹ • (A_RK⁻¹ ⊗ₖ W⁻¹)`. -/
theorem rkWeightMatrix_inv {Δt : K} (hΔt : Δt ≠ 0) {A_RK : Matrix S S K} (hA : IsUnit A_RK)
    {W : Matrix P P K} (hW : IsUnit W) : (rkWeightMatrix Δt A_RK W)⁻¹ = Δt⁻¹ • (A_RK⁻¹ ⊗ₖ W⁻¹) :=
  Matrix.inv_eq_right_inv (rkWeightMatrix_mul_inv hΔt hA hW)
end RKWeightInv

section ALPrecondProperties
variable {U P R : Type*} [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P] [CommRing R]
variable {Φ : Matrix U U R} {Ψ₁ : Matrix U P R} {Ψ₂ : Matrix P U R} {W : Matrix P P R} {γ : R}
/-- `alPrecondOp` is a unit iff `alAugBlock` and `alSchurComplement` are units. -/
@[simp, grind =] theorem isUnit_alPrecondOp_iff :
    IsUnit (alPrecondOp Φ Ψ₁ Ψ₂ W γ) ↔
      IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W γ) ∧ IsUnit (alSchurComplement Φ Ψ₁ Ψ₂ W γ) := by
  rw [alPrecondOp_def, isUnit_idealUpperPrecond_iff, alSchurComplement_eq_schurComplement]
section Units
variable (hΦγ : IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W γ)) (hSγ : IsUnit (alSchurComplement Φ Ψ₁ Ψ₂ W γ))
include hΦγ hSγ
/-- Nonsingularity of `alPrecondOp`. -/
theorem isUnit_alPrecondOp : IsUnit (alPrecondOp Φ Ψ₁ Ψ₂ W γ) :=
  isUnit_alPrecondOp_iff.mpr ⟨hΦγ, hSγ⟩
/-- Nonsingularity of `alAugSystem` from invertibility of `alAugBlock` and `alSchurComplement`. -/
theorem isUnit_alAugSystem_of_isUnit_schur : IsUnit (alAugSystem Φ Ψ₁ Ψ₂ W γ) :=
  isUnit_genSaddleMatrix_of_isUnit_schur hΦγ
    (alSchurComplement_eq_schurComplement Φ Ψ₁ Ψ₂ W γ ▸ hSγ)
/-- Quadratic nilpotence `((alPrecondOp⁻¹ * alAugSystem - 1) ^ 2 = 0)`. -/
theorem alPrecondOp_inv_mul_alAugSystem_sub_one_sq :
    ((alPrecondOp Φ Ψ₁ Ψ₂ W γ)⁻¹ * alAugSystem Φ Ψ₁ Ψ₂ W γ - 1) ^ 2 = 0 :=
  idealUpperPrecond_inv_mul_genSaddleMatrix_sub_one_sq hΦγ
    (alSchurComplement_eq_schurComplement Φ Ψ₁ Ψ₂ W γ ▸ hSγ)
/-- Right-preconditioned nilpotence `(alAugSystem * alPrecondOp⁻¹ - 1) ^ 2 = 0`. -/
theorem alAugSystem_mul_alPrecondOp_inv_sub_one_sq :
    (alAugSystem Φ Ψ₁ Ψ₂ W γ * (alPrecondOp Φ Ψ₁ Ψ₂ W γ)⁻¹ - 1) ^ 2 = 0 :=
  genSaddleMatrix_mul_idealUpperPrecond_inv_sub_one_sq hΦγ
    (alSchurComplement_eq_schurComplement Φ Ψ₁ Ψ₂ W γ ▸ hSγ)
end Units
end ALPrecondProperties

section ALPrecondSpectrumGMRES
variable {U P K : Type*} [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P] [Field K]
variable {Φ : Matrix U U K} {Ψ₁ : Matrix U P K} {Ψ₂ : Matrix P U K} {W : Matrix P P K} {γ : K}
variable (hΦγ : IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W γ)) (hSγ : IsUnit (alSchurComplement Φ Ψ₁ Ψ₂ W γ))
include hΦγ hSγ
/-- Every element of `spectrum K ((alPrecondOp)⁻¹ * alAugSystem)` equals `1`. -/
theorem spectrum_alPrecondOp_inv_mul_eq_one {μ : K}
    (hμ : μ ∈ spectrum K ((alPrecondOp Φ Ψ₁ Ψ₂ W γ)⁻¹ * alAugSystem Φ Ψ₁ Ψ₂ W γ)) : μ = 1 :=
  unipotent_spectrum_eq_one (alPrecondOp_inv_mul_alAugSystem_sub_one_sq hΦγ hSγ) hμ
/-- Minimal polynomial degree bound `(minpoly K ((alPrecondOp)⁻¹ * alAugSystem)).natDegree ≤ 2`. -/
theorem minpoly_alPrecondOp_inv_mul_natDegree_le_two :
    (minpoly K ((alPrecondOp Φ Ψ₁ Ψ₂ W γ)⁻¹ * alAugSystem Φ Ψ₁ Ψ₂ W γ)).natDegree ≤ 2 :=
  Matrix.minpoly_natDegree_le_two_of_sub_one_sq_eq_zero
    (alPrecondOp_inv_mul_alAugSystem_sub_one_sq hΦγ hSγ)
end ALPrecondSpectrumGMRES

/-- Exact 2-step GMRES termination for `alAugSystem` left-preconditioned by `alPrecondOp`. -/
theorem gmres_alPrecondOp_two_steps {U P 𝕜 : Type*} [Fintype U] [DecidableEq U] [Fintype P]
    [DecidableEq P] [RCLike 𝕜] {Φ : Matrix U U 𝕜} {Ψ₁ : Matrix U P 𝕜} {Ψ₂ : Matrix P U 𝕜}
    {W : Matrix P P 𝕜} {γ : 𝕜} (hΦγ : IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W γ))
    (hSγ : IsUnit (alSchurComplement Φ Ψ₁ Ψ₂ W γ)) (b x₀ : EuclideanSpace 𝕜 (U ⊕ P)) :
    let P_al := alPrecondOp Φ Ψ₁ Ψ₂ W γ; let A_al := alAugSystem Φ Ψ₁ Ψ₂ W γ
    let M := P_al⁻¹ * A_al
    b - A_al.toEuclideanLin (M.gmresIterate (P_al⁻¹.toEuclideanLin b) x₀ 2) = 0 ∧
      M.gmresIterate (P_al⁻¹.toEuclideanLin b) x₀ 2 = A_al⁻¹.toEuclideanLin b :=
  precond_gmres_two_steps (isUnit_alPrecondOp hΦγ hSγ)
    (isUnit_alAugSystem_of_isUnit_schur hΦγ hSγ)
    (alPrecondOp_inv_mul_alAugSystem_sub_one_sq hΦγ hSγ) b x₀

end AugmentedSystem

/-! ### 3. Sharp SMW Schur Complement Inverse and Non-Invertibility Counterexample -/

section SharpSMW

section Identity
variable {U P R : Type*} [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P] [CommRing R]
variable {Φ : Matrix U U R} {Ψ₁ : Matrix U P R} {Ψ₂ : Matrix P U R} {W : Matrix P P R} {γ : R}
/-- Exact block identity `Φ * Φ_γ⁻¹ * Ψ₁ = Ψ₁ - γ • (Ψ₁ * W⁻¹ * S_γ)`. -/
theorem mul_alAugBlock_inv_mul_psi1 (hΦγ : IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W γ)) :
    Φ * (alAugBlock Φ Ψ₁ Ψ₂ W γ)⁻¹ * Ψ₁ =
      Ψ₁ - γ • (Ψ₁ * W⁻¹ * alSchurComplement Φ Ψ₁ Ψ₂ W γ) := by
  have hmul : alAugBlock Φ Ψ₁ Ψ₂ W γ * (alAugBlock Φ Ψ₁ Ψ₂ W γ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((alAugBlock Φ Ψ₁ Ψ₂ W γ).isUnit_iff_isUnit_det.mp hΦγ)
  refine eq_sub_of_add_eq ?_
  have hadd : Φ * (alAugBlock Φ Ψ₁ Ψ₂ W γ)⁻¹ * Ψ₁ + γ • (Ψ₁ * W⁻¹ * alSchurComplement Φ Ψ₁ Ψ₂ W γ) =
      alAugBlock Φ Ψ₁ Ψ₂ W γ * (alAugBlock Φ Ψ₁ Ψ₂ W γ)⁻¹ * Ψ₁ := by
    rw [alSchurComplement_def, alAugBlock_def, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  rw [hadd, hmul, Matrix.one_mul]
section SMWHyps
variable (hΦ : IsUnit Φ) (hΦγ : IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W γ)) (hS : IsUnit (Ψ₂ * Φ⁻¹ * Ψ₁))
include hΦ hΦγ hS
/-- Left-inverse relation `(γ • W⁻¹ + (Ψ₂ * Φ⁻¹ * Ψ₁)⁻¹) * alSchurComplement = 1` assuming only
invertibility of `Φ`, `alAugBlock Φ Ψ₁ Ψ₂ W γ`, and `Ψ₂ * Φ⁻¹ * Ψ₁`. -/
theorem smul_inv_add_inv_mul_alSchurComplement :
    (γ • W⁻¹ + (Ψ₂ * Φ⁻¹ * Ψ₁)⁻¹) * alSchurComplement Φ Ψ₁ Ψ₂ W γ = 1 := by
  let S := Ψ₂ * Φ⁻¹ * Ψ₁; let Sγ := alSchurComplement Φ Ψ₁ Ψ₂ W γ
  have hΦinv : Φ⁻¹ * Φ = 1 := Matrix.nonsing_inv_mul Φ (Φ.isUnit_iff_isUnit_det.mp hΦ)
  have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS)
  have hmid : Sγ = S - γ • (S * W⁻¹ * Sγ) := by
    have h := congr_arg (Ψ₂ * Φ⁻¹ * ·) (mul_alAugBlock_inv_mul_psi1 hΦγ)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Ψ₂ Φ⁻¹ Φ, hΦinv,
      Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul] at h
    simpa only [S, Sγ, alSchurComplement_def, Matrix.mul_assoc] using h
  have hS_inv : S⁻¹ * Sγ = 1 - γ • (W⁻¹ * Sγ) := by
    have h := congr_arg (S⁻¹ * ·) hmid
    rwa [Matrix.mul_sub, Matrix.mul_smul, hSinv, ← Matrix.mul_assoc S⁻¹ (S * W⁻¹) Sγ,
      ← Matrix.mul_assoc S⁻¹ S W⁻¹, hSinv, Matrix.one_mul] at h
  rw [Matrix.add_mul, Matrix.smul_mul, hS_inv, add_sub_cancel]
/-- Invertibility of `alSchurComplement` from invertibility of `Φ`, `alAugBlock`, and
`Ψ₂ * Φ⁻¹ * Ψ₁` (without assuming `IsUnit (Ψ₁ * W⁻¹ * Ψ₂)`). -/
theorem isUnit_alSchurComplement_of_isUnit : IsUnit (alSchurComplement Φ Ψ₁ Ψ₂ W γ) :=
  ((alSchurComplement Φ Ψ₁ Ψ₂ W γ).isUnit_iff_isUnit_det).mpr
    (Matrix.isUnit_det_of_left_inverse (smul_inv_add_inv_mul_alSchurComplement hΦ hΦγ hS))
/-- Sharp SMW Schur complement inverse formula
`(alSchurComplement Φ Ψ₁ Ψ₂ W γ)⁻¹ = γ • W⁻¹ + (Ψ₂ * Φ⁻¹ * Ψ₁)⁻¹` assuming ONLY `IsUnit Φ`,
`IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W γ)`, and `IsUnit (Ψ₂ * Φ⁻¹ * Ψ₁)`. -/
theorem alSchurComplement_inv_eq :
    (alSchurComplement Φ Ψ₁ Ψ₂ W γ)⁻¹ = γ • W⁻¹ + (Ψ₂ * Φ⁻¹ * Ψ₁)⁻¹ :=
  Matrix.inv_eq_left_inv (smul_inv_add_inv_mul_alSchurComplement hΦ hΦγ hS)
end SMWHyps
end Identity

section Counterexample
private lemma not_isUnit_mul_of_card_lt {I J K : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [Field K] (hcard : Fintype.card J < Fintype.card I)
    (M₁ : Matrix I J K) (M₂ : Matrix J I K) : ¬ IsUnit (M₁ * M₂) := by
  intro hu
  have hinj : Function.Injective M₂.mulVecLin := by
    intro x₁ x₂ hx; change M₂ *ᵥ x₁ = M₂ *ᵥ x₂ at hx
    have hmul : (M₁ * M₂).mulVecLin x₁ = (M₁ * M₂).mulVecLin x₂ := by
      change (M₁ * M₂) *ᵥ x₁ = (M₁ * M₂) *ᵥ x₂
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx]
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hu) hmul
  have hle : Module.finrank K (I → K) ≤ Module.finrank K (J → K) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi] at hle; omega
/-- Whenever `Fintype.card P < Fintype.card U` and `0 < s`, `Ψ₁ * W⁻¹ * Ψ₂` is singular. -/
theorem not_isUnit_psi1_mul_inv_mul_psi2_of_card_lt {s : ℕ} {U P K : Type*}
    [Fintype U] [Fintype P] [DecidableEq U] [DecidableEq P] [Field K]
    (hs : 0 < s) (hcard : Fintype.card P < Fintype.card U)
    (Ψ₁ : Matrix (Fin s × U) (Fin s × P) K) (Ψ₂ : Matrix (Fin s × P) (Fin s × U) K)
    (W : Matrix (Fin s × P) (Fin s × P) K) : ¬ IsUnit (Ψ₁ * W⁻¹ * Ψ₂) :=
  not_isUnit_mul_of_card_lt
    (by simpa [Fintype.card_prod] using Nat.mul_lt_mul_of_pos_left hcard hs) (Ψ₁ * W⁻¹) Ψ₂
/-- Concrete `s = 1`, `U = Fin 2`, `P = Fin 1` counterexample to the paper's invertibility
assumption on `Ψ₁ * W⁻¹ * Ψ₂` (lines 385--388), where `S_γ⁻¹ = γ • W⁻¹ + (Ψ₂ * Φ⁻¹ * Ψ₁)⁻¹`
nevertheless holds. -/
theorem exists_singular_psi1_mul_inv_mul_psi2_smw_witness :
    ∃ (Φ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ)
      (Ψ₁ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℝ)
      (Ψ₂ : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 2) ℝ)
      (W : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) (γ : ℝ),
      ¬ IsUnit (Ψ₁ * W⁻¹ * Ψ₂) ∧ IsUnit Φ ∧ IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W γ) ∧
        IsUnit (Ψ₂ * Φ⁻¹ * Ψ₁) ∧ IsUnit W ∧ IsUnit (alSchurComplement Φ Ψ₁ Ψ₂ W γ) ∧
        (alSchurComplement Φ Ψ₁ Ψ₂ W γ)⁻¹ = γ • W⁻¹ + (Ψ₂ * Φ⁻¹ * Ψ₁)⁻¹ := by
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  let Φ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ := 1
  let Ψ₁ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 1) ℝ := (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ Bᵀ
  let Ψ₂ : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 2) ℝ := (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ B
  let W : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
  have hsing : ¬ IsUnit (Ψ₁ * W⁻¹ * Ψ₂) :=
    not_isUnit_psi1_mul_inv_mul_psi2_of_card_lt (s := 1) (U := Fin 2) (P := Fin 1)
      Nat.one_pos (by norm_num) Ψ₁ Ψ₂ W
  have hΦγ_inv : alAugBlock Φ Ψ₁ Ψ₂ W 1 * Matrix.diagonal (fun iu ↦
      if iu.2 = 0 then (2⁻¹ : ℝ) else 1) = 1 := by
    ext ⟨i, u⟩ ⟨j, v⟩
    fin_cases i; fin_cases j; fin_cases u <;> fin_cases v <;>
      simp [alAugBlock_def, Φ, Ψ₁, Ψ₂, W, B, Matrix.mul_apply, Fintype.sum_prod_type]; norm_num
  have hΦγ : IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W 1) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hΦγ_inv)
  have hS_eq : Ψ₂ * Φ⁻¹ * Ψ₁ = 1 := by
    ext ⟨i, p⟩ ⟨j, q⟩; fin_cases i; fin_cases j; fin_cases p; fin_cases q
    simp [Φ, Ψ₁, Ψ₂, B, Matrix.mul_apply, Fintype.sum_prod_type]
  have hS : IsUnit (Ψ₂ * Φ⁻¹ * Ψ₁) := by rw [hS_eq]; exact isUnit_one
  exact ⟨Φ, Ψ₁, Ψ₂, W, 1, hsing, isUnit_one, hΦγ, hS, isUnit_one,
    isUnit_alSchurComplement_of_isUnit isUnit_one hΦγ hS,
    alSchurComplement_inv_eq isUnit_one hΦγ hS⟩
end Counterexample

end SharpSMW

/-! ### 4. Schur Complement Factorization and Heuristic Approximation -/

section SchurApproximation

section Defs
variable {S U P R : Type*} [DecidableEq S] [CommRing R]
/-- Inner Schur complement `S_int := (I_s ⊗ₖ B) * Φ⁻¹ * (I_s ⊗ₖ Bᵀ)`. -/
noncomputable def innerSchurComplement [Fintype S] [Fintype U] [DecidableEq U]
    (Φ : Matrix (S × U) (S × U) R) (B : Matrix P U R) : Matrix (S × P) (S × P) R :=
  ((1 : Matrix S S R) ⊗ₖ B) * Φ⁻¹ * ((1 : Matrix S S R) ⊗ₖ Bᵀ)
/-- Definitional unfolding of `innerSchurComplement`. -/
theorem innerSchurComplement_def [Fintype S] [Fintype U] [DecidableEq U]
    (Φ : Matrix (S × U) (S × U) R) (B : Matrix P U R) :
    innerSchurComplement Φ B = ((1 : Matrix S S R) ⊗ₖ B) * Φ⁻¹ * ((1 : Matrix S S R) ⊗ₖ Bᵀ) := rfl
/-- Heuristic approximation `S̃_int⁻¹ := I_s ⊗ₖ K_p⁻¹ + (ν * Δt) • A_RK ⊗ₖ M_p⁻¹`. -/
noncomputable def approxInnerSchurInv [Fintype P] [DecidableEq P] (A_RK : Matrix S S R)
    (K_p M_p : Matrix P P R) (ν Δt : R) : Matrix (S × P) (S × P) R :=
  (1 : Matrix S S R) ⊗ₖ K_p⁻¹ + ((ν * Δt) • A_RK) ⊗ₖ M_p⁻¹
/-- Definitional unfolding of `approxInnerSchurInv`. -/
theorem approxInnerSchurInv_def [Fintype P] [DecidableEq P] (A_RK : Matrix S S R)
    (K_p M_p : Matrix P P R) (ν Δt : R) :
    approxInnerSchurInv A_RK K_p M_p ν Δt =
      (1 : Matrix S S R) ⊗ₖ K_p⁻¹ + ((ν * Δt) • A_RK) ⊗ₖ M_p⁻¹ := rfl
/-- Scalar-pulled form of `approxInnerSchurInv`. -/
theorem approxInnerSchurInv_eq_add_smul [Fintype P] [DecidableEq P] (A_RK : Matrix S S R)
    (K_p M_p : Matrix P P R) (ν Δt : R) :
    approxInnerSchurInv A_RK K_p M_p ν Δt =
      (1 : Matrix S S R) ⊗ₖ K_p⁻¹ + (ν * Δt) • (A_RK ⊗ₖ M_p⁻¹) := by
  rw [approxInnerSchurInv_def, Matrix.smul_kronecker]
/-- Factorization `Ψ₂ * Φ⁻¹ * Ψ₁ = Δt ^ 2 • ((A_RK ⊗ₖ I_p) * S_int * (A_RK ⊗ₖ I_p))` for
`Ψ₁ = Δt • (A_RK ⊗ₖ Bᵀ)` and `Ψ₂ = Δt • (A_RK ⊗ₖ B)`. -/
theorem psi2_inv_mul_psi1_eq [Fintype S] [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P]
    (Δt : R) (A_RK : Matrix S S R) (Φ : Matrix (S × U) (S × U) R) (B : Matrix P U R) :
    (Δt • (A_RK ⊗ₖ B)) * Φ⁻¹ * (Δt • (A_RK ⊗ₖ Bᵀ)) =
      (Δt ^ 2) • ((A_RK ⊗ₖ (1 : Matrix P P R)) * innerSchurComplement Φ B *
        (A_RK ⊗ₖ (1 : Matrix P P R))) := by
  have hleft : A_RK ⊗ₖ B = (A_RK ⊗ₖ (1 : Matrix P P R)) * ((1 : Matrix S S R) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hright : A_RK ⊗ₖ Bᵀ = ((1 : Matrix S S R) ⊗ₖ Bᵀ) * (A_RK ⊗ₖ (1 : Matrix P P R)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq, hleft, hright,
    innerSchurComplement_def]; simp only [Matrix.mul_assoc]
end Defs

section InverseAndApprox
variable {S U P K : Type*} [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
  [Fintype P] [DecidableEq P] [Field K]
/-- Approximate augmented Schur complement inverse
`S̃_γ⁻¹ := γ • W_RK⁻¹ + Δt⁻¹ ^ 2 • ((A_RK⁻¹ ⊗ₖ I_p) * S̃_int⁻¹ * (A_RK⁻¹ ⊗ₖ I_p))`. -/
noncomputable def approxALSchurInv (A_RK : Matrix S S K) (W K_p M_p : Matrix P P K)
    (γ ν Δt : K) : Matrix (S × P) (S × P) K :=
  γ • (rkWeightMatrix Δt A_RK W)⁻¹ +
    (Δt⁻¹ ^ 2) • ((A_RK⁻¹ ⊗ₖ (1 : Matrix P P K)) * approxInnerSchurInv A_RK K_p M_p ν Δt *
      (A_RK⁻¹ ⊗ₖ (1 : Matrix P P K)))
/-- Definitional unfolding of `approxALSchurInv`. -/
theorem approxALSchurInv_def (A_RK : Matrix S S K) (W K_p M_p : Matrix P P K) (γ ν Δt : K) :
    approxALSchurInv A_RK W K_p M_p γ ν Δt =
      γ • (rkWeightMatrix Δt A_RK W)⁻¹ +
        (Δt⁻¹ ^ 2) • ((A_RK⁻¹ ⊗ₖ (1 : Matrix P P K)) * approxInnerSchurInv A_RK K_p M_p ν Δt *
          (A_RK⁻¹ ⊗ₖ (1 : Matrix P P K))) := rfl
section UnitStepAndA
variable {Δt : K} (hΔt : Δt ≠ 0) {A_RK : Matrix S S K} (hA : IsUnit A_RK)
include hΔt hA
private lemma psi2_inv_mul_psi1_mul_inv {Φ : Matrix (S × U) (S × U) K} {B : Matrix P U K}
    (hSint : IsUnit (innerSchurComplement Φ B)) :
    ((Δt • (A_RK ⊗ₖ B)) * Φ⁻¹ * (Δt • (A_RK ⊗ₖ Bᵀ))) *
      ((Δt⁻¹ ^ 2) • ((A_RK⁻¹ ⊗ₖ (1 : Matrix P P K)) * (innerSchurComplement Φ B)⁻¹ *
        (A_RK⁻¹ ⊗ₖ (1 : Matrix P P K)))) = 1 := by
  have hAdet := A_RK.isUnit_iff_isUnit_det.mp hA
  have hSdet := (innerSchurComplement Φ B).isUnit_iff_isUnit_det.mp hSint
  have hAK : (A_RK ⊗ₖ (1 : Matrix P P K)) * (A_RK⁻¹ ⊗ₖ (1 : Matrix P P K)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv A_RK hAdet, Matrix.one_mul,
      Matrix.one_kronecker_one]
  rw [psi2_inv_mul_psi1_eq, smul_mul_smul_comm, ← mul_pow, mul_inv_cancel₀ hΔt, one_pow, one_smul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (A_RK ⊗ₖ (1 : Matrix P P K)) (A_RK⁻¹ ⊗ₖ 1), hAK, Matrix.one_mul,
    ← Matrix.mul_assoc (innerSchurComplement Φ B), Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mul,
    hAK]
/-- Nonsingularity of `Ψ₂ * Φ⁻¹ * Ψ₁` for `Δt ≠ 0`, unit `A_RK`, and unit `S_int`. -/
theorem isUnit_psi2_inv_mul_psi1 {Φ : Matrix (S × U) (S × U) K} {B : Matrix P U K}
    (hSint : IsUnit (innerSchurComplement Φ B)) :
    IsUnit ((Δt • (A_RK ⊗ₖ B)) * Φ⁻¹ * (Δt • (A_RK ⊗ₖ Bᵀ))) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (psi2_inv_mul_psi1_mul_inv hΔt hA hSint))
/-- Exact inverse `(Ψ₂ * Φ⁻¹ * Ψ₁)⁻¹ = Δt⁻¹ ^ 2 • ((A_RK⁻¹ ⊗ₖ I_p) * S_int⁻¹ * (A_RK⁻¹ ⊗ₖ I_p))`. -/
theorem psi2_inv_mul_psi1_inv_eq (Φ : Matrix (S × U) (S × U) K) (B : Matrix P U K)
    (hSint : IsUnit (innerSchurComplement Φ B)) :
    ((Δt • (A_RK ⊗ₖ B)) * Φ⁻¹ * (Δt • (A_RK ⊗ₖ Bᵀ)))⁻¹ =
      (Δt⁻¹ ^ 2) • ((A_RK⁻¹ ⊗ₖ (1 : Matrix P P K)) * (innerSchurComplement Φ B)⁻¹ *
        (A_RK⁻¹ ⊗ₖ (1 : Matrix P P K))) :=
  Matrix.inv_eq_right_inv (psi2_inv_mul_psi1_mul_inv hΔt hA hSint)
/-- Expanded Kronecker form of `approxALSchurInv` when `Δt ≠ 0` and `A_RK`, `W` are invertible. -/
theorem approxALSchurInv_eq {W : Matrix P P K} (hW : IsUnit W) (K_p M_p : Matrix P P K) (γ ν : K) :
    approxALSchurInv A_RK W K_p M_p γ ν Δt = (γ * Δt⁻¹) • (A_RK⁻¹ ⊗ₖ W⁻¹) +
      (Δt⁻¹ ^ 2) • ((A_RK⁻¹ ^ 2) ⊗ₖ K_p⁻¹) + (ν * Δt⁻¹) • (A_RK⁻¹ ⊗ₖ M_p⁻¹) := by
  have hAdet := A_RK.isUnit_iff_isUnit_det.mp hA
  have h1 : (A_RK⁻¹ ⊗ₖ (1 : Matrix P P K)) * ((1 : Matrix S S K) ⊗ₖ K_p⁻¹) *
      (A_RK⁻¹ ⊗ₖ (1 : Matrix P P K)) = (A_RK⁻¹ ^ 2) ⊗ₖ K_p⁻¹ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, sq]
  have h2 : (A_RK⁻¹ ⊗ₖ (1 : Matrix P P K)) * (A_RK ⊗ₖ M_p⁻¹) *
      (A_RK⁻¹ ⊗ₖ (1 : Matrix P P K)) = A_RK⁻¹ ⊗ₖ M_p⁻¹ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul A_RK hAdet, Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [approxALSchurInv_def, rkWeightMatrix_inv hΔt hA hW, smul_smul,
    approxInnerSchurInv_eq_add_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, h1, h2, smul_add, smul_smul,
    show Δt⁻¹ ^ 2 * (ν * Δt) = ν * Δt⁻¹ by field_simp [hΔt], add_assoc]
/-- Whenever `approxInnerSchurInv = (innerSchurComplement Φ B)⁻¹`, `approxALSchurInv` equals
`(alSchurComplement ...)⁻¹`. -/
theorem approxALSchurInv_eq_alSchurComplement_inv_of_eq {Φ : Matrix (S × U) (S × U) K}
    {B : Matrix P U K} {W K_p M_p : Matrix P P K} (γ ν : K) (hΦ : IsUnit Φ)
    (hΦγ : IsUnit (alAugBlock Φ (Δt • (A_RK ⊗ₖ Bᵀ)) (Δt • (A_RK ⊗ₖ B))
      (rkWeightMatrix Δt A_RK W) γ))
    (hSint : IsUnit (innerSchurComplement Φ B))
    (happrox : approxInnerSchurInv A_RK K_p M_p ν Δt = (innerSchurComplement Φ B)⁻¹) :
    approxALSchurInv A_RK W K_p M_p γ ν Δt = (alSchurComplement Φ (Δt • (A_RK ⊗ₖ Bᵀ))
      (Δt • (A_RK ⊗ₖ B)) (rkWeightMatrix Δt A_RK W) γ)⁻¹ := by
  have hS := isUnit_psi2_inv_mul_psi1 hΔt hA hSint
  rw [alSchurComplement_inv_eq hΦ hΦγ hS, psi2_inv_mul_psi1_inv_eq hΔt hA Φ B hSint,
    approxALSchurInv_def, happrox]
end UnitStepAndA
end InverseAndApprox

end SchurApproximation

/-! ### 5. Grad-Div Equivalence, Layer Bridges, and Non-Vacuity Witness -/

section GradDivAndBridges

section GradDiv
variable {S U P R : Type*} [CommRing R]
/-- Grad-div stabilized augmented saddle-point system `[[Φ + γ • (A_RK ⊗ₖ R_gd), Ψ₁], [Ψ₂, 0]]`. -/
def gradDivAugSystem (Φ : Matrix (S × U) (S × U) R) (Ψ₁ : Matrix (S × U) (S × P) R)
    (Ψ₂ : Matrix (S × P) (S × U) R) (A_RK : Matrix S S R) (R_gd : Matrix U U R)
    (γ : R) : Matrix ((S × U) ⊕ (S × P)) ((S × U) ⊕ (S × P)) R :=
  genSaddleMatrix (Φ + γ • (A_RK ⊗ₖ R_gd)) Ψ₁ Ψ₂ 0
/-- Definitional unfolding of `gradDivAugSystem`. -/
theorem gradDivAugSystem_def (Φ : Matrix (S × U) (S × U) R) (Ψ₁ : Matrix (S × U) (S × P) R)
    (Ψ₂ : Matrix (S × P) (S × U) R) (A_RK : Matrix S S R) (R_gd : Matrix U U R) (γ : R) :
    gradDivAugSystem Φ Ψ₁ Ψ₂ A_RK R_gd γ =
      genSaddleMatrix (Φ + γ • (A_RK ⊗ₖ R_gd)) Ψ₁ Ψ₂ 0 := rfl
/-- Exact algebraic equivalence between `alAugSystem` and `gradDivAugSystem`. -/
theorem alAugSystem_eq_gradDiv [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P]
    {Φ : Matrix (S × U) (S × U) R} {Ψ₁ : Matrix (S × U) (S × P) R}
    {Ψ₂ : Matrix (S × P) (S × U) R} {W : Matrix (S × P) (S × P) R}
    {A_RK : Matrix S S R} {R_gd : Matrix U U R} (γ : R) (h : Ψ₁ * W⁻¹ * Ψ₂ = A_RK ⊗ₖ R_gd) :
    alAugSystem Φ Ψ₁ Ψ₂ W γ = gradDivAugSystem Φ Ψ₁ Ψ₂ A_RK R_gd γ := by
  rw [alAugSystem_def, gradDivAugSystem_def, alAugBlock_def, h]
section FieldGradDiv
variable {K : Type*} [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P] [Field K]
/-- Kronecker simplification `Ψ₁ * W_RK⁻¹ * Ψ₂ = A_RK ⊗ₖ (Δt • (Bᵀ * W⁻¹ * B))`. -/
theorem psi1_mul_rkWeight_inv_mul_psi2 {Δt : K} (hΔt : Δt ≠ 0) {A_RK : Matrix S S K}
    (hA : IsUnit A_RK) {W : Matrix P P K} (hW : IsUnit W) (B : Matrix P U K) :
    (Δt • (A_RK ⊗ₖ Bᵀ)) * (rkWeightMatrix Δt A_RK W)⁻¹ * (Δt • (A_RK ⊗ₖ B)) =
      A_RK ⊗ₖ (Δt • (Bᵀ * W⁻¹ * B)) := by
  have hAdet : IsUnit A_RK.det := A_RK.isUnit_iff_isUnit_det.mp hA
  rw [rkWeightMatrix_inv hΔt hA hW]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_inv_cancel_left₀ hΔt, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv A_RK hAdet, Matrix.one_mul, ← Matrix.kronecker_smul]
/-- Specialization of `alAugSystem_eq_gradDiv` to `W_RK` with `R_gd = Δt • (Bᵀ * W⁻¹ * B)`. -/
theorem alAugSystem_rk_eq_gradDiv {Δt : K} (hΔt : Δt ≠ 0) {A_RK : Matrix S S K} (hA : IsUnit A_RK)
    {W : Matrix P P K} (hW : IsUnit W) (Φ : Matrix (S × U) (S × U) K) (B : Matrix P U K)
    (γ : K) :
    alAugSystem Φ (Δt • (A_RK ⊗ₖ Bᵀ)) (Δt • (A_RK ⊗ₖ B)) (rkWeightMatrix Δt A_RK W) γ =
      gradDivAugSystem Φ (Δt • (A_RK ⊗ₖ Bᵀ)) (Δt • (A_RK ⊗ₖ B))
        A_RK (Δt • (Bᵀ * W⁻¹ * B)) γ :=
  alAugSystem_eq_gradDiv γ (psi1_mul_rkWeight_inv_mul_psi2 hΔt hA hW B)
end FieldGradDiv
end GradDiv

section ALMatrixBridge
variable {U P : Type*} [Fintype P] [DecidableEq P]
private lemma one_kronecker_inv_eq (W : Matrix P P ℝ) :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ W)⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ W⁻¹ := by
  by_cases hW : IsUnit W
  · have h1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) := isUnit_one
    simpa [rkWeightMatrix_def] using rkWeightMatrix_inv (one_ne_zero (α := ℝ)) h1 hW
  · have hWdet : ¬ IsUnit W.det := fun hd ↦ hW ((W.isUnit_iff_isUnit_det).mpr hd)
    have hnot : ¬ IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ W).det := by
      rw [Matrix.det_kronecker, Matrix.det_one (n := Fin 1), one_pow, one_mul, Fintype.card_fin,
        pow_one]; exact hWdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot, Matrix.nonsing_inv_apply_not_isUnit _ hWdet,
      Matrix.kronecker_zero]
/-- Direct bridge from `alAugBlock` to `Matrix.alAugMatrix`. -/
theorem alAugBlock_eq_alAugMatrix (Ahat : Matrix U U ℝ) (B : Matrix P U ℝ)
    (W : Matrix P P ℝ) (γ : ℝ) : alAugBlock Ahat Bᵀ B W γ = Matrix.alAugMatrix Ahat B W γ := by
  rw [alAugBlock_def, Matrix.alAugMatrix_def]
/-- Direct bridge from `alAugSystem` to `Matrix.alSaddleMatrix`. -/
theorem alAugSystem_eq_alSaddleMatrix (Ahat : Matrix U U ℝ) (B : Matrix P U ℝ)
    (W : Matrix P P ℝ) (γ : ℝ) : alAugSystem Ahat Bᵀ B W γ = Matrix.alSaddleMatrix Ahat B W γ := by
  ext (i | j) (k | l) <;> simp [alAugSystem_eq_fromBlocks, alAugBlock_eq_alAugMatrix]
/-- Direct bridge from `Matrix.alPrecond` to `approxUpperPrecond`. -/
theorem alPrecond_eq_approxUpperPrecond (Ahat : Matrix U U ℝ) (B : Matrix P U ℝ)
    (W : Matrix P P ℝ) (γ : ℝ) :
    Matrix.alPrecond Ahat B W γ =
      approxUpperPrecond (Matrix.alAugMatrix Ahat B W γ) Bᵀ ((1 / γ) • W) := by
  rw [Matrix.alPrecond_def, approxUpperPrecond_def, neg_smul]
/-- Reindexing `1`-stage `alAugBlock` along `Equiv.uniqueProd U (Fin 1)` gives `alAugMatrix`. -/
theorem reindex_alAugBlock_one_stage_eq_alAugMatrix (Φ : Matrix (Fin 1 × U) (Fin 1 × U) ℝ)
    (B : Matrix P U ℝ) (W : Matrix P P ℝ) (γ : ℝ) :
    (alAugBlock Φ ((1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ Bᵀ))
        ((1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ B))
        (rkWeightMatrix 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) W) γ).reindex
        (Equiv.uniqueProd U (Fin 1)) (Equiv.uniqueProd U (Fin 1)) =
      Matrix.alAugMatrix
        (Φ.reindex (Equiv.uniqueProd U (Fin 1)) (Equiv.uniqueProd U (Fin 1))) B W γ := by
  ext u v; simp [alAugBlock_def, rkWeightMatrix_def, one_kronecker_inv_eq, Matrix.mul_apply,
    Fintype.sum_prod_type]
/-- Reindexing `1`-stage `alAugSystem` yields `Matrix.alSaddleMatrix`. -/
theorem reindex_alAugSystem_one_stage_eq_alSaddleMatrix (Φ : Matrix (Fin 1 × U) (Fin 1 × U) ℝ)
    (B : Matrix P U ℝ) (W : Matrix P P ℝ) (γ : ℝ) :
    let eU := Equiv.uniqueProd U (Fin 1); let eP := Equiv.uniqueProd P (Fin 1)
    (alAugSystem Φ ((1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ Bᵀ))
        ((1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ B))
        (rkWeightMatrix 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) W) γ).reindex
        (eU.sumCongr eP) (eU.sumCongr eP) =
      Matrix.alSaddleMatrix (Φ.reindex eU eU) B W γ := by
  ext (u | p) (v | q)
  · simpa [alAugSystem_eq_fromBlocks] using
      congrFun (congrFun (reindex_alAugBlock_one_stage_eq_alAugMatrix Φ B W γ) u) v
  all_goals simp [alAugSystem_eq_fromBlocks]
/-- Reindexing `1`-stage `approxUpperPrecond` with `(γ • W_RK⁻¹)⁻¹` yields `Matrix.alPrecond`. -/
theorem reindex_approxUpperPrecond_one_stage_eq_alPrecond
    (Φ : Matrix (Fin 1 × U) (Fin 1 × U) ℝ) (B : Matrix P U ℝ) {W : Matrix P P ℝ}
    (hW : IsUnit W) {γ : ℝ} (hγ : γ ≠ 0) :
    let eU := Equiv.uniqueProd U (Fin 1); let eP := Equiv.uniqueProd P (Fin 1)
    let Ψ₁ := (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ Bᵀ)
    let Ψ₂ := (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ B)
    let W_RK := rkWeightMatrix 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) W
    (approxUpperPrecond (alAugBlock Φ Ψ₁ Ψ₂ W_RK γ) Ψ₁ (γ • W_RK⁻¹)⁻¹).reindex
        (eU.sumCongr eP) (eU.sumCongr eP) =
      Matrix.alPrecond (Φ.reindex eU eU) B W γ := by
  intro eU eP Ψ₁ Ψ₂ W_RK
  have hWdet : IsUnit W.det := W.isUnit_iff_isUnit_det.mp hW
  have hW_inv : (γ • W_RK⁻¹)⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ ((1 / γ) • W) := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) := isUnit_one
    have hW_rk_inv : W_RK⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ W⁻¹ := by
      simpa [W_RK] using rkWeightMatrix_inv (one_ne_zero (α := ℝ)) h1 hW
    rw [hW_rk_inv, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul (1 : Matrix (Fin 1) (Fin 1) ℝ), Matrix.mul_smul, Matrix.kronecker_smul,
      smul_smul, mul_one_div_cancel hγ, one_smul, Matrix.nonsing_inv_mul W hWdet,
      Matrix.one_kronecker_one]
  ext (u | p) (v | q)
  · simpa [approxUpperPrecond_def, Ψ₁, Ψ₂, W_RK, eU, Equiv.uniqueProd_symm_apply] using
      congrFun (congrFun (reindex_alAugBlock_one_stage_eq_alAugMatrix Φ B W γ) u) v
  · simp [approxUpperPrecond_def, Ψ₁, eU, eP, Equiv.uniqueProd_symm_apply]
  · simp [approxUpperPrecond_def]
  · simp [approxUpperPrecond_def, hW_inv, eP, Equiv.uniqueProd_symm_apply]
/-- Invertibility of `1`-stage `alAugBlock` and `alAugSystem` from `PosSemidef` and `PosDef`. -/
theorem isUnit_one_stage_alAugSystem_of_posSemidef [Fintype U] [DecidableEq U]
    {Φ : Matrix (Fin 1 × U) (Fin 1 × U) ℝ} {B : Matrix P U ℝ} {W : Matrix P P ℝ} {γ : ℝ}
    (hB : B.HasFullRowRank)
    (hΦ : (Φ.reindex (Equiv.uniqueProd U (Fin 1)) (Equiv.uniqueProd U (Fin 1))).PosSemidef)
    (hker : ∀ x : U → ℝ,
      (Φ.reindex (Equiv.uniqueProd U (Fin 1)) (Equiv.uniqueProd U (Fin 1))) *ᵥ x = 0 →
        B *ᵥ x = 0 → x = 0)
    (hW : W.PosDef) (hγ : 0 < γ) :
    let Ψ₁ := (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ Bᵀ)
    let Ψ₂ := (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ B)
    let W_RK := rkWeightMatrix 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) W
    IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W_RK γ) ∧ IsUnit (alAugSystem Φ Ψ₁ Ψ₂ W_RK γ) := by
  intro Ψ₁ Ψ₂ W_RK; let eU := Equiv.uniqueProd U (Fin 1); let eP := Equiv.uniqueProd P (Fin 1)
  have hpd := Matrix.posDef_alAugMatrix hΦ hker hW hγ
  have hsad := Matrix.isUnit_alSaddleMatrix hB hΦ hker hW hγ
  rw [← reindex_alAugBlock_one_stage_eq_alAugMatrix] at hpd
  rw [← reindex_alAugSystem_one_stage_eq_alSaddleMatrix] at hsad
  exact ⟨(Matrix.isUnit_submatrix_equiv eU.symm eU.symm).mp hpd.isUnit,
    (Matrix.isUnit_submatrix_equiv (eU.sumCongr eP).symm (eU.sumCongr eP).symm).mp hsad⟩
end ALMatrixBridge

section BlockFGSBridge
variable {s : ℕ} {U P R : Type*} [Fintype P] [DecidableEq P] [CommRing R]
/-- Block forward Gauss--Seidel approximation (line 383) of `alAugBlock` over the `s` stages. -/
noncomputable def alBlockFGS (Φ : Matrix (Fin s × U) (Fin s × U) R)
    (Ψ₁ : Matrix (Fin s × U) (Fin s × P) R) (Ψ₂ : Matrix (Fin s × P) (Fin s × U) R)
    (W : Matrix (Fin s × P) (Fin s × P) R) (γ : R) : Matrix (Fin s × U) (Fin s × U) R :=
  (Matrix.blockFGSPrecond ((alAugBlock Φ Ψ₁ Ψ₂ W γ).reindex
    (Equiv.sigmaEquivProd (Fin s) U).symm (Equiv.sigmaEquivProd (Fin s) U).symm)).reindex
    (Equiv.sigmaEquivProd (Fin s) U) (Equiv.sigmaEquivProd (Fin s) U)
/-- Definitional unfolding of `alBlockFGS`. -/
theorem alBlockFGS_def (Φ : Matrix (Fin s × U) (Fin s × U) R)
    (Ψ₁ : Matrix (Fin s × U) (Fin s × P) R) (Ψ₂ : Matrix (Fin s × P) (Fin s × U) R)
    (W : Matrix (Fin s × P) (Fin s × P) R) (γ : R) :
    alBlockFGS Φ Ψ₁ Ψ₂ W γ = (Matrix.blockFGSPrecond ((alAugBlock Φ Ψ₁ Ψ₂ W γ).reindex
      (Equiv.sigmaEquivProd (Fin s) U).symm (Equiv.sigmaEquivProd (Fin s) U).symm)).reindex
      (Equiv.sigmaEquivProd (Fin s) U) (Equiv.sigmaEquivProd (Fin s) U) := rfl
section FGSTheorems
variable {Φ : Matrix (Fin s × U) (Fin s × U) R} {Ψ₁ : Matrix (Fin s × U) (Fin s × P) R}
  {Ψ₂ : Matrix (Fin s × P) (Fin s × U) R} {W : Matrix (Fin s × P) (Fin s × P) R} {γ : R}
/-- `alBlockFGS` is invertible iff every diagonal stage block `(alAugBlock ...)_{i,i}` is. -/
theorem isUnit_alBlockFGS_iff [Fintype U] [DecidableEq U] :
    IsUnit (alBlockFGS Φ Ψ₁ Ψ₂ W γ) ↔ ∀ i : Fin s,
      IsUnit ((alAugBlock Φ Ψ₁ Ψ₂ W γ).submatrix (fun u ↦ (i, u)) (fun v ↦ (i, v))) := by
  rw [alBlockFGS_def, Matrix.reindex_apply,
    Matrix.isUnit_submatrix_equiv (Equiv.sigmaEquivProd (Fin s) U).symm,
    Matrix.isUnit_blockFGSPrecond_iff]
  exact forall_congr' fun _ ↦ Iff.rfl
/-- Nonsingular block Gauss--Seidel splitting for the stage-partitioned `(1, 1)` block. -/
theorem isMatrixSplitting_alBlockFGS [Fintype U] [DecidableEq U]
    (hdiag : ∀ i : Fin s,
      IsUnit ((alAugBlock Φ Ψ₁ Ψ₂ W γ).submatrix (fun u ↦ (i, u)) (fun v ↦ (i, v)))) :
    let M := (alAugBlock Φ Ψ₁ Ψ₂ W γ).reindex
      (Equiv.sigmaEquivProd (Fin s) U).symm (Equiv.sigmaEquivProd (Fin s) U).symm
    M.IsMatrixSplitting M.blockFGSPrecond M.blockStrictUpperNegPart :=
  Matrix.isMatrixSplitting_blockFGS fun i ↦ by rw [Matrix.blockDiagExtract_def]; exact hdiag i
/-- For block lower-triangular `alAugBlock`, `alBlockFGS` equals `alAugBlock`. -/
theorem alBlockFGS_eq_alAugBlock_of_lowerTriangular
    (hlow : ∀ i j : Fin s, i < j → ∀ u v : U, alAugBlock Φ Ψ₁ Ψ₂ W γ (i, u) (j, v) = 0) :
    alBlockFGS Φ Ψ₁ Ψ₂ W γ = alAugBlock Φ Ψ₁ Ψ₂ W γ := by
  ext ⟨i, u⟩ ⟨j, v⟩; rw [alBlockFGS_def, Matrix.reindex_apply, Matrix.blockFGSPrecond_def]
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Equiv.sigmaEquivProd_symm_apply]
  by_cases hji : j < i
  · simp [Matrix.blockDiagPart'_apply_ne _ hji.ne', Matrix.blockStrictLowerNegPart_apply, hji]
  · by_cases hij : i < j
    · simp only [Matrix.blockDiagPart'_apply_ne _ hij.ne, Matrix.blockStrictLowerNegPart_apply,
        hji, ↓reduceIte, sub_zero]
      exact (hlow i j hij u v).symm
    · obtain rfl : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
      simp [Matrix.blockDiagPart'_apply_eq, Matrix.blockStrictLowerNegPart_apply]
end FGSTheorems
end BlockFGSBridge

section FGMRESBridge
variable {U P 𝕜 : Type*} [Fintype U] [DecidableEq U] [Fintype P] [DecidableEq P] [RCLike 𝕜]
variable {m : ℕ} {Φ : Matrix U U 𝕜} {Ψ₁ : Matrix U P 𝕜} {Ψ₂ : Matrix P U 𝕜}
  {W : Matrix P P 𝕜} {γ : 𝕜}
/-- Variable inexact AL preconditioners `P_j⁻¹` generating a flexible Arnoldi decomposition of
`alAugSystem` (line 456). -/
theorem isFlexibleArnoldi_alAugSystem_of_varPrecond (Φhat : Fin m → Matrix U U 𝕜)
    (Shat : Fin m → Matrix P P 𝕜) {V : Matrix (U ⊕ P) (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg)
    (hcol : ∀ j : Fin m, alAugSystem Φ Ψ₁ Ψ₂ W γ *ᵥ
        ((approxUpperPrecond (Φhat j) Ψ₁ (Shat j))⁻¹ *ᵥ fun r ↦ V r j.castSucc) =
      V *ᵥ fun r ↦ H r j) :
    (alAugSystem Φ Ψ₁ Ψ₂ W γ).IsFlexibleArnoldi
      (Matrix.varPrecondBasis (fun j ↦ (approxUpperPrecond (Φhat j) Ψ₁ (Shat j))⁻¹) V) V H :=
  Matrix.IsFlexibleArnoldi.of_varPrecond hV hH hcol
/-- FGMRES residual minimization and non-increase for `alAugSystem`. -/
theorem alAugSystem_fgmresUpdate_optimal (Z : Matrix (U ⊕ P) (Fin m) 𝕜)
    {V : Matrix (U ⊕ P) (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (hflex : (alAugSystem Φ Ψ₁ Ψ₂ W γ).IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace 𝕜 (U ⊕ P)} {β : 𝕜}
    (hres₀ : b - (alAugSystem Φ Ψ₁ Ψ₂ W γ).toEuclideanLin x₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    let A_al := alAugSystem Φ Ψ₁ Ψ₂ W γ
    IsLeast (Set.range fun y : EuclideanSpace 𝕜 (Fin m) ↦
        ‖A_al.linearResidual b (x₀ + Z.toEuclideanLin y)‖)
        ‖A_al.linearResidual b (Matrix.fgmresUpdate x₀ Z H β)‖ ∧
      ‖A_al.linearResidual b (Matrix.fgmresUpdate x₀ Z H β)‖ ≤ ‖A_al.linearResidual b x₀‖ :=
  ⟨hflex.isLeast_norm_linearResidual_fgmresUpdate hres₀,
    hflex.norm_linearResidual_fgmresUpdate_le_initial hres₀⟩
/-- Lucky-breakdown exact termination of FGMRES for `alAugSystem`. -/
theorem alAugSystem_fgmresUpdate_lucky_breakdown [NeZero m] (Z : Matrix (U ⊕ P) (Fin m) 𝕜)
    {V : Matrix (U ⊕ P) (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (hflex : (alAugSystem Φ Ψ₁ Ψ₂ W γ).IsFlexibleArnoldi Z V H)
    {b x₀ : EuclideanSpace 𝕜 (U ⊕ P)} {β : 𝕜}
    (hres₀ : b - (alAugSystem Φ Ψ₁ Ψ₂ W γ).toEuclideanLin x₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hunit : IsUnit H.topSquare)
    (hsub : H (Fin.last m) ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.zero_lt_one⟩ = 0) :
    (alAugSystem Φ Ψ₁ Ψ₂ W γ).linearResidual b (Matrix.fgmresUpdate x₀ Z H β) = 0 :=
  hflex.linearResidual_fgmresUpdate_eq_zero_of_subdiag_eq_zero hres₀ hunit hsub
/-- Right-preconditioned Arnoldi bridge from `alPrecondOp` to `Matrix.IsFlexibleArnoldi`. -/
theorem isFlexibleArnoldi_alAugSystem_ideal {V : Matrix (U ⊕ P) (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : (alAugSystem Φ Ψ₁ Ψ₂ W γ * (alPrecondOp Φ Ψ₁ Ψ₂ W γ)⁻¹).IsRectArnoldi V H) :
    (alAugSystem Φ Ψ₁ Ψ₂ W γ).IsFlexibleArnoldi
      ((alPrecondOp Φ Ψ₁ Ψ₂ W γ)⁻¹ * V.firstCols) V H :=
  Matrix.IsFlexibleArnoldi.of_rightPrecond h
end FGMRESBridge

section NonVacuityWitness
/-- Concrete non-degenerate `s = 2`, `U = Fin 2`, `P = Fin 1` witness built from `dirk2Tableau`
simultaneously realizing singularity of `Ψ₁ * W_RK⁻¹ * Ψ₂`, nonsingularity of all blocks and
preconditioners, the sharp SMW Schur complement formula, `(P⁻¹ * A - 1)^2 = 0`, unit spectrum,
degree-`2` minimal polynomial, `2`-step GMRES termination, exact `alBlockFGS` recovery, and
grad-div equivalence. -/
theorem exists_dirk2_al_nonvacuity_witness :
    let A_RK := dirk2Tableau.matrix
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1; let W_RK := rkWeightMatrix (1 : ℝ) A_RK W
    let Ψ₁ := (1 : ℝ) • (A_RK ⊗ₖ Bᵀ); let Ψ₂ := (1 : ℝ) • (A_RK ⊗ₖ B)
    let Φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        A_RK ⊗ₖ Matrix.diagonal ![1, 2]
    let Φγ := alAugBlock Φ Ψ₁ Ψ₂ W_RK 1; let Sγ := alSchurComplement Φ Ψ₁ Ψ₂ W_RK 1
    let P_al := alPrecondOp Φ Ψ₁ Ψ₂ W_RK 1; let A_al := alAugSystem Φ Ψ₁ Ψ₂ W_RK 1
    ¬ IsUnit (Ψ₁ * W_RK⁻¹ * Ψ₂) ∧ IsUnit Φ ∧ IsUnit Φγ ∧ IsUnit (innerSchurComplement Φ B) ∧
      IsUnit (Ψ₂ * Φ⁻¹ * Ψ₁) ∧ IsUnit W_RK ∧ IsUnit Sγ ∧
      Sγ⁻¹ = (1 : ℝ) • W_RK⁻¹ + (Ψ₂ * Φ⁻¹ * Ψ₁)⁻¹ ∧ IsUnit P_al ∧ IsUnit A_al ∧
      (P_al⁻¹ * A_al - 1) ^ 2 = 0 ∧ (∀ μ ∈ spectrum ℝ (P_al⁻¹ * A_al), μ = 1) ∧
      (minpoly ℝ (P_al⁻¹ * A_al)).natDegree = 2 ∧
      (∀ b x₀ : EuclideanSpace ℝ ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 1)),
        b - A_al.toEuclideanLin
          ((P_al⁻¹ * A_al).gmresIterate (P_al⁻¹.toEuclideanLin b) x₀ 2) = 0 ∧
          (P_al⁻¹ * A_al).gmresIterate (P_al⁻¹.toEuclideanLin b) x₀ 2 = A_al⁻¹.toEuclideanLin b) ∧
      IsUnit (alBlockFGS Φ Ψ₁ Ψ₂ W_RK 1) ∧ alBlockFGS Φ Ψ₁ Ψ₂ W_RK 1 = Φγ ∧
      A_al = gradDivAugSystem Φ Ψ₁ Ψ₂ A_RK ((1 : ℝ) • (Bᵀ * W⁻¹ * B)) 1 := by
  dsimp only; set A_RK := dirk2Tableau.matrix
  set B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  set W : Matrix (Fin 1) (Fin 1) ℝ := 1; set W_RK := rkWeightMatrix (1 : ℝ) A_RK W
  set Ψ₁ := (1 : ℝ) • (A_RK ⊗ₖ Bᵀ); set Ψ₂ := (1 : ℝ) • (A_RK ⊗ₖ B)
  set Φ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + A_RK ⊗ₖ Matrix.diagonal ![1, 2]
  have h1nu : 1 + dirk2Nu ≠ 0 := by linarith [dirk2Nu_pos]
  have h2nu : 1 + 2 * dirk2Nu ≠ 0 := by linarith [dirk2Nu_pos]
  have hA_unit : IsUnit A_RK := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp only [A_RK, dirk2Tableau_matrix_zero_zero, dirk2Tableau_matrix_zero_one,
      dirk2Tableau_matrix_one_zero, dirk2Tableau_matrix_one_one, zero_mul, sub_zero]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero dirk2Nu_ne_zero dirk2Nu_ne_zero)
  have hW_RK : IsUnit W_RK := isUnit_rkWeightMatrix one_ne_zero hA_unit isUnit_one
  have hsing := not_isUnit_psi1_mul_inv_mul_psi2_of_card_lt (s := 2) (U := Fin 2) (P := Fin 1)
    Nat.two_pos (by norm_num) Ψ₁ Ψ₂ W_RK
  let D_inv := Matrix.diagonal ![(1 + dirk2Nu)⁻¹, (1 + 2 * dirk2Nu)⁻¹]
  let E_inv := -(1 - dirk2Nu) • Matrix.diagonal ![(1 + dirk2Nu)⁻¹ ^ 2, 2 * (1 + 2 * dirk2Nu)⁻¹ ^ 2]
  let Φ_inv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.of fun ⟨i, u⟩ ⟨j, v⟩ ↦
    match i.1, j.1 with | 0, 0 => D_inv u v | 1, 1 => D_inv u v | 1, 0 => E_inv u v | _, _ => 0
  have hΦ_mul : Φ * Φ_inv = 1 := by
    ext ⟨i, u⟩ ⟨j, v⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
      simp [Φ, Φ_inv, D_inv, E_inv, A_RK, Fin.sum_univ_two] <;>
      field_simp [h1nu, show 1 + dirk2Nu * 2 ≠ 0 by linarith [dirk2Nu_pos]] <;> ring
  have hΦ := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hΦ_mul)
  have hgd := psi1_mul_rkWeight_inv_mul_psi2 one_ne_zero hA_unit isUnit_one B
  have hdiag_sum : Matrix.diagonal ![1, (2 : ℝ)] + (1 : ℝ) • (Bᵀ * W⁻¹ * B) = (2 : ℝ) • 1 := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [B, W, Matrix.mul_apply]; norm_num
  have hΦγ_eq :
      alAugBlock Φ Ψ₁ Ψ₂ W_RK 1 = (1 + (2 : ℝ) • A_RK) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [alAugBlock_def, one_smul, hgd, add_assoc, ← Matrix.kronecker_add, hdiag_sum,
      Matrix.kronecker_smul, ← Matrix.smul_kronecker, ← Matrix.add_kronecker]
  have hCγ : IsUnit (1 + (2 : ℝ) • A_RK) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, A_RK,
      dirk2Tableau_matrix_zero_zero, dirk2Tableau_matrix_zero_one,
      dirk2Tableau_matrix_one_zero, dirk2Tableau_matrix_one_one]; norm_num; exact h2nu
  have hΦγ : IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W_RK 1) := by
    rw [hΦγ_eq]; refine (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse
      (B := (1 + (2 : ℝ) • A_RK)⁻¹ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) ?_)
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _
      ((1 + (2 : ℝ) • A_RK).isUnit_iff_isUnit_det.mp hCγ), Matrix.one_mul, Matrix.one_kronecker_one]
  have hSint_eq : innerSchurComplement Φ B = Matrix.of (fun i j : Fin 2 ↦ match i.1, j.1 with
      | 0, 0 => (1 + dirk2Nu)⁻¹ | 1, 1 => (1 + dirk2Nu)⁻¹
      | 1, 0 => -(1 - dirk2Nu) * (1 + dirk2Nu)⁻¹ ^ 2 | _, _ => 0) ⊗ₖ
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext ⟨i, p⟩ ⟨j, q⟩; rw [innerSchurComplement_def, Matrix.inv_eq_right_inv hΦ_mul]
    fin_cases i <;> fin_cases j <;> (fin_cases p; fin_cases q) <;>
      simp [B, Φ_inv, D_inv, E_inv, Matrix.mul_apply, Fintype.sum_prod_type]; ring
  have hSint : IsUnit (innerSchurComplement Φ B) := by
    rw [Matrix.isUnit_iff_isUnit_det, hSint_eq, Matrix.det_kronecker, Matrix.det_one, one_pow,
      mul_one, Matrix.det_fin_two]
    simp only [Matrix.of_apply, zero_mul, sub_zero, Fintype.card_fin, pow_one, isUnit_iff_ne_zero]
    exact mul_ne_zero (inv_ne_zero h1nu) (inv_ne_zero h1nu)
  have hS := isUnit_psi2_inv_mul_psi1 one_ne_zero hA_unit hSint
  have hSγ := isUnit_alSchurComplement_of_isUnit hΦ hΦγ hS
  have hmin : (minpoly ℝ ((alPrecondOp Φ Ψ₁ Ψ₂ W_RK 1)⁻¹ *
      alAugSystem Φ Ψ₁ Ψ₂ W_RK 1)).natDegree = 2 := by
    rw [alPrecondOp_def, alAugSystem_def]
    exact minpoly_idealUpperPrecond_inv_mul_natDegree_eq_two hΦγ
      (alSchurComplement_eq_schurComplement Φ Ψ₁ Ψ₂ W_RK 1 ▸ hSγ) fun h0 ↦ dirk2Nu_ne_zero
      (by simpa [Ψ₂, A_RK, B] using congrFun (congrFun h0 (0, 0)) (0, 0))
  have hfgs_eq := alBlockFGS_eq_alAugBlock_of_lowerTriangular (Φ := Φ) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
    (W := W_RK) (γ := 1) fun i j hij u v ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij; rw [hΦγ_eq]; fin_cases u <;> fin_cases v <;>
      simp [A_RK]
  refine ⟨hsing, hΦ, hΦγ, hSint, hS, hW_RK, hSγ, alSchurComplement_inv_eq hΦ hΦγ hS,
    isUnit_alPrecondOp hΦγ hSγ, isUnit_alAugSystem_of_isUnit_schur hΦγ hSγ,
    alPrecondOp_inv_mul_alAugSystem_sub_one_sq hΦγ hSγ,
    fun μ hμ ↦ spectrum_alPrecondOp_inv_mul_eq_one hΦγ hSγ hμ, hmin,
    fun b x₀ ↦ gmres_alPrecondOp_two_steps hΦγ hSγ b x₀, by rw [hfgs_eq]; exact hΦγ, hfgs_eq,
    alAugSystem_rk_eq_gradDiv one_ne_zero hA_unit isUnit_one Φ B 1⟩
end NonVacuityWitness

end GradDivAndBridges

end Papers.arxiv_2506_04451
