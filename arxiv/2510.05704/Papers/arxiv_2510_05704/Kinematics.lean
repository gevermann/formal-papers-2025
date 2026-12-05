module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Ghosh, Dambaru Bhatta, S. M.
   Mallikarjunaiah, "A finite element model for thermomechanical stress-strain fields in
   transversely isotropic strain-limiting materials", arXiv:2510.05704 (v1),
   https://arxiv.org/abs/2510.05704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2 Kinematics and Symmetric Tensor Algebra

Formalizes Section 2 ("Mathematical Preliminaries") of Ghosh, Bhatta, and Mallikarjunaiah
(`arXiv:2510.05704v1`) over the canonical symmetric-matrix Hilbert space
`selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)` and the continuum strain operators of
`PaperLib.Analysis.Matrix.ContinuumStrain`.

## Main declarations

- `Sym2Mat`, `toSym2Mat`, `symEye`, `symTrace`: the space $\mathrm{Sym}(\mathbb{R}^{2\times 2})$
  equipped with the Frobenius inner product, trace pairing, and Cauchy--Schwarz trace bound.
- `displacementField`, `deformationGrad`, `displacementGrad`: displacement vector $\boldsymbol{u}$,
  deformation gradient $\boldsymbol{F} = \boldsymbol{I} + \nabla\boldsymbol{u}$, and displacement
  gradient $\nabla\boldsymbol{u}$.
- `rightCauchyGreenTensor`, `leftCauchyGreenTensor`: Cauchy--Green stretch tensors
  $\boldsymbol{C} = \boldsymbol{F}^T\boldsymbol{F}$ and
  $\boldsymbol{B} = \boldsymbol{F}\boldsymbol{F}^T$, with symmetry, positive definiteness for
  nonsingular $\boldsymbol{F}$, and objectivity under $O(2)$.
- `greenStVenantStrain`, `almansiHamelStrain`, `infinitesimalStrainTensor`: nonlinear finite strain
  tensors $\boldsymbol{E}, \boldsymbol{e}$, pullback identity
  $\boldsymbol{F}^T\boldsymbol{e}\boldsymbol{F} = \boldsymbol{E}$, and linearized strain
  $\boldsymbol{\epsilon}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05704

open Matrix
open scoped InnerProductSpace

/-! ### Symmetric Second-Order Tensors on $\mathbb{R}^2$ -/

/-- The 3-dimensional real Hilbert space $\mathrm{Sym}(\mathbb{R}^{2\times 2})$ equipped with
the Frobenius inner product $\mathbf{A}_1 : \mathbf{A}_2 = \mathrm{tr}(\mathbf{A}_1^T\mathbf{A}_2)$.
-/
abbrev Sym2Mat := selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)

/-- Constructs an element of `Sym2Mat` from a matrix `A` with `A.IsSymm`. -/
def toSym2Mat (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) : Sym2Mat :=
  ⟨A, isSelfAdjoint_iff.mpr (by simpa [star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using hA.eq)⟩

@[simp]
theorem coe_toSym2Mat (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsSymm) :
    (toSym2Mat A hA : Matrix (Fin 2) (Fin 2) ℝ) = A := by rfl

theorem sym2Mat_ext {A B : Sym2Mat}
    (h : (A : Matrix (Fin 2) (Fin 2) ℝ) = (B : Matrix (Fin 2) (Fin 2) ℝ)) : A = B :=
  Subtype.ext h

/-- The $2 \times 2$ identity tensor $\mathbf{I} \in \mathrm{Sym}(\mathbb{R}^{2\times 2})$. -/
def symEye : Sym2Mat := toSym2Mat (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one

@[simp]
theorem coe_symEye : (symEye : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by rfl

/-- The trace functional on `Sym2Mat`. -/
def symTrace : Sym2Mat →ₗ[ℝ] ℝ where
  toFun A := (A : Matrix (Fin 2) (Fin 2) ℝ).trace
  map_add' A B := by simp [Matrix.trace_add]
  map_smul' c A := by simp [Matrix.trace_smul]

@[simp]
theorem symTrace_apply (A : Sym2Mat) :
    symTrace A = (A : Matrix (Fin 2) (Fin 2) ℝ).trace := by rfl

theorem symTrace_symEye : symTrace symEye = 2 := by
  simp [symTrace_apply, coe_symEye]

/-- The Frobenius inner product on `Sym2Mat` agrees with `tr(A₁ᵀ A₂)`. -/
theorem sym_inner_eq_trace_transpose_mul (A B : Sym2Mat) :
    ⟪A, B⟫_ℝ = ((A : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (B : Matrix (Fin 2) (Fin 2) ℝ)).trace := by
  rw [selfAdjoint.coe_inner]
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]

/-- Pairing any symmetric tensor `A` with `symEye` computes `symTrace A`. -/
theorem sym_inner_symEye_left (A : Sym2Mat) : ⟪symEye, A⟫_ℝ = symTrace A := by
  rw [sym_inner_eq_trace_transpose_mul, coe_symEye, Matrix.transpose_one, Matrix.one_mul,
    symTrace_apply]

/-- Pairing any symmetric tensor `A` with `symEye` computes `symTrace A`. -/
theorem sym_inner_symEye_right (A : Sym2Mat) : ⟪A, symEye⟫_ℝ = symTrace A := by
  rw [real_inner_comm, sym_inner_symEye_left]

/-- Squared Frobenius norm of the $2\times 2$ identity tensor: `‖symEye‖ ^ 2 = 2`. -/
@[simp]
theorem norm_symEye_sq : ‖symEye‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, sym_inner_symEye_left, symTrace_symEye]

/-- Frobenius norm of `symEye`: `‖symEye‖ = √2`. -/
theorem norm_symEye : ‖symEye‖ = √2 := by
  rw [← Real.sqrt_sq (norm_nonneg symEye), norm_symEye_sq]

/-- Trace bound `|tr(A)| ≤ √2 * ‖A‖` for `A ∈ Sym(ℝ^{2×2})`. -/
theorem abs_symTrace_le (A : Sym2Mat) : |symTrace A| ≤ √2 * ‖A‖ := by
  rw [← sym_inner_symEye_left, ← norm_symEye]
  exact abs_real_inner_le_norm symEye A

/-! ### Kinematics: Displacement, Deformation Gradient, Stretch and Strain Tensors -/

/-- Reference-to-current displacement field $\boldsymbol{u}(\boldsymbol{X}) = \boldsymbol{x}(
\boldsymbol{X}) - \boldsymbol{X}$. -/
def displacementField (χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Continuum.displacement χ X

theorem displacementField_def (χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) :
    displacementField χ X = Continuum.displacement χ X := by rfl

@[simp]
theorem displacementField_apply (χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) :
    displacementField χ X = χ X - X := by
  rw [displacementField_def, Continuum.displacement_apply]

/-- Deformation gradient tensor $\boldsymbol{F} = \partial\boldsymbol{x}/\partial\boldsymbol{X}$.
-/
def deformationGrad (χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.deformationMatrix χ X

theorem deformationGrad_def (χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) :
    deformationGrad χ X = Matrix.deformationMatrix χ X := by rfl

/-- Displacement gradient tensor $\nabla\boldsymbol{u}$. -/
def displacementGrad (χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.displacementMatrix χ X

theorem displacementGrad_def (χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) :
    displacementGrad χ X = Matrix.displacementMatrix χ X := by rfl

/-- Section 2 identity $\boldsymbol{F} = \boldsymbol{I} + \nabla\boldsymbol{u}$. -/
theorem deformationGrad_eq_one_add
    {χ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {X : EuclideanSpace ℝ (Fin 2)} (hχ : DifferentiableAt ℝ χ X) :
    deformationGrad χ X = 1 + displacementGrad χ X :=
  Matrix.deformationMatrix_eq_add_one hχ

/-- Right Cauchy--Green stretch tensor $\boldsymbol{C} = \boldsymbol{F}^T\boldsymbol{F}$. -/
def rightCauchyGreenTensor (F : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.rightCauchyGreen F

theorem rightCauchyGreenTensor_def (F : Matrix (Fin 2) (Fin 2) ℝ) :
    rightCauchyGreenTensor F = Matrix.rightCauchyGreen F := by rfl

@[simp]
theorem rightCauchyGreenTensor_eq_mul (F : Matrix (Fin 2) (Fin 2) ℝ) :
    rightCauchyGreenTensor F = Fᵀ * F := by
  rw [rightCauchyGreenTensor_def, Matrix.rightCauchyGreen_def]

/-- Left Cauchy--Green stretch tensor $\boldsymbol{B} = \boldsymbol{F}\boldsymbol{F}^T$. -/
def leftCauchyGreenTensor (F : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  F * Fᵀ

theorem leftCauchyGreenTensor_def (F : Matrix (Fin 2) (Fin 2) ℝ) :
    leftCauchyGreenTensor F = F * Fᵀ := by rfl

@[simp]
theorem leftCauchyGreenTensor_one :
    leftCauchyGreenTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  simp [leftCauchyGreenTensor_def]

theorem isSymm_rightCauchyGreenTensor (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (rightCauchyGreenTensor F).IsSymm :=
  Matrix.isSymm_rightCauchyGreen F

theorem isSymm_leftCauchyGreenTensor (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (leftCauchyGreenTensor F).IsSymm := by
  rw [Matrix.IsSymm, leftCauchyGreenTensor_def, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem posDef_rightCauchyGreenTensor_of_isUnit {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hF : IsUnit F) : (rightCauchyGreenTensor F).PosDef :=
  Matrix.posDef_rightCauchyGreen_of_isUnit hF

private theorem isUnit_transpose_of_isUnit {F : Matrix (Fin 2) (Fin 2) ℝ} (hF : IsUnit F) :
    IsUnit Fᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det] at hF ⊢
  simpa [Matrix.det_transpose] using hF

theorem posDef_leftCauchyGreenTensor_of_isUnit {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hF : IsUnit F) : (leftCauchyGreenTensor F).PosDef := by
  have hFT : IsUnit Fᵀ := isUnit_transpose_of_isUnit hF
  simpa [leftCauchyGreenTensor_def, rightCauchyGreenTensor_def, Matrix.rightCauchyGreen_def] using
    Matrix.posDef_rightCauchyGreen_of_isUnit hFT

theorem isUnit_leftCauchyGreenTensor {F : Matrix (Fin 2) (Fin 2) ℝ} (hF : IsUnit F) :
    IsUnit (leftCauchyGreenTensor F) :=
  hF.mul (isUnit_transpose_of_isUnit hF)

/-- Frame-indifference of $\boldsymbol{C}$ under observer rotation $Q \in O(2)$:
$(Q\boldsymbol{F})^T(Q\boldsymbol{F}) = \boldsymbol{C}$. -/
theorem rightCauchyGreenTensor_frame_indifferent {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    rightCauchyGreenTensor (Q * F) = rightCauchyGreenTensor F :=
  Matrix.rightCauchyGreen_mul_of_mem_orthogonalGroup hQ F

/-- Objectivity of $\boldsymbol{B}$ under observer rotation $Q \in O(2)$:
$\boldsymbol{B}(Q\boldsymbol{F}) = Q\boldsymbol{B}(\boldsymbol{F})Q^T$. -/
theorem leftCauchyGreenTensor_frame_indifferent (Q F : Matrix (Fin 2) (Fin 2) ℝ) :
    leftCauchyGreenTensor (Q * F) = Q * leftCauchyGreenTensor F * Qᵀ := by
  simp only [leftCauchyGreenTensor_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Green--St. Venant finite strain tensor $\boldsymbol{E} = \frac{1}{2}(\boldsymbol{C} -
\boldsymbol{I})$. -/
def greenStVenantStrain (F : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.greenStVenant F

theorem greenStVenantStrain_def (F : Matrix (Fin 2) (Fin 2) ℝ) :
    greenStVenantStrain F = Matrix.greenStVenant F := by rfl

theorem isSymm_greenStVenantStrain (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (greenStVenantStrain F).IsSymm :=
  Matrix.isSymm_greenStVenant F

/-- Expansion $\boldsymbol{E} = \frac{1}{2}(\nabla\boldsymbol{u} + (\nabla\boldsymbol{u})^T +
(\nabla\boldsymbol{u})^T\nabla\boldsymbol{u})$. -/
theorem greenStVenantStrain_eq_expansion (H : Matrix (Fin 2) (Fin 2) ℝ) :
    greenStVenantStrain (1 + H) = (1 / 2 : ℝ) • (H + Hᵀ + Hᵀ * H) :=
  Matrix.greenStVenant_one_add H

/-- Almansi--Hamel spatial strain tensor $\boldsymbol{e} = \frac{1}{2}(\boldsymbol{I} -
\boldsymbol{B}^{-1})$. -/
def almansiHamelStrain (F : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 - (leftCauchyGreenTensor F)⁻¹)

theorem almansiHamelStrain_def (F : Matrix (Fin 2) (Fin 2) ℝ) :
    almansiHamelStrain F = (1 / 2 : ℝ) • (1 - (leftCauchyGreenTensor F)⁻¹) := by rfl

@[simp]
theorem almansiHamelStrain_one :
    almansiHamelStrain (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  simp [almansiHamelStrain_def]

/-- The Almansi--Hamel spatial strain tensor $\boldsymbol{e}$ is symmetric. -/
theorem isSymm_almansiHamelStrain (F : Matrix (Fin 2) (Fin 2) ℝ) :
    (almansiHamelStrain F).IsSymm := by
  have hB : (leftCauchyGreenTensor F).IsSymm := isSymm_leftCauchyGreenTensor F
  have hBinv : (leftCauchyGreenTensor F)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hB.eq]
  rw [Matrix.IsSymm, almansiHamelStrain_def, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_one, hBinv.eq]

/-- Pullback identity $\boldsymbol{F}^T\boldsymbol{e}\boldsymbol{F} = \boldsymbol{E}$ for
invertible $\boldsymbol{F}$. -/
theorem pullback_almansiHamelStrain_eq_greenStVenant {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hF : IsUnit F) :
    Fᵀ * almansiHamelStrain F * F = greenStVenantStrain F := by
  have hFT : IsUnit Fᵀ := isUnit_transpose_of_isUnit hF
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hdetFT : IsUnit Fᵀ.det := (Matrix.isUnit_iff_isUnit_det Fᵀ).mp hFT
  have hBinv : (leftCauchyGreenTensor F)⁻¹ = Fᵀ⁻¹ * F⁻¹ := by
    rw [leftCauchyGreenTensor_def, Matrix.mul_inv_rev]
  rw [almansiHamelStrain_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hBinv, Matrix.mul_assoc]
  have hcancel : Fᵀ * (Fᵀ⁻¹ * F⁻¹ * F) = 1 := by
    calc Fᵀ * (Fᵀ⁻¹ * F⁻¹ * F)
        = (Fᵀ * Fᵀ⁻¹) * (F⁻¹ * F) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by
          rw [Matrix.mul_nonsing_inv Fᵀ hdetFT, Matrix.nonsing_inv_mul F hdetF]
      _ = 1 := Matrix.one_mul 1
  rw [hcancel, greenStVenantStrain_def, Matrix.greenStVenant_def]

/-- Objectivity of $\boldsymbol{e}$ under observer rotation $Q \in O(2)$:
$\boldsymbol{e}(Q\boldsymbol{F}) = Q\boldsymbol{e}(\boldsymbol{F})Q^T$. -/
theorem almansiHamelStrain_frame_indifferent {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ) :
    almansiHamelStrain (Q * F) = Q * almansiHamelStrain F * Qᵀ := by
  have hQTQ : Qᵀ * Q = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hQ)
  have hQQT : Q * Qᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hQ)
  have hdetQ : IsUnit Q.det := by
    have hdet := congrArg Matrix.det hQTQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    exact isUnit_iff_ne_zero.mpr (fun hd ↦ by simp [hd] at hdet)
  have hdetQT : IsUnit Qᵀ.det := by
    rw [Matrix.det_transpose]; exact hdetQ
  have hinvQT : (Qᵀ)⁻¹ = Q := by
    calc (Qᵀ)⁻¹ = (Qᵀ)⁻¹ * (Qᵀ * Q) := by rw [hQTQ, Matrix.mul_one]
      _ = ((Qᵀ)⁻¹ * Qᵀ) * Q := by rw [Matrix.mul_assoc]
      _ = Q := by rw [Matrix.nonsing_inv_mul Qᵀ hdetQT, Matrix.one_mul]
  have hinvQ : Q⁻¹ = Qᵀ := by
    calc Q⁻¹ = Q⁻¹ * (Q * Qᵀ) := by rw [hQQT, Matrix.mul_one]
      _ = (Q⁻¹ * Q) * Qᵀ := by rw [Matrix.mul_assoc]
      _ = Qᵀ := by rw [Matrix.nonsing_inv_mul Q hdetQ, Matrix.one_mul]
  have hBinv : (leftCauchyGreenTensor (Q * F))⁻¹ =
      Q * (leftCauchyGreenTensor F)⁻¹ * Qᵀ := by
    rw [leftCauchyGreenTensor_frame_indifferent, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      hinvQT, hinvQ, Matrix.mul_assoc]
  rw [almansiHamelStrain_def, almansiHamelStrain_def, hBinv, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQT]

/-- Linearized (infinitesimal) strain tensor
$\boldsymbol{\epsilon} = \frac{1}{2}(\nabla\boldsymbol{u} + (\nabla\boldsymbol{u})^T)$ as a
symmetric $2\times 2$ matrix. -/
def infinitesimalStrainTensor (H : Matrix (Fin 2) (Fin 2) ℝ) : Sym2Mat :=
  toSym2Mat (Matrix.infinitesimalStrain H) (Matrix.isSymm_infinitesimalStrain H)

theorem infinitesimalStrainTensor_def (H : Matrix (Fin 2) (Fin 2) ℝ) :
    (infinitesimalStrainTensor H : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.infinitesimalStrain H := by rfl

@[simp]
theorem coe_infinitesimalStrainTensor (H : Matrix (Fin 2) (Fin 2) ℝ) :
    (infinitesimalStrainTensor H : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / 2 : ℝ) • (H + Hᵀ) := by
  rw [infinitesimalStrainTensor_def, Matrix.infinitesimalStrain_def]

@[simp]
theorem infinitesimalStrainTensor_add (H₁ H₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    infinitesimalStrainTensor (H₁ + H₂) =
      infinitesimalStrainTensor H₁ + infinitesimalStrainTensor H₂ := by
  ext i j
  simp only [coe_infinitesimalStrainTensor, Submodule.coe_add, Matrix.add_apply,
    Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

theorem symTrace_infinitesimalStrainTensor (H : Matrix (Fin 2) (Fin 2) ℝ) :
    symTrace (infinitesimalStrainTensor H) = H.trace := by
  simp [symTrace_apply, coe_infinitesimalStrainTensor, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_transpose]
  ring

open scoped Matrix.Norms.Frobenius in
/-- Small-displacement-gradient approximation of the Green--St. Venant strain tensor by the
linearized strain tensor: $\|\boldsymbol{E}(\boldsymbol{I} + \nabla\boldsymbol{u}) -
\boldsymbol{\epsilon}(\nabla\boldsymbol{u})\| \le \frac{1}{2}\|\nabla\boldsymbol{u}\|^2$. -/
theorem frobenius_norm_greenStVenant_sub_infinitesimalStrain_le
    (H : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖greenStVenantStrain (1 + H) - (infinitesimalStrainTensor H : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤
      (1 / 2 : ℝ) * ‖H‖ ^ 2 :=
  Matrix.frobenius_norm_greenStVenant_sub_infinitesimalStrain_le H

end Papers.arxiv_2510_05704
