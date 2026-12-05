
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daipeng Xiao, Weijian Liu, Jun Liu, Yuntao
   Wu, Qinglei Du, Xiaoqiang Hua, "Bayesian Rao test for distributed target detection in
   interference and noise with limited training data", arXiv:2504.13235,
   https://arxiv.org/abs/2504.13235v1, DOI: https://doi.org/10.1007/s11432-024-4422-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Positive-Definite Matrix Square Roots and Subspace Orthogonal Projectors

Foundational matrix algebra for complex adaptive radar detection (`arXiv:2504.13235v1`):
Hermitian positive-definite square roots $\mathbf{R}^{1/2}$ and inverse square roots
$\mathbf{R}^{-1/2}$, column-space orthogonal projectors $\mathbf{P}_{\mathbf{X}}$ and
$\mathbf{P}_{\mathbf{X}}^{\bot}$, least-squares residual factorization, and the partitioned
subspace projector decomposition
$\mathbf{P}_{[\mathbf{\Phi},\mathbf{\Upsilon}]}^{\bot} =
\mathbf{P}_{\mathbf{\Upsilon}}^{\bot} -
\mathbf{P}_{\mathbf{P}_{\mathbf{\Upsilon}}^{\bot}\mathbf{\Phi}}$.

## Main declarations

* `Papers.arxiv_2504_13235.posDefSqrt`, `Papers.arxiv_2504_13235.posDefInvSqrt`: Hermitian
  positive-definite matrix square root and inverse square root via the continuous functional
  calculus on `Matrix (Fin n) (Fin n) ℂ`.
* `Papers.arxiv_2504_13235.orthoProj`, `Papers.arxiv_2504_13235.orthoProjPerp`: column-space
  orthogonal projector $\mathbf{X}(\mathbf{X}^H \mathbf{X})^{-1}\mathbf{X}^H$ and its orthogonal
  complement $\mathbf{I}_N - \mathbf{P}_{\mathbf{X}}$.
* `Papers.arxiv_2504_13235.conjTranspose_mul_sub_mul_self_eq`: orthogonal residual identity
  $(\mathbf{Z} - \mathbf{X}\mathbf{W})^H (\mathbf{Z} - \mathbf{X}\mathbf{W}) =
  \mathbf{Z}^H \mathbf{P}_{\mathbf{X}}^{\bot}\mathbf{Z} +
  (\mathbf{W} - \hat{\mathbf{W}})^H (\mathbf{X}^H \mathbf{X})(\mathbf{W} - \hat{\mathbf{W}})$.
* `Papers.arxiv_2504_13235.orthoProjPerp_fromCols_eq_sub`: partitioned projector decomposition
  $\mathbf{P}_{[\mathbf{\Phi}, \mathbf{\Upsilon}]}^{\bot} =
  \mathbf{P}_{\mathbf{\Upsilon}}^{\bot} -
  \mathbf{P}_{\mathbf{P}_{\mathbf{\Upsilon}}^{\bot}\mathbf{\Phi}}$ on Mathlib's
  `Matrix.fromCols`.

## Source correspondence

* `SCIS.tex`:
  - Whitening transformations $\bar{\mathbf{X}} = \mathbf{R}^{-1/2}\mathbf{X}$ and
    $\breve{\mathbf{X}} = (\mathbf{S} + \eta\mathbf{\Sigma})^{-1/2}\mathbf{X}$ (lines 540, 594).
  - Orthogonal projectors $\mathbf{P}_{\bar{\mathbf{\Upsilon}}}$,
    $\mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}$, $\mathbf{P}_{\breve{\mathbf{\Upsilon}}}$,
    $\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}$,
    $\mathbf{P}_{\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{\Phi}}}$, and
    $\mathbf{P}_{\breve{\mathbf{B}}}^{\bot} = \mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot} -
    \mathbf{P}_{\mathbf{P}_{\breve{\mathbf{\Upsilon}}}^{\bot}\breve{\mathbf{\Phi}}}$
    (lines 540, 600, 647, 704, 878).

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2504_13235

/-! ### 1. Hermitian positive-definite square root and inverse square root -/

section Sqrt

variable {n : ℕ}

private lemma cfc_sqrt_eq_real_sqrt {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A = cfc Real.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc]

/-- Hermitian positive-definite matrix square root $\mathbf{R}^{1/2}$ defined via the continuous
functional calculus `cfc Real.sqrt R`. -/
noncomputable def posDefSqrt (R : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  cfc Real.sqrt R

/-- Definitional formula for `posDefSqrt`. -/
theorem posDefSqrt_def (R : Matrix (Fin n) (Fin n) ℂ) :
    posDefSqrt R = cfc Real.sqrt R := rfl

/-- Hermitian positive-definite inverse matrix square root $\mathbf{R}^{-1/2}$, defined as
`(posDefSqrt R)⁻¹`. -/
noncomputable def posDefInvSqrt (R : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (posDefSqrt R)⁻¹

/-- Definitional formula for `posDefInvSqrt`. -/
theorem posDefInvSqrt_def (R : Matrix (Fin n) (Fin n) ℂ) :
    posDefInvSqrt R = (posDefSqrt R)⁻¹ := rfl

/-- `posDefSqrt R` is Hermitian whenever `R` is positive semidefinite. -/
theorem isHermitian_posDefSqrt {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) :
    (posDefSqrt R).IsHermitian := by
  rw [posDefSqrt_def, hR.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Matrix.IsHermitian,
    Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.diagonal_conjTranspose, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Squaring `posDefSqrt R` recovers `R` when `R` is positive semidefinite. -/
@[simp]
theorem posDefSqrt_mul_self {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosSemidef) :
    posDefSqrt R * posDefSqrt R = R := by
  rw [posDefSqrt_def, ← cfc_sqrt_eq_real_sqrt hR]
  exact CFC.sqrt_mul_sqrt_self R hR.nonneg

/-- `posDefSqrt R` is invertible when `R` is positive definite. -/
theorem isUnit_posDefSqrt {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef) :
    IsUnit (posDefSqrt R) := by
  have hdet : (posDefSqrt R).det * (posDefSqrt R).det = R.det := by
    rw [← Matrix.det_mul, posDefSqrt_mul_self hR.posSemidef]
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit fun h0 ↦ ?_)
  rw [h0, zero_mul] at hdet
  exact ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit).ne_zero hdet.symm

/-- $\mathbf{R}^{-1/2}\mathbf{R}^{1/2} = \mathbf{I}_n$ for positive-definite $\mathbf{R}$. -/
@[simp]
theorem posDefInvSqrt_mul_posDefSqrt {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef) :
    posDefInvSqrt R * posDefSqrt R = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_posDefSqrt hR))

/-- $\mathbf{R}^{1/2}\mathbf{R}^{-1/2} = \mathbf{I}_n$ for positive-definite $\mathbf{R}$. -/
@[simp]
theorem posDefSqrt_mul_posDefInvSqrt {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef) :
    posDefSqrt R * posDefInvSqrt R = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_posDefSqrt hR))

/-- `posDefSqrt R` is positive definite when `R` is positive definite. -/
theorem posDef_posDefSqrt {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef) :
    (posDefSqrt R).PosDef := by
  have hpsd : (posDefSqrt R).PosSemidef := by
    rw [posDefSqrt_def, ← cfc_sqrt_eq_real_sqrt hR.posSemidef, ← Matrix.nonneg_iff_posSemidef]
    exact CFC.sqrt_nonneg R
  refine (hpsd.posDef_iff_mulVec_injective).mpr fun x y hxy ↦ ?_
  have h1 := congrArg (posDefInvSqrt R *ᵥ ·) hxy
  simpa only [Matrix.mulVec_mulVec, posDefInvSqrt_mul_posDefSqrt hR, Matrix.one_mulVec] using h1

/-- `posDefInvSqrt R` is invertible when `R` is positive definite. -/
theorem isUnit_posDefInvSqrt {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef) :
    IsUnit (posDefInvSqrt R) :=
  ⟨⟨posDefInvSqrt R, posDefSqrt R, posDefInvSqrt_mul_posDefSqrt hR,
    posDefSqrt_mul_posDefInvSqrt hR⟩, rfl⟩

/-- `posDefInvSqrt R` is positive definite when `R` is positive definite. -/
theorem posDef_posDefInvSqrt {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef) :
    (posDefInvSqrt R).PosDef :=
  (posDef_posDefSqrt hR).inv

/-- `posDefInvSqrt R` is Hermitian when `R` is positive definite. -/
theorem isHermitian_posDefInvSqrt {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef) :
    (posDefInvSqrt R).IsHermitian :=
  (posDef_posDefInvSqrt hR).isHermitian

/-- $\mathbf{R}^{-1/2}\mathbf{R}^{-1/2} = \mathbf{R}^{-1}$ for positive-definite $\mathbf{R}$. -/
@[simp]
theorem posDefInvSqrt_mul_self {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef) :
    posDefInvSqrt R * posDefInvSqrt R = R⁻¹ := by
  have h1 : (posDefSqrt R * posDefSqrt R)⁻¹ =
      (posDefSqrt R)⁻¹ * (posDefSqrt R)⁻¹ :=
    Matrix.mul_inv_rev (posDefSqrt R) (posDefSqrt R)
  rw [posDefSqrt_mul_self hR.posSemidef] at h1
  exact h1.symm

/-- Whitened Gram identity $(\mathbf{R}^{-1/2}\mathbf{X})^H (\mathbf{R}^{-1/2}\mathbf{Y}) =
\mathbf{X}^H \mathbf{R}^{-1} \mathbf{Y}$. -/
theorem conjTranspose_posDefInvSqrt_mul {m k : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef)
    (X : Matrix (Fin n) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin k) ℂ) :
    (posDefInvSqrt R * X)ᴴ * (posDefInvSqrt R * Y) = Xᴴ * R⁻¹ * Y := by
  calc (posDefInvSqrt R * X)ᴴ * (posDefInvSqrt R * Y)
      = Xᴴ * ((posDefInvSqrt R)ᴴ * posDefInvSqrt R) * Y := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Xᴴ * (posDefInvSqrt R * posDefInvSqrt R) * Y := by
        rw [(isHermitian_posDefInvSqrt hR).eq]
    _ = Xᴴ * R⁻¹ * Y := by rw [posDefInvSqrt_mul_self hR]

/-- $\mathbf{R}^{-1/2}\mathbf{R}\mathbf{R}^{-1/2} = \mathbf{I}_n$ for positive-definite
$\mathbf{R}$. -/
@[simp]
theorem posDefInvSqrt_mul_self_mul_posDefInvSqrt {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef) :
    posDefInvSqrt R * R * posDefInvSqrt R = 1 := by
  calc posDefInvSqrt R * R * posDefInvSqrt R
      = posDefInvSqrt R * (posDefSqrt R * posDefSqrt R) * posDefInvSqrt R := by
        rw [posDefSqrt_mul_self hR.posSemidef]
    _ = (posDefInvSqrt R * posDefSqrt R) * (posDefSqrt R * posDefInvSqrt R) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [posDefInvSqrt_mul_posDefSqrt hR, posDefSqrt_mul_posDefInvSqrt hR, Matrix.mul_one]

/-- $\mathbf{R}^{1/2}\mathbf{R}^{-1}\mathbf{R}^{1/2} = \mathbf{I}_n$ for positive-definite
$\mathbf{R}$. -/
@[simp]
theorem posDefSqrt_mul_inv_mul_posDefSqrt {R : Matrix (Fin n) (Fin n) ℂ} (hR : R.PosDef) :
    posDefSqrt R * R⁻¹ * posDefSqrt R = 1 := by
  calc posDefSqrt R * R⁻¹ * posDefSqrt R
      = posDefSqrt R * (posDefInvSqrt R * posDefInvSqrt R) * posDefSqrt R := by
        rw [posDefInvSqrt_mul_self hR]
    _ = (posDefSqrt R * posDefInvSqrt R) * (posDefInvSqrt R * posDefSqrt R) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [posDefSqrt_mul_posDefInvSqrt hR, posDefInvSqrt_mul_posDefSqrt hR, Matrix.mul_one]

end Sqrt

/-! ### 2. Orthogonal projection onto column spaces -/

section Projectors

/-- Column-space orthogonal projector $\mathbf{P}_{\mathbf{X}} =
\mathbf{X}(\mathbf{X}^H \mathbf{X})^{-1}\mathbf{X}^H$. -/
noncomputable def orthoProj {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (Fin n) m ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  X * (Xᴴ * X)⁻¹ * Xᴴ

/-- Orthogonal complement projector $\mathbf{P}_{\mathbf{X}}^{\bot} =
\mathbf{I}_n - \mathbf{P}_{\mathbf{X}}$. -/
noncomputable def orthoProjPerp {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (Fin n) m ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 - orthoProj X

/-- Definitional formula for `orthoProj`. -/
theorem orthoProj_def {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (Fin n) m ℂ) :
    orthoProj X = X * (Xᴴ * X)⁻¹ * Xᴴ := rfl

/-- Definitional formula for `orthoProjPerp`. -/
theorem orthoProjPerp_def {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (Fin n) m ℂ) :
    orthoProjPerp X = 1 - orthoProj X := rfl

/-- If `X` has full column rank (`Function.Injective X.mulVec`), then `Xᴴ * X` is positive
definite. -/
private theorem posDef_conjTranspose_mul_self {n : ℕ} {m : Type*} [Fintype m]
    {X : Matrix (Fin n) m ℂ} (hX : Function.Injective X.mulVec) : (Xᴴ * X).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self X hX

/-- `orthoProj X` is Hermitian. -/
theorem isHermitian_orthoProj {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (Fin n) m ℂ) :
    (orthoProj X).IsHermitian := by
  have hG : (Xᴴ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  rw [orthoProj_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hG.inv.eq, Matrix.mul_assoc]

/-- `orthoProjPerp X` is Hermitian. -/
theorem isHermitian_orthoProjPerp {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (Fin n) m ℂ) :
    (orthoProjPerp X).IsHermitian :=
  Matrix.IsHermitian.sub Matrix.isHermitian_one (isHermitian_orthoProj X)

/-- `orthoProj X * X = X` whenever `X` has full column rank. -/
@[simp]
theorem orthoProj_mul_self_left {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix (Fin n) m ℂ} (hX : Function.Injective X.mulVec) : orthoProj X * X = X := by
  have hunit : IsUnit (Xᴴ * X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_conjTranspose_mul_self hX).isUnit
  calc orthoProj X * X
      = X * ((Xᴴ * X)⁻¹ * (Xᴴ * X)) := by rw [orthoProj_def]; simp only [Matrix.mul_assoc]
    _ = X := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]

/-- `Xᴴ * orthoProj X = Xᴴ` whenever `X` has full column rank. -/
@[simp]
theorem conjTranspose_mul_orthoProj {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix (Fin n) m ℂ} (hX : Function.Injective X.mulVec) : Xᴴ * orthoProj X = Xᴴ := by
  have h := congrArg Matrix.conjTranspose (orthoProj_mul_self_left hX)
  rwa [Matrix.conjTranspose_mul, (isHermitian_orthoProj X).eq] at h

/-- `orthoProjPerp X * X = 0` whenever `X` has full column rank. -/
@[simp]
theorem orthoProjPerp_mul_self_left {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix (Fin n) m ℂ} (hX : Function.Injective X.mulVec) : orthoProjPerp X * X = 0 := by
  rw [orthoProjPerp_def, Matrix.sub_mul, Matrix.one_mul, orthoProj_mul_self_left hX, sub_self]

/-- `Xᴴ * orthoProjPerp X = 0` whenever `X` has full column rank. -/
@[simp]
theorem conjTranspose_mul_orthoProjPerp {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix (Fin n) m ℂ} (hX : Function.Injective X.mulVec) : Xᴴ * orthoProjPerp X = 0 := by
  rw [orthoProjPerp_def, Matrix.mul_sub, Matrix.mul_one, conjTranspose_mul_orthoProj hX, sub_self]

/-- Idempotence of `orthoProj X` when `X` has full column rank. -/
@[simp]
theorem orthoProj_mul_self {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix (Fin n) m ℂ} (hX : Function.Injective X.mulVec) :
    orthoProj X * orthoProj X = orthoProj X := by
  calc orthoProj X * orthoProj X
      = (orthoProj X * X) * (Xᴴ * X)⁻¹ * Xᴴ := by rw [orthoProj_def]; simp only [Matrix.mul_assoc]
    _ = orthoProj X := by rw [orthoProj_mul_self_left hX, orthoProj_def]

/-- Idempotence of `orthoProjPerp X` when `X` has full column rank. -/
@[simp]
theorem orthoProjPerp_mul_self {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix (Fin n) m ℂ} (hX : Function.Injective X.mulVec) :
    orthoProjPerp X * orthoProjPerp X = orthoProjPerp X := by
  calc orthoProjPerp X * orthoProjPerp X
      = orthoProjPerp X * 1 - orthoProjPerp X * orthoProj X := by
        rw [orthoProjPerp_def, Matrix.mul_sub]
    _ = orthoProjPerp X := by
        rw [Matrix.mul_one, orthoProjPerp_def, Matrix.sub_mul, Matrix.one_mul,
          orthoProj_mul_self hX, sub_self, sub_zero]

/-- `orthoProj X` is positive semidefinite. -/
theorem posSemidef_orthoProj {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix (Fin n) m ℂ) :
    (orthoProj X).PosSemidef := by
  have hG : (Xᴴ * X)⁻¹.PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self X).inv
  simpa only [orthoProj_def] using hG.mul_mul_conjTranspose_same X

/-- `orthoProjPerp X` is positive semidefinite when `X` has full column rank. -/
theorem posSemidef_orthoProjPerp {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix (Fin n) m ℂ} (hX : Function.Injective X.mulVec) :
    (orthoProjPerp X).PosSemidef := by
  have h1 : (orthoProjPerp X)ᴴ * orthoProjPerp X = orthoProjPerp X := by
    rw [(isHermitian_orthoProjPerp X).eq, orthoProjPerp_mul_self hX]
  rw [← h1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Orthogonal least-squares residual factorization: for full-column-rank $\mathbf{X}$ and
$\hat{\mathbf{W}} = (\mathbf{X}^H \mathbf{X})^{-1}\mathbf{X}^H \mathbf{Z}$,
$$(\mathbf{Z} - \mathbf{X}\mathbf{W})^H (\mathbf{Z} - \mathbf{X}\mathbf{W}) =
\mathbf{Z}^H \mathbf{P}_{\mathbf{X}}^{\bot}\mathbf{Z} +
(\mathbf{W} - \hat{\mathbf{W}})^H (\mathbf{X}^H \mathbf{X})(\mathbf{W} - \hat{\mathbf{W}}).$$ -/
theorem conjTranspose_mul_sub_mul_self_eq {n m k : ℕ} {X : Matrix (Fin n) (Fin m) ℂ}
    (hX : Function.Injective X.mulVec) (Z : Matrix (Fin n) (Fin k) ℂ)
    (W : Matrix (Fin m) (Fin k) ℂ) :
    let W_hat := (Xᴴ * X)⁻¹ * Xᴴ * Z
    (Z - X * W)ᴴ * (Z - X * W) =
      Zᴴ * orthoProjPerp X * Z + (W - W_hat)ᴴ * (Xᴴ * X) * (W - W_hat) := by
  intro W_hat
  have hXW : X * W_hat = orthoProj X * Z := by
    dsimp only [W_hat, orthoProj]
    simp only [Matrix.mul_assoc]
  set E := X * (W - W_hat)
  have hres : Z - X * W = orthoProjPerp X * Z - E := by
    dsimp only [E]
    rw [orthoProjPerp_def, Matrix.sub_mul, Matrix.one_mul, ← hXW, Matrix.mul_sub]
    abel
  have hcross1 : (orthoProjPerp X * Z)ᴴ * E = 0 := by
    calc (orthoProjPerp X * Z)ᴴ * (X * (W - W_hat))
        = Zᴴ * ((orthoProjPerp X)ᴴ * X) * (W - W_hat) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [(isHermitian_orthoProjPerp X).eq, orthoProjPerp_mul_self_left hX,
            Matrix.mul_zero, Matrix.zero_mul]
  have hcross2 : Eᴴ * (orthoProjPerp X * Z) = 0 := by
    have h := congrArg Matrix.conjTranspose hcross1
    simpa [Matrix.conjTranspose_mul] using h
  have hquad1 : (orthoProjPerp X * Z)ᴴ * (orthoProjPerp X * Z) = Zᴴ * orthoProjPerp X * Z := by
    calc (orthoProjPerp X * Z)ᴴ * (orthoProjPerp X * Z)
        = Zᴴ * ((orthoProjPerp X)ᴴ * orthoProjPerp X) * Z := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Zᴴ * orthoProjPerp X * Z := by
          rw [(isHermitian_orthoProjPerp X).eq, orthoProjPerp_mul_self hX]
  have hquad2 : Eᴴ * E = (W - W_hat)ᴴ * (Xᴴ * X) * (W - W_hat) := by
    dsimp only [E]
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [hres, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    hcross1, hcross2, hquad1, hquad2]
  abel

/-! ### 3. Partitioned subspace projector decomposition on `Matrix.fromCols` -/

/-- `orthoProjPerp (Matrix.fromCols Φ Υ) * Φ = 0` and
`orthoProjPerp (Matrix.fromCols Φ Υ) * Υ = 0` when `Matrix.fromCols Φ Υ` has full column rank. -/
theorem orthoProjPerp_fromCols_mul_left {n p q : ℕ} {Φ : Matrix (Fin n) (Fin p) ℂ}
    {Υ : Matrix (Fin n) (Fin q) ℂ} (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) :
    orthoProjPerp (Matrix.fromCols Φ Υ) * Φ = 0 ∧
      orthoProjPerp (Matrix.fromCols Φ Υ) * Υ = 0 := by
  have hPB : orthoProjPerp (Matrix.fromCols Φ Υ) * Matrix.fromCols Φ Υ = 0 :=
    orthoProjPerp_mul_self_left hB
  constructor
  · ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun hPB i) (.inl j)
  · ext i j
    simpa [Matrix.mul_apply] using congrFun (congrFun hPB i) (.inr j)

private lemma injective_right_of_injective_fromCols {n p q : ℕ} {Φ : Matrix (Fin n) (Fin p) ℂ}
    {Υ : Matrix (Fin n) (Fin q) ℂ} (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) :
    Function.Injective Υ.mulVec := by
  intro u v huv
  have h1 : (Matrix.fromCols Φ Υ).mulVec (Sum.elim 0 u) =
      (Matrix.fromCols Φ Υ).mulVec (Sum.elim 0 v) := by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, huv]
  exact funext fun j ↦ congrFun (hB h1) (.inr j)

private lemma injective_orthoProjPerp_mul_of_injective_fromCols {n p q : ℕ}
    {Φ : Matrix (Fin n) (Fin p) ℂ} {Υ : Matrix (Fin n) (Fin q) ℂ}
    (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) :
    Function.Injective (orthoProjPerp Υ * Φ).mulVec := by
  intro u v huv
  have h0 : orthoProjPerp Υ *ᵥ (Φ *ᵥ (u - v)) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero]
    exact huv
  have hmem : Φ *ᵥ (u - v) = Υ *ᵥ ((Υᴴ * Υ)⁻¹ *ᵥ (Υᴴ *ᵥ (Φ *ᵥ (u - v)))) := by
    rw [orthoProjPerp_def, orthoProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h0
    exact h0
  let w : Fin q → ℂ := (Υᴴ * Υ)⁻¹ *ᵥ (Υᴴ *ᵥ (Φ *ᵥ (u - v)))
  have hB0 : (Matrix.fromCols Φ Υ).mulVec (Sum.elim (u - v) (-w)) =
      (Matrix.fromCols Φ Υ).mulVec 0 := by
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, Matrix.mulVec_neg, hmem,
      add_neg_cancel]
  have huv0 : u - v = 0 := funext fun j ↦ congrFun (hB hB0) (.inl j)
  exact sub_eq_zero.mp huv0

private lemma orthoProj_fromCols_eq_add {n p q : ℕ} {Φ : Matrix (Fin n) (Fin p) ℂ}
    {Υ : Matrix (Fin n) (Fin q) ℂ} (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec)
    (hΥ : Function.Injective Υ.mulVec)
    (hU : Function.Injective (orthoProjPerp Υ * Φ).mulVec) :
    orthoProj (Matrix.fromCols Φ Υ) = orthoProj Υ + orthoProj (orthoProjPerp Υ * Φ) := by
  let P1 := orthoProj Υ
  let Q1 := orthoProjPerp Υ
  let U := Q1 * Φ
  let P2 := orthoProj U
  let R := P1 + P2
  have hP1U : P1 * U = 0 := by
    have hPQ : P1 * Q1 = 0 := by
      change orthoProj Υ * (1 - orthoProj Υ) = 0
      rw [Matrix.mul_sub, Matrix.mul_one, orthoProj_mul_self hΥ, sub_self]
    calc P1 * U = (P1 * Q1) * Φ := (Matrix.mul_assoc P1 Q1 Φ).symm
      _ = 0 := by rw [hPQ, Matrix.zero_mul]
  have hP1P2 : P1 * P2 = 0 := by
    calc P1 * P2 = (P1 * U) * (Uᴴ * U)⁻¹ * Uᴴ := by
          change P1 * (U * (Uᴴ * U)⁻¹ * Uᴴ) = _
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP1U, Matrix.zero_mul, Matrix.zero_mul]
  have hP2P1 : P2 * P1 = 0 := by
    have h := congrArg Matrix.conjTranspose hP1P2
    rw [Matrix.conjTranspose_mul, (isHermitian_orthoProj Υ).eq,
      (isHermitian_orthoProj U).eq, conjTranspose_zero] at h
    exact h
  have hR_herm : R.IsHermitian :=
    Matrix.IsHermitian.add (isHermitian_orthoProj Υ) (isHermitian_orthoProj U)
  have hP2_Q1 : P2 * Q1 = P2 := by
    have hQ1sq : Q1ᴴ * Q1 = Q1 := by
      rw [(isHermitian_orthoProjPerp Υ).eq]; exact orthoProjPerp_mul_self hΥ
    calc P2 * Q1 = U * (Uᴴ * U)⁻¹ * (Φᴴ * Q1ᴴ) * Q1 := by
          change U * (Uᴴ * U)⁻¹ * (Q1 * Φ)ᴴ * Q1 = _
          rw [Matrix.conjTranspose_mul]
      _ = U * (Uᴴ * U)⁻¹ * (Φᴴ * (Q1ᴴ * Q1)) := by simp only [Matrix.mul_assoc]
      _ = U * (Uᴴ * U)⁻¹ * (Φᴴ * Q1ᴴ) := by rw [hQ1sq, (isHermitian_orthoProjPerp Υ).eq]
      _ = P2 := by
          change _ = U * (Uᴴ * U)⁻¹ * (Q1 * Φ)ᴴ
          rw [Matrix.conjTranspose_mul]
  have hRΦ : R * Φ = Φ := by
    have hP2Φ : P2 * Φ = Q1 * Φ := by
      calc P2 * Φ = (P2 * Q1) * Φ := by rw [hP2_Q1]
        _ = orthoProj (orthoProjPerp Υ * Φ) * (orthoProjPerp Υ * Φ) := Matrix.mul_assoc P2 Q1 Φ
        _ = Q1 * Φ := orthoProj_mul_self_left hU
    calc R * Φ = P1 * Φ + P2 * Φ := Matrix.add_mul P1 P2 Φ
      _ = P1 * Φ + Q1 * Φ := by rw [hP2Φ]
      _ = (P1 + Q1) * Φ := (Matrix.add_mul P1 Q1 Φ).symm
      _ = Φ := by
          have hPQ : P1 + Q1 = 1 := add_sub_cancel (orthoProj Υ) 1
          rw [hPQ, Matrix.one_mul]
  have hRΥ : R * Υ = Υ := by
    have hP2Υ : P2 * Υ = 0 := by
      calc P2 * Υ = (P2 * Q1) * Υ := by rw [hP2_Q1]
        _ = P2 * (Q1 * Υ) := Matrix.mul_assoc P2 Q1 Υ
        _ = 0 := by rw [orthoProjPerp_mul_self_left hΥ, Matrix.mul_zero]
    calc R * Υ = P1 * Υ + P2 * Υ := Matrix.add_mul P1 P2 Υ
      _ = Υ := by rw [orthoProj_mul_self_left hΥ, hP2Υ, add_zero]
  let B := Matrix.fromCols Φ Υ
  have hRB : R * B = B := by
    ext i j
    cases j with
    | inl j => simpa [B, Matrix.mul_apply] using congrFun (congrFun hRΦ i) j
    | inr j => simpa [B, Matrix.mul_apply] using congrFun (congrFun hRΥ i) j
  let M2 := (Uᴴ * U)⁻¹ * Uᴴ
  let M1 := (Υᴴ * Υ)⁻¹ * Υᴴ - (Υᴴ * Υ)⁻¹ * Υᴴ * Φ * M2
  have hP2_eq : P2 = Φ * M2 - Υ * ((Υᴴ * Υ)⁻¹ * Υᴴ * Φ * M2) := by
    calc P2 = U * M2 := Matrix.mul_assoc U (Uᴴ * U)⁻¹ Uᴴ
      _ = (Φ - Υ * ((Υᴴ * Υ)⁻¹ * Υᴴ * Φ)) * M2 := by
        change (1 - Υ * (Υᴴ * Υ)⁻¹ * Υᴴ) * Φ * M2 = _
        rw [Matrix.sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Φ * M2 - Υ * ((Υᴴ * Υ)⁻¹ * Υᴴ * Φ * M2) := by
        rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]
  have hR_factor : R = B * Matrix.fromRows M2 M1 := by
    calc R = Φ * M2 + Υ * M1 := by
          change orthoProj Υ + P2 = _
          rw [orthoProj_def, hP2_eq]
          dsimp only [M1]
          rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]; abel
      _ = B * Matrix.fromRows M2 M1 := (Matrix.fromCols_mul_fromRows Φ Υ M2 M1).symm
  let PB := orthoProj (Matrix.fromCols Φ Υ)
  have hPB_R : PB * R = R := by
    have hunit : IsUnit (Bᴴ * B).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.PosDef.conjTranspose_mul_self (Matrix.fromCols Φ Υ) hB).isUnit
    calc PB * R = (B * (Bᴴ * B)⁻¹ * Bᴴ) * (B * Matrix.fromRows M2 M1) := by
          dsimp only [PB]
          rw [hR_factor, orthoProj_def]
      _ = B * ((Bᴴ * B)⁻¹ * (Bᴴ * B)) * Matrix.fromRows M2 M1 := by simp only [Matrix.mul_assoc]
      _ = B * Matrix.fromRows M2 M1 := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
      _ = R := hR_factor.symm
  have hR_PB : R * PB = PB := by
    dsimp only [PB]
    calc R * orthoProj (Matrix.fromCols Φ Υ) = (R * B) * (Bᴴ * B)⁻¹ * Bᴴ := by
          dsimp only [B]; rw [orthoProj_def]; simp only [Matrix.mul_assoc]
      _ = orthoProj (Matrix.fromCols Φ Υ) := by dsimp only [B]; rw [hRB, orthoProj_def]
  calc PB = PBᴴ := (isHermitian_orthoProj (Matrix.fromCols Φ Υ)).eq.symm
    _ = (R * PB)ᴴ := by rw [hR_PB]
    _ = PBᴴ * Rᴴ := Matrix.conjTranspose_mul R PB
    _ = PB * R := by rw [(isHermitian_orthoProj (Matrix.fromCols Φ Υ)).eq, hR_herm.eq]
    _ = R := hPB_R

/-- **Partitioned subspace projector decomposition**: when `B = Matrix.fromCols Φ Υ` has full
column rank, the orthogonal projector onto `range(B)⊥` decomposes as
$$\mathbf{P}_{[\mathbf{\Phi}, \mathbf{\Upsilon}]}^{\bot} =
\mathbf{P}_{\mathbf{\Upsilon}}^{\bot} -
\mathbf{P}_{\mathbf{P}_{\mathbf{\Upsilon}}^{\bot}\mathbf{\Phi}},$$
and $\mathbf{\Phi}^H \mathbf{P}_{\mathbf{\Upsilon}}^{\bot}\mathbf{\Phi}$ is positive definite. -/
theorem orthoProjPerp_fromCols_eq_sub {n p q : ℕ} {Φ : Matrix (Fin n) (Fin p) ℂ}
    {Υ : Matrix (Fin n) (Fin q) ℂ} (hB : Function.Injective (Matrix.fromCols Φ Υ).mulVec) :
    (Φᴴ * orthoProjPerp Υ * Φ).PosDef ∧
      orthoProjPerp (Matrix.fromCols Φ Υ) =
        orthoProjPerp Υ - orthoProj (orthoProjPerp Υ * Φ) := by
  have hΥ := injective_right_of_injective_fromCols hB
  have hU := injective_orthoProjPerp_mul_of_injective_fromCols hB
  have hS_pos : (Φᴴ * orthoProjPerp Υ * Φ).PosDef := by
    have heq : Φᴴ * orthoProjPerp Υ * Φ = (orthoProjPerp Υ * Φ)ᴴ * (orthoProjPerp Υ * Φ) := by
      calc Φᴴ * orthoProjPerp Υ * Φ
          = Φᴴ * ((orthoProjPerp Υ)ᴴ * orthoProjPerp Υ) * Φ := by
            rw [(isHermitian_orthoProjPerp Υ).eq, orthoProjPerp_mul_self hΥ]
        _ = (orthoProjPerp Υ * Φ)ᴴ * (orthoProjPerp Υ * Φ) := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [heq]
    exact posDef_conjTranspose_mul_self hU
  refine ⟨hS_pos, ?_⟩
  rw [orthoProjPerp_def, orthoProj_fromCols_eq_add hB hΥ hU, orthoProjPerp_def]
  abel

end Projectors

end Papers.arxiv_2504_13235
