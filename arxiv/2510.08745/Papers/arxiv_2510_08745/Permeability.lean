module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timir Karmakar, Amrita Mandal, "Intelligent
   backpropagated neural networks application on Couette-Poiseuille flow of variable viscosity
   in a composite porous channel filled with an anisotropic porous layer", arXiv:2510.08745
   (v1), https://arxiv.org/abs/2510.08745v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NthRoot
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anisotropic Permeability Tensor, Matrix Roots, and Channel Geometry

Formalization of the second-rank anisotropic permeability tensor `\overline{\mathbf{K}}`, its
orthogonal spectral diagonalization, positive definiteness, unique principal positive semidefinite
square root via Horn and Johnson's `m`-th root theorem, explicit inverse and inverse-square-root
tensors `\overline{\mathbf{K}}^{-1}` and `\overline{\mathbf{K}}^{-1/2}`, anisotropy coefficients
`K, a, b, c, d`, and the composite parallel-plate porous channel configuration with its benchmark
parameter regimes from Section 2, Section 3, and
Section 6 of Karmakar and Mandal (`arXiv:2510.08745v1`).

## Main declarations
- `rotMatrix`, `rotMatrix_transpose_mul_self`, `rotMatrix_mul_transpose_self`,
  `det_rotMatrix`, `rotMatrix_mem_orthogonalGroup`: Planar rotation matrix aligning the horizontal
  coordinate axis with the principal permeability axis of `K₂` at orientation angle `φ`.
- `permeabilityTensor`, `permeabilityTensor_isHermitian`,
  `permeabilityTensor_eq_rot_mul_diagonal`, `det_permeabilityTensor`, `trace_permeabilityTensor`,
  `permeabilityTensor_posSemidef`, `permeabilityTensor_posDef`: Symmetric second-rank anisotropic
  permeability tensor `\overline{\mathbf{K}}`, its orthogonal spectral
  decomposition `R(φ) diag(K₂, K₁) R(φ)ᵀ`, eigenvalues `K₁, K₂`, determinant `K₁ K₂`, and
  positive (semi)definiteness.
- `horn_johnson_nthRoot`, `horn_johnson_nthRoot_posDef`, `sqrtPermeabilityTensor`,
  `invPermeabilityTensor`, `invSqrtPermeabilityTensor`: Horn and Johnson's `m`-th root theorem
  instantiated via `Matrix.PosDef.existsUnique_posSemidef_pow_eq`, together with
  closed-form formulas and algebraic/positivity identities for `\overline{\mathbf{K}}^{1/2}`,
  `\overline{\mathbf{K}}^{-1}`, and `\overline{\mathbf{K}}^{-1/2}`.
- `anisotropyRatio`, `anisotropyA`, `anisotropyB`, `anisotropyC`, `anisotropyD`,
  `invPermeabilityTensor_mulVec_horiz`, `invSqrtPermeabilityTensor_mulVec_horiz`: Anisotropy
  parameters `K = K₁ / K₂`, `a`, `b`, `c`, `d` and exact action of `\overline{\mathbf{K}}^{-1}` and
  `\overline{\mathbf{K}}^{-1/2}` on unidirectional velocity vectors `(u_p, 0)ᵀ`.
- `CompositePorousChannel`, `InBenchmarkRegime`, `table2Case`, `anisotropicOffAxisChannel`:
  Physical composite channel carrier, dimensionless projections (`Da`, `ε`, `M`, `F`, `Q`, `f`,
  `U`), Table 1 parameter bounds, and concrete instantiations across all
  Table 2 scenarios.

## Source correspondence
- Eq. (5): `permeabilityTensor`, `permeabilityTensor_def`, `permeabilityTensor_apply`,
  `permeabilityTensor_eq_rot_mul_diagonal`, `det_permeabilityTensor`, `permeabilityTensor_posDef`.
- Theorem 1: `horn_johnson_nthRoot`, `horn_johnson_nthRoot_posDef`,
  `sqrtPermeabilityTensor`, `permeabilityTensor_nthRoot_two_eq`, `invSqrtPermeabilityTensor`.
- Eqs. (14)–(15) anisotropy definitions: `anisotropyRatio`, `anisotropyA`,
  `anisotropyB`, `anisotropyC`, `anisotropyD`, `invPermeabilityTensor_mulVec_horiz`,
  `invSqrtPermeabilityTensor_mulVec_horiz`.
- Eqs. (18)–(20) & Fig. 1: `CompositePorousChannel` and its
  dimensionless projections.
- Table 1 & Table 2: `InBenchmarkRegime`, `table2Case`,
  `table2Case_inBenchmarkRegime`.

## Formalization Notes
None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_08745

/-! ### Planar Orthogonal Rotation and Anisotropic Permeability Tensor -/

/-- Planar rotation matrix `R(φ)` mapping standard coordinate axes to the principal permeability
axes `(K₂, K₁)` at orientation angle `φ`. -/
@[expose]
noncomputable def rotMatrix (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos φ else -Real.sin φ)
    else (if j = 0 then Real.sin φ else Real.cos φ)

/-- Definitional unfolding lemma for `rotMatrix`. -/
theorem rotMatrix_def (φ : ℝ) :
    rotMatrix φ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then Real.cos φ else -Real.sin φ)
        else (if j = 0 then Real.sin φ else Real.cos φ) :=
  rfl

@[simp, grind =]
theorem rotMatrix_apply (φ : ℝ) (i j : Fin 2) :
    rotMatrix φ i j =
      if i = 0 then (if j = 0 then Real.cos φ else -Real.sin φ)
      else (if j = 0 then Real.sin φ else Real.cos φ) :=
  rfl

/-- Orthogonality relation `R(φ)ᵀ * R(φ) = 1`. -/
theorem rotMatrix_transpose_mul_self (φ : ℝ) :
    (rotMatrix φ)ᵀ * rotMatrix φ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq φ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq φ

/-- Orthogonality relation `R(φ) * R(φ)ᵀ = 1`. -/
theorem rotMatrix_mul_transpose_self (φ : ℝ) :
    rotMatrix φ * (rotMatrix φ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq φ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq φ

/-- Determinant identity `det R(φ) = 1`. -/
@[simp]
theorem det_rotMatrix (φ : ℝ) : (rotMatrix φ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [rotMatrix_apply]
  linear_combination Real.cos_sq_add_sin_sq φ

/-- Membership of `rotMatrix φ` in the real orthogonal group `O(2)`. -/
theorem rotMatrix_mem_orthogonalGroup (φ : ℝ) :
    rotMatrix φ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  exact rotMatrix_transpose_mul_self φ

/-- Second-rank anisotropic permeability tensor `\overline{\mathbf{K}}` with principal
permeabilities `K₁, K₂` and orientation angle `φ` between the horizontal axis and the
`K₂`-principal axis. -/
@[expose]
noncomputable def permeabilityTensor (K₁ K₂ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      (if j = 0 then K₁ * Real.sin φ ^ 2 + K₂ * Real.cos φ ^ 2
       else (K₂ - K₁) * Real.sin φ * Real.cos φ)
    else
      (if j = 0 then (K₂ - K₁) * Real.sin φ * Real.cos φ
       else K₂ * Real.sin φ ^ 2 + K₁ * Real.cos φ ^ 2)

/-- Definitional unfolding lemma for `permeabilityTensor`. -/
theorem permeabilityTensor_def (K₁ K₂ φ : ℝ) :
    permeabilityTensor K₁ K₂ φ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          (if j = 0 then K₁ * Real.sin φ ^ 2 + K₂ * Real.cos φ ^ 2
           else (K₂ - K₁) * Real.sin φ * Real.cos φ)
        else
          (if j = 0 then (K₂ - K₁) * Real.sin φ * Real.cos φ
           else K₂ * Real.sin φ ^ 2 + K₁ * Real.cos φ ^ 2) :=
  rfl

@[simp, grind =]
theorem permeabilityTensor_apply (K₁ K₂ φ : ℝ) (i j : Fin 2) :
    permeabilityTensor K₁ K₂ φ i j =
      if i = 0 then
        (if j = 0 then K₁ * Real.sin φ ^ 2 + K₂ * Real.cos φ ^ 2
         else (K₂ - K₁) * Real.sin φ * Real.cos φ)
      else
        (if j = 0 then (K₂ - K₁) * Real.sin φ * Real.cos φ
         else K₂ * Real.sin φ ^ 2 + K₁ * Real.cos φ ^ 2) :=
  rfl

/-- Symmetry of the anisotropic permeability tensor
`\overline{\mathbf{K}}ᵀ = \overline{\mathbf{K}}`. -/
theorem permeabilityTensor_transpose (K₁ K₂ φ : ℝ) :
    (permeabilityTensor K₁ K₂ φ)ᵀ = permeabilityTensor K₁ K₂ φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Hermitian symmetry of the real anisotropic permeability tensor `\overline{\mathbf{K}}`. -/
theorem permeabilityTensor_isHermitian (K₁ K₂ φ : ℝ) :
    (permeabilityTensor K₁ K₂ φ).IsHermitian :=
  permeabilityTensor_transpose K₁ K₂ φ

/-- Orthogonal spectral factorization
`\overline{\mathbf{K}} = R(φ) * \mathrm{diag}(K₂, K₁) * R(φ)ᵀ`. -/
theorem permeabilityTensor_eq_rot_mul_diagonal (K₁ K₂ φ : ℝ) :
    permeabilityTensor K₁ K₂ φ =
      rotMatrix φ * Matrix.diagonal ![K₂, K₁] * (rotMatrix φ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> ring

/-- Determinant identity `det \overline{\mathbf{K}} = K₁ * K₂`. -/
@[simp]
theorem det_permeabilityTensor (K₁ K₂ φ : ℝ) :
    (permeabilityTensor K₁ K₂ φ).det = K₁ * K₂ := by
  rw [permeabilityTensor_eq_rot_mul_diagonal, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_rotMatrix, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Trace identity `\mathrm{tr}(\overline{\mathbf{K}}) = K₁ + K₂`. -/
@[simp]
theorem trace_permeabilityTensor (K₁ K₂ φ : ℝ) :
    (permeabilityTensor K₁ K₂ φ).trace = K₁ + K₂ := by
  rw [Matrix.trace, Fin.sum_univ_two]
  change (K₁ * Real.sin φ ^ 2 + K₂ * Real.cos φ ^ 2) +
    (K₂ * Real.sin φ ^ 2 + K₁ * Real.cos φ ^ 2) = K₁ + K₂
  linear_combination K₁ * Real.sin_sq_add_cos_sq φ + K₂ * Real.cos_sq_add_sin_sq φ

/-- Action of `\overline{\mathbf{K}}` on the principal eigenvector `(cos φ, sin φ)ᵀ` with
eigenvalue `K₂`. -/
theorem permeabilityTensor_mulVec_principalTwo (K₁ K₂ φ : ℝ) :
    permeabilityTensor K₁ K₂ φ *ᵥ ![Real.cos φ, Real.sin φ] =
      K₂ • ![Real.cos φ, Real.sin φ] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination K₂ * Real.cos φ * Real.cos_sq_add_sin_sq φ
  · linear_combination K₂ * Real.sin φ * Real.sin_sq_add_cos_sq φ

/-- Action of `\overline{\mathbf{K}}` on the principal eigenvector `(-sin φ, cos φ)ᵀ` with
eigenvalue `K₁`. -/
theorem permeabilityTensor_mulVec_principalOne (K₁ K₂ φ : ℝ) :
    permeabilityTensor K₁ K₂ φ *ᵥ ![-Real.sin φ, Real.cos φ] =
      K₁ • ![-Real.sin φ, Real.cos φ] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination -K₁ * Real.sin φ * Real.sin_sq_add_cos_sq φ
  · linear_combination K₁ * Real.cos φ * Real.sin_sq_add_cos_sq φ

/-- Positive semidefiniteness of `\overline{\mathbf{K}}` whenever `0 ≤ K₁` and `0 ≤ K₂`. -/
theorem permeabilityTensor_posSemidef {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (φ : ℝ) :
    (permeabilityTensor K₁ K₂ φ).PosSemidef := by
  rw [permeabilityTensor_eq_rot_mul_diagonal]
  have hdiag : (Matrix.diagonal ![K₂, K₁]).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> simp [hK₁, hK₂]
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same (rotMatrix φ)

/-- Strict positive definiteness of `\overline{\mathbf{K}}` whenever `0 < K₁` and `0 < K₂`. -/
theorem permeabilityTensor_posDef {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (φ : ℝ) :
    (permeabilityTensor K₁ K₂ φ).PosDef := by
  rw [permeabilityTensor_eq_rot_mul_diagonal]
  have hdiag : (Matrix.diagonal ![K₂, K₁]).PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> simp [hK₁, hK₂]
  have hinj : Function.Injective (rotMatrix φ)ᵀ.mulVec := by
    refine Function.LeftInverse.injective (g := (rotMatrix φ).mulVec) fun v ↦ ?_
    rw [Matrix.mulVec_mulVec, rotMatrix_mul_transpose_self, Matrix.one_mulVec]
  have hconj := hdiag.conjTranspose_mul_mul_same hinj
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using hconj

/-- Algebraic multiplication law for two permeability tensors sharing the orientation angle `φ`:
`\overline{\mathbf{K}}(K₁, K₂, φ) * \overline{\mathbf{K}}(L₁, L₂, φ) =
\overline{\mathbf{K}}(K₁ L₁, K₂ L₂, φ)`. -/
theorem permeabilityTensor_mul_permeabilityTensor (K₁ K₂ L₁ L₂ φ : ℝ) :
    permeabilityTensor K₁ K₂ φ * permeabilityTensor L₁ L₂ φ =
      permeabilityTensor (K₁ * L₁) (K₂ * L₂) φ := by
  rw [permeabilityTensor_eq_rot_mul_diagonal K₁ K₂ φ,
    permeabilityTensor_eq_rot_mul_diagonal L₁ L₂ φ,
    permeabilityTensor_eq_rot_mul_diagonal (K₁ * L₁) (K₂ * L₂) φ]
  have hassoc :
      rotMatrix φ * Matrix.diagonal ![K₂, K₁] * (rotMatrix φ)ᵀ *
        (rotMatrix φ * Matrix.diagonal ![L₂, L₁] * (rotMatrix φ)ᵀ) =
      rotMatrix φ * (Matrix.diagonal ![K₂, K₁] * ((rotMatrix φ)ᵀ * rotMatrix φ) *
        Matrix.diagonal ![L₂, L₁]) * (rotMatrix φ)ᵀ := by
    simp only [Matrix.mul_assoc]
  have hdiag :
      Matrix.diagonal ![K₂, K₁] * Matrix.diagonal ![L₂, L₁] =
        Matrix.diagonal ![K₂ * L₂, K₁ * L₁] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal]
  rw [hassoc, rotMatrix_transpose_mul_self, Matrix.mul_one, hdiag]

/-! ### Horn–Johnson Matrix `m`-th Root Theorem and Tensor Roots / Inverses -/

section
open scoped ComplexOrder

/-- **Horn and Johnson's Matrix `m`-th Root Theorem** (Theorem 1): For any `n × n`
Hermitian positive definite matrix `A` over `𝕜` (`[RCLike 𝕜]`, covering both `ℂ` and `ℝ`) and
any integer `m ≥ 2`, there exists a unique Hermitian positive semidefinite matrix `B` satisfying
`B ^ m = A`. -/
theorem horn_johnson_nthRoot {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) {m : ℕ} (hm : 2 ≤ m) :
    ∃! B : Matrix n n 𝕜, B.PosSemidef ∧ B ^ m = A :=
  Matrix.PosDef.existsUnique_posSemidef_pow_eq hA hm

/-- Positive-definite strengthening of Horn and Johnson's `m`-th root theorem: every Hermitian
positive semidefinite `m`-th root (`m ≥ 2`) of a Hermitian positive definite matrix `A` over `𝕜`
(`[RCLike 𝕜]`) is strictly positive definite. -/
theorem horn_johnson_nthRoot_posDef {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) {m : ℕ} (hm : 2 ≤ m) :
    ∃! B : Matrix n n 𝕜, B.PosDef ∧ B ^ m = A :=
  Matrix.PosDef.existsUnique_posDef_pow_eq hA (Nat.le_of_succ_le hm)

end

/-- Closed-form principal square root `\overline{\mathbf{K}}^{1/2}` of the anisotropic permeability
tensor. -/
@[expose]
noncomputable def sqrtPermeabilityTensor (K₁ K₂ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  permeabilityTensor (Real.sqrt K₁) (Real.sqrt K₂) φ

/-- Definitional unfolding lemma for `sqrtPermeabilityTensor`. -/
theorem sqrtPermeabilityTensor_def (K₁ K₂ φ : ℝ) :
    sqrtPermeabilityTensor K₁ K₂ φ = permeabilityTensor (Real.sqrt K₁) (Real.sqrt K₂) φ :=
  rfl

/-- Closed-form inverse permeability tensor `\overline{\mathbf{K}}^{-1}`. -/
@[expose]
noncomputable def invPermeabilityTensor (K₁ K₂ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  permeabilityTensor K₁⁻¹ K₂⁻¹ φ

/-- Definitional unfolding lemma for `invPermeabilityTensor`. -/
theorem invPermeabilityTensor_def (K₁ K₂ φ : ℝ) :
    invPermeabilityTensor K₁ K₂ φ = permeabilityTensor K₁⁻¹ K₂⁻¹ φ :=
  rfl

/-- Closed-form inverse square-root permeability tensor `\overline{\mathbf{K}}^{-1/2}`. -/
@[expose]
noncomputable def invSqrtPermeabilityTensor (K₁ K₂ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  permeabilityTensor (Real.sqrt K₁)⁻¹ (Real.sqrt K₂)⁻¹ φ

/-- Definitional unfolding lemma for `invSqrtPermeabilityTensor`. -/
theorem invSqrtPermeabilityTensor_def (K₁ K₂ φ : ℝ) :
    invSqrtPermeabilityTensor K₁ K₂ φ =
      permeabilityTensor (Real.sqrt K₁)⁻¹ (Real.sqrt K₂)⁻¹ φ :=
  rfl

/-- Squaring `sqrtPermeabilityTensor K₁ K₂ φ` recovers `permeabilityTensor K₁ K₂ φ` whenever
`0 ≤ K₁` and `0 ≤ K₂`. -/
theorem sqrtPermeabilityTensor_sq {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (φ : ℝ) :
    sqrtPermeabilityTensor K₁ K₂ φ ^ 2 = permeabilityTensor K₁ K₂ φ := by
  rw [sqrtPermeabilityTensor_def, sq, permeabilityTensor_mul_permeabilityTensor,
    Real.mul_self_sqrt hK₁, Real.mul_self_sqrt hK₂]

/-- Strict positive definiteness of `\overline{\mathbf{K}}^{1/2}` for `0 < K₁` and `0 < K₂`. -/
theorem sqrtPermeabilityTensor_posDef {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (φ : ℝ) :
    (sqrtPermeabilityTensor K₁ K₂ φ).PosDef :=
  permeabilityTensor_posDef (Real.sqrt_pos.mpr hK₁) (Real.sqrt_pos.mpr hK₂) φ

/-- Identification of the unique Horn–Johnson square root of `\overline{\mathbf{K}}` with
`sqrtPermeabilityTensor K₁ K₂ φ`. -/
theorem permeabilityTensor_nthRoot_two_eq {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (φ : ℝ) :
    (permeabilityTensor_posDef hK₁ hK₂ φ).posSemidef.nthRoot 2 =
      sqrtPermeabilityTensor K₁ K₂ φ := by
  refine ((permeabilityTensor_posDef hK₁ hK₂ φ).posSemidef.eq_nthRoot_of_pow_eq
    (sqrtPermeabilityTensor_posDef hK₁ hK₂ φ).posSemidef (by decide)
    (sqrtPermeabilityTensor_sq hK₁.le hK₂.le φ)).symm

/-- Right inverse identity `\overline{\mathbf{K}} * \overline{\mathbf{K}}^{-1} = 1` for nonzero
principal permeabilities `K₁, K₂ ≠ 0`. -/
theorem permeabilityTensor_mul_inv {K₁ K₂ : ℝ} (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) (φ : ℝ) :
    permeabilityTensor K₁ K₂ φ * invPermeabilityTensor K₁ K₂ φ = 1 := by
  rw [invPermeabilityTensor_def, permeabilityTensor_mul_permeabilityTensor,
    mul_inv_cancel₀ hK₁, mul_inv_cancel₀ hK₂, permeabilityTensor_eq_rot_mul_diagonal]
  have hdiag : Matrix.diagonal ![(1 : ℝ), 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  rw [hdiag, Matrix.mul_one, rotMatrix_mul_transpose_self]

/-- Matrix inverse formula `(permeabilityTensor K₁ K₂ φ)⁻¹ = invPermeabilityTensor K₁ K₂ φ`. -/
theorem permeabilityTensor_inv_eq {K₁ K₂ : ℝ} (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) (φ : ℝ) :
    (permeabilityTensor K₁ K₂ φ)⁻¹ = invPermeabilityTensor K₁ K₂ φ :=
  Matrix.inv_eq_right_inv (permeabilityTensor_mul_inv hK₁ hK₂ φ)

/-- Right inverse identity `\overline{\mathbf{K}}^{1/2} * \overline{\mathbf{K}}^{-1/2} = 1` for
`0 < K₁` and `0 < K₂`. -/
theorem sqrtPermeabilityTensor_mul_invSqrt {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (φ : ℝ) :
    sqrtPermeabilityTensor K₁ K₂ φ * invSqrtPermeabilityTensor K₁ K₂ φ = 1 :=
  permeabilityTensor_mul_inv (Real.sqrt_pos.mpr hK₁).ne' (Real.sqrt_pos.mpr hK₂).ne' φ

/-- Matrix inverse formula
`(sqrtPermeabilityTensor K₁ K₂ φ)⁻¹ = invSqrtPermeabilityTensor K₁ K₂ φ`. -/
theorem sqrtPermeabilityTensor_inv_eq {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (φ : ℝ) :
    (sqrtPermeabilityTensor K₁ K₂ φ)⁻¹ = invSqrtPermeabilityTensor K₁ K₂ φ :=
  Matrix.inv_eq_right_inv (sqrtPermeabilityTensor_mul_invSqrt hK₁ hK₂ φ)

/-- Squaring `\overline{\mathbf{K}}^{-1/2}` yields `\overline{\mathbf{K}}^{-1}` whenever
`0 ≤ K₁` and `0 ≤ K₂`. -/
theorem invSqrtPermeabilityTensor_sq {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (φ : ℝ) :
    invSqrtPermeabilityTensor K₁ K₂ φ ^ 2 = invPermeabilityTensor K₁ K₂ φ := by
  rw [invSqrtPermeabilityTensor_def, invPermeabilityTensor_def, sq,
    permeabilityTensor_mul_permeabilityTensor, ← mul_inv, Real.mul_self_sqrt hK₁, ← mul_inv,
    Real.mul_self_sqrt hK₂]

/-- Strict positive definiteness of `\overline{\mathbf{K}}^{-1/2}` for `0 < K₁` and `0 < K₂`. -/
theorem invSqrtPermeabilityTensor_posDef {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (φ : ℝ) :
    (invSqrtPermeabilityTensor K₁ K₂ φ).PosDef :=
  permeabilityTensor_posDef
    (inv_pos.mpr (Real.sqrt_pos.mpr hK₁))
    (inv_pos.mpr (Real.sqrt_pos.mpr hK₂)) φ

/-! ### Anisotropy Parameters and Unidirectional Momentum Projections -/

/-- Anisotropic permeability ratio `K = K₁ / K₂`. -/
@[expose]
noncomputable def anisotropyRatio (K₁ K₂ : ℝ) : ℝ := K₁ / K₂

/-- Definitional unfolding lemma for `anisotropyRatio`. -/
theorem anisotropyRatio_def (K₁ K₂ : ℝ) : anisotropyRatio K₁ K₂ = K₁ / K₂ := rfl

/-- Axial Darcy anisotropy parameter `a = sin² φ + K cos² φ`. -/
@[expose]
noncomputable def anisotropyA (K φ : ℝ) : ℝ :=
  Real.sin φ ^ 2 + K * Real.cos φ ^ 2

/-- Definitional unfolding lemma for `anisotropyA`. -/
theorem anisotropyA_def (K φ : ℝ) :
    anisotropyA K φ = Real.sin φ ^ 2 + K * Real.cos φ ^ 2 :=
  rfl

/-- Axial Forchheimer anisotropy parameter `b = sin² φ + √K cos² φ`. -/
@[expose]
noncomputable def anisotropyB (K φ : ℝ) : ℝ :=
  Real.sin φ ^ 2 + Real.sqrt K * Real.cos φ ^ 2

/-- Definitional unfolding lemma for `anisotropyB`. -/
theorem anisotropyB_def (K φ : ℝ) :
    anisotropyB K φ = Real.sin φ ^ 2 + Real.sqrt K * Real.cos φ ^ 2 :=
  rfl

/-- Transverse Darcy coupling parameter `c = (K - 1) sin φ cos φ`. -/
@[expose]
noncomputable def anisotropyC (K φ : ℝ) : ℝ :=
  (K - 1) * Real.sin φ * Real.cos φ

/-- Definitional unfolding lemma for `anisotropyC`. -/
theorem anisotropyC_def (K φ : ℝ) :
    anisotropyC K φ = (K - 1) * Real.sin φ * Real.cos φ :=
  rfl

/-- Transverse Forchheimer coupling parameter `d = (√K - 1) sin φ cos φ`. -/
@[expose]
noncomputable def anisotropyD (K φ : ℝ) : ℝ :=
  (Real.sqrt K - 1) * Real.sin φ * Real.cos φ

/-- Definitional unfolding lemma for `anisotropyD`. -/
theorem anisotropyD_def (K φ : ℝ) :
    anisotropyD K φ = (Real.sqrt K - 1) * Real.sin φ * Real.cos φ :=
  rfl

/-- Lower bound `min 1 K ≤ a` and strict positivity `0 < a` whenever `0 < K`. -/
theorem anisotropyA_pos {K : ℝ} (hK : 0 < K) (φ : ℝ) : 0 < anisotropyA K φ := by
  rw [anisotropyA_def]
  have h1 : min 1 K ≤ 1 := min_le_left 1 K
  have h2 : min 1 K ≤ K := min_le_right 1 K
  have hmin : 0 < min 1 K := lt_min one_pos hK
  have hcomb : min 1 K * Real.sin φ ^ 2 + min 1 K * Real.cos φ ^ 2 ≤
      Real.sin φ ^ 2 + K * Real.cos φ ^ 2 := by
    gcongr
    nlinarith [sq_nonneg (Real.sin φ)]
  have hid : min 1 K * Real.sin φ ^ 2 + min 1 K * Real.cos φ ^ 2 = min 1 K := by
    linear_combination min 1 K * Real.sin_sq_add_cos_sq φ
  linarith

/-- Strict positivity `0 < b` whenever `0 < K`. -/
theorem anisotropyB_pos {K : ℝ} (hK : 0 < K) (φ : ℝ) : 0 < anisotropyB K φ := by
  have hsq : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  simpa only [anisotropyB_def, anisotropyA_def] using anisotropyA_pos hsq φ

/-- Specialization of `a, b, c, d` at orientation angle `φ = 0`. -/
@[simp]
theorem anisotropy_at_zero (K : ℝ) :
    anisotropyA K 0 = K ∧ anisotropyB K 0 = Real.sqrt K ∧
      anisotropyC K 0 = 0 ∧ anisotropyD K 0 = 0 := by
  simp [anisotropyA_def, anisotropyB_def, anisotropyC_def, anisotropyD_def]

/-- Specialization of `a, b, c, d` at orientation angle `φ = π / 2`. -/
@[simp]
theorem anisotropy_at_pi_div_two (K : ℝ) :
    anisotropyA K (Real.pi / 2) = 1 ∧ anisotropyB K (Real.pi / 2) = 1 ∧
      anisotropyC K (Real.pi / 2) = 0 ∧ anisotropyD K (Real.pi / 2) = 0 := by
  simp [anisotropyA_def, anisotropyB_def, anisotropyC_def, anisotropyD_def]

/-- Isotropic specialization `K = 1`: `a = 1`, `b = 1`, `c = 0`, `d = 0`. -/
@[simp]
theorem anisotropy_isotropic (φ : ℝ) :
    anisotropyA 1 φ = 1 ∧ anisotropyB 1 φ = 1 ∧
      anisotropyC 1 φ = 0 ∧ anisotropyD 1 φ = 0 := by
  simp [anisotropyA_def, anisotropyB_def, anisotropyC_def, anisotropyD_def, Real.sin_sq_add_cos_sq]

/-- Exact action of `\overline{\mathbf{K}}^{-1}` on a unidirectional velocity vector `(u_p, 0)ᵀ`,
producing `(a u_p / K₁, c u_p / K₁)ᵀ` in the longitudinal and transverse momentum equations. -/
theorem invPermeabilityTensor_mulVec_horiz {K₁ K₂ : ℝ} (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) (φ uₚ : ℝ) :
    invPermeabilityTensor K₁ K₂ φ *ᵥ ![uₚ, 0] =
      ![anisotropyA (anisotropyRatio K₁ K₂) φ * uₚ / K₁,
        anisotropyC (anisotropyRatio K₁ K₂) φ * uₚ / K₁] := by
  ext i
  fin_cases i
  · simp [invPermeabilityTensor_def, permeabilityTensor_apply, anisotropyA_def,
      anisotropyRatio_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hK₁, hK₂]
  · simp [invPermeabilityTensor_def, permeabilityTensor_apply, anisotropyC_def,
      anisotropyRatio_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hK₁, hK₂]

/-- Exact action of `\overline{\mathbf{K}}^{-1/2}` on a unidirectional velocity vector `(u_p, 0)ᵀ`
whenever `0 < K₁` and `0 < K₂`, producing `(b u_p / √K₁, d u_p / √K₁)ᵀ`. -/
theorem invSqrtPermeabilityTensor_mulVec_horiz
    {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (φ uₚ : ℝ) :
    invSqrtPermeabilityTensor K₁ K₂ φ *ᵥ ![uₚ, 0] =
      ![anisotropyB (anisotropyRatio K₁ K₂) φ * uₚ / Real.sqrt K₁,
        anisotropyD (anisotropyRatio K₁ K₂) φ * uₚ / Real.sqrt K₁] := by
  have hs1 : Real.sqrt K₁ ≠ 0 := (Real.sqrt_pos.mpr hK₁).ne'
  have hs2 : Real.sqrt K₂ ≠ 0 := (Real.sqrt_pos.mpr hK₂).ne'
  have hdiv : Real.sqrt (K₁ / K₂) = Real.sqrt K₁ / Real.sqrt K₂ :=
    Real.sqrt_div hK₁.le K₂
  ext i
  fin_cases i
  · simp [invSqrtPermeabilityTensor_def, permeabilityTensor_apply, anisotropyB_def,
      anisotropyRatio_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdiv]
    field_simp [hs1, hs2]
  · simp [invSqrtPermeabilityTensor_def, permeabilityTensor_apply, anisotropyD_def,
      anisotropyRatio_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdiv]
    field_simp [hs1, hs2]

/-! ### Composite Porous Channel Carrier and Benchmark Scenario Instantiations -/

/-- Dimensional physical and geometric parameters of the two-layer Couette-Poiseuille composite
porous channel (`0 ≤ \hat{y} ≤ λ H` porous layer, `λ H ≤ \hat{y} ≤ H` variable-viscosity fluid
layer) with positive principal permeabilities `K₁, K₂`, channel height `H`, interface fraction `λ`,
reference viscosity `μ`, effective Brinkman viscosity `μ_eff`, fluid density `ρ_f`, Forchheimer
coefficient `c_F`, axial pressure gradients `\hat{Q}` and `G`, upper-plate velocity `\hat{U}`,
linear viscosity gradient `A`, and Ochoa-Tapia stress-jump coefficient `β`. -/
@[ext]
structure CompositePorousChannel where
  /-- Principal permeability `K₁ > 0` along the vertical coordinate axis. -/
  K₁ : ℝ
  /-- Principal permeability `K₂ > 0` along the axis rotated by angle `φ`. -/
  K₂ : ℝ
  /-- Orientation angle `φ` between the horizontal axis and the `K₂` principal axis. -/
  φ : ℝ
  /-- Total height `H > 0` of the composite parallel-plate channel. -/
  H : ℝ
  /-- Interface position fraction `λ ∈ (0, 1)` separating porous and fluid layers. -/
  lam : ℝ
  /-- Reference dynamic viscosity `μ > 0` of the fluid. -/
  mu : ℝ
  /-- Effective Brinkman viscosity `μ_eff > 0` inside the porous layer. -/
  muEff : ℝ
  /-- Fluid mass density `ρ_f > 0`. -/
  rhoF : ℝ
  /-- Forchheimer quadratic form-drag coefficient `c_F ≥ 0`. -/
  cF : ℝ
  /-- Constant negative axial pressure gradient `\hat{Q}` in the free-fluid layer. -/
  Qhat : ℝ
  /-- Constant negative axial pressure gradient `G > 0` in the porous layer. -/
  G : ℝ
  /-- Constant horizontal velocity `\hat{U}` of the upper plate at `\hat{y} = H`. -/
  Uhat : ℝ
  /-- Linear depth-dependent viscosity variation rate `A` in `\mu_f(\hat{y})`. -/
  A : ℝ
  /-- Ochoa–Tapia tangential stress-jump coefficient `β` at `\hat{y} = λ H`. -/
  beta : ℝ
  hK₁ : 0 < K₁
  hK₂ : 0 < K₂
  hH : 0 < H
  hlam_pos : 0 < lam
  hlam_lt : lam < 1
  hmu : 0 < mu
  hmuEff : 0 < muEff
  hrhoF : 0 < rhoF
  hcF : 0 ≤ cF
  hG : 0 < G
  hvisc : 0 < 1 + A * H * (1 - lam)

namespace CompositePorousChannel

/-- Darcy number `Da = K₁ / H²`. -/
@[expose]
noncomputable def darcyNumber (ch : CompositePorousChannel) : ℝ := ch.K₁ / ch.H ^ 2

/-- Definitional unfolding lemma for `CompositePorousChannel.darcyNumber`. -/
theorem darcyNumber_def (ch : CompositePorousChannel) :
    ch.darcyNumber = ch.K₁ / ch.H ^ 2 := rfl

/-- Strict positivity `0 < ch.darcyNumber`. -/
theorem darcyNumber_pos (ch : CompositePorousChannel) : 0 < ch.darcyNumber :=
  div_pos ch.hK₁ (sq_pos_of_pos ch.hH)

/-- Porous media shape parameter `ε = 1 / √Da`. -/
@[expose]
noncomputable def shapeParam (ch : CompositePorousChannel) : ℝ :=
  1 / Real.sqrt ch.darcyNumber

/-- Definitional unfolding lemma for `CompositePorousChannel.shapeParam`. -/
theorem shapeParam_def (ch : CompositePorousChannel) :
    ch.shapeParam = 1 / Real.sqrt ch.darcyNumber := rfl

/-- Strict positivity `0 < ch.shapeParam`. -/
theorem shapeParam_pos (ch : CompositePorousChannel) : 0 < ch.shapeParam :=
  one_div_pos.mpr (Real.sqrt_pos.mpr ch.darcyNumber_pos)

/-- Identity `1 / ch.shapeParam ^ 2 = ch.darcyNumber`. -/
theorem one_div_shapeParam_sq (ch : CompositePorousChannel) :
    1 / ch.shapeParam ^ 2 = ch.darcyNumber := by
  rw [shapeParam_def]
  field_simp [(Real.sqrt_pos.mpr ch.darcyNumber_pos).ne']
  rw [Real.sq_sqrt ch.darcyNumber_pos.le]

/-- Viscosity ratio `M = μ_eff / μ`. -/
@[expose]
noncomputable def viscosityRatio (ch : CompositePorousChannel) : ℝ := ch.muEff / ch.mu

/-- Definitional unfolding lemma for `CompositePorousChannel.viscosityRatio`. -/
theorem viscosityRatio_def (ch : CompositePorousChannel) :
    ch.viscosityRatio = ch.muEff / ch.mu := rfl

/-- Strict positivity `0 < ch.viscosityRatio`. -/
theorem viscosityRatio_pos (ch : CompositePorousChannel) : 0 < ch.viscosityRatio :=
  div_pos ch.hmuEff ch.hmu

/-- Forchheimer inertial parameter `F = c_F ρ_f G H³ / μ²`. -/
@[expose]
noncomputable def forchheimerNumber (ch : CompositePorousChannel) : ℝ :=
  ch.cF * ch.rhoF * ch.G * ch.H ^ 3 / ch.mu ^ 2

/-- Definitional unfolding lemma for `CompositePorousChannel.forchheimerNumber`. -/
theorem forchheimerNumber_def (ch : CompositePorousChannel) :
    ch.forchheimerNumber = ch.cF * ch.rhoF * ch.G * ch.H ^ 3 / ch.mu ^ 2 := rfl

/-- Nonnegativity `0 ≤ ch.forchheimerNumber`. -/
theorem forchheimerNumber_nonneg (ch : CompositePorousChannel) : 0 ≤ ch.forchheimerNumber :=
  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ch.hcF ch.hrhoF.le) ch.hG.le)
    (pow_nonneg ch.hH.le 3)) (sq_nonneg ch.mu)

/-- Non-dimensional pressure gradient ratio `Q = \hat{Q} / G`. -/
@[expose]
noncomputable def pressureGradRatio (ch : CompositePorousChannel) : ℝ := ch.Qhat / ch.G

/-- Definitional unfolding lemma for `CompositePorousChannel.pressureGradRatio`. -/
theorem pressureGradRatio_def (ch : CompositePorousChannel) :
    ch.pressureGradRatio = ch.Qhat / ch.G := rfl

/-- Non-dimensional viscosity variation parameter `f = A H`. -/
@[expose]
def viscosityGradParam (ch : CompositePorousChannel) : ℝ := ch.A * ch.H

/-- Definitional unfolding lemma for `CompositePorousChannel.viscosityGradParam`. -/
theorem viscosityGradParam_def (ch : CompositePorousChannel) :
    ch.viscosityGradParam = ch.A * ch.H := rfl

/-- Non-dimensional upper-plate velocity `U = \hat{U} / (G H² / μ)`. -/
@[expose]
noncomputable def upperPlateVel (ch : CompositePorousChannel) : ℝ :=
  ch.Uhat / (ch.G * ch.H ^ 2 / ch.mu)

/-- Definitional unfolding lemma for `CompositePorousChannel.upperPlateVel`. -/
theorem upperPlateVel_def (ch : CompositePorousChannel) :
    ch.upperPlateVel = ch.Uhat / (ch.G * ch.H ^ 2 / ch.mu) := rfl

/-- Anisotropic permeability ratio `K = K₁ / K₂`. -/
@[expose]
noncomputable def ratioK (ch : CompositePorousChannel) : ℝ := anisotropyRatio ch.K₁ ch.K₂

/-- Definitional unfolding lemma for `CompositePorousChannel.ratioK`. -/
theorem ratioK_def (ch : CompositePorousChannel) :
    ch.ratioK = anisotropyRatio ch.K₁ ch.K₂ := rfl

/-- Strict positivity `0 < ch.ratioK`. -/
theorem ratioK_pos (ch : CompositePorousChannel) : 0 < ch.ratioK :=
  div_pos ch.hK₁ ch.hK₂

/-- Axial Darcy anisotropy coefficient `a` of `ch`. -/
@[expose]
noncomputable def coeffA (ch : CompositePorousChannel) : ℝ := anisotropyA ch.ratioK ch.φ

/-- Definitional unfolding lemma for `CompositePorousChannel.coeffA`. -/
theorem coeffA_def (ch : CompositePorousChannel) :
    ch.coeffA = anisotropyA ch.ratioK ch.φ := rfl

/-- Axial Forchheimer anisotropy coefficient `b` of `ch`. -/
@[expose]
noncomputable def coeffB (ch : CompositePorousChannel) : ℝ := anisotropyB ch.ratioK ch.φ

/-- Definitional unfolding lemma for `CompositePorousChannel.coeffB`. -/
theorem coeffB_def (ch : CompositePorousChannel) :
    ch.coeffB = anisotropyB ch.ratioK ch.φ := rfl

/-- Transverse Darcy anisotropy coefficient `c` of `ch`. -/
@[expose]
noncomputable def coeffC (ch : CompositePorousChannel) : ℝ := anisotropyC ch.ratioK ch.φ

/-- Definitional unfolding lemma for `CompositePorousChannel.coeffC`. -/
theorem coeffC_def (ch : CompositePorousChannel) :
    ch.coeffC = anisotropyC ch.ratioK ch.φ := rfl

/-- Transverse Forchheimer anisotropy coefficient `d` of `ch`. -/
@[expose]
noncomputable def coeffD (ch : CompositePorousChannel) : ℝ := anisotropyD ch.ratioK ch.φ

/-- Definitional unfolding lemma for `CompositePorousChannel.coeffD`. -/
theorem coeffD_def (ch : CompositePorousChannel) :
    ch.coeffD = anisotropyD ch.ratioK ch.φ := rfl

/-- Strict positivity `0 < ch.coeffA`. -/
theorem coeffA_pos (ch : CompositePorousChannel) : 0 < ch.coeffA :=
  anisotropyA_pos ch.ratioK_pos ch.φ

/-- Strict positivity `0 < ch.coeffB`. -/
theorem coeffB_pos (ch : CompositePorousChannel) : 0 < ch.coeffB :=
  anisotropyB_pos ch.ratioK_pos ch.φ

/-- Second-rank permeability tensor `\overline{\mathbf{K}}` of `ch`. -/
@[expose]
noncomputable def tensorK (ch : CompositePorousChannel) : Matrix (Fin 2) (Fin 2) ℝ :=
  permeabilityTensor ch.K₁ ch.K₂ ch.φ

/-- Definitional unfolding lemma for `CompositePorousChannel.tensorK`. -/
theorem tensorK_def (ch : CompositePorousChannel) :
    ch.tensorK = permeabilityTensor ch.K₁ ch.K₂ ch.φ := rfl

/-- Positive definiteness of `ch.tensorK`. -/
theorem tensorK_posDef (ch : CompositePorousChannel) : ch.tensorK.PosDef :=
  permeabilityTensor_posDef ch.hK₁ ch.hK₂ ch.φ

/-- Existence and uniqueness of the positive semidefinite square root of `ch.tensorK` via Horn and
Johnson's theorem. -/
theorem existsUnique_sqrt_tensorK (ch : CompositePorousChannel) :
    ∃! B : Matrix (Fin 2) (Fin 2) ℝ, B.PosSemidef ∧ B ^ 2 = ch.tensorK :=
  horn_johnson_nthRoot ch.tensorK_posDef (by decide)

/-- Non-vanishing of the determinant coupling `λ + M ln(1 + f(1 - λ)) / f` whenever
`ch.viscosityGradParam ≠ 0` and `0 ≤ ch.viscosityGradParam`. -/
theorem boundary_det_ne_zero (ch : CompositePorousChannel)
    (hf_nonneg : 0 ≤ ch.viscosityGradParam) (hf_ne : ch.viscosityGradParam ≠ 0) :
    ch.lam + ch.viscosityRatio *
      Real.log (1 + ch.viscosityGradParam * (1 - ch.lam)) / ch.viscosityGradParam ≠ 0 := by
  have h1m : 0 < 1 - ch.lam := sub_pos.mpr ch.hlam_lt
  have hf_pos : 0 < ch.viscosityGradParam := lt_of_le_of_ne hf_nonneg hf_ne.symm
  have harg : 1 < 1 + ch.viscosityGradParam * (1 - ch.lam) := by
    nlinarith
  have hlog : 0 < Real.log (1 + ch.viscosityGradParam * (1 - ch.lam)) :=
    Real.log_pos harg
  have hdiv : 0 < ch.viscosityRatio *
      Real.log (1 + ch.viscosityGradParam * (1 - ch.lam)) / ch.viscosityGradParam :=
    div_pos (mul_pos ch.viscosityRatio_pos hlog) hf_pos
  linarith [ch.hlam_pos]

end CompositePorousChannel

/-- Benchmark simulation parameter bounds from Table 1:
`10⁻⁴ ≤ Da ≤ 10`, `0 ≤ F ≤ 100`, `0.5 ≤ M ≤ 10`, `0.5 ≤ K ≤ 4`, `0 ≤ φ ≤ π / 2`. -/
@[expose]
def InBenchmarkRegime (ch : CompositePorousChannel) : Prop :=
  (1 / 10000 : ℝ) ≤ ch.darcyNumber ∧ ch.darcyNumber ≤ 10 ∧
  0 ≤ ch.forchheimerNumber ∧ ch.forchheimerNumber ≤ 100 ∧
  (1 / 2 : ℝ) ≤ ch.viscosityRatio ∧ ch.viscosityRatio ≤ 10 ∧
  (1 / 2 : ℝ) ≤ ch.ratioK ∧ ch.ratioK ≤ 4 ∧
  0 ≤ ch.φ ∧ ch.φ ≤ Real.pi / 2

/-- Definitional unfolding lemma for `InBenchmarkRegime`. -/
theorem inBenchmarkRegime_def (ch : CompositePorousChannel) :
    InBenchmarkRegime ch ↔
      (1 / 10000 : ℝ) ≤ ch.darcyNumber ∧ ch.darcyNumber ≤ 10 ∧
      0 ≤ ch.forchheimerNumber ∧ ch.forchheimerNumber ≤ 100 ∧
      (1 / 2 : ℝ) ≤ ch.viscosityRatio ∧ ch.viscosityRatio ≤ 10 ∧
      (1 / 2 : ℝ) ≤ ch.ratioK ∧ ch.ratioK ≤ 4 ∧
      0 ≤ ch.φ ∧ ch.φ ≤ Real.pi / 2 := by rfl

/-- Constructor for a unit-scale composite channel (`H = 1, μ = 1, ρ_f = 1, G = 1, λ = 1/2,
Q = 1, U = 1, f = 1`) with specified Darcy number `Da`, anisotropy ratio `K`, orientation angle
`φ`, Forchheimer number `F`, viscosity ratio `M`, and stress-jump coefficient `β`. -/
@[expose]
noncomputable def mkUnitChannel (Da K φ F M β : ℝ)
    (hDa : 0 < Da) (hK : 0 < K) (hM : 0 < M) (hF : 0 ≤ F) :
    CompositePorousChannel where
  K₁ := Da
  K₂ := Da / K
  φ := φ
  H := 1
  lam := 1 / 2
  mu := 1
  muEff := M
  rhoF := 1
  cF := F
  Qhat := 1
  G := 1
  Uhat := 1
  A := 1
  beta := β
  hK₁ := hDa
  hK₂ := div_pos hDa hK
  hH := one_pos
  hlam_pos := by norm_num
  hlam_lt := by norm_num
  hmu := one_pos
  hmuEff := hM
  hrhoF := one_pos
  hcF := hF
  hG := one_pos
  hvisc := by norm_num

@[simp]
theorem mkUnitChannel_nondim (Da K φ F M β : ℝ)
    (hDa : 0 < Da) (hK : 0 < K) (hM : 0 < M) (hF : 0 ≤ F) :
    (mkUnitChannel Da K φ F M β hDa hK hM hF).darcyNumber = Da ∧
    (mkUnitChannel Da K φ F M β hDa hK hM hF).ratioK = K ∧
    (mkUnitChannel Da K φ F M β hDa hK hM hF).φ = φ ∧
    (mkUnitChannel Da K φ F M β hDa hK hM hF).forchheimerNumber = F ∧
    (mkUnitChannel Da K φ F M β hDa hK hM hF).viscosityRatio = M ∧
    (mkUnitChannel Da K φ F M β hDa hK hM hF).pressureGradRatio = 1 ∧
    (mkUnitChannel Da K φ F M β hDa hK hM hF).viscosityGradParam = 1 ∧
    (mkUnitChannel Da K φ F M β hDa hK hM hF).upperPlateVel = 1 := by
  dsimp only [mkUnitChannel, CompositePorousChannel.darcyNumber, CompositePorousChannel.ratioK,
    anisotropyRatio_def, CompositePorousChannel.forchheimerNumber,
    CompositePorousChannel.viscosityRatio, CompositePorousChannel.pressureGradRatio,
    CompositePorousChannel.viscosityGradParam, CompositePorousChannel.upperPlateVel]
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · field_simp [hDa.ne', hK.ne']
  · ring
  · ring
  · ring
  · ring
  · ring

private lemma mkUnitChannel_inBenchmarkRegime {Da K φ F M β : ℝ}
    (hDa : 0 < Da) (hK : 0 < K) (hM : 0 < M) (hF : 0 ≤ F)
    (hDa_lo : (1 / 10000 : ℝ) ≤ Da) (hDa_hi : Da ≤ 10)
    (hF_hi : F ≤ 100) (hM_lo : (1 / 2 : ℝ) ≤ M) (hM_hi : M ≤ 10)
    (hK_lo : (1 / 2 : ℝ) ≤ K) (hK_hi : K ≤ 4)
    (hφ_lo : 0 ≤ φ) (hφ_hi : φ ≤ Real.pi / 2) :
    InBenchmarkRegime (mkUnitChannel Da K φ F M β hDa hK hM hF) := by
  rw [inBenchmarkRegime_def]
  have h := mkUnitChannel_nondim Da K φ F M β hDa hK hM hF
  refine ⟨by linarith [h.1], by linarith [h.1], by linarith [h.2.2.2.1],
    by linarith [h.2.2.2.1], by linarith [h.2.2.2.2.1], by linarith [h.2.2.2.2.1],
    by linarith [h.2.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.1]⟩

/-- Non-diagonal anisotropic off-axis channel (`K = 1/2, φ = π/4, F = 1, Da = 1/100`), matching
Scenario 2 Case 2 of Table 2. -/
@[expose]
noncomputable def anisotropicOffAxisChannel : CompositePorousChannel :=
  mkUnitChannel (1 / 100) (1 / 2) (Real.pi / 4) 1 1 0
    (by norm_num) (by norm_num) one_pos zero_le_one

/-- Verification that `anisotropicOffAxisChannel` lies in the Table 1 benchmark regime and has
non-zero off-diagonal permeability tensor entries and non-zero transverse anisotropy `c, d`. -/
theorem anisotropicOffAxisChannel_nontrivial :
    InBenchmarkRegime anisotropicOffAxisChannel ∧
    anisotropicOffAxisChannel.tensorK 0 1 ≠ 0 ∧
    anisotropicOffAxisChannel.coeffC ≠ 0 ∧
    anisotropicOffAxisChannel.coeffD ≠ 0 := by
  have hpi_nonneg : 0 ≤ Real.pi / 4 := by positivity
  have hpi_le : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hnd := mkUnitChannel_nondim (1 / 100) (1 / 2) (Real.pi / 4) 1 1 0
    (by norm_num) (by norm_num) one_pos zero_le_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mkUnitChannel_inBenchmarkRegime (by norm_num) (by norm_num) one_pos zero_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hpi_nonneg hpi_le
  · simp only [CompositePorousChannel.tensorK, anisotropicOffAxisChannel, mkUnitChannel,
      permeabilityTensor_apply, hsin, hcos]
    norm_num
  · simp only [CompositePorousChannel.coeffC, anisotropicOffAxisChannel, hnd.2.1, hnd.2.2.1,
      anisotropyC_def, hsin, hcos]
    norm_num
  · simp only [CompositePorousChannel.coeffD, anisotropicOffAxisChannel, hnd.2.1, hnd.2.2.1,
      anisotropyD_def, hsin, hcos]
    have hsq2 : Real.sqrt (1 / 2 : ℝ) ≠ 1 := by
      intro heq
      have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) heq
      rw [Real.sq_sqrt (by norm_num)] at hsq
      norm_num at hsq
    have hhalf : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    intro hzero
    have hmul : (Real.sqrt (1 / 2 : ℝ) - 1) * ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) = 0 := by
      linarith
    rw [hhalf] at hmul
    exact hsq2 (by linarith)

/-- Indexed family of all 9 cases across Scenarios 1–3 of Table 2,
parameterized by `Da > 0`. -/
@[expose]
noncomputable def table2Case (scenario caseIdx : Fin 3) (Da : ℝ) (hDa : 0 < Da) :
    CompositePorousChannel :=
  match scenario, caseIdx with
  | 0, 0 => mkUnitChannel Da (1 / 2) 0 1 1 0 hDa (by norm_num) one_pos zero_le_one
  | 0, 1 => mkUnitChannel Da 1 0 1 1 0 hDa one_pos one_pos zero_le_one
  | 0, 2 => mkUnitChannel Da 2 0 1 1 0 hDa (by norm_num) one_pos zero_le_one
  | 1, 0 => mkUnitChannel Da (1 / 2) 0 1 1 0 hDa (by norm_num) one_pos zero_le_one
  | 1, 1 => mkUnitChannel Da (1 / 2) (Real.pi / 4) 1 1 0 hDa (by norm_num) one_pos zero_le_one
  | 1, 2 => mkUnitChannel Da (1 / 2) (Real.pi / 2) 1 1 0 hDa (by norm_num) one_pos zero_le_one
  | 2, 0 => mkUnitChannel Da 1 0 1 1 0 hDa one_pos one_pos zero_le_one
  | 2, 1 => mkUnitChannel Da 1 0 5 1 0 hDa one_pos one_pos (by norm_num)
  | 2, 2 => mkUnitChannel Da 1 0 7 1 0 hDa one_pos one_pos (by norm_num)

/-- Every Table 2 scenario-case `(scenario, caseIdx)` at any `Da ∈ [10⁻⁴, 10]` satisfies the
Table 1 benchmark regime `InBenchmarkRegime`. -/
theorem table2Case_inBenchmarkRegime (scenario caseIdx : Fin 3) {Da : ℝ}
    (hDa_lo : (1 / 10000 : ℝ) ≤ Da) (hDa_hi : Da ≤ 10) :
    let hDa : 0 < Da := lt_of_lt_of_le (by norm_num) hDa_lo
    InBenchmarkRegime (table2Case scenario caseIdx Da hDa) := by
  intro hDa
  have hpi2_nonneg : 0 ≤ Real.pi / 2 := by positivity
  have hpi4_nonneg : 0 ≤ Real.pi / 4 := by positivity
  have hpi4_le : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  fin_cases scenario <;> fin_cases caseIdx <;> dsimp only [table2Case]
  · exact mkUnitChannel_inBenchmarkRegime hDa (by norm_num) one_pos zero_le_one
      hDa_lo hDa_hi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl hpi2_nonneg
  · exact mkUnitChannel_inBenchmarkRegime hDa one_pos one_pos zero_le_one
      hDa_lo hDa_hi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl hpi2_nonneg
  · exact mkUnitChannel_inBenchmarkRegime hDa (by norm_num) one_pos zero_le_one
      hDa_lo hDa_hi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl hpi2_nonneg
  · exact mkUnitChannel_inBenchmarkRegime hDa (by norm_num) one_pos zero_le_one
      hDa_lo hDa_hi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl hpi2_nonneg
  · exact mkUnitChannel_inBenchmarkRegime hDa (by norm_num) one_pos zero_le_one
      hDa_lo hDa_hi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hpi4_nonneg hpi4_le
  · exact mkUnitChannel_inBenchmarkRegime hDa (by norm_num) one_pos zero_le_one
      hDa_lo hDa_hi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hpi2_nonneg le_rfl
  · exact mkUnitChannel_inBenchmarkRegime hDa one_pos one_pos zero_le_one
      hDa_lo hDa_hi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl hpi2_nonneg
  · exact mkUnitChannel_inBenchmarkRegime hDa one_pos one_pos (by norm_num)
      hDa_lo hDa_hi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl hpi2_nonneg
  · exact mkUnitChannel_inBenchmarkRegime hDa one_pos one_pos (by norm_num)
      hDa_lo hDa_hi (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl hpi2_nonneg

attribute [nolint defsWithUnderscore]
  rotMatrix permeabilityTensor sqrtPermeabilityTensor invPermeabilityTensor
  invSqrtPermeabilityTensor anisotropyRatio anisotropyA anisotropyB anisotropyC anisotropyD
  CompositePorousChannel.G CompositePorousChannel.H CompositePorousChannel.lam
  CompositePorousChannel.mu CompositePorousChannel.muEff CompositePorousChannel.A
  CompositePorousChannel.rhoF CompositePorousChannel.Qhat CompositePorousChannel.Uhat
  CompositePorousChannel.K₁ CompositePorousChannel.K₂ CompositePorousChannel.φ
  CompositePorousChannel.cF CompositePorousChannel.beta CompositePorousChannel.darcyNumber
  CompositePorousChannel.shapeParam CompositePorousChannel.viscosityRatio
  CompositePorousChannel.forchheimerNumber CompositePorousChannel.pressureGradRatio
  CompositePorousChannel.viscosityGradParam CompositePorousChannel.upperPlateVel
  CompositePorousChannel.ratioK CompositePorousChannel.coeffA CompositePorousChannel.coeffB
  CompositePorousChannel.coeffC CompositePorousChannel.coeffD CompositePorousChannel.tensorK
  InBenchmarkRegime mkUnitChannel anisotropicOffAxisChannel table2Case

end Papers.arxiv_2510_08745
