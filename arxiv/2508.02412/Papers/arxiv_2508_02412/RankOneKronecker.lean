module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Statistics.Whitening.Basic

import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Orthogonal Line Projections, Rank-One Matrix Square Roots, and Kronecker-Sum Inversion

Algebraic and perturbation-theoretic matrix infrastructure for unsupervised linear discrimination in
$p$-variate Gaussian location mixtures:

1. **Line and orthogonal-complement projections**: for $v \in \mathbb{R}^p$, the rank-one line
   projection $P_v = \|v\|^{-2} v v^\top$ (`lineProjMatrix`) and orthogonal-complement projection
   $Q_v = I_p - P_v$ (`orthComplProjMatrix`), together with symmetry, positive semidefiniteness,
   idempotence, mutual orthogonality, scale invariance, and Euclidean actions.
2. **Rank-one perturbations of $I_p$ and positive-definite $S$**: explicit formulas for the inverse,
   symmetric square root (`Matrix.covSqrt`), and inverse square root (`Matrix.posDefInvSqrt`) of
   $I_p + \alpha u u^\top$ and $I_p + \beta m m^\top$, Sherman–Morrison identities for
   $(S + \beta h h^\top)^{-1} h$, and the whitened-to-discriminant projection collapse
   $Q_\theta S^{-1/2} Q_m S^{-1/2} Q_\theta = Q_\theta S^{-1} Q_\theta$.
3. **Orthogonal-stabilizer characterization of symmetric matrices**: every symmetric $p \times p$
   real matrix invariant under all orthogonal transformations fixing a unit vector $u_1$ is a linear
   combination of $u_1 u_1^\top$ and $I_p - u_1 u_1^\top$.
4. **Kronecker-sum inversion and quadratic Sylvester perturbation of $S^{-1/2}$**: closed-form
   inverse of $I_p \otimes (I_p + \alpha u u^\top) + (I_p + \alpha u u^\top) \otimes I_p$ and
   `Matrix.kroneckerSum`, global Frobenius Lipschitz continuity of `Matrix.covSqrt` at
   positive-definite points, and a local $O(\|C - C_0\|_F^2)$ Sylvester linearization bound for
   `Matrix.posDefInvSqrt`.

## Main declarations

* `lineProjMatrix`, `orthComplProjMatrix`: orthogonal projections onto $\mathbb{R} v$ and
  $v^\perp$ on `EuclideanSpace ℝ (Fin p)`.
* `posDef_one_add_smul_vecMulVec_unit`, `inv_one_add_smul_vecMulVec_unit`,
  `covSqrt_one_add_smul_vecMulVec_unit`, `posDefInvSqrt_one_add_smul_vecMulVec_unit`,
  `posDef_one_add_smul_vecMulVec`, `inv_one_add_smul_vecMulVec`, `covSqrt_one_add_smul_vecMulVec`,
  `posDefInvSqrt_one_add_smul_vecMulVec`, `posDefInvSqrt_mulVec_self`,
  `posDefInvSqrt_mulVec_of_inner_eq_zero`: rank-one identities for $I_p + \alpha u u^\top$ and
  $I_p + \beta m m^\top$.
* `posDef_add_smul_vecMulVec_self`, `inv_add_smul_vecMulVec_self`,
  `inv_add_smul_vecMulVec_mulVec_self`, `dotProduct_inv_add_smul_vecMulVec_mulVec_self`,
  `orthComplProj_mul_posDefInvSqrt_mul_lineProj_eq_zero`,
  `orthComplProj_posDefInvSqrt_orthComplProj_eq`: positive-definite rank-one updates and whitened
  projection identities.
* `eq_smul_vecMulVec_add_orthCompl_of_orthogonal_stabilizer`,
  `eq_smul_lineProj_add_orthComplProj_of_orthogonal_stabilizer`: classification of symmetric
  matrices invariant under the orthogonal stabilizer of a unit vector.
* `isUnit_kronecker_one_add_smul_vecMulVec`, `inv_kronecker_one_add_smul_vecMulVec`,
  `isUnit_kronecker_one_add_smul_vecMulVec_of_nonneg`,
  `inv_kronecker_one_add_smul_vecMulVec_of_nonneg`, `isUnit_kroneckerSum_one_add_smul_vecMulVec`,
  `inv_kroneckerSum_one_add_smul_vecMulVec`: explicit inverse of the rank-one Kronecker sum
  $I_p \otimes (I_p + \alpha u u^\top) + (I_p + \alpha u u^\top) \otimes I_p$.
* `norm_covSqrt_sub_le`, `posDefInvSqrt_sub_sylvester_bound`,
  `posDefInvSqrt_one_add_smul_vecMulVec_orth_linearization_bound`: Frobenius Lipschitz bound for
  `covSqrt` and quadratic-error Sylvester linearization for `posDefInvSqrt`.

## Source correspondence

* `main.tex` (`arXiv:2508.02412v1`):
  - Section 1 (line 105, notation $P_v, Q_v$): `lineProjMatrix`, `orthComplProjMatrix`, and
    projection algebra lemmas.
  - Appendix A, `\label{lem:auxiliary_2}` (lines 1150–1164) and covariance collapse (line 1182):
    `eq_smul_vecMulVec_add_orthCompl_of_orthogonal_stabilizer`,
    `eq_smul_lineProj_add_orthComplProj_of_orthogonal_stabilizer`,
    `orthComplProj_mul_posDefInvSqrt_mul_lineProj_eq_zero`,
    `orthComplProj_posDefInvSqrt_orthComplProj_eq`.
  - Appendix A, `\label{lem:kronecker_sum_inverse}` (lines 1191–1216) and inverse-square-root
    linearization (lines 1220–1236): `isUnit_kronecker_one_add_smul_vecMulVec`,
    `inv_kronecker_one_add_smul_vecMulVec`, `isUnit_kronecker_one_add_smul_vecMulVec_of_nonneg`,
    `inv_kronecker_one_add_smul_vecMulVec_of_nonneg`, `inv_kroneckerSum_one_add_smul_vecMulVec`,
    `posDefInvSqrt_sub_sylvester_bound`,
    `posDefInvSqrt_one_add_smul_vecMulVec_orth_linearization_bound`.
  - Appendix A, Sherman–Morrison identities (line 1504):
    `inv_add_smul_vecMulVec_mulVec_self`, `dotProduct_inv_add_smul_vecMulVec_mulVec_self`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_02412

open Matrix
open scoped InnerProductSpace Kronecker Matrix MatrixOrder

/-! ### 1. Orthogonal line and orthogonal-complement projection matrices -/

section Projections

variable {p : ℕ}

private lemma dotProduct_ofLp_eq_inner (x y : EuclideanSpace ℝ (Fin p)) :
    x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫_ℝ := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_ofLp_self (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq]

private lemma vecMulVec_mulVec_real (a b x : Fin p → ℝ) :
    vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i; simp [vecMulVec_mulVec, mul_comm]

private lemma dotProduct_mulVec_real (x : Fin p → ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (y : Fin p → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_inv_smul_self {v : EuclideanSpace ℝ (Fin p)} (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- The orthogonal projection matrix `(‖v‖ ^ 2)⁻¹ • v vᵀ` onto the line spanned by
`v : EuclideanSpace ℝ (Fin p)` (equal to `0` when `v = 0`). -/
noncomputable def lineProjMatrix (v : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (‖v‖ ^ 2)⁻¹ • Matrix.vecMulVec v.ofLp v.ofLp

/-- The orthogonal projection matrix `1 - lineProjMatrix v` onto the orthogonal complement of
`v : EuclideanSpace ℝ (Fin p)` (equal to `1` when `v = 0`). -/
noncomputable def orthComplProjMatrix (v : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  1 - lineProjMatrix v

/-- Definitional expansion of `lineProjMatrix`. -/
theorem lineProjMatrix_def (v : EuclideanSpace ℝ (Fin p)) :
    lineProjMatrix v = (‖v‖ ^ 2)⁻¹ • Matrix.vecMulVec v.ofLp v.ofLp :=
  rfl

/-- Definitional expansion of `orthComplProjMatrix`. -/
theorem orthComplProjMatrix_def (v : EuclideanSpace ℝ (Fin p)) :
    orthComplProjMatrix v = 1 - lineProjMatrix v :=
  rfl

@[simp, grind =]
theorem lineProjMatrix_apply (v : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    lineProjMatrix v i j = (‖v‖ ^ 2)⁻¹ * (v.ofLp i * v.ofLp j) := by
  simp [lineProjMatrix, vecMulVec_apply]

@[simp, grind =]
theorem orthComplProjMatrix_apply (v : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    orthComplProjMatrix v i j =
      (if i = j then (1 : ℝ) else 0) - (‖v‖ ^ 2)⁻¹ * (v.ofLp i * v.ofLp j) := by
  rw [orthComplProjMatrix_def, Matrix.sub_apply, Matrix.one_apply, lineProjMatrix_apply]

@[simp]
theorem lineProjMatrix_zero : lineProjMatrix (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  ext i j; simp

@[simp]
theorem orthComplProjMatrix_zero : orthComplProjMatrix (0 : EuclideanSpace ℝ (Fin p)) = 1 := by
  rw [orthComplProjMatrix_def, lineProjMatrix_zero, sub_zero]

/-- For a unit vector `u`, `lineProjMatrix u` is the outer product `vecMulVec u.ofLp u.ofLp`. -/
theorem lineProjMatrix_of_norm_eq_one {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) :
    lineProjMatrix u = Matrix.vecMulVec u.ofLp u.ofLp := by
  rw [lineProjMatrix_def, hu, one_pow, inv_one, one_smul]

/-- For a unit vector `u`, `orthComplProjMatrix u` equals `1 - vecMulVec u.ofLp u.ofLp`. -/
theorem orthComplProjMatrix_of_norm_eq_one {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) :
    orthComplProjMatrix u = 1 - Matrix.vecMulVec u.ofLp u.ofLp := by
  rw [orthComplProjMatrix_def, lineProjMatrix_of_norm_eq_one hu]

@[simp]
theorem lineProjMatrix_add_orthComplProjMatrix (v : EuclideanSpace ℝ (Fin p)) :
    lineProjMatrix v + orthComplProjMatrix v = 1 :=
  add_sub_cancel _ _

@[simp]
theorem orthComplProjMatrix_add_lineProjMatrix (v : EuclideanSpace ℝ (Fin p)) :
    orthComplProjMatrix v + lineProjMatrix v = 1 :=
  sub_add_cancel _ _

@[simp]
theorem transpose_lineProjMatrix (v : EuclideanSpace ℝ (Fin p)) :
    (lineProjMatrix v)ᵀ = lineProjMatrix v := by
  ext i j; simp [mul_comm]

/-- The line projection matrix `lineProjMatrix v` is symmetric. -/
theorem isSymm_lineProjMatrix (v : EuclideanSpace ℝ (Fin p)) : (lineProjMatrix v).IsSymm :=
  transpose_lineProjMatrix v

/-- The line projection matrix `lineProjMatrix v` is Hermitian. -/
theorem isHermitian_lineProjMatrix (v : EuclideanSpace ℝ (Fin p)) :
    (lineProjMatrix v).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact isSymm_lineProjMatrix v

@[simp]
theorem transpose_orthComplProjMatrix (v : EuclideanSpace ℝ (Fin p)) :
    (orthComplProjMatrix v)ᵀ = orthComplProjMatrix v := by
  rw [orthComplProjMatrix_def, transpose_sub, transpose_one, transpose_lineProjMatrix]

/-- The orthogonal-complement projection matrix `orthComplProjMatrix v` is symmetric. -/
theorem isSymm_orthComplProjMatrix (v : EuclideanSpace ℝ (Fin p)) :
    (orthComplProjMatrix v).IsSymm :=
  transpose_orthComplProjMatrix v

/-- The orthogonal-complement projection matrix `orthComplProjMatrix v` is Hermitian. -/
theorem isHermitian_orthComplProjMatrix (v : EuclideanSpace ℝ (Fin p)) :
    (orthComplProjMatrix v).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact isSymm_orthComplProjMatrix v

/-- Idempotence of `lineProjMatrix v` for every `v : EuclideanSpace ℝ (Fin p)`. -/
@[simp]
theorem lineProjMatrix_mul_self (v : EuclideanSpace ℝ (Fin p)) :
    lineProjMatrix v * lineProjMatrix v = lineProjMatrix v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    rw [lineProjMatrix_def, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
      vecMulVec_smul, dotProduct_ofLp_self, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hnorm, mul_one]

/-- Mutual orthogonality `lineProjMatrix v * orthComplProjMatrix v = 0`. -/
@[simp]
theorem lineProjMatrix_mul_orthComplProjMatrix (v : EuclideanSpace ℝ (Fin p)) :
    lineProjMatrix v * orthComplProjMatrix v = 0 := by
  rw [orthComplProjMatrix_def, Matrix.mul_sub, Matrix.mul_one, lineProjMatrix_mul_self, sub_self]

/-- Mutual orthogonality `orthComplProjMatrix v * lineProjMatrix v = 0`. -/
@[simp]
theorem orthComplProjMatrix_mul_lineProjMatrix (v : EuclideanSpace ℝ (Fin p)) :
    orthComplProjMatrix v * lineProjMatrix v = 0 := by
  rw [orthComplProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, lineProjMatrix_mul_self, sub_self]

/-- Idempotence of `orthComplProjMatrix v` for every `v : EuclideanSpace ℝ (Fin p)`. -/
@[simp]
theorem orthComplProjMatrix_mul_self (v : EuclideanSpace ℝ (Fin p)) :
    orthComplProjMatrix v * orthComplProjMatrix v = orthComplProjMatrix v := by
  rw [orthComplProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, ← orthComplProjMatrix_def,
    lineProjMatrix_mul_orthComplProjMatrix, sub_zero]

/-- The line projection matrix `lineProjMatrix v` is positive semidefinite. -/
theorem posSemidef_lineProjMatrix (v : EuclideanSpace ℝ (Fin p)) :
    (lineProjMatrix v).PosSemidef := by
  have hsq : (lineProjMatrix v)ᴴ * lineProjMatrix v = lineProjMatrix v := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_lineProjMatrix, lineProjMatrix_mul_self]
  exact hsq ▸ posSemidef_conjTranspose_mul_self (lineProjMatrix v)

/-- The orthogonal-complement projection matrix `orthComplProjMatrix v` is positive semidefinite. -/
theorem posSemidef_orthComplProjMatrix (v : EuclideanSpace ℝ (Fin p)) :
    (orthComplProjMatrix v).PosSemidef := by
  have hsq : (orthComplProjMatrix v)ᴴ * orthComplProjMatrix v = orthComplProjMatrix v := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_orthComplProjMatrix,
      orthComplProjMatrix_mul_self]
  exact hsq ▸ posSemidef_conjTranspose_mul_self (orthComplProjMatrix v)

@[simp]
theorem lineProjMatrix_mulVec_self (v : EuclideanSpace ℝ (Fin p)) :
    lineProjMatrix v *ᵥ v.ofLp = v.ofLp := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    rw [lineProjMatrix_def, smul_mulVec, vecMulVec_mulVec_real, dotProduct_ofLp_self, smul_smul,
      inv_mul_cancel₀ hnorm, one_smul]

@[simp]
theorem orthComplProjMatrix_mulVec_self (v : EuclideanSpace ℝ (Fin p)) :
    orthComplProjMatrix v *ᵥ v.ofLp = 0 := by
  rw [orthComplProjMatrix_def, sub_mulVec, one_mulVec, lineProjMatrix_mulVec_self, sub_self]

@[simp]
theorem toEuclideanLin_lineProjMatrix_self (v : EuclideanSpace ℝ (Fin p)) :
    (lineProjMatrix v).toEuclideanLin v = v := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

@[simp]
theorem toEuclideanLin_orthComplProjMatrix_self (v : EuclideanSpace ℝ (Fin p)) :
    (orthComplProjMatrix v).toEuclideanLin v = 0 := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- `orthComplProjMatrix v` annihilates `vecMulVec v.ofLp v.ofLp` from the left. -/
@[simp]
theorem orthComplProjMatrix_mul_vecMulVec_self_left (v : EuclideanSpace ℝ (Fin p)) :
    orthComplProjMatrix v * Matrix.vecMulVec v.ofLp v.ofLp = 0 := by
  rw [mul_vecMulVec, orthComplProjMatrix_mulVec_self, zero_vecMulVec]

/-- `orthComplProjMatrix v` annihilates `vecMulVec v.ofLp v.ofLp` from the right. -/
@[simp]
theorem vecMulVec_self_mul_orthComplProjMatrix_right (v : EuclideanSpace ℝ (Fin p)) :
    Matrix.vecMulVec v.ofLp v.ofLp * orthComplProjMatrix v = 0 := by
  rw [← transpose_inj, transpose_zero, transpose_mul, transpose_orthComplProjMatrix,
    transpose_vecMulVec, orthComplProjMatrix_mul_vecMulVec_self_left]

/-- `lineProjMatrix v` annihilates any vector `t` orthogonal to `v`. -/
theorem lineProjMatrix_mulVec_of_inner_eq_zero {v t : EuclideanSpace ℝ (Fin p)}
    (hvt : ⟪v, t⟫_ℝ = 0) :
    lineProjMatrix v *ᵥ t.ofLp = 0 := by
  rw [lineProjMatrix_def, smul_mulVec, vecMulVec_mulVec_real, dotProduct_ofLp_eq_inner, hvt,
    zero_smul, smul_zero]

/-- `orthComplProjMatrix v` fixes any vector `t` orthogonal to `v`. -/
theorem orthComplProjMatrix_mulVec_of_inner_eq_zero {v t : EuclideanSpace ℝ (Fin p)}
    (hvt : ⟪v, t⟫_ℝ = 0) :
    orthComplProjMatrix v *ᵥ t.ofLp = t.ofLp := by
  rw [orthComplProjMatrix_def, sub_mulVec, one_mulVec,
    lineProjMatrix_mulVec_of_inner_eq_zero hvt, sub_zero]

/-- Euclidean-linear action of `lineProjMatrix v` on `t` when `⟪v, t⟫_ℝ = 0`. -/
theorem toEuclideanLin_lineProjMatrix_of_inner_eq_zero {v t : EuclideanSpace ℝ (Fin p)}
    (hvt : ⟪v, t⟫_ℝ = 0) :
    (lineProjMatrix v).toEuclideanLin t = 0 := by
  ext i
  have h := congr_fun (lineProjMatrix_mulVec_of_inner_eq_zero hvt) i
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.zero_apply, Pi.zero_apply] using h

/-- Euclidean-linear action of `orthComplProjMatrix v` on `t` when `⟪v, t⟫_ℝ = 0`. -/
theorem toEuclideanLin_orthComplProjMatrix_of_inner_eq_zero {v t : EuclideanSpace ℝ (Fin p)}
    (hvt : ⟪v, t⟫_ℝ = 0) :
    (orthComplProjMatrix v).toEuclideanLin t = t := by
  ext i
  have h := congr_fun (orthComplProjMatrix_mulVec_of_inner_eq_zero hvt) i
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h

/-- Nonzero scalar invariance of `lineProjMatrix`. -/
theorem lineProjMatrix_smul (v : EuclideanSpace ℝ (Fin p)) {c : ℝ} (hc : c ≠ 0) :
    lineProjMatrix (c • v) = lineProjMatrix v := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  ext i j
  simp only [lineProjMatrix_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.smul_apply,
    smul_eq_mul]
  calc
    (c ^ 2 * ‖v‖ ^ 2)⁻¹ * (c * v.ofLp i * (c * v.ofLp j))
      = (c ^ 2 * (c ^ 2)⁻¹) * ((‖v‖ ^ 2)⁻¹ * (v.ofLp i * v.ofLp j)) := by rw [mul_inv]; ring
    _ = (‖v‖ ^ 2)⁻¹ * (v.ofLp i * v.ofLp j) := by rw [mul_inv_cancel₀ hc2, one_mul]

/-- Nonzero scalar invariance of `orthComplProjMatrix`. -/
theorem orthComplProjMatrix_smul (v : EuclideanSpace ℝ (Fin p)) {c : ℝ} (hc : c ≠ 0) :
    orthComplProjMatrix (c • v) = orthComplProjMatrix v := by
  rw [orthComplProjMatrix_def, orthComplProjMatrix_def, lineProjMatrix_smul v hc]

end Projections

/-! ### 2. Rank-one perturbations of `1` and positive-definite `S` -/

section RankOnePerturbations

variable {p : ℕ}

private lemma one_add_smul_vecMulVec_mul_unit {u : EuclideanSpace ℝ (Fin p)}
    (hu : ‖u‖ = 1) (a b : ℝ) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) + a • Matrix.vecMulVec u.ofLp u.ofLp) *
        ((1 : Matrix (Fin p) (Fin p) ℝ) + b • Matrix.vecMulVec u.ofLp u.ofLp) =
      (1 : Matrix (Fin p) (Fin p) ℝ) + (a + b + a * b) • Matrix.vecMulVec u.ofLp u.ofLp := by
  have hsq : Matrix.vecMulVec u.ofLp u.ofLp * Matrix.vecMulVec u.ofLp u.ofLp =
      Matrix.vecMulVec u.ofLp u.ofLp := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_ofLp_self, hu, one_pow, one_smul]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- For a unit vector `u` and `-1 < α`, `1 + α • vecMulVec u.ofLp u.ofLp` is positive definite. -/
theorem posDef_one_add_smul_vecMulVec_unit {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : -1 < α) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp).PosDef := by
  have hherm :
      ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_one,
      transpose_smul, transpose_vecMulVec]
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  let xE : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  have hxE_ne : xE ≠ 0 := fun h0 ↦ hx (congr_arg WithLp.ofLp h0)
  have hx_eq : x ⬝ᵥ x = ‖xE‖ ^ 2 := dotProduct_ofLp_self xE
  have hx_pos : 0 < x ⬝ᵥ x := hx_eq ▸ sq_pos_of_pos (norm_pos_iff.mpr hxE_ne)
  have hcs : (u.ofLp ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x := by
    have habs : |u.ofLp ⬝ᵥ x| ≤ ‖xE‖ := by
      rw [dotProduct_ofLp_eq_inner u xE]
      simpa only [hu, one_mul] using abs_real_inner_le_norm u xE
    rw [hx_eq]
    nlinarith [abs_nonneg (u.ofLp ⬝ᵥ x), le_abs_self (u.ofLp ⬝ᵥ x), neg_le_of_abs_le habs]
  have hquad : star x ⬝ᵥ
      ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) *ᵥ x =
      x ⬝ᵥ x + α * (u.ofLp ⬝ᵥ x) ^ 2 := by
    rw [star_trivial, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec_real, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm x u.ofLp]
    ring
  rw [hquad]
  by_cases hα0 : 0 ≤ α
  · nlinarith [sq_nonneg (u.ofLp ⬝ᵥ x)]
  · nlinarith

/-- Sherman–Morrison inverse of `1 + α • vecMulVec u.ofLp u.ofLp` for unit `u` and `-1 < α`. -/
theorem inv_one_add_smul_vecMulVec_unit {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : -1 < α) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp)⁻¹ =
      (1 : Matrix (Fin p) (Fin p) ℝ) - (α / (1 + α)) • Matrix.vecMulVec u.ofLp u.ofLp := by
  have hd : 1 + α * (u.ofLp ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ u.ofLp)) ≠ 0 := by
    rw [inv_one, one_mulVec, dotProduct_ofLp_self, hu, one_pow, mul_one]; linarith
  rw [sherman_morrison_inv_add_smul_vecMulVec isUnit_one α hd, inv_one, one_mulVec, vecMul_one,
    dotProduct_ofLp_self, hu, one_pow, mul_one]

/-- Symmetric square root of `1 + α • vecMulVec u.ofLp u.ofLp` for unit `u` and `-1 < α`. -/
theorem covSqrt_one_add_smul_vecMulVec_unit {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : -1 < α) :
    covSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) =
      (1 : Matrix (Fin p) (Fin p) ℝ) +
        (Real.sqrt (1 + α) - 1) • Matrix.vecMulVec u.ofLp u.ofLp := by
  have h1α : 0 < 1 + α := by linarith
  have hS := (posDef_one_add_smul_vecMulVec_unit hu hα).posSemidef
  have hB := (posDef_one_add_smul_vecMulVec_unit hu
    (by linarith [Real.sqrt_pos.mpr h1α] : -1 < Real.sqrt (1 + α) - 1)).posSemidef
  refine ((hS.eq_covSqrt_iff hB).mpr ?_).symm
  rw [one_add_smul_vecMulVec_mul_unit hu]
  congr 1
  have hcoef : Real.sqrt (1 + α) - 1 + (Real.sqrt (1 + α) - 1) +
      (Real.sqrt (1 + α) - 1) * (Real.sqrt (1 + α) - 1) = α := by
    nlinarith [Real.sq_sqrt h1α.le]
  rw [hcoef]

/-- Inverse symmetric square root of `1 + α • vecMulVec u.ofLp u.ofLp` for unit `u` and
`-1 < α`. -/
theorem posDefInvSqrt_one_add_smul_vecMulVec_unit {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : -1 < α) :
    posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) =
      (1 : Matrix (Fin p) (Fin p) ℝ) +
        ((Real.sqrt (1 + α))⁻¹ - 1) • Matrix.vecMulVec u.ofLp u.ofLp := by
  have h1α : 0 < 1 + α := by linarith
  have hS := posDef_one_add_smul_vecMulVec_unit hu hα
  have hB := (posDef_one_add_smul_vecMulVec_unit hu
    (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr h1α)] :
      -1 < (Real.sqrt (1 + α))⁻¹ - 1)).posSemidef
  refine ((hS.eq_posDefInvSqrt_iff hB).mpr ?_).symm
  have hsq_inv : (Real.sqrt (1 + α))⁻¹ * (Real.sqrt (1 + α))⁻¹ = (1 + α)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h1α.le]
  have hcoef :
      (Real.sqrt (1 + α))⁻¹ - 1 + ((Real.sqrt (1 + α))⁻¹ - 1) +
        ((Real.sqrt (1 + α))⁻¹ - 1) * ((Real.sqrt (1 + α))⁻¹ - 1) = -(α / (1 + α)) := by
    calc
      (Real.sqrt (1 + α))⁻¹ - 1 + ((Real.sqrt (1 + α))⁻¹ - 1) +
          ((Real.sqrt (1 + α))⁻¹ - 1) * ((Real.sqrt (1 + α))⁻¹ - 1)
        = (1 + α)⁻¹ - 1 := by linear_combination hsq_inv
      _ = -(α / (1 + α)) := by field_simp [h1α.ne']; ring
  rw [one_add_smul_vecMulVec_mul_unit hu, hcoef, neg_smul, ← sub_eq_add_neg,
    inv_one_add_smul_vecMulVec_unit hu hα]

/-- Nonnegative-`α` specialization of `posDef_one_add_smul_vecMulVec_unit`. -/
theorem posDef_one_add_smul_vecMulVec_unit_of_nonneg {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : 0 ≤ α) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp).PosDef :=
  posDef_one_add_smul_vecMulVec_unit hu (by linarith)

/-- Nonnegative-`α` specialization of `inv_one_add_smul_vecMulVec_unit`. -/
theorem inv_one_add_smul_vecMulVec_unit_of_nonneg {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : 0 ≤ α) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp)⁻¹ =
      (1 : Matrix (Fin p) (Fin p) ℝ) - (α / (1 + α)) • Matrix.vecMulVec u.ofLp u.ofLp :=
  inv_one_add_smul_vecMulVec_unit hu (by linarith)

/-- Nonnegative-`α` specialization of `covSqrt_one_add_smul_vecMulVec_unit`. -/
theorem covSqrt_one_add_smul_vecMulVec_unit_of_nonneg {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : 0 ≤ α) :
    covSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) =
      (1 : Matrix (Fin p) (Fin p) ℝ) +
        (Real.sqrt (1 + α) - 1) • Matrix.vecMulVec u.ofLp u.ofLp :=
  covSqrt_one_add_smul_vecMulVec_unit hu (by linarith)

/-- Nonnegative-`α` specialization of `posDefInvSqrt_one_add_smul_vecMulVec_unit`. -/
theorem posDefInvSqrt_one_add_smul_vecMulVec_unit_of_nonneg {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : 0 ≤ α) :
    posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) =
      (1 : Matrix (Fin p) (Fin p) ℝ) +
        ((Real.sqrt (1 + α))⁻¹ - 1) • Matrix.vecMulVec u.ofLp u.ofLp :=
  posDefInvSqrt_one_add_smul_vecMulVec_unit hu (by linarith)

private lemma covSqrt_one : covSqrt (1 : Matrix (Fin p) (Fin p) ℝ) = 1 :=
  ((PosSemidef.one.eq_covSqrt_iff PosSemidef.one).mpr (Matrix.mul_one 1)).symm

private lemma posDefInvSqrt_one : posDefInvSqrt (1 : Matrix (Fin p) (Fin p) ℝ) = 1 :=
  ((PosDef.one.eq_posDefInvSqrt_iff PosSemidef.one).mpr (by rw [Matrix.mul_one, inv_one])).symm

private lemma unit_of_ne_zero {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) :
    ‖‖m‖⁻¹ • m‖ = 1 ∧
      Matrix.vecMulVec (‖m‖⁻¹ • m).ofLp (‖m‖⁻¹ • m).ofLp = lineProjMatrix m ∧
      Matrix.vecMulVec m.ofLp m.ofLp = (‖m‖ ^ 2) • lineProjMatrix m := by
  have hnorm2 : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  refine ⟨norm_inv_smul_self hm, ?_, ?_⟩
  · ext i j
    simp only [vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, lineProjMatrix_apply]
    rw [sq, mul_inv]; ring
  · rw [lineProjMatrix_def, smul_smul, mul_inv_cancel₀ hnorm2, one_smul]

/-- Positive definiteness of `1 + β • vecMulVec m.ofLp m.ofLp` for any vector `m` and `0 ≤ β`. -/
theorem posDef_one_add_smul_vecMulVec (m : EuclideanSpace ℝ (Fin p)) {β : ℝ} (hβ : 0 ≤ β) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp).PosDef := by
  have hpsd : (Matrix.vecMulVec m.ofLp m.ofLp).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star m.ofLp
  exact PosDef.one.add_posSemidef (hpsd.smul hβ)

/-- Sherman–Morrison inverse of `1 + β • vecMulVec m.ofLp m.ofLp` for any `m` and `0 ≤ β`. -/
theorem inv_one_add_smul_vecMulVec (m : EuclideanSpace ℝ (Fin p)) {β : ℝ} (hβ : 0 ≤ β) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp)⁻¹ =
      (1 : Matrix (Fin p) (Fin p) ℝ) -
        (β / (1 + β * ‖m‖ ^ 2)) • Matrix.vecMulVec m.ofLp m.ofLp := by
  have hden : 1 + β * (m.ofLp ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ m.ofLp)) ≠ 0 := by
    rw [inv_one, one_mulVec, dotProduct_ofLp_self]
    linarith [mul_nonneg hβ (sq_nonneg ‖m‖)]
  rw [sherman_morrison_inv_add_smul_vecMulVec isUnit_one β hden, inv_one, one_mulVec, vecMul_one,
    dotProduct_ofLp_self]

/-- Symmetric square root of `1 + β • vecMulVec m.ofLp m.ofLp` in terms of `lineProjMatrix m`
for any `m` and `0 ≤ β`. -/
theorem covSqrt_one_add_smul_vecMulVec (m : EuclideanSpace ℝ (Fin p)) {β : ℝ} (hβ : 0 ≤ β) :
    covSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) =
      (1 : Matrix (Fin p) (Fin p) ℝ) + (Real.sqrt (1 + β * ‖m‖ ^ 2) - 1) • lineProjMatrix m := by
  by_cases hm : m = 0
  · subst hm; simp [covSqrt_one]
  · obtain ⟨hu, hproj, hvmv⟩ := unit_of_ne_zero hm
    rw [hvmv, smul_smul, ← hproj,
      covSqrt_one_add_smul_vecMulVec_unit hu (by linarith [mul_nonneg hβ (sq_nonneg ‖m‖)])]

/-- Inverse symmetric square root of `1 + β • vecMulVec m.ofLp m.ofLp` in terms of
`lineProjMatrix m` for any `m` and `0 ≤ β`. -/
theorem posDefInvSqrt_one_add_smul_vecMulVec (m : EuclideanSpace ℝ (Fin p)) {β : ℝ} (hβ : 0 ≤ β) :
    posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) =
      (1 : Matrix (Fin p) (Fin p) ℝ) +
        ((Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹ - 1) • lineProjMatrix m := by
  by_cases hm : m = 0
  · subst hm; simp [posDefInvSqrt_one]
  · obtain ⟨hu, hproj, hvmv⟩ := unit_of_ne_zero hm
    rw [hvmv, smul_smul, ← hproj,
      posDefInvSqrt_one_add_smul_vecMulVec_unit hu (by linarith [mul_nonneg hβ (sq_nonneg ‖m‖)])]

/-- Action of `posDefInvSqrt (1 + β • vecMulVec m.ofLp m.ofLp)` on `m.ofLp` (`0 ≤ β`). -/
theorem posDefInvSqrt_mulVec_self (m : EuclideanSpace ℝ (Fin p)) {β : ℝ} (hβ : 0 ≤ β) :
    posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) *ᵥ
        m.ofLp =
      (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹ • m.ofLp := by
  rw [posDefInvSqrt_one_add_smul_vecMulVec m hβ, add_mulVec, one_mulVec, smul_mulVec,
    lineProjMatrix_mulVec_self]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Action of `posDefInvSqrt (1 + β • vecMulVec m.ofLp m.ofLp)` on any vector `t` orthogonal to
`m` (`0 ≤ β`). -/
theorem posDefInvSqrt_mulVec_of_inner_eq_zero {m t : EuclideanSpace ℝ (Fin p)} {β : ℝ}
    (hmt : ⟪m, t⟫_ℝ = 0) (hβ : 0 ≤ β) :
    posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp) *ᵥ
        t.ofLp =
      t.ofLp := by
  rw [posDefInvSqrt_one_add_smul_vecMulVec m hβ, add_mulVec, one_mulVec, smul_mulVec,
    lineProjMatrix_mulVec_of_inner_eq_zero hmt, smul_zero, add_zero]

/-- Euclidean-linear action of `posDefInvSqrt (1 + β • vecMulVec m.ofLp m.ofLp)` on `m`. -/
theorem toEuclideanLin_posDefInvSqrt_one_add_smul_vecMulVec_self
    (m : EuclideanSpace ℝ (Fin p)) {β : ℝ} (hβ : 0 ≤ β) :
    (posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) +
        β • Matrix.vecMulVec m.ofLp m.ofLp)).toEuclideanLin m =
      (Real.sqrt (1 + β * ‖m‖ ^ 2))⁻¹ • m := by
  ext i
  have h := congr_fun (posDefInvSqrt_mulVec_self m hβ) i
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply] using h

/-- Euclidean-linear action of `posDefInvSqrt (1 + β • vecMulVec m.ofLp m.ofLp)` on `t` when
`⟪m, t⟫_ℝ = 0`. -/
theorem toEuclideanLin_posDefInvSqrt_one_add_smul_vecMulVec_of_inner_eq_zero
    {m t : EuclideanSpace ℝ (Fin p)} {β : ℝ} (hmt : ⟪m, t⟫_ℝ = 0) (hβ : 0 ≤ β) :
    (posDefInvSqrt ((1 : Matrix (Fin p) (Fin p) ℝ) +
        β • Matrix.vecMulVec m.ofLp m.ofLp)).toEuclideanLin t = t := by
  ext i
  have h := congr_fun (posDefInvSqrt_mulVec_of_inner_eq_zero hmt hβ) i
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h

/-- Positive definiteness of a rank-one update `S + β • vecMulVec h.ofLp h.ofLp` (`S.PosDef`,
`0 ≤ β`). -/
theorem posDef_add_smul_vecMulVec_self {S : Matrix (Fin p) (Fin p) ℝ} {β : ℝ} (hS : S.PosDef)
    (h : EuclideanSpace ℝ (Fin p)) (hβ : 0 ≤ β) :
    (S + β • Matrix.vecMulVec h.ofLp h.ofLp).PosDef := by
  have hpsd : (Matrix.vecMulVec h.ofLp h.ofLp).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star h.ofLp
  exact hS.add_posSemidef (hpsd.smul hβ)

/-- Sherman–Morrison inverse of `S + β • vecMulVec h.ofLp h.ofLp` for `S.PosDef` and `0 ≤ β`. -/
theorem posDef_inv_add_smul_vecMulVec_self {S : Matrix (Fin p) (Fin p) ℝ} {β : ℝ}
    (hS : S.PosDef) (h : EuclideanSpace ℝ (Fin p)) (hβ : 0 ≤ β) :
    (S + β • Matrix.vecMulVec h.ofLp h.ofLp)⁻¹ =
      S⁻¹ - (β / (1 + β * (h.ofLp ⬝ᵥ (S⁻¹ *ᵥ h.ofLp)))) •
        Matrix.vecMulVec (S⁻¹ *ᵥ h.ofLp) (S⁻¹ *ᵥ h.ofLp) := by
  have hτ : 0 ≤ h.ofLp ⬝ᵥ (S⁻¹ *ᵥ h.ofLp) := hS.inv.posSemidef.dotProduct_mulVec_nonneg h.ofLp
  have hd : 1 + β * (h.ofLp ⬝ᵥ (S⁻¹ *ᵥ h.ofLp)) ≠ 0 := by nlinarith
  have hsym : (S⁻¹)ᵀ = S⁻¹ := by rw [← conjTranspose_eq_transpose_of_trivial, hS.inv.isHermitian.eq]
  rw [sherman_morrison_inv_add_smul_vecMulVec hS.isUnit β hd, ← mulVec_transpose, hsym]

/-- Action of `(S + β • vecMulVec h.ofLp h.ofLp)⁻¹` on `h.ofLp` (`S.PosDef`, `0 ≤ β`). -/
theorem posDef_inv_add_smul_vecMulVec_mulVec_self {S : Matrix (Fin p) (Fin p) ℝ} {β : ℝ}
    (hS : S.PosDef) (h : EuclideanSpace ℝ (Fin p)) (hβ : 0 ≤ β) :
    (S + β • Matrix.vecMulVec h.ofLp h.ofLp)⁻¹ *ᵥ h.ofLp =
      (1 + β * (h.ofLp ⬝ᵥ (S⁻¹ *ᵥ h.ofLp)))⁻¹ • (S⁻¹ *ᵥ h.ofLp) := by
  set τ : ℝ := h.ofLp ⬝ᵥ (S⁻¹ *ᵥ h.ofLp)
  have hτ : 0 ≤ τ := hS.inv.posSemidef.dotProduct_mulVec_nonneg h.ofLp
  have hd : 1 + β * τ ≠ 0 := by nlinarith
  rw [posDef_inv_add_smul_vecMulVec_self hS h hβ, sub_mulVec, smul_mulVec, vecMulVec_mulVec_real,
    dotProduct_comm (S⁻¹ *ᵥ h.ofLp) h.ofLp, smul_smul]
  change S⁻¹ *ᵥ h.ofLp - (β / (1 + β * τ) * τ) • (S⁻¹ *ᵥ h.ofLp) =
    (1 + β * τ)⁻¹ • (S⁻¹ *ᵥ h.ofLp)
  have hcoef : 1 - β / (1 + β * τ) * τ = (1 + β * τ)⁻¹ := by field_simp [hd]; ring
  rw [← hcoef, sub_smul, one_smul]

/-- Quadratic form `hᵀ (S + β h hᵀ)⁻¹ h = τ / (1 + β τ)` where `τ = hᵀ S⁻¹ h`. -/
theorem posDef_dotProduct_inv_add_smul_vecMulVec_mulVec_self {S : Matrix (Fin p) (Fin p) ℝ}
    {β : ℝ} (hS : S.PosDef) (h : EuclideanSpace ℝ (Fin p)) (hβ : 0 ≤ β) :
    h.ofLp ⬝ᵥ ((S + β • Matrix.vecMulVec h.ofLp h.ofLp)⁻¹ *ᵥ h.ofLp) =
      (h.ofLp ⬝ᵥ (S⁻¹ *ᵥ h.ofLp)) / (1 + β * (h.ofLp ⬝ᵥ (S⁻¹ *ᵥ h.ofLp))) := by
  rw [posDef_inv_add_smul_vecMulVec_mulVec_self hS h hβ, dotProduct_smul, smul_eq_mul,
    inv_mul_eq_div]

/-- Annihilation identity `Q_θ * S^{-1/2} * P_m = 0` for `m = S^{-1/2} h` and `θ = S⁻¹ h`. -/
theorem posDef_orthComplProj_mul_posDefInvSqrt_mul_lineProj_eq_zero {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (h : EuclideanSpace ℝ (Fin p)) :
    orthComplProjMatrix (S⁻¹.toEuclideanLin h) * posDefInvSqrt S *
        lineProjMatrix ((posDefInvSqrt S).toEuclideanLin h) = 0 := by
  set m : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin h
  set θ : EuclideanSpace ℝ (Fin p) := S⁻¹.toEuclideanLin h
  have hm_mul : posDefInvSqrt S *ᵥ m.ofLp = θ.ofLp := by
    change posDefInvSqrt S *ᵥ (posDefInvSqrt S *ᵥ h.ofLp) = S⁻¹ *ᵥ h.ofLp
    rw [mulVec_mulVec, hS.posDefInvSqrt_mul_self]
  rw [lineProjMatrix_def, Matrix.mul_smul, Matrix.mul_assoc (orthComplProjMatrix θ), mul_vecMulVec,
    hm_mul, mul_vecMulVec, orthComplProjMatrix_mulVec_self, zero_vecMulVec, smul_zero]

/-- Transpose annihilation identity `P_m * S^{-1/2} * Q_θ = 0` for `m = S^{-1/2} h` and
`θ = S⁻¹ h`. -/
theorem posDef_lineProj_mul_posDefInvSqrt_mul_orthComplProj_eq_zero {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (h : EuclideanSpace ℝ (Fin p)) :
    lineProjMatrix ((posDefInvSqrt S).toEuclideanLin h) * posDefInvSqrt S *
        orthComplProjMatrix (S⁻¹.toEuclideanLin h) = 0 := by
  rw [← transpose_inj, transpose_zero, transpose_mul, transpose_mul, transpose_orthComplProjMatrix,
    hS.isSymm_posDefInvSqrt.eq, transpose_lineProjMatrix, ← Matrix.mul_assoc]
  exact posDef_orthComplProj_mul_posDefInvSqrt_mul_lineProj_eq_zero hS h

/-- Whitened-to-discriminant projection collapse
`Q_θ * S^{-1/2} * Q_m * S^{-1/2} * Q_θ = Q_θ * S⁻¹ * Q_θ` for `m = S^{-1/2} h` and
`θ = S⁻¹ h`. -/
theorem posDef_orthComplProj_posDefInvSqrt_orthComplProj_eq {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (h : EuclideanSpace ℝ (Fin p)) :
    orthComplProjMatrix (S⁻¹.toEuclideanLin h) * posDefInvSqrt S *
        orthComplProjMatrix ((posDefInvSqrt S).toEuclideanLin h) * posDefInvSqrt S *
        orthComplProjMatrix (S⁻¹.toEuclideanLin h) =
      orthComplProjMatrix (S⁻¹.toEuclideanLin h) * S⁻¹ *
        orthComplProjMatrix (S⁻¹.toEuclideanLin h) := by
  rw [orthComplProjMatrix_def ((posDefInvSqrt S).toEuclideanLin h), Matrix.mul_sub, Matrix.mul_one,
    posDef_orthComplProj_mul_posDefInvSqrt_mul_lineProj_eq_zero hS h, sub_zero,
    Matrix.mul_assoc (orthComplProjMatrix (S⁻¹.toEuclideanLin h)), hS.posDefInvSqrt_mul_self]

/-- Sandwiching any linear combination `a • P_m + c • Q_m` between `Q_θ * S^{-1/2}` and
`S^{-1/2} * Q_θ` yields `c • (Q_θ * S⁻¹ * Q_θ)`. -/
theorem posDef_orthComplProj_posDefInvSqrt_combo_eq {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (h : EuclideanSpace ℝ (Fin p)) (a c : ℝ) :
    orthComplProjMatrix (S⁻¹.toEuclideanLin h) * posDefInvSqrt S *
        (a • lineProjMatrix ((posDefInvSqrt S).toEuclideanLin h) +
          c • orthComplProjMatrix ((posDefInvSqrt S).toEuclideanLin h)) *
        posDefInvSqrt S * orthComplProjMatrix (S⁻¹.toEuclideanLin h) =
      c • (orthComplProjMatrix (S⁻¹.toEuclideanLin h) * S⁻¹ *
        orthComplProjMatrix (S⁻¹.toEuclideanLin h)) := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    posDef_orthComplProj_mul_posDefInvSqrt_mul_lineProj_eq_zero hS h, smul_zero, zero_add,
    Matrix.smul_mul, Matrix.smul_mul, posDef_orthComplProj_posDefInvSqrt_orthComplProj_eq hS h]

end RankOnePerturbations

/-! ### 3. Orthogonal-stabilizer characterization of symmetric matrices -/

section OrthogonalStabilizer

variable {p : ℕ}

private def householderMatrix (w : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec w.ofLp w.ofLp

private lemma transpose_householderMatrix (w : EuclideanSpace ℝ (Fin p)) :
    (householderMatrix w)ᵀ = householderMatrix w := by
  rw [householderMatrix, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

private lemma householderMatrix_mul_self {w : EuclideanSpace ℝ (Fin p)} (hw : ‖w‖ = 1) :
    householderMatrix w * householderMatrix w = 1 := by
  have heq : householderMatrix w =
      (1 : Matrix (Fin p) (Fin p) ℝ) + (-2 : ℝ) • Matrix.vecMulVec w.ofLp w.ofLp := by
    rw [householderMatrix, sub_eq_add_neg, ← neg_smul]
  rw [heq, one_add_smul_vecMulVec_mul_unit hw]; norm_num

private lemma householderMatrix_mem_orthogonalGroup {w : EuclideanSpace ℝ (Fin p)}
    (hw : ‖w‖ = 1) :
    householderMatrix w ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_householderMatrix]
  exact householderMatrix_mul_self hw

private lemma householderMatrix_mulVec (w : EuclideanSpace ℝ (Fin p)) (x : Fin p → ℝ) :
    householderMatrix w *ᵥ x = x - (2 * (w.ofLp ⬝ᵥ x)) • w.ofLp := by
  rw [householderMatrix, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec_real, smul_smul]

private lemma householderMatrix_mulVec_of_inner_eq_zero {w v : EuclideanSpace ℝ (Fin p)}
    (hwv : ⟪v, w⟫_ℝ = 0) :
    householderMatrix w *ᵥ v.ofLp = v.ofLp := by
  rw [householderMatrix_mulVec, dotProduct_ofLp_eq_inner, real_inner_comm, hwv, mul_zero,
    zero_smul, sub_zero]

private lemma householderMatrix_mulVec_self {w : EuclideanSpace ℝ (Fin p)} (hw : ‖w‖ = 1) :
    householderMatrix w *ᵥ w.ofLp = -w.ofLp := by
  rw [householderMatrix_mulVec, dotProduct_ofLp_self, hw, one_pow, mul_one]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]; ring

private lemma householderMatrix_swap {w₁ w₂ : EuclideanSpace ℝ (Fin p)}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (hne : w₁ ≠ w₂) :
    ‖‖w₁ - w₂‖⁻¹ • (w₁ - w₂)‖ = 1 ∧
      householderMatrix (‖w₁ - w₂‖⁻¹ • (w₁ - w₂)) *ᵥ w₂.ofLp = w₁.ofLp := by
  set d : EuclideanSpace ℝ (Fin p) := w₁ - w₂
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_norm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
  have hd_sq : ‖d‖ ^ 2 = 2 - 2 * ⟪w₁, w₂⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w₂ w₁, hw₁, hw₂]
    ring
  have hdw₂ : d.ofLp ⬝ᵥ w₂.ofLp = ⟪w₁, w₂⟫_ℝ - 1 := by
    rw [dotProduct_ofLp_eq_inner, inner_sub_left, real_inner_self_eq_norm_sq, hw₂, one_pow]
  have hcoef : 2 * ((‖d‖⁻¹ • d).ofLp ⬝ᵥ w₂.ofLp) * ‖d‖⁻¹ = -1 := by
    have hsmul : (‖d‖⁻¹ • d).ofLp ⬝ᵥ w₂.ofLp = ‖d‖⁻¹ * (d.ofLp ⬝ᵥ w₂.ofLp) := by
      change (‖d‖⁻¹ • d.ofLp) ⬝ᵥ w₂.ofLp = _; rw [smul_dotProduct, smul_eq_mul]
    have h2 : 2 * (d.ofLp ⬝ᵥ w₂.ofLp) = -(‖d‖ ^ 2) := by linarith
    calc
      2 * ((‖d‖⁻¹ • d).ofLp ⬝ᵥ w₂.ofLp) * ‖d‖⁻¹
        = -(‖d‖ ^ 2 * (‖d‖ ^ 2)⁻¹) := by rw [hsmul, sq, mul_inv]; linear_combination ‖d‖⁻¹ ^ 2 * h2
      _ = -1 := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hd_norm)]
  refine ⟨norm_inv_smul_self hd_ne, ?_⟩
  rw [householderMatrix_mulVec]
  change w₂.ofLp - (2 * ((‖d‖⁻¹ • d).ofLp ⬝ᵥ w₂.ofLp)) • (‖d‖⁻¹ • d.ofLp) = w₁.ofLp
  rw [smul_smul, hcoef, neg_one_smul, sub_neg_eq_add]
  ext i; change w₂.ofLp i + (w₁.ofLp i - w₂.ofLp i) = w₁.ofLp i; ring

private lemma mulVec_orth_unit_of_orthogonal_stabilizer {u₁ w : EuclideanSpace ℝ (Fin p)}
    {B : Matrix (Fin p) (Fin p) ℝ}
    (hinv : ∀ O ∈ Matrix.orthogonalGroup (Fin p) ℝ, O *ᵥ u₁.ofLp = u₁.ofLp → B = O * B * Oᵀ)
    (hw : ‖w‖ = 1) (huw : ⟪u₁, w⟫_ℝ = 0) :
    B *ᵥ w.ofLp = (w.ofLp ⬝ᵥ (B *ᵥ w.ofLp)) • w.ofLp := by
  let O := householderMatrix w
  have hO_eq : B = O * B * O := by
    have h := hinv O (householderMatrix_mem_orthogonalGroup hw)
      (householderMatrix_mulVec_of_inner_eq_zero huw)
    rwa [transpose_householderMatrix] at h
  have hcomm : B * O = O * B := by
    calc
      B * O = (O * B * O) * O := by conv_lhs => rw [hO_eq]
      _ = O * B * (O * O) := Matrix.mul_assoc _ _ _
      _ = O * B := by rw [householderMatrix_mul_self hw, Matrix.mul_one]
  have hneg : O *ᵥ (B *ᵥ w.ofLp) = -(B *ᵥ w.ofLp) := by
    rw [mulVec_mulVec, ← hcomm, ← mulVec_mulVec, householderMatrix_mulVec_self hw, mulVec_neg]
  have hexp := householderMatrix_mulVec w (B *ᵥ w.ofLp)
  ext i
  have hi := congr_fun (hneg.symm.trans hexp) i
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linarith

private lemma rayleigh_orth_unit_eq_of_orthogonal_stabilizer
    {u₁ w₁ w₂ : EuclideanSpace ℝ (Fin p)} {B : Matrix (Fin p) (Fin p) ℝ}
    (hinv : ∀ O ∈ Matrix.orthogonalGroup (Fin p) ℝ, O *ᵥ u₁.ofLp = u₁.ofLp → B = O * B * Oᵀ)
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (huw₁ : ⟪u₁, w₁⟫_ℝ = 0) (huw₂ : ⟪u₁, w₂⟫_ℝ = 0) :
    w₁.ofLp ⬝ᵥ (B *ᵥ w₁.ofLp) = w₂.ofLp ⬝ᵥ (B *ᵥ w₂.ofLp) := by
  by_cases h12 : w₁ = w₂
  · rw [h12]
  · obtain ⟨hw, hswap⟩ := householderMatrix_swap hw₁ hw₂ h12
    let w : EuclideanSpace ℝ (Fin p) := ‖w₁ - w₂‖⁻¹ • (w₁ - w₂)
    have huw : ⟪u₁, w⟫_ℝ = 0 := by
      rw [inner_smul_right, inner_sub_right, huw₁, huw₂, sub_self, mul_zero]
    let O := householderMatrix w
    have hB_eq : B = O * B * Oᵀ :=
      hinv O (householderMatrix_mem_orthogonalGroup hw)
        (householderMatrix_mulVec_of_inner_eq_zero huw)
    have hOt_w₂ : Oᵀ *ᵥ w₂.ofLp = w₁.ofLp := (transpose_householderMatrix w).symm ▸ hswap
    symm
    calc
      w₂.ofLp ⬝ᵥ (B *ᵥ w₂.ofLp) = w₂.ofLp ⬝ᵥ ((O * (B * Oᵀ)) *ᵥ w₂.ofLp) := by
        rw [← Matrix.mul_assoc, ← hB_eq]
      _ = (Oᵀ *ᵥ w₂.ofLp) ⬝ᵥ ((B * Oᵀ) *ᵥ w₂.ofLp) := by
        rw [← mulVec_mulVec, dotProduct_mulVec_real]
      _ = w₁.ofLp ⬝ᵥ (B *ᵥ w₁.ofLp) := by rw [← mulVec_mulVec, hOt_w₂]

/-- Any symmetric `p × p` real matrix `B` satisfying `B = O * B * Oᵀ` for all orthogonal matrices
`O` fixing a unit vector `u₁` has the form
`a • vecMulVec u₁.ofLp u₁.ofLp + b • (1 - vecMulVec u₁.ofLp u₁.ofLp)`. -/
theorem eq_smul_vecMulVec_add_orthCompl_of_orthogonal_stabilizer
    {u₁ : EuclideanSpace ℝ (Fin p)} {B : Matrix (Fin p) (Fin p) ℝ} (hu₁ : ‖u₁‖ = 1)
    (hB : B.IsSymm)
    (hinv : ∀ O ∈ Matrix.orthogonalGroup (Fin p) ℝ, O *ᵥ u₁.ofLp = u₁.ofLp → B = O * B * Oᵀ) :
    ∃ a b : ℝ,
      B = a • Matrix.vecMulVec u₁.ofLp u₁.ofLp +
        b • ((1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.vecMulVec u₁.ofLp u₁.ofLp) := by
  set a : ℝ := u₁.ofLp ⬝ᵥ (B *ᵥ u₁.ofLp)
  have hu₁_eig : B *ᵥ u₁.ofLp = a • u₁.ofLp := by
    set r : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (B *ᵥ u₁.ofLp) - a • u₁
    have hur : ⟪u₁, r⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right, ← dotProduct_ofLp_eq_inner,
        real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one, sub_self]
    have hr_zero : r = 0 := by
      by_contra hr_ne
      have hr_norm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr_ne
      let w : EuclideanSpace ℝ (Fin p) := ‖r‖⁻¹ • r
      have hw : ‖w‖ = 1 := norm_inv_smul_self hr_ne
      have huw : ⟪u₁, w⟫_ℝ = 0 := by rw [inner_smul_right, hur, mul_zero]
      set cw : ℝ := w.ofLp ⬝ᵥ (B *ᵥ w.ofLp)
      have hBw : B *ᵥ w.ofLp = cw • w.ofLp :=
        mulVec_orth_unit_of_orthogonal_stabilizer hinv hw huw
      have hwBu₁ : w.ofLp ⬝ᵥ (B *ᵥ u₁.ofLp) = 0 := by
        rw [dotProduct_mulVec_real, hB.eq, hBw, smul_dotProduct, smul_eq_mul,
          dotProduct_ofLp_eq_inner w u₁, real_inner_comm, huw, mul_zero]
      have hwr : w.ofLp ⬝ᵥ r.ofLp = 0 := by
        change w.ofLp ⬝ᵥ (B *ᵥ u₁.ofLp - a • u₁.ofLp) = 0
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hwBu₁, dotProduct_ofLp_eq_inner w u₁,
          real_inner_comm, huw, mul_zero, sub_zero]
      have hwr_pos : w.ofLp ⬝ᵥ r.ofLp = ‖r‖ := by
        change (‖r‖⁻¹ • r.ofLp) ⬝ᵥ r.ofLp = ‖r‖
        rw [smul_dotProduct, smul_eq_mul, dotProduct_ofLp_self, sq, ← mul_assoc,
          inv_mul_cancel₀ hr_norm, one_mul]
      exact hr_norm (hwr_pos.symm.trans hwr)
    exact congr_arg WithLp.ofLp (sub_eq_zero.mp hr_zero)
  have hex_b : ∃ b : ℝ, ∀ y : EuclideanSpace ℝ (Fin p), ⟪u₁, y⟫_ℝ = 0 →
      B *ᵥ y.ofLp = b • y.ofLp := by
    by_cases hex : ∃ w : EuclideanSpace ℝ (Fin p), ‖w‖ = 1 ∧ ⟪u₁, w⟫_ℝ = 0
    · obtain ⟨w₀, hw₀, huw₀⟩ := hex
      refine ⟨w₀.ofLp ⬝ᵥ (B *ᵥ w₀.ofLp), fun y huy ↦ ?_⟩
      by_cases hy : y = 0
      · subst hy; simp
      · have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
        let w : EuclideanSpace ℝ (Fin p) := ‖y‖⁻¹ • y
        have hw : ‖w‖ = 1 := norm_inv_smul_self hy
        have huw : ⟪u₁, w⟫_ℝ = 0 := by rw [inner_smul_right, huy, mul_zero]
        have hbw := rayleigh_orth_unit_eq_of_orthogonal_stabilizer hinv hw hw₀ huw huw₀
        have hBw : B *ᵥ w.ofLp = (w₀.ofLp ⬝ᵥ (B *ᵥ w₀.ofLp)) • w.ofLp := by
          rw [mulVec_orth_unit_of_orthogonal_stabilizer hinv hw huw, hbw]
        have hy_eq : y.ofLp = ‖y‖ • w.ofLp := by
          change y.ofLp = ‖y‖ • (‖y‖⁻¹ • y.ofLp)
          rw [smul_smul, mul_inv_cancel₀ hy_norm, one_smul]
        rw [hy_eq, mulVec_smul, hBw, smul_comm]
    · refine ⟨0, fun y huy ↦ ?_⟩
      by_cases hy : y = 0
      · subst hy; simp
      · exact False.elim (hex ⟨‖y‖⁻¹ • y, norm_inv_smul_self hy,
          by rw [inner_smul_right, huy, mul_zero]⟩)
  obtain ⟨b, hb_orth⟩ := hex_b
  refine ⟨a, b, ?_⟩
  have hmulVec_eq : ∀ x : Fin p → ℝ,
      B *ᵥ x = (a • Matrix.vecMulVec u₁.ofLp u₁.ofLp +
        b • ((1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.vecMulVec u₁.ofLp u₁.ofLp)) *ᵥ x := by
    intro x
    let xE : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    let c : ℝ := ⟪u₁, xE⟫_ℝ
    let y : EuclideanSpace ℝ (Fin p) := xE - c • u₁
    have huy : ⟪u₁, y⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one,
        sub_self]
    have hx_split : x = c • u₁.ofLp + y.ofLp := by
      ext i; change x i = c * u₁.ofLp i + (x i - c * u₁.ofLp i); ring
    have hL : B *ᵥ x = (c * a) • u₁.ofLp + b • y.ofLp := by
      rw [hx_split, mulVec_add, mulVec_smul, hu₁_eig, hb_orth y huy, smul_smul]
    have hR : (a • Matrix.vecMulVec u₁.ofLp u₁.ofLp +
        b • ((1 : Matrix (Fin p) (Fin p) ℝ) - Matrix.vecMulVec u₁.ofLp u₁.ofLp)) *ᵥ x =
        (c * a) • u₁.ofLp + b • y.ofLp := by
      rw [add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec_real,
        dotProduct_ofLp_eq_inner u₁ xE, smul_smul]
      ext i; change a * c * u₁.ofLp i + b * (x i - c * u₁.ofLp i) =
        c * a * u₁.ofLp i + b * (x i - c * u₁.ofLp i); ring
    exact hL.trans hR.symm
  ext i j
  have hcol := congr_fun (hmulVec_eq (Pi.single j 1)) i
  rw [mulVec_single_one, mulVec_single_one] at hcol
  exact hcol

/-- Projection-matrix form of `eq_smul_vecMulVec_add_orthCompl_of_orthogonal_stabilizer`:
any symmetric `B` commuting with the orthogonal stabilizer of unit `u₁` has the form
`a • lineProjMatrix u₁ + b • orthComplProjMatrix u₁`. -/
theorem eq_smul_lineProj_add_orthComplProj_of_orthogonal_stabilizer
    {u₁ : EuclideanSpace ℝ (Fin p)} {B : Matrix (Fin p) (Fin p) ℝ} (hu₁ : ‖u₁‖ = 1)
    (hB : B.IsSymm)
    (hinv : ∀ O ∈ Matrix.orthogonalGroup (Fin p) ℝ, O *ᵥ u₁.ofLp = u₁.ofLp → B = O * B * Oᵀ) :
    ∃ a b : ℝ, B = a • lineProjMatrix u₁ + b • orthComplProjMatrix u₁ := by
  obtain ⟨a, b, hEq⟩ := eq_smul_vecMulVec_add_orthCompl_of_orthogonal_stabilizer hu₁ hB hinv
  exact ⟨a, b, by
    rw [lineProjMatrix_of_norm_eq_one hu₁, orthComplProjMatrix_of_norm_eq_one hu₁, hEq]⟩

end OrthogonalStabilizer

/-! ### 4. Kronecker-sum inversion and Sylvester perturbation of `posDefInvSqrt` -/

section KroneckerSumInverse

variable {p : ℕ}

private lemma kronecker_one_add_smul_vecMulVec_mul_inv_eq_one
    {u : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) {α : ℝ} (hα : -1 < α) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ
        ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) +
      ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)) *
      ((1 / (2 * (α + 2))) •
        ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) +
          (α + 1) •
            (((1 : Matrix (Fin p) (Fin p) ℝ) - (α / (α + 1)) • Matrix.vecMulVec u.ofLp u.ofLp) ⊗ₖ
              ((1 : Matrix (Fin p) (Fin p) ℝ) -
                (α / (α + 1)) • Matrix.vecMulVec u.ofLp u.ofLp)))) =
      1 := by
  set I_p : Matrix (Fin p) (Fin p) ℝ := 1
  set P : Matrix (Fin p) (Fin p) ℝ := Matrix.vecMulVec u.ofLp u.ofLp
  set M : Matrix (Fin p) (Fin p) ℝ := I_p + α • P
  set N : Matrix (Fin p) (Fin p) ℝ := I_p - (α / (α + 1)) • P
  have hα1 : α + 1 ≠ 0 := by linarith
  have hα2 : 2 * (α + 2) ≠ 0 := by linarith
  have hN : N = I_p + (-(α / (α + 1))) • P := by
    change I_p - (α / (α + 1)) • P = I_p + (-(α / (α + 1))) • P; rw [sub_eq_add_neg, neg_smul]
  have hMN : M * N = I_p := by
    have hcoef : α + -(α / (α + 1)) + α * -(α / (α + 1)) = 0 := by field_simp [hα1]; ring
    change (I_p + α • P) * N = I_p
    rw [hN, one_add_smul_vecMulVec_mul_unit hu, hcoef, zero_smul, add_zero]
  have hmul : (α + 1) * -(α / (α + 1)) = -α := by field_simp [hα1]
  have hαN_L : (α + 1) • (N ⊗ₖ I_p) = (α + 1) • (I_p ⊗ₖ I_p) - α • (P ⊗ₖ I_p) := by
    rw [hN, add_kronecker, smul_kronecker, smul_add, smul_smul, hmul, neg_smul, ← sub_eq_add_neg]
  have hαN_R : (α + 1) • (I_p ⊗ₖ N) = (α + 1) • (I_p ⊗ₖ I_p) - α • (I_p ⊗ₖ P) := by
    rw [hN, kronecker_add, kronecker_smul, smul_add, smul_smul, hmul, neg_smul, ← sub_eq_add_neg]
  have hprod :
      (I_p ⊗ₖ M + M ⊗ₖ I_p) * (I_p ⊗ₖ I_p + (α + 1) • (N ⊗ₖ N)) =
        (2 * (α + 2)) • (I_p ⊗ₖ I_p) := by
    have ht1 : (I_p ⊗ₖ M) * (I_p ⊗ₖ I_p) = I_p ⊗ₖ I_p + α • (I_p ⊗ₖ P) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
        show M = I_p + α • P from rfl, kronecker_add, kronecker_smul]
    have ht2 : (I_p ⊗ₖ M) * ((α + 1) • (N ⊗ₖ N)) =
        (α + 1) • (I_p ⊗ₖ I_p) - α • (P ⊗ₖ I_p) := by
      rw [Matrix.mul_smul, ← mul_kronecker_mul, Matrix.one_mul, hMN, hαN_L]
    have ht3 : (M ⊗ₖ I_p) * (I_p ⊗ₖ I_p) = I_p ⊗ₖ I_p + α • (P ⊗ₖ I_p) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
        show M = I_p + α • P from rfl, add_kronecker, smul_kronecker]
    have ht4 : (M ⊗ₖ I_p) * ((α + 1) • (N ⊗ₖ N)) =
        (α + 1) • (I_p ⊗ₖ I_p) - α • (I_p ⊗ₖ P) := by
      rw [Matrix.mul_smul, ← mul_kronecker_mul, Matrix.one_mul, hMN, hαN_R]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ht1, ht2, ht3, ht4]
    ext ij kl; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [Matrix.mul_smul, hprod, smul_smul, one_div_mul_cancel hα2, one_smul]
  exact one_kronecker_one

/-- Invertibility of the rank-one Kronecker sum
`1 ⊗ₖ (1 + α • u uᵀ) + (1 + α • u uᵀ) ⊗ₖ 1` for unit `u` and `-1 < α`. -/
theorem isUnit_kronecker_one_add_smul_vecMulVec {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : -1 < α) :
    IsUnit ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ
        ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) +
      ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  have hdet := congr_arg Matrix.det (kronecker_one_add_smul_vecMulVec_mul_inv_eq_one hu hα)
  rw [det_mul, det_one] at hdet
  exact (isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hdet)

/-- Closed-form inverse of `1 ⊗ₖ (1 + α • u uᵀ) + (1 + α • u uᵀ) ⊗ₖ 1` for unit `u` and
`-1 < α`. -/
theorem inv_kronecker_one_add_smul_vecMulVec {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : -1 < α) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ
        ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) +
      ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      (1 / (2 * (α + 2))) •
        ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) +
          (α + 1) •
            (((1 : Matrix (Fin p) (Fin p) ℝ) - (α / (α + 1)) • Matrix.vecMulVec u.ofLp u.ofLp) ⊗ₖ
              ((1 : Matrix (Fin p) (Fin p) ℝ) -
                (α / (α + 1)) • Matrix.vecMulVec u.ofLp u.ofLp))) :=
  inv_eq_right_inv (kronecker_one_add_smul_vecMulVec_mul_inv_eq_one hu hα)

/-- Invertibility of `1 ⊗ₖ (1 + α • u uᵀ) + (1 + α • u uᵀ) ⊗ₖ 1` for unit `u` and `0 ≤ α`. -/
theorem isUnit_kronecker_one_add_smul_vecMulVec_of_nonneg {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : 0 ≤ α) :
    IsUnit ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ
        ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) +
      ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ)) :=
  isUnit_kronecker_one_add_smul_vecMulVec hu (by linarith)

/-- Closed-form inverse of `1 ⊗ₖ (1 + α • u uᵀ) + (1 + α • u uᵀ) ⊗ₖ 1` for unit `u` and
`0 ≤ α`. -/
theorem inv_kronecker_one_add_smul_vecMulVec_of_nonneg {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : 0 ≤ α) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ
        ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) +
      ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      (1 / (2 * (α + 2))) •
        ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) +
          (α + 1) •
            (((1 : Matrix (Fin p) (Fin p) ℝ) - (α / (α + 1)) • Matrix.vecMulVec u.ofLp u.ofLp) ⊗ₖ
              ((1 : Matrix (Fin p) (Fin p) ℝ) -
                (α / (α + 1)) • Matrix.vecMulVec u.ofLp u.ofLp))) :=
  inv_kronecker_one_add_smul_vecMulVec hu (by linarith)

/-- `Matrix.kroneckerSum` form of `isUnit_kronecker_one_add_smul_vecMulVec`. -/
theorem isUnit_kroneckerSum_one_add_smul_vecMulVec {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : -1 < α) :
    IsUnit (kroneckerSum
      ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp)
      ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp)) := by
  rw [kroneckerSum_def, add_comm]
  exact isUnit_kronecker_one_add_smul_vecMulVec hu hα

/-- `Matrix.kroneckerSum` form of `inv_kronecker_one_add_smul_vecMulVec`. -/
theorem inv_kroneckerSum_one_add_smul_vecMulVec {u : EuclideanSpace ℝ (Fin p)} {α : ℝ}
    (hu : ‖u‖ = 1) (hα : -1 < α) :
    (kroneckerSum
      ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp)
      ((1 : Matrix (Fin p) (Fin p) ℝ) + α • Matrix.vecMulVec u.ofLp u.ofLp))⁻¹ =
      (1 / (2 * (α + 2))) •
        ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) +
          (α + 1) •
            (((1 : Matrix (Fin p) (Fin p) ℝ) - (α / (α + 1)) • Matrix.vecMulVec u.ofLp u.ofLp) ⊗ₖ
              ((1 : Matrix (Fin p) (Fin p) ℝ) -
                (α / (α + 1)) • Matrix.vecMulVec u.ofLp u.ofLp))) := by
  rw [kroneckerSum_def, add_comm]
  exact inv_kronecker_one_add_smul_vecMulVec hu hα

end KroneckerSumInverse

section SylvesterPerturbation

open scoped Matrix.Norms.Frobenius

variable {p : ℕ}

private lemma frobenius_norm_sq_eq_trace_transpose_mul (M : Matrix (Fin p) (Fin p) ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_inner_eq_trace_transpose_mul (A B : Matrix (Fin p) (Fin p) ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]

private lemma frobenius_norm_mul_mul_le (A B C : Matrix (Fin p) (Fin p) ℝ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (frobenius_norm_mul (A * B) C).trans
    (mul_le_mul_of_nonneg_right (frobenius_norm_mul A B) (norm_nonneg C))

private lemma frobenius_norm_vecMulVec_self (x : Fin p → ℝ) :
    ‖Matrix.vecMulVec x x‖ = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p))‖ ^ 2 := by
  have htr : ((Matrix.vecMulVec x x)ᵀ * Matrix.vecMulVec x x).trace =
      (‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p))‖ ^ 2) ^ 2 := by
    rw [transpose_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul, smul_eq_mul]
    have hdiag : (Matrix.vecMulVec x x).trace = x ⬝ᵥ x := by
      simp [Matrix.trace, diag_apply, vecMulVec_apply, dotProduct]
    rw [hdiag, ← sq, dotProduct_ofLp_self (WithLp.toLp 2 x)]
  have hsq : ‖Matrix.vecMulVec x x‖ ^ 2 =
      (‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p))‖ ^ 2) ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, htr]
  nlinarith [norm_nonneg (Matrix.vecMulVec x x),
    sq_nonneg ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin p))‖]

private lemma posDef_one_add_of_isSymm_of_norm_lt {E : Matrix (Fin p) (Fin p) ℝ}
    (hE : E.IsSymm) (hnorm : ‖E‖ < 1) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) + E).PosDef := by
  have hherm : ((1 : Matrix (Fin p) (Fin p) ℝ) + E).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_one, hE.eq]
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  let xE : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  have hx_pos : 0 < ‖xE‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx (congr_arg WithLp.ofLp h0))
  have hquad_E : x ⬝ᵥ (E *ᵥ x) = ⟪E, Matrix.vecMulVec x x⟫_ℝ := by
    rw [frobenius_inner_eq_trace_transpose_mul, hE.eq, mul_vecMulVec]
    simp [Matrix.trace, diag_apply, vecMulVec_apply, dotProduct, mul_comm]
  have habs_E : |x ⬝ᵥ (E *ᵥ x)| ≤ ‖E‖ * ‖xE‖ ^ 2 := by
    rw [hquad_E, ← frobenius_norm_vecMulVec_self x]
    exact abs_real_inner_le_norm E (Matrix.vecMulVec x x)
  have hquad : star x ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ) + E) *ᵥ x =
      ‖xE‖ ^ 2 + x ⬝ᵥ (E *ᵥ x) := by
    rw [star_trivial, add_mulVec, one_mulVec, dotProduct_add, dotProduct_ofLp_self xE]
  rw [hquad]
  nlinarith [neg_le_of_abs_le habs_E]

private lemma posDef_of_isSymm_of_norm_posDefInvSqrt_conj_lt {C₀ C : Matrix (Fin p) (Fin p) ℝ}
    (hC₀ : C₀.PosDef) (hC_symm : C.IsSymm)
    (hE_norm : ‖posDefInvSqrt C₀ * (C - C₀) * posDefInvSqrt C₀‖ < 1) :
    C.PosDef := by
  set S₀ := covSqrt C₀
  set A₀ := posDefInvSqrt C₀
  have hC₀_symm : C₀ᵀ = C₀ := by rw [← conjTranspose_eq_transpose_of_trivial, hC₀.isHermitian.eq]
  have hE_symm : (A₀ * (C - C₀) * A₀).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hC₀.isSymm_posDefInvSqrt.eq, transpose_sub,
      hC_symm.eq, hC₀_symm, Matrix.mul_assoc]
  have h1E_pd := posDef_one_add_of_isSymm_of_norm_lt hE_symm hE_norm
  have hC_cong : C = S₀ * ((1 : Matrix (Fin p) (Fin p) ℝ) + A₀ * (C - C₀) * A₀) * star S₀ := by
    have hS₀_star : star S₀ = S₀ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, (isSymm_covSqrt C₀).eq]
    rw [hS₀_star, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
      hC₀.posSemidef.covSqrt_mul_self]
    have hmid : S₀ * (A₀ * (C - C₀) * A₀) * S₀ = C - C₀ := by
      calc
        S₀ * (A₀ * (C - C₀) * A₀) * S₀
          = (S₀ * A₀) * (C - C₀) * (A₀ * S₀) := by simp only [Matrix.mul_assoc]
        _ = C - C₀ := by rw [hC₀.covSqrt_mul_posDefInvSqrt, hC₀.posDefInvSqrt_mul_covSqrt,
          Matrix.one_mul, Matrix.mul_one]
    rw [hmid, add_sub_cancel]
  rw [hC_cong]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hC₀.posDef_covSqrt.isUnit).mpr h1E_pd

private lemma posDefInvSqrt_sylvester_remainder_eq {C₀ C : Matrix (Fin p) (Fin p) ℝ}
    (hC₀ : C₀.PosDef) (hC : C.PosDef) :
    covSqrt C₀ * (posDefInvSqrt C - posDefInvSqrt C₀) +
        (posDefInvSqrt C - posDefInvSqrt C₀) * covSqrt C₀ +
        posDefInvSqrt C₀ * (C - C₀) * posDefInvSqrt C₀ =
      -((posDefInvSqrt C - posDefInvSqrt C₀) * C₀ * (posDefInvSqrt C - posDefInvSqrt C₀) +
        posDefInvSqrt C₀ * (C - C₀) * (posDefInvSqrt C - posDefInvSqrt C₀) +
        (posDefInvSqrt C - posDefInvSqrt C₀) * (C - C₀) * posDefInvSqrt C) := by
  set S₀ := covSqrt C₀; set A₀ := posDefInvSqrt C₀
  set S := covSqrt C; set A := posDefInvSqrt C
  set ΔC := C - C₀; set ΔA := A - A₀
  have hACA : A * C * A = 1 := by
    rw [← hC.posSemidef.covSqrt_mul_self]
    calc A * (S * S) * A = (A * S) * (S * A) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hC.posDefInvSqrt_mul_covSqrt, hC.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
  have hA₀C₀A₀ : A₀ * C₀ * A₀ = 1 := by
    rw [← hC₀.posSemidef.covSqrt_mul_self]
    calc A₀ * (S₀ * S₀) * A₀ = (A₀ * S₀) * (S₀ * A₀) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hC₀.posDefInvSqrt_mul_covSqrt, hC₀.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
  have hA₀C₀ : A₀ * C₀ = S₀ := by
    rw [← hC₀.posSemidef.covSqrt_mul_self, ← Matrix.mul_assoc, hC₀.posDefInvSqrt_mul_covSqrt,
      Matrix.one_mul]
  have hC₀A₀ : C₀ * A₀ = S₀ := by
    rw [← hC₀.posSemidef.covSqrt_mul_self, Matrix.mul_assoc, hC₀.covSqrt_mul_posDefInvSqrt,
      Matrix.mul_one]
  have hA_split : A = A₀ + ΔA := (add_sub_cancel A₀ A).symm
  have hC_split : C = C₀ + ΔC := (add_sub_cancel C₀ C).symm
  calc
    S₀ * ΔA + ΔA * S₀ + A₀ * ΔC * A₀
      = (A₀ * C₀) * ΔA + ΔA * (C₀ * A₀) + A₀ * ΔC * A₀ := by rw [hA₀C₀, hC₀A₀]
    _ = ((A₀ + ΔA) * (C₀ + ΔC) * (A₀ + ΔA) - A₀ * C₀ * A₀) -
          (ΔA * C₀ * ΔA + A₀ * ΔC * ΔA + ΔA * ΔC * (A₀ + ΔA)) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = -(ΔA * C₀ * ΔA + A₀ * ΔC * ΔA + ΔA * ΔC * A) := by
      rw [← hA_split, ← hC_split, hACA, hA₀C₀A₀, sub_self, zero_sub]

/-- Global Frobenius Lipschitz continuity of `covSqrt` at any positive-definite matrix `C₀` across
the positive-semidefinite cone: for every `C.PosSemidef`,
`‖covSqrt C - covSqrt C₀‖ ≤ ‖posDefInvSqrt (covSqrt C₀)‖ ^ 2 * ‖C - C₀‖`. -/
theorem posDef_norm_covSqrt_sub_le {C₀ C : Matrix (Fin p) (Fin p) ℝ}
    (hC₀ : C₀.PosDef) (hC : C.PosSemidef) :
    ‖covSqrt C - covSqrt C₀‖ ≤ ‖posDefInvSqrt (covSqrt C₀)‖ ^ 2 * ‖C - C₀‖ := by
  set S : Matrix (Fin p) (Fin p) ℝ := covSqrt C
  set S₀ : Matrix (Fin p) (Fin p) ℝ := covSqrt C₀
  set X : Matrix (Fin p) (Fin p) ℝ := S - S₀
  have hS_psd : S.PosSemidef := posSemidef_covSqrt C
  have hS₀_pd : S₀.PosDef := hC₀.posDef_covSqrt
  have hsylv : S * X + X * S₀ = C - C₀ := by
    calc
      S * (S - S₀) + (S - S₀) * S₀ = S * S - S * S₀ + (S * S₀ - S₀ * S₀) := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = S * S - S₀ * S₀ := by abel
      _ = C - C₀ := by rw [hC.covSqrt_mul_self, hC₀.posSemidef.covSqrt_mul_self]
  set R : Matrix (Fin p) (Fin p) ℝ := covSqrt S
  have hSX_nonneg : 0 ≤ ⟪X, S * X⟫_ℝ := by
    have hRR : R * R = S := hS_psd.covSqrt_mul_self
    have hR_symm : Rᵀ = R := isSymm_covSqrt S
    have heq : ⟪X, S * X⟫_ℝ = ‖R * X‖ ^ 2 := by
      rw [frobenius_inner_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
        transpose_mul, hR_symm, ← hRR]
      simp only [Matrix.mul_assoc]
    exact heq ▸ sq_nonneg ‖R * X‖
  set R₀ : Matrix (Fin p) (Fin p) ℝ := covSqrt S₀
  have hXS₀_eq : ⟪X, X * S₀⟫_ℝ = ‖X * R₀‖ ^ 2 := by
    have hR₀R₀ : R₀ * R₀ = S₀ := hS₀_pd.posSemidef.covSqrt_mul_self
    have hR₀_symm : R₀ᵀ = R₀ := isSymm_covSqrt S₀
    rw [frobenius_inner_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
      transpose_mul, hR₀_symm, ← hR₀R₀]
    calc
      (Xᵀ * (X * (R₀ * R₀))).trace = ((Xᵀ * X * R₀) * R₀).trace := by simp only [Matrix.mul_assoc]
      _ = (R₀ * (Xᵀ * X * R₀)).trace := trace_mul_comm _ R₀
      _ = (R₀ * Xᵀ * (X * R₀)).trace := by simp only [Matrix.mul_assoc]
  have hX_le : ‖X‖ ≤ ‖X * R₀‖ * ‖posDefInvSqrt S₀‖ := by
    have hX_id : X = (X * R₀) * posDefInvSqrt S₀ := by
      rw [Matrix.mul_assoc, hS₀_pd.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
    conv_lhs => rw [hX_id]
    exact frobenius_norm_mul (X * R₀) (posDefInvSqrt S₀)
  have hX_sq : ‖X‖ ^ 2 ≤ ‖posDefInvSqrt S₀‖ ^ 2 * (‖X‖ * ‖C - C₀‖) := by
    have hmul_sq : ‖X‖ ^ 2 ≤ ‖X * R₀‖ ^ 2 * ‖posDefInvSqrt S₀‖ ^ 2 := by
      nlinarith [norm_nonneg X, mul_nonneg (norm_nonneg (X * R₀)) (norm_nonneg (posDefInvSqrt S₀))]
    have hinner_le : ⟪X, X * S₀⟫_ℝ ≤ ‖X‖ * ‖C - C₀‖ := by
      calc
        ⟪X, X * S₀⟫_ℝ ≤ ⟪X, S * X⟫_ℝ + ⟪X, X * S₀⟫_ℝ := le_add_of_nonneg_left hSX_nonneg
        _ = ⟪X, C - C₀⟫_ℝ := by rw [← inner_add_right, hsylv]
        _ ≤ ‖X‖ * ‖C - C₀‖ := real_inner_le_norm X (C - C₀)
    rw [← hXS₀_eq] at hmul_sq
    nlinarith [sq_nonneg ‖posDefInvSqrt S₀‖]
  by_cases hX0 : ‖X‖ = 0
  · rw [hX0]; exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  · nlinarith [lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX0)]

/-- **Quantitative quadratic-error Sylvester perturbation bound for `posDefInvSqrt`**: near any
positive-definite matrix `C₀`, every symmetric perturbation `C` within Frobenius distance `δ` is
positive definite and satisfies
`‖covSqrt C₀ * (posDefInvSqrt C - posDefInvSqrt C₀) +
  (posDefInvSqrt C - posDefInvSqrt C₀) * covSqrt C₀ +
  posDefInvSqrt C₀ * (C - C₀) * posDefInvSqrt C₀‖ ≤ K * ‖C - C₀‖ ^ 2`. -/
theorem posDefInvSqrt_sub_sylvester_bound {C₀ : Matrix (Fin p) (Fin p) ℝ} (hC₀ : C₀.PosDef) :
    ∃ δ > 0, ∃ K > 0, ∀ C : Matrix (Fin p) (Fin p) ℝ, C.IsSymm → ‖C - C₀‖ < δ →
      C.PosDef ∧
        ‖covSqrt C₀ * (posDefInvSqrt C - posDefInvSqrt C₀) +
            (posDefInvSqrt C - posDefInvSqrt C₀) * covSqrt C₀ +
            posDefInvSqrt C₀ * (C - C₀) * posDefInvSqrt C₀‖ ≤
          K * ‖C - C₀‖ ^ 2 := by
  set S₀ : Matrix (Fin p) (Fin p) ℝ := covSqrt C₀
  set A₀ : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt C₀
  set L : ℝ := ‖posDefInvSqrt S₀‖ ^ 2
  have hL_nn : 0 ≤ L := sq_nonneg _
  set denom : ℝ := 2 * ((‖A₀‖ ^ 2 + ‖A₀‖ + 1) * (L + 1))
  have hdenom_pos : 0 < denom := by
    have : 0 < ‖A₀‖ ^ 2 + ‖A₀‖ + 1 := by positivity
    have : 0 < L + 1 := by positivity
    positivity
  set M₁ : ℝ := 2 * ‖A₀‖ ^ 2 * L
  set K : ℝ := M₁ ^ 2 * ‖C₀‖ + 3 * ‖A₀‖ * M₁ + 1
  refine ⟨denom⁻¹, inv_pos.mpr hdenom_pos, K, by positivity, fun C hC_symm hC_dist ↦ ?_⟩
  have hprod_lt : (‖A₀‖ ^ 2 + ‖A₀‖ + 1) * (L + 1) * ‖C - C₀‖ < 1 / 2 := by
    have hlt : denom * ‖C - C₀‖ < 1 := by
      simpa only [mul_inv_cancel₀ hdenom_pos.ne'] using mul_lt_mul_of_pos_left hC_dist hdenom_pos
    dsimp only [denom] at hlt; linarith
  have hE_norm : ‖A₀ * (C - C₀) * A₀‖ < 1 := by
    have h1 : ‖A₀ * (C - C₀) * A₀‖ ≤ ‖A₀‖ ^ 2 * ‖C - C₀‖ := by
      simpa [sq, mul_assoc, mul_left_comm, mul_comm] using
        frobenius_norm_mul_mul_le A₀ (C - C₀) A₀
    have hcoef : ‖A₀‖ ^ 2 ≤ (‖A₀‖ ^ 2 + ‖A₀‖ + 1) * (L + 1) := by
      nlinarith [norm_nonneg A₀, sq_nonneg ‖A₀‖, hL_nn]
    linarith [mul_le_mul_of_nonneg_right hcoef (norm_nonneg (C - C₀))]
  have hC_pd : C.PosDef := posDef_of_isSymm_of_norm_posDefInvSqrt_conj_lt hC₀ hC_symm hE_norm
  refine ⟨hC_pd, ?_⟩
  set S := covSqrt C; set A := posDefInvSqrt C
  set ΔC := C - C₀; set ΔA := A - A₀
  have hΔS_le : ‖S - S₀‖ ≤ L * ‖ΔC‖ := posDef_norm_covSqrt_sub_le hC₀ hC_pd.posSemidef
  have hA₀ΔS_lt : ‖A₀‖ * ‖S - S₀‖ ≤ 1 / 2 := by
    have h1 : ‖A₀‖ * ‖S - S₀‖ ≤ (‖A₀‖ * L) * ‖ΔC‖ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hΔS_le (norm_nonneg A₀)
    have hcoef : ‖A₀‖ * L ≤ (‖A₀‖ ^ 2 + ‖A₀‖ + 1) * (L + 1) := by
      nlinarith [norm_nonneg A₀, sq_nonneg ‖A₀‖, hL_nn]
    linarith [mul_le_mul_of_nonneg_right hcoef (norm_nonneg ΔC)]
  have hΔA_eq : ΔA = -(A * (S - S₀) * A₀) := by
    calc
      A - A₀ = A * (S₀ * A₀) - (A * S) * A₀ := by
        rw [hC₀.covSqrt_mul_posDefInvSqrt, Matrix.mul_one, hC_pd.posDefInvSqrt_mul_covSqrt,
          Matrix.one_mul]
      _ = -(A * (S - S₀) * A₀) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, neg_sub]
  have hA_bound : ‖A‖ ≤ 2 * ‖A₀‖ := by
    have hA_eq : A = A₀ - A * (S - S₀) * A₀ := by
      calc A = A₀ + ΔA := (add_sub_cancel A₀ A).symm
        _ = A₀ - A * (S - S₀) * A₀ := by rw [hΔA_eq, ← sub_eq_add_neg]
    have htri : ‖A‖ ≤ ‖A₀‖ + ‖A * (S - S₀) * A₀‖ := by
      conv_lhs => rw [hA_eq]
      exact norm_sub_le A₀ _
    have hprod : ‖A * (S - S₀) * A₀‖ ≤ ‖A‖ * (‖A₀‖ * ‖S - S₀‖) := by
      simpa only [mul_assoc, mul_comm ‖S - S₀‖ ‖A₀‖] using frobenius_norm_mul_mul_le A (S - S₀) A₀
    nlinarith [norm_nonneg A]
  have hΔA_bound : ‖ΔA‖ ≤ M₁ * ‖ΔC‖ := by
    rw [hΔA_eq, norm_neg]
    calc
      ‖A * (S - S₀) * A₀‖ ≤ ‖A‖ * ‖S - S₀‖ * ‖A₀‖ := frobenius_norm_mul_mul_le A (S - S₀) A₀
      _ ≤ (2 * ‖A₀‖) * (L * ‖ΔC‖) * ‖A₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hA_bound hΔS_le (norm_nonneg _) (by positivity)) (norm_nonneg A₀)
      _ = M₁ * ‖ΔC‖ := by dsimp only [M₁]; ring
  rw [posDefInvSqrt_sylvester_remainder_eq hC₀ hC_pd, norm_neg]
  have ht1 : ‖ΔA * C₀ * ΔA‖ ≤ M₁ ^ 2 * ‖C₀‖ * ‖ΔC‖ ^ 2 := by
    calc
      ‖ΔA * C₀ * ΔA‖ ≤ ‖ΔA‖ * ‖C₀‖ * ‖ΔA‖ := frobenius_norm_mul_mul_le ΔA C₀ ΔA
      _ = ‖C₀‖ * (‖ΔA‖ * ‖ΔA‖) := by ring
      _ ≤ ‖C₀‖ * ((M₁ * ‖ΔC‖) * (M₁ * ‖ΔC‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hΔA_bound hΔA_bound (norm_nonneg _) (by positivity)) (norm_nonneg C₀)
      _ = M₁ ^ 2 * ‖C₀‖ * ‖ΔC‖ ^ 2 := by ring
  have ht2 : ‖A₀ * ΔC * ΔA‖ ≤ ‖A₀‖ * M₁ * ‖ΔC‖ ^ 2 := by
    calc
      ‖A₀ * ΔC * ΔA‖ ≤ ‖A₀‖ * ‖ΔC‖ * ‖ΔA‖ := frobenius_norm_mul_mul_le A₀ ΔC ΔA
      _ ≤ ‖A₀‖ * ‖ΔC‖ * (M₁ * ‖ΔC‖) :=
        mul_le_mul_of_nonneg_left hΔA_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖A₀‖ * M₁ * ‖ΔC‖ ^ 2 := by ring
  have ht3 : ‖ΔA * ΔC * A‖ ≤ 2 * ‖A₀‖ * M₁ * ‖ΔC‖ ^ 2 := by
    calc
      ‖ΔA * ΔC * A‖ ≤ ‖ΔA‖ * ‖ΔC‖ * ‖A‖ := frobenius_norm_mul_mul_le ΔA ΔC A
      _ ≤ (M₁ * ‖ΔC‖) * ‖ΔC‖ * (2 * ‖A₀‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hΔA_bound (norm_nonneg _)) hA_bound
          (norm_nonneg _) (by positivity)
      _ = 2 * ‖A₀‖ * M₁ * ‖ΔC‖ ^ 2 := by ring
  have hsum : ‖ΔA * C₀ * ΔA + A₀ * ΔC * ΔA + ΔA * ΔC * A‖ ≤
      ‖ΔA * C₀ * ΔA‖ + ‖A₀ * ΔC * ΔA‖ + ‖ΔA * ΔC * A‖ := by
    linarith [norm_add_le (ΔA * C₀ * ΔA + A₀ * ΔC * ΔA) (ΔA * ΔC * A),
      norm_add_le (ΔA * C₀ * ΔA) (A₀ * ΔC * ΔA)]
  dsimp only [K]
  nlinarith [sq_nonneg ‖ΔC‖]

/-- **Directional orthogonal linearization bound for `posDefInvSqrt`** around
`C₀ = 1 + β • vecMulVec m.ofLp m.ofLp` (`0 ≤ β`): there exist `δ > 0` and `K > 0` such that for
every symmetric `C` with `‖C - C₀‖ < δ` and every `t` satisfying `⟪m, t⟫_ℝ = 0`, `C` is positive
definite and
`|t ⬝ᵥ ((posDefInvSqrt C - posDefInvSqrt C₀) *ᵥ m) +
  (Real.sqrt (1 + β * ‖m‖ ^ 2) * (1 + Real.sqrt (1 + β * ‖m‖ ^ 2)))⁻¹ *
    (t ⬝ᵥ ((C - C₀) *ᵥ m))| ≤ K * ‖t‖ * ‖m‖ * ‖C - C₀‖ ^ 2`. -/
theorem posDefInvSqrt_one_add_smul_vecMulVec_orth_linearization_bound
    (m : EuclideanSpace ℝ (Fin p)) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ δ > 0, ∃ K > 0,
      ∀ C : Matrix (Fin p) (Fin p) ℝ, C.IsSymm →
        ‖C - ((1 : Matrix (Fin p) (Fin p) ℝ) + β • Matrix.vecMulVec m.ofLp m.ofLp)‖ < δ →
        C.PosDef ∧
          ∀ t : EuclideanSpace ℝ (Fin p), ⟪m, t⟫_ℝ = 0 →
            |t.ofLp ⬝ᵥ
                ((posDefInvSqrt C -
                    posDefInvSqrt
                      ((1 : Matrix (Fin p) (Fin p) ℝ) +
                        β • Matrix.vecMulVec m.ofLp m.ofLp)) *ᵥ m.ofLp) +
              (Real.sqrt (1 + β * ‖m‖ ^ 2) * (1 + Real.sqrt (1 + β * ‖m‖ ^ 2)))⁻¹ *
                (t.ofLp ⬝ᵥ
                  ((C - ((1 : Matrix (Fin p) (Fin p) ℝ) +
                      β • Matrix.vecMulVec m.ofLp m.ofLp)) *ᵥ m.ofLp))| ≤
              K * ‖t‖ * ‖m‖ *
                ‖C - ((1 : Matrix (Fin p) (Fin p) ℝ) +
                    β • Matrix.vecMulVec m.ofLp m.ofLp)‖ ^ 2 := by
  set C₀ : Matrix (Fin p) (Fin p) ℝ := 1 + β • Matrix.vecMulVec m.ofLp m.ofLp
  have hC₀ : C₀.PosDef := posDef_one_add_smul_vecMulVec m hβ
  obtain ⟨δ, hδ_pos, K, hK_pos, hbound⟩ := posDefInvSqrt_sub_sylvester_bound hC₀
  refine ⟨δ, hδ_pos, K, hK_pos, fun C hC_symm hC_dist ↦ ?_⟩
  obtain ⟨hC_pd, hR_norm⟩ := hbound C hC_symm hC_dist
  refine ⟨hC_pd, fun t hmt ↦ ?_⟩
  set s : ℝ := Real.sqrt (1 + β * ‖m‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [mul_nonneg hβ (sq_nonneg ‖m‖)])
  have h1s_pos : 0 < 1 + s := by linarith
  set S₀ := covSqrt C₀; set A₀ := posDefInvSqrt C₀
  set ΔA := posDefInvSqrt C - A₀; set ΔC := C - C₀
  set R := S₀ * ΔA + ΔA * S₀ + A₀ * ΔC * A₀
  have hS₀_m : S₀ *ᵥ m.ofLp = s • m.ofLp := by
    rw [show S₀ = covSqrt C₀ from rfl, covSqrt_one_add_smul_vecMulVec m hβ, add_mulVec,
      one_mulVec, smul_mulVec, lineProjMatrix_mulVec_self]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hS₀_t : S₀ *ᵥ t.ofLp = t.ofLp := by
    rw [show S₀ = covSqrt C₀ from rfl, covSqrt_one_add_smul_vecMulVec m hβ, add_mulVec,
      one_mulVec, smul_mulVec, lineProjMatrix_mulVec_of_inner_eq_zero hmt, smul_zero, add_zero]
  have htR :
      t.ofLp ⬝ᵥ (R *ᵥ m.ofLp) =
        (1 + s) * (t.ofLp ⬝ᵥ (ΔA *ᵥ m.ofLp)) + s⁻¹ * (t.ofLp ⬝ᵥ (ΔC *ᵥ m.ofLp)) := by
    have ht1 : t.ofLp ⬝ᵥ ((S₀ * ΔA) *ᵥ m.ofLp) = t.ofLp ⬝ᵥ (ΔA *ᵥ m.ofLp) := by
      rw [← mulVec_mulVec, dotProduct_mulVec_real, (isSymm_covSqrt C₀).eq, hS₀_t]
    have ht2 : t.ofLp ⬝ᵥ ((ΔA * S₀) *ᵥ m.ofLp) = s * (t.ofLp ⬝ᵥ (ΔA *ᵥ m.ofLp)) := by
      rw [← mulVec_mulVec, hS₀_m, mulVec_smul, dotProduct_smul, smul_eq_mul]
    have ht3 : t.ofLp ⬝ᵥ ((A₀ * ΔC * A₀) *ᵥ m.ofLp) = s⁻¹ * (t.ofLp ⬝ᵥ (ΔC *ᵥ m.ofLp)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec_real, hC₀.isSymm_posDefInvSqrt.eq,
        posDefInvSqrt_mulVec_of_inner_eq_zero hmt hβ, ← mulVec_mulVec,
        posDefInvSqrt_mulVec_self m hβ, mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [show R = S₀ * ΔA + ΔA * S₀ + A₀ * ΔC * A₀ from rfl, add_mulVec, add_mulVec,
      dotProduct_add, dotProduct_add, ht1, ht2, ht3]; ring
  have hlin_eq :
      t.ofLp ⬝ᵥ (ΔA *ᵥ m.ofLp) + (s * (1 + s))⁻¹ * (t.ofLp ⬝ᵥ (ΔC *ᵥ m.ofLp)) =
        (1 + s)⁻¹ * (t.ofLp ⬝ᵥ (R *ᵥ m.ofLp)) := by
    rw [htR, mul_inv]; field_simp [hs_pos.ne', h1s_pos.ne']
  have habs_R : |t.ofLp ⬝ᵥ (R *ᵥ m.ofLp)| ≤ ‖R‖ * ‖t‖ * ‖m‖ := by
    have htr : t.ofLp ⬝ᵥ (R *ᵥ m.ofLp) = ⟪R, Matrix.vecMulVec t.ofLp m.ofLp⟫_ℝ := by
      rw [frobenius_real_inner_eq_sum_mul]
      simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hnorm_tm : ‖Matrix.vecMulVec t.ofLp m.ofLp‖ ≤ ‖t‖ * ‖m‖ := by
      have hfac : Matrix.vecMulVec t.ofLp m.ofLp =
          replicateCol Unit t.ofLp * replicateRow Unit m.ofLp := by
        ext i j; simp [Matrix.mul_apply, vecMulVec_apply]
      rw [hfac]
      simpa only [frobenius_norm_replicateCol, frobenius_norm_replicateRow, WithLp.toLp_ofLp] using
        frobenius_norm_mul (replicateCol Unit t.ofLp) (replicateRow Unit m.ofLp)
    rw [htr]
    exact (abs_real_inner_le_norm R _).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hnorm_tm (norm_nonneg R))
  rw [hlin_eq, abs_mul, abs_of_pos (inv_pos.mpr h1s_pos)]
  have h1s_inv_le : (1 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  calc
    (1 + s)⁻¹ * |t.ofLp ⬝ᵥ (R *ᵥ m.ofLp)| ≤ 1 * |t.ofLp ⬝ᵥ (R *ᵥ m.ofLp)| :=
      mul_le_mul_of_nonneg_right h1s_inv_le (abs_nonneg _)
    _ ≤ ‖R‖ * ‖t‖ * ‖m‖ := by rw [one_mul]; exact habs_R
    _ ≤ (K * ‖ΔC‖ ^ 2) * ‖t‖ * ‖m‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg t)) (norm_nonneg m)
    _ = K * ‖t‖ * ‖m‖ * ‖ΔC‖ ^ 2 := by ring

end SylvesterPerturbation

end Papers.arxiv_2508_02412
