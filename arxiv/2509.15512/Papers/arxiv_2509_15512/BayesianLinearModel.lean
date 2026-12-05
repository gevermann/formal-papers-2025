module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Calvetti, N. Hyvönen, V. Kolehmainen, E.
   Somersalo, "Spotlight Inversion by Orthogonal Projections", arXiv:2509.15512v2,
   https://arxiv.org/abs/2509.15512v2, DOI: https://doi.org/10.1137/25m1807150. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bayesian Linear Inverse Model and Partitioned Spotlight Posterior

Formalization of the whitened Gaussian Bayesian linear inverse model, posterior precision and
completion-of-squares identities, and partitioned region-of-interest (ROI) posterior parameters
from Section 3.1 of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`,
> lines 287–403).

## Main declarations

- **Bayesian linear model matrices, means, and covariances**
  (`namespace Papers.«arxiv-2509.15512»`):
  - `Papers.«arxiv-2509.15512».bayesianObsCov`,
    `Papers.«arxiv-2509.15512».bayesianObsCov_def`,
    `Papers.«arxiv-2509.15512».posDef_bayesianObsCov`,
    `Papers.«arxiv-2509.15512».isHermitian_bayesianObsCov`,
    `Papers.«arxiv-2509.15512».isUnit_bayesianObsCov`,
    `Papers.«arxiv-2509.15512».det_bayesianObsCov_pos`:
    whitened observation marginal covariance $A C A^\top + I$ and its positive definiteness.
  - `Papers.«arxiv-2509.15512».bayesianPostMean`,
    `Papers.«arxiv-2509.15512».bayesianPostCov`,
    `Papers.«arxiv-2509.15512».bayesianPostCov_eq_inv`,
    `Papers.«arxiv-2509.15512».posDef_bayesianPostCov`,
    `Papers.«arxiv-2509.15512».inv_bayesianPostCov`,
    `Papers.«arxiv-2509.15512».bayesianPostCov_mul_transpose`,
    `Papers.«arxiv-2509.15512».bayesianPostMean_eq_postCov_mul`,
    `Papers.«arxiv-2509.15512».det_bayesianPostCov_mul_det_bayesianObsCov`,
    `Papers.«arxiv-2509.15512».bayesian_logPosterior_completion_of_square`:
    full Gaussian posterior mean and covariance, Woodbury precision identity
    $D^{-1} = C^{-1} + A^\top A$, push-through mean formula $\mu = D A^\top b$, determinant
    identity $\det(D) \det(M) = \det(C)$, and log-posterior quadratic completion of the square.
  - `Papers.«arxiv-2509.15512».submatrix_mul_transpose_fromCols_inl`,
    `Papers.«arxiv-2509.15512».submatrix_fromCols_mul_inl`,
    `Papers.«arxiv-2509.15512».spotlightMarginalMean`,
    `Papers.«arxiv-2509.15512».spotlightMarginalCov`,
    `Papers.«arxiv-2509.15512».fst_sumEquivProd_bayesianPostMean_fromCols`,
    `Papers.«arxiv-2509.15512».submatrix_bayesianPostCov_fromCols_inl`,
    `Papers.«arxiv-2509.15512».posDef_spotlightMarginalCov`:
    region-of-interest (ROI) posterior mean $\mu_1$ and covariance $D_1$ and their identification
    with the leading coordinate and matrix block of the full posterior.

## Source correspondence

- `ProjectionPaperRevision.tex`:
  - Section 3.1, lines 299–310 and 351–360: `Papers.«arxiv-2509.15512».bayesianObsCov`.
  - Section 3.1, lines 331–341: `Papers.«arxiv-2509.15512».spotlightMarginalMean`,
    `Papers.«arxiv-2509.15512».spotlightMarginalCov`.
  - Section 3.1, lines 375–401: `Papers.«arxiv-2509.15512».bayesianPostMean`,
    `Papers.«arxiv-2509.15512».bayesianPostCov`,
    `Papers.«arxiv-2509.15512».inv_bayesianPostCov`,
    `Papers.«arxiv-2509.15512».bayesian_logPosterior_completion_of_square`,
    `Papers.«arxiv-2509.15512».fst_sumEquivProd_bayesianPostMean_fromCols`,
    `Papers.«arxiv-2509.15512».submatrix_bayesianPostCov_fromCols_inl`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open scoped Matrix RealInnerProductSpace

/-! ### 1. Bayesian Linear Model Matrices, Posterior Parameters, and Completion of Squares -/

section BayesianLinearModel

variable {m n : Type*} [DecidableEq m] [Fintype n]

/-- Marginal covariance matrix `A * C * Aᵀ + 1` of the whitened noisy linear observation
`B = A X + E` when `X ~ N(0, C)` and `E ~ N(0, I)` are independent. -/
noncomputable def bayesianObsCov (A : Matrix m n ℝ) (C : Matrix n n ℝ) : Matrix m m ℝ :=
  A * C * Aᵀ + 1

/-- Definitional formula for `Papers.«arxiv-2509.15512».bayesianObsCov`. -/
theorem bayesianObsCov_def (A : Matrix m n ℝ) (C : Matrix n n ℝ) :
    bayesianObsCov A C = A * C * Aᵀ + 1 := rfl

@[simp, grind =]
theorem bayesianObsCov_zero_left (C : Matrix n n ℝ) :
    bayesianObsCov (0 : Matrix m n ℝ) C = 1 := by simp [bayesianObsCov_def]

@[simp, grind =]
theorem bayesianObsCov_zero_right (A : Matrix m n ℝ) :
    bayesianObsCov A (0 : Matrix n n ℝ) = 1 := by simp [bayesianObsCov_def]

/-- For any positive-semidefinite prior covariance `C`, the whitened observation covariance
`bayesianObsCov A C = A * C * Aᵀ + 1` is symmetric positive definite. -/
theorem posDef_bayesianObsCov [Finite m] (A : Matrix m n ℝ) {C : Matrix n n ℝ}
    (hC : C.PosSemidef) : (bayesianObsCov A C).PosDef := by
  rw [bayesianObsCov_def, add_comm]
  exact Matrix.PosDef.one.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hC.mul_mul_conjTranspose_same A)

/-- Symmetry of `bayesianObsCov A C` for positive-semidefinite `C`. -/
theorem isHermitian_bayesianObsCov [Finite m] (A : Matrix m n ℝ) {C : Matrix n n ℝ}
    (hC : C.PosSemidef) : (bayesianObsCov A C).IsHermitian :=
  (posDef_bayesianObsCov A hC).isHermitian

section PostParams

variable [Fintype m]

/-- Invertibility of `bayesianObsCov A C` for positive-semidefinite `C`. -/
theorem isUnit_bayesianObsCov (A : Matrix m n ℝ) {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    IsUnit (bayesianObsCov A C) := (posDef_bayesianObsCov A hC).isUnit

/-- Strict positivity of `(bayesianObsCov A C).det` for positive-semidefinite `C`. -/
theorem det_bayesianObsCov_pos (A : Matrix m n ℝ) {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    0 < (bayesianObsCov A C).det := (posDef_bayesianObsCov A hC).det_pos

/-- Full posterior mean `(C * Aᵀ * (bayesianObsCov A C)⁻¹) b` of `X` given `B = b` in the
whitened Gaussian linear model `B = A X + E`. -/
noncomputable def bayesianPostMean (A : Matrix m n ℝ) (C : Matrix n n ℝ)
    (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  (C * Aᵀ * (bayesianObsCov A C)⁻¹).toEuclideanLin b

/-- Definitional formula for `Papers.«arxiv-2509.15512».bayesianPostMean`. -/
theorem bayesianPostMean_def (A : Matrix m n ℝ) (C : Matrix n n ℝ) (b : EuclideanSpace ℝ m) :
    bayesianPostMean A C b = (C * Aᵀ * (bayesianObsCov A C)⁻¹).toEuclideanLin b := rfl

@[simp, grind =]
theorem bayesianPostMean_zero (A : Matrix m n ℝ) (C : Matrix n n ℝ) :
    bayesianPostMean A C 0 = 0 := by simp [bayesianPostMean_def]

@[simp, grind =]
theorem bayesianPostMean_zero_left (C : Matrix n n ℝ) (b : EuclideanSpace ℝ m) :
    bayesianPostMean (0 : Matrix m n ℝ) C b = 0 := by simp [bayesianPostMean_def]

@[simp, grind =]
theorem bayesianPostMean_zero_right (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    bayesianPostMean A (0 : Matrix n n ℝ) b = 0 := by simp [bayesianPostMean_def]

/-- Full posterior covariance `C - C * Aᵀ * (bayesianObsCov A C)⁻¹ * A * C` of `X` given
`B = b` in the whitened Gaussian linear model `B = A X + E`. -/
noncomputable def bayesianPostCov (A : Matrix m n ℝ) (C : Matrix n n ℝ) : Matrix n n ℝ :=
  C - C * Aᵀ * (bayesianObsCov A C)⁻¹ * A * C

/-- Definitional formula for `Papers.«arxiv-2509.15512».bayesianPostCov`. -/
theorem bayesianPostCov_def (A : Matrix m n ℝ) (C : Matrix n n ℝ) :
    bayesianPostCov A C = C - C * Aᵀ * (bayesianObsCov A C)⁻¹ * A * C := rfl

@[simp, grind =]
theorem bayesianPostCov_zero_left (C : Matrix n n ℝ) :
    bayesianPostCov (0 : Matrix m n ℝ) C = C := by simp [bayesianPostCov_def]

@[simp, grind =]
theorem bayesianPostCov_zero_right (A : Matrix m n ℝ) :
    bayesianPostCov A (0 : Matrix n n ℝ) = 0 := by simp [bayesianPostCov_def]

/-- Sherman–Morrison–Woodbury representation `bayesianPostCov A C = (C⁻¹ + Aᵀ * A)⁻¹` for a
positive-definite prior covariance `C`. -/
theorem bayesianPostCov_eq_inv [DecidableEq n] (A : Matrix m n ℝ) {C : Matrix n n ℝ}
    (hC : C.PosDef) : bayesianPostCov A C = (C⁻¹ + Aᵀ * A)⁻¹ := by
  have hW := hC.inv.woodbury_inv_eq_sub (Matrix.PosDef.one (n := m) (R := ℝ)) A
  have hCinv : C⁻¹⁻¹ = C :=
    Matrix.nonsing_inv_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)
  have hobs : (1 : Matrix m m ℝ)⁻¹ + A * C * Aᴴ = bayesianObsCov A C := by
    rw [inv_one, Matrix.conjTranspose_eq_transpose_of_trivial, add_comm, bayesianObsCov_def]
  rw [hCinv, Matrix.mul_one, hobs, Matrix.conjTranspose_eq_transpose_of_trivial] at hW
  exact hW.symm

/-- For a positive-definite prior covariance `C`, the posterior covariance
`bayesianPostCov A C` is positive definite. -/
theorem posDef_bayesianPostCov (A : Matrix m n ℝ) {C : Matrix n n ℝ} (hC : C.PosDef) :
    (bayesianPostCov A C).PosDef := by
  classical
  rw [bayesianPostCov_eq_inv A hC]
  exact (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      hC.inv.woodbury_posDef (Matrix.PosDef.one (n := m) (R := ℝ)) A :
      (C⁻¹ + Aᵀ * A).PosDef).inv

/-- **Woodbury precision identity**: for `hC : C.PosDef`,
`(bayesianPostCov A C)⁻¹ = C⁻¹ + Aᵀ * A`. -/
theorem inv_bayesianPostCov [DecidableEq n] (A : Matrix m n ℝ) {C : Matrix n n ℝ}
    (hC : C.PosDef) : (bayesianPostCov A C)⁻¹ = C⁻¹ + Aᵀ * A := by
  have hprec : (C⁻¹ + Aᵀ * A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      hC.inv.woodbury_posDef (Matrix.PosDef.one (n := m) (R := ℝ)) A
  rw [bayesianPostCov_eq_inv A hC]
  exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hprec.isUnit)

/-- Matrix push-through identity `bayesianPostCov A C * Aᵀ = C * Aᵀ * (bayesianObsCov A C)⁻¹`
for any positive-semidefinite prior covariance `C`. -/
theorem bayesianPostCov_mul_transpose (A : Matrix m n ℝ) {C : Matrix n n ℝ}
    (hC : C.PosSemidef) :
    bayesianPostCov A C * Aᵀ = C * Aᵀ * (bayesianObsCov A C)⁻¹ := by
  set M := bayesianObsCov A C
  have hinv : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M
      ((Matrix.isUnit_iff_isUnit_det M).mp (isUnit_bayesianObsCov A hC))
  have hsub : (1 : Matrix m m ℝ) - M⁻¹ * (A * C * Aᵀ) = M⁻¹ := by
    have hexp : M⁻¹ * (A * C * Aᵀ) + M⁻¹ = 1 := by
      simpa only [M, bayesianObsCov_def, Matrix.mul_add, Matrix.mul_one] using hinv
    rw [← hexp, add_sub_cancel_left]
  calc bayesianPostCov A C * Aᵀ
      = C * Aᵀ * 1 - C * Aᵀ * (M⁻¹ * (A * C * Aᵀ)) := by
        rw [bayesianPostCov_def, Matrix.sub_mul, Matrix.mul_one]; simp only [M, Matrix.mul_assoc]
    _ = C * Aᵀ * (1 - M⁻¹ * (A * C * Aᵀ)) := (Matrix.mul_sub _ _ _).symm
    _ = C * Aᵀ * M⁻¹ := by rw [hsub]

/-- **Push-through posterior mean identity**: for `hC : C.PosDef`,
`bayesianPostMean A C b = (bayesianPostCov A C * Aᵀ).toEuclideanLin b`. -/
theorem bayesianPostMean_eq_postCov_mul (A : Matrix m n ℝ) {C : Matrix n n ℝ} (hC : C.PosDef)
    (b : EuclideanSpace ℝ m) :
    bayesianPostMean A C b = (bayesianPostCov A C * Aᵀ).toEuclideanLin b := by
  rw [bayesianPostMean_def, bayesianPostCov_mul_transpose A hC.posSemidef]

/-- Determinant identity `(bayesianPostCov A C).det * (bayesianObsCov A C).det = C.det`
for `hC : C.PosDef`. -/
theorem det_bayesianPostCov_mul_det_bayesianObsCov [DecidableEq n] (A : Matrix m n ℝ)
    {C : Matrix n n ℝ} (hC : C.PosDef) :
    (bayesianPostCov A C).det * (bayesianObsCov A C).det = C.det := by
  have hP := posDef_bayesianPostCov A hC
  have hmul : C * (bayesianPostCov A C)⁻¹ = 1 + C * Aᵀ * A := by
    rw [inv_bayesianPostCov A hC, Matrix.mul_add,
      Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)]
    simp only [Matrix.mul_assoc]
  have hdet1 : C.det * ((bayesianPostCov A C)⁻¹).det = (bayesianObsCov A C).det := by
    calc C.det * ((bayesianPostCov A C)⁻¹).det
        = (C * (bayesianPostCov A C)⁻¹).det := (Matrix.det_mul _ _).symm
      _ = (1 + (C * Aᵀ) * A).det := by rw [hmul]
      _ = (1 + A * (C * Aᵀ)).det := Matrix.det_one_add_mul_comm (C * Aᵀ) A
      _ = (bayesianObsCov A C).det := by rw [bayesianObsCov_def, add_comm, Matrix.mul_assoc]
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at hdet1
  rw [← hdet1, mul_comm, mul_assoc, inv_mul_cancel₀ hP.det_pos.ne', mul_one]

private lemma inner_transpose_toEuclideanLin {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin u, v⟫ = ⟪u, Mᵀ.toEuclideanLin v⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_symm_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪v, M.toEuclideanLin u⟫ := by
  have hMT : Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq]
  rw [real_inner_comm, inner_transpose_toEuclideanLin M v u, hMT]

/-- **Quadratic completion of the square for the Gaussian log-posterior**: for `hC : C.PosDef`,
every parameter vector `x : EuclideanSpace ℝ n`, and every observation `b : EuclideanSpace ℝ m`,
`⟪x, C⁻¹ x⟫ + ‖b - A x‖² = ⟪x - μ, D⁻¹ (x - μ)⟫ + ⟪b, M⁻¹ b⟫` where
`μ = bayesianPostMean A C b`, `D = bayesianPostCov A C`, and `M = bayesianObsCov A C`. -/
theorem bayesian_logPosterior_completion_of_square [DecidableEq n]
    (A : Matrix m n ℝ) {C : Matrix n n ℝ} (hC : C.PosDef)
    (x : EuclideanSpace ℝ n) (b : EuclideanSpace ℝ m) :
    ⟪x, C⁻¹.toEuclideanLin x⟫ + ‖b - A.toEuclideanLin x‖ ^ 2 =
      ⟪x - bayesianPostMean A C b,
        (bayesianPostCov A C)⁻¹.toEuclideanLin (x - bayesianPostMean A C b)⟫ +
      ⟪b, (bayesianObsCov A C)⁻¹.toEuclideanLin b⟫ := by
  set P := (bayesianPostCov A C)⁻¹
  set μ := bayesianPostMean A C b
  set M := bayesianObsCov A C
  have hP_eq : P = C⁻¹ + Aᵀ * A := inv_bayesianPostCov A hC
  have hD_pos : (bayesianPostCov A C).PosDef := posDef_bayesianPostCov A hC
  have hPμ : P.toEuclideanLin μ = Aᵀ.toEuclideanLin b := by
    have hmul : P * (bayesianPostCov A C * Aᵀ) = Aᵀ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hD_pos.isUnit), Matrix.one_mul]
    rw [show μ = (bayesianPostCov A C * Aᵀ).toEuclideanLin b from
      bayesianPostMean_eq_postCov_mul A hC b,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul]
  have hnorm : ‖b - A.toEuclideanLin x‖ ^ 2 =
      ⟪b, b⟫ - 2 * ⟪x, Aᵀ.toEuclideanLin b⟫ + ⟪x, (Aᵀ * A).toEuclideanLin x⟫ := by
    have hAA : ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫ =
        ⟪x, (Aᵀ * A).toEuclideanLin x⟫ := by
      rw [inner_transpose_toEuclideanLin A x _,
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq b,
      ← real_inner_self_eq_norm_sq (A.toEuclideanLin x),
      real_inner_comm (A.toEuclideanLin x) b, inner_transpose_toEuclideanLin A x b, hAA]
  have hPx : ⟪x, C⁻¹.toEuclideanLin x⟫ + ⟪x, (Aᵀ * A).toEuclideanLin x⟫ =
      ⟪x, P.toEuclideanLin x⟫ := by
    rw [hP_eq, map_add, LinearMap.add_apply, inner_add_right]
  have hsq : ⟪x - μ, P.toEuclideanLin (x - μ)⟫ =
      ⟪x, P.toEuclideanLin x⟫ - 2 * ⟪x, Aᵀ.toEuclideanLin b⟫ + ⟪μ, Aᵀ.toEuclideanLin b⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_symm_toEuclideanLin hD_pos.inv.isHermitian μ x, hPμ]
    ring
  have hres : ⟪b, b⟫ - ⟪μ, Aᵀ.toEuclideanLin b⟫ = ⟪b, M⁻¹.toEuclideanLin b⟫ := by
    have hμb : ⟪μ, Aᵀ.toEuclideanLin b⟫ = ⟪b, (A * C * Aᵀ * M⁻¹).toEuclideanLin b⟫ := by
      rw [real_inner_comm, show μ = (C * Aᵀ * M⁻¹).toEuclideanLin b from rfl,
        inner_transpose_toEuclideanLin Aᵀ b _,
        ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    have hM_sub : (1 : Matrix m m ℝ) - A * C * Aᵀ * M⁻¹ = M⁻¹ := by
      have hexp : A * C * Aᵀ * M⁻¹ + M⁻¹ = 1 := by
        simpa only [M, bayesianObsCov_def, Matrix.add_mul, Matrix.one_mul] using
          Matrix.mul_nonsing_inv M
            ((Matrix.isUnit_iff_isUnit_det M).mp (isUnit_bayesianObsCov A hC.posSemidef))
      rw [← hexp, add_sub_cancel_left]
    rw [show ⟪b, M⁻¹.toEuclideanLin b⟫ =
        ⟪b, ((1 : Matrix m m ℝ) - A * C * Aᵀ * M⁻¹).toEuclideanLin b⟫ by rw [hM_sub],
      map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_right, hμb]
  linarith

end PostParams

end BayesianLinearModel

/-! ### 2. Partitioned Spotlight Posterior Mean and Covariance -/

section PartitionedSpotlightPosterior

variable {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Leading row-block extraction for `C * (Matrix.fromCols A₁ A₂)ᵀ`. -/
theorem submatrix_mul_transpose_fromCols_inl
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    (C * (Matrix.fromCols A₁ A₂)ᵀ).submatrix Sum.inl id =
      C.submatrix Sum.inl Sum.inl * A₁ᵀ + C.submatrix Sum.inl Sum.inr * A₂ᵀ := by
  ext i k; simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Leading column-block extraction for `Matrix.fromCols A₁ A₂ * C`. -/
theorem submatrix_fromCols_mul_inl
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    (Matrix.fromCols A₁ A₂ * C).submatrix id Sum.inl =
      A₁ * C.submatrix Sum.inl Sum.inl + A₂ * C.submatrix Sum.inr Sum.inl := by
  ext k j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

section SpotlightParams

variable [Fintype m] [DecidableEq m]

/-- Region-of-interest (ROI) posterior mean
`((C₁₁ A₁ᵀ + C₁₂ A₂ᵀ) (A C Aᵀ + I)⁻¹) b` on `EuclideanSpace ℝ n₁` for the partitioned model
`A = [A₁, A₂]` and `C = [C₁₁, C₁₂; C₂₁, C₂₂]`. -/
noncomputable def spotlightMarginalMean (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n₁ :=
  ((C.submatrix Sum.inl Sum.inl * A₁ᵀ + C.submatrix Sum.inl Sum.inr * A₂ᵀ) *
    (bayesianObsCov (Matrix.fromCols A₁ A₂) C)⁻¹).toEuclideanLin b

/-- Definitional formula for `Papers.«arxiv-2509.15512».spotlightMarginalMean`. -/
theorem spotlightMarginalMean_def (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (b : EuclideanSpace ℝ m) :
    spotlightMarginalMean A₁ A₂ C b =
      ((C.submatrix Sum.inl Sum.inl * A₁ᵀ + C.submatrix Sum.inl Sum.inr * A₂ᵀ) *
        (bayesianObsCov (Matrix.fromCols A₁ A₂) C)⁻¹).toEuclideanLin b := rfl

@[simp, grind =]
theorem spotlightMarginalMean_zero (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    spotlightMarginalMean A₁ A₂ C 0 = 0 := by simp [spotlightMarginalMean_def]

@[simp, grind =]
theorem spotlightMarginalMean_zero_cov (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) :
    spotlightMarginalMean A₁ A₂ 0 b = 0 := by simp [spotlightMarginalMean_def]

/-- Region-of-interest (ROI) posterior covariance
`C₁₁ - (C₁₁ A₁ᵀ + C₁₂ A₂ᵀ) (A C Aᵀ + I)⁻¹ (A₁ C₁₁ + A₂ C₂₁)` on `Matrix n₁ n₁ ℝ` for the
partitioned model `A = [A₁, A₂]`. -/
noncomputable def spotlightMarginalCov (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) : Matrix n₁ n₁ ℝ :=
  C.submatrix Sum.inl Sum.inl -
    (C.submatrix Sum.inl Sum.inl * A₁ᵀ + C.submatrix Sum.inl Sum.inr * A₂ᵀ) *
      (bayesianObsCov (Matrix.fromCols A₁ A₂) C)⁻¹ *
      (A₁ * C.submatrix Sum.inl Sum.inl + A₂ * C.submatrix Sum.inr Sum.inl)

/-- Definitional formula for `Papers.«arxiv-2509.15512».spotlightMarginalCov`. -/
theorem spotlightMarginalCov_def (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    spotlightMarginalCov A₁ A₂ C =
      C.submatrix Sum.inl Sum.inl -
        (C.submatrix Sum.inl Sum.inl * A₁ᵀ + C.submatrix Sum.inl Sum.inr * A₂ᵀ) *
          (bayesianObsCov (Matrix.fromCols A₁ A₂) C)⁻¹ *
          (A₁ * C.submatrix Sum.inl Sum.inl + A₂ * C.submatrix Sum.inr Sum.inl) := rfl

@[simp, grind =]
theorem spotlightMarginalCov_zero_cov (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) :
    spotlightMarginalCov A₁ A₂ 0 = 0 := by simp [spotlightMarginalCov_def]

/-- **Block projection of the full posterior mean**: the first (`n₁`) block of
`bayesianPostMean (Matrix.fromCols A₁ A₂) C b` equals `spotlightMarginalMean A₁ A₂ C b`. -/
theorem fst_sumEquivProd_bayesianPostMean_fromCols (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) (b : EuclideanSpace ℝ m) :
    (EuclideanSpace.sumEquivProd (bayesianPostMean (Matrix.fromCols A₁ A₂) C b)).1 =
      spotlightMarginalMean A₁ A₂ C b := by
  rw [bayesianPostMean_def, spotlightMarginalMean_def,
    ← submatrix_mul_transpose_fromCols_inl A₁ A₂ C]
  ext i
  change (((C * (Matrix.fromCols A₁ A₂)ᵀ *
      (bayesianObsCov (Matrix.fromCols A₁ A₂) C)⁻¹).toEuclideanLin b)).ofLp (Sum.inl i) =
    ((((C * (Matrix.fromCols A₁ A₂)ᵀ).submatrix Sum.inl id *
      (bayesianObsCov (Matrix.fromCols A₁ A₂) C)⁻¹).toEuclideanLin b)).ofLp i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- **Block projection of the full posterior covariance**: the `(Sum.inl, Sum.inl)` block of
`bayesianPostCov (Matrix.fromCols A₁ A₂) C` equals `spotlightMarginalCov A₁ A₂ C`. -/
@[simp, grind =]
theorem submatrix_bayesianPostCov_fromCols_inl (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    (bayesianPostCov (Matrix.fromCols A₁ A₂) C).submatrix Sum.inl Sum.inl =
      spotlightMarginalCov A₁ A₂ C := by
  rw [bayesianPostCov_def, spotlightMarginalCov_def,
    ← submatrix_mul_transpose_fromCols_inl A₁ A₂ C, ← submatrix_fromCols_mul_inl A₁ A₂ C]
  set L := C * (Matrix.fromCols A₁ A₂)ᵀ
  set M := (bayesianObsCov (Matrix.fromCols A₁ A₂) C)⁻¹
  set R := Matrix.fromCols A₁ A₂ * C
  have hprod :
      C * (Matrix.fromCols A₁ A₂)ᵀ * M * Matrix.fromCols A₁ A₂ * C = L * (M * R) := by
    simp only [L, R, Matrix.mul_assoc]
  have hsub : (L * (M * R)).submatrix Sum.inl Sum.inl =
      L.submatrix Sum.inl id * M * R.submatrix id Sum.inl := by
    rw [Matrix.submatrix_mul (M := L) (N := M * R) (e₂ := id) (he₂ := Function.bijective_id),
      Matrix.submatrix_mul (M := M) (N := R) (e₂ := id) (he₂ := Function.bijective_id),
      Matrix.submatrix_id_id, Matrix.mul_assoc]
  rw [hprod, Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, hsub]

/-- For a positive-definite prior covariance `C`, the ROI posterior covariance
`spotlightMarginalCov A₁ A₂ C` is positive definite. -/
theorem posDef_spotlightMarginalCov (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosDef) :
    (spotlightMarginalCov A₁ A₂ C).PosDef := by
  rw [← submatrix_bayesianPostCov_fromCols_inl A₁ A₂ C]
  exact (posDef_bayesianPostCov (Matrix.fromCols A₁ A₂) hC).submatrix Sum.inl_injective

end SpotlightParams

end PartitionedSpotlightPosterior

end Papers.arxiv_2509_15512
