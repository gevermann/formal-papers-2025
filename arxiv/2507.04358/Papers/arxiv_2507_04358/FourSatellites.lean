module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Y. Alfakih, "A note on Global
   Positioning System (GPS) and Euclidean distance matrices", arXiv:2507.04358 (v1),
   https://arxiv.org/abs/2507.04358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2507_04358.EuclideanDistanceMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Four-Satellite GPS Localization via Schur Complement and Secular QCQP

This module formalizes the four-satellite (`n = 4`, `r = 3`) Euclidean distance matrix (EDM)
completion, Schur-complement trichotomy, constant clock-bias recovery, spectral quadratically
constrained quadratic programming (QCQP) reduction, Lagrangian and Karush–Kuhn–Tucker (KKT)
optimality theory, and secular root analysis for A. Y. Alfakih, *"A Note on Global Positioning
System (GPS) and Euclidean Distance Matrices"* (`arXiv:2507.04358v1`), in Lean with standard
axioms.

## Main declarations

- `posDef_projectedGram_four`, `isUnit_projectedGram_four`, `pinv_projectedGram_four_eq_inv`,
  `pinv_gramMatrix_four_eq_helmert_inv`: positive definiteness and nonsingularity of the `3 × 3`
  projected Gram matrix `X` for four affinely spanning satellites in `ℝ³`, and the inverse formula
  `B.pinv = V * X⁻¹ * Vᵀ`.
- `schurShear4`, `isUnit_schurShear4`, `two_mul_kappa_four_eq`,
  `schurShear4_conj_helmertBorderMatrix`, `schurShear4_conj_helmertBorderMatrix_eq_kappa`:
  nonsingular block shear matrix `M` and Schur-complement block diagonalization.
- `isEDMOfEmbeddingDim_augmentedEDM_three_iff_kappa_eq_zero`,
  `isEDMOfEmbeddingDim_augmentedEDM_four_iff_kappa_pos`,
  `not_isEDM_augmentedEDM_iff_kappa_neg`: three-way embedding trichotomy of
  `augmentedEDM (distMatrix p) y` governed by the sign of `kappa 4 (gramMatrix p) y`.
- `isSelfConsistent_four_iff_kappa_eq_zero`, `isSelfConsistent_four_iff_kappa_centering_eq_zero`,
  `isSelfConsistent_four_iff_dotProduct_pinv`, `isSelfConsistent_four_iff_dotProduct_configMatrix`,
  `kappa_four_add_smul_onesEuclidean`, `const_bias_eq_quarter_kappa_four`,
  `isOptimalGPS_four_iff_isOptimalKappa4`: self-consistency characterizations, constant clock-bias
  recovery `δ = (1 / 4) κ_4(dm)`, and reduction to `IsOptimalKappa4`.
- `exists_isPinvSpectralBasis4`, `spectralCoeff4_castSucc`, `spectralCoeff4_three`,
  `spectralCoeff4_zero_ne_zero_iff`, `kappa_four_spectral_add`,
  `isOptimalSpectral4_iff_isOptimalKappa4`, `isOptimalSpectral4_iff_isOptimalGPS`: constructive
  existence of an ordered orthogonal spectral basis of `(gramMatrix p).pinv`, coordinate formulas
  for `spectralCoeff4`, and orthogonal reduction `y = S x + dm` to `IsOptimalSpectral4`.
- `lagrangian4FDerivX`, `hasFDerivAt_lagrangian4_x`, `fderiv_lagrangian4_x_eq_zero_iff`,
  `hasDerivAt_lagrangian4_lam`, `deriv_lagrangian4_lam_eq_zero_iff`,
  `diagonal_mulVec_sub_spectralCoeff4_ne_zero`, `posDef_one_sub_smul_diagonal_iff`,
  `isUnit_one_sub_smul_diagonal_of_lt`, `kkt_stationary_iff_eq_kktX4`,
  `norm_sq_sub_norm_sq_kktX4`, `isOptimalSpectral4_kktX4`, `norm_sq_kktX4_lt_of_ne`: Lagrangian
  calculus, LICQ, second-order condition `λ < 1 / μ_0`, completion of squares, and strict global
  optimality of `kktX4`.
- `constraint_kktX4_eq_secularG4Matrix`, `secularG4Matrix_eq_sum_unreduced`,
  `secularG4Matrix_eq_secularG4`, `strictMonoOn_secularG4`, `secularG4_zero`,
  `existsUnique_root_secularG4`, `secularG4_root_eq_zero_of_kappa_eq_zero`,
  `existsUnique_root_secularG4_Ioo_pos`, `secularG4_half_kappa_neg`,
  `existsUnique_root_secularG4_Ioo_neg`, `optimalY4_eq_spectral_add_kktX4`,
  `isOptimalGPS_optimalY4_of_secularG4_eq_zero`,
  `exists_unique_optimalY4_of_spectralCoeff4_zero_ne_zero`,
  `exists_nondegenerate_four_satellite_config`: secular function `g(λ)` analysis, root trichotomy,
  unique global optimality of `optimalY4`, and concrete 3D joint non-vacuity witness.

## Source correspondence

Corresponds to Section 3.1 (`The Case of n = 4`, lines 367–540) of
`gps.tex` (`arXiv:2507.04358v1`):
- Lines 369–385 (`\label{QXQ}`): `posDef_projectedGram_four`, `isUnit_projectedGram_four`,
  `pinv_projectedGram_four_eq_inv`, `pinv_gramMatrix_four_eq_helmert_inv`, `schurShear4`,
  `isUnit_schurShear4`, `schurShear4_conj_helmertBorderMatrix`.
- Lines 386–392: `isEDMOfEmbeddingDim_augmentedEDM_three_iff_kappa_eq_zero`,
  `isEDMOfEmbeddingDim_augmentedEDM_four_iff_kappa_pos`, `not_isEDM_augmentedEDM_iff_kappa_neg`.
- Lines 395–422 (`\label{p1}`, `\label{prob3}`): `isSelfConsistent_four_iff_kappa_eq_zero`,
  `isSelfConsistent_four_iff_kappa_centering_eq_zero`,
  `isSelfConsistent_four_iff_dotProduct_pinv`, `isSelfConsistent_four_iff_dotProduct_configMatrix`,
  `const_bias_eq_quarter_kappa_four`, `isOptimalGPS_four_iff_isOptimalKappa4`.
- Lines 430–458 (`\label{prob4}`): `exists_isPinvSpectralBasis4`, `spectralCoeff4_castSucc`,
  `spectralCoeff4_three`, `spectralCoeff4_zero_ne_zero_iff`, `kappa_four_spectral_add`,
  `isOptimalSpectral4_iff_isOptimalKappa4`, `isOptimalSpectral4_iff_isOptimalGPS`.
- Lines 460–502 (`\label{op1}`, `\label{op2}`, `\label{sos}`, `\label{xlam}`):
  `hasFDerivAt_lagrangian4_x`, `hasDerivAt_lagrangian4_lam`,
  `diagonal_mulVec_sub_spectralCoeff4_ne_zero`, `posDef_one_sub_smul_diagonal_iff`,
  `isUnit_one_sub_smul_diagonal_of_lt`, `kkt_stationary_iff_eq_kktX4`,
  `norm_sq_sub_norm_sq_kktX4`, `isOptimalSpectral4_kktX4`, `norm_sq_kktX4_lt_of_ne`.
- Lines 504–539: `constraint_kktX4_eq_secularG4Matrix`, `secularG4Matrix_eq_sum_unreduced`,
  `secularG4Matrix_eq_secularG4`, `strictMonoOn_secularG4`, `secularG4_zero`,
  `existsUnique_root_secularG4`, `secularG4_root_eq_zero_of_kappa_eq_zero`,
  `existsUnique_root_secularG4_Ioo_pos`, `secularG4_half_kappa_neg`,
  `existsUnique_root_secularG4_Ioo_neg`, `isOptimalGPS_optimalY4_of_secularG4_eq_zero`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_04358

private lemma conjTranspose_real4 {α β : Type*} (A : Matrix α β ℝ) : Aᴴ = Aᵀ := by ext i j; simp
private lemma sqrt_four_eq_two : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Positive definiteness of `X` and Schur-complement diagonalization -/

/-- For four affinely spanning origin-centered satellites in `ℝ³` and any Helmert submatrix `V`,
the `3 × 3` projected Gram matrix `projectedGram (distMatrix p) V` is positive definite. -/
theorem posDef_projectedGram_four {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hp : IsCenteredSpanningConfig p) {V : Matrix (Fin 4) (Fin 3) ℝ} (hV : IsHelmertSubmatrix V) :
    (projectedGram (distMatrix p) V).PosDef := by
  rw [(posSemidef_projectedGram_distMatrix p hV).posDef_iff_mulVec_injective,
    ← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
  exact rank_projectedGram_distMatrix hp hV
/-- For four affinely spanning origin-centered satellites in `ℝ³` and any Helmert submatrix `V`,
the `3 × 3` projected Gram matrix `projectedGram (distMatrix p) V` is nonsingular (`IsUnit`). -/
theorem isUnit_projectedGram_four {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hp : IsCenteredSpanningConfig p) {V : Matrix (Fin 4) (Fin 3) ℝ} (hV : IsHelmertSubmatrix V) :
    IsUnit (projectedGram (distMatrix p) V) :=
  (posDef_projectedGram_four hp hV).isUnit
/-- For four affinely spanning origin-centered satellites in `ℝ³`, the Moore–Penrose pseudoinverse
of `projectedGram (distMatrix p) V` coincides with its nonsingular inverse. -/
theorem pinv_projectedGram_four_eq_inv {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hp : IsCenteredSpanningConfig p) {V : Matrix (Fin 4) (Fin 3) ℝ} (hV : IsHelmertSubmatrix V) :
    (projectedGram (distMatrix p) V).pinv = (projectedGram (distMatrix p) V)⁻¹ :=
  Matrix.IsUnit.pinv_eq_inv (isUnit_projectedGram_four hp hV)
/-- For four affinely spanning origin-centered satellites in `ℝ³`, the Moore–Penrose pseudoinverse
of `gramMatrix p` equals `V * (projectedGram (distMatrix p) V)⁻¹ * Vᵀ`. -/
theorem pinv_gramMatrix_four_eq_helmert_inv {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hp : IsCenteredSpanningConfig p) {V : Matrix (Fin 4) (Fin 3) ℝ} (hV : IsHelmertSubmatrix V) :
    (gramMatrix p).pinv = V * (projectedGram (distMatrix p) V)⁻¹ * Vᵀ := by
  rw [pinv_gramMatrix_eq_helmert hp hV, pinv_projectedGram_four_eq_inv hp hV]

/-- Block lower-unitriangular `(1 + 3) × (1 + 3)` Schur shear matrix
`M = [1, 0 ; - X⁻¹ Vᵀ (y - b), I]` that block-diagonalizes `helmertBorderMatrix` for `n = 4`. -/
noncomputable def schurShear4 (B : Matrix (Fin 4) (Fin 4) ℝ) (V : Matrix (Fin 4) (Fin 3) ℝ)
    (X : Matrix (Fin 3) (Fin 3) ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 1 0
    (Matrix.replicateCol (Fin 1) (- (X⁻¹ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))) 1

/-- Definitional unfolding of `schurShear4`. -/
theorem schurShear4_def (B : Matrix (Fin 4) (Fin 4) ℝ) (V : Matrix (Fin 4) (Fin 3) ℝ)
    (X : Matrix (Fin 3) (Fin 3) ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    schurShear4 B V X y =
      Matrix.fromBlocks 1 0
        (Matrix.replicateCol (Fin 1) (- (X⁻¹ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))))) 1 := by rfl
/-- Top-left `(inl, inl)` entry of `schurShear4 B V X y`. -/
@[simp, grind =] theorem schurShear4_inl_inl (B : Matrix (Fin 4) (Fin 4) ℝ)
    (V : Matrix (Fin 4) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 4)) (i j : Fin 1) :
    schurShear4 B V X y (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by rfl
/-- Top-right `(inl, inr)` entry of `schurShear4 B V X y`. -/
@[simp, grind =] theorem schurShear4_inl_inr (B : Matrix (Fin 4) (Fin 4) ℝ)
    (V : Matrix (Fin 4) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 1) (j : Fin 3) :
    schurShear4 B V X y (Sum.inl i) (Sum.inr j) = 0 := by rfl
/-- Bottom-left `(inr, inl)` entry of `schurShear4 B V X y`. -/
@[simp, grind =] theorem schurShear4_inr_inl (B : Matrix (Fin 4) (Fin 4) ℝ)
    (V : Matrix (Fin 4) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) (j : Fin 1) :
    schurShear4 B V X y (Sum.inr i) (Sum.inl j) =
      - ((X⁻¹ *ᵥ (Vᵀ *ᵥ (y.ofLp - Matrix.diag B))) i) := by rfl
/-- Bottom-right `(inr, inr)` entry of `schurShear4 B V X y`. -/
@[simp, grind =] theorem schurShear4_inr_inr (B : Matrix (Fin 4) (Fin 4) ℝ)
    (V : Matrix (Fin 4) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ)
    (y : EuclideanSpace ℝ (Fin 4)) (i j : Fin 3) :
    schurShear4 B V X y (Sum.inr i) (Sum.inr j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl
/-- The block unitriangular shear matrix `schurShear4 B V X y` is nonsingular (`IsUnit`). -/
theorem isUnit_schurShear4 (B : Matrix (Fin 4) (Fin 4) ℝ) (V : Matrix (Fin 4) (Fin 3) ℝ)
    (X : Matrix (Fin 3) (Fin 3) ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    IsUnit (schurShear4 B V X y) := by
  rw [Matrix.isUnit_iff_isUnit_det, schurShear4_def, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, mul_one]
  exact isUnit_one
/-- Twice `kappa 4 B y` equals `2 eᵀ (y - b) - 2 (y - b)ᵀ B† (y - b)`. -/
theorem two_mul_kappa_four_eq (B : Matrix (Fin 4) (Fin 4) ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    2 * kappa 4 B y =
      2 * dotProduct (onesVec 4) (y.ofLp - Matrix.diag B) -
        2 * dotProduct (y.ofLp - Matrix.diag B) (B.pinv *ᵥ (y.ofLp - Matrix.diag B)) := by
  rw [kappa_four_eq]; ring

/-- **Schur-complement block diagonalization (`n = 4`).** Conjugating `helmertBorderMatrix` by
`schurShear4` eliminates the off-diagonal blocks and isolates the scalar Schur complement
`2 eᵀ (y - b) - 2 (y - b)ᵀ B† (y - b)` alongside `(2 : ℝ) • X`. -/
theorem schurShear4_conj_helmertBorderMatrix {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hp : IsCenteredSpanningConfig p) {V : Matrix (Fin 4) (Fin 3) ℝ}
    (hV : IsHelmertSubmatrix V) (y : EuclideanSpace ℝ (Fin 4)) :
    (schurShear4 (gramMatrix p) V (projectedGram (distMatrix p) V) y)ᵀ *
        helmertBorderMatrix (gramMatrix p) V (projectedGram (distMatrix p) V) y *
        schurShear4 (gramMatrix p) V (projectedGram (distMatrix p) V) y =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦
          2 * dotProduct (onesVec 4) (y.ofLp - Matrix.diag (gramMatrix p)) -
            2 * dotProduct (y.ofLp - Matrix.diag (gramMatrix p))
              ((gramMatrix p).pinv *ᵥ (y.ofLp - Matrix.diag (gramMatrix p))))
        0 0 ((2 : ℝ) • projectedGram (distMatrix p) V) := by
  let B := gramMatrix p
  let X : Matrix (Fin 3) (Fin 3) ℝ := projectedGram (distMatrix p) V
  let u : Fin 3 → ℝ := Vᵀ *ᵥ (y.ofLp - Matrix.diag B)
  let w : Fin 3 → ℝ := - (X⁻¹ *ᵥ u)
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp (isUnit_projectedGram_four hp hV)
  have hXsymm : Xᵀ = X := isSymm_projectedGram (isSymm_distMatrix p) V
  have hXw : X *ᵥ w = - u := by
    dsimp [w]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv X hXdet, Matrix.one_mulVec]
  have hpinv_quad : dotProduct (y.ofLp - Matrix.diag B) (B.pinv *ᵥ (y.ofLp - Matrix.diag B)) =
      - dotProduct w u := by
    dsimp [B, X, u, w]
    rw [pinv_gramMatrix_four_eq_helmert_inv hp hV, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, neg_dotProduct,
      neg_neg]
    have hXinv_symm : (X⁻¹)ᵀ = X⁻¹ := by
      have h := Matrix.transpose_nonsing_inv X; rwa [hXsymm] at h
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hXinv_symm, dotProduct_comm]
  have hH : helmertBorderMatrix B V X y = Matrix.fromBlocks
      (Matrix.of fun _ _ ↦ 2 * dotProduct (onesVec 4) (y.ofLp - Matrix.diag B))
      (Matrix.replicateRow (Fin 1) ((2 : ℝ) • u))
      (Matrix.replicateCol (Fin 1) ((2 : ℝ) • u)) ((2 : ℝ) • X) := by
    rw [helmertBorderMatrix_def]; congr 2 <;> simp [sqrt_four_eq_two, u]
  have hM : schurShear4 B V X y = Matrix.fromBlocks 1 0 (Matrix.replicateCol (Fin 1) w) 1 := rfl
  have hMT : (schurShear4 B V X y)ᵀ = Matrix.fromBlocks 1 (Matrix.replicateRow (Fin 1) w) 0 1 := by
    rw [hM, Matrix.fromBlocks_transpose]; simp
  change (schurShear4 B V X y)ᵀ * helmertBorderMatrix B V X y * schurShear4 B V X y =
    Matrix.fromBlocks (Matrix.of fun _ _ ↦
      2 * dotProduct (onesVec 4) (y.ofLp - Matrix.diag B) -
        2 * dotProduct (y.ofLp - Matrix.diag B) (B.pinv *ᵥ (y.ofLp - Matrix.diag B)))
      0 0 ((2 : ℝ) • X)
  rw [hMT, hH, hM, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.one_mul, Matrix.mul_one]
  have h12 : Matrix.replicateRow (Fin 1) ((2 : ℝ) • u) +
      Matrix.replicateRow (Fin 1) w * (2 : ℝ) • X = 0 := by
    ext i j
    have hj : (Xᵀ *ᵥ w) j = - u j := by rw [hXsymm]; exact congr_fun hXw j
    have hmul : (Matrix.replicateRow (Fin 1) w * (2 : ℝ) • X) i j = 2 * (Xᵀ *ᵥ w) j := by
      simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Matrix.add_apply, hmul, hj, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.zero_apply]; ring
  have h21 : Matrix.replicateCol (Fin 1) ((2 : ℝ) • u) +
      (2 : ℝ) • X * Matrix.replicateCol (Fin 1) w = 0 := by
    ext i j
    have hi : (X *ᵥ w) i = - u i := congr_fun hXw i
    have hmul : ((2 : ℝ) • X * Matrix.replicateCol (Fin 1) w) i j = 2 * (X *ᵥ w) i := by
      simp only [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Matrix.add_apply, hmul, hi, Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.zero_apply]; ring
  have h11 : (Matrix.of fun _ _ : Fin 1 ↦ 2 * dotProduct (onesVec 4) (y.ofLp - Matrix.diag B)) +
      Matrix.replicateRow (Fin 1) w * Matrix.replicateCol (Fin 1) ((2 : ℝ) • u) =
      Matrix.of fun _ _ : Fin 1 ↦ 2 * dotProduct (onesVec 4) (y.ofLp - Matrix.diag B) -
        2 * dotProduct (y.ofLp - Matrix.diag B) (B.pinv *ᵥ (y.ofLp - Matrix.diag B)) := by
    ext i j; rw [hpinv_quad]
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    have hsum : ∑ k : Fin 3, w k * (2 * u k) = 2 * ∑ k : Fin 3, w k * u k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  rw [h12, Matrix.zero_mul, add_zero, h21, h11]

/-- Companion `kappa`-form of Schur-complement diagonalization for `n = 4`, expressing the
`(1, 1)` block directly as `2 * kappa 4 (gramMatrix p) y`. -/
theorem schurShear4_conj_helmertBorderMatrix_eq_kappa {p : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hp : IsCenteredSpanningConfig p) {V : Matrix (Fin 4) (Fin 3) ℝ}
    (hV : IsHelmertSubmatrix V) (y : EuclideanSpace ℝ (Fin 4)) :
    (schurShear4 (gramMatrix p) V (projectedGram (distMatrix p) V) y)ᵀ *
        helmertBorderMatrix (gramMatrix p) V (projectedGram (distMatrix p) V) y *
        schurShear4 (gramMatrix p) V (projectedGram (distMatrix p) V) y =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ 2 * kappa 4 (gramMatrix p) y) 0 0
        ((2 : ℝ) • projectedGram (distMatrix p) V) := by
  rw [schurShear4_conj_helmertBorderMatrix hp hV y]
  simp_rw [← two_mul_kappa_four_eq]

/-! ### Three-way `κ_4(y)` embedding trichotomy -/

private lemma posSemidef_schurDiag4_iff {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.PosDef) (s : ℝ) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ 2 * s) 0 0 ((2 : ℝ) • X)).PosSemidef ↔
      0 ≤ s := by
  have h2X : ((2 : ℝ) • X).PosDef := hX.smul (by norm_num)
  let D₀ := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ 2 * s) 0 0 ((2 : ℝ) • X)
  have hHerm : D₀.IsHermitian := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [D₀]
    · simp [D₀]
    · simp [D₀]
    · simpa [D₀] using congr_fun (congr_fun h2X.1 i) j
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hquad⟩ ↦ ?_, fun hs ↦ ⟨hHerm, fun v ↦ ?_⟩⟩
  · have hv := hquad (Sum.elim (fun _ ↦ 1) 0)
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.mulVec, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
      Matrix.zero_apply] at hv
    linarith
  · have hsplit : dotProduct (star v) (D₀ *ᵥ v) = (2 * s) * (v (Sum.inl 0)) ^ 2 +
        dotProduct (star (v ∘ Sum.inr)) (((2 : ℝ) • X) *ᵥ (v ∘ Sum.inr)) := by
      dsimp [D₀]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply]
      congr 1; ring
    rw [hsplit]
    exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (h2X.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr))
private lemma rank_schurDiag4_of_eq_zero {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.PosDef) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ) * 0) 0 0 ((2 : ℝ) • X)).rank = 3 := by
  have h2X : ((2 : ℝ) • X).PosDef := hX.smul (by norm_num)
  let L : Matrix (Fin 1 ⊕ Fin 3) (Fin 3) ℝ := Matrix.fromRows 0 1
  have hLTL : Lᵀ * L = 1 := by
    ext i j; simp [L, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]
  have hcong : Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ) * 0) 0 0 ((2 : ℝ) • X) =
      L * ((2 : ℝ) • X) * Lᵀ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [L, Matrix.mul_apply, Matrix.one_apply]
  rw [hcong, rank_mul_transpose_self hLTL,
    ((2 : ℝ) • X).rank_eq_card_iff_mulVec_injective.mpr h2X.mulVec_injective, Fintype.card_fin]
private lemma rank_schurDiag4_of_ne_zero {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.PosDef)
    {s : ℝ} (hs : s ≠ 0) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ 2 * s) 0 0 ((2 : ℝ) • X)).rank = 4 := by
  have h2X : ((2 : ℝ) • X).PosDef := hX.smul (by norm_num)
  let D₀ := Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ 2 * s) 0 0 ((2 : ℝ) • X)
  have hdet : IsUnit D₀.det := by
    rw [isUnit_iff_ne_zero]; dsimp [D₀]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one, Matrix.of_apply]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hs) h2X.det_pos.ne'
  have hunit : IsUnit D₀ := (Matrix.isUnit_iff_isUnit_det D₀).mpr hdet
  rw [D₀.rank_eq_card_iff_mulVec_injective.mpr (Matrix.mulVec_injective_of_isUnit hunit),
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
private lemma edmBorderMatrix_four_posSemidef_and_rank
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    (y : EuclideanSpace ℝ (Fin 4)) :
    let V := stdHelmertSubmatrix 4; let X := projectedGram (distMatrix p) V
    let s := kappa 4 (gramMatrix p) y
    ((edmBorderMatrix (distMatrix p) y).PosSemidef ↔ 0 ≤ s) ∧
      (edmBorderMatrix (distMatrix p) y).rank =
        (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ 2 * s) 0 0 ((2 : ℝ) • X)).rank := by
  intro V X s
  have hV : IsHelmertSubmatrix V := isHelmertSubmatrix_stdHelmertSubmatrix (by decide)
  have hQ2 : helmertOrthogonal V * (helmertOrthogonal V)ᵀ = 1 := (isHelmertSubmatrix_iff.mp hV).2.2
  have hM : IsUnit (schurShear4 (gramMatrix p) V X y) := isUnit_schurShear4 (gramMatrix p) V X y
  refine ⟨?_, ?_⟩
  · rw [← posSemidef_transpose_mul_self_iff hQ2, helmertOrthogonal_conj_edmBorderMatrix hp hV y,
      ← posSemidef_transpose_mul_self_iff_of_isUnit hM,
      schurShear4_conj_helmertBorderMatrix_eq_kappa hp hV y]
    exact posSemidef_schurDiag4_iff (posDef_projectedGram_four hp hV) s
  · rw [← rank_transpose_mul_self hQ2, helmertOrthogonal_conj_edmBorderMatrix hp hV y,
      ← rank_transpose_mul_self_of_isUnit hM,
      schurShear4_conj_helmertBorderMatrix_eq_kappa hp hV y]

/-- **Three-way `κ_4` embedding trichotomy (case `κ_4(y) = 0`).** For four affinely spanning
origin-centered satellites in `ℝ³`, `augmentedEDM (distMatrix p) y` is an EDM of embedding
dimension `3` if and only if `kappa 4 (gramMatrix p) y = 0`. -/
theorem isEDMOfEmbeddingDim_augmentedEDM_three_iff_kappa_eq_zero
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    (y : EuclideanSpace ℝ (Fin 4)) :
    IsEDMOfEmbeddingDim (augmentedEDM (distMatrix p) y) 3 ↔ kappa 4 (gramMatrix p) y = 0 := by
  have hX := posDef_projectedGram_four hp (isHelmertSubmatrix_stdHelmertSubmatrix (by decide))
  obtain ⟨hpsd, hrank⟩ := edmBorderMatrix_four_posSemidef_and_rank hp y
  rw [isEDMOfEmbeddingDim_augmentedEDM_iff (isSymm_distMatrix p) (distMatrix_apply_self p),
    hpsd, hrank]
  refine ⟨fun ⟨_, hr⟩ ↦ ?_, fun hs ↦ ⟨by linarith, hs ▸ rank_schurDiag4_of_eq_zero hX⟩⟩
  by_contra hne; rw [rank_schurDiag4_of_ne_zero hX hne] at hr; omega
/-- **Three-way `κ_4` embedding trichotomy (case `κ_4(y) > 0`).** For four affinely spanning
origin-centered satellites in `ℝ³`, `augmentedEDM (distMatrix p) y` is an EDM of embedding
dimension `4` if and only if `0 < kappa 4 (gramMatrix p) y`. -/
theorem isEDMOfEmbeddingDim_augmentedEDM_four_iff_kappa_pos
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    (y : EuclideanSpace ℝ (Fin 4)) :
    IsEDMOfEmbeddingDim (augmentedEDM (distMatrix p) y) 4 ↔ 0 < kappa 4 (gramMatrix p) y := by
  have hX := posDef_projectedGram_four hp (isHelmertSubmatrix_stdHelmertSubmatrix (by decide))
  obtain ⟨hpsd, hrank⟩ := edmBorderMatrix_four_posSemidef_and_rank hp y
  rw [isEDMOfEmbeddingDim_augmentedEDM_iff (isSymm_distMatrix p) (distMatrix_apply_self p),
    hpsd, hrank]
  refine ⟨fun ⟨hs, hr⟩ ↦ lt_of_le_of_ne hs (fun hzero ↦ ?_),
    fun hs ↦ ⟨hs.le, rank_schurDiag4_of_ne_zero hX hs.ne'⟩⟩
  rw [← hzero, rank_schurDiag4_of_eq_zero hX] at hr; omega
/-- **Three-way `κ_4` embedding trichotomy (case `κ_4(y) < 0`).** For four affinely spanning
origin-centered satellites in `ℝ³`, `augmentedEDM (distMatrix p) y` fails to be an EDM if and only
if `kappa 4 (gramMatrix p) y < 0`. -/
theorem not_isEDM_augmentedEDM_iff_kappa_neg
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    (y : EuclideanSpace ℝ (Fin 4)) :
    ¬ IsEDM (augmentedEDM (distMatrix p) y) ↔ kappa 4 (gramMatrix p) y < 0 := by
  obtain ⟨hpsd, _⟩ := edmBorderMatrix_four_posSemidef_and_rank hp y
  rw [isEDM_augmentedEDM_iff (isSymm_distMatrix p) (distMatrix_apply_self p), hpsd, not_le]

/-! ### Self-consistency characterizations, clock-bias recovery, and `κ_4` GPS reduction -/

/-- For four affinely spanning origin-centered satellites in `ℝ³`, a squared-pseudorange vector
`dm` is self-consistent if and only if `kappa 4 (gramMatrix p) dm = 0`. -/
theorem isSelfConsistent_four_iff_kappa_eq_zero
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    (dm : EuclideanSpace ℝ (Fin 4)) :
    IsSelfConsistent (distMatrix p) 3 dm ↔ kappa 4 (gramMatrix p) dm = 0 := by
  rw [isSelfConsistent_iff, isEDMOfEmbeddingDim_augmentedEDM_three_iff_kappa_eq_zero hp]
/-- **Intrinsic four-satellite self-consistency criterion.** For any `4 × 4` EDM `D` of embedding
dimension `3`, `dm` is self-consistent with `(D, 3)` if and only if
`kappa 4 (- (1 / 2) • (centeringMatrix 4 * D * centeringMatrix 4)) dm = 0`. -/
theorem isSelfConsistent_four_iff_kappa_centering_eq_zero
    {D : Matrix (Fin 4) (Fin 4) ℝ} (hD : IsEDMOfEmbeddingDim D 3)
    (dm : EuclideanSpace ℝ (Fin 4)) :
    IsSelfConsistent D 3 dm ↔
      kappa 4 (- (1 / 2 : ℝ) • (centeringMatrix 4 * D * centeringMatrix 4)) dm = 0 := by
  obtain ⟨p, rfl, hp⟩ := exists_isCenteredSpanningConfig_of_isEDMOfEmbeddingDim (by decide) hD
  rw [← gramMatrix_eq_neg_half_centeringMatrix hp]
  exact isSelfConsistent_four_iff_kappa_eq_zero hp dm
/-- **Quadratic-form self-consistency criterion (`B.pinv` form).** For four affinely spanning
origin-centered satellites in `ℝ³`, `dm` is self-consistent if and only if
`eᵀ (dm - b) = (dm - b)ᵀ B† (dm - b)`. -/
theorem isSelfConsistent_four_iff_dotProduct_pinv
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    (dm : EuclideanSpace ℝ (Fin 4)) :
    IsSelfConsistent (distMatrix p) 3 dm ↔
      dotProduct (onesVec 4) (dm.ofLp - Matrix.diag (gramMatrix p)) =
        dotProduct (dm.ofLp - Matrix.diag (gramMatrix p))
          ((gramMatrix p).pinv *ᵥ (dm.ofLp - Matrix.diag (gramMatrix p))) := by
  rw [isSelfConsistent_four_iff_kappa_eq_zero hp, kappa_four_eq, sub_eq_zero]
/-- **Quadratic-form self-consistency criterion (`configMatrix` form).** For four affinely spanning
origin-centered satellites in `ℝ³`, `dm` is self-consistent if and only if
`eᵀ (dm - b) = (dm - b)ᵀ P ((Pᵀ P)⁻¹)² Pᵀ (dm - b)` where `P = configMatrix p`. -/
theorem isSelfConsistent_four_iff_dotProduct_configMatrix
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    (dm : EuclideanSpace ℝ (Fin 4)) :
    IsSelfConsistent (distMatrix p) 3 dm ↔
      dotProduct (onesVec 4) (dm.ofLp - Matrix.diag (gramMatrix p)) =
        dotProduct (dm.ofLp - Matrix.diag (gramMatrix p))
          ((configMatrix p * (((configMatrix p)ᵀ * configMatrix p)⁻¹) ^ 2 *
              (configMatrix p)ᵀ) *ᵥ
            (dm.ofLp - Matrix.diag (gramMatrix p))) := by
  rw [isSelfConsistent_four_iff_dotProduct_pinv hp, pinv_gramMatrix_eq_configMatrix hp]
/-- Shifting `y` by `δ • onesEuclidean 4` shifts `kappa 4 (gramMatrix p)` by `4 * δ`. -/
theorem kappa_four_add_smul_onesEuclidean
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    (y : EuclideanSpace ℝ (Fin 4)) (δ : ℝ) :
    kappa 4 (gramMatrix p) (y + δ • onesEuclidean 4) = kappa 4 (gramMatrix p) y + 4 * δ := by
  let B := gramMatrix p
  let u : Fin 4 → ℝ := y.ofLp - Matrix.diag B
  have hshift : (y + δ • onesEuclidean 4).ofLp - Matrix.diag B = u + δ • onesVec 4 := by
    ext i; simp [u]; ring
  have hBpinv_e : B.pinv *ᵥ onesVec 4 = 0 := pinv_gramMatrix_mulVec_onesVec hp
  have he_Bpinv : dotProduct (onesVec 4) (B.pinv *ᵥ u) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, isSymm_pinv_gramMatrix p, hBpinv_e,
      zero_dotProduct]
  change kappa 4 B (y + δ • onesEuclidean 4) = kappa 4 B y + 4 * δ
  rw [kappa_four_eq, kappa_four_eq, hshift, dotProduct_add, dotProduct_smul,
    dotProduct_onesVec_self, Matrix.mulVec_add, Matrix.mulVec_smul, hBpinv_e, smul_zero, add_zero,
    add_dotProduct, smul_dotProduct, he_Bpinv, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  change (dotProduct (onesVec 4) u + δ * (4 : ℕ)) - dotProduct u (B.pinv *ᵥ u) =
    dotProduct (onesVec 4) u - dotProduct u (B.pinv *ᵥ u) + 4 * δ
  push_cast; ring
/-- **Constant clock-bias recovery (`n = 4`).** If `d` is self-consistent for four affinely
spanning origin-centered satellites in `ℝ³` and `dm = d + δ • onesEuclidean 4`, then
`δ = (1 / 4) * kappa 4 (gramMatrix p) dm`. -/
theorem const_bias_eq_quarter_kappa_four
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {d dm : EuclideanSpace ℝ (Fin 4)} {δ : ℝ}
    (hd : IsSelfConsistent (distMatrix p) 3 d)
    (hdm : dm = d + δ • onesEuclidean 4) :
    δ = (1 / 4 : ℝ) * kappa 4 (gramMatrix p) dm := by
  have hk0 : kappa 4 (gramMatrix p) d = 0 := (isSelfConsistent_four_iff_kappa_eq_zero hp d).mp hd
  rw [hdm, kappa_four_add_smul_onesEuclidean hp d δ, hk0, zero_add]; ring
/-- **Equivalence of four-satellite GPS localization with `IsOptimalKappa4`.** For four affinely
spanning origin-centered satellites in `ℝ³`, `yStar` solves `IsOptimalGPS (distMatrix p) 3 dm` if
and only if `yStar` solves `IsOptimalKappa4 (gramMatrix p) dm`. -/
theorem isOptimalGPS_four_iff_isOptimalKappa4
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    (dm yStar : EuclideanSpace ℝ (Fin 4)) :
    IsOptimalGPS (distMatrix p) 3 dm yStar ↔ IsOptimalKappa4 (gramMatrix p) dm yStar := by
  simp only [isOptimalGPS_iff, isOptimalKappa4_iff, isSelfConsistent_four_iff_kappa_eq_zero hp,
    gpsObjective_def]

/-! ### Constructive spectral decomposition of `B.pinv` and reduction to diagonalized QCQP -/

private lemma mu_bounds_of_isPinvSpectralBasis4
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ} (hSpec : IsPinvSpectralBasis4 B S μ) :
    0 < μ 0 ∧ (∀ i : Fin 3, 0 < μ i.castSucc) ∧ (∀ i : Fin 4, 0 ≤ μ i ∧ μ i ≤ μ 0) := by
  rcases isPinvSpectralBasis4_iff.mp hSpec with ⟨_, _, _, h01, h12, h2pos, h3, _⟩
  have h0pos : 0 < μ 0 := by linarith
  refine ⟨h0pos, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · change 0 < μ 0; exact h0pos
    · change 0 < μ 1; linarith
    · change 0 < μ 2; exact h2pos
  · fin_cases i
    · change 0 ≤ μ 0 ∧ μ 0 ≤ μ 0; exact ⟨h0pos.le, le_rfl⟩
    · change 0 ≤ μ 1 ∧ μ 1 ≤ μ 0; exact ⟨by linarith, h01⟩
    · change 0 ≤ μ 2 ∧ μ 2 ≤ μ 0; exact ⟨h2pos.le, by linarith⟩
    · change 0 ≤ μ 3 ∧ μ 3 ≤ μ 0; exact ⟨by linarith, by linarith⟩

/-- **Existence of an ordered orthogonal spectral basis for `(gramMatrix p).pinv` (`n = 4`).** For
every origin-centered affinely spanning configuration `p : Fin 4 → EuclideanSpace ℝ (Fin 3)`, there
exist `S` and `μ` satisfying `IsPinvSpectralBasis4 (gramMatrix p) S μ`. -/
theorem exists_isPinvSpectralBasis4
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p) :
    ∃ (S : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4 → ℝ),
      IsPinvSpectralBasis4 (gramMatrix p) S μ := by
  let V : Matrix (Fin 4) (Fin 3) ℝ := stdHelmertSubmatrix 4
  have hV : IsHelmertSubmatrix V := isHelmertSubmatrix_stdHelmertSubmatrix (by decide)
  let X : Matrix (Fin 3) (Fin 3) ℝ := projectedGram (distMatrix p) V
  have hXinv : (X⁻¹).PosDef := (posDef_projectedGram_four hp hV).inv
  let hH : (X⁻¹).IsHermitian := hXinv.1
  let U₀ : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let e₀ : Fin 3 → ℝ := hH.eigenvalues
  have hU₀_left : U₀ᵀ * U₀ = 1 := by
    simpa [U₀, Matrix.star_eq_conjTranspose, conjTranspose_real4] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU₀_spec : X⁻¹ = U₀ * Matrix.diagonal e₀ * U₀ᵀ := by
    simpa [U₀, e₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_real4, Function.comp_def] using hH.spectral_theorem
  let π : Equiv.Perm (Fin 3) := Fin.revPerm.trans (Tuple.sort e₀)
  let U₃ : Matrix (Fin 3) (Fin 3) ℝ := U₀.submatrix id π
  let μ₀ : Fin 3 → ℝ := e₀ ∘ π
  have hμ₀_anti : Antitone μ₀ := fun _ _ hab ↦ Tuple.monotone_sort e₀ (Fin.rev_le_rev.mpr hab)
  have hU₃_left : U₃ᵀ * U₃ = 1 := by
    ext j₁ j₂
    simpa [U₃, Matrix.mul_apply, Matrix.one_apply, π.injective.eq_iff] using
      congr_fun (congr_fun hU₀_left (π j₁)) (π j₂)
  have hU₃_spec : X⁻¹ = U₃ * Matrix.diagonal μ₀ * U₃ᵀ := by
    rw [hU₀_spec]; ext i₁ i₂
    simp only [U₃, μ₀, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Function.comp_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (Equiv.sum_comp π (fun k ↦ U₀ i₁ k * e₀ k * U₀ i₂ k)).symm
  let W : Matrix (Fin 4) (Fin 3) ℝ := V * U₃
  have hWTW : Wᵀ * W = 1 := by
    calc Wᵀ * W = U₃ᵀ * (Vᵀ * V) * U₃ := by
          dsimp [W]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hV.transpose_mul_self, Matrix.mul_one, hU₃_left]
  have hWTe : Wᵀ *ᵥ onesVec 4 = 0 := by
    dsimp [W]
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hV.transpose_mulVec_onesVec,
      Matrix.mulVec_zero]
  let S : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if hj : j.1 < 3 then W i ⟨j.1, hj⟩ else 1 / 2
  let μ : Fin 4 → ℝ := fun j ↦ if hj : j.1 < 3 then μ₀ ⟨j.1, hj⟩ else 0
  have hWcol (k : Fin 3) : ∑ i : Fin 4, W i k = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hWTe k
  have hSTS : Sᵀ * S = 1 := by
    ext j₁ j₂
    by_cases h₁ : j₁.1 < 3 <;> by_cases h₂ : j₂.1 < 3
    · have hk := congr_fun (congr_fun hWTW ⟨j₁.1, h₁⟩) ⟨j₂.1, h₂⟩
      have heq : (⟨j₁.1, h₁⟩ : Fin 3) = ⟨j₂.1, h₂⟩ ↔ j₁ = j₂ :=
        ⟨fun h ↦ Fin.ext (congrArg (Fin.val (n := 3)) h), fun h ↦ by subst h; rfl⟩
      simpa [S, h₁, h₂, Matrix.mul_apply, Matrix.one_apply, heq] using hk
    · have hne : j₁ ≠ j₂ := fun h ↦ h₂ (h ▸ h₁)
      simp [S, h₁, h₂, hne, Matrix.mul_apply, ← Finset.sum_mul, hWcol ⟨j₁.1, h₁⟩]
    · have hne : j₁ ≠ j₂ := fun h ↦ h₁ (h ▸ h₂)
      simp [S, h₁, h₂, hne, Matrix.mul_apply, ← Finset.mul_sum, hWcol ⟨j₂.1, h₂⟩]
    · have hj₁ : j₁ = 3 := Fin.ext (by omega)
      have hj₂ : j₂ = 3 := Fin.ext (by omega)
      subst hj₁; subst hj₂
      simp only [S, h₁, ↓reduceDIte, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
  have hBpinv : (gramMatrix p).pinv = S * Matrix.diagonal μ * Sᵀ := by
    rw [pinv_gramMatrix_four_eq_helmert_inv hp hV, hU₃_spec]
    have hW_eq : V * (U₃ * Matrix.diagonal μ₀ * U₃ᵀ) * Vᵀ = W * Matrix.diagonal μ₀ * Wᵀ := by
      dsimp [W]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hW_eq]; ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [Fin.sum_univ_three, Fin.sum_univ_four, S, μ]
  refine ⟨S, μ, isPinvSpectralBasis4_iff.mpr ⟨hSTS, mul_eq_one_comm.mp hSTS, hBpinv,
    hμ₀_anti (by decide : (0 : Fin 3) ≤ 1), hμ₀_anti (by decide : (1 : Fin 3) ≤ 2),
    hXinv.eigenvalues_pos (π 2), by simp [μ], ?_⟩⟩
  ext i; simp [S]

private lemma half_smul_transpose_mulVec_onesVec4
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ} (hSpec : IsPinvSpectralBasis4 B S μ) :
    (1 / 2 : ℝ) • (Sᵀ *ᵥ onesVec 4) = Pi.single 3 1 := by
  rcases isPinvSpectralBasis4_iff.mp hSpec with ⟨hSTS, _, _, _, _, _, _, hcol3⟩
  have he : onesVec 4 = (2 : ℝ) • (S *ᵥ Pi.single 3 1) := by
    rw [Matrix.mulVec_single_one]
    change onesVec 4 = (2 : ℝ) • (fun i ↦ S i 3)
    rw [hcol3, smul_smul]; norm_num
  rw [he, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hSTS, Matrix.one_mulVec, smul_smul]; norm_num
/-- For `i : Fin 3`, coordinate `i.castSucc` of `spectralCoeff4 B S μ dm` equals
`- μ i.castSucc * dotProduct (fun k ↦ S k i.castSucc) (dm.ofLp - Matrix.diag B)`. -/
theorem spectralCoeff4_castSucc {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (dm : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    spectralCoeff4 B S μ dm i.castSucc =
      - μ i.castSucc * dotProduct (fun k ↦ S k i.castSucc) (dm.ofLp - Matrix.diag B) := by
  have he := congr_fun (half_smul_transpose_mulVec_onesVec4 hSpec) i.castSucc
  have hne : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
  rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne] at he
  rw [spectralCoeff4_apply, he, add_zero]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; ring
/-- The fourth coordinate `spectralCoeff4 B S μ dm 3` equals `1`. -/
theorem spectralCoeff4_three {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (dm : EuclideanSpace ℝ (Fin 4)) :
    spectralCoeff4 B S μ dm 3 = 1 := by
  have he := congr_fun (half_smul_transpose_mulVec_onesVec4 hSpec) 3
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at he
  have hμ3 : μ 3 = 0 := (isPinvSpectralBasis4_iff.mp hSpec).2.2.2.2.2.2.1
  rw [spectralCoeff4_apply, hμ3, zero_mul, neg_zero, zero_add, he]
/-- Nondegeneracy condition `spectralCoeff4 B S μ dm 0 ≠ 0`: holds if and only if `dm - diag(B)`
is not orthogonal to the leading eigenvector column `k ↦ S k 0` of `B.pinv`. -/
theorem spectralCoeff4_zero_ne_zero_iff {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (dm : EuclideanSpace ℝ (Fin 4)) :
    spectralCoeff4 B S μ dm 0 ≠ 0 ↔
      dotProduct (fun k ↦ S k 0) (dm.ofLp - Matrix.diag B) ≠ 0 := by
  have h0 : spectralCoeff4 B S μ dm 0 =
      - μ 0 * dotProduct (fun k ↦ S k 0) (dm.ofLp - Matrix.diag B) :=
    spectralCoeff4_castSucc hSpec dm 0
  have hμ0 : 0 < μ 0 := (mu_bounds_of_isPinvSpectralBasis4 hSpec).1
  rw [h0, mul_ne_zero_iff, neg_ne_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hμ0.ne', h⟩⟩

/-- **Spectral expansion of `kappa 4 B` under `y = S x + dm`.** Given an orthogonal spectral basis
`(S, μ)` of `B.pinv`, substituting `y = WithLp.toLp 2 (S *ᵥ x.ofLp) + dm` transforms `kappa 4 B y`
into `- (xᵀ Λ x - 2 cᵀ x - κ_4(dm))`. -/
theorem kappa_four_spectral_add {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (dm x : EuclideanSpace ℝ (Fin 4)) :
    kappa 4 B (WithLp.toLp 2 (S *ᵥ x.ofLp) + dm) =
      - (dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) -
          2 * dotProduct (spectralCoeff4 B S μ dm) x.ofLp - kappa 4 B dm) := by
  rcases isPinvSpectralBasis4_iff.mp hSpec with ⟨hSTS, _, hBpinv, _⟩
  let d₀ : Fin 4 → ℝ := dm.ofLp - Matrix.diag B
  have hS_inv (w : Fin 4 → ℝ) : Sᵀ *ᵥ (S *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, hSTS, Matrix.one_mulVec]
  have hshift : (WithLp.toLp 2 (S *ᵥ x.ofLp) + dm).ofLp - Matrix.diag B = S *ᵥ x.ofLp + d₀ := by
    ext i; simp [d₀, add_sub_assoc]
  have hlin : dotProduct (onesVec 4) (S *ᵥ x.ofLp + d₀) =
      dotProduct (Sᵀ *ᵥ onesVec 4) x.ofLp + dotProduct (onesVec 4) d₀ := by
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hmul : B.pinv *ᵥ (S *ᵥ x.ofLp + d₀) =
      S *ᵥ (Matrix.diagonal μ *ᵥ x.ofLp) + B.pinv *ᵥ d₀ := by
    rw [Matrix.mulVec_add, hBpinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hS_inv]
  have hq_xx : dotProduct (S *ᵥ x.ofLp) (S *ᵥ (Matrix.diagonal μ *ᵥ x.ofLp)) =
      dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_inv]
  have hq_dx : dotProduct d₀ (S *ᵥ (Matrix.diagonal μ *ᵥ x.ofLp)) =
      dotProduct ((Matrix.diagonal μ * Sᵀ) *ᵥ d₀) x.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.diagonal_transpose, Matrix.mulVec_mulVec]
  have hq_xd : dotProduct (S *ᵥ x.ofLp) (B.pinv *ᵥ d₀) =
      dotProduct ((Matrix.diagonal μ * Sᵀ) *ᵥ d₀) x.ofLp := by
    rw [hBpinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_inv, Matrix.mulVec_mulVec,
      dotProduct_comm]
  have hcoeff : 2 * dotProduct (spectralCoeff4 B S μ dm) x.ofLp =
      - (2 * dotProduct ((Matrix.diagonal μ * Sᵀ) *ᵥ d₀) x.ofLp) +
        dotProduct (Sᵀ *ᵥ onesVec 4) x.ofLp := by
    rw [spectralCoeff4_def, add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    dsimp [d₀]; ring
  rw [kappa_four_eq, kappa_four_eq, hshift, hlin, hmul, add_dotProduct, dotProduct_add,
    dotProduct_add, hq_xx, hq_dx, hq_xd, hcoeff]
  dsimp [d₀]; ring
private lemma norm_sq_toLp_mulVec_of_orthogonal {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hSTS : Sᵀ * S = 1) (v : Fin 4 → ℝ) :
    ‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hnorm (w : Fin 4 → ℝ) : ‖WithLp.toLp 2 w‖ ^ 2 = dotProduct w w := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hnorm, hnorm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hSTS, Matrix.one_mulVec]
private lemma toLp_mulVec_transpose_sub_add {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hSST : S * Sᵀ = 1) (y dm : EuclideanSpace ℝ (Fin 4)) :
    WithLp.toLp 2 (S *ᵥ (Sᵀ *ᵥ (y - dm).ofLp)) + dm = y := by
  ext i
  have hi := congr_fun (show (S * Sᵀ) *ᵥ (y - dm).ofLp = (y - dm).ofLp by
    rw [hSST, Matrix.one_mulVec]) i
  rw [← Matrix.mulVec_mulVec] at hi
  simpa using congrArg (· + dm.ofLp i) hi

/-- **Equivalence of the diagonalized QCQP `IsOptimalSpectral4` with `IsOptimalKappa4`.** Under an
ordered orthogonal spectral basis `(S, μ)` of `B.pinv`, `xStar` solves `IsOptimalSpectral4` if and
only if `WithLp.toLp 2 (S *ᵥ xStar.ofLp) + dm` solves `IsOptimalKappa4 B dm`. -/
theorem isOptimalSpectral4_iff_isOptimalKappa4
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (dm xStar : EuclideanSpace ℝ (Fin 4)) :
    IsOptimalSpectral4 μ (spectralCoeff4 B S μ dm) (kappa 4 B dm) xStar ↔
      IsOptimalKappa4 B dm (WithLp.toLp 2 (S *ᵥ xStar.ofLp) + dm) := by
  rcases isPinvSpectralBasis4_iff.mp hSpec with ⟨hSTS, hSST, _⟩
  rw [isOptimalSpectral4_iff, isOptimalKappa4_iff, kappa_four_spectral_add hSpec dm xStar,
    neg_eq_zero, add_sub_cancel_right, norm_sq_toLp_mulVec_of_orthogonal hSTS]
  simp only [WithLp.toLp_ofLp]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Sᵀ *ᵥ (y - dm).ofLp)
    have hy_eq : WithLp.toLp 2 (S *ᵥ x.ofLp) + dm = y := toLp_mulVec_transpose_sub_add hSST y dm
    have hx :
        dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) -
            2 * dotProduct (spectralCoeff4 B S μ dm) x.ofLp - kappa 4 B dm = 0 := by
      have hk := kappa_four_spectral_add hSpec dm x
      rw [hy_eq, hy] at hk; linarith
    have hnorm : ‖x‖ ^ 2 = ‖y - dm‖ ^ 2 := by
      rw [← norm_sq_toLp_mulVec_of_orthogonal hSTS x.ofLp, ← hy_eq, add_sub_cancel_right]
    exact hnorm ▸ h x hx
  · let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (S *ᵥ x.ofLp) + dm
    have hy : kappa 4 B y = 0 := by
      dsimp [y]; rw [kappa_four_spectral_add hSpec dm x, hx, neg_zero]
    have hnorm : ‖y - dm‖ ^ 2 = ‖x‖ ^ 2 := by
      dsimp [y]
      rw [add_sub_cancel_right, norm_sq_toLp_mulVec_of_orthogonal hSTS, WithLp.toLp_ofLp]
    exact hnorm ▸ h y hy

/-- **Equivalence of the diagonalized QCQP `IsOptimalSpectral4` with `IsOptimalGPS` (`n = 4`).**
For four affinely spanning origin-centered satellites in `ℝ³` and an ordered orthogonal spectral
basis `(S, μ)` of `(gramMatrix p).pinv`, `xStar` solves `IsOptimalSpectral4` if and only if
`WithLp.toLp 2 (S *ᵥ xStar.ofLp) + dm` solves `IsOptimalGPS (distMatrix p) 3 dm`. -/
theorem isOptimalSpectral4_iff_isOptimalGPS
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 (gramMatrix p) S μ)
    (dm xStar : EuclideanSpace ℝ (Fin 4)) :
    IsOptimalSpectral4 μ (spectralCoeff4 (gramMatrix p) S μ dm) (kappa 4 (gramMatrix p) dm)
        xStar ↔
      IsOptimalGPS (distMatrix p) 3 dm (WithLp.toLp 2 (S *ᵥ xStar.ofLp) + dm) :=
  (isOptimalSpectral4_iff_isOptimalKappa4 hSpec dm xStar).trans
    (isOptimalGPS_four_iff_isOptimalKappa4 hp dm _).symm

/-! ### Lagrangian calculus, LICQ, second-order condition, and global optimality -/

private lemma inner_euclidean4_eq_dotProduct (a b : EuclideanSpace ℝ (Fin 4)) :
    ⟪a, b⟫ = dotProduct a.ofLp b.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Continuous linear map representing the Fréchet derivative of `x ↦ lagrangian4 μ c κ x lam` at
`x`, given by `v ↦ 2 * dotProduct ((1 - lam • Matrix.diagonal μ) *ᵥ x.ofLp + lam • c) v.ofLp`. -/
noncomputable def lagrangian4FDerivX (μ c : Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (2 : ℝ) • innerSL ℝ (WithLp.toLp 2 ((1 - lam • Matrix.diagonal μ) *ᵥ x.ofLp + lam • c))
/-- Definitional unfolding of `lagrangian4FDerivX`. -/
theorem lagrangian4FDerivX_def (μ c : Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) :
    lagrangian4FDerivX μ c x lam =
      (2 : ℝ) • innerSL ℝ (WithLp.toLp 2 ((1 - lam • Matrix.diagonal μ) *ᵥ x.ofLp + lam • c)) := by
  rfl
/-- Evaluation of `lagrangian4FDerivX μ c x lam` on a tangent vector `v`. -/
@[simp, grind =] theorem lagrangian4FDerivX_apply (μ c : Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    lagrangian4FDerivX μ c x lam v =
      2 * dotProduct ((1 - lam • Matrix.diagonal μ) *ᵥ x.ofLp + lam • c) v.ofLp := by
  rw [lagrangian4FDerivX_def, smul_apply, innerSL_apply_apply, inner_euclidean4_eq_dotProduct,
    smul_eq_mul]
/-- Stationary-point characterization: `lagrangian4FDerivX μ c x lam = 0` if and only if the primal
KKT equation `(1 - lam • Matrix.diagonal μ) *ᵥ x.ofLp + lam • c = 0` holds. -/
theorem lagrangian4FDerivX_eq_zero_iff (μ c : Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) :
    lagrangian4FDerivX μ c x lam = 0 ↔
      (1 - lam • Matrix.diagonal μ) *ᵥ x.ofLp + lam • c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by ext v; simp [lagrangian4FDerivX_apply, h]⟩
  let g : Fin 4 → ℝ := (1 - lam • Matrix.diagonal μ) *ᵥ x.ofLp + lam • c
  have hg : lagrangian4FDerivX μ c x lam (WithLp.toLp 2 g) = 0 := by simp [h]
  rw [lagrangian4FDerivX_apply] at hg
  exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left two_ne_zero)

/-- **Primal Fréchet derivative of `lagrangian4`.** At `(x, lam)`, the Fréchet derivative of
`y ↦ lagrangian4 μ c κ y lam` is `lagrangian4FDerivX μ c x lam`. -/
theorem hasFDerivAt_lagrangian4_x (μ c : Fin 4 → ℝ) (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) :
    HasFDerivAt (fun y ↦ lagrangian4 μ c κ y lam) (lagrangian4FDerivX μ c x lam) x := by
  let LμLin : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun y ↦ WithLp.toLp 2 (Matrix.diagonal μ *ᵥ y.ofLp)
      map_add' := fun a b ↦ by ext i; simp [Matrix.mulVec_diagonal, mul_add]
      map_smul' := fun r a ↦ by ext i; simp [Matrix.mulVec_diagonal]; ring }
  let Lμ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := LμLin.toContinuousLinearMap
  have hLμ_ofLp (y : EuclideanSpace ℝ (Fin 4)) : (Lμ y).ofLp = Matrix.diagonal μ *ᵥ y.ofLp := rfl
  have hfun : (fun y : EuclideanSpace ℝ (Fin 4) ↦ lagrangian4 μ c κ y lam) =
      fun y ↦ ‖y‖ ^ 2 - lam * ((⟪y, Lμ y⟫ - 2 * innerSL ℝ (WithLp.toLp 2 c) y) - κ) := by
    ext y
    rw [lagrangian4_def, inner_euclidean4_eq_dotProduct y (Lμ y), hLμ_ofLp, innerSL_apply_apply,
      inner_euclidean4_eq_dotProduct (WithLp.toLp 2 c) y]
  rw [hfun]
  have h1 := (hasFDerivAt_id x).norm_sq
  have h2 := (hasFDerivAt_id x).inner ℝ Lμ.hasFDerivAt
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ 2 * innerSL ℝ (WithLp.toLp 2 c) y)
      ((2 : ℝ) • innerSL ℝ (WithLp.toLp 2 c)) x := by
    simpa using (innerSL ℝ (WithLp.toLp 2 c)).hasFDerivAt.const_mul 2
  refine (h1.sub (((h2.sub h3).sub_const κ).const_mul lam)).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul, lagrangian4FDerivX_apply, id_eq]
  rw [inner_euclidean4_eq_dotProduct x v, inner_euclidean4_eq_dotProduct x (Lμ v),
    inner_euclidean4_eq_dotProduct v (Lμ x), inner_euclidean4_eq_dotProduct (WithLp.toLp 2 c) v,
    hLμ_ofLp, hLμ_ofLp]
  have hsym : dotProduct x.ofLp (Matrix.diagonal μ *ᵥ v.ofLp) =
      dotProduct (Matrix.diagonal μ *ᵥ x.ofLp) v.ofLp := by
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsym, dotProduct_comm v.ofLp (Matrix.diagonal μ *ᵥ x.ofLp)]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, add_dotProduct,
    sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring
/-- The primal Fréchet derivative `fderiv ℝ (fun y ↦ lagrangian4 μ c κ y lam) x` vanishes if and
only if `(1 - lam • Matrix.diagonal μ) *ᵥ x.ofLp + lam • c = 0`. -/
theorem fderiv_lagrangian4_x_eq_zero_iff (μ c : Fin 4 → ℝ) (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) :
    fderiv ℝ (fun y ↦ lagrangian4 μ c κ y lam) x = 0 ↔
      (1 - lam • Matrix.diagonal μ) *ᵥ x.ofLp + lam • c = 0 := by
  rw [(hasFDerivAt_lagrangian4_x μ c κ x lam).fderiv, lagrangian4FDerivX_eq_zero_iff]
/-- **Multiplier derivative of `lagrangian4`.** With respect to `lam`, `lagrangian4 μ c κ x` has
derivative `- (xᵀ Λ x) + 2 cᵀ x + κ`. -/
theorem hasDerivAt_lagrangian4_lam (μ c : Fin 4 → ℝ) (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) :
    HasDerivAt (fun l ↦ lagrangian4 μ c κ x l)
      (- dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) + 2 * dotProduct c x.ofLp + κ) lam := by
  have hfun : (fun l ↦ lagrangian4 μ c κ x l) =
      fun l ↦ ‖x‖ ^ 2 -
        l * (dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) - 2 * dotProduct c x.ofLp - κ) := by
    ext l; exact lagrangian4_def μ c κ x l
  rw [hfun]
  exact (((hasDerivAt_id' lam).mul_const
    (dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) - 2 * dotProduct c x.ofLp - κ)).const_sub
    (‖x‖ ^ 2)).congr_deriv (by ring)
/-- Vanishing of the `lam`-derivative of `lagrangian4` is equivalent to `xᵀ Λ x - 2 cᵀ x - κ = 0`.
-/
theorem deriv_lagrangian4_lam_eq_zero_iff (μ c : Fin 4 → ℝ) (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) :
    deriv (fun l ↦ lagrangian4 μ c κ x l) lam = 0 ↔
      dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) - 2 * dotProduct c x.ofLp - κ = 0 := by
  rw [(hasDerivAt_lagrangian4_lam μ c κ x lam).deriv]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- **Linear independence constraint qualification (LICQ) for the four-satellite QCQP.** Under
`IsPinvSpectralBasis4 B S μ`, the constraint gradient factor `Λ x - c` never vanishes. -/
theorem diagonal_mulVec_sub_spectralCoeff4_ne_zero
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (dm : EuclideanSpace ℝ (Fin 4)) (x : Fin 4 → ℝ) :
    Matrix.diagonal μ *ᵥ x - spectralCoeff4 B S μ dm ≠ 0 := by
  intro h
  have h3 := congr_fun h 3
  have hμ3 : μ 3 = 0 := (isPinvSpectralBasis4_iff.mp hSpec).2.2.2.2.2.2.1
  rw [Pi.sub_apply, Matrix.mulVec_diagonal, hμ3, zero_mul, spectralCoeff4_three hSpec dm,
    Pi.zero_apply] at h3
  norm_num at h3

private lemma one_sub_smul_diagonal_eq_diagonal (μ : Fin 4 → ℝ) (lam : ℝ) :
    1 - lam • Matrix.diagonal μ = Matrix.diagonal (fun i ↦ 1 - lam * μ i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
private lemma one_sub_mul_mu_pos_of_lt {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) {lam : ℝ} (hlam : lam < 1 / μ 0) (i : Fin 4) :
    0 < 1 - lam * μ i := by
  obtain ⟨hμ0, _, hbounds⟩ := mu_bounds_of_isPinvSpectralBasis4 hSpec
  obtain ⟨hnonneg, hle⟩ := hbounds i
  have hlt0 : lam * μ 0 < 1 := (lt_div_iff₀ hμ0).mp hlam
  rcases le_or_gt 0 lam with hlam0 | hlam_neg
  · linarith [mul_le_mul_of_nonneg_left hle hlam0]
  · linarith [mul_nonpos_of_nonpos_of_nonneg hlam_neg.le hnonneg]
/-- **Second-order Hessian positive-definiteness threshold (`n = 4`).** Under
`IsPinvSpectralBasis4 B S μ`, `1 - lam • Matrix.diagonal μ` is positive definite if and only if
`lam < 1 / μ 0`. -/
theorem posDef_one_sub_smul_diagonal_iff
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (lam : ℝ) :
    (1 - lam • Matrix.diagonal μ).PosDef ↔ lam < 1 / μ 0 := by
  obtain ⟨hμ0, _, _⟩ := mu_bounds_of_isPinvSpectralBasis4 hSpec
  rw [one_sub_smul_diagonal_eq_diagonal, Matrix.posDef_diagonal_iff]
  exact ⟨fun h ↦ (lt_div_iff₀ hμ0).mpr (by linarith [h 0]),
    fun hlam i ↦ one_sub_mul_mu_pos_of_lt hSpec hlam i⟩
/-- For `lam < 1 / μ 0`, `1 - lam • Matrix.diagonal μ` is nonsingular (`IsUnit`). -/
theorem isUnit_one_sub_smul_diagonal_of_lt
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) {lam : ℝ} (hlam : lam < 1 / μ 0) :
    IsUnit (1 - lam • Matrix.diagonal μ) :=
  ((posDef_one_sub_smul_diagonal_iff hSpec lam).mpr hlam).isUnit
private lemma one_sub_smul_diagonal_inv_eq
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) {lam : ℝ} (hlam : lam < 1 / μ 0) :
    (1 - lam • Matrix.diagonal μ)⁻¹ = Matrix.diagonal (fun i ↦ (1 - lam * μ i)⁻¹) := by
  rw [one_sub_smul_diagonal_eq_diagonal]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : Fin 4 ↦ (1 - lam * μ i) * (1 - lam * μ i)⁻¹) = fun _ ↦ 1 :=
    funext fun i ↦ mul_inv_cancel₀ (one_sub_mul_mu_pos_of_lt hSpec hlam i).ne'
  rw [h1, Matrix.diagonal_one]

/-- **Primal KKT resolution (`n = 4`).** For `lam < 1 / μ 0`, a vector `x` satisfies
`(1 - lam • Matrix.diagonal μ) *ᵥ x.ofLp + lam • c = 0` if and only if `x = kktX4 μ c lam`. -/
theorem kkt_stationary_iff_eq_kktX4
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (c : Fin 4 → ℝ)
    {lam : ℝ} (hlam : lam < 1 / μ 0) (x : EuclideanSpace ℝ (Fin 4)) :
    (1 - lam • Matrix.diagonal μ) *ᵥ x.ofLp + lam • c = 0 ↔ x = kktX4 μ c lam := by
  let A := 1 - lam • Matrix.diagonal μ
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_one_sub_smul_diagonal_of_lt hSpec hlam)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hAx : A *ᵥ x.ofLp = - (lam • c) := eq_neg_of_add_eq_zero_left h
    ext i; rw [ofLp_kktX4]
    have hinv : A⁻¹ *ᵥ (A *ᵥ x.ofLp) = x.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
    have hx_eq : x.ofLp = - (lam • (A⁻¹ *ᵥ c)) := by
      rw [← hinv, hAx, Matrix.mulVec_neg, Matrix.mulVec_smul]
    exact congr_fun hx_eq i
  · rw [h, ofLp_kktX4]
    change A *ᵥ (- (lam • (A⁻¹ *ᵥ c))) + lam • c = 0
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec, neg_add_cancel]

/-- **Completion-of-squares identity for the four-satellite QCQP.** When `lamStar < 1 / μ 0` and
`kktX4 μ c lamStar` is feasible, every feasible vector `x` satisfies
`‖x‖² - ‖kktX4 μ c lamStar‖² = (x - x*)ᵀ (I - λ* Λ) (x - x*)`. -/
theorem norm_sq_sub_norm_sq_kktX4
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) {c : Fin 4 → ℝ} {κ lamStar : ℝ}
    (hlam : lamStar < 1 / μ 0)
    (hfeasStar :
      dotProduct (kktX4 μ c lamStar).ofLp (Matrix.diagonal μ *ᵥ (kktX4 μ c lamStar).ofLp) -
        2 * dotProduct c (kktX4 μ c lamStar).ofLp - κ = 0)
    {x : EuclideanSpace ℝ (Fin 4)}
    (hfeas : dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) - 2 * dotProduct c x.ofLp - κ = 0) :
    ‖x‖ ^ 2 - ‖kktX4 μ c lamStar‖ ^ 2 =
      dotProduct (x.ofLp - (kktX4 μ c lamStar).ofLp)
        ((1 - lamStar • Matrix.diagonal μ) *ᵥ (x.ofLp - (kktX4 μ c lamStar).ofLp)) := by
  let xStar := kktX4 μ c lamStar
  have hstat : (1 - lamStar • Matrix.diagonal μ) *ᵥ xStar.ofLp + lamStar • c = 0 :=
    (kkt_stationary_iff_eq_kktX4 hSpec c hlam xStar).mpr rfl
  have hcoord (i : Fin 4) : lamStar * c i = - ((1 - lamStar * μ i) * xStar.ofLp i) := by
    have hi := congr_fun hstat i
    rw [one_sub_smul_diagonal_eq_diagonal, Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hi
    linarith
  have hnorm_eq (v : EuclideanSpace ℝ (Fin 4)) : ‖v‖ ^ 2 = ∑ i : Fin 4, (v.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hquad (v : EuclideanSpace ℝ (Fin 4)) : ‖v‖ ^ 2 - lamStar *
      (dotProduct v.ofLp (Matrix.diagonal μ *ᵥ v.ofLp) - 2 * dotProduct c v.ofLp) =
      ∑ i : Fin 4, ((1 - lamStar * μ i) * (v.ofLp i) ^ 2 + 2 * (lamStar * c i) * v.ofLp i) := by
    rw [hnorm_eq v]
    simp only [dotProduct, Matrix.mulVec_diagonal, mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlhs : ‖x‖ ^ 2 - ‖xStar‖ ^ 2 =
      (‖x‖ ^ 2 - lamStar *
        (dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) - 2 * dotProduct c x.ofLp)) -
      (‖xStar‖ ^ 2 - lamStar *
        (dotProduct xStar.ofLp (Matrix.diagonal μ *ᵥ xStar.ofLp) -
          2 * dotProduct c xStar.ofLp)) := by
    have hx0 : dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) - 2 * dotProduct c x.ofLp = κ := by
      linarith
    have hs0 : dotProduct xStar.ofLp (Matrix.diagonal μ *ᵥ xStar.ofLp) -
        2 * dotProduct c xStar.ofLp = κ := by linarith
    rw [hx0, hs0]; ring
  change ‖x‖ ^ 2 - ‖xStar‖ ^ 2 =
    dotProduct (x.ofLp - xStar.ofLp) ((1 - lamStar • Matrix.diagonal μ) *ᵥ (x.ofLp - xStar.ofLp))
  rw [hlhs, hquad x, hquad xStar, ← Finset.sum_sub_distrib, one_sub_smul_diagonal_eq_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcoord i]; ring
/-- **Global optimality of `kktX4` for `lamStar < 1 / μ 0`.** If `kktX4 μ c lamStar` satisfies the
quadratic constraint with `lamStar < 1 / μ 0`, then `kktX4 μ c lamStar` solves
`IsOptimalSpectral4 μ c κ`. -/
theorem isOptimalSpectral4_kktX4
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) {c : Fin 4 → ℝ} {κ lamStar : ℝ}
    (hlam : lamStar < 1 / μ 0)
    (hfeasStar :
      dotProduct (kktX4 μ c lamStar).ofLp (Matrix.diagonal μ *ᵥ (kktX4 μ c lamStar).ofLp) -
        2 * dotProduct c (kktX4 μ c lamStar).ofLp - κ = 0) :
    IsOptimalSpectral4 μ c κ (kktX4 μ c lamStar) := by
  have hPD := (posDef_one_sub_smul_diagonal_iff hSpec lamStar).mpr hlam
  rw [isOptimalSpectral4_iff]
  refine ⟨hfeasStar, fun x hx ↦ ?_⟩
  have hnn : 0 ≤ dotProduct (x.ofLp - (kktX4 μ c lamStar).ofLp)
      ((1 - lamStar • Matrix.diagonal μ) *ᵥ (x.ofLp - (kktX4 μ c lamStar).ofLp)) := by
    simpa using hPD.posSemidef.dotProduct_mulVec_nonneg (x.ofLp - (kktX4 μ c lamStar).ofLp)
  linarith [norm_sq_sub_norm_sq_kktX4 hSpec hlam hfeasStar hx]
/-- **Strict global uniqueness of `kktX4` for `lamStar < 1 / μ 0`.** Every feasible `x` distinct
from `kktX4 μ c lamStar` has strictly larger squared Euclidean norm. -/
theorem norm_sq_kktX4_lt_of_ne
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) {c : Fin 4 → ℝ} {κ lamStar : ℝ}
    (hlam : lamStar < 1 / μ 0)
    (hfeasStar :
      dotProduct (kktX4 μ c lamStar).ofLp (Matrix.diagonal μ *ᵥ (kktX4 μ c lamStar).ofLp) -
        2 * dotProduct c (kktX4 μ c lamStar).ofLp - κ = 0)
    {x : EuclideanSpace ℝ (Fin 4)}
    (hfeas : dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) - 2 * dotProduct c x.ofLp - κ = 0)
    (hne : x ≠ kktX4 μ c lamStar) :
    ‖kktX4 μ c lamStar‖ ^ 2 < ‖x‖ ^ 2 := by
  have hPD := (posDef_one_sub_smul_diagonal_iff hSpec lamStar).mpr hlam
  have hdiff_ne : x.ofLp - (kktX4 μ c lamStar).ofLp ≠ 0 := fun h0 ↦
    hne (PiLp.ext fun i ↦ sub_eq_zero.mp (congr_fun h0 i))
  have hpos : 0 < dotProduct (x.ofLp - (kktX4 μ c lamStar).ofLp)
      ((1 - lamStar • Matrix.diagonal μ) *ᵥ (x.ofLp - (kktX4 μ c lamStar).ofLp)) := by
    simpa using hPD.dotProduct_mulVec_pos hdiff_ne
  linarith [norm_sq_sub_norm_sq_kktX4 hSpec hlam hfeasStar hfeas]

/-! ### Secular function `g(λ)` analysis and unique global optimal solution `y*` -/

/-- Substituting `kktX4 μ c lam` into `xᵀ Λ x - 2 cᵀ x - κ` produces `secularG4Matrix μ c κ lam`. -/
theorem constraint_kktX4_eq_secularG4Matrix (μ c : Fin 4 → ℝ) (κ lam : ℝ) :
    dotProduct (kktX4 μ c lam).ofLp (Matrix.diagonal μ *ᵥ (kktX4 μ c lam).ofLp) -
        2 * dotProduct c (kktX4 μ c lam).ofLp - κ = secularG4Matrix μ c κ lam := by
  let A := 1 - lam • Matrix.diagonal μ
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
    dsimp [A]
    rw [one_sub_smul_diagonal_eq_diagonal, Matrix.inv_diagonal, Matrix.diagonal_transpose]
  rw [secularG4Matrix_def, ofLp_kktX4]
  change dotProduct (- (lam • (A⁻¹ *ᵥ c))) (Matrix.diagonal μ *ᵥ (- (lam • (A⁻¹ *ᵥ c)))) -
      2 * dotProduct c (- (lam • (A⁻¹ *ᵥ c))) - κ =
    lam ^ 2 * dotProduct c ((A⁻¹ * Matrix.diagonal μ * A⁻¹) *ᵥ c) +
      2 * lam * dotProduct c (A⁻¹ *ᵥ c) - κ
  have h1 : dotProduct (- (lam • (A⁻¹ *ᵥ c))) (Matrix.diagonal μ *ᵥ (- (lam • (A⁻¹ *ᵥ c)))) =
      lam ^ 2 * dotProduct c ((A⁻¹ * Matrix.diagonal μ * A⁻¹) *ᵥ c) := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_neg, neg_dotProduct, neg_neg,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    conv_rhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAinv_symm]
    ring
  have h2 : - (2 * dotProduct c (- (lam • (A⁻¹ *ᵥ c)))) = 2 * lam * dotProduct c (A⁻¹ *ᵥ c) := by
    rw [dotProduct_neg, dotProduct_smul, smul_eq_mul]; ring
  linarith
/-- **Unreduced scalar sum expansion of `secularG4Matrix`.** For `lam < 1 / μ 0` under
`IsPinvSpectralBasis4 B S μ`, `secularG4Matrix μ (spectralCoeff4 B S μ dm) κ lam` expands to the
`3`-term rational sum plus `2 * lam - κ`. -/
theorem secularG4Matrix_eq_sum_unreduced
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (dm : EuclideanSpace ℝ (Fin 4)) (κ : ℝ)
    {lam : ℝ} (hlam : lam < 1 / μ 0) :
    let c := spectralCoeff4 B S μ dm
    secularG4Matrix μ c κ lam =
      (∑ i : Fin 3,
        (lam ^ 2 * (μ i.castSucc * (c i.castSucc) ^ 2 / (1 - lam * μ i.castSucc) ^ 2) +
          2 * lam * ((c i.castSucc) ^ 2 / (1 - lam * μ i.castSucc)))) + 2 * lam - κ := by
  intro c
  have hinv := one_sub_smul_diagonal_inv_eq hSpec hlam
  have hμ3 : μ 3 = 0 := (isPinvSpectralBasis4_iff.mp hSpec).2.2.2.2.2.2.1
  have hc3 : c 3 = 1 := spectralCoeff4_three hSpec dm
  rw [secularG4Matrix_def, hinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  simp_rw [Fin.sum_univ_castSucc (n := 3)]
  have hlast1 : c (Fin.last 3) *
      ((1 - lam * μ (Fin.last 3))⁻¹ * μ (Fin.last 3) * (1 - lam * μ (Fin.last 3))⁻¹ *
        c (Fin.last 3)) = 0 := by
    change c 3 * ((1 - lam * μ 3)⁻¹ * μ 3 * (1 - lam * μ 3)⁻¹ * c 3) = 0; rw [hμ3]; ring
  have hlast2 : c (Fin.last 3) * ((1 - lam * μ (Fin.last 3))⁻¹ * c (Fin.last 3)) = 1 := by
    change c 3 * ((1 - lam * μ 3)⁻¹ * c 3) = 1; rw [hμ3, hc3]; norm_num
  rw [hlast1, hlast2, add_zero, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum, ← add_assoc,
    ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd_ne : 1 - lam * μ i.castSucc ≠ 0 := (one_sub_mul_mu_pos_of_lt hSpec hlam i.castSucc).ne'
  field_simp [hd_ne]
/-- **Equivalence of matrix and reduced rational forms of `g(λ)`.** For `lam < 1 / μ 0` under
`IsPinvSpectralBasis4 B S μ`, `secularG4Matrix` coincides with `secularG4`. -/
theorem secularG4Matrix_eq_secularG4
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (dm : EuclideanSpace ℝ (Fin 4)) (κ : ℝ)
    {lam : ℝ} (hlam : lam < 1 / μ 0) :
    secularG4Matrix μ (spectralCoeff4 B S μ dm) κ lam =
      secularG4 μ (spectralCoeff4 B S μ dm) κ lam := by
  let c := spectralCoeff4 B S μ dm
  rw [secularG4Matrix_eq_sum_unreduced hSpec dm κ hlam, secularG4_def, secularH4_def]
  have hterm : (∑ i : Fin 3,
      (lam ^ 2 * (μ i.castSucc * (c i.castSucc) ^ 2 / (1 - lam * μ i.castSucc) ^ 2) +
        2 * lam * ((c i.castSucc) ^ 2 / (1 - lam * μ i.castSucc)))) =
      (∑ i : Fin 3, (c i.castSucc) ^ 2 / (μ i.castSucc * (1 - lam * μ i.castSucc) ^ 2)) -
        ∑ i : Fin 3, (c i.castSucc) ^ 2 / μ i.castSucc := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hμi : 0 < μ i.castSucc := (mu_bounds_of_isPinvSpectralBasis4 hSpec).2.1 i
    have hd_ne : 1 - lam * μ i.castSucc ≠ 0 := (one_sub_mul_mu_pos_of_lt hSpec hlam i.castSucc).ne'
    field_simp [hμi.ne', hd_ne]; ring
  change (∑ i : Fin 3,
      (lam ^ 2 * (μ i.castSucc * (c i.castSucc) ^ 2 / (1 - lam * μ i.castSucc) ^ 2) +
        2 * lam * ((c i.castSucc) ^ 2 / (1 - lam * μ i.castSucc)))) + 2 * lam - κ =
    (∑ i : Fin 3, (c i.castSucc) ^ 2 / (μ i.castSucc * (1 - lam * μ i.castSucc) ^ 2)) +
      2 * lam - (κ + ∑ i : Fin 3, (c i.castSucc) ^ 2 / μ i.castSucc)
  rw [hterm]; ring
/-- Evaluating `secularG4 μ c κ` at `lam = 0` yields `- κ`. -/
@[simp] theorem secularG4_zero (μ c : Fin 4 → ℝ) (κ : ℝ) :
    secularG4 μ c κ 0 = - κ := by
  rw [secularG4_def, secularH4_def]; simp only [zero_mul, sub_zero, one_pow, mul_one]; ring
/-- **Strict monotonicity of `secularG4` on `(-∞, 1 / μ 0)`.** Under `IsPinvSpectralBasis4 B S μ`,
`secularG4 μ c κ` is strictly increasing on `Set.Iio (1 / μ 0)`. -/
theorem strictMonoOn_secularG4
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (c : Fin 4 → ℝ) (κ : ℝ) :
    StrictMonoOn (secularG4 μ c κ) (Set.Iio (1 / μ 0)) := by
  intro a ha b hb hab
  rw [Set.mem_Iio] at ha hb
  rw [secularG4_def, secularG4_def]
  have hsum_le : (∑ i : Fin 3, (c i.castSucc) ^ 2 / (μ i.castSucc * (1 - a * μ i.castSucc) ^ 2)) ≤
      ∑ i : Fin 3, (c i.castSucc) ^ 2 / (μ i.castSucc * (1 - b * μ i.castSucc) ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hμi : 0 < μ i.castSucc := (mu_bounds_of_isPinvSpectralBasis4 hSpec).2.1 i
    have hda : 0 < 1 - a * μ i.castSucc := one_sub_mul_mu_pos_of_lt hSpec ha i.castSucc
    have hdb : 0 < 1 - b * μ i.castSucc := one_sub_mul_mu_pos_of_lt hSpec hb i.castSucc
    have hd_lt : 1 - b * μ i.castSucc < 1 - a * μ i.castSucc := by
      nlinarith [mul_lt_mul_of_pos_right hab hμi]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hμi (sq_pos_of_pos hdb))
      (mul_le_mul_of_nonneg_left (by nlinarith) hμi.le)
  linarith
private lemma continuousOn_secularG4
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) (c : Fin 4 → ℝ) (κ : ℝ) :
    ContinuousOn (secularG4 μ c κ) (Set.Iio (1 / μ 0)) := by
  have hterm (i : Fin 3) :
      ContinuousOn (fun lam ↦ (c i.castSucc) ^ 2 / (μ i.castSucc * (1 - lam * μ i.castSucc) ^ 2))
        (Set.Iio (1 / μ 0)) := by
    refine continuousOn_const.div
      (continuousOn_const.mul
        ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).pow 2))
      fun lam hlam ↦ (mul_pos ((mu_bounds_of_isPinvSpectralBasis4 hSpec).2.1 i)
        (sq_pos_of_pos (one_sub_mul_mu_pos_of_lt hSpec hlam i.castSucc))).ne'
  have hfun : secularG4 μ c κ =
      fun lam ↦ ((c (0 : Fin 3).castSucc) ^ 2 /
            (μ (0 : Fin 3).castSucc * (1 - lam * μ (0 : Fin 3).castSucc) ^ 2) +
          (c (1 : Fin 3).castSucc) ^ 2 /
            (μ (1 : Fin 3).castSucc * (1 - lam * μ (1 : Fin 3).castSucc) ^ 2) +
          (c (2 : Fin 3).castSucc) ^ 2 /
            (μ (2 : Fin 3).castSucc * (1 - lam * μ (2 : Fin 3).castSucc) ^ 2)) +
        2 * lam - secularH4 μ c κ := by
    ext lam; rw [secularG4_def, Fin.sum_univ_three]
  rw [hfun]
  exact ((((hterm 0).add (hterm 1)).add (hterm 2)).add
    (continuousOn_const.mul continuousOn_id)).sub continuousOn_const
private lemma exists_secularG4_pos_in_Ioo
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) {c : Fin 4 → ℝ} (hc0 : c 0 ≠ 0) (κ : ℝ) :
    ∃ b ∈ Set.Ioo (0 : ℝ) (1 / μ 0), 0 < secularG4 μ c κ b := by
  have hμ0 : 0 < μ 0 := (mu_bounds_of_isPinvSpectralBasis4 hSpec).1
  let M : ℝ := max 1 (|secularH4 μ c κ| + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_gt : secularH4 μ c κ < M := by
    linarith [le_abs_self (secularH4 μ c κ), le_max_right 1 (|secularH4 μ c κ| + 1)]
  have hrad_pos : 0 < √(μ 0 * M) := Real.sqrt_pos.mpr (mul_pos hμ0 hM_pos)
  let δ : ℝ := min (1 / 2) (|c 0| / (2 * √(μ 0 * M)))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (div_pos (abs_pos.mpr hc0) (mul_pos two_pos hrad_pos))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  let b : ℝ := (1 - δ) / μ 0
  have hb_pos : 0 < b := div_pos (by linarith) hμ0
  have hb_lt : b < 1 / μ 0 := div_lt_div_of_pos_right (by linarith) hμ0
  have h1mb : 1 - b * μ 0 = δ := by dsimp [b]; rw [div_mul_cancel₀ _ hμ0.ne']; ring
  have hterm0 : M ≤ (c 0) ^ 2 / (μ 0 * (1 - b * μ 0) ^ 2) := by
    rw [h1mb]
    have hmul : δ * (2 * √(μ 0 * M)) ≤ |c 0| :=
      (le_div_iff₀ (mul_pos two_pos hrad_pos)).mp (min_le_right _ _)
    have hsq1 : (δ * (2 * √(μ 0 * M))) ^ 2 ≤ |c 0| ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hδ_pos.le (mul_pos two_pos hrad_pos).le) hmul 2
    have hsq_lhs : (δ * (2 * √(μ 0 * M))) ^ 2 = 4 * M * (μ 0 * δ ^ 2) := by
      calc (δ * (2 * √(μ 0 * M))) ^ 2 = 4 * δ ^ 2 * (√(μ 0 * M)) ^ 2 := by ring
        _ = 4 * δ ^ 2 * (μ 0 * M) := by rw [Real.sq_sqrt (mul_pos hμ0 hM_pos).le]
        _ = 4 * M * (μ 0 * δ ^ 2) := by ring
    rw [hsq_lhs, sq_abs] at hsq1
    have hden_pos : 0 < μ 0 * δ ^ 2 := mul_pos hμ0 (sq_pos_of_pos hδ_pos)
    exact (le_div_iff₀ hden_pos).mpr
      (le_trans (mul_le_mul_of_nonneg_right (by linarith) hden_pos.le) hsq1)
  refine ⟨b, ⟨hb_pos, hb_lt⟩, ?_⟩
  rw [secularG4_def]
  have hsum_ge :
      (c 0) ^ 2 / (μ 0 * (1 - b * μ 0) ^ 2) ≤
        ∑ i : Fin 3, (c i.castSucc) ^ 2 / (μ i.castSucc * (1 - b * μ i.castSucc) ^ 2) := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ (c i.castSucc) ^ 2 / (μ i.castSucc * (1 - b * μ i.castSucc) ^ 2) := fun i _ ↦
      div_nonneg (sq_nonneg _) (mul_pos ((mu_bounds_of_isPinvSpectralBasis4 hSpec).2.1 i)
        (sq_pos_of_pos (one_sub_mul_mu_pos_of_lt hSpec hb_lt i.castSucc))).le
    simpa using Finset.single_le_sum hnonneg (Finset.mem_univ (0 : Fin 3))
  linarith

/-- **Root trichotomy (`κ = 0` case).** When `κ = 0`, `lam = 0` is a root of `secularG4 μ c κ` and
`optimalY4 S μ c dm 0 = dm`. -/
theorem secularG4_root_eq_zero_of_kappa_eq_zero
    (S : Matrix (Fin 4) (Fin 4) ℝ) (μ c : Fin 4 → ℝ)
    (dm : EuclideanSpace ℝ (Fin 4)) {κ : ℝ} (hκ : κ = 0) :
    secularG4 μ c κ 0 = 0 ∧ optimalY4 S μ c dm 0 = dm := by
  refine ⟨by rw [secularG4_zero, hκ, neg_zero], ?_⟩
  ext i; simp [ofLp_optimalY4]
/-- **Root trichotomy (`κ > 0` case).** Under `IsPinvSpectralBasis4 B S μ`, `c 0 ≠ 0`, and
`0 < κ`, `secularG4 μ c κ` has a unique root in `Set.Ioo 0 (1 / μ 0)`. -/
theorem existsUnique_root_secularG4_Ioo_pos
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) {c : Fin 4 → ℝ} (hc0 : c 0 ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃! lam, lam ∈ Set.Ioo 0 (1 / μ 0) ∧ secularG4 μ c κ lam = 0 := by
  obtain ⟨b, ⟨hb0, hb_lt⟩, hgb⟩ := exists_secularG4_pos_in_Ioo hSpec hc0 κ
  have hcont : ContinuousOn (secularG4 μ c κ) (Set.Icc 0 b) :=
    (continuousOn_secularG4 hSpec c κ).mono fun x hx ↦ lt_of_le_of_lt hx.2 hb_lt
  have hg0 : secularG4 μ c κ 0 < 0 := by rw [secularG4_zero]; linarith
  obtain ⟨lam, hlam_Icc, hglam⟩ := intermediate_value_Icc hb0.le hcont ⟨hg0.le, hgb.le⟩
  have hlam_pos : 0 < lam :=
    lt_of_le_of_ne hlam_Icc.1 (fun h0 ↦ by rw [← h0] at hglam; linarith)
  have hlam_lt_b : lam < b :=
    lt_of_le_of_ne hlam_Icc.2 (fun hb_eq ↦ by rw [hb_eq] at hglam; linarith)
  have hlam_Ioo : lam ∈ Set.Ioo 0 (1 / μ 0) := ⟨hlam_pos, lt_trans hlam_lt_b hb_lt⟩
  refine ⟨lam, ⟨hlam_Ioo, hglam⟩, fun y ⟨hy_Ioo, hgy⟩ ↦ ?_⟩
  exact (strictMonoOn_secularG4 hSpec c κ).injOn hy_Ioo.2 hlam_Ioo.2 (hgy.trans hglam.symm)
/-- **Sign bound at `(1 / 2) * κ` when `κ < 0`.** Under `IsPinvSpectralBasis4 B S μ`, `c 0 ≠ 0`,
and `κ < 0`, `secularG4 μ c κ ((1 / 2) * κ) < 0`. -/
theorem secularG4_half_kappa_neg
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) {c : Fin 4 → ℝ} (hc0 : c 0 ≠ 0) {κ : ℝ} (hκ : κ < 0) :
    secularG4 μ c κ ((1 / 2 : ℝ) * κ) < 0 := by
  let a : ℝ := (1 / 2 : ℝ) * κ
  have ha_neg : a < 0 := by dsimp [a]; linarith
  have hrewrite : secularG4 μ c κ a =
      ∑ i : Fin 3, ((c i.castSucc) ^ 2 / (μ i.castSucc * (1 - a * μ i.castSucc) ^ 2) -
        (c i.castSucc) ^ 2 / μ i.castSucc) := by
    rw [secularG4_def, secularH4_def, Finset.sum_sub_distrib]; dsimp [a]; ring
  rw [hrewrite, Fin.sum_univ_three]
  have hterm_nonpos (i : Fin 3) :
      (c i.castSucc) ^ 2 / (μ i.castSucc * (1 - a * μ i.castSucc) ^ 2) -
        (c i.castSucc) ^ 2 / μ i.castSucc ≤ 0 := by
    have hμi : 0 < μ i.castSucc := (mu_bounds_of_isPinvSpectralBasis4 hSpec).2.1 i
    have hgt1 : 1 < 1 - a * μ i.castSucc := by linarith [mul_neg_of_neg_of_pos ha_neg hμi]
    have hden_ge : μ i.castSucc ≤ μ i.castSucc * (1 - a * μ i.castSucc) ^ 2 :=
      le_mul_of_one_le_right hμi.le (by nlinarith)
    linarith [div_le_div_of_nonneg_left (sq_nonneg (c i.castSucc)) hμi hden_ge]
  have hterm0_neg :
      (c (0 : Fin 3).castSucc) ^ 2 /
          (μ (0 : Fin 3).castSucc * (1 - a * μ (0 : Fin 3).castSucc) ^ 2) -
        (c (0 : Fin 3).castSucc) ^ 2 / μ (0 : Fin 3).castSucc < 0 := by
    change (c 0) ^ 2 / (μ 0 * (1 - a * μ 0) ^ 2) - (c 0) ^ 2 / μ 0 < 0
    have hμ0 : 0 < μ 0 := (mu_bounds_of_isPinvSpectralBasis4 hSpec).1
    have hgt1 : 1 < 1 - a * μ 0 := by linarith [mul_neg_of_neg_of_pos ha_neg hμ0]
    have hden_lt : μ 0 < μ 0 * (1 - a * μ 0) ^ 2 := lt_mul_of_one_lt_right hμ0 (by nlinarith)
    linarith [div_lt_div_of_pos_left (sq_pos_of_ne_zero hc0) hμ0 hden_lt]
  linarith [hterm0_neg, hterm_nonpos 1, hterm_nonpos 2]
/-- **Root trichotomy (`κ < 0` case).** Under `IsPinvSpectralBasis4 B S μ`, `c 0 ≠ 0`, and `κ < 0`,
`secularG4 μ c κ` has a unique root in `Set.Ioo ((1 / 2) * κ) 0`. -/
theorem existsUnique_root_secularG4_Ioo_neg
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) {c : Fin 4 → ℝ} (hc0 : c 0 ≠ 0) {κ : ℝ} (hκ : κ < 0) :
    ∃! lam, lam ∈ Set.Ioo ((1 / 2 : ℝ) * κ) 0 ∧ secularG4 μ c κ lam = 0 := by
  have hpos_inv : 0 < 1 / μ 0 := one_div_pos.mpr (mu_bounds_of_isPinvSpectralBasis4 hSpec).1
  let a : ℝ := (1 / 2 : ℝ) * κ
  have ha_neg : a < 0 := by dsimp [a]; linarith
  have hga : secularG4 μ c κ a < 0 := secularG4_half_kappa_neg hSpec hc0 hκ
  have hg0 : 0 < secularG4 μ c κ 0 := by rw [secularG4_zero]; linarith
  have hcont : ContinuousOn (secularG4 μ c κ) (Set.Icc a 0) :=
    (continuousOn_secularG4 hSpec c κ).mono fun x hx ↦ lt_of_le_of_lt hx.2 hpos_inv
  obtain ⟨lam, hlam_Icc, hglam⟩ := intermediate_value_Icc ha_neg.le hcont ⟨hga.le, hg0.le⟩
  have hlam_gt_a : a < lam :=
    lt_of_le_of_ne hlam_Icc.1 (fun ha_eq ↦ by rw [← ha_eq] at hglam; linarith)
  have hlam_lt_0 : lam < 0 :=
    lt_of_le_of_ne hlam_Icc.2 (fun h0_eq ↦ by rw [h0_eq] at hglam; linarith)
  have hlam_Ioo : lam ∈ Set.Ioo a 0 := ⟨hlam_gt_a, hlam_lt_0⟩
  refine ⟨lam, ⟨hlam_Ioo, hglam⟩, fun y ⟨hy_Ioo, hgy⟩ ↦ ?_⟩
  exact (strictMonoOn_secularG4 hSpec c κ).injOn
    (lt_trans hy_Ioo.2 hpos_inv) (lt_trans hlam_Ioo.2 hpos_inv) (hgy.trans hglam.symm)
/-- **Unique secular root on `(-∞, 1 / μ 0)`.** Under `IsPinvSpectralBasis4 B S μ` and `c 0 ≠ 0`,
`secularG4 μ c κ` admits a unique root `lam < 1 / μ 0` for every `κ : ℝ`. -/
theorem existsUnique_root_secularG4
    {B S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 B S μ) {c : Fin 4 → ℝ} (hc0 : c 0 ≠ 0) (κ : ℝ) :
    ∃! lam, lam < 1 / μ 0 ∧ secularG4 μ c κ lam = 0 := by
  have hpos_inv : 0 < 1 / μ 0 := one_div_pos.mpr (mu_bounds_of_isPinvSpectralBasis4 hSpec).1
  have hinj := (strictMonoOn_secularG4 hSpec c κ).injOn
  rcases lt_trichotomy κ 0 with hκ_neg | rfl | hκ_pos
  · obtain ⟨lam, ⟨hlam_Ioo, hglam⟩, _⟩ := existsUnique_root_secularG4_Ioo_neg hSpec hc0 hκ_neg
    have hlt : lam < 1 / μ 0 := lt_trans hlam_Ioo.2 hpos_inv
    exact ⟨lam, ⟨hlt, hglam⟩, fun y ⟨hy_lt, hgy⟩ ↦ hinj hy_lt hlt (hgy.trans hglam.symm)⟩
  · exact ⟨0, ⟨hpos_inv, by simp⟩, fun y ⟨hy_lt, hgy⟩ ↦ hinj hy_lt hpos_inv (by simpa using hgy)⟩
  · obtain ⟨lam, ⟨hlam_Ioo, hglam⟩, _⟩ := existsUnique_root_secularG4_Ioo_pos hSpec hc0 hκ_pos
    exact ⟨lam, ⟨hlam_Ioo.2, hglam⟩,
      fun y ⟨hy_lt, hgy⟩ ↦ hinj hy_lt hlam_Ioo.2 (hgy.trans hglam.symm)⟩
/-- Relation `optimalY4 S μ c dm lam = WithLp.toLp 2 (S *ᵥ (kktX4 μ c lam).ofLp) + dm` connecting
the closed-form optimal range vector to `kktX4`. -/
theorem optimalY4_eq_spectral_add_kktX4
    (S : Matrix (Fin 4) (Fin 4) ℝ) (μ c : Fin 4 → ℝ)
    (dm : EuclideanSpace ℝ (Fin 4)) (lam : ℝ) :
    optimalY4 S μ c dm lam = WithLp.toLp 2 (S *ᵥ (kktX4 μ c lam).ofLp) + dm := by
  ext i; rw [ofLp_optimalY4]
  have hmul : S *ᵥ (kktX4 μ c lam).ofLp =
      - (lam • (S *ᵥ ((1 - lam • Matrix.diagonal μ)⁻¹ *ᵥ c))) := by
    rw [ofLp_kktX4, Matrix.mulVec_neg, Matrix.mulVec_smul]
  simpa using congr_fun (congrArg (· + dm.ofLp) hmul.symm) i

/-- **Global optimality and strict uniqueness of `optimalY4` (`n = 4`).** For four affinely
spanning origin-centered satellites in `ℝ³` and an ordered orthogonal spectral basis `(S, μ)` of
`(gramMatrix p).pinv`, if `lamStar < 1 / μ 0` satisfies
`secularG4 μ (spectralCoeff4 (gramMatrix p) S μ dm) (kappa 4 (gramMatrix p) dm) lamStar = 0`,
then `yStar = optimalY4 S μ (spectralCoeff4 (gramMatrix p) S μ dm) dm lamStar` is the unique global
optimal solution of `IsOptimalGPS (distMatrix p) 3 dm`. -/
theorem isOptimalGPS_optimalY4_of_secularG4_eq_zero
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 (gramMatrix p) S μ)
    (dm : EuclideanSpace ℝ (Fin 4)) {lamStar : ℝ}
    (hlam : lamStar < 1 / μ 0)
    (hroot :
      secularG4 μ (spectralCoeff4 (gramMatrix p) S μ dm) (kappa 4 (gramMatrix p) dm) lamStar = 0) :
    let yStar := optimalY4 S μ (spectralCoeff4 (gramMatrix p) S μ dm) dm lamStar
    IsOptimalGPS (distMatrix p) 3 dm yStar ∧
      ∀ y : EuclideanSpace ℝ (Fin 4),
        IsSelfConsistent (distMatrix p) 3 y → y ≠ yStar →
          gpsObjective dm yStar < gpsObjective dm y := by
  intro yStar
  let B := gramMatrix p; let c := spectralCoeff4 B S μ dm
  let κ := kappa 4 B dm; let xStar := kktX4 μ c lamStar
  rcases isPinvSpectralBasis4_iff.mp hSpec with ⟨hSTS, hSST, _⟩
  have hfeasStar : dotProduct xStar.ofLp (Matrix.diagonal μ *ᵥ xStar.ofLp) -
      2 * dotProduct c xStar.ofLp - κ = 0 := by
    rw [constraint_kktX4_eq_secularG4Matrix, secularG4Matrix_eq_secularG4 hSpec dm κ hlam]
    exact hroot
  have hyStar_eq : yStar = WithLp.toLp 2 (S *ᵥ xStar.ofLp) + dm :=
    optimalY4_eq_spectral_add_kktX4 S μ c dm lamStar
  have hopt : IsOptimalGPS (distMatrix p) 3 dm yStar := by
    rw [hyStar_eq, ← isOptimalSpectral4_iff_isOptimalGPS hp hSpec dm xStar]
    exact isOptimalSpectral4_kktX4 hSpec hlam hfeasStar
  refine ⟨hopt, fun y hy hne ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Sᵀ *ᵥ (y - dm).ofLp)
  have hy_eq : WithLp.toLp 2 (S *ᵥ x.ofLp) + dm = y := toLp_mulVec_transpose_sub_add hSST y dm
  have hx_ne : x ≠ xStar := fun hxx ↦ hne (by rw [← hy_eq, hxx, hyStar_eq])
  have hx_feas : dotProduct x.ofLp (Matrix.diagonal μ *ᵥ x.ofLp) -
      2 * dotProduct c x.ofLp - κ = 0 := by
    have hk0 : kappa 4 B y = 0 := (isSelfConsistent_four_iff_kappa_eq_zero hp y).mp hy
    have hk := kappa_four_spectral_add hSpec dm x; rw [hy_eq, hk0] at hk; linarith
  have hlt_x : ‖xStar‖ ^ 2 < ‖x‖ ^ 2 := norm_sq_kktX4_lt_of_ne hSpec hlam hfeasStar hx_feas hx_ne
  have hobj_star : gpsObjective dm yStar = ‖xStar‖ ^ 2 := by
    rw [gpsObjective_def, hyStar_eq, add_sub_cancel_right,
      norm_sq_toLp_mulVec_of_orthogonal hSTS, WithLp.toLp_ofLp]
  have hobj_y : gpsObjective dm y = ‖x‖ ^ 2 := by
    rw [gpsObjective_def, ← hy_eq, add_sub_cancel_right,
      norm_sq_toLp_mulVec_of_orthogonal hSTS, WithLp.toLp_ofLp]
  rwa [hobj_star, hobj_y]
/-- **Existence and unique global optimality in the non-pathological four-satellite regime.** Under
`IsCenteredSpanningConfig p`, `IsPinvSpectralBasis4 (gramMatrix p) S μ`, and
`spectralCoeff4 (gramMatrix p) S μ dm 0 ≠ 0`, there exists a unique `lamStar < 1 / μ 0` solving the
secular equation, and `optimalY4 S μ (spectralCoeff4 (gramMatrix p) S μ dm) dm lamStar` is the
unique global optimal solution of `IsOptimalGPS (distMatrix p) 3 dm`. -/
theorem exists_unique_optimalY4_of_spectralCoeff4_zero_ne_zero
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : IsCenteredSpanningConfig p)
    {S : Matrix (Fin 4) (Fin 4) ℝ} {μ : Fin 4 → ℝ}
    (hSpec : IsPinvSpectralBasis4 (gramMatrix p) S μ) {dm : EuclideanSpace ℝ (Fin 4)}
    (hc0 : spectralCoeff4 (gramMatrix p) S μ dm 0 ≠ 0) :
    ∃ lamStar : ℝ,
      (lamStar < 1 / μ 0 ∧ secularG4 μ (spectralCoeff4 (gramMatrix p) S μ dm)
        (kappa 4 (gramMatrix p) dm) lamStar = 0) ∧
      (∀ lam : ℝ, lam < 1 / μ 0 → secularG4 μ (spectralCoeff4 (gramMatrix p) S μ dm)
        (kappa 4 (gramMatrix p) dm) lam = 0 → lam = lamStar) ∧
      IsOptimalGPS (distMatrix p) 3 dm
        (optimalY4 S μ (spectralCoeff4 (gramMatrix p) S μ dm) dm lamStar) ∧
      ∀ y : EuclideanSpace ℝ (Fin 4), IsSelfConsistent (distMatrix p) 3 y →
        y ≠ optimalY4 S μ (spectralCoeff4 (gramMatrix p) S μ dm) dm lamStar →
        gpsObjective dm (optimalY4 S μ (spectralCoeff4 (gramMatrix p) S μ dm) dm lamStar) <
          gpsObjective dm y := by
  obtain ⟨lamStar, ⟨hlam, hroot⟩, huniq⟩ :=
    existsUnique_root_secularG4 hSpec hc0 (kappa 4 (gramMatrix p) dm)
  obtain ⟨hopt, hstrict⟩ := isOptimalGPS_optimalY4_of_secularG4_eq_zero hp hSpec dm hlam hroot
  exact ⟨lamStar, ⟨hlam, hroot⟩, fun lam hl hr ↦ huniq lam ⟨hl, hr⟩, hopt, hstrict⟩

/-- **Joint intended-domain non-vacuity witness (`n = 4, r = 3`).** Explicitly constructs an
origin-centered affinely spanning tetrahedral configuration `p : Fin 4 → EuclideanSpace ℝ (Fin 3)`,
an ordered orthogonal spectral basis `(S, μ)` of `(gramMatrix p).pinv`, and a pseudorange vector
`dm` satisfying `spectralCoeff4 (gramMatrix p) S μ dm 0 ≠ 0`. -/
theorem exists_nondegenerate_four_satellite_config :
    ∃ (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 4) (Fin 4) ℝ)
      (μ : Fin 4 → ℝ) (dm : EuclideanSpace ℝ (Fin 4)),
      IsCenteredSpanningConfig p ∧
        IsPinvSpectralBasis4 (gramMatrix p) S μ ∧
        spectralCoeff4 (gramMatrix p) S μ dm 0 ≠ 0 := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ WithLp.toLp 2 (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] i)
  have hsum : (configMatrix p)ᵀ *ᵥ onesVec 4 = 0 := by
    ext j; fin_cases j <;> simp [p, configMatrix_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
        (Set.range_nonempty p),
      vectorSpan_range_eq_span_range_vsub_right ℝ p 0, eq_top_iff]
    intro v _
    have hv : v =
        ((v.ofLp 0 - v.ofLp 1 - v.ofLp 2) / 4) • (p 1 -ᵥ p 0) +
          ((- v.ofLp 0 + v.ofLp 1 - v.ofLp 2) / 4) • (p 2 -ᵥ p 0) +
          ((- v.ofLp 0 - v.ofLp 1 + v.ofLp 2) / 4) • (p 3 -ᵥ p 0) := by
      ext j; fin_cases j <;> simp [p] <;> ring
    rw [hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hp : IsCenteredSpanningConfig p := isCenteredSpanningConfig_iff.mpr ⟨hspan, hsum⟩
  obtain ⟨S, μ, hSpec⟩ := exists_isPinvSpectralBasis4 hp
  let dm : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Matrix.diag (gramMatrix p) + fun k ↦ S k 0)
  have hSTS : Sᵀ * S = 1 := (isPinvSpectralBasis4_iff.mp hSpec).1
  have hdot : dotProduct (fun k ↦ S k 0) (dm.ofLp - Matrix.diag (gramMatrix p)) = 1 := by
    have h00 := congr_fun (congr_fun hSTS 0) 0
    simpa [dm, dotProduct, Matrix.mul_apply] using h00
  refine ⟨p, S, μ, dm, hp, hSpec, (spectralCoeff4_zero_ne_zero_iff hSpec dm).mpr ?_⟩
  rw [hdot]; exact one_ne_zero

end Papers.arxiv_2507_04358
