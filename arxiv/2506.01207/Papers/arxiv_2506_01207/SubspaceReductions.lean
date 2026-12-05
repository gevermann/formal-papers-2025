module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina-Beatrice Haas, Yuji Nakatsukasa,
   "Sharp error bounds for approximate eigenvalues and singular values from subspace methods",
   arXiv:2506.01207 (v2), https://arxiv.org/abs/2506.01207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Subspace Reductions and Block Perturbation Structures

Unitary block similarity and equivalence reductions underlying subspace eigenvalue and singular
value extraction over `RCLike` scalar fields (`ℝ` and `ℂ`), formalizing the Rayleigh–Ritz, Lanczos,
two-sided Petrov–Galerkin, and Halko–Martinsson–Tropp (HMT) perturbation matrices and residual norm
identities from `main.tex` (`arXiv:2506.01207v2`):

1. **Unitary block similarity and equivalence**: orthonormal complement existence
   (`Papers.«arxiv-2506.01207».exists_orthonormalComplCols`), two-sided unitarity, cardinality,
   `2 × 2` block congruence, and `spectrum ℝ`, `eigenvalues₀`, and `singularValues` invariance.
2. **Rayleigh–Ritz perturbation**: spectral diagonalization of `Q₁ᴴ * A * Q₁`,
   `Papers.«arxiv-2506.01207».ritzVectors`, `fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ E A₂`
   isospectrality, residual norm `‖WithLp.toLp 2 (E.col i)‖ = ‖A x̂ᵢ - θᵢ x̂ᵢ‖`, and Rayleigh
   quotient identity.
3. **Lanczos perturbation**: symmetry and tridiagonality of `T_k`, first-row concentration
   `E (Sum.inl ()) i = t_next * U ⟨k - 1, _⟩ i` with zero tail rows, residual norm, and breakdown.
4. **Petrov–Galerkin and HMT SVD**: two-sided Petrov–Galerkin equivalence (`k₂ = k ⊕ d`) with
   vanishing leading `d` rows of `E`, singular value invariance, and left/right residual norms, plus
   one-sided HMT (`E = 0`).
5. **Non-vacuity witnesses (`Fin 2`, `Fin 4`, `Fin 5`)**: concrete matrix witnesses over any
   `[RCLike 𝕜]`.

## Main declarations

- `Papers.«arxiv-2506.01207».exists_orthonormalComplCols`,
  `Papers.«arxiv-2506.01207».conjTranspose_fromCols_mul_self_eq_one`,
  `Papers.«arxiv-2506.01207».fromCols_mul_conjTranspose_self_eq_one`,
  `Papers.«arxiv-2506.01207».add_mul_conjTranspose_eq_one_of_card_eq`,
  `Papers.«arxiv-2506.01207».card_sum_eq_of_orthonormal_partition`,
  `Papers.«arxiv-2506.01207».conjTranspose_fromCols_mul_mul_fromCols`,
  `Papers.«arxiv-2506.01207».spectrum_real_conjTranspose_fromCols_mul_mul`,
  `Papers.«arxiv-2506.01207».eigenvalues₀_conjTranspose_fromCols_mul_mul`,
  `Papers.«arxiv-2506.01207».singularValues_conjTranspose_fromCols_mul_mul_fromCols`.
- `Papers.«arxiv-2506.01207».conjTranspose_mul_mul_eq_eigenvectorUnitary`,
  `Papers.«arxiv-2506.01207».ritzVectors`, `Papers.«arxiv-2506.01207».ritzVectors_def`,
  `Papers.«arxiv-2506.01207».ritzVectors_apply`, `Papers.«arxiv-2506.01207».ritzVectors_one_right`,
  `Papers.«arxiv-2506.01207».ritzVectors_col`,
  `Papers.«arxiv-2506.01207».conjTranspose_ritzVectors_mul_self`,
  `Papers.«arxiv-2506.01207».ritzVectors_mul_conjTranspose_self`,
  `Papers.«arxiv-2506.01207».rayleighRitz_block_perturbation`,
  `Papers.«arxiv-2506.01207».isHermitian_rayleighRitz_fromBlocks`,
  `Papers.«arxiv-2506.01207».spectrum_real_rayleighRitz_fromBlocks`,
  `Papers.«arxiv-2506.01207».eigenvalues₀_rayleighRitz_fromBlocks`,
  `Papers.«arxiv-2506.01207».norm_rayleighRitz_residual_col`,
  `Papers.«arxiv-2506.01207».inner_ritzVectors_col_toEuclideanLin`,
  `Papers.«arxiv-2506.01207».re_inner_ritzVectors_col_toEuclideanLin`,
  `Papers.«arxiv-2506.01207».rayleighRitz_subset_block_perturbation`.
- `Papers.«arxiv-2506.01207».isHermitian_of_isArnoldiDecomp`,
  `Papers.«arxiv-2506.01207».tridiagonal_of_isArnoldiDecomp`,
  `Papers.«arxiv-2506.01207».conjTranspose_fromCols_qNext_mul_self_of_isArnoldiDecomp`,
  `Papers.«arxiv-2506.01207».lanczos_residual_inl`,
  `Papers.«arxiv-2506.01207».lanczos_residual_inr`,
  `Papers.«arxiv-2506.01207».norm_lanczos_residual_col`,
  `Papers.«arxiv-2506.01207».lanczos_block_perturbation`,
  `Papers.«arxiv-2506.01207».lanczos_residual_eq_zero_of_breakdown`.
- `Papers.«arxiv-2506.01207».petrovGalerkin_left_orthonormal_partition`,
  `Papers.«arxiv-2506.01207».petrovGalerkin_right_orthonormal_partition`,
  `Papers.«arxiv-2506.01207».petrovGalerkin_block_perturbation`,
  `Papers.«arxiv-2506.01207».petrovGalerkin_residual_inl_eq_zero`,
  `Papers.«arxiv-2506.01207».petrovGalerkin_residual_eq_zero_of_isEmpty`,
  `Papers.«arxiv-2506.01207».singularValues_petrovGalerkin_fromBlocks`,
  `Papers.«arxiv-2506.01207».norm_petrovGalerkin_left_residual_col`,
  `Papers.«arxiv-2506.01207».norm_petrovGalerkin_right_residual_col`,
  `Papers.«arxiv-2506.01207».hmt_block_perturbation`,
  `Papers.«arxiv-2506.01207».singularValues_hmt_fromBlocks`,
  `Papers.«arxiv-2506.01207».hmt_left_residual_eq_zero`,
  `Papers.«arxiv-2506.01207».norm_hmt_right_residual_col`,
  `Papers.«arxiv-2506.01207».exists_rayleighRitz_pos_residual_fin_two`,
  `Papers.«arxiv-2506.01207».exists_lanczos_pos_residual_fin_two`,
  `Papers.«arxiv-2506.01207».exists_hmt_zero_left_nonzero_right_fin_two`,
  `Papers.«arxiv-2506.01207».exists_lanczos_pos_residuals_fin_four`,
  `Papers.«arxiv-2506.01207».exists_petrovGalerkin_pos_residuals_fin_four_five`.

## Source correspondence

`main.tex` (`arXiv:2506.01207v2`):
- Section 1, Eq. (1):
  `Papers.«arxiv-2506.01207».conjTranspose_fromCols_mul_self_eq_one` through
  `Papers.«arxiv-2506.01207».eigenvalues₀_conjTranspose_fromCols_mul_mul`,
  `Papers.«arxiv-2506.01207».ritzVectors` through
  `Papers.«arxiv-2506.01207».re_inner_ritzVectors_col_toEuclideanLin`, and
  `Papers.«arxiv-2506.01207».exists_rayleighRitz_pos_residual_fin_two`.
- Section 1, Eq. (2):
  `Papers.«arxiv-2506.01207».singularValues_conjTranspose_fromCols_mul_mul_fromCols` and
  `Papers.«arxiv-2506.01207».petrovGalerkin_left_orthonormal_partition` through
  `Papers.«arxiv-2506.01207».norm_petrovGalerkin_right_residual_col`, and
  `Papers.«arxiv-2506.01207».exists_petrovGalerkin_pos_residuals_fin_four_five`.
- Section 5.1: `Papers.«arxiv-2506.01207».isHermitian_of_isArnoldiDecomp` through
  `Papers.«arxiv-2506.01207».lanczos_residual_eq_zero_of_breakdown`,
  `Papers.«arxiv-2506.01207».exists_lanczos_pos_residual_fin_two`, and
  `Papers.«arxiv-2506.01207».exists_lanczos_pos_residuals_fin_four`.
- Section 5.2: `Papers.«arxiv-2506.01207».hmt_block_perturbation` through
  `Papers.«arxiv-2506.01207».norm_hmt_right_residual_col`, and
  `Papers.«arxiv-2506.01207».exists_hmt_zero_left_nonzero_right_fin_two`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2506_01207

open Matrix
open scoped InnerProductSpace Matrix

/-! ### Private Euclidean, Spectral, and Residual Helpers -/
section PrivateHelpers
private lemma list_ofFn_comp_finCast {a b : ℕ} (hab : a = b) (g : Fin b → ℝ) :
    List.ofFn (g ∘ Fin.cast hab) = List.ofFn g := by subst hab; rfl

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma one_toEuclideanLin_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace 𝕜 n) : (1 : Matrix n n 𝕜).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma toEuclideanLin_single_one {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (j : n) :
    A.toEuclideanLin (EuclideanSpace.single j 1) = WithLp.toLp 2 (A.col j) := by
  ext i; simp [toLpLin_apply, EuclideanSpace.single]

private lemma isHermitian_diagonal_ofReal {k : Type*} [DecidableEq k] (θ : k → ℝ) :
    (diagonal (RCLike.ofReal ∘ θ : k → 𝕜)).IsHermitian := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]

private lemma eigenvalues₀_congr {p : Type*} [Fintype p] [DecidableEq p] {M₁ M₂ : Matrix p p 𝕜}
    (h : M₁ = M₂) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (i : Fin (Fintype.card p)) :
    h₁.eigenvalues₀ i = h₂.eigenvalues₀ i := by subst h; rfl

private lemma sum_star_qNext_mul_self {n : Type*} [Fintype n]
    {q_next : EuclideanSpace 𝕜 n} (hq : ‖q_next‖ = 1) :
    ∑ j : n, star (q_next.ofLp j) * q_next.ofLp j = 1 := by
  have hnorm : ⟪q_next, q_next⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hq]
  rw [PiLp.inner_apply] at hnorm
  simpa only [RCLike.inner_apply', RCLike.star_def, mul_comm] using hnorm

private lemma norm_sq_toEuclideanLin_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (P : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 m) :
    ‖Pᴴ.toEuclideanLin v‖ ^ 2 = RCLike.re ⟪v, (P * Pᴴ).toEuclideanLin v⟫_𝕜 := by
  classical
  have hadj : ⟪Pᴴ.toEuclideanLin v, Pᴴ.toEuclideanLin v⟫_𝕜 = ⟪v, (P * Pᴴ).toEuclideanLin v⟫_𝕜 := by
    simpa only [conjTranspose_conjTranspose, Matrix.mul_one, one_toEuclideanLin_apply] using
      inner_toEuclideanLin_toEuclideanLin Pᴴ (1 : Matrix n n 𝕜) v
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), hadj]

private lemma card_eq_of_conjTranspose_mul_eq_one {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {P : Matrix n p 𝕜} (hP₁ : Pᴴ * P = 1) (hP₂ : P * Pᴴ = 1) :
    Fintype.card p = Fintype.card n := by
  let e : (p → 𝕜) ≃ₗ[𝕜] (n → 𝕜) := LinearEquiv.ofLinearMap P.mulVecLin Pᴴ.mulVecLin
    (by rw [← mulVecLin_mul, hP₂, mulVecLin_one]) (by rw [← mulVecLin_mul, hP₁, mulVecLin_one])
  simpa only [Module.finrank_fintype_fun_eq_card] using e.finrank_eq

private lemma charpoly_conjTranspose_mul_mul_of_unitary {n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix n n 𝕜) {P : Matrix n p 𝕜}
    (hP₁ : Pᴴ * P = 1) (hP₂ : P * Pᴴ = 1) : (Pᴴ * A * P).charpoly = A.charpoly := by
  have hcomm := charpoly_mul_comm' (Pᴴ * A) P
  rw [card_eq_of_conjTranspose_mul_eq_one hP₁ hP₂, ← Matrix.mul_assoc P Pᴴ A, hP₂,
    Matrix.one_mul] at hcomm
  exact (Polynomial.isRegular_X_pow _).left.eq_iff.mp hcomm

private lemma spectrum_real_conjTranspose_mul_mul_of_unitary {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] [DecidableEq p] (A : Matrix n n 𝕜) {P : Matrix n p 𝕜}
    (hP₁ : Pᴴ * P = 1) (hP₂ : P * Pᴴ = 1) : spectrum ℝ (Pᴴ * A * P) = spectrum ℝ A := by
  let φ : Matrix n n 𝕜 ≃ₐ[ℝ] Matrix p p 𝕜 :=
    { toFun := fun M ↦ Pᴴ * M * P, invFun := fun N ↦ P * N * Pᴴ
      left_inv := fun M ↦ by dsimp only; rw [show P * (Pᴴ * M * P) * Pᴴ = (P * Pᴴ) * M * (P * Pᴴ)
        by simp only [Matrix.mul_assoc], hP₂, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun N ↦ by dsimp only; rw [show Pᴴ * (P * N * Pᴴ) * P = (Pᴴ * P) * N * (Pᴴ * P)
        by simp only [Matrix.mul_assoc], hP₁, Matrix.one_mul, Matrix.mul_one]
      map_mul' := fun M₁ M₂ ↦ by
        calc Pᴴ * (M₁ * M₂) * P = Pᴴ * M₁ * (P * Pᴴ) * M₂ * P := by
              rw [hP₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (Pᴴ * M₁ * P) * (Pᴴ * M₂ * P) := by simp only [Matrix.mul_assoc]
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hP₁] }
  exact AlgEquiv.spectrum_eq φ A

private lemma singularValues_conjTranspose_mul_of_mul_conjTranspose_eq_one
    {n₁ m₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype m₁] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix n₁ n₂ 𝕜) {U : Matrix n₁ m₁ 𝕜} (hU : U * Uᴴ = 1) :
    (toEuclideanLin (Uᴴ * A)).singularValues = (toEuclideanLin A).singularValues := by
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ ?_; rw [mul_toEuclideanLin_apply]
  have hsq : ‖Uᴴ.toEuclideanLin (A.toEuclideanLin x)‖ ^ 2 = ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [norm_sq_toEuclideanLin_conjTranspose, hU, one_toEuclideanLin_apply, inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_col_perp_mul_eq_norm_sub_smul {n₁ n₂ k m₁ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Fintype k] [DecidableEq k] [Fintype m₁] (A : Matrix n₁ n₂ 𝕜)
    {U : Matrix n₁ k 𝕜} {U_perp : Matrix n₁ m₁ 𝕜} {V : Matrix n₂ k 𝕜} {θ : k → ℝ}
    (hU : Uᴴ * U = 1) (horth : Uᴴ * U_perp = 0) (hsum : U * Uᴴ + U_perp * U_perpᴴ = 1)
    (hcomp : Uᴴ * A * V = diagonal (RCLike.ofReal ∘ θ)) (i : k) :
    ‖WithLp.toLp 2 ((U_perpᴴ * A * V).col i)‖ =
      ‖A.toEuclideanLin (WithLp.toLp 2 (V.col i)) - (θ i : 𝕜) • WithLp.toLp 2 (U.col i)‖ := by
  let r := A.toEuclideanLin (WithLp.toLp 2 (V.col i)) - (θ i : 𝕜) • WithLp.toLp 2 (U.col i)
  have hr_ofLp : r.ofLp = (A * V) *ᵥ Pi.single i 1 - (θ i : 𝕜) • (U *ᵥ Pi.single i 1) := by
    ext j; have hAV : (A *ᵥ V.col i) j = ((A * V) *ᵥ Pi.single i 1) j := by
      rw [← mulVec_single_one V i, mulVec_mulVec]
    simp only [r, PiLp.sub_apply, PiLp.smul_apply, toLpLin_apply, Pi.sub_apply, Pi.smul_apply,
      hAV, mulVec_single_one]
  have hUr : Uᴴ.toEuclideanLin r = 0 := by
    apply WithLp.ofLp_injective 2; change Uᴴ *ᵥ r.ofLp = 0
    rw [hr_ofLp, mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
      hcomp, hU, diagonal_mulVec_single, one_mulVec]
    ext s; simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Function.comp_apply, smul_eq_mul]
    by_cases hs : s = i <;> simp [hs]
  have horth' : U_perpᴴ * U = 0 := by
    rw [← conjTranspose_conjTranspose U, ← conjTranspose_mul, horth, conjTranspose_zero]
  have hUperp_r : U_perpᴴ.toEuclideanLin r = WithLp.toLp 2 ((U_perpᴴ * A * V).col i) := by
    apply WithLp.ofLp_injective 2; change U_perpᴴ *ᵥ r.ofLp = (U_perpᴴ * A * V).col i
    rw [hr_ofLp, mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
      horth', zero_mulVec, smul_zero, sub_zero, mulVec_single_one]
  have hpyth : ‖r‖ ^ 2 = ‖WithLp.toLp 2 ((U_perpᴴ * A * V).col i)‖ ^ 2 := by
    calc ‖r‖ ^ 2 = RCLike.re ⟪r, (U * Uᴴ + U_perp * U_perpᴴ).toEuclideanLin r⟫_𝕜 := by
          rw [hsum, one_toEuclideanLin_apply, inner_self_eq_norm_sq]
      _ = ‖Uᴴ.toEuclideanLin r‖ ^ 2 + ‖U_perpᴴ.toEuclideanLin r‖ ^ 2 := by
          rw [map_add, LinearMap.add_apply, inner_add_right, map_add,
            ← norm_sq_toEuclideanLin_conjTranspose, ← norm_sq_toEuclideanLin_conjTranspose]
      _ = ‖WithLp.toLp 2 ((U_perpᴴ * A * V).col i)‖ ^ 2 := by
          rw [hUr, hUperp_r, norm_zero, sq, mul_zero, zero_add]
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hpyth).symm
end PrivateHelpers

/-! ### 1. Unitary Block Similarity and Equivalence Helpers -/
section OrthonormalPartition
variable {𝕜 n k m : Type*} [RCLike 𝕜]

/-- Concatenating `X_hat` and `X_perp` with orthogonal orthonormal columns is left-unitary. -/
theorem conjTranspose_fromCols_mul_self_eq_one [Fintype n] [DecidableEq k] [DecidableEq m]
    {X_hat : Matrix n k 𝕜} {X_perp : Matrix n m 𝕜}
    (h₁ : X_hatᴴ * X_hat = 1) (h₂ : X_perpᴴ * X_perp = 1) (h₁₂ : X_hatᴴ * X_perp = 0) :
    (fromCols X_hat X_perp)ᴴ * fromCols X_hat X_perp = 1 := by
  have h₂₁ : X_perpᴴ * X_hat = 0 := by
    rw [← conjTranspose_conjTranspose X_hat, ← conjTranspose_mul, h₁₂, conjTranspose_zero]
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, h₁, h₁₂, h₂₁, h₂,
    fromBlocks_one]

/-- If `X_hat * X_hatᴴ + X_perp * X_perpᴴ = 1`, `fromCols X_hat X_perp` is right-unitary. -/
theorem fromCols_mul_conjTranspose_self_eq_one [DecidableEq n] [Fintype k] [Fintype m]
    {X_hat : Matrix n k 𝕜} {X_perp : Matrix n m 𝕜}
    (hsum : X_hat * X_hatᴴ + X_perp * X_perpᴴ = 1) :
    fromCols X_hat X_perp * (fromCols X_hat X_perp)ᴴ = 1 := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hsum]

section PartitionSquare
variable [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
  {X_hat : Matrix n k 𝕜} {X_perp : Matrix n m 𝕜}

/-- Orthogonal orthonormal columns with `Fintype.card (k ⊕ m) = Fintype.card n` resolve `1`. -/
theorem add_mul_conjTranspose_eq_one_of_card_eq
    (h₁ : X_hatᴴ * X_hat = 1) (h₂ : X_perpᴴ * X_perp = 1) (h₁₂ : X_hatᴴ * X_perp = 0)
    (hcard : Fintype.card (k ⊕ m) = Fintype.card n) : X_hat * X_hatᴴ + X_perp * X_perpᴴ = 1 := by
  have hleft := conjTranspose_fromCols_mul_self_eq_one h₁ h₂ h₁₂
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose] at hleft
  simpa only [fromCols_mul_fromRows] using (fromCols_mul_fromRows_eq_one_comm
    (Fintype.equivOfCardEq hcard.symm) X_hat X_perp X_hatᴴ X_perpᴴ).mpr hleft

/-- An orthonormal column partition `(X_hat, X_perp)` of `n` satisfies `card (k ⊕ m) = card n`. -/
theorem card_sum_eq_of_orthonormal_partition (h₁ : X_hatᴴ * X_hat = 1) (h₂ : X_perpᴴ * X_perp = 1)
    (h₁₂ : X_hatᴴ * X_perp = 0) (hsum : X_hat * X_hatᴴ + X_perp * X_perpᴴ = 1) :
    Fintype.card (k ⊕ m) = Fintype.card n :=
  card_eq_of_conjTranspose_mul_eq_one (conjTranspose_fromCols_mul_self_eq_one h₁ h₂ h₁₂)
    (fromCols_mul_conjTranspose_self_eq_one hsum)

/-- Conjugating `A` by an orthonormal column partition preserves `spectrum ℝ`. -/
theorem spectrum_real_conjTranspose_fromCols_mul_mul (A : Matrix n n 𝕜)
    (h₁ : X_hatᴴ * X_hat = 1) (h₂ : X_perpᴴ * X_perp = 1) (h₁₂ : X_hatᴴ * X_perp = 0)
    (hsum : X_hat * X_hatᴴ + X_perp * X_perpᴴ = 1) :
    spectrum ℝ ((fromCols X_hat X_perp)ᴴ * A * fromCols X_hat X_perp) = spectrum ℝ A :=
  spectrum_real_conjTranspose_mul_mul_of_unitary A
    (conjTranspose_fromCols_mul_self_eq_one h₁ h₂ h₁₂) (fromCols_mul_conjTranspose_self_eq_one hsum)

/-- Conjugating Hermitian `A` by an orthonormal partition preserves `eigenvalues₀`. -/
theorem eigenvalues₀_conjTranspose_fromCols_mul_mul {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (h₁ : X_hatᴴ * X_hat = 1) (h₂ : X_perpᴴ * X_perp = 1)
    (h₁₂ : X_hatᴴ * X_perp = 0) (hsum : X_hat * X_hatᴴ + X_perp * X_perpᴴ = 1)
    (hB : ((fromCols X_hat X_perp)ᴴ * A * fromCols X_hat X_perp).IsHermitian)
    (i : Fin (Fintype.card (k ⊕ m))) : hB.eigenvalues₀ i =
      hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_orthonormal_partition h₁ h₂ h₁₂ hsum) i) := by
  have hchar := charpoly_conjTranspose_mul_mul_of_unitary A
    (conjTranspose_fromCols_mul_self_eq_one h₁ h₂ h₁₂) (fromCols_mul_conjTranspose_self_eq_one hsum)
  have hcard := card_sum_eq_of_orthonormal_partition h₁ h₂ h₁₂ hsum
  have hlist : List.ofFn hB.eigenvalues₀ = List.ofFn (hA.eigenvalues₀ ∘ Fin.cast hcard) := by
    rw [list_ofFn_comp_finCast, ← hB.sort_roots_charpoly_eq_eigenvalues₀,
      ← hA.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  exact congrFun (List.ofFn_inj.mp hlist) i
end PartitionSquare

/-- Every `Q₁ : Matrix n k 𝕜` with `Q₁ᴴ * Q₁ = 1` admits an orthonormal complement `X_perp`. -/
theorem exists_orthonormalComplCols [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {Q₁ : Matrix n k 𝕜} (hQ₁ : Q₁ᴴ * Q₁ = 1) :
    ∃ X_perp : Matrix n (Fin (Fintype.card n - Fintype.card k)) 𝕜,
      X_perpᴴ * X_perp = 1 ∧ Q₁ᴴ * X_perp = 0 ∧ Q₁ * Q₁ᴴ + X_perp * X_perpᴴ = 1 := by
  have hinj : Function.Injective Q₁.toEuclideanLin := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have h0 : ⟪x, x⟫_𝕜 = 0 := by
      calc ⟪x, x⟫_𝕜 = ⟪x, (Q₁ᴴ * Q₁).toEuclideanLin x⟫_𝕜 := by rw [hQ₁, one_toEuclideanLin_apply]
        _ = ⟪Q₁.toEuclideanLin x, Q₁.toEuclideanLin x⟫_𝕜 := by
          simpa only [Matrix.mul_one, one_toEuclideanLin_apply] using
            (inner_toEuclideanLin_toEuclideanLin Q₁ (1 : Matrix n n 𝕜) x).symm
        _ = 0 := by rw [hx, inner_zero_left]
    exact inner_self_eq_zero.mp h0
  let S : Submodule 𝕜 (EuclideanSpace 𝕜 n) := LinearMap.range Q₁.toEuclideanLin
  have hadd := S.finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace, finrank_euclideanSpace] at hadd
  let b : OrthonormalBasis (Fin (Fintype.card n - Fintype.card k)) 𝕜 ↥Sᗮ :=
    (stdOrthonormalBasis 𝕜 ↥Sᗮ).reindex (finCongr (by omega))
  let X_perp : Matrix n (Fin (Fintype.card n - Fintype.card k)) 𝕜 :=
    Matrix.of fun i j ↦ (b j : EuclideanSpace 𝕜 n).ofLp i
  have hX₁ : X_perpᴴ * X_perp = 1 := by
    ext r s; have hinner : ⟪(b r : EuclideanSpace 𝕜 n), (b s : EuclideanSpace 𝕜 n)⟫_𝕜 =
        if r = s then 1 else 0 := b.inner_eq_ite r s
    rw [PiLp.inner_apply] at hinner
    simpa only [X_perp, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply,
      RCLike.inner_apply', RCLike.star_def, mul_comm] using hinner
  have horth : Q₁ᴴ * X_perp = 0 := by
    ext r s; have h0 : ⟪Q₁.toEuclideanLin (EuclideanSpace.single r 1),
        (b s : EuclideanSpace 𝕜 n)⟫_𝕜 = 0 := inner_eq_zero_symm.mp <|
      (Submodule.mem_orthogonal' S (b s : EuclideanSpace 𝕜 n)).mp (b s).2 _
        ⟨EuclideanSpace.single r 1, rfl⟩
    rw [toEuclideanLin_single_one, PiLp.inner_apply] at h0
    simpa only [X_perp, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.zero_apply,
      RCLike.inner_apply', RCLike.star_def, col_apply, mul_comm] using h0
  have hcard : Fintype.card (k ⊕ Fin (Fintype.card n - Fintype.card k)) = Fintype.card n := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  exact ⟨X_perp, hX₁, horth, add_mul_conjTranspose_eq_one_of_card_eq hQ₁ hX₁ horth hcard⟩

/-- Two-sided multiplication of `A` by `fromCols` matrices expands into `Matrix.fromBlocks`. -/
theorem conjTranspose_fromCols_mul_mul_fromCols {R n₁ n₂ k₁ m₁ k₂ m₂ : Type*}
    [Semiring R] [StarRing R] [Fintype n₁] [Fintype n₂] (A : Matrix n₁ n₂ R)
    (X₁ : Matrix n₁ k₁ R) (X₂ : Matrix n₁ m₁ R) (Y₁ : Matrix n₂ k₂ R) (Y₂ : Matrix n₂ m₂ R) :
    (fromCols X₁ X₂)ᴴ * A * fromCols Y₁ Y₂ =
      fromBlocks (X₁ᴴ * A * Y₁) (X₁ᴴ * A * Y₂) (X₂ᴴ * A * Y₁) (X₂ᴴ * A * Y₂) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols]

/-- Two-sided multiplication by right-unitary column partitions preserves all singular values. -/
theorem singularValues_conjTranspose_fromCols_mul_mul_fromCols
    {n₁ n₂ k₁ m₁ k₂ m₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype k₁] [Fintype m₁] [Fintype k₂] [DecidableEq k₂] [Fintype m₂] [DecidableEq m₂]
    (A : Matrix n₁ n₂ 𝕜) {U₁ : Matrix n₁ k₁ 𝕜} {U_perp : Matrix n₁ m₁ 𝕜}
    {V₁ : Matrix n₂ k₂ 𝕜} {V_perp : Matrix n₂ m₂ 𝕜}
    (hU : U₁ * U₁ᴴ + U_perp * U_perpᴴ = 1) (hV : V₁ * V₁ᴴ + V_perp * V_perpᴴ = 1) :
    (toEuclideanLin ((fromCols U₁ U_perp)ᴴ * A * fromCols V₁ V_perp)).singularValues =
      (toEuclideanLin A).singularValues := by
  classical
  have hU_one := fromCols_mul_conjTranspose_self_eq_one hU
  have hV_one := fromCols_mul_conjTranspose_self_eq_one hV
  calc (toEuclideanLin (((fromCols U₁ U_perp)ᴴ * A) * fromCols V₁ V_perp)).singularValues
      = (LinearMap.adjoint (toEuclideanLin
          (((fromCols U₁ U_perp)ᴴ * A) * fromCols V₁ V_perp))).singularValues :=
        (LinearMap.singularValues_adjoint _).symm
    _ = (toEuclideanLin ((fromCols V₁ V_perp)ᴴ * ((fromCols U₁ U_perp)ᴴ * A)ᴴ)).singularValues := by
        rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_mul]
    _ = (toEuclideanLin ((fromCols U₁ U_perp)ᴴ * A)ᴴ).singularValues :=
        singularValues_conjTranspose_mul_of_mul_conjTranspose_eq_one _ hV_one
    _ = (toEuclideanLin ((fromCols U₁ U_perp)ᴴ * A)).singularValues := by
        rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    _ = (toEuclideanLin A).singularValues :=
        singularValues_conjTranspose_mul_of_mul_conjTranspose_eq_one A hU_one
end OrthonormalPartition

/-! ### 2. Rayleigh–Ritz Perturbation Structure (`eq:RRstruct`) -/
section RitzVectorsAPI
variable {R n k : Type*} [Fintype k]

/-- The matrix of Ritz vectors `Q₁ * Y` extracted from a trial basis `Q₁` and `Y : Matrix k k R`. -/
@[expose] def ritzVectors [Mul R] [AddCommMonoid R] (Q₁ : Matrix n k R) (Y : Matrix k k R) :
    Matrix n k R :=
  Q₁ * Y

/-- Definitional expansion of `Papers.«arxiv-2506.01207».ritzVectors`. -/
theorem ritzVectors_def [Mul R] [AddCommMonoid R] (Q₁ : Matrix n k R) (Y : Matrix k k R) :
    ritzVectors Q₁ Y = Q₁ * Y := rfl

@[simp, grind =] theorem ritzVectors_apply [Mul R] [AddCommMonoid R] (Q₁ : Matrix n k R)
    (Y : Matrix k k R) (i : n) (j : k) : ritzVectors Q₁ Y i j = ∑ r : k, Q₁ i r * Y r j := rfl

@[simp, grind =] theorem ritzVectors_one_right [DecidableEq k] [NonAssocSemiring R]
    (Q₁ : Matrix n k R) : ritzVectors Q₁ (1 : Matrix k k R) = Q₁ := by
  rw [ritzVectors_def, Matrix.mul_one]

/-- The `j`-th column of `ritzVectors Q₁ Y` equals `Q₁ *ᵥ Y.col j`. -/
theorem ritzVectors_col [NonUnitalNonAssocSemiring R] (Q₁ : Matrix n k R) (Y : Matrix k k R)
    (j : k) : (ritzVectors Q₁ Y).col j = Q₁ *ᵥ Y.col j := by
  ext i; simp [ritzVectors_apply, mulVec, dotProduct]
end RitzVectorsAPI

section RayleighRitz
variable {𝕜 n k m : Type*} [RCLike 𝕜] [DecidableEq k]

/-- Right-multiplying `Q₁` by `Y ∈ unitaryGroup k 𝕜` leaves `Q₁ * Q₁ᴴ` unchanged. -/
theorem ritzVectors_mul_conjTranspose_self [Fintype k] (Q₁ : Matrix n k 𝕜)
    {Y : Matrix k k 𝕜} (hY : Y ∈ unitaryGroup k 𝕜) :
    ritzVectors Q₁ Y * (ritzVectors Q₁ Y)ᴴ = Q₁ * Q₁ᴴ := by
  rw [ritzVectors_def, conjTranspose_mul, Matrix.mul_assoc Q₁ Y, ← Matrix.mul_assoc Y,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hY, Matrix.one_mul]

/-- `fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ E A₂` is Hermitian whenever `A₂` is Hermitian. -/
theorem isHermitian_rayleighRitz_fromBlocks (θ : k → ℝ) (E : Matrix m k 𝕜)
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) :
    (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ E A₂).IsHermitian := by
  rw [IsHermitian, fromBlocks_conjTranspose, (isHermitian_diagonal_ofReal θ).eq,
    conjTranspose_conjTranspose, hA₂.eq]

variable [Fintype n] [Fintype k]

/-- Unitary spectral diagonalization of `Q₁ᴴ * A * Q₁` for Hermitian `A`. -/
theorem conjTranspose_mul_mul_eq_eigenvectorUnitary
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (Q₁ : Matrix n k 𝕜) :
    let hcomp : (Q₁ᴴ * A * Q₁).IsHermitian := by
      simp [IsHermitian, conjTranspose_mul, hA.eq, Matrix.mul_assoc]
    Q₁ᴴ * A * Q₁ = (hcomp.eigenvectorUnitary : Matrix k k 𝕜) *
      diagonal (RCLike.ofReal ∘ hcomp.eigenvalues) *
      (hcomp.eigenvectorUnitary : Matrix k k 𝕜)ᴴ := by
  intro hcomp
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hcomp.spectral_theorem

/-- If `Q₁ᴴ * Q₁ = 1` and `Y ∈ unitaryGroup k 𝕜`, `(ritzVectors Q₁ Y)ᴴ * ritzVectors Q₁ Y = 1`. -/
theorem conjTranspose_ritzVectors_mul_self {Q₁ : Matrix n k 𝕜} (hQ₁ : Q₁ᴴ * Q₁ = 1)
    {Y : Matrix k k 𝕜} (hY : Y ∈ unitaryGroup k 𝕜) :
    (ritzVectors Q₁ Y)ᴴ * ritzVectors Q₁ Y = 1 := by
  rw [ritzVectors_def, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᴴ, hQ₁,
    Matrix.one_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hY]

section RayleighRitzCore
variable {Q₁ : Matrix n k 𝕜} {Y : Matrix k k 𝕜} {θ : k → ℝ}

private lemma ritzVectors_compressed_eq_diagonal (A : Matrix n n 𝕜) (hY : Y ∈ unitaryGroup k 𝕜)
    (hRR : Q₁ᴴ * A * Q₁ = Y * diagonal (RCLike.ofReal ∘ θ) * Yᴴ) :
    (ritzVectors Q₁ Y)ᴴ * A * ritzVectors Q₁ Y = diagonal (RCLike.ofReal ∘ θ) := by
  have hY' : Yᴴ * Y = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hY
  calc (ritzVectors Q₁ Y)ᴴ * A * ritzVectors Q₁ Y = Yᴴ * (Q₁ᴴ * A * Q₁) * Y := by
        simp only [ritzVectors_def, conjTranspose_mul, Matrix.mul_assoc]
    _ = (Yᴴ * Y) * diagonal (RCLike.ofReal ∘ θ) * (Yᴴ * Y) := by
        rw [hRR]; simp only [Matrix.mul_assoc]
    _ = diagonal (RCLike.ofReal ∘ θ) := by rw [hY', Matrix.one_mul, Matrix.mul_one]

/-- **Rayleigh–Ritz exact block perturbation structure** (`fromBlocks (diagonal ...) Eᴴ E A₂`). -/
theorem rayleighRitz_block_perturbation {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hY : Y ∈ unitaryGroup k 𝕜) (hRR : Q₁ᴴ * A * Q₁ = Y * diagonal (RCLike.ofReal ∘ θ) * Yᴴ)
    (X_perp : Matrix n m 𝕜) :
    let X_hat := ritzVectors Q₁ Y; let E := X_perpᴴ * A * X_hat
    (fromCols X_hat X_perp)ᴴ * A * fromCols X_hat X_perp =
      fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ E (X_perpᴴ * A * X_perp) := by
  dsimp only
  have h₁₂ : (ritzVectors Q₁ Y)ᴴ * A * X_perp = (X_perpᴴ * A * ritzVectors Q₁ Y)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  rw [conjTranspose_fromCols_mul_mul_fromCols, ritzVectors_compressed_eq_diagonal A hY hRR, h₁₂]

/-- **Rayleigh–Ritz `ℝ`-spectrum invariance** under an orthonormal completion `X_perp`. -/
theorem spectrum_real_rayleighRitz_fromBlocks [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hQ₁ : Q₁ᴴ * Q₁ = 1) (hY : Y ∈ unitaryGroup k 𝕜)
    (hRR : Q₁ᴴ * A * Q₁ = Y * diagonal (RCLike.ofReal ∘ θ) * Yᴴ) {X_perp : Matrix n m 𝕜}
    (hX_perp : X_perpᴴ * X_perp = 1) (horth : (ritzVectors Q₁ Y)ᴴ * X_perp = 0)
    (hsum : ritzVectors Q₁ Y * (ritzVectors Q₁ Y)ᴴ + X_perp * X_perpᴴ = 1) :
    spectrum ℝ (fromBlocks (diagonal (RCLike.ofReal ∘ θ))
      (X_perpᴴ * A * ritzVectors Q₁ Y)ᴴ (X_perpᴴ * A * ritzVectors Q₁ Y) (X_perpᴴ * A * X_perp)) =
      spectrum ℝ A := by
  rw [← rayleighRitz_block_perturbation hA hY hRR X_perp]
  exact spectrum_real_conjTranspose_fromCols_mul_mul A
    (conjTranspose_ritzVectors_mul_self hQ₁ hY) hX_perp horth hsum

/-- **Rayleigh–Ritz sorted eigenvalue invariance** (`eigenvalues₀`) up to `Fin.cast`. -/
theorem eigenvalues₀_rayleighRitz_fromBlocks [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (hQ₁ : Q₁ᴴ * Q₁ = 1) (hY : Y ∈ unitaryGroup k 𝕜)
    (hRR : Q₁ᴴ * A * Q₁ = Y * diagonal (RCLike.ofReal ∘ θ) * Yᴴ) {X_perp : Matrix n m 𝕜}
    (hX_perp : X_perpᴴ * X_perp = 1) (horth : (ritzVectors Q₁ Y)ᴴ * X_perp = 0)
    (hsum : ritzVectors Q₁ Y * (ritzVectors Q₁ Y)ᴴ + X_perp * X_perpᴴ = 1)
    (i : Fin (Fintype.card (k ⊕ m))) :
    let hA₂ : (X_perpᴴ * A * X_perp).IsHermitian := by
      simp [IsHermitian, conjTranspose_mul, hA.eq, Matrix.mul_assoc]
    (isHermitian_rayleighRitz_fromBlocks θ (X_perpᴴ * A * ritzVectors Q₁ Y) hA₂).eigenvalues₀ i =
      hA.eigenvalues₀ (Fin.cast (card_sum_eq_of_orthonormal_partition
        (conjTranspose_ritzVectors_mul_self hQ₁ hY) hX_perp horth hsum) i) := by
  intro hA₂; have hblk := rayleighRitz_block_perturbation hA hY hRR X_perp
  have hB : ((fromCols (ritzVectors Q₁ Y) X_perp)ᴴ * A *
      fromCols (ritzVectors Q₁ Y) X_perp).IsHermitian := by
    rw [hblk]; exact isHermitian_rayleighRitz_fromBlocks θ _ hA₂
  exact (eigenvalues₀_congr hblk.symm _ hB i).trans (eigenvalues₀_conjTranspose_fromCols_mul_mul hA
    (conjTranspose_ritzVectors_mul_self hQ₁ hY) hX_perp horth hsum hB i)

/-- **Rayleigh–Ritz residual norm identity**: `‖WithLp.toLp 2 (E.col i)‖ = ‖A x̂ᵢ - θᵢ x̂ᵢ‖`. -/
theorem norm_rayleighRitz_residual_col [DecidableEq n] [Fintype m] (A : Matrix n n 𝕜)
    (hQ₁ : Q₁ᴴ * Q₁ = 1) (hY : Y ∈ unitaryGroup k 𝕜)
    (hRR : Q₁ᴴ * A * Q₁ = Y * diagonal (RCLike.ofReal ∘ θ) * Yᴴ) {X_perp : Matrix n m 𝕜}
    (horth : (ritzVectors Q₁ Y)ᴴ * X_perp = 0)
    (hsum : ritzVectors Q₁ Y * (ritzVectors Q₁ Y)ᴴ + X_perp * X_perpᴴ = 1) (i : k) :
    let X_hat := ritzVectors Q₁ Y
    ‖WithLp.toLp 2 ((X_perpᴴ * A * X_hat).col i)‖ =
      ‖A.toEuclideanLin (WithLp.toLp 2 (X_hat.col i)) - (θ i : 𝕜) • WithLp.toLp 2 (X_hat.col i)‖ :=
  norm_col_perp_mul_eq_norm_sub_smul A (conjTranspose_ritzVectors_mul_self hQ₁ hY)
    horth hsum (ritzVectors_compressed_eq_diagonal A hY hRR) i

/-- **Rayleigh quotient identity (`𝕜`-valued)**: `⟪x̂ᵢ, A x̂ᵢ⟫_𝕜 = θ i`. -/
theorem inner_ritzVectors_col_toEuclideanLin [DecidableEq n] (A : Matrix n n 𝕜)
    (hY : Y ∈ unitaryGroup k 𝕜) (hRR : Q₁ᴴ * A * Q₁ = Y * diagonal (RCLike.ofReal ∘ θ) * Yᴴ)
    (i : k) : ⟪WithLp.toLp 2 ((ritzVectors Q₁ Y).col i),
      A.toEuclideanLin (WithLp.toLp 2 ((ritzVectors Q₁ Y).col i))⟫_𝕜 = (θ i : 𝕜) := by
  rw [← toEuclideanLin_single_one, inner_toEuclideanLin_toEuclideanLin,
    ritzVectors_compressed_eq_diagonal A hY hRR]
  simp [PiLp.inner_apply, toLpLin_apply, EuclideanSpace.single]

/-- **Rayleigh quotient identity (`ℝ`-valued)**: `RCLike.re ⟪x̂ᵢ, A x̂ᵢ⟫_𝕜 = θ i`. -/
theorem re_inner_ritzVectors_col_toEuclideanLin [DecidableEq n] (A : Matrix n n 𝕜)
    (hY : Y ∈ unitaryGroup k 𝕜) (hRR : Q₁ᴴ * A * Q₁ = Y * diagonal (RCLike.ofReal ∘ θ) * Yᴴ)
    (i : k) : RCLike.re ⟪WithLp.toLp 2 ((ritzVectors Q₁ Y).col i),
      A.toEuclideanLin (WithLp.toLp 2 ((ritzVectors Q₁ Y).col i))⟫_𝕜 = θ i := by
  rw [inner_ritzVectors_col_toEuclideanLin A hY hRR i, RCLike.ofReal_re]
end RayleighRitzCore
end RayleighRitz

/-- **Subset Rayleigh–Ritz block partitioning** (`\label{sec:exp_sym}`, lines 699–700): splitting
`k₁ ⊕ k₂` Ritz pairs into retained pairs `X₁` on `k₁` and absorbed pairs `X₂` on `k₂` yields an
orthonormal partition `(X₁, fromCols X₂ X_perp)` where `X₁` and `X₂` have zero cross-coupling in
`A`, preserving the residual norms of `X₁` while placing `θ ∘ Sum.inr` inside the complement
block `A₂`. -/
theorem rayleighRitz_subset_block_perturbation {𝕜 n k₁ k₂ m : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    [Fintype m] [DecidableEq m] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {Q₁ : Matrix n (k₁ ⊕ k₂) 𝕜} (hQ₁ : Q₁ᴴ * Q₁ = 1)
    {Y : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) 𝕜} (hY : Y ∈ unitaryGroup (k₁ ⊕ k₂) 𝕜) {θ : k₁ ⊕ k₂ → ℝ}
    (hRR : Q₁ᴴ * A * Q₁ = Y * diagonal (RCLike.ofReal ∘ θ) * Yᴴ)
    {X_perp : Matrix n m 𝕜} (hX_perp : X_perpᴴ * X_perp = 1)
    (horth : (ritzVectors Q₁ Y)ᴴ * X_perp = 0)
    (hsum : ritzVectors Q₁ Y * (ritzVectors Q₁ Y)ᴴ + X_perp * X_perpᴴ = 1) :
    let X_hat := ritzVectors Q₁ Y
    let X₁ := X_hat.submatrix id Sum.inl
    let X₂ := X_hat.submatrix id Sum.inr
    let X₂_perp := fromCols X₂ X_perp
    X₁ᴴ * X₁ = 1 ∧ X₂_perpᴴ * X₂_perp = 1 ∧ X₁ᴴ * X₂_perp = 0 ∧
      X₁ * X₁ᴴ + X₂_perp * X₂_perpᴴ = 1 ∧
      (fromCols X₁ X₂_perp)ᴴ * A * fromCols X₁ X₂_perp =
        fromBlocks (diagonal (RCLike.ofReal ∘ (θ ∘ Sum.inl))) (X₂_perpᴴ * A * X₁)ᴴ
          (X₂_perpᴴ * A * X₁)
          (fromBlocks (diagonal (RCLike.ofReal ∘ (θ ∘ Sum.inr))) (X_perpᴴ * A * X₂)ᴴ
            (X_perpᴴ * A * X₂) (X_perpᴴ * A * X_perp)) ∧
      ∀ i : k₁, ‖WithLp.toLp 2 ((X₂_perpᴴ * A * X₁).col i)‖ =
        ‖WithLp.toLp 2 ((X_perpᴴ * A * X_hat).col (Sum.inl i))‖ := by
  intro X_hat X₁ X₂ X₂_perp
  have hcat : fromCols X₁ X₂ = X_hat := by ext i (j | j) <;> rfl
  have hXX : (fromCols X₁ X₂)ᴴ * fromCols X₁ X₂ = 1 := by
    rw [hcat]; exact conjTranspose_ritzVectors_mul_self hQ₁ hY
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, ← fromBlocks_one,
    fromBlocks_inj] at hXX
  have hXperp_split : (fromCols X₁ X₂)ᴴ * X_perp = 0 := by rwa [hcat]
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, ← fromRows_zero,
    fromRows_ext_iff] at hXperp_split
  have hX₁ : X₁ᴴ * X₁ = 1 := hXX.1
  have hX₂_perp : X₂_perpᴴ * X₂_perp = 1 :=
    conjTranspose_fromCols_mul_self_eq_one hXX.2.2.2 hX_perp hXperp_split.2
  have horth₁ : X₁ᴴ * X₂_perp = 0 := by
    rw [mul_fromCols, hXX.2.1, hXperp_split.1, fromCols_zero]
  have hsum₁ : X₁ * X₁ᴴ + X₂_perp * X₂_perpᴴ = 1 := by
    have hXsum : X₁ * X₁ᴴ + X₂ * X₂ᴴ = X_hat * X_hatᴴ := by
      rw [← fromCols_mul_fromRows, ← conjTranspose_fromCols_eq_fromRows_conjTranspose, hcat]
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, ← add_assoc,
      hXsum, hsum]
  have hcomp : X_hatᴴ * A * X_hat = diagonal (RCLike.ofReal ∘ θ) :=
    ritzVectors_compressed_eq_diagonal A hY hRR
  have hcomp_blocks :
      fromBlocks (X₁ᴴ * A * X₁) (X₁ᴴ * A * X₂) (X₂ᴴ * A * X₁) (X₂ᴴ * A * X₂) =
        fromBlocks (diagonal (RCLike.ofReal ∘ (θ ∘ Sum.inl))) 0 0
          (diagonal (RCLike.ofReal ∘ (θ ∘ Sum.inr))) := by
    rw [← conjTranspose_fromCols_mul_mul_fromCols, hcat, hcomp]
    ext (a | a) (b | b) <;> simp [diagonal]
  rw [fromBlocks_inj] at hcomp_blocks
  have hA₂_eq : X₂_perpᴴ * A * X₂_perp =
      fromBlocks (diagonal (RCLike.ofReal ∘ (θ ∘ Sum.inr))) (X_perpᴴ * A * X₂)ᴴ
        (X_perpᴴ * A * X₂) (X_perpᴴ * A * X_perp) := by
    have hadj : X₂ᴴ * A * X_perp = (X_perpᴴ * A * X₂)ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
    rw [conjTranspose_fromCols_mul_mul_fromCols, hcomp_blocks.2.2.2, hadj]
  have hblk : (fromCols X₁ X₂_perp)ᴴ * A * fromCols X₁ X₂_perp =
      fromBlocks (diagonal (RCLike.ofReal ∘ (θ ∘ Sum.inl))) (X₂_perpᴴ * A * X₁)ᴴ
        (X₂_perpᴴ * A * X₁) (X₂_perpᴴ * A * X₂_perp) := by
    have hadj : X₁ᴴ * A * X₂_perp = (X₂_perpᴴ * A * X₁)ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
    rw [conjTranspose_fromCols_mul_mul_fromCols, hcomp_blocks.1, hadj]
  refine ⟨hX₁, hX₂_perp, horth₁, hsum₁, ?_, fun i ↦ ?_⟩
  · rw [hblk, hA₂_eq]
  · have hcol_eq : (X₂_perpᴴ * A * X₁).col i =
        Sum.elim (fun _ : k₂ ↦ (0 : 𝕜)) ((X_perpᴴ * A * X_hat).col (Sum.inl i)) := by
      ext (r | r)
      · have h0 := congrFun (congrFun hcomp_blocks.2.2.1 r) i
        simpa [X₂_perp, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
          Matrix.mul_apply] using h0
      · simp [X₂_perp, X₁, X_hat, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
          Matrix.mul_apply]
    have hsq : ‖WithLp.toLp 2 ((X₂_perpᴴ * A * X₁).col i)‖ ^ 2 =
        ‖WithLp.toLp 2 ((X_perpᴴ * A * X_hat).col (Sum.inl i))‖ ^ 2 := by
      have hinl : ∀ r : k₂, (X₂_perpᴴ * A * X₁) (Sum.inl r) i = 0 := fun r ↦ by
        simpa using congrFun hcol_eq (Sum.inl r)
      have hinr : ∀ r : m, (X₂_perpᴴ * A * X₁) (Sum.inr r) i =
          (X_perpᴴ * A * X_hat) r (Sum.inl i) := fun r ↦ by
        simpa using congrFun hcol_eq (Sum.inr r)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [hinl, hinr]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### 3. Lanczos Perturbation Structure (`sec:exp_sym`) -/
section Lanczos
variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  {A : Matrix n n 𝕜} {k : ℕ} {Q₁ : Matrix n (Fin k) 𝕜} {T_k : Matrix (Fin k) (Fin k) 𝕜}
  {t_next : 𝕜} {q_next : EuclideanSpace 𝕜 n}

/-- In a `k`-step Arnoldi decomposition of Hermitian `A`, `T_k = Q₁ᴴ * A * Q₁` is Hermitian. -/
theorem isHermitian_of_isArnoldiDecomp (hA : A.IsHermitian)
    (hArn : A.IsArnoldiDecomp Q₁ T_k t_next q_next) : T_k.IsHermitian := by
  rw [← hArn.conjTranspose_mul_mul]; simp [IsHermitian, conjTranspose_mul, hA.eq, Matrix.mul_assoc]

/-- For Hermitian `A`, `T_k` is tridiagonal: `T_k i j = 0` whenever `i + 1 < j` or `j + 1 < i`. -/
theorem tridiagonal_of_isArnoldiDecomp (hA : A.IsHermitian)
    (hArn : A.IsArnoldiDecomp Q₁ T_k t_next q_next) (i j : Fin k)
    (hij : (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ)) : T_k i j = 0 := by
  have hH := (isArnoldiDecomp_iff.mp hArn).2.2.2.1
  rcases hij with hlt | hgt
  · have hji : star (T_k j i) = 0 := by rw [isUpperHessenberg_fin_iff.mp hH j i hlt, star_zero]
    simpa only [conjTranspose_apply] using
      (congrFun (congrFun (isHermitian_of_isArnoldiDecomp hA hArn).eq i) j).symm.trans hji
  · exact isUpperHessenberg_fin_iff.mp hH i j hgt

private lemma qNext_orthog (hArn : A.IsArnoldiDecomp Q₁ T_k t_next q_next) :
    Q₁ᴴ * (Matrix.of fun i (_ : Unit) ↦ q_next.ofLp i) = 0 := by
  ext r ⟨⟩; have hr : ((toEuclideanLin Q₁ᴴ) q_next).ofLp r = 0 :=
    congrFun (congrArg (WithLp.ofLp (p := 2)) (isArnoldiDecomp_iff.mp hArn).2.1) r
  simpa only [Matrix.mul_apply, of_apply, Matrix.zero_apply, toLpLin_apply, mulVec, dotProduct]
    using hr

/-- When `‖q_next‖ = 1`, appending `q_next` to `Q₁` yields orthonormal columns. -/
theorem conjTranspose_fromCols_qNext_mul_self_of_isArnoldiDecomp
    (hArn : A.IsArnoldiDecomp Q₁ T_k t_next q_next) (hq : ‖q_next‖ = 1) :
    let q_col : Matrix n Unit 𝕜 := Matrix.of fun i _ ↦ q_next.ofLp i
    (fromCols Q₁ q_col)ᴴ * fromCols Q₁ q_col = 1 := by
  intro q_col
  have hqq : q_colᴴ * q_col = 1 := by
    ext ⟨⟩ ⟨⟩; simpa only [q_col, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply,
      ite_true] using sum_star_qNext_mul_self hq
  exact conjTranspose_fromCols_mul_self_eq_one (isArnoldiDecomp_iff.mp hArn).1 hqq
    (qNext_orthog hArn)

private lemma conjTranspose_mul_lanczos_ritzVectors_apply {p : Type*} [NeZero k]
    (hArn : A.IsArnoldiDecomp Q₁ T_k t_next q_next) (U : Matrix (Fin k) (Fin k) 𝕜)
    {M : Matrix n p 𝕜} (hMQ : Mᴴ * Q₁ = 0) (r : p) (i : Fin k) :
    (Mᴴ * (A * ritzVectors Q₁ U)) r i = (∑ j : n, star (M j r) * q_next.ofLp j) *
      (t_next * U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ i) := by
  have hAQ : A * ritzVectors Q₁ U = Q₁ * (T_k * U) + Matrix.of fun j (c : Fin k) ↦
      t_next * q_next.ofLp j * U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ c := by
    rw [ritzVectors_def, ← Matrix.mul_assoc, (isArnoldiDecomp_iff.mp hArn).2.2.2.2, Matrix.add_mul,
      Matrix.mul_assoc]
    congr 1; ext j c; simp only [Matrix.mul_apply, of_apply, ite_mul, zero_mul]
    let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
    have hite : ∀ s : Fin k, (if (s : ℕ) + 1 = k then t_next * q_next.ofLp j * U s c else 0) =
        if s = lastIdx then t_next * q_next.ofLp j * U s c else 0 := fun s ↦ by
      have hiff : (s : ℕ) + 1 = k ↔ s = lastIdx := by
        rw [Fin.ext_iff]; change (s : ℕ) + 1 = k ↔ (s : ℕ) = k - 1
        have hk : 0 < k := NeZero.pos k; omega
      simp only [hiff]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
  rw [hAQ, Matrix.mul_add, ← Matrix.mul_assoc Mᴴ Q₁, hMQ, Matrix.zero_mul, zero_add]
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Lanczos residual first-row formula**: `E (Sum.inl ()) i = t_next * U ⟨k - 1, _⟩ i`. -/
theorem lanczos_residual_inl [NeZero k]
    (hArn : A.IsArnoldiDecomp Q₁ T_k t_next q_next) (hq : ‖q_next‖ = 1)
    (U : Matrix (Fin k) (Fin k) 𝕜) (Q_perp : Matrix n m 𝕜) (i : Fin k) :
    ((fromCols (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j) Q_perp)ᴴ * A * ritzVectors Q₁ U)
      (Sum.inl ()) i = t_next * U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ i := by
  let q_col : Matrix n Unit 𝕜 := Matrix.of fun j _ ↦ q_next.ofLp j
  have hqQ₁ : q_colᴴ * Q₁ = 0 := by
    rw [← conjTranspose_conjTranspose Q₁, ← conjTranspose_mul, qNext_orthog hArn,
      conjTranspose_zero]
  rw [Matrix.mul_assoc, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
    fromRows_apply_inl, conjTranspose_mul_lanczos_ritzVectors_apply hArn U hqQ₁ () i]
  simpa only [q_col, of_apply, one_mul] using congrArg
    (· * (t_next * U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ i)) (sum_star_qNext_mul_self hq)

/-- **Lanczos residual vanishing tail rows**: `E (Sum.inr r) i = 0` for all `r : m`. -/
theorem lanczos_residual_inr [NeZero k]
    (hArn : A.IsArnoldiDecomp Q₁ T_k t_next q_next) (U : Matrix (Fin k) (Fin k) 𝕜)
    {Q_perp : Matrix n m 𝕜}
    (horth : (fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j))ᴴ * Q_perp = 0)
    (r : m) (i : Fin k) :
    ((fromCols (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j) Q_perp)ᴴ * A * ritzVectors Q₁ U)
      (Sum.inr r) i = 0 := by
  let q_col : Matrix n Unit 𝕜 := Matrix.of fun j _ ↦ q_next.ofLp j
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, ← fromRows_zero,
    fromRows_ext_iff] at horth
  have hperpQ₁ : Q_perpᴴ * Q₁ = 0 := by
    rw [← conjTranspose_conjTranspose Q₁, ← conjTranspose_mul, horth.1, conjTranspose_zero]
  have hperpq_mat : Q_perpᴴ * q_col = 0 := by
    rw [← conjTranspose_conjTranspose q_col, ← conjTranspose_mul, horth.2, conjTranspose_zero]
  have hperpq : ∑ j : n, star (Q_perp j r) * q_next.ofLp j = 0 := by
    simpa only [q_col, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.zero_apply] using
      congrFun (congrFun hperpq_mat r) ()
  rw [Matrix.mul_assoc, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
    fromRows_apply_inr, conjTranspose_mul_lanczos_ritzVectors_apply hArn U hperpQ₁ r i, hperpq,
    zero_mul]

/-- **Lanczos residual column norm**: `‖WithLp.toLp 2 (E.col i)‖ = ‖t_next‖ * ‖U ⟨k - 1, _⟩ i‖`. -/
theorem norm_lanczos_residual_col [Fintype m] [NeZero k]
    (hArn : A.IsArnoldiDecomp Q₁ T_k t_next q_next) (hq : ‖q_next‖ = 1)
    (U : Matrix (Fin k) (Fin k) 𝕜) {Q_perp : Matrix n m 𝕜}
    (horth : (fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j))ᴴ * Q_perp = 0) (i : Fin k) :
    ‖WithLp.toLp 2 (((fromCols (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j) Q_perp)ᴴ * A *
      ritzVectors Q₁ U).col i)‖ =
      ‖t_next‖ * ‖U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ i‖ := by
  have hinl := lanczos_residual_inl hArn hq U Q_perp i
  have hinr := fun r ↦ lanczos_residual_inr hArn U horth r i
  have hsq : ‖WithLp.toLp 2 (((fromCols (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j) Q_perp)ᴴ * A *
      ritzVectors Q₁ U).col i)‖ ^ 2 =
      (‖t_next‖ * ‖U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
    simp only [col_apply, hinl, hinr, norm_zero, sq_eq_zero_iff.mpr rfl, Finset.sum_const_zero,
      add_zero, norm_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- **Lanczos full block perturbation theorem** with `spectrum ℝ` invariance. -/
theorem lanczos_block_perturbation [Fintype m] [DecidableEq m]
    (hA : A.IsHermitian) (hArn : A.IsArnoldiDecomp Q₁ T_k t_next q_next) (hq : ‖q_next‖ = 1)
    {U : Matrix (Fin k) (Fin k) 𝕜} (hU : U ∈ unitaryGroup (Fin k) 𝕜) {θ : Fin k → ℝ}
    (hT : T_k = U * diagonal (RCLike.ofReal ∘ θ) * Uᴴ) {Q_perp : Matrix n m 𝕜}
    (hQ_perp : Q_perpᴴ * Q_perp = 1)
    (horth : (fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j))ᴴ * Q_perp = 0)
    (hsum : fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j) *
      (fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j))ᴴ + Q_perp * Q_perpᴴ = 1) :
    let q_col : Matrix n Unit 𝕜 := Matrix.of fun j _ ↦ q_next.ofLp j
    let X_hat := ritzVectors Q₁ U; let X_perp : Matrix n (Unit ⊕ m) 𝕜 := fromCols q_col Q_perp
    let E := X_perpᴴ * A * X_hat; let A₂ := X_perpᴴ * A * X_perp
    (fromCols X_hat X_perp)ᴴ * A * fromCols X_hat X_perp =
        fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ E A₂ ∧
      spectrum ℝ (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ E A₂) = spectrum ℝ A := by
  dsimp only; let q_col : Matrix n Unit 𝕜 := Matrix.of fun j _ ↦ q_next.ofLp j
  have hRR := hArn.conjTranspose_mul_mul.trans hT
  have hQq := conjTranspose_fromCols_qNext_mul_self_of_isArnoldiDecomp hArn hq; dsimp only at hQq
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, ← fromBlocks_one,
    fromBlocks_inj] at hQq
  have horth_split := horth
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, ← fromRows_zero,
    fromRows_ext_iff] at horth_split
  have horth_X : (ritzVectors Q₁ U)ᴴ * fromCols q_col Q_perp = 0 := by
    rw [ritzVectors_def, conjTranspose_mul, Matrix.mul_assoc, mul_fromCols, hQq.2.1,
      horth_split.1, fromCols_zero, Matrix.mul_zero]
  have hsum_X : ritzVectors Q₁ U * (ritzVectors Q₁ U)ᴴ +
      fromCols q_col Q_perp * (fromCols q_col Q_perp)ᴴ = 1 := by
    rw [ritzVectors_mul_conjTranspose_self Q₁ hU,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, ← add_assoc]
    simpa only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows] using hsum
  exact ⟨rayleighRitz_block_perturbation hA hU hRR (fromCols q_col Q_perp),
    spectrum_real_rayleighRitz_fromBlocks hA (isArnoldiDecomp_iff.mp hArn).1 hU hRR
      (conjTranspose_fromCols_mul_self_eq_one hQq.2.2.2 hQ_perp horth_split.2) horth_X hsum_X⟩

/-- **Lanczos invariant-subspace breakdown (`t_next = 0 ∨ ‖q_next‖ = 0`)**: `E = 0` identically. -/
theorem lanczos_residual_eq_zero_of_breakdown
    (hArn : A.IsArnoldiDecomp Q₁ T_k t_next q_next) (hbreak : t_next = 0 ∨ ‖q_next‖ = 0)
    (U : Matrix (Fin k) (Fin k) 𝕜) {X_perp : Matrix n m 𝕜} (horth : Q₁ᴴ * X_perp = 0) :
    X_perpᴴ * A * ritzVectors Q₁ U = 0 := by
  have hAQ : A * Q₁ = Q₁ * T_k := by
    rcases hbreak with rfl | hq0
    · exact hArn.mul_eq_of_eq_zero rfl
    · rw [(isArnoldiDecomp_iff.mp hArn).2.2.2.2, norm_eq_zero.mp hq0, show (Matrix.of fun i
        (j : Fin k) ↦ if (j : ℕ) + 1 = k then t_next * (0 : EuclideanSpace 𝕜 n).ofLp i else 0) = 0
        by ext; simp, add_zero]
  have hperpQ₁ : X_perpᴴ * Q₁ = 0 := by
    rw [← conjTranspose_conjTranspose Q₁, ← conjTranspose_mul, horth, conjTranspose_zero]
  calc X_perpᴴ * A * ritzVectors Q₁ U = X_perpᴴ * (A * Q₁) * U := by
        rw [ritzVectors_def]; simp only [Matrix.mul_assoc]
    _ = (X_perpᴴ * Q₁) * T_k * U := by rw [hAQ]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hperpQ₁, Matrix.zero_mul, Matrix.zero_mul]
end Lanczos

/-! ### 4. Petrov–Galerkin and HMT Randomized SVD Perturbation Structures -/
section PetrovGalerkinPartitions
variable {𝕜 n₁ n₂ k d m₁ m₂ : Type*} [RCLike 𝕜] [Fintype k] [DecidableEq k]

/-- Left two-sided unitary partition `fromCols (Q₁ * X) Q₁_perp` in Petrov–Galerkin extraction. -/
theorem petrovGalerkin_left_orthonormal_partition [Fintype n₁] [DecidableEq n₁]
    [Fintype m₁] [DecidableEq m₁] {Q₁ : Matrix n₁ k 𝕜} (hQ₁ : Q₁ᴴ * Q₁ = 1)
    {Q₁_perp : Matrix n₁ m₁ 𝕜} (hQ₁_perp : Q₁_perpᴴ * Q₁_perp = 1) (horth₁ : Q₁ᴴ * Q₁_perp = 0)
    (hsum₁ : Q₁ * Q₁ᴴ + Q₁_perp * Q₁_perpᴴ = 1) {X : Matrix k k 𝕜} (hX : X ∈ unitaryGroup k 𝕜) :
    (fromCols (Q₁ * X) Q₁_perp)ᴴ * fromCols (Q₁ * X) Q₁_perp = 1 ∧
      fromCols (Q₁ * X) Q₁_perp * (fromCols (Q₁ * X) Q₁_perp)ᴴ = 1 := by
  have horthU : (Q₁ * X)ᴴ * Q₁_perp = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, horth₁, Matrix.mul_zero]
  have hsumU : (Q₁ * X) * (Q₁ * X)ᴴ + Q₁_perp * Q₁_perpᴴ = 1 := by
    rwa [← ritzVectors_def, ritzVectors_mul_conjTranspose_self Q₁ hX]
  exact ⟨conjTranspose_fromCols_mul_self_eq_one
      (conjTranspose_ritzVectors_mul_self hQ₁ hX) hQ₁_perp horthU,
    fromCols_mul_conjTranspose_self_eq_one hsumU⟩

private lemma petrovGalerkin_right_sum [DecidableEq n₂] [Fintype d] [DecidableEq d] [Fintype m₂]
    {Q₂ : Matrix n₂ (k ⊕ d) 𝕜} {Q₂_perp : Matrix n₂ m₂ 𝕜}
    (hsum₂ : Q₂ * Q₂ᴴ + Q₂_perp * Q₂_perpᴴ = 1)
    {Y : Matrix (k ⊕ d) (k ⊕ d) 𝕜} (hY : Y ∈ unitaryGroup (k ⊕ d) 𝕜) :
    let V_hat := (Q₂ * Y).submatrix id Sum.inl; let V_extra := (Q₂ * Y).submatrix id Sum.inr
    V_hat * V_hatᴴ + fromCols V_extra Q₂_perp * (fromCols V_extra Q₂_perp)ᴴ = 1 := by
  intro V_hat V_extra; have hcat : fromCols V_hat V_extra = Q₂ * Y := by ext i (j | j) <;> rfl
  have hZsum : V_hat * V_hatᴴ + V_extra * V_extraᴴ = Q₂ * Q₂ᴴ := by
    rw [← fromCols_mul_fromRows, ← conjTranspose_fromCols_eq_fromRows_conjTranspose, hcat,
      ← ritzVectors_def, ritzVectors_mul_conjTranspose_self Q₂ hY]
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, ← add_assoc,
    hZsum, hsum₂]

private lemma petrovGalerkin_right_orthog [Fintype n₂] [Fintype d] [DecidableEq d]
    {Q₂ : Matrix n₂ (k ⊕ d) 𝕜} (hQ₂ : Q₂ᴴ * Q₂ = 1)
    {Q₂_perp : Matrix n₂ m₂ 𝕜} (horth₂ : Q₂ᴴ * Q₂_perp = 0)
    {Y : Matrix (k ⊕ d) (k ⊕ d) 𝕜} (hY : Y ∈ unitaryGroup (k ⊕ d) 𝕜) :
    let V_hat := (Q₂ * Y).submatrix id Sum.inl; let V_extra := (Q₂ * Y).submatrix id Sum.inr
    V_hatᴴ * V_hat = 1 ∧ V_extraᴴ * V_extra = 1 ∧ V_extraᴴ * Q₂_perp = 0 ∧
      V_hatᴴ * fromCols V_extra Q₂_perp = 0 := by
  intro V_hat V_extra; have hcat : fromCols V_hat V_extra = Q₂ * Y := by ext i (j | j) <;> rfl
  have hZZ : (fromCols V_hat V_extra)ᴴ * fromCols V_hat V_extra = 1 := by
    rw [hcat]; exact conjTranspose_ritzVectors_mul_self hQ₂ hY
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, ← fromBlocks_one,
    fromBlocks_inj] at hZZ
  have hZperp : (fromCols V_hat V_extra)ᴴ * Q₂_perp = 0 := by
    rw [hcat, conjTranspose_mul, Matrix.mul_assoc, horth₂, Matrix.mul_zero]
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, ← fromRows_zero,
    fromRows_ext_iff] at hZperp
  refine ⟨hZZ.1, hZZ.2.2.2, hZperp.2, ?_⟩; rw [mul_fromCols, hZZ.2.1, hZperp.1, fromCols_zero]

/-- Right two-sided unitary partition `fromCols V_hat W_perp` in Petrov–Galerkin (`k₂ = k ⊕ d`). -/
theorem petrovGalerkin_right_orthonormal_partition [Fintype n₂] [DecidableEq n₂]
    [Fintype d] [DecidableEq d] [Fintype m₂] [DecidableEq m₂]
    {Q₂ : Matrix n₂ (k ⊕ d) 𝕜} (hQ₂ : Q₂ᴴ * Q₂ = 1) {Q₂_perp : Matrix n₂ m₂ 𝕜}
    (hQ₂_perp : Q₂_perpᴴ * Q₂_perp = 1) (horth₂ : Q₂ᴴ * Q₂_perp = 0)
    (hsum₂ : Q₂ * Q₂ᴴ + Q₂_perp * Q₂_perpᴴ = 1)
    {Y : Matrix (k ⊕ d) (k ⊕ d) 𝕜} (hY : Y ∈ unitaryGroup (k ⊕ d) 𝕜) :
    let V_hat := (Q₂ * Y).submatrix id Sum.inl
    let W_perp := fromCols ((Q₂ * Y).submatrix id Sum.inr) Q₂_perp
    (fromCols V_hat W_perp)ᴴ * fromCols V_hat W_perp = 1 ∧
      fromCols V_hat W_perp * (fromCols V_hat W_perp)ᴴ = 1 := by
  dsimp only; obtain ⟨hV, hVe, hVeQ, horthVW⟩ := petrovGalerkin_right_orthog hQ₂ horth₂ hY
  exact ⟨conjTranspose_fromCols_mul_self_eq_one hV
      (conjTranspose_fromCols_mul_self_eq_one hVe hQ₂_perp hVeQ) horthVW,
    fromCols_mul_conjTranspose_self_eq_one (petrovGalerkin_right_sum hsum₂ hY)⟩
end PetrovGalerkinPartitions

section PetrovGalerkinCore
variable {𝕜 n₁ n₂ k d m₁ m₂ : Type*} [RCLike 𝕜] [Fintype n₁] [Fintype n₂]
  [Fintype k] [DecidableEq k] [Fintype d] [DecidableEq d] (A : Matrix n₁ n₂ 𝕜)
  {Q₁ : Matrix n₁ k 𝕜} {Q₂ : Matrix n₂ (k ⊕ d) 𝕜} {X : Matrix k k 𝕜} (hX : X ∈ unitaryGroup k 𝕜)
  {Y : Matrix (k ⊕ d) (k ⊕ d) 𝕜} (hY : Y ∈ unitaryGroup (k ⊕ d) 𝕜) {θ : k → ℝ}
  (hPG : Q₁ᴴ * A * Q₂ = X * fromCols (diagonal (RCLike.ofReal ∘ θ)) 0 * Yᴴ)
include hX hY hPG

private lemma petrovGalerkin_compressed_blocks :
    (Q₁ * X)ᴴ * A * (Q₂ * Y).submatrix id Sum.inl = diagonal (RCLike.ofReal ∘ θ) ∧
      (Q₁ * X)ᴴ * A * (Q₂ * Y).submatrix id Sum.inr = 0 := by
  have hX' : Xᴴ * X = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hX
  have hY' : Yᴴ * Y = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hY
  have hcat : fromCols ((Q₂ * Y).submatrix id Sum.inl) ((Q₂ * Y).submatrix id Sum.inr) =
      Q₂ * Y := by ext i (j | j) <;> rfl
  refine fromCols_ext_iff _ _ _ _ |>.mp ?_; rw [← mul_fromCols, hcat]
  calc (Q₁ * X)ᴴ * A * (Q₂ * Y) = Xᴴ * (Q₁ᴴ * A * Q₂) * Y := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (Xᴴ * X) * fromCols (diagonal (RCLike.ofReal ∘ θ)) 0 * (Yᴴ * Y) := by
        rw [hPG]; simp only [Matrix.mul_assoc]
    _ = fromCols (diagonal (RCLike.ofReal ∘ θ)) 0 := by
        rw [hX', hY', Matrix.one_mul, Matrix.mul_one]

/-- **Two-sided Petrov–Galerkin block perturbation formula (`eq:RR_svd_structure`).** -/
theorem petrovGalerkin_block_perturbation (Q₁_perp : Matrix n₁ m₁ 𝕜) (Q₂_perp : Matrix n₂ m₂ 𝕜) :
    let U_hat := Q₁ * X; let V_hat := (Q₂ * Y).submatrix id Sum.inl
    let W_perp := fromCols ((Q₂ * Y).submatrix id Sum.inr) Q₂_perp
    (fromCols U_hat Q₁_perp)ᴴ * A * fromCols V_hat W_perp =
      fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (W_perpᴴ * Aᴴ * U_hat)ᴴ
        (Q₁_perpᴴ * A * V_hat) (Q₁_perpᴴ * A * W_perp) := by
  dsimp only
  have h₁₂ : (Q₁ * X)ᴴ * A * fromCols ((Q₂ * Y).submatrix id Sum.inr) Q₂_perp =
      ((fromCols ((Q₂ * Y).submatrix id Sum.inr) Q₂_perp)ᴴ * Aᴴ * (Q₁ * X))ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [conjTranspose_fromCols_mul_mul_fromCols, (petrovGalerkin_compressed_blocks A hX hY hPG).1,
    h₁₂]

/-- **Vanishing leading rows of `E` (`k₂ > k`)**: `(W_perpᴴ * Aᴴ * (Q₁ * X)) (Sum.inl s) i = 0`. -/
theorem petrovGalerkin_residual_inl_eq_zero (Q₂_perp : Matrix n₂ m₂ 𝕜) (s : d) (i : k) :
    ((fromCols ((Q₂ * Y).submatrix id Sum.inr) Q₂_perp)ᴴ * Aᴴ * (Q₁ * X)) (Sum.inl s) i = 0 := by
  have hadj : ((Q₂ * Y).submatrix id Sum.inr)ᴴ * Aᴴ * (Q₁ * X) = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero,
      Matrix.mul_assoc] using
      congrArg conjTranspose (petrovGalerkin_compressed_blocks A hX hY hPG).2
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul,
    fromRows_apply_inl, hadj, Matrix.zero_apply]

/-- When `Q₂` spans the entire right space (`[IsEmpty m₂]`), `E = 0` identically. -/
theorem petrovGalerkin_residual_eq_zero_of_isEmpty [IsEmpty m₂] (Q₂_perp : Matrix n₂ m₂ 𝕜) :
    (fromCols ((Q₂ * Y).submatrix id Sum.inr) Q₂_perp)ᴴ * Aᴴ * (Q₁ * X) = 0 := by
  ext (s | r) i
  · exact petrovGalerkin_residual_inl_eq_zero A hX hY hPG Q₂_perp s i
  · exact IsEmpty.elim ‹IsEmpty m₂› r

/-- **Petrov–Galerkin singular value invariance** under left and right unitary partitions. -/
theorem singularValues_petrovGalerkin_fromBlocks [DecidableEq n₁] [DecidableEq n₂]
    [Fintype m₁] [Fintype m₂] [DecidableEq m₂] {Q₁_perp : Matrix n₁ m₁ 𝕜}
    (hsum₁ : Q₁ * Q₁ᴴ + Q₁_perp * Q₁_perpᴴ = 1) {Q₂_perp : Matrix n₂ m₂ 𝕜}
    (hsum₂ : Q₂ * Q₂ᴴ + Q₂_perp * Q₂_perpᴴ = 1) :
    let U_hat := Q₁ * X; let V_hat := (Q₂ * Y).submatrix id Sum.inl
    let W_perp := fromCols ((Q₂ * Y).submatrix id Sum.inr) Q₂_perp
    (toEuclideanLin (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) (W_perpᴴ * Aᴴ * U_hat)ᴴ
      (Q₁_perpᴴ * A * V_hat) (Q₁_perpᴴ * A * W_perp))).singularValues =
      (toEuclideanLin A).singularValues := by
  dsimp only
  have hsumU : (Q₁ * X) * (Q₁ * X)ᴴ + Q₁_perp * Q₁_perpᴴ = 1 := by
    rwa [← ritzVectors_def, ritzVectors_mul_conjTranspose_self Q₁ hX]
  rw [← petrovGalerkin_block_perturbation A hX hY hPG Q₁_perp Q₂_perp]
  exact singularValues_conjTranspose_fromCols_mul_mul_fromCols A hsumU
    (petrovGalerkin_right_sum hsum₂ hY)

/-- **Petrov–Galerkin left residual norm**: `‖WithLp.toLp 2 (E.col i)‖ = ‖Aᴴ ûᵢ - θᵢ v̂ᵢ‖`. -/
theorem norm_petrovGalerkin_left_residual_col [DecidableEq n₁] [DecidableEq n₂] [Fintype m₂]
    (hQ₂ : Q₂ᴴ * Q₂ = 1) {Q₂_perp : Matrix n₂ m₂ 𝕜}
    (horth₂ : Q₂ᴴ * Q₂_perp = 0) (hsum₂ : Q₂ * Q₂ᴴ + Q₂_perp * Q₂_perpᴴ = 1) (i : k) :
    let U_hat := Q₁ * X; let V_hat := (Q₂ * Y).submatrix id Sum.inl
    let W_perp := fromCols ((Q₂ * Y).submatrix id Sum.inr) Q₂_perp
    ‖WithLp.toLp 2 ((W_perpᴴ * Aᴴ * U_hat).col i)‖ =
      ‖Aᴴ.toEuclideanLin (WithLp.toLp 2 (U_hat.col i)) -
        (θ i : 𝕜) • WithLp.toLp 2 (V_hat.col i)‖ := by
  dsimp only; obtain ⟨hV, -, -, horthVW⟩ := petrovGalerkin_right_orthog hQ₂ horth₂ hY
  have hcomp_adj : ((Q₂ * Y).submatrix id Sum.inl)ᴴ * Aᴴ * (Q₁ * X) =
      diagonal (RCLike.ofReal ∘ θ) := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      (isHermitian_diagonal_ofReal θ).eq] using
      congrArg conjTranspose (petrovGalerkin_compressed_blocks A hX hY hPG).1
  exact norm_col_perp_mul_eq_norm_sub_smul Aᴴ hV horthVW
    (petrovGalerkin_right_sum hsum₂ hY) hcomp_adj i

/-- **Petrov–Galerkin right residual norm**: `‖WithLp.toLp 2 (F.col i)‖ = ‖A v̂ᵢ - θᵢ ûᵢ‖`. -/
theorem norm_petrovGalerkin_right_residual_col [DecidableEq n₁] [DecidableEq n₂] [Fintype m₁]
    (hQ₁ : Q₁ᴴ * Q₁ = 1) {Q₁_perp : Matrix n₁ m₁ 𝕜}
    (horth₁ : Q₁ᴴ * Q₁_perp = 0) (hsum₁ : Q₁ * Q₁ᴴ + Q₁_perp * Q₁_perpᴴ = 1) (i : k) :
    let U_hat := Q₁ * X; let V_hat := (Q₂ * Y).submatrix id Sum.inl
    ‖WithLp.toLp 2 ((Q₁_perpᴴ * A * V_hat).col i)‖ =
      ‖A.toEuclideanLin (WithLp.toLp 2 (V_hat.col i)) -
        (θ i : 𝕜) • WithLp.toLp 2 (U_hat.col i)‖ := by
  dsimp only
  have horthU : (Q₁ * X)ᴴ * Q₁_perp = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, horth₁, Matrix.mul_zero]
  have hsumU : (Q₁ * X) * (Q₁ * X)ᴴ + Q₁_perp * Q₁_perpᴴ = 1 := by
    rwa [← ritzVectors_def, ritzVectors_mul_conjTranspose_self Q₁ hX]
  exact norm_col_perp_mul_eq_norm_sub_smul A (conjTranspose_ritzVectors_mul_self hQ₁ hX)
    horthU hsumU (petrovGalerkin_compressed_blocks A hX hY hPG).1 i
end PetrovGalerkinCore

section HMTRandomizedSVD
variable {𝕜 n₁ n₂ k m₁ m₂ : Type*} [RCLike 𝕜] [Fintype n₁] [Fintype n₂]
  [Fintype k] [DecidableEq k] [Fintype m₂] [DecidableEq m₂] (A : Matrix n₁ n₂ 𝕜)
  {Q₁ : Matrix n₁ k 𝕜} {U₀ : Matrix k k 𝕜} (hU₀ : U₀ ∈ unitaryGroup k 𝕜)
  {V₀ : Matrix n₂ k 𝕜} (hV₀ : V₀ᴴ * V₀ = 1)
  {V₀_perp : Matrix n₂ m₂ 𝕜} (hV₀_perp : V₀_perpᴴ * V₀_perp = 1) (horthV : V₀ᴴ * V₀_perp = 0)
  {θ : k → ℝ}
  (hSVD : Q₁ᴴ * A = U₀ * fromCols (diagonal (RCLike.ofReal ∘ θ)) 0 * (fromCols V₀ V₀_perp)ᴴ)
include hU₀ hV₀ hV₀_perp horthV hSVD

private lemma hmt_compressed_blocks :
    (Q₁ * U₀)ᴴ * A * V₀ = diagonal (RCLike.ofReal ∘ θ) ∧ (Q₁ * U₀)ᴴ * A * V₀_perp = 0 := by
  have hU₀' : U₀ᴴ * U₀ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU₀
  have hV_unit := conjTranspose_fromCols_mul_self_eq_one hV₀ hV₀_perp horthV
  refine fromCols_ext_iff _ _ _ _ |>.mp ?_; rw [← mul_fromCols]
  calc (Q₁ * U₀)ᴴ * A * fromCols V₀ V₀_perp
      = U₀ᴴ * (Q₁ᴴ * A) * fromCols V₀ V₀_perp := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (U₀ᴴ * U₀) * fromCols (diagonal (RCLike.ofReal ∘ θ)) 0 *
          ((fromCols V₀ V₀_perp)ᴴ * fromCols V₀ V₀_perp) := by
        rw [hSVD]; simp only [Matrix.mul_assoc]
    _ = fromCols (diagonal (RCLike.ofReal ∘ θ)) 0 := by
        rw [hU₀', hV_unit, Matrix.one_mul, Matrix.mul_one]

/-- **HMT one-sided randomized SVD block perturbation (`sec:exp_svd`)** with `E = 0` identically. -/
theorem hmt_block_perturbation (Q₁_perp : Matrix n₁ m₁ 𝕜) :
    (fromCols (Q₁ * U₀) Q₁_perp)ᴴ * A * fromCols V₀ V₀_perp =
      fromBlocks (diagonal (RCLike.ofReal ∘ θ)) 0 (Q₁_perpᴴ * A * V₀) (Q₁_perpᴴ * A * V₀_perp) := by
  obtain ⟨h₁₁, h₁₂⟩ := hmt_compressed_blocks A hU₀ hV₀ hV₀_perp horthV hSVD
  rw [conjTranspose_fromCols_mul_mul_fromCols, h₁₁, h₁₂]

/-- **HMT singular value invariance** under left and right orthonormal partitions. -/
theorem singularValues_hmt_fromBlocks [DecidableEq n₁] [DecidableEq n₂] [Fintype m₁]
    {Q₁_perp : Matrix n₁ m₁ 𝕜} (hsumQ : Q₁ * Q₁ᴴ + Q₁_perp * Q₁_perpᴴ = 1)
    (hsumV : V₀ * V₀ᴴ + V₀_perp * V₀_perpᴴ = 1) :
    (toEuclideanLin (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) 0
      (Q₁_perpᴴ * A * V₀) (Q₁_perpᴴ * A * V₀_perp))).singularValues =
      (toEuclideanLin A).singularValues := by
  have hsumU : (Q₁ * U₀) * (Q₁ * U₀)ᴴ + Q₁_perp * Q₁_perpᴴ = 1 := by
    rwa [← ritzVectors_def, ritzVectors_mul_conjTranspose_self Q₁ hU₀]
  rw [← hmt_block_perturbation A hU₀ hV₀ hV₀_perp horthV hSVD Q₁_perp]
  exact singularValues_conjTranspose_fromCols_mul_mul_fromCols A hsumU hsumV

/-- **HMT exact left singular relation (`E = 0`)**: `Aᴴ (Q₁ * U₀)_i = θ_i (V₀)_i`. -/
theorem hmt_left_residual_eq_zero [DecidableEq n₁] [DecidableEq n₂]
    (hsumV : V₀ * V₀ᴴ + V₀_perp * V₀_perpᴴ = 1) (i : k) :
    Aᴴ.toEuclideanLin (WithLp.toLp 2 ((Q₁ * U₀).col i)) = (θ i : 𝕜) • WithLp.toLp 2 (V₀.col i) := by
  obtain ⟨h₁₁, h₁₂⟩ := hmt_compressed_blocks A hU₀ hV₀ hV₀_perp horthV hSVD
  have hcomp_adj : V₀ᴴ * Aᴴ * (Q₁ * U₀) = diagonal (RCLike.ofReal ∘ θ) := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      (isHermitian_diagonal_ofReal θ).eq] using congrArg conjTranspose h₁₁
  have hperp_zero : V₀_perpᴴ * Aᴴ * (Q₁ * U₀) = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero,
      Matrix.mul_assoc] using congrArg conjTranspose h₁₂
  have hnorm := norm_col_perp_mul_eq_norm_sub_smul Aᴴ hV₀ horthV hsumV hcomp_adj i
  rw [hperp_zero, show WithLp.toLp 2 ((0 : Matrix m₂ k 𝕜).col i) = 0 by ext; rfl,
    norm_zero] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)

/-- **HMT right residual norm**: `‖WithLp.toLp 2 (F.col i)‖ = ‖A (V₀)_i - θ_i (Q₁ * U₀)_i‖`. -/
theorem norm_hmt_right_residual_col [DecidableEq n₁] [DecidableEq n₂] [Fintype m₁]
    (hQ₁ : Q₁ᴴ * Q₁ = 1) {Q₁_perp : Matrix n₁ m₁ 𝕜}
    (horthQ : Q₁ᴴ * Q₁_perp = 0) (hsumQ : Q₁ * Q₁ᴴ + Q₁_perp * Q₁_perpᴴ = 1) (i : k) :
    ‖WithLp.toLp 2 ((Q₁_perpᴴ * A * V₀).col i)‖ =
      ‖A.toEuclideanLin (WithLp.toLp 2 (V₀.col i)) -
        (θ i : 𝕜) • WithLp.toLp 2 ((Q₁ * U₀).col i)‖ := by
  have horthU : (Q₁ * U₀)ᴴ * Q₁_perp = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, horthQ, Matrix.mul_zero]
  have hsumU : (Q₁ * U₀) * (Q₁ * U₀)ᴴ + Q₁_perp * Q₁_perpᴴ = 1 := by
    rwa [← ritzVectors_def, ritzVectors_mul_conjTranspose_self Q₁ hU₀]
  exact norm_col_perp_mul_eq_norm_sub_smul A (conjTranspose_ritzVectors_mul_self hQ₁ hU₀)
    horthU hsumU (hmt_compressed_blocks A hU₀ hV₀ hV₀_perp horthV hSVD).1 i
end HMTRandomizedSVD

/-! ### 5. Non-Vacuity Witnesses on `Fin 2` -/
section Witnesses
variable {𝕜 : Type*} [RCLike 𝕜]

private def fin2Basis (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (c : Fin 2) : Matrix (Fin 2) (Fin 1) 𝕜 :=
  Matrix.of fun i _ ↦ if i = c then 1 else 0

private def fin2Sym (𝕜 : Type*) [Zero 𝕜] [One 𝕜] [OfNat 𝕜 2] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i ≠ j then 1 else 0

private lemma fin2Basis_partition :
    (fin2Basis 𝕜 0)ᴴ * fin2Basis 𝕜 0 = 1 ∧ (fin2Basis 𝕜 1)ᴴ * fin2Basis 𝕜 1 = 1 ∧
      (fin2Basis 𝕜 0)ᴴ * fin2Basis 𝕜 1 = 0 ∧
      fin2Basis 𝕜 0 * (fin2Basis 𝕜 0)ᴴ + fin2Basis 𝕜 1 * (fin2Basis 𝕜 1)ᴴ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [fin2Basis, Matrix.mul_apply]

private lemma isHermitian_fin2Sym : (fin2Sym 𝕜).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fin2Sym]

/-- Concrete `Fin 2` Rayleigh–Ritz witness over any `[RCLike 𝕜]` with strictly positive residual. -/
theorem exists_rayleighRitz_pos_residual_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (Q₁ X_perp : Matrix (Fin 2) (Fin 1) 𝕜)
      (Y : Matrix (Fin 1) (Fin 1) 𝕜) (θ : Fin 1 → ℝ),
      A.IsHermitian ∧ Q₁ᴴ * Q₁ = 1 ∧ Y ∈ unitaryGroup (Fin 1) 𝕜 ∧
      Q₁ᴴ * A * Q₁ = Y * diagonal (RCLike.ofReal ∘ θ) * Yᴴ ∧
      X_perpᴴ * X_perp = 1 ∧ (ritzVectors Q₁ Y)ᴴ * X_perp = 0 ∧
      ritzVectors Q₁ Y * (ritzVectors Q₁ Y)ᴴ + X_perp * X_perpᴴ = 1 ∧
      0 < ‖WithLp.toLp 2 ((X_perpᴴ * A * ritzVectors Q₁ Y).col 0)‖ := by
  obtain ⟨h0, h1, h01, hsum⟩ := fin2Basis_partition (𝕜 := 𝕜)
  refine ⟨fin2Sym 𝕜, fin2Basis 𝕜 0, fin2Basis 𝕜 1, 1, fun _ ↦ 2, isHermitian_fin2Sym, h0,
    one_mem _, ?_, h1, by simpa using h01, by simpa using hsum, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    simp [fin2Sym, fin2Basis, Matrix.mul_apply, RCLike.ofReal_ofNat]
  · have hcol : ((fin2Basis 𝕜 1)ᴴ * fin2Sym 𝕜 * ritzVectors (fin2Basis 𝕜 0) 1).col 0 =
        fun _ ↦ (1 : 𝕜) := by ext i; fin_cases i; simp [fin2Sym, fin2Basis, Matrix.mul_apply]
    rw [hcol]
    exact norm_pos_iff.mpr fun h ↦ one_ne_zero (congrFun (congrArg (WithLp.ofLp (p := 2)) h) 0)

/-- Concrete `Fin 2` Lanczos witness over `[RCLike 𝕜]` with `‖q_next‖ = 1` and positive residual. -/
theorem exists_lanczos_pos_residual_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (Q₁ : Matrix (Fin 2) (Fin 1) 𝕜)
      (T₁ : Matrix (Fin 1) (Fin 1) 𝕜) (q_next : EuclideanSpace 𝕜 (Fin 2)),
      A.IsHermitian ∧ A.IsArnoldiDecomp Q₁ T₁ 1 q_next ∧ ‖q_next‖ = 1 ∧
      0 < ‖WithLp.toLp 2 (((fromCols (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j)
        (0 : Matrix (Fin 2) Empty 𝕜))ᴴ * A * ritzVectors Q₁ 1).col 0)‖ := by
  let q_next : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  have hArn : (fin2Sym 𝕜).IsArnoldiDecomp (fin2Basis 𝕜 0) (Matrix.of fun _ _ ↦ 2) 1 q_next := by
    rw [isArnoldiDecomp_iff]
    refine ⟨(fin2Basis_partition (𝕜 := 𝕜)).1, ?_, Or.inr (by simp [q_next]), ?_, ?_⟩
    · apply WithLp.ofLp_injective 2
      ext i; fin_cases i; simp [fin2Basis, q_next, toLpLin_apply, EuclideanSpace.single]
    · rw [isUpperHessenberg_fin_iff]; intro i j hij; fin_cases i; fin_cases j; omega
    · ext i j; fin_cases j; fin_cases i <;>
        simp [fin2Sym, fin2Basis, q_next, Matrix.mul_apply, EuclideanSpace.single]
  have hq : ‖q_next‖ = 1 := by simp [q_next]
  refine ⟨fin2Sym 𝕜, fin2Basis 𝕜 0, Matrix.of fun _ _ ↦ 2, q_next, isHermitian_fin2Sym, hArn,
    hq, ?_⟩
  rw [norm_lanczos_residual_col hArn hq 1 (Matrix.mul_zero _) 0]; simp [Matrix.one_apply]

/-- Concrete `Fin 2` HMT witness over any `[RCLike 𝕜]` exhibiting `E = 0` and `F ≠ 0`. -/
theorem exists_hmt_zero_left_nonzero_right_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (Q₁ Q₁_perp V₀ V₀_perp : Matrix (Fin 2) (Fin 1) 𝕜)
      (U₀ : Matrix (Fin 1) (Fin 1) 𝕜) (θ : Fin 1 → ℝ),
      Q₁ᴴ * Q₁ = 1 ∧ Q₁_perpᴴ * Q₁_perp = 1 ∧ Q₁ᴴ * Q₁_perp = 0 ∧
      Q₁ * Q₁ᴴ + Q₁_perp * Q₁_perpᴴ = 1 ∧ U₀ ∈ unitaryGroup (Fin 1) 𝕜 ∧
      V₀ᴴ * V₀ = 1 ∧ V₀_perpᴴ * V₀_perp = 1 ∧ V₀ᴴ * V₀_perp = 0 ∧
      V₀ * V₀ᴴ + V₀_perp * V₀_perpᴴ = 1 ∧
      Q₁ᴴ * A = U₀ * fromCols (diagonal (RCLike.ofReal ∘ θ)) 0 * (fromCols V₀ V₀_perp)ᴴ ∧
      V₀_perpᴴ * Aᴴ * (Q₁ * U₀) = 0 ∧ Q₁_perpᴴ * A * V₀ ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  obtain ⟨h0, h1, h01, hsum⟩ := fin2Basis_partition (𝕜 := 𝕜)
  refine ⟨A, fin2Basis 𝕜 0, fin2Basis 𝕜 1, fin2Basis 𝕜 0, fin2Basis 𝕜 1, 1, fun _ ↦ 1, h0, h1,
    h01, hsum, one_mem _, h0, h1, h01, hsum, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j <;>
      simp [A, fin2Basis, Matrix.mul_apply, Fintype.sum_sum_type]
  · ext i j; fin_cases i; fin_cases j; simp [A, fin2Basis, Matrix.mul_apply]
  · intro hF; have h00 := congrFun (congrFun hF 0) 0; simp [A, fin2Basis, Matrix.mul_apply] at h00

/-- Concrete `Fin 4` two-step Lanczos witness over `[RCLike 𝕜]` with `3-4-5` Ritz rotation
and strictly positive residuals on both Ritz columns. -/
theorem exists_lanczos_pos_residuals_fin_four :
    ∃ (A : Matrix (Fin 4) (Fin 4) 𝕜) (Q₁ : Matrix (Fin 4) (Fin 2) 𝕜)
      (T₂ U : Matrix (Fin 2) (Fin 2) 𝕜) (q_next : EuclideanSpace 𝕜 (Fin 4))
      (Q_perp : Matrix (Fin 4) (Fin 1) 𝕜) (θ : Fin 2 → ℝ),
      A.IsHermitian ∧ A.IsArnoldiDecomp Q₁ T₂ 1 q_next ∧ ‖q_next‖ = 1 ∧
      U ∈ unitaryGroup (Fin 2) 𝕜 ∧ T₂ = U * diagonal (RCLike.ofReal ∘ θ) * Uᴴ ∧
      Q_perpᴴ * Q_perp = 1 ∧
      (fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j))ᴴ * Q_perp = 0 ∧
      fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j) *
        (fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j))ᴴ + Q_perp * Q_perpᴴ = 1 ∧
      ∀ i : Fin 2, 0 < ‖WithLp.toLp 2 (((fromCols (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j)
        Q_perp)ᴴ * A * ritzVectors Q₁ U).col i)‖ := by
  let U : Matrix (Fin 2) (Fin 2) 𝕜 := ((5 : 𝕜)⁻¹) • !![3, -4; 4, 3]
  let θ : Fin 2 → ℝ := ![2, 20]
  let T₂ : Matrix (Fin 2) (Fin 2) 𝕜 := U * diagonal (RCLike.ofReal ∘ θ) * Uᴴ
  let Q₁ : Matrix (Fin 4) (Fin 2) 𝕜 := !![1, 0; 0, 1; 0, 0; 0, 0]
  let q_next : EuclideanSpace 𝕜 (Fin 4) := EuclideanSpace.single 2 1
  let Q_perp : Matrix (Fin 4) (Fin 1) 𝕜 := !![0; 0; 0; 1]
  let A : Matrix (Fin 4) (Fin 4) 𝕜 :=
    !![T₂ 0 0, T₂ 0 1, 0, 0;
       T₂ 1 0, T₂ 1 1, 1, 0;
       0,      1,      0, 0;
       0,      0,      0, 0]
  have hU : U ∈ unitaryGroup (Fin 2) 𝕜 := by
    rw [mem_unitaryGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, map_ofNat] <;> norm_num
  have hT₂_herm : T₂.IsHermitian := by
    simp [T₂, IsHermitian, conjTranspose_mul, (isHermitian_diagonal_ofReal θ).eq, Matrix.mul_assoc]
  have hA : A.IsHermitian := by
    have ht00 : star (T₂ 0 0) = T₂ 0 0 := congrFun (congrFun hT₂_herm.eq 0) 0
    have ht01 : star (T₂ 1 0) = T₂ 0 1 := congrFun (congrFun hT₂_herm.eq 0) 1
    have ht10 : star (T₂ 0 1) = T₂ 1 0 := congrFun (congrFun hT₂_herm.eq 1) 0
    have ht11 : star (T₂ 1 1) = T₂ 1 1 := congrFun (congrFun hT₂_herm.eq 1) 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, ht00, ht01, ht10, ht11]
  have hQ₁ : Q₁ᴴ * Q₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₁, Matrix.mul_apply, Fin.sum_univ_four]
  have hq : ‖q_next‖ = 1 := by simp [q_next]
  have hArn : A.IsArnoldiDecomp Q₁ T₂ 1 q_next := by
    rw [isArnoldiDecomp_iff]
    refine ⟨hQ₁, ?_, Or.inr hq, ?_, ?_⟩
    · apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        simp [Q₁, q_next, toLpLin_apply, EuclideanSpace.single]
    · rw [isUpperHessenberg_fin_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> omega
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Q₁, q_next, Matrix.mul_apply, vecMul, dotProduct, EuclideanSpace.single,
          Fin.sum_univ_four, Fin.sum_univ_two]
  have horth : (fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j))ᴴ * Q_perp = 0 := by
    ext (i | ⟨⟩) j
    · fin_cases i <;> fin_cases j <;> simp [Q₁, Q_perp, Matrix.mul_apply, Fin.sum_univ_four]
    · fin_cases j; simp [q_next, Q_perp, Matrix.mul_apply, EuclideanSpace.single]
  have hQp : Q_perpᴴ * Q_perp = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Q_perp, Matrix.mul_apply, Fin.sum_univ_four]
  have hQq := conjTranspose_fromCols_qNext_mul_self_of_isArnoldiDecomp hArn hq
  dsimp only at hQq
  refine ⟨A, Q₁, T₂, U, q_next, Q_perp, θ, hA, hArn, hq, hU, rfl, hQp, horth,
    add_mul_conjTranspose_eq_one_of_card_eq hQq hQp horth (by simp), fun i ↦ ?_⟩
  rw [norm_lanczos_residual_col hArn hq U horth i]
  fin_cases i <;> simp [U]

/-- Concrete `4 × 5` Petrov–Galerkin witness over `[RCLike 𝕜]` (`k = Fin 2`, `d = Fin 1`,
`m₁ = Fin 2`, `m₂ = Fin 2`) with nonzero left and right residual blocks. -/
theorem exists_petrovGalerkin_pos_residuals_fin_four_five :
    ∃ (A : Matrix (Fin 4) (Fin 5) 𝕜) (Q₁ : Matrix (Fin 4) (Fin 2) 𝕜)
      (Q₁_perp : Matrix (Fin 4) (Fin 2) 𝕜) (Q₂ : Matrix (Fin 5) (Fin 2 ⊕ Fin 1) 𝕜)
      (Q₂_perp : Matrix (Fin 5) (Fin 2) 𝕜) (X : Matrix (Fin 2) (Fin 2) 𝕜)
      (Y : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) 𝕜) (θ : Fin 2 → ℝ),
      Q₁ᴴ * Q₁ = 1 ∧ Q₁_perpᴴ * Q₁_perp = 1 ∧ Q₁ᴴ * Q₁_perp = 0 ∧
      Q₁ * Q₁ᴴ + Q₁_perp * Q₁_perpᴴ = 1 ∧
      Q₂ᴴ * Q₂ = 1 ∧ Q₂_perpᴴ * Q₂_perp = 1 ∧ Q₂ᴴ * Q₂_perp = 0 ∧
      Q₂ * Q₂ᴴ + Q₂_perp * Q₂_perpᴴ = 1 ∧
      X ∈ unitaryGroup (Fin 2) 𝕜 ∧ Y ∈ unitaryGroup (Fin 2 ⊕ Fin 1) 𝕜 ∧
      Q₁ᴴ * A * Q₂ = X * fromCols (diagonal (RCLike.ofReal ∘ θ)) 0 * Yᴴ ∧
      (let W_perp := fromCols ((Q₂ * Y).submatrix id Sum.inr) Q₂_perp;
        W_perpᴴ * Aᴴ * (Q₁ * X) ≠ 0 ∧ Q₁_perpᴴ * A * ((Q₂ * Y).submatrix id Sum.inl) ≠ 0) := by
  let Q₁ : Matrix (Fin 4) (Fin 2) 𝕜 := !![1, 0; 0, 1; 0, 0; 0, 0]
  let Q₁_perp : Matrix (Fin 4) (Fin 2) 𝕜 := !![0, 0; 0, 0; 1, 0; 0, 1]
  let Q₂ : Matrix (Fin 5) (Fin 2 ⊕ Fin 1) 𝕜 :=
    fromCols !![1, 0; 0, 1; 0, 0; 0, 0; 0, 0] !![0; 0; 1; 0; 0]
  let Q₂_perp : Matrix (Fin 5) (Fin 2) 𝕜 := !![0, 0; 0, 0; 0, 0; 1, 0; 0, 1]
  let θ : Fin 2 → ℝ := ![2, 1]
  let A : Matrix (Fin 4) (Fin 5) 𝕜 :=
    !![2, 0, 0, 1, 0;
       0, 1, 0, 0, 1;
       1, 0, 0, 0, 0;
       0, 1, 0, 0, 0]
  have hQ₁ : Q₁ᴴ * Q₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₁, Matrix.mul_apply, Fin.sum_univ_four]
  have hQ₁p : Q₁_perpᴴ * Q₁_perp = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₁_perp, Matrix.mul_apply, Fin.sum_univ_four]
  have horth₁ : Q₁ᴴ * Q₁_perp = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₁, Q₁_perp, Matrix.mul_apply, Fin.sum_univ_four]
  have hQ₂ : Q₂ᴴ * Q₂ = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Q₂, Matrix.mul_apply, Fin.sum_univ_five]
  have hQ₂p : Q₂_perpᴴ * Q₂_perp = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₂_perp, Matrix.mul_apply, Fin.sum_univ_five]
  have horth₂ : Q₂ᴴ * Q₂_perp = 0 := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
      simp [Q₂, Q₂_perp, Matrix.mul_apply, Fin.sum_univ_five]
  refine ⟨A, Q₁, Q₁_perp, Q₂, Q₂_perp, 1, 1, θ, hQ₁, hQ₁p, horth₁,
    add_mul_conjTranspose_eq_one_of_card_eq hQ₁ hQ₁p horth₁ (by simp),
    hQ₂, hQ₂p, horth₂,
    add_mul_conjTranspose_eq_one_of_card_eq hQ₂ hQ₂p horth₂ (by simp),
    one_mem _, one_mem _, ?_, ?_, ?_⟩
  · ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [A, Q₁, Q₂, θ, Matrix.mul_apply, RCLike.ofReal_ofNat, Fin.sum_univ_four,
        Fin.sum_univ_five, Fin.sum_univ_two]
  · intro h; have h0 := congrFun (congrFun h (Sum.inr 0)) 0
    simp [A, Q₁, Q₂_perp, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_five] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0
    simp [A, Q₁_perp, Q₂, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_five] at h0
end Witnesses
end Papers.arxiv_2506_01207
