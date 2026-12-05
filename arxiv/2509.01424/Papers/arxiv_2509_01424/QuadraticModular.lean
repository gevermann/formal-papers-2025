module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir R. Asadi, "Hierarchical Maximum
   Entropy via the Renormalization Group", arXiv:2509.01424 (v1),
   https://arxiv.org/abs/2509.01424. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01424.RenormalizationGroup
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian

/-!
# Quadratic Modular Loss Function and Gaussian Parameter Flow

This module formalizes the modular matrix algebra, Schur-complement self-similarity (Lemma 10),
Remark 2 (non-modularity of the inverse covariance when `B` is asymmetric), Gaussian forward
parameter flow (Theorem 11), and Remark 3 (completing the square for quadratic-plus-linear loss)
from Section 5.1 ("Quadratic Modular Loss Function") of Amir R. Asadi, "Hierarchical Maximum
Entropy via the Renormalization Group" (`arXiv:2509.01424v1`, lines 417–509 and 545–564). In
Theorem 11, unnormalized Gaussian densities written as `exp(-xᵀ Q_i x)` without a `1/2` factor
correspond to centered multivariate Gaussians with covariance `(2 • Q_i)⁻¹`
(`ProbabilityTheory.multivariateGaussian 0 (2 • Q_i)⁻¹`). Remark 4 (lines 561–564) is motivational
prose observing that origin Hessians of residual neural networks exhibit the block Toeplitz
structure `modularMatrix`. Backward disintegration, log-partition differentiation, and the optimal
Lagrange multiplier (Corollary 12) are formalized in
`Papers.arxiv_2509_01424.QuadraticMultiplier`.

## Main declarations

- **Block Toeplitz modular matrices**: `modularMatrix`, `modularMatrix_def`,
  `modularMatrix_apply`, `modularMatrix_isSymm`, `modularMatrix_isHermitian`,
  `modularMatrix_smul`, `modularMatrix_zero`, `modularMatrix_one`, `blockSuccEquiv`,
  `modularMatrix_submatrix_blockSuccEquiv`, `modularMatrix_schurComplement_eq`,
  `posDef_fromBlocks₂₂_iff`, `modularMatrix_diag_posDef`,
  `modularMatrix_schurComplement_posDef`, `modularMatrix_det`,
  `modularMatrix_two_one_benchmark`, `exists_asymmetric_modularMatrix_inv_not_modular`.
- **Gaussian marginal self-similarity**: `modular_gaussian_marginal`.
- **Gaussian tilting and escort renormalization**: `integrable_exp_neg_inner_toEuclideanLin`,
  `tilted_volume_neg_inner_toEuclideanLin`, `integral_exp_neg_inner_toEuclideanLin`,
  `integrable_rnDeriv_rpow_multivariateGaussian`, `renormalizeZ_volume_multivariateGaussian`,
  `renormalizeMeasure_volume_multivariateGaussian`.
- **Quadratic modular hierarchy and parameter flow**: `quadraticModularHierarchy`,
  `quadraticModularLoss`, `quadraticModularLoss_def`, `quadraticModularLoss_apply`,
  `schurBlocks`, `posDef_modularMatrix_schurBlocks`, `posDef_schurBlocks_fst`,
  `quadratic_modular_valid_schedule`, `quadratic_modular_forwardPushforward`,
  `quadratic_modular_parameter_flow`, `quadratic_add_linear_eq_shifted`.

## Source correspondence

- `\label{Self-similarity for multivariate Gaussians}`
  (`Hierarchical_Maximum_Entropy.tex`, Section 5.1):
  `quadraticModularHierarchy`, `quadraticModularLoss`, `quadratic_modular_valid_schedule`,
  `quadratic_modular_parameter_flow` (Remark 4, lines 561–564, is motivational prose relating
  residual neural network Hessians to `modularMatrix`).
- `\label{symmetric block Toeplitz matrix}` (Definition 8): `modularMatrix`, `modularMatrix_def`,
  `modularMatrix_apply`, `modularMatrix_isSymm`, `modularMatrix_smul`, `modularMatrix_zero`,
  `modularMatrix_one`, `blockSuccEquiv`, `modularMatrix_submatrix_blockSuccEquiv`,
  `modularMatrix_schurComplement_eq`, `modularMatrix_diag_posDef`,
  `modularMatrix_schurComplement_posDef`, `modularMatrix_det`.
- `\label{lem: self-sim}` (Lemma 10) and Remark 2 (lines 484–486): `modular_gaussian_marginal`,
  `exists_asymmetric_modularMatrix_inv_not_modular`.
- Theorem 11 (Parameter flow, lines 488–507) and Remark 3 (lines 545–560): `schurBlocks`,
  `posDef_modularMatrix_schurBlocks`, `posDef_schurBlocks_fst`,
  `quadratic_modular_valid_schedule`, `quadratic_modular_forwardPushforward`,
  `quadratic_modular_parameter_flow`, `quadratic_add_linear_eq_shifted`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2509_01424

/-! ### 1. Block Toeplitz modular matrices -/

section ModularMatrix

/-- Symmetric block Toeplitz modular matrix `\mathcal{T}_i[A, B]` of size `i k × i k` with
diagonal blocks `A`, subdiagonal blocks `B`, and superdiagonal blocks `Bᵀ`. -/
def modularMatrix (i k : ℕ) (A B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin i × Fin k) (Fin i × Fin k) ℝ :=
  fun p q ↦ if p.1 = q.1 then A p.2 q.2 else if q.1 < p.1 then B p.2 q.2 else B q.2 p.2

/-- Definitional unfolding of `modularMatrix`. -/
theorem modularMatrix_def (i k : ℕ) (A B : Matrix (Fin k) (Fin k) ℝ) :
    modularMatrix i k A B =
      fun p q ↦ if p.1 = q.1 then A p.2 q.2 else if q.1 < p.1 then B p.2 q.2 else B q.2 p.2 :=
  rfl

/-- Entrywise evaluation of `modularMatrix`. -/
@[simp, grind =]
theorem modularMatrix_apply (i k : ℕ) (A B : Matrix (Fin k) (Fin k) ℝ) (p q : Fin i × Fin k) :
    modularMatrix i k A B p q =
      if p.1 = q.1 then A p.2 q.2 else if q.1 < p.1 then B p.2 q.2 else B q.2 p.2 :=
  rfl

/-- If the diagonal block `A` is symmetric, then `modularMatrix i k A B` is symmetric. -/
theorem modularMatrix_isSymm {i k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    (modularMatrix i k A B).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, modularMatrix_apply]
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · rw [ite_eq_right hlt.ne, ite_eq_right (not_lt.mpr hlt.le),
      ite_eq_right hlt.ne', ite_eq_left hlt]
  · rw [ite_eq_left heq, ite_eq_left heq.symm]
    exact congrFun (congrFun hA p.2) q.2
  · rw [ite_eq_right hgt.ne', ite_eq_left hgt,
      ite_eq_right hgt.ne, ite_eq_right (not_lt.mpr hgt.le)]

/-- If the diagonal block `A` is Hermitian, then `modularMatrix i k A B` is Hermitian. -/
theorem modularMatrix_isHermitian {i k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) : (modularMatrix i k A B).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (modularMatrix_isSymm (Matrix.isHermitian_iff_isSymm.mp hA))

/-- Scalar multiplication distributes into the blocks of `modularMatrix`. -/
theorem modularMatrix_smul (i k : ℕ) (c : ℝ) (A B : Matrix (Fin k) (Fin k) ℝ) :
    c • modularMatrix i k A B = modularMatrix i k (c • A) (c • B) := by
  ext p q; simp only [Matrix.smul_apply, modularMatrix_apply, smul_eq_mul]; split_ifs <;> rfl

/-- Zero blocks yield the zero modular matrix. -/
@[simp]
theorem modularMatrix_zero (i k : ℕ) : modularMatrix i k 0 0 = 0 := by
  ext p q; simp [modularMatrix_apply]

/-- Identity diagonal blocks and zero off-diagonal blocks yield the identity matrix. -/
@[simp]
theorem modularMatrix_one (i k : ℕ) : modularMatrix i k 1 0 = 1 := by
  ext p q
  simp only [modularMatrix_apply, Matrix.one_apply, Prod.ext_iff]
  split_ifs with h1 h2 h3 <;> simp_all

/-- Block-partition equivalence separating the first `i` blocks from the last `(i + 1)`-th block. -/
def blockSuccEquiv (i k : ℕ) : (Fin i × Fin k) ⊕ Fin k ≃ Fin (i + 1) × Fin k where
  toFun
    | Sum.inl p => (p.1.castSucc, p.2)
    | Sum.inr c => (Fin.last i, c)
  invFun q := if h : q.1.1 < i then Sum.inl (⟨q.1.1, h⟩, q.2) else Sum.inr q.2
  left_inv
    | Sum.inl (r, c) => by simp [r.2]
    | Sum.inr c => by simp
  right_inv q := by
    rcases q with ⟨⟨m, hm⟩, c⟩; dsimp only; split_ifs with h
    · rfl
    · have : m = i := by omega
      subst this; rfl

@[simp]
theorem blockSuccEquiv_inl (i k : ℕ) (p : Fin i × Fin k) :
    blockSuccEquiv i k (Sum.inl p) = (p.1.castSucc, p.2) := rfl

@[simp]
theorem blockSuccEquiv_inr (i k : ℕ) (c : Fin k) :
    blockSuccEquiv i k (Sum.inr c) = (Fin.last i, c) := rfl

/-- Reindexing `modularMatrix (i + 1) k A B` along `blockSuccEquiv i k` exposes its `2 × 2` block
structure with `modularMatrix i k A B` in the top-left corner and `A` in the bottom-right corner.
-/
theorem modularMatrix_submatrix_blockSuccEquiv (i k : ℕ) (A B : Matrix (Fin k) (Fin k) ℝ) :
    (modularMatrix (i + 1) k A B).submatrix (blockSuccEquiv i k) (blockSuccEquiv i k) =
      Matrix.fromBlocks (modularMatrix i k A B)
        (Matrix.of fun (p : Fin i × Fin k) (c : Fin k) ↦ B c p.2)
        (Matrix.of fun (c : Fin k) (p : Fin i × Fin k) ↦ B c p.2) A := by
  ext (p | c₁) (q | c₂)
  · simp [Matrix.fromBlocks, modularMatrix_apply, Fin.castSucc_inj]
  · have hlt : p.1.castSucc < Fin.last i := Fin.castSucc_lt_last p.1
    simp [Matrix.fromBlocks, modularMatrix_apply, hlt.ne, not_lt.mpr hlt.le]
  · have hlt : q.1.castSucc < Fin.last i := Fin.castSucc_lt_last q.1
    simp [Matrix.fromBlocks, modularMatrix_apply, hlt.ne', hlt]
  · simp [Matrix.fromBlocks, modularMatrix_apply]

/-- Schur-complement closure of `modularMatrix`: subtracting the rank-`k` outer product from the
top-left `(i × i)` block yields `modularMatrix i k (A - Bᵀ * A⁻¹ * B) (B - Bᵀ * A⁻¹ * B)`. -/
theorem modularMatrix_schurComplement_eq (i k : ℕ) (A B : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.IsSymm) :
    modularMatrix i k A B -
        (Matrix.of fun (p : Fin i × Fin k) (c : Fin k) ↦ B c p.2) * A⁻¹ *
          (Matrix.of fun (c : Fin k) (p : Fin i × Fin k) ↦ B c p.2) =
      modularMatrix i k (A - Bᵀ * A⁻¹ * B) (B - Bᵀ * A⁻¹ * B) := by
  have hmul : ∀ p q : Fin i × Fin k,
      ((Matrix.of fun (p : Fin i × Fin k) (c : Fin k) ↦ B c p.2) * A⁻¹ *
        (Matrix.of fun (c : Fin k) (p : Fin i × Fin k) ↦ B c p.2)) p q =
        (Bᵀ * A⁻¹ * B) p.2 q.2 := by
    intro p q; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  have hsymm : (Bᵀ * A⁻¹ * B).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hA.eq, Matrix.mul_assoc]
  ext p q
  simp only [Matrix.sub_apply, hmul, modularMatrix_apply]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact congrArg (B q.2 p.2 - ·) (congrFun (congrFun hsymm p.2) q.2).symm

/-- Positive definiteness of a `2 × 2` symmetric block matrix with positive-definite bottom-right
block is equivalent to positive definiteness of its Schur complement. -/
theorem posDef_fromBlocks₂₂_iff {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] (X : Matrix m m ℝ) (Y : Matrix m n ℝ)
    {Z : Matrix n n ℝ} (hZ : Z.PosDef) :
    (Matrix.fromBlocks X Y Yᵀ Z).PosDef ↔ (X - Y * Z⁻¹ * Yᵀ).PosDef := by
  classical
  have := Fintype.ofFinite m
  let _ : Invertible Z := hZ.isUnit.invertible
  have h1 : (Matrix.fromBlocks X Y Yᵀ Z).PosSemidef ↔ (X - Y * Z⁻¹ * Yᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.PosDef.fromBlocks₂₂ X Y hZ
  have h2 : IsUnit (Matrix.fromBlocks X Y Yᵀ Z) ↔ IsUnit (X - Y * Z⁻¹ * Yᵀ) := by
    simpa [Matrix.invOf_eq_nonsing_inv] using
      Matrix.isUnit_fromBlocks_iff_of_invertible₂₂ (A := X) (B := Y) (C := Yᵀ) (D := Z)
  exact ⟨fun h ↦ ((h1.mp h.posSemidef).posDef_iff_isUnit).mpr (h2.mp h.isUnit),
    fun h ↦ ((h1.mpr h.posSemidef).posDef_iff_isUnit).mpr (h2.mpr h.isUnit)⟩

private lemma posDef_submatrix_equiv {m n : Type*} (M : Matrix n n ℝ) (e : m ≃ n) :
    (M.submatrix e e).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by simpa using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩

/-- If `modularMatrix (i + 1) k A B` is positive definite, then its diagonal block `A` is positive
definite. -/
theorem modularMatrix_diag_posDef {i k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hM : (modularMatrix (i + 1) k A B).PosDef) : A.PosDef := by
  have hsub : A = (modularMatrix (i + 1) k A B).submatrix
      (fun c ↦ (Fin.last i, c)) (fun c ↦ (Fin.last i, c)) := by
    ext c₁ c₂; simp [modularMatrix_apply]
  rw [hsub]
  exact hM.submatrix fun c₁ c₂ h ↦ (Prod.mk.inj h).2

/-- If `modularMatrix (i + 1) k A B` is positive definite, then its Schur-complement modular matrix
`modularMatrix i k (A - Bᵀ * A⁻¹ * B) (B - Bᵀ * A⁻¹ * B)` is also positive definite. -/
theorem modularMatrix_schurComplement_posDef {i k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hM : (modularMatrix (i + 1) k A B).PosDef) :
    (modularMatrix i k (A - Bᵀ * A⁻¹ * B) (B - Bᵀ * A⁻¹ * B)).PosDef := by
  have hA : A.PosDef := modularMatrix_diag_posDef hM
  have hsub : ((modularMatrix (i + 1) k A B).submatrix
      (blockSuccEquiv i k) (blockSuccEquiv i k)).PosDef :=
    hM.submatrix (blockSuccEquiv i k).injective
  rw [modularMatrix_submatrix_blockSuccEquiv] at hsub
  have hschur : (modularMatrix i k A B -
      (Matrix.of fun (p : Fin i × Fin k) (c : Fin k) ↦ B c p.2) * A⁻¹ *
        (Matrix.of fun (c : Fin k) (p : Fin i × Fin k) ↦ B c p.2)).PosDef :=
    (posDef_fromBlocks₂₂_iff (modularMatrix i k A B)
      (Matrix.of fun (p : Fin i × Fin k) (c : Fin k) ↦ B c p.2) hA).mp hsub
  rwa [modularMatrix_schurComplement_eq i k A B (Matrix.isHermitian_iff_isSymm.mp hA.1)] at hschur

/-- Determinant recursion for `modularMatrix`:
`det (\mathcal{T}_{i+1}[A, B]) = det A * det (\mathcal{T}_i[A - Bᵀ A⁻¹ B, B - Bᵀ A⁻¹ B])`. -/
theorem modularMatrix_det (i k : ℕ) {A : Matrix (Fin k) (Fin k) ℝ} (B : Matrix (Fin k) (Fin k) ℝ)
    (hA : A.PosDef) :
    (modularMatrix (i + 1) k A B).det =
      A.det * (modularMatrix i k (A - Bᵀ * A⁻¹ * B) (B - Bᵀ * A⁻¹ * B)).det := by
  let _ : Invertible A := hA.isUnit.invertible
  let U : Matrix (Fin i × Fin k) (Fin k) ℝ := Matrix.of fun p c ↦ B c p.2
  rw [← Matrix.det_submatrix_equiv_self (blockSuccEquiv i k),
    modularMatrix_submatrix_blockSuccEquiv]
  change (Matrix.fromBlocks (modularMatrix i k A B) U Uᵀ A).det = _
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]
  exact congrArg (A.det * Matrix.det ·)
    (modularMatrix_schurComplement_eq i k A B (Matrix.isHermitian_iff_isSymm.mp hA.1))

/-- Non-diagonal benchmark sanity check: for `d = 2`, `k = 1`, `A = 2`, and `B = 1`, the correlated
block-Toeplitz matrix `modularMatrix 2 1 2 1` is positive definite with Schur complement `3 / 2`.
-/
theorem modularMatrix_two_one_benchmark :
    (modularMatrix 2 1 (2 : Matrix (Fin 1) (Fin 1) ℝ) 1).PosDef ∧
      (2 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (2 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * 1 =
        (3 / 2 : ℝ) • 1 := by
  have hA : (2 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.ofNat 2
  have h2_apply : ∀ a b : Fin 1, (2 : Matrix (Fin 1) (Fin 1) ℝ) a b = (2 : ℝ) := by
    intro a b; fin_cases a; fin_cases b; rfl
  have hschur : (2 : Matrix (Fin 1) (Fin 1) ℝ) -
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (2 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * 1 =
      (3 / 2 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j; rw [Matrix.inv_subsingleton]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.transpose_apply, Matrix.one_apply, ite_true, mul_one,
      Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, h2_apply]; norm_num
  refine ⟨?_, hschur⟩
  refine (posDef_submatrix_equiv _ (blockSuccEquiv 1 1)).mp ?_
  rw [modularMatrix_submatrix_blockSuccEquiv]
  refine (posDef_fromBlocks₂₂_iff _ _ hA).mpr ?_
  have heq : modularMatrix 1 1 2 1 -
      (Matrix.of fun (p : Fin 1 × Fin 1) (c : Fin 1) ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) c p.2) *
        (2 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
        (Matrix.of fun (p : Fin 1 × Fin 1) (c : Fin 1) ↦
          (1 : Matrix (Fin 1) (Fin 1) ℝ) c p.2)ᵀ = (3 / 2 : ℝ) • 1 := by
    ext p q; fin_cases p; fin_cases q
    simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true,
      mul_one, Matrix.inv_subsingleton, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      modularMatrix_apply, h2_apply]; norm_num
  rw [heq]; exact Matrix.PosDef.one.smul (by norm_num)

end ModularMatrix

/-! ### 2. Schur-complement Gaussian self-similarity -/

section GaussianSelfSimilarity

/-- **Schur-complement Gaussian self-similarity**: marginalizing out the last block of a centered
modular multivariate Gaussian with precision matrix `\mathcal{T}_{i+1}[A, B]` yields a centered
modular multivariate Gaussian with precision matrix
`\mathcal{T}_i[A - Bᵀ A⁻¹ B, B - Bᵀ A⁻¹ B]`. -/
theorem modular_gaussian_marginal (i k : ℕ) (A B : Matrix (Fin k) (Fin k) ℝ)
    (hM : (modularMatrix (i + 1) k A B).PosDef) :
    let M' := modularMatrix i k (A - Bᵀ * A⁻¹ * B) (B - Bᵀ * A⁻¹ * B)
    M'.PosDef ∧
      (ProbabilityTheory.multivariateGaussian 0 (modularMatrix (i + 1) k A B)⁻¹).map
        (fun x : EuclideanSpace ℝ (Fin (i + 1) × Fin k) ↦
          WithLp.toLp 2 (fun p : Fin i × Fin k ↦ x (p.1.castSucc, p.2))) =
        ProbabilityTheory.multivariateGaussian 0 M'⁻¹ := by
  intro M'
  have hM' : M'.PosDef := modularMatrix_schurComplement_posDef hM
  refine ⟨hM', ?_⟩
  have hA : A.PosDef := modularMatrix_diag_posDef hM
  let _ : Invertible A := hA.isUnit.invertible
  let _ : Invertible M' := hM'.isUnit.invertible
  let U : Matrix (Fin i × Fin k) (Fin k) ℝ := Matrix.of fun p c ↦ B c p.2
  have hschur_eq : modularMatrix i k A B - U * ⅟A * Uᵀ = M' := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact modularMatrix_schurComplement_eq i k A B (Matrix.isHermitian_iff_isSymm.mp hA.1)
  have hschur_inv : (modularMatrix i k A B - U * A⁻¹ * Uᵀ)⁻¹ = M'⁻¹ :=
    congrArg Inv.inv (by simpa [Matrix.invOf_eq_nonsing_inv] using hschur_eq)
  let _ : Invertible (modularMatrix i k A B - U * ⅟A * Uᵀ) :=
    Invertible.copy ‹Invertible M'› _ hschur_eq
  let _ : Invertible (Matrix.fromBlocks (modularMatrix i k A B) U Uᵀ A) :=
    Matrix.fromBlocks₂₂Invertible (modularMatrix i k A B) U Uᵀ A
  have hinv_blk := Matrix.invOf_fromBlocks₂₂_eq (modularMatrix i k A B) U Uᵀ A
  have hcov : (modularMatrix (i + 1) k A B)⁻¹.submatrix
      (fun p : Fin i × Fin k ↦ (p.1.castSucc, p.2))
      (fun p : Fin i × Fin k ↦ (p.1.castSucc, p.2)) = M'⁻¹ := by
    have hcomp : (fun p : Fin i × Fin k ↦ (p.1.castSucc, p.2)) =
        (blockSuccEquiv i k) ∘ Sum.inl := rfl
    rw [hcomp, ← Matrix.submatrix_submatrix,
      ← Matrix.inv_submatrix_equiv (modularMatrix (i + 1) k A B)
        (blockSuccEquiv i k) (blockSuccEquiv i k),
      modularMatrix_submatrix_blockSuccEquiv]
    change ((Matrix.fromBlocks (modularMatrix i k A B) U Uᵀ A)⁻¹).submatrix Sum.inl Sum.inl = M'⁻¹
    rw [← Matrix.invOf_eq_nonsing_inv, hinv_blk]
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.invOf_eq_nonsing_inv]
    exact congrFun (congrFun hschur_inv p) q
  have hmap := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin (i + 1) × Fin k)) hM.inv.posSemidef
    (fun p : Fin i × Fin k ↦ (p.1.castSucc, p.2))
  have hmean : WithLp.toLp 2 (fun p : Fin i × Fin k ↦
      (0 : EuclideanSpace ℝ (Fin (i + 1) × Fin k)) (p.1.castSucc, p.2)) = 0 := by ext p; rfl
  rw [hmap, hmean, hcov]

end GaussianSelfSimilarity

/-! ### 3. Gaussian exponential tilting and escort renormalization -/

section GaussianTiltingAndRenorm

private lemma two_nsmul_eq {α : Type*} (P : Matrix α α ℝ) : (2 : ℕ) • P = (2 : ℝ) • P :=
  (Nat.cast_smul_eq_nsmul ℝ 2 P).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_smul (c : ℝ) (P : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (c • P).toEuclideanLin x = c • P.toEuclideanLin x := by
  ext j
  simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma gaussian_norm_const_eq {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * ((2 • P)⁻¹).det ^ ((1 : ℝ) / 2) =
      Real.pi ^ ((Fintype.card ι : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2) := by
  have hdetP : 0 < P.det := hP.det_pos
  have hnonneg : 0 ≤ (2 : ℝ) ^ Fintype.card ι * P.det :=
    mul_nonneg (pow_nonneg two_pos.le _) hdetP.le
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', two_nsmul_eq P, Matrix.det_smul,
    Real.inv_rpow hnonneg, ← Real.rpow_neg hnonneg,
    Real.mul_rpow (pow_nonneg two_pos.le _) hdetP.le,
    Real.mul_rpow two_pos.le Real.pi_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  have hpow2 : (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) * -((1 : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add two_pos]
    have : (Fintype.card ι : ℝ) / 2 + (Fintype.card ι : ℝ) * -((1 : ℝ) / 2) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hneg1 : -((1 : ℝ) / 2) = -(1 : ℝ) / 2 := by ring
  calc (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
        ((2 : ℝ) ^ ((Fintype.card ι : ℝ) * -((1 : ℝ) / 2)) * P.det ^ (-((1 : ℝ) / 2)))
      = ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) *
          (2 : ℝ) ^ ((Fintype.card ι : ℝ) * -((1 : ℝ) / 2))) *
          (Real.pi ^ ((Fintype.card ι : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)) := by rw [hneg1]; ring
    _ = Real.pi ^ ((Fintype.card ι : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2) := by rw [hpow2, one_mul]

private lemma inv_gaussian_Z₀_eq {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) =
      ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2))⁻¹ := by
  rw [mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg hS.det_pos.le]
  congr 1 <;> congr 1 <;> ring

private lemma gaussian_quad_form_eq {P : Matrix ι ι ℝ} (hP : P.PosDef) (x : EuclideanSpace ℝ ι) :
    -⟪x - 0, ((2 • P)⁻¹)⁻¹.toEuclideanLin (x - 0)⟫ / 2 = -⟪x, P.toEuclideanLin x⟫ := by
  let _ : Invertible (2 • P) := (hP.smul two_pos).isUnit.invertible
  rw [sub_zero, Matrix.inv_inv_of_invertible (2 • P), two_nsmul_eq P,
    toEuclideanLin_smul 2 P x, inner_smul_right]; ring

private lemma tilted_volume_neg_inner_aux {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-⟪x, P.toEuclideanLin x⟫)) volume ∧
      (∫ x : EuclideanSpace ℝ ι, Real.exp (-⟪x, P.toEuclideanLin x⟫) ∂volume =
        Real.pi ^ ((Fintype.card ι : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)) ∧
      (volume : Measure (EuclideanSpace ℝ ι)).tilted (fun x ↦ -⟪x, P.toEuclideanLin x⟫) =
        ProbabilityTheory.multivariateGaussian 0 (2 • P)⁻¹ := by
  have hS : (2 • P)⁻¹.PosDef := (hP.smul two_pos).inv
  let S : Matrix ι ι ℝ := (2 • P)⁻¹
  let Z₀ : ℝ := (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)
  have hZ₀_pos : 0 < Z₀ := by have := hS.det_pos; positivity
  have hpdf_int : Integrable (TauCeti.Probability.multivariateGaussianPDFReal 0 S) volume := by
    refine (Measure.integrable_toReal_rnDeriv
      (μ := ProbabilityTheory.multivariateGaussian 0 S) (ν := volume)).congr ?_
    filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian hS 0] with x hx
    rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF]
  have hpdf_int_eq : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal 0 S x ∂volume = 1 := by
    have h1 := Measure.integral_toReal_rnDeriv
      (InformationTheory.multivariateGaussian_absolutelyContinuous_volume 0 hS)
    rw [probReal_univ] at h1; rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian hS 0] with x hx
    rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF]
  have hexp_eq :
      (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-⟪x, P.toEuclideanLin x⟫)) =
        fun x ↦ Z₀ * TauCeti.Probability.multivariateGaussianPDFReal 0 S x := funext fun x ↦ by
    rw [← gaussian_quad_form_eq hP x, TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only; rw [inv_gaussian_Z₀_eq hS, ← mul_assoc, mul_inv_cancel₀ hZ₀_pos.ne', one_mul]
  have hZ₀_eq : ∫ x : EuclideanSpace ℝ ι, Real.exp (-⟪x, P.toEuclideanLin x⟫) ∂volume = Z₀ := by
    rw [hexp_eq, integral_const_mul, hpdf_int_eq, mul_one]
  refine ⟨hexp_eq ▸ hpdf_int.const_mul Z₀, hZ₀_eq.trans (gaussian_norm_const_eq hP), ?_⟩
  rw [Measure.tilted, hZ₀_eq, TauCeti.Probability.multivariateGaussian_eq_withDensity hS]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; rw [gaussian_quad_form_eq hP x, inv_gaussian_Z₀_eq hS, div_eq_inv_mul]

/-- Integrability of `x ↦ exp (-⟪x, P x⟫)` with respect to Lebesgue measure for `P.PosDef`. -/
theorem integrable_exp_neg_inner_toEuclideanLin {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-⟪x, P.toEuclideanLin x⟫)) volume :=
  (tilted_volume_neg_inner_aux hP).1

/-- Closed-form Gaussian integral `∫ exp (-⟪x, P x⟫) dx = π^(n/2) (det P)^(-1/2)` for `P.PosDef`.
-/
theorem integral_exp_neg_inner_toEuclideanLin {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∫ x : EuclideanSpace ℝ ι, Real.exp (-⟪x, P.toEuclideanLin x⟫) ∂volume =
      Real.pi ^ ((Fintype.card ι : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2) :=
  (tilted_volume_neg_inner_aux hP).2.1

/-- Exponentially tilting Lebesgue measure by `-⟪x, P x⟫` produces
`multivariateGaussian 0 (2 • P)⁻¹`. -/
theorem tilted_volume_neg_inner_toEuclideanLin {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    (volume : Measure (EuclideanSpace ℝ ι)).tilted (fun x ↦ -⟪x, P.toEuclideanLin x⟫) =
      ProbabilityTheory.multivariateGaussian 0 (2 • P)⁻¹ :=
  (tilted_volume_neg_inner_aux hP).2.2

private lemma rnDeriv_rpow_multivariateGaussian_ae {P : Matrix ι ι ℝ} (hP : P.PosDef) (r : ℝ) :
    let Z_P := Real.pi ^ ((Fintype.card ι : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)
    ∀ᵐ x : EuclideanSpace ℝ ι ∂volume,
      (((ProbabilityTheory.multivariateGaussian 0 (2 • P)⁻¹).rnDeriv volume x).toReal) ^ r =
        (Z_P⁻¹) ^ r * Real.exp (-⟪x, (r • P).toEuclideanLin x⟫) := by
  intro Z_P
  have hS : (2 • P)⁻¹.PosDef := (hP.smul two_pos).inv
  have hdetP : 0 < P.det := hP.det_pos
  have hZ_P_pos : 0 < Z_P := by positivity
  have hc_eq :
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (2 • P)⁻¹.det ^ (-(1 : ℝ) / 2) = Z_P⁻¹ :=
    (inv_gaussian_Z₀_eq hS).trans (congrArg Inv.inv (gaussian_norm_const_eq hP))
  filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian hS 0] with x hx
  rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [gaussian_quad_form_eq hP x, hc_eq,
    Real.mul_rpow (inv_nonneg.mpr hZ_P_pos.le) (Real.exp_nonneg _),
    ← Real.exp_mul, toEuclideanLin_smul r P x, inner_smul_right]; ring_nf

/-- Integrability of the `r`-th power of the Gaussian Lebesgue density for `P.PosDef` and `r > 0`.
-/
theorem integrable_rnDeriv_rpow_multivariateGaussian {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      (((ProbabilityTheory.multivariateGaussian 0 (2 • P)⁻¹).rnDeriv volume x).toReal) ^ r)
      volume := by
  let Z_P := Real.pi ^ ((Fintype.card ι : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)
  refine ((integrable_exp_neg_inner_toEuclideanLin (hP.smul hr)).const_mul ((Z_P⁻¹) ^ r)).congr ?_
  filter_upwards [rnDeriv_rpow_multivariateGaussian_ae hP r] with x hx
  exact hx.symm

/-- Closed-form escort normalization constant `renormalizeZ` of `multivariateGaussian 0 (2 • P)⁻¹`
relative to Lebesgue measure for exponent `r > 0`. -/
theorem renormalizeZ_volume_multivariateGaussian {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {r : ℝ} (hr : 0 < r) :
    renormalizeZ volume (ProbabilityTheory.multivariateGaussian 0 (2 • P)⁻¹) r =
      Real.pi ^ ((Fintype.card ι : ℝ) * (1 - r) / 2) *
        r ^ (-(Fintype.card ι : ℝ) / 2) * P.det ^ ((r - 1) / 2) := by
  let Z_P := Real.pi ^ ((Fintype.card ι : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)
  have hdetP : 0 < P.det := hP.det_pos
  have hZ_P_pos : 0 < Z_P := by positivity
  rw [renormalizeZ_def]
  have hint_eq : (∫ x : EuclideanSpace ℝ ι,
      (((ProbabilityTheory.multivariateGaussian 0 (2 • P)⁻¹).rnDeriv volume x).toReal) ^ r
      ∂volume) = (Z_P⁻¹) ^ r *
        ∫ x : EuclideanSpace ℝ ι, Real.exp (-⟪x, (r • P).toEuclideanLin x⟫) ∂volume := by
    rw [← integral_const_mul]; exact integral_congr_ae (rnDeriv_rpow_multivariateGaussian_ae hP r)
  rw [hint_eq, integral_exp_neg_inner_toEuclideanLin (hP.smul hr)]
  dsimp only [Z_P]
  rw [Matrix.det_smul, Real.mul_rpow (pow_nonneg hr.le _) hdetP.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le, Real.inv_rpow hZ_P_pos.le,
    ← Real.rpow_neg hZ_P_pos.le,
    Real.mul_rpow (Real.rpow_nonneg Real.pi_pos.le _) (Real.rpow_nonneg hdetP.le _),
    ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul hdetP.le]
  have hpi : Real.pi ^ ((Fintype.card ι : ℝ) / 2 * -r) * Real.pi ^ ((Fintype.card ι : ℝ) / 2) =
      Real.pi ^ ((Fintype.card ι : ℝ) * (1 - r) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
  have hdet : P.det ^ (-(1 : ℝ) / 2 * -r) * P.det ^ (-(1 : ℝ) / 2) = P.det ^ ((r - 1) / 2) := by
    rw [← Real.rpow_add hdetP]; congr 1; ring
  have hrpow : (r : ℝ) ^ ((Fintype.card ι : ℝ) * (-(1 : ℝ) / 2)) =
      r ^ (-(Fintype.card ι : ℝ) / 2) := by congr 1; ring
  rw [← hpi, ← hdet, ← hrpow]; ring

/-- Escort renormalization of `multivariateGaussian 0 (2 • P)⁻¹` with exponent `r > 0` scales the
precision matrix `P` by `r`, yielding `multivariateGaussian 0 (2 • (r • P))⁻¹`. -/
theorem renormalizeMeasure_volume_multivariateGaussian {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {r : ℝ} (hr : 0 < r) :
    renormalizeMeasure volume (ProbabilityTheory.multivariateGaussian 0 (2 • P)⁻¹) r =
      ProbabilityTheory.multivariateGaussian 0 (2 • (r • P))⁻¹ := by
  let Z_P := Real.pi ^ ((Fintype.card ι : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)
  have hdetP : 0 < P.det := hP.det_pos
  have hZ_P_pos : 0 < Z_P := by positivity
  have hZ_pow_pos : 0 < (Z_P⁻¹) ^ r := Real.rpow_pos_of_pos (inv_pos.mpr hZ_P_pos) r
  have hZ_eq : renormalizeZ volume (ProbabilityTheory.multivariateGaussian 0 (2 • P)⁻¹) r =
      (Z_P⁻¹) ^ r *
        ∫ x : EuclideanSpace ℝ ι, Real.exp (-⟪x, (r • P).toEuclideanLin x⟫) ∂volume := by
    rw [renormalizeZ_def, ← integral_const_mul]
    exact integral_congr_ae (rnDeriv_rpow_multivariateGaussian_ae hP r)
  rw [renormalizeMeasure_def, ← tilted_volume_neg_inner_toEuclideanLin (hP.smul hr),
    Measure.tilted, hZ_eq]
  refine withDensity_congr_ae ?_
  filter_upwards [rnDeriv_rpow_multivariateGaussian_ae hP r] with x hx
  rw [hx, mul_div_mul_left _ _ hZ_pow_pos.ne']

end GaussianTiltingAndRenorm

/-! ### 4. Quadratic modular hierarchy and parameter flow -/

section ParameterFlow

/-- `d`-level block-decimation hierarchy on `EuclideanSpace ℝ (Fin (d - i) × Fin k)` with
Lebesgue reference measures and trailing-block projections `T_i`. -/
@[reducible]
def quadraticModularHierarchy (d k : ℕ) [NeZero d] : HierarchicalSystem d where
  space i := EuclideanSpace ℝ (Fin (d - i.1) × Fin k)
  instMeasurableSpace _ := inferInstance
  refMeasure _ := MeasureTheory.volume
  instSigmaFinite _ := inferInstance
  map i _ x :=
    WithLp.toLp 2 (fun p : Fin (d - (i + 1)) × Fin k ↦ x (⟨p.1.1, by simp; omega⟩, p.2))
  measurable_map _ _ := (by fun_prop : Continuous fun x :
      EuclideanSpace ℝ (Fin (d - _) × Fin k) ↦
      WithLp.toLp 2 (fun p : Fin (d - _) × Fin k ↦ x (⟨p.1.1, by simp; omega⟩, p.2))).measurable

@[simp]
theorem quadraticModularHierarchy_space (d k : ℕ) [NeZero d] (i : Fin d) :
    (quadraticModularHierarchy d k).space i = EuclideanSpace ℝ (Fin (d - i.1) × Fin k) := rfl

@[simp]
theorem quadraticModularHierarchy_refMeasure (d k : ℕ) [NeZero d] (i : Fin d) :
    (quadraticModularHierarchy d k).refMeasure i =
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin (d - i.1) × Fin k))) := rfl

@[simp]
theorem quadraticModularHierarchy_map (d k : ℕ) [NeZero d] (i : ℕ) (hi : i + 1 < d)
    (x : EuclideanSpace ℝ (Fin (d - i) × Fin k)) :
    (quadraticModularHierarchy d k).map i hi x =
      WithLp.toLp 2 (fun p : Fin (d - (i + 1)) × Fin k ↦ x (⟨p.1.1, by omega⟩, p.2)) := rfl

private lemma neZero_volume_euclideanSpace (ι : Type*) [Fintype ι] :
    NeZero (volume : Measure (EuclideanSpace ℝ ι)) := by
  refine ⟨fun h0 ↦ (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ?_⟩
  rw [← measure_univ (μ := stdGaussian (EuclideanSpace ℝ ι)),
    TauCeti.Probability.stdGaussian_eq_withDensity, h0]; simp

instance instNeZeroRefMeasureQuadraticModularHierarchy (d k : ℕ) [NeZero d]
    (i : Fin d) : NeZero ((quadraticModularHierarchy d k).refMeasure i) :=
  neZero_volume_euclideanSpace (Fin (d - i.1) × Fin k)

instance instStandardBorelSpaceQuadraticModularHierarchy (d k : ℕ) [NeZero d]
    (i : Fin d) : StandardBorelSpace ((quadraticModularHierarchy d k).space i) :=
  inferInstanceAs (StandardBorelSpace (EuclideanSpace ℝ (Fin (d - i.1) × Fin k)))

instance instNonemptyQuadraticModularHierarchy (d k : ℕ) [NeZero d]
    (i : Fin d) : Nonempty ((quadraticModularHierarchy d k).space i) :=
  inferInstanceAs (Nonempty (EuclideanSpace ℝ (Fin (d - i.1) × Fin k)))

/-- Quadratic modular loss function `L(x) = xᵀ \mathcal{T}_d[A, B] x` on the finest level of
`quadraticModularHierarchy d k`. -/
def quadraticModularLoss (d k : ℕ) [NeZero d]
    (A B : Matrix (Fin k) (Fin k) ℝ) :
    (quadraticModularHierarchy d k).space ⟨0, NeZero.pos d⟩ → ℝ :=
  fun x : EuclideanSpace ℝ (Fin (d - 0) × Fin k) ↦
    ⟪x, (modularMatrix d k A B).toEuclideanLin x⟫

/-- Definitional unfolding of `quadraticModularLoss`. -/
theorem quadraticModularLoss_def (d k : ℕ) [NeZero d]
    (A B : Matrix (Fin k) (Fin k) ℝ) :
    quadraticModularLoss d k A B =
      fun x : EuclideanSpace ℝ (Fin (d - 0) × Fin k) ↦
        ⟪x, (modularMatrix d k A B).toEuclideanLin x⟫ :=
  rfl

/-- Pointwise evaluation of `quadraticModularLoss` on `EuclideanSpace ℝ (Fin (d - 0) × Fin k)`. -/
@[simp, grind =]
theorem quadraticModularLoss_apply (d k : ℕ) [NeZero d]
    (A B : Matrix (Fin k) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin (d - 0) × Fin k)) :
    quadraticModularLoss d k A B x = ⟪x, (modularMatrix d k A B).toEuclideanLin x⟫ :=
  rfl

/-- Schur-complement block recurrence `(A_n, B_n)` for modular precision matrices. -/
def schurBlocks {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    ℕ → Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ
  | 0 => (A, B)
  | n + 1 =>
    let p := schurBlocks A B n
    (p.1 - p.2ᵀ * p.1⁻¹ * p.2, p.2 - p.2ᵀ * p.1⁻¹ * p.2)

@[simp, grind =]
theorem schurBlocks_zero {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    schurBlocks A B 0 = (A, B) := rfl

@[simp, grind =]
theorem schurBlocks_succ {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) (n : ℕ) :
    schurBlocks A B (n + 1) =
      let p := schurBlocks A B n
      (p.1 - p.2ᵀ * p.1⁻¹ * p.2, p.2 - p.2ᵀ * p.1⁻¹ * p.2) := rfl

/-- If `modularMatrix d k A B` is positive definite, then at every level `i < d` the reduced
modular matrix `modularMatrix (d - i) k (schurBlocks A B i).1 (schurBlocks A B i).2` is positive
definite. -/
theorem posDef_modularMatrix_schurBlocks {d k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hQ : (modularMatrix d k A B).PosDef) :
    ∀ (i : ℕ), i < d →
      (modularMatrix (d - i) k (schurBlocks A B i).1 (schurBlocks A B i).2).PosDef
  | 0, _ => by simpa using hQ
  | i + 1, hi => by
    have ih := posDef_modularMatrix_schurBlocks hQ i (Nat.lt_of_succ_lt hi)
    have h_eq : d - i = (d - (i + 1)) + 1 := by omega
    let e : Fin ((d - (i + 1)) + 1) × Fin k ≃ Fin (d - i) × Fin k :=
      Equiv.prodCongr (finCongr h_eq.symm) (Equiv.refl (Fin k))
    have hsub : (modularMatrix (d - i) k (schurBlocks A B i).1 (schurBlocks A B i).2).submatrix
        e e =
        modularMatrix ((d - (i + 1)) + 1) k (schurBlocks A B i).1 (schurBlocks A B i).2 := by
      ext p q; simp [e, modularMatrix_apply, Fin.ext_iff]
    have hpos_succ : (modularMatrix ((d - (i + 1)) + 1) k
        (schurBlocks A B i).1 (schurBlocks A B i).2).PosDef := by
      rw [← hsub]; exact ih.submatrix e.injective
    simpa [schurBlocks_succ] using modularMatrix_schurComplement_posDef hpos_succ

/-- If `modularMatrix d k A B` is positive definite, then every Schur-reduced diagonal block
`(schurBlocks A B i).1` (`i < d`) is positive definite. -/
theorem posDef_schurBlocks_fst {d k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hQ : (modularMatrix d k A B).PosDef) (i : ℕ) (hi : i < d) :
    (schurBlocks A B i).1.PosDef := by
  have hm := posDef_modularMatrix_schurBlocks hQ i hi
  have h_eq : d - i = (d - i - 1) + 1 := by omega
  let e : Fin ((d - i - 1) + 1) × Fin k ≃ Fin (d - i) × Fin k :=
    Equiv.prodCongr (finCongr h_eq.symm) (Equiv.refl (Fin k))
  have hsub : (modularMatrix (d - i) k (schurBlocks A B i).1 (schurBlocks A B i).2).submatrix
      e e =
      modularMatrix ((d - i - 1) + 1) k (schurBlocks A B i).1 (schurBlocks A B i).2 := by
    ext p q; simp [e, modularMatrix_apply, Fin.ext_iff]
  have hpos_succ : (modularMatrix ((d - i - 1) + 1) k
      (schurBlocks A B i).1 (schurBlocks A B i).2).PosDef := by
    rw [← hsub]; exact hm.submatrix e.injective
  exact modularMatrix_diag_posDef hpos_succ

private lemma schurBlocks_smul {k : ℕ} {c : ℝ} (hc : c ≠ 0) {A : Matrix (Fin k) (Fin k) ℝ}
    (B : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) :
    (c • A) - (c • B)ᵀ * (c • A)⁻¹ * (c • B) = c • (A - Bᵀ * A⁻¹ * B) ∧
      (c • B) - (c • B)ᵀ * (c • A)⁻¹ * (c • B) = c • (B - Bᵀ * A⁻¹ * B) := by
  have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  have hterm : (c • B)ᵀ * (c • A)⁻¹ * (c • B) = c • (Bᵀ * A⁻¹ * B) := by
    simp only [Matrix.transpose_smul, hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hc, mul_one]
  exact ⟨by rw [hterm, smul_sub], by rw [hterm, smul_sub]⟩

private lemma map_quadraticModularHierarchy_multivariateGaussian (d k : ℕ) [NeZero d]
    (i : ℕ) (hi : i + 1 < d) {A' B' : Matrix (Fin k) (Fin k) ℝ}
    (hM : (modularMatrix (d - i) k A' B').PosDef) :
    (ProbabilityTheory.multivariateGaussian 0 (modularMatrix (d - i) k A' B')⁻¹).map
      ((quadraticModularHierarchy d k).map i hi) =
      ProbabilityTheory.multivariateGaussian 0
        (modularMatrix (d - (i + 1)) k (A' - B'ᵀ * A'⁻¹ * B') (B' - B'ᵀ * A'⁻¹ * B'))⁻¹ := by
  let n := d - (i + 1)
  have h_eq : d - i = n + 1 := by omega
  let e : Fin (n + 1) × Fin k ≃ Fin (d - i) × Fin k :=
    Equiv.prodCongr (finCongr h_eq.symm) (Equiv.refl (Fin k))
  let reidx : EuclideanSpace ℝ (Fin (d - i) × Fin k) → EuclideanSpace ℝ (Fin (n + 1) × Fin k) :=
    fun x ↦ WithLp.toLp 2 (fun q ↦ x (e q))
  have hreidx_meas : Measurable reidx := (by fun_prop : Continuous reidx).measurable
  let dec : EuclideanSpace ℝ (Fin (n + 1) × Fin k) → EuclideanSpace ℝ (Fin n × Fin k) :=
    fun y ↦ WithLp.toLp 2 (fun p ↦ y (p.1.castSucc, p.2))
  have hdec_meas : Measurable dec := (by fun_prop : Continuous dec).measurable
  have hmap_fn : (fun x : EuclideanSpace ℝ (Fin (d - i) × Fin k) ↦
      WithLp.toLp 2 (fun p : Fin (d - (i + 1)) × Fin k ↦ x (⟨p.1.1, by omega⟩, p.2))) =
      dec ∘ reidx := by
    ext x p
    have he_p : e (p.1.castSucc, p.2) = (⟨p.1.1, by omega⟩, p.2) := by ext <;> rfl
    simp [dec, reidx, he_p]
  have hsub : (modularMatrix (d - i) k A' B').submatrix e e = modularMatrix (n + 1) k A' B' := by
    ext p q; simp [e, modularMatrix_apply, Fin.ext_iff]
  have hsub_inv : (modularMatrix (d - i) k A' B')⁻¹.submatrix e e =
      (modularMatrix (n + 1) k A' B')⁻¹ := by rw [← Matrix.inv_submatrix_equiv, hsub]
  have hpos_succ : (modularMatrix (n + 1) k A' B').PosDef := by
    rw [← hsub]; exact hM.submatrix e.injective
  have hmap1 := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin (d - i) × Fin k)) hM.inv.posSemidef e
  have hmean1 : WithLp.toLp 2 (fun q : Fin (n + 1) × Fin k ↦
      (0 : EuclideanSpace ℝ (Fin (d - i) × Fin k)) (e q)) = 0 := by ext q; rfl
  change Measure.map (fun x : EuclideanSpace ℝ (Fin (d - i) × Fin k) ↦
    WithLp.toLp 2 (fun p : Fin (d - (i + 1)) × Fin k ↦ x (⟨p.1.1, by omega⟩, p.2))) _ = _
  rw [hmap_fn, ← Measure.map_map hdec_meas hreidx_meas]
  change ((ProbabilityTheory.multivariateGaussian 0 (modularMatrix (d - i) k A' B')⁻¹).map
    reidx).map dec = _
  rw [hmap1, hmean1, hsub_inv]
  exact (modular_gaussian_marginal n k A' B' hpos_succ).2

private lemma pushforward_step_eq (d k : ℕ) [NeZero d]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {lam : ℝ} (hlam : 0 < lam)
    (i : ℕ) (hi : i + 1 < d) :
    (ProbabilityTheory.multivariateGaussian 0
      (2 • ((lam / accumWeight σ i (Nat.lt_of_succ_lt hi)) •
        modularMatrix (d - i) k (schurBlocks A B i).1 (schurBlocks A B i).2))⁻¹).map
      ((quadraticModularHierarchy d k).map i hi) =
      ProbabilityTheory.multivariateGaussian 0
        (2 • ((lam / accumWeight σ i (Nat.lt_of_succ_lt hi)) •
          modularMatrix (d - (i + 1)) k
            (schurBlocks A B (i + 1)).1 (schurBlocks A B (i + 1)).2))⁻¹ := by
  have hi' : i < d := Nat.lt_of_succ_lt hi
  let Mi := modularMatrix (d - i) k (schurBlocks A B i).1 (schurBlocks A B i).2
  let ci := lam / accumWeight σ i hi'
  have hci_pos : 0 < ci := div_pos hlam (accumWeight_pos hσ i hi')
  have hMi_pos : Mi.PosDef := posDef_modularMatrix_schurBlocks hQ i hi'
  have hAi_pos : (schurBlocks A B i).1.PosDef := posDef_schurBlocks_fst hQ i hi'
  let s := (2 : ℝ) * ci
  have hs_pos : 0 < s := mul_pos two_pos hci_pos
  have hscale : 2 • (ci • Mi) = modularMatrix (d - i) k
      (s • (schurBlocks A B i).1) (s • (schurBlocks A B i).2) := by
    rw [two_nsmul_eq, smul_smul, modularMatrix_smul]
  have hschur := schurBlocks_smul hs_pos.ne' (schurBlocks A B i).2 hAi_pos
  have hsM_pos : (modularMatrix (d - i) k
      (s • (schurBlocks A B i).1) (s • (schurBlocks A B i).2)).PosDef := by
    rw [← hscale, two_nsmul_eq, smul_smul]; exact hMi_pos.smul hs_pos
  change (ProbabilityTheory.multivariateGaussian 0 (2 • (ci • Mi))⁻¹).map
    ((quadraticModularHierarchy d k).map i hi) = _
  rw [hscale, map_quadraticModularHierarchy_multivariateGaussian d k i hi hsM_pos,
    hschur.1, hschur.2, ← modularMatrix_smul, ← smul_smul, ← two_nsmul_eq]
  rfl

private lemma forward_flow_aux (d k : ℕ) [NeZero d]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {lam : ℝ} (hlam : 0 < lam) :
    (Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * quadraticModularLoss d k A B x))
      ((quadraticModularHierarchy d k).refMeasure ⟨0, NeZero.pos d⟩)) ∧
    (∀ (i : ℕ) (hi : i < d),
      forwardDist (quadraticModularHierarchy d k) (quadraticModularLoss d k A B) σ lam i hi =
        ProbabilityTheory.multivariateGaussian 0
          (2 • ((lam / accumWeight σ i hi) •
            modularMatrix (d - i) k (schurBlocks A B i).1 (schurBlocks A B i).2))⁻¹) ∧
    (∀ (i : ℕ) (hi : i + 1 < d),
      forwardPushforward (quadraticModularHierarchy d k) (quadraticModularLoss d k A B)
        σ lam i hi =
        ProbabilityTheory.multivariateGaussian 0
          (2 • ((lam / accumWeight σ i (Nat.lt_of_succ_lt hi)) •
            modularMatrix (d - (i + 1)) k
              (schurBlocks A B (i + 1)).1 (schurBlocks A B (i + 1)).2))⁻¹) := by
  have h0 : 0 < d := NeZero.pos d
  have hc0_pos : 0 < lam / σ ⟨0, h0⟩ := div_pos hlam (hσ ⟨0, h0⟩)
  have hquad0 : (fun x : EuclideanSpace ℝ (Fin (d - 0) × Fin k) ↦
      -(lam / σ ⟨0, h0⟩) * quadraticModularLoss d k A B x) =
      fun x ↦ -⟪x, ((lam / σ ⟨0, h0⟩) • modularMatrix d k A B).toEuclideanLin x⟫ := by
    ext x; rw [quadraticModularLoss_apply, toEuclideanLin_smul, inner_smul_right]; ring
  have hexp0 : (fun x : EuclideanSpace ℝ (Fin (d - 0) × Fin k) ↦
      Real.exp (-(lam / σ ⟨0, h0⟩) * quadraticModularLoss d k A B x)) =
      fun x ↦ Real.exp (-⟪x, ((lam / σ ⟨0, h0⟩) • modularMatrix d k A B).toEuclideanLin x⟫) :=
    funext fun x ↦ congrArg Real.exp (congrFun hquad0 x)
  have hint0 : Integrable
      (fun x ↦ Real.exp (-(lam / σ ⟨0, h0⟩) * quadraticModularLoss d k A B x))
      ((quadraticModularHierarchy d k).refMeasure ⟨0, h0⟩) := by
    change Integrable (fun x : EuclideanSpace ℝ (Fin (d - 0) × Fin k) ↦
      Real.exp (-(lam / σ ⟨0, h0⟩) * quadraticModularLoss d k A B x)) volume
    rw [hexp0]; exact integrable_exp_neg_inner_toEuclideanLin (hQ.smul hc0_pos)
  have hdist : ∀ (i : ℕ) (hi : i < d),
      forwardDist (quadraticModularHierarchy d k) (quadraticModularLoss d k A B) σ lam i hi =
        ProbabilityTheory.multivariateGaussian 0
          (2 • ((lam / accumWeight σ i hi) •
            modularMatrix (d - i) k (schurBlocks A B i).1 (schurBlocks A B i).2))⁻¹ := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [forwardDist_zero, accumWeight_zero]
      change ((volume : Measure (EuclideanSpace ℝ (Fin (d - 0) × Fin k))).tilted
        (fun x ↦ -(lam / σ ⟨0, h0⟩) * quadraticModularLoss d k A B x)) = _
      rw [hquad0, tilted_volume_neg_inner_toEuclideanLin (hQ.smul hc0_pos)]
      rfl
    | succ i ih =>
      intro hi
      have hi' : i < d := Nat.lt_of_succ_lt hi
      have hpush : forwardPushforward (quadraticModularHierarchy d k)
          (quadraticModularLoss d k A B) σ lam i hi =
          ProbabilityTheory.multivariateGaussian 0
            (2 • ((lam / accumWeight σ i hi') •
              modularMatrix (d - (i + 1)) k
                (schurBlocks A B (i + 1)).1 (schurBlocks A B (i + 1)).2))⁻¹ := by
        rw [forwardPushforward_def, ih hi']; exact pushforward_step_eq d k hQ hσ hlam i hi
      let r := accumWeight σ i hi' / accumWeight σ (i + 1) hi
      have hr_pos : 0 < r :=
        div_pos (accumWeight_pos hσ i hi') (accumWeight_pos hσ (i + 1) hi)
      let Mi1 := modularMatrix (d - (i + 1)) k
        (schurBlocks A B (i + 1)).1 (schurBlocks A B (i + 1)).2
      have hMi1_pos : Mi1.PosDef := posDef_modularMatrix_schurBlocks hQ (i + 1) hi
      have hci_pos : 0 < lam / accumWeight σ i hi' := div_pos hlam (accumWeight_pos hσ i hi')
      rw [forwardDist_succ, hpush]
      change renormalizeMeasure (volume : Measure (EuclideanSpace ℝ (Fin (d - (i + 1)) × Fin k)))
        (ProbabilityTheory.multivariateGaussian 0 (2 • ((lam / accumWeight σ i hi') • Mi1))⁻¹)
        r = _
      rw [renormalizeMeasure_volume_multivariateGaussian (hMi1_pos.smul hci_pos) hr_pos]
      have hratio : r * (lam / accumWeight σ i hi') = lam / accumWeight σ (i + 1) hi := by
        dsimp only [r]; have hne : accumWeight σ i hi' ≠ 0 := (accumWeight_pos hσ i hi').ne'
        field_simp [hne]
      rw [smul_smul, hratio]
  refine ⟨hint0, hdist, fun i hi ↦ ?_⟩
  rw [forwardPushforward_def, hdist i (Nat.lt_of_succ_lt hi)]
  exact pushforward_step_eq d k hQ hσ hlam i hi

/-- **Valid renormalization schedule for quadratic modular loss**: for any positive-definite
modular precision matrix `modularMatrix d k A B`, positive weights `σ`, and positive multiplier
`lam`, `ValidRenormSchedule` holds for `quadraticModularLoss d k A B`. -/
theorem quadratic_modular_valid_schedule (d k : ℕ) [NeZero d]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {lam : ℝ} (hlam : 0 < lam) :
    ValidRenormSchedule (quadraticModularHierarchy d k) (quadraticModularLoss d k A B) σ lam := by
  obtain ⟨hint0, _, hpush⟩ := forward_flow_aux d k hQ hσ hlam
  refine (validRenormSchedule_iff _ _ _ _).mpr ⟨hint0, fun i hi ↦ ?_⟩
  have hi' : i < d := Nat.lt_of_succ_lt hi
  let Mi1 := modularMatrix (d - (i + 1)) k
    (schurBlocks A B (i + 1)).1 (schurBlocks A B (i + 1)).2
  let ci := lam / accumWeight σ i hi'
  have hci_pos : 0 < ci := div_pos hlam (accumWeight_pos hσ i hi')
  have hP_pos : (ci • Mi1).PosDef := (posDef_modularMatrix_schurBlocks hQ (i + 1) hi).smul hci_pos
  have hr_pos : 0 < accumWeight σ i hi' / accumWeight σ (i + 1) hi :=
    div_pos (accumWeight_pos hσ i hi') (accumWeight_pos hσ (i + 1) hi)
  rw [hpush i hi]
  change ProbabilityTheory.multivariateGaussian 0 (2 • (ci • Mi1))⁻¹ ≪
      (volume : Measure (EuclideanSpace ℝ (Fin (d - (i + 1)) × Fin k))) ∧
    Integrable (fun y : EuclideanSpace ℝ (Fin (d - (i + 1)) × Fin k) ↦
      ((ProbabilityTheory.multivariateGaussian 0 (2 • (ci • Mi1))⁻¹).rnDeriv volume y).toReal ^
        (accumWeight σ i hi' / accumWeight σ (i + 1) hi)) volume
  exact ⟨InformationTheory.multivariateGaussian_absolutelyContinuous_volume 0
      (hP_pos.smul two_pos).inv,
    integrable_rnDeriv_rpow_multivariateGaussian hP_pos hr_pos⟩

/-- **Coarse-grained pushforward law**: at each level `i + 1 < d`, `forwardPushforward` is a
centered modular Gaussian with scaled precision
`(lam / \bar{\sigma}_i) \mathcal{T}_{d - (i + 1)}[A_{i+1}, B_{i+1}]`. -/
theorem quadratic_modular_forwardPushforward (d k : ℕ) [NeZero d]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {lam : ℝ} (hlam : 0 < lam)
    (i : ℕ) (hi : i + 1 < d) :
    forwardPushforward (quadraticModularHierarchy d k)
      (quadraticModularLoss d k A B) σ lam i hi =
      ProbabilityTheory.multivariateGaussian 0
        (2 • ((lam / accumWeight σ i (Nat.lt_of_succ_lt hi)) •
          modularMatrix (d - (i + 1)) k
            (schurBlocks A B (i + 1)).1 (schurBlocks A B (i + 1)).2))⁻¹ :=
  (forward_flow_aux d k hQ hσ hlam).2.2 i hi

/-- **Parameter flow for quadratic modular loss**: at every level `i < d`, the forward
renormalized distribution `forwardDist` is a centered modular multivariate Gaussian with
precision matrix `2 • ((lam / \bar{\sigma}_i) • \mathcal{T}_{d - i}[A_i, B_i])`. -/
theorem quadratic_modular_parameter_flow (d k : ℕ) [NeZero d]
    {A B : Matrix (Fin k) (Fin k) ℝ} (hQ : (modularMatrix d k A B).PosDef)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 < σ j) {lam : ℝ} (hlam : 0 < lam)
    (i : ℕ) (hi : i < d) :
    forwardDist (quadraticModularHierarchy d k) (quadraticModularLoss d k A B) σ lam i hi =
      ProbabilityTheory.multivariateGaussian 0
        (2 • ((lam / accumWeight σ i hi) •
          modularMatrix (d - i) k (schurBlocks A B i).1 (schurBlocks A B i).2))⁻¹ :=
  (forward_flow_aux d k hQ hσ hlam).2.1 i hi

/-- **Quadratic loss with linear term via completing the square**: for any symmetric matrix
`Q : Matrix ι ι ℝ` and shift vector `μ : EuclideanSpace ℝ ι` satisfying `-2 • Q μ = g`,
`⟪x, Q x⟫ + ⟪g, x⟫ = ⟪x - μ, Q (x - μ)⟫ - ⟪μ, Q μ⟫`. -/
theorem quadratic_add_linear_eq_shifted {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {g μ : EuclideanSpace ℝ ι}
    (hμ : -((2 : ℝ) • Q.toEuclideanLin μ) = g) (x : EuclideanSpace ℝ ι) :
    ⟪x, Q.toEuclideanLin x⟫ + ⟪g, x⟫ =
      ⟪x - μ, Q.toEuclideanLin (x - μ)⟫ - ⟪μ, Q.toEuclideanLin μ⟫ := by
  have hux : ⟪μ, Q.toEuclideanLin x⟫ = ⟪x, Q.toEuclideanLin μ⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : Q i j = Q j i := congrFun (congrFun hQ j) i
    rw [hij]
    ring
  rw [← hμ, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_neg_left, inner_smul_left, real_inner_comm x (Q.toEuclideanLin μ), hux]
  simp only [conj_trivial]
  ring

/-- **Non-modularity of the covariance matrix when `B` is asymmetric**: there exist `2 × 2`
blocks `A, B` with `A` symmetric, `B` asymmetric, and `modularMatrix 2 2 A B` positive definite
whose covariance matrix `(modularMatrix 2 2 A B)⁻¹` does not have identical diagonal blocks, and
therefore is not of the form `modularMatrix 2 2 C D` for any `C, D`. -/
theorem exists_asymmetric_modularMatrix_inv_not_modular :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ ¬ B.IsSymm ∧ (modularMatrix 2 2 A B).PosDef ∧
      ¬ ∃ C D : Matrix (Fin 2) (Fin 2) ℝ, (modularMatrix 2 2 A B)⁻¹ = modularMatrix 2 2 C D := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hA_pos : A.PosDef := Matrix.PosDef.one.smul two_pos
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA_pos.1
  have hB_not_symm : ¬ B.IsSymm := by
    intro hB
    have h01 := congrFun (congrFun hB 0) 1
    simp [B] at h01
  have hA_inv : A⁻¹ = (1 / 2 : ℝ) • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    simp [A, smul_smul]
  have hS_eq : A - Bᵀ * A⁻¹ * B =
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else (3 / 2 : ℝ)) else 0 := by
    rw [hA_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, A, B, smul_eq_mul]; norm_num)
  have hS_pos : (A - Bᵀ * A⁻¹ * B).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm, hS_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [hS_eq]
      have hx_or : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hnot
        have h0 : x 0 = 0 := not_ne_iff.mp fun h ↦ hnot (Or.inl h)
        have h1 : x 1 = 0 := not_ne_iff.mp fun h ↦ hnot (Or.inr h)
        apply hx; ext i; fin_cases i <;> simp [h0, h1]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
      rcases hx_or with h0 | h1
      · have : 0 < x 0 * (2 * x 0) := by nlinarith [mul_self_pos.mpr h0]
        have : 0 ≤ x 1 * (3 / 2 * x 1) := by nlinarith [mul_self_nonneg (x 1)]
        linarith
      · have : 0 ≤ x 0 * (2 * x 0) := by nlinarith [mul_self_nonneg (x 0)]
        have : 0 < x 1 * (3 / 2 * x 1) := by nlinarith [mul_self_pos.mpr h1]
        linarith
  have hM_pos : (modularMatrix 2 2 A B).PosDef := by
    refine (posDef_submatrix_equiv _ (blockSuccEquiv 1 2)).mp ?_
    rw [modularMatrix_submatrix_blockSuccEquiv]
    refine (posDef_fromBlocks₂₂_iff _ _ hA_pos).mpr ?_
    have htr : (Matrix.of fun (p : Fin 1 × Fin 2) (c : Fin 2) ↦ B c p.2)ᵀ =
        Matrix.of fun (c : Fin 2) (p : Fin 1 × Fin 2) ↦ B c p.2 := rfl
    rw [htr, modularMatrix_schurComplement_eq 1 2 A B hA_symm]
    let e1 : Fin 2 ≃ Fin 1 × Fin 2 :=
      { toFun := fun c ↦ (0, c)
        invFun := fun p ↦ p.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨r, _⟩ ↦ by fin_cases r; rfl }
    have hsub1 : (modularMatrix 1 2 (A - Bᵀ * A⁻¹ * B) (B - Bᵀ * A⁻¹ * B)).submatrix e1 e1 =
        A - Bᵀ * A⁻¹ * B := by
      ext c₁ c₂; simp [e1, modularMatrix_apply]
    exact (posDef_submatrix_equiv _ e1).mp (hsub1 ▸ hS_pos)
  refine ⟨A, B, hA_symm, hB_not_symm, hM_pos, ?_⟩
  rintro ⟨C, D, hCD⟩
  let M := modularMatrix 2 2 A B
  let _ : Invertible M := hM_pos.isUnit.invertible
  have hmul : M * modularMatrix 2 2 C D = 1 := by
    have h1 : M * M⁻¹ = 1 := Matrix.mul_inv_of_invertible M
    rwa [hCD] at h1
  have h1 := congrFun (congrFun hmul (1, 1)) (1, 1)
  have h2 := congrFun (congrFun hmul (0, 1)) (0, 1)
  have h3 := congrFun (congrFun hmul (1, 0)) (0, 1)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, M, A, B,
      modularMatrix_apply, Matrix.of_apply, Fin.isValue, Matrix.one_apply, Prod.mk.injEq]
    at h1 h2 h3
  norm_num at h1 h2 h3
  linarith

end ParameterFlow

end Papers.arxiv_2509_01424

end
