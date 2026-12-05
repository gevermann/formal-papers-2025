module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Kwong Li, Ren-Cang Li, "A Note on
   Eigenvalues of Perturbed Hermitian Matrices", arXiv:2508.08203,
   https://arxiv.org/abs/2508.08203, DOI: https://doi.org/10.1016/j.laa.2004.08.026. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurLoewner
public import Papers.arxiv_2508_08203.HermitianBlockGaps

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quadratic Block-Perturbation Bounds for Hermitian Matrix Eigenvalues (`arXiv:2508.08203v1`)

Formalization of Sections 1 and 2 of Chi-Kwong Li and Ren-Cang Li, *A Note on Eigenvalues of
Perturbed Hermitian Matrices* (`lili4arXiv.tex`,
`arXiv:2508.08203v1`), building on `PaperLib.Analysis.Matrix.BlockPerturbation`,
`PaperLib.Analysis.Matrix.SchurLoewner`, and `Papers.arxiv_2508_08203.HermitianBlockGaps`.

For a block-partitioned Hermitian matrix $A = \begin{pmatrix} H_1 & E^* \\ E & H_2 \end{pmatrix}$
and its block-diagonal truncation $\widetilde{A} = \begin{pmatrix} H_1 & 0 \\ 0 & H_2 \end{pmatrix}$
over an `RCLike` scalar field (`ℝ` or `ℂ`), every ordered eigenvalue difference satisfies
$$|\lambda_i - \widetilde{\lambda}_i|
  \le \frac{2\|E\|^2}{\eta_i + \sqrt{\eta_i^2 + 4\|E\|^2}}
  \le \frac{2\|E\|^2}{\eta + \sqrt{\eta^2 + 4\|E\|^2}}.$$

## Main declarations

* `schurCompLeft`, `schurCompLeft_eq`, `isHermitian_schurCompLeft`, `schurElimRight`,
  `schurElimRight_conjTranspose_mul_sub_smul_mul`, `fromBlocks_congruence_schurCompLeft`,
  `schurCompRight`, `schurCompRight_eq`, `isHermitian_schurCompRight`, `schurElimLeft`,
  `schurElimLeft_mul_sub_smul_mul_conjTranspose`, `fromBlocks_congruence_schurCompRight`:
  left and right Schur complements via `Matrix.schurComplement` and congruence diagonalizations.
* `hermitian_eigenvalues₀_submatrix_le`, `le_hermitian_eigenvalues₀_submatrix`: index-preserving
  two-sided Cauchy interlacing bounds `(2.6)`.
* `isHermitian_toBlocks₁₁`, `isHermitian_toBlocks₂₂`,
  `eq_fromBlocks_conjTranspose_of_isHermitian`: Hermitian block extraction and decomposition
  `A = fromBlocks A.toBlocks₁₁ A.toBlocks₂₁ᴴ A.toBlocks₂₁ A.toBlocks₂₂`.
* `hermitianBlock_abs_eigenvalues₀_sub_le_norm`: classical Weyl bound `|λ_i - λ̃_i| ≤ ‖E‖` `(1.3)`.
* `hermitianBlock_abs_eigenvalues₀_sub_le_blockEigenGap`: Theorem 2 individual-gap bound `(2.4)`.
* `hermitianBlock_abs_eigenvalues₀_sub_le_half_sqrt_sub`: division-free square-root form of the
  individual quadratic perturbation bound.
* `hermitianBlock_abs_eigenvalues₀_sub_le_spectralMinGap`: Theorem 2 global-gap bound `(2.5)`.
* `hermitianBlock_abs_eigenvalues₀_sub_le_sq_div_gap`: disjoint-spectra `‖E‖² / η` bound `(1.4)`.
* `hermitian_toBlocks_abs_eigenvalues₀_sub_le_blockEigenGap`,
  `hermitian_toBlocks_abs_eigenvalues₀_sub_le_spectralMinGap`: direct `toBlocks` forms of Theorem 2
  bounds `(2.4)` and `(2.5)` for any Hermitian block matrix `A`.
* `hermitianBlock_complex_three_witness`: concrete `(2 + 1) × (2 + 1)` complex Hermitian witness.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_08203

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Schur-Complement Block Congruence Identities -/

section SchurComplementCongruence

variable {𝕜 ι κ : Type*} [RCLike 𝕜]

private lemma sub_smul_fromBlocks_conjTranspose [DecidableEq ι] [DecidableEq κ]
    (H₁ : Matrix ι ι 𝕜) (H₂ : Matrix κ κ 𝕜) (E : Matrix κ ι 𝕜) (lam : ℝ) :
    fromBlocks H₁ Eᴴ E H₂ - (lam : 𝕜) • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜) =
      fromBlocks (H₁ - (lam : 𝕜) • 1) Eᴴ E (H₂ - (lam : 𝕜) • 1) := by
  rw [← fromBlocks_one, fromBlocks_smul, smul_zero, sub_eq_add_neg, fromBlocks_neg,
    fromBlocks_add]
  simp [sub_eq_add_neg]

/-- Left Schur complement `M(λ) = H₁ - λ I - Eᴴ * (H₂ - λ I)⁻¹ * E` of `A - λ I`. -/
noncomputable abbrev schurCompLeft [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H₁ : Matrix ι ι 𝕜) (H₂ : Matrix κ κ 𝕜) (E : Matrix κ ι 𝕜) (lam : ℝ) : Matrix ι ι 𝕜 :=
  Matrix.schurComplement (H₁ - (lam : 𝕜) • 1) Eᴴ (H₂ - (lam : 𝕜) • 1)

/-- Explicit formula for `schurCompLeft`. -/
theorem schurCompLeft_eq [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H₁ : Matrix ι ι 𝕜) (H₂ : Matrix κ κ 𝕜) (E : Matrix κ ι 𝕜) (lam : ℝ) :
    schurCompLeft H₁ H₂ E lam = H₁ - (lam : 𝕜) • 1 - Eᴴ * (H₂ - (lam : 𝕜) • 1)⁻¹ * E := by
  rw [schurCompLeft, Matrix.schurComplement_def, conjTranspose_conjTranspose]

/-- When `H₁` and `H₂` are Hermitian, `schurCompLeft H₁ H₂ E lam` is Hermitian. -/
theorem isHermitian_schurCompLeft [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (E : Matrix κ ι 𝕜) (lam : ℝ) : (schurCompLeft H₁ H₂ E lam).IsHermitian :=
  Matrix.isHermitian_schurComplement
    (hH₁.sub (by simp [IsHermitian])) Eᴴ (hH₂.sub (by simp [IsHermitian]))

/-- Unit lower-triangular block elimination matrix `fromBlocks 1 0 (-(H₂ - λ I)⁻¹ * E) 1`. -/
noncomputable def schurElimRight [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H₂ : Matrix κ κ 𝕜) (E : Matrix κ ι 𝕜) (lam : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 :=
  fromBlocks (1 : Matrix ι ι 𝕜) 0 (-((H₂ - (lam : 𝕜) • 1)⁻¹ * E)) (1 : Matrix κ κ 𝕜)

/-- Definitional expansion of `schurElimRight`. -/
theorem schurElimRight_def [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H₂ : Matrix κ κ 𝕜) (E : Matrix κ ι 𝕜) (lam : ℝ) :
    schurElimRight H₂ E lam =
      fromBlocks (1 : Matrix ι ι 𝕜) 0 (-((H₂ - (lam : 𝕜) • 1)⁻¹ * E)) (1 : Matrix κ κ 𝕜) := by rfl

/-- Block Schur-complement congruence identity: when `H₂` is Hermitian and `H₂ - λ I` is a unit,
`Xᴴ * (A - λ I) * X = fromBlocks (schurCompLeft H₁ H₂ E λ) 0 0 (H₂ - λ I)`. -/
theorem schurElimRight_conjTranspose_mul_sub_smul_mul
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H₁ : Matrix ι ι 𝕜) {H₂ : Matrix κ κ 𝕜} (hH₂ : H₂.IsHermitian)
    (E : Matrix κ ι 𝕜) (lam : ℝ) (hUnit : IsUnit (H₂ - (lam : 𝕜) • 1)) :
    (schurElimRight H₂ E lam)ᴴ *
        (fromBlocks H₁ Eᴴ E H₂ - (lam : 𝕜) • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜)) *
        schurElimRight H₂ E lam =
      fromBlocks (schurCompLeft H₁ H₂ E lam) 0 0 (H₂ - (lam : 𝕜) • 1) := by
  let D₂ : Matrix κ κ 𝕜 := H₂ - (lam : 𝕜) • 1
  have hdet : IsUnit D₂.det := (Matrix.isUnit_iff_isUnit_det D₂).mp hUnit
  have hinv_herm : ((H₂ - (lam : 𝕜) • 1)⁻¹)ᴴ = (H₂ - (lam : 𝕜) • 1)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv,
      show (H₂ - (lam : 𝕜) • 1)ᴴ = H₂ - (lam : 𝕜) • 1 by simp [conjTranspose_sub, hH₂.eq]]
  rw [schurCompLeft_eq, schurElimRight_def, sub_smul_fromBlocks_conjTranspose,
    fromBlocks_conjTranspose]
  simp only [conjTranspose_one, conjTranspose_zero, conjTranspose_neg, conjTranspose_mul,
    hinv_herm, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg]
  rw [Matrix.mul_assoc Eᴴ D₂⁻¹ D₂, Matrix.nonsing_inv_mul D₂ hdet, Matrix.mul_one, add_neg_cancel,
    Matrix.zero_mul, neg_zero, add_zero, ← Matrix.mul_assoc D₂ D₂⁻¹ E,
    Matrix.mul_nonsing_inv D₂ hdet, Matrix.one_mul, add_neg_cancel, ← sub_eq_add_neg]

/-- Left Schur-complement congruence identity in explicit `X = (H₂ - μ₁ I)⁻¹ * E` form. -/
theorem fromBlocks_congruence_schurCompLeft
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H₁ : Matrix ι ι 𝕜) {H₂ : Matrix κ κ 𝕜} (hH₂ : H₂.IsHermitian)
    (E : Matrix κ ι 𝕜) (μ₁ : ℝ) (hUnit : IsUnit (H₂ - (μ₁ : 𝕜) • 1)) :
    let X : Matrix κ ι 𝕜 := (H₂ - (μ₁ : 𝕜) • 1)⁻¹ * E
    fromBlocks (1 : Matrix ι ι 𝕜) (-Xᴴ) (0 : Matrix κ ι 𝕜) (1 : Matrix κ κ 𝕜) *
        (fromBlocks H₁ Eᴴ E H₂ - (μ₁ : 𝕜) • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜)) *
        fromBlocks (1 : Matrix ι ι 𝕜) (0 : Matrix ι κ 𝕜) (-X) (1 : Matrix κ κ 𝕜) =
      fromBlocks (schurCompLeft H₁ H₂ E μ₁) 0 0 (H₂ - (μ₁ : 𝕜) • 1) := by
  intro X
  simpa only [schurElimRight_def, fromBlocks_conjTranspose, conjTranspose_one,
    conjTranspose_zero, conjTranspose_neg] using
    schurElimRight_conjTranspose_mul_sub_smul_mul H₁ hH₂ E μ₁ hUnit

/-- Right Schur complement `N(λ) = H₂ - λ I - E * (H₁ - λ I)⁻¹ * Eᴴ` of `A - λ I`. -/
noncomputable abbrev schurCompRight [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (H₁ : Matrix ι ι 𝕜) (H₂ : Matrix κ κ 𝕜) (E : Matrix κ ι 𝕜) (lam : ℝ) : Matrix κ κ 𝕜 :=
  Matrix.schurComplement (H₂ - (lam : 𝕜) • 1) E (H₁ - (lam : 𝕜) • 1)

/-- Explicit formula for `schurCompRight`. -/
theorem schurCompRight_eq [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (H₁ : Matrix ι ι 𝕜) (H₂ : Matrix κ κ 𝕜) (E : Matrix κ ι 𝕜) (lam : ℝ) :
    schurCompRight H₁ H₂ E lam = H₂ - (lam : 𝕜) • 1 - E * (H₁ - (lam : 𝕜) • 1)⁻¹ * Eᴴ :=
  Matrix.schurComplement_def _ _ _

/-- When `H₁` and `H₂` are Hermitian, `schurCompRight H₁ H₂ E lam` is Hermitian. -/
theorem isHermitian_schurCompRight [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (E : Matrix κ ι 𝕜) (lam : ℝ) : (schurCompRight H₁ H₂ E lam).IsHermitian :=
  Matrix.isHermitian_schurComplement
    (hH₂.sub (by simp [IsHermitian])) E (hH₁.sub (by simp [IsHermitian]))

/-- Unit lower-triangular block elimination matrix `fromBlocks 1 0 (-E * (H₁ - λ I)⁻¹) 1`. -/
noncomputable def schurElimLeft [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (H₁ : Matrix ι ι 𝕜) (E : Matrix κ ι 𝕜) (lam : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜 :=
  fromBlocks (1 : Matrix ι ι 𝕜) 0 (-(E * (H₁ - (lam : 𝕜) • 1)⁻¹)) (1 : Matrix κ κ 𝕜)

/-- Definitional expansion of `schurElimLeft`. -/
theorem schurElimLeft_def [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (H₁ : Matrix ι ι 𝕜) (E : Matrix κ ι 𝕜) (lam : ℝ) :
    schurElimLeft H₁ E lam =
      fromBlocks (1 : Matrix ι ι 𝕜) 0 (-(E * (H₁ - (lam : 𝕜) • 1)⁻¹)) (1 : Matrix κ κ 𝕜) := by rfl

/-- Symmetric block Schur-complement congruence identity: when `H₁` is Hermitian and `H₁ - λ I` is
a unit, `Y * (A - λ I) * Yᴴ = fromBlocks (H₁ - λ I) 0 0 (schurCompRight H₁ H₂ E λ)`. -/
theorem schurElimLeft_mul_sub_smul_mul_conjTranspose
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H₁ : Matrix ι ι 𝕜} (hH₁ : H₁.IsHermitian) (H₂ : Matrix κ κ 𝕜)
    (E : Matrix κ ι 𝕜) (lam : ℝ) (hUnit : IsUnit (H₁ - (lam : 𝕜) • 1)) :
    schurElimLeft H₁ E lam *
        (fromBlocks H₁ Eᴴ E H₂ - (lam : 𝕜) • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜)) *
        (schurElimLeft H₁ E lam)ᴴ =
      fromBlocks (H₁ - (lam : 𝕜) • 1) 0 0 (schurCompRight H₁ H₂ E lam) := by
  let D₁ : Matrix ι ι 𝕜 := H₁ - (lam : 𝕜) • 1
  have hdet : IsUnit D₁.det := (Matrix.isUnit_iff_isUnit_det D₁).mp hUnit
  have hinv_herm : ((H₁ - (lam : 𝕜) • 1)⁻¹)ᴴ = (H₁ - (lam : 𝕜) • 1)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv,
      show (H₁ - (lam : 𝕜) • 1)ᴴ = H₁ - (lam : 𝕜) • 1 by simp [conjTranspose_sub, hH₁.eq]]
  rw [schurCompRight_eq, schurElimLeft_def, sub_smul_fromBlocks_conjTranspose,
    fromBlocks_conjTranspose]
  simp only [conjTranspose_one, conjTranspose_zero, conjTranspose_neg, conjTranspose_mul,
    hinv_herm, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg]
  rw [← Matrix.mul_assoc D₁ D₁⁻¹ Eᴴ, Matrix.mul_nonsing_inv D₁ hdet, Matrix.one_mul, neg_add_cancel,
    Matrix.mul_assoc E D₁⁻¹ D₁, Matrix.nonsing_inv_mul D₁ hdet, Matrix.mul_one, neg_add_cancel,
    Matrix.zero_mul, neg_zero, zero_add, add_comm (-(E * D₁⁻¹ * Eᴴ)), ← sub_eq_add_neg]

/-- Right Schur-complement congruence identity in explicit `Y = E * (H₁ - μ₂ I)⁻¹` form. -/
theorem fromBlocks_congruence_schurCompRight
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H₁ : Matrix ι ι 𝕜} (hH₁ : H₁.IsHermitian) (H₂ : Matrix κ κ 𝕜)
    (E : Matrix κ ι 𝕜) (μ₂ : ℝ) (hUnit : IsUnit (H₁ - (μ₂ : 𝕜) • 1)) :
    let Y : Matrix κ ι 𝕜 := E * (H₁ - (μ₂ : 𝕜) • 1)⁻¹
    fromBlocks (1 : Matrix ι ι 𝕜) (0 : Matrix ι κ 𝕜) (-Y) (1 : Matrix κ κ 𝕜) *
        (fromBlocks H₁ Eᴴ E H₂ - (μ₂ : 𝕜) • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜)) *
        fromBlocks (1 : Matrix ι ι 𝕜) (-Yᴴ) (0 : Matrix κ ι 𝕜) (1 : Matrix κ κ 𝕜) =
      fromBlocks (H₁ - (μ₂ : 𝕜) • 1) 0 0 (schurCompRight H₁ H₂ E μ₂) := by
  intro Y
  simpa only [schurElimLeft_def, fromBlocks_conjTranspose, conjTranspose_one,
    conjTranspose_zero, conjTranspose_neg] using
    schurElimLeft_mul_sub_smul_mul_conjTranspose hH₁ H₂ E μ₂ hUnit

end SchurComplementCongruence

/-! ### 2. Main Eigenvalue Perturbation Theorems -/

section MainTheorems

/-- Cauchy interlacing upper bound `(2.6)` in index-preserving form along `f : m ↪ n`. -/
theorem hermitian_eigenvalues₀_submatrix_le {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : m ↪ n)
    (i : Fin (Fintype.card m)) (j : Fin (Fintype.card n)) (hij : i.val = j.val) :
    (hA.submatrix f).eigenvalues₀ i ≤ hA.eigenvalues₀ j := by
  have h := hA.eigenvalues₀_submatrix_le f i
  have hj : Fin.castLE (Fintype.card_le_of_embedding f) i = j := Fin.ext hij
  rwa [hj] at h

/-- Cauchy interlacing lower bound `(2.6)` in index-preserving form along `f : m ↪ n`:
`λ_{i + (card n - card m)}(A) ≤ λ_i(A.submatrix f f)`. -/
theorem le_hermitian_eigenvalues₀_submatrix {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : m ↪ n)
    (i : Fin (Fintype.card m)) (j : Fin (Fintype.card n))
    (hij : i.val + (Fintype.card n - Fintype.card m) = j.val) :
    hA.eigenvalues₀ j ≤ (hA.submatrix f).eigenvalues₀ i := by
  have h := hA.eigenvalues₀_le_eigenvalues₀_submatrix f i
  have hj : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
      (i.addNat (Fintype.card n - Fintype.card m)) = j := Fin.ext hij
  rwa [hj] at h

/-- The top-left diagonal block `A.toBlocks₁₁` of a Hermitian block matrix is Hermitian. -/
theorem isHermitian_toBlocks₁₁ {𝕜 ι κ : Type*} [Star 𝕜]
    {A : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (hA : A.IsHermitian) :
    (A.toBlocks₁₁).IsHermitian := by
  ext i j
  exact hA.apply (Sum.inl i) (Sum.inl j)

/-- The bottom-right diagonal block `A.toBlocks₂₂` of a Hermitian block matrix is Hermitian. -/
theorem isHermitian_toBlocks₂₂ {𝕜 ι κ : Type*} [Star 𝕜]
    {A : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (hA : A.IsHermitian) :
    (A.toBlocks₂₂).IsHermitian := by
  ext i j
  exact hA.apply (Sum.inr i) (Sum.inr j)

/-- A block-partitioned Hermitian matrix decomposes as
`fromBlocks A.toBlocks₁₁ A.toBlocks₂₁ᴴ A.toBlocks₂₁ A.toBlocks₂₂`. -/
theorem eq_fromBlocks_conjTranspose_of_isHermitian {𝕜 ι κ : Type*} [Star 𝕜]
    {A : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (hA : A.IsHermitian) :
    A = fromBlocks A.toBlocks₁₁ A.toBlocks₂₁ᴴ A.toBlocks₂₁ A.toBlocks₂₂ := by
  have h12 : A.toBlocks₁₂ = A.toBlocks₂₁ᴴ := by
    ext i j
    exact (hA.apply (Sum.inl i) (Sum.inr j)).symm
  rw [← h12, fromBlocks_toBlocks A]

/-- Classical Weyl linear block perturbation bound `(1.3)`: `|λ_i - λ̃_i| ≤ ‖E‖`. -/
theorem hermitianBlock_abs_eigenvalues₀_sub_le_norm
    {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (E : Matrix κ ι 𝕜)
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (i : Fin (Fintype.card (ι ⊕ κ))) :
    |(hH₁.fromBlocks_conjTranspose hH₂ E).eigenvalues₀ i -
        (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i| ≤ ‖E‖ := by
  have hdiff : fromBlocks H₁ Eᴴ E H₂ - fromBlocks H₁ 0 0 H₂ = fromBlocks 0 Eᴴ E 0 := by
    ext a b; cases a <;> cases b <;> simp
  calc |(hH₁.fromBlocks_conjTranspose hH₂ E).eigenvalues₀ i -
          (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i|
      ≤ ‖fromBlocks H₁ Eᴴ E H₂ - fromBlocks H₁ 0 0 H₂‖ :=
        (hH₁.fromBlocks_conjTranspose hH₂ E).abs_eigenvalues₀_sub_le_norm
          (hH₁.fromBlocks_zero hH₂) i
    _ = ‖fromBlocks (0 : Matrix ι ι 𝕜) Eᴴ E (0 : Matrix κ κ 𝕜)‖ := by rw [hdiff]
    _ = ‖E‖ := l2_opNorm_fromBlocks_offDiag E

/-- **Theorem 2 individual-gap quadratic block-perturbation bound `(2.4)`**:
`|λ_i - λ̃_i| ≤ 2 ‖E‖² / (η_i + √(η_i² + 4 ‖E‖²))`. -/
theorem hermitianBlock_abs_eigenvalues₀_sub_le_blockEigenGap
    {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (E : Matrix κ ι 𝕜)
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (i : Fin (Fintype.card (ι ⊕ κ))) :
    |(hH₁.fromBlocks_conjTranspose hH₂ E).eigenvalues₀ i -
        (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i| ≤
      Matrix.liLiBound (hH₁.blockEigenGap hH₂ i) ‖E‖ := by
  rw [abs_sub_comm]; exact hH₁.eigenvalues₀_fromBlocks_sub_le_liLiBound hH₂ E i

/-- Division-free square-root form of the individual quadratic perturbation bound:
`|λ_i - λ̃_i| ≤ (√(η_i² + 4 ‖E‖²) - η_i) / 2`. -/
theorem hermitianBlock_abs_eigenvalues₀_sub_le_half_sqrt_sub
    {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (E : Matrix κ ι 𝕜)
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (i : Fin (Fintype.card (ι ⊕ κ))) :
    |(hH₁.fromBlocks_conjTranspose hH₂ E).eigenvalues₀ i -
        (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i| ≤
      (√(hH₁.blockEigenGap hH₂ i ^ 2 + 4 * ‖E‖ ^ 2) - hH₁.blockEigenGap hH₂ i) / 2 := by
  rw [← Matrix.liLiBound_eq_sqrt_sub_div (hH₁.blockEigenGap_nonneg hH₂ i) ‖E‖]
  exact hermitianBlock_abs_eigenvalues₀_sub_le_blockEigenGap E hH₁ hH₂ i

/-- **Theorem 2 global-gap quadratic block-perturbation bound `(2.5)`**:
`|λ_i - λ̃_i| ≤ 2 ‖E‖² / (η + √(η² + 4 ‖E‖²))`. -/
theorem hermitianBlock_abs_eigenvalues₀_sub_le_spectralMinGap
    {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (E : Matrix κ ι 𝕜)
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (i : Fin (Fintype.card (ι ⊕ κ))) :
    |(hH₁.fromBlocks_conjTranspose hH₂ E).eigenvalues₀ i -
        (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i| ≤
      Matrix.liLiBound (spectralMinGap hH₁ hH₂) ‖E‖ :=
  (hermitianBlock_abs_eigenvalues₀_sub_le_blockEigenGap E hH₁ hH₂ i).trans
    (Matrix.liLiBound_antitone_left (spectralMinGap_nonneg hH₁ hH₂)
      (spectralMinGap_le_blockEigenGap hH₁ hH₂ i) ‖E‖)

/-- Classical disjoint-spectra quadratic perturbation bound `(1.4)`:
`|λ_i - λ̃_i| ≤ ‖E‖² / η` when `H₁` and `H₂` have disjoint spectra. -/
theorem hermitianBlock_abs_eigenvalues₀_sub_le_sq_div_gap
    {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (E : Matrix κ ι 𝕜)
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hdisj : ∀ a b, hH₁.eigenvalues a ≠ hH₂.eigenvalues b)
    (i : Fin (Fintype.card (ι ⊕ κ))) :
    |(hH₁.fromBlocks_conjTranspose hH₂ E).eigenvalues₀ i -
        (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i| ≤
      ‖E‖ ^ 2 / spectralMinGap hH₁ hH₂ :=
  (hermitianBlock_abs_eigenvalues₀_sub_le_spectralMinGap E hH₁ hH₂ i).trans
    (liLiBound_le_sq_div ((spectralMinGap_pos_iff hH₁ hH₂).mpr hdisj) ‖E‖)

/-- **Theorem 2 individual-gap quadratic block-perturbation bound `(2.4)`** in direct `toBlocks`
form for any Hermitian block matrix `A : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜`. -/
theorem hermitian_toBlocks_abs_eigenvalues₀_sub_le_blockEigenGap
    {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    {A : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card (ι ⊕ κ))) :
    |hA.eigenvalues₀ i -
        ((isHermitian_toBlocks₁₁ hA).fromBlocks_zero
          (isHermitian_toBlocks₂₂ hA)).eigenvalues₀ i| ≤
      Matrix.liLiBound
        ((isHermitian_toBlocks₁₁ hA).blockEigenGap (isHermitian_toBlocks₂₂ hA) i)
        ‖A.toBlocks₂₁‖ := by
  have h11 := isHermitian_toBlocks₁₁ hA
  have h22 := isHermitian_toBlocks₂₂ hA
  have hEq : hA.eigenvalues₀ i =
      (h11.fromBlocks_conjTranspose h22 A.toBlocks₂₁).eigenvalues₀ i := by
    have hmat := eq_fromBlocks_conjTranspose_of_isHermitian hA
    have hcongr : ∀ (B : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜) (hB : B.IsHermitian),
        A = B → hA.eigenvalues₀ i = hB.eigenvalues₀ i := fun B hB h ↦ by
      subst h; rfl
    exact hcongr _ (h11.fromBlocks_conjTranspose h22 A.toBlocks₂₁) hmat
  rw [hEq]
  exact hermitianBlock_abs_eigenvalues₀_sub_le_blockEigenGap A.toBlocks₂₁ h11 h22 i

/-- **Theorem 2 global-gap quadratic block-perturbation bound `(2.5)`** in direct `toBlocks`
form for any Hermitian block matrix `A : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜`. -/
theorem hermitian_toBlocks_abs_eigenvalues₀_sub_le_spectralMinGap
    {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ]
    {A : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card (ι ⊕ κ))) :
    |hA.eigenvalues₀ i -
        ((isHermitian_toBlocks₁₁ hA).fromBlocks_zero
          (isHermitian_toBlocks₂₂ hA)).eigenvalues₀ i| ≤
      Matrix.liLiBound
        (spectralMinGap (isHermitian_toBlocks₁₁ hA) (isHermitian_toBlocks₂₂ hA))
        ‖A.toBlocks₂₁‖ := by
  have h11 := isHermitian_toBlocks₁₁ hA
  have h22 := isHermitian_toBlocks₂₂ hA
  have hEq : hA.eigenvalues₀ i =
      (h11.fromBlocks_conjTranspose h22 A.toBlocks₂₁).eigenvalues₀ i := by
    have hmat := eq_fromBlocks_conjTranspose_of_isHermitian hA
    have hcongr : ∀ (B : Matrix (ι ⊕ κ) (ι ⊕ κ) 𝕜) (hB : B.IsHermitian),
        A = B → hA.eigenvalues₀ i = hB.eigenvalues₀ i := fun B hB h ↦ by
      subst h; rfl
    exact hcongr _ (h11.fromBlocks_conjTranspose h22 A.toBlocks₂₁) hmat
  rw [hEq]
  exact hermitianBlock_abs_eigenvalues₀_sub_le_spectralMinGap A.toBlocks₂₁ h11 h22 i

end MainTheorems

/-! ### 3. Concrete Complex Non-Vacuity and Sharpness Witness -/

section NonVacuity

/-- Concrete `(2 + 1) × (2 + 1)` complex Hermitian block matrix witness demonstrating non-vacuity
with genuinely complex off-diagonal entries, exact equality attainment in the individual quadratic
perturbation bound at the largest eigenvalue, and strict improvement over both the global-gap
quadratic bound and the two classical bounds. -/
theorem hermitianBlock_complex_three_witness :
    ∃ (H₁ : Matrix (Fin 2) (Fin 2) ℂ) (H₂ : Matrix (Fin 1) (Fin 1) ℂ)
      (E : Matrix (Fin 1) (Fin 2) ℂ) (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian),
      H₁ ≠ 0 ∧ H₁ 0 1 ≠ 0 ∧ H₂ ≠ 0 ∧ E ≠ 0 ∧
      hH₁.blockEigenGap hH₂ ⟨0, by decide⟩ = 4 ∧
      spectralMinGap hH₁ hH₂ = 2 ∧
      ‖E‖ = √2 ∧
      |(hH₁.fromBlocks_conjTranspose hH₂ E).eigenvalues₀ ⟨0, by decide⟩ -
          (hH₁.fromBlocks_zero hH₂).eigenvalues₀ ⟨0, by decide⟩| =
        Matrix.liLiBound (hH₁.blockEigenGap hH₂ ⟨0, by decide⟩) ‖E‖ ∧
      Matrix.liLiBound (hH₁.blockEigenGap hH₂ ⟨0, by decide⟩) ‖E‖ <
        Matrix.liLiBound (spectralMinGap hH₁ hH₂) ‖E‖ ∧
      Matrix.liLiBound (spectralMinGap hH₁ hH₂) ‖E‖ < ‖E‖ ∧
      Matrix.liLiBound (hH₁.blockEigenGap hH₂ ⟨0, by decide⟩) ‖E‖ <
        ‖E‖ ^ 2 / hH₁.blockEigenGap hH₂ ⟨0, by decide⟩ := by
  let H₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 2 | 0, 1 => Complex.I | 1, 0 => -Complex.I | 1, 1 => 2
  let H₂ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (-1 : ℂ)
  let E : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℂ) else Complex.I
  have hH₁ : H₁.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [H₁]
  have hH₂ : H₂.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp [H₂]
  have hH₁_ne : H₁ ≠ 0 := fun h ↦ by simpa [H₁] using congrFun₂ h 0 0
  have hH₁_off : H₁ 0 1 ≠ 0 := by simp [H₁]
  have hH₂_ne : H₂ ≠ 0 := fun h ↦ by simpa [H₂] using congrFun₂ h 0 0
  have hE_ne : E ≠ 0 := fun h ↦ by simpa [E] using congrFun₂ h 0 0
  have hI2' : Polynomial.C Complex.I ^ 2 = -1 := by
    rw [sq, ← Polynomial.C_mul, Complex.I_mul_I, map_neg, map_one]
  have hcp₁ : H₁.charpoly =
      (([3, 1] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
    rw [charpoly, det_fin_two, charmatrix_apply_eq, charmatrix_apply_eq,
      charmatrix_apply_ne _ 0 1 (by decide), charmatrix_apply_ne _ 1 0 (by decide)]
    simp only [H₁, Matrix.of_apply, Fin.isValue, map_neg, map_ofNat, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Complex.ofReal_ofNat, Complex.ofReal_one,
      Polynomial.C_1]
    linear_combination hI2'
  have hl₁ := list_ofFn_eigenvalues₀_eq hH₁ (by norm_num) hcp₁
  have hcp₂ : H₂.charpoly =
      (([-1] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
    rw [charpoly, det_fin_one, charmatrix_apply_eq]
    simp only [H₂, Matrix.of_apply, map_neg, Polynomial.C_1, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Complex.ofReal_neg, Complex.ofReal_one,
      sub_neg_eq_add]
  have hl₂ := list_ofFn_eigenvalues₀_eq hH₂ (by norm_num) hcp₂
  have hms₁ : Finset.univ.val.map hH₁.eigenvalues = (([3, 1] : List ℝ) : Multiset ℝ) := by
    rw [← map_eigenvalues₀_eq_map_eigenvalues, Fin.univ_val_map, hl₁]
  have heig₁_rng : ∀ a : Fin 2, hH₁.eigenvalues a = 3 ∨ hH₁.eigenvalues a = 1 := fun a ↦ by
    have hm : hH₁.eigenvalues a ∈ Finset.univ.val.map hH₁.eigenvalues :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ a)
    simpa [hms₁] using hm
  have heig₂_rng : ∀ b : Fin 1, hH₂.eigenvalues b = -1 := fun b ↦ by
    have hm : hH₂.eigenvalues b ∈ Finset.univ.val.map hH₂.eigenvalues :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ b)
    rw [← map_eigenvalues₀_eq_map_eigenvalues, Fin.univ_val_map, hl₂] at hm; simpa using hm
  have hlAt : List.ofFn (hH₁.fromBlocks_zero hH₂).eigenvalues₀ = [3, 1, -1] := by
    refine list_ofFn_eigenvalues₀_eq (hH₁.fromBlocks_zero hH₂) (by norm_num) ?_
    rw [charpoly_fromBlocks_zero₁₂, hcp₁, hcp₂]; simp [mul_assoc]
  have hAt0 := eigenvalues₀_getElem_eq_of_list hlAt ⟨0, by decide⟩ 3 rfl
  have hmem3 : (hH₁.fromBlocks_zero hH₂).eigenvalues₀ ⟨0, by decide⟩ ∈
      Set.range hH₁.eigenvalues := by
    have hm : (3 : ℝ) ∈ Finset.univ.val.map hH₁.eigenvalues := by rw [hms₁]; simp
    obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp hm; exact ⟨a, hAt0 ▸ ha⟩
  have hgap0 : hH₁.blockEigenGap hH₂ ⟨0, by decide⟩ = 4 := by
    rw [blockEigenGap_eq_ite_spectralDist, ite_eq_left_iff.mpr fun h ↦ absurd hmem3 h, hAt0]
    refine le_antisymm ((spectralDist_le 3 hH₂ 0).trans_eq (by rw [heig₂_rng 0]; norm_num)) ?_
    refine le_spectralDist hH₂ fun b ↦ ?_; rw [heig₂_rng b]; norm_num
  have hmingap : spectralMinGap hH₁ hH₂ = 2 := by
    refine le_antisymm ?_ (le_spectralMinGap hH₁ hH₂ fun a b ↦ ?_)
    · have hm : (1 : ℝ) ∈ Finset.univ.val.map hH₁.eigenvalues := by rw [hms₁]; simp
      obtain ⟨a1, -, ha1⟩ := Multiset.mem_map.mp hm
      exact (spectralMinGap_le hH₁ hH₂ a1 0).trans_eq (by rw [ha1, heig₂_rng 0]; norm_num)
    · rw [heig₂_rng b]; rcases heig₁_rng a with ha | ha <;> rw [ha] <;> norm_num
  have hnormE : ‖E‖ = √2 := by
    have hE' : ‖E‖ ^ 2 = (isHermitian_conjTranspose_mul_self Eᴴ).eigenvalues₀ 0 := by
      rw [← l2_opNorm_conjTranspose E]; exact Eᴴ.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self
    have hEE : (Eᴴ)ᴴ * Eᴴ = Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two, E]; norm_num
    have hcpEE : ((Eᴴ)ᴴ * Eᴴ).charpoly =
        (([2] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
      rw [hEE, charpoly, det_fin_one, charmatrix_apply_eq]; simp
    have hlEE := list_ofFn_eigenvalues₀_eq (isHermitian_conjTranspose_mul_self Eᴴ)
      (by norm_num) hcpEE
    rw [eigenvalues₀_getElem_eq_of_list hlEE 0 2 rfl] at hE'
    rw [← Real.sqrt_sq (norm_nonneg E), hE']
  let A := fromBlocks H₁ Eᴴ E H₂
  let hA := hH₁.fromBlocks_conjTranspose hH₂ E
  let A3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => Complex.I | 0, 2 => 1
    | 1, 0 => -Complex.I | 1, 1 => 2 | 1, 2 => -Complex.I
    | 2, 0 => 1 | 2, 1 => Complex.I | 2, 2 => -1
  have hA3_eq : A.reindex finSumFinEquiv finSumFinEquiv = A3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, A3, H₁, H₂, E, finSumFinEquiv, Fin.addCases]
  have hs6 : (√6 : ℂ) ^ 2 = 6 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hA_cp : A.charpoly =
      (([1 + √6, 1, 1 - √6] : List ℝ).map
        fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
    rw [← charpoly_reindex finSumFinEquiv A, hA3_eq, charpoly, det_fin_three,
      charmatrix_apply_eq, charmatrix_apply_eq, charmatrix_apply_eq,
      charmatrix_apply_ne _ 0 1 (by decide), charmatrix_apply_ne _ 1 0 (by decide),
      charmatrix_apply_ne _ 0 2 (by decide), charmatrix_apply_ne _ 2 0 (by decide),
      charmatrix_apply_ne _ 1 2 (by decide), charmatrix_apply_ne _ 2 1 (by decide)]
    simp only [A3, Matrix.of_apply, Fin.isValue, map_neg, map_ofNat, neg_neg,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Polynomial.C_add,
      Polynomial.C_sub, Polynomial.C_1]
    have hsq : (Polynomial.C (√6 : ℂ)) ^ 2 = 6 := by rw [← map_pow, hs6, map_ofNat]
    linear_combination (2 * Polynomial.X + 1) * hI2' + (Polynomial.X - 1) * hsq
  have hl_sorted : ([1 + √6, 1, 1 - √6] : List ℝ).Pairwise (· ≥ ·) := by
    have hpos : 0 ≤ √6 := Real.sqrt_nonneg 6
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
      List.pairwise_singleton _ _⟩⟩ <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> linarith
  have hlA := list_ofFn_eigenvalues₀_eq hA hl_sorted hA_cp
  have hA0 := eigenvalues₀_getElem_eq_of_list hlA ⟨0, by decide⟩ (1 + √6) rfl
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_6 : 2 < √6 := (Real.sqrt_sq (by norm_num)).symm.trans_lt
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have h6_5 : √6 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h3_12 : 3 < √12 := (Real.sqrt_sq (by norm_num)).symm.trans_lt
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have h12_4 : √12 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h1_2 : 1 < √2 := (Real.sqrt_sq (by norm_num)).symm.trans_lt
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hqb4 : Matrix.liLiBound 4 (√2) = √6 - 2 := by
    rw [Matrix.liLiBound_eq_sqrt_sub_div (by norm_num) (√2),
      show √(4 ^ 2 + 4 * (√2) ^ 2) = 2 * √6 by
        rw [hsq2, show (4 : ℝ) ^ 2 + 4 * 2 = 2 ^ 2 * 6 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    ring
  have hqb2 : Matrix.liLiBound 2 (√2) = (√12 - 2) / 2 := by
    rw [Matrix.liLiBound_eq_sqrt_sub_div (by norm_num) (√2), hsq2]; norm_num
  refine ⟨H₁, H₂, E, hH₁, hH₂, hH₁_ne, hH₁_off, hH₂_ne, hE_ne,
    hgap0, hmingap, hnormE, ?_, ?_, ?_, ?_⟩
  · rw [hA0, hAt0, hgap0, hnormE, hqb4, show (1 + √6 : ℝ) - 3 = √6 - 2 by ring,
      abs_of_pos (sub_pos.mpr h2_6)]
  · rw [hgap0, hmingap, hnormE, hqb4, hqb2]; linarith
  · rw [hmingap, hnormE, hqb2]; linarith
  · rw [hgap0, hnormE, hqb4, hsq2]; linarith

end NonVacuity

end Papers.arxiv_2508_08203
