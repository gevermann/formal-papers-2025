module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Yuetian Luo, and
   Rina Foygel Barber, "Are all models wrong? Fundamental limits in distribution-free empirical
   model falsification", arXiv:2502.06765 (2025-06-05), https://arxiv.org/abs/2502.06765.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Shared Regression Loss and Design-Matrix Gram Carriers

Shared regression-setting definitions for Section 4 (`sec:boundary`) and Appendices B–C of
`main.tex` and `supp.tex`:

- `sqLoss`: squared regression loss `\ell(f, (x, y)) = (f(x) - y)^2` on `X × ℝ`.
- `rowMatrix`, `gramMatΩ`, `gramMat`: design matrix `\mathbf{X} \in \mathbb{R}^{n \times d}` with
  rows `X_1, \dots, X_n \in \mathbb{R}^d` and weighted Gram matrix
  `\mathbf{X} \Omega \mathbf{X}^\top \in \mathbb{R}^{n \times n}`.
- `invSqrtDetGramΩ`: the functional
  `h_\Omega(\mathbf{X}) = \det(\mathbf{X}\Omega\mathbf{X}^\top)^{-1/2}`
  entering Proposition `prop:general-bound-lambda` and Corollary `cor:Gaussian-error`.

## Main declarations

- `Papers.arxiv_2502_06765.sqLoss`
- `Papers.arxiv_2502_06765.rowMatrix`
- `Papers.arxiv_2502_06765.gramMatΩ`, `Papers.arxiv_2502_06765.gramMat`
- `Papers.arxiv_2502_06765.invSqrtDetGramΩ`

## Source correspondence

Formalizes the shared regression notation of `main.tex`
(lines 365, 440–443).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace Matrix

namespace Papers.arxiv_2502_06765

/-! ### 1. Squared Regression Loss -/

section SquaredLoss

/-- Squared regression loss `\ell(f, (x, y)) = (f(x) - y)^2`. -/
def sqLoss {X : Type*} (f : X → ℝ) (z : X × ℝ) : ℝ :=
  (f z.1 - z.2) ^ 2

/-- Definitional unfolding of `sqLoss`. -/
theorem sqLoss_def {X : Type*} (f : X → ℝ) (z : X × ℝ) :
    sqLoss f z = (f z.1 - z.2) ^ 2 := by rfl

@[simp]
theorem sqLoss_apply {X : Type*} (f : X → ℝ) (x : X) (y : ℝ) :
    sqLoss f (x, y) = (f x - y) ^ 2 := by rfl

theorem sqLoss_nonneg {X : Type*} (f : X → ℝ) (z : X × ℝ) :
    0 ≤ sqLoss f z :=
  sq_nonneg _

theorem sqLoss_eq_zero_iff {X : Type*} (f : X → ℝ) (z : X × ℝ) :
    sqLoss f z = 0 ↔ f z.1 = z.2 := by
  rw [sqLoss_def, sq_eq_zero_iff, sub_eq_zero]

theorem measurable_sqLoss {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) :
    Measurable (sqLoss f) :=
  ((hf.comp measurable_fst).sub measurable_snd).pow_const 2

end SquaredLoss

/-! ### 2. Design Matrix and Weighted Gram Matrix -/

section DesignGram

/-- Design matrix `\mathbf{X} \in \mathbb{R}^{n \times d}` whose `i`-th row is `X i`. -/
def rowMatrix {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ X i j

/-- Definitional unfolding of `rowMatrix`. -/
theorem rowMatrix_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    rowMatrix X = Matrix.of fun i j ↦ X i j := by rfl

@[simp]
theorem rowMatrix_apply {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (j : Fin d) :
    rowMatrix X i j = X i j := by rfl

theorem rowMatrix_mulVec {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (rowMatrix X *ᵥ b.ofLp) i = ⟪X i, b⟫ := by
  simp [Matrix.mulVec, dotProduct, rowMatrix_apply, PiLp.inner_apply, mul_comm]

theorem rowMatrix_toEuclideanLin {n d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    rowMatrix (fun i ↦ Matrix.toEuclideanLin A (X i)) = rowMatrix X * Aᵀ := by
  ext i j
  simp [rowMatrix_apply, Matrix.toEuclideanLin, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    mul_comm]

theorem continuous_rowMatrix {n d : ℕ} :
    Continuous (rowMatrix (n := n) (d := d)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact (EuclideanSpace.proj j).continuous.comp (continuous_apply i)

/-- Weighted Gram matrix `\mathbf{X} \Omega \mathbf{X}^\top \in \mathbb{R}^{n \times n}`. -/
def gramMatΩ {n d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ :=
  rowMatrix X * Ω * (rowMatrix X)ᵀ

/-- Definitional unfolding of `gramMatΩ`. -/
theorem gramMatΩ_def {n d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    gramMatΩ Ω X = rowMatrix X * Ω * (rowMatrix X)ᵀ := by rfl

/-- Standard Gram matrix `\mathbf{X} \mathbf{X}^\top \in \mathbb{R}^{n \times n}`. -/
def gramMat {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  gramMatΩ 1 X

/-- Definitional unfolding of `gramMat`. -/
theorem gramMat_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    gramMat X = gramMatΩ 1 X := by rfl

theorem gramMat_eq_mul_transpose {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    gramMat X = rowMatrix X * (rowMatrix X)ᵀ := by
  rw [gramMat_def, gramMatΩ_def, Matrix.mul_one]

@[simp]
theorem gramMat_apply {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    gramMat X i j = ⟪X i, X j⟫ := by
  rw [gramMat_eq_mul_transpose, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [rowMatrix_apply, mul_comm]

theorem gramMatΩ_apply_eq_inner {n d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    gramMatΩ Ω X i j = ⟪X i, Matrix.toEuclideanLin Ω (X j)⟫ := by
  rw [gramMatΩ_def, Matrix.mul_assoc, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [rowMatrix_apply, Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
    mul_comm]

theorem gramMatΩ_factor {n d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    gramMatΩ (Aᵀ * A) X = gramMat (fun i ↦ Matrix.toEuclideanLin A (X i)) := by
  rw [gramMat_eq_mul_transpose, gramMatΩ_def, rowMatrix_toEuclideanLin, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

theorem gramMat_posSemidef {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (gramMat X).PosSemidef := by
  rw [gramMat_eq_mul_transpose]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (rowMatrix X)

theorem gramMatΩ_posSemidef {n d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosSemidef)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (gramMatΩ Ω X).PosSemidef := by
  rw [gramMatΩ_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΩ.mul_mul_conjTranspose_same (rowMatrix X)

theorem gramMat_posDef_of_linearIndependent {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : LinearIndependent ℝ X) : (gramMat X).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(gramMat_posSemidef X).isHermitian, fun v hv ↦ ?_⟩
  have hsum_ne : ∑ i : Fin n, v i • X i ≠ 0 := by
    intro h0
    exact hv (funext (Fintype.linearIndependent_iff.mp hX v h0))
  have hval : star v ⬝ᵥ (gramMat X *ᵥ v) = ‖∑ i : Fin n, v i • X i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct, Matrix.mulVec,
      Pi.star_apply, star_trivial, gramMat_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hval]
  exact sq_pos_of_pos (norm_pos_iff.mpr hsum_ne)

theorem gramMat_det_pos_of_linearIndependent {n d : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : LinearIndependent ℝ X) : 0 < (gramMat X).det :=
  (gramMat_posDef_of_linearIndependent hX).det_pos

theorem continuous_gramMatΩ {n d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (gramMatΩ (n := n) Ω) := by
  change Continuous fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
    rowMatrix X * Ω * (rowMatrix X)ᵀ
  exact (continuous_rowMatrix.matrix_mul continuous_const).matrix_mul
    continuous_rowMatrix.matrix_transpose

/-- The inverse square-root Gram determinant `h_\Omega(\mathbf{X}) =
\det(\mathbf{X} \Omega \mathbf{X}^\top)^{-1/2}`. -/
def invSqrtDetGramΩ {n d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((gramMatΩ Ω X).det) ^ (-(1 : ℝ) / 2)

/-- Definitional unfolding of `invSqrtDetGramΩ`. -/
theorem invSqrtDetGramΩ_def {n d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    invSqrtDetGramΩ Ω X = ((gramMatΩ Ω X).det) ^ (-(1 : ℝ) / 2) := by rfl

theorem invSqrtDetGramΩ_nonneg {n d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosSemidef)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ invSqrtDetGramΩ Ω X :=
  Real.rpow_nonneg (gramMatΩ_posSemidef hΩ X).det_nonneg _

theorem invSqrtDetGramΩ_eq_inv_sqrt {n d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosSemidef)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    invSqrtDetGramΩ Ω X = (Real.sqrt (gramMatΩ Ω X).det)⁻¹ := by
  have hdet : 0 ≤ (gramMatΩ Ω X).det := (gramMatΩ_posSemidef hΩ X).det_nonneg
  rw [invSqrtDetGramΩ_def, Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
    Real.rpow_neg hdet]

theorem invSqrtDetGramΩ_factor {n d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    invSqrtDetGramΩ (Aᵀ * A) X = invSqrtDetGramΩ 1 (fun i ↦ Matrix.toEuclideanLin A (X i)) := by
  rw [invSqrtDetGramΩ_def, invSqrtDetGramΩ_def, gramMatΩ_factor, gramMat_def]

theorem measurable_invSqrtDetGramΩ {n d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (invSqrtDetGramΩ (n := n) Ω) :=
  ((continuous_gramMatΩ Ω).matrix_det.measurable).pow_const _

end DesignGram

end Papers.arxiv_2502_06765
