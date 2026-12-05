/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Ke Ye, "Euclidean
   Distance Degree in Manifold Optimization", arXiv:2502.10336,
   https://arxiv.org/abs/2502.10336v1, DOI: https://doi.org/10.1137/25m1735032. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ComplexSymmetric
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Euclidean Distance Function, Complexified Frobenius Form, and ED Degree

Foundational definitions and invariance identities for Section 1 and Section 2 of Lai, Lim, and Ye
(`arXiv:2502.10336`), together with the complex symmetric canonical form used in Section 3:

1. **Complexified Frobenius inner product and squared norm (`frobeniusInner`, `frobeniusSq`)**:
   the symmetric bilinear pairing `⟨X, Y⟩ = ∑ i, ∑ j, X i j * Y i j = trace (Xᵀ * Y)` and
   complexified squared Frobenius norm `‖X‖² = ∑ i, ∑ j, X i j ^ 2` over any commutative ring,
   agreement with the actual Frobenius norm squared `‖X‖ ^ 2` over `ℝ`, left and right invariance
   under `Matrix.orthogonalGroup`, and `3 × 3` symmetric block decomposition.
2. **Euclidean distance function (`edFunc`)**: `δ_A(X) = 2⁻¹ * ‖X - A‖²`, its orthogonal
   invariance `δ_{Uᵀ A V}(X) = δ_A(U X Vᵀ)`, and the symmetric-part shift identity
   `δ_A(X) = δ_{(A + Aᵀ)/2}(X) + const` for symmetric matrices `X`.
3. **Real affine matrix varieties, normal spaces, stationary points, and ED degree**:
   `RealMatrixVariety`, `realLocus`, `complexLocus`, `normalSpace`, `IsStationaryPoint`,
   `HasZariskiGenericEDDegree`, and `edDegree`, with uniqueness of the generic ED degree via
   Zariski density over `ℝ`.
4. **Complex symmetric canonical form (`gantmacher_canonical_form`,
   `complexSymm_orthogonal_diag_of_separable`)**: specialization of Gantmacher's canonical form
   and distinct-eigenvalue complex orthogonal diagonalization from
   `PaperLib.LinearAlgebra.Matrix.ComplexSymmetric`.

## Main declarations

* `frobeniusInner`, `frobeniusInner_def`, `frobeniusInner_apply`,
  `frobeniusInner_eq_trace_transpose_mul`, `frobeniusInner_comm`, `frobeniusInner_transpose`,
  `frobeniusInner_mul_orthogonal_left`, `frobeniusInner_mul_orthogonal_right`,
  `frobeniusInner_orthogonal_conj`.
* `frobeniusSq`, `frobeniusSq_def`, `frobeniusSq_eq_sum`, `frobeniusSq_eq_trace_transpose_mul`,
  `frobeniusSq_sub`, `frobeniusSq_mul_orthogonal_left`, `frobeniusSq_mul_orthogonal_right`,
  `frobeniusSq_orthogonal_conj`, `frobeniusSq_diagonal`, `frobeniusSq_real_eq_norm_sq`,
  `frobeniusSq_real_nonneg`, `frobeniusSq_real_eq_zero_iff`, `frobeniusSq_symm_block_three`.
* `edFunc`, `edFunc_def`, `edFunc_orthogonal_conj`, `edFunc_orthogonal_mul`,
  `edFunc_eq_edFunc_symmPart_add`.
* `RealMatrixVariety`, `RealMatrixVariety.realLocus`, `RealMatrixVariety.complexLocus`,
  `tangentSpace`, `normalSpace`, `IsStationaryPoint`, `realStationaryPoints`,
  `complexStationaryPoints`, `HasZariskiGenericEDDegree`, `edDegree`,
  `edDegree_eq_of_hasZariskiGenericEDDegree`.
* `gantmacher_canonical_form`, `complexSymm_orthogonal_diag_of_separable`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.10336`):
* Section `\label{sec:ed}` (`\label{eq:ed}`, complexified Frobenius norm, normal space
  `\mathbb{N}_X \mathcal{M}`, and Euclidean distance degree `\ED(\mathcal{M})`).
* Section `\label{sec:man}` (orthogonal invariance and symmetric-part reduction on
  `\Sym^2(\mathbb{R}^n)`).
* Section `\label{sec:Fl}`, Lemma `\label{lem:canonical form}` (`gantmacher_canonical_form`).
* Section `\label{sec:Gr}`, proof of Corollary `\label{cor:ED Omega}`
  (`frobeniusSq_symm_block_three`).

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Polynomial

namespace Papers.arxiv_2502_10336

/-! ### 1. Complexified Frobenius pairing and squared norm -/

section FrobeniusPairing

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- The symmetric bilinear Frobenius pairing `∑ i, ∑ j, X i j * Y i j` on `m × n` matrices over
`R` (without complex conjugation, matching the complexified Euclidean inner product of
`arXiv:2502.10336`). -/
def frobeniusInner [Mul R] [AddCommMonoid R] (X Y : Matrix m n R) : R :=
  ∑ i, ∑ j, X i j * Y i j

/-- Definitional expansion of `frobeniusInner`. -/
theorem frobeniusInner_def [Mul R] [AddCommMonoid R] (X Y : Matrix m n R) :
    frobeniusInner X Y = ∑ i, ∑ j, X i j * Y i j :=
  rfl

/-- Entrywise sum expansion of `frobeniusInner`. -/
@[simp, grind =]
theorem frobeniusInner_apply [Mul R] [AddCommMonoid R] (X Y : Matrix m n R) :
    frobeniusInner X Y = ∑ i, ∑ j, X i j * Y i j :=
  rfl

/-- Trace formula `frobeniusInner X Y = (Xᵀ * Y).trace` over any non-unital semiring. -/
theorem frobeniusInner_eq_trace_transpose_mul [NonUnitalSemiring R] (X Y : Matrix m n R) :
    frobeniusInner X Y = (Xᵀ * Y).trace := by
  simp only [frobeniusInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Symmetry of `frobeniusInner` over a commutative semiring. -/
theorem frobeniusInner_comm [CommSemiring R] (X Y : Matrix m n R) :
    frobeniusInner X Y = frobeniusInner Y X := by
  simp only [frobeniusInner_def, mul_comm]

/-- Transposing both arguments preserves `frobeniusInner`. -/
theorem frobeniusInner_transpose [Mul R] [AddCommMonoid R] (X Y : Matrix m n R) :
    frobeniusInner Xᵀ Yᵀ = frobeniusInner X Y := by
  simp only [frobeniusInner_def, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem frobeniusInner_zero_left [NonUnitalNonAssocSemiring R] (Y : Matrix m n R) :
    frobeniusInner (0 : Matrix m n R) Y = 0 := by
  simp only [frobeniusInner_def, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

theorem frobeniusInner_zero_right [NonUnitalNonAssocSemiring R] (X : Matrix m n R) :
    frobeniusInner X (0 : Matrix m n R) = 0 := by
  simp only [frobeniusInner_def, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

theorem frobeniusInner_add_left [NonUnitalNonAssocSemiring R] (X₁ X₂ Y : Matrix m n R) :
    frobeniusInner (X₁ + X₂) Y = frobeniusInner X₁ Y + frobeniusInner X₂ Y := by
  simp only [frobeniusInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem frobeniusInner_add_right [NonUnitalNonAssocSemiring R] (X Y₁ Y₂ : Matrix m n R) :
    frobeniusInner X (Y₁ + Y₂) = frobeniusInner X Y₁ + frobeniusInner X Y₂ := by
  simp only [frobeniusInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem frobeniusInner_sub_left [Ring R] (X₁ X₂ Y : Matrix m n R) :
    frobeniusInner (X₁ - X₂) Y = frobeniusInner X₁ Y - frobeniusInner X₂ Y := by
  simp only [frobeniusInner_def, Matrix.sub_apply, sub_mul]
  simp_rw [Finset.sum_sub_distrib]

theorem frobeniusInner_sub_right [Ring R] (X Y₁ Y₂ : Matrix m n R) :
    frobeniusInner X (Y₁ - Y₂) = frobeniusInner X Y₁ - frobeniusInner X Y₂ := by
  simp only [frobeniusInner_def, Matrix.sub_apply, mul_sub]
  simp_rw [Finset.sum_sub_distrib]

theorem frobeniusInner_smul_left [CommSemiring R] (c : R) (X Y : Matrix m n R) :
    frobeniusInner (c • X) Y = c * frobeniusInner X Y := by
  simp only [frobeniusInner_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem frobeniusInner_smul_right [CommSemiring R] (c : R) (X Y : Matrix m n R) :
    frobeniusInner X (c • Y) = c * frobeniusInner X Y := by
  rw [frobeniusInner_comm, frobeniusInner_smul_left, frobeniusInner_comm]

theorem frobeniusInner_neg_left [Ring R] (X Y : Matrix m n R) :
    frobeniusInner (-X) Y = -frobeniusInner X Y := by
  simp only [frobeniusInner_def, Matrix.neg_apply, neg_mul]
  simp_rw [Finset.sum_neg_distrib]

theorem frobeniusInner_neg_right [Ring R] (X Y : Matrix m n R) :
    frobeniusInner X (-Y) = -frobeniusInner X Y := by
  simp only [frobeniusInner_def, Matrix.neg_apply, mul_neg]
  simp_rw [Finset.sum_neg_distrib]

private lemma transpose_mem_orthogonalGroup {k : Type*} [Fintype k] [DecidableEq k] [CommRing R]
    {V : Matrix k k R} (hV : V ∈ Matrix.orthogonalGroup k R) :
    Vᵀ ∈ Matrix.orthogonalGroup k R := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' k R).mp hV

/-- Left multiplication by an orthogonal matrix `U ∈ Matrix.orthogonalGroup m R` preserves
`frobeniusInner`. -/
theorem frobeniusInner_mul_orthogonal_left [DecidableEq m] [CommRing R]
    {U : Matrix m m R} (hU : U ∈ Matrix.orthogonalGroup m R) (X Y : Matrix m n R) :
    frobeniusInner (U * X) (U * Y) = frobeniusInner X Y := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' m R).mp hU
  rw [frobeniusInner_eq_trace_transpose_mul, frobeniusInner_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Y, hUtU, Matrix.one_mul]

/-- Right multiplication by an orthogonal matrix `V ∈ Matrix.orthogonalGroup n R` preserves
`frobeniusInner`. -/
theorem frobeniusInner_mul_orthogonal_right [DecidableEq n] [CommRing R]
    {V : Matrix n n R} (hV : V ∈ Matrix.orthogonalGroup n R) (X Y : Matrix m n R) :
    frobeniusInner (X * V) (Y * V) = frobeniusInner X Y := by
  rw [← frobeniusInner_transpose (X * V) (Y * V), ← frobeniusInner_transpose X Y,
    Matrix.transpose_mul, Matrix.transpose_mul]
  exact frobeniusInner_mul_orthogonal_left (transpose_mem_orthogonalGroup hV) Xᵀ Yᵀ

/-- Simultaneous left and right orthogonal action `X ↦ U * X * Vᵀ` preserves `frobeniusInner`. -/
theorem frobeniusInner_orthogonal_conj [DecidableEq m] [DecidableEq n] [CommRing R]
    {U : Matrix m m R} (hU : U ∈ Matrix.orthogonalGroup m R)
    {V : Matrix n n R} (hV : V ∈ Matrix.orthogonalGroup n R) (X Y : Matrix m n R) :
    frobeniusInner (U * X * Vᵀ) (U * Y * Vᵀ) = frobeniusInner X Y := by
  rw [frobeniusInner_mul_orthogonal_right (transpose_mem_orthogonalGroup hV),
    frobeniusInner_mul_orthogonal_left hU]

/-- The complexified squared Frobenius norm `‖X‖² = ∑ i, ∑ j, X i j ^ 2` (equation `(1)` of
`arXiv:2502.10336`). Over `ℝ` this equals the squared Frobenius norm `‖X‖ ^ 2`; over `ℂ` it is a
holomorphic polynomial function rather than the Hermitian squared norm. -/
def frobeniusSq [Mul R] [AddCommMonoid R] (X : Matrix m n R) : R :=
  frobeniusInner X X

/-- Definitional expansion of `frobeniusSq`. -/
theorem frobeniusSq_def [Mul R] [AddCommMonoid R] (X : Matrix m n R) :
    frobeniusSq X = frobeniusInner X X :=
  rfl

/-- Sum-of-squares expansion `frobeniusSq X = ∑ i, ∑ j, X i j ^ 2`. -/
theorem frobeniusSq_eq_sum [Monoid R] [AddCommMonoid R] (X : Matrix m n R) :
    frobeniusSq X = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [frobeniusSq_def, frobeniusInner_def, sq]

/-- Trace formula `frobeniusSq X = (Xᵀ * X).trace`. -/
theorem frobeniusSq_eq_trace_transpose_mul [NonUnitalSemiring R] (X : Matrix m n R) :
    frobeniusSq X = (Xᵀ * X).trace :=
  frobeniusInner_eq_trace_transpose_mul X X

@[simp]
theorem frobeniusSq_zero [NonUnitalNonAssocSemiring R] :
    frobeniusSq (0 : Matrix m n R) = 0 :=
  frobeniusInner_zero_left 0

@[simp]
theorem frobeniusSq_neg [Ring R] (X : Matrix m n R) :
    frobeniusSq (-X) = frobeniusSq X := by
  rw [frobeniusSq_def, frobeniusInner_neg_left, frobeniusInner_neg_right, neg_neg,
    ← frobeniusSq_def]

@[simp]
theorem frobeniusSq_transpose [Mul R] [AddCommMonoid R] (X : Matrix m n R) :
    frobeniusSq Xᵀ = frobeniusSq X :=
  frobeniusInner_transpose X X

/-- Polarization identity `‖X - Y‖² = ‖X‖² - 2 * ⟨X, Y⟩ + ‖Y‖²`. -/
theorem frobeniusSq_sub [CommRing R] (X Y : Matrix m n R) :
    frobeniusSq (X - Y) = frobeniusSq X - 2 * frobeniusInner X Y + frobeniusSq Y := by
  rw [frobeniusSq_def, frobeniusInner_sub_left, frobeniusInner_sub_right, frobeniusInner_sub_right,
    frobeniusInner_comm Y X]
  dsimp only [frobeniusSq]
  ring

/-- Left multiplication by `U ∈ Matrix.orthogonalGroup m R` preserves `frobeniusSq`. -/
theorem frobeniusSq_mul_orthogonal_left [DecidableEq m] [CommRing R]
    {U : Matrix m m R} (hU : U ∈ Matrix.orthogonalGroup m R) (X : Matrix m n R) :
    frobeniusSq (U * X) = frobeniusSq X :=
  frobeniusInner_mul_orthogonal_left hU X X

/-- Right multiplication by `V ∈ Matrix.orthogonalGroup n R` preserves `frobeniusSq`. -/
theorem frobeniusSq_mul_orthogonal_right [DecidableEq n] [CommRing R]
    {V : Matrix n n R} (hV : V ∈ Matrix.orthogonalGroup n R) (X : Matrix m n R) :
    frobeniusSq (X * V) = frobeniusSq X :=
  frobeniusInner_mul_orthogonal_right hV X X

/-- Orthogonal conjugation / two-sided action `X ↦ U * X * Vᵀ` preserves `frobeniusSq`. -/
theorem frobeniusSq_orthogonal_conj [DecidableEq m] [DecidableEq n] [CommRing R]
    {U : Matrix m m R} (hU : U ∈ Matrix.orthogonalGroup m R)
    {V : Matrix n n R} (hV : V ∈ Matrix.orthogonalGroup n R) (X : Matrix m n R) :
    frobeniusSq (U * X * Vᵀ) = frobeniusSq X :=
  frobeniusInner_orthogonal_conj hU hV X X

/-- Complexified squared Frobenius norm of a diagonal matrix. -/
@[simp]
theorem frobeniusSq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (d : ι → R) :
    frobeniusSq (Matrix.diagonal d) = ∑ i, d i ^ 2 := by
  rw [frobeniusSq_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Over `ℝ`, `frobeniusSq X` agrees with the squared Frobenius norm `‖X‖ ^ 2`. -/
theorem frobeniusSq_real_eq_norm_sq (X : Matrix m n ℝ) :
    frobeniusSq X = ‖X‖ ^ 2 := by
  rw [frobeniusSq_eq_sum, Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i, ∑ j, ‖X i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hrpow : ((∑ i, ∑ j, ‖X i j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 =
      ∑ i, ∑ j, ‖X i j‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast, one_div]
    exact Real.rpow_inv_rpow hnonneg (by norm_num : (2 : ℝ) ≠ 0)
  rw [hrpow]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two]
  exact (sq_abs (X i j)).symm

/-- Over `ℝ`, `frobeniusSq X` is always nonnegative. -/
theorem frobeniusSq_real_nonneg (X : Matrix m n ℝ) : 0 ≤ frobeniusSq X := by
  rw [frobeniusSq_real_eq_norm_sq]
  exact sq_nonneg ‖X‖

/-- Over `ℝ`, `frobeniusSq X = 0` if and only if `X = 0`. -/
theorem frobeniusSq_real_eq_zero_iff (X : Matrix m n ℝ) : frobeniusSq X = 0 ↔ X = 0 := by
  rw [frobeniusSq_real_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

/-- `3 × 3` symmetric block decomposition of `frobeniusSq` (Section 4, proof of Corollary 4.5 of
`arXiv:2502.10336`): for a symmetric matrix partitioned along `ι₁ ⊕ ι₂ ⊕ ι₃`, the squared Frobenius
norm decomposes into the diagonal block norms plus twice the upper off-diagonal block norms. -/
theorem frobeniusSq_symm_block_three {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [CommRing R]
    {A : Matrix (ι₁ ⊕ ι₂ ⊕ ι₃) (ι₁ ⊕ ι₂ ⊕ ι₃) R} (hA : A.IsSymm) :
    frobeniusSq A =
      frobeniusSq (A.submatrix Sum.inl Sum.inl) +
      2 * frobeniusSq (A.submatrix Sum.inl (fun j ↦ Sum.inr (Sum.inl j))) +
      2 * frobeniusSq (A.submatrix Sum.inl (fun j ↦ Sum.inr (Sum.inr j))) +
      frobeniusSq (A.submatrix (fun i ↦ Sum.inr (Sum.inl i)) (fun j ↦ Sum.inr (Sum.inl j))) +
      2 * frobeniusSq (A.submatrix (fun i ↦ Sum.inr (Sum.inl i)) (fun j ↦ Sum.inr (Sum.inr j))) +
      frobeniusSq (A.submatrix (fun i ↦ Sum.inr (Sum.inr i)) (fun j ↦ Sum.inr (Sum.inr j))) := by
  have hsymm : ∀ a b, A b a = A a b := fun a b ↦ congrFun (congrFun hA a) b
  simp only [frobeniusSq_eq_sum, Matrix.submatrix_apply, Fintype.sum_sum_type,
    Finset.sum_add_distrib]
  have h12 : (∑ i : ι₂, ∑ j : ι₁, A (Sum.inr (Sum.inl i)) (Sum.inl j) ^ 2) =
      ∑ i : ι₁, ∑ j : ι₂, A (Sum.inl i) (Sum.inr (Sum.inl j)) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm]
  have h13 : (∑ i : ι₃, ∑ j : ι₁, A (Sum.inr (Sum.inr i)) (Sum.inl j) ^ 2) =
      ∑ i : ι₁, ∑ j : ι₃, A (Sum.inl i) (Sum.inr (Sum.inr j)) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm]
  have h23 : (∑ i : ι₃, ∑ j : ι₂, A (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) ^ 2) =
      ∑ i : ι₂, ∑ j : ι₃, A (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm]
  rw [h12, h13, h23]
  ring

end FrobeniusPairing

/-! ### 2. Euclidean distance function `δ_A` and orthogonal / symmetric-part properties -/

section EuclideanDistanceFunc

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K]

/-- The Euclidean distance objective `δ_A(X) = 2⁻¹ * ‖X - A‖²` from equation `(1)` of
`arXiv:2502.10336`. -/
noncomputable def edFunc (A X : Matrix m n K) : K :=
  (2 : K)⁻¹ * frobeniusSq (X - A)

/-- Definitional expansion of `edFunc`. -/
theorem edFunc_def (A X : Matrix m n K) :
    edFunc A X = (2 : K)⁻¹ * frobeniusSq (X - A) :=
  rfl

/-- Orthogonal invariance `δ_{Uᵀ A V}(X) = δ_A(U X Vᵀ)` (used in Sections 3, 4, and 5 of
`arXiv:2502.10336`). -/
theorem edFunc_orthogonal_conj [DecidableEq m] [DecidableEq n]
    {U : Matrix m m K} (hU : U ∈ Matrix.orthogonalGroup m K)
    {V : Matrix n n K} (hV : V ∈ Matrix.orthogonalGroup n K) (A X : Matrix m n K) :
    edFunc (Uᵀ * A * V) X = edFunc A (U * X * Vᵀ) := by
  have hU' : U * Uᵀ = (1 : Matrix m m K) := (Matrix.mem_orthogonalGroup_iff m K).mp hU
  have hV' : V * Vᵀ = (1 : Matrix n n K) := (Matrix.mem_orthogonalGroup_iff n K).mp hV
  have hdiff : U * (X - Uᵀ * A * V) * Vᵀ = U * X * Vᵀ - A := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc U * (Uᵀ * A * V) * Vᵀ
        = (U * Uᵀ) * A * (V * Vᵀ) := by simp only [Matrix.mul_assoc]
      _ = (1 : Matrix m m K) * A * (1 : Matrix n n K) := by rw [hU', hV']
      _ = A := by rw [Matrix.one_mul, Matrix.mul_one]
  rw [edFunc_def, edFunc_def, ← frobeniusSq_orthogonal_conj hU hV (X - Uᵀ * A * V), hdiff]

/-- Orthogonal invariance for square conjugation `δ_{Qᵀ A Q}(X) = δ_A(Q X Qᵀ)`. -/
theorem edFunc_orthogonal_mul [DecidableEq n]
    {Q : Matrix n n K} (hQ : Q ∈ Matrix.orthogonalGroup n K) (A X : Matrix n n K) :
    edFunc (Qᵀ * A * Q) X = edFunc A (Q * X * Qᵀ) :=
  edFunc_orthogonal_conj hQ hQ A X

/-- Symmetric-part shift identity (Section 2 of `arXiv:2502.10336`): for any square matrix `A`
and any symmetric matrix `X` (`Xᵀ = X`) over a field of characteristic not `2`,
`δ_A(X) = δ_{(A + Aᵀ)/2}(X) + δ_0((A - Aᵀ)/2)`, so `δ_A` and `δ_{(A + Aᵀ)/2}` differ by a
constant independent of `X`. -/
theorem edFunc_eq_edFunc_symmPart_add [NeZero (2 : K)] (A : Matrix n n K)
    {X : Matrix n n K} (hX : X.IsSymm) :
    edFunc A X =
      edFunc ((2 : K)⁻¹ • (A + Aᵀ)) X + edFunc 0 ((2 : K)⁻¹ • (A - Aᵀ)) := by
  let S : Matrix n n K := (2 : K)⁻¹ • (A + Aᵀ)
  let W : Matrix n n K := (2 : K)⁻¹ • (A - Aᵀ)
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hA : A = S + W := by
    ext i j
    simp only [S, W, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul]
    field_simp [h2]
    ring
  have hXS : (X - S)ᵀ = X - S := by
    rw [Matrix.transpose_sub, hX.eq]
    dsimp only [S]
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hW : Wᵀ = -W := by
    dsimp only [W]
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg,
      neg_sub]
  have horth : frobeniusInner (X - S) W = 0 := by
    have h1 : frobeniusInner (X - S) W = -frobeniusInner (X - S) W := by
      calc frobeniusInner (X - S) W
          = frobeniusInner (X - S)ᵀ Wᵀ := (frobeniusInner_transpose (X - S) W).symm
        _ = frobeniusInner (X - S) (-W) := by rw [hXS, hW]
        _ = -frobeniusInner (X - S) W := frobeniusInner_neg_right _ _
    have hsum : frobeniusInner (X - S) W + frobeniusInner (X - S) W = 0 := by
      conv_lhs => rhs; rw [h1]
      exact add_neg_cancel _
    have hmul : (2 : K) * frobeniusInner (X - S) W = 0 := by
      rw [two_mul]
      exact hsum
    exact (mul_eq_zero.mp hmul).resolve_left h2
  have hsub : X - A = (X - S) - W := by
    rw [hA, sub_add_eq_sub_sub]
  rw [edFunc_def, edFunc_def, edFunc_def, sub_zero, hsub, frobeniusSq_sub, horth]
  ring

end EuclideanDistanceFunc

/-! ### 3. Real affine matrix varieties, normal spaces, and Euclidean distance degree -/

section AffineVarietyED

/-- A real affine variety `M ⊆ ℝ^{m × n}` presented by a finite set of polynomial equations in the
matrix coordinates `(i, j) : m × n`. -/
structure RealMatrixVariety (m n : Type*) where
  /-- Defining real polynomial equations in `ℝ[x_{ij}]`. -/
  polys : Finset (MvPolynomial (m × n) ℝ)

/-- Real locus `M ⊆ ℝ^{m × n}` of a `RealMatrixVariety`. -/
def RealMatrixVariety.realLocus {m n : Type*} (V : RealMatrixVariety m n) :
    Set (Matrix m n ℝ) :=
  {X | ∀ f ∈ V.polys, MvPolynomial.eval (fun p ↦ X p.1 p.2) f = 0}

/-- Definitional expansion of `RealMatrixVariety.realLocus`. -/
theorem RealMatrixVariety.realLocus_def {m n : Type*} (V : RealMatrixVariety m n) :
    V.realLocus = {X | ∀ f ∈ V.polys, MvPolynomial.eval (fun p ↦ X p.1 p.2) f = 0} :=
  rfl

/-- Complex locus `M^ℂ ⊆ ℂ^{m × n}` defined by the same polynomial equations over `ℂ`. -/
def RealMatrixVariety.complexLocus {m n : Type*} (V : RealMatrixVariety m n) :
    Set (Matrix m n ℂ) :=
  {X | ∀ f ∈ V.polys,
    MvPolynomial.eval (fun p ↦ X p.1 p.2) (MvPolynomial.map (algebraMap ℝ ℂ) f) = 0}

/-- Definitional expansion of `RealMatrixVariety.complexLocus`. -/
theorem RealMatrixVariety.complexLocus_def {m n : Type*} (V : RealMatrixVariety m n) :
    V.complexLocus =
      {X | ∀ f ∈ V.polys,
        MvPolynomial.eval (fun p ↦ X p.1 p.2) (MvPolynomial.map (algebraMap ℝ ℂ) f) = 0} :=
  rfl

/-- Algebraic Jacobian gradient matrix `(∂f/∂x_{ij}(X))_{i,j}` of `f ∈ ℝ[x_{ij}]` evaluated at
`X : Matrix m n K`. -/
noncomputable def polyGradient {m n K : Type*} [CommRing K] [Algebra ℝ K]
    (f : MvPolynomial (m × n) ℝ) (X : Matrix m n K) : Matrix m n K :=
  Matrix.of fun i j ↦
    MvPolynomial.eval (fun p : m × n ↦ X p.1 p.2)
      (MvPolynomial.map (algebraMap ℝ K) (MvPolynomial.pderiv (i, j) f))

/-- Entrywise evaluation of `polyGradient`. -/
theorem polyGradient_apply {m n K : Type*} [CommRing K] [Algebra ℝ K]
    (f : MvPolynomial (m × n) ℝ) (X : Matrix m n K) (i : m) (j : n) :
    polyGradient f X i j =
      MvPolynomial.eval (fun p : m × n ↦ X p.1 p.2)
        (MvPolynomial.map (algebraMap ℝ K) (MvPolynomial.pderiv (i, j) f)) :=
  rfl

/-- Algebraic normal space `ℕ_X M^K` at `X : Matrix m n K`, spanned by the Jacobian gradients of
the defining equations of `V`. -/
noncomputable def normalSpace {m n K : Type*} [Field K] [Algebra ℝ K]
    (V : RealMatrixVariety m n) (X : Matrix m n K) : Submodule K (Matrix m n K) :=
  Submodule.span K ((fun f ↦ polyGradient f X) '' (V.polys : Set (MvPolynomial (m × n) ℝ)))

/-- Definitional expansion of `normalSpace`. -/
theorem normalSpace_def {m n K : Type*} [Field K] [Algebra ℝ K]
    (V : RealMatrixVariety m n) (X : Matrix m n K) :
    normalSpace V X =
      Submodule.span K
        ((fun f ↦ polyGradient f X) '' (V.polys : Set (MvPolynomial (m × n) ℝ))) :=
  rfl

/-- Algebraic tangent space `𝕋_X M^K = (ℕ_X M^K)^⊥` under the complexified Frobenius pairing. -/
noncomputable def tangentSpace {m n K : Type*} [Fintype m] [Fintype n] [Field K] [Algebra ℝ K]
    (V : RealMatrixVariety m n) (X : Matrix m n K) : Submodule K (Matrix m n K) where
  carrier := {Y | ∀ Z ∈ normalSpace V X, frobeniusInner Y Z = 0}
  add_mem' {Y₁ Y₂} h₁ h₂ Z hZ := by
    rw [frobeniusInner_add_left, h₁ Z hZ, h₂ Z hZ, add_zero]
  zero_mem' Z _ := frobeniusInner_zero_left Z
  smul_mem' c {Y} hY Z hZ := by
    rw [frobeniusInner_smul_left, hY Z hZ, mul_zero]

/-- A point `X ∈ V^K` is a stationary point of the Euclidean distance function `δ_A` if
`X - A ∈ ℕ_X V^K` (equivalently `⟨Y, X - A⟩ = 0` for all `Y ∈ 𝕋_X V^K` on the smooth locus). -/
def IsStationaryPoint {m n K : Type*} [Field K] [Algebra ℝ K]
    (V : RealMatrixVariety m n) (A X : Matrix m n K) : Prop :=
  X - A ∈ normalSpace V X

/-- Definitional expansion of `IsStationaryPoint`. -/
theorem IsStationaryPoint_def {m n K : Type*} [Field K] [Algebra ℝ K]
    (V : RealMatrixVariety m n) (A X : Matrix m n K) :
    IsStationaryPoint V A X ↔ X - A ∈ normalSpace V X :=
  Iff.rfl

/-- Set of stationary points of `δ_A` on the real locus `V.realLocus`. -/
def realStationaryPoints {m n : Type*} (V : RealMatrixVariety m n) (A : Matrix m n ℝ) :
    Set (Matrix m n ℝ) :=
  {X ∈ V.realLocus | IsStationaryPoint V A X}

/-- Definitional expansion of `realStationaryPoints`. -/
theorem realStationaryPoints_def {m n : Type*} (V : RealMatrixVariety m n) (A : Matrix m n ℝ) :
    realStationaryPoints V A = {X ∈ V.realLocus | IsStationaryPoint V A X} :=
  rfl

/-- Set of stationary points of `δ_A` on the complex locus `V.complexLocus`. -/
def complexStationaryPoints {m n : Type*} (V : RealMatrixVariety m n) (A : Matrix m n ℝ) :
    Set (Matrix m n ℂ) :=
  {X ∈ V.complexLocus | IsStationaryPoint V (A.map (algebraMap ℝ ℂ)) X}

/-- Definitional expansion of `complexStationaryPoints`. -/
theorem complexStationaryPoints_def {m n : Type*} (V : RealMatrixVariety m n) (A : Matrix m n ℝ) :
    complexStationaryPoints V A =
      {X ∈ V.complexLocus | IsStationaryPoint V (A.map (algebraMap ℝ ℂ)) X} :=
  rfl

/-- `HasZariskiGenericEDDegree V d` holds when there is a nonzero polynomial `g ∈ ℝ[x_{ij}]`
(defining a nonempty Zariski-open subset of `ℝ^{m × n}`) such that for every `A` with `g(A) ≠ 0`,
`δ_A` has finitely many stationary points on `V.complexLocus`, of cardinality `d`. -/
def HasZariskiGenericEDDegree {m n : Type*} (V : RealMatrixVariety m n) (d : ℕ) : Prop :=
  ∃ g : MvPolynomial (m × n) ℝ, g ≠ 0 ∧
    ∀ A : Matrix m n ℝ, MvPolynomial.eval (fun p ↦ A p.1 p.2) g ≠ 0 →
      (complexStationaryPoints V A).Finite ∧ (complexStationaryPoints V A).ncard = d

/-- The Euclidean distance degree `ED(V)` of a real affine matrix variety `V`. -/
noncomputable def edDegree {m n : Type*} (V : RealMatrixVariety m n) : ℕ :=
  by
    classical
    exact if h : ∃ d, HasZariskiGenericEDDegree V d then Classical.choose h else 0

/-- Uniqueness of the generic ED degree: any two Zariski-generic counts agree because the
intersection of two nonempty Zariski-open subsets of `ℝ^{m × n}` is nonempty. -/
theorem HasZariskiGenericEDDegree.unique {m n : Type*}
    {V : RealMatrixVariety m n} {d₁ d₂ : ℕ}
    (h₁ : HasZariskiGenericEDDegree V d₁) (h₂ : HasZariskiGenericEDDegree V d₂) :
    d₁ = d₂ := by
  rcases h₁ with ⟨g₁, hg₁, hd₁⟩
  rcases h₂ with ⟨g₂, hg₂, hd₂⟩
  have hprod : g₁ * g₂ ≠ 0 := mul_ne_zero hg₁ hg₂
  have hex : ∃ x : m × n → ℝ, MvPolynomial.eval x (g₁ * g₂) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprod (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  obtain ⟨x, hx⟩ := hex
  let A : Matrix m n ℝ := Matrix.of fun i j ↦ x (i, j)
  have hxA : MvPolynomial.eval (fun p ↦ A p.1 p.2) (g₁ * g₂) ≠ 0 := by
    simpa [A] using hx
  rw [map_mul, mul_ne_zero_iff] at hxA
  exact (hd₁ A hxA.1).2.symm.trans (hd₂ A hxA.2).2

/-- If `HasZariskiGenericEDDegree V d` holds, then `edDegree V = d`. -/
theorem edDegree_eq_of_hasZariskiGenericEDDegree {m n : Type*}
    {V : RealMatrixVariety m n} {d : ℕ} (h : HasZariskiGenericEDDegree V d) :
    edDegree V = d := by
  classical
  have hex : ∃ d', HasZariskiGenericEDDegree V d' := ⟨d, h⟩
  dsimp only [edDegree]
  split_ifs
  exact (Classical.choose_spec hex).unique h

end AffineVarietyED

/-! ### 4. Gantmacher canonical form for complex symmetric matrices (Lemma 3.2) -/

section GantmacherLemma

/-- **Gantmacher canonical form (Lemma 3.2 of `arXiv:2502.10336`, Gantmacher 1959)**: every
complex symmetric matrix `A : Matrix (Fin n) (Fin n) ℂ` is complex orthogonally congruent
(`Q ∈ Matrix.orthogonalGroup (Fin n) ℂ`) to a block-diagonal sum of symmetric Gantmacher blocks
`Matrix.gantmacherBlock (r j) (μ j) = μ j • 1 + S_j`. -/
theorem gantmacher_canonical_form {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (hsum : ∑ j, r j = n) (μ : Fin p → ℂ)
      (Q : Matrix.orthogonalGroup (Fin n) ℂ),
      (∀ j, 0 < r j) ∧
        A = (Q : Matrix (Fin n) (Fin n) ℂ) *
            Matrix.sigmaBlockDiag r hsum (fun j ↦ Matrix.gantmacherBlock (r j) (μ j)) *
            (Q : Matrix (Fin n) (Fin n) ℂ)ᵀ ∧
        A.charpoly = ∏ j, (Polynomial.X - Polynomial.C (μ j)) ^ r j :=
  hA.exists_orthogonalGroup_gantmacherCanonicalForm

/-- **Distinct-eigenvalue orthogonal diagonalization (proof of Theorem 3.3 of
`arXiv:2502.10336`)**: any complex symmetric matrix with separable characteristic polynomial
(distinct eigenvalues) has all Gantmacher nilpotent blocks `S_j = 0` and is complex orthogonally
diagonalizable. -/
theorem complexSymm_orthogonal_diag_of_separable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) (hsep : A.charpoly.Separable) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℂ, ∃ d : Fin n → ℂ,
      Function.Injective d ∧ A = Q * Matrix.diagonal d * Qᵀ :=
  hA.exists_orthogonalGroup_diagonal_of_separable_charpoly hsep

end GantmacherLemma

end Papers.arxiv_2502_10336
