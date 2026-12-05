module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin-Duk Park, Jaemin Yoo, and Won-Yong Shin, "Criteria-Aware Graph Filtering: Extremely Fast Yet
Accurate Multi-Criteria Recommendation", arXiv:2502.09046 (v1), https://arxiv.org/abs/2502.09046v1,
published in WWW '25 (DOI 10.1145/3696410.3714799). Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Lagrange

/-!
# Graph Signal Processing and Single-Criterion Graph Filtering Preliminaries

This module formalizes Sections 2.2--2.3, Appendix A, and Appendix E.2 of Jin-Duk Park,
Jaemin Yoo, and Won-Yong Shin, *"Criteria-Aware Graph Filtering: Extremely Fast Yet Accurate
Multi-Criteria Recommendation"* (`arXiv:2502.09046v1`):

1. **Weighted graph Laplacians and smoothness** (Section 2.2):
   `Papers.arxiv_2502_09046.combLaplacian`, `Papers.arxiv_2502_09046.invSqrtDiag`,
   `Papers.arxiv_2502_09046.normGraphLaplacian`, `Papers.arxiv_2502_09046.graphSmoothness`,
   the repaired factor-2 smoothness identity
   `Papers.arxiv_2502_09046.graphSmoothness_eq_two_mul_dotProduct_combLaplacian`,
   positive semidefiniteness, and the `[0, 2]` spectral enclosure for the normalized Laplacian.
2. **Graph Fourier transform, graph filters, and graph convolution** (Section 2.2, Appendix A):
   `Papers.arxiv_2502_09046.ascEigenvalue`, `Papers.arxiv_2502_09046.gftMatrix`,
   `Papers.arxiv_2502_09046.gft`, `Papers.arxiv_2502_09046.igft`,
   `Papers.arxiv_2502_09046.graphFilter`, `Papers.arxiv_2502_09046.graphFilterComplex`,
   `Papers.arxiv_2502_09046.graphConv`, and the $k$-low-pass filter predicate
   `Papers.arxiv_2502_09046.IsKLowPassFilter`.
3. **Single-criterion normalized collaborative filtering** (Section 2.3, Appendix E.2):
   `Papers.arxiv_2502_09046.normBipartiteMatrix`, `Papers.arxiv_2502_09046.itemSimMatrix`,
   the `[0, 1]` spectral bound `Papers.arxiv_2502_09046.spectrum_itemSimMatrix_subset_Icc`,
   the dimension-repaired GF-CF ideal filter `Papers.arxiv_2502_09046.gfcfIdealFilter`,
   `Papers.arxiv_2502_09046.gfcfScores`, and `Papers.arxiv_2502_09046.gfcfMCScores`.

## Source correspondence

- Section 2.2 (Eqs. (1)--(4), Definitions 2--3): `combLaplacian`, `normGraphLaplacian`,
  `graphSmoothness`, `graphSmoothness_eq_two_mul_dotProduct_combLaplacian`, `ascEigenvalue`,
  `gftMatrix`, `gft`, `igft`, `graphFilter`, `graphFilterComplex`, `graphFilter_eq_gftMatrix`,
  `graphConv`, `graphConv_graphFilter_eq_igft_gft`.
- Section 2.3 & Appendix E.2:
  `invSqrtDiag`, `normBipartiteMatrix`, `itemSimMatrix`, `spectrum_itemSimMatrix_subset_Icc`,
  `gfcfIdealFilter`, `gfcfScores`, `gfcfMCScores`.
- Appendix A: `lpfNumerator`, `lpfDenominator`, `lpfRatio`, `IsKLowPassFilter`,
  `isKLowPassFilter_iff`.

## Formalization Notes

- In Eq. (1) (Section 2.2), $\sum_{i,j} A_{i,j}(x_i - x_j)^2$ equals
  $2 \mathbf{x}^{\mathsf{T}} L \mathbf{x}$ rather than $\mathbf{x}^{\mathsf{T}} L \mathbf{x}$.
- In Eq. (6), the left factor $D_U^{-1/2}$ of
  $D_U^{-1/2} \bar{U}\bar{U}^{\mathsf{T}} D_I^{-1/2}$ is dimensionally incompatible with
  $\bar{U}\bar{U}^{\mathsf{T}}$ whenever $|\mathcal{U}| \neq |\mathcal{I}|$; the item-side
  scaling $D_I^{-1/2} \bar{U}\bar{U}^{\mathsf{T}} D_I^{-1/2}$ is formalized here.
-/

@[expose] public section

open Finset Matrix Polynomial
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2502_09046

noncomputable section

/-! ### 1. Weighted Graph Laplacians and Signal Smoothness -/

section Smoothness

variable {V : Type*} [Fintype V]

/-- Graph signal smoothness measure $S(\mathbf{x}) = \sum_{i,j} A_{i,j} (x_i - x_j)^2$. -/
def graphSmoothness (A : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, A i j * (x i - x j) ^ 2

/-- Definitional expansion of `graphSmoothness`. -/
theorem graphSmoothness_def (A : Matrix V V ℝ) (x : V → ℝ) :
    graphSmoothness A x = ∑ i : V, ∑ j : V, A i j * (x i - x j) ^ 2 :=
  rfl

/-- Graph convolution $H(L) \mathbf{x}$ (Definition 3). -/
def graphConv (H : Matrix V V ℝ) (x : V → ℝ) : V → ℝ :=
  H *ᵥ x

/-- Definitional expansion of `graphConv`. -/
theorem graphConv_def (H : Matrix V V ℝ) (x : V → ℝ) : graphConv H x = H *ᵥ x :=
  rfl

end Smoothness

section GraphLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combinatorial graph Laplacian `L = diag(A 1) - A` of a weighted graph with adjacency matrix
`A : Matrix V V ℝ`. -/
def combLaplacian (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (A *ᵥ 1) - A

/-- Definitional expansion of `combLaplacian`. -/
theorem combLaplacian_def (A : Matrix V V ℝ) :
    combLaplacian A = Matrix.diagonal (A *ᵥ 1) - A :=
  rfl

/-- Entrywise evaluation of `combLaplacian`. -/
@[simp, grind =]
theorem combLaplacian_apply (A : Matrix V V ℝ) (i j : V) :
    combLaplacian A i j = (if i = j then ∑ k, A i k else 0) - A i j := by
  simp [combLaplacian_def, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]

/-- `combLaplacian A` is symmetric whenever `A` is symmetric. -/
theorem isSymm_combLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (combLaplacian A).IsSymm := by
  rw [combLaplacian_def]
  exact (Matrix.isSymm_diagonal (A *ᵥ 1)).sub hA

/-- `combLaplacian A` is Hermitian whenever `A` is symmetric. -/
theorem isHermitian_combLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (combLaplacian A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_combLaplacian hA

/-- The all-ones vector lies in the kernel of `combLaplacian A`. -/
@[simp]
theorem combLaplacian_mulVec_one (A : Matrix V V ℝ) : combLaplacian A *ᵥ 1 = 0 := by
  rw [combLaplacian_def, Matrix.sub_mulVec]
  ext i
  simp [Matrix.mulVec_diagonal]

/-- Inverse square-root diagonal scaling matrix `diag((√(d v))⁻¹)` with the Moore–Penrose
convention `0⁻¹ = 0` at zero entries. -/
noncomputable def invSqrtDiag {α : Type*} [DecidableEq α] (d : α → ℝ) : Matrix α α ℝ :=
  Matrix.diagonal fun v ↦ (Real.sqrt (d v))⁻¹

/-- Definitional expansion of `invSqrtDiag`. -/
theorem invSqrtDiag_def {α : Type*} [DecidableEq α] (d : α → ℝ) :
    invSqrtDiag d = Matrix.diagonal fun v ↦ (Real.sqrt (d v))⁻¹ :=
  rfl

/-- Entrywise evaluation of `invSqrtDiag`. -/
@[simp, grind =]
theorem invSqrtDiag_apply_self {α : Type*} [DecidableEq α] (d : α → ℝ) (v : α) :
    invSqrtDiag d v v = (Real.sqrt (d v))⁻¹ := by
  simp [invSqrtDiag_def]

/-- Off-diagonal entries of `invSqrtDiag` vanish. -/
@[simp, grind =]
theorem invSqrtDiag_apply_of_ne {α : Type*} [DecidableEq α] (d : α → ℝ) {u v : α} (h : u ≠ v) :
    invSqrtDiag d u v = 0 := by
  simp [invSqrtDiag_def, h]

/-- Symmetry of `invSqrtDiag`. -/
theorem isSymm_invSqrtDiag {α : Type*} [DecidableEq α] (d : α → ℝ) :
    (invSqrtDiag d).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Normalized weighted graph Laplacian `L = I - D^{-1/2} A D^{-1/2}` with `D = diag(A 1)`. -/
noncomputable def normGraphLaplacian (A : Matrix V V ℝ) : Matrix V V ℝ :=
  1 - invSqrtDiag (A *ᵥ 1) * A * invSqrtDiag (A *ᵥ 1)

/-- Definitional expansion of `normGraphLaplacian`. -/
theorem normGraphLaplacian_def (A : Matrix V V ℝ) :
    normGraphLaplacian A = 1 - invSqrtDiag (A *ᵥ 1) * A * invSqrtDiag (A *ᵥ 1) :=
  rfl

/-- `normGraphLaplacian A` is symmetric whenever `A` is symmetric. -/
theorem isSymm_normGraphLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (normGraphLaplacian A).IsSymm := by
  rw [Matrix.IsSymm, normGraphLaplacian_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_invSqrtDiag _).eq, hA.eq, Matrix.mul_assoc]

/-- `normGraphLaplacian A` is Hermitian whenever `A` is symmetric. -/
theorem isHermitian_normGraphLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (normGraphLaplacian A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_normGraphLaplacian hA

/-- Repaired smoothness identity: for any symmetric matrix `A`,
$\sum_{i,j} A_{i,j}(x_i - x_j)^2 = 2\,\mathbf{x}^{\mathsf{T}} L \mathbf{x}$ with $L = D - A$. -/
theorem graphSmoothness_eq_two_mul_dotProduct_combLaplacian {A : Matrix V V ℝ} (hA : A.IsSymm)
    (x : V → ℝ) :
    graphSmoothness A x = 2 * dotProduct x (combLaplacian A *ᵥ x) := by
  rw [graphSmoothness_def, combLaplacian_def, Matrix.sub_mulVec, dotProduct_sub]
  have h1 : ∑ i : V, ∑ j : V, A i j * (x i - x j) ^ 2 =
      (∑ i : V, (∑ j : V, A i j) * x i ^ 2) +
        (∑ j : V, (∑ i : V, A i j) * x j ^ 2) -
        2 * ∑ i : V, ∑ j : V, A i j * x i * x j := by
    have hterm : ∀ i j : V,
        A i j * (x i - x j) ^ 2 = A i j * x i ^ 2 + A i j * x j ^ 2 - 2 * (A i j * x i * x j) :=
      fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
  have hdeg : ∑ j : V, (∑ i : V, A i j) * x j ^ 2 = ∑ i : V, (∑ j : V, A i j) * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hA.apply i j
  have hD : dotProduct x (Matrix.diagonal (A *ᵥ 1) *ᵥ x) =
      ∑ i : V, (∑ j : V, A i j) * x i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    ring
  have hAx : dotProduct x (A *ᵥ x) = ∑ i : V, ∑ j : V, A i j * x i * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, hdeg, hD, hAx]
  ring

/-- The combinatorial Laplacian of a symmetric entrywise nonnegative matrix is positive
semidefinite. -/
theorem posSemidef_combLaplacian_of_nonneg {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) :
    (combLaplacian A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_combLaplacian hA) fun x ↦ ?_
  rw [star_trivial]
  have hsm : 2 * dotProduct x (combLaplacian A *ᵥ x) = graphSmoothness A x :=
    (graphSmoothness_eq_two_mul_dotProduct_combLaplacian hA x).symm
  have hge : 0 ≤ graphSmoothness A x :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (sq_nonneg _)
  linarith

/-- Quadratic form identity for the normalized graph Laplacian `I - D^{-1/2} A D^{-1/2}`
of a symmetric entrywise nonnegative matrix. -/
theorem dotProduct_normGraphLaplacian_mulVec_eq {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) (x : V → ℝ) :
    dotProduct x (normGraphLaplacian A *ᵥ x) =
      (∑ i : V, if (A *ᵥ 1) i = 0 then x i ^ 2 else 0) +
        2⁻¹ * ∑ i : V, ∑ j : V,
          A i j * (x i / Real.sqrt ((A *ᵥ 1) i) - x j / Real.sqrt ((A *ᵥ 1) j)) ^ 2 := by
  let d : V → ℝ := A *ᵥ 1
  let y : V → ℝ := invSqrtDiag d *ᵥ x
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by
    simp only [d, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ hnn i j
  have hy_apply : ∀ i, y i = x i / Real.sqrt (d i) := fun i ↦ by
    simp [y, invSqrtDiag_def, Matrix.mulVec_diagonal, div_eq_inv_mul]
  have hquad_norm :
      dotProduct x ((invSqrtDiag d * A * invSqrtDiag d) *ᵥ x) = dotProduct y (A *ᵥ y) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, (isSymm_invSqrtDiag d).eq]
  have hsmooth := graphSmoothness_eq_two_mul_dotProduct_combLaplacian hA y
  rw [combLaplacian_def, Matrix.sub_mulVec, dotProduct_sub] at hsmooth
  have hAy : dotProduct y (A *ᵥ y) =
      dotProduct y (Matrix.diagonal (A *ᵥ 1) *ᵥ y) - 2⁻¹ * graphSmoothness A y := by
    linarith
  have hdiag_y :
      dotProduct y (Matrix.diagonal d *ᵥ y) =
        ∑ i : V, if d i = 0 then 0 else x i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hy_apply i]
    by_cases hdi : d i = 0
    · simp [hdi]
    · have hpos : 0 < d i := lt_of_le_of_ne (hd_nn i) (Ne.symm hdi)
      simp only [hdi, ↓reduceIte]
      calc
        x i / Real.sqrt (d i) * (d i * (x i / Real.sqrt (d i)))
            = x i ^ 2 * (d i / Real.sqrt (d i) ^ 2) := by ring
        _ = x i ^ 2 * (d i / d i) := by rw [Real.sq_sqrt hpos.le]
        _ = x i ^ 2 := by rw [div_self hpos.ne', mul_one]
  have hxx : dotProduct x x =
      (∑ i : V, if d i = 0 then x i ^ 2 else 0) + ∑ i : V, if d i = 0 then 0 else x i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    simp only [dotProduct, sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [normGraphLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hquad_norm,
    hAy]
  change dotProduct x x - (dotProduct y (Matrix.diagonal d *ᵥ y) - 2⁻¹ * graphSmoothness A y) = _
  rw [hxx, hdiag_y, graphSmoothness_def]
  simp_rw [hy_apply]
  ring

/-- The normalized graph Laplacian `I - D^{-1/2} A D^{-1/2}` of any symmetric entrywise
nonnegative matrix is positive semidefinite. -/
theorem posSemidef_normGraphLaplacian_of_nonneg {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) :
    (normGraphLaplacian A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_normGraphLaplacian hA) fun x ↦ ?_
  rw [star_trivial, dotProduct_normGraphLaplacian_mulVec_eq hA hnn x]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity) ?_
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (hnn i j) (sq_nonneg _)

/-- Every eigenvalue of `normGraphLaplacian A` lies in `[0, 2]` for symmetric nonnegative `A`. -/
theorem spectrum_normGraphLaplacian_subset_Icc {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) :
    spectrum ℝ (normGraphLaplacian A) ⊆ Set.Icc 0 2 := by
  let hL := isHermitian_normGraphLaplacian hA
  intro μ hμ
  rw [hL.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨k, rfl⟩ := hμ
  refine ⟨(posSemidef_normGraphLaplacian_of_nonneg hA hnn).eigenvalues_nonneg k, ?_⟩
  let x : V → ℝ := ⇑(hL.eigenvectorBasis k)
  have hnorm_sq : dotProduct x x = 1 := by
    have hinner : ⟪hL.eigenvectorBasis k, hL.eigenvectorBasis k⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hL.eigenvectorBasis.orthonormal.1 k, one_pow]
    simpa only [x, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
      hinner
  have heig : normGraphLaplacian A *ᵥ x = hL.eigenvalues k • x := hL.mulVec_eigenvectorBasis k
  have hval : dotProduct x (normGraphLaplacian A *ᵥ x) = hL.eigenvalues k := by
    rw [heig, dotProduct_smul, smul_eq_mul, hnorm_sq, mul_one]
  let d : V → ℝ := A *ᵥ 1
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by
    simp only [d, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ hnn i j
  have hle_two : dotProduct x (normGraphLaplacian A *ᵥ x) ≤ 2 * dotProduct x x := by
    rw [dotProduct_normGraphLaplacian_mulVec_eq hA hnn x]
    let f : V → ℝ := fun i ↦ x i / Real.sqrt (d i)
    have hpair :
        ∑ i : V, ∑ j : V, A i j * (f i - f j) ^ 2 ≤
          ∑ i : V, ∑ j : V, A i j * (2 * f i ^ 2 + 2 * f j ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hnn i j)
      nlinarith [sq_nonneg (f i + f j)]
    have hsplit :
        ∑ i : V, ∑ j : V, A i j * (2 * f i ^ 2 + 2 * f j ^ 2) =
          2 * ∑ i : V, ∑ j : V, A i j * f i ^ 2 + 2 * ∑ i : V, ∑ j : V, A i j * f j ^ 2 := by
      have hterm : ∀ i j : V,
          A i j * (2 * f i ^ 2 + 2 * f j ^ 2) = 2 * (A i j * f i ^ 2) + 2 * (A i j * f j ^ 2) :=
        fun i j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsymm :
        ∑ i : V, ∑ j : V, A i j * f j ^ 2 = ∑ i : V, ∑ j : V, A i j * f i ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA.apply i j]
    have hdeg :
        ∑ i : V, ∑ j : V, A i j * f i ^ 2 = ∑ i : V, if d i = 0 then 0 else x i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul]
      have hdi_eq : ∑ j : V, A i j = d i := by simp [d, Matrix.mulVec, dotProduct]
      rw [hdi_eq]
      by_cases hdi : d i = 0
      · simp [hdi]
      · have hpos : 0 < d i := lt_of_le_of_ne (hd_nn i) (Ne.symm hdi)
        have hsq : (Real.sqrt (d i)) ^ 2 = d i := Real.sq_sqrt hpos.le
        simp only [hdi, ↓reduceIte, f, div_pow, hsq]
        exact mul_div_cancel₀ _ hpos.ne'
    have hcomb :
        (∑ i : V, if d i = 0 then x i ^ 2 else 0) +
            2⁻¹ * ∑ i : V, ∑ j : V, A i j * (f i - f j) ^ 2 ≤
          (∑ i : V, if d i = 0 then 2 * x i ^ 2 else 0) +
            2 * (∑ i : V, if d i = 0 then 0 else x i ^ 2) := by
      have hfst :
          (∑ i : V, if d i = 0 then x i ^ 2 else 0) ≤
            ∑ i : V, if d i = 0 then 2 * x i ^ 2 else 0 :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> linarith [sq_nonneg (x i)]
      have hsnd :
          2⁻¹ * ∑ i : V, ∑ j : V, A i j * (f i - f j) ^ 2 ≤
            2 * ∑ i : V, if d i = 0 then 0 else x i ^ 2 := by
        calc
          2⁻¹ * ∑ i : V, ∑ j : V, A i j * (f i - f j) ^ 2
              ≤ 2⁻¹ * ∑ i : V, ∑ j : V, A i j * (2 * f i ^ 2 + 2 * f j ^ 2) :=
            mul_le_mul_of_nonneg_left hpair (by positivity)
          _ = 2 * ∑ i : V, ∑ j : V, A i j * f i ^ 2 := by rw [hsplit, hsymm]; ring
          _ = 2 * ∑ i : V, if d i = 0 then 0 else x i ^ 2 := by rw [hdeg]
      exact add_le_add hfst hsnd
    have htwo :
        (∑ i : V, if d i = 0 then 2 * x i ^ 2 else 0) +
            2 * (∑ i : V, if d i = 0 then 0 else x i ^ 2) =
          2 * dotProduct x x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      simp only [dotProduct, sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    exact hcomb.trans_eq htwo
  linarith

end GraphLaplacian

/-! ### 2. Graph Fourier Transform, Graph Filters, and k-Low-Pass Filters -/

section SpectralFilter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ascending eigenvalues $\lambda_0 \le \lambda_1 \le \dots \le \lambda_{|V|-1}$ of a real
Hermitian matrix `L`. -/
def ascEigenvalue {L : Matrix V V ℝ} (hL : L.IsHermitian) (k : Fin (Fintype.card V)) : ℝ :=
  hL.eigenvalues₀ k.rev

/-- Definitional expansion of `ascEigenvalue`. -/
theorem ascEigenvalue_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (k : Fin (Fintype.card V)) :
    ascEigenvalue hL k = hL.eigenvalues₀ k.rev :=
  rfl

/-- `ascEigenvalue hL` is monotone increasing. -/
theorem ascEigenvalue_mono {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    Monotone (ascEigenvalue hL) := by
  intro i j hij
  exact hL.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every ascending eigenvalue belongs to `spectrum ℝ L`. -/
theorem ascEigenvalue_mem_spectrum {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (k : Fin (Fintype.card V)) :
    ascEigenvalue hL k ∈ spectrum ℝ L := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hk : ascEigenvalue hL k = hL.eigenvalues (e k.rev) := by
    simp [ascEigenvalue_def, Matrix.IsHermitian.eigenvalues, e]
  rw [hk]
  exact hL.eigenvalues_mem_spectrum_real _

/-- The range of `ascEigenvalue hL` coincides with `spectrum ℝ L`. -/
theorem range_ascEigenvalue_eq_spectrum {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    Set.range (ascEigenvalue hL) = spectrum ℝ L := by
  rw [hL.spectrum_real_eq_range_eigenvalues]
  ext μ
  simp only [Set.mem_range, ascEigenvalue_def]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨e k.rev, by simp [Matrix.IsHermitian.eigenvalues, e]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨(e.symm v).rev, by simp [Matrix.IsHermitian.eigenvalues, e]⟩

/-- Identifying `ascEigenvalue hL` via any monotone orthonormal eigenbasis `B` of `L`. -/
theorem ascEigenvalue_eq_of_orthonormalBasis {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (μ : Fin (Fintype.card V) → ℝ) (hμ : Monotone μ)
    (hBeig : ∀ k, L *ᵥ ⇑(B k) = μ k • ⇑(B k)) :
    ascEigenvalue hL = μ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin L
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = L := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (μ ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = μ (e.symm j) • B' j := by
      apply PiLp.ext
      intro x
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congrFun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : L.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (μ k)) := by
    have h1 : L.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (μ ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : L.charpoly.roots = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hlam_anti : Antitone (fun k : Fin (Fintype.card V) ↦ μ k.rev) := fun i j hij ↦
    hμ (Fin.rev_le_rev.mpr hij)
  have hsort :
      (L.charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn (fun k : Fin (Fintype.card V) ↦ μ k.rev) := by
    rw [hroots]
    have hmap :
        Multiset.map μ Finset.univ.val =
          Multiset.map (fun k : Fin (Fintype.card V) ↦ μ k.rev) Finset.univ.val := by
      let σ : Fin (Fintype.card V) ≃ Fin (Fintype.card V) :=
        ⟨Fin.rev, Fin.rev, Fin.rev_involutive, Fin.rev_involutive⟩
      have hbij : Multiset.map Fin.rev Finset.univ.val = Finset.univ.val :=
        congrArg Finset.val (Finset.map_univ_equiv σ)
      symm
      rw [show (fun k : Fin (Fintype.card V) ↦ μ k.rev) = μ ∘ Fin.rev from rfl,
        ← Multiset.map_map, hbij]
    rw [hmap]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam_anti.sortedGE_ofFn
  have heig0 : hL.eigenvalues₀ = fun k ↦ μ k.rev :=
    List.ofFn_inj.mp (hL.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)
  funext k
  rw [ascEigenvalue_def, heig0]
  simp

/-- Orthogonal GFT eigenvector matrix $U \in \mathbb{R}^{|V| \times |V|}$ whose columns are ordered
by ascending eigenvalues `ascEigenvalue hL`. -/
def gftMatrix {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    Matrix V (Fin (Fintype.card V)) ℝ :=
  Matrix.of fun i k ↦
    (hL.eigenvectorUnitary : Matrix V V ℝ) i
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) k.rev)

/-- Definitional expansion of `gftMatrix`. -/
theorem gftMatrix_def {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    gftMatrix hL = Matrix.of fun i k ↦
      (hL.eigenvectorUnitary : Matrix V V ℝ) i
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) k.rev) :=
  rfl

/-- Column `k` of `gftMatrix hL` is an eigenvector of `L` with eigenvalue `ascEigenvalue hL k`. -/
theorem mulVec_gftMatrix_col {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (k : Fin (Fintype.card V)) :
    L *ᵥ (fun i ↦ gftMatrix hL i k) = ascEigenvalue hL k • (fun i ↦ gftMatrix hL i k) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hcol : (fun i ↦ gftMatrix hL i k) = ⇑(hL.eigenvectorBasis (e k.rev)) := by
    ext i
    simp [gftMatrix_def, Matrix.IsHermitian.eigenvectorUnitary_apply, e]
  rw [hcol, hL.mulVec_eigenvectorBasis (e k.rev), ascEigenvalue_def]
  simp [Matrix.IsHermitian.eigenvalues, e]

/-- Orthogonality of `gftMatrix hL`: $U^{\mathsf{T}} U = I$. -/
@[simp]
theorem transpose_gftMatrix_mul_self {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    (gftMatrix hL)ᵀ * gftMatrix hL = 1 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have hUU : Uᵀ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hL.eigenvectorUnitary
  ext j k
  rw [Matrix.mul_apply]
  have heq :
      ∑ i : V, (gftMatrix hL)ᵀ j i * gftMatrix hL i k = (Uᵀ * U) (e j.rev) (e k.rev) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [gftMatrix_def, U, e]
  rw [heq, hUU]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : e j.rev ≠ e k.rev := fun h ↦ hjk (Fin.rev_inj.mp (e.injective h))
    simp [hjk, hne]

/-- Completeness of `gftMatrix hL`: $U U^{\mathsf{T}} = I$. -/
@[simp]
theorem gftMatrix_mul_transpose_self {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    gftMatrix hL * (gftMatrix hL)ᵀ = 1 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have hUU' : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hL.eigenvectorUnitary
  ext i j
  rw [Matrix.mul_apply]
  have hsum :
      ∑ k : Fin (Fintype.card V), gftMatrix hL i k * (gftMatrix hL)ᵀ k j =
        ∑ v : V, U i v * Uᵀ v j := by
    let φ : Fin (Fintype.card V) ≃ V :=
      { toFun := fun k ↦ e k.rev
        invFun := fun v ↦ (e.symm v).rev
        left_inv := fun k ↦ by simp
        right_inv := fun v ↦ by simp }
    have hphi : ∀ k : Fin (Fintype.card V), φ k = e k.rev := fun _ ↦ rfl
    rw [← Fintype.sum_equiv φ]
    intro k
    simp [gftMatrix_def, U, hphi, e]
  rw [hsum, ← Matrix.mul_apply, hUU']

/-- Spectral diagonalization $L = U \Lambda U^{\mathsf{T}}$ with ascending eigenvalues $\Lambda$. -/
theorem eq_gftMatrix_mul_diagonal_mul_transpose {L : Matrix V V ℝ} (hL : L.IsHermitian) :
    L = gftMatrix hL * Matrix.diagonal (ascEigenvalue hL) * (gftMatrix hL)ᵀ := by
  have hmul : L * gftMatrix hL = gftMatrix hL * Matrix.diagonal (ascEigenvalue hL) := by
    ext i k
    have hcol := congrFun (mulVec_gftMatrix_col hL k) i
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hcol
  calc
    L = L * (gftMatrix hL * (gftMatrix hL)ᵀ) := by
      rw [gftMatrix_mul_transpose_self hL, Matrix.mul_one]
    _ = (L * gftMatrix hL) * (gftMatrix hL)ᵀ := by rw [Matrix.mul_assoc]
    _ = gftMatrix hL * Matrix.diagonal (ascEigenvalue hL) * (gftMatrix hL)ᵀ := by rw [hmul]

/-- Graph Fourier Transform (GFT) $\hat{\mathbf{x}} = U^{\mathsf{T}} \mathbf{x}$. -/
def gft {L : Matrix V V ℝ} (hL : L.IsHermitian) (x : V → ℝ) : Fin (Fintype.card V) → ℝ :=
  (gftMatrix hL)ᵀ *ᵥ x

/-- Definitional expansion of `gft`. -/
theorem gft_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (x : V → ℝ) :
    gft hL x = (gftMatrix hL)ᵀ *ᵥ x :=
  rfl

/-- Inverse Graph Fourier Transform (IGFT) $\mathbf{x} = U \hat{\mathbf{x}}$. -/
def igft {L : Matrix V V ℝ} (hL : L.IsHermitian) (xhat : Fin (Fintype.card V) → ℝ) : V → ℝ :=
  gftMatrix hL *ᵥ xhat

/-- Definitional expansion of `igft`. -/
theorem igft_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (xhat : Fin (Fintype.card V) → ℝ) :
    igft hL xhat = gftMatrix hL *ᵥ xhat :=
  rfl

/-- Inverse GFT cancels GFT: $U (U^{\mathsf{T}} \mathbf{x}) = \mathbf{x}$. -/
@[simp]
theorem igft_gft {L : Matrix V V ℝ} (hL : L.IsHermitian) (x : V → ℝ) :
    igft hL (gft hL x) = x := by
  rw [igft_def, gft_def, Matrix.mulVec_mulVec, gftMatrix_mul_transpose_self hL, Matrix.one_mulVec]

/-- GFT cancels inverse GFT: $U^{\mathsf{T}} (U \hat{\mathbf{x}}) = \hat{\mathbf{x}}$. -/
@[simp]
theorem gft_igft {L : Matrix V V ℝ} (hL : L.IsHermitian) (xhat : Fin (Fintype.card V) → ℝ) :
    gft hL (igft hL xhat) = xhat := by
  rw [gft_def, igft_def, Matrix.mulVec_mulVec, transpose_gftMatrix_mul_self hL, Matrix.one_mulVec]

/-- Parseval identity for the GFT:
$\hat{\mathbf{x}} \cdot \hat{\mathbf{y}} = \mathbf{x} \cdot \mathbf{y}$. -/
theorem dotProduct_gft {L : Matrix V V ℝ} (hL : L.IsHermitian) (x y : V → ℝ) :
    dotProduct (gft hL x) (gft hL y) = dotProduct x y := by
  rw [gft_def, gft_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, gftMatrix_mul_transpose_self hL,
    Matrix.one_mulVec]

/-- Basis-independent graph filter $H(L)$ for a real Hermitian Laplacian `L` and frequency
response `h : ℝ → ℝ`. -/
def graphFilter {L : Matrix V V ℝ} (_hL : L.IsHermitian) (h : ℝ → ℝ) : Matrix V V ℝ :=
  cfc h L

/-- Definitional expansion of `graphFilter`. -/
theorem graphFilter_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) :
    graphFilter hL h = cfc h L :=
  rfl

/-- Complex-valued frequency response adapter $H(L)$ for `hC : ℂ → ℝ` evaluated on real
eigenvalues of `L` (matching Definition 2). -/
def graphFilterComplex {L : Matrix V V ℝ} (hL : L.IsHermitian) (hC : ℂ → ℝ) : Matrix V V ℝ :=
  graphFilter hL (fun μ : ℝ ↦ hC (μ : ℂ))

/-- Definitional expansion of `graphFilterComplex`. -/
theorem graphFilterComplex_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (hC : ℂ → ℝ) :
    graphFilterComplex hL hC = graphFilter hL (fun μ : ℝ ↦ hC (μ : ℂ)) :=
  rfl

/-- `graphFilter hL h` is symmetric. -/
theorem isSymm_graphFilter {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) :
    (graphFilter hL h).IsSymm := by
  rw [graphFilter_def]
  have hH : (cfc h L).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate h L)
  simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH

/-- `graphFilter hL h` is Hermitian. -/
theorem isHermitian_graphFilter {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) :
    (graphFilter hL h).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_graphFilter hL h

/-- Pointwise agreement on `spectrum ℝ L` implies equal graph filters. -/
theorem graphFilter_congr {L : Matrix V V ℝ} (hL : L.IsHermitian) {h₁ h₂ : ℝ → ℝ}
    (heq : ∀ μ ∈ spectrum ℝ L, h₁ μ = h₂ μ) :
    graphFilter hL h₁ = graphFilter hL h₂ := by
  rw [graphFilter_def, graphFilter_def]
  exact cfc_congr heq

/-- Any orthogonal eigendecomposition `L = U * diagonal μ * Uᵀ` evaluates `graphFilter hL h` as
`U * diagonal (h ∘ μ) * Uᵀ` (Definition 2). -/
theorem graphFilter_eq_of_eigendecomp {L : Matrix V V ℝ} (hL : L.IsHermitian) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (U : Matrix V ι ℝ) (μ : ι → ℝ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (hdiag : L = U * Matrix.diagonal μ * Uᵀ)
    (h : ℝ → ℝ) :
    graphFilter hL h = U * Matrix.diagonal (h ∘ μ) * Uᵀ := by
  classical
  have hpoly :
      ∀ (p : ℝ[X]), Polynomial.aeval L p = U * Matrix.diagonal (fun k ↦ p.eval (μ k)) * Uᵀ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [map_add, Polynomial.eval_add, ihp, ihq]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
    | monomial n a =>
      have hpow : ∀ m : ℕ, L ^ m = U * Matrix.diagonal (fun k ↦ μ k ^ m) * Uᵀ := fun m ↦ by
        induction m with
        | zero =>
          simp only [pow_zero]
          have hd1 : Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
          rw [hd1, Matrix.mul_one, hUUt]
        | succ m ih =>
          rw [pow_succ, ih, hdiag]
          calc
            U * Matrix.diagonal (fun k ↦ μ k ^ m) * Uᵀ * (U * Matrix.diagonal μ * Uᵀ)
                = U * Matrix.diagonal (fun k ↦ μ k ^ m) * (Uᵀ * U) * Matrix.diagonal μ * Uᵀ := by
                  simp only [Matrix.mul_assoc]
            _ = U * (Matrix.diagonal (fun k ↦ μ k ^ m) * Matrix.diagonal μ) * Uᵀ := by
                  rw [hUtU, Matrix.mul_one]
                  simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun k ↦ μ k ^ (m + 1)) * Uᵀ := by
                  rw [Matrix.diagonal_mul_diagonal]
                  simp_rw [← pow_succ]
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        hpow n, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij, Polynomial.eval_monomial]
  let s : Finset ℝ := L.finite_real_spectrum.toFinset
  let q : ℝ[X] := Lagrange.interpolate s id h
  have hq : ∀ t ∈ s, q.eval t = h t := fun t ht ↦
    Lagrange.eval_interpolate_at_node h (Set.injOn_id _) ht
  have hcfc : cfc h L = Polynomial.aeval L q := by
    rw [← cfc_polynomial q L hL.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t ((Set.Finite.mem_toFinset L.finite_real_spectrum).mpr ht)).symm
  have hμ_mem : ∀ k : ι, μ k ∈ s := fun k ↦ by
    rw [Set.Finite.mem_toFinset]
    let v : V → ℝ := fun i ↦ U i k
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 := congrFun (congrFun hUtU k) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
      have h0 : ∑ x : V, U x k * U x k = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hx := congrFun hv0 x
        simp [v, hx]
      linarith
    have hv_eig : L *ᵥ v = μ k • v := by
      have hcol : L *ᵥ (U *ᵥ Pi.single k 1) = μ k • (U *ᵥ Pi.single k 1) := by
        calc
          L *ᵥ (U *ᵥ Pi.single k 1)
              = (U * Matrix.diagonal μ * Uᵀ) *ᵥ (U *ᵥ Pi.single k 1) := by rw [hdiag]
          _ = (U * Matrix.diagonal μ * (Uᵀ * U)) *ᵥ Pi.single k 1 := by
                rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (U * Matrix.diagonal μ) *ᵥ Pi.single k 1 := by
                rw [hUtU, Matrix.mul_one]
          _ = U *ᵥ (Matrix.diagonal μ *ᵥ Pi.single k 1) := by
                rw [← Matrix.mulVec_mulVec]
          _ = U *ᵥ (μ k • Pi.single k 1) := by
                congr 1
                ext j
                rw [Matrix.mulVec_diagonal]
                by_cases hjk : j = k <;> simp [hjk]
          _ = μ k • (U *ᵥ Pi.single k 1) := Matrix.mulVec_smul _ _ _
      have hUk : U *ᵥ Pi.single k 1 = v := by
        ext j
        simp [v, Matrix.col_apply]
      rw [hUk] at hcol
      exact hcol
    apply spectrum.of_algebraMap_mem ℝ
    rw [← Matrix.spectrum_toLpLin 2]
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 v
    have hx_ne : x ≠ 0 := fun h0 ↦ hv_ne (funext fun i ↦ by
      simpa [x] using congrArg (fun y : EuclideanSpace ℝ V ↦ y i) h0)
    have hx_eig : Matrix.toEuclideanLin L x = μ k • x := by
      apply PiLp.ext
      intro i
      simpa [x, Matrix.toLpLin_apply] using congrFun hv_eig i
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hx_eig, hx_ne⟩ |>.mem_spectrum
  rw [graphFilter_def, hcfc, hpoly q]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hq (μ i) (hμ_mem i)]
  · simp [hij]

/-- Definition 2 spectral representation
$H(L) = U\,\mathrm{diag}(h(\lambda_1),\dots,h(\lambda_{|V|}))\,U^{\mathsf{T}}$ using the
ascending GFT basis `gftMatrix hL`. -/
theorem graphFilter_eq_gftMatrix {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) :
    graphFilter hL h = gftMatrix hL * Matrix.diagonal (h ∘ ascEigenvalue hL) * (gftMatrix hL)ᵀ :=
  graphFilter_eq_of_eigendecomp hL (gftMatrix hL) (ascEigenvalue hL)
    (transpose_gftMatrix_mul_self hL) (gftMatrix_mul_transpose_self hL)
    (eq_gftMatrix_mul_diagonal_mul_transpose hL) h

/-- Definition 2 representation for a complex-domain response function `hC : ℂ → ℝ`. -/
theorem graphFilterComplex_eq_gftMatrix {L : Matrix V V ℝ} (hL : L.IsHermitian) (hC : ℂ → ℝ) :
    graphFilterComplex hL hC =
      gftMatrix hL * Matrix.diagonal (fun k ↦ hC (ascEigenvalue hL k : ℂ)) * (gftMatrix hL)ᵀ :=
  graphFilter_eq_gftMatrix hL (fun μ : ℝ ↦ hC (μ : ℂ))

/-- GFT characterization of graph convolution (Definition 3):
$H(L)\mathbf{x} = U\,\mathrm{diag}(h(\lambda_i))\,U^{\mathsf{T}}\mathbf{x}$. -/
theorem graphConv_graphFilter_eq_igft_gft {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ)
    (x : V → ℝ) :
    graphConv (graphFilter hL h) x = igft hL (fun i ↦ h (ascEigenvalue hL i) * gft hL x i) := by
  rw [graphConv_def, graphFilter_eq_gftMatrix hL h, igft_def, gft_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec_diagonal]

/-- Row-vector graph filtering coincides with column-vector graph convolution for every symmetric
graph filter matrix. -/
theorem vecMul_graphFilter_eq_graphConv {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ)
    (x : V → ℝ) :
    x ᵥ* graphFilter hL h = graphConv (graphFilter hL h) x := by
  rw [graphConv_def, ← Matrix.vecMul_transpose, (isSymm_graphFilter hL h).eq]

/-- Numerator of the $k$-low-pass ratio $\eta_k$:
$\max\{|h(\lambda_{k+1})|, \dots, |h(\lambda_{|V|})|\}$ (in 0-based indexing, `k ≤ j.val`),
equal to `0` when `k ≥ Fintype.card V`. -/
def lpfNumerator {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  if hk : k < Fintype.card V then
    (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ k ≤ j.val).sup'
      ⟨⟨k, hk⟩, by simp⟩ (fun j ↦ |h (ascEigenvalue hL j)|)
  else 0

/-- Denominator of the $k$-low-pass ratio $\eta_k$:
$\min\{|h(\lambda_1)|, \dots, |h(\lambda_k)|\}$ (in 0-based indexing, `i.val < k`),
equal to `0` when `k = 0` or `k > Fintype.card V`. -/
def lpfDenominator {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  if hk : 0 < k ∧ k ≤ Fintype.card V then
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val < k).inf'
      ⟨⟨0, hk.1.trans_le hk.2⟩, by simp [hk.1]⟩ (fun i ↦ |h (ascEigenvalue hL i)|)
  else 0

/-- Low-pass ratio $\eta_k$ from Appendix A. -/
def lpfRatio {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  lpfNumerator hL h k / lpfDenominator hL h k

/-- Definitional expansion of `lpfRatio`. -/
theorem lpfRatio_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ) :
    lpfRatio hL h k = lpfNumerator hL h k / lpfDenominator hL h k :=
  rfl

/-- A graph filter `graphFilter hL h` is $k$-low-pass when `1 ≤ k < |V|`, the
passband denominator $\min_{i < k} |h(\lambda_i)|$ is strictly positive, and $\eta_k \in [0, 1]$. -/
def IsKLowPassFilter {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k < Fintype.card V ∧ 0 < lpfDenominator hL h k ∧ lpfRatio hL h k ∈ Set.Icc 0 1

/-- Definitional expansion of `IsKLowPassFilter`. -/
theorem isKLowPassFilter_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ) :
    IsKLowPassFilter hL h k ↔
      1 ≤ k ∧ k < Fintype.card V ∧ 0 < lpfDenominator hL h k ∧ lpfRatio hL h k ∈ Set.Icc 0 1 :=
  Iff.rfl

/-- Equivalence characterization of `IsKLowPassFilter`: every passband response is nonzero and
every stopband response magnitude is bounded by every passband response magnitude. -/
@[simp, grind =]
theorem isKLowPassFilter_iff {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : ℝ → ℝ) (k : ℕ) :
    IsKLowPassFilter hL h k ↔
      1 ≤ k ∧ k < Fintype.card V ∧
        (∀ i : Fin (Fintype.card V), i.val < k → h (ascEigenvalue hL i) ≠ 0) ∧
        ∀ i j : Fin (Fintype.card V), i.val < k → k ≤ j.val →
          |h (ascEigenvalue hL j)| ≤ |h (ascEigenvalue hL i)| := by
  have hnum_nn : 0 ≤ lpfNumerator hL h k := by
    rw [lpfNumerator]
    split_ifs with hk
    · exact (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin (Fintype.card V) ↦
        |h (ascEigenvalue hL j)|) (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨k, hk⟩, le_rfl⟩))
    · exact le_rfl
  constructor
  · rintro ⟨hk1, hk2, hden, ⟨_, hratio⟩⟩
    have hhk : 0 < k ∧ k ≤ Fintype.card V := ⟨hk1, hk2.le⟩
    rw [lpfRatio_def, div_le_one hden] at hratio
    refine ⟨hk1, hk2, fun i hi ↦ ?_, fun i j hi hj ↦ ?_⟩
    · have hle : lpfDenominator hL h k ≤ |h (ascEigenvalue hL i)| := by
        simp only [lpfDenominator, hhk, and_self, ↓reduceDIte]
        exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      exact abs_pos.mp (hden.trans_le hle)
    · have hjnum : |h (ascEigenvalue hL j)| ≤ lpfNumerator hL h k := by
        simp only [lpfNumerator, hk2, ↓reduceDIte]
        exact Finset.le_sup' (fun j : Fin (Fintype.card V) ↦ |h (ascEigenvalue hL j)|)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have hiden : lpfDenominator hL h k ≤ |h (ascEigenvalue hL i)| := by
        simp only [lpfDenominator, hhk, and_self, ↓reduceDIte]
        exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      exact hjnum.trans (hratio.trans hiden)
  · rintro ⟨hk1, hk2, hnz, hdom⟩
    have hhk : 0 < k ∧ k ≤ Fintype.card V := ⟨hk1, hk2.le⟩
    have hden_pos : 0 < lpfDenominator hL h k := by
      simp only [lpfDenominator, hhk, and_self, ↓reduceDIte]
      exact (Finset.lt_inf'_iff _).mpr fun i hi ↦ abs_pos.mpr (hnz i (Finset.mem_filter.mp hi).2)
    have hnum_le : lpfNumerator hL h k ≤ lpfDenominator hL h k := by
      simp only [lpfNumerator, hk2, ↓reduceDIte, lpfDenominator, hhk, and_self]
      refine Finset.sup'_le _ _ fun j hj ↦ Finset.le_inf' _ _ fun i hi ↦ ?_
      exact hdom i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    refine ⟨hk1, hk2, hden_pos, div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).mpr hnum_le⟩

end SpectralFilter

/-! ### 3. Single-Criterion Normalized Collaborative Filtering (GF-CF) -/

section IdealFilter

variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq I]

/-- Dimension-repaired GF-CF ideal filter term $D_I^{-1/2} \bar{U}\bar{U}^{\mathsf{T}} D_I^{-1/2}$
for Eq. (6), using item-side scaling on both sides. -/
noncomputable def gfcfIdealFilter (R : Matrix U I ℝ) {k : ℕ} (Ubar : Matrix I (Fin k) ℝ) :
    Matrix I I ℝ :=
  invSqrtDiag (1 ᵥ* R) * (Ubar * Ubarᵀ) * invSqrtDiag (1 ᵥ* R)

/-- Definitional expansion of `gfcfIdealFilter`. -/
theorem gfcfIdealFilter_def (R : Matrix U I ℝ) {k : ℕ} (Ubar : Matrix I (Fin k) ℝ) :
    gfcfIdealFilter R Ubar = invSqrtDiag (1 ᵥ* R) * (Ubar * Ubarᵀ) * invSqrtDiag (1 ᵥ* R) :=
  rfl

/-- `gfcfIdealFilter R Ubar` is symmetric for any matrix `Ubar`. -/
theorem isSymm_gfcfIdealFilter (R : Matrix U I ℝ) {k : ℕ} (Ubar : Matrix I (Fin k) ℝ) :
    (gfcfIdealFilter R Ubar).IsSymm := by
  rw [Matrix.IsSymm, gfcfIdealFilter_def, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_invSqrtDiag _).eq, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]

end IdealFilter

section SingleCriterionGF

variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq U] [DecidableEq I]

/-- Symmetric degree-normalized bipartite rating matrix $\tilde{R} = D_U^{-1/2} R D_I^{-1/2}$
with $D_U = \mathrm{diag}(R\mathbf{1})$ and $D_I = \mathrm{diag}(\mathbf{1}^{\mathsf{T}} R)$
under the Moore–Penrose convention `0⁻¹ = 0`. -/
noncomputable def normBipartiteMatrix (R : Matrix U I ℝ) : Matrix U I ℝ :=
  invSqrtDiag (R *ᵥ 1) * R * invSqrtDiag (1 ᵥ* R)

/-- Definitional expansion of `normBipartiteMatrix`. -/
theorem normBipartiteMatrix_def (R : Matrix U I ℝ) :
    normBipartiteMatrix R = invSqrtDiag (R *ᵥ 1) * R * invSqrtDiag (1 ᵥ* R) :=
  rfl

/-- Entrywise evaluation of `normBipartiteMatrix`. -/
@[simp, grind =]
theorem normBipartiteMatrix_apply (R : Matrix U I ℝ) (u : U) (i : I) :
    normBipartiteMatrix R u i =
      (Real.sqrt ((R *ᵥ 1) u))⁻¹ * R u i * (Real.sqrt ((1 ᵥ* R) i))⁻¹ := by
  simp [normBipartiteMatrix_def, invSqrtDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Normalized item--item similarity graph $\tilde{P} = \tilde{R}^{\mathsf{T}} \tilde{R}$. -/
noncomputable def itemSimMatrix (R : Matrix U I ℝ) : Matrix I I ℝ :=
  (normBipartiteMatrix R)ᵀ * normBipartiteMatrix R

/-- Definitional expansion of `itemSimMatrix`. -/
theorem itemSimMatrix_def (R : Matrix U I ℝ) :
    itemSimMatrix R = (normBipartiteMatrix R)ᵀ * normBipartiteMatrix R :=
  rfl

/-- `itemSimMatrix R` is symmetric. -/
theorem isSymm_itemSimMatrix (R : Matrix U I ℝ) : (itemSimMatrix R).IsSymm := by
  rw [itemSimMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `itemSimMatrix R` is Hermitian. -/
theorem isHermitian_itemSimMatrix (R : Matrix U I ℝ) : (itemSimMatrix R).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_itemSimMatrix R

/-- `itemSimMatrix R` is positive semidefinite. -/
theorem posSemidef_itemSimMatrix (R : Matrix U I ℝ) : (itemSimMatrix R).PosSemidef := by
  rw [itemSimMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (normBipartiteMatrix R)

/-- Every entry of `itemSimMatrix R` is nonnegative when `R` is entrywise nonnegative. -/
theorem itemSimMatrix_nonneg {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i) (i j : I) :
    0 ≤ itemSimMatrix R i j := by
  rw [itemSimMatrix_def, Matrix.mul_apply]
  refine Finset.sum_nonneg fun u _ ↦ mul_nonneg ?_ ?_
  · rw [Matrix.transpose_apply, normBipartiteMatrix_apply]
    exact mul_nonneg (mul_nonneg (by positivity) (hR u i)) (by positivity)
  · rw [normBipartiteMatrix_apply]
    exact mul_nonneg (mul_nonneg (by positivity) (hR u j)) (by positivity)

/-- Cauchy–Schwarz contraction bound: for every entrywise nonnegative rating matrix `R`,
$\mathbf{z}^{\mathsf{T}} \tilde{P} \mathbf{z} \le \|\mathbf{z}\|_2^2$. -/
theorem dotProduct_itemSimMatrix_mulVec_le {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (z : I → ℝ) :
    dotProduct z (itemSimMatrix R *ᵥ z) ≤ dotProduct z z := by
  have hquad :
      dotProduct z (itemSimMatrix R *ᵥ z) =
        ∑ u : U, (∑ i : I, normBipartiteMatrix R u i * z i) ^ 2 := by
    rw [itemSimMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    simp only [dotProduct, Matrix.mulVec, sq]
  have hrow_le :
      ∀ u : U, (∑ i : I, normBipartiteMatrix R u i * z i) ^ 2 ≤
        ∑ i : I, (if (1 ᵥ* R) i = 0 then 0 else R u i / (1 ᵥ* R) i) * z i ^ 2 := by
    intro u
    let dU : ℝ := (R *ᵥ 1) u
    have hdU_nn : 0 ≤ dU := by
      simp only [dU, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      exact Finset.sum_nonneg fun i _ ↦ hR u i
    by_cases hdU0 : dU = 0
    · have hzero : ∀ i : I, R u i = 0 := fun i ↦ by
        have hsum0 : ∑ j : I, R u j = 0 := by
          simpa [dU, Matrix.mulVec, dotProduct] using hdU0
        exact le_antisymm
          ((Finset.single_le_sum (fun j _ ↦ hR u j) (Finset.mem_univ i)).trans_eq hsum0) (hR u i)
      have hLHS : ∑ i : I, normBipartiteMatrix R u i * z i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [normBipartiteMatrix_apply, hzero i]
      rw [hLHS, zero_pow two_ne_zero]
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
      split_ifs
      · exact le_rfl
      · refine div_nonneg (hR u i) ?_
        simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
        exact Finset.sum_nonneg fun v _ ↦ hR v i
    · have hdU_pos : 0 < dU := lt_of_le_of_ne hdU_nn (Ne.symm hdU0)
      let a : I → ℝ := fun i ↦ Real.sqrt (R u i / dU)
      let b : I → ℝ := fun i ↦
        if (1 ᵥ* R) i = 0 then 0 else Real.sqrt (R u i / (1 ᵥ* R) i) * z i
      have hprod : ∀ i : I, normBipartiteMatrix R u i * z i = a i * b i := fun i ↦ by
        let dI : ℝ := (1 ᵥ* R) i
        have hdI_nn : 0 ≤ dI := by
          simp only [dI, Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
          exact Finset.sum_nonneg fun v _ ↦ hR v i
        by_cases hdI0 : dI = 0
        · have hRui0 : R u i = 0 := by
            have hsum0 : ∑ v : U, R v i = 0 := by
              simpa [dI, Matrix.vecMul, dotProduct] using hdI0
            exact le_antisymm
              ((Finset.single_le_sum (fun v _ ↦ hR v i) (Finset.mem_univ u)).trans_eq hsum0)
              (hR u i)
          simp [normBipartiteMatrix_apply, b, dI, hdI0, hRui0]
        · rw [normBipartiteMatrix_apply]
          change (Real.sqrt dU)⁻¹ * R u i * (Real.sqrt dI)⁻¹ * z i =
            Real.sqrt (R u i / dU) * (if dI = 0 then 0 else Real.sqrt (R u i / dI) * z i)
          simp only [hdI0, ↓reduceIte, Real.sqrt_div (hR u i)]
          have hsq : Real.sqrt (R u i) * Real.sqrt (R u i) = R u i :=
            Real.mul_self_sqrt (hR u i)
          calc
            (Real.sqrt dU)⁻¹ * R u i * (Real.sqrt dI)⁻¹ * z i
                = (Real.sqrt dU)⁻¹ * (Real.sqrt (R u i) * Real.sqrt (R u i)) *
                    (Real.sqrt dI)⁻¹ * z i := by rw [hsq]
            _ = Real.sqrt (R u i) / Real.sqrt dU * (Real.sqrt (R u i) / Real.sqrt dI * z i) := by
                  ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
      have ha_sq : ∑ i : I, a i ^ 2 = 1 := by
        have ha_eq : ∀ i : I, a i ^ 2 = R u i / dU := fun i ↦
          Real.sq_sqrt (div_nonneg (hR u i) hdU_pos.le)
        simp_rw [ha_eq, ← Finset.sum_div]
        have hsum_eq : ∑ i : I, R u i = dU := by simp [dU, Matrix.mulVec, dotProduct]
        rw [hsum_eq, div_self hdU_pos.ne']
      have hb_sq :
          ∑ i : I, b i ^ 2 =
            ∑ i : I, (if (1 ᵥ* R) i = 0 then 0 else R u i / (1 ᵥ* R) i) * z i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hdI0 : (1 ᵥ* R) i = 0
        · simp [b, hdI0]
        · have hdI_nn : 0 ≤ (1 ᵥ* R) i := by
            simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
            exact Finset.sum_nonneg fun v _ ↦ hR v i
          have hsqb : (Real.sqrt (R u i / (1 ᵥ* R) i)) ^ 2 = R u i / (1 ᵥ* R) i :=
            Real.sq_sqrt (div_nonneg (hR u i) hdI_nn)
          simp only [b, hdI0, ↓reduceIte, mul_pow, hsqb]
      have hsum_ab : ∑ i : I, normBipartiteMatrix R u i * z i = ∑ i : I, a i * b i :=
        Finset.sum_congr rfl fun i _ ↦ hprod i
      rw [hsum_ab]
      calc
        (∑ i : I, a i * b i) ^ 2 ≤ (∑ i : I, a i ^ 2) * ∑ i : I, b i ^ 2 := hcs
        _ = ∑ i : I, (if (1 ᵥ* R) i = 0 then 0 else R u i / (1 ᵥ* R) i) * z i ^ 2 := by
          rw [ha_sq, one_mul, hb_sq]
  rw [hquad]
  calc
    ∑ u : U, (∑ i : I, normBipartiteMatrix R u i * z i) ^ 2
        ≤ ∑ u : U, ∑ i : I, (if (1 ᵥ* R) i = 0 then 0 else R u i / (1 ᵥ* R) i) * z i ^ 2 :=
      Finset.sum_le_sum fun u _ ↦ hrow_le u
    _ = ∑ i : I, (∑ u : U, if (1 ᵥ* R) i = 0 then 0 else R u i / (1 ᵥ* R) i) * z i ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ i : I, z i ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hdI0 : (1 ᵥ* R) i = 0
      · simp [hdI0, sq_nonneg]
      · have hsum_col : ∑ u : U, R u i / (1 ᵥ* R) i = 1 := by
          rw [← Finset.sum_div]
          have hcol : ∑ u : U, R u i = (1 ᵥ* R) i := by simp [Matrix.vecMul, dotProduct]
          rw [hcol, div_self hdI0]
        simp only [hdI0, ↓reduceIte, hsum_col, one_mul, le_rfl]
    _ = dotProduct z z := by simp [dotProduct, sq]

/-- Every eigenvalue of $\tilde{P} = \tilde{R}^{\mathsf{T}} \tilde{R}$ lies in `[0, 1]`
when `R` is entrywise nonnegative. -/
theorem spectrum_itemSimMatrix_subset_Icc {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i) :
    spectrum ℝ (itemSimMatrix R) ⊆ Set.Icc 0 1 := by
  let hP := isHermitian_itemSimMatrix R
  intro μ hμ
  rw [hP.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨k, rfl⟩ := hμ
  refine ⟨(posSemidef_itemSimMatrix R).eigenvalues_nonneg k, ?_⟩
  let z : I → ℝ := ⇑(hP.eigenvectorBasis k)
  have hnorm : dotProduct z z = 1 := by
    have hinner : ⟪hP.eigenvectorBasis k, hP.eigenvectorBasis k⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hP.eigenvectorBasis.orthonormal.1 k, one_pow]
    simpa only [z, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
      hinner
  have heig : itemSimMatrix R *ᵥ z = hP.eigenvalues k • z := hP.mulVec_eigenvectorBasis k
  have hval : dotProduct z (itemSimMatrix R *ᵥ z) = hP.eigenvalues k := by
    rw [heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
  linarith [dotProduct_itemSimMatrix_mulVec_le hR z]

/-- Every eigenvalue of $L = I - \tilde{P}$ lies in `[0, 1]` when `R` is entrywise nonnegative. -/
theorem spectrum_one_sub_itemSimMatrix_subset_Icc {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i) :
    spectrum ℝ (1 - itemSimMatrix R) ⊆ Set.Icc 0 1 := by
  let hP := isHermitian_itemSimMatrix R
  let hL : (1 - itemSimMatrix R).IsHermitian := (Matrix.isHermitian_one).sub hP
  intro μ hμ
  rw [hL.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨k, rfl⟩ := hμ
  let z : I → ℝ := ⇑(hL.eigenvectorBasis k)
  have hnorm : dotProduct z z = 1 := by
    have hinner : ⟪hL.eigenvectorBasis k, hL.eigenvectorBasis k⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hL.eigenvectorBasis.orthonormal.1 k, one_pow]
    simpa only [z, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
      hinner
  have heig : (1 - itemSimMatrix R) *ᵥ z = hL.eigenvalues k • z := hL.mulVec_eigenvectorBasis k
  have hquad : dotProduct z (itemSimMatrix R *ᵥ z) = 1 - hL.eigenvalues k := by
    have h1 : dotProduct z ((1 - itemSimMatrix R) *ᵥ z) = hL.eigenvalues k := by
      rw [heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm] at h1
    linarith
  have hpsd : 0 ≤ dotProduct z (itemSimMatrix R *ᵥ z) := by
    simpa only [star_trivial] using (posSemidef_itemSimMatrix R).dotProduct_mulVec_nonneg z
  have hle : dotProduct z (itemSimMatrix R *ᵥ z) ≤ 1 := by
    simpa only [hnorm] using dotProduct_itemSimMatrix_mulVec_le hR z
  exact ⟨by linarith, by linarith⟩

/-- Single-criterion GF-CF recommendation score matrix
$R (\tilde{P} + \alpha\, \mathrm{idealFilter})$ (repaired Eq. (6)). -/
noncomputable def gfcfScores (R : Matrix U I ℝ) {k : ℕ} (Ubar : Matrix I (Fin k) ℝ) (α : ℝ) :
    Matrix U I ℝ :=
  R * (itemSimMatrix R + α • gfcfIdealFilter R Ubar)

/-- Definitional expansion of `gfcfScores`. -/
theorem gfcfScores_def (R : Matrix U I ℝ) {k : ℕ} (Ubar : Matrix I (Fin k) ℝ) (α : ℝ) :
    gfcfScores R Ubar α = R * (itemSimMatrix R + α • gfcfIdealFilter R Ubar) :=
  rfl

/-- User-row evaluation of `gfcfScores`. -/
@[simp, grind =]
theorem gfcfScores_row (R : Matrix U I ℝ) {k : ℕ} (Ubar : Matrix I (Fin k) ℝ) (α : ℝ) (u : U) :
    (gfcfScores R Ubar α) u = (R u) ᵥ* (itemSimMatrix R + α • gfcfIdealFilter R Ubar) := by
  ext i
  simp [gfcfScores_def, Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- Multi-criteria extension $\text{GF-CF}_{\text{MC}}$ (Section 4.1, Appendix E.2
`\label{app:gfcf_mc}`): runs GF-CF separately on each criterion rating matrix and sums. -/
noncomputable def gfcfMCScores {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) {k : ℕ}
    (Ubar : Fin (C + 1) → Matrix I (Fin k) ℝ) (α : ℝ) : Matrix U I ℝ :=
  ∑ c : Fin (C + 1), gfcfScores (R c) (Ubar c) α

/-- Definitional expansion of `gfcfMCScores`. -/
theorem gfcfMCScores_def {C : ℕ} (R : Fin (C + 1) → Matrix U I ℝ) {k : ℕ}
    (Ubar : Fin (C + 1) → Matrix I (Fin k) ℝ) (α : ℝ) :
    gfcfMCScores R Ubar α = ∑ c : Fin (C + 1), gfcfScores (R c) (Ubar c) α :=
  rfl

end SingleCriterionGF

end

end Papers.arxiv_2502_09046
