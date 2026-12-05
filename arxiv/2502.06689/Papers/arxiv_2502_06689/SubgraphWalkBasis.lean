module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Sule, Wojciech Czaja, "Neumann
   eigenmaps for landmark embedding", arXiv:2502.06689 (v1), https://arxiv.org/abs/2502.06689.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2502_06689.SubgraphLaplacian

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Normalized Neumann Laplacian, Reflecting Random Walk, and Spectral Basis

This module formalizes the normalized Neumann Laplacian $\mathcal{N} = T_S^{-1/2} L_S^N T_S^{-1/2}$,
the reflecting random walk transition matrix $R = T_S^{-1/2} (I - \mathcal{N}) T_S^{1/2}$,
Proposition 3.2 (row-stochasticity of $R$), Remark 3.2 (rescaled Nyström boundary extension), and
the coherent orthonormal eigenbasis (`neumannBasis`, `neumannSigma`) of $I - \mathcal{N}$ for
*Neumann eigenmaps for landmark embedding* (`arXiv:2502.06689v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_06689.sqrtSubgraphDegMatrix`,
  `Papers.arxiv_2502_06689.invSqrtSubgraphDegMatrix`: diagonal matrices $T_S^{1/2}$ and
  $T_S^{-1/2}$ on $S$ and their algebraic identities with `subgraphDegMatrix`.
* `Papers.arxiv_2502_06689.normNeumannLapMatrix`: normalized Neumann Laplacian
  $\mathcal{N} = T_S^{-1/2} L_S^N T_S^{-1/2}$, its symmetry, positive semidefiniteness, and
  stationary kernel vector $T_S^{1/2} \mathbf{1}$.
* `Papers.arxiv_2502_06689.neumannWalkMatrix`,
  `Papers.arxiv_2502_06689.neumannWalkMatrix_pow`,
  `Papers.arxiv_2502_06689.neumannWalkMatrix_eq_add_reflection`,
  `Papers.arxiv_2502_06689.neumannWalkMatrix_mem_rowStochastic`: reflecting Neumann random
  walk transition matrix $R$, its power similarity, one-step reflection formula, and
  row-stochasticity.
* `Papers.arxiv_2502_06689.rescaledNeumannExtend`,
  `Papers.arxiv_2502_06689.rescaledNeumannExtend_boundary_apply`: rescaled Nyström boundary
  extension to $V^* = S \cup \delta S$ and exact boundary ratio $\frac{d(x)}{\partial d(x)}$.
* `Papers.arxiv_2502_06689.neumannBasis`, `Papers.arxiv_2502_06689.neumannSigma`: coherent
  orthonormal eigenbasis of $I - \mathcal{N}$ on `EuclideanSpace ℝ S` with leading stationary mode
  $x \mapsto \sqrt{d(x) / \mathrm{vol}(S)}$ at index $0$ and antitone eigenvalues in $[-1, 1]$.

## Source correspondence

* Section 3, Proposition 3.2, Remark 3.2, and Appendix C (`main.tex` lines 229–266, 367–382):
  `normNeumannLapMatrix`, `neumannWalkMatrix`, `neumannWalkMatrix_eq_add_reflection`,
  `neumannWalkMatrix_mem_rowStochastic`, `rescaledNeumannExtend`, `neumannBasis`, `neumannSigma`.

## Formalization Notes

* In Remark 3.2 (`main.tex` lines 261–266), the boundary extension of a normalized eigenvector $g$
  of $\mathcal{N}$ via $u = T_S^{-1/2} g$ satisfies
  $g(x) = \frac{d(x)}{\partial d(x)} \sum_{y \in S} \frac{w(x,y)}{\sqrt{d(x) d(y)}} g(y)$ for
  $x \in \delta S$ (`rescaledNeumannExtend_boundary_apply`), specializing to the unscaled Nyström
  sum when $\partial d(x) = d(x)$ (`rescaledNeumannExtend_boundary_apply_of_eq`).
-/

public section

open Finset Matrix
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2502_06689

/-! ### Section 3: Normalized Neumann Laplacian, Random Walk, and Nyström Extension -/

section NormalizedNeumannAndRandomWalk

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Square-root ambient degree matrix $T_S^{1/2} = \mathrm{diag}(\sqrt{d(x)})_{x \in S}$. -/
@[expose] noncomputable def sqrtSubgraphDegMatrix (W : Matrix V V ℝ) (S : Finset V) :
    Matrix S S ℝ := Matrix.diagonal fun x : S ↦ Real.sqrt (vertexDegree W x.1)

/-- Definitional unfolding of `sqrtSubgraphDegMatrix`. -/
theorem sqrtSubgraphDegMatrix_def (W : Matrix V V ℝ) (S : Finset V) :
    sqrtSubgraphDegMatrix W S = Matrix.diagonal fun x : S ↦ Real.sqrt (vertexDegree W x.1) := rfl

/-- Diagonal entry of `sqrtSubgraphDegMatrix W S`. -/
@[simp, grind =]
theorem sqrtSubgraphDegMatrix_apply_self (W : Matrix V V ℝ) (S : Finset V) (x : S) :
    sqrtSubgraphDegMatrix W S x x = Real.sqrt (vertexDegree W x.1) := by
  simp [sqrtSubgraphDegMatrix]

/-- Off-diagonal entry of `sqrtSubgraphDegMatrix W S`. -/
@[simp, grind =]
theorem sqrtSubgraphDegMatrix_apply_of_ne (W : Matrix V V ℝ) (S : Finset V) {x y : S}
    (h : x ≠ y) : sqrtSubgraphDegMatrix W S x y = 0 := by simp [sqrtSubgraphDegMatrix, h]

/-- Action of `sqrtSubgraphDegMatrix W S` on a vector. -/
@[simp, grind =]
theorem sqrtSubgraphDegMatrix_mulVec_apply (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ)
    (x : S) : (sqrtSubgraphDegMatrix W S *ᵥ u) x = Real.sqrt (vertexDegree W x.1) * u x := by
  rw [sqrtSubgraphDegMatrix, Matrix.mulVec_diagonal]

/-- Symmetry of `sqrtSubgraphDegMatrix W S`. -/
theorem isSymm_sqrtSubgraphDegMatrix (W : Matrix V V ℝ) (S : Finset V) :
    (sqrtSubgraphDegMatrix W S).IsSymm := Matrix.isSymm_diagonal _

/-- Transpose of `sqrtSubgraphDegMatrix W S`. -/
@[simp, grind =]
theorem transpose_sqrtSubgraphDegMatrix (W : Matrix V V ℝ) (S : Finset V) :
    (sqrtSubgraphDegMatrix W S)ᵀ = sqrtSubgraphDegMatrix W S := isSymm_sqrtSubgraphDegMatrix W S

/-- Inverse square-root degree matrix $T_S^{-1/2} = \mathrm{diag}(\sqrt{d(x)}^{-1})_{x \in S}$. -/
@[expose] noncomputable def invSqrtSubgraphDegMatrix (W : Matrix V V ℝ) (S : Finset V) :
    Matrix S S ℝ := Matrix.diagonal fun x : S ↦ (Real.sqrt (vertexDegree W x.1))⁻¹

/-- Definitional unfolding of `invSqrtSubgraphDegMatrix`. -/
theorem invSqrtSubgraphDegMatrix_def (W : Matrix V V ℝ) (S : Finset V) :
    invSqrtSubgraphDegMatrix W S =
      Matrix.diagonal fun x : S ↦ (Real.sqrt (vertexDegree W x.1))⁻¹ := rfl

/-- Diagonal entry of `invSqrtSubgraphDegMatrix W S`. -/
@[simp, grind =]
theorem invSqrtSubgraphDegMatrix_apply_self (W : Matrix V V ℝ) (S : Finset V) (x : S) :
    invSqrtSubgraphDegMatrix W S x x = (Real.sqrt (vertexDegree W x.1))⁻¹ := by
  simp [invSqrtSubgraphDegMatrix]

/-- Off-diagonal entry of `invSqrtSubgraphDegMatrix W S`. -/
@[simp, grind =]
theorem invSqrtSubgraphDegMatrix_apply_of_ne (W : Matrix V V ℝ) (S : Finset V) {x y : S}
    (h : x ≠ y) : invSqrtSubgraphDegMatrix W S x y = 0 := by simp [invSqrtSubgraphDegMatrix, h]

/-- Action of `invSqrtSubgraphDegMatrix W S` on a vector. -/
@[simp, grind =]
theorem invSqrtSubgraphDegMatrix_mulVec_apply (W : Matrix V V ℝ) (S : Finset V) (u : S → ℝ)
    (x : S) :
    (invSqrtSubgraphDegMatrix W S *ᵥ u) x = (Real.sqrt (vertexDegree W x.1))⁻¹ * u x := by
  rw [invSqrtSubgraphDegMatrix, Matrix.mulVec_diagonal]

/-- Symmetry of `invSqrtSubgraphDegMatrix W S`. -/
theorem isSymm_invSqrtSubgraphDegMatrix (W : Matrix V V ℝ) (S : Finset V) :
    (invSqrtSubgraphDegMatrix W S).IsSymm := Matrix.isSymm_diagonal _

/-- Transpose of `invSqrtSubgraphDegMatrix W S`. -/
@[simp, grind =]
theorem transpose_invSqrtSubgraphDegMatrix (W : Matrix V V ℝ) (S : Finset V) :
    (invSqrtSubgraphDegMatrix W S)ᵀ = invSqrtSubgraphDegMatrix W S :=
  isSymm_invSqrtSubgraphDegMatrix W S

/-- Invertibility of `subgraphDegMatrix W S` when ambient degrees on $S$ are positive. -/
theorem isUnit_subgraphDegMatrix {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) : IsUnit (subgraphDegMatrix W S) := by
  rw [subgraphDegMatrix_eq_diagonal, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr fun x ↦ (hd x.1 x.2).ne'.isUnit

/-- Diagonal formula for `(subgraphDegMatrix W S)⁻¹` under positive ambient degrees on $S$. -/
theorem inv_subgraphDegMatrix_eq_diagonal {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    (subgraphDegMatrix W S)⁻¹ = Matrix.diagonal fun x : S ↦ (vertexDegree W x.1)⁻¹ := by
  rw [subgraphDegMatrix_eq_diagonal, Matrix.inv_diagonal]
  have hunit : IsUnit (fun x : S ↦ vertexDegree W x.1) :=
    Pi.isUnit_iff.mpr fun x ↦ (hd x.1 x.2).ne'.isUnit
  have hinv : Ring.inverse (fun x : S ↦ vertexDegree W x.1) =
      fun x : S ↦ (vertexDegree W x.1)⁻¹ := by
    ext x
    have hx : vertexDegree W x.1 ≠ 0 := (hd x.1 x.2).ne'
    have hprod : Ring.inverse (fun x : S ↦ vertexDegree W x.1) x * vertexDegree W x.1 = 1 :=
      congr_fun (Ring.inverse_mul_cancel _ hunit) x
    exact mul_right_cancel₀ hx (hprod.trans (inv_mul_cancel₀ hx).symm)
  rw [hinv]

/-- Product identity $T_S^{1/2} T_S^{-1/2} = I$ under positive ambient degrees on $S$. -/
theorem sqrtSubgraphDegMatrix_mul_invSqrt {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    sqrtSubgraphDegMatrix W S * invSqrtSubgraphDegMatrix W S = 1 := by
  rw [sqrtSubgraphDegMatrix, invSqrtSubgraphDegMatrix, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd x.1 x.2)).ne'

/-- Product identity $T_S^{-1/2} T_S^{1/2} = I$ under positive ambient degrees on $S$. -/
theorem invSqrt_mul_sqrtSubgraphDegMatrix {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    invSqrtSubgraphDegMatrix W S * sqrtSubgraphDegMatrix W S = 1 := by
  rw [sqrtSubgraphDegMatrix, invSqrtSubgraphDegMatrix, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd x.1 x.2)).ne'

/-- Product identity $T_S^{1/2} T_S^{1/2} = T_S$ when ambient degrees on $S$ are nonnegative. -/
theorem sqrtSubgraphDegMatrix_mul_self {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 ≤ vertexDegree W x) :
    sqrtSubgraphDegMatrix W S * sqrtSubgraphDegMatrix W S = subgraphDegMatrix W S := by
  rw [sqrtSubgraphDegMatrix, Matrix.diagonal_mul_diagonal, subgraphDegMatrix_eq_diagonal]
  congr 1; ext x; exact Real.mul_self_sqrt (hd x.1 x.2)

/-- Product identity $T_S^{-1/2} T_S^{-1/2} = T_S^{-1}$ under positive ambient degrees on $S$. -/
theorem invSqrtSubgraphDegMatrix_mul_self {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    invSqrtSubgraphDegMatrix W S * invSqrtSubgraphDegMatrix W S = (subgraphDegMatrix W S)⁻¹ := by
  rw [invSqrtSubgraphDegMatrix, Matrix.diagonal_mul_diagonal, inv_subgraphDegMatrix_eq_diagonal hd]
  congr 1; ext x; rw [← mul_inv, Real.mul_self_sqrt (hd x.1 x.2).le]

/-- Product identity $T_S T_S^{-1/2} = T_S^{1/2}$ under positive ambient degrees on $S$. -/
theorem subgraphDegMatrix_mul_invSqrt {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    subgraphDegMatrix W S * invSqrtSubgraphDegMatrix W S = sqrtSubgraphDegMatrix W S := by
  rw [← sqrtSubgraphDegMatrix_mul_self (fun x hx ↦ (hd x hx).le), Matrix.mul_assoc,
    sqrtSubgraphDegMatrix_mul_invSqrt hd, Matrix.mul_one]

/-- Product identity $T_S^{1/2} T_S^{-1} T_S^{1/2} = I$ under positive ambient degrees on $S$. -/
theorem sqrt_mul_inv_subgraphDegMatrix_mul_sqrt {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    sqrtSubgraphDegMatrix W S * (subgraphDegMatrix W S)⁻¹ * sqrtSubgraphDegMatrix W S = 1 := by
  rw [← invSqrtSubgraphDegMatrix_mul_self hd, ← Matrix.mul_assoc,
    sqrtSubgraphDegMatrix_mul_invSqrt hd, Matrix.one_mul, invSqrt_mul_sqrtSubgraphDegMatrix hd]

/-- Normalized Neumann Laplacian $\mathcal{N} = T_S^{-1/2} L_S^N T_S^{-1/2}$. -/
@[expose] noncomputable def normNeumannLapMatrix (W : Matrix V V ℝ) (S : Finset V) :
    Matrix S S ℝ :=
  invSqrtSubgraphDegMatrix W S * neumannLapMatrix W S * invSqrtSubgraphDegMatrix W S

/-- Definitional unfolding of `normNeumannLapMatrix`. -/
theorem normNeumannLapMatrix_def (W : Matrix V V ℝ) (S : Finset V) :
    normNeumannLapMatrix W S =
      invSqrtSubgraphDegMatrix W S * neumannLapMatrix W S * invSqrtSubgraphDegMatrix W S := rfl

/-- Symmetry of `normNeumannLapMatrix W S` when $W$ is symmetric. -/
theorem isSymm_normNeumannLapMatrix {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V) :
    (normNeumannLapMatrix W S).IsSymm := by
  rw [normNeumannLapMatrix, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    transpose_invSqrtSubgraphDegMatrix, (isSymm_neumannLapMatrix hW S).eq, Matrix.mul_assoc]

/-- Hermitian property of `normNeumannLapMatrix W S` when $W$ is symmetric. -/
theorem isHermitian_normNeumannLapMatrix {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V) :
    (normNeumannLapMatrix W S).IsHermitian := isSymm_normNeumannLapMatrix hW S

/-- Positive semidefiniteness of `normNeumannLapMatrix W S` for symmetric nonnegative weights. -/
theorem posSemidef_normNeumannLapMatrix {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b) :
    (normNeumannLapMatrix W S).PosSemidef := by
  have hpsd := (posSemidef_neumannLapMatrix hW_symm hW_nonneg).conjTranspose_mul_mul_same
    (invSqrtSubgraphDegMatrix W S)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_invSqrtSubgraphDegMatrix] at hpsd

/-- $T_S^{1/2} \mathbf{1}$ lies in the kernel of `normNeumannLapMatrix W S`. -/
theorem normNeumannLapMatrix_mulVec_sqrtDeg {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    normNeumannLapMatrix W S *ᵥ (sqrtSubgraphDegMatrix W S *ᵥ 1) = 0 := by
  rw [normNeumannLapMatrix, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec (sqrtSubgraphDegMatrix W S *ᵥ 1) (invSqrtSubgraphDegMatrix W S)
      (neumannLapMatrix W S * invSqrtSubgraphDegMatrix W S),
    ← Matrix.mulVec_mulVec (sqrtSubgraphDegMatrix W S *ᵥ 1) (neumannLapMatrix W S)
      (invSqrtSubgraphDegMatrix W S),
    Matrix.mulVec_mulVec 1 (invSqrtSubgraphDegMatrix W S) (sqrtSubgraphDegMatrix W S),
    invSqrt_mul_sqrtSubgraphDegMatrix hd, Matrix.one_mulVec,
    neumannLapMatrix_mulVec_one hW_symm hW_nonneg, Matrix.mulVec_zero]

/-- Reflecting Neumann random walk transition matrix
$R = T_S^{-1/2} (I - \mathcal{N}) T_S^{1/2}$. -/
@[expose] noncomputable def neumannWalkMatrix (W : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  invSqrtSubgraphDegMatrix W S * (1 - normNeumannLapMatrix W S) * sqrtSubgraphDegMatrix W S

/-- Definitional unfolding of `neumannWalkMatrix`. -/
theorem neumannWalkMatrix_def (W : Matrix V V ℝ) (S : Finset V) :
    neumannWalkMatrix W S =
      invSqrtSubgraphDegMatrix W S * (1 - normNeumannLapMatrix W S) *
        sqrtSubgraphDegMatrix W S := rfl

/-- Power similarity identity $R^t = T_S^{-1/2} (I - \mathcal{N})^t T_S^{1/2}$. -/
theorem neumannWalkMatrix_pow {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (t : ℕ) :
    neumannWalkMatrix W S ^ t =
      invSqrtSubgraphDegMatrix W S * (1 - normNeumannLapMatrix W S) ^ t *
        sqrtSubgraphDegMatrix W S := by
  induction t with
  | zero => simp [invSqrt_mul_sqrtSubgraphDegMatrix hd]
  | succ t ih =>
    rw [pow_succ, ih, neumannWalkMatrix, pow_succ]
    calc
      invSqrtSubgraphDegMatrix W S * (1 - normNeumannLapMatrix W S) ^ t *
          sqrtSubgraphDegMatrix W S *
          (invSqrtSubgraphDegMatrix W S * (1 - normNeumannLapMatrix W S) *
            sqrtSubgraphDegMatrix W S)
          = invSqrtSubgraphDegMatrix W S * (1 - normNeumannLapMatrix W S) ^ t *
              (sqrtSubgraphDegMatrix W S * invSqrtSubgraphDegMatrix W S) *
              (1 - normNeumannLapMatrix W S) * sqrtSubgraphDegMatrix W S := by
            simp only [Matrix.mul_assoc]
      _ = invSqrtSubgraphDegMatrix W S *
            ((1 - normNeumannLapMatrix W S) ^ t * (1 - normNeumannLapMatrix W S)) *
            sqrtSubgraphDegMatrix W S := by
            rw [sqrtSubgraphDegMatrix_mul_invSqrt hd, Matrix.mul_one]
            simp only [Matrix.mul_assoc]

/-- Decomposition $R = T_S^{-1} W_S + T_S^{-1} B_S^\top (T_S^\delta)^{-1} B_S$. -/
theorem neumannWalkMatrix_eq_add_reflection {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    neumannWalkMatrix W S =
      (subgraphDegMatrix W S)⁻¹ * subgraphWeight W S +
        (subgraphDegMatrix W S)⁻¹ * (boundaryMatrix W S)ᵀ * (boundaryDegMatrix W S)⁻¹ *
          boundaryMatrix W S := by
  have h1 : neumannWalkMatrix W S = 1 - (subgraphDegMatrix W S)⁻¹ * neumannLapMatrix W S := by
    rw [neumannWalkMatrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      invSqrt_mul_sqrtSubgraphDegMatrix hd, normNeumannLapMatrix]
    congr 1
    calc
      invSqrtSubgraphDegMatrix W S *
          (invSqrtSubgraphDegMatrix W S * neumannLapMatrix W S * invSqrtSubgraphDegMatrix W S) *
          sqrtSubgraphDegMatrix W S
          = (invSqrtSubgraphDegMatrix W S * invSqrtSubgraphDegMatrix W S) * neumannLapMatrix W S *
              (invSqrtSubgraphDegMatrix W S * sqrtSubgraphDegMatrix W S) := by
            simp only [Matrix.mul_assoc]
      _ = (subgraphDegMatrix W S)⁻¹ * neumannLapMatrix W S := by
            rw [invSqrtSubgraphDegMatrix_mul_self hd, invSqrt_mul_sqrtSubgraphDegMatrix hd,
              Matrix.mul_one]
  have hT : (subgraphDegMatrix W S)⁻¹ * subgraphDegMatrix W S = 1 := by
    rw [inv_subgraphDegMatrix_eq_diagonal hd, subgraphDegMatrix_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with x
    exact inv_mul_cancel₀ (hd x.1 x.2).ne'
  rw [h1, neumannLapMatrix_def, dirichletLapMatrix_eq_sub, Matrix.mul_sub, Matrix.mul_sub, hT]
  abel_nf
  simp only [Matrix.mul_assoc]

/-- Entrywise formula for `neumannWalkMatrix W S`. -/
theorem neumannWalkMatrix_apply {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (x z : S) :
    neumannWalkMatrix W S x z =
      (vertexDegree W x.1)⁻¹ *
        (W x.1 z.1 +
          ∑ y : boundaryVertices W S, W x.1 y.1 * (boundaryDegVec W S y)⁻¹ * W y.1 z.1) := by
  rw [neumannWalkMatrix_eq_add_reflection hd, inv_subgraphDegMatrix_eq_diagonal hd,
    inv_boundaryDegMatrix_eq_diagonal hW_symm hW_nonneg, Matrix.add_apply]
  have h1 : (Matrix.diagonal (fun a : S ↦ (vertexDegree W a.1)⁻¹) * subgraphWeight W S) x z =
      (vertexDegree W x.1)⁻¹ * W x.1 z.1 := by simp [Matrix.diagonal_mul]
  have h2 : (Matrix.diagonal (fun a : S ↦ (vertexDegree W a.1)⁻¹) * (boundaryMatrix W S)ᵀ *
      Matrix.diagonal (fun y ↦ (boundaryDegVec W S y)⁻¹) * boundaryMatrix W S) x z =
      (vertexDegree W x.1)⁻¹ *
        ∑ y : boundaryVertices W S, W x.1 y.1 * (boundaryDegVec W S y)⁻¹ * W y.1 z.1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hxy : W x.1 y.1 = W y.1 x.1 := hW_symm.apply y.1 x.1
    simp [Matrix.diagonal_mul, ← hxy, mul_assoc]
  rw [h1, h2, mul_add]

/-- Row-sum conservation $R \mathbf{1} = \mathbf{1}$ for `neumannWalkMatrix W S`. -/
theorem neumannWalkMatrix_mulVec_one {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    neumannWalkMatrix W S *ᵥ 1 = 1 := by
  rw [neumannWalkMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, normNeumannLapMatrix_mulVec_sqrtDeg hW_symm hW_nonneg hd,
    sub_zero, Matrix.mulVec_mulVec, invSqrt_mul_sqrtSubgraphDegMatrix hd, Matrix.one_mulVec]

/-- Entrywise nonnegativity of `neumannWalkMatrix W S`. -/
theorem neumannWalkMatrix_nonneg {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (x z : S) :
    0 ≤ neumannWalkMatrix W S x z := by
  rw [neumannWalkMatrix_apply hW_symm hW_nonneg hd]
  refine mul_nonneg (inv_nonneg.mpr (hd x.1 x.2).le) (add_nonneg (hW_nonneg _ _) ?_)
  refine Finset.sum_nonneg fun y _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hW_nonneg _ _)
    (inv_nonneg.mpr (boundaryDegVec_pos hW_symm hW_nonneg y).le)) (hW_nonneg _ _)

/-- `neumannWalkMatrix W S` is row-stochastic (`Matrix.rowStochastic ℝ S`). -/
theorem neumannWalkMatrix_mem_rowStochastic {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    neumannWalkMatrix W S ∈ Matrix.rowStochastic ℝ S :=
  ⟨neumannWalkMatrix_nonneg hW_symm hW_nonneg hd,
    neumannWalkMatrix_mulVec_one hW_symm hW_nonneg hd⟩

/-- Rescaled Neumann extension
$x \mapsto \sqrt{d(x)} (\mathrm{neumannExtend}\; (T_S^{-1/2} g))(x)$. -/
@[expose] noncomputable def rescaledNeumannExtend (W : Matrix V V ℝ) (S : Finset V) (g : S → ℝ)
    (x : extendedVertices W S) : ℝ :=
  Real.sqrt (vertexDegree W x.1) * neumannExtend W S (invSqrtSubgraphDegMatrix W S *ᵥ g) x

/-- Definitional unfolding of `rescaledNeumannExtend`. -/
theorem rescaledNeumannExtend_def (W : Matrix V V ℝ) (S : Finset V) (g : S → ℝ)
    (x : extendedVertices W S) :
    rescaledNeumannExtend W S g x =
      Real.sqrt (vertexDegree W x.1) *
        neumannExtend W S (invSqrtSubgraphDegMatrix W S *ᵥ g) x := rfl

/-- Restricting `rescaledNeumannExtend W S g` to $S$ recovers $g$ under positive degrees. -/
theorem restrictToSubgraph_rescaledNeumannExtend {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (g : S → ℝ) :
    restrictToSubgraph W S (rescaledNeumannExtend W S g) = g := by
  ext x
  simp only [restrictToSubgraph_apply, rescaledNeumannExtend, neumannExtend_apply_mem,
    invSqrtSubgraphDegMatrix_mulVec_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd x.1 x.2)).ne', one_mul]

/-- If $\mathcal{N} g = \lambda g$, then $u = T_S^{-1/2} g$ solves $L_S^N u = \lambda T_S u$. -/
theorem neumannLapMatrix_mulVec_invSqrt_of_normNeumannLapMatrix {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) {g : S → ℝ} {lam : ℝ}
    (hg : normNeumannLapMatrix W S *ᵥ g = lam • g) :
    neumannLapMatrix W S *ᵥ (invSqrtSubgraphDegMatrix W S *ᵥ g) =
      lam • (subgraphDegMatrix W S *ᵥ (invSqrtSubgraphDegMatrix W S *ᵥ g)) := by
  have hmul := congr_arg (sqrtSubgraphDegMatrix W S *ᵥ ·) hg
  rw [normNeumannLapMatrix, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← Matrix.mul_assoc (sqrtSubgraphDegMatrix W S) (invSqrtSubgraphDegMatrix W S)
      (neumannLapMatrix W S * invSqrtSubgraphDegMatrix W S),
    sqrtSubgraphDegMatrix_mul_invSqrt hd, Matrix.one_mul,
    ← Matrix.mulVec_mulVec g (neumannLapMatrix W S) (invSqrtSubgraphDegMatrix W S)] at hmul
  rw [hmul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, subgraphDegMatrix_mul_invSqrt hd]

/-- Exact boundary value formula for `rescaledNeumannExtend W S g` at $x \in \delta S$. -/
theorem rescaledNeumannExtend_boundary_apply {W : Matrix V V ℝ} {S : Finset V}
    (g : S → ℝ) (x : boundaryVertices W S) (hx : 0 < vertexDegree W x.1) :
    rescaledNeumannExtend W S g ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ =
      (vertexDegree W x.1 / boundaryDegVec W S x) *
        ∑ y : S, (W x.1 y.1 / Real.sqrt (vertexDegree W x.1 * vertexDegree W y.1)) * g y := by
  have hsqrt_pos : 0 < Real.sqrt (vertexDegree W x.1) := Real.sqrt_pos.mpr hx
  have hsqrt_ne : Real.sqrt (vertexDegree W x.1) ≠ 0 := hsqrt_pos.ne'
  rw [rescaledNeumannExtend, neumannExtend_apply_boundary, Finset.mul_sum, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext y
    rw [invSqrtSubgraphDegMatrix_mulVec_apply]
  have hrhs : (vertexDegree W x.1 / boundaryDegVec W S x) *
      ∑ y : S, (W x.1 y.1 / Real.sqrt (vertexDegree W x.1 * vertexDegree W y.1)) * g y =
      ∑ y : S, (vertexDegree W x.1 / boundaryDegVec W S x) *
        ((W x.1 y.1 / Real.sqrt (vertexDegree W x.1 * vertexDegree W y.1)) * g y) := by
    rw [Finset.mul_sum]
  rw [hrhs]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.sqrt_mul hx.le]
  by_cases hy : Real.sqrt (vertexDegree W y.1) = 0
  · simp [hy]
  · have hmul : vertexDegree W x.1 = Real.sqrt (vertexDegree W x.1) ^ 2 :=
      (Real.sq_sqrt hx.le).symm
    conv_rhs => rw [hmul]
    rw [Real.sqrt_sq hsqrt_pos.le]
    field_simp [hsqrt_ne, hy]

/-- Specialization of `rescaledNeumannExtend` when $\partial d(x) = d(x)$. -/
theorem rescaledNeumannExtend_boundary_apply_of_eq {W : Matrix V V ℝ} {S : Finset V}
    (g : S → ℝ) (x : boundaryVertices W S) (hx : 0 < vertexDegree W x.1)
    (hdeg : boundaryDegVec W S x = vertexDegree W x.1) :
    rescaledNeumannExtend W S g ⟨x.1, mem_extendedVertices_of_mem_boundary x.2⟩ =
      ∑ y : S, (W x.1 y.1 / Real.sqrt (vertexDegree W x.1 * vertexDegree W y.1)) * g y := by
  rw [rescaledNeumannExtend_boundary_apply g x hx, hdeg, div_self hx.ne', one_mul]

end NormalizedNeumannAndRandomWalk

/-! ### Section 3: Coherent Orthonormal Eigenbasis of $I - \mathcal{N}$ -/

section SpectralBasis

variable {V : Type*} [Fintype V] [DecidableEq V]

private def NeumannValid (W : Matrix V V ℝ) (S : Finset V) : Prop :=
  W.IsSymm ∧ (∀ a b, 0 ≤ W a b) ∧ (∀ x ∈ S, 0 < vertexDegree W x) ∧ 0 < S.card

private noncomputable def neumannZeroMode (W : Matrix V V ℝ) (S : Finset V) :
    EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun x : S ↦ Real.sqrt (vertexDegree W x.1 / subgraphVol W S)

omit [DecidableEq V] in
private theorem norm_neumannZeroMode {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 0 < S.card) :
    ‖neumannZeroMode W S‖ = 1 := by
  have hvol : 0 < subgraphVol W S := subgraphVol_pos hd (Finset.card_pos.mp hS)
  have hsq : ‖neumannZeroMode W S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ x : S, (neumannZeroMode W S x) ^ 2
          = ∑ x : S, vertexDegree W x.1 / subgraphVol W S :=
            Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (div_nonneg (hd x.1 x.2).le hvol.le)
      _ = subgraphVol W S / subgraphVol W S := by rw [← Finset.sum_div, subgraphVol_def]
      _ = 1 := div_self hvol.ne'
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (neumannZeroMode W S)])

omit [DecidableEq V] in
private theorem neumannZeroMode_ne_zero {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 0 < S.card) :
    neumannZeroMode W S ≠ 0 := by
  intro h0; have h1 := norm_neumannZeroMode hd hS; simp [h0] at h1

private theorem one_sub_normNeumannLapMatrix_mulVec_zeroMode {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    (1 - normNeumannLapMatrix W S) *ᵥ ⇑(neumannZeroMode W S) = ⇑(neumannZeroMode W S) := by
  have hscale : (⇑(neumannZeroMode W S) : S → ℝ) =
      (Real.sqrt (subgraphVol W S))⁻¹ • (sqrtSubgraphDegMatrix W S *ᵥ 1) := by
    ext x
    simp only [neumannZeroMode, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul,
      sqrtSubgraphDegMatrix_mulVec_apply, Pi.one_apply, mul_one]
    rw [Real.sqrt_div (hd x.1 x.2).le, div_eq_inv_mul]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hscale, Matrix.mulVec_smul,
    normNeumannLapMatrix_mulVec_sqrtDeg hW_symm hW_nonneg hd, smul_zero, sub_zero]

private theorem isSymmetric_one_sub_normNeumann (W : Matrix V V ℝ) (S : Finset V)
    (hW_symm : W.IsSymm) :
    (Matrix.toEuclideanLin (1 - normNeumannLapMatrix W S)).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_one.sub (isHermitian_normNeumannLapMatrix hW_symm S))

private theorem orth_zeroMode_invariant {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    ∀ w ∈ (ℝ ∙ neumannZeroMode W S)ᗮ,
      Matrix.toEuclideanLin (1 - normNeumannLapMatrix W S) w ∈ (ℝ ∙ neumannZeroMode W S)ᗮ := by
  intro w hw
  rw [Submodule.mem_orthogonal] at hw ⊢
  intro z hz
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hT := isSymmetric_one_sub_normNeumann W S hW_symm
  rw [← hT (c • neumannZeroMode W S) w, map_smul]
  have hu0 : Matrix.toEuclideanLin (1 - normNeumannLapMatrix W S) (neumannZeroMode W S) =
      neumannZeroMode W S := by
    apply PiLp.ext; intro x
    exact congr_fun (one_sub_normNeumannLapMatrix_mulVec_zeroMode hW_symm hW_nonneg hd) x
  rw [hu0]
  exact hw (c • neumannZeroMode W S) (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

omit [DecidableEq V] in
private theorem finrank_orth_zeroMode {W : Matrix V V ℝ} {S : Finset V}
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 0 < S.card) :
    Module.finrank ℝ (ℝ ∙ neumannZeroMode W S)ᗮ = S.card - 1 := by
  refine Submodule.finrank_add_finrank_orthogonal' ?_
  rw [finrank_span_singleton (neumannZeroMode_ne_zero hd hS), finrank_euclideanSpace,
    Fintype.card_coe]
  omega

private noncomputable def neumannOrthBasis {W : Matrix V V ℝ} {S : Finset V}
    (h : NeumannValid W S) :
    OrthonormalBasis (Fin (S.card - 1)) ℝ (ℝ ∙ neumannZeroMode W S)ᗮ :=
  ((isSymmetric_one_sub_normNeumann W S h.1).restrict_invariant
    (orth_zeroMode_invariant h.1 h.2.1 h.2.2.1)).eigenvectorBasis
    (finrank_orth_zeroMode h.2.2.1 h.2.2.2)

private noncomputable def neumannOrthEigenvalues {W : Matrix V V ℝ} {S : Finset V}
    (h : NeumannValid W S) : Fin (S.card - 1) → ℝ :=
  ((isSymmetric_one_sub_normNeumann W S h.1).restrict_invariant
    (orth_zeroMode_invariant h.1 h.2.1 h.2.2.1)).eigenvalues
    (finrank_orth_zeroMode h.2.2.1 h.2.2.2)

private noncomputable def neumannVecFamily {W : Matrix V V ℝ} {S : Finset V}
    (h : NeumannValid W S) (j : Fin S.card) : EuclideanSpace ℝ S :=
  if hj : j.1 = 0 then neumannZeroMode W S
  else (neumannOrthBasis h ⟨j.1 - 1, by omega⟩).1

private theorem orthonormal_neumannVecFamily {W : Matrix V V ℝ} {S : Finset V}
    (h : NeumannValid W S) : Orthonormal ℝ (neumannVecFamily h) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, neumannVecFamily]
    split_ifs with hi
    · rw [real_inner_self_eq_norm_sq, norm_neumannZeroMode h.2.2.1 h.2.2.2, one_pow]
    · exact (neumannOrthBasis h).inner_eq_one ⟨i.1 - 1, by omega⟩
  · simp only [hij, ↓reduceIte, neumannVecFamily]
    split_ifs with hi hj
    · exact (hij (Fin.ext (hi.trans hj.symm))).elim
    · have hmem := (neumannOrthBasis h ⟨j.1 - 1, by omega⟩).2
      rw [Submodule.mem_orthogonal] at hmem
      exact hmem (neumannZeroMode W S) (Submodule.mem_span_singleton_self _)
    · rw [real_inner_comm]
      have hmem := (neumannOrthBasis h ⟨i.1 - 1, by omega⟩).2
      rw [Submodule.mem_orthogonal] at hmem
      exact hmem (neumannZeroMode W S) (Submodule.mem_span_singleton_self _)
    · have hkne : (⟨i.1 - 1, by omega⟩ : Fin (S.card - 1)) ≠ ⟨j.1 - 1, by omega⟩ := by
        intro hk; apply hij; ext; have hval := congr_arg Fin.val hk; dsimp at hval; omega
      exact (neumannOrthBasis h).inner_eq_zero hkne

/-- Coherent orthonormal eigenbasis of $I - \mathcal{N}$ on `EuclideanSpace ℝ S`, placing
$\sqrt{d(x) / \mathrm{vol}(S)}$ at index $0$. -/
noncomputable def neumannBasis (W : Matrix V V ℝ) (S : Finset V) :
    OrthonormalBasis (Fin S.card) ℝ (EuclideanSpace ℝ S) :=
  @dite _ (NeumannValid W S) (Classical.propDecidable _)
    (fun h ↦
      have : Nonempty (Fin S.card) := ⟨⟨0, h.2.2.2⟩⟩
      (basisOfOrthonormalOfCardEqFinrank (orthonormal_neumannVecFamily h)
        (by simp)).toOrthonormalBasis
        (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_neumannVecFamily h))
    (fun _ ↦ (EuclideanSpace.basisFun S ℝ).reindex (Fintype.equivOfCardEq (by simp)))

/-- Eigenvalue sequence $\sigma_0 \ge \sigma_1 \ge \dots \ge \sigma_{|S|-1}$ of $I - \mathcal{N}$
paired with `neumannBasis W S`, with $\sigma_0 = 1$. -/
noncomputable def neumannSigma (W : Matrix V V ℝ) (S : Finset V) : Fin S.card → ℝ :=
  @dite _ (NeumannValid W S) (Classical.propDecidable _)
    (fun h j ↦ if hj : j.1 = 0 then 1 else neumannOrthEigenvalues h ⟨j.1 - 1, by omega⟩)
    (fun _ ↦ 0)

private theorem neumannBasis_eq_vecFamily {W : Matrix V V ℝ} {S : Finset V}
    (h : NeumannValid W S) (j : Fin S.card) :
    neumannBasis W S j = neumannVecFamily h j := by
  classical
  have hdite : neumannBasis W S =
      have : Nonempty (Fin S.card) := ⟨⟨0, h.2.2.2⟩⟩
      (basisOfOrthonormalOfCardEqFinrank (orthonormal_neumannVecFamily h)
        (by simp)).toOrthonormalBasis
        (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_neumannVecFamily h) := by
    unfold neumannBasis
    exact dite_eq_left_of_eq_true (eq_true h)
  rw [hdite]
  have : Nonempty (Fin S.card) := ⟨⟨0, h.2.2.2⟩⟩
  change ((basisOfOrthonormalOfCardEqFinrank (orthonormal_neumannVecFamily h)
    (by simp)).toOrthonormalBasis _ : Fin S.card → EuclideanSpace ℝ S) j = _
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

private theorem neumannSigma_eq_ite {W : Matrix V V ℝ} {S : Finset V}
    (h : NeumannValid W S) (j : Fin S.card) :
    neumannSigma W S j =
      if hj : j.1 = 0 then 1 else neumannOrthEigenvalues h ⟨j.1 - 1, by omega⟩ := by
  have hdite : neumannSigma W S =
      fun j ↦ if hj : j.1 = 0 then 1 else neumannOrthEigenvalues h ⟨j.1 - 1, by omega⟩ := by
    unfold neumannSigma
    exact dite_eq_left_of_eq_true (eq_true h)
  exact congr_fun hdite j

/-- Every vector in `neumannBasis W S` is an eigenvector of $I - \mathcal{N}$ with eigenvalue
`neumannSigma W S j`. -/
theorem one_sub_normNeumannLapMatrix_mulVec_neumannBasis {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (j : Fin S.card) :
    (1 - normNeumannLapMatrix W S) *ᵥ ⇑(neumannBasis W S j) =
      neumannSigma W S j • ⇑(neumannBasis W S j) := by
  have hvalid : NeumannValid W S := ⟨hW_symm, hW_nonneg, hd, j.pos⟩
  rw [neumannBasis_eq_vecFamily hvalid j, neumannSigma_eq_ite hvalid j]
  unfold neumannVecFamily
  split_ifs with hj
  · rw [one_smul]
    exact one_sub_normNeumannLapMatrix_mulVec_zeroMode hW_symm hW_nonneg hd
  · let k : Fin (S.card - 1) := ⟨j.1 - 1, by omega⟩
    have heig := ((isSymmetric_one_sub_normNeumann W S hW_symm).restrict_invariant
      (orth_zeroMode_invariant hW_symm hW_nonneg hd)).apply_eigenvectorBasis
      (finrank_orth_zeroMode hd j.pos) k
    have hval := congr_arg Subtype.val heig
    ext x
    have hx := congr_fun (congr_arg WithLp.ofLp hval) x
    change ((1 - normNeumannLapMatrix W S) *ᵥ ⇑(neumannOrthBasis hvalid k).1) x =
      neumannOrthEigenvalues hvalid k * (neumannOrthBasis hvalid k).1 x
    exact hx

/-- Every vector in `neumannBasis W S` is an eigenvector of `normNeumannLapMatrix W S` with
eigenvalue $1 - \sigma_j$. -/
theorem normNeumannLapMatrix_mulVec_neumannBasis {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (j : Fin S.card) :
    normNeumannLapMatrix W S *ᵥ ⇑(neumannBasis W S j) =
      (1 - neumannSigma W S j) • ⇑(neumannBasis W S j) := by
  have h := one_sub_normNeumannLapMatrix_mulVec_neumannBasis hW_symm hW_nonneg hd j
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at h
  ext x
  have hx := congr_fun h x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
  linarith

/-- Leading eigenvalue identity $\sigma_0 = 1$. -/
@[simp, grind =]
theorem neumannSigma_zero {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 0 < S.card) :
    neumannSigma W S ⟨0, hS⟩ = 1 := by
  have hvalid : NeumannValid W S := ⟨hW_symm, hW_nonneg, hd, hS⟩
  rw [neumannSigma_eq_ite hvalid]
  simp

/-- Explicit coordinate formula $\sqrt{d(x) / \mathrm{vol}(S)}$ for `neumannBasis W S ⟨0, hS⟩`. -/
@[simp, grind =]
theorem neumannBasis_zero_apply {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (hS : 0 < S.card) (x : S) :
    neumannBasis W S ⟨0, hS⟩ x = Real.sqrt (vertexDegree W x.1 / subgraphVol W S) := by
  have hvalid : NeumannValid W S := ⟨hW_symm, hW_nonneg, hd, hS⟩
  rw [neumannBasis_eq_vecFamily hvalid ⟨0, hS⟩]
  simp [neumannVecFamily, neumannZeroMode]

/-- Spectral bound $|\sigma_j| \le 1$ deduced from similarity to `neumannWalkMatrix W S`. -/
theorem abs_neumannSigma_le_one {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) (j : Fin S.card) :
    |neumannSigma W S j| ≤ 1 := by
  have hS : 0 < S.card := j.pos
  have hne_univ : (Finset.univ : Finset S).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, Fintype.card_coe]; exact hS
  let u : S → ℝ := ⇑(neumannBasis W S j)
  let z : S → ℝ := invSqrtSubgraphDegMatrix W S *ᵥ u
  have hz_eig : neumannWalkMatrix W S *ᵥ z = neumannSigma W S j • z := by
    calc
      neumannWalkMatrix W S *ᵥ z
          = invSqrtSubgraphDegMatrix W S *ᵥ ((1 - normNeumannLapMatrix W S) *ᵥ
              ((sqrtSubgraphDegMatrix W S * invSqrtSubgraphDegMatrix W S) *ᵥ u)) := by
            simp only [neumannWalkMatrix, z, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = invSqrtSubgraphDegMatrix W S *ᵥ ((1 - normNeumannLapMatrix W S) *ᵥ u) := by
            rw [sqrtSubgraphDegMatrix_mul_invSqrt hd, Matrix.one_mulVec]
      _ = invSqrtSubgraphDegMatrix W S *ᵥ (neumannSigma W S j • u) := by
            rw [one_sub_normNeumannLapMatrix_mulVec_neumannBasis hW_symm hW_nonneg hd j]
      _ = neumannSigma W S j • z := by rw [Matrix.mulVec_smul]
  have hu_ne : neumannBasis W S j ≠ 0 := (neumannBasis W S).orthonormal.ne_zero j
  have hz_ne : z ≠ 0 := by
    intro hz0; apply hu_ne; apply PiLp.ext; intro x
    have hrec : sqrtSubgraphDegMatrix W S *ᵥ z = u := by
      rw [Matrix.mulVec_mulVec, sqrtSubgraphDegMatrix_mul_invSqrt hd, Matrix.one_mulVec]
    have hx := congr_fun hrec x
    rw [hz0, Matrix.mulVec_zero, Pi.zero_apply] at hx; exact hx.symm
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ (fun x : S ↦ |z x|) hne_univ
  have hx₀_pos : 0 < |z x₀| := by
    by_contra hle
    have hall : ∀ x : S, z x = 0 := fun x ↦
      abs_eq_zero.mp (le_antisymm ((hx₀_max x (Finset.mem_univ x)).trans (not_lt.mp hle))
        (abs_nonneg _))
    exact hz_ne (funext hall)
  have hrow := congr_fun hz_eig x₀
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
  have hbound : |neumannSigma W S j| * |z x₀| ≤ |z x₀| := by
    calc
      |neumannSigma W S j| * |z x₀| = |neumannSigma W S j * z x₀| := (abs_mul _ _).symm
      _ = |∑ y : S, neumannWalkMatrix W S x₀ y * z y| := by rw [← hrow]
      _ ≤ ∑ y : S, |neumannWalkMatrix W S x₀ y * z y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : S, neumannWalkMatrix W S x₀ y * |z y| := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (neumannWalkMatrix_nonneg hW_symm hW_nonneg hd x₀ y)]
      _ ≤ ∑ y : S, neumannWalkMatrix W S x₀ y * |z x₀| := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hx₀_max y (Finset.mem_univ y))
              (neumannWalkMatrix_nonneg hW_symm hW_nonneg hd x₀ y)
      _ = (∑ y : S, neumannWalkMatrix W S x₀ y) * |z x₀| := (Finset.sum_mul _ _ _).symm
      _ = 1 * |z x₀| := by
            have h1 := congr_fun (neumannWalkMatrix_mulVec_one hW_symm hW_nonneg hd) x₀
            simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h1
            rw [h1]
      _ = |z x₀| := one_mul _
  exact le_of_mul_le_mul_right (hbound.trans_eq (one_mul _).symm) hx₀_pos

/-- Antitonicity $\sigma_0 \ge \sigma_1 \ge \dots \ge \sigma_{|S|-1}$ of `neumannSigma W S`. -/
theorem neumannSigma_antitone {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) :
    Antitone (neumannSigma W S) := by
  intro i j hij
  have hvalid : NeumannValid W S := ⟨hW_symm, hW_nonneg, hd, i.pos⟩
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
    rw [hi_eq, neumannSigma_zero hW_symm hW_nonneg hd i.pos]
    exact le_of_abs_le (abs_neumannSigma_le_one hW_symm hW_nonneg hd j)
  · have hj0 : j.1 ≠ 0 := by omega
    rw [neumannSigma_eq_ite hvalid i, neumannSigma_eq_ite hvalid j,
      dite_eq_right (fun h ↦ (hi0 h).elim), dite_eq_right (fun h ↦ (hj0 h).elim)]
    refine LinearMap.IsSymmetric.eigenvalues_antitone _ _ ?_
    change i.1 - 1 ≤ j.1 - 1
    have hij_val : i.1 ≤ j.1 := hij
    omega

/-- Orthogonality $\sum_{x \in S} \sqrt{d(x)} u_j(x) = 0$ for $j \ne 0$. -/
theorem sum_sqrt_vertexDegree_mul_neumannBasis_eq_zero {W : Matrix V V ℝ} {S : Finset V}
    (hW_symm : W.IsSymm) (hW_nonneg : ∀ a b, 0 ≤ W a b)
    (hd : ∀ x ∈ S, 0 < vertexDegree W x) {j : Fin S.card} (hj : j.1 ≠ 0) :
    ∑ x : S, Real.sqrt (vertexDegree W x.1) * neumannBasis W S j x = 0 := by
  have hS : 0 < S.card := j.pos
  have hj_ne : (⟨0, hS⟩ : Fin S.card) ≠ j := fun h ↦ hj (congr_arg Fin.val h).symm
  have horth : ⟪neumannBasis W S ⟨0, hS⟩, neumannBasis W S j⟫ = 0 :=
    (neumannBasis W S).inner_eq_zero hj_ne
  rw [PiLp.inner_apply] at horth
  have hvol : 0 < Real.sqrt (subgraphVol W S) :=
    Real.sqrt_pos.mpr (subgraphVol_pos hd (Finset.card_pos.mp hS))
  have hsum : (Real.sqrt (subgraphVol W S))⁻¹ *
      ∑ x : S, Real.sqrt (vertexDegree W x.1) * neumannBasis W S j x = 0 := by
    rw [Finset.mul_sum, ← horth]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial,
      neumannBasis_zero_apply hW_symm hW_nonneg hd hS x, Real.sqrt_div (hd x.1 x.2).le]
    ring
  exact (mul_eq_zero.mp hsum).resolve_left (inv_ne_zero hvol.ne')

end SpectralBasis

end Papers.arxiv_2502_06689
