module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
   Problems", arXiv:2502.05703, https://arxiv.org/abs/2502.05703. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05703.GolubKahanBidiag
public import Papers.arxiv_2502_05703.StandardNormalRto

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Primal–Adjoint Equivalence, Fundamental Subspaces, and Least-Squares Splitting

This module formalizes the first half of Section 2.1 ("Splitting-based sampling and adjoint
problem", lines 310–363) of Daniela Calvetti and Erkki Somersalo, *Subspace Splitting Fast
Sampling from Gaussian Posterior Distributions of Linear Inverse Problems* (`arXiv:2502.05703v1`,
2025):

1. **Primal–adjoint equivalence**: unique solvability of `(Aᵀ * A + 1) x = Aᵀ b` and
   `(A * Aᵀ + 1) z = b`, primal–adjoint correspondence `x = Aᵀ z`, push-through identity
   `(Aᵀ * A + 1)⁻¹ * Aᵀ = Aᵀ * (A * Aᵀ + 1)⁻¹`, and Woodbury forms for `stdPosteriorMean` and
   `stdPosteriorCov`.
2. **Orthogonal fundamental subspace decomposition**: `ℝⁿ = ker A ⊕ range Aᵀ`, orthogonality of
   `range Aᵀ` and `ker A`, three-way equivalence (`List.TFAE`) between nullspace splitting
   `ν = Aᵀ δ + h` (`h ∈ ker A`), least-squares optimality `Aᵀ.IsLeastSquaresSol ν δ`, and the
   adjoint normal equations `(A * Aᵀ) δ = A ν`, plus orthogonal projector characterizations.
3. **Full row rank (`A.rank = m`) & Gaussian independence**: positive definiteness of `A * Aᵀ`,
   unique splitting operators `splittingDelta` and `splittingNull`, and mutual independence
   (`IndepFun`) of `splittingDelta A ν` and `splittingNull A ν` under `N(0, I_n)`.

## Main declarations

* `Papers.«arxiv-2502.05703».{existsUnique_stdNormalEq, existsUnique_stdAdjointEq,
  stdNormal_sol_eq_transpose_mulVec_adjoint_sol, stdNormal_toEuclideanLin_eq_transpose_adjoint_sol,
  inv_normal_mul_transpose_eq_transpose_mul_inv_adjoint,
  stdPosteriorMean_eq_transpose_mul_inv_adjoint, stdPosteriorCov_eq_woodbury}`
* `Papers.«arxiv-2502.05703».{isCompl_ker_mulVecLin_range_transpose,
  orthogonal_range_transpose_toEuclideanLin, orthogonal_ker_toEuclideanLin,
  isCompl_ker_toEuclideanLin_range_transpose, inner_transpose_ker, norm_sq_transpose_add_ker,
  sub_transpose_mem_ker_iff_isLeastSquaresSol, splitting_tfae,
  splitting_mem_ker_iff_isLeastSquaresSol, splitting_mem_ker_iff_mulVec,
  exists_subspace_splitting, transpose_eq_starProjection_range_of_splitting,
  ker_eq_starProjection_ker_of_splitting, transpose_pinv_toEuclideanLin_eq_starProjection}`
* `Papers.«arxiv-2502.05703».{isUnit_self_mul_transpose_of_rank_eq,
  posDef_self_mul_transpose_of_rank_eq, rank_eq_of_le_of_rank_eq_min,
  adjointNormal_eq_iff_of_rank_eq, existsUnique_adjointNormal_of_rank_eq,
  existsUnique_subspace_splitting_of_rank_eq, transpose_pinv_eq_inv_mul_of_rank_eq,
  splittingDelta, splittingNull, indepFun_splittingDelta_splittingNull_gaussian,
  indepFun_splittingDelta_splittingNull_of_hasLaw}`

## Source correspondence

Corresponds to Section 2.1 (`FastGaussianSampler.tex`, lines 310–363) of `arXiv:2502.05703v1`:
* `\label{Lemmma22}`, `\label{ATA}`, `\label{AAT}`: `existsUnique_stdNormalEq`,
  `existsUnique_stdAdjointEq`, `stdNormal_sol_eq_transpose_mulVec_adjoint_sol`,
  `stdNormal_toEuclideanLin_eq_transpose_adjoint_sol`,
  `inv_normal_mul_transpose_eq_transpose_mul_inv_adjoint`,
  `stdPosteriorMean_eq_transpose_mul_inv_adjoint`.
* `\label{lemma:reduce}`, `\label{partition nu}`, `\label{LSQ delta}`:
  `isCompl_ker_mulVecLin_range_transpose`, `isCompl_ker_toEuclideanLin_range_transpose`,
  `orthogonal_range_transpose_toEuclideanLin`, `orthogonal_ker_toEuclideanLin`, `splitting_tfae`,
  `splitting_mem_ker_iff_isLeastSquaresSol`, `splitting_mem_ker_iff_mulVec`,
  `exists_subspace_splitting`, `transpose_eq_starProjection_range_of_splitting`,
  `ker_eq_starProjection_ker_of_splitting`, `posDef_self_mul_transpose_of_rank_eq`,
  `existsUnique_subspace_splitting_of_rank_eq`, `transpose_pinv_eq_inv_mul_of_rank_eq`,
  `splittingDelta`, `splittingNull`, `indepFun_splittingDelta_splittingNull_gaussian`,
  `indepFun_splittingDelta_splittingNull_of_hasLaw`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace Real

namespace Papers.arxiv_2502_05703

/-! ### 1. Primal–adjoint equivalence for the regularized system -/

section PrimalAdjoint

variable {m n : ℕ}

private lemma toEuclideanLin_ofLp_eq_mulVec {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) : (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M x

/-- Unique solvability of the regularized normal equations `(Aᵀ * A + 1) *ᵥ x = Aᵀ *ᵥ b`. -/
theorem existsUnique_stdNormalEq (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∃! x : Fin n → ℝ, (Aᵀ * A + 1) *ᵥ x = Aᵀ *ᵥ b := by
  simpa only [one_smul] using existsUnique_normal_eq A b one_pos

/-- Unique solvability of the adjoint system `(A * Aᵀ + 1) *ᵥ z = b`. When `m < n`, this system
lies in the lower-dimensional data space `ℝᵐ`. -/
theorem existsUnique_stdAdjointEq (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∃! z : Fin m → ℝ, (A * Aᵀ + 1) *ᵥ z = b := by
  simpa only [one_smul] using existsUnique_adjoint_eq A b one_pos

/-- **Primal–adjoint solution correspondence**: if `(Aᵀ * A + 1) *ᵥ x = Aᵀ *ᵥ b` and
`(A * Aᵀ + 1) *ᵥ z = b`, then `x = Aᵀ *ᵥ z` (valid for all `m n : ℕ`; when `m < n`, solving in
`ℝᵐ` avoids the `n × n` normal system). -/
theorem stdNormal_sol_eq_transpose_mulVec_adjoint_sol (A : Matrix (Fin m) (Fin n) ℝ)
    {b : Fin m → ℝ} {x : Fin n → ℝ} {z : Fin m → ℝ}
    (hx : (Aᵀ * A + 1) *ᵥ x = Aᵀ *ᵥ b) (hz : (A * Aᵀ + 1) *ᵥ z = b) :
    x = Aᵀ *ᵥ z :=
  normal_sol_eq_transpose_mulVec_adjoint_sol A one_pos
    (by simpa only [one_smul] using hx) (by simpa only [one_smul] using hz)

/-- Euclidean-space primal–adjoint correspondence: if `(Aᵀ * A + 1) x = Aᵀ b` and
`(A * Aᵀ + 1) z = b`, then `x = Aᵀ z`. -/
theorem stdNormal_toEuclideanLin_eq_transpose_adjoint_sol (A : Matrix (Fin m) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin m)}
    (hx : (Aᵀ * A + 1).toEuclideanLin x = Aᵀ.toEuclideanLin b)
    (hz : (A * Aᵀ + 1).toEuclideanLin z = b) :
    x = Aᵀ.toEuclideanLin z := by
  apply (WithLp.ofLp_injective 2)
  rw [toEuclideanLin_ofLp_eq_mulVec]
  exact stdNormal_sol_eq_transpose_mulVec_adjoint_sol A
    (by simpa only [toEuclideanLin_ofLp_eq_mulVec] using congrArg WithLp.ofLp hx)
    (by simpa only [toEuclideanLin_ofLp_eq_mulVec] using congrArg WithLp.ofLp hz)

/-- Matrix push-through identity `(Aᵀ * A + 1)⁻¹ * Aᵀ = Aᵀ * (A * Aᵀ + 1)⁻¹`. -/
theorem inv_normal_mul_transpose_eq_transpose_mul_inv_adjoint (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A + 1)⁻¹ * Aᵀ = Aᵀ * (A * Aᵀ + 1)⁻¹ := by
  simpa only [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_one, one_smul] using Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv A one_pos

/-- Adjoint representation `stdPosteriorMean A b = Aᵀ ((A * Aᵀ + 1)⁻¹ b)`. -/
theorem stdPosteriorMean_eq_transpose_mul_inv_adjoint (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    stdPosteriorMean A b = Aᵀ.toEuclideanLin ((A * Aᵀ + 1)⁻¹.toEuclideanLin b) := by
  rw [stdPosteriorMean_def, stdPosteriorCov_def, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, inv_normal_mul_transpose_eq_transpose_mul_inv_adjoint,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Woodbury form `stdPosteriorCov A = 1 - Aᵀ * (A * Aᵀ + 1)⁻¹ * A`. -/
theorem stdPosteriorCov_eq_woodbury (A : Matrix (Fin m) (Fin n) ℝ) :
    stdPosteriorCov A = 1 - Aᵀ * (A * Aᵀ + 1)⁻¹ * A := by
  rw [← posteriorCov_one_one A]
  simpa only [Matrix.one_mul, Matrix.mul_one] using
    posteriorCov_eq_woodbury A Matrix.PosDef.one Matrix.PosDef.one

end PrimalAdjoint

/-! ### 2. Orthogonal fundamental subspace decomposition and least-squares splitting -/

section SubspaceSplittingLemmas

variable {m n : ℕ}

/-- Coordinate fundamental subspace decomposition `IsCompl (ker A.mulVecLin) (range Aᵀ.mulVecLin)`.
-/
theorem isCompl_ker_mulVecLin_range_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    IsCompl (LinearMap.ker A.mulVecLin) (LinearMap.range Aᵀ.mulVecLin) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose A

/-- On Euclidean space, `(LinearMap.range Aᵀ.toEuclideanLin)ᗮ = LinearMap.ker A.toEuclideanLin`. -/
theorem orthogonal_range_transpose_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ) :
    (LinearMap.range Aᵀ.toEuclideanLin)ᗮ = LinearMap.ker A.toEuclideanLin := by
  ext x
  rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
  refine ⟨fun hx ↦ ext_inner_right ℝ fun y ↦ ?_, fun hx u ⟨y, hy⟩ ↦ ?_⟩
  · have h := hx (Aᵀ.toEuclideanLin y) (LinearMap.mem_range_self _ y)
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      real_inner_comm] at h
    rw [h, inner_zero_left]
  · rw [← hy, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, hx,
      inner_zero_right]

/-- On Euclidean space, `(LinearMap.ker A.toEuclideanLin)ᗮ = LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem orthogonal_ker_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ) :
    (LinearMap.ker A.toEuclideanLin)ᗮ = LinearMap.range Aᵀ.toEuclideanLin := by
  rw [← orthogonal_range_transpose_toEuclideanLin A, Submodule.orthogonal_orthogonal]

/-- Euclidean fundamental subspace decomposition
`IsCompl (ker A.toEuclideanLin) (range Aᵀ.toEuclideanLin)`. -/
theorem isCompl_ker_toEuclideanLin_range_transpose (A : Matrix (Fin m) (Fin n) ℝ) :
    IsCompl (LinearMap.ker A.toEuclideanLin) (LinearMap.range Aᵀ.toEuclideanLin) := by
  rw [← orthogonal_range_transpose_toEuclideanLin A]
  exact (LinearMap.range Aᵀ.toEuclideanLin).isCompl_orthogonal.symm

/-- Orthogonality of `range Aᵀ` and `ker A` in Euclidean space. -/
theorem inner_transpose_ker (A : Matrix (Fin m) (Fin n) ℝ) (δ : EuclideanSpace ℝ (Fin m))
    {h : EuclideanSpace ℝ (Fin n)} (hh : h ∈ LinearMap.ker A.toEuclideanLin) :
    ⟪Aᵀ.toEuclideanLin δ, h⟫ = 0 := by
  rw [← orthogonal_range_transpose_toEuclideanLin A] at hh
  exact (Submodule.mem_orthogonal _ h).mp hh _ (LinearMap.mem_range_self _ δ)

/-- Coordinate dot-product orthogonality: `A *ᵥ h = 0 → (Aᵀ *ᵥ δ) ⬝ᵥ h = 0`. -/
private lemma dotProduct_transpose_mulVec_ker (A : Matrix (Fin m) (Fin n) ℝ) (δ : Fin m → ℝ)
    {h : Fin n → ℝ} (hh : A *ᵥ h = 0) : (Aᵀ *ᵥ δ) ⬝ᵥ h = 0 := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hh, zero_dotProduct]

/-- Pythagorean identity for `Aᵀ δ + h` with `h ∈ ker A`. -/
theorem norm_sq_transpose_add_ker (A : Matrix (Fin m) (Fin n) ℝ) (δ : EuclideanSpace ℝ (Fin m))
    {h : EuclideanSpace ℝ (Fin n)} (hh : h ∈ LinearMap.ker A.toEuclideanLin) :
    ‖Aᵀ.toEuclideanLin δ + h‖ ^ 2 = ‖Aᵀ.toEuclideanLin δ‖ ^ 2 + ‖h‖ ^ 2 := by
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_transpose_ker A δ hh),
    ← sq, ← sq]

/-- `ν - Aᵀ δ ∈ ker A` if and only if `Aᵀ.IsLeastSquaresSol ν δ`. -/
theorem sub_transpose_mem_ker_iff_isLeastSquaresSol (A : Matrix (Fin m) (Fin n) ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (δ : EuclideanSpace ℝ (Fin m)) :
    ν - Aᵀ.toEuclideanLin δ ∈ LinearMap.ker A.toEuclideanLin ↔ Aᵀ.IsLeastSquaresSol ν δ := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, Matrix.isLeastSquaresSol_iff_normal_mulVec,
    ← (WithLp.ofLp_injective 2).eq_iff]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    toEuclideanLin_ofLp_eq_mulVec, eq_comm]

/-- **Three-way equivalence (`List.TFAE`) for least-squares subspace splitting**: for arbitrary
`A`, `ν`, and `δ`, setting `h = ν - Aᵀ δ`, the nullspace condition `ν = Aᵀ δ + h ∧ h ∈ ker A`,
least-squares optimality `Aᵀ.IsLeastSquaresSol ν δ`, and `(A * Aᵀ) *ᵥ δ = A *ᵥ ν` are equivalent.
-/
theorem splitting_tfae (A : Matrix (Fin m) (Fin n) ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (δ : EuclideanSpace ℝ (Fin m)) :
    List.TFAE [
      ν = Aᵀ.toEuclideanLin δ + (ν - Aᵀ.toEuclideanLin δ) ∧
        ν - Aᵀ.toEuclideanLin δ ∈ LinearMap.ker A.toEuclideanLin,
      Aᵀ.IsLeastSquaresSol ν δ,
      (A * Aᵀ) *ᵥ δ.ofLp = A *ᵥ ν.ofLp
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [← sub_transpose_mem_ker_iff_isLeastSquaresSol A ν δ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(add_sub_cancel _ _).symm, h⟩⟩
  tfae_have 2 ↔ 3 := by
    rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  tfae_finish

/-- Two-variable least-squares equivalence for subspace splitting. -/
theorem splitting_mem_ker_iff_isLeastSquaresSol (A : Matrix (Fin m) (Fin n) ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (δ : EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n)) :
    (ν = Aᵀ.toEuclideanLin δ + h ∧ h ∈ LinearMap.ker A.toEuclideanLin) ↔
      (h = ν - Aᵀ.toEuclideanLin δ ∧ Aᵀ.IsLeastSquaresSol ν δ) := by
  constructor
  · rintro ⟨hν, hh⟩
    have hh_eq := eq_sub_of_add_eq' hν.symm
    subst hh_eq
    exact ⟨rfl, (sub_transpose_mem_ker_iff_isLeastSquaresSol A ν δ).mp hh⟩
  · rintro ⟨rfl, hls⟩
    exact ⟨(add_sub_cancel _ _).symm, (sub_transpose_mem_ker_iff_isLeastSquaresSol A ν δ).mpr hls⟩

/-- Two-variable normal-equation equivalence for subspace splitting. -/
theorem splitting_mem_ker_iff_mulVec (A : Matrix (Fin m) (Fin n) ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) (δ : EuclideanSpace ℝ (Fin m))
    (h : EuclideanSpace ℝ (Fin n)) :
    (ν = Aᵀ.toEuclideanLin δ + h ∧ h ∈ LinearMap.ker A.toEuclideanLin) ↔
      (h = ν - Aᵀ.toEuclideanLin δ ∧ (A * Aᵀ) *ᵥ δ.ofLp = A *ᵥ ν.ofLp) := by
  have h23 : Aᵀ.IsLeastSquaresSol ν δ ↔ (A * Aᵀ) *ᵥ δ.ofLp = A *ᵥ ν.ofLp :=
    (splitting_tfae A ν δ).out 2 3
  rw [splitting_mem_ker_iff_isLeastSquaresSol A ν δ h, h23]

/-- Universal existence of the orthogonal subspace splitting via `Aᵀ.pinv`. -/
theorem exists_subspace_splitting (A : Matrix (Fin m) (Fin n) ℝ) (ν : EuclideanSpace ℝ (Fin n)) :
    ∃ (δ : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)),
      h ∈ LinearMap.ker A.toEuclideanLin ∧ ν = Aᵀ.toEuclideanLin δ + h ∧
        Aᵀ.IsLeastSquaresSol ν δ :=
  ⟨Aᵀ.pinv.toEuclideanLin ν, ν - Aᵀ.toEuclideanLin (Aᵀ.pinv.toEuclideanLin ν),
    (sub_transpose_mem_ker_iff_isLeastSquaresSol A ν _).mpr (Matrix.isLeastSquaresSol_pinv Aᵀ ν),
    (add_sub_cancel _ _).symm, Matrix.isLeastSquaresSol_pinv Aᵀ ν⟩

/-- In any splitting `ν = Aᵀ δ + h` with `h ∈ ker A`, `Aᵀ δ` equals
`(LinearMap.range Aᵀ.toEuclideanLin).starProjection ν`. -/
theorem transpose_eq_starProjection_range_of_splitting (A : Matrix (Fin m) (Fin n) ℝ)
    {ν h : EuclideanSpace ℝ (Fin n)} {δ : EuclideanSpace ℝ (Fin m)}
    (hν : ν = Aᵀ.toEuclideanLin δ + h) (hh : h ∈ LinearMap.ker A.toEuclideanLin) :
    Aᵀ.toEuclideanLin δ = (LinearMap.range Aᵀ.toEuclideanLin).starProjection ν := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ δ) ?_
  rintro _ ⟨y, rfl⟩
  rw [show ν - Aᵀ.toEuclideanLin δ = h from (eq_sub_of_add_eq' hν.symm).symm, real_inner_comm]
  exact inner_transpose_ker A y hh

/-- In any splitting `ν = Aᵀ δ + h` with `h ∈ ker A`, `h` equals
`(LinearMap.ker A.toEuclideanLin).starProjection ν`. -/
theorem ker_eq_starProjection_ker_of_splitting (A : Matrix (Fin m) (Fin n) ℝ)
    {ν h : EuclideanSpace ℝ (Fin n)} {δ : EuclideanSpace ℝ (Fin m)}
    (hν : ν = Aᵀ.toEuclideanLin δ + h) (hh : h ∈ LinearMap.ker A.toEuclideanLin) :
    h = (LinearMap.ker A.toEuclideanLin).starProjection ν := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hh fun w hw ↦ ?_
  rw [show ν - h = Aᵀ.toEuclideanLin δ from (eq_sub_of_add_eq hν.symm).symm]
  exact inner_transpose_ker A δ hw

/-- Pseudoinverse projection identity onto `LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem transpose_pinv_toEuclideanLin_eq_starProjection (A : Matrix (Fin m) (Fin n) ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) :
    Aᵀ.toEuclideanLin (Aᵀ.pinv.toEuclideanLin ν) =
      (LinearMap.range Aᵀ.toEuclideanLin).starProjection ν :=
  transpose_eq_starProjection_range_of_splitting A (add_sub_cancel _ _).symm
    ((sub_transpose_mem_ker_iff_isLeastSquaresSol A ν _).mpr
      (Matrix.isLeastSquaresSol_pinv Aᵀ ν))

end SubspaceSplittingLemmas

/-! ### 3. Full row rank (`A.rank = m`), unique splitting, and Gaussian independence -/

section FullRowRankAndIndependence

variable {m n : ℕ}

/-- Full row rank `A.rank = m` implies `IsUnit (A * Aᵀ)`. -/
theorem isUnit_self_mul_transpose_of_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m) :
    IsUnit (A * Aᵀ) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A).mpr (by simpa using hA)

/-- Full row rank `A.rank = m` implies `(A * Aᵀ).PosDef`. -/
theorem posDef_self_mul_transpose_of_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m) :
    (A * Aᵀ).PosDef := by
  have hpsd : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  exact hpsd.posDef_iff_isUnit.mpr (isUnit_self_mul_transpose_of_rank_eq A hA)

/-- When `m ≤ n` and `A.rank = min m n`, `A.rank = m`. -/
theorem rank_eq_of_le_of_rank_eq_min (A : Matrix (Fin m) (Fin n) ℝ) (hle : m ≤ n)
    (hA : A.rank = min m n) : A.rank = m := by
  rwa [min_eq_left hle] at hA

/-- Equivalence for `(A * Aᵀ) *ᵥ δ.ofLp = A *ᵥ ν.ofLp` under full row rank `A.rank = m`. -/
theorem adjointNormal_eq_iff_of_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m)
    (ν : EuclideanSpace ℝ (Fin n)) (δ : EuclideanSpace ℝ (Fin m)) :
    (A * Aᵀ) *ᵥ δ.ofLp = A *ᵥ ν.ofLp ↔
      δ = (A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_self_mul_transpose_of_rank_eq A hA)
  rw [← (WithLp.ofLp_injective 2).eq_iff, toEuclideanLin_ofLp_eq_mulVec,
    toEuclideanLin_ofLp_eq_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc δ.ofLp = ((A * Aᵀ)⁻¹ * (A * Aᵀ)) *ᵥ δ.ofLp := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (A * Aᵀ)⁻¹ *ᵥ ((A * Aᵀ) *ᵥ δ.ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = (A * Aᵀ)⁻¹ *ᵥ (A *ᵥ ν.ofLp) := by rw [h]
  · calc (A * Aᵀ) *ᵥ δ.ofLp = ((A * Aᵀ) * (A * Aᵀ)⁻¹) *ᵥ (A *ᵥ ν.ofLp) := by
            rw [h, Matrix.mulVec_mulVec]
      _ = A *ᵥ ν.ofLp := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Unique existence of `δ` solving `(A * Aᵀ) *ᵥ δ.ofLp = A *ᵥ ν.ofLp` when `A.rank = m`. -/
theorem existsUnique_adjointNormal_of_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m)
    (ν : EuclideanSpace ℝ (Fin n)) :
    ∃! δ : EuclideanSpace ℝ (Fin m), (A * Aᵀ) *ᵥ δ.ofLp = A *ᵥ ν.ofLp :=
  ⟨_, (adjointNormal_eq_iff_of_rank_eq A hA ν _).mpr rfl,
    fun _ h ↦ (adjointNormal_eq_iff_of_rank_eq A hA ν _).mp h⟩

/-- Unique existence of the orthogonal splitting `(δ, h)` under full row rank `A.rank = m`. -/
theorem existsUnique_subspace_splitting_of_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m)
    (ν : EuclideanSpace ℝ (Fin n)) :
    ∃! p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n),
      ν = Aᵀ.toEuclideanLin p.1 + p.2 ∧ p.2 ∈ LinearMap.ker A.toEuclideanLin := by
  let δ₀ := (A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν)
  refine ⟨(δ₀, ν - Aᵀ.toEuclideanLin δ₀), (splitting_mem_ker_iff_mulVec A ν δ₀ _).mpr
    ⟨rfl, (adjointNormal_eq_iff_of_rank_eq A hA ν δ₀).mpr rfl⟩, fun ⟨δ, h⟩ hp ↦ ?_⟩
  obtain ⟨hh, hmul⟩ := (splitting_mem_ker_iff_mulVec A ν δ h).mp hp
  have hδ : δ = δ₀ := (adjointNormal_eq_iff_of_rank_eq A hA ν δ).mp hmul
  ext i <;> simp [hδ, hh]

/-- Explicit Moore–Penrose pseudoinverse `Aᵀ.pinv = (A * Aᵀ)⁻¹ * A` when `A.rank = m`. -/
theorem transpose_pinv_eq_inv_mul_of_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m) :
    Aᵀ.pinv = (A * Aᵀ)⁻¹ * A := by
  have hinj : Function.Injective Aᵀ.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective Aᵀ).mp
    (by rw [Matrix.rank_transpose, Fintype.card_fin, hA])
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    Matrix.pinv_eq_of_mulVec_injective hinj

/-- The adjoint-space splitting variable `δ(ν) = (A * Aᵀ)⁻¹ A ν`. -/
def splittingDelta (A : Matrix (Fin m) (Fin n) ℝ) (ν : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  (A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν)

/-- Definitional formula for `splittingDelta`. -/
theorem splittingDelta_def (A : Matrix (Fin m) (Fin n) ℝ) (ν : EuclideanSpace ℝ (Fin n)) :
    splittingDelta A ν = (A * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin ν) := rfl

@[simp, grind =] theorem splittingDelta_zero_left (ν : EuclideanSpace ℝ (Fin n)) :
    splittingDelta (0 : Matrix (Fin m) (Fin n) ℝ) ν = 0 := by simp [splittingDelta]

@[simp, grind =] theorem splittingDelta_zero_right (A : Matrix (Fin m) (Fin n) ℝ) :
    splittingDelta A 0 = 0 := by simp [splittingDelta]

/-- Matrix-linear representation `splittingDelta A ν = ((A * Aᵀ)⁻¹ * A).toEuclideanLin ν`. -/
theorem splittingDelta_eq_mul_toEuclideanLin (A : Matrix (Fin m) (Fin n) ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) :
    splittingDelta A ν = ((A * Aᵀ)⁻¹ * A).toEuclideanLin ν := by
  rw [splittingDelta_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]

/-- When `A.rank = m`, `splittingDelta A ν = Aᵀ.pinv.toEuclideanLin ν`. -/
theorem splittingDelta_eq_pinv_of_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m)
    (ν : EuclideanSpace ℝ (Fin n)) :
    splittingDelta A ν = Aᵀ.pinv.toEuclideanLin ν := by
  rw [splittingDelta_eq_mul_toEuclideanLin, transpose_pinv_eq_inv_mul_of_rank_eq A hA]

/-- The nullspace residual `h(ν) = ν - Aᵀ δ(ν)` in the orthogonal splitting of `ν`. -/
def splittingNull (A : Matrix (Fin m) (Fin n) ℝ) (ν : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ν - Aᵀ.toEuclideanLin (splittingDelta A ν)

/-- Definitional formula for `splittingNull`. -/
theorem splittingNull_def (A : Matrix (Fin m) (Fin n) ℝ) (ν : EuclideanSpace ℝ (Fin n)) :
    splittingNull A ν = ν - Aᵀ.toEuclideanLin (splittingDelta A ν) := rfl

@[simp, grind =] theorem splittingNull_zero_left (ν : EuclideanSpace ℝ (Fin n)) :
    splittingNull (0 : Matrix (Fin m) (Fin n) ℝ) ν = ν := by simp [splittingNull]

@[simp, grind =] theorem splittingNull_zero_right (A : Matrix (Fin m) (Fin n) ℝ) :
    splittingNull A 0 = 0 := by simp [splittingNull]

/-- Matrix-linear form `splittingNull A ν = (1 - Aᵀ * (A * Aᵀ)⁻¹ * A).toEuclideanLin ν`. -/
theorem splittingNull_eq_one_sub_mul (A : Matrix (Fin m) (Fin n) ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) :
    splittingNull A ν = (1 - Aᵀ * (A * Aᵀ)⁻¹ * A).toEuclideanLin ν := by
  rw [splittingNull_def, splittingDelta_def, map_sub Matrix.toEuclideanLin, LinearMap.sub_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_assoc]

/-- Coordinate `mulVec` form `(splittingNull A ν).ofLp = (1 - Aᵀ * (A * Aᵀ)⁻¹ * A) *ᵥ ν.ofLp`. -/
theorem splittingNull_ofLp_eq_mulVec (A : Matrix (Fin m) (Fin n) ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) :
    (splittingNull A ν).ofLp = (1 - Aᵀ * (A * Aᵀ)⁻¹ * A) *ᵥ ν.ofLp := by
  rw [splittingNull_eq_one_sub_mul, toEuclideanLin_ofLp_eq_mulVec]

/-- Decomposition identity `ν = Aᵀ.toEuclideanLin (splittingDelta A ν) + splittingNull A ν`. -/
theorem eq_transpose_splittingDelta_add_splittingNull (A : Matrix (Fin m) (Fin n) ℝ)
    (ν : EuclideanSpace ℝ (Fin n)) :
    ν = Aᵀ.toEuclideanLin (splittingDelta A ν) + splittingNull A ν := by
  rw [splittingNull_def, add_sub_cancel]

/-- When `A.rank = m`, `(A * Aᵀ) *ᵥ (splittingDelta A ν).ofLp = A *ᵥ ν.ofLp`. -/
theorem self_mul_transpose_mulVec_splittingDelta (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m)
    (ν : EuclideanSpace ℝ (Fin n)) :
    (A * Aᵀ) *ᵥ (splittingDelta A ν).ofLp = A *ᵥ ν.ofLp :=
  (adjointNormal_eq_iff_of_rank_eq A hA ν _).mpr rfl

/-- When `A.rank = m`, `splittingNull A ν ∈ LinearMap.ker A.toEuclideanLin`. -/
theorem splittingNull_mem_ker_of_rank_eq (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m)
    (ν : EuclideanSpace ℝ (Fin n)) :
    splittingNull A ν ∈ LinearMap.ker A.toEuclideanLin :=
  ((splitting_mem_ker_iff_mulVec A ν (splittingDelta A ν) (splittingNull A ν)).mpr
    ⟨rfl, self_mul_transpose_mulVec_splittingDelta A hA ν⟩).2

/-- When `A.rank = m`, `Aᵀ (splittingDelta A ν)` is the orthogonal projection of `ν` onto
`range Aᵀ`. -/
theorem transpose_splittingDelta_eq_starProjection (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) (ν : EuclideanSpace ℝ (Fin n)) :
    Aᵀ.toEuclideanLin (splittingDelta A ν) =
      (LinearMap.range Aᵀ.toEuclideanLin).starProjection ν :=
  transpose_eq_starProjection_range_of_splitting A
    (eq_transpose_splittingDelta_add_splittingNull A ν)
    (splittingNull_mem_ker_of_rank_eq A hA ν)

/-- When `A.rank = m`, `splittingNull A ν` is the orthogonal projection of `ν` onto `ker A`. -/
theorem splittingNull_eq_starProjection_ker (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) (ν : EuclideanSpace ℝ (Fin n)) :
    splittingNull A ν = (LinearMap.ker A.toEuclideanLin).starProjection ν :=
  ker_eq_starProjection_ker_of_splitting A (eq_transpose_splittingDelta_add_splittingNull A ν)
    (splittingNull_mem_ker_of_rank_eq A hA ν)

private lemma splitting_cross_cov_eq_zero (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m) :
    ((A * Aᵀ)⁻¹ * A) * (1 : Matrix (Fin n) (Fin n) ℝ) *
      (1 - Aᵀ * (A * Aᵀ)⁻¹ * A)ᵀ = 0 := by
  have hpos := posDef_self_mul_transpose_of_rank_eq A hA
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hsym : ((A * Aᵀ)⁻¹)ᵀ = (A * Aᵀ)⁻¹ := hpos.inv.isHermitian.eq
  have htrans : (1 - Aᵀ * (A * Aᵀ)⁻¹ * A)ᵀ = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  rw [Matrix.mul_one, htrans, Matrix.mul_sub, Matrix.mul_one]
  calc
    (A * Aᵀ)⁻¹ * A - ((A * Aᵀ)⁻¹ * A) * (Aᵀ * (A * Aᵀ)⁻¹ * A)
        = (A * Aᵀ)⁻¹ * A - ((A * Aᵀ)⁻¹ * (A * Aᵀ)) * (A * Aᵀ)⁻¹ * A := by
            simp only [Matrix.mul_assoc]
    _ = 0 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, sub_self]

/-- **Gaussian independence of splitting components**: when `A.rank = m`, `splittingDelta A` and
`splittingNull A` are independent under `multivariateGaussian 0 1`. -/
theorem indepFun_splittingDelta_splittingNull_gaussian (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) :
    IndepFun (splittingDelta A) (splittingNull A)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [show splittingDelta A = ((A * Aᵀ)⁻¹ * A).toEuclideanLin from
      funext (splittingDelta_eq_mul_toEuclideanLin A),
    show splittingNull A = (1 - Aᵀ * (A * Aᵀ)⁻¹ * A).toEuclideanLin from
      funext (splittingNull_eq_one_sub_mul A)]
  exact (TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff 0 Matrix.PosSemidef.one
    ((A * Aᵀ)⁻¹ * A) (1 - Aᵀ * (A * Aᵀ)⁻¹ * A)).mpr (splitting_cross_cov_eq_zero A hA)

/-- **Gaussian independence of splitting components for a standard-normal random vector**: if
`A.rank = m` and `ν ~ N(0, I_n)`, then `splittingDelta A ∘ ν` and `splittingNull A ∘ ν` are
independent (`IndepFun`). -/
theorem indepFun_splittingDelta_splittingNull_of_hasLaw (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Ω → EuclideanSpace ℝ (Fin n)}
    (hν : HasLaw ν (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) P) :
    IndepFun (fun ω ↦ splittingDelta A (ν ω)) (fun ω ↦ splittingNull A (ν ω)) P := by
  rw [show (fun ω ↦ splittingDelta A (ν ω)) = fun ω ↦ ((A * Aᵀ)⁻¹ * A).toEuclideanLin (ν ω) from
      funext fun ω ↦ splittingDelta_eq_mul_toEuclideanLin A (ν ω),
    show (fun ω ↦ splittingNull A (ν ω)) =
        fun ω ↦ (1 - Aᵀ * (A * Aᵀ)⁻¹ * A).toEuclideanLin (ν ω) from
      funext fun ω ↦ splittingNull_eq_one_sub_mul A (ν ω)]
  exact (TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff
    Matrix.PosSemidef.one hν ((A * Aᵀ)⁻¹ * A) (1 - Aᵀ * (A * Aᵀ)⁻¹ * A)).mpr
    (splitting_cross_cov_eq_zero A hA)

end FullRowRankAndIndependence

end Papers.arxiv_2502_05703

end
