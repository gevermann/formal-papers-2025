module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh, "A
   Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of
   Polynomial Optimization", arXiv:2512.06359 (v1), https://arxiv.org/abs/2512.06359, DOI:
   https://doi.org/10.1007/s10107-026-02395-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06359.Defs
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Analysis.Matrix.PosSemidefProjection
import PaperLib.Optimization.VariationalAnalysis.ConvexPartlySmooth
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Closed-Form Facial Projection, Dual Variable Recovery, and Projection Decomposition

This module formalizes Sections 3.3 (`\label{subsec-CVX-phase}`, `main.tex:1368-1376`),
3.5 (`\label{subsec-recover-dual}`, Theorem 4 `\label{thm-recovery}` & Remark 5,
`main.tex:1531-1585`), and 3.6 (Lemma 2 `\label{lemma-proj-decomp}`, `main.tex:1588-1639`) of
`arXiv:2512.06359v1` inside `namespace Papers.arxiv_2512_06359` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Full-row-rank null-projector algebra**:
   `HasFullRowRank`, equivalences to `(A * Aᵀ).PosDef` and `IsUnit (A * Aᵀ).det`, null-projector
   identities `A * nullProjMatrix A = 0`, `nullProjMatrix A * Aᵀ = 0`,
   `nullProjMatrix A * nullProjMatrix A = nullProjMatrix A`, fixed-point characterizations of
   `facialSubspace A`, and the orthogonal projection `nullProjSymm A` (`G ↦ J G J`).
2. **Closed-form facial PSD projection (`\eqref{eq-CVX-PG}`, `main.tex:1370-1376`)**:
   `psdCone_proj_mem_facialSubspace` and `metricProj_facialSubspace_inter_psdCone`.
3. **Gradient of `almSubObj`, Theorem 4, and Remark 5
   (`main.tex:1537-1581`)**:
   `almSubGrad`, `hasGradientAt_almSubObj`, `convexOn_almSubObj`, `lipschitzWith_almSubGrad`,
   `IsSubproblemKKT`, `recoveredDualU`, `reducedDualSlack`, `isSubproblemKKT_recoveredDualU`,
   `exists_isSubproblemKKT_iff_reduced`, `thm_recovery`, `almSubObj_minimizer_tfae`, and
   strict-complementarity failure `not_posDef_add_reducedDualSlack` /
   `exists_isSubproblemKKT_not_strictComplementarity`.
4. **Block-decoupled projection decomposition (Lemma 2 `\label{lemma-proj-decomp}`,
   `main.tex:1602-1639`)**:
   `toMatrix_metricProj_nonnegSymmCone_apply`, `expSumBlock`, `normConsistencyProj`,
   `metricProj_normConsistencySet_eq`, and `lemma_proj_decomp`.
-/

public section

namespace Papers.arxiv_2512_06359

open scoped Matrix NNReal InnerProductSpace

/-! ### 1. Full Row Rank and Null-Space Projector Algebra -/

/-- A matrix `A : Matrix m ι ℝ` has full row rank if `A.mulVecLin : (ι → ℝ) →ₗ[ℝ] (m → ℝ)` is
surjective. -/
def HasFullRowRank {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) : Prop :=
  Function.Surjective A.mulVecLin

/-- Definitional formula for `HasFullRowRank`. -/
theorem hasFullRowRank_def {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) :
    HasFullRowRank A = Function.Surjective A.mulVecLin := by
  dsimp [HasFullRowRank]

/-- Unfolding equivalence for `HasFullRowRank`. -/
@[simp] theorem hasFullRowRank_iff {m ι : Type*} [Fintype ι] {A : Matrix m ι ℝ} :
    HasFullRowRank A ↔ Function.Surjective A.mulVecLin := Iff.rfl

/-- If `HasFullRowRank A`, then `Aᵀ.mulVecLin` is injective. -/
theorem HasFullRowRank.injective_transpose_mulVecLin {m ι : Type*} [Fintype m] [Fintype ι]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A) :
    Function.Injective Aᵀ.mulVecLin := by
  intro u v huv
  have hdiff : Aᵀ *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]
    exact huv
  obtain ⟨z, hz⟩ := hA (u - v)
  have hdot : (u - v) ⬝ᵥ (u - v) = 0 := by
    have hz' : A *ᵥ z = u - v := hz
    calc (u - v) ⬝ᵥ (u - v)
        _ = (u - v) ⬝ᵥ (A *ᵥ z) := by rw [hz']
        _ = (Aᵀ *ᵥ (u - v)) ⬝ᵥ z := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = 0 := by rw [hdiff, zero_dotProduct]
  have hsum : ∑ i : m, (u - v) i ^ 2 = 0 := by
    simpa only [dotProduct, sq] using hdot
  ext i
  have hi0 : (u - v) i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)

/-- `HasFullRowRank A` holds if and only if `A * Aᵀ` is positive definite. -/
theorem hasFullRowRank_iff_posDef_mul_transpose {m ι : Type*} [Finite m] [Fintype ι]
    {A : Matrix m ι ℝ} :
    HasFullRowRank A ↔ (A * Aᵀ).PosDef := by
  cases nonempty_fintype m
  classical
  refine ⟨fun hA ↦ ?_, fun hpos y ↦ ?_⟩
  · have hHerm : (A * Aᵀ).IsHermitian := by ext i j; simp [Matrix.mul_apply, mul_comm]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun u hu ↦ ?_
    have hAtu : Aᵀ *ᵥ u ≠ 0 := fun h0 ↦
      hu (hA.injective_transpose_mulVecLin (by rw [Matrix.mulVecLin_apply, h0, map_zero]))
    have hdot : star u ⬝ᵥ ((A * Aᵀ) *ᵥ u) = ∑ j : ι, (Aᵀ *ᵥ u) j ^ 2 := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct]
      simp only [sq]
    rw [hdot]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hAtu
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  · have hunit : IsUnit (A * Aᵀ).det := isUnit_iff_ne_zero.mpr (ne_of_gt hpos.det_pos)
    refine ⟨Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y), ?_⟩
    change A *ᵥ (Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y)) = y
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]

/-- `HasFullRowRank A` holds if and only if `det (A * Aᵀ)` is a unit in `ℝ`. -/
theorem hasFullRowRank_iff_isUnit_det_mul_transpose {m ι : Type*}
    [Fintype m] [DecidableEq m] [Fintype ι] {A : Matrix m ι ℝ} :
    HasFullRowRank A ↔ IsUnit (A * Aᵀ).det := by
  refine ⟨fun hA ↦ ?_, fun hunit y ↦ ?_⟩
  · exact isUnit_iff_ne_zero.mpr
      (ne_of_gt (hasFullRowRank_iff_posDef_mul_transpose.mp hA).det_pos)
  · refine ⟨Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y), ?_⟩
    change A *ᵥ (Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y)) = y
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]

/-- Under `HasFullRowRank A`, `A * nullProjMatrix A = 0`. -/
theorem HasFullRowRank.mul_nullProjMatrix {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A) :
    A * nullProjMatrix A = 0 := by
  rw [nullProjMatrix_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (hasFullRowRank_iff_isUnit_det_mul_transpose.mp hA),
    Matrix.one_mul, sub_self]

/-- Under `HasFullRowRank A`, `nullProjMatrix A * Aᵀ = 0`. -/
theorem HasFullRowRank.nullProjMatrix_mul_transpose {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A) :
    nullProjMatrix A * Aᵀ = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
    (isSymm_nullProjMatrix A).eq, Matrix.transpose_zero]
  exact hA.mul_nullProjMatrix

/-- Under `HasFullRowRank A`, `nullProjMatrix A` is idempotent (`J * J = J`). -/
theorem HasFullRowRank.nullProjMatrix_mul_self {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A) :
    nullProjMatrix A * nullProjMatrix A = nullProjMatrix A := by
  calc nullProjMatrix A * nullProjMatrix A
      _ = (1 - Aᵀ * (A * Aᵀ)⁻¹ * A) * nullProjMatrix A := by rw [← nullProjMatrix_def]
      _ = nullProjMatrix A := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hA.mul_nullProjMatrix,
          Matrix.mul_zero, sub_zero]

/-- For `X ∈ facialSubspace A`, left multiplication by `nullProjMatrix A` fixes `X.toMatrix`. -/
theorem nullProjMatrix_mul_toMatrix_of_mem_facialSubspace {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    {A : Matrix m ι ℝ} {X : Matrix.SymmFrobenius ι} (hX : X ∈ facialSubspace A) :
    nullProjMatrix A * X.toMatrix = X.toMatrix := by
  rw [nullProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    mem_facialSubspace_iff.mp hX, Matrix.mul_zero, sub_zero]

/-- For `X ∈ facialSubspace A`, right multiplication by `nullProjMatrix A` fixes `X.toMatrix`. -/
theorem toMatrix_mul_nullProjMatrix_of_mem_facialSubspace {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    {A : Matrix m ι ℝ} {X : Matrix.SymmFrobenius ι} (hX : X ∈ facialSubspace A) :
    X.toMatrix * nullProjMatrix A = X.toMatrix := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, (isSymm_nullProjMatrix A).eq,
    X.transpose_toMatrix]
  exact nullProjMatrix_mul_toMatrix_of_mem_facialSubspace hX

/-- Under `HasFullRowRank A`, `X ∈ facialSubspace A` holds iff
`nullProjMatrix A * X.toMatrix = X.toMatrix`. -/
theorem mem_facialSubspace_iff_nullProjMatrix_mul_eq {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A) {X : Matrix.SymmFrobenius ι} :
    X ∈ facialSubspace A ↔ nullProjMatrix A * X.toMatrix = X.toMatrix := by
  refine ⟨nullProjMatrix_mul_toMatrix_of_mem_facialSubspace, fun h ↦ ?_⟩
  rw [mem_facialSubspace_iff, ← h, ← Matrix.mul_assoc, hA.mul_nullProjMatrix, Matrix.zero_mul]

/-- Under `HasFullRowRank A`, `X ∈ facialSubspace A` holds iff
`nullProjMatrix A * X.toMatrix * nullProjMatrix A = X.toMatrix`. -/
theorem mem_facialSubspace_iff_nullProjMatrix_conj_eq {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A) {X : Matrix.SymmFrobenius ι} :
    X ∈ facialSubspace A ↔ nullProjMatrix A * X.toMatrix * nullProjMatrix A = X.toMatrix := by
  refine ⟨fun hX ↦ by
      rw [nullProjMatrix_mul_toMatrix_of_mem_facialSubspace hX,
        toMatrix_mul_nullProjMatrix_of_mem_facialSubspace hX],
    fun h ↦ ?_⟩
  rw [mem_facialSubspace_iff, ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hA.mul_nullProjMatrix, Matrix.zero_mul, Matrix.zero_mul]

/-- Symmetric sandwich projection `G ↦ J G J` on `Matrix.SymmFrobenius ι`, where
`J = nullProjMatrix A`. -/
noncomputable def nullProjSymm {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) :
    Matrix.SymmFrobenius ι →ₗ[ℝ] Matrix.SymmFrobenius ι where
  toFun G := Matrix.SymmFrobenius.ofIsSymm
    (nullProjMatrix A * G.toMatrix * nullProjMatrix A)
    (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        (isSymm_nullProjMatrix A).eq, G.transpose_toMatrix, Matrix.mul_assoc])
  map_add' G₁ G₂ := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c G := by ext i j; simp

/-- Definitional formula for `nullProjSymm`. -/
theorem nullProjSymm_def {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) (G : Matrix.SymmFrobenius ι) :
    nullProjSymm A G = Matrix.SymmFrobenius.ofIsSymm
      (nullProjMatrix A * G.toMatrix * nullProjMatrix A)
      (by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          (isSymm_nullProjMatrix A).eq, G.transpose_toMatrix, Matrix.mul_assoc]) := by
  dsimp [nullProjSymm]

/-- Underlying matrix of `nullProjSymm A G` is
`nullProjMatrix A * G.toMatrix * nullProjMatrix A`. -/
@[simp] theorem toMatrix_nullProjSymm {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) (G : Matrix.SymmFrobenius ι) :
    (nullProjSymm A G).toMatrix = nullProjMatrix A * G.toMatrix * nullProjMatrix A := by
  dsimp [nullProjSymm]

/-- Under `HasFullRowRank A`, `nullProjSymm A G` belongs to `facialSubspace A`. -/
theorem nullProjSymm_mem_facialSubspace {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] {A : Matrix m ι ℝ} (hA : HasFullRowRank A)
    (G : Matrix.SymmFrobenius ι) :
    nullProjSymm A G ∈ facialSubspace A := by
  rw [mem_facialSubspace_iff, toMatrix_nullProjSymm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hA.mul_nullProjMatrix, Matrix.zero_mul, Matrix.zero_mul]

/-- Every `Z ∈ facialSubspace A` is fixed by `nullProjSymm A`. -/
theorem nullProjSymm_eq_self_of_mem_facialSubspace {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] {A : Matrix m ι ℝ} {Z : Matrix.SymmFrobenius ι}
    (hZ : Z ∈ facialSubspace A) :
    nullProjSymm A Z = Z := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  rw [toMatrix_nullProjSymm, nullProjMatrix_mul_toMatrix_of_mem_facialSubspace hZ,
    toMatrix_mul_nullProjMatrix_of_mem_facialSubspace hZ]

/-- Under `HasFullRowRank A`, `nullProjSymm A` is idempotent. -/
theorem nullProjSymm_idem {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] {A : Matrix m ι ℝ} (hA : HasFullRowRank A)
    (G : Matrix.SymmFrobenius ι) :
    nullProjSymm A (nullProjSymm A G) = nullProjSymm A G :=
  nullProjSymm_eq_self_of_mem_facialSubspace (nullProjSymm_mem_facialSubspace hA G)

/-- Self-adjointness of `nullProjSymm A` with respect to the Frobenius inner product. -/
theorem inner_nullProjSymm_left {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) (G H : Matrix.SymmFrobenius ι) :
    inner ℝ (nullProjSymm A G) H = inner ℝ G (nullProjSymm A H) := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_trace_mul,
    toMatrix_nullProjSymm, toMatrix_nullProjSymm]
  calc ((nullProjMatrix A * G.toMatrix * nullProjMatrix A) * H.toMatrix).trace
      _ = (nullProjMatrix A * (G.toMatrix * nullProjMatrix A * H.toMatrix)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((G.toMatrix * nullProjMatrix A * H.toMatrix) * nullProjMatrix A).trace :=
        Matrix.trace_mul_comm _ _
      _ = (G.toMatrix * (nullProjMatrix A * H.toMatrix * nullProjMatrix A)).trace := by
        simp only [Matrix.mul_assoc]

/-- The residual `G - nullProjSymm A G` is orthogonal to every `Z ∈ facialSubspace A`. -/
theorem inner_sub_nullProjSymm_eq_zero {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) (G : Matrix.SymmFrobenius ι)
    {Z : Matrix.SymmFrobenius ι} (hZ : Z ∈ facialSubspace A) :
    inner ℝ (G - nullProjSymm A G) Z = 0 := by
  rw [inner_sub_left, inner_nullProjSymm_left, nullProjSymm_eq_self_of_mem_facialSubspace hZ,
    sub_self]

/-- Under `HasFullRowRank A`, `nullProjSymm A` is the Euclidean metric projection onto
`facialSubspace A`. -/
theorem metricProj_facialSubspace {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] {A : Matrix m ι ℝ} (hA : HasFullRowRank A)
    (G : Matrix.SymmFrobenius ι) :
    Optimization.metricProj (facialSubspace A : Set (Matrix.SymmFrobenius ι)) G =
      nullProjSymm A G := by
  have hne : (facialSubspace A : Set (Matrix.SymmFrobenius ι)).Nonempty :=
    ⟨0, (facialSubspace A).zero_mem⟩
  have hcl : IsClosed (facialSubspace A : Set (Matrix.SymmFrobenius ι)) :=
    Submodule.isClosed_of_finiteDimensional (facialSubspace A)
  have hcv : Convex ℝ (facialSubspace A : Set (Matrix.SymmFrobenius ι)) :=
    (facialSubspace A).convex
  symm
  rw [Optimization.eq_metricProj_iff hne hcl hcv]
  refine ⟨nullProjSymm_mem_facialSubspace hA G, fun Y hY ↦ ?_⟩
  have hsub : Y - nullProjSymm A G ∈ facialSubspace A :=
    (facialSubspace A).sub_mem hY (nullProjSymm_mem_facialSubspace hA G)
  rw [inner_sub_nullProjSymm_eq_zero A G hsub]

/-- `nullProjSymm A` preserves positive semidefiniteness. -/
theorem nullProjSymm_mem_psdCone {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ)
    {S : Matrix.SymmFrobenius ι} (hS : S ∈ ProperCone.psdCone ι) :
    nullProjSymm A S ∈ ProperCone.psdCone ι := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_nullProjSymm]
  have hJ : (nullProjMatrix A)ᴴ = nullProjMatrix A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_nullProjMatrix A).eq]
  simpa only [hJ] using
    (ProperCone.mem_psdCone_iff.mp hS).conjTranspose_mul_mul_same (nullProjMatrix A)

/-! ### 2. Closed-Form Facial Positive Semidefinite Projection -/

/-- Spectral positive-part invariance of `facialSubspace A`: if `H ∈ facialSubspace A`, then its
Euclidean PSD projection `(ProperCone.psdCone ι).proj H` also lies in `facialSubspace A`. -/
theorem psdCone_proj_mem_facialSubspace {m ι : Type*} [Fintype ι]
    {A : Matrix m ι ℝ} {H : Matrix.SymmFrobenius ι} (hH : H ∈ facialSubspace A) :
    (ProperCone.psdCone ι).proj H ∈ facialSubspace A := by
  classical
  open scoped MatrixOrder in
  have hHerm : H.toMatrix.IsHermitian := H.isHermitian_toMatrix
  have hpos_eq : ((ProperCone.psdCone ι).proj H).toMatrix = hHerm.posSemidefPart := by
    rw [ProperCone.psdCone_proj_eq_posPart, hHerm.posSemidefPart_eq_posPart]
    have hpos : 0 ≤ H.posPart.toMatrix :=
      Matrix.nonneg_iff_posSemidef.mpr (ProperCone.mem_psdCone_iff.mp H.posPart_mem_psdCone)
    have hneg : 0 ≤ (-H.negPart).toMatrix :=
      Matrix.nonneg_iff_posSemidef.mpr (ProperCone.mem_psdCone_iff.mp H.neg_negPart_mem_psdCone)
    have hsub : H.toMatrix = H.posPart.toMatrix - (-H.negPart).toMatrix := by
      rw [map_neg, sub_neg_eq_add, ← map_add, H.posPart_add_negPart]
    have hmul : H.posPart.toMatrix * (-H.negPart).toMatrix = 0 := by
      rw [map_neg, Matrix.mul_neg, H.toMatrix_posPart_mul_toMatrix_negPart, neg_zero]
    exact (CFC.posPart_negPart_unique hsub hmul hpos hneg).1.symm
  rw [mem_facialSubspace_iff, hpos_eq]
  apply Matrix.ext
  intro i k
  let r : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j ↦ A i j)
  have hr0 : Matrix.toEuclideanLin H.toMatrix r = ((0 : ℝ) : ℝ) • r := by
    ext l
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, zero_smul,
      WithLp.ofLp_zero, Pi.zero_apply]
    have hik : (A * H.toMatrix) i l = 0 := by rw [mem_facialSubspace_iff.mp hH]; rfl
    rw [Matrix.mul_apply] at hik
    calc ∑ j : ι, H.toMatrix l j * A i j
        _ = ∑ j : ι, A i j * H.toMatrix j l := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [H.toMatrix_apply_comm l j, mul_comm]
        _ = 0 := hik
  have hpos_r := hHerm.toEuclideanLin_posSemidefPart_apply_of_apply_eq_smul hr0
  have hpos_symm : hHerm.posSemidefPart.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hHerm.isHermitian_posSemidefPart
  have hk0 : (hHerm.posSemidefPart *ᵥ r.ofLp) k = 0 := by
    have hk_raw := congrFun (congrArg WithLp.ofLp hpos_r) k
    change (hHerm.posSemidefPart *ᵥ r.ofLp) k = max (0 : ℝ) 0 * r.ofLp k at hk_raw
    rw [hk_raw, max_self, zero_mul]
  rw [Matrix.mulVec, dotProduct] at hk0
  rw [Matrix.mul_apply, Matrix.zero_apply]
  calc ∑ j : ι, A i j * hHerm.posSemidefPart j k
      _ = ∑ j : ι, hHerm.posSemidefPart k j * A i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym_jk : hHerm.posSemidefPart j k = hHerm.posSemidefPart k j :=
          congrFun (congrFun hpos_symm.eq k) j
        rw [hsym_jk, mul_comm]
      _ = 0 := hk0

/-- Closed-form Euclidean projection onto the exposed face `(facialSubspace A) ∩ (psdCone ι)`:
under `HasFullRowRank A`, projecting `G` onto the face equals `(psdCone ι).proj (J G J)`. -/
theorem metricProj_facialSubspace_inter_psdCone {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A) (G : Matrix.SymmFrobenius ι) :
    Optimization.metricProj
        ((facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
          (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))) G =
      (ProperCone.psdCone ι).proj (nullProjSymm A G) := by
  let Ω := (facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
    (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))
  have hne : Ω.Nonempty := ⟨0, (facialSubspace A).zero_mem, (ProperCone.psdCone ι).zero_mem⟩
  have hcl : IsClosed Ω :=
    (Submodule.isClosed_of_finiteDimensional (facialSubspace A)).inter
      (ProperCone.psdCone ι).isClosed
  have hcv : Convex ℝ Ω := (facialSubspace A).convex.inter (ProperCone.psdCone ι).convex
  let H := nullProjSymm A G
  let P := (ProperCone.psdCone ι).proj H
  have hPF : P ∈ facialSubspace A :=
    psdCone_proj_mem_facialSubspace (nullProjSymm_mem_facialSubspace hA G)
  have hPP : P ∈ ProperCone.psdCone ι := (ProperCone.psdCone ι).proj_mem H
  symm
  rw [Optimization.eq_metricProj_iff hne hcl hcv]
  refine ⟨⟨hPF, hPP⟩, fun Y ⟨hYF, hYP⟩ ↦ ?_⟩
  have hsplit : G - P = (G - H) + (H - P) := by abel
  rw [hsplit, inner_add_left]
  have h1 : inner ℝ (G - H) (Y - P) = 0 :=
    inner_sub_nullProjSymm_eq_zero A G ((facialSubspace A).sub_mem hYF hPF)
  have h2 : inner ℝ (H - P) (Y - P) ≤ 0 := ProperCone.inner_sub_proj_le_zero hYP
  linarith

/-! ### 3. Gradient of `almSubObj` and Dual Variable Recovery -/

/-- Gradient $\nabla \phi(X)$ of the reduced convex ALM subproblem objective `almSubObj`. -/
noncomputable def almSubGrad {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W X : Matrix.SymmFrobenius ι) : Matrix.SymmFrobenius ι :=
  C + σ • LinearMap.adjoint Q (Q X - b - σ⁻¹ • y) +
    σ • (X - σ⁻¹ • W - Optimization.metricProj P (X - σ⁻¹ • W))

/-- Unapplied definitional formula for `almSubGrad`. -/
theorem almSubGrad_def {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) :
    almSubGrad C Q b P σ y W = fun X ↦
      C + σ • LinearMap.adjoint Q (Q X - b - σ⁻¹ • y) +
        σ • (X - σ⁻¹ • W - Optimization.metricProj P (X - σ⁻¹ • W)) := by
  ext X
  dsimp [almSubGrad]

/-- Pointwise evaluation formula for `almSubGrad`. -/
@[simp] theorem almSubGrad_apply {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) (P : Set (Matrix.SymmFrobenius ι)) (σ : ℝ)
    (y : EuclideanSpace ℝ d) (W X : Matrix.SymmFrobenius ι) :
    almSubGrad C Q b P σ y W X =
      C + σ • LinearMap.adjoint Q (Q X - b - σ⁻¹ • y) +
        σ • (X - σ⁻¹ • W - Optimization.metricProj P (X - σ⁻¹ • W)) := by
  dsimp [almSubGrad]

private theorem isProper_erealIndicator_of_nonempty {H : Type*} {P : Set H} (hne : P.Nonempty) :
    TauCeti.IsProper (Optimization.erealIndicator P) := by
  rw [TauCeti.isProper_iff]
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨Optimization.erealIndicator_ne_bot P, x₀, by simp [hx₀]⟩

private theorem lowerSemicontinuous_erealIndicator {H : Type*} [TopologicalSpace H]
    {P : Set H} (hclosed : IsClosed P) :
    LowerSemicontinuous (Optimization.erealIndicator P) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  by_cases ha0 : a < 0
  · have huniv : Optimization.erealIndicator P ⁻¹' Set.Ioi a = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      by_cases hx : x ∈ P
      · simp [hx, ha0]
      · simp [hx, lt_of_lt_of_le ha0 le_top]
    rw [huniv]
    exact isOpen_univ
  · by_cases hatop : a = ⊤
    · subst hatop
      have hemp : Optimization.erealIndicator P ⁻¹' Set.Ioi (⊤ : EReal) = ∅ := by
        ext x; simp
      rw [hemp]
      exact isOpen_empty
    · have ha_ge : (0 : EReal) ≤ a := not_lt.mp ha0
      have ha_lt : a < ⊤ := lt_top_iff_ne_top.mpr hatop
      have hcompl : Optimization.erealIndicator P ⁻¹' Set.Ioi a = Pᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff]
        by_cases hx : x ∈ P
        · simp [hx, not_lt.mpr ha_ge]
        · simp [hx, ha_lt]
      rw [hcompl]
      exact hclosed.isOpen_compl

private theorem proximalMap_erealIndicator_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Set H} (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P) (z : H) :
    TauCeti.proximalMap (Optimization.erealIndicator P) 1 z = Optimization.metricProj P z := by
  have hprop := isProper_erealIndicator_of_nonempty hne
  have hepi := Optimization.convex_epigraph_erealIndicator hconv
  have hlsc := lowerSemicontinuous_erealIndicator hclosed
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hepi zero_lt_one]
  simp only [NNReal.coe_one, inv_one, one_smul]
  rw [← Optimization.erealSubdifferential_def,
    Optimization.erealSubdifferential_erealIndicator_eq_normalCone,
    Optimization.mem_normalCone_iff]
  exact ⟨Optimization.metricProj_mem hne hclosed hconv z,
    fun y hy ↦ Optimization.inner_sub_metricProj_le_zero hne hclosed hconv z hy⟩

private theorem moreauEnvelope_erealIndicator_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : Set H} (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P) (z : H) :
    TauCeti.moreauEnvelope (Optimization.erealIndicator P) 1 z =
      (1 / 2 : ℝ) * ‖z - Optimization.metricProj P z‖ ^ 2 := by
  have hprop := isProper_erealIndicator_of_nonempty hne
  have hepi := Optimization.convex_epigraph_erealIndicator hconv
  have hlsc := lowerSemicontinuous_erealIndicator hclosed
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hprop hepi hlsc zero_lt_one,
    proximalMap_erealIndicator_one hne hclosed hconv z,
    Optimization.erealIndicator_of_mem (Optimization.metricProj_mem hne hclosed hconv z)]
  simp only [EReal.toReal_zero, zero_add, NNReal.coe_one, mul_one]
  ring

private theorem hasGradientAt_half_norm_linear_sub_sq
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : H →ₗ[ℝ] E) (c : E) (X : H) :
    HasGradientAt (fun Z : H ↦ (1 / 2 : ℝ) * ‖Q Z - c‖ ^ 2)
      (LinearMap.adjoint Q (Q X - c)) X := by
  let Qc : H →L[ℝ] E := Q.toContinuousLinearMap
  have hAff : HasFDerivAt (fun Z : H ↦ Qc Z - c) Qc X :=
    Qc.hasFDerivAt.sub_const c
  have hSq : HasFDerivAt (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
      (InnerProductSpace.toDual ℝ E (Qc X - c)) (Qc X - c) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hid : (fun h : E ↦ (1 / 2 : ℝ) * ‖(Qc X - c) + h‖ ^ 2 - (1 / 2 : ℝ) * ‖Qc X - c‖ ^ 2 -
        (InnerProductSpace.toDual ℝ E (Qc X - c)) h) = fun h : E ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
      ext h
      rw [norm_add_sq_real, InnerProductSpace.toDual_apply_apply]
      ring
    rw [hid, Asymptotics.isLittleO_iff]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨2 * ε, by positivity, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg h]
  have hComp : HasFDerivAt (fun Z : H ↦ (1 / 2 : ℝ) * ‖Q Z - c‖ ^ 2)
      ((InnerProductSpace.toDual ℝ E (Qc X - c)).comp Qc) X := by
    simpa only [Function.comp_def, Qc, LinearMap.coe_toContinuousLinearMap'] using
      hSq.comp X hAff
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hComp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, Qc,
    LinearMap.coe_toContinuousLinearMap', LinearMap.adjoint_inner_left]

/-- `almSubObj` is differentiable everywhere with explicit gradient `almSubGrad`. -/
theorem hasGradientAt_almSubObj {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) {P : Set (Matrix.SymmFrobenius ι)} {σ : ℝ}
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W X : Matrix.SymmFrobenius ι) :
    HasGradientAt (almSubObj C Q b P σ y W) (almSubGrad C Q b P σ y W X) X := by
  let D := InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius ι)
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun Z : Matrix.SymmFrobenius ι ↦ inner ℝ C Z) (D C) X :=
    (D C).hasFDerivAt
  have h2_base := (hasGradientAt_half_norm_linear_sub_sq Q (b + σ⁻¹ • y) X).hasFDerivAt
  have h2 : HasFDerivAt
      (fun Z : Matrix.SymmFrobenius ι ↦ (σ / 2) * ‖σ⁻¹ • y - (Q Z - b)‖ ^ 2)
      (σ • D (LinearMap.adjoint Q (Q X - b - σ⁻¹ • y))) X := by
    have h2_smul := h2_base.const_smul σ
    have hgrad : Q X - (b + σ⁻¹ • y) = Q X - b - σ⁻¹ • y := by abel
    rw [hgrad] at h2_smul
    refine h2_smul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul]
    dsimp only
    have hsub : σ⁻¹ • y - (Q Z - b) = -(Q Z - (b + σ⁻¹ • y)) := by abel
    rw [hsub, norm_neg]
    ring
  have hprop := isProper_erealIndicator_of_nonempty hne
  have hepi := Optimization.convex_epigraph_erealIndicator hconv
  have hlsc := lowerSemicontinuous_erealIndicator hclosed
  have hmor := (TauCeti.hasGradientAt_moreauEnvelope hprop hepi hlsc (τ := 1) zero_lt_one
    (X - σ⁻¹ • W)).hasFDerivAt
  rw [proximalMap_erealIndicator_one hne hclosed hconv] at hmor
  simp only [NNReal.coe_one, inv_one, one_smul] at hmor
  have h3_shift : HasFDerivAt
      (fun Z : Matrix.SymmFrobenius ι ↦
        TauCeti.moreauEnvelope (Optimization.erealIndicator P) 1 (Z - σ⁻¹ • W))
      (D (X - σ⁻¹ • W - Optimization.metricProj P (X - σ⁻¹ • W))) X := by
    have htr : HasFDerivAt (fun Z : Matrix.SymmFrobenius ι ↦ Z - σ⁻¹ • W)
        (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius ι)) X :=
      (hasFDerivAt_id X).sub_const (σ⁻¹ • W)
    simpa [Function.comp_def, D] using hmor.comp X htr
  have h3 : HasFDerivAt
      (fun Z : Matrix.SymmFrobenius ι ↦
        (σ / 2) * ‖Z - σ⁻¹ • W - Optimization.metricProj P (Z - σ⁻¹ • W)‖ ^ 2)
      (σ • D (X - σ⁻¹ • W - Optimization.metricProj P (X - σ⁻¹ • W))) X := by
    refine (h3_shift.const_smul σ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, moreauEnvelope_erealIndicator_one hne hclosed hconv]
    ring
  have hsum : HasFDerivAt (almSubObj C Q b P σ y W)
      (D C + σ • D (LinearMap.adjoint Q (Q X - b - σ⁻¹ • y)) +
        σ • D (X - σ⁻¹ • W - Optimization.metricProj P (X - σ⁻¹ • W))) X :=
    ((h1.add h2).add h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ by
      rw [almSubObj_def]
      rfl)
  refine hsum.congr_fderiv ?_
  simp only [D, almSubGrad_apply, map_add, map_smul]

/-- `gradient (almSubObj C Q b P σ y W) X` equals `almSubGrad C Q b P σ y W X`. -/
theorem gradient_almSubObj {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) {P : Set (Matrix.SymmFrobenius ι)} {σ : ℝ}
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W X : Matrix.SymmFrobenius ι) :
    gradient (almSubObj C Q b P σ y W) X = almSubGrad C Q b P σ y W X :=
  (hasGradientAt_almSubObj C Q b hne hclosed hconv y W X).gradient

/-- Global convexity of `almSubObj C Q b P σ y W` on `Matrix.SymmFrobenius ι` when `0 ≤ σ` and
`P` is nonempty, closed, and convex. -/
theorem convexOn_almSubObj {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) {P : Set (Matrix.SymmFrobenius ι)} {σ : ℝ}
    (hσ : 0 ≤ σ) (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) :
    ConvexOn ℝ Set.univ (almSubObj C Q b P σ y W) := by
  have h1 : ConvexOn ℝ Set.univ (fun X : Matrix.SymmFrobenius ι ↦ inner ℝ C X) :=
    (innerSL ℝ C).toLinearMap.convexOn convex_univ
  have hsq : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ d ↦ ‖u‖ ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
    have htri : ‖a₁ • u + a₂ • v‖ ≤ a₁ * ‖u‖ + a₂ * ‖v‖ := by
      calc ‖a₁ • u + a₂ • v‖
          _ ≤ ‖a₁ • u‖ + ‖a₂ • v‖ := norm_add_le _ _
          _ = a₁ * ‖u‖ + a₂ * ‖v‖ := by
            rw [norm_smul_of_nonneg ha₁, norm_smul_of_nonneg ha₂]
    have hle1 : ‖a₁ • u + a₂ • v‖ ^ 2 ≤ (a₁ * ‖u‖ + a₂ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a₁ * ‖u‖ ^ 2 + a₂ * ‖v‖ ^ 2 - (a₁ * ‖u‖ + a₂ * ‖v‖) ^ 2 =
        a₁ * a₂ * (‖u‖ - ‖v‖) ^ 2 := by
      calc a₁ * ‖u‖ ^ 2 + a₂ * ‖v‖ ^ 2 - (a₁ * ‖u‖ + a₂ * ‖v‖) ^ 2
          _ = (a₁ + a₂) * (a₁ * ‖u‖ ^ 2 + a₂ * ‖v‖ ^ 2) - (a₁ * ‖u‖ + a₂ * ‖v‖) ^ 2 := by
            rw [hab, one_mul]
          _ = a₁ * a₂ * (‖u‖ - ‖v‖) ^ 2 := by ring
    have hnn : 0 ≤ a₁ * a₂ * (‖u‖ - ‖v‖) ^ 2 := mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg _)
    simp only [smul_eq_mul]
    linarith
  have h2 : ConvexOn ℝ Set.univ
      (fun X : Matrix.SymmFrobenius ι ↦ (σ / 2) * ‖σ⁻¹ • y - (Q X - b)‖ ^ 2) := by
    have haff : ConvexOn ℝ Set.univ
        (fun X : Matrix.SymmFrobenius ι ↦ ‖σ⁻¹ • y - (Q X - b)‖ ^ 2) := by
      refine ⟨convex_univ, fun X₁ _ X₂ _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
      have hlin : σ⁻¹ • y - (Q (a₁ • X₁ + a₂ • X₂) - b) =
          a₁ • (σ⁻¹ • y - (Q X₁ - b)) + a₂ • (σ⁻¹ • y - (Q X₂ - b)) := by
        rw [map_add, map_smul, map_smul]
        calc σ⁻¹ • y - (a₁ • Q X₁ + a₂ • Q X₂ - b)
            _ = (a₁ + a₂) • (σ⁻¹ • y + b) - (a₁ • Q X₁ + a₂ • Q X₂) := by
              rw [hab, one_smul]; module
            _ = a₁ • (σ⁻¹ • y - (Q X₁ - b)) + a₂ • (σ⁻¹ • y - (Q X₂ - b)) := by module
      change ‖σ⁻¹ • y - (Q (a₁ • X₁ + a₂ • X₂) - b)‖ ^ 2 ≤ _
      rw [hlin]
      exact hsq.2 trivial trivial ha₁ ha₂ hab
    exact (haff.smul (div_nonneg hσ zero_le_two)).congr fun X _ ↦ rfl
  have hprop := isProper_erealIndicator_of_nonempty hne
  have hepi := Optimization.convex_epigraph_erealIndicator hconv
  have hlsc := lowerSemicontinuous_erealIndicator hclosed
  have hmor_cvx := TauCeti.convexOn_moreauEnvelope hprop hepi hlsc (τ := 1) zero_lt_one
  have h3 : ConvexOn ℝ Set.univ
      (fun X : Matrix.SymmFrobenius ι ↦
        (σ / 2) * ‖X - σ⁻¹ • W - Optimization.metricProj P (X - σ⁻¹ • W)‖ ^ 2) := by
    have htr : ConvexOn ℝ Set.univ
        (fun X : Matrix.SymmFrobenius ι ↦
          TauCeti.moreauEnvelope (Optimization.erealIndicator P) 1 (X - σ⁻¹ • W)) := by
      refine ⟨convex_univ, fun X₁ _ X₂ _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
      have hlin : (a₁ • X₁ + a₂ • X₂) - σ⁻¹ • W =
          a₁ • (X₁ - σ⁻¹ • W) + a₂ • (X₂ - σ⁻¹ • W) := by
        calc (a₁ • X₁ + a₂ • X₂) - σ⁻¹ • W
            _ = (a₁ • X₁ + a₂ • X₂) - (a₁ + a₂) • (σ⁻¹ • W) := by rw [hab, one_smul]
            _ = a₁ • (X₁ - σ⁻¹ • W) + a₂ • (X₂ - σ⁻¹ • W) := by module
      change TauCeti.moreauEnvelope (Optimization.erealIndicator P) 1
        ((a₁ • X₁ + a₂ • X₂) - σ⁻¹ • W) ≤ _
      rw [hlin]
      exact hmor_cvx.2 trivial trivial ha₁ ha₂ hab
    refine (htr.smul hσ).congr fun X _ ↦ ?_
    simp only [moreauEnvelope_erealIndicator_one hne hclosed hconv, smul_eq_mul]
    ring
  refine ((h1.add h2).add h3).congr fun X _ ↦ ?_
  simp only [almSubObj_def, Pi.add_apply]

/-- Global Lipschitz continuity of `almSubGrad C Q b P σ y W` when `0 ≤ σ` and `P` is nonempty,
closed, and convex. -/
theorem lipschitzWith_almSubGrad {ι d : Type*} [Fintype ι] [Fintype d]
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) {P : Set (Matrix.SymmFrobenius ι)} {σ : ℝ}
    (hσ : 0 ≤ σ) (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι) :
    LipschitzWith
      (Real.toNNReal σ *
        (‖((LinearMap.adjoint Q).comp Q).toContinuousLinearMap‖₊ + 1))
      (almSubGrad C Q b P σ y W) := by
  let σnn : ℝ≥0 := Real.toNNReal σ
  have hσ_coe : (σnn : ℝ) = σ := Real.coe_toNNReal σ hσ
  let T : Matrix.SymmFrobenius ι →L[ℝ] Matrix.SymmFrobenius ι :=
    ((LinearMap.adjoint Q).comp Q).toContinuousLinearMap
  have hlipQ : LipschitzWith (σnn * ‖T‖₊)
      (fun X : Matrix.SymmFrobenius ι ↦ C + σ • LinearMap.adjoint Q (Q X - b - σ⁻¹ • y)) := by
    refine LipschitzWith.of_dist_le_mul fun X₁ X₂ ↦ ?_
    have hdiff : (C + σ • LinearMap.adjoint Q (Q X₁ - b - σ⁻¹ • y)) -
        (C + σ • LinearMap.adjoint Q (Q X₂ - b - σ⁻¹ • y)) =
        σ • T (X₁ - X₂) := by
      have hsub : (Q X₁ - b - σ⁻¹ • y) - (Q X₂ - b - σ⁻¹ • y) = Q (X₁ - X₂) := by
        rw [map_sub]; abel
      calc (C + σ • LinearMap.adjoint Q (Q X₁ - b - σ⁻¹ • y)) -
              (C + σ • LinearMap.adjoint Q (Q X₂ - b - σ⁻¹ • y))
          _ = σ • LinearMap.adjoint Q (Q X₁ - b - σ⁻¹ • y) -
              σ • LinearMap.adjoint Q (Q X₂ - b - σ⁻¹ • y) := by abel
          _ = σ • LinearMap.adjoint Q ((Q X₁ - b - σ⁻¹ • y) - (Q X₂ - b - σ⁻¹ • y)) := by
            rw [← smul_sub, ← LinearMap.map_sub]
          _ = σ • T (X₁ - X₂) := by rw [hsub]; rfl
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hσ]
    simp only [NNReal.coe_mul, hσ_coe, coe_nnNorm]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm (X₁ - X₂)) hσ
  have hprop := isProper_erealIndicator_of_nonempty hne
  have hepi := Optimization.convex_epigraph_erealIndicator hconv
  have hlsc := lowerSemicontinuous_erealIndicator hclosed
  have hlipProx := TauCeti.lipschitzWith_id_sub_proximalMap hprop hepi hlsc (τ := 1) zero_lt_one
  have hlipP : LipschitzWith (σnn * 1)
      (fun X : Matrix.SymmFrobenius ι ↦
        σ • (X - σ⁻¹ • W - Optimization.metricProj P (X - σ⁻¹ • W))) := by
    refine LipschitzWith.of_dist_le_mul fun X₁ X₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hσ]
    have h1 := hlipProx.dist_le_mul (X₁ - σ⁻¹ • W) (X₂ - σ⁻¹ • W)
    rw [proximalMap_erealIndicator_one hne hclosed hconv,
      proximalMap_erealIndicator_one hne hclosed hconv, NNReal.coe_one, one_mul,
      dist_eq_norm, dist_eq_norm, show (X₁ - σ⁻¹ • W) - (X₂ - σ⁻¹ • W) = X₁ - X₂ by abel] at h1
    simp only [mul_one, hσ_coe]
    exact mul_le_mul_of_nonneg_left h1 hσ
  have hadd := hlipQ.add hlipP
  have hconst : σnn * ‖T‖₊ + σnn * 1 = σnn * (‖T‖₊ + 1) := (mul_add σnn ‖T‖₊ 1).symm
  rwa [hconst, ← almSubGrad_def] at hadd

private theorem isMinOn_iff_neg_mem_normalCone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set H} (hconv : Convex ℝ Ω) {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x g : H} (hx : x ∈ Ω) (hgrad : HasGradientAt f g x) :
    IsMinOn f Ω x ↔ -g ∈ Optimization.normalCone Ω x := by
  rw [Optimization.mem_normalCone_iff]
  simp only [hx, true_and, inner_neg_left, Right.neg_nonpos_iff]
  have hline : ∀ y : H, HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (inner ℝ g (y - x)) 0 := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (y - x) |>.const_add x
    have h2 : HasFDerivAt f (InnerProductSpace.toDual ℝ H g) (x + (0 : ℝ) • (y - x)) := by
      rw [zero_smul, add_zero]
      exact hgrad.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h2.comp_hasDerivAt 0 h1
  refine ⟨fun hmin y hy ↦ ?_, fun hvi y hy ↦ ?_⟩
  · by_contra hneg
    push Not at hneg
    have hl := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hline y)).def
      (show (0 : ℝ) < -(inner ℝ g (y - x)) / 2 by linarith)
    rw [Metric.eventually_nhds_iff] at hl
    obtain ⟨ε, hε, hball⟩ := hl
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht_le1 : t ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    have ht_dist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hb := hball ht_dist
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos ht_pos] at hb
    have hlt_f : f (x + t • (y - x)) < f x := by
      have habs := le_abs_self (f (x + t • (y - x)) - f x - t * inner ℝ g (y - x))
      nlinarith
    have hmem_t : x + t • (y - x) ∈ Ω := by
      have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
      rw [heq]
      exact hconv hx hy (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
    exact not_le.mpr hlt_f (hmin hmem_t)
  · change f x ≤ f y
    by_contra hlt
    push Not at hlt
    have hl := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hline y)).def
      (show (0 : ℝ) < (f x - f y) / 2 by linarith)
    rw [Metric.eventually_nhds_iff] at hl
    obtain ⟨ε, hε, hball⟩ := hl
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht_le1 : t ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    have ht_dist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hb := hball ht_dist
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos ht_pos] at hb
    have hcvx_ineq : f (x + t • (y - x)) ≤ (1 - t) * f x + t * f y := by
      have heq : x + t • (y - x) = (1 - t) • x + t • y := by module
      rw [heq]
      exact hf.2 trivial trivial (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
    have habs := neg_abs_le (f (x + t • (y - x)) - f x - t * inner ℝ g (y - x))
    have hv := hvi y hy
    nlinarith

/-- Karush--Kuhn--Tucker system for minimizing a smooth convex objective with gradient `G` over the
exposed face `(facialSubspace A) ∩ (ProperCone.psdCone ι)`:
`A X = 0`, `X ⪰ 0`, `S ⪰ 0`, `G - Aᵀ U - Uᵀ A = S`, and `⟪X, S⟫ = 0`. -/
def IsSubproblemKKT {m ι : Type*} [Fintype m] [Fintype ι]
    (A : Matrix m ι ℝ) (G X : Matrix.SymmFrobenius ι)
    (U : Matrix m ι ℝ) (S : Matrix.SymmFrobenius ι) : Prop :=
  X ∈ facialSubspace A ∧ X ∈ ProperCone.psdCone ι ∧ S ∈ ProperCone.psdCone ι ∧
    G.toMatrix - Aᵀ * U - Uᵀ * A = S.toMatrix ∧ inner ℝ X S = 0

/-- Definitional formula for `IsSubproblemKKT`. -/
theorem isSubproblemKKT_def {m ι : Type*} [Fintype m] [Fintype ι]
    (A : Matrix m ι ℝ) (G X : Matrix.SymmFrobenius ι)
    (U : Matrix m ι ℝ) (S : Matrix.SymmFrobenius ι) :
    IsSubproblemKKT A G X U S =
      (X ∈ facialSubspace A ∧ X ∈ ProperCone.psdCone ι ∧ S ∈ ProperCone.psdCone ι ∧
        G.toMatrix - Aᵀ * U - Uᵀ * A = S.toMatrix ∧ inner ℝ X S = 0) := by
  dsimp [IsSubproblemKKT]

/-- Unfolding equivalence for `IsSubproblemKKT`. -/
@[simp] theorem isSubproblemKKT_iff {m ι : Type*} [Fintype m] [Fintype ι]
    {A : Matrix m ι ℝ} {G X : Matrix.SymmFrobenius ι}
    {U : Matrix m ι ℝ} {S : Matrix.SymmFrobenius ι} :
    IsSubproblemKKT A G X U S ↔
      X ∈ facialSubspace A ∧ X ∈ ProperCone.psdCone ι ∧ S ∈ ProperCone.psdCone ι ∧
        G.toMatrix - Aᵀ * U - Uᵀ * A = S.toMatrix ∧ inner ℝ X S = 0 := Iff.rfl

/-- Explicit closed-form dual multiplier recovery formula
$V = (A A^\top)^{-1} A G (I - \tfrac{1}{2} A^\top (A A^\top)^{-1} A)$ for `A X = 0`. -/
noncomputable def recoveredDualU {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) (G : Matrix.SymmFrobenius ι) :
    Matrix m ι ℝ :=
  (A * Aᵀ)⁻¹ * A * G.toMatrix * (1 - (1 / 2 : ℝ) • (Aᵀ * (A * Aᵀ)⁻¹ * A))

/-- Definitional formula for `recoveredDualU`. -/
theorem recoveredDualU_def {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) (G : Matrix.SymmFrobenius ι) :
    recoveredDualU A G =
      (A * Aᵀ)⁻¹ * A * G.toMatrix * (1 - (1 / 2 : ℝ) • (Aᵀ * (A * Aᵀ)⁻¹ * A)) := by
  dsimp [recoveredDualU]

/-- Explicit reduced dual slack matrix $\widehat{S} := J G J \in \mathbb{S}^\iota$, where
$J = I - A^\top (A A^\top)^{-1} A$. -/
noncomputable def reducedDualSlack {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) (G : Matrix.SymmFrobenius ι) :
    Matrix.SymmFrobenius ι :=
  nullProjSymm A G

/-- Definitional formula for `reducedDualSlack`. -/
theorem reducedDualSlack_def {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) (G : Matrix.SymmFrobenius ι) :
    reducedDualSlack A G = nullProjSymm A G := by
  dsimp [reducedDualSlack]

/-- Underlying matrix of `reducedDualSlack A G` is
`nullProjMatrix A * G.toMatrix * nullProjMatrix A`. -/
@[simp] theorem toMatrix_reducedDualSlack {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) (G : Matrix.SymmFrobenius ι) :
    (reducedDualSlack A G).toMatrix = nullProjMatrix A * G.toMatrix * nullProjMatrix A := by
  rw [reducedDualSlack_def, toMatrix_nullProjSymm]

/-- Algebraic stationarity identity: substituting `V = recoveredDualU A G` yields
`G - Aᵀ * V - Vᵀ * A = J * G * J = (reducedDualSlack A G).toMatrix`. -/
theorem sub_transpose_mul_recoveredDualU {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) (G : Matrix.SymmFrobenius ι) :
    G.toMatrix - Aᵀ * recoveredDualU A G - (recoveredDualU A G)ᵀ * A =
      (reducedDualSlack A G).toMatrix := by
  have hPA_symm_raw : (Aᵀ * (A * Aᵀ)⁻¹ * A).IsSymm := by
    have hAA : (A * Aᵀ).IsSymm := by ext i j; simp [Matrix.mul_apply, mul_comm]
    have hinv : ((A * Aᵀ)⁻¹).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hAA.eq]
    rw [Matrix.IsSymm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hinv.eq, Matrix.mul_assoc]
  have hAtV : Aᵀ * recoveredDualU A G =
      (Aᵀ * (A * Aᵀ)⁻¹ * A) * G.toMatrix -
        (1 / 2 : ℝ) • ((Aᵀ * (A * Aᵀ)⁻¹ * A) * G.toMatrix * (Aᵀ * (A * Aᵀ)⁻¹ * A)) := by
    rw [recoveredDualU_def]
    calc Aᵀ * ((A * Aᵀ)⁻¹ * A * G.toMatrix * (1 - (1 / 2 : ℝ) • (Aᵀ * (A * Aᵀ)⁻¹ * A)))
        _ = ((Aᵀ * (A * Aᵀ)⁻¹ * A) * G.toMatrix) *
              (1 - (1 / 2 : ℝ) • (Aᵀ * (A * Aᵀ)⁻¹ * A)) := by
          simp only [Matrix.mul_assoc]
        _ = (Aᵀ * (A * Aᵀ)⁻¹ * A) * G.toMatrix -
              (1 / 2 : ℝ) • ((Aᵀ * (A * Aᵀ)⁻¹ * A) * G.toMatrix * (Aᵀ * (A * Aᵀ)⁻¹ * A)) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  have htr : (recoveredDualU A G)ᵀ * A = (Aᵀ * recoveredDualU A G)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr, hAtV, toMatrix_reducedDualSlack, nullProjMatrix_def]
  generalize Aᵀ * (A * Aᵀ)⁻¹ * A = PA at hPA_symm_raw ⊢
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
    hPA_symm_raw.eq, G.transpose_toMatrix, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Constructive KKT sufficiency: if `X ∈ facialSubspace A ∩ psdCone ι`,
`reducedDualSlack A G ∈ psdCone ι`, and `X.toMatrix * (reducedDualSlack A G).toMatrix = 0`, then
`(recoveredDualU A G, reducedDualSlack A G)` satisfies `IsSubproblemKKT A G X`. -/
theorem isSubproblemKKT_recoveredDualU {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] (A : Matrix m ι ℝ) {G X : Matrix.SymmFrobenius ι}
    (hXF : X ∈ facialSubspace A) (hXP : X ∈ ProperCone.psdCone ι)
    (hSP : reducedDualSlack A G ∈ ProperCone.psdCone ι)
    (hXS : X.toMatrix * (reducedDualSlack A G).toMatrix = 0) :
    IsSubproblemKKT A G X (recoveredDualU A G) (reducedDualSlack A G) := by
  refine ⟨hXF, hXP, hSP, sub_transpose_mul_recoveredDualU A G, ?_⟩
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, hXS, Matrix.trace_zero]

/-- Under `HasFullRowRank A`, the subproblem KKT system `(∃ U S, IsSubproblemKKT A G X U S)` is
equivalent to `X ∈ facialSubspace A ∩ psdCone ι`, `reducedDualSlack A G ∈ psdCone ι`, and
`X * reducedDualSlack A G = 0`. -/
theorem exists_isSubproblemKKT_iff_reduced {m ι : Type*} [Fintype m] [Fintype ι]
    [DecidableEq m] [DecidableEq ι] {A : Matrix m ι ℝ} (hA : HasFullRowRank A)
    {G X : Matrix.SymmFrobenius ι} :
    (∃ (U : Matrix m ι ℝ) (S : Matrix.SymmFrobenius ι), IsSubproblemKKT A G X U S) ↔
      X ∈ facialSubspace A ∧ X ∈ ProperCone.psdCone ι ∧
        reducedDualSlack A G ∈ ProperCone.psdCone ι ∧
        X.toMatrix * (reducedDualSlack A G).toMatrix = 0 := by
  refine ⟨?_, fun ⟨hXF, hXP, hSP, hXS⟩ ↦
    ⟨recoveredDualU A G, reducedDualSlack A G,
      isSubproblemKKT_recoveredDualU A hXF hXP hSP hXS⟩⟩
  rintro ⟨U, S, hXF, hXP, hSP, hstat, hcompl⟩
  have hShat_eq : reducedDualSlack A G = nullProjSymm A S := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [toMatrix_reducedDualSlack, toMatrix_nullProjSymm, ← hstat]
    simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      hA.nullProjMatrix_mul_transpose, Matrix.zero_mul]
    rw [Matrix.mul_assoc (nullProjMatrix A * Uᵀ) A (nullProjMatrix A), hA.mul_nullProjMatrix,
      Matrix.mul_zero, sub_zero, sub_zero]
  have hShat_psd : reducedDualSlack A G ∈ ProperCone.psdCone ι := by
    rw [hShat_eq]
    exact nullProjSymm_mem_psdCone A hSP
  have hXS_zero : X.toMatrix * S.toMatrix = 0 :=
    (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hXP hSP).mp hcompl
  have hXShat_zero : X.toMatrix * (reducedDualSlack A G).toMatrix = 0 := by
    rw [hShat_eq, toMatrix_nullProjSymm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      toMatrix_mul_nullProjMatrix_of_mem_facialSubspace hXF, hXS_zero, Matrix.zero_mul]
  exact ⟨hXF, hXP, hShat_psd, hXShat_zero⟩

/-- Normal-cone characterization of the reduced KKT conditions on `(facialSubspace A) ∩ (psdCone ι)`
under `HasFullRowRank A`. -/
theorem neg_mem_normalCone_facial_inter_psdCone_iff_reduced {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A)
    {G X : Matrix.SymmFrobenius ι} (hXF : X ∈ facialSubspace A) (hXP : X ∈ ProperCone.psdCone ι) :
    -G ∈ Optimization.normalCone
        ((facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
          (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))) X ↔
      reducedDualSlack A G ∈ ProperCone.psdCone ι ∧
        X.toMatrix * (reducedDualSlack A G).toMatrix = 0 := by
  rw [Optimization.mem_normalCone_iff]
  simp only [Set.mem_inter_iff, SetLike.mem_coe, hXF, hXP, and_self, true_and, inner_neg_left,
    Right.neg_nonpos_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hSP, hXS⟩ Y ⟨hYF, hYP⟩ ↦ ?_⟩
  · have hSP : reducedDualSlack A G ∈ ProperCone.psdCone ι := by
      rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
      intro W hW
      have hJW_F : nullProjSymm A W ∈ facialSubspace A := nullProjSymm_mem_facialSubspace hA W
      have hJW_P : nullProjSymm A W ∈ ProperCone.psdCone ι := nullProjSymm_mem_psdCone A hW
      have hle := h (X + nullProjSymm A W)
        ⟨(facialSubspace A).add_mem hXF hJW_F, (ProperCone.psdCone ι).add_mem hXP hJW_P⟩
      rw [add_sub_cancel_left, ← inner_nullProjSymm_left, ← reducedDualSlack_def] at hle
      exact hle
    have hGX0 : inner ℝ G X = 0 := by
      have h0 := h 0 ⟨(facialSubspace A).zero_mem, (ProperCone.psdCone ι).zero_mem⟩
      have h2 := h (X + X) ⟨(facialSubspace A).add_mem hXF hXF,
        (ProperCone.psdCone ι).add_mem hXP hXP⟩
      rw [zero_sub, inner_neg_right] at h0
      rw [add_sub_cancel_right] at h2
      linarith
    have hSX0 : inner ℝ X (reducedDualSlack A G) = 0 := by
      rw [real_inner_comm, reducedDualSlack_def, inner_nullProjSymm_left,
        nullProjSymm_eq_self_of_mem_facialSubspace hXF, hGX0]
    exact ⟨hSP, (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hXP hSP).mp hSX0⟩
  · have hdiff : Y - X ∈ facialSubspace A := (facialSubspace A).sub_mem hYF hXF
    have heq : inner ℝ G (Y - X) = inner ℝ (reducedDualSlack A G) (Y - X) := by
      have h0 := inner_sub_nullProjSymm_eq_zero A G hdiff
      rw [inner_sub_left, sub_eq_zero] at h0
      exact h0
    rw [heq, inner_sub_right]
    have hSX : inner ℝ (reducedDualSlack A G) X = 0 := by
      rw [real_inner_comm]
      exact (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hXP hSP).mpr hXS
    rw [hSX, sub_zero]
    exact ProperCone.inner_nonneg_of_mem_psdCone hSP hYP

/-- Four-way optimality equivalence for `almSubObj` on `(facialSubspace A) ∩ (ProperCone.psdCone ι)`
under `HasFullRowRank A`, `0 < σ`, and nonempty closed convex `P`: global optimality, normal-cone
stationarity, subproblem KKT solvability, and the reduced conditions `reducedDualSlack A G ⪰ 0`,
`X * reducedDualSlack A G = 0`. -/
theorem almSubObj_minimizer_tfae {m ι d : Type*}
    [Fintype m] [Fintype ι] [Fintype d] [DecidableEq m] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A)
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) {P : Set (Matrix.SymmFrobenius ι)} {σ : ℝ} (hσ : 0 < σ)
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    {X : Matrix.SymmFrobenius ι} (hXF : X ∈ facialSubspace A) (hXP : X ∈ ProperCone.psdCone ι) :
    let Ω := (facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
      (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))
    let G := almSubGrad C Q b P σ y W X
    List.TFAE
      [ IsMinOn (almSubObj C Q b P σ y W) Ω X,
        -G ∈ Optimization.normalCone Ω X,
        ∃ (U : Matrix m ι ℝ) (S : Matrix.SymmFrobenius ι), IsSubproblemKKT A G X U S,
        reducedDualSlack A G ∈ ProperCone.psdCone ι ∧
          X.toMatrix * (reducedDualSlack A G).toMatrix = 0 ] := by
  have hcvxΩ : Convex ℝ
      ((facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
        (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))) :=
    (facialSubspace A).convex.inter (ProperCone.psdCone ι).convex
  tfae_have 1 ↔ 2 :=
    isMinOn_iff_neg_mem_normalCone hcvxΩ
      (convexOn_almSubObj C Q b hσ.le hne hclosed hconv y W)
      ⟨hXF, hXP⟩ (hasGradientAt_almSubObj C Q b hne hclosed hconv y W X)
  tfae_have 2 ↔ 4 := neg_mem_normalCone_facial_inter_psdCone_iff_reduced hA hXF hXP
  tfae_have 3 ↔ 4 := by
    rw [exists_isSubproblemKKT_iff_reduced hA]
    simp only [hXF, hXP, true_and]
  tfae_finish

/-- Dual variable recovery characterization: under `HasFullRowRank A`, `0 < σ`, and nonempty closed
convex `P`, a feasible matrix `X ∈ (facialSubspace A) ∩ (ProperCone.psdCone ι)` minimizes
`almSubObj C Q b P σ y W` if and only if `reducedDualSlack A (almSubGrad C Q b P σ y W X) ⪰ 0` and
`X * reducedDualSlack A (almSubGrad C Q b P σ y W X) = 0`. -/
theorem thm_recovery {m ι d : Type*}
    [Fintype m] [Fintype ι] [Fintype d] [DecidableEq m] [DecidableEq ι]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A)
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) {P : Set (Matrix.SymmFrobenius ι)} {σ : ℝ} (hσ : 0 < σ)
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    {X : Matrix.SymmFrobenius ι}
    (hX : X ∈ (facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
      (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))) :
    IsMinOn (almSubObj C Q b P σ y W)
        ((facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
          (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))) X ↔
      reducedDualSlack A (almSubGrad C Q b P σ y W X) ∈ ProperCone.psdCone ι ∧
        X.toMatrix * (reducedDualSlack A (almSubGrad C Q b P σ y W X)).toMatrix = 0 :=
  (almSubObj_minimizer_tfae hA C Q b hσ hne hclosed hconv y W hX.1 hX.2).out 1 4

/-- Failure of strict complementarity for the recovered reduced slack: when `[Nonempty m]` and
`HasFullRowRank A`, `X + reducedDualSlack A G` is never positive definite for any
`X ∈ facialSubspace A` and any `G`. -/
theorem not_posDef_add_reducedDualSlack {m ι : Type*}
    [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι] [Nonempty m]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A)
    {X : Matrix.SymmFrobenius ι} (hX : X ∈ facialSubspace A) (G : Matrix.SymmFrobenius ι) :
    ¬ (X + reducedDualSlack A G).toMatrix.PosDef := by
  intro hpos
  obtain ⟨i₀⟩ := ‹Nonempty m›
  let e : m → ℝ := fun _ ↦ 1
  have he_ne : e ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 i₀)
  let v : ι → ℝ := Aᵀ *ᵥ e
  have hv_ne : v ≠ 0 := fun h0 ↦
    he_ne (hA.injective_transpose_mulVecLin
      (by rw [Matrix.mulVecLin_apply, show Aᵀ *ᵥ e = v from rfl, h0, map_zero]))
  have hXv : X.toMatrix *ᵥ v = 0 := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, mul_transpose_eq_zero_of_mem_facialSubspace hX, Matrix.zero_mulVec]
  have hSv : (reducedDualSlack A G).toMatrix *ᵥ v = 0 := by
    dsimp [v]
    rw [toMatrix_reducedDualSlack, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      hA.nullProjMatrix_mul_transpose, Matrix.mul_zero, Matrix.zero_mulVec]
  have hsum_v : (X + reducedDualSlack A G).toMatrix *ᵥ v = 0 := by
    rw [map_add, Matrix.add_mulVec, hXv, hSv, add_zero]
  have hgt := hpos.dotProduct_mulVec_pos hv_ne
  rw [hsum_v, dotProduct_zero] at hgt
  exact lt_irrefl 0 hgt

/-- Existence of a KKT pair violating strict complementarity: when `[Nonempty m]` and
`HasFullRowRank A`, every minimizer `X` of `almSubObj` over
`(facialSubspace A) ∩ (ProperCone.psdCone ι)` admits a KKT pair `(U, S)` for which strict
complementarity `X + S ≻ 0` fails. -/
theorem exists_isSubproblemKKT_not_strictComplementarity {m ι d : Type*}
    [Fintype m] [Fintype ι] [Fintype d] [Nonempty m]
    {A : Matrix m ι ℝ} (hA : HasFullRowRank A)
    (C : Matrix.SymmFrobenius ι) (Q : Matrix.SymmFrobenius ι →ₗ[ℝ] EuclideanSpace ℝ d)
    (b : EuclideanSpace ℝ d) {P : Set (Matrix.SymmFrobenius ι)} {σ : ℝ} (hσ : 0 < σ)
    (hne : P.Nonempty) (hclosed : IsClosed P) (hconv : Convex ℝ P)
    (y : EuclideanSpace ℝ d) (W : Matrix.SymmFrobenius ι)
    {X : Matrix.SymmFrobenius ι}
    (hX : X ∈ (facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
      (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)))
    (hmin : IsMinOn (almSubObj C Q b P σ y W)
      ((facialSubspace A : Set (Matrix.SymmFrobenius ι)) ∩
        (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι))) X) :
    ∃ (U : Matrix m ι ℝ) (S : Matrix.SymmFrobenius ι),
      IsSubproblemKKT A (almSubGrad C Q b P σ y W X) X U S ∧ ¬ (X + S).toMatrix.PosDef := by
  classical
  obtain ⟨hSP, hXS⟩ := (thm_recovery hA C Q b hσ hne hclosed hconv y W hX).mp hmin
  exact ⟨recoveredDualU A (almSubGrad C Q b P σ y W X),
    reducedDualSlack A (almSubGrad C Q b P σ y W X),
    isSubproblemKKT_recoveredDualU A hX.1 hX.2 hSP hXS,
    not_posDef_add_reducedDualSlack hA hX.1 _⟩

/-! ### 4. Efficient Blockwise Projection and Projection Decomposition -/

/-- Entrywise closed-form formula for the Euclidean projection onto `nonnegSymmCone ι`:
`(metricProj (nonnegSymmCone ι) X).toMatrix i j = max (X.toMatrix i j) 0`. -/
@[simp] theorem toMatrix_metricProj_nonnegSymmCone_apply {ι : Type*} [Fintype ι]
    (X : Matrix.SymmFrobenius ι) (i j : ι) :
    (Optimization.metricProj (nonnegSymmCone ι : Set (Matrix.SymmFrobenius ι)) X).toMatrix i j =
      max (X.toMatrix i j) 0 := by
  let P : Matrix.SymmFrobenius ι :=
    Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun r s ↦ max (X.toMatrix r s) 0)
      (by ext r s; simp [X.toMatrix_apply_comm s r])
  have hP_apply : ∀ r s : ι, P.toMatrix r s = max (X.toMatrix r s) 0 := fun _ _ ↦ rfl
  have hP_eq : P = Optimization.metricProj (nonnegSymmCone ι : Set (Matrix.SymmFrobenius ι)) X := by
    rw [Optimization.eq_metricProj_iff (nonnegSymmCone ι).nonempty (nonnegSymmCone ι).isClosed
      (nonnegSymmCone ι).convex]
    refine ⟨mem_nonnegSymmCone_iff.mpr fun r s ↦ ?_, fun Y hY ↦ ?_⟩
    · rw [hP_apply r s]
      exact le_max_right _ _
    · rw [Matrix.SymmFrobenius.inner_eq_sum]
      refine Finset.sum_nonpos fun r _ ↦ Finset.sum_nonpos fun s _ ↦ ?_
      change (X.toMatrix r s - P.toMatrix r s) * (Y.toMatrix r s - P.toMatrix r s) ≤ 0
      rw [hP_apply r s]
      have hYrs : 0 ≤ Y.toMatrix r s := mem_nonnegSymmCone_iff.mp hY r s
      by_cases hXrs : 0 ≤ X.toMatrix r s
      · rw [max_eq_left hXrs, sub_self, zero_mul]
      · have hle : X.toMatrix r s ≤ 0 := le_of_not_ge hXrs
        rw [max_eq_right hle, sub_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hle hYrs
  rw [← hP_eq, hP_apply i j]

/-- Exponent-sum block $B_\gamma = \{(\alpha, \beta) \in \mathcal{A} \times \mathcal{A} \mid
\alpha + \beta = \gamma\}$ partitioning `𝒜 × 𝒜`. -/
noncomputable def expSumBlock {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (γ : Fin (n + 1) →₀ ℕ) :
    Finset (𝒜 × 𝒜) :=
  Finset.univ.filter (fun p : 𝒜 × 𝒜 ↦ p.1.1.1 + p.2.1.1 = γ)

/-- Definitional formula for `expSumBlock`. -/
theorem expSumBlock_def {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (γ : Fin (n + 1) →₀ ℕ) :
    expSumBlock 𝒜 γ = Finset.univ.filter (fun p : 𝒜 × 𝒜 ↦ p.1.1.1 + p.2.1.1 = γ) := by
  dsimp [expSumBlock]

/-- Membership in `expSumBlock 𝒜 γ`. -/
@[simp] theorem mem_expSumBlock_iff {n τ : ℕ} {𝒜 : Finset (HomogExp n τ)}
    {γ : Fin (n + 1) →₀ ℕ} {p : 𝒜 × 𝒜} :
    p ∈ expSumBlock 𝒜 γ ↔ p.1.1.1 + p.2.1.1 = γ := by
  simp [expSumBlock]

/-- The leading exponent-sum block `expSumBlock 𝒜 ((leadExp n τ).1 + (leadExp n τ).1)` is the
singleton `{(⟨leadExp n τ, he⟩, ⟨leadExp n τ, he⟩)}`. -/
theorem expSumBlock_two_leadExp {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜) :
    expSumBlock 𝒜 ((leadExp n τ).1 + (leadExp n τ).1) =
      {(⟨leadExp n τ, he⟩, ⟨leadExp n τ, he⟩)} := by
  ext ⟨α, β⟩
  rw [mem_expSumBlock_iff, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  obtain ⟨hα, hβ⟩ := eq_leadExp_of_add_eq_two_smul h
  exact ⟨Subtype.ext hα, Subtype.ext hβ⟩

/-- Closed-form block-averaging map onto `normConsistencySet 𝒜 he`, setting entry
`(⟨leadExp n τ, he⟩, ⟨leadExp n τ, he⟩)` to `1` and averaging over `expSumBlock 𝒜 (α + β)` on all
other blocks. -/
noncomputable def normConsistencyProj {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (he : leadExp n τ ∈ 𝒜) (X : Matrix.SymmFrobenius 𝒜) : Matrix.SymmFrobenius 𝒜 :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun α β : 𝒜 ↦
      if (α, β) = (⟨leadExp n τ, he⟩, ⟨leadExp n τ, he⟩) then (1 : ℝ)
      else ((expSumBlock 𝒜 (α.1.1 + β.1.1)).card : ℝ)⁻¹ *
        ∑ p ∈ expSumBlock 𝒜 (α.1.1 + β.1.1), X.toMatrix p.1 p.2)
    (by
      ext α β
      simp only [Matrix.transpose_apply, Matrix.of_apply, add_comm β.1.1 α.1.1]
      by_cases h : (β, α) = (⟨leadExp n τ, he⟩, ⟨leadExp n τ, he⟩)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp
      · have h' : (α, β) ≠ (⟨leadExp n τ, he⟩, ⟨leadExp n τ, he⟩) := by
          rintro h2
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact h rfl
        simp [h, h'])

/-- Definitional formula for `normConsistencyProj`. -/
theorem normConsistencyProj_def {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (he : leadExp n τ ∈ 𝒜) (X : Matrix.SymmFrobenius 𝒜) :
    (normConsistencyProj 𝒜 he X).toMatrix =
      Matrix.of fun α β : 𝒜 ↦
        if (α, β) = (⟨leadExp n τ, he⟩, ⟨leadExp n τ, he⟩) then (1 : ℝ)
        else ((expSumBlock 𝒜 (α.1.1 + β.1.1)).card : ℝ)⁻¹ *
          ∑ p ∈ expSumBlock 𝒜 (α.1.1 + β.1.1), X.toMatrix p.1 p.2 := by
  dsimp [normConsistencyProj]
  exact Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

/-- Entry `(α, β)` of `normConsistencyProj 𝒜 he X`. -/
@[simp] theorem toMatrix_normConsistencyProj_apply {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (he : leadExp n τ ∈ 𝒜) (X : Matrix.SymmFrobenius 𝒜) (α β : 𝒜) :
    (normConsistencyProj 𝒜 he X).toMatrix α β =
      if (α, β) = (⟨leadExp n τ, he⟩, ⟨leadExp n τ, he⟩) then (1 : ℝ)
      else ((expSumBlock 𝒜 (α.1.1 + β.1.1)).card : ℝ)⁻¹ *
        ∑ p ∈ expSumBlock 𝒜 (α.1.1 + β.1.1), X.toMatrix p.1 p.2 := by
  rw [normConsistencyProj_def, Matrix.of_apply]

private theorem pair_eq_leadExp_iff_sum_eq {n τ : ℕ} {𝒜 : Finset (HomogExp n τ)}
    (he : leadExp n τ ∈ 𝒜) (α β : 𝒜) :
    (α, β) = (⟨leadExp n τ, he⟩, ⟨leadExp n τ, he⟩) ↔
      α.1.1 + β.1.1 = (leadExp n τ).1 + (leadExp n τ).1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  · obtain ⟨hα, hβ⟩ := eq_leadExp_of_add_eq_two_smul h
    exact Prod.ext (Subtype.ext hα) (Subtype.ext hβ)

/-- `normConsistencyProj 𝒜 he X` belongs to `normConsistencySet 𝒜 he`. -/
theorem normConsistencyProj_mem_normConsistencySet {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (he : leadExp n τ ∈ 𝒜) (X : Matrix.SymmFrobenius 𝒜) :
    normConsistencyProj 𝒜 he X ∈ normConsistencySet 𝒜 he := by
  rw [mem_normConsistencySet_iff]
  refine ⟨mem_consistencySubspace_iff.mpr fun α β γ δ hsum ↦ ?_, ?_⟩
  · simp only [toMatrix_normConsistencyProj_apply, pair_eq_leadExp_iff_sum_eq he, hsum]
  · simp [inner_normMatrix_eq_apply]

private theorem nonempty_closed_convex_normConsistencySet {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (he : leadExp n τ ∈ 𝒜) :
    (normConsistencySet 𝒜 he).Nonempty ∧
      IsClosed (normConsistencySet 𝒜 he) ∧
      Convex ℝ (normConsistencySet 𝒜 he) := by
  refine ⟨⟨normConsistencyProj 𝒜 he 0, normConsistencyProj_mem_normConsistencySet 𝒜 he 0⟩, ?_, ?_⟩
  · rw [normConsistencySet_def]
    exact (Submodule.isClosed_of_finiteDimensional (consistencySubspace 𝒜)).inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  · rw [normConsistencySet_def]
    refine (consistencySubspace 𝒜).convex.inter fun X hX Y hY a b _ _ hab ↦ ?_
    change inner ℝ (normMatrix 𝒜 he) X = 1 at hX
    change inner ℝ (normMatrix 𝒜 he) Y = 1 at hY
    change inner ℝ (normMatrix 𝒜 he) (a • X + b • Y) = 1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hX, hY, mul_one, mul_one,
      hab]

private theorem sum_pairs_eq_sum_expSumBlock {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (F : 𝒜 → 𝒜 → ℝ) :
    (∑ α : 𝒜, ∑ β : 𝒜, F α β) =
      ∑ γ ∈ (Finset.univ : Finset (𝒜 × 𝒜)).image (fun p ↦ p.1.1.1 + p.2.1.1),
        ∑ p ∈ expSumBlock 𝒜 γ, F p.1 p.2 := by
  rw [← Fintype.sum_prod_type' F]
  symm
  exact Finset.sum_fiberwise_of_maps_to (fun p _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ p)) _

/-- Euclidean metric projection onto `normConsistencySet 𝒜 he` equals `normConsistencyProj 𝒜 he`. -/
theorem metricProj_normConsistencySet_eq {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (he : leadExp n τ ∈ 𝒜) (X : Matrix.SymmFrobenius 𝒜) :
    Optimization.metricProj (normConsistencySet 𝒜 he) X = normConsistencyProj 𝒜 he X := by
  obtain ⟨hne, hcl, hcv⟩ := nonempty_closed_convex_normConsistencySet 𝒜 he
  symm
  rw [Optimization.eq_metricProj_iff hne hcl hcv]
  refine ⟨normConsistencyProj_mem_normConsistencySet 𝒜 he X, fun Y hY ↦ ?_⟩
  obtain ⟨hY_cons, hY_norm⟩ := mem_normConsistencySet_iff.mp hY
  rw [inner_normMatrix_eq_apply] at hY_norm
  rw [Matrix.SymmFrobenius.inner_eq_sum, sum_pairs_eq_sum_expSumBlock 𝒜]
  refine Finset.sum_nonpos fun γ hγ ↦ ?_
  by_cases hγ0 : γ = (leadExp n τ).1 + (leadExp n τ).1
  · rw [hγ0, expSumBlock_two_leadExp 𝒜 he, Finset.sum_singleton]
    simp [hY_norm]
  · obtain ⟨p₀, _, hp₀⟩ := Finset.mem_image.mp hγ
    have hp₀_mem : p₀ ∈ expSumBlock 𝒜 γ := mem_expSumBlock_iff.mpr hp₀
    have hcard_ne : ((expSumBlock 𝒜 γ).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨p₀, hp₀_mem⟩)
    let μ : ℝ := ((expSumBlock 𝒜 γ).card : ℝ)⁻¹ * ∑ q ∈ expSumBlock 𝒜 γ, X.toMatrix q.1 q.2
    let yγ : ℝ := Y.toMatrix p₀.1 p₀.2
    have hterm : ∀ p ∈ expSumBlock 𝒜 γ,
        ((X - normConsistencyProj 𝒜 he X).toMatrix p.1 p.2 *
          (Y - normConsistencyProj 𝒜 he X).toMatrix p.1 p.2) =
          (X.toMatrix p.1 p.2 - μ) * (yγ - μ) := by
      intro p hp
      have hp_sum : p.1.1.1 + p.2.1.1 = γ := mem_expSumBlock_iff.mp hp
      have hp_ne : (p.1, p.2) ≠ (⟨leadExp n τ, he⟩, ⟨leadExp n τ, he⟩) := fun h ↦
        hγ0 (hp_sum.symm.trans ((pair_eq_leadExp_iff_sum_eq he p.1 p.2).mp h))
      have hYp : Y.toMatrix p.1 p.2 = yγ :=
        mem_consistencySubspace_iff.mp hY_cons p.1 p.2 p₀.1 p₀.2 (hp_sum.trans hp₀.symm)
      simp only [map_sub, Matrix.sub_apply, toMatrix_normConsistencyProj_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hp_ne h)), hp_sum, hYp, μ]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    have hzero : (∑ x ∈ expSumBlock 𝒜 γ, X.toMatrix x.1 x.2) - (expSumBlock 𝒜 γ).card * μ = 0 := by
      dsimp [μ]
      rw [mul_inv_cancel_left₀ hcard_ne, sub_self]
    rw [hzero, zero_mul]

/-- Sequential projection decomposition: the Euclidean metric projection onto the polyhedral
consistency intersection `normConsistencySet 𝒜 he ∩ nonnegSymmCone 𝒜` factors sequentially as
`metricProj (nonnegSymmCone 𝒜) ∘ metricProj (normConsistencySet 𝒜 he)`. -/
theorem lemma_proj_decomp {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜) :
    Optimization.metricProj
        (normConsistencySet 𝒜 he ∩ (nonnegSymmCone 𝒜 : Set (Matrix.SymmFrobenius 𝒜))) =
      Optimization.metricProj (nonnegSymmCone 𝒜 : Set (Matrix.SymmFrobenius 𝒜)) ∘
        Optimization.metricProj (normConsistencySet 𝒜 he) := by
  ext X α₀ β₀
  obtain ⟨_, hcl_L, hcv_L⟩ := nonempty_closed_convex_normConsistencySet 𝒜 he
  let Pset := normConsistencySet 𝒜 he ∩ (nonnegSymmCone 𝒜 : Set (Matrix.SymmFrobenius 𝒜))
  let P₁ := normConsistencyProj 𝒜 he X
  let P₂ := Optimization.metricProj (nonnegSymmCone 𝒜 : Set (Matrix.SymmFrobenius 𝒜)) P₁
  have hP₂_mem : P₂ ∈ Pset := by
    refine ⟨mem_normConsistencySet_iff.mpr ⟨?_, ?_⟩,
      Optimization.metricProj_mem (nonnegSymmCone 𝒜).nonempty (nonnegSymmCone 𝒜).isClosed
        (nonnegSymmCone 𝒜).convex P₁⟩
    · refine mem_consistencySubspace_iff.mpr fun α β γ δ hsum ↦ ?_
      have hP₁_cons := (mem_normConsistencySet_iff.mp
        (normConsistencyProj_mem_normConsistencySet 𝒜 he X)).1
      rw [toMatrix_metricProj_nonnegSymmCone_apply, toMatrix_metricProj_nonnegSymmCone_apply,
        mem_consistencySubspace_iff.mp hP₁_cons α β γ δ hsum]
    · simp [P₂, P₁, inner_normMatrix_eq_apply]
  have hne : Pset.Nonempty := ⟨P₂, hP₂_mem⟩
  have hcl : IsClosed Pset := hcl_L.inter (nonnegSymmCone 𝒜).isClosed
  have hcv : Convex ℝ Pset := hcv_L.inter (nonnegSymmCone 𝒜).convex
  have hP₂_eq : P₂ = Optimization.metricProj Pset X := by
    rw [Optimization.eq_metricProj_iff hne hcl hcv]
    refine ⟨hP₂_mem, fun Y ⟨hYL, hYN⟩ ↦ ?_⟩
    obtain ⟨hY_cons, hY_norm⟩ := mem_normConsistencySet_iff.mp hYL
    rw [inner_normMatrix_eq_apply] at hY_norm
    rw [Matrix.SymmFrobenius.inner_eq_sum, sum_pairs_eq_sum_expSumBlock 𝒜]
    refine Finset.sum_nonpos fun γ hγ ↦ ?_
    by_cases hγ0 : γ = (leadExp n τ).1 + (leadExp n τ).1
    · rw [hγ0, expSumBlock_two_leadExp 𝒜 he, Finset.sum_singleton]
      simp [P₂, P₁, hY_norm]
    · obtain ⟨p₀, _, hp₀⟩ := Finset.mem_image.mp hγ
      have hp₀_mem : p₀ ∈ expSumBlock 𝒜 γ := mem_expSumBlock_iff.mpr hp₀
      have hcard_ne : ((expSumBlock 𝒜 γ).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨p₀, hp₀_mem⟩)
      let μ : ℝ := ((expSumBlock 𝒜 γ).card : ℝ)⁻¹ * ∑ q ∈ expSumBlock 𝒜 γ, X.toMatrix q.1 q.2
      let m : ℝ := max μ 0
      let yγ : ℝ := Y.toMatrix p₀.1 p₀.2
      have hyγ_nn : 0 ≤ yγ := mem_nonnegSymmCone_iff.mp hYN p₀.1 p₀.2
      have hterm : ∀ p ∈ expSumBlock 𝒜 γ,
          ((X - P₂).toMatrix p.1 p.2 * (Y - P₂).toMatrix p.1 p.2) =
            (X.toMatrix p.1 p.2 - m) * (yγ - m) := by
        intro p hp
        have hp_sum : p.1.1.1 + p.2.1.1 = γ := mem_expSumBlock_iff.mp hp
        have hp_ne : (p.1, p.2) ≠ (⟨leadExp n τ, he⟩, ⟨leadExp n τ, he⟩) := fun h ↦
          hγ0 (hp_sum.symm.trans ((pair_eq_leadExp_iff_sum_eq he p.1 p.2).mp h))
        have hYp : Y.toMatrix p.1 p.2 = yγ :=
          mem_consistencySubspace_iff.mp hY_cons p.1 p.2 p₀.1 p₀.2 (hp_sum.trans hp₀.symm)
        have hP₂p : P₂.toMatrix p.1 p.2 = m := by
          dsimp [P₂, P₁, m, μ]
          rw [toMatrix_metricProj_nonnegSymmCone_apply, toMatrix_normConsistencyProj_apply,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hp_ne h)), hp_sum]
        simp only [map_sub, Matrix.sub_apply, hP₂p, hYp]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul]
      have hsum_X : ∑ x ∈ expSumBlock 𝒜 γ, X.toMatrix x.1 x.2 = (expSumBlock 𝒜 γ).card * μ := by
        dsimp [μ]
        rw [mul_inv_cancel_left₀ hcard_ne]
      rw [hsum_X, ← mul_sub, mul_assoc]
      refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
      by_cases hμ : 0 ≤ μ
      · dsimp [m]
        rw [max_eq_left hμ, sub_self, zero_mul]
      · have hle : μ ≤ 0 := le_of_not_ge hμ
        dsimp [m]
        rw [max_eq_right hle, sub_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hle hyγ_nn
  simp only [Function.comp_apply, metricProj_normConsistencySet_eq 𝒜 he X]
  rw [← hP₂_eq]

end Papers.arxiv_2512_06359
