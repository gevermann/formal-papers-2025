module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicol\'as A. Barnafi, Massimiliano Lupo
   Pasini, "Two-Level Sketching Alternating Anderson acceleration for Complex Physics
   Applications", arXiv:2505.08587 (v2), https://arxiv.org/abs/2505.08587. Original paper
   copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Two-Level Sketching Operators, Circulant History Buffers, and Top-`ℓ` Residual Subselection

This module formalizes the algebraic, operator-theoretic, and probabilistic sketching foundations
of two-level sketched Alternating Anderson–Picard (`AAP`) acceleration from Sections 3, 4.1, and
4.2 of Barnafi and Lupo Pasini, *Two-Level Sketching Alternating Anderson Acceleration for Complex
Physics Applications* (`main.tex`):

1. **Two-level restriction operators and induced ambient projections** (`twoLevelRestriction`,
   `restrictionProj`): composition `M₂ * M₁`, ambient orthogonal projectors `P = Mᵀ * M` under
   row-orthonormality `Mᵀ.IsUnitaryCols`, Pythagorean norm splitting, the exact complement
   projection operator norm `‖1 - P‖ = 1` (for `P ≠ 1`, else `0`), and exact Moore–Penrose
   pseudoinverse and least-squares equivalence between the compressed `ℓ × m` system `(M * F, M f)`
   and the ambient projected `n × m` system `(P * F, P f)`.
2. **Coordinate mask specialization** (`coordRestriction`): realization of index-extracting masks
   via `(Matrix.colSelectMatrix n ι)ᵀ`, unitary transpose columns, induced diagonal coordinate
   projector `Matrix.rowBlockProj`, row submatrix extraction `Matrix.rowSubmatrix`, and functorial
   two-level embedding composition `ι₂.trans ι₁`.
3. **Circulant column-buffer permutation invariance** (`cyclicShiftEquiv`): Moore–Penrose
   pseudoinverse equivariance under arbitrary column equivalences `σ` and modular cyclic shifts
   `(j + (k + 1)) mod m` on `Fin m`, establishing that in-place circulant updates of `G` and `F_Π`
   produce the exact same Anderson mixing correction as shifting history columns.
4. **Deterministic top-`ℓ` residual subselection vs uniform random `ℓ`-mask**
   (`IsTopEntriesSubset`, `topEntriesSubset`): existence of top-`ℓ` magnitude subsets, global
   Euclidean residual optimality among all masks of size `≤ ℓ`, sharp worst-case truncation bound
   `((|n| - |s|) / |n|) ‖f‖²`, exact expected squared complement error `((n - ℓ) / n) ‖f‖²` under
   `Matrix.uniformSubsetSketchPMF`, universal dominance of deterministic top-`ℓ` subselection over
   expected uniform random `ℓ`-sampling, and concrete `EuclideanSpace ℝ (Fin 2)` witnesses.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2505_08587`:
- `twoLevelRestriction`, `twoLevelRestriction_mul`,
  `twoLevelRestriction_toEuclideanLin_apply`,
  `isUnitaryCols_twoLevelRestriction_transpose`.
- `restrictionProj`, `transpose_restrictionProj`,
  `isSymm_restrictionProj`, `restrictionProj_mul_self`,
  `sub_restrictionProj_mul_self`,
  `norm_restrictionProj_toEuclideanLin`,
  `norm_sq_eq_add_norm_sub_restrictionProj_sq`,
  `norm_one_sub_restrictionProj_toEuclideanLin_le`,
  `norm_one_sub_restrictionProj_toContinuousLinearMap`,
  `norm_one_sub_restrictionProj_eq_one_of_ne_one`.
- `pinv_restrictionProj_mul`,
  `pinv_mul_eq_pinv_restrictionProj_mul_transpose`,
  `pinv_restriction_toEuclideanLin_eq`,
  `norm_restrictionProj_mul_sub_eq`,
  `isLeastSquaresSol_restriction_iff`.
- `coordRestriction`,
  `isUnitaryCols_coordRestriction_transpose`,
  `restrictionProj_coordRestriction`, `coordRestriction_mul`,
  `twoLevelRestriction_coordRestriction`.
- `pinv_submatrix_id_equiv`, `pinv_submatrix_id_symm`,
  `pinv_reindex_refl`, `submatrix_id_mul_pinv_submatrix_id`,
  `submatrix_id_toEuclideanLin_pinv_eq`, `cyclicShiftEquiv`,
  `circulant_buffer_toEuclideanLin_pinv_eq`,
  `twoLevel_circulant_buffer_toEuclideanLin_pinv_eq`.
- `IsTopEntriesSubset`, `exists_card_eq_and_isTopEntriesSubset`,
  `topEntriesSubset`, `one_sub_rowBlockProj`,
  `norm_one_sub_rowBlockProj_toEuclideanLin_sq`,
  `norm_one_sub_rowBlockProj_le_of_isTopEntriesSubset`,
  `norm_one_sub_rowBlockProj_le_of_card_eq`,
  `norm_one_sub_rowBlockProj_sq_le_of_isTopEntriesSubset`,
  `expected_norm_sub_proj_sq_uniformSubsetSketchPMF`,
  `norm_one_sub_rowBlockProj_sq_le_expected_uniformSubsetSketchPMF`,
  `exists_isTopEntriesSubset_fin_two`,
  `exists_not_isTopEntriesSubset_fin_two`,
  `exists_topEntriesSubset_strict_lt_uniformSubsetSketchPMF_fin_two`,
  `norm_one_sub_restrictionProj_coordRestriction_fin_two`.

## Source correspondence

Anchored to `main.tex`:
- Section 3 (`\label{section:aar sketching}`, `\label{alg:new aar}`, lines 158–228):
  two-level restriction `Π = Π₂ ∘ Π₁` (`twoLevelRestriction`), reduced least-squares solve
  `α = [Π₂ F_Π]⁺ Π₂ f_Π` (`pinv_restriction_toEuclideanLin_eq`,
  `isLeastSquaresSol_restriction_iff`), coordinate masking (`coordRestriction`,
  `twoLevelRestriction_coordRestriction`), and circulant column updates at `(k + 1) mod m`
  (`cyclicShiftEquiv`, `submatrix_id_toEuclideanLin_pinv_eq`,
  `circulant_buffer_toEuclideanLin_pinv_eq`, `twoLevel_circulant_buffer_toEuclideanLin_pinv_eq`).
- Section 4 (`\label{section:sketching analysis}`, lines 237 & 297–305):
  induced ambient projection `P = Πᵀ Π` (`restrictionProj`), unit complement operator norm
  `‖I - P_j‖ = 1` for `P_j ≠ I` (`norm_one_sub_restrictionProj_toContinuousLinearMap`,
  `norm_one_sub_restrictionProj_eq_one_of_ne_one`), and right-hand perturbation `δf = (I - P) f`.
- Subsection 4.2 (`\label{sec:sketching-benchmarks}`, lines 326–332 & 375–425):
  deterministic largest-magnitude residual subselection (`IsTopEntriesSubset`, `topEntriesSubset`,
  `norm_one_sub_rowBlockProj_le_of_isTopEntriesSubset`,
  `norm_one_sub_rowBlockProj_sq_le_of_isTopEntriesSubset`) vs uniform randomized masking
  (`expected_norm_sub_proj_sq_uniformSubsetSketchPMF`,
  `norm_one_sub_rowBlockProj_sq_le_expected_uniformSubsetSketchPMF`).
-/

@[expose] public section

namespace Papers.arxiv_2505_08587

open scoped Matrix ENNReal InnerProductSpace

/-! ### 1. Two-level restriction operators, ambient projections, and Moore–Penrose equivalence -/

section TwoLevelDefs

/-- Two-level restriction matrix `M₂ * M₁ : Matrix ℓ₂ n ℝ` composing a static first-level
restriction `M₁ : Matrix ℓ₁ n ℝ` with a dynamic second-level restriction `M₂ : Matrix ℓ₂ ℓ₁ ℝ`. -/
def twoLevelRestriction {n ℓ₁ ℓ₂ : Type*} [Fintype ℓ₁]
    (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ) : Matrix ℓ₂ n ℝ := M₂ * M₁

/-- Definitional expansion of `NumericalAnalysis.twoLevelRestriction`. -/
theorem twoLevelRestriction_def {n ℓ₁ ℓ₂ : Type*} [Fintype ℓ₁]
    (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ) : twoLevelRestriction M₁ M₂ = M₂ * M₁ := rfl

/-- Associativity of left-multiplying a tall matrix `F` by `twoLevelRestriction M₁ M₂`. -/
@[simp, grind =]
theorem twoLevelRestriction_mul {n m ℓ₁ ℓ₂ : Type*} [Fintype n] [Fintype ℓ₁]
    (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ) (F : Matrix n m ℝ) :
    twoLevelRestriction M₁ M₂ * F = M₂ * (M₁ * F) := Matrix.mul_assoc M₂ M₁ F

/-- Euclidean linear action of `twoLevelRestriction M₁ M₂` as sequential application of `M₁` and
`M₂`. -/
@[simp, grind =]
theorem twoLevelRestriction_toEuclideanLin_apply {n ℓ₁ ℓ₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ℓ₁] [DecidableEq ℓ₁] (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ)
    (v : EuclideanSpace ℝ n) :
    (twoLevelRestriction M₁ M₂).toEuclideanLin v = M₂.toEuclideanLin (M₁.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (by simp [twoLevelRestriction, Matrix.mulVec_mulVec])

/-- Induced ambient `n × n` operator `P = Mᵀ * M` associated to a restriction matrix
`M : Matrix ℓ n ℝ`. -/
def restrictionProj {n ℓ : Type*} [Fintype ℓ] (M : Matrix ℓ n ℝ) : Matrix n n ℝ := Mᵀ * M

/-- Definitional expansion of `NumericalAnalysis.restrictionProj`. -/
theorem restrictionProj_def {n ℓ : Type*} [Fintype ℓ] (M : Matrix ℓ n ℝ) :
    restrictionProj M = Mᵀ * M := rfl

/-- The transpose of `restrictionProj M` equals `restrictionProj M`. -/
@[simp, grind =]
theorem transpose_restrictionProj {n ℓ : Type*} [Fintype ℓ] (M : Matrix ℓ n ℝ) :
    (restrictionProj M)ᵀ = restrictionProj M := by simp [restrictionProj]

/-- For every restriction matrix `M : Matrix ℓ n ℝ`, `restrictionProj M` is symmetric. -/
theorem isSymm_restrictionProj {n ℓ : Type*} [Fintype ℓ] (M : Matrix ℓ n ℝ) :
    (restrictionProj M).IsSymm := transpose_restrictionProj M

/-- The zero restriction matrix induces the zero ambient operator. -/
@[simp, grind =]
theorem restrictionProj_zero {n ℓ : Type*} [Fintype ℓ] :
    restrictionProj (0 : Matrix ℓ n ℝ) = 0 := by simp [restrictionProj]

/-- The identity restriction matrix induces the identity ambient operator. -/
@[simp, grind =]
theorem restrictionProj_one {n : Type*} [Fintype n] [DecidableEq n] :
    restrictionProj (1 : Matrix n n ℝ) = 1 := by simp [restrictionProj]

end TwoLevelDefs

section UnitaryRestriction

private lemma mul_transpose_eq_one_of_isUnitaryCols {n ℓ : Type*} [Fintype n] [DecidableEq ℓ]
    {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols) : M * Mᵀ = 1 := by
  simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hM

private lemma toEuclideanLin_mul_apply {n r p : Type*} [Fintype r] [DecidableEq r] [Fintype p]
    [DecidableEq p] (A : Matrix n r ℝ) (B : Matrix r p ℝ) (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

private lemma norm_toEuclideanLin_of_isUnitaryCols {n ℓ : Type*} [Fintype n]
    [Fintype ℓ] [DecidableEq ℓ] {Q : Matrix n ℓ ℝ} (hQ : Q.IsUnitaryCols)
    (u : EuclideanSpace ℝ ℓ) : ‖Q.toEuclideanLin u‖ = ‖u‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hgram : Qᴴ * (1 : Matrix n n ℝ) * Q = 1 := by
    rw [Matrix.mul_one, Matrix.isUnitaryCols_iff.mp hQ]
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, hgram] using
    Q.inner_toEuclideanLin_toEuclideanLin 1 u

/-- Row-orthonormality (`Mᵀ.IsUnitaryCols`) is preserved under two-level restriction composition. -/
theorem isUnitaryCols_twoLevelRestriction_transpose {n ℓ₁ ℓ₂ : Type*} [Fintype n] [Fintype ℓ₁]
    [DecidableEq ℓ₁] [DecidableEq ℓ₂] {M₁ : Matrix ℓ₁ n ℝ} {M₂ : Matrix ℓ₂ ℓ₁ ℝ}
    (hM₁ : M₁ᵀ.IsUnitaryCols) (hM₂ : M₂ᵀ.IsUnitaryCols) :
    (twoLevelRestriction M₁ M₂)ᵀ.IsUnitaryCols := by
  rw [twoLevelRestriction_def, Matrix.transpose_mul]; exact hM₁.mul hM₂

/-- If `Mᵀ` has orthonormal columns (`M * Mᵀ = 1`), then `restrictionProj M` is idempotent. -/
theorem restrictionProj_mul_self {n ℓ : Type*} [Fintype n] [Fintype ℓ] [DecidableEq ℓ]
    {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols) :
    restrictionProj M * restrictionProj M = restrictionProj M := by
  calc restrictionProj M * restrictionProj M
      = Mᵀ * (M * Mᵀ) * M := by simp only [restrictionProj, Matrix.mul_assoc]
    _ = restrictionProj M := by
        rw [mul_transpose_eq_one_of_isUnitaryCols hM, Matrix.mul_one, restrictionProj]

/-- If `Mᵀ` has orthonormal columns, then the complement operator `1 - restrictionProj M` is
idempotent. -/
theorem sub_restrictionProj_mul_self {n ℓ : Type*} [Fintype n] [DecidableEq n] [Fintype ℓ]
    [DecidableEq ℓ] {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols) :
    (1 - restrictionProj M) * (1 - restrictionProj M) = 1 - restrictionProj M := by
  calc (1 - restrictionProj M) * (1 - restrictionProj M)
      = 1 - restrictionProj M - restrictionProj M + restrictionProj M * restrictionProj M := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_one]
          abel
    _ = 1 - restrictionProj M := by rw [restrictionProj_mul_self hM, sub_add_cancel]

/-- Under `Mᵀ.IsUnitaryCols`, the ambient projected vector `(restrictionProj M).toEuclideanLin v`
has the same Euclidean norm as the compressed vector `M.toEuclideanLin v`. -/
theorem norm_restrictionProj_toEuclideanLin {n ℓ : Type*} [Fintype n] [DecidableEq n] [Fintype ℓ]
    [DecidableEq ℓ] {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols) (v : EuclideanSpace ℝ n) :
    ‖(restrictionProj M).toEuclideanLin v‖ = ‖M.toEuclideanLin v‖ := by
  rw [restrictionProj_def, toEuclideanLin_mul_apply]
  exact norm_toEuclideanLin_of_isUnitaryCols hM (M.toEuclideanLin v)

/-- **Pythagorean restriction decomposition**: under `Mᵀ.IsUnitaryCols`, every ambient vector
`v : EuclideanSpace ℝ n` satisfies
`‖v‖ ^ 2 = ‖M.toEuclideanLin v‖ ^ 2 + ‖(1 - restrictionProj M).toEuclideanLin v‖ ^ 2`. -/
theorem norm_sq_eq_add_norm_sub_restrictionProj_sq {n ℓ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ℓ] [DecidableEq ℓ] {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols)
    (v : EuclideanSpace ℝ n) :
    ‖v‖ ^ 2 = ‖M.toEuclideanLin v‖ ^ 2 + ‖(1 - restrictionProj M).toEuclideanLin v‖ ^ 2 := by
  set P := restrictionProj M
  have hsplit : v = P.toEuclideanLin v + (1 - P).toEuclideanLin v := by
    rw [map_sub, LinearMap.sub_apply]; simp [Matrix.toEuclideanLin]
  have horth : ⟪P.toEuclideanLin v, (1 - P).toEuclideanLin v⟫_ℝ = 0 := by
    have hzero : Pᴴ * (1 - P) = 0 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_restrictionProj, Matrix.mul_sub,
        Matrix.mul_one, restrictionProj_mul_self hM, sub_self]
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, hzero, map_zero, LinearMap.zero_apply, inner_zero_right]
  conv_lhs => rw [hsplit]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
    norm_restrictionProj_toEuclideanLin hM v]

/-- Under `Mᵀ.IsUnitaryCols`, the complement projector `1 - restrictionProj M` is nonexpansive on
`EuclideanSpace ℝ n`. -/
theorem norm_one_sub_restrictionProj_toEuclideanLin_le {n ℓ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ℓ] [DecidableEq ℓ] {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols)
    (v : EuclideanSpace ℝ n) :
    ‖(1 - restrictionProj M).toEuclideanLin v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_add_norm_sub_restrictionProj_sq hM v]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- **Exact operator norm of the complement projection**: if `Mᵀ.IsUnitaryCols`, the induced
continuous linear operator `(1 - restrictionProj M).toEuclideanLin.toContinuousLinearMap` has
operator norm `0` when `restrictionProj M = 1` and `1` otherwise. -/
theorem norm_one_sub_restrictionProj_toContinuousLinearMap {n ℓ : Type*} [Fintype n]
    [DecidableEq n] [Fintype ℓ] [DecidableEq ℓ] {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols) :
    ‖(1 - restrictionProj M).toEuclideanLin.toContinuousLinearMap‖ =
      if restrictionProj M = 1 then 0 else 1 := by
  set P := restrictionProj M
  set T := (1 - P).toEuclideanLin.toContinuousLinearMap
  split_ifs with hP
  · simp [T, P, hP]
  · refine le_antisymm (T.opNorm_le_bound zero_le_one fun v ↦ ?_) ?_
    · rw [one_mul]; exact norm_one_sub_restrictionProj_toEuclideanLin_le hM v
    · have hne : (1 - P).toEuclideanLin ≠ 0 := fun h0 ↦
        sub_ne_zero.mpr (Ne.symm hP) (Matrix.toEuclideanLin.injective (by simpa using h0))
      obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ n, (1 - P).toEuclideanLin v ≠ 0 := by
        by_contra! hall; exact hne (LinearMap.ext hall)
      set w := (1 - P).toEuclideanLin v
      have hTw : T w = w := by
        change (1 - P).toEuclideanLin ((1 - P).toEuclideanLin v) = w
        rw [← toEuclideanLin_mul_apply, sub_restrictionProj_mul_self hM]
      have hle := T.le_opNorm w
      rw [hTw] at hle
      exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hv)).mp hle

/-- Whenever `Mᵀ.IsUnitaryCols` and `restrictionProj M ≠ 1`, the complement projection has exact
operator norm `1`. -/
theorem norm_one_sub_restrictionProj_eq_one_of_ne_one {n ℓ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ℓ] [DecidableEq ℓ] {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols)
    (hne : restrictionProj M ≠ 1) :
    ‖(1 - restrictionProj M).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  rw [norm_one_sub_restrictionProj_toContinuousLinearMap hM]
  simp [hne]

/-! ### Moore–Penrose pseudoinverse and sketched vs projected least-squares equivalence -/

/-- **Moore–Penrose pseudoinverse of an ambient projected matrix**: if `Mᵀ.IsUnitaryCols`, then for
every `F : Matrix n m ℝ`, `(restrictionProj M * F).pinv = (M * F).pinv * M`. -/
theorem pinv_restrictionProj_mul {n m ℓ : Type*} [Fintype n] [Fintype m] [Fintype ℓ]
    [DecidableEq ℓ] {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols) (F : Matrix n m ℝ) :
    (restrictionProj M * F).pinv = (M * F).pinv * M := by
  set A := M * F
  have hunit : M * Mᵀ = 1 := mul_transpose_eq_one_of_isUnitaryCols hM
  have hPF : restrictionProj M * F = Mᵀ * A := Matrix.mul_assoc Mᵀ M F
  rw [hPF, Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Mᵀ * A) * (A.pinv * M) * (Mᵀ * A)
        = Mᵀ * (A * A.pinv * (M * Mᵀ) * A) := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * A := by rw [hunit, Matrix.mul_one, Matrix.mul_pinv_mul_self]
  · calc (A.pinv * M) * (Mᵀ * A) * (A.pinv * M)
        = (A.pinv * (M * Mᵀ) * A * A.pinv) * M := by simp only [Matrix.mul_assoc]
      _ = A.pinv * M := by rw [hunit, Matrix.mul_one, Matrix.pinv_mul_self_mul_pinv]
  · have hprod : (Mᵀ * A) * (A.pinv * M) = Mᵀ * (A * A.pinv) * M := by simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hAH : (A * A.pinv)ᵀ = A * A.pinv := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv A).eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAH]
    simp only [Matrix.mul_assoc]
  · have hprod : (A.pinv * M) * (Mᵀ * A) = A.pinv * A := by
      calc (A.pinv * M) * (Mᵀ * A) = A.pinv * (M * Mᵀ) * A := by simp only [Matrix.mul_assoc]
        _ = A.pinv * A := by rw [hunit, Matrix.mul_one]
    rw [hprod]; exact Matrix.isHermitian_pinv_mul A

/-- Recovery of the sketched pseudoinverse `(M * F).pinv` from the ambient projected pseudoinverse
`(restrictionProj M * F).pinv` via right-multiplication by `Mᵀ`. -/
theorem pinv_mul_eq_pinv_restrictionProj_mul_transpose {n m ℓ : Type*} [Fintype n] [Fintype m]
    [Fintype ℓ] [DecidableEq ℓ] {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols) (F : Matrix n m ℝ) :
    (M * F).pinv = (restrictionProj M * F).pinv * Mᵀ := by
  rw [pinv_restrictionProj_mul hM F, Matrix.mul_assoc, mul_transpose_eq_one_of_isUnitaryCols hM,
    Matrix.mul_one]

/-- **Sketched vs ambient-projected Moore–Penrose solution identity**: under `Mᵀ.IsUnitaryCols`,
solving the compressed `ℓ × m` system `(M * F)⁺ (M f)` produces the exact same mixing vector as
solving the ambient `n × m` projected system `(P * F)⁺ (P f)` (`P = restrictionProj M`). -/
theorem pinv_restriction_toEuclideanLin_eq {n m ℓ : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype ℓ] [DecidableEq ℓ] {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols) (F : Matrix n m ℝ)
    (f : EuclideanSpace ℝ n) :
    (M * F).pinv.toEuclideanLin (M.toEuclideanLin f) =
      (restrictionProj M * F).pinv.toEuclideanLin ((restrictionProj M).toEuclideanLin f) := by
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, pinv_restrictionProj_mul hM F]
  have hmat : ((M * F).pinv * M) * restrictionProj M = (M * F).pinv * M := by
    calc ((M * F).pinv * M) * restrictionProj M
        = (M * F).pinv * (M * Mᵀ) * M := by simp only [restrictionProj, Matrix.mul_assoc]
      _ = (M * F).pinv * M := by rw [mul_transpose_eq_one_of_isUnitaryCols hM, Matrix.mul_one]
  rw [hmat]

/-- Under `Mᵀ.IsUnitaryCols`, the ambient projected residual norm equals the compressed residual
norm for every candidate mixing vector `α : EuclideanSpace ℝ m`. -/
theorem norm_restrictionProj_mul_sub_eq {n m ℓ : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [Fintype ℓ] [DecidableEq ℓ] {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols)
    (F : Matrix n m ℝ) (f : EuclideanSpace ℝ n) (α : EuclideanSpace ℝ m) :
    ‖(restrictionProj M * F).toEuclideanLin α - (restrictionProj M).toEuclideanLin f‖ =
      ‖(M * F).toEuclideanLin α - M.toEuclideanLin f‖ := by
  rw [toEuclideanLin_mul_apply, ← map_sub, norm_restrictionProj_toEuclideanLin hM, map_sub,
    ← toEuclideanLin_mul_apply]

/-- **Sketched vs ambient-projected least-squares equivalence**: under `Mᵀ.IsUnitaryCols`, `α` is a
Euclidean least-squares minimizer for `(M * F, M f)` if and only if `α` is a Euclidean
least-squares minimizer for `(restrictionProj M * F, (restrictionProj M) f)`. -/
theorem isLeastSquaresSol_restriction_iff {n m ℓ : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [Fintype ℓ] [DecidableEq ℓ] {M : Matrix ℓ n ℝ} (hM : Mᵀ.IsUnitaryCols)
    (F : Matrix n m ℝ) (f : EuclideanSpace ℝ n) (α : EuclideanSpace ℝ m) :
    (M * F).IsLeastSquaresSol (M.toEuclideanLin f) α ↔
      (restrictionProj M * F).IsLeastSquaresSol ((restrictionProj M).toEuclideanLin f) α := by
  simp only [Matrix.isLeastSquaresSol_iff, norm_restrictionProj_mul_sub_eq hM F f]

end UnitaryRestriction

/-! ### 2. Coordinate mask specialization -/

section CoordRestriction

/-- Coordinate masking restriction matrix `(colSelectMatrix n ι)ᵀ : Matrix ℓ n ℝ` extracting
coordinates along an embedding `ι : ℓ ↪ n`. -/
def coordRestriction (n : Type*) [DecidableEq n] {ℓ : Type*} (ι : ℓ ↪ n) : Matrix ℓ n ℝ :=
  (Matrix.colSelectMatrix n ι)ᵀ

/-- Definitional expansion of `NumericalAnalysis.coordRestriction`. -/
theorem coordRestriction_def (n : Type*) [DecidableEq n] {ℓ : Type*} (ι : ℓ ↪ n) :
    coordRestriction n ι = (Matrix.colSelectMatrix n ι)ᵀ := rfl

/-- Entrywise formula for `coordRestriction n ι`. -/
@[simp, grind =]
theorem coordRestriction_apply (n : Type*) [DecidableEq n] {ℓ : Type*} (ι : ℓ ↪ n) (j : ℓ)
    (i : n) : coordRestriction n ι j i = if i = ι j then 1 else 0 := by
  simp [coordRestriction]

/-- Every coordinate restriction mask `coordRestriction n ι` has unitary transpose columns. -/
theorem isUnitaryCols_coordRestriction_transpose {n ℓ : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq ℓ] (ι : ℓ ↪ n) : (coordRestriction n ι)ᵀ.IsUnitaryCols := by
  rw [coordRestriction_def, Matrix.transpose_transpose, Matrix.isUnitaryCols_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_colSelectMatrix_mul_self]

/-- The ambient projector induced by `coordRestriction n ι` is the diagonal block projector
`Matrix.rowBlockProj n (Finset.univ.map ι)`. -/
@[simp, grind =]
theorem restrictionProj_coordRestriction {n ℓ : Type*} [DecidableEq n] [Fintype ℓ] (ι : ℓ ↪ n) :
    restrictionProj (coordRestriction n ι) = Matrix.rowBlockProj n (Finset.univ.map ι) := by
  rw [restrictionProj_def, coordRestriction_def, Matrix.transpose_transpose,
    Matrix.colSelectMatrix_mul_transpose]

/-- Left-multiplying `F` by `coordRestriction n ι` extracts the row submatrix `F.rowSubmatrix ι`. -/
@[simp, grind =]
theorem coordRestriction_mul {n m ℓ : Type*} [Fintype n] [DecidableEq n] (ι : ℓ ↪ n)
    (F : Matrix n m ℝ) : coordRestriction n ι * F = F.rowSubmatrix ι := by
  rw [coordRestriction_def, Matrix.transpose_colSelectMatrix_mul]

/-- Coordinate evaluation of `(coordRestriction n ι).toEuclideanLin v` at index `j : ℓ`. -/
@[simp, grind =]
theorem coordRestriction_toEuclideanLin_apply {n ℓ : Type*} [Fintype n] [DecidableEq n] (ι : ℓ ↪ n)
    (v : EuclideanSpace ℝ n) (j : ℓ) :
    (coordRestriction n ι).toEuclideanLin v j = v (ι j) := by
  simp [coordRestriction, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- Composing two coordinate masks `coordRestriction n ι₁` and `coordRestriction ℓ₁ ι₂` yields the
coordinate mask of the composed embedding `ι₂.trans ι₁`. -/
@[simp, grind =]
theorem twoLevelRestriction_coordRestriction {n ℓ₁ ℓ₂ : Type*} [DecidableEq n] [Fintype ℓ₁]
    [DecidableEq ℓ₁] (ι₁ : ℓ₁ ↪ n) (ι₂ : ℓ₂ ↪ ℓ₁) :
    twoLevelRestriction (coordRestriction n ι₁) (coordRestriction ℓ₁ ι₂) =
      coordRestriction n (ι₂.trans ι₁) := by
  rw [twoLevelRestriction_def, coordRestriction_mul]; ext j i; simp

end CoordRestriction

/-! ### 3. Circulant column-buffer permutation invariance -/

section CirculantBuffer

/-- **Column-permutation equivariance of the Moore–Penrose pseudoinverse**: permuting or reindexing
the columns of `F : Matrix n ι₂ ℝ` along an equivalence `σ : ι₁ ≃ ι₂` reindexes the rows of `F.pinv`
along `σ`. -/
@[simp, grind =]
theorem pinv_submatrix_id_equiv {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    (F : Matrix n ι₂ ℝ) (σ : ι₁ ≃ ι₂) :
    (F.submatrix id σ).pinv = F.pinv.submatrix σ id := by
  set A := F.submatrix id σ
  set H := F.pinv.submatrix σ id
  have hAH : A * H = F * F.pinv := by
    ext i₁ i₂
    simp only [A, H, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact σ.sum_comp (fun k ↦ F i₁ k * F.pinv k i₂)
  have hHA : H * A = (F.pinv * F).submatrix σ σ := by ext j₁ j₂; simp [A, H, Matrix.mul_apply]
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, hAH ▸ Matrix.isHermitian_mul_pinv F,
    hHA ▸ (Matrix.isHermitian_pinv_mul F).submatrix σ⟩
  · rw [hAH]; ext i j
    simpa [A, Matrix.mul_apply] using congr_fun (congr_fun (Matrix.mul_pinv_mul_self F) i) (σ j)
  · rw [hHA]; ext j i
    simp only [H, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    have hsum := σ.sum_comp (fun k ↦ (F.pinv * F) (σ j) k * F.pinv k i)
    have h2 := congr_fun (congr_fun (Matrix.pinv_mul_self_mul_pinv F) (σ j)) i
    simpa [Matrix.mul_apply] using hsum.trans h2

/-- Inverse-permutation form `(F.submatrix id σ.symm).pinv = F.pinv.submatrix σ.symm id`. -/
theorem pinv_submatrix_id_symm {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    (F : Matrix n ι₁ ℝ) (σ : ι₁ ≃ ι₂) :
    (F.submatrix id σ.symm).pinv = F.pinv.submatrix σ.symm id :=
  pinv_submatrix_id_equiv F σ.symm

/-- `Matrix.reindex` form of column-permutation pseudoinverse equivariance. -/
@[grind =]
theorem pinv_reindex_refl {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    (F : Matrix n ι₁ ℝ) (σ : ι₁ ≃ ι₂) :
    (Matrix.reindex (Equiv.refl n) σ F).pinv = Matrix.reindex σ (Equiv.refl n) F.pinv :=
  pinv_submatrix_id_equiv F σ.symm

/-- Simultaneous column reindexing of `G` and `F` along `σ` leaves the matrix product `G * F.pinv`
invariant. -/
@[grind =]
theorem submatrix_id_mul_pinv_submatrix_id {n p ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁]
    [Fintype ι₂] (G : Matrix p ι₂ ℝ) (F : Matrix n ι₂ ℝ) (σ : ι₁ ≃ ι₂) :
    G.submatrix id σ * (F.submatrix id σ).pinv = G * F.pinv := by
  rw [pinv_submatrix_id_equiv]; ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact σ.sum_comp (fun k ↦ G i₁ k * F.pinv k i₂)

/-- **Column-order invariance of Anderson mixing**: applying the same column equivalence `σ` to the
update history `G` and residual increment history `F` yields the identical Anderson mixing update
vector `G (F⁺ f)`. -/
theorem submatrix_id_toEuclideanLin_pinv_eq {n p ι₁ ι₂ : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (G : Matrix p ι₂ ℝ)
    (F : Matrix n ι₂ ℝ) (σ : ι₁ ≃ ι₂) (f : EuclideanSpace ℝ n) :
    (G.submatrix id σ).toEuclideanLin ((F.submatrix id σ).pinv.toEuclideanLin f) =
      G.toEuclideanLin (F.pinv.toEuclideanLin f) := by
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, submatrix_id_mul_pinv_submatrix_id]

/-- Modular cyclic column-shift permutation `j ↦ (j + s) mod m` on `Fin m`, modeling circulant
ring-buffer indexing of window size `m`. -/
def cyclicShiftEquiv (m s : ℕ) : Equiv.Perm (Fin m) where
  toFun j := ⟨(j.val + s) % m, Nat.mod_lt _ j.pos⟩
  invFun j := ⟨(j.val + (m - s % m)) % m, Nat.mod_lt _ j.pos⟩
  left_inv j := Fin.ext <| by
    have hrem : s % m < m := Nat.mod_lt s j.pos
    have hdiv : s + (m - s % m) = m * (s / m + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; have := Nat.div_add_mod s m; omega
    dsimp
    rw [Nat.mod_add_mod, Nat.add_assoc, hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  right_inv j := Fin.ext <| by
    have hrem : s % m < m := Nat.mod_lt s j.pos
    have hdiv : (m - s % m) + s = m * (s / m + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; have := Nat.div_add_mod s m; omega
    dsimp
    rw [Nat.mod_add_mod, Nat.add_assoc, hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

/-- Definitional evaluation of `NumericalAnalysis.cyclicShiftEquiv`. -/
theorem cyclicShiftEquiv_def (m s : ℕ) (j : Fin m) :
    cyclicShiftEquiv m s j = ⟨(j.val + s) % m, Nat.mod_lt _ j.pos⟩ := rfl

/-- Coordinate value of `cyclicShiftEquiv m s j`. -/
@[simp, grind =]
theorem val_cyclicShiftEquiv_apply (m s : ℕ) (j : Fin m) :
    (cyclicShiftEquiv m s j).val = (j.val + s) % m := rfl

/-- Coordinate value of `(cyclicShiftEquiv m s).symm j`. -/
@[simp, grind =]
theorem val_cyclicShiftEquiv_symm_apply (m s : ℕ) (j : Fin m) :
    ((cyclicShiftEquiv m s).symm j).val = (j.val + (m - s % m)) % m := rfl

/-- **Circulant ring-buffer invariance at `(k + 1) mod m`**: storing the `m` columns of `G` and `F`
in circulant order `cyclicShiftEquiv m (k + 1)` produces the exact same Anderson mixing correction
as the unshifted history matrices. -/
theorem circulant_buffer_toEuclideanLin_pinv_eq {n p : Type*} [Fintype n] [DecidableEq n]
    (m k : ℕ) (G : Matrix p (Fin m) ℝ) (F : Matrix n (Fin m) ℝ) (f : EuclideanSpace ℝ n) :
    (G.submatrix id (cyclicShiftEquiv m (k + 1))).toEuclideanLin
        ((F.submatrix id (cyclicShiftEquiv m (k + 1))).pinv.toEuclideanLin f) =
      G.toEuclideanLin (F.pinv.toEuclideanLin f) :=
  submatrix_id_toEuclideanLin_pinv_eq G F (cyclicShiftEquiv m (k + 1)) f

/-- **Two-level sketched circulant buffer invariance**: storing `G` and the first-level sketched
history `F_Π = M₁ * F` in circulant ring-buffer order `cyclicShiftEquiv m (k + 1)` produces the
exact same two-level sketched Anderson mixing correction `G ([M₂ F_Π]⁺ (M₂ (M₁ f)))`. -/
theorem twoLevel_circulant_buffer_toEuclideanLin_pinv_eq {n ℓ₁ ℓ₂ : Type*} [Fintype n]
    [DecidableEq n] [Fintype ℓ₁] [DecidableEq ℓ₁] [Fintype ℓ₂] [DecidableEq ℓ₂] (m k : ℕ)
    (M₁ : Matrix ℓ₁ n ℝ) (M₂ : Matrix ℓ₂ ℓ₁ ℝ) (G : Matrix n (Fin m) ℝ) (F : Matrix n (Fin m) ℝ)
    (f : EuclideanSpace ℝ n) :
    (G.submatrix id (cyclicShiftEquiv m (k + 1))).toEuclideanLin
        ((M₂ * (M₁ * F).submatrix id (cyclicShiftEquiv m (k + 1))).pinv.toEuclideanLin
          (M₂.toEuclideanLin (M₁.toEuclideanLin f))) =
      G.toEuclideanLin
        ((twoLevelRestriction M₁ M₂ * F).pinv.toEuclideanLin
          ((twoLevelRestriction M₁ M₂).toEuclideanLin f)) := by
  have hmul : M₂ * (M₁ * F).submatrix id (cyclicShiftEquiv m (k + 1)) =
      (twoLevelRestriction M₁ M₂ * F).submatrix id (cyclicShiftEquiv m (k + 1)) := by
    rw [twoLevelRestriction_mul]; ext i j; simp [Matrix.mul_apply]
  rw [hmul, ← twoLevelRestriction_toEuclideanLin_apply M₁ M₂ f]
  exact circulant_buffer_toEuclideanLin_pinv_eq m k G (twoLevelRestriction M₁ M₂ * F) _

end CirculantBuffer

/-! ### 4. Deterministic top-`ℓ` residual subselection vs uniform random `ℓ`-mask -/

section TopEntriesSubselection

/-- `IsTopEntriesSubset f s` states that `s : Finset n` retains top-magnitude entries of
`f : EuclideanSpace ℝ n`: every `i ∈ s` and `j ∉ s` satisfy `|f j| ≤ |f i|`. -/
def IsTopEntriesSubset {n : Type*} (f : EuclideanSpace ℝ n) (s : Finset n) : Prop :=
  ∀ i ∈ s, ∀ j ∉ s, |f j| ≤ |f i|

/-- Definitional expansion of `NumericalAnalysis.IsTopEntriesSubset`. -/
theorem isTopEntriesSubset_def {n : Type*} (f : EuclideanSpace ℝ n) (s : Finset n) :
    IsTopEntriesSubset f s ↔ ∀ i ∈ s, ∀ j ∉ s, |f j| ≤ |f i| := Iff.rfl

/-- Simplification characterization of `NumericalAnalysis.IsTopEntriesSubset`. -/
@[simp, grind =]
theorem isTopEntriesSubset_iff {n : Type*} {f : EuclideanSpace ℝ n} {s : Finset n} :
    IsTopEntriesSubset f s ↔ ∀ i ∈ s, ∀ j ∉ s, |f j| ≤ |f i| := Iff.rfl

/-- The empty index subset vacuously satisfies `IsTopEntriesSubset`. -/
theorem isTopEntriesSubset_empty {n : Type*} (f : EuclideanSpace ℝ n) :
    IsTopEntriesSubset f ∅ := by simp

/-- The full index set `Finset.univ` vacuously satisfies `IsTopEntriesSubset`. -/
theorem isTopEntriesSubset_univ {n : Type*} [Fintype n] (f : EuclideanSpace ℝ n) :
    IsTopEntriesSubset f Finset.univ := by simp

/-- **Existence of top-`ℓ` residual subsets**: for every `f : EuclideanSpace ℝ n` and
`ℓ ≤ Fintype.card n`, there exists `s : Finset n` of cardinality `ℓ` satisfying
`IsTopEntriesSubset f s`. -/
theorem exists_card_eq_and_isTopEntriesSubset {n : Type*} [Fintype n] (f : EuclideanSpace ℝ n)
    {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card n) :
    ∃ s : Finset n, s.card = ℓ ∧ IsTopEntriesSubset f s := by
  classical
  induction ℓ with
  | zero => exact ⟨∅, Finset.card_empty, isTopEntriesSubset_empty f⟩
  | succ ℓ ih =>
    obtain ⟨s, hs_card, hs_top⟩ := ih (Nat.le_of_succ_le hℓ)
    have hne : (Finset.univ \ s).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
        hs_card]
      omega
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image (Finset.univ \ s) (fun k ↦ |f k|) hne
    have hi₀_not : i₀ ∉ s := (Finset.mem_sdiff.mp hi₀_mem).2
    refine ⟨insert i₀ s, by rw [Finset.card_insert_of_notMem hi₀_not, hs_card], fun i hi j hj ↦ ?_⟩
    have hj_not : j ∉ s := fun hjs ↦ hj (Finset.mem_insert_of_mem hjs)
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hi₀_max j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not⟩)
    · exact hs_top i his j hj_not

/-- Canonical choice of an `ℓ`-element subset of top-magnitude entries of `f`. -/
noncomputable def topEntriesSubset {n : Type*} [Fintype n] (f : EuclideanSpace ℝ n) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card n) : Finset n :=
  (exists_card_eq_and_isTopEntriesSubset f hℓ).choose

/-- Definitional expansion of `NumericalAnalysis.topEntriesSubset`. -/
theorem topEntriesSubset_def {n : Type*} [Fintype n] (f : EuclideanSpace ℝ n) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card n) :
    topEntriesSubset f hℓ = (exists_card_eq_and_isTopEntriesSubset f hℓ).choose := rfl

/-- `topEntriesSubset f hℓ` has exact cardinality `ℓ`. -/
@[simp, grind =]
theorem card_topEntriesSubset {n : Type*} [Fintype n] (f : EuclideanSpace ℝ n) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card n) : (topEntriesSubset f hℓ).card = ℓ :=
  (exists_card_eq_and_isTopEntriesSubset f hℓ).choose_spec.1

/-- `topEntriesSubset f hℓ` satisfies `IsTopEntriesSubset f`. -/
theorem isTopEntriesSubset_topEntriesSubset {n : Type*} [Fintype n] (f : EuclideanSpace ℝ n)
    {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card n) : IsTopEntriesSubset f (topEntriesSubset f hℓ) :=
  (exists_card_eq_and_isTopEntriesSubset f hℓ).choose_spec.2

/-- Complement identity `1 - rowBlockProj n s = rowBlockProj n (Finset.univ \ s)`. -/
@[simp, grind =]
theorem one_sub_rowBlockProj {n : Type*} [Fintype n] [DecidableEq n] (s : Finset n) :
    1 - Matrix.rowBlockProj n s = Matrix.rowBlockProj n (Finset.univ \ s) := by
  ext i j; rcases eq_or_ne i j with rfl | hij <;> by_cases hi : i ∈ s <;> simp [*]

/-- Squared Euclidean norm of the discarded residual `(1 - rowBlockProj n s).toEuclideanLin f`. -/
theorem norm_one_sub_rowBlockProj_toEuclideanLin_sq {n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset n) (f : EuclideanSpace ℝ n) :
    ‖(1 - Matrix.rowBlockProj n s).toEuclideanLin f‖ ^ 2 = ∑ i ∈ Finset.univ \ s, (f i) ^ 2 := by
  rw [one_sub_rowBlockProj, Matrix.norm_rowBlockProj_toEuclideanLin_sq]

private lemma norm_sq_eq_sum_sdiff_add_sum {n : Type*} [Fintype n] [DecidableEq n] (s : Finset n)
    (f : EuclideanSpace ℝ n) :
    ‖f‖ ^ 2 = (∑ i ∈ Finset.univ \ s, (f i) ^ 2) + ∑ i ∈ s, (f i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_sdiff (Finset.subset_univ s)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma sum_sdiff_sq_le_of_isTopEntriesSubset {n : Type*} [DecidableEq n]
    {f : EuclideanSpace ℝ n} {s t : Finset n} (hs : IsTopEntriesSubset f s)
    (hcard : t.card ≤ s.card) :
    ∑ j ∈ t \ s, (f j) ^ 2 ≤ ∑ i ∈ s \ t, (f i) ^ 2 := by
  rcases (t \ s).eq_empty_or_nonempty with hts | hts
  · rw [hts, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hdiff_le : (t \ s).card ≤ (s \ t).card := by
      have ht := Finset.card_inter_add_card_sdiff t s
      have hs' := Finset.card_inter_add_card_sdiff s t
      rw [Finset.inter_comm] at ht; omega
    have hst_pos : 0 < ((s \ t).card : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Finset.card_pos.mpr hts) hdiff_le)
    have hcross : ∑ i ∈ s \ t, ∑ j ∈ t \ s, (f j) ^ 2 ≤
        ∑ i ∈ s \ t, ∑ _j ∈ t \ s, (f i) ^ 2 :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (hs i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).2) 2
    have hmul : ((s \ t).card : ℝ) * ∑ j ∈ t \ s, (f j) ^ 2 ≤
        ((s \ t).card : ℝ) * ∑ i ∈ s \ t, (f i) ^ 2 := by
      calc ((s \ t).card : ℝ) * ∑ j ∈ t \ s, (f j) ^ 2
          = ∑ _i ∈ s \ t, ∑ j ∈ t \ s, (f j) ^ 2 := by simp
        _ ≤ ∑ i ∈ s \ t, ∑ _j ∈ t \ s, (f i) ^ 2 := hcross
        _ = ((t \ s).card : ℝ) * ∑ i ∈ s \ t, (f i) ^ 2 := by simp [Finset.mul_sum]
        _ ≤ ((s \ t).card : ℝ) * ∑ i ∈ s \ t, (f i) ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff_le)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (mul_le_mul_iff_right₀ hst_pos).mp hmul

/-- **Global optimality of deterministic top-`ℓ` subselection**: if `IsTopEntriesSubset f s`, then
every index subset `t : Finset n` with `t.card ≤ s.card` incurs at least as large a Euclidean
complement perturbation norm as `s`. -/
theorem norm_one_sub_rowBlockProj_le_of_isTopEntriesSubset {n : Type*} [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ n} {s t : Finset n} (hs : IsTopEntriesSubset f s)
    (ht : t.card ≤ s.card) :
    ‖(1 - Matrix.rowBlockProj n s).toEuclideanLin f‖ ≤
      ‖(1 - Matrix.rowBlockProj n t).toEuclideanLin f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_one_sub_rowBlockProj_toEuclideanLin_sq, norm_one_sub_rowBlockProj_toEuclideanLin_sq]
  have hs_eq := norm_sq_eq_sum_sdiff_add_sum s f
  have ht_eq := norm_sq_eq_sum_sdiff_add_sum t f
  have ht_split : ∑ i ∈ t, (f i) ^ 2 = (∑ i ∈ t \ s, (f i) ^ 2) + ∑ i ∈ t ∩ s, (f i) ^ 2 := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter t s), Finset.sdiff_union_inter]
  have hs_split : ∑ i ∈ s, (f i) ^ 2 = (∑ i ∈ s \ t, (f i) ^ 2) + ∑ i ∈ t ∩ s, (f i) ^ 2 := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter s t),
      Finset.sdiff_union_inter]
  have hdiff := sum_sdiff_sq_le_of_isTopEntriesSubset hs ht
  linarith

/-- Equal-cardinality specialization of `norm_one_sub_rowBlockProj_le_of_isTopEntriesSubset`. -/
theorem norm_one_sub_rowBlockProj_le_of_card_eq {n : Type*} [Fintype n] [DecidableEq n]
    {f : EuclideanSpace ℝ n} {s t : Finset n} (hs : IsTopEntriesSubset f s)
    (ht : t.card = s.card) :
    ‖(1 - Matrix.rowBlockProj n s).toEuclideanLin f‖ ≤
      ‖(1 - Matrix.rowBlockProj n t).toEuclideanLin f‖ :=
  norm_one_sub_rowBlockProj_le_of_isTopEntriesSubset hs ht.le

/-- **Sharp worst-case truncation bound for top-`ℓ` subselection**: when `IsTopEntriesSubset f s`
and `0 < Fintype.card n`, the squared discarded residual norm is at most
`((Fintype.card n - s.card) / Fintype.card n) * ‖f‖ ^ 2`. -/
theorem norm_one_sub_rowBlockProj_sq_le_of_isTopEntriesSubset {n : Type*} [Fintype n]
    [DecidableEq n] {f : EuclideanSpace ℝ n} {s : Finset n} (hs : IsTopEntriesSubset f s)
    (hn : 0 < Fintype.card n) :
    ‖(1 - Matrix.rowBlockProj n s).toEuclideanLin f‖ ^ 2 ≤
      (((Fintype.card n - s.card : ℕ) : ℝ) / Fintype.card n) * ‖f‖ ^ 2 := by
  set u := Finset.univ \ s
  have hu_card : u.card = Fintype.card n - s.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]
  have hcard_sum : (u.card : ℝ) + (s.card : ℝ) = Fintype.card n := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  have hcross : (s.card : ℝ) * ∑ j ∈ u, (f j) ^ 2 ≤ (u.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
    calc (s.card : ℝ) * ∑ j ∈ u, (f j) ^ 2
        = ∑ _i ∈ s, ∑ j ∈ u, (f j) ^ 2 := by simp
      _ ≤ ∑ i ∈ s, ∑ _j ∈ u, (f i) ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ by
            simpa only [sq_abs] using
              pow_le_pow_left₀ (abs_nonneg _) (hs i hi j (Finset.mem_sdiff.mp hj).2) 2
      _ = (u.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by simp [Finset.mul_sum]
  have hn_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  rw [norm_one_sub_rowBlockProj_toEuclideanLin_sq, ← hu_card, div_mul_eq_mul_div,
    le_div_iff₀ hn_pos, mul_comm _ (Fintype.card n : ℝ), ← hcard_sum,
    norm_sq_eq_sum_sdiff_add_sum s f]
  linarith

private lemma sum_toReal_pmf_eq_one {α : Type*} (p : PMF α) (hfin : p.support.Finite) :
    ∑ a ∈ hfin.toFinset, (p a).toReal = 1 := by
  have htsum : ∑' a, p a = 1 := p.tsum_coe
  rw [tsum_eq_sum fun a ha ↦
    (PMF.apply_eq_zero_iff p a).mpr fun hm ↦ ha (hfin.mem_toFinset.mpr hm)] at htsum
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, htsum, ENNReal.toReal_one]

/-- **Exact expected squared residual perturbation of uniform random `ℓ`-masking**: under
`Matrix.uniformSubsetSketchPMF n ℓ hℓn` (`0 < n`, `ℓ ≤ n`), the expected squared complement error
equals `(((n - ℓ : ℕ) : ℝ) / n) * ‖f‖ ^ 2`. -/
theorem expected_norm_sub_proj_sq_uniformSubsetSketchPMF {n ℓ : ℕ} (hn : 0 < n) (hℓn : ℓ ≤ n)
    (f : EuclideanSpace ℝ (Fin n))
    (hfin : (Matrix.uniformSubsetSketchPMF n ℓ hℓn).support.Finite :=
      Matrix.support_finite_uniformSubsetSketchPMF n ℓ hℓn) :
    ∑ S ∈ hfin.toFinset,
        (Matrix.uniformSubsetSketchPMF n ℓ hℓn S).toReal * ‖(1 - S * Sᵀ).toEuclideanLin f‖ ^ 2 =
      (((n - ℓ : ℕ) : ℝ) / n) * ‖f‖ ^ 2 := by
  set p := Matrix.uniformSubsetSketchPMF n ℓ hℓn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hzero (S : Matrix (Fin n) (Fin 0) ℝ) : S * Sᵀ = 0 := by
      ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k
    simp_rw [hzero, sub_zero, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [← Finset.sum_mul, sum_toReal_pmf_eq_one _ hfin, Nat.sub_zero, div_self hn_ne]
  · have hterm : ∀ S ∈ hfin.toFinset,
        ‖(1 - S * Sᵀ).toEuclideanLin f‖ ^ 2 = ‖f‖ ^ 2 - ⟪f, (S * Sᵀ).toEuclideanLin f⟫_ℝ := by
      intro S hS
      obtain ⟨s, hs, rfl⟩ :=
        (Matrix.mem_support_uniformSubsetSketchPMF_iff hℓn S).mp (hfin.mem_toFinset.mp hS)
      set ι := (s.orderEmbOfFin hs).toEmbedding
      set P := restrictionProj (coordRestriction (Fin n) ι)
      have hSS : Matrix.colSelectMatrix (Fin n) ι * (Matrix.colSelectMatrix (Fin n) ι)ᵀ = P := by
        dsimp only [P]; rw [restrictionProj_def, coordRestriction_def, Matrix.transpose_transpose]
      have hU : (coordRestriction (Fin n) ι)ᵀ.IsUnitaryCols :=
        isUnitaryCols_coordRestriction_transpose ι
      rw [hSS, ← real_inner_self_eq_norm_sq ((1 - P).toEuclideanLin f)]
      have hquad := (1 - P).inner_toEuclideanLin_toEuclideanLin 1 f
      have hidem : (1 - P)ᴴ * 1 * (1 - P) = 1 - P := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
          Matrix.transpose_one, transpose_restrictionProj, Matrix.mul_one,
          sub_restrictionProj_mul_self hU]
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, hidem, map_sub,
        LinearMap.sub_apply, inner_sub_right, real_inner_self_eq_norm_sq] using hquad
    have hrewrite : ∑ S ∈ hfin.toFinset, (p S).toReal * ‖(1 - S * Sᵀ).toEuclideanLin f‖ ^ 2 =
        (∑ S ∈ hfin.toFinset, (p S).toReal) * ‖f‖ ^ 2 -
          ⟪f, (∑ S ∈ hfin.toFinset, (p S).toReal • (S * Sᵀ)).toEuclideanLin f⟫_ℝ := by
      calc ∑ S ∈ hfin.toFinset, (p S).toReal * ‖(1 - S * Sᵀ).toEuclideanLin f‖ ^ 2
          = ∑ S ∈ hfin.toFinset,
              ((p S).toReal * ‖f‖ ^ 2 - (p S).toReal * ⟪f, (S * Sᵀ).toEuclideanLin f⟫_ℝ) :=
            Finset.sum_congr rfl fun S hS ↦ by rw [hterm S hS, mul_sub]
        _ = (∑ S ∈ hfin.toFinset, (p S).toReal) * ‖f‖ ^ 2 -
              ∑ S ∈ hfin.toFinset, ⟪f, ((p S).toReal • (S * Sᵀ)).toEuclideanLin f⟫_ℝ := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [map_smul, LinearMap.smul_apply, real_inner_smul_right]
        _ = (∑ S ∈ hfin.toFinset, (p S).toReal) * ‖f‖ ^ 2 -
              ⟪f, (∑ S ∈ hfin.toFinset, (p S).toReal • (S * Sᵀ)).toEuclideanLin f⟫_ℝ := by
            rw [map_sum, LinearMap.sum_apply, inner_sum]
    rw [hrewrite, sum_toReal_pmf_eq_one p hfin, one_mul,
      Matrix.weighted_sum_uniformSubsetSketchPMF n ℓ hℓ hℓn hfin]
    simp only [map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, Nat.cast_sub hℓn]
    field_simp

/-- **Dominance of top-`ℓ` subselection over uniform random `ℓ`-masking**: any subset
`s : Finset (Fin n)` of cardinality `ℓ` satisfying `IsTopEntriesSubset f s` achieves squared
residual perturbation at most the expected squared perturbation of `uniformSubsetSketchPMF`. -/
theorem norm_one_sub_rowBlockProj_sq_le_expected_uniformSubsetSketchPMF {n ℓ : ℕ} (hn : 0 < n)
    (hℓn : ℓ ≤ n) (f : EuclideanSpace ℝ (Fin n)) {s : Finset (Fin n)} (hs_card : s.card = ℓ)
    (hs_top : IsTopEntriesSubset f s)
    (hfin : (Matrix.uniformSubsetSketchPMF n ℓ hℓn).support.Finite :=
      Matrix.support_finite_uniformSubsetSketchPMF n ℓ hℓn) :
    ‖(1 - Matrix.rowBlockProj (Fin n) s).toEuclideanLin f‖ ^ 2 ≤
      ∑ S ∈ hfin.toFinset,
        (Matrix.uniformSubsetSketchPMF n ℓ hℓn S).toReal * ‖(1 - S * Sᵀ).toEuclideanLin f‖ ^ 2 := by
  rw [expected_norm_sub_proj_sq_uniformSubsetSketchPMF hn hℓn f hfin]
  simpa [Fintype.card_fin, hs_card] using
    norm_one_sub_rowBlockProj_sq_le_of_isTopEntriesSubset hs_top (by simpa using hn)

end TopEntriesSubselection

/-! ### 5. Non-vacuity and strict-separation witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section FinTwoWitnesses

/-- Concrete positive witness for `IsTopEntriesSubset` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isTopEntriesSubset_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2)) (s : Finset (Fin 2)),
      f ≠ 0 ∧ s.card = 1 ∧ IsTopEntriesSubset f s := by
  let f : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨f, {0}, fun h0 ↦ by simpa [f] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0,
    rfl, fun i hi j hj ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [f]

/-- Concrete negative witness for `IsTopEntriesSubset` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_isTopEntriesSubset_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2)) (s : Finset (Fin 2)),
      s.card = 1 ∧ ¬ IsTopEntriesSubset f s := by
  let f : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨f, {1}, rfl, fun h ↦ ?_⟩
  have h10 := h 1 (by simp) 0 (by simp)
  simp [f] at h10
  linarith

/-- Strict-inequality witness on `EuclideanSpace ℝ (Fin 2)`: for a coordinate-concentrated residual
`f = e₀`, top-`1` subselection achieves `0` complement error whereas the uniform random `1`-mask
incurs strictly positive expected squared error `(1 / 2) * ‖f‖ ^ 2 = 1 / 2`. -/
theorem exists_topEntriesSubset_strict_lt_uniformSubsetSketchPMF_fin_two
    (hfin : (Matrix.uniformSubsetSketchPMF 2 1 (by decide)).support.Finite :=
      Matrix.support_finite_uniformSubsetSketchPMF 2 1 (by decide)) :
    ∃ (f : EuclideanSpace ℝ (Fin 2)) (s : Finset (Fin 2)),
      f ≠ 0 ∧ s.card = 1 ∧ IsTopEntriesSubset f s ∧
      ‖(1 - Matrix.rowBlockProj (Fin 2) s).toEuclideanLin f‖ = 0 ∧
      ∑ S ∈ hfin.toFinset,
          (Matrix.uniformSubsetSketchPMF 2 1 (by decide) S).toReal *
            ‖(1 - S * Sᵀ).toEuclideanLin f‖ ^ 2 = (1 / 2 : ℝ) * ‖f‖ ^ 2 ∧
      ‖(1 - Matrix.rowBlockProj (Fin 2) s).toEuclideanLin f‖ ^ 2 <
        ∑ S ∈ hfin.toFinset,
          (Matrix.uniformSubsetSketchPMF 2 1 (by decide) S).toReal *
            ‖(1 - S * Sᵀ).toEuclideanLin f‖ ^ 2 := by
  let f : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    simpa [f] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  have htop : IsTopEntriesSubset f {0} := fun i hi j hj ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hnorm_f : ‖f‖ = 1 := by simp [f]
  have herr_sq : ‖(1 - Matrix.rowBlockProj (Fin 2) ({0} : Finset (Fin 2))).toEuclideanLin f‖ ^ 2 =
      0 := by
    rw [norm_one_sub_rowBlockProj_toEuclideanLin_sq]
    have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
    rw [hsdiff, Finset.sum_singleton]; simp [f]
  have herr : ‖(1 - Matrix.rowBlockProj (Fin 2) ({0} : Finset (Fin 2))).toEuclideanLin f‖ = 0 :=
    sq_eq_zero_iff.mp herr_sq
  have hexp : ∑ S ∈ hfin.toFinset,
      (Matrix.uniformSubsetSketchPMF 2 1 (by decide) S).toReal *
        ‖(1 - S * Sᵀ).toEuclideanLin f‖ ^ 2 = (1 / 2 : ℝ) * ‖f‖ ^ 2 := by
    simpa using expected_norm_sub_proj_sq_uniformSubsetSketchPMF (by decide) (by decide) f hfin
  refine ⟨f, {0}, hf_ne, rfl, htop, herr, hexp, ?_⟩
  rw [herr_sq, hexp, hnorm_f]; norm_num

/-- Active witness on `Fin 2` exercising `norm_one_sub_restrictionProj_eq_one_of_ne_one`: the
first-coordinate restriction `coordRestriction (Fin 2) (Matrix.singleRowEmbed 0)` has unitary
transpose columns, `restrictionProj M ≠ 1`, and exact complement operator norm `1`. -/
theorem norm_one_sub_restrictionProj_coordRestriction_fin_two :
    let M := coordRestriction (Fin 2) (Matrix.singleRowEmbed 0)
    Mᵀ.IsUnitaryCols ∧ restrictionProj M ≠ 1 ∧
      ‖(1 - restrictionProj M).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  intro M
  have hU : Mᵀ.IsUnitaryCols := isUnitaryCols_coordRestriction_transpose (Matrix.singleRowEmbed 0)
  have hne : restrictionProj M ≠ 1 := fun h1 ↦ by
    have h11 := congr_fun (congr_fun h1 1) 1
    simp [M] at h11
  exact ⟨hU, hne, norm_one_sub_restrictionProj_eq_one_of_ne_one hU hne⟩

end FinTwoWitnesses

end Papers.arxiv_2505_08587
