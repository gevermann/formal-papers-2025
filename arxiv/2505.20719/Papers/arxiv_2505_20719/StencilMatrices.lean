module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kengo Suzuki and Takeshi Iwashita, "A Nested Krylov Method Using Half-Precision Arithmetic",
arXiv:2505.20719 (2025-05-27), https://arxiv.org/abs/2505.20719v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

/-!
# Stopping Criterion, Diagonal Scaling, Shifted ILU, and 27-Point Stencils

Formalization of the residual-based stopping criterion forward-error bound, diagonal scaling,
$\alpha$-shifted diagonal ILU/AINV stabilization, and 27-point HPCG and nonsymmetric HPGMP
stencil matrices from Kengo Suzuki and Takeshi Iwashita, *A Nested Krylov Method Using
Half-Precision Arithmetic* (`arXiv:2505.20719v1`).

## Main declarations

- `Papers.arxiv_2505_20719.norm_sub_inv_mulVec_le_of_rel_residual_lt_ten_neg_eight`,
  `Papers.arxiv_2505_20719.diagPart_inv_mul_diag`, `Papers.arxiv_2505_20719.diagShiftMatrix`,
  `Papers.arxiv_2505_20719.diagShiftMatrix_mem_sparsitySubmodule`,
  `Papers.arxiv_2505_20719.isNoFillILU_diagShiftMatrix_lower_zero`,
  `Papers.arxiv_2505_20719.isStrictlyRowDiagDominant_diagShiftMatrix_of_weak`,
  `Papers.arxiv_2505_20719.hpcgStencilMatrix`, `Papers.arxiv_2505_20719.hpgmpStencilMatrix`,
  `Papers.arxiv_2505_20719.hpcgStencilMatrix_isSymm`,
  `Papers.arxiv_2505_20719.isUnit_hpcgStencilMatrix`,
  `Papers.arxiv_2505_20719.hpgmpStencilMatrix_mulVec_one_sub`,
  `Papers.arxiv_2505_20719.hpgmpStencilMatrix_isSymm_iff`,
  `Papers.arxiv_2505_20719.isRowDiagDominant_hpgmpStencilMatrix`,
  `Papers.arxiv_2505_20719.isUnit_hpgmpStencilMatrix_two_half`.

## Source correspondence

- `fxr.tex` (`\label{sec:numerical}`, `lines 397–408, 490–492,
  541`): HPCG and HPGMP 27-point stencils, diagonal scaling, $10^{-8}$ relative residual
  stopping criterion, and $\alpha$-shifted diagonal ILU / AINV stabilization.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2505_20719

/-! ### 4. Stopping criterion, diagonal scaling, shifted-diagonal ILU, and HPCG/HPGMP stencils -/

section StoppingCriterion

/-- **Residual-based stopping criterion forward-error bound**: for nonsingular `A` and `b ≠ 0`,
if `‖b - A.toEuclideanLin x‖ / ‖b‖ < 10 ^ (-8)`, then
`‖x - A⁻¹.toEuclideanLin b‖ ≤ A.l2CondNumber * 10 ^ (-8) * ‖A⁻¹.toEuclideanLin b‖`. -/
theorem norm_sub_inv_mulVec_le_of_rel_residual_lt_ten_neg_eight {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : IsUnit A) {b x : EuclideanSpace 𝕜 n}
    (hb : b ≠ 0) (hres : ‖b - A.toEuclideanLin x‖ / ‖b‖ < (10 : ℝ) ^ (-8 : ℤ)) :
    ‖x - A⁻¹.toEuclideanLin b‖ ≤
      A.l2CondNumber * (10 : ℝ) ^ (-8 : ℤ) * ‖A⁻¹.toEuclideanLin b‖ := by
  set xStar : EuclideanSpace 𝕜 n := A⁻¹.toEuclideanLin b
  have hAx : A.toEuclideanLin xStar = b := WithLp.ofLp_injective 2 <| by
    change A *ᵥ (A⁻¹ *ᵥ b.ofLp) = b.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
      Matrix.one_mulVec]
  have hcond := Matrix.norm_sub_mul_norm_le_l2CondNumber_mul_norm_linearResidual hA xStar x
  rw [hAx, Matrix.linearResidual_def, norm_sub_rev xStar x] at hcond
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hres_le : ‖b - A.toEuclideanLin x‖ ≤ (10 : ℝ) ^ (-8 : ℤ) * ‖b‖ :=
    ((div_lt_iff₀ hb_pos).mp hres).le
  have hrhs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hres_le A.l2CondNumber_nonneg) (norm_nonneg xStar)
  exact le_of_mul_le_mul_right (le_trans hcond (by linarith)) hb_pos

end StoppingCriterion

section DiagonalScalingAndShift

private lemma diagPart_inv_eq_diagonal {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) :
    A.diagPart⁻¹ = Matrix.diagonal (fun k ↦ (A k k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagPart_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun k : I ↦ A.diag k * (A k k)⁻¹) = 1 := funext fun k ↦ by
    simp [Matrix.diag_apply, mul_inv_cancel₀ (hdiag k)]
  rw [h1]; rfl

/-- Left diagonal scaling `A.diagPart⁻¹ * A` normalizes every nonzero diagonal entry to `1`. -/
theorem diagPart_inv_mul_diag {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) (i : I) : (A.diagPart⁻¹ * A) i i = 1 := by
  rw [diagPart_inv_eq_diagonal hdiag, Matrix.diagonal_mul, inv_mul_cancel₀ (hdiag i)]
/-- Left diagonal scaling `A.diagPart⁻¹ * A` preserves linear system solutions. -/
theorem diagPart_inv_mul_mulVec_eq_iff {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) (b x : I → K) :
    (A.diagPart⁻¹ * A) *ᵥ x = A.diagPart⁻¹ *ᵥ b ↔ A *ᵥ x = b :=
  Matrix.leftPrecond_mulVec_eq_iff (Matrix.isUnit_diagPart_iff.mpr hdiag) b x
/-- Left diagonal scaling preserves any sparsity submodule containing `A`. -/
theorem diagPart_inv_mul_mem_sparsitySubmodule {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {S : Set (I × I)} {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0)
    (hA : A ∈ Matrix.sparsitySubmodule K S) : A.diagPart⁻¹ * A ∈ Matrix.sparsitySubmodule K S := by
  rw [diagPart_inv_eq_diagonal hdiag]; exact Matrix.diagonal_mul_mem_sparsitySubmodule hA _
/-- Left diagonal scaling preserves and reflects row diagonal dominance. -/
theorem isRowDiagDominant_diagPart_inv_mul_iff {I K : Type*} [Fintype I] [DecidableEq I]
    [NormedField K] {A : Matrix I I K} (hdiag : ∀ i : I, A i i ≠ 0) :
    (A.diagPart⁻¹ * A).IsRowDiagDominant ↔ A.IsRowDiagDominant := by
  rw [diagPart_inv_eq_diagonal hdiag]
  exact Matrix.isRowDiagDominant_diagonal_mul_iff fun i ↦ inv_ne_zero (hdiag i)

/-- The $\alpha$-shifted diagonal matrix `A + (α - 1) • A.diagPart`. -/
def diagShiftMatrix {I R : Type*} [DecidableEq I] [Ring R] (A : Matrix I I R) (α : R) :
    Matrix I I R := A + (α - 1) • A.diagPart
theorem diagShiftMatrix_def {I R : Type*} [DecidableEq I] [Ring R] (A : Matrix I I R) (α : R) :
    diagShiftMatrix A α = A + (α - 1) • A.diagPart := rfl
@[simp, grind =] theorem diagShiftMatrix_one {I R : Type*} [DecidableEq I] [Ring R]
    (A : Matrix I I R) : diagShiftMatrix A 1 = A := by simp [diagShiftMatrix_def]
/-- `diagShiftMatrix A α` agrees with `A` on all off-diagonal entries `i ≠ j`. -/
theorem diagShiftMatrix_apply_ne {I R : Type*} [DecidableEq I] [Ring R] (A : Matrix I I R) (α : R)
    {i j : I} (hij : i ≠ j) : diagShiftMatrix A α i j = A i j := by
  rw [diagShiftMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagPart_apply_ne A hij, mul_zero, add_zero]
@[simp, grind =] theorem diagShiftMatrix_apply_eq {I R : Type*} [DecidableEq I] [Ring R]
    (A : Matrix I I R) (α : R) (i : I) : diagShiftMatrix A α i i = α * A i i := by
  rw [diagShiftMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagPart_apply_eq, sub_mul, one_mul, add_sub_cancel]

/-- `diagShiftMatrix` preserves any sparsity submodule containing `diagSparsity I`. -/
theorem diagShiftMatrix_mem_sparsitySubmodule {I R : Type*} [DecidableEq I] [Ring R]
    {S : Set (I × I)} (hdiag : Matrix.diagSparsity I ⊆ S) {A : Matrix I I R}
    (hA : A ∈ Matrix.sparsitySubmodule R S) (α : R) :
    diagShiftMatrix A α ∈ Matrix.sparsitySubmodule R S := by
  rw [Matrix.mem_sparsitySubmodule_iff] at hA ⊢; intro i j hij
  have hne : i ≠ j := fun h ↦ hij (hdiag (Matrix.mem_diagSparsity_iff.mpr h))
  rw [diagShiftMatrix_apply_ne A α hne]; exact hA i j hij
/-- Any `ILU(0)` factorization `(L, U)` of `diagShiftMatrix A α` preserves strictly lower zero
entries of `A`. -/
theorem isNoFillILU_diagShiftMatrix_lower_zero {I R : Type*} [LinearOrder I] [Fintype I]
    [DecidableEq I] [CommRing R] {A L U : Matrix I I R} {α : R}
    (hILU : (diagShiftMatrix A α).IsNoFillILU L U) {i j : I} (hji : j < i) (h0 : A i j = 0) :
    L i j = 0 := by
  rw [Matrix.isNoFillILU_iff] at hILU
  exact hILU.2.2.2.1 i j hji (by rw [diagShiftMatrix_apply_ne A α hji.ne', h0])
/-- Any `ILU(0)` factorization `(L, U)` of `diagShiftMatrix A α` preserves strictly upper zero
entries of `A`. -/
theorem isNoFillILU_diagShiftMatrix_upper_zero {I R : Type*} [LinearOrder I] [Fintype I]
    [DecidableEq I] [CommRing R] {A L U : Matrix I I R} {α : R}
    (hILU : (diagShiftMatrix A α).IsNoFillILU L U) {i j : I} (hij : i < j) (h0 : A i j = 0) :
    U i j = 0 := by
  rw [Matrix.isNoFillILU_iff] at hILU
  exact hILU.2.2.2.2.1 i j hij.le (by rw [diagShiftMatrix_apply_ne A α hij.ne, h0])
/-- Off-diagonal nonzero entries of `A` are matched by `L * U` in any `ILU(0)` factorization of
`diagShiftMatrix A α`. -/
theorem isNoFillILU_diagShiftMatrix_mul_apply_ne {I R : Type*} [LinearOrder I] [Fintype I]
    [DecidableEq I] [CommRing R] {A L U : Matrix I I R} {α : R}
    (hILU : (diagShiftMatrix A α).IsNoFillILU L U) {i j : I} (hij : i ≠ j) (hnz : A i j ≠ 0) :
    (L * U) i j = A i j := by
  rw [Matrix.isNoFillILU_iff] at hILU
  have hne : diagShiftMatrix A α i j ≠ 0 := by rwa [diagShiftMatrix_apply_ne A α hij]
  simpa [diagShiftMatrix_apply_ne A α hij] using hILU.2.2.2.2.2 i j hne
@[simp, grind =] theorem offDiagRowSum_diagShiftMatrix {I R : Type*} [Fintype I] [DecidableEq I]
    [NormedRing R] (A : Matrix I I R) (α : R) (i : I) :
    (diagShiftMatrix A α).offDiagRowSum i = A.offDiagRowSum i := by
  rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [diagShiftMatrix_apply_ne A α (Finset.mem_erase.mp hj).1.symm]
/-- Exact row diagonal-dominance margin of `diagShiftMatrix A α` over `ℝ` for `0 ≤ α`. -/
theorem rowDomMargin_diagShiftMatrix_real {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {α : ℝ} (hα : 0 ≤ α) (i : I) :
    (diagShiftMatrix A α).rowDomMargin i = A.rowDomMargin i + (α - 1) * |A i i| := by
  rw [Matrix.rowDomMargin_def, Matrix.rowDomMargin_def, offDiagRowSum_diagShiftMatrix,
    diagShiftMatrix_apply_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hα]; ring
/-- Dominance boost under `1 ≤ α`: `A.rowDomMargin i ≤ (diagShiftMatrix A α).rowDomMargin i`. -/
theorem rowDomMargin_le_rowDomMargin_diagShiftMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {α : ℝ} (hα : 1 ≤ α) (i : I) :
    A.rowDomMargin i ≤ (diagShiftMatrix A α).rowDomMargin i := by
  rw [rowDomMargin_diagShiftMatrix_real A (by linarith)]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (abs_nonneg _))
/-- Weak row diagonal dominance is preserved by `diagShiftMatrix` for `1 ≤ α`. -/
theorem isRowDiagDominant_diagShiftMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsRowDiagDominant) {α : ℝ} (hα : 1 ≤ α) :
    (diagShiftMatrix A α).IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg] at hA ⊢
  exact fun i ↦ le_trans (hA i) (rowDomMargin_le_rowDomMargin_diagShiftMatrix A hα i)
/-- Strict dominance boost for `1 < α`: weak row dominance with nonzero diagonal entries yields
strict row diagonal dominance and invertibility of `diagShiftMatrix A α`. -/
theorem isStrictlyRowDiagDominant_diagShiftMatrix_of_weak {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsRowDiagDominant) (hdiag : ∀ i : I, A i i ≠ 0) {α : ℝ}
    (hα : 1 < α) :
    (diagShiftMatrix A α).IsStrictlyRowDiagDominant ∧ IsUnit (diagShiftMatrix A α) := by
  have hstrict : (diagShiftMatrix A α).IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos]
    rw [Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg] at hA
    intro i; rw [rowDomMargin_diagShiftMatrix_real A (by linarith)]
    exact add_pos_of_nonneg_of_pos (hA i) (mul_pos (by linarith) (abs_pos.mpr (hdiag i)))
  exact ⟨hstrict, hstrict.isUnit⟩

end DiagonalScalingAndShift

section StencilMatrices

/-- Grid adjacency predicate for the 27-point 3D stencil on `Fin nx × Fin ny × Fin nz`. -/
def isStencilNeighbor {nx ny nz : ℕ} (p q : Fin nx × Fin ny × Fin nz) : Prop :=
  |(q.1 : ℤ) - (p.1 : ℤ)| ≤ 1 ∧ |(q.2.1 : ℤ) - (p.2.1 : ℤ)| ≤ 1 ∧ |(q.2.2 : ℤ) - (p.2.2 : ℤ)| ≤ 1
theorem isStencilNeighbor_def {nx ny nz : ℕ} (p q : Fin nx × Fin ny × Fin nz) :
    isStencilNeighbor p q ↔ |(q.1 : ℤ) - (p.1 : ℤ)| ≤ 1 ∧
      |(q.2.1 : ℤ) - (p.2.1 : ℤ)| ≤ 1 ∧ |(q.2.2 : ℤ) - (p.2.2 : ℤ)| ≤ 1 := Iff.rfl
/-- Decidable stencil adjacency relation. -/
instance {nx ny nz : ℕ} : DecidableRel (@isStencilNeighbor nx ny nz) :=
  fun p q ↦ decidable_of_iff' _ (isStencilNeighbor_def p q)
theorem isStencilNeighbor_comm {nx ny nz : ℕ} {p q : Fin nx × Fin ny × Fin nz} :
    isStencilNeighbor p q ↔ isStencilNeighbor q p := by
  simp only [isStencilNeighbor_def, abs_sub_comm]

/-- Forward `z`-axis stencil neighbor predicate `(0, 0, +1)` from `p` to `q`. -/
def isForwardZNeighbor {nx ny nz : ℕ} (p q : Fin nx × Fin ny × Fin nz) : Prop :=
  q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ (q.2.2 : ℤ) = (p.2.2 : ℤ) + 1
theorem isForwardZNeighbor_def {nx ny nz : ℕ} (p q : Fin nx × Fin ny × Fin nz) :
    isForwardZNeighbor p q ↔ q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ (q.2.2 : ℤ) = (p.2.2 : ℤ) + 1 := Iff.rfl
/-- Decidable forward `z`-neighbor relation. -/
instance {nx ny nz : ℕ} : DecidableRel (@isForwardZNeighbor nx ny nz) :=
  fun p q ↦ decidable_of_iff' _ (isForwardZNeighbor_def p q)

/-- Backward `z`-axis stencil neighbor predicate `(0, 0, -1)` from `p` to `q`. -/
def isBackwardZNeighbor {nx ny nz : ℕ} (p q : Fin nx × Fin ny × Fin nz) : Prop :=
  q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ (q.2.2 : ℤ) + 1 = (p.2.2 : ℤ)
theorem isBackwardZNeighbor_def {nx ny nz : ℕ} (p q : Fin nx × Fin ny × Fin nz) :
    isBackwardZNeighbor p q ↔ q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ (q.2.2 : ℤ) + 1 = (p.2.2 : ℤ) :=
  Iff.rfl
/-- Decidable backward `z`-neighbor relation. -/
instance {nx ny nz : ℕ} : DecidableRel (@isBackwardZNeighbor nx ny nz) :=
  fun p q ↦ decidable_of_iff' _ (isBackwardZNeighbor_def p q)

/-- Transpose duality between forward and backward `z`-axis neighbors. -/
theorem isForwardZNeighbor_comm_iff_backward {nx ny nz : ℕ} (p q : Fin nx × Fin ny × Fin nz) :
    isForwardZNeighbor p q ↔ isBackwardZNeighbor q p := by
  simp only [isForwardZNeighbor_def, isBackwardZNeighbor_def]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1.symm, h2.symm, h3.symm⟩

private lemma isForwardZNeighbor_ne {nx ny nz : ℕ} {p q : Fin nx × Fin ny × Fin nz}
    (h : isForwardZNeighbor p q) : p ≠ q := by rintro rfl; rw [isForwardZNeighbor_def] at h; omega
private lemma isBackwardZNeighbor_ne {nx ny nz : ℕ} {p q : Fin nx × Fin ny × Fin nz}
    (h : isBackwardZNeighbor p q) : p ≠ q := by rintro rfl; rw [isBackwardZNeighbor_def] at h; omega
private lemma isForwardZNeighbor_isStencilNeighbor {nx ny nz : ℕ}
    {p q : Fin nx × Fin ny × Fin nz} (h : isForwardZNeighbor p q) : isStencilNeighbor p q := by
  rw [isForwardZNeighbor_def] at h; rw [isStencilNeighbor_def]; rcases h with ⟨h1, h2, h3⟩
  simp [h1, h2, h3]
private lemma isBackwardZNeighbor_isStencilNeighbor {nx ny nz : ℕ}
    {p q : Fin nx × Fin ny × Fin nz} (h : isBackwardZNeighbor p q) : isStencilNeighbor p q := by
  rw [isBackwardZNeighbor_def] at h; rw [isStencilNeighbor_def]; rcases h with ⟨h1, h2, h3⟩
  have hz : (q.2.2 : ℤ) - (p.2.2 : ℤ) = -1 := by omega
  simp [h1, h2, hz]
private lemma not_isForwardZNeighbor_and_isBackwardZNeighbor {nx ny nz : ℕ}
    {p q : Fin nx × Fin ny × Fin nz} : ¬ (isForwardZNeighbor p q ∧ isBackwardZNeighbor p q) := by
  rintro ⟨hf, hb⟩; rw [isForwardZNeighbor_def] at hf; rw [isBackwardZNeighbor_def] at hb; omega

/-- Boundary predicate for a grid point lying on at least one of the six faces of the box. -/
def isBoundaryGridNode {nx ny nz : ℕ} (p : Fin nx × Fin ny × Fin nz) : Prop :=
  (p.1 : ℕ) = 0 ∨ (p.1 : ℕ) + 1 = nx ∨ (p.2.1 : ℕ) = 0 ∨
    (p.2.1 : ℕ) + 1 = ny ∨ (p.2.2 : ℕ) = 0 ∨ (p.2.2 : ℕ) + 1 = nz
theorem isBoundaryGridNode_def {nx ny nz : ℕ} (p : Fin nx × Fin ny × Fin nz) :
    isBoundaryGridNode p ↔ (p.1 : ℕ) = 0 ∨ (p.1 : ℕ) + 1 = nx ∨ (p.2.1 : ℕ) = 0 ∨
      (p.2.1 : ℕ) + 1 = ny ∨ (p.2.2 : ℕ) = 0 ∨ (p.2.2 : ℕ) + 1 = nz := Iff.rfl
/-- Every node of `Fin 2 × Fin 2 × Fin 2` is a boundary node. -/
theorem isBoundaryGridNode_two (p : Fin 2 × Fin 2 × Fin 2) : isBoundaryGridNode p := by
  rw [isBoundaryGridNode_def]; omega

/-- The 27-point HPCG stencil matrix on `Fin nx × Fin ny × Fin nz`. -/
def hpcgStencilMatrix (nx ny nz : ℕ) :
    Matrix (Fin nx × Fin ny × Fin nz) (Fin nx × Fin ny × Fin nz) ℝ :=
  Matrix.of fun p q ↦ if p = q then 26 else if isStencilNeighbor p q then -1 else 0
theorem hpcgStencilMatrix_def (nx ny nz : ℕ) :
    hpcgStencilMatrix nx ny nz =
      Matrix.of fun p q ↦ if p = q then 26 else if isStencilNeighbor p q then -1 else 0 := rfl
@[simp, grind =] theorem hpcgStencilMatrix_apply (nx ny nz : ℕ) (p q : Fin nx × Fin ny × Fin nz) :
    hpcgStencilMatrix nx ny nz p q =
      if p = q then 26 else if isStencilNeighbor p q then -1 else 0 := rfl
theorem hpcgStencilMatrix_diag (nx ny nz : ℕ) (p : Fin nx × Fin ny × Fin nz) :
    hpcgStencilMatrix nx ny nz p p = 26 := by simp
/-- Symmetry of the HPCG 27-point stencil matrix: `Aᵀ = A`. -/
theorem hpcgStencilMatrix_isSymm (nx ny nz : ℕ) : (hpcgStencilMatrix nx ny nz).IsSymm := by
  ext p q; rw [Matrix.transpose_apply, hpcgStencilMatrix_apply, hpcgStencilMatrix_apply]
  simp only [eq_comm, isStencilNeighbor_comm]

/-- The HPGMP 27-point nonsymmetric stencil matrix on `Fin nx × Fin ny × Fin nz`. -/
def hpgmpStencilMatrix (nx ny nz : ℕ) (β : ℝ) :
    Matrix (Fin nx × Fin ny × Fin nz) (Fin nx × Fin ny × Fin nz) ℝ :=
  Matrix.of fun p q ↦
    if p = q then 26 else if isForwardZNeighbor p q then -1 + β
    else if isBackwardZNeighbor p q then -1 - β else if isStencilNeighbor p q then -1 else 0
theorem hpgmpStencilMatrix_def (nx ny nz : ℕ) (β : ℝ) :
    hpgmpStencilMatrix nx ny nz β = Matrix.of fun p q ↦
      if p = q then 26 else if isForwardZNeighbor p q then -1 + β
      else if isBackwardZNeighbor p q then -1 - β
      else if isStencilNeighbor p q then -1 else 0 := rfl
@[simp, grind =] theorem hpgmpStencilMatrix_apply (nx ny nz : ℕ) (β : ℝ)
    (p q : Fin nx × Fin ny × Fin nz) : hpgmpStencilMatrix nx ny nz β p q =
      if p = q then 26 else if isForwardZNeighbor p q then -1 + β
      else if isBackwardZNeighbor p q then -1 - β
      else if isStencilNeighbor p q then -1 else 0 := rfl
theorem hpgmpStencilMatrix_diag (nx ny nz : ℕ) (β : ℝ)
    (p : Fin nx × Fin ny × Fin nz) : hpgmpStencilMatrix nx ny nz β p p = 26 := by simp
@[simp, grind =] theorem hpgmpStencilMatrix_zero (nx ny nz : ℕ) :
    hpgmpStencilMatrix nx ny nz 0 = hpcgStencilMatrix nx ny nz := by
  ext p q; by_cases hpq : p = q
  · simp [hpq]
  · by_cases hf : isForwardZNeighbor p q
    · simp [hpq, hf, isForwardZNeighbor_isStencilNeighbor hf]
    · by_cases hb : isBackwardZNeighbor p q
      · simp [hpq, hf, hb, isBackwardZNeighbor_isStencilNeighbor hb]
      · by_cases hsn : isStencilNeighbor p q <;> simp [hpq, hf, hb, hsn]

private def stencilOffsetsZ (lo hi : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-1 : ℤ) 1 ×ˢ (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc lo hi)).erase (0, 0, 0)
private lemma mem_stencilOffsetsZ_iff {lo hi : ℤ} {d : ℤ × ℤ × ℤ} :
    d ∈ stencilOffsetsZ lo hi ↔ d ≠ (0, 0, 0) ∧ -1 ≤ d.1 ∧ d.1 ≤ 1 ∧
      -1 ≤ d.2.1 ∧ d.2.1 ≤ 1 ∧ lo ≤ d.2.2 ∧ d.2.2 ≤ hi := by
  simp only [stencilOffsetsZ, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, ne_eq]; tauto
private lemma stencilOffsetsZ_all_card : (stencilOffsetsZ (-1) 1).card = 26 := by decide
private lemma stencilOffsetsZ_top_card : (stencilOffsetsZ 0 1).card = 17 := by decide
private lemma stencilOffsetsZ_bot_card : (stencilOffsetsZ (-1) 0).card = 17 := by decide

private def stencilOffset {nx ny nz : ℕ} (p q : Fin nx × Fin ny × Fin nz) : ℤ × ℤ × ℤ :=
  ((q.1 : ℤ) - (p.1 : ℤ), (q.2.1 : ℤ) - (p.2.1 : ℤ), (q.2.2 : ℤ) - (p.2.2 : ℤ))
private lemma stencilOffset_inj {nx ny nz : ℕ} (p : Fin nx × Fin ny × Fin nz) :
    Function.Injective (stencilOffset p) := fun a b hab ↦ by
  rcases Prod.mk.inj hab with ⟨h1, h23⟩; rcases Prod.mk.inj h23 with ⟨h2, h3⟩; ext <;> omega

private def stencilNbrFinset {nx ny nz : ℕ} (p : Fin nx × Fin ny × Fin nz) :
    Finset (Fin nx × Fin ny × Fin nz) := (Finset.univ.erase p).filter (isStencilNeighbor p)
private lemma stencilOffset_bounds {nx ny nz : ℕ} {p q : Fin nx × Fin ny × Fin nz}
    (hq : q ∈ stencilNbrFinset p) : -1 ≤ (stencilOffset p q).1 ∧ (stencilOffset p q).1 ≤ 1 ∧
    -1 ≤ (stencilOffset p q).2.1 ∧ (stencilOffset p q).2.1 ≤ 1 ∧ -1 ≤ (stencilOffset p q).2.2 ∧
    (stencilOffset p q).2.2 ≤ 1 ∧ stencilOffset p q ≠ (0, 0, 0) := by
  simp only [stencilNbrFinset, Finset.mem_filter, Finset.mem_erase] at hq
  rw [isStencilNeighbor_def] at hq; rcases hq with ⟨⟨hne, _⟩, hx, hy, hz⟩; rw [abs_le] at hx hy hz
  refine ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, fun h0 ↦
    hne (stencilOffset_inj p (by simpa [stencilOffset] using h0))⟩
private lemma stencilOffset_mem_offsetsZ {nx ny nz : ℕ} {p q : Fin nx × Fin ny × Fin nz}
    {lo hi : ℤ} (hq : q ∈ stencilNbrFinset p)
    (hz : lo ≤ (stencilOffset p q).2.2 ∧ (stencilOffset p q).2.2 ≤ hi) :
    stencilOffset p q ∈ stencilOffsetsZ lo hi := by
  obtain ⟨hx1, hx2, hy1, hy2, _, _, hne⟩ := stencilOffset_bounds hq
  exact mem_stencilOffsetsZ_iff.mpr ⟨hne, hx1, hx2, hy1, hy2, hz.1, hz.2⟩
private lemma stencilOffset_mem_all {nx ny nz : ℕ} {p q : Fin nx × Fin ny × Fin nz}
    (hq : q ∈ stencilNbrFinset p) : stencilOffset p q ∈ stencilOffsetsZ (-1) 1 :=
  stencilOffset_mem_offsetsZ hq
    ⟨(stencilOffset_bounds hq).2.2.2.2.1, (stencilOffset_bounds hq).2.2.2.2.2.1⟩

private lemma hpcg_offDiagRowSum_eq_card {nx ny nz : ℕ} (p : Fin nx × Fin ny × Fin nz) :
    (hpcgStencilMatrix nx ny nz).offDiagRowSum p = ((stencilNbrFinset p).card : ℝ) := by
  rw [Matrix.offDiagRowSum_def, stencilNbrFinset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hne : p ≠ q := (Finset.mem_erase.mp hq).1.symm
  by_cases hnbr : isStencilNeighbor p q <;> simp [hne, hnbr]
private lemma hpcg_mulVec_one_eq_sub_card {nx ny nz : ℕ} (p : Fin nx × Fin ny × Fin nz) :
    (hpcgStencilMatrix nx ny nz *ᵥ 1) p = 26 - ((stencilNbrFinset p).card : ℝ) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
  have hp : hpcgStencilMatrix nx ny nz p p * (1 : Fin nx × Fin ny × Fin nz → ℝ) p = 26 := by simp
  have hoff : ∑ q ∈ Finset.univ.erase p,
      hpcgStencilMatrix nx ny nz p q * (1 : Fin nx × Fin ny × Fin nz → ℝ) q =
      -((stencilNbrFinset p).card : ℝ) := by
    rw [stencilNbrFinset, Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hne : p ≠ q := (Finset.mem_erase.mp hq).1.symm
    by_cases hnbr : isStencilNeighbor p q <;> simp [hne, hnbr]
  rw [hp, hoff, sub_eq_add_neg]
private lemma card_stencilNbrFinset_le {nx ny nz : ℕ} (p : Fin nx × Fin ny × Fin nz) :
    (stencilNbrFinset p).card ≤ 26 := by
  simpa [stencilOffsetsZ_all_card] using Finset.card_le_card_of_injOn (stencilOffset p)
    (fun _ hq ↦ stencilOffset_mem_all hq) (fun _ _ _ _ h ↦ stencilOffset_inj p h)
private lemma card_stencilNbrFinset_lt_of_isBoundary {nx ny nz : ℕ}
    {p : Fin nx × Fin ny × Fin nz} (hp : isBoundaryGridNode p) :
    (stencilNbrFinset p).card < 26 := by
  have hex : ∃ d₀ ∈ stencilOffsetsZ (-1) 1, ∀ q ∈ stencilNbrFinset p, stencilOffset p q ≠ d₀ := by
    rw [isBoundaryGridNode_def] at hp; rcases hp with h | h | h | h | h | h
    · exact ⟨(-1, 0, 0), by decide, fun q _ hq ↦ by
        have := congr_arg Prod.fst hq; dsimp [stencilOffset] at this; omega⟩
    · exact ⟨(1, 0, 0), by decide, fun q _ hq ↦ by
        have := congr_arg Prod.fst hq; have := q.1.isLt; dsimp [stencilOffset] at *; omega⟩
    · exact ⟨(0, -1, 0), by decide, fun q _ hq ↦ by
        have := congr_arg (fun t ↦ t.2.1) hq; dsimp [stencilOffset] at this; omega⟩
    · exact ⟨(0, 1, 0), by decide, fun q _ hq ↦ by
        have := congr_arg (fun t ↦ t.2.1) hq; have := q.2.1.isLt; dsimp [stencilOffset] at *; omega⟩
    · exact ⟨(0, 0, -1), by decide, fun q _ hq ↦ by
        have := congr_arg (fun t ↦ t.2.2) hq; dsimp [stencilOffset] at this; omega⟩
    · exact ⟨(0, 0, 1), by decide, fun q _ hq ↦ by
        have := congr_arg (fun t ↦ t.2.2) hq; have := q.2.2.isLt; dsimp [stencilOffset] at *; omega⟩
  obtain ⟨d₀, hd₀_mem, hd₀_miss⟩ := hex
  have hle := Finset.card_le_card_of_injOn (stencilOffset p)
    (fun q hq ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hd₀_miss q hq, stencilOffset_mem_all hq⟩))
    (fun _ _ _ _ h ↦ stencilOffset_inj p h)
  rw [Finset.card_erase_of_mem hd₀_mem, stencilOffsetsZ_all_card] at hle; omega

/-- Every row of `hpcgStencilMatrix` has off-diagonal `ℓ₁` sum at most `26`. -/
theorem hpcgStencilMatrix_offDiagRowSum_le (nx ny nz : ℕ) (p : Fin nx × Fin ny × Fin nz) :
    (hpcgStencilMatrix nx ny nz).offDiagRowSum p ≤ 26 := by
  rw [hpcg_offDiagRowSum_eq_card]; exact_mod_cast card_stencilNbrFinset_le p
/-- `hpcgStencilMatrix` is weakly row diagonally dominant for all grid dimensions `nx, ny, nz`. -/
theorem hpcgStencilMatrix_isRowDiagDominant (nx ny nz : ℕ) :
    (hpcgStencilMatrix nx ny nz).IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]; intro p
  rw [hpcgStencilMatrix_diag, Real.norm_of_nonneg (by norm_num)]
  exact hpcgStencilMatrix_offDiagRowSum_le nx ny nz p
/-- Every row sum of `hpcgStencilMatrix` is nonnegative. -/
theorem hpcgStencilMatrix_mulVec_one_nonneg (nx ny nz : ℕ) (p : Fin nx × Fin ny × Fin nz) :
    0 ≤ (hpcgStencilMatrix nx ny nz *ᵥ 1) p := by
  rw [hpcg_mulVec_one_eq_sub_card, sub_nonneg]; exact_mod_cast card_stencilNbrFinset_le p
/-- At every boundary grid node, `hpcgStencilMatrix` has off-diagonal `ℓ₁` sum `< 26`. -/
theorem hpcgStencilMatrix_offDiagRowSum_lt_of_isBoundary {nx ny nz : ℕ}
    {p : Fin nx × Fin ny × Fin nz} (hp : isBoundaryGridNode p) :
    (hpcgStencilMatrix nx ny nz).offDiagRowSum p < 26 := by
  rw [hpcg_offDiagRowSum_eq_card]; exact_mod_cast card_stencilNbrFinset_lt_of_isBoundary hp
/-- At every boundary grid node, `hpcgStencilMatrix` has strictly positive row sum. -/
theorem hpcgStencilMatrix_mulVec_one_pos_of_isBoundary {nx ny nz : ℕ}
    {p : Fin nx × Fin ny × Fin nz} (hp : isBoundaryGridNode p) :
    0 < (hpcgStencilMatrix nx ny nz *ᵥ 1) p := by
  rw [hpcg_mulVec_one_eq_sub_card, sub_pos]
  exact_mod_cast card_stencilNbrFinset_lt_of_isBoundary hp
/-- On `Fin 2 × Fin 2 × Fin 2`, `hpcgStencilMatrix 2 2 2` is strictly row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_hpcgStencilMatrix_two :
    (hpcgStencilMatrix 2 2 2).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]; intro p
  rw [hpcgStencilMatrix_diag, Real.norm_of_nonneg (by norm_num)]
  exact hpcgStencilMatrix_offDiagRowSum_lt_of_isBoundary (isBoundaryGridNode_two p)
/-- On `Fin 2 × Fin 2 × Fin 2`, `hpcgStencilMatrix 2 2 2` is invertible (`IsUnit`) and positive
definite (`PosDef`). -/
theorem isUnit_and_posDef_hpcgStencilMatrix_two :
    IsUnit (hpcgStencilMatrix 2 2 2) ∧ (hpcgStencilMatrix 2 2 2).PosDef := by
  have hdom := isStrictlyRowDiagDominant_hpcgStencilMatrix_two
  have hH : (hpcgStencilMatrix 2 2 2).IsHermitian := by
    ext p q; simpa [Matrix.conjTranspose_apply] using
      (congr_fun (congr_fun (hpcgStencilMatrix_isSymm 2 2 2).eq q) p).symm
  exact ⟨hdom.isUnit, hH.posDef_of_isStrictlyRowDiagDominant (fun p ↦ by simp) hdom⟩
/-- On `Fin 2 × Fin 2 × Fin 2`, `hpcgStencilMatrix 2 2 2` is invertible (`IsUnit`). -/
theorem isUnit_hpcgStencilMatrix_two : IsUnit (hpcgStencilMatrix 2 2 2) :=
  isUnit_and_posDef_hpcgStencilMatrix_two.1

private lemma offDiagAdj_hpcg_step_x {nx ny nz : ℕ} (k : ℕ) (hk : k + 1 < nx)
    (iy : Fin ny) (iz : Fin nz) :
    (hpcgStencilMatrix nx ny nz).OffDiagAdj ((⟨k + 1, hk⟩, iy, iz) : Fin nx × Fin ny × Fin nz)
      ((⟨k, Nat.lt_of_succ_lt hk⟩, iy, iz) : Fin nx × Fin ny × Fin nz) := by
  rw [Matrix.offDiagAdj_iff]
  have hne : ((⟨k + 1, hk⟩, iy, iz) : Fin nx × Fin ny × Fin nz) ≠
      ((⟨k, Nat.lt_of_succ_lt hk⟩, iy, iz) : Fin nx × Fin ny × Fin nz) := by
    intro h; have := congr_arg (fun t ↦ (t.1 : ℕ)) h; simp at this
  have hnbr : isStencilNeighbor ((⟨k + 1, hk⟩, iy, iz) : Fin nx × Fin ny × Fin nz)
      ((⟨k, Nat.lt_of_succ_lt hk⟩, iy, iz) : Fin nx × Fin ny × Fin nz) := by
    rw [isStencilNeighbor_def]; simp
  exact ⟨hne, by simp [hne, hnbr]⟩

/-- General invertibility of `hpcgStencilMatrix nx ny nz` for all grid sizes `nx, ny, nz` via
Taussky's irreducible diagonal dominance theorem. -/
theorem isUnit_hpcgStencilMatrix (nx ny nz : ℕ) : IsUnit (hpcgStencilMatrix nx ny nz) := by
  refine Matrix.isUnit_of_isRowDiagDominant_of_reachable
    (hpcgStencilMatrix_isRowDiagDominant nx ny nz) fun p ↦ ?_
  rcases p with ⟨⟨k, hk⟩, iy, iz⟩
  have hwalk : ∀ m (hm : m < nx),
      Relation.ReflTransGen (hpcgStencilMatrix nx ny nz).OffDiagAdj
        (⟨m, hm⟩, iy, iz) (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hm⟩, iy, iz) := by
    intro m; induction m with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ r ih => intro hr; exact .head (offDiagAdj_hpcg_step_x r hr iy iz) (ih _)
  refine ⟨(⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k) hk⟩, iy, iz), hwalk k hk, ?_⟩
  rw [hpcgStencilMatrix_diag, Real.norm_of_nonneg (by norm_num)]
  exact hpcgStencilMatrix_offDiagRowSum_lt_of_isBoundary
    ((isBoundaryGridNode_def _).mpr (Or.inl rfl))

private lemma sum_ite_eq_of_unique {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (c : ℝ) (huniq : ∃ a, ∀ q, P q ↔ q = a) : (∑ q : α, if P q then c else 0) = c := by
  obtain ⟨a, ha⟩ := huniq
  rw [Finset.sum_eq_single a]
  · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ((ha a).mpr rfl))
  · exact fun q _ hne ↦ ite_eq_right_iff.mpr fun hq ↦ False.elim (hne ((ha q).mp hq))
  · exact fun h ↦ False.elim (h (Finset.mem_univ a))
private lemma sum_if_forwardZNeighbor {nx ny nz : ℕ} (p : Fin nx × Fin ny × Fin nz) (c : ℝ) :
    (∑ q : Fin nx × Fin ny × Fin nz, if isForwardZNeighbor p q then c else 0) =
      if (p.2.2 : ℕ) + 1 < nz then c else 0 := by
  by_cases hlt : (p.2.2 : ℕ) + 1 < nz
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
    refine sum_ite_eq_of_unique _ c ⟨(p.1, p.2.1, ⟨(p.2.2 : ℕ) + 1, hlt⟩), fun q ↦ ?_⟩
    rw [isForwardZNeighbor_def]; refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun hq ↦ ?_⟩
    · exact Prod.ext h1 (Prod.ext h2 (Fin.ext (by dsimp; omega)))
    · subst hq; exact ⟨rfl, rfl, by simp⟩
  · have hnone : ∀ q, ¬ isForwardZNeighbor p q := fun q hf ↦ by
      rw [isForwardZNeighbor_def] at hf; have hqlt : (q.2.2 : ℕ) < nz := q.2.2.isLt; omega
    simp [hlt, hnone]
private lemma sum_if_backwardZNeighbor {nx ny nz : ℕ} (p : Fin nx × Fin ny × Fin nz) (c : ℝ) :
    (∑ q : Fin nx × Fin ny × Fin nz, if isBackwardZNeighbor p q then c else 0) =
      if 0 < (p.2.2 : ℕ) then c else 0 := by
  by_cases hpos : 0 < (p.2.2 : ℕ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpos))]
    refine sum_ite_eq_of_unique _ c ⟨(p.1, p.2.1, ⟨(p.2.2 : ℕ) - 1, by omega⟩), fun q ↦ ?_⟩
    rw [isBackwardZNeighbor_def]; refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun hq ↦ ?_⟩
    · exact Prod.ext h1 (Prod.ext h2 (Fin.ext (by dsimp; omega)))
    · subst hq; exact ⟨rfl, rfl, by simp; omega⟩
  · have hnone : ∀ q, ¬ isBackwardZNeighbor p q := fun q hb ↦ by
      rw [isBackwardZNeighbor_def] at hb; omega
    simp [hpos, hnone]
/-- Exact row-sum discrepancy between `hpgmpStencilMatrix nx ny nz β` and
`hpcgStencilMatrix nx ny nz`. -/
theorem hpgmpStencilMatrix_mulVec_one_sub (nx ny nz : ℕ) (β : ℝ) (p : Fin nx × Fin ny × Fin nz) :
    (hpgmpStencilMatrix nx ny nz β *ᵥ 1) p - (hpcgStencilMatrix nx ny nz *ᵥ 1) p =
      (if (p.2.2 : ℕ) + 1 < nz then β else 0) - (if 0 < (p.2.2 : ℕ) then β else 0) := by
  rw [show (hpgmpStencilMatrix nx ny nz β *ᵥ 1) p - (hpcgStencilMatrix nx ny nz *ᵥ 1) p =
      ∑ q, (hpgmpStencilMatrix nx ny nz β p q - hpcgStencilMatrix nx ny nz p q) by
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, ← Finset.sum_sub_distrib]]
  rw [Finset.sum_congr rfl (g := fun q ↦
    (if isForwardZNeighbor p q then β else 0) - (if isBackwardZNeighbor p q then β else 0))
    fun q _ ↦ by
      by_cases hpq : p = q
      · subst hpq; have hnf : ¬ isForwardZNeighbor p p := fun h ↦ isForwardZNeighbor_ne h rfl
        have hnb : ¬ isBackwardZNeighbor p p := fun h ↦ isBackwardZNeighbor_ne h rfl
        simp [hnf, hnb]
      · by_cases hf : isForwardZNeighbor p q
        · have hnb : ¬ isBackwardZNeighbor p q :=
            fun hb ↦ not_isForwardZNeighbor_and_isBackwardZNeighbor ⟨hf, hb⟩
          simp [hpq, hf, hnb, isForwardZNeighbor_isStencilNeighbor hf]
        · by_cases hb : isBackwardZNeighbor p q
          · simp [hpq, hf, hb, isBackwardZNeighbor_isStencilNeighbor hb]; ring
          · by_cases hsn : isStencilNeighbor p q <;> simp [hpq, hf, hb, hsn]]
  rw [Finset.sum_sub_distrib, sum_if_forwardZNeighbor, sum_if_backwardZNeighbor]
/-- **Interior `z`-node exact row-sum preservation**: at every node with `0 < p.z` and
`p.z + 1 < nz`, `hpgmpStencilMatrix` and `hpcgStencilMatrix` have identical row sums. -/
theorem hpgmpStencilMatrix_mulVec_one_eq_of_interior_z {nx ny nz : ℕ} (β : ℝ)
    {p : Fin nx × Fin ny × Fin nz} (hlo : 0 < (p.2.2 : ℕ)) (hhi : (p.2.2 : ℕ) + 1 < nz) :
    (hpgmpStencilMatrix nx ny nz β *ᵥ 1) p = (hpcgStencilMatrix nx ny nz *ᵥ 1) p := by
  have h := hpgmpStencilMatrix_mulVec_one_sub nx ny nz β p
  simp only [hlo, hhi, ↓reduceIte, sub_self] at h; exact sub_eq_zero.mp h
/-- **Total entry-sum preservation**: summing all row sums over the 3D grid agrees identically
between `hpgmpStencilMatrix nx ny nz β` and `hpcgStencilMatrix nx ny nz`. -/
theorem sum_hpgmpStencilMatrix_mulVec_one_eq (nx ny nz : ℕ) (β : ℝ) :
    ∑ p : Fin nx × Fin ny × Fin nz, (hpgmpStencilMatrix nx ny nz β *ᵥ 1) p =
      ∑ p : Fin nx × Fin ny × Fin nz, (hpcgStencilMatrix nx ny nz *ᵥ 1) p := by
  refine sub_eq_zero.mp ?_; rw [← Finset.sum_sub_distrib]
  simp_rw [hpgmpStencilMatrix_mulVec_one_sub, Finset.sum_sub_distrib]; refine sub_eq_zero.mpr ?_
  cases nz with
  | zero => have hEmpty : IsEmpty (Fin nx × Fin ny × Fin 0) := inferInstance; simp
  | succ k =>
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]; simp [Fin.val_castSucc]
/-- Boundary row-sum shift when `1 ≤ nx`, `1 ≤ ny`, `2 ≤ nz`, and `β ≠ 0`. -/
theorem hpgmpStencilMatrix_mulVec_one_ne_of_boundary {nx ny nz : ℕ}
    (hx : 1 ≤ nx) (hy : 1 ≤ ny) (hz : 2 ≤ nz) {β : ℝ} (hβ : β ≠ 0) :
    hpgmpStencilMatrix nx ny nz β *ᵥ 1 ≠ hpcgStencilMatrix nx ny nz *ᵥ 1 := by
  intro heq; let p₀ : Fin nx × Fin ny × Fin nz := (⟨0, hx⟩, ⟨0, hy⟩, ⟨0, by omega⟩)
  have h := hpgmpStencilMatrix_mulVec_one_sub nx ny nz β p₀
  have hp0 : (hpgmpStencilMatrix nx ny nz β *ᵥ 1) p₀ = (hpcgStencilMatrix nx ny nz *ᵥ 1) p₀ :=
    congr_fun heq p₀
  have h1 : (p₀.2.2 : ℕ) + 1 < nz := by simp [p₀]; omega
  have h2 : ¬ 0 < (p₀.2.2 : ℕ) := by simp [p₀]
  simp [hp0, h1, h2] at h; exact hβ h.symm
/-- **Symmetry characterization of `hpgmpStencilMatrix`**: when `2 ≤ nz`, `1 ≤ nx`, and `1 ≤ ny`,
`hpgmpStencilMatrix nx ny nz β` is symmetric if and only if `β = 0`. -/
theorem hpgmpStencilMatrix_isSymm_iff {nx ny nz : ℕ} (hx : 1 ≤ nx) (hy : 1 ≤ ny) (hz : 2 ≤ nz)
    (β : ℝ) : (hpgmpStencilMatrix nx ny nz β).IsSymm ↔ β = 0 := by
  refine ⟨fun hsym ↦ ?_, fun h0 ↦ ?_⟩
  · let p : Fin nx × Fin ny × Fin nz := (⟨0, hx⟩, ⟨0, hy⟩, ⟨0, by omega⟩)
    let q : Fin nx × Fin ny × Fin nz := (⟨0, hx⟩, ⟨0, hy⟩, ⟨1, hz⟩)
    have hpq : p ≠ q := by
      intro h; have := congr_arg (fun t ↦ (t.2.2 : ℕ)) h; simp [p, q] at this
    have hf : isForwardZNeighbor p q := by rw [isForwardZNeighbor_def]; simp [p, q]
    have hb : isBackwardZNeighbor q p := (isForwardZNeighbor_comm_iff_backward p q).mp hf
    have hnf : ¬ isForwardZNeighbor q p :=
      fun hf' ↦ not_isForwardZNeighbor_and_isBackwardZNeighbor ⟨hf', hb⟩
    have hT := congr_fun (congr_fun hsym.eq q) p
    rw [Matrix.transpose_apply, show hpgmpStencilMatrix nx ny nz β p q = -1 + β by simp [hpq, hf],
      show hpgmpStencilMatrix nx ny nz β q p = -1 - β by simp [hpq.symm, hnf, hb]] at hT
    linarith
  · subst h0; rw [hpgmpStencilMatrix_zero]; exact hpcgStencilMatrix_isSymm nx ny nz

private lemma hpgmp_offDiagRowSum_eq {nx ny nz : ℕ} {β : ℝ} (hβ : |β| ≤ 1)
    (p : Fin nx × Fin ny × Fin nz) : (hpgmpStencilMatrix nx ny nz β).offDiagRowSum p =
      (hpcgStencilMatrix nx ny nz).offDiagRowSum p +
        (if (p.2.2 : ℕ) + 1 < nz then -β else 0) + (if 0 < (p.2.2 : ℕ) then β else 0) := by
  have hβlo : -1 ≤ β := (abs_le.mp hβ).1; have hβhi : β ≤ 1 := (abs_le.mp hβ).2
  have hdiff : (hpgmpStencilMatrix nx ny nz β).offDiagRowSum p -
      (hpcgStencilMatrix nx ny nz).offDiagRowSum p =
      (∑ q, if isForwardZNeighbor p q then -β else 0) +
        ∑ q, if isBackwardZNeighbor p q then β else 0 := by
    rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (g := fun q ↦
        (if isForwardZNeighbor p q then -β else 0) + (if isBackwardZNeighbor p q then β else 0))
        fun q hq ↦ by
          have hne : p ≠ q := (Finset.mem_erase.mp hq).1.symm
          by_cases hf : isForwardZNeighbor p q
          · have hnb : ¬ isBackwardZNeighbor p q :=
              fun hb ↦ not_isForwardZNeighbor_and_isBackwardZNeighbor ⟨hf, hb⟩
            simp only [hpgmpStencilMatrix_apply, hpcgStencilMatrix_apply, hne, ↓reduceIte, hf, hnb,
              isForwardZNeighbor_isStencilNeighbor hf,
              Real.norm_of_nonpos (by linarith : -1 + β ≤ 0),
              Real.norm_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]; ring
          · by_cases hb : isBackwardZNeighbor p q
            · simp only [hpgmpStencilMatrix_apply, hpcgStencilMatrix_apply, hne, ↓reduceIte, hf,
                hb, isBackwardZNeighbor_isStencilNeighbor hb,
                Real.norm_of_nonpos (by linarith : -1 - β ≤ 0),
                Real.norm_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]; ring
            · by_cases hsn : isStencilNeighbor p q <;> simp [hne, hf, hb, hsn],
      Finset.sum_add_distrib]
    have hnf : ¬ isForwardZNeighbor p p := fun h ↦ isForwardZNeighbor_ne h rfl
    have hnb : ¬ isBackwardZNeighbor p p := fun h ↦ isBackwardZNeighbor_ne h rfl
    congr 1 <;> rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)] <;> simp [hnf, hnb]
  rw [sum_if_forwardZNeighbor, sum_if_backwardZNeighbor] at hdiff; linarith
private lemma hpgmp_offDiagRowSum_lt_of_z_boundary {nx ny nz : ℕ} {β : ℝ} (hβ : |β| ≤ 1)
    {p : Fin nx × Fin ny × Fin nz} (hzb : (p.2.2 : ℕ) = 0 ∨ (p.2.2 : ℕ) + 1 = nz) :
    (hpgmpStencilMatrix nx ny nz β).offDiagRowSum p < 26 := by
  rw [hpgmp_offDiagRowSum_eq hβ p]
  have hβlo : -1 ≤ β := (abs_le.mp hβ).1; have hβhi : β ≤ 1 := (abs_le.mp hβ).2
  have hhalf : ∀ lo hi : ℤ, (∀ q ∈ stencilNbrFinset p,
      lo ≤ (stencilOffset p q).2.2 ∧ (stencilOffset p q).2.2 ≤ hi) →
      (stencilNbrFinset p).card ≤ (stencilOffsetsZ lo hi).card := fun lo hi hb ↦
    Finset.card_le_card_of_injOn (stencilOffset p)
      (fun q hq ↦ Finset.mem_coe.mpr (stencilOffset_mem_offsetsZ hq (hb q hq)))
      (fun _ _ _ _ h ↦ stencilOffset_inj p h)
  have hz_card : (stencilNbrFinset p).card ≤ 17 := by
    rcases hzb with h0 | htop
    · rw [← stencilOffsetsZ_top_card]; exact hhalf 0 1 fun q hq ↦
        ⟨by dsimp [stencilOffset]; omega, (stencilOffset_bounds hq).2.2.2.2.2.1⟩
    · rw [← stencilOffsetsZ_bot_card]; refine hhalf (-1) 0 fun q hq ↦
        ⟨(stencilOffset_bounds hq).2.2.2.2.1, ?_⟩
      have := q.2.2.isLt; dsimp [stencilOffset]; omega
  have hcard_real : (hpcgStencilMatrix nx ny nz).offDiagRowSum p ≤ 17 := by
    rw [hpcg_offDiagRowSum_eq_card]; exact_mod_cast hz_card
  rcases hzb with h0 | htop
  · simp only [show ¬ 0 < (p.2.2 : ℕ) by omega, ↓reduceIte, add_zero]; split_ifs <;> linarith
  · simp only [show ¬ (p.2.2 : ℕ) + 1 < nz by omega, ↓reduceIte, add_zero]; split_ifs <;> linarith
/-- When `|β| ≤ 1`, `hpgmpStencilMatrix nx ny nz β` is weakly row diagonally dominant for all grid
dimensions `nx, ny, nz`. -/
theorem isRowDiagDominant_hpgmpStencilMatrix (nx ny nz : ℕ) {β : ℝ} (hβ : |β| ≤ 1) :
    (hpgmpStencilMatrix nx ny nz β).IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]; intro p
  rw [hpgmpStencilMatrix_diag, Real.norm_of_nonneg (by norm_num)]
  by_cases hzb : (p.2.2 : ℕ) = 0 ∨ (p.2.2 : ℕ) + 1 = nz
  · exact (hpgmp_offDiagRowSum_lt_of_z_boundary hβ hzb).le
  · have hz_int : 0 < (p.2.2 : ℕ) ∧ (p.2.2 : ℕ) + 1 < nz := by have := p.2.2.isLt; omega
    rw [hpgmp_offDiagRowSum_eq hβ p]; simp only [hz_int.2, hz_int.1, ↓reduceIte]
    linarith [hpcgStencilMatrix_offDiagRowSum_le nx ny nz p]
/-- On `Fin 2 × Fin 2 × Fin 2` with `β = 1 / 2`, `hpgmpStencilMatrix 2 2 2 (1 / 2)` is
nonsymmetric, strictly row diagonally dominant, and invertible (`IsUnit`). -/
theorem hpgmpStencilMatrix_two_half_props :
    let A := hpgmpStencilMatrix 2 2 2 (1 / 2)
    ¬ A.IsSymm ∧ A.IsStrictlyRowDiagDominant ∧ IsUnit A := by
  dsimp only; set A := hpgmpStencilMatrix 2 2 2 (1 / 2)
  have hnsym : ¬ A.IsSymm := by
    rw [hpgmpStencilMatrix_isSymm_iff (by norm_num) (by norm_num) (by norm_num) (1 / 2)]; norm_num
  have hdom : A.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff]; intro p
    rw [show A p p = 26 from hpgmpStencilMatrix_diag 2 2 2 (1 / 2) p,
      Real.norm_of_nonneg (by norm_num)]
    exact hpgmp_offDiagRowSum_lt_of_z_boundary (by norm_num) (by omega)
  exact ⟨hnsym, hdom, hdom.isUnit⟩
/-- On `Fin 2 × Fin 2 × Fin 2` with `β = 1 / 2`, `hpgmpStencilMatrix 2 2 2 (1 / 2)` is strictly
row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_hpgmpStencilMatrix_two_half :
    (hpgmpStencilMatrix 2 2 2 (1 / 2)).IsStrictlyRowDiagDominant :=
  hpgmpStencilMatrix_two_half_props.2.1
/-- On `Fin 2 × Fin 2 × Fin 2` with `β = 1 / 2`, `hpgmpStencilMatrix 2 2 2 (1 / 2)` is
invertible (`IsUnit`). -/
theorem isUnit_hpgmpStencilMatrix_two_half :
    IsUnit (hpgmpStencilMatrix 2 2 2 (1 / 2)) := hpgmpStencilMatrix_two_half_props.2.2
end StencilMatrices

end Papers.arxiv_2505_20719
