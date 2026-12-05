module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Eslahchi, E. Kokabifar, "Prescribed
   Eigenvalues via Optimal Perturbation of main-diagonal submatrix", arXiv:2510.18486,
   https://arxiv.org/abs/2510.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18486.SoutheastPerturbation

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# General Main-Diagonal Block Perturbation, `3 × 3` Block Specialization, and Witnesses

Formalization of Section 4 (`\label{every}`, lines 582–635), the Section 5 numerical setup
(`\label{matrixk3}`, lines 936–1014), and a full non-degenerate joint non-vacuity witness for
`optimalSoutheastPerturb_of_isLocalExtr_simple`:

1. **General `n`-block main-diagonal perturbation (`diagBlockSplitEquiv`, `diagBlockPerturb`,
   `optimalDiagBlockPerturb`, `optimalDiagBlockPerturb_of_isLocalExtr_simple`)**: permutation
   similarity `P_k K P_k` isolating any main-diagonal block `A_{kk}` into the southeast position,
   preserving spectral norm and characteristic polynomial, with `IsLeast` optimality and
   unconditional `k = 2` full-rank specialization.
2. **Explicit `3 × 3` block specialization (`threeByThreeBlockMatrix`, `middleBlockSwapPerm`,
   `middleBlockSwapEquiv`, `optimalMiddleBlockPerturb`,
   `optimalMiddleBlockPerturb_of_isLocalExtr_simple`)**: explicit conjugation `P₂ K P₂ᵀ` moving
   `A₂₂` to the southeast block, optimal `A₂₂` perturbations, `IsLeast`
   spectral-norm optimality, and unconditional `k = 2` specialization.
3. **Section 5 `6 × 6` numerical matrix and non-degenerate joint witness**: explicit `6 × 6`
   matrix `K` with `n = 2, m = 3, k = 1`, target set `{1, 2 - i, √3}`, reindexed block coupling
   verification, nonsingularity of `A - λ_i I`, and a non-degenerate witness establishing every
   hypothesis and conclusion of `optimalSoutheastPerturb_of_isLocalExtr_simple`.

## Main declarations

- `Papers.arxiv_2510_18486.diagBlockSplitEquiv`, `Papers.arxiv_2510_18486.diagBlockPerturb`,
  `Papers.arxiv_2510_18486.optimalDiagBlockPerturb`,
  `Papers.arxiv_2510_18486.singularValues_reducedPencil_diagBlock_le_l2_opNorm_sub`,
  `Papers.arxiv_2510_18486.optimalDiagBlockPerturb_of_isLocalExtr_simple`,
  `Papers.arxiv_2510_18486.optimalDiagBlockPerturb_two_of_isLocalExtr_simple`
- `Papers.arxiv_2510_18486.threeByThreeBlockMatrix`,
  `Papers.arxiv_2510_18486.middleBlockSwapPerm`,
  `Papers.arxiv_2510_18486.middleBlockSwapEquiv`,
  `Papers.arxiv_2510_18486.reindex_threeByThreeBlockMatrix`,
  `Papers.arxiv_2510_18486.middleBlockSwapPerm_mul_threeByThreeBlockMatrix_mul_transpose`,
  `Papers.arxiv_2510_18486.optimalMiddleBlockPerturb`,
  `Papers.arxiv_2510_18486.singularValues_reducedPencil_middleBlock_le_l2_opNorm_sub`,
  `Papers.arxiv_2510_18486.optimalMiddleBlockPerturb_of_isLocalExtr_simple`,
  `Papers.arxiv_2510_18486.optimalMiddleBlockPerturb_two_of_isLocalExtr_simple`
- `Papers.arxiv_2510_18486.numericalSixBySixMatrix`,
  `Papers.arxiv_2510_18486.numericalTargetEigenvalues`,
  `Papers.arxiv_2510_18486.numericalSixBySixMatrix_reindexed`,
  `Papers.arxiv_2510_18486.numericalSixBySixMatrix_isUnit_sub`,
  `Papers.arxiv_2510_18486.exists_joint_witness_optimalSoutheastPerturb`

## Source correspondence

- `K_eigenvalue_SBMD.tex`, Section 4 (lines 582–635) and
  Section 5 (lines 936–1014).
-/

public section

namespace Papers.arxiv_2510_18486

/-! ### Part 1: Arbitrary main-diagonal block perturbation via permutation similarity -/

section GeneralDiagonalBlock

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

/-- Canonical equivalence splitting a dependent block index `(p : Fin n) × β p` into all blocks
`p ≠ b₀` on the left and the target diagonal block `b₀` on the right (`Sum.inr`). -/
def diagBlockSplitEquiv {n : ℕ} (β : Fin n → Type*) (b₀ : Fin n) :
    (Σ p : Fin n, β p) ≃ (Σ p : { p : Fin n // p ≠ b₀ }, β p.1) ⊕ β b₀ where
  toFun x := if h : x.1 = b₀ then Sum.inr (h ▸ x.2) else Sum.inl ⟨⟨x.1, h⟩, x.2⟩
  invFun
    | Sum.inl ⟨p, i⟩ => ⟨p.1, i⟩
    | Sum.inr i => ⟨b₀, i⟩
  left_inv := by
    rintro ⟨p, i⟩
    by_cases h : p = b₀
    · subst h; simp
    · simp [h]
  right_inv := by
    rintro (⟨⟨p, hp⟩, i⟩ | i)
    · simp [hp]
    · simp

/-- Northwest complement block `A` after permuting `b₀` to the southeast position. -/
def diagBlockComplement {R : Type*} {n : ℕ} {β : Fin n → Type*}
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) R) (b₀ : Fin n) :
    Matrix (Σ p : { p : Fin n // p ≠ b₀ }, β p.1) (Σ p : { p : Fin n // p ≠ b₀ }, β p.1) R :=
  Matrix.of fun r c ↦ K ⟨r.1.1, r.2⟩ ⟨c.1.1, c.2⟩

/-- Northeast coupling block `B` after permuting `b₀` to the southeast position. -/
def diagBlockRightCol {R : Type*} {n : ℕ} {β : Fin n → Type*}
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) R) (b₀ : Fin n) :
    Matrix (Σ p : { p : Fin n // p ≠ b₀ }, β p.1) (β b₀) R :=
  Matrix.of fun r j ↦ K ⟨r.1.1, r.2⟩ ⟨b₀, j⟩

/-- Southwest coupling block `C` after permuting `b₀` to the southeast position. -/
def diagBlockBottomRow {R : Type*} {n : ℕ} {β : Fin n → Type*}
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) R) (b₀ : Fin n) :
    Matrix (β b₀) (Σ p : { p : Fin n // p ≠ b₀ }, β p.1) R :=
  Matrix.of fun i c ↦ K ⟨b₀, i⟩ ⟨c.1.1, c.2⟩

/-- Target `b₀`-th main-diagonal block `D = A_{b₀, b₀}`. -/
def diagBlockSelf {R : Type*} {n : ℕ} {β : Fin n → Type*}
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) R) (b₀ : Fin n) :
    Matrix (β b₀) (β b₀) R :=
  Matrix.of fun i j ↦ K ⟨b₀, i⟩ ⟨b₀, j⟩

/-- Perturbing ONLY the `b₀`-th main-diagonal block of `K` by adding `Δ : Matrix (β b₀) (β b₀) R`,
leaving all other diagonal and off-diagonal blocks unchanged (Section 4). -/
def diagBlockPerturb {R : Type*} [AddZeroClass R] {n : ℕ} {β : Fin n → Type*}
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) R) (b₀ : Fin n)
    (Δ : Matrix (β b₀) (β b₀) R) :
    Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) R :=
  Matrix.of fun r c ↦
    if hr : r.1 = b₀ then
      if hc : c.1 = b₀ then
        K r c + Δ (hr ▸ r.2) (hc ▸ c.2)
      else
        K r c
    else
      K r c

@[simp]
theorem diagBlockPerturb_zero {R : Type*} [AddMonoid R] {n : ℕ} {β : Fin n → Type*}
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) R) (b₀ : Fin n) :
    diagBlockPerturb K b₀ 0 = K := by
  ext r c; simp only [diagBlockPerturb, Matrix.of_apply, Matrix.zero_apply]
  split_ifs <;> simp

/-- **Permutation similarity reduction (Section 4, lines 586 & 602–616):**
Conjugating `diagBlockPerturb K b₀ Δ` by the block permutation `diagBlockSplitEquiv β b₀`
produces `seBlockPerturb (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
(diagBlockBottomRow K b₀) (diagBlockSelf K b₀ + Δ)`. -/
theorem reindex_diagBlockPerturb_eq_seBlockPerturb {R : Type*} [AddZeroClass R] {n : ℕ}
    {β : Fin n → Type*} (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) R) (b₀ : Fin n)
    (Δ : Matrix (β b₀) (β b₀) R) :
    Matrix.reindex (diagBlockSplitEquiv β b₀) (diagBlockSplitEquiv β b₀)
        (diagBlockPerturb K b₀ Δ) =
      seBlockPerturb (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
        (diagBlockBottomRow K b₀) (diagBlockSelf K b₀ + Δ) := by
  ext (⟨⟨p, hp⟩, i⟩ | i) (⟨⟨q, hq⟩, j⟩ | j)
  · simp [diagBlockSplitEquiv, diagBlockPerturb, diagBlockComplement, hp]
  · simp [diagBlockSplitEquiv, diagBlockPerturb, diagBlockRightCol, hp]
  · simp [diagBlockSplitEquiv, diagBlockPerturb, diagBlockBottomRow, hq]
  · simp [diagBlockSplitEquiv, diagBlockPerturb, diagBlockSelf]

private lemma l2_opNorm_reindex_self {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (M : Matrix ι₁ ι₁ ℂ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  let U : EuclideanSpace ℂ ι₂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι₁ :=
    { toFun := fun x ↦ toLp 2 (x.ofLp ∘ e)
      invFun := fun y ↦ toLp 2 (y.ofLp ∘ e.symm)
      left_inv := fun x ↦ by ext p; simp
      right_inv := fun y ↦ by ext q; simp
      map_add' := fun _ _ ↦ by ext q; simp
      map_smul' := fun _ _ ↦ by ext q; simp
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp only [EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp e fun p ↦ ‖x.ofLp p‖ ^ 2 }
  have hU (x : EuclideanSpace ℂ ι₂) (j : ι₁) : (U x).ofLp j = x.ofLp (e j) := rfl
  have hU_symm (y : EuclideanSpace ℂ ι₁) (p : ι₂) : (U.symm y).ofLp p = y.ofLp (e.symm p) := rfl
  have hconj :
      toEuclideanLin (Matrix.reindex e e M) =
        (U.symm : EuclideanSpace ℂ ι₁ →ₗ[ℂ] EuclideanSpace ℂ ι₂) ∘ₗ
          toEuclideanLin M ∘ₗ
          (U : EuclideanSpace ℂ ι₂ →ₗ[ℂ] EuclideanSpace ℂ ι₁) := by
    refine LinearMap.ext fun x ↦ ?_; ext p
    simp only [LinearMap.coe_comp, Function.comp_apply,
      toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.reindex_apply]
    change (∑ x_1 : ι₂, M (e.symm p) (e.symm x_1) * x.ofLp x_1) =
      (U.symm (toLp 2 (M *ᵥ (U x).ofLp))).ofLp p
    rw [hU_symm]
    simp only [mulVec, dotProduct, hU]
    simpa [Equiv.symm_apply_apply] using
      (Equiv.sum_comp e fun j : ι₂ ↦ M (e.symm p) (e.symm j) * x.ofLp j).symm
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hstep : ‖toEuclideanLin M (U x)‖ ≤
        ‖(toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M‖ * ‖x‖ := by
      have h1 := ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm (U x)
      rwa [LinearIsometryEquiv.norm_map U] at h1
    change ‖toEuclideanLin (Matrix.reindex e e M) x‖ ≤ _
    rw [hconj, LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply, Function.comp_apply]
    change ‖U.symm (toEuclideanLin M (U x))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map U.symm]
    exact hstep
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hy : toEuclideanLin M y = U (toEuclideanLin (Matrix.reindex e e M) (U.symm y)) := by
      rw [hconj, LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply, Function.comp_apply]
      change toEuclideanLin M y = U (U.symm (toEuclideanLin M (U (U.symm y))))
      rw [LinearIsometryEquiv.apply_symm_apply U, LinearIsometryEquiv.apply_symm_apply U]
    have hstep : ‖toEuclideanLin (Matrix.reindex e e M) (U.symm y)‖ ≤
        ‖(toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (Matrix.reindex e e M)‖ * ‖y‖ := by
      have h1 := ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
        (Matrix.reindex e e M)).le_opNorm (U.symm y)
      rwa [LinearIsometryEquiv.norm_map U.symm] at h1
    change ‖toEuclideanLin M y‖ ≤ _
    rw [hy, LinearIsometryEquiv.norm_map U]
    exact hstep

private lemma l2_opNorm_fromBlocks_zero_se {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (Δ : Matrix n₂ n₂ ℂ) :
    ‖Matrix.fromBlocks (0 : Matrix n₁ n₁ ℂ) 0 0 Δ‖ = ‖Δ‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  let Z : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ := Matrix.fromBlocks 0 0 0 Δ
  have hZ_inl (x : EuclideanSpace ℂ (n₁ ⊕ n₂)) (i : n₁) :
      (Z *ᵥ x.ofLp) (Sum.inl i) = 0 := by
    simp [Z, mulVec, dotProduct, Fintype.sum_sum_type]
  have hZ_inr (x : EuclideanSpace ℂ (n₁ ⊕ n₂)) (j : n₂) :
      (Z *ᵥ x.ofLp) (Sum.inr j) = (Δ *ᵥ fun r ↦ x.ofLp (Sum.inr r)) j := by
    simp [Z, mulVec, dotProduct, Fintype.sum_sum_type]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let x₂ : EuclideanSpace ℂ n₂ := toLp 2 (fun j ↦ x.ofLp (Sum.inr j))
    have hnorm_apply : ‖toEuclideanLin Z x‖ = ‖toEuclideanLin Δ x₂‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hZ_inl, hZ_inr, x₂]
    have hx₂_le : ‖x₂‖ ≤ ‖x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₂]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    change ‖toEuclideanLin Z x‖ ≤ _
    rw [hnorm_apply]
    calc
      ‖toEuclideanLin Δ x₂‖ ≤ ‖(toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Δ‖ * ‖x₂‖ :=
        ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Δ).le_opNorm x₂
      _ ≤ ‖(toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Δ‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left hx₂_le (norm_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    let x : EuclideanSpace ℂ (n₁ ⊕ n₂) := toLp 2 (Sum.elim 0 y.ofLp)
    have hx_norm : ‖x‖ = ‖y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x]
    have hnorm_apply : ‖toEuclideanLin Z x‖ = ‖toEuclideanLin Δ y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hZ_inl, hZ_inr, x]
    change ‖toEuclideanLin Δ y‖ ≤ _
    rw [← hnorm_apply, ← hx_norm]
    exact ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Z).le_opNorm x

/-- Spectral norm invariance of a single main-diagonal block perturbation:
`‖diagBlockPerturb K b₀ Δ - K‖₂ = ‖Δ‖₂`. -/
theorem l2_opNorm_diagBlockPerturb_sub {n : ℕ} {β : Fin n → Type*}
    [∀ p, Fintype (β p)] [∀ p, DecidableEq (β p)]
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) ℂ) (b₀ : Fin n)
    (Δ : Matrix (β b₀) (β b₀) ℂ) :
    ‖diagBlockPerturb K b₀ Δ - K‖ = ‖Δ‖ := by
  let e := diagBlockSplitEquiv β b₀
  have hre : Matrix.reindex e e (diagBlockPerturb K b₀ Δ - K) =
      Matrix.fromBlocks 0 0 0 Δ := by
    have hsub : Matrix.reindex e e (diagBlockPerturb K b₀ Δ - K) =
        Matrix.reindex e e (diagBlockPerturb K b₀ Δ) - Matrix.reindex e e K := by
      ext r c; simp [Matrix.reindex_apply]
    rw [hsub, reindex_diagBlockPerturb_eq_seBlockPerturb,
      ← diagBlockPerturb_zero K b₀, reindex_diagBlockPerturb_eq_seBlockPerturb,
      add_zero, seBlockPerturb_def, seBlockPerturb_def]
    ext (i | i) (j | j) <;> simp
  rw [← l2_opNorm_reindex_self e, hre]
  exact l2_opNorm_fromBlocks_zero_se Δ

/-- Characteristic polynomial invariance under permutation similarity `diagBlockSplitEquiv β b₀`. -/
theorem charpoly_diagBlockPerturb {R : Type*} [CommRing R] {n : ℕ} {β : Fin n → Type*}
    [∀ p, Fintype (β p)] [∀ p, DecidableEq (β p)]
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) R) (b₀ : Fin n)
    (Δ : Matrix (β b₀) (β b₀) R) :
    (diagBlockPerturb K b₀ Δ).charpoly =
      (seBlockPerturb (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
        (diagBlockBottomRow K b₀) (diagBlockSelf K b₀ + Δ)).charpoly := by
  rw [← reindex_diagBlockPerturb_eq_seBlockPerturb]
  exact (Matrix.charpoly_reindex (diagBlockSplitEquiv β b₀) (diagBlockPerturb K b₀ Δ)).symm

private lemma mem_spectrum_of_prod_X_sub_C_dvd_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (M : Matrix ι ι ℂ) (lam : Fin k → ℂ)
    (hdvd : (∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j))) ∣ M.charpoly) (i : Fin k) :
    lam i ∈ spectrum ℂ M := by
  have hroot : M.charpoly.IsRoot (lam i) :=
    Polynomial.dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hdvd)
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
  change ¬ IsUnit (algebraMap ℂ (Matrix ι ι ℂ) (lam i) - M)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hmap : algebraMap ℂ (Matrix ι ι ℂ) (lam i) - M = Matrix.scalar ι (lam i) - M := by
    ext a b; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hmap]; exact hroot

/-- **Optimal perturbation of an arbitrary main-diagonal block `A_{b₀, b₀}` (Section 4):**
When the permuted southeast system `(diagBlockComplement K b₀, diagBlockRightCol K b₀,
diagBlockBottomRow K b₀, diagBlockSelf K b₀)` admits an optimal southeast perturbation
`Δ_* = optimalBlockDelta α (blockCols u) (blockCols v)` (Section 3.2, `optimalSoutheastPerturb`),
`diagBlockPerturb K b₀ Δ_*` achieves `‖diagBlockPerturb K b₀ Δ_* - K‖ = α`, places `lam i` into
the spectrum of `diagBlockPerturb K b₀ Δ_*`, and satisfies characteristic-polynomial divisibility
`(∏ i, (X - C (lam i))) ∣ (diagBlockPerturb K b₀ Δ_*).charpoly`. -/
theorem optimalDiagBlockPerturb {n : ℕ} {β : Fin n → Type*}
    [∀ p, Fintype (β p)] [∀ p, DecidableEq (β p)]
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) ℂ) (b₀ : Fin n)
    {k : ℕ} (hk : 1 ≤ k) (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ)
    {α : ℝ} (hα : 0 ≤ α) {u v : Fin k × β b₀ → ℂ}
    (hA : ∀ i : Fin k, IsUnit (diagBlockComplement K b₀ - lam i • 1))
    (huv : IsUnitSingularPair
      (reducedPencil (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
        (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ) α u v)
    (hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v)
    (hV : Function.Injective (blockCols v).mulVec) :
    let Δ_star := optimalBlockDelta α (blockCols u) (blockCols v)
    ‖diagBlockPerturb K b₀ Δ_star - K‖ = α ∧
      (∀ i : Fin k, lam i ∈ spectrum ℂ (diagBlockPerturb K b₀ Δ_star)) ∧
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
        (diagBlockPerturb K b₀ Δ_star).charpoly := by
  intro Δ_star
  obtain ⟨hnorm, _, hdvd⟩ := optimalSoutheastPerturb hk
    (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
    (diagBlockBottomRow K b₀) (diagBlockSelf K b₀)
    lam γ hα hA huv hUV hV
  have hdvd_full :
      (∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j))) ∣
        (diagBlockPerturb K b₀ Δ_star).charpoly := by
    rw [charpoly_diagBlockPerturb]; exact hdvd
  refine ⟨?_, fun i ↦ mem_spectrum_of_prod_X_sub_C_dvd_charpoly _ lam hdvd_full i, hdvd_full⟩
  rw [l2_opNorm_diagBlockPerturb_sub]
  simpa [Δ_star, add_sub_cancel_left] using hnorm

/-- **Single-block spectral-norm lower bound (Section 4):**
for any perturbation `Δ` of the `b₀`-th main-diagonal block placing `(∏ i, (X - C (lam i)))` as a
divisor of `(diagBlockPerturb K b₀ Δ).charpoly`, the reduced pencil singular value
`s_{k(m-1)}(S_k(A_{b₀,b₀}, γ))` bounds `‖diagBlockPerturb K b₀ Δ - K‖` (`= ‖Δ‖`) from below. -/
theorem singularValues_reducedPencil_diagBlock_le_l2_opNorm_sub {n : ℕ} {β : Fin n → Type*}
    [∀ p, Fintype (β p)] [∀ p, DecidableEq (β p)]
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) ℂ) (b₀ : Fin n)
    {k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ Fintype.card (β b₀))
    (Δ : Matrix (β b₀) (β b₀) ℂ) (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (diagBlockComplement K b₀ - lam i • 1))
    (hdvd : (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
      (diagBlockPerturb K b₀ Δ).charpoly) :
    (toEuclideanLin (reducedPencil (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
      (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ)).singularValues
        (k * (Fintype.card (β b₀) - 1)) ≤
      ‖diagBlockPerturb K b₀ Δ - K‖ := by
  rw [charpoly_diagBlockPerturb] at hdvd
  rw [l2_opNorm_diagBlockPerturb_sub]
  simpa [add_sub_cancel_left] using singularValues_reducedPencil_le_l2_opNorm_sub hk hm
    (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
    (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) (diagBlockSelf K b₀ + Δ) lam γ hA hdvd

/-- **Global `IsLeast` optimality for arbitrary main-diagonal block perturbation (Section 4):**
at a simple local extremum `γ_*` with full-rank singular pair `(u, v)`, perturbing `A_{b₀, b₀}` by
`Δ_* = optimalBlockDelta α_* (blockCols u) (blockCols v)` minimizes `‖diagBlockPerturb K b₀ Δ - K‖`
(`IsLeast` over all single-block perturbations `Δ` with `∏ i, (X - C (lam i)) ∣ charpoly`),
attaining `α_*`. -/
theorem optimalDiagBlockPerturb_of_isLocalExtr_simple {n : ℕ} {β : Fin n → Type*}
    [∀ p, Fintype (β p)] [∀ p, DecidableEq (β p)]
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) ℂ) (b₀ : Fin n)
    {k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ Fintype.card (β b₀)) (lam : Fin k → ℂ)
    (γ_star : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (diagBlockComplement K b₀ - lam i • 1))
    (hextr : IsLocalExtr
      (fun γ : Fin k → Fin k → ℂ ↦
        (toEuclideanLin (reducedPencil (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
          (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ)).singularValues
          (k * (Fintype.card (β b₀) - 1))) γ_star)
    (hsimple : IsSimpleSingularValue
      (reducedPencil (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
        (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ_star)
      (k * (Fintype.card (β b₀) - 1)))
    {u v : Fin k × β b₀ → ℂ}
    (huv : IsUnitSingularPair
      (reducedPencil (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
        (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ_star)
      ((toEuclideanLin (reducedPencil (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
        (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ_star)).singularValues
        (k * (Fintype.card (β b₀) - 1))) u v)
    (hV : Function.Injective (blockCols v).mulVec) :
    let α_star := (toEuclideanLin (reducedPencil (diagBlockComplement K b₀)
      (diagBlockRightCol K b₀) (diagBlockBottomRow K b₀)
      (diagBlockSelf K b₀) lam γ_star)).singularValues (k * (Fintype.card (β b₀) - 1))
    let Δ_star := optimalBlockDelta α_star (blockCols u) (blockCols v)
    IsLeast { t : ℝ |
        ∃ Δ : Matrix (β b₀) (β b₀) ℂ,
          (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
            (diagBlockPerturb K b₀ Δ).charpoly ∧
          ‖diagBlockPerturb K b₀ Δ - K‖ = t } α_star ∧
      ‖diagBlockPerturb K b₀ Δ_star - K‖ = α_star ∧
      (∀ i : Fin k, lam i ∈ spectrum ℂ (diagBlockPerturb K b₀ Δ_star)) ∧
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
        (diagBlockPerturb K b₀ Δ_star).charpoly := by
  intro α_star Δ_star
  obtain ⟨_, hnorm, _, hdvd⟩ := optimalSoutheastPerturb_of_isLocalExtr_simple hk hm
    (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
    (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ_star hA hextr hsimple huv hV
  have hnorm_full : ‖diagBlockPerturb K b₀ Δ_star - K‖ = α_star := by
    rw [l2_opNorm_diagBlockPerturb_sub]
    simpa [Δ_star, add_sub_cancel_left] using hnorm
  have hdvd_full :
      (∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j))) ∣
        (diagBlockPerturb K b₀ Δ_star).charpoly := by
    rw [charpoly_diagBlockPerturb]; exact hdvd
  refine ⟨⟨⟨Δ_star, hdvd_full, hnorm_full⟩, ?_⟩, hnorm_full,
    fun i ↦ mem_spectrum_of_prod_X_sub_C_dvd_charpoly _ lam hdvd_full i, hdvd_full⟩
  rintro t ⟨Δ, hΔdvd, rfl⟩
  exact singularValues_reducedPencil_diagBlock_le_l2_opNorm_sub K b₀ hk hm Δ lam γ_star hA hΔdvd

/-- **Unconditional `k = 2` main-diagonal block perturbation theorem (Section 4):**
for two prescribed eigenvalues (`k = 2`), if `γ_* 0 1 ≠ 0` and `schurBlockCoupling ... 0 1` is
invertible, full column rank holds automatically and `Δ_*` is globally optimal without an explicit
`hV` hypothesis. -/
theorem optimalDiagBlockPerturb_two_of_isLocalExtr_simple {n : ℕ} {β : Fin n → Type*}
    [∀ p, Fintype (β p)] [∀ p, DecidableEq (β p)]
    (K : Matrix (Σ p : Fin n, β p) (Σ p : Fin n, β p) ℂ) (b₀ : Fin n)
    (hm : 1 ≤ Fintype.card (β b₀)) (lam : Fin 2 → ℂ) (γ_star : Fin 2 → Fin 2 → ℂ)
    (hA : ∀ i : Fin 2, IsUnit (diagBlockComplement K b₀ - lam i • 1))
    (hN : IsUnit (schurBlockCoupling (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
      (diagBlockBottomRow K b₀) lam 0 1))
    (hγ : γ_star 0 1 ≠ 0)
    (hextr : IsLocalExtr
      (fun γ : Fin 2 → Fin 2 → ℂ ↦
        (toEuclideanLin (reducedPencil (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
          (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ)).singularValues
          (2 * (Fintype.card (β b₀) - 1))) γ_star)
    (hsimple : IsSimpleSingularValue
      (reducedPencil (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
        (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ_star)
      (2 * (Fintype.card (β b₀) - 1)))
    {u v : Fin 2 × β b₀ → ℂ}
    (huv : IsUnitSingularPair
      (reducedPencil (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
        (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ_star)
      ((toEuclideanLin (reducedPencil (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
        (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ_star)).singularValues
        (2 * (Fintype.card (β b₀) - 1))) u v) :
    let α_star := (toEuclideanLin (reducedPencil (diagBlockComplement K b₀)
      (diagBlockRightCol K b₀) (diagBlockBottomRow K b₀)
      (diagBlockSelf K b₀) lam γ_star)).singularValues (2 * (Fintype.card (β b₀) - 1))
    let Δ_star := optimalBlockDelta α_star (blockCols u) (blockCols v)
    IsLeast { t : ℝ |
        ∃ Δ : Matrix (β b₀) (β b₀) ℂ,
          (∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i))) ∣
            (diagBlockPerturb K b₀ Δ).charpoly ∧
          ‖diagBlockPerturb K b₀ Δ - K‖ = t } α_star ∧
      ‖diagBlockPerturb K b₀ Δ_star - K‖ = α_star ∧
      (∀ i : Fin 2, lam i ∈ spectrum ℂ (diagBlockPerturb K b₀ Δ_star)) ∧
      (∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i))) ∣
        (diagBlockPerturb K b₀ Δ_star).charpoly := by
  have hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v :=
    conjTranspose_mul_self_eq_of_isLocalExtr_reducedPencil (diagBlockComplement K b₀)
      (diagBlockRightCol K b₀) (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ_star
      (2 * (Fintype.card (β b₀) - 1)) hA hextr hsimple huv
  have hV : Function.Injective (blockCols v).mulVec :=
    (injective_mulVec_blockCols_two (diagBlockComplement K b₀) (diagBlockRightCol K b₀)
      (diagBlockBottomRow K b₀) (diagBlockSelf K b₀) lam γ_star hsimple.pos hA hN hγ huv hUV).1
  exact optimalDiagBlockPerturb_of_isLocalExtr_simple K b₀ (by decide : 1 ≤ 2) hm lam γ_star
    hA hextr hsimple huv hV

end GeneralDiagonalBlock

/-! ### Part 2: Explicit `3 × 3` block specialization (`\label{matrixk3}`, lines 589–617) -/

section ThreeByThreeBlock

open Matrix

/-- `3 × 3` block-partitioned matrix `K` as in (`\label{matrixk3}`, lines 590–595):
`[[A₁₁, A₁₂, A₁₃], [A₂₁, A₂₂, A₂₃], [A₃₁, A₃₂, A₃₃]]` on `(ι₁ ⊕ ι₂) ⊕ ι₃`. -/
def threeByThreeBlockMatrix {R ι₁ ι₂ ι₃ : Type*}
    (A₁₁ : Matrix ι₁ ι₁ R) (A₁₂ : Matrix ι₁ ι₂ R) (A₁₃ : Matrix ι₁ ι₃ R)
    (A₂₁ : Matrix ι₂ ι₁ R) (A₂₂ : Matrix ι₂ ι₂ R) (A₂₃ : Matrix ι₂ ι₃ R)
    (A₃₁ : Matrix ι₃ ι₁ R) (A₃₂ : Matrix ι₃ ι₂ R) (A₃₃ : Matrix ι₃ ι₃ R) :
    Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
    (Matrix.fromRows A₁₃ A₂₃)
    (Matrix.fromCols A₃₁ A₃₂)
    A₃₃

/-- Block permutation matrix `P₂ = [[I, 0, 0], [0, 0, I], [0, I, 0]]` swapping the second and
third block rows/columns (`\label{matrixk3}`, lines 597–601). -/
def middleBlockSwapPerm (R ι₁ ι₂ ι₃ : Type*) [Zero R] [One R]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] :
    Matrix ((ι₁ ⊕ ι₃) ⊕ ι₂) ((ι₁ ⊕ ι₂) ⊕ ι₃) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (1 : Matrix ι₁ ι₁ R) 0 0 0)
    (Matrix.fromRows 0 (1 : Matrix ι₃ ι₃ R))
    (Matrix.fromCols 0 (1 : Matrix ι₂ ι₂ R))
    0

/-- Direct involution swapping the second and third blocks `(ι₁ ⊕ ι₂) ⊕ ι₃ ≃ (ι₁ ⊕ ι₃) ⊕ ι₂`
(`\label{matrixk3}`, lines 597–606). -/
def middleBlockSwapEquiv (ι₁ ι₂ ι₃ : Type*) :
    ((ι₁ ⊕ ι₂) ⊕ ι₃) ≃ ((ι₁ ⊕ ι₃) ⊕ ι₂) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr j) => Sum.inr j
    | Sum.inr k => Sum.inl (Sum.inr k)
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inl (Sum.inr k) => Sum.inr k
    | Sum.inr j => Sum.inl (Sum.inr j)
  left_inv := by rintro ((i | j) | k) <;> rfl
  right_inv := by rintro ((i | k) | j) <;> rfl

/-- Conjugating `threeByThreeBlockMatrix` by `middleBlockSwapEquiv` yields the exact `2 × 2`
block system `[[[A₁₁, A₁₃], [A₃₁, A₃₃]], [[A₁₂], [A₃₂]]; [[A₂₁, A₂₃]], A₂₂]` of Section 4
(`\label{matrixk3}`, lines 602–616). -/
theorem reindex_threeByThreeBlockMatrix {R ι₁ ι₂ ι₃ : Type*}
    (A₁₁ : Matrix ι₁ ι₁ R) (A₁₂ : Matrix ι₁ ι₂ R) (A₁₃ : Matrix ι₁ ι₃ R)
    (A₂₁ : Matrix ι₂ ι₁ R) (A₂₂ : Matrix ι₂ ι₂ R) (A₂₃ : Matrix ι₂ ι₃ R)
    (A₃₁ : Matrix ι₃ ι₁ R) (A₃₂ : Matrix ι₃ ι₂ R) (A₃₃ : Matrix ι₃ ι₃ R) :
    Matrix.reindex (middleBlockSwapEquiv ι₁ ι₂ ι₃) (middleBlockSwapEquiv ι₁ ι₂ ι₃)
        (threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃) =
      Matrix.fromBlocks
        (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
        (Matrix.fromRows A₁₂ A₃₂)
        (Matrix.fromCols A₂₁ A₂₃)
        A₂₂ := by
  ext ((i | k) | j) ((i' | k') | j') <;>
    simp [middleBlockSwapEquiv, threeByThreeBlockMatrix]

/-- Entrywise characterization of the permutation matrix `middleBlockSwapPerm`. -/
theorem middleBlockSwapPerm_apply {R ι₁ ι₂ ι₃ : Type*} [Zero R] [One R]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (r : (ι₁ ⊕ ι₃) ⊕ ι₂) (c : (ι₁ ⊕ ι₂) ⊕ ι₃) :
    middleBlockSwapPerm R ι₁ ι₂ ι₃ r c =
      if r = middleBlockSwapEquiv ι₁ ι₂ ι₃ c then 1 else 0 := by
  rcases r with (i | k) | j <;> rcases c with (i' | j') | k' <;>
    simp [middleBlockSwapPerm, middleBlockSwapEquiv, Matrix.one_apply]

/-- Orthogonality of `middleBlockSwapPerm`: `P₂ * P₂ᵀ = 1`. -/
theorem middleBlockSwapPerm_mul_transpose {R ι₁ ι₂ ι₃ : Type*} [Semiring R]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] :
    middleBlockSwapPerm R ι₁ ι₂ ι₃ * (middleBlockSwapPerm R ι₁ ι₂ ι₃)ᵀ = 1 := by
  let e := middleBlockSwapEquiv ι₁ ι₂ ι₃
  ext r r'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, middleBlockSwapPerm_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm r)]
  · dsimp only [e]
    rw [Equiv.apply_symm_apply]
    by_cases h : r = r' <;> simp [h, eq_comm]
  · intro c _ hc
    have hne : r ≠ e c := fun h ↦ hc (by simpa [e] using congrArg e.symm h.symm)
    simp [e, hne]
  · intro h; exact absurd (Finset.mem_univ (e.symm r)) h

/-- Orthogonality of `middleBlockSwapPerm`: `P₂ᵀ * P₂ = 1`. -/
theorem transpose_mul_middleBlockSwapPerm {R ι₁ ι₂ ι₃ : Type*} [Semiring R]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] :
    (middleBlockSwapPerm R ι₁ ι₂ ι₃)ᵀ * middleBlockSwapPerm R ι₁ ι₂ ι₃ = 1 := by
  let e := middleBlockSwapEquiv ι₁ ι₂ ι₃
  ext c c'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, middleBlockSwapPerm_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e c)]
  · simp [e]
  · intro r _ hr
    exact mul_eq_zero_of_left (ite_eq_right_iff.mpr fun h ↦ absurd h hr) _
  · intro h; exact absurd (Finset.mem_univ (e c)) h

/-- Conjugating any `((ι₁ ⊕ ι₂) ⊕ ι₃)`-indexed matrix by `middleBlockSwapPerm` equals
`Matrix.reindex (middleBlockSwapEquiv ι₁ ι₂ ι₃) (middleBlockSwapEquiv ι₁ ι₂ ι₃)`. -/
theorem middleBlockSwapPerm_mul_mul_transpose {R ι₁ ι₂ ι₃ : Type*} [Semiring R]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (K : Matrix ((ι₁ ⊕ ι₂) ⊕ ι₃) ((ι₁ ⊕ ι₂) ⊕ ι₃) R) :
    middleBlockSwapPerm R ι₁ ι₂ ι₃ * K * (middleBlockSwapPerm R ι₁ ι₂ ι₃)ᵀ =
      Matrix.reindex (middleBlockSwapEquiv ι₁ ι₂ ι₃) (middleBlockSwapEquiv ι₁ ι₂ ι₃) K := by
  let e := middleBlockSwapEquiv ι₁ ι₂ ι₃
  have hleft : ∀ r c', (middleBlockSwapPerm R ι₁ ι₂ ι₃ * K) r c' = K (e.symm r) c' := by
    intro r c'
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm r)]
    · simp [middleBlockSwapPerm_apply, e]
    · intro a _ ha
      have hne : r ≠ e a := fun h ↦ ha (by simpa [e] using congrArg e.symm h.symm)
      simp [middleBlockSwapPerm_apply, e, hne]
    · intro h; exact absurd (Finset.mem_univ (e.symm r)) h
  ext r r'
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm r')]
  · simp [hleft, Matrix.transpose_apply, middleBlockSwapPerm_apply, e, Matrix.reindex_apply]
  · intro c' _ hc'
    have hne : r' ≠ e c' := fun h ↦ hc' (by simpa [e] using congrArg e.symm h.symm)
    simp [Matrix.transpose_apply, middleBlockSwapPerm_apply, e, hne]
  · intro h; exact absurd (Finset.mem_univ (e.symm r')) h

/-- Explicit matrix similarity `P₂ K P₂ᵀ` isolating `A₂₂` into the southeast block
(`\label{matrixk3}`, lines 602–616). -/
theorem middleBlockSwapPerm_mul_threeByThreeBlockMatrix_mul_transpose
    {R ι₁ ι₂ ι₃ : Type*} [Semiring R]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (A₁₁ : Matrix ι₁ ι₁ R) (A₁₂ : Matrix ι₁ ι₂ R) (A₁₃ : Matrix ι₁ ι₃ R)
    (A₂₁ : Matrix ι₂ ι₁ R) (A₂₂ : Matrix ι₂ ι₂ R) (A₂₃ : Matrix ι₂ ι₃ R)
    (A₃₁ : Matrix ι₃ ι₁ R) (A₃₂ : Matrix ι₃ ι₂ R) (A₃₃ : Matrix ι₃ ι₃ R) :
    middleBlockSwapPerm R ι₁ ι₂ ι₃ *
        threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *
        (middleBlockSwapPerm R ι₁ ι₂ ι₃)ᵀ =
      Matrix.fromBlocks
        (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
        (Matrix.fromRows A₁₂ A₃₂)
        (Matrix.fromCols A₂₁ A₂₃)
        A₂₂ := by
  rw [middleBlockSwapPerm_mul_mul_transpose, reindex_threeByThreeBlockMatrix]

/-- Returning all blocks to their original positions via `P₂ᵀ * (...) * P₂` after perturbing `A₂₂`
to `A₂₂ + Δ` (`\label{matrixk3}`, Section 4 lines 586–588). -/
theorem transpose_mul_seBlockPerturb_mul_middleBlockSwapPerm
    {R ι₁ ι₂ ι₃ : Type*} [Semiring R]
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (A₁₁ : Matrix ι₁ ι₁ R) (A₁₂ : Matrix ι₁ ι₂ R) (A₁₃ : Matrix ι₁ ι₃ R)
    (A₂₁ : Matrix ι₂ ι₁ R) (A₂₂ : Matrix ι₂ ι₂ R) (A₂₃ : Matrix ι₂ ι₃ R)
    (A₃₁ : Matrix ι₃ ι₁ R) (A₃₂ : Matrix ι₃ ι₂ R) (A₃₃ : Matrix ι₃ ι₃ R) :
    (middleBlockSwapPerm R ι₁ ι₂ ι₃)ᵀ *
        seBlockPerturb (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
          (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ *
        middleBlockSwapPerm R ι₁ ι₂ ι₃ =
      threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ := by
  let P := middleBlockSwapPerm R ι₁ ι₂ ι₃
  let K := threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
  have hmid : seBlockPerturb (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
      (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ = P * K * Pᵀ := by
    rw [seBlockPerturb_def, ← middleBlockSwapPerm_mul_threeByThreeBlockMatrix_mul_transpose]
  calc Pᵀ * (seBlockPerturb (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
          (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂) * P
      = Pᵀ * (P * K * Pᵀ) * P := by rw [hmid]
    _ = (Pᵀ * P) * K * (Pᵀ * P) := by simp only [Matrix.mul_assoc]
    _ = K := by rw [transpose_mul_middleBlockSwapPerm, Matrix.one_mul, Matrix.mul_one]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_threeByThreeBlockMatrix_sub {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (A₁₁ : Matrix ι₁ ι₁ ℂ) (A₁₂ : Matrix ι₁ ι₂ ℂ) (A₁₃ : Matrix ι₁ ι₃ ℂ)
    (A₂₁ : Matrix ι₂ ι₁ ℂ) (A₂₂ Δ : Matrix ι₂ ι₂ ℂ) (A₂₃ : Matrix ι₂ ι₃ ℂ)
    (A₃₁ : Matrix ι₃ ι₁ ℂ) (A₃₂ : Matrix ι₃ ι₂ ℂ) (A₃₃ : Matrix ι₃ ι₃ ℂ) :
    ‖threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃ -
        threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃‖ = ‖Δ‖ := by
  let e := middleBlockSwapEquiv ι₁ ι₂ ι₃
  have hre_diff :
      Matrix.reindex e e
          (threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃ -
            threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃) =
        Matrix.fromBlocks (0 : Matrix (ι₁ ⊕ ι₃) (ι₁ ⊕ ι₃) ℂ) 0 0 Δ := by
    have hsub :
        Matrix.reindex e e
            (threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃ -
              threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃) =
          Matrix.reindex e e
              (threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃) -
            Matrix.reindex e e
              (threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃) := by
      ext r c; simp [Matrix.reindex_apply]
    rw [hsub, reindex_threeByThreeBlockMatrix, reindex_threeByThreeBlockMatrix]
    ext ((r | r) | r) ((c | c) | c) <;> simp
  rw [← l2_opNorm_reindex_self e, hre_diff, l2_opNorm_fromBlocks_zero_se]

private lemma charpoly_threeByThreeBlockMatrix_perturb {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (A₁₁ : Matrix ι₁ ι₁ ℂ) (A₁₂ : Matrix ι₁ ι₂ ℂ) (A₁₃ : Matrix ι₁ ι₃ ℂ)
    (A₂₁ : Matrix ι₂ ι₁ ℂ) (A₂₂ Δ : Matrix ι₂ ι₂ ℂ) (A₂₃ : Matrix ι₂ ι₃ ℂ)
    (A₃₁ : Matrix ι₃ ι₁ ℂ) (A₃₂ : Matrix ι₃ ι₂ ℂ) (A₃₃ : Matrix ι₃ ι₃ ℂ) :
    (threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃).charpoly =
      (seBlockPerturb (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
        (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) (A₂₂ + Δ)).charpoly := by
  let e := middleBlockSwapEquiv ι₁ ι₂ ι₃
  rw [seBlockPerturb_def,
    ← reindex_threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃]
  exact (Matrix.charpoly_reindex e _).symm

open scoped Matrix.Norms.L2Operator in
/-- **Optimal perturbation of the middle block `A₂₂` in a `3 × 3` block matrix (`\label{matrixk3}`,
Section 4 lines 589–617):**
Applying `optimalSoutheastPerturb` to the `P₂ K P₂ᵀ`-permuted system and mapping back via `P₂ᵀ`
perturbs only `A₂₂` by `Δ_* = optimalBlockDelta α (blockCols u) (blockCols v)` with
`‖K_star - K‖ = α`, `lam i ∈ spectrum ℂ K_star` for all `i`, and
`(∏ i, (X - C (lam i))) ∣ K_star.charpoly`. -/
theorem optimalMiddleBlockPerturb {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (A₁₁ : Matrix ι₁ ι₁ ℂ) (A₁₂ : Matrix ι₁ ι₂ ℂ) (A₁₃ : Matrix ι₁ ι₃ ℂ)
    (A₂₁ : Matrix ι₂ ι₁ ℂ) (A₂₂ : Matrix ι₂ ι₂ ℂ) (A₂₃ : Matrix ι₂ ι₃ ℂ)
    (A₃₁ : Matrix ι₃ ι₁ ℂ) (A₃₂ : Matrix ι₃ ι₂ ℂ) (A₃₃ : Matrix ι₃ ι₃ ℂ)
    {k : ℕ} (hk : 1 ≤ k) (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ)
    {α : ℝ} (hα : 0 ≤ α) {u v : Fin k × ι₂ → ℂ}
    (hA : ∀ i : Fin k, IsUnit (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃ - lam i • 1))
    (huv : IsUnitSingularPair
      (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
        (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ) α u v)
    (hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v)
    (hV : Function.Injective (blockCols v).mulVec) :
    let Δ_star := optimalBlockDelta α (blockCols u) (blockCols v)
    let K := threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
    let K_star := threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ_star) A₂₃ A₃₁ A₃₂ A₃₃
    ‖K_star - K‖ = α ∧
      (∀ i : Fin k, lam i ∈ spectrum ℂ K_star) ∧
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣ K_star.charpoly := by
  intro Δ_star K K_star
  let A := Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃
  let B := Matrix.fromRows A₁₂ A₃₂
  let C := Matrix.fromCols A₂₁ A₂₃
  obtain ⟨hnorm, _, hdvd⟩ := optimalSoutheastPerturb hk A B C A₂₂ lam γ hα hA huv hUV hV
  have hdvd_full :
      (∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j))) ∣ K_star.charpoly := by
    rw [charpoly_threeByThreeBlockMatrix_perturb]; exact hdvd
  refine ⟨?_, fun i ↦ mem_spectrum_of_prod_X_sub_C_dvd_charpoly K_star lam hdvd_full i,
    hdvd_full⟩
  rw [l2_opNorm_threeByThreeBlockMatrix_sub]
  simpa [Δ_star, add_sub_cancel_left] using hnorm

open scoped Matrix.Norms.L2Operator in
/-- **Middle-block spectral-norm lower bound (`\label{matrixk3}`, Section 4):**
for any perturbation `Δ` of the middle block `A₂₂` placing `(∏ i, (X - C (lam i)))` as a divisor
of `K_Δ.charpoly`, `s_{k(m-1)}(S_k(A₂₂, γ)) ≤ ‖K_Δ - K‖`. -/
theorem singularValues_reducedPencil_middleBlock_le_l2_opNorm_sub {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (A₁₁ : Matrix ι₁ ι₁ ℂ) (A₁₂ : Matrix ι₁ ι₂ ℂ) (A₁₃ : Matrix ι₁ ι₃ ℂ)
    (A₂₁ : Matrix ι₂ ι₁ ℂ) (A₂₂ Δ : Matrix ι₂ ι₂ ℂ) (A₂₃ : Matrix ι₂ ι₃ ℂ)
    (A₃₁ : Matrix ι₃ ι₁ ℂ) (A₃₂ : Matrix ι₃ ι₂ ℂ) (A₃₃ : Matrix ι₃ ι₃ ℂ)
    {k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ Fintype.card ι₂) (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃ - lam i • 1))
    (hdvd : (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
      (threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃).charpoly) :
    let K := threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
    let K_Δ := threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃
    (toEuclideanLin (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
      (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ)).singularValues
        (k * (Fintype.card ι₂ - 1)) ≤
      ‖K_Δ - K‖ := by
  intro K K_Δ
  rw [charpoly_threeByThreeBlockMatrix_perturb] at hdvd
  rw [l2_opNorm_threeByThreeBlockMatrix_sub]
  simpa [add_sub_cancel_left] using singularValues_reducedPencil_le_l2_opNorm_sub hk hm
    (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃) (Matrix.fromRows A₁₂ A₃₂)
    (Matrix.fromCols A₂₁ A₂₃) A₂₂ (A₂₂ + Δ) lam γ hA hdvd

open scoped Matrix.Norms.L2Operator in
/-- **Global `IsLeast` optimality for the `3 × 3` middle-block perturbation (`\label{matrixk3}`,
Section 4):**
at a simple local extremum `γ_*` with full-rank singular pair `(u, v)`, `Δ_*` minimizes `‖K_Δ - K‖`
among all middle-block perturbations `Δ` with `(∏ i, (X - C (lam i))) ∣ K_Δ.charpoly`. -/
theorem optimalMiddleBlockPerturb_of_isLocalExtr_simple {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (A₁₁ : Matrix ι₁ ι₁ ℂ) (A₁₂ : Matrix ι₁ ι₂ ℂ) (A₁₃ : Matrix ι₁ ι₃ ℂ)
    (A₂₁ : Matrix ι₂ ι₁ ℂ) (A₂₂ : Matrix ι₂ ι₂ ℂ) (A₂₃ : Matrix ι₂ ι₃ ℂ)
    (A₃₁ : Matrix ι₃ ι₁ ℂ) (A₃₂ : Matrix ι₃ ι₂ ℂ) (A₃₃ : Matrix ι₃ ι₃ ℂ)
    {k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ Fintype.card ι₂) (lam : Fin k → ℂ)
    (γ_star : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃ - lam i • 1))
    (hextr : IsLocalExtr
      (fun γ : Fin k → Fin k → ℂ ↦
        (toEuclideanLin (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
          (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ)).singularValues
          (k * (Fintype.card ι₂ - 1))) γ_star)
    (hsimple : IsSimpleSingularValue
      (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
        (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ_star)
      (k * (Fintype.card ι₂ - 1)))
    {u v : Fin k × ι₂ → ℂ}
    (huv : IsUnitSingularPair
      (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
        (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ_star)
      ((toEuclideanLin (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
        (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ_star)).singularValues
        (k * (Fintype.card ι₂ - 1))) u v)
    (hV : Function.Injective (blockCols v).mulVec) :
    let α_star := (toEuclideanLin (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
      (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃)
      A₂₂ lam γ_star)).singularValues (k * (Fintype.card ι₂ - 1))
    let Δ_star := optimalBlockDelta α_star (blockCols u) (blockCols v)
    let K := threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
    let K_star := threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ_star) A₂₃ A₃₁ A₃₂ A₃₃
    IsLeast { t : ℝ |
        ∃ Δ : Matrix ι₂ ι₂ ℂ,
          (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
            (threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃).charpoly ∧
          ‖threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃ - K‖ = t }
        α_star ∧
      ‖K_star - K‖ = α_star ∧
      (∀ i : Fin k, lam i ∈ spectrum ℂ K_star) ∧
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣ K_star.charpoly := by
  intro α_star Δ_star K K_star
  obtain ⟨_, hnorm, _, hdvd⟩ := optimalSoutheastPerturb_of_isLocalExtr_simple hk hm
    (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃) (Matrix.fromRows A₁₂ A₃₂)
    (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ_star hA hextr hsimple huv hV
  have hnorm_full : ‖K_star - K‖ = α_star := by
    rw [l2_opNorm_threeByThreeBlockMatrix_sub]
    simpa [Δ_star, add_sub_cancel_left] using hnorm
  have hdvd_full :
      (∏ j : Fin k, (Polynomial.X - Polynomial.C (lam j))) ∣ K_star.charpoly := by
    rw [charpoly_threeByThreeBlockMatrix_perturb]; exact hdvd
  refine ⟨⟨⟨Δ_star, hdvd_full, hnorm_full⟩, ?_⟩, hnorm_full,
    fun i ↦ mem_spectrum_of_prod_X_sub_C_dvd_charpoly K_star lam hdvd_full i, hdvd_full⟩
  rintro t ⟨Δ, hΔdvd, rfl⟩
  exact singularValues_reducedPencil_middleBlock_le_l2_opNorm_sub
    A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ Δ A₂₃ A₃₁ A₃₂ A₃₃ hk hm lam γ_star hA hΔdvd

open scoped Matrix.Norms.L2Operator in
/-- **Unconditional `k = 2` middle-block perturbation theorem (`\label{matrixk3}`, Section 4):**
for two prescribed eigenvalues (`k = 2`), if `γ_* 0 1 ≠ 0` and `schurBlockCoupling ... 0 1` is
invertible, full column rank holds automatically and `Δ_*` is globally optimal without an explicit
`hV` hypothesis. -/
theorem optimalMiddleBlockPerturb_two_of_isLocalExtr_simple {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (A₁₁ : Matrix ι₁ ι₁ ℂ) (A₁₂ : Matrix ι₁ ι₂ ℂ) (A₁₃ : Matrix ι₁ ι₃ ℂ)
    (A₂₁ : Matrix ι₂ ι₁ ℂ) (A₂₂ : Matrix ι₂ ι₂ ℂ) (A₂₃ : Matrix ι₂ ι₃ ℂ)
    (A₃₁ : Matrix ι₃ ι₁ ℂ) (A₃₂ : Matrix ι₃ ι₂ ℂ) (A₃₃ : Matrix ι₃ ι₃ ℂ)
    (hm : 1 ≤ Fintype.card ι₂) (lam : Fin 2 → ℂ) (γ_star : Fin 2 → Fin 2 → ℂ)
    (hA : ∀ i : Fin 2, IsUnit (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃ - lam i • 1))
    (hN : IsUnit (schurBlockCoupling (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
      (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) lam 0 1))
    (hγ : γ_star 0 1 ≠ 0)
    (hextr : IsLocalExtr
      (fun γ : Fin 2 → Fin 2 → ℂ ↦
        (toEuclideanLin (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
          (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ)).singularValues
          (2 * (Fintype.card ι₂ - 1))) γ_star)
    (hsimple : IsSimpleSingularValue
      (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
        (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ_star)
      (2 * (Fintype.card ι₂ - 1)))
    {u v : Fin 2 × ι₂ → ℂ}
    (huv : IsUnitSingularPair
      (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
        (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ_star)
      ((toEuclideanLin (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
        (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ_star)).singularValues
        (2 * (Fintype.card ι₂ - 1))) u v) :
    let α_star := (toEuclideanLin (reducedPencil (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
      (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃)
      A₂₂ lam γ_star)).singularValues (2 * (Fintype.card ι₂ - 1))
    let Δ_star := optimalBlockDelta α_star (blockCols u) (blockCols v)
    let K := threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
    let K_star := threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ_star) A₂₃ A₃₁ A₃₂ A₃₃
    IsLeast { t : ℝ |
        ∃ Δ : Matrix ι₂ ι₂ ℂ,
          (∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i))) ∣
            (threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃).charpoly ∧
          ‖threeByThreeBlockMatrix A₁₁ A₁₂ A₁₃ A₂₁ (A₂₂ + Δ) A₂₃ A₃₁ A₃₂ A₃₃ - K‖ = t }
        α_star ∧
      ‖K_star - K‖ = α_star ∧
      (∀ i : Fin 2, lam i ∈ spectrum ℂ K_star) ∧
      (∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i))) ∣ K_star.charpoly := by
  have hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v :=
    conjTranspose_mul_self_eq_of_isLocalExtr_reducedPencil
      (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃) (Matrix.fromRows A₁₂ A₃₂)
      (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ_star (2 * (Fintype.card ι₂ - 1)) hA hextr hsimple huv
  have hV : Function.Injective (blockCols v).mulVec :=
    (injective_mulVec_blockCols_two (Matrix.fromBlocks A₁₁ A₁₃ A₃₁ A₃₃)
      (Matrix.fromRows A₁₂ A₃₂) (Matrix.fromCols A₂₁ A₂₃) A₂₂ lam γ_star
      hsimple.pos hA hN hγ huv hUV).1
  exact optimalMiddleBlockPerturb_of_isLocalExtr_simple
    A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ (by decide : 1 ≤ 2) hm lam γ_star hA hextr hsimple huv hV

end ThreeByThreeBlock

/-! ### Part 3: Section 5 `6 × 6` numerical setup and non-degenerate joint non-vacuity witness -/

section NumericalSetupAndWitness

open Matrix

/-- The `6 × 6` complex matrix `K` from Section 5 (lines 939–975), partitioned into `3 × 3`
blocks with sizes `n = 2`, `m = 3`, `k = 1`. -/
noncomputable def numericalSixBySixMatrix :
    Matrix ((Fin 2 ⊕ Fin 3) ⊕ Fin 1) ((Fin 2 ⊕ Fin 3) ⊕ Fin 1) ℂ :=
  threeByThreeBlockMatrix
    !![3, -5; 10, 4]
    !![4, 4, -5; 4, -9, -6]
    !![4; 7]
    !![-3, -10; 6, 2; 4, -2]
    !![9, -2, -4; -10, -1, 6; -1, 6, -1]
    !![-10; -7; 5]
    !![-1, -7]
    !![-3, 2, -6]
    !![5]

/-- The three target eigenvalues `Λ = {1, 2 - i, √3}` from Section 5 (line 936). -/
noncomputable def numericalTargetEigenvalues : Fin 3 → ℂ :=
  ![1, 2 - Complex.I, (Real.sqrt 3 : ℂ)]

/-- Verification that the middle block `A₂₂` of `numericalSixBySixMatrix` has dimension `3 × 3`
matching the `3` prescribed eigenvalues in `numericalTargetEigenvalues`. -/
theorem numericalSixBySixMatrix_middle_dim :
    Fintype.card (Fin 3) = 3 ∧
      numericalTargetEigenvalues 0 = 1 ∧
      numericalTargetEigenvalues 1 = 2 - Complex.I ∧
      numericalTargetEigenvalues 2 = (Real.sqrt 3 : ℂ) := by
  simp [numericalTargetEigenvalues]

/-- Permuting the middle `3 × 3` block of `numericalSixBySixMatrix` to the southeast via either
`Matrix.reindex` or `middleBlockSwapPerm` produces the explicit `2 × 2` southeast system. -/
theorem numericalSixBySixMatrix_reindexed :
    let A_comp : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks !![3, -5; 10, 4] !![4; 7] !![-1, -7] !![5]
    let B_num : Matrix (Fin 2 ⊕ Fin 1) (Fin 3) ℂ :=
      Matrix.fromRows !![4, 4, -5; 4, -9, -6] !![-3, 2, -6]
    let C_num : Matrix (Fin 3) (Fin 2 ⊕ Fin 1) ℂ :=
      Matrix.fromCols !![-3, -10; 6, 2; 4, -2] !![-10; -7; 5]
    let D_num : Matrix (Fin 3) (Fin 3) ℂ :=
      !![9, -2, -4; -10, -1, 6; -1, 6, -1]
    Matrix.reindex (middleBlockSwapEquiv (Fin 2) (Fin 3) (Fin 1))
        (middleBlockSwapEquiv (Fin 2) (Fin 3) (Fin 1)) numericalSixBySixMatrix =
      seBlockPerturb A_comp B_num C_num D_num ∧
    middleBlockSwapPerm ℂ (Fin 2) (Fin 3) (Fin 1) * numericalSixBySixMatrix *
        (middleBlockSwapPerm ℂ (Fin 2) (Fin 3) (Fin 1))ᵀ =
      seBlockPerturb A_comp B_num C_num D_num := by
  intro A_comp B_num C_num D_num
  have h1 :
      Matrix.reindex (middleBlockSwapEquiv (Fin 2) (Fin 3) (Fin 1))
          (middleBlockSwapEquiv (Fin 2) (Fin 3) (Fin 1)) numericalSixBySixMatrix =
        seBlockPerturb A_comp B_num C_num D_num := by
    rw [numericalSixBySixMatrix, reindex_threeByThreeBlockMatrix, seBlockPerturb_def]
  have h2 :
      middleBlockSwapPerm ℂ (Fin 2) (Fin 3) (Fin 1) * numericalSixBySixMatrix *
          (middleBlockSwapPerm ℂ (Fin 2) (Fin 3) (Fin 1))ᵀ =
        seBlockPerturb A_comp B_num C_num D_num := by
    rw [middleBlockSwapPerm_mul_mul_transpose]
    exact h1
  exact ⟨h1, h2⟩

/-- Exact verification that `A_comp - λ_i I` is invertible for every target eigenvalue
`λ_i ∈ {1, 2 - i, √3}` of the Section 5 `6 × 6` numerical problem
(`det(A_comp - λI) = -λ³ + 12λ² - 150λ + 228`, taking values `89`, `-38 + 113i`, and
`264 - 153√3`). -/
theorem numericalSixBySixMatrix_isUnit_sub (i : Fin 3) :
    IsUnit (Matrix.fromBlocks !![(3 : ℂ), -5; 10, 4] !![4; 7] !![-1, -7] !![5] -
      numericalTargetEigenvalues i • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)) := by
  let A_comp : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
    Matrix.fromBlocks !![3, -5; 10, 4] !![4; 7] !![-1, -7] !![5]
  let e3 : (Fin 2 ⊕ Fin 1) ≃ Fin 3 := finSumFinEquiv
  have hdet (z : ℂ) :
      (A_comp - z • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)).det =
        -z ^ 3 + 12 * z ^ 2 - 150 * z + 228 := by
    rw [← Matrix.det_reindex_self e3 (A_comp - z • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ))]
    have hre : Matrix.reindex e3 e3 (A_comp - z • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)) =
        !![3 - z, -5, 4; 10, 4 - z, 7; -1, -7, 5 - z] := by
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [A_comp, e3, Matrix.reindex_apply, finSumFinEquiv, Fin.addCases]
    rw [hre, Matrix.det_fin_three]
    simp; ring
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change (A_comp - numericalTargetEigenvalues i •
    (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ)).det ≠ 0
  rw [hdet]
  fin_cases i
  · simp only [numericalTargetEigenvalues]
    norm_num
  · simp only [numericalTargetEigenvalues]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.neg_re,
      Complex.mul_re] at hre
    norm_num [pow_three, pow_two] at hre
  · change -((Real.sqrt 3 : ℂ) ^ 3) + 12 * (Real.sqrt 3 : ℂ) ^ 2 -
      150 * (Real.sqrt 3 : ℂ) + 228 ≠ 0
    intro h0
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hreal : -(Real.sqrt 3) ^ 3 + 12 * (Real.sqrt 3) ^ 2 - 150 * Real.sqrt 3 + 228 = 0 := by
      exact_mod_cast h0
    have hlin : 264 = 153 * Real.sqrt 3 := by
      have hcube : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
        rw [pow_succ, hsq]
      linarith
    have hsq_eq : (264 : ℝ) ^ 2 = (153 * Real.sqrt 3) ^ 2 := congrArg (· ^ 2) hlin
    rw [mul_pow, hsq] at hsq_eq
    norm_num at hsq_eq

open scoped ComplexOrder Matrix.Norms.L2Operator in
/-- **Non-degenerate joint non-vacuity witness for
`optimalSoutheastPerturb_of_isLocalExtr_simple`:**
Constructs an explicit non-degenerate complex block system `(A, B, C, D)` with `ι₁ = Fin 1`,
`ι₂ = Fin 2`, `k = 1`, `A = !![2]`, `B = !![1, 0]`, `C = !![1; 0]`, `D = !![3, 0; 0, 2]`,
`lam = ![0]`, `γ_star = 0`, and unit singular vectors `u = v = [0, 1]ᵀ`, where
`S₁(D, 0) = diag(5/2, 2)` has simple smallest singular value `s₁(S₁(D, 0)) = 2 > 0`. Proves
under standard Lean axioms all hypotheses AND invokes
`optimalSoutheastPerturb_of_isLocalExtr_simple` to obtain the optimal perturbation
`X_star = !![3, 0; 0, 0]`, distance `‖X_star - D‖ = 2`, `IsLeast` minimality, and
`0 ∈ spectrum ℂ (seBlockPerturb A B C X_star)`. -/
theorem exists_joint_witness_optimalSoutheastPerturb :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℂ) (B : Matrix (Fin 1) (Fin 2) ℂ)
      (C : Matrix (Fin 2) (Fin 1) ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ)
      (lam : Fin 1 → ℂ) (γ_star : Fin 1 → Fin 1 → ℂ)
      (u v : Fin 1 × Fin 2 → ℂ),
      let α_star := (toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues 1
      let X_star := D + optimalBlockDelta α_star (blockCols u) (blockCols v)
      (∀ i : Fin 1, IsUnit (A - lam i • 1)) ∧
      (∀ i : Fin 1, IsUnit (schurBlockDiag A B C D lam i)) ∧
      IsLocalExtr (fun γ : Fin 1 → Fin 1 → ℂ ↦
        (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues 1) γ_star ∧
      α_star = 2 ∧
      IsSimpleSingularValue (reducedPencil A B C D lam γ_star) 1 ∧
      IsUnitSingularPair (reducedPencil A B C D lam γ_star) α_star u v ∧
      Function.Injective (blockCols v).mulVec ∧
      IsLeast { t : ℝ |
          ∃ X : Matrix (Fin 2) (Fin 2) ℂ,
            (∏ i : Fin 1, (Polynomial.X - Polynomial.C (lam i))) ∣
              (seBlockPerturb A B C X).charpoly ∧
            ‖X - D‖ = t } 2 ∧
      ‖X_star - D‖ = 2 ∧
      X_star = !![3, 0; 0, 0] ∧
      0 ∈ spectrum ℂ (seBlockPerturb A B C X_star) := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := !![2]
  let B : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]
  let C : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, 2]
  let lam : Fin 1 → ℂ := ![0]
  let u : Fin 1 × Fin 2 → ℂ := fun p ↦ if p.2 = 1 then 1 else 0
  let v : Fin 1 × Fin 2 → ℂ := u
  have hA : ∀ i : Fin 1, IsUnit (A - lam i • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    intro i; fin_cases i
    refine ⟨⟨!![2], !![(2 : ℂ)⁻¹], ?_, ?_⟩, ?_⟩
    · ext a b; fin_cases a; fin_cases b; norm_num [A, lam]
    · ext a b; fin_cases a; fin_cases b; norm_num [A, lam]
    · ext a b; fin_cases a; fin_cases b; norm_num [A, lam]
  have hM0_eq : schurBlockDiag A B C D lam 0 = !![(5 / 2 : ℂ), 0; 0, 2] := by
    ext a b
    simp only [schurBlockDiag_def, lam, Matrix.cons_val_zero, zero_smul, sub_zero,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]
    have hAinv : A⁻¹ = !![(2 : ℂ)⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      ext r s; fin_cases r; fin_cases s; norm_num [A]
    rw [hAinv]
    fin_cases a <;> fin_cases b <;> norm_num [A, B, C, D]
  have hM : ∀ i : Fin 1, IsUnit (schurBlockDiag A B C D lam i) := by
    intro i; fin_cases i
    change IsUnit (schurBlockDiag A B C D lam 0)
    rw [hM0_eq]
    refine ⟨⟨!![(5 / 2 : ℂ), 0; 0, 2], !![(2 / 5 : ℂ), 0; 0, (2 : ℂ)⁻¹], ?_, ?_⟩, rfl⟩
    · ext a b; fin_cases a <;> fin_cases b <;> norm_num
    · ext a b; fin_cases a <;> fin_cases b <;> norm_num
  have hS_const : ∀ γ : Fin 1 → Fin 1 → ℂ,
      reducedPencil A B C D lam γ = reducedPencil A B C D lam 0 := by
    intro γ
    exact reducedPencil_congr_upper A B C D lam hA
      (fun i j hij ↦ by fin_cases i; fin_cases j; omega)
  let e : Fin 2 ≃ Fin 1 × Fin 2 := (finProdFinEquiv : Fin 1 × Fin 2 ≃ Fin 2).symm
  let D₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (![(5 / 2 : ℂ), 2])
  have hS0_diag : Matrix.reindex e.symm e.symm (reducedPencil A B C D lam 0) = D₀ := by
    ext a b
    rw [Matrix.reindex_apply, Equiv.symm_symm]
    fin_cases a <;> fin_cases b
    · change reducedPencil A B C D lam 0 (0, 0) (0, 0) = D₀ 0 0
      rw [reducedPencil_block_self A B C D lam 0 hA 0 0 0]; simp [D₀, hM0_eq]
    · change reducedPencil A B C D lam 0 (0, 0) (0, 1) = D₀ 0 1
      rw [reducedPencil_block_self A B C D lam 0 hA 0 0 1]; simp [D₀, hM0_eq]
    · change reducedPencil A B C D lam 0 (0, 1) (0, 0) = D₀ 1 0
      rw [reducedPencil_block_self A B C D lam 0 hA 0 1 0]; simp [D₀, hM0_eq]
    · change reducedPencil A B C D lam 0 (0, 1) (0, 1) = D₀ 1 1
      rw [reducedPencil_block_self A B C D lam 0 hA 0 1 1]; simp [D₀, hM0_eq]
  have hsv_eq : ∀ j : ℕ,
      (toEuclideanLin (reducedPencil A B C D lam 0)).singularValues j =
        (toEuclideanLin D₀).singularValues j := by
    intro j
    let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1 × Fin 2) :=
      { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ e.symm)
        invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ e)
        left_inv := fun x ↦ by ext p; simp
        right_inv := fun y ↦ by ext q; simp
        map_add' := fun _ _ ↦ by ext q; simp
        map_smul' := fun _ _ ↦ by ext q; simp
        norm_map' := fun x ↦ by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          simp only [EuclideanSpace.norm_sq_eq]
          exact Equiv.sum_comp e.symm fun p ↦ ‖x.ofLp p‖ ^ 2 }
    have hU (x : EuclideanSpace ℂ (Fin 2)) (q : Fin 1 × Fin 2) :
        (U x).ofLp q = x.ofLp (e.symm q) := rfl
    have hU_symm (y : EuclideanSpace ℂ (Fin 1 × Fin 2)) (p : Fin 2) :
        (U.symm y).ofLp p = y.ofLp (e p) := rfl
    have hconj :
        toEuclideanLin D₀ =
          (U.symm : EuclideanSpace ℂ (Fin 1 × Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ∘ₗ
            toEuclideanLin (reducedPencil A B C D lam 0) ∘ₗ
            (U : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1 × Fin 2)) := by
      rw [← hS0_diag]
      refine LinearMap.ext fun x ↦ ?_; ext p
      simp only [LinearMap.coe_comp, Function.comp_apply,
        toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
        Matrix.reindex_apply, Equiv.symm_symm]
      change ∑ j : Fin 2, reducedPencil A B C D lam 0 (e p) (e j) * x.ofLp (e.symm (e j)) =
        (U.symm (WithLp.toLp 2 (reducedPencil A B C D lam 0 *ᵥ (U x).ofLp))).ofLp p
      rw [hU_symm]
      simp only [mulVec, dotProduct, hU]
      simpa [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
        (Equiv.sum_comp e.symm
          (fun j : Fin 2 ↦ reducedPencil A B C D lam 0 (e p) (e j) * x.ofLp j)).symm
    rw [hconj, LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  have hsv_diag (j : Fin 2) :
      (toEuclideanLin D₀).singularValues j = if (j : ℕ) = 0 then (5 / 2 : ℝ) else 2 := by
    let μ : Fin 2 → ℝ := fun r ↦ if (r : ℕ) = 0 then (5 / 2 : ℝ) ^ 2 else 2 ^ 2
    have hμ_anti : Antitone μ := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab <;> norm_num [μ]
    let b₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    have hadj :
        LinearMap.adjoint (toEuclideanLin D₀) ∘ₗ toEuclideanLin D₀ = (D₀ᴴ * D₀).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change toLpLin 2 2 D₀ᴴ ∘ₗ toLpLin 2 2 D₀ = toLpLin 2 2 (D₀ᴴ * D₀)
      exact (Matrix.toLpLin_mul_same 2 D₀ᴴ D₀).symm
    have he :
        ∀ r : Fin 2,
          (LinearMap.adjoint (toEuclideanLin D₀) ∘ₗ toEuclideanLin D₀) (b₂ r) =
            (μ r : ℂ) • b₂ r := by
      intro r
      rw [hadj]; apply WithLp.ofLp_injective 2; ext i
      fin_cases r <;> fin_cases i <;>
        simp [D₀, b₂, μ, EuclideanSpace.basisFun_apply, toLpLin_apply, Complex.conj_ofNat] <;>
        norm_num
    have hsq := (toEuclideanLin D₀).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      b₂ hμ_anti he j
    fin_cases j <;>
      · simp only [↓reduceIte, one_ne_zero, μ] at hsq ⊢
        nlinarith [(toEuclideanLin D₀).singularValues_nonneg 0,
          (toEuclideanLin D₀).singularValues_nonneg 1]
  have hα_eq : (toEuclideanLin (reducedPencil A B C D lam 0)).singularValues 1 = 2 := by
    have h1 := hsv_diag 1
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at h1
    rw [hsv_eq 1, h1]
  have hsimple : IsSimpleSingularValue (reducedPencil A B C D lam 0) 1 := by
    refine Set.ncard_eq_one.mpr ⟨1, Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, fun j hj ↦ ?_⟩⟩
    change (toEuclideanLin (reducedPencil A B C D lam 0)).singularValues j =
      (toEuclideanLin (reducedPencil A B C D lam 0)).singularValues 1 at hj
    rw [hsv_eq j, hα_eq] at hj
    by_cases hjlt : j < 2
    · interval_cases j
      · have h0 := hsv_diag 0
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte] at h0
        linarith
      · rfl
    · have hzero : (toEuclideanLin D₀).singularValues j = 0 := by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
        refine (Submodule.finrank_le _).trans ?_
        rw [finrank_euclideanSpace, Fintype.card_fin]
        omega
      linarith
  have hextr : IsLocalExtr (fun γ : Fin 1 → Fin 1 → ℂ ↦
      (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues 1) 0 :=
    Or.inl (Filter.Eventually.of_forall fun γ ↦ by dsimp only; rw [hS_const γ])
  have hS0_entry (i j : Fin 1) (r s : Fin 2) :
      reducedPencil A B C D lam 0 (i, r) (j, s) = D₀ r s := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [reducedPencil_block_self A B C D lam 0 hA 0 r s, hM0_eq]
    fin_cases r <;> fin_cases s <;> simp [D₀]
  have huv : IsUnitSingularPair (reducedPencil A B C D lam 0)
      ((toEuclideanLin (reducedPencil A B C D lam 0)).singularValues 1) u v := by
    rw [hα_eq, isUnitSingularPair_def]
    have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_one,
        Fin.sum_univ_two]
      simp [u]
    refine ⟨hu_norm, hu_norm, ?_, ?_⟩
    · ext ⟨i, r⟩; obtain rfl : i = 0 := Subsingleton.elim _ _
      dsimp only [mulVec, dotProduct]
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, hS0_entry, hS0_entry]
      fin_cases r <;> simp [D₀, u, v]
    · ext ⟨i, r⟩; obtain rfl : i = 0 := Subsingleton.elim _ _
      dsimp only [mulVec, dotProduct]
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply, hS0_entry]
      fin_cases r <;> simp [D₀, u, v]
  have hV_inj : Function.Injective (blockCols v).mulVec := by
    intro c₁ c₂ hc
    have h1 := congrFun hc 1
    simp only [mulVec, dotProduct, Fin.sum_univ_one, blockCols_apply, v, u, ↓reduceIte,
      one_mul] at h1
    ext i; fin_cases i; exact h1
  obtain ⟨hleast, hnorm, hspec, _⟩ := optimalSoutheastPerturb_of_isLocalExtr_simple
    (by decide : 1 ≤ 1) (by decide : 1 ≤ Fintype.card (Fin 2)) A B C D lam 0 hA
    (by simpa using hextr) (by simpa using hsimple) (by simpa using huv) hV_inj
  let α_star := (toEuclideanLin (reducedPencil A B C D lam 0)).singularValues 1
  let X_star := D + optimalBlockDelta α_star (blockCols u) (blockCols v)
  have hVgram : (blockCols v)ᴴ * blockCols v = 1 := by
    ext a b; fin_cases a; fin_cases b
    simp [Matrix.mul_apply, blockCols_apply, v, u]
  have hVpinv : (blockCols v).pinv = (blockCols v)ᴴ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hV_inj, hVgram, inv_one, Matrix.one_mul]
  have hX_eq : X_star = !![3, 0; 0, 0] := by
    dsimp only [X_star, α_star]
    rw [optimalBlockDelta_def, hα_eq, hVpinv]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [D, Matrix.mul_apply, blockCols_apply, u, v]
  have hspec0 : (0 : ℂ) ∈ spectrum ℂ (seBlockPerturb A B C X_star) := by
    simpa [lam] using hspec 0
  refine ⟨A, B, C, D, lam, 0, u, v, hA, hM, hextr, hα_eq, hsimple, huv, hV_inj, ?_, ?_, hX_eq,
    hspec0⟩
  · simpa [hα_eq] using hleast
  · simpa [α_star, X_star, hα_eq] using hnorm

end NumericalSetupAndWitness

end Papers.arxiv_2510_18486
