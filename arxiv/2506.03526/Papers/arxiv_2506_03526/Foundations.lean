module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2506_03526.Defs

import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Augmented Formulations, Block Partitions, and Sampling Distributions

This module formalizes the matrix identities, augmented Tikhonov least-squares equivalences,
block-partition identities, and block-sampling probability mass functions from Sections 2–3 of
Cen, Zhang, and Zhong, *A randomized progressive iterative regularization method for data fitting
problems* (`arXiv:2506.03526`):

1. **Blending curve and surface matrix representations**: `fittingCurve_eq_collocation_mulVec`
   and `fittingSurface_eq_collocation_mul`.
2. **Frobenius squared norm identities and augmented Tikhonov equivalences**:
   `frobenius_norm_sq_eq_sum`, `frobenius_norm_sq_eq_trace_transpose_mul`,
   `frobenius_norm_sq_eq_trace_mul_transpose`, `frobenius_norm_sq_pos_iff`,
   `transpose_augCurveMatrix_mul_self`, `transpose_augCurveMatrix_mulVec_augCurveVec`,
   `injective_mulVec_augCurveMatrix_of_pos`, `augCurve_norm_sq_eq`, `augCurve_frobenius_sq_eq`,
   `transpose_augSurfaceLeft_mul_target_mul_augSurfaceRight`, and `augSurface_frobenius_sq_eq`.
3. **Block partitions, column submatrices, and block-sampling PMFs**: `sum_colBlockProj`,
   `colBlockSubmatrix_mul_transpose`, `sum_colBlockSubmatrix_mul_transpose`,
   `frobenius_norm_sq_colBlockSubmatrix`, `sum_frobenius_norm_sq_colBlockSubmatrix`,
   `mul_colBlockProj_eq_zero_of_frobenius_norm_sq_eq_zero`, `rpiaBlockPMF`, and
   `rpiaBlockPMF_collocation_apply`.

## Main declarations

- `Papers.arxiv_2506_03526.fittingCurve_eq_collocation_mulVec`,
  `Papers.arxiv_2506_03526.fittingSurface_eq_collocation_mul`.
- `Papers.arxiv_2506_03526.augCurve_norm_sq_eq`,
  `Papers.arxiv_2506_03526.augCurve_frobenius_sq_eq`,
  `Papers.arxiv_2506_03526.augSurface_frobenius_sq_eq`.
- `Papers.arxiv_2506_03526.sum_colBlockSubmatrix_mul_transpose`,
  `Papers.arxiv_2506_03526.sum_frobenius_norm_sq_colBlockSubmatrix`,
  `Papers.arxiv_2506_03526.rpiaBlockPMF`,
  `Papers.arxiv_2506_03526.rpiaBlockPMF_collocation_apply`.

## Source correspondence

- `2025_data_fitting_01.tex`, Sections 2 and 3 (eqs. `(3.3)`, `(3.8)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_03526

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Blending curve and surface collocation identities -/

section BlendingCollocation

/-- Curve evaluation at sample node `x h` in coordinate `c` equals `(A *ᵥ p_c) h` where `A` is
the collocation matrix `collocationMatrix μ x`. -/
theorem fittingCurve_eq_collocation_mulVec {κ ι : Type*} [Fintype ι] {d : ℕ} (μ : ι → ℝ → ℝ)
    (x : κ → ℝ) (p : ι → Fin d → ℝ) (h : κ) (c : Fin d) :
    fittingCurve μ p (x h) c = (collocationMatrix μ x *ᵥ fun i ↦ p i c) h := by
  simp [Matrix.mulVec, dotProduct]

/-- Surface evaluation at sample grid `(x h, y l)` in coordinate `c` equals `(A * P_c * Bᵀ) h l`
where `A = collocationMatrix μ x` and `B = collocationMatrix ν y`. -/
theorem fittingSurface_eq_collocation_mul {κ₁ κ₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {d : ℕ} (μ : ι₁ → ℝ → ℝ) (ν : ι₂ → ℝ → ℝ) (x : κ₁ → ℝ) (y : κ₂ → ℝ)
    (P : ι₁ → ι₂ → Fin d → ℝ) (h : κ₁) (l : κ₂) (c : Fin d) :
    fittingSurface μ ν P (x h) (y l) c =
      (collocationMatrix μ x * Matrix.of (fun i j ↦ P i j c) * (collocationMatrix ν y)ᵀ) h l := by
  simp only [fittingSurface_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    collocationMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end BlendingCollocation

/-! ### 2. Frobenius squared norm helpers and augmented Tikhonov problems -/

section FrobeniusAndAugmented

/-- Squared Frobenius norm of `M : Matrix m n ℝ` equals the double sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [sq]

/-- Squared Frobenius norm of `M : Matrix m n ℝ` equals `trace (Mᵀ * M)`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [frobenius_norm_sq_eq_sum, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- Squared Frobenius norm of `M : Matrix m n ℝ` equals `trace (M * Mᵀ)`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (M * Mᵀ).trace := by
  rw [frobenius_norm_sq_eq_sum, Matrix.trace]
  simp [Matrix.mul_apply, sq]

private lemma frobenius_norm_sq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = 0 ↔ M = 0 := by
  simp

/-- Strictly positive squared Frobenius norm iff `M ≠ 0`. -/
theorem frobenius_norm_sq_pos_iff {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 < ‖M‖ ^ 2 ↔ M ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  exact ⟨fun h ↦ (frobenius_norm_sq_eq_zero_iff M).not.mp h.2,
    fun h ↦ ⟨sq_nonneg _, (frobenius_norm_sq_eq_zero_iff M).not.mpr h⟩⟩

/-- Gram matrix identity `Âᵀ * Â = Aᵀ * A + lam • (Γᵀ * Γ)` for `0 ≤ lam`. -/
theorem transpose_augCurveMatrix_mul_self {m k n : Type*} [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (Γ : Matrix k n ℝ) :
    (augCurveMatrix A lam Γ)ᵀ * augCurveMatrix A lam Γ = Aᵀ * A + lam • (Γᵀ * Γ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, augCurveMatrix_inl,
    augCurveMatrix_inr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  calc (Real.sqrt lam * Γ r i) * (Real.sqrt lam * Γ r j)
      = (Real.sqrt lam * Real.sqrt lam) * (Γ r i * Γ r j) := by ring
    _ = lam * (Γ r i * Γ r j) := by rw [Real.mul_self_sqrt hlam]

/-- Right-hand normal product `Âᵀ *ᵥ q̂ = Aᵀ *ᵥ q`. -/
theorem transpose_augCurveMatrix_mulVec_augCurveVec {m k n : Type*} [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (lam : ℝ) (Γ : Matrix k n ℝ) (q : m → ℝ) :
    (augCurveMatrix A lam Γ)ᵀ *ᵥ augCurveVec (k := k) q = Aᵀ *ᵥ q := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- If `0 < lam` and `Γ` has full column rank (`Function.Injective Γ.mulVec`), then the
augmented design matrix `augCurveMatrix A lam Γ` also has full column rank. -/
theorem injective_mulVec_augCurveMatrix_of_pos {m k n : Type*} [Fintype n]
    (A : Matrix m n ℝ) {lam : ℝ} (hlam : 0 < lam) {Γ : Matrix k n ℝ}
    (hΓ : Function.Injective Γ.mulVec) :
    Function.Injective (augCurveMatrix A lam Γ).mulVec := by
  intro x y hxy
  apply hΓ
  ext j
  have hj := congr_fun hxy (Sum.inr j)
  have hmul : ∀ z : n → ℝ, (augCurveMatrix A lam Γ *ᵥ z) (Sum.inr j) =
      Real.sqrt lam * (Γ *ᵥ z) j := by
    intro z
    simp only [Matrix.mulVec, dotProduct, augCurveMatrix_inr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [hmul x, hmul y] at hj
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr hlam).ne' hj

/-- Exact equivalence of the curve Tikhonov objective and the augmented least-squares
objective for `0 ≤ lam`. -/
theorem augCurve_norm_sq_eq {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (Γ : Matrix k n ℝ) (q : m → ℝ) (p : n → ℝ) :
    ∑ r : m ⊕ k, ((augCurveMatrix A lam Γ *ᵥ p - augCurveVec (k := k) q) r) ^ 2 =
      ∑ i : m, ((A *ᵥ p - q) i) ^ 2 + lam * ∑ j : k, ((Γ *ᵥ p) j) ^ 2 := by
  rw [Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (augCurveMatrix A lam Γ *ᵥ p) (Sum.inl i) = (A *ᵥ p) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [Pi.sub_apply, Pi.sub_apply, hmul, augCurveVec_inl]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (augCurveMatrix A lam Γ *ᵥ p) (Sum.inr j) = Real.sqrt lam * (Γ *ᵥ p) j := by
      simp only [Matrix.mulVec, dotProduct, augCurveMatrix_inr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    rw [Pi.sub_apply, hmul, augCurveVec_inr, sub_zero, mul_pow, Real.sq_sqrt hlam]

/-- Exact Frobenius-norm equivalence between the multi-coordinate curve Tikhonov objective
`‖A * P - Q‖ ^ 2 + lam * ‖Γ * P‖ ^ 2` and the augmented matrix least-squares objective
`‖augCurveMatrix A lam Γ * P - augCurveMatTarget Q‖ ^ 2` for `0 ≤ lam`. -/
theorem augCurve_frobenius_sq_eq {m k n c : Type*} [Fintype m] [Fintype k] [Fintype n]
    [Fintype c] (A : Matrix m n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (Γ : Matrix k n ℝ)
    (Q : Matrix m c ℝ) (P : Matrix n c ℝ) :
    ‖augCurveMatrix A lam Γ * P - augCurveMatTarget (k := k) Q‖ ^ 2 =
      ‖A * P - Q‖ ^ 2 + lam * ‖Γ * P‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    Fintype.sum_sum_type, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hmul : (augCurveMatrix A lam Γ * P) (Sum.inl i) s = (A * P) i s := by
      simp [Matrix.mul_apply]
    rw [Matrix.sub_apply, Matrix.sub_apply, hmul, augCurveMatTarget_inl]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmul : (augCurveMatrix A lam Γ * P) (Sum.inr j) s = Real.sqrt lam * (Γ * P) j s := by
      simp only [Matrix.mul_apply, augCurveMatrix_inr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ mul_assoc _ _ _
    rw [Matrix.sub_apply, hmul, augCurveMatTarget_inr, sub_zero, mul_pow, Real.sq_sqrt hlam]

/-- Normal matrix product `Âᵀ * Q̂ * B̂ = Aᵀ * Q * B` for the augmented surface problem. -/
theorem transpose_augSurfaceLeft_mul_target_mul_augSurfaceRight {m p k₁ k₂ n₁ n₂ : Type*}
    [Fintype m] [Fintype p] [Fintype k₁] [Fintype k₂] (A : Matrix m n₁ ℝ) (B : Matrix p n₂ ℝ)
    (lam : ℝ) (Lu : Matrix k₁ n₁ ℝ) (Lv : Matrix k₂ n₂ ℝ) (Q : Matrix m p ℝ) :
    (augSurfaceLeft A lam Lu)ᵀ * augSurfaceTarget Q * augSurfaceRight B lam Lv =
      Aᵀ * Q * B := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, augSurfaceLeft_inl,
    augSurfaceLeft_inr, augSurfaceRight_inl, augSurfaceRight_inr, augSurfaceTarget_inl_inl,
    augSurfaceTarget_inl_inr, augSurfaceTarget_inr_inl, augSurfaceTarget_inr_inr, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero]

/-- Exact equivalence of the regularized tensor surface objective and the augmented tensor
least-squares objective for `0 ≤ lam`. -/
theorem augSurface_frobenius_sq_eq {m p k₁ k₂ n₁ n₂ : Type*} [Fintype m] [Fintype p]
    [Fintype k₁] [Fintype k₂] [Fintype n₁] [Fintype n₂] (A : Matrix m n₁ ℝ) (B : Matrix p n₂ ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (Lu : Matrix k₁ n₁ ℝ) (Lv : Matrix k₂ n₂ ℝ)
    (Q : Matrix m p ℝ) (P : Matrix n₁ n₂ ℝ) :
    ‖augSurfaceLeft A lam Lu * P * (augSurfaceRight B lam Lv)ᵀ -
        augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q‖ ^ 2 =
      ‖A * P * Bᵀ - Q‖ ^ 2 + lam * ‖A * P * Lvᵀ‖ ^ 2 + lam * ‖Lu * P * Bᵀ‖ ^ 2 +
        lam ^ 2 * ‖Lu * P * Lvᵀ‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Fintype.sum_sum_type]
  have h1 : ∀ i : m,
      ∑ j : p ⊕ k₂, ((augSurfaceLeft A lam Lu * P * (augSurfaceRight B lam Lv)ᵀ -
        augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q) (Sum.inl i) j) ^ 2 =
      ∑ j : p, ((A * P * Bᵀ - Q) i j) ^ 2 + lam * ∑ j : k₂, ((A * P * Lvᵀ) i j) ^ 2 := by
    intro i
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : (augSurfaceLeft A lam Lu * P * (augSurfaceRight B lam Lv)ᵀ)
          (Sum.inl i) (Sum.inl j) = (A * P * Bᵀ) i j := by
        simp [Matrix.mul_apply]
      rw [Matrix.sub_apply, Matrix.sub_apply, augSurfaceTarget_inl_inl, hmul]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : (augSurfaceLeft A lam Lu * P * (augSurfaceRight B lam Lv)ᵀ)
          (Sum.inl i) (Sum.inr j) = Real.sqrt lam * (A * P * Lvᵀ) i j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, augSurfaceLeft_inl,
          augSurfaceRight_inr, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      have hsub : (augSurfaceLeft A lam Lu * P * (augSurfaceRight B lam Lv)ᵀ -
          augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q) (Sum.inl i) (Sum.inr j) =
          Real.sqrt lam * (A * P * Lvᵀ) i j := by
        rw [Matrix.sub_apply, augSurfaceTarget_inl_inr, sub_zero, hmul]
      rw [hsub, mul_pow, Real.sq_sqrt hlam]
  have h2 : ∀ i : k₁,
      ∑ j : p ⊕ k₂, ((augSurfaceLeft A lam Lu * P * (augSurfaceRight B lam Lv)ᵀ -
        augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q) (Sum.inr i) j) ^ 2 =
      lam * ∑ j : p, ((Lu * P * Bᵀ) i j) ^ 2 +
        lam ^ 2 * ∑ j : k₂, ((Lu * P * Lvᵀ) i j) ^ 2 := by
    intro i
    rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : (augSurfaceLeft A lam Lu * P * (augSurfaceRight B lam Lv)ᵀ)
          (Sum.inr i) (Sum.inl j) = Real.sqrt lam * (Lu * P * Bᵀ) i j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, augSurfaceLeft_inr,
          augSurfaceRight_inl, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      have hsub : (augSurfaceLeft A lam Lu * P * (augSurfaceRight B lam Lv)ᵀ -
          augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q) (Sum.inr i) (Sum.inl j) =
          Real.sqrt lam * (Lu * P * Bᵀ) i j := by
        rw [Matrix.sub_apply, augSurfaceTarget_inr_inl, sub_zero, hmul]
      rw [hsub, mul_pow, Real.sq_sqrt hlam]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmul : (augSurfaceLeft A lam Lu * P * (augSurfaceRight B lam Lv)ᵀ)
          (Sum.inr i) (Sum.inr j) = lam * (Lu * P * Lvᵀ) i j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, augSurfaceLeft_inr,
          augSurfaceRight_inr]
        calc ∑ x : n₂, (∑ y : n₁, Real.sqrt lam * Lu i y * P y x) * (Real.sqrt lam * Lv j x)
            = ∑ x : n₂, (Real.sqrt lam * Real.sqrt lam) *
                ((∑ y : n₁, Lu i y * P y x) * Lv j x) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                have hpull : ∑ y : n₁, Real.sqrt lam * Lu i y * P y x =
                    Real.sqrt lam * ∑ y : n₁, Lu i y * P y x := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _
                rw [hpull]
                ring
          _ = lam * (Lu * P * Lvᵀ) i j := by
                rw [Real.mul_self_sqrt hlam, ← Finset.mul_sum]
                simp [Matrix.mul_apply]
      have hsub : (augSurfaceLeft A lam Lu * P * (augSurfaceRight B lam Lv)ᵀ -
          augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q) (Sum.inr i) (Sum.inr j) =
          lam * (Lu * P * Lvᵀ) i j := by
        rw [Matrix.sub_apply, augSurfaceTarget_inr_inr, sub_zero, hmul]
      rw [hsub, mul_pow]
  simp_rw [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end FrobeniusAndAugmented

/-! ### 3. Block partitions, column submatrices, and block-sampling PMFs -/

section BlockPartitions

/-- Summing `colBlockProj (P.block i)` over a `BlockPartition` yields the identity matrix. -/
theorem sum_colBlockProj {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (P : BlockPartition ι α) : ∑ i : ι, colBlockProj (P.block i) = 1 := by
  ext a b
  simp only [Matrix.sum_apply, colBlockProj_apply, Matrix.one_apply]
  rcases eq_or_ne a b with rfl | hab
  · simp only [↓reduceIte]
    obtain ⟨i₀, hi₀, huniq⟩ := P.existsUnique_mem a
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro j _ hj
      have hnot : a ∉ P.block j := fun hmem ↦ hj (huniq j hmem)
      simp [hnot]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
  · simp [hab]

/-- The Gram outer product `M_{:, S} * M_{:, S}ᵀ` equals `M * colBlockProj S * Mᵀ`. -/
theorem colBlockSubmatrix_mul_transpose {m α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix m α ℝ) (S : Finset α) :
    colBlockSubmatrix M S * (colBlockSubmatrix M S)ᵀ = M * colBlockProj S * Mᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, colBlockSubmatrix_apply, colBlockProj_def,
    Finset.univ_eq_attach]
  rw [Finset.sum_attach S (fun a ↦ M i a * M j a)]
  have hrhs : ∑ x : α, (∑ k : α, M i k * Matrix.diagonal (fun c ↦ if c ∈ S then 1 else 0) k x) *
      M j x = ∑ x : α, (if x ∈ S then M i x * M j x else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp only [Matrix.diagonal_apply_eq]; split_ifs <;> ring
    · intro k _ hk; simp [Matrix.diagonal_apply_ne _ hk]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  rw [hrhs, Finset.sum_ite_mem, Finset.univ_inter]

/-- Summing `M_{:, U_i} * M_{:, U_i}ᵀ` over a `BlockPartition` yields `M * Mᵀ`. -/
theorem sum_colBlockSubmatrix_mul_transpose {m ι α : Type*} [Fintype ι] [Fintype α]
    (M : Matrix m α ℝ) (P : BlockPartition ι α) :
    ∑ i : ι, colBlockSubmatrix M (P.block i) * (colBlockSubmatrix M (P.block i))ᵀ = M * Mᵀ := by
  classical
  simp_rw [colBlockSubmatrix_mul_transpose]
  calc ∑ i : ι, M * colBlockProj (P.block i) * Mᵀ
      = (∑ i : ι, M * colBlockProj (P.block i)) * Mᵀ := (Matrix.sum_mul _ _ _).symm
    _ = (M * ∑ i : ι, colBlockProj (P.block i)) * Mᵀ := by rw [← Matrix.mul_sum]
    _ = M * Mᵀ := by rw [sum_colBlockProj, Matrix.mul_one]

/-- Squared Frobenius norm of `M_{:, S}` equals `∑ j ∈ S, ∑ r, (M r j)^2`. -/
theorem frobenius_norm_sq_colBlockSubmatrix {m α : Type*} [Fintype m] (M : Matrix m α ℝ)
    (S : Finset α) : ‖colBlockSubmatrix M S‖ ^ 2 = ∑ j ∈ S, ∑ r : m, (M r j) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  simp only [colBlockSubmatrix_apply, Finset.univ_eq_attach]
  exact Finset.sum_attach S (fun j ↦ ∑ r : m, (M r j) ^ 2)

/-- Partition of squared Frobenius norm across a `BlockPartition`:
`∑ i, ‖M_{:, U_i}‖_F² = ‖M‖_F²`. -/
theorem sum_frobenius_norm_sq_colBlockSubmatrix {m ι α : Type*} [Fintype m] [Fintype ι]
    [Fintype α] (M : Matrix m α ℝ) (P : BlockPartition ι α) :
    ∑ i : ι, ‖colBlockSubmatrix M (P.block i)‖ ^ 2 = ‖M‖ ^ 2 := by
  have h1 : ∀ i : ι, ‖colBlockSubmatrix M (P.block i)‖ ^ 2 =
      (colBlockSubmatrix M (P.block i) * (colBlockSubmatrix M (P.block i))ᵀ).trace :=
    fun i ↦ frobenius_norm_sq_eq_trace_mul_transpose _
  simp_rw [h1]
  rw [← Matrix.trace_sum, sum_colBlockSubmatrix_mul_transpose,
    ← frobenius_norm_sq_eq_trace_mul_transpose]

/-- If `‖colBlockSubmatrix M S‖ ^ 2 = 0`, then `M * colBlockProj S = 0`. -/
theorem mul_colBlockProj_eq_zero_of_frobenius_norm_sq_eq_zero {m α : Type*} [Fintype m]
    [Fintype α] [DecidableEq α] {M : Matrix m α ℝ} {S : Finset α}
    (h0 : ‖colBlockSubmatrix M S‖ ^ 2 = 0) : M * colBlockProj S = 0 := by
  have hsub : colBlockSubmatrix M S = 0 := (frobenius_norm_sq_eq_zero_iff _).mp h0
  ext i j
  simp only [colBlockProj_def, Matrix.mul_diagonal, Matrix.zero_apply, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · simpa using congr_fun (congr_fun hsub i) ⟨j, hj⟩
  · rfl

/-- The block-sampling probability distribution `P(Index = i) = ‖M_{:, U_i}‖_F² / ‖M‖_F²`
(well-defined whenever `M ≠ 0`). -/
noncomputable def rpiaBlockPMF {m ι α : Type*} [Fintype m] [Fintype ι] [Fintype α]
    (M : Matrix m α ℝ) (P : BlockPartition ι α) (hM : M ≠ 0) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (‖colBlockSubmatrix M (P.block i)‖ ^ 2 / ‖M‖ ^ 2)) (by
    have hpos : 0 < ‖M‖ ^ 2 := (frobenius_norm_sq_pos_iff M).mpr hM
    have hsum : ∑ i : ι, ‖colBlockSubmatrix M (P.block i)‖ ^ 2 / ‖M‖ ^ 2 = 1 := by
      rw [← Finset.sum_div, sum_frobenius_norm_sq_colBlockSubmatrix, div_self hpos.ne']
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)),
      hsum, ENNReal.ofReal_one])

/-- Definitional formula for `rpiaBlockPMF`. -/
theorem rpiaBlockPMF_def {m ι α : Type*} [Fintype m] [Fintype ι] [Fintype α]
    (M : Matrix m α ℝ) (P : BlockPartition ι α) (hM : M ≠ 0) :
    rpiaBlockPMF M P hM = PMF.ofFintype
      (fun i ↦ ENNReal.ofReal (‖colBlockSubmatrix M (P.block i)‖ ^ 2 / ‖M‖ ^ 2)) (by
        have hpos : 0 < ‖M‖ ^ 2 := (frobenius_norm_sq_pos_iff M).mpr hM
        have hsum : ∑ i : ι, ‖colBlockSubmatrix M (P.block i)‖ ^ 2 / ‖M‖ ^ 2 = 1 := by
          rw [← Finset.sum_div, sum_frobenius_norm_sq_colBlockSubmatrix, div_self hpos.ne']
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)),
          hsum, ENNReal.ofReal_one]) := by rfl

/-- Probability value of `rpiaBlockPMF` at index `i`. -/
@[simp, grind =]
theorem rpiaBlockPMF_apply {m ι α : Type*} [Fintype m] [Fintype ι] [Fintype α]
    (M : Matrix m α ℝ) (P : BlockPartition ι α) (hM : M ≠ 0) (i : ι) :
    (rpiaBlockPMF M P hM i).toReal = ‖colBlockSubmatrix M (P.block i)‖ ^ 2 / ‖M‖ ^ 2 := by
  rw [rpiaBlockPMF_def, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Zero-weight blocks occur with probability zero under `rpiaBlockPMF`. -/
theorem rpiaBlockPMF_eq_zero_of_submatrix_eq_zero {m ι α : Type*} [Fintype m] [Fintype ι]
    [Fintype α] (M : Matrix m α ℝ) (P : BlockPartition ι α) (hM : M ≠ 0)
    {i : ι} (hi : ‖colBlockSubmatrix M (P.block i)‖ ^ 2 = 0) :
    rpiaBlockPMF M P hM i = 0 := by
  rw [rpiaBlockPMF_def, PMF.ofFintype_apply, hi, zero_div, ENNReal.ofReal_zero]

/-- Block-sampling probability expressed directly in terms of blending basis evaluations
`μ i (x h)` at collocation nodes `x : κ → ℝ`. -/
theorem rpiaBlockPMF_collocation_apply {κ ι α : Type*} [Fintype κ] [Fintype ι] [Fintype α]
    (μ : α → ℝ → ℝ) (x : κ → ℝ) (P : BlockPartition ι α)
    (hne : collocationMatrix μ x ≠ 0) (idx : ι) :
    (rpiaBlockPMF (collocationMatrix μ x) P hne idx).toReal =
      (∑ i ∈ P.block idx, ∑ h : κ, (μ i (x h)) ^ 2) /
        (∑ i : α, ∑ h : κ, (μ i (x h)) ^ 2) := by
  rw [rpiaBlockPMF_apply, frobenius_norm_sq_colBlockSubmatrix, frobenius_norm_sq_eq_sum]
  simp only [collocationMatrix_apply]
  congr 1
  exact Finset.sum_comm

end BlockPartitions

end Papers.arxiv_2506_03526
