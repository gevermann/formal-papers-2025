module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malena Sabaté Landman, "Flexible inner-product free Krylov methods for inverse problems",
arXiv:2510.18853 (v1), https://arxiv.org/abs/2510.18853v1. Original paper copyright (c) 2025 the
author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.PseudoinverseNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import PaperLib.Optimization.Control.DiscreteH2.PinvSpectral

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.InnerProductSpace.BlockSum

/-!
# Spectral Conditioning, Pseudoinverse Duality, and Block-Diagonal Singular Value Calculus

This module develops rectangular spectral conditioning (reusing `Matrix.rankCondNumber` from
`PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs`), Moore–Penrose pseudoinverse
coercivity and invariance (building on `PaperLib.Analysis.Matrix.PseudoinverseNorm` and
`PaperLib.Optimization.DiscreteH2.PinvSpectral`), block-diagonal singular-value and
condition-number calculus, and unitary-column subspace restrictions over `ℝ` in support of the
quasi-minimal residual monotonicity bounds for flexible and sketch-and-solve Krylov methods
(`arXiv:2510.18853v1`).

## Main declarations

- `posCondNumber`, `posCondNumber_def`, `posCondNumber_zero`,
  `posCondNumber_nonneg`, `posCondNumber_pos`, `one_le_posCondNumber`,
  `posCondNumber_eq_l2CondNumber_of_isUnit`: rectangular positive condition number
  $\kappa^+(M) = \|M\|_{2 \to 2} / \sigma_{\min}^+(M)$ (reusing `Matrix.rankCondNumber`).
- `ker_pinv_toEuclideanLin_eq_ker_transpose`,
  `pinv_toEuclideanLin_self_of_mulVec_injective`,
  `orthogonal_ker_pinv_eq_range`,
  `sq_minPosSingularValue_pinv_mul_norm_sq_le`,
  `norm_pinv_toEuclideanLin_sq_le`: left-inversion, orthogonal kernel–range duality, and
  two-sided range coercivity of `M.pinv`.
- `posCondNumber_pinv`, `singularValues_zero_pinv_eq_l2_opNorm`,
  `singularValues_last_pinv_eq_minPosSingularValue`,
  `l2_opNorm_sq_div_minPosSingularValue_sq_pinv_eq_singularValues`:
  condition-number invariance and full-column-rank extremal singular-value formulas for `M.pinv`.
- `norm_fromBlocks_zero_toEuclideanLin_sq`,
  `ncard_singularValues_fromBlocks_zero`, `l2_opNorm_fromBlocks_zero`,
  `minPosSingularValue_fromBlocks_zero`, `posCondNumber_fromBlocks_zero_sq`:
  block-diagonal Euclidean norm splitting, singular-value multiplicity additivity, and spectral
  conditioning calculus for `Matrix.fromBlocks M₁ 0 0 M₂`.
- `sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols`,
  `minPosSingularValue_mul_pos_of_mulVec_injective`,
  `nonvacuous_posCondNumber_fromBlocks_fin_three_fin_two`,
  `nonvacuous_subspace_restriction_fin_three_fin_two`: subspace restriction sandwich
  for sketching matrices and explicit non-diagonal `Fin 3 × Fin 2` witnesses.
-/

public section

namespace Papers.arxiv_2510_18853

open Matrix

/-! ### 1. Rectangular positive condition number -/

section PosCondNumber

open scoped Matrix.Norms.L2Operator

section General
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The rectangular positive spectral condition number
$\kappa^+(M) = \|M\|_{2 \to 2} / \sigma_{\min}^+(M)$ of `M : Matrix m n ℝ`
(evaluating to `0` when `M = 0`), defined as `M.rankCondNumber`. -/
noncomputable abbrev posCondNumber (M : Matrix m n ℝ) : ℝ :=
  M.rankCondNumber

/-- Definitional expansion of `posCondNumber`. -/
theorem posCondNumber_def (M : Matrix m n ℝ) :
    posCondNumber M = ‖M‖ / M.minPosSingularValue :=
  Matrix.rankCondNumber_def M

/-- The rectangular positive condition number of the zero matrix is `0`. -/
theorem posCondNumber_zero : posCondNumber (0 : Matrix m n ℝ) = 0 :=
  Matrix.rankCondNumber_zero

/-- `posCondNumber` is unconditionally nonnegative. -/
theorem posCondNumber_nonneg (M : Matrix m n ℝ) : 0 ≤ posCondNumber M :=
  Matrix.rankCondNumber_nonneg M

/-- For every nonzero matrix `M`, `0 < posCondNumber M`. -/
theorem posCondNumber_pos {M : Matrix m n ℝ} (hM : M ≠ 0) : 0 < posCondNumber M :=
  zero_lt_one.trans_le (Matrix.one_le_rankCondNumber_of_ne_zero hM)

/-- For every nonzero matrix `M`, `1 ≤ posCondNumber M`. -/
theorem one_le_posCondNumber {M : Matrix m n ℝ} (hM : M ≠ 0) : 1 ≤ posCondNumber M :=
  Matrix.one_le_rankCondNumber_of_ne_zero hM

end General

/-- For a square invertible matrix `M : Matrix n n ℝ`,
`posCondNumber M` agrees with `M.l2CondNumber`. -/
theorem posCondNumber_eq_l2CondNumber_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) :
    posCondNumber M = M.l2CondNumber :=
  Matrix.rankCondNumber_eq_l2CondNumber_of_isUnit hM

end PosCondNumber

/-! ### 2. Pseudoinverse left-inversion, kernel–range duality, and singular values -/

section PinvProperties

open scoped Matrix.Norms.L2Operator InnerProductSpace

section KernelTranspose
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- The Euclidean kernel of `M.pinv` coincides with the kernel of `Mᵀ`. -/
theorem ker_pinv_toEuclideanLin_eq_ker_transpose (M : Matrix m n ℝ) :
    LinearMap.ker M.pinv.toEuclideanLin = LinearMap.ker Mᵀ.toEuclideanLin := by
  ext v
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    have hv0 : M.pinv *ᵥ v.ofLp = 0 := by
      simpa using congrArg WithLp.ofLp hv
    apply WithLp.ofLp_injective 2
    change Mᵀ *ᵥ v.ofLp = 0
    rw [← conjTranspose_eq_transpose_of_trivial, ← conjTranspose_mul_self_mul_pinv M,
      ← mulVec_mulVec, hv0, mulVec_zero]
  · intro hv
    have hv0 : Mᴴ *ᵥ v.ofLp = 0 := by
      rw [conjTranspose_eq_transpose_of_trivial]
      simpa using congrArg WithLp.ofLp hv
    have hpinv : M.pinv = (M.pinv * M.pinvᴴ) * Mᴴ := by
      calc M.pinv = M.pinv * (M * M.pinv) := by rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
        _ = M.pinv * (M * M.pinv)ᴴ := by rw [(isHermitian_mul_pinv M).eq]
        _ = (M.pinv * M.pinvᴴ) * Mᴴ := by rw [conjTranspose_mul, Matrix.mul_assoc]
    apply WithLp.ofLp_injective 2
    change M.pinv *ᵥ v.ofLp = 0
    rw [hpinv, ← mulVec_mulVec, hv0, mulVec_zero]

end KernelTranspose

section RangeAndCoercivity
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- If `M.mulVec` is injective, then `M.pinv.toEuclideanLin (M.toEuclideanLin x) = x`. -/
theorem pinv_toEuclideanLin_self_of_mulVec_injective {M : Matrix m n ℝ}
    (hM : Function.Injective M.mulVec) (x : EuclideanSpace ℝ n) :
    M.pinv.toEuclideanLin (M.toEuclideanLin x) = x := by
  apply WithLp.ofLp_injective 2
  exact Matrix.pinv_mulVec_mulVec_of_mulVec_injective hM x.ofLp

/-- Orthogonal complement of `ker M.pinv.toEuclideanLin` equals `range M.toEuclideanLin`. -/
theorem orthogonal_ker_pinv_eq_range (M : Matrix m n ℝ) :
    (LinearMap.ker M.pinv.toEuclideanLin)ᗮ = LinearMap.range M.toEuclideanLin := by
  have hker : LinearMap.ker Mᵀ.toEuclideanLin = (LinearMap.range M.toEuclideanLin)ᗮ := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.orthogonal_range]
  rw [ker_pinv_toEuclideanLin_eq_ker_transpose, hker, Submodule.orthogonal_orthogonal]

/-- Lower range coercivity for `M.pinv`: for every `v ∈ LinearMap.range M.toEuclideanLin`,
`M.pinv.minPosSingularValue ^ 2 * ‖v‖ ^ 2 ≤ ‖M.pinv.toEuclideanLin v‖ ^ 2`. -/
theorem sq_minPosSingularValue_pinv_mul_norm_sq_le {M : Matrix m n ℝ}
    {v : EuclideanSpace ℝ m} (hv : v ∈ LinearMap.range M.toEuclideanLin) :
    M.pinv.minPosSingularValue ^ 2 * ‖v‖ ^ 2 ≤ ‖M.pinv.toEuclideanLin v‖ ^ 2 := by
  rw [← orthogonal_ker_pinv_eq_range M] at hv
  exact sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker M.pinv hv

end RangeAndCoercivity

/-- Upper quadratic norm bound for `M.pinv`: for every `v : EuclideanSpace ℝ m`
(and in particular on `LinearMap.range M.toEuclideanLin`),
`‖M.pinv.toEuclideanLin v‖ ^ 2 ≤ ‖M.pinv‖ ^ 2 * ‖v‖ ^ 2`. -/
theorem norm_pinv_toEuclideanLin_sq_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    ‖M.pinv.toEuclideanLin v‖ ^ 2 ≤ ‖M.pinv‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.pinv.l2_opNorm_mulVec v) 2

section PinvSingularValues
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Moore–Penrose pseudoinversion preserves the rectangular positive condition number:
`posCondNumber M.pinv = posCondNumber M`. -/
@[simp]
theorem posCondNumber_pinv (M : Matrix m n ℝ) :
    posCondNumber M.pinv = posCondNumber M := by
  rw [posCondNumber_def, posCondNumber_def, Matrix.l2_opNorm_pinv,
    Matrix.minPosSingularValue_pinv, div_inv_eq_mul, inv_mul_eq_div]

end PinvSingularValues

section FullColRankFin

/-- For `M : Matrix (Fin m) (Fin (k + 1)) ℝ`,
`(toEuclideanLin M.pinv).singularValues 0 = ‖M.pinv‖`. -/
theorem singularValues_zero_pinv_eq_l2_opNorm {m k : ℕ} (M : Matrix (Fin m) (Fin (k + 1)) ℝ) :
    (toEuclideanLin M.pinv).singularValues 0 = ‖M.pinv‖ :=
  (l2_opNorm_eq_singularValues_zero M.pinv).symm

/-- If `M : Matrix (Fin m) (Fin (k + 1)) ℝ` has full column rank (`Function.Injective M.mulVec`),
then `(toEuclideanLin M.pinv).singularValues k = M.pinv.minPosSingularValue`. -/
theorem singularValues_last_pinv_eq_minPosSingularValue {m k : ℕ}
    {M : Matrix (Fin m) (Fin (k + 1)) ℝ} (hM : Function.Injective M.mulVec) :
    (toEuclideanLin M.pinv).singularValues k = M.pinv.minPosSingularValue := by
  have hinj : Function.Injective M.toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 (hM (congrArg WithLp.ofLp hxy))
  have hrank : M.rank = k + 1 := by
    rw [M.rank_eq_finrank_range_toEuclideanLin, LinearMap.finrank_range_of_inj hinj,
      finrank_euclideanSpace, Fintype.card_fin]
  rw [minPosSingularValue_def, rank_pinv, hrank, Nat.add_sub_cancel]

/-- If `M : Matrix (Fin m) (Fin (k + 1)) ℝ` has full column rank (`Function.Injective M.mulVec`),
then `‖M.pinv‖ ^ 2 / M.pinv.minPosSingularValue ^ 2 =
  (toEuclideanLin M.pinv).singularValues 0 ^ 2 / (toEuclideanLin M.pinv).singularValues k ^ 2`. -/
theorem l2_opNorm_sq_div_minPosSingularValue_sq_pinv_eq_singularValues {m k : ℕ}
    {M : Matrix (Fin m) (Fin (k + 1)) ℝ} (hM : Function.Injective M.mulVec) :
    ‖M.pinv‖ ^ 2 / M.pinv.minPosSingularValue ^ 2 =
      (toEuclideanLin M.pinv).singularValues 0 ^ 2 /
        (toEuclideanLin M.pinv).singularValues k ^ 2 := by
  rw [singularValues_zero_pinv_eq_l2_opNorm M, singularValues_last_pinv_eq_minPosSingularValue hM]

end FullColRankFin

end PinvProperties

/-! ### 3. Block-diagonal singular value and conditioning calculus -/

section BlockDiagonal

open scoped Matrix.Norms.L2Operator

variable {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [DecidableEq n₁]
  [Fintype m₂] [Fintype n₂] [DecidableEq n₂]

private lemma norm_toLp_sumElim_sq (u : EuclideanSpace ℝ m₁) (v : EuclideanSpace ℝ m₂) :
    ‖(WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp) : EuclideanSpace ℝ (m₁ ⊕ m₂))‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- The squared Euclidean norm of `(fromBlocks M₁ 0 0 M₂).toEuclideanLin` on a block vector
splits additively across the two blocks. -/
theorem norm_fromBlocks_zero_toEuclideanLin_sq (M₁ : Matrix m₁ n₁ ℝ) (M₂ : Matrix m₂ n₂ ℝ)
    (x : EuclideanSpace ℝ n₁) (y : EuclideanSpace ℝ n₂) :
    ‖(Matrix.fromBlocks M₁ 0 0 M₂).toEuclideanLin
        (WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp))‖ ^ 2 =
      ‖M₁.toEuclideanLin x‖ ^ 2 + ‖M₂.toEuclideanLin y‖ ^ 2 := by
  have hact : (Matrix.fromBlocks M₁ 0 0 M₂).toEuclideanLin
      (WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)) =
      WithLp.toLp 2 (Sum.elim (M₁.toEuclideanLin x).ofLp (M₂.toEuclideanLin y).ofLp) := by
    apply WithLp.ofLp_injective 2
    change (Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ Sum.elim x.ofLp y.ofLp =
      Sum.elim (M₁ *ᵥ x.ofLp) (M₂ *ᵥ y.ofLp)
    rw [fromBlocks_mulVec]
    simp [Function.comp_def]
  rw [hact, norm_toLp_sumElim_sq]

/-- Singular-value multiplicity additivity for block-diagonal matrices:
`{i | (fromBlocks M₁ 0 0 M₂).toEuclideanLin.singularValues i = s}.ncard =
  {i | M₁.toEuclideanLin.singularValues i = s}.ncard +
    {i | M₂.toEuclideanLin.singularValues i = s}.ncard`. -/
theorem ncard_singularValues_fromBlocks_zero (M₁ : Matrix m₁ n₁ ℝ) (M₂ : Matrix m₂ n₂ ℝ)
    {s : ℝ} :
    {i | (Matrix.fromBlocks M₁ 0 0 M₂).toEuclideanLin.singularValues i = s}.ncard =
      {i | M₁.toEuclideanLin.singularValues i = s}.ncard +
        {i | M₂.toEuclideanLin.singularValues i = s}.ncard := by
  let eM := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : m₁ ⊕ m₂ ↦ ℝ)
  let eN := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : n₁ ⊕ n₂ ↦ ℝ)
  let P : WithLp 2 (EuclideanSpace ℝ n₁ × EuclideanSpace ℝ n₂) →ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ m₁ × EuclideanSpace ℝ m₂) :=
    (M₁.toEuclideanLin.prodMap M₂.toEuclideanLin).withLpMap 2
  have hconj : (Matrix.fromBlocks M₁ 0 0 M₂).toEuclideanLin =
      (eM.symm : WithLp 2 (EuclideanSpace ℝ m₁ × EuclideanSpace ℝ m₂) →ₗ[ℝ]
        EuclideanSpace ℝ (m₁ ⊕ m₂)) ∘ₗ
        P ∘ₗ (eN : EuclideanSpace ℝ (n₁ ⊕ n₂) →ₗ[ℝ]
          WithLp 2 (EuclideanSpace ℝ n₁ × EuclideanSpace ℝ n₂)) := by
    ext z i
    cases i with
    | inl i₁ =>
      change ((Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ z.ofLp) (Sum.inl i₁) =
        (M₁ *ᵥ (fun j ↦ z.ofLp (Sum.inl j))) i₁
      rw [fromBlocks_mulVec]
      simp [Function.comp_def]
    | inr i₂ =>
      change ((Matrix.fromBlocks M₁ 0 0 M₂) *ᵥ z.ofLp) (Sum.inr i₂) =
        (M₂ *ᵥ (fun j ↦ z.ofLp (Sum.inr j))) i₂
      rw [fromBlocks_mulVec]
      simp [Function.comp_def]
  have hsv : (Matrix.fromBlocks M₁ 0 0 M₂).toEuclideanLin.singularValues = P.singularValues := by
    rw [hconj, LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  rw [hsv]
  exact LinearMap.ncard_ofPred_singularValues_prodMap_withLpMap M₁.toEuclideanLin
    M₂.toEuclideanLin

/-- Euclidean spectral operator norm of a block-diagonal matrix:
`‖Matrix.fromBlocks M₁ 0 0 M₂‖ = max ‖M₁‖ ‖M₂‖`. -/
theorem l2_opNorm_fromBlocks_zero (M₁ : Matrix m₁ n₁ ℝ) (M₂ : Matrix m₂ n₂ ℝ) :
    ‖Matrix.fromBlocks M₁ 0 0 M₂‖ = max ‖M₁‖ ‖M₂‖ := by
  let C : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ := Matrix.fromBlocks M₁ 0 0 M₂
  change ‖C‖ = max ‖M₁‖ ‖M₂‖
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg M₁)) fun z ↦ ?_
    let x : EuclideanSpace ℝ n₁ := WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
    let y : EuclideanSpace ℝ n₂ := WithLp.toLp 2 (z.ofLp ∘ Sum.inr)
    have hz_eq : z = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) := by
      apply WithLp.ofLp_injective 2
      ext j
      cases j <;> rfl
    have hz_norm : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [hz_eq]
      exact norm_toLp_sumElim_sq x y
    have hCz_norm : ‖C.toEuclideanLin z‖ ^ 2 =
        ‖M₁.toEuclideanLin x‖ ^ 2 + ‖M₂.toEuclideanLin y‖ ^ 2 := by
      rw [hz_eq]
      exact norm_fromBlocks_zero_toEuclideanLin_sq M₁ M₂ x y
    have h1 : ‖M₁.toEuclideanLin x‖ ^ 2 ≤ (max ‖M₁‖ ‖M₂‖) ^ 2 * ‖x‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (M₁.l2_opNorm_mulVec x) 2
      rw [mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) (sq_nonneg _))
    have h2 : ‖M₂.toEuclideanLin y‖ ^ 2 ≤ (max ‖M₁‖ ‖M₂‖) ^ 2 * ‖y‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (M₂.l2_opNorm_mulVec y) 2
      rw [mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2) (sq_nonneg _))
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_max_of_le_left (norm_nonneg M₁)) (norm_nonneg z))).mp ?_
    change ‖C.toEuclideanLin z‖ ^ 2 ≤ (max ‖M₁‖ ‖M₂‖ * ‖z‖) ^ 2
    rw [mul_pow, hCz_norm, hz_norm]
    linarith
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun x ↦ ?_
    let z : EuclideanSpace ℝ (n₁ ⊕ n₂) := WithLp.toLp 2 (Sum.elim x.ofLp 0)
    have hz_norm : ‖z‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simpa only [z, WithLp.toLp_zero, WithLp.ofLp_zero, norm_zero, zero_pow two_ne_zero,
        add_zero] using norm_toLp_sumElim_sq x (0 : EuclideanSpace ℝ n₂)
    have hCz_eq : ‖C.toEuclideanLin z‖ = ‖M₁.toEuclideanLin x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simpa only [z, WithLp.toLp_zero, WithLp.ofLp_zero, map_zero, norm_zero,
        zero_pow two_ne_zero, add_zero] using norm_fromBlocks_zero_toEuclideanLin_sq M₁ M₂ x 0
    change ‖M₁.toEuclideanLin x‖ ≤ ‖C‖ * ‖x‖
    rw [← hCz_eq, ← hz_norm]
    exact C.l2_opNorm_mulVec z
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun y ↦ ?_
    let z : EuclideanSpace ℝ (n₁ ⊕ n₂) := WithLp.toLp 2 (Sum.elim 0 y.ofLp)
    have hz_norm : ‖z‖ = ‖y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simpa only [z, WithLp.toLp_zero, WithLp.ofLp_zero, norm_zero, zero_pow two_ne_zero,
        zero_add] using norm_toLp_sumElim_sq (0 : EuclideanSpace ℝ n₁) y
    have hCz_eq : ‖C.toEuclideanLin z‖ = ‖M₂.toEuclideanLin y‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simpa only [z, WithLp.toLp_zero, WithLp.ofLp_zero, map_zero, norm_zero,
        zero_pow two_ne_zero, zero_add] using norm_fromBlocks_zero_toEuclideanLin_sq M₁ M₂ 0 y
    change ‖M₂.toEuclideanLin y‖ ≤ ‖C‖ * ‖y‖
    rw [← hCz_eq, ← hz_norm]
    exact C.l2_opNorm_mulVec z

private lemma mem_posSingularValues_iff_ncard_pos {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (A : Matrix p q ℝ) {s : ℝ} (hs : 0 < s) :
    s ∈ Set.range A.toEuclideanLin.singularValues ↔
      0 < {i | A.toEuclideanLin.singularValues i = s}.ncard := by
  have hfin : {i | A.toEuclideanLin.singularValues i = s}.Finite := by
    refine A.toEuclideanLin.singularValues.support.finite_toSet.subset fun i hi ↦ ?_
    rw [Set.mem_ofPred_eq] at hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hi]
    exact hs.ne'
  constructor
  · rintro ⟨i, hi⟩
    exact (Set.ncard_pos hfin).mpr ⟨i, hi⟩
  · intro hpos
    obtain ⟨i, hi⟩ := (Set.ncard_pos hfin).mp hpos
    exact ⟨i, hi⟩

/-- Smallest positive singular value of a block-diagonal matrix with nonzero blocks:
`(Matrix.fromBlocks M₁ 0 0 M₂).minPosSingularValue =
  min M₁.minPosSingularValue M₂.minPosSingularValue`. -/
theorem minPosSingularValue_fromBlocks_zero {M₁ : Matrix m₁ n₁ ℝ} {M₂ : Matrix m₂ n₂ ℝ}
    (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) :
    (Matrix.fromBlocks M₁ 0 0 M₂).minPosSingularValue =
      min M₁.minPosSingularValue M₂.minPosSingularValue := by
  let C : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ := Matrix.fromBlocks M₁ 0 0 M₂
  have hC : C ≠ 0 := by
    intro h0
    apply hM₁
    ext i j
    have hij := congrFun (congrFun h0 (Sum.inl i)) (Sum.inl j)
    simpa [C] using hij
  have hS_eq :
      {s ∈ Set.range C.toEuclideanLin.singularValues | 0 < s} =
        {s ∈ Set.range M₁.toEuclideanLin.singularValues | 0 < s} ∪
          {s ∈ Set.range M₂.toEuclideanLin.singularValues | 0 < s} := by
    ext s
    simp only [Set.mem_sep_iff, Set.mem_union]
    constructor
    · rintro ⟨hs_mem, hs_pos⟩
      have hnc : 0 < {i | C.toEuclideanLin.singularValues i = s}.ncard :=
        (mem_posSingularValues_iff_ncard_pos C hs_pos).mp hs_mem
      rw [ncard_singularValues_fromBlocks_zero M₁ M₂] at hnc
      have hor : 0 < {i | M₁.toEuclideanLin.singularValues i = s}.ncard ∨
          0 < {i | M₂.toEuclideanLin.singularValues i = s}.ncard := by
        omega
      rcases hor with h1 | h2
      · left; exact ⟨(mem_posSingularValues_iff_ncard_pos M₁ hs_pos).mpr h1, hs_pos⟩
      · right; exact ⟨(mem_posSingularValues_iff_ncard_pos M₂ hs_pos).mpr h2, hs_pos⟩
    · rintro (⟨hs_mem, hs_pos⟩ | ⟨hs_mem, hs_pos⟩)
      · refine ⟨(mem_posSingularValues_iff_ncard_pos C hs_pos).mpr ?_, hs_pos⟩
        rw [ncard_singularValues_fromBlocks_zero M₁ M₂]
        exact Nat.add_pos_left ((mem_posSingularValues_iff_ncard_pos M₁ hs_pos).mp hs_mem) _
      · refine ⟨(mem_posSingularValues_iff_ncard_pos C hs_pos).mpr ?_, hs_pos⟩
        rw [ncard_singularValues_fromBlocks_zero M₁ M₂]
        exact Nat.add_pos_right _ ((mem_posSingularValues_iff_ncard_pos M₂ hs_pos).mp hs_mem)
  have hL1 := isLeast_minPosSingularValue hM₁
  have hL2 := isLeast_minPosSingularValue hM₂
  have hLC := isLeast_minPosSingularValue hC
  have hL_union :
      IsLeast
        ({s ∈ Set.range M₁.toEuclideanLin.singularValues | 0 < s} ∪
          {s ∈ Set.range M₂.toEuclideanLin.singularValues | 0 < s})
        (min M₁.minPosSingularValue M₂.minPosSingularValue) := by
    refine ⟨?_, ?_⟩
    · rcases min_choice M₁.minPosSingularValue M₂.minPosSingularValue with hmin | hmin
      · left; rw [hmin]; exact hL1.1
      · right; rw [hmin]; exact hL2.1
    · rintro s (hs1 | hs2)
      · exact (min_le_left _ _).trans (hL1.2 hs1)
      · exact (min_le_right _ _).trans (hL2.2 hs2)
  rw [← hS_eq] at hL_union
  exact hLC.unique hL_union

/-- Squared positive condition number of a block-diagonal matrix with nonzero blocks:
`posCondNumber (Matrix.fromBlocks M₁ 0 0 M₂) ^ 2 =
  max (‖M₁‖ ^ 2) (‖M₂‖ ^ 2) / min (M₁.minPosSingularValue ^ 2) (M₂.minPosSingularValue ^ 2)`. -/
theorem posCondNumber_fromBlocks_zero_sq {M₁ : Matrix m₁ n₁ ℝ} {M₂ : Matrix m₂ n₂ ℝ}
    (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) :
    posCondNumber (Matrix.fromBlocks M₁ 0 0 M₂) ^ 2 =
      max (‖M₁‖ ^ 2) (‖M₂‖ ^ 2) /
        min (M₁.minPosSingularValue ^ 2) (M₂.minPosSingularValue ^ 2) := by
  have hmax_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (max a b) ^ 2 = max (a ^ 2) (b ^ 2) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, max_eq_right (pow_le_pow_left₀ ha hab 2)]
    · rw [max_eq_left hba, max_eq_left (pow_le_pow_left₀ hb hba 2)]
  have hmin_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (min a b) ^ 2 = min (a ^ 2) (b ^ 2) := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, min_eq_left (pow_le_pow_left₀ ha hab 2)]
    · rw [min_eq_right hba, min_eq_right (pow_le_pow_left₀ hb hba 2)]
  rw [posCondNumber_def, div_pow, l2_opNorm_fromBlocks_zero,
    minPosSingularValue_fromBlocks_zero hM₁ hM₂, hmax_sq (norm_nonneg _) (norm_nonneg _),
    hmin_sq M₁.minPosSingularValue_nonneg M₂.minPosSingularValue_nonneg]

end BlockDiagonal

/-! ### 4. Subspace restriction of sketching matrices and `Fin 3 × Fin 2` witness -/

section SubspaceRestriction

open scoped Matrix.Norms.L2Operator

/-- **Subspace restriction of a sketching matrix**: if `Q : Matrix (Fin m) (Fin r) ℝ` has
orthonormal columns (`Q.IsUnitaryCols`), `S : Matrix (Fin s) (Fin m) ℝ`, and `(S * Q).mulVec` is
injective, then for every `v ∈ LinearMap.range Q.toEuclideanLin`,
`(S * Q).minPosSingularValue ^ 2 * ‖v‖ ^ 2 ≤ ‖S.toEuclideanLin v‖ ^ 2 ≤ ‖S * Q‖ ^ 2 * ‖v‖ ^ 2`. -/
theorem sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols {m r s : ℕ}
    {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Q.IsUnitaryCols) (S : Matrix (Fin s) (Fin m) ℝ)
    (hSQ : Function.Injective (S * Q).mulVec) {v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ LinearMap.range Q.toEuclideanLin) :
    (S * Q).minPosSingularValue ^ 2 * ‖v‖ ^ 2 ≤ ‖S.toEuclideanLin v‖ ^ 2 ∧
      ‖S.toEuclideanLin v‖ ^ 2 ≤ ‖S * Q‖ ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨x, rfl⟩ := hv
  have hv_norm : ‖Q.toEuclideanLin x‖ = ‖x‖ := hQ.norm_toEuclideanLin x
  have hSQ_act : S.toEuclideanLin (Q.toEuclideanLin x) = (S * Q).toEuclideanLin x := by
    apply WithLp.ofLp_injective 2
    change S *ᵥ (Q *ᵥ x.ofLp) = (S * Q) *ᵥ x.ofLp
    rw [mulVec_mulVec]
  have hinj_lin : Function.Injective (S * Q).toEuclideanLin := by
    intro a b hab
    apply WithLp.ofLp_injective 2
    exact hSQ (congrArg WithLp.ofLp hab)
  refine ⟨?_, ?_⟩
  · rw [hv_norm, hSQ_act, minPosSingularValue_eq_minSingularValue_of_injective hinj_lin]
    exact sq_minSingularValue_mul_norm_sq_le (S * Q) x
  · rw [hv_norm, hSQ_act, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((S * Q).l2_opNorm_mulVec x) 2

/-- When `0 < r` and `(S * Q).mulVec` is injective, `(S * Q).minPosSingularValue` is strictly
positive. -/
theorem minPosSingularValue_mul_pos_of_mulVec_injective {m r s : ℕ} (hr : 0 < r)
    {Q : Matrix (Fin m) (Fin r) ℝ} (S : Matrix (Fin s) (Fin m) ℝ)
    (hSQ : Function.Injective (S * Q).mulVec) :
    0 < (S * Q).minPosSingularValue := by
  have hne : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have hinj_lin : Function.Injective (S * Q).toEuclideanLin := by
    intro a b hab
    apply WithLp.ofLp_injective 2
    exact hSQ (congrArg WithLp.ofLp hab)
  rw [minPosSingularValue_eq_minSingularValue_of_injective hinj_lin]
  exact ((S * Q).minSingularValue_pos_iff).mpr ⟨hne, hinj_lin⟩

end SubspaceRestriction

section NonVacuityWitness

open scoped Matrix.Norms.L2Operator

private lemma finThreeTwo_singularValues_of_orth_cols
    {M : Matrix (Fin 3) (Fin 2) ℝ} {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hanti : σ₁ ≤ σ₀) (hgram : Mᵀ * M = diagonal ![σ₀ ^ 2, σ₁ ^ 2]) :
    ‖M‖ = σ₀ ∧ M.minPosSingularValue = σ₁ ∧ posCondNumber M = σ₀ / σ₁ := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let μ : Fin 2 → ℝ := ![σ₀ ^ 2, σ₁ ^ 2]
  have hμ : Antitone μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [μ] at *
    · exact le_rfl
    · exact pow_le_pow_left₀ hσ₁.le hanti 2
    · exact absurd hij (by decide)
    · exact le_rfl
  have he : ∀ i : Fin 2,
      (LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin) (e i) = (μ i : ℝ) • e i := by
    intro i
    rw [LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    apply WithLp.ofLp_injective 2
    have hcomp : (Mᵀ.toEuclideanLin (M.toEuclideanLin (e i))).ofLp =
        (Mᵀ * M) *ᵥ (e i).ofLp := by
      simp [toLpLin_apply, mulVec_mulVec]
    rw [hcomp, hgram]
    ext k
    simp only [mulVec_diagonal, e, μ, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = i <;> simp [hk]
  have hsv0 : M.toEuclideanLin.singularValues 0 = σ₀ := by
    have hsq := M.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      e hμ he 0
    simp only [Fin.val_zero, μ, Matrix.cons_val_zero] at hsq
    exact (sq_eq_sq₀ (M.toEuclideanLin.singularValues_nonneg 0) hσ₀.le).mp hsq
  have hsv1 : M.toEuclideanLin.singularValues 1 = σ₁ := by
    have hsq := M.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      e hμ he 1
    simp only [Fin.val_one, μ, Matrix.cons_val_one] at hsq
    exact (sq_eq_sq₀ (M.toEuclideanLin.singularValues_nonneg 1) hσ₁.le).mp hsq
  have hnorm : ‖M‖ = σ₀ := by
    rw [l2_opNorm_eq_singularValues_zero, hsv0]
  have hrank : M.rank = 2 := by
    rw [M.rank_eq_finrank_range_toEuclideanLin]
    have hle : Module.finrank ℝ (LinearMap.range M.toEuclideanLin) ≤ 2 := by
      have hcard_w := M.rank_le_card_width
      rw [M.rank_eq_finrank_range_toEuclideanLin, Fintype.card_fin] at hcard_w
      exact hcard_w
    have hpos1 : 0 < M.toEuclideanLin.singularValues 1 := hsv1 ▸ hσ₁
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range] at hpos1
    omega
  have hmin : M.minPosSingularValue = σ₁ := by
    rw [minPosSingularValue_def, hrank]
    exact hsv1
  have hcond : posCondNumber M = σ₀ / σ₁ := by
    rw [posCondNumber_def, hnorm, hmin]
  exact ⟨hnorm, hmin, hcond⟩

/-- Concrete non-vacuity witness on non-diagonal `Fin 3 × Fin 2` matrices showing
`posCondNumber`, `l2_opNorm_fromBlocks_zero`, `minPosSingularValue_fromBlocks_zero`, and
`posCondNumber_fromBlocks_zero_sq`. -/
theorem nonvacuous_posCondNumber_fromBlocks_fin_three_fin_two :
    let M₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![8, 2], ![8, -4], ![4, 4]]
    let M₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![6, 2], ![3, -2], ![-6, 1]]
    let C := Matrix.fromBlocks M₁ 0 0 M₂
    M₁ 1 0 ≠ 0 ∧ M₂ 1 0 ≠ 0 ∧
      ‖M₁‖ = 12 ∧ M₁.minPosSingularValue = 6 ∧ posCondNumber M₁ = 2 ∧
      ‖M₂‖ = 9 ∧ M₂.minPosSingularValue = 3 ∧ posCondNumber M₂ = 3 ∧
      ‖C‖ = 12 ∧ C.minPosSingularValue = 3 ∧
      posCondNumber C = 4 ∧ posCondNumber C ^ 2 = 16 := by
  dsimp only
  let M₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![8, 2], ![8, -4], ![4, 4]]
  let M₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![6, 2], ![3, -2], ![-6, 1]]
  let C := Matrix.fromBlocks M₁ 0 0 M₂
  have hM₁_ne : M₁ ≠ 0 := by
    intro h
    have h10 : M₁ 1 0 = 0 := by simp [h]
    norm_num [M₁] at h10
  have hM₂_ne : M₂ ≠ 0 := by
    intro h
    have h10 : M₂ 1 0 = 0 := by simp [h]
    norm_num [M₂] at h10
  have hgram₁ : M₁ᵀ * M₁ = diagonal ![(12 : ℝ) ^ 2, 6 ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M₁, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hgram₂ : M₂ᵀ * M₂ = diagonal ![(9 : ℝ) ^ 2, 3 ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M₂, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  obtain ⟨hnorm₁, hmin₁, hcond₁⟩ := finThreeTwo_singularValues_of_orth_cols
    (by norm_num : (0 : ℝ) < 12) (by norm_num : (0 : ℝ) < 6) (by norm_num) hgram₁
  obtain ⟨hnorm₂, hmin₂, hcond₂⟩ := finThreeTwo_singularValues_of_orth_cols
    (by norm_num : (0 : ℝ) < 9) (by norm_num : (0 : ℝ) < 3) (by norm_num) hgram₂
  have hcond₁' : posCondNumber M₁ = 2 := by rw [hcond₁]; norm_num
  have hcond₂' : posCondNumber M₂ = 3 := by rw [hcond₂]; norm_num
  have hnormC : ‖C‖ = 12 := by
    rw [show C = Matrix.fromBlocks M₁ 0 0 M₂ from rfl, l2_opNorm_fromBlocks_zero,
      hnorm₁, hnorm₂]
    norm_num
  have hminC : C.minPosSingularValue = 3 := by
    rw [show C = Matrix.fromBlocks M₁ 0 0 M₂ from rfl,
      minPosSingularValue_fromBlocks_zero hM₁_ne hM₂_ne, hmin₁, hmin₂]
    norm_num
  have hcondC : posCondNumber C = 4 := by
    rw [posCondNumber_def, hnormC, hminC]
    norm_num
  have hcondC_sq : posCondNumber C ^ 2 = 16 := by
    rw [show C = Matrix.fromBlocks M₁ 0 0 M₂ from rfl,
      posCondNumber_fromBlocks_zero_sq hM₁_ne hM₂_ne, hnorm₁, hnorm₂, hmin₁, hmin₂]
    norm_num
  refine ⟨by norm_num [M₁], by norm_num [M₂], hnorm₁, hmin₁, hcond₁',
    hnorm₂, hmin₂, hcond₂', hnormC, hminC, hcondC, hcondC_sq⟩

/-- Concrete `Fin 3 × Fin 2` witness exercising `IsUnitaryCols`,
`Matrix.pinv_mul_eq_one_of_mulVec_injective`, `posCondNumber_pinv`, and
`sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols` on non-diagonal matrices. -/
theorem nonvacuous_subspace_restriction_fin_three_fin_two :
    let Q : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![2 / 3, 1 / 3], ![2 / 3, -2 / 3], ![1 / 3, 2 / 3]]
    let S : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![4, 4, 2], ![1, -2, 2]]
    let v : EuclideanSpace ℝ (Fin 3) := Q.toEuclideanLin (WithLp.toLp 2 ![1, 2])
    Q.IsUnitaryCols ∧ Q.pinv * Q = 1 ∧ posCondNumber Q.pinv = posCondNumber Q ∧
      Function.Injective (S * Q).mulVec ∧ 0 < (S * Q).minPosSingularValue ∧
      (S * Q).minPosSingularValue ^ 2 * ‖v‖ ^ 2 ≤ ‖S.toEuclideanLin v‖ ^ 2 ∧
      ‖S.toEuclideanLin v‖ ^ 2 ≤ ‖S * Q‖ ^ 2 * ‖v‖ ^ 2 := by
  dsimp only
  let Q : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![2 / 3, 1 / 3], ![2 / 3, -2 / 3], ![1 / 3, 2 / 3]]
  let S : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![4, 4, 2], ![1, -2, 2]]
  let v : EuclideanSpace ℝ (Fin 3) := Q.toEuclideanLin (WithLp.toLp 2 ![1, 2])
  have hQ : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQ_inj : Function.Injective Q.mulVec := hQ.mulVec_injective
  have hSQ_eq : S * Q = diagonal ![6, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hSQ_unit : IsUnit (S * Q) := by
    rw [hSQ_eq, Matrix.isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
    norm_num
  have hSQ_inj : Function.Injective (S * Q).mulVec :=
    mulVec_injective_iff_isUnit.mpr hSQ_unit
  obtain ⟨hlo, hhi⟩ := sq_minPosSingularValue_mul_norm_sq_le_of_isUnitaryCols hQ S hSQ_inj
    (v := v) ⟨WithLp.toLp 2 ![1, 2], rfl⟩
  exact ⟨hQ, PaperLib.Matrix.pinv_mul_eq_one_of_mulVec_injective hQ_inj, posCondNumber_pinv Q,
    hSQ_inj, minPosSingularValue_mul_pos_of_mulVec_injective (by norm_num) S hSQ_inj, hlo, hhi⟩

end NonVacuityWitness

end Papers.arxiv_2510_18853
