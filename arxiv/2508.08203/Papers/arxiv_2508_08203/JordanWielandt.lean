module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Kwong Li, Ren-Cang Li, "A Note on
   Eigenvalues of Perturbed Hermitian Matrices", arXiv:2508.08203,
   https://arxiv.org/abs/2508.08203, DOI: https://doi.org/10.1016/j.laa.2004.08.026. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JordanWielandtSpectrum
public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.Analysis.Matrix.SubmatrixNorms
public import PaperLib.Analysis.Matrix.SubmatrixSingularValues
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Jordan–Wielandt Theorem and Anti-Diagonal Block Operator Norms (`arXiv:2508.08203v1`)

Formalization of the Jordan–Wielandt spectral characterization for Hermitian block dilations
`Matrix.blockDilation B` and the `ℓ²` operator norm identity for anti-diagonal partitioned
matrices, supporting Section 3 of Chi-Kwong Li and Ren-Cang Li, *A Note on Eigenvalues of
Perturbed Hermitian Matrices* (`lili4arXiv.tex`,
`arXiv:2508.08203v1`).

## Main declarations

* `Papers.arxiv_2508_08203.toEuclideanLin_conjTranspose_comp_self`,
  `Papers.arxiv_2508_08203.toEuclideanLin_self_comp_conjTranspose`,
  `Papers.arxiv_2508_08203.matrix_singularValues_of_min_le`,
  `Papers.arxiv_2508_08203.matrix_singularValues_conjTranspose`,
  `Papers.arxiv_2508_08203.matrix_sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self`,
  `Papers.arxiv_2508_08203.matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self`,
  `Papers.arxiv_2508_08203.matrix_sq_singularValues_eq_eigenvalues₀_mul_conjTranspose_self`,
  `Papers.arxiv_2508_08203.matrix_singularValues_eq_sqrt_eigenvalues₀_mul_conjTranspose_self`,
  `Papers.arxiv_2508_08203.matrix_sq_singularValues_eq_eigenvalues₀_larger_gram`,
  `Papers.arxiv_2508_08203.matrix_singularValues_eq_sqrt_eigenvalues₀_larger_gram`,
  `Papers.arxiv_2508_08203.matrix_singularValues_zero_eq_l2_opNorm`,
  `Papers.arxiv_2508_08203.matrix_singularValues_unitary_mul_mul_unitary`: relation between
  `X.toEuclideanLin.singularValues` and the Gram eigenvalues, unitary invariance, and `ℓ²`
  operator norm of `X`.
* `Papers.arxiv_2508_08203.l2_opNorm_fromBlocks_antiDiag`:
  `‖fromBlocks 0 E₂ E₁ᴴ 0‖ = max ‖E₁‖ ‖E₂‖`.
* `Papers.arxiv_2508_08203.jordanWielandt_eigenvalues₀`,
  `Papers.arxiv_2508_08203.jordanWielandt_eigenvalues₀_of_lt_min`,
  `Papers.arxiv_2508_08203.jordanWielandt_eigenvalues₀_of_min_le_lt_max`,
  `Papers.arxiv_2508_08203.jordanWielandt_eigenvalues₀_of_max_le`,
  `Papers.arxiv_2508_08203.mem_range_eigenvalues_jordanWielandt_iff`,
  `Papers.arxiv_2508_08203.nonneg_mem_range_eigenvalues_jordanWielandt_iff`: exact decreasing
  eigenvalue sequence and real spectrum of `Matrix.blockDilation B` in terms of
  `B.toEuclideanLin.singularValues`.

## Source correspondence

* `lili4arXiv.tex` (`arXiv:2508.08203v1`, Section 3, lines 494–602):
  * Lines 498–505 (`σ(X)`): `matrix_singularValues_conjTranspose`,
    `matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self`,
    `matrix_singularValues_eq_sqrt_eigenvalues₀_mul_conjTranspose_self`,
    `matrix_sq_singularValues_eq_eigenvalues₀_larger_gram`,
    `matrix_singularValues_eq_sqrt_eigenvalues₀_larger_gram`,
    `matrix_singularValues_of_min_le`.
  * Lines 566–572 (Jordan–Wielandt theorem): `jordanWielandt_eigenvalues₀`,
    `jordanWielandt_eigenvalues₀_of_lt_min`, `jordanWielandt_eigenvalues₀_of_min_le_lt_max`,
    `jordanWielandt_eigenvalues₀_of_max_le`, `mem_range_eigenvalues_jordanWielandt_iff`,
    `nonneg_mem_range_eigenvalues_jordanWielandt_iff`.
  * Lines 599–600 (`‖E‖ = max {‖E₁‖, ‖E₂‖}`): `l2_opNorm_fromBlocks_antiDiag`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_08203

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Matrix Singular Values and Gram Eigenvalues -/

section MatrixSingularValues

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The operator `toEuclideanLin X` composed on the left with its adjoint equals the Euclidean
operator of `Xᴴ * X`. -/
theorem toEuclideanLin_conjTranspose_comp_self (X : Matrix ι κ 𝕜) :
    X.toEuclideanLin.adjoint ∘ₗ X.toEuclideanLin = (Xᴴ * X).toEuclideanLin := by
  classical
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- The operator `toEuclideanLin X` composed on the right with its adjoint equals the Euclidean
operator of `X * Xᴴ`. -/
theorem toEuclideanLin_self_comp_conjTranspose [DecidableEq ι] (X : Matrix ι κ 𝕜) :
    X.toEuclideanLin ∘ₗ X.toEuclideanLin.adjoint = (X * Xᴴ).toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Singular values of an `m × n` matrix vanish from `min m n` onward. -/
theorem matrix_singularValues_of_min_le (X : Matrix ι κ 𝕜) {i : ℕ}
    (hi : min (Fintype.card ι) (Fintype.card κ) ≤ i) :
    X.toEuclideanLin.singularValues i = 0 :=
  by_contra fun hne ↦ hi.not_gt (Matrix.lt_min_card_of_singularValues_ne_zero hne)

/-- Taking the conjugate transpose of a matrix preserves its singular value sequence. -/
theorem matrix_singularValues_conjTranspose [DecidableEq ι] (X : Matrix ι κ 𝕜) :
    Xᴴ.toEuclideanLin.singularValues = X.toEuclideanLin.singularValues := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- The squared `i`-th singular value of `X` (`i < card κ`) equals the `i`-th decreasing
eigenvalue of `Xᴴ * X`. -/
theorem matrix_sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self (X : Matrix ι κ 𝕜)
    {i : ℕ} (hi : i < Fintype.card κ) :
    X.toEuclideanLin.singularValues i ^ 2 =
      (isHermitian_conjTranspose_mul_self X).eigenvalues₀ ⟨i, hi⟩ := by
  classical
  have hi' : i < Module.finrank 𝕜 (EuclideanSpace 𝕜 κ) := by
    simpa only [finrank_euclideanSpace] using hi
  rw [X.toEuclideanLin.sq_singularValues_of_lt rfl hi']
  have hcomp := toEuclideanLin_conjTranspose_comp_self X
  have h1 := congrFun (LinearMap.IsSymmetric.eigenvalues_congr hcomp
    X.toEuclideanLin.isSymmetric_adjoint_comp_self
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self X)) rfl) ⟨i, hi'⟩
  have h2 := LinearMap.IsSymmetric.eigenvalues_cast
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self X))
    rfl finrank_euclideanSpace finrank_euclideanSpace ⟨i, hi'⟩
  exact h1.trans (h2.trans (congrArg _ (Fin.ext rfl)))

/-- The `i`-th singular value of `X` (`i < card κ`) is the nonnegative square root of the `i`-th
decreasing eigenvalue of `Xᴴ * X`. -/
theorem matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self (X : Matrix ι κ 𝕜)
    {i : ℕ} (hi : i < Fintype.card κ) :
    X.toEuclideanLin.singularValues i =
      √((isHermitian_conjTranspose_mul_self X).eigenvalues₀ ⟨i, hi⟩) := by
  rw [← matrix_sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self X hi,
    Real.sqrt_sq (X.toEuclideanLin.singularValues_nonneg i)]

private lemma eigenvalues₀_congr [DecidableEq ι] {A B : Matrix ι ι 𝕜}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

/-- The squared `i`-th singular value of `X` (`i < card ι`) equals the `i`-th decreasing
eigenvalue of `X * Xᴴ`. -/
theorem matrix_sq_singularValues_eq_eigenvalues₀_mul_conjTranspose_self [DecidableEq ι]
    (X : Matrix ι κ 𝕜) {i : ℕ} (hi : i < Fintype.card ι) :
    X.toEuclideanLin.singularValues i ^ 2 =
      (isHermitian_mul_conjTranspose_self X).eigenvalues₀ ⟨i, hi⟩ := by
  rw [← matrix_singularValues_conjTranspose X]
  have heq : (isHermitian_conjTranspose_mul_self Xᴴ).eigenvalues₀ ⟨i, hi⟩ =
      (isHermitian_mul_conjTranspose_self X).eigenvalues₀ ⟨i, hi⟩ :=
    congrFun (eigenvalues₀_congr (by rw [conjTranspose_conjTranspose])
      (isHermitian_conjTranspose_mul_self Xᴴ) (isHermitian_mul_conjTranspose_self X)) ⟨i, hi⟩
  exact (matrix_sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self Xᴴ hi).trans heq

/-- The `i`-th singular value of `X` (`i < card ι`) is the nonnegative square root of the `i`-th
decreasing eigenvalue of `X * Xᴴ`. -/
theorem matrix_singularValues_eq_sqrt_eigenvalues₀_mul_conjTranspose_self [DecidableEq ι]
    (X : Matrix ι κ 𝕜) {i : ℕ} (hi : i < Fintype.card ι) :
    X.toEuclideanLin.singularValues i =
      √((isHermitian_mul_conjTranspose_self X).eigenvalues₀ ⟨i, hi⟩) := by
  rw [← matrix_sq_singularValues_eq_eigenvalues₀_mul_conjTranspose_self X hi,
    Real.sqrt_sq (X.toEuclideanLin.singularValues_nonneg i)]

/-- For `i < max (card ι) (card κ)`, the squared `i`-th singular value of `X` equals the `i`-th
decreasing eigenvalue of `Xᴴ * X` when `Fintype.card ι ≤ Fintype.card κ` and of `X * Xᴴ` when
`Fintype.card κ < Fintype.card ι`. -/
theorem matrix_sq_singularValues_eq_eigenvalues₀_larger_gram [DecidableEq ι]
    (X : Matrix ι κ 𝕜) (i : Fin (max (Fintype.card ι) (Fintype.card κ))) :
    X.toEuclideanLin.singularValues i ^ 2 =
      if h : Fintype.card ι ≤ Fintype.card κ then
        (isHermitian_conjTranspose_mul_self X).eigenvalues₀ (Fin.cast (max_eq_right h) i)
      else
        (isHermitian_mul_conjTranspose_self X).eigenvalues₀
          (Fin.cast (max_eq_left (le_of_not_ge h)) i) := by
  by_cases h : Fintype.card ι ≤ Fintype.card κ
  · simp only [h, ↓reduceDIte]
    exact matrix_sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self X
      (lt_of_lt_of_le i.isLt (max_le h le_rfl))
  · simp only [h, ↓reduceDIte]
    exact matrix_sq_singularValues_eq_eigenvalues₀_mul_conjTranspose_self X
      (lt_of_lt_of_le i.isLt (max_le le_rfl (le_of_not_ge h)))

/-- For `i < max (card ι) (card κ)`, the `i`-th singular value of `X` is the nonnegative square
root of the `i`-th decreasing eigenvalue of `Xᴴ * X` when `Fintype.card ι ≤ Fintype.card κ` and
of `X * Xᴴ` when `Fintype.card κ < Fintype.card ι`. -/
theorem matrix_singularValues_eq_sqrt_eigenvalues₀_larger_gram [DecidableEq ι]
    (X : Matrix ι κ 𝕜) (i : Fin (max (Fintype.card ι) (Fintype.card κ))) :
    X.toEuclideanLin.singularValues i =
      √(if h : Fintype.card ι ≤ Fintype.card κ then
          (isHermitian_conjTranspose_mul_self X).eigenvalues₀ (Fin.cast (max_eq_right h) i)
        else
          (isHermitian_mul_conjTranspose_self X).eigenvalues₀
            (Fin.cast (max_eq_left (le_of_not_ge h)) i)) := by
  rw [← matrix_sq_singularValues_eq_eigenvalues₀_larger_gram X i,
    Real.sqrt_sq (X.toEuclideanLin.singularValues_nonneg i)]

/-- The leading singular value `σ₀(X)` equals the `ℓ²` operator norm `‖X‖`. -/
theorem matrix_singularValues_zero_eq_l2_opNorm (X : Matrix ι κ 𝕜) :
    X.toEuclideanLin.singularValues 0 = ‖X‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hX0 : X = 0 := Subsingleton.elim X 0
    subst hX0
    simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hX0 : X = 0 := Subsingleton.elim X 0
    subst hX0
    simp
  rw [matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self X Fintype.card_pos,
    ← l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self X, Real.sqrt_sq (norm_nonneg X)]

/-- Left and right multiplication by unitary matrices preserves the singular values of a matrix. -/
theorem matrix_singularValues_unitary_mul_mul_unitary [DecidableEq ι]
    (U : unitaryGroup ι 𝕜) (V : unitaryGroup κ 𝕜) (X : Matrix ι κ 𝕜) :
    ((U : Matrix ι ι 𝕜) * X * (V : Matrix κ κ 𝕜)).toEuclideanLin.singularValues =
      X.toEuclideanLin.singularValues := by
  let gU := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  let gV := Matrix.UnitaryGroup.toLinearIsometryEquiv V
  have hlin : ((U : Matrix ι ι 𝕜) * X * (V : Matrix κ κ 𝕜)).toEuclideanLin =
      (gU : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) ∘ₗ X.toEuclideanLin ∘ₗ
        (gV : EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 κ) := by
    ext1 y
    apply WithLp.ofLp_injective 2
    dsimp only [gU, gV]
    simp only [Matrix.toLpLin_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp,
      Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hlin, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

end MatrixSingularValues

/-! ### 2. Anti-Diagonal Block Operator Norm -/

section AntiDiagOpNorm

variable {𝕜 ι₁ ι₂ κ₁ κ₂ : Type*} [RCLike 𝕜]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- The `ℓ²` operator norm of `fromBlocks 0 E₂ E₁ᴴ 0` equals `max ‖E₁‖ ‖E₂‖`. -/
theorem l2_opNorm_fromBlocks_antiDiag (E₁ : Matrix ι₁ κ₂ 𝕜) (E₂ : Matrix ι₂ κ₁ 𝕜) :
    ‖fromBlocks (0 : Matrix ι₂ ι₁ 𝕜) E₂ E₁ᴴ (0 : Matrix κ₂ κ₁ 𝕜)‖ = max ‖E₁‖ ‖E₂‖ := by
  classical
  let M : Matrix (ι₂ ⊕ κ₂) (ι₁ ⊕ κ₁) 𝕜 := fromBlocks 0 E₂ E₁ᴴ 0
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg E₁)) fun x ↦ ?_
    let x₁ : EuclideanSpace 𝕜 ι₁ := WithLp.toLp 2 fun a ↦ x (Sum.inl a)
    let x₂ : EuclideanSpace 𝕜 κ₁ := WithLp.toLp 2 fun b ↦ x (Sum.inr b)
    have hx : ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₁, x₂]
    have hM₁ :
        (∑ i₂ : ι₂, ‖M.toEuclideanLin x (Sum.inl i₂)‖ ^ 2) =
          ‖(EuclideanSpace.equiv ι₂ 𝕜).symm (E₂ *ᵥ x₂.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i₂ _ ↦ congrArg (‖·‖ ^ 2) ?_
      change (∑ z : ι₁ ⊕ κ₁, M (Sum.inl i₂) z * x.ofLp z) = ∑ b : κ₁, E₂ i₂ b * x.ofLp (Sum.inr b)
      rw [Fintype.sum_sum_type]; simp [M]
    have hM₂ :
        (∑ k₂ : κ₂, ‖M.toEuclideanLin x (Sum.inr k₂)‖ ^ 2) =
          ‖(EuclideanSpace.equiv κ₂ 𝕜).symm (E₁ᴴ *ᵥ x₁.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k₂ _ ↦ congrArg (‖·‖ ^ 2) ?_
      change (∑ z : ι₁ ⊕ κ₁, M (Sum.inr k₂) z * x.ofLp z) = ∑ a : ι₁, E₁ᴴ k₂ a * x.ofLp (Sum.inl a)
      rw [Fintype.sum_sum_type]; simp [M]
    have hsq :
        ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M x‖ ^ 2 ≤
          (max ‖E₁‖ ‖E₂‖ * ‖x‖) ^ 2 := by
      calc ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M x‖ ^ 2
          = (∑ i₂ : ι₂, ‖M.toEuclideanLin x (Sum.inl i₂)‖ ^ 2) +
              (∑ k₂ : κ₂, ‖M.toEuclideanLin x (Sum.inr k₂)‖ ^ 2) := by
            rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; rfl
        _ = ‖(EuclideanSpace.equiv ι₂ 𝕜).symm (E₂ *ᵥ x₂.ofLp)‖ ^ 2 +
              ‖(EuclideanSpace.equiv κ₂ 𝕜).symm (E₁ᴴ *ᵥ x₁.ofLp)‖ ^ 2 := by rw [hM₁, hM₂]
        _ ≤ (‖E₂‖ * ‖x₂‖) ^ 2 + (‖E₁ᴴ‖ * ‖x₁‖) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) (E₂.l2_opNorm_mulVec x₂) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (E₁ᴴ.l2_opNorm_mulVec x₁) 2)
        _ = ‖E₂‖ ^ 2 * ‖x₂‖ ^ 2 + ‖E₁‖ ^ 2 * ‖x₁‖ ^ 2 := by
            rw [l2_opNorm_conjTranspose E₁]; ring
        _ ≤ (max ‖E₁‖ ‖E₂‖) ^ 2 * ‖x₂‖ ^ 2 + (max ‖E₁‖ ‖E₂‖) ^ 2 * ‖x₁‖ ^ 2 := by
            gcongr <;> [exact le_max_right _ _; exact le_max_left _ _]
        _ = (max ‖E₁‖ ‖E₂‖ * ‖x‖) ^ 2 := by rw [← mul_add, add_comm (‖x₂‖ ^ 2), hx]; ring
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_max_of_le_left (norm_nonneg E₁)) (norm_nonneg x))).mp hsq
  · refine max_le ?_ ?_
    · have hsub : M.submatrix Sum.inr Sum.inl = E₁ᴴ := by ext k₂ i₁; rfl
      rw [← l2_opNorm_conjTranspose E₁, ← hsub, ← matrix_singularValues_zero_eq_l2_opNorm,
        ← matrix_singularValues_zero_eq_l2_opNorm]
      exact Matrix.singularValues_submatrix_le M Sum.inr_injective Sum.inl_injective 0
    · have hsub : M.submatrix Sum.inl Sum.inr = E₂ := by ext i₂ k₁; rfl
      rw [← hsub, ← matrix_singularValues_zero_eq_l2_opNorm,
        ← matrix_singularValues_zero_eq_l2_opNorm]
      exact Matrix.singularValues_submatrix_le M Sum.inl_injective Sum.inr_injective 0

end AntiDiagOpNorm

/-! ### 3. Jordan–Wielandt Spectral Characterization -/

section JordanWielandtTheorem

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Jordan–Wielandt theorem**: the decreasing eigenvalues of `Matrix.blockDilation B` consist of
the singular values `σ_0 ≥ ... ≥ σ_{r-1}`, followed by `max m n - min m n` zeros, followed by
`-σ_{r-1} ≥ ... ≥ -σ_0`. -/
theorem jordanWielandt_eigenvalues₀ (B : Matrix ι κ 𝕜) (k : Fin (Fintype.card (ι ⊕ κ))) :
    (Matrix.isHermitian_blockDilation B).eigenvalues₀ k =
      if (k : ℕ) < min (Fintype.card ι) (Fintype.card κ) then
        B.toEuclideanLin.singularValues k
      else if (k : ℕ) < max (Fintype.card ι) (Fintype.card κ) then 0
      else -B.toEuclideanLin.singularValues (Fintype.card (ι ⊕ κ) - 1 - k) := by
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  by_cases hk₁ : (k : ℕ) < min (Fintype.card ι) (Fintype.card κ)
  · simp only [hk₁, ↓reduceIte]
    exact Matrix.eigenvalues₀_blockDilation_of_lt_min B hk₁
  · by_cases hk₂ : (k : ℕ) < max (Fintype.card ι) (Fintype.card κ)
    · simp only [hk₁, hk₂, ↓reduceIte]
      exact Matrix.eigenvalues₀_blockDilation_eq_zero_of_between B (not_lt.mp hk₁) (by omega)
    · simp only [hk₁, hk₂, ↓reduceIte]
      have hrev_val : (Fin.rev k : ℕ) = Fintype.card (ι ⊕ κ) - 1 - k := by
        rw [Fin.val_rev]; omega
      have hrev_lt : (Fin.rev k : ℕ) < min (Fintype.card ι) (Fintype.card κ) := by omega
      have hrev := Matrix.eigenvalues₀_blockDilation_rev B (Fin.rev k)
      rw [Fin.rev_rev, Matrix.eigenvalues₀_blockDilation_of_lt_min B hrev_lt, hrev_val] at hrev
      exact hrev

/-- The top `min (card ι) (card κ)` eigenvalues of `Matrix.blockDilation B` equal the singular
values of `B`. -/
theorem jordanWielandt_eigenvalues₀_of_lt_min (B : Matrix ι κ 𝕜)
    {k : Fin (Fintype.card (ι ⊕ κ))}
    (hk : (k : ℕ) < min (Fintype.card ι) (Fintype.card κ)) :
    (Matrix.isHermitian_blockDilation B).eigenvalues₀ k = B.toEuclideanLin.singularValues k :=
  Matrix.eigenvalues₀_blockDilation_of_lt_min B hk

/-- The middle `|card ι - card κ|` eigenvalues of `Matrix.blockDilation B` equal `0`. -/
theorem jordanWielandt_eigenvalues₀_of_min_le_lt_max (B : Matrix ι κ 𝕜)
    {k : Fin (Fintype.card (ι ⊕ κ))}
    (hk₁ : min (Fintype.card ι) (Fintype.card κ) ≤ (k : ℕ))
    (hk₂ : (k : ℕ) < max (Fintype.card ι) (Fintype.card κ)) :
    (Matrix.isHermitian_blockDilation B).eigenvalues₀ k = 0 := by
  have hcard : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  exact Matrix.eigenvalues₀_blockDilation_eq_zero_of_between B hk₁ (by omega)

/-- The bottom `min (card ι) (card κ)` eigenvalues of `Matrix.blockDilation B` are the negatives
of the singular values of `B` in reverse order. -/
theorem jordanWielandt_eigenvalues₀_of_max_le (B : Matrix ι κ 𝕜)
    {k : Fin (Fintype.card (ι ⊕ κ))}
    (hk : max (Fintype.card ι) (Fintype.card κ) ≤ (k : ℕ)) :
    (Matrix.isHermitian_blockDilation B).eigenvalues₀ k =
      -B.toEuclideanLin.singularValues (Fintype.card (ι ⊕ κ) - 1 - k) := by
  have hk₁ : ¬ (k : ℕ) < min (Fintype.card ι) (Fintype.card κ) :=
    not_lt.mpr (min_le_max.trans hk)
  rw [jordanWielandt_eigenvalues₀, ite_eq_right_iff.mpr (fun h ↦ absurd h hk₁),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk.not_gt)]

/-- The spectrum of `Matrix.blockDilation B` is `{±σ_j(B) | j < max (card ι) (card κ)}`. -/
theorem mem_range_eigenvalues_jordanWielandt_iff (B : Matrix ι κ 𝕜) (μ : ℝ) :
    μ ∈ Set.range (Matrix.isHermitian_blockDilation B).eigenvalues ↔
      ∃ j : Fin (max (Fintype.card ι) (Fintype.card κ)),
        μ = B.toEuclideanLin.singularValues j ∨ μ = -B.toEuclideanLin.singularValues j := by
  rw [← (Matrix.isHermitian_blockDilation B).spectrum_real_eq_range_eigenvalues]
  rcases eq_or_ne (Fintype.card ι) (Fintype.card κ) with hmn | hmn
  · rw [Matrix.spectrum_real_blockDilation_eq_of_card_eq B hmn]
    have hmax : max (Fintype.card ι) (Fintype.card κ) = Fintype.card ι := by omega
    simp only [Set.mem_union, Set.mem_range]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
      · exact ⟨r.cast hmax.symm, Or.inl rfl⟩
      · exact ⟨r.cast hmax.symm, Or.inr rfl⟩
    · rintro ⟨j, rfl | rfl⟩
      · exact Or.inl ⟨j.cast hmax, rfl⟩
      · exact Or.inr ⟨j.cast hmax, rfl⟩
  · rw [Matrix.spectrum_real_blockDilation_eq_of_card_ne B hmn]
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro ((rfl | ⟨r, rfl⟩) | ⟨r, rfl⟩)
      · have hlt : min (Fintype.card ι) (Fintype.card κ) <
            max (Fintype.card ι) (Fintype.card κ) := by omega
        exact ⟨⟨min (Fintype.card ι) (Fintype.card κ), hlt⟩,
          Or.inl (matrix_singularValues_of_min_le B le_rfl).symm⟩
      · exact ⟨⟨r, lt_of_lt_of_le r.isLt min_le_max⟩, Or.inl rfl⟩
      · exact ⟨⟨r, lt_of_lt_of_le r.isLt min_le_max⟩, Or.inr rfl⟩
    · rintro ⟨j, rfl | rfl⟩
      · by_cases hj : (j : ℕ) < min (Fintype.card ι) (Fintype.card κ)
        · exact Or.inl (Or.inr ⟨⟨j, hj⟩, rfl⟩)
        · exact Or.inl (Or.inl (matrix_singularValues_of_min_le B (not_lt.mp hj)))
      · by_cases hj : (j : ℕ) < min (Fintype.card ι) (Fintype.card κ)
        · exact Or.inr ⟨⟨j, hj⟩, rfl⟩
        · rw [matrix_singularValues_of_min_le B (not_lt.mp hj), neg_zero]
          exact Or.inl (Or.inl rfl)

/-- A nonnegative real number lies in the spectrum of `Matrix.blockDilation B` if and only if it
is one of the `max (card ι) (card κ)` singular values of `B`. -/
theorem nonneg_mem_range_eigenvalues_jordanWielandt_iff (B : Matrix ι κ 𝕜) {μ : ℝ} (hμ : 0 ≤ μ) :
    μ ∈ Set.range (Matrix.isHermitian_blockDilation B).eigenvalues ↔
      ∃ j : Fin (max (Fintype.card ι) (Fintype.card κ)),
        B.toEuclideanLin.singularValues j = μ := by
  rw [mem_range_eigenvalues_jordanWielandt_iff B μ]
  constructor
  · rintro ⟨j, rfl | hj⟩
    · exact ⟨j, rfl⟩
    · have hσ : 0 ≤ B.toEuclideanLin.singularValues j := B.toEuclideanLin.singularValues_nonneg j
      have h0 : B.toEuclideanLin.singularValues j = 0 := by linarith
      exact ⟨j, by linarith⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, Or.inl rfl⟩

end JordanWielandtTheorem

end Papers.arxiv_2508_08203
