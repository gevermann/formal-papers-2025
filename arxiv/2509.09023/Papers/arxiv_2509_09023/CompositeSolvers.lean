module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austen J. Nelson, Panayot S. Vassilevski,
   "Characterization of the near-null error components utilized in composite adaptive AMG
   solvers", arXiv:2509.09023, https://arxiv.org/abs/2509.09023. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09023.Basic

/-!
# Symmetric Composition of Linear Solvers

Formalization of Section 2 ("Symmetric composition of solvers") of `arXiv:2509.09023`
(*Characterization of the near-null error components utilized in composite adaptive AMG solvers* by
Austen J. Nelson and Panayot S. Vassilevski).

## Main declarations

- `Papers.arxiv_2509_09023.compositeSolverInv` and
  `Papers.arxiv_2509_09023.compositeSolver`: the explicit inverse and preconditioner for the
  symmetric composition of two solvers `B₀` and `B₁`.
- `Papers.arxiv_2509_09023.one_sub_inv_compositeSolverInv_mul`,
  `Papers.arxiv_2509_09023.one_sub_inv_compositeSolver_mul`, and
  `Papers.arxiv_2509_09023.compositeSolverInv_eq_of_one_sub_inv_mul_eq`: equivalence between the
  explicit inverse formula and the multiplicative error propagation product.
- `Papers.arxiv_2509_09023.posDef_compositeSolverInv`,
  `Papers.arxiv_2509_09023.posDef_compositeSolver`, and
  `Papers.arxiv_2509_09023.isAConvergent_compositeSolver`: positive definiteness and
  `A`-convergence of the composite solver with factor `ρ₁ ^ 2 * ρ₀`.
- `Papers.arxiv_2509_09023.compositeSolver_le_rightSymmSmoother`,
  `Papers.arxiv_2509_09023.l2_opNorm_compositeSolver_le_rightSymmSmoother`,
  `Papers.arxiv_2509_09023.rightSymmSmoother_le_of_posDef_le`,
  `Papers.arxiv_2509_09023.l2_opNorm_compositeSolver_chain`, and
  `Papers.arxiv_2509_09023.le_compositeSolver`: Loewner order and `ℓ₂` operator norm bounds.
- `Papers.arxiv_2509_09023.exists_compositeSolver_lemma1_fin_two`: concrete non-diagonal
  `Fin 2` witness inhabiting all hypotheses and conclusions of Lemma 1 simultaneously.

## Source correspondence

- `main.tex`, Section 2: Equations (1)–(4) and
  `\label{lemma: properties of composite solvers}` (Lemma 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_09023

open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace Matrix

section DefinitionsAndAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Inverse of the symmetric composition of an initial solver `B₀` and an auxiliary solver `B₁`
with respect to `A`:
`B⁻¹ = B̄₁⁻¹ + (1 - (B₁ᵀ)⁻¹ * A) * B₀⁻¹ * (1 - A * B₁⁻¹)`. -/
noncomputable def compositeSolverInv (A B₀ B₁ : Matrix n n ℝ) : Matrix n n ℝ :=
  (Matrix.rightSymmSmoother A B₁)⁻¹ + (1 - (B₁ᵀ)⁻¹ * A) * B₀⁻¹ * (1 - A * B₁⁻¹)

/-- Definitional expansion of `compositeSolverInv`. -/
theorem compositeSolverInv_def (A B₀ B₁ : Matrix n n ℝ) :
    compositeSolverInv A B₀ B₁ =
      (Matrix.rightSymmSmoother A B₁)⁻¹ + (1 - (B₁ᵀ)⁻¹ * A) * B₀⁻¹ * (1 - A * B₁⁻¹) := by
  rfl

/-- Symmetric composition `B = (compositeSolverInv A B₀ B₁)⁻¹` of two solvers `B₀` and `B₁`. -/
noncomputable def compositeSolver (A B₀ B₁ : Matrix n n ℝ) : Matrix n n ℝ :=
  (compositeSolverInv A B₀ B₁)⁻¹

/-- Definitional expansion of `compositeSolver`. -/
theorem compositeSolver_def (A B₀ B₁ : Matrix n n ℝ) :
    compositeSolver A B₀ B₁ = (compositeSolverInv A B₀ B₁)⁻¹ := by
  rfl

/-- Symmetry of `compositeSolverInv` whenever `A` and `B₀` are symmetric. -/
theorem compositeSolverInv_isSymm {A B₀ B₁ : Matrix n n ℝ} (hA : A.IsSymm) (hB₀ : B₀.IsSymm) :
    (compositeSolverInv A B₀ B₁).IsSymm := by
  rw [compositeSolverInv_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_nonsing_inv,
    ← Matrix.conjTranspose_eq_transpose_of_trivial (Matrix.rightSymmSmoother A B₁),
    Matrix.conjTranspose_rightSymmSmoother, Matrix.conjTranspose_eq_transpose_of_trivial A,
    hA.eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hB₀.eq,
    Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hA.eq, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hA.eq,
    Matrix.mul_assoc]

/-- Symmetry of `compositeSolver` whenever `A` and `B₀` are symmetric. -/
theorem compositeSolver_isSymm {A B₀ B₁ : Matrix n n ℝ} (hA : A.IsSymm) (hB₀ : B₀.IsSymm) :
    (compositeSolver A B₀ B₁).IsSymm := by
  rw [compositeSolver_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv,
    (compositeSolverInv_isSymm hA hB₀).eq]

/-- Algebraic identity relating the explicit composite solver inverse `compositeSolverInv` to the
product of error propagators:
`1 - compositeSolverInv A B₀ B₁ * A = (1 - (B₁ᵀ)⁻¹ * A) * (1 - B₀⁻¹ * A) * (1 - B₁⁻¹ * A)`. -/
theorem one_sub_inv_compositeSolverInv_mul (A B₀ B₁ : Matrix n n ℝ) (hB₁ : IsUnit B₁)
    (hS : IsUnit (B₁ᵀ + B₁ - A)) :
    1 - compositeSolverInv A B₀ B₁ * A =
      (1 - (B₁ᵀ)⁻¹ * A) * (1 - B₀⁻¹ * A) * (1 - B₁⁻¹ * A) := by
  have hS' : IsUnit (B₁ᴴ + B₁ - A) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS
  have hfac := Matrix.one_sub_inv_rightSymmSmoother_mul hB₁ hS'
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hfac
  rw [compositeSolverInv_def, Matrix.add_mul, ← sub_sub, hfac]
  noncomm_ring

private lemma posSemidef_middle_term {A B₀ : Matrix n n ℝ} (hAsym : A.IsSymm) (hB₀ : B₀.PosDef)
    (B₁ : Matrix n n ℝ) :
    ((1 - (B₁ᵀ)⁻¹ * A) * B₀⁻¹ * (1 - A * B₁⁻¹)).PosSemidef := by
  have hconj : (1 - (B₁ᵀ)⁻¹ * A)ᴴ = 1 - A * B₁⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hAsym.eq]
  rw [← hconj]
  exact hB₀.inv.posSemidef.mul_mul_conjTranspose_same (1 - (B₁ᵀ)⁻¹ * A)

/-- Positive definiteness of `compositeSolverInv A B₀ B₁` whenever `A` and `B₀` are positive
definite and `B₁` is `A`-convergent. -/
theorem posDef_compositeSolverInv {A B₀ B₁ : Matrix n n ℝ} (hA : A.PosDef) (hB₀ : B₀.PosDef)
    {ρ₁ : ℝ} (hB₁ : IsAConvergent A B₁ ρ₁) : (compositeSolverInv A B₀ B₁).PosDef := by
  have hbar_inv : (Matrix.rightSymmSmoother A B₁)⁻¹.PosDef :=
    (posDef_rightSymmSmoother_of_isAConvergent hA hB₁).inv
  have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  rw [compositeSolverInv_def]
  exact hbar_inv.add_posSemidef (posSemidef_middle_term hAsym hB₀ B₁)

/-- Positive definiteness of `compositeSolver A B₀ B₁` whenever `A` and `B₀` are positive
definite and `B₁` is `A`-convergent. -/
theorem posDef_compositeSolver {A B₀ B₁ : Matrix n n ℝ} (hA : A.PosDef) (hB₀ : B₀.PosDef)
    {ρ₁ : ℝ} (hB₁ : IsAConvergent A B₁ ρ₁) : (compositeSolver A B₀ B₁).PosDef :=
  (posDef_compositeSolverInv hA hB₀ hB₁).inv

/-- Under `A.PosDef`, `B₀.PosDef`, and `IsAConvergent A B₁ ρ₁`, the inverse of `compositeSolver`
recovers `compositeSolverInv`. -/
theorem inv_compositeSolver_eq {A B₀ B₁ : Matrix n n ℝ} (hA : A.PosDef) (hB₀ : B₀.PosDef)
    {ρ₁ : ℝ} (hB₁ : IsAConvergent A B₁ ρ₁) :
    (compositeSolver A B₀ B₁)⁻¹ = compositeSolverInv A B₀ B₁ := by
  have hdet : IsUnit (compositeSolverInv A B₀ B₁).det :=
    (compositeSolverInv A B₀ B₁).isUnit_iff_isUnit_det.mp
      (posDef_compositeSolverInv hA hB₀ hB₁).isUnit
  rw [compositeSolver_def, Matrix.nonsing_inv_nonsing_inv _ hdet]

/-- Multiplicative error propagation factorization (Eq. (1)):
`1 - (compositeSolver A B₀ B₁)⁻¹ * A = (1 - (B₁ᵀ)⁻¹ * A) * (1 - B₀⁻¹ * A) * (1 - B₁⁻¹ * A)`. -/
theorem one_sub_inv_compositeSolver_mul {A B₀ B₁ : Matrix n n ℝ} (hA : A.PosDef) (hB₀ : B₀.PosDef)
    {ρ₁ : ℝ} (hB₁ : IsAConvergent A B₁ ρ₁) :
    1 - (compositeSolver A B₀ B₁)⁻¹ * A =
      (1 - (B₁ᵀ)⁻¹ * A) * (1 - B₀⁻¹ * A) * (1 - B₁⁻¹ * A) := by
  have hS : IsUnit (B₁ᵀ + B₁ - A) := (posDef_add_transpose_sub_of_isAConvergent hA hB₁).isUnit
  have hB₁_unit : IsUnit B₁ := ((isAConvergent_iff A B₁ ρ₁).mp hB₁).1
  rw [inv_compositeSolver_eq hA hB₀ hB₁]
  exact one_sub_inv_compositeSolverInv_mul A B₀ B₁ hB₁_unit hS

/-- Converse equivalence between Eq. (1) and Eq. (2): any matrix `B` whose error propagator equals
`(1 - (B₁ᵀ)⁻¹ * A) * (1 - B₀⁻¹ * A) * (1 - B₁⁻¹ * A)` has `B⁻¹ = compositeSolverInv A B₀ B₁`. -/
theorem compositeSolverInv_eq_of_one_sub_inv_mul_eq {A B₀ B₁ B : Matrix n n ℝ} (hA : IsUnit A)
    (hB₁ : IsUnit B₁) (hS : IsUnit (B₁ᵀ + B₁ - A))
    (hEq : 1 - B⁻¹ * A = (1 - (B₁ᵀ)⁻¹ * A) * (1 - B₀⁻¹ * A) * (1 - B₁⁻¹ * A)) :
    B⁻¹ = compositeSolverInv A B₀ B₁ := by
  have hcomp := one_sub_inv_compositeSolverInv_mul A B₀ B₁ hB₁ hS
  have hmulA : B⁻¹ * A = compositeSolverInv A B₀ B₁ * A := by
    have hdiff : 1 - B⁻¹ * A = 1 - compositeSolverInv A B₀ B₁ * A := hEq.trans hcomp.symm
    exact sub_right_inj.mp hdiff
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  calc B⁻¹
    _ = B⁻¹ * A * A⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdetA, Matrix.mul_one]
    _ = compositeSolverInv A B₀ B₁ * A * A⁻¹ := by rw [hmulA]
    _ = compositeSolverInv A B₀ B₁ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdetA, Matrix.mul_one]

/-- Uniqueness of the composite solver `B = compositeSolver A B₀ B₁` for any invertible `B`
satisfying Eq. (1). -/
theorem compositeSolver_eq_of_one_sub_inv_mul_eq {A B₀ B₁ B : Matrix n n ℝ} (hA : IsUnit A)
    (hB : IsUnit B) (hB₁ : IsUnit B₁) (hS : IsUnit (B₁ᵀ + B₁ - A))
    (hEq : 1 - B⁻¹ * A = (1 - (B₁ᵀ)⁻¹ * A) * (1 - B₀⁻¹ * A) * (1 - B₁⁻¹ * A)) :
    B = compositeSolver A B₀ B₁ := by
  have hdetB : IsUnit B.det := B.isUnit_iff_isUnit_det.mp hB
  rw [compositeSolver_def, ← compositeSolverInv_eq_of_one_sub_inv_mul_eq hA hB₁ hS hEq,
    Matrix.nonsing_inv_nonsing_inv B hdetB]

end DefinitionsAndAlgebra

section NormAndLoewnerEstimates

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The composite solver `compositeSolver A B₀ B₁` is `A`-convergent with contraction factor
`ρ₁ ^ 2 * ρ₀` whenever `A` and `B₀` are positive definite, `B₀` is `ρ₀`-convergent, and `B₁` is
`ρ₁`-convergent. -/
theorem isAConvergent_compositeSolver {A B₀ B₁ : Matrix n n ℝ} (hA : A.PosDef) (hB₀ : B₀.PosDef)
    {ρ₀ ρ₁ : ℝ} (hB₀c : IsAConvergent A B₀ ρ₀) (hB₁ : IsAConvergent A B₁ ρ₁) :
    IsAConvergent A (compositeSolver A B₀ B₁) (ρ₁ ^ 2 * ρ₀) := by
  have hB₁T : IsAConvergent A B₁ᵀ ρ₁ := hB₁.transpose hA
  rw [isAConvergent_iff_energyOpNorm_le hA] at hB₀c hB₁ hB₁T ⊢
  refine ⟨(posDef_compositeSolver hA hB₀
    ((isAConvergent_iff_energyOpNorm_le hA B₁ ρ₁).mpr hB₁)).isUnit, ?_, ?_, ?_⟩
  · exact mul_nonneg (sq_nonneg ρ₁) hB₀c.2.1
  · have hρ₁_sq : ρ₁ ^ 2 < 1 := by nlinarith [hB₁.2.1, hB₁.2.2.1]
    have hle : ρ₁ ^ 2 * ρ₀ ≤ 1 * ρ₀ := mul_le_mul_of_nonneg_right hρ₁_sq.le hB₀c.2.1
    linarith [hB₀c.2.2.1]
  · have hB₁_orig : IsAConvergent A B₁ ρ₁ :=
      (isAConvergent_iff_energyOpNorm_le hA B₁ ρ₁).mpr hB₁
    rw [one_sub_inv_compositeSolver_mul hA hB₀ hB₁_orig]
    calc Matrix.energyOpNorm A ((1 - (B₁ᵀ)⁻¹ * A) * (1 - B₀⁻¹ * A) * (1 - B₁⁻¹ * A))
      _ ≤ Matrix.energyOpNorm A ((1 - (B₁ᵀ)⁻¹ * A) * (1 - B₀⁻¹ * A)) *
            Matrix.energyOpNorm A (1 - B₁⁻¹ * A) :=
          Matrix.energyOpNorm_mul_le hA _ _
      _ ≤ (Matrix.energyOpNorm A (1 - (B₁ᵀ)⁻¹ * A) * Matrix.energyOpNorm A (1 - B₀⁻¹ * A)) *
            Matrix.energyOpNorm A (1 - B₁⁻¹ * A) :=
          mul_le_mul_of_nonneg_right (Matrix.energyOpNorm_mul_le hA _ _)
            (Matrix.energyOpNorm_nonneg _ _)
      _ ≤ (ρ₁ * ρ₀) * ρ₁ := by
          refine mul_le_mul (mul_le_mul hB₁T.2.2.2 hB₀c.2.2.2 (Matrix.energyOpNorm_nonneg _ _)
            hB₁.2.1) hB₁.2.2.2 (Matrix.energyOpNorm_nonneg _ _)
            (mul_nonneg hB₁.2.1 hB₀c.2.1)
      _ = ρ₁ ^ 2 * ρ₀ := by ring

/-- Loewner lower bound `(rightSymmSmoother A B₁)⁻¹ ≤ compositeSolverInv A B₀ B₁`. -/
theorem inv_rightSymmSmoother_le_compositeSolverInv {A B₀ : Matrix n n ℝ} (hA : A.PosDef)
    (hB₀ : B₀.PosDef) (B₁ : Matrix n n ℝ) :
    (Matrix.rightSymmSmoother A B₁)⁻¹ ≤ compositeSolverInv A B₀ B₁ := by
  have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  rw [Matrix.le_iff, compositeSolverInv_def, add_sub_cancel_left]
  exact posSemidef_middle_term hAsym hB₀ B₁

/-- Loewner upper bound `compositeSolver A B₀ B₁ ≤ Matrix.rightSymmSmoother A B₁`. -/
theorem compositeSolver_le_rightSymmSmoother {A B₀ B₁ : Matrix n n ℝ} (hA : A.PosDef)
    (hB₀ : B₀.PosDef) {ρ₁ : ℝ} (hB₁ : IsAConvergent A B₁ ρ₁) :
    compositeSolver A B₀ B₁ ≤ Matrix.rightSymmSmoother A B₁ := by
  have hbar_pd : (Matrix.rightSymmSmoother A B₁).PosDef :=
    posDef_rightSymmSmoother_of_isAConvergent hA hB₁
  have hle : (Matrix.rightSymmSmoother A B₁)⁻¹ ≤ compositeSolverInv A B₀ B₁ :=
    inv_rightSymmSmoother_le_compositeSolverInv hA hB₀ B₁
  have hinv := hbar_pd.inv.inv_le_inv hle
  have hdet : IsUnit (Matrix.rightSymmSmoother A B₁).det :=
    (Matrix.rightSymmSmoother A B₁).isUnit_iff_isUnit_det.mp hbar_pd.isUnit
  rwa [← compositeSolver_def, Matrix.nonsing_inv_nonsing_inv _ hdet] at hinv

/-- Norm estimate (Eq. (4)): `‖compositeSolver A B₀ B₁‖ ≤ ‖Matrix.rightSymmSmoother A B₁‖`. -/
theorem l2_opNorm_compositeSolver_le_rightSymmSmoother {A B₀ B₁ : Matrix n n ℝ} (hA : A.PosDef)
    (hB₀ : B₀.PosDef) {ρ₁ : ℝ} (hB₁ : IsAConvergent A B₁ ρ₁) :
    ‖compositeSolver A B₀ B₁‖ ≤ ‖Matrix.rightSymmSmoother A B₁‖ :=
  posSemidef_l2_opNorm_le_of_le (posDef_compositeSolver hA hB₀ hB₁).posSemidef
    (compositeSolver_le_rightSymmSmoother hA hB₀ hB₁)

/-- Transfer of `‖rightSymmSmoother A B₁‖ ≤ c₀ * ‖A‖` to `‖compositeSolver A B₀ B₁‖ ≤ c₀ * ‖A‖`
(Lemma 1, second statement). -/
theorem l2_opNorm_compositeSolver_le_mul {A B₀ B₁ : Matrix n n ℝ} (hA : A.PosDef) (hB₀ : B₀.PosDef)
    {ρ₁ : ℝ} (hB₁ : IsAConvergent A B₁ ρ₁) {c₀ : ℝ}
    (hnorm : ‖Matrix.rightSymmSmoother A B₁‖ ≤ c₀ * ‖A‖) :
    ‖compositeSolver A B₀ B₁‖ ≤ c₀ * ‖A‖ :=
  (l2_opNorm_compositeSolver_le_rightSymmSmoother hA hB₀ hB₁).trans hnorm

/-- If `B₁` is positive definite and `A ≤ B₁`, then `Matrix.rightSymmSmoother A B₁ ≤ B₁`. -/
theorem rightSymmSmoother_le_of_posDef_le {A B₁ : Matrix n n ℝ} (hB₁ : B₁.PosDef)
    (hAB₁ : A ≤ B₁) : Matrix.rightSymmSmoother A B₁ ≤ B₁ := by
  have hB₁_h : B₁ᴴ = B₁ := hB₁.isHermitian.eq
  have hBX : B₁ ≤ B₁ᴴ + B₁ - A := by
    rw [Matrix.le_iff, hB₁_h, show B₁ + B₁ - A - B₁ = B₁ - A by abel]
    exact Matrix.le_iff.mp hAB₁
  have hinv_le : (B₁ᴴ + B₁ - A)⁻¹ ≤ B₁⁻¹ := hB₁.inv_le_inv hBX
  have hconj : (B₁ * (B₁⁻¹ - (B₁ᴴ + B₁ - A)⁻¹) * B₁ᴴ).PosSemidef :=
    (Matrix.le_iff.mp hinv_le).mul_mul_conjTranspose_same B₁
  have hdetB₁ : IsUnit B₁.det := B₁.isUnit_iff_isUnit_det.mp hB₁.isUnit
  have hdiff : B₁ * (B₁⁻¹ - (B₁ᴴ + B₁ - A)⁻¹) * B₁ᴴ = B₁ - Matrix.rightSymmSmoother A B₁ := by
    rw [Matrix.rightSymmSmoother_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_nonsing_inv B₁
      hdetB₁, Matrix.one_mul, hB₁_h]
  rw [Matrix.le_iff, ← hdiff]
  exact hconj

/-- Norm comparison `‖Matrix.rightSymmSmoother A B₁‖ ≤ ‖B₁‖` when `B₁` is positive definite and
`A ≤ B₁`. -/
theorem l2_opNorm_rightSymmSmoother_le_of_posDef_le {A B₁ : Matrix n n ℝ} (hB₁ : B₁.PosDef)
    (hAB₁ : A ≤ B₁) : ‖Matrix.rightSymmSmoother A B₁‖ ≤ ‖B₁‖ := by
  have hS : (B₁ᴴ + B₁ - A).PosDef := by
    rw [hB₁.isHermitian.eq, show B₁ + B₁ - A = B₁ + (B₁ - A) by abel]
    exact hB₁.add_posSemidef (Matrix.le_iff.mp hAB₁)
  exact posSemidef_l2_opNorm_le_of_le
    (Matrix.posDef_rightSymmSmoother hS hB₁.isUnit).posSemidef
    (rightSymmSmoother_le_of_posDef_le hB₁ hAB₁)

/-- Full operator-norm comparison chain of Lemma 1: when `B₁` is positive definite with `A ≤ B₁`
and `‖B₁‖ ≤ c₀ * ‖A‖`, we have
`‖compositeSolver A B₀ B₁‖ ≤ ‖Matrix.rightSymmSmoother A B₁‖ ≤ ‖B₁‖ ≤ c₀ * ‖A‖`. -/
theorem l2_opNorm_compositeSolver_chain {A B₀ B₁ : Matrix n n ℝ} (hA : A.PosDef) (hB₀ : B₀.PosDef)
    (hB₁ : B₁.PosDef) (hAB₁ : A ≤ B₁) {c₀ : ℝ} (hnorm : ‖B₁‖ ≤ c₀ * ‖A‖) :
    ‖compositeSolver A B₀ B₁‖ ≤ ‖Matrix.rightSymmSmoother A B₁‖ ∧
      ‖Matrix.rightSymmSmoother A B₁‖ ≤ ‖B₁‖ ∧ ‖B₁‖ ≤ c₀ * ‖A‖ := by
  obtain ⟨_, hB₁c⟩ := isAConvergent_of_posDef_le hA hB₁ hAB₁
  exact ⟨l2_opNorm_compositeSolver_le_rightSymmSmoother hA hB₀ hB₁c,
    l2_opNorm_rightSymmSmoother_le_of_posDef_le hB₁ hAB₁, hnorm⟩

/-- Exact inverse identity at `B₀ = A`: `compositeSolverInv A A B₁ = A⁻¹`. -/
theorem compositeSolverInv_self_eq_inv {A B₁ : Matrix n n ℝ} (hA : IsUnit A) (hB₁ : IsUnit B₁)
    (hS : IsUnit (B₁ᵀ + B₁ - A)) : compositeSolverInv A A B₁ = A⁻¹ := by
  have hS' : IsUnit (B₁ᴴ + B₁ - A) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  rw [compositeSolverInv_def, Matrix.inv_rightSymmSmoother_eq_add_sub hB₁ hS',
    Matrix.conjTranspose_eq_transpose_of_trivial]
  calc B₁⁻¹ + (B₁ᵀ)⁻¹ - (B₁ᵀ)⁻¹ * A * B₁⁻¹ + (1 - (B₁ᵀ)⁻¹ * A) * A⁻¹ * (1 - A * B₁⁻¹)
    _ = B₁⁻¹ + (B₁ᵀ)⁻¹ - (B₁ᵀ)⁻¹ * A * B₁⁻¹ +
          (A⁻¹ - A⁻¹ * A * B₁⁻¹ - (B₁ᵀ)⁻¹ * (A * A⁻¹) + (B₁ᵀ)⁻¹ * (A * A⁻¹) * A * B₁⁻¹) := by
        noncomm_ring
    _ = B₁⁻¹ + (B₁ᵀ)⁻¹ - (B₁ᵀ)⁻¹ * A * B₁⁻¹ +
          (A⁻¹ - B₁⁻¹ - (B₁ᵀ)⁻¹ + (B₁ᵀ)⁻¹ * A * B₁⁻¹) := by
        rw [Matrix.nonsing_inv_mul A hdetA, Matrix.mul_nonsing_inv A hdetA, Matrix.one_mul,
          Matrix.mul_one]
    _ = A⁻¹ := by abel

/-- Loewner lower bound `A ≤ compositeSolver A B₀ B₁` whenever `A ≤ B₀`, `A` and `B₀` are
positive definite, and `B₁` is `A`-convergent. -/
theorem le_compositeSolver {A B₀ B₁ : Matrix n n ℝ} (hA : A.PosDef) (hB₀ : B₀.PosDef)
    (hAB₀ : A ≤ B₀) {ρ₁ : ℝ} (hB₁ : IsAConvergent A B₁ ρ₁) :
    A ≤ compositeSolver A B₀ B₁ := by
  have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hS : IsUnit (B₁ᵀ + B₁ - A) := (posDef_add_transpose_sub_of_isAConvergent hA hB₁).isUnit
  have hB₀A_inv : B₀⁻¹ ≤ A⁻¹ := hA.inv_le_inv hAB₀
  have hconj : (1 - (B₁ᵀ)⁻¹ * A)ᴴ = 1 - A * B₁⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hAsym.eq]
  have hpsd_diff :
      ((1 - (B₁ᵀ)⁻¹ * A) * (A⁻¹ - B₀⁻¹) * (1 - A * B₁⁻¹)).PosSemidef := by
    rw [← hconj]
    exact (Matrix.le_iff.mp hB₀A_inv).mul_mul_conjTranspose_same (1 - (B₁ᵀ)⁻¹ * A)
  have hB₁_unit : IsUnit B₁ := ((isAConvergent_iff A B₁ ρ₁).mp hB₁).1
  have hcomp_le_inv : compositeSolverInv A B₀ B₁ ≤ A⁻¹ := by
    rw [Matrix.le_iff, ← compositeSolverInv_self_eq_inv hA.isUnit hB₁_unit hS,
      compositeSolverInv_def, compositeSolverInv_def]
    have hdiff_eq :
        ((Matrix.rightSymmSmoother A B₁)⁻¹ + (1 - (B₁ᵀ)⁻¹ * A) * A⁻¹ * (1 - A * B₁⁻¹)) -
          ((Matrix.rightSymmSmoother A B₁)⁻¹ + (1 - (B₁ᵀ)⁻¹ * A) * B₀⁻¹ * (1 - A * B₁⁻¹)) =
          (1 - (B₁ᵀ)⁻¹ * A) * (A⁻¹ - B₀⁻¹) * (1 - A * B₁⁻¹) := by
      noncomm_ring
    rwa [hdiff_eq]
  have hinv := (posDef_compositeSolverInv hA hB₀ hB₁).inv_le_inv hcomp_le_inv
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  rwa [Matrix.nonsing_inv_nonsing_inv A hdetA, ← compositeSolver_def] at hinv

end NormAndLoewnerEstimates

section ConcreteWitness

/-- Non-trivial `Fin 2` witness demonstrating that all assumptions and conclusions of Lemma 1 are
jointly satisfied on concrete positive-definite, non-diagonal, non-identity real matrices. -/
theorem exists_compositeSolver_lemma1_fin_two :
    ∃ (A B₀ B₁ : Matrix (Fin 2) (Fin 2) ℝ) (c₀ ρ₀ ρ₁ : ℝ),
      A ≠ 1 ∧ B₀ ≠ 1 ∧ B₁ ≠ 1 ∧ A 0 1 ≠ 0 ∧ 0 < c₀ ∧
        A.PosDef ∧ B₀.PosDef ∧ B₁.PosDef ∧ A ≤ B₀ ∧ A ≤ B₁ ∧ ‖B₁‖ ≤ c₀ * ‖A‖ ∧
        IsAConvergent A B₀ ρ₀ ∧ IsAConvergent A B₁ ρ₁ ∧
        (compositeSolver A B₀ B₁).PosDef ∧
        IsAConvergent A (compositeSolver A B₀ B₁) (ρ₁ ^ 2 * ρ₀) ∧
        A ≤ compositeSolver A B₀ B₁ ∧
        ‖compositeSolver A B₀ B₁‖ ≤ ‖Matrix.rightSymmSmoother A B₁‖ ∧
        ‖Matrix.rightSymmSmoother A B₁‖ ≤ ‖B₁‖ ∧ ‖B₁‖ ≤ c₀ * ‖A‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else -1
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := A + A
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := A + 1
  have hA_symm : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hA_pd : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hA_symm fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (A *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · positivity
    · positivity
  have hB₀_pd : B₀.PosDef := hA_pd.add hA_pd
  have hB₁_pd : B₁.PosDef := hA_pd.add Matrix.PosDef.one
  have hAB₀ : A ≤ B₀ := by
    rw [Matrix.le_iff]
    simpa only [B₀, add_sub_cancel_left] using hA_pd.posSemidef
  have hAB₁ : A ≤ B₁ := by
    rw [Matrix.le_iff]
    simpa only [B₁, add_sub_cancel_left] using Matrix.PosSemidef.one
  have hB₁_le_2A : B₁ ≤ (2 : ℝ) • A := by
    rw [Matrix.le_iff]
    have hsymm : ((2 : ℝ) • A - B₁).IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B₁]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
    have hq : star x ⬝ᵥ (((2 : ℝ) • A - B₁) *ᵥ x) = (x 0 - x 1) ^ 2 := by
      simp [A, B₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    exact sq_nonneg _
  have hnorm_B₁ : ‖B₁‖ ≤ (2 : ℝ) * ‖A‖ := by
    calc ‖B₁‖
      _ ≤ ‖(2 : ℝ) • A‖ := posSemidef_l2_opNorm_le_of_le hB₁_pd.posSemidef hB₁_le_2A
      _ = (2 : ℝ) * ‖A‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  obtain ⟨ρ₀, hB₀c⟩ := isAConvergent_of_posDef_le hA_pd hB₀_pd hAB₀
  obtain ⟨ρ₁, hB₁c⟩ := isAConvergent_of_posDef_le hA_pd hB₁_pd hAB₁
  have hchain := l2_opNorm_compositeSolver_chain hA_pd hB₀_pd hB₁_pd hAB₁ hnorm_B₁
  refine ⟨A, B₀, B₁, 2, ρ₀, ρ₁, ?_, ?_, ?_, ?_, zero_lt_two, hA_pd, hB₀_pd, hB₁_pd, hAB₀, hAB₁,
    hnorm_B₁, hB₀c, hB₁c, posDef_compositeSolver hA_pd hB₀_pd hB₁c,
    isAConvergent_compositeSolver hA_pd hB₀_pd hB₀c hB₁c,
    le_compositeSolver hA_pd hB₀_pd hAB₀ hB₁c, hchain.1, hchain.2.1, hchain.2.2⟩
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A] at h00
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A, B₀] at h00
    norm_num at h00
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A, B₁] at h00
  · simp [A]

end ConcreteWitness

end Papers.arxiv_2509_09023
