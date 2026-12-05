module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A parameterized
   block-splitting preconditioner for indefinite least squares problem", arXiv:2507.16938 (v3),
   https://arxiv.org/abs/2507.16938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2507.16938/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Indefinite Least Squares Normal Equations, Block Reformulations, and PBS Splitting

This module formalizes Sections 1 and 2 (system setup) of Davod Khojasteh Salkuyeh,
*A parameterized block-splitting preconditioner for indefinite least squares problem*
(`arXiv:2507.16938v3`, `IndLS-Revised.tex`):

1. **Indefinite least squares (ILS) problem and normal equations (`Eq01`–`Eq04`)**:
   - The signature matrix `indefiniteSignMatrix p q R = fromBlocks 1 0 0 (-1)` (`J` in
     Eq. (2)), the indefinite least-squares objective
     `ilsObjective`, its reduction to classical Euclidean least squares
     (`Matrix.IsLeastSquaresSol`) when `IsEmpty q` or `IsEmpty p`, and the block decomposition
     for `A = fromRows A₁ A₂` and `b = Sum.elim b₁ b₂` (`\label{Eq04}`).
   - Variational equivalence between unique global minimization of `ilsObjective` for a fixed
     right-hand side `b`, the normal equations `(Aᵀ * J * A) *ᵥ x = Aᵀ *ᵥ (J *ᵥ b)`
     (`\label{Eq03}`), and positive definiteness of the Hessian `Aᵀ * J * A`.
2. **Xin–Meng block system and splittings (`EqBS`, `BS1`–`BS3`)**:
   - The `3 × 3` block system `xinMengMatrix` / `xinMengRhs` (`\label{EqBS}`),
     equivalence with the normal equations and residual `δ = b - A *ᵥ x`, invertibility iff
     `IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂)`, and the three block splittings `xinMengM₁`,
     `xinMengN₁` (`\label{BS1}`), `xinMengM₂`, `xinMengN₂` (`\label{BS2}`),
     and `xinMengM₃`, `xinMengN₃` (`\label{BS3}`).
3. **Song reformulation and the parameterized block splitting (`Eq05`–`Eq08`,
   `PointPro`)**:
   - Song's `(p ⊕ q) ⊕ n` system `songSystemMatrix` / `songRhs` (`\label{Eq05}`),
     premultiplied `(n ⊕ q) ⊕ n` system `pbsSystemMatrix` / `pbsRhs` (`\label{Eq06}`),
     determinant identity `(pbsSystemMatrix A₁ A₂).det = (A₁ᵀ * A₁ - A₂ᵀ * A₂).det`, and
     equivalence with the normal equations.
   - The parameterized block splitting `pbsM` / `pbsN` (`\label{Eq07}`), iteration
     matrix `pbsIterMatrix`, stationary step `pbsStep` (`\label{Eq08}`), explicit
     three-step forward solve `pbsM_inv_mulVec`, and the three-step point-by-point
     recurrence `pbsStep_eq_threeStep` (Eq. (15)).

## Main declarations

- `indefiniteSignMatrix`, `ilsObjective`,
  `ilsMin_iff_isLeastSquaresSol_of_isEmpty`,
  `ilsNormalEq_iff_of_isEmpty_right`,
  `ilsNormalEq_iff_of_isEmpty_left`,
  `ilsMax_iff_isLeastSquaresSol_of_isEmpty_left`,
  `not_exists_ilsMin_of_isEmpty_left`,
  `isSymm_transpose_mul_symm_mul`,
  `transpose_fromRows_mul_indefiniteSignMatrix_mul_fromRows`,
  `transpose_fromRows_mulVec_indefiniteSignMatrix`,
  `posDef_transpose_mul_self_of_posDef_sub`,
  `rank_eq_card_of_posDef_transpose_mul_self_sub`,
  `card_le_of_posDef_transpose_mul_self_sub`,
  `posDef_transpose_mul_self_of_rank`,
  `existsUnique_ilsMin_iff_posDef`,
  `existsUnique_ilsMin_fromRows_iff_posDef`, `ilsMin_iff_normalEq`.
- `xinMengMatrix`, `xinMengRhs`, `xinMengMatrix_mulVec_eq_iff`,
  `det_xinMengMatrix`, `isUnit_xinMengMatrix_iff`,
  `xinMengM₁`, `xinMengN₁`, `xinMengM₂`, `xinMengN₂`,
  `xinMengM₃`, `xinMengN₃`,
  `isMatrixSplitting_xinMeng₁`, `isMatrixSplitting_xinMeng₂`,
  `isMatrixSplitting_xinMeng₃`.
- `songSystemMatrix`, `songRhs`, `songSystemMatrix_mulVec_eq_iff`,
  `songSystemMatrix_premul_eq`, `songSystemMatrix_premul_mulVec`,
  `songRhs_premul_eq`,
  `pbsSystemMatrix`, `pbsRhs`, `pbsSystemMatrix_mulVec_eq_iff`,
  `det_pbsSystemMatrix`, `isUnit_pbsSystemMatrix_iff`,
  `pbsM`, `pbsN`, `pbsM_sub_pbsN`, `isUnit_pbsM_iff`,
  `isMatrixSplitting_pbs`, `pbsIterMatrix`, `pbsStep`,
  `pbsM_inv_mulVec`, `pbsStep_eq_threeStep`.

## Source correspondence

- `\label{Eq01}`, `\label{Eq02}`, `\label{Eq03}`, `\label{Eq04}` (`IndLS-Revised.tex`, Section 1):
  `indefiniteSignMatrix`, `ilsObjective`, `ilsMin_iff_isLeastSquaresSol_of_isEmpty`,
  `ilsNormalEq_iff_of_isEmpty_right`, `ilsNormalEq_iff_of_isEmpty_left`,
  `ilsMax_iff_isLeastSquaresSol_of_isEmpty_left`,
  `not_exists_ilsMin_of_isEmpty_left`, `ilsMin_iff_normalEq`,
  `existsUnique_ilsMin_iff_posDef`, `existsUnique_ilsMin_fromRows_iff_posDef`,
  `card_le_of_posDef_transpose_mul_self_sub`.
- `\label{EqBS}`, `\label{BS1}`, `\label{BS2}`, `\label{BS3}` (`IndLS-Revised.tex`, Section 1):
  `xinMengMatrix`, `xinMengRhs`, `xinMengMatrix_mulVec_eq_iff`,
  `xinMengM₁`/`xinMengN₁`, `xinMengM₂`/`xinMengN₂`,
  `xinMengM₃`/`xinMengN₃`.
- `\label{Eq05}` & `\label{Eq06}` (`IndLS-Revised.tex`, Section 1): `songSystemMatrix`, `songRhs`,
  `songSystemMatrix_mulVec_eq_iff`, `songSystemMatrix_premul_eq`,
  `songSystemMatrix_premul_mulVec`, `songRhs_premul_eq`,
  `pbsSystemMatrix`, `pbsRhs`, `pbsSystemMatrix_mulVec_eq_iff`, `det_pbsSystemMatrix`,
  `isUnit_pbsSystemMatrix_iff`.
- `\label{Eq07}` (`IndLS-Revised.tex`, Section 2): `pbsM`, `pbsN`,
  `pbsM_sub_pbsN`, `isUnit_pbsM_iff`, `isMatrixSplitting_pbs`.
- `\label{Eq08}` & `\label{PointPro}` (`IndLS-Revised.tex`, Section 2): `pbsIterMatrix`,
  `pbsStep`, `pbsM_inv_mulVec`, `pbsStep_eq_threeStep`.

## Formalization notes

`pbsStep_eq_threeStep` matches Eq. (15) of `IndLS-Revised.tex` (`x^(k+1) = P⁻¹ (-δ̂₁^(k) + b̂₁)`).
See `Papers/arxiv-2507.16938/README.md` (`## Formalization Notes`) and `Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2507_16938

open Matrix
open scoped MatrixOrder

/-! ### 1. Indefinite Least Squares Objective, Signature Matrix, and Normal Equations -/

section SignMatrix

variable {p q R : Type*}

/-- Signature matrix `J = diag(I_p, -I_q)` on `(p ⊕ q) × (p ⊕ q)`. -/
def indefiniteSignMatrix (p q R : Type*) [DecidableEq p] [DecidableEq q] [Ring R] :
    Matrix (p ⊕ q) (p ⊕ q) R :=
  fromBlocks (1 : Matrix p p R) 0 0 (-1 : Matrix q q R)

/-- Definitional unfolding of `indefiniteSignMatrix`. -/
theorem indefiniteSignMatrix_def [DecidableEq p] [DecidableEq q] [Ring R] :
    indefiniteSignMatrix p q R = fromBlocks (1 : Matrix p p R) 0 0 (-1 : Matrix q q R) := rfl

@[simp, grind =]
theorem indefiniteSignMatrix_inl_inl [DecidableEq p] [DecidableEq q] [Ring R] (i j : p) :
    indefiniteSignMatrix p q R (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [indefiniteSignMatrix_def, Matrix.one_apply]

@[simp, grind =]
theorem indefiniteSignMatrix_inl_inr [DecidableEq p] [DecidableEq q] [Ring R] (i : p) (j : q) :
    indefiniteSignMatrix p q R (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =]
theorem indefiniteSignMatrix_inr_inl [DecidableEq p] [DecidableEq q] [Ring R] (i : q) (j : p) :
    indefiniteSignMatrix p q R (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem indefiniteSignMatrix_inr_inr [DecidableEq p] [DecidableEq q] [Ring R] (i j : q) :
    indefiniteSignMatrix p q R (Sum.inr i) (Sum.inr j) = -(if i = j then (1 : R) else 0) := by
  simp [indefiniteSignMatrix_def, Matrix.one_apply]

/-- `indefiniteSignMatrix p q R` is symmetric. -/
theorem isSymm_indefiniteSignMatrix [DecidableEq p] [DecidableEq q] [Ring R] :
    (indefiniteSignMatrix p q R).IsSymm := by
  rw [IsSymm, indefiniteSignMatrix_def, fromBlocks_transpose, transpose_one, transpose_zero,
    transpose_neg, transpose_one]
  rfl

/-- `indefiniteSignMatrix p q R` squares to the identity matrix. -/
@[simp, grind =]
theorem indefiniteSignMatrix_mul_self [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    [Ring R] :
    indefiniteSignMatrix p q R * indefiniteSignMatrix p q R = 1 := by
  rw [indefiniteSignMatrix_def, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul, neg_neg,
    add_zero, zero_add, fromBlocks_one]

/-- `indefiniteSignMatrix p q R` is invertible with inverse equal to itself. -/
theorem isUnit_indefiniteSignMatrix [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    [Ring R] :
    IsUnit (indefiniteSignMatrix p q R) :=
  ⟨⟨indefiniteSignMatrix p q R, indefiniteSignMatrix p q R,
    indefiniteSignMatrix_mul_self, indefiniteSignMatrix_mul_self⟩, rfl⟩

/-- Applying `indefiniteSignMatrix p q R` to a partitioned vector `Sum.elim u v` negates `v`. -/
@[simp, grind =]
theorem indefiniteSignMatrix_mulVec_sumElim [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    [Ring R] (u : p → R) (v : q → R) :
    indefiniteSignMatrix p q R *ᵥ Sum.elim u v = Sum.elim u (-v) := by
  rw [indefiniteSignMatrix_def, fromBlocks_mulVec]
  ext (i | j) <;> simp [neg_mulVec]

end SignMatrix

section BlockAlgebra

variable {m p q n R : Type*}

/-- Hessian `Aᵀ * J * A` of a partitioned matrix `A = fromRows A₁ A₂` with `J = diag(I_p, -I_q)`
equals `A₁ᵀ * A₁ - A₂ᵀ * A₂`. -/
theorem transpose_fromRows_mul_indefiniteSignMatrix_mul_fromRows [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] [CommRing R] (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    (fromRows A₁ A₂)ᵀ * indefiniteSignMatrix p q R * fromRows A₁ A₂ =
      A₁ᵀ * A₁ - A₂ᵀ * A₂ := by
  rw [transpose_fromRows, indefiniteSignMatrix_def, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
    Matrix.neg_mul, sub_eq_add_neg]

/-- Normal-equation right-hand side `Aᵀ *ᵥ (J *ᵥ b)` for `A = fromRows A₁ A₂` and
`b = Sum.elim b₁ b₂` equals `A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂`. -/
theorem transpose_fromRows_mulVec_indefiniteSignMatrix [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] [CommRing R] (A₁ : Matrix p n R) (A₂ : Matrix q n R)
    (b₁ : p → R) (b₂ : q → R) :
    (fromRows A₁ A₂)ᵀ *ᵥ (indefiniteSignMatrix p q R *ᵥ Sum.elim b₁ b₂) =
      A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
  rw [indefiniteSignMatrix_mulVec_sumElim, transpose_fromRows, fromCols_mulVec_sumElim,
    mulVec_neg, sub_eq_add_neg]

/-- If `J` is symmetric, then `Aᵀ * J * A` is symmetric. -/
theorem isSymm_transpose_mul_symm_mul [Fintype m] [CommRing R] (A : Matrix m n R)
    {J : Matrix m m R} (hJ : J.IsSymm) : (Aᵀ * J * A).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hJ.eq, Matrix.mul_assoc]

end BlockAlgebra

section RankAndPosDef

variable {p q n : Type*} [Fintype p] [Fintype q]

/-- If `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite, then `A₁ᵀ * A₁` is positive definite. -/
theorem posDef_transpose_mul_self_of_posDef_sub [Finite n] {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ}
    (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) : (A₁ᵀ * A₁).PosDef := by
  have hsum : A₁ᵀ * A₁ = (A₁ᵀ * A₁ - A₂ᵀ * A₂) + A₂ᵀ * A₂ := by abel
  have hpsd : (A₂ᵀ * A₂).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A₂
  rw [hsum]
  exact hSPD.add_posSemidef hpsd

/-- If `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite, then `A₁` has full column rank. -/
theorem rank_eq_card_of_posDef_transpose_mul_self_sub [Fintype n] {A₁ : Matrix p n ℝ}
    {A₂ : Matrix q n ℝ} (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    A₁.rank = Fintype.card n := by
  have hP := posDef_transpose_mul_self_of_posDef_sub hSPD
  rw [rank_eq_card_iff_mulVec_injective]
  intro x₁ x₂ h
  have hsub : A₁ *ᵥ (x₁ - x₂) = 0 := by rw [mulVec_sub, h, sub_self]
  have hquad : (x₁ - x₂) ⬝ᵥ ((A₁ᵀ * A₁) *ᵥ (x₁ - x₂)) = 0 := by
    rw [← mulVec_mulVec, hsub, mulVec_zero, dotProduct_zero]
  by_contra hne
  have hpos : 0 < (x₁ - x₂) ⬝ᵥ ((A₁ᵀ * A₁) *ᵥ (x₁ - x₂)) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- If `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite, then `Fintype.card n ≤ Fintype.card p` and
hence `Fintype.card n ≤ Fintype.card (p ⊕ q)` (`m ≥ n` in `\label{Eq01}`). -/
theorem card_le_of_posDef_transpose_mul_self_sub [Fintype n] {A₁ : Matrix p n ℝ}
    {A₂ : Matrix q n ℝ} (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    Fintype.card n ≤ Fintype.card p ∧ Fintype.card n ≤ Fintype.card (p ⊕ q) := by
  have hle : Fintype.card n ≤ Fintype.card p :=
    (rank_eq_card_of_posDef_transpose_mul_self_sub hSPD) ▸ A₁.rank_le_card_height
  refine ⟨hle, hle.trans ?_⟩
  rw [Fintype.card_sum]
  exact Nat.le_add_right _ _

/-- If `A₁ : Matrix p n ℝ` has full column rank `A₁.rank = Fintype.card n`, then `A₁ᵀ * A₁` is
positive definite. -/
theorem posDef_transpose_mul_self_of_rank [Fintype n] {A₁ : Matrix p n ℝ}
    (hA₁ : A₁.rank = Fintype.card n) :
    (A₁ᵀ * A₁).PosDef := by
  have hinj : Function.Injective A₁.mulVec := (rank_eq_card_iff_mulVec_injective A₁).mp hA₁
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self A₁ hinj

end RankAndPosDef

section ILSObjective

variable {m n p q : Type*}

/-- Objective `(b - A *ᵥ x) ⬝ᵥ (J *ᵥ (b - A *ᵥ x))` of the indefinite least squares problem. -/
def ilsObjective [Fintype m] [Fintype n] (A : Matrix m n ℝ) (J : Matrix m m ℝ)
    (b : m → ℝ) (x : n → ℝ) : ℝ :=
  (b - A *ᵥ x) ⬝ᵥ (J *ᵥ (b - A *ᵥ x))

/-- Definitional unfolding of `ilsObjective`. -/
theorem ilsObjective_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (J : Matrix m m ℝ)
    (b : m → ℝ) (x : n → ℝ) :
    ilsObjective A J b x = (b - A *ᵥ x) ⬝ᵥ (J *ᵥ (b - A *ᵥ x)) := rfl

/-- Partitioned form of `ilsObjective` for `A = fromRows A₁ A₂` and `b = Sum.elim b₁ b₂`:
`‖b₁ - A₁ x‖₂² - ‖b₂ - A₂ x‖₂²`. -/
theorem ilsObjective_fromRows [Fintype p] [Fintype q] [Fintype n] [DecidableEq p] [DecidableEq q]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (x : n → ℝ) :
    ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) x =
      (b₁ - A₁ *ᵥ x) ⬝ᵥ (b₁ - A₁ *ᵥ x) - (b₂ - A₂ *ᵥ x) ⬝ᵥ (b₂ - A₂ *ᵥ x) := by
  have hres : Sum.elim b₁ b₂ - fromRows A₁ A₂ *ᵥ x =
      Sum.elim (b₁ - A₁ *ᵥ x) (b₂ - A₂ *ᵥ x) := by
    ext (i | j) <;> simp [fromRows_mulVec]
  rw [ilsObjective_def, hres, indefiniteSignMatrix_mulVec_sumElim, sumElim_dotProduct_sumElim,
    dotProduct_neg, ← sub_eq_add_neg]

/-- When `q` is empty, minimizing `ilsObjective` reduces to classical Euclidean least
squares minimization (`Matrix.IsLeastSquaresSol`). -/
theorem ilsMin_iff_isLeastSquaresSol_of_isEmpty [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq p] [DecidableEq q] [DecidableEq n] [IsEmpty q]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (x : n → ℝ) :
    (∀ y : n → ℝ,
      ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) x ≤
        ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) y) ↔
      A₁.IsLeastSquaresSol (WithLp.toLp 2 b₁) (WithLp.toLp 2 x) := by
  have hobj : ∀ y : n → ℝ,
      ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) y =
        ‖A₁.toEuclideanLin (WithLp.toLp 2 y) - WithLp.toLp 2 b₁‖ ^ 2 := by
    intro y
    rw [ilsObjective_fromRows, show (b₂ - A₂ *ᵥ y) ⬝ᵥ (b₂ - A₂ *ᵥ y) = 0 from by
      simp [dotProduct], sub_zero, EuclideanSpace.norm_sq_eq]
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (b₁ i - (A₁ *ᵥ y) i) * (b₁ i - (A₁ *ᵥ y) i) = ‖(A₁ *ᵥ y) i - b₁ i‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hobj, isLeastSquaresSol_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using h y.ofLp)
  · exact pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 y)) 2

/-- When `q` is empty, the indefinite least squares normal equations reduce to the classical
normal equations `(A₁ᵀ * A₁) *ᵥ x = A₁ᵀ *ᵥ b₁`. -/
theorem ilsNormalEq_iff_of_isEmpty_right [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq p] [DecidableEq q] [IsEmpty q]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (x : n → ℝ) :
    ((fromRows A₁ A₂)ᵀ * indefiniteSignMatrix p q ℝ * fromRows A₁ A₂) *ᵥ x =
      (fromRows A₁ A₂)ᵀ *ᵥ (indefiniteSignMatrix p q ℝ *ᵥ Sum.elim b₁ b₂) ↔
      (A₁ᵀ * A₁) *ᵥ x = A₁ᵀ *ᵥ b₁ := by
  have hA₂ : A₂ᵀ * A₂ = 0 := by ext i j; simp [Matrix.mul_apply]
  have hb₂ : A₂ᵀ *ᵥ b₂ = 0 := by ext i; simp [mulVec]
  rw [transpose_fromRows_mul_indefiniteSignMatrix_mul_fromRows,
    transpose_fromRows_mulVec_indefiniteSignMatrix, hA₂, hb₂, sub_zero, sub_zero]

/-- When `p` is empty, the indefinite least squares normal equations reduce to the classical
normal equations `(A₂ᵀ * A₂) *ᵥ x = A₂ᵀ *ᵥ b₂`. -/
theorem ilsNormalEq_iff_of_isEmpty_left [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq p] [DecidableEq q] [IsEmpty p]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (x : n → ℝ) :
    ((fromRows A₁ A₂)ᵀ * indefiniteSignMatrix p q ℝ * fromRows A₁ A₂) *ᵥ x =
      (fromRows A₁ A₂)ᵀ *ᵥ (indefiniteSignMatrix p q ℝ *ᵥ Sum.elim b₁ b₂) ↔
      (A₂ᵀ * A₂) *ᵥ x = A₂ᵀ *ᵥ b₂ := by
  have hA₁ : A₁ᵀ * A₁ = 0 := by ext i j; simp [Matrix.mul_apply]
  have hb₁ : A₁ᵀ *ᵥ b₁ = 0 := by ext i; simp [mulVec]
  rw [transpose_fromRows_mul_indefiniteSignMatrix_mul_fromRows,
    transpose_fromRows_mulVec_indefiniteSignMatrix, hA₁, hb₁, zero_sub, zero_sub,
    neg_mulVec, neg_inj]

/-- When `p` is empty, maximizing `ilsObjective` (equivalently minimizing `-ilsObjective`)
reduces to classical Euclidean least squares minimization (`Matrix.IsLeastSquaresSol`). -/
theorem ilsMax_iff_isLeastSquaresSol_of_isEmpty_left [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq p] [DecidableEq q] [DecidableEq n] [IsEmpty p]
    (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ) (b₁ : p → ℝ) (b₂ : q → ℝ) (x : n → ℝ) :
    (∀ y : n → ℝ,
      ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) y ≤
        ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) x) ↔
      A₂.IsLeastSquaresSol (WithLp.toLp 2 b₂) (WithLp.toLp 2 x) := by
  have hobj : ∀ y : n → ℝ,
      ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) y =
        -‖A₂.toEuclideanLin (WithLp.toLp 2 y) - WithLp.toLp 2 b₂‖ ^ 2 := by
    intro y
    rw [ilsObjective_fromRows, show (b₁ - A₁ *ᵥ y) ⬝ᵥ (b₁ - A₁ *ᵥ y) = 0 from by
      simp [dotProduct], zero_sub, EuclideanSpace.norm_sq_eq, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (b₂ i - (A₂ *ᵥ y) i) * (b₂ i - (A₂ *ᵥ y) i) = ‖(A₂ *ᵥ y) i - b₂ i‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hobj, neg_le_neg_iff, isLeastSquaresSol_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using h y.ofLp)
  · exact pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 y)) 2

/-- When `p` is empty and `A₂ ≠ 0`, `ilsObjective` equals `-‖b₂ - A₂ y‖₂²` and is unbounded below,
so no global minimizer exists. -/
theorem not_exists_ilsMin_of_isEmpty_left [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq p] [DecidableEq q] [IsEmpty p]
    (A₁ : Matrix p n ℝ) {A₂ : Matrix q n ℝ} (hA₂ : A₂ ≠ 0) (b₁ : p → ℝ) (b₂ : q → ℝ) :
    ¬ ∃ x : n → ℝ, ∀ y : n → ℝ,
      ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) x ≤
        ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) y := by
  classical
  have hij : ∃ i : q, ∃ j : n, A₂ i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA₂ (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hij
  let v : n → ℝ := Pi.single j 1
  let w : q → ℝ := A₂ *ᵥ v
  have hwi : w i = A₂ i j := by
    simp [w, v]
  have hww : 0 < w ⬝ᵥ w := by
    rw [dotProduct]
    refine Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (w k)) ⟨i, Finset.mem_univ i, ?_⟩
    rw [hwi]
    exact mul_self_pos.mpr hij
  intro ⟨x, hx⟩
  set r : q → ℝ := b₂ - A₂ *ᵥ x
  have hobj : ∀ y : n → ℝ,
      ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) y =
        -((b₂ - A₂ *ᵥ y) ⬝ᵥ (b₂ - A₂ *ᵥ y)) := by
    intro y
    rw [ilsObjective_fromRows, show (b₁ - A₁ *ᵥ y) ⬝ᵥ (b₁ - A₁ *ᵥ y) = 0 from by
      simp [dotProduct], zero_sub]
  let a : ℝ := w ⬝ᵥ w
  let c : ℝ := r ⬝ᵥ w
  let t : ℝ := (2 * |c| + 1) / a
  have ht_pos : 0 < t := div_pos (by positivity) hww
  have hta : t * a = 2 * |c| + 1 := div_mul_cancel₀ _ hww.ne'
  have hquad_pos : 0 < t ^ 2 * a - 2 * t * c := by
    have h1 : 0 < t * a - 2 * c := by rw [hta]; linarith [le_abs_self c]
    calc
      0 < t * (t * a - 2 * c) := mul_pos ht_pos h1
      _ = t ^ 2 * a - 2 * t * c := by ring
  have hdiff : b₂ - A₂ *ᵥ (x + t • v) = r - t • w := by
    rw [mulVec_add, mulVec_smul, sub_add_eq_sub_sub]
  have hexp : (r - t • w) ⬝ᵥ (r - t • w) = r ⬝ᵥ r - 2 * t * c + t ^ 2 * a := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm w r]
    ring
  have hle := hx (x + t • v)
  rw [hobj x, hobj (x + t • v), hdiff, hexp] at hle
  change -(r ⬝ᵥ r) ≤ -(r ⬝ᵥ r - 2 * t * c + t ^ 2 * a) at hle
  linarith

private lemma eq_zero_of_forall_sq_sub_two_mul_nonneg {a c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * c) : c = 0 := by
  by_contra hc
  have hpos : 0 < |a| + 1 := by positivity
  let t : ℝ := c / (|a| + 1)
  have ht := h t
  have hid : (t ^ 2 * a - 2 * t * c) * (|a| + 1) ^ 2 = c ^ 2 * (a - 2 * (|a| + 1)) := by
    dsimp [t]; field_simp [hpos.ne']
  have hneg : a - 2 * (|a| + 1) < 0 := by linarith [le_abs_self a, abs_nonneg a]
  have hmul : 0 ≤ c ^ 2 * (a - 2 * (|a| + 1)) := by
    rw [← hid]
    exact mul_nonneg ht (sq_nonneg _)
  nlinarith [sq_pos_of_ne_zero hc]

private lemma ilsObjective_shift_eq [Fintype m] [Fintype n] (A : Matrix m n ℝ) {J : Matrix m m ℝ}
    (hJ : J.IsSymm) (b : m → ℝ) (x₀ h : n → ℝ) :
    ilsObjective A J b (x₀ + h) - ilsObjective A J b x₀ =
      h ⬝ᵥ ((Aᵀ * J * A) *ᵥ h) - 2 * (h ⬝ᵥ (Aᵀ *ᵥ (J *ᵥ b) - (Aᵀ * J * A) *ᵥ x₀)) := by
  set r₀ : m → ℝ := b - A *ᵥ x₀
  have hdiff : b - A *ᵥ (x₀ + h) = r₀ - A *ᵥ h := by
    rw [mulVec_add, sub_add_eq_sub_sub]
  have hcross1 : r₀ ⬝ᵥ (J *ᵥ (A *ᵥ h)) = h ⬝ᵥ (Aᵀ *ᵥ (J *ᵥ r₀)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hJ.eq, dotProduct_mulVec, ← mulVec_transpose,
      dotProduct_comm]
  have hcross2 : (A *ᵥ h) ⬝ᵥ (J *ᵥ r₀) = h ⬝ᵥ (Aᵀ *ᵥ (J *ᵥ r₀)) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hquad : (A *ᵥ h) ⬝ᵥ (J *ᵥ (A *ᵥ h)) = h ⬝ᵥ ((Aᵀ * J * A) *ᵥ h) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
      dotProduct_comm]
  have hgrad : Aᵀ *ᵥ (J *ᵥ r₀) = Aᵀ *ᵥ (J *ᵥ b) - (Aᵀ * J * A) *ᵥ x₀ := by
    dsimp [r₀]
    rw [mulVec_sub, mulVec_sub,
      show Aᵀ *ᵥ (J *ᵥ (A *ᵥ x₀)) = (Aᵀ * J * A) *ᵥ x₀ by rw [mulVec_mulVec, mulVec_mulVec]]
  rw [ilsObjective_def, ilsObjective_def, hdiff, sub_dotProduct, mulVec_sub, dotProduct_sub,
    dotProduct_sub, hcross1, hcross2, hquad, hgrad]
  ring

/-- **Hessian expansion around a solution of the normal equations**: if `J` is symmetric and
`(Aᵀ * J * A) *ᵥ x₀ = Aᵀ *ᵥ (J *ᵥ b)`, then
`ilsObjective A J b x - ilsObjective A J b x₀ = (x - x₀) ⬝ᵥ ((Aᵀ * J * A) *ᵥ (x - x₀))`. -/
theorem ilsObjective_sub_eq_of_normalEq [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    {J : Matrix m m ℝ} (hJ : J.IsSymm) (b : m → ℝ) (x₀ x : n → ℝ)
    (hnorm : (Aᵀ * J * A) *ᵥ x₀ = Aᵀ *ᵥ (J *ᵥ b)) :
    ilsObjective A J b x - ilsObjective A J b x₀ =
      (x - x₀) ⬝ᵥ ((Aᵀ * J * A) *ᵥ (x - x₀)) := by
  have hx := ilsObjective_shift_eq A hJ b x₀ (x - x₀)
  rw [add_sub_cancel, hnorm, sub_self, dotProduct_zero, mul_zero, sub_zero] at hx
  exact hx

/-- When `J` is symmetric and `Aᵀ * J * A` is positive definite, `x` is a global minimizer of
`ilsObjective A J b` if and only if `x` satisfies the normal equations
`(Aᵀ * J * A) *ᵥ x = Aᵀ *ᵥ (J *ᵥ b)`. -/
theorem ilsMin_iff_normalEq [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {J : Matrix m m ℝ} (hJ : J.IsSymm) (hSPD : (Aᵀ * J * A).PosDef) (b : m → ℝ) (x : n → ℝ) :
    (∀ y : n → ℝ, ilsObjective A J b x ≤ ilsObjective A J b y) ↔
      (Aᵀ * J * A) *ᵥ x = Aᵀ *ᵥ (J *ᵥ b) := by
  classical
  refine ⟨fun hmin ↦ ?_, fun hnorm y ↦ ?_⟩
  · set H : Matrix n n ℝ := Aᵀ * J * A
    set g : n → ℝ := Aᵀ *ᵥ (J *ᵥ b) - H *ᵥ x
    have hg0 : ∀ v : n → ℝ, v ⬝ᵥ g = 0 := fun v ↦ by
      refine eq_zero_of_forall_sq_sub_two_mul_nonneg (a := v ⬝ᵥ (H *ᵥ v)) fun t ↦ ?_
      have hdiff := ilsObjective_shift_eq A hJ b x (t • v)
      have h0 : 0 ≤ ilsObjective A J b (x + t • v) - ilsObjective A J b x :=
        sub_nonneg.mpr (hmin (x + t • v))
      rw [hdiff, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at h0
      linarith
    have hg_vec : g = 0 := by
      ext i
      simpa using hg0 (Pi.single i 1)
    exact (sub_eq_zero.mp hg_vec).symm
  · have hexp := ilsObjective_sub_eq_of_normalEq A hJ b x y hnorm
    have hnn : 0 ≤ (y - x) ⬝ᵥ ((Aᵀ * J * A) *ᵥ (y - x)) := by
      simpa only [star_trivial] using hSPD.posSemidef.dotProduct_mulVec_nonneg (y - x)
    linarith

/-- If for a single right-hand side `b` the indefinite least squares problem has a unique global
minimizer (with symmetric `J`), then the Hessian `Aᵀ * J * A` is symmetric positive definite. -/
theorem posDef_hessian_of_existsUnique_ilsMin [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    {J : Matrix m m ℝ} (hJ : J.IsSymm) {b : m → ℝ}
    (huniq : ∃! x : n → ℝ, ∀ y : n → ℝ, ilsObjective A J b x ≤ ilsObjective A J b y) :
    (Aᵀ * J * A).PosDef := by
  classical
  obtain ⟨x₀, hx₀, huniq₀⟩ := huniq
  set H : Matrix n n ℝ := Aᵀ * J * A
  have hH_symm : H.IsSymm := isSymm_transpose_mul_symm_mul A hJ
  set g : n → ℝ := Aᵀ *ᵥ (J *ᵥ b) - H *ᵥ x₀
  have hquad_nonneg : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (H *ᵥ v) ∧ v ⬝ᵥ g = 0 := fun v ↦ by
    have hpoly : ∀ t : ℝ, 0 ≤ t ^ 2 * (v ⬝ᵥ (H *ᵥ v)) - 2 * t * (v ⬝ᵥ g) := fun t ↦ by
      have hdiff := ilsObjective_shift_eq A hJ b x₀ (t • v)
      have h0 : 0 ≤ ilsObjective A J b (x₀ + t • v) - ilsObjective A J b x₀ :=
        sub_nonneg.mpr (hx₀ (x₀ + t • v))
      rw [hdiff, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at h0
      linarith
    have hvg : v ⬝ᵥ g = 0 := eq_zero_of_forall_sq_sub_two_mul_nonneg hpoly
    have hvHv : 0 ≤ v ⬝ᵥ (H *ᵥ v) := by
      have h1 := hpoly 1
      rw [hvg, mul_zero, sub_zero, one_pow, one_mul] at h1
      exact h1
    exact ⟨hvHv, hvg⟩
  have hH_herm : H.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hH_symm.eq
  refine PosDef.of_dotProduct_mulVec_pos hH_herm fun v hv ↦ ?_
  rcases (hquad_nonneg v).1.eq_or_lt with hzero | hpos
  · have hHv_zero : H *ᵥ v = 0 := by
      have hlin : ∀ w : n → ℝ, w ⬝ᵥ (H *ᵥ v) = 0 := fun w ↦ by
        refine neg_eq_zero.mp <|
          eq_zero_of_forall_sq_sub_two_mul_nonneg (a := w ⬝ᵥ (H *ᵥ w))
            (c := -(w ⬝ᵥ (H *ᵥ v))) fun t ↦ ?_
        have hpsd := (hquad_nonneg (v + t • w)).1
        have hexp : (v + t • w) ⬝ᵥ (H *ᵥ (v + t • w)) =
            v ⬝ᵥ (H *ᵥ v) + 2 * t * (w ⬝ᵥ (H *ᵥ v)) + t ^ 2 * (w ⬝ᵥ (H *ᵥ w)) := by
          have hcross : v ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ (H *ᵥ v) := by
            rw [hH_symm.dotProduct_mulVec_comm, dotProduct_comm]
          simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_smul,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross]
          ring
        rw [hexp, ← hzero, zero_add] at hpsd
        linarith
      ext i
      simpa using hlin (Pi.single i 1)
    have hx₀v : ∀ y : n → ℝ, ilsObjective A J b (x₀ + v) ≤ ilsObjective A J b y := fun y ↦ by
      have hid := ilsObjective_shift_eq A hJ b x₀ v
      rw [hHv_zero, dotProduct_zero, (hquad_nonneg v).2, mul_zero, sub_zero, sub_eq_zero] at hid
      rw [hid]
      exact hx₀ y
    have heq : x₀ + v = x₀ := huniq₀ (x₀ + v) hx₀v
    exact False.elim (hv (add_eq_left.mp heq))
  · simpa only [star_trivial] using hpos

/-- **Unique solvability equivalence (`\label{Eq01}`, `\label{Eq03}`)**: when `J` is symmetric, for
any fixed right-hand side `b`, the indefinite least squares problem `ilsObjective A J b` admits a
unique global minimizer if and only if the Hessian `Aᵀ * J * A` is symmetric positive definite. -/
theorem existsUnique_ilsMin_iff_posDef [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {J : Matrix m m ℝ} (hJ : J.IsSymm) (b : m → ℝ) :
    (∃! x : n → ℝ, ∀ y : n → ℝ, ilsObjective A J b x ≤ ilsObjective A J b y) ↔
      (Aᵀ * J * A).PosDef := by
  classical
  refine ⟨posDef_hessian_of_existsUnique_ilsMin hJ, fun hSPD ↦ ?_⟩
  let x₀ : n → ℝ := (Aᵀ * J * A)⁻¹ *ᵥ (Aᵀ *ᵥ (J *ᵥ b))
  have hx₀_norm : (Aᵀ * J * A) *ᵥ x₀ = Aᵀ *ᵥ (J *ᵥ b) := by
    have hdet : IsUnit (Aᵀ * J * A).det := (Aᵀ * J * A).isUnit_iff_isUnit_det.mp hSPD.isUnit
    rw [show x₀ = (Aᵀ * J * A)⁻¹ *ᵥ (Aᵀ *ᵥ (J *ᵥ b)) from rfl, mulVec_mulVec,
      mul_nonsing_inv _ hdet, one_mulVec]
  refine ⟨x₀, (ilsMin_iff_normalEq hJ hSPD b x₀).mpr hx₀_norm, fun x hx ↦ ?_⟩
  have hx_norm := (ilsMin_iff_normalEq hJ hSPD b x).mp hx
  have hdiff : (Aᵀ * J * A) *ᵥ (x - x₀) = 0 := by
    rw [mulVec_sub, hx_norm, hx₀_norm, sub_self]
  exact sub_eq_zero.mp
    (mulVec_injective_iff_isUnit.mpr hSPD.isUnit (hdiff.trans (mulVec_zero _).symm))

/-- **Partitioned unique solvability equivalence (`\label{Eq01}`, `\label{Eq03}`, `\label{Eq04}`)**:
for partitioned `A = fromRows A₁ A₂` and `b = Sum.elim b₁ b₂` with `J = indefiniteSignMatrix p q ℝ`,
the indefinite least squares problem admits a unique global minimizer if and only if
`A₁ᵀ * A₁ - A₂ᵀ * A₂` is symmetric positive definite. -/
theorem existsUnique_ilsMin_fromRows_iff_posDef [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq p] [DecidableEq q] (A₁ : Matrix p n ℝ) (A₂ : Matrix q n ℝ)
    (b₁ : p → ℝ) (b₂ : q → ℝ) :
    (∃! x : n → ℝ, ∀ y : n → ℝ,
      ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) x ≤
        ilsObjective (fromRows A₁ A₂) (indefiniteSignMatrix p q ℝ) (Sum.elim b₁ b₂) y) ↔
      (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef := by
  rw [existsUnique_ilsMin_iff_posDef (isSymm_indefiniteSignMatrix (p := p) (q := q) (R := ℝ)),
    transpose_fromRows_mul_indefiniteSignMatrix_mul_fromRows]

end ILSObjective

/-! ### 2. Xin–Meng Block System and Block Splittings (`EqBS`, `BS1`–`BS3`) -/

section XinMeng

section XinMengDefs

variable {p q n R : Type*}

/-- Coefficient matrix `ℬ` of the Xin–Meng block formulation (`\label{EqBS}`):
`[[I, A₁, 0], [0, P, A₂ᵀ], [0, A₂, I]]` with `P = A₁ᵀ * A₁`. -/
def xinMengMatrix [Fintype p] [DecidableEq p] [DecidableEq q] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    Matrix ((p ⊕ n) ⊕ q) ((p ⊕ n) ⊕ q) R :=
  fromBlocks3 (1 : Matrix p p R) A₁ 0 0 (A₁ᵀ * A₁) A₂ᵀ 0 A₂ 1

/-- Definitional unfolding of `xinMengMatrix`. -/
theorem xinMengMatrix_def [Fintype p] [DecidableEq p] [DecidableEq q] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    xinMengMatrix A₁ A₂ = fromBlocks3 (1 : Matrix p p R) A₁ 0 0 (A₁ᵀ * A₁) A₂ᵀ 0 A₂ 1 := rfl

/-- Right-hand side vector `(b₁; A₁ᵀ b₁; b₂)` of the Xin–Meng block system (`\label{EqBS}`). -/
def xinMengRhs [Fintype p] [CommRing R] (A₁ : Matrix p n R) (b₁ : p → R) (b₂ : q → R) :
    (p ⊕ n) ⊕ q → R :=
  vec3 b₁ (A₁ᵀ *ᵥ b₁) b₂

/-- Definitional unfolding of `xinMengRhs`. -/
theorem xinMengRhs_def [Fintype p] [CommRing R] (A₁ : Matrix p n R) (b₁ : p → R) (b₂ : q → R) :
    xinMengRhs A₁ b₁ b₂ = vec3 b₁ (A₁ᵀ *ᵥ b₁) b₂ := rfl

/-- First Xin–Meng preconditioner `ℳ₁ = diag(I, P, I)` (`\label{BS1}`). -/
def xinMengM₁ [Fintype p] [DecidableEq p] [DecidableEq q] [CommRing R] (A₁ : Matrix p n R) :
    Matrix ((p ⊕ n) ⊕ q) ((p ⊕ n) ⊕ q) R :=
  fromBlocks3 (1 : Matrix p p R) 0 0 0 (A₁ᵀ * A₁) 0 0 0 (1 : Matrix q q R)

/-- Definitional unfolding of `xinMengM₁`. -/
theorem xinMengM₁_def [Fintype p] [DecidableEq p] [DecidableEq q] [CommRing R]
    (A₁ : Matrix p n R) :
    xinMengM₁ (q := q) A₁ = fromBlocks3 (1 : Matrix p p R) 0 0 0 (A₁ᵀ * A₁) 0 0 0 1 := rfl

/-- First Xin–Meng remainder `𝒩₁` (`\label{BS1}`). -/
def xinMengN₁ [CommRing R] (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    Matrix ((p ⊕ n) ⊕ q) ((p ⊕ n) ⊕ q) R :=
  fromBlocks3 0 (-A₁) 0 0 0 (-A₂ᵀ) 0 (-A₂) 0

/-- Definitional unfolding of `xinMengN₁`. -/
theorem xinMengN₁_def [CommRing R] (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    xinMengN₁ A₁ A₂ = fromBlocks3 0 (-A₁) 0 0 0 (-A₂ᵀ) 0 (-A₂) 0 := rfl

/-- Second Xin–Meng preconditioner `ℳ₂` (`\label{BS2}`). -/
def xinMengM₂ [Fintype p] [DecidableEq p] [DecidableEq q] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    Matrix ((p ⊕ n) ⊕ q) ((p ⊕ n) ⊕ q) R :=
  fromBlocks3 (1 : Matrix p p R) 0 0 0 (A₁ᵀ * A₁) A₂ᵀ 0 0 (1 : Matrix q q R)

/-- Definitional unfolding of `xinMengM₂`. -/
theorem xinMengM₂_def [Fintype p] [DecidableEq p] [DecidableEq q] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    xinMengM₂ A₁ A₂ = fromBlocks3 (1 : Matrix p p R) 0 0 0 (A₁ᵀ * A₁) A₂ᵀ 0 0 1 := rfl

/-- Second Xin–Meng remainder `𝒩₂` (`\label{BS2}`). -/
def xinMengN₂ [CommRing R] (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    Matrix ((p ⊕ n) ⊕ q) ((p ⊕ n) ⊕ q) R :=
  fromBlocks3 0 (-A₁) 0 0 0 0 0 (-A₂) 0

/-- Definitional unfolding of `xinMengN₂`. -/
theorem xinMengN₂_def [CommRing R] (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    xinMengN₂ A₁ A₂ = fromBlocks3 0 (-A₁) 0 0 0 0 0 (-A₂) 0 := rfl

/-- Third Xin–Meng preconditioner `ℳ₃` (`\label{BS3}`). -/
def xinMengM₃ [Fintype p] [DecidableEq p] [DecidableEq q] [CommRing R] (A₁ : Matrix p n R) :
    Matrix ((p ⊕ n) ⊕ q) ((p ⊕ n) ⊕ q) R :=
  fromBlocks3 (1 : Matrix p p R) A₁ 0 0 (A₁ᵀ * A₁) 0 0 0 (1 : Matrix q q R)

/-- Definitional unfolding of `xinMengM₃`. -/
theorem xinMengM₃_def [Fintype p] [DecidableEq p] [DecidableEq q] [CommRing R]
    (A₁ : Matrix p n R) :
    xinMengM₃ (q := q) A₁ = fromBlocks3 (1 : Matrix p p R) A₁ 0 0 (A₁ᵀ * A₁) 0 0 0 1 := rfl

/-- Third Xin–Meng remainder `𝒩₃` (`\label{BS3}`). -/
def xinMengN₃ {p : Type*} [CommRing R] (A₂ : Matrix q n R) :
    Matrix ((p ⊕ n) ⊕ q) ((p ⊕ n) ⊕ q) R :=
  fromBlocks3 0 0 0 0 0 (-A₂ᵀ) 0 (-A₂) 0

/-- Definitional unfolding of `xinMengN₃`. -/
theorem xinMengN₃_def [CommRing R] (A₂ : Matrix q n R) :
    xinMengN₃ (p := p) A₂ = fromBlocks3 0 0 0 0 0 (-A₂ᵀ) 0 (-A₂) 0 := rfl

end XinMengDefs

section XinMengProps

variable {p q n R : Type*} [Fintype p] [Fintype q] [Fintype n] [CommRing R]

/-- Equivalence between `xinMengMatrix A₁ A₂ *ᵥ vec3 δ₁ x δ₂ = xinMengRhs A₁ b₁ b₂` and the
indefinite least squares normal equations (`\label{Eq03}`) with `δ = b - A *ᵥ x`. -/
theorem xinMengMatrix_mulVec_eq_iff [DecidableEq p] [DecidableEq q]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (b₁ : p → R) (b₂ : q → R)
    (δ₁ : p → R) (x : n → R) (δ₂ : q → R) :
    xinMengMatrix A₁ A₂ *ᵥ vec3 δ₁ x δ₂ = xinMengRhs A₁ b₁ b₂ ↔
      δ₁ = b₁ - A₁ *ᵥ x ∧ δ₂ = b₂ - A₂ *ᵥ x ∧
        (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
  rw [xinMengMatrix_def, xinMengRhs_def, fromBlocks3_mulVec_vec3, vec3_ext_iff]
  simp only [one_mulVec, zero_mulVec, add_zero, zero_add]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ?_, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  · have hd₁ : δ₁ = b₁ - A₁ *ᵥ x := eq_sub_of_add_eq h₁
    have hd₂ : δ₂ = b₂ - A₂ *ᵥ x := eq_sub_of_add_eq' h₃
    refine ⟨hd₁, hd₂, ?_⟩
    rw [hd₂, mulVec_sub, mulVec_mulVec] at h₂
    rw [sub_mulVec]
    linear_combination h₂
  · refine ⟨by rw [h₁, sub_add_cancel], ?_, by rw [h₂, add_sub_cancel]⟩
    rw [h₂, mulVec_sub, mulVec_mulVec]
    rw [sub_mulVec] at h₃
    linear_combination h₃

/-- Determinant identity `(xinMengMatrix A₁ A₂).det = (A₁ᵀ * A₁ - A₂ᵀ * A₂).det`. -/
theorem det_xinMengMatrix [DecidableEq p] [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    (xinMengMatrix A₁ A₂).det = (A₁ᵀ * A₁ - A₂ᵀ * A₂).det := by
  rw [xinMengMatrix_def, fromBlocks3_def, det_fromBlocks_one₂₂]
  have hdiff : fromBlocks (1 : Matrix p p R) A₁ 0 (A₁ᵀ * A₁) - fromRows 0 A₂ᵀ * fromCols 0 A₂ =
      fromBlocks (1 : Matrix p p R) A₁ 0 (A₁ᵀ * A₁ - A₂ᵀ * A₂) := by
    rw [fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp
  rw [hdiff, det_fromBlocks_zero₂₁, det_one, one_mul]

/-- Invertibility of `xinMengMatrix A₁ A₂` is equivalent to invertibility of
`A₁ᵀ * A₁ - A₂ᵀ * A₂`. -/
theorem isUnit_xinMengMatrix_iff [DecidableEq p] [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    IsUnit (xinMengMatrix A₁ A₂) ↔ IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂) := by
  rw [isUnit_iff_isUnit_det, det_xinMengMatrix, isUnit_iff_isUnit_det]

/-- When `IsUnit (A₁ᵀ * A₁)`, `(xinMengM₁ A₁, xinMengN₁ A₁ A₂)` is a nonsingular splitting of
`xinMengMatrix A₁ A₂` (`\label{BS1}`). -/
theorem isMatrixSplitting_xinMeng₁ [DecidableEq p] [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (hP : IsUnit (A₁ᵀ * A₁)) :
    (xinMengMatrix A₁ A₂).IsMatrixSplitting (xinMengM₁ A₁) (xinMengN₁ A₁ A₂) := by
  refine isMatrixSplitting_iff.mpr
    ⟨isUnit_fromBlocks3_diagonal_iff.mpr ⟨isUnit_one, hP, isUnit_one⟩, ?_⟩
  rw [xinMengMatrix_def, xinMengM₁_def, xinMengN₁_def, fromBlocks3_sub]
  simp only [sub_zero, zero_sub, neg_neg]

/-- When `IsUnit (A₁ᵀ * A₁)`, `(xinMengM₂ A₁ A₂, xinMengN₂ A₁ A₂)` is a nonsingular splitting of
`xinMengMatrix A₁ A₂` (`\label{BS2}`). -/
theorem isMatrixSplitting_xinMeng₂ [DecidableEq p] [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (hP : IsUnit (A₁ᵀ * A₁)) :
    (xinMengMatrix A₁ A₂).IsMatrixSplitting (xinMengM₂ A₁ A₂) (xinMengN₂ A₁ A₂) := by
  refine isMatrixSplitting_iff.mpr
    ⟨isUnit_fromBlocks3_upperTriangular_iff.mpr ⟨isUnit_one, hP, isUnit_one⟩, ?_⟩
  rw [xinMengMatrix_def, xinMengM₂_def, xinMengN₂_def, fromBlocks3_sub]
  simp only [sub_zero, zero_sub, neg_neg]

/-- When `IsUnit (A₁ᵀ * A₁)`, `(xinMengM₃ A₁, xinMengN₃ A₂)` is a nonsingular splitting of
`xinMengMatrix A₁ A₂` (`\label{BS3}`). -/
theorem isMatrixSplitting_xinMeng₃ [DecidableEq p] [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (hP : IsUnit (A₁ᵀ * A₁)) :
    (xinMengMatrix A₁ A₂).IsMatrixSplitting (xinMengM₃ A₁) (xinMengN₃ (p := p) A₂) := by
  refine isMatrixSplitting_iff.mpr
    ⟨isUnit_fromBlocks3_upperTriangular_iff.mpr ⟨isUnit_one, hP, isUnit_one⟩, ?_⟩
  rw [xinMengMatrix_def, xinMengM₃_def, xinMengN₃_def, fromBlocks3_sub]
  simp only [sub_zero, zero_sub, neg_neg]

end XinMengProps

end XinMeng

/-! ### 3. Song Reformulation and the Parameterized Block Splitting (`Eq05`–`Eq08`) -/

section PBSSystemAndSplitting

section PBSDefs

variable {p q n R : Type*}

/-- Coefficient matrix `[[A₁, 0, I_p], [A₂, I_q, 0], [0, -A₂ᵀ, A₁ᵀ]]` of Song's reformulation
(`\label{Eq05}`). Note its dimensions are `(p + q + n) × (n + q + p)`. -/
def songSystemMatrix [DecidableEq p] [DecidableEq q] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    Matrix ((p ⊕ q) ⊕ n) ((n ⊕ q) ⊕ p) R :=
  fromBlocks3 A₁ 0 (1 : Matrix p p R) A₂ (1 : Matrix q q R) 0 0 (-A₂ᵀ) A₁ᵀ

/-- Definitional unfolding of `songSystemMatrix`. -/
theorem songSystemMatrix_def [DecidableEq p] [DecidableEq q] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    songSystemMatrix A₁ A₂ =
      fromBlocks3 A₁ 0 (1 : Matrix p p R) A₂ (1 : Matrix q q R) 0 0 (-A₂ᵀ) A₁ᵀ := rfl

/-- Right-hand side `(b₁; b₂; 0)` of Song's reformulation (`\label{Eq05}`). -/
def songRhs [Zero R] (b₁ : p → R) (b₂ : q → R) : (p ⊕ q) ⊕ n → R :=
  vec3 b₁ b₂ 0

/-- Definitional unfolding of `songRhs`. -/
theorem songRhs_def [Zero R] (b₁ : p → R) (b₂ : q → R) :
    songRhs b₁ b₂ = vec3 b₁ b₂ (0 : n → R) := rfl

/-- Coefficient matrix `𝒜 = [[P, 0, I_n], [A₂, I_q, 0], [0, -A₂ᵀ, I_n]]` of the premultiplied
block system (`\label{Eq06}`), where `P = A₁ᵀ * A₁`. -/
def pbsSystemMatrix [Fintype p] [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    Matrix ((n ⊕ q) ⊕ n) ((n ⊕ q) ⊕ n) R :=
  fromBlocks3 (A₁ᵀ * A₁) 0 (1 : Matrix n n R) A₂ (1 : Matrix q q R) 0
    0 (-A₂ᵀ) (1 : Matrix n n R)

/-- Definitional unfolding of `pbsSystemMatrix`. -/
theorem pbsSystemMatrix_def [Fintype p] [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    pbsSystemMatrix A₁ A₂ =
      fromBlocks3 (A₁ᵀ * A₁) 0 (1 : Matrix n n R) A₂ (1 : Matrix q q R) 0
        0 (-A₂ᵀ) (1 : Matrix n n R) := rfl

/-- Right-hand side `𝐛 = (A₁ᵀ *ᵥ b₁; b₂; 0)` of the premultiplied block system (`\label{Eq06}`). -/
def pbsRhs [Fintype p] [CommRing R] (A₁ : Matrix p n R) (b₁ : p → R) (b₂ : q → R) :
    (n ⊕ q) ⊕ n → R :=
  vec3 (A₁ᵀ *ᵥ b₁) b₂ 0

/-- Definitional unfolding of `pbsRhs`. -/
theorem pbsRhs_def [Fintype p] [CommRing R] (A₁ : Matrix p n R) (b₁ : p → R) (b₂ : q → R) :
    pbsRhs A₁ b₁ b₂ = vec3 (A₁ᵀ *ᵥ b₁) b₂ 0 := rfl

/-- Parameterized block-splitting preconditioner `ℳ_α` (`\label{Eq07}`):
`[[P, 0, 0], [α A₂, I_q, 0], [0, -A₂ᵀ, I_n]]` with `P = A₁ᵀ * A₁`. -/
def pbsM [Fintype p] [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) :
    Matrix ((n ⊕ q) ⊕ n) ((n ⊕ q) ⊕ n) R :=
  fromBlocks3 (A₁ᵀ * A₁) 0 0 (α • A₂) (1 : Matrix q q R) 0 0 (-A₂ᵀ) (1 : Matrix n n R)

/-- Definitional unfolding of `pbsM`. -/
theorem pbsM_def [Fintype p] [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) :
    pbsM A₁ A₂ α =
      fromBlocks3 (A₁ᵀ * A₁) 0 0 (α • A₂) (1 : Matrix q q R) 0
        0 (-A₂ᵀ) (1 : Matrix n n R) := rfl

/-- Parameterized block-splitting remainder `𝒩_α` (`\label{Eq07}`):
`[[0, 0, -I_n], [(α - 1) A₂, 0, 0], [0, 0, 0]]`. -/
def pbsN [DecidableEq n] [CommRing R] (A₂ : Matrix q n R) (α : R) :
    Matrix ((n ⊕ q) ⊕ n) ((n ⊕ q) ⊕ n) R :=
  fromBlocks3 0 0 (-1 : Matrix n n R) ((α - 1) • A₂) 0 0 0 0 0

/-- Definitional unfolding of `pbsN`. -/
theorem pbsN_def [DecidableEq n] [CommRing R] (A₂ : Matrix q n R) (α : R) :
    pbsN A₂ α = fromBlocks3 0 0 (-1 : Matrix n n R) ((α - 1) • A₂) 0 0 0 0 0 := rfl

/-- The PBS stationary iteration matrix `𝒢_α = ℳ_α⁻¹ 𝒩_α` (`\label{Eq08}`). -/
noncomputable def pbsIterMatrix [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) :
    Matrix ((n ⊕ q) ⊕ n) ((n ⊕ q) ⊕ n) R :=
  splittingIterMatrix (pbsM A₁ A₂ α) (pbsN A₂ α)

/-- Definitional unfolding of `pbsIterMatrix`. -/
theorem pbsIterMatrix_def [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) :
    pbsIterMatrix A₁ A₂ α = splittingIterMatrix (pbsM A₁ A₂ α) (pbsN A₂ α) := rfl

/-- One step of the PBS stationary iterative scheme (`\label{Eq08}`):
`x^(k+1) = 𝒢_α x^(k) + ℳ_α⁻¹ 𝐛`. -/
noncomputable def pbsStep [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R)
    (b₁ : p → R) (b₂ : q → R) (v : (n ⊕ q) ⊕ n → R) :
    (n ⊕ q) ⊕ n → R :=
  splittingStep (pbsM A₁ A₂ α) (pbsN A₂ α) (pbsRhs A₁ b₁ b₂) v

/-- Definitional unfolding of `pbsStep`. -/
theorem pbsStep_def [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq q] [DecidableEq n] [CommRing R]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R)
    (b₁ : p → R) (b₂ : q → R) (v : (n ⊕ q) ⊕ n → R) :
    pbsStep A₁ A₂ α b₁ b₂ v = splittingStep (pbsM A₁ A₂ α) (pbsN A₂ α) (pbsRhs A₁ b₁ b₂) v :=
  rfl

end PBSDefs

section PBSProps

variable {p q n R : Type*} [Fintype p] [Fintype q] [Fintype n] [CommRing R]

/-- Song's block system (`\label{Eq05}`) is equivalent to the normal equations (`\label{Eq03}`)
together with `δ₁ = b₁ - A₁ *ᵥ x` and `δ₂ = b₂ - A₂ *ᵥ x`. -/
theorem songSystemMatrix_mulVec_eq_iff [DecidableEq p] [DecidableEq q]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (b₁ : p → R) (b₂ : q → R)
    (x : n → R) (δ₂ : q → R) (δ₁ : p → R) :
    songSystemMatrix A₁ A₂ *ᵥ vec3 x δ₂ δ₁ = songRhs b₁ b₂ ↔
      δ₁ = b₁ - A₁ *ᵥ x ∧ δ₂ = b₂ - A₂ *ᵥ x ∧
        (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
  rw [songSystemMatrix_def, songRhs_def, fromBlocks3_mulVec_vec3, vec3_ext_iff]
  simp only [one_mulVec, zero_mulVec, add_zero, zero_add, neg_mulVec]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ?_, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  · have hd₁ : δ₁ = b₁ - A₁ *ᵥ x := eq_sub_of_add_eq' h₁
    have hd₂ : δ₂ = b₂ - A₂ *ᵥ x := eq_sub_of_add_eq' h₂
    refine ⟨hd₁, hd₂, ?_⟩
    have hmul : A₁ᵀ *ᵥ δ₁ = A₁ᵀ *ᵥ b₁ - (A₁ᵀ * A₁) *ᵥ x := by
      rw [hd₁, mulVec_sub, mulVec_mulVec]
    have hmul₂ : A₂ᵀ *ᵥ δ₂ = A₂ᵀ *ᵥ b₂ - (A₂ᵀ * A₂) *ᵥ x := by
      rw [hd₂, mulVec_sub, mulVec_mulVec]
    rw [hmul, hmul₂] at h₃
    rw [sub_mulVec]
    linear_combination -h₃
  · refine ⟨by rw [h₁, add_sub_cancel], by rw [h₂, add_sub_cancel], ?_⟩
    rw [h₁, h₂, mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec]
    rw [sub_mulVec] at h₃
    linear_combination -h₃

/-- Premultiplying Song's block matrix (`\label{Eq05}`) on the left by `diag(A₁ᵀ, I_q, I_n)`
intertwines it with the PBS system matrix (`\label{Eq06}`) and `diag(I_n, I_q, A₁ᵀ)`. -/
theorem songSystemMatrix_premul_eq [DecidableEq p] [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    fromBlocks3 A₁ᵀ (0 : Matrix n q R) 0 0 (1 : Matrix q q R) 0 0 0 (1 : Matrix n n R) *
        songSystemMatrix A₁ A₂ =
      pbsSystemMatrix A₁ A₂ *
        fromBlocks3 (1 : Matrix n n R) 0 0 0 (1 : Matrix q q R) 0 0 0 A₁ᵀ := by
  rw [songSystemMatrix_def, pbsSystemMatrix_def, fromBlocks3_mul, fromBlocks3_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- Premultiplying Song's block-system product (`\label{Eq05}`) on `vec3 x δ₂ δ₁` by
`diag(A₁ᵀ, I_q, I_n)` yields `pbsSystemMatrix A₁ A₂ *ᵥ vec3 x δ₂ (A₁ᵀ *ᵥ δ₁)` (`\label{Eq06}`). -/
theorem songSystemMatrix_premul_mulVec [DecidableEq p] [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (x : n → R) (δ₂ : q → R) (δ₁ : p → R) :
    fromBlocks3 A₁ᵀ (0 : Matrix n q R) 0 0 (1 : Matrix q q R) 0 0 0 (1 : Matrix n n R) *ᵥ
        (songSystemMatrix A₁ A₂ *ᵥ vec3 x δ₂ δ₁) =
      pbsSystemMatrix A₁ A₂ *ᵥ vec3 x δ₂ (A₁ᵀ *ᵥ δ₁) := by
  rw [mulVec_mulVec, songSystemMatrix_premul_eq, ← mulVec_mulVec, fromBlocks3_mulVec_vec3]
  simp only [one_mulVec, zero_mulVec, add_zero, zero_add]

/-- Premultiplying Song's right-hand side (`\label{Eq05}`) by `diag(A₁ᵀ, I_q, I_n)` yields
`pbsRhs A₁ b₁ b₂` (`\label{Eq06}`). -/
theorem songRhs_premul_eq [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (b₁ : p → R) (b₂ : q → R) :
    fromBlocks3 A₁ᵀ (0 : Matrix n q R) 0 0 (1 : Matrix q q R) 0 0 0 (1 : Matrix n n R) *ᵥ
        songRhs b₁ b₂ =
      pbsRhs A₁ b₁ b₂ := by
  rw [songRhs_def, pbsRhs_def, fromBlocks3_mulVec_vec3]
  simp only [one_mulVec, zero_mulVec, add_zero, zero_add]

/-- Equivalence between `pbsSystemMatrix A₁ A₂ *ᵥ vec3 x δ₂ d₁ = pbsRhs A₁ b₁ b₂` (`\label{Eq06}`)
and the normal equations (`\label{Eq03}`) with `δ₂ = b₂ - A₂ *ᵥ x` and `d₁ = A₂ᵀ *ᵥ δ₂`. -/
theorem pbsSystemMatrix_mulVec_eq_iff [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (b₁ : p → R) (b₂ : q → R)
    (x : n → R) (δ₂ : q → R) (d₁ : n → R) :
    pbsSystemMatrix A₁ A₂ *ᵥ vec3 x δ₂ d₁ = pbsRhs A₁ b₁ b₂ ↔
      δ₂ = b₂ - A₂ *ᵥ x ∧ d₁ = A₂ᵀ *ᵥ δ₂ ∧
        (A₁ᵀ * A₁ - A₂ᵀ * A₂) *ᵥ x = A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂ := by
  rw [pbsSystemMatrix_def, pbsRhs_def, fromBlocks3_mulVec_vec3, vec3_ext_iff]
  simp only [one_mulVec, zero_mulVec, add_zero, zero_add, neg_mulVec]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ?_, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  · have hd₂ : δ₂ = b₂ - A₂ *ᵥ x := eq_sub_of_add_eq' h₂
    have hd₁ : d₁ = A₂ᵀ *ᵥ δ₂ := by linear_combination h₃
    refine ⟨hd₂, hd₁, ?_⟩
    have hmul : d₁ = A₂ᵀ *ᵥ b₂ - (A₂ᵀ * A₂) *ᵥ x := by
      rw [hd₁, hd₂, mulVec_sub, mulVec_mulVec]
    rw [hmul] at h₁
    rw [sub_mulVec]
    linear_combination h₁
  · refine ⟨?_, by rw [h₁, add_sub_cancel], by rw [h₂, neg_add_cancel]⟩
    rw [h₂, h₁, mulVec_sub, mulVec_mulVec]
    rw [sub_mulVec] at h₃
    linear_combination h₃

/-- Determinant formula `(pbsSystemMatrix A₁ A₂).det = (A₁ᵀ * A₁ - A₂ᵀ * A₂).det`. -/
theorem det_pbsSystemMatrix [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    (pbsSystemMatrix A₁ A₂).det = (A₁ᵀ * A₁ - A₂ᵀ * A₂).det := by
  rw [pbsSystemMatrix_def, fromBlocks3_def, det_fromBlocks_one₂₂]
  have h1 : fromBlocks (A₁ᵀ * A₁) 0 A₂ (1 : Matrix q q R) -
      fromRows (1 : Matrix n n R) 0 * fromCols 0 (-A₂ᵀ) =
      fromBlocks (A₁ᵀ * A₁) A₂ᵀ A₂ (1 : Matrix q q R) := by
    rw [fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp
  rw [h1, det_fromBlocks_one₂₂]

/-- `pbsSystemMatrix A₁ A₂` is invertible if and only if `A₁ᵀ * A₁ - A₂ᵀ * A₂` is invertible. -/
theorem isUnit_pbsSystemMatrix_iff [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) :
    IsUnit (pbsSystemMatrix A₁ A₂) ↔ IsUnit (A₁ᵀ * A₁ - A₂ᵀ * A₂) := by
  rw [isUnit_iff_isUnit_det, det_pbsSystemMatrix, isUnit_iff_isUnit_det]

/-- If `A₁ᵀ * A₁ - A₂ᵀ * A₂` is positive definite, then `pbsSystemMatrix A₁ A₂` is invertible. -/
theorem isUnit_pbsSystemMatrix_of_posDef [DecidableEq q] [DecidableEq n]
    {A₁ : Matrix p n ℝ} {A₂ : Matrix q n ℝ} (hSPD : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    IsUnit (pbsSystemMatrix A₁ A₂) :=
  (isUnit_pbsSystemMatrix_iff A₁ A₂).mpr hSPD.isUnit

omit [Fintype q] [Fintype n] in
/-- Splitting identity `ℳ_α - 𝒩_α = 𝒜` (`\label{Eq07}`). -/
theorem pbsM_sub_pbsN [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) :
    pbsM A₁ A₂ α - pbsN A₂ α = pbsSystemMatrix A₁ A₂ := by
  rw [pbsM_def, pbsN_def, pbsSystemMatrix_def, fromBlocks3_sub]
  simp only [sub_zero, zero_sub, neg_neg, sub_smul, one_smul, sub_sub_cancel]

/-- Lower block-triangular preconditioner `ℳ_α` is invertible if and only if `P = A₁ᵀ * A₁` is
invertible. -/
theorem isUnit_pbsM_iff [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) :
    IsUnit (pbsM A₁ A₂ α) ↔ IsUnit (A₁ᵀ * A₁) := by
  rw [pbsM_def, isUnit_fromBlocks3_lowerTriangular_iff]
  simp only [isUnit_one, and_true]

/-- Over `ℝ`, if `A₁` has full column rank then `pbsM A₁ A₂ α` is invertible for every `α`. -/
theorem isUnit_pbsM_of_rank_eq_card [DecidableEq q] [DecidableEq n]
    {A₁ : Matrix p n ℝ} (A₂ : Matrix q n ℝ) (α : ℝ) (hA₁ : A₁.rank = Fintype.card n) :
    IsUnit (pbsM A₁ A₂ α) :=
  (isUnit_pbsM_iff A₁ A₂ α).mpr (posDef_transpose_mul_self_of_rank hA₁).isUnit

/-- `(pbsM A₁ A₂ α, pbsN A₂ α)` is a nonsingular matrix splitting of `pbsSystemMatrix A₁ A₂`
whenever `IsUnit (A₁ᵀ * A₁)`. -/
theorem isMatrixSplitting_pbs [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) (hP : IsUnit (A₁ᵀ * A₁)) :
    (pbsSystemMatrix A₁ A₂).IsMatrixSplitting (pbsM A₁ A₂ α) (pbsN A₂ α) :=
  isMatrixSplitting_iff.mpr ⟨(isUnit_pbsM_iff A₁ A₂ α).mpr hP, (pbsM_sub_pbsN A₁ A₂ α).symm⟩

/-- Explicit three-step forward substitution for solving `ℳ_α *ᵥ (z₁; z₂; z₃) = (w₁; w₂; w₃)`. -/
theorem pbsM_mulVec_vec3_eq_iff [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R)
    (z₁ w₁ : n → R) (z₂ w₂ : q → R) (z₃ w₃ : n → R) :
    pbsM A₁ A₂ α *ᵥ vec3 z₁ z₂ z₃ = vec3 w₁ w₂ w₃ ↔
      (A₁ᵀ * A₁) *ᵥ z₁ = w₁ ∧ z₂ = w₂ - α • (A₂ *ᵥ z₁) ∧ z₃ = w₃ + A₂ᵀ *ᵥ z₂ := by
  rw [pbsM_def, fromBlocks3_mulVec_vec3, vec3_ext_iff]
  simp only [zero_mulVec, add_zero, zero_add, one_mulVec, smul_mulVec, neg_mulVec]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, eq_sub_of_add_eq' h₂, ?_⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, by rw [h₂, add_sub_cancel], by rw [h₃]; abel⟩⟩
  linear_combination h₃

/-- Explicit application of `(pbsM A₁ A₂ α)⁻¹` to a partitioned vector `vec3 w₁ w₂ w₃` when
`IsUnit (A₁ᵀ * A₁)`. -/
theorem pbsM_inv_mulVec [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) (hP : IsUnit (A₁ᵀ * A₁))
    (w₁ : n → R) (w₂ : q → R) (w₃ : n → R) :
    (pbsM A₁ A₂ α)⁻¹ *ᵥ vec3 w₁ w₂ w₃ =
      let z₁ := (A₁ᵀ * A₁)⁻¹ *ᵥ w₁
      let z₂ := w₂ - α • (A₂ *ᵥ z₁)
      vec3 z₁ z₂ (w₃ + A₂ᵀ *ᵥ z₂) := by
  dsimp only
  set z₁ : n → R := (A₁ᵀ * A₁)⁻¹ *ᵥ w₁
  set z₂ : q → R := w₂ - α • (A₂ *ᵥ z₁)
  set z₃ : n → R := w₃ + A₂ᵀ *ᵥ z₂
  have hM : IsUnit (pbsM A₁ A₂ α) := (isUnit_pbsM_iff A₁ A₂ α).mpr hP
  have hPdet : IsUnit (A₁ᵀ * A₁).det := (A₁ᵀ * A₁).isUnit_iff_isUnit_det.mp hP
  have hMdet : IsUnit (pbsM A₁ A₂ α).det := (pbsM A₁ A₂ α).isUnit_iff_isUnit_det.mp hM
  have hPz₁ : (A₁ᵀ * A₁) *ᵥ z₁ = w₁ := by
    dsimp [z₁]
    rw [mulVec_mulVec, mul_nonsing_inv _ hPdet, one_mulVec]
  have hMz : pbsM A₁ A₂ α *ᵥ vec3 z₁ z₂ z₃ = vec3 w₁ w₂ w₃ :=
    (pbsM_mulVec_vec3_eq_iff A₁ A₂ α z₁ w₁ z₂ w₂ z₃ w₃).mpr ⟨hPz₁, rfl, rfl⟩
  calc
    (pbsM A₁ A₂ α)⁻¹ *ᵥ vec3 w₁ w₂ w₃
        = (pbsM A₁ A₂ α)⁻¹ *ᵥ (pbsM A₁ A₂ α *ᵥ vec3 z₁ z₂ z₃) := by rw [hMz]
    _ = vec3 z₁ z₂ z₃ := by rw [mulVec_mulVec, nonsing_inv_mul _ hMdet, one_mulVec]

/-- **Three-step point recurrence (`\label{Eq08}` / `\label{PointPro}`, Eq. (15))**:
for `v = vec3 x δ₂ d₁`, one step of `pbsStep A₁ A₂ α b₁ b₂ v` yields `vec3 x' δ₂' d₁'` where
`x' = (A₁ᵀ * A₁)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - d₁)` (equivalently `-(A₁ᵀ * A₁)⁻¹ *ᵥ (d₁ - A₁ᵀ *ᵥ b₁)`),
`δ₂' = (-α) • (A₂ *ᵥ x') + (α - 1) • (A₂ *ᵥ x) + b₂`, and `d₁' = A₂ᵀ *ᵥ δ₂'`. -/
theorem pbsStep_eq_threeStep [DecidableEq q] [DecidableEq n]
    (A₁ : Matrix p n R) (A₂ : Matrix q n R) (α : R) (hP : IsUnit (A₁ᵀ * A₁))
    (b₁ : p → R) (b₂ : q → R) (x : n → R) (δ₂ : q → R) (d₁ : n → R) :
    let x' := (A₁ᵀ * A₁)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - d₁)
    let δ₂' := (-α) • (A₂ *ᵥ x') + (α - 1) • (A₂ *ᵥ x) + b₂
    pbsStep A₁ A₂ α b₁ b₂ (vec3 x δ₂ d₁) = vec3 x' δ₂' (A₂ᵀ *ᵥ δ₂') := by
  dsimp only
  rw [pbsStep_def, splittingStep_def, pbsN_def, pbsRhs_def, fromBlocks3_mulVec_vec3]
  simp only [zero_mulVec, neg_mulVec, one_mulVec, smul_mulVec, add_zero, vec3_add_vec3, zero_add]
  rw [pbsM_inv_mulVec A₁ A₂ α hP]
  dsimp only
  rw [zero_add, vec3_ext_iff]
  have h1 : -d₁ + A₁ᵀ *ᵥ b₁ = A₁ᵀ *ᵥ b₁ - d₁ := by rw [neg_add_eq_sub]
  have h2 : (α - 1) • (A₂ *ᵥ x) + b₂ - α • (A₂ *ᵥ ((A₁ᵀ * A₁)⁻¹ *ᵥ (-d₁ + A₁ᵀ *ᵥ b₁))) =
      (-α) • (A₂ *ᵥ ((A₁ᵀ * A₁)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - d₁))) + (α - 1) • (A₂ *ᵥ x) + b₂ := by
    rw [h1, neg_smul, sub_eq_add_neg]
    abel
  refine ⟨congr_arg ((A₁ᵀ * A₁)⁻¹ *ᵥ ·) h1, h2, congr_arg (A₂ᵀ *ᵥ ·) h2⟩

end PBSProps

end PBSSystemAndSplitting

end Papers.arxiv_2507_16938
