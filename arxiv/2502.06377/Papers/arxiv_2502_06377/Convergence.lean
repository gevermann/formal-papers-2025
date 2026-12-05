module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann Paterson, Jennifer Pestana, Victorita
   Dolean, "An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric Positive Definite
   Matrices with Applications to Covariance Matrices", arXiv:2502.06377,
   https://arxiv.org/abs/2502.06377, DOI: https://doi.org/10.1137/25m1732076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2502_06377.Algorithm

import PaperLib.NumericalAnalysis.LinearAlgebra.SchurMultigrid
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Convergence Analysis of the Two-Block Non-Overlapping IBMI Algorithm (`arXiv:2502.06377`, §3)

This module formalizes Section 3 (`\label{sec:conv}`, lines 515--668) of Ann Paterson, Jennifer
Pestana, and Victorita Dolean, *An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric
Positive Definite Matrices with Applications to Covariance Matrices* (`arXiv:2502.06377`),
together with Algorithm 2.1 finite termination and block-diagonal one-step exactness (Section 5.8).
Counterexamples for the two intermediate proof-step slips in Theorem 3.2 (lines 640 and 652) are
formalized in `Papers.arxiv_2502_06377.ConvergenceCounterexamples`.

## Main declarations

- **Cross-block extractor and iteration matrices**: `subCross`, `twoBlockIterMatrix`,
  `twoBlockHornJohnsonMatrix`, `transpose_twoBlockIterMatrix`,
  `twoBlockIterMatrix_eq_zero_of_subCross_eq_zero`.
- **Two-block recurrences and Lemma 3.1** (`\label{equ:lemma}`, `\eqref{lemma3.3}`):
  `twoBlock_subIn₁_succ`, `twoBlock_subIn₂_succ`, `twoBlock_exact_subIn₁`,
  `twoBlock_exact_subIn₂`, `twoBlock_subIn₂_error_succ`, `twoBlock_subIn₂_error_eq`.
- **Spectral radius and Schur stability** (Horn--Johnson Theorem 7.7.7 and similarity, lines
  645--652): `posDef_steinLinearMap_twoBlockIterMatrix`, `isSchurStable_twoBlockIterMatrix`,
  `isSchurStable_twoBlockHornJohnsonMatrix`, `spectralRadius_twoBlockHornJohnsonMatrix_lt_one`,
  `spectralRadius_twoBlockIterMatrix_lt_one`, `tendsto_l2_opNorm_twoBlockIterMatrix_pow`.
- **Theorem 3.2** (`\label{lemma}`, `\eqref{eq:bound}`, lines 623--653):
  `twoBlock_subIn₂_error_l2_opNorm_le_pow_sq`, `twoBlock_subIn₂_error_l2_opNorm_le`,
  `tendsto_twoBlock_subIn₂_error_l2_opNorm`, `tendsto_twoBlock_subIn₂`,
  `tendsto_twoBlock_subIn₂_of_posDef`.
- **Corollary 3.4, Algorithm 2.1 termination, and sharpness** (lines 659--667, 1236):
  `tendsto_twoBlock_ibmiState_zero`, `tendsto_twoBlock_ibmiState_one`,
  `tendsto_twoBlock_ibmiState_one_of_posDef`, `tendsto_twoBlock_ibmiSeq`,
  `tendsto_twoBlock_ibmiBlockError`, `exists_twoBlock_ibmiBlockError_le`,
  `twoBlock_ibmiState_one_one_eq_inv_of_subCross_eq_zero`.

## Source correspondence

Corresponds to `Revised_IBMI_Paper.tex` (`arXiv:2502.06377`):
- Section 3, Lemma 3.1 (`\label{equ:lemma}`, `\eqref{lemma3.3}`, lines 541--597):
  `twoBlock_subIn₁_succ`, `twoBlock_subIn₂_succ`, `twoBlock_exact_subIn₂`,
  `twoBlock_subIn₂_error_succ`, `twoBlock_subIn₂_error_eq`.
- Section 3, Theorem 3.2 (`\label{lemma}`, `\eqref{eq:bound}`, lines 623--653):
  `twoBlock_subIn₂_error_l2_opNorm_le_pow_sq`, `twoBlock_subIn₂_error_l2_opNorm_le`,
  `spectralRadius_twoBlockHornJohnsonMatrix_lt_one`, `spectralRadius_twoBlockIterMatrix_lt_one`,
  `tendsto_l2_opNorm_twoBlockIterMatrix_pow`, `tendsto_twoBlock_subIn₂`,
  `tendsto_twoBlock_subIn₂_of_posDef`.
- Section 3, Corollary 3.4 (lines 659--667) and Section 2.4 Algorithm 2.1:
  `tendsto_twoBlock_ibmiState_one`, `tendsto_twoBlock_ibmiState_one_of_posDef`,
  `tendsto_twoBlock_ibmiBlockError`, `exists_twoBlock_ibmiBlockError_le`.
- Section 5.8 (line 1236, vanishing off-diagonal blocks):
  `twoBlock_ibmiState_one_one_eq_inv_of_subCross_eq_zero`.

## Formalization Notes

Both parts of the statement of Theorem 3.2 (`\eqref{eq:bound}` and convergence for every SPD
initial guess) hold as stated. Two intermediate steps in its printed proof require repair (with
compiling SPD counterexamples in `ConvergenceCounterexamples.lean`):
- Line 640 writes `=` rather than `≤` in
  `‖M ^ r * (S₀ - H_{I₂}) * (Mᵀ) ^ r‖₂ ≤ ‖M ^ r‖₂ ^ 2 * ‖S₀ - H_{I₂}‖₂`.
- Line 652 deduces `‖M‖₂ ^ (2 * r) → 0` from `ρ(M) < 1`, whereas `‖M‖₂` can exceed `1` for SPD `A`;
  convergence follows instead from `‖M ^ r‖₂ ^ 2 → 0` via `M.IsSchurStable` and
  `twoBlock_subIn₂_error_l2_opNorm_le_pow_sq`.
-/

public section

namespace Papers.arxiv_2502_06377

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

/-! ### 1. Cross-block extractor and two-block iteration matrices -/

section IterationMatrices

variable {ι : Type*}

/-- Cross-block submatrix `A_{I, J}` with rows indexed by `I` and columns indexed by `J`. -/
def subCross {R : Type*} (A : Matrix ι ι R) (I J : Finset ι) : Matrix (SubIn I) (SubIn J) R :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional formula for `subCross`. -/
theorem subCross_def {R : Type*} (A : Matrix ι ι R) (I J : Finset ι) :
    subCross A I J = A.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =] theorem subCross_apply {R : Type*} (A : Matrix ι ι R) (I J : Finset ι)
    (i : SubIn I) (j : SubIn J) : subCross A I J i j = A i.1 j.1 := by rfl

@[simp, grind =] theorem transpose_subCross {R : Type*} (A : Matrix ι ι R) (I J : Finset ι) :
    (subCross A I J)ᵀ = subCross Aᵀ J I := by rfl

@[simp, grind =] theorem conjTranspose_subCross {R : Type*} [Star R] (A : Matrix ι ι R)
    (I J : Finset ι) : (subCross A I J)ᴴ = subCross Aᴴ J I := by rfl

variable [DecidableEq ι]

/-- Two-block IBMI iteration matrix `M = A_{I₂}⁻¹ * A_{I₂, I₁} * A_{I₁}⁻¹ * A_{I₁, I₂}`
governing the `I₂`-block error recurrence. -/
noncomputable def twoBlockIterMatrix (A : Matrix ι ι ℝ) (I₁ I₂ : Finset ι) :
    Matrix (SubIn I₂) (SubIn I₂) ℝ :=
  (subIn A I₂)⁻¹ * subCross A I₂ I₁ * (subIn A I₁)⁻¹ * subCross A I₁ I₂

/-- Definitional formula for `twoBlockIterMatrix`. -/
theorem twoBlockIterMatrix_def (A : Matrix ι ι ℝ) (I₁ I₂ : Finset ι) :
    twoBlockIterMatrix A I₁ I₂ =
      (subIn A I₂)⁻¹ * subCross A I₂ I₁ * (subIn A I₁)⁻¹ * subCross A I₁ I₂ := by rfl

/-- Horn--Johnson Theorem 7.7.7 product matrix
`N = A_{I₁, I₂} * A_{I₂}⁻¹ * A_{I₂, I₁} * A_{I₁}⁻¹`. -/
noncomputable def twoBlockHornJohnsonMatrix (A : Matrix ι ι ℝ) (I₁ I₂ : Finset ι) :
    Matrix (SubIn I₁) (SubIn I₁) ℝ :=
  subCross A I₁ I₂ * (subIn A I₂)⁻¹ * subCross A I₂ I₁ * (subIn A I₁)⁻¹

/-- Definitional formula for `twoBlockHornJohnsonMatrix`. -/
theorem twoBlockHornJohnsonMatrix_def (A : Matrix ι ι ℝ) (I₁ I₂ : Finset ι) :
    twoBlockHornJohnsonMatrix A I₁ I₂ =
      subCross A I₁ I₂ * (subIn A I₂)⁻¹ * subCross A I₂ I₁ * (subIn A I₁)⁻¹ := by rfl

/-- For symmetric `A`, `(twoBlockIterMatrix A I₁ I₂)ᵀ` equals
`A_{I₂, I₁} * A_{I₁}⁻¹ * A_{I₁, I₂} * A_{I₂}⁻¹` (i.e., `twoBlockHornJohnsonMatrix A I₂ I₁`). -/
theorem transpose_twoBlockIterMatrix {A : Matrix ι ι ℝ} (hA : A.IsSymm) (I₁ I₂ : Finset ι) :
    (twoBlockIterMatrix A I₁ I₂)ᵀ = twoBlockHornJohnsonMatrix A I₂ I₁ := by
  rw [twoBlockIterMatrix_def, twoBlockHornJohnsonMatrix_def]
  have h1 : ((subIn A I₁)⁻¹)ᵀ = (subIn A I₁)⁻¹ := by
    rw [transpose_nonsing_inv, (isSymm_subIn hA I₁).eq]
  have h2 : ((subIn A I₂)⁻¹)ᵀ = (subIn A I₂)⁻¹ := by
    rw [transpose_nonsing_inv, (isSymm_subIn hA I₂).eq]
  simp only [transpose_mul, transpose_subCross, hA.eq, h1, h2, Matrix.mul_assoc]

/-- For symmetric `A`, `twoBlockHornJohnsonMatrix A I₁ I₂ = (twoBlockIterMatrix A I₂ I₁)ᵀ`. -/
theorem twoBlockHornJohnsonMatrix_eq_transpose {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (I₁ I₂ : Finset ι) :
    twoBlockHornJohnsonMatrix A I₁ I₂ = (twoBlockIterMatrix A I₂ I₁)ᵀ :=
  (transpose_twoBlockIterMatrix hA I₂ I₁).symm

/-- If the off-diagonal block `subCross A I₁ I₂` vanishes, then `twoBlockIterMatrix A I₁ I₂ = 0`. -/
theorem twoBlockIterMatrix_eq_zero_of_subCross_eq_zero {A : Matrix ι ι ℝ} {I₁ I₂ : Finset ι}
    (h0 : subCross A I₁ I₂ = 0) :
    twoBlockIterMatrix A I₁ I₂ = 0 := by
  rw [twoBlockIterMatrix_def, h0, Matrix.mul_zero]

end IterationMatrices

/-! ### 2. Two-block recurrences and Lemma 3.1 -/

section Lemma31

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma subInOut_mul_subOut_mul_subOutIn {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂)
    (A X : Matrix ι ι ℝ) :
    subInOut A I₁ * subOut X I₁ * subOutIn A I₁ =
      subCross A I₁ I₂ * subIn X I₂ * subCross A I₂ I₁ := by
  let e : SubOut I₁ ≃ SubIn I₂ := subOutEquivIn₁ hpart
  ext i j
  simp only [Matrix.mul_apply, subInOut_apply, subOut_apply, subOutIn_apply, subCross_apply,
    subIn_apply]
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  have hsum :
      ∑ l : SubOut I₁, A i.1 l.1 * X l.1 k.1 = ∑ l : SubIn I₂, A i.1 l.1 * X l.1 (e k).1 :=
    Fintype.sum_equiv e _ _ fun l ↦ by simp [e]
  rw [hsum]
  simp [e]

/-- Step 1 update formula for the `I₁` principal block:
`H̃_{I₁}^{(r + 1, 1)} =`
`A_{I₁}⁻¹ + A_{I₁}⁻¹ * A_{I₁, I₂} * H̃_{I₂}^{(r, 2)} * A_{I₂, I₁} * A_{I₁}⁻¹`. -/
theorem twoBlock_subIn₁_succ (A : Matrix ι ι ℝ) {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) (r : ℕ) :
    subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 0) I₁ =
      (subIn A I₁)⁻¹ +
        (subIn A I₁)⁻¹ * subCross A I₁ I₂ *
          subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂ *
          subCross A I₂ I₁ * (subIn A I₁)⁻¹ := by
  have hstep :
      ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 0 =
        ibmiStep A I₁ (subOut (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₁) :=
    ibmiState_succ_zero_fin_succ A (twoBlockFamily I₁ I₂) S₀ r
  rw [hstep, subIn_ibmiStep]
  have hmid := subInOut_mul_subOut_mul_subOutIn hpart A
    (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1)
  calc
    (subIn A I₁)⁻¹ +
        (subIn A I₁)⁻¹ * subInOut A I₁ *
          subOut (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₁ *
          subOutIn A I₁ * (subIn A I₁)⁻¹
      = (subIn A I₁)⁻¹ +
          (subIn A I₁)⁻¹ *
            (subInOut A I₁ * subOut (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₁ *
              subOutIn A I₁) *
            (subIn A I₁)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (subIn A I₁)⁻¹ +
          (subIn A I₁)⁻¹ * subCross A I₁ I₂ *
            subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂ *
            subCross A I₂ I₁ * (subIn A I₁)⁻¹ := by rw [hmid]; simp only [Matrix.mul_assoc]

/-- Step 2 update formula for the `I₂` principal block, obtained by substituting the `I₁` update
into the second half-step. -/
theorem twoBlock_subIn₂_succ (A : Matrix ι ι ℝ) {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) (r : ℕ) :
    subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 1) I₂ =
      (subIn A I₂)⁻¹ +
        (subIn A I₂)⁻¹ * subCross A I₂ I₁ *
          ((subIn A I₁)⁻¹ +
            (subIn A I₁)⁻¹ * subCross A I₁ I₂ *
              subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂ *
              subCross A I₂ I₁ * (subIn A I₁)⁻¹) *
          subCross A I₁ I₂ * (subIn A I₂)⁻¹ := by
  have hstep :
      ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 1 =
        ibmiStep A I₂ (subOut (ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 0) I₂) :=
    ibmiState_succ_succ A (twoBlockFamily I₁ I₂) S₀ r 0
  rw [hstep, subIn_ibmiStep]
  have hmid := subInOut_mul_subOut_mul_subOutIn hpart.symm A
    (ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 0)
  calc
    (subIn A I₂)⁻¹ +
        (subIn A I₂)⁻¹ * subInOut A I₂ *
          subOut (ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 0) I₂ *
          subOutIn A I₂ * (subIn A I₂)⁻¹
      = (subIn A I₂)⁻¹ +
          (subIn A I₂)⁻¹ *
            (subInOut A I₂ * subOut (ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 0) I₂ *
              subOutIn A I₂) *
            (subIn A I₂)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (subIn A I₂)⁻¹ +
          (subIn A I₂)⁻¹ * subCross A I₂ I₁ *
            subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 0) I₁ *
            subCross A I₁ I₂ * (subIn A I₂)⁻¹ := by rw [hmid]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [twoBlock_subIn₁_succ A hpart S₀ r]

/-- Exact fixed-point equation for `(A⁻¹)_{I₁}` in terms of `(A⁻¹)_{I₂}`. -/
theorem twoBlock_exact_subIn₁ {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂) :
    subIn A⁻¹ I₁ =
      (subIn A I₁)⁻¹ +
        (subIn A I₁)⁻¹ * subCross A I₁ I₂ * subIn A⁻¹ I₂ * subCross A I₂ I₁ * (subIn A I₁)⁻¹ := by
  have hmid := subInOut_mul_subOut_mul_subOutIn hpart A A⁻¹
  calc
    subIn A⁻¹ I₁
      = (subIn A I₁)⁻¹ +
          (subIn A I₁)⁻¹ * (subInOut A I₁ * subOut A⁻¹ I₁ * subOutIn A I₁) * (subIn A I₁)⁻¹ := by
            rw [subIn_inv hA I₁]; simp only [Matrix.mul_assoc]
    _ = (subIn A I₁)⁻¹ +
          (subIn A I₁)⁻¹ * subCross A I₁ I₂ * subIn A⁻¹ I₂ * subCross A I₂ I₁ * (subIn A I₁)⁻¹ := by
            rw [hmid]; simp only [Matrix.mul_assoc]

/-- Exact fixed-point recurrence satisfied by `(A⁻¹)_{I₂}` under the two-block update map. -/
theorem twoBlock_exact_subIn₂ {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂) :
    subIn A⁻¹ I₂ =
      (subIn A I₂)⁻¹ +
        (subIn A I₂)⁻¹ * subCross A I₂ I₁ *
          ((subIn A I₁)⁻¹ +
            (subIn A I₁)⁻¹ * subCross A I₁ I₂ * subIn A⁻¹ I₂ * subCross A I₂ I₁ * (subIn A I₁)⁻¹) *
          subCross A I₁ I₂ * (subIn A I₂)⁻¹ := by
  conv_lhs => rw [twoBlock_exact_subIn₁ hA hpart.symm, twoBlock_exact_subIn₁ hA hpart]

/-- One-step error recurrence for the `I₂` block:
`H̃_{I₂}^{(r + 1, 2)} - H_{I₂} = M * (H̃_{I₂}^{(r, 2)} - H_{I₂}) * Mᵀ`. -/
theorem twoBlock_subIn₂_error_succ {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) (r : ℕ) :
    subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 1) I₂ - subIn A⁻¹ I₂ =
      twoBlockIterMatrix A I₁ I₂ *
        (subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂ - subIn A⁻¹ I₂) *
        (twoBlockIterMatrix A I₁ I₂)ᵀ := by
  conv_lhs => rw [twoBlock_subIn₂_succ A hpart S₀ r, twoBlock_exact_subIn₂ hA hpart]
  rw [transpose_twoBlockIterMatrix hA.isHermitian.isSymm I₁ I₂,
    twoBlockIterMatrix_def, twoBlockHornJohnsonMatrix_def]
  rw [add_sub_add_left_eq_sub, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.mul_sub,
    add_sub_add_left_eq_sub, ← Matrix.sub_mul, ← Matrix.sub_mul, ← Matrix.mul_sub]
  simp only [Matrix.mul_assoc]

/-- **Two-block error propagation identity**: for any symmetric positive definite matrix `A`, any
two-block non-overlapping partition `(I₁, I₂)`, any initial guess `S₀`, and any iteration `r`,
the `I₂`-block error satisfies
`H̃_{I₂}^{(r, 2)} - H_{I₂} = M ^ r * (H̃_{I₂}^{(0, 2)} - H_{I₂}) * (Mᵀ) ^ r`, where
`M = A_{I₂}⁻¹ * A_{I₂, I₁} * A_{I₁}⁻¹ * A_{I₁, I₂}` and
`Mᵀ = A_{I₂, I₁} * A_{I₁}⁻¹ * A_{I₁, I₂} * A_{I₂}⁻¹`. -/
theorem twoBlock_subIn₂_error_eq {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) (r : ℕ) :
    subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂ - subIn A⁻¹ I₂ =
      (twoBlockIterMatrix A I₁ I₂) ^ r *
        (subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ 0 1) I₂ - subIn A⁻¹ I₂) *
        ((twoBlockIterMatrix A I₁ I₂)ᵀ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [twoBlock_subIn₂_error_succ hA hpart S₀ r, ih, pow_succ' (twoBlockIterMatrix A I₁ I₂),
      pow_succ ((twoBlockIterMatrix A I₁ I₂)ᵀ)]
    simp only [Matrix.mul_assoc]

/-- Explicit form of the two-block error propagation identity written directly in terms of
`subIn A`, `subCross A`, and `S₀`. -/
theorem twoBlock_subIn₂_error_eq_explicit {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) (r : ℕ) :
    subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂ - subIn A⁻¹ I₂ =
      ((subIn A I₂)⁻¹ * subCross A I₂ I₁ * (subIn A I₁)⁻¹ * subCross A I₁ I₂) ^ r *
        (S₀.reindex (subOutEquivIn₁ hpart) (subOutEquivIn₁ hpart) - subIn A⁻¹ I₂) *
        (subCross A I₂ I₁ * (subIn A I₁)⁻¹ * subCross A I₁ I₂ * (subIn A I₂)⁻¹) ^ r := by
  have hinit :
      subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ 0 1) I₂ =
        S₀.reindex (subOutEquivIn₁ hpart) (subOutEquivIn₁ hpart) := by
    rw [subIn_eq_reindex_subOut₁ hpart]
    exact congrArg (fun M ↦ M.reindex (subOutEquivIn₁ hpart) (subOutEquivIn₁ hpart))
      (subOut_ibmiState_zero A (twoBlockFamily I₁ I₂) S₀ 1)
  rw [twoBlock_subIn₂_error_eq hA hpart S₀ r, hinit,
    transpose_twoBlockIterMatrix hA.isHermitian.isSymm I₁ I₂, twoBlockIterMatrix_def,
    twoBlockHornJohnsonMatrix_def]

end Lemma31

/-! ### 3. Spectral radius and Schur stability (Horn--Johnson Theorem 7.7.7) -/

section SpectralStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma posSemidef_fromBlocks_repeat {m : Type*} [Finite m] {B : Matrix m m ℝ}
    (hB : B.PosSemidef) :
    (fromBlocks B B B B).PosSemidef := by
  have hm : Fintype m := Fintype.ofFinite m
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [IsHermitian, fromBlocks_conjTranspose, hB.isHermitian.eq]
  · have hquad :
        star x ⬝ᵥ (fromBlocks B B B B *ᵥ x) =
          star (x ∘ Sum.inl + x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inl + x ∘ Sum.inr)) := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, star_trivial, Pi.add_apply, Function.comp_apply,
        Finset.mul_sum, mul_add, add_mul]
      simp only [Finset.sum_add_distrib]
      ring
    rw [hquad]
    exact hB.dotProduct_mulVec_nonneg _

private lemma schurOut_reindex_eq_sub_cross {A : Matrix ι ι ℝ} {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂) :
    (schurOut A I₁).reindex (subOutEquivIn₁ hpart) (subOutEquivIn₁ hpart) =
      subIn A I₂ - subCross A I₂ I₁ * (subIn A I₁)⁻¹ * subCross A I₁ I₂ := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, schurOut_def, Matrix.sub_apply,
    Matrix.sub_apply]
  congr 1
  · simp [subOut_apply, subIn_apply]
  · simp only [Matrix.mul_apply, subOutIn_apply, subInOut_apply, subCross_apply,
      subOutEquivIn₁_symm_val]

/-- **Discrete Lyapunov certificate for `twoBlockIterMatrix`**: for any SPD `A` and two-block
partition `(I₁, I₂)`, `steinLinearMap (twoBlockIterMatrix A I₁ I₂) (subIn A I₂)` is positive
definite. -/
theorem posDef_steinLinearMap_twoBlockIterMatrix {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂) :
    (steinLinearMap (twoBlockIterMatrix A I₁ I₂) (subIn A I₂)).PosDef := by
  set P : Matrix (SubIn I₂) (SubIn I₂) ℝ := subIn A I₂
  set B : Matrix (SubIn I₂) (SubIn I₂) ℝ :=
    subCross A I₂ I₁ * (subIn A I₁)⁻¹ * subCross A I₁ I₂
  set S : Matrix (SubIn I₂) (SubIn I₂) ℝ := P - B
  have hP : P.PosDef := posDef_subIn hA I₂
  have hA_symm : A.IsSymm := hA.isHermitian.isSymm
  have hB_psd : B.PosSemidef := by
    have h1 : B = subCross A I₂ I₁ * (subIn A I₁)⁻¹ * (subCross A I₂ I₁)ᴴ := by
      simp only [B, conjTranspose_subCross, hA.isHermitian.eq]
    rw [h1]
    exact (posDef_subIn hA I₁).inv.posSemidef.mul_mul_conjTranspose_same _
  have hS_pd : S.PosDef := by
    have hS_eq : S = (schurOut A I₁).reindex (subOutEquivIn₁ hpart) (subOutEquivIn₁ hpart) :=
      (schurOut_reindex_eq_sub_cross hpart).symm
    rw [hS_eq, Matrix.reindex_apply]
    exact (posDef_schurOut hA I₁).submatrix (subOutEquivIn₁ hpart).symm.injective
  have hBlk : (fromBlocks P B B P).PosDef := by
    have hsum : fromBlocks P B B P = fromBlocks S 0 0 S + fromBlocks B B B B := by
      rw [fromBlocks_add]
      congr 1 <;> simp [S]
    rw [hsum]
    exact (posDef_fromBlocks_diag hS_pd hS_pd).add_posSemidef (posSemidef_fromBlocks_repeat hB_psd)
  have hSchur22 : (P - B * P⁻¹ * B).PosDef := by
    simpa only [genSchurComplement₂₂_def] using hBlk.schurComplement₂₂_posDef
  have hP_det : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
  have hstein : steinLinearMap (twoBlockIterMatrix A I₁ I₂) P = P - B * P⁻¹ * B := by
    rw [steinLinearMap_apply, transpose_twoBlockIterMatrix hA_symm I₁ I₂,
      twoBlockIterMatrix_def, twoBlockHornJohnsonMatrix_def]
    calc
      P - (subCross A I₂ I₁ * (subIn A I₁)⁻¹ * subCross A I₁ I₂ * P⁻¹) * P *
            (P⁻¹ * subCross A I₂ I₁ * (subIn A I₁)⁻¹ * subCross A I₁ I₂)
        = P - B * (P⁻¹ * P) * P⁻¹ * B := by simp only [B, Matrix.mul_assoc]
      _ = P - B * P⁻¹ * B := by rw [nonsing_inv_mul P hP_det, Matrix.mul_one]
  rwa [hstein]

/-- **Schur stability of the two-block iteration matrix**: for any SPD `A` and two-block
partition `(I₁, I₂)`, `(twoBlockIterMatrix A I₁ I₂) ^ r → 0` as `r → ∞`. -/
theorem isSchurStable_twoBlockIterMatrix {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂) :
    (twoBlockIterMatrix A I₁ I₂).IsSchurStable :=
  isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨subIn A I₂, steinLinearMap (twoBlockIterMatrix A I₁ I₂) (subIn A I₂),
      posDef_subIn hA I₂, posDef_steinLinearMap_twoBlockIterMatrix hA hpart, rfl⟩

/-- **Schur stability of the Horn--Johnson product matrix**:
`(twoBlockHornJohnsonMatrix A I₁ I₂) ^ r → 0` as `r → ∞`. -/
theorem isSchurStable_twoBlockHornJohnsonMatrix {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂) :
    (twoBlockHornJohnsonMatrix A I₁ I₂).IsSchurStable := by
  rw [twoBlockHornJohnsonMatrix_eq_transpose hA.isHermitian.isSymm I₁ I₂]
  exact (isSchurStable_twoBlockIterMatrix hA hpart.symm).transpose

private lemma spectralRadius_lt_one_of_isSchurStable {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSchurStable) :
    spectralRadius ℂ (M.map Complex.ofRealHom) < 1 := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · rw [spectrum.SpectralRadius.of_subsingleton]
    exact zero_lt_one
  · exact isSchurStable_iff_spectralRadius_lt_one.mp hM

/-- **Horn--Johnson Theorem 7.7.7**: for any SPD matrix `A` and two-block non-overlapping
partition `(I₁, I₂)`, `ρ(A_{I₁, I₂} * A_{I₂}⁻¹ * A_{I₂, I₁} * A_{I₁}⁻¹) < 1`. -/
theorem spectralRadius_twoBlockHornJohnsonMatrix_lt_one {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂) :
    spectralRadius ℂ ((twoBlockHornJohnsonMatrix A I₁ I₂).map Complex.ofRealHom) < 1 :=
  spectralRadius_lt_one_of_isSchurStable (isSchurStable_twoBlockHornJohnsonMatrix hA hpart)

/-- **Spectral radius bound for the two-block iteration matrix**:
`ρ(A_{I₂}⁻¹ * A_{I₂, I₁} * A_{I₁}⁻¹ * A_{I₁, I₂}) < 1`. -/
theorem spectralRadius_twoBlockIterMatrix_lt_one {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂) :
    spectralRadius ℂ ((twoBlockIterMatrix A I₁ I₂).map Complex.ofRealHom) < 1 :=
  spectralRadius_lt_one_of_isSchurStable (isSchurStable_twoBlockIterMatrix hA hpart)

/-- Convergence of iteration-matrix power norms:
`‖(twoBlockIterMatrix A I₁ I₂) ^ r‖ → 0` in the Euclidean operator norm as `r → ∞`. -/
theorem tendsto_l2_opNorm_twoBlockIterMatrix_pow {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂) :
    Tendsto (fun r : ℕ ↦ ‖(twoBlockIterMatrix A I₁ I₂) ^ r‖) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp
    (isSchurStable_iff.mp (isSchurStable_twoBlockIterMatrix hA hpart))

end SpectralStability

/-! ### 4. Theorem 3.2: Error bound and convergence of the `I₂` block -/

section Theorem32

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma l2_opNorm_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (r : ℕ) : ‖M ^ r‖ ≤ ‖M‖ ^ r := by
  induction r with
  | zero => simpa using (l2_opNorm_one_le (n := n) (𝕜 := ℝ))
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))

/-- **Sharp intermediate Euclidean operator-norm bound**:
`‖H̃_{I₂}^{(r, 2)} - H_{I₂}‖₂ ≤ ‖M ^ r‖₂ ^ 2 * ‖H̃_{I₂}^{(0, 2)} - H_{I₂}‖₂`. -/
theorem twoBlock_subIn₂_error_l2_opNorm_le_pow_sq {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) (r : ℕ) :
    ‖subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂ - subIn A⁻¹ I₂‖ ≤
      ‖(twoBlockIterMatrix A I₁ I₂) ^ r‖ ^ 2 *
        ‖subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ 0 1) I₂ - subIn A⁻¹ I₂‖ := by
  set M := twoBlockIterMatrix A I₁ I₂
  set E₀ := subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ 0 1) I₂ - subIn A⁻¹ I₂
  rw [twoBlock_subIn₂_error_eq hA hpart S₀ r]
  have htr : ‖(Mᵀ) ^ r‖ = ‖M ^ r‖ := by
    rw [← transpose_pow, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  calc
    ‖M ^ r * E₀ * (Mᵀ) ^ r‖
      ≤ ‖M ^ r * E₀‖ * ‖(Mᵀ) ^ r‖ := l2_opNorm_mul _ _
    _ ≤ (‖M ^ r‖ * ‖E₀‖) * ‖(Mᵀ) ^ r‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖M ^ r‖ ^ 2 * ‖E₀‖ := by rw [htr]; ring

/-- **Two-block Euclidean operator-norm error bound**:
`‖H̃_{I₂}^{(r, 2)} - H_{I₂}‖₂ ≤ ‖M‖₂ ^ (2 * r) * ‖H̃_{I₂}^{(0, 2)} - H_{I₂}‖₂`. -/
theorem twoBlock_subIn₂_error_l2_opNorm_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) (r : ℕ) :
    ‖subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂ - subIn A⁻¹ I₂‖ ≤
      ‖twoBlockIterMatrix A I₁ I₂‖ ^ (2 * r) *
        ‖subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ 0 1) I₂ - subIn A⁻¹ I₂‖ := by
  have hpow : ‖(twoBlockIterMatrix A I₁ I₂) ^ r‖ ^ 2 ≤ ‖twoBlockIterMatrix A I₁ I₂‖ ^ (2 * r) := by
    calc
      ‖(twoBlockIterMatrix A I₁ I₂) ^ r‖ ^ 2
        ≤ (‖twoBlockIterMatrix A I₁ I₂‖ ^ r) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_pow_le _ r) 2
      _ = ‖twoBlockIterMatrix A I₁ I₂‖ ^ (2 * r) := by rw [← pow_mul, mul_comm]
  exact (twoBlock_subIn₂_error_l2_opNorm_le_pow_sq hA hpart S₀ r).trans
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))

/-- Convergence of the `I₂`-block error norm to `0` for arbitrary initial guess `S₀`. -/
theorem tendsto_twoBlock_subIn₂_error_l2_opNorm {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) :
    Tendsto
      (fun r : ℕ ↦ ‖subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂ - subIn A⁻¹ I₂‖)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun r ↦ twoBlock_subIn₂_error_l2_opNorm_le_pow_sq hA hpart S₀ r) ?_
  have hsq : Tendsto (fun r : ℕ ↦ ‖(twoBlockIterMatrix A I₁ I₂) ^ r‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_l2_opNorm_twoBlockIterMatrix_pow hA hpart).pow 2
  simpa only [zero_mul] using
    hsq.mul_const ‖subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ 0 1) I₂ - subIn A⁻¹ I₂‖

/-- **Convergence of the `I₂` principal block** for any initial guess `S₀`:
`H̃_{I₂}^{(r, 2)} → H_{I₂}` as `r → ∞`. -/
theorem tendsto_twoBlock_subIn₂ {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) :
    Tendsto (fun r : ℕ ↦ subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂)
      atTop (𝓝 (subIn A⁻¹ I₂)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_twoBlock_subIn₂_error_l2_opNorm hA hpart S₀)

/-- **SPD convergence of the `I₂` principal block**: for any SPD initial guess `S₀`, every iterate
`H̃_{I₂}^{(r, 2)}` is SPD and converges to `H_{I₂}`. -/
theorem tendsto_twoBlock_subIn₂_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂)
    {S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ}
    (hS₀ : S₀.PosDef) :
    (∀ r : ℕ, (subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂).PosDef) ∧
      Tendsto (fun r : ℕ ↦ subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₂)
        atTop (𝓝 (subIn A⁻¹ I₂)) :=
  ⟨fun r ↦ posDef_subIn (posDef_ibmiState hA (twoBlockFamily I₁ I₂) hS₀ r 1) I₂,
    tendsto_twoBlock_subIn₂ hA hpart S₀⟩

end Theorem32

/-! ### 5. Corollary 3.4, Algorithm 2.1 termination, and block-diagonal exactness -/

section Corollary34

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Convergence of the full-matrix half-step iterates `H̃^{(r, 1)} → A⁻¹` as `r → ∞`. -/
theorem tendsto_twoBlock_ibmiState_zero {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) :
    Tendsto (fun r : ℕ ↦ ibmiState A (twoBlockFamily I₁ I₂) S₀ r 0) atTop (𝓝 A⁻¹) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hsubOut :
      Tendsto (fun r : ℕ ↦ subOut (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) I₁)
        atTop (𝓝 (subOut A⁻¹ I₁)) := by
    have hre : Continuous (fun X : Matrix (SubIn I₂) (SubIn I₂) ℝ ↦
        X.reindex (subOutEquivIn₁ hpart).symm (subOutEquivIn₁ hpart).symm) := by
      simpa only [Matrix.reindex_apply, Equiv.symm_symm, id_eq] using
        (continuous_id : Continuous (fun X : Matrix (SubIn I₂) (SubIn I₂) ℝ ↦ X)).matrix_submatrix
          (subOutEquivIn₁ hpart) (subOutEquivIn₁ hpart)
    have hcomp := (hre.tendsto (subIn A⁻¹ I₂)).comp (tendsto_twoBlock_subIn₂ hA hpart S₀)
    have hlim :
        (subIn A⁻¹ I₂).reindex (subOutEquivIn₁ hpart).symm (subOutEquivIn₁ hpart).symm =
          subOut A⁻¹ I₁ := (subOut_eq_reindex_subIn₁ hpart A⁻¹).symm
    rw [hlim] at hcomp
    exact hcomp.congr fun r ↦ (subOut_eq_reindex_subIn₁ hpart _).symm
  have hstep := ((continuous_ibmiStep A I₁).tendsto (subOut A⁻¹ I₁)).comp hsubOut
  rw [ibmiStep_subOut_inv hA I₁] at hstep
  exact hstep.congr fun r ↦ (ibmiState_succ_zero_fin_succ A (twoBlockFamily I₁ I₂) S₀ r).symm

/-- **Full-matrix convergence of two-block IBMI** for any initial guess `S₀`: for any SPD matrix
`A`, two-block non-overlapping partition `(I₁, I₂)`, and initial guess `S₀`, the full-matrix IBMI
iterates `H̃^{(r, 2)}` converge to `A⁻¹` as `r → ∞`. -/
theorem tendsto_twoBlock_ibmiState_one {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) :
    Tendsto (fun r : ℕ ↦ ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) atTop (𝓝 A⁻¹) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h0 : Tendsto (fun r : ℕ ↦ ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 0) atTop (𝓝 A⁻¹) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_twoBlock_ibmiState_zero hA hpart S₀)
  have hsubOut :
      Tendsto (fun r : ℕ ↦ subOut (ibmiState A (twoBlockFamily I₁ I₂) S₀ (r + 1) 0) I₂)
        atTop (𝓝 (subOut A⁻¹ I₂)) :=
    ((continuous_subOut I₂).tendsto A⁻¹).comp h0
  have hstep := ((continuous_ibmiStep A I₂).tendsto (subOut A⁻¹ I₂)).comp hsubOut
  rw [ibmiStep_subOut_inv hA I₂] at hstep
  exact hstep.congr fun r ↦ (ibmiState_succ_succ A (twoBlockFamily I₁ I₂) S₀ r 0).symm

/-- **Full-matrix SPD convergence of two-block IBMI**: for any SPD initial guess `S₀`, every
iterate `H̃^{(r, 2)}` is SPD and converges to `A⁻¹`. -/
theorem tendsto_twoBlock_ibmiState_one_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂)
    {S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ}
    (hS₀ : S₀.PosDef) :
    (∀ r : ℕ, (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1).PosDef) ∧
      Tendsto (fun r : ℕ ↦ ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) atTop (𝓝 A⁻¹) :=
  ⟨fun r ↦ posDef_ibmiState hA (twoBlockFamily I₁ I₂) hS₀ r 1,
    tendsto_twoBlock_ibmiState_one hA hpart S₀⟩

/-- Convergence of the flat step-by-step two-block IBMI sequence `ibmiSeq` to `A⁻¹`. -/
theorem tendsto_twoBlock_ibmiSeq {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) :
    Tendsto (ibmiSeq A (twoBlockFamily I₁ I₂) S₀) atTop (𝓝 A⁻¹) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_twoBlock_ibmiState_zero hA hpart S₀) ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_twoBlock_ibmiState_one hA hpart S₀) ε hε
  refine ⟨2 * max N₀ N₁ + 1, fun n hn ↦ ?_⟩
  rcases n with _ | m
  · omega
  · have hq : max N₀ N₁ ≤ m / 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · have hm : m = m / 2 * 2 + 0 := by omega
      have hstate :
          ibmiSeq A (twoBlockFamily I₁ I₂) S₀ (m + 1) =
            ibmiState A (twoBlockFamily I₁ I₂) S₀ (m / 2 + 1) 0 := by
        rw [ibmiState_succ_eq_ibmiSeq, Fin.val_zero, ← hm]
      rw [hstate]
      exact hN₀ (m / 2 + 1) (by omega)
    · have hm : m = m / 2 * 2 + 1 := by omega
      have hstate :
          ibmiSeq A (twoBlockFamily I₁ I₂) S₀ (m + 1) =
            ibmiState A (twoBlockFamily I₁ I₂) S₀ (m / 2 + 1) 1 := by
        rw [ibmiState_succ_eq_ibmiSeq, Fin.val_one, ← hm]
      rw [hstate]
      exact hN₁ (m / 2 + 1) (by omega)

/-- The block residual stopping error `ibmiBlockError (H̃^{(r, 2)}) A J` converges to `0` for every
index set `J` (in particular `J = I₂`). -/
theorem tendsto_twoBlock_ibmiBlockError {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ)
    (J : Finset ι) :
    Tendsto (fun r : ℕ ↦ ibmiBlockError (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) A J)
      atTop (𝓝 0) := by
  have hcomp := ((continuous_ibmiBlockError A J).tendsto A⁻¹).comp
    (tendsto_twoBlock_ibmiState_one hA hpart S₀)
  rwa [ibmiBlockError_inv_eq_zero hA J] at hcomp

/-- **Finite termination of two-block IBMI**: for every positive tolerance `tol > 0`, there exists
an iteration `r ≥ 1` with `ibmiBlockError (H̃^{(r, 2)}) A I₂ ≤ tol`. -/
theorem exists_twoBlock_ibmiBlockError_le {A : Matrix ι ι ℝ} (hA : A.PosDef) {I₁ I₂ : Finset ι}
    (hpart : IsPartitionTwo I₁ I₂)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ)
    {tol : ℝ} (htol : 0 < tol) :
    ∃ r : ℕ, 1 ≤ r ∧ ibmiBlockError (ibmiState A (twoBlockFamily I₁ I₂) S₀ r 1) A I₂ ≤ tol := by
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (tendsto_twoBlock_ibmiBlockError hA hpart S₀ I₂) tol htol
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have hdist := hN (max N 1) (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ibmiBlockError_nonneg _ _ _)] at hdist
  exact hdist.le

/-- **Block-diagonal one-step exactness**: when the off-diagonal block `subCross A I₁ I₂` vanishes,
the two-block IBMI algorithm recovers the exact inverse `A⁻¹` after a single complete iteration
(`r = 1`), regardless of the initial guess `S₀`. -/
theorem twoBlock_ibmiState_one_one_eq_inv_of_subCross_eq_zero {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {I₁ I₂ : Finset ι} (hpart : IsPartitionTwo I₁ I₂) (h0 : subCross A I₁ I₂ = 0)
    (S₀ : Matrix (SubOut (twoBlockFamily I₁ I₂ 0)) (SubOut (twoBlockFamily I₁ I₂ 0)) ℝ) :
    ibmiState A (twoBlockFamily I₁ I₂) S₀ 1 1 = A⁻¹ := by
  have h0' : subCross A I₂ I₁ = 0 := by
    rw [← hA.isHermitian.isSymm.eq, ← transpose_subCross, h0, transpose_zero]
  have h10 : subIn (ibmiState A (twoBlockFamily I₁ I₂) S₀ 1 0) I₁ = subIn A⁻¹ I₁ := by
    rw [twoBlock_subIn₁_succ A hpart S₀ 0, twoBlock_exact_subIn₁ hA hpart, h0, h0']
    simp
  have hsubOut : subOut (ibmiState A (twoBlockFamily I₁ I₂) S₀ 1 0) I₂ = subOut A⁻¹ I₂ := by
    rw [subOut_eq_reindex_subIn hpart, h10, ← subOut_eq_reindex_subIn hpart]
  have hstep :
      ibmiState A (twoBlockFamily I₁ I₂) S₀ 1 1 =
        ibmiStep A I₂ (subOut (ibmiState A (twoBlockFamily I₁ I₂) S₀ 1 0) I₂) :=
    ibmiState_succ_succ A (twoBlockFamily I₁ I₂) S₀ 0 0
  rw [hstep, hsubOut, ibmiStep_subOut_inv hA I₂]

end Corollary34

end Papers.arxiv_2502_06377
