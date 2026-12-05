module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann Paterson, Jennifer Pestana, Victorita
   Dolean, "An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric Positive Definite
   Matrices with Applications to Covariance Matrices", arXiv:2502.06377v2,
   https://arxiv.org/abs/2502.06377, DOI: https://doi.org/10.1137/25m1732076. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2502_06377.BlockInversion

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The Multi-Block and Two-Block IBMI Algorithm and Stopping Criterion (`arXiv:2502.06377`)

Formalization of Sections 2.2--2.4 and the non-covering remark in Section 5.7 of Paterson,
Pestana, and Dolean (*An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric Positive
Definite Matrices with Applications to Covariance Matrices*, `arXiv:2502.06377`):
1. **Block product and stopping error** (Section 2.4, lines 444--473):
   `partMatrix_mul_ibmiStep_mul_A`, sign-separation witness
   `exists_ibmiStep_mul_A_toBlocks₂₂_ne_neg`, `ibmiBlockError`, vanishing at `A⁻¹`, explicit
   formula at `ibmiStep A I S`, continuity, and Lipschitz bound in `‖S - subOut A⁻¹ I‖`.
2. **Multi-block IBMI algorithm** (Section 2.3 and Algorithm 2.1): `ibmiSeq`,
   `ibmiState`, `ibmiState_one_zero`, `ibmiState_succ_zero`, `ibmiState_succ_succ`,
   `isSymm_ibmiState`, `posDef_ibmiState`, and `subOut_ibmiState_posDef`.
3. **Two-block non-overlapping specialization** (Section 2.2, Eqs. (2.4)--(2.7)):
   `IsPartitionTwo`, `twoBlockFamily`, `subOutEquivIn₁`, `subOutEquivIn₂`, exact two-block update
   equations, and the separation witness `exists_twoBlock_ibmiState_ne_prev_first`.
4. **Non-covering failure** (Section 5.7, line 1212): `ibmiState_apply_of_notMem_iUnion` and the
   concrete `Fin 2` SPD failure witness `exists_ibmiState_nonCovering_failure_fin_two`.

## Main declarations

- Block product and stopping error: `partMatrix_mul_ibmiStep_mul_A`,
  `exists_ibmiStep_mul_A_toBlocks₂₂_ne_neg`, `ibmiBlockError`, `ibmiBlockError_nonneg`,
  `ibmiBlockError_inv_eq_zero`, `ibmiBlockError_ibmiStep`, `ibmiBlockError_ibmiStep_le`,
  `continuous_ibmiBlockError`.
- Multi-block IBMI algorithm: `ibmiSeq`, `ibmiState`, `ibmiState_one_zero`,
  `ibmiState_succ_zero`, `ibmiState_succ_zero_fin_succ`, `ibmiState_succ_succ`,
  `ibmiState_succ_of_ne_zero`, `isSymm_ibmiSeq`, `isSymm_ibmiState`, `posDef_ibmiSeq`,
  `posDef_ibmiState`, `subOut_ibmiState_posDef`.
- Two-block partition and updates: `twoBlockFamily`, `IsPartitionTwo`, `subOutEquivIn₁`,
  `subOutEquivIn₂`, `twoBlock_ibmiState_one_one`, `twoBlock_subIn_ibmiState_one_one`,
  `twoBlock_ibmiState_succ_zero`, `twoBlock_subIn_ibmiState_succ_zero`,
  `twoBlock_ibmiState_succ_one`, `twoBlock_subIn_ibmiState_succ_one`,
  `exists_twoBlock_ibmiState_ne_prev_first`.
- Non-covering failure: `ibmiSeq_apply_of_notMem_iUnion`, `ibmiState_apply_of_notMem_iUnion`,
  `ibmiState_diag_of_notMem_iUnion`, `exists_ibmiState_nonCovering_failure_fin_two`.

## Source correspondence

- `Revised_IBMI_Paper.tex` (`arXiv:2502.06377v2`):
  - Section 2.2, Eqs. (2.4)--(2.7) (lines 250--361): `IsPartitionTwo`, `subOutEquivIn₁`,
    `subOutEquivIn₂`, `ibmiState_one_zero`, `twoBlock_ibmiState_one_one`,
    `twoBlock_ibmiState_succ_zero`, `twoBlock_ibmiState_succ_one`.
  - Section 2.3 and Section 2.4, Eq. (2.11) and Algorithm 2.1 (lines 365--511):
    `partMatrix_mul_ibmiStep_mul_A`, `ibmiBlockError`, `ibmiBlockError_inv_eq_zero`,
    `ibmiBlockError_ibmiStep`, `ibmiBlockError_ibmiStep_le`, `ibmiState`, `posDef_ibmiState`.
  - Section 5.7 (line 1212): `ibmiState_apply_of_notMem_iUnion`,
    `exists_ibmiState_nonCovering_failure_fin_two`.

## Formalization notes

- Section 2.4 (lines 459 and 469): in the displayed product `\tilde{\mathcal{H}}\mathcal{A}`, the
  `(1,1)` block of `\tilde{\mathcal{H}}` prints `\tilde{\mathcal{H}}_{\mathcal{I}}` for
  `\tilde{\mathcal{H}}_{\mathcal{I}^c}`, and the `(2,2)` block writes
  `-\tilde{\mathcal{H}}_{\mathcal{I}^c}\mathcal{H}_{\mathcal{I}^c}^{-1}` instead of
  `+\tilde{\mathcal{H}}_{\mathcal{I}^c}\mathcal{H}_{\mathcal{I}^c}^{-1}`
  (`partMatrix_mul_ibmiStep_mul_A`; separated in `exists_ibmiStep_mul_A_toBlocks₂₂_ne_neg`).
- Section 2.2 (Eq. (2.6), lines 336--343): the `(2,2)` block retained at step `(r, 1)`
  is written `\tilde{\mathcal{H}}_{\mathcal{I}_1^c}^{(r-1, 1)}` instead of
  `\tilde{\mathcal{H}}_{\mathcal{I}_1^c}^{(r-1, 2)}` (cf. line 329 and Algorithm 2.1, line 490);
  formalized in `twoBlock_ibmiState_succ_zero` and separated in
  `exists_twoBlock_ibmiState_ne_prev_first`.
-/

public section

namespace Papers.arxiv_2502_06377

open Matrix

/-! ### 1. Block product `H̃ * A` and stopping error -/

section StoppingError

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Block product identity for `ibmiStep A I S * A`**: when `subIn A I` is a unit, the
`(1,1)` block is `1`, the `(2,1)` block is `0`, the `(1,2)` block is
`(subIn A I)⁻¹ * subInOut A I * (1 - S * schurOut A I)`, and the `(2,2)` block is
`+S * schurOut A I`. -/
theorem partMatrix_mul_ibmiStep_mul_A {A : Matrix ι ι ℝ} {I : Finset ι}
    (hI : IsUnit (subIn A I)) (S : Matrix (SubOut I) (SubOut I) ℝ) :
    partMatrix I * (ibmiStep A I S * A) * (partMatrix I)ᵀ =
      fromBlocks 1 ((subIn A I)⁻¹ * subInOut A I * (1 - S * schurOut A I))
        0 (S * schurOut A I) := by
  have hdet : IsUnit (subIn A I).det := (subIn A I).isUnit_iff_isUnit_det.mp hI
  have hinv_mul : (subIn A I)⁻¹ * subIn A I = 1 := nonsing_inv_mul (subIn A I) hdet
  rw [partMatrix_mul_mul_transpose_mul, partMatrix_mul_ibmiStep, partMatrix_mul_mul_transpose,
    ibmiBlock_def, fromBlocks_multiply]
  congr 1
  · calc
      ((subIn A I)⁻¹ + (subIn A I)⁻¹ * subInOut A I * S * subOutIn A I * (subIn A I)⁻¹) *
            subIn A I +
          -(subIn A I)⁻¹ * subInOut A I * S * subOutIn A I
        = (subIn A I)⁻¹ * subIn A I +
            (subIn A I)⁻¹ * subInOut A I * S * subOutIn A I * ((subIn A I)⁻¹ * subIn A I) -
            (subIn A I)⁻¹ * subInOut A I * S * subOutIn A I := by
              simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
      _ = 1 := by rw [hinv_mul, Matrix.mul_one, add_sub_cancel_right]
  · rw [schurOut_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      Matrix.add_mul]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · calc
      -S * subOutIn A I * (subIn A I)⁻¹ * subIn A I + S * subOutIn A I
        = -(S * subOutIn A I * ((subIn A I)⁻¹ * subIn A I)) + S * subOutIn A I := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hinv_mul, Matrix.mul_one, neg_add_cancel]
  · calc
      -S * subOutIn A I * (subIn A I)⁻¹ * subInOut A I + S * subOut A I
        = S * (subOut A I - subOutIn A I * (subIn A I)⁻¹ * subInOut A I) := by
            simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_assoc, neg_add_eq_sub]
      _ = S * schurOut A I := by rw [← schurOut_def]

/-- **Sign-separation witness for the `(2,2)` residual block**: on `Fin 2` with `A = 1`,
`I = {0}`, and `S = subOut A⁻¹ I = 1`, both `A` and `S` are positive definite, the `(2,2)` block
of `partMatrix I * (ibmiStep A I S * A) * (partMatrix I)ᵀ` equals `+(S * schurOut A I) = 1`, and
it differs from `-(S * schurOut A I) = -1`. -/
theorem exists_ibmiStep_mul_A_toBlocks₂₂_ne_neg :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let I : Finset (Fin 2) := {0}
    let S : Matrix (SubOut I) (SubOut I) ℝ := subOut A⁻¹ I
    A.PosDef ∧ S.PosDef ∧
      (partMatrix I * (ibmiStep A I S * A) * (partMatrix I)ᵀ).toBlocks₂₂ = S * schurOut A I ∧
      (partMatrix I * (ibmiStep A I S * A) * (partMatrix I)ᵀ).toBlocks₂₂ = 1 ∧
      (partMatrix I * (ibmiStep A I S * A) * (partMatrix I)ᵀ).toBlocks₂₂ ≠ -(S * schurOut A I) := by
  intro A I S
  have hA : A.PosDef := PosDef.one
  have hS : S.PosDef := posDef_subOut hA.inv I
  have hprod := partMatrix_mul_ibmiStep_mul_A (posDef_subIn hA I).isUnit S
  have hblk : (partMatrix I * (ibmiStep A I S * A) * (partMatrix I)ᵀ).toBlocks₂₂ =
      S * schurOut A I := by
    rw [hprod, toBlocks_fromBlocks₂₂]
  have hschur_det : IsUnit (schurOut A I).det :=
    (schurOut A I).isUnit_iff_isUnit_det.mp (posDef_schurOut hA I).isUnit
  have hS_mul : S * schurOut A I = 1 := by
    change subOut A⁻¹ I * schurOut A I = 1
    rw [subOut_inv hA I, nonsing_inv_mul (schurOut A I) hschur_det]
  have hne : (1 : Matrix (SubOut I) (SubOut I) ℝ) ≠ -1 := by
    intro heq
    have h1 : (1 : Fin 2) ∉ I := by simp [I]
    have hent := congrFun (congrFun heq ⟨1, h1⟩) ⟨1, h1⟩
    simp only [Matrix.one_apply_eq, Matrix.neg_apply] at hent
    linarith
  exact ⟨hA, hS, hblk, hblk.trans hS_mul, by rw [hblk, hS_mul]; exact hne⟩

section L2Error
open scoped Matrix.Norms.L2Operator

/-- Stopping error `‖subIn H I * subInOut A I + subInOut H I * subOut A I‖` in the `ℓ²` operator
norm, measuring the `(1,2)` block of `H * A`. -/
noncomputable def ibmiBlockError (H A : Matrix ι ι ℝ) (I : Finset ι) : ℝ :=
  ‖subIn H I * subInOut A I + subInOut H I * subOut A I‖

/-- Definitional formula for `ibmiBlockError`. -/
theorem ibmiBlockError_def (H A : Matrix ι ι ℝ) (I : Finset ι) :
    ibmiBlockError H A I = ‖subIn H I * subInOut A I + subInOut H I * subOut A I‖ := by rfl

/-- The stopping error is nonnegative. -/
theorem ibmiBlockError_nonneg (H A : Matrix ι ι ℝ) (I : Finset ι) : 0 ≤ ibmiBlockError H A I :=
  norm_nonneg _

/-- `ibmiBlockError H A I` equals the `ℓ²` operator norm of the `(1,2)` block of
`partMatrix I * (H * A) * (partMatrix I)ᵀ`. -/
theorem ibmiBlockError_eq_norm_toBlocks₁₂ (H A : Matrix ι ι ℝ) (I : Finset ι) :
    ibmiBlockError H A I = ‖(partMatrix I * (H * A) * (partMatrix I)ᵀ).toBlocks₁₂‖ := by
  rw [partMatrix_mul_mul_transpose_mul, partMatrix_mul_mul_transpose,
    partMatrix_mul_mul_transpose, fromBlocks_multiply, toBlocks_fromBlocks₁₂, ibmiBlockError_def]

/-- When `IsUnit A`, the exact inverse `A⁻¹` has zero `ibmiBlockError`. -/
theorem ibmiBlockError_inv_eq_zero_of_isUnit {A : Matrix ι ι ℝ} (hA : IsUnit A) (I : Finset ι) :
    ibmiBlockError A⁻¹ A I = 0 := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  rw [ibmiBlockError_eq_norm_toBlocks₁₂, nonsing_inv_mul A hdet, Matrix.mul_one,
    partMatrix_mul_transpose, ← fromBlocks_one, toBlocks_fromBlocks₁₂, norm_zero]

/-- When `A.PosDef`, the exact inverse `A⁻¹` has zero `ibmiBlockError`. -/
theorem ibmiBlockError_inv_eq_zero {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Finset ι) :
    ibmiBlockError A⁻¹ A I = 0 := ibmiBlockError_inv_eq_zero_of_isUnit hA.isUnit I

/-- Explicit formula for `ibmiBlockError (ibmiStep A I S) A I` when `subIn A I` is a unit. -/
theorem ibmiBlockError_ibmiStep {A : Matrix ι ι ℝ} {I : Finset ι}
    (hI : IsUnit (subIn A I)) (S : Matrix (SubOut I) (SubOut I) ℝ) :
    ibmiBlockError (ibmiStep A I S) A I =
      ‖(subIn A I)⁻¹ * subInOut A I * (1 - S * schurOut A I)‖ := by
  rw [ibmiBlockError_eq_norm_toBlocks₁₂, partMatrix_mul_ibmiStep_mul_A hI S, toBlocks_fromBlocks₁₂]

/-- Lipschitz bound on `ibmiBlockError (ibmiStep A I S) A I` in terms of `‖S - subOut A⁻¹ I‖`
when `A.PosDef`. -/
theorem ibmiBlockError_ibmiStep_le {A : Matrix ι ι ℝ} (hA : A.PosDef) (I : Finset ι)
    (S : Matrix (SubOut I) (SubOut I) ℝ) :
    ibmiBlockError (ibmiStep A I S) A I ≤
      ‖(subIn A I)⁻¹ * subInOut A I‖ * ‖schurOut A I‖ * ‖S - subOut A⁻¹ I‖ := by
  have hSchur_det : IsUnit (schurOut A I).det :=
    (schurOut A I).isUnit_iff_isUnit_det.mp (posDef_schurOut hA I).isUnit
  have h1 : (1 : Matrix (SubOut I) (SubOut I) ℝ) - S * schurOut A I =
      -(S - subOut A⁻¹ I) * schurOut A I := by
    rw [subOut_inv hA I, Matrix.neg_mul, Matrix.sub_mul, nonsing_inv_mul (schurOut A I) hSchur_det]
    abel
  rw [ibmiBlockError_ibmiStep (posDef_subIn hA I).isUnit S, h1, Matrix.neg_mul, Matrix.mul_neg,
    norm_neg, ← Matrix.mul_assoc]
  calc
    ‖(subIn A I)⁻¹ * subInOut A I * (S - subOut A⁻¹ I) * schurOut A I‖
      ≤ ‖(subIn A I)⁻¹ * subInOut A I * (S - subOut A⁻¹ I)‖ * ‖schurOut A I‖ := l2_opNorm_mul _ _
    _ ≤ (‖(subIn A I)⁻¹ * subInOut A I‖ * ‖S - subOut A⁻¹ I‖) * ‖schurOut A I‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖(subIn A I)⁻¹ * subInOut A I‖ * ‖schurOut A I‖ * ‖S - subOut A⁻¹ I‖ := by ring

/-- The stopping error `H ↦ ibmiBlockError H A I` is continuous. -/
theorem continuous_ibmiBlockError (A : Matrix ι ι ℝ) (I : Finset ι) :
    Continuous (fun H ↦ ibmiBlockError H A I) := by
  simp_rw [ibmiBlockError_def]
  exact Continuous.norm <| Continuous.add
    ((continuous_subIn I).matrix_mul continuous_const)
    ((continuous_subInOut I).matrix_mul continuous_const)

end L2Error
end StoppingError

/-! ### 2. Multi-block IBMI algorithm -/

section IBMIAlgorithm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Flat step-by-step state sequence of the multi-block IBMI algorithm, cycling modulo `K`. -/
noncomputable def ibmiSeq {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ) (blocks : Fin K → Finset ι)
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => (partMatrix (blocks 0))ᵀ * fromBlocks 1 0 0 S₀ * partMatrix (blocks 0)
  | n + 1 =>
    let k : Fin K := ⟨n % K, Nat.mod_lt n (NeZero.pos K)⟩
    ibmiStep A (blocks k) (subOut (ibmiSeq A blocks S₀ n) (blocks k))

/-- Initial term `ibmiSeq A blocks S₀ 0`. -/
theorem ibmiSeq_zero {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ) (blocks : Fin K → Finset ι)
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) :
    ibmiSeq A blocks S₀ 0 =
      (partMatrix (blocks 0))ᵀ * fromBlocks 1 0 0 S₀ * partMatrix (blocks 0) := by rfl

/-- Recurrence relation for `ibmiSeq A blocks S₀ (n + 1)`. -/
theorem ibmiSeq_succ {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ) (blocks : Fin K → Finset ι)
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) (n : ℕ) :
    ibmiSeq A blocks S₀ (n + 1) =
      let k : Fin K := ⟨n % K, Nat.mod_lt n (NeZero.pos K)⟩
      ibmiStep A (blocks k) (subOut (ibmiSeq A blocks S₀ n) (blocks k)) := by rfl

/-- State sequence `H̃^{(r, k)}` of the multi-block IBMI algorithm for `K` index sets `blocks`
and initial Schur-complement approximation `S₀` for `(blocks 0)ᶜ`.
Round `r = 0` holds the initial block matrix whose `(blocks 0)ᶜ` block equals `S₀`; each round
`r + 1` cycles through `k = 0, 1, ..., K - 1` using the latest approximation. -/
noncomputable def ibmiState {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ) (blocks : Fin K → Finset ι)
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) : ℕ → Fin K → Matrix ι ι ℝ
  | 0, _ => ibmiSeq A blocks S₀ 0
  | r + 1, k => ibmiSeq A blocks S₀ (r * K + k.val + 1)

/-- Initial state `ibmiState A blocks S₀ 0 k`. -/
theorem ibmiState_zero {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ) (blocks : Fin K → Finset ι)
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) (k : Fin K) :
    ibmiState A blocks S₀ 0 k =
      (partMatrix (blocks 0))ᵀ * fromBlocks 1 0 0 S₀ * partMatrix (blocks 0) := by rfl

/-- Definitional relation expressing `ibmiState A blocks S₀ (r + 1) k` via `ibmiSeq`. -/
theorem ibmiState_succ_eq_ibmiSeq {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ) (blocks : Fin K → Finset ι)
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) (r : ℕ) (k : Fin K) :
    ibmiState A blocks S₀ (r + 1) k = ibmiSeq A blocks S₀ (r * K + k.val + 1) := by rfl

/-- At `r = 0`, the `(blocks 0)ᶜ` block of `ibmiState A blocks S₀ 0 k` equals `S₀`. -/
@[simp, grind =] theorem subOut_ibmiState_zero {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ)
    (blocks : Fin K → Finset ι) (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ)
    (k : Fin K) : subOut (ibmiState A blocks S₀ 0 k) (blocks 0) = S₀ := by
  rw [ibmiState_zero, subOut_transpose_partMatrix_mul_fromBlocks_mul]

/-- First update (`r = 1, k = 0`): `ibmiState A blocks S₀ 1 0 = ibmiStep A (blocks 0) S₀`. -/
theorem ibmiState_one_zero {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ) (blocks : Fin K → Finset ι)
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) :
    ibmiState A blocks S₀ 1 0 = ibmiStep A (blocks 0) S₀ := by
  change ibmiSeq A blocks S₀ (0 * K + (0 : Fin K).val + 1) = _
  rw [Fin.val_zero, zero_mul, zero_add, zero_add, ibmiSeq_succ]
  have hk0 : (⟨0 % K, Nat.mod_lt 0 (NeZero.pos K)⟩ : Fin K) = 0 := Fin.ext (Nat.zero_mod K)
  dsimp only; rw [hk0]
  change ibmiStep A (blocks 0) (subOut (ibmiState A blocks S₀ 0 0) (blocks 0)) = _
  rw [subOut_ibmiState_zero]

/-- Start of round `r + 1` (`k = 0`): reads the `(blocks 0)ᶜ` block from the end of round `r`. -/
theorem ibmiState_succ_zero {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ) (blocks : Fin K → Finset ι)
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) (r : ℕ) :
    ibmiState A blocks S₀ (r + 1) 0 =
      ibmiStep A (blocks 0)
        (subOut (ibmiState A blocks S₀ r ⟨K - 1, Nat.sub_lt (NeZero.pos K) zero_lt_one⟩)
          (blocks 0)) := by
  change ibmiSeq A blocks S₀ (r * K + (0 : Fin K).val + 1) = _
  rw [Fin.val_zero, add_zero, ibmiSeq_succ]
  have hk0 : (⟨(r * K) % K, Nat.mod_lt (r * K) (NeZero.pos K)⟩ : Fin K) = 0 :=
    Fin.ext (Nat.mul_mod_left r K)
  dsimp only; rw [hk0]
  cases r with
  | zero => rw [zero_mul]; rfl
  | succ r =>
    have hpos : 0 < K := NeZero.pos K
    have hid : (r + 1) * K = r * K + (K - 1) + 1 := by rw [Nat.succ_mul]; omega
    rw [hid]; rfl

/-- Start of round `r + 1` in `Fin (K + 1)` notation using `Fin.last K`. -/
theorem ibmiState_succ_zero_fin_succ {K : ℕ} (A : Matrix ι ι ℝ)
    (blocks : Fin (K + 1) → Finset ι)
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) (r : ℕ) :
    ibmiState A blocks S₀ (r + 1) 0 =
      ibmiStep A (blocks 0) (subOut (ibmiState A blocks S₀ r (Fin.last K)) (blocks 0)) :=
  ibmiState_succ_zero A blocks S₀ r

/-- Subsequent step within round `r + 1` (`k.succ`): reads from `k.castSucc`. -/
theorem ibmiState_succ_succ {K : ℕ} (A : Matrix ι ι ℝ) (blocks : Fin (K + 1) → Finset ι)
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) (r : ℕ) (k : Fin K) :
    ibmiState A blocks S₀ (r + 1) k.succ =
      ibmiStep A (blocks k.succ)
        (subOut (ibmiState A blocks S₀ (r + 1) k.castSucc) (blocks k.succ)) := by
  change ibmiSeq A blocks S₀ (r * (K + 1) + (k.val + 1) + 1) = _
  rw [← add_assoc (r * (K + 1)) k.val 1, ibmiSeq_succ]
  have hkmod : (⟨(r * (K + 1) + k.val + 1) % (K + 1),
      Nat.mod_lt _ (Nat.succ_pos K)⟩ : Fin (K + 1)) = k.succ := Fin.ext <| by
    change (r * (K + 1) + k.val + 1) % (K + 1) = k.val + 1
    rw [add_assoc (r * (K + 1)) k.val 1, add_comm (r * (K + 1)), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (Nat.succ_lt_succ k.isLt)]
  dsimp only; rw [hkmod]; rfl

/-- Subsequent step within round `r + 1` for `k ≠ 0`: reads from `k - 1`. -/
theorem ibmiState_succ_of_ne_zero {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ)
    (blocks : Fin K → Finset ι) (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ)
    (r : ℕ) {k : Fin K} (hk : k ≠ 0) :
    ibmiState A blocks S₀ (r + 1) k =
      ibmiStep A (blocks k) (subOut (ibmiState A blocks S₀ (r + 1) (k - 1)) (blocks k)) := by
  have hval : (k - 1).val + 1 = k.val := by
    rw [Fin.val_sub_one_of_ne_zero hk]
    have hkpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
    omega
  change ibmiSeq A blocks S₀ (r * K + k.val + 1) = _
  rw [← hval, ← add_assoc (r * K) (k - 1).val 1, ibmiSeq_succ]
  have hkmod : (⟨(r * K + (k - 1).val + 1) % K, Nat.mod_lt _ (NeZero.pos K)⟩ : Fin K) = k :=
    Fin.ext <| by
      change (r * K + (k - 1).val + 1) % K = k.val
      rw [add_assoc (r * K) (k - 1).val 1, hval, add_comm (r * K), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt k.isLt]
  dsimp only; rw [hkmod]; rfl

/-- Symmetry is preserved across all `ibmiSeq` steps when `A` and `S₀` are symmetric. -/
theorem isSymm_ibmiSeq {K : ℕ} [NeZero K] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (blocks : Fin K → Finset ι) {S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ}
    (hS₀ : S₀.IsSymm) (n : ℕ) : (ibmiSeq A blocks S₀ n).IsSymm := by
  induction n with
  | zero =>
    rw [ibmiSeq_zero, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      fromBlocks_transpose]
    simp only [transpose_one, transpose_zero, hS₀.eq, Matrix.mul_assoc]
  | succ n ihn => rw [ibmiSeq_succ]; exact isSymm_ibmiStep hA (isSymm_subOut ihn _)

/-- Symmetry is preserved across all IBMI iterates when `A` and `S₀` are symmetric. -/
theorem isSymm_ibmiState {K : ℕ} [NeZero K] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (blocks : Fin K → Finset ι) {S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ}
    (hS₀ : S₀.IsSymm) (r : ℕ) (k : Fin K) :
    (ibmiState A blocks S₀ r k).IsSymm := by
  cases r with
  | zero => exact isSymm_ibmiSeq hA blocks hS₀ 0
  | succ r => exact isSymm_ibmiSeq hA blocks hS₀ (r * K + k.val + 1)

/-- Positive definiteness of every `ibmiSeq` iterate. -/
theorem posDef_ibmiSeq {K : ℕ} [NeZero K] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (blocks : Fin K → Finset ι) {S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ}
    (hS₀ : S₀.PosDef) (n : ℕ) : (ibmiSeq A blocks S₀ n).PosDef := by
  induction n with
  | zero =>
    rw [ibmiSeq_zero, posDef_transpose_partMatrix_mul_mul_iff]
    exact posDef_fromBlocks_diag PosDef.one hS₀
  | succ n ihn => rw [ibmiSeq_succ]; exact posDef_ibmiStep hA (posDef_subOut ihn _)

/-- **Positive definiteness of all IBMI iterates**: if `A.PosDef` and `S₀.PosDef`, then
`(ibmiState A blocks S₀ r k).PosDef` for all `r` and `k`. -/
theorem posDef_ibmiState {K : ℕ} [NeZero K] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (blocks : Fin K → Finset ι) {S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ}
    (hS₀ : S₀.PosDef) (r : ℕ) (k : Fin K) :
    (ibmiState A blocks S₀ r k).PosDef := by
  cases r with
  | zero => exact posDef_ibmiSeq hA blocks hS₀ 0
  | succ r => exact posDef_ibmiSeq hA blocks hS₀ (r * K + k.val + 1)

/-- Positive definiteness of every `subOut` block of `ibmiState A blocks S₀ r k`. -/
theorem subOut_ibmiState_posDef {K : ℕ} [NeZero K] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (blocks : Fin K → Finset ι) {S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ}
    (hS₀ : S₀.PosDef) (r : ℕ) (k : Fin K) (J : Finset ι) :
    (subOut (ibmiState A blocks S₀ r k) J).PosDef :=
  posDef_subOut (posDef_ibmiState hA blocks hS₀ r k) J

end IBMIAlgorithm

/-! ### 3. Two-block non-overlapping specialization -/

section TwoBlockPartition
variable {ι : Type*}

/-- Canonical 2-element family `Fin 2 → Finset ι` formed from `I₁` and `I₂`. -/
@[expose] def twoBlockFamily (I₁ I₂ : Finset ι) : Fin 2 → Finset ι
  | 0 => I₁
  | 1 => I₂

@[simp, grind =] theorem twoBlockFamily_zero (I₁ I₂ : Finset ι) :
    twoBlockFamily I₁ I₂ 0 = I₁ := by rfl

@[simp, grind =] theorem twoBlockFamily_one (I₁ I₂ : Finset ι) :
    twoBlockFamily I₁ I₂ 1 = I₂ := by rfl

/-- Predicate expressing that two finsets `I₁` and `I₂` partition `ι`. -/
def IsPartitionTwo [Fintype ι] [DecidableEq ι] (I₁ I₂ : Finset ι) : Prop :=
  Disjoint I₁ I₂ ∧ I₁ ∪ I₂ = Finset.univ

/-- Definitional characterization of `IsPartitionTwo`. -/
theorem isPartitionTwo_def [Fintype ι] [DecidableEq ι] (I₁ I₂ : Finset ι) :
    IsPartitionTwo I₁ I₂ ↔ Disjoint I₁ I₂ ∧ I₁ ∪ I₂ = Finset.univ := by rfl

/-- `IsPartitionTwo` is symmetric in `I₁` and `I₂`. -/
theorem IsPartitionTwo.symm [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h : IsPartitionTwo I₁ I₂) : IsPartitionTwo I₂ I₁ := by
  exact ⟨h.1.symm, by rw [Finset.union_comm, h.2]⟩

/-- For a two-block partition, `i ∈ I₁ ↔ i ∉ I₂`. -/
theorem IsPartitionTwo.mem_iff_notMem₂ [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h : IsPartitionTwo I₁ I₂) (i : ι) : i ∈ I₁ ↔ i ∉ I₂ := by
  refine ⟨fun hi1 hi2 ↦ Finset.disjoint_left.mp h.1 hi1 hi2, fun hnot ↦ ?_⟩
  exact (Finset.mem_union.mp (h.2 ▸ Finset.mem_univ i)).resolve_right hnot

/-- For a two-block partition, `i ∈ I₂ ↔ i ∉ I₁`. -/
theorem IsPartitionTwo.mem_iff_notMem₁ [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h : IsPartitionTwo I₁ I₂) (i : ι) : i ∈ I₂ ↔ i ∉ I₁ := h.symm.mem_iff_notMem₂ i

/-- For a two-block partition, `I₁ᶜ = I₂`. -/
theorem IsPartitionTwo.compl_eq₁ [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h : IsPartitionTwo I₁ I₂) : I₁ᶜ = I₂ := by
  ext i; rw [Finset.mem_compl, h.mem_iff_notMem₁]

/-- For a two-block partition, `I₂ᶜ = I₁`. -/
theorem IsPartitionTwo.compl_eq₂ [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h : IsPartitionTwo I₁ I₂) : I₂ᶜ = I₁ := h.symm.compl_eq₁

/-- Canonical equivalence `SubOut I₁ ≃ SubIn I₂` for a two-block partition. -/
def subOutEquivIn₁ [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h : IsPartitionTwo I₁ I₂) : SubOut I₁ ≃ SubIn I₂ where
  toFun x := ⟨x.1, (h.mem_iff_notMem₁ x.1).mpr x.2⟩
  invFun x := ⟨x.1, (h.mem_iff_notMem₁ x.1).mp x.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Canonical equivalence `SubOut I₂ ≃ SubIn I₁` for a two-block partition. -/
def subOutEquivIn₂ [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h : IsPartitionTwo I₁ I₂) : SubOut I₂ ≃ SubIn I₁ := subOutEquivIn₁ h.symm

@[simp, grind =] theorem subOutEquivIn₁_val [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h : IsPartitionTwo I₁ I₂) (x : SubOut I₁) : (subOutEquivIn₁ h x : ι) = x.1 := by rfl

@[simp, grind =] theorem subOutEquivIn₁_symm_val [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h : IsPartitionTwo I₁ I₂) (x : SubIn I₂) : ((subOutEquivIn₁ h).symm x : ι) = x.1 := by rfl

@[simp, grind =] theorem subOutEquivIn₂_val [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h : IsPartitionTwo I₁ I₂) (x : SubOut I₂) : (subOutEquivIn₂ h x : ι) = x.1 := by rfl

@[simp, grind =] theorem subOutEquivIn₂_symm_val [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι}
    (h : IsPartitionTwo I₁ I₂) (x : SubIn I₁) : ((subOutEquivIn₂ h).symm x : ι) = x.1 := by rfl

section TwoBlockReindex
variable [Fintype ι] [DecidableEq ι] {I₁ I₂ : Finset ι} {R : Type*}

/-- Reindexing `subOut M I₂` along `subOutEquivIn₂ h` yields `subIn M I₁`. -/
theorem subIn_eq_reindex_subOut (h : IsPartitionTwo I₁ I₂) (M : Matrix ι ι R) :
    subIn M I₁ = (subOut M I₂).reindex (subOutEquivIn₂ h) (subOutEquivIn₂ h) := by
  ext i j; simp [Matrix.reindex_apply]

/-- Reindexing `subIn M I₁` along `(subOutEquivIn₂ h).symm` yields `subOut M I₂`. -/
theorem subOut_eq_reindex_subIn (h : IsPartitionTwo I₁ I₂) (M : Matrix ι ι R) :
    subOut M I₂ = (subIn M I₁).reindex (subOutEquivIn₂ h).symm (subOutEquivIn₂ h).symm := by
  ext i j; simp [Matrix.reindex_apply]

/-- Reindexing `subOut M I₁` along `subOutEquivIn₁ h` yields `subIn M I₂`. -/
theorem subIn_eq_reindex_subOut₁ (h : IsPartitionTwo I₁ I₂) (M : Matrix ι ι R) :
    subIn M I₂ = (subOut M I₁).reindex (subOutEquivIn₁ h) (subOutEquivIn₁ h) :=
  subIn_eq_reindex_subOut h.symm M

/-- Reindexing `subIn M I₂` along `(subOutEquivIn₁ h).symm` yields `subOut M I₁`. -/
theorem subOut_eq_reindex_subIn₁ (h : IsPartitionTwo I₁ I₂) (M : Matrix ι ι R) :
    subOut M I₁ = (subIn M I₂).reindex (subOutEquivIn₁ h).symm (subOutEquivIn₁ h).symm :=
  subOut_eq_reindex_subIn h.symm M

/-- Reindexing `subOutIn M I₁` in the row index gives `subInOut M I₂`. -/
theorem subInOut_eq_reindex_subOutIn (h : IsPartitionTwo I₁ I₂) (M : Matrix ι ι R) :
    subInOut M I₂ = (subOutIn M I₁).reindex (subOutEquivIn₁ h) (subOutEquivIn₂ h).symm := by
  ext i j; simp [Matrix.reindex_apply]

/-- Reindexing `subInOut M I₁` in the column index gives `subOutIn M I₂`. -/
theorem subOutIn_eq_reindex_subInOut (h : IsPartitionTwo I₁ I₂) (M : Matrix ι ι R) :
    subOutIn M I₂ = (subInOut M I₁).reindex (subOutEquivIn₂ h).symm (subOutEquivIn₁ h) := by
  ext i j; simp [Matrix.reindex_apply]

end TwoBlockReindex

section TwoBlockEquations
variable [Fintype ι] [DecidableEq ι]

/-- Two-block Iteration 1, Set 2 update: `ibmiState A blocks S₀ 1 1` updates
using `subIn (ibmiState A blocks S₀ 1 0) (blocks 0)`. -/
theorem twoBlock_ibmiState_one_one (A : Matrix ι ι ℝ) {blocks : Fin 2 → Finset ι}
    (hpart : IsPartitionTwo (blocks 0) (blocks 1))
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) :
    partMatrix (blocks 1) * ibmiState A blocks S₀ 1 1 * (partMatrix (blocks 1))ᵀ =
      ibmiBlock A (blocks 1)
        ((subIn (ibmiState A blocks S₀ 1 0) (blocks 0)).reindex
          (subOutEquivIn₂ hpart).symm (subOutEquivIn₂ hpart).symm) := by
  have hstep := ibmiState_succ_succ A blocks S₀ 0 0
  change ibmiState A blocks S₀ 1 1 =
    ibmiStep A (blocks 1) (subOut (ibmiState A blocks S₀ 1 0) (blocks 1)) at hstep
  rw [hstep, partMatrix_mul_ibmiStep, subOut_eq_reindex_subIn hpart]

/-- At `(1, 1)` (paper Iteration 1, Set 2), the `blocks 0` principal block of `ibmiState` equals
that of `(1, 0)` (paper Iteration 1, Set 1). -/
theorem twoBlock_subIn_ibmiState_one_one (A : Matrix ι ι ℝ) {blocks : Fin 2 → Finset ι}
    (hpart : IsPartitionTwo (blocks 0) (blocks 1))
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) :
    subIn (ibmiState A blocks S₀ 1 1) (blocks 0) =
      subIn (ibmiState A blocks S₀ 1 0) (blocks 0) := by
  have hstep := ibmiState_succ_succ A blocks S₀ 0 0
  change ibmiState A blocks S₀ 1 1 =
    ibmiStep A (blocks 1) (subOut (ibmiState A blocks S₀ 1 0) (blocks 1)) at hstep
  rw [hstep, subIn_eq_reindex_subOut hpart, subOut_ibmiStep, ← subIn_eq_reindex_subOut hpart]

/-- General two-block Set 1 update: for every `r`, `ibmiState A blocks S₀ (r + 1) 0` retains
`subIn (ibmiState A blocks S₀ r 1) (blocks 1)` from the previous completed iteration. -/
theorem twoBlock_ibmiState_succ_zero (A : Matrix ι ι ℝ) {blocks : Fin 2 → Finset ι}
    (hpart : IsPartitionTwo (blocks 0) (blocks 1))
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) (r : ℕ) :
    partMatrix (blocks 0) * ibmiState A blocks S₀ (r + 1) 0 * (partMatrix (blocks 0))ᵀ =
      ibmiBlock A (blocks 0)
        ((subIn (ibmiState A blocks S₀ r 1) (blocks 1)).reindex
          (subOutEquivIn₁ hpart).symm (subOutEquivIn₁ hpart).symm) := by
  rw [ibmiState_succ_zero_fin_succ, partMatrix_mul_ibmiStep,
    subOut_eq_reindex_subIn₁ hpart (ibmiState A blocks S₀ r (Fin.last 1))]; rfl

/-- At `(r + 1, 0)`, the `blocks 1` principal block equals that of `(r, 1)` (paper `(r, 2)`). -/
theorem twoBlock_subIn_ibmiState_succ_zero (A : Matrix ι ι ℝ) {blocks : Fin 2 → Finset ι}
    (hpart : IsPartitionTwo (blocks 0) (blocks 1))
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) (r : ℕ) :
    subIn (ibmiState A blocks S₀ (r + 1) 0) (blocks 1) =
      subIn (ibmiState A blocks S₀ r 1) (blocks 1) := by
  rw [ibmiState_succ_zero_fin_succ, subIn_eq_reindex_subOut₁ hpart, subOut_ibmiStep,
    ← subIn_eq_reindex_subOut₁ hpart]; rfl

/-- General two-block Set 2 update: `ibmiState A blocks S₀ (r + 1) 1` retains
`subIn (ibmiState A blocks S₀ (r + 1) 0) (blocks 0)`. -/
theorem twoBlock_ibmiState_succ_one (A : Matrix ι ι ℝ) {blocks : Fin 2 → Finset ι}
    (hpart : IsPartitionTwo (blocks 0) (blocks 1))
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) (r : ℕ) :
    partMatrix (blocks 1) * ibmiState A blocks S₀ (r + 1) 1 * (partMatrix (blocks 1))ᵀ =
      ibmiBlock A (blocks 1)
        ((subIn (ibmiState A blocks S₀ (r + 1) 0) (blocks 0)).reindex
          (subOutEquivIn₂ hpart).symm (subOutEquivIn₂ hpart).symm) := by
  have hstep := ibmiState_succ_succ A blocks S₀ r 0
  change ibmiState A blocks S₀ (r + 1) 1 =
    ibmiStep A (blocks 1) (subOut (ibmiState A blocks S₀ (r + 1) 0) (blocks 1)) at hstep
  rw [hstep, partMatrix_mul_ibmiStep, subOut_eq_reindex_subIn hpart]

/-- At `(r + 1, 1)`, the `blocks 0` principal block equals that of `(r + 1, 0)`. -/
theorem twoBlock_subIn_ibmiState_succ_one (A : Matrix ι ι ℝ) {blocks : Fin 2 → Finset ι}
    (hpart : IsPartitionTwo (blocks 0) (blocks 1))
    (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ) (r : ℕ) :
    subIn (ibmiState A blocks S₀ (r + 1) 1) (blocks 0) =
      subIn (ibmiState A blocks S₀ (r + 1) 0) (blocks 0) := by
  have hstep := ibmiState_succ_succ A blocks S₀ r 0
  change ibmiState A blocks S₀ (r + 1) 1 =
    ibmiStep A (blocks 1) (subOut (ibmiState A blocks S₀ (r + 1) 0) (blocks 1)) at hstep
  rw [hstep, subIn_eq_reindex_subOut hpart, subOut_ibmiStep, ← subIn_eq_reindex_subOut hpart]

private lemma sum_subIn_eq_singleton {p : ℕ} {I : Finset (Fin p)} {i : Fin p}
    (hI : I = {i}) (f : SubIn I → ℝ) :
    ∑ x : SubIn I, f x = f ⟨i, hI ▸ Finset.mem_singleton_self i⟩ := by
  subst hI
  refine Fintype.sum_eq_single (⟨i, Finset.mem_singleton_self i⟩ : SubIn {i}) fun x hx ↦ ?_
  exfalso; exact hx (Subtype.ext (Finset.mem_singleton.mp x.2))

private lemma sum_subOut_eq_singleton_fin_two {I : Finset (Fin 2)} {i j : Fin 2}
    (hI : I = {i}) (hne : j ≠ i) (f : SubOut I → ℝ) :
    ∑ x : SubOut I, f x = f ⟨j, fun h ↦ hne (Finset.mem_singleton.mp (hI ▸ h))⟩ := by
  subst hI; refine Fintype.sum_eq_single
    (⟨j, fun h ↦ hne (Finset.mem_singleton.mp h)⟩ : SubOut {i}) fun x hx ↦ ?_
  exfalso; apply hx
  have hxne : x.1.val ≠ i.val := fun h ↦ x.2 (Finset.mem_singleton.mpr (Fin.ext h))
  have hjne : j.val ≠ i.val := fun h ↦ hne (Fin.ext h)
  have hval : x.1.val = j.val := by have := x.1.isLt; have := j.isLt; have := i.isLt; omega
  exact Subtype.ext (Fin.ext hval)

private lemma inv_subIn_eq_singleton {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    {I : Finset (Fin p)} {i : Fin p} (hI : I = {i}) (hi : A i i ≠ 0) :
    (subIn A I)⁻¹ = Matrix.of fun _ _ ↦ (A i i)⁻¹ := by
  subst hI
  refine Matrix.inv_eq_right_inv ?_
  ext x y
  have hx : x.1 = i := Finset.mem_singleton.mp x.2
  have hy : y.1 = i := Finset.mem_singleton.mp y.2
  have hxy : x = y := Subtype.ext (hx.trans hy.symm)
  subst hxy
  rw [Matrix.mul_apply, sum_subIn_eq_singleton rfl, subIn_apply, Matrix.of_apply, hx,
    mul_inv_cancel₀ hi, Matrix.one_apply_eq]

/-- **Separation witness for the two-block Set 1 update index**: on `Fin 2` with SPD matrix
`[[2, 1], [1, 2]]`, `I₁ = {0}`, `I₂ = {1}`, and `S₀ = 1`, iteration `(2, 0)` (paper `(2, 1)`) has
`(1,1)` entry `11 / 16` matching `(1, 1)` (paper `(1, 2)`) and differing from the `(1, 0)`
(paper `(1, 1)`) entry `1`. -/
theorem exists_twoBlock_ibmiState_ne_prev_first :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let blocks := twoBlockFamily ({0} : Finset (Fin 2)) {1}
    let S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ := 1
    A.PosDef ∧ S₀.PosDef ∧ IsPartitionTwo (blocks 0) (blocks 1) ∧
      (ibmiState A blocks S₀ 2 0) 1 1 = 11 / 16 ∧
      (ibmiState A blocks S₀ 1 0) 1 1 = 1 ∧
      (ibmiState A blocks S₀ 2 0) 1 1 ≠ (ibmiState A blocks S₀ 1 0) 1 1 := by
  intro A blocks S₀
  have hSymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hquad : star x ⬝ᵥ (A *ᵥ x) = 2 * x 0 ^ 2 + 2 * (x 0 * x 1) + 2 * x 1 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, A, Matrix.of_apply]
      norm_num; ring
    rw [hquad]
    rcases hne with h0 | h1 <;> nlinarith [mul_self_pos.mpr ‹_›, sq_nonneg (x 0 + x 1)]
  have hS₀ : S₀.PosDef := PosDef.one
  have hpart : IsPartitionTwo (blocks 0) (blocks 1) := by
    refine ⟨by simp [blocks], ?_⟩
    ext i; fin_cases i <;> simp [blocks]
  have hblk0 : blocks 0 = {0} := rfl
  have hblk1 : blocks 1 = {1} := rfl
  have hi0_mem : (0 : Fin 2) ∈ blocks 0 := hblk0 ▸ Finset.mem_singleton_self 0
  have hi1_mem : (1 : Fin 2) ∈ blocks 1 := hblk1 ▸ Finset.mem_singleton_self 1
  have hi1_out : (1 : Fin 2) ∉ blocks 0 := by simp [blocks]
  have hinv0 : (subIn A (blocks 0))⁻¹ = Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹ :=
    inv_subIn_eq_singleton A hblk0 (by simp [A])
  have hinv1 : (subIn A (blocks 1))⁻¹ = Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹ :=
    inv_subIn_eq_singleton A hblk1 (by simp [A])
  have h10_out : (ibmiState A blocks S₀ 1 0) 1 1 = 1 := by
    rw [← subOut_apply (ibmiState A blocks S₀ 1 0) (blocks 0) ⟨1, hi1_out⟩ ⟨1, hi1_out⟩,
      ibmiState_one_zero, subOut_ibmiStep]; simp [S₀]
  have h10_00 : (ibmiState A blocks S₀ 1 0) 0 0 = 3 / 4 := by
    rw [← subIn_apply (ibmiState A blocks S₀ 1 0) (blocks 0) ⟨0, hi0_mem⟩ ⟨0, hi0_mem⟩,
      ibmiState_one_zero, subIn_ibmiStep, hinv0, Matrix.add_apply, Matrix.of_apply]
    simp only [Matrix.mul_apply, sum_subIn_eq_singleton hblk0,
      sum_subOut_eq_singleton_fin_two hblk0 (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply,
      subInOut_apply, subOutIn_apply]
    have hs1 : S₀ ⟨1, hi1_out⟩ ⟨1, hi1_out⟩ = 1 := rfl
    rw [hs1]; norm_num [A]
  have h11_11 : (ibmiState A blocks S₀ 1 1) 1 1 = 11 / 16 := by
    have hst : ibmiState A blocks S₀ 1 1 =
        ibmiStep A (blocks 1) (subOut (ibmiState A blocks S₀ 1 0) (blocks 1)) :=
      ibmiState_succ_succ A blocks S₀ 0 0
    rw [← subIn_apply (ibmiState A blocks S₀ 1 1) (blocks 1) ⟨1, hi1_mem⟩ ⟨1, hi1_mem⟩,
      hst, subIn_ibmiStep, hinv1, Matrix.add_apply, Matrix.of_apply]
    simp only [Matrix.mul_apply, sum_subIn_eq_singleton hblk1,
      sum_subOut_eq_singleton_fin_two hblk1 (by decide : (0 : Fin 2) ≠ 1), Matrix.of_apply,
      subInOut_apply, subOutIn_apply, subOut_apply]
    rw [h10_00]; norm_num [A]
  have h20_11 : (ibmiState A blocks S₀ 2 0) 1 1 = 11 / 16 := by
    rw [← subOut_apply (ibmiState A blocks S₀ 2 0) (blocks 0) ⟨1, hi1_out⟩ ⟨1, hi1_out⟩,
      ibmiState_succ_zero_fin_succ, subOut_ibmiStep, subOut_apply]; exact h11_11
  exact ⟨hA, hS₀, hpart, h20_11, h10_out, by rw [h20_11, h10_out]; norm_num⟩

end TwoBlockEquations
end TwoBlockPartition

/-! ### 4. Non-covering failure (Section 5.7) -/

section NonCoveringFailure
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma ibmiStep_apply_of_notMem (A : Matrix ι ι ℝ) {I : Finset ι}
    (S : Matrix (SubOut I) (SubOut I) ℝ) {i j : ι} (hi : i ∉ I) (hj : j ∉ I) :
    ibmiStep A I S i j = S ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [← subOut_apply (ibmiStep A I S) I ⟨i, hi⟩ ⟨j, hj⟩, subOut_ibmiStep]

/-- Non-covering invariance for `ibmiSeq`. -/
theorem ibmiSeq_apply_of_notMem_iUnion {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ)
    (blocks : Fin K → Finset ι) (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ)
    {i₀ j₀ : ι} (hi₀ : i₀ ∉ ⋃ k : Fin K, (blocks k : Set ι))
    (hj₀ : j₀ ∉ ⋃ k : Fin K, (blocks k : Set ι)) (n : ℕ) :
    ibmiSeq A blocks S₀ n i₀ j₀ =
      S₀ ⟨i₀, fun h ↦ hi₀ (Set.mem_iUnion.mpr ⟨0, h⟩)⟩
        ⟨j₀, fun h ↦ hj₀ (Set.mem_iUnion.mpr ⟨0, h⟩)⟩ := by
  have hi_k : ∀ k : Fin K, i₀ ∉ blocks k := fun k h ↦ hi₀ (Set.mem_iUnion.mpr ⟨k, h⟩)
  have hj_k : ∀ k : Fin K, j₀ ∉ blocks k := fun k h ↦ hj₀ (Set.mem_iUnion.mpr ⟨k, h⟩)
  induction n with
  | zero =>
    rw [← subOut_apply (ibmiSeq A blocks S₀ 0) (blocks 0) ⟨i₀, hi_k 0⟩ ⟨j₀, hj_k 0⟩,
      ibmiSeq_zero, subOut_transpose_partMatrix_mul_fromBlocks_mul]
  | succ n ihn =>
    rw [ibmiSeq_succ, ibmiStep_apply_of_notMem _ _ (hi_k _) (hj_k _), subOut_apply]
    exact ihn

/-- **Non-covering invariance theorem**: if indices `i₀, j₀` lie outside
`⋃ k, (blocks k : Set ι)`, then every IBMI iterate leaves `(ibmiState A blocks S₀ r k) i₀ j₀`
frozen at the initial guess `S₀ ⟨i₀, ...⟩ ⟨j₀, ...⟩`. -/
theorem ibmiState_apply_of_notMem_iUnion {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ)
    (blocks : Fin K → Finset ι) (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ)
    {i₀ j₀ : ι} (hi₀ : i₀ ∉ ⋃ k : Fin K, (blocks k : Set ι))
    (hj₀ : j₀ ∉ ⋃ k : Fin K, (blocks k : Set ι)) (r : ℕ) (k : Fin K) :
    ibmiState A blocks S₀ r k i₀ j₀ =
      S₀ ⟨i₀, fun h ↦ hi₀ (Set.mem_iUnion.mpr ⟨0, h⟩)⟩
        ⟨j₀, fun h ↦ hj₀ (Set.mem_iUnion.mpr ⟨0, h⟩)⟩ := by
  cases r with
  | zero => exact ibmiSeq_apply_of_notMem_iUnion A blocks S₀ hi₀ hj₀ 0
  | succ r => exact ibmiSeq_apply_of_notMem_iUnion A blocks S₀ hi₀ hj₀ (r * K + k.val + 1)

/-- Diagonal specialization of `ibmiState_apply_of_notMem_iUnion`. -/
theorem ibmiState_diag_of_notMem_iUnion {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ)
    (blocks : Fin K → Finset ι) (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ)
    {i₀ : ι} (hi₀ : i₀ ∉ ⋃ k : Fin K, (blocks k : Set ι)) (r : ℕ) (k : Fin K) :
    ibmiState A blocks S₀ r k i₀ i₀ =
      S₀ ⟨i₀, fun h ↦ hi₀ (Set.mem_iUnion.mpr ⟨0, h⟩)⟩
        ⟨i₀, fun h ↦ hi₀ (Set.mem_iUnion.mpr ⟨0, h⟩)⟩ :=
  ibmiState_apply_of_notMem_iUnion A blocks S₀ hi₀ hi₀ r k

open scoped Matrix.Norms.L2Operator in
/-- **Concrete `Fin 2` non-covering SPD failure witness**: for `A = (2 : ℝ) • 1` on `Fin 2`
with single block `blocks 0 = {0}` and `S₀ = 1`, index `1` is uncovered, every iterate has
`(1,1)` entry `1 ≠ 1 / 2 = A⁻¹ 1 1`, and `1 / 2 ≤ ‖ibmiState A blocks S₀ r 0 - A⁻¹‖`. -/
theorem exists_ibmiState_nonCovering_failure_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let blocks : Fin 1 → Finset (Fin 2) := fun _ ↦ {0}
    let S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ := 1
    A.PosDef ∧ S₀.PosDef ∧ (1 : Fin 2) ∉ ⋃ k : Fin 1, (blocks k : Set (Fin 2)) ∧
      A⁻¹ 1 1 = 1 / 2 ∧
      ∀ r : ℕ, (ibmiState A blocks S₀ r 0) 1 1 = 1 ∧
        (ibmiState A blocks S₀ r 0) 1 1 ≠ A⁻¹ 1 1 ∧
        (1 / 2 : ℝ) ≤ ‖ibmiState A blocks S₀ r 0 - A⁻¹‖ := by
  intro A blocks S₀
  have hA : A.PosDef := PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hS₀ : S₀.PosDef := PosDef.one
  have hnot : (1 : Fin 2) ∉ ⋃ k : Fin 1, (blocks k : Set (Fin 2)) := by simp [blocks]
  have hinv : A⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; simp [A, smul_smul]
  have hinv11 : A⁻¹ 1 1 = 1 / 2 := by simp [hinv]
  refine ⟨hA, hS₀, hnot, hinv11, fun r ↦ ?_⟩
  have hr11 : (ibmiState A blocks S₀ r 0) 1 1 = 1 := by
    rw [ibmiState_diag_of_notMem_iUnion A blocks S₀ hnot r 0]; simp [S₀]
  refine ⟨hr11, by rw [hr11, hinv11]; norm_num, ?_⟩
  have hbound := norm_apply_le_l2_opNorm (ibmiState A blocks S₀ r 0 - A⁻¹) 1 1
  rw [Matrix.sub_apply, hr11, hinv11, Real.norm_eq_abs] at hbound
  linarith [abs_nonneg ((1 : ℝ) - 1 / 2), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    le_abs_self ((1 : ℝ) - 1 / 2)]

end NonCoveringFailure

end Papers.arxiv_2502_06377
