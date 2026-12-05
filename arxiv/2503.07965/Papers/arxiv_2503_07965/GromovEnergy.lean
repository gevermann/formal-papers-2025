module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07965.GardnerEnergy
public import Papers.arxiv_2503_07965.Williamson

import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2503_07965.PencilTrace

/-!
# Linear Gromov Energy and Symplectic Trace Minimization

This module formalizes Section 2.2 (`2nd_draft.tex`, lines 155–172) and the Proof of Theorem
`\ref{main}` in Section 2.6 (`2nd_draft.tex`, lines 248–282) of Updike, Bohlsen, Qin, and Fisch
(`arXiv:2503.07965v1`, *On Minimizing Phase Space Energies*) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_07965.doubledPencilA`, `Papers.arxiv_2503_07965.doubledPencilB`,
  `Papers.arxiv_2503_07965.doubledBlockDiag`, and
  `Papers.arxiv_2503_07965.doubledSymplecticEmbed`: the doubled `4n × 4n` Hermitian pencil
  `(A, B)` and symplectic embedding `𝒳(S)` satisfying Eq. `\ref{inequality}`
  (`re_trace_doubled_pencil_eq`).
* `Papers.arxiv_2503_07965.two_mul_sum_symplecticEigenvaluesDesc_le_trace_williamsonDiag`: sharp
  lower bound Eq. `\ref{18}` proved via `trace_indefinite_pencil_ge_of_posDef`.
* `Papers.arxiv_2503_07965.iInf_trace_symplecticGroup_eq` and
  `Papers.arxiv_2503_07965.iInf_trace_mul_transpose_symplecticGroup_eq`: Theorem `\ref{main}`,
  computing `inf_{A ∈ Sp(2n)} tr(V A H Aᵀ) = 2 ∑ᵢ λᵢᴴ λ_{n+1-i}ⱽ`.
* `Papers.arxiv_2503_07965.main_erratum_fin_two_ne`: counterexample on `Fin 2 ⊕ Fin 2`
  exhibiting the Section 2.6 Theorem `\ref{main}` index-notation erratum.
* `Papers.arxiv_2503_07965.linearGromovEnergy_eq`,
  `Papers.arxiv_2503_07965.linearGromovEnergy_eq_of_pos_on_open`, and
  `Papers.arxiv_2503_07965.linearGromovEnergy_eq_general`: closed-form formula Eq. `\ref{gromov}`
  for `E_{Sp(2n)}`.
* `Papers.arxiv_2503_07965.gromovMinimizerSp`,
  `Papers.arxiv_2503_07965.trace_gromovMinimizerSp`, and
  `Papers.arxiv_2503_07965.exists_eq_linearGromovEnergy`: continuous `SO(2)ⁿ` family of
  symplectic minimizers attaining `E_{Sp(2n)}`.
* `Papers.arxiv_2503_07965.two_mul_det_rpow_le_two_mul_sum_symplectic`,
  `Papers.arxiv_2503_07965.two_mul_det_rpow_eq_two_mul_sum_symplectic_iff`,
  `Papers.arxiv_2503_07965.linearGardnerEnergy_le_linearGromovEnergy_explicit`,
  `Papers.arxiv_2503_07965.linearGardnerEnergy_eq_linearGromovEnergy_iff`, and
  `Papers.arxiv_2503_07965.linearGromovEnergy_fin_one_eq_linearGardnerEnergy`: AM-GM comparison
  (Eq. `\ref{comparison}`), equality characterization, and `E_{Sp(2)} = E_{SL(2)}`.

## Source correspondence

* Section 2.2 (`2nd_draft.tex`, lines 155–162, Eq. `\ref{gromov}`): `linearGromovEnergy_eq`,
  `linearGromovEnergy_eq_of_pos_on_open`, `linearGromovEnergy_eq_general`.
* Section 2.2 (`2nd_draft.tex`, lines 163–166): `gromovMinimizerSp`, `trace_gromovMinimizerSp`,
  `exists_eq_linearGromovEnergy`, `exists_eq_linearGromovEnergy_general`.
* Section 2.2 (`2nd_draft.tex`, lines 167–172, Eq. `\ref{comparison}`):
  `two_mul_det_rpow_le_two_mul_sum_symplectic`,
  `two_mul_det_rpow_eq_two_mul_sum_symplectic_iff`,
  `linearGardnerEnergy_le_linearGromovEnergy_explicit`,
  `linearGardnerEnergy_eq_linearGromovEnergy_iff`,
  `linearGromovEnergy_fin_one_eq_linearGardnerEnergy`.
* Section 2.6 (`2nd_draft.tex`, lines 248–282, Theorem `\ref{main}`, Eqs. `\ref{18}`,
  `\ref{inequality}`): `doubledPencilA`, `doubledPencilB`, `doubledBlockDiag`,
  `doubledSymplecticEmbed`, `re_trace_doubled_pencil_eq`,
  `two_mul_sum_symplecticEigenvaluesDesc_le_trace_williamsonDiag`,
  `iInf_trace_symplecticGroup_eq`, `iInf_trace_mul_transpose_symplecticGroup_eq`.

## Formalization Notes

* Section 2.6, Theorem `\ref{main}` (`2nd_draft.tex`, lines 249–251): the statement writes `2n`
  symplectic eigenvalues `λ₁ ≥ ⋯ ≥ λ_{2n} > 0` and sums `2 ∑_{i=1}^n λᵢᴴ λ_{n+i-1}ⱽ` instead of
  the `n` symplectic eigenvalues `λ₁ ≥ ⋯ ≥ λₙ > 0` paired anti-monotonically as
  `2 ∑_{i=1}^n λᵢᴴ λ_{n+1-i}ⱽ` (used correctly in Eq. `\ref{gromov}` and Eq. `\ref{18}`). On
  `Fin 2 ⊕ Fin 2` with `V = H = diag(2, 1, 2, 1)`, the true infimum is `8` while the `n+i-1`
  formula on the `4`-element descending list `[2, 2, 1, 1]` yields `10 ≠ 8` (and `12 ≠ 8` when
  applied to both factors); see `main_erratum_fin_two_ne`.
-/

public section

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder

namespace Papers.arxiv_2503_07965

/-! ### 1. Doubled `4n × 4n` Hermitian Pencil and Trace Identity -/

private lemma map_ofReal_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofReal_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map Complex.ofReal = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_ofReal_conjTranspose {ι : Type*} (X : Matrix ι ι ℝ) :
    (X.map Complex.ofReal)ᴴ = Xᵀ.map Complex.ofReal := by
  ext i j
  simp

private lemma map_ofReal_transpose {ι : Type*} (X : Matrix ι ι ℝ) :
    (X.map Complex.ofReal)ᵀ = Xᵀ.map Complex.ofReal := by
  ext i j
  rfl

private lemma map_ofReal_neg {ι : Type*} (X : Matrix ι ι ℝ) :
    (-X).map Complex.ofReal = -(X.map Complex.ofReal) := by
  ext i j
  simp

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
  have hreal : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  calc ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)
      = ((((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ)) : ℂ) := by push_cast; rfl
    _ = ((2⁻¹ : ℝ) : ℂ) := by rw [hreal]
    _ = (2⁻¹ : ℂ) := by push_cast; rfl

private lemma symplecticJ_complex_transpose (n : ℕ) :
    ((Matrix.symplecticJ n).map Complex.ofReal)ᵀ =
      -((Matrix.symplecticJ n).map Complex.ofReal) := by
  rw [map_ofReal_transpose, Matrix.symplecticJ_transpose, map_ofReal_neg]

private lemma symplecticJ_complex_mul_self (n : ℕ) :
    (Matrix.symplecticJ n).map Complex.ofReal *
      (Matrix.symplecticJ n).map Complex.ofReal = -1 := by
  rw [← map_ofReal_mul, Matrix.symplecticJ_mul_symplecticJ, map_ofReal_neg, map_ofReal_one]

private lemma symplecticJ_complex_transpose_conjTranspose (n : ℕ) :
    (((Matrix.symplecticJ n).map Complex.ofReal)ᵀ)ᴴ =
      (Matrix.symplecticJ n).map Complex.ofReal := by
  rw [symplecticJ_complex_transpose, conjTranspose_neg, map_ofReal_conjTranspose,
    Matrix.symplecticJ_transpose, map_ofReal_neg, neg_neg]

private lemma conjTranspose_ofReal_mul_symplecticJ_transpose {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (S.map Complex.ofReal * ((Matrix.symplecticJ n).map Complex.ofReal)ᵀ)ᴴ =
      (Matrix.symplecticJ n).map Complex.ofReal * (S.map Complex.ofReal)ᵀ := by
  rw [conjTranspose_mul, map_ofReal_conjTranspose, symplecticJ_complex_transpose_conjTranspose,
    map_ofReal_transpose]

/-- Doubled `4n × 4n` Hermitian pencil matrix `A = diag(wH, wH)` where
`wH = (Matrix.williamsonDiag dH).map Complex.ofReal`. -/
def doubledPencilA {n : ℕ} (dH : Fin n → ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))
      ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℂ :=
  Matrix.fromBlocks ((Matrix.williamsonDiag dH).map Complex.ofReal) 0 0
    ((Matrix.williamsonDiag dH).map Complex.ofReal)

lemma doubledPencilA_def {n : ℕ} (dH : Fin n → ℝ) :
    doubledPencilA dH =
      Matrix.fromBlocks ((Matrix.williamsonDiag dH).map Complex.ofReal) 0 0
        ((Matrix.williamsonDiag dH).map Complex.ofReal) := by rfl

/-- Doubled `4n × 4n` indefinite Hermitian pencil matrix `B = fromBlocks 0 J (-J) 0` where
`J = (Matrix.symplecticJ n).map Complex.ofReal`. -/
def doubledPencilB (n : ℕ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))
      ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℂ :=
  Matrix.fromBlocks 0 ((Matrix.symplecticJ n).map Complex.ofReal)
    (-((Matrix.symplecticJ n).map Complex.ofReal)) 0

lemma doubledPencilB_def (n : ℕ) :
    doubledPencilB n =
      Matrix.fromBlocks 0 ((Matrix.symplecticJ n).map Complex.ofReal)
        (-((Matrix.symplecticJ n).map Complex.ofReal)) 0 := by rfl

/-- Doubled `4n × 4n` block-diagonal weight matrix `D = diag(wV, wV)` where
`wV = (Matrix.williamsonDiag dV).map Complex.ofReal`. -/
def doubledBlockDiag {n : ℕ} (dV : Fin n → ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))
      ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℂ :=
  Matrix.fromBlocks ((Matrix.williamsonDiag dV).map Complex.ofReal) 0 0
    ((Matrix.williamsonDiag dV).map Complex.ofReal)

lemma doubledBlockDiag_def {n : ℕ} (dV : Fin n → ℝ) :
    doubledBlockDiag dV =
      Matrix.fromBlocks ((Matrix.williamsonDiag dV).map Complex.ofReal) 0 0
        ((Matrix.williamsonDiag dV).map Complex.ofReal) := by rfl

/-- Symplectic embedding `𝒳(S) = (√2)⁻¹ • fromBlocks Sc (Sc * Jᵀ) (Sc * Jᵀ) Sc` into the
`4n × 4n` pencil congruence space. -/
noncomputable def doubledSymplecticEmbed {n : ℕ} (S : Matrix.symplecticGroup (Fin n) ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))
      ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) •
    Matrix.fromBlocks (S.1.map Complex.ofReal)
      (S.1.map Complex.ofReal * ((Matrix.symplecticJ n).map Complex.ofReal)ᵀ)
      (S.1.map Complex.ofReal * ((Matrix.symplecticJ n).map Complex.ofReal)ᵀ)
      (S.1.map Complex.ofReal)

lemma doubledSymplecticEmbed_def {n : ℕ} (S : Matrix.symplecticGroup (Fin n) ℝ) :
    doubledSymplecticEmbed S =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        Matrix.fromBlocks (S.1.map Complex.ofReal)
          (S.1.map Complex.ofReal * ((Matrix.symplecticJ n).map Complex.ofReal)ᵀ)
          (S.1.map Complex.ofReal * ((Matrix.symplecticJ n).map Complex.ofReal)ᵀ)
          (S.1.map Complex.ofReal) := by rfl

/-- The doubled pencil matrix `B` is Hermitian. -/
theorem isHermitian_doubledPencilB (n : ℕ) : (doubledPencilB n).IsHermitian := by
  rw [IsHermitian, doubledPencilB_def, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_neg, map_ofReal_conjTranspose, Matrix.symplecticJ_transpose, map_ofReal_neg,
    neg_neg]

/-- The doubled pencil matrix `B` is an involution (`B * B = 1`). -/
theorem doubledPencilB_mul_self (n : ℕ) : doubledPencilB n * doubledPencilB n = 1 := by
  rw [doubledPencilB_def, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
    Matrix.neg_mul, neg_zero, symplecticJ_complex_mul_self n, neg_neg, fromBlocks_one]

/-- The doubled pencil matrix `B` has unit determinant. -/
theorem isUnit_det_doubledPencilB (n : ℕ) : IsUnit (doubledPencilB n).det :=
  isUnit_det_of_left_inverse (doubledPencilB_mul_self n)

/-- For strictly positive `dH`, the pencil `A - 0 • B` is positive definite. -/
theorem posDef_doubledPencilA {n : ℕ} {dH : Fin n → ℝ} (hdH : ∀ i, 0 < dH i) :
    (doubledPencilA dH - (0 : ℝ) • doubledPencilB n).PosDef := by
  rw [zero_smul, sub_zero]
  have hdiag : doubledPencilA dH =
      diagonal (fun x ↦ ((Sum.elim (Sum.elim dH dH) (Sum.elim dH dH) x : ℝ) : ℂ)) := by
    rw [doubledPencilA_def, williamsonDiag_eq_diagonal_sumElim]
    ext (x | x) (y | y) <;> by_cases hxy : x = y <;> simp [hxy]
  rw [hdiag, posDef_diagonal_iff]
  rintro ((i | i) | (i | i)) <;> simp [hdH i]

/-- For every `S ∈ Sp(2n)`, `𝒳(S)ᴴ * B * 𝒳(S) = diag(I_{2n}, -I_{2n})`. -/
theorem conjTranspose_doubledSymplecticEmbed_mul_B_mul {n : ℕ}
    (S : Matrix.symplecticGroup (Fin n) ℝ) :
    (doubledSymplecticEmbed S)ᴴ * doubledPencilB n * doubledSymplecticEmbed S =
      Matrix.fromBlocks 1 0 0 (-1) := by
  let Sc : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := S.1.map Complex.ofReal
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := (Matrix.symplecticJ n).map Complex.ofReal
  have hJT : Jᵀ = -J := symplecticJ_complex_transpose n
  have hJJ : J * J = -1 := symplecticJ_complex_mul_self n
  have hSJS : Scᵀ * J * Sc = J := by
    have hreal : S.1ᵀ * Matrix.symplecticJ n * S.1 = Matrix.symplecticJ n :=
      mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.mp S.2
    dsimp [Sc, J]
    rw [map_ofReal_transpose, ← map_ofReal_mul, ← map_ofReal_mul, hreal]
  have hScH : Scᴴ = Scᵀ := map_ofReal_conjTranspose S.1
  have hSJTH : (Sc * Jᵀ)ᴴ = J * Scᵀ := conjTranspose_ofReal_mul_symplecticJ_transpose S.1
  have hB_def : doubledPencilB n = Matrix.fromBlocks 0 J (-J) 0 := rfl
  have hprod :
      (Matrix.fromBlocks Sc (Sc * Jᵀ) (Sc * Jᵀ) Sc)ᴴ * doubledPencilB n *
          Matrix.fromBlocks Sc (Sc * Jᵀ) (Sc * Jᵀ) Sc =
        Matrix.fromBlocks (1 + 1 : Matrix _ _ ℂ) 0 0 (-(1 + 1 : Matrix _ _ ℂ)) := by
    rw [hB_def, fromBlocks_conjTranspose, hScH, hSJTH, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    have h11 : -(J * Scᵀ * J * Sc) + Scᵀ * J * (Sc * Jᵀ) = (1 + 1 : Matrix _ _ ℂ) := by
      calc -(J * Scᵀ * J * Sc) + Scᵀ * J * (Sc * Jᵀ)
          = -J * (Scᵀ * J * Sc) + (Scᵀ * J * Sc) * Jᵀ := by
              simp only [Matrix.mul_assoc, Matrix.neg_mul]
        _ = -J * J + J * (-J) := by rw [hSJS, hJT]
        _ = 1 + 1 := by simp [hJJ]
    have h12 : -(J * Scᵀ * J * (Sc * Jᵀ)) + Scᵀ * J * Sc = 0 := by
      calc -(J * Scᵀ * J * (Sc * Jᵀ)) + Scᵀ * J * Sc
          = -J * (Scᵀ * J * Sc) * Jᵀ + (Scᵀ * J * Sc) := by
              simp only [Matrix.mul_assoc, Matrix.neg_mul]
        _ = -J * J * (-J) + J := by rw [hSJS, hJT]
        _ = 0 := by simp [hJJ]
    have h21 : -(Scᵀ * J * Sc) + J * Scᵀ * J * (Sc * Jᵀ) = 0 := by
      calc -(Scᵀ * J * Sc) + J * Scᵀ * J * (Sc * Jᵀ)
          = -(Scᵀ * J * Sc) + J * (Scᵀ * J * Sc) * Jᵀ := by
              simp only [Matrix.mul_assoc]
        _ = -J + J * J * (-J) := by rw [hSJS, hJT]
        _ = 0 := by simp [hJJ]
    have h22 : -(Scᵀ * J * (Sc * Jᵀ)) + J * Scᵀ * J * Sc = -(1 + 1 : Matrix _ _ ℂ) := by
      calc -(Scᵀ * J * (Sc * Jᵀ)) + J * Scᵀ * J * Sc
          = -(Scᵀ * J * Sc) * Jᵀ + J * (Scᵀ * J * Sc) := by
              simp only [Matrix.mul_assoc, Matrix.neg_mul]
        _ = -J * (-J) + J * J := by rw [hSJS, hJT]
        _ = -(1 + 1) := by simp [hJJ]
    rw [h11, h12, h21, h22]
  have h2_half :
      (2⁻¹ : ℂ) • (1 + 1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp; norm_num
    · simp [hab]
  have hEmbed : doubledSymplecticEmbed S =
      ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.fromBlocks Sc (Sc * Jᵀ) (Sc * Jᵀ) Sc := rfl
  rw [hEmbed, conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hstar : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by simp
  rw [hstar, inv_sqrt_two_mul_self, hprod, fromBlocks_smul, smul_zero, smul_neg, h2_half]

/-- At the identity `S = 1`, `𝒳(1)ᴴ * A * 𝒳(1) = A`. -/
theorem conjTranspose_doubledSymplecticEmbed_one_mul_A_mul {n : ℕ} (dH : Fin n → ℝ) :
    (doubledSymplecticEmbed (1 : Matrix.symplecticGroup (Fin n) ℝ))ᴴ * doubledPencilA dH *
        doubledSymplecticEmbed (1 : Matrix.symplecticGroup (Fin n) ℝ) =
      doubledPencilA dH := by
  let wH : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    (Matrix.williamsonDiag dH).map Complex.ofReal
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := (Matrix.symplecticJ n).map Complex.ofReal
  have hJT : Jᵀ = -J := symplecticJ_complex_transpose n
  have hJJ : J * J = -1 := symplecticJ_complex_mul_self n
  have hcomm : wH * J = J * wH := by
    rw [← map_ofReal_mul, (Matrix.commute_williamsonDiag_symplecticJ dH).eq, map_ofReal_mul]
  have hJTH : (Jᵀ)ᴴ = J := symplecticJ_complex_transpose_conjTranspose n
  have hJwHJT : J * wH * Jᵀ = wH := by
    rw [hJT, Matrix.mul_neg, ← hcomm, Matrix.mul_assoc, hJJ, Matrix.mul_neg, Matrix.mul_one,
      neg_neg]
  have h1 : (1 : Matrix.symplecticGroup (Fin n) ℝ).1.map Complex.ofReal = 1 := map_ofReal_one
  have hA_def : doubledPencilA dH = Matrix.fromBlocks wH 0 0 wH := rfl
  have hprod :
      (Matrix.fromBlocks (1 : Matrix _ _ ℂ) Jᵀ Jᵀ 1)ᴴ * doubledPencilA dH *
          Matrix.fromBlocks (1 : Matrix _ _ ℂ) Jᵀ Jᵀ 1 =
        Matrix.fromBlocks ((2 : ℂ) • wH) 0 0 ((2 : ℂ) • wH) := by
    rw [hA_def, fromBlocks_conjTranspose, conjTranspose_one, hJTH, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one, hJwHJT]
    have hw_add : wH + wH = (2 : ℂ) • wH := by ext a b; simp [two_mul]
    have h12 : wH * Jᵀ + J * wH = 0 := by
      rw [hJT, Matrix.mul_neg, hcomm, neg_add_cancel]
    have h21 : J * wH + wH * Jᵀ = 0 := by
      rw [hJT, Matrix.mul_neg, hcomm, add_neg_cancel]
    rw [hw_add, h12, h21]
  have hEmbed1 : doubledSymplecticEmbed (1 : Matrix.symplecticGroup (Fin n) ℝ) =
      ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.fromBlocks (1 : Matrix _ _ ℂ) Jᵀ Jᵀ 1 := by
    rw [doubledSymplecticEmbed_def, h1, Matrix.one_mul]
  rw [hEmbed1, conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hstar : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by simp
  rw [hstar, inv_sqrt_two_mul_self, hprod, fromBlocks_smul, smul_zero, smul_smul,
    inv_mul_cancel₀ (by norm_num), one_smul, hA_def]

private lemma trace_fromBlocks {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (M₁₁ : Matrix α α R) (M₁₂ : Matrix α β R) (M₂₁ : Matrix β α R) (M₂₂ : Matrix β β R) :
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).trace = M₁₁.trace + M₂₂.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Trace identity Eq. `\ref{inequality}` (`2nd_draft.tex`, line 279):
`Re tr(D * 𝒳(S)ᴴ * A * 𝒳(S)) = 2 * tr(S * williamsonDiag dV * Sᵀ * williamsonDiag dH)`. -/
theorem re_trace_doubled_pencil_eq {n : ℕ} (dV dH : Fin n → ℝ)
    (S : Matrix.symplecticGroup (Fin n) ℝ) :
    RCLike.re (doubledBlockDiag dV * (doubledSymplecticEmbed S)ᴴ * doubledPencilA dH *
        doubledSymplecticEmbed S).trace =
      2 * (S.1 * Matrix.williamsonDiag dV * S.1ᵀ * Matrix.williamsonDiag dH).trace := by
  let wV : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    (Matrix.williamsonDiag dV).map Complex.ofReal
  let wH : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    (Matrix.williamsonDiag dH).map Complex.ofReal
  let Sc : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := S.1.map Complex.ofReal
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := (Matrix.symplecticJ n).map Complex.ofReal
  have hJT : Jᵀ = -J := symplecticJ_complex_transpose n
  have hJJ : J * J = -1 := symplecticJ_complex_mul_self n
  have hcommV : wV * J = J * wV := by
    rw [← map_ofReal_mul, (Matrix.commute_williamsonDiag_symplecticJ dV).eq, map_ofReal_mul]
  have hScH : Scᴴ = Scᵀ := map_ofReal_conjTranspose S.1
  have hSJTH : (Sc * Jᵀ)ᴴ = J * Scᵀ := conjTranspose_ofReal_mul_symplecticJ_transpose S.1
  let X₁ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Scᵀ * wH * Sc
  have hXAJT : J * Scᵀ * wH * (Sc * Jᵀ) = J * X₁ * Jᵀ := by
    simp only [X₁, Matrix.mul_assoc]
  have htr_conj : (wV * (J * X₁ * Jᵀ)).trace = (wV * X₁).trace := by
    calc (wV * (J * X₁ * Jᵀ)).trace
        = ((wV * J * X₁) * Jᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Jᵀ * (wV * J * X₁)).trace := Matrix.trace_mul_comm _ Jᵀ
      _ = ((Jᵀ * wV * J) * X₁).trace := by simp only [Matrix.mul_assoc]
      _ = (wV * X₁).trace := by
            have hJwVJ : Jᵀ * wV * J = wV := by
              rw [hJT, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, hcommV,
                ← Matrix.mul_assoc, hJJ, Matrix.neg_mul, Matrix.one_mul, neg_neg]
            rw [hJwVJ]
  have htr_X₁ : (wV * X₁).trace = (Sc * wV * Scᵀ * wH).trace := by
    calc (wV * (Scᵀ * wH * Sc)).trace
        = ((wV * Scᵀ * wH) * Sc).trace := by simp only [Matrix.mul_assoc]
      _ = (Sc * (wV * Scᵀ * wH)).trace := Matrix.trace_mul_comm _ Sc
      _ = (Sc * wV * Scᵀ * wH).trace := by simp only [Matrix.mul_assoc]
  have htr_full :
      (doubledBlockDiag dV * (doubledSymplecticEmbed S)ᴴ * doubledPencilA dH *
          doubledSymplecticEmbed S).trace =
        (2 : ℂ) * (Sc * wV * Scᵀ * wH).trace := by
    have hEmbed : doubledSymplecticEmbed S =
        ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.fromBlocks Sc (Sc * Jᵀ) (Sc * Jᵀ) Sc := rfl
    have hD_def : doubledBlockDiag dV = Matrix.fromBlocks wV 0 0 wV := rfl
    have hA_def : doubledPencilA dH = Matrix.fromBlocks wH 0 0 wH := rfl
    have hassoc :
        doubledBlockDiag dV * (doubledSymplecticEmbed S)ᴴ * doubledPencilA dH *
            doubledSymplecticEmbed S =
          (2⁻¹ : ℂ) • (doubledBlockDiag dV *
            ((Matrix.fromBlocks Sc (Sc * Jᵀ) (Sc * Jᵀ) Sc)ᴴ * doubledPencilA dH *
              Matrix.fromBlocks Sc (Sc * Jᵀ) (Sc * Jᵀ) Sc)) := by
      rw [hEmbed, conjTranspose_smul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hstar : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by simp
      rw [hstar, inv_sqrt_two_mul_self]
      simp only [Matrix.mul_assoc]
    rw [hassoc, trace_smul, smul_eq_mul, hD_def, hA_def, fromBlocks_conjTranspose, hScH, hSJTH,
      fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [trace_fromBlocks, hXAJT, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add]
    have h11 : (wV * (Scᵀ * wH * Sc)).trace = (Sc * wV * Scᵀ * wH).trace := htr_X₁
    have h22 : (wV * (J * X₁ * Jᵀ)).trace = (Sc * wV * Scᵀ * wH).trace :=
      htr_conj.trans htr_X₁
    rw [h11, h22]
    ring
  have hreal :
      (Sc * wV * Scᵀ * wH).trace =
        ((S.1 * Matrix.williamsonDiag dV * S.1ᵀ * Matrix.williamsonDiag dH).trace : ℂ) := by
    have hmat : Sc * wV * Scᵀ * wH =
        (S.1 * Matrix.williamsonDiag dV * S.1ᵀ * Matrix.williamsonDiag dH).map Complex.ofReal := by
      simp only [Sc, wV, wH, map_ofReal_transpose, map_ofReal_mul]
    rw [hmat, Matrix.trace, Matrix.trace, Complex.ofReal_sum]
    simp
  rw [htr_full, hreal]
  simp [RCLike.re_to_complex]

/-! ### 2. Lower Bound via Indefinite Pencil Trace Minimization -/

private def doubledAscEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n where
  toFun k :=
    if k.1 % 2 = 0 then Sum.inl (⟨k.1 / 2, by omega⟩ : Fin n).rev
    else Sum.inr (⟨k.1 / 2, by omega⟩ : Fin n).rev
  invFun := Sum.elim (fun i ↦ ⟨2 * i.rev.1, by omega⟩) (fun j ↦ ⟨2 * j.rev.1 + 1, by omega⟩)
  left_inv k := by
    rcases Nat.mod_two_eq_zero_or_one k.1 with h | h
    · simp only [h, ↓reduceIte, Sum.elim_inl, Fin.rev_rev]
      ext; simp; omega
    · simp only [h, one_ne_zero, ↓reduceIte, Sum.elim_inr, Fin.rev_rev]
      ext; simp; omega
  right_inv x := by
    rcases x with i | j
    · simp only [Sum.elim_inl]
      have hmod : (2 * i.rev.1) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inl.injEq]
      ext; simp; omega
    · simp only [Sum.elim_inr]
      have hmod : (2 * j.rev.1 + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inr.injEq]
      ext; simp; omega

private lemma sumElim_doubledAscEquiv {n : ℕ} (d : Fin n → ℝ) (k : Fin (2 * n)) :
    Sum.elim d d (doubledAscEquiv n k) = d (⟨k.1 / 2, by omega⟩ : Fin n).rev := by
  dsimp [doubledAscEquiv]
  split_ifs <;> rfl

private lemma monotone_sumElim_doubledAscEquiv {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d) :
    Monotone (fun k : Fin (2 * n) ↦ Sum.elim d d (doubledAscEquiv n k)) := by
  intro k₁ k₂ hk
  dsimp only
  rw [sumElim_doubledAscEquiv, sumElim_doubledAscEquiv]
  refine hd (Fin.rev_anti ?_)
  change k₁.1 / 2 ≤ k₂.1 / 2
  exact Nat.div_le_div_right hk

private lemma sumElim_doubledAscEquiv_rev {n : ℕ} (d : Fin n → ℝ) (k : Fin (2 * n)) :
    Sum.elim d d (doubledAscEquiv n k.rev) = d ⟨k.1 / 2, by omega⟩ := by
  rw [sumElim_doubledAscEquiv]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

private lemma sum_doubledAscEquiv_prod {n : ℕ} (dH dV : Fin n → ℝ) :
    (∑ k : Fin (2 * n),
        Sum.elim dH dH (doubledAscEquiv n k) * Sum.elim dV dV (doubledAscEquiv n k.rev)) =
      2 * ∑ i : Fin n, dH i * dV i.rev := by
  have hterm :
      (fun k : Fin (2 * n) ↦
        Sum.elim dH dH (doubledAscEquiv n k) * Sum.elim dV dV (doubledAscEquiv n k.rev)) =
        fun k ↦ Sum.elim (fun i ↦ dH i * dV i.rev) (fun i ↦ dH i * dV i.rev)
          (doubledAscEquiv n k) := by
    ext k
    rw [sumElim_doubledAscEquiv, sumElim_doubledAscEquiv_rev]
    dsimp [doubledAscEquiv]
    split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.rev_rev]
  rw [hterm, Equiv.sum_comp (doubledAscEquiv n), Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, two_mul]

private lemma signature_doubledPencilB (n : ℕ) :
    (isHermitian_doubledPencilB n).signature = ((2 * n : ℕ) : ℤ) - (2 * n : ℕ) := by
  let P : Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n))
      ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℂ :=
    Matrix.fromBlocks 1 0 0 (-1)
  have hPP : P * P = 1 := by
    dsimp [P]
    rw [fromBlocks_multiply]
    simp [fromBlocks_one]
  have hP_det : IsUnit P.det := isUnit_det_of_left_inverse hPP
  have hP_herm : Pᴴ = P := by
    dsimp [P]
    rw [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, conjTranspose_neg,
      conjTranspose_one]
  have hneg : P * doubledPencilB n * Pᴴ = -doubledPencilB n := by
    rw [hP_herm, doubledPencilB_def]
    dsimp [P]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp
  rw [(isHermitian_doubledPencilB n).signature_eq_zero_of_congr_neg hP_det hneg, sub_self]

private lemma trace_submatrix_equiv_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (M N : Matrix ι ι ℂ) :
    (M.submatrix e e * N.submatrix e e).trace = (M * N).trace := by
  have hmul : M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, submatrix_apply]
    exact e.sum_comp (fun a ↦ M (e i) a * N a (e j))
  rw [hmul]
  simp only [Matrix.trace, Matrix.diag_apply, submatrix_apply]
  exact e.sum_comp (fun a ↦ (M * N) a a)

private lemma submatrix_sumCongr_fromBlocks {α β : Type*} (e : α ≃ β)
    (M₁₁ M₁₂ M₂₁ M₂₂ : Matrix β β ℂ) :
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).submatrix (Equiv.sumCongr e e) (Equiv.sumCongr e e) =
      Matrix.fromBlocks (M₁₁.submatrix e e) (M₁₂.submatrix e e)
        (M₂₁.submatrix e e) (M₂₂.submatrix e e) := by
  ext (i | i) (j | j) <;> rfl

/-- Sharp lower bound for positive antitone diagonal parameters `dV` and `dH`:
`2 ∑ᵢ dHᵢ dV_{n-1-i} ≤ tr(S * williamsonDiag dV * Sᵀ * williamsonDiag dH)` for all `S ∈ Sp(2n)`.
-/
theorem two_mul_sum_antitone_le_trace_williamsonDiag {n : ℕ} {dV dH : Fin n → ℝ}
    (hdV_pos : ∀ i, 0 < dV i) (hdV_anti : Antitone dV)
    (hdH_pos : ∀ i, 0 < dH i) (hdH_anti : Antitone dH)
    (S : Matrix.symplecticGroup (Fin n) ℝ) :
    2 * ∑ i : Fin n, dH i * dV i.rev ≤
      (S.1 * Matrix.williamsonDiag dV * S.1ᵀ * Matrix.williamsonDiag dH).trace := by
  let ι := (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)
  have hcard : Fintype.card ι = 2 * n + 2 * n := by
    simp only [ι, Fintype.card_sum, Fintype.card_fin]
    ring
  let eAsc := doubledAscEquiv n
  let eSum : Fin (2 * n) ⊕ Fin (2 * n) ≃ ι := Equiv.sumCongr eAsc eAsc
  let A := doubledPencilA dH
  let B := doubledPencilB n
  let hB := isHermitian_doubledPencilB n
  let hB_det := isUnit_det_doubledPencilB n
  let hsig := signature_doubledPencilB n
  let hP := posDef_doubledPencilA hdH_pos
  let U₀ : Matrix ι (Fin (2 * n) ⊕ Fin (2 * n)) ℂ :=
    (doubledSymplecticEmbed 1).submatrix id eSum
  let lamPos : Fin (2 * n) → ℝ := fun k ↦ Sum.elim dH dH (eAsc k)
  let lamNeg : Fin (2 * n) → ℝ := fun k ↦ -(Sum.elim dH dH (eAsc k))
  have hmonoPos : Monotone lamPos := monotone_sumElim_doubledAscEquiv hdH_anti
  have hltPos : ∀ i, (0 : ℝ) < lamPos i := fun i ↦ by
    dsimp [lamPos]; rw [sumElim_doubledAscEquiv]; exact hdH_pos _
  have hantiNeg : Antitone lamNeg := fun _ _ h ↦ neg_le_neg (hmonoPos h)
  have hltNeg : ∀ j, lamNeg j < (0 : ℝ) := fun j ↦ neg_lt_zero.mpr (hltPos j)
  have hUB : U₀ᴴ * B * U₀ = indefiniteJ (2 * n) (2 * n) := by
    rw [conjTranspose_submatrix_mul_mul, conjTranspose_doubledSymplecticEmbed_mul_B_mul,
      submatrix_sumCongr_fromBlocks, indefiniteJ_def]
    simp [submatrix_neg, submatrix_one_equiv]
  have hUA : U₀ᴴ * A * U₀ = Matrix.fromBlocks (diagonal fun i ↦ (lamPos i : ℂ)) 0 0
      (diagonal fun j ↦ -(lamNeg j : ℂ)) := by
    rw [conjTranspose_submatrix_mul_mul, conjTranspose_doubledSymplecticEmbed_one_mul_A_mul,
      doubledPencilA_def, submatrix_sumCongr_fromBlocks]
    have hsub : ((Matrix.williamsonDiag dH).map Complex.ofReal).submatrix eAsc eAsc =
        diagonal (fun i ↦ (lamPos i : ℂ)) := by
      rw [williamsonDiag_eq_diagonal_sumElim]
      ext i j
      by_cases hij : i = j <;> simp [hij, eAsc.injective.eq_iff, lamPos]
    have hsub' : ((Matrix.williamsonDiag dH).map Complex.ofReal).submatrix eAsc eAsc =
        diagonal (fun j ↦ -(lamNeg j : ℂ)) := by
      rw [hsub]
      ext i j
      by_cases hij : i = j <;> simp [hij, lamPos, lamNeg]
    simp only [submatrix_zero, Pi.zero_apply]
    nth_rw 1 [hsub]
    rw [hsub']
  have hlamPos_eq : pencilEigenvaluesPos A hB hcard 0 = lamPos :=
    pencilEigenvaluesPos_eq_of_congruence hB hcard hmonoPos hltPos hantiNeg hltNeg hUB hUA
  have hlamNeg_eq : pencilEigenvaluesNeg A hB hcard 0 = lamNeg :=
    pencilEigenvaluesNeg_eq_of_congruence hB hcard hmonoPos hltPos hantiNeg hltNeg hUB hUA
  let D₀ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
    ((Matrix.williamsonDiag dV).map Complex.ofReal).submatrix eAsc eAsc
  have hD₀_diag : D₀ = diagonal (fun k ↦ Complex.ofReal (Sum.elim dV dV (eAsc k))) := by
    dsimp [D₀]
    rw [williamsonDiag_eq_diagonal_sumElim]
    ext i j
    by_cases hij : i = j <;> simp [hij, eAsc.injective.eq_iff]
  have hD₀_psd : D₀.PosSemidef := by
    rw [hD₀_diag, posSemidef_diagonal_iff]
    intro k
    rw [sumElim_doubledAscEquiv]
    simp [(hdV_pos _).le]
  let Urev : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
    (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ).submatrix id Fin.revPerm
  have hUrev_unit : Urevᴴ * Urev = 1 :=
    conjTranspose_submatrix_mul_self 1 Fin.revPerm (by simp)
  let ω : Fin (2 * n) → ℝ := fun k ↦ Sum.elim dV dV (eAsc k.rev)
  have hω_anti : Antitone ω := fun _ _ h ↦
    monotone_sumElim_doubledAscEquiv hdV_anti (Fin.rev_anti h)
  have hUrev_D₀ : Urevᴴ * D₀ * Urev = diagonal (fun k ↦ (ω k : ℂ)) := by
    rw [conjTranspose_submatrix_mul_mul, hD₀_diag]
    ext i j
    by_cases hij : i = j <;> simp [hij, ω]
  have hD₀_eig : ∀ k : Fin (2 * n),
      hD₀_psd.isHermitian.eigenvalues₀ (k.cast (Fintype.card_fin (2 * n)).symm) = ω k :=
    eigenvalues₀_cast_eq_of_unitary_diagonal hD₀_psd.isHermitian hUrev_unit hω_anti hUrev_D₀
  let X : Matrix ι (Fin (2 * n) ⊕ Fin (2 * n)) ℂ :=
    (doubledSymplecticEmbed S).submatrix id eSum
  have hXB : Xᴴ * B * X = indefiniteJ (2 * n) (2 * n) := by
    rw [conjTranspose_submatrix_mul_mul, conjTranspose_doubledSymplecticEmbed_mul_B_mul,
      submatrix_sumCongr_fromBlocks, indefiniteJ_def]
    simp [submatrix_neg, submatrix_one_equiv]
  have hge := trace_indefinite_pencil_ge_of_posDef hB hB_det hcard hsig hP hD₀_psd hD₀_psd hXB
  rw [hlamPos_eq, hlamNeg_eq] at hge
  have hlhs :
      ∑ i : Fin (2 * n),
          lamPos i * hD₀_psd.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin (2 * n)).symm) -
        ∑ j : Fin (2 * n),
          lamNeg j * hD₀_psd.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin (2 * n)).symm) =
        4 * ∑ i : Fin n, dH i * dV i.rev := by
    have hsum1 :
        ∑ i : Fin (2 * n), lamPos i *
            hD₀_psd.isHermitian.eigenvalues₀ (i.cast (Fintype.card_fin (2 * n)).symm) =
          2 * ∑ i : Fin n, dH i * dV i.rev := by
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (sum_doubledAscEquiv_prod dH dV)
      rw [hD₀_eig i]
    have hsum2 :
        ∑ j : Fin (2 * n), lamNeg j *
            hD₀_psd.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin (2 * n)).symm) =
          -(2 * ∑ i : Fin n, dH i * dV i.rev) := by
      have hneg :
          (∑ j : Fin (2 * n), lamNeg j *
              hD₀_psd.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin (2 * n)).symm)) =
            -∑ j : Fin (2 * n), lamPos j *
              hD₀_psd.isHermitian.eigenvalues₀ (j.cast (Fintype.card_fin (2 * n)).symm) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [lamPos, lamNeg]
        ring
      rw [hneg, hsum1]
    rw [hsum1, hsum2]
    ring
  have hrhs :
      RCLike.re (indefiniteBlockDiag D₀ D₀ * Xᴴ * A * X).trace =
        2 * (S.1 * Matrix.williamsonDiag dV * S.1ᵀ * Matrix.williamsonDiag dH).trace := by
    have hsub_D : indefiniteBlockDiag D₀ D₀ = (doubledBlockDiag dV).submatrix eSum eSum := by
      rw [indefiniteBlockDiag_def, doubledBlockDiag_def, submatrix_sumCongr_fromBlocks]
      simp only [submatrix_zero, Pi.zero_apply]
      rfl
    have hsub_XAX :
        Xᴴ * A * X = ((doubledSymplecticEmbed S)ᴴ * A * doubledSymplecticEmbed S).submatrix
          eSum eSum :=
      conjTranspose_submatrix_mul_mul (doubledSymplecticEmbed S) A eSum
    have hassoc :
        indefiniteBlockDiag D₀ D₀ * Xᴴ * A * X =
          indefiniteBlockDiag D₀ D₀ * (Xᴴ * A * X) := by
      simp only [Matrix.mul_assoc]
    have hassoc' :
        doubledBlockDiag dV * ((doubledSymplecticEmbed S)ᴴ * A * doubledSymplecticEmbed S) =
          doubledBlockDiag dV * (doubledSymplecticEmbed S)ᴴ * A * doubledSymplecticEmbed S := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hsub_D, hsub_XAX, trace_submatrix_equiv_mul eSum, hassoc']
    exact re_trace_doubled_pencil_eq dV dH S
  rw [hlhs, hrhs] at hge
  linarith

/-- Sharp lower bound Eq. `\ref{18}` (`2nd_draft.tex`, line 256):
`2 ∑ᵢ λᵢᴴ λ_{n+1-i}ⱽ ≤ tr(Bᵀ (𝒟_V ⊕ 𝒟_V) B (𝒟_H ⊕ 𝒟_H))` for all `B ∈ Sp(2n)`. -/
theorem two_mul_sum_symplecticEigenvaluesDesc_le_trace_williamsonDiag {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (B : Matrix.symplecticGroup (Fin n) ℝ) :
    2 * ∑ i : Fin n, symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev ≤
      (B.1ᵀ * Matrix.williamsonDiag (symplecticEigenvaluesDesc hV) * B.1 *
        Matrix.williamsonDiag (symplecticEigenvaluesDesc hH)).trace := by
  let S : Matrix.symplecticGroup (Fin n) ℝ := ⟨B.1ᵀ, SymplecticGroup.transpose_mem B.2⟩
  have hge := two_mul_sum_antitone_le_trace_williamsonDiag
    (symplecticEigenvaluesDesc_pos hV) (antitone_symplecticEigenvaluesDesc hV)
    (symplecticEigenvaluesDesc_pos hH) (antitone_symplecticEigenvaluesDesc hH) S
  have hS : S.1 * Matrix.williamsonDiag (symplecticEigenvaluesDesc hV) * S.1ᵀ *
      Matrix.williamsonDiag (symplecticEigenvaluesDesc hH) =
      B.1ᵀ * Matrix.williamsonDiag (symplecticEigenvaluesDesc hV) * B.1 *
        Matrix.williamsonDiag (symplecticEigenvaluesDesc hH) := by
    simp [S, transpose_transpose]
  rw [hS] at hge
  exact hge

/-! ### 3. Theorem 1 (`\ref{main}`), Erratum Counterexample, and `E_{Sp(2n)}` -/

/-- Theorem `\ref{main}` (`2nd_draft.tex`, lines 248–253): for all `n : ℕ` and positive-definite
`V, H`, `inf_{A ∈ Sp(2n)} tr(V A H Aᵀ) = 2 ∑ᵢ λᵢᴴ λ_{n+1-i}ⱽ`. -/
theorem iInf_trace_symplecticGroup_eq {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef) :
    (⨅ A : Matrix.symplecticGroup (Fin n) ℝ, (V * A.1 * H * A.1ᵀ).trace) =
      2 * ∑ i : Fin n, symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · have hzero : (fun A : Matrix.symplecticGroup (Fin 0) ℝ ↦
        (V * A.1 * H * A.1ᵀ).trace) = fun _ ↦ 0 := by
      ext A; simp [Matrix.trace]
    rw [hzero, ciInf_const]
    simp
  · refine le_antisymm (iInf_trace_symplecticGroup_le hV hH) ?_
    rw [iInf_trace_eq_iInf_williamsonDiag hV hH]
    exact le_ciInf fun B ↦ two_mul_sum_symplecticEigenvaluesDesc_le_trace_williamsonDiag hV hH B

/-- Theorem `\ref{main}` in the cyclic `tr(S V Sᵀ H)` convention of `2nd_draft.tex` line 251:
`inf_{S ∈ Sp(2n)} tr(S V Sᵀ H) = 2 ∑ᵢ λᵢᴴ λ_{n+1-i}ⱽ`. -/
theorem iInf_trace_mul_transpose_symplecticGroup_eq {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef) :
    (⨅ S : Matrix.symplecticGroup (Fin n) ℝ, (S.1 * V * S.1ᵀ * H).trace) =
      2 * ∑ i : Fin n, symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev := by
  rw [iInf_trace_mul_transpose_eq_iInf_trace]
  exact iInf_trace_symplecticGroup_eq hV hH

/-- Erratum counterexample for Theorem `\ref{main}` (`2nd_draft.tex`, lines 249–251): on
`Fin 2 ⊕ Fin 2` with `V = H = diag(2, 1, 2, 1)`, the true infimum `inf_{S ∈ Sp(4)} tr(S V Sᵀ H)`
equals `8`, whereas evaluating `2 ∑_{i=1}^n λᵢᴴ λ_{n+i-1}ⱽ` on the `2n`-element descending list
`[2, 2, 1, 1]` at 1-indexed `n + i - 1` (`0`-indexed `1, 2`) yields `10 ≠ 8` (and `12 ≠ 8` when
evaluated on `[2, 2, 1, 1]` for both factors). -/
theorem main_erratum_fin_two_ne :
    ∃ (V H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (hV : V.PosDef) (hH : H.PosDef),
      V = Matrix.diagonal (Sum.elim ![2, 1] ![2, 1]) ∧
      H = Matrix.diagonal (Sum.elim ![2, 1] ![2, 1]) ∧
      (⨅ S : Matrix.symplecticGroup (Fin 2) ℝ, (S.1 * V * S.1ᵀ * H).trace) = 8 ∧
      (2 * ∑ i : Fin 2, symplecticEigenvaluesDesc hH i *
        symplecticEigenvaluesDesc hV i.rev) = 8 ∧
      (2 * ∑ i : Fin 2, symplecticEigenvaluesDesc hH i *
        (![2, 2, 1, 1] : Fin 4 → ℝ) ⟨i.1 + 1, by omega⟩) = 10 ∧
      (2 * ∑ i : Fin 2, (![2, 2, 1, 1] : Fin 4 → ℝ) ⟨i.1, by omega⟩ *
        (![2, 2, 1, 1] : Fin 4 → ℝ) ⟨i.1 + 1, by omega⟩) = 12 ∧
      (10 : ℝ) ≠ 8 ∧ (12 : ℝ) ≠ 8 := by
  let V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.diagonal (Sum.elim ![2, 1] ![2, 1])
  have hV : V.PosDef := by
    rw [posDef_diagonal_iff]
    rintro (i | i) <;> fin_cases i <;> norm_num
  have hV_eq : V = Matrix.williamsonDiag ![2, 1] := by
    rw [williamsonDiag_eq_diagonal_sumElim]
  have hd_pos : ∀ i : Fin 2, (0 : ℝ) < (![2, 1] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hd_anti : Antitone (![2, 1] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have h1_mul : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)ᵀ * V * 1 =
      Matrix.williamsonDiag ![2, 1] := by
    simp [hV_eq]
  have hdesc : symplecticEigenvaluesDesc hV = ![2, 1] :=
    symplecticEigenvaluesDesc_eq_of_williamson hV (1 : Matrix.symplecticGroup (Fin 2) ℝ).2
      hd_pos hd_anti h1_mul
  refine ⟨V, V, hV, hV, rfl, rfl, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [iInf_trace_mul_transpose_symplecticGroup_eq hV hV, hdesc, Fin.sum_univ_two]
    norm_num [Fin.rev]
  · rw [hdesc, Fin.sum_univ_two]
    norm_num [Fin.rev]
  · rw [hdesc, Fin.sum_univ_two]
    norm_num
  · rw [Fin.sum_univ_two]
    norm_num

/-- Closed-form formula Eq. `\ref{gromov}` (`2nd_draft.tex`, lines 160–162) for the linear Gromov
energy of a centered quadratic potential: `E_{Sp(2n)} = N V₀ + 2 ∑ᵢ λᵢᴴ λ_{n+1-i}ⱽ`. -/
theorem linearGromovEnergy_eq {n : ℕ} (P : CenteredQuadraticPotential n)
    (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hH : (covarianceMatrix f₀).PosDef)
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    linearGromovEnergy P.eval f₀ =
      particleNumber f₀ * P.V₀ +
        2 * ∑ i : Fin n, symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev := by
  rw [linearGromovEnergy_def]
  have hinner : ∀ A : Matrix.symplecticGroup (Fin n) ℝ,
      (⨅ b : PhaseSpace n, distributionEnergy P.eval (linearTransformDist A.1 b f₀)) =
        P.V₀ * particleNumber f₀ + (P.V * A.1 * covarianceMatrix f₀ * A.1ᵀ).trace := by
    intro A
    have h := iInf_translate_distributionEnergy P hV (symplecticToSL A) hN hf hzm hint
    rwa [coe_symplecticToSL] at h
  simp only [hinner]
  have hbdd : BddBelow (Set.range fun A : Matrix.symplecticGroup (Fin n) ℝ ↦
      (P.V * A.1 * covarianceMatrix f₀ * A.1ᵀ).trace) :=
    bddBelow_range_trace_symplecticGroup hV hH
  have hbdd_shift : BddBelow (Set.range fun A : Matrix.symplecticGroup (Fin n) ℝ ↦
      P.V₀ * particleNumber f₀ + (P.V * A.1 * covarianceMatrix f₀ * A.1ᵀ).trace) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨P.V₀ * particleNumber f₀ + m, by
      rintro _ ⟨A, rfl⟩
      exact add_le_add_right (hm ⟨A, rfl⟩) _⟩
  have hshift :
      (⨅ A : Matrix.symplecticGroup (Fin n) ℝ,
        P.V₀ * particleNumber f₀ + (P.V * A.1 * covarianceMatrix f₀ * A.1ᵀ).trace) =
        P.V₀ * particleNumber f₀ +
          ⨅ A : Matrix.symplecticGroup (Fin n) ℝ,
            (P.V * A.1 * covarianceMatrix f₀ * A.1ᵀ).trace := by
    apply le_antisymm
    · refine le_add_of_sub_left_le (le_ciInf fun A ↦ ?_)
      exact sub_le_iff_le_add'.mpr (ciInf_le hbdd_shift A)
    · refine le_ciInf fun A ↦
        add_le_add_right (ciInf_le hbdd A) (P.V₀ * particleNumber f₀)
  rw [hshift, iInf_trace_symplecticGroup_eq hV hH, mul_comm P.V₀ (particleNumber f₀)]

/-- Closed-form linear Gromov energy for a nonnegative integrable distribution that is strictly
positive on a nonempty open set, automatically discharging `N > 0` and
`(covarianceMatrix f₀).PosDef`. -/
theorem linearGromovEnergy_eq_of_pos_on_open {n : ℕ} (P : CenteredQuadraticPotential n)
    (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f₀ z) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀)))
    {U : Set (PhaseSpace n)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_pos : ∀ z ∈ U, 0 < f₀ z) :
    linearGromovEnergy P.eval f₀ =
      particleNumber f₀ * P.V₀ +
        2 * ∑ i : Fin n, symplecticEigenvaluesDesc
          (posDef_covarianceMatrix hf_nonneg hint hU_open hU_ne hU_pos) i *
          symplecticEigenvaluesDesc hV i.rev :=
  linearGromovEnergy_eq P hV (posDef_covarianceMatrix hf_nonneg hint hU_open hU_ne hU_pos)
    (particleNumber_pos_of_pos_on_open hf_nonneg hf hU_open hU_ne hU_pos) hf hzm hint

private lemma symplecticEigenvaluesDesc_eq_of_eq {n : ℕ}
    {V₁ V₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : V₁ = V₂)
    (h₁ : V₁.PosDef) (h₂ : V₂.PosDef) :
    symplecticEigenvaluesDesc h₁ = symplecticEigenvaluesDesc h₂ := by
  subst h; rfl

/-- Closed-form linear Gromov energy for a general quadratic potential `ℰ(z) = a + b · z + zᵀ V z`
via completing the square (`P.toCentered`). -/
theorem linearGromovEnergy_eq_general {n : ℕ} (P : QuadraticPotential n)
    (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hH : (covarianceMatrix f₀).PosDef)
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    linearGromovEnergy P.eval f₀ =
      particleNumber f₀ * P.toCentered.V₀ +
        2 * ∑ i : Fin n, symplecticEigenvaluesDesc hH i *
          symplecticEigenvaluesDesc hV i.rev := by
  have heq : P.eval = P.toCentered.eval := funext fun z ↦ (P.toCentered_eval hV z).symm
  have hVc : P.toCentered.V.PosDef := P.toCentered_V.symm ▸ hV
  rw [heq, linearGromovEnergy_eq P.toCentered hVc hH hN hf hzm hint,
    symplecticEigenvaluesDesc_eq_of_eq P.toCentered_V hVc hV]

/-! ### 4. Continuous `SO(2)ⁿ` Family of Symplectic Minimizers -/

/-- The `SO(2)ⁿ`-parametrized symplectic minimizer family
`S_V * symplecticRotation θ * symplecticRevPerm n * S_Hᵀ ∈ Sp(2n)` (`2nd_draft.tex`,
lines 163–166). -/
noncomputable def gromovMinimizerSp {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (θ : Fin n → ℝ) : Matrix.symplecticGroup (Fin n) ℝ :=
  ⟨williamsonMatrixDesc hV * symplecticRotation θ * symplecticRevPerm n *
      (williamsonMatrixDesc hH)ᵀ,
    (Matrix.symplecticGroup (Fin n) ℝ).mul_mem
      ((Matrix.symplecticGroup (Fin n) ℝ).mul_mem
        ((Matrix.symplecticGroup (Fin n) ℝ).mul_mem
          (williamsonMatrixDesc_mem_symplecticGroup hV)
          (symplecticRotation_mem_symplecticGroup θ))
        (symplecticRevPerm_mem_symplecticGroup n))
      (SymplecticGroup.transpose_mem (williamsonMatrixDesc_mem_symplecticGroup hH))⟩

lemma gromovMinimizerSp_def {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (θ : Fin n → ℝ) :
    gromovMinimizerSp hV hH θ =
      ⟨williamsonMatrixDesc hV * symplecticRotation θ * symplecticRevPerm n *
          (williamsonMatrixDesc hH)ᵀ,
        (Matrix.symplecticGroup (Fin n) ℝ).mul_mem
          ((Matrix.symplecticGroup (Fin n) ℝ).mul_mem
            ((Matrix.symplecticGroup (Fin n) ℝ).mul_mem
              (williamsonMatrixDesc_mem_symplecticGroup hV)
              (symplecticRotation_mem_symplecticGroup θ))
            (symplecticRevPerm_mem_symplecticGroup n))
          (SymplecticGroup.transpose_mem (williamsonMatrixDesc_mem_symplecticGroup hH))⟩ := by
  rfl

@[simp]
lemma coe_gromovMinimizerSp {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (θ : Fin n → ℝ) :
    (gromovMinimizerSp hV hH θ).1 =
      williamsonMatrixDesc hV * symplecticRotation θ * symplecticRevPerm n *
        (williamsonMatrixDesc hH)ᵀ := by
  rfl

/-- Every member of the `SO(2)ⁿ` family `gromovMinimizerSp hV hH θ` attains the minimum symplectic
trace `2 ∑ᵢ λᵢᴴ λ_{n+1-i}ⱽ`. -/
theorem trace_gromovMinimizerSp {n : ℕ}
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef)
    (θ : Fin n → ℝ) :
    (V * (gromovMinimizerSp hV hH θ).1 * H * (gromovMinimizerSp hV hH θ).1ᵀ).trace =
      2 * ∑ i : Fin n, symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev := by
  rw [coe_gromovMinimizerSp]
  have hB : williamsonMatrixDesc hV * symplecticRotation θ * symplecticRevPerm n *
      (williamsonMatrixDesc hH)ᵀ =
      williamsonMatrixDesc hV * (symplecticRotation θ * symplecticRevPerm n) *
        (williamsonMatrixDesc hH)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hB, trace_williamson_congruence hV hH, trace_symplecticRotation_mul_williamsonDiag,
    trace_symplecticRevPerm_williamsonDiag]

/-- Attainment of the linear Gromov energy across the entire `SO(2)ⁿ` family (`θ : Fin n → ℝ`)
for a centered quadratic potential. -/
theorem exists_eq_linearGromovEnergy {n : ℕ} (P : CenteredQuadraticPotential n)
    (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hH : (covarianceMatrix f₀).PosDef)
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀)))
    (θ : Fin n → ℝ) :
    ∃ b : PhaseSpace n,
      distributionEnergy P.eval
        (linearTransformDist (gromovMinimizerSp hV hH θ).1 b f₀) =
        linearGromovEnergy P.eval f₀ := by
  let A₀ := symplecticToSL (gromovMinimizerSp hV hH θ)
  refine ⟨centerOfMass f₀ - A₀.1⁻¹ *ᵥ P.d, ?_⟩
  rw [coe_symplecticToSL] at *
  have h1 := distributionEnergy_optimalTranslate P A₀ hf hint
  rw [coe_symplecticToSL, trace_gromovMinimizerSp hV hH θ] at h1
  rw [h1, linearGromovEnergy_eq P hV hH hN hf hzm hint]
  ring

private lemma gromovMinimizerSp_eq_of_eq {n : ℕ}
    {V₁ V₂ H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : V₁ = V₂)
    (h₁ : V₁.PosDef) (h₂ : V₂.PosDef) (hH : H.PosDef) (θ : Fin n → ℝ) :
    gromovMinimizerSp h₁ hH θ = gromovMinimizerSp h₂ hH θ := by
  subst h; rfl

/-- Attainment of the linear Gromov energy across the entire `SO(2)ⁿ` family (`θ : Fin n → ℝ`)
for a general quadratic potential `ℰ(z) = a + b · z + zᵀ V z`. -/
theorem exists_eq_linearGromovEnergy_general {n : ℕ} (P : QuadraticPotential n)
    (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hH : (covarianceMatrix f₀).PosDef)
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀)))
    (θ : Fin n → ℝ) :
    ∃ b : PhaseSpace n,
      distributionEnergy P.eval
        (linearTransformDist (gromovMinimizerSp hV hH θ).1 b f₀) =
        linearGromovEnergy P.eval f₀ := by
  have heq : P.eval = P.toCentered.eval := funext fun z ↦ (P.toCentered_eval hV z).symm
  have hVc : P.toCentered.V.PosDef := P.toCentered_V.symm ▸ hV
  rw [heq, ← gromovMinimizerSp_eq_of_eq P.toCentered_V hVc hV hH θ]
  exact exists_eq_linearGromovEnergy P.toCentered hVc hH hN hf hzm hint θ

/-! ### 5. AM-GM Comparison with `E_{SL(2n)}` and `n = 1` Equality -/

private lemma det_rpow_eq_prod_rpow_symplectic {n : ℕ} [NeZero n]
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef) :
    (V * H).det ^ ((2 * n : ℝ)⁻¹) =
      ∏ i : Fin n, (symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev) ^
        ((n : ℝ)⁻¹) := by
  let p : Fin n → ℝ := fun i ↦ symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev
  have hp_pos : ∀ i, 0 < p i := fun i ↦
    mul_pos (symplecticEigenvaluesDesc_pos hH i) (symplecticEigenvaluesDesc_pos hV i.rev)
  have hprod_pos : 0 < ∏ i : Fin n, p i := Finset.prod_pos fun i _ ↦ hp_pos i
  have hV_det : V.det = ∏ i : Fin n, symplecticEigenvaluesDesc hV i.rev ^ 2 := by
    rw [det_eq_prod_symplecticEigenvaluesDesc_sq hV]
    exact (Equiv.prod_comp Fin.revPerm (fun i : Fin n ↦ symplecticEigenvaluesDesc hV i ^ 2)).symm
  have hH_det : H.det = ∏ i : Fin n, symplecticEigenvaluesDesc hH i ^ 2 :=
    det_eq_prod_symplecticEigenvaluesDesc_sq hH
  have hVH_det : (V * H).det = (∏ i : Fin n, p i) ^ (2 : ℕ) := by
    rw [det_mul, hV_det, hH_det, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [p]; ring
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [hVH_det, ← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le,
    show (2 : ℕ) * (2 * n : ℝ)⁻¹ = (n : ℝ)⁻¹ by push_cast; field_simp,
    Real.finsetProd_rpow Finset.univ p (fun i _ ↦ (hp_pos i).le)]

/-- AM-GM lower bound Eq. `\ref{comparison}` (`2nd_draft.tex`, line 169): for `n ≠ 0`,
`2n * det(V * H)^{1/(2n)} ≤ 2 ∑ᵢ λᵢᴴ λ_{n+1-i}ⱽ`. -/
theorem two_mul_det_rpow_le_two_mul_sum_symplectic {n : ℕ} [NeZero n]
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef) :
    (2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹) ≤
      2 * ∑ i : Fin n, symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev := by
  let p : Fin n → ℝ := fun i ↦ symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (n : ℝ)⁻¹) p
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) hw_sum
    (fun i _ ↦ (mul_pos (symplecticEigenvaluesDesc_pos hH i)
      (symplecticEigenvaluesDesc_pos hV i.rev)).le)
  rw [← det_rpow_eq_prod_rpow_symplectic hV hH, ← Finset.mul_sum] at hamgm
  calc (2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹)
      ≤ (2 * n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, p i) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = 2 * ∑ i : Fin n, p i := by
        rw [← mul_assoc, mul_assoc (2 : ℝ) (n : ℝ) (n : ℝ)⁻¹, mul_inv_cancel₀ hn_pos.ne', mul_one]

/-- AM-GM equality characterization (`2nd_draft.tex`, line 171): for `n ≠ 0`,
`2n * det(V * H)^{1/(2n)} = 2 ∑ᵢ λᵢᴴ λ_{n+1-i}ⱽ` if and only if
`i ↦ λᵢᴴ λ_{n+1-i}ⱽ` is constant on `Fin n`. -/
theorem two_mul_det_rpow_eq_two_mul_sum_symplectic_iff {n : ℕ} [NeZero n]
    {V H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hV : V.PosDef) (hH : H.PosDef) :
    (2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹) =
        2 * ∑ i : Fin n, symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev ↔
      ∀ i j : Fin n,
        symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev =
          symplecticEigenvaluesDesc hH j * symplecticEigenvaluesDesc hV j.rev := by
  let p : Fin n → ℝ := fun i ↦ symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  have hmean_eq :
      ((2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹) = 2 * ∑ i : Fin n, p i) ↔
        (∏ i : Fin n, p i ^ ((n : ℝ)⁻¹) = ∑ i : Fin n, (n : ℝ)⁻¹ * p i) := by
    rw [← det_rpow_eq_prod_rpow_symplectic hV hH, ← Finset.mul_sum]
    have h2n_ne : (2 * n : ℝ) ≠ 0 := by positivity
    constructor
    · intro h
      apply mul_left_cancel₀ h2n_ne
      calc (2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹)
          = 2 * ∑ i : Fin n, p i := h
        _ = (2 * n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, p i) := by
            rw [← mul_assoc, mul_assoc (2 : ℝ) (n : ℝ) (n : ℝ)⁻¹,
              mul_inv_cancel₀ hn_pos.ne', mul_one]
    · intro h
      calc (2 * n : ℝ) * (V * H).det ^ ((2 * n : ℝ)⁻¹)
          = (2 * n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, p i) := congrArg ((2 * n : ℝ) * ·) h
        _ = 2 * ∑ i : Fin n, p i := by
            rw [← mul_assoc, mul_assoc (2 : ℝ) (n : ℝ) (n : ℝ)⁻¹,
              mul_inv_cancel₀ hn_pos.ne', mul_one]
  rw [hmean_eq, Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ (fun _ ↦ (n : ℝ)⁻¹)
    p (fun _ _ ↦ inv_pos.mpr hn_pos) hw_sum
    (fun i _ ↦ (mul_pos (symplecticEigenvaluesDesc_pos hH i)
      (symplecticEigenvaluesDesc_pos hV i.rev)).le)]
  constructor
  · intro hconst i j
    dsimp only [p] at hconst
    rw [hconst i (Finset.mem_univ i), hconst j (Finset.mem_univ j)]
  · intro hpair i _
    dsimp only [p]
    have hsum : ∑ j : Fin n, (n : ℝ)⁻¹ * p j = ∑ _j : Fin n, (n : ℝ)⁻¹ * p i :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [p]
        rw [hpair j i]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]

/-- Explicit AM-GM comparison `E_{SL(2n)} ≤ E_{Sp(2n)}` (`2nd_draft.tex`, lines 167–170). -/
theorem linearGardnerEnergy_le_linearGromovEnergy_explicit {n : ℕ} [NeZero n]
    (P : CenteredQuadraticPotential n) (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hH : (covarianceMatrix f₀).PosDef)
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    linearGardnerEnergy P.eval f₀ ≤ linearGromovEnergy P.eval f₀ := by
  rw [linearGardnerEnergy_eq P hV hH hN hf hzm hint,
    linearGromovEnergy_eq P hV hH hN hf hzm hint]
  exact add_le_add_right (two_mul_det_rpow_le_two_mul_sum_symplectic hV hH)
    (particleNumber f₀ * P.V₀)

/-- Equality characterization `E_{SL(2n)} = E_{Sp(2n)}` (`2nd_draft.tex`, line 171): equality
holds if and only if `i ↦ λᵢᴴ λ_{n+1-i}ⱽ` is constant on `Fin n`. -/
theorem linearGardnerEnergy_eq_linearGromovEnergy_iff {n : ℕ} [NeZero n]
    (P : CenteredQuadraticPotential n) (hV : P.V.PosDef) {f₀ : PhaseSpace n → ℝ}
    (hH : (covarianceMatrix f₀).PosDef)
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    linearGardnerEnergy P.eval f₀ = linearGromovEnergy P.eval f₀ ↔
      ∀ i j : Fin n,
        symplecticEigenvaluesDesc hH i * symplecticEigenvaluesDesc hV i.rev =
          symplecticEigenvaluesDesc hH j * symplecticEigenvaluesDesc hV j.rev := by
  rw [linearGardnerEnergy_eq P hV hH hN hf hzm hint,
    linearGromovEnergy_eq P hV hH hN hf hzm hint, add_right_inj]
  exact two_mul_det_rpow_eq_two_mul_sum_symplectic_iff hV hH

/-- In one degree of freedom (`n = 1`), the linear Gromov energy and linear Gardner energy
coincide (`E_{Sp(2)} = E_{SL(2)}`, `2nd_draft.tex`, line 171). -/
theorem linearGromovEnergy_fin_one_eq_linearGardnerEnergy
    (P : CenteredQuadraticPotential 1) (hV : P.V.PosDef) {f₀ : PhaseSpace 1 → ℝ}
    (hH : (covarianceMatrix f₀).PosDef)
    (hN : 0 < particleNumber f₀) (hf : Integrable f₀)
    (hzm : ∀ i, Integrable (fun z ↦ z i * f₀ z))
    (hint : ∀ i j, Integrable (fun z ↦ z i * z j * f₀ (z + centerOfMass f₀))) :
    linearGromovEnergy P.eval f₀ = linearGardnerEnergy P.eval f₀ :=
  ((linearGardnerEnergy_eq_linearGromovEnergy_iff P hV hH hN hf hzm hint).mpr
    fun i j ↦ by rw [Subsingleton.elim i j]).symm

end Papers.arxiv_2503_07965
