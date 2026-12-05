module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy Wathen, "On complex eigenvalues of a
   real nonsymmetric matrix", arXiv:2503.18501, https://arxiv.org/abs/2503.18501. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HermitianPerturbation.InertiaHomotopy
public import PaperLib.LinearAlgebra.QuadraticForm.Signature
public import PaperLib.LinearAlgebra.Matrix.SymmetricFactorization.RealJordan
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Symmetric Factorizations via Jordan and Real Jordan Canonical Forms

This module formalizes the general factorization theory of Section 2 (*Factorisation*) of Andy
Wathen, "On complex eigenvalues of a real nonsymmetric matrix" (`arXiv:2503.18501`), expressing
square matrices as products `B = T * W` of symmetric matrices via Jordan and real Jordan canonical
forms and computing the exact Sylvester inertia triples of the resulting symmetric factors.

## Main declarations

- `jordanNormalMatrix_eq_symm_mul_symm`: every Jordan normal matrix `J` factors as `J = Y * symJ`
  for symmetric block-diagonal matrices `Y` (involutive) and `symJ`.
- `exists_symm_factorization_of_isSimilar_jordanNormal`: for any `B = S⁻¹ * J * S` over a field `K`,
  `B = T * W` with `T = S⁻¹ * Y * S⁻¹ᵀ` and `W = Sᵀ * symJ * S` symmetric; over `ℝ`, congruence
  invariance gives `T.inertia = Y.inertia` and `W.inertia = symJ.inertia`.
- `inertia_reversal_eq`: the `l × l` real reversal matrix `Y_l` has inertia
  `((l + 1) / 2, l / 2, 0)`.
- `inertia_symJordanFactor_of_pos`, `inertia_symJordanFactor_of_neg`: for a real Jordan block of
  size `l` with nonzero real eigenvalue `lam`, the symmetric Hankel factor `symJordanFactor l lam`
  has inertia `((l + 1) / 2, l / 2, 0)` when `0 < lam` and `(l / 2, (l + 1) / 2, 0)` when
  `lam < 0`.
- `realComplexBlock_eq_reversal_mul_sym`, `inertia_symComplexBlock_eq`,
  `inertia_symComplexJordanFactor_eq`: the `2 × 2` real complex-conjugate block factorization
  `!![a, -b; b, a] = !![0, 1; 1, 0] * !![b, a; a, -b]` and the exact inertia `(l, l, 0)` of the
  `2l × 2l` symmetric complex-Jordan factor whenever `a ^ 2 + b ^ 2 ≠ 0`.
- `exists_real_symm_factorization`, `exists_real_symm_factorization_with_inertia`: every real
  square matrix `B` factors as `B = T * W` with `T, W` real symmetric via a real similarity `S` to
  its real Jordan normal form, with explicit block-sum formulas for `T.inertia` and `W.inertia`
  when `B` is invertible.

## Source correspondence

- Andy Wathen, "On complex eigenvalues of a real nonsymmetric matrix", `arXiv:2503.18501`,
  Section 2 (`complexeigs.tex`, lines 347–429).

## Formalization Notes

None.
-/

@[expose] public section

namespace Matrix
export PaperLib.Matrix (inertia inertia_congr inertia_smul_of_pos inertia_smul_of_neg
  inertia_fromBlocks_zero inertia_eq_of_equivalent inertia_blockDiagonal'
  RealJordanBlock exists_isSimilar_realJordanMatrix exists_isSymm_mul_isSymm_of_realJordan)
namespace IsSymm
export PaperLib.Matrix.IsSymm (inertia_eq_of_isUnit inertia_eq_of_forall_isUnit)
end IsSymm
end Matrix

namespace Papers.arxiv_2503_18501

open Finset Matrix PaperLib.Matrix

/-! ### 1. Jordan Canonical Form Factorization and Congruence Invariance -/

private theorem isSymm_sigmaBlockDiag_general {p n : ℕ} {R : Type*} [CommRing R]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hB : ∀ i, (B i).IsSymm) :
    (sigmaBlockDiag r hsum B).IsSymm := by
  ext a b
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  obtain ⟨⟨k₁, i₁⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨k₂, i₂⟩, rfl⟩ := e.surjective b
  rw [transpose_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    change sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₂⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩)) =
      sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₂⟩))
    rw [sigmaBlockDiag_apply_same, sigmaBlockDiag_apply_same, (hB k₁).apply i₂ i₁]
  · change sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩)) =
      sigmaBlockDiag r hsum B (Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i₁⟩))
        (Fin.cast hsum (finSigmaFinEquiv ⟨k₂, i₂⟩))
    rw [sigmaBlockDiag_apply_ne r hsum B (Ne.symm hk), sigmaBlockDiag_apply_ne r hsum B hk]

/-- Every Jordan normal matrix `J = Matrix.jordanNormalMatrix lam len hsum` over a commutative
ring `R` factors as `J = Y * symJ`, where `Y` and `symJ` are block-diagonal symmetric matrices
built from `Matrix.reversal` and `Matrix.symJordanFactor`, and `Y * Y = 1`. -/
theorem jordanNormalMatrix_eq_symm_mul_symm {p n : ℕ} {R : Type*} [CommRing R]
    (lam : Fin p → R) (len : Fin p → ℕ) (hsum : ∑ k, len k = n) :
    let Y := sigmaBlockDiag len hsum (fun k ↦ reversal (len k) R)
    let symJ := sigmaBlockDiag len hsum (fun k ↦ symJordanFactor (len k) (lam k))
    Y.IsSymm ∧ symJ.IsSymm ∧ Y * Y = 1 ∧
      Y * symJ = (jordanNormalMatrix len lam hsum : Matrix (Fin n) (Fin n) R) := by
  intro Y symJ
  refine ⟨isSymm_sigmaBlockDiag_general len hsum fun k ↦ isSymm_reversal (len k) R,
    isSymm_sigmaBlockDiag_general len hsum fun k ↦ isSymm_symJordanFactor (len k) (lam k),
    ?_, ?_⟩
  · dsimp only [Y]
    rw [← sigmaBlockDiag_mul]
    have h1 : (fun k ↦ reversal (len k) R * reversal (len k) R) = 1 := by
      funext k
      exact reversal_mul_self (len k) R
    rw [h1, sigmaBlockDiag_one]
  · dsimp only [Y, symJ]
    rw [← sigmaBlockDiag_mul, jordanNormalMatrix_def]
    exact congrArg (sigmaBlockDiag len hsum)
      (funext fun k ↦ reversal_mul_symJordanFactor (len k) (lam k))

/-- If `B : Matrix (Fin n) (Fin n) ℝ` is conjugate to a Jordan normal matrix via `S`
(`S.val * B * S.inv = jordanNormalMatrix len lam hsum`), then `B = T * W` where
`T = S.inv * Y * S.invᵀ` and `W = S.valᵀ * symJ * S.val` are symmetric. Over `ℝ`, congruence
invariance gives `T.inertia = Y.inertia` and `W.inertia = symJ.inertia`. -/
theorem exists_symm_factorization_of_jordanNormal {p n : ℕ}
    (lam : Fin p → ℝ) (len : Fin p → ℕ) (hsum : ∑ k, len k = n)
    {B : Matrix (Fin n) (Fin n) ℝ} (S : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hconj : S.val * B * S.inv = (jordanNormalMatrix len lam hsum : Matrix (Fin n) (Fin n) ℝ)) :
    let Y := sigmaBlockDiag len hsum (fun k ↦ reversal (len k) ℝ)
    let symJ := sigmaBlockDiag len hsum (fun k ↦ symJordanFactor (len k) (lam k))
    let T := S.inv * Y * S.invᵀ
    let W := S.valᵀ * symJ * S.val
    T.IsSymm ∧ W.IsSymm ∧ B = T * W ∧ T.inertia = Y.inertia ∧ W.inertia = symJ.inertia := by
  intro Y symJ T W
  obtain ⟨hY, hsymJ, _, hmul⟩ := jordanNormalMatrix_eq_symm_mul_symm lam len hsum
  have hS_det : IsUnit S.val.det := (Matrix.isUnit_iff_isUnit_det S.val).mp S.isUnit
  have hSt_det : IsUnit (S.valᵀ).det := by simpa using hS_det
  have hSinv_det : IsUnit S.inv.det := (Matrix.isUnit_iff_isUnit_det S.inv).mp S⁻¹.isUnit
  refine ⟨?_, ?_, ?_, Matrix.inertia_congr hSinv_det Y, ?_⟩
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hY.eq, ← mul_assoc]
  · rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hsymJ.eq, ← mul_assoc]
  · calc
      B = S.inv * (S.val * B * S.inv) * S.val := by simp [mul_assoc]
      _ = S.inv * (Y * symJ) * S.val := by rw [hconj, hmul]
      _ = S.inv * Y * (S.val * S.inv)ᵀ * symJ * S.val := by simp [mul_assoc]
      _ = S.inv * Y * (S.invᵀ * S.valᵀ) * symJ * S.val := by rw [transpose_mul]
      _ = T * W := by simp [T, W, mul_assoc]
  · have hW_eq : S.valᵀ * symJ * (S.valᵀ)ᵀ = W := by simp [W]
    rw [← hW_eq]
    exact Matrix.inertia_congr hSt_det symJ

/-! ### 2. Exact Inertias of Reversal and Symmetric Jordan Factors -/

/-- The `l × l` real reversal matrix `Matrix.reversal l ℝ` has inertia
`((l + 1) / 2, l / 2, 0)`. -/
theorem inertia_reversal_eq (l : ℕ) :
    (reversal l ℝ).inertia = ((l + 1) / 2, l / 2, 0) := by
  obtain ⟨hIn, _⟩ := (isSymm_reversal l ℝ).inertia_eq_of_isUnit isUnit_reversal
  rw [hIn, sigPos_reversal, sigNeg_reversal]

private def symJordanPencil (l : ℕ) (lam t : ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) + (j : ℕ) + 1 = l then lam
    else if (i : ℕ) + (j : ℕ) = l then t
    else 0

private lemma symJordanPencil_apply (l : ℕ) (lam t : ℝ) (i j : Fin l) :
    symJordanPencil l lam t i j =
      if (i : ℕ) + (j : ℕ) + 1 = l then lam
      else if (i : ℕ) + (j : ℕ) = l then t
      else 0 :=
  rfl

private lemma symJordanPencil_one (l : ℕ) (lam : ℝ) :
    symJordanPencil l lam 1 = symJordanFactor l lam := by
  ext i j
  rw [symJordanPencil_apply, symJordanFactor_apply]

private lemma symJordanPencil_zero (l : ℕ) (lam : ℝ) :
    symJordanPencil l lam 0 = lam • reversal l ℝ := by
  ext i j
  simp only [symJordanPencil_apply, Matrix.smul_apply, reversal_apply, smul_eq_mul,
    Fin.ext_iff, Fin.val_rev]
  have hi : (i : ℕ) < l := i.isLt
  have hiff : l - ((i : ℕ) + 1) = (j : ℕ) ↔ (i : ℕ) + (j : ℕ) + 1 = l := by omega
  simp only [hiff]
  split_ifs <;> simp

private lemma continuous_symJordanPencil (l : ℕ) (lam : ℝ) :
    Continuous (symJordanPencil l lam) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun t : ℝ ↦
    if (i : ℕ) + (j : ℕ) + 1 = l then lam
    else if (i : ℕ) + (j : ℕ) = l then t
    else 0
  split_ifs <;> continuity

private lemma isSymm_symJordanPencil (l : ℕ) (lam t : ℝ) :
    (symJordanPencil l lam t).IsSymm := by
  ext i j
  simp [symJordanPencil_apply, add_comm]

private lemma isUnit_symJordanPencil (l : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    IsUnit (symJordanPencil l lam t) := by
  let U : Matrix (Fin l) (Fin l) ℝ := reversal l ℝ * symJordanPencil l lam t
  have hU_tri : U.BlockTriangular id := by
    intro i j hij
    change (reversal l ℝ * symJordanPencil l lam t) i j = 0
    rw [reversal_mul_apply, symJordanPencil_apply, Fin.val_rev i]
    have hi : (i : ℕ) < l := i.isLt
    have hij' : (j : ℕ) < (i : ℕ) := hij
    have c1 : l - ((i : ℕ) + 1) + (j : ℕ) + 1 ≠ l := by omega
    have c2 : l - ((i : ℕ) + 1) + (j : ℕ) ≠ l := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h c1, ite_eq_right_iff.mpr fun h ↦ absurd h c2]
  have hU_diag : ∀ i : Fin l, U i i = lam := by
    intro i
    change (reversal l ℝ * symJordanPencil l lam t) i i = lam
    rw [reversal_mul_apply, symJordanPencil_apply, Fin.val_rev i]
    have hi : (i : ℕ) < l := i.isLt
    have c1 : l - ((i : ℕ) + 1) + (i : ℕ) + 1 = l := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd c1 h]
  have hU_det : U.det = lam ^ l := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [hU_diag]
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, hU_det, isUnit_iff_ne_zero]
    exact pow_ne_zero l hlam
  have hfac : symJordanPencil l lam t = reversal l ℝ * U := by
    dsimp only [U]
    rw [← mul_assoc, reversal_mul_self, one_mul]
  rw [hfac]
  exact isUnit_reversal.mul hU_unit

/-- For `0 < lam`, the symmetric Jordan factor `Matrix.symJordanFactor l lam` has inertia
`((l + 1) / 2, l / 2, 0)`, matching `Matrix.reversal l ℝ`. -/
theorem inertia_symJordanFactor_of_pos {l : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    (symJordanFactor l lam).inertia = ((l + 1) / 2, l / 2, 0) := by
  have hhom : (symJordanPencil l lam 0).inertia = (symJordanPencil l lam 1).inertia :=
    Matrix.IsSymm.inertia_eq_of_forall_isUnit (continuous_symJordanPencil l lam)
      fun t _ ↦ ⟨isSymm_symJordanPencil l lam t, isUnit_symJordanPencil l hlam.ne' t⟩
  rw [symJordanPencil_one, symJordanPencil_zero, Matrix.inertia_smul_of_pos hlam,
    inertia_reversal_eq] at hhom
  exact hhom.symm

/-- For `lam < 0`, the symmetric Jordan factor `Matrix.symJordanFactor l lam` has inertia
`(l / 2, (l + 1) / 2, 0)`. -/
theorem inertia_symJordanFactor_of_neg {l : ℕ} {lam : ℝ} (hlam : lam < 0) :
    (symJordanFactor l lam).inertia = (l / 2, (l + 1) / 2, 0) := by
  have hhom : (symJordanPencil l lam 0).inertia = (symJordanPencil l lam 1).inertia :=
    Matrix.IsSymm.inertia_eq_of_forall_isUnit (continuous_symJordanPencil l lam)
      fun t _ ↦ ⟨isSymm_symJordanPencil l lam t, isUnit_symJordanPencil l hlam.ne t⟩
  rw [symJordanPencil_one, symJordanPencil_zero, Matrix.inertia_smul_of_neg hlam,
    inertia_reversal_eq] at hhom
  exact hhom.symm

/-! ### 3. Complex-Jordan Block Factorization, Inertia, and Real Jordan Factorization -/

/-- Explicit `2 × 2` real factorization of a complex-conjugate eigenvalue block:
`!![a, -b; b, a] = !![0, 1; 1, 0] * !![b, a; a, -b]`. -/
theorem realComplexBlock_eq_reversal_mul_sym (a b : ℝ) :
    (!![a, -b; b, a] : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 0] * !![b, a; a, -b] := by
  rw [← realComplexBlock_eq_of, ← symComplexBlock_eq_of,
    ← reversal_two_mul_symComplexBlock a b]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Whenever `a ^ 2 + b ^ 2 ≠ 0`, both `!![(0 : ℝ), 1; 1, 0]` and `!![b, a; a, -b]` have inertia
`(1, 1, 0)`. -/
theorem inertia_symComplexBlock_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (!![(0 : ℝ), 1; 1, 0]).inertia = (1, 1, 0) ∧
      (!![b, a; a, -b]).inertia = (1, 1, 0) := by
  have hrev2 : (!![(0 : ℝ), 1; 1, 0]) = reversal 2 ℝ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hrev_in : (!![(0 : ℝ), 1; 1, 0]).inertia = (1, 1, 0) := by
    rw [hrev2, inertia_reversal_eq 2]
  have hunit : IsUnit (symComplexBlock a b) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_symComplexBlock, isUnit_iff_ne_zero]
    exact neg_ne_zero.mpr h
  obtain ⟨hIn, _⟩ := (isSymm_symComplexBlock a b).inertia_eq_of_isUnit hunit
  rw [sigPos_symComplexBlock h, sigNeg_symComplexBlock h, symComplexBlock_eq_of] at hIn
  exact ⟨hrev_in, hIn⟩

private def symComplexJordanPencil (l : ℕ) (a b t : ℝ) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) + (j : ℕ) + 1 = 2 * l then a
    else if (i : ℕ) % 2 = 1 ∧ (i : ℕ) + (j : ℕ) = 2 * l then -b
    else if (i : ℕ) % 2 = 0 ∧ (i : ℕ) + (j : ℕ) + 2 = 2 * l then b
    else if (i : ℕ) + (j : ℕ) = 2 * l + 1 then t
    else 0

private lemma symComplexJordanPencil_apply (l : ℕ) (a b t : ℝ) (i j : Fin (2 * l)) :
    symComplexJordanPencil l a b t i j =
      if (i : ℕ) + (j : ℕ) + 1 = 2 * l then a
      else if (i : ℕ) % 2 = 1 ∧ (i : ℕ) + (j : ℕ) = 2 * l then -b
      else if (i : ℕ) % 2 = 0 ∧ (i : ℕ) + (j : ℕ) + 2 = 2 * l then b
      else if (i : ℕ) + (j : ℕ) = 2 * l + 1 then t
      else 0 :=
  rfl

private lemma symComplexJordanPencil_one (l : ℕ) (a b : ℝ) :
    symComplexJordanPencil l a b 1 = symComplexJordanFactor l a b := by
  ext i j
  rw [symComplexJordanPencil_apply, symComplexJordanFactor_apply]

private lemma continuous_symComplexJordanPencil (l : ℕ) (a b : ℝ) :
    Continuous (symComplexJordanPencil l a b) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun t : ℝ ↦
    if (i : ℕ) + (j : ℕ) + 1 = 2 * l then a
    else if (i : ℕ) % 2 = 1 ∧ (i : ℕ) + (j : ℕ) = 2 * l then -b
    else if (i : ℕ) % 2 = 0 ∧ (i : ℕ) + (j : ℕ) + 2 = 2 * l then b
    else if (i : ℕ) + (j : ℕ) = 2 * l + 1 then t
    else 0
  split_ifs <;> continuity

private lemma isSymm_symComplexJordanPencil (l : ℕ) (a b t : ℝ) :
    (symComplexJordanPencil l a b t).IsSymm := by
  ext i j
  rw [transpose_apply, symComplexJordanPencil_apply, symComplexJordanPencil_apply]
  have h1 : (j : ℕ) + (i : ℕ) + 1 = 2 * l ↔ (i : ℕ) + (j : ℕ) + 1 = 2 * l := by omega
  have h2 : (j : ℕ) % 2 = 1 ∧ (j : ℕ) + (i : ℕ) = 2 * l ↔
      (i : ℕ) % 2 = 1 ∧ (i : ℕ) + (j : ℕ) = 2 * l := by omega
  have h3 : (j : ℕ) % 2 = 0 ∧ (j : ℕ) + (i : ℕ) + 2 = 2 * l ↔
      (i : ℕ) % 2 = 0 ∧ (i : ℕ) + (j : ℕ) + 2 = 2 * l := by omega
  have h4 : (j : ℕ) + (i : ℕ) = 2 * l + 1 ↔ (i : ℕ) + (j : ℕ) = 2 * l + 1 := by omega
  simp only [h1, h2, h3, h4]

private lemma isUnit_symComplexJordanPencil (l : ℕ) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) (t : ℝ) :
    IsUnit (symComplexJordanPencil l a b t) := by
  let V : Matrix (Fin (2 * l)) (Fin (2 * l)) ℝ :=
    reversal (2 * l) ℝ * symComplexJordanPencil l a b t
  have hV_entry : ∀ i j : Fin (2 * l),
      V i j =
        if i = j then a
        else if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then -b
        else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 then b
        else if (j : ℕ) = (i : ℕ) + 2 then t
        else 0 := by
    intro i j
    change (reversal (2 * l) ℝ * symComplexJordanPencil l a b t) i j = _
    rw [reversal_mul_apply, symComplexJordanPencil_apply, Fin.val_rev i]
    have hi : (i : ℕ) < 2 * l := i.isLt
    have h1 : 2 * l - ((i : ℕ) + 1) + (j : ℕ) + 1 = 2 * l ↔ i = j := by
      rw [Fin.ext_iff]
      omega
    have h2 : (2 * l - ((i : ℕ) + 1)) % 2 = 1 ∧
        2 * l - ((i : ℕ) + 1) + (j : ℕ) = 2 * l ↔
        (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 := by
      omega
    have h3 : (2 * l - ((i : ℕ) + 1)) % 2 = 0 ∧
        2 * l - ((i : ℕ) + 1) + (j : ℕ) + 2 = 2 * l ↔
        (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 := by
      omega
    have h4 : 2 * l - ((i : ℕ) + 1) + (j : ℕ) = 2 * l + 1 ↔ (j : ℕ) = (i : ℕ) + 2 := by
      omega
    simp only [h1, h2, h3, h4]
  have hV_tri : V.BlockTriangular (fun i : Fin (2 * l) ↦ (i : ℕ) / 2) := by
    intro i j hij
    rw [hV_entry]
    have hij' : (j : ℕ) / 2 < (i : ℕ) / 2 := hij
    have c1 : i ≠ j := fun heq ↦ Nat.lt_irrefl _ (heq ▸ hij')
    have c2 : ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1) := by omega
    have c3 : ¬ ((j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1) := by omega
    have c4 : (j : ℕ) ≠ (i : ℕ) + 2 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h c1,
      ite_eq_right_iff.mpr fun h ↦ absurd h c2,
      ite_eq_right_iff.mpr fun h ↦ absurd h c3,
      ite_eq_right_iff.mpr fun h ↦ absurd h c4]
  let bidx : Fin (2 * l) → Fin l := fun i ↦ ⟨(i : ℕ) / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  have hV_tri' : V.BlockTriangular bidx := fun i j hij ↦ hV_tri hij
  let fib : ∀ k : Fin l, Fin 2 ≃ {i : Fin (2 * l) // bidx i = k} := fun k ↦
    { toFun := fun r ↦
        ⟨⟨2 * (k : ℕ) + (r : ℕ), by omega⟩, Fin.ext (by simp [bidx]; omega)⟩
      invFun := fun i ↦ ⟨(i.1 : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
      left_inv := fun r ↦ by ext; simp; omega
      right_inv := fun i ↦ by
        ext
        have hi : (i.1 : ℕ) / 2 = (k : ℕ) := congrArg Fin.val i.2
        simp
        omega }
  have hV_det : V.det = (a ^ 2 + b ^ 2) ^ l := by
    rw [hV_tri'.det_fintype]
    have hblk : ∀ k : Fin l, (V.toSquareBlock bidx k).det = a ^ 2 + b ^ 2 := by
      intro k
      rw [← Matrix.det_reindex_self (fib k).symm, ← det_realComplexBlock a b]
      congr 1
      ext r s
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
        Matrix.of_apply, Equiv.symm_symm, hV_entry, fib, Equiv.coe_fn_mk,
        realComplexBlock_apply]
      fin_cases r <;> fin_cases s <;> dsimp only
      · simp
      · have hne : (⟨2 * (k : ℕ) + 0, by omega⟩ : Fin (2 * l)) ≠
            ⟨2 * (k : ℕ) + 1, by omega⟩ := fun heq ↦ by
          have hv := congrArg Fin.val heq
          simp at hv
        have hev : (2 * (k : ℕ) + 0) % 2 = 0 ∧ 2 * (k : ℕ) + 1 = 2 * (k : ℕ) + 0 + 1 := by
          omega
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne,
          ite_eq_left_iff.mpr fun heq ↦ absurd hev heq]
        simp
      · have hne : (⟨2 * (k : ℕ) + 1, by omega⟩ : Fin (2 * l)) ≠
            ⟨2 * (k : ℕ) + 0, by omega⟩ := fun heq ↦ by
          have hv := congrArg Fin.val heq
          simp at hv
        have hnot : ¬ ((2 * (k : ℕ) + 1) % 2 = 0 ∧
            2 * (k : ℕ) + 0 = 2 * (k : ℕ) + 1 + 1) := by
          omega
        have hev : (2 * (k : ℕ) + 0) % 2 = 0 ∧ 2 * (k : ℕ) + 1 = 2 * (k : ℕ) + 0 + 1 := by
          omega
        rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne,
          ite_eq_right_iff.mpr fun heq ↦ absurd heq hnot,
          ite_eq_left_iff.mpr fun heq ↦ absurd hev heq]
        simp
      · simp
    simp [hblk]
  have hV_unit : IsUnit V := by
    rw [Matrix.isUnit_iff_isUnit_det, hV_det, isUnit_iff_ne_zero]
    exact pow_ne_zero l h
  have hfac : symComplexJordanPencil l a b t = reversal (2 * l) ℝ * V := by
    dsimp only [V]
    rw [← mul_assoc, reversal_mul_self, one_mul]
  rw [hfac]
  exact isUnit_reversal.mul hV_unit

private def complexPencilSplitEquiv (l : ℕ) :
    (Fin 2 ⊕ Fin 2) ⊕ Fin (2 * l) ≃ Fin (2 * (l + 2)) where
  toFun
    | Sum.inl (Sum.inl r) => ⟨(r : ℕ), by omega⟩
    | Sum.inl (Sum.inr s) => ⟨2 * l + 2 + (s : ℕ), by omega⟩
    | Sum.inr k => ⟨(k : ℕ) + 2, by omega⟩
  invFun i :=
    if h1 : (i : ℕ) < 2 then Sum.inl (Sum.inl ⟨(i : ℕ), h1⟩)
    else if h2 : 2 * l + 2 ≤ (i : ℕ) then
      Sum.inl (Sum.inr ⟨(i : ℕ) - (2 * l + 2), by omega⟩)
    else Sum.inr ⟨(i : ℕ) - 2, by omega⟩
  left_inv x := by
    rcases x with (r | s) | k
    · fin_cases r <;> rfl
    · dsimp only
      have h1 : ¬ (2 * l + 2 + (s : ℕ) < 2) := by omega
      have h2 : 2 * l + 2 ≤ 2 * l + 2 + (s : ℕ) := by omega
      rw [dite_eq_right h1, dite_eq_left h2]
      exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by simp))
    · dsimp only
      have h1 : ¬ ((k : ℕ) + 2 < 2) := by omega
      have h2 : ¬ (2 * l + 2 ≤ (k : ℕ) + 2) := by have := k.isLt; omega
      rw [dite_eq_right h1, dite_eq_right h2]
      exact congrArg Sum.inr (Fin.ext (by simp))
  right_inv i := by
    dsimp only
    split_ifs <;> ext <;> simp <;> omega

private lemma symComplexJordanPencil_zero_of_ne (m : ℕ) (a b : ℝ) {u v : ℕ}
    (h1 : u + v + 1 ≠ 2 * m)
    (h2 : ¬ (u % 2 = 1 ∧ u + v = 2 * m))
    (h3 : ¬ (u % 2 = 0 ∧ u + v + 2 = 2 * m)) :
    (if u + v + 1 = 2 * m then a
     else if u % 2 = 1 ∧ u + v = 2 * m then -b
     else if u % 2 = 0 ∧ u + v + 2 = 2 * m then b
     else if u + v = 2 * m + 1 then (0 : ℝ)
     else 0) = 0 := by
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd h h2,
    ite_eq_right_iff.mpr fun h ↦ absurd h h3, ite_self]

private lemma symComplexJordanPencil_zero_antidiag (l : ℕ) (a b : ℝ) (r s : Fin 2) :
    (if (r : ℕ) + (2 * l + 2 + (s : ℕ)) + 1 = 2 * (l + 2) then a
     else if (r : ℕ) % 2 = 1 ∧ (r : ℕ) + (2 * l + 2 + (s : ℕ)) = 2 * (l + 2) then -b
     else if (r : ℕ) % 2 = 0 ∧ (r : ℕ) + (2 * l + 2 + (s : ℕ)) + 2 = 2 * (l + 2) then b
     else if (r : ℕ) + (2 * l + 2 + (s : ℕ)) = 2 * (l + 2) + 1 then (0 : ℝ)
     else 0) = symComplexBlock a b r s := by
  have c1 : (r : ℕ) + (2 * l + 2 + (s : ℕ)) + 1 = 2 * (l + 2) ↔
      (r : ℕ) + (s : ℕ) = 1 := by omega
  have c2 : (r : ℕ) % 2 = 1 ∧ (r : ℕ) + (2 * l + 2 + (s : ℕ)) = 2 * (l + 2) ↔
      (r : ℕ) = 1 ∧ (s : ℕ) = 1 := by omega
  have c3 : (r : ℕ) % 2 = 0 ∧ (r : ℕ) + (2 * l + 2 + (s : ℕ)) + 2 = 2 * (l + 2) ↔
      (r : ℕ) = 0 ∧ (s : ℕ) = 0 := by omega
  rw [ite_self]
  simp only [c1, c2, c3]
  fin_cases r <;> fin_cases s <;> simp

private lemma symComplexJordanPencil_zero_antidiag' (l : ℕ) (a b : ℝ) (s r : Fin 2) :
    (if 2 * l + 2 + (s : ℕ) + (r : ℕ) + 1 = 2 * (l + 2) then a
     else if (2 * l + 2 + (s : ℕ)) % 2 = 1 ∧
         2 * l + 2 + (s : ℕ) + (r : ℕ) = 2 * (l + 2) then -b
     else if (2 * l + 2 + (s : ℕ)) % 2 = 0 ∧
         2 * l + 2 + (s : ℕ) + (r : ℕ) + 2 = 2 * (l + 2) then b
     else if 2 * l + 2 + (s : ℕ) + (r : ℕ) = 2 * (l + 2) + 1 then (0 : ℝ)
     else 0) = symComplexBlock a b s r := by
  have c1 : 2 * l + 2 + (s : ℕ) + (r : ℕ) + 1 = 2 * (l + 2) ↔
      (s : ℕ) + (r : ℕ) = 1 := by omega
  have c2 : (2 * l + 2 + (s : ℕ)) % 2 = 1 ∧
      2 * l + 2 + (s : ℕ) + (r : ℕ) = 2 * (l + 2) ↔
      (s : ℕ) = 1 ∧ (r : ℕ) = 1 := by omega
  have c3 : (2 * l + 2 + (s : ℕ)) % 2 = 0 ∧
      2 * l + 2 + (s : ℕ) + (r : ℕ) + 2 = 2 * (l + 2) ↔
      (s : ℕ) = 0 ∧ (r : ℕ) = 0 := by omega
  rw [ite_self]
  simp only [c1, c2, c3]
  fin_cases s <;> fin_cases r <;> simp

private lemma symComplexJordanPencil_zero_reindex_split (l : ℕ) (a b : ℝ) :
    (symComplexJordanPencil (l + 2) a b 0).reindex
        (complexPencilSplitEquiv l).symm (complexPencilSplitEquiv l).symm =
      Matrix.fromBlocks
        (Matrix.fromBlocks 0 (symComplexBlock a b) (symComplexBlock a b) 0)
        0 0 (symComplexJordanPencil l a b 0) := by
  ext x y
  rcases x with (r₁ | s₁) | k₁ <;> rcases y with (r₂ | s₂) | k₂
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, symComplexJordanPencil_apply]
    dsimp only [complexPencilSplitEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
    exact symComplexJordanPencil_zero_of_ne (l + 2) a b (by omega) (by omega) (by omega)
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, symComplexJordanPencil_apply]
    dsimp only [complexPencilSplitEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    exact symComplexJordanPencil_zero_antidiag l a b r₁ s₂
  · have hk := k₂.isLt
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, symComplexJordanPencil_apply]
    dsimp only [complexPencilSplitEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact symComplexJordanPencil_zero_of_ne (l + 2) a b (by omega) (by omega) (by omega)
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, symComplexJordanPencil_apply]
    dsimp only [complexPencilSplitEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁]
    exact symComplexJordanPencil_zero_antidiag' l a b s₁ r₂
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, symComplexJordanPencil_apply]
    dsimp only [complexPencilSplitEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    exact symComplexJordanPencil_zero_of_ne (l + 2) a b (by omega) (by omega) (by omega)
  · have hk := k₂.isLt
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, symComplexJordanPencil_apply]
    dsimp only [complexPencilSplitEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact symComplexJordanPencil_zero_of_ne (l + 2) a b (by omega) (by omega) (by omega)
  · have hk := k₁.isLt
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, symComplexJordanPencil_apply]
    dsimp only [complexPencilSplitEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact symComplexJordanPencil_zero_of_ne (l + 2) a b (by omega) (by omega) (by omega)
  · have hk := k₁.isLt
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, symComplexJordanPencil_apply]
    dsimp only [complexPencilSplitEquiv, Equiv.symm_symm, Equiv.coe_fn_mk,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact symComplexJordanPencil_zero_of_ne (l + 2) a b (by omega) (by omega) (by omega)
  · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, complexPencilSplitEquiv,
      Equiv.symm_symm, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂]
    rw [symComplexJordanPencil_apply, symComplexJordanPencil_apply]
    have h1 : (k₁ : ℕ) + 2 + ((k₂ : ℕ) + 2) + 1 = 2 * (l + 2) ↔
        (k₁ : ℕ) + (k₂ : ℕ) + 1 = 2 * l := by omega
    have h2 : ((k₁ : ℕ) + 2) % 2 = 1 ∧ (k₁ : ℕ) + 2 + ((k₂ : ℕ) + 2) = 2 * (l + 2) ↔
        (k₁ : ℕ) % 2 = 1 ∧ (k₁ : ℕ) + (k₂ : ℕ) = 2 * l := by omega
    have h3 : ((k₁ : ℕ) + 2) % 2 = 0 ∧ (k₁ : ℕ) + 2 + ((k₂ : ℕ) + 2) + 2 = 2 * (l + 2) ↔
        (k₁ : ℕ) % 2 = 0 ∧ (k₁ : ℕ) + (k₂ : ℕ) + 2 = 2 * l := by omega
    simp only [h1, h2, h3, ite_self]

private lemma inertia_antidiag_symComplexBlock {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (symComplexBlock a b)
      (symComplexBlock a b) 0).inertia = (2, 2, 0) := by
  let C := symComplexBlock a b
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks I₂ I₂ I₂ (-I₂)
  have hP_det : P.det = 4 := by
    let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks I₂ (-I₂) 0 I₂
    have hPQ : P * Q = Matrix.fromBlocks I₂ 0 I₂ ((-2 : ℝ) • I₂) := by
      dsimp only [P, Q, I₂]
      rw [Matrix.fromBlocks_multiply]
      ext x y
      rcases x with i | i <;> rcases y with j | j <;>
        simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      ring
    have hQ_det : Q.det = 1 := by
      dsimp only [Q, I₂]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    have hPQ_det : (P * Q).det = 4 := by
      rw [hPQ, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_smul,
        Matrix.det_one]
      change (-2 : ℝ) ^ 2 * 1 = 4
      norm_num
    rw [Matrix.det_mul, hQ_det, mul_one] at hPQ_det
    exact hPQ_det
  have hP_unit : IsUnit P.det := by
    rw [hP_det, isUnit_iff_ne_zero]
    norm_num
  have hcongr :
      P * Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) C C 0 * Pᵀ =
        Matrix.fromBlocks ((2 : ℝ) • C) 0 0 ((-2 : ℝ) • C) := by
    have hPT : Pᵀ = Matrix.fromBlocks I₂ I₂ I₂ (-I₂) := by
      dsimp only [P, I₂]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg,
        Matrix.transpose_one]
    rw [hPT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hC_sym : C.IsSymm := isSymm_symComplexBlock a b
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [I₂, C, symComplexBlock_apply] <;> ring
  have hC_in : C.inertia = (1, 1, 0) := by
    obtain ⟨_, h2⟩ := inertia_symComplexBlock_eq h
    simpa [C, symComplexBlock_eq_of] using h2
  have h2C : ((2 : ℝ) • C).inertia = (1, 1, 0) := by
    rw [Matrix.inertia_smul_of_pos (by norm_num), hC_in]
  have hn2C : ((-2 : ℝ) • C).inertia = (1, 1, 0) := by
    rw [Matrix.inertia_smul_of_neg (by norm_num), hC_in]
  have hin := Matrix.inertia_congr hP_unit
    (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) C C 0)
  rw [hcongr, Matrix.inertia_fromBlocks_zero, h2C, hn2C] at hin
  exact hin.symm

/-- For every `l : ℕ` and `a, b : ℝ` with `a ^ 2 + b ^ 2 ≠ 0`, the `2l × 2l` symmetric
complex-Jordan factor `Matrix.symComplexJordanFactor l a b` has inertia `(l, l, 0)`. -/
theorem inertia_symComplexJordanFactor_eq (l : ℕ) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (symComplexJordanFactor l a b).inertia = (l, l, 0) := by
  have hhom : (symComplexJordanPencil l a b 0).inertia =
      (symComplexJordanPencil l a b 1).inertia :=
    Matrix.IsSymm.inertia_eq_of_forall_isUnit (continuous_symComplexJordanPencil l a b)
      fun t _ ↦ ⟨isSymm_symComplexJordanPencil l a b t, isUnit_symComplexJordanPencil l h t⟩
  rw [symComplexJordanPencil_one] at hhom
  rw [← hhom]
  suffices h0 : ∀ n : ℕ, (symComplexJordanPencil n a b 0).inertia = (n, n, 0) from h0 l
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h1 : symComplexJordanPencil 1 a b 0 = symComplexBlock a b := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [symComplexJordanPencil_apply]
    obtain ⟨_, h2⟩ := inertia_symComplexBlock_eq h
    rw [← symComplexBlock_eq_of, ← h1] at h2
    exact h2
  | more m ih =>
    have heq :
        ((symComplexJordanPencil (m + 2) a b 0).reindex
            (complexPencilSplitEquiv m).symm
            (complexPencilSplitEquiv m).symm).toQuadraticForm'.Equivalent
          (symComplexJordanPencil (m + 2) a b 0).toQuadraticForm' :=
      ⟨Matrix.isometryEquivReindex (complexPencilSplitEquiv m).symm
        (symComplexJordanPencil (m + 2) a b 0)⟩
    rw [← Matrix.inertia_eq_of_equivalent heq, symComplexJordanPencil_zero_reindex_split,
      Matrix.inertia_fromBlocks_zero, inertia_antidiag_symComplexBlock h, ih]
    simp [Nat.add_comm]

/-- Every real square matrix `B : Matrix (Fin m) (Fin m) ℝ` can be expressed as `B = T * W` with
`T` and `W` real symmetric matrices. -/
theorem exists_real_symm_factorization {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    ∃ T W : Matrix (Fin m) (Fin m) ℝ, T.IsSymm ∧ W.IsSymm ∧ B = T * W := by
  obtain ⟨T, W, hT, hW, hTW⟩ := Matrix.exists_isSymm_mul_isSymm_of_realJordan B
  exact ⟨T, W, hT, hW, hTW.symm⟩

/-- Exact inertia of an elementary real Jordan block's right symmetric factor over `ℝ` when
the block is invertible and proper. -/
noncomputable def realJordanBlockRightInertia : Matrix.RealJordanBlock → ℕ × ℕ × ℕ
  | .real r lam => if 0 < lam then ((r + 1) / 2, r / 2, 0) else (r / 2, (r + 1) / 2, 0)
  | .complexPair l _ _ => (l, l, 0)

/-- Exact inertia of an elementary real Jordan block's left reversal factor over `ℝ`. -/
def realJordanBlockLeftInertia (s : Matrix.RealJordanBlock) : ℕ × ℕ × ℕ :=
  ((s.dim + 1) / 2, s.dim / 2, 0)

private lemma inertia_realJordanBlock_factors {s : Matrix.RealJordanBlock}
    (hunit : IsUnit s.toMatrix) (hproper : s.IsProper) :
    s.leftFactor.inertia = realJordanBlockLeftInertia s ∧
      s.rightFactor.inertia = realJordanBlockRightInertia s := by
  refine ⟨inertia_reversal_eq s.dim, ?_⟩
  cases s with
  | real r lam =>
    have hdet : IsUnit (upperJordanBlock r lam).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [det_upperJordanBlock, isUnit_pow_iff hproper.ne', isUnit_iff_ne_zero] at hdet
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · have hnot : ¬ (0 < lam) := not_lt_of_gt hneg
      change (symJordanFactor r lam).inertia =
        realJordanBlockRightInertia (RealJordanBlock.real r lam)
      rw [realJordanBlockRightInertia, ite_eq_right hnot]
      exact inertia_symJordanFactor_of_neg hneg
    · change (symJordanFactor r lam).inertia =
        realJordanBlockRightInertia (RealJordanBlock.real r lam)
      rw [realJordanBlockRightInertia, ite_eq_left hpos]
      exact inertia_symJordanFactor_of_pos hpos
  | complexPair l a b =>
    have hpos : a ^ 2 + b ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_pos hproper.2)).ne'
    change (symComplexJordanFactor l a b).inertia =
      realJordanBlockRightInertia (RealJordanBlock.complexPair l a b)
    rw [realJordanBlockRightInertia]
    exact inertia_symComplexJordanFactor_eq l hpos

private lemma isUnit_block_of_isUnit_realJordanMatrix {p m : ℕ}
    (specs : Fin p → Matrix.RealJordanBlock) (hsum : ∑ k, (specs k).dim = m)
    (hJ_unit : IsUnit (realJordanMatrix specs hsum)) (k : Fin p) :
    IsUnit (specs k).toMatrix := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  have hdetB : IsUnit (blockDiagonal' (fun k ↦ (specs k).toMatrix)).det := by
    rw [← Matrix.det_reindex_self e]
    rw [realJordanMatrix_def] at hJ_unit
    exact (Matrix.isUnit_iff_isUnit_det _).mp hJ_unit
  have hdet_prod : IsUnit (∏ i : Fin p, ((specs i).toMatrix).det) := by
    rw [← Matrix.det_blockDiagonal']
    exact hdetB
  rw [isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hdet_prod
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hdet_prod k (Finset.mem_univ k)))

private lemma inertia_congr_sigmaBlockDiag {p m : ℕ} (r : Fin p → ℕ) (hsum : ∑ k, r k = m)
    (M : ∀ k, Matrix (Fin (r k)) (Fin (r k)) ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : IsUnit P.det) :
    (P * sigmaBlockDiag r hsum M * Pᵀ).inertia =
      (∑ k, (M k).inertia.1, ∑ k, (M k).inertia.2.1, ∑ k, (M k).inertia.2.2) := by
  classical
  let e : (k : Fin p) × Fin (r k) ≃ Fin m := finSigmaFinEquiv.trans (finCongr hsum)
  have heq : (sigmaBlockDiag r hsum M).toQuadraticForm'.Equivalent
      (blockDiagonal' M).toQuadraticForm' :=
    ⟨Matrix.isometryEquivReindex e (blockDiagonal' M)⟩
  have h1 : (P * sigmaBlockDiag r hsum M * Pᵀ).inertia = (sigmaBlockDiag r hsum M).inertia :=
    Matrix.inertia_congr hP (sigmaBlockDiag r hsum M)
  have h2 : (sigmaBlockDiag r hsum M).inertia = (blockDiagonal' M).inertia :=
    Matrix.inertia_eq_of_equivalent heq
  have h3 : (blockDiagonal' M).inertia =
      (∑ k, (M k).inertia.1, ∑ k, (M k).inertia.2.1, ∑ k, (M k).inertia.2.2) :=
    Matrix.inertia_blockDiagonal' M
  rw [h1, h2, h3]

/-- **Real Jordan symmetric factorization with exact inertia**: every invertible real matrix
`B : Matrix (Fin m) (Fin m) ℝ` admits a real invertible similarity `S` to a proper real Jordan
normal form `J` and a real symmetric factorization `B = T * W` whose factors `T` and `W` have
inertias equal to the blockwise sums of the elementary reversal and symmetric Hankel inertias. -/
theorem exists_real_symm_factorization_with_inertia {m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : IsUnit B) :
    ∃ (p : ℕ) (specs : Fin p → Matrix.RealJordanBlock) (hsum : ∑ k, (specs k).dim = m)
      (S : (Matrix (Fin m) (Fin m) ℝ)ˣ) (T W : Matrix (Fin m) (Fin m) ℝ),
      (∀ k, (specs k).IsProper) ∧
      S.val * B * S.inv = realJordanMatrix specs hsum ∧
      T.IsSymm ∧ W.IsSymm ∧ B = T * W ∧
      T.inertia =
        (∑ k, (realJordanBlockLeftInertia (specs k)).1,
         ∑ k, (realJordanBlockLeftInertia (specs k)).2.1, 0) ∧
      W.inertia =
        (∑ k, (realJordanBlockRightInertia (specs k)).1,
         ∑ k, (realJordanBlockRightInertia (specs k)).2.1, 0) := by
  obtain ⟨p, specs, hsum, hproper, ⟨S, hconj⟩⟩ := Matrix.exists_isSimilar_realJordanMatrix B
  let r : Fin p → ℕ := fun k ↦ (specs k).dim
  let Y : Matrix (Fin m) (Fin m) ℝ := sigmaBlockDiag r hsum (fun k ↦ (specs k).leftFactor)
  let symJ : Matrix (Fin m) (Fin m) ℝ := sigmaBlockDiag r hsum (fun k ↦ (specs k).rightFactor)
  let T : Matrix (Fin m) (Fin m) ℝ := S.inv * Y * S.invᵀ
  let W : Matrix (Fin m) (Fin m) ℝ := S.valᵀ * symJ * S.val
  have hY_sym : Y.IsSymm :=
    isSymm_sigmaBlockDiag_general r hsum fun k ↦ (specs k).isSymm_leftFactor
  have hsymJ_sym : symJ.IsSymm :=
    isSymm_sigmaBlockDiag_general r hsum fun k ↦ (specs k).isSymm_rightFactor
  have hY_mul : Y * symJ = realJordanMatrix specs hsum := by
    dsimp only [Y, symJ]
    rw [← sigmaBlockDiag_mul, realJordanMatrix_def]
    exact congrArg (sigmaBlockDiag r hsum)
      (funext fun k ↦ (specs k).leftFactor_mul_rightFactor)
  have hJ_unit : IsUnit (realJordanMatrix specs hsum) := by
    rw [← hconj]
    exact (S.isUnit.mul hB).mul S⁻¹.isUnit
  have hblk_unit : ∀ k : Fin p, IsUnit (specs k).toMatrix :=
    isUnit_block_of_isUnit_realJordanMatrix specs hsum hJ_unit
  have hS_det : IsUnit S.val.det := (Matrix.isUnit_iff_isUnit_det S.val).mp S.isUnit
  have hSt_det : IsUnit (S.valᵀ).det := by simpa using hS_det
  have hSinv_det : IsUnit S.inv.det := (Matrix.isUnit_iff_isUnit_det S.inv).mp S⁻¹.isUnit
  have hT_sym : T.IsSymm := by
    dsimp only [T]
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hY_sym.eq, mul_assoc]
  have hW_sym : W.IsSymm := by
    dsimp only [W]
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hsymJ_sym.eq, mul_assoc]
  have hBTW : B = T * W := by
    calc
      B = S.inv * (S.val * B * S.inv) * S.val := by simp [mul_assoc]
      _ = S.inv * (Y * symJ) * S.val := by rw [hconj, hY_mul]
      _ = S.inv * Y * (S.val * S.inv)ᵀ * symJ * S.val := by simp [mul_assoc]
      _ = S.inv * Y * (S.invᵀ * S.valᵀ) * symJ * S.val := by rw [transpose_mul]
      _ = T * W := by simp [T, W, mul_assoc]
  have hT_raw : T.inertia =
      (∑ k, ((specs k).leftFactor).inertia.1,
       ∑ k, ((specs k).leftFactor).inertia.2.1,
       ∑ k, ((specs k).leftFactor).inertia.2.2) :=
    inertia_congr_sigmaBlockDiag r hsum (fun k ↦ (specs k).leftFactor) hSinv_det
  have hW_eq : S.valᵀ * symJ * (S.valᵀ)ᵀ = W := by simp [W]
  have hW_raw : W.inertia =
      (∑ k, ((specs k).rightFactor).inertia.1,
       ∑ k, ((specs k).rightFactor).inertia.2.1,
       ∑ k, ((specs k).rightFactor).inertia.2.2) := by
    rw [← hW_eq]
    exact inertia_congr_sigmaBlockDiag r hsum (fun k ↦ (specs k).rightFactor) hSt_det
  have hL : ∀ k, ((specs k).leftFactor).inertia = realJordanBlockLeftInertia (specs k) :=
    fun k ↦ (inertia_realJordanBlock_factors (hblk_unit k) (hproper k)).1
  have hR : ∀ k, ((specs k).rightFactor).inertia = realJordanBlockRightInertia (specs k) :=
    fun k ↦ (inertia_realJordanBlock_factors (hblk_unit k) (hproper k)).2
  have hRz : ∀ k, (realJordanBlockRightInertia (specs k)).2.2 = 0 := by
    intro k
    cases specs k <;> simp [realJordanBlockRightInertia]
    split_ifs <;> rfl
  have hT_in : T.inertia =
      (∑ k, (realJordanBlockLeftInertia (specs k)).1,
       ∑ k, (realJordanBlockLeftInertia (specs k)).2.1, 0) := by
    simpa only [hL, realJordanBlockLeftInertia, Finset.sum_const_zero] using hT_raw
  have hW_in : W.inertia =
      (∑ k, (realJordanBlockRightInertia (specs k)).1,
       ∑ k, (realJordanBlockRightInertia (specs k)).2.1, 0) := by
    simpa only [hR, hRz, Finset.sum_const_zero] using hW_raw
  exact ⟨p, specs, hsum, S, T, W, hproper, hconj, hT_sym, hW_sym, hBTW, hT_in, hW_in⟩

end Papers.arxiv_2503_18501
