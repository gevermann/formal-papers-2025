module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor A. Byzov, Igor A. Pushkarev,
   "Explicit construction of infinite families of strongly regular digraphs with parameters
   $((v+(2^{n+1}-4)t)2^{n-1}, k+(2^n-2)t, t, \lambda, t)$", arXiv:2509.25425,
   https://arxiv.org/abs/2509.25425, DOI: https://doi.org/10.17223/20710410/69/7. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25425.RecurrentSequence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Infinite Families of Strongly Regular Digraphs

This module formalizes the recursive adjacency-matrix sequence $A_n$ and proves the main
theorem of Byzov and Pushkarev (`arXiv:2509.25425`), showing that starting from any
$\mathrm{dsrg}(v, k, t, \lambda, t)$ digraph $G_1$ and step-two compatible coupling matrices
$B_1, C_1$, every member $G_n$ ($n \ge 1$) of the recursive sequence is a strongly regular
digraph with parameters $((v + (2^{n+1} - 4)t) 2^{n-1}, k + (2^n - 2)t, t, \lambda, t)$.

## Main declarations

* `Papers.arxiv_2509_25425.aMat`, `Papers.arxiv_2509_25425.aMat_one`,
  `Papers.arxiv_2509_25425.aMat_succ`,
  `Papers.arxiv_2509_25425.aMat_succ_eq_kroneckerReindex`,
  `Papers.arxiv_2509_25425.aMat_two_eq_aTwoMat`: recursive adjacency-matrix sequence $A_n$,
  its $4 \times 4$ block and $2 \times 2$ `Matrix.kroneckerReindex` representations, and
  identification of $A_2$ with `aTwoMat`.
* `Papers.arxiv_2509_25425.isZeroOneMatrix_aMat`,
  `Papers.arxiv_2509_25425.aMat_diag_eq_zero`,
  `Papers.arxiv_2509_25425.hasConstRowSum_aMat`, `Papers.arxiv_2509_25425.aMat_mul_allOnes`,
  `Papers.arxiv_2509_25425.hasConstRowSum_transpose_aMat`,
  `Papers.arxiv_2509_25425.allOnes_mul_aMat`: $\{0, 1\}$-matrix, zero-diagonal, and constant
  row/column sum $k_n$ invariants (`Matrix.HasConstRowSum`) for $A_n$.
* `Papers.arxiv_2509_25425.aMat_sq_add`,
  `Papers.arxiv_2509_25425.aMat_mul_bMat_add`,
  `Papers.arxiv_2509_25425.cMat_mul_aMat_add`,
  `Papers.arxiv_2509_25425.cMat_mul_bMat_add`: simultaneous inductive proof of the quadratic
  DSRG equation $A_n^2 + (t - \lambda) A_n = t J_{v_n}$ and the three coupling equations for
  $(A_n, B_n, C_n, P_n)$, together with dot-notation wrappers on `IsStep2Compatible`.
* `Papers.arxiv_2509_25425.aMat_isDSRGMatrix`, `Papers.arxiv_2509_25425.dsrgSeq`,
  `Papers.arxiv_2509_25425.dsrgSeq_def`, `Papers.arxiv_2509_25425.dsrgSeq_adj`,
  `Papers.arxiv_2509_25425.dsrgSeq_isDSRGWith`,
  `Papers.arxiv_2509_25425.dsrgSeq_isProperDSRGWith`: matrix and digraph DSRG verification
  for the entire infinite sequence $G_n$ ($n \ge 1$).

## Source correspondence

Formalizes Theorem 1 and Equations `(21)`–`(27)` of `arXiv:2509.25425`.

## Formalization Notes

None.
-/

@[expose] public section

open AssociationScheme
open scoped Matrix Kronecker

namespace Papers.arxiv_2509_25425

/-! ### 1. Private block and Kronecker helpers -/

section Helpers

private theorem vStack_castSize {m₁ m₂ m₁' m₂' n n' : ℕ}
    (hm₁ : m₁ = m₁') (hm₂ : m₂ = m₂') (hn : n = n') {R : Type*}
    (A : Matrix (Fin m₁) (Fin n) R) (B : Matrix (Fin m₂) (Fin n) R) :
    vStack (castSize hm₁ hn A) (castSize hm₂ hn B) =
      castSize (congrArg₂ (· + ·) hm₁ hm₂) hn (vStack A B) := by
  subst hm₁ hm₂ hn
  rfl

private theorem block2x2_castSize {m₁ m₂ m₁' m₂' n₁ n₂ n₁' n₂' : ℕ}
    (hm₁ : m₁ = m₁') (hm₂ : m₂ = m₂') (hn₁ : n₁ = n₁') (hn₂ : n₂ = n₂')
    {R : Type*} (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₁) (Fin n₂) R)
    (C : Matrix (Fin m₂) (Fin n₁) R) (D : Matrix (Fin m₂) (Fin n₂) R) :
    block2x2 (castSize hm₁ hn₁ A) (castSize hm₁ hn₂ B)
        (castSize hm₂ hn₁ C) (castSize hm₂ hn₂ D) =
      castSize (congrArg₂ (· + ·) hm₁ hm₂) (congrArg₂ (· + ·) hn₁ hn₂)
        (block2x2 A B C D) := by
  subst hm₁ hm₂ hn₁ hn₂
  rfl

private theorem block4x4_castSize {v₁ v₂ m₁ m₂ : ℕ} (hv : v₁ = v₂) (hm : m₁ = m₂)
    {R : Type*} [Zero R]
    (A : Matrix (Fin v₁) (Fin v₁) R) (B : Matrix (Fin v₁) (Fin m₁) R)
    (C : Matrix (Fin m₁) (Fin v₁) R) (P : Matrix (Fin m₁) (Fin m₁) R) :
    block4x4 (castSize hv hv A) (castSize hv hm B)
        (castSize hm hv C) (castSize hm hm P) =
      castSize
          (congrArg₂ (· + ·) (congrArg₂ (· + ·) hv hv) (congrArg₂ (· + ·) hm hm))
          (congrArg₂ (· + ·) (congrArg₂ (· + ·) hv hv) (congrArg₂ (· + ·) hm hm))
        (block4x4 A B C P) := by
  subst hv hm
  rfl

private theorem kroneckerReindex_assoc' {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} {R : Type*} [Semigroup R]
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (C : Matrix (Fin m₃) (Fin n₃) R) :
    Matrix.kroneckerReindex (Matrix.kroneckerReindex A B) C =
      castSize (Nat.mul_assoc m₁ m₂ m₃).symm (Nat.mul_assoc n₁ n₂ n₃).symm
        (Matrix.kroneckerReindex A (Matrix.kroneckerReindex B C)) := by
  rw [← kroneckerReindex_assoc, castSize_trans, castSize_rfl]

private theorem isZeroOneMatrix_block4x4 {v m : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin v) (Fin v) R} {B : Matrix (Fin v) (Fin m) R}
    {C : Matrix (Fin m) (Fin v) R} {P : Matrix (Fin m) (Fin m) R}
    (hA : AssociationScheme.IsZeroOneMatrix A) (hB : AssociationScheme.IsZeroOneMatrix B)
    (hC : AssociationScheme.IsZeroOneMatrix C) (hP : AssociationScheme.IsZeroOneMatrix P) :
    AssociationScheme.IsZeroOneMatrix (block4x4 A B C P) := by
  rw [block4x4_eq_block2x2]
  refine isZeroOneMatrix_block2x2 ?_ ?_ ?_ ?_
  · exact isZeroOneMatrix_block2x2 hA (fun _ _ ↦ Or.inl rfl) (fun _ _ ↦ Or.inl rfl) hA
  · exact isZeroOneMatrix_block2x2 hB (fun _ _ ↦ Or.inl rfl) (fun _ _ ↦ Or.inl rfl) hB
  · exact isZeroOneMatrix_block2x2 (fun _ _ ↦ Or.inl rfl) hC hC (fun _ _ ↦ Or.inl rfl)
  · exact isZeroOneMatrix_block2x2 (fun _ _ ↦ Or.inl rfl) hP hP (fun _ _ ↦ Or.inl rfl)

private theorem block2x2_mul_vStack {m₁ m₂ k₁ k₂ n : ℕ} {R : Type*} [Mul R] [AddCommMonoid R]
    (A : Matrix (Fin m₁) (Fin k₁) R) (B : Matrix (Fin m₁) (Fin k₂) R)
    (C : Matrix (Fin m₂) (Fin k₁) R) (D : Matrix (Fin m₂) (Fin k₂) R)
    (X : Matrix (Fin k₁) (Fin n) R) (Y : Matrix (Fin k₂) (Fin n) R) :
    block2x2 A B C D * vStack X Y = vStack (A * X + B * Y) (C * X + D * Y) := by
  rw [block2x2_def, vStack_mul, hStack_mul_vStack, hStack_mul_vStack]

private theorem hStack_mul_block2x2 {m k₁ k₂ n₁ n₂ : ℕ} {R : Type*} [Mul R] [AddCommMonoid R]
    (X : Matrix (Fin m) (Fin k₁) R) (Y : Matrix (Fin m) (Fin k₂) R)
    (A : Matrix (Fin k₁) (Fin n₁) R) (B : Matrix (Fin k₁) (Fin n₂) R)
    (C : Matrix (Fin k₂) (Fin n₁) R) (D : Matrix (Fin k₂) (Fin n₂) R) :
    hStack X Y * block2x2 A B C D = hStack (X * A + Y * C) (X * B + Y * D) := by
  rw [block2x2_def, hStack_mul_vStack, mul_hStack, mul_hStack, hStack_add]

private theorem vStack_rectAllOnes (m₁ m₂ n : ℕ) (R : Type*) [One R] :
    vStack (Matrix.rectAllOnes (Fin m₁) (Fin n) R) (Matrix.rectAllOnes (Fin m₂) (Fin n) R) =
      Matrix.rectAllOnes (Fin (m₁ + m₂)) (Fin n) R := by
  ext i j
  by_cases hi : i.val < m₁ <;> simp [hi, Nat.not_lt.mp, Matrix.rectAllOnes_apply]

private theorem hStack_rectAllOnes (m n₁ n₂ : ℕ) (R : Type*) [One R] :
    hStack (Matrix.rectAllOnes (Fin m) (Fin n₁) R) (Matrix.rectAllOnes (Fin m) (Fin n₂) R) =
      Matrix.rectAllOnes (Fin m) (Fin (n₁ + n₂)) R := by
  ext i j
  by_cases hj : j.val < n₁ <;> simp [hj, Nat.not_lt.mp, Matrix.rectAllOnes_apply]

private theorem kroneckerReindex_rectAllOnes_one_one {p q : ℕ} {R : Type*} [MulOneClass R]
    (M : Matrix (Fin p) (Fin q) R) :
    Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin 1) (Fin 1) R) M =
      castSize (Nat.one_mul p).symm (Nat.one_mul q).symm M := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  fin_cases i₁
  fin_cases j₁
  rw [Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.rectAllOnes_apply, one_mul,
    castSize_apply]
  congr 1

private theorem kroneckerReindex_rectAllOnes_one_mul_finTwo (K : ℕ) {R : Type*} [CommSemiring R]
    (T : Matrix (Fin 2) (Fin 2) R) :
    Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) R)
          (1 : Matrix (Fin 2) (Fin 2) R) *
        castSize (Nat.one_mul 2).symm rfl T =
      Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) R) T := by
  have h1 : Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) R)
        (1 : Matrix (Fin 2) (Fin 2) R) =
      castSize rfl rfl (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) R)
        (1 : Matrix (Fin 2) (Fin 2) R)) :=
    rfl
  have hT : castSize (Nat.one_mul 2).symm rfl T =
      castSize rfl (Nat.one_mul 2)
        (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin 1) (Fin 1) R) T) := by
    rw [kroneckerReindex_rectAllOnes_one_one, castSize_trans]
  rw [h1, hT, castSize_mul, ← Matrix.kroneckerReindex_mul, Matrix.rectAllOnes_mul_rectAllOnes,
    Fintype.card_fin, Nat.cast_one, one_smul, Matrix.one_mul, castSize_rfl]

private theorem kroneckerReindex_cast_smul_rectAllOnes {m n p q r : ℕ} {R : Type*}
    [CommSemiring R] (M : Matrix (Fin m) (Fin n) R) (c : R) :
    Matrix.kroneckerReindex M
        (castSize (Nat.mul_one p) rfl
          (Matrix.kroneckerReindex (c • Matrix.rectAllOnes (Fin p) (Fin q) R)
            (Matrix.rectAllOnes (Fin 1) (Fin r) R))) =
      c • Matrix.kroneckerReindex M (Matrix.rectAllOnes (Fin p) (Fin (q * r)) R) := by
  rw [Matrix.smul_kroneckerReindex, castSize_smul, Matrix.kroneckerReindex_smul,
    kroneckerReindex_rectAllOnes, castSize_rectAllOnes]

private theorem kroneckerReindex_one_add_reversal_finTwo {p q : ℕ} {R : Type*}
    [NonAssocSemiring R] (X : Matrix (Fin p) (Fin q) R) :
    Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) R) X +
        Matrix.kroneckerReindex (Matrix.reversal 2 R) X =
      Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin 2) (Fin 2) R) X := by
  rw [← Matrix.kroneckerReindex_add_left, one_add_reversal_finTwo]

private theorem kroneckerReindex_kroneckerReindex_one_add_reversal_finTwo {a b p q : ℕ}
    {R : Type*} [NonAssocSemiring R] (Y : Matrix (Fin a) (Fin b) R)
    (Z : Matrix (Fin p) (Fin q) R) :
    Matrix.kroneckerReindex (Matrix.kroneckerReindex Y (1 : Matrix (Fin 2) (Fin 2) R)) Z +
        Matrix.kroneckerReindex (Matrix.kroneckerReindex Y (Matrix.reversal 2 R)) Z =
      Matrix.kroneckerReindex (Matrix.kroneckerReindex Y (Matrix.rectAllOnes (Fin 2) (Fin 2) R))
        Z := by
  rw [← Matrix.kroneckerReindex_add_left, ← Matrix.kroneckerReindex_add_right,
    one_add_reversal_finTwo]

end Helpers

/-! ### 2. Recursive adjacency-matrix sequence `aMat` -/

section Sequence

private def aMatAux {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) :
    (n : ℕ) → Matrix (Fin (vSeq v t n)) (Fin (vSeq v t n)) ℤ
  | 0 => 0
  | 1 => castSize (vSeq_one v t).symm (vSeq_one v t).symm A₁
  | k + 2 =>
    castSize
        (by
          rw [vSeq_succ v t (n := k + 1) (by omega)]
          ring)
        (by
          rw [vSeq_succ v t (n := k + 1) (by omega)]
          ring)
      (block4x4 (aMatAux A₁ B₁ C₁ (k + 1)) (bMat B₁ (k + 1)) (cMat C₁ (k + 1))
        (pMat t (k + 1) ℤ))

/-- Recursive sequence of $v_n \times v_n$ adjacency matrices $A_n$ starting from $A_1$ and
$A_{n+1} = \begin{pmatrix} A_n & 0 & B_n & 0 \\ 0 & A_n & 0 & B_n \\ 0 & C_n & 0 & P_n \\
C_n & 0 & P_n & 0 \end{pmatrix}$ for $n \ge 1$. -/
def aMat {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) (n : ℕ) :
    Matrix (Fin (vSeq v t n)) (Fin (vSeq v t n)) ℤ :=
  Nat.rec
    (motive := fun m ↦ Matrix (Fin (vSeq v t m)) (Fin (vSeq v t m)) ℤ)
    0
    (fun m prev ↦
      match m with
      | 0 => castSize (vSeq_one v t).symm (vSeq_one v t).symm A₁
      | k + 1 =>
        castSize
            (by
              rw [vSeq_succ v t (Nat.le_add_left 1 k)]
              ring)
            (by
              rw [vSeq_succ v t (Nat.le_add_left 1 k)]
              ring)
          (block4x4 prev (bMat B₁ (k + 1)) (cMat C₁ (k + 1)) (pMat t (k + 1) ℤ)))
    n

private theorem aMat_eq_aMatAux {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) (n : ℕ) :
    aMat A₁ B₁ C₁ n = aMatAux A₁ B₁ C₁ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      change castSize _ _
          (block4x4 (aMat A₁ B₁ C₁ (k + 1)) (bMat B₁ (k + 1)) (cMat C₁ (k + 1))
            (pMat t (k + 1) ℤ)) =
        aMatAux A₁ B₁ C₁ (k + 2)
      rw [ih]
      rfl

/-- Base case `aMat A₁ B₁ C₁ 1 = castSize (vSeq_one v t).symm (vSeq_one v t).symm A₁`. -/
theorem aMat_one {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) :
    aMat A₁ B₁ C₁ 1 = castSize (vSeq_one v t).symm (vSeq_one v t).symm A₁ := by
  rw [aMat_eq_aMatAux, aMatAux]

/-- Block $4 \times 4$ recurrence for `aMat A₁ B₁ C₁ (n + 1)` when `1 ≤ n`. -/
theorem aMat_succ {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    aMat A₁ B₁ C₁ (n + 1) =
      castSize
          (by rw [vSeq_succ v t hn]; ring)
          (by rw [vSeq_succ v t hn]; ring)
        (block4x4 (aMat A₁ B₁ C₁ n) (bMat B₁ n) (cMat C₁ n) (pMat t n ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [aMat_eq_aMatAux, aMatAux, ← aMat_eq_aMatAux]

/-- Block $2 \times 2$ Kronecker representation of `aMat A₁ B₁ C₁ (n + 1)` when `1 ≤ n`:
$A_{n+1} = \begin{pmatrix} I_2 \otimes A_n & I_2 \otimes B_n \\
K_2 \otimes C_n & K_2 \otimes P_n \end{pmatrix}$. -/
theorem aMat_succ_eq_kroneckerReindex {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    aMat A₁ B₁ C₁ (n + 1) =
      castSize (vSeq_succ v t hn).symm (vSeq_succ v t hn).symm
        (block2x2
          (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) (aMat A₁ B₁ C₁ n))
          (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) (bMat B₁ n))
          (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ) (cMat C₁ n))
          (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ) (pMat t n ℤ))) := by
  rw [aMat_succ A₁ B₁ C₁ hn, block4x4_eq_block2x2,
    kroneckerReindex_one_two_left (aMat A₁ B₁ C₁ n), kroneckerReindex_one_two_left (bMat B₁ n),
    kroneckerReindex_reversal_two_left (cMat C₁ n),
    kroneckerReindex_reversal_two_left (pMat t n ℤ), block2x2_castSize, castSize_trans]

/-- Identification of `aMat A₁ B₁ C₁ 2` with the step-two matrix `aTwoMat A₁ B₁ C₁`. -/
theorem aMat_two_eq_aTwoMat {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) :
    aMat A₁ B₁ C₁ 2 =
      castSize (vSeq_two v t).symm (vSeq_two v t).symm (aTwoMat A₁ B₁ C₁) := by
  have hP : pMat t 1 ℤ =
      castSize (by ring : 4 * t = t * 4 ^ 1) (by ring : 4 * t = t * 4 ^ 1) (pMatOne t ℤ) := rfl
  change aMat A₁ B₁ C₁ (1 + 1) = _
  rw [aMat_succ A₁ B₁ C₁ (le_refl 1), aMat_one, bMat_one, cMat_one, hP,
    block4x4_castSize (vSeq_one v t).symm (by ring : 4 * t = t * 4 ^ 1),
    aTwoMat_def, castSize_trans, castSize_trans]

end Sequence

/-! ### 3. Structural and degree invariants for `aMat` -/

section StructuralInvariants

/-- Every matrix `aMat A₁ B₁ C₁ n` is a $\{0, 1\}$-matrix whenever `A₁`, `B₁`, and `C₁` are
$\{0, 1\}$-matrices. -/
theorem isZeroOneMatrix_aMat {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hA₁ : AssociationScheme.IsZeroOneMatrix A₁)
    (hB₁ : AssociationScheme.IsZeroOneMatrix B₁)
    (hC₁ : AssociationScheme.IsZeroOneMatrix C₁) (n : ℕ) :
    AssociationScheme.IsZeroOneMatrix (aMat A₁ B₁ C₁ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro i j
    rw [aMat_eq_aMatAux, aMatAux]
    exact Or.inl rfl
  · induction n, hn using Nat.le_induction with
    | base =>
      rw [aMat_one]
      exact isZeroOneMatrix_castSize _ _ hA₁
    | succ m hm ih =>
      rw [aMat_succ A₁ B₁ C₁ hm]
      exact isZeroOneMatrix_castSize _ _
        (isZeroOneMatrix_block4x4 ih (isZeroOneMatrix_bMat hB₁ m)
          (isZeroOneMatrix_cMat hC₁ m) (isZeroOneMatrix_pMat t m ℤ))

/-- Every matrix `aMat A₁ B₁ C₁ n` for `1 ≤ n` has zero diagonal whenever `A₁` has zero
diagonal. -/
theorem aMat_diag_eq_zero {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (hA₁ : ∀ i : Fin v, A₁ i i = 0) {n : ℕ} (hn : 1 ≤ n) :
    ∀ i : Fin (vSeq v t n), aMat A₁ B₁ C₁ n i i = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro i
    rw [aMat_one, castSize_apply]
    exact hA₁ _
  | succ m hm ih =>
    intro i
    rw [aMat_succ A₁ B₁ C₁ hm, castSize_apply, block4x4_eq_block2x2]
    exact block2x2_diag_zero _ _ (block2x2_diag_zero _ _ ih ih)
      (block2x2_diag_zero _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)) _

/-- Every row of `aMat A₁ B₁ C₁ n` sums to `kSeq k t n` for all `1 ≤ n`. -/
theorem hasConstRowSum_aMat {v t k : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hA₁ : A₁.HasConstRowSum (k : ℤ))
    (hB₁ : B₁.HasConstRowSum ((2 * t : ℕ) : ℤ))
    (hC₁ : C₁.HasConstRowSum (k : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    (aMat A₁ B₁ C₁ n).HasConstRowSum (kSeq k t n : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [aMat_one, kSeq_one]
    exact hasConstRowSum_castSize _ _ hA₁
  | succ m hm ih =>
    rw [aMat_succ A₁ B₁ C₁ hm, block4x4_eq_block2x2, kSeq_succ k t hm, Nat.cast_add]
    refine hasConstRowSum_castSize _ _ (hasConstRowSum_block2x2 ?_ ?_ ?_ ?_ rfl rfl)
    · exact hasConstRowSum_block2x2 ih Matrix.hasConstRowSum_zero
        Matrix.hasConstRowSum_zero ih (add_zero _) (zero_add _)
    · exact hasConstRowSum_block2x2 (hasConstRowSum_bMat hB₁ hm) Matrix.hasConstRowSum_zero
        Matrix.hasConstRowSum_zero (hasConstRowSum_bMat hB₁ hm) (add_zero _) (zero_add _)
    · exact hasConstRowSum_block2x2 Matrix.hasConstRowSum_zero (hasConstRowSum_cMat hC₁ hm)
        (hasConstRowSum_cMat hC₁ hm) Matrix.hasConstRowSum_zero (zero_add _) (add_zero _)
    · exact hasConstRowSum_block2x2 Matrix.hasConstRowSum_zero (hasConstRowSum_pMat t m ℤ)
        (hasConstRowSum_pMat t m ℤ) Matrix.hasConstRowSum_zero (zero_add _) (add_zero _)

/-- Right all-ones eigenvector equation $A_n J_{v_n} = k_n J_{v_n}$ for all `1 ≤ n`. -/
theorem aMat_mul_allOnes {v t k : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hA₁ : A₁.HasConstRowSum (k : ℤ))
    (hB₁ : B₁.HasConstRowSum ((2 * t : ℕ) : ℤ))
    (hC₁ : C₁.HasConstRowSum (k : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    aMat A₁ B₁ C₁ n * AssociationScheme.allOnes (Fin (vSeq v t n)) ℤ =
      (kSeq k t n : ℤ) • AssociationScheme.allOnes (Fin (vSeq v t n)) ℤ := by
  rw [← Matrix.rectAllOnes_eq_allOnes]
  exact Matrix.mul_rectAllOnes
    (Matrix.hasConstRowSum_iff.mp (hasConstRowSum_aMat hA₁ hB₁ hC₁ hn))

/-- Every column of `aMat A₁ B₁ C₁ n` sums to `kSeq k t n` for all `1 ≤ n`. -/
theorem hasConstRowSum_transpose_aMat {v t k : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hA₁ : A₁ᵀ.HasConstRowSum (k : ℤ)) (hB₁ : B₁ᵀ.HasConstRowSum (k : ℤ))
    (hC₁ : HasColBlockSum (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) (t : ℤ))
    {n : ℕ} (hn : 1 ≤ n) :
    (aMat A₁ B₁ C₁ n)ᵀ.HasConstRowSum (kSeq k t n : ℤ) := by
  have hz0 : ∀ m n, (0 : Matrix (Fin m) (Fin n) ℤ)ᵀ.HasConstRowSum 0 := fun m n ↦ by
    rw [Matrix.transpose_zero]
    exact Matrix.hasConstRowSum_zero
  induction n, hn using Nat.le_induction with
  | base =>
    rw [aMat_one, castSize_transpose, kSeq_one]
    exact hasConstRowSum_castSize _ _ hA₁
  | succ m hm ih =>
    rw [aMat_succ A₁ B₁ C₁ hm, castSize_transpose, block4x4_eq_block2x2, kSeq_succ k t hm,
      Nat.cast_add]
    refine hasConstRowSum_castSize _ _
      (hasConstRowSum_transpose_block2x2 ?_ ?_ ?_ ?_ rfl rfl)
    · exact hasConstRowSum_transpose_block2x2 ih (hz0 _ _) (hz0 _ _) ih (add_zero _) (zero_add _)
    · exact hasConstRowSum_transpose_block2x2 (hasConstRowSum_transpose_bMat hB₁ hm)
        (hz0 _ _) (hz0 _ _) (hasConstRowSum_transpose_bMat hB₁ hm) (add_zero _) (zero_add _)
    · exact hasConstRowSum_transpose_block2x2 (hz0 _ _)
        (hasConstRowSum_transpose_cMat hC₁ hm) (hasConstRowSum_transpose_cMat hC₁ hm)
        (hz0 _ _) (zero_add _) (add_zero _)
    · exact hasConstRowSum_transpose_block2x2 (hz0 _ _)
        (hasConstRowSum_transpose_pMat t m ℤ) (hasConstRowSum_transpose_pMat t m ℤ)
        (hz0 _ _) (zero_add _) (add_zero _)

/-- Left all-ones eigenvector equation $J_{v_n} A_n = k_n J_{v_n}$ for all `1 ≤ n`. -/
theorem allOnes_mul_aMat {v t k : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hA₁ : A₁ᵀ.HasConstRowSum (k : ℤ)) (hB₁ : B₁ᵀ.HasConstRowSum (k : ℤ))
    (hC₁ : HasColBlockSum (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) (t : ℤ))
    {n : ℕ} (hn : 1 ≤ n) :
    AssociationScheme.allOnes (Fin (vSeq v t n)) ℤ * aMat A₁ B₁ C₁ n =
      (kSeq k t n : ℤ) • AssociationScheme.allOnes (Fin (vSeq v t n)) ℤ := by
  rw [← Matrix.rectAllOnes_eq_allOnes]
  refine Matrix.rectAllOnes_mul (fun j ↦ ?_)
  simpa using (Matrix.hasConstRowSum_iff.mp (hasConstRowSum_transpose_aMat hA₁ hB₁ hC₁ hn)) j

end StructuralInvariants

/-! ### 4. Quadratic DSRG equation and coupling equations by simultaneous induction -/

section SimultaneousInduction

private theorem bMat_succ_kroneckerReindex_right' {v t : ℕ} (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    bMat B₁ (n + 1) =
      castSize (vSeq_succ v t hn).symm (by rw [pow_succ 4 n]; ring)
        (vStack
          (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ)
            (castSize (Nat.mul_one (vSeq v t n)) rfl
              (Matrix.kroneckerReindex (bMat B₁ n) (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))))
          (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ)
            (castSize (Nat.mul_one (t * 4 ^ n)) rfl
              (Matrix.kroneckerReindex (pMat t n ℤ) (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))))) := by
  rw [bMat_succ_kroneckerReindex_right B₁ hn]
  simp only [kroneckerReindex_castSize_right, vStack_castSize, castSize_trans]

private theorem bMat_succ_kroneckerReindex_right_one_two {v t : ℕ}
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) {n : ℕ} (hn : 1 ≤ n) :
    bMat B₁ (n + 1) =
      castSize (cMat_succ_col_dim v t hn)
          (by rw [pow_succ 4 n]; ring :
            (1 * 2) * ((t * 4 ^ n) * 2) = t * 4 ^ (n + 1))
        (vStack
          (Matrix.kroneckerReindex (castSize (Nat.one_mul 2).symm rfl (Matrix.reversal 2 ℤ))
            (castSize (Nat.mul_one (vSeq v t n)) rfl
              (Matrix.kroneckerReindex (bMat B₁ n) (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))))
          (Matrix.kroneckerReindex
            (castSize (Nat.one_mul 2).symm rfl (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (castSize (Nat.mul_one (t * 4 ^ n)) rfl
              (Matrix.kroneckerReindex (pMat t n ℤ) (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))))) := by
  rw [bMat_succ_kroneckerReindex_right B₁ hn]
  simp only [kroneckerReindex_castSize_left, kroneckerReindex_castSize_right, vStack_castSize,
    castSize_trans]

private theorem aMat_succ_eq_kroneckerReindex_one_two {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    aMat A₁ B₁ C₁ (n + 1) =
      castSize (cMat_succ_col_dim v t hn) (vSeq_succ v t hn).symm
        (block2x2
          (Matrix.kroneckerReindex
            (castSize (Nat.one_mul 2).symm rfl (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (aMat A₁ B₁ C₁ n))
          (Matrix.kroneckerReindex
            (castSize (Nat.one_mul 2).symm rfl (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (bMat B₁ n))
          (Matrix.kroneckerReindex (castSize (Nat.one_mul 2).symm rfl (Matrix.reversal 2 ℤ))
            (cMat C₁ n))
          (Matrix.kroneckerReindex (castSize (Nat.one_mul 2).symm rfl (Matrix.reversal 2 ℤ))
            (pMat t n ℤ))) := by
  rw [aMat_succ_eq_kroneckerReindex A₁ B₁ C₁ hn]
  simp only [kroneckerReindex_castSize_left, block2x2_castSize, castSize_trans]

private theorem block4x4_sq_add {v m : ℕ} {A : Matrix (Fin v) (Fin v) ℤ}
    {B : Matrix (Fin v) (Fin m) ℤ} {C : Matrix (Fin m) (Fin v) ℤ}
    {P : Matrix (Fin m) (Fin m) ℤ} (t lam : ℕ)
    (hAA : A * A + ((t : ℤ) - lam) • A = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin v) ℤ)
    (hBC : B * C = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin v) ℤ)
    (hAB : A * B + ((t : ℤ) - lam) • B = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin m) ℤ)
    (hBP : B * P = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin m) ℤ)
    (hCA : C * A + ((t : ℤ) - lam) • C = (t : ℤ) • Matrix.rectAllOnes (Fin m) (Fin v) ℤ)
    (hPC : P * C = (t : ℤ) • Matrix.rectAllOnes (Fin m) (Fin v) ℤ)
    (hCB : C * B + ((t : ℤ) - lam) • P = (t : ℤ) • Matrix.rectAllOnes (Fin m) (Fin m) ℤ)
    (hPP : P * P = (t : ℤ) • Matrix.rectAllOnes (Fin m) (Fin m) ℤ) :
    block4x4 A B C P * block4x4 A B C P + ((t : ℤ) - lam) • block4x4 A B C P =
      (t : ℤ) • Matrix.rectAllOnes (Fin ((v + v) + (m + m))) (Fin ((v + v) + (m + m))) ℤ := by
  set s : ℤ := (t : ℤ) - lam
  have hTL : block2x2 A 0 0 A * block2x2 A 0 0 A +
      block2x2 B 0 0 B * block2x2 0 C C 0 + s • block2x2 A 0 0 A =
      (t : ℤ) • Matrix.rectAllOnes (Fin (v + v)) (Fin (v + v)) ℤ := by
    rw [block2x2_mul, block2x2_mul, smul_block2x2, block2x2_add, block2x2_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, hAA, hBC]
    rw [← smul_block2x2, block2x2_rectAllOnes]
  have hTR : block2x2 A 0 0 A * block2x2 B 0 0 B +
      block2x2 B 0 0 B * block2x2 0 P P 0 + s • block2x2 B 0 0 B =
      (t : ℤ) • Matrix.rectAllOnes (Fin (v + v)) (Fin (m + m)) ℤ := by
    rw [block2x2_mul, block2x2_mul, smul_block2x2, block2x2_add, block2x2_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, hAB, hBP]
    rw [← smul_block2x2, block2x2_rectAllOnes]
  have hBL : block2x2 0 C C 0 * block2x2 A 0 0 A +
      block2x2 0 P P 0 * block2x2 0 C C 0 + s • block2x2 0 C C 0 =
      (t : ℤ) • Matrix.rectAllOnes (Fin (m + m)) (Fin (v + v)) ℤ := by
    rw [block2x2_mul, block2x2_mul, smul_block2x2, block2x2_add, block2x2_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, hCA, hPC]
    rw [← smul_block2x2, block2x2_rectAllOnes]
  have hBR : block2x2 0 C C 0 * block2x2 B 0 0 B +
      block2x2 0 P P 0 * block2x2 0 P P 0 + s • block2x2 0 P P 0 =
      (t : ℤ) • Matrix.rectAllOnes (Fin (m + m)) (Fin (m + m)) ℤ := by
    rw [block2x2_mul, block2x2_mul, smul_block2x2, block2x2_add, block2x2_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, hCB, hPP]
    rw [← smul_block2x2, block2x2_rectAllOnes]
  rw [block4x4_eq_block2x2, block2x2_mul, smul_block2x2, block2x2_add, hTL, hTR, hBL, hBR,
    ← smul_block2x2, block2x2_rectAllOnes]

private theorem aMat_mul_bMat_add_step {v t : ℕ}
    {A : Matrix (Fin v) (Fin v) ℤ} {B : Matrix (Fin v) (Fin t) ℤ}
    {C : Matrix (Fin t) (Fin v) ℤ} {P : Matrix (Fin t) (Fin t) ℤ}
    (c lam : ℕ)
    (hAB : A * B + ((c : ℤ) - lam) • B = (c : ℤ) • Matrix.rectAllOnes (Fin v) (Fin t) ℤ)
    (hBP : B * P = (c : ℤ) • Matrix.rectAllOnes (Fin v) (Fin t) ℤ)
    (hCB : C * B + ((c : ℤ) - lam) • P = (c : ℤ) • Matrix.rectAllOnes (Fin t) (Fin t) ℤ)
    (hPP : P * P = (c : ℤ) • Matrix.rectAllOnes (Fin t) (Fin t) ℤ) :
    block2x2 (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) A)
          (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) B)
          (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ) C)
          (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ) P) *
        vStack
          (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ)
            (castSize (Nat.mul_one v) rfl
              (Matrix.kroneckerReindex B (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))))
          (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ)
            (castSize (Nat.mul_one t) rfl
              (Matrix.kroneckerReindex P (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ)))) +
      ((c : ℤ) - lam) •
        vStack
          (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ)
            (castSize (Nat.mul_one v) rfl
              (Matrix.kroneckerReindex B (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))))
          (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ)
            (castSize (Nat.mul_one t) rfl
              (Matrix.kroneckerReindex P (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ)))) =
      (c : ℤ) • Matrix.rectAllOnes (Fin (2 * v + 2 * t)) (Fin (2 * (t * 2))) ℤ := by
  set s : ℤ := (c : ℤ) - lam
  set I₂ : Matrix (Fin 2) (Fin 2) ℤ := 1
  set K₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.reversal 2 ℤ
  set J₁₂ : Matrix (Fin 1) (Fin 2) ℤ := Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ
  set B' : Matrix (Fin v) (Fin (t * 2)) ℤ :=
    castSize (Nat.mul_one v) rfl (Matrix.kroneckerReindex B J₁₂)
  set P' : Matrix (Fin t) (Fin (t * 2)) ℤ :=
    castSize (Nat.mul_one t) rfl (Matrix.kroneckerReindex P J₁₂)
  rw [block2x2_mul_vStack, smul_vStack, vStack_add]
  have htop :
      (Matrix.kroneckerReindex I₂ A * Matrix.kroneckerReindex K₂ B' +
          Matrix.kroneckerReindex I₂ B * Matrix.kroneckerReindex I₂ P') +
        s • Matrix.kroneckerReindex K₂ B' =
      (c : ℤ) • Matrix.rectAllOnes (Fin (2 * v)) (Fin (2 * (t * 2))) ℤ := by
    dsimp only [B', P']
    rw [← Matrix.kroneckerReindex_mul, ← Matrix.kroneckerReindex_mul, Matrix.one_mul,
      Matrix.one_mul, mul_kroneckerReindex_rectAllOnes_one_two A B,
      mul_kroneckerReindex_rectAllOnes_one_two B P, hBP,
      ← Matrix.kroneckerReindex_smul, ← castSize_smul, ← Matrix.smul_kroneckerReindex]
    rw [add_right_comm, ← Matrix.kroneckerReindex_add_right, ← castSize_add,
      ← Matrix.kroneckerReindex_add_left, hAB,
      kroneckerReindex_cast_smul_rectAllOnes K₂ (c : ℤ),
      kroneckerReindex_cast_smul_rectAllOnes I₂ (c : ℤ), ← smul_add, add_comm,
      kroneckerReindex_one_add_reversal_finTwo, kroneckerReindex_rectAllOnes]
  have hbot :
      (Matrix.kroneckerReindex K₂ C * Matrix.kroneckerReindex K₂ B' +
          Matrix.kroneckerReindex K₂ P * Matrix.kroneckerReindex I₂ P') +
        s • Matrix.kroneckerReindex I₂ P' =
      (c : ℤ) • Matrix.rectAllOnes (Fin (2 * t)) (Fin (2 * (t * 2))) ℤ := by
    dsimp only [B', P']
    rw [← Matrix.kroneckerReindex_mul, ← Matrix.kroneckerReindex_mul,
      Matrix.reversal_mul_self 2 ℤ, Matrix.mul_one,
      mul_kroneckerReindex_rectAllOnes_one_two C B,
      mul_kroneckerReindex_rectAllOnes_one_two P P, hPP,
      ← Matrix.kroneckerReindex_smul, ← castSize_smul, ← Matrix.smul_kroneckerReindex]
    rw [add_right_comm, ← Matrix.kroneckerReindex_add_right, ← castSize_add,
      ← Matrix.kroneckerReindex_add_left, hCB,
      kroneckerReindex_cast_smul_rectAllOnes I₂ (c : ℤ),
      kroneckerReindex_cast_smul_rectAllOnes K₂ (c : ℤ), ← smul_add,
      kroneckerReindex_one_add_reversal_finTwo, kroneckerReindex_rectAllOnes]
  rw [htop, hbot, ← smul_vStack, vStack_rectAllOnes]

private theorem cMat_mul_aMat_add_step {v t q K : ℕ}
    {A : Matrix (Fin v) (Fin v) ℤ} {B : Matrix (Fin v) (Fin t) ℤ}
    {C : Matrix (Fin t) (Fin v) ℤ} {P : Matrix (Fin t) (Fin t) ℤ}
    (c lam : ℕ)
    (hCA : C * A + ((c : ℤ) - lam) • C = (c : ℤ) • Matrix.rectAllOnes (Fin t) (Fin v) ℤ)
    (hPC : P * C = (c : ℤ) • Matrix.rectAllOnes (Fin t) (Fin v) ℤ)
    (hCB : C * B + ((c : ℤ) - lam) • P = (c : ℤ) • Matrix.rectAllOnes (Fin t) (Fin t) ℤ)
    (hPP : P * P = (c : ℤ) • Matrix.rectAllOnes (Fin t) (Fin t) ℤ) :
    hStack
          (Matrix.kroneckerReindex
            (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) ℤ)
              (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (alpha q C))
          (Matrix.kroneckerReindex
            (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) ℤ)
              (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (alpha q P)) *
        block2x2
          (Matrix.kroneckerReindex
            (castSize (Nat.one_mul 2).symm rfl (1 : Matrix (Fin 2) (Fin 2) ℤ)) A)
          (Matrix.kroneckerReindex
            (castSize (Nat.one_mul 2).symm rfl (1 : Matrix (Fin 2) (Fin 2) ℤ)) B)
          (Matrix.kroneckerReindex
            (castSize (Nat.one_mul 2).symm rfl (Matrix.reversal 2 ℤ)) C)
          (Matrix.kroneckerReindex
            (castSize (Nat.one_mul 2).symm rfl (Matrix.reversal 2 ℤ)) P) +
      ((c : ℤ) - lam) •
        hStack
          (Matrix.kroneckerReindex
            (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) ℤ)
              (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (alpha q C))
          (Matrix.kroneckerReindex
            (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) ℤ)
              (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (alpha q P)) =
      (c : ℤ) • Matrix.rectAllOnes (Fin ((K * 2) * (t / q))) (Fin (2 * v + 2 * t)) ℤ := by
  set s : ℤ := (c : ℤ) - lam
  set I₂ : Matrix (Fin 2) (Fin 2) ℤ := 1
  set K₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.reversal 2 ℤ
  set J_top : Matrix (Fin K) (Fin 1) ℤ := Matrix.rectAllOnes (Fin K) (Fin 1) ℤ
  set J_I : Matrix (Fin (K * 2)) (Fin (1 * 2)) ℤ := Matrix.kroneckerReindex J_top I₂
  rw [hStack_mul_block2x2, smul_hStack, hStack_add]
  have hleft :
      (Matrix.kroneckerReindex J_I (alpha q C) *
            Matrix.kroneckerReindex (castSize (Nat.one_mul 2).symm rfl I₂) A +
          Matrix.kroneckerReindex J_I (alpha q P) *
            Matrix.kroneckerReindex (castSize (Nat.one_mul 2).symm rfl K₂) C) +
        s • Matrix.kroneckerReindex J_I (alpha q C) =
      (c : ℤ) • Matrix.rectAllOnes (Fin ((K * 2) * (t / q))) (Fin (2 * v)) ℤ := by
    rw [← Matrix.kroneckerReindex_mul, ← Matrix.kroneckerReindex_mul,
      kroneckerReindex_rectAllOnes_one_mul_finTwo K I₂,
      kroneckerReindex_rectAllOnes_one_mul_finTwo K K₂,
      ← alpha_mul, ← alpha_mul, hPC, ← Matrix.kroneckerReindex_smul, ← alpha_smul]
    rw [add_right_comm, ← Matrix.kroneckerReindex_add_right, ← alpha_add, hCA, alpha_smul,
      alpha_rectAllOnes, kroneckerReindex_kroneckerReindex_one_add_reversal_finTwo,
      Matrix.kroneckerReindex_smul, kroneckerReindex_rectAllOnes, kroneckerReindex_rectAllOnes]
  have hright :
      (Matrix.kroneckerReindex J_I (alpha q C) *
            Matrix.kroneckerReindex (castSize (Nat.one_mul 2).symm rfl I₂) B +
          Matrix.kroneckerReindex J_I (alpha q P) *
            Matrix.kroneckerReindex (castSize (Nat.one_mul 2).symm rfl K₂) P) +
        s • Matrix.kroneckerReindex J_I (alpha q P) =
      (c : ℤ) • Matrix.rectAllOnes (Fin ((K * 2) * (t / q))) (Fin (2 * t)) ℤ := by
    rw [← Matrix.kroneckerReindex_mul, ← Matrix.kroneckerReindex_mul,
      kroneckerReindex_rectAllOnes_one_mul_finTwo K I₂,
      kroneckerReindex_rectAllOnes_one_mul_finTwo K K₂,
      ← alpha_mul, ← alpha_mul, hPP, ← Matrix.kroneckerReindex_smul, ← alpha_smul]
    rw [add_right_comm, ← Matrix.kroneckerReindex_add_right, ← alpha_add, hCB, alpha_smul,
      alpha_rectAllOnes, kroneckerReindex_kroneckerReindex_one_add_reversal_finTwo,
      Matrix.kroneckerReindex_smul, kroneckerReindex_rectAllOnes, kroneckerReindex_rectAllOnes]
  rw [hleft, hright, ← smul_hStack, hStack_rectAllOnes]

private theorem cMat_mul_bMat_add_step {v t q K : ℕ}
    {B : Matrix (Fin v) (Fin t) ℤ} {C : Matrix (Fin t) (Fin v) ℤ}
    {P : Matrix (Fin t) (Fin t) ℤ} (c lam : ℕ)
    (hCB : C * B + ((c : ℤ) - lam) • P = (c : ℤ) • Matrix.rectAllOnes (Fin t) (Fin t) ℤ)
    (hPP : P * P = (c : ℤ) • Matrix.rectAllOnes (Fin t) (Fin t) ℤ) :
    hStack
          (Matrix.kroneckerReindex
            (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) ℤ)
              (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (alpha q C))
          (Matrix.kroneckerReindex
            (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) ℤ)
              (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (alpha q P)) *
        vStack
          (Matrix.kroneckerReindex (castSize (Nat.one_mul 2).symm rfl (Matrix.reversal 2 ℤ))
            (castSize (Nat.mul_one v) rfl
              (Matrix.kroneckerReindex B (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))))
          (Matrix.kroneckerReindex
            (castSize (Nat.one_mul 2).symm rfl (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (castSize (Nat.mul_one t) rfl
              (Matrix.kroneckerReindex P (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ)))) +
      ((c : ℤ) - lam) •
        Matrix.kroneckerReindex
          (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) ℤ) (Matrix.reversal 2 ℤ))
          (castSize (Nat.mul_one (t / q)) rfl
            (Matrix.kroneckerReindex (alpha q P) (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))) =
      (c : ℤ) • Matrix.rectAllOnes (Fin ((K * 2) * (t / q))) (Fin ((1 * 2) * (t * 2))) ℤ := by
  set s : ℤ := (c : ℤ) - lam
  set I₂ : Matrix (Fin 2) (Fin 2) ℤ := 1
  set K₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.reversal 2 ℤ
  set J_top : Matrix (Fin K) (Fin 1) ℤ := Matrix.rectAllOnes (Fin K) (Fin 1) ℤ
  set J_I : Matrix (Fin (K * 2)) (Fin (1 * 2)) ℤ := Matrix.kroneckerReindex J_top I₂
  set J₁₂ : Matrix (Fin 1) (Fin 2) ℤ := Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ
  rw [hStack_mul_vStack, ← Matrix.kroneckerReindex_mul, ← Matrix.kroneckerReindex_mul,
    kroneckerReindex_rectAllOnes_one_mul_finTwo K K₂,
    kroneckerReindex_rectAllOnes_one_mul_finTwo K I₂,
    mul_kroneckerReindex_rectAllOnes_one_two (alpha q C) B,
    mul_kroneckerReindex_rectAllOnes_one_two (alpha q P) P,
    ← alpha_mul, ← alpha_mul, hPP,
    ← Matrix.kroneckerReindex_smul, ← castSize_smul, ← Matrix.smul_kroneckerReindex,
    ← alpha_smul]
  rw [add_right_comm, ← Matrix.kroneckerReindex_add_right, ← castSize_add,
    ← Matrix.kroneckerReindex_add_left, ← alpha_add, hCB, alpha_smul, alpha_rectAllOnes,
    kroneckerReindex_cast_smul_rectAllOnes (Matrix.kroneckerReindex J_top K₂) (c : ℤ),
    kroneckerReindex_cast_smul_rectAllOnes (Matrix.kroneckerReindex J_top I₂) (c : ℤ),
    ← smul_add, add_comm, kroneckerReindex_kroneckerReindex_one_add_reversal_finTwo,
    kroneckerReindex_rectAllOnes, kroneckerReindex_rectAllOnes]

private theorem pMat_succ_kroneckerReindex (t : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    pMat t (m + 1) ℤ =
      castSize (cMat_succ_row_dim t m)
          (by rw [pow_succ 4 m]; ring :
            (1 * 2) * ((t * 4 ^ m) * 2) = t * 4 ^ (m + 1))
        (Matrix.kroneckerReindex
          (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (m + 1))) (Fin 1) ℤ)
            (Matrix.reversal 2 ℤ))
          (castSize (Nat.mul_one ((t * 4 ^ m) / 2 ^ m)) rfl
            (Matrix.kroneckerReindex (alpha (2 ^ m) (pMat t m ℤ))
              (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ)))) := by
  have hinner :
      Matrix.kroneckerReindex (alpha (2 ^ m) (pMat t m ℤ))
          (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ) =
        castSize (Nat.mul_one ((t * 4 ^ m) / 2 ^ m)).symm rfl
          (castSize (Nat.mul_one ((t * 4 ^ m) / 2 ^ m)) rfl
            (Matrix.kroneckerReindex (alpha (2 ^ m) (pMat t m ℤ))
              (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))) :=
    rfl
  conv_lhs =>
    rw [← pRecMat_eq_pMat (by omega : 1 ≤ m + 1), pRecMat_succ hm, pRecMat_eq_pMat hm,
      kroneckerReindex_assoc'
        (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (m + 1))) (Fin 1) ℤ)
          (Matrix.reversal 2 ℤ))
        (alpha (2 ^ m) (pMat t m ℤ)) (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ),
      hinner, kroneckerReindex_castSize_right, castSize_trans, castSize_trans]

private theorem simultaneous_equations {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    {k lam : ℕ}
    (hA₁ : A₁ * A₁ + ((t : ℤ) - lam) • A₁ =
      (t : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    (hcompat : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    (aMat A₁ B₁ C₁ n * aMat A₁ B₁ C₁ n + ((t : ℤ) - lam) • aMat A₁ B₁ C₁ n =
        (t : ℤ) • AssociationScheme.allOnes (Fin (vSeq v t n)) ℤ) ∧
      (aMat A₁ B₁ C₁ n * bMat B₁ n + ((t : ℤ) - lam) • bMat B₁ n =
        (t : ℤ) • Matrix.rectAllOnes (Fin (vSeq v t n)) (Fin (t * 4 ^ n)) ℤ) ∧
      (cMat C₁ n * aMat A₁ B₁ C₁ n + ((t : ℤ) - lam) • cMat C₁ n =
        (t : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ n)) (Fin (vSeq v t n)) ℤ) ∧
      (cMat C₁ n * bMat B₁ n + ((t : ℤ) - lam) • pMat t n ℤ =
        (t : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ n)) (Fin (t * 4 ^ n)) ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨_, _, hAB, hCA, hCB, _⟩ := hcompat
    have hP : pMat t 1 ℤ =
        castSize (by ring : 4 * t = t * 4 ^ 1) (by ring : 4 * t = t * 4 ^ 1) (pMatOne t ℤ) :=
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [aMat_one, castSize_mul, ← castSize_smul, ← castSize_add, hA₁, castSize_smul,
        ← Matrix.rectAllOnes_eq_allOnes, castSize_rectAllOnes, Matrix.rectAllOnes_eq_allOnes]
    · rw [aMat_one, bMat_one, castSize_mul, ← castSize_smul, ← castSize_add, hAB,
        castSize_smul, castSize_rectAllOnes]
    · rw [cMat_one, aMat_one, castSize_mul, ← castSize_smul, ← castSize_add, hCA,
        castSize_smul, castSize_rectAllOnes]
    · rw [cMat_one, bMat_one, hP, castSize_mul, ← castSize_smul, ← castSize_add, hCB,
        castSize_smul, castSize_rectAllOnes]
  | succ m hm ih =>
    obtain ⟨ihA, ihAB, ihCA, ihCB⟩ := ih
    have ihA' : aMat A₁ B₁ C₁ m * aMat A₁ B₁ C₁ m +
        ((t : ℤ) - lam) • aMat A₁ B₁ C₁ m =
        (t : ℤ) • Matrix.rectAllOnes (Fin (vSeq v t m)) (Fin (vSeq v t m)) ℤ := by
      rwa [Matrix.rectAllOnes_eq_allOnes]
    have hPP : pMat t m ℤ * pMat t m ℤ =
        (t : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ m)) (Fin (t * 4 ^ m)) ℤ := by
      rw [pMat_sq, Matrix.rectAllOnes_eq_allOnes]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [aMat_succ A₁ B₁ C₁ hm, castSize_mul, ← castSize_smul, ← castSize_add,
        block4x4_sq_add t lam ihA' (bMat_mul_cMat hcompat hm) ihAB
          (bMat_mul_pMat hcompat hm) ihCA (pMat_mul_cMat hcompat hm) ihCB hPP,
        castSize_smul, castSize_rectAllOnes, Matrix.rectAllOnes_eq_allOnes]
    · rw [aMat_succ_eq_kroneckerReindex A₁ B₁ C₁ hm, bMat_succ_kroneckerReindex_right' B₁ hm,
        castSize_mul, ← castSize_smul, ← castSize_add,
        aMat_mul_bMat_add_step t lam ihAB (bMat_mul_pMat hcompat hm) ihCB hPP,
        castSize_smul, castSize_rectAllOnes]
    · rw [cMat_succ C₁ hm, aMat_succ_eq_kroneckerReindex_one_two A₁ B₁ C₁ hm,
        castSize_mul, ← castSize_smul, ← castSize_add,
        cMat_mul_aMat_add_step t lam ihCA (pMat_mul_cMat hcompat hm) ihCB hPP,
        castSize_smul, castSize_rectAllOnes]
    · rw [cMat_succ C₁ hm, bMat_succ_kroneckerReindex_right_one_two B₁ hm,
        pMat_succ_kroneckerReindex t hm,
        castSize_mul, ← castSize_smul, ← castSize_add,
        cMat_mul_bMat_add_step t lam ihCB hPP, castSize_smul, castSize_rectAllOnes]

/-- Quadratic DSRG identity $A_n^2 + (t - \lambda) A_n = t J_{v_n}$ for all `1 ≤ n`. -/
theorem aMat_sq_add {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    {k lam : ℕ}
    (hA₁ : A₁ * A₁ + ((t : ℤ) - lam) • A₁ =
      (t : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    (hcompat : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    aMat A₁ B₁ C₁ n * aMat A₁ B₁ C₁ n + ((t : ℤ) - lam) • aMat A₁ B₁ C₁ n =
      (t : ℤ) • AssociationScheme.allOnes (Fin (vSeq v t n)) ℤ :=
  (simultaneous_equations hA₁ hcompat hn).1

/-- Coupling identity $A_n B_n + (t - \lambda) B_n = t J_{v_n, t \cdot 4^n}$ for all `1 ≤ n`. -/
theorem aMat_mul_bMat_add {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    {k lam : ℕ}
    (hA₁ : A₁ * A₁ + ((t : ℤ) - lam) • A₁ =
      (t : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    (hcompat : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    aMat A₁ B₁ C₁ n * bMat B₁ n + ((t : ℤ) - lam) • bMat B₁ n =
      (t : ℤ) • Matrix.rectAllOnes (Fin (vSeq v t n)) (Fin (t * 4 ^ n)) ℤ :=
  (simultaneous_equations hA₁ hcompat hn).2.1

/-- Coupling identity $C_n A_n + (t - \lambda) C_n = t J_{t \cdot 4^n, v_n}$ for all `1 ≤ n`. -/
theorem cMat_mul_aMat_add {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    {k lam : ℕ}
    (hA₁ : A₁ * A₁ + ((t : ℤ) - lam) • A₁ =
      (t : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    (hcompat : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    cMat C₁ n * aMat A₁ B₁ C₁ n + ((t : ℤ) - lam) • cMat C₁ n =
      (t : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ n)) (Fin (vSeq v t n)) ℤ :=
  (simultaneous_equations hA₁ hcompat hn).2.2.1

/-- Coupling identity $C_n B_n + (t - \lambda) P_n = t J_{t \cdot 4^n}$ for all `1 ≤ n`. -/
theorem cMat_mul_bMat_add {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    {k lam : ℕ}
    (hA₁ : A₁ * A₁ + ((t : ℤ) - lam) • A₁ =
      (t : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    (hcompat : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    cMat C₁ n * bMat B₁ n + ((t : ℤ) - lam) • pMat t n ℤ =
      (t : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ n)) (Fin (t * 4 ^ n)) ℤ :=
  (simultaneous_equations hA₁ hcompat hn).2.2.2

namespace IsStep2Compatible

variable {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
  {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}

/-- Dot-notation wrapper for `aMat_sq_add`. -/
theorem aMat_sq_add (h : IsStep2Compatible A₁ B₁ C₁ k lam)
    (hA₁ : A₁ * A₁ + ((t : ℤ) - lam) • A₁ =
      (t : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    aMat A₁ B₁ C₁ n * aMat A₁ B₁ C₁ n + ((t : ℤ) - lam) • aMat A₁ B₁ C₁ n =
      (t : ℤ) • AssociationScheme.allOnes (Fin (vSeq v t n)) ℤ :=
  Papers.arxiv_2509_25425.aMat_sq_add hA₁ h hn

/-- Dot-notation wrapper for `aMat_mul_bMat_add`. -/
theorem aMat_mul_bMat_add (h : IsStep2Compatible A₁ B₁ C₁ k lam)
    (hA₁ : A₁ * A₁ + ((t : ℤ) - lam) • A₁ =
      (t : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    aMat A₁ B₁ C₁ n * bMat B₁ n + ((t : ℤ) - lam) • bMat B₁ n =
      (t : ℤ) • Matrix.rectAllOnes (Fin (vSeq v t n)) (Fin (t * 4 ^ n)) ℤ :=
  Papers.arxiv_2509_25425.aMat_mul_bMat_add hA₁ h hn

/-- Dot-notation wrapper for `cMat_mul_aMat_add`. -/
theorem cMat_mul_aMat_add (h : IsStep2Compatible A₁ B₁ C₁ k lam)
    (hA₁ : A₁ * A₁ + ((t : ℤ) - lam) • A₁ =
      (t : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    cMat C₁ n * aMat A₁ B₁ C₁ n + ((t : ℤ) - lam) • cMat C₁ n =
      (t : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ n)) (Fin (vSeq v t n)) ℤ :=
  Papers.arxiv_2509_25425.cMat_mul_aMat_add hA₁ h hn

/-- Dot-notation wrapper for `cMat_mul_bMat_add`. -/
theorem cMat_mul_bMat_add (h : IsStep2Compatible A₁ B₁ C₁ k lam)
    (hA₁ : A₁ * A₁ + ((t : ℤ) - lam) • A₁ =
      (t : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    cMat C₁ n * bMat B₁ n + ((t : ℤ) - lam) • pMat t n ℤ =
      (t : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ n)) (Fin (t * 4 ^ n)) ℤ :=
  Papers.arxiv_2509_25425.cMat_mul_bMat_add hA₁ h hn

end IsStep2Compatible

end SimultaneousInduction

/-! ### 5. Main Theorem: Matrix and digraph DSRG sequence -/

section MainTheorem

/-- Matrix DSRG verification for `aMat A₁ B₁ C₁ n` for all `1 ≤ n`. -/
theorem aMat_isDSRGMatrix {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    {k lam : ℕ} (hA₁ : IsDSRGMatrix A₁ v k t lam t)
    (hcompat : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    IsDSRGMatrix (aMat A₁ B₁ C₁ n) (vSeq v t n) (kSeq k t n) t lam t := by
  rw [isDSRGMatrix_mu_eq_t_iff] at hA₁ ⊢
  obtain ⟨_, hsq, hAJ, hJA⟩ := hA₁
  have hrowA : A₁.HasConstRowSum (k : ℤ) := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · rw [Matrix.hasConstRowSum_iff]
      intro i
      exact Fin.elim0 i
    · rw [← Matrix.rectAllOnes_eq_allOnes] at hAJ
      exact hasConstRowSum_of_mul_rectAllOnes hv hAJ
  have hcolA : A₁ᵀ.HasConstRowSum (k : ℤ) := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · rw [Matrix.hasConstRowSum_iff]
      intro j
      exact Fin.elim0 j
    · rw [← Matrix.rectAllOnes_eq_allOnes] at hJA
      exact hasConstRowSum_transpose_of_rectAllOnes_mul hv hJA
  refine ⟨Fintype.card_fin _, aMat_sq_add hsq hcompat hn,
    aMat_mul_allOnes hrowA hcompat.hasConstRowSum_bMat hcompat.hasConstRowSum_cMat hn,
    allOnes_mul_aMat hcolA hcompat.hasConstRowSum_transpose_bMat hcompat.colBlock hn⟩

/-- Infinite sequence of digraphs $G_n$ on `vSeq v t n` vertices constructed from a base digraph
`G₁` and coupling matrices `B₁`, `C₁`. -/
noncomputable def dsrgSeq {v t : ℕ} (G₁ : Digraph (Fin v))
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (n : ℕ) : Digraph (Fin (vSeq v t n)) :=
  digraphOfAdjMatrix (aMat (G₁.adjMatrix ℤ) B₁ C₁ n)

/-- Definitional unfolding of `dsrgSeq`. -/
theorem dsrgSeq_def {v t : ℕ} (G₁ : Digraph (Fin v))
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (n : ℕ) :
    dsrgSeq G₁ B₁ C₁ n = digraphOfAdjMatrix (aMat (G₁.adjMatrix ℤ) B₁ C₁ n) :=
  rfl

/-- Adjacency characterization for `dsrgSeq`. -/
@[simp, grind =]
theorem dsrgSeq_adj {v t : ℕ} (G₁ : Digraph (Fin v))
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (n : ℕ) (x y : Fin (vSeq v t n)) :
    (dsrgSeq G₁ B₁ C₁ n).Adj x y ↔ aMat (G₁.adjMatrix ℤ) B₁ C₁ n x y = 1 :=
  .rfl

/-- Main theorem: if `G₁` is a `(v, k, t, lam, t)`-DSRG and `(B₁, C₁)` satisfies
`IsStep2Compatible (G₁.adjMatrix ℤ) B₁ C₁ k lam`, then for every `1 ≤ n`, `dsrgSeq G₁ B₁ C₁ n`
is a `(vSeq v t n, kSeq k t n, t, lam, t)`-DSRG. -/
theorem dsrgSeq_isDSRGWith {v k t lam : ℕ} {G₁ : Digraph (Fin v)}
    (hG₁ : G₁.IsDSRGWith v k t lam t)
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hcompat : IsStep2Compatible (G₁.adjMatrix ℤ) B₁ C₁ k lam)
    {n : ℕ} (hn : 1 ≤ n) :
    (dsrgSeq G₁ B₁ C₁ n).IsDSRGWith (vSeq v t n) (kSeq k t n) t lam t := by
  have hloop : G₁.IsLoopless := hG₁.isLoopless
  have hA₁_mat : IsDSRGMatrix (G₁.adjMatrix ℤ) v k t lam t :=
    (isDSRGMatrix_adjMatrix_iff (Fintype.card_fin v) hloop ℤ).mp hG₁
  have hzo_A₁ : AssociationScheme.IsZeroOneMatrix (G₁.adjMatrix ℤ) := by
    intro i j
    by_cases hij : G₁.Adj i j
    · exact Or.inr (Digraph.adjMatrix_apply_of_adj hij)
    · exact Or.inl (Digraph.adjMatrix_apply_of_not_adj hij)
  have hdiag_A₁ : ∀ i : Fin v, G₁.adjMatrix ℤ i i = 0 := fun i ↦
    Digraph.adjMatrix_apply_of_not_adj (hloop.not_adj_self i)
  exact isDSRGWith_digraphOfAdjMatrix (Fintype.card_fin _)
    (isZeroOneMatrix_aMat hzo_A₁ hcompat.isZeroOneMatrix_bMat hcompat.isZeroOneMatrix_cMat n)
    (aMat_diag_eq_zero B₁ C₁ hdiag_A₁ hn)
    (aMat_isDSRGMatrix hA₁_mat hcompat hn)

/-- Proper DSRG preservation: if `G₁` is a proper `(v, k, t, lam, t)`-DSRG and `(B₁, C₁)`
satisfies `IsStep2Compatible (G₁.adjMatrix ℤ) B₁ C₁ k lam`, then for every `1 ≤ n`,
`dsrgSeq G₁ B₁ C₁ n` is a proper `(vSeq v t n, kSeq k t n, t, lam, t)`-DSRG. -/
theorem dsrgSeq_isProperDSRGWith {v k t lam : ℕ} {G₁ : Digraph (Fin v)}
    (hG₁ : G₁.IsProperDSRGWith v k t lam t)
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hcompat : IsStep2Compatible (G₁.adjMatrix ℤ) B₁ C₁ k lam)
    {n : ℕ} (hn : 1 ≤ n) :
    (dsrgSeq G₁ B₁ C₁ n).IsProperDSRGWith (vSeq v t n) (kSeq k t n) t lam t :=
  ⟨dsrgSeq_isDSRGWith hG₁.isDSRGWith hcompat hn, hG₁.t_pos,
    Nat.lt_of_lt_of_le hG₁.t_lt_k (Nat.le_add_right k ((2 ^ n - 2) * t))⟩

end MainTheorem

end Papers.arxiv_2509_25425
