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

public import Papers.arxiv_2509_25425.StepTwoAndAuxiliary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Recursive Coupling Matrix Sequences `B_n` and `C_n`

This module defines the recursive sequences of coupling matrices $B_n$ and $C_n$ and their
associated order and degree parameter sequences $v_n$ and $k_n$, and establishes their
structural invariants:

1. **Dimension and degree sequences**: `vSeq v t n` and `kSeq k t n`, base values at $n = 1, 2$,
   recurrence identities (`vSeq_succ`, `kSeq_succ`), and block-dimension divisibility helpers
   (`bMat_block_dim`, `two_pow_dvd_t_mul_four_pow`, `t_mul_four_pow_div_two_pow`,
   `bMat_succ_row_dim`, `bMat_succ_col_dim`, `cMat_succ_row_dim`, `cMat_succ_col_dim`).
2. **Recursive sequences `bMat` and `cMat`**: recursive definitions from base matrices $B_1, C_1$
   and auxiliary matrices $P_n$, right-associated Kronecker recurrence forms via
   `Matrix.kroneckerReindex`, and $\{0, 1\}$-matrix preservation.
3. **Row-block invariance**: `rowBlock` extraction, agreement of the leading row block with row
   truncation $\alpha_K$, the decomposition $C_n = J_{2^n, 1} \otimes \alpha_{2^n}(C_n)$ for
   $n \ge 2$ (`cMat_eq_kroneckerReindex_alpha`), and invariance across all $2^n$ row blocks.
4. **Row and column sums**: constant row sums (`Matrix.HasConstRowSum`) $t \cdot 2^n$ for $B_n$
   and $k_n$ for $C_n$, and constant column sums (via transpose) $k_n$ for $B_n$ and $t \cdot 2^n$
   for $C_n$.
5. **Blockiness and rectangular all-ones products**: propagation of `HasUniqueOnesRowBlock` to
   $B_n$ and `HasColBlockSum` to $C_n$, yielding $B_n C_n = t J_{v_n}$,
   $B_n P_n = t J_{v_n, t \cdot 4^n}$, and $P_n C_n = t J_{t \cdot 4^n, v_n}$ for all $n \ge 1$.

## Source correspondence

Formalizes the parameter sequences $v_n, k_n$, the recursive matrix sequences $B_n, C_n$, row-block
invariance of $C_n$, row/column sum invariants, and blockiness product identities from
`arXiv:2509.25425`.

## Formalization Notes

None.
-/

@[expose] public section

open AssociationScheme
open scoped Matrix Kronecker

namespace Papers.arxiv_2509_25425

/-! ### 1. Dimension and degree parameter sequences -/

section Parameters

/-- Vertex-order sequence $v_n = (v + (2^{n+1} - 4) t) 2^{n-1}$ for $n \ge 1$. -/
def vSeq (v t n : ℕ) : ℕ :=
  (v + (2 ^ (n + 1) - 4) * t) * 2 ^ (n - 1)

/-- Degree sequence $k_n = k + (2^n - 2) t$ for $n \ge 1$. -/
def kSeq (k t n : ℕ) : ℕ :=
  k + (2 ^ n - 2) * t

/-- Definitional unfolding of `vSeq`. -/
theorem vSeq_def (v t n : ℕ) :
    vSeq v t n = (v + (2 ^ (n + 1) - 4) * t) * 2 ^ (n - 1) :=
  rfl

/-- Definitional unfolding of `kSeq`. -/
theorem kSeq_def (k t n : ℕ) :
    kSeq k t n = k + (2 ^ n - 2) * t :=
  rfl

/-- Base value `vSeq v t 1 = v`. -/
@[simp]
theorem vSeq_one (v t : ℕ) : vSeq v t 1 = v := by
  simp [vSeq]

/-- Second value `vSeq v t 2 = 2 * v + 8 * t`. -/
@[simp]
theorem vSeq_two (v t : ℕ) : vSeq v t 2 = 2 * v + 8 * t := by
  simp [vSeq]
  ring

/-- Recurrence relation `vSeq v t (n + 1) = 2 * vSeq v t n + 2 * (t * 4 ^ n)` for `1 ≤ n`. -/
theorem vSeq_succ (v t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    vSeq v t (n + 1) = 2 * vSeq v t n + 2 * (t * 4 ^ n) := by
  simp only [vSeq, Nat.add_sub_cancel]
  have h4a : 4 ≤ 2 ^ (n + 1) := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4b : 4 ≤ 2 ^ (n + 2) := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2n : (2 ^ n : ℤ) = 2 ^ (n - 1) * 2 := by
    exact_mod_cast (by rw [← pow_succ, Nat.sub_add_cancel hn] : 2 ^ n = 2 ^ (n - 1) * 2)
  zify [h4a, h4b]
  rw [show (4 : ℤ) = 2 * 2 from rfl, mul_pow, pow_succ 2 (n + 1), pow_succ 2 n, h2n]
  ring

/-- Base value `kSeq k t 1 = k`. -/
@[simp]
theorem kSeq_one (k t : ℕ) : kSeq k t 1 = k := by
  simp [kSeq]

/-- Second value `kSeq k t 2 = k + 2 * t`. -/
@[simp]
theorem kSeq_two (k t : ℕ) : kSeq k t 2 = k + 2 * t := by
  simp [kSeq]

/-- Recurrence relation `kSeq k t (n + 1) = kSeq k t n + t * 2 ^ n` for `1 ≤ n`. -/
theorem kSeq_succ (k t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    kSeq k t (n + 1) = kSeq k t n + t * 2 ^ n := by
  simp only [kSeq]
  have h2a : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have h2b : 2 ≤ 2 ^ (n + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  zify [h2a, h2b]
  rw [pow_succ 2 n]
  ring

/-- Block factorization `t * 4 ^ n = 2 ^ n * (t * 2 ^ n)`. -/
theorem bMat_block_dim (t n : ℕ) : t * 4 ^ n = 2 ^ n * (t * 2 ^ n) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
  ring

/-- Divisibility of `t * 4 ^ n` by `2 ^ n`. -/
theorem two_pow_dvd_t_mul_four_pow (t n : ℕ) : 2 ^ n ∣ t * 4 ^ n :=
  ⟨t * 2 ^ n, bMat_block_dim t n⟩

/-- Quotient identity `(t * 4 ^ n) / 2 ^ n = t * 2 ^ n`. -/
theorem t_mul_four_pow_div_two_pow (t n : ℕ) : (t * 4 ^ n) / 2 ^ n = t * 2 ^ n := by
  rw [bMat_block_dim, Nat.mul_div_right _ (by positivity)]

end Parameters

/-! ### 2. Private cast and Kronecker helpers -/

section Helpers

private theorem vStack_castSize {m₁ m₂ m₁' m₂' n n' : ℕ}
    (hm₁ : m₁ = m₁') (hm₂ : m₂ = m₂') (hn : n = n') {R : Type*}
    (A : Matrix (Fin m₁) (Fin n) R) (B : Matrix (Fin m₂) (Fin n) R) :
    vStack (castSize hm₁ hn A) (castSize hm₂ hn B) =
      castSize (congrArg₂ (· + ·) hm₁ hm₂) hn (vStack A B) := by
  subst hm₁ hm₂ hn
  rfl

private theorem hStack_castSize {m m' n₁ n₂ n₁' n₂' : ℕ}
    (hm : m = m') (hn₁ : n₁ = n₁') (hn₂ : n₂ = n₂') {R : Type*}
    (A : Matrix (Fin m) (Fin n₁) R) (B : Matrix (Fin m) (Fin n₂) R) :
    hStack (castSize hm hn₁ A) (castSize hm hn₂ B) =
      castSize hm (congrArg₂ (· + ·) hn₁ hn₂) (hStack A B) := by
  subst hm hn₁ hn₂
  rfl

private theorem kroneckerReindex_assoc' {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} {R : Type*} [Semigroup R]
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (C : Matrix (Fin m₃) (Fin n₃) R) :
    Matrix.kroneckerReindex (Matrix.kroneckerReindex A B) C =
      castSize (Nat.mul_assoc m₁ m₂ m₃).symm (Nat.mul_assoc n₁ n₂ n₃).symm
        (Matrix.kroneckerReindex A (Matrix.kroneckerReindex B C)) := by
  rw [← kroneckerReindex_assoc, castSize_trans, castSize_rfl]

private theorem isZeroOneMatrix_one (n : ℕ) (R : Type*) [Zero R] [One R] :
    AssociationScheme.IsZeroOneMatrix (1 : Matrix (Fin n) (Fin n) R) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem isZeroOneMatrix_reversal (n : ℕ) (R : Type*) [Zero R] [One R] :
    AssociationScheme.IsZeroOneMatrix (Matrix.reversal n R) := by
  intro i j
  by_cases h : Fin.rev i = j
  · exact Or.inr (by simp [Matrix.reversal_apply, h])
  · exact Or.inl (by simp [Matrix.reversal_apply, h])

private theorem alpha_kroneckerReindex_rectAllOnes_left' {s q l : ℕ} (hs : 0 < s) {R : Type*}
    [MulOneClass R] (Z : Matrix (Fin q) (Fin l) R) :
    alpha s (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin s) (Fin 1) R) Z) =
      castSize (Nat.mul_div_right q hs).symm (Nat.one_mul l).symm Z := by
  have h := alpha_kroneckerReindex_rectAllOnes_left hs Z
  conv_rhs => rw [← h]
  rw [castSize_trans, castSize_rfl]

private theorem kroneckerReindex_hStack_right {m p q₁ q₂ : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin m) (Fin 1) R) (B : Matrix (Fin p) (Fin q₁) R)
    (C : Matrix (Fin p) (Fin q₂) R) :
    hStack (Matrix.kroneckerReindex A B) (Matrix.kroneckerReindex A C) =
      castSize rfl (by ring : 1 * (q₁ + q₂) = 1 * q₁ + 1 * q₂)
        (Matrix.kroneckerReindex A (hStack B C)) := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  by_cases hj : j.val < 1 * q₁
  · have hj₁ : j.val < q₁ := by omega
    have hjL : (⟨j.val, hj⟩ : Fin (1 * q₁)) =
        finProdFinEquiv ((0 : Fin 1), ⟨j.val, hj₁⟩) := by
      ext
      change j.val = j.val + q₁ * 0
      omega
    have hjR : (⟨j.val, (by omega : j.val < 1 * (q₁ + q₂))⟩ : Fin (1 * (q₁ + q₂))) =
        finProdFinEquiv ((0 : Fin 1), ⟨j.val, by omega⟩) := by
      ext
      change j.val = j.val + (q₁ + q₂) * 0
      omega
    rw [hStack_apply_lt _ _ _ _ hj, hjL, Matrix.kroneckerReindex_apply_finProdFinEquiv,
      castSize_apply, hjR, Matrix.kroneckerReindex_apply_finProdFinEquiv,
      hStack_apply_lt _ _ _ _ hj₁]
  · have hj₁ : q₁ ≤ j.val := by omega
    have hjL : (⟨j.val - 1 * q₁, by omega⟩ : Fin (1 * q₂)) =
        finProdFinEquiv ((0 : Fin 1), ⟨j.val - q₁, by omega⟩) := by
      ext
      change j.val - 1 * q₁ = (j.val - q₁) + q₂ * 0
      omega
    have hjR : (⟨j.val, (by omega : j.val < 1 * (q₁ + q₂))⟩ : Fin (1 * (q₁ + q₂))) =
        finProdFinEquiv ((0 : Fin 1), ⟨j.val, by omega⟩) := by
      ext
      change j.val = j.val + (q₁ + q₂) * 0
      omega
    rw [hStack_apply_ge _ _ _ _ (Nat.not_lt.mp hj), hjL,
      Matrix.kroneckerReindex_apply_finProdFinEquiv, castSize_apply, hjR,
      Matrix.kroneckerReindex_apply_finProdFinEquiv, hStack_apply_ge _ _ _ _ hj₁]

private theorem hasUniqueOnesRowBlock_cast {m₁ m₂ K₁ L₁ K₂ L₂ : ℕ}
    (hm : m₁ = m₂) (hK : K₁ = K₂) (hL : L₁ = L₂) (hn : K₁ * L₁ = K₂ * L₂)
    {R : Type*} [Zero R] [One R] {M : Matrix (Fin m₁) (Fin (K₁ * L₁)) R}
    (hM : HasUniqueOnesRowBlock M) :
    HasUniqueOnesRowBlock (castSize hm hn M) := by
  subst hm hK hL
  exact hM

private theorem hasColBlockSum_cast {K₁ L₁ n₁ K₂ L₂ n₂ : ℕ}
    (hK : K₁ = K₂) (hL : L₁ = L₂) (hm : K₁ * L₁ = K₂ * L₂) (hn : n₁ = n₂)
    {R : Type*} [Zero R] [One R] [AddCommMonoid R]
    {M : Matrix (Fin (K₁ * L₁)) (Fin n₁) R} {c : R}
    (hM : HasColBlockSum M c) :
    HasColBlockSum (castSize hm hn M) c := by
  subst hK hL hn
  exact hM

end Helpers

/-! ### 3. Recursive sequences `bMat` and `cMat` -/

section Sequences

private def bMatAux {v t : ℕ} (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) :
    (n : ℕ) → Matrix (Fin (vSeq v t n)) (Fin (t * 4 ^ n)) ℤ
  | 0 => 0
  | 1 => castSize (vSeq_one v t).symm (by ring) B₁
  | k + 2 =>
    castSize
        (by
          rw [vSeq_succ v t (n := k + 1) (by omega)]
          ring)
        (by
          rw [pow_succ 4 (k + 1)]
          ring)
      (vStack
        (Matrix.kroneckerReindex
          (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ) (bMatAux B₁ (k + 1)))
          (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))
        (Matrix.kroneckerReindex
          (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) (pMat t (k + 1) ℤ))
          (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ)))

private def cMatAux {v t : ℕ} (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) :
    (n : ℕ) → Matrix (Fin (t * 4 ^ n)) (Fin (vSeq v t n)) ℤ
  | 0 => 0
  | 1 => castSize (by ring) (vSeq_one v t).symm C₁
  | k + 2 =>
    castSize
        (by
          rw [t_mul_four_pow_div_two_pow, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow,
            pow_succ 2 (k + 1)]
          ring)
        (by rw [vSeq_succ v t (n := k + 1) (by omega)])
      (hStack
        (Matrix.kroneckerReindex
          (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (k + 2))) (Fin 1) ℤ)
            (1 : Matrix (Fin 2) (Fin 2) ℤ))
          (alpha (2 ^ (k + 1)) (cMatAux C₁ (k + 1))))
        (Matrix.kroneckerReindex
          (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (k + 2))) (Fin 1) ℤ)
            (1 : Matrix (Fin 2) (Fin 2) ℤ))
          (alpha (2 ^ (k + 1)) (pMat t (k + 1) ℤ))))

/-- Recursive sequence of $v_n \times (t \cdot 4^n)$ coupling matrices $B_n$ starting from
$B_1$ and $B_{n+1} = \begin{pmatrix} K_2 \otimes B_n \otimes J_{1, 2} \\
I_2 \otimes P_n \otimes J_{1, 2} \end{pmatrix}$ for $n \ge 1$. -/
def bMat {v t : ℕ} (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (n : ℕ) :
    Matrix (Fin (vSeq v t n)) (Fin (t * 4 ^ n)) ℤ :=
  Nat.rec
    (motive := fun m ↦ Matrix (Fin (vSeq v t m)) (Fin (t * 4 ^ m)) ℤ)
    0
    (fun m prev ↦
      match m with
      | 0 => castSize (vSeq_one v t).symm (by ring) B₁
      | k + 1 =>
        castSize
            (by
              rw [vSeq_succ v t (Nat.le_add_left 1 k)]
              ring)
            (by
              rw [pow_succ 4 (k + 1)]
              ring)
          (vStack
            (Matrix.kroneckerReindex (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ) prev)
              (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))
            (Matrix.kroneckerReindex
              (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) (pMat t (k + 1) ℤ))
              (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))))
    n

/-- Recursive sequence of $(t \cdot 4^n) \times v_n$ coupling matrices $C_n$ starting from
$C_1$ and $C_{n+1} = \begin{pmatrix} J_{2^{n+1}, 1} \otimes I_2 \otimes \alpha_{2^n}(C_n) &
J_{2^{n+1}, 1} \otimes I_2 \otimes \alpha_{2^n}(P_n) \end{pmatrix}$ for $n \ge 1$. -/
def cMat {v t : ℕ} (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) (n : ℕ) :
    Matrix (Fin (t * 4 ^ n)) (Fin (vSeq v t n)) ℤ :=
  Nat.rec
    (motive := fun m ↦ Matrix (Fin (t * 4 ^ m)) (Fin (vSeq v t m)) ℤ)
    0
    (fun m prev ↦
      match m with
      | 0 => castSize (by ring) (vSeq_one v t).symm C₁
      | k + 1 =>
        castSize
            (by
              rw [t_mul_four_pow_div_two_pow, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow,
                pow_succ 2 (k + 1)]
              ring)
            (by rw [vSeq_succ v t (Nat.le_add_left 1 k)])
          (hStack
            (Matrix.kroneckerReindex
              (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (k + 2))) (Fin 1) ℤ)
                (1 : Matrix (Fin 2) (Fin 2) ℤ))
              (alpha (2 ^ (k + 1)) prev))
            (Matrix.kroneckerReindex
              (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (k + 2))) (Fin 1) ℤ)
                (1 : Matrix (Fin 2) (Fin 2) ℤ))
              (alpha (2 ^ (k + 1)) (pMat t (k + 1) ℤ)))))
    n

private theorem bMat_eq_bMatAux {v t : ℕ} (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (n : ℕ) :
    bMat B₁ n = bMatAux B₁ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      change castSize _ _
          (vStack
            (Matrix.kroneckerReindex
              (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ) (bMat B₁ (k + 1)))
              (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))
            (Matrix.kroneckerReindex
              (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) (pMat t (k + 1) ℤ))
              (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))) =
        bMatAux B₁ (k + 2)
      rw [ih]
      rfl

private theorem cMat_eq_cMatAux {v t : ℕ} (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) (n : ℕ) :
    cMat C₁ n = cMatAux C₁ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      change castSize _ _
          (hStack
            (Matrix.kroneckerReindex
              (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (k + 2))) (Fin 1) ℤ)
                (1 : Matrix (Fin 2) (Fin 2) ℤ))
              (alpha (2 ^ (k + 1)) (cMat C₁ (k + 1))))
            (Matrix.kroneckerReindex
              (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (k + 2))) (Fin 1) ℤ)
                (1 : Matrix (Fin 2) (Fin 2) ℤ))
              (alpha (2 ^ (k + 1)) (pMat t (k + 1) ℤ)))) =
        cMatAux C₁ (k + 2)
      rw [ih]
      rfl

/-- Row-dimension recurrence for `bMat B₁ (n + 1)`. -/
theorem bMat_succ_row_dim (v t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (2 * vSeq v t n) * 1 + (2 * (t * 4 ^ n)) * 1 = vSeq v t (n + 1) := by
  rw [vSeq_succ v t hn]
  ring

/-- Column-dimension recurrence for `bMat B₁ (n + 1)`. -/
theorem bMat_succ_col_dim (t n : ℕ) :
    (2 * (t * 4 ^ n)) * 2 = t * 4 ^ (n + 1) := by
  rw [pow_succ 4 n]
  ring

/-- Row-dimension recurrence for `cMat C₁ (n + 1)`. -/
theorem cMat_succ_row_dim (t n : ℕ) :
    (2 ^ (n + 1) * 2) * ((t * 4 ^ n) / 2 ^ n) = t * 4 ^ (n + 1) := by
  rw [t_mul_four_pow_div_two_pow, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow, pow_succ 2 n]
  ring

/-- Column-dimension recurrence for `cMat C₁ (n + 1)`. -/
theorem cMat_succ_col_dim (v t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (1 * 2) * vSeq v t n + (1 * 2) * (t * 4 ^ n) = vSeq v t (n + 1) := by
  rw [vSeq_succ v t hn]

/-- Base case `bMat B₁ 1 = castSize (vSeq_one v t).symm (by ring) B₁`. -/
theorem bMat_one {v t : ℕ} (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) :
    bMat B₁ 1 = castSize (vSeq_one v t).symm (by ring) B₁ := by
  rw [bMat_eq_bMatAux, bMatAux]

/-- Recurrence relation for `bMat B₁ (n + 1)` when `1 ≤ n`. -/
theorem bMat_succ {v t : ℕ} (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) {n : ℕ} (hn : 1 ≤ n) :
    bMat B₁ (n + 1) =
      castSize (bMat_succ_row_dim v t hn) (bMat_succ_col_dim t n)
        (vStack
          (Matrix.kroneckerReindex (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ) (bMat B₁ n))
            (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))
          (Matrix.kroneckerReindex
            (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) (pMat t n ℤ))
            (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [bMat_eq_bMatAux, bMatAux, ← bMat_eq_bMatAux]

/-- Right-associated Kronecker form of `bMat B₁ (n + 1)` when `1 ≤ n`. -/
theorem bMat_succ_kroneckerReindex_right {v t : ℕ} (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    bMat B₁ (n + 1) =
      castSize (by rw [vSeq_succ v t hn]; ring) (by rw [pow_succ 4 n]; ring)
        (vStack
          (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ)
            (Matrix.kroneckerReindex (bMat B₁ n) (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ)))
          (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ)
            (Matrix.kroneckerReindex (pMat t n ℤ) (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ)))) := by
  rw [bMat_succ B₁ hn,
    kroneckerReindex_assoc' (Matrix.reversal 2 ℤ) (bMat B₁ n)
      (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ),
    kroneckerReindex_assoc' (1 : Matrix (Fin 2) (Fin 2) ℤ) (pMat t n ℤ)
      (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ),
    vStack_castSize, castSize_trans]

/-- Base case `cMat C₁ 1 = castSize (by ring) (vSeq_one v t).symm C₁`. -/
theorem cMat_one {v t : ℕ} (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) :
    cMat C₁ 1 = castSize (by ring) (vSeq_one v t).symm C₁ := by
  rw [cMat_eq_cMatAux, cMatAux]

/-- Recurrence relation for `cMat C₁ (n + 1)` when `1 ≤ n`. -/
theorem cMat_succ {v t : ℕ} (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) {n : ℕ} (hn : 1 ≤ n) :
    cMat C₁ (n + 1) =
      castSize (cMat_succ_row_dim t n) (cMat_succ_col_dim v t hn)
        (hStack
          (Matrix.kroneckerReindex
            (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (n + 1))) (Fin 1) ℤ)
              (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (alpha (2 ^ n) (cMat C₁ n)))
          (Matrix.kroneckerReindex
            (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (n + 1))) (Fin 1) ℤ)
              (1 : Matrix (Fin 2) (Fin 2) ℤ))
            (alpha (2 ^ n) (pMat t n ℤ)))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [cMat_eq_cMatAux, cMatAux, ← cMat_eq_cMatAux]

/-- Right-associated Kronecker form of `cMat C₁ (n + 1)` when `1 ≤ n`. -/
theorem cMat_succ_kroneckerReindex_right {v t : ℕ} (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    {n : ℕ} (hn : 1 ≤ n) :
    cMat C₁ (n + 1) =
      castSize
          (by
            rw [t_mul_four_pow_div_two_pow, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow,
              pow_succ 2 n]
            ring)
          (by rw [vSeq_succ v t hn]; ring)
        (hStack
          (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (n + 1))) (Fin 1) ℤ)
            (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) (alpha (2 ^ n) (cMat C₁ n))))
          (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (n + 1))) (Fin 1) ℤ)
            (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ)
              (alpha (2 ^ n) (pMat t n ℤ))))) := by
  rw [cMat_succ C₁ hn,
    kroneckerReindex_assoc' (Matrix.rectAllOnes (Fin (2 ^ (n + 1))) (Fin 1) ℤ)
      (1 : Matrix (Fin 2) (Fin 2) ℤ) (alpha (2 ^ n) (cMat C₁ n)),
    kroneckerReindex_assoc' (Matrix.rectAllOnes (Fin (2 ^ (n + 1))) (Fin 1) ℤ)
      (1 : Matrix (Fin 2) (Fin 2) ℤ) (alpha (2 ^ n) (pMat t n ℤ)),
    hStack_castSize, castSize_trans]

/-- Every matrix `bMat B₁ n` is a $\{0, 1\}$-matrix whenever `B₁` is a $\{0, 1\}$-matrix. -/
theorem isZeroOneMatrix_bMat {v t : ℕ} {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ}
    (hB₁ : AssociationScheme.IsZeroOneMatrix B₁) (n : ℕ) :
    AssociationScheme.IsZeroOneMatrix (bMat B₁ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro i j
    rw [bMat_eq_bMatAux, bMatAux]
    exact Or.inl rfl
  · induction n, hn using Nat.le_induction with
    | base =>
      rw [bMat_one]
      exact isZeroOneMatrix_castSize _ _ hB₁
    | succ m hm ih =>
      rw [bMat_succ B₁ hm]
      refine isZeroOneMatrix_castSize _ _ (isZeroOneMatrix_vStack ?_ ?_)
      · exact isZeroOneMatrix_kroneckerReindex
          (isZeroOneMatrix_kroneckerReindex (isZeroOneMatrix_reversal 2 ℤ) ih)
          (Matrix.isZeroOneMatrix_rectAllOnes (Fin 1) (Fin 2) ℤ)
      · exact isZeroOneMatrix_kroneckerReindex
          (isZeroOneMatrix_kroneckerReindex (isZeroOneMatrix_one 2 ℤ) (isZeroOneMatrix_pMat t m ℤ))
          (Matrix.isZeroOneMatrix_rectAllOnes (Fin 1) (Fin 2) ℤ)

/-- Every matrix `cMat C₁ n` is a $\{0, 1\}$-matrix whenever `C₁` is a $\{0, 1\}$-matrix. -/
theorem isZeroOneMatrix_cMat {v t : ℕ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hC₁ : AssociationScheme.IsZeroOneMatrix C₁) (n : ℕ) :
    AssociationScheme.IsZeroOneMatrix (cMat C₁ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro i j
    rw [cMat_eq_cMatAux, cMatAux]
    exact Or.inl rfl
  · induction n, hn using Nat.le_induction with
    | base =>
      rw [cMat_one]
      exact isZeroOneMatrix_castSize _ _ hC₁
    | succ m hm ih =>
      rw [cMat_succ C₁ hm]
      refine isZeroOneMatrix_castSize _ _ (isZeroOneMatrix_hStack ?_ ?_)
      · exact isZeroOneMatrix_kroneckerReindex
          (isZeroOneMatrix_kroneckerReindex
            (Matrix.isZeroOneMatrix_rectAllOnes (Fin (2 ^ (m + 1))) (Fin 1) ℤ)
            (isZeroOneMatrix_one 2 ℤ))
          (alpha_isZeroOneMatrix (2 ^ m) ih)
      · exact isZeroOneMatrix_kroneckerReindex
          (isZeroOneMatrix_kroneckerReindex
            (Matrix.isZeroOneMatrix_rectAllOnes (Fin (2 ^ (m + 1))) (Fin 1) ℤ)
            (isZeroOneMatrix_one 2 ℤ))
          (alpha_isZeroOneMatrix (2 ^ m) (isZeroOneMatrix_pMat t m ℤ))

end Sequences

/-! ### 4. Row-block extraction and invariance of `C_n` for `n ≥ 2` -/

section RowBlockInvariance

/-- Extract the `b`-th contiguous row block of height `L` from a `(K * L) × n` matrix `M`. -/
def rowBlock {K L n : ℕ} {R : Type*} (b : Fin K)
    (M : Matrix (Fin (K * L)) (Fin n) R) : Matrix (Fin L) (Fin n) R :=
  Matrix.of fun r j ↦ M (finProdFinEquiv (b, r)) j

/-- Definitional unfolding of `rowBlock`. -/
theorem rowBlock_def {K L n : ℕ} {R : Type*} (b : Fin K)
    (M : Matrix (Fin (K * L)) (Fin n) R) :
    rowBlock b M = Matrix.of fun r j ↦ M (finProdFinEquiv (b, r)) j :=
  rfl

/-- Entrywise evaluation of `rowBlock b M`. -/
@[simp, grind =]
theorem rowBlock_apply {K L n : ℕ} {R : Type*} (b : Fin K)
    (M : Matrix (Fin (K * L)) (Fin n) R) (r : Fin L) (j : Fin n) :
    rowBlock b M r j = M (finProdFinEquiv (b, r)) j :=
  rfl

/-- For `0 < K`, the row truncation `alpha K M` agrees with the `0`-th row block of `M`. -/
theorem rowBlock_zero_eq_alpha {K L n : ℕ} (hK : 0 < K) {R : Type*}
    (M : Matrix (Fin (K * L)) (Fin n) R) :
    alpha K M = castSize (Nat.mul_div_right L hK).symm rfl (rowBlock ⟨0, hK⟩ M) := by
  ext r j
  rw [alpha_apply, castSize_apply, rowBlock_apply]
  congr 1

private theorem rowBlock_kroneckerReindex_rectAllOnes_left {K L n : ℕ} (b : Fin K) {R : Type*}
    [MulOneClass R] (Z : Matrix (Fin L) (Fin n) R) :
    rowBlock b (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) R) Z) =
      castSize rfl (Nat.one_mul n).symm Z := by
  ext r j
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  fin_cases j₁
  rw [rowBlock_apply, Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.rectAllOnes_apply,
    one_mul, castSize_apply]
  congr 1

private theorem rowBlock_castSize {K L₁ L₂ n₁ n₂ : ℕ} (hL : L₁ = L₂) (hn : n₁ = n₂)
    {R : Type*} (b : Fin K) (M : Matrix (Fin (K * L₁)) (Fin n₁) R) :
    rowBlock b (castSize (congrArg (K * ·) hL) hn M) = castSize hL hn (rowBlock b M) := by
  subst hL hn
  rfl

/-- For every `n ≥ 2`, `cMat C₁ n` factors as `J_{2^n, 1} ⊗ α_{2^n}(C_n)`. -/
theorem cMat_eq_kroneckerReindex_alpha {v t : ℕ} (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    {n : ℕ} (hn : 2 ≤ n) :
    cMat C₁ n =
      castSize (by rw [t_mul_four_pow_div_two_pow, ← bMat_block_dim])
          (Nat.one_mul (vSeq v t n))
        (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ n)) (Fin 1) ℤ)
          (alpha (2 ^ n) (cMat C₁ n))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  set J := Matrix.rectAllOnes (Fin (2 ^ (m + 1))) (Fin 1) ℤ
  set X := Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) (alpha (2 ^ m) (cMat C₁ m))
  set Y := Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) (alpha (2 ^ m) (pMat t m ℤ))
  have hc : cMat C₁ (m + 1) =
      castSize
          (by
            rw [t_mul_four_pow_div_two_pow, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow,
              pow_succ 2 m]
            ring)
          (by rw [vSeq_succ v t hm]; ring)
        (Matrix.kroneckerReindex J (hStack X Y)) := by
    rw [cMat_succ_kroneckerReindex_right C₁ hm, kroneckerReindex_hStack_right J X Y, castSize_trans]
  have ha : alpha (2 ^ (m + 1)) (cMat C₁ (m + 1)) =
      castSize
          (by
            rw [t_mul_four_pow_div_two_pow, t_mul_four_pow_div_two_pow, pow_succ 2 m]
            ring)
          (by rw [vSeq_succ v t hm])
        (hStack X Y) := by
    rw [hc, alpha_castSize, alpha_kroneckerReindex_rectAllOnes_left' (by positivity),
      castSize_trans]
  rw [ha, kroneckerReindex_castSize_right, castSize_trans, ← hc]

/-- For every `n ≥ 2` and every block index `b : Fin (2 ^ n)`, the `b`-th row block of length
`t * 2 ^ n` of `cMat C₁ n` equals `alpha (2 ^ n) (cMat C₁ n)`. -/
theorem cMat_rowBlock_eq_alpha {v t : ℕ} (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    {n : ℕ} (hn : 2 ≤ n) (b : Fin (2 ^ n)) :
    rowBlock b (castSize (bMat_block_dim t n) rfl (cMat C₁ n)) =
      castSize (t_mul_four_pow_div_two_pow t n) rfl (alpha (2 ^ n) (cMat C₁ n)) := by
  have h1 : castSize (bMat_block_dim t n) rfl (cMat C₁ n) =
      castSize (congrArg (2 ^ n * ·) (t_mul_four_pow_div_two_pow t n))
          (Nat.one_mul (vSeq v t n))
        (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ n)) (Fin 1) ℤ)
          (alpha (2 ^ n) (cMat C₁ n))) := by
    conv_lhs => rw [cMat_eq_kroneckerReindex_alpha C₁ hn]
    rw [castSize_trans]
  rw [h1, rowBlock_castSize (t_mul_four_pow_div_two_pow t n) (Nat.one_mul (vSeq v t n)),
    rowBlock_kroneckerReindex_rectAllOnes_left, castSize_trans]

end RowBlockInvariance

/-! ### 5. Row and column sums of `B_n` and `C_n` -/

section RowAndColSums

/-- A `{0, 1}`-matrix with `K` column blocks each summing to `c` has total column sum `K * c`. -/
theorem hasColBlockSum_to_hasConstRowSum_transpose {K L n : ℕ} {R : Type*} [Zero R] [One R]
    [Semiring R] {M : Matrix (Fin (K * L)) (Fin n) R} {c : R}
    (hM : HasColBlockSum M c) : Mᵀ.HasConstRowSum ((K : R) * c) := by
  rw [Matrix.hasConstRowSum_iff]
  intro j
  simp only [Matrix.transpose_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hblock : ∀ b : Fin K, ∑ r : Fin L, M (finProdFinEquiv (b, r)) j = c := hM.2 j
  simp_rw [hblock, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem hasConstRowSum_transpose_alpha_of_hasColBlockSum {K L n : ℕ} (hK : 0 < K)
    {R : Type*} [Zero R] [One R] [AddCommMonoid R] {M : Matrix (Fin (K * L)) (Fin n) R} {c : R}
    (hM : HasColBlockSum M c) : (alpha K M)ᵀ.HasConstRowSum c := by
  rw [Matrix.hasConstRowSum_iff]
  intro j
  simp only [Matrix.transpose_apply]
  rw [rowBlock_zero_eq_alpha hK]
  let e : Fin L ≃ Fin ((K * L) / K) := finCongr (Nat.mul_div_right L hK).symm
  rw [← Equiv.sum_comp e]
  rw [← hM.2 j ⟨0, hK⟩]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [castSize_apply]
  congr 1

private theorem hasConstRowSum_transpose_alpha_pMat (t n : ℕ) (R : Type*) [Semiring R] :
    (alpha (2 ^ n) (pMat t n R))ᵀ.HasConstRowSum (t : R) := by
  have hcast : alpha (2 ^ n) (pMat t n R) =
      castSize (congrArg (· / 2 ^ n) (bMat_block_dim t n).symm) rfl
        (alpha (2 ^ n) (castSize (bMat_block_dim t n) rfl (pMat t n R))) := by
    rw [alpha_castSize, castSize_trans, castSize_rfl]
  rw [hcast, castSize_transpose]
  exact hasConstRowSum_castSize _ _
    (hasConstRowSum_transpose_alpha_of_hasColBlockSum (by positivity) (pMat_hasColBlockSum t n R))

private theorem hasConstRowSum_transpose_alpha_cMat {v t : ℕ}
    {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hC₁ : HasColBlockSum (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) (t : ℤ))
    {n : ℕ} (hn : 1 ≤ n) :
    (alpha (2 ^ n) (cMat C₁ n))ᵀ.HasConstRowSum (t : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hcast : alpha (2 ^ 1) (cMat C₁ 1) =
        castSize (congrArg (· / 2) (by ring : 2 * (2 * t) = t * 4 ^ 1)) (vSeq_one v t).symm
          (alpha 2 (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁)) := by
      rw [cMat_one, alpha_castSize, alpha_castSize, castSize_trans]
      rfl
    rw [hcast, castSize_transpose]
    exact hasConstRowSum_castSize _ _
      (hasConstRowSum_transpose_alpha_of_hasColBlockSum (by positivity) hC₁)
  | succ m hm ih =>
    set J := Matrix.rectAllOnes (Fin (2 ^ (m + 1))) (Fin 1) ℤ
    set X := Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) (alpha (2 ^ m) (cMat C₁ m))
    set Y := Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ) (alpha (2 ^ m) (pMat t m ℤ))
    have hc : cMat C₁ (m + 1) =
        castSize
            (by
              rw [t_mul_four_pow_div_two_pow, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow,
                pow_succ 2 m]
              ring)
            (by rw [vSeq_succ v t hm]; ring)
          (Matrix.kroneckerReindex J (hStack X Y)) := by
      rw [cMat_succ_kroneckerReindex_right C₁ hm, kroneckerReindex_hStack_right J X Y,
        castSize_trans]
    have ha : alpha (2 ^ (m + 1)) (cMat C₁ (m + 1)) =
        castSize
            (by
              rw [t_mul_four_pow_div_two_pow, t_mul_four_pow_div_two_pow, pow_succ 2 m]
              ring)
            (by rw [vSeq_succ v t hm])
          (hStack X Y) := by
      rw [hc, alpha_castSize, alpha_kroneckerReindex_rectAllOnes_left' (by positivity),
        castSize_trans]
    rw [ha, castSize_transpose]
    refine hasConstRowSum_castSize _ _ (hasConstRowSum_transpose_hStack ?_ ?_)
    · have hX : Xᵀ.HasConstRowSum (1 * (t : ℤ)) := by
        dsimp only [X]
        rw [transpose_kroneckerReindex, Matrix.transpose_one]
        exact hasConstRowSum_kroneckerReindex Matrix.hasConstRowSum_one ih
      simpa using hX
    · have hY : Yᵀ.HasConstRowSum (1 * (t : ℤ)) := by
        dsimp only [Y]
        rw [transpose_kroneckerReindex, Matrix.transpose_one]
        exact hasConstRowSum_kroneckerReindex Matrix.hasConstRowSum_one
          (hasConstRowSum_transpose_alpha_pMat t m ℤ)
      simpa using hY

/-- Every row of `bMat B₁ n` sums to `t * 2 ^ n` for all `n ≥ 1`. -/
theorem hasConstRowSum_bMat {v t : ℕ} {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ}
    (hB₁ : B₁.HasConstRowSum ((2 * t : ℕ) : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    (bMat B₁ n).HasConstRowSum ((t * 2 ^ n : ℕ) : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [bMat_one, congrArg Nat.cast (by ring : t * 2 ^ 1 = 2 * t)]
    exact hasConstRowSum_castSize _ _ hB₁
  | succ m hm ih =>
    rw [bMat_succ B₁ hm]
    refine hasConstRowSum_castSize _ _ (hasConstRowSum_vStack ?_ ?_)
    · have h1 := hasConstRowSum_kroneckerReindex (hasConstRowSum_reversal 2 ℤ) ih
      have h2 := hasConstRowSum_kroneckerReindex h1 (hasConstRowSum_rectAllOnes 1 2 ℤ)
      convert h2 using 1
      push_cast
      ring
    · have h1 := hasConstRowSum_kroneckerReindex (Matrix.hasConstRowSum_one (ι := Fin 2) (R := ℤ))
        (hasConstRowSum_pMat t m ℤ)
      have h2 := hasConstRowSum_kroneckerReindex h1 (hasConstRowSum_rectAllOnes 1 2 ℤ)
      convert h2 using 1
      push_cast
      ring

/-- Right multiplication of `bMat B₁ n` by `J_{t · 4^n}` yields `(t · 2^n) J_{v_n, t · 4^n}`. -/
theorem bMat_mul_allOnes {v t : ℕ} {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ}
    (hB₁ : B₁.HasConstRowSum ((2 * t : ℕ) : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    bMat B₁ n * AssociationScheme.allOnes (Fin (t * 4 ^ n)) ℤ =
      ((t * 2 ^ n : ℕ) : ℤ) • Matrix.rectAllOnes (Fin (vSeq v t n)) (Fin (t * 4 ^ n)) ℤ := by
  rw [← Matrix.rectAllOnes_eq_allOnes]
  exact Matrix.mul_rectAllOnes (Matrix.hasConstRowSum_iff.mp (hasConstRowSum_bMat hB₁ hn))

/-- Every column of `bMat B₁ n` sums to `kSeq k t n` for all `n ≥ 1`. -/
theorem hasConstRowSum_transpose_bMat {v t k : ℕ} {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ}
    (hB₁ : B₁ᵀ.HasConstRowSum (k : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    (bMat B₁ n)ᵀ.HasConstRowSum (kSeq k t n : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [bMat_one, castSize_transpose, kSeq_one]
    exact hasConstRowSum_castSize _ _ hB₁
  | succ m hm ih =>
    rw [bMat_succ B₁ hm, castSize_transpose, kSeq_succ k t hm, Nat.cast_add]
    refine hasConstRowSum_castSize _ _ (hasConstRowSum_transpose_vStack ?_ ?_)
    · rw [transpose_kroneckerReindex, transpose_kroneckerReindex, Matrix.reversal_transpose,
        Matrix.transpose_rectAllOnes]
      have h1 := hasConstRowSum_kroneckerReindex (hasConstRowSum_reversal 2 ℤ) ih
      have h2 := hasConstRowSum_kroneckerReindex h1 (hasConstRowSum_rectAllOnes 2 1 ℤ)
      simpa using h2
    · rw [transpose_kroneckerReindex, transpose_kroneckerReindex, Matrix.transpose_one,
        Matrix.transpose_rectAllOnes]
      have h1 := hasConstRowSum_kroneckerReindex (Matrix.hasConstRowSum_one (ι := Fin 2) (R := ℤ))
        (hasConstRowSum_transpose_pMat t m ℤ)
      have h2 := hasConstRowSum_kroneckerReindex h1 (hasConstRowSum_rectAllOnes 2 1 ℤ)
      simpa using h2

/-- Left multiplication of `bMat B₁ n` by `J_{v_n}` yields `k_n J_{v_n, t · 4^n}`. -/
theorem allOnes_mul_bMat {v t k : ℕ} {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ}
    (hB₁ : B₁ᵀ.HasConstRowSum (k : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    AssociationScheme.allOnes (Fin (vSeq v t n)) ℤ * bMat B₁ n =
      (kSeq k t n : ℤ) • Matrix.rectAllOnes (Fin (vSeq v t n)) (Fin (t * 4 ^ n)) ℤ := by
  rw [← Matrix.rectAllOnes_eq_allOnes]
  refine Matrix.rectAllOnes_mul (fun j ↦ ?_)
  simpa using (Matrix.hasConstRowSum_iff.mp (hasConstRowSum_transpose_bMat hB₁ hn)) j

/-- Every row of `cMat C₁ n` sums to `kSeq k t n` for all `n ≥ 1`. -/
theorem hasConstRowSum_cMat {v t k : ℕ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hC₁ : C₁.HasConstRowSum (k : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    (cMat C₁ n).HasConstRowSum (kSeq k t n : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [cMat_one, kSeq_one]
    exact hasConstRowSum_castSize _ _ hC₁
  | succ m hm ih =>
    rw [kSeq_succ k t hm, Nat.cast_add]
    rw [cMat_succ C₁ hm]
    refine hasConstRowSum_castSize _ _ (hasConstRowSum_hStack ?_ ?_)
    · have h1 := hasConstRowSum_kroneckerReindex (hasConstRowSum_rectAllOnes (2 ^ (m + 1)) 1 ℤ)
        (Matrix.hasConstRowSum_one (ι := Fin 2) (R := ℤ))
      have h2 := hasConstRowSum_kroneckerReindex h1 (hasConstRowSum_alpha (2 ^ m) ih)
      simpa using h2
    · have h1 := hasConstRowSum_kroneckerReindex (hasConstRowSum_rectAllOnes (2 ^ (m + 1)) 1 ℤ)
        (Matrix.hasConstRowSum_one (ι := Fin 2) (R := ℤ))
      have h2 := hasConstRowSum_kroneckerReindex h1
        (hasConstRowSum_alpha (2 ^ m) (hasConstRowSum_pMat t m ℤ))
      simpa using h2

/-- Right multiplication of `cMat C₁ n` by `J_{v_n}` yields `k_n J_{t · 4^n, v_n}`. -/
theorem cMat_mul_allOnes {v t k : ℕ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hC₁ : C₁.HasConstRowSum (k : ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    cMat C₁ n * AssociationScheme.allOnes (Fin (vSeq v t n)) ℤ =
      (kSeq k t n : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ n)) (Fin (vSeq v t n)) ℤ := by
  rw [← Matrix.rectAllOnes_eq_allOnes]
  exact Matrix.mul_rectAllOnes (Matrix.hasConstRowSum_iff.mp (hasConstRowSum_cMat hC₁ hn))

/-- Every column of `cMat C₁ n` sums to `t * 2 ^ n` for all `n ≥ 1`. -/
theorem hasConstRowSum_transpose_cMat {v t : ℕ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hC₁ : HasColBlockSum (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) (t : ℤ))
    {n : ℕ} (hn : 1 ≤ n) :
    (cMat C₁ n)ᵀ.HasConstRowSum ((t * 2 ^ n : ℕ) : ℤ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hcast : cMat C₁ 1 =
        castSize (by ring : 2 * (2 * t) = t * 4 ^ 1) (vSeq_one v t).symm
          (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) := by
      rw [cMat_one, castSize_trans]
    rw [hcast, castSize_transpose]
    have hcol := hasColBlockSum_to_hasConstRowSum_transpose hC₁
    convert hasConstRowSum_castSize _ _ hcol using 1
    push_cast
    ring
  · rw [cMat_eq_kroneckerReindex_alpha C₁ hn2, castSize_transpose, transpose_kroneckerReindex,
      Matrix.transpose_rectAllOnes]
    refine hasConstRowSum_castSize _ _ ?_
    have h1 := hasConstRowSum_kroneckerReindex (hasConstRowSum_rectAllOnes 1 (2 ^ n) ℤ)
      (hasConstRowSum_transpose_alpha_cMat hC₁ (by omega))
    convert h1 using 1
    push_cast
    ring

/-- Left multiplication of `cMat C₁ n` by `J_{t · 4^n}` yields `(t · 2^n) J_{t · 4^n, v_n}`. -/
theorem allOnes_mul_cMat {v t : ℕ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hC₁ : HasColBlockSum (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) (t : ℤ))
    {n : ℕ} (hn : 1 ≤ n) :
    AssociationScheme.allOnes (Fin (t * 4 ^ n)) ℤ * cMat C₁ n =
      ((t * 2 ^ n : ℕ) : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ n)) (Fin (vSeq v t n)) ℤ := by
  rw [← Matrix.rectAllOnes_eq_allOnes]
  refine Matrix.rectAllOnes_mul (fun j ↦ ?_)
  simpa using (Matrix.hasConstRowSum_iff.mp (hasConstRowSum_transpose_cMat hC₁ hn)) j

end RowAndColSums

/-! ### 6. Blockiness of `B_n` and `C_n` and rectangular all-ones product identities -/

section BlockinessAndProducts

/-- Right-tensoring by `J_{1, 2}` preserves `HasUniqueOnesRowBlock`, doubling block length. -/
theorem hasUniqueOnesRowBlock_kroneckerReindex_rectAllOnes_right_two {m K L : ℕ} {R : Type*}
    [Zero R] [MulOneClass R] {M : Matrix (Fin m) (Fin (K * L)) R}
    (hM : HasUniqueOnesRowBlock M) :
    HasUniqueOnesRowBlock
      (castSize (Nat.mul_one m) (Nat.mul_assoc K L 2)
        (Matrix.kroneckerReindex M (Matrix.rectAllOnes (Fin 1) (Fin 2) R))) := by
  intro i
  obtain ⟨b, hb⟩ := hM i
  refine ⟨b, fun b' r ↦ ?_⟩
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  have hi : (⟨i.val, (Nat.mul_one m).symm ▸ i.isLt⟩ : Fin (m * 1)) =
      finProdFinEquiv (i, (0 : Fin 1)) := by
    ext
    change i.val = 0 + 1 * i.val
    omega
  have hj : (⟨(finProdFinEquiv (b', finProdFinEquiv (r₁, r₂))).val,
      (Nat.mul_assoc K L 2).symm ▸ (finProdFinEquiv (b', finProdFinEquiv (r₁, r₂))).isLt⟩ :
      Fin ((K * L) * 2)) =
      finProdFinEquiv (finProdFinEquiv (b', r₁), r₂) := by
    ext
    dsimp [finProdFinEquiv]
    ring
  rw [castSize_apply, hi, hj, Matrix.kroneckerReindex_apply_finProdFinEquiv,
    Matrix.rectAllOnes_apply, mul_one, hb b' r₁]

/-- Left-tensoring by a $2 \times 2$ matrix whose rows are standard basis vectors preserves
`HasUniqueOnesRowBlock`, doubling the block count. -/
theorem hasUniqueOnesRowBlock_kroneckerReindex_finTwo_left {m K L : ℕ} {R : Type*}
    [MulZeroOneClass R] {T : Matrix (Fin 2) (Fin 2) R}
    (hT : ∀ i₁ : Fin 2, ∃ j₁ : Fin 2, ∀ j₁' : Fin 2, T i₁ j₁' = if j₁' = j₁ then 1 else 0)
    {M : Matrix (Fin m) (Fin (K * L)) R} (hM : HasUniqueOnesRowBlock M) :
    HasUniqueOnesRowBlock
      (castSize rfl (Nat.mul_assoc 2 K L).symm (Matrix.kroneckerReindex T M)) := by
  intro i
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j₁, hj₁⟩ := hT i₁
  obtain ⟨b, hb⟩ := hM i₂
  refine ⟨finProdFinEquiv (j₁, b), fun B' r ↦ ?_⟩
  obtain ⟨⟨j₁', b'⟩, rfl⟩ := finProdFinEquiv.surjective B'
  have hj : (⟨(finProdFinEquiv (finProdFinEquiv (j₁', b'), r)).val,
      (Nat.mul_assoc 2 K L) ▸ (finProdFinEquiv (finProdFinEquiv (j₁', b'), r)).isLt⟩ :
      Fin (2 * (K * L))) =
      finProdFinEquiv (j₁', finProdFinEquiv (b', r)) := by
    ext
    dsimp [finProdFinEquiv]
    ring
  rw [castSize_apply, hj, Matrix.kroneckerReindex_apply_finProdFinEquiv, hj₁ j₁', hb b' r]
  by_cases h1 : j₁' = j₁ <;> by_cases h2 : b' = b <;>
    simp [h1, h2, finProdFinEquiv.injective.eq_iff]

/-- Vertical stacking preserves `HasUniqueOnesRowBlock`. -/
theorem hasUniqueOnesRowBlock_vStack {m₁ m₂ K L : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin m₁) (Fin (K * L)) R} {B : Matrix (Fin m₂) (Fin (K * L)) R}
    (hA : HasUniqueOnesRowBlock A) (hB : HasUniqueOnesRowBlock B) :
    HasUniqueOnesRowBlock (vStack A B) := by
  intro i
  by_cases hi : i.val < m₁
  · obtain ⟨b, hb⟩ := hA ⟨i.val, hi⟩
    exact ⟨b, fun b' r ↦ by rw [vStack_apply_lt _ _ _ _ hi, hb b' r]⟩
  · have hi' : m₁ ≤ i.val := Nat.not_lt.mp hi
    obtain ⟨b, hb⟩ := hB ⟨i.val - m₁, by omega⟩
    exact ⟨b, fun b' r ↦ by rw [vStack_apply_ge _ _ _ _ hi', hb b' r]⟩

private theorem hasUniqueOnesRowBlock_one_two :
    ∀ i₁ : Fin 2, ∃ j₁ : Fin 2, ∀ j₁' : Fin 2,
      (1 : Matrix (Fin 2) (Fin 2) ℤ) i₁ j₁' = if j₁' = j₁ then 1 else 0 := by
  intro i₁
  refine ⟨i₁, fun j₁' ↦ ?_⟩
  by_cases h : j₁' = i₁
  · subst h
    simp
  · simp [Ne.symm h, h]

private theorem hasUniqueOnesRowBlock_reversal_two :
    ∀ i₁ : Fin 2, ∃ j₁ : Fin 2, ∀ j₁' : Fin 2,
      Matrix.reversal 2 ℤ i₁ j₁' = if j₁' = j₁ then 1 else 0 := by
  intro i₁
  refine ⟨Fin.rev i₁, fun j₁' ↦ ?_⟩
  by_cases h : j₁' = Fin.rev i₁
  · subst h
    simp [Matrix.reversal_apply]
  · simp [Matrix.reversal_apply, Ne.symm h, h]

/-- For every `n ≥ 1`, if `B₁` satisfies row-blockiness, then so does `bMat B₁ n`. -/
theorem bMat_hasUniqueOnesRowBlock {v t : ℕ} {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ}
    (hB₁ : HasUniqueOnesRowBlock (castSize rfl (by ring : 4 * t = 2 * (2 * t)) B₁))
    {n : ℕ} (hn : 1 ≤ n) :
    HasUniqueOnesRowBlock (castSize rfl (bMat_block_dim t n) (bMat B₁ n)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hcast : castSize rfl (bMat_block_dim t 1) (bMat B₁ 1) =
        castSize (vSeq_one v t).symm (by ring)
          (castSize rfl (by ring : 4 * t = 2 * (2 * t)) B₁) := by
      rw [bMat_one, castSize_trans, castSize_trans]
    rw [hcast]
    exact hasUniqueOnesRowBlock_cast (vSeq_one v t).symm (by ring) (by ring) (by ring) hB₁
  | succ m hm ih =>
    have htop1 := hasUniqueOnesRowBlock_kroneckerReindex_rectAllOnes_right_two ih
    have htop2 := hasUniqueOnesRowBlock_kroneckerReindex_finTwo_left
      hasUniqueOnesRowBlock_reversal_two htop1
    have hbot1 := hasUniqueOnesRowBlock_kroneckerReindex_rectAllOnes_right_two
      (pMat_hasUniqueOnesRowBlock t m ℤ)
    have hbot2 := hasUniqueOnesRowBlock_kroneckerReindex_finTwo_left
      hasUniqueOnesRowBlock_one_two hbot1
    have hstack := hasUniqueOnesRowBlock_vStack htop2 hbot2
    have hcast : castSize rfl (bMat_block_dim t (m + 1)) (bMat B₁ (m + 1)) =
        castSize (by rw [vSeq_succ v t hm])
            (by rw [pow_succ 2 m]; ring)
          (vStack
            (castSize rfl (Nat.mul_assoc 2 (2 ^ m) (t * 2 ^ m * 2)).symm
              (Matrix.kroneckerReindex (Matrix.reversal 2 ℤ)
                (castSize (Nat.mul_one (vSeq v t m)) (Nat.mul_assoc (2 ^ m) (t * 2 ^ m) 2)
                  (Matrix.kroneckerReindex (castSize rfl (bMat_block_dim t m) (bMat B₁ m))
                    (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ)))))
            (castSize rfl (Nat.mul_assoc 2 (2 ^ m) (t * 2 ^ m * 2)).symm
              (Matrix.kroneckerReindex (1 : Matrix (Fin 2) (Fin 2) ℤ)
                (castSize (Nat.mul_one (t * 4 ^ m)) (Nat.mul_assoc (2 ^ m) (t * 2 ^ m) 2)
                  (Matrix.kroneckerReindex (castSize rfl (bMat_block_dim t m) (pMat t m ℤ))
                    (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ)))))) := by
      rw [bMat_succ_kroneckerReindex_right B₁ hm]
      simp only [kroneckerReindex_castSize_left, kroneckerReindex_castSize_right, castSize_trans,
        vStack_castSize]
    rw [hcast]
    exact hasUniqueOnesRowBlock_cast (by rw [vSeq_succ v t hm])
      (by rw [pow_succ 2 m]; ring) (by rw [pow_succ 2 m]; ring)
      (by rw [pow_succ 2 m]; ring) hstack

/-- Left-tensoring a `{0, 1}`-matrix with constant column sum `c` by `J_{K, 1}` yields a matrix
satisfying `HasColBlockSum` with block sum `c`. -/
theorem hasColBlockSum_kroneckerReindex_rectAllOnes_left {K L p : ℕ} {R : Type*}
    [MulZeroOneClass R] [AddCommMonoid R] {X : Matrix (Fin L) (Fin p) R} {c : R}
    (hzo : AssociationScheme.IsZeroOneMatrix X) (hcol : Xᵀ.HasConstRowSum c) :
    HasColBlockSum (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin K) (Fin 1) R) X) c := by
  rw [Matrix.hasConstRowSum_iff] at hcol
  refine ⟨isZeroOneMatrix_kroneckerReindex (Matrix.isZeroOneMatrix_rectAllOnes (Fin K) (Fin 1) R)
    hzo, fun j b ↦ ?_⟩
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  fin_cases j₁
  simp_rw [Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.rectAllOnes_apply, one_mul]
  simpa using hcol j₂

/-- Horizontal concatenation preserves `HasColBlockSum`. -/
theorem hasColBlockSum_hStack {K L n₁ n₂ : ℕ} {R : Type*} [Zero R] [One R] [AddCommMonoid R]
    {A : Matrix (Fin (K * L)) (Fin n₁) R} {B : Matrix (Fin (K * L)) (Fin n₂) R} {c : R}
    (hA : HasColBlockSum A c) (hB : HasColBlockSum B c) :
    HasColBlockSum (hStack A B) c := by
  refine ⟨isZeroOneMatrix_hStack hA.1 hB.1, fun j b ↦ ?_⟩
  by_cases hj : j.val < n₁
  · have hsum : (∑ r : Fin L, hStack A B (finProdFinEquiv (b, r)) j) =
        ∑ r : Fin L, A (finProdFinEquiv (b, r)) ⟨j.val, hj⟩ :=
      Finset.sum_congr rfl fun r _ ↦ hStack_apply_lt A B _ j hj
    exact hsum.trans (hA.2 ⟨j.val, hj⟩ b)
  · have hj' : n₁ ≤ j.val := Nat.not_lt.mp hj
    have hsum : (∑ r : Fin L, hStack A B (finProdFinEquiv (b, r)) j) =
        ∑ r : Fin L, B (finProdFinEquiv (b, r)) ⟨j.val - n₁, by omega⟩ :=
      Finset.sum_congr rfl fun r _ ↦ hStack_apply_ge A B _ j hj'
    exact hsum.trans (hB.2 ⟨j.val - n₁, by omega⟩ b)

/-- For every `n ≥ 1`, if `C₁` satisfies column-block-sum `t`, then so does `cMat C₁ n`. -/
theorem cMat_hasColBlockSum {v t : ℕ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hC₁ : HasColBlockSum (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) (t : ℤ))
    {n : ℕ} (hn : 1 ≤ n) :
    HasColBlockSum (castSize (bMat_block_dim t n) rfl (cMat C₁ n)) (t : ℤ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hcast : castSize (bMat_block_dim t 1) rfl (cMat C₁ 1) =
        castSize (by ring) (vSeq_one v t).symm
          (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) := by
      rw [cMat_one, castSize_trans, castSize_trans]
    rw [hcast]
    exact hasColBlockSum_cast (by ring) (by ring) (by ring) (vSeq_one v t).symm hC₁
  · have hn1 : 1 ≤ n := by omega
    have hzo : AssociationScheme.IsZeroOneMatrix (alpha (2 ^ n) (cMat C₁ n)) :=
      alpha_isZeroOneMatrix (2 ^ n) (isZeroOneMatrix_cMat
        (by
          have h := isZeroOneMatrix_castSize (by ring : 2 * (2 * t) = 4 * t) rfl hC₁.1
          rwa [castSize_trans, castSize_rfl] at h) n)
    have hblk := hasColBlockSum_kroneckerReindex_rectAllOnes_left (K := 2 ^ n) hzo
      (hasConstRowSum_transpose_alpha_cMat hC₁ hn1)
    have hcast : castSize (bMat_block_dim t n) rfl (cMat C₁ n) =
        castSize (by rw [t_mul_four_pow_div_two_pow]) (Nat.one_mul (vSeq v t n))
          (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ n)) (Fin 1) ℤ)
            (alpha (2 ^ n) (cMat C₁ n))) := by
      conv_lhs => rw [cMat_eq_kroneckerReindex_alpha C₁ hn2]
      rw [castSize_trans]
    rw [hcast]
    exact hasColBlockSum_cast rfl (t_mul_four_pow_div_two_pow t n)
      (by rw [t_mul_four_pow_div_two_pow]) (Nat.one_mul (vSeq v t n)) hblk

/-- Product identity $B_n C_n = t J_{v_n, v_n}$ for all `n ≥ 1`. -/
theorem bMat_mul_cMat {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    {k lam : ℕ} (hcompat : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    bMat B₁ n * cMat C₁ n =
      (t : ℤ) • Matrix.rectAllOnes (Fin (vSeq v t n)) (Fin (vSeq v t n)) ℤ :=
  mul_eq_rectAllOnes_of_blockiness_cast
    (bMat_hasUniqueOnesRowBlock hcompat.rowBlock hn)
    (cMat_hasColBlockSum hcompat.colBlock hn)

/-- Product identity $B_n P_n = t J_{v_n, t \cdot 4^n}$ for all `n ≥ 1`. -/
theorem bMat_mul_pMat {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    {k lam : ℕ} (hcompat : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    bMat B₁ n * pMat t n ℤ =
      (t : ℤ) • Matrix.rectAllOnes (Fin (vSeq v t n)) (Fin (t * 4 ^ n)) ℤ :=
  mul_eq_rectAllOnes_of_blockiness_cast
    (bMat_hasUniqueOnesRowBlock hcompat.rowBlock hn)
    (pMat_hasColBlockSum t n ℤ)

/-- Product identity $P_n C_n = t J_{t \cdot 4^n, v_n}$ for all `n ≥ 1`. -/
theorem pMat_mul_cMat {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    {k lam : ℕ} (hcompat : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    pMat t n ℤ * cMat C₁ n =
      (t : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ n)) (Fin (vSeq v t n)) ℤ :=
  mul_eq_rectAllOnes_of_blockiness_cast
    (pMat_hasUniqueOnesRowBlock t n ℤ)
    (cMat_hasColBlockSum hcompat.colBlock hn)

end BlockinessAndProducts

/-! ### 7. `IsStep2Compatible` wrappers -/

namespace IsStep2Compatible

variable {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
  {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}

/-- Every `bMat B₁ n` is a $\{0, 1\}$-matrix under `IsStep2Compatible`. -/
theorem isZeroOneMatrix_bMat_seq (h : IsStep2Compatible A₁ B₁ C₁ k lam) (n : ℕ) :
    AssociationScheme.IsZeroOneMatrix (bMat B₁ n) :=
  Papers.arxiv_2509_25425.isZeroOneMatrix_bMat h.isZeroOneMatrix_bMat n

/-- Every `cMat C₁ n` is a $\{0, 1\}$-matrix under `IsStep2Compatible`. -/
theorem isZeroOneMatrix_cMat_seq (h : IsStep2Compatible A₁ B₁ C₁ k lam) (n : ℕ) :
    AssociationScheme.IsZeroOneMatrix (cMat C₁ n) :=
  Papers.arxiv_2509_25425.isZeroOneMatrix_cMat h.isZeroOneMatrix_cMat n

/-- Every row of `bMat B₁ n` sums to `t * 2 ^ n` under `IsStep2Compatible` for `n ≥ 1`. -/
theorem hasConstRowSum_bMat_seq (h : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    (bMat B₁ n).HasConstRowSum ((t * 2 ^ n : ℕ) : ℤ) :=
  Papers.arxiv_2509_25425.hasConstRowSum_bMat h.hasConstRowSum_bMat hn

/-- Every column of `bMat B₁ n` sums to `kSeq k t n` under `IsStep2Compatible` for `n ≥ 1`. -/
theorem hasConstRowSum_transpose_bMat_seq (h : IsStep2Compatible A₁ B₁ C₁ k lam)
    {n : ℕ} (hn : 1 ≤ n) :
    (bMat B₁ n)ᵀ.HasConstRowSum (kSeq k t n : ℤ) :=
  Papers.arxiv_2509_25425.hasConstRowSum_transpose_bMat h.hasConstRowSum_transpose_bMat hn

/-- Every row of `cMat C₁ n` sums to `kSeq k t n` under `IsStep2Compatible` for `n ≥ 1`. -/
theorem hasConstRowSum_cMat_seq (h : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    (cMat C₁ n).HasConstRowSum (kSeq k t n : ℤ) :=
  Papers.arxiv_2509_25425.hasConstRowSum_cMat h.hasConstRowSum_cMat hn

/-- Every column of `cMat C₁ n` sums to `t * 2 ^ n` under `IsStep2Compatible` for `n ≥ 1`. -/
theorem hasConstRowSum_transpose_cMat_seq (h : IsStep2Compatible A₁ B₁ C₁ k lam)
    {n : ℕ} (hn : 1 ≤ n) :
    (cMat C₁ n)ᵀ.HasConstRowSum ((t * 2 ^ n : ℕ) : ℤ) :=
  Papers.arxiv_2509_25425.hasConstRowSum_transpose_cMat h.colBlock hn

/-- Right all-ones product for `bMat B₁ n` under `IsStep2Compatible` for `n ≥ 1`. -/
theorem bMat_mul_allOnes (h : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    bMat B₁ n * AssociationScheme.allOnes (Fin (t * 4 ^ n)) ℤ =
      ((t * 2 ^ n : ℕ) : ℤ) • Matrix.rectAllOnes (Fin (vSeq v t n)) (Fin (t * 4 ^ n)) ℤ :=
  Papers.arxiv_2509_25425.bMat_mul_allOnes h.hasConstRowSum_bMat hn

/-- Left all-ones product for `bMat B₁ n` under `IsStep2Compatible` for `n ≥ 1`. -/
theorem allOnes_mul_bMat (h : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    AssociationScheme.allOnes (Fin (vSeq v t n)) ℤ * bMat B₁ n =
      (kSeq k t n : ℤ) • Matrix.rectAllOnes (Fin (vSeq v t n)) (Fin (t * 4 ^ n)) ℤ :=
  Papers.arxiv_2509_25425.allOnes_mul_bMat h.hasConstRowSum_transpose_bMat hn

/-- Right all-ones product for `cMat C₁ n` under `IsStep2Compatible` for `n ≥ 1`. -/
theorem cMat_mul_allOnes (h : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    cMat C₁ n * AssociationScheme.allOnes (Fin (vSeq v t n)) ℤ =
      (kSeq k t n : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ n)) (Fin (vSeq v t n)) ℤ :=
  Papers.arxiv_2509_25425.cMat_mul_allOnes h.hasConstRowSum_cMat hn

/-- Left all-ones product for `cMat C₁ n` under `IsStep2Compatible` for `n ≥ 1`. -/
theorem allOnes_mul_cMat (h : IsStep2Compatible A₁ B₁ C₁ k lam) {n : ℕ} (hn : 1 ≤ n) :
    AssociationScheme.allOnes (Fin (t * 4 ^ n)) ℤ * cMat C₁ n =
      ((t * 2 ^ n : ℕ) : ℤ) • Matrix.rectAllOnes (Fin (t * 4 ^ n)) (Fin (vSeq v t n)) ℤ :=
  Papers.arxiv_2509_25425.allOnes_mul_cMat h.colBlock hn

/-- Row-blockiness of `bMat B₁ n` under `IsStep2Compatible` for `n ≥ 1`. -/
theorem bMat_hasUniqueOnesRowBlock (h : IsStep2Compatible A₁ B₁ C₁ k lam)
    {n : ℕ} (hn : 1 ≤ n) :
    HasUniqueOnesRowBlock (castSize rfl (bMat_block_dim t n) (bMat B₁ n)) :=
  Papers.arxiv_2509_25425.bMat_hasUniqueOnesRowBlock h.rowBlock hn

/-- Column-block-sum property of `cMat C₁ n` under `IsStep2Compatible` for `n ≥ 1`. -/
theorem cMat_hasColBlockSum (h : IsStep2Compatible A₁ B₁ C₁ k lam)
    {n : ℕ} (hn : 1 ≤ n) :
    HasColBlockSum (castSize (bMat_block_dim t n) rfl (cMat C₁ n)) (t : ℤ) :=
  Papers.arxiv_2509_25425.cMat_hasColBlockSum h.colBlock hn

end IsStep2Compatible

end Papers.arxiv_2509_25425
