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

public import Papers.arxiv_2509_25425.DSRGBridge
public import Papers.arxiv_2509_25425.MatrixKronecker

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Matrix Sequence and Step-Two Construction of Strongly Regular Digraphs

This module develops the auxiliary matrix family $P_n = J_{2^n, 1} \otimes K_{2^n} \otimes
J_{t, t \cdot 2^n}$, its row-truncation recurrence $P'_n$, blockiness predicates for $\{0, 1\}$-
matrices, and the step-two block construction of the $(2v + 8t, k + 2t, t, \lambda, t)$-DSRG
$G_2$ from a $(v, k, t, \lambda, t)$-DSRG $G_1$ and compatible coupling matrices $B_1, C_1$.

## Main declarations

* `Papers.arxiv_2509_25425.pMat`, `Papers.arxiv_2509_25425.pMat_def`,
  `Papers.arxiv_2509_25425.pMat_eq_kroneckerReindex_right`,
  `Papers.arxiv_2509_25425.isZeroOneMatrix_pMat`,
  `Papers.arxiv_2509_25425.hasConstRowSum_pMat`,
  `Papers.arxiv_2509_25425.hasConstRowSum_transpose_pMat`,
  `Papers.arxiv_2509_25425.pMat_mul_allOnes`, `Papers.arxiv_2509_25425.allOnes_mul_pMat`,
  `Papers.arxiv_2509_25425.pMat_sq`, `Papers.arxiv_2509_25425.pMatOne`: auxiliary
  Kronecker matrix sequence $P_n$ and its $n = 1$ specialization $P_1$.
* `Papers.arxiv_2509_25425.pRecMat`, `Papers.arxiv_2509_25425.pRecMat_one`,
  `Papers.arxiv_2509_25425.pRecMat_succ`, `Papers.arxiv_2509_25425.pRecMat_eq_pMat`:
  recursive characterization $P'_n$ via row truncation $\alpha_{2^n}$ and equality $P'_n = P_n$.
* `Papers.arxiv_2509_25425.HasUniqueOnesRowBlock`, `Papers.arxiv_2509_25425.HasColBlockSum`,
  `Papers.arxiv_2509_25425.pMat_hasUniqueOnesRowBlock`,
  `Papers.arxiv_2509_25425.pMat_hasColBlockSum`,
  `Papers.arxiv_2509_25425.mul_eq_rectAllOnes_of_blockiness`,
  `Papers.arxiv_2509_25425.mul_eq_rectAllOnes_of_blockiness_cast`: row-block and
  column-block predicates and automatic rectangular all-ones product identities.
* `Papers.arxiv_2509_25425.IsStep2Equations`, `Papers.arxiv_2509_25425.IsStep2Compatible`,
  `Papers.arxiv_2509_25425.aTwoMat`, `Papers.arxiv_2509_25425.aTwoMat_isDSRGMatrix`,
  `Papers.arxiv_2509_25425.aTwoDigraph`, `Papers.arxiv_2509_25425.aTwoDigraph_isDSRGWith`:
  step-two compatibility conditions, automatic quadratic equations from blockiness, and
  verification that $G_2$ is a $\mathrm{dsrg}(2v + 8t, k + 2t, t, \lambda, t)$.

## Source correspondence

Formalizes the auxiliary matrix family $P_n$, its recursive formula $P'_n$, the blockiness
conditions, and the step-two construction of $A_2$ and $G_2$ from `arXiv:2509.25425`.

## Formalization Notes

None.
-/

@[expose] public section

open AssociationScheme
open scoped Matrix Kronecker

namespace Papers.arxiv_2509_25425

/-! ### 1. Dimension helpers and `{0, 1}` conversion lemmas -/

section Helpers

private theorem pMat_row_dim (t n : ℕ) : (2 ^ n * 2 ^ n) * t = t * 4 ^ n := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
  ring

private theorem pMat_col_dim (t n : ℕ) : (1 * 2 ^ n) * (t * 2 ^ n) = t * 4 ^ n := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
  ring

private theorem pMat_row_dim_right (t n : ℕ) : 2 ^ n * (2 ^ n * t) = t * 4 ^ n := by
  rw [← Nat.mul_assoc]
  exact pMat_row_dim t n

private theorem pMat_col_dim_right (t n : ℕ) : 1 * (2 ^ n * (t * 2 ^ n)) = t * 4 ^ n := by
  rw [← Nat.mul_assoc]
  exact pMat_col_dim t n

private theorem pMat_block_dim (t n : ℕ) : t * 4 ^ n = 2 ^ n * (t * 2 ^ n) := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
  ring

private theorem pRecMat_succ_row_dim (t n : ℕ) :
    ((2 ^ (n + 1) * 2) * ((t * 4 ^ n) / 2 ^ n)) * 1 = t * 4 ^ (n + 1) := by
  have hdiv : (t * 4 ^ n) / 2 ^ n = t * 2 ^ n := by
    rw [show t * 4 ^ n = (t * 2 ^ n) * 2 ^ n from (pMat_block_dim t n).trans (Nat.mul_comm _ _)]
    exact Nat.mul_div_left (t * 2 ^ n) (by positivity)
  rw [hdiv, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
  ring

private theorem pRecMat_succ_col_dim (t n : ℕ) :
    ((1 * 2) * (t * 4 ^ n)) * 2 = t * 4 ^ (n + 1) := by
  ring

private def natToZO {m n : ℕ} (R : Type*) [Zero R] [One R] (M : Matrix (Fin m) (Fin n) ℕ) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ if M i j = 0 then 0 else 1

private theorem natToZO_castSize {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (R : Type*) [Zero R] [One R] (M : Matrix (Fin m₁) (Fin n₁) ℕ) :
    natToZO R (castSize hm hn M) = castSize hm hn (natToZO R M) :=
  rfl

private theorem natToZO_alpha (s : ℕ) {m l : ℕ} (R : Type*) [Zero R] [One R]
    (M : Matrix (Fin m) (Fin l) ℕ) :
    natToZO R (alpha s M) = alpha s (natToZO R M) :=
  rfl

private theorem natToZO_rectAllOnes (m n : ℕ) (R : Type*) [Zero R] [One R] :
    natToZO R (Matrix.rectAllOnes (Fin m) (Fin n) ℕ) = Matrix.rectAllOnes (Fin m) (Fin n) R := by
  ext i j
  simp [natToZO, Matrix.rectAllOnes_apply]

private theorem natToZO_reversal (n : ℕ) (R : Type*) [Zero R] [One R] :
    natToZO R (Matrix.reversal n ℕ) = Matrix.reversal n R := by
  ext i j
  by_cases h : Fin.rev i = j <;> simp [natToZO, Matrix.reversal_apply, h]

private theorem isZeroOneMatrix_reversal (n : ℕ) (R : Type*) [Zero R] [One R] :
    AssociationScheme.IsZeroOneMatrix (Matrix.reversal n R) := by
  intro i j
  by_cases h : Fin.rev i = j
  · exact Or.inr (by simp [Matrix.reversal_apply, h])
  · exact Or.inl (by simp [Matrix.reversal_apply, h])

private theorem natToZO_kroneckerReindex {m n p q : ℕ} (R : Type*) [MulZeroOneClass R]
    {A : Matrix (Fin m) (Fin n) ℕ} {B : Matrix (Fin p) (Fin q) ℕ}
    (hA : AssociationScheme.IsZeroOneMatrix A) (hB : AssociationScheme.IsZeroOneMatrix B) :
    natToZO R (Matrix.kroneckerReindex A B) =
      Matrix.kroneckerReindex (natToZO R A) (natToZO R B) := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [natToZO, Matrix.kroneckerReindex_apply_finProdFinEquiv, Matrix.of_apply]
  rcases hA i₁ j₁ with h0 | h1 <;> rcases hB i₂ j₂ with h0' | h1'
  · simp [h0, h0']
  · simp [h0, h1']
  · simp [h1, h0']
  · simp [h1, h1']

private theorem sum_fin_eq_zero {m : ℕ} (hm : m = 0) {R : Type*} [AddCommMonoid R]
    (f : Fin m → R) : ∑ i : Fin m, f i = 0 := by
  subst hm
  simp

end Helpers

/-! ### 2. Auxiliary matrix sequence `pMat` and `pMatOne` -/

section PMat

/-- Auxiliary matrix $P_n = J_{2^n, 1} \otimes K_{2^n} \otimes J_{t, t \cdot 2^n}$ of order
$t \cdot 4^n$. -/
def pMat (t n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (t * 4 ^ n)) (Fin (t * 4 ^ n)) R :=
  Matrix.of fun i j ↦
    if (i.val / t) % 2 ^ n + j.val / (t * 2 ^ n) + 1 = 2 ^ n then 1 else 0

/-- Entrywise formula for `pMat t n R`. -/
@[simp]
theorem pMat_apply (t n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin (t * 4 ^ n)) :
    pMat t n R i j =
      if (i.val / t) % 2 ^ n + j.val / (t * 2 ^ n) + 1 = 2 ^ n then 1 else 0 :=
  rfl

/-- Kronecker-product formula for `pMat t n R`:
$P_n = (J_{2^n, 1} \otimes K_{2^n}) \otimes J_{t, t \cdot 2^n}$. -/
theorem pMat_def (t n : ℕ) (R : Type*) [MulZeroOneClass R] :
    pMat t n R =
      castSize
        (by rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]; ring)
        (by rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]; ring)
        (Matrix.kroneckerReindex
          (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ n)) (Fin 1) R)
            (Matrix.reversal (2 ^ n) R))
          (Matrix.rectAllOnes (Fin t) (Fin (t * 2 ^ n)) R)) := by
  ext i j
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact absurd i.isLt (by simp)
  rw [castSize_apply, kroneckerReindex_apply_div_mod ht (by positivity),
    kroneckerReindex_apply_div_mod (by positivity) (by positivity)]
  simp only [pMat_apply, Matrix.rectAllOnes_apply, one_mul, mul_one, Matrix.reversal_apply,
    Fin.ext_iff, Fin.val_rev]
  have hj_lt : j.val / (t * 2 ^ n) < 2 ^ n :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt
      (by rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]; ring))
  rw [Nat.mod_eq_of_lt hj_lt]
  have hdiv_lt : (i.val / t) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
  have hiff : 2 ^ n - ((i.val / t) % 2 ^ n + 1) = j.val / (t * 2 ^ n) ↔
      (i.val / t) % 2 ^ n + j.val / (t * 2 ^ n) + 1 = 2 ^ n := by
    omega
  simp [hiff]

/-- Right-associated Kronecker-product form of `pMat t n R`:
$P_n = J_{2^n, 1} \otimes (K_{2^n} \otimes J_{t, t \cdot 2^n})$. -/
theorem pMat_eq_kroneckerReindex_right (t n : ℕ) (R : Type*) [MonoidWithZero R] :
    pMat t n R =
      castSize
        (by rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]; ring)
        (by rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]; ring)
        (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ n)) (Fin 1) R)
          (Matrix.kroneckerReindex (Matrix.reversal (2 ^ n) R)
            (Matrix.rectAllOnes (Fin t) (Fin (t * 2 ^ n)) R))) := by
  rw [pMat_def, ← kroneckerReindex_assoc (Matrix.rectAllOnes (Fin (2 ^ n)) (Fin 1) R)
    (Matrix.reversal (2 ^ n) R) (Matrix.rectAllOnes (Fin t) (Fin (t * 2 ^ n)) R), castSize_trans]

/-- Every matrix `pMat t n R` is a $\{0, 1\}$-matrix. -/
theorem isZeroOneMatrix_pMat (t n : ℕ) (R : Type*) [Zero R] [One R] :
    AssociationScheme.IsZeroOneMatrix (pMat t n R) := by
  intro i j
  rw [pMat_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Every row of `pMat t n R` sums to `t * 2 ^ n`. -/
theorem hasConstRowSum_pMat (t n : ℕ) (R : Type*) [Semiring R] :
    (pMat t n R).HasConstRowSum ((t * 2 ^ n : ℕ) : R) := by
  rw [pMat_def]
  refine hasConstRowSum_castSize _ _ ?_
  have h1 := hasConstRowSum_kroneckerReindex (hasConstRowSum_rectAllOnes (2 ^ n) 1 R)
    (hasConstRowSum_reversal (2 ^ n) R)
  have h2 := hasConstRowSum_kroneckerReindex h1 (hasConstRowSum_rectAllOnes t (t * 2 ^ n) R)
  simpa using h2

/-- Every column of `pMat t n R` sums to `t * 2 ^ n`. -/
theorem hasConstRowSum_transpose_pMat (t n : ℕ) (R : Type*) [Semiring R] :
    (pMat t n R)ᵀ.HasConstRowSum ((t * 2 ^ n : ℕ) : R) := by
  rw [pMat_def, castSize_transpose, transpose_kroneckerReindex, transpose_kroneckerReindex,
    Matrix.transpose_rectAllOnes, Matrix.reversal_transpose, Matrix.transpose_rectAllOnes]
  refine hasConstRowSum_castSize _ _ ?_
  have h1 := hasConstRowSum_kroneckerReindex (hasConstRowSum_rectAllOnes 1 (2 ^ n) R)
    (hasConstRowSum_reversal (2 ^ n) R)
  have h2 := hasConstRowSum_kroneckerReindex h1 (hasConstRowSum_rectAllOnes (t * 2 ^ n) t R)
  rwa [mul_one, ← Nat.cast_mul, Nat.mul_comm (2 ^ n) t] at h2

/-- Right multiplication of `pMat t n R` by $J_{t \cdot 4^n}$ yields
$(t \cdot 2^n) J_{t \cdot 4^n}$. -/
theorem pMat_mul_allOnes (t n : ℕ) (R : Type*) [Semiring R] :
    pMat t n R * AssociationScheme.allOnes (Fin (t * 4 ^ n)) R =
      ((t * 2 ^ n : ℕ) : R) • AssociationScheme.allOnes (Fin (t * 4 ^ n)) R := by
  rw [← Matrix.rectAllOnes_eq_allOnes]
  exact Matrix.mul_rectAllOnes (Matrix.hasConstRowSum_iff.mp (hasConstRowSum_pMat t n R))

/-- Left multiplication of `pMat t n R` by $J_{t \cdot 4^n}$ yields
$(t \cdot 2^n) J_{t \cdot 4^n}$. -/
theorem allOnes_mul_pMat (t n : ℕ) (R : Type*) [Semiring R] :
    AssociationScheme.allOnes (Fin (t * 4 ^ n)) R * pMat t n R =
      ((t * 2 ^ n : ℕ) : R) • AssociationScheme.allOnes (Fin (t * 4 ^ n)) R := by
  rw [← Matrix.rectAllOnes_eq_allOnes]
  refine Matrix.rectAllOnes_mul (fun j ↦ ?_)
  simpa using (Matrix.hasConstRowSum_iff.mp (hasConstRowSum_transpose_pMat t n R)) j

/-- Convenient $4t \times 4t$ specialization `pMatOne t R` of `pMat t 1 R`. -/
def pMatOne (t : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin (4 * t)) (Fin (4 * t)) R :=
  castSize (by ring) (by ring) (pMat t 1 R)

/-- Definitional unfolding of `pMatOne`. -/
theorem pMatOne_def (t : ℕ) (R : Type*) [Zero R] [One R] :
    pMatOne t R = castSize (by ring) (by ring) (pMat t 1 R) :=
  rfl

/-- `pMatOne t R` is a $\{0, 1\}$-matrix. -/
theorem isZeroOneMatrix_pMatOne (t : ℕ) (R : Type*) [Zero R] [One R] :
    AssociationScheme.IsZeroOneMatrix (pMatOne t R) :=
  isZeroOneMatrix_castSize _ _ (isZeroOneMatrix_pMat t 1 R)

/-- Every row of `pMatOne t R` sums to `2 * t`. -/
theorem hasConstRowSum_pMatOne (t : ℕ) (R : Type*) [Semiring R] :
    (pMatOne t R).HasConstRowSum ((2 * t : ℕ) : R) := by
  rw [congrArg Nat.cast (by ring : 2 * t = t * 2 ^ 1)]
  exact hasConstRowSum_castSize _ _ (hasConstRowSum_pMat t 1 R)

/-- Every column of `pMatOne t R` sums to `2 * t`. -/
theorem hasConstRowSum_transpose_pMatOne (t : ℕ) (R : Type*) [Semiring R] :
    (pMatOne t R)ᵀ.HasConstRowSum ((2 * t : ℕ) : R) := by
  rw [pMatOne_def, castSize_transpose, congrArg Nat.cast (by ring : 2 * t = t * 2 ^ 1)]
  exact hasConstRowSum_castSize _ _ (hasConstRowSum_transpose_pMat t 1 R)

end PMat

/-! ### 3. Recursive characterization `pRecMat` -/

section PRecMat

private def pRecMatAux (t : ℕ) :
    (n : ℕ) → Matrix (Fin (t * 4 ^ n)) (Fin (t * 4 ^ n)) ℕ
  | 0 => Matrix.of fun _ _ ↦ 1
  | 1 =>
    castSize (by ring) (by ring)
      (Matrix.kroneckerReindex
        (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin 2) (Fin 1) ℕ) (Matrix.reversal 2 ℕ))
        (Matrix.rectAllOnes (Fin t) (Fin (2 * t)) ℕ))
  | m + 2 =>
    castSize (pRecMat_succ_row_dim t (m + 1)) (pRecMat_succ_col_dim t (m + 1))
      (Matrix.kroneckerReindex
        (Matrix.kroneckerReindex
          (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (m + 2))) (Fin 1) ℕ)
            (Matrix.reversal 2 ℕ))
          (alpha (2 ^ (m + 1)) (pRecMatAux t (m + 1))))
        (Matrix.rectAllOnes (Fin 1) (Fin 2) ℕ))

/-- Recursive matrix sequence $P'_n$ defined by $P'_1 = J_{2, 1} \otimes K_2 \otimes J_{t, 2t}$
and $P'_{n+1} = J_{2^{n+1}, 1} \otimes K_2 \otimes \alpha_{2^n}(P'_n) \otimes J_{1, 2}$ for
$n \ge 1$. -/
def pRecMat (t n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (t * 4 ^ n)) (Fin (t * 4 ^ n)) R :=
  Matrix.of fun i j ↦
    if (Nat.rec
      (motive := fun k ↦ Matrix (Fin (t * 4 ^ k)) (Fin (t * 4 ^ k)) ℕ)
      (Matrix.of fun _ _ ↦ 1)
      (fun m prev ↦
        match m with
        | 0 =>
          castSize (by ring) (by ring)
            (Matrix.kroneckerReindex
              (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin 2) (Fin 1) ℕ)
                (Matrix.reversal 2 ℕ))
              (Matrix.rectAllOnes (Fin t) (Fin (2 * t)) ℕ))
        | k + 1 =>
          castSize
            (by
              have hdiv : (t * 4 ^ (k + 1)) / 2 ^ (k + 1) = t * 2 ^ (k + 1) := by
                rw [show t * 4 ^ (k + 1) = (t * 2 ^ (k + 1)) * 2 ^ (k + 1) by
                  rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]; ring]
                exact Nat.mul_div_left (t * 2 ^ (k + 1)) (by positivity)
              rw [hdiv, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow, pow_succ 2 (k + 1)]
              ring)
            (by
              rw [pow_succ 4 (k + 1)]
              ring)
            (Matrix.kroneckerReindex
              (Matrix.kroneckerReindex
                (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (k + 2))) (Fin 1) ℕ)
                  (Matrix.reversal 2 ℕ))
                (alpha (2 ^ (k + 1)) prev))
              (Matrix.rectAllOnes (Fin 1) (Fin 2) ℕ)))
      n) i j = 0 then 0 else 1

private theorem pRecMat_eq_natToZO (t n : ℕ) (R : Type*) [Zero R] [One R] :
    pRecMat t n R = natToZO R (pRecMatAux t n) := by
  have haux : ∀ k : ℕ,
      (Nat.rec
        (motive := fun k ↦ Matrix (Fin (t * 4 ^ k)) (Fin (t * 4 ^ k)) ℕ)
        (Matrix.of fun _ _ ↦ 1)
        (fun m prev ↦
          match m with
          | 0 =>
            castSize (by ring) (by ring)
              (Matrix.kroneckerReindex
                (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin 2) (Fin 1) ℕ)
                  (Matrix.reversal 2 ℕ))
                (Matrix.rectAllOnes (Fin t) (Fin (2 * t)) ℕ))
          | k + 1 =>
            castSize
              (by
                have hdiv : (t * 4 ^ (k + 1)) / 2 ^ (k + 1) = t * 2 ^ (k + 1) := by
                  rw [show t * 4 ^ (k + 1) = (t * 2 ^ (k + 1)) * 2 ^ (k + 1) by
                    rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]; ring]
                  exact Nat.mul_div_left (t * 2 ^ (k + 1)) (by positivity)
                rw [hdiv, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow, pow_succ 2 (k + 1)]
                ring)
              (by
                rw [pow_succ 4 (k + 1)]
                ring)
              (Matrix.kroneckerReindex
                (Matrix.kroneckerReindex
                  (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (k + 2))) (Fin 1) ℕ)
                    (Matrix.reversal 2 ℕ))
                  (alpha (2 ^ (k + 1)) prev))
                (Matrix.rectAllOnes (Fin 1) (Fin 2) ℕ)))
        k) = pRecMatAux t k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      cases m with
      | zero => rfl
      | succ k =>
        change castSize _ _
            (Matrix.kroneckerReindex
              (Matrix.kroneckerReindex
                (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (k + 2))) (Fin 1) ℕ)
                  (Matrix.reversal 2 ℕ))
                (alpha (2 ^ (k + 1)) _))
              (Matrix.rectAllOnes (Fin 1) (Fin 2) ℕ)) = pRecMatAux t (k + 2)
        rw [ih]
        rfl
  ext i j
  simp only [pRecMat, natToZO, Matrix.of_apply]
  rw [haux n]

private theorem isZeroOneMatrix_pRecMatAux (t n : ℕ) :
    AssociationScheme.IsZeroOneMatrix (pRecMatAux t n) := by
  induction n with
  | zero =>
    intro i j
    exact Or.inr rfl
  | succ m ih =>
    cases m with
    | zero =>
      refine isZeroOneMatrix_castSize _ _
        (isZeroOneMatrix_kroneckerReindex (isZeroOneMatrix_kroneckerReindex ?_ ?_) ?_)
      · exact Matrix.isZeroOneMatrix_rectAllOnes (Fin 2) (Fin 1) ℕ
      · exact isZeroOneMatrix_reversal 2 ℕ
      · exact Matrix.isZeroOneMatrix_rectAllOnes (Fin t) (Fin (2 * t)) ℕ
    | succ k =>
      refine isZeroOneMatrix_castSize _ _
        (isZeroOneMatrix_kroneckerReindex
          (isZeroOneMatrix_kroneckerReindex (isZeroOneMatrix_kroneckerReindex ?_ ?_) ?_) ?_)
      · exact Matrix.isZeroOneMatrix_rectAllOnes (Fin (2 ^ (k + 2))) (Fin 1) ℕ
      · exact isZeroOneMatrix_reversal 2 ℕ
      · exact alpha_isZeroOneMatrix (2 ^ (k + 1)) ih
      · exact Matrix.isZeroOneMatrix_rectAllOnes (Fin 1) (Fin 2) ℕ

/-- Base formula for `pRecMat t 1 R`:
$P'_1 = J_{2, 1} \otimes K_2 \otimes J_{t, 2t}$. -/
theorem pRecMat_one (t : ℕ) (R : Type*) [MulZeroOneClass R] :
    pRecMat t 1 R =
      castSize (by ring) (by ring)
        (Matrix.kroneckerReindex
          (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin 2) (Fin 1) R)
            (Matrix.reversal 2 R))
          (Matrix.rectAllOnes (Fin t) (Fin (2 * t)) R)) := by
  rw [pRecMat_eq_natToZO, pRecMatAux, natToZO_castSize,
    natToZO_kroneckerReindex R
      (isZeroOneMatrix_kroneckerReindex (Matrix.isZeroOneMatrix_rectAllOnes (Fin 2) (Fin 1) ℕ)
        (isZeroOneMatrix_reversal 2 ℕ))
      (Matrix.isZeroOneMatrix_rectAllOnes (Fin t) (Fin (2 * t)) ℕ),
    natToZO_kroneckerReindex R (Matrix.isZeroOneMatrix_rectAllOnes (Fin 2) (Fin 1) ℕ)
      (isZeroOneMatrix_reversal 2 ℕ),
    natToZO_rectAllOnes, natToZO_reversal, natToZO_rectAllOnes]

/-- Recurrence relation for `pRecMat t (n + 1) R` when `1 ≤ n`:
$P'_{n+1} = J_{2^{n+1}, 1} \otimes K_2 \otimes \alpha_{2^n}(P'_n) \otimes J_{1, 2}$. -/
theorem pRecMat_succ {t : ℕ} {n : ℕ} (hn : 1 ≤ n) {R : Type*} [MulZeroOneClass R] :
    pRecMat t (n + 1) R =
      castSize
          (by
            have hdiv : (t * 4 ^ n) / 2 ^ n = t * 2 ^ n := by
              rw [show t * 4 ^ n = (t * 2 ^ n) * 2 ^ n by
                rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]; ring]
              exact Nat.mul_div_left (t * 2 ^ n) (by positivity)
            rw [hdiv, show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]
            ring)
          (by ring)
        (Matrix.kroneckerReindex
          (Matrix.kroneckerReindex
            (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin (2 ^ (n + 1))) (Fin 1) R)
              (Matrix.reversal 2 R))
            (alpha (2 ^ n) (pRecMat t n R)))
          (Matrix.rectAllOnes (Fin 1) (Fin 2) R)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pRecMat_eq_natToZO t (m + 2) R, pRecMatAux, natToZO_castSize]
  have h1 := isZeroOneMatrix_kroneckerReindex
    (Matrix.isZeroOneMatrix_rectAllOnes (Fin (2 ^ (m + 2))) (Fin 1) ℕ)
    (isZeroOneMatrix_reversal 2 ℕ)
  have h2 := alpha_isZeroOneMatrix (2 ^ (m + 1)) (isZeroOneMatrix_pRecMatAux t (m + 1))
  rw [natToZO_kroneckerReindex R (isZeroOneMatrix_kroneckerReindex h1 h2)
      (Matrix.isZeroOneMatrix_rectAllOnes (Fin 1) (Fin 2) ℕ),
    natToZO_kroneckerReindex R h1 h2,
    natToZO_kroneckerReindex R (Matrix.isZeroOneMatrix_rectAllOnes (Fin (2 ^ (m + 2))) (Fin 1) ℕ)
      (isZeroOneMatrix_reversal 2 ℕ),
    natToZO_rectAllOnes, natToZO_reversal, natToZO_alpha, natToZO_rectAllOnes,
    ← pRecMat_eq_natToZO]

private theorem alpha_kroneckerReindex_rectAllOnes_left' {s q l : ℕ} (hs : 0 < s) {R : Type*}
    [MulOneClass R] (Z : Matrix (Fin q) (Fin l) R) :
    alpha s (Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin s) (Fin 1) R) Z) =
      castSize (Nat.mul_div_right q hs).symm (Nat.one_mul l).symm Z := by
  have h := alpha_kroneckerReindex_rectAllOnes_left hs Z
  conv_rhs => rw [← h]
  rw [castSize_trans, castSize_rfl]

private theorem kroneckerReindex_assoc' {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ} {R : Type*} [Semigroup R]
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (C : Matrix (Fin m₃) (Fin n₃) R) :
    Matrix.kroneckerReindex (Matrix.kroneckerReindex A B) C =
      castSize (Nat.mul_assoc m₁ m₂ m₃).symm (Nat.mul_assoc n₁ n₂ n₃).symm
        (Matrix.kroneckerReindex A (Matrix.kroneckerReindex B C)) := by
  rw [← kroneckerReindex_assoc, castSize_trans, castSize_rfl]

private theorem pRecMat_eq_pMat_int (t : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    pRecMat t n ℤ = pMat t n ℤ := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with hm | hm
    · obtain rfl : m = 0 := by omega
      have h01 : (0 + 1 : ℕ) = 1 := rfl
      rw [h01, pRecMat_one, pMat_def]
      have hJ1 : Matrix.rectAllOnes (Fin 2) (Fin 1) ℤ =
          castSize (by ring) rfl (Matrix.rectAllOnes (Fin (2 ^ 1)) (Fin 1) ℤ) := rfl
      have hK : Matrix.reversal 2 ℤ =
          castSize (by ring) (by ring) (Matrix.reversal (2 ^ 1) ℤ) := by
        rw [castSize_reversal]
      have hJ2 : Matrix.rectAllOnes (Fin t) (Fin (2 * t)) ℤ =
          castSize rfl (by ring) (Matrix.rectAllOnes (Fin t) (Fin (t * 2 ^ 1)) ℤ) := rfl
      rw [hJ1, hK, kroneckerReindex_castSize_left, kroneckerReindex_castSize_right,
        castSize_trans, hJ2, kroneckerReindex_castSize_left, kroneckerReindex_castSize_right,
        castSize_trans, castSize_trans]
    · have hm1 : 1 ≤ m := by omega
      rw [pRecMat_succ hm1, ih hm1, pMat_eq_kroneckerReindex_right t m ℤ, alpha_castSize,
        alpha_kroneckerReindex_rectAllOnes_left' (by positivity), castSize_trans]
      rw [kroneckerReindex_castSize_right, kroneckerReindex_castSize_left, castSize_trans]
      have hK : Matrix.kroneckerReindex (Matrix.reversal 2 ℤ) (Matrix.reversal (2 ^ m) ℤ) =
          castSize (by ring : 2 ^ (m + 1) = 2 * 2 ^ m) (by ring : 2 ^ (m + 1) = 2 * 2 ^ m)
            (Matrix.reversal (2 ^ (m + 1)) ℤ) := by
        rw [kroneckerReindex_reversal_reversal, castSize_reversal]
      have hJ : Matrix.kroneckerReindex (Matrix.rectAllOnes (Fin t) (Fin (t * 2 ^ m)) ℤ)
            (Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ) =
          castSize (Nat.mul_one t).symm (by ring : t * 2 ^ (m + 1) = (t * 2 ^ m) * 2)
            (Matrix.rectAllOnes (Fin t) (Fin (t * 2 ^ (m + 1))) ℤ) := by
        rw [kroneckerReindex_rectAllOnes, castSize_rectAllOnes]
      rw [pMat_def]
      set Jtop := Matrix.rectAllOnes (Fin (2 ^ (m + 1))) (Fin 1) ℤ
      set K₂ := Matrix.reversal 2 ℤ
      set Km := Matrix.reversal (2 ^ m) ℤ
      set Jbot := Matrix.rectAllOnes (Fin t) (Fin (t * 2 ^ m)) ℤ
      set J₁₂ := Matrix.rectAllOnes (Fin 1) (Fin 2) ℤ
      rw [← kroneckerReindex_assoc (Matrix.kroneckerReindex Jtop K₂) Km Jbot,
        kroneckerReindex_assoc' Jtop K₂ Km,
        kroneckerReindex_castSize_left, kroneckerReindex_castSize_left, castSize_trans,
        kroneckerReindex_castSize_left, castSize_trans,
        kroneckerReindex_assoc' (Matrix.kroneckerReindex Jtop (Matrix.kroneckerReindex K₂ Km))
          Jbot J₁₂,
        castSize_trans, hK, hJ,
        kroneckerReindex_castSize_right _ _ (Matrix.kroneckerReindex Jtop _),
        kroneckerReindex_castSize_right _ _ Jtop,
        kroneckerReindex_castSize_left, castSize_trans, castSize_trans]

/-- For every `n ≥ 1`, the recursively defined matrix `pRecMat t n R` coincides with
`pMat t n R`. -/
theorem pRecMat_eq_pMat {t : ℕ} {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 1 ≤ n) :
    pRecMat t n R = pMat t n R := by
  have hint := pRecMat_eq_pMat_int t hn
  ext i j
  have hij := congr_fun (congr_fun hint i) j
  rw [pRecMat_eq_natToZO, natToZO, Matrix.of_apply, pMat_apply] at hij ⊢
  by_cases h1 : pRecMatAux t n i j = 0 <;>
    by_cases h2 : (i.val / t) % 2 ^ n + j.val / (t * 2 ^ n) + 1 = 2 ^ n <;>
    simp [h1, h2] at hij ⊢

/-- Every matrix `pRecMat t n R` is a $\{0, 1\}$-matrix. -/
theorem isZeroOneMatrix_pRecMat (t n : ℕ) (R : Type*) [Zero R] [One R] :
    AssociationScheme.IsZeroOneMatrix (pRecMat t n R) := by
  intro i j
  rw [pRecMat_eq_natToZO, natToZO, Matrix.of_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end PRecMat

/-! ### 4. Blockiness predicates and automatic product identities -/

section Blockiness

/-- Predicate asserting that every row of an $m \times (K L)$ matrix `M` consists of $K$
contiguous blocks of length $L$, with one block equal to all ones and all other blocks equal to
all zeros. -/
def HasUniqueOnesRowBlock {m K L : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin (K * L)) R) : Prop :=
  ∀ i : Fin m, ∃ b : Fin K, ∀ (b' : Fin K) (r : Fin L),
    M i (finProdFinEquiv (b', r)) = if b' = b then 1 else 0

/-- Definitional unfolding of `HasUniqueOnesRowBlock`. -/
theorem hasUniqueOnesRowBlock_def {m K L : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin m) (Fin (K * L)) R) :
    HasUniqueOnesRowBlock M =
      (∀ i : Fin m, ∃ b : Fin K, ∀ (b' : Fin K) (r : Fin L),
        M i (finProdFinEquiv (b', r)) = if b' = b then 1 else 0) :=
  rfl

/-- Any matrix satisfying `HasUniqueOnesRowBlock` is a $\{0, 1\}$-matrix. -/
theorem hasUniqueOnesRowBlock_isZeroOneMatrix {m K L : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin m) (Fin (K * L)) R} (hM : HasUniqueOnesRowBlock M) :
    AssociationScheme.IsZeroOneMatrix M := by
  intro i j
  obtain ⟨b, hb⟩ := hM i
  obtain ⟨⟨b', r⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [hb b' r]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- When `K = 2`, `0 < L`, and `(0 : R) ≠ 1`, `HasUniqueOnesRowBlock M` is equivalent to each row
having a unique half of length `L` consisting of all ones and the other half consisting of all
zeros. -/
theorem hasUniqueOnesRowBlock_fin_two_iff {m L : ℕ} (hL : 0 < L) {R : Type*} [Zero R] [One R]
    (h01 : (0 : R) ≠ 1) (M : Matrix (Fin m) (Fin (2 * L)) R) :
    HasUniqueOnesRowBlock M ↔
      ∀ i : Fin m, ∃! b : Fin 2,
        (∀ r : Fin L, M i (finProdFinEquiv (b, r)) = 1) ∧
        (∀ b' : Fin 2, b' ≠ b → ∀ r : Fin L, M i (finProdFinEquiv (b', r)) = 0) := by
  constructor
  · intro hM i
    obtain ⟨b, hb⟩ := hM i
    refine ⟨b, ⟨fun r ↦ ?_, fun b' hne r ↦ ?_⟩, fun b₁ ⟨hb₁, _⟩ ↦ ?_⟩
    · simp [hb b r]
    · simp [hb b' r, hne]
    · by_contra hne
      have h0 := hb b₁ ⟨0, hL⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at h0
      exact h01 (h0.symm.trans (hb₁ ⟨0, hL⟩))
  · intro h i
    obtain ⟨b, ⟨hb1, hb0⟩, _⟩ := h i
    refine ⟨b, fun b' r ↦ ?_⟩
    split_ifs with hbb'
    · subst hbb'
      exact hb1 r
    · exact hb0 b' hbb' r

/-- Predicate asserting that an $(K L) \times n$ matrix `M` is a $\{0, 1\}$-matrix whose columns,
when partitioned into $K$ contiguous blocks of length $L$, each sum to `t` in every block. -/
def HasColBlockSum {K L n : ℕ} {R : Type*} [Zero R] [One R] [AddCommMonoid R]
    (M : Matrix (Fin (K * L)) (Fin n) R) (t : R) : Prop :=
  AssociationScheme.IsZeroOneMatrix M ∧
    ∀ (j : Fin n) (b : Fin K), ∑ r : Fin L, M (finProdFinEquiv (b, r)) j = t

/-- Definitional unfolding of `HasColBlockSum`. -/
theorem hasColBlockSum_def {K L n : ℕ} {R : Type*} [Zero R] [One R] [AddCommMonoid R]
    (M : Matrix (Fin (K * L)) (Fin n) R) (t : R) :
    HasColBlockSum M t =
      (AssociationScheme.IsZeroOneMatrix M ∧
        ∀ (j : Fin n) (b : Fin K), ∑ r : Fin L, M (finProdFinEquiv (b, r)) j = t) :=
  rfl

/-- Over a characteristic-zero ring with decidable equality, `HasColBlockSum M (t : R)` is
equivalent to `M` being a $\{0, 1\}$-matrix with exactly `t` ones in each column block. -/
theorem hasColBlockSum_iff_card_filter {K L n : ℕ} {R : Type*} [Ring R] [CharZero R]
    [DecidableEq R] (M : Matrix (Fin (K * L)) (Fin n) R) (t : ℕ) :
    HasColBlockSum M (t : R) ↔
      AssociationScheme.IsZeroOneMatrix M ∧
        ∀ (j : Fin n) (b : Fin K),
          (Finset.univ.filter fun r : Fin L ↦ M (finProdFinEquiv (b, r)) j = 1).card = t := by
  refine and_congr_right fun hzo ↦ forall₂_congr fun j b ↦ ?_
  have hsum : ∑ r : Fin L, M (finProdFinEquiv (b, r)) j =
      ((Finset.univ.filter fun r : Fin L ↦ M (finProdFinEquiv (b, r)) j = 1).card : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases hzo (finProdFinEquiv (b, r)) j with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsum, Nat.cast_inj]

/-- Every row of `pMat t n R`, partitioned into $2^n$ blocks of length $t \cdot 2^n$, has one
all-ones block and all other blocks all-zeros. -/
theorem pMat_hasUniqueOnesRowBlock (t n : ℕ) (R : Type*) [Zero R] [One R] :
    HasUniqueOnesRowBlock
      (castSize rfl (by rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]; ring :
        t * 4 ^ n = 2 ^ n * (t * 2 ^ n)) (pMat t n R)) := by
  intro i
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact absurd i.isLt (by simp)
  have h2n : 0 < 2 ^ n := by positivity
  have ht2n : 0 < t * 2 ^ n := Nat.mul_pos ht h2n
  let q : ℕ := (i.val / t) % 2 ^ n
  have hq : q < 2 ^ n := Nat.mod_lt _ h2n
  have hsub : 2 ^ n - 1 - q ≤ 2 ^ n - 1 := Nat.sub_le _ _
  let b₀ : Fin (2 ^ n) := ⟨2 ^ n - 1 - q, by omega⟩
  refine ⟨b₀, fun b' r ↦ ?_⟩
  rw [castSize_apply, pMat_apply]
  have hr : r.val < t * 2 ^ n := r.isLt
  have hdiv : (finProdFinEquiv (b', r)).val / (t * 2 ^ n) = b'.val := by
    change (r.val + (t * 2 ^ n) * b'.val) / (t * 2 ^ n) = b'.val
    rw [Nat.add_mul_div_left _ _ ht2n, Nat.div_eq_of_lt hr, zero_add]
  change (if q + (finProdFinEquiv (b', r)).val / (t * 2 ^ n) + 1 = 2 ^ n then (1 : R) else 0) =
    if b' = b₀ then 1 else 0
  rw [hdiv]
  have hb' : b'.val < 2 ^ n := b'.isLt
  have hiff : q + b'.val + 1 = 2 ^ n ↔ b' = b₀ := by
    rw [Fin.ext_iff]
    change q + b'.val + 1 = 2 ^ n ↔ b'.val = 2 ^ n - 1 - q
    omega
  simp [hiff]

/-- Every column of `pMat t n R`, partitioned into $2^n$ blocks of length $t \cdot 2^n$, sums to
`t` in each block. -/
theorem pMat_hasColBlockSum (t n : ℕ) (R : Type*) [NonAssocSemiring R] :
    HasColBlockSum
      (castSize (by rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow]; ring :
        t * 4 ^ n = 2 ^ n * (t * 2 ^ n)) rfl (pMat t n R)) (t : R) := by
  refine ⟨isZeroOneMatrix_castSize _ _ (isZeroOneMatrix_pMat t n R), fun j b ↦ ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Nat.cast_zero]
    exact sum_fin_eq_zero (by ring) _
  have h2n : 0 < 2 ^ n := by positivity
  have hj_lt : j.val < (t * 2 ^ n) * 2 ^ n :=
    Nat.lt_of_lt_of_eq j.isLt (by rw [pMat_block_dim, Nat.mul_comm])
  let q : ℕ := j.val / (t * 2 ^ n)
  have hq : q < 2 ^ n := Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ n) (t * 2 ^ n) ▸ hj_lt)
  have hsub : 2 ^ n - 1 - q ≤ 2 ^ n - 1 := Nat.sub_le _ _
  let c₀ : Fin (2 ^ n) := ⟨2 ^ n - 1 - q, by omega⟩
  let e : Fin (2 ^ n) × Fin t ≃ Fin (t * 2 ^ n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm (2 ^ n) t))
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ (c : Fin (2 ^ n)) (d : Fin t),
      (castSize (pMat_block_dim t n) rfl (pMat t n R))
          (finProdFinEquiv (b, e (c, d))) j =
        if c = c₀ then (1 : R) else 0 := by
    intro c d
    rw [castSize_apply, pMat_apply]
    have hd : d.val < t := d.isLt
    have hc : c.val < 2 ^ n := c.isLt
    have hval : (finProdFinEquiv (b, e (c, d))).val =
        d.val + t * (c.val + 2 ^ n * b.val) := by
      change (d.val + t * c.val) + (t * 2 ^ n) * b.val = _
      ring
    have hdiv : ((finProdFinEquiv (b, e (c, d))).val / t) % 2 ^ n = c.val := by
      rw [hval, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt hd, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    change (if ((finProdFinEquiv (b, e (c, d))).val / t) % 2 ^ n + q + 1 = 2 ^ n
      then (1 : R) else 0) = if c = c₀ then 1 else 0
    rw [hdiv]
    have hiff : c.val + q + 1 = 2 ^ n ↔ c = c₀ := by
      rw [Fin.ext_iff]
      change c.val + q + 1 = 2 ^ n ↔ c.val = 2 ^ n - 1 - q
      omega
    simp [hiff]
  simp_rw [hterm]
  rw [Finset.sum_eq_single c₀]
  · simp
  · intro c _ hne
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ c₀))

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

/-- Row-blockiness specialization for `pMatOne t R` with `K = 2` and `L = 2 * t`. -/
theorem pMatOne_hasUniqueOnesRowBlock (t : ℕ) (R : Type*) [Zero R] [One R] :
    HasUniqueOnesRowBlock
      (castSize rfl (by ring : 4 * t = 2 * (2 * t)) (pMatOne t R)) :=
  hasUniqueOnesRowBlock_cast (K₁ := 2 ^ 1) (L₁ := t * 2 ^ 1) (K₂ := 2) (L₂ := 2 * t)
    (by ring) (by ring) (by ring) (by ring) (pMat_hasUniqueOnesRowBlock t 1 R)

/-- Column-block-sum specialization for `pMatOne t R` with `K = 2`, `L = 2 * t`, and block sum
`(t : R)`. -/
theorem pMatOne_hasColBlockSum (t : ℕ) (R : Type*) [NonAssocSemiring R] :
    HasColBlockSum
      (castSize (by ring : 4 * t = 2 * (2 * t)) rfl (pMatOne t R)) (t : R) :=
  hasColBlockSum_cast (K₁ := 2 ^ 1) (L₁ := t * 2 ^ 1) (K₂ := 2) (L₂ := 2 * t)
    (by ring) (by ring) (by ring) (by ring) (pMat_hasColBlockSum t 1 R)

/-- Automatic product identity: if `M` has unique all-ones row blocks and `N` has constant column
block sum `c`, then `M * N = c • Matrix.rectAllOnes (Fin m) (Fin p) R`. -/
theorem mul_eq_rectAllOnes_of_blockiness {m K L p : ℕ} {R : Type*} [NonAssocSemiring R]
    {M : Matrix (Fin m) (Fin (K * L)) R} {N : Matrix (Fin (K * L)) (Fin p) R} {c : R}
    (hM : HasUniqueOnesRowBlock M) (hN : HasColBlockSum N c) :
    M * N = c • Matrix.rectAllOnes (Fin m) (Fin p) R := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.rectAllOnes_apply, smul_eq_mul, mul_one,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  obtain ⟨b, hb⟩ := hM i
  have hterm : ∀ b' : Fin K,
      ∑ r : Fin L, M i (finProdFinEquiv (b', r)) * N (finProdFinEquiv (b', r)) j =
        if b' = b then c else 0 := by
    intro b'
    simp_rw [hb b']
    split_ifs with hbb'
    · subst hbb'
      simp [hN.2 j b']
    · simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hne
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ b))

/-- Dimension-cast version of `mul_eq_rectAllOnes_of_blockiness` for matrices of inner size
`n = K * L`. -/
theorem mul_eq_rectAllOnes_of_blockiness_cast {m n p K L : ℕ} {hn : n = K * L}
    {R : Type*} [NonAssocSemiring R] {M : Matrix (Fin m) (Fin n) R}
    {N : Matrix (Fin n) (Fin p) R} {c : R}
    (hM : HasUniqueOnesRowBlock (castSize rfl hn M))
    (hN : HasColBlockSum (castSize hn rfl N) c) :
    M * N = c • Matrix.rectAllOnes (Fin m) (Fin p) R := by
  have hmul := mul_eq_rectAllOnes_of_blockiness hM hN
  rw [castSize_mul, castSize_rfl] at hmul
  exact hmul

/-- Squaring `pMat t n R` yields `t • J_{t · 4^n}`. -/
theorem pMat_sq (t n : ℕ) (R : Type*) [Semiring R] :
    pMat t n R * pMat t n R = (t : R) • AssociationScheme.allOnes (Fin (t * 4 ^ n)) R := by
  have h := mul_eq_rectAllOnes_of_blockiness_cast
    (pMat_hasUniqueOnesRowBlock t n R) (pMat_hasColBlockSum t n R)
  rwa [Matrix.rectAllOnes_eq_allOnes] at h

/-- Squaring `pMatOne t R` yields `t • J_{4t}`. -/
theorem pMatOne_sq (t : ℕ) (R : Type*) [Semiring R] :
    pMatOne t R * pMatOne t R = (t : R) • AssociationScheme.allOnes (Fin (4 * t)) R := by
  rw [pMatOne_def, castSize_mul, pMat_sq, castSize_smul, ← Matrix.rectAllOnes_eq_allOnes,
    castSize_rectAllOnes, Matrix.rectAllOnes_eq_allOnes]

end Blockiness

/-! ### 5. Step-two compatibility equations and construction of `G₂` -/

section StepTwo

/-- Full system of six quadratic compatibility equations and four degree equations for the
step-two coupling matrices `B₁` and `C₁`. -/
def IsStep2Equations {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (k lam : ℕ) : Prop :=
  B₁ * C₁ = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin v) ℤ ∧
    B₁ * pMatOne t ℤ = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
    pMatOne t ℤ * C₁ = (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
    A₁ * B₁ + ((t : ℤ) - lam) • B₁ = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
    C₁ * A₁ + ((t : ℤ) - lam) • C₁ = (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
    C₁ * B₁ + ((t : ℤ) - lam) • pMatOne t ℤ =
      (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ ∧
    B₁ * Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ =
      ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
    Matrix.rectAllOnes (Fin v) (Fin v) ℤ * B₁ =
      (k : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
    C₁ * Matrix.rectAllOnes (Fin v) (Fin v) ℤ =
      (k : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
    Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ * C₁ =
      ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ

/-- Definitional unfolding of `IsStep2Equations`. -/
theorem isStep2Equations_def {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (k lam : ℕ) :
    IsStep2Equations A₁ B₁ C₁ k lam =
      (B₁ * C₁ = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin v) ℤ ∧
        B₁ * pMatOne t ℤ = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        pMatOne t ℤ * C₁ = (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
        A₁ * B₁ + ((t : ℤ) - lam) • B₁ =
          (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        C₁ * A₁ + ((t : ℤ) - lam) • C₁ =
          (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
        C₁ * B₁ + ((t : ℤ) - lam) • pMatOne t ℤ =
          (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ ∧
        B₁ * Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ =
          ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        Matrix.rectAllOnes (Fin v) (Fin v) ℤ * B₁ =
          (k : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        C₁ * Matrix.rectAllOnes (Fin v) (Fin v) ℤ =
          (k : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
        Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ * C₁ =
          ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ) :=
  rfl

/-- Characterization of `IsStep2Equations`. -/
@[grind =]
theorem isStep2Equations_iff {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (k lam : ℕ) :
    IsStep2Equations A₁ B₁ C₁ k lam ↔
      B₁ * C₁ = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin v) ℤ ∧
        B₁ * pMatOne t ℤ = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        pMatOne t ℤ * C₁ = (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
        A₁ * B₁ + ((t : ℤ) - lam) • B₁ =
          (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        C₁ * A₁ + ((t : ℤ) - lam) • C₁ =
          (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
        C₁ * B₁ + ((t : ℤ) - lam) • pMatOne t ℤ =
          (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ ∧
        B₁ * Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ =
          ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        Matrix.rectAllOnes (Fin v) (Fin v) ℤ * B₁ =
          (k : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        C₁ * Matrix.rectAllOnes (Fin v) (Fin v) ℤ =
          (k : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
        Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ * C₁ =
          ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ :=
  .rfl

/-- Reduced step-two compatibility predicate requiring row-blockiness of `B₁`, column-blockiness
of `C₁`, the three linear compatibility equations, and the four degree equations. -/
def IsStep2Compatible {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (k lam : ℕ) : Prop :=
  HasUniqueOnesRowBlock (castSize rfl (by ring : 4 * t = 2 * (2 * t)) B₁) ∧
    HasColBlockSum (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) (t : ℤ) ∧
    A₁ * B₁ + ((t : ℤ) - lam) • B₁ = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
    C₁ * A₁ + ((t : ℤ) - lam) • C₁ = (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
    C₁ * B₁ + ((t : ℤ) - lam) • pMatOne t ℤ =
      (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ ∧
    B₁ * Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ =
      ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
    Matrix.rectAllOnes (Fin v) (Fin v) ℤ * B₁ =
      (k : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
    C₁ * Matrix.rectAllOnes (Fin v) (Fin v) ℤ =
      (k : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
    Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ * C₁ =
      ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ

/-- Definitional unfolding of `IsStep2Compatible`. -/
theorem isStep2Compatible_def {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (k lam : ℕ) :
    IsStep2Compatible A₁ B₁ C₁ k lam =
      (HasUniqueOnesRowBlock (castSize rfl (by ring : 4 * t = 2 * (2 * t)) B₁) ∧
        HasColBlockSum (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) (t : ℤ) ∧
        A₁ * B₁ + ((t : ℤ) - lam) • B₁ =
          (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        C₁ * A₁ + ((t : ℤ) - lam) • C₁ =
          (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
        C₁ * B₁ + ((t : ℤ) - lam) • pMatOne t ℤ =
          (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ ∧
        B₁ * Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ =
          ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        Matrix.rectAllOnes (Fin v) (Fin v) ℤ * B₁ =
          (k : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        C₁ * Matrix.rectAllOnes (Fin v) (Fin v) ℤ =
          (k : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
        Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ * C₁ =
          ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ) :=
  rfl

/-- Characterization of `IsStep2Compatible`. -/
@[grind =]
theorem isStep2Compatible_iff {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (k lam : ℕ) :
    IsStep2Compatible A₁ B₁ C₁ k lam ↔
      HasUniqueOnesRowBlock (castSize rfl (by ring : 4 * t = 2 * (2 * t)) B₁) ∧
        HasColBlockSum (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) (t : ℤ) ∧
        A₁ * B₁ + ((t : ℤ) - lam) • B₁ =
          (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        C₁ * A₁ + ((t : ℤ) - lam) • C₁ =
          (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
        C₁ * B₁ + ((t : ℤ) - lam) • pMatOne t ℤ =
          (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ ∧
        B₁ * Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ =
          ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        Matrix.rectAllOnes (Fin v) (Fin v) ℤ * B₁ =
          (k : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ ∧
        C₁ * Matrix.rectAllOnes (Fin v) (Fin v) ℤ =
          (k : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ ∧
        Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ * C₁ =
          ((2 * t : ℕ) : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ :=
  .rfl

namespace IsStep2Compatible

section Accessors

variable {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
  {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}

/-- Row-blockiness accessor for `IsStep2Compatible`. -/
theorem rowBlock (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    HasUniqueOnesRowBlock (castSize rfl (by ring : 4 * t = 2 * (2 * t)) B₁) :=
  h.1

/-- Column-block-sum accessor for `IsStep2Compatible`. -/
theorem colBlock (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    HasColBlockSum (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) (t : ℤ) :=
  h.2.1

/-- `B₁` is a $\{0, 1\}$-matrix under `IsStep2Compatible`. -/
theorem isZeroOneMatrix_bMat (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    AssociationScheme.IsZeroOneMatrix B₁ := by
  have hzo := isZeroOneMatrix_castSize rfl (by ring : 2 * (2 * t) = 4 * t)
    (hasUniqueOnesRowBlock_isZeroOneMatrix h.rowBlock)
  rw [castSize_trans, castSize_rfl] at hzo
  exact hzo

/-- `C₁` is a $\{0, 1\}$-matrix under `IsStep2Compatible`. -/
theorem isZeroOneMatrix_cMat (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    AssociationScheme.IsZeroOneMatrix C₁ := by
  have hzo := isZeroOneMatrix_castSize (by ring : 2 * (2 * t) = 4 * t) rfl h.colBlock.1
  rw [castSize_trans, castSize_rfl] at hzo
  exact hzo

/-- Automatic product identity $B_1 C_1 = t J_{v, v}$ from blockiness. -/
theorem bMat_mul_cMat (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    B₁ * C₁ = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin v) ℤ :=
  mul_eq_rectAllOnes_of_blockiness_cast h.rowBlock h.colBlock

/-- Automatic product identity $B_1 P_1 = t J_{v, 4t}$ from blockiness. -/
theorem bMat_mul_pMatOne (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    B₁ * pMatOne t ℤ = (t : ℤ) • Matrix.rectAllOnes (Fin v) (Fin (4 * t)) ℤ :=
  mul_eq_rectAllOnes_of_blockiness_cast h.rowBlock (pMatOne_hasColBlockSum t ℤ)

/-- Automatic product identity $P_1 C_1 = t J_{4t, v}$ from blockiness. -/
theorem pMatOne_mul_cMat (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    pMatOne t ℤ * C₁ = (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin v) ℤ :=
  mul_eq_rectAllOnes_of_blockiness_cast (pMatOne_hasUniqueOnesRowBlock t ℤ) h.colBlock

/-- Every `IsStep2Compatible` tuple satisfies all ten equations of `IsStep2Equations`. -/
theorem toIsStep2Equations (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    IsStep2Equations A₁ B₁ C₁ k lam :=
  ⟨h.bMat_mul_cMat, h.bMat_mul_pMatOne, h.pMatOne_mul_cMat, h.2.2⟩

end Accessors

end IsStep2Compatible

private theorem eq_zero_of_v_eq_zero {t lam : ℕ} {A₁ : Matrix (Fin 0) (Fin 0) ℤ}
    {B₁ : Matrix (Fin 0) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin 0) ℤ} {k : ℕ}
    (heq : IsStep2Equations A₁ B₁ C₁ k lam) : t = 0 := by
  by_contra ht
  have h4t : 0 < 4 * t := by omega
  have hcb : C₁ * B₁ = 0 := by
    ext i j
    simp [Matrix.mul_apply]
  have h5 := congr_fun (congr_fun heq.2.2.2.2.2.1 ⟨0, h4t⟩) ⟨0, h4t⟩
  rw [Matrix.add_apply, hcb, Matrix.zero_apply, zero_add, Matrix.smul_apply, pMatOne_def,
    castSize_apply, pMat_apply] at h5
  have hpow : (2 ^ 1 : ℕ) = 2 := rfl
  simp only [Nat.zero_div, Nat.zero_mod, zero_add, hpow, Matrix.smul_apply,
    Matrix.rectAllOnes_apply, smul_eq_mul, mul_one] at h5
  change ((t : ℤ) - lam) * (if (1 : ℕ) = 2 then (1 : ℤ) else 0) = (t : ℤ) at h5
  simp at h5
  omega

private theorem hasConstRowSum_bMat_of_equations {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}
    (heq : IsStep2Equations A₁ B₁ C₁ k lam) :
    B₁.HasConstRowSum ((2 * t : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Matrix.hasConstRowSum_iff]
    intro i
    simp
  · exact hasConstRowSum_of_mul_rectAllOnes (by omega : 0 < 4 * t) heq.2.2.2.2.2.2.1

private theorem hasConstRowSum_transpose_bMat_of_equations {v t : ℕ}
    {A₁ : Matrix (Fin v) (Fin v) ℤ} {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ}
    {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}
    (heq : IsStep2Equations A₁ B₁ C₁ k lam) :
    B₁ᵀ.HasConstRowSum (k : ℤ) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · obtain rfl := eq_zero_of_v_eq_zero heq
    rw [Matrix.hasConstRowSum_iff]
    intro j
    exact Fin.elim0 j
  · exact hasConstRowSum_transpose_of_rectAllOnes_mul hv heq.2.2.2.2.2.2.2.1

private theorem hasConstRowSum_cMat_of_equations {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}
    (heq : IsStep2Equations A₁ B₁ C₁ k lam) :
    C₁.HasConstRowSum (k : ℤ) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · obtain rfl := eq_zero_of_v_eq_zero heq
    rw [Matrix.hasConstRowSum_iff]
    intro i
    exact Fin.elim0 i
  · exact hasConstRowSum_of_mul_rectAllOnes hv heq.2.2.2.2.2.2.2.2.1

private theorem hasConstRowSum_transpose_cMat_of_equations {v t : ℕ}
    {A₁ : Matrix (Fin v) (Fin v) ℤ} {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ}
    {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}
    (heq : IsStep2Equations A₁ B₁ C₁ k lam) :
    C₁ᵀ.HasConstRowSum ((2 * t : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Matrix.hasConstRowSum_iff]
    intro j
    simp
  · exact hasConstRowSum_transpose_of_rectAllOnes_mul (by omega : 0 < 4 * t)
      heq.2.2.2.2.2.2.2.2.2

namespace IsStep2Compatible

variable {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
  {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}

/-- Every row of `B₁` sums to `2 * t` under `IsStep2Compatible`. -/
theorem hasConstRowSum_bMat (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    B₁.HasConstRowSum ((2 * t : ℕ) : ℤ) :=
  hasConstRowSum_bMat_of_equations h.toIsStep2Equations

/-- Every column of `B₁` sums to `k` under `IsStep2Compatible`. -/
theorem hasConstRowSum_transpose_bMat (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    B₁ᵀ.HasConstRowSum (k : ℤ) :=
  hasConstRowSum_transpose_bMat_of_equations h.toIsStep2Equations

/-- Every row of `C₁` sums to `k` under `IsStep2Compatible`. -/
theorem hasConstRowSum_cMat (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    C₁.HasConstRowSum (k : ℤ) :=
  hasConstRowSum_cMat_of_equations h.toIsStep2Equations

/-- Every column of `C₁` sums to `2 * t` under `IsStep2Compatible`. -/
theorem hasConstRowSum_transpose_cMat (h : IsStep2Compatible A₁ B₁ C₁ k lam) :
    C₁ᵀ.HasConstRowSum ((2 * t : ℕ) : ℤ) :=
  hasConstRowSum_transpose_cMat_of_equations h.toIsStep2Equations

end IsStep2Compatible

/-- Equivalence between `IsStep2Compatible` and the conjunction of `IsStep2Equations` with the
row-blockiness and column-blockiness conditions. -/
theorem isStep2Compatible_iff_equations_and_blockiness {v t : ℕ}
    (A₁ : Matrix (Fin v) (Fin v) ℤ) (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ)
    (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) (k lam : ℕ) :
    IsStep2Compatible A₁ B₁ C₁ k lam ↔
      IsStep2Equations A₁ B₁ C₁ k lam ∧
        HasUniqueOnesRowBlock (castSize rfl (by ring : 4 * t = 2 * (2 * t)) B₁) ∧
        HasColBlockSum (castSize (by ring : 4 * t = 2 * (2 * t)) rfl C₁) (t : ℤ) :=
  ⟨fun h ↦ ⟨h.toIsStep2Equations, h.rowBlock, h.colBlock⟩,
    fun ⟨heq, hB, hC⟩ ↦ ⟨hB, hC, heq.2.2.2⟩⟩

/-- Step-two adjacency matrix `aTwoMat A₁ B₁ C₁` of order `2 * v + 8 * t` built from `A₁`, `B₁`,
`C₁`, and `P₁ = pMatOne t ℤ`. -/
def aTwoMat {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) :
    Matrix (Fin (2 * v + 8 * t)) (Fin (2 * v + 8 * t)) ℤ :=
  castSize (by ring) (by ring) (block4x4 A₁ B₁ C₁ (pMatOne t ℤ))

/-- Definitional unfolding of `aTwoMat`. -/
theorem aTwoMat_def {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) :
    aTwoMat A₁ B₁ C₁ = castSize (by ring) (by ring) (block4x4 A₁ B₁ C₁ (pMatOne t ℤ)) :=
  rfl

/-- Regrouping `aTwoMat A₁ B₁ C₁` as a nested $2 \times 2$ block matrix. -/
theorem aTwoMat_eq_block2x2 {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) :
    aTwoMat A₁ B₁ C₁ =
      castSize (by ring) (by ring)
        (block2x2 (block2x2 A₁ 0 0 A₁) (block2x2 B₁ 0 0 B₁)
          (block2x2 0 C₁ C₁ 0) (block2x2 0 (pMatOne t ℤ) (pMatOne t ℤ) 0)) := by
  rw [aTwoMat, block4x4_eq_block2x2]

/-- `aTwoMat A₁ B₁ C₁` is a $\{0, 1\}$-matrix whenever `A₁`, `B₁`, and `C₁` are
$\{0, 1\}$-matrices. -/
theorem isZeroOneMatrix_aTwoMat {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hA₁ : AssociationScheme.IsZeroOneMatrix A₁)
    (hB₁ : AssociationScheme.IsZeroOneMatrix B₁)
    (hC₁ : AssociationScheme.IsZeroOneMatrix C₁) :
    AssociationScheme.IsZeroOneMatrix (aTwoMat A₁ B₁ C₁) := by
  rw [aTwoMat_eq_block2x2]
  refine isZeroOneMatrix_castSize _ _ (isZeroOneMatrix_block2x2 ?_ ?_ ?_ ?_)
  · exact isZeroOneMatrix_block2x2 hA₁ (fun _ _ ↦ Or.inl rfl) (fun _ _ ↦ Or.inl rfl) hA₁
  · exact isZeroOneMatrix_block2x2 hB₁ (fun _ _ ↦ Or.inl rfl) (fun _ _ ↦ Or.inl rfl) hB₁
  · exact isZeroOneMatrix_block2x2 (fun _ _ ↦ Or.inl rfl) hC₁ hC₁ (fun _ _ ↦ Or.inl rfl)
  · exact isZeroOneMatrix_block2x2 (fun _ _ ↦ Or.inl rfl) (isZeroOneMatrix_pMatOne t ℤ)
      (isZeroOneMatrix_pMatOne t ℤ) (fun _ _ ↦ Or.inl rfl)

/-- `aTwoMat A₁ B₁ C₁` has zero diagonal whenever `A₁` has zero diagonal. -/
theorem aTwoMat_diag_eq_zero {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (hA₁ : ∀ i : Fin v, A₁ i i = 0) :
    ∀ i : Fin (2 * v + 8 * t), aTwoMat A₁ B₁ C₁ i i = 0 := by
  intro i
  rw [aTwoMat_eq_block2x2, castSize_apply]
  exact block2x2_diag_zero _ _ (block2x2_diag_zero _ _ hA₁ hA₁)
    (block2x2_diag_zero _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)) _

/-- Quadratic DSRG identity $A_2^2 + (t - \lambda) A_2 = t J_{2v + 8t}$ for `aTwoMat`. -/
theorem aTwoMat_sq_add {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}
    (hA₁ : A₁ * A₁ + ((t : ℤ) - lam) • A₁ = (t : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    (heq : IsStep2Equations A₁ B₁ C₁ k lam) :
    aTwoMat A₁ B₁ C₁ * aTwoMat A₁ B₁ C₁ + ((t : ℤ) - lam) • aTwoMat A₁ B₁ C₁ =
      (t : ℤ) • AssociationScheme.allOnes (Fin (2 * v + 8 * t)) ℤ := by
  obtain ⟨hBC, hBP, hPC, hAB, hCA, hCB, _⟩ := heq
  rw [← Matrix.rectAllOnes_eq_allOnes] at hA₁
  have hPsq : pMatOne t ℤ * pMatOne t ℤ =
      (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t)) (Fin (4 * t)) ℤ := by
    rw [pMatOne_sq, Matrix.rectAllOnes_eq_allOnes]
  set s : ℤ := (t : ℤ) - lam
  set P₁ : Matrix (Fin (4 * t)) (Fin (4 * t)) ℤ := pMatOne t ℤ
  have hTL : block2x2 A₁ 0 0 A₁ * block2x2 A₁ 0 0 A₁ +
      block2x2 B₁ 0 0 B₁ * block2x2 0 C₁ C₁ 0 + s • block2x2 A₁ 0 0 A₁ =
      (t : ℤ) • Matrix.rectAllOnes (Fin (v + v)) (Fin (v + v)) ℤ := by
    rw [block2x2_mul, block2x2_mul, smul_block2x2, block2x2_add, block2x2_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, hA₁, hBC]
    rw [← smul_block2x2, block2x2_rectAllOnes]
  have hTR : block2x2 A₁ 0 0 A₁ * block2x2 B₁ 0 0 B₁ +
      block2x2 B₁ 0 0 B₁ * block2x2 0 P₁ P₁ 0 + s • block2x2 B₁ 0 0 B₁ =
      (t : ℤ) • Matrix.rectAllOnes (Fin (v + v)) (Fin (4 * t + 4 * t)) ℤ := by
    rw [block2x2_mul, block2x2_mul, smul_block2x2, block2x2_add, block2x2_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, hAB, hBP]
    rw [← smul_block2x2, block2x2_rectAllOnes]
  have hBL : block2x2 0 C₁ C₁ 0 * block2x2 A₁ 0 0 A₁ +
      block2x2 0 P₁ P₁ 0 * block2x2 0 C₁ C₁ 0 + s • block2x2 0 C₁ C₁ 0 =
      (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t + 4 * t)) (Fin (v + v)) ℤ := by
    rw [block2x2_mul, block2x2_mul, smul_block2x2, block2x2_add, block2x2_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, hCA, hPC]
    rw [← smul_block2x2, block2x2_rectAllOnes]
  have hBR : block2x2 0 C₁ C₁ 0 * block2x2 B₁ 0 0 B₁ +
      block2x2 0 P₁ P₁ 0 * block2x2 0 P₁ P₁ 0 + s • block2x2 0 P₁ P₁ 0 =
      (t : ℤ) • Matrix.rectAllOnes (Fin (4 * t + 4 * t)) (Fin (4 * t + 4 * t)) ℤ := by
    rw [block2x2_mul, block2x2_mul, smul_block2x2, block2x2_add, block2x2_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_zero, hCB, hPsq]
    rw [← smul_block2x2, block2x2_rectAllOnes]
  rw [aTwoMat_eq_block2x2, castSize_mul, ← castSize_smul, ← castSize_add]
  have houter :
      block2x2 (block2x2 A₁ 0 0 A₁) (block2x2 B₁ 0 0 B₁) (block2x2 0 C₁ C₁ 0)
          (block2x2 0 P₁ P₁ 0) *
        block2x2 (block2x2 A₁ 0 0 A₁) (block2x2 B₁ 0 0 B₁) (block2x2 0 C₁ C₁ 0)
          (block2x2 0 P₁ P₁ 0) +
        s • block2x2 (block2x2 A₁ 0 0 A₁) (block2x2 B₁ 0 0 B₁) (block2x2 0 C₁ C₁ 0)
          (block2x2 0 P₁ P₁ 0) =
      (t : ℤ) • Matrix.rectAllOnes (Fin ((v + v) + (4 * t + 4 * t)))
        (Fin ((v + v) + (4 * t + 4 * t))) ℤ := by
    rw [block2x2_mul, smul_block2x2, block2x2_add, hTL, hTR, hBL, hBR, ← smul_block2x2,
      block2x2_rectAllOnes]
  rw [houter, castSize_smul, castSize_rectAllOnes, Matrix.rectAllOnes_eq_allOnes]

/-- Right all-ones eigenvector equation $A_2 J_{2v + 8t} = (k + 2t) J_{2v + 8t}$. -/
theorem aTwoMat_mul_allOnes {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}
    (hA₁ : A₁ * AssociationScheme.allOnes (Fin v) ℤ =
      (k : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    (heq : IsStep2Equations A₁ B₁ C₁ k lam) :
    aTwoMat A₁ B₁ C₁ * AssociationScheme.allOnes (Fin (2 * v + 8 * t)) ℤ =
      ((k + 2 * t : ℕ) : ℤ) • AssociationScheme.allOnes (Fin (2 * v + 8 * t)) ℤ := by
  have hrowA : A₁.HasConstRowSum (k : ℤ) := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · rw [Matrix.hasConstRowSum_iff]
      intro i
      exact Fin.elim0 i
    · rw [← Matrix.rectAllOnes_eq_allOnes] at hA₁
      exact hasConstRowSum_of_mul_rectAllOnes hv hA₁
  have hrowB := hasConstRowSum_bMat_of_equations heq
  have hrowC := hasConstRowSum_cMat_of_equations heq
  have hrowP := hasConstRowSum_pMatOne t ℤ
  have h1 : (block2x2 A₁ 0 0 A₁).HasConstRowSum (k : ℤ) :=
    hasConstRowSum_block2x2 hrowA Matrix.hasConstRowSum_zero Matrix.hasConstRowSum_zero hrowA
      (add_zero _) (zero_add _)
  have h2 : (block2x2 B₁ 0 0 B₁).HasConstRowSum ((2 * t : ℕ) : ℤ) :=
    hasConstRowSum_block2x2 hrowB Matrix.hasConstRowSum_zero Matrix.hasConstRowSum_zero hrowB
      (add_zero _) (zero_add _)
  have h3 : (block2x2 0 C₁ C₁ 0).HasConstRowSum (k : ℤ) :=
    hasConstRowSum_block2x2 Matrix.hasConstRowSum_zero hrowC hrowC Matrix.hasConstRowSum_zero
      (zero_add _) (add_zero _)
  have h4 : (block2x2 0 (pMatOne t ℤ) (pMatOne t ℤ) 0).HasConstRowSum ((2 * t : ℕ) : ℤ) :=
    hasConstRowSum_block2x2 Matrix.hasConstRowSum_zero hrowP hrowP
      Matrix.hasConstRowSum_zero (zero_add _) (add_zero _)
  have hrow2 : (aTwoMat A₁ B₁ C₁).HasConstRowSum ((k + 2 * t : ℕ) : ℤ) := by
    rw [aTwoMat_eq_block2x2]
    exact hasConstRowSum_castSize _ _
      (hasConstRowSum_block2x2 h1 h2 h3 h4 (by push_cast; ring) (by push_cast; ring))
  rw [← Matrix.rectAllOnes_eq_allOnes]
  exact Matrix.mul_rectAllOnes (Matrix.hasConstRowSum_iff.mp hrow2)

/-- Left all-ones eigenvector equation $J_{2v + 8t} A_2 = (k + 2t) J_{2v + 8t}$. -/
theorem allOnes_mul_aTwoMat {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}
    (hA₁ : AssociationScheme.allOnes (Fin v) ℤ * A₁ =
      (k : ℤ) • AssociationScheme.allOnes (Fin v) ℤ)
    (heq : IsStep2Equations A₁ B₁ C₁ k lam) :
    AssociationScheme.allOnes (Fin (2 * v + 8 * t)) ℤ * aTwoMat A₁ B₁ C₁ =
      ((k + 2 * t : ℕ) : ℤ) • AssociationScheme.allOnes (Fin (2 * v + 8 * t)) ℤ := by
  have hcolA : A₁ᵀ.HasConstRowSum (k : ℤ) := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · rw [Matrix.hasConstRowSum_iff]
      intro j
      exact Fin.elim0 j
    · rw [← Matrix.rectAllOnes_eq_allOnes] at hA₁
      exact hasConstRowSum_transpose_of_rectAllOnes_mul hv hA₁
  have hcolB := hasConstRowSum_transpose_bMat_of_equations heq
  have hcolC := hasConstRowSum_transpose_cMat_of_equations heq
  have hcolP := hasConstRowSum_transpose_pMatOne t ℤ
  have hz0 : ∀ m n, (0 : Matrix (Fin m) (Fin n) ℤ)ᵀ.HasConstRowSum 0 := fun m n ↦ by
    rw [Matrix.transpose_zero]
    exact Matrix.hasConstRowSum_zero
  have h1 : (block2x2 A₁ 0 0 A₁)ᵀ.HasConstRowSum (k : ℤ) :=
    hasConstRowSum_transpose_block2x2 hcolA (hz0 v v) (hz0 v v) hcolA (add_zero _) (zero_add _)
  have h2 : (block2x2 B₁ 0 0 B₁)ᵀ.HasConstRowSum (k : ℤ) :=
    hasConstRowSum_transpose_block2x2 hcolB (hz0 v (4 * t)) (hz0 v (4 * t)) hcolB
      (add_zero _) (zero_add _)
  have h3 : (block2x2 0 C₁ C₁ 0)ᵀ.HasConstRowSum ((2 * t : ℕ) : ℤ) :=
    hasConstRowSum_transpose_block2x2 (hz0 (4 * t) v) hcolC hcolC (hz0 (4 * t) v)
      (zero_add _) (add_zero _)
  have h4 : (block2x2 0 (pMatOne t ℤ) (pMatOne t ℤ) 0)ᵀ.HasConstRowSum ((2 * t : ℕ) : ℤ) :=
    hasConstRowSum_transpose_block2x2 (hz0 (4 * t) (4 * t)) hcolP hcolP (hz0 (4 * t) (4 * t))
      (zero_add _) (add_zero _)
  have hcol2 : (aTwoMat A₁ B₁ C₁)ᵀ.HasConstRowSum ((k + 2 * t : ℕ) : ℤ) := by
    rw [aTwoMat_eq_block2x2, castSize_transpose]
    exact hasConstRowSum_castSize _ _
      (hasConstRowSum_transpose_block2x2 h1 h2 h3 h4 (by push_cast; ring) (by push_cast; ring))
  rw [← Matrix.rectAllOnes_eq_allOnes]
  refine Matrix.rectAllOnes_mul (fun j ↦ ?_)
  simpa using (Matrix.hasConstRowSum_iff.mp hcol2) j

/-- Matrix DSRG verification for `aTwoMat A₁ B₁ C₁`. -/
theorem aTwoMat_isDSRGMatrix {v t : ℕ} {A₁ : Matrix (Fin v) (Fin v) ℤ}
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ} {k lam : ℕ}
    (hA₁ : IsDSRGMatrix A₁ v k t lam t) (heq : IsStep2Equations A₁ B₁ C₁ k lam) :
    IsDSRGMatrix (aTwoMat A₁ B₁ C₁) (2 * v + 8 * t) (k + 2 * t) t lam t := by
  rw [isDSRGMatrix_mu_eq_t_iff] at hA₁ ⊢
  refine ⟨Fintype.card_fin _, aTwoMat_sq_add hA₁.2.1 heq,
    aTwoMat_mul_allOnes hA₁.2.2.1 heq, allOnes_mul_aTwoMat hA₁.2.2.2 heq⟩

/-- Step-two digraph $G_2$ on `2 * v + 8 * t` vertices built from `aTwoMat A₁ B₁ C₁`. -/
def aTwoDigraph {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) :
    Digraph (Fin (2 * v + 8 * t)) :=
  digraphOfAdjMatrix (aTwoMat A₁ B₁ C₁)

/-- Definitional unfolding of `aTwoDigraph`. -/
theorem aTwoDigraph_def {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ) :
    aTwoDigraph A₁ B₁ C₁ = digraphOfAdjMatrix (aTwoMat A₁ B₁ C₁) :=
  rfl

/-- Adjacency characterization for `aTwoDigraph`. -/
@[simp, grind =]
theorem aTwoDigraph_adj {v t : ℕ} (A₁ : Matrix (Fin v) (Fin v) ℤ)
    (B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ) (C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ)
    (x y : Fin (2 * v + 8 * t)) :
    (aTwoDigraph A₁ B₁ C₁).Adj x y ↔ aTwoMat A₁ B₁ C₁ x y = 1 :=
  .rfl

/-- Main step-two theorem: if `G₁` is a `(v, k, t, lam, t)`-DSRG and `(B₁, C₁)` satisfies
`IsStep2Compatible (G₁.adjMatrix ℤ) B₁ C₁ k lam`, then `aTwoDigraph (G₁.adjMatrix ℤ) B₁ C₁`
is a `(2 * v + 8 * t, k + 2 * t, t, lam, t)`-DSRG. -/
theorem aTwoDigraph_isDSRGWith {v k t lam : ℕ} {G₁ : Digraph (Fin v)}
    (hG₁ : G₁.IsDSRGWith v k t lam t)
    {B₁ : Matrix (Fin v) (Fin (4 * t)) ℤ} {C₁ : Matrix (Fin (4 * t)) (Fin v) ℤ}
    (hcompat : IsStep2Compatible (G₁.adjMatrix ℤ) B₁ C₁ k lam) :
    (aTwoDigraph (G₁.adjMatrix ℤ) B₁ C₁).IsDSRGWith (2 * v + 8 * t) (k + 2 * t) t lam t := by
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
    (isZeroOneMatrix_aTwoMat hzo_A₁ hcompat.isZeroOneMatrix_bMat hcompat.isZeroOneMatrix_cMat)
    (aTwoMat_diag_eq_zero B₁ C₁ hdiag_A₁)
    (aTwoMat_isDSRGMatrix hA₁_mat hcompat.toIsStep2Equations)

end StepTwo

end Papers.arxiv_2509_25425
