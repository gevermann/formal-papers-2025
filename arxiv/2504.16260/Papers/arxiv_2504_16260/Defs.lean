/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "On Euler's magic matrices
   of sizes $3$ and $8$", arXiv:2504.16260, https://arxiv.org/abs/2504.16260, DOI:
   https://doi.org/10.4064/aa250422-2-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Euler's Magic Matrices: Definitions and Basic Properties

This module formalizes the foundational definitions and elementary properties from Section 1 of
Peter Müller, *On Euler's magic matrices of sizes $3$ and $8$* (`arXiv:2504.16260v2`).

## Main declarations

- `IsEulerMagicMatrix`: an $n \times n$ matrix $M$ over a commutative ring $R$ satisfying
  $M M^T = \gamma I_n$ and $\sum_i m_{i,i}^2 = \sum_i m_{i,n+1-i}^2 = \gamma$ for some
  $\gamma \neq 0$ (`def:emm`).
- `IsProperMatrix`: a matrix whose entry squares are pairwise distinct.
- `IsProperEulerMagicMatrix`: an Euler's magic matrix that is also proper (`def:emm`).
- `IsMagicSquare` and `IsMagicSquareOfSquares`: classical magic squares and magic squares of
  squares over a linearly ordered commutative ring.
- `IsProperEulerMagicMatrix.entrySq_isMagicSquareOfSquares`: squaring the entries of a proper
  Euler's magic matrix yields a magic square of squares.
- `isEulerMagicMatrix_two_iff`: complete classification of $2 \times 2$ Euler's magic matrices
  over an integral domain, and non-existence of proper $2 \times 2$ Euler's magic matrices.
- `isProperEulerMagicMatrix_eulerFour`: Euler's classical $4 \times 4$ integer example.

## Source correspondence

- `def:emm` (`euler_magic_matrices_v2.tex`, lines 71–85): `IsEulerMagicMatrix`,
  `IsProperEulerMagicMatrix`.
- Section 1 remarks (`euler_magic_matrices_v2.tex`, lines 52–107): `IsMagicSquare`,
  `IsMagicSquareOfSquares`, `isEulerMagicMatrix_two_iff`, `not_isProperEulerMagicMatrix_two`,
  `isProperEulerMagicMatrix_eulerFour`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16260

open Matrix

/-- An $n \times n$ matrix $M$ over a commutative ring $R$ is an *Euler's magic matrix* if there
exists $\gamma \in R \setminus \{0\}$ such that $M M^T = \gamma I_n$ and the sums of squares along
both the main diagonal and the anti-diagonal equal $\gamma$. -/
def IsEulerMagicMatrix {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ γ : R, γ ≠ 0 ∧
    M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) R) ∧
    (∑ i : Fin n, M i i ^ 2) = γ ∧
    (∑ i : Fin n, M i (Fin.rev i) ^ 2) = γ

/-- A matrix $M$ is *proper* if the squares of all its entries are pairwise distinct. -/
def IsProperMatrix {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  Function.Injective fun p : Fin n × Fin n ↦ M p.1 p.2 ^ 2

/-- A *proper Euler's magic matrix* is an Euler's magic matrix whose entry squares are pairwise
distinct. -/
def IsProperEulerMagicMatrix {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  IsEulerMagicMatrix M ∧ IsProperMatrix M

theorem isEulerMagicMatrix_iff {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    IsEulerMagicMatrix M ↔
      ∃ γ : R, γ ≠ 0 ∧
        M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) R) ∧
        (∑ i : Fin n, M i i ^ 2) = γ ∧
        (∑ i : Fin n, M i (Fin.rev i) ^ 2) = γ :=
  Iff.rfl

theorem isProperMatrix_iff {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    IsProperMatrix M ↔ ∀ i₁ j₁ i₂ j₂, M i₁ j₁ ^ 2 = M i₂ j₂ ^ 2 → i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h i₁ j₁ i₂ j₂ hsq ↦ Prod.ext_iff.mp (@h (i₁, j₁) (i₂, j₂) hsq), fun h p₁ p₂ hsq ↦ ?_⟩
  exact Prod.ext (h p₁.1 p₁.2 p₂.1 p₂.2 hsq).1 (h p₁.1 p₁.2 p₂.1 p₂.2 hsq).2

theorem isProperEulerMagicMatrix_iff {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    IsProperEulerMagicMatrix M ↔ IsEulerMagicMatrix M ∧ IsProperMatrix M :=
  Iff.rfl

/-- A classical magic square over a linearly ordered commutative ring $R$ is an $n \times n$ matrix
with pairwise distinct nonnegative entries whose row sums, column sums, and both main diagonal
sums all coincide. -/
def IsMagicSquare {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  Function.Injective (Function.uncurry A) ∧
  (∀ i j, 0 ≤ A i j) ∧
  ∃ s : R,
    (∀ i : Fin n, (∑ j : Fin n, A i j) = s) ∧
    (∀ j : Fin n, (∑ i : Fin n, A i j) = s) ∧
    (∑ i : Fin n, A i i) = s ∧
    (∑ i : Fin n, A i (Fin.rev i)) = s

/-- A *magic square of squares* is a magic square every entry of which is a square. -/
def IsMagicSquareOfSquares {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  IsMagicSquare A ∧ ∀ i j, IsSquare (A i j)

section BasicInvariance

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Multiplying an Euler's magic matrix over an integral domain by a nonzero scalar preserves the
Euler's magic matrix property (scaling $\gamma$ by $c^2$). -/
theorem IsEulerMagicMatrix.smul [IsDomain R] {M : Matrix (Fin n) (Fin n) R}
    (hM : IsEulerMagicMatrix M) {c : R} (hc : c ≠ 0) :
    IsEulerMagicMatrix (c • M) := by
  rcases hM with ⟨γ, hγ, hmul, hdiag, hanti⟩
  refine ⟨c ^ 2 * γ, mul_ne_zero (pow_ne_zero 2 hc) hγ, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, hmul, smul_smul, ← sq, smul_smul]
  · simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hdiag]
  · simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hanti]

/-- Multiplying a proper matrix over an integral domain by a nonzero scalar preserves properness. -/
theorem IsProperMatrix.smul [IsDomain R] {M : Matrix (Fin n) (Fin n) R}
    (hM : IsProperMatrix M) {c : R} (hc : c ≠ 0) :
    IsProperMatrix (c • M) := by
  intro p₁ p₂ hsq
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow] at hsq
  exact hM (mul_left_cancel₀ (pow_ne_zero 2 hc) hsq)

/-- Multiplying a proper Euler's magic matrix over an integral domain by a nonzero scalar preserves
the proper Euler's magic matrix property. -/
theorem IsProperEulerMagicMatrix.smul [IsDomain R] {M : Matrix (Fin n) (Fin n) R}
    (hM : IsProperEulerMagicMatrix M) {c : R} (hc : c ≠ 0) :
    IsProperEulerMagicMatrix (c • M) :=
  ⟨hM.1.smul hc, hM.2.smul hc⟩

/-- Left-multiplying an Euler's magic matrix by a diagonal sign matrix $D$ ($d_i \in \{-1, 1\}$)
preserves the Euler's magic matrix property. -/
theorem IsEulerMagicMatrix.diagonal_sign_mul {M : Matrix (Fin n) (Fin n) R}
    (hM : IsEulerMagicMatrix M) {d : Fin n → R} (hd : ∀ i, d i = 1 ∨ d i = -1) :
    IsEulerMagicMatrix (diagonal d * M) := by
  have hdsq : ∀ i, d i ^ 2 = 1 := fun i ↦ by
    rcases hd i with h | h <;> simp [h]
  have hdd : diagonal d * diagonal d = 1 := by
    ext i j
    simp only [diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      simpa [sq] using hdsq i
    · rfl
  have hentry : ∀ i j, (diagonal d * M) i j ^ 2 = M i j ^ 2 := fun i j ↦ by
    simp only [Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_pow, hdsq, one_mul]
  rcases hM with ⟨γ, hγ, hmul, hdiag, hanti⟩
  refine ⟨γ, hγ, ?_, ?_, ?_⟩
  · calc
      (diagonal d * M) * (diagonal d * M)ᵀ
        = diagonal d * (M * Mᵀ) * diagonal d := by
            rw [Matrix.transpose_mul, diagonal_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = diagonal d * (γ • (1 : Matrix (Fin n) (Fin n) R)) * diagonal d := by rw [hmul]
      _ = γ • (diagonal d * diagonal d) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = γ • 1 := by rw [hdd]
  · simp only [hentry, hdiag]
  · simp only [hentry, hanti]

/-- Over an integral domain, $M M^T = \gamma I_n$ with $\gamma \neq 0$ implies
$M^T M = \gamma I_n$. -/
theorem transpose_mul_self_eq_smul_one [IsDomain R] {M : Matrix (Fin n) (Fin n) R} {γ : R}
    (hγ : γ ≠ 0) (hmul : M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) R)) :
    Mᵀ * M = γ • (1 : Matrix (Fin n) (Fin n) R) := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) :=
    IsFractionRing.injective R K
  let MK : Matrix (Fin n) (Fin n) K := M.map (algebraMap R K)
  let γK : K := algebraMap R K γ
  have hγK : γK ≠ 0 := fun h ↦ hγ (hinj (h.trans (map_zero (algebraMap R K)).symm))
  have hmulK : MK * MKᵀ = γK • (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    have hij := congr_arg (algebraMap R K) (congr_fun (congr_fun hmul i) j)
    simpa [MK, γK, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, map_sum, map_mul,
      apply_ite] using hij
  have hcomm : (γK⁻¹ • MK) * MKᵀ = 1 := by
    rw [Matrix.smul_mul, hmulK, smul_smul, inv_mul_cancel₀ hγK, one_smul]
  rw [mul_eq_one_comm, Matrix.mul_smul] at hcomm
  have hmulK' : MKᵀ * MK = γK • (1 : Matrix (Fin n) (Fin n) K) := by
    calc
      MKᵀ * MK = γK • (γK⁻¹ • (MKᵀ * MK)) := by
        rw [smul_smul, mul_inv_cancel₀ hγK, one_smul]
      _ = γK • (1 : Matrix (Fin n) (Fin n) K) := by rw [hcomm]
  ext i j
  apply hinj
  have hij := congr_fun (congr_fun hmulK' i) j
  simpa [MK, γK, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, map_sum, map_mul,
    apply_ite] using hij

/-- Squaring every entry of a proper Euler's magic matrix over a linearly ordered domain
produces a magic square of squares. -/
theorem IsProperEulerMagicMatrix.entrySq_isMagicSquareOfSquares
    [LinearOrder R] [IsStrictOrderedRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsProperEulerMagicMatrix M) :
    IsMagicSquareOfSquares (Matrix.of fun i j ↦ M i j ^ 2) := by
  rcases hM with ⟨⟨γ, hγ, hmul, hdiag, hanti⟩, hprop⟩
  have hmul' := transpose_mul_self_eq_smul_one hγ hmul
  refine ⟨⟨?_, fun i j ↦ sq_nonneg (M i j), γ, ?_, ?_, ?_, ?_⟩, fun i j ↦ ⟨M i j, sq (M i j)⟩⟩
  · intro p₁ p₂ h
    exact hprop h
  · intro i
    have hii := congr_fun (congr_fun hmul i) i
    simpa [Matrix.mul_apply, sq] using hii
  · intro j
    have hjj := congr_fun (congr_fun hmul' j) j
    simpa [Matrix.mul_apply, sq] using hjj
  · simpa using hdiag
  · simpa using hanti

end BasicInvariance

section SmallDimensions

/-- Every $1 \times 1$ nonzero matrix over a commutative ring without zero divisors is an
Euler's magic matrix. -/
theorem isEulerMagicMatrix_one_of_ne_zero {R : Type*} [CommRing R] [NoZeroDivisors R]
    (M : Matrix (Fin 1) (Fin 1) R) (h0 : M 0 0 ≠ 0) :
    IsEulerMagicMatrix M := by
  refine ⟨M 0 0 ^ 2, pow_ne_zero 2 h0, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, sq]
  · simp
  · simp [Fin.rev]

/-- Explicit $2 \times 2$ matrix constructor `[[x, y], [z, w]]`. -/
def mat2 {R : Type*} (x y z w : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => x
    | 0, 1 => y
    | 1, 0 => z
    | 1, 1 => w
    | _, _ => x

/-- Over an integral domain, the $2 \times 2$ Euler's magic matrices are precisely those of the
forms $\begin{pmatrix} a & a \\ a & -a \end{pmatrix}$,
$\begin{pmatrix} a & a \\ -a & a \end{pmatrix}$,
$\begin{pmatrix} a & -a \\ a & a \end{pmatrix}$, and
$\begin{pmatrix} -a & a \\ a & a \end{pmatrix}$ with $2a^2 \neq 0$. -/
theorem isEulerMagicMatrix_two_iff {R : Type*} [CommRing R] [IsDomain R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    IsEulerMagicMatrix M ↔
      ∃ a : R, (2 : R) * a ^ 2 ≠ 0 ∧
        (M = mat2 a a a (-a) ∨ M = mat2 a a (-a) a ∨
         M = mat2 a (-a) a a ∨ M = mat2 (-a) a a a) := by
  constructor
  · rintro ⟨γ, hγ, hmul, hdiag, hanti⟩
    have h00 := congr_fun (congr_fun hmul 0) 0
    have h11 := congr_fun (congr_fun hmul 1) 1
    have h01 := congr_fun (congr_fun hmul 0) 1
    have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
    have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, zero_ne_one, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
      hrev0, hrev1] at h00 h11 h01 hdiag hanti
    generalize hx : M 0 0 = x at h00 h01 hdiag
    generalize hy : M 0 1 = y at h00 h01 hanti
    generalize hz : M 1 0 = z at h11 h01 hanti
    generalize hw : M 1 1 = w at h11 h01 hdiag
    have hyw : (y - w) * (y + w) = 0 := by
      linear_combination h00 - hdiag
    have hxz : (x - z) * (x + z) = 0 := by
      linear_combination h00 - hanti
    have hext : ∀ p q r s : R, x = p → y = q → z = r → w = s → M = mat2 p q r s := by
      intro p q r s hp hq hr hs
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat2, hx, hy, hz, hw, hp, hq, hr, hs]
    rcases mul_eq_zero.mp hyw with hyw1 | hyw2
    · have hw' : w = y := (sub_eq_zero.mp hyw1).symm
      rw [hw'] at h01 hdiag h11 hext
      rcases mul_eq_zero.mp hxz with hxz1 | hxz2
      · have hz' : z = x := (sub_eq_zero.mp hxz1).symm
        rw [hz'] at h01
        exfalso
        apply hγ
        linear_combination h01 - h00
      · have hz' : z = -x := eq_neg_of_add_eq_zero_right hxz2
        rw [hz'] at h01 hext
        have hxy : (x - y) * (x + y) = 0 := by
          linear_combination -h01
        rcases mul_eq_zero.mp hxy with hxy1 | hxy2
        · have hy' : y = x := (sub_eq_zero.mp hxy1).symm
          rw [hy'] at h00 hext
          have h2x : (2 : R) * x ^ 2 ≠ 0 := by
            intro h0
            apply hγ
            linear_combination -h00 + h0
          exact ⟨x, h2x, Or.inr (Or.inl (hext x x (-x) x rfl rfl rfl rfl))⟩
        · have hy' : y = -x := eq_neg_of_add_eq_zero_right hxy2
          rw [hy'] at h00 hext
          have ha : (2 : R) * (-x) ^ 2 ≠ 0 := by
            intro h0
            apply hγ
            linear_combination -h00 + h0
          refine ⟨-x, ha, Or.inr (Or.inr (Or.inr ?_))⟩
          apply hext (-(-x)) (-x) (-x) (-x)
          · ring
          · rfl
          · rfl
          · rfl
    · have hw' : w = -y := eq_neg_of_add_eq_zero_right hyw2
      rw [hw'] at h01 hdiag h11 hext
      rcases mul_eq_zero.mp hxz with hxz1 | hxz2
      · have hz' : z = x := (sub_eq_zero.mp hxz1).symm
        rw [hz'] at h01 hext
        have hxy : (x - y) * (x + y) = 0 := by
          linear_combination h01
        rcases mul_eq_zero.mp hxy with hxy1 | hxy2
        · have hy' : y = x := (sub_eq_zero.mp hxy1).symm
          rw [hy'] at h00 hext
          have h2x : (2 : R) * x ^ 2 ≠ 0 := by
            intro h0
            apply hγ
            linear_combination -h00 + h0
          exact ⟨x, h2x, Or.inl (hext x x x (-x) rfl rfl rfl rfl)⟩
        · have hy' : y = -x := eq_neg_of_add_eq_zero_right hxy2
          rw [hy'] at h00 hext
          have h2x : (2 : R) * x ^ 2 ≠ 0 := by
            intro h0
            apply hγ
            linear_combination -h00 + h0
          refine ⟨x, h2x, Or.inr (Or.inr (Or.inl ?_))⟩
          apply hext x (-x) x x rfl rfl rfl
          ring
      · have hz' : z = -x := eq_neg_of_add_eq_zero_right hxz2
        rw [hz'] at h01
        exfalso
        apply hγ
        linear_combination -h01 - h00
  · rintro ⟨a, ha, hcase⟩
    refine ⟨(2 : R) * a ^ 2, ha, ?_, ?_, ?_⟩
    · rcases hcase with rfl | rfl | rfl | rfl <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [mat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;>
          ring
    · rcases hcase with rfl | rfl | rfl | rfl <;>
      · simp [mat2, Fin.sum_univ_two]; ring
    · rcases hcase with rfl | rfl | rfl | rfl <;>
      · simp [mat2, Fin.sum_univ_two, Fin.rev]; ring

/-- There is no proper Euler's magic matrix of size $2 \times 2$ over any commutative ring. -/
theorem not_isProperEulerMagicMatrix_two {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) : ¬ IsProperEulerMagicMatrix M := by
  rintro ⟨⟨γ, hγ, hmul, hdiag, _⟩, hprop⟩
  have h00 := congr_fun (congr_fun hmul 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00 hdiag
  have hsq : M 0 1 ^ 2 = M 1 1 ^ 2 := by
    linear_combination h00 - hdiag
  have heq := @hprop (0, 1) (1, 1) hsq
  exact absurd (congr_arg Prod.fst heq) (by decide)

/-- Euler's classical $4 \times 4$ integer proper Euler's magic matrix (with $\gamma = 8515$). -/
def eulerFourMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 68  | 0, 1 => -29 | 0, 2 => 41  | 0, 3 => -37
    | 1, 0 => -17 | 1, 1 => 31  | 1, 2 => 79  | 1, 3 => 32
    | 2, 0 => 59  | 2, 1 => 28  | 2, 2 => -23 | 2, 3 => 61
    | 3, 0 => -11 | 3, 1 => -77 | 3, 2 => 8   | 3, 3 => 49
    | _, _ => 0

/-- Euler's $4 \times 4$ integer matrix is a proper Euler's magic matrix. -/
theorem isProperEulerMagicMatrix_eulerFour : IsProperEulerMagicMatrix eulerFourMatrix := by
  refine ⟨⟨8515, by decide, ?_, by decide, by decide⟩, ?_⟩
  · ext i j
    revert i j
    decide
  · rw [isProperMatrix_iff]
    intro i₁ j₁
    fin_cases i₁ <;> fin_cases j₁ <;> decide

end SmallDimensions

end Papers.arxiv_2504_16260
