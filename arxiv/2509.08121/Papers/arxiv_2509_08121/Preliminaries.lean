module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Laddha, Madhusudhan Reddy Pittu, "An
   Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality", arXiv:2509.08121
   (v1), https://arxiv.org/abs/2509.08121. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.LinearAlgebra.PiTensorProduct.Submultiplicativity

import PaperLib.LinearAlgebra.Determinant.Condensation
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Preliminaries on Determinants, Gaussian Elimination, and Permanents of PSD Matrices

This module formalizes the determinantal and permanental preliminaries for
`arXiv:2509.08121v1`:
1. The 2-border determinant identity (`det_two_border_mul_det`), derived over arbitrary commutative
   rings from Sylvester's bordered-minor identity (`Matrix.det_borderedMinor`).
2. Lower-triangular Gaussian elimination (`gaussElimStep`, `gaussElimIter`, `gaussElim`), its
   determinantal ratio invariant (`gaussElimIter_eq_det_ratio`), stabilization
   (`gaussElimIter_eq_of_le`), lower-triangularity (`gaussElim_isLowerTriangular`), and diagonal
   product determinant formula (`det_eq_prod_diag_gaussElim`).
3. Schur's block-matrix determinant formula (`det_fromBlocks_schur`).
4. The Marcus–Newman tensor identity for permanents of Gram matrices `Vᵀ * V` in both
   `PiTensorProduct.piTensorBilin` (`permanent_transpose_mul_eq_piTensorBilin`) and `WithLp 2`
   norm-squared (`permanent_transpose_mul_eq_norm_sq`) forms, positive semidefinite square-root
   factorization (`posSemidef_exists_transpose_mul_self`), nonnegativity of PSD permanents
   (`permanent_nonneg_of_posSemidef`), and strict positivity of permanents of PSD matrices with
   strictly positive diagonal entries (`permanent_pos_of_posSemidef_diag_pos`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `det_two_border_mul_det`, `det_two_border_vec_mul_det`
* `gaussElimStep`, `gaussElimIter`, `gaussElim`
* `gaussElimIter_eq_det_ratio`, `gaussElimIter_eq_of_le`, `det_eq_prod_diag_gaussElim`,
  `gaussElim_isLowerTriangular`
* `det_fromBlocks_schur`
* `permanent_transpose_mul_eq_piTensorBilin`, `permanent_transpose_mul_eq_norm_sq`,
  `posSemidef_exists_transpose_mul_self`, `permanent_nonneg_of_posSemidef`,
  `permanent_pos_of_posSemidef_diag_pos`

## Source correspondence

* Appendix A, `\label{lem:schur-determinant}` -> `det_two_border_mul_det`,
  `det_two_border_vec_mul_det`
* Section 2.2, `\label{thm:Gaussian-determinant}` -> `gaussElimStep`, `gaussElimIter`,
  `gaussElimIter_eq_det_ratio`, `gaussElimIter_eq_of_le`
* Section 2.2, `\label{cor:Gauss_elim-invar}` -> `gaussElim`, `det_eq_prod_diag_gaussElim`,
  `gaussElim_isLowerTriangular`
* Section 2.3, `\label{thm:schur_formula}` -> `det_fromBlocks_schur`
* Section 2.4, `\label{lem:psd-perm}` -> `permanent_transpose_mul_eq_piTensorBilin`,
  `permanent_transpose_mul_eq_norm_sq`, `posSemidef_exists_transpose_mul_self`,
  `permanent_nonneg_of_posSemidef`, `permanent_pos_of_posSemidef_diag_pos`
-/

public section

open scoped Matrix

namespace Papers.arxiv_2509_08121

/-! ### 1. Two-border determinant identity -/

section TwoBorderDet

variable {R : Type*} [CommRing R]

/-- **Two-border determinant identity.** Over any commutative ring `R`, for any `d × d` matrix `B`,
`d × 2` right border `Y`, `2 × d` bottom border `X`, and `2 × 2` corner `W`,
`det([B, Y; X, W]) * det(B)` equals the `2 × 2` determinant of the four single-border
`(d + 1) × (d + 1)` minors. -/
theorem det_two_border_mul_det {d : ℕ}
    (B : Matrix (Fin d) (Fin d) R) (Y : Matrix (Fin d) (Fin 2) R)
    (X : Matrix (Fin 2) (Fin d) R) (W : Matrix (Fin 2) (Fin 2) R) :
    (Matrix.fromBlocks B Y X W).det * B.det =
      (Matrix.fromBlocks B (Matrix.of fun r (_ : Fin 1) ↦ Y r 0)
        (Matrix.of fun (_ : Fin 1) s ↦ X 0 s) (Matrix.of fun (_ _ : Fin 1) ↦ W 0 0)).det *
      (Matrix.fromBlocks B (Matrix.of fun r (_ : Fin 1) ↦ Y r 1)
        (Matrix.of fun (_ : Fin 1) s ↦ X 1 s) (Matrix.of fun (_ _ : Fin 1) ↦ W 1 1)).det -
      (Matrix.fromBlocks B (Matrix.of fun r (_ : Fin 1) ↦ Y r 1)
        (Matrix.of fun (_ : Fin 1) s ↦ X 0 s) (Matrix.of fun (_ _ : Fin 1) ↦ W 0 1)).det *
      (Matrix.fromBlocks B (Matrix.of fun r (_ : Fin 1) ↦ Y r 0)
        (Matrix.of fun (_ : Fin 1) s ↦ X 1 s) (Matrix.of fun (_ _ : Fin 1) ↦ W 1 0)).det := by
  have hbm := Matrix.det_borderedMinor B Y X W (by decide : 1 ≤ 2)
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, mul_comm] at hbm
  rw [← hbm, Matrix.det_fin_two]
  simp only [Matrix.borderedMinor_apply]

/-- Vector-argument form of the two-border determinant identity over a commutative ring `R`. -/
theorem det_two_border_vec_mul_det {d : ℕ} (B : Matrix (Fin d) (Fin d) R)
    (y₁ y₂ x₁ x₂ : Fin d → R) (w₁₁ w₁₂ w₂₁ w₂₂ : R) :
    (Matrix.fromBlocks B
      (Matrix.of fun r (j : Fin 2) ↦ if j = 0 then y₁ r else y₂ r)
      (Matrix.of fun (i : Fin 2) s ↦ if i = 0 then x₁ s else x₂ s)
      (Matrix.of fun (i j : Fin 2) ↦
        if i = 0 then (if j = 0 then w₁₁ else w₁₂) else (if j = 0 then w₂₁ else w₂₂))).det *
      B.det =
      (Matrix.fromBlocks B (Matrix.of fun r (_ : Fin 1) ↦ y₁ r)
        (Matrix.of fun (_ : Fin 1) s ↦ x₁ s) (Matrix.of fun (_ _ : Fin 1) ↦ w₁₁)).det *
      (Matrix.fromBlocks B (Matrix.of fun r (_ : Fin 1) ↦ y₂ r)
        (Matrix.of fun (_ : Fin 1) s ↦ x₂ s) (Matrix.of fun (_ _ : Fin 1) ↦ w₂₂)).det -
      (Matrix.fromBlocks B (Matrix.of fun r (_ : Fin 1) ↦ y₂ r)
        (Matrix.of fun (_ : Fin 1) s ↦ x₁ s) (Matrix.of fun (_ _ : Fin 1) ↦ w₁₂)).det *
      (Matrix.fromBlocks B (Matrix.of fun r (_ : Fin 1) ↦ y₁ r)
        (Matrix.of fun (_ : Fin 1) s ↦ x₂ s) (Matrix.of fun (_ _ : Fin 1) ↦ w₂₁)).det := by
  simpa using det_two_border_mul_det B
    (Matrix.of fun r (j : Fin 2) ↦ if j = 0 then y₁ r else y₂ r)
    (Matrix.of fun (i : Fin 2) s ↦ if i = 0 then x₁ s else x₂ s)
    (Matrix.of fun (i j : Fin 2) ↦
      if i = 0 then (if j = 0 then w₁₁ else w₁₂) else (if j = 0 then w₂₁ else w₂₂))

end TwoBorderDet

/-! ### 2. Lower-triangular Gaussian elimination -/

section GaussianElimination

variable {K : Type*} [Field K]

/-- One step `t` of lower-triangular Gaussian elimination on an `n × n` matrix `M` over a field
`K`: when `ht : t < n`, for every column `j` with `t < j.1`, entry `(i, j)` becomes
`M i j - (M i ⟨t, ht⟩ * M ⟨t, ht⟩ j) / M ⟨t, ht⟩ ⟨t, ht⟩`, while all other entries remain
unchanged; for `n ≤ t`, `M` is returned unchanged. -/
def gaussElimStep {n : ℕ} (t : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  if ht : t < n then
    Matrix.of fun i j ↦
      if t < j.1 then M i j - (M i ⟨t, ht⟩ * M ⟨t, ht⟩ j) / M ⟨t, ht⟩ ⟨t, ht⟩ else M i j
  else M

/-- Definitional equation for `gaussElimStep`. -/
theorem gaussElimStep_def {n : ℕ} (t : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    gaussElimStep t M =
      if ht : t < n then
        Matrix.of fun i j ↦
          if t < j.1 then M i j - (M i ⟨t, ht⟩ * M ⟨t, ht⟩ j) / M ⟨t, ht⟩ ⟨t, ht⟩ else M i j
      else M := by rfl

/-- Entrywise evaluation of `gaussElimStep` when `ht : t < n`. -/
@[simp]
theorem gaussElimStep_apply_of_lt {n : ℕ} {t : ℕ} (ht : t < n)
    (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    gaussElimStep t M i j =
      if t < j.1 then M i j - (M i ⟨t, ht⟩ * M ⟨t, ht⟩ j) / M ⟨t, ht⟩ ⟨t, ht⟩ else M i j := by
  simp [gaussElimStep, ht]

/-- `gaussElimStep` acts as the identity once `n ≤ t`. -/
@[simp]
theorem gaussElimStep_of_le {n : ℕ} {t : ℕ} (ht : n ≤ t) (M : Matrix (Fin n) (Fin n) K) :
    gaussElimStep t M = M := by
  simp [gaussElimStep, Nat.not_lt.mpr ht]

/-- `gaussElimStep` already acts as the identity when `n - 1 ≤ t`. -/
theorem gaussElimStep_of_sub_one_le {n : ℕ} {t : ℕ} (ht : n - 1 ≤ t)
    (M : Matrix (Fin n) (Fin n) K) :
    gaussElimStep t M = M := by
  by_cases htn : t < n
  · ext i j
    rw [gaussElimStep_apply_of_lt htn]
    have hj : ¬ (t < j.1) := by omega
    simp [hj]
  · exact gaussElimStep_of_le (Nat.not_lt.mp htn) M

/-- Matrix state after `t` steps of lower-triangular Gaussian elimination starting from `A`
(`gaussElimIter A 0 = A`). -/
def gaussElimIter {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ℕ → Matrix (Fin n) (Fin n) K
  | 0 => A
  | t + 1 => gaussElimStep t (gaussElimIter A t)

/-- Final lower-triangular matrix produced after running `n` steps of lower-triangular Gaussian
elimination on an `n × n` matrix `A`. -/
def gaussElim {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  gaussElimIter A n

/-- Definitional equation for `gaussElimIter` at step `0`. -/
@[simp]
theorem gaussElimIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    gaussElimIter A 0 = A := by rfl

/-- Definitional equation for `gaussElimIter` at step `t + 1`. -/
@[simp]
theorem gaussElimIter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (t : ℕ) :
    gaussElimIter A (t + 1) = gaussElimStep t (gaussElimIter A t) := by rfl

/-- Definitional equation for `gaussElim`. -/
theorem gaussElim_def {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    gaussElim A = gaussElimIter A n := by rfl

/-- Stabilization of lower-triangular Gaussian elimination: for all `t ≥ n`,
`gaussElimIter A t = gaussElim A`. -/
theorem gaussElimIter_eq_of_le {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {t : ℕ} (ht : n ≤ t) :
    gaussElimIter A t = gaussElim A := by
  rw [gaussElim_def]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, gaussElimIter_succ, gaussElimStep_of_le (by omega),
      ih (Nat.le_add_right n k)]

/-- For every `n : ℕ`, `gaussElim A` already equals `gaussElimIter A (n - 1)`. -/
theorem gaussElim_eq_gaussElimIter_sub_one {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    gaussElim A = gaussElimIter A (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [gaussElim_def, Nat.add_sub_cancel, gaussElimIter_succ,
      gaussElimStep_of_sub_one_le (by omega)]

private lemma snoc_castLE_self {n t : ℕ} (ht : t < n) :
    Fin.snoc (Fin.castLE ht.le) (⟨t, ht⟩ : Fin n) = Fin.castLE (Nat.succ_le_of_lt ht) := by
  ext k
  cases k using Fin.lastCases <;> simp

private lemma det_submatrix_castLE_congr {R : Type*} [CommRing R] {n r₁ r₂ : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (h : r₁ = r₂) (h₁ : r₁ ≤ n) (h₂ : r₂ ≤ n) :
    (A.submatrix (Fin.castLE h₁) (Fin.castLE h₁)).det =
      (A.submatrix (Fin.castLE h₂) (Fin.castLE h₂)).det := by
  subst h; rfl

private lemma det_submatrix_snoc_castLE_congr {R : Type*} [CommRing R] {n r₁ r₂ : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (h : r₁ = r₂) (h₁ : r₁ ≤ n) (h₂ : r₂ ≤ n) (a b : Fin n) :
    (A.submatrix (Fin.snoc (Fin.castLE h₁) a) (Fin.snoc (Fin.castLE h₁) b)).det =
      (A.submatrix (Fin.snoc (Fin.castLE h₂) a) (Fin.snoc (Fin.castLE h₂) b)).det := by
  subst h; rfl

private lemma det_fromBlocks_one_eq_submatrix_snoc {R : Type*} [CommRing R] {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hr : r ≤ n) (a b : Fin n) :
    (Matrix.fromBlocks (A.submatrix (Fin.castLE hr) (Fin.castLE hr))
      (Matrix.of fun k (_ : Fin 1) ↦ A (Fin.castLE hr k) b)
      (Matrix.of fun (_ : Fin 1) l ↦ A a (Fin.castLE hr l))
      (Matrix.of fun (_ _ : Fin 1) ↦ A a b)).det =
      (A.submatrix (Fin.snoc (Fin.castLE hr) a) (Fin.snoc (Fin.castLE hr) b)).det := by
  have h :
      Matrix.fromBlocks (A.submatrix (Fin.castLE hr) (Fin.castLE hr))
        (Matrix.of fun k (_ : Fin 1) ↦ A (Fin.castLE hr k) b)
        (Matrix.of fun (_ : Fin 1) l ↦ A a (Fin.castLE hr l))
        (Matrix.of fun (_ _ : Fin 1) ↦ A a b) =
        (A.submatrix (Fin.snoc (Fin.castLE hr) a)
          (Fin.snoc (Fin.castLE hr) b)).submatrix
          (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1))
          (finSumFinEquiv : Fin r ⊕ Fin 1 ≃ Fin (r + 1)) := by
    ext (k | k) (l | l)
    · simp [Fin.snoc]
    · rw [Subsingleton.elim l 0]
      simp [Fin.snoc]
    · rw [Subsingleton.elim k 0]
      simp [Fin.snoc]
    · rw [Subsingleton.elim k 0, Subsingleton.elim l 0]
      simp [Fin.snoc]
  rw [h, Matrix.det_submatrix_equiv_self]

private lemma det_fromBlocks_two_eq_submatrix_snoc {R : Type*} [CommRing R] {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hr : r ≤ n) (a₀ a₁ b₀ b₁ : Fin n) :
    (Matrix.fromBlocks (A.submatrix (Fin.castLE hr) (Fin.castLE hr))
      (Matrix.of fun k (j : Fin 2) ↦
        if j = 0 then A (Fin.castLE hr k) b₀ else A (Fin.castLE hr k) b₁)
      (Matrix.of fun (i : Fin 2) l ↦
        if i = 0 then A a₀ (Fin.castLE hr l) else A a₁ (Fin.castLE hr l))
      (Matrix.of fun (i j : Fin 2) ↦
        if i = 0 then (if j = 0 then A a₀ b₀ else A a₀ b₁)
        else (if j = 0 then A a₁ b₀ else A a₁ b₁))).det =
      (A.submatrix (Fin.snoc (Fin.snoc (Fin.castLE hr) a₀) a₁)
        (Fin.snoc (Fin.snoc (Fin.castLE hr) b₀) b₁)).det := by
  have h :
      Matrix.fromBlocks (A.submatrix (Fin.castLE hr) (Fin.castLE hr))
        (Matrix.of fun k (j : Fin 2) ↦
          if j = 0 then A (Fin.castLE hr k) b₀ else A (Fin.castLE hr k) b₁)
        (Matrix.of fun (i : Fin 2) l ↦
          if i = 0 then A a₀ (Fin.castLE hr l) else A a₁ (Fin.castLE hr l))
        (Matrix.of fun (i j : Fin 2) ↦
          if i = 0 then (if j = 0 then A a₀ b₀ else A a₀ b₁)
          else (if j = 0 then A a₁ b₀ else A a₁ b₁)) =
        (A.submatrix (Fin.snoc (Fin.snoc (Fin.castLE hr) a₀) a₁)
          (Fin.snoc (Fin.snoc (Fin.castLE hr) b₀) b₁)).submatrix
          (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2))
          (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) := by
    ext (k | i) (l | j)
    · have hk : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inl k) =
          k.castSucc.castSucc := by ext; simp
      have hl : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inl l) =
          l.castSucc.castSucc := by ext; simp
      simp [hk, hl]
    · have hk : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inl k) =
          k.castSucc.castSucc := by ext; simp
      fin_cases j
      · have hj : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inr 0) =
            (Fin.last r).castSucc := by ext; simp
        simp [hk, hj]
      · have hj : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inr 1) =
            Fin.last (r + 1) := by ext; simp
        simp [hk, hj]
    · have hl : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inl l) =
          l.castSucc.castSucc := by ext; simp
      fin_cases i
      · have hi : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inr 0) =
            (Fin.last r).castSucc := by ext; simp
        simp [hi, hl]
      · have hi : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inr 1) =
            Fin.last (r + 1) := by ext; simp
        simp [hi, hl]
    · fin_cases i <;> fin_cases j
      · have hi : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inr 0) =
            (Fin.last r).castSucc := by ext; simp
        simp [hi]
      · have hi : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inr 0) =
            (Fin.last r).castSucc := by ext; simp
        have hj : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inr 1) =
            Fin.last (r + 1) := by ext; simp
        simp [hi, hj]
      · have hi : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inr 1) =
            Fin.last (r + 1) := by ext; simp
        have hj : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inr 0) =
            (Fin.last r).castSucc := by ext; simp
        simp [hi, hj]
      · have hi : (finSumFinEquiv : Fin r ⊕ Fin 2 ≃ Fin (r + 2)) (Sum.inr 1) =
            Fin.last (r + 1) := by ext; simp
        simp [hi]
  rw [h, Matrix.det_submatrix_equiv_self]

/-- **Gaussian elimination determinantal invariant.** If every proper leading principal minor
(`k < n`) of `A` is nonzero, then at any step `t : ℕ`, entry `(i, j)` of `gaussElimIter A t` equals
`det(A[[0..r) ∪ {i}, [0..r) ∪ {j}]) / det(A[[0..r), [0..r)])` where `r = min j.1 t`. -/
theorem gaussElimIter_eq_det_ratio {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ (k : ℕ) (hk : k < n), (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0)
    (t : ℕ) (i j : Fin n) :
    gaussElimIter A t i j =
      (A.submatrix
        (Fin.snoc (Fin.castLE ((Nat.min_le_left j.1 t).trans j.isLt.le)) i)
        (Fin.snoc (Fin.castLE ((Nat.min_le_left j.1 t).trans j.isLt.le)) j)).det /
      (A.submatrix
        (Fin.castLE ((Nat.min_le_left j.1 t).trans j.isLt.le))
        (Fin.castLE ((Nat.min_le_left j.1 t).trans j.isLt.le))).det := by
  induction t generalizing i j with
  | zero =>
    have hden : (A.submatrix
        (Fin.castLE ((Nat.min_le_left j.1 0).trans j.isLt.le))
        (Fin.castLE ((Nat.min_le_left j.1 0).trans j.isLt.le))).det = 1 := by
      rw [det_submatrix_castLE_congr A (Nat.min_zero j.1) _ (Nat.zero_le n)]
      exact Matrix.det_isEmpty
    have hnum : (A.submatrix
        (Fin.snoc (Fin.castLE ((Nat.min_le_left j.1 0).trans j.isLt.le)) i)
        (Fin.snoc (Fin.castLE ((Nat.min_le_left j.1 0).trans j.isLt.le)) j)).det =
        A i j := by
      rw [det_submatrix_snoc_castLE_congr A (Nat.min_zero j.1) _ (Nat.zero_le n) i j,
        Matrix.det_fin_one, Matrix.submatrix_apply]
      rfl
    rw [gaussElimIter_zero, hnum, hden, div_one]
  | succ t ih =>
    rw [gaussElimIter_succ]
    by_cases htj : t < j.1
    · have ht' : t < n := htj.trans j.isLt
      have ht : t + 1 < n := Nat.succ_lt_succ htj |>.trans_le j.isLt
      rw [gaussElimStep_apply_of_lt ht']
      split_ifs
      have hmin1 : min j.1 (t + 1) = t + 1 := Nat.min_eq_right htj
      have hmint : min j.1 t = t := Nat.min_eq_right htj.le
      let p : Fin n := ⟨t, ht'⟩
      have hminp : min p.1 t = t := Nat.min_self t
      have hij := ih i j
      have hip := ih i p
      have hpj := ih p j
      have hpp := ih p p
      rw [det_submatrix_snoc_castLE_congr A hmint _ ht'.le i j,
        det_submatrix_castLE_congr A hmint _ ht'.le] at hij
      rw [det_submatrix_snoc_castLE_congr A hminp _ ht'.le i p,
        det_submatrix_castLE_congr A hminp _ ht'.le] at hip
      rw [det_submatrix_snoc_castLE_congr A hmint _ ht'.le p j,
        det_submatrix_castLE_congr A hmint _ ht'.le] at hpj
      rw [det_submatrix_snoc_castLE_congr A hminp _ ht'.le p p,
        det_submatrix_castLE_congr A hminp _ ht'.le] at hpp
      have hsnoc_p : (Fin.snoc (Fin.castLE ht'.le) p : Fin (t + 1) → Fin n) =
          Fin.castLE ht.le := by
        funext k
        by_cases hk : k.1 < t
        · have hk' : k = Fin.castSucc ⟨k.1, hk⟩ := Fin.ext rfl
          rw [hk', Fin.snoc_castSucc]
          rfl
        · have hk_eq : k = Fin.last t := Fin.ext (by simp [Fin.last]; omega)
          rw [hk_eq, Fin.snoc_last]
          rfl
      set d₀ : K := (A.submatrix (Fin.castLE ht'.le) (Fin.castLE ht'.le)).det
      set d₁ : K := (A.submatrix (Fin.castLE ht.le) (Fin.castLE ht.le)).det
      have hd₀ : d₀ ≠ 0 := hA t ht'
      have hd₁ : d₁ ≠ 0 := hA (t + 1) ht
      have hborder := det_two_border_vec_mul_det
        (A.submatrix (Fin.castLE ht'.le) (Fin.castLE ht'.le))
        (fun k ↦ A (Fin.castLE ht'.le k) p)
        (fun k ↦ A (Fin.castLE ht'.le k) j)
        (fun l ↦ A p (Fin.castLE ht'.le l))
        (fun l ↦ A i (Fin.castLE ht'.le l))
        (A p p) (A p j) (A i p) (A i j)
      rw [det_fromBlocks_two_eq_submatrix_snoc A ht'.le p i p j,
        det_fromBlocks_one_eq_submatrix_snoc A ht'.le p p,
        det_fromBlocks_one_eq_submatrix_snoc A ht'.le i j,
        det_fromBlocks_one_eq_submatrix_snoc A ht'.le p j,
        det_fromBlocks_one_eq_submatrix_snoc A ht'.le i p] at hborder
      have hsub_pp :
          A.submatrix (Fin.snoc (Fin.castLE ht'.le) p) (Fin.snoc (Fin.castLE ht'.le) p) =
            A.submatrix (Fin.castLE ht.le) (Fin.castLE ht.le) := by
        rw [hsnoc_p]
      have hsub_pj :
          A.submatrix (Fin.snoc (Fin.castLE ht'.le) p) (Fin.snoc (Fin.castLE ht'.le) j) =
            A.submatrix (Fin.castLE ht.le) (Fin.snoc (Fin.castLE ht'.le) j) := by
        rw [hsnoc_p]
      have hsub_ip :
          A.submatrix (Fin.snoc (Fin.castLE ht'.le) i) (Fin.snoc (Fin.castLE ht'.le) p) =
            A.submatrix (Fin.snoc (Fin.castLE ht'.le) i) (Fin.castLE ht.le) := by
        rw [hsnoc_p]
      have hip' : gaussElimIter A t i p =
          (A.submatrix (Fin.snoc (Fin.castLE ht'.le) i) (Fin.castLE ht.le)).det / d₀ := by
        simpa [hsub_ip] using hip
      have hpj' : gaussElimIter A t p j =
          (A.submatrix (Fin.castLE ht.le) (Fin.snoc (Fin.castLE ht'.le) j)).det / d₀ := by
        simpa [hsub_pj] using hpj
      have hpp' : gaussElimIter A t p p = d₁ / d₀ := by
        simpa [hsub_pp] using hpp
      rw [hsub_pp, hsub_pj, hsub_ip] at hborder
      have hmin1_le : min j.1 (t + 1) ≤ n := (Nat.min_le_left j.1 (t + 1)).trans j.isLt.le
      rw [det_submatrix_snoc_castLE_congr A hmin1 hmin1_le ht.le i j,
        det_submatrix_castLE_congr A hmin1 hmin1_le ht.le, hij]
      rw [hip', hpj', hpp']
      set a := (A.submatrix (Fin.snoc (Fin.castLE ht'.le) i)
        (Fin.snoc (Fin.castLE ht'.le) j)).det
      set b := (A.submatrix (Fin.snoc (Fin.castLE ht'.le) i) (Fin.castLE ht.le)).det
      set c := (A.submatrix (Fin.castLE ht.le) (Fin.snoc (Fin.castLE ht'.le) j)).det
      set e := (A.submatrix (Fin.snoc (Fin.snoc (Fin.castLE ht'.le) p) i)
        (Fin.snoc (Fin.snoc (Fin.castLE ht'.le) p) j)).det
      have he_rhs : (A.submatrix (Fin.snoc (Fin.castLE ht.le) i)
          (Fin.snoc (Fin.castLE ht.le) j)).det = e := by
        simp [e, hsnoc_p]
      have hd1_rhs : (A.submatrix (Fin.castLE ht.le) (Fin.castLE ht.le)).det = d₁ := rfl
      rw [he_rhs, hd1_rhs]
      have hborder' : e * d₀ = d₁ * a - c * b := hborder
      change a / d₀ - (b / d₀ * (c / d₀)) / (d₁ / d₀) = e / d₁
      field_simp [hd₀, hd₁]
      linear_combination -hborder'
    · have hstep_eq : gaussElimStep t (gaussElimIter A t) i j = gaussElimIter A t i j := by
        by_cases ht' : t < n
        · simp [gaussElimStep_apply_of_lt ht', htj]
        · rw [gaussElimStep_of_le (Nat.not_lt.mp ht')]
      rw [hstep_eq]
      have hjle : j.1 ≤ t := Nat.not_lt.mp htj
      have hmin1 : min j.1 (t + 1) = j.1 := Nat.min_eq_left (Nat.le_succ_of_le hjle)
      have hmint : min j.1 t = j.1 := Nat.min_eq_left hjle
      have hij := ih i j
      have hmin1_le : min j.1 (t + 1) ≤ n := (Nat.min_le_left j.1 (t + 1)).trans j.isLt.le
      have hmint_le : min j.1 t ≤ n := (Nat.min_le_left j.1 t).trans j.isLt.le
      rw [hij,
        det_submatrix_snoc_castLE_congr A (hmint.trans hmin1.symm) hmint_le hmin1_le i j,
        det_submatrix_castLE_congr A (hmint.trans hmin1.symm) hmint_le hmin1_le]

private lemma prod_range_div_field (f : ℕ → K) (n : ℕ)
    (hf0 : f 0 ≠ 0) (hf : ∀ k < n, f k ≠ 0) :
    (∏ k ∈ Finset.range n, f (k + 1) / f k) = f n / f 0 := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact (div_self hf0).symm
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))]
    have hn0 : f n ≠ 0 := hf n (Nat.lt_succ_self n)
    field_simp

/-- **Determinant product formula for lower-triangular Gaussian elimination.** If every proper
leading principal minor (`k < n`) of `A` is nonzero, then `A.det` equals the product of the diagonal
entries of `gaussElim A` (including when `A` itself is singular). -/
theorem det_eq_prod_diag_gaussElim {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ (k : ℕ) (hk : k < n), (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0) :
    A.det = ∏ i : Fin n, gaussElim A i i := by
  rcases n with _ | m
  · simp [Matrix.det_isEmpty]
  · let f : ℕ → K := fun k ↦
      if hk : k ≤ m + 1 then (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det else 1
    have hf0 : f 0 = 1 := by
      simp only [f]
      split_ifs with h
      · exact Matrix.det_isEmpty
      · exact absurd (Nat.zero_le (m + 1)) h
    have hf_ne : ∀ k < m + 1, f k ≠ 0 := by
      intro k hk
      simp only [f]
      split_ifs with h
      · exact hA k hk
      · exact one_ne_zero
    have hdiag : ∀ i : Fin (m + 1), gaussElim A i i = f (i.1 + 1) / f i.1 := by
      intro i
      rw [gaussElim_def, gaussElimIter_eq_det_ratio A hA (m + 1) i i]
      have hmin : min i.1 (m + 1) = i.1 := Nat.min_eq_left i.isLt.le
      have hle0 : i.1 ≤ m + 1 := i.isLt.le
      have hle1 : i.1 + 1 ≤ m + 1 := i.isLt
      have hsnoc : Fin.snoc (Fin.castLE hle0) i = Fin.castLE hle1 := by
        ext k
        cases k using Fin.lastCases <;> simp
      rw [det_submatrix_snoc_castLE_congr A hmin _ hle0 i i,
        det_submatrix_castLE_congr A hmin _ hle0, hsnoc]
      simp only [f]
      split_ifs
      rfl
    simp_rw [hdiag]
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ f (k + 1) / f k),
      prod_range_div_field f (m + 1) (hf0.symm ▸ one_ne_zero) hf_ne]
    have hfn : f (m + 1) = A.det := by
      simp only [f]
      split_ifs with h
      · have hsub : A.submatrix (Fin.castLE h) (Fin.castLE h) = A := by
          ext k l; rfl
        rw [hsub]
      · exact absurd (le_refl (m + 1)) h
    rw [hf0, hfn, div_one]

/-- If every proper leading principal minor (`k < n`) of `A` is nonzero, the matrix `gaussElim A`
returned by lower-triangular Gaussian elimination is lower triangular
(`(gaussElim A).IsLowerTriangular`). -/
theorem gaussElim_isLowerTriangular {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ (k : ℕ) (hk : k < n), (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0) :
    (gaussElim A).IsLowerTriangular := by
  intro i j hij
  rcases n with _ | m
  · exact Fin.elim0 i
  · rw [gaussElim_def, gaussElimIter_eq_det_ratio A hA (m + 1) i j]
    have hmin : min j.1 (m + 1) = j.1 := Nat.min_eq_left j.isLt.le
    have hr : min j.1 (m + 1) ≤ m + 1 := (Nat.min_le_left j.1 (m + 1)).trans j.isLt.le
    have hrow :
        (A.submatrix (Fin.snoc (Fin.castLE hr) i) (Fin.snoc (Fin.castLE hr) j)).det = 0 := by
      have hij' : i.1 < min j.1 (m + 1) := by simpa [hmin] using hij
      let i₀ : Fin (min j.1 (m + 1) + 1) := ⟨i.1, Nat.lt_succ_of_lt hij'⟩
      have hne : i₀ ≠ Fin.last (min j.1 (m + 1)) := by
        intro heq
        have hval := congrArg Fin.val heq
        simp [i₀] at hval
        omega
      refine Matrix.det_zero_of_row_eq hne (funext fun col ↦ ?_)
      simp only [Matrix.submatrix_apply]
      congr 1
      have hi₀ : i₀ = (⟨i.1, hij'⟩ : Fin (min j.1 (m + 1))).castSucc := rfl
      rw [hi₀, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    rw [hrow, zero_div]

end GaussianElimination

/-! ### 3. Schur's determinant formula -/

section SchurFormula

/-- **Schur's determinant formula.** Over a field `K`, for any block matrix
`Matrix.fromBlocks B Y Xᵀ W` where `B` is square with `B.det ≠ 0`,
`(Matrix.fromBlocks B Y Xᵀ W).det = B.det * (W - Xᵀ * B⁻¹ * Y).det`. -/
theorem det_fromBlocks_schur {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B : Matrix m m K) (Y : Matrix m n K) (X : Matrix m n K) (W : Matrix n n K)
    (hB : B.det ≠ 0) :
    (Matrix.fromBlocks B Y Xᵀ W).det = B.det * (W - Xᵀ * B⁻¹ * Y).det := by
  have hinv : Invertible B := Matrix.invertibleOfIsUnitDet B hB.isUnit
  rw [Matrix.det_fromBlocks₁₁ B Y Xᵀ W, Matrix.invOf_eq_nonsing_inv]

end SchurFormula

/-! ### 4. Marcus–Newman tensor formula and permanents of PSD matrices -/

section MarcusNewmanPSD

open scoped BigOperators TensorProduct RealInnerProductSpace

private lemma innerₗ_euclideanSpace_apply {d : ℕ} (u w : EuclideanSpace ℝ (Fin d)) :
    (innerₗ (EuclideanSpace ℝ (Fin d))) u w = ∑ r : Fin d, u r * w r := by
  change ⟪u, w⟫ = ∑ r : Fin d, u r * w r
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [mul_comm]

/-- **Marcus–Newman tensor identity (bilinear form version).** For `V : Matrix (Fin d) (Fin n) ℝ`,
the permanent of `Vᵀ * V` equals `(n!)⁻¹` times the tensor inner product of
`∑ σ : Equiv.Perm (Fin n), ⨂ₜ[ℝ] i, v (σ i)` with itself, where `v j` is the `j`-th column of
`V` in `EuclideanSpace ℝ (Fin d)`. -/
theorem permanent_transpose_mul_eq_piTensorBilin {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    (Vᵀ * V).permanent = (Nat.factorial n : ℝ)⁻¹ *
      PiTensorProduct.piTensorBilin
        (fun _ : Fin n ↦ innerₗ (EuclideanSpace ℝ (Fin d)))
        (∑ σ : Equiv.Perm (Fin n),
          ⨂ₜ[ℝ] i, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun r ↦ V r (σ i)))
        (∑ σ : Equiv.Perm (Fin n),
          ⨂ₜ[ℝ] i, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun r ↦ V r (σ i))) := by
  let L : ∀ _ : Fin n, LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun _ ↦ innerₗ (EuclideanSpace ℝ (Fin d))
  let v : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm (fun r ↦ V r j)
  have hdot : ∀ a b : Fin n,
      (innerₗ (EuclideanSpace ℝ (Fin d))) (v a) (v b) = (Vᵀ * V) a b := fun a b ↦ by
    rw [innerₗ_euclideanSpace_apply]
    simp [v, Matrix.mul_apply, Matrix.transpose_apply]
  have hbilin :
      PiTensorProduct.piTensorBilin L
        (∑ σ : Equiv.Perm (Fin n), ⨂ₜ[ℝ] i, v (σ i))
        (∑ σ : Equiv.Perm (Fin n), ⨂ₜ[ℝ] i, v (σ i)) =
      (Nat.factorial n : ℝ) * (Vᵀ * V).permanent := by
    simp_rw [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
      PiTensorProduct.piTensorBilin_tprod_tprod, L, hdot]
    have hperm : ∀ σ : Equiv.Perm (Fin n),
        (∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n, (Vᵀ * V) (σ i) (τ i)) =
        (Vᵀ * V).permanent := by
      intro σ
      rw [Matrix.permanent]
      refine Finset.sum_equiv (Equiv.mulRight σ⁻¹) (by simp) fun τ _ ↦ ?_
      simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply]
      have hsym : ∀ a b : Fin n, (Vᵀ * V) a b = (Vᵀ * V) b a := fun a b ↦ by
        simp [Matrix.mul_apply, mul_comm]
      refine Fintype.prod_equiv σ _ (fun j ↦ (Vᵀ * V) (τ (σ⁻¹ j)) j) fun i ↦ ?_
      rw [show τ (σ⁻¹ (σ i)) = τ i from congrArg τ (σ.symm_apply_apply i)]
      exact hsym (σ i) (τ i)
    simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hbilin, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    one_mul]

/-- **Marcus–Newman tensor identity (`L²` norm-squared version).** For
`V : Matrix (Fin d) (Fin n) ℝ`, `(Vᵀ * V).permanent` equals `(n!)⁻¹` times the squared Euclidean
`L²` norm in `WithLp 2 ((Fin n → Fin d) → ℝ)` of the symmetrized tensor generated by the columns
of `V`. -/
theorem permanent_transpose_mul_eq_norm_sq {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    (Vᵀ * V).permanent = (Nat.factorial n : ℝ)⁻¹ *
      ‖∑ σ : Equiv.Perm (Fin n),
        (WithLp.equiv 2 ((Fin n → Fin d) → ℝ)).symm
          (fun f : Fin n → Fin d ↦ ∏ i, V (f i) (σ i))‖ ^ 2 := by
  have hnorm :
      ‖∑ σ : Equiv.Perm (Fin n),
        (WithLp.equiv 2 ((Fin n → Fin d) → ℝ)).symm
          (fun f : Fin n → Fin d ↦ ∏ i, V (f i) (σ i))‖ ^ 2 =
      PiTensorProduct.piTensorBilin
        (fun _ : Fin n ↦ innerₗ (EuclideanSpace ℝ (Fin d)))
        (∑ σ : Equiv.Perm (Fin n),
          ⨂ₜ[ℝ] i, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun r ↦ V r (σ i)))
        (∑ σ : Equiv.Perm (Fin n),
          ⨂ₜ[ℝ] i, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun r ↦ V r (σ i))) := by
    let w : WithLp 2 ((Fin n → Fin d) → ℝ) :=
      ∑ σ : Equiv.Perm (Fin n),
        (WithLp.equiv 2 ((Fin n → Fin d) → ℝ)).symm
          (fun f : Fin n → Fin d ↦ ∏ i, V (f i) (σ i))
    have hw_sq : ‖w‖ ^ 2 = ∑ f : Fin n → Fin d, (w f) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp
    have hw_apply : ∀ f : Fin n → Fin d,
        w f = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, V (f i) (σ i) := by
      intro f
      change (WithLp.ofLp w) f = _
      simp only [w, WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    rw [hw_sq]
    simp_rw [hw_apply, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ σ : Equiv.Perm (Fin n), ∑ f : Fin n → Fin d, ∑ τ : Equiv.Perm (Fin n),
          (∏ i : Fin n, V (f i) (σ i)) * (∏ i : Fin n, V (f i) (τ i))) =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ∑ f : Fin n → Fin d,
          (∏ i : Fin n, V (f i) (σ i)) * (∏ i : Fin n, V (f i) (τ i)) :=
      Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
    rw [hswap]
    simp_rw [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
      PiTensorProduct.piTensorBilin_tprod_tprod, innerₗ_euclideanSpace_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    have hprod :
        (∑ f : Fin n → Fin d,
          (∏ i : Fin n, V (f i) (σ i)) * (∏ i : Fin n, V (f i) (τ i))) =
        ∏ i : Fin n, ∑ r : Fin d, V r (σ i) * V r (τ i) := by
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun i r ↦ V r (σ i) * V r (τ i))).symm
    simpa using hprod
  rw [hnorm, permanent_transpose_mul_eq_piTensorBilin]

/-- Equivalence between the `WithLp 2` norm-squared formula and the `PiTensorProduct.piFunEquiv`
coordinate representation of the symmetrized tensor. -/
theorem permanent_transpose_mul_eq_norm_sq_piFunEquiv {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ) :
    (Vᵀ * V).permanent = (Nat.factorial n : ℝ)⁻¹ *
      ‖(WithLp.equiv 2 ((Fin n → Fin d) → ℝ)).symm
        (PiTensorProduct.piFunEquiv (R := ℝ) (fun _ : Fin n ↦ Fin d)
          (∑ σ : Equiv.Perm (Fin n), ⨂ₜ[ℝ] i, fun r ↦ V r (σ i)))‖ ^ 2 := by
  have heq :
      (WithLp.equiv 2 ((Fin n → Fin d) → ℝ)).symm
        (PiTensorProduct.piFunEquiv (R := ℝ) (fun _ : Fin n ↦ Fin d)
          (∑ σ : Equiv.Perm (Fin n), ⨂ₜ[ℝ] i, fun r ↦ V r (σ i))) =
      ∑ σ : Equiv.Perm (Fin n),
        (WithLp.equiv 2 ((Fin n → Fin d) → ℝ)).symm
          (fun f : Fin n → Fin d ↦ ∏ i, V (f i) (σ i)) := by
    apply (WithLp.equiv 2 ((Fin n → Fin d) → ℝ)).injective
    ext f
    simp [map_sum]
  rw [heq, permanent_transpose_mul_eq_norm_sq]

/-- Every real positive semidefinite `n × n` matrix `A` factors as `Vᵀ * V` for some
`V : Matrix (Fin n) (Fin n) ℝ`. -/
theorem posSemidef_exists_transpose_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : ∃ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ * V = A := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)
  refine ⟨D * Uᵀ, ?_⟩
  have hDD : D * D = Matrix.diagonal hA.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    · simp [hij]
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  change A = U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ at hspec
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc D D Uᵀ, hDD, ← Matrix.mul_assoc]
  exact hspec.symm

/-- The permanent of any real positive semidefinite matrix is nonnegative. -/
theorem permanent_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : 0 ≤ A.permanent := by
  obtain ⟨V, rfl⟩ := posSemidef_exists_transpose_mul_self hA
  rw [permanent_transpose_mul_eq_norm_sq]
  positivity

/-- The permanent of a real positive semidefinite matrix with strictly positive diagonal entries
is strictly positive. -/
theorem permanent_pos_of_posSemidef_diag_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) : 0 < A.permanent := by
  classical
  obtain ⟨V, rfl⟩ := posSemidef_exists_transpose_mul_self hA
  let P : MvPolynomial (Fin n) ℝ :=
    ∏ j : Fin n, ∑ r : Fin n, MvPolynomial.C (V r j) * MvPolynomial.X r
  have hmon : ∀ (r : Fin n) (a : ℝ),
      MvPolynomial.monomial (Finsupp.single r 1) a = MvPolynomial.C a * MvPolynomial.X r := by
    intro r a
    rw [MvPolynomial.monomial_eq]
    simp [Finsupp.prod_single_index]
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have hj_pos : 0 < ∑ r : Fin n, V r j * V r j := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using hdiag j
    have hex_r : ∃ r : Fin n, V r j ≠ 0 := by
      by_contra hzero
      push Not at hzero
      have hsum0 : (∑ r : Fin n, V r j * V r j) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [hzero r]
      linarith
    obtain ⟨r₀, hr₀⟩ := hex_r
    intro hzero
    have hcoeff := congrArg (fun q : MvPolynomial (Fin n) ℝ ↦ q.coeff (Finsupp.single r₀ 1)) hzero
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hsingle :
        (∑ r : Fin n,
          (MvPolynomial.C (V r j) * MvPolynomial.X r : MvPolynomial (Fin n) ℝ).coeff
            (Finsupp.single r₀ 1)) = V r₀ j := by
      simp_rw [← hmon, MvPolynomial.coeff_monomial,
        Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]
      simp
    exact hr₀ (hsingle.symm.trans hcoeff)
  let α : (Fin n → Fin n) → (Fin n →₀ ℕ) := fun g ↦ ∑ j : Fin n, Finsupp.single (g j) 1
  have hP_exp :
      P = ∑ g : Fin n → Fin n, MvPolynomial.monomial (α g) (∏ j : Fin n, V (g j) j) := by
    change (∏ j : Fin n, ∑ r : Fin n, MvPolynomial.C (V r j) * MvPolynomial.X r) = _
    simp_rw [← hmon]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    exact (MvPolynomial.monomial_sum_prod Finset.univ (fun j ↦ Finsupp.single (g j) 1)
      (fun j ↦ V (g j) j)).symm
  obtain ⟨m, hm⟩ : ∃ m : Fin n →₀ ℕ, P.coeff m ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP_ne
    ext m
    rw [AddMonoidAlgebra.coeff_zero]
    exact hall m
  have hex_f : ∃ f : Fin n → Fin n, α f = m := by
    by_contra hnone
    push Not at hnone
    apply hm
    rw [hP_exp, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hmg
    · exact absurd hmg (hnone g)
    · rfl
  obtain ⟨f, rfl⟩ := hex_f
  let G : Finset (Fin n → Fin n) := Finset.univ.filter fun g ↦ α g = α f
  let H : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π ↦ f ∘ ⇑π = f
  have hcoeff_eq :
      P.coeff (α f) = ∑ g ∈ G, ∏ j : Fin n, V (g j) j := by
    rw [hP_exp, MvPolynomial.coeff_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [MvPolynomial.coeff_monomial, eq_comm]
  have hα_fiber : ∀ g : Fin n → Fin n, α g = α f →
      ∃ σ : Equiv.Perm (Fin n), f ∘ ⇑σ⁻¹ = g := by
    intro g hg
    have hcard : ∀ c : Fin n,
        Fintype.card { j : Fin n // g j = c } = Fintype.card { i : Fin n // f i = c } := by
      intro c
      have h1 : Fintype.card { j : Fin n // g j = c } = (α g) c := by
        rw [Fintype.card_subtype, Finset.card_filter]
        simp [α, Finsupp.single_apply]
      have h2 : Fintype.card { i : Fin n // f i = c } = (α f) c := by
        rw [Fintype.card_subtype, Finset.card_filter]
        simp [α, Finsupp.single_apply]
      rw [h1, h2, hg]
    let τ : Equiv.Perm (Fin n) :=
      Equiv.ofFiberEquiv fun c ↦ Fintype.equivOfCardEq (hcard c)
    refine ⟨τ⁻¹, funext fun j ↦ ?_⟩
    simp only [Function.comp_apply, inv_inv]
    exact Equiv.ofFiberEquiv_map (fun c ↦ Fintype.equivOfCardEq (hcard c)) j
  choose σ_ hσ_ using fun (g : Fin n → Fin n) (hg : g ∈ G) ↦
    hα_fiber g (Finset.mem_filter.mp hg).2
  have hperm_sum :
      (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, V (f i) (σ i)) =
      (H.card : ℝ) * P.coeff (α f) := by
    rw [hcoeff_eq]
    have hbij :
        (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, V (f i) (σ i)) =
        ∑ gp ∈ G ×ˢ H, ∏ j : Fin n, V (gp.1 j) j := by
      refine (Finset.sum_bij
        (fun (gp : (Fin n → Fin n) × Equiv.Perm (Fin n)) (hgp : gp ∈ G ×ˢ H) ↦
          σ_ gp.1 (Finset.mem_product.mp hgp).1 * gp.2⁻¹)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_).symm
      · rintro ⟨g₁, π₁⟩ hgp₁ ⟨g₂, π₂⟩ hgp₂ heq
        rcases Finset.mem_product.mp hgp₁ with ⟨hg₁, hπ₁⟩
        rcases Finset.mem_product.mp hgp₂ with ⟨hg₂, hπ₂⟩
        have hfπ₁ : f ∘ ⇑π₁ = f := (Finset.mem_filter.mp hπ₁).2
        have hfπ₂ : f ∘ ⇑π₂ = f := (Finset.mem_filter.mp hπ₂).2
        have hg_eq : g₁ = g₂ := by
          have h1 : (f ∘ ⇑(σ_ g₁ hg₁ * π₁⁻¹)⁻¹) = g₁ := by
            ext x
            simp only [Function.comp_apply, mul_inv_rev, inv_inv, Equiv.Perm.coe_mul]
            rw [← Function.comp_apply (f := f) (g := ⇑π₁), hfπ₁]
            exact congrArg Fin.val (congrFun (hσ_ g₁ hg₁) x)
          have h2 : (f ∘ ⇑(σ_ g₂ hg₂ * π₂⁻¹)⁻¹) = g₂ := by
            ext x
            simp only [Function.comp_apply, mul_inv_rev, inv_inv, Equiv.Perm.coe_mul]
            rw [← Function.comp_apply (f := f) (g := ⇑π₂), hfπ₂]
            exact congrArg Fin.val (congrFun (hσ_ g₂ hg₂) x)
          rw [← h1, ← h2, heq]
        subst hg_eq
        have hinv_eq : π₁⁻¹ = π₂⁻¹ := mul_left_cancel heq
        exact Prod.ext rfl (inv_inj.mp hinv_eq)
      · intro σ _
        let g : Fin n → Fin n := f ∘ ⇑σ⁻¹
        have hgG : g ∈ G := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          exact Fintype.sum_equiv σ⁻¹ _ (fun i ↦ Finsupp.single (f i) 1) fun j ↦ rfl
        let π : Equiv.Perm (Fin n) := σ⁻¹ * σ_ g hgG
        have hπH : π ∈ H := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, funext fun x ↦ ?_⟩
          change g (σ_ g hgG x) = f x
          have hgx : g (σ_ g hgG x) = f ((σ_ g hgG)⁻¹ (σ_ g hgG x)) :=
            (congrFun (hσ_ g hgG) (σ_ g hgG x)).symm
          rw [hgx]
          simp
        refine ⟨(g, π), Finset.mem_product.mpr ⟨hgG, hπH⟩, ?_⟩
        simp [π]
      · rintro ⟨g, π⟩ hgp
        rcases Finset.mem_product.mp hgp with ⟨hg, hπ⟩
        have hfπ : f ∘ ⇑π = f := (Finset.mem_filter.mp hπ).2
        refine (Fintype.prod_equiv (σ_ g hg * π⁻¹) _ (fun j ↦ V (g j) j) fun i ↦ ?_).symm
        congr 1
        change f i = g ((σ_ g hg * π⁻¹) i)
        have h1 : f (π ((σ_ g hg)⁻¹ ((σ_ g hg * π⁻¹) i))) =
            g ((σ_ g hg * π⁻¹) i) := by
          rw [← Function.comp_apply (f := f) (g := ⇑π), hfπ]
          exact congrFun (hσ_ g hg) ((σ_ g hg * π⁻¹) i)
        rw [← h1]
        simp
    rw [hbij, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change (∑ _y ∈ H, ∏ j : Fin n, V (g j) j) = (H.card : ℝ) * ∏ j : Fin n, V (g j) j
    rw [Finset.sum_const, nsmul_eq_mul]
  let w : WithLp 2 ((Fin n → Fin n) → ℝ) :=
    ∑ σ : Equiv.Perm (Fin n),
      (WithLp.equiv 2 ((Fin n → Fin n) → ℝ)).symm
        (fun h : Fin n → Fin n ↦ ∏ i, V (h i) (σ i))
  have hw_f : w f = (H.card : ℝ) * P.coeff (α f) := by
    have hwf : w f = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, V (f i) (σ i) := by
      change (WithLp.ofLp w) f = _
      simp only [w, WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    rw [hwf, hperm_sum]
  have hH_pos : 0 < H.card := by
    refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hw_f_ne : w f ≠ 0 := by
    rw [hw_f]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hH_pos.ne') hm
  have hw_ne : w ≠ 0 := fun hw0 ↦ hw_f_ne (by rw [hw0]; rfl)
  have hnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  rw [permanent_transpose_mul_eq_norm_sq]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))) hnorm_pos

end MarcusNewmanPSD

end Papers.arxiv_2509_08121
