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

public import Papers.arxiv_2509_08121.PermanentalSchur
public import Papers.arxiv_2509_08121.PsdPermanent

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.GroupTheory.Perm.Fin

/-!
# The Permanent Process and Algorithmic Upper Bounds for Permanents

This module formalizes the *Permanent Process* algorithm, its structural invariants, and its main
permanent upper bounds for entrywise non-negative matrices and real positive semidefinite matrices
from Aditi Laddha and Madhusudhan Reddy Pittu, *"An Algorithmic Upper Bound for Permanents via a
Permanental Schur Inequality"* (`arXiv:2509.08121v1`).

## Main declarations

* `Papers.«arxiv-2509.08121».permProcessStep`, `Papers.«arxiv-2509.08121».permProcessIter`,
  `Papers.«arxiv-2509.08121».permProcess`: single elimination step, `t`-step iterate, and final
  `n`-step output matrix of the Permanent Process on `Matrix (Fin n) (Fin n) ℝ`, with `_def`,
  `@[simp]` `_apply`, stabilization, symmetry, and trailing-permutation equivariance lemmas
  (`permProcessIter_apply_of_min_le`, `permProcessIter_submatrix_col_equiv`,
  `permProcessIter_submatrix_row_equiv`, `permProcessIter_submatrix_equiv`).
* `Papers.«arxiv-2509.08121».permProcessTail`: trailing `(n - t) × (n - t)` submatrix on indices
  `{t, ..., n - 1}`, commuting with the Permanent Process (`permProcessTail_permProcessStep_eq`,
  `permProcessIter_permProcessTail_apply`) and preserving positive semidefiniteness
  (`permProcessIter_tail_posSemidef`).
* `Papers.«arxiv-2509.08121».permProcess_step_invariant_nonneg_mul`,
  `Papers.«arxiv-2509.08121».permProcess_step_invariant_nonneg`,
  `Papers.«arxiv-2509.08121».permProcess_step_invariant_posSemidef_mul`,
  `Papers.«arxiv-2509.08121».permProcess_step_invariant_posSemidef`: step-by-step trailing
  submatrix permanent bounds for non-negative and positive semidefinite matrices.
* `Papers.«arxiv-2509.08121».permanent_le_prod_diag_permProcess_nonneg`,
  `Papers.«arxiv-2509.08121».permanent_le_prod_diag_permProcess_nonneg_of_pivots_pos`,
  `Papers.«arxiv-2509.08121».permanent_le_prod_diag_permProcess_posSemidef`,
  `Papers.«arxiv-2509.08121».prod_diag_permProcessIter_self_eq_prod_diag_permProcess`,
  `Papers.«arxiv-2509.08121».permanent_process_posSemidef_zero_pivot_witness`,
  `Papers.«arxiv-2509.08121».permanent_process_posSemidef_witness`: upper bound on
  `A.permanent` by the product of the diagonal entries of `permProcess A`, plus concrete PSD
  non-vacuity witnesses (both zero-pivot singular and positive-permanent).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex`:

* Algorithm `\label{alg:perm-process}`, `\label{eqn:perm-process}`, and entry stabilization:
  `permProcessStep`, `permProcessIter`, `permProcess`, `permProcessStep_apply_of_le_min`,
  `permProcessIter_apply_of_min_le`, `prod_diag_permProcessIter_self_eq_prod_diag_permProcess`.
* `\label{thm:perm_process-invar}` and `\label{eqn:perm-ineq}`:
  `permProcessTail`, `permProcessIter_tail_posSemidef`, `permProcess_step_invariant_nonneg_mul`,
  `permProcess_step_invariant_nonneg`, `permProcess_step_invariant_posSemidef_mul`,
  `permProcess_step_invariant_posSemidef`.
* `\label{thm:perm-process-invar}`:
  `permanent_le_prod_diag_permProcess_nonneg`,
  `permanent_le_prod_diag_permProcess_nonneg_of_pivots_pos`,
  `permanent_le_prod_diag_permProcess_posSemidef`.

In the non-negative case, nonzero elimination pivots (satisfied in particular whenever `A`
has strictly positive diagonal entries) are made explicit to avoid division by zero in the
algorithmic update rule.
-/

public section

namespace Papers.arxiv_2509_08121

open scoped Matrix

/-! ### 1. Definition and Basic API of the Permanent Process -/

section Definition

/-- One outer-loop step `t` of the Permanent Process on an `n × n` real matrix `M`: when
`ht : t < n`, every trailing entry `(i, j)` with `t < i.1` and `t < j.1` is updated to
`M i j + (M i ⟨t, ht⟩ * M ⟨t, ht⟩ j) / M ⟨t, ht⟩ ⟨t, ht⟩`, while all other entries remain
unchanged; for `n ≤ t`, `M` is returned unchanged. -/
noncomputable def permProcessStep {n : ℕ} (t : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if ht : t < n then
    Matrix.of fun i j ↦
      if t < i.1 ∧ t < j.1 then M i j + (M i ⟨t, ht⟩ * M ⟨t, ht⟩ j) / M ⟨t, ht⟩ ⟨t, ht⟩ else M i j
  else M

/-- Unapplied definitional equation for `permProcessStep`. -/
theorem permProcessStep_def {n : ℕ} (t : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    permProcessStep t M =
      if ht : t < n then
        Matrix.of fun i j ↦
          if t < i.1 ∧ t < j.1 then
            M i j + (M i ⟨t, ht⟩ * M ⟨t, ht⟩ j) / M ⟨t, ht⟩ ⟨t, ht⟩
          else M i j
      else M := by rfl

/-- Entrywise evaluation of `permProcessStep` when `ht : t < n`. -/
@[simp]
theorem permProcessStep_apply_of_lt {n t : ℕ} (ht : t < n)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    permProcessStep t M i j =
      if t < i.1 ∧ t < j.1 then
        M i j + (M i ⟨t, ht⟩ * M ⟨t, ht⟩ j) / M ⟨t, ht⟩ ⟨t, ht⟩
      else M i j := by
  simp [permProcessStep, ht]

/-- Entrywise evaluation of `permProcessStep` strictly inside the trailing block. -/
theorem permProcessStep_apply_of_gt {n t : ℕ} (ht : t < n)
    (M : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hi : t < i.1) (hj : t < j.1) :
    permProcessStep t M i j = M i j + (M i ⟨t, ht⟩ * M ⟨t, ht⟩ j) / M ⟨t, ht⟩ ⟨t, ht⟩ := by
  simp [permProcessStep, ht, hi, hj]

/-- `permProcessStep` acts as the identity once `n ≤ t`. -/
@[simp]
theorem permProcessStep_of_le {n t : ℕ} (ht : n ≤ t) (M : Matrix (Fin n) (Fin n) ℝ) :
    permProcessStep t M = M := by
  simp [permProcessStep, Nat.not_lt.mpr ht]

/-- `permProcessStep` already acts as the identity when `n - 1 ≤ t`. -/
theorem permProcessStep_of_sub_one_le {n t : ℕ} (ht : n - 1 ≤ t) (M : Matrix (Fin n) (Fin n) ℝ) :
    permProcessStep t M = M := by
  by_cases htn : t < n
  · ext i j
    rw [permProcessStep_apply_of_lt htn]
    have hj : ¬ (t < i.1 ∧ t < j.1) := by omega
    simp [hj]
  · exact permProcessStep_of_le (Nat.not_lt.mp htn) M

/-- Matrix state after `t` outer-loop steps of the Permanent Process starting from `A`. -/
noncomputable def permProcessIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => A
  | t + 1 => permProcessStep t (permProcessIter A t)

/-- Output matrix produced after running `n` steps of the Permanent Process on `A`. -/
noncomputable def permProcess {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  permProcessIter A n

/-- Definitional equation for `permProcessIter` at step `0`. -/
@[simp]
theorem permProcessIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    permProcessIter A 0 = A := by rfl

/-- Definitional equation for `permProcessIter` at step `t + 1`. -/
@[simp]
theorem permProcessIter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    permProcessIter A (t + 1) = permProcessStep t (permProcessIter A t) := by rfl

/-- Unapplied definitional equation for `permProcess`. -/
theorem permProcess_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    permProcess A = permProcessIter A n := by rfl

/-- Entrywise definitional equation for `permProcess`. -/
theorem permProcess_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    permProcess A i j = permProcessIter A n i j := by rfl

/-- Full iterate stabilization: for `t ≥ n`, `permProcessIter A t = permProcess A`. -/
theorem permProcessIter_eq_of_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {t : ℕ} (ht : n ≤ t) :
    permProcessIter A t = permProcess A := by
  rw [permProcess_def]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, permProcessIter_succ, permProcessStep_of_le (by omega),
      ih (Nat.le_add_right n k)]

/-- For every `n : ℕ`, `permProcess A` already equals `permProcessIter A (n - 1)`. -/
theorem permProcess_eq_permProcessIter_sub_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    permProcess A = permProcessIter A (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [permProcess_def, Nat.add_sub_cancel, permProcessIter_succ,
      permProcessStep_of_sub_one_le (by omega)]

end Definition

/-! ### 2. Entry Stabilization, Symmetry, and Trailing-Index Equivariance -/

section StabilizationAndEquivariance

/-- Entry `(i, j)` is unchanged by step `t` whenever `min i.1 j.1 ≤ t`. -/
theorem permProcessStep_apply_of_le_min {n t : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (h : min i.1 j.1 ≤ t) :
    permProcessStep t M i j = M i j := by
  by_cases htn : t < n
  · rw [permProcessStep_apply_of_lt htn]
    have hnot : ¬ (t < i.1 ∧ t < j.1) := fun ⟨hi, hj⟩ ↦ (lt_min hi hj).not_ge h
    simp [hnot]
  · rw [permProcessStep_of_le (Nat.not_lt.mp htn)]

/-- Entry `(i, j)` is unchanged by step `t` whenever `i.1 ≤ t`. -/
theorem permProcessStep_apply_of_row_le {n t : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hi : i.1 ≤ t) : permProcessStep t M i j = M i j :=
  permProcessStep_apply_of_le_min M ((Nat.min_le_left i.1 j.1).trans hi)

/-- Entry `(i, j)` is unchanged by step `t` whenever `j.1 ≤ t`. -/
theorem permProcessStep_apply_of_col_le {n t : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hj : j.1 ≤ t) : permProcessStep t M i j = M i j :=
  permProcessStep_apply_of_le_min M ((Nat.min_le_right i.1 j.1).trans hj)

/-- Once `min i.1 j.1 ≤ s`, entry `(i, j)` of `permProcessIter A t` is constant for all `t ≥ s`. -/
theorem permProcessIter_apply_eq_of_le {n s t : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hs : min i.1 j.1 ≤ s) (hst : s ≤ t) :
    permProcessIter A t i j = permProcessIter A s i j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, permProcessIter_succ, permProcessStep_apply_of_le_min _ (by omega),
      ih (Nat.le_add_right s k)]

/-- Entry stabilization: for `min i.1 j.1 ≤ t`, `permProcessIter A t i j = permProcess A i j`. -/
theorem permProcessIter_apply_of_min_le {n t : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (h : min i.1 j.1 ≤ t) : permProcessIter A t i j = permProcess A i j := by
  by_cases htn : t ≤ n
  · rw [permProcess_apply, permProcessIter_apply_eq_of_le A h htn]
  · rw [permProcessIter_eq_of_le A (Nat.le_of_not_ge htn)]

/-- Every final entry `permProcess A i j` equals the iterate entry at step `min i.1 j.1`. -/
theorem permProcess_apply_eq_permProcessIter_min {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : permProcess A i j = permProcessIter A (min i.1 j.1) i j :=
  (permProcessIter_apply_of_min_le A le_rfl).symm

/-- Diagonal entry `(i, i)` stabilizes by step `t` whenever `i.1 ≤ t`. -/
theorem permProcessIter_diag_apply_of_le {n t : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i : Fin n} (hi : i.1 ≤ t) : permProcessIter A t i i = permProcess A i i :=
  permProcessIter_apply_of_min_le A (by simp [hi])

/-- Diagonal entry `(i, i)` at step `i.1` equals the final diagonal entry `permProcess A i i`. -/
theorem permProcessIter_self_diag_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    permProcessIter A i.1 i i = permProcess A i i :=
  permProcessIter_diag_apply_of_le A le_rfl

/-- The product of pivots `permProcessIter A i.1 i i` equals `∏ i, permProcess A i i`. -/
theorem prod_diag_permProcessIter_self_eq_prod_diag_permProcess {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (∏ i : Fin n, permProcessIter A i.1 i i) = ∏ i : Fin n, permProcess A i i :=
  Finset.prod_congr rfl fun i _ ↦ permProcessIter_self_diag_eq A i

/-- `permProcessStep` commutes with matrix transposition. -/
theorem permProcessStep_transpose {n t : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    permProcessStep t Mᵀ = (permProcessStep t M)ᵀ := by
  by_cases htn : t < n
  · ext i j
    simp only [Matrix.transpose_apply, permProcessStep_apply_of_lt htn]
    by_cases h : t < i.1 ∧ t < j.1
    · simp [h, mul_comm]
    · have h' : ¬ (t < j.1 ∧ t < i.1) := fun ⟨hj, hi⟩ ↦ h ⟨hi, hj⟩
      simp [h, h']
  · simp [Nat.not_lt.mp htn]

/-- `permProcessIter` commutes with matrix transposition. -/
theorem permProcessIter_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    permProcessIter Aᵀ t = (permProcessIter A t)ᵀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [permProcessIter_succ, permProcessIter_succ, ih, permProcessStep_transpose]

/-- `permProcess` commutes with matrix transposition. -/
theorem permProcess_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    permProcess Aᵀ = (permProcess A)ᵀ :=
  permProcessIter_transpose A n

/-- `permProcessIter` preserves matrix symmetry. -/
theorem permProcessIter_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (t : ℕ) : (permProcessIter A t).IsSymm := by
  rw [Matrix.IsSymm, ← permProcessIter_transpose, hA.eq]

/-- `permProcess` preserves matrix symmetry. -/
theorem permProcess_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (permProcess A).IsSymm :=
  permProcessIter_isSymm hA n

/-- Permuting columns strictly after index `s` commutes with `permProcessStep s`. -/
theorem permProcessStep_submatrix_col_equiv {n s : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (e : Equiv.Perm (Fin n)) (he : ∀ p : Fin n, p.1 ≤ s → e p = p) :
    permProcessStep s (M.submatrix id e) = (permProcessStep s M).submatrix id e := by
  by_cases hsn : s < n
  · ext i j
    have hp₀ : e ⟨s, hsn⟩ = ⟨s, hsn⟩ := he ⟨s, hsn⟩ le_rfl
    have hj_iff : s < (e j).1 ↔ s < j.1 := by
      constructor <;> intro h
      · by_contra hle; rw [he j (Nat.not_lt.mp hle)] at h; exact hle h
      · by_contra hle
        rw [e.injective (he (e j) (Nat.not_lt.mp hle))] at hle
        exact hle h
    simp only [Matrix.submatrix_apply, id_eq, permProcessStep_apply_of_lt hsn, hp₀, hj_iff]
  · simp [Nat.not_lt.mp hsn]

/-- Permuting columns in `{t, ..., n - 1}` commutes with the first `t` steps of
`permProcessIter`. -/
theorem permProcessIter_submatrix_col_equiv {n t : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (e : Equiv.Perm (Fin n)) (he : ∀ p : Fin n, p.1 < t → e p = p) :
    permProcessIter (A.submatrix id e) t = (permProcessIter A t).submatrix id e := by
  induction t with
  | zero => ext i j; rfl
  | succ s ih =>
    rw [permProcessIter_succ, permProcessIter_succ, ih (fun p hp ↦ he p (Nat.lt_succ_of_lt hp))]
    exact permProcessStep_submatrix_col_equiv (permProcessIter A s) e
      (fun p hp ↦ he p (Nat.lt_succ_of_le hp))

/-- Permuting rows strictly after index `s` commutes with `permProcessStep s`. -/
theorem permProcessStep_submatrix_row_equiv {n s : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (e : Equiv.Perm (Fin n)) (he : ∀ p : Fin n, p.1 ≤ s → e p = p) :
    permProcessStep s (M.submatrix e id) = (permProcessStep s M).submatrix e id := by
  apply Matrix.transpose_injective
  have htr : ∀ X : Matrix (Fin n) (Fin n) ℝ, (X.submatrix e id)ᵀ = Xᵀ.submatrix id e :=
    fun _ ↦ by ext; rfl
  rw [← permProcessStep_transpose, htr, permProcessStep_submatrix_col_equiv Mᵀ e he,
    permProcessStep_transpose, htr]

/-- Permuting rows in `{t, ..., n - 1}` commutes with the first `t` steps of `permProcessIter`. -/
theorem permProcessIter_submatrix_row_equiv {n t : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (e : Equiv.Perm (Fin n)) (he : ∀ p : Fin n, p.1 < t → e p = p) :
    permProcessIter (A.submatrix e id) t = (permProcessIter A t).submatrix e id := by
  apply Matrix.transpose_injective
  have htr : ∀ X : Matrix (Fin n) (Fin n) ℝ, (X.submatrix e id)ᵀ = Xᵀ.submatrix id e :=
    fun _ ↦ by ext; rfl
  rw [← permProcessIter_transpose, htr, permProcessIter_submatrix_col_equiv Aᵀ e he,
    permProcessIter_transpose, htr]

/-- Simultaneously permuting rows and columns in `{t, ..., n - 1}` commutes with step `t`. -/
theorem permProcessIter_submatrix_equiv {n t : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (e₁ e₂ : Equiv.Perm (Fin n))
    (he₁ : ∀ p : Fin n, p.1 < t → e₁ p = p) (he₂ : ∀ p : Fin n, p.1 < t → e₂ p = p) :
    permProcessIter (A.submatrix e₁ e₂) t = (permProcessIter A t).submatrix e₁ e₂ := by
  have hsplit : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      X.submatrix e₁ e₂ = (X.submatrix e₁ id).submatrix id e₂ := fun _ ↦ rfl
  rw [hsplit A, permProcessIter_submatrix_col_equiv _ e₂ he₂,
    permProcessIter_submatrix_row_equiv _ e₁ he₁, ← hsplit]

end StabilizationAndEquivariance

/-! ### 3. Monotonicity, Trailing Submatrices, and PSD Preservation -/

section TrailingAndInvariants

/-- `permProcessStep` preserves entrywise non-negativity. -/
theorem permProcessStep_nonneg {n t : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (i j : Fin n) : 0 ≤ permProcessStep t M i j := by
  by_cases htn : t < n
  · rw [permProcessStep_apply_of_lt htn]
    split_ifs
    · exact add_nonneg (hM i j) (div_nonneg (mul_nonneg (hM _ _) (hM _ _)) (hM _ _))
    · exact hM i j
  · rw [permProcessStep_of_le (Nat.not_lt.mp htn)]; exact hM i j

/-- `permProcessStep` is entrywise non-decreasing on non-negative matrices. -/
theorem le_permProcessStep_of_nonneg {n t : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (i j : Fin n) : M i j ≤ permProcessStep t M i j := by
  by_cases htn : t < n
  · rw [permProcessStep_apply_of_lt htn]
    split_ifs
    · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (hM _ _) (hM _ _)) (hM _ _))
    · exact le_rfl
  · rw [permProcessStep_of_le (Nat.not_lt.mp htn)]

/-- `permProcessIter` preserves entrywise non-negativity across all steps `t`. -/
theorem permProcessIter_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (t : ℕ) (i j : Fin n) : 0 ≤ permProcessIter A t i j := by
  induction t generalizing i j with
  | zero => exact hA i j
  | succ t ih => exact permProcessStep_nonneg ih i j

/-- `permProcessIter` is entrywise non-decreasing in `t` for any non-negative matrix `A`. -/
theorem permProcessIter_mono_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {s t : ℕ} (hst : s ≤ t) (i j : Fin n) :
    permProcessIter A s i j ≤ permProcessIter A t i j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction k with
  | zero => simp
  | succ k ih =>
    exact (ih (Nat.le_add_right s k)).trans
      (by rw [← add_assoc, permProcessIter_succ]
          exact le_permProcessStep_of_nonneg (permProcessIter_nonneg hA (s + k)) i j)

/-- Every iterate `permProcessIter A t` dominates `A` entrywise when `A` is non-negative. -/
theorem le_permProcessIter_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (t : ℕ) (i j : Fin n) : A i j ≤ permProcessIter A t i j :=
  permProcessIter_mono_of_nonneg hA (Nat.zero_le t) i j

/-- `permProcess A` is entrywise non-negative whenever `A` is entrywise non-negative. -/
theorem permProcess_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) : 0 ≤ permProcess A i j :=
  permProcessIter_nonneg hA n i j

/-- `permProcess A` dominates `A` entrywise whenever `A` is entrywise non-negative. -/
theorem le_permProcess_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i j : Fin n) : A i j ≤ permProcess A i j :=
  le_permProcessIter_of_nonneg hA n i j

/-- Strictly positive diagonal entries remain strictly positive throughout `permProcessIter` on
non-negative matrices. -/
theorem permProcessIter_diag_pos_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (t : ℕ) (i : Fin n) :
    0 < permProcessIter A t i i :=
  (hdiag i).trans_le (le_permProcessIter_of_nonneg hA t i i)

/-- Strictly positive diagonal entries remain strictly positive in `permProcess A` for non-negative
`A`. -/
theorem permProcess_diag_pos_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (i : Fin n) : 0 < permProcess A i i :=
  permProcessIter_diag_pos_of_nonneg hA hdiag n i

/-- Trailing `(n - t) × (n - t)` principal submatrix of `M` supported on `{t, ..., n - 1}`,
corresponding to `M(-[t-1], -[t-1])` in 1-indexed notation. -/
def permProcessTail {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (ht : t ≤ n) :
    Matrix (Fin (n - t)) (Fin (n - t)) ℝ :=
  M.submatrix (fun r : Fin (n - t) ↦ ⟨t + r.1, by omega⟩)
    (fun c : Fin (n - t) ↦ ⟨t + c.1, by omega⟩)

/-- Unapplied definitional equation for `permProcessTail`. -/
theorem permProcessTail_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (ht : t ≤ n) :
    permProcessTail M t ht =
      M.submatrix (fun r : Fin (n - t) ↦ ⟨t + r.1, by omega⟩)
        (fun c : Fin (n - t) ↦ ⟨t + c.1, by omega⟩) := by rfl

/-- Entrywise evaluation of `permProcessTail`. -/
@[simp]
theorem permProcessTail_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (ht : t ≤ n)
    (r c : Fin (n - t)) :
    permProcessTail M t ht r c = M ⟨t + r.1, by omega⟩ ⟨t + c.1, by omega⟩ := by rfl

private lemma permanent_submatrix_equiv_self {α β R : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommSemiring R]
    (e : α ≃ β) (M : Matrix β β R) : (M.submatrix e e).permanent = M.permanent := by
  rw [Matrix.permanent, Matrix.permanent]
  refine Fintype.sum_equiv e.permCongr _ _ fun σ ↦ Fintype.prod_equiv e _ _ fun i ↦ ?_
  simp [Matrix.submatrix_apply, Equiv.permCongr_apply]

/-- At `t = 0`, `permProcessTail M 0` has the same permanent as `M`. -/
@[simp]
theorem permProcessTail_zero_permanent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h0 : 0 ≤ n) :
    (permProcessTail M 0 h0).permanent = M.permanent := by
  let e : Fin (n - 0) ≃ Fin n := finCongr (Nat.sub_zero n)
  have heq : permProcessTail M 0 h0 = M.submatrix e e := by
    ext r c; simp [permProcessTail_apply, e]
  rw [heq]; exact permanent_submatrix_equiv_self e M

/-- At `t = n`, `permProcessTail M n` is the empty `0 × 0` matrix and has permanent `1`. -/
@[simp]
theorem permProcessTail_self_permanent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hn : n ≤ n) :
    (permProcessTail M n hn).permanent = 1 :=
  Matrix.permanent_eq_one_of_card_eq_zero (by simp)

/-- Applying `permProcessStep t` to `M` and taking the `(t + 1)`-st trailing submatrix coincides
with the top-left `Fin` Schur-permanent update of `permProcessTail M t`. -/
theorem permProcessTail_permProcessStep_eq {n t : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (ht : t < n) (hcast : (n - (t + 1)) + 1 = n - t) :
    permProcessTail (permProcessStep t M) (t + 1) ht =
      Matrix.of fun i j : Fin (n - (t + 1)) ↦
        (permProcessTail M t ht.le).submatrix (finCongr hcast) (finCongr hcast) i.succ j.succ +
          ((permProcessTail M t ht.le).submatrix (finCongr hcast) (finCongr hcast) i.succ 0 *
            (permProcessTail M t ht.le).submatrix (finCongr hcast) (finCongr hcast) 0 j.succ) /
          (permProcessTail M t ht.le).submatrix (finCongr hcast) (finCongr hcast) 0 0 := by
  ext i j
  simp only [permProcessTail_apply, permProcessStep_apply_of_lt ht, Matrix.of_apply,
    Matrix.submatrix_apply, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_zero,
    Nat.add_zero]
  have hi : t < (t + 1) + i.1 := by omega
  have hj : t < (t + 1) + j.1 := by omega
  simp only [hi, hj, and_self, ↓reduceIte]
  have hri : (⟨(t + 1) + i.1, by omega⟩ : Fin n) = ⟨t + (i.1 + 1), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hcj : (⟨(t + 1) + j.1, by omega⟩ : Fin n) = ⟨t + (j.1 + 1), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simp only [hri, hcj]

/-- Running `s` steps of the Permanent Process on `permProcessTail (permProcessIter A t) t ht`
agrees entrywise with step `t + s` of `permProcessIter A`. -/
theorem permProcessIter_permProcessTail_apply {n t : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ht : t ≤ n) (s : ℕ) (r c : Fin (n - t)) :
    permProcessIter (permProcessTail (permProcessIter A t) t ht) s r c =
      permProcessIter A (t + s) ⟨t + r.1, by omega⟩ ⟨t + c.1, by omega⟩ := by
  induction s generalizing r c with
  | zero => simp
  | succ s ih =>
    by_cases hs : s < n - t
    · have hts : t + s < n := by omega
      rw [permProcessIter_succ, permProcessStep_apply_of_lt hs,
        Nat.add_succ, permProcessIter_succ, permProcessStep_apply_of_lt hts]
      have hr_iff : s < r.1 ↔ t + s < t + r.1 := by omega
      have hc_iff : s < c.1 ↔ t + s < t + c.1 := by omega
      simp only [ih, hr_iff, hc_iff]
    · rw [permProcessIter_succ, permProcessStep_of_le (Nat.not_lt.mp hs),
        Nat.add_succ, permProcessIter_succ, permProcessStep_of_le (by omega), ih]

/-- Running `permProcess` on `permProcessTail (permProcessIter A t) t ht` agrees with
`permProcess A` on trailing indices. -/
theorem permProcess_permProcessTail_apply {n t : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ht : t ≤ n) (r c : Fin (n - t)) :
    permProcess (permProcessTail (permProcessIter A t) t ht) r c =
      permProcess A ⟨t + r.1, by omega⟩ ⟨t + c.1, by omega⟩ := by
  rw [permProcess_apply, permProcessIter_permProcessTail_apply, Nat.add_sub_of_le ht,
    permProcess_apply]

/-- **Trailing PSD preservation**: if `A` is positive semidefinite, then for every `t ≤ n`,
`permProcessTail (permProcessIter A t) t ht` is positive semidefinite. -/
theorem permProcessIter_tail_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (t : ℕ) (ht : t ≤ n) :
    (permProcessTail (permProcessIter A t) t ht).PosSemidef := by
  induction t with
  | zero => rw [permProcessIter_zero, permProcessTail_def]; exact hA.submatrix _
  | succ t ih =>
    have htn : t < n := ht
    have hcast : (n - (t + 1)) + 1 = n - t := by omega
    rw [permProcessIter_succ, permProcessTail_permProcessStep_eq _ htn hcast]
    exact posSemidef_schur_step_fin_succ _ ((ih htn.le).submatrix (finCongr hcast))

/-- For a real positive semidefinite matrix `A`, the diagonal entries of `permProcessIter A t` are
non-decreasing in `t`. -/
theorem permProcessIter_diag_mono_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {s t : ℕ} (hst : s ≤ t) (i : Fin n) :
    permProcessIter A s i i ≤ permProcessIter A t i i := by
  have hsymmA : A.IsSymm := by ext r c; simpa using congrFun (congrFun hA.isHermitian.eq r) c
  have hstep : ∀ k : ℕ, permProcessIter A k i i ≤ permProcessIter A (k + 1) i i := fun k ↦ by
    rw [permProcessIter_succ]
    by_cases hkn : k < n
    · rw [permProcessStep_apply_of_lt hkn]
      split_ifs
      · let M := permProcessIter A k
        have hp_eq : M ⟨k, hkn⟩ i = M i ⟨k, hkn⟩ := by
          simpa using congrFun (congrFun (permProcessIter_isSymm hsymmA k).eq i) ⟨k, hkn⟩
        have hkk : 0 ≤ M ⟨k, hkn⟩ ⟨k, hkn⟩ := by
          simpa [M] using (permProcessIter_tail_posSemidef hA k hkn.le).diag_nonneg
            (i := ⟨0, by omega⟩)
        have hnum : 0 ≤ M i ⟨k, hkn⟩ * M ⟨k, hkn⟩ i := by rw [hp_eq]; exact mul_self_nonneg _
        exact le_add_of_nonneg_right (div_nonneg hnum hkk)
      · exact le_rfl
    · rw [permProcessStep_of_le (Nat.not_lt.mp hkn)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (Nat.le_add_right s d)).trans (by rw [← add_assoc]; exact hstep (s + d))

/-- Every diagonal entry of `permProcessIter A t` is at least `A i i` when `A` is PSD. -/
theorem le_permProcessIter_diag_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (t : ℕ) (i : Fin n) : A i i ≤ permProcessIter A t i i :=
  permProcessIter_diag_mono_of_posSemidef hA (Nat.zero_le t) i

/-- Every diagonal entry of `permProcess A` is at least `A i i` when `A` is PSD. -/
theorem le_permProcess_diag_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (i : Fin n) : A i i ≤ permProcess A i i :=
  le_permProcessIter_diag_of_posSemidef hA n i

/-- Every diagonal entry of `permProcessIter A t` is non-negative when `A` is PSD. -/
theorem permProcessIter_diag_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (t : ℕ) (i : Fin n) : 0 ≤ permProcessIter A t i i :=
  (hA.diag_nonneg (i := i)).trans (le_permProcessIter_diag_of_posSemidef hA t i)

/-- Every diagonal entry of `permProcess A` is non-negative when `A` is PSD. -/
theorem permProcess_diag_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (i : Fin n) : 0 ≤ permProcess A i i :=
  permProcessIter_diag_nonneg_of_posSemidef hA n i

/-- Strictly positive diagonal entries remain strictly positive throughout `permProcessIter` on PSD
matrices. -/
theorem permProcessIter_diag_pos_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (t : ℕ) (i : Fin n) :
    0 < permProcessIter A t i i :=
  (hdiag i).trans_le (le_permProcessIter_diag_of_posSemidef hA t i)

/-- Strictly positive diagonal entries remain strictly positive in `permProcess A` for PSD `A`. -/
theorem permProcess_diag_pos_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (i : Fin n) : 0 < permProcess A i i :=
  permProcessIter_diag_pos_of_posSemidef hA hdiag n i

end TrailingAndInvariants

/-! ### 4. Step Invariants and Permanent Upper Bounds -/

section PermanentUpperBounds

/-- The permanent of an entrywise non-negative square matrix is at least the product of its
diagonal entries. -/
theorem prod_diag_le_permanent_of_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : ∀ i j, 0 ≤ M i j) : (∏ i : m, M i i) ≤ M.permanent := by
  rw [Matrix.permanent]
  exact Finset.single_le_sum
    (fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ hM (σ i) i)
    (Finset.mem_univ (1 : Equiv.Perm m))

/-- Any entrywise non-negative square matrix with strictly positive diagonal entries has strictly
positive permanent. -/
theorem permanent_pos_of_nonneg_diag_pos {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : ∀ i j, 0 ≤ M i j) (hdiag : ∀ i, 0 < M i i) : 0 < M.permanent :=
  (Finset.prod_pos fun i _ ↦ hdiag i).trans_le (prod_diag_le_permanent_of_nonneg hM)

/-- Every trailing submatrix `permProcessTail (permProcessIter A t) t ht` has strictly positive
permanent when `A` is entrywise non-negative with strictly positive diagonal entries. -/
theorem permProcessTail_permanent_pos_of_nonneg_diag_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (t : ℕ) (ht : t ≤ n) :
    0 < (permProcessTail (permProcessIter A t) t ht).permanent :=
  permanent_pos_of_nonneg_diag_pos
    (fun _ _ ↦ permProcessIter_nonneg hA t _ _)
    (fun _ ↦ permProcessIter_diag_pos_of_nonneg hA hdiag t _)

/-- Every trailing submatrix `permProcessTail (permProcessIter A t) t ht` has strictly positive
permanent when `A` is positive semidefinite with strictly positive diagonal entries. -/
theorem permProcessTail_permanent_pos_of_posSemidef_diag_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (t : ℕ) (ht : t ≤ n) :
    0 < (permProcessTail (permProcessIter A t) t ht).permanent :=
  permanent_pos_of_posSemidef_diag_pos (permProcessIter_tail_posSemidef hA t ht)
    (fun _ ↦ permProcessIter_diag_pos_of_posSemidef hA hdiag t _)

/-- **Permanent Process step invariant (non-negative cleared-denominator form under positive
pivots).** -/
theorem permProcess_step_invariant_nonneg_mul_of_pivots_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (t : Fin n)
    (hpiv : t.1 + 1 < n → 0 < permProcessIter A t.1 t t) :
    (permProcessTail (permProcessIter A t.1) t.1 t.isLt.le).permanent ≤
      permProcess A t t *
        (permProcessTail (permProcessIter A (t.1 + 1)) (t.1 + 1) t.isLt).permanent := by
  by_cases ht1 : t.1 + 1 < n
  · have hcast : (n - (t.1 + 1)) + 1 = n - t.1 := by omega
    let T := (permProcessTail (permProcessIter A t.1) t.1 t.isLt.le).submatrix
      (finCongr hcast) (finCongr hcast)
    have hT00_eq : T 0 0 = permProcessIter A t.1 t t := by
      simp only [T, Matrix.submatrix_apply, finCongr_apply, permProcessTail_apply,
        Fin.val_cast, Fin.val_zero, Nat.add_zero]
    have hT_perm : T.permanent =
        (permProcessTail (permProcessIter A t.1) t.1 t.isLt.le).permanent :=
      permanent_submatrix_equiv_self (finCongr hcast) _
    have hbound := permanent_fin_succ_nonneg_le T
      (fun _ _ ↦ permProcessIter_nonneg hA t.1 _ _) (by rw [hT00_eq]; exact hpiv ht1)
    rw [← permProcessTail_permProcessStep_eq (permProcessIter A t.1) t.isLt hcast,
      ← permProcessIter_succ, hT_perm, hT00_eq, permProcessIter_self_diag_eq] at hbound
    exact hbound
  · have hsub1 : n - t.1 = 1 := by omega
    have hsub0 : n - (t.1 + 1) = 0 := by omega
    let i₀ : Fin (n - t.1) := ⟨0, by omega⟩
    have hsub : Subsingleton (Fin (n - t.1)) := by rw [hsub1]; infer_instance
    rw [Matrix.permanent_eq_elem_of_subsingleton _ i₀,
      Matrix.permanent_eq_one_of_card_eq_zero (by simp [hsub0]), mul_one]
    simp only [permProcessTail_apply, i₀, Nat.add_zero]
    exact (permProcessIter_self_diag_eq A t).le

/-- **Permanent Process step invariant (non-negative cleared-denominator form).** -/
theorem permProcess_step_invariant_nonneg_mul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (t : Fin n) :
    (permProcessTail (permProcessIter A t.1) t.1 t.isLt.le).permanent ≤
      permProcess A t t *
        (permProcessTail (permProcessIter A (t.1 + 1)) (t.1 + 1) t.isLt).permanent :=
  permProcess_step_invariant_nonneg_mul_of_pivots_pos A hA t
    fun _ ↦ permProcessIter_diag_pos_of_nonneg hA hdiag t.1 t

/-- **Permanent Process step invariant (non-negative ratio form).** -/
theorem permProcess_step_invariant_nonneg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) (t : Fin n) :
    (permProcessTail (permProcessIter A t.1) t.1 t.isLt.le).permanent /
      (permProcessTail (permProcessIter A (t.1 + 1)) (t.1 + 1) t.isLt).permanent ≤
      permProcess A t t :=
  (div_le_iff₀ (permProcessTail_permanent_pos_of_nonneg_diag_pos hA hdiag (t.1 + 1) t.isLt)).mpr
    (permProcess_step_invariant_nonneg_mul A hA hdiag t)

/-- **Permanent Process step invariant (PSD cleared-denominator form).** Holds unconditionally for
any real positive semidefinite matrix `A`. -/
theorem permProcess_step_invariant_posSemidef_mul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (t : Fin n) :
    (permProcessTail (permProcessIter A t.1) t.1 t.isLt.le).permanent ≤
      permProcess A t t *
        (permProcessTail (permProcessIter A (t.1 + 1)) (t.1 + 1) t.isLt).permanent := by
  have hcast : (n - (t.1 + 1)) + 1 = n - t.1 := by omega
  let T := (permProcessTail (permProcessIter A t.1) t.1 t.isLt.le).submatrix
    (finCongr hcast) (finCongr hcast)
  have hT00_eq : T 0 0 = permProcess A t t := by
    simp only [T, Matrix.submatrix_apply, finCongr_apply, permProcessTail_apply,
      Fin.val_cast, Fin.val_zero, Nat.add_zero]
    exact permProcessIter_self_diag_eq A t
  have hT_perm : T.permanent =
      (permProcessTail (permProcessIter A t.1) t.1 t.isLt.le).permanent :=
    permanent_submatrix_equiv_self (finCongr hcast) _
  have hbound := permanent_fin_succ_psd_le T
    ((permProcessIter_tail_posSemidef hA t.1 t.isLt.le).submatrix (finCongr hcast))
  rw [← permProcessTail_permProcessStep_eq (permProcessIter A t.1) t.isLt hcast,
    ← permProcessIter_succ, hT_perm, hT00_eq] at hbound
  exact hbound

/-- **Permanent Process step invariant (PSD ratio form).** -/
theorem permProcess_step_invariant_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (hdiag : ∀ i, 0 < A i i) (t : Fin n) :
    (permProcessTail (permProcessIter A t.1) t.1 t.isLt.le).permanent /
      (permProcessTail (permProcessIter A (t.1 + 1)) (t.1 + 1) t.isLt).permanent ≤
      permProcess A t t :=
  (div_le_iff₀ (permProcessTail_permanent_pos_of_posSemidef_diag_pos hA hdiag (t.1 + 1)
    t.isLt)).mpr (permProcess_step_invariant_posSemidef_mul A hA t)

private lemma tail_permanent_congr {n t₁ t₂ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : t₁ = t₂) (h₁ : t₁ ≤ n) (h₂ : t₂ ≤ n) :
    (permProcessTail (permProcessIter A t₁) t₁ h₁).permanent =
      (permProcessTail (permProcessIter A t₂) t₂ h₂).permanent := by
  subst h; rfl

private lemma permanent_le_prod_of_tail_step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hd_nonneg : ∀ i : Fin n, 0 ≤ permProcess A i i)
    (hstep : ∀ t : Fin n,
      (permProcessTail (permProcessIter A t.1) t.1 t.isLt.le).permanent ≤
        permProcess A t t *
          (permProcessTail (permProcessIter A (t.1 + 1)) (t.1 + 1) t.isLt).permanent) :
    A.permanent ≤ ∏ i : Fin n, permProcess A i i := by
  have htail : ∀ (k : ℕ) (hk : k ≤ n),
      (permProcessTail (permProcessIter A (n - k)) (n - k) (Nat.sub_le n k)).permanent ≤
        ∏ r : Fin k, permProcess A ⟨n - k + r.1, by omega⟩ ⟨n - k + r.1, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [tail_permanent_congr A (Nat.sub_zero n) _ le_rfl,
        permProcessTail_self_permanent, Finset.univ_eq_empty, Finset.prod_empty]
    | succ k ih =>
      intro hk
      let t : Fin n := ⟨n - (k + 1), by omega⟩
      have ht_succ : t.1 + 1 = n - k := by dsimp [t]; omega
      calc
        (permProcessTail (permProcessIter A (n - (k + 1))) (n - (k + 1))
            (Nat.sub_le n (k + 1))).permanent
            = (permProcessTail (permProcessIter A t.1) t.1 t.isLt.le).permanent :=
              tail_permanent_congr A rfl _ _
        _ ≤ permProcess A t t *
              (permProcessTail (permProcessIter A (t.1 + 1)) (t.1 + 1) t.isLt).permanent := hstep t
        _ = permProcess A t t *
              (permProcessTail (permProcessIter A (n - k)) (n - k)
                (Nat.sub_le n k)).permanent := by rw [tail_permanent_congr A ht_succ _ _]
        _ ≤ permProcess A t t *
              ∏ r : Fin k, permProcess A ⟨n - k + r.1, by omega⟩ ⟨n - k + r.1, by omega⟩ :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (hd_nonneg t)
        _ = ∏ r : Fin (k + 1),
              permProcess A ⟨n - (k + 1) + r.1, by omega⟩ ⟨n - (k + 1) + r.1, by omega⟩ := by
              rw [Fin.prod_univ_succ]
              congr 1
              refine Finset.prod_congr rfl fun r _ ↦ ?_
              have hr : (⟨n - k + r.1, by omega⟩ : Fin n) =
                  ⟨n - (k + 1) + r.succ.1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hr]
  have hfull := htail n le_rfl
  rw [tail_permanent_congr A (Nat.sub_self n) _ (Nat.zero_le n),
    permProcessIter_zero, permProcessTail_zero_permanent] at hfull
  refine hfull.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  have hi : (⟨n - n + i.1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rw [hi]

/-- **Permanent Process upper bound (non-negative matrices with positive elimination pivots).** -/
theorem permanent_le_prod_diag_permProcess_nonneg_of_pivots_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hpiv : ∀ (t : ℕ) (ht : t + 1 < n), 0 < permProcessIter A t ⟨t, by omega⟩ ⟨t, by omega⟩) :
    A.permanent ≤ ∏ i : Fin n, permProcess A i i :=
  permanent_le_prod_of_tail_step A (fun i ↦ permProcess_nonneg hA i i)
    (fun t ↦ permProcess_step_invariant_nonneg_mul_of_pivots_pos A hA t fun ht1 ↦ hpiv t.1 ht1)

/-- **Permanent Process upper bound (non-negative matrices).** For any entrywise non-negative real
matrix `A` with strictly positive diagonal entries, `A.permanent ≤ ∏ i, permProcess A i i`. -/
theorem permanent_le_prod_diag_permProcess_nonneg {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) (hdiag : ∀ i, 0 < A i i) :
    A.permanent ≤ ∏ i : Fin n, permProcess A i i :=
  permanent_le_prod_diag_permProcess_nonneg_of_pivots_pos A hA
    fun t _ ↦ permProcessIter_diag_pos_of_nonneg hA hdiag t _

/-- **Permanent Process upper bound (positive semidefinite matrices).** Unconditionally for any
real positive semidefinite matrix `A`, `A.permanent ≤ ∏ i, permProcess A i i`. -/
theorem permanent_le_prod_diag_permProcess_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) :
    A.permanent ≤ ∏ i : Fin n, permProcess A i i :=
  permanent_le_prod_of_tail_step A (permProcess_diag_nonneg_of_posSemidef hA)
    (permProcess_step_invariant_posSemidef_mul A hA)

/-- Concrete singular non-vacuity witness for `permanent_le_prod_diag_permProcess_posSemidef`:
`A = Vᴴ * V = [[2, 0, 1], [0, 0, 0], [1, 0, 1]]` is positive semidefinite, encounters a zero
pivot `permProcessIter A 1 1 1 = 0`, performs a nontrivial update `permProcess A 2 2 = 3 / 2`,
and satisfies `A.permanent ≤ ∏ i, permProcess A i i`. -/
theorem permanent_process_posSemidef_zero_pivot_witness :
    let V : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun r c ↦ match r, c with
        | 0, 0 => 1
        | 0, 1 => 0
        | 0, 2 => 1
        | 1, 0 => 1
        | 1, 1 => 0
        | 1, 2 => 0
    let A : Matrix (Fin 3) (Fin 3) ℝ := Vᴴ * V
    A.PosSemidef ∧
      A 0 2 = 1 ∧
      permProcessIter A 1 1 1 = 0 ∧
      permProcess A 2 2 = 3 / 2 ∧
      A.permanent = 0 ∧
      (∏ i : Fin 3, permProcess A i i) = 0 ∧
      A.permanent ≤ ∏ i : Fin 3, permProcess A i i := by
  intro V A
  have hA_psd : A.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  have hA00 : A 0 0 = 2 := by
    simp [A, V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
    norm_num
  have hA01 : A 0 1 = 0 := by simp [A, V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hA02 : A 0 2 = 1 := by simp [A, V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hA10 : A 1 0 = 0 := by simp [A, V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hA11 : A 1 1 = 0 := by simp [A, V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hA12 : A 1 2 = 0 := by simp [A, V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hA20 : A 2 0 = 1 := by simp [A, V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hA21 : A 2 1 = 0 := by simp [A, V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hA22 : A 2 2 = 1 := by simp [A, V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hiter1_11 : permProcessIter A 1 1 1 = 0 := by
    rw [permProcessIter_succ, permProcessIter_zero,
      permProcessStep_apply_of_gt (by omega) A (by decide) (by decide)]
    simp [hA11, hA10, hA01]
  have hiter1_12 : permProcessIter A 1 1 2 = 0 := by
    rw [permProcessIter_succ, permProcessIter_zero,
      permProcessStep_apply_of_gt (by omega) A (by decide) (by decide)]
    simp [hA12, hA10, hA02]
  have hiter1_21 : permProcessIter A 1 2 1 = 0 := by
    rw [permProcessIter_succ, permProcessIter_zero,
      permProcessStep_apply_of_gt (by omega) A (by decide) (by decide)]
    simp [hA21, hA20, hA01]
  have hiter1_22 : permProcessIter A 1 2 2 = 3 / 2 := by
    rw [permProcessIter_succ, permProcessIter_zero,
      permProcessStep_apply_of_gt (by omega) A (by decide) (by decide)]
    simp [hA22, hA20, hA02, hA00]
    norm_num
  have hproc11 : permProcess A 1 1 = 0 := by
    rw [permProcess_apply_eq_permProcessIter_min]
    simpa using hiter1_11
  have hmk1 : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ ↦ rfl
  have hproc22 : permProcess A 2 2 = 3 / 2 := by
    rw [permProcess_apply_eq_permProcessIter_min]
    simp only [min_self, Fin.val_two]
    rw [permProcessIter_succ,
      permProcessStep_apply_of_gt (by omega) _ (by decide) (by decide)]
    simp [hmk1, hiter1_22, hiter1_21, hiter1_12, hiter1_11]
  have hA_col1 : ∀ r : Fin 3, A r 1 = 0 := fun r ↦ by
    fin_cases r <;> simp [hA01, hA11, hA21]
  have hperm : A.permanent = 0 := by
    rw [Matrix.permanent]
    exact Finset.sum_eq_zero fun σ _ ↦
      Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 3)) (hA_col1 (σ 1))
  have hprod : (∏ i : Fin 3, permProcess A i i) = 0 := by
    rw [Fin.prod_univ_three, hproc11]
    ring
  exact ⟨hA_psd, hA02, hiter1_11, hproc22, hperm, hprod,
    permanent_le_prod_diag_permProcess_posSemidef A hA_psd⟩

/-- Concrete strictly positive-permanent `3 × 3` PSD witness for
`permanent_le_prod_diag_permProcess_posSemidef`: `A = [[1, 1, 1], [1, 2, 2], [1, 2, 3]]` satisfies
`A.PosSemidef`, `A.permanent = 19`, and `∏ i, permProcess A i i = 21`. -/
theorem permanent_process_posSemidef_witness :
    let V : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun r c ↦ match r, c with
        | 0, _ => 1
        | 1, 0 => 0
        | 1, 1 => 1
        | 1, 2 => 1
        | 2, 0 => 0
        | 2, 1 => 0
        | 2, 2 => 1
    let A : Matrix (Fin 3) (Fin 3) ℝ := Vᴴ * V
    A.PosSemidef ∧
      A.permanent = 19 ∧
      (∏ i : Fin 3, permProcess A i i) = 21 ∧
      A.permanent ≤ ∏ i : Fin 3, permProcess A i i := by
  intro V A
  have hA_psd : A.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  have hA_eval : ∀ i j : Fin 3,
      A i j = if i = 0 ∨ j = 0 then 1 else if i = 1 ∨ j = 1 then 2 else 3 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [A, V, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> norm_num
  have hperm : A.permanent = 19 := by
    have hperm3 : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
        M.permanent =
          M 0 0 * (M 1 1 * M 2 2 + M 2 1 * M 1 2) +
            M 1 0 * (M 0 1 * M 2 2 + M 2 1 * M 0 2) +
            M 2 0 * (M 0 1 * M 1 2 + M 1 1 * M 0 2) := by
      intro M
      rw [Matrix.permanent, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
      have hsub : ∀ p : Fin 3,
          (∑ τ : Equiv.Perm (Fin 2),
            ∏ i : Fin 3, M (Equiv.Perm.decomposeFin.symm (p, τ) i) i) =
          M p 0 *
            (M.submatrix (fun i : Fin 2 ↦ Equiv.swap 0 p i.succ) Fin.succ).permanent := by
        intro p
        rw [Matrix.permanent, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Fin.prod_univ_succ]
        simp [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
      simp_rw [hsub]
      rw [Fin.sum_univ_three]
      have hdet2 : ∀ N : Matrix (Fin 2) (Fin 2) ℝ,
          N.permanent = N 0 0 * N 1 1 + N 1 0 * N 0 1 := fun N ↦ by
        rw [Matrix.permanent,
          show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
          Finset.sum_pair (by decide)]
        simp
      simp_rw [hdet2, Matrix.submatrix_apply]
      have h11 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
      have h12 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      have h21 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
      have h22 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
      simp only [Equiv.swap_self, Equiv.refl_apply, h11, h12, h21, h22, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two]
      ring
    rw [hperm3]
    simp only [hA_eval]
    norm_num
  have hmk0 : ∀ h, (⟨0, h⟩ : Fin 3) = 0 := fun _ ↦ rfl
  have hmk1 : ∀ h, (⟨1, h⟩ : Fin 3) = 1 := fun _ ↦ rfl
  have hiter1_11 : permProcessIter A 1 1 1 = 3 := by
    rw [permProcessIter_succ, permProcessIter_zero,
      permProcessStep_apply_of_gt (by omega) A (by decide) (by decide)]
    simp [hmk0, hA_eval]
    norm_num
  have hiter1_12 : permProcessIter A 1 1 2 = 3 := by
    rw [permProcessIter_succ, permProcessIter_zero,
      permProcessStep_apply_of_gt (by omega) A (by decide) (by decide)]
    simp [hmk0, hA_eval]
    norm_num
  have hiter1_21 : permProcessIter A 1 2 1 = 3 := by
    rw [permProcessIter_succ, permProcessIter_zero,
      permProcessStep_apply_of_gt (by omega) A (by decide) (by decide)]
    simp [hmk0, hA_eval]
    norm_num
  have hiter1_22 : permProcessIter A 1 2 2 = 4 := by
    rw [permProcessIter_succ, permProcessIter_zero,
      permProcessStep_apply_of_gt (by omega) A (by decide) (by decide)]
    simp [hmk0, hA_eval]
    norm_num
  have hproc00 : permProcess A 0 0 = 1 := by
    rw [permProcess_apply_eq_permProcessIter_min]
    simp [hA_eval]
  have hproc11 : permProcess A 1 1 = 3 := by
    rw [permProcess_apply_eq_permProcessIter_min]
    simpa using hiter1_11
  have hproc22 : permProcess A 2 2 = 7 := by
    rw [permProcess_apply_eq_permProcessIter_min]
    simp only [min_self, Fin.val_two]
    rw [permProcessIter_succ,
      permProcessStep_apply_of_gt (by omega) _ (by decide) (by decide)]
    simp [hmk1, hiter1_22, hiter1_21, hiter1_12, hiter1_11]
    norm_num
  have hprod : (∏ i : Fin 3, permProcess A i i) = 21 := by
    rw [Fin.prod_univ_three, hproc00, hproc11, hproc22]
    norm_num
  exact ⟨hA_psd, hperm, hprod, permanent_le_prod_diag_permProcess_posSemidef A hA_psd⟩

end PermanentUpperBounds

end Papers.arxiv_2509_08121
