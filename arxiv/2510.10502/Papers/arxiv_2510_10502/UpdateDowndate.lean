module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.BDRep

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Row and Column Updating and Downdating on Condensed Bidiagonal Representations

This module formalizes Section 3's rectangular condensed representation updating and downdating
procedures (`eq:dr2`, `eq:drp`, `eq:dr`, `eq:c1.2`) and last-row diagonal scaling helpers for
Rong Huang and Jungong Xue (`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.lastDiag`, `Papers.arxiv_2510_10502.BDRep.scaleLastRow`: last-entry
  diagonal matrix and last-row scaling of a condensed representation `BDRep`.
* `Papers.arxiv_2510_10502.BDRep.appendRows`, `Papers.arxiv_2510_10502.BDRep.takeRows`,
  `Papers.arxiv_2510_10502.BDRep.resizeRows`, `Papers.arxiv_2510_10502.BDRep.appendCols`,
  `Papers.arxiv_2510_10502.BDRep.takeCols`, `Papers.arxiv_2510_10502.BDRep.resizeCols`:
  row and column updating and downdating with exact `rectId` evaluation, nonnegativity, and
  unit-normalization preservation theorems.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{dr2}`, lines 361–419).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

section LastDiagAndHelpers

/-- Definitional expansion of `BDRep.diagFactor`. -/
theorem BDRep.diagFactor_def {n m : ℕ} {R : Type*} [Zero R] (B : BDRep n m R) :
    B.diagFactor = Matrix.rectDiagMatrix
      (fun i ↦ B.g ⟨i, (Nat.lt_min.mp i.2).1⟩ ⟨i, (Nat.lt_min.mp i.2).2⟩) := rfl

/-- Definitional expansion of `BDRep.lowerFactor`. -/
theorem BDRep.lowerFactor_def {n m : ℕ} {R : Type*} [Zero R] [One R] (B : BDRep n m R) (k : ℕ) :
    B.lowerFactor k = bilow n (k - 1) (min (n - 1) (m + k - 1))
      (fun p ↦ if hp : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 then
        B.gBar ⟨p + 1, hp.1⟩ ⟨p + 1 - k, hp.2.1⟩ else 1)
      (fun p ↦ if hp : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 then
        B.g ⟨p + 1, hp.1⟩ ⟨p + 1 - k, hp.2.1⟩ else 0) := rfl

/-- Definitional expansion of `BDRep.upperFactor`. -/
theorem BDRep.upperFactor_def {n m : ℕ} {R : Type*} [Zero R] [One R] (B : BDRep n m R) (l : ℕ) :
    B.upperFactor l = biupp m (l - 1) (min (m - 1) (n + l - 1))
      (fun p ↦ if hp : p + 1 - l < n ∧ p + 1 < m ∧ l ≤ p + 1 then
        B.gBar ⟨p + 1 - l, hp.1⟩ ⟨p + 1, hp.2.1⟩ else 1)
      (fun p ↦ if hp : p + 1 - l < n ∧ p + 1 < m ∧ l ≤ p + 1 then
        B.g ⟨p + 1 - l, hp.1⟩ ⟨p + 1, hp.2.1⟩ else 0) := rfl

/-- Definitional expansion of `BDRep.IsUnitNormalized`. -/
theorem BDRep.isUnitNormalized_def {n m : ℕ} {R : Type*} [Zero R] [One R] (B : BDRep n m R) :
    B.IsUnitNormalized ↔
      ∀ (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → B.gBar i j = 0 ∨ B.gBar i j = 1 := Iff.rfl

@[simp] theorem BDRep.isUnitNormalized_transpose_iff {n m : ℕ} {R : Type*} [Zero R] [One R]
    {B : BDRep n m R} : B.transpose.IsUnitNormalized ↔ B.IsUnitNormalized :=
  ⟨fun h i j hij ↦ h j i hij.symm, fun h j i hji ↦ h i j hji.symm⟩

/-- Congruence criterion for `bilow` matrices from active diagonal and subdiagonal values. -/
theorem bilow_congr_active {n a₁ b₁ a₂ b₂ : ℕ} {R : Type*} [Zero R] [One R]
    {xBar₁ x₁ xBar₂ x₂ : ℕ → R}
    (hbar : ∀ p < n, (if a₁ ≤ p ∧ p < b₁ then xBar₁ p else 1) =
      if a₂ ≤ p ∧ p < b₂ then xBar₂ p else 1)
    (hoff : ∀ p, p + 1 < n → (if a₁ ≤ p ∧ p < b₁ then x₁ p else 0) =
      if a₂ ≤ p ∧ p < b₂ then x₂ p else 0) :
    bilow n a₁ b₁ xBar₁ x₁ = bilow n a₂ b₂ xBar₂ x₂ := by
  ext i j; rw [bilow_apply, bilow_apply]; by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [ite_eq_left hij, ite_eq_left hij, hbar i i.2]
  · rw [ite_eq_right hij, ite_eq_right hij]; by_cases hs : (i : ℕ) = (j : ℕ) + 1
    · simp only [hs, true_and]; exact hoff j (hs ▸ i.2)
    · rw [ite_eq_right (fun h ↦ hs h.1), ite_eq_right (fun h ↦ hs h.1)]

/-- Congruence criterion for `biupp` matrices from active diagonal and superdiagonal values. -/
theorem biupp_congr_active {n a₁ b₁ a₂ b₂ : ℕ} {R : Type*} [Zero R] [One R]
    {yBar₁ y₁ yBar₂ y₂ : ℕ → R}
    (hbar : ∀ p < n, (if a₁ ≤ p ∧ p < b₁ then yBar₁ p else 1) =
      if a₂ ≤ p ∧ p < b₂ then yBar₂ p else 1)
    (hoff : ∀ p, p + 1 < n → (if a₁ ≤ p ∧ p < b₁ then y₁ p else 0) =
      if a₂ ≤ p ∧ p < b₂ then y₂ p else 0) :
    biupp n a₁ b₁ yBar₁ y₁ = biupp n a₂ b₂ yBar₂ y₂ := by
  rw [← transpose_inj, transpose_biupp, transpose_biupp]; exact bilow_congr_active hbar hoff
@[simp] theorem submatrix_castLE_bilow {t n : ℕ} (htn : t ≤ n) (a b : ℕ) {R : Type*}
    [Zero R] [One R] (xBar x : ℕ → R) :
    (bilow n a b xBar x).submatrix (Fin.castLE htn) (Fin.castLE htn) = bilow t a b xBar x := rfl

/-- Restricting `bilow n 0 n` to `[a, b)` when pairs outside `[a, b)` equal `(1, 0)`. -/
theorem bilow_eq_bilow_of_outside_id (n a b : ℕ) {R : Type*} [Zero R] [One R] {xBar x : ℕ → R}
    (hid : ∀ p < n, (p < a ∨ b ≤ p) → xBar p = 1 ∧ (p + 1 < n → x p = 0)) :
    bilow n 0 n xBar x = bilow n a b xBar x := by
  refine bilow_congr_active (fun p hp ↦ ?_) (fun p hp1 ↦ ?_)
  · rw [ite_eq_left ⟨Nat.zero_le _, hp⟩]; by_cases hab : a ≤ p ∧ p < b
    · exact (ite_eq_left hab).symm
    · rw [ite_eq_right hab]; exact (hid p hp (by omega)).1
  · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩]; by_cases hab : a ≤ p ∧ p < b
    · exact (ite_eq_left hab).symm
    · rw [ite_eq_right hab]; exact (hid p (by omega) (by omega)).2 hp1

/-- Restricting `biupp m a c` to `[a, b)` when pairs on `[b, c)` equal `(1, 0)`. -/
theorem biupp_eq_biupp_of_tail_id (m : ℕ) {a b c : ℕ} (hbc : b ≤ c)
    {R : Type*} [Zero R] [One R] {yBar y : ℕ → R}
    (htail : ∀ p, b ≤ p → p < c → p < m → yBar p = 1 ∧ (p + 1 < m → y p = 0)) :
    biupp m a c yBar y = biupp m a b yBar y := by
  refine biupp_congr_active (fun p hp ↦ ?_) (fun p hp1 ↦ ?_)
  · by_cases hac : a ≤ p ∧ p < c
    · rw [ite_eq_left hac]; by_cases hb : p < b
      · exact (ite_eq_left ⟨hac.1, hb⟩).symm
      · rw [ite_eq_right (by omega)]; exact (htail p (by omega) hac.2 hp).1
    · rw [ite_eq_right hac, ite_eq_right (by omega)]
  · by_cases hac : a ≤ p ∧ p < c
    · rw [ite_eq_left hac]; by_cases hb : p < b
      · exact (ite_eq_left ⟨hac.1, hb⟩).symm
      · rw [ite_eq_right (by omega)]; exact (htail p (by omega) hac.2 (by omega)).2 hp1
    · rw [ite_eq_right hac, ite_eq_right (by omega)]
/-- Rewrites `B.lowerFactor k` (`1 ≤ k`) as a full-range `bilow n 0 n` matrix. -/
theorem BDRep.lowerFactor_eq_bilow_zero {n m : ℕ} {R : Type*} [Zero R] [One R]
    (B : BDRep n m R) {k : ℕ} (hk : 1 ≤ k) : B.lowerFactor k = bilow n 0 n
      (fun p ↦ if hp : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 then
        B.gBar ⟨p + 1, hp.1⟩ ⟨p + 1 - k, hp.2.1⟩ else 1)
      (fun p ↦ if hp : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 then
        B.g ⟨p + 1, hp.1⟩ ⟨p + 1 - k, hp.2.1⟩ else 0) := by
  rw [BDRep.lowerFactor_def]
  refine (bilow_eq_bilow_of_outside_id n (k - 1) (min (n - 1) (m + k - 1)) fun p _ hout ↦ ?_).symm
  have hnot : ¬ (p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1) := by omega
  exact ⟨dite_eq_right hnot, fun _ ↦ dite_eq_right hnot⟩
/-- Rewrites `B.upperFactor l` (`1 ≤ l`) as a full-range `biupp m 0 m` matrix. -/
theorem BDRep.upperFactor_eq_biupp_zero {n m : ℕ} {R : Type*} [Zero R] [One R]
    (B : BDRep n m R) {l : ℕ} (hl : 1 ≤ l) : B.upperFactor l = biupp m 0 m
      (fun p ↦ if hp : p + 1 - l < n ∧ p + 1 < m ∧ l ≤ p + 1 then
        B.gBar ⟨p + 1 - l, hp.1⟩ ⟨p + 1, hp.2.1⟩ else 1)
      (fun p ↦ if hp : p + 1 - l < n ∧ p + 1 < m ∧ l ≤ p + 1 then
        B.g ⟨p + 1 - l, hp.1⟩ ⟨p + 1, hp.2.1⟩ else 0) := by
  rw [BDRep.upperFactor_def]; refine biupp_congr_active (fun p hp ↦ ?_) (fun p hp1 ↦ ?_)
  · by_cases hr : l - 1 ≤ p ∧ p < min (m - 1) (n + l - 1)
    · rw [ite_eq_left hr, ite_eq_left ⟨Nat.zero_le _, hp⟩]
    · rw [ite_eq_right hr, ite_eq_left ⟨Nat.zero_le _, hp⟩, dite_eq_right (by omega)]
  · by_cases hr : l - 1 ≤ p ∧ p < min (m - 1) (n + l - 1)
    · rw [ite_eq_left hr, ite_eq_left (show 0 ≤ p ∧ p < m by omega)]
    · rw [ite_eq_right hr, ite_eq_left (show 0 ≤ p ∧ p < m by omega), dite_eq_right (by omega)]
/-- Entrywise formula for a full-range `biupp n 0 n` matrix. -/
theorem biupp_zero_self_apply {n : ℕ} {R : Type*} [Zero R] [One R]
    (yBar y : ℕ → R) (i j : Fin n) : biupp n 0 n yBar y i j =
      if (i : ℕ) = (j : ℕ) then yBar i else if (j : ℕ) = (i : ℕ) + 1 then y i else 0 := by
  rw [biupp_apply]; simp [i.2]
/-- Entrywise formula for a full-range `bilow n 0 n` matrix. -/
theorem bilow_zero_self_apply {n : ℕ} {R : Type*} [Zero R] [One R]
    (xBar x : ℕ → R) (i j : Fin n) : bilow n 0 n xBar x i j =
      if (i : ℕ) = (j : ℕ) then xBar i else if (i : ℕ) = (j : ℕ) + 1 then x j else 0 := by
  rw [bilow_apply]; simp [i.2, j.2]

/-- Entrywise expansion of left-multiplication by `biupp n a b yBar y`. -/
theorem biupp_mul_apply {n p : ℕ} (a b : ℕ) {R : Type*} [NonAssocSemiring R]
    (yBar y : ℕ → R) (N : Matrix (Fin n) (Fin p) R) (i : Fin n) (j : Fin p) :
    (biupp n a b yBar y * N) i j = (if a ≤ (i : ℕ) ∧ (i : ℕ) < b then yBar i else 1) * N i j +
      if h : (i : ℕ) + 1 < n then
        (if a ≤ (i : ℕ) ∧ (i : ℕ) < b then y i else 0) * N ⟨(i : ℕ) + 1, h⟩ j else 0 := by
  rw [Matrix.mul_apply]; by_cases h1 : (i : ℕ) + 1 < n
  · rw [dite_eq_left h1]; let i1 : Fin n := ⟨(i : ℕ) + 1, h1⟩
    have hne : i ≠ i1 := fun e ↦ by have := congrArg Fin.val e; dsimp [i1] at this; omega
    rw [Finset.sum_eq_add i i1 hne (fun k _ ⟨hk1, hk2⟩ ↦ by
      rw [biupp_apply, ite_eq_right (fun e ↦ hk1 (Fin.ext e.symm)),
        ite_eq_right (fun h ↦ hk2 (Fin.ext h.1)), zero_mul]) (by simp) (by simp),
      biupp_apply, ite_eq_left rfl]; congr 1
    rw [biupp_apply]; dsimp only [i1]; rw [ite_eq_right (by omega)]; simp
  · rw [dite_eq_right h1, add_zero, Finset.sum_eq_single i (fun k _ hk ↦ by
      rw [biupp_apply, ite_eq_right (fun e ↦ hk (Fin.ext e.symm)),
        ite_eq_right (by have := k.2; omega), zero_mul]) (by simp), biupp_apply, ite_eq_left rfl]

/-- Entrywise expansion of left-multiplication by `bilow n a b xBar x`. -/
theorem bilow_mul_apply {n p : ℕ} (a b : ℕ) {R : Type*} [NonAssocSemiring R]
    (xBar x : ℕ → R) (N : Matrix (Fin n) (Fin p) R) (i : Fin n) (j : Fin p) :
    (bilow n a b xBar x * N) i j = (if a ≤ (i : ℕ) ∧ (i : ℕ) < b then xBar i else 1) * N i j +
      if h : 0 < (i : ℕ) then (if a ≤ (i : ℕ) - 1 ∧ (i : ℕ) - 1 < b then x ((i : ℕ) - 1) else 0) *
        N ⟨(i : ℕ) - 1, by omega⟩ j else 0 := by
  rw [Matrix.mul_apply]; by_cases h0 : 0 < (i : ℕ)
  · rw [dite_eq_left h0]; let i0 : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hne : i ≠ i0 := fun e ↦ by have := congrArg Fin.val e; dsimp [i0] at this; omega
    rw [Finset.sum_eq_add i i0 hne (fun k _ ⟨hk1, hk2⟩ ↦ by
      rw [bilow_apply, ite_eq_right (fun e ↦ hk1 (Fin.ext e.symm)),
        ite_eq_right (fun h ↦ hk2 (Fin.ext (by dsimp [i0]; omega))), zero_mul]) (by simp) (by simp),
      bilow_apply, ite_eq_left rfl]; congr 1
    rw [bilow_apply]; dsimp only [i0]; rw [ite_eq_right (by omega)]
    have hsucc : ((i : ℕ) = (i : ℕ) - 1 + 1) ↔ True := ⟨fun _ ↦ trivial, fun _ ↦ by omega⟩
    simp only [hsucc, true_and]
  · rw [dite_eq_right h0, add_zero, Finset.sum_eq_single i (fun k _ hk ↦ by
      rw [bilow_apply, ite_eq_right (fun e ↦ hk (Fin.ext e.symm)), ite_eq_right (by omega),
        zero_mul]) (by simp), bilow_apply, ite_eq_left rfl]

/-- Entrywise expansion of left-multiplication by `Matrix.rectDiagMatrix d`. -/
theorem rectDiagMatrix_mul_apply {n m p : ℕ} {R : Type*} [NonAssocSemiring R]
    (d : Fin (min n m) → R) (N : Matrix (Fin m) (Fin p) R) (i : Fin n) (j : Fin p) :
    (Matrix.rectDiagMatrix d * N) i j =
      if h : (i : ℕ) < m then d ⟨i, Nat.lt_min.mpr ⟨i.2, h⟩⟩ * N ⟨i, h⟩ j else 0 := by
  rw [Matrix.mul_apply]; by_cases hm : (i : ℕ) < m
  · rw [dite_eq_left hm, Finset.sum_eq_single ⟨i, hm⟩ (fun k _ hk ↦ by
      rw [Matrix.rectDiagMatrix_apply, dite_eq_right (fun e ↦ hk (Fin.ext e.symm)),
        zero_mul]) (by simp),
      Matrix.rectDiagMatrix_apply, dite_eq_left rfl]
  · rw [dite_eq_right hm]; exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Matrix.rectDiagMatrix_apply, dite_eq_right (by have := k.2; omega), zero_mul]

/-- Square `t × t` diagonal matrix equal to `1` except for `c` at `(t - 1, t - 1)`. -/
def lastDiag (t : ℕ) {R : Type*} [Zero R] [One R] (c : R) : Matrix (Fin t) (Fin t) R :=
  of fun (i j : Fin t) ↦ if (i : ℕ) = (j : ℕ) then if (i : ℕ) + 1 = t then c else 1 else 0
/-- Definitional expansion of `lastDiag`. -/
theorem lastDiag_def (t : ℕ) {R : Type*} [Zero R] [One R] (c : R) : lastDiag t c =
    of fun (i j : Fin t) ↦ if (i : ℕ) = (j : ℕ) then if (i : ℕ) + 1 = t then c else 1 else 0 := rfl
@[simp, grind =] theorem lastDiag_apply (t : ℕ) {R : Type*} [Zero R] [One R] (c : R) (i j : Fin t) :
    lastDiag t c i j = if (i : ℕ) = (j : ℕ) then if (i : ℕ) + 1 = t then c else 1 else 0 := rfl
@[simp] theorem lastDiag_one (t : ℕ) (R : Type*) [Zero R] [One R] : lastDiag t (1 : R) = 1 := by
  ext i j; simp [lastDiag_apply, Matrix.one_apply, Fin.ext_iff]
@[simp] theorem lastDiag_mul_apply {t p : ℕ} {R : Type*} [NonAssocSemiring R] (c : R)
    (M : Matrix (Fin t) (Fin p) R) (i : Fin t) (j : Fin p) :
    (lastDiag t c * M) i j = if (i : ℕ) + 1 = t then c * M i j else M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk ↦ by
    rw [lastDiag_apply, ite_eq_right (fun e ↦ hk (Fin.ext e.symm)), zero_mul]) (by simp),
    lastDiag_apply, ite_eq_left rfl]; split_ifs <;> simp
@[simp] theorem mul_lastDiag_apply {p t : ℕ} {R : Type*} [NonAssocSemiring R] (c : R)
    (M : Matrix (Fin p) (Fin t) R) (i : Fin p) (j : Fin t) :
    (M * lastDiag t c) i j = if (j : ℕ) + 1 = t then M i j * c else M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hk ↦ by
    rw [lastDiag_apply, ite_eq_right (fun e ↦ hk (Fin.ext e)), mul_zero]) (by simp),
    lastDiag_apply, ite_eq_left rfl]; split_ifs <;> simp
@[simp] theorem lastDiag_mul (t : ℕ) {R : Type*} [NonAssocSemiring R] (c₁ c₂ : R) :
    lastDiag t c₁ * lastDiag t c₂ = lastDiag t (c₁ * c₂) := by
  ext i j; rw [lastDiag_mul_apply, lastDiag_apply, lastDiag_apply]
  by_cases hij : (i : ℕ) = (j : ℕ) <;> [rw [ite_eq_left hij, ite_eq_left hij];
    rw [ite_eq_right hij, ite_eq_right hij]] <;> (split_ifs <;> simp)

/-- Commutation of `lastDiag t c` past `bilow t a b xBar x`. -/
theorem lastDiag_mul_bilow (t a b : ℕ) {R : Type*} [NonAssocSemiring R] (c : R) (xBar x : ℕ → R) :
    lastDiag t c * bilow t a b xBar x =
      bilow t a (min b (t - 1)) xBar (fun p ↦ if p + 2 = t then c * x p else x p) *
        lastDiag t (c * if a ≤ t - 1 ∧ t - 1 < b then xBar (t - 1) else 1) := by
  ext i j; rw [lastDiag_mul_apply, mul_lastDiag_apply, bilow_apply, bilow_apply]
  have := i.2; have := j.2; split_ifs <;> try (exfalso; omega)
  all_goals first | rfl | (rw [show (i : ℕ) = t - 1 by omega]; simp) | simp

/-- A `bilow` matrix active only on `[n - 1, n)` coincides with `lastDiag n (xBar (n - 1))`. -/
theorem bilow_pred_self_eq_lastDiag (n : ℕ) {R : Type*} [Zero R] [One R] (xBar x : ℕ → R) :
    bilow n (n - 1) n xBar x = lastDiag n (xBar (n - 1)) := by
  ext i j; rw [bilow_apply, lastDiag_apply]
  have := i.2; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- Scales the last row of `B : BDRep n m R` by `c` on columns `(j : ℕ) < n`. -/
def BDRep.scaleLastRow {n m : ℕ} {R : Type*} [Mul R] (B : BDRep n m R) (c : R) : BDRep n m R where
  gBar := B.gBar
  g := of fun (i : Fin n) (j : Fin m) ↦
    if (i : ℕ) + 1 = n ∧ (j : ℕ) < n then c * B.g i j else B.g i j
@[simp] theorem BDRep.scaleLastRow_gBar {n m : ℕ} {R : Type*} [Mul R] (B : BDRep n m R) (c : R) :
    (B.scaleLastRow c).gBar = B.gBar := rfl
@[simp] theorem BDRep.scaleLastRow_g_apply {n m : ℕ} {R : Type*} [Mul R] (B : BDRep n m R) (c : R)
    (i : Fin n) (j : Fin m) :
    (B.scaleLastRow c).g i j = if (i : ℕ) + 1 = n ∧ (j : ℕ) < n then c * B.g i j else B.g i j := rfl

/-- Left-multiplying `B.eval` by `lastDiag n c` is represented by `B.scaleLastRow c`. -/
theorem BDRep.scaleLastRow_eval {n m : ℕ} {R : Type*} [Semiring R] (B : BDRep n m R) (c : R) :
    (B.scaleLastRow c).eval = lastDiag n c * B.eval := by
  have hstep : ∀ k, 1 ≤ k → k < n →
      lastDiag n c * B.lowerFactor k = (B.scaleLastRow c).lowerFactor k * lastDiag n c := by
    intro k hk1 _; rw [B.lowerFactor_eq_bilow_zero hk1, BDRep.lowerFactor_eq_bilow_zero _ hk1,
      BDRep.scaleLastRow_gBar, lastDiag_mul_bilow]
    have hlast : (if 0 ≤ n - 1 ∧ n - 1 < n then
        if hp : n - 1 + 1 < n ∧ n - 1 + 1 - k < m ∧ k ≤ n - 1 + 1 then
          B.gBar ⟨n - 1 + 1, hp.1⟩ ⟨n - 1 + 1 - k, hp.2.1⟩ else (1 : R) else 1) = 1 := by
      split_ifs with hr hp; · omega
      all_goals rfl
    rw [hlast, mul_one]; congr 1; refine bilow_congr_active (fun p hp ↦ ?_) (fun p hp1 ↦ ?_)
    · by_cases hp2 : p < min n (n - 1)
      · rw [ite_eq_left ⟨Nat.zero_le _, hp2⟩, ite_eq_left ⟨Nat.zero_le _, hp⟩]
      · rw [ite_eq_right (show ¬ (0 ≤ p ∧ p < min n (n - 1)) by omega),
          ite_eq_left ⟨Nat.zero_le _, hp⟩, dite_eq_right (by omega)]
    · rw [ite_eq_left (show 0 ≤ p ∧ p < min n (n - 1) by omega),
        ite_eq_left (show 0 ≤ p ∧ p < n by omega)]
      by_cases hp : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1
      · rw [dite_eq_left hp, dite_eq_left hp, BDRep.scaleLastRow_g_apply]
        by_cases hp2 : p + 2 = n
        · rw [ite_eq_left hp2, ite_eq_left ⟨by dsimp; omega, by dsimp; omega⟩]
        · rw [ite_eq_right hp2, ite_eq_right (by dsimp; omega)]
      · rw [dite_eq_right hp, dite_eq_right hp]; by_cases hp2 : p + 2 = n <;> simp [hp2]
  have hprod : ∀ b, 1 ≤ b → b ≤ n → lastDiag n c * rangeProdDesc 1 b B.lowerFactor =
      rangeProdDesc 1 b (B.scaleLastRow c).lowerFactor * lastDiag n c := by
    intro b hb1 hbn; induction hb1 with
    | refl => simp
    | @step d hd1 ih =>
      rw [rangeProdDesc_succ_right hd1, rangeProdDesc_succ_right hd1, ← Matrix.mul_assoc,
        hstep d hd1 (by omega), Matrix.mul_assoc, ih (by omega), Matrix.mul_assoc]
  have hD : lastDiag n c * B.diagFactor = (B.scaleLastRow c).diagFactor := by
    ext i j; rw [lastDiag_mul_apply, BDRep.diagFactor_def, BDRep.diagFactor_def,
      Matrix.rectDiagMatrix_apply, Matrix.rectDiagMatrix_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [dite_eq_left hij, dite_eq_left hij, BDRep.scaleLastRow_g_apply]
      by_cases hi : (i : ℕ) + 1 = n <;> simp [hi, i.2]
    · rw [dite_eq_right hij, dite_eq_right hij]; split_ifs <;> simp
  have hU : rangeProdAsc 1 m (B.scaleLastRow c).upperFactor = rangeProdAsc 1 m B.upperFactor := by
    refine rangeProdAsc_congr fun l hl1 _ ↦ ?_
    rw [BDRep.upperFactor_eq_biupp_zero _ hl1, BDRep.upperFactor_eq_biupp_zero B hl1,
      BDRep.scaleLastRow_gBar]
    refine biupp_congr_active (fun _ _ ↦ rfl) (fun p hp1 ↦ ?_)
    rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
    split_ifs with hp; · rw [BDRep.scaleLastRow_g_apply, ite_eq_right (by dsimp; omega)]
    · rfl
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · ext i; exact Fin.elim0 i
  · rw [BDRep.eval_def, hU, ← hD, ← Matrix.mul_assoc (rangeProdDesc 1 n _), ← hprod n hn le_rfl,
      BDRep.eval_def, Matrix.mul_assoc (lastDiag n c), Matrix.mul_assoc (lastDiag n c)]

/-- Nonnegativity preservation of `BDRep.scaleLastRow` for `0 ≤ c`. -/
theorem BDRep.scaleLastRow_isNonneg {n m : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {B : BDRep n m R} {c : R} (hc : 0 ≤ c) (hB : B.IsNonneg) :
    (B.scaleLastRow c).IsNonneg := by
  rw [BDRep.isNonneg_def] at hB ⊢; refine ⟨hB.1, fun i j ↦ ?_⟩
  rw [BDRep.scaleLastRow_g_apply]; split_ifs; exacts [mul_nonneg hc (hB.2 i j), hB.2 i j]
@[simp] theorem BDRep.scaleLastRow_isUnitNormalized {n m : ℕ} {R : Type*} [Zero R] [One R] [Mul R]
    (B : BDRep n m R) (c : R) : (B.scaleLastRow c).IsUnitNormalized ↔ B.IsUnitNormalized := Iff.rfl
end LastDiagAndHelpers

section UpdateDowndate

/-- Entrywise expansion of left-multiplication by `rectId t n R`. -/
theorem rectId_mul_apply_any {n t p : ℕ} {R : Type*} [NonAssocSemiring R]
    (N : Matrix (Fin n) (Fin p) R) (i : Fin t) (j : Fin p) :
    (rectId t n R * N) i j = if hi : (i : ℕ) < n then N ⟨i, hi⟩ j else 0 := by
  rw [Matrix.mul_apply]; by_cases hi : (i : ℕ) < n
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩ (fun k _ hk ↦ by
      rw [rectId_apply, ite_eq_right (fun e ↦ hk (Fin.ext e.symm)), zero_mul]) (by simp),
      rectId_apply, ite_eq_left rfl, one_mul]
  · rw [dite_eq_right hi]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [rectId_apply, ite_eq_right (by have := k.2; omega), zero_mul]

/-- Row updating: extends `B : BDRep n m R` to `t ≥ n` rows by attaching `(1, 0)` rows. -/
def BDRep.appendRows {n m : ℕ} {R : Type*} [Zero R] [One R] (B : BDRep n m R)
    (t : ℕ) (_hnt : n ≤ t) : BDRep t m R where
  gBar := of fun (i : Fin t) (j : Fin m) ↦ if h : (i : ℕ) < n then B.gBar ⟨i, h⟩ j else 1
  g := of fun (i : Fin t) (j : Fin m) ↦ if h : (i : ℕ) < n then B.g ⟨i, h⟩ j else 0

@[simp] theorem BDRep.appendRows_gBar_apply {n m : ℕ} {R : Type*} [Zero R] [One R]
    (B : BDRep n m R) (t : ℕ) (hnt : n ≤ t) (i : Fin t) (j : Fin m) :
    (B.appendRows t hnt).gBar i j = if h : (i : ℕ) < n then B.gBar ⟨i, h⟩ j else 1 := rfl

@[simp] theorem BDRep.appendRows_g_apply {n m : ℕ} {R : Type*} [Zero R] [One R]
    (B : BDRep n m R) (t : ℕ) (hnt : n ≤ t) (i : Fin t) (j : Fin m) :
    (B.appendRows t hnt).g i j = if h : (i : ℕ) < n then B.g ⟨i, h⟩ j else 0 := rfl

@[simp] theorem BDRep.appendRows_self {n m : ℕ} {R : Type*} [Zero R] [One R] (B : BDRep n m R) :
    B.appendRows n le_rfl = B := by ext i j <;> simp [i.2]

/-- Row updating evaluation identity: `(B.appendRows t hnt).eval = rectId t n R * B.eval`. -/
theorem BDRep.appendRows_eval {n m : ℕ} {R : Type*} [Semiring R] (B : BDRep n m R)
    (t : ℕ) (hnt : n ≤ t) : (B.appendRows t hnt).eval = rectId t n R * B.eval := by
  have hge : ∀ k, 1 ≤ k → n ≤ k → k < t → (B.appendRows t hnt).lowerFactor k = 1 := by
    intro k hk1 hnk _; rw [BDRep.lowerFactor_eq_bilow_zero _ hk1,
      ← bilow_of_le t (le_rfl : 0 ≤ 0) (fun _ ↦ (1 : R)) (fun _ ↦ (0 : R))]
    refine bilow_congr_active (fun p hp ↦ ?_) (fun p hp1 ↦ ?_)
    · rw [ite_eq_left ⟨Nat.zero_le _, hp⟩, ite_eq_right (by omega)]
      split_ifs with hp'; · rw [BDRep.appendRows_gBar_apply, dite_eq_right (by dsimp; omega)]
      · rfl
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_right (by omega)]
      split_ifs with hp'; · rw [BDRep.appendRows_g_apply, dite_eq_right (by dsimp; omega)]
      · rfl
  have hlt : ∀ k, 1 ≤ k → k < n →
      (B.appendRows t hnt).lowerFactor k * rectId t n R = rectId t n R * B.lowerFactor k := by
    intro k hk1 _; ext i j
    rw [mul_rectId_of_le hnt, Matrix.submatrix_apply, id_eq, rectId_mul_apply_any,
      BDRep.lowerFactor_eq_bilow_zero _ hk1, bilow_zero_self_apply]; dsimp only [Fin.val_castLE]
    by_cases hi : (i : ℕ) < n
    · rw [dite_eq_left hi, B.lowerFactor_eq_bilow_zero hk1, bilow_zero_self_apply]; dsimp only
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [ite_eq_left hij, ite_eq_left hij]; by_cases hi1 : (i : ℕ) + 1 < n
        · by_cases hmk : (i : ℕ) + 1 - k < m ∧ k ≤ (i : ℕ) + 1
          · rw [dite_eq_left ⟨by omega, hmk⟩, dite_eq_left ⟨hi1, hmk⟩,
              BDRep.appendRows_gBar_apply, dite_eq_left hi1]
          · rw [dite_eq_right (fun h ↦ hmk h.2), dite_eq_right (fun h ↦ hmk h.2)]
        · rw [dite_eq_right (fun h : (i : ℕ) + 1 < n ∧ _ ↦ hi1 h.1)]; split_ifs with hp
          · rw [BDRep.appendRows_gBar_apply, dite_eq_right hi1]
          · rfl
      · rw [ite_eq_right hij, ite_eq_right hij]; by_cases hs : (i : ℕ) = (j : ℕ) + 1
        · have hj1 : (j : ℕ) + 1 < n := hs ▸ hi; rw [ite_eq_left hs, ite_eq_left hs]
          by_cases hmk : (j : ℕ) + 1 - k < m ∧ k ≤ (j : ℕ) + 1
          · rw [dite_eq_left ⟨by omega, hmk⟩, dite_eq_left ⟨hj1, hmk⟩,
              BDRep.appendRows_g_apply, dite_eq_left hj1]
          · rw [dite_eq_right (fun h ↦ hmk h.2), dite_eq_right (fun h ↦ hmk h.2)]
        · rw [ite_eq_right hs, ite_eq_right hs]
    · rw [dite_eq_right hi, ite_eq_right (by have := j.2; omega)]
      split_ifs with hs hp; · rw [BDRep.appendRows_g_apply, dite_eq_right (by dsimp; omega)]
      all_goals rfl
  have hD : (B.appendRows t hnt).diagFactor = rectId t n R * B.diagFactor := by
    ext i j; rw [BDRep.diagFactor_def, BDRep.diagFactor_def, Matrix.rectDiagMatrix_apply,
      rectId_mul_apply_any]
    by_cases hi : (i : ℕ) < n
    · rw [dite_eq_left hi, Matrix.rectDiagMatrix_apply]; dsimp only
      by_cases hij : (i : ℕ) = (j : ℕ) <;>
        [rw [dite_eq_left hij, dite_eq_left hij, BDRep.appendRows_g_apply, dite_eq_left hi];
          rw [dite_eq_right hij, dite_eq_right hij]]
    · rw [dite_eq_right hi]; by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [dite_eq_left hij, BDRep.appendRows_g_apply, dite_eq_right hi]
      · exact dite_eq_right hij
  have hU : rangeProdAsc 1 m (B.appendRows t hnt).upperFactor = rangeProdAsc 1 m B.upperFactor := by
    refine rangeProdAsc_congr fun l hl1 _ ↦ ?_
    rw [BDRep.upperFactor_eq_biupp_zero _ hl1, BDRep.upperFactor_eq_biupp_zero B hl1]
    refine biupp_congr_active (fun p hp ↦ ?_) (fun p hp1 ↦ ?_)
    · rw [ite_eq_left ⟨Nat.zero_le _, hp⟩, ite_eq_left ⟨Nat.zero_le _, hp⟩]
      by_cases hr : p + 1 - l < n
      · by_cases hm1 : p + 1 < m ∧ l ≤ p + 1
        · rw [dite_eq_left ⟨by omega, hm1⟩, dite_eq_left ⟨hr, hm1⟩,
            BDRep.appendRows_gBar_apply, dite_eq_left hr]
        · rw [dite_eq_right (fun h ↦ hm1 h.2), dite_eq_right (fun h ↦ hm1 h.2)]
      · rw [dite_eq_right (fun h : p + 1 - l < n ∧ _ ↦ hr h.1)]; split_ifs with hp'
        · rw [BDRep.appendRows_gBar_apply, dite_eq_right hr]
        · rfl
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
      by_cases hr : p + 1 - l < n
      · by_cases hm1 : l ≤ p + 1
        · rw [dite_eq_left ⟨by omega, hp1, hm1⟩, dite_eq_left ⟨hr, hp1, hm1⟩,
            BDRep.appendRows_g_apply, dite_eq_left hr]
        · rw [dite_eq_right (fun h ↦ hm1 h.2.2), dite_eq_right (fun h ↦ hm1 h.2.2)]
      · rw [dite_eq_right (fun h : p + 1 - l < n ∧ _ ↦ hr h.1)]; split_ifs with hp'
        · rw [BDRep.appendRows_g_apply, dite_eq_right hr]
        · rfl
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · have hzero : ∀ {q : ℕ} (M : Matrix (Fin 0) (Fin q) R), rectId t 0 R * M = 0 := by
      intro q M; ext i j; rw [rectId_mul_apply_any]; simp
    rw [BDRep.eval_def, hD, hzero, Matrix.mul_zero, Matrix.zero_mul, hzero]
  · have htop : rangeProdDesc n t (B.appendRows t hnt).lowerFactor = 1 := by
      rw [rangeProdDesc_congr (g := fun _ ↦ 1) (fun k hnk hkt ↦ hge k (by omega) hnk hkt),
        rangeProdDesc_one]
    have hprod : ∀ b, 1 ≤ b → b ≤ n →
        rangeProdDesc 1 b (B.appendRows t hnt).lowerFactor * rectId t n R =
          rectId t n R * rangeProdDesc 1 b B.lowerFactor := by
      intro b hb1 hbn; induction hb1 with
      | refl => simp
      | @step d hd1 ih =>
        rw [rangeProdDesc_succ_right hd1, rangeProdDesc_succ_right hd1, Matrix.mul_assoc,
          ih (by omega), ← Matrix.mul_assoc, hlt d hd1 (by omega), Matrix.mul_assoc]
    rw [BDRep.eval_def, ← rangeProdDesc_mul_rangeProdDesc hn hnt (B.appendRows t hnt).lowerFactor,
      htop, Matrix.one_mul, hD, hU, ← Matrix.mul_assoc (rangeProdDesc 1 n _), hprod n hn le_rfl,
      BDRep.eval_def, Matrix.mul_assoc (rectId t n R), Matrix.mul_assoc (rectId t n R)]

/-- Nonnegativity preservation of `BDRep.appendRows`. -/
theorem BDRep.appendRows_isNonneg {n m : ℕ} {R : Type*} [Zero R] [One R] [Preorder R]
    [ZeroLEOneClass R] {B : BDRep n m R} (t : ℕ) (hnt : n ≤ t) (hB : B.IsNonneg) :
    (B.appendRows t hnt).IsNonneg := by
  rw [BDRep.isNonneg_def] at hB ⊢; refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · rw [BDRep.appendRows_gBar_apply]; split_ifs with h; exacts [hB.1 ⟨i, h⟩ j hij, zero_le_one]
  · rw [BDRep.appendRows_g_apply]; split_ifs with h; exacts [hB.2 ⟨i, h⟩ j, le_rfl]

/-- Unit-normalization preservation of `BDRep.appendRows`. -/
theorem BDRep.appendRows_isUnitNormalized {n m : ℕ} {R : Type*} [Zero R] [One R]
    {B : BDRep n m R} (t : ℕ) (hnt : n ≤ t) (hB : B.IsUnitNormalized) :
    (B.appendRows t hnt).IsUnitNormalized := by
  rw [BDRep.isUnitNormalized_def] at hB ⊢; intro i j hij; rw [BDRep.appendRows_gBar_apply]
  split_ifs with h; exacts [hB ⟨i, h⟩ j hij, Or.inr rfl]

/-- Leading-submatrix commutation for lower-triangular matrices. -/
theorem rectId_mul_of_lowerTriangular {t n : ℕ} {R : Type*} [NonAssocSemiring R] (htn : t ≤ n)
    {L : Matrix (Fin n) (Fin n) R} (hL : ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → L i j = 0) :
    rectId t n R * L = L.submatrix (Fin.castLE htn) (Fin.castLE htn) * rectId t n R := by
  ext i j; rw [rectId_mul_of_le htn, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
  by_cases hj : (j : ℕ) < t
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk ↦ by
      rw [rectId_apply, ite_eq_right (fun e ↦ hk (Fin.ext e)), mul_zero]) (by simp),
      rectId_apply, ite_eq_left rfl, mul_one, Matrix.submatrix_apply]; rfl
  · rw [hL (Fin.castLE htn i) j (by dsimp; omega)]
    exact (Finset.sum_eq_zero fun k _ ↦ by
      rw [rectId_apply, ite_eq_right (by have := k.2; omega), mul_zero]).symm

/-- Descending product commutation for lower-triangular matrices. -/
theorem rectId_mul_rangeProdDesc_of_lowerTriangular {t n : ℕ} {R : Type*} [Semiring R]
    (htn : t ≤ n) (a b : ℕ) (F : ℕ → Matrix (Fin n) (Fin n) R)
    (hF : ∀ k, a ≤ k → k < b → ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → F k i j = 0) :
    rectId t n R * rangeProdDesc a b F =
      rangeProdDesc a b (fun k ↦ (F k).submatrix (Fin.castLE htn) (Fin.castLE htn)) *
        rectId t n R := by
  rcases le_or_gt a b with hab | hba
  · induction hab with
    | refl => simp
    | @step d had ih =>
      have had' : a ≤ d := had
      rw [rangeProdDesc_succ_right had', rangeProdDesc_succ_right had', ← Matrix.mul_assoc,
        rectId_mul_of_lowerTriangular htn (hF d had' (Nat.lt_succ_self d)), Matrix.mul_assoc,
        ih (fun k hk1 hk2 ↦ hF k hk1 (Nat.lt_succ_of_lt hk2)), Matrix.mul_assoc]
  · simp [hba.le]

/-- Row downdating: extracts the representation of the top `t ≤ n` rows $I_{t, n} A$. -/
def BDRep.takeRows {n m : ℕ} {R : Type*} [CommMonoid R] (B : BDRep n m R)
    (t : ℕ) (htn : t ≤ n) : BDRep t m R where
  gBar := of fun (i : Fin t) (j : Fin m) ↦ B.gBar ⟨i, Nat.lt_of_lt_of_le i.2 htn⟩ j
  g := of fun (i : Fin t) (j : Fin m) ↦
    if hlt : t < n ∧ (i : ℕ) + 1 = t ∧ (j : ℕ) < t then
      B.g ⟨i, Nat.lt_of_lt_of_le i.2 htn⟩ j *
        ∏ r : Fin ((j : ℕ) + 1), B.gBar ⟨t, hlt.1⟩ ⟨r, Nat.lt_of_lt_of_le r.2 j.2⟩
    else B.g ⟨i, Nat.lt_of_lt_of_le i.2 htn⟩ j

@[simp] theorem BDRep.takeRows_gBar_apply {n m : ℕ} {R : Type*} [CommMonoid R] (B : BDRep n m R)
    (t : ℕ) (htn : t ≤ n) (i : Fin t) (j : Fin m) :
    (B.takeRows t htn).gBar i j = B.gBar ⟨i, Nat.lt_of_lt_of_le i.2 htn⟩ j := rfl
@[simp] theorem BDRep.takeRows_g_apply {n m : ℕ} {R : Type*} [CommMonoid R] (B : BDRep n m R)
    (t : ℕ) (htn : t ≤ n) (i : Fin t) (j : Fin m) :
    (B.takeRows t htn).g i j = if hlt : t < n ∧ (i : ℕ) + 1 = t ∧ (j : ℕ) < t then
      B.g ⟨i, Nat.lt_of_lt_of_le i.2 htn⟩ j *
        ∏ r : Fin ((j : ℕ) + 1), B.gBar ⟨t, hlt.1⟩ ⟨r, Nat.lt_of_lt_of_le r.2 j.2⟩
      else B.g ⟨i, Nat.lt_of_lt_of_le i.2 htn⟩ j := rfl
@[simp] theorem BDRep.takeRows_self {n m : ℕ} {R : Type*} [CommMonoid R] (B : BDRep n m R) :
    B.takeRows n le_rfl = B := by
  ext i j; · rfl
  rw [BDRep.takeRows_g_apply, dite_eq_right (fun h ↦ lt_irrefl n h.1)]
private def takeRowsScale {n m : ℕ} {R : Type*} [CommMonoid R] (B : BDRep n m R)
    (t : ℕ) (ht : t < n) (r : ℕ) : R :=
  ∏ s ∈ Finset.range r, if hs : s < m then B.gBar ⟨t, ht⟩ ⟨s, hs⟩ else 1
private lemma takeRowsScale_succ {n m : ℕ} {R : Type*} [CommMonoid R] (B : BDRep n m R)
    (t : ℕ) (ht : t < n) (r : ℕ) : takeRowsScale B t ht (r + 1) =
      takeRowsScale B t ht r * if hs : r < m then B.gBar ⟨t, ht⟩ ⟨r, hs⟩ else 1 := by
  simp [takeRowsScale, Finset.prod_range_succ]
private lemma takeRowsScale_eq_fin_prod {n m : ℕ} {R : Type*} [CommMonoid R] (B : BDRep n m R)
    (t : ℕ) (ht : t < n) {k : ℕ} (hk : k ≤ m) :
    takeRowsScale B t ht k = ∏ r : Fin k, B.gBar ⟨t, ht⟩ ⟨r, Nat.lt_of_lt_of_le r.2 hk⟩ := by
  induction k with
  | zero => simp [takeRowsScale]
  | succ k ih =>
    rw [takeRowsScale_succ, Fin.prod_univ_castSucc, ih (by omega), dite_eq_left (by omega)]; rfl

/-- Row downdating evaluation identity: `(B.takeRows t htn).eval = rectId t n R * B.eval`. -/
theorem BDRep.takeRows_eval {n m : ℕ} {R : Type*} [CommSemiring R] (B : BDRep n m R)
    (t : ℕ) (htn : t ≤ n) : (B.takeRows t htn).eval = rectId t n R * B.eval := by
  rcases eq_or_lt_of_le htn with rfl | ht
  · rw [BDRep.takeRows_self, rectId_self, Matrix.one_mul]
  rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
  · ext i; exact Fin.elim0 i
  let B' := B.takeRows t htn
  let subL : ℕ → Matrix (Fin t) (Fin t) R :=
    fun k ↦ (B.lowerFactor k).submatrix (Fin.castLE htn) (Fin.castLE htn)
  have hL_tri : ∀ k : ℕ, ∀ i j : Fin n, (i : ℕ) < (j : ℕ) → B.lowerFactor k i j = 0 := fun k i j _ ↦
    BDRep.lowerFactor_def B k ▸ isLowerBidiagonal_bilow _ _ _ _ _ i j ⟨by omega, by omega⟩
  have hsub_gt : ∀ k, t < k → subL k = 1 := fun k _ ↦ by
    dsimp [subL]; rw [BDRep.lowerFactor_def, submatrix_castLE_bilow]
    exact bilow_of_dim_le (by omega) _ _ _
  have hsub_eq : subL t = lastDiag t (takeRowsScale B t ht 1) := by
    dsimp [subL]; rw [BDRep.lowerFactor_eq_bilow_zero B ht0, submatrix_castLE_bilow]
    have hc1 : takeRowsScale B t ht 1 = if hs : 0 < m then B.gBar ⟨t, ht⟩ ⟨0, hs⟩ else 1 := by
      simp [takeRowsScale]
    rw [hc1, ← bilow_pred_self_eq_lastDiag t
      (fun _ ↦ if hs : 0 < m then B.gBar ⟨t, ht⟩ ⟨0, hs⟩ else 1) (fun _ ↦ 0)]
    refine bilow_congr_active (fun p hp ↦ ?_) (fun p hp1 ↦ ?_)
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩]; by_cases hlast : p = t - 1
      · subst hlast; rw [ite_eq_left ⟨le_rfl, hp⟩]; by_cases hm0 : 0 < m
        · rw [dite_eq_left ⟨by omega, by omega, by omega⟩, dite_eq_left hm0]
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        · rw [dite_eq_right (by omega), dite_eq_right hm0]
      · rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_right (by omega), dite_eq_right (by omega)]
  have hstep : ∀ k, 1 ≤ k → k < t → lastDiag t (takeRowsScale B t ht (t - k)) * subL k =
      B'.lowerFactor k * lastDiag t (takeRowsScale B t ht (t - k + 1)) := by
    intro k hk1 hkt; dsimp [subL]
    rw [B.lowerFactor_eq_bilow_zero hk1, submatrix_castLE_bilow, lastDiag_mul_bilow,
      BDRep.lowerFactor_eq_bilow_zero B' hk1]; congr 1
    · refine bilow_congr_active (fun p hp ↦ ?_) (fun p hp1 ↦ ?_)
      · by_cases hp_last : p < t - 1
        · rw [ite_eq_left (show 0 ≤ p ∧ p < min n (t - 1) by omega),
            ite_eq_left ⟨Nat.zero_le _, hp⟩]
          by_cases hmk : p + 1 - k < m ∧ k ≤ p + 1
          · rw [dite_eq_left ⟨by omega, hmk⟩, dite_eq_left ⟨by omega, hmk⟩]; rfl
          · rw [dite_eq_right (fun h ↦ hmk h.2), dite_eq_right (fun h ↦ hmk h.2)]
        · rw [ite_eq_right (show ¬ (0 ≤ p ∧ p < min n (t - 1)) by omega),
            ite_eq_left ⟨Nat.zero_le _, hp⟩, dite_eq_right (by omega)]
      · rw [ite_eq_left (show 0 ≤ p ∧ p < min n (t - 1) by omega),
          ite_eq_left (show 0 ≤ p ∧ p < t by omega)]
        by_cases hmk : p + 1 - k < m ∧ k ≤ p + 1
        · have hpn : p + 1 < n ∧ (p + 1 - k < m ∧ k ≤ p + 1) := ⟨by omega, hmk⟩
          have hpt : p + 1 < t ∧ (p + 1 - k < m ∧ k ≤ p + 1) := ⟨hp1, hmk⟩
          rw [dite_eq_left hpn, dite_eq_left hpt]
          change (if p + 2 = t then _ else _) = (B.takeRows t htn).g _ _
          by_cases hp2 : p + 2 = t
          · rw [ite_eq_left hp2, BDRep.takeRows_g_apply,
              dite_eq_left ⟨ht, by dsimp; omega, by dsimp; omega⟩, mul_comm,
              show t - k = (p + 1 - k) + 1 by omega, takeRowsScale_eq_fin_prod B t ht (by omega)]
          · rw [ite_eq_right hp2, BDRep.takeRows_g_apply, dite_eq_right (by dsimp; omega)]
        · rw [dite_eq_right (fun h : p + 1 < n ∧ _ ↦ hmk h.2),
            dite_eq_right (fun h : p + 1 < t ∧ _ ↦ hmk h.2)]
          by_cases hp2 : p + 2 = t <;> simp [hp2]
    · congr 1; rw [takeRowsScale_succ, ite_eq_left ⟨Nat.zero_le _, by omega⟩]; congr 1
      by_cases hmk : t - k < m
      · rw [dite_eq_left ⟨by omega, by omega, by omega⟩, dite_eq_left hmk]
        congr 1 <;> exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right (by omega), dite_eq_right hmk]
  have hprod : ∀ b, 1 ≤ b → b ≤ t →
      lastDiag t (takeRowsScale B t ht (t + 1 - b)) * rangeProdDesc 1 b subL =
        rangeProdDesc 1 b B'.lowerFactor * lastDiag t (takeRowsScale B t ht t) := by
    intro b hb1 hbt; induction hb1 with
    | refl => simp
    | @step d hd1 ih =>
      rw [show t + 1 - (d + 1) = t - d by omega, rangeProdDesc_succ_right hd1,
        rangeProdDesc_succ_right hd1, ← Matrix.mul_assoc, hstep d hd1 (by omega),
        show t - d + 1 = t + 1 - d by omega, Matrix.mul_assoc, ih (by omega), Matrix.mul_assoc]
  have hL_all : rangeProdDesc 1 n subL =
      rangeProdDesc 1 t B'.lowerFactor * lastDiag t (takeRowsScale B t ht t) := by
    have htop : rangeProdDesc (t + 1) n subL = 1 := by
      rw [rangeProdDesc_congr (g := fun _ ↦ 1) (fun k hk _ ↦ hsub_gt k (by omega)),
        rangeProdDesc_one]
    rw [← rangeProdDesc_mul_rangeProdDesc (show 1 ≤ t + 1 by omega) (by omega) subL, htop,
      Matrix.one_mul, rangeProdDesc_succ_right ht0, hsub_eq]
    simpa [Nat.add_sub_cancel_left] using hprod t ht0 le_rfl
  have hD : lastDiag t (takeRowsScale B t ht t) * (rectId t n R * B.diagFactor) =
      B'.diagFactor := by
    ext i j; rw [lastDiag_mul_apply, rectId_mul_of_le htn, Matrix.submatrix_apply, id_eq,
      BDRep.diagFactor_def, BDRep.diagFactor_def, Matrix.rectDiagMatrix_apply,
      Matrix.rectDiagMatrix_apply]
    dsimp only [Fin.val_castLE]; by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [dite_eq_left hij, dite_eq_left hij]
      change (if (i : ℕ) + 1 = t then _ * _ else _) = (B.takeRows t htn).g _ _
      rw [BDRep.takeRows_g_apply]; by_cases hi : (i : ℕ) + 1 = t
      · rw [ite_eq_left hi, dite_eq_left ⟨ht, hi, by dsimp; omega⟩, mul_comm,
          takeRowsScale_eq_fin_prod B t ht (by have := j.2; omega)]; dsimp only; congr 1
        exact Finset.prod_nbij (fun (r : Fin t) ↦ (⟨r, by omega⟩ : Fin ((i : ℕ) + 1)))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ e ↦ Fin.ext (Fin.mk.inj e))
          (fun s _ ↦ ⟨⟨s, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
      · rw [ite_eq_right hi, dite_eq_right (fun h ↦ hi h.2.1)]
    · rw [dite_eq_right hij, dite_eq_right hij]; split_ifs <;> simp
  have hU_step : ∀ {K l : ℕ}, 1 ≤ l → l < m → K ≤ t + l - 1 →
      ∀ M : Matrix (Fin t) (Fin m) R, (∀ i (j : Fin m), K ≤ (j : ℕ) → M i j = 0) →
        M * B'.upperFactor l = M * B.upperFactor l ∧
          ∀ i (j : Fin m), K + 1 ≤ (j : ℕ) → (M * B.upperFactor l) i j = 0 := by
    intro K l hl1 _ hKt M hM; refine ⟨?_, fun i j hjK ↦ ?_⟩
    · ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hsK : K ≤ (s : ℕ)
      · rw [hM i s hsK, zero_mul, zero_mul]
      · congr 1; rw [BDRep.upperFactor_eq_biupp_zero B' hl1, BDRep.upperFactor_eq_biupp_zero B hl1,
          biupp_zero_self_apply, biupp_zero_self_apply]
        by_cases hsj : (s : ℕ) = (j : ℕ)
        · rw [ite_eq_left hsj, ite_eq_left hsj]; by_cases hm1 : (s : ℕ) + 1 < m ∧ l ≤ (s : ℕ) + 1
          · rw [dite_eq_left ⟨by omega, hm1⟩, dite_eq_left ⟨by omega, hm1⟩]; rfl
          · rw [dite_eq_right (fun h ↦ hm1 h.2), dite_eq_right (fun h ↦ hm1 h.2)]
        · rw [ite_eq_right hsj, ite_eq_right hsj]; by_cases hs1 : (j : ℕ) = (s : ℕ) + 1
          · rw [ite_eq_left hs1, ite_eq_left hs1]; by_cases hl_le : l ≤ (s : ℕ) + 1
            · rw [dite_eq_left ⟨by omega, hs1 ▸ j.2, hl_le⟩,
                dite_eq_left ⟨by omega, hs1 ▸ j.2, hl_le⟩]
              change (B.takeRows t htn).g _ _ = _
              rw [BDRep.takeRows_g_apply, dite_eq_right (by dsimp; omega)]
            · rw [dite_eq_right (fun h ↦ hl_le h.2.2), dite_eq_right (fun h ↦ hl_le h.2.2)]
          · rw [ite_eq_right hs1, ite_eq_right hs1]
    · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hsK : K ≤ (s : ℕ)
      · rw [hM i s hsK, zero_mul]
      · rw [BDRep.upperFactor_def, isUpperBidiagonal_biupp _ _ _ _ _ s j ⟨by omega, by omega⟩,
          mul_zero]
  let M₀ := rangeProdDesc 1 t B'.lowerFactor * B'.diagFactor
  have hU_prod : ∀ b, 1 ≤ b → b ≤ m →
      M₀ * rangeProdAsc 1 b B'.upperFactor = M₀ * rangeProdAsc 1 b B.upperFactor ∧
        ∀ i (j : Fin m), t + b - 1 ≤ (j : ℕ) → (M₀ * rangeProdAsc 1 b B.upperFactor) i j = 0 := by
    intro b hb1 hbm; induction hb1 with
    | refl =>
      refine ⟨by simp, fun i j hj ↦ ?_⟩
      rw [rangeProdAsc_of_le le_rfl, Matrix.mul_one]; dsimp only [M₀]
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [BDRep.diagFactor_def, Matrix.rectDiagMatrix_apply,
        dite_eq_right (by have := s.2; omega), mul_zero]
    | @step d hd1 ih =>
      obtain ⟨heq_d, hsupp_d⟩ := ih (by omega)
      obtain ⟨hstep_eq, hstep_supp⟩ := hU_step hd1 (by omega) le_rfl _ hsupp_d
      refine ⟨?_, fun i j hj ↦ ?_⟩
      · rw [rangeProdAsc_succ_right hd1, rangeProdAsc_succ_right hd1, ← Matrix.mul_assoc,
          heq_d, hstep_eq, Matrix.mul_assoc]
      · rw [rangeProdAsc_succ_right hd1, ← Matrix.mul_assoc]; exact hstep_supp i j (by omega)
  have hU_eq : M₀ * rangeProdAsc 1 m B'.upperFactor = M₀ * rangeProdAsc 1 m B.upperFactor := by
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0; · simp
    exact (hU_prod m hm0 le_rfl).1
  dsimp only [M₀] at hU_eq
  rw [BDRep.eval_def, hU_eq, ← hD, ← Matrix.mul_assoc (rangeProdDesc 1 t B'.lowerFactor), ← hL_all,
    ← Matrix.mul_assoc (rangeProdDesc 1 n subL),
    ← rectId_mul_rangeProdDesc_of_lowerTriangular htn 1 n B.lowerFactor (fun k _ _ ↦ hL_tri k),
    BDRep.eval_def, Matrix.mul_assoc (rectId t n R), Matrix.mul_assoc (rectId t n R)]

/-- Nonnegativity preservation of `BDRep.takeRows`. -/
theorem BDRep.takeRows_isNonneg {n m : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {B : BDRep n m R} (t : ℕ) (htn : t ≤ n) (hB : B.IsNonneg) :
    (B.takeRows t htn).IsNonneg := by
  rw [BDRep.isNonneg_def] at hB ⊢
  refine ⟨fun i j hij ↦ hB.1 ⟨i, Nat.lt_of_lt_of_le i.2 htn⟩ j hij, fun i j ↦ ?_⟩
  rw [BDRep.takeRows_g_apply]; split_ifs with hlt
  · exact mul_nonneg (hB.2 _ j) (Finset.prod_nonneg fun r _ ↦
      hB.1 ⟨t, hlt.1⟩ ⟨r, Nat.lt_of_lt_of_le r.2 j.2⟩ (by dsimp; omega))
  · exact hB.2 _ j

/-- Unit-normalization preservation of `BDRep.takeRows`. -/
theorem BDRep.takeRows_isUnitNormalized {n m : ℕ} {R : Type*} [Zero R] [CommMonoid R]
    {B : BDRep n m R} (t : ℕ) (htn : t ≤ n) (hB : B.IsUnitNormalized) :
    (B.takeRows t htn).IsUnitNormalized := by
  rw [BDRep.isUnitNormalized_def] at hB ⊢
  exact fun i j hij ↦ hB ⟨i, Nat.lt_of_lt_of_le i.2 htn⟩ j hij

/-- Unified row resizing dispatching to `takeRows` (`t ≤ n`) or `appendRows` (`n < t`). -/
def BDRep.resizeRows {n m : ℕ} {R : Type*} [Zero R] [CommMonoid R] (B : BDRep n m R)
    (t : ℕ) : BDRep t m R :=
  if htn : t ≤ n then B.takeRows t htn else B.appendRows t (Nat.le_of_not_ge htn)
/-- For `t ≤ n`, `resizeRows` agrees with `takeRows`. -/
theorem BDRep.resizeRows_of_le {n m : ℕ} {R : Type*} [Zero R] [CommMonoid R] (B : BDRep n m R)
    {t : ℕ} (htn : t ≤ n) : B.resizeRows t = B.takeRows t htn := dite_eq_left htn
/-- For `n ≤ t`, `resizeRows` agrees with `appendRows`. -/
theorem BDRep.resizeRows_of_ge {n m : ℕ} {R : Type*} [Zero R] [CommMonoid R] (B : BDRep n m R)
    {t : ℕ} (hnt : n ≤ t) : B.resizeRows t = B.appendRows t hnt := by
  rcases eq_or_lt_of_le hnt with rfl | hlt
  · rw [BDRep.resizeRows, dite_eq_left le_rfl, BDRep.takeRows_self, BDRep.appendRows_self]
  · exact dite_eq_right (by omega)
@[simp] theorem BDRep.resizeRows_eval {n m : ℕ} {R : Type*} [CommSemiring R] (B : BDRep n m R)
    (t : ℕ) : (B.resizeRows t).eval = rectId t n R * B.eval := by
  rw [BDRep.resizeRows]; split_ifs with htn
  exacts [B.takeRows_eval t htn, B.appendRows_eval t (Nat.le_of_not_ge htn)]
/-- Nonnegativity preservation of `BDRep.resizeRows`. -/
theorem BDRep.resizeRows_isNonneg {n m : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {B : BDRep n m R} (t : ℕ) (hB : B.IsNonneg) : (B.resizeRows t).IsNonneg := by
  rw [BDRep.resizeRows]; split_ifs with htn
  exacts [B.takeRows_isNonneg t htn hB, B.appendRows_isNonneg t (Nat.le_of_not_ge htn) hB]
/-- Unit-normalization preservation of `BDRep.resizeRows`. -/
theorem BDRep.resizeRows_isUnitNormalized {n m : ℕ} {R : Type*} [Zero R] [CommMonoid R]
    {B : BDRep n m R} (t : ℕ) (hB : B.IsUnitNormalized) : (B.resizeRows t).IsUnitNormalized := by
  rw [BDRep.resizeRows]; split_ifs with htn
  exacts [B.takeRows_isUnitNormalized t htn hB,
    B.appendRows_isUnitNormalized t (Nat.le_of_not_ge htn) hB]

/-- Column updating via `BDRep.transpose` and `appendRows`. -/
def BDRep.appendCols {n m : ℕ} {R : Type*} [Zero R] [One R] (B : BDRep n m R)
    (t : ℕ) (hmt : m ≤ t) : BDRep n t R := (B.transpose.appendRows t hmt).transpose
/-- Column downdating via `BDRep.transpose` and `takeRows`. -/
def BDRep.takeCols {n m : ℕ} {R : Type*} [CommMonoid R] (B : BDRep n m R)
    (t : ℕ) (htm : t ≤ m) : BDRep n t R := (B.transpose.takeRows t htm).transpose
/-- Unified column resizing via `BDRep.transpose` and `resizeRows`. -/
def BDRep.resizeCols {n m : ℕ} {R : Type*} [Zero R] [CommMonoid R] (B : BDRep n m R)
    (t : ℕ) : BDRep n t R := (B.transpose.resizeRows t).transpose
@[simp] theorem BDRep.appendCols_eval {n m : ℕ} {R : Type*} [CommSemiring R] (B : BDRep n m R)
    (t : ℕ) (hmt : m ≤ t) : (B.appendCols t hmt).eval = B.eval * rectId m t R := by
  rw [BDRep.appendCols, BDRep.transpose_eval, BDRep.appendRows_eval, BDRep.transpose_eval,
    Matrix.transpose_mul, Matrix.transpose_transpose, rectId_transpose]
@[simp] theorem BDRep.takeCols_eval {n m : ℕ} {R : Type*} [CommSemiring R] (B : BDRep n m R)
    (t : ℕ) (htm : t ≤ m) : (B.takeCols t htm).eval = B.eval * rectId m t R := by
  rw [BDRep.takeCols, BDRep.transpose_eval, BDRep.takeRows_eval, BDRep.transpose_eval,
    Matrix.transpose_mul, Matrix.transpose_transpose, rectId_transpose]
@[simp] theorem BDRep.resizeCols_eval {n m : ℕ} {R : Type*} [CommSemiring R] (B : BDRep n m R)
    (t : ℕ) : (B.resizeCols t).eval = B.eval * rectId m t R := by
  rw [BDRep.resizeCols, BDRep.transpose_eval, BDRep.resizeRows_eval, BDRep.transpose_eval,
    Matrix.transpose_mul, Matrix.transpose_transpose, rectId_transpose]
/-- Nonnegativity preservation of `BDRep.appendCols`. -/
theorem BDRep.appendCols_isNonneg {n m : ℕ} {R : Type*} [Zero R] [One R] [Preorder R]
    [ZeroLEOneClass R] {B : BDRep n m R} (t : ℕ) (hmt : m ≤ t) (hB : B.IsNonneg) :
    (B.appendCols t hmt).IsNonneg :=
  BDRep.isNonneg_transpose_iff.mpr
    (B.transpose.appendRows_isNonneg t hmt (BDRep.isNonneg_transpose_iff.mpr hB))
/-- Nonnegativity preservation of `BDRep.takeCols`. -/
theorem BDRep.takeCols_isNonneg {n m : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {B : BDRep n m R} (t : ℕ) (htm : t ≤ m) (hB : B.IsNonneg) :
    (B.takeCols t htm).IsNonneg :=
  BDRep.isNonneg_transpose_iff.mpr
    (B.transpose.takeRows_isNonneg t htm (BDRep.isNonneg_transpose_iff.mpr hB))
/-- Nonnegativity preservation of `BDRep.resizeCols`. -/
theorem BDRep.resizeCols_isNonneg {n m : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {B : BDRep n m R} (t : ℕ) (hB : B.IsNonneg) : (B.resizeCols t).IsNonneg :=
  BDRep.isNonneg_transpose_iff.mpr
    (B.transpose.resizeRows_isNonneg t (BDRep.isNonneg_transpose_iff.mpr hB))
/-- Unit-normalization preservation of `BDRep.appendCols`. -/
theorem BDRep.appendCols_isUnitNormalized {n m : ℕ} {R : Type*} [Zero R] [One R]
    {B : BDRep n m R} (t : ℕ) (hmt : m ≤ t) (hB : B.IsUnitNormalized) :
    (B.appendCols t hmt).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (B.transpose.appendRows_isUnitNormalized t hmt (BDRep.isUnitNormalized_transpose_iff.mpr hB))
/-- Unit-normalization preservation of `BDRep.takeCols`. -/
theorem BDRep.takeCols_isUnitNormalized {n m : ℕ} {R : Type*} [Zero R] [CommMonoid R]
    {B : BDRep n m R} (t : ℕ) (htm : t ≤ m) (hB : B.IsUnitNormalized) :
    (B.takeCols t htm).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (B.transpose.takeRows_isUnitNormalized t htm (BDRep.isUnitNormalized_transpose_iff.mpr hB))
/-- Unit-normalization preservation of `BDRep.resizeCols`. -/
theorem BDRep.resizeCols_isUnitNormalized {n m : ℕ} {R : Type*} [Zero R] [CommMonoid R]
    {B : BDRep n m R} (t : ℕ) (hB : B.IsUnitNormalized) : (B.resizeCols t).IsUnitNormalized :=
  BDRep.isUnitNormalized_transpose_iff.mpr
    (B.transpose.resizeRows_isUnitNormalized t (BDRep.isUnitNormalized_transpose_iff.mpr hB))
end UpdateDowndate

end Papers.arxiv_2510_10502
