module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiao, "Remark on a determinant
   involving prime numbers", arXiv:2512.20684 (v1), https://arxiv.org/abs/2512.20684v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Determinant of the All-Ones Plus Diagonal Matrix

This module formalizes the general determinant identity and two-step elementary row/column
reduction from Huan Xiao, *Remark on a determinant involving prime numbers*
(`arXiv:2512.20684v1`).

## Main declarations

* `Papers.arxiv_2512_20684.onesAddDiag`: the `n × n` matrix with `1 + a i` on the diagonal and
  `1` off the diagonal.
* `Papers.arxiv_2512_20684.rowReducedOnesAddDiag`: the matrix obtained after subtracting the
  first row from all subsequent rows.
* `Papers.arxiv_2512_20684.colReducedOnesAddDiag`: the upper-triangular matrix obtained after
  adding `(a 0 / a i) • col i` to the first column for all `i > 0`.
* `Papers.arxiv_2512_20684.det_onesAddDiag_eq_det_rowReduced`,
  `Papers.arxiv_2512_20684.det_rowReduced_eq_det_colReduced`,
  `Papers.arxiv_2512_20684.det_colReducedOnesAddDiag`: the two elementary transformation steps
  and upper-triangular determinant evaluation from the proof of the Proposition.
* `Papers.arxiv_2512_20684.det_onesAddDiag_eq_one_add_sum_inv_mul_prod`: the main Proposition,
  showing `det (onesAddDiag a) = (1 + ∑ k, (a k)⁻¹) * ∏ k, a k` over any field `K` whenever
  `∏ k, a k ≠ 0`.
* `Papers.arxiv_2512_20684.det_onesAddDiag_commRing`: division-free extension over any
  commutative ring `R`, showing `det (onesAddDiag a) = (∏ k, a k) + ∑ k, ∏ j ∈ univ.erase k, a j`.

## Source correspondence

* `Remark_on_a_determinant_involving_prime_numbers.tex`
  (`arXiv:2512.20684v1`):
  - Lines 60–70 (Proposition): `det_onesAddDiag_eq_one_add_sum_inv_mul_prod`
  - Lines 71–80 (Step 1, eq. `(0.1)`): `rowReducedOnesAddDiag`,
    `det_onesAddDiag_eq_det_rowReduced`
  - Lines 81–97 (Step 2, eqs. `(0.2)`–`(0.3)`): `colReducedOnesAddDiag`,
    `det_rowReduced_eq_det_colReduced`, `det_colReducedOnesAddDiag`,
    `pivot_eq_mul_one_add_sum_inv`
  - Lines 98–101 (Conclusion, eq. `(0.4)`): `det_onesAddDiag_eq_one_add_sum_inv_mul_prod`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2512_20684

public section

section Definitions

/-- The `n × n` matrix with `1 + a i` on the diagonal `(i, i)` and `1` in every off-diagonal
entry `(i, j)` (`i ≠ j`). -/
@[expose]
def onesAddDiag {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ 1 + if i = j then a i else 0

theorem onesAddDiag_def {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    onesAddDiag a = Matrix.of fun i j ↦ 1 + if i = j then a i else 0 :=
  rfl

@[simp, grind =]
theorem onesAddDiag_apply {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (i j : Fin n) :
    onesAddDiag a i j = 1 + if i = j then a i else 0 :=
  rfl

/-- The `(m + 1) × (m + 1)` matrix obtained from `onesAddDiag a` by subtracting row `0` from
each subsequent row `i.succ` (`i : Fin m`). -/
@[expose]
def rowReducedOnesAddDiag {R : Type*} [CommRing R] {m : ℕ} (a : Fin (m + 1) → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases
      (1 + if (0 : Fin (m + 1)) = j then a 0 else 0)
      (fun i' ↦ if j = 0 then -a 0 else if i'.succ = j then a i'.succ else 0)
      i

theorem rowReducedOnesAddDiag_def {R : Type*} [CommRing R] {m : ℕ} (a : Fin (m + 1) → R) :
    rowReducedOnesAddDiag a = Matrix.of fun i j ↦
      Fin.cases
        (1 + if (0 : Fin (m + 1)) = j then a 0 else 0)
        (fun i' ↦ if j = 0 then -a 0 else if i'.succ = j then a i'.succ else 0)
        i :=
  rfl

@[simp, grind =]
theorem rowReducedOnesAddDiag_zero {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin (m + 1) → R) (j : Fin (m + 1)) :
    rowReducedOnesAddDiag a 0 j = 1 + if (0 : Fin (m + 1)) = j then a 0 else 0 :=
  rfl

@[simp, grind =]
theorem rowReducedOnesAddDiag_succ {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin (m + 1) → R) (i : Fin m) (j : Fin (m + 1)) :
    rowReducedOnesAddDiag a i.succ j =
      if j = 0 then -a 0 else if i.succ = j then a i.succ else 0 :=
  rfl

/-- The upper-triangular `(m + 1) × (m + 1)` matrix obtained from `rowReducedOnesAddDiag a` by
adding `(a 0 / a i.succ) • col i.succ` to column `0` for each `i : Fin m`. -/
@[expose]
def colReducedOnesAddDiag {K : Type*} [Field K] {m : ℕ} (a : Fin (m + 1) → K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases
        (1 + a 0 + a 0 * ∑ k : Fin m, (a k.succ)⁻¹)
        (fun _ ↦ 1)
        j)
      (fun i' ↦ if i'.succ = j then a i'.succ else 0)
      i

theorem colReducedOnesAddDiag_def {K : Type*} [Field K] {m : ℕ} (a : Fin (m + 1) → K) :
    colReducedOnesAddDiag a = Matrix.of fun i j ↦
      Fin.cases
        (Fin.cases
          (1 + a 0 + a 0 * ∑ k : Fin m, (a k.succ)⁻¹)
          (fun _ ↦ 1)
          j)
        (fun i' ↦ if i'.succ = j then a i'.succ else 0)
        i :=
  rfl

@[simp, grind =]
theorem colReducedOnesAddDiag_zero_zero {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) :
    colReducedOnesAddDiag a 0 0 = 1 + a 0 + a 0 * ∑ k : Fin m, (a k.succ)⁻¹ :=
  rfl

@[simp, grind =]
theorem colReducedOnesAddDiag_zero_succ {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) (j : Fin m) :
    colReducedOnesAddDiag a 0 j.succ = 1 :=
  rfl

@[simp, grind =]
theorem colReducedOnesAddDiag_succ {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) (i : Fin m) (j : Fin (m + 1)) :
    colReducedOnesAddDiag a i.succ j = if i.succ = j then a i.succ else 0 :=
  rfl

end Definitions

section ElementaryReduction

private def partialRowReduced {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin (m + 1) → R) (k : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases
      (1 + if (0 : Fin (m + 1)) = j then a 0 else 0)
      (fun i' ↦
        if (i' : ℕ) < k then
          if j = 0 then -a 0 else if i'.succ = j then a i'.succ else 0
        else
          1 + if i'.succ = j then a i'.succ else 0)
      i

private lemma partialRowReduced_zero_row {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin (m + 1) → R) (k : ℕ) (j : Fin (m + 1)) :
    partialRowReduced a k 0 j = 1 + if (0 : Fin (m + 1)) = j then a 0 else 0 :=
  rfl

private lemma partialRowReduced_succ_row {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin (m + 1) → R) (k : ℕ) (i' : Fin m) (j : Fin (m + 1)) :
    partialRowReduced a k i'.succ j =
      if (i' : ℕ) < k then
        if j = 0 then -a 0 else if i'.succ = j then a i'.succ else 0
      else
        1 + if i'.succ = j then a i'.succ else 0 :=
  rfl

private lemma partialRowReduced_zero {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin (m + 1) → R) :
    partialRowReduced a 0 = onesAddDiag a := by
  ext i j
  refine Fin.cases ?_ ?_ i
  · simp [partialRowReduced_zero_row]
  · intro i'
    simp [partialRowReduced_succ_row]

private lemma partialRowReduced_self {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin (m + 1) → R) :
    partialRowReduced a m = rowReducedOnesAddDiag a := by
  ext i j
  refine Fin.cases ?_ ?_ i
  · simp [partialRowReduced_zero_row]
  · intro i'
    simp [partialRowReduced_succ_row]

private lemma partialRowReduced_step {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin (m + 1) → R) (idx : Fin m) :
    partialRowReduced a ((idx : ℕ) + 1) =
      (partialRowReduced a idx).updateRow idx.succ
        ((partialRowReduced a idx) idx.succ + (-1 : R) • (partialRowReduced a idx) 0) := by
  ext i j
  by_cases hi : i = idx.succ
  · subst hi
    rw [Matrix.updateRow_self]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul,
      partialRowReduced_succ_row, partialRowReduced_zero_row, Nat.lt_succ_self, lt_irrefl,
      ↓reduceIte]
    refine Fin.cases ?_ ?_ j
    · simp
    · intro j'
      have h0 : (0 : Fin (m + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      by_cases hij : idx = j'
      · subst hij
        simp [h0]
      · have hij' : idx.succ ≠ j'.succ := Fin.succ_inj.ne.mpr hij
        simp [h0, hij']
  · rw [Matrix.updateRow_ne hi]
    obtain rfl | ⟨i', rfl⟩ := Fin.eq_zero_or_eq_succ i
    · rfl
    · have hi' : (i' : ℕ) ≠ (idx : ℕ) := fun h ↦ hi (congrArg Fin.succ (Fin.ext h))
      have hlt : ((i' : ℕ) < (idx : ℕ) + 1) ↔ ((i' : ℕ) < (idx : ℕ)) := by omega
      simp only [partialRowReduced_succ_row, hlt]

/-- Step 1 of the Proposition proof: subtracting row `0` from rows `1, …, m` leaves the
determinant unchanged. -/
theorem det_onesAddDiag_eq_det_rowReduced {R : Type*} [CommRing R] {m : ℕ}
    (a : Fin (m + 1) → R) :
    (onesAddDiag a).det = (rowReducedOnesAddDiag a).det := by
  have h : ∀ k ≤ m, (partialRowReduced a k).det = (onesAddDiag a).det := by
    intro k hk
    induction k with
    | zero => rw [partialRowReduced_zero]
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_le hk
      let idx : Fin m := ⟨k, hk'⟩
      change (partialRowReduced a ((idx : ℕ) + 1)).det = (onesAddDiag a).det
      rw [partialRowReduced_step a idx,
        Matrix.det_updateRow_add_smul_self _ (Fin.succ_ne_zero idx), ih (Nat.le_of_lt hk')]
  rw [← partialRowReduced_self, h m le_rfl]

private def partialColReduced {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) (k : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases
        (1 + a 0 + a 0 * ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < k), (a r.succ)⁻¹)
        (fun _ ↦ 1)
        j)
      (fun i' ↦
        if j = 0 then
          if (i' : ℕ) < k then 0 else -a 0
        else if i'.succ = j then a i'.succ else 0)
      i

private lemma partialColReduced_zero_zero {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) (k : ℕ) :
    partialColReduced a k 0 0 =
      1 + a 0 + a 0 * ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < k), (a r.succ)⁻¹ :=
  rfl

private lemma partialColReduced_zero_succ {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) (k : ℕ) (j : Fin m) :
    partialColReduced a k 0 j.succ = 1 :=
  rfl

private lemma partialColReduced_succ {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) (k : ℕ) (i' : Fin m) (j : Fin (m + 1)) :
    partialColReduced a k i'.succ j =
      if j = 0 then
        if (i' : ℕ) < k then 0 else -a 0
      else if i'.succ = j then a i'.succ else 0 :=
  rfl

private lemma partialColReduced_zero {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) :
    partialColReduced a 0 = rowReducedOnesAddDiag a := by
  ext i j
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · simp [partialColReduced_zero_zero]
    · intro j'
      have h0 : (0 : Fin (m + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp [partialColReduced_zero_succ, h0]
  · intro i'
    refine Fin.cases ?_ ?_ j <;> simp [partialColReduced_succ]

private lemma partialColReduced_self {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) :
    partialColReduced a m = colReducedOnesAddDiag a := by
  ext i j
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · have hfilt : Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < m) = Finset.univ := by
        ext r
        simp
      rw [partialColReduced_zero_zero, colReducedOnesAddDiag_zero_zero, hfilt]
    · intro j'
      rfl
  · intro i'
    refine Fin.cases ?_ ?_ j <;> simp [partialColReduced_succ]

private lemma partialColReduced_step {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) (idx : Fin m) (ha : a idx.succ ≠ 0) :
    partialColReduced a ((idx : ℕ) + 1) =
      (partialColReduced a idx).updateCol 0
        (fun r ↦ (partialColReduced a idx) r 0 +
          (a 0 * (a idx.succ)⁻¹) • (partialColReduced a idx) r idx.succ) := by
  ext i j
  by_cases hj : j = 0
  · subst hj
    rw [Matrix.updateCol_self]
    simp only [smul_eq_mul]
    refine Fin.cases ?_ ?_ i
    · have hfilt :
          Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < (idx : ℕ) + 1) =
            insert idx (Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < (idx : ℕ))) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : idx ∉ Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < (idx : ℕ)) := by
        simp
      simp only [partialColReduced_zero_zero, partialColReduced_zero_succ, hfilt,
        Finset.sum_insert hnotmem, mul_one]
      ring
    · intro i'
      simp only [partialColReduced_succ, ↓reduceIte, Fin.succ_ne_zero]
      by_cases hi' : (i' : ℕ) < (idx : ℕ)
      · have hi1 : (i' : ℕ) < (idx : ℕ) + 1 := Nat.lt_succ_of_lt hi'
        have hne : i'.succ ≠ idx.succ := fun h ↦ by
          have : (i' : ℕ) = (idx : ℕ) := congrArg Fin.val (Fin.succ_inj.mp h)
          omega
        simp [hi', hi1, hne]
      · by_cases heq : i' = idx
        · subst heq
          simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte]
          calc
            (0 : K) = -a 0 + a 0 * ((a i'.succ)⁻¹ * a i'.succ) := by
              rw [inv_mul_cancel₀ ha, mul_one, neg_add_cancel]
            _ = -a 0 + a 0 * (a i'.succ)⁻¹ * a i'.succ := by ring
        · have hval : (i' : ℕ) ≠ (idx : ℕ) := Fin.val_ne_of_ne heq
          have hi1 : ¬ (i' : ℕ) < (idx : ℕ) + 1 := by omega
          have hne : i'.succ ≠ idx.succ := Fin.succ_inj.ne.mpr heq
          simp [hi', hi1, hne]
  · rw [Matrix.updateCol_ne hj]
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro i'
      rfl

/-- Step 2 of the Proposition proof: adding `(a 0 / a i.succ) • col i.succ` to column `0`
for each `i : Fin m` preserves the determinant when each `a i.succ ≠ 0`. -/
theorem det_rowReduced_eq_det_colReduced {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) (ha : ∀ i : Fin m, a i.succ ≠ 0) :
    (rowReducedOnesAddDiag a).det = (colReducedOnesAddDiag a).det := by
  have h : ∀ k ≤ m, (partialColReduced a k).det = (rowReducedOnesAddDiag a).det := by
    intro k hk
    induction k with
    | zero => rw [partialColReduced_zero]
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_le hk
      let idx : Fin m := ⟨k, hk'⟩
      change (partialColReduced a ((idx : ℕ) + 1)).det = (rowReducedOnesAddDiag a).det
      rw [partialColReduced_step a idx (ha idx),
        Matrix.det_updateCol_add_smul_self _ (Fin.succ_ne_zero idx).symm,
        ih (Nat.le_of_lt hk')]
  rw [← partialColReduced_self, h m le_rfl]

/-- The column-reduced matrix `colReducedOnesAddDiag a` is upper triangular. -/
theorem isUpperTriangular_colReducedOnesAddDiag {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) :
    (colReducedOnesAddDiag a).IsUpperTriangular := by
  intro i j hij
  have hi0 : i ≠ 0 := by
    intro h0
    subst h0
    exact Nat.not_lt_zero _ hij
  obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
  rw [colReducedOnesAddDiag_succ]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hij)

/-- Determinant of the upper-triangular matrix `colReducedOnesAddDiag a`. -/
theorem det_colReducedOnesAddDiag {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) :
    (colReducedOnesAddDiag a).det =
      (1 + a 0 + a 0 * ∑ k : Fin m, (a k.succ)⁻¹) * ∏ k : Fin m, a k.succ := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_colReducedOnesAddDiag a),
    Fin.prod_univ_succ]
  simp

/-- Algebraic identity `(0.3)` rewriting the `(0, 0)` pivot of `colReducedOnesAddDiag a`. -/
theorem pivot_eq_mul_one_add_sum_inv {K : Type*} [Field K] {m : ℕ}
    (a : Fin (m + 1) → K) (ha0 : a 0 ≠ 0) :
    1 + a 0 + a 0 * ∑ k : Fin m, (a k.succ)⁻¹ =
      a 0 * (1 + ∑ k : Fin (m + 1), (a k)⁻¹) := by
  rw [Fin.sum_univ_succ]
  have h0 : a 0 * (a 0)⁻¹ = 1 := mul_inv_cancel₀ ha0
  calc
    1 + a 0 + a 0 * ∑ k : Fin m, (a k.succ)⁻¹
        = a 0 * 1 + (a 0 * (a 0)⁻¹ + a 0 * ∑ k : Fin m, (a k.succ)⁻¹) := by
          rw [mul_one, h0]; ring
    _ = a 0 * (1 + ((a 0)⁻¹ + ∑ k : Fin m, (a k.succ)⁻¹)) := by ring

end ElementaryReduction

section MainProposition

/-- **Proposition (`arXiv:2512.20684v1`, lines 60–70)**: Over any field `K`, if `∏ k, a k ≠ 0`,
then the `n × n` matrix with diagonal entries `1 + a k` and off-diagonal entries `1` has
determinant `(1 + ∑ k, (a k)⁻¹) * ∏ k, a k`. -/
theorem det_onesAddDiag_eq_one_add_sum_inv_mul_prod {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → K) (ha : ∏ k : Fin n, a k ≠ 0) :
    (onesAddDiag a).det = (1 + ∑ k : Fin n, (a k)⁻¹) * ∏ k : Fin n, a k := by
  cases n with
  | zero =>
    simp [Matrix.det_isEmpty]
  | succ m =>
    have ha_each : ∀ k : Fin (m + 1), a k ≠ 0 :=
      fun k hk ↦ ha (Finset.prod_eq_zero (Finset.mem_univ k) hk)
    rw [det_onesAddDiag_eq_det_rowReduced,
      det_rowReduced_eq_det_colReduced a (fun i ↦ ha_each i.succ),
      det_colReducedOnesAddDiag,
      pivot_eq_mul_one_add_sum_inv a (ha_each 0),
      Fin.prod_univ_succ]
    ring

/-- Division-free commutative-ring specialization of the Proposition: over any commutative ring `R`
and for any tuple `a : Fin n → R` (with no invertibility hypothesis),
`det (onesAddDiag a) = (∏ k, a k) + ∑ k, ∏ j ∈ Finset.univ.erase k, a j`. -/
theorem det_onesAddDiag_commRing {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    (onesAddDiag a).det =
      (∏ k : Fin n, a k) + ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, a j := by
  let F := FractionRing (MvPolynomial (Fin n) ℤ)
  let x : Fin n → F := fun k ↦ algebraMap (MvPolynomial (Fin n) ℤ) F (MvPolynomial.X k)
  have hx : ∀ k : Fin n, x k ≠ 0 := fun k ↦ by
    rw [ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    exact MvPolynomial.X_ne_zero k
  have hprod_ne : ∏ k : Fin n, x k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hx k
  have hfield : (onesAddDiag x).det =
      algebraMap (MvPolynomial (Fin n) ℤ) F
        ((∏ k : Fin n, MvPolynomial.X k) +
          ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, MvPolynomial.X j) := by
    rw [det_onesAddDiag_eq_one_add_sum_inv_mul_prod x hprod_ne, add_mul, one_mul,
      Finset.sum_mul]
    simp only [map_add, map_prod, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      inv_mul_cancel_left₀ (hx k)]
  have hmap : (onesAddDiag x).det =
      algebraMap (MvPolynomial (Fin n) ℤ) F
        (onesAddDiag (fun k : Fin n ↦ MvPolynomial.X k)).det := by
    have hmat : onesAddDiag x =
        RingHom.mapMatrix (algebraMap (MvPolynomial (Fin n) ℤ) F)
          (onesAddDiag (fun k : Fin n ↦ MvPolynomial.X k)) := by
      ext i j
      simp only [onesAddDiag_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_add, map_one]
      split_ifs <;> simp [x]
    rw [hmat, RingHom.map_det]
  have hpoly : (onesAddDiag (fun k : Fin n ↦ MvPolynomial.X k)).det =
      (∏ k : Fin n, MvPolynomial.X k) +
        ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, MvPolynomial.X j :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℤ) F (hmap.symm.trans hfield)
  let ev : MvPolynomial (Fin n) ℤ →+* R := (MvPolynomial.aeval a).toRingHom
  have hmat_eval :
      RingHom.mapMatrix ev (onesAddDiag (fun k : Fin n ↦ MvPolynomial.X k)) =
        onesAddDiag a := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, onesAddDiag_apply, map_add, map_one, ev]
    split_ifs <;> simp
  have heval : (onesAddDiag a).det =
      ev ((∏ k : Fin n, MvPolynomial.X k) +
        ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, MvPolynomial.X j) := by
    rw [← hmat_eval, ← RingHom.map_det, hpoly]
  have hev : ∀ p, ev p = MvPolynomial.aeval a p := fun _ ↦ rfl
  simp only [hev, map_add, map_prod, map_sum, MvPolynomial.aeval_X] at heval
  exact heval

end MainProposition

end

end Papers.arxiv_2512_20684
