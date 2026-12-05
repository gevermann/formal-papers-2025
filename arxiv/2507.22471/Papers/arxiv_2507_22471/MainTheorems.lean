module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pach, Gabor Tardos, "Is the space of
   reachable particle configurations dense?", arXiv:2507.22471,
   https://arxiv.org/abs/2507.22471. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2507_22471.Defs
public import Papers.arxiv_2507_22471.StepMatrices
public import Papers.arxiv_2507_22471.MatrixDensity

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Density Theorem, Subgroup Index, and Concrete Witnesses

This module completes the formalization of Pach and Tardos, *Is the space of reachable particle
configurations dense?* (`arXiv:2507.22471`), under standard Lean axioms. It proves that every good
matrix is admissible, determines the index `2 ^ n` and congruence characterization of the admissible
matrix subgroup, establishes the main equivalence between richness of a particle configuration and
density of its generated difference subgroup, and exhibits positive and negative benchmark
witnesses.

## Main declarations

- `transvection_neg_two_eq_mul_elemMatrix`, `transvection_two_eq_mul_elemMatrix`,
  `stepMatrix_eq_mul_elemMatrix`, `IsStepMatrix.isAdmissibleMatrix`,
  `IsGoodMatrix.isAdmissibleMatrix`: explicit two-involution factorizations of step matrices and the
  inclusion of good matrices in admissible matrices.
- `isAdmissibleMatrix_iff`, `slToGL`, `goodGLSubgroup`, `goodGLSubgroup_le_admissibleSubgroup`,
  `admissibleSignHom`, `admissibleSubgroupQuotientEquiv`,
  `relIndex_goodGLSubgroup_admissibleSubgroup`: congruence characterization of admissible matrices
  and the exact index `2 ^ n` of the good subgroup inside the admissible subgroup of `GL(n, ℤ)`.
- `isRich_configOfMatrix_iff_dense`, `differenceSubgroup`, `isRich_iff_dense_differenceSubgroup`,
  `forall_approx_reachable_iff_dense_differenceSubgroup`, `isRich_iff_dense_goodMatrixOrbit`:
  origin-pinned and unpinned forms of the main richness-density equivalence.
- `irrationalPairMatrix`, `irrationalTripleConfig`, `isRich_irrationalTripleConfig`,
  `integerPairMatrix`, `not_isRich_configOfMatrix_integerPairMatrix`,
  `goodGLSubgroup_lt_admissibleSubgroup`: non-vacuity and strict-inclusion benchmark witnesses.

## Source correspondence

- Abstract (`dense073025.tex`, lines 39–41) and Section 1 (`\label2`, lines 76–82):
  `isRich_configOfMatrix_iff_dense`, `differenceSubgroup`, `isRich_iff_dense_differenceSubgroup`,
  `forall_approx_reachable_iff_dense_differenceSubgroup`.
- Section 4: Equation (4) (`\label{matrix}`, lines 311–326) in
  `elemMatrixFirst_four_one_apply`, `elemMatrixSecond_four_one_three_apply`,
  `transvection_four_three_one_neg_two`, `transvection_four_three_one_two`;
  Lemma 4.3 (`\label{obs2}`, lines 346–352) in `transvection_neg_two_eq_mul_elemMatrix`,
  `transvection_two_eq_mul_elemMatrix`, `IsGoodMatrix.isAdmissibleMatrix`; full proof of
  Theorem `\label2` (lines 354–366).
- Section 5 / Remark 1 (`\label{sec6}`, lines 369–370): `isAdmissibleMatrix_iff`, `goodGLSubgroup`,
  `goodGLSubgroup_le_admissibleSubgroup`, `relIndex_goodGLSubgroup_admissibleSubgroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22471

open Matrix

/-! ### Factorization of step matrices into elementary involutions -/

section StepFactorization

/-- A step transvection by `-2` at `(i, j)` (`i ≠ j`) factors as `A_{ji} * A_j`. -/
theorem transvection_neg_two_eq_mul_elemMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Matrix.transvection i j (-2 : ℤ) = elemMatrixSecond n j i * elemMatrixFirst n j := by
  ext r c
  rw [Matrix.mul_apply]
  have hsum : ∑ k : Fin n, elemMatrixSecond n j i r k * elemMatrixFirst n j k c =
      elemMatrixSecond n j i r c * elemMatrixFirst n j c c := by
    refine Finset.sum_eq_single c (fun k _ hkc ↦ ?_) (fun hc ↦ absurd (Finset.mem_univ c) hc)
    simp [elemMatrixFirst_apply, hkc]
  rw [hsum]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    elemMatrixSecond_apply, elemMatrixFirst_apply]
  by_cases hrc : r = c
  · subst hrc
    by_cases hri : r = i
    · subst hri
      simp [hij, hij.symm]
    · by_cases hrj : r = j
      · subst hrj
        simp [hij, hij.symm]
      · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
  · by_cases hri : r = i
    · subst hri
      by_cases hcj : c = j
      · subst hcj
        simp [hrc]
      · simp [hrc, hcj, Ne.symm hcj]
    · by_cases hcj : c = j
      · subst hcj
        simp [hrc, hri, Ne.symm hri]
      · simp [hrc, hri, hcj, Ne.symm hri, Ne.symm hcj]

/-- A step transvection by `2` at `(i, j)` (`i ≠ j`) factors as `A_j * A_{ji}`. -/
theorem transvection_two_eq_mul_elemMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Matrix.transvection i j (2 : ℤ) = elemMatrixFirst n j * elemMatrixSecond n j i := by
  have hinv : (elemMatrixSecond n j i * elemMatrixFirst n j) *
      (elemMatrixFirst n j * elemMatrixSecond n j i) = 1 := by
    calc
      (elemMatrixSecond n j i * elemMatrixFirst n j) *
          (elemMatrixFirst n j * elemMatrixSecond n j i)
          = elemMatrixSecond n j i * ((elemMatrixFirst n j * elemMatrixFirst n j) *
              elemMatrixSecond n j i) := by simp only [Matrix.mul_assoc]
      _ = elemMatrixSecond n j i * elemMatrixSecond n j i := by
        rw [elemMatrixFirst_mul_self, Matrix.one_mul]
      _ = 1 := elemMatrixSecond_mul_self hij.symm
  have htrans : Matrix.transvection i j (2 : ℤ) * Matrix.transvection i j (-2 : ℤ) = 1 := by
    rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
  rw [← Matrix.mul_one (Matrix.transvection i j (2 : ℤ)), ← hinv,
    ← transvection_neg_two_eq_mul_elemMatrix hij, ← Matrix.mul_assoc, htrans, Matrix.one_mul]

/-- Every `stepMatrix` with distinct indices factors explicitly as a product of two elementary
involutions. -/
theorem stepMatrix_eq_mul_elemMatrix {n : ℕ} {i j : Fin n} (hij : i ≠ j) (s : Bool) :
    stepMatrix n i j s =
      if s then elemMatrixFirst n j * elemMatrixSecond n j i
      else elemMatrixSecond n j i * elemMatrixFirst n j := by
  rw [stepMatrix_def]
  cases s
  · simp [transvection_neg_two_eq_mul_elemMatrix hij]
  · simp [transvection_two_eq_mul_elemMatrix hij]

/-- Explicit `4 × 4` elementary involution of the first type at index `1` (`2` in 1-based
indexing). -/
theorem elemMatrixFirst_four_one_apply (r c : Fin 4) :
    elemMatrixFirst 4 1 r c =
      Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] r c := by
  fin_cases r <;> fin_cases c <;> decide

/-- Explicit `4 × 4` elementary involution of the second type at indices `(1, 3)` (`(2, 4)` in
1-based indexing). -/
theorem elemMatrixSecond_four_one_three_apply (r c : Fin 4) :
    elemMatrixSecond 4 1 3 r c =
      Matrix.of ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 2, 0, 1]] r c := by
  fin_cases r <;> fin_cases c <;> decide

/-- Concrete `4 × 4` factorization of the step matrix with `-2` at entry `(3, 1)` (`(4, 2)` in
1-based indexing). -/
theorem transvection_four_three_one_neg_two :
    Matrix.transvection (3 : Fin 4) 1 (-2 : ℤ) =
      elemMatrixSecond 4 1 3 * elemMatrixFirst 4 1 :=
  transvection_neg_two_eq_mul_elemMatrix (by decide)

/-- Concrete `4 × 4` factorization of the step matrix with `2` at entry `(3, 1)` (`(4, 2)` in
1-based indexing). -/
theorem transvection_four_three_one_two :
    Matrix.transvection (3 : Fin 4) 1 (2 : ℤ) =
      elemMatrixFirst 4 1 * elemMatrixSecond 4 1 3 :=
  transvection_two_eq_mul_elemMatrix (by decide)

/-- Every step matrix is admissible. -/
theorem IsStepMatrix.isAdmissibleMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsStepMatrix A) : IsAdmissibleMatrix A := by
  rw [isStepMatrix_def] at hA
  rcases hA with ⟨i, j, hij, rfl | rfl⟩
  · rw [transvection_two_eq_mul_elemMatrix hij]
    exact (IsElemMatrix.isAdmissibleMatrix (Or.inl ⟨j, rfl⟩)).mul
      (IsElemMatrix.isAdmissibleMatrix (Or.inr ⟨j, i, hij.symm, rfl⟩))
  · rw [transvection_neg_two_eq_mul_elemMatrix hij]
    exact (IsElemMatrix.isAdmissibleMatrix (Or.inr ⟨j, i, hij.symm, rfl⟩)).mul
      (IsElemMatrix.isAdmissibleMatrix (Or.inl ⟨j, rfl⟩))

/-- Every good matrix is admissible. -/
theorem IsGoodMatrix.isAdmissibleMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGoodMatrix A) : IsAdmissibleMatrix A := by
  rw [isGoodMatrix_iff_exists_list] at hA
  rcases hA with ⟨L, hL, rfl⟩
  induction L with
  | nil => exact isAdmissibleMatrix_one n
  | cons M L ih =>
    rw [List.prod_cons]
    exact (hL M List.mem_cons_self).isAdmissibleMatrix.mul
      (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

end StepFactorization

/-! ### Characterization of admissible matrices and index `2 ^ n` -/

section AdmissibleCharacterizationAndIndex

private def IsCongruenceAdmissible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsUnit A.det ∧ (∀ i j : Fin n, i ≠ j → Even (A i j)) ∧ (∀ i : Fin n, Odd (A i i))

private lemma even_sum_univ {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma four_dvd_sum_univ {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, (4 : ℤ) ∣ f x) : (4 : ℤ) ∣ ∑ x ∈ s, f x :=
  Finset.dvd_sum hf

private lemma isCongruenceAdmissible_one (n : ℕ) :
    IsCongruenceAdmissible (1 : Matrix (Fin n) (Fin n) ℤ) :=
  ⟨by rw [Matrix.det_one]; exact isUnit_one,
    fun i j hij ↦ by simp [Matrix.one_apply_ne hij],
    fun i ↦ by simp⟩

private lemma isCongruenceAdmissible_elemFirst (n : ℕ) (i : Fin n) :
    IsCongruenceAdmissible (elemMatrixFirst n i) := by
  have hmul : (elemMatrixFirst n i).det * (elemMatrixFirst n i).det = 1 := by
    rw [← Matrix.det_mul, elemMatrixFirst_mul_self, Matrix.det_one]
  have hu : IsUnit (elemMatrixFirst n i).det :=
    ⟨⟨(elemMatrixFirst n i).det, (elemMatrixFirst n i).det, hmul, hmul⟩, rfl⟩
  refine ⟨hu, fun r c hrc ↦ ?_, fun r ↦ ?_⟩
  · simp [elemMatrixFirst_apply, hrc]
  · by_cases hri : r = i <;> simp [elemMatrixFirst_apply, hri]

private lemma isCongruenceAdmissible_elemSecond {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsCongruenceAdmissible (elemMatrixSecond n i j) := by
  have hmul : (elemMatrixSecond n i j).det * (elemMatrixSecond n i j).det = 1 := by
    rw [← Matrix.det_mul, elemMatrixSecond_mul_self hij, Matrix.det_one]
  have hu : IsUnit (elemMatrixSecond n i j).det :=
    ⟨⟨(elemMatrixSecond n i j).det, (elemMatrixSecond n i j).det, hmul, hmul⟩, rfl⟩
  refine ⟨hu, fun r c hrc ↦ ?_, fun r ↦ ?_⟩
  · by_cases h : r = j ∧ c = i
    · simp [elemMatrixSecond_apply, h]
    · simp [elemMatrixSecond_apply, h, elemMatrixFirst_apply, hrc]
  · by_cases hri : r = i
    · subst hri
      simp [elemMatrixSecond_apply, elemMatrixFirst_apply, hij]
    · simp [elemMatrixSecond_apply, elemMatrixFirst_apply, hri]

private lemma isCongruenceAdmissible_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsCongruenceAdmissible A) (hB : IsCongruenceAdmissible B) :
    IsCongruenceAdmissible (A * B) := by
  refine ⟨by rw [Matrix.det_mul]; exact hA.1.mul hB.1, ?_, ?_⟩
  · intro i j hij
    rw [Matrix.mul_apply]
    refine even_sum_univ Finset.univ _ fun k _ ↦ ?_
    by_cases hki : i = k
    · subst hki
      exact (hB.2.1 i j hij).mul_left _
    · exact (hA.2.1 i k hki).mul_right _
  · intro i
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine ((hA.2.2 i).mul (hB.2.2 i)).add_even ?_
    refine even_sum_univ _ _ fun k hk ↦ ?_
    exact (hA.2.1 i k (Finset.ne_of_mem_erase hk).symm).mul_right _

private lemma isCongruenceAdmissible_of_isAdmissibleMatrix {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsAdmissibleMatrix A) :
    IsCongruenceAdmissible A := by
  rcases hA with ⟨L, hL, rfl⟩
  induction L with
  | nil => exact isCongruenceAdmissible_one n
  | cons M L ih =>
    rw [List.prod_cons]
    have hM : IsCongruenceAdmissible M := by
      rcases hL M List.mem_cons_self with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
      · exact isCongruenceAdmissible_elemFirst n i
      · exact isCongruenceAdmissible_elemSecond hij
    exact isCongruenceAdmissible_mul hM (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

private lemma odd_emod_four {x : ℤ} (hx : Odd x) : x % 4 = 1 ∨ x % 4 = 3 := by
  rcases hx with ⟨k, rfl⟩
  omega

private lemma prod_emod_four_eq_one {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x % 4 = 1) : (∏ x ∈ s, f x) % 4 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Int.mul_emod, hf a (Finset.mem_insert_self a s),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]
    rfl

private lemma det_emod_four_eq_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (heven : ∀ i j : Fin n, i ≠ j → Even (M i j)) (hdiag : ∀ i : Fin n, M i i % 4 = 1) :
    M.det % 4 = 1 := by
  classical
  rw [Matrix.det_apply', ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
    id_eq, Int.cast_id]
  rw [Int.add_emod, prod_emod_four_eq_one Finset.univ (fun i ↦ M i i) fun i _ ↦ hdiag i]
  have hrest : (4 : ℤ) ∣ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, M (σ i) i := by
    refine four_dvd_sum_univ _ _ fun σ hσ ↦ ?_
    have hne1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    have hex : ∃ a : Fin n, σ a ≠ a := by
      by_contra hall
      push Not at hall
      exact hne1 (Equiv.ext hall)
    obtain ⟨a, ha⟩ := hex
    let b : Fin n := σ a
    have hba : b ≠ a := ha
    have hσb : σ b ≠ b := by
      intro h
      exact ha (σ.injective h)
    have hMa : Even (M (σ a) a) := heven (σ a) a ha
    have hMb : Even (M (σ b) b) := heven (σ b) b hσb
    have hprod_mem : M (σ a) a * M (σ b) b ∣ ∏ i : Fin n, M (σ i) i := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) _
        (Finset.mem_erase.2 ⟨hba, Finset.mem_univ b⟩)]
      rw [← mul_assoc]
      exact dvd_mul_right _ _
    have h4 : (4 : ℤ) ∣ M (σ a) a * M (σ b) b := by
      obtain ⟨p, hp⟩ := hMa
      obtain ⟨q, hq⟩ := hMb
      refine ⟨p * q, ?_⟩
      rw [hp, hq]
      ring
    exact dvd_mul_of_dvd_right (h4.trans hprod_mem) _
  rw [Int.emod_eq_zero_of_dvd hrest]
  rfl

private lemma isAdmissibleMatrix_diagonal_pm_one {n : ℕ} (s : Fin n → ℤ)
    (hs : ∀ i : Fin n, s i = 1 ∨ s i = -1) :
    IsAdmissibleMatrix (Matrix.diagonal s) := by
  classical
  have hT : ∀ T : Finset (Fin n),
      IsAdmissibleMatrix (Matrix.diagonal fun i : Fin n ↦ if i ∈ T then s i else 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      convert isAdmissibleMatrix_one n using 1
      ext r c
      by_cases hrc : r = c <;> simp [hrc, Matrix.one_apply]
    | @insert a T ha ih =>
      let F : Matrix (Fin n) (Fin n) ℤ := if s a = 1 then 1 else elemMatrixFirst n a
      have hF : IsAdmissibleMatrix F := by
        by_cases hsa : s a = 1
        · simp [F, hsa, isAdmissibleMatrix_one]
        · simpa [F, hsa] using IsElemMatrix.isAdmissibleMatrix (Or.inl ⟨a, rfl⟩)
      have hmul : (Matrix.diagonal fun i ↦ if i ∈ insert a T then s i else 1) =
          (Matrix.diagonal fun i ↦ if i ∈ T then s i else 1) * F := by
        ext r c
        rw [Matrix.mul_apply, Finset.sum_eq_single r
          (fun k _ hkr ↦ by simp [Ne.symm hkr]) (by simp)]
        by_cases hrc : r = c
        · subst hrc
          by_cases hra : r = a
          · subst hra
            rcases hs r with hr | hr <;> simp [F, hr, ha]
          · by_cases hsa : s a = 1 <;> simp [F, hsa, hra]
        · by_cases hsa : s a = 1 <;> simp [F, hsa, hrc, Matrix.one_apply_ne]
      rw [hmul]
      exact ih.mul hF
  simpa using hT Finset.univ

private lemma diagonal_pm_one_mul_self {n : ℕ} (s : Fin n → ℤ)
    (hs : ∀ i : Fin n, s i = 1 ∨ s i = -1) :
    Matrix.diagonal s * Matrix.diagonal s = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext r c
  by_cases hrc : r = c
  · subst hrc
    rcases hs r with hr | hr <;> simp [hr]
  · simp [hrc]

/-- Every admissible matrix has determinant `±1` (unit in `ℤ`). -/
theorem IsAdmissibleMatrix.isUnit_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsAdmissibleMatrix A) : IsUnit A.det :=
  (isCongruenceAdmissible_of_isAdmissibleMatrix hA).1

/-- Every admissible matrix has determinant `1` or `-1`. -/
theorem IsAdmissibleMatrix.det_eq_one_or_neg_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsAdmissibleMatrix A) : A.det = 1 ∨ A.det = -1 :=
  Int.isUnit_iff.mp hA.isUnit_det

/-- Off-diagonal entries of an admissible matrix are even. -/
theorem IsAdmissibleMatrix.even_of_ne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsAdmissibleMatrix A) {i j : Fin n} (hij : i ≠ j) : Even (A i j) :=
  (isCongruenceAdmissible_of_isAdmissibleMatrix hA).2.1 i j hij

/-- Diagonal entries of an admissible matrix are odd. -/
theorem IsAdmissibleMatrix.odd_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsAdmissibleMatrix A) (i : Fin n) : Odd (A i i) :=
  (isCongruenceAdmissible_of_isAdmissibleMatrix hA).2.2 i

/-- Diagonal entries of an admissible matrix are congruent to `1` or `3` modulo `4`. -/
theorem IsAdmissibleMatrix.emod_four_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsAdmissibleMatrix A) (i : Fin n) : A i i % 4 = 1 ∨ A i i % 4 = 3 :=
  odd_emod_four (hA.odd_diag i)

/-- Congruence characterization of admissible matrices: `A` is admissible if and only if
`det A = ±1` (a unit in `ℤ`), all off-diagonal entries are even, and all diagonal entries are odd.
-/
theorem isAdmissibleMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    IsAdmissibleMatrix A ↔
      IsUnit A.det ∧ (∀ i j : Fin n, i ≠ j → Even (A i j)) ∧ (∀ i : Fin n, Odd (A i i)) := by
  refine ⟨fun hA ↦ isCongruenceAdmissible_of_isAdmissibleMatrix hA, ?_⟩
  rintro ⟨hdet, heven, hodd⟩
  let s : Fin n → ℤ := fun i ↦ if A i i % 4 = 1 then 1 else -1
  have hs : ∀ i : Fin n, s i = 1 ∨ s i = -1 := fun i ↦ by
    by_cases hi : A i i % 4 = 1 <;> simp [s, hi]
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal s
  have hD_adm : IsAdmissibleMatrix D := isAdmissibleMatrix_diagonal_pm_one s hs
  have hDD : D * D = 1 := diagonal_pm_one_mul_self s hs
  let B : Matrix (Fin n) (Fin n) ℤ := D * A
  have hmul_entry : ∀ i j : Fin n, B i j = s i * A i j := fun i j ↦ by
    simp [B, D, Matrix.mul_apply, Matrix.diagonal_apply]
  have hB_even : ∀ i j : Fin n, i ≠ j → Even (B i j) := fun i j hij ↦ by
    rw [hmul_entry]
    exact (heven i j hij).mul_left _
  have hB_diag : ∀ i : Fin n, B i i % 4 = 1 := fun i ↦ by
    rw [hmul_entry]
    rcases odd_emod_four (hodd i) with h1 | h3
    · simp [s, h1]
    · simp only [s, h3, OfNat.ofNat_ne_one, ↓reduceIte]
      omega
  have hB_det_unit : IsUnit B.det := by
    rw [Matrix.det_mul]
    exact hD_adm.isUnit_det.mul hdet
  have hB_det_mod : B.det % 4 = 1 := det_emod_four_eq_one hB_even hB_diag
  have hB_det : B.det = 1 := by
    rcases Int.isUnit_iff.mp hB_det_unit with h1 | hn1
    · exact h1
    · rw [hn1] at hB_det_mod
      omega
  have hB_good : IsGoodMatrix B := (isGoodMatrix_iff B).mpr ⟨hB_det, hB_even, hB_diag⟩
  have hB_adm : IsAdmissibleMatrix B := hB_good.isAdmissibleMatrix
  have hA_eq : A = D * B := by
    calc
      A = 1 * A := (Matrix.one_mul A).symm
      _ = (D * D) * A := by rw [hDD]
      _ = D * B := Matrix.mul_assoc D D A
  rw [hA_eq]
  exact hD_adm.mul hB_adm

/-- Canonical embedding of `SL(n, ℤ)` into `GL(n, ℤ)`. -/
abbrev slToGL (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.GeneralLinearGroup (Fin n) ℤ :=
  Matrix.SpecialLinearGroup.toGL

/-- Coercion of `slToGL n g` to an integer matrix agrees with `g`. -/
theorem coe_slToGL {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    ((slToGL n g : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = g.1 :=
  rfl

/-- `slToGL n` is injective. -/
theorem slToGL_injective (n : ℕ) : Function.Injective (slToGL n) :=
  Matrix.SpecialLinearGroup.toGL_injective

/-- The subgroup of `GL(n, ℤ)` consisting of good matrices. -/
def goodGLSubgroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ) where
  carrier := {g | IsGoodMatrix (g : Matrix (Fin n) (Fin n) ℤ)}
  mul_mem' ha hb := ha.mul hb
  one_mem' := IsGoodMatrix.one
  inv_mem' {g} hg := by
    have hinv : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
        Matrix (Fin n) (Fin n) ℤ) = (g : Matrix (Fin n) (Fin n) ℤ).adjugate := by
      have hmul := congr_arg
        (fun X ↦ ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
          Matrix (Fin n) (Fin n) ℤ) * X) hg.mul_adjugate
      simpa [← mul_assoc] using hmul.symm
    change IsGoodMatrix ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)
    rw [hinv]
    exact hg.adjugate

/-- Membership in `goodGLSubgroup n` is equivalent to `IsGoodMatrix` on the underlying matrix. -/
@[simp]
theorem mem_goodGLSubgroup_iff (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    g ∈ goodGLSubgroup n ↔ IsGoodMatrix (g : Matrix (Fin n) (Fin n) ℤ) :=
  Iff.rfl

/-- `goodGLSubgroup n` is the image of `goodSubgroup n` under `slToGL n`. -/
theorem goodGLSubgroup_eq_map_goodSubgroup (n : ℕ) :
    goodGLSubgroup n = (goodSubgroup n).map (slToGL n) := by
  ext g
  rw [mem_goodGLSubgroup_iff, Subgroup.mem_map]
  constructor
  · intro hg
    let s : Matrix.SpecialLinearGroup (Fin n) ℤ := ⟨g.1, hg.det_eq_one⟩
    refine ⟨s, ?_, Units.ext rfl⟩
    rw [mem_goodSubgroup_iff]
    exact hg
  · rintro ⟨s, hs, rfl⟩
    rw [mem_goodSubgroup_iff] at hs
    simpa using hs

/-- `goodGLSubgroup n` is the subgroup of `GL(n, ℤ)` generated by all step matrices. -/
theorem goodGLSubgroup_eq_closure (n : ℕ) :
    goodGLSubgroup n =
      Subgroup.closure
        {g : Matrix.GeneralLinearGroup (Fin n) ℤ |
          IsStepMatrix (g : Matrix (Fin n) (Fin n) ℤ)} := by
  rw [goodGLSubgroup_eq_map_goodSubgroup, goodSubgroup_def, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa using hs
  · intro hg
    let s : Matrix.SpecialLinearGroup (Fin n) ℤ := ⟨g.1, hg.det_eq_one⟩
    exact ⟨s, hg, Units.ext rfl⟩

/-- The subgroup of good matrices is contained in the subgroup of admissible matrices. -/
theorem goodGLSubgroup_le_admissibleSubgroup (n : ℕ) :
    goodGLSubgroup n ≤ admissibleSubgroup n := by
  intro g hg
  rw [mem_goodGLSubgroup_iff] at hg
  rw [mem_admissibleSubgroup_iff]
  exact hg.isAdmissibleMatrix

private lemma admissible_mul_diag_sign {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsAdmissibleMatrix A) (hB : IsAdmissibleMatrix B) (i : Fin n) :
    (if (A * B) i i % 4 = 1 then (0 : ZMod 2) else 1) =
      (if A i i % 4 = 1 then 0 else 1) + (if B i i % 4 = 1 then 0 else 1) := by
  have hmul_mod : (A * B) i i % 4 = (A i i * B i i) % 4 := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h4 : (4 : ℤ) ∣ ∑ k ∈ Finset.univ.erase i, A i k * B k i := by
      refine four_dvd_sum_univ _ _ fun k hk ↦ ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      obtain ⟨a, ha⟩ := hA.even_of_ne hki.symm
      obtain ⟨b, hb⟩ := hB.even_of_ne hki
      refine ⟨a * b, ?_⟩
      rw [ha, hb]
      ring
    obtain ⟨t, ht⟩ := h4
    rw [ht, Int.add_mul_emod_self_left]
  have hmul_ab : (A * B) i i % 4 = (A i i % 4 * (B i i % 4)) % 4 := by
    rw [hmul_mod, Int.mul_emod]
  rcases hA.emod_four_diag i with hA1 | hA3 <;>
    rcases hB.emod_four_diag i with hB1 | hB3
  · simp [hmul_ab, hA1, hB1]
  · simp [hmul_ab, hA1, hB3]
  · simp [hmul_ab, hA3, hB1]
  · simpa [hmul_ab, hA3, hB3] using (by decide : (0 : ZMod 2) = 1 + 1)

/-- Group homomorphism recording the residues of the diagonal entries of an admissible matrix
modulo `4` in `Fin n → Multiplicative (ZMod 2)`. -/
def admissibleSignHom (n : ℕ) :
    admissibleSubgroup n →* (Fin n → Multiplicative (ZMod 2)) where
  toFun g i :=
    Multiplicative.ofAdd
      (if ((g : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) i i % 4 = 1
        then 0 else 1)
  map_one' := by
    ext i
    simp
  map_mul' g₁ g₂ := by
    ext i
    have hg₁ : IsAdmissibleMatrix
        ((g₁ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) :=
      (mem_admissibleSubgroup_iff n g₁.1).mp g₁.2
    have hg₂ : IsAdmissibleMatrix
        ((g₂ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) :=
      (mem_admissibleSubgroup_iff n g₂.1).mp g₂.2
    change Multiplicative.ofAdd
        (if (((g₁ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *
            ((g₂ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)) i i % 4 = 1
          then (0 : ZMod 2) else 1) =
      Multiplicative.ofAdd
        (if ((g₁ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) i i % 4 = 1
          then (0 : ZMod 2) else 1) *
      Multiplicative.ofAdd
        (if ((g₂ : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) i i % 4 = 1
          then (0 : ZMod 2) else 1)
    rw [← ofAdd_add, admissible_mul_diag_sign hg₁ hg₂ i]

/-- Pointwise evaluation of `admissibleSignHom`. -/
@[simp]
theorem admissibleSignHom_apply (n : ℕ) (g : admissibleSubgroup n) (i : Fin n) :
    admissibleSignHom n g i =
      Multiplicative.ofAdd
        (if ((g : Matrix.GeneralLinearGroup (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) i i % 4 = 1
          then 0 else 1) := by
  unfold admissibleSignHom
  rfl

/-- The diagonal-sign homomorphism `admissibleSignHom n` is surjective onto
`Fin n → Multiplicative (ZMod 2)`. -/
theorem admissibleSignHom_surjective (n : ℕ) : Function.Surjective (admissibleSignHom n) := by
  intro v
  let s : Fin n → ℤ := fun i ↦ if v i = 1 then 1 else -1
  have hs : ∀ i : Fin n, s i = 1 ∨ s i = -1 := fun i ↦ by
    by_cases hi : v i = 1 <;> simp [s, hi]
  let D : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal s
  have hDD : D * D = 1 := diagonal_pm_one_mul_self s hs
  have hD_adm : IsAdmissibleMatrix D := isAdmissibleMatrix_diagonal_pm_one s hs
  let u : Matrix.GeneralLinearGroup (Fin n) ℤ := ⟨D, D, hDD, hDD⟩
  refine ⟨⟨u, (mem_admissibleSubgroup_iff n u).mpr hD_adm⟩, ?_⟩
  ext i
  rw [admissibleSignHom_apply]
  change Multiplicative.ofAdd (if D i i % 4 = 1 then (0 : ZMod 2) else 1) = v i
  by_cases hi : v i = 1
  · simp [D, s, hi]
  · have htoAdd : Multiplicative.toAdd (v i) = 1 := by
      have hne0 : Multiplicative.toAdd (v i) ≠ 0 := fun h ↦ hi (by simpa using h)
      let x : Fin 2 := Multiplicative.toAdd (v i)
      have hx : x.val = 1 := by
        have hxne : x.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
        have hxlt : x.val < 2 := x.isLt
        omega
      exact Fin.ext hx
    have hvi : v i = Multiplicative.ofAdd (1 : ZMod 2) := by
      simpa using congrArg Multiplicative.ofAdd htoAdd
    rw [hvi]
    simp [D, s, hi]

/-- The kernel of `admissibleSignHom n` is precisely `goodGLSubgroup n` inside
`admissibleSubgroup n`. -/
theorem admissibleSignHom_ker (n : ℕ) :
    (admissibleSignHom n).ker = (goodGLSubgroup n).subgroupOf (admissibleSubgroup n) := by
  ext ⟨g, hg⟩
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_goodGLSubgroup_iff]
  rw [mem_admissibleSubgroup_iff] at hg
  constructor
  · intro hker
    have hdiag : ∀ i : Fin n, (g : Matrix (Fin n) (Fin n) ℤ) i i % 4 = 1 := by
      intro i
      have hi := congrFun hker i
      rw [admissibleSignHom_apply] at hi
      by_contra hne
      simp [hne] at hi
    have hdet_mod : (g : Matrix (Fin n) (Fin n) ℤ).det % 4 = 1 :=
      det_emod_four_eq_one (fun _ _ hij ↦ hg.even_of_ne hij) hdiag
    have hdet : (g : Matrix (Fin n) (Fin n) ℤ).det = 1 := by
      rcases hg.det_eq_one_or_neg_one with h1 | hn1
      · exact h1
      · rw [hn1] at hdet_mod
        omega
    exact (isGoodMatrix_iff (g : Matrix (Fin n) (Fin n) ℤ)).mpr
      ⟨hdet, fun _ _ hij ↦ hg.even_of_ne hij, hdiag⟩
  · intro hgood
    ext i
    rw [admissibleSignHom_apply]
    simp [hgood.emod_four_diag i]

/-- `goodGLSubgroup n` is normal in `admissibleSubgroup n`. -/
scoped instance instNormalGoodGLSubgroupSubgroupOfAdmissible (n : ℕ) :
    ((goodGLSubgroup n).subgroupOf (admissibleSubgroup n)).Normal := by
  rw [← admissibleSignHom_ker n]
  exact MonoidHom.normal_ker (admissibleSignHom n)

/-- Quotient isomorphism identifying `admissibleSubgroup n / goodGLSubgroup n` with
`Fin n → Multiplicative (ZMod 2)`. -/
noncomputable def admissibleSubgroupQuotientEquiv (n : ℕ) :
    (admissibleSubgroup n ⧸ (goodGLSubgroup n).subgroupOf (admissibleSubgroup n)) ≃*
      (Fin n → Multiplicative (ZMod 2)) :=
  (QuotientGroup.quotientMulEquivOfEq (admissibleSignHom_ker n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (admissibleSignHom n)
      (admissibleSignHom_surjective n))

/-- Evaluation of `admissibleSubgroupQuotientEquiv` on a quotient coset. -/
@[simp]
theorem admissibleSubgroupQuotientEquiv_mk {n : ℕ} (g : admissibleSubgroup n) :
    admissibleSubgroupQuotientEquiv n
      (QuotientGroup.mk (s := (goodGLSubgroup n).subgroupOf (admissibleSubgroup n)) g) =
      admissibleSignHom n g := by
  unfold admissibleSubgroupQuotientEquiv
  rfl

/-- Inverse characterization of `admissibleSubgroupQuotientEquiv` on a quotient coset. -/
@[simp]
theorem admissibleSubgroupQuotientEquiv_symm_eq_mk_iff {n : ℕ}
    (s : Fin n → Multiplicative (ZMod 2)) (g : admissibleSubgroup n) :
    (admissibleSubgroupQuotientEquiv n).symm s =
      QuotientGroup.mk (s := (goodGLSubgroup n).subgroupOf (admissibleSubgroup n)) g ↔
      admissibleSignHom n g = s := by
  rw [MulEquiv.symm_apply_eq, admissibleSubgroupQuotientEquiv_mk, eq_comm]

/-- The subgroup of `n × n` good matrices has index `2 ^ n` inside `admissibleSubgroup n`. -/
theorem index_goodGLSubgroup_subgroupOf_admissibleSubgroup (n : ℕ) :
    ((goodGLSubgroup n).subgroupOf (admissibleSubgroup n)).index = 2 ^ n := by
  rw [Subgroup.index_eq_card, Nat.card_congr (admissibleSubgroupQuotientEquiv n).toEquiv,
    Nat.card_fun]
  have hcard2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd]
    change Nat.card (Fin 2) = 2
    exact Nat.card_fin 2
  rw [hcard2, Nat.card_fin]

/-- The relative index of `goodGLSubgroup n` in `admissibleSubgroup n` equals `2 ^ n`. -/
theorem relIndex_goodGLSubgroup_admissibleSubgroup (n : ℕ) :
    (goodGLSubgroup n).relIndex (admissibleSubgroup n) = 2 ^ n := by
  rw [Subgroup.relIndex]
  exact index_goodGLSubgroup_subgroupOf_admissibleSubgroup n

end AdmissibleCharacterizationAndIndex

/-! ### Main density-richness equivalence -/

section MainEquivalence

/-- Column `j` of `matrixOfConfig p` equals `p (j + 1) - p 0`. -/
@[simp]
theorem colPoint_matrixOfConfig {n d : ℕ} (p : ParticleConfig n d) (j : Fin n) :
    colPoint (matrixOfConfig p) j = p j.succ - p 0 := by
  ext r
  simp

private lemma dense_generatedAddSubgroup_of_isRich {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    (hrich : IsRich (configOfMatrix P)) :
    Dense (generatedAddSubgroup P : Set (ParticlePoint d)) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  let q : ParticleConfig n d := fun _ ↦ x
  obtain ⟨p', hp'reach, hp'dist⟩ := (isRich_iff_forall_lt _).mp hrich q hε
  refine ⟨p' 0, hball ?_, mem_generatedAddSubgroup_of_isReachable P hp'reach 0⟩
  rw [Metric.mem_ball]
  exact hp'dist 0

private lemma isRich_configOfMatrix_of_dense_orbit {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    (hdense : Dense (generatedAddSubgroup P : Set (ParticlePoint d)))
    (horbit : Dense (goodMatrixOrbit P)) :
    IsRich (configOfMatrix P) := by
  rw [isRich_iff_forall_lt]
  intro q ε hε
  have hopen : IsOpen (Metric.ball ((1 / 2 : ℝ) • q 0) (ε / 4)) := Metric.isOpen_ball
  have hne : (Metric.ball ((1 / 2 : ℝ) • q 0) (ε / 4)).Nonempty :=
    ⟨(1 / 2 : ℝ) • q 0, Metric.mem_ball_self (by linarith)⟩
  obtain ⟨x₀, hx₀_ball, hx₀_mem⟩ := hdense.inter_open_nonempty _ hopen hne
  rw [SetLike.mem_coe, mem_generatedAddSubgroup_iff] at hx₀_mem
  obtain ⟨w₀, rfl⟩ := hx₀_mem
  have hdist0 : dist ((2 : ℝ) • evalIntVec P w₀) (q 0) < ε / 2 := by
    have hq0 : q 0 = (2 : ℝ) • ((1 / 2 : ℝ) • q 0) := by
      rw [smul_smul]
      norm_num
    rw [hq0, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Metric.mem_ball, dist_eq_norm] at hx₀_ball
    linarith
  let Q : Matrix (Fin d) (Fin n) ℝ := matrixOfConfig q
  obtain ⟨A₀, hA₀_good, hA₀_dist⟩ :=
    (dense_goodMatrixOrbit_iff_forall_col P).mp horbit Q (half_pos hε)
  have hA₀_adm : IsAdmissibleMatrix A₀ := hA₀_good.isAdmissibleMatrix
  let p' : ParticleConfig n d :=
    shiftConfig (configOfMatrix (P * A₀.map Int.cast)) ((2 : ℝ) • evalIntVec P w₀)
  refine ⟨p', (isReachable_configOfMatrix_iff P p').mpr ⟨A₀, w₀, hA₀_adm, rfl⟩, fun i ↦ ?_⟩
  refine Fin.cases ?_ ?_ i
  · simpa [p'] using hdist0.trans (half_lt_self hε)
  · intro j
    have hq_succ : q j.succ = colPoint Q j + q 0 := by
      simp [Q]
    have hp'_succ : p' j.succ =
        colPoint (P * A₀.map Int.cast) j + (2 : ℝ) • evalIntVec P w₀ := by
      simp [p']
    rw [hp'_succ, hq_succ]
    have htri : dist (colPoint (P * A₀.map Int.cast) j + (2 : ℝ) • evalIntVec P w₀)
        (colPoint Q j + q 0) ≤
        dist (colPoint (P * A₀.map Int.cast) j) (colPoint Q j) +
          dist ((2 : ℝ) • evalIntVec P w₀) (q 0) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have hsub : (colPoint (P * A₀.map Int.cast) j + (2 : ℝ) • evalIntVec P w₀) -
          (colPoint Q j + q 0) =
          (colPoint (P * A₀.map Int.cast) j - colPoint Q j) +
            ((2 : ℝ) • evalIntVec P w₀ - q 0) := by
        abel
      rw [hsub]
      exact norm_add_le _ _
    linarith [htri, hA₀_dist j, hdist0]

/-- Origin-pinned characterization of richness (unconditional on dimensions): `configOfMatrix P` is
rich if and only if `generatedAddSubgroup P` is dense in `ParticlePoint d`. -/
theorem isRich_configOfMatrix_iff_dense_all {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    IsRich (configOfMatrix P) ↔
      Dense (generatedAddSubgroup P : Set (ParticlePoint d)) :=
  ⟨dense_generatedAddSubgroup_of_isRich P, fun hdense ↦
    isRich_configOfMatrix_of_dense_orbit P hdense
      (dense_goodMatrixOrbit_of_dense_generatedAddSubgroup P hdense)⟩

/-- For positive dimensions `d` and `n`, `configOfMatrix P` is rich if and only if
`generatedAddSubgroup P` is dense in `ParticlePoint d`. -/
theorem isRich_configOfMatrix_iff_dense {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (P : Matrix (Fin d) (Fin n) ℝ) :
    IsRich (configOfMatrix P) ↔
      Dense (generatedAddSubgroup P : Set (ParticlePoint d)) :=
  ⟨dense_generatedAddSubgroup_of_isRich P, fun hdense ↦
    isRich_configOfMatrix_of_dense_orbit P hdense
      ((dense_generatedAddSubgroup_iff_dense_goodMatrixOrbit hd hn P).mp hdense)⟩

/-- The additive subgroup of `ParticlePoint d` generated by the difference vectors
`p (j + 1) - p 0` (`j : Fin n`). -/
def differenceSubgroup {n d : ℕ} (p : ParticleConfig n d) : AddSubgroup (ParticlePoint d) :=
  AddSubgroup.closure (Set.range fun j : Fin n ↦ p j.succ - p 0)

/-- Unfolding lemma for `differenceSubgroup`. -/
theorem differenceSubgroup_def {n d : ℕ} (p : ParticleConfig n d) :
    differenceSubgroup p = AddSubgroup.closure (Set.range fun j : Fin n ↦ p j.succ - p 0) := by
  unfold differenceSubgroup
  rfl

/-- `differenceSubgroup p` equals `generatedAddSubgroup (matrixOfConfig p)`. -/
@[simp]
theorem differenceSubgroup_eq_generatedAddSubgroup {n d : ℕ} (p : ParticleConfig n d) :
    differenceSubgroup p = generatedAddSubgroup (matrixOfConfig p) := by
  have h : (fun j : Fin n ↦ p j.succ - p 0) = colPoint (matrixOfConfig p) := by
    funext j
    exact (colPoint_matrixOfConfig p j).symm
  rw [differenceSubgroup_def, generatedAddSubgroup_eq_closure_range_cols, h]

/-- `differenceSubgroup` of an origin-pinned configuration `configOfMatrix P` equals
`generatedAddSubgroup P`. -/
theorem differenceSubgroup_configOfMatrix {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) :
    differenceSubgroup (configOfMatrix P) = generatedAddSubgroup P := by
  rw [differenceSubgroup_eq_generatedAddSubgroup, matrixOfConfig_configOfMatrix]

/-- General richness criterion (unconditional on `n, d`): a configuration `p` is rich if and only
if its difference subgroup `differenceSubgroup p` is dense in `ParticlePoint d`. -/
theorem isRich_iff_dense_differenceSubgroup_all {n d : ℕ} (p : ParticleConfig n d) :
    IsRich p ↔ Dense (differenceSubgroup p : Set (ParticlePoint d)) := by
  rw [isRich_iff_originShift, ← configOfMatrix_matrixOfConfig, isRich_configOfMatrix_iff_dense_all,
    differenceSubgroup_eq_generatedAddSubgroup]

/-- For positive `n` and `d`, a configuration `p` is rich if and only if its difference subgroup
`differenceSubgroup p` is dense in `ParticlePoint d`. -/
theorem isRich_iff_dense_differenceSubgroup {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : ParticleConfig n d) :
    IsRich p ↔ Dense (differenceSubgroup p : Set (ParticlePoint d)) := by
  rw [isRich_iff_originShift, ← configOfMatrix_matrixOfConfig,
    isRich_configOfMatrix_iff_dense hd hn, differenceSubgroup_eq_generatedAddSubgroup]

/-- Simultaneous strict `ε`-approximation of all target configurations is possible from `p` if and
only if the additive group generated by `p 1 - p 0, ..., p n - p 0` is dense in `ParticlePoint d`.
-/
theorem forall_approx_reachable_iff_dense_differenceSubgroup {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : ParticleConfig n d) :
    (∀ (q : ParticleConfig n d) {ε : ℝ}, 0 < ε →
      ∃ p', IsReachable p p' ∧ ∀ i, dist (p' i) (q i) < ε) ↔
      Dense (AddSubgroup.closure (Set.range fun j : Fin n ↦ p j.succ - p 0) :
        Set (ParticlePoint d)) := by
  rw [← isRich_iff_forall_lt, ← differenceSubgroup_def]
  exact isRich_iff_dense_differenceSubgroup hn hd p

/-- Simultaneous non-strict `ε`-approximation of all target configurations is possible from `p` if
and only if the additive group generated by `p 1 - p 0, ..., p n - p 0` is dense in
`ParticlePoint d`. -/
theorem forall_approx_le_reachable_iff_dense_differenceSubgroup {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (p : ParticleConfig n d) :
    (∀ (q : ParticleConfig n d) {ε : ℝ}, 0 < ε →
      ∃ p', IsReachable p p' ∧ ∀ i, dist (p' i) (q i) ≤ ε) ↔
      Dense (AddSubgroup.closure (Set.range fun j : Fin n ↦ p j.succ - p 0) :
        Set (ParticlePoint d)) := by
  rw [← isRich_iff_forall_approx, ← differenceSubgroup_def]
  exact isRich_iff_dense_differenceSubgroup hn hd p

/-- For positive `d` and `n`, richness of `configOfMatrix P` is equivalent to density of the
good-matrix orbit `goodMatrixOrbit P`. -/
theorem isRich_iff_dense_goodMatrixOrbit {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (P : Matrix (Fin d) (Fin n) ℝ) :
    IsRich (configOfMatrix P) ↔ Dense (goodMatrixOrbit P) :=
  (isRich_configOfMatrix_iff_dense hd hn P).trans
    (dense_generatedAddSubgroup_iff_dense_goodMatrixOrbit hd hn P)

end MainEquivalence

/-! ### Non-vacuity and concrete benchmark witnesses -/

section ConcreteWitnesses

/-- A `1 × 2` real matrix with entries `1` and `√2`, witnessing a rich 3-particle configuration on
the real line. -/
noncomputable def irrationalPairMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 1 else Real.sqrt 2

/-- Entry `(0, 0)` of `irrationalPairMatrix` equals `1`. -/
@[simp]
theorem irrationalPairMatrix_zero_zero : irrationalPairMatrix 0 0 = 1 := by
  unfold irrationalPairMatrix
  simp

/-- Entry `(0, 1)` of `irrationalPairMatrix` equals `√2`. -/
@[simp]
theorem irrationalPairMatrix_zero_one : irrationalPairMatrix 0 1 = Real.sqrt 2 := by
  unfold irrationalPairMatrix
  simp

/-- Three particles on the real line at `0, 1, √2`. -/
noncomputable def irrationalTripleConfig : ParticleConfig 2 1 :=
  configOfMatrix irrationalPairMatrix

/-- Particle `0` of `irrationalTripleConfig` sits at `0`. -/
@[simp]
theorem irrationalTripleConfig_zero : irrationalTripleConfig 0 = 0 := by
  unfold irrationalTripleConfig
  simp

/-- Particle `1` of `irrationalTripleConfig` sits at `1`. -/
@[simp]
theorem irrationalTripleConfig_one :
    irrationalTripleConfig 1 = colPoint irrationalPairMatrix 0 := by
  unfold irrationalTripleConfig
  exact configOfMatrix_succ irrationalPairMatrix 0

/-- Particle `2` of `irrationalTripleConfig` sits at `√2`. -/
@[simp]
theorem irrationalTripleConfig_two :
    irrationalTripleConfig 2 = colPoint irrationalPairMatrix 1 := by
  unfold irrationalTripleConfig
  exact configOfMatrix_succ irrationalPairMatrix 1

/-- The additive subgroup of `ℝ` generated by `1` and `√2` is dense. -/
theorem dense_generatedAddSubgroup_irrationalPairMatrix :
    Dense (generatedAddSubgroup irrationalPairMatrix : Set (ParticlePoint 1)) := by
  rw [dense_generatedAddSubgroup_iff]
  intro w hw
  obtain ⟨k₁, hk₁⟩ := hw 0
  obtain ⟨k₂, hk₂⟩ := hw 1
  have h1 : w 0 = (k₁ : ℝ) := by
    simpa [Matrix.vecMul, dotProduct] using hk₁
  have h2 : w 0 * Real.sqrt 2 = (k₂ : ℝ) := by
    simpa [Matrix.vecMul, dotProduct] using hk₂
  have hw0 : w 0 = 0 := by
    by_contra hne
    have hsqrt : Real.sqrt 2 = (((k₂ : ℚ) / (k₁ : ℚ) : ℚ) : ℝ) := by
      push_cast
      rw [← h1, ← h2]
      field_simp [hne]
    exact irrational_sqrt_two ⟨(k₂ : ℚ) / (k₁ : ℚ), hsqrt.symm⟩
  ext i
  fin_cases i
  exact hw0

/-- The 3-particle configuration `(0, 1, √2)` on the real line is rich. -/
theorem isRich_irrationalTripleConfig : IsRich irrationalTripleConfig :=
  (isRich_configOfMatrix_iff_dense (by decide : 0 < 1) (by decide : 0 < 2)
    irrationalPairMatrix).mpr dense_generatedAddSubgroup_irrationalPairMatrix

/-- A `1 × 2` integer matrix with entries `1` and `2`, witnessing a non-rich 3-particle
configuration on the real line. -/
def integerPairMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then 1 else 2

/-- Entry `(0, 0)` of `integerPairMatrix` equals `1`. -/
@[simp]
theorem integerPairMatrix_zero_zero : integerPairMatrix 0 0 = 1 := by
  unfold integerPairMatrix
  simp

/-- Entry `(0, 1)` of `integerPairMatrix` equals `2`. -/
@[simp]
theorem integerPairMatrix_zero_one : integerPairMatrix 0 1 = 2 := by
  unfold integerPairMatrix
  simp

/-- The additive subgroup of `ℝ` generated by `1` and `2` is not dense. -/
theorem not_dense_generatedAddSubgroup_integerPairMatrix :
    ¬ Dense (generatedAddSubgroup integerPairMatrix : Set (ParticlePoint 1)) := by
  rw [not_dense_generatedAddSubgroup_iff]
  refine ⟨fun _ ↦ 1, ?_, fun j ↦ ?_⟩
  · intro h0
    exact one_ne_zero (congrFun h0 0)
  · fin_cases j
    · exact ⟨1, by simp [Matrix.vecMul, dotProduct]⟩
    · exact ⟨2, by simp [Matrix.vecMul, dotProduct]⟩

/-- The 3-particle configuration `(0, 1, 2)` on the real line is not rich. -/
theorem not_isRich_configOfMatrix_integerPairMatrix :
    ¬ IsRich (configOfMatrix integerPairMatrix) := by
  rw [isRich_configOfMatrix_iff_dense (by decide : 0 < 1) (by decide : 0 < 2)]
  exact not_dense_generatedAddSubgroup_integerPairMatrix

/-- For every positive `n`, `goodGLSubgroup n` is a proper subgroup of `admissibleSubgroup n`. -/
theorem goodGLSubgroup_lt_admissibleSubgroup {n : ℕ} (hn : 0 < n) :
    goodGLSubgroup n < admissibleSubgroup n := by
  refine lt_of_le_of_ne (goodGLSubgroup_le_admissibleSubgroup n) ?_
  intro heq
  let i₀ : Fin n := ⟨0, hn⟩
  let g : Matrix.GeneralLinearGroup (Fin n) ℤ :=
    ⟨elemMatrixFirst n i₀, elemMatrixFirst n i₀,
      elemMatrixFirst_mul_self n i₀, elemMatrixFirst_mul_self n i₀⟩
  have hg_adm : g ∈ admissibleSubgroup n := by
    rw [mem_admissibleSubgroup_iff]
    exact IsElemMatrix.isAdmissibleMatrix (Or.inl ⟨i₀, rfl⟩)
  have hg_good : g ∈ goodGLSubgroup n := by
    rw [heq]
    exact hg_adm
  rw [mem_goodGLSubgroup_iff] at hg_good
  have hmod : (elemMatrixFirst n i₀) i₀ i₀ % 4 = 1 := hg_good.emod_four_diag i₀
  have hval : (elemMatrixFirst n i₀) i₀ i₀ = -1 := by
    simp [elemMatrixFirst_apply]
  rw [hval] at hmod
  omega

end ConcreteWitnesses

end Papers.arxiv_2507_22471
