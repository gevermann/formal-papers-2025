module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad N. Nasser, "On extensions of the standard representation of the braid group to the Singular
Braid group", arXiv:2504.09256, https://arxiv.org/abs/2504.09256v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.KnotTheory.Burau.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Local Braid Representations and the Standard Representation

This module formalizes Section 2 (and the pure-braid commutator kernel remark from Section 4) of
Mohamad N. Nasser, *On extensions of the standard representation of the braid group to the
Singular Braid group* (`arXiv:2504.09256`, staged read-only at
`main.tex`).

## Main declarations

* `localBlockMatrix` and `generalLocalBlockMatrix`: block-diagonal matrix embeddings placing a
  `2 × 2` or `k × k` block (`k = m + 2 - n`) at consecutive indices `(i, …, i + k - 1)` inside an
  `n × n` or `m × m` matrix, with the identity matrix elsewhere.
* `IsLocalBraidRep` and `IsHomogeneousBraidRep`: local and homogeneous local matrix
  representations of `TauCeti.BraidGroup n` into `Matrix.GeneralLinearGroup (Fin m) R`.
* `laurentTUnit`: the indeterminate unit `t ∈ (LaurentPolynomial ℤ)ˣ`.
* `burauBraidRep`: the unreduced Burau representation
  `TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ)`.
* `fBraidRep`: the `F`-representation
  `TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin (n + 1)) (LaurentPolynomial ℤ)`,
  constructed via rank-one perturbations of the identity and proved to be homogeneous local.
* `standardBlock`, `standardGenMatrix`, `standardBraidRep`, `standardBraidRepLaurent`, and
  `standardBraidRepComplex`: the standard representation of `TauCeti.BraidGroup n` over an
  arbitrary commutative ring with a chosen unit `t : Rˣ`, specialized to `LaurentPolynomial ℤ` and
  `ℂ`.
* `IsIrreducibleMatrixRep`: irreducibility of a finite-dimensional matrix group representation
  over a field.
* `standardBraidRepComplex_isIrreducible_iff` and
  `not_standardBraidRepComplex_two_isIrreducible`: Sysoeva's irreducibility criterion
  `IsIrreducibleMatrixRep (standardBraidRepComplex n t) ↔ (t : ℂ) ≠ 1` for `n ≥ 3`, together with
  the `n = 2` counterexample showing `n ≥ 3` is necessary.
* `commutator_pureSubgroup_le_ker_standardBraidRep` and
  `not_injective_standardBraidRepLaurent`: the commutator subgroup of the pure braid group lies
  in the kernel of `standardBraidRep n t`, and `standardBraidRepLaurent n` is unfaithful for all
  `n ≥ 3`.

## Source correspondence

* Section 2 (lines 164–179): `generalLocalBlockMatrix`, `IsLocalBraidRep`, and
  `IsHomogeneousBraidRep` (Definition 4).
* Section 2, Definition 5 (lines 183–211): `localBlockMatrix` and block-embedding lemmas
  underlying Definition 5.
* Section 2, Definition 6 (lines 215–230): `burauBraidRep` (Definition 6).
* Section 2, Definition 7 (lines 232–248): `fBraidRep` (Definition 7).
* Section 2, Definition 8 (lines 255–270): `standardBlock`, `standardGenMatrix`, `standardBraidRep`,
  `standardBraidRepLaurent`, and `standardBraidRepComplex` (Definition 8).
* Section 2, Theorem 9 (lines 274–276): `IsIrreducibleMatrixRep`,
  `standardBraidRepComplex_isIrreducible_iff`, and `not_standardBraidRepComplex_two_isIrreducible`
  (Theorem 9).
* Section 2, Theorem 10 (lines 280–282) and Section 4 (line 640):
  `not_injective_standardBraidRepLaurent` (Theorem 10) and
  `commutator_pureSubgroup_le_ker_standardBraidRep`.

## Formalization Notes

* Theorem 9 (Section 2, line 274 of `main.tex`) omits the
  hypothesis `n ≥ 3` when stating that `ρ_S : B_n → GL_n(ℂ)` is irreducible if and only if
  `t ≠ 1`. For `n = 2` and any `t ∈ ℂˣ`, choosing `α ∈ ℂ` with `α ^ 2 = t` yields the proper
  nonzero `B_2`-invariant line spanned by `(α, 1)`
  (`not_standardBraidRepComplex_two_isIrreducible`). The equivalence holds for all `n ≥ 3`
  (`standardBraidRepComplex_isIrreducible_iff`).
-/

public section

open Matrix
open scoped commutatorElement

namespace Papers.arxiv_2504_09256

/-! ### Block Embeddings and Local Representations -/

/-- Embed a `2 × 2` matrix `M` into an `n × n` matrix at rows and columns `i` and `i + 1`, with
`1` on all remaining diagonal entries and `0` elsewhere. -/
def localBlockMatrix {R : Type*} [Zero R] [One R] (n i : ℕ) (hi : i + 1 < n)
    (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin n) (Fin n) R :=
  let i₀ : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  let i₁ : Fin n := ⟨i + 1, hi⟩
  Matrix.of fun a b ↦
    if a = i₀ then
      if b = i₀ then M 0 0 else if b = i₁ then M 0 1 else 0
    else if a = i₁ then
      if b = i₀ then M 1 0 else if b = i₁ then M 1 1 else 0
    else if a = b then 1 else 0

@[simp] theorem localBlockMatrix_apply_self {R : Type*} [Zero R] [One R] (n i : ℕ) (hi : i + 1 < n)
    (M : Matrix (Fin 2) (Fin 2) R) :
    localBlockMatrix n i hi M ⟨i, by omega⟩ ⟨i, by omega⟩ = M 0 0 := by
  simp [localBlockMatrix]

@[simp] theorem localBlockMatrix_apply_self_succ {R : Type*} [Zero R] [One R] (n i : ℕ)
    (hi : i + 1 < n) (M : Matrix (Fin 2) (Fin 2) R) :
    localBlockMatrix n i hi M ⟨i, by omega⟩ ⟨i + 1, hi⟩ = M 0 1 := by
  have hne : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨i, by omega⟩ := by simp [Fin.ext_iff]
  simp [localBlockMatrix, hne]

@[simp] theorem localBlockMatrix_apply_succ_self {R : Type*} [Zero R] [One R] (n i : ℕ)
    (hi : i + 1 < n) (M : Matrix (Fin 2) (Fin 2) R) :
    localBlockMatrix n i hi M ⟨i + 1, hi⟩ ⟨i, by omega⟩ = M 1 0 := by
  have hne : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨i, by omega⟩ := by simp [Fin.ext_iff]
  simp [localBlockMatrix, hne]

@[simp] theorem localBlockMatrix_apply_succ_succ {R : Type*} [Zero R] [One R] (n i : ℕ)
    (hi : i + 1 < n) (M : Matrix (Fin 2) (Fin 2) R) :
    localBlockMatrix n i hi M ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ = M 1 1 := by
  have hne : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨i, by omega⟩ := by simp [Fin.ext_iff]
  simp [localBlockMatrix, hne]

@[simp]
theorem localBlockMatrix_apply_of_not_mem {R : Type*} [Zero R] [One R] (n i : ℕ) (hi : i + 1 < n)
    (M : Matrix (Fin 2) (Fin 2) R) {a : Fin n} (ha : (a : ℕ) ≠ i ∧ (a : ℕ) ≠ i + 1)
    (b : Fin n) :
    localBlockMatrix n i hi M a b = if a = b then 1 else 0 := by
  have h0 : a ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h ↦ ha.1 (congrArg Fin.val h)
  have h1 : a ≠ ⟨i + 1, hi⟩ := fun h ↦ ha.2 (congrArg Fin.val h)
  simp [localBlockMatrix, h0, h1]

@[simp]
theorem localBlockMatrix_apply_of_not_mem_right {R : Type*} [Zero R] [One R]
    (n i : ℕ) (hi : i + 1 < n) (M : Matrix (Fin 2) (Fin 2) R) (a : Fin n) {b : Fin n}
    (hb : (b : ℕ) ≠ i ∧ (b : ℕ) ≠ i + 1) :
    localBlockMatrix n i hi M a b = if a = b then 1 else 0 := by
  have h0 : b ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h ↦ hb.1 (congrArg Fin.val h)
  have h1 : b ≠ ⟨i + 1, hi⟩ := fun h ↦ hb.2 (congrArg Fin.val h)
  by_cases ha0 : a = ⟨i, Nat.lt_of_succ_lt hi⟩
  · subst ha0
    simp [localBlockMatrix, h0, h1, h0.symm]
  · by_cases ha1 : a = ⟨i + 1, hi⟩
    · subst ha1
      simp [localBlockMatrix, h0, h1, h1.symm]
    · simp [localBlockMatrix, ha0, ha1]

/-- Embedding the `2 × 2` identity matrix via `localBlockMatrix` yields the `n × n` identity
matrix. -/
theorem localBlockMatrix_one {R : Type*} [Zero R] [One R] (n i : ℕ) (hi : i + 1 < n) :
    localBlockMatrix n i hi (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext a b
  simp only [localBlockMatrix, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | rfl

/-- Multiplying two `localBlockMatrix` embeddings sharing the same `{i, i + 1}` block multiplies
their underlying `2 × 2` matrices. -/
theorem localBlockMatrix_mul {R : Type*} [Semiring R] (n i : ℕ) (hi : i + 1 < n)
    (M N : Matrix (Fin 2) (Fin 2) R) :
    localBlockMatrix n i hi M * localBlockMatrix n i hi N = localBlockMatrix n i hi (M * N) := by
  ext a b
  rw [Matrix.mul_apply]
  let i₀ : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  let i₁ : Fin n := ⟨i + 1, hi⟩
  have hne : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases ha : (a : ℕ) = i ∨ (a : ℕ) = i + 1
  · have hsum :
        (∑ x : Fin n, localBlockMatrix n i hi M a x * localBlockMatrix n i hi N x b) =
          localBlockMatrix n i hi M a i₀ * localBlockMatrix n i hi N i₀ b +
            localBlockMatrix n i hi M a i₁ * localBlockMatrix n i hi N i₁ b := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin n)))]
      · rw [Finset.sum_pair hne.symm]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have hxr : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1 :=
          ⟨fun h ↦ hx.1 (Fin.ext h), fun h ↦ hx.2 (Fin.ext h)⟩
        rw [localBlockMatrix_apply_of_not_mem_right n i hi M a hxr]
        have hax : a ≠ x := by rintro rfl; omega
        simp [hax]
    rw [hsum]
    by_cases hb0 : b = i₀
    · subst hb0
      rcases ha with ha0 | ha1
      · have haeq : a = i₀ := Fin.ext ha0; subst haeq
        simp [i₀, i₁, Matrix.mul_apply, Fin.sum_univ_two]
      · have haeq : a = i₁ := Fin.ext ha1; subst haeq
        simp [i₀, i₁, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hb1 : b = i₁
      · subst hb1
        rcases ha with ha0 | ha1
        · have haeq : a = i₀ := Fin.ext ha0; subst haeq
          simp [i₀, i₁, Matrix.mul_apply, Fin.sum_univ_two]
        · have haeq : a = i₁ := Fin.ext ha1; subst haeq
          simp [i₀, i₁, Matrix.mul_apply, Fin.sum_univ_two]
      · have hb : (b : ℕ) ≠ i ∧ (b : ℕ) ≠ i + 1 :=
          ⟨fun h ↦ hb0 (Fin.ext h), fun h ↦ hb1 (Fin.ext h)⟩
        rw [localBlockMatrix_apply_of_not_mem_right n i hi N i₀ hb,
          localBlockMatrix_apply_of_not_mem_right n i hi N i₁ hb]
        rcases ha with ha0 | ha1
        · have haeq : a = i₀ := Fin.ext ha0; subst haeq
          rw [localBlockMatrix_apply_of_not_mem_right n i hi (M * N) i₀ hb]
          simp [Ne.symm hb0, Ne.symm hb1]
        · have haeq : a = i₁ := Fin.ext ha1; subst haeq
          rw [localBlockMatrix_apply_of_not_mem_right n i hi (M * N) i₁ hb]
          simp [Ne.symm hb0, Ne.symm hb1]
  · push Not at ha
    rw [localBlockMatrix_apply_of_not_mem n i hi (M * N) ha b]
    rw [Finset.sum_eq_single a]
    · rw [localBlockMatrix_apply_of_not_mem n i hi M ha a,
        localBlockMatrix_apply_of_not_mem n i hi N ha b]
      simp
    · intro x _ hxa
      rw [localBlockMatrix_apply_of_not_mem n i hi M ha x, ite_eq_right hxa.symm, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem

/-- Two `localBlockMatrix` embeddings on disjoint index pairs (`|i - j| ≥ 2`) commute. -/
theorem localBlockMatrix_mul_comm {R : Type*} [Semiring R] (n i j : ℕ)
    (hi : i + 1 < n) (hj : j + 1 < n) (hij : i + 2 ≤ j ∨ j + 2 ≤ i)
    (M N : Matrix (Fin 2) (Fin 2) R) :
    localBlockMatrix n i hi M * localBlockMatrix n j hj N =
      localBlockMatrix n j hj N * localBlockMatrix n i hi M := by
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases ha : (a : ℕ) = i ∨ (a : ℕ) = i + 1
  · have ha_not_j : (a : ℕ) ≠ j ∧ (a : ℕ) ≠ j + 1 := by omega
    have hrhs :
        (∑ x : Fin n, localBlockMatrix n j hj N a x * localBlockMatrix n i hi M x b) =
          localBlockMatrix n i hi M a b := by
      rw [Finset.sum_eq_single a]
      · rw [localBlockMatrix_apply_of_not_mem n j hj N ha_not_j a]; simp
      · intro x _ hxa
        rw [localBlockMatrix_apply_of_not_mem n j hj N ha_not_j x, ite_eq_right hxa.symm,
          zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    rw [hrhs]
    by_cases hb : (b : ℕ) = j ∨ (b : ℕ) = j + 1
    · have hb_not_i : (b : ℕ) ≠ i ∧ (b : ℕ) ≠ i + 1 := by omega
      rw [localBlockMatrix_apply_of_not_mem_right n i hi M a hb_not_i]
      have hab : a ≠ b := by rintro rfl; omega
      rw [ite_eq_right hab]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : (x : ℕ) = i ∨ (x : ℕ) = i + 1
      · have hx_not_j : (x : ℕ) ≠ j ∧ (x : ℕ) ≠ j + 1 := by omega
        rw [localBlockMatrix_apply_of_not_mem n j hj N hx_not_j b]
        have hxb : x ≠ b := by rintro rfl; omega
        simp [hxb]
      · push Not at hx
        rw [localBlockMatrix_apply_of_not_mem_right n i hi M a hx]
        have hax : a ≠ x := by rintro rfl; omega
        simp [hax]
    · push Not at hb
      rw [Finset.sum_eq_single b]
      · rw [localBlockMatrix_apply_of_not_mem_right n j hj N b hb]; simp
      · intro x _ hxb
        rw [localBlockMatrix_apply_of_not_mem_right n j hj N x hb, ite_eq_right hxb, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ b) hmem
  · push Not at ha
    have hlhs :
        (∑ x : Fin n, localBlockMatrix n i hi M a x * localBlockMatrix n j hj N x b) =
          localBlockMatrix n j hj N a b := by
      rw [Finset.sum_eq_single a]
      · rw [localBlockMatrix_apply_of_not_mem n i hi M ha a]; simp
      · intro x _ hxa
        rw [localBlockMatrix_apply_of_not_mem n i hi M ha x, ite_eq_right hxa.symm, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    rw [hlhs]
    by_cases hb : (b : ℕ) = i ∨ (b : ℕ) = i + 1
    · have hb_not_j : (b : ℕ) ≠ j ∧ (b : ℕ) ≠ j + 1 := by omega
      rw [localBlockMatrix_apply_of_not_mem_right n j hj N a hb_not_j]
      have hab : a ≠ b := by rintro rfl; omega
      rw [ite_eq_right hab]
      symm
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : (x : ℕ) = i ∨ (x : ℕ) = i + 1
      · have hx_not_j : (x : ℕ) ≠ j ∧ (x : ℕ) ≠ j + 1 := by omega
        rw [localBlockMatrix_apply_of_not_mem_right n j hj N a hx_not_j]
        have hax : a ≠ x := by rintro rfl; omega
        simp [hax]
      · push Not at hx
        rw [localBlockMatrix_apply_of_not_mem n i hi M hx b]
        have hxb : x ≠ b := by rintro rfl; omega
        simp [hxb]
    · push Not at hb
      rw [Finset.sum_eq_single b]
      · rw [localBlockMatrix_apply_of_not_mem n i hi M hb b]; simp
      · intro x _ hxb
        by_cases hx : (x : ℕ) = i ∨ (x : ℕ) = i + 1
        · have hx_not_j : (x : ℕ) ≠ j ∧ (x : ℕ) ≠ j + 1 := by omega
          rw [localBlockMatrix_apply_of_not_mem_right n j hj N a hx_not_j]
          have hax : a ≠ x := by rintro rfl; omega
          simp [hax]
        · push Not at hx
          rw [localBlockMatrix_apply_of_not_mem n i hi M hx b, ite_eq_right hxb, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ b) hmem

/-- Embed a `k × k` matrix `M` (where `k = m + 2 - n`, matching `m - n + 2` over `ℤ` for
`n ≤ m + 1`) as `I_i ⊕ M ⊕ I_{n - i - 2}` inside an `m × m` matrix. -/
def generalLocalBlockMatrix {R : Type*} [Zero R] [One R]
    (m n k i : ℕ) (hk : k = m + 2 - n) (hi : i < n - 1) (hn : n ≤ m + 1)
    (M : Matrix (Fin k) (Fin k) R) : Matrix (Fin m) (Fin m) R :=
  have hbounds : i + 2 ≤ n ∧ n ≤ m + 1 ∧ k = m + 2 - n := ⟨by omega, hn, hk⟩
  Matrix.of fun a b ↦
    if ha : i ≤ (a : ℕ) ∧ (a : ℕ) < i + k then
      if hb : i ≤ (b : ℕ) ∧ (b : ℕ) < i + k then
        M ⟨(a : ℕ) - i, by omega⟩ ⟨(b : ℕ) - i, by omega⟩
      else 0
    else if a = b then 1 else 0

/-- At the boundary `n = m + 1`, `k = m + 2 - n = 1` and `generalLocalBlockMatrix` embeds a
`1 × 1` matrix `M` at diagonal position `i`. -/
theorem generalLocalBlockMatrix_one_eq_diagonal {R : Type*} [Zero R] [One R]
    (m i : ℕ) (hi : i < m) (M : Matrix (Fin 1) (Fin 1) R) :
    generalLocalBlockMatrix m (m + 1) 1 i (by omega) (by omega) (by omega) M =
      Matrix.diagonal (fun a : Fin m ↦ if (a : ℕ) = i then M 0 0 else 1) := by
  ext a b
  have hiff (x : ℕ) : (i ≤ x ∧ x < i + 1) ↔ x = i := by omega
  simp only [generalLocalBlockMatrix, Matrix.of_apply, Matrix.diagonal_apply, hiff]
  by_cases ha : (a : ℕ) = i
  · by_cases hb : (b : ℕ) = i
    · have hab : a = b := Fin.ext (ha.trans hb.symm)
      subst hab
      simp [ha, Fin.eq_zero]
    · have hab : a ≠ b := fun h ↦ hb (ha ▸ congrArg Fin.val h.symm)
      simp [ha, hb, hab]
  · by_cases hab : a = b
    · subst hab
      simp [ha]
    · simp [ha, hab]

/-- When `m = n` and `k = 2`, `generalLocalBlockMatrix` coincides with `localBlockMatrix`. -/
theorem generalLocalBlockMatrix_two_eq_localBlockMatrix {R : Type*} [Zero R] [One R]
    (n i : ℕ) (hi : i < n - 1) (M : Matrix (Fin 2) (Fin 2) R) :
    generalLocalBlockMatrix n n 2 i (by omega) hi (by omega) M =
      localBlockMatrix n i (by omega) M := by
  ext a b
  simp only [generalLocalBlockMatrix, localBlockMatrix, Matrix.of_apply, Fin.ext_iff]
  by_cases ha0 : (a : ℕ) = i
  · by_cases hb0 : (b : ℕ) = i
    · simp [ha0, hb0]
    · by_cases hb1 : (b : ℕ) = i + 1
      · simp [ha0, hb1]
      · simp [ha0, hb0, hb1, eq_false (by omega : ¬ (i ≤ (b : ℕ) ∧ (b : ℕ) < i + 2))]
  · by_cases ha1 : (a : ℕ) = i + 1
    · by_cases hb0 : (b : ℕ) = i
      · simp [ha1, hb0]
      · by_cases hb1 : (b : ℕ) = i + 1
        · simp [ha1, hb1]
        · simp [ha1, hb0, hb1, eq_false (by omega : ¬ (i ≤ (b : ℕ) ∧ (b : ℕ) < i + 2))]
    · simp [ha0, ha1, eq_false (by omega : ¬ (i ≤ (a : ℕ) ∧ (a : ℕ) < i + 2))]

/-- A braid group representation `ρ : BraidGroup n →* GL_m(R)` is *local* if each generator `σ_i`
acts via `I_i ⊕ M_i ⊕ I_{n - i - 2}` for some `M_i ∈ GL_k(R)` with `k = m + 2 - n`. -/
def IsLocalBraidRep {R : Type*} [CommRing R] {m n : ℕ}
    (ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin m) R) : Prop :=
  ∃ (k : ℕ) (hk : k = m + 2 - n) (hn : n ≤ m + 1)
    (M : Fin (n - 1) → Matrix.GeneralLinearGroup (Fin k) R),
    ∀ i : Fin (n - 1),
      (ρ (TauCeti.BraidGroup.sigma i) : Matrix (Fin m) (Fin m) R) =
        generalLocalBlockMatrix m n k i hk i.isLt hn (M i : Matrix (Fin k) (Fin k) R)

/-- A braid group representation `ρ : BraidGroup n →* GL_m(R)` is *homogeneous* (local) if all
generators `σ_i` act via the same block `M ∈ GL_k(R)` (`k = m + 2 - n`). -/
def IsHomogeneousBraidRep {R : Type*} [CommRing R] {m n : ℕ}
    (ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin m) R) : Prop :=
  ∃ (k : ℕ) (hk : k = m + 2 - n) (hn : n ≤ m + 1)
    (M : Matrix.GeneralLinearGroup (Fin k) R),
    ∀ i : Fin (n - 1),
      (ρ (TauCeti.BraidGroup.sigma i) : Matrix (Fin m) (Fin m) R) =
        generalLocalBlockMatrix m n k i hk i.isLt hn (M : Matrix (Fin k) (Fin k) R)

/-- Every homogeneous braid representation is local. -/
theorem IsHomogeneousBraidRep.isLocalBraidRep {R : Type*} [CommRing R] {m n : ℕ}
    {ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin m) R}
    (h : IsHomogeneousBraidRep ρ) : IsLocalBraidRep ρ := by
  rcases h with ⟨k, hk, hn, M, hM⟩
  exact ⟨k, hk, hn, fun _ ↦ M, hM⟩

private theorem isHomogeneousBraidRep_of_localBlockMatrix {R : Type*} [CommRing R] {n : ℕ}
    {ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    (M : Matrix.GeneralLinearGroup (Fin 2) R)
    (hM : ∀ i : Fin (n - 1),
      (ρ (TauCeti.BraidGroup.sigma i) : Matrix (Fin n) (Fin n) R) =
        localBlockMatrix n i (by omega) (M : Matrix (Fin 2) (Fin 2) R)) :
    IsHomogeneousBraidRep ρ := by
  refine ⟨2, by omega, by omega, M, fun i ↦ ?_⟩
  rw [hM i, generalLocalBlockMatrix_two_eq_localBlockMatrix n i i.isLt]

/-! ### The Burau, F-, and Standard Representations -/

/-- The Laurent-polynomial unit `t ∈ (LaurentPolynomial ℤ)ˣ` with inverse `t⁻¹`. -/
noncomputable def laurentTUnit : (LaurentPolynomial ℤ)ˣ :=
  Units.mkOfMulEqOne (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) (by
    rw [← LaurentPolynomial.T_add]
    simp)

@[simp] theorem coe_laurentTUnit :
    (laurentTUnit : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 := by
  rw [laurentTUnit]; rfl

@[simp] theorem coe_inv_laurentTUnit :
    ((laurentTUnit⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (-1) := by
  rw [laurentTUnit]; rfl

/-- The `2 × 2` Burau block `[[1 - t, t], [1, 0]]`. -/
def burauBlock {R : Type*} [Ring R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b ↦ if a = 0 then (if b = 0 then 1 - t else t) else (if b = 0 then 1 else 0)

/-- The unreduced Burau representation
`ρ_B : BraidGroup n →* GL_n(ℤ[t^{± 1}])`. -/
noncomputable def burauBraidRep (n : ℕ) :
    TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ) :=
  TauCeti.KnotTheory.burau n laurentTUnit

/-- On each elementary braid `σ_i`, `burauBraidRep n` acts by embedding `burauBlock t` at
indices `(i, i + 1)`. -/
theorem coe_burauBraidRep_sigma (n : ℕ) (i : Fin (n - 1)) :
    (burauBraidRep n (TauCeti.BraidGroup.sigma i) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) =
      localBlockMatrix n i (by omega) (burauBlock (laurentTUnit : LaurentPolynomial ℤ)) := by
  rw [burauBraidRep, TauCeti.KnotTheory.burau_sigma, TauCeti.KnotTheory.coe_burauGL]
  ext a b
  by_cases ha0 : (a : ℕ) = i
  · have haeq : a = TauCeti.BraidGroup.strand i := Fin.ext (by simp [ha0])
    have hs0 : TauCeti.BraidGroup.strand i = ⟨i, by omega⟩ := Fin.ext (by simp)
    have hs1 : TauCeti.BraidGroup.strandSucc i = ⟨i + 1, by omega⟩ := Fin.ext (by simp)
    rw [haeq]
    by_cases hb0 : (b : ℕ) = i
    · have hbeq : b = TauCeti.BraidGroup.strand i := Fin.ext (by simp [hb0])
      rw [hbeq, TauCeti.KnotTheory.burauMatrix_apply_strand_strand, hs0]
      simp [localBlockMatrix, burauBlock]
    · by_cases hb1 : (b : ℕ) = i + 1
      · have hbeq : b = TauCeti.BraidGroup.strandSucc i := Fin.ext (by simp [hb1])
        rw [hbeq, TauCeti.KnotTheory.burauMatrix_apply_strand_strandSucc, hs0, hs1]
        simp [localBlockMatrix, burauBlock]
      · have hne1 : b ≠ TauCeti.BraidGroup.strand i :=
          fun h ↦ hb0 (by simpa using congrArg Fin.val h)
        have hne2 : b ≠ TauCeti.BraidGroup.strandSucc i :=
          fun h ↦ hb1 (by simpa using congrArg Fin.val h)
        rw [TauCeti.KnotTheory.burauMatrix_apply, TauCeti.KnotTheory.burauRow_apply,
          ite_eq_right hne1, ite_eq_right hne2]
        have hne3 : (⟨i, by omega⟩ : Fin n) ≠ b := fun h ↦ hb0 (congrArg Fin.val h.symm)
        have hne4 : (⟨i + 1, by omega⟩ : Fin n) ≠ b := fun h ↦ hb1 (congrArg Fin.val h.symm)
        have hne5 : b ≠ ⟨i, by omega⟩ := hne3.symm
        have hne6 : b ≠ ⟨i + 1, by omega⟩ := hne4.symm
        rw [hs0]
        simp [localBlockMatrix, hne3, hne5, hne6]
  · by_cases ha1 : (a : ℕ) = i + 1
    · have haeq : a = TauCeti.BraidGroup.strandSucc i := Fin.ext (by simp [ha1])
      have hs0 : TauCeti.BraidGroup.strand i = ⟨i, by omega⟩ := Fin.ext (by simp)
      have hs1 : TauCeti.BraidGroup.strandSucc i = ⟨i + 1, by omega⟩ := Fin.ext (by simp)
      rw [haeq]
      by_cases hb0 : (b : ℕ) = i
      · have hbeq : b = TauCeti.BraidGroup.strand i := Fin.ext (by simp [hb0])
        rw [hbeq, TauCeti.KnotTheory.burauMatrix_apply_strandSucc_strand, hs0, hs1]
        simp [localBlockMatrix, burauBlock]
      · by_cases hb1 : (b : ℕ) = i + 1
        · have hbeq : b = TauCeti.BraidGroup.strandSucc i := Fin.ext (by simp [hb1])
          rw [hbeq, TauCeti.KnotTheory.burauMatrix_apply_strandSucc_strandSucc, hs1]
          simp [localBlockMatrix, burauBlock]
        · have hne1 : b ≠ TauCeti.BraidGroup.strand i :=
            fun h ↦ hb0 (by simpa using congrArg Fin.val h)
          have hne2 : b ≠ TauCeti.BraidGroup.strandSucc i :=
            fun h ↦ hb1 (by simpa using congrArg Fin.val h)
          rw [TauCeti.KnotTheory.burauMatrix_apply, TauCeti.KnotTheory.burauRow_apply,
            ite_eq_right hne1, ite_eq_right hne2]
          have hne0 : (⟨i + 1, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := by simp [Fin.ext_iff]
          have hne3 : (⟨i + 1, by omega⟩ : Fin n) ≠ b := fun h ↦ hb1 (congrArg Fin.val h.symm)
          have hne4 : (⟨i, by omega⟩ : Fin n) ≠ b := fun h ↦ hb0 (congrArg Fin.val h.symm)
          have hne5 : b ≠ ⟨i, by omega⟩ := hne4.symm
          have hne6 : b ≠ ⟨i + 1, by omega⟩ := hne3.symm
          rw [hs1]
          simp [localBlockMatrix, hne0, hne3, hne5, hne6]
    · have hne1 : a ≠ TauCeti.BraidGroup.strand i :=
        fun h ↦ ha0 (by simpa using congrArg Fin.val h)
      have hne2 : a ≠ TauCeti.BraidGroup.strandSucc i :=
        fun h ↦ ha1 (by simpa using congrArg Fin.val h)
      rw [TauCeti.KnotTheory.burauMatrix_apply_of_ne _ i hne1 hne2 b,
        localBlockMatrix_apply_of_not_mem n i (by omega) _ ⟨ha0, ha1⟩ b]

/-- The Burau representation is homogeneous local. -/
theorem isHomogeneousBraidRep_burauBraidRep (n : ℕ) :
    IsHomogeneousBraidRep (burauBraidRep n) := by
  let M : Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ) :=
    TauCeti.KnotTheory.burauGL laurentTUnit ⟨0, Nat.zero_lt_one⟩
  refine isHomogeneousBraidRep_of_localBlockMatrix M fun i ↦ ?_
  rw [coe_burauBraidRep_sigma]
  congr 1
  have hs0 : (0 : Fin 2) =
      TauCeti.BraidGroup.strand (n := 2) ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by simp)
  have hs1 : (1 : Fin 2) =
      TauCeti.BraidGroup.strandSucc (n := 2) ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by simp)
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · dsimp only [M]
    simp only [burauBlock, Matrix.of_apply, Fin.zero_eta, ↓reduceIte]
    rw [TauCeti.KnotTheory.coe_burauGL, hs0]
    exact (TauCeti.KnotTheory.burauMatrix_apply_strand_strand (n := 2)
      (laurentTUnit : LaurentPolynomial ℤ) ⟨0, Nat.zero_lt_one⟩).symm
  · dsimp only [M]
    simp only [burauBlock, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte]
    rw [TauCeti.KnotTheory.coe_burauGL, hs0, hs1]
    exact (TauCeti.KnotTheory.burauMatrix_apply_strand_strandSucc (n := 2)
      (laurentTUnit : LaurentPolynomial ℤ) ⟨0, Nat.zero_lt_one⟩).symm
  · dsimp only [M]
    simp only [burauBlock, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte]
    norm_num
    rw [hs0, hs1]
    exact (TauCeti.KnotTheory.burauMatrix_apply_strandSucc_strand (n := 2)
      (laurentTUnit : LaurentPolynomial ℤ) ⟨0, Nat.zero_lt_one⟩).symm
  · dsimp only [M]
    simp only [burauBlock, Matrix.of_apply, Fin.mk_one, one_ne_zero, ↓reduceIte]
    rw [TauCeti.KnotTheory.coe_burauGL, hs1]
    exact (TauCeti.KnotTheory.burauMatrix_apply_strandSucc_strandSucc (n := 2)
      (laurentTUnit : LaurentPolynomial ℤ) ⟨0, Nat.zero_lt_one⟩).symm

/-- The Burau representation is local. -/
theorem isLocalBraidRep_burauBraidRep (n : ℕ) : IsLocalBraidRep (burauBraidRep n) :=
  (isHomogeneousBraidRep_burauBraidRep n).isLocalBraidRep

/-- The `3 × 3` defining block `[[1, 1, 0], [0, -t, 0], [0, t, 1]]` of the `F`-representation. -/
def fBlock {R : Type*} [Ring R] (t : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun a b ↦
    if a = 0 then (if b = 0 then 1 else if b = 1 then 1 else 0)
    else if a = 1 then (if b = 1 then -t else 0)
    else (if b = 1 then t else if b = 2 then 1 else 0)

private def fCol {R : Type*} [Ring R] {n : ℕ} (t : R) (i : Fin (n - 1)) : Fin (n + 1) → R :=
  Pi.single ⟨i, by omega⟩ 1 - Pi.single ⟨i + 1, by omega⟩ (t + 1) + Pi.single ⟨i + 2, by omega⟩ t

private def fRow (R : Type*) [Ring R] {n : ℕ} (i : Fin (n - 1)) : Fin (n + 1) → R :=
  Pi.single ⟨i + 1, by omega⟩ 1

private def fMatrix {R : Type*} [Ring R] {n : ℕ} (t : R) (i : Fin (n - 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  1 + Matrix.vecMulVec (fCol t i) (fRow R i)

private theorem fRow_dotProduct_fCol_self {R : Type*} [Ring R] {n : ℕ} (t : R)
    (i : Fin (n - 1)) : fRow R i ⬝ᵥ fCol t i = -(t + 1) := by
  simp only [fRow, fCol, dotProduct]
  rw [Finset.sum_eq_single ⟨i + 1, by omega⟩]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem fRow_dotProduct_fCol_of_succ {R : Type*} [Ring R] {n : ℕ} (t : R)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) : fRow R i ⬝ᵥ fCol t j = 1 := by
  simp only [fRow, fCol, dotProduct]
  rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩]
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
    (split_ifs; all_goals first | contradiction | omega | noncomm_ring)
  · intro x _ hx; simp [Ne.symm hx]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem fRow_dotProduct_fCol_of_succ_rev {R : Type*} [Ring R] {n : ℕ} (t : R)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) : fRow R j ⬝ᵥ fCol t i = t := by
  simp only [fRow, fCol, dotProduct]
  rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, by omega⟩]
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
    (split_ifs; all_goals first | contradiction | omega | noncomm_ring)
  · intro x _ hx; simp [Ne.symm hx]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem fRow_dotProduct_fCol_of_not_adj {R : Type*} [Ring R] {n : ℕ} (t : R)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    fRow R i ⬝ᵥ fCol t j = 0 := by
  simp only [fRow, fCol, dotProduct]
  rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩]
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
    (split_ifs; all_goals first | contradiction | omega | noncomm_ring)
  · intro x _ hx; simp [Ne.symm hx]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem fMatrix_mul_comm {R : Type*} [CommRing R] {n : ℕ} (t : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    fMatrix t i * fMatrix t j = fMatrix t j * fMatrix t i := by
  simp only [fMatrix, add_mul, mul_add, one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec,
    fRow_dotProduct_fCol_of_not_adj t h, fRow_dotProduct_fCol_of_not_adj t h.symm, zero_smul,
    Matrix.vecMulVec_zero, add_zero]
  abel

private theorem fMatrix_braid {R : Type*} [CommRing R] {n : ℕ} (t : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    fMatrix t i * fMatrix t j * fMatrix t i = fMatrix t j * fMatrix t i * fMatrix t j := by
  suffices hfwd : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fMatrix t i * fMatrix t j * fMatrix t i = fMatrix t j * fMatrix t i * fMatrix t j by
    rcases h with h | h
    · exact hfwd h
    · exact (hfwd h).symm
  intro i j h
  have hii := fRow_dotProduct_fCol_self (R := R) t i
  have hjj := fRow_dotProduct_fCol_self (R := R) t j
  have hij := fRow_dotProduct_fCol_of_succ (R := R) t h
  have hji := fRow_dotProduct_fCol_of_succ_rev (R := R) t h
  simp only [fMatrix, add_mul, mul_add, one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul, smul_mul_assoc, smul_smul, hii, hjj, hij, hji]
  module

private theorem fMatrix_mul_inv {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ) (i : Fin (n - 1)) :
    fMatrix (t : R) i *
      (1 + ((t⁻¹ : Rˣ) : R) • Matrix.vecMulVec (fCol (t : R) i) (fRow R i)) = 1 := by
  have hb : Matrix.vecMulVec (fCol (t : R) i) (fRow R i) *
      Matrix.vecMulVec (fCol (t : R) i) (fRow R i) =
      -((t : R) + 1) • Matrix.vecMulVec (fCol (t : R) i) (fRow R i) := by
    rw [Matrix.vecMulVec_mul_vecMulVec, fRow_dotProduct_fCol_self, Matrix.vecMulVec_smul]
  have hc : ((t⁻¹ : Rˣ) : R) * -((t : R) + 1) = -1 - ((t⁻¹ : Rˣ) : R) := by
    calc ((t⁻¹ : Rˣ) : R) * -((t : R) + 1)
        = -(((t⁻¹ : Rˣ) : R) * (t : R) + ((t⁻¹ : Rˣ) : R)) := by ring
      _ = -1 - ((t⁻¹ : Rˣ) : R) := by rw [Units.inv_mul]; ring
  simp only [fMatrix, add_mul, mul_add, one_mul, mul_one, mul_smul_comm, hb]
  rw [smul_add, smul_smul, hc, sub_smul, neg_smul, one_smul]
  abel

private def fGenGL {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ) (i : Fin (n - 1)) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) R where
  val := fMatrix (t : R) i
  inv := 1 + ((t⁻¹ : Rˣ) : R) • Matrix.vecMulVec (fCol (t : R) i) (fRow R i)
  val_inv := fMatrix_mul_inv t i
  inv_val := mul_eq_one_comm.mp (fMatrix_mul_inv t i)

private theorem fMatrix_eq_generalLocalBlockMatrix {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) :
    fMatrix t i =
      generalLocalBlockMatrix (n + 1) n 3 i (by omega) i.isLt (by omega) (fBlock t) := by
  ext a b
  simp only [fMatrix, fCol, fRow, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    Pi.add_apply, Pi.sub_apply, Pi.single_apply, generalLocalBlockMatrix, Matrix.of_apply]
  by_cases ha : (i : ℕ) ≤ (a : ℕ) ∧ (a : ℕ) < (i : ℕ) + 3
  · rw [dite_eq_left_of_eq_true (eq_true ha)]
    by_cases hb : (i : ℕ) ≤ (b : ℕ) ∧ (b : ℕ) < (i : ℕ) + 3
    · rw [dite_eq_left_of_eq_true (eq_true hb)]
      obtain ⟨u, hu⟩ : ∃ u : Fin 3, (u : ℕ) = (a : ℕ) - i := ⟨⟨(a : ℕ) - i, by omega⟩, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v : Fin 3, (v : ℕ) = (b : ℕ) - i := ⟨⟨(b : ℕ) - i, by omega⟩, rfl⟩
      have hu_eq : (⟨(a : ℕ) - i, by omega⟩ : Fin 3) = u := Fin.ext hu.symm
      have hv_eq : (⟨(b : ℕ) - i, by omega⟩ : Fin 3) = v := Fin.ext hv.symm
      rw [hu_eq, hv_eq]
      have hau : (a : ℕ) = i + u := by omega
      have hbv : (b : ℕ) = i + v := by omega
      fin_cases u <;> fin_cases v <;>
        (dsimp only;
         simp only [Fin.ext_iff, fBlock, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
           hau, hbv, zero_ne_one, one_ne_zero, ↓reduceIte];
         split_ifs <;> first | contradiction | omega | ring)
    · rw [dite_eq_right_of_eq_false (eq_false hb)]
      have hab : a ≠ b := by rintro rfl; exact hb ha
      have hbne : b ≠ ⟨(i : ℕ) + 1, by omega⟩ := fun h ↦ hb (by simp [h])
      simp [hab, hbne]
  · rw [dite_eq_right_of_eq_false (eq_false ha)]
    have hne0 : a ≠ ⟨(i : ℕ), by omega⟩ := fun h ↦ ha (by simp [h])
    have hne1 : a ≠ ⟨(i : ℕ) + 1, by omega⟩ := fun h ↦ ha (by simp [h])
    have hne2 : a ≠ ⟨(i : ℕ) + 2, by omega⟩ := fun h ↦ ha (by simp [h])
    simp [hne0, hne1, hne2]

/-- The `F`-representation `ρ_F : BraidGroup n →* GL_{n+1}(ℤ[t^{± 1}])`, sending each elementary
braid `σ_i` to `I_i ⊕ fBlock t ⊕ I_{n - i - 2}`. -/
noncomputable def fBraidRep (n : ℕ) :
    TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin (n + 1)) (LaurentPolynomial ℤ) :=
  TauCeti.BraidGroup.lift (fGenGL n laurentTUnit)
    (fun h ↦ Units.ext (fMatrix_mul_comm _ h))
    (fun h ↦ Units.ext (fMatrix_braid _ h))

@[simp]
theorem coe_fBraidRep_sigma (n : ℕ) (i : Fin (n - 1)) :
    (fBraidRep n (TauCeti.BraidGroup.sigma i) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) (LaurentPolynomial ℤ)) =
      generalLocalBlockMatrix (n + 1) n 3 i (by omega) i.isLt (by omega)
        (fBlock (laurentTUnit : LaurentPolynomial ℤ)) := by
  rw [fBraidRep, TauCeti.BraidGroup.lift_sigma]
  exact fMatrix_eq_generalLocalBlockMatrix n _ i

/-- The `F`-representation is homogeneous local. -/
theorem isHomogeneousBraidRep_fBraidRep (n : ℕ) : IsHomogeneousBraidRep (fBraidRep n) := by
  let M : Matrix.GeneralLinearGroup (Fin 3) (LaurentPolynomial ℤ) :=
    fGenGL 2 laurentTUnit ⟨0, Nat.zero_lt_one⟩
  refine ⟨3, by omega, by omega, M, fun i ↦ ?_⟩
  rw [coe_fBraidRep_sigma]
  congr 1
  have hM : (M : Matrix (Fin 3) (Fin 3) (LaurentPolynomial ℤ)) =
      fBlock (laurentTUnit : LaurentPolynomial ℤ) := by
    apply Matrix.ext
    intro a b
    simpa [M, fGenGL, generalLocalBlockMatrix] using
      congrFun₂ (fMatrix_eq_generalLocalBlockMatrix 2
        (laurentTUnit : LaurentPolynomial ℤ) ⟨0, Nat.zero_lt_one⟩) a b
  exact hM.symm

/-- The `F`-representation is local. -/
theorem isLocalBraidRep_fBraidRep (n : ℕ) : IsLocalBraidRep (fBraidRep n) :=
  (isHomogeneousBraidRep_fBraidRep n).isLocalBraidRep

/-- The `2 × 2` defining block `[[0, t], [1, 0]]` of the standard representation. -/
def standardBlock {R : Type*} [Zero R] [One R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b ↦ if a = 0 then (if b = 0 then 0 else t) else (if b = 0 then 1 else 0)

@[simp] theorem standardBlock_apply_zero_zero {R : Type*} [Zero R] [One R] (t : R) :
    standardBlock t 0 0 = 0 := by rfl
@[simp] theorem standardBlock_apply_zero_one {R : Type*} [Zero R] [One R] (t : R) :
    standardBlock t 0 1 = t := by rfl
@[simp] theorem standardBlock_apply_one_zero {R : Type*} [Zero R] [One R] (t : R) :
    standardBlock t 1 0 = 1 := by rfl
@[simp] theorem standardBlock_apply_one_one {R : Type*} [Zero R] [One R] (t : R) :
    standardBlock t 1 1 = 0 := by rfl

private def standardBlockInv {R : Type*} [CommRing R] (t : Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b ↦
    if a = 0 then (if b = 0 then 0 else 1) else (if b = 0 then ((t⁻¹ : Rˣ) : R) else 0)

private theorem standardBlock_mul_inv {R : Type*} [CommRing R] (t : Rˣ) :
    standardBlock (t : R) * standardBlockInv t = 1 := by
  have h1 : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [standardBlock, standardBlockInv, Matrix.mul_apply, Fin.sum_univ_two, h1]

private theorem standardBlockInv_mul {R : Type*} [CommRing R] (t : Rˣ) :
    standardBlockInv t * standardBlock (t : R) = 1 := by
  have h1 : ((t⁻¹ : Rˣ) : R) * (t : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [standardBlock, standardBlockInv, Matrix.mul_apply, Fin.sum_univ_two, h1]

/-- The `n × n` matrix of an elementary braid `σ_i` under the standard representation at
parameter `t`. -/
def standardGenMatrix {R : Type*} [Zero R] [One R] (n : ℕ) (t : R) (i : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) R :=
  localBlockMatrix n i (by omega) (standardBlock t)

theorem standardGenMatrix_def {R : Type*} [Zero R] [One R] (n : ℕ) (t : R) (i : Fin (n - 1)) :
    standardGenMatrix n t i = localBlockMatrix n i (by omega) (standardBlock t) := by rfl
@[simp] theorem standardGenMatrix_apply_self {R : Type*} [Zero R] [One R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) : standardGenMatrix n t i ⟨i, by omega⟩ ⟨i, by omega⟩ = 0 := by
  rw [standardGenMatrix_def, localBlockMatrix_apply_self, standardBlock_apply_zero_zero]
@[simp] theorem standardGenMatrix_apply_self_succ {R : Type*} [Zero R] [One R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) : standardGenMatrix n t i ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ = t := by
  rw [standardGenMatrix_def, localBlockMatrix_apply_self_succ, standardBlock_apply_zero_one]
@[simp] theorem standardGenMatrix_apply_succ_self {R : Type*} [Zero R] [One R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) : standardGenMatrix n t i ⟨(i : ℕ) + 1, by omega⟩ ⟨i, by omega⟩ = 1 := by
  rw [standardGenMatrix_def, localBlockMatrix_apply_succ_self, standardBlock_apply_one_zero]
@[simp] theorem standardGenMatrix_apply_succ_succ {R : Type*} [Zero R] [One R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) :
    standardGenMatrix n t i ⟨(i : ℕ) + 1, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ = 0 := by
  rw [standardGenMatrix_def, localBlockMatrix_apply_succ_succ, standardBlock_apply_one_one]

private theorem standardGenMatrix_mulVec_single {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) (k : Fin n) :
    standardGenMatrix n t i *ᵥ Pi.single k 1 =
      if (k : ℕ) = i then Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1
      else if (k : ℕ) = i + 1 then Pi.single ⟨i, by omega⟩ t
      else Pi.single k 1 := by
  ext a
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single k]
  · simp only [standardGenMatrix, localBlockMatrix, standardBlock, Matrix.of_apply, ite_apply,
      Pi.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, one_ne_zero]
    (split_ifs; all_goals first | contradiction | omega | ring)
  · intro x _ hxk
    simp [hxk]
  · intro hk_mem
    exact absurd (Finset.mem_univ _) hk_mem

private theorem standardGenMatrix_mulVec_single_self {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) :
    standardGenMatrix n t i *ᵥ Pi.single ⟨i, by omega⟩ 1 =
      Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1 := by
  rw [standardGenMatrix_mulVec_single]; simp

private theorem standardGenMatrix_mulVec_single_succ {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) :
    standardGenMatrix n t i *ᵥ Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1 =
      t • Pi.single ⟨i, by omega⟩ 1 := by
  rw [standardGenMatrix_mulVec_single]
  have hne : (i : ℕ) + 1 ≠ i := by omega
  simp only [hne, ↓reduceIte]
  ext a
  by_cases ha : a = ⟨i, by omega⟩
  · subst ha; simp
  · simp [ha]

private theorem standardGenMatrix_mulVec_single_of_ne {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) {k : Fin n} (hk0 : (k : ℕ) ≠ i) (hk1 : (k : ℕ) ≠ i + 1) :
    standardGenMatrix n t i *ᵥ Pi.single k 1 = Pi.single k 1 := by
  rw [standardGenMatrix_mulVec_single]; simp [hk0, hk1]

private theorem standardGenMatrix_braid {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    standardGenMatrix n t i * standardGenMatrix n t j * standardGenMatrix n t i =
      standardGenMatrix n t j * standardGenMatrix n t i * standardGenMatrix n t j := by
  suffices hfwd : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      standardGenMatrix n t i * standardGenMatrix n t j * standardGenMatrix n t i =
        standardGenMatrix n t j * standardGenMatrix n t i * standardGenMatrix n t j by
    rcases h with h | h
    · exact hfwd h
    · exact (hfwd h).symm
  intro i j h
  have hj_lt : (j : ℕ) < n - 1 := j.isLt
  have hj_eq : (j : ℕ) = i + 1 := h.symm
  ext a b
  have hcol :
      (standardGenMatrix n t i * standardGenMatrix n t j * standardGenMatrix n t i) *ᵥ
        Pi.single b 1 =
      (standardGenMatrix n t j * standardGenMatrix n t i * standardGenMatrix n t j) *ᵥ
        Pi.single b 1 := by
    simp only [← Matrix.mulVec_mulVec]
    obtain ⟨b, hb_lt⟩ := b
    by_cases hb0 : b = i
    · subst hb0
      have h1 : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext hj_eq.symm
      have h2 : (⟨(j : ℕ) + 1, by omega⟩ : Fin n) = ⟨(i : ℕ) + 2, by omega⟩ :=
        Fin.ext (by simp [hj_eq])
      rw [standardGenMatrix_mulVec_single_self, h1, standardGenMatrix_mulVec_single_self, h2,
        standardGenMatrix_mulVec_single_of_ne _ _ i (by simp only; omega) (by simp only; omega),
        standardGenMatrix_mulVec_single_of_ne _ _ j (by simp only; omega) (by simp only; omega),
        standardGenMatrix_mulVec_single_self, h1, standardGenMatrix_mulVec_single_self, h2]
    · by_cases hb1 : b = i + 1
      · subst hb1
        have h1 : (⟨(i : ℕ) + 1, hb_lt⟩ : Fin n) = ⟨j, by omega⟩ := Fin.ext hj_eq.symm
        have h2 : (⟨(j : ℕ) + 1, by omega⟩ : Fin n) = ⟨(i : ℕ) + 2, by omega⟩ :=
          Fin.ext (by simp [hj_eq])
        rw [standardGenMatrix_mulVec_single_succ, Matrix.mulVec_smul,
          standardGenMatrix_mulVec_single_of_ne _ _ j (by simp only; omega) (by simp only; omega),
          Matrix.mulVec_smul, standardGenMatrix_mulVec_single_self,
          h1, standardGenMatrix_mulVec_single_self, h2,
          standardGenMatrix_mulVec_single_of_ne _ _ i (by simp only; omega) (by simp only; omega),
          ← h2, standardGenMatrix_mulVec_single_succ]
      · by_cases hb2 : b = i + 2
        · subst hb2
          have h1 : (⟨(i : ℕ) + 2, hb_lt⟩ : Fin n) = ⟨(j : ℕ) + 1, by omega⟩ :=
            Fin.ext (by simp [hj_eq])
          have h2 : (⟨j, by omega⟩ : Fin n) = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hj_eq
          rw [standardGenMatrix_mulVec_single_of_ne _ _ i
              (by simp only; omega) (by simp only; omega),
            h1, standardGenMatrix_mulVec_single_succ, h2, Matrix.mulVec_smul,
            standardGenMatrix_mulVec_single_succ, Matrix.mulVec_smul, Matrix.mulVec_smul,
            standardGenMatrix_mulVec_single_of_ne _ _ j
              (by simp only; omega) (by simp only; omega)]
        · have h_step : ∀ (m : Fin (n - 1)), (b : ℕ) ≠ m → (b : ℕ) ≠ m + 1 →
              standardGenMatrix n t m *ᵥ Pi.single ⟨b, hb_lt⟩ 1 = Pi.single ⟨b, hb_lt⟩ 1 :=
            fun m hm0 hm1 ↦ standardGenMatrix_mulVec_single_of_ne _ _ m hm0 hm1
          have hbi : (b : ℕ) ≠ i ∧ (b : ℕ) ≠ i + 1 := ⟨hb0, hb1⟩
          have hbj : (b : ℕ) ≠ j ∧ (b : ℕ) ≠ j + 1 := ⟨by omega, by omega⟩
          simp only [h_step i hbi.1 hbi.2, h_step j hbj.1 hbj.2]
  have h1 := congrFun hcol a
  simpa [Matrix.mulVec_single_one] using h1

private def standardGenGL {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ) (i : Fin (n - 1)) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := standardGenMatrix n (t : R) i
  inv := localBlockMatrix n i (by omega) (standardBlockInv t)
  val_inv := by
    rw [standardGenMatrix, localBlockMatrix_mul, standardBlock_mul_inv, localBlockMatrix_one]
  inv_val := by
    rw [standardGenMatrix, localBlockMatrix_mul, standardBlockInv_mul, localBlockMatrix_one]

/-- The standard representation `ρ_S : BraidGroup n →* GL_n(R)` at a unit `t : Rˣ`, sending
each elementary braid `σ_i` to `I_i ⊕ [[0, t], [1, 0]] ⊕ I_{n - i - 2}`. -/
def standardBraidRep {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ) :
    TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R :=
  TauCeti.BraidGroup.lift (standardGenGL n t)
    (fun h ↦ Units.ext (localBlockMatrix_mul_comm n _ _ (by omega) (by omega) h _ _))
    (fun h ↦ Units.ext (standardGenMatrix_braid n (t : R) h))

@[simp]
theorem coe_standardBraidRep_sigma {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ) (i : Fin (n - 1)) :
    (standardBraidRep n t (TauCeti.BraidGroup.sigma i) : Matrix (Fin n) (Fin n) R) =
      standardGenMatrix n (t : R) i := by
  rw [standardBraidRep, TauCeti.BraidGroup.lift_sigma]
  rfl

/-- The standard representation is homogeneous local. -/
theorem isHomogeneousBraidRep_standardBraidRep {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ) :
    IsHomogeneousBraidRep (standardBraidRep n t) := by
  let M : Matrix.GeneralLinearGroup (Fin 2) R := standardGenGL 2 t ⟨0, Nat.zero_lt_one⟩
  refine isHomogeneousBraidRep_of_localBlockMatrix M fun i ↦ ?_
  rw [coe_standardBraidRep_sigma]
  congr 1

/-- The standard representation is local. -/
theorem isLocalBraidRep_standardBraidRep {R : Type*} [CommRing R] (n : ℕ) (t : Rˣ) :
    IsLocalBraidRep (standardBraidRep n t) :=
  (isHomogeneousBraidRep_standardBraidRep n t).isLocalBraidRep

/-- The standard representation over Laurent polynomials `ℤ[t^{± 1}]`. -/
noncomputable def standardBraidRepLaurent (n : ℕ) :
    TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ) :=
  standardBraidRep n laurentTUnit

theorem standardBraidRepLaurent_def (n : ℕ) :
    standardBraidRepLaurent n = standardBraidRep n laurentTUnit := by rfl

@[simp] theorem coe_standardBraidRepLaurent_sigma (n : ℕ) (i : Fin (n - 1)) :
    (standardBraidRepLaurent n (TauCeti.BraidGroup.sigma i) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) =
      standardGenMatrix n (laurentTUnit : LaurentPolynomial ℤ) i := by
  rw [standardBraidRepLaurent_def, coe_standardBraidRep_sigma]

/-- The specialized complex standard representation `ρ_S : BraidGroup n →* GL_n(ℂ)` at
`t ∈ ℂˣ`. -/
noncomputable def standardBraidRepComplex (n : ℕ) (t : ℂˣ) :
    TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  standardBraidRep n t

theorem standardBraidRepComplex_def (n : ℕ) (t : ℂˣ) :
    standardBraidRepComplex n t = standardBraidRep n t := by rfl

@[simp] theorem coe_standardBraidRepComplex_sigma (n : ℕ) (t : ℂˣ) (i : Fin (n - 1)) :
    (standardBraidRepComplex n t (TauCeti.BraidGroup.sigma i) : Matrix (Fin n) (Fin n) ℂ) =
      standardGenMatrix n (t : ℂ) i := by
  rw [standardBraidRepComplex_def, coe_standardBraidRep_sigma]

/-! ### Irreducibility of the Complex Standard Representation -/

/-- A matrix group representation `ρ : G →* GL_n(K)` over a field `K` is *irreducible* if `K^n` is
nontrivial and admits no proper nonzero `G`-invariant `K`-submodules. -/
def IsIrreducibleMatrixRep {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  Nontrivial (Fin n → K) ∧
    ∀ W : Submodule K (Fin n → K),
      (∀ g : G, ∀ v ∈ W, (ρ g : Matrix (Fin n) (Fin n) K).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

theorem isIrreducibleMatrixRep_iff {G : Type*} [Group G] {K : Type*} [Field K] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) :
    IsIrreducibleMatrixRep ρ ↔
      Nontrivial (Fin n → K) ∧
        ∀ W : Submodule K (Fin n → K),
          (∀ g : G, ∀ v ∈ W, (ρ g : Matrix (Fin n) (Fin n) K).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

private theorem standardGenMatrix_mulVec_apply {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) (v : Fin n → R) (a : Fin n) :
    (standardGenMatrix n t i *ᵥ v) a =
      if (a : ℕ) = i then t * v ⟨(i : ℕ) + 1, by omega⟩
      else if (a : ℕ) = i + 1 then v ⟨i, by omega⟩
      else v a := by
  simp only [Matrix.mulVec, dotProduct]
  obtain ⟨a, ha_lt⟩ := a
  by_cases ha0 : a = i
  · simp only [ha0, ↓reduceIte]
    subst ha0
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩]
    · simp [standardGenMatrix, standardBlock]
    · intro x _ hx
      by_cases hx0 : x = ⟨i, by omega⟩
      · subst hx0; simp [standardGenMatrix, standardBlock]
      · have hx_not : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1 :=
          ⟨fun h ↦ hx0 (Fin.ext h), fun h ↦ hx (Fin.ext h)⟩
        rw [standardGenMatrix, localBlockMatrix_apply_of_not_mem_right n i (by omega) _ _ hx_not]
        simp [Ne.symm hx0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [ha0, ↓reduceIte]
    by_cases ha1 : a = i + 1
    · simp only [ha1, ↓reduceIte]
      subst ha1
      rw [Finset.sum_eq_single ⟨i, by omega⟩]
      · simp [standardGenMatrix, standardBlock]
      · intro x _ hx
        by_cases hx1 : x = ⟨(i : ℕ) + 1, by omega⟩
        · subst hx1; simp [standardGenMatrix, standardBlock]
        · have hx_not : (x : ℕ) ≠ i ∧ (x : ℕ) ≠ i + 1 :=
            ⟨fun h ↦ hx (Fin.ext h), fun h ↦ hx1 (Fin.ext h)⟩
          rw [standardGenMatrix, localBlockMatrix_apply_of_not_mem_right n i (by omega) _ _ hx_not]
          simp [Ne.symm hx1]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [ha1, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨a, ha_lt⟩]
      · rw [standardGenMatrix,
          localBlockMatrix_apply_of_not_mem n i (by omega) _ ⟨ha0, ha1⟩ ⟨a, ha_lt⟩]
        simp
      · intro x _ hx
        rw [standardGenMatrix,
          localBlockMatrix_apply_of_not_mem n i (by omega) _ ⟨ha0, ha1⟩ x]
        simp [Ne.symm hx]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Any `B_n`-invariant submodule of `ℂ^n` under `standardBraidRepComplex n t` containing a
standard basis vector equals `⊤`. -/
theorem eq_top_of_single_mem {n : ℕ} (t : ℂˣ)
    {W : Submodule ℂ (Fin n → ℂ)}
    (hinv : ∀ g : TauCeti.BraidGroup n, ∀ v ∈ W,
      (standardBraidRepComplex n t g : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ W)
    {k : Fin n} (hk : Pi.single k (1 : ℂ) ∈ W) : W = ⊤ := by
  have hstep_up : ∀ (m : ℕ) (hm : m + 1 < n),
      Pi.single ⟨m, Nat.lt_of_succ_lt hm⟩ (1 : ℂ) ∈ W →
      Pi.single ⟨m + 1, hm⟩ (1 : ℂ) ∈ W := by
    intro m hm hmem
    let idx : Fin (n - 1) := ⟨m, by omega⟩
    have hact := hinv (TauCeti.BraidGroup.sigma idx) _ hmem
    rw [standardBraidRepComplex, coe_standardBraidRep_sigma,
      standardGenMatrix_mulVec_single] at hact
    simpa [idx] using hact
  have hstep_down : ∀ (m : ℕ) (hm : m + 1 < n),
      Pi.single ⟨m + 1, hm⟩ (1 : ℂ) ∈ W →
      Pi.single ⟨m, Nat.lt_of_succ_lt hm⟩ (1 : ℂ) ∈ W := by
    intro m hm hmem
    let idx : Fin (n - 1) := ⟨m, by omega⟩
    have hact := hinv (TauCeti.BraidGroup.sigma idx) _ hmem
    rw [standardBraidRepComplex, coe_standardBraidRep_sigma,
      standardGenMatrix_mulVec_single] at hact
    have hne : m + 1 ≠ m := by omega
    simp only [idx, hne, ↓reduceIte] at hact
    have hsmul : ((t : ℂ)⁻¹) • Pi.single (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n) (t : ℂ) ∈ W :=
      W.smul_mem ((t : ℂ)⁻¹) hact
    have heq : ((t : ℂ)⁻¹) • Pi.single (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n) (t : ℂ) =
        Pi.single (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n) (1 : ℂ) := by
      ext a
      by_cases ha : a = ⟨m, Nat.lt_of_succ_lt hm⟩
      · subst ha; simp
      · simp [ha]
    rwa [heq] at hsmul
  obtain ⟨k₀, hk_lt⟩ := k
  have hall : ∀ (m : ℕ) (hm : m < n), Pi.single ⟨m, hm⟩ (1 : ℂ) ∈ W := by
    intro m hm
    by_cases hle : k₀ ≤ m
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction d with
      | zero => exact hk
      | succ d ih =>
        exact hstep_up (k₀ + d) hm (ih (by omega))
    · have hlt : m < k₀ := Nat.lt_of_not_ge hle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
      clear hle
      induction d generalizing m hm hlt with
      | zero => omega
      | succ d ih =>
        cases d with
        | zero =>
          have hkeq : k₀ = m + 1 := by omega
          have hmem' : Pi.single ⟨m + 1, by omega⟩ (1 : ℂ) ∈ W := by
            convert hk using 2
            exact Fin.ext hkeq.symm
          exact hstep_down m (by omega) hmem'
        | succ d =>
          have hm' : m + 1 < n := by omega
          have hlt' : m + 1 < k₀ := by omega
          have hd' : k₀ = m + 1 + (d + 1) := by omega
          exact hstep_down m hm' (ih (m + 1) hm' hlt' hd')
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℂ) := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem W fun j _ ↦ W.smul_mem (v j) (hall j j.isLt)

private theorem eq_top_of_adj_zero_ne {n : ℕ} (t : ℂˣ) (ht : (t : ℂ) ≠ 1)
    {W : Submodule ℂ (Fin n → ℂ)}
    (hinv : ∀ g : TauCeti.BraidGroup n, ∀ v ∈ W,
      (standardBraidRepComplex n t g : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ W)
    {x : Fin n → ℂ} (hxW : x ∈ W) (i : Fin (n - 1))
    (hadj : (x ⟨i, by omega⟩ = 0 ∧ x ⟨(i : ℕ) + 1, by omega⟩ ≠ 0) ∨
      (x ⟨i, by omega⟩ ≠ 0 ∧ x ⟨(i : ℕ) + 1, by omega⟩ = 0)) :
    W = ⊤ := by
  let s := TauCeti.BraidGroup.sigma i
  let y : Fin n → ℂ := (standardBraidRepComplex n t s : Matrix (Fin n) (Fin n) ℂ).mulVec x - x
  have hyW : y ∈ W := W.sub_mem (hinv s x hxW) hxW
  let z : Fin n → ℂ := (standardBraidRepComplex n t s : Matrix (Fin n) (Fin n) ℂ).mulVec y + y
  have hzW : z ∈ W := W.add_mem (hinv s y hyW) hyW
  have hy_eval : ∀ a : Fin n, y a =
      if (a : ℕ) = i then (t : ℂ) * x ⟨(i : ℕ) + 1, by omega⟩ - x ⟨i, by omega⟩
      else if (a : ℕ) = i + 1 then x ⟨i, by omega⟩ - x ⟨(i : ℕ) + 1, by omega⟩
      else 0 := by
    intro a
    simp only [y, s, standardBraidRepComplex, coe_standardBraidRep_sigma, Pi.sub_apply]
    rw [standardGenMatrix_mulVec_apply]
    split_ifs with ha0 ha1
    · have h1 : a = ⟨i, by omega⟩ := Fin.ext ha0; rw [h1]
    · have h2 : a = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext ha1; rw [h2]
    · exact sub_self (x a)
  have hz_eval : ∀ a : Fin n, z a =
      if (a : ℕ) = i then ((t : ℂ) - 1) * x ⟨i, by omega⟩
      else if (a : ℕ) = i + 1 then ((t : ℂ) - 1) * x ⟨(i : ℕ) + 1, by omega⟩
      else 0 := by
    intro a
    simp only [z, s, standardBraidRepComplex, coe_standardBraidRep_sigma, Pi.add_apply]
    rw [standardGenMatrix_mulVec_apply, hy_eval, hy_eval, hy_eval]
    have hne : (i : ℕ) + 1 ≠ i := by omega
    simp only [hne, ↓reduceIte]
    split_ifs <;> ring
  have ht1 : (t : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr ht
  rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · let c : ℂ := ((t : ℂ) - 1) * x ⟨(i : ℕ) + 1, by omega⟩
    have hc : c ≠ 0 := mul_ne_zero ht1 h1
    have hsingle : c⁻¹ • z = Pi.single ⟨(i : ℕ) + 1, by omega⟩ (1 : ℂ) := by
      ext a
      rw [Pi.smul_apply, hz_eval a, smul_eq_mul]
      by_cases ha1 : a = ⟨(i : ℕ) + 1, by omega⟩
      · subst ha1
        have hne : (i : ℕ) + 1 ≠ i := by omega
        simp only [hne, ↓reduceIte, Pi.single_eq_same]
        exact inv_mul_cancel₀ hc
      · by_cases ha0 : a = ⟨i, by omega⟩
        · subst ha0; simp [ha1, h0]
        · have ha_not0 : (a : ℕ) ≠ i := fun h ↦ ha0 (Fin.ext h)
          have ha_not1 : (a : ℕ) ≠ i + 1 := fun h ↦ ha1 (Fin.ext h)
          simp [ha1, ha_not0, ha_not1]
    exact eq_top_of_single_mem t hinv (hsingle ▸ W.smul_mem c⁻¹ hzW)
  · let c : ℂ := ((t : ℂ) - 1) * x ⟨i, by omega⟩
    have hc : c ≠ 0 := mul_ne_zero ht1 h0
    have hsingle : c⁻¹ • z = Pi.single ⟨i, by omega⟩ (1 : ℂ) := by
      ext a
      rw [Pi.smul_apply, hz_eval a, smul_eq_mul]
      by_cases ha0 : a = ⟨i, by omega⟩
      · subst ha0
        simp only [↓reduceIte, Pi.single_eq_same]
        exact inv_mul_cancel₀ hc
      · by_cases ha1 : a = ⟨(i : ℕ) + 1, by omega⟩
        · subst ha1
          simp [h1]
        · have ha_not0 : (a : ℕ) ≠ i := fun h ↦ ha0 (Fin.ext h)
          have ha_not1 : (a : ℕ) ≠ i + 1 := fun h ↦ ha1 (Fin.ext h)
          simp [ha0, ha_not0, ha_not1]
    exact eq_top_of_single_mem t hinv (hsingle ▸ W.smul_mem c⁻¹ hzW)

private theorem eq_top_of_mem_with_zero_coord {n : ℕ} (t : ℂˣ) (ht : (t : ℂ) ≠ 1)
    {W : Submodule ℂ (Fin n → ℂ)}
    (hinv : ∀ g : TauCeti.BraidGroup n, ∀ v ∈ W,
      (standardBraidRepComplex n t g : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ W)
    {x : Fin n → ℂ} (hxW : x ∈ W) (hx0 : x ≠ 0) (hz : ∃ a : Fin n, x a = 0) :
    W = ⊤ := by
  by_contra hW
  have hno_adj : ∀ i : Fin (n - 1),
      (x ⟨i, by omega⟩ = 0 ↔ x ⟨(i : ℕ) + 1, by omega⟩ = 0) := by
    intro i
    constructor <;> intro h
    · by_contra hne
      exact hW (eq_top_of_adj_zero_ne t ht hinv hxW i (Or.inl ⟨h, hne⟩))
    · by_contra hne
      exact hW (eq_top_of_adj_zero_ne t ht hinv hxW i (Or.inr ⟨hne, h⟩))
  rcases hz with ⟨a, ha⟩
  have h0_eq : ∀ (m : ℕ) (hm : m < n),
      x ⟨m, hm⟩ = 0 ↔ x ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hm⟩ = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      exact (hno_adj ⟨m, by omega⟩).symm.trans (ih (by omega))
  have hx_zero0 : x ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le a) a.isLt⟩ = 0 :=
    (h0_eq a a.isLt).mp ha
  apply hx0
  ext b
  exact (h0_eq b b.isLt).mpr hx_zero0

/-- **Sysoeva's Irreducibility Criterion**: for `n ≥ 3` and `t ∈ ℂˣ`, the complex standard
representation `standardBraidRepComplex n t` is irreducible if and only if `(t : ℂ) ≠ 1`. -/
theorem standardBraidRepComplex_isIrreducible_iff {n : ℕ} (hn : 3 ≤ n) (t : ℂˣ) :
    IsIrreducibleMatrixRep (standardBraidRepComplex n t) ↔ (t : ℂ) ≠ 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro hIrred ht
    let v₁ : Fin n → ℂ := fun _ ↦ 1
    let W : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ {v₁}
    have hfix_sigma : ∀ i : Fin (n - 1),
        (standardBraidRepComplex n t (TauCeti.BraidGroup.sigma i) :
          Matrix (Fin n) (Fin n) ℂ).mulVec v₁ = v₁ := by
      intro i
      ext a
      rw [standardBraidRepComplex, coe_standardBraidRep_sigma, standardGenMatrix_mulVec_apply]
      split_ifs <;> simp [v₁, ht]
    have hfix : ∀ g : TauCeti.BraidGroup n,
        (standardBraidRepComplex n t g : Matrix (Fin n) (Fin n) ℂ).mulVec v₁ = v₁ := by
      intro g
      induction g using TauCeti.BraidGroup.sigma_induction_on with
      | sigma i => exact hfix_sigma i
      | one => simp
      | mul b b' hb hb' =>
        rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hb', hb]
      | inv b hb =>
        have hmul : (standardBraidRepComplex n t b⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ
            ((standardBraidRepComplex n t b : Matrix (Fin n) (Fin n) ℂ) *ᵥ v₁) = v₁ := by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
            Units.val_one, Matrix.one_mulVec]
        rwa [hb] at hmul
    have hinv : ∀ g : TauCeti.BraidGroup n, ∀ v ∈ W,
        (standardBraidRepComplex n t g : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ W := by
      intro g v hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      rw [Matrix.mulVec_smul, hfix g]
      exact Submodule.smul_mem W c (Submodule.subset_span rfl)
    rcases hIrred.2 W hinv with hbot | htop
    · have hv1_mem : v₁ ∈ W := Submodule.subset_span rfl
      rw [hbot, Submodule.mem_bot] at hv1_mem
      have h0 := congrFun hv1_mem ⟨0, by omega⟩
      simp [v₁] at h0
    · have he0 : Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℂ) ∈ W := by
        rw [htop]; trivial
      rcases Submodule.mem_span_singleton.mp he0 with ⟨c, hc⟩
      have h0 := congrFun hc ⟨0, by omega⟩
      have h1 := congrFun hc ⟨1, by omega⟩
      simp only [v₁, Pi.smul_apply, smul_eq_mul, mul_one, Pi.single_apply, Fin.ext_iff,
        ↓reduceIte] at h0 h1
      rw [h0] at h1
      exact one_ne_zero h1
  · intro ht
    refine ⟨inferInstance, fun W hinv ↦ ?_⟩
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      rw [Submodule.eq_bot_iff] at hbot
      push Not at hbot
      obtain ⟨x, hxW, hx0⟩ := hbot
      by_cases hz : ∃ a : Fin n, x a = 0
      · exact eq_top_of_mem_with_zero_coord t ht hinv hxW hx0 hz
      · push Not at hz
        let i₀ : Fin (n - 1) := ⟨0, by omega⟩
        let s₀ := TauCeti.BraidGroup.sigma i₀
        let y : Fin n → ℂ :=
          (standardBraidRepComplex n t s₀ : Matrix (Fin n) (Fin n) ℂ).mulVec x - x
        have hyW : y ∈ W := W.sub_mem (hinv s₀ x hxW) hxW
        by_cases heq : x ⟨0, by omega⟩ = x ⟨1, by omega⟩
        · let c : ℂ := ((t : ℂ) - 1) * x ⟨1, by omega⟩
          have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ht) (hz ⟨1, by omega⟩)
          have hsingle : c⁻¹ • y = Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℂ) := by
            ext a
            simp only [y, s₀, standardBraidRepComplex, coe_standardBraidRep_sigma, Pi.smul_apply,
              Pi.sub_apply, smul_eq_mul, i₀]
            rw [standardGenMatrix_mulVec_apply]
            by_cases ha0 : a = ⟨0, by omega⟩
            · subst ha0
              simp only [↓reduceIte, heq, Pi.single_eq_same]
              have hring : (t : ℂ) * x ⟨1, by omega⟩ - x ⟨1, by omega⟩ = c := by
                dsimp [c]; ring
              rw [hring]
              exact inv_mul_cancel₀ hc
            · by_cases ha1 : a = ⟨1, by omega⟩
              · subst ha1; simp [ha0, heq]
              · have ha_not0 : (a : ℕ) ≠ 0 := fun h ↦ ha0 (Fin.ext h)
                have ha_not1 : (a : ℕ) ≠ 1 := fun h ↦ ha1 (Fin.ext h)
                simp [ha0, ha_not0, ha_not1]
          exact eq_top_of_single_mem t hinv (hsingle ▸ W.smul_mem c⁻¹ hyW)
        · have hy_ne : y ≠ 0 := by
            intro hy0
            have h1 := congrFun hy0 ⟨1, by omega⟩
            simp only [y, s₀, standardBraidRepComplex, coe_standardBraidRep_sigma, Pi.sub_apply,
              Pi.zero_apply, i₀] at h1
            rw [standardGenMatrix_mulVec_apply] at h1
            simp only [one_ne_zero, ↓reduceIte] at h1
            exact heq (sub_eq_zero.mp h1)
          have hy2 : y ⟨2, by omega⟩ = 0 := by
            simp only [y, s₀, standardBraidRepComplex, coe_standardBraidRep_sigma, Pi.sub_apply, i₀]
            rw [standardGenMatrix_mulVec_apply]
            simp
          exact eq_top_of_mem_with_zero_coord t ht hinv hyW hy_ne ⟨⟨2, by omega⟩, hy2⟩

/-- Counterexample for `n = 2`: for every `t ∈ ℂˣ`, the complex standard representation
`standardBraidRepComplex 2 t` is reducible (spanned along the invariant line `(α, 1)` where
`α ^ 2 = t`). -/
theorem not_standardBraidRepComplex_two_isIrreducible (t : ℂˣ) :
    ¬ IsIrreducibleMatrixRep (standardBraidRepComplex 2 t) := by
  intro hIrred
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (t : ℂ) (by norm_num : 0 < 2)
  let v₀ : Fin 2 → ℂ := fun a ↦ if a = 0 then α else 1
  let W : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {v₀}
  have hsigma : (standardBraidRepComplex 2 t (TauCeti.BraidGroup.sigma ⟨0, Nat.zero_lt_one⟩) :
      Matrix (Fin 2) (Fin 2) ℂ).mulVec v₀ = α • v₀ := by
    ext a
    simp only [standardBraidRepComplex, coe_standardBraidRep_sigma, Pi.smul_apply, smul_eq_mul]
    rw [standardGenMatrix_mulVec_apply]
    fin_cases a <;> simp [v₀, ← hα, sq]
  have hline : ∀ g : TauCeti.BraidGroup 2, ∃ c : ℂ,
      (standardBraidRepComplex 2 t g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v₀ = c • v₀ := by
    intro g
    induction g using TauCeti.BraidGroup.sigma_induction_on with
    | sigma i =>
      fin_cases i
      exact ⟨α, hsigma⟩
    | one => exact ⟨1, by simp⟩
    | mul b b' hb hb' =>
      rcases hb with ⟨c₁, hc₁⟩
      rcases hb' with ⟨c₂, hc₂⟩
      refine ⟨c₁ * c₂, ?_⟩
      rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hc₂, Matrix.mulVec_smul, hc₁,
        smul_smul, mul_comm]
    | inv b hb =>
      rcases hb with ⟨c, hc⟩
      have hv0_ne : v₀ ≠ 0 := fun h ↦ by
        have h1 := congrFun h 1
        simp [v₀] at h1
      have hmul : (standardBraidRepComplex 2 t b⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          ((standardBraidRepComplex 2 t b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v₀) = v₀ := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, Matrix.one_mulVec]
      rw [hc, Matrix.mulVec_smul] at hmul
      have hc_ne : c ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hmul
        exact hv0_ne hmul.symm
      refine ⟨c⁻¹, ?_⟩
      calc (standardBraidRepComplex 2 t b⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v₀
          = c⁻¹ • (c • ((standardBraidRepComplex 2 t b⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v₀)) := by
            rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        _ = c⁻¹ • v₀ := by rw [hmul]
  have hinv : ∀ g : TauCeti.BraidGroup 2, ∀ v ∈ W,
      (standardBraidRepComplex 2 t g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v ∈ W := by
    intro g v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
    rcases hline g with ⟨c, hc⟩
    rw [Matrix.mulVec_smul, hc, smul_smul]
    exact Submodule.smul_mem W (r * c) (Submodule.subset_span rfl)
  rcases hIrred.2 W hinv with hbot | htop
  · have hv0_mem : v₀ ∈ W := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hv0_mem
    have h1 := congrFun hv0_mem 1
    simp [v₀] at h1
  · have he0 : Pi.single (0 : Fin 2) (1 : ℂ) ∈ W := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp he0 with ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [v₀, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff, Fin.val_zero,
      Fin.val_one, one_ne_zero, ↓reduceIte] at h0 h1
    rw [mul_one] at h1
    rw [h1, zero_mul] at h0
    exact zero_ne_one h0

end Papers.arxiv_2504_09256
