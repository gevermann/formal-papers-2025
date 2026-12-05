module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingzeng Wu, Xiangshuai Dong, Huazhong Lü,
   "Brualdi-Goldwasser-Michael problem for maximum permanents of {\rm(0,1)}-matrices",
   arXiv:2502.12787, https://arxiv.org/abs/2502.12787. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatchingEnumeration.Bregman
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.List

/-!
# Core Definitions for the Brualdi–Goldwasser–Michael Maximum Permanent Problem

This module introduces the basic definitions and structural API for `(0, 1)`-matrices with
prescribed zero/one counts, the class `U(n, τ)` and its maximum permanent `μ(n, τ)`,
combinatorial equivalence (`PAQ`), direct sums and block-diagonal all-ones matrices `K_{n, σ}`,
and row Laplace expansion of `Matrix.permanent` together with row/column support deletion formulas.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_12787

open Equiv Finset Matrix

/-! ### Zero-one matrices and zero/one entry counts -/

/-- A square matrix over `ℕ` is a `(0, 1)`-matrix if every entry is `0` or `1`. -/
def IsZeroOneMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

theorem isZeroOneMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsZeroOneMatrix A = ∀ i j, A i j = 0 ∨ A i j = 1 := by
  rfl

@[simp]
theorem isZeroOneMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsZeroOneMatrix A ↔ ∀ i j, A i j = 0 ∨ A i j = 1 := by
  rfl

theorem IsZeroOneMatrix.submatrix_equiv {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (e₁ e₂ : Fin m ≃ Fin n) :
    IsZeroOneMatrix (A.submatrix e₁ e₂) :=
  fun i j ↦ hA (e₁ i) (e₂ j)

theorem IsZeroOneMatrix.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : IsZeroOneMatrix Aᵀ :=
  fun i j ↦ hA j i

/-- Number of zero entries of an `n × n` matrix over `ℕ`. -/
def zeroCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = 0).card

/-- Number of `1` entries of an `n × n` matrix over `ℕ`. -/
def oneCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = 1).card

theorem zeroCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    zeroCount A = (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = 0).card := by
  rfl

theorem oneCount_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    oneCount A = (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = 1).card := by
  rfl

/-- For a `(0, 1)`-matrix, the counts of `0` and `1` entries sum to `n ^ 2`. -/
theorem zeroCount_add_oneCount_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : zeroCount A + oneCount A = n ^ 2 := by
  rw [zeroCount_def, oneCount_def]
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = 1) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬A p.1 p.2 = 0) := by
    ext p
    simp only [mem_filter, mem_univ, true_and]
    rcases hA p.1 p.2 with h | h <;> simp [h]
  rw [h1, Finset.card_filter_add_card_filter_not]
  simp [sq]

/-- For a `(0, 1)`-matrix, `oneCount` equals the sum of row support cardinalities. -/
theorem oneCount_eq_sum_rowSupportCard {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : oneCount A = ∑ i : Fin n, A.rowSupportCard i := by
  rw [oneCount_def]
  simp_rw [Matrix.rowSupportCard_eq_card_filter]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    simp [hp]
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro q hq
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hq
    refine ⟨(q.1, q.2), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    rcases hA q.1 q.2 with h0 | h1
    · exact absurd h0 hq
    · exact h1

/-- For a `(0, 1)`-matrix, `oneCount` equals the sum of column support cardinalities. -/
theorem oneCount_eq_sum_colSupportCard {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : oneCount A = ∑ j : Fin n, A.colSupportCard j := by
  rw [oneCount_def]
  simp_rw [Matrix.colSupportCard_eq_card_filter]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    simp [hp]
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.2 h.1
  · intro q hq
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    rcases hA q.2 q.1 with h0 | h1
    · exact absurd h0 hq
    · exact h1

/-- For a `(0, 1)`-matrix, `oneCount` equals the sum of all matrix entries. -/
theorem oneCount_eq_sum_entries {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : oneCount A = ∑ i : Fin n, ∑ j : Fin n, A i j := by
  rw [oneCount_eq_sum_rowSupportCard hA]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.rowSupportCard_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hA i j with h | h <;> simp [h]

theorem zeroCount_submatrix_equiv {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (e₁ e₂ : Fin m ≃ Fin n) : zeroCount (A.submatrix e₁ e₂) = zeroCount A := by
  rw [zeroCount_def, zeroCount_def]
  refine Finset.card_bij (fun p _ ↦ (e₁ p.1, e₂ p.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e₁.injective h.1) (e₂.injective h.2)
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(e₁.symm q.1, e₂.symm q.2), ?_, by simp⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa using hq.2⟩

theorem oneCount_submatrix_equiv {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (e₁ e₂ : Fin m ≃ Fin n) : oneCount (A.submatrix e₁ e₂) = oneCount A := by
  rw [oneCount_def, oneCount_def]
  refine Finset.card_bij (fun p _ ↦ (e₁ p.1, e₂ p.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (e₁.injective h.1) (e₂.injective h.2)
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(e₁.symm q.1, e₂.symm q.2), ?_, by simp⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa using hq.2⟩

@[simp]
theorem zeroCount_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    zeroCount Aᵀ = zeroCount A := by
  rw [zeroCount_def, zeroCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hq.2⟩

@[simp]
theorem oneCount_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    oneCount Aᵀ = oneCount A := by
  rw [oneCount_def, oneCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.2⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hq.2⟩

/-! ### The class `U(n, τ)` and the maximum permanent `μ(n, τ)` -/

/-- The class `U(n, τ)` of `n × n` `(0, 1)`-matrices with exactly `τ` zero entries. -/
def classU (n τ : ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {A | IsZeroOneMatrix A ∧ zeroCount A = τ}

theorem classU_def (n τ : ℕ) :
    classU n τ = {A | IsZeroOneMatrix A ∧ zeroCount A = τ} := by
  rfl

@[simp]
theorem mem_classU_iff {n τ : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} :
    A ∈ classU n τ ↔ IsZeroOneMatrix A ∧ zeroCount A = τ := by
  rfl

/-- Every `n × n` `(0, 1)`-matrix has permanent at most `n!`. -/
theorem permanent_le_factorial_of_isZeroOne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) : A.permanent ≤ n.factorial := by
  calc A.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A (σ i) i := rfl
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), 1 := by
        refine Finset.sum_le_sum fun σ _ ↦ Finset.prod_le_one fun i _ ↦ ?_
        rcases hA (σ i) i with h | h <;> omega
    _ = n.factorial := by simp [Fintype.card_perm]

/-- The set of permanents of matrices in `U(n, τ)` is bounded above by `n!`. -/
theorem bddAbove_permanent_image_classU (n τ : ℕ) :
    BddAbove (Matrix.permanent '' classU n τ) := by
  refine ⟨n.factorial, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact permanent_le_factorial_of_isZeroOne hA.1

/-- The maximum permanent `μ(n, τ)` over all matrices in `U(n, τ)`. -/
noncomputable def maxPerm (n τ : ℕ) : ℕ :=
  sSup (Matrix.permanent '' classU n τ)

theorem maxPerm_def (n τ : ℕ) :
    maxPerm n τ = sSup (Matrix.permanent '' classU n τ) := by
  rfl

/-- Every matrix in `U(n, τ)` has permanent at most `μ(n, τ)`. -/
theorem permanent_le_maxPerm {n τ : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ classU n τ) :
    A.permanent ≤ maxPerm n τ :=
  le_csSup (bddAbove_permanent_image_classU n τ) ⟨A, hA, rfl⟩

/-- When `U(n, τ)` is nonempty, `μ(n, τ) ≤ B` iff every matrix in `U(n, τ)` has permanent `≤ B`. -/
theorem maxPerm_le_iff {n τ B : ℕ} (hne : (classU n τ).Nonempty) :
    maxPerm n τ ≤ B ↔ ∀ A ∈ classU n τ, A.permanent ≤ B := by
  rw [maxPerm_def, csSup_le_iff (bddAbove_permanent_image_classU n τ) (hne.image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- When `U(n, τ)` is nonempty, `μ(n, τ)` is attained by some matrix in `U(n, τ)`. -/
theorem exists_mem_classU_permanent_eq_maxPerm {n τ : ℕ} (hne : (classU n τ).Nonempty) :
    ∃ A ∈ classU n τ, A.permanent = maxPerm n τ := by
  have hmem := Nat.sSup_mem (hne.image Matrix.permanent) (bddAbove_permanent_image_classU n τ)
  simpa only [Set.mem_image, maxPerm_def] using hmem

/-- Characterization of `maxPerm n τ = m` by a witness and an upper bound. -/
theorem maxPerm_eq_iff {n τ m : ℕ}
    (hex : ∃ A ∈ classU n τ, A.permanent = m)
    (hub : ∀ A ∈ classU n τ, A.permanent ≤ m) :
    maxPerm n τ = m := by
  obtain ⟨A, hA, rfl⟩ := hex
  exact le_antisymm ((maxPerm_le_iff ⟨A, hA⟩).mpr hub) (permanent_le_maxPerm hA)

/-- The class `U(n, τ)` is nonempty if and only if `τ ≤ n ^ 2`. -/
theorem classU_nonempty_iff {n τ : ℕ} : (classU n τ).Nonempty ↔ τ ≤ n ^ 2 := by
  constructor
  · rintro ⟨A, hA, hτ⟩
    have hsum := zeroCount_add_oneCount_eq hA
    omega
  · intro hτ
    have hcard : τ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := by
      simpa [sq] using hτ
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hcard
    let A : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j ↦ if (i, j) ∈ S then 0 else 1
    refine ⟨A, ?_, ?_⟩
    · intro i j
      by_cases hij : (i, j) ∈ S <;> simp [A, hij]
    · rw [zeroCount_def]
      have hfilt : (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 = 0) = S := by
        ext ⟨i, j⟩
        by_cases hij : (i, j) ∈ S <;> simp [A, hij]
      rw [hfilt, hScard]

/-! ### Combinatorial equivalence (`PAQ`) -/

/-- Two `n × n` matrices are combinatorially equivalent if one is obtained from the other
by permuting rows and columns. -/
def CombEquiv {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∃ e₁ e₂ : Equiv.Perm (Fin n), B = A.submatrix e₁ e₂

theorem combEquiv_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℕ) :
    CombEquiv A B = ∃ e₁ e₂ : Equiv.Perm (Fin n), B = A.submatrix e₁ e₂ := by
  rfl

@[simp]
theorem combEquiv_refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : CombEquiv A A :=
  ⟨Equiv.refl _, Equiv.refl _, by ext i j; rfl⟩

theorem combEquiv_symm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ} (h : CombEquiv A B) :
    CombEquiv B A := by
  obtain ⟨e₁, e₂, rfl⟩ := h
  refine ⟨e₁.symm, e₂.symm, ?_⟩
  ext i j
  simp

theorem combEquiv_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℕ}
    (h₁ : CombEquiv A B) (h₂ : CombEquiv B C) : CombEquiv A C := by
  obtain ⟨e₁, e₂, rfl⟩ := h₁
  obtain ⟨f₁, f₂, rfl⟩ := h₂
  refine ⟨f₁.trans e₁, f₂.trans e₂, ?_⟩
  ext i j
  simp

theorem CombEquiv.permanent_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ} (h : CombEquiv A B) :
    A.permanent = B.permanent := by
  obtain ⟨e₁, e₂, rfl⟩ := h
  have hsub : A.submatrix e₁ e₂ = (A.submatrix e₁ id).submatrix id e₂ := by
    ext i j; rfl
  rw [hsub, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]

theorem CombEquiv.isZeroOneMatrix {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (h : CombEquiv A B) (hA : IsZeroOneMatrix A) : IsZeroOneMatrix B := by
  obtain ⟨e₁, e₂, rfl⟩ := h
  exact hA.submatrix_equiv e₁ e₂

theorem CombEquiv.zeroCount_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ} (h : CombEquiv A B) :
    zeroCount A = zeroCount B := by
  obtain ⟨e₁, e₂, rfl⟩ := h
  exact (zeroCount_submatrix_equiv A e₁ e₂).symm

theorem CombEquiv.oneCount_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ} (h : CombEquiv A B) :
    oneCount A = oneCount B := by
  obtain ⟨e₁, e₂, rfl⟩ := h
  exact (oneCount_submatrix_equiv A e₁ e₂).symm

theorem CombEquiv.mem_classU_iff {n τ : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (h : CombEquiv A B) : A ∈ classU n τ ↔ B ∈ classU n τ := by
  constructor
  · rintro ⟨h01, hτ⟩
    exact ⟨h.isZeroOneMatrix h01, h.zeroCount_eq ▸ hτ⟩
  · rintro ⟨h01, hτ⟩
    have hs := combEquiv_symm h
    exact ⟨hs.isZeroOneMatrix h01, hs.zeroCount_eq ▸ hτ⟩

/-- Combinatorial equivalence coincides with two-sided multiplication `P A Q` by
permutation matrices. -/
theorem combEquiv_iff_permMatrix_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℕ) :
    CombEquiv A B ↔
      ∃ e₁ e₂ : Equiv.Perm (Fin n), B = e₁.permMatrix ℕ * A * e₂.permMatrix ℕ := by
  constructor
  · rintro ⟨e₁, e₂, rfl⟩
    refine ⟨e₁, e₂.symm, ?_⟩
    rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp
  · rintro ⟨e₁, e₂, rfl⟩
    refine ⟨e₁, e₂.symm, ?_⟩
    rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp

/-! ### All-ones matrix, direct sum, block-diagonal all-ones matrix, and `K_{n, σ}` -/

/-- The `k × k` all-ones matrix `J_k` over `ℕ`. -/
def allOnesMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℕ :=
  Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (k : ℕ) :
    allOnesMatrix k = Matrix.of fun _ _ ↦ 1 := by
  rfl

@[simp]
theorem allOnesMatrix_apply (k : ℕ) (i j : Fin k) : allOnesMatrix k i j = 1 := by
  rfl

theorem isZeroOneMatrix_allOnesMatrix (k : ℕ) : IsZeroOneMatrix (allOnesMatrix k) :=
  fun _ _ ↦ Or.inr rfl

@[simp]
theorem oneCount_allOnesMatrix (k : ℕ) : oneCount (allOnesMatrix k) = k ^ 2 := by
  rw [oneCount_def]
  simp [allOnesMatrix_apply, sq]

@[simp]
theorem zeroCount_allOnesMatrix (k : ℕ) : zeroCount (allOnesMatrix k) = 0 := by
  have h := zeroCount_add_oneCount_eq (isZeroOneMatrix_allOnesMatrix k)
  rw [oneCount_allOnesMatrix] at h
  omega

@[simp]
theorem permanent_allOnesMatrix (k : ℕ) : (allOnesMatrix k).permanent = k.factorial := by
  change (∑ _σ : Equiv.Perm (Fin k), ∏ _i : Fin k, (1 : ℕ)) = k.factorial
  simp [Fintype.card_perm]

@[simp]
theorem rowSupportCard_allOnesMatrix (k : ℕ) (i : Fin k) :
    (allOnesMatrix k).rowSupportCard i = k := by
  rw [Matrix.rowSupportCard_eq_card_filter]
  simp [allOnesMatrix_apply]

/-- Direct sum `A ⊕ B` of square matrices of sizes `m` and `n`, reindexed to `Fin (m + n)`. -/
def blockDiagSum {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℕ :=
  (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem blockDiagSum_def {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) :
    blockDiagSum A B =
      (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rfl

@[simp]
theorem blockDiagSum_apply_castAdd_castAdd {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (i j : Fin m) :
    blockDiagSum A B (Fin.castAdd n i) (Fin.castAdd n j) = A i j := by
  rw [blockDiagSum_def, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]

@[simp]
theorem blockDiagSum_apply_castAdd_natAdd {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (i : Fin m) (j : Fin n) :
    blockDiagSum A B (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by
  rw [blockDiagSum_def, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

@[simp]
theorem blockDiagSum_apply_natAdd_castAdd {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) (j : Fin m) :
    blockDiagSum A B (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by
  rw [blockDiagSum_def, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

@[simp]
theorem blockDiagSum_apply_natAdd_natAdd {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    blockDiagSum A B (Fin.natAdd m i) (Fin.natAdd m j) = B i j := by
  rw [blockDiagSum_def, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]

private theorem permanent_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R] (e : α ≃ β) (M : Matrix β β R) :
    (M.submatrix e e).permanent = M.permanent := by
  change ∑ σ : Equiv.Perm α, ∏ i : α, M (e (σ i)) (e i) =
    ∑ τ : Equiv.Perm β, ∏ j : β, M (τ j) j
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  simp [Equiv.permCongr_apply]

private theorem permanent_fromBlocks_zero₂₁ {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R]
    (A : Matrix α α R) (B : Matrix α β R) (D : Matrix β β R) :
    (Matrix.fromBlocks A B 0 D).permanent = A.permanent * D.permanent := by
  classical
  change (∑ σ : Equiv.Perm (α ⊕ β), ∏ x : α ⊕ β, Matrix.fromBlocks A B 0 D (σ x) x) =
    (∑ σ₁ : Equiv.Perm α, ∏ a : α, A (σ₁ a) a) * (∑ σ₂ : Equiv.Perm β, ∏ b : β, D (σ₂ b) b)
  let S : Finset (Equiv.Perm (α ⊕ β)) :=
    (Finset.univ : Finset (Equiv.Perm α × Equiv.Perm β)).image
      fun p ↦ Equiv.Perm.sumCongr p.1 p.2
  have hsub : ∑ σ : Equiv.Perm (α ⊕ β), ∏ x : α ⊕ β, Matrix.fromBlocks A B 0 D (σ x) x =
      ∑ σ ∈ S, ∏ x : α ⊕ β, Matrix.fromBlocks A B 0 D (σ x) x := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun σ _ hσ ↦ ?_).symm
    have hnot : ¬∀ a : α, ∃ a' : α, σ (Sum.inl a) = Sum.inl a' := by
      intro hall
      let f₁ : α → α := fun a ↦ (hall a).choose
      have hf₁ : ∀ a, σ (Sum.inl a) = Sum.inl (f₁ a) := fun a ↦ (hall a).choose_spec
      have hinj₁ : Function.Injective f₁ := by
        intro a₁ a₂ h
        apply Sum.inl_injective
        apply σ.injective
        rw [hf₁ a₁, hf₁ a₂, h]
      let σ₁ : Equiv.Perm α := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hinj₁)
      have hσ₁ : ∀ a, σ (Sum.inl a) = Sum.inl (σ₁ a) := hf₁
      have hnot_inl : ∀ b : β, ∃ b' : β, σ (Sum.inr b) = Sum.inr b' := by
        intro b
        rcases h : σ (Sum.inr b) with a' | b'
        · exfalso
          have h1 : σ (Sum.inl (σ₁.symm a')) = σ (Sum.inr b) := by
            rw [hσ₁, Equiv.apply_symm_apply, h]
          exact Sum.inl_ne_inr (σ.injective h1)
        · exact ⟨b', rfl⟩
      let f₂ : β → β := fun b ↦ (hnot_inl b).choose
      have hf₂ : ∀ b, σ (Sum.inr b) = Sum.inr (f₂ b) := fun b ↦ (hnot_inl b).choose_spec
      have hinj₂ : Function.Injective f₂ := by
        intro b₁ b₂ h
        apply Sum.inr_injective
        apply σ.injective
        rw [hf₂ b₁, hf₂ b₂, h]
      let σ₂ : Equiv.Perm β := Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hinj₂)
      have hσ₂ : ∀ b, σ (Sum.inr b) = Sum.inr (σ₂ b) := hf₂
      have heq : Equiv.Perm.sumCongr σ₁ σ₂ = σ := by
        ext x
        cases x with
        | inl a => exact (hσ₁ a).symm
        | inr b => exact (hσ₂ b).symm
      exact hσ (Finset.mem_image.mpr ⟨(σ₁, σ₂), Finset.mem_univ _, heq⟩)
    obtain ⟨a, ha⟩ := not_forall.mp hnot
    rcases hx : σ (Sum.inl a) with a' | b'
    · exact absurd ⟨a', hx⟩ ha
    · refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a)) ?_
      rw [hx, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  rw [hsub, Finset.sum_image]
  · rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.prod_sum_type]
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  · intro p₁ _ p₂ _ h
    have hfun := DFunLike.congr_fun h
    ext a
    · exact Sum.inl_injective (hfun (Sum.inl a))
    · exact Sum.inr_injective (hfun (Sum.inr a))

theorem isZeroOneMatrix_blockDiagSum {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsZeroOneMatrix A) (hB : IsZeroOneMatrix B) :
    IsZeroOneMatrix (blockDiagSum A B) := by
  intro i j
  rw [blockDiagSum_def, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
  · simpa [Matrix.fromBlocks_apply₁₁] using hA i₁ j₁
  · left; simp [Matrix.fromBlocks_apply₁₂]
  · left; simp [Matrix.fromBlocks_apply₂₁]
  · simpa [Matrix.fromBlocks_apply₂₂] using hB i₂ j₂

theorem rowSupportCard_blockDiagSum_left {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (i : Fin m) :
    (blockDiagSum A B).rowSupportCard (Fin.castAdd n i) = A.rowSupportCard i := by
  rw [Matrix.rowSupportCard_eq_card_filter, Matrix.rowSupportCard_eq_card_filter]
  symm
  refine Finset.card_bij (fun j _ ↦ Fin.castAdd n j) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    simpa [blockDiagSum_apply_castAdd_castAdd] using hj
  · intro j₁ _ j₂ _ h
    exact Fin.castAdd_injective m n h
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    rcases h : finSumFinEquiv.symm j with j₁ | j₂
    · have hj' : j = Fin.castAdd n j₁ := by
        simpa [finSumFinEquiv_apply_left] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      subst hj'
      refine ⟨j₁, ?_, rfl⟩
      simpa [blockDiagSum_apply_castAdd_castAdd] using hj
    · exfalso
      have hj' : j = Fin.natAdd m j₂ := by
        simpa [finSumFinEquiv_apply_right] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      subst hj'
      simp [blockDiagSum_apply_castAdd_natAdd] at hj

theorem rowSupportCard_blockDiagSum_right {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) :
    (blockDiagSum A B).rowSupportCard (Fin.natAdd m i) = B.rowSupportCard i := by
  rw [Matrix.rowSupportCard_eq_card_filter, Matrix.rowSupportCard_eq_card_filter]
  symm
  refine Finset.card_bij (fun j _ ↦ Fin.natAdd m j) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    simpa [blockDiagSum_apply_natAdd_natAdd] using hj
  · intro j₁ _ j₂ _ h
    exact Fin.natAdd_injective n m h
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    rcases h : finSumFinEquiv.symm j with j₁ | j₂
    · exfalso
      have hj' : j = Fin.castAdd n j₁ := by
        simpa [finSumFinEquiv_apply_left] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      subst hj'
      simp [blockDiagSum_apply_natAdd_castAdd] at hj
    · have hj' : j = Fin.natAdd m j₂ := by
        simpa [finSumFinEquiv_apply_right] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      subst hj'
      refine ⟨j₂, ?_, rfl⟩
      simpa [blockDiagSum_apply_natAdd_natAdd] using hj

@[simp]
theorem oneCount_blockDiagSum {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) :
    oneCount (blockDiagSum A B) = oneCount A + oneCount B := by
  rw [oneCount_def, oneCount_def, oneCount_def]
  have hpart : (Finset.univ.filter fun p : Fin (m + n) × Fin (m + n) ↦
        blockDiagSum A B p.1 p.2 = 1) =
      ((Finset.univ.filter fun p : Fin m × Fin m ↦ A p.1 p.2 = 1).image
        (fun p ↦ (Fin.castAdd n p.1, Fin.castAdd n p.2))) ∪
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ B p.1 p.2 = 1).image
        (fun p ↦ (Fin.natAdd m p.1, Fin.natAdd m p.2))) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · intro h
      rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
        rcases hj : finSumFinEquiv.symm j with j₁ | j₂
      · have hi' : i = Fin.castAdd n i₁ := by
          simpa [finSumFinEquiv_apply_left] using (Equiv.symm_apply_eq finSumFinEquiv).mp hi
        have hj' : j = Fin.castAdd n j₁ := by
          simpa [finSumFinEquiv_apply_left] using (Equiv.symm_apply_eq finSumFinEquiv).mp hj
        subst hi'; subst hj'
        exact Or.inl ⟨i₁, j₁, by simpa [blockDiagSum_apply_castAdd_castAdd] using h, rfl, rfl⟩
      · have hi' : i = Fin.castAdd n i₁ := by
          simpa [finSumFinEquiv_apply_left] using (Equiv.symm_apply_eq finSumFinEquiv).mp hi
        have hj' : j = Fin.natAdd m j₂ := by
          simpa [finSumFinEquiv_apply_right] using (Equiv.symm_apply_eq finSumFinEquiv).mp hj
        subst hi'; subst hj'
        simp [blockDiagSum_apply_castAdd_natAdd] at h
      · have hi' : i = Fin.natAdd m i₂ := by
          simpa [finSumFinEquiv_apply_right] using (Equiv.symm_apply_eq finSumFinEquiv).mp hi
        have hj' : j = Fin.castAdd n j₁ := by
          simpa [finSumFinEquiv_apply_left] using (Equiv.symm_apply_eq finSumFinEquiv).mp hj
        subst hi'; subst hj'
        simp [blockDiagSum_apply_natAdd_castAdd] at h
      · have hi' : i = Fin.natAdd m i₂ := by
          simpa [finSumFinEquiv_apply_right] using (Equiv.symm_apply_eq finSumFinEquiv).mp hi
        have hj' : j = Fin.natAdd m j₂ := by
          simpa [finSumFinEquiv_apply_right] using (Equiv.symm_apply_eq finSumFinEquiv).mp hj
        subst hi'; subst hj'
        exact Or.inr ⟨i₂, j₂, by simpa [blockDiagSum_apply_natAdd_natAdd] using h, rfl, rfl⟩
    · rintro (⟨i₁, j₁, h, rfl, rfl⟩ | ⟨i₂, j₂, h, rfl, rfl⟩)
      · simpa [blockDiagSum_apply_castAdd_castAdd] using h
      · simpa [blockDiagSum_apply_natAdd_natAdd] using h
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · intro p₁ p₂ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.natAdd_injective n m h.1) (Fin.natAdd_injective n m h.2)
  · intro p₁ p₂ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.castAdd_injective m n h.1) (Fin.castAdd_injective m n h.2)
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [mem_image, Prod.exists] at hx₁ hx₂
    obtain ⟨a₁, b₁, _, rfl⟩ := hx₁
    obtain ⟨a₂, b₂, _, h⟩ := hx₂
    have hval := congrArg (fun p : Fin (m + n) × Fin (m + n) ↦ p.1.val) h
    dsimp at hval
    omega

@[simp]
theorem permanent_blockDiagSum {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) :
    (blockDiagSum A B).permanent = A.permanent * B.permanent := by
  rw [blockDiagSum_def, permanent_submatrix_equiv, permanent_fromBlocks_zero₂₁]

/-- Direct sum of `a` copies of the `k × k` all-ones matrix `J_k`. -/
def repeatAllOnes (a k : ℕ) : Matrix (Fin (a * k)) (Fin (a * k)) ℕ :=
  match a with
  | 0 => Matrix.of fun i _ ↦ Fin.elim0 (finCongr (Nat.zero_mul k) i)
  | a + 1 =>
    (blockDiagSum (repeatAllOnes a k) (allOnesMatrix k)).submatrix
      (finCongr (Nat.succ_mul a k)) (finCongr (Nat.succ_mul a k))

theorem repeatAllOnes_apply (a k : ℕ) (i j : Fin (a * k)) :
    repeatAllOnes a k i j = if i.val / k = j.val / k then 1 else 0 := by
  induction a with
  | zero => exact Fin.elim0 (finCongr (Nat.zero_mul k) i)
  | succ a ih =>
    change blockDiagSum (repeatAllOnes a k) (allOnesMatrix k)
      (finCongr (Nat.succ_mul a k) i) (finCongr (Nat.succ_mul a k) j) = _
    by_cases hi : i.val < a * k <;> by_cases hj : j.val < a * k
    · have hi' : finCongr (Nat.succ_mul a k) i = Fin.castAdd k ⟨i.val, hi⟩ := by
        ext; simp
      have hj' : finCongr (Nat.succ_mul a k) j = Fin.castAdd k ⟨j.val, hj⟩ := by
        ext; simp
      rw [hi', hj', blockDiagSum_apply_castAdd_castAdd, ih]
    · have hi' : finCongr (Nat.succ_mul a k) i = Fin.castAdd k ⟨i.val, hi⟩ := by
        ext; simp
      have hj_lt : j.val - a * k < k := by
        have hlt : j.val < a * k + k := by simpa [Nat.succ_mul] using j.isLt
        omega
      have hj' : finCongr (Nat.succ_mul a k) j = Fin.natAdd (a * k) ⟨j.val - a * k, hj_lt⟩ := by
        ext; simp; omega
      rw [hi', hj', blockDiagSum_apply_castAdd_natAdd]
      have hkpos : 0 < k := by omega
      have h1 : i.val / k < a := (Nat.div_lt_iff_lt_mul hkpos).mpr hi
      have h2 : a ≤ j.val / k := (Nat.le_div_iff_mul_le hkpos).mpr (by omega)
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm
    · have hj' : finCongr (Nat.succ_mul a k) j = Fin.castAdd k ⟨j.val, hj⟩ := by
        ext; simp
      have hi_lt : i.val - a * k < k := by
        have hlt : i.val < a * k + k := by simpa [Nat.succ_mul] using i.isLt
        omega
      have hi' : finCongr (Nat.succ_mul a k) i = Fin.natAdd (a * k) ⟨i.val - a * k, hi_lt⟩ := by
        ext; simp; omega
      rw [hi', hj', blockDiagSum_apply_natAdd_castAdd]
      have hkpos : 0 < k := by omega
      have h1 : a ≤ i.val / k := (Nat.le_div_iff_mul_le hkpos).mpr (by omega)
      have h2 : j.val / k < a := (Nat.div_lt_iff_lt_mul hkpos).mpr hj
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).symm
    · have hi_lt : i.val - a * k < k := by
        have hlt : i.val < a * k + k := by simpa [Nat.succ_mul] using i.isLt
        omega
      have hj_lt : j.val - a * k < k := by
        have hlt : j.val < a * k + k := by simpa [Nat.succ_mul] using j.isLt
        omega
      have hi' : finCongr (Nat.succ_mul a k) i = Fin.natAdd (a * k) ⟨i.val - a * k, hi_lt⟩ := by
        ext; simp; omega
      have hj' : finCongr (Nat.succ_mul a k) j = Fin.natAdd (a * k) ⟨j.val - a * k, hj_lt⟩ := by
        ext; simp; omega
      rw [hi', hj', blockDiagSum_apply_natAdd_natAdd, allOnesMatrix_apply]
      have hkpos : 0 < k := by omega
      have hi_div : i.val / k = a := by
        have hlo : a ≤ i.val / k := (Nat.le_div_iff_mul_le hkpos).mpr (by omega)
        have hhi : i.val / k < a + 1 := (Nat.div_lt_iff_lt_mul hkpos).mpr i.isLt
        omega
      have hj_div : j.val / k = a := by
        have hlo : a ≤ j.val / k := (Nat.le_div_iff_mul_le hkpos).mpr (by omega)
        have hhi : j.val / k < a + 1 := (Nat.div_lt_iff_lt_mul hkpos).mpr j.isLt
        omega
      rw [hi_div, hj_div, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem isZeroOneMatrix_repeatAllOnes (a k : ℕ) :
    IsZeroOneMatrix (repeatAllOnes a k) := by
  intro i j
  rw [repeatAllOnes_apply]
  split_ifs <;> simp

@[simp]
theorem oneCount_repeatAllOnes (a k : ℕ) :
    oneCount (repeatAllOnes a k) = a * k ^ 2 := by
  induction a with
  | zero =>
    rw [oneCount_def]
    simp
  | succ a ih =>
    change oneCount ((blockDiagSum (repeatAllOnes a k) (allOnesMatrix k)).submatrix
      (finCongr (Nat.succ_mul a k)) (finCongr (Nat.succ_mul a k))) = (a + 1) * k ^ 2
    rw [oneCount_submatrix_equiv, oneCount_blockDiagSum, ih, oneCount_allOnesMatrix]
    ring

@[simp]
theorem permanent_repeatAllOnes (a k : ℕ) :
    (repeatAllOnes a k).permanent = k.factorial ^ a := by
  induction a with
  | zero =>
    have : IsEmpty (Fin (0 * k)) := by rw [Nat.zero_mul]; infer_instance
    simp [Matrix.permanent_isEmpty]
  | succ a ih =>
    change ((blockDiagSum (repeatAllOnes a k) (allOnesMatrix k)).submatrix
      (finCongr (Nat.succ_mul a k)) (finCongr (Nat.succ_mul a k))).permanent =
      k.factorial ^ (a + 1)
    rw [permanent_submatrix_equiv, permanent_blockDiagSum, ih, permanent_allOnesMatrix, pow_succ]

@[simp]
theorem rowSupportCard_repeatAllOnes (a k : ℕ) (i : Fin (a * k)) :
    (repeatAllOnes a k).rowSupportCard i = k := by
  induction a with
  | zero => exact Fin.elim0 (finCongr (Nat.zero_mul k) i)
  | succ a ih =>
    change ((blockDiagSum (repeatAllOnes a k) (allOnesMatrix k)).submatrix
      (finCongr (Nat.succ_mul a k)) (finCongr (Nat.succ_mul a k))).rowSupportCard i = k
    rw [Matrix.rowSupportCard_submatrix_equiv]
    by_cases hi : i.val < a * k
    · have hi' : finCongr (Nat.succ_mul a k) i = Fin.castAdd k ⟨i.val, hi⟩ := by ext; simp
      rw [hi', rowSupportCard_blockDiagSum_left, ih]
    · have hi_lt : i.val - a * k < k := by
        have hlt : i.val < a * k + k := by simpa [Nat.succ_mul] using i.isLt
        omega
      have hi' : finCongr (Nat.succ_mul a k) i = Fin.natAdd (a * k) ⟨i.val - a * k, hi_lt⟩ := by
        ext; simp; omega
      rw [hi', rowSupportCard_blockDiagSum_right, rowSupportCard_allOnesMatrix]

/-- Block-diagonal `(0, 1)`-matrix consisting of `a` diagonal blocks `J_{k+1}` followed by
`b` diagonal blocks `J_k`. -/
def blockDiagAllOnes (a b k : ℕ) :
    Matrix (Fin (a * (k + 1) + b * k)) (Fin (a * (k + 1) + b * k)) ℕ :=
  blockDiagSum (repeatAllOnes a (k + 1)) (repeatAllOnes b k)

theorem blockDiagAllOnes_def (a b k : ℕ) :
    blockDiagAllOnes a b k = blockDiagSum (repeatAllOnes a (k + 1)) (repeatAllOnes b k) := by
  rfl

theorem isZeroOneMatrix_blockDiagAllOnes (a b k : ℕ) :
    IsZeroOneMatrix (blockDiagAllOnes a b k) :=
  isZeroOneMatrix_blockDiagSum (isZeroOneMatrix_repeatAllOnes a (k + 1))
    (isZeroOneMatrix_repeatAllOnes b k)

@[simp]
theorem oneCount_blockDiagAllOnes (a b k : ℕ) :
    oneCount (blockDiagAllOnes a b k) = a * (k + 1) ^ 2 + b * k ^ 2 := by
  rw [blockDiagAllOnes_def, oneCount_blockDiagSum, oneCount_repeatAllOnes, oneCount_repeatAllOnes]

@[simp]
theorem permanent_blockDiagAllOnes (a b k : ℕ) :
    (blockDiagAllOnes a b k).permanent = (k + 1).factorial ^ a * k.factorial ^ b := by
  rw [blockDiagAllOnes_def, permanent_blockDiagSum, permanent_repeatAllOnes,
    permanent_repeatAllOnes]

theorem rowSupportCard_blockDiagAllOnes_castAdd (a b k : ℕ) (i : Fin (a * (k + 1))) :
    (blockDiagAllOnes a b k).rowSupportCard (Fin.castAdd (b * k) i) = k + 1 := by
  rw [blockDiagAllOnes_def, rowSupportCard_blockDiagSum_left, rowSupportCard_repeatAllOnes]

theorem rowSupportCard_blockDiagAllOnes_natAdd (a b k : ℕ) (i : Fin (b * k)) :
    (blockDiagAllOnes a b k).rowSupportCard (Fin.natAdd (a * (k + 1)) i) = k := by
  rw [blockDiagAllOnes_def, rowSupportCard_blockDiagSum_right, rowSupportCard_repeatAllOnes]

theorem rowSupportCard_blockDiagAllOnes_mem (a b k : ℕ)
    (i : Fin (a * (k + 1) + b * k)) :
    (blockDiagAllOnes a b k).rowSupportCard i = k + 1 ∨
      (blockDiagAllOnes a b k).rowSupportCard i = k := by
  rcases h : finSumFinEquiv.symm i with i₁ | i₂
  · have hi : i = Fin.castAdd (b * k) i₁ := by
      simpa [finSumFinEquiv_apply_left] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
    rw [hi, rowSupportCard_blockDiagAllOnes_castAdd]
    exact Or.inl rfl
  · have hi : i = Fin.natAdd (a * (k + 1)) i₂ := by
      simpa [finSumFinEquiv_apply_right] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
    rw [hi, rowSupportCard_blockDiagAllOnes_natAdd]
    exact Or.inr rfl

theorem card_rowSupportCard_blockDiagAllOnes_succ (a b k : ℕ) :
    (Finset.univ.filter fun i : Fin (a * (k + 1) + b * k) ↦
      (blockDiagAllOnes a b k).rowSupportCard i = k + 1).card = a * (k + 1) := by
  refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin (a * (k + 1)))).card = a * (k + 1))
  symm
  refine Finset.card_bij (fun i _ ↦ Fin.castAdd (b * k) i) ?_ ?_ ?_
  · intro i _
    simp [rowSupportCard_blockDiagAllOnes_castAdd]
  · intro i₁ _ i₂ _ h
    exact Fin.castAdd_injective (a * (k + 1)) (b * k) h
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    rcases h : finSumFinEquiv.symm i with i₁ | i₂
    · have hi' : i = Fin.castAdd (b * k) i₁ := by
        simpa [finSumFinEquiv_apply_left] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      exact ⟨i₁, Finset.mem_univ _, hi'.symm⟩
    · exfalso
      have hi' : i = Fin.natAdd (a * (k + 1)) i₂ := by
        simpa [finSumFinEquiv_apply_right] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      rw [hi', rowSupportCard_blockDiagAllOnes_natAdd] at hi
      omega

theorem card_rowSupportCard_blockDiagAllOnes_eq (a b k : ℕ) :
    (Finset.univ.filter fun i : Fin (a * (k + 1) + b * k) ↦
      (blockDiagAllOnes a b k).rowSupportCard i = k).card = b * k := by
  refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin (b * k))).card = b * k)
  symm
  refine Finset.card_bij (fun i _ ↦ Fin.natAdd (a * (k + 1)) i) ?_ ?_ ?_
  · intro i _
    simp [rowSupportCard_blockDiagAllOnes_natAdd]
  · intro i₁ _ i₂ _ h
    exact Fin.natAdd_injective (b * k) (a * (k + 1)) h
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    rcases h : finSumFinEquiv.symm i with i₁ | i₂
    · exfalso
      have hi' : i = Fin.castAdd (b * k) i₁ := by
        simpa [finSumFinEquiv_apply_left] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      rw [hi', rowSupportCard_blockDiagAllOnes_castAdd] at hi
      omega
    · have hi' : i = Fin.natAdd (a * (k + 1)) i₂ := by
        simpa [finSumFinEquiv_apply_right] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      exact ⟨i₂, Finset.mem_univ _, hi'.symm⟩

/-- `blockDiagAllOnes` is rectangular (closed under `2 × 2` completions of `1`-entries). -/
theorem rectangular_blockDiagAllOnes (a b k : ℕ)
    (i₁ i₂ j₁ j₂ : Fin (a * (k + 1) + b * k))
    (h11 : blockDiagAllOnes a b k i₁ j₁ = 1)
    (h21 : blockDiagAllOnes a b k i₂ j₁ = 1)
    (h12 : blockDiagAllOnes a b k i₁ j₂ = 1) :
    blockDiagAllOnes a b k i₂ j₂ = 1 := by
  rcases hi₁ : finSumFinEquiv.symm i₁ with a₁ | b₁ <;>
    rcases hi₂ : finSumFinEquiv.symm i₂ with a₂ | b₂ <;>
    rcases hj₁ : finSumFinEquiv.symm j₁ with c₁ | d₁ <;>
    rcases hj₂ : finSumFinEquiv.symm j₂ with c₂ | d₂
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₁,
      Matrix.fromBlocks_apply₁₁, repeatAllOnes_apply] at h11
    rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₂, hj₁,
      Matrix.fromBlocks_apply₁₁, repeatAllOnes_apply] at h21
    rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₂,
      Matrix.fromBlocks_apply₁₁, repeatAllOnes_apply] at h12
    rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₂, hj₂,
      Matrix.fromBlocks_apply₁₁, repeatAllOnes_apply]
    split_ifs at h11 h21 h12 ⊢ <;> omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₂,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] at h12
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] at h11
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] at h11
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₂, hj₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] at h21
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₂, hj₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] at h21
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] at h11
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] at h11
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] at h11
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] at h11
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₂, hj₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] at h21
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₂, hj₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] at h21
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] at h11
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₁,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] at h11
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₂,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] at h12
    omega
  · rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₁,
      Matrix.fromBlocks_apply₂₂, repeatAllOnes_apply] at h11
    rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₂, hj₁,
      Matrix.fromBlocks_apply₂₂, repeatAllOnes_apply] at h21
    rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₁, hj₂,
      Matrix.fromBlocks_apply₂₂, repeatAllOnes_apply] at h12
    rw [blockDiagAllOnes_def, blockDiagSum_def, Matrix.submatrix_apply, hi₂, hj₂,
      Matrix.fromBlocks_apply₂₂, repeatAllOnes_apply]
    split_ifs at h11 h21 h12 ⊢ <;> omega

/-- The extremal block-diagonal matrix `K_{n, σ}` having `(σ - k * n) / (k + 1)` blocks of
`J_{k+1}` and `((k + 1) * n - σ) / k` blocks of `J_k`, reindexed to `Fin n`. -/
def matrixK {n σ k : ℕ}
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n) :
    Matrix (Fin n) (Fin n) ℕ :=
  (blockDiagAllOnes ((σ - k * n) / (k + 1)) (((k + 1) * n - σ) / k) k).submatrix
    (finCongr hsum.symm) (finCongr hsum.symm)

theorem matrixK_def {n σ k : ℕ}
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n) :
    matrixK hsum =
      (blockDiagAllOnes ((σ - k * n) / (k + 1)) (((k + 1) * n - σ) / k) k).submatrix
        (finCongr hsum.symm) (finCongr hsum.symm) := by
  rfl

theorem isZeroOneMatrix_matrixK {n σ k : ℕ}
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n) :
    IsZeroOneMatrix (matrixK hsum) :=
  (isZeroOneMatrix_blockDiagAllOnes _ _ _).submatrix_equiv _ _

theorem oneCount_matrixK {n σ k : ℕ}
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n) :
    oneCount (matrixK hsum) =
      ((σ - k * n) / (k + 1)) * (k + 1) ^ 2 + (((k + 1) * n - σ) / k) * k ^ 2 := by
  rw [matrixK_def, oneCount_submatrix_equiv, oneCount_blockDiagAllOnes]

theorem oneCount_matrixK_eq {n σ k : ℕ}
    (hlo : k * n ≤ σ) (hhi : σ ≤ (k + 1) * n)
    (hdvd1 : (k + 1) ∣ (σ - k * n)) (hdvd2 : k ∣ ((k + 1) * n - σ))
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n) :
    oneCount (matrixK hsum) = σ := by
  rw [oneCount_matrixK hsum]
  have h1 : ((σ - k * n) / (k + 1)) * (k + 1) = σ - k * n := Nat.div_mul_cancel hdvd1
  have h2 : (((k + 1) * n - σ) / k) * k = (k + 1) * n - σ := Nat.div_mul_cancel hdvd2
  have hsq1 : ((σ - k * n) / (k + 1)) * (k + 1) ^ 2 = (σ - k * n) * (k + 1) := by
    calc ((σ - k * n) / (k + 1)) * (k + 1) ^ 2
        = ((σ - k * n) / (k + 1)) * (k + 1) * (k + 1) := by ring
      _ = (σ - k * n) * (k + 1) := by rw [h1]
  have hsq2 : (((k + 1) * n - σ) / k) * k ^ 2 = ((k + 1) * n - σ) * k := by
    calc (((k + 1) * n - σ) / k) * k ^ 2
        = (((k + 1) * n - σ) / k) * k * k := by ring
      _ = ((k + 1) * n - σ) * k := by rw [h2]
  rw [hsq1, hsq2]
  zify [hlo, hhi]
  ring

theorem mem_classU_matrixK {n τ σ k : ℕ}
    (hτσ : τ + σ = n ^ 2) (hlo : k * n ≤ σ) (hhi : σ ≤ (k + 1) * n)
    (hdvd1 : (k + 1) ∣ (σ - k * n)) (hdvd2 : k ∣ ((k + 1) * n - σ))
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n) :
    matrixK hsum ∈ classU n τ := by
  refine ⟨isZeroOneMatrix_matrixK hsum, ?_⟩
  have htot := zeroCount_add_oneCount_eq (isZeroOneMatrix_matrixK hsum)
  have hone := oneCount_matrixK_eq hlo hhi hdvd1 hdvd2 hsum
  omega

theorem permanent_matrixK {n σ k : ℕ}
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n) :
    (matrixK hsum).permanent =
      (k + 1).factorial ^ ((σ - k * n) / (k + 1)) *
        k.factorial ^ (((k + 1) * n - σ) / k) := by
  rw [matrixK_def, permanent_submatrix_equiv, permanent_blockDiagAllOnes]

theorem rectangular_matrixK {n σ k : ℕ}
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n)
    (i₁ i₂ j₁ j₂ : Fin n)
    (h11 : matrixK hsum i₁ j₁ = 1) (h21 : matrixK hsum i₂ j₁ = 1)
    (h12 : matrixK hsum i₁ j₂ = 1) :
    matrixK hsum i₂ j₂ = 1 :=
  rectangular_blockDiagAllOnes _ _ _ _ _ _ _ h11 h21 h12

theorem card_rowSupportCard_matrixK_succ {n σ k : ℕ}
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n) :
    (Finset.univ.filter fun i : Fin n ↦ (matrixK hsum).rowSupportCard i = k + 1).card =
      ((σ - k * n) / (k + 1)) * (k + 1) := by
  rw [← card_rowSupportCard_blockDiagAllOnes_succ ((σ - k * n) / (k + 1))
    (((k + 1) * n - σ) / k) k]
  refine Finset.card_bij (fun i _ ↦ finCongr hsum.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rwa [matrixK_def, Matrix.rowSupportCard_submatrix_equiv] at hi
  · intro i₁ _ i₂ _ h
    exact (finCongr hsum.symm).injective h
  · intro j hj
    refine ⟨finCongr hsum j, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    rw [matrixK_def, Matrix.rowSupportCard_submatrix_equiv]
    simpa using hj

theorem card_rowSupportCard_matrixK_eq {n σ k : ℕ}
    (hsum : ((σ - k * n) / (k + 1)) * (k + 1) + (((k + 1) * n - σ) / k) * k = n) :
    (Finset.univ.filter fun i : Fin n ↦ (matrixK hsum).rowSupportCard i = k).card =
      (((k + 1) * n - σ) / k) * k := by
  rw [← card_rowSupportCard_blockDiagAllOnes_eq ((σ - k * n) / (k + 1))
    (((k + 1) * n - σ) / k) k]
  refine Finset.card_bij (fun i _ ↦ finCongr hsum.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rwa [matrixK_def, Matrix.rowSupportCard_submatrix_equiv] at hi
  · intro i₁ _ i₂ _ h
    exact (finCongr hsum.symm).injective h
  · intro j hj
    refine ⟨finCongr hsum j, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    rw [matrixK_def, Matrix.rowSupportCard_submatrix_equiv]
    simpa using hj

/-! ### Laplace expansion of `Matrix.permanent` and minor row/column supports -/

/-- Laplace expansion of `Matrix.permanent` along column `0`. -/
private theorem permanent_eq_sum_col_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) :
    A.permanent =
      ∑ i : Fin (n + 1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  change (∑ σ : Equiv.Perm (Fin (n + 1)), ∏ j : Fin (n + 1), A (σ j) j) = _
  rw [Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases i using Fin.cases with
  | zero =>
    rw [Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Fin.succAbove_zero]
  | succ i =>
    have hperm : (A.submatrix i.succ.succAbove Fin.succ).permanent =
        ((A.submatrix i.succ.succAbove Fin.succ).submatrix i.cycleRange id).permanent :=
      (Matrix.permanent_permute_cols i.cycleRange _).symm
    rw [hperm, Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Matrix.submatrix_apply, id_eq,
      Fin.succAbove_cycleRange]

/-- Laplace expansion of `Matrix.permanent` along row `0`. -/
private theorem permanent_eq_sum_row_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) :
    A.permanent =
      ∑ j : Fin (n + 1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose A, permanent_eq_sum_col_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.permanent_transpose]
  simp only [Matrix.transpose_apply, Matrix.transpose_submatrix, Matrix.transpose_transpose]

/-- Laplace expansion of `Matrix.permanent` along an arbitrary row `i`. -/
theorem permanent_eq_sum_row {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ)
    (i : Fin (n + 1)) :
    A.permanent =
      ∑ j : Fin (n + 1), A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  let π : Equiv.Perm (Fin (n + 1)) := i.cycleRange⁻¹
  rw [← Matrix.permanent_permute_cols π A, permanent_eq_sum_row_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : π 0 = i := by simp [π]
  have hsub : (A.submatrix π id).submatrix Fin.succ j.succAbove =
      A.submatrix i.succAbove j.succAbove := by
    ext r c
    simp only [Matrix.submatrix_apply, id_eq]
    have hr : π r.succ = i.succAbove r := by
      rw [show π = i.cycleRange⁻¹ from rfl, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      exact (Fin.cycleRange_succAbove i r).symm
    rw [hr]
  rw [Matrix.submatrix_apply, id_eq, h0, hsub]

/-- Filtered Laplace expansion along row `i` for a `(0, 1)`-matrix. -/
theorem permanent_eq_sum_row_filter {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ}
    (hA : IsZeroOneMatrix A) (i : Fin (n + 1)) :
    A.permanent =
      ∑ j ∈ Finset.univ.filter (fun j ↦ A i j = 1),
        (A.submatrix i.succAbove j.succAbove).permanent := by
  rw [permanent_eq_sum_row A i, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hA i j with h | h <;> simp [h]

/-- Deleting row `i` and column `j` decreases the row support of row `i.succAbove r` by `1`
iff `A (i.succAbove r) j ≠ 0`. -/
theorem rowSupportCard_submatrix_succAbove {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) (i j : Fin (n + 1)) (r : Fin n) :
    (A.submatrix i.succAbove j.succAbove).rowSupportCard r =
      A.rowSupportCard (i.succAbove r) - if A (i.succAbove r) j = 0 then 0 else 1 := by
  rw [Matrix.rowSupportCard_eq_card_filter, Matrix.rowSupportCard_eq_card_filter]
  have hmap : (Finset.univ.filter fun c : Fin n ↦ A (i.succAbove r) (j.succAbove c) ≠ 0).card =
      ((Finset.univ.filter fun c : Fin (n + 1) ↦ A (i.succAbove r) c ≠ 0).erase j).card := by
    refine Finset.card_bij (fun c _ ↦ j.succAbove c) ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      simp [mem_erase, Fin.succAbove_ne, hc]
    · intro c₁ _ c₂ _ h
      exact Fin.succAbove_right_injective h
    · intro c hc
      simp only [mem_erase, mem_filter, mem_univ, true_and] at hc
      rcases Fin.eq_self_or_eq_succAbove j c with rfl | ⟨c', rfl⟩
      · exact absurd rfl hc.1
      · exact ⟨c', by simp [hc.2], rfl⟩
  change (Finset.univ.filter fun c : Fin n ↦ A (i.succAbove r) (j.succAbove c) ≠ 0).card = _
  rw [hmap]
  by_cases h0 : A (i.succAbove r) j = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, Nat.sub_zero, Finset.erase_eq_of_notMem]
    simp [h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, Finset.card_erase_of_mem]
    simp [h0]

/-- Deleting row `i` and column `j` decreases the column support of column `j.succAbove c` by `1`
iff `A i (j.succAbove c) ≠ 0`. -/
theorem colSupportCard_submatrix_succAbove {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) (i j : Fin (n + 1)) (c : Fin n) :
    (A.submatrix i.succAbove j.succAbove).colSupportCard c =
      A.colSupportCard (j.succAbove c) - if A i (j.succAbove c) = 0 then 0 else 1 := by
  have h := rowSupportCard_submatrix_succAbove Aᵀ j i c
  rw [← Matrix.transpose_submatrix, Matrix.rowSupportCard_transpose,
    Matrix.rowSupportCard_transpose] at h
  exact h

end Papers.arxiv_2502_12787
