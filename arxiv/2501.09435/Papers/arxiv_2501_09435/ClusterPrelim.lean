module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhichao Chen, Zixu Li, "A cluster theory
   approach from mutation invariants to Diophantine equations", arXiv:2501.09435,
   https://arxiv.org/abs/2501.09435v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ClusterAlgebra.Pentagon
public import PaperLib.Algebra.ClusterAlgebra.Seed
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Preliminaries: Sign-Skew-Symmetry, Permutation Action, Reducibility, and Sign-Equivalence

Formalizes the matrix-theoretic preliminaries from Section 2.1--2.2 of Chen--Li, *A cluster theory
approach from mutation invariants to Diophantine equations* (`arXiv:2501.09435`):

1. **Sign-skew-symmetric matrices**: `IsSignSkewSymmetric`, derivation from
   `Matrix.IsSkewSymmetrizer`, zero/sign equivalences, diagonal preservation under mutation, and a
   rank-3 counterexample showing sign-skew-symmetry alone is not mutation-closed.
2. **Permutation matrices and reducibility**: bridges for canonical `Matrix.IsPermutationMatrix`
   and `Equiv.Perm.permMatrix`, right action `permAct`, `IsPermEquiv`, `IsReducibleMatrix`,
   `IsIrreducibleMatrix`, `Matrix.fromBlocks` characterizations, and nonempty-proper-subset
   reducibility for sign-skew-symmetric matrices.
3. **Matrix mutation equivalence and sign-equivalence**: `matrixMutate`, `matrixMutateWord`,
   `MutationEquiv`, `mutationEquivClass`, `IsFiniteMutationType`, and `IsSignEquivalent`
   (excluding the zero matrix), with `IsSignEquivalent.isFiniteMutationType`,
   `IsSignEquivalent.neg`, and `permAct` equivariance.
4. **Rank-two exchange matrices**: `rankTwoMatrix`, skew-symmetrizers, mutation negation, and
   sign-equivalence.

## Main declarations

- `Papers.«arxiv-2501.09435».IsSignSkewSymmetric`
- `Papers.«arxiv-2501.09435».permAct`, `Papers.«arxiv-2501.09435».IsPermEquiv`,
  `Papers.«arxiv-2501.09435».permMatrix_mul_mul_transpose`
- `Papers.«arxiv-2501.09435».IsReducibleMatrix`, `Papers.«arxiv-2501.09435».IsIrreducibleMatrix`,
  `Papers.«arxiv-2501.09435».blockSplitEquiv`
- `Papers.«arxiv-2501.09435».matrixMutate`, `Papers.«arxiv-2501.09435».matrixMutateWord`,
  `Papers.«arxiv-2501.09435».MutationEquiv`, `Papers.«arxiv-2501.09435».mutationEquivClass`,
  `Papers.«arxiv-2501.09435».IsFiniteMutationType`, `Papers.«arxiv-2501.09435».IsSignEquivalent`
- `Papers.«arxiv-2501.09435».rankTwoMatrix`
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2501_09435

/-! ### 1. Sign-Skew-Symmetric Matrices -/

section SignSkewSymmetric

variable {K K' : Type*}

/-- A square integer matrix `B` is *sign-skew-symmetric* if its diagonal vanishes and
`0 < B i j ↔ B j i < 0` for all `i, j`. -/
def IsSignSkewSymmetric (B : Matrix K K ℤ) : Prop :=
  (∀ i, B i i = 0) ∧ (∀ i j, 0 < B i j ↔ B j i < 0)

theorem isSignSkewSymmetric_iff {B : Matrix K K ℤ} :
    IsSignSkewSymmetric B ↔ (∀ i, B i i = 0) ∧ (∀ i j, 0 < B i j ↔ B j i < 0) := Iff.rfl

/-- Every skew-symmetrizable integer matrix is sign-skew-symmetric. -/
theorem Matrix.IsSkewSymmetrizer.isSignSkewSymmetric {B : Matrix K K ℤ} {s : K → ℤ}
    (h : B.IsSkewSymmetrizer s) : IsSignSkewSymmetric B := ⟨h.apply_self, fun _ _ ↦ h.apply_pos_iff⟩

namespace IsSignSkewSymmetric

theorem apply_neg_iff {B : Matrix K K ℤ} (h : IsSignSkewSymmetric B) {i j : K} :
    B i j < 0 ↔ 0 < B j i := (h.2 j i).symm

theorem apply_eq_zero_iff {B : Matrix K K ℤ} (h : IsSignSkewSymmetric B) {i j : K} :
    B i j = 0 ↔ B j i = 0 := by have h1 := h.2 i j; have h2 := h.2 j i; omega

protected theorem neg {B : Matrix K K ℤ} (h : IsSignSkewSymmetric B) : IsSignSkewSymmetric (-B) :=
  ⟨fun i ↦ by simp [h.1 i], fun i j ↦ by
    simp only [Matrix.neg_apply, Left.neg_pos_iff, Left.neg_neg_iff]; exact h.apply_neg_iff⟩

protected theorem submatrix {B : Matrix K K ℤ} (h : IsSignSkewSymmetric B) (e : K' → K) :
    IsSignSkewSymmetric (B.submatrix e e) := ⟨fun i ↦ h.1 (e i), fun i j ↦ h.2 (e i) (e j)⟩

/-- Mutating a sign-skew-symmetric matrix preserves its zero diagonal. -/
theorem matrixMutation_diag [DecidableEq K] {B : Matrix K K ℤ} (h : IsSignSkewSymmetric B)
    (k i : K) : TauCeti.matrixMutation (Function.Embedding.refl K) B k i i = 0 := by
  rw [TauCeti.matrixMutation_apply]
  split_ifs with hik
  · simp [h.1 i]
  · rw [h.1 i, zero_add]
    rcases lt_trichotomy (B i k) 0 with hlt | heq | hgt
    · have hki : 0 < B k i := h.apply_neg_iff.mp hlt
      simp [posPart_eq_zero.mpr hlt.le, negPart_eq_zero.mpr hki.le]
    · have hki : B k i = 0 := h.apply_eq_zero_iff.mp heq
      simp [heq, hki]
    · have hki : B k i < 0 := (h.2 i k).mp hgt
      simp [negPart_eq_zero.mpr hgt.le, posPart_eq_zero.mpr hki.le]

/-- On `Fin 2`, sign-skew-symmetry is preserved by matrix mutation. -/
theorem matrixMutation_finTwo {B : Matrix (Fin 2) (Fin 2) ℤ} (h : IsSignSkewSymmetric B)
    (k : Fin 2) :
    IsSignSkewSymmetric (TauCeti.matrixMutation (Function.Embedding.refl (Fin 2)) B k) := by
  refine ⟨h.matrixMutation_diag k, fun i j ↦ ?_⟩
  have hij : i = k ∨ j = k ∨ i = j := by fin_cases k <;> fin_cases i <;> fin_cases j <;> simp
  rcases hij with rfl | rfl | rfl
  · simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, true_or, ↓reduceIte,
      or_true, Left.neg_pos_iff, Left.neg_neg_iff]; exact h.apply_neg_iff
  · simp only [TauCeti.matrixMutation_apply, Function.Embedding.refl_apply, or_true, ↓reduceIte,
      true_or, Left.neg_pos_iff, Left.neg_neg_iff]; exact h.apply_neg_iff
  · simp [h.matrixMutation_diag k i]

/-- If a mutation of a sign-skew-symmetric matrix equals `B` or `-B`, the mutated matrix is
again sign-skew-symmetric. -/
theorem matrixMutation_of_eq_or_eq_neg [DecidableEq K] {B : Matrix K K ℤ}
    (h : IsSignSkewSymmetric B) {k : K}
    (hmut : TauCeti.matrixMutation (Function.Embedding.refl K) B k = B ∨
      TauCeti.matrixMutation (Function.Embedding.refl K) B k = -B) :
    IsSignSkewSymmetric (TauCeti.matrixMutation (Function.Embedding.refl K) B k) := by
  rcases hmut with heq | heq <;> rw [heq] <;> [exact h; exact h.neg]

end IsSignSkewSymmetric

/-- On `Fin 3`, sign-skew-symmetry alone is not closed under single-step matrix mutation. -/
theorem exists_isSignSkewSymmetric_not_isSignSkewSymmetric_matrixMutation :
    ∃ (B : Matrix (Fin 3) (Fin 3) ℤ) (k : Fin 3), IsSignSkewSymmetric B ∧
      ¬ IsSignSkewSymmetric (TauCeti.matrixMutation (Function.Embedding.refl (Fin 3)) B k) := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 100
    else if i = 0 ∧ j = 2 then 2 else if i = 2 ∧ j = 0 then -1
    else if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else 0
  refine ⟨B, 2, ⟨fun i ↦ by fin_cases i <;> decide,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩, fun h ↦ ?_⟩
  have h01 : 0 < TauCeti.matrixMutation (Function.Embedding.refl (Fin 3)) B 2 0 1 := by
    rw [TauCeti.matrixMutation_apply]; decide
  have h10 := (h.2 0 1).mp h01
  rw [TauCeti.matrixMutation_apply] at h10; revert h10; decide

end SignSkewSymmetric

/-! ### 2. Permutation Matrices, Permutation Action, and Reducibility -/

section PermMatrixAndReducibility

variable {K α R : Type*}

/-- The right permutation action on square matrices: `(permAct σ B) i j = B (σ i) (σ j)`. -/
def permAct (σ : Equiv.Perm K) (B : Matrix K K α) : Matrix K K α := B.submatrix σ σ

@[simp, grind =] theorem permAct_apply (σ : Equiv.Perm K) (B : Matrix K K α) (i j : K) :
    permAct σ B i j = B (σ i) (σ j) := rfl
@[simp, grind =] theorem permAct_one (B : Matrix K K α) : permAct 1 B = B := by ext i j; simp
theorem permAct_mul (σ τ : Equiv.Perm K) (B : Matrix K K α) :
    permAct (σ * τ) B = permAct τ (permAct σ B) := by ext i j; simp
@[simp, grind =] theorem permAct_neg [Neg α] (σ : Equiv.Perm K) (B : Matrix K K α) :
    permAct σ (-B) = -permAct σ B := by ext i j; simp
@[simp, grind =] theorem permAct_zero [Zero α] (σ : Equiv.Perm K) :
    permAct σ (0 : Matrix K K α) = 0 := by ext i j; simp

theorem IsSignSkewSymmetric.permAct {B : Matrix K K ℤ} (h : IsSignSkewSymmetric B)
    (σ : Equiv.Perm K) : IsSignSkewSymmetric (permAct σ B) := h.submatrix σ

/-- Two square matrices are *permutation-equivalent* if one is obtained from the other by
simultaneous row and column permutation. -/
def IsPermEquiv (B₁ B₂ : Matrix K K α) : Prop := ∃ σ : Equiv.Perm K, permAct σ B₁ = B₂

/-- Permutation equivalence of square matrices is an equivalence relation. -/
theorem isPermEquiv_equivalence : Equivalence (IsPermEquiv (K := K) (α := α)) where
  refl B := ⟨1, permAct_one B⟩
  symm := by rintro B₁ B₂ ⟨σ, rfl⟩; exact ⟨σ⁻¹, by rw [← permAct_mul, mul_inv_cancel, permAct_one]⟩
  trans := by rintro B₁ B₂ B₃ ⟨σ, rfl⟩ ⟨τ, rfl⟩; exact ⟨σ * τ, permAct_mul σ τ B₁⟩

/-- `Matrix.IsPermutationMatrix` phrased with unique existential quantifiers (`∃!`), matching the
source definition that each row and column contains a unique `1` and `0` elsewhere. -/
theorem isPermutationMatrix_iff_existsUnique_one [DecidableEq K] [Zero R] [One R] [NeZero (1 : R)]
    (P : Matrix K K R) :
    Matrix.IsPermutationMatrix P ↔
      (∀ i, ∃! j, P i j = 1 ∧ ∀ j', j' ≠ j → P i j' = 0) ∧
      (∀ j, ∃! i, P i j = 1 ∧ ∀ i', i' ≠ i → P i' j = 0) := by
  rw [Matrix.isPermutationMatrix_iff_unique_one]
  refine ⟨fun ⟨hr, hc⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hr, hc⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · obtain ⟨j, hj1, hj0⟩ := hr i
    exact ⟨j, ⟨hj1, hj0⟩, fun j' ⟨hj'1, _⟩ ↦ by_contra fun hne ↦
      one_ne_zero (hj'1.symm.trans (hj0 j' hne))⟩
  · obtain ⟨i, hi1, hi0⟩ := hc j
    exact ⟨i, ⟨hi1, hi0⟩, fun i' ⟨hi'1, _⟩ ↦ by_contra fun hne ↦
      one_ne_zero (hi'1.symm.trans (hi0 i' hne))⟩
  · obtain ⟨j, hj, _⟩ := hr i; exact ⟨j, hj⟩
  · obtain ⟨i, hi, _⟩ := hc j; exact ⟨i, hi⟩

/-- Conjugating `B` by `σ.permMatrix R` realizes the right permutation action `permAct σ B`. -/
theorem permMatrix_mul_mul_transpose [Fintype K] [DecidableEq K] [Semiring R]
    (σ : Equiv.Perm K) (B : Matrix K K R) :
    σ.permMatrix R * B * (σ.permMatrix R)ᵀ = permAct σ B := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permAct_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  rw [Finset.sum_eq_single (σ j) (fun b _ hb ↦ by simp [Ne.symm hb])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte, mul_one]
  rw [Finset.sum_eq_single (σ i) (fun a _ ha ↦ by simp [Ne.symm ha])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

/-- A square matrix `B : Matrix (Fin n) (Fin n) R` is *reducible* if there exists
`1 ≤ k ≤ n - 1` and a permutation matrix `P` such that `(P * B * Pᵀ) i j = 0` whenever
`k ≤ i.val` and `j.val < k`. -/
def IsReducibleMatrix {n : ℕ} [Semiring R] (B : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ∃ P : Matrix (Fin n) (Fin n) R,
    Matrix.IsPermutationMatrix P ∧ ∀ i j : Fin n, k ≤ i.val → j.val < k → (P * B * Pᵀ) i j = 0

/-- A square matrix is *irreducible* if it is not reducible. -/
def IsIrreducibleMatrix {n : ℕ} [Semiring R] (B : Matrix (Fin n) (Fin n) R) : Prop :=
  ¬ IsReducibleMatrix B

theorem isIrreducibleMatrix_def {n : ℕ} [Semiring R] (B : Matrix (Fin n) (Fin n) R) :
    IsIrreducibleMatrix B ↔ ¬ IsReducibleMatrix B := Iff.rfl

/-- Every square matrix of size at most `1` is irreducible. -/
theorem isIrreducibleMatrix_of_le_one {n : ℕ} [Semiring R] (hn : n ≤ 1)
    (B : Matrix (Fin n) (Fin n) R) : IsIrreducibleMatrix B := by rintro ⟨k, _⟩; omega

/-- Reducibility of a square matrix over a semiring expressed via `permAct`. -/
theorem isReducibleMatrix_iff_exists_perm {n : ℕ} [Semiring R]
    (B : Matrix (Fin n) (Fin n) R) :
    IsReducibleMatrix B ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ∃ σ : Equiv.Perm (Fin n),
        ∀ i j : Fin n, k ≤ i.val → j.val < k → permAct σ B i j = 0 := by
  constructor
  · rintro ⟨k, hk1, hkn, P, hP, hzero⟩
    obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def P).mp hP
    exact ⟨k, hk1, hkn, σ, fun i j hi hj ↦
      by rw [← permMatrix_mul_mul_transpose (R := R)]; exact hzero i j hi hj⟩
  · rintro ⟨k, hk1, hkn, σ, hzero⟩
    exact ⟨k, hk1, hkn, σ.permMatrix R, (Matrix.isPermutationMatrix_def _).mpr ⟨σ, rfl⟩,
      fun i j hi hj ↦ by rw [permMatrix_mul_mul_transpose (R := R)]; exact hzero i j hi hj⟩

/-- Canonical equivalence splitting `Fin n` into `Fin k ⊕ Fin (n - k)` for `k ≤ n`. -/
def blockSplitEquiv {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk))

private lemma blockSplitEquiv_symm_lt {n k : ℕ} (hk : k ≤ n) (j : Fin n) (hj : j.val < k) :
    (blockSplitEquiv hk).symm j = Sum.inl ⟨j.val, hj⟩ := by
  apply (blockSplitEquiv hk).injective; rw [Equiv.apply_symm_apply]; ext; rfl

private lemma blockSplitEquiv_symm_ge {n k : ℕ} (hk : k ≤ n) (i : Fin n) (hi : k ≤ i.val) :
    (blockSplitEquiv hk).symm i = Sum.inr ⟨i.val - k, by omega⟩ := by
  apply (blockSplitEquiv hk).injective; rw [Equiv.apply_symm_apply]; ext
  change i.val = k + (i.val - k); omega

/-- Characterization of matrix reducibility in block-triangular `Matrix.fromBlocks` form. -/
theorem isReducibleMatrix_iff_fromBlocks {n : ℕ} [Semiring R]
    (B : Matrix (Fin n) (Fin n) R) :
    IsReducibleMatrix B ↔
      ∃ (k : ℕ) (hk : k ≤ n), 1 ≤ k ∧ k ≤ n - 1 ∧
        ∃ (σ : Equiv.Perm (Fin n)) (B₁ : Matrix (Fin k) (Fin k) R)
          (B₂ : Matrix (Fin k) (Fin (n - k)) R) (B₃ : Matrix (Fin (n - k)) (Fin (n - k)) R),
          (permAct σ B).submatrix (blockSplitEquiv hk) (blockSplitEquiv hk) =
            Matrix.fromBlocks B₁ B₂ 0 B₃ := by
  rw [isReducibleMatrix_iff_exists_perm]; constructor
  · rintro ⟨k, hk1, hkn, σ, hzero⟩; have hk : k ≤ n := by omega
    refine ⟨k, hk, hk1, hkn, σ,
      (permAct σ B).submatrix (blockSplitEquiv hk ∘ Sum.inl) (blockSplitEquiv hk ∘ Sum.inl),
      (permAct σ B).submatrix (blockSplitEquiv hk ∘ Sum.inl) (blockSplitEquiv hk ∘ Sum.inr),
      (permAct σ B).submatrix (blockSplitEquiv hk ∘ Sum.inr) (blockSplitEquiv hk ∘ Sum.inr), ?_⟩
    ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.fromBlocks_apply₁₁]
    · simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.fromBlocks_apply₁₂]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact hzero _ _ (by change k ≤ k + i.val; omega) (by change j.val < k; exact j.isLt)
    · simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.fromBlocks_apply₂₂]
  · rintro ⟨k, hk, hk1, hkn, σ, B₁, B₂, B₃, hblk⟩
    refine ⟨k, hk1, hkn, σ, fun i j hi hj ↦ ?_⟩
    have h1 := congrFun (congrFun hblk (Sum.inr ⟨i.val - k, by omega⟩)) (Sum.inl ⟨j.val, hj⟩)
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] at h1
    rwa [← blockSplitEquiv_symm_ge hk i hi, ← blockSplitEquiv_symm_lt hk j hj,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1

/-- A sign-skew-symmetric matrix is reducible if and only if its index set admits a nonempty proper
subset isolated from its complement. -/
theorem IsSignSkewSymmetric.isReducibleMatrix_iff_exists_finset {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsSignSkewSymmetric B) :
    IsReducibleMatrix B ↔
      ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ i ∈ S, ∀ j ∉ S, B i j = 0 := by
  rw [isReducibleMatrix_iff_exists_perm]; constructor
  · rintro ⟨k, hk1, hkn, σ, hzero⟩; have hk : k ≤ n := by omega
    let S : Finset (Fin n) := Finset.univ.image (fun j : Fin k ↦ σ ⟨j.val, by omega⟩)
    have hS_ne : S.Nonempty :=
      ⟨σ ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hk1⟩ : Fin k))⟩
    have hS_ne_univ : S ≠ Finset.univ := fun huniv ↦ by
      have hcard : S.card ≤ k := (Finset.card_image_le).trans (by simp)
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard; omega
    refine ⟨S, hS_ne, hS_ne_univ, fun u hu v hv ↦ ?_⟩
    rw [Finset.mem_image] at hu; obtain ⟨j, -, rfl⟩ := hu
    have hv' : k ≤ (σ.symm v).val := by
      by_contra hlt; apply hv; rw [Finset.mem_image]
      exact ⟨⟨(σ.symm v).val, by omega⟩, Finset.mem_univ _, by simp⟩
    have h0 := hzero (σ.symm v) ⟨j.val, by omega⟩ hv' j.isLt
    simp only [permAct_apply, Equiv.apply_symm_apply] at h0
    exact (hB.apply_eq_zero_iff).mpr h0
  · rintro ⟨S, hne, hne_univ, hzero⟩; let k := S.card
    have hk1 : 1 ≤ k := Finset.card_pos.mpr hne
    have hkn_lt : k < n := by
      rw [← Fintype.card_fin n]; exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne_univ)
    have hkn : k ≤ n - 1 := by omega
    have hk : k ≤ n := by omega
    have hcard_compl : Fintype.card ↥((S : Set (Fin n))ᶜ) = n - k := by
      have h1 : Fintype.card ↥((S : Set (Fin n))ᶜ) = Fintype.card ↥(Sᶜ : Finset (Fin n)) :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp)
      rw [h1, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    let e₁ : Fin k ≃ ↥(S : Set (Fin n)) := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let e₂ : Fin (n - k) ≃ ↥((S : Set (Fin n))ᶜ) := (Fintype.equivFinOfCardEq hcard_compl).symm
    let σ : Equiv.Perm (Fin n) := (blockSplitEquiv hk).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (S : Set (Fin n))))
    refine ⟨k, hk1, hkn, σ, fun i j hi hj ↦ ?_⟩
    have hσi : σ i ∉ S := by
      dsimp [σ]; rw [blockSplitEquiv_symm_ge hk i hi]; exact (e₂ ⟨i.val - k, by omega⟩).2
    have hσj : σ j ∈ S := by
      dsimp [σ]; rw [blockSplitEquiv_symm_lt hk j hj]; exact (e₁ ⟨j.val, hj⟩).2
    exact (hB.apply_eq_zero_iff).mp (hzero (σ j) hσj (σ i) hσi)

end PermMatrixAndReducibility

section ReducibilityFromBlocks

/-- A sign-skew-symmetric matrix is reducible if and only if it is permutation-equivalent to a
nontrivial block-diagonal direct sum `Matrix.fromBlocks B₁ 0 0 B₃`. -/
theorem IsSignSkewSymmetric.isReducibleMatrix_iff_fromBlocks {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsSignSkewSymmetric B) :
    IsReducibleMatrix B ↔
      ∃ (k : ℕ) (hk : k ≤ n), 1 ≤ k ∧ k ≤ n - 1 ∧
        ∃ (σ : Equiv.Perm (Fin n)) (B₁ : Matrix (Fin k) (Fin k) ℤ)
          (B₃ : Matrix (Fin (n - k)) (Fin (n - k)) ℤ),
          (_root_.Papers.arxiv_2501_09435.permAct σ B).submatrix
            (blockSplitEquiv hk) (blockSplitEquiv hk) = Matrix.fromBlocks B₁ 0 0 B₃ := by
  rw [Papers.arxiv_2501_09435.isReducibleMatrix_iff_fromBlocks]; constructor
  · rintro ⟨k, hk, hk1, hkn, σ, B₁, B₂, B₃, hblk⟩; refine ⟨k, hk, hk1, hkn, σ, B₁, B₃, ?_⟩
    have hB₂ : B₂ = 0 := by
      ext i j
      have h21 : (_root_.Papers.arxiv_2501_09435.permAct σ B)
          (blockSplitEquiv hk (Sum.inr j)) (blockSplitEquiv hk (Sum.inl i)) = 0 := by
        simpa using congrFun (congrFun hblk (Sum.inr j)) (Sum.inl i)
      have h12 : (_root_.Papers.arxiv_2501_09435.permAct σ B)
          (blockSplitEquiv hk (Sum.inl i)) (blockSplitEquiv hk (Sum.inr j)) = B₂ i j := by
        simpa using congrFun (congrFun hblk (Sum.inl i)) (Sum.inr j)
      simp only [Matrix.zero_apply]
      rw [← h12, (hB.permAct σ).apply_eq_zero_iff]; exact h21
    rwa [hB₂] at hblk
  · rintro ⟨k, hk, hk1, hkn, σ, B₁, B₃, hblk⟩; exact ⟨k, hk, hk1, hkn, σ, B₁, 0, B₃, hblk⟩

end ReducibilityFromBlocks

/-! ### 3. Matrix Mutation Equivalence and Sign-Equivalence -/

section MutationEquivAndSignEquiv

variable {K : Type*} [DecidableEq K]

/-- Single-step square integer matrix mutation at index `k`, specializing `TauCeti.matrixMutation`
to the identity row embedding. -/
def matrixMutate (B : Matrix K K ℤ) (k : K) : Matrix K K ℤ :=
  TauCeti.matrixMutation (Function.Embedding.refl K) B k

theorem matrixMutate_def (B : Matrix K K ℤ) (k : K) :
    matrixMutate B k = TauCeti.matrixMutation (Function.Embedding.refl K) B k := rfl

@[simp, grind =] theorem matrixMutate_matrixMutate (B : Matrix K K ℤ) (k : K) :
    matrixMutate (matrixMutate B k) k = B :=
  TauCeti.matrixMutation_matrixMutation (Function.Embedding.refl K) B k

@[simp, grind =] theorem matrixMutate_neg (B : Matrix K K ℤ) (k : K) :
    matrixMutate (-B) k = -matrixMutate B k :=
  TauCeti.matrixMutation_neg (Function.Embedding.refl K) B k

/-- Iterated matrix mutation along a word `w : List K`, folded left-to-right. -/
def matrixMutateWord (B : Matrix K K ℤ) (w : List K) : Matrix K K ℤ := w.foldl matrixMutate B

theorem matrixMutateWord_def (B : Matrix K K ℤ) (w : List K) :
    matrixMutateWord B w = w.foldl matrixMutate B := rfl

@[simp, grind =] theorem matrixMutateWord_nil (B : Matrix K K ℤ) : matrixMutateWord B [] = B := rfl
@[simp, grind =] theorem matrixMutateWord_cons (B : Matrix K K ℤ) (k : K) (w : List K) :
    matrixMutateWord B (k :: w) = matrixMutateWord (matrixMutate B k) w := rfl
@[simp, grind =] theorem matrixMutateWord_singleton (B : Matrix K K ℤ) (k : K) :
    matrixMutateWord B [k] = matrixMutate B k := rfl
@[simp, grind =] theorem matrixMutateWord_append (B : Matrix K K ℤ) (w₁ w₂ : List K) :
    matrixMutateWord B (w₁ ++ w₂) = matrixMutateWord (matrixMutateWord B w₁) w₂ :=
  List.foldl_append
theorem matrixMutateWord_concat (B : Matrix K K ℤ) (w : List K) (k : K) :
    matrixMutateWord B (w ++ [k]) = matrixMutate (matrixMutateWord B w) k := by
  rw [matrixMutateWord_append, matrixMutateWord_singleton]
@[simp, grind =] theorem matrixMutateWord_neg (B : Matrix K K ℤ) (w : List K) :
    matrixMutateWord (-B) w = -matrixMutateWord B w := by
  induction w generalizing B with | nil => simp | cons k w ih => simp [ih]
@[simp, grind =] theorem matrixMutateWord_reverse_cancel (B : Matrix K K ℤ) (w : List K) :
    matrixMutateWord (matrixMutateWord B w) w.reverse = B := by
  induction w generalizing B with
  | nil => simp
  | cons k w ih =>
    rw [List.reverse_cons, matrixMutateWord_cons, matrixMutateWord_concat, ih,
      matrixMutate_matrixMutate]

/-- Skew-symmetrizers are preserved by iterated matrix mutation. -/
theorem isSkewSymmetrizer_matrixMutateWord {B : Matrix K K ℤ} {s : K → ℤ}
    (h : B.IsSkewSymmetrizer s) (w : List K) : (matrixMutateWord B w).IsSkewSymmetrizer s := by
  induction w generalizing B with | nil => exact h | cons k w ih => exact ih (h.matrixMutation k)

/-- Every matrix obtained by mutating a skew-symmetrizable matrix has zero diagonal. -/
theorem matrixMutateWord_diag_of_isSkewSymmetrizer {B : Matrix K K ℤ} {s : K → ℤ}
    (h : B.IsSkewSymmetrizer s) (w : List K) (i : K) : matrixMutateWord B w i i = 0 :=
  (isSkewSymmetrizer_matrixMutateWord h w).apply_self i

/-- Compatibility between the right permutation action and single-step matrix mutation. -/
theorem permAct_matrixMutate (σ : Equiv.Perm K) (B : Matrix K K ℤ) (k : K) :
    permAct σ (matrixMutate B (σ k)) = matrixMutate (permAct σ B) k := by
  ext i j
  simp only [permAct_apply, matrixMutate_def, TauCeti.matrixMutation_apply,
    Function.Embedding.refl_apply, σ.injective.eq_iff]

/-- Compatibility between the right permutation action and iterated matrix mutation. -/
theorem permAct_matrixMutateWord (σ : Equiv.Perm K) (B : Matrix K K ℤ) (w : List K) :
    permAct σ (matrixMutateWord B (w.map σ)) = matrixMutateWord (permAct σ B) w := by
  induction w generalizing B with | nil => simp | cons k w ih => simp [permAct_matrixMutate, ih]

/-- Two square integer matrices are *mutation-equivalent* if one can be reached from the other by
a finite sequence of mutations. -/
def MutationEquiv (B₁ B₂ : Matrix K K ℤ) : Prop := ∃ w : List K, matrixMutateWord B₁ w = B₂

/-- Mutation equivalence is an equivalence relation. -/
theorem mutationEquiv_equivalence : Equivalence (MutationEquiv (K := K)) where
  refl B := ⟨[], rfl⟩
  symm := by rintro B₁ B₂ ⟨w, rfl⟩; exact ⟨w.reverse, matrixMutateWord_reverse_cancel B₁ w⟩
  trans := by
    rintro B₁ B₂ B₃ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩; exact ⟨w₁ ++ w₂, matrixMutateWord_append B₁ w₁ w₂⟩

/-- The mutation equivalence class `[B]` of a square integer matrix `B`. -/
def mutationEquivClass (B : Matrix K K ℤ) : Set (Matrix K K ℤ) := { B' | MutationEquiv B B' }

@[simp, grind =] theorem mem_mutationEquivClass_iff {B B' : Matrix K K ℤ} :
    B' ∈ mutationEquivClass B ↔ MutationEquiv B B' := Iff.rfl

/-- An exchange matrix `B` has *finite mutation type* if its mutation equivalence class is
finite. -/
def IsFiniteMutationType (B : Matrix K K ℤ) : Prop := (mutationEquivClass B).Finite

/-- An exchange matrix `B` is *sign-equivalent* if `B ≠ 0` and `[B] = {B, -B}`. -/
def IsSignEquivalent (B : Matrix K K ℤ) : Prop := B ≠ 0 ∧ mutationEquivClass B = {B, -B}

/-- Every sign-equivalent matrix has finite mutation type. -/
theorem IsSignEquivalent.isFiniteMutationType {B : Matrix K K ℤ} (h : IsSignEquivalent B) :
    IsFiniteMutationType B := by
  rw [IsFiniteMutationType, h.2]; exact (Set.finite_singleton (-B)).insert B

/-- Negation preserves sign-equivalence. -/
theorem IsSignEquivalent.neg {B : Matrix K K ℤ} (h : IsSignEquivalent B) :
    IsSignEquivalent (-B) := by
  refine ⟨neg_ne_zero.mpr h.1, ?_⟩
  ext B'; simp only [mem_mutationEquivClass_iff, MutationEquiv, Set.mem_insert_iff,
    Set.mem_singleton_iff, neg_neg]
  constructor
  · rintro ⟨w, rfl⟩
    have hmem : matrixMutateWord B w ∈ mutationEquivClass B := ⟨w, rfl⟩
    rw [h.2, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with heq | heq <;> [left; right] <;> simp [heq]
  · rintro (hB' | hB')
    · rw [hB']; exact ⟨[], rfl⟩
    · rw [hB']; have hmem : -B ∈ mutationEquivClass B := by rw [h.2]; simp
      obtain ⟨w, hw⟩ := hmem; exact ⟨w, by rw [matrixMutateWord_neg, hw, neg_neg]⟩

/-- Every matrix in the mutation class of a zero-diagonal sign-equivalent matrix has zero
diagonal. -/
theorem IsSignEquivalent.allDiagZero {B : Matrix K K ℤ} (h : IsSignEquivalent B)
    (hdiag : ∀ i, B i i = 0) (w : List K) (i : K) : matrixMutateWord B w i i = 0 := by
  have hmem : matrixMutateWord B w ∈ mutationEquivClass B := ⟨w, rfl⟩
  rw [h.2, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with heq | heq <;> rw [heq] <;> simp [hdiag i]

/-- Criterion for sign-equivalence from single-step mutations: if `B ≠ 0`, every single-step
mutation yields `B` or `-B`, and some mutation yields `-B`, then `B` is sign-equivalent. -/
theorem isSignEquivalent_of_forall_mutate {B : Matrix K K ℤ} (h0 : B ≠ 0)
    (hstep : ∀ k : K, matrixMutate B k = B ∨ matrixMutate B k = -B)
    (hneg : ∃ k : K, matrixMutate B k = -B) : IsSignEquivalent B := by
  refine ⟨h0, ?_⟩; ext B'
  simp only [mem_mutationEquivClass_iff, MutationEquiv, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩
    induction w using List.reverseRecOn with
    | nil => exact Or.inl rfl
    | append_singleton u k ih =>
      rw [matrixMutateWord_concat]
      rcases ih with h1 | h1 <;> rw [h1]
      · exact hstep k
      · rw [matrixMutate_neg]; rcases hstep k with hk | hk <;> rw [hk] <;>
          [exact Or.inr rfl; exact Or.inl (neg_neg B)]
  · rintro (rfl | rfl)
    · exact ⟨[], rfl⟩
    · obtain ⟨k, hk⟩ := hneg; exact ⟨[k], by simpa using hk⟩

/-- The right permutation action preserves sign-equivalence. -/
theorem IsSignEquivalent.permAct {B : Matrix K K ℤ} (h : IsSignEquivalent B)
    (σ : Equiv.Perm K) : IsSignEquivalent (permAct σ B) := by
  refine ⟨fun h0 ↦ h.1 ?_, ?_⟩
  · have := congrArg (Papers.arxiv_2501_09435.permAct σ⁻¹) h0
    simpa [← permAct_mul] using this
  ext B'; simp only [mem_mutationEquivClass_iff, MutationEquiv, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl⟩; rw [← permAct_matrixMutateWord]
    have hmem : matrixMutateWord B (w.map σ) ∈ mutationEquivClass B := ⟨w.map σ, rfl⟩
    rw [h.2, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h1 <;> rw [h1] <;> [exact Or.inl rfl; exact Or.inr (permAct_neg σ B)]
  · rintro (rfl | rfl)
    · exact ⟨[], rfl⟩
    · have hmem : -B ∈ mutationEquivClass B := by rw [h.2]; simp
      obtain ⟨w, hw⟩ := hmem; refine ⟨w.map (σ.symm : K → K), ?_⟩
      rw [← permAct_matrixMutateWord]
      have hmap : (w.map (σ.symm : K → K)).map σ = w := by simp
      rw [hmap, hw, permAct_neg]

end MutationEquivAndSignEquiv

/-! ### 4. Rank-Two Exchange Matrices -/

section RankTwoMatrices

/-- The `2 × 2` exchange matrix `[[0, m], [-n, 0]]` defining the rank-2 cluster algebra
`A(m, -n)`. -/
def rankTwoMatrix (m n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then m else if i = 1 ∧ j = 0 then -n else 0

theorem rankTwoMatrix_def (m n : ℤ) : rankTwoMatrix m n =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then m else if i = 1 ∧ j = 0 then -n else 0 := rfl

@[simp, grind =] theorem rankTwoMatrix_apply (m n : ℤ) (i j : Fin 2) : rankTwoMatrix m n i j =
    if i = 0 ∧ j = 1 then m else if i = 1 ∧ j = 0 then -n else 0 := rfl

@[grind =] theorem rankTwoMatrix_diag (m n : ℤ) (i : Fin 2) :
    rankTwoMatrix m n i i = 0 := by fin_cases i <;> simp

/-- `rankTwoMatrix 1 1` coincides with the canonical `A₂` exchange matrix
`TauCeti.a2ExchangeMatrix`. -/
theorem rankTwoMatrix_one_one_eq_a2 : rankTwoMatrix 1 1 = TauCeti.a2ExchangeMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Left skew-symmetrizer `(n, m)` for `rankTwoMatrix m n` when `m, n > 0`. -/
theorem isSkewSymmetrizer_rankTwoMatrix {m n : ℤ} (hm : 0 < m) (hn : 0 < n) :
    (rankTwoMatrix m n).IsSkewSymmetrizer (fun i ↦ if i = 0 then n else m) where
  pos i := by fin_cases i <;> simpa
  mul_apply i j := by fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The zero `2 × 2` matrix is skew-symmetrizable with constant symmetrizer `1`. -/
theorem isSkewSymmetrizer_rankTwoMatrix_zero :
    (rankTwoMatrix 0 0).IsSkewSymmetrizer (fun _ ↦ 1) where
  pos _ := zero_lt_one; mul_apply i j := by fin_cases i <;> fin_cases j <;> decide

/-- Single-step mutation negates `rankTwoMatrix m n` whenever `m, n ≥ 0`. -/
@[simp, grind =] theorem matrixMutate_rankTwoMatrix {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (k : Fin 2) : matrixMutate (rankTwoMatrix m n) k = -rankTwoMatrix m n := by
  ext i j; rw [matrixMutate_def, TauCeti.matrixMutation_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [negPart_eq_zero.mpr hm, negPart_eq_zero.mpr hn]

/-- Every matrix obtained by mutating `rankTwoMatrix m n` (`m, n ≥ 0`) has zero diagonal. -/
theorem rankTwoMatrix_allDiagZero {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (w : List (Fin 2)) (i : Fin 2) : matrixMutateWord (rankTwoMatrix m n) w i i = 0 := by
  have hB : ∀ u, matrixMutateWord (rankTwoMatrix m n) u = rankTwoMatrix m n ∨
      matrixMutateWord (rankTwoMatrix m n) u = -rankTwoMatrix m n := by
    intro u; induction u using List.reverseRecOn with
    | nil => exact Or.inl rfl
    | append_singleton u' k ih =>
      rw [matrixMutateWord_concat]; rcases ih with h1 | h1 <;> rw [h1]
      · exact Or.inr (matrixMutate_rankTwoMatrix hm hn k)
      · rw [matrixMutate_neg, matrixMutate_rankTwoMatrix hm hn k, neg_neg]; exact Or.inl rfl
  rcases hB w with h1 | h1 <;> rw [h1]
  · exact rankTwoMatrix_diag m n i
  · rw [Matrix.neg_apply, neg_eq_zero]; exact rankTwoMatrix_diag m n i

/-- `rankTwoMatrix m n` is sign-equivalent whenever `m, n ≥ 0` and `(m, n) ≠ (0, 0)`. -/
theorem isSignEquivalent_rankTwoMatrix {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hmn : (m, n) ≠ (0, 0)) : IsSignEquivalent (rankTwoMatrix m n) := by
  refine isSignEquivalent_of_forall_mutate (fun h0 ↦ hmn ?_)
    (fun k ↦ Or.inr (matrixMutate_rankTwoMatrix hm hn k)) ⟨0, matrixMutate_rankTwoMatrix hm hn 0⟩
  have h01 : rankTwoMatrix m n 0 1 = 0 := by rw [h0]; rfl
  have h10 : rankTwoMatrix m n 1 0 = 0 := by rw [h0]; rfl
  simp at h01 h10; ext <;> omega

end RankTwoMatrices

end Papers.arxiv_2501_09435
