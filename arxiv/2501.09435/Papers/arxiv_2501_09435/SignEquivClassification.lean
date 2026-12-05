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

public import Papers.arxiv_2501_09435.RankTwoTables

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Sign-Equivalent Exchange Matrices

Formalizes Section 3, Theorem 1.1, Table 1, and the Section 2.1 rank-3 sign-equivalent examples
from Chen--Li, *A cluster theory approach from mutation invariants to Diophantine equations*
(`arXiv:2501.09435`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Permutation-mutation compatibility**: right action compatibility `permAct_matrixMutate_symm`,
   invariance of sign-equivalence (`isSignEquivalent_permAct_iff`), and the left permutation action
   `leftPermAct` with `leftPermAct_matrixMutate`.
2. **Irreducible sign-equivalent criterion and rank bounds**:
   `IsIrreducibleMatrix.matrixMutate_eq_neg_of_isSignEquivalent`, `not_isSignEquivalent_finOne`,
   and `not_isSignEquivalent_of_isIrreducible_of_four_le`.
3. **Canonical families `X_ise` and full classification**: `lampeDualExchangeMatrix`,
   skew-symmetrizability, irreducibility, and sign-equivalence of all four canonical families,
   `IsInXIse`, `isInXIse_of_isSignSkewSymmetric_of_isIrreducible_of_isSignEquivalent`,
   `isInXIse_iff`, and `IsInXIse.exists_isSkewSymmetrizer`.
4. **Reducible direct-sum decomposition**: `signEquivalent_permEquiv_fromBlocks`.

## Main declarations

- `Papers.«arxiv-2501.09435».permAct_matrixMutate_symm`,
  `Papers.«arxiv-2501.09435».isSignEquivalent_permAct_iff`
- `Papers.«arxiv-2501.09435».leftPermAct`, `Papers.«arxiv-2501.09435».leftPermAct_matrixMutate`
- `Papers.«arxiv-2501.09435».IsIrreducibleMatrix.matrixMutate_eq_neg_of_isSignEquivalent`,
  `Papers.«arxiv-2501.09435».not_isSignEquivalent_of_isIrreducible_of_four_le`
- `Papers.«arxiv-2501.09435».lampeDualExchangeMatrix`, `Papers.«arxiv-2501.09435».IsInXIse`,
  `Papers.«arxiv-2501.09435».isInXIse_iff`,
  `Papers.«arxiv-2501.09435».IsInXIse.exists_isSkewSymmetrizer`
- `Papers.«arxiv-2501.09435».signEquivalent_permEquiv_fromBlocks`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09435

open _root_.Matrix

private lemma toSignSkew {K : Type*} {B : Matrix K K ℤ} {s : K → ℤ}
    (h : B.IsSkewSymmetrizer s) : IsSignSkewSymmetric B :=
  ⟨h.apply_self, fun _ _ ↦ h.apply_pos_iff⟩

/-! ### 1. Permutation-Mutation Compatibility -/

section PermCompat

variable {K α : Type*}

/-- Right permutation action compatibility in the inverse direction:
`μ_{σ⁻¹(k)}(σ(B)) = σ(μ_k(B))`. -/
theorem permAct_matrixMutate_symm [DecidableEq K] (σ : Equiv.Perm K) (B : Matrix K K ℤ)
    (k : K) : matrixMutate (permAct σ B) (σ.symm k) = permAct σ (matrixMutate B k) := by
  rw [← permAct_matrixMutate σ B (σ.symm k), Equiv.apply_symm_apply]

/-- Right permutation action preserves and reflects sign-equivalence. -/
theorem isSignEquivalent_permAct_iff [DecidableEq K] (σ : Equiv.Perm K) (B : Matrix K K ℤ) :
    IsSignEquivalent (permAct σ B) ↔ IsSignEquivalent B := by
  constructor
  · intro h
    have h' := h.permAct σ⁻¹
    rwa [← permAct_mul, mul_inv_cancel, permAct_one] at h'
  · exact fun h ↦ h.permAct σ

/-- The left permutation action on square matrices: `(leftPermAct σ B) i j = B (σ⁻¹ i) (σ⁻¹ j)`. -/
def leftPermAct (σ : Equiv.Perm K) (B : Matrix K K α) : Matrix K K α :=
  B.submatrix σ.symm σ.symm

theorem leftPermAct_def (σ : Equiv.Perm K) (B : Matrix K K α) :
    leftPermAct σ B = B.submatrix σ.symm σ.symm := by rfl

@[simp, grind =]
theorem leftPermAct_apply (σ : Equiv.Perm K) (B : Matrix K K α) (i j : K) :
    leftPermAct σ B i j = B (σ.symm i) (σ.symm j) := by rfl

/-- The left permutation action by `σ` coincides with the right action by `σ.symm`. -/
theorem leftPermAct_eq_permAct_symm (σ : Equiv.Perm K) (B : Matrix K K α) :
    leftPermAct σ B = permAct σ.symm B := by rfl

/-- Left permutation action compatibility with matrix mutation:
`μ_{σ(k)}(σ(B)) = σ(μ_k(B))`. -/
theorem leftPermAct_matrixMutate [DecidableEq K] (σ : Equiv.Perm K) (B : Matrix K K ℤ) (k : K) :
    matrixMutate (leftPermAct σ B) (σ k) = leftPermAct σ (matrixMutate B k) := by
  rw [leftPermAct_eq_permAct_symm, ← permAct_matrixMutate σ.symm B (σ k),
    Equiv.symm_apply_apply, leftPermAct_eq_permAct_symm]

/-- Left permutation action preserves and reflects sign-equivalence. -/
theorem isSignEquivalent_leftPermAct_iff [DecidableEq K] (σ : Equiv.Perm K)
    (B : Matrix K K ℤ) : IsSignEquivalent (leftPermAct σ B) ↔ IsSignEquivalent B := by
  rw [leftPermAct_eq_permAct_symm, isSignEquivalent_permAct_iff]

/-- Right permutation action preserves and reflects matrix reducibility. -/
theorem isReducibleMatrix_permAct_iff {n : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin n)) (B : Matrix (Fin n) (Fin n) R) :
    IsReducibleMatrix (permAct σ B) ↔ IsReducibleMatrix B := by
  simp only [isReducibleMatrix_iff_exists_perm]
  constructor
  · rintro ⟨k, hk1, hkn, τ, hzero⟩
    refine ⟨k, hk1, hkn, σ * τ, fun i j hi hj ↦ ?_⟩
    rw [permAct_mul]
    exact hzero i j hi hj
  · rintro ⟨k, hk1, hkn, τ, hzero⟩
    refine ⟨k, hk1, hkn, σ⁻¹ * τ, fun i j hi hj ↦ ?_⟩
    rw [← permAct_mul, mul_inv_cancel_left]
    exact hzero i j hi hj

/-- Right permutation action preserves and reflects matrix irreducibility. -/
theorem isIrreducibleMatrix_permAct_iff {n : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin n)) (B : Matrix (Fin n) (Fin n) R) :
    IsIrreducibleMatrix (permAct σ B) ↔ IsIrreducibleMatrix B :=
  not_congr (isReducibleMatrix_permAct_iff σ B)

end PermCompat

/-! ### 2. Irreducible Sign-Equivalent Step Criterion and Rank Bounds -/

section RankBounds

/-- Every single-step mutation of an irreducible sign-skew-symmetric sign-equivalent matrix
equals its negation. -/
theorem IsIrreducibleMatrix.matrixMutate_eq_neg_of_isSignEquivalent {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hirr : IsIrreducibleMatrix B)
    (hB : IsSignSkewSymmetric B) (hsign : IsSignEquivalent B) (i : Fin n) :
    matrixMutate B i = -B := by
  have hmem : matrixMutate B i ∈ mutationEquivClass B := ⟨[i], rfl⟩
  rw [hsign.2, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hmut | hmut
  · exfalso
    have hrow : ∀ l : Fin n, B i l = 0 := fun l ↦ by
      have hl := congrFun (congrFun hmut i) l
      rw [matrixMutate_def, TauCeti.matrixMutation_refl_apply_row] at hl
      omega
    rcases le_or_gt n 1 with hn1 | hn2
    · apply hsign.1
      ext u v
      have hu : u = i := Fin.ext (by omega)
      subst hu
      exact hrow v
    · apply hirr
      rw [hB.isReducibleMatrix_iff_exists_finset]
      refine ⟨{i}, Finset.singleton_nonempty i, fun huniv ↦ ?_, fun u hu v hv ↦ ?_⟩
      · have hcard := congrArg Finset.card huniv
        rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      · rw [Finset.mem_singleton] at hu
        subst hu
        exact hrow v
  · exact hmut

/-- The unique `0 × 0` matrix is not sign-equivalent. -/
theorem not_isSignEquivalent_finZero (B : Matrix (Fin 0) (Fin 0) ℤ) :
    ¬ IsSignEquivalent B := fun h ↦ h.1 (by ext i; exact i.elim0)

/-- No `1 × 1` matrix with zero diagonal is sign-equivalent. -/
theorem not_isSignEquivalent_finOne {B : Matrix (Fin 1) (Fin 1) ℤ} (h0 : B 0 0 = 0) :
    ¬ IsSignEquivalent B := fun h ↦ h.1 (by ext i j; fin_cases i; fin_cases j; exact h0)

/-- There is no irreducible sign-skew-symmetric sign-equivalent matrix of rank `n ≥ 4`. -/
theorem not_isSignEquivalent_of_isIrreducible_of_four_le {n : ℕ} (hn : 4 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsSignSkewSymmetric B)
    (hirr : IsIrreducibleMatrix B) : ¬ IsSignEquivalent B := by
  intro hsign
  have hmut := hirr.matrixMutate_eq_neg_of_isSignEquivalent hB hsign
  by_cases hzero : ∃ i j : Fin n, i ≠ j ∧ B i j = 0
  · obtain ⟨i, j, hij, hBij⟩ := hzero
    have hcol : ∀ l : Fin n, B l j = 0 := fun l ↦ by
      by_cases hli : l = i
      · subst hli; exact hBij
      · have hm := congrFun (congrFun (hmut i) l) j
        rw [matrixMutate_def, TauCeti.matrixMutation_refl_apply_of_ne hli hij.symm,
          Matrix.neg_apply, hBij, posPart_zero, negPart_zero, mul_zero, mul_zero,
          add_zero, sub_zero] at hm
        omega
    apply hirr
    rw [hB.isReducibleMatrix_iff_exists_finset]
    refine ⟨{j}, Finset.singleton_nonempty j, fun huniv ↦ ?_, fun u hu v _ ↦ ?_⟩
    · have hcard := congrArg Finset.card huniv
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    · rw [Finset.mem_singleton] at hu
      subst hu
      exact (hB.apply_eq_zero_iff).mp (hcol v)
  · push Not at hzero
    let k0 : Fin n := ⟨0, by omega⟩
    let x1 : Fin n := ⟨1, by omega⟩
    let x2 : Fin n := ⟨2, by omega⟩
    let x3 : Fin n := ⟨3, by omega⟩
    have hx01 : k0 ≠ x1 := by simp [Fin.ext_iff, k0, x1]
    have hx02 : k0 ≠ x2 := by simp [Fin.ext_iff, k0, x2]
    have hx03 : k0 ≠ x3 := by simp [Fin.ext_iff, k0, x3]
    have hx12 : x1 ≠ x2 := by simp [Fin.ext_iff, x1, x2]
    have hx13 : x1 ≠ x3 := by simp [Fin.ext_iff, x1, x3]
    have hx23 : x2 ≠ x3 := by simp [Fin.ext_iff, x2, x3]
    have hcancel : ∀ {i₁ i₂ : Fin n}, i₁ ≠ i₂ → k0 ≠ i₁ → k0 ≠ i₂ →
        ((0 < B k0 i₁ ∧ 0 < B k0 i₂) ∨ (B k0 i₁ < 0 ∧ B k0 i₂ < 0)) → False := by
      intro i₁ i₂ hij hk1 hk2 hsame
      have hm := congrFun (congrFun (hmut k0) i₁) i₂
      rw [matrixMutate_def, TauCeti.matrixMutation_refl_apply_of_ne hk1.symm hk2.symm,
        Matrix.neg_apply] at hm
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : B i₁ k0 < 0 := (hB.2 k0 i₁).mp h1
        rw [posPart_eq_zero.mpr h1'.le, negPart_eq_zero.mpr h2.le, zero_mul, mul_zero,
          add_zero, sub_zero] at hm
        exact hzero i₁ i₂ hij (by omega)
      · have h1' : 0 < B i₁ k0 := hB.apply_neg_iff.mp h1
        rw [negPart_eq_zero.mpr h1'.le, posPart_eq_zero.mpr h2.le, mul_zero, zero_mul,
          add_zero, sub_zero] at hm
        exact hzero i₁ i₂ hij (by omega)
    rcases lt_trichotomy (B k0 x1) 0 with h1 | h1 | h1
    · rcases lt_trichotomy (B k0 x2) 0 with h2 | h2 | h2
      · exact hcancel hx12 hx01 hx02 (Or.inr ⟨h1, h2⟩)
      · exact hzero k0 x2 hx02 h2
      · rcases lt_trichotomy (B k0 x3) 0 with h3 | h3 | h3
        · exact hcancel hx13 hx01 hx03 (Or.inr ⟨h1, h3⟩)
        · exact hzero k0 x3 hx03 h3
        · exact hcancel hx23 hx02 hx03 (Or.inl ⟨h2, h3⟩)
    · exact hzero k0 x1 hx01 h1
    · rcases lt_trichotomy (B k0 x2) 0 with h2 | h2 | h2
      · rcases lt_trichotomy (B k0 x3) 0 with h3 | h3 | h3
        · exact hcancel hx23 hx02 hx03 (Or.inr ⟨h2, h3⟩)
        · exact hzero k0 x3 hx03 h3
        · exact hcancel hx13 hx01 hx03 (Or.inl ⟨h1, h3⟩)
      · exact hzero k0 x2 hx02 h2
      · exact hcancel hx12 hx01 hx02 (Or.inl ⟨h1, h2⟩)

end RankBounds

/-! ### 3. Canonical Rank-Three Types, `X_ise`, and Full Classification -/

section CanonicalFamilies

/-- The dual rank-3 sign-equivalent exchange matrix `[[0, -4, 4], [1, 0, -2], [-1, 2, 0]]`,
equal to the transpose of `lampeExchangeMatrix`. -/
def lampeDualExchangeMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -4 else if i = 0 ∧ j = 2 then 4
    else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then -2
    else if i = 2 ∧ j = 0 then -1 else if i = 2 ∧ j = 1 then 2 else 0

theorem lampeDualExchangeMatrix_def :
    lampeDualExchangeMatrix = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then -4 else if i = 0 ∧ j = 2 then 4
      else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then -2
      else if i = 2 ∧ j = 0 then -1 else if i = 2 ∧ j = 1 then 2 else 0 := by rfl

@[simp, grind =]
theorem lampeDualExchangeMatrix_apply (i j : Fin 3) :
    lampeDualExchangeMatrix i j =
      if i = 0 ∧ j = 1 then -4 else if i = 0 ∧ j = 2 then 4
      else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then -2
      else if i = 2 ∧ j = 0 then -1 else if i = 2 ∧ j = 1 then 2 else 0 := by rfl

/-- `lampeDualExchangeMatrix` is the transpose of `lampeExchangeMatrix`. -/
theorem lampeDualExchangeMatrix_eq_transpose :
    lampeDualExchangeMatrix = lampeExchangeMatrixᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Left skew-symmetrizer `[4, 1, 1]` for `lampeExchangeMatrix`. -/
theorem isSkewSymmetrizer_lampeExchangeMatrix :
    lampeExchangeMatrix.IsSkewSymmetrizer ![4, 1, 1] :=
  ⟨by decide, by decide⟩

/-- Left skew-symmetrizer `[1, 4, 4]` for `lampeDualExchangeMatrix`. -/
theorem isSkewSymmetrizer_lampeDualExchangeMatrix :
    lampeDualExchangeMatrix.IsSkewSymmetrizer ![1, 4, 4] :=
  ⟨by decide, by decide⟩

private lemma isIrreducibleMatrix_of_offDiag_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsSignSkewSymmetric B) (hne : ∀ i j : Fin n, i ≠ j → B i j ≠ 0) :
    IsIrreducibleMatrix B := by
  rw [isIrreducibleMatrix_def, hB.isReducibleMatrix_iff_exists_finset]
  rintro ⟨S, ⟨i, hi⟩, hne_univ, hzero⟩
  have hcomp : ∃ j : Fin n, j ∉ S := by
    by_contra h; push Not at h
    exact hne_univ (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨j, hj⟩ := hcomp
  exact hne i j (fun h ↦ hj (h ▸ hi)) (hzero i hi j hj)

/-- Every `rankTwoMatrix b c` with `0 < b` and `0 < c` is irreducible. -/
theorem isIrreducibleMatrix_rankTwoMatrix {b c : ℤ} (hb : 0 < b) (hc : 0 < c) :
    IsIrreducibleMatrix (rankTwoMatrix b c) := by
  refine isIrreducibleMatrix_of_offDiag_ne_zero
    (toSignSkew (isSkewSymmetrizer_rankTwoMatrix hb hc)) (fun i j hij ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

/-- Every `permAct σ (rankTwoMatrix b c)` with `0 < b` and `0 < c` is irreducible. -/
theorem isIrreducibleMatrix_permAct_rankTwoMatrix (σ : Equiv.Perm (Fin 2)) {b c : ℤ}
    (hb : 0 < b) (hc : 0 < c) : IsIrreducibleMatrix (permAct σ (rankTwoMatrix b c)) :=
  (isIrreducibleMatrix_permAct_iff σ (rankTwoMatrix b c)).mpr
    (isIrreducibleMatrix_rankTwoMatrix hb hc)

/-- Every `permAct σ (rankTwoMatrix b c)` with `0 < b` and `0 < c` is sign-equivalent. -/
theorem isSignEquivalent_permAct_rankTwoMatrix (σ : Equiv.Perm (Fin 2)) {b c : ℤ}
    (hb : 0 < b) (hc : 0 < c) : IsSignEquivalent (permAct σ (rankTwoMatrix b c)) :=
  (isSignEquivalent_permAct_iff σ (rankTwoMatrix b c)).mpr
    (isSignEquivalent_rankTwoMatrix hb.le hc.le (by intro h; injection h; omega))

/-- `TauCeti.markovExchangeMatrix` is irreducible. -/
theorem isIrreducibleMatrix_markovExchangeMatrix :
    IsIrreducibleMatrix TauCeti.markovExchangeMatrix :=
  isIrreducibleMatrix_of_offDiag_ne_zero
    (toSignSkew TauCeti.isSkewSymmetrizer_markovExchangeMatrix)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)

/-- `TauCeti.markovExchangeMatrix` is sign-equivalent. -/
theorem isSignEquivalent_markovExchangeMatrix :
    IsSignEquivalent TauCeti.markovExchangeMatrix := by
  refine isSignEquivalent_of_forall_mutate (fun h0 ↦ ?_)
    (fun k ↦ Or.inr (TauCeti.matrixMutation_markovExchangeMatrix k))
    ⟨0, TauCeti.matrixMutation_markovExchangeMatrix 0⟩
  have h01 := congrFun (congrFun h0 0) 1
  revert h01; decide

/-- Every `permAct σ TauCeti.markovExchangeMatrix` is irreducible. -/
theorem isIrreducibleMatrix_permAct_markovExchangeMatrix (σ : Equiv.Perm (Fin 3)) :
    IsIrreducibleMatrix (permAct σ TauCeti.markovExchangeMatrix) :=
  (isIrreducibleMatrix_permAct_iff σ _).mpr isIrreducibleMatrix_markovExchangeMatrix

/-- Every `permAct σ TauCeti.markovExchangeMatrix` is sign-equivalent. -/
theorem isSignEquivalent_permAct_markovExchangeMatrix (σ : Equiv.Perm (Fin 3)) :
    IsSignEquivalent (permAct σ TauCeti.markovExchangeMatrix) :=
  (isSignEquivalent_permAct_iff σ _).mpr isSignEquivalent_markovExchangeMatrix

/-- `lampeExchangeMatrix` is irreducible. -/
theorem isIrreducibleMatrix_lampeExchangeMatrix : IsIrreducibleMatrix lampeExchangeMatrix :=
  isIrreducibleMatrix_of_offDiag_ne_zero
    (toSignSkew isSkewSymmetrizer_lampeExchangeMatrix)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)

/-- `lampeExchangeMatrix` is sign-equivalent. -/
theorem isSignEquivalent_lampeExchangeMatrix : IsSignEquivalent lampeExchangeMatrix := by
  have hmut : ∀ k : Fin 3, matrixMutate lampeExchangeMatrix k = -lampeExchangeMatrix := by
    intro k; ext i j; rw [matrixMutate_def, TauCeti.matrixMutation_apply]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  refine isSignEquivalent_of_forall_mutate (fun h0 ↦ ?_) (fun k ↦ Or.inr (hmut k)) ⟨0, hmut 0⟩
  have h01 := congrFun (congrFun h0 0) 1
  revert h01; decide

/-- Every `permAct σ lampeExchangeMatrix` is irreducible. -/
theorem isIrreducibleMatrix_permAct_lampeExchangeMatrix (σ : Equiv.Perm (Fin 3)) :
    IsIrreducibleMatrix (permAct σ lampeExchangeMatrix) :=
  (isIrreducibleMatrix_permAct_iff σ _).mpr isIrreducibleMatrix_lampeExchangeMatrix

/-- Every `permAct σ lampeExchangeMatrix` is sign-equivalent. -/
theorem isSignEquivalent_permAct_lampeExchangeMatrix (σ : Equiv.Perm (Fin 3)) :
    IsSignEquivalent (permAct σ lampeExchangeMatrix) :=
  (isSignEquivalent_permAct_iff σ _).mpr isSignEquivalent_lampeExchangeMatrix

/-- `lampeDualExchangeMatrix` is irreducible. -/
theorem isIrreducibleMatrix_lampeDualExchangeMatrix :
    IsIrreducibleMatrix lampeDualExchangeMatrix :=
  isIrreducibleMatrix_of_offDiag_ne_zero
    (toSignSkew isSkewSymmetrizer_lampeDualExchangeMatrix)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)

/-- `lampeDualExchangeMatrix` is sign-equivalent. -/
theorem isSignEquivalent_lampeDualExchangeMatrix :
    IsSignEquivalent lampeDualExchangeMatrix := by
  have hmut :
      ∀ k : Fin 3, matrixMutate lampeDualExchangeMatrix k = -lampeDualExchangeMatrix := by
    intro k; ext i j; rw [matrixMutate_def, TauCeti.matrixMutation_apply]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  refine isSignEquivalent_of_forall_mutate (fun h0 ↦ ?_) (fun k ↦ Or.inr (hmut k)) ⟨0, hmut 0⟩
  have h01 := congrFun (congrFun h0 0) 1
  revert h01; decide

/-- Every `permAct σ lampeDualExchangeMatrix` is irreducible. -/
theorem isIrreducibleMatrix_permAct_lampeDualExchangeMatrix (σ : Equiv.Perm (Fin 3)) :
    IsIrreducibleMatrix (permAct σ lampeDualExchangeMatrix) :=
  (isIrreducibleMatrix_permAct_iff σ _).mpr isIrreducibleMatrix_lampeDualExchangeMatrix

/-- Every `permAct σ lampeDualExchangeMatrix` is sign-equivalent. -/
theorem isSignEquivalent_permAct_lampeDualExchangeMatrix (σ : Equiv.Perm (Fin 3)) :
    IsSignEquivalent (permAct σ lampeDualExchangeMatrix) :=
  (isSignEquivalent_permAct_iff σ _).mpr isSignEquivalent_lampeDualExchangeMatrix

/-- The canonical family `X_ise` of irreducible sign-equivalent exchange matrices
(Definition 3.6 / Theorem 3.5 / Table 1). -/
def IsInXIse {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∃ (hn : n = 2) (σ : Equiv.Perm (Fin 2)) (b c : ℤ), 0 < b ∧ 0 < c ∧
    B = (permAct σ (rankTwoMatrix b c)).submatrix (finCongr hn) (finCongr hn)) ∨
  (∃ (hn : n = 3) (σ : Equiv.Perm (Fin 3)),
    B = (permAct σ TauCeti.markovExchangeMatrix).submatrix (finCongr hn) (finCongr hn)) ∨
  (∃ (hn : n = 3) (σ : Equiv.Perm (Fin 3)),
    B = (permAct σ lampeExchangeMatrix).submatrix (finCongr hn) (finCongr hn)) ∨
  (∃ (hn : n = 3) (σ : Equiv.Perm (Fin 3)),
    B = (permAct σ lampeDualExchangeMatrix).submatrix (finCongr hn) (finCongr hn))

theorem isInXIse_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsInXIse B ↔
      (∃ (hn : n = 2) (σ : Equiv.Perm (Fin 2)) (b c : ℤ), 0 < b ∧ 0 < c ∧
        B = (permAct σ (rankTwoMatrix b c)).submatrix (finCongr hn) (finCongr hn)) ∨
      (∃ (hn : n = 3) (σ : Equiv.Perm (Fin 3)),
        B = (permAct σ TauCeti.markovExchangeMatrix).submatrix (finCongr hn) (finCongr hn)) ∨
      (∃ (hn : n = 3) (σ : Equiv.Perm (Fin 3)),
        B = (permAct σ lampeExchangeMatrix).submatrix (finCongr hn) (finCongr hn)) ∨
      (∃ (hn : n = 3) (σ : Equiv.Perm (Fin 3)),
        B = (permAct σ lampeDualExchangeMatrix).submatrix (finCongr hn) (finCongr hn)) :=
  Iff.rfl

private lemma submatrix_finCongr_rfl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : n = n) :
    M.submatrix (finCongr h) (finCongr h) = M := by
  ext i j; rfl

@[simp, grind =]
theorem isInXIse_finTwo_iff (B : Matrix (Fin 2) (Fin 2) ℤ) :
    IsInXIse B ↔ ∃ (σ : Equiv.Perm (Fin 2)) (b c : ℤ),
      0 < b ∧ 0 < c ∧ B = permAct σ (rankTwoMatrix b c) := by
  rw [isInXIse_def]
  constructor
  · rintro (⟨hn, σ, b, c, hb, hc, rfl⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩)
    · exact ⟨σ, b, c, hb, hc, submatrix_finCongr_rfl _ hn⟩
    all_goals omega
  · rintro ⟨σ, b, c, hb, hc, rfl⟩
    exact Or.inl ⟨rfl, σ, b, c, hb, hc, (submatrix_finCongr_rfl _ rfl).symm⟩

@[simp, grind =]
theorem isInXIse_finThree_iff (B : Matrix (Fin 3) (Fin 3) ℤ) :
    IsInXIse B ↔ ∃ σ : Equiv.Perm (Fin 3),
      B = permAct σ TauCeti.markovExchangeMatrix ∨
      B = permAct σ lampeExchangeMatrix ∨
      B = permAct σ lampeDualExchangeMatrix := by
  rw [isInXIse_def]
  constructor
  · rintro (⟨hn, _⟩ | ⟨hn, σ, rfl⟩ | ⟨hn, σ, rfl⟩ | ⟨hn, σ, rfl⟩)
    · omega
    · exact ⟨σ, Or.inl (submatrix_finCongr_rfl _ hn)⟩
    · exact ⟨σ, Or.inr (Or.inl (submatrix_finCongr_rfl _ hn))⟩
    · exact ⟨σ, Or.inr (Or.inr (submatrix_finCongr_rfl _ hn))⟩
  · rintro ⟨σ, h | h | h⟩
    · exact Or.inr (Or.inl ⟨rfl, σ, h ▸ (submatrix_finCongr_rfl _ rfl).symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, σ, h ▸ (submatrix_finCongr_rfl _ rfl).symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, σ, h ▸ (submatrix_finCongr_rfl _ rfl).symm⟩))

/-- There is no rank-0 matrix in `X_ise`. -/
theorem not_isInXIse_finZero (B : Matrix (Fin 0) (Fin 0) ℤ) : ¬ IsInXIse B := by
  rw [isInXIse_def]
  rintro (⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩) <;> omega

/-- There is no rank-1 matrix in `X_ise` (Table 1, `n = 1`). -/
theorem not_isInXIse_finOne (B : Matrix (Fin 1) (Fin 1) ℤ) : ¬ IsInXIse B := by
  rw [isInXIse_def]
  rintro (⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩) <;> omega

/-- There is no matrix of rank `n ≥ 4` in `X_ise` (Table 1, `n ≥ 4`). -/
theorem not_isInXIse_of_four_le {n : ℕ} (hn : 4 ≤ n) (B : Matrix (Fin n) (Fin n) ℤ) :
    ¬ IsInXIse B := by
  rw [isInXIse_def]
  rintro (⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩) <;> omega

private lemma neg_markov_permAct :
    -TauCeti.markovExchangeMatrix = permAct (Equiv.swap 0 1) TauCeti.markovExchangeMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma neg_lampe_permAct :
    -lampeExchangeMatrix = permAct (Equiv.swap 1 2) lampeExchangeMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma neg_lampeDual_permAct :
    -lampeDualExchangeMatrix = permAct (Equiv.swap 1 2) lampeDualExchangeMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma finThree_sign_system {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hmut : ∀ i : Fin 3, matrixMutate B i = -B) :
    let a := B 0 1; let b := B 0 2; let c := B 1 0
    let d := B 1 2; let e := B 2 0; let f := B 2 1
    2 * d + (c⁺ * b⁺ - c⁻ * b⁻) = 0 ∧
    2 * f + (e⁺ * a⁺ - e⁻ * a⁻) = 0 ∧
    2 * b + (a⁺ * d⁺ - a⁻ * d⁻) = 0 ∧
    2 * e + (f⁺ * c⁺ - f⁻ * c⁻) = 0 ∧
    2 * a + (b⁺ * f⁺ - b⁻ * f⁻) = 0 ∧
    2 * c + (d⁺ * e⁺ - d⁻ * e⁻) = 0 := by
  have h12 := congrFun (congrFun (hmut 0) 1) 2
  have h21 := congrFun (congrFun (hmut 0) 2) 1
  have h02 := congrFun (congrFun (hmut 1) 0) 2
  have h20 := congrFun (congrFun (hmut 1) 2) 0
  have h01 := congrFun (congrFun (hmut 2) 0) 1
  have h10 := congrFun (congrFun (hmut 2) 1) 0
  rw [matrixMutate_def, TauCeti.matrixMutation_refl_apply_of_ne (by decide) (by decide),
    Matrix.neg_apply] at h12 h21 h02 h20 h01 h10
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma finThree_case1_zero {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : IsSignSkewSymmetric B)
    (hmut : ∀ i : Fin 3, matrixMutate B i = -B)
    (ha : 0 ≤ B 0 1) (hb : 0 ≤ B 0 2) (hd : 0 ≤ B 1 2) : B = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := finThree_sign_system hmut
  have hc : B 1 0 ≤ 0 := by have := (hB.2 1 0).mp; omega
  have he : B 2 0 ≤ 0 := by have := (hB.2 2 0).mp; omega
  have hf : B 2 1 ≤ 0 := by have := (hB.2 2 1).mp; omega
  rw [posPart_eq_zero.mpr hc, negPart_eq_zero.mpr hb, zero_mul, mul_zero] at e1
  rw [posPart_eq_zero.mpr he, negPart_eq_zero.mpr ha, zero_mul, mul_zero] at e2
  rw [negPart_eq_zero.mpr hb, posPart_eq_zero.mpr hf, mul_zero, zero_mul] at e5
  rw [negPart_eq_zero.mpr hd, posPart_eq_zero.mpr he, mul_zero, zero_mul] at e6
  have hd0 : B 1 2 = 0 := by omega
  have hf0 : B 2 1 = 0 := by omega
  have ha0 : B 0 1 = 0 := by omega
  have hc0 : B 1 0 = 0 := by omega
  rw [ha0, posPart_zero, negPart_zero, zero_mul, zero_mul] at e3
  rw [hc0, posPart_zero, negPart_zero, mul_zero, mul_zero] at e4
  ext i j; fin_cases i <;> fin_cases j <;> simp [hB.1] <;> omega

private lemma finThree_case2_zero {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : IsSignSkewSymmetric B)
    (hmut : ∀ i : Fin 3, matrixMutate B i = -B)
    (ha : 0 ≤ B 0 1) (hb : 0 ≤ B 0 2) (hd : B 1 2 ≤ 0) : B = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := finThree_sign_system hmut
  have hc : B 1 0 ≤ 0 := by have := (hB.2 1 0).mp; omega
  have he : B 2 0 ≤ 0 := by have := (hB.2 2 0).mp; omega
  have hf : 0 ≤ B 2 1 := by have := (hB.2 1 2).mpr; omega
  rw [posPart_eq_zero.mpr hc, negPart_eq_zero.mpr hb, zero_mul, mul_zero] at e1
  rw [posPart_eq_zero.mpr he, negPart_eq_zero.mpr ha, zero_mul, mul_zero] at e2
  rw [negPart_eq_zero.mpr ha, posPart_eq_zero.mpr hd, mul_zero, zero_mul] at e3
  rw [negPart_eq_zero.mpr hf, posPart_eq_zero.mpr hc, mul_zero, zero_mul] at e4
  have hd0 : B 1 2 = 0 := by omega
  have hf0 : B 2 1 = 0 := by omega
  have hb0 : B 0 2 = 0 := by omega
  have he0 : B 2 0 = 0 := by omega
  rw [hb0, posPart_zero, negPart_zero, zero_mul, zero_mul] at e5
  rw [hd0, posPart_zero, negPart_zero, zero_mul, zero_mul] at e6
  ext i j; fin_cases i <;> fin_cases j <;> simp [hB.1] <;> omega

private lemma finThree_case2'_zero {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : IsSignSkewSymmetric B)
    (hmut : ∀ i : Fin 3, matrixMutate B i = -B)
    (ha : B 0 1 ≤ 0) (hb : 0 ≤ B 0 2) (hd : 0 ≤ B 1 2) : B = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := finThree_sign_system hmut
  have hc : 0 ≤ B 1 0 := by have := (hB.2 0 1).mpr; omega
  have he : B 2 0 ≤ 0 := by have := (hB.2 2 0).mp; omega
  have hf : B 2 1 ≤ 0 := by have := (hB.2 2 1).mp; omega
  rw [posPart_eq_zero.mpr ha, negPart_eq_zero.mpr hd, zero_mul, mul_zero] at e3
  rw [posPart_eq_zero.mpr hf, negPart_eq_zero.mpr hc, zero_mul, mul_zero] at e4
  have hb0 : B 0 2 = 0 := by omega
  have he0 : B 2 0 = 0 := by omega
  rw [hb0, posPart_zero, negPart_zero, zero_mul, zero_mul] at e5
  rw [he0, posPart_zero, negPart_zero, mul_zero, mul_zero] at e6
  have ha0 : B 0 1 = 0 := by omega
  have hc0 : B 1 0 = 0 := by omega
  rw [hb0, posPart_zero, negPart_zero, mul_zero, mul_zero] at e1
  rw [ha0, posPart_zero, negPart_zero, mul_zero, mul_zero] at e2
  ext i j; fin_cases i <;> fin_cases j <;> simp [hB.1] <;> omega

private lemma finThree_match {B M : Matrix (Fin 3) (Fin 3) ℤ} (σ : Equiv.Perm (Fin 3))
    (a b c d e f : ℤ) (hdiag : ∀ i, B i i = 0)
    (h01 : B 0 1 = a) (h02 : B 0 2 = b) (h10 : B 1 0 = c)
    (h12 : B 1 2 = d) (h20 : B 2 0 = e) (h21 : B 2 1 = f)
    (hm : permAct σ M 0 1 = a ∧ permAct σ M 0 2 = b ∧ permAct σ M 1 0 = c ∧
      permAct σ M 1 2 = d ∧ permAct σ M 2 0 = e ∧ permAct σ M 2 1 = f ∧
      ∀ i : Fin 3, M i i = 0) :
    B = permAct σ M := by
  rcases hm with ⟨hm01, hm02, hm10, hm12, hm20, hm21, hMd⟩
  simp only [permAct_apply] at hm01 hm02 hm10 hm12 hm20 hm21
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hdiag, hMd, h01, h02, h10, h12, h20, h21, ← hm01, ← hm02, ← hm10, ← hm12,
      ← hm20, ← hm21]

private lemma finThree_case3 {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : IsSignSkewSymmetric B)
    (hne : B ≠ 0) (hmut : ∀ i : Fin 3, matrixMutate B i = -B)
    (ha0 : 0 ≤ B 0 1) (hb0 : B 0 2 ≤ 0) (hd0 : 0 ≤ B 1 2) :
    IsInXIse B := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := finThree_sign_system hmut
  set a := B 0 1; set b := B 0 2; set c := B 1 0
  set d := B 1 2; set e := B 2 0; set f := B 2 1
  have ha_eq : B 0 1 = a := rfl
  have hb_eq : B 0 2 = b := rfl
  have hc_eq : B 1 0 = c := rfl
  have hd_eq : B 1 2 = d := rfl
  have he_eq : B 2 0 = e := rfl
  have hf_eq : B 2 1 = f := rfl
  have hc0 : c ≤ 0 := by have := (hB.2 1 0).mp; omega
  have he0 : 0 ≤ e := by have := (hB.2 0 2).mpr; omega
  have hf0 : f ≤ 0 := by have := (hB.2 2 1).mp; omega
  rw [posPart_eq_zero.mpr hc0, negPart_of_nonpos hc0,
    negPart_of_nonpos hb0, zero_mul, zero_sub] at e1
  rw [posPart_of_nonneg he0, posPart_of_nonneg ha0,
    negPart_eq_zero.mpr he0, zero_mul, sub_zero] at e2
  rw [posPart_of_nonneg ha0, posPart_of_nonneg hd0,
    negPart_eq_zero.mpr ha0, zero_mul, sub_zero] at e3
  rw [posPart_eq_zero.mpr hf0, negPart_of_nonpos hf0,
    negPart_of_nonpos hc0, zero_mul, zero_sub] at e4
  rw [posPart_eq_zero.mpr hb0, negPart_of_nonpos hb0,
    negPart_of_nonpos hf0, zero_mul, zero_sub] at e5
  rw [posPart_of_nonneg hd0, posPart_of_nonneg he0,
    negPart_eq_zero.mpr hd0, zero_mul, sub_zero] at e6
  have r1 : 2 * d = b * c := by linarith
  have r2 : 2 * f = -(a * e) := by linarith
  have r3 : 2 * b = -(a * d) := by linarith
  have r4 : 2 * e = f * c := by linarith
  have r5 : 2 * a = b * f := by linarith
  have r6 : 2 * c = -(d * e) := by linarith
  have hprod : 64 * (a * b * c * d * e * f) = -(a * b * c * d * e * f) ^ 2 := by
    calc 64 * (a * b * c * d * e * f)
        = (2 * d) * (2 * f) * (2 * b) * (2 * e) * (2 * a) * (2 * c) := by ring
      _ = (b * c) * (-(a * e)) * (-(a * d)) * (f * c) * (b * f) * (-(d * e)) := by
          rw [r1, r2, r3, r4, r5, r6]
      _ = -(a * b * c * d * e * f) ^ 2 := by ring
  have hp_or : a * b * c * d * e * f = 0 ∨ a * b * c * d * e * f = -64 := by
    have hfac : (a * b * c * d * e * f) * (a * b * c * d * e * f + 64) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> [left; right] <;> omega
  have hp64 : a * b * c * d * e * f = -64 := hp_or.resolve_left fun hp0 ↦ by
    apply hne
    have hzero_all : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
      have hac : a = 0 ↔ c = 0 := hB.apply_eq_zero_iff
      have hbe : b = 0 ↔ e = 0 := hB.apply_eq_zero_iff
      have hdf : d = 0 ↔ f = 0 := hB.apply_eq_zero_iff
      simp only [mul_eq_zero] at hp0
      rcases hp0 with ((((ha | hb) | hc) | hd) | he) | hf
      · rw [ha, zero_mul, neg_zero] at r2 r3
        have hf' : f = 0 := by omega
        have hd' : d = 0 := (hdf).mpr hf'
        have hb' : b = 0 := by omega
        have he' : e = 0 := hbe.mp hb'
        exact ⟨ha, hb', hac.mp ha, hd', he', hf'⟩
      · have he' : e = 0 := hbe.mp hb
        rw [hb, zero_mul] at r1 r5
        exact ⟨by omega, hb, hac.mp (by omega), by omega, he', hdf.mp (by omega)⟩
      · have ha' : a = 0 := hac.mpr hc
        rw [ha', zero_mul, neg_zero] at r2 r3
        exact ⟨ha', by omega, hc, by omega, hbe.mp (by omega), by omega⟩
      · have hf' : f = 0 := hdf.mp hd
        simp [hd] at r3 r6
        exact ⟨hac.mpr (by omega), by omega, by omega, hd, hbe.mp (by omega), hf'⟩
      · have hb' : b = 0 := hbe.mpr he
        simp [he] at r2 r6
        exact ⟨hac.mpr (by omega), hb', by omega, hdf.mpr (by omega), he, by omega⟩
      · have hd' : d = 0 := hdf.mpr hf
        rw [hf, zero_mul] at r4; rw [hf, mul_zero] at r5
        exact ⟨by omega, hbe.mpr (by omega), hac.mp (by omega), hd', by omega, hf⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hB.1] <;> omega
  have ha_pos : 1 ≤ a := by
    by_contra hlt; have : a = 0 := by omega
    rw [this] at hp64; norm_num at hp64
  have hc_neg : c ≤ -1 := by
    by_contra hlt; have : c = 0 := by omega
    rw [this] at hp64; norm_num at hp64
  have hd_pos : 1 ≤ d := by
    by_contra hlt; have : d = 0 := by omega
    rw [this] at hp64; norm_num at hp64
  have he_pos : 1 ≤ e := by
    by_contra hlt; have : e = 0 := by omega
    rw [this] at hp64; norm_num at hp64
  have hade : a * d * e = 8 := by
    have hmul : a * (a * d * e) = a * 8 := by
      calc a * (a * d * e) = (-(a * d)) * (-(a * e)) := by ring
        _ = (2 * b) * (2 * f) := by rw [r3, r2]
        _ = 4 * (b * f) := by ring
        _ = 4 * (2 * a) := by rw [r5]
        _ = a * 8 := by ring
    exact mul_left_cancel₀ (by omega) hmul
  have hac : a * c = -4 := by
    have h2ac : 2 * (a * c) = -(a * d * e) := by linear_combination a * r6
    linarith
  have ha_le : a ≤ 4 := by nlinarith
  rw [isInXIse_finThree_iff]
  interval_cases a
  · have hc4 : c = -4 := by omega
    have hde8 : d * e = 8 := by linarith
    have hd_le : d ≤ 8 := by nlinarith
    interval_cases d
    · omega
    · refine ⟨1, Or.inr (Or.inl (finThree_match 1 1 (-1) (-4) 2 4 (-2) hB.1
        ha_eq (by rw [hb_eq]; omega) (by rw [hc_eq]; exact hc4) hd_eq
        (by rw [he_eq]; omega) (by rw [hf_eq]; omega) (by decide)))⟩
    all_goals try omega
    · refine ⟨Equiv.swap 0 1, Or.inr (Or.inr (finThree_match (Equiv.swap 0 1) 1 (-2) (-4) 4 2
        (-1) hB.1 ha_eq (by rw [hb_eq]; omega) (by rw [hc_eq]; exact hc4) hd_eq
        (by rw [he_eq]; omega) (by rw [hf_eq]; omega) (by decide)))⟩
  · have hc2 : c = -2 := by omega
    have hde4 : d * e = 4 := by linarith
    have hd_le : d ≤ 4 := by nlinarith
    interval_cases d
    · refine ⟨Equiv.swap 0 2, Or.inr (Or.inr (finThree_match (Equiv.swap 0 2) 2 (-1) (-2) 1 4
        (-4) hB.1 ha_eq (by rw [hb_eq]; omega) (by rw [hc_eq]; exact hc2) hd_eq
        (by rw [he_eq]; omega) (by rw [hf_eq]; omega) (by decide)))⟩
    · refine ⟨1, Or.inl (finThree_match 1 2 (-2) (-2) 2 2 (-2) hB.1
        ha_eq (by rw [hb_eq]; omega) (by rw [hc_eq]; exact hc2) hd_eq
        (by rw [he_eq]; omega) (by rw [hf_eq]; omega) (by decide))⟩
    · omega
    · let σ5 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
      refine ⟨σ5, Or.inr (Or.inl (finThree_match σ5 2 (-4) (-2) 4 1 (-1) hB.1
        ha_eq (by rw [hb_eq]; omega) (by rw [hc_eq]; exact hc2) hd_eq
        (by rw [he_eq]; omega) (by rw [hf_eq]; omega) (by decide)))⟩
  · omega
  · have hc1 : c = -1 := by omega
    have hde2 : d * e = 2 := by linarith
    have hd_le : d ≤ 2 := by nlinarith
    interval_cases d
    · let σ7 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
      refine ⟨σ7, Or.inr (Or.inl (finThree_match σ7 4 (-2) (-1) 1 2 (-4) hB.1
        ha_eq (by rw [hb_eq]; omega) (by rw [hc_eq]; exact hc1) hd_eq
        (by rw [he_eq]; omega) (by rw [hf_eq]; omega) (by decide)))⟩
    · refine ⟨Equiv.swap 1 2, Or.inr (Or.inr (finThree_match (Equiv.swap 1 2) 4 (-4) (-1) 2 1
        (-2) hB.1 ha_eq (by rw [hb_eq]; omega) (by rw [hc_eq]; exact hc1) hd_eq
        (by rw [he_eq]; omega) (by rw [hf_eq]; omega) (by decide)))⟩

private lemma isInXIse_neg_finThree {B : Matrix (Fin 3) (Fin 3) ℤ} (h : IsInXIse (-B)) :
    IsInXIse B := by
  rw [isInXIse_finThree_iff] at h ⊢
  obtain ⟨σ, hM | hM | hM⟩ := h
  · refine ⟨Equiv.swap 0 1 * σ, Or.inl ?_⟩
    rw [permAct_mul, ← neg_markov_permAct, permAct_neg, ← hM, neg_neg]
  · refine ⟨Equiv.swap 1 2 * σ, Or.inr (Or.inl ?_)⟩
    rw [permAct_mul, ← neg_lampe_permAct, permAct_neg, ← hM, neg_neg]
  · refine ⟨Equiv.swap 1 2 * σ, Or.inr (Or.inr ?_)⟩
    rw [permAct_mul, ← neg_lampeDual_permAct, permAct_neg, ← hM, neg_neg]

private lemma isInXIse_finTwo_of_isSignSkewSymmetric {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : IsSignSkewSymmetric B) (hne : B ≠ 0) : IsInXIse B := by
  rw [isInXIse_finTwo_iff]
  by_cases h01z : B 0 1 = 0
  · exfalso; apply hne
    have h10z : B 1 0 = 0 := hB.apply_eq_zero_iff.mp h01z
    ext i j; fin_cases i <;> fin_cases j <;> simp [hB.1, h01z, h10z]
  · rcases lt_or_gt_of_ne h01z with hlt | hgt
    · have h10 : 0 < B 1 0 := hB.apply_neg_iff.mp hlt
      refine ⟨Equiv.swap 0 1, B 1 0, -B 0 1, h10, by omega, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [hB.1]
    · have h10 : B 1 0 < 0 := (hB.2 0 1).mp hgt
      refine ⟨1, B 0 1, -B 1 0, hgt, by omega, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [hB.1]

/-- **Theorem 3.5 / Table 1 (forward classification)**: Every irreducible sign-skew-symmetric
sign-equivalent matrix belongs to `X_ise`. -/
theorem isInXIse_of_isSignSkewSymmetric_of_isIrreducible_of_isSignEquivalent {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsSignSkewSymmetric B)
    (hirr : IsIrreducibleMatrix B) (hsign : IsSignEquivalent B) : IsInXIse B := by
  rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
  · interval_cases n
    · exact absurd hsign (not_isSignEquivalent_finZero B)
    · exact absurd hsign (not_isSignEquivalent_finOne (hB.1 0))
  · exact isInXIse_finTwo_of_isSignSkewSymmetric hB hsign.1
  · rcases Nat.lt_trichotomy n 4 with hn4 | h4 | h4
    · have hn3 : n = 3 := by omega
      subst hn3
      have hmut := hirr.matrixMutate_eq_neg_of_isSignEquivalent hB hsign
      have hmut_neg : ∀ i : Fin 3, matrixMutate (-B) i = -(-B) := fun i ↦ by
        rw [matrixMutate_neg, hmut i]
      by_cases ha : 0 ≤ B 0 1
      · by_cases hb : 0 ≤ B 0 2
        · by_cases hd : 0 ≤ B 1 2
          · exact absurd (finThree_case1_zero hB hmut ha hb hd) hsign.1
          · exact absurd (finThree_case2_zero hB hmut ha hb (by omega)) hsign.1
        · by_cases hd : 0 ≤ B 1 2
          · exact finThree_case3 hB hsign.1 hmut ha (by omega) hd
          · exact absurd (finThree_case2'_zero hB.neg hmut_neg (by simp; omega)
              (by simp; omega) (by simp; omega)) (neg_ne_zero.mpr hsign.1)
      · by_cases hb : 0 ≤ B 0 2
        · by_cases hd : 0 ≤ B 1 2
          · exact absurd (finThree_case2'_zero hB hmut (by omega) hb hd) hsign.1
          · refine isInXIse_neg_finThree (finThree_case3 hB.neg (neg_ne_zero.mpr hsign.1)
              hmut_neg (by simp; omega) (by simp; omega) (by simp; omega))
        · by_cases hd : 0 ≤ B 1 2
          · exact absurd (finThree_case2_zero hB.neg hmut_neg (by simp; omega)
              (by simp; omega) (by simp; omega)) (neg_ne_zero.mpr hsign.1)
          · exact absurd (finThree_case1_zero hB.neg hmut_neg (by simp; omega)
              (by simp; omega) (by simp; omega)) (neg_ne_zero.mpr hsign.1)
    · exact absurd hsign (not_isSignEquivalent_of_isIrreducible_of_four_le (by omega) hB hirr)
    · exact absurd hsign (not_isSignEquivalent_of_isIrreducible_of_four_le (by omega) hB hirr)

/-- **Theorem 3.5 (skew-symmetrizable form)**: Every irreducible skew-symmetrizable
sign-equivalent exchange matrix belongs to `X_ise`. -/
theorem isInXIse_of_isSkewSymmetrizer_of_isIrreducible_of_isSignEquivalent {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} {s : Fin n → ℤ} (hs : B.IsSkewSymmetrizer s)
    (hirr : IsIrreducibleMatrix B) (hsign : IsSignEquivalent B) : IsInXIse B :=
  isInXIse_of_isSignSkewSymmetric_of_isIrreducible_of_isSignEquivalent
    (toSignSkew hs) hirr hsign

private lemma isReducibleMatrix_submatrix_equiv {n m : ℕ} (e : Fin n ≃ Fin m)
    (B : Matrix (Fin m) (Fin m) ℤ) :
    IsReducibleMatrix (B.submatrix e e) ↔ IsReducibleMatrix B := by
  rw [isReducibleMatrix_iff_exists_perm, isReducibleMatrix_iff_exists_perm]
  constructor
  · rintro ⟨k, hk1, hkn, σ, hzero⟩
    have hmn : m = n := (Fintype.card_fin m).symm.trans
      ((Fintype.card_congr e.symm).trans (Fintype.card_fin n))
    subst hmn
    refine ⟨k, hk1, hkn, e * σ, fun i j hi hj ↦ ?_⟩
    simpa [permAct_apply] using hzero i j hi hj
  · rintro ⟨k, hk1, hkn, σ, hzero⟩
    have hmn : m = n := (Fintype.card_fin m).symm.trans
      ((Fintype.card_congr e.symm).trans (Fintype.card_fin n))
    subst hmn
    refine ⟨k, hk1, hkn, e.symm * σ, fun i j hi hj ↦ ?_⟩
    simpa [permAct_apply] using hzero i j hi hj

private lemma isSignEquivalent_submatrix_equiv {n m : ℕ} (e : Fin n ≃ Fin m)
    (B : Matrix (Fin m) (Fin m) ℤ) :
    IsSignEquivalent (B.submatrix e e) ↔ IsSignEquivalent B := by
  have hmn : m = n := (Fintype.card_fin m).symm.trans
    ((Fintype.card_congr e.symm).trans (Fintype.card_fin n))
  subst hmn
  exact isSignEquivalent_permAct_iff e B

/-- Every matrix in `X_ise` admits a left skew-symmetrizer (**Remark 3.8**). -/
theorem IsInXIse.exists_isSkewSymmetrizer {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (h : IsInXIse B) : ∃ s : Fin n → ℤ, B.IsSkewSymmetrizer s := by
  rw [isInXIse_def] at h
  rcases h with ⟨hn, σ, b, c, hb, hc, rfl⟩ | ⟨hn, σ, rfl⟩ | ⟨hn, σ, rfl⟩ | ⟨hn, σ, rfl⟩
  · exact ⟨_, ((isSkewSymmetrizer_rankTwoMatrix hb hc).submatrix σ).submatrix (finCongr hn)⟩
  · exact ⟨_, (TauCeti.isSkewSymmetrizer_markovExchangeMatrix.submatrix σ).submatrix
      (finCongr hn)⟩
  · exact ⟨_, (isSkewSymmetrizer_lampeExchangeMatrix.submatrix σ).submatrix (finCongr hn)⟩
  · exact ⟨_, (isSkewSymmetrizer_lampeDualExchangeMatrix.submatrix σ).submatrix (finCongr hn)⟩

/-- **Theorem 3.5 & Remark 3.8 (full characterization)**: `B ∈ X_ise` if and only if `B` is
sign-skew-symmetric, irreducible, and sign-equivalent. -/
theorem isInXIse_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsInXIse B ↔ IsSignSkewSymmetric B ∧ IsIrreducibleMatrix B ∧ IsSignEquivalent B := by
  constructor
  · intro h
    rw [isInXIse_def] at h
    rcases h with ⟨hn, σ, b, c, hb, hc, rfl⟩ | ⟨hn, σ, rfl⟩ | ⟨hn, σ, rfl⟩ | ⟨hn, σ, rfl⟩
    · refine ⟨((toSignSkew (isSkewSymmetrizer_rankTwoMatrix hb hc)).permAct σ).submatrix
          (finCongr hn), ?_, ?_⟩
      · rw [isIrreducibleMatrix_def, isReducibleMatrix_submatrix_equiv]
        exact isIrreducibleMatrix_permAct_rankTwoMatrix σ hb hc
      · rw [isSignEquivalent_submatrix_equiv]
        exact isSignEquivalent_permAct_rankTwoMatrix σ hb hc
    · refine ⟨((toSignSkew TauCeti.isSkewSymmetrizer_markovExchangeMatrix).permAct
          σ).submatrix (finCongr hn), ?_, ?_⟩
      · rw [isIrreducibleMatrix_def, isReducibleMatrix_submatrix_equiv]
        exact isIrreducibleMatrix_permAct_markovExchangeMatrix σ
      · rw [isSignEquivalent_submatrix_equiv]
        exact isSignEquivalent_permAct_markovExchangeMatrix σ
    · refine ⟨((toSignSkew isSkewSymmetrizer_lampeExchangeMatrix).permAct σ).submatrix
          (finCongr hn), ?_, ?_⟩
      · rw [isIrreducibleMatrix_def, isReducibleMatrix_submatrix_equiv]
        exact isIrreducibleMatrix_permAct_lampeExchangeMatrix σ
      · rw [isSignEquivalent_submatrix_equiv]
        exact isSignEquivalent_permAct_lampeExchangeMatrix σ
    · refine ⟨((toSignSkew isSkewSymmetrizer_lampeDualExchangeMatrix).permAct σ).submatrix
          (finCongr hn), ?_, ?_⟩
      · rw [isIrreducibleMatrix_def, isReducibleMatrix_submatrix_equiv]
        exact isIrreducibleMatrix_permAct_lampeDualExchangeMatrix σ
      · rw [isSignEquivalent_submatrix_equiv]
        exact isSignEquivalent_permAct_lampeDualExchangeMatrix σ
  · rintro ⟨hB, hirr, hsign⟩
    exact isInXIse_of_isSignSkewSymmetric_of_isIrreducible_of_isSignEquivalent hB hirr hsign

/-- **Theorem 3.5 (skew-symmetrizable characterization)**: `B ∈ X_ise` if and only if `B` is
skew-symmetrizable, irreducible, and sign-equivalent. -/
theorem isInXIse_iff_isSkewSymmetrizer {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    IsInXIse B ↔
      (∃ s : Fin n → ℤ, B.IsSkewSymmetrizer s) ∧ IsIrreducibleMatrix B ∧ IsSignEquivalent B :=
  ⟨fun h ↦ ⟨h.exists_isSkewSymmetrizer, (isInXIse_iff B).mp h |>.2.1,
      (isInXIse_iff B).mp h |>.2.2⟩,
   fun ⟨⟨_, hs⟩, hirr, hsign⟩ ↦
      isInXIse_of_isSkewSymmetrizer_of_isIrreducible_of_isSignEquivalent hs hirr hsign⟩

end CanonicalFamilies

/-! ### 4. Reducible Sign-Equivalent Direct-Sum Decomposition -/

section DirectSumDecomposition

private lemma sumMap_refl_eq {K₁ K₂ : Type*} :
    (Function.Embedding.refl K₁).sumMap (Function.Embedding.refl K₂) =
      Function.Embedding.refl (K₁ ⊕ K₂) := by
  ext (x | x) <;> rfl

private lemma matrixMutate_fromBlocks_inl {K₁ K₂ : Type*} [DecidableEq K₁] [DecidableEq K₂]
    (A : Matrix K₁ K₁ ℤ) (C : Matrix K₂ K₂ ℤ) (k : K₁) :
    matrixMutate (Matrix.fromBlocks A 0 0 C) (Sum.inl k) =
      Matrix.fromBlocks (matrixMutate A k) 0 0 C := by
  simp only [matrixMutate_def, ← sumMap_refl_eq, TauCeti.matrixMutation_fromBlocks_inl]

private lemma matrixMutate_fromBlocks_inr {K₁ K₂ : Type*} [DecidableEq K₁] [DecidableEq K₂]
    (A : Matrix K₁ K₁ ℤ) (C : Matrix K₂ K₂ ℤ) (k : K₂) :
    matrixMutate (Matrix.fromBlocks A 0 0 C) (Sum.inr k) =
      Matrix.fromBlocks A 0 0 (matrixMutate C k) := by
  simp only [matrixMutate_def, ← sumMap_refl_eq, TauCeti.matrixMutation_fromBlocks_inr]

private lemma matrixMutateWord_submatrix {K K' : Type*} [DecidableEq K] [DecidableEq K']
    (e : K' ≃ K) (B : Matrix K K ℤ) (w : List K') :
    (matrixMutateWord B (w.map e)).submatrix e e = matrixMutateWord (B.submatrix e e) w := by
  induction w generalizing B with
  | nil => simp
  | cons k w ih =>
    simp only [List.map_cons, matrixMutateWord_cons]
    have hstep : (matrixMutate B (e k)).submatrix e e = matrixMutate (B.submatrix e e) k :=
      (TauCeti.matrixMutation_submatrix (row := Function.Embedding.refl K)
        (row' := Function.Embedding.refl K') e.injective (fun _ ↦ rfl) B k).symm
    rw [ih (matrixMutate B (e k)), hstep]

private lemma matrixMutateWord_fromBlocks_inl {K₁ K₂ : Type*} [DecidableEq K₁] [DecidableEq K₂]
    (A : Matrix K₁ K₁ ℤ) (C : Matrix K₂ K₂ ℤ) (w : List K₁) :
    matrixMutateWord (Matrix.fromBlocks A 0 0 C) (w.map Sum.inl) =
      Matrix.fromBlocks (matrixMutateWord A w) 0 0 C := by
  induction w generalizing A with
  | nil => simp
  | cons k w ih => simp [matrixMutate_fromBlocks_inl, ih]

private lemma exists_matrixMutateWord_fromBlocks {K₁ K₂ : Type*} [DecidableEq K₁] [DecidableEq K₂]
    (A : Matrix K₁ K₁ ℤ) (C : Matrix K₂ K₂ ℤ) (w : List (K₁ ⊕ K₂)) :
    ∃ (w₁ : List K₁) (w₂ : List K₂),
      matrixMutateWord (Matrix.fromBlocks A 0 0 C) w =
        Matrix.fromBlocks (matrixMutateWord A w₁) 0 0 (matrixMutateWord C w₂) := by
  induction w generalizing A C with
  | nil => exact ⟨[], [], by simp⟩
  | cons k w ih =>
    cases k with
    | inl a =>
      obtain ⟨w₁, w₂, h⟩ := ih (matrixMutate A a) C
      exact ⟨a :: w₁, w₂, by simpa [matrixMutate_fromBlocks_inl] using h⟩
    | inr c =>
      obtain ⟨w₁, w₂, h⟩ := ih A (matrixMutate C c)
      exact ⟨w₁, c :: w₂, by simpa [matrixMutate_fromBlocks_inr] using h⟩

private lemma submatrix_neg_eq {K K' : Type*} (e : K' → K) (B : Matrix K K ℤ) :
    (-B).submatrix e e = -(B.submatrix e e) := by
  ext i j; simp

private lemma fromBlocks_neg {K₁ K₂ : Type*} (A : Matrix K₁ K₁ ℤ) (C : Matrix K₂ K₂ ℤ) :
    -(Matrix.fromBlocks A (0 : Matrix K₁ K₂ ℤ) 0 C) = Matrix.fromBlocks (-A) 0 0 (-C) := by
  ext (i | i) (j | j) <;> simp

private lemma blockSplitEquiv_self_fromBlocks {n : ℕ} (hn : n ≤ n)
    (B : Matrix (Fin n) (Fin n) ℤ) :
    B.submatrix (blockSplitEquiv hn) (blockSplitEquiv hn) = Matrix.fromBlocks B 0 0 0 := by
  ext (i | i) (j | j)
  · simp [show blockSplitEquiv hn (Sum.inl i) = i from Fin.ext rfl,
      show blockSplitEquiv hn (Sum.inl j) = j from Fin.ext rfl]
  · exact Fin.elim0 ⟨j.val, by omega⟩
  · exact Fin.elim0 ⟨i.val, by omega⟩
  · exact Fin.elim0 ⟨i.val, by omega⟩

private lemma fromBlocks_swap_left {n k : ℕ} (hk : k ≤ n) {B : Matrix (Fin n) (Fin n) ℤ}
    {C : Matrix (Fin (n - k)) (Fin (n - k)) ℤ}
    (hblk : B.submatrix (blockSplitEquiv hk) (blockSplitEquiv hk) = Matrix.fromBlocks 0 0 0 C) :
    ∃ (τ : Equiv.Perm (Fin n)),
      (permAct τ B).submatrix (blockSplitEquiv (Nat.sub_le n k))
        (blockSplitEquiv (Nat.sub_le n k)) = Matrix.fromBlocks C 0 0 0 := by
  let k' := n - k
  have hk' : k' ≤ n := Nat.sub_le n k
  let e_sub : Fin (n - k') ≃ Fin k := finCongr (by omega)
  let ψ : Fin k' ⊕ Fin (n - k') ≃ Fin k ⊕ Fin (n - k) :=
    (Equiv.sumCongr (Equiv.refl (Fin k')) e_sub).trans (Equiv.sumComm (Fin k') (Fin k))
  let τ : Equiv.Perm (Fin n) := ((blockSplitEquiv hk').symm.trans ψ).trans (blockSplitEquiv hk)
  refine ⟨τ, ?_⟩
  have hτ : ∀ x, τ (blockSplitEquiv hk' x) = blockSplitEquiv hk (ψ x) := fun x ↦ by
    simp [τ]
  have hblk_entry : ∀ u v, B (blockSplitEquiv hk u) (blockSplitEquiv hk v) =
      Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℤ) 0 0 C u v := fun u v ↦
    congrFun (congrFun hblk u) v
  ext (i | i) (j | j) <;> simp [hτ, hblk_entry, ψ]

private lemma fromBlocks_merge_left {n k r : ℕ} (hk : k ≤ n) (hrk : r ≤ k)
    {B : Matrix (Fin n) (Fin n) ℤ} {A : Matrix (Fin k) (Fin k) ℤ}
    {B₁ : Matrix (Fin r) (Fin r) ℤ} (τ : Equiv.Perm (Fin k))
    (hblkB : B.submatrix (blockSplitEquiv hk) (blockSplitEquiv hk) = Matrix.fromBlocks A 0 0 0)
    (hblkA : (permAct τ A).submatrix (blockSplitEquiv hrk) (blockSplitEquiv hrk) =
      Matrix.fromBlocks B₁ 0 0 0) :
    ∃ (σ' : Equiv.Perm (Fin n)),
      (permAct σ' B).submatrix (blockSplitEquiv (hrk.trans hk))
        (blockSplitEquiv (hrk.trans hk)) = Matrix.fromBlocks B₁ 0 0 0 := by
  let hrn : r ≤ n := hrk.trans hk
  let e_tail : Fin (n - r) ≃ Fin (k - r) ⊕ Fin (n - k) :=
    (finCongr (by omega)).trans finSumFinEquiv.symm
  let ψ : Fin r ⊕ Fin (n - r) ≃ Fin k ⊕ Fin (n - k) :=
    ((Equiv.sumCongr (Equiv.refl (Fin r)) e_tail).trans
      (Equiv.sumAssoc (Fin r) (Fin (k - r)) (Fin (n - k))).symm).trans
      (Equiv.sumCongr ((blockSplitEquiv hrk).trans τ) (Equiv.refl (Fin (n - k))))
  let σ' : Equiv.Perm (Fin n) := ((blockSplitEquiv hrn).symm.trans ψ).trans (blockSplitEquiv hk)
  refine ⟨σ', ?_⟩
  have hσ : ∀ x, σ' (blockSplitEquiv hrn x) = blockSplitEquiv hk (ψ x) := fun x ↦ by
    simp [σ']
  have hB_entry : ∀ u v, B (blockSplitEquiv hk u) (blockSplitEquiv hk v) =
      Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin (n - k)) ℤ) 0 0 u v := fun u v ↦
    congrFun (congrFun hblkB u) v
  have hA_entry : ∀ x y, A (τ (blockSplitEquiv hrk x)) (τ (blockSplitEquiv hrk y)) =
      Matrix.fromBlocks B₁ (0 : Matrix (Fin r) (Fin (k - r)) ℤ) 0 0 x y := fun x y ↦
    congrFun (congrFun hblkA x) y
  ext (i | i) (j | j)
  · simp [hσ, hB_entry, ψ, hA_entry]
  · cases htj : e_tail j with
    | inl j' => simp [hσ, hB_entry, ψ, htj, hA_entry]
    | inr j' => simp [hσ, hB_entry, ψ, htj]
  · cases hti : e_tail i with
    | inl i' => simp [hσ, hB_entry, ψ, hti, hA_entry]
    | inr i' => simp [hσ, hB_entry, ψ, hti]
  · cases hti : e_tail i with
    | inl i' =>
      cases htj : e_tail j with
      | inl j' => simp [hσ, hB_entry, ψ, hti, htj, hA_entry]
      | inr j' => simp [hσ, hB_entry, ψ, hti, htj]
    | inr i' =>
      cases htj : e_tail j with
      | inl j' => simp [hσ, hB_entry, ψ, hti, htj]
      | inr j' => simp [hσ, hB_entry, ψ, hti, htj]

private lemma isSignEquivalent_left_block {n k : ℕ} (hk : k ≤ n)
    {B : Matrix (Fin n) (Fin n) ℤ} {A : Matrix (Fin k) (Fin k) ℤ}
    {C : Matrix (Fin (n - k)) (Fin (n - k)) ℤ}
    (hsign : IsSignEquivalent B)
    (hblk : B.submatrix (blockSplitEquiv hk) (blockSplitEquiv hk) = Matrix.fromBlocks A 0 0 C)
    (hA0 : A ≠ 0) :
    IsSignEquivalent A ∧ C = 0 := by
  let e := blockSplitEquiv hk
  have heq : ∀ u : List (Fin k),
      (matrixMutateWord A u = A ∧ C = C) ∨ (matrixMutateWord A u = -A ∧ C = -C) := by
    intro u
    have hmem : matrixMutateWord B (u.map (e ∘ Sum.inl)) ∈ mutationEquivClass B := ⟨_, rfl⟩
    rw [hsign.2, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hsub := matrixMutateWord_submatrix e B (u.map Sum.inl)
    rw [List.map_map, hblk, matrixMutateWord_fromBlocks_inl] at hsub
    rcases hmem with h1 | h1
    · rw [h1, hblk, Matrix.fromBlocks_inj] at hsub
      exact Or.inl ⟨hsub.1.symm, rfl⟩
    · rw [h1, submatrix_neg_eq, hblk, fromBlocks_neg, Matrix.fromBlocks_inj] at hsub
      exact Or.inr ⟨hsub.1.symm, hsub.2.2.2.symm⟩
  have hneg_B : -B ∈ mutationEquivClass B := by rw [hsign.2]; simp
  obtain ⟨w, hw⟩ := hneg_B
  have hsubw := matrixMutateWord_submatrix e B (w.map e.symm)
  have hmap : (w.map e.symm).map e = w := by simp
  rw [hmap, hw, submatrix_neg_eq, hblk, fromBlocks_neg] at hsubw
  obtain ⟨w₁, w₂, hw_blk⟩ := exists_matrixMutateWord_fromBlocks A C (w.map e.symm)
  rw [hw_blk, Matrix.fromBlocks_inj] at hsubw
  have hw₁ : matrixMutateWord A w₁ = -A := hsubw.1.symm
  have hC0 : C = 0 := by
    rcases heq w₁ with ⟨hAA, _⟩ | ⟨_, hCC⟩
    · refine absurd ?_ hA0
      rw [hw₁] at hAA
      ext i j
      have := congrFun (congrFun hAA i) j
      simp only [Matrix.neg_apply] at this
      simp only [Matrix.zero_apply]
      omega
    · ext i j
      have := congrFun (congrFun hCC i) j
      simp only [Matrix.neg_apply] at this
      simp only [Matrix.zero_apply]
      omega
  refine ⟨⟨hA0, ?_⟩, hC0⟩
  ext A'
  simp only [mem_mutationEquivClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rcases heq u with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (rfl | rfl)
    · exact ⟨[], rfl⟩
    · exact ⟨w₁, hw₁⟩

/-- **Corollary 3.7**: Every sign-skew-symmetric sign-equivalent matrix is permutation-equivalent
to the direct sum of a single canonical matrix in `X_ise` and a (possibly empty) zero matrix. -/
theorem signEquivalent_permEquiv_fromBlocks :
    ∀ {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ},
      IsSignSkewSymmetric B → IsSignEquivalent B →
      ∃ (r : ℕ) (hr : r ≤ n) (σ : Equiv.Perm (Fin n)) (B₁ : Matrix (Fin r) (Fin r) ℤ),
        IsInXIse B₁ ∧
          (permAct σ B).submatrix (blockSplitEquiv hr) (blockSplitEquiv hr) =
            Matrix.fromBlocks B₁ 0 0 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hB hsign
    by_cases hirr : IsIrreducibleMatrix B
    · exact ⟨n, le_rfl, 1, B,
        isInXIse_of_isSignSkewSymmetric_of_isIrreducible_of_isSignEquivalent hB hirr hsign,
        by rw [permAct_one]; exact blockSplitEquiv_self_fromBlocks le_rfl B⟩
    · rw [isIrreducibleMatrix_def, not_not, hB.isReducibleMatrix_iff_fromBlocks] at hirr
      obtain ⟨k, hk, hk1, hkn, σ, A, C, hblk⟩ := hirr
      have hBσ : IsSignSkewSymmetric (permAct σ B) := hB.permAct σ
      have hsignσ : IsSignEquivalent (permAct σ B) :=
        (isSignEquivalent_permAct_iff σ B).mpr hsign
      have hA_ss : IsSignSkewSymmetric A := by
        have hsub := hBσ.submatrix (blockSplitEquiv hk)
        rw [hblk] at hsub
        exact ⟨fun i ↦ hsub.1 (Sum.inl i), fun i j ↦ hsub.2 (Sum.inl i) (Sum.inl j)⟩
      by_cases hA0 : A = 0
      · have hC0 : C ≠ 0 := fun hC ↦ hsignσ.1 (by
          ext i j
          have := congrFun (congrFun hblk ((blockSplitEquiv hk).symm i))
            ((blockSplitEquiv hk).symm j)
          simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, hA0, hC] at this
          rw [this]
          cases (blockSplitEquiv hk).symm i <;> cases (blockSplitEquiv hk).symm j <;> simp)
        rw [hA0] at hblk
        obtain ⟨τ, hblk'⟩ := fromBlocks_swap_left hk hblk
        rw [← permAct_mul] at hblk'
        have hsignτ : IsSignEquivalent (permAct (σ * τ) B) := by
          rw [permAct_mul]; exact (isSignEquivalent_permAct_iff τ _).mpr hsignσ
        have ⟨hsignC, _⟩ := isSignEquivalent_left_block (Nat.sub_le n k) hsignτ hblk' hC0
        have hC_ss : IsSignSkewSymmetric C := by
          have hsub := (hB.permAct (σ * τ)).submatrix (blockSplitEquiv (Nat.sub_le n k))
          rw [hblk'] at hsub
          exact ⟨fun i ↦ hsub.1 (Sum.inl i), fun i j ↦ hsub.2 (Sum.inl i) (Sum.inl j)⟩
        obtain ⟨r, hrk', τ', B₁, hX, hblkC⟩ := ih (n - k) (by omega) hC_ss hsignC
        obtain ⟨σ', hfinal⟩ := fromBlocks_merge_left (Nat.sub_le n k) hrk' τ' hblk' hblkC
        refine ⟨r, hrk'.trans (Nat.sub_le n k), σ * τ * σ', B₁, hX, ?_⟩
        rw [permAct_mul]
        exact hfinal
      · obtain ⟨hsignA, hC0⟩ := isSignEquivalent_left_block hk hsignσ hblk hA0
        rw [hC0] at hblk
        obtain ⟨r, hrk, τ, B₁, hX, hblkA⟩ := ih k (by omega) hA_ss hsignA
        obtain ⟨σ', hfinal⟩ := fromBlocks_merge_left hk hrk τ hblk hblkA
        refine ⟨r, hrk.trans hk, σ * σ', B₁, hX, ?_⟩
        rw [permAct_mul]
        exact hfinal

/-- **Corollary 3.7 (skew-symmetrizable form)**: Every skew-symmetrizable sign-equivalent
exchange matrix is permutation-equivalent to the direct sum of a single skew-symmetrizable
canonical matrix in `X_ise` and a (possibly empty) zero matrix. -/
theorem signEquivalent_permEquiv_fromBlocks_of_isSkewSymmetrizer {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} {s : Fin n → ℤ} (hs : B.IsSkewSymmetrizer s)
    (hsign : IsSignEquivalent B) :
    ∃ (r : ℕ) (hr : r ≤ n) (σ : Equiv.Perm (Fin n)) (B₁ : Matrix (Fin r) (Fin r) ℤ),
      IsInXIse B₁ ∧ (∃ s₁ : Fin r → ℤ, B₁.IsSkewSymmetrizer s₁) ∧
        (permAct σ B).submatrix (blockSplitEquiv hr) (blockSplitEquiv hr) =
          Matrix.fromBlocks B₁ 0 0 0 := by
  obtain ⟨r, hr, σ, B₁, hX, hblk⟩ :=
    signEquivalent_permEquiv_fromBlocks (toSignSkew hs) hsign
  exact ⟨r, hr, σ, B₁, hX, hX.exists_isSkewSymmetrizer, hblk⟩

end DirectSumDecomposition

end Papers.arxiv_2501_09435
