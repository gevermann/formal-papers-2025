module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith

/-!
# Tropical Matrix Semigroups, Principal Solutions, and Knapsack Problems

This module formalizes the tropical matrix semigroups $\mathcal{M}_{\max,+}^k$ and
$\mathcal{M}_{\max,\times}^k$, the knapsack/subset-sum/discrete-logarithm problem definitions from
Section 1, Lemma 1 on principal solutions of one-sided tropical linear systems from Section 2,
and Remarks 1–2 on tropical matrix powers from Buchinskiy, Kotov, and Treier, *On tropical
knapsack-type problems* (`arXiv:2503.09983`), under standard Lean axioms.

## Main declarations

- **Tropical matrix semirings and semigroups**:
  `MaxPlusMat`, `MaxTimesMat`, `addMaxPlus`, `mulMaxPlus`, `addMaxTimes`, `mulMaxTimes`,
  `powMaxPlus`, `powMaxTimes`, `leMaxPlus`, `leMaxTimes`, `maxEntryMaxPlus`, `maxEntryMaxTimes`,
  semiring laws, non-existence of one-sided and two-sided identity matrices for `2 ≤ k`,
  and tropical power growth bounds (`le_two_mul_maxEntry_of_powMaxPlus_le`,
  `two_pow_le_maxEntry_of_powMaxTimes_le`, `le_two_mul_maxEntry_of_powMaxTimes_le`).
- **Knapsack, subset-sum, and discrete logarithm problems**:
  `TropInst`, `evalSubprod`, `semigroupSSP`, `semigroupKP`, `sspMaxPlus`, `kpMaxPlus`,
  `sspMaxTimes`, `kpMaxTimes`, classical and nonempty-semigroup scalar languages (`natAddSSP`,
  `natAddKP`, `pnatMulSSP`, `pnatMulKP`), optimization specifications (`IsZeroOneKnapsackOpt`,
  `IsSubsetSumOpt`, `IsUnboundedKnapsackOpt`), group problems (`groupSSP`, `groupKP`), and
  tropical discrete logarithm predicates.
- **One-sided tropical linear equations and principal solution**:
  `linSolMaxPlus`, `linSolMaxTimes`, `factorPairsMaxTimes`, `principalSolMaxPlus`,
  `activeMaxPlus`, `principalSolMaxTimes`, `activeMaxTimes`,
  `mem_linSolMaxPlus_iff_principal`, and `mem_linSolMaxTimes_iff_principal`.

## Source correspondence

- Section 1 (`\label{P1}`–`\label{TropicalSubsetSum}`, lines 81–189).
- Section 2 (`\label{MatLinEq}`, lines 191–263).
- Section 3 (`\label{Remark1}`, lines 385–396).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

/-! ### Section 1: Tropical Matrix Semigroups $\mathcal{M}_{\max,+}^k$ & Max-Times Matrices -/

/-- Square $k \times k$ matrices with non-negative integer entries ($\mathcal{M}_{\max,+}^k$). -/
abbrev MaxPlusMat (k : ℕ) : Type := Matrix (Fin k) (Fin k) ℕ

/-- Square $k \times k$ matrices with positive integer entries ($\mathcal{M}_{\max,\times}^k$). -/
abbrev MaxTimesMat (k : ℕ) : Type := Matrix (Fin k) (Fin k) ℕ+

/-- Entrywise tropical (`max`) addition on `MaxPlusMat k`. -/
def addMaxPlus {k : ℕ} (A B : MaxPlusMat k) : MaxPlusMat k :=
  fun i j ↦ max (A i j) (B i j)

lemma addMaxPlus_def {k : ℕ} (A B : MaxPlusMat k) :
    addMaxPlus A B = fun i j ↦ max (A i j) (B i j) := rfl

@[simp, grind =]
lemma addMaxPlus_apply {k : ℕ} (A B : MaxPlusMat k) (i j : Fin k) :
    addMaxPlus A B i j = max (A i j) (B i j) := rfl

/-- Tropical max-plus matrix multiplication $(A \otimes B)_{ij} = \max_l (a_{il} + b_{lj})$. -/
def mulMaxPlus {k : ℕ} [NeZero k] (A B : MaxPlusMat k) : MaxPlusMat k :=
  fun i j ↦ Finset.univ.sup' Finset.univ_nonempty fun l ↦ A i l + B l j

lemma mulMaxPlus_def {k : ℕ} [NeZero k] (A B : MaxPlusMat k) :
    mulMaxPlus A B = fun i j ↦ Finset.univ.sup' Finset.univ_nonempty fun l ↦ A i l + B l j := rfl

@[simp, grind =]
lemma mulMaxPlus_apply {k : ℕ} [NeZero k] (A B : MaxPlusMat k) (i j : Fin k) :
    mulMaxPlus A B i j = Finset.univ.sup' Finset.univ_nonempty fun l ↦ A i l + B l j := rfl

/-- Entrywise tropical (`max`) addition on `MaxTimesMat k`. -/
def addMaxTimes {k : ℕ} (A B : MaxTimesMat k) : MaxTimesMat k :=
  fun i j ↦ max (A i j) (B i j)

lemma addMaxTimes_def {k : ℕ} (A B : MaxTimesMat k) :
    addMaxTimes A B = fun i j ↦ max (A i j) (B i j) := rfl

@[simp, grind =]
lemma addMaxTimes_apply {k : ℕ} (A B : MaxTimesMat k) (i j : Fin k) :
    addMaxTimes A B i j = max (A i j) (B i j) := rfl

/-- Tropical max-times matrix multiplication $(A \otimes B)_{ij} = \max_l (a_{il} \cdot b_{lj})$. -/
def mulMaxTimes {k : ℕ} [NeZero k] (A B : MaxTimesMat k) : MaxTimesMat k :=
  fun i j ↦ Finset.univ.sup' Finset.univ_nonempty fun l ↦ A i l * B l j

lemma mulMaxTimes_def {k : ℕ} [NeZero k] (A B : MaxTimesMat k) :
    mulMaxTimes A B = fun i j ↦ Finset.univ.sup' Finset.univ_nonempty fun l ↦ A i l * B l j := rfl

@[simp, grind =]
lemma mulMaxTimes_apply {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) :
    mulMaxTimes A B i j = Finset.univ.sup' Finset.univ_nonempty fun l ↦ A i l * B l j := rfl

@[grind =]
lemma coe_addMaxTimes_apply {k : ℕ} (A B : MaxTimesMat k) (i j : Fin k) :
    ((addMaxTimes A B i j : ℕ+) : ℕ) = max (A i j : ℕ) (B i j : ℕ) := rfl

@[grind =]
lemma coe_mulMaxTimes_apply {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) :
    ((mulMaxTimes A B i j : ℕ+) : ℕ) =
      Finset.univ.sup' Finset.univ_nonempty fun l ↦ (A i l : ℕ) * (B l j : ℕ) := by
  apply le_antisymm
  · obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin k ↦ A i l * B l j)
    rw [mulMaxTimes_apply, hl, PNat.mul_coe]
    exact Finset.le_sup' (fun l : Fin k ↦ (A i l : ℕ) * (B l j : ℕ)) (Finset.mem_univ l)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    change ((A i l * B l j : ℕ+) : ℕ) ≤ (mulMaxTimes A B i j : ℕ)
    rw [PNat.coe_le_coe, mulMaxTimes_apply]
    exact Finset.le_sup' (fun l' : Fin k ↦ A i l' * B l' j) (Finset.mem_univ l)

/-- Commutativity of tropical matrix addition on `MaxPlusMat k`. -/
theorem addMaxPlus_comm {k : ℕ} (A B : MaxPlusMat k) : addMaxPlus A B = addMaxPlus B A := by
  ext i j; simp [max_comm]

/-- Associativity of tropical matrix addition on `MaxPlusMat k`. -/
theorem addMaxPlus_assoc {k : ℕ} (A B C : MaxPlusMat k) :
    addMaxPlus (addMaxPlus A B) C = addMaxPlus A (addMaxPlus B C) := by
  ext i j; simp [max_assoc]

/-- Idempotence of tropical matrix addition on `MaxPlusMat k`. -/
@[simp, grind =]
theorem addMaxPlus_idem {k : ℕ} (A : MaxPlusMat k) : addMaxPlus A A = A := by
  ext i j; simp

/-- Associativity of tropical max-plus matrix multiplication. -/
theorem mulMaxPlus_assoc {k : ℕ} [NeZero k] (A B C : MaxPlusMat k) :
    mulMaxPlus (mulMaxPlus A B) C = mulMaxPlus A (mulMaxPlus B C) := by
  ext i j; apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ ?_
    obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin k ↦ A i l + B l m)
    change (Finset.univ.sup' Finset.univ_nonempty fun l' ↦ A i l' + B l' m) + C m j ≤
      mulMaxPlus A (mulMaxPlus B C) i j
    rw [hl, add_assoc]
    calc A i l + (B l m + C m j)
      _ ≤ A i l + mulMaxPlus B C l j :=
        Nat.add_le_add_left
          (Finset.le_sup' (fun m' : Fin k ↦ B l m' + C m' j) (Finset.mem_univ m)) _
      _ ≤ mulMaxPlus A (mulMaxPlus B C) i j :=
        Finset.le_sup' (fun l' : Fin k ↦ A i l' + mulMaxPlus B C l' j) (Finset.mem_univ l)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun m : Fin k ↦ B l m + C m j)
    change A i l + (Finset.univ.sup' Finset.univ_nonempty fun m' ↦ B l m' + C m' j) ≤
      mulMaxPlus (mulMaxPlus A B) C i j
    rw [hm, ← add_assoc]
    calc (A i l + B l m) + C m j
      _ ≤ mulMaxPlus A B i m + C m j :=
        Nat.add_le_add_right
          (Finset.le_sup' (fun l' : Fin k ↦ A i l' + B l' m) (Finset.mem_univ l)) _
      _ ≤ mulMaxPlus (mulMaxPlus A B) C i j :=
        Finset.le_sup' (fun m' : Fin k ↦ mulMaxPlus A B i m' + C m' j) (Finset.mem_univ m)

/-- Left distributivity of `mulMaxPlus` over `addMaxPlus`. -/
theorem mulMaxPlus_addMaxPlus {k : ℕ} [NeZero k] (A B C : MaxPlusMat k) :
    mulMaxPlus A (addMaxPlus B C) = addMaxPlus (mulMaxPlus A B) (mulMaxPlus A C) := by
  ext i j; apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    simp only [addMaxPlus_apply]
    rcases le_total (B l j) (C l j) with h | h
    · rw [max_eq_right h]
      exact le_max_of_le_right
        (Finset.le_sup' (fun l' : Fin k ↦ A i l' + C l' j) (Finset.mem_univ l))
    · rw [max_eq_left h]
      exact le_max_of_le_left
        (Finset.le_sup' (fun l' : Fin k ↦ A i l' + B l' j) (Finset.mem_univ l))
  · simp only [addMaxPlus_apply, max_le_iff]
    exact ⟨Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
        (Nat.add_le_add_left (le_max_left _ _) _).trans
          (Finset.le_sup' (fun l' : Fin k ↦ A i l' + addMaxPlus B C l' j) (Finset.mem_univ l)),
      Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
        (Nat.add_le_add_left (le_max_right _ _) _).trans
          (Finset.le_sup' (fun l' : Fin k ↦ A i l' + addMaxPlus B C l' j) (Finset.mem_univ l))⟩

/-- Right distributivity of `mulMaxPlus` over `addMaxPlus`. -/
theorem addMaxPlus_mulMaxPlus {k : ℕ} [NeZero k] (A B C : MaxPlusMat k) :
    mulMaxPlus (addMaxPlus A B) C = addMaxPlus (mulMaxPlus A C) (mulMaxPlus B C) := by
  ext i j; apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    simp only [addMaxPlus_apply]
    rcases le_total (A i l) (B i l) with h | h
    · rw [max_eq_right h]
      exact le_max_of_le_right
        (Finset.le_sup' (fun l' : Fin k ↦ B i l' + C l' j) (Finset.mem_univ l))
    · rw [max_eq_left h]
      exact le_max_of_le_left
        (Finset.le_sup' (fun l' : Fin k ↦ A i l' + C l' j) (Finset.mem_univ l))
  · simp only [addMaxPlus_apply, max_le_iff]
    exact ⟨Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
        (Nat.add_le_add_right (le_max_left _ _) _).trans
          (Finset.le_sup' (fun l' : Fin k ↦ addMaxPlus A B i l' + C l' j) (Finset.mem_univ l)),
      Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
        (Nat.add_le_add_right (le_max_right _ _) _).trans
          (Finset.le_sup' (fun l' : Fin k ↦ addMaxPlus A B i l' + C l' j) (Finset.mem_univ l))⟩

/-- Commutativity of tropical matrix addition on `MaxTimesMat k`. -/
theorem addMaxTimes_comm {k : ℕ} (A B : MaxTimesMat k) : addMaxTimes A B = addMaxTimes B A := by
  ext i j; simp [max_comm]

/-- Associativity of tropical matrix addition on `MaxTimesMat k`. -/
theorem addMaxTimes_assoc {k : ℕ} (A B C : MaxTimesMat k) :
    addMaxTimes (addMaxTimes A B) C = addMaxTimes A (addMaxTimes B C) := by
  ext i j; simp [max_assoc]

/-- Idempotence of tropical matrix addition on `MaxTimesMat k`. -/
@[simp, grind =]
theorem addMaxTimes_idem {k : ℕ} (A : MaxTimesMat k) : addMaxTimes A A = A := by
  ext i j; simp

/-- Associativity of tropical max-times matrix multiplication. -/
theorem mulMaxTimes_assoc {k : ℕ} [NeZero k] (A B C : MaxTimesMat k) :
    mulMaxTimes (mulMaxTimes A B) C = mulMaxTimes A (mulMaxTimes B C) := by
  ext i j; apply PNat.eq; apply le_antisymm
  · rw [coe_mulMaxTimes_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ ?_
    obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin k ↦ (A i l : ℕ) * (B l m : ℕ))
    have hm1 : (mulMaxTimes A B i m : ℕ) = (A i l : ℕ) * (B l m : ℕ) := by
      rw [coe_mulMaxTimes_apply, hl]
    rw [hm1, mul_assoc]
    have hbc : (B l m : ℕ) * (C m j : ℕ) ≤ (mulMaxTimes B C l j : ℕ) := by
      rw [coe_mulMaxTimes_apply B C l j]
      exact Finset.le_sup' (fun m' : Fin k ↦ (B l m' : ℕ) * (C m' j : ℕ)) (Finset.mem_univ m)
    have houter : (A i l : ℕ) * (mulMaxTimes B C l j : ℕ) ≤
        (mulMaxTimes A (mulMaxTimes B C) i j : ℕ) := by
      rw [coe_mulMaxTimes_apply A (mulMaxTimes B C) i j]
      exact Finset.le_sup' (fun l' : Fin k ↦ (A i l' : ℕ) * (mulMaxTimes B C l' j : ℕ))
        (Finset.mem_univ l)
    exact (Nat.mul_le_mul_left _ hbc).trans houter
  · rw [coe_mulMaxTimes_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun m : Fin k ↦ (B l m : ℕ) * (C m j : ℕ))
    have hl1 : (mulMaxTimes B C l j : ℕ) = (B l m : ℕ) * (C m j : ℕ) := by
      rw [coe_mulMaxTimes_apply, hm]
    rw [hl1, ← mul_assoc]
    have hab : (A i l : ℕ) * (B l m : ℕ) ≤ (mulMaxTimes A B i m : ℕ) := by
      rw [coe_mulMaxTimes_apply A B i m]
      exact Finset.le_sup' (fun l' : Fin k ↦ (A i l' : ℕ) * (B l' m : ℕ)) (Finset.mem_univ l)
    have houter : (mulMaxTimes A B i m : ℕ) * (C m j : ℕ) ≤
        (mulMaxTimes (mulMaxTimes A B) C i j : ℕ) := by
      rw [coe_mulMaxTimes_apply (mulMaxTimes A B) C i j]
      exact Finset.le_sup' (fun m' : Fin k ↦ (mulMaxTimes A B i m' : ℕ) * (C m' j : ℕ))
        (Finset.mem_univ m)
    exact (Nat.mul_le_mul_right _ hab).trans houter

/-- Left distributivity of `mulMaxTimes` over `addMaxTimes`. -/
theorem mulMaxTimes_addMaxTimes {k : ℕ} [NeZero k] (A B C : MaxTimesMat k) :
    mulMaxTimes A (addMaxTimes B C) = addMaxTimes (mulMaxTimes A B) (mulMaxTimes A C) := by
  ext i j; apply PNat.eq
  simp only [coe_mulMaxTimes_apply, coe_addMaxTimes_apply]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    rcases le_total (B l j : ℕ) (C l j : ℕ) with h | h
    · rw [max_eq_right h]
      exact le_max_of_le_right
        (Finset.le_sup' (fun l' : Fin k ↦ (A i l' : ℕ) * (C l' j : ℕ)) (Finset.mem_univ l))
    · rw [max_eq_left h]
      exact le_max_of_le_left
        (Finset.le_sup' (fun l' : Fin k ↦ (A i l' : ℕ) * (B l' j : ℕ)) (Finset.mem_univ l))
  · rw [max_le_iff]
    exact ⟨Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
        (Nat.mul_le_mul_left _ (le_max_left _ _)).trans
          (Finset.le_sup' (fun l' : Fin k ↦ (A i l' : ℕ) * max (B l' j : ℕ) (C l' j : ℕ))
            (Finset.mem_univ l)),
      Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
        (Nat.mul_le_mul_left _ (le_max_right _ _)).trans
          (Finset.le_sup' (fun l' : Fin k ↦ (A i l' : ℕ) * max (B l' j : ℕ) (C l' j : ℕ))
            (Finset.mem_univ l))⟩

/-- Right distributivity of `mulMaxTimes` over `addMaxTimes`. -/
theorem addMaxTimes_mulMaxTimes {k : ℕ} [NeZero k] (A B C : MaxTimesMat k) :
    mulMaxTimes (addMaxTimes A B) C = addMaxTimes (mulMaxTimes A C) (mulMaxTimes B C) := by
  ext i j; apply PNat.eq
  simp only [coe_mulMaxTimes_apply, coe_addMaxTimes_apply]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    rcases le_total (A i l : ℕ) (B i l : ℕ) with h | h
    · rw [max_eq_right h]
      exact le_max_of_le_right
        (Finset.le_sup' (fun l' : Fin k ↦ (B i l' : ℕ) * (C l' j : ℕ)) (Finset.mem_univ l))
    · rw [max_eq_left h]
      exact le_max_of_le_left
        (Finset.le_sup' (fun l' : Fin k ↦ (A i l' : ℕ) * (C l' j : ℕ)) (Finset.mem_univ l))
  · rw [max_le_iff]
    exact ⟨Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
        (Nat.mul_le_mul_right _ (le_max_left _ _)).trans
          (Finset.le_sup' (fun l' : Fin k ↦ max (A i l' : ℕ) (B i l' : ℕ) * (C l' j : ℕ))
            (Finset.mem_univ l)),
      Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
        (Nat.mul_le_mul_right _ (le_max_right _ _)).trans
          (Finset.le_sup' (fun l' : Fin k ↦ max (A i l' : ℕ) (B i l' : ℕ) * (C l' j : ℕ))
            (Finset.mem_univ l))⟩

/-- For `2 ≤ k`, `MaxPlusMat k` has no left identity matrix under `mulMaxPlus`. -/
theorem not_exists_left_id_mulMaxPlus {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ¬ ∃ E : MaxPlusMat k, ∀ A : MaxPlusMat k, mulMaxPlus E A = A := by
  rintro ⟨E, hE⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by intro h; exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
  let A : MaxPlusMat k := fun l _ ↦ if l = i₁ then 1 else 0
  have hEq := congrFun (congrFun (hE A) i₀) i₀
  have hle : E i₀ i₁ + A i₁ i₀ ≤ mulMaxPlus E A i₀ i₀ :=
    Finset.le_sup' (fun l : Fin k ↦ E i₀ l + A l i₀) (Finset.mem_univ i₁)
  rw [hEq] at hle
  simp only [A, ↓reduceIte, hne.symm] at hle
  omega

/-- For `2 ≤ k`, `MaxPlusMat k` has no right identity matrix under `mulMaxPlus`. -/
theorem not_exists_right_id_mulMaxPlus {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ¬ ∃ E : MaxPlusMat k, ∀ A : MaxPlusMat k, mulMaxPlus A E = A := by
  rintro ⟨E, hE⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by intro h; exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
  let A : MaxPlusMat k := fun _ l ↦ if l = i₁ then 1 else 0
  have hEq := congrFun (congrFun (hE A) i₀) i₀
  have hle : A i₀ i₁ + E i₁ i₀ ≤ mulMaxPlus A E i₀ i₀ :=
    Finset.le_sup' (fun l : Fin k ↦ A i₀ l + E l i₀) (Finset.mem_univ i₁)
  rw [hEq] at hle
  simp only [A, ↓reduceIte, hne.symm] at hle
  omega

/-- For `2 ≤ k`, `MaxPlusMat k` has no two-sided identity matrix under `mulMaxPlus`. -/
theorem not_exists_id_mulMaxPlus {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ¬ ∃ E : MaxPlusMat k, ∀ A : MaxPlusMat k, mulMaxPlus E A = A ∧ mulMaxPlus A E = A := by
  rintro ⟨E, hE⟩
  exact not_exists_left_id_mulMaxPlus hk ⟨E, fun A ↦ (hE A).1⟩

/-- For `2 ≤ k`, `MaxTimesMat k` has no left identity matrix under `mulMaxTimes`. -/
theorem not_exists_left_id_mulMaxTimes {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ¬ ∃ E : MaxTimesMat k, ∀ A : MaxTimesMat k, mulMaxTimes E A = A := by
  rintro ⟨E, hE⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by intro h; exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
  let A : MaxTimesMat k := fun l _ ↦ if l = i₁ then ⟨2, by decide⟩ else 1
  have hEq := congrArg PNat.val (congrFun (congrFun (hE A) i₀) i₀)
  have hle : (E i₀ i₁ : ℕ) * (A i₁ i₀ : ℕ) ≤ (mulMaxTimes E A i₀ i₀ : ℕ) := by
    rw [coe_mulMaxTimes_apply]
    exact Finset.le_sup' (fun l : Fin k ↦ (E i₀ l : ℕ) * (A l i₀ : ℕ)) (Finset.mem_univ i₁)
  rw [hEq] at hle
  have hpos : 1 ≤ (E i₀ i₁ : ℕ) := (E i₀ i₁).2
  simp only [A, ↓reduceIte, hne.symm, PNat.mk_coe, PNat.one_coe] at hle
  omega

/-- For `2 ≤ k`, `MaxTimesMat k` has no right identity matrix under `mulMaxTimes`. -/
theorem not_exists_right_id_mulMaxTimes {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ¬ ∃ E : MaxTimesMat k, ∀ A : MaxTimesMat k, mulMaxTimes A E = A := by
  rintro ⟨E, hE⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by intro h; exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
  let A : MaxTimesMat k := fun _ l ↦ if l = i₁ then ⟨2, by decide⟩ else 1
  have hEq := congrArg PNat.val (congrFun (congrFun (hE A) i₀) i₀)
  have hle : (A i₀ i₁ : ℕ) * (E i₁ i₀ : ℕ) ≤ (mulMaxTimes A E i₀ i₀ : ℕ) := by
    rw [coe_mulMaxTimes_apply]
    exact Finset.le_sup' (fun l : Fin k ↦ (A i₀ l : ℕ) * (E l i₀ : ℕ)) (Finset.mem_univ i₁)
  rw [hEq] at hle
  have hpos : 1 ≤ (E i₁ i₀ : ℕ) := (E i₁ i₀).2
  simp only [A, ↓reduceIte, hne.symm, PNat.mk_coe, PNat.one_coe] at hle
  omega

/-- For `2 ≤ k`, `MaxTimesMat k` has no two-sided identity matrix under `mulMaxTimes`. -/
theorem not_exists_id_mulMaxTimes {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    ¬ ∃ E : MaxTimesMat k, ∀ A : MaxTimesMat k, mulMaxTimes E A = A ∧ mulMaxTimes A E = A := by
  rintro ⟨E, hE⟩
  exact not_exists_left_id_mulMaxTimes hk ⟨E, fun A ↦ (hE A).1⟩

/-- Positive tropical matrix powers $A^{\otimes x}$ on `MaxPlusMat k` for `1 ≤ x` (with the
totalized convention `powMaxPlus A 0 = A` since $\mathcal{M}_{\max,+}^k$ has no identity). -/
def powMaxPlus {k : ℕ} [NeZero k] (A : MaxPlusMat k) : ℕ → MaxPlusMat k
  | 0 => A
  | 1 => A
  | x + 2 => mulMaxPlus (powMaxPlus A (x + 1)) A

lemma powMaxPlus_def {k : ℕ} [NeZero k] (A : MaxPlusMat k) (x : ℕ) :
    powMaxPlus A x =
      match x with
      | 0 => A
      | 1 => A
      | y + 2 => mulMaxPlus (powMaxPlus A (y + 1)) A := by
  cases x with
  | zero => rfl
  | succ y => cases y <;> rfl

@[simp, grind =]
lemma powMaxPlus_zero {k : ℕ} [NeZero k] (A : MaxPlusMat k) : powMaxPlus A 0 = A := rfl

@[simp, grind =]
lemma powMaxPlus_one {k : ℕ} [NeZero k] (A : MaxPlusMat k) : powMaxPlus A 1 = A := rfl

@[simp, grind =]
lemma powMaxPlus_add_two {k : ℕ} [NeZero k] (A : MaxPlusMat k) (x : ℕ) :
    powMaxPlus A (x + 2) = mulMaxPlus (powMaxPlus A (x + 1)) A := rfl

theorem powMaxPlus_succ {k : ℕ} [NeZero k] (A : MaxPlusMat k) {x : ℕ} (hx : 1 ≤ x) :
    powMaxPlus A (x + 1) = mulMaxPlus (powMaxPlus A x) A := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  rfl

theorem mulMaxPlus_powMaxPlus_comm {k : ℕ} [NeZero k] (A : MaxPlusMat k) {x : ℕ} (hx : 1 ≤ x) :
    mulMaxPlus A (powMaxPlus A x) = mulMaxPlus (powMaxPlus A x) A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hx
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show d + 1 + 1 = d + 2 by omega, powMaxPlus_add_two, ← mulMaxPlus_assoc, ih (by omega)]

/-- Homomorphism law $A^{\otimes (x + y)} = A^{\otimes x} \otimes A^{\otimes y}$ for `1 ≤ x` and
`1 ≤ y` in `MaxPlusMat k`. -/
theorem powMaxPlus_add {k : ℕ} [NeZero k] (A : MaxPlusMat k) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    powMaxPlus A (x + y) = mulMaxPlus (powMaxPlus A x) (powMaxPlus A y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hy
  induction d with
  | zero => simp [powMaxPlus_succ A hx]
  | succ d ih =>
    rw [show x + (d + 1 + 1) = (x + (d + 1)) + 1 by omega,
      powMaxPlus_succ A (by omega), ih (by omega), mulMaxPlus_assoc,
      ← powMaxPlus_succ A (by omega)]

/-- Positive tropical matrix powers $A^{\otimes x}$ on `MaxTimesMat k` for `1 ≤ x` (with the
totalized convention `powMaxTimes A 0 = A` since $\mathcal{M}_{\max,\times}^k$ has no identity). -/
def powMaxTimes {k : ℕ} [NeZero k] (A : MaxTimesMat k) : ℕ → MaxTimesMat k
  | 0 => A
  | 1 => A
  | x + 2 => mulMaxTimes (powMaxTimes A (x + 1)) A

lemma powMaxTimes_def {k : ℕ} [NeZero k] (A : MaxTimesMat k) (x : ℕ) :
    powMaxTimes A x =
      match x with
      | 0 => A
      | 1 => A
      | y + 2 => mulMaxTimes (powMaxTimes A (y + 1)) A := by
  cases x with
  | zero => rfl
  | succ y => cases y <;> rfl

@[simp, grind =]
lemma powMaxTimes_zero {k : ℕ} [NeZero k] (A : MaxTimesMat k) : powMaxTimes A 0 = A := rfl

@[simp, grind =]
lemma powMaxTimes_one {k : ℕ} [NeZero k] (A : MaxTimesMat k) : powMaxTimes A 1 = A := rfl

@[simp, grind =]
lemma powMaxTimes_add_two {k : ℕ} [NeZero k] (A : MaxTimesMat k) (x : ℕ) :
    powMaxTimes A (x + 2) = mulMaxTimes (powMaxTimes A (x + 1)) A := rfl

theorem powMaxTimes_succ {k : ℕ} [NeZero k] (A : MaxTimesMat k) {x : ℕ} (hx : 1 ≤ x) :
    powMaxTimes A (x + 1) = mulMaxTimes (powMaxTimes A x) A := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hx
  rfl

theorem mulMaxTimes_powMaxTimes_comm {k : ℕ} [NeZero k] (A : MaxTimesMat k) {x : ℕ} (hx : 1 ≤ x) :
    mulMaxTimes A (powMaxTimes A x) = mulMaxTimes (powMaxTimes A x) A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hx
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show d + 1 + 1 = d + 2 by omega, powMaxTimes_add_two, ← mulMaxTimes_assoc, ih (by omega)]

/-- Homomorphism law $A^{\otimes (x + y)} = A^{\otimes x} \otimes A^{\otimes y}$ for `1 ≤ x` and
`1 ≤ y` in `MaxTimesMat k`. -/
theorem powMaxTimes_add {k : ℕ} [NeZero k] (A : MaxTimesMat k) {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    powMaxTimes A (x + y) = mulMaxTimes (powMaxTimes A x) (powMaxTimes A y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hy
  induction d with
  | zero => simp [powMaxTimes_succ A hx]
  | succ d ih =>
    rw [show x + (d + 1 + 1) = (x + (d + 1)) + 1 by omega,
      powMaxTimes_succ A (by omega), ih (by omega), mulMaxTimes_assoc,
      ← powMaxTimes_succ A (by omega)]

/-- Entrywise partial order $A \le B \iff \forall i, j,\, a_{ij} \le b_{ij}$ on `MaxPlusMat k`. -/
def leMaxPlus {k : ℕ} (A B : MaxPlusMat k) : Prop :=
  ∀ i j : Fin k, A i j ≤ B i j

lemma leMaxPlus_def {k : ℕ} (A B : MaxPlusMat k) :
    leMaxPlus A B = ∀ i j : Fin k, A i j ≤ B i j := rfl

@[simp, grind =]
lemma leMaxPlus_iff {k : ℕ} {A B : MaxPlusMat k} :
    leMaxPlus A B ↔ ∀ i j : Fin k, A i j ≤ B i j := Iff.rfl

/-- Entrywise partial order $A \le B \iff \forall i, j,\, a_{ij} \le b_{ij}$ on `MaxTimesMat k`. -/
def leMaxTimes {k : ℕ} (A B : MaxTimesMat k) : Prop :=
  ∀ i j : Fin k, A i j ≤ B i j

lemma leMaxTimes_def {k : ℕ} (A B : MaxTimesMat k) :
    leMaxTimes A B = ∀ i j : Fin k, A i j ≤ B i j := rfl

@[simp, grind =]
lemma leMaxTimes_iff {k : ℕ} {A B : MaxTimesMat k} :
    leMaxTimes A B ↔ ∀ i j : Fin k, A i j ≤ B i j := Iff.rfl

theorem mulMaxPlus_mono {k : ℕ} [NeZero k] {A₁ A₂ B₁ B₂ : MaxPlusMat k}
    (hA : leMaxPlus A₁ A₂) (hB : leMaxPlus B₁ B₂) :
    leMaxPlus (mulMaxPlus A₁ B₁) (mulMaxPlus A₂ B₂) := fun i j ↦
  Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
    (Nat.add_le_add (hA i l) (hB l j)).trans
      (Finset.le_sup' (fun l' : Fin k ↦ A₂ i l' + B₂ l' j) (Finset.mem_univ l))

theorem mulMaxTimes_mono {k : ℕ} [NeZero k] {A₁ A₂ B₁ B₂ : MaxTimesMat k}
    (hA : leMaxTimes A₁ A₂) (hB : leMaxTimes B₁ B₂) :
    leMaxTimes (mulMaxTimes A₁ B₁) (mulMaxTimes A₂ B₂) := fun i j ↦ by
  rw [← PNat.coe_le_coe, coe_mulMaxTimes_apply, coe_mulMaxTimes_apply]
  exact Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦
    (Nat.mul_le_mul ((PNat.coe_le_coe _ _).mpr (hA i l))
      ((PNat.coe_le_coe _ _).mpr (hB l j))).trans
      (Finset.le_sup' (fun l' : Fin k ↦ (A₂ i l' : ℕ) * (B₂ l' j : ℕ)) (Finset.mem_univ l))

/-- Maximum entry $\max_{i,j} a_{ij}$ of a matrix `A : MaxPlusMat k`. -/
def maxEntryMaxPlus {k : ℕ} [NeZero k] (A : MaxPlusMat k) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ A i j

lemma maxEntryMaxPlus_def {k : ℕ} [NeZero k] (A : MaxPlusMat k) :
    maxEntryMaxPlus A =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ A i j := rfl

theorem entry_le_maxEntryMaxPlus {k : ℕ} [NeZero k] (A : MaxPlusMat k) (i j : Fin k) :
    A i j ≤ maxEntryMaxPlus A :=
  (Finset.le_sup' (fun j' : Fin k ↦ A i j') (Finset.mem_univ j)).trans
    (Finset.le_sup' (fun i' : Fin k ↦ Finset.univ.sup' Finset.univ_nonempty fun j' ↦ A i' j')
      (Finset.mem_univ i))

@[simp, grind =]
theorem maxEntryMaxPlus_le_iff {k : ℕ} [NeZero k] (A : MaxPlusMat k) (m : ℕ) :
    maxEntryMaxPlus A ≤ m ↔ ∀ i j : Fin k, A i j ≤ m :=
  ⟨fun h i j ↦ (entry_le_maxEntryMaxPlus A i j).trans h,
   fun h ↦ Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
     Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ h i j⟩

/-- Maximum entry $\max_{i,j} a_{ij}$ (as a natural number) of a matrix `A : MaxTimesMat k`. -/
def maxEntryMaxTimes {k : ℕ} [NeZero k] (A : MaxTimesMat k) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ (A i j : ℕ)

lemma maxEntryMaxTimes_def {k : ℕ} [NeZero k] (A : MaxTimesMat k) :
    maxEntryMaxTimes A =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (A i j : ℕ) := rfl

theorem entry_le_maxEntryMaxTimes {k : ℕ} [NeZero k] (A : MaxTimesMat k) (i j : Fin k) :
    (A i j : ℕ) ≤ maxEntryMaxTimes A :=
  (Finset.le_sup' (fun j' : Fin k ↦ (A i j' : ℕ)) (Finset.mem_univ j)).trans
    (Finset.le_sup'
      (fun i' : Fin k ↦ Finset.univ.sup' Finset.univ_nonempty fun j' ↦ (A i' j' : ℕ))
      (Finset.mem_univ i))

theorem one_le_maxEntryMaxTimes {k : ℕ} [NeZero k] (A : MaxTimesMat k) :
    1 ≤ maxEntryMaxTimes A := by
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  exact le_trans (A i₀ i₀).2 (entry_le_maxEntryMaxTimes A i₀ i₀)

@[simp, grind =]
theorem maxEntryMaxTimes_le_iff {k : ℕ} [NeZero k] (A : MaxTimesMat k) (m : ℕ) :
    maxEntryMaxTimes A ≤ m ↔ ∀ i j : Fin k, (A i j : ℕ) ≤ m :=
  ⟨fun h i j ↦ (entry_le_maxEntryMaxTimes A i j).trans h,
   fun h ↦ Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
     Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ h i j⟩

/-- Left entrywise growth $(A \otimes B)_{ij} \ge a_{ij}$ in `MaxPlusMat k`. -/
theorem entry_le_mulMaxPlus_left {k : ℕ} [NeZero k] (A B : MaxPlusMat k) (i j : Fin k) :
    A i j ≤ mulMaxPlus A B i j :=
  (Nat.le_add_right (A i j) (B j j)).trans
    (Finset.le_sup' (fun l : Fin k ↦ A i l + B l j) (Finset.mem_univ j))

/-- Right entrywise growth $(A \otimes B)_{ij} \ge b_{ij}$ in `MaxPlusMat k`. -/
theorem entry_le_mulMaxPlus_right {k : ℕ} [NeZero k] (A B : MaxPlusMat k) (i j : Fin k) :
    B i j ≤ mulMaxPlus A B i j :=
  (Nat.le_add_left (B i j) (A i i)).trans
    (Finset.le_sup' (fun l : Fin k ↦ A i l + B l j) (Finset.mem_univ i))

/-- Monotonicity of positive tropical matrix powers $A^{\otimes x} \le A^{\otimes y}$ for
`1 ≤ x ≤ y` in `MaxPlusMat k`. -/
theorem powMaxPlus_mono {k : ℕ} [NeZero k] (A : MaxPlusMat k) {x y : ℕ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (i j : Fin k) :
    powMaxPlus A x i j ≤ powMaxPlus A y i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Nat.add_succ, powMaxPlus_succ A (by omega)]
    exact (ih (by omega)).trans (entry_le_mulMaxPlus_left (powMaxPlus A (x + d)) A i j)

private lemma alternating_walk_powMaxPlus {k : ℕ} [NeZero k] {A : MaxPlusMat k}
    {i₀ j₀ : Fin k} (hpos : 1 ≤ A i₀ j₀) :
    ∀ x : ℕ, 1 ≤ x → (x + 1) / 2 ≤ powMaxPlus A x i₀ (if x % 2 = 1 then j₀ else i₀) := by
  intro x hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hx
  induction d with
  | zero => simpa using hpos
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := by omega
    have hprev := ih hd1
    rw [show d + 1 + 1 = (d + 1) + 1 by omega, powMaxPlus_succ A hd1]
    by_cases hodd : (d + 1) % 2 = 1
    · have heven : ¬ ((d + 1 + 1) % 2 = 1) := by omega
      simp only [hodd, ↓reduceIte] at hprev
      simp only [heven, ↓reduceIte]
      have hstep : powMaxPlus A (d + 1) i₀ j₀ + A j₀ i₀ ≤
          mulMaxPlus (powMaxPlus A (d + 1)) A i₀ i₀ :=
        Finset.le_sup' (fun l : Fin k ↦ powMaxPlus A (d + 1) i₀ l + A l i₀) (Finset.mem_univ j₀)
      omega
    · have hodd' : (d + 1 + 1) % 2 = 1 := by omega
      simp only [hodd, ↓reduceIte] at hprev
      simp only [hodd', ↓reduceIte]
      have hstep : powMaxPlus A (d + 1) i₀ i₀ + A i₀ j₀ ≤
          mulMaxPlus (powMaxPlus A (d + 1)) A i₀ j₀ :=
        Finset.le_sup' (fun l : Fin k ↦ powMaxPlus A (d + 1) i₀ l + A l j₀) (Finset.mem_univ i₀)
      omega

/-- Upper bound on tropical matrix exponents in `MaxPlusMat k`: if `A` has a positive entry and
`powMaxPlus A x` is entrywise at most `B` for `1 ≤ x`, then `x ≤ 2 * maxEntryMaxPlus B`. -/
theorem le_two_mul_maxEntry_of_powMaxPlus_le {k : ℕ} [NeZero k] {A B : MaxPlusMat k}
    (hA : ∃ i₀ j₀ : Fin k, A i₀ j₀ ≠ 0) {x : ℕ} (hx : 1 ≤ x)
    (hle : ∀ i j : Fin k, powMaxPlus A x i j ≤ B i j) :
    x ≤ 2 * maxEntryMaxPlus B := by
  obtain ⟨i₀, j₀, hij⟩ := hA
  let endIdx : Fin k := if x % 2 = 1 then j₀ else i₀
  have hwalk := alternating_walk_powMaxPlus (Nat.pos_of_ne_zero hij) x hx
  have hB : powMaxPlus A x i₀ endIdx ≤ maxEntryMaxPlus B :=
    (hle i₀ endIdx).trans (entry_le_maxEntryMaxPlus B i₀ endIdx)
  change (x + 1) / 2 ≤ powMaxPlus A x i₀ endIdx at hwalk
  omega

/-- Left entrywise growth $(A \otimes B)_{ij} \ge a_{ij}$ in `MaxTimesMat k`. -/
theorem entry_le_mulMaxTimes_left {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) :
    A i j ≤ mulMaxTimes A B i j := by
  rw [← PNat.coe_le_coe, coe_mulMaxTimes_apply]
  exact (Nat.le_mul_of_pos_right (A i j : ℕ) (B j j).2).trans
    (Finset.le_sup' (fun l : Fin k ↦ (A i l : ℕ) * (B l j : ℕ)) (Finset.mem_univ j))

/-- Right entrywise growth $(A \otimes B)_{ij} \ge b_{ij}$ in `MaxTimesMat k`. -/
theorem entry_le_mulMaxTimes_right {k : ℕ} [NeZero k] (A B : MaxTimesMat k) (i j : Fin k) :
    B i j ≤ mulMaxTimes A B i j := by
  rw [← PNat.coe_le_coe, coe_mulMaxTimes_apply]
  exact (Nat.le_mul_of_pos_left (B i j : ℕ) (A i i).2).trans
    (Finset.le_sup' (fun l : Fin k ↦ (A i l : ℕ) * (B l j : ℕ)) (Finset.mem_univ i))

/-- Monotonicity of positive tropical matrix powers $A^{\otimes x} \le A^{\otimes y}$ for
`1 ≤ x ≤ y` in `MaxTimesMat k`. -/
theorem powMaxTimes_mono {k : ℕ} [NeZero k] (A : MaxTimesMat k) {x y : ℕ}
    (hx : 1 ≤ x) (hxy : x ≤ y) (i j : Fin k) :
    powMaxTimes A x i j ≤ powMaxTimes A y i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Nat.add_succ, powMaxTimes_succ A (by omega)]
    exact (ih (by omega)).trans (entry_le_mulMaxTimes_left (powMaxTimes A (x + d)) A i j)

private lemma alternating_walk_powMaxTimes {k : ℕ} [NeZero k] {A : MaxTimesMat k}
    {i₀ j₀ : Fin k} (hgt : 2 ≤ (A i₀ j₀ : ℕ)) :
    ∀ x : ℕ, 1 ≤ x →
      2 ^ ((x + 1) / 2) ≤ (powMaxTimes A x i₀ (if x % 2 = 1 then j₀ else i₀) : ℕ) := by
  intro x hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hx
  induction d with
  | zero => simpa using hgt
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := by omega
    have hprev := ih hd1
    rw [show d + 1 + 1 = (d + 1) + 1 by omega, powMaxTimes_succ A hd1]
    by_cases hodd : (d + 1) % 2 = 1
    · have heven : ¬ ((d + 1 + 1) % 2 = 1) := by omega
      have hdiv : (d + 1 + 1 + 1) / 2 = (d + 1 + 1) / 2 := by omega
      simp only [hodd, ↓reduceIte] at hprev
      simp only [heven, ↓reduceIte, hdiv, coe_mulMaxTimes_apply]
      have hstep : (powMaxTimes A (d + 1) i₀ j₀ : ℕ) * (A j₀ i₀ : ℕ) ≤
          Finset.univ.sup' Finset.univ_nonempty fun l ↦
            (powMaxTimes A (d + 1) i₀ l : ℕ) * (A l i₀ : ℕ) :=
        Finset.le_sup' (fun l : Fin k ↦ (powMaxTimes A (d + 1) i₀ l : ℕ) * (A l i₀ : ℕ))
          (Finset.mem_univ j₀)
      exact hprev.trans ((Nat.le_mul_of_pos_right _ (A j₀ i₀).2).trans hstep)
    · have hodd' : (d + 1 + 1) % 2 = 1 := by omega
      have hdiv : (d + 1 + 1 + 1) / 2 = (d + 1 + 1) / 2 + 1 := by omega
      simp only [hodd, ↓reduceIte] at hprev
      simp only [hodd', ↓reduceIte, hdiv, pow_succ, coe_mulMaxTimes_apply]
      have hstep : (powMaxTimes A (d + 1) i₀ i₀ : ℕ) * (A i₀ j₀ : ℕ) ≤
          Finset.univ.sup' Finset.univ_nonempty fun l ↦
            (powMaxTimes A (d + 1) i₀ l : ℕ) * (A l j₀ : ℕ) :=
        Finset.le_sup' (fun l : Fin k ↦ (powMaxTimes A (d + 1) i₀ l : ℕ) * (A l j₀ : ℕ))
          (Finset.mem_univ i₀)
      exact (Nat.mul_le_mul hprev hgt).trans hstep

/-- Exponential growth bound on tropical matrix powers in `MaxTimesMat k`: if `A` has an entry
strictly greater than `1` and `powMaxTimes A x ≤ B` for `1 ≤ x`, then
`2 ^ ((x + 1) / 2) ≤ maxEntryMaxTimes B`. -/
theorem two_pow_le_maxEntry_of_powMaxTimes_le {k : ℕ} [NeZero k] {A B : MaxTimesMat k}
    (hA : ∃ i₀ j₀ : Fin k, 1 < (A i₀ j₀ : ℕ)) {x : ℕ} (hx : 1 ≤ x)
    (hle : ∀ i j : Fin k, powMaxTimes A x i j ≤ B i j) :
    2 ^ ((x + 1) / 2) ≤ maxEntryMaxTimes B := by
  obtain ⟨i₀, j₀, hij⟩ := hA
  let endIdx : Fin k := if x % 2 = 1 then j₀ else i₀
  have hwalk := alternating_walk_powMaxTimes (by omega : 2 ≤ (A i₀ j₀ : ℕ)) x hx
  have hB : (powMaxTimes A x i₀ endIdx : ℕ) ≤ maxEntryMaxTimes B :=
    ((PNat.coe_le_coe _ _).mpr (hle i₀ endIdx)).trans (entry_le_maxEntryMaxTimes B i₀ endIdx)
  exact hwalk.trans hB

private lemma id_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega

/-- Linear upper bound on tropical matrix exponents in `MaxTimesMat k`: if `A` has an entry
strictly greater than `1` and `powMaxTimes A x ≤ B` for `1 ≤ x`, then
`x ≤ 2 * maxEntryMaxTimes B`. -/
theorem le_two_mul_maxEntry_of_powMaxTimes_le {k : ℕ} [NeZero k] {A B : MaxTimesMat k}
    (hA : ∃ i₀ j₀ : Fin k, 1 < (A i₀ j₀ : ℕ)) {x : ℕ} (hx : 1 ≤ x)
    (hle : ∀ i j : Fin k, powMaxTimes A x i j ≤ B i j) :
    x ≤ 2 * maxEntryMaxTimes B := by
  have hexp := two_pow_le_maxEntry_of_powMaxTimes_le hA hx hle
  have hid := id_le_two_pow ((x + 1) / 2)
  omega

end Papers.arxiv_2503_09983
