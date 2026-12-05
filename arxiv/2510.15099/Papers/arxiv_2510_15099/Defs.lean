module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravin Kumar, "Adaptive Base Representation
   Theorem: An Alternative to Binary Number System", arXiv:2510.15099 (v1),
   https://arxiv.org/abs/2510.15099v1, DOI: https://doi.org/10.1007/978-981-96-7499-2_37. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.BitVec
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions for the Adaptive Base Representation (ABR) Number System

This module defines the Adaptive Base Representation (ABR) number system and compares its
bit-level formulation with the standard Binary Number System (BNS) on canonical `Mathlib`
carriers (`Fin n → Fin 2`, `BitVec n`, `finFunctionFinEquiv`, and `Set ℤ`).

## Main declarations

* `Papers.arxiv_2510_15099.bnsBaseRec`: recursive characterization of BNS base weights.
* `Papers.arxiv_2510_15099.abrBase`: adaptive base weight $B_i$ at bit index $i$ for $n$ bits.
* `Papers.arxiv_2510_15099.abrSign`: adaptive sign exponent $\epsilon(i) \in \{0, 1\}$.
* `Papers.arxiv_2510_15099.bnsValue`: integer value represented by an $n$-bit string in BNS.
* `Papers.arxiv_2510_15099.abrValue`: integer value represented by an $n$-bit string in ABR.
* `Papers.arxiv_2510_15099.bnsSet`, `Papers.arxiv_2510_15099.abrSet`: sets $\mathbb{B}_n$
  and $\mathbb{A}_n$ of integers representable with $n$ bits in BNS and ABR.
* `Papers.arxiv_2510_15099.bnsBitVecEquiv`: canonical equivalence `BitVec n ≃ (Fin n → Fin 2)`.
* `Papers.arxiv_2510_15099.bnsSet_eq_Ico`: exact range $\mathbb{B}_n = [0, 2^n) \cap \mathbb{Z}$.

## Source correspondence

* `main.tex` (`arXiv:2510.15099v1`):
  * Section 3.1 (Base Calculation, lines 67–75) and Section 4 (lines 127–133, 240–246, 276–286):
    `abrBase`.
  * Section 3.2 (Representation Formula, lines 77–96) and Section 4 (lines 119–146, 290–299):
    `abrSign`, `abrValue`, `abrSet`.
  * Section 4 (lines 112–118, 219–221): `bnsValue`, `bnsSet`, `bnsBaseRec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15099

/-! ### Base Weight Recurrences -/

/-- Recursive BNS base formula $BNS\_Base_i = 2^{i+1} - 1 - \sum_{j < i} BNS\_Base_j$ from
the analysis of binary bases in Section 4. -/
def bnsBaseRec (i : ℕ) : ℤ :=
  (2 : ℤ) ^ (i + 1) - 1 - (Finset.range i).attach.sum fun j ↦ bnsBaseRec j.1
termination_by i
decreasing_by
  exact Finset.mem_range.mp j.2

/-- Unfolded defining equation for `bnsBaseRec`. -/
theorem bnsBaseRec_eq (i : ℕ) :
    bnsBaseRec i = (2 : ℤ) ^ (i + 1) - 1 - ∑ j ∈ Finset.range i, bnsBaseRec j := by
  rw [bnsBaseRec]
  congr 1
  simpa using (Finset.sum_attach (Finset.range i) fun j ↦ bnsBaseRec j)

/-- Base value $B_i$ at bit index `i` in the $n$-bit Adaptive Base Representation (ABR) number
system: $B_i = i + 2$ if $i \in \{0, 1\}$ and $n > 1$, and
$B_i = 2^{i+1} - 1 - \sum_{j < i,\, j \text{ odd}} B_j$ otherwise. -/
def abrBase (n i : ℕ) : ℤ :=
  if (i = 0 ∨ i = 1) ∧ 1 < n then (i : ℤ) + 2
  else (2 : ℤ) ^ (i + 1) - 1 -
    ((Finset.range i).filter Odd).attach.sum fun j ↦ abrBase n j.1
termination_by i
decreasing_by
  exact Finset.mem_range.mp (Finset.mem_filter.mp j.2).1

/-- Unfolded defining equation for `abrBase`. -/
theorem abrBase_eq (n i : ℕ) :
    abrBase n i =
      if (i = 0 ∨ i = 1) ∧ 1 < n then (i : ℤ) + 2
      else (2 : ℤ) ^ (i + 1) - 1 - ∑ j ∈ (Finset.range i).filter Odd, abrBase n j := by
  rw [abrBase]
  split_ifs with h
  · rfl
  · congr 1
    simpa using (Finset.sum_attach ((Finset.range i).filter Odd) fun j ↦ abrBase n j)

/-- When $n \le 1$, the index-$0$ ABR base weight is $B_0 = 1$. -/
theorem abrBase_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : abrBase n 0 = 1 := by
  rw [abrBase_eq]
  have hnot : ¬ (1 < n) := by omega
  simp [hnot]

/-- When $n > 1$, the index-$0$ ABR base weight is $B_0 = 2$. -/
theorem abrBase_zero_of_one_lt {n : ℕ} (hn : 1 < n) : abrBase n 0 = 2 := by
  rw [abrBase_eq]
  simp [hn]

/-- For every `n : ℕ`, the index-$1$ ABR base weight is $B_1 = 3$. -/
@[simp]
theorem abrBase_one (n : ℕ) : abrBase n 1 = 3 := by
  rw [abrBase_eq]
  by_cases hn : 1 < n
  · simp [hn]
  · have hfilt : (Finset.range 1).filter Odd = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact Nat.not_odd_zero
    rw [hfilt]
    simp [hn]

/-- For $i \ge 2$, `abrBase n i` satisfies the odd-sum subtraction recurrence unconditionally. -/
theorem abrBase_of_two_le {n i : ℕ} (hi : 2 ≤ i) :
    abrBase n i = (2 : ℤ) ^ (i + 1) - 1 - ∑ j ∈ (Finset.range i).filter Odd, abrBase n j := by
  rw [abrBase_eq]
  have hnot : ¬ ((i = 0 ∨ i = 1) ∧ 1 < n) := by omega
  simp [hnot]

/-- For $n > 1$ and $m > 1$, the ABR base sequence is independent of the bit length. -/
theorem abrBase_eq_of_one_lt {n m : ℕ} (hn : 1 < n) (hm : 1 < m) (i : ℕ) :
    abrBase n i = abrBase m i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [abrBase_eq n i, abrBase_eq m i]
    by_cases hi : i = 0 ∨ i = 1
    · simp [hi, hn, hm]
    · simp only [hi, false_and, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact ih j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)

/-! ### Adaptive Sign Exponent $\epsilon(i)$ -/

/-- The corrective sign exponent $\epsilon(i) \in \{0, 1\}$ in the ABR representation formula:
`1` when `i` is even, `i + 1 < n` (the integer inequality $i \le n - 2$), and both `d i = 1`
and `d (i + 1) = 1`; and `0` otherwise. -/
def abrSign (n : ℕ) (d : Fin n → Fin 2) (i : Fin n) : ℕ :=
  if h : Even i.1 ∧ i.1 + 1 < n then
    if d i = 1 ∧ d ⟨i.1 + 1, h.2⟩ = 1 then 1 else 0
  else 0

/-- Definitional expansion of `abrSign`. -/
theorem abrSign_def (n : ℕ) (d : Fin n → Fin 2) (i : Fin n) :
    abrSign n d i =
      if h : Even i.1 ∧ i.1 + 1 < n then
        if d i = 1 ∧ d ⟨i.1 + 1, h.2⟩ = 1 then 1 else 0
      else 0 := by
  unfold abrSign
  rfl

/-- Equivalent characterization of `abrSign` using integer-safe `2 ≤ n ∧ i.1 ≤ n - 2` for the
paper's bound $i \le n - 2$. -/
theorem abrSign_eq_ite_sub_two (n : ℕ) (d : Fin n → Fin 2) (i : Fin n) :
    abrSign n d i =
      if h : Even i.1 ∧ 2 ≤ n ∧ i.1 ≤ n - 2 then
        if d i = 1 ∧ d ⟨i.1 + 1, by omega⟩ = 1 then 1 else 0
      else 0 := by
  rw [abrSign_def]
  have hiff : i.1 + 1 < n ↔ 2 ≤ n ∧ i.1 ≤ n - 2 := by omega
  by_cases he : Even i.1 <;> by_cases hlt : i.1 + 1 < n
  · have h2 : 2 ≤ n ∧ i.1 ≤ n - 2 := hiff.mp hlt
    simp [he, hlt, h2]
  · have h2 : ¬ (2 ≤ n ∧ i.1 ≤ n - 2) := by rwa [← hiff]
    simp [he, hlt, h2]
  · simp [he]
  · simp [he]

/-- `abrSign` takes values strictly in `{0, 1}`. -/
theorem abrSign_eq_zero_or_one (n : ℕ) (d : Fin n → Fin 2) (i : Fin n) :
    abrSign n d i = 0 ∨ abrSign n d i = 1 := by
  rw [abrSign_def]
  split_ifs <;> simp

/-- `abrSign` vanishes at every odd bit index. -/
@[simp]
theorem abrSign_of_odd {n : ℕ} {d : Fin n → Fin 2} {i : Fin n} (hi : Odd i.1) :
    abrSign n d i = 0 := by
  rw [abrSign_def]
  have hnot : ¬ (Even i.1 ∧ i.1 + 1 < n) := fun ⟨he, _⟩ ↦ (Nat.not_even_iff_odd.mpr hi) he
  simp [hnot]

/-- `abrSign` vanishes at the highest bit index `n - 1` (or whenever `i + 1 ≥ n`). -/
@[simp]
theorem abrSign_of_not_lt {n : ℕ} {d : Fin n → Fin 2} {i : Fin n} (hi : ¬ i.1 + 1 < n) :
    abrSign n d i = 0 := by
  rw [abrSign_def]
  have hnot : ¬ (Even i.1 ∧ i.1 + 1 < n) := fun ⟨_, hlt⟩ ↦ hi hlt
  simp [hnot]

/-- At $n = 1$, the single bit index always has $\epsilon(0) = 0$. -/
theorem abrSign_one (d : Fin 1 → Fin 2) (i : Fin 1) : abrSign 1 d i = 0 := by
  apply abrSign_of_not_lt
  omega

/-- `abrSign` vanishes whenever bit `d i` is `0`. -/
@[simp]
theorem abrSign_of_eq_zero {n : ℕ} {d : Fin n → Fin 2} {i : Fin n} (hd : d i = 0) :
    abrSign n d i = 0 := by
  rw [abrSign_def]
  split_ifs with h h1
  · simp [hd] at h1
  · rfl
  · rfl

/-- Characterization of when `abrSign n d i = 1`. -/
theorem abrSign_eq_one_iff {n : ℕ} {d : Fin n → Fin 2} {i : Fin n} :
    abrSign n d i = 1 ↔
      ∃ h : Even i.1 ∧ i.1 + 1 < n, d i = 1 ∧ d ⟨i.1 + 1, h.2⟩ = 1 := by
  rw [abrSign_def]
  constructor
  · intro h1
    split_ifs at h1 with h h2
    exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩
    simp [h, h2]

/-- Characterization of `(-1 : ℤ) ^ abrSign n d i`. -/
theorem neg_one_pow_abrSign (n : ℕ) (d : Fin n → Fin 2) (i : Fin n) :
    (-1 : ℤ) ^ abrSign n d i = if abrSign n d i = 1 then -1 else 1 := by
  rcases abrSign_eq_zero_or_one n d i with h | h <;> simp [h]

/-! ### Value Maps and Representable Integer Sets $\mathbb{B}_n$ and $\mathbb{A}_n$ -/

/-- Value represented by an $n$-bit vector `b : Fin n → Fin 2` in the Binary Number System:
$\sum_{i=0}^{n-1} b_i \cdot 2^i$. -/
def bnsValue (n : ℕ) (b : Fin n → Fin 2) : ℤ :=
  ∑ i : Fin n, ((b i).val : ℤ) * (2 : ℤ) ^ i.1

/-- Definitional expansion of `bnsValue`. -/
theorem bnsValue_def (n : ℕ) (b : Fin n → Fin 2) :
    bnsValue n b = ∑ i : Fin n, ((b i).val : ℤ) * (2 : ℤ) ^ i.1 := by
  unfold bnsValue
  rfl

/-- Value represented by an $n$-bit vector `d : Fin n → Fin 2` in the Adaptive Base
Representation number system: $\sum_{i=0}^{n-1} (-1)^{\epsilon(i)} d_i \cdot B_i$. -/
def abrValue (n : ℕ) (d : Fin n → Fin 2) : ℤ :=
  ∑ i : Fin n, (-1 : ℤ) ^ abrSign n d i * ((d i).val : ℤ) * abrBase n i.1

/-- Definitional expansion of `abrValue`. -/
theorem abrValue_def (n : ℕ) (d : Fin n → Fin 2) :
    abrValue n d =
      ∑ i : Fin n, (-1 : ℤ) ^ abrSign n d i * ((d i).val : ℤ) * abrBase n i.1 := by
  unfold abrValue
  rfl

/-- The set $\mathbb{B}_n \subseteq \mathbb{Z}$ of integers representable with $n$ bits in the
Binary Number System. -/
def bnsSet (n : ℕ) : Set ℤ :=
  Set.range (bnsValue n)

/-- Definitional expansion of `bnsSet`. -/
theorem bnsSet_def (n : ℕ) : bnsSet n = Set.range (bnsValue n) := by
  unfold bnsSet
  rfl

/-- Membership characterization for $\mathbb{B}_n$. -/
@[simp]
theorem mem_bnsSet_iff {n : ℕ} {v : ℤ} :
    v ∈ bnsSet n ↔ ∃ b : Fin n → Fin 2, bnsValue n b = v := by
  rw [bnsSet_def]
  rfl

/-- The set $\mathbb{A}_n \subseteq \mathbb{Z}$ of integers representable with $n$ bits in the
Adaptive Base Representation number system. -/
def abrSet (n : ℕ) : Set ℤ :=
  Set.range (abrValue n)

/-- Definitional expansion of `abrSet`. -/
theorem abrSet_def (n : ℕ) : abrSet n = Set.range (abrValue n) := by
  unfold abrSet
  rfl

/-- Membership characterization for $\mathbb{A}_n$. -/
@[simp]
theorem mem_abrSet_iff {n : ℕ} {v : ℤ} :
    v ∈ abrSet n ↔ ∃ d : Fin n → Fin 2, abrValue n d = v := by
  rw [abrSet_def]
  rfl

/-! ### Canonical `Mathlib` Bridges for BNS (`finFunctionFinEquiv` and `BitVec`) -/

/-- `bnsValue n b` equals the canonical `Mathlib` radix-2 `finFunctionFinEquiv` value cast
to `ℤ`. -/
theorem bnsValue_eq_finFunctionFinEquiv (n : ℕ) (b : Fin n → Fin 2) :
    bnsValue n b = ((finFunctionFinEquiv b : Fin (2 ^ n)).val : ℤ) := by
  rw [bnsValue_def, finFunctionFinEquiv_apply]
  push_cast
  rfl

/-- Every BNS value of an $n$-bit vector is nonnegative. -/
theorem bnsValue_nonneg (n : ℕ) (b : Fin n → Fin 2) : 0 ≤ bnsValue n b := by
  rw [bnsValue_eq_finFunctionFinEquiv]
  exact Int.natCast_nonneg _

/-- Every BNS value of an $n$-bit vector is strictly less than $2^n$. -/
theorem bnsValue_lt_two_pow (n : ℕ) (b : Fin n → Fin 2) : bnsValue n b < (2 : ℤ) ^ n := by
  rw [bnsValue_eq_finFunctionFinEquiv]
  have h := (finFunctionFinEquiv b).isLt
  exact_mod_cast h

/-- `bnsValue n` is injective on $n$-bit vectors. -/
theorem bnsValue_injective (n : ℕ) : Function.Injective (bnsValue n) := by
  intro b₁ b₂ h
  simp only [bnsValue_eq_finFunctionFinEquiv, Int.natCast_inj, Fin.val_inj] at h
  exact finFunctionFinEquiv.injective h

/-- Canonical equivalence between `BitVec n` and `Fin n → Fin 2` via `BitVec.equivFin` and
`finFunctionFinEquiv`. -/
def bnsBitVecEquiv (n : ℕ) : BitVec n ≃ (Fin n → Fin 2) :=
  BitVec.equivFin.toEquiv.trans finFunctionFinEquiv.symm

/-- `bnsValue` applied to `bnsBitVecEquiv n x` recovers `(x.toNat : ℤ)`. -/
@[simp]
theorem bnsValue_bnsBitVecEquiv (n : ℕ) (x : BitVec n) :
    bnsValue n (bnsBitVecEquiv n x) = (x.toNat : ℤ) := by
  rw [bnsValue_eq_finFunctionFinEquiv, bnsBitVecEquiv]
  simp

/-- Equivalence between `(Fin n → Fin 2)` and `Fin (2 ^ n)` induced by `bnsValue n`. -/
def bnsEquivFin (n : ℕ) : (Fin n → Fin 2) ≃ Fin (2 ^ n) :=
  finFunctionFinEquiv

@[simp]
theorem bnsEquivFin_apply_val (n : ℕ) (b : Fin n → Fin 2) :
    ((bnsEquivFin n b : Fin (2 ^ n)).val : ℤ) = bnsValue n b :=
  (bnsValue_eq_finFunctionFinEquiv n b).symm

/-- Exact range of the $n$-bit Binary Number System: $\mathbb{B}_n = [0, 2^n) \cap \mathbb{Z}$. -/
theorem bnsSet_eq_Ico (n : ℕ) : bnsSet n = Set.Ico (0 : ℤ) ((2 : ℤ) ^ n) := by
  ext v
  simp only [mem_bnsSet_iff, Set.mem_Ico]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨bnsValue_nonneg n b, bnsValue_lt_two_pow n b⟩
  · rintro ⟨hv0, hvlt⟩
    lift v to ℕ using hv0
    have hvlt' : v < 2 ^ n := by exact_mod_cast hvlt
    refine ⟨finFunctionFinEquiv.symm ⟨v, hvlt'⟩, ?_⟩
    rw [bnsValue_eq_finFunctionFinEquiv]
    simp

/-- On $n = 0$ bits, $\mathbb{B}_0 = \{0\}$. -/
theorem bnsSet_zero : bnsSet 0 = {0} := by
  rw [bnsSet_eq_Ico]
  ext v
  simp only [pow_zero, Set.mem_Ico, Set.mem_singleton_iff]
  omega

/-- On $n = 0$ bits, $\mathbb{A}_0 = \{0\}$. -/
theorem abrSet_zero : abrSet 0 = {0} := by
  ext v
  simp only [mem_abrSet_iff, abrValue_def, Finset.univ_eq_empty, Finset.sum_empty,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨finZeroElim, rfl⟩

/-- Every $n$-bit vector has `bnsValue n 0 = 0` and `abrValue n 0 = 0`. -/
@[simp]
theorem bnsValue_zero (n : ℕ) : bnsValue n 0 = 0 := by
  simp [bnsValue_def]

@[simp]
theorem abrValue_zero (n : ℕ) : abrValue n 0 = 0 := by
  simp [abrValue_def]

/-- `0 ∈ abrSet n` and `0 ∈ bnsSet n` for every `n : ℕ`. -/
theorem zero_mem_bnsSet (n : ℕ) : (0 : ℤ) ∈ bnsSet n := ⟨0, bnsValue_zero n⟩

theorem zero_mem_abrSet (n : ℕ) : (0 : ℤ) ∈ abrSet n := ⟨0, abrValue_zero n⟩

end Papers.arxiv_2510_15099
