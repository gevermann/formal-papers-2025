module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pablo Serra, "On the Number of Words of Length $N$ over a Three-Letter Alphabet",
arXiv:2512.22362 (v3), https://arxiv.org/abs/2512.22362v3. Original paper copyright (c) 2026
Pablo Serra, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic
public import Mathlib.Algebra.Order.Antidiag.Pi

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Multinomial Word Counts and Remainder-Mod-3 Profiles

This module formalizes the multinomial word-count foundations and remainder-modulo-3
classification for `3 ∣ N` from Section 1 (`SERRA-three_letters_alphabet.tex`, lines 99–136) of
Pablo Serra's paper *On the Number of Words of Length $N$ over a Three-Letter Alphabet*
(`arXiv:2512.22362v3`).

## Main declarations

* `Papers.arxiv_2512_22362.letterCount`: multiplicity of letter `i : Fin m` in a word
  `w : Fin N → Fin m`.
* `Papers.arxiv_2512_22362.card_words_with_letterCount_of_sum_eq`,
  `Papers.arxiv_2512_22362.card_words_eq_sum_multinomial`: multinomial word-count formula and
  total word count `m ^ N`.
* `Papers.arxiv_2512_22362.IsProfileA`, `Papers.arxiv_2512_22362.IsProfileB`,
  `Papers.arxiv_2512_22362.IsProfileC`, `Papers.arxiv_2512_22362.IsProfileD`:
  the four remainder-modulo-3 classes on letter-count profiles for `3 ∣ N`, with exhaustiveness and
  pairwise disjointness.
* `Papers.arxiv_2512_22362.IsCaseA`, `Papers.arxiv_2512_22362.IsCaseB`,
  `Papers.arxiv_2512_22362.IsCaseC`, `Papers.arxiv_2512_22362.IsCaseD`:
  word-level predicates for the four classes, with `word_mod_three_partition` and
  `isCase_pairwise_disjoint`.

## Source correspondence

* Section 1 (`\label{ecgntc}`, lines 101–116): `Papers.arxiv_2512_22362.letterCount`,
  `Papers.arxiv_2512_22362.card_words_with_letterCount_of_sum_eq`,
  `Papers.arxiv_2512_22362.card_words_eq_sum_multinomial`.
* Section 1 (lines 118–133): `Papers.arxiv_2512_22362.IsProfileA`–`IsProfileD`,
  `Papers.arxiv_2512_22362.IsCaseA`–`IsCaseD`,
  `Papers.arxiv_2512_22362.isProfileD_iff_perms`,
  `Papers.arxiv_2512_22362.profile_mod_three_partition`,
  `Papers.arxiv_2512_22362.word_mod_three_partition`.
-/

namespace Papers.arxiv_2512_22362

open scoped Nat
open PaperLib

public section

/-! ### Multinomial word counting -/

/-- The number of occurrences of letter `i : Fin m` in a word `w : Fin N → Fin m`. -/
@[expose] def letterCount {N m : ℕ} (w : Fin N → Fin m) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun j : Fin N ↦ w j = i)).card

/-- Unfolding formula for `letterCount`. -/
theorem letterCount_def {N m : ℕ} (w : Fin N → Fin m) (i : Fin m) :
    letterCount w i = (Finset.univ.filter (fun j : Fin N ↦ w j = i)).card :=
  rfl

/-- The letter counts of any word `w : Fin N → Fin m` sum to the word length `N`. -/
@[simp, grind =]
theorem sum_letterCount {N m : ℕ} (w : Fin N → Fin m) :
    ∑ i : Fin m, letterCount w i = N := by
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin m)))
    (f := w) (fun _ _ ↦ Finset.mem_univ _)
  simpa [letterCount_def] using hpart.symm

/-- Exact multinomial count of words `w : Fin N → Fin m` having prescribed letter-count profile
`c`, vanishing if `∑ i, c i ≠ N`. -/
theorem card_words_with_letterCount (N m : ℕ) (c : Fin m → ℕ) :
    Fintype.card { w : Fin N → Fin m // ∀ i : Fin m, letterCount w i = c i } =
      if ∑ i : Fin m, c i = N then Nat.multinomial Finset.univ c else 0 := by
  have heq :
      Fintype.card { w : Fin N → Fin m // ∀ i : Fin m, letterCount w i = c i } =
        Fintype.card (OrderedTuplePartition N m c) :=
    Fintype.card_congr (OrderedTuplePartition.equivColorWord N m c).symm
  rw [heq]
  split_ifs with hsum
  · exact OrderedTuplePartition.card_orderedTuplePartition hsum
  · exact OrderedTuplePartition.card_orderedTuplePartition_eq_zero_of_sum_ne hsum

/-- Multinomial count of words `w : Fin N → Fin m` with letter counts `c : Fin m → ℕ` summing
to `N`. -/
theorem card_words_with_letterCount_of_sum_eq {N m : ℕ} {c : Fin m → ℕ}
    (hsum : ∑ i : Fin m, c i = N) :
    Fintype.card { w : Fin N → Fin m // ∀ i : Fin m, letterCount w i = c i } =
      Nat.multinomial Finset.univ c := by
  rw [card_words_with_letterCount, ite_eq_left hsum]

/-- Total number of `N`-letter words over an `m`-letter alphabet decomposed by letter-count
profiles, giving `m ^ N = ∑ c, multinomial univ c`. -/
theorem card_words_eq_sum_multinomial (m N : ℕ) :
    m ^ N = ∑ c ∈ Finset.finAntidiagonal m N, Nat.multinomial Finset.univ c := by
  have hpow : (∑ _i : Fin m, (1 : ℕ)) ^ N = m ^ N := by simp
  rw [← hpow, Finset.sum_pow_eq_sum_piAntidiag]
  have hpi : Finset.piAntidiag (Finset.univ : Finset (Fin m)) N = Finset.finAntidiagonal m N := by
    ext c
    simp
  rw [hpi]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp

/-- Partition of the type of all words `Fin N → Fin m` by their letter-count profiles. -/
theorem card_words_eq_sum_card_letterCount (m N : ℕ) :
    Fintype.card (Fin N → Fin m) =
      ∑ c ∈ Finset.finAntidiagonal m N,
        Fintype.card { w : Fin N → Fin m // ∀ i : Fin m, letterCount w i = c i } := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_words_eq_sum_multinomial]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_finAntidiagonal] at hc
  exact (card_words_with_letterCount_of_sum_eq hc).symm

/-! ### Remainder-modulo-3 classification on 3-letter profiles and words -/

/-- Case A profile: all three letter counts are divisible by `3`. -/
def IsProfileA (c : Fin 3 → ℕ) : Prop :=
  ∀ i : Fin 3, 3 ∣ c i

/-- Case B profile: all three letter counts are congruent to `1` modulo `3`. -/
def IsProfileB (c : Fin 3 → ℕ) : Prop :=
  ∀ i : Fin 3, c i % 3 = 1

/-- Case C profile: all three letter counts are congruent to `2` modulo `3`. -/
def IsProfileC (c : Fin 3 → ℕ) : Prop :=
  ∀ i : Fin 3, c i % 3 = 2

/-- Case D profile: the three letter counts are pairwise incongruent modulo `3` (a permutation
of `(0, 1, 2)` modulo `3`). -/
def IsProfileD (c : Fin 3 → ℕ) : Prop :=
  Function.Injective (fun i : Fin 3 ↦ c i % 3)

/-- Unfolding characterization of `IsProfileA`. -/
theorem isProfileA_def (c : Fin 3 → ℕ) : IsProfileA c ↔ ∀ i : Fin 3, 3 ∣ c i := by rfl

/-- Unfolding characterization of `IsProfileB`. -/
theorem isProfileB_def (c : Fin 3 → ℕ) : IsProfileB c ↔ ∀ i : Fin 3, c i % 3 = 1 := by rfl

/-- Unfolding characterization of `IsProfileC`. -/
theorem isProfileC_def (c : Fin 3 → ℕ) : IsProfileC c ↔ ∀ i : Fin 3, c i % 3 = 2 := by rfl

/-- Unfolding characterization of `IsProfileD`. -/
theorem isProfileD_def (c : Fin 3 → ℕ) :
    IsProfileD c ↔ Function.Injective (fun i : Fin 3 ↦ c i % 3) := by
  rfl

@[simp, grind =]
theorem isProfileA_iff (c : Fin 3 → ℕ) : IsProfileA c ↔ ∀ i : Fin 3, 3 ∣ c i := by rfl

@[simp, grind =]
theorem isProfileB_iff (c : Fin 3 → ℕ) : IsProfileB c ↔ ∀ i : Fin 3, c i % 3 = 1 := by rfl

@[simp, grind =]
theorem isProfileC_iff (c : Fin 3 → ℕ) : IsProfileC c ↔ ∀ i : Fin 3, c i % 3 = 2 := by rfl

@[simp, grind =]
theorem isProfileD_iff (c : Fin 3 → ℕ) :
    IsProfileD c ↔ Function.Injective (fun i : Fin 3 ↦ c i % 3) := by
  rfl

/-- Decidability of `IsProfileA`. -/
instance instDecidablePredIsProfileA : DecidablePred IsProfileA :=
  fun c ↦ decidable_of_iff (∀ i : Fin 3, 3 ∣ c i) (isProfileA_def c).symm

/-- Decidability of `IsProfileB`. -/
instance instDecidablePredIsProfileB : DecidablePred IsProfileB :=
  fun c ↦ decidable_of_iff (∀ i : Fin 3, c i % 3 = 1) (isProfileB_def c).symm

/-- Decidability of `IsProfileC`. -/
instance instDecidablePredIsProfileC : DecidablePred IsProfileC :=
  fun c ↦ decidable_of_iff (∀ i : Fin 3, c i % 3 = 2) (isProfileC_def c).symm

/-- Decidability of `IsProfileD`. -/
instance instDecidablePredIsProfileD : DecidablePred IsProfileD :=
  fun c ↦ decidable_of_iff (∀ i j : Fin 3, c i % 3 = c j % 3 → i = j) (isProfileD_def c).symm

/-- `IsProfileD c` holds if and only if `(c 0 % 3, c 1 % 3, c 2 % 3)` is one of the six
permutations of `(0, 1, 2)`. -/
theorem isProfileD_iff_perms (c : Fin 3 → ℕ) :
    IsProfileD c ↔
      (c 0 % 3 = 0 ∧ c 1 % 3 = 1 ∧ c 2 % 3 = 2) ∨
      (c 0 % 3 = 0 ∧ c 1 % 3 = 2 ∧ c 2 % 3 = 1) ∨
      (c 0 % 3 = 1 ∧ c 1 % 3 = 0 ∧ c 2 % 3 = 2) ∨
      (c 0 % 3 = 1 ∧ c 1 % 3 = 2 ∧ c 2 % 3 = 0) ∨
      (c 0 % 3 = 2 ∧ c 1 % 3 = 0 ∧ c 2 % 3 = 1) ∨
      (c 0 % 3 = 2 ∧ c 1 % 3 = 1 ∧ c 2 % 3 = 0) := by
  rw [isProfileD_def]
  constructor
  · intro hinj
    have h01 : c 0 % 3 ≠ c 1 % 3 := fun h ↦ absurd (hinj h) (by decide)
    have h02 : c 0 % 3 ≠ c 2 % 3 := fun h ↦ absurd (hinj h) (by decide)
    have h12 : c 1 % 3 ≠ c 2 % 3 := fun h ↦ absurd (hinj h) (by decide)
    have m0 : c 0 % 3 < 3 := Nat.mod_lt _ (by decide)
    have m1 : c 1 % 3 < 3 := Nat.mod_lt _ (by decide)
    have m2 : c 2 % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  · intro h i j hij
    have h01 : c 0 % 3 ≠ c 1 % 3 := by
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> omega
    have h02 : c 0 % 3 ≠ c 2 % 3 := by
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> omega
    have h12 : c 1 % 3 ≠ c 2 % 3 := by
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> omega
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij h01
      | exact absurd hij h02
      | exact absurd hij h12
      | exact absurd hij.symm h01
      | exact absurd hij.symm h02
      | exact absurd hij.symm h12

/-- Pairwise disjointness among the four profile classes `A, B, C, D`. -/
theorem isProfile_pairwise_disjoint (c : Fin 3 → ℕ) :
    ¬ (IsProfileA c ∧ IsProfileB c) ∧
    ¬ (IsProfileA c ∧ IsProfileC c) ∧
    ¬ (IsProfileA c ∧ IsProfileD c) ∧
    ¬ (IsProfileB c ∧ IsProfileC c) ∧
    ¬ (IsProfileB c ∧ IsProfileD c) ∧
    ¬ (IsProfileC c ∧ IsProfileD c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hA, hB⟩
    have := Nat.mod_eq_zero_of_dvd (hA 0)
    have := hB 0
    omega
  · rintro ⟨hA, hC⟩
    have := Nat.mod_eq_zero_of_dvd (hA 0)
    have := hC 0
    omega
  · rintro ⟨hA, hD⟩
    have h0 : c 0 % 3 = c 1 % 3 := by
      rw [Nat.mod_eq_zero_of_dvd (hA 0), Nat.mod_eq_zero_of_dvd (hA 1)]
    exact absurd (hD h0) (by decide)
  · rintro ⟨hB, hC⟩
    have := hB 0
    have := hC 0
    omega
  · rintro ⟨hB, hD⟩
    have h0 : c 0 % 3 = c 1 % 3 := by rw [hB 0, hB 1]
    exact absurd (hD h0) (by decide)
  · rintro ⟨hC, hD⟩
    have h0 : c 0 % 3 = c 1 % 3 := by rw [hC 0, hC 1]
    exact absurd (hD h0) (by decide)

/-- Every 3-part profile `c` whose sum is divisible by `3` belongs to at least one of the four
classes `A, B, C, D`. -/
theorem profile_mod_three_partition {c : Fin 3 → ℕ} {n : ℕ} (hsum : ∑ i : Fin 3, c i = 3 * n) :
    IsProfileA c ∨ IsProfileB c ∨ IsProfileC c ∨ IsProfileD c := by
  rw [Fin.sum_univ_three] at hsum
  have hmod : (c 0 % 3 + c 1 % 3 + c 2 % 3) % 3 = 0 := by omega
  have m0 : c 0 % 3 < 3 := Nat.mod_lt _ (by decide)
  have m1 : c 1 % 3 < 3 := Nat.mod_lt _ (by decide)
  have m2 : c 2 % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases r0 : c 0 % 3 <;> interval_cases r1 : c 1 % 3 <;> interval_cases r2 : c 2 % 3
  all_goals try (omega)
  · left; intro i; fin_cases i <;> exact Nat.dvd_of_mod_eq_zero (by assumption)
  · right; right; right; rw [isProfileD_iff_perms]; simp [r0, r1, r2]
  · right; right; right; rw [isProfileD_iff_perms]; simp [r0, r1, r2]
  · right; right; right; rw [isProfileD_iff_perms]; simp [r0, r1, r2]
  · right; left; intro i; fin_cases i <;> assumption
  · right; right; right; rw [isProfileD_iff_perms]; simp [r0, r1, r2]
  · right; right; right; rw [isProfileD_iff_perms]; simp [r0, r1, r2]
  · right; right; right; rw [isProfileD_iff_perms]; simp [r0, r1, r2]
  · right; right; left; intro i; fin_cases i <;> assumption

/-- Word predicate for Case A: every letter count in `w : Fin (3 * n) → Fin 3` is divisible by
`3`. -/
def IsCaseA {n : ℕ} (w : Fin (3 * n) → Fin 3) : Prop :=
  IsProfileA (letterCount w)

/-- Word predicate for Case B: every letter count in `w : Fin (3 * n) → Fin 3` is `≡ 1 (mod 3)`. -/
def IsCaseB {n : ℕ} (w : Fin (3 * n) → Fin 3) : Prop :=
  IsProfileB (letterCount w)

/-- Word predicate for Case C: every letter count in `w : Fin (3 * n) → Fin 3` is `≡ 2 (mod 3)`. -/
def IsCaseC {n : ℕ} (w : Fin (3 * n) → Fin 3) : Prop :=
  IsProfileC (letterCount w)

/-- Word predicate for Case D: the three letter counts of `w : Fin (3 * n) → Fin 3` are pairwise
incongruent modulo `3`. -/
def IsCaseD {n : ℕ} (w : Fin (3 * n) → Fin 3) : Prop :=
  IsProfileD (letterCount w)

/-- Unfolding characterization of `IsCaseA`. -/
theorem isCaseA_def {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    IsCaseA w ↔ IsProfileA (letterCount w) := by rfl

/-- Unfolding characterization of `IsCaseB`. -/
theorem isCaseB_def {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    IsCaseB w ↔ IsProfileB (letterCount w) := by rfl

/-- Unfolding characterization of `IsCaseC`. -/
theorem isCaseC_def {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    IsCaseC w ↔ IsProfileC (letterCount w) := by rfl

/-- Unfolding characterization of `IsCaseD`. -/
theorem isCaseD_def {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    IsCaseD w ↔ IsProfileD (letterCount w) := by rfl

@[simp, grind =]
theorem isCaseA_iff {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    IsCaseA w ↔ ∀ i : Fin 3, 3 ∣ letterCount w i := by
  rw [isCaseA_def, isProfileA_iff]

@[simp, grind =]
theorem isCaseB_iff {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    IsCaseB w ↔ ∀ i : Fin 3, letterCount w i % 3 = 1 := by
  rw [isCaseB_def, isProfileB_iff]

@[simp, grind =]
theorem isCaseC_iff {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    IsCaseC w ↔ ∀ i : Fin 3, letterCount w i % 3 = 2 := by
  rw [isCaseC_def, isProfileC_iff]

@[simp, grind =]
theorem isCaseD_iff {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    IsCaseD w ↔ Function.Injective (fun i : Fin 3 ↦ letterCount w i % 3) := by
  rw [isCaseD_def, isProfileD_iff]

/-- Decidability of `IsCaseA`. -/
instance instDecidablePredIsCaseA {n : ℕ} : DecidablePred (IsCaseA (n := n)) :=
  fun w ↦ decidable_of_iff (IsProfileA (letterCount w)) (isCaseA_def w).symm

/-- Decidability of `IsCaseB`. -/
instance instDecidablePredIsCaseB {n : ℕ} : DecidablePred (IsCaseB (n := n)) :=
  fun w ↦ decidable_of_iff (IsProfileB (letterCount w)) (isCaseB_def w).symm

/-- Decidability of `IsCaseC`. -/
instance instDecidablePredIsCaseC {n : ℕ} : DecidablePred (IsCaseC (n := n)) :=
  fun w ↦ decidable_of_iff (IsProfileC (letterCount w)) (isCaseC_def w).symm

/-- Decidability of `IsCaseD`. -/
instance instDecidablePredIsCaseD {n : ℕ} : DecidablePred (IsCaseD (n := n)) :=
  fun w ↦ decidable_of_iff (IsProfileD (letterCount w)) (isCaseD_def w).symm

/-- Pairwise disjointness among the four word classes `IsCaseA, IsCaseB, IsCaseC, IsCaseD`. -/
theorem isCase_pairwise_disjoint {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    ¬ (IsCaseA w ∧ IsCaseB w) ∧
    ¬ (IsCaseA w ∧ IsCaseC w) ∧
    ¬ (IsCaseA w ∧ IsCaseD w) ∧
    ¬ (IsCaseB w ∧ IsCaseC w) ∧
    ¬ (IsCaseB w ∧ IsCaseD w) ∧
    ¬ (IsCaseC w ∧ IsCaseD w) :=
  isProfile_pairwise_disjoint (letterCount w)

/-- Every word of length `3 * n` over a three-letter alphabet falls into at least one of the four
classes `A, B, C, D`. -/
theorem word_mod_three_partition {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    IsCaseA w ∨ IsCaseB w ∨ IsCaseC w ∨ IsCaseD w :=
  profile_mod_three_partition (sum_letterCount w)

end

end Papers.arxiv_2512_22362
