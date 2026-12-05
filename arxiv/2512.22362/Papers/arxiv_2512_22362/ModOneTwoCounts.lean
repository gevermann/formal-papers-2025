module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pablo Serra, "On the Number of Words of Length $N$ over a Three-Letter Alphabet",
arXiv:2512.22362 (v3), https://arxiv.org/abs/2512.22362v3. Original paper copyright (c) 2026
Pablo Serra, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Multinomial.Trinomial
public import Papers.arxiv_2512_22362.WordCounts

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Remainder-Mod-3 Word Classes and Counts for `N ≡ 1, 2 (mod 3)`

This module formalizes the word-count classification, trinomial/multinomial formulas, total word
sum identities, and one-letter extension decompositions for lengths $N = 3n + 1$ and $N = 3n + 2$
from Sections 1, 3, and 4 of Pablo Serra's paper *On the Number of Words of Length $N$ over a
Three-Letter Alphabet* (`arXiv:2512.22362v3`).

## Main declarations

* `Papers.arxiv_2512_22362.IsProfile100`, `Papers.arxiv_2512_22362.IsProfile211`,
  `Papers.arxiv_2512_22362.IsProfile220`: remainder-modulo-3 classes for $N = 3n + 1$, with
  `isProfile_mod_one_pairwise_disjoint` and `profile_mod_one_partition`.
* `Papers.arxiv_2512_22362.IsProfile200`, `Papers.arxiv_2512_22362.IsProfile110`,
  `Papers.arxiv_2512_22362.IsProfile221`: remainder-modulo-3 classes for $N = 3n + 2$, with
  `isProfile_mod_two_pairwise_disjoint` and `profile_mod_two_partition`.
* `Papers.arxiv_2512_22362.IsCase100`–`Papers.arxiv_2512_22362.IsCase221`: word-level
  predicates for the six classes, with `word_mod_one_partition`, `word_mod_two_partition`,
  `isCase_mod_one_pairwise_disjoint`, and `isCase_mod_two_pairwise_disjoint`.
* `Papers.arxiv_2512_22362.count100`–`Papers.arxiv_2512_22362.count221`: trinomial-sum
  definitions of $C_{100}, C_{211}, C_{220}, C_{200}, C_{110}, C_{221}$, initial evaluations,
  multinomial expressions, word-class cardinality theorems `card_isCase100_eq_count100`–
  `card_isCase221_eq_count221`, and total sums `count100_add_count211_add_count220` and
  `count200_add_count110_add_count221`.
* `Papers.arxiv_2512_22362.count100_eq_three_mul_countA_add_countD`,
  `Papers.arxiv_2512_22362.count211_eq_three_mul_countB_add_countD`,
  `Papers.arxiv_2512_22362.count220_eq_three_mul_countC_add_countD`,
  `Papers.arxiv_2512_22362.count200_eq_count100_add_two_mul_count220`,
  `Papers.arxiv_2512_22362.count110_eq_two_mul_count100_add_count211`,
  `Papers.arxiv_2512_22362.count221_eq_two_mul_count211_add_count220`: combinatorial
  one-letter extension identities from Sections 3 and 4.

## Source correspondence

* Section 1 (`\label{ec1}`, `\label{ec100}`–`\label{ec221}`, lines 118–205):
  `Papers.arxiv_2512_22362.IsProfile100`–`IsProfile221`, `IsCase100`–`IsCase221`,
  `count100`–`count221`, `card_isCase100_eq_count100`–`card_isCase221_eq_count221`,
  `count100_add_count211_add_count220`, `count200_add_count110_add_count221`.
* Section 3 (`\label{ss100}`–`\label{ss220}`, lines 594–648):
  `count100_eq_three_mul_countA_add_countD`, `count211_eq_three_mul_countB_add_countD`,
  `count220_eq_three_mul_countC_add_countD`.
* Section 4 (`\label{ss200}`–`\label{ss221}`, lines 649–705):
  `count200_eq_count100_add_two_mul_count220`, `count110_eq_two_mul_count100_add_count211`,
  `count221_eq_two_mul_count211_add_count220`.
-/

namespace Papers.arxiv_2512_22362

open scoped Nat
open PaperLib

public section

/-! ### Remainder-modulo-3 profiles for `N ≡ 1, 2 (mod 3)` -/

private def IsTwoEqualProfile (a b : ℕ) (c : Fin 3 → ℕ) : Prop :=
  ∃ i : Fin 3, c i % 3 = a ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = b

private instance instDecidablePredIsTwoEqualProfile (a b : ℕ) :
    DecidablePred (IsTwoEqualProfile a b) :=
  fun _ ↦ inferInstanceAs (Decidable (∃ _i : Fin 3, _))

private lemma isTwoEqualProfile_iff_perms (a b : ℕ) (c : Fin 3 → ℕ) :
    IsTwoEqualProfile a b c ↔
      (c 0 % 3 = a ∧ c 1 % 3 = b ∧ c 2 % 3 = b) ∨
      (c 0 % 3 = b ∧ c 1 % 3 = a ∧ c 2 % 3 = b) ∨
      (c 0 % 3 = b ∧ c 1 % 3 = b ∧ c 2 % 3 = a) := by
  constructor
  · rintro ⟨i, hi, hj⟩
    fin_cases i
    · exact Or.inl ⟨hi, hj 1 (by decide), hj 2 (by decide)⟩
    · exact Or.inr (Or.inl ⟨hj 0 (by decide), hi, hj 2 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hj 0 (by decide), hj 1 (by decide), hi⟩)
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨0, h0, fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | assumption⟩
    · exact ⟨1, h1, fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | assumption⟩
    · exact ⟨2, h2, fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | assumption⟩

/-- Profile `(1, 0, 0) (mod 3)` up to permutation. -/
def IsProfile100 (c : Fin 3 → ℕ) : Prop :=
  ∃ i : Fin 3, c i % 3 = 1 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 0

/-- Profile `(2, 1, 1) (mod 3)` up to permutation. -/
def IsProfile211 (c : Fin 3 → ℕ) : Prop :=
  ∃ i : Fin 3, c i % 3 = 2 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 1

/-- Profile `(2, 2, 0) (mod 3)` up to permutation. -/
def IsProfile220 (c : Fin 3 → ℕ) : Prop :=
  ∃ i : Fin 3, c i % 3 = 0 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 2

/-- Profile `(2, 0, 0) (mod 3)` up to permutation. -/
def IsProfile200 (c : Fin 3 → ℕ) : Prop :=
  ∃ i : Fin 3, c i % 3 = 2 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 0

/-- Profile `(1, 1, 0) (mod 3)` up to permutation. -/
def IsProfile110 (c : Fin 3 → ℕ) : Prop :=
  ∃ i : Fin 3, c i % 3 = 0 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 1

/-- Profile `(2, 2, 1) (mod 3)` up to permutation. -/
def IsProfile221 (c : Fin 3 → ℕ) : Prop :=
  ∃ i : Fin 3, c i % 3 = 1 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 2

/-- Unfolding characterization of `IsProfile100`. -/
theorem isProfile100_def (c : Fin 3 → ℕ) :
    IsProfile100 c ↔ ∃ i : Fin 3, c i % 3 = 1 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 0 := by rfl

/-- Unfolding characterization of `IsProfile211`. -/
theorem isProfile211_def (c : Fin 3 → ℕ) :
    IsProfile211 c ↔ ∃ i : Fin 3, c i % 3 = 2 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 1 := by rfl

/-- Unfolding characterization of `IsProfile220`. -/
theorem isProfile220_def (c : Fin 3 → ℕ) :
    IsProfile220 c ↔ ∃ i : Fin 3, c i % 3 = 0 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 2 := by rfl

/-- Unfolding characterization of `IsProfile200`. -/
theorem isProfile200_def (c : Fin 3 → ℕ) :
    IsProfile200 c ↔ ∃ i : Fin 3, c i % 3 = 2 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 0 := by rfl

/-- Unfolding characterization of `IsProfile110`. -/
theorem isProfile110_def (c : Fin 3 → ℕ) :
    IsProfile110 c ↔ ∃ i : Fin 3, c i % 3 = 0 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 1 := by rfl

/-- Unfolding characterization of `IsProfile221`. -/
theorem isProfile221_def (c : Fin 3 → ℕ) :
    IsProfile221 c ↔ ∃ i : Fin 3, c i % 3 = 1 ∧ ∀ j : Fin 3, j ≠ i → c j % 3 = 2 := by rfl

/-- Decidability of `IsProfile100`. -/
instance instDecidablePredIsProfile100 : DecidablePred IsProfile100 :=
  fun c ↦ decidable_of_iff _ (isProfile100_def c).symm

/-- Decidability of `IsProfile211`. -/
instance instDecidablePredIsProfile211 : DecidablePred IsProfile211 :=
  fun c ↦ decidable_of_iff _ (isProfile211_def c).symm

/-- Decidability of `IsProfile220`. -/
instance instDecidablePredIsProfile220 : DecidablePred IsProfile220 :=
  fun c ↦ decidable_of_iff _ (isProfile220_def c).symm

/-- Decidability of `IsProfile200`. -/
instance instDecidablePredIsProfile200 : DecidablePred IsProfile200 :=
  fun c ↦ decidable_of_iff _ (isProfile200_def c).symm

/-- Decidability of `IsProfile110`. -/
instance instDecidablePredIsProfile110 : DecidablePred IsProfile110 :=
  fun c ↦ decidable_of_iff _ (isProfile110_def c).symm

/-- Decidability of `IsProfile221`. -/
instance instDecidablePredIsProfile221 : DecidablePred IsProfile221 :=
  fun c ↦ decidable_of_iff _ (isProfile221_def c).symm

/-- `IsProfile100 c` holds iff `(c 0 % 3, c 1 % 3, c 2 % 3)` is a permutation of `(1, 0, 0)`. -/
theorem isProfile100_iff_perms (c : Fin 3 → ℕ) :
    IsProfile100 c ↔
      (c 0 % 3 = 1 ∧ c 1 % 3 = 0 ∧ c 2 % 3 = 0) ∨
      (c 0 % 3 = 0 ∧ c 1 % 3 = 1 ∧ c 2 % 3 = 0) ∨
      (c 0 % 3 = 0 ∧ c 1 % 3 = 0 ∧ c 2 % 3 = 1) :=
  isTwoEqualProfile_iff_perms 1 0 c

/-- `IsProfile211 c` holds iff `(c 0 % 3, c 1 % 3, c 2 % 3)` is a permutation of `(2, 1, 1)`. -/
theorem isProfile211_iff_perms (c : Fin 3 → ℕ) :
    IsProfile211 c ↔
      (c 0 % 3 = 2 ∧ c 1 % 3 = 1 ∧ c 2 % 3 = 1) ∨
      (c 0 % 3 = 1 ∧ c 1 % 3 = 2 ∧ c 2 % 3 = 1) ∨
      (c 0 % 3 = 1 ∧ c 1 % 3 = 1 ∧ c 2 % 3 = 2) :=
  isTwoEqualProfile_iff_perms 2 1 c

/-- `IsProfile220 c` holds iff `(c 0 % 3, c 1 % 3, c 2 % 3)` is a permutation of `(0, 2, 2)`. -/
theorem isProfile220_iff_perms (c : Fin 3 → ℕ) :
    IsProfile220 c ↔
      (c 0 % 3 = 0 ∧ c 1 % 3 = 2 ∧ c 2 % 3 = 2) ∨
      (c 0 % 3 = 2 ∧ c 1 % 3 = 0 ∧ c 2 % 3 = 2) ∨
      (c 0 % 3 = 2 ∧ c 1 % 3 = 2 ∧ c 2 % 3 = 0) :=
  isTwoEqualProfile_iff_perms 0 2 c

/-- `IsProfile200 c` holds iff `(c 0 % 3, c 1 % 3, c 2 % 3)` is a permutation of `(2, 0, 0)`. -/
theorem isProfile200_iff_perms (c : Fin 3 → ℕ) :
    IsProfile200 c ↔
      (c 0 % 3 = 2 ∧ c 1 % 3 = 0 ∧ c 2 % 3 = 0) ∨
      (c 0 % 3 = 0 ∧ c 1 % 3 = 2 ∧ c 2 % 3 = 0) ∨
      (c 0 % 3 = 0 ∧ c 1 % 3 = 0 ∧ c 2 % 3 = 2) :=
  isTwoEqualProfile_iff_perms 2 0 c

/-- `IsProfile110 c` holds iff `(c 0 % 3, c 1 % 3, c 2 % 3)` is a permutation of `(0, 1, 1)`. -/
theorem isProfile110_iff_perms (c : Fin 3 → ℕ) :
    IsProfile110 c ↔
      (c 0 % 3 = 0 ∧ c 1 % 3 = 1 ∧ c 2 % 3 = 1) ∨
      (c 0 % 3 = 1 ∧ c 1 % 3 = 0 ∧ c 2 % 3 = 1) ∨
      (c 0 % 3 = 1 ∧ c 1 % 3 = 1 ∧ c 2 % 3 = 0) :=
  isTwoEqualProfile_iff_perms 0 1 c

/-- `IsProfile221 c` holds iff `(c 0 % 3, c 1 % 3, c 2 % 3)` is a permutation of `(1, 2, 2)`. -/
theorem isProfile221_iff_perms (c : Fin 3 → ℕ) :
    IsProfile221 c ↔
      (c 0 % 3 = 1 ∧ c 1 % 3 = 2 ∧ c 2 % 3 = 2) ∨
      (c 0 % 3 = 2 ∧ c 1 % 3 = 1 ∧ c 2 % 3 = 2) ∨
      (c 0 % 3 = 2 ∧ c 1 % 3 = 2 ∧ c 2 % 3 = 1) :=
  isTwoEqualProfile_iff_perms 1 2 c

private lemma isTwoEqualProfile_disjoint {a₁ b₁ a₂ b₂ : ℕ}
    (h : (a₁ ≠ a₂ ∧ a₁ ≠ b₂) ∨ (b₁ ≠ a₂ ∧ b₁ ≠ b₂)) (c : Fin 3 → ℕ) :
    ¬ (IsTwoEqualProfile a₁ b₁ c ∧ IsTwoEqualProfile a₂ b₂ c) := by
  rintro ⟨⟨i, hi, hj⟩, ⟨k, hk, hl⟩⟩
  have hmem : ∀ r : Fin 3, c r % 3 = a₂ ∨ c r % 3 = b₂ :=
    fun r ↦ if hr : r = k then Or.inl (hr ▸ hk) else Or.inr (hl r hr)
  rcases h with ⟨_, _⟩ | ⟨_, _⟩
  · rcases hmem i with _ | _ <;> omega
  · obtain ⟨j, hji⟩ : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
    have := hj j hji
    rcases hmem j with _ | _ <;> omega

/-- Pairwise disjointness among the three `N ≡ 1 (mod 3)` profile classes. -/
theorem isProfile_mod_one_pairwise_disjoint (c : Fin 3 → ℕ) :
    ¬ (IsProfile100 c ∧ IsProfile211 c) ∧
    ¬ (IsProfile100 c ∧ IsProfile220 c) ∧
    ¬ (IsProfile211 c ∧ IsProfile220 c) :=
  ⟨isTwoEqualProfile_disjoint (by decide) c, isTwoEqualProfile_disjoint (by decide) c,
   isTwoEqualProfile_disjoint (by decide) c⟩

/-- Every 3-part profile summing to `3 * n + 1` belongs to `IsProfile100`, `IsProfile211`, or
`IsProfile220`. -/
theorem profile_mod_one_partition {c : Fin 3 → ℕ} {n : ℕ} (hsum : ∑ i : Fin 3, c i = 3 * n + 1) :
    IsProfile100 c ∨ IsProfile211 c ∨ IsProfile220 c := by
  rw [Fin.sum_univ_three] at hsum
  have m0 := Nat.mod_lt (c 0) (by decide : 0 < 3)
  have m1 := Nat.mod_lt (c 1) (by decide : 0 < 3)
  have m2 := Nat.mod_lt (c 2) (by decide : 0 < 3)
  rw [isProfile100_iff_perms, isProfile211_iff_perms, isProfile220_iff_perms]
  interval_cases r0 : c 0 % 3 <;> interval_cases r1 : c 1 % 3 <;>
    interval_cases r2 : c 2 % 3 <;> omega

/-- Pairwise disjointness among the three `N ≡ 2 (mod 3)` profile classes. -/
theorem isProfile_mod_two_pairwise_disjoint (c : Fin 3 → ℕ) :
    ¬ (IsProfile200 c ∧ IsProfile110 c) ∧
    ¬ (IsProfile200 c ∧ IsProfile221 c) ∧
    ¬ (IsProfile110 c ∧ IsProfile221 c) :=
  ⟨isTwoEqualProfile_disjoint (by decide) c, isTwoEqualProfile_disjoint (by decide) c,
   isTwoEqualProfile_disjoint (by decide) c⟩

/-- Every 3-part profile summing to `3 * n + 2` belongs to `IsProfile200`, `IsProfile110`, or
`IsProfile221`. -/
theorem profile_mod_two_partition {c : Fin 3 → ℕ} {n : ℕ} (hsum : ∑ i : Fin 3, c i = 3 * n + 2) :
    IsProfile200 c ∨ IsProfile110 c ∨ IsProfile221 c := by
  rw [Fin.sum_univ_three] at hsum
  have m0 := Nat.mod_lt (c 0) (by decide : 0 < 3)
  have m1 := Nat.mod_lt (c 1) (by decide : 0 < 3)
  have m2 := Nat.mod_lt (c 2) (by decide : 0 < 3)
  rw [isProfile200_iff_perms, isProfile110_iff_perms, isProfile221_iff_perms]
  interval_cases r0 : c 0 % 3 <;> interval_cases r1 : c 1 % 3 <;>
    interval_cases r2 : c 2 % 3 <;> omega

/-! ### Word-level predicates for `N = 3 * n + 1` and `N = 3 * n + 2` -/

/-- Word predicate for Case `(1, 0, 0)` on `Fin (3 * n + 1) → Fin 3`. -/
def IsCase100 {n : ℕ} (w : Fin (3 * n + 1) → Fin 3) : Prop := IsProfile100 (letterCount w)

/-- Word predicate for Case `(2, 1, 1)` on `Fin (3 * n + 1) → Fin 3`. -/
def IsCase211 {n : ℕ} (w : Fin (3 * n + 1) → Fin 3) : Prop := IsProfile211 (letterCount w)

/-- Word predicate for Case `(2, 2, 0)` on `Fin (3 * n + 1) → Fin 3`. -/
def IsCase220 {n : ℕ} (w : Fin (3 * n + 1) → Fin 3) : Prop := IsProfile220 (letterCount w)

/-- Word predicate for Case `(2, 0, 0)` on `Fin (3 * n + 2) → Fin 3`. -/
def IsCase200 {n : ℕ} (w : Fin (3 * n + 2) → Fin 3) : Prop := IsProfile200 (letterCount w)

/-- Word predicate for Case `(1, 1, 0)` on `Fin (3 * n + 2) → Fin 3`. -/
def IsCase110 {n : ℕ} (w : Fin (3 * n + 2) → Fin 3) : Prop := IsProfile110 (letterCount w)

/-- Word predicate for Case `(2, 2, 1)` on `Fin (3 * n + 2) → Fin 3`. -/
def IsCase221 {n : ℕ} (w : Fin (3 * n + 2) → Fin 3) : Prop := IsProfile221 (letterCount w)

/-- Unfolding characterization of `IsCase100`. -/
theorem isCase100_def {n : ℕ} (w : Fin (3 * n + 1) → Fin 3) :
    IsCase100 w ↔ IsProfile100 (letterCount w) := by rfl

/-- Unfolding characterization of `IsCase211`. -/
theorem isCase211_def {n : ℕ} (w : Fin (3 * n + 1) → Fin 3) :
    IsCase211 w ↔ IsProfile211 (letterCount w) := by rfl

/-- Unfolding characterization of `IsCase220`. -/
theorem isCase220_def {n : ℕ} (w : Fin (3 * n + 1) → Fin 3) :
    IsCase220 w ↔ IsProfile220 (letterCount w) := by rfl

/-- Unfolding characterization of `IsCase200`. -/
theorem isCase200_def {n : ℕ} (w : Fin (3 * n + 2) → Fin 3) :
    IsCase200 w ↔ IsProfile200 (letterCount w) := by rfl

/-- Unfolding characterization of `IsCase110`. -/
theorem isCase110_def {n : ℕ} (w : Fin (3 * n + 2) → Fin 3) :
    IsCase110 w ↔ IsProfile110 (letterCount w) := by rfl

/-- Unfolding characterization of `IsCase221`. -/
theorem isCase221_def {n : ℕ} (w : Fin (3 * n + 2) → Fin 3) :
    IsCase221 w ↔ IsProfile221 (letterCount w) := by rfl

/-- Decidability of `IsCase100`. -/
instance instDecidablePredIsCase100 {n : ℕ} : DecidablePred (IsCase100 (n := n)) :=
  fun w ↦ decidable_of_iff _ (isCase100_def w).symm

/-- Decidability of `IsCase211`. -/
instance instDecidablePredIsCase211 {n : ℕ} : DecidablePred (IsCase211 (n := n)) :=
  fun w ↦ decidable_of_iff _ (isCase211_def w).symm

/-- Decidability of `IsCase220`. -/
instance instDecidablePredIsCase220 {n : ℕ} : DecidablePred (IsCase220 (n := n)) :=
  fun w ↦ decidable_of_iff _ (isCase220_def w).symm

/-- Decidability of `IsCase200`. -/
instance instDecidablePredIsCase200 {n : ℕ} : DecidablePred (IsCase200 (n := n)) :=
  fun w ↦ decidable_of_iff _ (isCase200_def w).symm

/-- Decidability of `IsCase110`. -/
instance instDecidablePredIsCase110 {n : ℕ} : DecidablePred (IsCase110 (n := n)) :=
  fun w ↦ decidable_of_iff _ (isCase110_def w).symm

/-- Decidability of `IsCase221`. -/
instance instDecidablePredIsCase221 {n : ℕ} : DecidablePred (IsCase221 (n := n)) :=
  fun w ↦ decidable_of_iff _ (isCase221_def w).symm

/-- Pairwise disjointness among the three word classes of length `3 * n + 1`. -/
theorem isCase_mod_one_pairwise_disjoint {n : ℕ} (w : Fin (3 * n + 1) → Fin 3) :
    ¬ (IsCase100 w ∧ IsCase211 w) ∧ ¬ (IsCase100 w ∧ IsCase220 w) ∧
    ¬ (IsCase211 w ∧ IsCase220 w) :=
  isProfile_mod_one_pairwise_disjoint (letterCount w)

/-- Every word of length `3 * n + 1` over `Fin 3` belongs to `IsCase100`, `IsCase211`, or
`IsCase220`. -/
theorem word_mod_one_partition {n : ℕ} (w : Fin (3 * n + 1) → Fin 3) :
    IsCase100 w ∨ IsCase211 w ∨ IsCase220 w :=
  profile_mod_one_partition (sum_letterCount w)

/-- Pairwise disjointness among the three word classes of length `3 * n + 2`. -/
theorem isCase_mod_two_pairwise_disjoint {n : ℕ} (w : Fin (3 * n + 2) → Fin 3) :
    ¬ (IsCase200 w ∧ IsCase110 w) ∧ ¬ (IsCase200 w ∧ IsCase221 w) ∧
    ¬ (IsCase110 w ∧ IsCase221 w) :=
  isProfile_mod_two_pairwise_disjoint (letterCount w)

/-- Every word of length `3 * n + 2` over `Fin 3` belongs to `IsCase200`, `IsCase110`, or
`IsCase221`. -/
theorem word_mod_two_partition {n : ℕ} (w : Fin (3 * n + 2) → Fin 3) :
    IsCase200 w ∨ IsCase110 w ∨ IsCase221 w :=
  profile_mod_two_partition (sum_letterCount w)

/-! ### Trinomial sum definitions and word-class cardinalities -/

/-- The Case `(1, 0, 0)` count $C_{100}(n)$ for length `N = 3 * n + 1`. -/
def count100 (n : ℕ) : ℕ :=
  3 * ∑ k ∈ Finset.finAntidiagonal 3 n, Nat.trinomial (3 * n + 1) (3 * k 0 + 1) (3 * k 1)

/-- The Case `(2, 1, 1)` count $C_{211}(n)$ for length `N = 3 * n + 1` (`0` at `n = 0`). -/
def count211 (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    3 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
      Nat.trinomial (3 * n + 1) (3 * k 0 + 2) (3 * k 1 + 1)

/-- The Case `(2, 2, 0)` count $C_{220}(n)$ for length `N = 3 * n + 1` (`0` at `n = 0`). -/
def count220 (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    3 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
      Nat.trinomial (3 * n + 1) (3 * k 0 + 2) (3 * k 1 + 2)

/-- The Case `(2, 0, 0)` count $C_{200}(n)$ for length `N = 3 * n + 2`. -/
def count200 (n : ℕ) : ℕ :=
  3 * ∑ k ∈ Finset.finAntidiagonal 3 n, Nat.trinomial (3 * n + 2) (3 * k 0 + 2) (3 * k 1)

/-- The Case `(1, 1, 0)` count $C_{110}(n)$ for length `N = 3 * n + 2`. -/
def count110 (n : ℕ) : ℕ :=
  3 * ∑ k ∈ Finset.finAntidiagonal 3 n, Nat.trinomial (3 * n + 2) (3 * k 0 + 1) (3 * k 1 + 1)

/-- The Case `(2, 2, 1)` count $C_{221}(n)$ for length `N = 3 * n + 2` (`0` at `n = 0`). -/
def count221 (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    3 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
      Nat.trinomial (3 * n + 2) (3 * k 0 + 2) (3 * k 1 + 2)

/-- Unfolding formula for `count100`. -/
theorem count100_def (n : ℕ) :
    count100 n =
      3 * ∑ k ∈ Finset.finAntidiagonal 3 n, Nat.trinomial (3 * n + 1) (3 * k 0 + 1) (3 * k 1) := by
  rfl

/-- Unfolding formula for `count211`. -/
theorem count211_def (n : ℕ) :
    count211 n = if n = 0 then 0 else
      3 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
        Nat.trinomial (3 * n + 1) (3 * k 0 + 2) (3 * k 1 + 1) := by rfl

/-- Unfolding formula for `count220`. -/
theorem count220_def (n : ℕ) :
    count220 n = if n = 0 then 0 else
      3 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
        Nat.trinomial (3 * n + 1) (3 * k 0 + 2) (3 * k 1 + 2) := by rfl

/-- Unfolding formula for `count200`. -/
theorem count200_def (n : ℕ) :
    count200 n =
      3 * ∑ k ∈ Finset.finAntidiagonal 3 n, Nat.trinomial (3 * n + 2) (3 * k 0 + 2) (3 * k 1) := by
  rfl

/-- Unfolding formula for `count110`. -/
theorem count110_def (n : ℕ) :
    count110 n =
      3 * ∑ k ∈ Finset.finAntidiagonal 3 n, Nat.trinomial (3 * n + 2) (3 * k 0 + 1) (3 * k 1 +
        1) := by
  rfl

/-- Unfolding formula for `count221`. -/
theorem count221_def (n : ℕ) :
    count221 n = if n = 0 then 0 else
      3 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
        Nat.trinomial (3 * n + 2) (3 * k 0 + 2) (3 * k 1 + 2) := by rfl

@[simp, grind =] theorem count211_zero : count211 0 = 0 := by simp [count211_def]
@[simp, grind =] theorem count220_zero : count220 0 = 0 := by simp [count220_def]
@[simp, grind =] theorem count221_zero : count221 0 = 0 := by simp [count221_def]

/-- Initial evaluation `count100 0 = 3`. -/
theorem count100_zero : count100 0 = 3 := by simp only [count100_def, Nat.trinomial_def]; decide

/-- Initial evaluation `count200 0 = 3`. -/
theorem count200_zero : count200 0 = 3 := by simp only [count200_def, Nat.trinomial_def]; decide

/-- Initial evaluation `count110 0 = 6`. -/
theorem count110_zero : count110 0 = 6 := by simp only [count110_def, Nat.trinomial_def]; decide

private lemma sum_trinomial_eq_sum_multinomial (m N a b d : ℕ) (hsum : a + b + d + 3 * m = N) :
    ∑ k ∈ Finset.finAntidiagonal 3 m, Nat.trinomial N (3 * k 0 + a) (3 * k 1 + b) =
      ∑ k ∈ Finset.finAntidiagonal 3 m,
        Nat.multinomial Finset.univ ![3 * k 0 + a, 3 * k 1 + b, 3 * k 2 + d] := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
  rw [Nat.trinomial_eq_multinomial (by omega)]
  refine Nat.multinomial_congr fun i _ ↦ ?_
  fin_cases i <;> simp
  omega

/-- Expression of `count100 n` in terms of `Nat.multinomial`. -/
theorem count100_eq_sum_multinomial (n : ℕ) :
    count100 n =
      3 * ∑ k ∈ Finset.finAntidiagonal 3 n,
        Nat.multinomial Finset.univ ![3 * k 0 + 1, 3 * k 1, 3 * k 2] := by
  rw [count100_def]; congr 1
  simpa only [Nat.add_zero] using sum_trinomial_eq_sum_multinomial n (3 * n + 1) 1 0 0 (by omega)

/-- Expression of `count211 n` in terms of `Nat.multinomial` for `1 ≤ n`. -/
theorem count211_eq_sum_multinomial {n : ℕ} (hn : 1 ≤ n) :
    count211 n =
      3 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
        Nat.multinomial Finset.univ ![3 * k 0 + 2, 3 * k 1 + 1, 3 * k 2 + 1] := by
  rw [count211_def, ite_eq_right_iff.mpr (by omega)]; congr 1
  exact sum_trinomial_eq_sum_multinomial (n - 1) (3 * n + 1) 2 1 1 (by omega)

/-- Expression of `count220 n` in terms of `Nat.multinomial` for `1 ≤ n`. -/
theorem count220_eq_sum_multinomial {n : ℕ} (hn : 1 ≤ n) :
    count220 n =
      3 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
        Nat.multinomial Finset.univ ![3 * k 0 + 2, 3 * k 1 + 2, 3 * k 2] := by
  rw [count220_def, ite_eq_right_iff.mpr (by omega)]; congr 1
  simpa only [Nat.add_zero] using
    sum_trinomial_eq_sum_multinomial (n - 1) (3 * n + 1) 2 2 0 (by omega)

/-- Expression of `count200 n` in terms of `Nat.multinomial`. -/
theorem count200_eq_sum_multinomial (n : ℕ) :
    count200 n =
      3 * ∑ k ∈ Finset.finAntidiagonal 3 n,
        Nat.multinomial Finset.univ ![3 * k 0 + 2, 3 * k 1, 3 * k 2] := by
  rw [count200_def]; congr 1
  simpa only [Nat.add_zero] using sum_trinomial_eq_sum_multinomial n (3 * n + 2) 2 0 0 (by omega)

/-- Expression of `count110 n` in terms of `Nat.multinomial`. -/
theorem count110_eq_sum_multinomial (n : ℕ) :
    count110 n =
      3 * ∑ k ∈ Finset.finAntidiagonal 3 n,
        Nat.multinomial Finset.univ ![3 * k 0 + 1, 3 * k 1 + 1, 3 * k 2] := by
  rw [count110_def]; congr 1
  simpa only [Nat.add_zero] using sum_trinomial_eq_sum_multinomial n (3 * n + 2) 1 1 0 (by omega)

/-- Expression of `count221 n` in terms of `Nat.multinomial` for `1 ≤ n`. -/
theorem count221_eq_sum_multinomial {n : ℕ} (hn : 1 ≤ n) :
    count221 n =
      3 * ∑ k ∈ Finset.finAntidiagonal 3 (n - 1),
        Nat.multinomial Finset.univ ![3 * k 0 + 2, 3 * k 1 + 2, 3 * k 2 + 1] := by
  rw [count221_def, ite_eq_right_iff.mpr (by omega)]; congr 1
  exact sum_trinomial_eq_sum_multinomial (n - 1) (3 * n + 2) 2 2 1 (by omega)

private lemma multinomial_comp_equiv (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → ℕ) :
    Nat.multinomial Finset.univ (f ∘ σ) = Nat.multinomial Finset.univ f := by
  simp only [Nat.multinomial, Function.comp_apply, Equiv.sum_comp σ f]
  congr 1; exact Equiv.prod_comp σ (fun i ↦ (f i)!)

private lemma card_words_filter_profile_gen (N : ℕ) (P : (Fin 3 → ℕ) → Prop) [DecidablePred P] :
    Fintype.card { w : Fin N → Fin 3 // P (letterCount w) } =
      ∑ c ∈ (Finset.finAntidiagonal 3 N).filter P, Nat.multinomial Finset.univ c := by
  classical
  let e : { w : Fin N → Fin 3 // P (letterCount w) } ≃
      Σ c : { c // c ∈ (Finset.finAntidiagonal 3 N).filter P },
        { w : Fin N → Fin 3 // ∀ i, letterCount w i = c.1 i } :=
    { toFun := fun w ↦ ⟨⟨letterCount w.1, Finset.mem_filter.mpr
        ⟨Finset.mem_finAntidiagonal.mpr (sum_letterCount w.1), w.2⟩⟩, w.1, fun _ ↦ rfl⟩
      invFun := fun p ↦ ⟨p.2.1, by
        have hlc : letterCount p.2.1 = p.1.1 := funext p.2.2
        rw [hlc]
        exact (Finset.mem_filter.mp p.1.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨c, hc⟩, ⟨w, hw⟩⟩ ↦ by
        have hlc : letterCount w = c := funext hw; subst hlc; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma,
    ← Finset.sum_coe_sort ((Finset.finAntidiagonal 3 N).filter P)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact card_words_with_letterCount_of_sum_eq
    (Finset.mem_finAntidiagonal.mp (Finset.mem_filter.mp c.2).1)

private lemma card_isTwoEqualProfile_zero {N a b : ℕ} (hN : N < a + 2 * b) :
    Fintype.card { w : Fin N → Fin 3 // IsTwoEqualProfile a b (letterCount w) } = 0 := by
  rw [card_words_filter_profile_gen]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  obtain ⟨hc_sum, ⟨i, hi, hj⟩⟩ := Finset.mem_filter.mp hc
  rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hc_sum
  have h0 := Nat.mod_le (c 0) 3; have h1 := Nat.mod_le (c 1) 3; have h2 := Nat.mod_le (c 2) 3
  fin_cases i <;> dsimp at hi
  · have := hj 1 (by decide); have := hj 2 (by decide); omega
  · have := hj 0 (by decide); have := hj 2 (by decide); omega
  · have := hj 0 (by decide); have := hj 1 (by decide); omega

private lemma card_isTwoEqualProfile {N m a b : ℕ} (ha : a < 3) (hb : b < 3) (hab : a ≠ b)
    (hN : N = 3 * m + (a + 2 * b)) :
    Fintype.card { w : Fin N → Fin 3 // IsTwoEqualProfile a b (letterCount w) } =
      3 * ∑ k ∈ Finset.finAntidiagonal 3 m,
        Nat.multinomial Finset.univ ![3 * k 0 + a, 3 * k 1 + b, 3 * k 2 + b] := by
  rw [card_words_filter_profile_gen]
  let base : (Fin 3 → ℕ) → Fin 3 → ℕ := fun k ↦ ![3 * k 0 + a, 3 * k 1 + b, 3 * k 2 + b]
  have hbase : ∀ k x, base k x = 3 * k x + if x = 0 then a else b := by
    intro k x; fin_cases x <;> rfl
  let g : Fin 3 × (Fin 3 → ℕ) → Fin 3 → ℕ := fun p j ↦ base p.2 (Equiv.swap (0 : Fin 3) p.1 j)
  have hbij :
      ∑ p ∈ (Finset.univ : Finset (Fin 3)) ×ˢ Finset.finAntidiagonal 3 m,
          Nat.multinomial Finset.univ (g p) =
        ∑ c ∈ (Finset.finAntidiagonal 3 N).filter (IsTwoEqualProfile a b),
          Nat.multinomial Finset.univ c := by
    refine Finset.sum_bij (fun p _ ↦ g p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨i, k⟩ hp
      have hk := (Finset.mem_finAntidiagonal.mp (Finset.mem_product.mp hp).2)
      rw [Fin.sum_univ_three] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_finAntidiagonal.mpr ?_, ⟨i, ?_, fun j hj ↦ ?_⟩⟩
      · change ∑ j : Fin 3, base k (Equiv.swap (0 : Fin 3) i j) = N
        rw [Equiv.sum_comp (Equiv.swap (0 : Fin 3) i) (base k), Fin.sum_univ_three]
        dsimp [base] at *; omega
      · dsimp [g]; rw [Equiv.swap_apply_right, hbase]; simp only [ite_true]; omega
      · dsimp [g]; rw [hbase]
        have hne0 : Equiv.swap (0 : Fin 3) i j ≠ 0 := fun h0 ↦
          hj ((Equiv.swap (0 : Fin 3) i).injective (h0.trans (Equiv.swap_apply_right 0 i).symm))
        simp only [hne0, ite_false]; omega
    · rintro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ h
      have hi : i₁ = i₂ := by
        by_contra hne
        have h12 := congrArg (· % 3) (congrFun h i₁)
        have hne0 : Equiv.swap (0 : Fin 3) i₂ i₁ ≠ 0 := fun h0 ↦
          hne ((Equiv.swap (0 : Fin 3) i₂).injective (h0.trans (Equiv.swap_apply_right 0 i₂).symm))
        dsimp [g] at h12
        rw [Equiv.swap_apply_right, hbase, hbase] at h12
        simp only [ite_true, hne0, ite_false] at h12; omega
      subst hi
      refine Prod.ext rfl (funext fun r ↦ ?_)
      have hr := congrFun h (Equiv.swap (0 : Fin 3) i₁ r)
      dsimp only [g] at hr
      simp only [Equiv.swap_apply_self, hbase] at hr
      split_ifs at hr
      · change k₁ r = k₂ r; omega
      · change k₁ r = k₂ r; omega
    · intro c hc
      obtain ⟨hc_sum, ⟨i, hi, hj⟩⟩ := Finset.mem_filter.mp hc
      rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hc_sum
      let k : Fin 3 → ℕ := fun r ↦ c (Equiv.swap (0 : Fin 3) i r) / 3
      have hmod_r : ∀ r : Fin 3, c (Equiv.swap (0 : Fin 3) i r) % 3 = if r = 0 then a else b :=
        fun r ↦ by
          by_cases hr : r = 0
          · subst hr; simpa [Equiv.swap_apply_left] using hi
          · simp only [hr, ite_false]
            exact hj _ fun h0 ↦ hr ((Equiv.swap (0 : Fin 3) i).injective
              (h0.trans (Equiv.swap_apply_left 0 i).symm))
      have hk_sum : ∑ r : Fin 3, k r = m := by
        have hsum_c : ∑ r : Fin 3, c (Equiv.swap (0 : Fin 3) i r) = N := by
          rw [Equiv.sum_comp (Equiv.swap (0 : Fin 3) i) c, Fin.sum_univ_three]; exact hc_sum
        have hm0 := hmod_r 0; have hm1 := hmod_r 1; have hm2 := hmod_r 2
        simp only [ite_true, Fin.reduceEq, ite_false] at hm0 hm1 hm2
        rw [Fin.sum_univ_three] at hsum_c ⊢; dsimp [k]; omega
      refine ⟨(i, k),
        Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_finAntidiagonal.mpr hk_sum⟩, ?_⟩
      ext j; dsimp only [g]; rw [hbase]
      dsimp only [k]; simp only [Equiv.swap_apply_self]
      have hm := hmod_r (Equiv.swap (0 : Fin 3) i j)
      rw [Equiv.swap_apply_self] at hm
      split_ifs at hm ⊢ <;> omega
  rw [← hbij, Finset.sum_product]
  have hconst : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      ∑ k ∈ Finset.finAntidiagonal 3 m, Nat.multinomial Finset.univ (g (i, k)) =
        ∑ k ∈ Finset.finAntidiagonal 3 m, Nat.multinomial Finset.univ (base k) := fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ multinomial_comp_equiv (Equiv.swap (0 : Fin 3) i) (base k)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private lemma sum_multinomial_swap02 (m a b : ℕ) :
    ∑ k ∈ Finset.finAntidiagonal 3 m,
        Nat.multinomial Finset.univ ![3 * k 0 + a, 3 * k 1 + b, 3 * k 2 + b] =
      ∑ k ∈ Finset.finAntidiagonal 3 m,
        Nat.multinomial Finset.univ ![3 * k 0 + b, 3 * k 1 + b, 3 * k 2 + a] := by
  refine Finset.sum_bij (fun k _ ↦ k ∘ Equiv.swap (0 : Fin 3) 2) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_finAntidiagonal] at hk ⊢
    change ∑ i, k (Equiv.swap (0 : Fin 3) 2 i) = m
    rw [Equiv.sum_comp (Equiv.swap (0 : Fin 3) 2) k]; exact hk
  · intro k₁ _ k₂ _ h; ext i
    simpa [Function.comp_apply, Equiv.swap_apply_self] using congrFun h (Equiv.swap (0 : Fin 3) 2 i)
  · intro k hk; refine ⟨k ∘ Equiv.swap (0 : Fin 3) 2, ?_, ?_⟩
    · rw [Finset.mem_finAntidiagonal] at hk ⊢
      change ∑ i, k (Equiv.swap (0 : Fin 3) 2 i) = m
      rw [Equiv.sum_comp (Equiv.swap (0 : Fin 3) 2) k]; exact hk
    · ext i; simp [Function.comp_apply, Equiv.swap_apply_self]
  · intro k _
    have hcomp :
        ![3 * (k ∘ Equiv.swap (0 : Fin 3) 2) 0 + b,
          3 * (k ∘ Equiv.swap (0 : Fin 3) 2) 1 + b,
          3 * (k ∘ Equiv.swap (0 : Fin 3) 2) 2 + a] =
          ![3 * k 0 + a, 3 * k 1 + b, 3 * k 2 + b] ∘ Equiv.swap (0 : Fin 3) 2 := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, multinomial_comp_equiv]

/-- The number of `(3 * n + 1)`-letter words over `Fin 3` in Case `(1, 0, 0)` equals
`count100 n`. -/
theorem card_isCase100_eq_count100 (n : ℕ) :
    Fintype.card { w : Fin (3 * n + 1) → Fin 3 // IsCase100 w } = count100 n := by
  rw [count100_eq_sum_multinomial]
  exact card_isTwoEqualProfile (by decide) (by decide) (by decide) rfl

/-- The number of `(3 * n + 1)`-letter words over `Fin 3` in Case `(2, 1, 1)` equals
`count211 n`. -/
theorem card_isCase211_eq_count211 (n : ℕ) :
    Fintype.card { w : Fin (3 * n + 1) → Fin 3 // IsCase211 w } = count211 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [count211_zero]; exact card_isTwoEqualProfile_zero (a := 2) (b := 1) (by decide)
  · rw [count211_eq_sum_multinomial hn]
    exact card_isTwoEqualProfile (by decide) (by decide) (by decide) (by omega)

/-- The number of `(3 * n + 1)`-letter words over `Fin 3` in Case `(2, 2, 0)` equals
`count220 n`. -/
theorem card_isCase220_eq_count220 (n : ℕ) :
    Fintype.card { w : Fin (3 * n + 1) → Fin 3 // IsCase220 w } = count220 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [count220_zero]; exact card_isTwoEqualProfile_zero (a := 0) (b := 2) (by decide)
  · have hsw := sum_multinomial_swap02 (n - 1) 0 2
    simp only [Nat.add_zero] at hsw
    rw [count220_eq_sum_multinomial hn, ← hsw]
    exact card_isTwoEqualProfile (by decide) (by decide) (by decide) (by omega)

/-- The number of `(3 * n + 2)`-letter words over `Fin 3` in Case `(2, 0, 0)` equals
`count200 n`. -/
theorem card_isCase200_eq_count200 (n : ℕ) :
    Fintype.card { w : Fin (3 * n + 2) → Fin 3 // IsCase200 w } = count200 n := by
  rw [count200_eq_sum_multinomial]
  exact card_isTwoEqualProfile (by decide) (by decide) (by decide) rfl

/-- The number of `(3 * n + 2)`-letter words over `Fin 3` in Case `(1, 1, 0)` equals
`count110 n`. -/
theorem card_isCase110_eq_count110 (n : ℕ) :
    Fintype.card { w : Fin (3 * n + 2) → Fin 3 // IsCase110 w } = count110 n := by
  have hsw := sum_multinomial_swap02 n 0 1
  simp only [Nat.add_zero] at hsw
  rw [count110_eq_sum_multinomial, ← hsw]
  exact card_isTwoEqualProfile (by decide) (by decide) (by decide) rfl

/-- The number of `(3 * n + 2)`-letter words over `Fin 3` in Case `(2, 2, 1)` equals
`count221 n`. -/
theorem card_isCase221_eq_count221 (n : ℕ) :
    Fintype.card { w : Fin (3 * n + 2) → Fin 3 // IsCase221 w } = count221 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [count221_zero]; exact card_isTwoEqualProfile_zero (a := 1) (b := 2) (by decide)
  · rw [count221_eq_sum_multinomial hn, ← sum_multinomial_swap02 (n - 1) 1 2]
    exact card_isTwoEqualProfile (by decide) (by decide) (by decide) (by omega)

private lemma card_partition_three {α : Type*} [Fintype α]
    (P1 P2 P3 : α → Prop) [DecidablePred P1] [DecidablePred P2] [DecidablePred P3]
    (hpart : ∀ x, P1 x ∨ P2 x ∨ P3 x) (h12 : ∀ x, ¬ (P1 x ∧ P2 x))
    (h13 : ∀ x, ¬ (P1 x ∧ P3 x)) (h23 : ∀ x, ¬ (P2 x ∧ P3 x)) :
    Fintype.card { x // P1 x } + Fintype.card { x // P2 x } + Fintype.card { x // P3 x } =
      Fintype.card α := by
  let e : α ≃ { x // P1 x } ⊕ { x // P2 x } ⊕ { x // P3 x } :=
    { toFun := fun x ↦
        if h1 : P1 x then Sum.inl ⟨x, h1⟩
        else if h2 : P2 x then Sum.inr (Sum.inl ⟨x, h2⟩)
        else Sum.inr (Sum.inr ⟨x, by
          rcases hpart x with h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact h⟩)
      invFun := fun s ↦ match s with
        | Sum.inl x => x.1
        | Sum.inr (Sum.inl x) => x.1
        | Sum.inr (Sum.inr x) => x.1
      left_inv := fun x ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨x, h1⟩ | ⟨x, h2⟩ | ⟨x, h3⟩
        · dsimp only; rw [dite_eq_left_of_eq_true (eq_true h1)]
        · have hn1 : ¬ P1 x := fun h ↦ h12 x ⟨h, h2⟩
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_left_of_eq_true (eq_true h2)]
        · have hn1 : ¬ P1 x := fun h ↦ h13 x ⟨h, h3⟩
          have hn2 : ¬ P2 x := fun h ↦ h23 x ⟨h, h3⟩
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_right_of_eq_false (eq_false hn2)] }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum]; omega

/-- The three `N ≡ 1 (mod 3)` word counts sum to `3 ^ (3 * n + 1)`. -/
theorem count100_add_count211_add_count220 (n : ℕ) :
    count100 n + count211 n + count220 n = 3 ^ (3 * n + 1) := by
  rw [← card_isCase100_eq_count100, ← card_isCase211_eq_count211, ← card_isCase220_eq_count220]
  simpa using card_partition_three (IsCase100 (n := n)) IsCase211 IsCase220
    word_mod_one_partition (fun w hw ↦ (isCase_mod_one_pairwise_disjoint w).1 hw)
    (fun w hw ↦ (isCase_mod_one_pairwise_disjoint w).2.1 hw)
    (fun w hw ↦ (isCase_mod_one_pairwise_disjoint w).2.2 hw)

/-- The three `N ≡ 2 (mod 3)` word counts sum to `3 ^ (3 * n + 2)`. -/
theorem count200_add_count110_add_count221 (n : ℕ) :
    count200 n + count110 n + count221 n = 3 ^ (3 * n + 2) := by
  rw [← card_isCase200_eq_count200, ← card_isCase110_eq_count110, ← card_isCase221_eq_count221]
  simpa using card_partition_three (IsCase200 (n := n)) IsCase110 IsCase221
    word_mod_two_partition (fun w hw ↦ (isCase_mod_two_pairwise_disjoint w).1 hw)
    (fun w hw ↦ (isCase_mod_two_pairwise_disjoint w).2.1 hw)
    (fun w hw ↦ (isCase_mod_two_pairwise_disjoint w).2.2 hw)

/-! ### Sections 3 and 4 one-letter extension combinatorial identities -/

private lemma fin_snoc_last {N : ℕ} (w : Fin N → Fin 3) (a : Fin 3) :
    (Fin.snoc w a : Fin (N + 1) → Fin 3) (Fin.last N) = a :=
  @Fin.snoc_last N (fun _ ↦ Fin 3) a w

private lemma fin_init_snoc {N : ℕ} (w : Fin N → Fin 3) (a : Fin 3) :
    Fin.init (Fin.snoc w a : Fin (N + 1) → Fin 3) = w :=
  @Fin.init_snoc N (fun _ ↦ Fin 3) a w

private lemma letterCount_snoc {N : ℕ} (w : Fin N → Fin 3) (a i : Fin 3) :
    letterCount (Fin.snoc w a) i = letterCount w i + if a = i then 1 else 0 := by
  classical
  simp only [letterCount_def, Finset.card_filter, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]

private lemma letterCount_snoc_self {N : ℕ} (w : Fin N → Fin 3) (a : Fin 3) :
    letterCount (Fin.snoc w a) a = letterCount w a + 1 := by simp [letterCount_snoc]

private lemma letterCount_snoc_ne {N : ℕ} (w : Fin N → Fin 3) {a i : Fin 3} (h : i ≠ a) :
    letterCount (Fin.snoc w a) i = letterCount w i := by simp [letterCount_snoc, h.symm]

private lemma letterCount_init_last {N : ℕ} (w' : Fin (N + 1) → Fin 3) :
    letterCount w' (w' (Fin.last N)) = letterCount (Fin.init w') (w' (Fin.last N)) + 1 := by
  have h := letterCount_snoc_self (Fin.init w') (w' (Fin.last N))
  rwa [Fin.snoc_init_self] at h

private lemma letterCount_init_ne {N : ℕ} (w' : Fin (N + 1) → Fin 3) {i : Fin 3}
    (h : i ≠ w' (Fin.last N)) : letterCount (Fin.init w') i = letterCount w' i := by
  have hs := letterCount_snoc_ne (Fin.init w') h
  rw [Fin.snoc_init_self] at hs; exact hs.symm

private lemma fin3_mod_inj {i₀ a : Fin 3} {b₀ : ℕ} (hai₀ : a ≠ i₀) {x y : Fin 3}
    (h : (if x = i₀ then (b₀ + 1) % 3 else if x = a then (b₀ + 2) % 3 else b₀) =
      (if y = i₀ then (b₀ + 1) % 3 else if y = a then (b₀ + 2) % 3 else b₀)) : x = y := by
  fin_cases x <;> fin_cases y <;> fin_cases i₀ <;> fin_cases a <;> simp_all <;> omega

private lemma fin3_ne_two_eq {x y i₀ a : Fin 3}
    (hx1 : x ≠ i₀) (hx2 : x ≠ a) (hy1 : y ≠ i₀) (hy2 : y ≠ a) (hia : a ≠ i₀) : x = y := by
  fin_cases x <;> fin_cases y <;> fin_cases i₀ <;> fin_cases a <;> simp_all

private def uniqueResidueIdx (c : Fin 3 → ℕ) (r : ℕ) : Fin 3 :=
  if c 0 % 3 = r then 0 else if c 1 % 3 = r then 1 else 2

private lemma uniqueResidueIdx_of_twoEqual {a b : ℕ} {c : Fin 3 → ℕ}
    (hab : a ≠ b) (hc : IsTwoEqualProfile a b c) :
    c (uniqueResidueIdx c a) % 3 = a ∧
      ∀ j : Fin 3, j ≠ uniqueResidueIdx c a → c j % 3 = b := by
  obtain ⟨i, hi, hj⟩ := hc
  have heq : uniqueResidueIdx c a = i := by
    fin_cases i <;> dsimp at hi
    · simp [uniqueResidueIdx, hi]
    · have h0 : c 0 % 3 ≠ a := by rw [hj 0 (by decide)]; exact hab.symm
      simp [uniqueResidueIdx, h0, hi]
    · have h0 : c 0 % 3 ≠ a := by rw [hj 0 (by decide)]; exact hab.symm
      have h1 : c 1 % 3 ≠ a := by rw [hj 1 (by decide)]; exact hab.symm
      simp [uniqueResidueIdx, h0, h1]
  rw [heq]; exact ⟨hi, hj⟩

private lemma uniqueResidueIdx_eq_of_twoEqual {a b : ℕ} {c : Fin 3 → ℕ}
    (hab : a ≠ b) (hc : IsTwoEqualProfile a b c) {i : Fin 3} (hi : c i % 3 = a) :
    uniqueResidueIdx c a = i := by
  obtain ⟨_, hj⟩ := uniqueResidueIdx_of_twoEqual hab hc
  by_contra hne; exact hab (hi.symm.trans (hj i (Ne.symm hne)))

private lemma uniqueResidueIdx_of_profileD {r : ℕ} (hr : r < 3) {c : Fin 3 → ℕ}
    (hc : IsProfileD c) :
    c (uniqueResidueIdx c r) % 3 = r ∧
      ∀ j : Fin 3, c j % 3 = r → j = uniqueResidueIdx c r := by
  have hc' := (isProfileD_iff c).mp hc
  have hbij : Function.Bijective
      (fun i : Fin 3 ↦ (⟨c i % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h ↦ hc' (congrArg Fin.val h), rfl⟩
  obtain ⟨i, hi⟩ := hbij.surjective ⟨r, hr⟩
  have hci : c i % 3 = r := congrArg Fin.val hi
  have heq : uniqueResidueIdx c r = i := by
    fin_cases i <;> dsimp at hci
    · simp [uniqueResidueIdx, hci]
    · have h0 : c 0 % 3 ≠ r := fun h ↦ absurd (hc' (h.trans hci.symm)) (by decide)
      simp [uniqueResidueIdx, h0, hci]
    · have h0 : c 0 % 3 ≠ r := fun h ↦ absurd (hc' (h.trans hci.symm)) (by decide)
      have h1 : c 1 % 3 ≠ r := fun h ↦ absurd (hc' (h.trans hci.symm)) (by decide)
      simp [uniqueResidueIdx, h0, h1]
  rw [heq]; exact ⟨hci, fun j hj ↦ hc' (hj.trans hci.symm)⟩

private lemma sec3_init_const {N b₀ : ℕ} (hb₀ : b₀ < 3) {w' : Fin (N + 1) → Fin 3}
    (hw' : IsTwoEqualProfile ((b₀ + 1) % 3) b₀ (letterCount w'))
    (ha : letterCount w' (w' (Fin.last N)) % 3 = (b₀ + 1) % 3) :
    ∀ i : Fin 3, letterCount (Fin.init w') i % 3 = b₀ := by
  obtain ⟨i₀, _, hj₀⟩ := hw'
  have hai₀ : w' (Fin.last N) = i₀ := by by_contra hne; have := hj₀ _ hne; omega
  intro i; by_cases hia : i = w' (Fin.last N)
  · have := letterCount_init_last w'; rw [hia]; omega
  · have := letterCount_init_ne w' hia; have := hj₀ i (hai₀ ▸ hia); omega

private lemma sec3_init_profileD {N b₀ : ℕ} {w' : Fin (N + 1) → Fin 3}
    (hw' : IsTwoEqualProfile ((b₀ + 1) % 3) b₀ (letterCount w'))
    (ha : letterCount w' (w' (Fin.last N)) % 3 ≠ (b₀ + 1) % 3) :
    IsProfileD (letterCount (Fin.init w')) ∧
      letterCount (Fin.init w') (w' (Fin.last N)) % 3 = (b₀ + 2) % 3 := by
  obtain ⟨i₀, hi₀, hj₀⟩ := hw'
  have hai₀ : w' (Fin.last N) ≠ i₀ := fun h ↦ ha (h ▸ hi₀)
  have hwa := hj₀ _ hai₀; have hlast := letterCount_init_last w'
  have hmod : ∀ z : Fin 3, letterCount (Fin.init w') z % 3 =
      if z = i₀ then (b₀ + 1) % 3
      else if z = w' (Fin.last N) then (b₀ + 2) % 3 else b₀ := fun z ↦ by
    split_ifs with hzi hza
    · rw [letterCount_init_ne w' (hzi ▸ hai₀.symm), hzi, hi₀]
    · rw [hza]; omega
    · rw [letterCount_init_ne w' hza, hj₀ z hzi]
  refine ⟨(isProfileD_iff _).mpr fun x y hxy ↦ ?_, by omega⟩
  dsimp only at hxy; rw [hmod x, hmod y] at hxy; exact fin3_mod_inj hai₀ hxy

private def equivSection3 (n b₀ : ℕ) (hb₀ : b₀ < 3) :
    { w' : Fin (3 * n + 1) → Fin 3 //
        IsTwoEqualProfile ((b₀ + 1) % 3) b₀ (letterCount w') } ≃
      ({ w : Fin (3 * n) → Fin 3 // ∀ i : Fin 3, letterCount w i % 3 = b₀ } × Fin 3) ⊕
        { w : Fin (3 * n) → Fin 3 // IsCaseD w } :=
  let a₀ := (b₀ + 1) % 3; let c₀ := (b₀ + 2) % 3
  have ha₀ : a₀ < 3 := Nat.mod_lt _ (by decide)
  have hc₀ : c₀ < 3 := Nat.mod_lt _ (by decide)
  have hac : a₀ ≠ c₀ := by dsimp [a₀, c₀]; omega
  { toFun := fun ⟨w', hw'⟩ ↦
      if ha : letterCount w' (w' (Fin.last (3 * n))) % 3 = a₀ then
        Sum.inl (⟨Fin.init w', sec3_init_const hb₀ hw' ha⟩, w' (Fin.last (3 * n)))
      else Sum.inr ⟨Fin.init w', (isCaseD_def _).mpr (sec3_init_profileD hw' ha).1⟩
    invFun := fun s ↦ match s with
      | Sum.inl (⟨w, hw⟩, a) => ⟨Fin.snoc w a, ⟨a, by
          rw [letterCount_snoc_self]; have := hw a; omega,
          fun j hj ↦ by rw [letterCount_snoc_ne w hj, hw j]⟩⟩
      | Sum.inr ⟨w, hw⟩ =>
          let a := uniqueResidueIdx (letterCount w) c₀
          let i₀ := uniqueResidueIdx (letterCount w) a₀
          have hcD := (isCaseD_def w).mp hw
          have ha_mod := (uniqueResidueIdx_of_profileD hc₀ hcD).1
          have hi₀_mod := (uniqueResidueIdx_of_profileD ha₀ hcD).1
          have hia : i₀ ≠ a := fun h ↦ by
            apply hac
            change letterCount w a % 3 = c₀ at ha_mod
            change letterCount w i₀ % 3 = a₀ at hi₀_mod; rw [← hi₀_mod, h, ha_mod]
          ⟨Fin.snoc w a, ⟨i₀, by rw [letterCount_snoc_ne w hia, hi₀_mod], fun j hj ↦ by
            by_cases hja : j = a
            · rw [hja, letterCount_snoc_self]; change letterCount w a % 3 = c₀ at ha_mod; omega
            · rw [letterCount_snoc_ne w hja]
              have hm := Nat.mod_lt (letterCount w j) (by decide : 0 < 3)
              have hja' : letterCount w j % 3 ≠ c₀ :=
                fun h ↦ hja ((uniqueResidueIdx_of_profileD hc₀ hcD).2 j h)
              have hji' : letterCount w j % 3 ≠ a₀ :=
                fun h ↦ hj ((uniqueResidueIdx_of_profileD ha₀ hcD).2 j h)
              omega⟩⟩
    left_inv := fun ⟨w', hw'⟩ ↦ by
      dsimp only; split_ifs with ha
      · exact Subtype.ext (Fin.snoc_init_self w')
      · have hD := sec3_init_profileD hw' ha
        have hidx := ((uniqueResidueIdx_of_profileD hc₀ hD.1).2 _ hD.2).symm
        apply Subtype.ext; dsimp only; rw [hidx, Fin.snoc_init_self]
    right_inv := fun s ↦ by
      rcases s with ⟨⟨w, hw⟩, a⟩ | ⟨w, hw⟩ <;> dsimp only
      · split_ifs with hcond
        · exact congrArg Sum.inl (Prod.ext (Subtype.ext (fin_init_snoc w a)) (fin_snoc_last w a))
        · exfalso; apply hcond; rw [fin_snoc_last, letterCount_snoc_self]; have := hw a; omega
      · have ha_mod := (uniqueResidueIdx_of_profileD hc₀ ((isCaseD_def w).mp hw)).1
        split_ifs with hcond
        · exfalso; rw [fin_snoc_last, letterCount_snoc_self] at hcond; omega
        · exact congrArg Sum.inr (Subtype.ext (fin_init_snoc w _)) }

private def pickOther (j₀ : Fin 3) (b : Bool) : Fin 3 := j₀ + if b then 2 else 1

private lemma pickOther_ne (j₀ : Fin 3) (b : Bool) : pickOther j₀ b ≠ j₀ := by
  fin_cases j₀ <;> cases b <;> decide

private lemma pickOther_not_self (j₀ : Fin 3) (b : Bool) :
    pickOther j₀ (!b) ≠ pickOther j₀ b := by fin_cases j₀ <;> cases b <;> decide

private lemma eq_pickOther_of_ne (j₀ z : Fin 3) (b : Bool) (h1 : z ≠ j₀)
    (h2 : z ≠ pickOther j₀ b) : z = pickOther j₀ (!b) := by
  fin_cases j₀ <;> cases b <;> fin_cases z <;> simp_all [pickOther]

private lemma pickOther_which (j₀ a : Fin 3) (h : a ≠ j₀) :
    pickOther j₀ (decide (a = j₀ + 2)) = a := by
  fin_cases j₀ <;> fin_cases a <;> simp_all [pickOther]

private lemma which_pickOther (j₀ : Fin 3) (b : Bool) :
    decide (pickOther j₀ b = j₀ + 2) = b := by fin_cases j₀ <;> cases b <;> decide

private lemma sec4_init_left {N b₀ : ℕ} {w'' : Fin (N + 1) → Fin 3}
    (hw'' : IsTwoEqualProfile ((b₀ + 2) % 3) b₀ (letterCount w''))
    (ha : letterCount w'' (w'' (Fin.last N)) % 3 = (b₀ + 2) % 3) :
    IsTwoEqualProfile ((b₀ + 1) % 3) b₀ (letterCount (Fin.init w'')) := by
  obtain ⟨i₀, _, hj₀⟩ := hw''
  have hai₀ : w'' (Fin.last N) = i₀ := by by_contra hne; have := hj₀ _ hne; omega
  have hlast := letterCount_init_last w''
  exact ⟨w'' (Fin.last N), by omega, fun j hj ↦ by rw [letterCount_init_ne w'' hj,
    hj₀ j (hai₀ ▸ hj)]⟩

private lemma sec4_init_right {N b₀ : ℕ} {w'' : Fin (N + 1) → Fin 3}
    (hw'' : IsTwoEqualProfile ((b₀ + 2) % 3) b₀ (letterCount w''))
    (ha : letterCount w'' (w'' (Fin.last N)) % 3 ≠ (b₀ + 2) % 3) :
    IsTwoEqualProfile b₀ ((b₀ + 2) % 3) (letterCount (Fin.init w'')) ∧
      w'' (Fin.last N) ≠ uniqueResidueIdx (letterCount (Fin.init w'')) b₀ := by
  obtain ⟨i₀, hi₀, hj₀⟩ := hw''
  have hai₀ : w'' (Fin.last N) ≠ i₀ := fun h ↦ ha (h ▸ hi₀)
  have hwa := hj₀ _ hai₀; have hlast := letterCount_init_last w''
  have hthird : ∃ j₀ : Fin 3, j₀ ≠ i₀ ∧ j₀ ≠ w'' (Fin.last N) := by
    generalize w'' (Fin.last N) = a at hai₀
    fin_cases i₀ <;> fin_cases a <;>
      first | exact absurd rfl hai₀ | exact ⟨0, by decide, by decide⟩ |
        exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  obtain ⟨j₀, hj₀i, hj₀a⟩ := hthird
  have hj₀_mod : letterCount (Fin.init w'') j₀ % 3 = b₀ := by
    rw [letterCount_init_ne w'' hj₀a, hj₀ j₀ hj₀i]
  have hprof : IsTwoEqualProfile b₀ ((b₀ + 2) % 3) (letterCount (Fin.init w'')) := by
    refine ⟨j₀, hj₀_mod, fun z hz ↦ ?_⟩
    by_cases hza : z = w'' (Fin.last N)
    · rw [hza]; omega
    · rw [letterCount_init_ne w'' hza, fin3_ne_two_eq hz hza hj₀i.symm hai₀.symm hj₀a.symm, hi₀]
  have hidx := uniqueResidueIdx_eq_of_twoEqual (by omega) hprof hj₀_mod
  exact ⟨hprof, by rw [hidx]; exact Ne.symm hj₀a⟩

private def equivSection4 (n b₀ : ℕ) :
    { w'' : Fin (3 * n + 2) → Fin 3 //
        IsTwoEqualProfile ((b₀ + 2) % 3) b₀ (letterCount w'') } ≃
      { w' : Fin (3 * n + 1) → Fin 3 //
          IsTwoEqualProfile ((b₀ + 1) % 3) b₀ (letterCount w') } ⊕
        ({ w' : Fin (3 * n + 1) → Fin 3 //
            IsTwoEqualProfile b₀ ((b₀ + 2) % 3) (letterCount w') } × Bool) :=
  let a₀ := (b₀ + 2) % 3; let m₀ := (b₀ + 1) % 3
  have hm₀b : m₀ ≠ b₀ := by dsimp [m₀]; omega
  have hba₀ : b₀ ≠ a₀ := by dsimp [a₀]; omega
  { toFun := fun ⟨w'', hw''⟩ ↦
      if ha : letterCount w'' (w'' (Fin.last (3 * n + 1))) % 3 = a₀ then
        Sum.inl ⟨Fin.init w'', sec4_init_left hw'' ha⟩
      else Sum.inr (⟨Fin.init w'', (sec4_init_right hw'' ha).1⟩,
        decide (w'' (Fin.last (3 * n + 1)) = uniqueResidueIdx (letterCount (Fin.init w'')) b₀ + 2))
    invFun := fun s ↦ match s with
      | Sum.inl ⟨w', hw'⟩ =>
          let a := uniqueResidueIdx (letterCount w') m₀
          have ha := uniqueResidueIdx_of_twoEqual hm₀b hw'
          ⟨Fin.snoc w' a, ⟨a, by
            rw [letterCount_snoc_self]
            have ha1 := ha.1; change letterCount w' a % 3 = m₀ at ha1; omega,
            fun j hj ↦ by rw [letterCount_snoc_ne w' hj, ha.2 j hj]⟩⟩
      | Sum.inr (⟨w', hw'⟩, flag) =>
          let j₀ := uniqueResidueIdx (letterCount w') b₀
          let a := pickOther j₀ flag; let i₀ := pickOther j₀ (!flag)
          have hj₀ := uniqueResidueIdx_of_twoEqual hba₀ hw'
          ⟨Fin.snoc w' a, ⟨i₀, by
            rw [letterCount_snoc_ne w' (pickOther_not_self j₀ flag),
              hj₀.2 i₀ (pickOther_ne j₀ (!flag))],
            fun z hz ↦ by
              by_cases hza : z = a
              · rw [hza, letterCount_snoc_self]; have := hj₀.2 a (pickOther_ne j₀ flag); omega
              · rw [letterCount_snoc_ne w' hza]
                have hzj₀ : z = j₀ := by
                  by_contra hzj; exact hz (eq_pickOther_of_ne j₀ z flag hzj hza)
                rw [hzj₀, hj₀.1]⟩⟩
    left_inv := fun ⟨w'', hw''⟩ ↦ by
      dsimp only; split_ifs with ha
      · have hL := sec4_init_left hw'' ha; have := letterCount_init_last w''
        have hmod : letterCount (Fin.init w'') (w'' (Fin.last (3 * n + 1))) % 3 = m₀ := by
          dsimp [m₀, a₀] at ha ⊢; omega
        apply Subtype.ext; dsimp only
        rw [uniqueResidueIdx_eq_of_twoEqual hm₀b hL hmod, Fin.snoc_init_self]
      · apply Subtype.ext; dsimp only
        rw [pickOther_which _ _ (sec4_init_right hw'' ha).2, Fin.snoc_init_self]
    right_inv := fun s ↦ by
      rcases s with ⟨w', hw'⟩ | ⟨⟨w', hw'⟩, flag⟩ <;> dsimp only
      · have ha_mod := (uniqueResidueIdx_of_twoEqual hm₀b hw').1
        split_ifs with hcond
        · exact congrArg Sum.inl (Subtype.ext (fin_init_snoc w' _))
        · exfalso; apply hcond; rw [fin_snoc_last, letterCount_snoc_self]; omega
      · have ha_mod := (uniqueResidueIdx_of_twoEqual hba₀ hw').2 _
          (pickOther_ne (uniqueResidueIdx (letterCount w') b₀) flag)
        split_ifs with hcond
        · exfalso; rw [fin_snoc_last, letterCount_snoc_self] at hcond; omega
        · refine congrArg Sum.inr (Prod.ext (Subtype.ext (fin_init_snoc w' _)) ?_)
          simp only [fin_init_snoc, fin_snoc_last]; exact which_pickOther _ flag }

private lemma card_section3 (n b₀ : ℕ) (hb₀ : b₀ < 3) :
    Fintype.card { w' : Fin (3 * n + 1) → Fin 3 //
        IsTwoEqualProfile ((b₀ + 1) % 3) b₀ (letterCount w') } =
      3 * Fintype.card { w : Fin (3 * n) → Fin 3 // ∀ i : Fin 3, letterCount w i % 3 = b₀ } +
        Fintype.card { w : Fin (3 * n) → Fin 3 // IsCaseD w } := by
  rw [Fintype.card_congr (equivSection3 n b₀ hb₀), Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin]; omega

private lemma card_section4 (n b₀ : ℕ) :
    Fintype.card { w'' : Fin (3 * n + 2) → Fin 3 //
        IsTwoEqualProfile ((b₀ + 2) % 3) b₀ (letterCount w'') } =
      Fintype.card { w' : Fin (3 * n + 1) → Fin 3 //
          IsTwoEqualProfile ((b₀ + 1) % 3) b₀ (letterCount w') } +
        2 * Fintype.card { w' : Fin (3 * n + 1) → Fin 3 //
            IsTwoEqualProfile b₀ ((b₀ + 2) % 3) (letterCount w') } := by
  rw [Fintype.card_congr (equivSection4 n b₀), Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool]; omega

private lemma card_subtype_eq_twoEqual {N a b : ℕ} (P : (Fin N → Fin 3) → Prop)
    [DecidablePred P] (hiff : ∀ w : Fin N → Fin 3, P w ↔ IsTwoEqualProfile a b (letterCount w)) :
    Fintype.card { w : Fin N → Fin 3 // P w } =
      Fintype.card { w : Fin N → Fin 3 // IsTwoEqualProfile a b (letterCount w) } :=
  Fintype.card_congr (Equiv.subtypeEquivRight hiff)

/-- Section 3.1: `count100 n = 3 * countA n + countD n`. -/
theorem count100_eq_three_mul_countA_add_countD (n : ℕ) :
    count100 n = 3 * countA n + countD n := by
  rw [← card_isCase100_eq_count100, ← card_isCaseA_eq_countA, ← card_isCaseD_eq_countD,
    card_subtype_eq_twoEqual (a := 1) (b := 0) IsCase100 (fun _ ↦ by rfl)]
  have heq : Fintype.card { w : Fin (3 * n) → Fin 3 // IsCaseA w } =
      Fintype.card { w : Fin (3 * n) → Fin 3 // ∀ i : Fin 3, letterCount w i % 3 = 0 } :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ by
      rw [isCaseA_iff]; exact forall_congr' fun _ ↦ Nat.dvd_iff_mod_eq_zero)
  rw [heq]; exact card_section3 n 0 (by decide)

/-- Section 3.2: `count211 n = 3 * countB n + countD n`. -/
theorem count211_eq_three_mul_countB_add_countD (n : ℕ) :
    count211 n = 3 * countB n + countD n := by
  rw [← card_isCase211_eq_count211, ← card_isCaseB_eq_countB, ← card_isCaseD_eq_countD,
    card_subtype_eq_twoEqual (a := 2) (b := 1) IsCase211 (fun _ ↦ by rfl)]
  have heq : Fintype.card { w : Fin (3 * n) → Fin 3 // IsCaseB w } =
      Fintype.card { w : Fin (3 * n) → Fin 3 // ∀ i : Fin 3, letterCount w i % 3 = 1 } :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ isCaseB_iff w)
  rw [heq]; exact card_section3 n 1 (by decide)

/-- Section 3.3: `count220 n = 3 * countC n + countD n`. -/
theorem count220_eq_three_mul_countC_add_countD (n : ℕ) :
    count220 n = 3 * countC n + countD n := by
  rw [← card_isCase220_eq_count220, ← card_isCaseC_eq_countC, ← card_isCaseD_eq_countD,
    card_subtype_eq_twoEqual (a := 0) (b := 2) IsCase220 (fun _ ↦ by rfl)]
  have heq : Fintype.card { w : Fin (3 * n) → Fin 3 // IsCaseC w } =
      Fintype.card { w : Fin (3 * n) → Fin 3 // ∀ i : Fin 3, letterCount w i % 3 = 2 } :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ isCaseC_iff w)
  rw [heq]; exact card_section3 n 2 (by decide)

/-- Section 4.1: `count200 n = count100 n + 2 * count220 n`. -/
theorem count200_eq_count100_add_two_mul_count220 (n : ℕ) :
    count200 n = count100 n + 2 * count220 n := by
  rw [← card_isCase200_eq_count200, ← card_isCase100_eq_count100, ← card_isCase220_eq_count220,
    card_subtype_eq_twoEqual (a := 2) (b := 0) IsCase200 (fun _ ↦ by rfl),
    card_subtype_eq_twoEqual (a := 1) (b := 0) IsCase100 (fun _ ↦ by rfl),
    card_subtype_eq_twoEqual (a := 0) (b := 2) IsCase220 (fun _ ↦ by rfl)]
  exact card_section4 n 0

/-- Section 4.2: `count110 n = 2 * count100 n + count211 n`. -/
theorem count110_eq_two_mul_count100_add_count211 (n : ℕ) :
    count110 n = 2 * count100 n + count211 n := by
  rw [← card_isCase110_eq_count110, ← card_isCase100_eq_count100, ← card_isCase211_eq_count211,
    card_subtype_eq_twoEqual (a := 0) (b := 1) IsCase110 (fun _ ↦ by rfl),
    card_subtype_eq_twoEqual (a := 1) (b := 0) IsCase100 (fun _ ↦ by rfl),
    card_subtype_eq_twoEqual (a := 2) (b := 1) IsCase211 (fun _ ↦ by rfl)]
  have h := card_section4 n 1; simp only [Nat.reduceAdd, Nat.reduceMod] at h; omega

/-- Section 4.3: `count221 n = 2 * count211 n + count220 n`. -/
theorem count221_eq_two_mul_count211_add_count220 (n : ℕ) :
    count221 n = 2 * count211 n + count220 n := by
  rw [← card_isCase221_eq_count221, ← card_isCase211_eq_count211, ← card_isCase220_eq_count220,
    card_subtype_eq_twoEqual (a := 1) (b := 2) IsCase221 (fun _ ↦ by rfl),
    card_subtype_eq_twoEqual (a := 2) (b := 1) IsCase211 (fun _ ↦ by rfl),
    card_subtype_eq_twoEqual (a := 0) (b := 2) IsCase220 (fun _ ↦ by rfl)]
  have h := card_section4 n 2; simp only [Nat.reduceAdd, Nat.reduceMod] at h; omega

end

end Papers.arxiv_2512_22362
