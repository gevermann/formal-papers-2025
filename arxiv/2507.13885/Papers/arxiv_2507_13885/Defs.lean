module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin, "Quantum
   Pattern Matching with Wildcards", arXiv:2507.13885, https://arxiv.org/abs/2507.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Pattern Matching with Wildcards: Core Definitions

Core combinatorial definitions for *Quantum Pattern Matching with Wildcards*
(Masoud Seddighin, Saeed Seddighin, `arXiv:2507.13885`, Sections 2–3):

- Strings with wildcards over an alphabet `Σ`, represented canonically as `Fin n → Option Alph`
  where `none` denotes the wildcard symbol `?` and `some a` denotes a regular character `a : Σ`.
- Character matching (`charMatch`), string matching (`stringMatch`), substring extraction
  (`subword`), match positions (`matchesAt`, `HasWildcardMatch`), mismatch counts
  (`mismatchCount`), and wildcard counts (`wildcardCount`, `totalWildcards`).
- The shifted matching array (`shiftBit`) and shifted matching sum (`shiftSum`) of Section 3
  (`main.tex:202-207`).

All declarations live in `namespace Papers.arxiv_2507_13885` and are universe-polymorphic in the
alphabet `Σ`.
-/

public section

namespace Papers.arxiv_2507_13885

open Finset

section CoreDefs

universe u

variable {Alph : Type u}

/-- Two symbols `x, y : Option Alph` match if they are equal or at least one of them is a wildcard
(`none`), corresponding to Section 2 of `arXiv:2507.13885` (`main.tex:195`). -/
@[expose] def charMatch (x y : Option Alph) : Prop :=
  x = none ∨ y = none ∨ x = y

instance instDecidableCharMatch [DecidableEq Alph] (x y : Option Alph) :
    Decidable (charMatch x y) := by
  unfold charMatch
  infer_instance

/-- Reflexivity of character matching. -/
@[simp] theorem charMatch_refl (x : Option Alph) : charMatch x x :=
  Or.inr (Or.inr rfl)

/-- A wildcard on the left matches every symbol. -/
@[simp] theorem charMatch_none_left (y : Option Alph) : charMatch none y :=
  Or.inl rfl

/-- A wildcard on the right matches every symbol. -/
@[simp] theorem charMatch_none_right (x : Option Alph) : charMatch x none :=
  Or.inr (Or.inl rfl)

/-- Two regular characters match iff they are equal. -/
@[simp] theorem charMatch_some_some (a b : Alph) : charMatch (some a) (some b) ↔ a = b := by
  simp [charMatch]

/-- Symmetry of character matching. -/
theorem charMatch_comm {x y : Option Alph} : charMatch x y ↔ charMatch y x := by
  simp only [charMatch, eq_comm]
  tauto

/-- If two non-wildcard symbols both match a third non-wildcard symbol, they are equal. -/
theorem eq_of_charMatch_of_ne_none {x y z : Option Alph} (hz : z ≠ none)
    (hxz : charMatch x z) (hyz : charMatch y z) (hx : x ≠ none) (hy : y ≠ none) : x = y := by
  rcases hxz with rfl | rfl | rfl
  · exact (hx rfl).elim
  · exact (hz rfl).elim
  · rcases hyz with rfl | rfl | rfl
    · exact (hy rfl).elim
    · exact (hz rfl).elim
    · rfl

/-- Two strings of equal length match iff their characters match at every index
(`main.tex:195`). -/
@[expose] def stringMatch {m : ℕ} (X Y : Fin m → Option Alph) : Prop :=
  ∀ j : Fin m, charMatch (X j) (Y j)

instance instDecidableStringMatch [DecidableEq Alph] {m : ℕ} (X Y : Fin m → Option Alph) :
    Decidable (stringMatch X Y) := by
  unfold stringMatch
  infer_instance

/-- Extract the contiguous length-`m` substring `A[i, i + m - 1]` of `A : Fin n → Option Alph`
for any valid starting offset `i` with `i + m ≤ n` (`main.tex:197`). -/
@[expose] def subword {n m : ℕ} (A : Fin n → Option Alph) (i : ℕ) (hi : i + m ≤ n) :
    Fin m → Option Alph :=
  fun j => A ⟨i + j.1, by omega⟩

@[simp] theorem subword_apply {n m : ℕ} (A : Fin n → Option Alph) (i : ℕ) (hi : i + m ≤ n)
    (j : Fin m) : subword A i hi j = A ⟨i + j.1, by omega⟩ := rfl

/-- The substring `A[i, i + m - 1]` matches the pattern `B` (`main.tex:195`). -/
@[expose] def matchesAt {n m : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph)
    (i : ℕ) (hi : i + m ≤ n) : Prop :=
  stringMatch (subword A i hi) B

instance instDecidableMatchesAt [DecidableEq Alph] {n m : ℕ}
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) (i : ℕ) (hi : i + m ≤ n) :
    Decidable (matchesAt A B i hi) := by
  unfold matchesAt
  infer_instance

/-- Pattern matching with wildcards decision predicate: there exists a starting index
`0 ≤ i ≤ n - m` such that `A[i, i + m - 1]` matches `B` (`main.tex:195`). -/
@[expose] def HasWildcardMatch {n m : ℕ} (A : Fin n → Option Alph)
    (B : Fin m → Option Alph) : Prop :=
  ∃ (i : ℕ) (hi : i + m ≤ n), matchesAt A B i hi

/-- Equivalent `Fin`-indexed characterization of `HasWildcardMatch` when `m ≤ n`. -/
theorem hasWildcardMatch_iff_fin {n m : ℕ} (hmn : m ≤ n)
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) :
    HasWildcardMatch A B ↔
      ∃ i : Fin (n - m + 1), matchesAt A B i.1 (by omega) := by
  constructor
  · rintro ⟨i, hi, hm⟩
    exact ⟨⟨i, by omega⟩, hm⟩
  · rintro ⟨i, hm⟩
    exact ⟨i.1, by omega, hm⟩

instance instDecidableHasWildcardMatch [DecidableEq Alph] {n m : ℕ}
    (A : Fin n → Option Alph) (B : Fin m → Option Alph) : Decidable (HasWildcardMatch A B) := by
  by_cases hmn : m ≤ n
  · exact decidable_of_iff' _ (hasWildcardMatch_iff_fin hmn A B)
  · exact isFalse (fun ⟨_, hi, _⟩ => hmn (by omega))

/-- Number of mismatches between two equal-length strings `X` and `Y` (`main.tex:195`). -/
@[expose] def mismatchCount [DecidableEq Alph] {m : ℕ} (X Y : Fin m → Option Alph) : ℕ :=
  #{j : Fin m | ¬ charMatch (X j) (Y j)}

/-- `mismatchCount` equals the cardinality of mismatching indices. -/
theorem mismatchCount_eq_card [DecidableEq Alph] {m : ℕ} (X Y : Fin m → Option Alph) :
    mismatchCount X Y = #{j : Fin m | ¬ charMatch (X j) (Y j)} := rfl

/-- A pair of equal-length strings match iff they have zero mismatches. -/
theorem mismatchCount_eq_zero_iff [DecidableEq Alph] {m : ℕ} (X Y : Fin m → Option Alph) :
    mismatchCount X Y = 0 ↔ stringMatch X Y := by
  simp only [mismatchCount, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_not,
    stringMatch]

/-- `mismatchCount` is at most the string length `m`. -/
theorem mismatchCount_le [DecidableEq Alph] {m : ℕ} (X Y : Fin m → Option Alph) :
    mismatchCount X Y ≤ m := by
  calc mismatchCount X Y ≤ (univ : Finset (Fin m)).card := card_filter_le _ _
    _ = m := by simp

/-- Number of wildcard (`none`) positions in a string `X : Fin n → Option Alph` (`main.tex:193`). -/
@[expose] def wildcardCount {n : ℕ} (X : Fin n → Option Alph) : ℕ :=
  #{i : Fin n | X i = none}

/-- `wildcardCount` equals the cardinality of wildcard positions. -/
theorem wildcardCount_eq_card {n : ℕ} (X : Fin n → Option Alph) :
    wildcardCount X = #{i : Fin n | X i = none} := rfl

/-- Total number of wildcards in text `A` and pattern `B` (`main.tex:193`). -/
@[expose] def totalWildcards {n m : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph) : ℕ :=
  wildcardCount A + wildcardCount B

/-- `totalWildcards A B` splits as the sum of wildcard counts in `A` and `B`. -/
theorem totalWildcards_eq_add {n m : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph) :
    totalWildcards A B = wildcardCount A + wildcardCount B := rfl

/-- `wildcardCount` is at most the string length `n`. -/
theorem wildcardCount_le {n : ℕ} (X : Fin n → Option Alph) : wildcardCount X ≤ n := by
  calc wildcardCount X ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
    _ = n := by simp

/-- `totalWildcards A B ≤ n + m`. -/
theorem totalWildcards_le {n m : ℕ} (A : Fin n → Option Alph) (B : Fin m → Option Alph) :
    totalWildcards A B ≤ n + m :=
  Nat.add_le_add (wildcardCount_le A) (wildcardCount_le B)

/-- The `i`-th entry of the shifted matching array `S(X, d)` of size `m - d` (`main.tex:202-206`):
`false` (`0`) if `X_i = X_{i+d}` and `X_i ≠ ?`, and `true` (`1`) if `X_i = ?` or `X_{i+d} = ?` or
`X_i ≠ X_{i+d}`. -/
@[expose] def shiftBit [DecidableEq Alph] {m : ℕ} (X : Fin m → Option Alph) (d : ℕ)
    (i : Fin (m - d)) : Bool :=
  decide (X ⟨i.1, by omega⟩ = none ∨ X ⟨i.1 + d, by omega⟩ = none ∨
    X ⟨i.1, by omega⟩ ≠ X ⟨i.1 + d, by omega⟩)

/-- Characterization of `shiftBit X d i = true`. -/
theorem shiftBit_eq_true_iff [DecidableEq Alph] {m : ℕ} (X : Fin m → Option Alph) (d : ℕ)
    (i : Fin (m - d)) :
    shiftBit X d i = true ↔
      X ⟨i.1, by omega⟩ = none ∨ X ⟨i.1 + d, by omega⟩ = none ∨
        X ⟨i.1, by omega⟩ ≠ X ⟨i.1 + d, by omega⟩ := by
  simp [shiftBit]

/-- Characterization of `shiftBit X d i = false` (`main.tex:204`): `X_i = X_{i+d}` and
`X_i ≠ ?` (hence also `X_{i+d} ≠ ?`). -/
theorem shiftBit_eq_false_iff [DecidableEq Alph] {m : ℕ} (X : Fin m → Option Alph) (d : ℕ)
    (i : Fin (m - d)) :
    shiftBit X d i = false ↔
      X ⟨i.1, by omega⟩ ≠ none ∧ X ⟨i.1, by omega⟩ = X ⟨i.1 + d, by omega⟩ := by
  simp only [shiftBit, decide_eq_false_iff_not, not_or, not_ne_iff]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, h3 ▸ h1, h3⟩

/-- The shifted matching sum `∑_{i=0}^{m-d-1} S(X, d)_i` (`main.tex:207`). -/
@[expose] def shiftSum [DecidableEq Alph] {m : ℕ} (X : Fin m → Option Alph) (d : ℕ) : ℕ :=
  #{i : Fin (m - d) | shiftBit X d i = true}

/-- `shiftSum X d` equals the cardinality of `true` entries of `shiftBit X d`. -/
theorem shiftSum_eq_card [DecidableEq Alph] {m : ℕ} (X : Fin m → Option Alph) (d : ℕ) :
    shiftSum X d = #{i : Fin (m - d) | shiftBit X d i = true} := rfl

/-- `shiftSum X d` equals the `0`/`1` sum over `Fin (m - d)`. -/
theorem shiftSum_eq_sum [DecidableEq Alph] {m : ℕ} (X : Fin m → Option Alph) (d : ℕ) :
    shiftSum X d = ∑ i : Fin (m - d), if shiftBit X d i = true then 1 else 0 := by
  rw [shiftSum, card_filter]

/-- `shiftSum X d ≤ m - d`. -/
theorem shiftSum_le [DecidableEq Alph] {m : ℕ} (X : Fin m → Option Alph) (d : ℕ) :
    shiftSum X d ≤ m - d := by
  calc shiftSum X d ≤ (univ : Finset (Fin (m - d))).card := card_filter_le _ _
    _ = m - d := by simp

/-- Partial shifted matching sum of `A` over the window `[i, i + m - d - 1]`
(used in Lemma 2, `main.tex:247`). -/
@[expose] def windowShiftSum [DecidableEq Alph] {n m : ℕ} (A : Fin n → Option Alph) (d i : ℕ)
    (hi : i + m ≤ n) : ℕ :=
  #{j : Fin (m - d) | shiftBit A d ⟨i + j.1, by omega⟩ = true}

/-- `windowShiftSum` equals the cardinality of `true` entries in `[i, i + m - d - 1]`. -/
theorem windowShiftSum_eq_card [DecidableEq Alph] {n m : ℕ} (A : Fin n → Option Alph) (d i : ℕ)
    (hi : i + m ≤ n) :
    windowShiftSum A d i hi = #{j : Fin (m - d) | shiftBit A d ⟨i + j.1, by omega⟩ = true} := rfl

/-- `windowShiftSum` equals the explicit `0`/`1` sum `∑_{j=0}^{m-d-1} S(A, d)_{i+j}`. -/
theorem windowShiftSum_eq_sum [DecidableEq Alph] {n m : ℕ} (A : Fin n → Option Alph) (d i : ℕ)
    (hi : i + m ≤ n) :
    windowShiftSum A d i hi =
      ∑ j : Fin (m - d), if shiftBit A d ⟨i + j.1, by omega⟩ = true then 1 else 0 := by
  rw [windowShiftSum, card_filter]

/-- Counting bound: the number of indices `j : Fin (m - d)` such that `X_j = ?` or `X_{j+d} = ?`
is at most `2 * wildcardCount X`. -/
theorem card_shift_wildcard_le {m : ℕ} (X : Fin m → Option Alph) (d : ℕ) :
    #{j : Fin (m - d) | X ⟨j.1, by omega⟩ = none ∨ X ⟨j.1 + d, by omega⟩ = none} ≤
      2 * wildcardCount X := by
  have hsub :
      (univ.filter fun j : Fin (m - d) =>
        X ⟨j.1, by omega⟩ = none ∨ X ⟨j.1 + d, by omega⟩ = none) ⊆
      (univ.filter fun j : Fin (m - d) => X ⟨j.1, by omega⟩ = none) ∪
        (univ.filter fun j : Fin (m - d) => X ⟨j.1 + d, by omega⟩ = none) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
    exact hj
  have h1 :
      #{j : Fin (m - d) | X ⟨j.1, by omega⟩ = none} ≤ wildcardCount X := by
    refine card_le_card_of_injOn (fun j : Fin (m - d) => (⟨j.1, by omega⟩ : Fin m)) ?_ ?_
    · intro j hj
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
      exact hj
    · intro a _ b _ hab
      dsimp only at hab
      exact Fin.ext (Fin.mk.inj hab)
  have h2 :
      #{j : Fin (m - d) | X ⟨j.1 + d, by omega⟩ = none} ≤ wildcardCount X := by
    refine card_le_card_of_injOn (fun j : Fin (m - d) => (⟨j.1 + d, by omega⟩ : Fin m)) ?_ ?_
    · intro j hj
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
      exact hj
    · intro a _ b _ hab
      dsimp only at hab
      have hval : a.1 + d = b.1 + d := congrArg Fin.val hab
      exact Fin.ext (by omega)
  calc #{j : Fin (m - d) | X ⟨j.1, by omega⟩ = none ∨ X ⟨j.1 + d, by omega⟩ = none}
      ≤ ((univ.filter fun j : Fin (m - d) => X ⟨j.1, by omega⟩ = none) ∪
          (univ.filter fun j : Fin (m - d) => X ⟨j.1 + d, by omega⟩ = none)).card :=
        card_le_card hsub
    _ ≤ #{j : Fin (m - d) | X ⟨j.1, by omega⟩ = none} +
          #{j : Fin (m - d) | X ⟨j.1 + d, by omega⟩ = none} := card_union_le _ _
    _ ≤ wildcardCount X + wildcardCount X := Nat.add_le_add h1 h2
    _ = 2 * wildcardCount X := by omega

/-- Counting bound: the number of indices `j : Fin (m - d)` such that `A_{i+j} = ?` or
`A_{i+j+d} = ?` is at most `2 * wildcardCount A`. -/
theorem card_window_shift_wildcard_le {n m : ℕ} (A : Fin n → Option Alph) (d i : ℕ)
    (hi : i + m ≤ n) :
    #{j : Fin (m - d) |
      A ⟨i + j.1, by omega⟩ = none ∨ A ⟨i + j.1 + d, by omega⟩ = none} ≤
      2 * wildcardCount A := by
  have hsub :
      (univ.filter fun j : Fin (m - d) =>
        A ⟨i + j.1, by omega⟩ = none ∨ A ⟨i + j.1 + d, by omega⟩ = none) ⊆
      (univ.filter fun j : Fin (m - d) => A ⟨i + j.1, by omega⟩ = none) ∪
        (univ.filter fun j : Fin (m - d) => A ⟨i + j.1 + d, by omega⟩ = none) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
    exact hj
  have h1 :
      #{j : Fin (m - d) | A ⟨i + j.1, by omega⟩ = none} ≤ wildcardCount A := by
    refine card_le_card_of_injOn (fun j : Fin (m - d) => (⟨i + j.1, by omega⟩ : Fin n)) ?_ ?_
    · intro j hj
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
      exact hj
    · intro a _ b _ hab
      dsimp only at hab
      have hval : i + a.1 = i + b.1 := congrArg Fin.val hab
      exact Fin.ext (by omega)
  have h2 :
      #{j : Fin (m - d) | A ⟨i + j.1 + d, by omega⟩ = none} ≤ wildcardCount A := by
    refine card_le_card_of_injOn (fun j : Fin (m - d) => (⟨i + j.1 + d, by omega⟩ : Fin n)) ?_ ?_
    · intro j hj
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
      exact hj
    · intro a _ b _ hab
      dsimp only at hab
      have hval : i + a.1 + d = i + b.1 + d := congrArg Fin.val hab
      exact Fin.ext (by omega)
  calc #{j : Fin (m - d) | A ⟨i + j.1, by omega⟩ = none ∨ A ⟨i + j.1 + d, by omega⟩ = none}
      ≤ ((univ.filter fun j : Fin (m - d) => A ⟨i + j.1, by omega⟩ = none) ∪
          (univ.filter fun j : Fin (m - d) => A ⟨i + j.1 + d, by omega⟩ = none)).card :=
        card_le_card hsub
    _ ≤ #{j : Fin (m - d) | A ⟨i + j.1, by omega⟩ = none} +
          #{j : Fin (m - d) | A ⟨i + j.1 + d, by omega⟩ = none} := card_union_le _ _
    _ ≤ wildcardCount A + wildcardCount A := Nat.add_le_add h1 h2
    _ = 2 * wildcardCount A := by omega

end CoreDefs

end Papers.arxiv_2507_13885
