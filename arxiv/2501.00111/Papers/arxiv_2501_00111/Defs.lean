module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Cunha, Mário Medina, "Binary Jumbled
   Indexing: Suffix tree histogram", arXiv:2501.00111, https://arxiv.org/abs/2501.00111.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Basic
import CslibFrontier.Foundations.Data.List.Extract
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Binary Jumbled Indexing (`arXiv:2501.00111`)

This module defines the fundamental mathematical objects from Sections 1–3 of Luís Cunha and
Mário Medina, *Binary Jumbled Indexing: Suffix tree histogram* (`arXiv:2501.00111`):

- Parikh vectors and Parikh sets for arbitrary finite alphabets and for binary strings
  (`List Bool`, with `false` representing `0` and `true` representing `1`).
- Maximum and minimum occurrence tables (`maxOnes`, `minOnes`, `maxZeros`, `minZeros`) for
  factors of each length `l ≤ w.length`.
- The binary interval property, complement duality (`maxZeros w l = l - minOnes w l`),
  unit-step monotonicity (`T[l] ≤ T[l + 1] ≤ T[l] + 1`), and subadditivity.
- Prefix normal words (`IsPrefixNormal`, `IsOnePrefixNormal`, `IsZeroPrefixNormal`) and the
  unique prefix normal form (`prefixNormalForm`) coinciding with the bit-encoded index table.
- Run-length encoding (`rle`, `decodeRle`, `runLengths`), the run count `numOneRuns` ($\rho$),
  and maximal run-enclosing factors (`IsMaximalRunFactor`).
-/

public section

namespace Papers.arxiv_2501_00111

/-! ### Factors and `List.extract` -/

/-- A list `u` is a factor (infix) of `w` if and only if it arises as a contiguous slice
`w.extract i (i + u.length)` with `i + u.length ≤ w.length`. -/
theorem isInfix_iff_exists_extract {α : Type*} {u w : List α} :
    u <:+: w ↔ ∃ i, i + u.length ≤ w.length ∧ w.extract i (i + u.length) = u := by
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, by simp, ?_⟩
    rw [List.extract_eq_take_drop, List.append_assoc,
      List.drop_append_of_le_length (le_refl _)]
    simp
  · rintro ⟨i, _, h⟩
    rw [← h]
    exact List.extract_isInfix w i (i + u.length)

/-- Length of a general slice `w.extract i j`. -/
theorem length_extract_le {α : Type*} (w : List α) (i j : ℕ) :
    (w.extract i j).length ≤ j - i := by
  rw [List.extract_eq_take_drop, List.length_take]
  exact Nat.min_le_left _ _

/-- Length of an in-bounds slice `w.extract i j` with `j ≤ w.length`. -/
theorem length_extract_of_le {α : Type*} (w : List α) {i j : ℕ} (hj : j ≤ w.length) :
    (w.extract i j).length = j - i := by
  rw [List.extract_eq_take_drop, List.length_take, List.length_drop]
  omega

/-- Length of an in-bounds slice `w.extract i (i + l)`. -/
theorem length_extract_add {α : Type*} (w : List α) {i l : ℕ} (h : i + l ≤ w.length) :
    (w.extract i (i + l)).length = l := by
  rw [length_extract_of_le w h]
  omega

/-- Counting `false` and `true` in a binary word sums to its length. -/
theorem count_false_add_count_true (u : List Bool) :
    u.count false + u.count true = u.length := by
  induction u with
  | nil => simp
  | cons b t ih =>
    cases b <;> simp <;> omega

/-- Counting a bit `b` and its negation `!b` in a binary word sums to its length. -/
theorem count_add_count_not (b : Bool) (u : List Bool) :
    u.count b + u.count (!b) = u.length := by
  cases b
  · simpa using count_false_add_count_true u
  · simpa [Nat.add_comm] using count_false_add_count_true u

/-- Counting a bit in a slice `w.extract i j` equals the difference of prefix counts. -/
theorem count_extract_eq_sub (b : Bool) (w : List Bool) {i j : ℕ} (hij : i ≤ j) :
    (w.extract i j).count b = (w.take j).count b - (w.take i).count b := by
  have hsplit : w.take j = w.take i ++ w.extract i j :=
    List.take_eq_take_append_extract w hij
  have hcount : (w.take j).count b = (w.take i).count b + (w.extract i j).count b := by
    rw [hsplit, List.count_append]
  omega

/-! ### Parikh Vectors and Parikh Sets -/

/-- The Parikh vector of a word `u` over an alphabet `α`, mapping each symbol `a` to its
multiplicity `u.count a` (Section 2, `main.tex:533`). -/
@[expose]
def parikhVectorOn {α : Type*} [DecidableEq α] (u : List α) : α → ℕ :=
  fun a ↦ u.count a

/-- The Parikh set `Π(w)` of all Parikh vectors of factors of `w` over an alphabet `α`
(Section 2, `main.tex:537`). -/
def parikhSetOn {α : Type*} [DecidableEq α] (w : List α) : Set (α → ℕ) :=
  {π | ∃ u, u <:+: w ∧ parikhVectorOn u = π}

/-- Membership characterization for `parikhSetOn`. -/
theorem mem_parikhSetOn_iff {α : Type*} [DecidableEq α] {w : List α} {π : α → ℕ} :
    π ∈ parikhSetOn w ↔ ∃ u, u <:+: w ∧ parikhVectorOn u = π :=
  Iff.rfl

/-- Over a finite alphabet, the entries of a Parikh vector sum to the length of the word
(Section 2, `main.tex:523`). -/
theorem sum_parikhVectorOn {α : Type*} [Fintype α] [DecidableEq α] (u : List α) :
    ∑ a : α, parikhVectorOn u a = u.length := by
  induction u with
  | nil => simp [parikhVectorOn]
  | cons x t ih =>
    simp only [parikhVectorOn, List.count_cons, List.length_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih]
    simp [beq_iff_eq]

/-- The map from factors of `w` to its Parikh set `parikhSetOn w` is surjective
(Section 2, `main.tex:540`). -/
theorem surjective_parikhVectorOn {α : Type*} [DecidableEq α] (w : List α) :
    Function.Surjective (fun u : {u : List α // u <:+: w} ↦
      (⟨parikhVectorOn u.1, mem_parikhSetOn_iff.mpr ⟨u.1, u.2, rfl⟩⟩ : parikhSetOn w)) := by
  rintro ⟨π, hπ⟩
  rcases mem_parikhSetOn_iff.mp hπ with ⟨u, hu, rfl⟩
  exact ⟨⟨u, hu⟩, rfl⟩

/-- The binary Parikh vector `(a, b)` of a binary word `u`, recording `(number of 0s, number of 1s)`
(Section 2, `main.tex:523`). -/
@[expose]
def parikhVector (u : List Bool) : ℕ × ℕ :=
  (u.count false, u.count true)

/-- The binary Parikh set `Π(w)` of all `(a, b)` such that `w` has a factor with `a` zeros and
`b` ones (Section 1, `main.tex:478`; Section 2, `main.tex:525`). -/
def parikhSet (w : List Bool) : Set (ℕ × ℕ) :=
  {p | ∃ u, u <:+: w ∧ parikhVector u = p}

/-- Membership characterization for `parikhSet`. -/
theorem mem_parikhSet_iff_exists {w : List Bool} {p : ℕ × ℕ} :
    p ∈ parikhSet w ↔ ∃ u, u <:+: w ∧ parikhVector u = p :=
  Iff.rfl

/-- The components of a binary Parikh vector sum to the word length. -/
theorem parikhVector_fst_add_snd (u : List Bool) :
    (parikhVector u).1 + (parikhVector u).2 = u.length :=
  count_false_add_count_true u

/-- Concatenation adds binary Parikh vectors componentwise. -/
theorem parikhVector_append (u v : List Bool) :
    parikhVector (u ++ v) =
      ((parikhVector u).1 + (parikhVector v).1, (parikhVector u).2 + (parikhVector v).2) := by
  simp [parikhVector, List.count_append]

/-- Reversing a binary word preserves its Parikh vector. -/
theorem parikhVector_reverse (u : List Bool) :
    parikhVector u.reverse = parikhVector u := by
  simp [parikhVector, List.count_reverse]

/-- Reversing both sides preserves the infix relation. -/
private theorem isInfix_reverse_iff {α : Type*} {u w : List α} :
    u.reverse <:+: w ↔ u <:+: w.reverse := by
  constructor
  · rintro ⟨s, t, hst⟩
    refine ⟨t.reverse, s.reverse, ?_⟩
    rw [← hst]
    simp [List.append_assoc]
  · rintro ⟨s, t, hst⟩
    refine ⟨t.reverse, s.reverse, ?_⟩
    have h := congrArg List.reverse hst
    simpa [List.append_assoc] using h

/-- Reversing a binary word preserves its Parikh set. -/
theorem parikhSet_reverse (w : List Bool) :
    parikhSet w.reverse = parikhSet w := by
  ext p
  simp only [mem_parikhSet_iff_exists]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.reverse, isInfix_reverse_iff.mpr hu, parikhVector_reverse u⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.reverse, ?_, parikhVector_reverse u⟩
    simpa using isInfix_reverse_iff.mp (by simpa using hu : u.reverse.reverse <:+: w)

/-! ### Index Tables (`T_{max_1}`, `T_{min_1}`, `T_{max_0}`, `T_{min_0}`) -/

/-- The maximum number of occurrences of bit `b` in any length-`l` factor of `w`
(for `l ≤ w.length`; returns `0` for `l > w.length`). -/
@[expose]
def maxCount (b : Bool) (w : List Bool) (l : ℕ) : ℕ :=
  (Finset.range (w.length + 1 - l)).sup fun i ↦ (w.extract i (i + l)).count b

/-- The minimum number of occurrences of bit `b` in any length-`l` factor of `w`
(for `l ≤ w.length`; returns `0` for `l > w.length`). -/
@[expose]
def minCount (b : Bool) (w : List Bool) (l : ℕ) : ℕ :=
  if h : l ≤ w.length then
    (Finset.range (w.length + 1 - l)).inf'
      (Finset.nonempty_range_iff.mpr (by omega))
      fun i ↦ (w.extract i (i + l)).count b
  else 0

/-- Maximum number of `1`s in a factor of `w` of length `l` (`T_{max_1}[l]`, `main.tex:550`). -/
abbrev maxOnes (w : List Bool) (l : ℕ) : ℕ :=
  maxCount true w l

/-- Minimum number of `1`s in a factor of `w` of length `l` (`T_{min_1}[l]`, `main.tex:550`). -/
abbrev minOnes (w : List Bool) (l : ℕ) : ℕ :=
  minCount true w l

/-- Maximum number of `0`s in a factor of `w` of length `l` (`T_{max_0}[l]`, `main.tex:563`). -/
abbrev maxZeros (w : List Bool) (l : ℕ) : ℕ :=
  maxCount false w l

/-- Minimum number of `0`s in a factor of `w` of length `l` (`T_{min_0}[l]`, `main.tex:563`). -/
abbrev minZeros (w : List Bool) (l : ℕ) : ℕ :=
  minCount false w l

/-- Every length-`0` factor has zero occurrences of `b`. -/
@[simp]
theorem maxCount_zero (b : Bool) (w : List Bool) : maxCount b w 0 = 0 := by
  unfold maxCount
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    simp
  · exact Nat.zero_le _

/-- Every length-`0` factor has zero occurrences of `b`. -/
@[simp]
theorem minCount_zero (b : Bool) (w : List Bool) : minCount b w 0 = 0 := by
  unfold minCount
  rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_le _))]
  have hmem : 0 ∈ Finset.range (w.length + 1 - 0) := by simp
  exact le_antisymm ((Finset.inf'_le _ hmem).trans (by simp)) (Nat.zero_le _)

/-- Every in-bounds slice `w.extract i (i + l)` has at most `maxCount b w l` occurrences of `b`. -/
theorem count_extract_le_maxCount (b : Bool) (w : List Bool) {i l : ℕ}
    (h : i + l ≤ w.length) :
    (w.extract i (i + l)).count b ≤ maxCount b w l := by
  unfold maxCount
  exact Finset.le_sup (f := fun i ↦ (w.extract i (i + l)).count b)
    (Finset.mem_range.mpr (by omega))

/-- Every in-bounds slice `w.extract i (i + l)` has at least `minCount b w l` occurrences of `b`. -/
theorem minCount_le_count_extract (b : Bool) (w : List Bool) {i l : ℕ}
    (h : i + l ≤ w.length) :
    minCount b w l ≤ (w.extract i (i + l)).count b := by
  unfold minCount
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  exact Finset.inf'_le (f := fun i ↦ (w.extract i (i + l)).count b)
    (Finset.mem_range.mpr (by omega))

/-- Every factor `u` of `w` has at most `maxCount b w u.length` occurrences of `b`. -/
theorem count_le_maxCount_of_isInfix (b : Bool) {u w : List Bool} (hu : u <:+: w) :
    u.count b ≤ maxCount b w u.length := by
  rcases isInfix_iff_exists_extract.mp hu with ⟨i, hi, hEq⟩
  simpa [hEq] using count_extract_le_maxCount b w hi

/-- Every factor `u` of `w` has at least `minCount b w u.length` occurrences of `b`. -/
theorem minCount_le_count_of_isInfix (b : Bool) {u w : List Bool} (hu : u <:+: w) :
    minCount b w u.length ≤ u.count b := by
  rcases isInfix_iff_exists_extract.mp hu with ⟨i, hi, hEq⟩
  simpa [hEq] using minCount_le_count_extract b w hi

/-- For `l ≤ w.length`, some in-bounds length-`l` slice attains `maxCount b w l`. -/
theorem exists_extract_count_eq_maxCount (b : Bool) (w : List Bool) {l : ℕ}
    (hl : l ≤ w.length) :
    ∃ i, i + l ≤ w.length ∧ (w.extract i (i + l)).count b = maxCount b w l := by
  have hne : (Finset.range (w.length + 1 - l)).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun i ↦ (w.extract i (i + l)).count b)
  exact ⟨i, by rw [Finset.mem_range] at hi; omega, hmax.symm⟩

/-- For `l ≤ w.length`, some in-bounds length-`l` slice attains `minCount b w l`. -/
theorem exists_extract_count_eq_minCount (b : Bool) (w : List Bool) {l : ℕ}
    (hl : l ≤ w.length) :
    ∃ i, i + l ≤ w.length ∧ (w.extract i (i + l)).count b = minCount b w l := by
  have hne : (Finset.range (w.length + 1 - l)).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun i ↦ (w.extract i (i + l)).count b)
  refine ⟨i, by rw [Finset.mem_range] at hi; omega, ?_⟩
  unfold minCount
  rw [dite_eq_left_of_eq_true (eq_true hl)]
  exact hmin.symm

/-- For `l ≤ w.length`, some length-`l` factor attains `maxCount b w l`. -/
theorem exists_isInfix_count_eq_maxCount (b : Bool) (w : List Bool) {l : ℕ}
    (hl : l ≤ w.length) :
    ∃ u, u <:+: w ∧ u.length = l ∧ u.count b = maxCount b w l := by
  obtain ⟨i, hi, hcount⟩ := exists_extract_count_eq_maxCount b w hl
  exact ⟨w.extract i (i + l), List.extract_isInfix w i (i + l), length_extract_add w hi, hcount⟩

/-- For `l ≤ w.length`, some length-`l` factor attains `minCount b w l`. -/
theorem exists_isInfix_count_eq_minCount (b : Bool) (w : List Bool) {l : ℕ}
    (hl : l ≤ w.length) :
    ∃ u, u <:+: w ∧ u.length = l ∧ u.count b = minCount b w l := by
  obtain ⟨i, hi, hcount⟩ := exists_extract_count_eq_minCount b w hl
  exact ⟨w.extract i (i + l), List.extract_isInfix w i (i + l), length_extract_add w hi, hcount⟩

/-- `maxCount b w l ≤ l`. -/
theorem maxCount_le (b : Bool) (w : List Bool) (l : ℕ) : maxCount b w l ≤ l := by
  unfold maxCount
  refine Finset.sup_le fun i _ ↦ ?_
  calc
    (w.extract i (i + l)).count b ≤ (w.extract i (i + l)).length := List.count_le_length
    _ ≤ (i + l) - i := length_extract_le w i (i + l)
    _ = l := Nat.add_sub_cancel_left i l

/-- `minCount b w l ≤ maxCount b w l` for `l ≤ w.length`. -/
theorem minCount_le_maxCount (b : Bool) (w : List Bool) {l : ℕ} (hl : l ≤ w.length) :
    minCount b w l ≤ maxCount b w l := by
  obtain ⟨i, hi, hcount⟩ := exists_extract_count_eq_minCount b w hl
  rw [← hcount]
  exact count_extract_le_maxCount b w hi

/-- A factor of `w` having the same length as `w` equals `w`. -/
private theorem eq_of_isInfix_of_length_eq {α : Type*} {u w : List α}
    (hu : u <:+: w) (hlen : u.length = w.length) : u = w := by
  rcases hu with ⟨s, t, hst⟩
  have hlen' : s.length + (u.length + t.length) = w.length := by
    simpa [List.length_append] using congrArg List.length hst
  have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hs; subst ht; simpa using hst

/-- For `l = w.length`, `maxCount b w w.length = w.count b`. -/
@[simp]
theorem maxCount_length (b : Bool) (w : List Bool) :
    maxCount b w w.length = w.count b := by
  apply le_antisymm
  · obtain ⟨u, hu, hlen, hcount⟩ := exists_isInfix_count_eq_maxCount b w (le_refl _)
    rw [← hcount, eq_of_isInfix_of_length_eq hu hlen]
  · exact count_le_maxCount_of_isInfix b List.infix_rfl

/-- For `l = w.length`, `minCount b w w.length = w.count b`. -/
@[simp]
theorem minCount_length (b : Bool) (w : List Bool) :
    minCount b w w.length = w.count b := by
  apply le_antisymm
  · exact minCount_le_count_of_isInfix b List.infix_rfl
  · obtain ⟨u, hu, hlen, hcount⟩ := exists_isInfix_count_eq_minCount b w (le_refl _)
    rw [← hcount, eq_of_isInfix_of_length_eq hu hlen]

/-- Reversing a binary word preserves `maxCount`. -/
theorem maxCount_reverse (b : Bool) (w : List Bool) (l : ℕ) :
    maxCount b w.reverse l = maxCount b w l := by
  by_cases hl : l ≤ w.length
  · apply le_antisymm
    · obtain ⟨u, hu, hlen, hcount⟩ :=
        exists_isInfix_count_eq_maxCount b w.reverse (by simpa using hl)
      rw [← hcount, ← List.count_reverse]
      have hrev : u.reverse <:+: w := isInfix_reverse_iff.mpr hu
      have := count_le_maxCount_of_isInfix b hrev
      simpa [hlen] using this
    · obtain ⟨u, hu, hlen, hcount⟩ := exists_isInfix_count_eq_maxCount b w hl
      rw [← hcount, ← List.count_reverse]
      have hrev : u.reverse <:+: w.reverse := by
        simpa using isInfix_reverse_iff.mp (by simpa using hu : u.reverse.reverse <:+: w)
      have := count_le_maxCount_of_isInfix b hrev
      simpa [hlen] using this
  · unfold maxCount
    have h1 : w.reverse.length + 1 - l = 0 := by simp; omega
    have h2 : w.length + 1 - l = 0 := by omega
    rw [h1, h2]
    simp

/-- Complement duality for `maxCount` and `minCount`: `maxCount (!b) w l = l - minCount b w l`
for `l ≤ w.length`. -/
theorem maxCount_not_eq_sub_minCount (b : Bool) (w : List Bool) {l : ℕ} (hl : l ≤ w.length) :
    maxCount (!b) w l = l - minCount b w l := by
  apply le_antisymm
  · obtain ⟨u, hu, hlen, hcount⟩ := exists_isInfix_count_eq_maxCount (!b) w hl
    have hsum : u.count b + u.count (!b) = l := by
      rw [count_add_count_not, hlen]
    have hmin : minCount b w l ≤ u.count b := by
      simpa [hlen] using minCount_le_count_of_isInfix b hu
    omega
  · obtain ⟨u, hu, hlen, hcount⟩ := exists_isInfix_count_eq_minCount b w hl
    have hsum : u.count b + u.count (!b) = l := by
      rw [count_add_count_not, hlen]
    have hmax : u.count (!b) ≤ maxCount (!b) w l := by
      simpa [hlen] using count_le_maxCount_of_isInfix (!b) hu
    omega

/-- Complement identity `T_{max_0}[l] = l - T_{min_1}[l]` (Section 2.1, `main.tex:563`). -/
theorem maxZeros_eq_sub_minOnes (w : List Bool) {l : ℕ} (hl : l ≤ w.length) :
    maxZeros w l = l - minOnes w l :=
  maxCount_not_eq_sub_minCount true w hl

/-- Complement identity `T_{min_0}[l] = l - T_{max_1}[l]` (Section 2.1, `main.tex:563`). -/
theorem minZeros_eq_sub_maxOnes (w : List Bool) {l : ℕ} (hl : l ≤ w.length) :
    minZeros w l = l - maxOnes w l := by
  have h := maxCount_not_eq_sub_minCount false w hl
  have hle : minCount false w l ≤ l :=
    (minCount_le_maxCount false w hl).trans (maxCount_le false w l)
  simp only [Bool.not_false] at h
  dsimp only [minZeros, maxOnes]
  omega

/-- Dual identity `T_{min_1}[l] = l - T_{max_0}[l]` enabling `O(1)` queries from
`(T_{max_1}, T_{max_0})`. -/
theorem minOnes_eq_sub_maxZeros (w : List Bool) {l : ℕ} (hl : l ≤ w.length) :
    minOnes w l = l - maxZeros w l := by
  have h := maxZeros_eq_sub_minOnes w hl
  have hle : minOnes w l ≤ l :=
    (minCount_le_maxCount true w hl).trans (maxCount_le true w l)
  omega

/-! ### Sliding-Window Discrete IVT and the Interval Property -/

/-- Sliding a length-`l` window by one position changes the count of bit `b` by at most `1`. -/
theorem count_extract_slide_step (b : Bool) (w : List Bool) {i l : ℕ}
    (h : i + 1 + l ≤ w.length) :
    (w.extract (i + 1) (i + 1 + l)).count b ≤ (w.extract i (i + l)).count b + 1 ∧
      (w.extract i (i + l)).count b ≤ (w.extract (i + 1) (i + 1 + l)).count b + 1 := by
  have hleft : w.extract i (i + 1) ++ w.extract (i + 1) (i + 1 + l) = w.extract i (i + 1 + l) :=
    List.extract_append_extract w (by omega) (by omega)
  have hright : w.extract i (i + l) ++ w.extract (i + l) (i + 1 + l) = w.extract i (i + 1 + l) :=
    List.extract_append_extract w (by omega) (by omega)
  have h1 : (w.extract i (i + 1)).count b ≤ 1 := by
    calc
      (w.extract i (i + 1)).count b ≤ (w.extract i (i + 1)).length := List.count_le_length
      _ = 1 := length_extract_add w (by omega)
  have h2 : (w.extract (i + l) (i + 1 + l)).count b ≤ 1 := by
    calc
      (w.extract (i + l) (i + 1 + l)).count b ≤ (w.extract (i + l) (i + 1 + l)).length :=
        List.count_le_length
      _ = 1 := by
        rw [length_extract_of_le w (by omega)]
        omega
  have hEq : (w.extract i (i + 1)).count b + (w.extract (i + 1) (i + 1 + l)).count b =
      (w.extract i (i + l)).count b + (w.extract (i + l) (i + 1 + l)).count b := by
    rw [← List.count_append, hleft, ← hright, List.count_append]
  omega

/-- Discrete intermediate value theorem on `ℕ`: a unit-step function achieves every integer
between its values at `a` and `b`. -/
private theorem discrete_ivt_le {f : ℕ → ℕ} {a b c : ℕ}
    (hstep : ∀ k, a ≤ k → k < b → f (k + 1) ≤ f k + 1 ∧ f k ≤ f (k + 1) + 1)
    (hab : a ≤ b)
    (hc : (f a ≤ c ∧ c ≤ f b) ∨ (f b ≤ c ∧ c ≤ f a)) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ f k = c := by
  induction b, hab using Nat.le_induction with
  | base =>
    refine ⟨a, le_refl _, le_refl _, ?_⟩
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | succ m hm ih =>
    have hstep_m := hstep m hm (Nat.lt_succ_self m)
    by_cases hcm : f (m + 1) = c
    · exact ⟨m + 1, by omega, le_refl _, hcm⟩
    · have hcm' : (f a ≤ c ∧ c ≤ f m) ∨ (f m ≤ c ∧ c ≤ f a) := by
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      obtain ⟨k, hka, hkm, hfk⟩ :=
        ih (fun k hk1 hk2 ↦ hstep k hk1 (Nat.lt_succ_of_lt hk2)) hcm'
      exact ⟨k, hka, Nat.le_succ_of_le hkm, hfk⟩

/-- The interval property for any bit `b`: for `l ≤ w.length`, `w` has a length-`l` factor with
exactly `o` occurrences of `b` if and only if `minCount b w l ≤ o ≤ maxCount b w l`
(Section 2.1, `main.tex:546`). -/
theorem interval_property_bit (b : Bool) (w : List Bool) {l : ℕ} (hl : l ≤ w.length) (o : ℕ) :
    (∃ u, u <:+: w ∧ u.length = l ∧ u.count b = o) ↔
      minCount b w l ≤ o ∧ o ≤ maxCount b w l := by
  constructor
  · rintro ⟨u, hu, rfl, rfl⟩
    exact ⟨minCount_le_count_of_isInfix b hu, count_le_maxCount_of_isInfix b hu⟩
  · rintro ⟨hmin, hmax⟩
    obtain ⟨i, hi, hci⟩ := exists_extract_count_eq_minCount b w hl
    obtain ⟨j, hj, hcj⟩ := exists_extract_count_eq_maxCount b w hl
    let f : ℕ → ℕ := fun k ↦ (w.extract k (k + l)).count b
    have hfi : f i = minCount b w l := hci
    have hfj : f j = maxCount b w l := hcj
    have hstep_all : ∀ k, k + 1 + l ≤ w.length → f (k + 1) ≤ f k + 1 ∧ f k ≤ f (k + 1) + 1 :=
      fun k hk ↦ count_extract_slide_step b w hk
    have hk_exists : ∃ k, k + l ≤ w.length ∧ f k = o := by
      rcases le_total i j with hij | hji
      · obtain ⟨k, _, hkj, hfk⟩ := discrete_ivt_le (f := f) (a := i) (b := j) (c := o)
          (fun k _ hlt ↦ hstep_all k (by omega)) hij
          (Or.inl ⟨by rw [hfi]; exact hmin, by rw [hfj]; exact hmax⟩)
        exact ⟨k, by omega, hfk⟩
      · obtain ⟨k, _, hki, hfk⟩ := discrete_ivt_le (f := f) (a := j) (b := i) (c := o)
          (fun k _ hlt ↦ hstep_all k (by omega)) hji
          (Or.inr ⟨by rw [hfi]; exact hmin, by rw [hfj]; exact hmax⟩)
        exact ⟨k, by omega, hfk⟩
    obtain ⟨k, hk, hfk⟩ := hk_exists
    exact ⟨w.extract k (k + l), List.extract_isInfix w k (k + l), length_extract_add w hk, hfk⟩

/-- The interval property for `1`s in a binary word (Section 2.1, `main.tex:546`). -/
theorem interval_property (w : List Bool) {l : ℕ} (hl : l ≤ w.length) (o : ℕ) :
    (∃ u, u <:+: w ∧ u.length = l ∧ u.count true = o) ↔
      minOnes w l ≤ o ∧ o ≤ maxOnes w l :=
  interval_property_bit true w hl o

/-- Binary Jumbled Indexing query characterization via `T_{min_1}` and `T_{max_1}`
(Section 2.1, `main.tex:546-558`). -/
theorem mem_parikhSet_iff (w : List Bool) (a b : ℕ) :
    (a, b) ∈ parikhSet w ↔
      a + b ≤ w.length ∧ minOnes w (a + b) ≤ b ∧ b ≤ maxOnes w (a + b) := by
  constructor
  · rintro ⟨u, hu, hvec⟩
    have ha : u.count false = a := congrArg Prod.fst hvec
    have hb : u.count true = b := congrArg Prod.snd hvec
    have hlen : u.length = a + b := by
      have := count_false_add_count_true u
      omega
    have hle : a + b ≤ w.length := by
      rw [← hlen]
      exact hu.length_le
    exact ⟨hle, (interval_property w hle b).mp ⟨u, hu, hlen, hb⟩⟩
  · rintro ⟨hle, hmin, hmax⟩
    obtain ⟨u, hu, hlen, hb⟩ := (interval_property w hle b).mpr ⟨hmin, hmax⟩
    have ha : u.count false = a := by
      have := count_false_add_count_true u
      omega
    exact ⟨u, hu, Prod.ext ha hb⟩

/-- Binary Jumbled Indexing query characterization using only the two maximum tables
`(T_{max_1}, T_{max_0})` output by Algorithm 1 (Section 2.1, `main.tex:559-565`; Section 4,
`main.tex:711`). -/
theorem mem_parikhSet_iff_maxTables (w : List Bool) (a b : ℕ) :
    (a, b) ∈ parikhSet w ↔
      a + b ≤ w.length ∧ a ≤ maxZeros w (a + b) ∧ b ≤ maxOnes w (a + b) := by
  rw [mem_parikhSet_iff]
  constructor
  · rintro ⟨hle, hmin, hmax⟩
    have hdual := minOnes_eq_sub_maxZeros w hle
    have hmz : maxZeros w (a + b) ≤ a + b := maxCount_le false w (a + b)
    exact ⟨hle, by omega, hmax⟩
  · rintro ⟨hle, ha, hb⟩
    have hdual := minOnes_eq_sub_maxZeros w hle
    have hmz : maxZeros w (a + b) ≤ a + b := maxCount_le false w (a + b)
    exact ⟨hle, by omega, hb⟩

/-! ### Unit-Step Monotonicity and Subadditivity of `maxCount` -/

/-- Lower adjacent inequality `T[l] ≤ T[l + 1]` for `l + 1 ≤ w.length` (Section 2.2,
`main.tex:606`). -/
theorem maxCount_le_succ (b : Bool) (w : List Bool) {l : ℕ} (hl : l + 1 ≤ w.length) :
    maxCount b w l ≤ maxCount b w (l + 1) := by
  obtain ⟨i, hi, hcount⟩ := exists_extract_count_eq_maxCount b w (l := l) (by omega)
  rw [← hcount]
  by_cases hi' : i + (l + 1) ≤ w.length
  · have hsplit : w.extract i (i + l) ++ w.extract (i + l) (i + (l + 1)) =
        w.extract i (i + (l + 1)) :=
      List.extract_append_extract w (by omega) (by omega)
    have h1 : (w.extract i (i + l)).count b ≤ (w.extract i (i + (l + 1))).count b := by
      rw [← hsplit, List.count_append]
      exact Nat.le_add_right _ _
    exact h1.trans (count_extract_le_maxCount b w hi')
  · have hi_pos : 1 ≤ i := by omega
    have hend : i + l = (i - 1) + (l + 1) := by omega
    have hsplit : w.extract (i - 1) i ++ w.extract i (i + l) =
        w.extract (i - 1) ((i - 1) + (l + 1)) := by
      rw [← hend]
      exact List.extract_append_extract w (by omega) (by omega)
    have h1 : (w.extract i (i + l)).count b ≤
        (w.extract (i - 1) ((i - 1) + (l + 1))).count b := by
      rw [← hsplit, List.count_append]
      exact Nat.le_add_left _ _
    exact h1.trans (count_extract_le_maxCount b w (by omega))

/-- Upper adjacent inequality `T[l + 1] ≤ T[l] + 1` for `l + 1 ≤ w.length` (Section 2.2,
`main.tex:606`). -/
theorem maxCount_succ_le_succ (b : Bool) (w : List Bool) {l : ℕ} (hl : l + 1 ≤ w.length) :
    maxCount b w (l + 1) ≤ maxCount b w l + 1 := by
  obtain ⟨i, hi, hcount⟩ := exists_extract_count_eq_maxCount b w hl
  rw [← hcount]
  have hsplit : w.extract i (i + l) ++ w.extract (i + l) (i + (l + 1)) =
      w.extract i (i + (l + 1)) :=
    List.extract_append_extract w (by omega) (by omega)
  have htail : (w.extract (i + l) (i + (l + 1))).count b ≤ 1 := by
    calc
      (w.extract (i + l) (i + (l + 1))).count b ≤ (w.extract (i + l) (i + (l + 1))).length :=
        List.count_le_length
      _ = 1 := by
        rw [length_extract_of_le w (by omega)]
        omega
  have hle : (w.extract i (i + l)).count b ≤ maxCount b w l :=
    count_extract_le_maxCount b w (by omega)
  rw [← hsplit, List.count_append]
  omega

/-- Monotonicity of `maxCount b w` on `[0, w.length]`. -/
theorem maxCount_mono (b : Bool) (w : List Bool) {l₁ l₂ : ℕ}
    (h12 : l₁ ≤ l₂) (h2 : l₂ ≤ w.length) :
    maxCount b w l₁ ≤ maxCount b w l₂ := by
  induction l₂, h12 using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
    exact (ih (by omega)).trans (maxCount_le_succ b w h2)

/-- Multi-step Lipschitz bound `maxCount b w l₂ ≤ maxCount b w l₁ + (l₂ - l₁)` for
`l₁ ≤ l₂ ≤ w.length`. -/
theorem maxCount_le_add_sub (b : Bool) (w : List Bool) {l₁ l₂ : ℕ}
    (h12 : l₁ ≤ l₂) (h2 : l₂ ≤ w.length) :
    maxCount b w l₂ ≤ maxCount b w l₁ + (l₂ - l₁) := by
  induction l₂, h12 using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 := ih (by omega)
    have h2' := maxCount_succ_le_succ b w h2
    omega

/-- Subadditivity of `maxCount b w`: `T[l₁ + l₂] ≤ T[l₁] + T[l₂]` for `l₁ + l₂ ≤ w.length`. -/
theorem maxCount_add_le (b : Bool) (w : List Bool) {l₁ l₂ : ℕ}
    (h : l₁ + l₂ ≤ w.length) :
    maxCount b w (l₁ + l₂) ≤ maxCount b w l₁ + maxCount b w l₂ := by
  obtain ⟨i, hi, hcount⟩ := exists_extract_count_eq_maxCount b w h
  rw [← hcount]
  have hsplit : w.extract i (i + l₁) ++ w.extract (i + l₁) (i + (l₁ + l₂)) =
      w.extract i (i + (l₁ + l₂)) :=
    List.extract_append_extract w (by omega) (by omega)
  rw [← hsplit, List.count_append]
  have h1 : (w.extract i (i + l₁)).count b ≤ maxCount b w l₁ :=
    count_extract_le_maxCount b w (by omega)
  have h2 : (w.extract (i + l₁) ((i + l₁) + l₂)).count b ≤ maxCount b w l₂ :=
    count_extract_le_maxCount b w (by omega)
  simpa [Nat.add_assoc] using Nat.add_le_add h1 h2

/-- Any in-bounds length-`l` slice of `w` has at most `maxOnes w l` ones. -/
theorem count_extract_le_maxOnes (w : List Bool) {i l : ℕ} (h : i + l ≤ w.length) :
    (w.extract i (i + l)).count true ≤ maxOnes w l :=
  count_extract_le_maxCount true w h

/-- `maxOnes w w.length` equals the total number of `1`s in `w`. -/
theorem maxOnes_length (w : List Bool) : maxOnes w w.length = w.count true :=
  maxCount_length true w

/-- `maxOnes w l ≤ maxOnes w (l + 1)` for `l + 1 ≤ w.length`. -/
theorem maxOnes_le_succ (w : List Bool) {l : ℕ} (hl : l + 1 ≤ w.length) :
    maxOnes w l ≤ maxOnes w (l + 1) :=
  maxCount_le_succ true w hl

/-- `maxOnes w (l + 1) ≤ maxOnes w l + 1` for `l + 1 ≤ w.length`. -/
theorem maxOnes_succ_le_succ (w : List Bool) {l : ℕ} (hl : l + 1 ≤ w.length) :
    maxOnes w (l + 1) ≤ maxOnes w l + 1 :=
  maxCount_succ_le_succ true w hl

/-! ### Prefix Normal Words and Prefix Normal Form -/

/-- A binary word `w` is a `b`-prefix normal word (`b`-PNW) if for every length `l ≤ w.length`,
its length-`l` prefix achieves the maximum number of `b`s among all length-`l` factors
(Section 2.1, `main.tex:570-572`). -/
def IsPrefixNormal (b : Bool) (w : List Bool) : Prop :=
  ∀ l ≤ w.length, (w.take l).count b = maxCount b w l

/-- Characterization of `IsPrefixNormal`. -/
theorem isPrefixNormal_iff {b : Bool} {w : List Bool} :
    IsPrefixNormal b w ↔ ∀ l ≤ w.length, (w.take l).count b = maxCount b w l :=
  Iff.rfl

/-- `1`-prefix normal word (`true`-PNW). -/
abbrev IsOnePrefixNormal (w : List Bool) : Prop :=
  IsPrefixNormal true w

/-- Characterization of `IsOnePrefixNormal`. -/
theorem isOnePrefixNormal_iff {w : List Bool} :
    IsOnePrefixNormal w ↔ ∀ l ≤ w.length, (w.take l).count true = maxOnes w l :=
  isPrefixNormal_iff

/-- `0`-prefix normal word (`false`-PNW). -/
abbrev IsZeroPrefixNormal (w : List Bool) : Prop :=
  IsPrefixNormal false w

/-- The `b`-prefix normal form (`PNF_b(w)`) / bit-encoded index table (`T_{bit}`) of a binary word
`w` (Section 2.1, `main.tex:574-580`; Section 2.2, `main.tex:614-628`). Position `i` holds `b` if
and only if `maxCount b w (i + 1) > maxCount b w i`. -/
@[expose]
def prefixNormalForm (b : Bool) (w : List Bool) : List Bool :=
  List.ofFn fun i : Fin w.length ↦
    (decide (maxCount b w (i.1 + 1) > maxCount b w i.1) == b)

/-- The `1`-prefix normal form `PNF_1(w)` (equivalently the bit-encoded index table `T_{bit}`). -/
abbrev onePrefixNormalForm (w : List Bool) : List Bool :=
  prefixNormalForm true w

/-- Length of `prefixNormalForm b w` equals `w.length`. -/
@[simp]
theorem length_prefixNormalForm (b : Bool) (w : List Bool) :
    (prefixNormalForm b w).length = w.length := by
  simp [prefixNormalForm]

/-- The `l`-th prefix of `prefixNormalForm b w` contains exactly `maxCount b w l` occurrences
of `b` (Section 2.2, `main.tex:614-628`). -/
theorem count_take_prefixNormalForm (b : Bool) (w : List Bool) {l : ℕ} (hl : l ≤ w.length) :
    ((prefixNormalForm b w).take l).count b = maxCount b w l := by
  induction l with
  | zero => simp
  | succ k ih =>
    have hkle : k < (prefixNormalForm b w).length := by simp; omega
    rw [List.take_succ_eq_append_getElem hkle, List.count_append, ih (by omega),
      List.count_singleton]
    have hget : (prefixNormalForm b w)[k]'hkle =
        (decide (maxCount b w (k + 1) > maxCount b w k) == b) := by
      simp [prefixNormalForm]
    rw [hget]
    have hbool : ∀ x : Bool, ((x == b) == b) = x := by
      intro x; cases x <;> cases b <;> rfl
    rw [hbool]
    have h1 := maxCount_le_succ b w hl
    have h2 := maxCount_succ_le_succ b w hl
    by_cases hgt : maxCount b w (k + 1) > maxCount b w k
    · simp only [decide_eq_true hgt, ite_true]
      omega
    · simp only [decide_eq_false hgt, Bool.false_eq_true, ite_false]
      omega

/-- `prefixNormalForm b w` has the exact same `maxCount b` table as `w`
(Section 2.1, `main.tex:574-578`). -/
theorem maxCount_prefixNormalForm (b : Bool) (w : List Bool) {l : ℕ} (hl : l ≤ w.length) :
    maxCount b (prefixNormalForm b w) l = maxCount b w l := by
  apply le_antisymm
  · obtain ⟨i, hi, hcount⟩ :=
      exists_extract_count_eq_maxCount b (prefixNormalForm b w) (by simpa using hl)
    rw [← hcount, count_extract_eq_sub b _ (Nat.le_add_right i l)]
    have hi' : i + l ≤ w.length := by simpa using hi
    rw [count_take_prefixNormalForm b w hi', count_take_prefixNormalForm b w (by omega)]
    have hsub := maxCount_add_le b w hi'
    omega
  · rw [← count_take_prefixNormalForm b w hl]
    have htake : (prefixNormalForm b w).take l = (prefixNormalForm b w).extract 0 l := by
      simp
    rw [htake]
    simpa using count_extract_le_maxCount b (prefixNormalForm b w) (i := 0) (l := l)
      (by simpa using hl)

/-- `prefixNormalForm b w` is a `b`-prefix normal word (Section 2.1, `main.tex:574`). -/
theorem isPrefixNormal_prefixNormalForm (b : Bool) (w : List Bool) :
    IsPrefixNormal b (prefixNormalForm b w) := by
  intro l hl
  have hl' : l ≤ w.length := by simpa using hl
  rw [count_take_prefixNormalForm b w hl', maxCount_prefixNormalForm b w hl']

/-- Uniqueness of the `b`-prefix normal form: any `b`-prefix normal word of the same length and
same `maxCount b` table equals `prefixNormalForm b w` (Section 2.1, `main.tex:574`). -/
theorem eq_prefixNormalForm_of_isPrefixNormal {b : Bool} {w v : List Bool}
    (hv : IsPrefixNormal b v) (hlen : v.length = w.length)
    (htab : ∀ l ≤ w.length, maxCount b v l = maxCount b w l) :
    v = prefixNormalForm b w := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  have hiw : i < w.length := by simpa using hi2
  have htake_succ : (v.take (i + 1)).count b = (v.take i).count b + if v[i] = b then 1 else 0 := by
    rw [List.take_succ_eq_append_getElem hi1, List.count_append, List.count_singleton]
    by_cases hvb : v[i] = b
    · simp [hvb]
    · simp [hvb]
  have h0 : (v.take i).count b = maxCount b w i := by
    rw [hv i (by omega), htab i (by omega)]
  have h1 : (v.take (i + 1)).count b = maxCount b w (i + 1) := by
    rw [hv (i + 1) (by omega), htab (i + 1) (by omega)]
  have hget : (prefixNormalForm b w)[i]'hi2 =
      (decide (maxCount b w (i + 1) > maxCount b w i) == b) := by
    simp [prefixNormalForm]
  rw [hget]
  cases hvi : v[i] <;> cases b <;> simp [hvi] at htake_succ ⊢ <;> omega

/-! ### Run-Length Encoding (`rle`), Run Counts (`ρ`), and Maximal Run-Enclosing Factors -/

/-- Run-length encoding of a binary word into nonempty alternating `(bit, runLength)` pairs
(Section 3, `main.tex:644-654`: special pattern encoding with starting digit recorded). -/
@[expose]
def rle : List Bool → List (Bool × ℕ)
  | [] => []
  | b :: rest =>
    match rle rest with
    | (b', k) :: tail =>
      if b = b' then (b, k + 1) :: tail else (b, 1) :: (b', k) :: tail
    | [] => [(b, 1)]

/-- The sequence of raw run lengths (`counted` in Algorithm 1, `main.tex:741`). -/
@[expose]
def runLengths (w : List Bool) : List ℕ :=
  (rle w).map Prod.snd

/-- Decoding a list of `(bit, runLength)` pairs back into a binary word. -/
@[expose]
def decodeRle : List (Bool × ℕ) → List Bool
  | [] => []
  | (b, k) :: rest => List.replicate k b ++ decodeRle rest

/-- Number of maximal runs of bit `b` in a binary word `w`. -/
@[expose]
def numRunsOf (b : Bool) (w : List Bool) : ℕ :=
  (rle w).countP fun p ↦ p.1 == b

/-- Number of maximal runs of `1`s in a binary word `w` (denoted `ρ` in the paper). -/
abbrev numOneRuns (w : List Bool) : ℕ :=
  numRunsOf true w

/-- `rle [] = []`. -/
@[simp]
theorem rle_nil : rle [] = [] := rfl

/-- `rle [b] = [(b, 1)]`. -/
@[simp]
theorem rle_singleton (b : Bool) : rle [b] = [(b, 1)] := rfl

/-- `decodeRle` inverts `rle`. -/
@[simp]
theorem decodeRle_rle (w : List Bool) : decodeRle (rle w) = w := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    simp only [rle]
    cases h : rle rest with
    | nil =>
      have hrest : rest = [] := by
        rw [← ih, h]; rfl
      subst hrest
      rfl
    | cons p tail =>
      rcases p with ⟨b', k⟩
      by_cases hbb : b = b'
      · subst hbb
        simp only [ite_true, decodeRle, List.replicate_succ, List.cons_append]
        rw [← ih, h]
        rfl
      · simp only [hbb, ite_false, decodeRle, List.replicate_one, List.singleton_append]
        rw [← ih, h]
        rfl

/-- `decodeRle` distributes over list concatenation. -/
@[simp]
theorem decodeRle_append (xs ys : List (Bool × ℕ)) :
    decodeRle (xs ++ ys) = decodeRle xs ++ decodeRle ys := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, k⟩
    simp [decodeRle, ih, List.append_assoc]

/-- The length of `decodeRle xs` is the sum of its run lengths. -/
theorem length_decodeRle (xs : List (Bool × ℕ)) :
    (decodeRle xs).length = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, k⟩
    simp [decodeRle, ih]

/-- The count of bit `b` in `decodeRle xs` is the sum of lengths of `b`-runs. -/
theorem count_decodeRle (b : Bool) (xs : List (Bool × ℕ)) :
    (decodeRle xs).count b = (xs.map fun p ↦ if p.1 = b then p.2 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b', k⟩
    by_cases h : b' = b
    · subst h
      simp [decodeRle, List.count_append, ih]
    · simp [decodeRle, List.count_append, ih, h, List.count_replicate]

/-- Decoding a single run produces `List.replicate p.2 p.1`. -/
theorem decodeRle_singleton (p : Bool × ℕ) :
    decodeRle [p] = List.replicate p.2 p.1 := by
  simp [decodeRle]

/-- Every run produced by `rle w` has positive length. -/
theorem pos_of_mem_rle {w : List Bool} {p : Bool × ℕ} (hp : p ∈ rle w) : 0 < p.2 := by
  induction w generalizing p with
  | nil => simp at hp
  | cons b rest ih =>
    simp only [rle] at hp
    cases h : rle rest with
    | nil =>
      rw [h] at hp
      simp only [List.mem_singleton] at hp
      rcases hp with rfl
      exact Nat.one_pos
    | cons q tail =>
      rw [h] at hp
      rcases q with ⟨b', k⟩
      by_cases hbb : b = b'
      · simp only [hbb, ite_true, List.mem_cons] at hp
        rcases hp with rfl | htail
        · exact Nat.succ_pos k
        · exact ih (by rw [h]; exact List.mem_cons_of_mem _ htail)
      · simp only [hbb, ite_false, List.mem_cons] at hp
        rcases hp with rfl | rfl | htail
        · exact Nat.one_pos
        · exact ih (by rw [h]; exact List.mem_cons_self)
        · exact ih (by rw [h]; exact List.mem_cons_of_mem _ htail)

/-- Adjacent entries in `rle w` have opposite bits. -/
theorem isChain_rle (w : List Bool) :
    (rle w).IsChain fun p q ↦ p.1 ≠ q.1 := by
  induction w with
  | nil => simp
  | cons b rest ih =>
    simp only [rle]
    cases h : rle rest with
    | nil => simp
    | cons q tail =>
      rcases q with ⟨b', k⟩
      rw [h] at ih
      by_cases hbb : b = b'
      · subst hbb
        simp only [ite_true]
        cases tail with
        | nil => simp
        | cons r tail' =>
          simp only [List.isChain_cons_cons] at ih ⊢
          exact ih
      · simp only [hbb, ite_false, List.isChain_cons_cons]
        exact ⟨hbb, ih⟩

/-- `rle w` is empty if and only if `w` is empty. -/
theorem rle_eq_nil_iff {w : List Bool} : rle w = [] ↔ w = [] := by
  constructor
  · intro h
    rw [← decodeRle_rle w, h]
    rfl
  · rintro rfl; rfl

/-- The first run of `rle (b :: rest)` has bit `b`. -/
theorem rle_cons_head_fst (b : Bool) (rest : List Bool) :
    ∃ k tail, rle (b :: rest) = (b, k) :: tail ∧ 0 < k := by
  simp only [rle]
  cases h : rle rest with
  | nil => exact ⟨1, [], rfl, Nat.one_pos⟩
  | cons p tail =>
    rcases p with ⟨b', k⟩
    by_cases hbb : b = b'
    · subst hbb
      exact ⟨k + 1, tail, by simp, Nat.succ_pos k⟩
    · exact ⟨1, (b', k) :: tail, by simp [hbb], Nat.one_pos⟩

/-- Prepending a bit `a ≠ b` to `b :: rest` prepends a length-`1` run `(a, 1)` to
`rle (b :: rest)`. -/
theorem rle_cons_cons_ne {a b : Bool} (hab : a ≠ b) (rest : List Bool) :
    rle (a :: b :: rest) = (a, 1) :: rle (b :: rest) := by
  obtain ⟨k, tail, hr, _⟩ := rle_cons_head_fst b rest
  rw [rle, hr]
  simp [hab]

/-- `numRunsOf b w` equals the number of `b`-tagged runs in `rle w`. -/
theorem numRunsOf_eq_length_filter_rle (b : Bool) (w : List Bool) :
    numRunsOf b w = ((rle w).filter fun p ↦ p.1 == b).length := by
  rw [numRunsOf, List.countP_eq_length_filter]

/-- `numOneRuns w` equals the number of `true`-tagged runs in `rle w`. -/
theorem numOneRuns_eq_length_filter_rle (w : List Bool) :
    numOneRuns w = ((rle w).filter fun p ↦ p.1 == true).length :=
  numRunsOf_eq_length_filter_rle true w

/-- `rle` is a left inverse to `decodeRle` on valid (positive-length, strictly alternating)
run-length lists. -/
theorem rle_decodeRle {xs : List (Bool × ℕ)}
    (hpos : ∀ p ∈ xs, 0 < p.2)
    (hchain : xs.IsChain fun p q ↦ p.1 ≠ q.1) :
    rle (decodeRle xs) = xs := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, k⟩
    have hk : 0 < k := hpos (b, k) List.mem_cons_self
    have hpos_rest : ∀ q ∈ rest, 0 < q.2 := fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)
    have hchain_rest : rest.IsChain fun p q ↦ p.1 ≠ q.1 := by
      cases rest with
      | nil => simp
      | cons q t => exact (List.isChain_cons_cons.mp hchain).2
    have ih' : rle (decodeRle rest) = rest := ih hpos_rest hchain_rest
    have hne_head : ∀ q t, rest = q :: t → b ≠ q.1 := by
      rintro q t rfl
      exact (List.isChain_cons_cons.mp hchain).1
    clear hpos hchain ih
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    clear hk
    induction m with
    | zero =>
      simp only [decodeRle, List.replicate_one, List.singleton_append, rle, ih']
      cases rest with
      | nil => rfl
      | cons q t =>
        rcases q with ⟨b', k'⟩
        have hne : b ≠ b' := hne_head (b', k') t rfl
        simp [hne]
    | succ m' ihm =>
      have hstep : decodeRle ((b, m' + 1 + 1) :: rest) =
          b :: decodeRle ((b, m' + 1) :: rest) := by
        simp [decodeRle, List.replicate_succ]
      rw [hstep, rle, ihm]
      simp

/-- `numRunsOf` on the empty word is `0`. -/
@[simp]
theorem numRunsOf_nil (b : Bool) : numRunsOf b [] = 0 := rfl

/-- `numRunsOf` on a singleton word. -/
@[simp]
theorem numRunsOf_singleton (b a : Bool) :
    numRunsOf b [a] = if a = b then 1 else 0 := by
  cases a <;> cases b <;> rfl

/-- Prepending a bit equal to the first character does not change `numRunsOf`. -/
theorem numRunsOf_cons_same (b a : Bool) (rest : List Bool) :
    numRunsOf b (a :: a :: rest) = numRunsOf b (a :: rest) := by
  obtain ⟨k, tail, hr, _⟩ := rle_cons_head_fst a rest
  unfold numRunsOf
  have h1 : rle (a :: a :: rest) = (a, k + 1) :: tail := by
    rw [rle, hr]
    simp
  rw [h1, hr, List.countP_cons, List.countP_cons]

/-- Prepending `a ≠ c` increments `numRunsOf b` by `1` iff `a = b`. -/
theorem numRunsOf_cons_ne (b a c : Bool) (rest : List Bool) (hne : a ≠ c) :
    numRunsOf b (a :: c :: rest) = (if a = b then 1 else 0) + numRunsOf b (c :: rest) := by
  obtain ⟨k, tail, hr, _⟩ := rle_cons_head_fst c rest
  unfold numRunsOf
  have h1 : rle (a :: c :: rest) = (a, 1) :: (c, k) :: tail := by
    rw [rle, hr]
    simp [hne]
  rw [h1, hr, List.countP_cons]
  cases a <;> cases b <;> simp <;> omega

/-- Prepending `false` does not change `numOneRuns`. -/
@[simp]
theorem numOneRuns_cons_false (w : List Bool) :
    numOneRuns (false :: w) = numOneRuns w := by
  cases w with
  | nil => rfl
  | cons c rest =>
    cases c
    · exact numRunsOf_cons_same true false rest
    · simpa using numRunsOf_cons_ne true false true rest (by decide)

/-- Helper decomposition `Finset.range (n + 1) = insert 0 (map succ (range n))`. -/
private theorem range_succ_eq_insert_zero (n : ℕ) :
    Finset.range (n + 1) =
      insert 0 ((Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
  cases x with
  | zero => simp
  | succ y => simp

/-- Position-start indicator characterization of `numRunsOf`: `numRunsOf b w` counts the
positions `i < w.length` where a maximal run of `b`s begins. -/
theorem numRunsOf_eq_card_starts (b : Bool) (w : List Bool) :
    numRunsOf b w =
      ((Finset.range w.length).filter fun i ↦
        w[i]? = some b ∧ (i = 0 ∨ w[i - 1]? ≠ some b)).card := by
  induction w with
  | nil => simp
  | cons a rest ih =>
    have hsplit :
        ((Finset.range (rest.length + 1)).filter fun i ↦
          (a :: rest)[i]? = some b ∧ (i = 0 ∨ (a :: rest)[i - 1]? ≠ some b)).card =
        (if a = b then 1 else 0) +
        ((Finset.range rest.length).filter fun j ↦
          rest[j]? = some b ∧ (j = 0 ∧ a ≠ b ∨ 0 < j ∧ rest[j - 1]? ≠ some b)).card := by
      rw [range_succ_eq_insert_zero, Finset.filter_insert]
      have hnotmem : 0 ∉ (Finset.range rest.length).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        simp
      have hnotmem' : 0 ∉ Finset.filter
          (fun i ↦ (a :: rest)[i]? = some b ∧ (i = 0 ∨ (a :: rest)[i - 1]? ≠ some b))
          ((Finset.range rest.length).map ⟨Nat.succ, Nat.succ_injective⟩) :=
        fun h ↦ hnotmem (Finset.mem_of_mem_filter _ h)
      have hmap :
          (Finset.filter
            (fun i ↦ (a :: rest)[i]? = some b ∧ (i = 0 ∨ (a :: rest)[i - 1]? ≠ some b))
            ((Finset.range rest.length).map ⟨Nat.succ, Nat.succ_injective⟩)).card =
          ((Finset.range rest.length).filter fun j ↦
            rest[j]? = some b ∧ (j = 0 ∧ a ≠ b ∨ 0 < j ∧ rest[j - 1]? ≠ some b)).card := by
        rw [Finset.filter_map, Finset.card_map]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Function.comp_apply,
          Function.Embedding.coeFn_mk]
        cases j with
        | zero => simp
        | succ k => simp
      by_cases hab : a = b
      · subst hab
        simp only [List.getElem?_cons_zero, true_or, and_true, ↓reduceIte,
          Finset.card_insert_of_notMem hnotmem', hmap]
        omega
      · simp only [List.getElem?_cons_zero, Option.some.injEq, hab, false_and, ↓reduceIte,
          Nat.zero_add, hmap]
    rw [List.length_cons, hsplit]
    cases rest with
    | nil =>
      simp
    | cons c tail =>
      by_cases hac : a = c
      · subst hac
        rw [numRunsOf_cons_same, ih]
        have htail_split :
            ((Finset.range (tail.length + 1)).filter fun j ↦
              (a :: tail)[j]? = some b ∧ (j = 0 ∨ (a :: tail)[j - 1]? ≠ some b)).card =
            (if a = b then 1 else 0) +
            ((Finset.range (tail.length + 1)).filter fun j ↦
              (a :: tail)[j]? = some b ∧
                (j = 0 ∧ a ≠ b ∨ 0 < j ∧ (a :: tail)[j - 1]? ≠ some b)).card := by
          rw [range_succ_eq_insert_zero, Finset.filter_insert, Finset.filter_insert]
          have hnm : ∀ p : ℕ → Prop, [DecidablePred p] →
              0 ∉ Finset.filter p
                ((Finset.range tail.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
            intro p _ h
            have := Finset.mem_of_mem_filter _ h
            simp at this
          have hrest_eq :
              Finset.filter
                (fun j ↦ (a :: tail)[j]? = some b ∧ (j = 0 ∨ (a :: tail)[j - 1]? ≠ some b))
                ((Finset.range tail.length).map ⟨Nat.succ, Nat.succ_injective⟩) =
              Finset.filter
                (fun j ↦ (a :: tail)[j]? = some b ∧
                  (j = 0 ∧ a ≠ b ∨ 0 < j ∧ (a :: tail)[j - 1]? ≠ some b))
                ((Finset.range tail.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨⟨y, hy, rfl⟩, h1, h2⟩
              exact ⟨⟨y, hy, rfl⟩, h1, Or.inr ⟨Nat.succ_pos y, by simpa using h2⟩⟩
            · rintro ⟨⟨y, hy, rfl⟩, h1, h2⟩
              refine ⟨⟨y, hy, rfl⟩, h1, Or.inr ?_⟩
              rcases h2 with ⟨h0', _⟩ | ⟨_, h2'⟩
              · omega
              · exact h2'
          rw [hrest_eq]
          by_cases hab : a = b
          · subst hab
            simp [Finset.card_insert_of_notMem (hnm _)]
            omega
          · simp [hab]
        simpa [List.length_cons] using htail_split
      · rw [numRunsOf_cons_ne b a c tail hac, ih]
        congr 1
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, true_or, and_true, true_and,
            lt_self_iff_false, false_and, or_false]
          constructor
          · rintro ⟨h1, rfl⟩
            exact ⟨h1, rfl, hac⟩
          · rintro ⟨h1, h2, _⟩
            exact ⟨h1, h2⟩
        | succ k =>
          simp

/-- Position-start indicator characterization of `numOneRuns`. -/
theorem numOneRuns_eq_card_starts (w : List Bool) :
    numOneRuns w =
      ((Finset.range w.length).filter fun i ↦
        w[i]? = some true ∧ (i = 0 ∨ w[i - 1]? ≠ some true)).card :=
  numRunsOf_eq_card_starts true w

/-- Predicate characterizing a maximal `b`-run-enclosing factor `w.extract i j`: nonempty,
in-bounds, starts at the beginning of a run of `b`s, and ends at the end of a run of `b`s
(Section 2.2, `main.tex:586`; Lemma 1, `main.tex:932`). -/
@[expose]
def IsMaximalRunFactor (b : Bool) (w : List Bool) (i j : ℕ) : Prop :=
  i < j ∧ j ≤ w.length ∧
    w[i]? = some b ∧ (i = 0 ∨ w[i - 1]? ≠ some b) ∧
    w[j - 1]? = some b ∧ w[j]? ≠ some b

/-- Decidability of `IsMaximalRunFactor`. -/
instance instDecidableIsMaximalRunFactor (b : Bool) (w : List Bool) (i j : ℕ) :
    Decidable (IsMaximalRunFactor b w i j) := by
  unfold IsMaximalRunFactor
  infer_instance

/-- Every maximal `1`-run-enclosing factor of `w` is a factor of `w` starting and ending in `1`
with no immediately adjacent `1`s outside it. -/
theorem isMaximalRunFactor_isInfix {b : Bool} {w : List Bool} {i j : ℕ}
    (h : IsMaximalRunFactor b w i j) :
    w.extract i j <:+: w ∧ (w.extract i j).length = j - i :=
  ⟨List.extract_isInfix w i j, length_extract_of_le w h.2.1⟩

end Papers.arxiv_2501_00111

end
