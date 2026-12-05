module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Francisco Olivares, Nicola
   Prezza, "Testing Suffixient Sets", arXiv:2506.08225, https://arxiv.org/abs/2506.08225.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Testing Suffixient Sets (`arXiv:2506.08225`)

This module defines the standing text model, suffixient sets, supermaximal extensions, smallest
suffixient sets, reverse-text suffix/LCP/BWT arrays, `textPos`/`bwtPos` bijections, previous and
next smaller values (`psv`/`nsv`), `box` intervals, and run breaks for
Davide Cenzato, Francisco Olivares, and Nicola Prezza, *"Testing Suffixient Sets"*
(`arXiv:2506.08225`, Sections 2–4 and Appendix A).

## Indexing Conventions

* All positions and array indices are `0`-based (`0, …, n - 1`), corresponding to `1`-based
  positions `1, …, n` in the paper.
* Slices `slice T l r := (T.drop l).take (r - l)` are half-open `[l, r)`, so the paper's `1`-based
  substring `T[i, j]` (`i ≤ j`) corresponds to `slice T (i - 1) j` and prefix `T[1, x]` corresponds
  to `T.take (x + 1)`.
* `psv` returns `-1` when no smaller entry precedes `i`, and `nsv` returns `n` when no smaller
  entry follows `i` (the `0`-based counterparts of `0` and `n + 1` in `1`-based indexing).

## Main definitions

* `IsValidText`, `EffectiveAlphabet`: standing assumptions on `T` (Section 2).
* `IsRightMaximal`, `IsCRightExtension`, `IsRightExtension`: right-maximal substrings and their
  one-character right-extensions (Section 2).
* `IsSuffixient`, `IsSupermaximalExtension`, `smallestSuffixientSet`, `IsMinSuffixient`:
  Definitions 1–3 and Problem 2 (Section 3).
* `saRev`, `lcpRev`, `bwtRev`, `textPos`, `bwtPos`, `lcsLen`: reverse-text suffix array, LCP, BWT,
  position bijections, and longest common suffix reusing `Cslib.Algorithms.Lean.SuffixArray`,
  `Cslib.Algorithms.Lean.BurrowsWheeler`, and `List.lcpLen`.
* `psv`, `nsv`, `box`, `IsRunBreak`, `IsCRunBreak`: monotone-stack neighborhoods and run breaks.
-/

public section

namespace Papers.arxiv_2506_08225

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler

variable {α : Type*}

/-! ## Standing Text Assumptions and Substrings -/

/-- Standing assumptions of Section 2 (`arXiv:2506.08225`, `main.tex:145`): `T` has length at least
`2`, and its first character `T[0]` (the sentinel `$`) is strictly smaller than every other
character in `T` (so it occurs only at position `0`). -/
structure IsValidText [LinearOrder α] (T : List α) : Prop where
  /-- The text has length at least `2`. -/
  two_le_length : 2 ≤ T.length
  /-- The leading sentinel `T[0]` is strictly smaller than `T[i]` for every `i > 0`. -/
  head_lt : ∀ (i : ℕ) (hi : i < T.length), i ≠ 0 → T[0]'(by omega) < T[i]

/-- Effective alphabet condition of Section 2 (`main.tex:145`): every symbol of `Fin σ` appears in
`T`. -/
def EffectiveAlphabet {σ : ℕ} (T : List (Fin σ)) : Prop :=
  ∀ c : Fin σ, c ∈ T

theorem effectiveAlphabet_iff {σ : ℕ} (T : List (Fin σ)) :
    EffectiveAlphabet T ↔ ∀ c : Fin σ, c ∈ T :=
  Iff.rfl

/-- Half-open `0`-based substring `T[l..r)`: `(T.drop l).take (r - l)`. -/
def slice (T : List α) (l r : ℕ) : List α :=
  (T.drop l).take (r - l)

@[simp]
theorem slice_self (T : List α) (l : ℕ) : slice T l l = [] := by
  simp [slice]

theorem slice_eq_nil_of_le (T : List α) {l r : ℕ} (h : r ≤ l) : slice T l r = [] := by
  simp [slice, Nat.sub_eq_zero_of_le h]

theorem length_slice (T : List α) {l r : ℕ} (hr : r ≤ T.length) :
    (slice T l r).length = r - l := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem getElem_slice (T : List α) {l r k : ℕ} (hk : k < (slice T l r).length) :
    (slice T l r)[k] = T[l + k]'(by
      simp only [slice, List.length_take, List.length_drop] at hk; omega) := by
  simp [slice]

theorem slice_zero (T : List α) (r : ℕ) : slice T 0 r = T.take r := by
  simp [slice]

theorem slice_isInfix (T : List α) (l r : ℕ) : slice T l r <:+: T :=
  (List.take_prefix (r - l) (T.drop l)).isInfix.trans (List.drop_suffix l T).isInfix

theorem slice_isSuffix_take (T : List α) (l r : ℕ) :
    slice T l r <:+ T.take r := by
  rcases le_or_gt l r with hlr | hrl
  · refine ⟨T.take l, ?_⟩
    have hdrop : T.take l ++ (T.drop l).take (r - l) = T.take r := by
      have := List.take_append_drop l (T.take r)
      rw [List.take_take, Nat.min_eq_left hlr, List.drop_take] at this
      exact this
    exact hdrop
  · rw [slice_eq_nil_of_le T (le_of_lt hrl)]
    exact List.nil_suffix

theorem slice_append_singleton (T : List α) {l r : ℕ} (hlr : l ≤ r) (hr : r < T.length) :
    slice T l r ++ [T[r]] = slice T l (r + 1) := by
  refine List.ext_getElem ?_ ?_
  · rw [List.length_append, List.length_singleton, length_slice T (by omega),
      length_slice T (by omega)]
    omega
  · intro k hk1 hk2
    rw [getElem_slice T hk2]
    rw [List.length_append, List.length_singleton, length_slice T (by omega)] at hk1
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk1) with hlt | heq
    · rw [List.getElem_append_left (by rw [length_slice T (by omega)]; exact hlt),
        getElem_slice T]
    · subst heq
      rw [List.getElem_append_right (by rw [length_slice T (by omega)])]
      have hsub : r - l - (slice T l r).length = 0 := by rw [length_slice T (by omega)]; omega
      simp only [hsub, List.getElem_singleton]
      congr 1
      omega

theorem isInfix_iff_exists_slice {T w : List α} :
    w <:+: T ↔ ∃ l r, l ≤ r ∧ r ≤ T.length ∧ slice T l r = w := by
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, s.length + w.length, by omega, by simp, ?_⟩
    simp [slice]
  · rintro ⟨l, r, -, -, rfl⟩
    exact slice_isInfix T l r

theorem isSuffix_take_iff_eq_slice {T w : List α} {r : ℕ} (hr : r ≤ T.length) :
    w <:+ T.take r ↔ w.length ≤ r ∧ slice T (r - w.length) r = w := by
  constructor
  · intro hsuf
    have hlen : w.length ≤ r := by
      have := hsuf.length_le
      rw [List.length_take_of_le hr] at this
      exact this
    refine ⟨hlen, ?_⟩
    obtain ⟨p, hp⟩ := hsuf
    have hplen : p.length = r - w.length := by
      have := congrArg List.length hp
      rw [List.length_append, List.length_take_of_le hr] at this
      omega
    have h1 : (T.take r).drop (r - w.length) = w := by
      rw [← hp, ← hplen, List.drop_left]
    rw [slice, ← List.drop_take]
    simpa only [Nat.sub_sub_self hlen] using h1
  · rintro ⟨-, heq⟩
    rw [← heq]
    exact slice_isSuffix_take T _ _

theorem slice_isSuffix_slice (T : List α) {l₁ l₂ r : ℕ}
    (h12 : l₁ ≤ l₂) (h2r : l₂ ≤ r) (hr : r ≤ T.length) :
    slice T l₂ r <:+ slice T l₁ r := by
  refine ⟨slice T l₁ l₂, ?_⟩
  refine List.ext_getElem ?_ fun k hk1 _ ↦ ?_
  · rw [List.length_append, length_slice T (by omega), length_slice T hr, length_slice T hr]
    omega
  · rw [getElem_slice T]
    rw [List.length_append, length_slice T (by omega), length_slice T hr] at hk1
    by_cases hkl : k < l₂ - l₁
    · rw [List.getElem_append_left (by rw [length_slice T (by omega)]; exact hkl), getElem_slice T]
    · rw [List.getElem_append_right (by rw [length_slice T (by omega)]; omega), getElem_slice T]
      congr 1
      rw [length_slice T (by omega)]
      omega

/-- Length of the longest common suffix of `u` and `v`, reusing `List.lcpLen` from
`CslibFrontier.Foundations.Data.List.CommonPrefix`. -/
def lcsLen [DecidableEq α] (u v : List α) : ℕ :=
  List.lcpLen u.reverse v.reverse

theorem lcsLen_eq_lcpLen_reverse [DecidableEq α] (u v : List α) :
    lcsLen u v = List.lcpLen u.reverse v.reverse := by
  rfl

theorem lcsLen_comm [DecidableEq α] (u v : List α) : lcsLen u v = lcsLen v u :=
  List.lcpLen_comm u.reverse v.reverse

@[simp]
theorem lcsLen_self [DecidableEq α] (u : List α) : lcsLen u u = u.length := by
  rw [lcsLen, List.lcpLen_self, List.length_reverse]

theorem lcsLen_le_length_left [DecidableEq α] (u v : List α) : lcsLen u v ≤ u.length := by
  rw [lcsLen]
  simpa only [List.length_reverse] using List.lcpLen_le_length_left u.reverse v.reverse

theorem lcsLen_le_length_right [DecidableEq α] (u v : List α) : lcsLen u v ≤ v.length := by
  rw [lcsLen]
  simpa only [List.length_reverse] using List.lcpLen_le_length_right u.reverse v.reverse

/-- `k ≤ lcsLen u v` iff both strings have length at least `k` and share the same suffix of length
`k`. -/
theorem le_lcsLen_iff [DecidableEq α] {u v : List α} {k : ℕ} :
    k ≤ lcsLen u v ↔
      k ≤ u.length ∧ k ≤ v.length ∧ u.drop (u.length - k) = v.drop (v.length - k) := by
  rw [lcsLen, List.le_lcpLen_iff, List.length_reverse, List.length_reverse]
  refine ⟨fun ⟨hu, hv, ht⟩ ↦ ⟨hu, hv, ?_⟩, fun ⟨hu, hv, hd⟩ ↦ ⟨hu, hv, ?_⟩⟩
  · have h1 := congrArg List.reverse ht
    rw [List.reverse_take, List.reverse_take, List.reverse_reverse, List.reverse_reverse,
      List.length_reverse, List.length_reverse] at h1
    exact h1
  · have h1 := congrArg List.reverse hd
    rw [← List.take_reverse, ← List.take_reverse] at h1
    exact h1

/-- The longest common suffix of `u` and `v` as a list. -/
def lcs [DecidableEq α] (u v : List α) : List α :=
  u.drop (u.length - lcsLen u v)

theorem length_lcs [DecidableEq α] (u v : List α) : (lcs u v).length = lcsLen u v := by
  have h := lcsLen_le_length_left u v
  rw [lcs, List.length_drop]
  omega

theorem lcs_comm [DecidableEq α] (u v : List α) : lcs u v = lcs v u := by
  have h := (le_lcsLen_iff.mp (le_refl (lcsLen u v))).2.2
  dsimp only [lcs]
  rw [h, lcsLen_comm u v]

theorem lcs_isSuffix_left [DecidableEq α] (u v : List α) : lcs u v <:+ u :=
  List.drop_suffix _ u

theorem lcs_isSuffix_right [DecidableEq α] (u v : List α) : lcs u v <:+ v := by
  rw [lcs_comm]
  exact List.drop_suffix _ v

theorem lcsLen_append_singleton [DecidableEq α] (u v : List α) (a b : α) :
    lcsLen (u ++ [a]) (v ++ [b]) = if a = b then lcsLen u v + 1 else 0 := by
  simp only [lcsLen, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.lcpLen_cons_cons]

/-- If `m ≤ lcsLen (T.take (x + 1)) (T.take (y + 1))`, then the length-`m` slices ending at `x`
and `y` coincide. -/
theorem slice_eq_of_le_lcsLen [DecidableEq α] (T : List α) {x y m : ℕ}
    (hx : x < T.length) (hy : y < T.length)
    (hm : m ≤ lcsLen (T.take (x + 1)) (T.take (y + 1))) :
    slice T (x + 1 - m) (x + 1) = slice T (y + 1 - m) (y + 1) := by
  obtain ⟨hx', hy', hdrop⟩ := le_lcsLen_iff.mp hm
  rw [List.length_take_of_le (by omega)] at hx' hy'
  rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega),
    List.drop_take, List.drop_take] at hdrop
  have h1 : x + 1 - (x + 1 - m) = m := by omega
  have h2 : y + 1 - (y + 1 - m) = m := by omega
  rw [slice, slice, h1, h2]
  simpa only [h1, h2] using hdrop

/-! ## Right-Maximal Substrings, Suffixient Sets, and Supermaximal Extensions -/

/-- A substring `w` of `T` is *right-maximal* (Section 2, `main.tex:154`) if `w` is a suffix of `T`
or there exist distinct `a ≠ b` such that both `w ++ [a]` and `w ++ [b]` occur in `T`. -/
def IsRightMaximal (T w : List α) : Prop :=
  w <:+: T ∧ (w <:+ T ∨ ∃ a b : α, a ≠ b ∧ (w ++ [a]) <:+: T ∧ (w ++ [b]) <:+: T)

theorem isRightMaximal_iff (T w : List α) :
    IsRightMaximal T w ↔
      w <:+: T ∧ (w <:+ T ∨ ∃ a b : α, a ≠ b ∧ (w ++ [a]) <:+: T ∧ (w ++ [b]) <:+: T) :=
  Iff.rfl

theorem isRightMaximal_nil (T : List α) : IsRightMaximal T [] :=
  ⟨List.nil_infix, Or.inl List.nil_suffix⟩

/-- `w` is a `c`-right-extension of a right-maximal substring of `T` (`main.tex:154`). -/
def IsCRightExtension (T w : List α) (c : α) : Prop :=
  ∃ u : List α, IsRightMaximal T u ∧ w = u ++ [c] ∧ w <:+: T

theorem isCRightExtension_iff (T w : List α) (c : α) :
    IsCRightExtension T w c ↔ ∃ u : List α, IsRightMaximal T u ∧ w = u ++ [c] ∧ w <:+: T :=
  Iff.rfl

/-- `w` is a one-character right-extension of a right-maximal substring of `T` (`main.tex:154`). -/
def IsRightExtension (T w : List α) : Prop :=
  ∃ c : α, IsCRightExtension T w c

theorem isRightExtension_iff (T w : List α) :
    IsRightExtension T w ↔ ∃ c : α, IsCRightExtension T w c :=
  Iff.rfl

/-- **Definition 1** (`\label{def:suffixient}`, `main.tex:160–162`): `S ⊆ [n]` is *suffixient* for
`T` if every one-character right-extension of every right-maximal substring of `T` suffixes some
prefix `T.take (x + 1)` with `x ∈ S`. -/
def IsSuffixient (T : List α) (S : Finset (Fin T.length)) : Prop :=
  ∀ w : List α, IsRightExtension T w → ∃ x ∈ S, w <:+ T.take (x.val + 1)

theorem isSuffixient_iff (T : List α) (S : Finset (Fin T.length)) :
    IsSuffixient T S ↔ ∀ w : List α, IsRightExtension T w → ∃ x ∈ S, w <:+ T.take (x.val + 1) :=
  Iff.rfl

/-- **Definition 2** (`\label{def:supermaximal-extensions}`, `main.tex:168–170`): `w` is a
*supermaximal extension* if `w` is a one-character right-extension of a right-maximal string `u` and
is not a suffix of any other right-extension `w'` whose base `u'` differs from `u` (equivalently
`w' ≠ w`). -/
def IsSupermaximalExtension (T w : List α) : Prop :=
  IsRightExtension T w ∧ ∀ w' : List α, IsRightExtension T w' → w' ≠ w → ¬ (w <:+ w')

theorem isSupermaximalExtension_iff (T w : List α) :
    IsSupermaximalExtension T w ↔
      IsRightExtension T w ∧ ∀ w' : List α, IsRightExtension T w' → w' ≠ w → ¬ (w <:+ w') :=
  Iff.rfl

/-- Membership predicate of **Definition 3** (`\label{def:smallest-suffixient}`,
`main.tex:174–176`): given a strict total order `lt` on `Fin T.length`, `x` is selected iff
`T[1..x]` is the `lt`-maximum prefix suffixed by some supermaximal extension `w`. -/
def InSmallestSuffixient (T : List α) (lt : Fin T.length → Fin T.length → Prop)
    (x : Fin T.length) : Prop :=
  ∃ w : List α, IsSupermaximalExtension T w ∧ w <:+ T.take (x.val + 1) ∧
    ∀ y : Fin T.length, w <:+ T.take (y.val + 1) → y ≠ x → lt y x

/-- **Definition 3** (`\label{def:smallest-suffixient}`, `main.tex:174–176`): the suffixient set
induced by any total order `lt` on `[n]`. -/
noncomputable def smallestSuffixientSet (T : List α)
    (lt : Fin T.length → Fin T.length → Prop) : Finset (Fin T.length) := by
  classical
  exact Finset.univ.filter (InSmallestSuffixient T lt)

theorem mem_smallestSuffixientSet_iff (T : List α)
    (lt : Fin T.length → Fin T.length → Prop) (x : Fin T.length) :
    x ∈ smallestSuffixientSet T lt ↔
      ∃ w : List α, IsSupermaximalExtension T w ∧ w <:+ T.take (x.val + 1) ∧
        ∀ y : Fin T.length, w <:+ T.take (y.val + 1) → y ≠ x → lt y x := by
  classical
  simp [smallestSuffixientSet, InSmallestSuffixient]

/-- **Problem 2** (`\label{problem2}`, `main.tex:134–136`): `S` is a suffixient set of minimum
cardinality for `T`. -/
def IsMinSuffixient (T : List α) (S : Finset (Fin T.length)) : Prop :=
  IsSuffixient T S ∧ ∀ S' : Finset (Fin T.length), IsSuffixient T S' → S.card ≤ S'.card

theorem isMinSuffixient_iff (T : List α) (S : Finset (Fin T.length)) :
    IsMinSuffixient T S ↔
      IsSuffixient T S ∧ ∀ S' : Finset (Fin T.length), IsSuffixient T S' → S.card ≤ S'.card :=
  Iff.rfl

theorem isSuffixient_univ (T : List α) : IsSuffixient T Finset.univ := by
  intro w ⟨c, u, _, heq, hinf⟩
  obtain ⟨l, r, -, hr, hslice⟩ := isInfix_iff_exists_slice.mp hinf
  have hpos : 0 < r := by
    have hne : slice T l r ≠ [] := by
      rw [hslice, heq]
      simp
    rcases Nat.eq_zero_or_pos r with rfl | hp
    · exact absurd (slice_eq_nil_of_le T (Nat.zero_le l)) hne
    · exact hp
  refine ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, ?_⟩
  have hr1 : r - 1 + 1 = r := by omega
  rw [hr1, ← hslice]
  exact slice_isSuffix_take T l r

/-! ## Reverse-Text Suffix Array, LCP Array, BWT, and Position Bijections -/

section ReverseArrays

variable [LinearOrder α]

/-- Suffix array of the reversed text `T.reverse` (`\SAr`), reusing
`Cslib.Algorithms.Lean.SuffixArray.suffixArray`. -/
def saRev (T : List α) : List ℕ :=
  suffixArray T.reverse

/-- Longest common prefix array of `T.reverse` (`\LCPr`), reusing
`Cslib.Algorithms.Lean.SuffixArray.lcpArray`. -/
def lcpRev (T : List α) : List ℕ :=
  lcpArray T.reverse (saRev T)

theorem isSuffixArray_saRev (T : List α) : IsSuffixArray T.reverse (saRev T) :=
  isSuffixArray_suffixArray T.reverse

@[simp]
theorem length_saRev (T : List α) : (saRev T).length = T.length := by
  rw [(isSuffixArray_saRev T).length_eq, List.length_reverse]

@[simp]
theorem length_lcpRev (T : List α) : (lcpRev T).length = T.length := by
  rw [lcpRev, length_lcpArray, length_saRev]

theorem getElem_saRev_lt (T : List α) {i : ℕ} (hi : i < T.length) :
    (saRev T)[i]'(by rw [length_saRev]; exact hi) < T.length := by
  simpa only [List.length_reverse] using
    (isSuffixArray_saRev T).getElem_lt (r := i) (by rw [length_saRev]; exact hi)

theorem getElem_lcpRev_zero (T : List α) (h : 0 < T.length) :
    (lcpRev T)[0]'(by rw [length_lcpRev]; exact h) = 0 :=
  getElem_lcpArray_zero T.reverse (saRev T) (by rw [length_lcpArray, length_saRev]; exact h)

theorem getElem_lcpRev_of_pos (T : List α) {i : ℕ} (hi : i < T.length) (hpos : 0 < i) :
    (lcpRev T)[i]'(by rw [length_lcpRev]; exact hi) =
      List.lcpLen
        (T.reverse.drop ((saRev T)[i - 1]'(by rw [length_saRev]; omega)))
        (T.reverse.drop ((saRev T)[i]'(by rw [length_saRev]; exact hi))) :=
  getElem_lcpArray_of_pos T.reverse (saRev T) (by rw [length_lcpArray, length_saRev]; exact hi) hpos

theorem getD_lcpRev_eq_getElem (T : List α) {i : ℕ} (hi : i < T.length) :
    (lcpRev T).getD i 0 = (lcpRev T)[i]'(by rw [length_lcpRev]; exact hi) := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_lcpRev]; exact hi), Option.getD_some]

/-- Burrows–Wheeler Transform of `T.reverse` (`\BWTr`), defined from `saRev T`: entry `i` is the
character cyclically preceding suffix `saRev T[i]` in `T.reverse`. In `SuffixientTheory.lean` we
prove `bwtRev T = bwtLast T.reverse` for valid texts. -/
def bwtRev (T : List α) : List α :=
  List.ofFn fun i : Fin T.length ↦
    let p := (saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt)
    T.reverse[if p = 0 then T.length - 1 else p - 1]'(by
      rw [List.length_reverse]
      have hp := getElem_saRev_lt T i.isLt
      have hpos : 0 < T.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      split_ifs <;> omega)

@[simp]
theorem length_bwtRev (T : List α) : (bwtRev T).length = T.length := by
  simp [bwtRev]

theorem getElem_bwtRev (T : List α) {i : ℕ} (hi : i < T.length) :
    (bwtRev T)[i]'(by rw [length_bwtRev]; exact hi) =
      T.reverse[if (saRev T)[i]'(by rw [length_saRev]; exact hi) = 0 then T.length - 1
        else (saRev T)[i]'(by rw [length_saRev]; exact hi) - 1]'(by
          rw [List.length_reverse]
          have hp := getElem_saRev_lt T hi
          have hpos : 0 < T.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
          split_ifs <;> omega) := by
  simp [bwtRev]

/-- Position in `T` corresponding to the character `(bwtRev T)[i]` (prose specification of
`text(i)` in Section 2, `main.tex:150`). In `0`-based indexing, if `p = saRev[i] = 0` then
`bwtRev[i] = T.reverse[n - 1] = T[0]`, so `textPos T i = 0`; otherwise
`bwtRev[i] = T.reverse[p - 1] = T[n - p]`, so `textPos T i = n - p`. -/
def textPos (T : List α) (i : Fin T.length) : Fin T.length :=
  let p := (saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt)
  if hp : p = 0 then
    ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  else
    ⟨T.length - p, by have := getElem_saRev_lt T i.isLt; omega⟩

/-- Rank in `bwtRev T` corresponding to position `x` in `T` (prose specification of `bwt(x)` in
Section 2, `main.tex:150`, inverse to `textPos T`). -/
def bwtPos (T : List α) (x : Fin T.length) : Fin T.length :=
  let p := if x.val = 0 then 0 else T.length - x.val
  have hmem : p ∈ saRev T := by
    rw [(isSuffixArray_saRev T).mem_iff, List.length_reverse]
    dsimp only [p]
    split_ifs <;> omega
  ⟨(saRev T).idxOf p, by
    have := List.idxOf_lt_length_of_mem hmem
    rwa [length_saRev] at this⟩

theorem getElem_saRev_bwtPos (T : List α) (x : Fin T.length) :
    (saRev T)[(bwtPos T x).val]'(by rw [length_saRev]; exact (bwtPos T x).isLt) =
      if x.val = 0 then 0 else T.length - x.val := by
  dsimp only [bwtPos]
  exact List.getElem_idxOf _

theorem val_textPos (T : List α) (i : Fin T.length) :
    (textPos T i).val =
      if (saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt) = 0 then 0
      else T.length - (saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt) := by
  dsimp only [textPos]
  split_ifs <;> rfl

theorem textPos_bwtPos (T : List α) (x : Fin T.length) : textPos T (bwtPos T x) = x := by
  ext
  rw [val_textPos, getElem_saRev_bwtPos]
  by_cases hx : x.val = 0
  · simp [hx]
  · have hne : T.length - x.val ≠ 0 := by omega
    simp [hx, hne]
    omega

theorem bwtPos_textPos (T : List α) (i : Fin T.length) : bwtPos T (textPos T i) = i := by
  have hsa := isSuffixArray_saRev T
  ext
  apply (hsa.getElem_eq_getElem_iff (by rw [length_saRev]; exact (bwtPos T (textPos T i)).isLt)
    (by rw [length_saRev]; exact i.isLt)).mp
  rw [getElem_saRev_bwtPos, val_textPos]
  have hlt := getElem_saRev_lt T i.isLt
  split_ifs with h1 h2 h2 <;> omega

theorem getElem_textPos_eq_bwtRev (T : List α) (i : Fin T.length) :
    T[(textPos T i).val] = (bwtRev T)[i.val]'(by rw [length_bwtRev]; exact i.isLt) := by
  simp only [bwtRev, List.getElem_ofFn, List.getElem_reverse]
  have hp := getElem_saRev_lt T i.isLt
  have hpos : 0 < T.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  congr 1
  rw [val_textPos]
  split_ifs <;> omega

theorem getElem_bwtRev_bwtPos (T : List α) (x : Fin T.length) :
    (bwtRev T)[(bwtPos T x).val]'(by rw [length_bwtRev]; exact (bwtPos T x).isLt) = T[x.val] := by
  have h := getElem_textPos_eq_bwtRev T (bwtPos T x)
  simp only [textPos_bwtPos] at h
  exact h.symm

theorem textPos_eq_zero_iff (T : List α) (i : Fin T.length) :
    (textPos T i).val = 0 ↔
      (saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt) = 0 := by
  rw [val_textPos]
  have hp := getElem_saRev_lt T i.isLt
  split_ifs with h0
  · simp [h0]
  · constructor <;> omega

theorem saRev_eq_length_sub_textPos (T : List α) {i : Fin T.length}
    (hpos : (textPos T i).val ≠ 0) :
    (saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt) = T.length - (textPos T i).val := by
  have hp0 : (saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt) ≠ 0 :=
    mt (textPos_eq_zero_iff T i).mpr hpos
  have hlt := getElem_saRev_lt T i.isLt
  rw [val_textPos, ite_eq_right hp0]
  omega

/-- For any non-sentinel position `x > 0`, the suffix of `T.reverse` at rank `bwtPos T x` is
exactly `(T.take x).reverse`. -/
theorem reverse_drop_saRev_bwtPos (T : List α) {x : Fin T.length} (hx : x.val ≠ 0) :
    T.reverse.drop ((saRev T)[(bwtPos T x).val]'(by rw [length_saRev]; exact (bwtPos T x).isLt)) =
      (T.take x.val).reverse := by
  rw [getElem_saRev_bwtPos, ite_eq_right hx, List.reverse_take]

/-- For any rank `i` with `textPos T i ≠ 0`, the suffix of `T.reverse` at rank `i` is
`(T.take (textPos T i).val).reverse`. -/
theorem reverse_drop_saRev_eq_reverse_take (T : List α) {i : Fin T.length}
    (hi : (textPos T i).val ≠ 0) :
    T.reverse.drop ((saRev T)[i.val]'(by rw [length_saRev]; exact i.isLt)) =
      (T.take (textPos T i).val).reverse := by
  have h := reverse_drop_saRev_bwtPos T (x := textPos T i) hi
  simpa only [bwtPos_textPos] using h

end ReverseArrays

/-! ## Previous/Next Smaller Values, `box`, and Run Breaks -/

/-- Previous smaller value index in `l` strictly before `i`, or `-1` if no strictly smaller entry
precedes `i` (`0`-based counterpart of `\PSV(l)[i]` with sentinel `0` in `main.tex:148`). -/
def psv (l : List ℕ) (i : ℕ) : ℤ :=
  match ((List.range i).filter fun j ↦ decide (l.getD j 0 < l.getD i 0)).getLast? with
  | some j => (j : ℤ)
  | none => -1

/-- Next smaller value index in `l` strictly after `i`, or `l.length` if no strictly smaller entry
follows `i` (`0`-based counterpart of `\NSV(l)[i]` with sentinel `|l| + 1` in `main.tex:148` and
Figure 2, `main.tex:403`). -/
def nsv (l : List ℕ) (i : ℕ) : ℤ :=
  match ((List.range' (i + 1) (l.length - (i + 1))).filter
      fun j ↦ decide (l.getD j 0 < l.getD i 0)).head? with
  | some j => (j : ℤ)
  | none => (l.length : ℤ)

/-- `box l i`: the maximal interval of indices `h < l.length` around `i` with `l[i] ≤ l[h]`,
defined as `{h < l.length | psv l i < h < nsv l i}` (`main.tex:150`). -/
def box (l : List ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.range l.length).filter fun h ↦ psv l i < (h : ℤ) ∧ (h : ℤ) < nsv l i

theorem mem_box_iff (l : List ℕ) (i h : ℕ) :
    h ∈ box l i ↔ h < l.length ∧ psv l i < (h : ℤ) ∧ (h : ℤ) < nsv l i := by
  simp [box]

theorem psv_lt_self (l : List ℕ) (i : ℕ) : psv l i < (i : ℤ) := by
  unfold psv
  cases h : ((List.range i).filter fun j ↦ decide (l.getD j 0 < l.getD i 0)).getLast? with
  | none => dsimp only; omega
  | some j =>
    dsimp only
    have hmem := List.mem_of_getLast? h
    rw [List.mem_filter, List.mem_range] at hmem
    omega

theorem neg_one_le_psv (l : List ℕ) (i : ℕ) : (-1 : ℤ) ≤ psv l i := by
  unfold psv
  cases ((List.range i).filter fun j ↦ decide (l.getD j 0 < l.getD i 0)).getLast? <;>
    (dsimp only; omega)

theorem self_lt_nsv (l : List ℕ) {i : ℕ} (hi : i < l.length) : (i : ℤ) < nsv l i := by
  unfold nsv
  cases h : ((List.range' (i + 1) (l.length - (i + 1))).filter
      fun j ↦ decide (l.getD j 0 < l.getD i 0)).head? with
  | none => dsimp only; omega
  | some j =>
    dsimp only
    have hmem := List.mem_of_head? h
    rw [List.mem_filter, List.mem_range'] at hmem
    omega

theorem nsv_le_length (l : List ℕ) (i : ℕ) : nsv l i ≤ (l.length : ℤ) := by
  unfold nsv
  cases h : ((List.range' (i + 1) (l.length - (i + 1))).filter
      fun j ↦ decide (l.getD j 0 < l.getD i 0)).head? with
  | none => exact le_refl _
  | some j =>
    dsimp only
    have hmem := List.mem_of_head? h
    rw [List.mem_filter, List.mem_range'] at hmem
    omega

theorem self_mem_box (l : List ℕ) {i : ℕ} (hi : i < l.length) : i ∈ box l i :=
  (mem_box_iff l i i).mpr ⟨hi, psv_lt_self l i, self_lt_nsv l hi⟩

private theorem list_pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp [hab]

private theorem list_pairwise_lt_range' (s n : ℕ) : (List.range' s n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp [hab]

/-- If `psv l i = j ≥ 0`, then `j < i` and `l[j] < l[i]`. -/
theorem psv_spec_of_nonneg (l : List ℕ) {i j : ℕ} (h : psv l i = (j : ℤ)) :
    j < i ∧ l.getD j 0 < l.getD i 0 := by
  unfold psv at h
  cases hq : ((List.range i).filter fun k ↦ decide (l.getD k 0 < l.getD i 0)).getLast? with
  | none => rw [hq] at h; dsimp only at h; omega
  | some k =>
    rw [hq] at h
    dsimp only at h
    have hk : k = j := by omega
    subst hk
    have hmem := List.mem_of_getLast? hq
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
    exact hmem

/-- Every index `k` strictly between `psv l i` and `i` satisfies `l[i] ≤ l[k]`. -/
theorem getD_le_of_psv_lt (l : List ℕ) {i k : ℕ} (h1 : psv l i < (k : ℤ)) (h2 : k < i) :
    l.getD i 0 ≤ l.getD k 0 := by
  by_contra hlt
  push Not at hlt
  set L := (List.range i).filter fun j ↦ decide (l.getD j 0 < l.getD i 0) with hL
  have hk : k ∈ L := by
    rw [hL, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨h2, hlt⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hk
  obtain ⟨m, hm⟩ : ∃ m, L.getLast? = some m :=
    Option.isSome_iff_exists.mp (by rw [List.getLast?_eq_some_getLast hne]; rfl)
  have hpsv : psv l i = (m : ℤ) := by rw [psv, ← hL, hm]
  have hpw : L.Pairwise (· < ·) := (list_pairwise_lt_range i).filter _
  have hkm : k ≤ m := by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hk
    have hm_eq : m = L[L.length - 1]'(by omega) := by
      rw [List.getLast?_eq_some_getLast hne] at hm
      exact (Option.some.inj hm).symm.trans (List.getLast_eq_getElem hne)
    rw [hm_eq]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hidx) with hlt' | heq
    · exact le_of_lt (List.pairwise_iff_getElem.mp hpw idx (L.length - 1) hidx (by omega) hlt')
    · simp [heq]
  omega

/-- If `k < i` and `l[k] < l[i]`, then `k ≤ psv l i`. -/
theorem le_psv_of_lt (l : List ℕ) {i k : ℕ} (hk : k < i) (hlt : l.getD k 0 < l.getD i 0) :
    (k : ℤ) ≤ psv l i := by
  by_contra h
  push Not at h
  have := getD_le_of_psv_lt l h hk
  omega

/-- If `nsv l i = j < l.length`, then `i < j` and `l[j] < l[i]`. -/
theorem nsv_spec_of_lt (l : List ℕ) {i j : ℕ} (hj : j < l.length) (h : nsv l i = (j : ℤ)) :
    i < j ∧ l.getD j 0 < l.getD i 0 := by
  unfold nsv at h
  cases hq : ((List.range' (i + 1) (l.length - (i + 1))).filter
      fun k ↦ decide (l.getD k 0 < l.getD i 0)).head? with
  | none => rw [hq] at h; dsimp only at h; omega
  | some k =>
    rw [hq] at h
    dsimp only at h
    have hk : k = j := by omega
    subst hk
    have hmem := List.mem_of_head? hq
    rw [List.mem_filter, List.mem_range', decide_eq_true_eq] at hmem
    exact ⟨by omega, hmem.2⟩

/-- Every index `k` strictly between `i` and `nsv l i` satisfies `l[i] ≤ l[k]`. -/
theorem getD_le_of_lt_nsv (l : List ℕ) {i k : ℕ} (h1 : i < k) (h2 : (k : ℤ) < nsv l i) :
    l.getD i 0 ≤ l.getD k 0 := by
  have hklen : k < l.length := by have := nsv_le_length l i; omega
  by_contra hlt
  push Not at hlt
  set L := (List.range' (i + 1) (l.length - (i + 1))).filter
    fun j ↦ decide (l.getD j 0 < l.getD i 0) with hL
  have hk : k ∈ L := by
    rw [hL, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, hlt⟩
  have hne : L ≠ [] := List.ne_nil_of_mem hk
  obtain ⟨m, hm⟩ : ∃ m, L.head? = some m :=
    Option.isSome_iff_exists.mp (by rw [List.head?_eq_some_head hne]; rfl)
  have hnsv : nsv l i = (m : ℤ) := by rw [nsv, ← hL, hm]
  have hpw : L.Pairwise (· < ·) := (list_pairwise_lt_range' _ _).filter _
  have hmk : m ≤ k := by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hk
    have hm_eq : m = L[0]'(Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne).ne') := by
      rw [List.head?_eq_some_head hne] at hm
      exact (Option.some.inj hm).symm.trans (List.head_eq_getElem_zero hne)
    rw [hm_eq]
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact le_refl _
    · exact le_of_lt (List.pairwise_iff_getElem.mp hpw 0 idx (by omega) hidx hpos)
  omega

/-- If `i < k` and `l[k] < l[i]`, then `nsv l i ≤ k`. -/
theorem nsv_le_of_lt (l : List ℕ) {i k : ℕ} (h1 : i < k) (hlt : l.getD k 0 < l.getD i 0) :
    nsv l i ≤ (k : ℤ) := by
  by_contra h
  push Not at h
  have := getD_le_of_lt_nsv l h1 h
  omega

/-- Maximal-interval characterization of `box l i` (`main.tex:150`): `h ∈ box l i` iff
`h < l.length` and every index between `i` and `h` (inclusive) has value at least `l[i]`. -/
theorem mem_box_iff_forall_between (l : List ℕ) {i h : ℕ} (hi : i < l.length) :
    h ∈ box l i ↔
      h < l.length ∧ ∀ k, min i h ≤ k → k ≤ max i h → l.getD i 0 ≤ l.getD k 0 := by
  rw [mem_box_iff]
  constructor
  · rintro ⟨hh, hp, hn⟩
    refine ⟨hh, fun k hmin hmax ↦ ?_⟩
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · exact getD_le_of_psv_lt l (by omega) hlt
    · exact le_refl _
    · exact getD_le_of_lt_nsv l hgt (by omega)
  · rintro ⟨hh, hall⟩
    refine ⟨hh, ?_, ?_⟩
    · by_contra hle
      push Not at hle
      rcases lt_or_ge (psv l i) 0 with hneg | hnn
      · omega
      · lift psv l i to ℕ using hnn with p hp
        have ⟨hpi, hplt⟩ := psv_spec_of_nonneg l hp.symm
        have := hall p (by omega) (by omega)
        omega
    · by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le (nsv_le_length l i) with hlt | heq
      · have hnn : 0 ≤ nsv l i := by have := self_lt_nsv l hi; omega
        lift nsv l i to ℕ using hnn with q hq
        have ⟨hiq, hqlt⟩ := nsv_spec_of_lt l (by omega) hq.symm
        have := hall q (by omega) (by omega)
        omega
      · omega

/-- Shorthand for `psv (lcpRev T) i`. -/
def psvRev [LinearOrder α] (T : List α) (i : ℕ) : ℤ :=
  psv (lcpRev T) i

theorem psvRev_eq [LinearOrder α] (T : List α) (i : ℕ) : psvRev T i = psv (lcpRev T) i := by
  rfl

/-- Shorthand for `nsv (lcpRev T) i`. -/
def nsvRev [LinearOrder α] (T : List α) (i : ℕ) : ℤ :=
  nsv (lcpRev T) i

theorem nsvRev_eq [LinearOrder α] (T : List α) (i : ℕ) : nsvRev T i = nsv (lcpRev T) i := by
  rfl

/-- Shorthand for `box (lcpRev T) i`. -/
def boxRev [LinearOrder α] (T : List α) (i : ℕ) : Finset ℕ :=
  box (lcpRev T) i

theorem boxRev_eq [LinearOrder α] (T : List α) (i : ℕ) : boxRev T i = box (lcpRev T) i := by
  rfl

/-- Index `i ∈ [1, n - 1]` (corresponding to `1`-based `[2, n]`) is a *run break* in `bwtRev T`
if `(bwtRev T)[i - 1] ≠ (bwtRev T)[i]` (`main.tex:150`). -/
structure IsRunBreak [LinearOrder α] (T : List α) (i : ℕ) : Prop where
  /-- `i` is at least `1` (`2` in `1`-based indexing). -/
  one_le : 1 ≤ i
  /-- `i` is within the length of `T`. -/
  lt_length : i < T.length
  /-- Adjacent entries of `bwtRev T` at `i - 1` and `i` differ. -/
  ne : (bwtRev T)[i - 1]'(by rw [length_bwtRev]; omega) ≠
    (bwtRev T)[i]'(by rw [length_bwtRev]; exact lt_length)

/-- Index `i` is a `c`-*run break* (`main.tex:150`) if `i` is a run break and one of the two
adjacent characters `(bwtRev T)[i - 1]` or `(bwtRev T)[i]` equals `c`. -/
structure IsCRunBreak [LinearOrder α] (T : List α) (c : α) (i : ℕ) : Prop where
  /-- `i` is a run break in `bwtRev T`. -/
  isRunBreak : IsRunBreak T i
  /-- Either `(bwtRev T)[i - 1] = c` or `(bwtRev T)[i] = c`. -/
  eq_left_or_right :
    (bwtRev T)[i - 1]'(by
      rw [length_bwtRev]; have := isRunBreak.one_le; have := isRunBreak.lt_length; omega) = c ∨
      (bwtRev T)[i]'(by rw [length_bwtRev]; exact isRunBreak.lt_length) = c

end Papers.arxiv_2506_08225
