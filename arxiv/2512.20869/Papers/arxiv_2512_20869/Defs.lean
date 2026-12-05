module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe A. Louza, Arnaud Lefebvre, "In-Place
   BWT and Lyndon Array Construction in Constant Space", arXiv:2512.20869,
   https://arxiv.org/abs/2512.20869. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import Mathlib.Order.WithBot

import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Data.List.MinMax

/-!
# Preliminaries for In-Place BWT and Lyndon Array Construction

Formalization of Section 2 (`sec:prelim`, `main.tex:174-273`) of Felipe A. Louza and Arnaud
Lefebvre, *"In-Place BWT and Lyndon Array Construction in Constant Space"* (`arXiv:2512.20869`).

## Main definitions

* `Papers.arxiv_2512_20869.HasUniqueEndMarker`: words over `WithBot α` terminated by a unique
  smallest sentinel `⊥` (`$`).
* `Papers.arxiv_2512_20869.IsSentineled`: words in `Σ$` (nonempty strings over `α` followed by
  `$`, hence length `≥ 2`).
* `Papers.arxiv_2512_20869.IsSuffixArray`, `suffixArray`, `bwtLast`: direct reuse of
  `Cslib.Algorithms.Lean.SuffixArray` and `Cslib.Algorithms.Lean.BurrowsWheeler`.
* `Papers.arxiv_2512_20869.IsInverseSuffixArray`, `inverseSuffixArray`: the inverse suffix array
  `ISA` satisfying `ISA[SA[r]] = r` (`main.tex:219-221`).
* `Papers.arxiv_2512_20869.bwt`: the suffix-array-based Burrows--Wheeler transform
  (`main.tex:228-232`).
* `Papers.arxiv_2512_20869.IsLyndon`, `lyndonLen`, `lyndonArray`: Lyndon words and the Lyndon
  array `LA` (`main.tex:238-243`).
* `Papers.arxiv_2512_20869.nsv`, `laFromIsa`: the next-smaller-value function `NSV_ISA` and the
  derived array `LA[i] = NSV_ISA(i) - i` (`eq:NSVisa`, `main.tex:251-257`).

## Main results

* `Papers.arxiv_2512_20869.bwt_eq_bwtLast`: for any word with a unique end marker, the
  suffix-array BWT coincides with `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast`.
* `Papers.arxiv_2512_20869.bwt_singleton_bot`, `bwt_pair_bot`,
  `inverseSuffixArray_singleton_bot`, `inverseSuffixArray_pair_bot`: base cases (`main.tex:286-288`,
  `main.tex:386-388`).
-/

public section

namespace Papers.arxiv_2512_20869

/-! ## Upstream suffix-array and BWT abbreviations -/

/-- Suffix-array specification, reusing `Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray`. -/
public abbrev IsSuffixArray {α : Type*} [LinearOrder α] (w : List α) (sa : List ℕ) : Prop :=
  Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray w sa

/-- Reference suffix array, reusing `Cslib.Algorithms.Lean.SuffixArray.suffixArray`. -/
public abbrev suffixArray {α : Type*} [LinearOrder α] (w : List α) : List ℕ :=
  Cslib.Algorithms.Lean.SuffixArray.suffixArray w

/-- Last column of the sorted rotation matrix, reusing
`Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast`. -/
public abbrev bwtLast {α : Type*} [LinearOrder α] (w : List α) : List α :=
  Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast w

/-! ## Sentineled strings `Σ$` -/

/-- A word `T` over `WithBot α` terminated by a unique end marker `⊥` (`$`) at its last position,
with all preceding symbols strictly greater than `⊥` (lying in `α`). -/
structure HasUniqueEndMarker {α : Type*} (T : List (WithBot α)) : Prop where
  /-- The word is nonempty. -/
  length_pos : 0 < T.length
  /-- Every symbol strictly before the last index is not the end marker `⊥`. -/
  ne_bot_of_lt : ∀ i (hi : i < T.length - 1), T[i] ≠ ⊥
  /-- The final symbol is the end marker `⊥`. -/
  getLast_eq_bot : T[T.length - 1]'(Nat.sub_lt length_pos Nat.zero_lt_one) = ⊥

/-- A sentineled string `T ∈ Σ$` (`main.tex:203-204`): a nonempty string over `α` terminated by the
unique smallest end marker `⊥` (`$`), hence of length at least `2`. -/
structure IsSentineled {α : Type*} (T : List (WithBot α)) : Prop extends
    HasUniqueEndMarker T where
  /-- `T` has at least two symbols (at least one symbol from `α` followed by `$`). -/
  two_le_length : 2 ≤ T.length

/-- Append the sentinel `⊥` (`$`) to a string `u` over `α`. -/
@[expose] def withSentinel {α : Type*} (u : List α) : List (WithBot α) :=
  u.map WithBot.some ++ [⊥]

@[simp] theorem length_withSentinel {α : Type*} (u : List α) :
    (withSentinel u).length = u.length + 1 := by
  simp [withSentinel]

theorem hasUniqueEndMarker_withSentinel {α : Type*} (u : List α) :
    HasUniqueEndMarker (withSentinel u) where
  length_pos := by simp [withSentinel]
  ne_bot_of_lt i hi := by
    simp only [length_withSentinel, Nat.add_sub_cancel] at hi
    simp only [withSentinel]
    rw [List.getElem_append_left (by simpa using hi)]
    simp
  getLast_eq_bot := by
    simp [withSentinel]

theorem isSentineled_withSentinel {α : Type*} {u : List α} (hu : u ≠ []) :
    IsSentineled (withSentinel u) where
  toHasUniqueEndMarker := hasUniqueEndMarker_withSentinel u
  two_le_length := by
    have hpos : 0 < u.length := List.length_pos_iff.mpr hu
    simp only [length_withSentinel]
    omega

theorem isSentineled_iff_exists_nonempty {α : Type*} {T : List (WithBot α)} :
    IsSentineled T ↔ ∃ u : List α, u ≠ [] ∧ T = withSentinel u := by
  constructor
  · intro h
    have hlen : 2 ≤ T.length := h.two_le_length
    let p := T.take (T.length - 1)
    have hp_ne : ∀ x ∈ p, x ≠ ⊥ := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi' : i < T.length - 1 := by
        simp only [p, List.length_take] at hi
        omega
      simpa only [p, List.getElem_take] using h.ne_bot_of_lt i hi'
    let unbot : WithBot α → Option α
      | ⊥ => none
      | (c : α) => some c
    let u : List α := p.filterMap unbot
    have hmap : u.map WithBot.some = p := by
      have aux : ∀ l : List (WithBot α), (∀ x ∈ l, x ≠ ⊥) →
          (l.filterMap unbot).map WithBot.some = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a tl ih =>
          cases a with
          | bot => exact absurd rfl (hl ⊥ (List.mem_cons_self ..))
          | coe c =>
            change WithBot.some c :: (tl.filterMap unbot).map WithBot.some = (c : WithBot α) :: tl
            rw [ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))]
      exact aux p hp_ne
    refine ⟨u, ?_, ?_⟩
    · intro hu
      have hplen : p.length = T.length - 1 := by simp [p]
      have : p = [] := by simpa [hu] using hmap.symm
      rw [this] at hplen
      simp at hplen
      omega
    · refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
      · have hplen : u.length = T.length - 1 := by
          have := congrArg List.length hmap
          simpa [p] using this
        simp only [length_withSentinel, hplen]
        omega
      · simp only [withSentinel, hmap]
        by_cases hlt : i < T.length - 1
        · have hp_lt : i < p.length := by simp [p]; omega
          rw [List.getElem_append_left hp_lt]
          simp [p]
        · have hi_eq : i = T.length - 1 := by omega
          have hp_len : p.length = T.length - 1 := by simp [p]
          rw [List.getElem_append_right (by omega)]
          simp only [hp_len, hi_eq, Nat.sub_self, List.getElem_singleton]
          exact h.getLast_eq_bot
  · rintro ⟨u, hu, rfl⟩
    exact isSentineled_withSentinel hu

namespace HasUniqueEndMarker

variable {α : Type*} {T : List (WithBot α)}

theorem ne_nil (h : HasUniqueEndMarker T) : T ≠ [] :=
  List.ne_nil_of_length_pos h.length_pos

theorem getElem_eq_bot_iff (h : HasUniqueEndMarker T) {i : ℕ} (hi : i < T.length) :
    T[i] = ⊥ ↔ i = T.length - 1 := by
  constructor
  · intro hbot
    by_contra hne
    exact h.ne_bot_of_lt i (by omega) hbot
  · rintro rfl
    exact h.getLast_eq_bot

theorem bot_lt_getElem [LinearOrder α] (h : HasUniqueEndMarker T) {i : ℕ}
    (hi : i < T.length - 1) : (⊥ : WithBot α) < T[i] :=
  bot_lt_iff_ne_bot.mpr (h.ne_bot_of_lt i hi)

theorem drop (h : HasUniqueEndMarker T) {s : ℕ} (hs : s < T.length) :
    HasUniqueEndMarker (T.drop s) where
  length_pos := by simp only [List.length_drop]; omega
  ne_bot_of_lt i hi := by
    simp only [List.length_drop] at hi
    rw [List.getElem_drop]
    exact h.ne_bot_of_lt (s + i) (by omega)
  getLast_eq_bot := by
    rw [List.getElem_drop]
    have hidx : s + ((T.drop s).length - 1) = T.length - 1 := by
      simp only [List.length_drop]
      omega
    simp only [hidx]
    exact h.getLast_eq_bot

theorem drop_singleton (h : HasUniqueEndMarker T) :
    T.drop (T.length - 1) = [⊥] := by
  have hpos := h.length_pos
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  have hi0 : i = 0 := by simp at hi₂; omega
  subst hi0
  simp only [List.getElem_drop, Nat.add_zero, List.getElem_singleton]
  exact h.getLast_eq_bot

theorem drop_pair (h : HasUniqueEndMarker T) (h2 : 2 ≤ T.length) :
    T.drop (T.length - 2) = [T[T.length - 2]'(by omega), ⊥] := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_cons, List.length_nil] at hi₂
  match i with
  | 0 => simp
  | 1 =>
    simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_cons_zero]
    have hidx : T.length - 2 + 1 = T.length - 1 := by omega
    simp only [hidx]
    exact h.getLast_eq_bot
  | n + 2 =>
    exfalso
    omega

end HasUniqueEndMarker

theorem IsSentineled.drop {α : Type*} {T : List (WithBot α)} (h : IsSentineled T)
    {s : ℕ} (hs : s + 2 ≤ T.length) : IsSentineled (T.drop s) where
  toHasUniqueEndMarker := h.toHasUniqueEndMarker.drop (by omega)
  two_le_length := by simp only [List.length_drop]; omega

/-! ## Inverse suffix array `ISA` -/

/-- `isa` is the inverse suffix array of `w`: it has length `|w|` and maps each suffix starting
position `sa[r]` to its lexicographic rank `r` (`main.tex:219-221`). -/
structure IsInverseSuffixArray {α : Type*} [LinearOrder α] (w : List α) (isa : List ℕ) : Prop where
  /-- `isa` has the same length as `w`. -/
  length_eq : isa.length = w.length
  /-- For every rank `r`, `isa[sa[r]] = r`. -/
  getElem_suffixArray : ∀ r (hr : r < (suffixArray w).length),
    isa[(suffixArray w)[r]]'(by
      have hsa : IsSuffixArray w (suffixArray w) :=
        Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray w
      have hlt : (suffixArray w)[r] < w.length := hsa.getElem_lt hr
      omega) = r

/-- The inverse suffix array of `w`: `ISA[i]` is the lexicographic rank of suffix `w.drop i`
among all nonempty suffixes of `w` (`main.tex:219-221`). -/
@[expose] def inverseSuffixArray {α : Type*} [LinearOrder α] (w : List α) : List ℕ :=
  (List.range w.length).map (suffixArray w).idxOf

@[simp] theorem length_inverseSuffixArray {α : Type*} [LinearOrder α] (w : List α) :
    (inverseSuffixArray w).length = w.length := by
  simp [inverseSuffixArray]

theorem getElem_inverseSuffixArray {α : Type*} [LinearOrder α] (w : List α) {i : ℕ}
    (hi : i < (inverseSuffixArray w).length) :
    (inverseSuffixArray w)[i] = (suffixArray w).idxOf i := by
  simp [inverseSuffixArray]

theorem getElem_inverseSuffixArray_lt {α : Type*} [LinearOrder α] (w : List α) {i : ℕ}
    (hi : i < (inverseSuffixArray w).length) :
    (inverseSuffixArray w)[i] < w.length := by
  have hsa := Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray w
  rw [getElem_inverseSuffixArray, ← hsa.length_eq]
  exact List.idxOf_lt_length_of_mem (hsa.mem_iff.mpr (by simpa using hi))

theorem getElem_suffixArray_inverseSuffixArray {α : Type*} [LinearOrder α] (w : List α) {i : ℕ}
    (hi : i < w.length) :
    (suffixArray w)[(inverseSuffixArray w)[i]'(by simpa using hi)]'(by
      have hsa := Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray w
      rw [hsa.length_eq]
      exact getElem_inverseSuffixArray_lt w (by simpa using hi)) = i := by
  have hsa := Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray w
  simp only [getElem_inverseSuffixArray]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hsa.mem_iff.mpr hi))

theorem getElem_inverseSuffixArray_suffixArray {α : Type*} [LinearOrder α] (w : List α) {r : ℕ}
    (hr : r < (suffixArray w).length) :
    (inverseSuffixArray w)[(suffixArray w)[r]]'(by
      have hsa := Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray w
      have hlt := hsa.getElem_lt hr
      simpa using hlt) = r := by
  have hsa := Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray w
  simp only [getElem_inverseSuffixArray]
  exact hsa.nodup.idxOf_getElem r hr

theorem isInverseSuffixArray_inverseSuffixArray {α : Type*} [LinearOrder α] (w : List α) :
    IsInverseSuffixArray w (inverseSuffixArray w) where
  length_eq := length_inverseSuffixArray w
  getElem_suffixArray := fun _ hr ↦ getElem_inverseSuffixArray_suffixArray w hr

theorem isInverseSuffixArray_iff_eq {α : Type*} [LinearOrder α] {w : List α} {isa : List ℕ} :
    IsInverseSuffixArray w isa ↔ isa = inverseSuffixArray w := by
  constructor
  · intro h
    refine List.ext_getElem (by simp [h.length_eq]) fun i hi₁ hi₂ ↦ ?_
    have hiw : i < w.length := by simpa using hi₂
    have hsa := Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray w
    obtain ⟨r, hr, hsr⟩ := hsa.exists_getElem_eq hiw
    have h1 := h.getElem_suffixArray r hr
    have h2 := getElem_inverseSuffixArray_suffixArray w hr
    simp only [hsr] at h1 h2
    exact h1.trans h2.symm
  · rintro rfl
    exact isInverseSuffixArray_inverseSuffixArray w

/-- Rank order in `ISA` coincides with lexicographic order on suffixes (`main.tex:221`). -/
theorem inverseSuffixArray_lt_iff {α : Type*} [LinearOrder α] (w : List α) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) :
    (inverseSuffixArray w)[i]'(by simpa using hi) <
      (inverseSuffixArray w)[j]'(by simpa using hj) ↔
      w.drop i < w.drop j := by
  have hsa := Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray w
  have hri : (inverseSuffixArray w)[i]'(by simpa using hi) < (suffixArray w).length := by
    rw [hsa.length_eq]
    exact getElem_inverseSuffixArray_lt w (by simpa using hi)
  have hrj : (inverseSuffixArray w)[j]'(by simpa using hj) < (suffixArray w).length := by
    rw [hsa.length_eq]
    exact getElem_inverseSuffixArray_lt w (by simpa using hj)
  rw [hsa.lt_iff_drop_lt hri hrj,
    getElem_suffixArray_inverseSuffixArray w hi,
    getElem_suffixArray_inverseSuffixArray w hj]

theorem inverseSuffixArray_inj {α : Type*} [LinearOrder α] (w : List α) {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length)
    (heq : (inverseSuffixArray w)[i]'(by simpa using hi) =
      (inverseSuffixArray w)[j]'(by simpa using hj)) : i = j := by
  have h1 := getElem_suffixArray_inverseSuffixArray w hi
  have h2 := getElem_suffixArray_inverseSuffixArray w hj
  rw [← h1, ← h2]
  simp [heq]

/-- `ISA[i]` equals the number of suffixes strictly smaller than `w.drop i`. -/
theorem getElem_inverseSuffixArray_eq_countP {α : Type*} [LinearOrder α] (w : List α) {i : ℕ}
    (hi : i < w.length) :
    (inverseSuffixArray w)[i]'(by simpa using hi) =
      (List.range w.length).countP (fun j ↦ decide (w.drop j < w.drop i)) := by
  have hsa : IsSuffixArray w (suffixArray w) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray w
  rw [← hsa.perm.countP_eq]
  set r := (inverseSuffixArray w)[i]'(by simpa using hi)
  have hr : r < (suffixArray w).length := by
    rw [hsa.length_eq]
    exact getElem_inverseSuffixArray_lt w (by simpa using hi)
  have hsr : (suffixArray w)[r] = i := getElem_suffixArray_inverseSuffixArray w hi
  have hsplit : suffixArray w = (suffixArray w).take r ++ (suffixArray w).drop r :=
    (List.take_append_drop r (suffixArray w)).symm
  rw [hsplit, List.countP_append]
  have htake : ((suffixArray w).take r).countP (fun j ↦ decide (w.drop j < w.drop i)) = r := by
    rw [List.countP_eq_length.mpr ?_, List.length_take_of_le (le_of_lt hr)]
    intro j hj
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hj
    have hqr : q < r := by simp only [List.length_take] at hq; omega
    simp only [List.getElem_take, decide_eq_true_eq]
    rw [← hsr]
    exact hsa.drop_lt_drop hqr hr
  have hdrop : ((suffixArray w).drop r).countP (fun j ↦ decide (w.drop j < w.drop i)) = 0 := by
    rw [List.countP_eq_zero]
    intro j hj
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hj
    simp only [List.length_drop] at hq
    simp only [List.getElem_drop, decide_eq_true_eq, not_lt]
    rw [← hsr]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp
    · exact le_of_lt (hsa.drop_lt_drop (by omega) (by omega))
  omega

theorem inverseSuffixArray_perm {α : Type*} [LinearOrder α] (w : List α) :
    (inverseSuffixArray w).Perm (List.range w.length) := by
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun r ↦ ?_
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hiw : i < w.length := by simpa using hi
    have hjw : j < w.length := by simpa using hj
    ext
    exact inverseSuffixArray_inj w hiw hjw heq
  · rw [List.mem_range]
    constructor
    · intro hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      exact getElem_inverseSuffixArray_lt w hi
    · intro hr
      have hsa := Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray w
      have hr' : r < (suffixArray w).length := by rwa [hsa.length_eq]
      have hlt : (suffixArray w)[r] < w.length := hsa.getElem_lt hr'
      rw [← getElem_inverseSuffixArray_suffixArray w hr']
      exact List.getElem_mem (by simpa using hlt)

/-- Compute `inverseSuffixArray w` directly from any equality `suffixArray w = sa`. -/
theorem inverseSuffixArray_eq_of_suffixArray {α : Type*} [LinearOrder α] {w : List α}
    {sa : List ℕ} (hsa : suffixArray w = sa) :
    inverseSuffixArray w = (List.range w.length).map (sa.idxOf ·) := by
  rw [inverseSuffixArray, hsa]

/-! ## Suffix-array BWT and equivalence with `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast` -/

/-- The Burrows--Wheeler transform defined via the suffix array (`main.tex:228-232`):
`BWT[i] = T[SA[i] - 1]` if `SA[i] > 0`, and `⊥` (`$`) if `SA[i] = 0`. -/
@[expose] def bwt {α : Type*} [LinearOrder α] (T : List (WithBot α)) : List (WithBot α) :=
  (suffixArray T).map fun k ↦ if 0 < k then T[k - 1]?.getD ⊥ else ⊥

/-- Compute `bwt T` directly from any equality `suffixArray T = sa`. -/
theorem bwt_eq_of_suffixArray {α : Type*} [LinearOrder α] {T : List (WithBot α)} {sa : List ℕ}
    (hsa : suffixArray T = sa) :
    bwt T = sa.map fun k ↦ if 0 < k then T[k - 1]?.getD ⊥ else ⊥ := by
  rw [bwt, hsa]

@[simp] theorem length_bwt {α : Type*} [LinearOrder α] (T : List (WithBot α)) :
    (bwt T).length = T.length := by
  simp [bwt, (Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray T).length_eq]

theorem getElem_bwt {α : Type*} [LinearOrder α] (T : List (WithBot α)) {r : ℕ}
    (hr : r < (bwt T).length) :
    (bwt T)[r] =
      if hpos : 0 < (suffixArray T)[r]'(by
          have hsa : IsSuffixArray T (suffixArray T) :=
            Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray T
          simpa [hsa.length_eq] using hr)
      then T[(suffixArray T)[r]'(by
          have hsa : IsSuffixArray T (suffixArray T) :=
            Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray T
          simpa [hsa.length_eq] using hr) - 1]'(by
          have hsa : IsSuffixArray T (suffixArray T) :=
            Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray T
          have hlt : (suffixArray T)[r]'(by simpa [hsa.length_eq] using hr) < T.length :=
            hsa.getElem_lt (by simpa [hsa.length_eq] using hr)
          omega)
      else ⊥ := by
  have hsa : IsSuffixArray T (suffixArray T) :=
    Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray T
  have hr' : r < (suffixArray T).length := by simpa [hsa.length_eq] using hr
  have hlt : (suffixArray T)[r] < T.length := hsa.getElem_lt hr'
  simp only [bwt, List.getElem_map]
  split_ifs with hpos
  · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rfl

private theorem list_lt_iff_take_lt_of_take_ne {α : Type*} [LinearOrder α] {a b : List α} {m : ℕ}
    (ha : m ≤ a.length) (hb : m ≤ b.length) (hne : a.take m ≠ b.take m) :
    a < b ↔ a.take m < b.take m := by
  have hlen : (a.take m).length = (b.take m).length := by
    rw [List.length_take_of_le ha, List.length_take_of_le hb]
  constructor
  · intro hab
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exfalso
      have hba : b < a := by
        rw [← List.take_append_drop m b, ← List.take_append_drop m a]
        exact List.append_lt_append_of_lt_of_length_eq hgt hlen.symm _ _
      exact lt_asymm hab hba
  · intro hlt
    rw [← List.take_append_drop m a, ← List.take_append_drop m b]
    exact List.append_lt_append_of_lt_of_length_eq hlt hlen _ _

/-- For a word with a unique end marker `⊥`, cyclic rotations compare identically to suffixes. -/
theorem rotate_lt_rotate_iff_drop_lt {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : HasUniqueEndMarker T) {i j : ℕ} (hi : i < T.length) (hj : j < T.length) :
    T.rotate i < T.rotate j ↔ T.drop i < T.drop j := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · set m := min (T.length - i) (T.length - j)
    have hm_pos : 0 < m := by omega
    have htake_rot_i : (T.rotate i).take m = (T.drop i).take m := by
      rw [List.rotate_eq_drop_append_take (le_of_lt hi),
        List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
    have htake_rot_j : (T.rotate j).take m = (T.drop j).take m := by
      rw [List.rotate_eq_drop_append_take (le_of_lt hj),
        List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
    have hne : (T.drop i).take m ≠ (T.drop j).take m := by
      intro heq
      have hget := congrArg (fun l ↦ l[m - 1]?) heq
      have hm1 : m - 1 < m := Nat.sub_lt hm_pos Nat.zero_lt_one
      have hli : m - 1 < ((T.drop i).take m).length := by
        rw [List.length_take_of_le (by simp only [List.length_drop]; omega)]; exact hm1
      have hlj : m - 1 < ((T.drop j).take m).length := by
        rw [List.length_take_of_le (by simp only [List.length_drop]; omega)]; exact hm1
      rw [List.getElem?_eq_getElem hli, List.getElem?_eq_getElem hlj,
        List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop] at hget
      have hval := Option.some.inj hget
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hjm : j + (m - 1) = T.length - 1 := by omega
        have him : i + (m - 1) < T.length - 1 := by omega
        simp only [hjm] at hval
        rw [hT.getLast_eq_bot] at hval
        exact hT.ne_bot_of_lt (i + (m - 1)) him hval
      · have him : i + (m - 1) = T.length - 1 := by omega
        have hjm : j + (m - 1) < T.length - 1 := by omega
        simp only [him] at hval
        rw [hT.getLast_eq_bot] at hval
        exact hT.ne_bot_of_lt (j + (m - 1)) hjm hval.symm
    have h1 := list_lt_iff_take_lt_of_take_ne (a := T.rotate i) (b := T.rotate j) (m := m)
      (by simp only [List.length_rotate]; omega) (by simp only [List.length_rotate]; omega)
      (by rw [htake_rot_i, htake_rot_j]; exact hne)
    have h2 := list_lt_iff_take_lt_of_take_ne (a := T.drop i) (b := T.drop j) (m := m)
      (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega) hne
    rw [h1, htake_rot_i, htake_rot_j, ← h2]

private theorem getLast?_rotate_of_hasUniqueEndMarker {α : Type*} {T : List (WithBot α)}
    (hT : HasUniqueEndMarker T) {k : ℕ} (hk : k < T.length) :
    (T.rotate k).getLast? = some (if 0 < k then T[k - 1]?.getD ⊥ else ⊥) := by
  rw [List.rotate_eq_drop_append_take (le_of_lt hk)]
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp only [List.drop_zero, List.take_zero, List.append_nil, lt_irrefl, ↓reduceIte]
    have hlast_lt : T.length - 1 < T.length := Nat.sub_lt hT.length_pos Nat.zero_lt_one
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt, hT.getLast_eq_bot]
  · have hne : T.take k ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_getElem?,
      List.length_take_of_le (le_of_lt hk),
      List.getElem?_eq_getElem (by rw [List.length_take_of_le (le_of_lt hk)]; omega),
      List.getElem_take]
    simp only [hpos, ↓reduceIte, List.getElem?_eq_getElem (by omega : k - 1 < T.length),
      Option.getD_some]

/-- For any word with a unique end marker, the suffix-array Burrows--Wheeler transform (`bwt`)
equals `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast`. -/
theorem bwt_eq_bwtLast {α : Type*} [LinearOrder α] {T : List (WithBot α)}
    (hT : HasUniqueEndMarker T) : bwt T = bwtLast T := by
  have hsa := Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray T
  have hmat : Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix T =
      (suffixArray T).map (T.rotate ·) := by
    apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    · exact Cslib.Algorithms.Lean.BurrowsWheeler.pairwise_bwtMatrix T
    · refine List.Pairwise.map _ ?_ (List.Pairwise.and_mem.mp hsa.sorted)
      rintro i j ⟨hi, hj, hij⟩
      exact le_of_lt ((rotate_lt_rotate_iff_drop_lt hT
        (hsa.mem_iff.mp hi) (hsa.mem_iff.mp hj)).mpr hij)
    · refine (Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix_perm T).trans ?_
      have hcyc : T.cyclicPermutations = (List.range T.length).map (T.rotate ·) := by
        refine List.ext_getElem (by simp [List.length_cyclicPermutations_of_ne_nil T hT.ne_nil])
          fun i hi₁ hi₂ ↦ ?_
        simp only [List.length_map, List.length_range] at hi₂
        simp [List.getElem_cyclicPermutations]
      rw [hcyc]
      exact hsa.perm.symm.map _
  have hlen : (bwt T).length = (bwtLast T).length := by
    rw [length_bwt, Cslib.Algorithms.Lean.BurrowsWheeler.length_bwtLast]
  refine List.ext_getElem hlen fun r hr₁ hr₂ ↦ ?_
  have hr_sa : r < (suffixArray T).length := by simpa [hsa.length_eq] using hr₁
  have hlt : (suffixArray T)[r] < T.length := hsa.getElem_lt hr_sa
  have hlast : (bwtLast T)[r]? = some ((bwt T)[r]) := by
    rw [Cslib.Algorithms.Lean.BurrowsWheeler.getElem?_bwtLast, hmat,
      List.getElem?_eq_getElem (by simpa using hr_sa), List.getElem_map, Option.bind_some,
      getLast?_rotate_of_hasUniqueEndMarker hT hlt]
    simp [bwt]
  rw [List.getElem?_eq_getElem hr₂] at hlast
  exact (Option.some.inj hlast).symm

/-! ## Base cases (`main.tex:286-288`, `main.tex:386-388`) -/

theorem suffixArray_singleton_bot {α : Type*} [LinearOrder α] :
    suffixArray ([(⊥ : WithBot α)]) = [0] := by
  symm
  rw [← Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff_eq_suffixArray]
  exact ⟨List.Perm.refl _, by simp⟩

theorem suffixArray_pair_bot {α : Type*} [LinearOrder α] (c : α) :
    suffixArray ([(c : WithBot α), ⊥]) = [1, 0] := by
  symm
  rw [← Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_iff_eq_suffixArray]
  refine ⟨?_, ?_⟩
  · change [1, 0].Perm [0, 1]
    exact List.Perm.swap 0 1 []
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.drop_succ_cons,
      List.drop_zero, List.Pairwise.nil, and_true]
    exact ⟨List.Lex.rel (WithBot.bot_lt_coe c), by simp⟩

/-- Base case `BWT(T_{n-1}) = T_{n-1}` (`main.tex:287`). -/
theorem bwt_singleton_bot {α : Type*} [LinearOrder α] :
    bwt ([(⊥ : WithBot α)]) = [⊥] := by
  simp [bwt, suffixArray_singleton_bot]

/-- Base case `BWT(T_{n-2}) = T_{n-2}` (`main.tex:287`). -/
theorem bwt_pair_bot {α : Type*} [LinearOrder α] (c : α) :
    bwt ([(c : WithBot α), ⊥]) = [(c : WithBot α), ⊥] := by
  simp [bwt, suffixArray_pair_bot]

/-- Base case `ISA(T_{n-1}) = [0]` (`main.tex:387`). -/
theorem inverseSuffixArray_singleton_bot {α : Type*} [LinearOrder α] :
    inverseSuffixArray ([(⊥ : WithBot α)]) = [0] := by
  simp [inverseSuffixArray, suffixArray_singleton_bot]

/-- Base case `ISA(T_{n-2}) = [1, 0]` (`main.tex:387`). -/
theorem inverseSuffixArray_pair_bot {α : Type*} [LinearOrder α] (c : α) :
    inverseSuffixArray ([(c : WithBot α), ⊥]) = [1, 0] := by
  simp [inverseSuffixArray, suffixArray_pair_bot, List.range_succ]

/-! ## Lyndon words, Lyndon array `LA`, and next-smaller-value `NSV` -/

/-- A *Lyndon word* (`main.tex:238`) is a nonempty string that is strictly smaller in lexicographic
order than all of its proper nonempty suffixes. -/
def IsLyndon {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  w ≠ [] ∧ ∀ k, 0 < k → k < w.length → w < w.drop k

theorem isLyndon_iff {α : Type*} [LinearOrder α] {w : List α} :
    IsLyndon w ↔ w ≠ [] ∧ ∀ k, 0 < k → k < w.length → w < w.drop k :=
  Iff.rfl

instance instDecidablePredIsLyndon {α : Type*} [LinearOrder α] :
    DecidablePred (IsLyndon (α := α)) := fun w ↦
  decidable_of_iff (w ≠ [] ∧ ∀ k ∈ List.range w.length, 0 < k → w < w.drop k) (by
    simp only [isLyndon_iff, List.mem_range]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun k hk hlt ↦ h k hlt hk⟩,
      fun ⟨hne, h⟩ ↦ ⟨hne, fun k hlt hk ↦ h k hk hlt⟩⟩)

theorem isLyndon_iff_append {α : Type*} [LinearOrder α] {w : List α} :
    IsLyndon w ↔ w ≠ [] ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → w = u ++ v → w < v := by
  rw [isLyndon_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u v hu hv heq ↦ ?_, fun h k hk hlt ↦ ?_⟩
  · have hku : 0 < u.length := List.length_pos_iff.mpr hu
    have hkv : 0 < v.length := List.length_pos_iff.mpr hv
    have hlen : w.length = u.length + v.length := by rw [heq, List.length_append]
    have hdrop : w.drop u.length = v := by rw [heq, List.drop_left]
    rw [← hdrop]
    exact h u.length hku (by omega)
  · exact h (w.take k) (w.drop k)
      (List.ne_nil_of_length_pos (by rw [List.length_take_of_le (le_of_lt hlt)]; omega))
      (List.ne_nil_of_length_pos (by simp only [List.length_drop]; omega))
      (List.take_append_drop k w).symm

theorem isLyndon_singleton {α : Type*} [LinearOrder α] (a : α) : IsLyndon [a] :=
  ⟨List.cons_ne_nil _ _, fun k hk hlt ↦ by simp at hlt; omega⟩

/-- The length of the longest Lyndon word starting at position `i` in `T` (`main.tex:242-243`),
returning `0` when `i ≥ T.length`. -/
@[expose] def lyndonLen {α : Type*} [LinearOrder α] (T : List α) (i : ℕ) : ℕ :=
  if hi : i < T.length then
    ((List.range' 1 (T.length - i)).filter fun ℓ ↦ decide (IsLyndon ((T.drop i).take ℓ))).getLast
      (List.ne_nil_of_mem (a := 1) (by
        rw [List.mem_filter]
        refine ⟨List.mem_range'.mpr ⟨0, by omega, rfl⟩, decide_eq_true ?_⟩
        rw [List.take_one_drop_eq_of_lt_length hi]
        exact isLyndon_singleton T[i]))
  else 0

private theorem mem_lyndonLens_iff {α : Type*} [LinearOrder α] (T : List α) {i ℓ : ℕ} :
    ℓ ∈ (List.range' 1 (T.length - i)).filter (fun ℓ ↦ decide (IsLyndon ((T.drop i).take ℓ))) ↔
      1 ≤ ℓ ∧ ℓ ≤ T.length - i ∧ IsLyndon ((T.drop i).take ℓ) := by
  rw [List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hlyn⟩
    exact ⟨by omega, by omega, hlyn⟩
  · rintro ⟨h1, hle, hlyn⟩
    exact ⟨⟨ℓ - 1, by omega, by omega⟩, hlyn⟩

theorem lyndonLen_pos {α : Type*} [LinearOrder α] (T : List α) {i : ℕ} (hi : i < T.length) :
    1 ≤ lyndonLen T i := by
  simp only [lyndonLen, hi, ↓reduceDIte]
  exact ((mem_lyndonLens_iff T).mp (List.getLast_mem _)).1

theorem lyndonLen_le {α : Type*} [LinearOrder α] (T : List α) {i : ℕ} (hi : i < T.length) :
    lyndonLen T i ≤ T.length - i := by
  simp only [lyndonLen, hi, ↓reduceDIte]
  exact ((mem_lyndonLens_iff T).mp (List.getLast_mem _)).2.1

theorem isLyndon_take_lyndonLen {α : Type*} [LinearOrder α] (T : List α) {i : ℕ}
    (hi : i < T.length) : IsLyndon ((T.drop i).take (lyndonLen T i)) := by
  simp only [lyndonLen, hi, ↓reduceDIte]
  exact ((mem_lyndonLens_iff T).mp (List.getLast_mem _)).2.2

theorem le_lyndonLen_of_isLyndon {α : Type*} [LinearOrder α] (T : List α) {i ℓ : ℕ}
    (hi : i < T.length) (h1 : 1 ≤ ℓ) (hle : ℓ ≤ T.length - i)
    (hlyn : IsLyndon ((T.drop i).take ℓ)) : ℓ ≤ lyndonLen T i := by
  simp only [lyndonLen, hi, ↓reduceDIte]
  set L := (List.range' 1 (T.length - i)).filter fun ℓ ↦ decide (IsLyndon ((T.drop i).take ℓ))
  have hmem : ℓ ∈ L := (mem_lyndonLens_iff T).mpr ⟨h1, hle, hlyn⟩
  have hpair : L.Pairwise (· < ·) :=
    (List.pairwise_lt_range' (s := 1) (n := T.length - i) (step := 1)).filter _
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
  rw [List.getLast_eq_getElem]
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | heq
  · exact le_of_lt (List.pairwise_iff_getElem.mp hpair k (L.length - 1) hk (by omega) hlt)
  · subst heq
    exact le_rfl

/-- `lyndonLen T i` is uniquely characterized as the maximum length of a Lyndon prefix of
`T.drop i`. -/
theorem lyndonLen_eq_iff {α : Type*} [LinearOrder α] (T : List α) {i ℓ : ℕ}
    (hi : i < T.length) :
    lyndonLen T i = ℓ ↔
      1 ≤ ℓ ∧ ℓ ≤ T.length - i ∧ IsLyndon ((T.drop i).take ℓ) ∧
        ∀ m, ℓ < m → m ≤ T.length - i → ¬ IsLyndon ((T.drop i).take m) := by
  constructor
  · rintro rfl
    refine ⟨lyndonLen_pos T hi, lyndonLen_le T hi, isLyndon_take_lyndonLen T hi,
      fun m hm hle hlyn ↦ ?_⟩
    have := le_lyndonLen_of_isLyndon T hi (by omega) hle hlyn
    omega
  · rintro ⟨h1, hle, hlyn, hmax⟩
    have hge : ℓ ≤ lyndonLen T i := le_lyndonLen_of_isLyndon T hi h1 hle hlyn
    by_contra hne
    exact hmax (lyndonLen T i) (by omega) (lyndonLen_le T hi) (isLyndon_take_lyndonLen T hi)

/-- The Lyndon array `LA` of `T` (`main.tex:242-243`): `LA[i]` is the length of the longest Lyndon
word starting at position `i`. -/
@[expose] def lyndonArray {α : Type*} [LinearOrder α] (T : List α) : List ℕ :=
  (List.range T.length).map (lyndonLen T)

@[simp] theorem length_lyndonArray {α : Type*} [LinearOrder α] (T : List α) :
    (lyndonArray T).length = T.length := by
  simp [lyndonArray]

theorem getElem_lyndonArray {α : Type*} [LinearOrder α] (T : List α) {i : ℕ}
    (hi : i < (lyndonArray T).length) :
    (lyndonArray T)[i] = lyndonLen T i := by
  simp [lyndonArray]

/-- Auxiliary linear scan finding the first index `j ≥ k` with `j < a.length` and `a[j] < v`,
returning `a.length` if no such `j` exists. -/
@[expose] def nsvScan (a : List ℕ) (v k : ℕ) : ℕ :=
  if hk : k < a.length then
    if a[k] < v then k else nsvScan a v (k + 1)
  else a.length
termination_by a.length - k

/-- The next-smaller-value function `NSV_a(i) = min { j > i | a[j] < a[i] }`, returning `a.length`
when no such `j` exists (`eq:NSVisa`, `main.tex:254-257`). -/
@[expose] def nsv (a : List ℕ) (i : ℕ) : ℕ :=
  if hi : i < a.length then nsvScan a a[i] (i + 1) else a.length

/-- `nsvScan` terminates at `a.length` once the scan cursor reaches or passes `a.length`. -/
theorem nsvScan_of_ge {a : List ℕ} {v k : ℕ} (hk : a.length ≤ k) :
    nsvScan a v k = a.length := by
  rw [nsvScan]
  simp [not_lt.mpr hk]

/-- `nsvScan` stops immediately at `k` when `a[k] < v`. -/
theorem nsvScan_of_lt_of_lt {a : List ℕ} {v k : ℕ} (hk : k < a.length) (hlt : a[k] < v) :
    nsvScan a v k = k := by
  rw [nsvScan]
  simp [hk, hlt]

/-- `nsvScan` advances from `k` to `k + 1` when `v ≤ a[k]`. -/
theorem nsvScan_of_lt_of_le {a : List ℕ} {v k : ℕ} (hk : k < a.length) (hle : v ≤ a[k]) :
    nsvScan a v k = nsvScan a v (k + 1) := by
  rw [nsvScan]
  simp [hk, not_lt.mpr hle]

/-- In-bounds evaluation of `nsv` in terms of `nsvScan`. -/
theorem nsv_eq_nsvScan {a : List ℕ} {i : ℕ} (hi : i < a.length) :
    nsv a i = nsvScan a a[i] (i + 1) := by
  simp [nsv, hi]

/-- Out-of-bounds evaluation of `nsv` returns `a.length`. -/
theorem nsv_of_ge {a : List ℕ} {i : ℕ} (hi : a.length ≤ i) :
    nsv a i = a.length := by
  simp [nsv, not_lt.mpr hi]

theorem nsvScan_le_length (a : List ℕ) (v k : ℕ) : nsvScan a v k ≤ a.length := by
  unfold nsvScan
  split_ifs with hk hlt
  · exact le_of_lt hk
  · exact nsvScan_le_length a v (k + 1)
  · exact le_rfl
termination_by a.length - k

theorem le_nsvScan (a : List ℕ) (v k : ℕ) (hk : k ≤ a.length) : k ≤ nsvScan a v k := by
  unfold nsvScan
  split_ifs with hlt hcmp
  · exact le_rfl
  · have := le_nsvScan a v (k + 1) (by omega)
    omega
  · omega
termination_by a.length - k

theorem nsvScan_lt_val (a : List ℕ) (v k : ℕ) (h : nsvScan a v k < a.length) :
    a[nsvScan a v k]'h < v := by
  by_cases hk : k < a.length
  · by_cases hcmp : a[k] < v
    · have hval : nsvScan a v k = k := by rw [nsvScan]; simp [hk, hcmp]
      simp only [hval]
      exact hcmp
    · have hval : nsvScan a v k = nsvScan a v (k + 1) := by rw [nsvScan]; simp [hk, hcmp]
      simp only [hval] at h ⊢
      exact nsvScan_lt_val a v (k + 1) h
  · have hval : nsvScan a v k = a.length := by rw [nsvScan]; simp [hk]
    omega
termination_by a.length - k

theorem nsvScan_minimal (a : List ℕ) (v k : ℕ) {j : ℕ} (hkj : k ≤ j)
    (hj : j < nsvScan a v k) : v ≤ a[j]'(lt_of_lt_of_le hj (nsvScan_le_length a v k)) := by
  by_cases hk : k < a.length
  · by_cases hcmp : a[k] < v
    · have hval : nsvScan a v k = k := by rw [nsvScan]; simp [hk, hcmp]
      omega
    · have hval : nsvScan a v k = nsvScan a v (k + 1) := by rw [nsvScan]; simp [hk, hcmp]
      rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
      · exact not_lt.mp hcmp
      · exact nsvScan_minimal a v (k + 1) (by omega) (hval ▸ hj)
  · have hval : nsvScan a v k = a.length := by rw [nsvScan]; simp [hk]
    omega
termination_by a.length - k

theorem nsv_le_length (a : List ℕ) (i : ℕ) : nsv a i ≤ a.length := by
  unfold nsv
  split_ifs
  · exact nsvScan_le_length _ _ _
  · exact le_rfl

theorem lt_nsv (a : List ℕ) {i : ℕ} (hi : i < a.length) : i < nsv a i := by
  unfold nsv
  simp only [hi, ↓reduceDIte]
  have := le_nsvScan a a[i] (i + 1) (by omega)
  omega

theorem getElem_nsv_lt (a : List ℕ) {i : ℕ} (hi : i < a.length) (h : nsv a i < a.length) :
    a[nsv a i]'h < a[i] := by
  unfold nsv at h ⊢
  simp only [hi, ↓reduceDIte] at h ⊢
  exact nsvScan_lt_val a a[i] (i + 1) h

theorem le_getElem_of_lt_nsv (a : List ℕ) {i j : ℕ} (hi : i < a.length) (hij : i < j)
    (hj : j < nsv a i) : a[i] ≤ a[j]'(lt_of_lt_of_le hj (nsv_le_length a i)) := by
  unfold nsv at hj
  simp only [hi, ↓reduceDIte] at hj
  exact nsvScan_minimal a a[i] (i + 1) (by omega) hj

theorem nsv_eq_iff (a : List ℕ) {i j : ℕ} (hi : i < a.length) :
    nsv a i = j ↔
      i < j ∧ j ≤ a.length ∧
        (∀ m (hm : m < a.length), i < m → m < j → a[i] ≤ a[m]) ∧
        (∀ hj : j < a.length, a[j] < a[i]) := by
  constructor
  · rintro rfl
    exact ⟨lt_nsv a hi, nsv_le_length a i, fun m _ him hmj ↦ le_getElem_of_lt_nsv a hi him hmj,
      fun hlt ↦ getElem_nsv_lt a hi hlt⟩
  · rintro ⟨hij, hjle, hmin, hlt⟩
    rcases lt_trichotomy (nsv a i) j with h1 | h2 | h3
    · exfalso
      have h1len : nsv a i < a.length := lt_of_lt_of_le h1 hjle
      have hsmall := getElem_nsv_lt a hi h1len
      have hbig := hmin (nsv a i) h1len (lt_nsv a hi) h1
      omega
    · exact h2
    · exfalso
      have hjlen : j < a.length := lt_of_lt_of_le h3 (nsv_le_length a i)
      have hbig := le_getElem_of_lt_nsv a hi hij h3
      have hsmall := hlt hjlen
      omega

/-- The array `LA[i] = NSV_ISA(i) - i` computed from an inverse suffix array
(`main.tex:251-257`). -/
@[expose] def laFromIsa (isa : List ℕ) : List ℕ :=
  (List.range isa.length).map fun i ↦ nsv isa i - i

@[simp] theorem length_laFromIsa (isa : List ℕ) : (laFromIsa isa).length = isa.length := by
  simp [laFromIsa]

theorem getElem_laFromIsa (isa : List ℕ) {i : ℕ} (hi : i < (laFromIsa isa).length) :
    (laFromIsa isa)[i] = nsv isa i - i := by
  simp [laFromIsa]

end Papers.arxiv_2512_20869
