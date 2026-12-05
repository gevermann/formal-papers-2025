module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Ferreri, Pamela E. Harris, Lucy
   Martinez, Eric Swartz, "Enumerating Vector Parking Functions and their Outcomes Based on
   Specified Lucky Cars", arXiv:2508.13917, https://arxiv.org/abs/2508.13917. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13917.VectorOutcomeCharacterization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Enumerating Vector Parking Functions with a Fixed Lucky Set

This module formalizes Section 5.1 of Ferreri–Harris–Martinez–Swartz (`arXiv:2508.13917`),
enumerating generalized `u`-parking functions having a fixed set `I` of lucky cars.

## Main declarations

* `Papers.arxiv_2508_13917.blockMax?`, `Papers.arxiv_2508_13917.blockMax?_def`,
  `Papers.arxiv_2508_13917.leftStreak`, `Papers.arxiv_2508_13917.spotOf`:
  block maxima in `WithBot (Fin n)`, the left-streak count `s_B(b)` (Definition 5.1), and
  assigned block indices.
* `Papers.arxiv_2508_13917.uLuckyPFWithOutcome`, `Papers.arxiv_2508_13917.luckyPrefSet`:
  `u`-parking functions with fixed lucky set `I` and outcome `B`, and the preference set
  `Pref_I(b, u)` (Definition 5.3).
* `Papers.arxiv_2508_13917.card_luckyPrefSet`,
  `Papers.arxiv_2508_13917.card_uLuckyPFWithOutcome`:
  characterization and cardinality of `Pref_I(b, u)` and fiber counts (Lemma 5.5).
* `Papers.arxiv_2508_13917.card_uLuckyPF_eq_sum_prod_leftStreak`:
  enumeration formula for `|LPF_u(I)|` (Theorem 5.7).
* `Papers.arxiv_2508_13917.example_5_2`, `Papers.arxiv_2508_13917.example_5_4`,
  `Papers.arxiv_2508_13917.example_5_6`:
  verified worked examples (Examples 5.2, 5.4, and 5.6) for `u = (1, 1, 3, 3, 3)` and
  `B = {2, 3} X {1, 4, 5}`.

## Source correspondence

* `Article.tex` (`arXiv:2508.13917`, Section 5.1, `L1024–1116`).
-/

public section

namespace Papers.arxiv_2508_13917

open Combinatorics

/-! ### Block maxima, left streaks, and block lookup -/

section LeftStreak

/-- Block maximum `b_i = max(B_i)` in `WithBot (Fin n)`, returning `⊥` for empty/unavailable
blocks (`X < b` for every `b : Fin n`). -/
def blockMax? {n : ℕ} (S : Finset (Fin n)) : WithBot (Fin n) :=
  if h : S.Nonempty then ↑(S.max' h) else ⊥

/-- Definitional unfolding of `blockMax?`. -/
theorem blockMax?_def {n : ℕ} (S : Finset (Fin n)) :
    blockMax? S = if h : S.Nonempty then ↑(S.max' h) else ⊥ := by
  rfl

/-- `blockMax? ∅ = ⊥`. -/
@[simp, grind =]
theorem blockMax?_empty {n : ℕ} :
    blockMax? (∅ : Finset (Fin n)) = ⊥ := by
  simp [blockMax?_def]

/-- For nonempty `S : Finset (Fin n)`, `blockMax? S = ↑(S.max' hS)`. -/
theorem blockMax?_eq_coe_max' {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    blockMax? S = ↑(S.max' hS) := by
  rw [blockMax?_def]
  split_ifs
  rfl

/-- `blockMax? S < (b : WithBot (Fin n))` if and only if every element of `S` is `< b`. -/
@[simp, grind =]
theorem blockMax?_lt_coe_iff {n : ℕ} (S : Finset (Fin n)) (b : Fin n) :
    blockMax? S < (b : WithBot (Fin n)) ↔ ∀ c ∈ S, c < b := by
  rw [blockMax?_def]
  split_ifs with hS
  · rw [WithBot.coe_lt_coe, Finset.max'_lt_iff]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- `(b : WithBot (Fin n)) ≤ blockMax? S` if and only if some element of `S` is `≥ b`. -/
theorem coe_le_blockMax?_iff {n : ℕ} (S : Finset (Fin n)) (b : Fin n) :
    (b : WithBot (Fin n)) ≤ blockMax? S ↔ ∃ c ∈ S, b ≤ c := by
  rw [← not_lt, blockMax?_lt_coe_iff]
  push Not
  rfl

/-- Recursive left-streak helper counting consecutive positions `< i` whose block maximum is
strictly below `b`. -/
def leftStreakAt {M n : ℕ} (B : Fin M → Finset (Fin n)) (b : Fin n) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    if h : i < M then
      if blockMax? (B ⟨i, h⟩) < (b : WithBot (Fin n)) then leftStreakAt B b i + 1 else 0
    else 0

/-- Definitional unfolding of `leftStreakAt` at `0`. -/
@[simp, grind =]
theorem leftStreakAt_zero {M n : ℕ} (B : Fin M → Finset (Fin n)) (b : Fin n) :
    leftStreakAt B b 0 = 0 := by
  rfl

/-- Definitional unfolding of `leftStreakAt` at `i + 1`. -/
theorem leftStreakAt_succ {M n : ℕ} (B : Fin M → Finset (Fin n)) (b : Fin n) (i : ℕ) :
    leftStreakAt B b (i + 1) =
      if h : i < M then
        if blockMax? (B ⟨i, h⟩) < (b : WithBot (Fin n)) then leftStreakAt B b i + 1 else 0
      else 0 := by
  rfl

/-- For `B : Fin M → Finset (Fin n)` and spot `s : Fin M`, `leftStreak B s b` (`s_B(b)`) is the
length of the longest contiguous subsequence `b_j … b_{s - 1}` of block maxima immediately to the
left of `s` satisfying `b_t < b` for all `j ≤ t < s`. -/
def leftStreak {M n : ℕ} (B : Fin M → Finset (Fin n)) (s : Fin M) (b : Fin n) : ℕ :=
  leftStreakAt B b s.1

/-- Definitional unfolding of `leftStreak`. -/
theorem leftStreak_def {M n : ℕ} (B : Fin M → Finset (Fin n)) (s : Fin M) (b : Fin n) :
    leftStreak B s b = leftStreakAt B b s.1 := by
  rfl

/-- `leftStreakAt B b i` is at most `i`. -/
theorem leftStreakAt_le {M n : ℕ} (B : Fin M → Finset (Fin n)) (b : Fin n) (i : ℕ) :
    leftStreakAt B b i ≤ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [leftStreakAt_succ]
    split_ifs <;> omega

/-- `leftStreak B s b ≤ s.1`. -/
theorem leftStreak_le {M n : ℕ} (B : Fin M → Finset (Fin n)) (s : Fin M) (b : Fin n) :
    leftStreak B s b ≤ s.1 :=
  leftStreakAt_le B b s.1

/-- At spot `0`, `leftStreak` vanishes. -/
@[simp, grind =]
theorem leftStreak_zero {M n : ℕ} (B : Fin M → Finset (Fin n)) (hM : 0 < M) (b : Fin n) :
    leftStreak B ⟨0, hM⟩ b = 0 := by
  rfl

/-- Step recurrence for `leftStreak` at `⟨i + 1, hi⟩`. -/
theorem leftStreak_succ {M n : ℕ} (B : Fin M → Finset (Fin n)) {i : ℕ} (hi : i + 1 < M)
    (b : Fin n) :
    leftStreak B ⟨i + 1, hi⟩ b =
      if blockMax? (B ⟨i, Nat.lt_of_succ_lt hi⟩) < (b : WithBot (Fin n)) then
        leftStreak B ⟨i, Nat.lt_of_succ_lt hi⟩ b + 1
      else 0 := by
  rw [leftStreak_def, leftStreak_def, leftStreakAt_succ]
  split_ifs with h <;> first | rfl | exact absurd (Nat.lt_of_succ_lt hi) h

private theorem le_leftStreakAt_iff {M n : ℕ} (B : Fin M → Finset (Fin n)) (b : Fin n)
    {i : ℕ} (hi : i ≤ M) {d : ℕ} (hd : d ≤ i) :
    d ≤ leftStreakAt B b i ↔
      ∀ (t : ℕ) (ht : i - d ≤ t ∧ t < i),
        blockMax? (B ⟨t, lt_of_lt_of_le ht.2 hi⟩) < (b : WithBot (Fin n)) := by
  induction i generalizing d with
  | zero =>
    obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hd
    simp only [leftStreakAt_zero, le_refl, tsub_zero, true_iff]
    intro _ ht
    omega
  | succ i ih =>
    have hi' : i < M := hi
    rw [leftStreakAt_succ]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp only [zero_le, tsub_zero, true_iff]
      intro _ ht
      omega
    · by_cases hlim : i < M
      · simp only [hlim, ↓reduceDIte]
        by_cases hmax : blockMax? (B ⟨i, hlim⟩) < (b : WithBot (Fin n))
        · simp only [hmax, ↓reduceIte]
          constructor
          · intro hle t ht
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht.2 with hlt | rfl
            · exact (ih hi'.le (d := d - 1) (by omega)).mp (by omega) t ⟨by omega, hlt⟩
            · exact hmax
          · intro hall
            have hsub : d - 1 ≤ leftStreakAt B b i :=
              (ih hi'.le (d := d - 1) (by omega)).mpr fun t ht ↦ hall t ⟨by omega, by omega⟩
            omega
        · simp only [hmax, ↓reduceIte]
          constructor
          · intro hle
            omega
          · intro hall
            exfalso
            exact hmax (hall i ⟨by omega, Nat.lt_succ_self i⟩)
      · exact absurd hi' hlim

/-- For `d ≤ s.1`, `d ≤ leftStreak B s b` if and only if every spot `t` with `s.1 - d ≤ t < s.1`
has `blockMax? (B ⟨t, _⟩) < ↑b`. -/
theorem le_leftStreak_iff {M n : ℕ} (B : Fin M → Finset (Fin n)) (s : Fin M) (b : Fin n)
    {d : ℕ} (hd : d ≤ s.1) :
    d ≤ leftStreak B s b ↔
      ∀ (t : ℕ) (ht : s.1 - d ≤ t ∧ t < s.1),
        blockMax? (B ⟨t, lt_trans ht.2 s.2⟩) < (b : WithBot (Fin n)) :=
  le_leftStreakAt_iff B b s.2.le hd

/-- Every spot `t` in `[s.1 - leftStreak B s b, s.1)` has `blockMax? (B ⟨t, _⟩) < ↑b`. -/
theorem blockMax?_lt_of_leftStreak {M n : ℕ} (B : Fin M → Finset (Fin n)) (s : Fin M)
    (b : Fin n) {t : ℕ} (ht1 : s.1 - leftStreak B s b ≤ t) (ht2 : t < s.1) :
    blockMax? (B ⟨t, lt_trans ht2 s.2⟩) < (b : WithBot (Fin n)) :=
  (le_leftStreak_iff B s b (leftStreak_le B s b)).mp le_rfl t ⟨ht1, ht2⟩

/-- When `leftStreak B s b < s.1`, the spot immediately before the streak fails
`blockMax? < ↑b`. -/
theorem not_blockMax?_lt_of_leftStreak_lt {M n : ℕ} (B : Fin M → Finset (Fin n)) (s : Fin M)
    (b : Fin n) (hlt : leftStreak B s b < s.1) :
    ¬ blockMax? (B ⟨s.1 - leftStreak B s b - 1, by omega⟩) < (b : WithBot (Fin n)) := by
  intro hlt_prev
  have hd : leftStreak B s b + 1 ≤ s.1 := hlt
  have hle : leftStreak B s b + 1 ≤ leftStreak B s b := by
    rw [le_leftStreak_iff B s b hd]
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · convert hlt_prev using 3
    · exact blockMax?_lt_of_leftStreak B s b (by omega) ht.2
  omega

/-- `leftStreak B s b` equals the maximum `d ≤ s.1` whose preceding `d` block maxima are `< ↑b`. -/
theorem leftStreak_eq_max_streak {M n : ℕ} (B : Fin M → Finset (Fin n)) (s : Fin M)
    (b : Fin n) :
    leftStreak B s b =
      ((Finset.range (s.1 + 1)).filter fun d ↦
        ∀ t : Fin s.1, s.1 - d ≤ t.1 →
          blockMax? (B ⟨t.1, lt_trans t.2 s.2⟩) < (b : WithBot (Fin n))).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ s.1),
          fun t ht ↦ absurd t.2 (by omega)⟩⟩ := by
  let S := (Finset.range (s.1 + 1)).filter fun d ↦
    ∀ t : Fin s.1, s.1 - d ≤ t.1 →
      blockMax? (B ⟨t.1, lt_trans t.2 s.2⟩) < (b : WithBot (Fin n))
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
    fun t ht ↦ absurd t.2 (by omega)⟩⟩
  refine le_antisymm ?_ ?_
  · refine Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun t ht ↦ ?_⟩)
    · exact Nat.lt_succ_of_le (leftStreak_le B s b)
    · exact blockMax?_lt_of_leftStreak B s b ht t.2
  · refine Finset.max'_le S hS_ne _ fun d hd ↦ ?_
    obtain ⟨hdr, hfor⟩ := Finset.mem_filter.mp hd
    rw [le_leftStreak_iff B s b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hdr))]
    intro t ht
    exact hfor ⟨t, ht.2⟩ ht.1

/-- `0 < leftStreak B s b` iff `0 < s.1` and `blockMax? (B ⟨s.1 - 1, _⟩) < ↑b`. -/
theorem leftStreak_pos_iff {M n : ℕ} (B : Fin M → Finset (Fin n)) (s : Fin M) (b : Fin n) :
    0 < leftStreak B s b ↔
      ∃ hs : 0 < s.1,
        blockMax? (B ⟨s.1 - 1, lt_trans (Nat.sub_lt hs Nat.one_pos) s.2⟩) <
          (b : WithBot (Fin n)) := by
  constructor
  · intro hpos
    have hs : 0 < s.1 := lt_of_lt_of_le hpos (leftStreak_le B s b)
    exact ⟨hs, blockMax?_lt_of_leftStreak B s b (by omega) (Nat.sub_lt hs Nat.one_pos)⟩
  · rintro ⟨hs, hlt⟩
    rw [← Nat.succ_le_iff]
    exact (le_leftStreak_iff B s b hs).mpr fun t ht ↦ by
      have hteq : t = s.1 - 1 := by omega
      subst hteq
      exact hlt

/-- The smallest block index `s : Fin M` containing `b : Fin n`, defaulting to `0` if none. -/
def spotOf {M n : ℕ} (hM : 0 < M) (B : Fin M → Finset (Fin n)) (b : Fin n) : Fin M :=
  if h : (Finset.univ.filter fun s : Fin M ↦ b ∈ B s).Nonempty then
    (Finset.univ.filter fun s : Fin M ↦ b ∈ B s).min' h
  else ⟨0, hM⟩

/-- Definitional unfolding of `spotOf`. -/
theorem spotOf_def {M n : ℕ} (hM : 0 < M) (B : Fin M → Finset (Fin n)) (b : Fin n) :
    spotOf hM B b =
      if h : (Finset.univ.filter fun s : Fin M ↦ b ∈ B s).Nonempty then
        (Finset.univ.filter fun s : Fin M ↦ b ∈ B s).min' h
      else ⟨0, hM⟩ := by
  rfl

/-- If `b` appears in some block of `B`, then `b ∈ B (spotOf hM B b)`. -/
theorem mem_B_spotOf {M n : ℕ} (hM : 0 < M) (B : Fin M → Finset (Fin n)) {b : Fin n}
    (hb : ∃ s : Fin M, b ∈ B s) :
    b ∈ B (spotOf hM B b) := by
  rw [spotOf_def]
  have hne : (Finset.univ.filter fun s : Fin M ↦ b ∈ B s).Nonempty := by
    obtain ⟨s, hs⟩ := hb
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- If every car belongs to a unique block of `B`, then `b ∈ B s ↔ spotOf hM B b = s`. -/
theorem mem_iff_spotOf_eq {M n : ℕ} (hM : 0 < M) {B : Fin M → Finset (Fin n)}
    (huniq : ∀ c : Fin n, ∃! s : Fin M, c ∈ B s) (s : Fin M) (b : Fin n) :
    b ∈ B s ↔ spotOf hM B b = s := by
  constructor
  · intro hbs
    have hm := mem_B_spotOf hM B ⟨s, hbs⟩
    exact (huniq b).unique hm hbs
  · rintro rfl
    exact mem_B_spotOf hM B (huniq b).exists

/-- For any `u`-parking function `a`, `spotOf` on `uOutcome hu_pos hu_mono ha` gives
`uParkSpotOf hu_pos hu_mono ha b - 1`. -/
theorem spotOf_uOutcome_val_add_one {n : ℕ} (hn : 0 < n) {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) (b : Fin n) :
    (spotOf (one_le_maxSpot hn hu_pos) (uOutcome hu_pos hu_mono ha) b).1 + 1 =
      uParkSpotOf hu_pos hu_mono ha b := by
  have hm := mem_B_spotOf (one_le_maxSpot hn hu_pos) (uOutcome hu_pos hu_mono ha)
    (existsUnique_mem_uOutcome hu_pos hu_mono ha b).exists
  exact ((mem_uOutcome hu_pos hu_mono ha _ b).mp hm).symm

/-- For `B = ![{1, 2}, ∅, {0, 3, 4}]`, the left streaks are `s_B(0) = 1`, `s_B(1) = 0`,
`s_B(2) = 0`, `s_B(3) = 2`, and `s_B(4) = 2`. -/
theorem example_5_2 :
    let B : Fin 3 → Finset (Fin 5) := ![{1, 2}, ∅, {0, 3, 4}]
    leftStreak B 2 0 = 1 ∧ leftStreak B 0 1 = 0 ∧ leftStreak B 0 2 = 0 ∧
      leftStreak B 2 3 = 2 ∧ leftStreak B 2 4 = 2 := by
  decide

end LeftStreak

/-! ### Fixed-lucky-set enumeration (Lemma 5.5 and Theorem 5.7) -/

section FixedLucky

/-- The finset of `u`-parking functions having lucky car set `I` and outcome `B`. -/
def uLuckyPFWithOutcome {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n))
    (B : Fin (maxSpot u) → Finset (Fin n)) : Finset (Fin n → ℕ) :=
  (uLuckyPF u hu_pos hu_mono I).filter fun a ↦
    if ha : IsUParkingFunction u a then uOutcome hu_pos hu_mono ha = B else False

/-- Definitional unfolding of `uLuckyPFWithOutcome`. -/
theorem uLuckyPFWithOutcome_def {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n))
    (B : Fin (maxSpot u) → Finset (Fin n)) :
    uLuckyPFWithOutcome u hu_pos hu_mono I B =
      (uLuckyPF u hu_pos hu_mono I).filter fun a ↦
        if ha : IsUParkingFunction u a then uOutcome hu_pos hu_mono ha = B else False := by
  rfl

/-- Membership characterization for `uLuckyPFWithOutcome`. -/
@[simp, grind =]
theorem mem_uLuckyPFWithOutcome {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n))
    (B : Fin (maxSpot u) → Finset (Fin n)) (a : Fin n → ℕ) :
    a ∈ uLuckyPFWithOutcome u hu_pos hu_mono I B ↔
      ∃ ha : IsUParkingFunction u a,
        uLuckySet hu_pos hu_mono ha = I ∧ uOutcome hu_pos hu_mono ha = B := by
  rw [uLuckyPFWithOutcome_def, Finset.mem_filter, mem_uLuckyPF]
  constructor
  · rintro ⟨⟨ha, hI⟩, hcond⟩
    simp only [ha, ↓reduceDIte] at hcond
    exact ⟨ha, hI, hcond⟩
  · rintro ⟨ha, hI, hB⟩
    exact ⟨⟨ha, hI⟩, by simp [ha, hB]⟩

/-- The finset `Pref_I(b, u)` of preferences `a b` taken by car `b` over all `u`-parking
functions `a` with lucky car set `I` and outcome `B`. -/
def luckyPrefSet {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n))
    (B : Fin (maxSpot u) → Finset (Fin n)) (b : Fin n) : Finset ℕ :=
  (uLuckyPFWithOutcome u hu_pos hu_mono I B).image fun a ↦ a b

/-- Definitional unfolding of `luckyPrefSet`. -/
theorem luckyPrefSet_def {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n))
    (B : Fin (maxSpot u) → Finset (Fin n)) (b : Fin n) :
    luckyPrefSet u hu_pos hu_mono I B b =
      (uLuckyPFWithOutcome u hu_pos hu_mono I B).image fun a ↦ a b := by
  rfl

/-- Membership characterization for `luckyPrefSet`. -/
@[simp, grind =]
theorem mem_luckyPrefSet {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n))
    (B : Fin (maxSpot u) → Finset (Fin n)) (b : Fin n) (p : ℕ) :
    p ∈ luckyPrefSet u hu_pos hu_mono I B b ↔
      ∃ (a : Fin n → ℕ) (ha : IsUParkingFunction u a),
        uLuckySet hu_pos hu_mono ha = I ∧ uOutcome hu_pos hu_mono ha = B ∧ a b = p := by
  rw [luckyPrefSet_def, Finset.mem_image]
  constructor
  · rintro ⟨a, ha_mem, rfl⟩
    obtain ⟨ha, hI, hB⟩ := (mem_uLuckyPFWithOutcome u hu_pos hu_mono I B a).mp ha_mem
    exact ⟨a, ha, hI, hB, rfl⟩
  · rintro ⟨a, ha, hI, hB, rfl⟩
    exact ⟨a, (mem_uLuckyPFWithOutcome u hu_pos hu_mono I B a).mpr ⟨ha, hI, hB⟩, rfl⟩

/-- Allowed preferences for car `b` in outcome `B` with lucky set `I`. -/
private def allowedPrefBox {n : ℕ} (hM : 0 < n) {u : Fin n → ℕ} (hu_pos : ∀ i, 1 ≤ u i)
    (I : Finset (Fin n)) (B : Fin (maxSpot u) → Finset (Fin n)) (b : Fin n) : Finset ℕ :=
  let s := spotOf (one_le_maxSpot hM hu_pos) B b
  if b ∈ I then {s.1 + 1} else Finset.Icc (s.1 - leftStreak B s b + 1) s.1

private theorem leftStreak_pos_of_mem_uOutcomeSet {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {I : Finset (Fin n)}
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSet u hu_pos hu_mono I)
    {b : Fin n} (hbI : b ∉ I) :
    0 < leftStreak B (spotOf (one_le_maxSpot hn hu_pos) B b) b := by
  obtain ⟨hBsp, h1, h2⟩ := (mem_uOutcomeSet_iff hn hu_pos hu_mono I B).mp hB
  obtain ⟨_, hBuniq⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hBsp
  let s := spotOf (one_le_maxSpot hn hu_pos) B b
  have hs_lt := s.isLt
  have hbs : b ∈ B s := (mem_iff_spotOf_eq (one_le_maxSpot hn hu_pos) hBuniq s b).mpr rfl
  have hs0 : 0 < s.1 := by
    by_contra h0
    have hs_eq : s = ⟨0, one_le_maxSpot hn hu_pos⟩ := Fin.ext (by dsimp only; omega)
    exact hbI (h1 b (hs_eq ▸ hbs))
  rw [leftStreak_pos_iff]
  refine ⟨hs0, (blockMax?_lt_coe_iff _ b).mpr fun c hc ↦ ?_⟩
  have hne : c ≠ b := by
    rintro rfl
    have heq := (hBuniq c).unique hc hbs
    have : s.1 - 1 = s.1 := congrArg Fin.val heq
    omega
  by_contra hle
  push Not at hle
  have hlt : b < c := lt_of_le_of_ne hle hne.symm
  have hs_eq : s = ⟨s.1 - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  exact hbI (h2 (s.1 - 1) (by omega) c hc b (hs_eq ▸ hbs) hlt)

private theorem uLuckyPFWithOutcome_eq_piFinset {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {I : Finset (Fin n)}
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSet u hu_pos hu_mono I) :
    uLuckyPFWithOutcome u hu_pos hu_mono I B =
      Fintype.piFinset (allowedPrefBox hn hu_pos I B) := by
  have hM := one_le_maxSpot hn hu_pos
  obtain ⟨hBsp, _, _⟩ := (mem_uOutcomeSet_iff hn hu_pos hu_mono I B).mp hB
  obtain ⟨hBcap, hBuniq⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hBsp
  ext a
  rw [mem_uLuckyPFWithOutcome, Fintype.mem_piFinset]
  constructor
  · rintro ⟨ha, hI, rfl⟩ b
    have hspot_eq : (spotOf hM (uOutcome hu_pos hu_mono ha) b).1 + 1 =
        uParkSpotOf hu_pos hu_mono ha b := spotOf_uOutcome_val_add_one hn hu_pos hu_mono ha b
    dsimp only [allowedPrefBox]
    split_ifs with hbI
    · rw [Finset.mem_singleton, hspot_eq]
      have hb_l : b ∈ uLuckySet hu_pos hu_mono ha := hI ▸ hbI
      exact ((mem_uLuckySet hu_pos hu_mono ha b).mp hb_l).symm
    · rw [Finset.mem_Icc]
      have hb_nl : b ∉ uLuckySet hu_pos hu_mono ha := fun h ↦ hbI (hI ▸ h)
      have ha_lt : a b < (spotOf hM (uOutcome hu_pos hu_mono ha) b).1 + 1 := by
        rw [hspot_eq]
        exact lt_of_le_of_ne (le_uParkSpotOf hu_pos hu_mono ha b)
          fun h ↦ hb_nl ((mem_uLuckySet hu_pos hu_mono ha b).mpr h.symm)
      refine ⟨?_, Nat.lt_succ_iff.mp ha_lt⟩
      let sb := spotOf hM (uOutcome hu_pos hu_mono ha) b
      let d := leftStreak (uOutcome hu_pos hu_mono ha) sb b
      have hsb_lt := sb.isLt
      by_cases hd : d < sb.1
      · let t₀ := sb.1 - d - 1
        have ht₀_lt_M : t₀ < maxSpot u := by omega
        have hnot := not_blockMax?_lt_of_leftStreak_lt (uOutcome hu_pos hu_mono ha) sb b hd
        rw [blockMax?_lt_coe_iff] at hnot
        push Not at hnot
        obtain ⟨c, hc_mem, hbc⟩ := hnot
        have hc_mem' : c ∈ uOutcome hu_pos hu_mono ha ⟨t₀, ht₀_lt_M⟩ := hc_mem
        have hlt_c : b < c := by
          refine lt_of_le_of_ne hbc ?_
          intro hcb
          rw [← hcb] at hc_mem'
          have heq := (existsUnique_mem_uOutcome hu_pos hu_mono ha b).unique hc_mem'
            (mem_B_spotOf hM (uOutcome hu_pos hu_mono ha)
              (existsUnique_mem_uOutcome hu_pos hu_mono ha b).exists)
          have hval : t₀ = sb.1 := congrArg Fin.val heq
          omega
        have hc_spot : uParkSpotOf hu_pos hu_mono ha c = t₀ + 1 :=
          (mem_uOutcome hu_pos hu_mono ha _ c).mp hc_mem'
        by_contra hlt_a
        push Not at hlt_a
        change a b < sb.1 - d + 1 at hlt_a
        have hat : a b ≤ t₀ + 1 := by omega
        have htp : t₀ + 1 < uParkSpotOf hu_pos hu_mono ha b := by
          rw [← hspot_eq]; change t₀ + 1 < sb.1 + 1; omega
        have hfull := card_filter_lt_uParkSpotOf_eq hu_pos hu_mono ha hat htp
        have hsub :
            insert c (Finset.univ.filter fun j : Fin n ↦
                j < b ∧ uParkSpotOf hu_pos hu_mono ha j = t₀ + 1) ⊆
              Finset.univ.filter fun j : Fin n ↦ uParkSpotOf hu_pos hu_mono ha j = t₀ + 1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_spot⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2.2⟩
        have hnot_c : c ∉ Finset.univ.filter fun j : Fin n ↦
            j < b ∧ uParkSpotOf hu_pos hu_mono ha j = t₀ + 1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro hcb _; exact not_lt_of_gt hlt_c hcb
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot_c, hfull,
          card_filter_uParkSpotOf_eq hu_pos hu_mono ha (t₀ + 1)] at hcard
        omega
      · have hd_eq : d = sb.1 := le_antisymm (leftStreak_le _ _ _) (not_lt.mp hd)
        have hpos : 1 ≤ a b := (isUParkingFunction_iff.mp ha).1 b
        change sb.1 - d + 1 ≤ a b
        rw [hd_eq, Nat.sub_self, zero_add]
        exact hpos
  · intro ha_box
    let p : Fin n → ℕ := fun b ↦ (spotOf hM B b).1 + 1
    have hp_pos : ∀ b : Fin n, 1 ≤ p b := fun _ ↦ Nat.le_add_left 1 _
    have hp_mem : ∀ b s, b ∈ B s ↔ p b = s.1 + 1 := fun b s ↦ by
      rw [mem_iff_spotOf_eq hM hBuniq s b, Fin.ext_iff]
      exact ⟨fun h ↦ congrArg (· + 1) h, fun h ↦ Nat.succ.inj h⟩
    have hp_cap : ∀ s : ℕ, (Finset.univ.filter fun b : Fin n ↦ p b = s).card =
        spotCapacity u s := fun s ↦ by
      by_cases hs1 : 1 ≤ s
      · by_cases hsM : s ≤ maxSpot u
        · let sf : Fin (maxSpot u) := ⟨s - 1, by omega⟩
          have hflt : (Finset.univ.filter fun b : Fin n ↦ p b = s) = B sf := by
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp_mem b sf, sf]
            omega
          rw [hflt, hBcap sf]; congr 1; dsimp only [sf]; omega
        · rw [spotCapacity_eq_zero_of_gt (not_le.mp hsM), Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro b _; have := (spotOf hM B b).2; dsimp only [p]; omega
      · have hs0 : s = 0 := by omega
        subst hs0; rw [spotCapacity_zero hu_pos, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b _; have := hp_pos b; omega
    have ha_pos : ∀ b : Fin n, 1 ≤ a b := fun b ↦ by
      have hb := ha_box b
      dsimp only [allowedPrefBox] at hb
      split_ifs at hb with hbI
      · rw [Finset.mem_singleton] at hb; omega
      · rw [Finset.mem_Icc] at hb; omega
    have ha_le : ∀ b : Fin n, a b ≤ p b := fun b ↦ by
      have hb := ha_box b
      dsimp only [allowedPrefBox] at hb
      split_ifs at hb with hbI
      · rw [Finset.mem_singleton] at hb; dsimp only [p]; omega
      · rw [Finset.mem_Icc] at hb; dsimp only [p]; omega
    have hp_upf : IsUParkingFunction u p :=
      isUParkingFunction_of_card_filter_eq hp_pos hu_mono hp_cap
    have ha_upf : IsUParkingFunction u a :=
      isUParkingFunction_of_le hp_upf ha_pos ha_le (fun _ ↦ le_rfl)
    have hspot_eq : uParkSpotOf hu_pos hu_mono ha_upf = p := by
      rw [uParkSpotOf_eq_iff hu_pos hu_mono ha_upf p]
      refine ⟨fun b ↦ ⟨ha_le b, (spotOf hM B b).2⟩, hp_cap, fun b t hat htp ↦ ?_⟩
      have hb := ha_box b
      dsimp only [allowedPrefBox] at hb
      split_ifs at hb with hbI
      · rw [Finset.mem_singleton] at hb; dsimp only [p] at htp; omega
      · rw [Finset.mem_Icc] at hb
        let sb := spotOf hM B b
        change sb.1 - leftStreak B sb b + 1 ≤ a b ∧ a b ≤ sb.1 at hb
        have ht1 : 1 ≤ t := by omega
        have ht_lt : t - 1 < sb.1 := by dsimp only [p, sb] at htp; omega
        have ht_ge : sb.1 - leftStreak B sb b ≤ t - 1 := by omega
        have hlt_max := blockMax?_lt_of_leftStreak B sb b ht_ge ht_lt
        rw [blockMax?_lt_coe_iff] at hlt_max
        let tf : Fin (maxSpot u) := ⟨t - 1, lt_trans ht_lt sb.2⟩
        have hflt : (Finset.univ.filter fun j : Fin n ↦ j < b ∧ p j = t) =
            Finset.univ.filter fun j : Fin n ↦ p j = t := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hjt
          have hjmem : j ∈ B tf := (hp_mem j tf).mpr (by dsimp only [tf]; omega)
          exact hlt_max j hjmem
        rw [hflt, hp_cap t]
    refine ⟨ha_upf, ?_, ?_⟩
    · ext b
      rw [mem_uLuckySet, hspot_eq]
      have hb := ha_box b
      dsimp only [allowedPrefBox] at hb
      split_ifs at hb with hbI
      · rw [Finset.mem_singleton] at hb
        exact iff_of_true (by dsimp only [p]; omega) hbI
      · rw [Finset.mem_Icc] at hb
        refine iff_of_false ?_ hbI
        dsimp only [p]; omega
    · funext s
      ext b
      rw [mem_uOutcome, hspot_eq, hp_mem b s]

private theorem luckyPrefSet_eq_allowedPrefBox {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n))
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSet u hu_pos hu_mono I)
    (b : Fin n) :
    luckyPrefSet u hu_pos hu_mono I B b = allowedPrefBox hn hu_pos I B b := by
  have hM := one_le_maxSpot hn hu_pos
  have hne : ∀ c : Fin n, (allowedPrefBox hn hu_pos I B c).Nonempty := fun c ↦ by
    dsimp only [allowedPrefBox]
    split_ifs with hcI
    · exact ⟨_, Finset.mem_singleton_self _⟩
    · have hpos := leftStreak_pos_of_mem_uOutcomeSet hn hu_pos hu_mono hB hcI
      have hle := leftStreak_le B (spotOf hM B c) c
      exact ⟨(spotOf hM B c).1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  rw [luckyPrefSet_def, uLuckyPFWithOutcome_eq_piFinset hn hu_pos hu_mono hB]
  ext p
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (Fintype.mem_piFinset.mp ha) b
  · intro hp
    classical
    let f : Fin n → ℕ := fun c ↦ if c = b then p else (hne c).choose
    refine ⟨f, Fintype.mem_piFinset.mpr fun c ↦ ?_, by simp [f]⟩
    dsimp only [f]
    split_ifs with hcb
    · exact hcb ▸ hp
    · exact (hne c).choose_spec

/-- For `0 < n`, an outcome `B ∈ uOutcomeSet u hu_pos hu_mono I`, and a car `b ∈ B s`, the
cardinality of `luckyPrefSet` is `1` if `b ∈ I`, and `leftStreak B s b` if `b ∉ I`. -/
theorem card_luckyPrefSet {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n))
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSet u hu_pos hu_mono I)
    {s : Fin (maxSpot u)} {b : Fin n} (hbs : b ∈ B s) :
    (luckyPrefSet u hu_pos hu_mono I B b).card = if b ∈ I then 1 else leftStreak B s b := by
  have hM := one_le_maxSpot hn hu_pos
  obtain ⟨hBsp, _⟩ := (mem_uOutcomeSet_iff hn hu_pos hu_mono I B).mp hB
  obtain ⟨_, hBuniq⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hBsp
  have hs_eq : spotOf hM B b = s := (mem_iff_spotOf_eq hM hBuniq s b).mp hbs
  rw [luckyPrefSet_eq_allowedPrefBox hn hu_pos hu_mono I hB b]
  dsimp only [allowedPrefBox]
  rw [hs_eq]
  split_ifs with hbI
  · exact Finset.card_singleton _
  · rw [Nat.card_Icc]
    have hle := leftStreak_le B s b
    omega

/-- For `0 < n` and `B ∈ uOutcomeSet u hu_pos hu_mono I`, the number of `u`-parking functions
with lucky set `I` and outcome `B` equals
`∏ b ∈ Finset.univ \ I, leftStreak B (spotOf _ B b) b`. -/
theorem card_uLuckyPFWithOutcome {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n))
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSet u hu_pos hu_mono I) :
    (uLuckyPFWithOutcome u hu_pos hu_mono I B).card =
      ∏ b ∈ Finset.univ \ I, leftStreak B (spotOf (one_le_maxSpot hn hu_pos) B b) b := by
  have hM := one_le_maxSpot hn hu_pos
  obtain ⟨hBsp, _⟩ := (mem_uOutcomeSet_iff hn hu_pos hu_mono I B).mp hB
  obtain ⟨_, hBuniq⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hBsp
  rw [uLuckyPFWithOutcome_eq_piFinset hn hu_pos hu_mono hB, Fintype.card_piFinset]
  have hcard : ∀ b : Fin n,
      (allowedPrefBox hn hu_pos I B b).card =
        if b ∈ I then 1 else leftStreak B (spotOf hM B b) b := fun b ↦ by
    have hbs := mem_B_spotOf hM B (hBuniq b).exists
    rw [← luckyPrefSet_eq_allowedPrefBox hn hu_pos hu_mono I hB b]
    exact card_luckyPrefSet hn hu_pos hu_mono I hB hbs
  rw [Finset.prod_congr rfl fun b _ ↦ hcard b, ← Finset.prod_filter_mul_prod_filter_not _ (· ∈ I)]
  have h1 : (Finset.univ.filter fun b : Fin n ↦ b ∈ I).prod
      (fun b ↦ if b ∈ I then 1 else leftStreak B (spotOf hM B b) b) = 1 :=
    Finset.prod_eq_one fun b hb ↦ by simp [(Finset.mem_filter.mp hb).2]
  have h2 : (Finset.univ.filter fun b : Fin n ↦ b ∉ I) = Finset.univ \ I := by
    ext b; simp
  rw [h1, one_mul, h2]
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  have hbI : b ∉ I := (Finset.mem_sdiff.mp hb).2
  simp [hbI]

/-- For `0 < n`, the number of `u`-parking functions with fixed lucky set `I` equals
`∑ B ∈ uOutcomeSet u hu_pos hu_mono I, ∏ b ∈ Finset.univ \ I, leftStreak B (spotOf _ B b) b`. -/
theorem card_uLuckyPF_eq_sum_prod_leftStreak {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n)) :
    (uLuckyPF u hu_pos hu_mono I).card =
      ∑ B ∈ uOutcomeSet u hu_pos hu_mono I,
        ∏ b ∈ Finset.univ \ I, leftStreak B (spotOf (one_le_maxSpot hn hu_pos) B b) b := by
  let f : (Fin n → ℕ) → Fin (maxSpot u) → Finset (Fin n) := fun a ↦
    if ha : IsUParkingFunction u a then uOutcome hu_pos hu_mono ha else fun _ ↦ ∅
  have hf_mem : ∀ a ∈ uLuckyPF u hu_pos hu_mono I, f a ∈ uOutcomeSet u hu_pos hu_mono I :=
    fun a ha ↦ by
      obtain ⟨hupf, hI⟩ := (mem_uLuckyPF hu_pos hu_mono I a).mp ha
      simp only [f, hupf, ↓reduceDIte, mem_uOutcomeSet]
      exact ⟨a, hupf, hI, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hf_mem]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hflt : (uLuckyPF u hu_pos hu_mono I).filter (fun a ↦ f a = B) =
      uLuckyPFWithOutcome u hu_pos hu_mono I B := by
    ext a
    simp only [Finset.mem_filter, mem_uLuckyPFWithOutcome, mem_uLuckyPF, f]
    constructor
    · rintro ⟨⟨ha, hI⟩, hfa⟩
      simp only [ha, ↓reduceDIte] at hfa
      exact ⟨ha, hI, hfa⟩
    · rintro ⟨ha, hI, hBout⟩
      exact ⟨⟨ha, hI⟩, by simp only [ha, ↓reduceDIte]; exact hBout⟩
  rw [hflt, card_uLuckyPFWithOutcome hn hu_pos hu_mono I hB]

/-- For `u = ![1, 1, 3, 3, 3]`, outcome `B = ![{1, 2}, ∅, {0, 3, 4}]`, and `I = {1, 2, 4}`
(1-indexed `{2, 3, 5}` so cars `1` and `4` are unlucky), unlucky car `0` has allowed preference
set `{2}` and unlucky car `3` has allowed preference set `{1, 2}`. -/
theorem example_5_4 :
    let u : Fin 5 → ℕ := ![1, 1, 3, 3, 3]
    let hu_pos : ∀ i, 1 ≤ u i := fun i ↦ by fin_cases i <;> decide
    let hu_mono : Monotone u := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u]
    let I : Finset (Fin 5) := {1, 2, 4}
    let B : Fin (maxSpot u) → Finset (Fin 5) := fun s ↦
      if s.1 = 0 then {1, 2} else if s.1 = 1 then ∅ else {0, 3, 4}
    luckyPrefSet u hu_pos hu_mono I B 0 = {2} ∧
      luckyPrefSet u hu_pos hu_mono I B 3 = {1, 2} := by
  intro u hu_pos hu_mono I B
  have hM : maxSpot u = 3 := by rw [maxSpot_eq_last (by omega) hu_mono]; decide
  have hc1 : spotCapacity u 1 = 2 := by rw [spotCapacity_def]; decide
  have hc2 : spotCapacity u 2 = 0 := by rw [spotCapacity_def]; decide
  have hc3 : spotCapacity u 3 = 3 := by rw [spotCapacity_def]; decide
  have hBsp : B ∈ uOutcomeSpace u hu_pos hu_mono := by
    rw [mem_uOutcomeSpace_iff hu_pos hu_mono B]
    refine ⟨fun s ↦ ?_, fun i ↦ ?_⟩
    · have hs3 : s.1 < 3 := by have := s.2; omega
      rcases (by omega : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2) with h | h | h <;>
        simp [B, h, hc1, hc2, hc3]
    · have hs_cases : ∀ s : Fin (maxSpot u), s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 := fun s ↦ by
        have := s.2; omega
      refine ⟨⟨if i = 1 ∨ i = 2 then 0 else 2, by split_ifs <;> omega⟩, ?_, fun s hs ↦ ?_⟩
      · fin_cases i <;> simp [B]
      · refine Fin.ext ?_
        rcases hs_cases s with h | h | h <;> fin_cases i <;> simp_all [B]
  have hB : B ∈ uOutcomeSet u hu_pos hu_mono I := by
    rw [mem_uOutcomeSet_iff (by omega) hu_pos hu_mono I B]
    refine ⟨hBsp, fun b hb ↦ by fin_cases b <;> simp_all [B, I],
      fun i hi b₁ hb₁ b₂ hb₂ hlt ↦ ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [B] at hb₁ hb₂
  have hspot0 : spotOf (one_le_maxSpot (by omega) hu_pos) B 0 = ⟨2, by omega⟩ :=
    (mem_iff_spotOf_eq _ ((mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hBsp).2 _ _).mp
      (by simp [B])
  have hspot3 : spotOf (one_le_maxSpot (by omega) hu_pos) B 3 = ⟨2, by omega⟩ :=
    (mem_iff_spotOf_eq _ ((mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hBsp).2 _ _).mp
      (by simp [B])
  have hB0 : B ⟨0, by omega⟩ = {1, 2} := by simp [B]
  have hB1 : B ⟨1, by omega⟩ = ∅ := by simp [B]
  have h0 : ¬ blockMax? ({1, 2} : Finset (Fin 5)) < ((0 : Fin 5) : WithBot (Fin 5)) := by
    rw [blockMax?_lt_coe_iff]; decide
  have hls0 : leftStreak B ⟨2, by omega⟩ 0 = 1 := by
    rw [leftStreak_succ, leftStreak_succ, leftStreak_zero, hB0, hB1]
    simp only [blockMax?_empty, WithBot.bot_lt_coe, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
  have hls3 : leftStreak B ⟨2, by omega⟩ 3 = 2 := by
    rw [leftStreak_succ, leftStreak_succ, leftStreak_zero, hB0, hB1]; simp
  rw [luckyPrefSet_eq_allowedPrefBox (by omega) hu_pos hu_mono I hB 0,
    luckyPrefSet_eq_allowedPrefBox (by omega) hu_pos hu_mono I hB 3]
  dsimp only [allowedPrefBox]
  rw [hspot0, hspot3, hls0, hls3]
  have hn0 : (0 : Fin 5) ∉ I := by decide
  have hn3 : (3 : Fin 5) ∉ I := by decide
  simp only [hn0, hn3, ↓reduceIte]
  decide

/-- For `u = ![1, 1, 3, 3, 3]`, `I = {1, 2, 3}` (1-indexed `{2, 3, 4}`), and
`B = ![{1, 2}, ∅, {0, 3, 4}]`, there are exactly `2` `u`-parking functions with lucky set `I`
and outcome `B`. -/
theorem example_5_6 :
    let u : Fin 5 → ℕ := ![1, 1, 3, 3, 3]
    let hu_pos : ∀ i, 1 ≤ u i := fun i ↦ by fin_cases i <;> decide
    let hu_mono : Monotone u := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u]
    let I : Finset (Fin 5) := {1, 2, 3}
    let B : Fin (maxSpot u) → Finset (Fin 5) := fun s ↦
      if s.1 = 0 then {1, 2} else if s.1 = 1 then ∅ else {0, 3, 4}
    (uLuckyPFWithOutcome u hu_pos hu_mono I B).card = 2 := by
  intro u hu_pos hu_mono I B
  have hM : maxSpot u = 3 := by rw [maxSpot_eq_last (by omega) hu_mono]; decide
  have hc1 : spotCapacity u 1 = 2 := by rw [spotCapacity_def]; decide
  have hc2 : spotCapacity u 2 = 0 := by rw [spotCapacity_def]; decide
  have hc3 : spotCapacity u 3 = 3 := by rw [spotCapacity_def]; decide
  have hBsp : B ∈ uOutcomeSpace u hu_pos hu_mono := by
    rw [mem_uOutcomeSpace_iff hu_pos hu_mono B]
    refine ⟨fun s ↦ ?_, fun i ↦ ?_⟩
    · have hs3 : s.1 < 3 := by have := s.2; omega
      rcases (by omega : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2) with h | h | h <;>
        simp [B, h, hc1, hc2, hc3]
    · have hs_cases : ∀ s : Fin (maxSpot u), s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 := fun s ↦ by
        have := s.2; omega
      refine ⟨⟨if i = 1 ∨ i = 2 then 0 else 2, by split_ifs <;> omega⟩, ?_, fun s hs ↦ ?_⟩
      · fin_cases i <;> simp [B]
      · refine Fin.ext ?_
        rcases hs_cases s with h | h | h <;> fin_cases i <;> simp_all [B]
  have hB : B ∈ uOutcomeSet u hu_pos hu_mono I := by
    rw [mem_uOutcomeSet_iff (by omega) hu_pos hu_mono I B]
    refine ⟨hBsp, fun b hb ↦ by fin_cases b <;> simp_all [B, I],
      fun i hi b₁ hb₁ b₂ hb₂ hlt ↦ ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · fin_cases b₁ <;> fin_cases b₂ <;> simp_all [B]
    · simp [B] at hb₁
  rw [card_uLuckyPFWithOutcome (by omega) hu_pos hu_mono I hB]
  have hcompl : (Finset.univ \ I : Finset (Fin 5)) = {0, 4} := by decide
  have hspot0 : spotOf (one_le_maxSpot (by omega) hu_pos) B 0 = ⟨2, by omega⟩ :=
    (mem_iff_spotOf_eq _ ((mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hBsp).2 _ _).mp
      (by simp [B])
  have hspot4 : spotOf (one_le_maxSpot (by omega) hu_pos) B 4 = ⟨2, by omega⟩ :=
    (mem_iff_spotOf_eq _ ((mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hBsp).2 _ _).mp
      (by simp [B])
  have hB0 : B ⟨0, by omega⟩ = {1, 2} := by simp [B]
  have hB1 : B ⟨1, by omega⟩ = ∅ := by simp [B]
  have h0 : ¬ blockMax? ({1, 2} : Finset (Fin 5)) < ((0 : Fin 5) : WithBot (Fin 5)) := by
    rw [blockMax?_lt_coe_iff]; decide
  have hls0 : leftStreak B ⟨2, by omega⟩ 0 = 1 := by
    rw [leftStreak_succ, leftStreak_succ, leftStreak_zero, hB0, hB1]
    simp only [blockMax?_empty, WithBot.bot_lt_coe, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
  have hls4 : leftStreak B ⟨2, by omega⟩ 4 = 2 := by
    rw [leftStreak_succ, leftStreak_succ, leftStreak_zero, hB0, hB1]; simp
  rw [hcompl, Finset.prod_pair (by decide), hspot0, hspot4, hls0, hls4]
  rfl

end FixedLucky

end Papers.arxiv_2508_13917
