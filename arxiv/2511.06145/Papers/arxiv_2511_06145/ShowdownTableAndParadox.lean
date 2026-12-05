module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Williamson, "Extremal poker
   hand rankings: why the standard 52 card deck and a 3044 card deck are special",
   arXiv:2511.06145 (v1), https://arxiv.org/abs/2511.06145v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2511_06145.Defs
public import Papers.arxiv_2511_06145.ShowdownAtoms

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2511_06145.ExactFormulas
import Papers.arxiv_2511_06145.FlushCounting
import Papers.arxiv_2511_06145.ProfileCounting
import Papers.arxiv_2511_06145.StraightCounting

/-!
# Table 1 Showdown Frequencies, Gadbois Paradox, and Smallest Agreeing Decks

Computable polynomial-time evaluation of the 22 Boolean atom counts and showdown frequencies,
exact Table 1 showdown frequencies for short-deck (`r = 9`) and standard (`r = 13`) poker,
the wild-card-free Gadbois paradox (`1P` vs `2P`, `3X` vs `FH`), and minimality of `r = 13`
(excluding `HC`) and `r = 23` (all hands). All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_06145.polyAtomCount`,
  `Papers.arxiv_2511_06145.atomCount_eq_polyAtomCount`,
  `Papers.arxiv_2511_06145.showdownFreq_eq_sum_polyAtomCount`: computable polynomial bridges.
- `Papers.arxiv_2511_06145.table1_shortDeck_showdownFreq`,
  `Papers.arxiv_2511_06145.table1_standardDeck_showdownFreq`: exact Table 1 counts and chains.
- `Papers.arxiv_2511_06145.shortDeck_gadbois_paradox`,
  `Papers.arxiv_2511_06145.shortDeck_threeOfAKind_improves_majority`: short-deck paradoxes.
- `Papers.arxiv_2511_06145.standardDeck_showdown_agrees_except_highCard`,
  `Papers.arxiv_2511_06145.standardDeck_min_agree_except_highCard`,
  `Papers.arxiv_2511_06145.standardDeck_min_agree_except_highCard_isLeast`:
  `r = 13` minimality.
- `Papers.arxiv_2511_06145.ranks_23_showdown_agrees`,
  `Papers.arxiv_2511_06145.ranks_23_min_agree`,
  `Papers.arxiv_2511_06145.ranks_23_min_agree_isLeast`:
  `r = 23` full agreement and minimality.

## Source correspondence

- `poker_arxiv.tex` (`arXiv:2511.06145v1`), Section 3.1
  (Table 1 and observations).

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2511_06145

public section

/-! ### Computable atom-count and showdown-frequency bridges -/

/-- Canonical list of the 22 Boolean atoms in `HandAtom`. -/
@[expose] def allHandAtoms : List HandAtom :=
  [.fhAndFourOfAKind, .fourOfAKindOnly, .fhNotFourOfAKind, .threePair, .twoPairSF, .twoPairFl,
   .twoPairSt, .twoPairNone, .threeOfAKindSF, .threeOfAKindFl, .threeOfAKindSt, .threeOfAKindNone,
   .onePairSF, .onePairFlSt, .onePairFl, .onePairSt, .onePairNone, .noPairSF, .noPairFlSt,
   .noPairFl, .noPairSt, .noPairNone]

/-- Canonical list of the 9 poker hand types in `HandType`. -/
@[expose] def allHandTypes : List HandType :=
  [.highCard, .onePair, .twoPair, .threeOfAKind, .straight,
   .flush, .fullHouse, .fourOfAKind, .straightFlush]

/-- Closed-form atom count parameterized by `sr5`, `sr6`, `sr7`, matching `atomCount`. -/
@[expose] def atomCountOf (r sr5 sr6 sr7 : ℕ) (a : HandAtom) : ℕ :=
  let c1pSF := 4 * (18 * sr6 + 48 * (r - 5) * sr5)
  let c1pFlSt := 192 * (6 * sr6 - sr5 * (r - 5))
  let c1pFlAll := 4 * (18 * r.choose 6 + 48 * (r - 5) * r.choose 5)
  let c0pSF := 4 * (sr7 + 3 * (r - 6) * sr6 + 9 * (r - 5).choose 2 * sr5)
  match a with
  | .fhAndFourOfAKind => r * (r - 1) * 4 + r * (r - 1) * (r - 2) * 24
  | .fourOfAKindOnly => r * (r - 1).choose 3 * 64
  | .fhNotFourOfAKind => r.choose 2 * (r - 2) * 64 + r * (r - 1).choose 2 * 144 +
      r * (r - 1) * (r - 2).choose 2 * 384
  | .threePair => r.choose 3 * (r - 3) * 864
  | .twoPairSF => 360 * sr5 | .twoPairFl => 360 * r.choose 5 - 360 * sr5
  | .twoPairSt => 23040 * sr5 - 360 * sr5
  | .twoPairNone =>
      r.choose 2 * (r - 2).choose 3 * 2304 - 23040 * sr5 - (360 * r.choose 5 - 360 * sr5)
  | .threeOfAKindSF => 60 * sr5 | .threeOfAKindFl => 60 * r.choose 5 - 60 * sr5
  | .threeOfAKindSt => 5120 * sr5 - 60 * sr5
  | .threeOfAKindNone =>
      r * (r - 1).choose 4 * 1024 - 5120 * sr5 - (60 * r.choose 5 - 60 * sr5)
  | .onePairSF => c1pSF | .onePairFlSt => c1pFlSt
  | .onePairFl => c1pFlAll - (c1pSF + c1pFlSt) | .onePairSt => 36864 * sr6 - (c1pSF + c1pFlSt)
  | .onePairNone => r * (r - 1).choose 5 * 6144 - 36864 * sr6 - (c1pFlAll - (c1pSF + c1pFlSt))
  | .noPairSF => c0pSF | .noPairFlSt => 844 * sr7 - c0pSF
  | .noPairFl => 844 * r.choose 7 - 844 * sr7 | .noPairSt => 16384 * sr7 - 844 * sr7
  | .noPairNone => r.choose 7 * 4 ^ 7 - 16384 * sr7 - (844 * r.choose 7 - 844 * sr7)

/-- Computable closed-form atom count valid for all `r ≥ 6`. -/
@[expose] def polyAtomCount (r : ℕ) (a : HandAtom) : ℕ :=
  atomCountOf r (r - 3) (r ^ 2 + 19 - 9 * r)
    ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2) a

private theorem atomCount_eq_atomCountOf (r : ℕ) (a : HandAtom) :
    atomCount r a =
      atomCountOf r (straightRankSubsets r 5).card (straightRankSubsets r 6).card
        (straightRankSubsets r 7).card a := by
  cases a <;> rfl

/-- Exact closed-form evaluation of `atomCount 5 a`. -/
theorem atomCount_five_eq (a : HandAtom) : atomCount 5 a = atomCountOf 5 1 0 0 a := by
  rw [atomCount_eq_atomCountOf, card_straightRankSubsets_five_eq_one,
    card_straightRankSubsets_six_at_five, card_straightRankSubsets_seven_at_five]

/-- Closed-form polynomial evaluation of `atomCount r a` for all `r ≥ 6`. -/
theorem atomCount_eq_polyAtomCount {r : ℕ} (hr : 6 ≤ r) (a : HandAtom) :
    atomCount r a = polyAtomCount r a := by
  rw [atomCount_eq_atomCountOf, card_straightRankSubsets_five hr,
    card_straightRankSubsets_six hr, card_straightRankSubsets_seven hr]
  rfl

/-- Showdown-frequency decomposition using `polyAtomCount` for `r ≥ 6`. -/
theorem showdownFreq_eq_sum_polyAtomCount {r : ℕ} (hr : 6 ≤ r) (h : HandType)
    (gt : HandType → HandType → Prop) [DecidableRel gt] :
    showdownFreq r h gt =
      ∑ a : HandAtom,
        if atomHas a h = true ∧ ∀ h' : HandType, gt h h' → atomHas a h' = false
        then polyAtomCount r a
        else 0 := by
  rw [showdownFreq_eq_sum_atomCount]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs
  · exact atomCount_eq_polyAtomCount hr a
  · rfl

private theorem sum_handAtom (f : HandAtom → ℕ) :
    (∑ a : HandAtom, f a) = (allHandAtoms.map f).sum := by
  have hu : (Finset.univ : Finset HandAtom) = allHandAtoms.toFinset := by
    ext a; cases a <;> simp [allHandAtoms]
  have hnd : allHandAtoms.Nodup := by decide
  rw [hu, List.sum_toFinset _ hnd]

private theorem mem_allHandTypes (h : HandType) : h ∈ allHandTypes := by
  cases h <;> simp [allHandTypes]

/-- Fast list-based showdown frequency parameterized by `sr5`, `sr6`, `sr7`, and a Boolean
ranking relation `gtb`. -/
@[expose] def polyShowdownFreqOf (r sr5 sr6 sr7 : ℕ) (h : HandType)
    (gtb : HandType → HandType → Bool) : ℕ :=
  (allHandAtoms.map fun a ↦
    if atomHas a h && allHandTypes.all (fun h' ↦ !gtb h h' || !atomHas a h')
    then atomCountOf r sr5 sr6 sr7 a
    else 0).sum

/-- Fast list-based showdown frequency for `r ≥ 6` given a Boolean ranking relation `gtb`. -/
@[expose] def polyShowdownFreq (r : ℕ) (h : HandType)
    (gtb : HandType → HandType → Bool) : ℕ :=
  polyShowdownFreqOf r (r - 3) (r ^ 2 + 19 - 9 * r)
    ((r - 5).choose 2 + (r - 4) * (r - 6).choose 2) h gtb

private theorem showdownFreq_eq_polyShowdownFreqOf {r sr5 sr6 sr7 : ℕ}
    (h5 : (straightRankSubsets r 5).card = sr5)
    (h6 : (straightRankSubsets r 6).card = sr6)
    (h7 : (straightRankSubsets r 7).card = sr7)
    (h : HandType) {gt : HandType → HandType → Prop}
    {gtb : HandType → HandType → Bool} (hgt : ∀ x y, gt x y ↔ gtb x y = true) :
    showdownFreq r h gt = polyShowdownFreqOf r sr5 sr6 sr7 h gtb := by
  classical
  rw [showdownFreq_eq_sum_atomCount, sum_handAtom]
  refine congrArg List.sum (List.map_congr_left fun a _ ↦ ?_)
  have hcond : (atomHas a h = true ∧ ∀ h' : HandType, gt h h' → atomHas a h' = false) ↔
      (atomHas a h && allHandTypes.all (fun h' ↦ !gtb h h' || !atomHas a h')) = true := by
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine and_congr_right fun _ ↦ ⟨fun hfor h' _ ↦ ?_, fun hfor h' hgh' ↦ ?_⟩
    · by_cases hb : gtb h h' = true
      · exact Or.inr (hfor h' ((hgt h h').mpr hb))
      · exact Or.inl (Bool.eq_false_iff.mpr hb)
    · rcases hfor h' (mem_allHandTypes h') with hfalse | hatom
      · exact absurd ((hgt h h').mp hgh') (by rw [hfalse]; decide)
      · exact hatom
  by_cases hc : atomHas a h = true ∧ ∀ h' : HandType, gt h h' → atomHas a h' = false
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hcond.mp hc) hn),
      atomCount_eq_atomCountOf, h5, h6, h7]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hc),
      ite_eq_right_iff.mpr (fun hp ↦ absurd (hcond.mpr hp) hc)]

/-- Equivalence between `showdownFreq r h gt` and `polyShowdownFreq r h gtb` for `r ≥ 6`. -/
theorem showdownFreq_eq_polyShowdownFreq {r : ℕ} (hr : 6 ≤ r) (h : HandType)
    {gt : HandType → HandType → Prop}
    {gtb : HandType → HandType → Bool} (hgt : ∀ x y, gt x y ↔ gtb x y = true) :
    showdownFreq r h gt = polyShowdownFreq r h gtb :=
  showdownFreq_eq_polyShowdownFreqOf (card_straightRankSubsets_five hr)
    (card_straightRankSubsets_six hr) (card_straightRankSubsets_seven hr) h hgt

/-- Exact showdown-frequency evaluation at `r = 5`. -/
theorem showdownFreq_five_eq (h : HandType) {gt : HandType → HandType → Prop}
    {gtb : HandType → HandType → Bool} (hgt : ∀ x y, gt x y ↔ gtb x y = true) :
    showdownFreq 5 h gt = polyShowdownFreqOf 5 1 0 0 h gtb :=
  showdownFreq_eq_polyShowdownFreqOf card_straightRankSubsets_five_eq_one
    card_straightRankSubsets_six_at_five card_straightRankSubsets_seven_at_five h hgt

private theorem freq_eq_showdownFreq_bot (r : ℕ) (h : HandType) :
    freq r h = showdownFreq r h (fun _ _ ↦ False) := by
  rw [freq_def, @showdownFreq_def r h (fun _ _ ↦ False) (fun _ _ ↦ isFalse id)]
  simp

/-- Computable inclusive frequency `polyFreq r h` valid for `r ≥ 6`. -/
@[expose] def polyFreq (r : ℕ) (h : HandType) : ℕ :=
  polyShowdownFreq r h (fun _ _ ↦ false)

/-- Exact equality `freq r h = polyFreq r h` for all `r ≥ 6`. -/
theorem freq_eq_polyFreq {r : ℕ} (hr : 6 ≤ r) (h : HandType) :
    freq r h = polyFreq r h := by
  rw [freq_eq_showdownFreq_bot]
  exact showdownFreq_eq_polyShowdownFreq hr h (fun _ _ ↦ by simp)

/-- Explicit `5040`-scaled integer polynomial for `freq r h` valid for `r ≥ 6`. -/
@[expose] def polyFreqScaled (r : ℕ) (h : HandType) : ℤ :=
  let z : ℤ := r
  match h with
  | .highCard => 16384 * z ^ 7 - 86016 * z ^ 6 + 179200 * z ^ 5 -
      188160 * z ^ 4 + 103936 * z ^ 3 - 28224 * z ^ 2 + 2880 * z
  | .onePair => 258048 * z ^ 6 - 2688000 * z ^ 5 + 11854080 * z ^ 4 -
      26503680 * z ^ 3 + 28873152 * z ^ 2 - 11793600 * z
  | .twoPair => 967680 * z ^ 5 - 7929600 * z ^ 4 + 24030720 * z ^ 3 -
      31080000 * z ^ 2 + 14011200 * z
  | .threeOfAKind => 215040 * z ^ 5 - 1128960 * z ^ 4 + 2042880 * z ^ 3 -
      1431360 * z ^ 2 + 302400 * z
  | .straight => 41287680 * z ^ 3 - 474808320 * z ^ 2 + 1896652800 * z - 2593382400
  | .flush => 844 * z ^ 7 - 9156 * z ^ 6 + 36820 * z ^ 5 - 68460 * z ^ 4 +
      60256 * z ^ 3 - 23184 * z ^ 2 + 2880 * z
  | .fullHouse => 967680 * z ^ 4 - 5160960 * z ^ 3 + 8729280 * z ^ 2 - 4536000 * z
  | .fourOfAKind => 53760 * z ^ 4 - 201600 * z ^ 3 + 248640 * z ^ 2 - 100800 * z
  | .straightFlush => 161280 * z ^ 3 - 1008000 * z ^ 2 + 2076480 * z - 1391040

/-- Exact `5040`-scaled integer polynomial identity `5040 * freq r h = polyFreqScaled r h` for
all `r ≥ 6`. -/
theorem five_thousand_forty_mul_freq {r : ℕ} (hr : 6 ≤ r) (h : HandType) :
    5040 * (freq r h : ℤ) = polyFreqScaled r h := by
  cases h
  · exact freq_highCard_poly r
  · exact freq_onePair_poly r
  · exact freq_twoPair_poly r
  · exact freq_threeOfAKind_poly r
  · exact freq_straight_poly hr
  · exact freq_flush_poly r
  · exact freq_fullHouse_poly r
  · exact freq_fourOfAKind_poly r
  · exact freq_straightFlush_poly hr

/-- Fast Boolean canonical extension of a strict frequency comparison `lt`. -/
@[expose] def canonicalBeatsBool (lt : HandType → HandType → Bool)
    (h₁ h₀ : HandType) : Bool :=
  if h₁ == .highCard then h₀ != .highCard
  else if h₀ == .highCard then false
  else if h₀ == .straightFlush then h₁ != .straightFlush
  else if h₁ == .straightFlush then false
  else lt h₀ h₁

private theorem canonicalFreqBeats_iff_bool {r : ℕ} {lt : HandType → HandType → Bool}
    (hlt : ∀ h₀ h₁ : HandType, freq r h₀ < freq r h₁ ↔ lt h₀ h₁ = true)
    (h₁ h₀ : HandType) :
    canonicalFreqBeats r h₁ h₀ ↔ canonicalBeatsBool lt h₁ h₀ = true := by
  change (if h₁ = .highCard then h₀ ≠ .highCard else if h₀ = .highCard then False
    else if h₀ = .straightFlush then h₁ ≠ .straightFlush else if h₁ = .straightFlush then False
    else freq r h₀ < freq r h₁) ↔ canonicalBeatsBool lt h₁ h₀ = true
  cases h₁ <;> cases h₀ <;> simp [canonicalBeatsBool, ← hlt]

private theorem freq_lt_iff_scaled {r : ℕ} (hr : 6 ≤ r) (h₀ h₁ : HandType) :
    freq r h₀ < freq r h₁ ↔ decide (polyFreqScaled r h₀ < polyFreqScaled r h₁) = true := by
  rw [decide_eq_true_iff, ← five_thousand_forty_mul_freq hr h₀,
    ← five_thousand_forty_mul_freq hr h₁]
  omega

private theorem freq_five_lt_iff (h₀ h₁ : HandType) :
    freq 5 h₀ < freq 5 h₁ ↔
      decide (polyShowdownFreqOf 5 1 0 0 h₀ (fun _ _ ↦ false) <
        polyShowdownFreqOf 5 1 0 0 h₁ (fun _ _ ↦ false)) = true := by
  have hf : ∀ h : HandType, freq 5 h = polyShowdownFreqOf 5 1 0 0 h (fun _ _ ↦ false) :=
    fun h ↦ (freq_eq_showdownFreq_bot 5 h).trans (showdownFreq_five_eq h (fun _ _ ↦ by simp))
  rw [hf h₀, hf h₁, decide_eq_true_iff]

/-- Computable Boolean frequency comparison using `polyFreqScaled` for `r ≥ 6`. -/
@[expose] def freqBeatsB (r : ℕ) (h₁ h₀ : HandType) : Bool :=
  decide (polyFreqScaled r h₀ < polyFreqScaled r h₁)

/-- Computable Boolean canonical frequency comparison using `polyFreqScaled` for `r ≥ 6`. -/
@[expose] def canFreqBeatsB (r : ℕ) (h₁ h₀ : HandType) : Bool :=
  canonicalBeatsBool (fun a b ↦ decide (polyFreqScaled r a < polyFreqScaled r b)) h₁ h₀

/-- Equivalence between `freqBeats r` and `freqBeatsB r` for all `r ≥ 6`. -/
theorem freqBeats_iff_freqBeatsB {r : ℕ} (hr : 6 ≤ r) (h₁ h₀ : HandType) :
    freqBeats r h₁ h₀ ↔ freqBeatsB r h₁ h₀ = true :=
  (freqBeats_iff r h₁ h₀).trans (freq_lt_iff_scaled hr h₀ h₁)

/-- Equivalence between `canonicalFreqBeats r` and `canFreqBeatsB r` for all `r ≥ 6`. -/
theorem canonicalFreqBeats_iff_canFreqBeatsB {r : ℕ} (hr : 6 ≤ r) (h₁ h₀ : HandType) :
    canonicalFreqBeats r h₁ h₀ ↔ canFreqBeatsB r h₁ h₀ = true :=
  canonicalFreqBeats_iff_bool (freq_lt_iff_scaled hr) h₁ h₀

/-! ### Table 1: Exact showdown frequencies for short-deck (`r = 9`) and standard (`r = 13`) -/

private theorem showdownFreq_eq_table {r : ℕ} (hr : 6 ≤ r) (f : HandType → ℕ)
    (hfb : ∀ h, polyShowdownFreq r h (freqBeatsB r) = f h)
    (hcb : ∀ h, polyShowdownFreq r h (canFreqBeatsB r) = f h) (h : HandType) :
    showdownFreq r h (freqBeats r) = f h ∧
      showdownFreq r h (canonicalFreqBeats r) = f h := by
  rw [showdownFreq_eq_polyShowdownFreq hr h (freqBeats_iff_freqBeatsB hr),
    showdownFreq_eq_polyShowdownFreq hr h (canonicalFreqBeats_iff_canFreqBeatsB hr)]
  exact ⟨hfb h, hcb h⟩

private def tableVal9 : HandType → ℕ
  | .straightFlush => 10560 | .fourOfAKind => 44640 | .flush => 175560
  | .highCard => 233100 | .threeOfAKind => 607200 | .fullHouse => 633024
  | .straight => 1169940 | .onePair => 2316600 | .twoPair => 3157056

private theorem showdownFreq_nine_eq_val (h : HandType) :
    showdownFreq 9 h (freqBeats 9) = tableVal9 h ∧
      showdownFreq 9 h (canonicalFreqBeats 9) = tableVal9 h :=
  showdownFreq_eq_table (by omega : 6 ≤ 9) tableVal9 (fun h ↦ by cases h <;> decide)
    (fun h ↦ by cases h <;> decide) h

/-- Exact Table 1 showdown frequencies and strict showdown ranking for short-deck poker
(`r = 9`). -/
theorem table1_shortDeck_showdownFreq :
    (showdownFreq 9 .straightFlush (freqBeats 9) = 10560 ∧
      showdownFreq 9 .fourOfAKind (freqBeats 9) = 44640 ∧
      showdownFreq 9 .flush (freqBeats 9) = 175560 ∧
      showdownFreq 9 .highCard (freqBeats 9) = 233100 ∧
      showdownFreq 9 .threeOfAKind (freqBeats 9) = 607200 ∧
      showdownFreq 9 .fullHouse (freqBeats 9) = 633024 ∧
      showdownFreq 9 .straight (freqBeats 9) = 1169940 ∧
      showdownFreq 9 .onePair (freqBeats 9) = 2316600 ∧
      showdownFreq 9 .twoPair (freqBeats 9) = 3157056) ∧
    (showdownFreq 9 .straightFlush (canonicalFreqBeats 9) = 10560 ∧
      showdownFreq 9 .fourOfAKind (canonicalFreqBeats 9) = 44640 ∧
      showdownFreq 9 .flush (canonicalFreqBeats 9) = 175560 ∧
      showdownFreq 9 .highCard (canonicalFreqBeats 9) = 233100 ∧
      showdownFreq 9 .threeOfAKind (canonicalFreqBeats 9) = 607200 ∧
      showdownFreq 9 .fullHouse (canonicalFreqBeats 9) = 633024 ∧
      showdownFreq 9 .straight (canonicalFreqBeats 9) = 1169940 ∧
      showdownFreq 9 .onePair (canonicalFreqBeats 9) = 2316600 ∧
      showdownFreq 9 .twoPair (canonicalFreqBeats 9) = 3157056) ∧
    (showdownBeats 9 (freqBeats 9) .fourOfAKind .straightFlush ∧
      showdownBeats 9 (freqBeats 9) .flush .fourOfAKind ∧
      showdownBeats 9 (freqBeats 9) .highCard .flush ∧
      showdownBeats 9 (freqBeats 9) .threeOfAKind .highCard ∧
      showdownBeats 9 (freqBeats 9) .fullHouse .threeOfAKind ∧
      showdownBeats 9 (freqBeats 9) .straight .fullHouse ∧
      showdownBeats 9 (freqBeats 9) .onePair .straight ∧
      showdownBeats 9 (freqBeats 9) .twoPair .onePair) := by
  have h1 := fun h ↦ (showdownFreq_nine_eq_val h).1
  have h2 := fun h ↦ (showdownFreq_nine_eq_val h).2
  simp only [showdownBeats_iff, h1, h2]; decide

private def tableVal13 : HandType → ℕ
  | .straightFlush => 41584 | .fourOfAKind => 224848 | .fullHouse => 3473184
  | .flush => 4047644 | .straight => 6180020 | .threeOfAKind => 6461620
  | .highCard => 23294460 | .twoPair => 31433400 | .onePair => 58627800

private theorem showdownFreq_thirteen_eq_val (h : HandType) :
    showdownFreq 13 h (freqBeats 13) = tableVal13 h ∧
      showdownFreq 13 h (canonicalFreqBeats 13) = tableVal13 h :=
  showdownFreq_eq_table (by omega : 6 ≤ 13) tableVal13 (fun h ↦ by cases h <;> decide)
    (fun h ↦ by cases h <;> decide) h

/-- Exact Table 1 showdown frequencies and strict showdown ranking for standard 52-card poker
(`r = 13`). -/
theorem table1_standardDeck_showdownFreq :
    (showdownFreq 13 .straightFlush (freqBeats 13) = 41584 ∧
      showdownFreq 13 .fourOfAKind (freqBeats 13) = 224848 ∧
      showdownFreq 13 .fullHouse (freqBeats 13) = 3473184 ∧
      showdownFreq 13 .flush (freqBeats 13) = 4047644 ∧
      showdownFreq 13 .straight (freqBeats 13) = 6180020 ∧
      showdownFreq 13 .threeOfAKind (freqBeats 13) = 6461620 ∧
      showdownFreq 13 .highCard (freqBeats 13) = 23294460 ∧
      showdownFreq 13 .twoPair (freqBeats 13) = 31433400 ∧
      showdownFreq 13 .onePair (freqBeats 13) = 58627800) ∧
    (showdownFreq 13 .straightFlush (canonicalFreqBeats 13) = 41584 ∧
      showdownFreq 13 .fourOfAKind (canonicalFreqBeats 13) = 224848 ∧
      showdownFreq 13 .fullHouse (canonicalFreqBeats 13) = 3473184 ∧
      showdownFreq 13 .flush (canonicalFreqBeats 13) = 4047644 ∧
      showdownFreq 13 .straight (canonicalFreqBeats 13) = 6180020 ∧
      showdownFreq 13 .threeOfAKind (canonicalFreqBeats 13) = 6461620 ∧
      showdownFreq 13 .highCard (canonicalFreqBeats 13) = 23294460 ∧
      showdownFreq 13 .twoPair (canonicalFreqBeats 13) = 31433400 ∧
      showdownFreq 13 .onePair (canonicalFreqBeats 13) = 58627800) ∧
    (showdownBeats 13 (freqBeats 13) .fourOfAKind .straightFlush ∧
      showdownBeats 13 (freqBeats 13) .fullHouse .fourOfAKind ∧
      showdownBeats 13 (freqBeats 13) .flush .fullHouse ∧
      showdownBeats 13 (freqBeats 13) .straight .flush ∧
      showdownBeats 13 (freqBeats 13) .threeOfAKind .straight ∧
      showdownBeats 13 (freqBeats 13) .highCard .threeOfAKind ∧
      showdownBeats 13 (freqBeats 13) .twoPair .highCard ∧
      showdownBeats 13 (freqBeats 13) .onePair .twoPair) := by
  have h1 := fun h ↦ (showdownFreq_thirteen_eq_val h).1
  have h2 := fun h ↦ (showdownFreq_thirteen_eq_val h).2
  simp only [showdownBeats_iff, h1, h2]; decide

/-! ### Short-deck Gadbois paradox (`r = 9`) -/

/-- Wild-card-free Gadbois paradox in short-deck poker (`r = 9`): `2P` beats `1P` and `FH` beats
`3X` in inclusive frequency, yet `1P` beats `2P` and `3X` beats `FH` in showdown frequency. -/
theorem shortDeck_gadbois_paradox :
    freqBeats 9 .onePair .twoPair ∧ showdownBeats 9 (freqBeats 9) .twoPair .onePair ∧
      freqBeats 9 .threeOfAKind .fullHouse ∧
      showdownBeats 9 (freqBeats 9) .fullHouse .threeOfAKind := by
  have h1 := fun h ↦ (showdownFreq_nine_eq_val h).1
  simp only [freqBeats_iff_freqBeatsB (by omega : 6 ≤ 9), showdownBeats_iff, h1]; decide

private theorem card_improves_eq_freq_sub_showdownFreq (r : ℕ) (h : HandType)
    (gt : HandType → HandType → Prop)
    [inst : DecidablePred
      (fun s ↦ ContainsHand r h s ∧ ∃ h' : HandType, gt h h' ∧ ContainsHand r h' s)] :
    ((SevenCardHands r).filter (fun s ↦ ContainsHand r h s ∧
      ∃ h' : HandType, gt h h' ∧ ContainsHand r h' s)).card =
      freq r h - showdownFreq r h gt := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := (SevenCardHands r).filter
    (ContainsHand r h)) (fun s ↦ ∃ h' : HandType, gt h h' ∧ ContainsHand r h' s)
  have h1 : ((SevenCardHands r).filter (ContainsHand r h)).filter
      (fun s ↦ ∃ h' : HandType, gt h h' ∧ ContainsHand r h' s) =
      @Finset.filter (Finset (Card r))
        (fun s ↦ ContainsHand r h s ∧ ∃ h' : HandType, gt h h' ∧ ContainsHand r h' s)
        inst (SevenCardHands r) := by rw [Finset.filter_filter]; congr 1
  have h2 : ((SevenCardHands r).filter (ContainsHand r h)).filter
      (fun s ↦ ¬ ∃ h' : HandType, gt h h' ∧ ContainsHand r h' s) =
      (SevenCardHands r).filter
        (fun s ↦ ContainsHand r h s ∧ ∀ h' : HandType, gt h h' → ¬ ContainsHand r h' s) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun _ _ ↦ and_congr_right fun _ ↦ by simp [not_exists, not_and]
  rw [h1, h2, ← @showdownFreq_def r h gt (Classical.decRel gt), ← freq_def] at hpart; omega

/-- Local decidability of `freqBeats r` via `freqBeats_iff`. -/
local instance instDecidableRelFreqBeatsTable (r : ℕ) : DecidableRel (freqBeats r) :=
  fun h₁ h₀ ↦ decidable_of_iff (freq r h₀ < freq r h₁) (freqBeats_iff r h₁ h₀).symm

/-- Conditioning on holding `3X` in short-deck poker (`r = 9`), strictly more than half of the
hands (`715,584` out of `1,322,784`) improve to a higher-ranked hand rather than declaring `3X`
(`607,200`). -/
theorem shortDeck_threeOfAKind_improves_majority :
    2 * showdownFreq 9 .threeOfAKind (freqBeats 9) < freq 9 .threeOfAKind ∧
      ((SevenCardHands 9).filter (fun s ↦ ContainsHand 9 .threeOfAKind s ∧
        ∃ h' : HandType, freqBeats 9 .threeOfAKind h' ∧ ContainsHand 9 h' s)).card = 715584 ∧
      showdownFreq 9 .threeOfAKind (freqBeats 9) < 715584 := by
  have hf3x : freq 9 .threeOfAKind = 1322784 := by
    rw [freq_eq_polyFreq (by omega : 6 ≤ 9)]; decide
  have hs3x : showdownFreq 9 .threeOfAKind (freqBeats 9) = 607200 :=
    (showdownFreq_nine_eq_val .threeOfAKind).1
  have himp := card_improves_eq_freq_sub_showdownFreq 9 .threeOfAKind (freqBeats 9)
  rw [hf3x, hs3x] at himp; refine ⟨by omega, himp, by omega⟩

/-! ### Standard deck (`r = 13`) agreement excluding `HC` and minimality -/

/-- In a standard 52-card deck (`r = 13`), showdown ranking and frequency ranking coincide for
all hand types other than `highCard`, whereas `highCard` outranks both `twoPair` and `onePair`
at showdown. -/
theorem standardDeck_showdown_agrees_except_highCard :
    (∀ h₁ h₀ : HandType, h₁ ≠ .highCard → h₀ ≠ .highCard →
      (showdownBeats 13 (freqBeats 13) h₁ h₀ ↔ freqBeats 13 h₁ h₀)) ∧
    (∀ h₁ h₀ : HandType, h₁ ≠ .highCard → h₀ ≠ .highCard →
      (showdownBeats 13 (canonicalFreqBeats 13) h₁ h₀ ↔ canonicalFreqBeats 13 h₁ h₀)) ∧
    showdownBeats 13 (freqBeats 13) .twoPair .highCard ∧
    showdownBeats 13 (freqBeats 13) .onePair .highCard := by
  have h1 := fun h ↦ (showdownFreq_thirteen_eq_val h).1
  have h2 := fun h ↦ (showdownFreq_thirteen_eq_val h).2
  refine ⟨fun h₁ h₀ hn₁ hn₀ ↦ ?_, fun h₁ h₀ hn₁ hn₀ ↦ ?_, ?_, ?_⟩
  · simp only [showdownBeats_iff, h1, freqBeats_iff_freqBeatsB (by omega : 6 ≤ 13)]
    cases h₁ <;> cases h₀ <;> first | exact absurd rfl hn₁ | exact absurd rfl hn₀ | decide
  · simp only [showdownBeats_iff, h2, canonicalFreqBeats_iff_canFreqBeatsB (by omega : 6 ≤ 13)]
    cases h₁ <;> cases h₀ <;> first | exact absurd rfl hn₁ | exact absurd rfl hn₀ | decide
  · simp only [showdownBeats_iff, h1]; decide
  · simp only [showdownBeats_iff, h1]; decide

private theorem disagree_witness_of {r : ℕ} {sfF sfC : HandType → ℕ}
    {fb cb : HandType → HandType → Bool} {h₁ h₀ : HandType}
    (hsfb : ∀ h, showdownFreq r h (freqBeats r) = sfF h)
    (hscb : ∀ h, showdownFreq r h (canonicalFreqBeats r) = sfC h)
    (hfb : freqBeats r h₁ h₀ ↔ fb h₁ h₀ = true)
    (hcb : canonicalFreqBeats r h₁ h₀ ↔ cb h₁ h₀ = true)
    (hb : ((decide (sfF h₀ < sfF h₁) != fb h₁ h₀) &&
      (decide (sfC h₀ < sfC h₁) != cb h₁ h₀)) = true) :
    ¬ (showdownBeats r (canonicalFreqBeats r) h₁ h₀ ↔ canonicalFreqBeats r h₁ h₀) ∧
    ¬ (showdownBeats r (freqBeats r) h₁ h₀ ↔ freqBeats r h₁ h₀) := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
  refine ⟨?_, ?_⟩
  · rw [showdownBeats_iff, hscb h₀, hscb h₁, hcb]
    exact fun heq ↦ hb.2 (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_iff] using heq))
  · rw [showdownBeats_iff, hsfb h₀, hsfb h₁, hfb]
    exact fun heq ↦ hb.1 (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_iff] using heq))

private def disagreePairBool (r : ℕ) (h₁ h₀ : HandType) : Bool :=
  (decide (polyShowdownFreq r h₀ (freqBeatsB r) < polyShowdownFreq r h₁ (freqBeatsB r)) !=
    freqBeatsB r h₁ h₀) &&
  (decide (polyShowdownFreq r h₀ (canFreqBeatsB r) < polyShowdownFreq r h₁ (canFreqBeatsB r)) !=
    canFreqBeatsB r h₁ h₀)

private theorem disagree_witness_ge_six {r : ℕ} (hr6 : 6 ≤ r) {h₁ h₀ : HandType}
    (hb : disagreePairBool r h₁ h₀ = true) :
    ¬ (showdownBeats r (canonicalFreqBeats r) h₁ h₀ ↔ canonicalFreqBeats r h₁ h₀) ∧
    ¬ (showdownBeats r (freqBeats r) h₁ h₀ ↔ freqBeats r h₁ h₀) :=
  disagree_witness_of
    (fun h ↦ showdownFreq_eq_polyShowdownFreq hr6 h (freqBeats_iff_freqBeatsB hr6))
    (fun h ↦ showdownFreq_eq_polyShowdownFreq hr6 h (canonicalFreqBeats_iff_canFreqBeatsB hr6))
    (freqBeats_iff_freqBeatsB hr6 h₁ h₀) (canonicalFreqBeats_iff_canFreqBeatsB hr6 h₁ h₀) hb

private def freq5B (h : HandType) : ℕ := polyShowdownFreqOf 5 1 0 0 h (fun _ _ ↦ false)
private def freqBeats5B (h₁ h₀ : HandType) : Bool := decide (freq5B h₀ < freq5B h₁)
private def canFreqBeats5B (h₁ h₀ : HandType) : Bool :=
  canonicalBeatsBool (fun a b ↦ decide (freq5B a < freq5B b)) h₁ h₀

private def disagreeFiveBool (h₁ h₀ : HandType) : Bool :=
  (decide (polyShowdownFreqOf 5 1 0 0 h₀ freqBeats5B <
    polyShowdownFreqOf 5 1 0 0 h₁ freqBeats5B) != freqBeats5B h₁ h₀) &&
  (decide (polyShowdownFreqOf 5 1 0 0 h₀ canFreqBeats5B <
    polyShowdownFreqOf 5 1 0 0 h₁ canFreqBeats5B) != canFreqBeats5B h₁ h₀)

private theorem disagree_witness_five {h₁ h₀ : HandType} (hb : disagreeFiveBool h₁ h₀ = true) :
    ¬ (showdownBeats 5 (canonicalFreqBeats 5) h₁ h₀ ↔ canonicalFreqBeats 5 h₁ h₀) ∧
    ¬ (showdownBeats 5 (freqBeats 5) h₁ h₀ ↔ freqBeats 5 h₁ h₀) :=
  have hfb : ∀ a b, freqBeats 5 a b ↔ freqBeats5B a b = true :=
    fun a b ↦ (freqBeats_iff 5 a b).trans (freq_five_lt_iff b a)
  have hcb : ∀ a b, canonicalFreqBeats 5 a b ↔ canFreqBeats5B a b = true :=
    canonicalFreqBeats_iff_bool freq_five_lt_iff
  disagree_witness_of (fun h ↦ showdownFreq_five_eq h hfb) (fun h ↦ showdownFreq_five_eq h hcb)
    (hfb h₁ h₀) (hcb h₁ h₀) hb

/-- Minimality of `r = 13`: for every `5 ≤ r < 13`, frequency ranking and showdown ranking
disagree on at least one pair of non-`highCard` hand types (for both `canonicalFreqBeats r`
and `freqBeats r`). -/
theorem standardDeck_min_agree_except_highCard (r : ℕ) (hr5 : 5 ≤ r) (hr13 : r < 13) :
    (∃ h₁ h₀ : HandType, h₁ ≠ .highCard ∧ h₀ ≠ .highCard ∧
      ¬ (showdownBeats r (canonicalFreqBeats r) h₁ h₀ ↔ canonicalFreqBeats r h₁ h₀)) ∧
    (∃ h₁ h₀ : HandType, h₁ ≠ .highCard ∧ h₀ ≠ .highCard ∧
      ¬ (showdownBeats r (freqBeats r) h₁ h₀ ↔ freqBeats r h₁ h₀)) := by
  have pack : ∀ {h₁ h₀ : HandType}, h₁ ≠ .highCard → h₀ ≠ .highCard →
      (¬ (showdownBeats r (canonicalFreqBeats r) h₁ h₀ ↔ canonicalFreqBeats r h₁ h₀) ∧
       ¬ (showdownBeats r (freqBeats r) h₁ h₀ ↔ freqBeats r h₁ h₀)) →
      (∃ a b, a ≠ .highCard ∧ b ≠ .highCard ∧
        ¬ (showdownBeats r (canonicalFreqBeats r) a b ↔ canonicalFreqBeats r a b)) ∧
      (∃ a b, a ≠ .highCard ∧ b ≠ .highCard ∧
        ¬ (showdownBeats r (freqBeats r) a b ↔ freqBeats r a b)) :=
    fun hn₁ hn₀ ⟨hc, hf⟩ ↦ ⟨⟨_, _, hn₁, hn₀, hc⟩, ⟨_, _, hn₁, hn₀, hf⟩⟩
  rcases (by omega : r = 5 ∨ (6 ≤ r ∧ r ≤ 9) ∨ (10 ≤ r ∧ r ≤ 12)) with
      rfl | ⟨hr6, _⟩ | ⟨hr10, _⟩
  · exact pack (by decide) (by decide) (@disagree_witness_five .onePair .twoPair (by decide))
  · have hcheck : ∀ k ∈ Finset.Ico 6 10, disagreePairBool k .onePair .twoPair = true := by
      decide
    exact pack (by decide) (by decide)
      (disagree_witness_ge_six hr6 (hcheck r (Finset.mem_Ico.mpr ⟨hr6, by omega⟩)))
  · have hcheck :
        ∀ k ∈ Finset.Ico 10 13, disagreePairBool k .threeOfAKind .straight = true := by
      decide
    exact pack (by decide) (by decide)
      (disagree_witness_ge_six (by omega) (hcheck r (Finset.mem_Ico.mpr ⟨hr10, by omega⟩)))

/-- `IsLeast` formulation of the minimality of `r = 13` among decks with `r ≥ 5` for agreement
between showdown ranking and frequency ranking on all non-`highCard` hand types. -/
theorem standardDeck_min_agree_except_highCard_isLeast :
    IsLeast
      {r : ℕ | 5 ≤ r ∧ ∀ h₁ h₀ : HandType, h₁ ≠ .highCard → h₀ ≠ .highCard →
        (showdownBeats r (canonicalFreqBeats r) h₁ h₀ ↔ canonicalFreqBeats r h₁ h₀)}
      13 ∧
    IsLeast
      {r : ℕ | 5 ≤ r ∧ ∀ h₁ h₀ : HandType, h₁ ≠ .highCard → h₀ ≠ .highCard →
        (showdownBeats r (freqBeats r) h₁ h₀ ↔ freqBeats r h₁ h₀)}
      13 := by
  refine ⟨⟨⟨by omega, standardDeck_showdown_agrees_except_highCard.2.1⟩, fun r ⟨hr5, h⟩ ↦ ?_⟩,
    ⟨⟨by omega, standardDeck_showdown_agrees_except_highCard.1⟩, fun r ⟨hr5, h⟩ ↦ ?_⟩⟩
  · by_contra hlt
    obtain ⟨⟨h₁, h₀, hn₁, hn₀, hneq⟩, _⟩ :=
      standardDeck_min_agree_except_highCard r hr5 (by omega)
    exact hneq (h h₁ h₀ hn₁ hn₀)
  · by_contra hlt
    obtain ⟨_, ⟨h₁, h₀, hn₁, hn₀, hneq⟩⟩ :=
      standardDeck_min_agree_except_highCard r hr5 (by omega)
    exact hneq (h h₁ h₀ hn₁ hn₀)

/-! ### Full agreement at `r = 23` and minimality -/

private def tableVal23 : HandType → ℕ
  | .straightFlush => 292744 | .fourOfAKind => 2523928 | .fullHouse => 41908944
  | .straight => 57684088 | .threeOfAKind => 172180480 | .flush => 339850664
  | .twoPair => 793308600 | .onePair => 3585597840 | .highCard => 3767206800

private theorem showdownFreq_twentythree_eq_val (h : HandType) :
    showdownFreq 23 h (freqBeats 23) = tableVal23 h ∧
      showdownFreq 23 h (canonicalFreqBeats 23) = tableVal23 h :=
  showdownFreq_eq_table (by omega : 6 ≤ 23) tableVal23 (fun h ↦ by cases h <;> decide)
    (fun h ↦ by cases h <;> decide) h

/-- At `r = 23` (a 92-card deck), showdown ranking and frequency ranking coincide for all hand
types including `highCard`. -/
theorem ranks_23_showdown_agrees :
    (∀ h₁ h₀ : HandType, showdownBeats 23 (freqBeats 23) h₁ h₀ ↔ freqBeats 23 h₁ h₀) ∧
    (∀ h₁ h₀ : HandType,
      showdownBeats 23 (canonicalFreqBeats 23) h₁ h₀ ↔ canonicalFreqBeats 23 h₁ h₀) := by
  have h1 := fun h ↦ (showdownFreq_twentythree_eq_val h).1
  have h2 := fun h ↦ (showdownFreq_twentythree_eq_val h).2
  refine ⟨fun h₁ h₀ ↦ ?_, fun h₁ h₀ ↦ ?_⟩
  · simp only [showdownBeats_iff, h1, freqBeats_iff_freqBeatsB (by omega : 6 ≤ 23)]
    cases h₁ <;> cases h₀ <;> decide
  · simp only [showdownBeats_iff, h2, canonicalFreqBeats_iff_canFreqBeatsB (by omega : 6 ≤ 23)]
    cases h₁ <;> cases h₀ <;> decide

/-- Minimality of `r = 23`: for every `5 ≤ r < 23`, the full showdown ranking differs from the
frequency ranking (for both `canonicalFreqBeats r` and `freqBeats r`). -/
theorem ranks_23_min_agree (r : ℕ) (hr5 : 5 ≤ r) (hr23 : r < 23) :
    showdownBeats r (canonicalFreqBeats r) ≠ canonicalFreqBeats r ∧
      showdownBeats r (freqBeats r) ≠ freqBeats r := by
  have to_ne : ∀ {h₁ h₀ : HandType},
      (¬ (showdownBeats r (canonicalFreqBeats r) h₁ h₀ ↔ canonicalFreqBeats r h₁ h₀) ∧
       ¬ (showdownBeats r (freqBeats r) h₁ h₀ ↔ freqBeats r h₁ h₀)) →
      showdownBeats r (canonicalFreqBeats r) ≠ canonicalFreqBeats r ∧
        showdownBeats r (freqBeats r) ≠ freqBeats r :=
    fun {h₁ h₀} ⟨hc, hf⟩ ↦ ⟨fun heq ↦ hc (by rw [heq]), fun heq ↦ hf (by rw [heq])⟩
  rcases (by omega : r = 5 ∨ r = 6 ∨ (7 ≤ r ∧ r ≤ 22)) with rfl | rfl | ⟨hr7, _⟩
  · exact to_ne (@disagree_witness_five .highCard .twoPair (by decide))
  · exact to_ne (@disagree_witness_ge_six 6 (by omega) .highCard .twoPair (by decide))
  · have hcheck : ∀ k ∈ Finset.Ico 7 23, disagreePairBool k .highCard .onePair = true := by
      decide
    exact to_ne
      (disagree_witness_ge_six (by omega) (hcheck r (Finset.mem_Ico.mpr ⟨hr7, by omega⟩)))

/-- `IsLeast` formulation of the minimality of `r = 23` among decks with `r ≥ 5` for full
agreement between showdown ranking and frequency ranking across all 9 hand types. -/
theorem ranks_23_min_agree_isLeast :
    IsLeast
      {r : ℕ | 5 ≤ r ∧ showdownBeats r (canonicalFreqBeats r) = canonicalFreqBeats r} 23 ∧
    IsLeast {r : ℕ | 5 ≤ r ∧ showdownBeats r (freqBeats r) = freqBeats r} 23 := by
  refine ⟨⟨⟨by omega, ?_⟩, fun r ⟨hr5, heq⟩ ↦ ?_⟩, ⟨⟨by omega, ?_⟩, fun r ⟨hr5, heq⟩ ↦ ?_⟩⟩
  · funext h₁ h₀
    exact propext (ranks_23_showdown_agrees.2 h₁ h₀)
  · by_contra hlt
    exact (ranks_23_min_agree r hr5 (by omega)).1 heq
  · funext h₁ h₀
    exact propext (ranks_23_showdown_agrees.1 h₁ h₀)
  · by_contra hlt
    exact (ranks_23_min_agree r hr5 (by omega)).2 heq

end

end Papers.arxiv_2511_06145
