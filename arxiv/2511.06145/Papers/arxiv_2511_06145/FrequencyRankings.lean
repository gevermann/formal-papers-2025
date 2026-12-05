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

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2511_06145.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2511_06145.ExactFormulas
import Papers.arxiv_2511_06145.FlushCounting
import Papers.arxiv_2511_06145.ProfileCounting
import Papers.arxiv_2511_06145.StraightCounting

/-!
# Frequency Rankings Across All Deck Sizes (`r ≥ 5`), Special Decks, and Facts 1--3

Complete classification under standard Lean axioms of the seven-card inclusive frequency ranking
of all nine `HandType`s across all 10 regimes of `r ≥ 5` (Figure 1), together with exact `r = 5`
and `r = 6` frequencies, short-deck (`r = 9`) and standard-deck (`r = 13`) rankings, and sharp
iff threshold characterizations for Facts 1--3.

## Main declarations

- `Papers.arxiv_2511_06145.StrictFreqChain`, `Papers.arxiv_2511_06145.canonicalFreqBeats_iff`:
  strict frequency chain predicate and `freqBeats`/`canonicalFreqBeats` ordering API.
- `Papers.arxiv_2511_06145.freq_five_eq`, `Papers.arxiv_2511_06145.freq_six_eq`,
  `Papers.arxiv_2511_06145.freq_impossible_of_lt_five`,
  `Papers.arxiv_2511_06145.freq_straightFlush_le_of_ge_five`: exact frequencies at `r = 5, 6`,
  impossibility of `ST`/`FL`/`SF` for `r < 5`, and `SF` minimality for `r ≥ 5`.
- `Papers.arxiv_2511_06145.erratum_highCard_lowest_counterexample`,
  `Papers.arxiv_2511_06145.freqBeats_highCard_iff`: Section 3 `HC` tie erratum at `r = 5, 6`.
- `Papers.arxiv_2511_06145.freqRanking_five` .. `Papers.arxiv_2511_06145.freqRanking_ge_761`,
  `Papers.arxiv_2511_06145.freqRanking_all`: exact strict frequency rankings for all 10
  regimes of Figure 1 and unified classification for `r ≥ 5`.
- `Papers.arxiv_2511_06145.shortDeck_freqRanking`,
  `Papers.arxiv_2511_06145.standardDeck_freqRanking`,
  `Papers.arxiv_2511_06145.deck_card_count_13`,
  `Papers.arxiv_2511_06145.deck_card_count_761`,
  `Papers.arxiv_2511_06145.fact1_flush_below_onePair_iff`,
  `Papers.arxiv_2511_06145.fact1_min_flush_below_onePair`,
  `Papers.arxiv_2511_06145.fact2_straight_rarest_nonSF_iff`,
  `Papers.arxiv_2511_06145.fact2_min_straight_rarest_nonSF`,
  `Papers.arxiv_2511_06145.fact3_frequency_ranking_stable`,
  `Papers.arxiv_2511_06145.fact3_min_stable_threshold`,
  `Papers.arxiv_2511_06145.fact3_min_stable_threshold_canonical`: special decks and Facts 1--3.

## Source correspondence

- `poker_arxiv.tex` (`arXiv:2511.06145v1`), Section 1 and
  Section 3 (Figure 1, Facts 1--3).

## Formalization Notes

- Section 3, p. 2 (`poker_arxiv.tex:74`) states that `HC` is always the lowest-ranking hand type
  and only notes the `r = 5` `FL = SF` tie; at `r = 5` and `r = 6`, every 7-card hand from
  `4r ≤ 24` cards has at least one pair (`7 > r`), so `freq r .onePair = freq r .highCard`
  (`77520` at `r = 5`, `346104` at `r = 6`) and `¬ freqBeats r .highCard .onePair`. Strict
  dominance holds iff `7 ≤ r` (`freqBeats_highCard_iff`, `canonicalFreqBeats_eq_freqBeats_iff`).
-/

namespace Papers.arxiv_2511_06145

public section

/-! ### Ordering helper API for `StrictFreqChain`, `freqBeats`, and `canonicalFreqBeats` -/

/-- `StrictFreqChain r L` holds when consecutive hand types in `L` have strictly increasing
seven-card frequency (`freq r h₀ < freq r h₁`, i.e. `freqBeats r h₁ h₀`). -/
def StrictFreqChain (r : ℕ) : List HandType → Prop
  | [] => True
  | [_] => True
  | h₀ :: h₁ :: rest => freq r h₀ < freq r h₁ ∧ StrictFreqChain r (h₁ :: rest)

@[simp] theorem strictFreqChain_nil (r : ℕ) : StrictFreqChain r [] ↔ True := Iff.rfl
@[simp] theorem strictFreqChain_singleton (r : ℕ) (h : HandType) :
    StrictFreqChain r [h] ↔ True := Iff.rfl
@[simp] theorem strictFreqChain_cons_cons (r : ℕ) (h₀ h₁ : HandType) (rest : List HandType) :
    StrictFreqChain r (h₀ :: h₁ :: rest) ↔
      freq r h₀ < freq r h₁ ∧ StrictFreqChain r (h₁ :: rest) := Iff.rfl

/-- Any `StrictFreqChain` is pairwise strictly increasing in `freq r`. -/
theorem strictFreqChain_pairwise {r : ℕ} {L : List HandType} (hc : StrictFreqChain r L) :
    L.Pairwise (fun h₀ h₁ ↦ freq r h₀ < freq r h₁) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons h₀ tail ih =>
      cases tail with
      | nil => exact List.pairwise_singleton _ _
      | cons h₁ rest =>
          rw [strictFreqChain_cons_cons] at hc
          have hp := ih hc.2
          refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hp⟩
          rcases List.mem_cons.mp hx with rfl | hxrest
          · exact hc.1
          · exact hc.1.trans ((List.pairwise_cons.mp hp).1 x hxrest)

/-- Any `StrictFreqChain` has no duplicate hand types. -/
theorem strictFreqChain_nodup {r : ℕ} {L : List HandType} (hc : StrictFreqChain r L) :
    L.Nodup :=
  (strictFreqChain_pairwise hc).imp fun {a b} hlt (heq : a = b) ↦ Nat.lt_irrefl _ (heq ▸ hlt)

/-- Index-order characterization of `freqBeats` for a `StrictFreqChain` modulo a representative
map `rep` preserving `freq r`. -/
theorem freqBeats_iff_idxOf_lt_of_rep {r : ℕ} {L : List HandType}
    (hc : StrictFreqChain r L) (rep : HandType → HandType)
    (hrep_eq : ∀ h : HandType, freq r (rep h) = freq r h)
    (hrep_mem : ∀ h : HandType, rep h ∈ L) (h₁ h₀ : HandType) :
    freqBeats r h₁ h₀ ↔ L.idxOf (rep h₀) < L.idxOf (rep h₁) := by
  rw [freqBeats_iff, ← hrep_eq h₀, ← hrep_eq h₁]
  have hp := List.pairwise_iff_getElem.mp (strictFreqChain_pairwise hc)
  have hi₀ : L.idxOf (rep h₀) < L.length := List.idxOf_lt_length_iff.mpr (hrep_mem h₀)
  have hi₁ : L.idxOf (rep h₁) < L.length := List.idxOf_lt_length_iff.mpr (hrep_mem h₁)
  have hg₀ : L[L.idxOf (rep h₀)] = rep h₀ := List.getElem_idxOf hi₀
  have hg₁ : L[L.idxOf (rep h₁)] = rep h₁ := List.getElem_idxOf hi₁
  constructor
  · intro hlt
    rcases Nat.lt_trichotomy (L.idxOf (rep h₀)) (L.idxOf (rep h₁)) with h | h | h
    · exact h
    · have hget : (L[L.idxOf (rep h₀)]? : Option HandType) = L[L.idxOf (rep h₁)]? := by rw [h]
      rw [List.getElem?_eq_getElem hi₀, List.getElem?_eq_getElem hi₁, hg₀, hg₁,
        Option.some.injEq] at hget
      exact absurd (hget ▸ hlt) (Nat.lt_irrefl _)
    · have hgt : freq r (rep h₁) < freq r (rep h₀) := by
        simpa only [hg₀, hg₁] using hp _ _ hi₁ hi₀ h
      exact absurd hlt (Nat.not_lt.mpr hgt.le)
  · intro hij
    simpa only [hg₀, hg₁] using hp _ _ hi₀ hi₁ hij

/-- Complete characterization of `freqBeats r` from a strict chain covering all `HandType`s. -/
theorem freqBeats_iff_idxOf_lt_of_chain {r : ℕ} {L : List HandType}
    (hc : StrictFreqChain r L) (hmem : ∀ h : HandType, h ∈ L) (h₁ h₀ : HandType) :
    freqBeats r h₁ h₀ ↔ L.idxOf h₀ < L.idxOf h₁ :=
  freqBeats_iff_idxOf_lt_of_rep hc id (fun _ ↦ rfl) hmem h₁ h₀

/-- Case characterization of `canonicalFreqBeats` avoiding cross-file unfolding. -/
theorem canonicalFreqBeats_iff (r : ℕ) (h₁ h₀ : HandType) :
    canonicalFreqBeats r h₁ h₀ ↔
      if h₁ = .highCard then h₀ ≠ .highCard
      else if h₀ = .highCard then False
      else if h₀ = .straightFlush then h₁ ≠ .straightFlush
      else if h₁ = .straightFlush then False
      else freq r h₀ < freq r h₁ := by
  cases h₁ <;> cases h₀ <;> rfl

/-- `highCard` is strictly below every other hand type under `canonicalFreqBeats`. -/
theorem canonicalFreqBeats_highCard_left (r : ℕ) (h₀ : HandType) :
    canonicalFreqBeats r .highCard h₀ ↔ h₀ ≠ .highCard := by
  rw [canonicalFreqBeats_iff]; simp

/-- No hand type ranks strictly below `highCard` under `canonicalFreqBeats`. -/
theorem not_canonicalFreqBeats_highCard_right (r : ℕ) (h₁ : HandType) :
    ¬ canonicalFreqBeats r h₁ .highCard := by
  rw [canonicalFreqBeats_iff]; split_ifs <;> simp_all

/-- Every non-`straightFlush` hand ranks below `straightFlush` under `canonicalFreqBeats`. -/
theorem canonicalFreqBeats_straightFlush_right (r : ℕ) {h₁ : HandType} (hne : h₁ ≠ .highCard) :
    canonicalFreqBeats r h₁ .straightFlush ↔ h₁ ≠ .straightFlush := by
  rw [canonicalFreqBeats_iff]; split_ifs <;> simp_all

/-- `straightFlush` never ranks below any hand type under `canonicalFreqBeats`. -/
theorem not_canonicalFreqBeats_straightFlush_left (r : ℕ) (h₀ : HandType) :
    ¬ canonicalFreqBeats r .straightFlush h₀ := by
  rw [canonicalFreqBeats_iff]; split_ifs <;> simp_all

/-- Outside `highCard` and `straightFlush`, `canonicalFreqBeats` agrees with `freqBeats`. -/
theorem canonicalFreqBeats_of_ne (r : ℕ) {h₁ h₀ : HandType}
    (h1h : h₁ ≠ .highCard) (h0h : h₀ ≠ .highCard)
    (h1s : h₁ ≠ .straightFlush) (h0s : h₀ ≠ .straightFlush) :
    canonicalFreqBeats r h₁ h₀ ↔ freqBeats r h₁ h₀ := by
  rw [canonicalFreqBeats_iff, freqBeats_iff]; split_ifs <;> simp_all

/-- `canonicalFreqBeats r` equals `freqBeats r` whenever `highCard` has strictly largest
frequency and `straightFlush` has strictly smallest frequency. -/
theorem canonicalFreqBeats_eq_freqBeats_of_ends {r : ℕ}
    (hlow : ∀ h : HandType, h ≠ .highCard → freq r h < freq r .highCard)
    (hhigh : ∀ h : HandType, h ≠ .straightFlush → freq r .straightFlush < freq r h) :
    canonicalFreqBeats r = freqBeats r := by
  funext h₁ h₀; apply propext
  rw [canonicalFreqBeats_iff, freqBeats_iff]
  split_ifs with h1h h0h h0s h1s
  · subst h1h; exact ⟨fun hne ↦ hlow h₀ hne, fun hlt heq ↦ Nat.lt_irrefl _ (heq ▸ hlt)⟩
  · subst h0h; exact ⟨False.elim, fun hlt ↦ Nat.lt_asymm (hlow h₁ h1h) hlt⟩
  · subst h0s; exact ⟨fun hne ↦ hhigh h₁ hne, fun hlt heq ↦ Nat.lt_irrefl _ (heq ▸ hlt)⟩
  · subst h1s; exact ⟨False.elim, fun hlt ↦ Nat.lt_asymm (hhigh h₀ h0s) hlt⟩
  · rfl

/-! ### Exact seven-card frequencies at `r = 5` and `r = 6` -/

/-- Exact seven-card inclusive frequencies for all nine hand types in a 5-rank (`20`-card)
deck. -/
theorem freq_five_eq (h : HandType) :
    freq 5 h = match h with
      | .straightFlush => 420 | .flush => 420 | .fourOfAKind => 2800
      | .straight => 28160 | .fullHouse => 30800 | .threeOfAKind => 37200
      | .twoPair => 72400 | .onePair => 77520 | .highCard => 77520 := by
  cases h <;> dsimp only
  · have hp := freq_highCard_poly 5; norm_num at hp; omega
  · have hp := freq_onePair_poly 5; norm_num at hp; omega
  · have hp := freq_twoPair_poly 5; norm_num at hp; omega
  · have hp := freq_threeOfAKind_poly 5; norm_num at hp; omega
  · rw [freq_straight_shapes, card_straightRankSubsets_five_eq_one,
      card_straightRankSubsets_six_at_five, card_straightRankSubsets_seven_at_five]
  · exact freq_five_flush_eq_straightFlush.2
  · have hp := freq_fullHouse_poly 5; norm_num at hp; omega
  · have hp := freq_fourOfAKind_poly 5; norm_num at hp; omega
  · have h5 := freq_five_flush_eq_straightFlush; omega

/-- Exact seven-card inclusive frequencies for all nine hand types in a 6-rank (`24`-card)
deck. -/
theorem freq_six_eq (h : HandType) :
    freq 6 h = match h with
      | .straightFlush => 1908 | .flush => 3744 | .fourOfAKind => 6840
      | .fullHouse => 84600 | .threeOfAKind => 119160 | .straight => 121344
      | .twoPair => 278520 | .onePair => 346104 | .highCard => 346104 := by
  cases h <;> dsimp only
  · have hp := freq_highCard_poly 6; norm_num at hp; omega
  · have hp := freq_onePair_poly 6; norm_num at hp; omega
  · have hp := freq_twoPair_poly 6; norm_num at hp; omega
  · have hp := freq_threeOfAKind_poly 6; norm_num at hp; omega
  · have hp := freq_straight_poly (by decide : 6 ≤ 6); norm_num at hp; omega
  · have hp := freq_flush_poly 6; norm_num at hp; omega
  · have hp := freq_fullHouse_poly 6; norm_num at hp; omega
  · have hp := freq_fourOfAKind_poly 6; norm_num at hp; omega
  · have hp := freq_straightFlush_poly (by decide : 6 ≤ 6); norm_num at hp; omega

/-- For `r < 5`, seven-card hands cannot contain straights, flushes, or straight flushes, so
their inclusive frequencies vanish. -/
theorem freq_impossible_of_lt_five {r : ℕ} (hr : r < 5) :
    freq r .straight = 0 ∧ freq r .flush = 0 ∧ freq r .straightFlush = 0 := by
  have hst : ∀ s : Finset (Card r), ¬ ContainsHand r .straight s := by
    intro s hs
    rw [containsHand_straight_iff] at hs
    rcases hs with ⟨R, hR, _⟩
    rw [isStraightRanks_iff] at hR
    rcases hR with ⟨a, ha, _⟩ | ⟨hr5, _⟩ <;> omega
  have hfl : ∀ s : Finset (Card r), ¬ ContainsHand r .flush s := by
    intro s hs
    have h5 : 5 ≤ (s.image Card.rank).card := card_image_rank_ge_five_of_flush hs
    have hle : (s.image Card.rank).card ≤ r := by
      calc
        (s.image Card.rank).card ≤ (Finset.univ : Finset (Fin r)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (Fin r) := Finset.card_univ
        _ = r := Fintype.card_fin r
    omega
  have hsf : ∀ s : Finset (Card r), ¬ ContainsHand r .straightFlush s :=
    fun s hs ↦ hfl s (containsHand_straightFlush_implies_flush hs)
  have hzero : ∀ {h : HandType}, (∀ s : Finset (Card r), ¬ ContainsHand r h s) →
      freq r h = 0 := by
    intro h hnot
    have hemp : (SevenCardHands r).filter (ContainsHand r h) = ∅ := by
      ext s
      simp [hnot s]
    rw [freq_def, hemp, Finset.card_empty]
  exact ⟨hzero hst, hzero hfl, hzero hsf⟩

/-! ### Global and Bernstein polynomial difference positivity lemmas -/

private theorem pos_of_const_mul_pos {c x : ℤ} (hc : 0 < c) (h : 0 < c * x) : 0 < x :=
  (mul_pos_iff_of_pos_left hc).mp h

private theorem freq_fullHouse_lt_threeOfAKind_ge_five {r : ℕ} (hr : 5 ≤ r) :
    freq r .fullHouse < freq r .threeOfAKind := by
  set t : ℤ := (r : ℤ) - 5; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 5 := by omega
  have hid : 5040 * (freq r .threeOfAKind : ℤ) - 5040 * (freq r .fullHouse : ℤ) =
      53760 * (600 + 1250 * t + 971 * t ^ 2 + 354 * t ^ 3 + 61 * t ^ 4 + 4 * t ^ 5) := by
    rw [freq_threeOfAKind_poly, freq_fullHouse_poly, hr_eq]; ring
  have hpos : 0 < 53760 * (600 + 1250 * t + 971 * t ^ 2 + 354 * t ^ 3 +
      61 * t ^ 4 + 4 * t ^ 5) := by positivity
  omega

private theorem freq_threeOfAKind_lt_twoPair_ge_five {r : ℕ} (hr : 5 ≤ r) :
    freq r .threeOfAKind < freq r .twoPair := by
  set t : ℤ := (r : ℤ) - 5; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 5 := by omega
  have hid : 5040 * (freq r .twoPair : ℤ) - 5040 * (freq r .threeOfAKind : ℤ) =
      26880 * (6600 + 11830 * t + 8217 * t ^ 2 + 2758 * t ^ 3 +
        447 * t ^ 4 + 28 * t ^ 5) := by
    rw [freq_twoPair_poly, freq_threeOfAKind_poly, hr_eq]; ring
  have hpos : 0 < 26880 * (6600 + 11830 * t + 8217 * t ^ 2 + 2758 * t ^ 3 +
      447 * t ^ 4 + 28 * t ^ 5) := by positivity
  omega

private theorem freq_fourOfAKind_lt_fullHouse_ge_five {r : ℕ} (hr : 5 ≤ r) :
    freq r .fourOfAKind < freq r .fullHouse := by
  set t : ℤ := (r : ℤ) - 5; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 5 := by omega
  have hid : 5040 * (freq r .fullHouse : ℤ) - 5040 * (freq r .fourOfAKind : ℤ) =
      13440 * (10500 + 12305 * t + 5296 * t ^ 2 + 991 * t ^ 3 + 68 * t ^ 4) := by
    rw [freq_fullHouse_poly, freq_fourOfAKind_poly, hr_eq]; ring
  have hpos : 0 < 13440 * (10500 + 12305 * t + 5296 * t ^ 2 +
      991 * t ^ 3 + 68 * t ^ 4) := by positivity
  omega

private theorem freq_straightFlush_lt_flush_ge_six {r : ℕ} (hr : 6 ≤ r) :
    freq r .straightFlush < freq r .flush := by
  set t : ℤ := (r : ℤ) - 6; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 6 := by omega
  have hid : 5040 * (freq r .flush : ℤ) - 5040 * (freq r .straightFlush : ℤ) =
      4 * (2313360 + 6684768 * t + 5934852 * t ^ 2 + 2560264 * t ^ 3 + 618135 * t ^ 4 +
        86317 * t ^ 5 + 6573 * t ^ 6 + 211 * t ^ 7) := by
    rw [freq_flush_poly, freq_straightFlush_poly hr, hr_eq]; ring
  have hpos : 0 < 4 * (2313360 + 6684768 * t + 5934852 * t ^ 2 + 2560264 * t ^ 3 +
      618135 * t ^ 4 + 86317 * t ^ 5 + 6573 * t ^ 6 + 211 * t ^ 7) := by positivity
  omega

private theorem freq_straightFlush_lt_fourOfAKind_ge_six {r : ℕ} (hr : 6 ≤ r) :
    freq r .straightFlush < freq r .fourOfAKind := by
  set t : ℤ := (r : ℤ) - 6; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 6 := by omega
  have hid : 5040 * (freq r .fourOfAKind : ℤ) - 5040 * (freq r .straightFlush : ℤ) =
      6720 * (3699 + 3000 * t + 943 * t ^ 2 + 138 * t ^ 3 + 8 * t ^ 4) := by
    rw [freq_fourOfAKind_poly, freq_straightFlush_poly hr, hr_eq]; ring
  have hpos : 0 < 6720 * (3699 + 3000 * t + 943 * t ^ 2 + 138 * t ^ 3 + 8 * t ^ 4) := by
    positivity
  omega

private theorem freq_straightFlush_lt_straight_ge_six {r : ℕ} (hr : 6 ≤ r) :
    freq r .straightFlush < freq r .straight := by
  set t : ℤ := (r : ℤ) - 6; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 6 := by omega
  have hid : 5040 * (freq r .straight : ℤ) - 5040 * (freq r .straightFlush : ℤ) =
      20160 * (29859 + 32273 * t + 13218 * t ^ 2 + 2040 * t ^ 3) := by
    rw [freq_straight_poly hr, freq_straightFlush_poly hr, hr_eq]; ring
  have hpos : 0 < 20160 * (29859 + 32273 * t + 13218 * t ^ 2 + 2040 * t ^ 3) := by positivity
  omega

private theorem freq_twoPair_lt_onePair_ge_six {r : ℕ} (hr : 6 ≤ r) :
    freq r .twoPair < freq r .onePair := by
  set t : ℤ := (r : ℤ) - 6; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 6 := by omega
  have hid : 5040 * (freq r .onePair : ℤ) - 5040 * (freq r .twoPair : ℤ) =
      43008 * (7920 + 15804 * t + 12644 * t ^ 2 + 5185 * t ^ 3 +
        1150 * t ^ 4 + 131 * t ^ 5 + 6 * t ^ 6) := by
    rw [freq_onePair_poly, freq_twoPair_poly, hr_eq]; ring
  have hpos : 0 < 43008 * (7920 + 15804 * t + 12644 * t ^ 2 + 5185 * t ^ 3 +
      1150 * t ^ 4 + 131 * t ^ 5 + 6 * t ^ 6) := by positivity
  omega

private theorem freq_flush_lt_highCard_ge_six {r : ℕ} (hr : 6 ≤ r) :
    freq r .flush < freq r .highCard := by
  set t : ℤ := (r : ℤ) - 6; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 6 := by omega
  have hid : 5040 * (freq r .highCard : ℤ) - 5040 * (freq r .flush : ℤ) =
      420 * (4108320 + 5507424 * t + 3156972 * t ^ 2 + 1003064 * t ^ 3 +
        190785 * t ^ 4 + 21723 * t ^ 5 + 1371 * t ^ 6 + 37 * t ^ 7) := by
    rw [freq_highCard_poly, freq_flush_poly, hr_eq]; ring
  have hpos : 0 < 420 * (4108320 + 5507424 * t + 3156972 * t ^ 2 + 1003064 * t ^ 3 +
      190785 * t ^ 4 + 21723 * t ^ 5 + 1371 * t ^ 6 + 37 * t ^ 7) := by positivity
  omega

private theorem freq_onePair_lt_highCard_ge_seven {r : ℕ} (hr : 7 ≤ r) :
    freq r .onePair < freq r .highCard := by
  set t : ℤ := (r : ℤ) - 7; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 7 := by omega
  have hid : 5040 * (freq r .highCard : ℤ) - 5040 * (freq r .onePair : ℤ) =
      16384 * (5040 + 13068 * t + 13132 * t ^ 2 + 6769 * t ^ 3 + 1960 * t ^ 4 +
        322 * t ^ 5 + 28 * t ^ 6 + t ^ 7) := by
    rw [freq_highCard_poly, freq_onePair_poly, hr_eq]; ring
  have hpos : 0 < 16384 * (5040 + 13068 * t + 13132 * t ^ 2 + 6769 * t ^ 3 + 1960 * t ^ 4 +
      322 * t ^ 5 + 28 * t ^ 6 + t ^ 7) := by positivity
  omega

private theorem freq_straight_lt_highCard_ge_seven {r : ℕ} (hr : 7 ≤ r) :
    freq r .straight < freq r .highCard := by
  set t : ℤ := (r : ℤ) - 7; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 7 := by omega
  have hid : 5040 * (freq r .highCard : ℤ) - 5040 * (freq r .straight : ℤ) =
      64 * (68567310 + 84504759 * t + 44594935 * t ^ 2 + 12939304 * t ^ 3 +
        2180500 * t ^ 4 + 209776 * t ^ 5 + 11200 * t ^ 6 + 256 * t ^ 7) := by
    rw [freq_highCard_poly, freq_straight_poly (by omega), hr_eq]; ring
  have hpos : 0 < 64 * (68567310 + 84504759 * t + 44594935 * t ^ 2 + 12939304 * t ^ 3 +
      2180500 * t ^ 4 + 209776 * t ^ 5 + 11200 * t ^ 6 + 256 * t ^ 7) := by positivity
  omega

private theorem freq_straight_lt_fullHouse_ge_36 {r : ℕ} (hr : 36 ≤ r) :
    freq r .straight < freq r .fullHouse := by
  set t : ℤ := (r : ℤ) - 36; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 36 := by omega
  have hid : 5040 * (freq r .fullHouse : ℤ) - 5040 * (freq r .straight : ℤ) =
      60480 * (314788 + 544205 * t + 49467 * t ^ 2 + 1536 * t ^ 3 + 16 * t ^ 4) := by
    rw [freq_fullHouse_poly, freq_straight_poly (by omega), hr_eq]; ring
  have hpos : 0 < 60480 * (314788 + 544205 * t + 49467 * t ^ 2 +
      1536 * t ^ 3 + 16 * t ^ 4) := by positivity
  omega

private theorem freq_twoPair_lt_flush_ge_36 {r : ℕ} (hr : 36 ≤ r) :
    freq r .twoPair < freq r .flush := by
  set t : ℤ := (r : ℤ) - 36; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 36 := by omega
  have hid : 5040 * (freq r .flush : ℤ) - 5040 * (freq r .twoPair : ℤ) =
      4 * (512066681280 + 774331439328 * t + 116323117932 * t ^ 2 + 7529074504 * t ^ 3 +
        260132985 * t ^ 4 + 5015437 * t ^ 5 + 50883 * t ^ 6 + 211 * t ^ 7) := by
    rw [freq_flush_poly, freq_twoPair_poly, hr_eq]; ring
  have hpos : 0 < 4 * (512066681280 + 774331439328 * t + 116323117932 * t ^ 2 +
      7529074504 * t ^ 3 + 260132985 * t ^ 4 + 5015437 * t ^ 5 +
      50883 * t ^ 6 + 211 * t ^ 7) := by positivity
  omega

private theorem freq_onePair_lt_flush_ge_307 {r : ℕ} (hr : 307 ≤ r) :
    freq r .onePair < freq r .flush := by
  set t : ℤ := (r : ℤ) - 307; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 307 := by omega
  have hid : 5040 * (freq r .flush : ℤ) - 5040 * (freq r .onePair : ℤ) =
      4 * (136892899268264160 + 173444610490327728 * t + 3378174970657942 * t ^ 2 +
        27581405282179 * t ^ 3 + 120284618860 * t ^ 4 + 295251082 * t ^ 5 +
        386638 * t ^ 6 + 211 * t ^ 7) := by
    rw [freq_flush_poly, freq_onePair_poly, hr_eq]; ring
  have hpos : 0 < 4 * (136892899268264160 + 173444610490327728 * t +
      3378174970657942 * t ^ 2 + 27581405282179 * t ^ 3 + 120284618860 * t ^ 4 +
      295251082 * t ^ 5 + 386638 * t ^ 6 + 211 * t ^ 7) := by positivity
  omega

private theorem freq_straight_lt_fourOfAKind_ge_761 {r : ℕ} (hr : 761 ≤ r) :
    freq r .straight < freq r .fourOfAKind := by
  set t : ℤ := (r : ℤ) - 761; have ht : 0 ≤ t := by omega
  have hr_eq : (r : ℤ) = t + 761 := by omega
  have hid : 5040 * (freq r .fourOfAKind : ℤ) - 5040 * (freq r .straight : ℤ) =
      6720 * (2824237752 + 3483587921 * t + 13773259 * t ^ 2 +
        18178 * t ^ 3 + 8 * t ^ 4) := by
    rw [freq_fourOfAKind_poly, freq_straight_poly (by omega), hr_eq]; ring
  have hpos : 0 < 6720 * (2824237752 + 3483587921 * t + 13773259 * t ^ 2 +
      18178 * t ^ 3 + 8 * t ^ 4) := by positivity
  omega

private theorem freq_fourOfAKind_lt_straight_6_to_760 {r : ℕ} (hr6 : 6 ≤ r) (hr760 : r ≤ 760) :
    freq r .fourOfAKind < freq r .straight := by
  set u : ℤ := (r : ℤ) - 6; set v : ℤ := 760 - (r : ℤ)
  have hu : 0 ≤ u := by omega
  have hv : 0 ≤ v := by omega
  have huv_pos : 0 < u ∨ 0 < v := by omega
  have hid : (754 : ℤ) ^ 4 * (5040 * (freq r .straight : ℤ) - 5040 * (freq r .fourOfAKind : ℤ)) =
      174720 * (3303 * v ^ 4 + 2733963 * u * v ^ 3 + 854636797 * u ^ 2 * v ^ 2 +
        100326103565 * u ^ 3 * v + 24830580 * u ^ 4) := by
    rw [freq_straight_poly hr6, freq_fourOfAKind_poly,
      show u = (r : ℤ) - 6 from rfl, show v = 760 - (r : ℤ) from rfl]; ring
  have hpos : 0 < 174720 * (3303 * v ^ 4 + 2733963 * u * v ^ 3 + 854636797 * u ^ 2 * v ^ 2 +
      100326103565 * u ^ 3 * v + 24830580 * u ^ 4) := by
    rcases huv_pos with hu' | hv' <;> positivity
  have hmul := pos_of_const_mul_pos (by norm_num : (0 : ℤ) < 754 ^ 4) (hid ▸ hpos)
  omega

private theorem freq_flush_lt_onePair_6_to_306 {r : ℕ} (hr6 : 6 ≤ r) (hr306 : r ≤ 306) :
    freq r .flush < freq r .onePair := by
  set u : ℤ := (r : ℤ) - 6; set v : ℤ := 306 - (r : ℤ)
  have hu : 0 ≤ u := by omega
  have hv : 0 ≤ v := by omega
  have huv_pos : 0 < u ∨ 0 < v := by omega
  have hid : (300 : ℤ) ^ 7 * (5040 * (freq r .onePair : ℤ) - 5040 * (freq r .flush : ℤ)) =
      86400 * (19971 * v ^ 7 + 8130497 * u * v ^ 6 + 1399433241 * u ^ 2 * v ^ 5 +
        130213177735 * u ^ 3 * v ^ 4 + 6890219664485 * u ^ 4 * v ^ 3 +
        195866190221391 * u ^ 5 * v ^ 2 + 2327016875637247 * u ^ 6 * v +
        1537083225321 * u ^ 7) := by
    rw [freq_onePair_poly, freq_flush_poly,
      show u = (r : ℤ) - 6 from rfl, show v = 306 - (r : ℤ) from rfl]; ring
  have hpos : 0 < 86400 * (19971 * v ^ 7 + 8130497 * u * v ^ 6 + 1399433241 * u ^ 2 * v ^ 5 +
      130213177735 * u ^ 3 * v ^ 4 + 6890219664485 * u ^ 4 * v ^ 3 +
      195866190221391 * u ^ 5 * v ^ 2 + 2327016875637247 * u ^ 6 * v +
      1537083225321 * u ^ 7) := by
    rcases huv_pos with hu' | hv' <;> positivity
  have hmul := pos_of_const_mul_pos (by norm_num : (0 : ℤ) < 300 ^ 7) (hid ▸ hpos)
  omega

/-! ### All 10 frequency-ranking regimes of Figure 1 (`r ≥ 5`) -/

/-- Regime 1 (`r = 5`): `SF = FL < 4X < ST < FH < 3X < 2P < 1P = HC`. -/
theorem freqRanking_five :
    freq 5 .straightFlush = freq 5 .flush ∧
      StrictFreqChain 5
        [.flush, .fourOfAKind, .straight, .fullHouse, .threeOfAKind, .twoPair, .onePair] ∧
      freq 5 .onePair = freq 5 .highCard := by
  simp only [strictFreqChain_cons_cons, strictFreqChain_singleton, and_true, freq_five_eq]
  decide

/-- Complete characterization of `freqBeats 5`. -/
theorem freqBeats_five_iff (h₁ h₀ : HandType) :
    freqBeats 5 h₁ h₀ ↔
      let rep : HandType → HandType := fun h ↦
        if h = .flush then .straightFlush else if h = .highCard then .onePair else h
      let L : List HandType :=
        [.straightFlush, .fourOfAKind, .straight, .fullHouse, .threeOfAKind, .twoPair, .onePair]
      L.idxOf (rep h₀) < L.idxOf (rep h₁) := by
  dsimp only
  refine freqBeats_iff_idxOf_lt_of_rep (r := 5)
    (L := [.straightFlush, .fourOfAKind, .straight, .fullHouse, .threeOfAKind,
      .twoPair, .onePair])
    ?_ (fun h ↦ if h = .flush then .straightFlush else if h = .highCard then .onePair else h)
    (fun h ↦ by cases h <;> simp only [freq_five_eq] <;> rfl)
    (fun h ↦ by cases h <;> decide) h₁ h₀
  simp only [strictFreqChain_cons_cons, strictFreqChain_singleton, and_true, freq_five_eq]
  decide

/-- Complete characterization of `canonicalFreqBeats 5`. -/
theorem canonicalFreqBeats_five_iff (h₁ h₀ : HandType) :
    canonicalFreqBeats 5 h₁ h₀ ↔
      let L : List HandType :=
        [.straightFlush, .flush, .fourOfAKind, .straight, .fullHouse, .threeOfAKind,
          .twoPair, .onePair, .highCard]
      L.idxOf h₀ < L.idxOf h₁ := by
  cases h₁ <;> cases h₀ <;> simp only [canonicalFreqBeats_iff, freq_five_eq] <;> decide

/-- Regime 2 (`r = 6`): `SF < FL < 4X < FH < 3X < ST < 2P < 1P = HC`. -/
theorem freqRanking_six :
    StrictFreqChain 6
      [.straightFlush, .flush, .fourOfAKind, .fullHouse, .threeOfAKind, .straight,
        .twoPair, .onePair] ∧
      freq 6 .onePair = freq 6 .highCard := by
  simp only [strictFreqChain_cons_cons, strictFreqChain_singleton, and_true, freq_six_eq]
  decide

/-- Complete characterization of `freqBeats 6`. -/
theorem freqBeats_six_iff (h₁ h₀ : HandType) :
    freqBeats 6 h₁ h₀ ↔
      let rep : HandType → HandType := fun h ↦ if h = .highCard then .onePair else h
      let L : List HandType :=
        [.straightFlush, .flush, .fourOfAKind, .fullHouse, .threeOfAKind, .straight,
          .twoPair, .onePair]
      L.idxOf (rep h₀) < L.idxOf (rep h₁) := by
  dsimp only
  exact freqBeats_iff_idxOf_lt_of_rep (r := 6) freqRanking_six.1
    (fun h ↦ if h = .highCard then .onePair else h)
    (fun h ↦ by cases h <;> simp only [freq_six_eq] <;> rfl)
    (fun h ↦ by cases h <;> decide) h₁ h₀

/-- Complete characterization of `canonicalFreqBeats 6`. -/
theorem canonicalFreqBeats_six_iff (h₁ h₀ : HandType) :
    canonicalFreqBeats 6 h₁ h₀ ↔
      let L : List HandType :=
        [.straightFlush, .flush, .fourOfAKind, .fullHouse, .threeOfAKind, .straight,
          .twoPair, .onePair, .highCard]
      L.idxOf h₀ < L.idxOf h₁ := by
  cases h₁ <;> cases h₀ <;> simp only [canonicalFreqBeats_iff, freq_six_eq] <;> decide

private theorem scaled_lt_of_poly_lt {r : ℕ} {h₀ h₁ : HandType}
    (h : 5040 * (freq r h₀ : ℤ) < 5040 * (freq r h₁ : ℤ)) : freq r h₀ < freq r h₁ := by
  omega

private theorem strictFreqChain_tail_ge_seven {r : ℕ} (hr7 : 7 ≤ r) :
    StrictFreqChain r [.threeOfAKind, .twoPair, .onePair, .highCard] :=
  ⟨freq_threeOfAKind_lt_twoPair_ge_five (by omega), freq_twoPair_lt_onePair_ge_six (by omega),
    freq_onePair_lt_highCard_ge_seven hr7, trivial⟩

/-- Regime 3 (`r = 7`): `SF < 4X < FL < FH < 3X < ST < 2P < 1P < HC`. -/
theorem freqRanking_seven :
    StrictFreqChain 7
      [.straightFlush, .fourOfAKind, .flush, .fullHouse, .threeOfAKind, .straight,
        .twoPair, .onePair, .highCard] := by
  refine ⟨freq_straightFlush_lt_fourOfAKind_ge_six (by decide), ?_, ?_,
    freq_fullHouse_lt_threeOfAKind_ge_five (by decide), ?_, ?_,
    freq_twoPair_lt_onePair_ge_six (by decide),
    freq_onePair_lt_highCard_ge_seven (by decide), trivial⟩
  · apply scaled_lt_of_poly_lt; rw [freq_fourOfAKind_poly, freq_flush_poly]; norm_num
  · apply scaled_lt_of_poly_lt; rw [freq_flush_poly, freq_fullHouse_poly]; norm_num
  · apply scaled_lt_of_poly_lt
    rw [freq_threeOfAKind_poly, freq_straight_poly (by decide)]; norm_num
  · apply scaled_lt_of_poly_lt
    rw [freq_straight_poly (by decide), freq_twoPair_poly]; norm_num

/-- Regime 4 (`8 ≤ r ≤ 12`): `SF < 4X < FL < FH < ST < 3X < 2P < 1P < HC`. -/
theorem freqRanking_eight_to_twelve {r : ℕ} (hr8 : 8 ≤ r) (hr12 : r ≤ 12) :
    StrictFreqChain r
      [.straightFlush, .fourOfAKind, .flush, .fullHouse, .straight, .threeOfAKind,
        .twoPair, .onePair, .highCard] := by
  refine ⟨freq_straightFlush_lt_fourOfAKind_ge_six (by omega), ?_, ?_, ?_, ?_,
    strictFreqChain_tail_ge_seven (by omega)⟩
  · apply scaled_lt_of_poly_lt; rw [freq_fourOfAKind_poly, freq_flush_poly]
    interval_cases r <;> norm_num
  · apply scaled_lt_of_poly_lt; rw [freq_flush_poly, freq_fullHouse_poly]
    interval_cases r <;> norm_num
  · apply scaled_lt_of_poly_lt; rw [freq_fullHouse_poly, freq_straight_poly (by omega)]
    interval_cases r <;> norm_num
  · apply scaled_lt_of_poly_lt; rw [freq_straight_poly (by omega), freq_threeOfAKind_poly]
    interval_cases r <;> norm_num

/-- Regime 5 (`r ∈ {13, 14}`): `SF < 4X < FH < FL < ST < 3X < 2P < 1P < HC`. -/
theorem freqRanking_thirteen_to_fourteen {r : ℕ} (hr : r = 13 ∨ r = 14) :
    StrictFreqChain r
      [.straightFlush, .fourOfAKind, .fullHouse, .flush, .straight, .threeOfAKind,
        .twoPair, .onePair, .highCard] := by
  have hr6 : 6 ≤ r := by rcases hr with rfl | rfl <;> decide
  refine ⟨freq_straightFlush_lt_fourOfAKind_ge_six hr6,
    freq_fourOfAKind_lt_fullHouse_ge_five (by omega), ?_, ?_, ?_,
    strictFreqChain_tail_ge_seven (by omega)⟩
  · apply scaled_lt_of_poly_lt; rw [freq_fullHouse_poly, freq_flush_poly]
    rcases hr with rfl | rfl <;> norm_num
  · apply scaled_lt_of_poly_lt; rw [freq_flush_poly, freq_straight_poly hr6]
    rcases hr with rfl | rfl <;> norm_num
  · apply scaled_lt_of_poly_lt; rw [freq_straight_poly hr6, freq_threeOfAKind_poly]
    rcases hr with rfl | rfl <;> norm_num

/-- Regime 6 (`15 ≤ r ≤ 18`): `SF < 4X < FH < ST < FL < 3X < 2P < 1P < HC`. -/
theorem freqRanking_fifteen_to_eighteen {r : ℕ} (hr15 : 15 ≤ r) (hr18 : r ≤ 18) :
    StrictFreqChain r
      [.straightFlush, .fourOfAKind, .fullHouse, .straight, .flush, .threeOfAKind,
        .twoPair, .onePair, .highCard] := by
  refine ⟨freq_straightFlush_lt_fourOfAKind_ge_six (by omega),
    freq_fourOfAKind_lt_fullHouse_ge_five (by omega), ?_, ?_, ?_,
    strictFreqChain_tail_ge_seven (by omega)⟩
  · apply scaled_lt_of_poly_lt; rw [freq_fullHouse_poly, freq_straight_poly (by omega)]
    interval_cases r <;> norm_num
  · apply scaled_lt_of_poly_lt; rw [freq_straight_poly (by omega), freq_flush_poly]
    interval_cases r <;> norm_num
  · apply scaled_lt_of_poly_lt; rw [freq_flush_poly, freq_threeOfAKind_poly]
    interval_cases r <;> norm_num

/-- Regime 7 (`19 ≤ r ≤ 35`): `SF < 4X < FH < ST < 3X < FL < 2P < 1P < HC`. -/
theorem freqRanking_nineteen_to_thirtyFive {r : ℕ} (hr19 : 19 ≤ r) (hr35 : r ≤ 35) :
    StrictFreqChain r
      [.straightFlush, .fourOfAKind, .fullHouse, .straight, .threeOfAKind, .flush,
        .twoPair, .onePair, .highCard] := by
  refine ⟨freq_straightFlush_lt_fourOfAKind_ge_six (by omega),
    freq_fourOfAKind_lt_fullHouse_ge_five (by omega), ?_, ?_, ?_, ?_,
    freq_twoPair_lt_onePair_ge_six (by omega),
    freq_onePair_lt_highCard_ge_seven (by omega), trivial⟩
  · apply scaled_lt_of_poly_lt; rw [freq_fullHouse_poly, freq_straight_poly (by omega)]
    interval_cases r <;> norm_num
  · apply scaled_lt_of_poly_lt; rw [freq_straight_poly (by omega), freq_threeOfAKind_poly]
    interval_cases r <;> norm_num
  · apply scaled_lt_of_poly_lt; rw [freq_threeOfAKind_poly, freq_flush_poly]
    interval_cases r <;> norm_num
  · apply scaled_lt_of_poly_lt; rw [freq_flush_poly, freq_twoPair_poly]
    interval_cases r <;> norm_num

/-- Regime 8 (`36 ≤ r ≤ 306`): `SF < 4X < ST < FH < 3X < 2P < FL < 1P < HC`. -/
theorem freqRanking_thirtySix_to_306 {r : ℕ} (hr36 : 36 ≤ r) (hr306 : r ≤ 306) :
    StrictFreqChain r
      [.straightFlush, .fourOfAKind, .straight, .fullHouse, .threeOfAKind, .twoPair,
        .flush, .onePair, .highCard] :=
  ⟨freq_straightFlush_lt_fourOfAKind_ge_six (by omega),
    freq_fourOfAKind_lt_straight_6_to_760 (by omega) (by omega),
    freq_straight_lt_fullHouse_ge_36 hr36,
    freq_fullHouse_lt_threeOfAKind_ge_five (by omega),
    freq_threeOfAKind_lt_twoPair_ge_five (by omega),
    freq_twoPair_lt_flush_ge_36 hr36,
    freq_flush_lt_onePair_6_to_306 (by omega) hr306,
    freq_onePair_lt_highCard_ge_seven (by omega), trivial⟩

/-- Regime 9 (`307 ≤ r ≤ 760`): `SF < 4X < ST < FH < 3X < 2P < 1P < FL < HC`. -/
theorem freqRanking_307_to_760 {r : ℕ} (hr307 : 307 ≤ r) (hr760 : r ≤ 760) :
    StrictFreqChain r
      [.straightFlush, .fourOfAKind, .straight, .fullHouse, .threeOfAKind, .twoPair,
        .onePair, .flush, .highCard] :=
  ⟨freq_straightFlush_lt_fourOfAKind_ge_six (by omega),
    freq_fourOfAKind_lt_straight_6_to_760 (by omega) hr760,
    freq_straight_lt_fullHouse_ge_36 (by omega),
    freq_fullHouse_lt_threeOfAKind_ge_five (by omega),
    freq_threeOfAKind_lt_twoPair_ge_five (by omega),
    freq_twoPair_lt_onePair_ge_six (by omega),
    freq_onePair_lt_flush_ge_307 hr307,
    freq_flush_lt_highCard_ge_six (by omega), trivial⟩

/-- Regime 10 (`761 ≤ r`): `SF < ST < 4X < FH < 3X < 2P < 1P < FL < HC`. -/
theorem freqRanking_ge_761 {r : ℕ} (hr761 : 761 ≤ r) :
    StrictFreqChain r
      [.straightFlush, .straight, .fourOfAKind, .fullHouse, .threeOfAKind, .twoPair,
        .onePair, .flush, .highCard] :=
  ⟨freq_straightFlush_lt_straight_ge_six (by omega),
    freq_straight_lt_fourOfAKind_ge_761 hr761,
    freq_fourOfAKind_lt_fullHouse_ge_five (by omega),
    freq_fullHouse_lt_threeOfAKind_ge_five (by omega),
    freq_threeOfAKind_lt_twoPair_ge_five (by omega),
    freq_twoPair_lt_onePair_ge_six (by omega),
    freq_onePair_lt_flush_ge_307 (by omega),
    freq_flush_lt_highCard_ge_six (by omega), trivial⟩

/-- Unified classification of the strict seven-card frequency ranking across all 10 regimes of
Figure 1 (`r ≥ 5`). -/
theorem freqRanking_all (r : ℕ) (hr : 5 ≤ r) :
    (r = 5 ∧ freq r .straightFlush = freq r .flush ∧
      StrictFreqChain r
        [.flush, .fourOfAKind, .straight, .fullHouse, .threeOfAKind, .twoPair, .onePair] ∧
      freq r .onePair = freq r .highCard) ∨
    (r = 6 ∧ StrictFreqChain r
      [.straightFlush, .flush, .fourOfAKind, .fullHouse, .threeOfAKind, .straight,
        .twoPair, .onePair] ∧
      freq r .onePair = freq r .highCard) ∨
    (r = 7 ∧ StrictFreqChain r
      [.straightFlush, .fourOfAKind, .flush, .fullHouse, .threeOfAKind, .straight,
        .twoPair, .onePair, .highCard]) ∨
    (8 ≤ r ∧ r ≤ 12 ∧ StrictFreqChain r
      [.straightFlush, .fourOfAKind, .flush, .fullHouse, .straight, .threeOfAKind,
        .twoPair, .onePair, .highCard]) ∨
    ((r = 13 ∨ r = 14) ∧ StrictFreqChain r
      [.straightFlush, .fourOfAKind, .fullHouse, .flush, .straight, .threeOfAKind,
        .twoPair, .onePair, .highCard]) ∨
    (15 ≤ r ∧ r ≤ 18 ∧ StrictFreqChain r
      [.straightFlush, .fourOfAKind, .fullHouse, .straight, .flush, .threeOfAKind,
        .twoPair, .onePair, .highCard]) ∨
    (19 ≤ r ∧ r ≤ 35 ∧ StrictFreqChain r
      [.straightFlush, .fourOfAKind, .fullHouse, .straight, .threeOfAKind, .flush,
        .twoPair, .onePair, .highCard]) ∨
    (36 ≤ r ∧ r ≤ 306 ∧ StrictFreqChain r
      [.straightFlush, .fourOfAKind, .straight, .fullHouse, .threeOfAKind, .twoPair,
        .flush, .onePair, .highCard]) ∨
    (307 ≤ r ∧ r ≤ 760 ∧ StrictFreqChain r
      [.straightFlush, .fourOfAKind, .straight, .fullHouse, .threeOfAKind, .twoPair,
        .onePair, .flush, .highCard]) ∨
    (761 ≤ r ∧ StrictFreqChain r
      [.straightFlush, .straight, .fourOfAKind, .fullHouse, .threeOfAKind, .twoPair,
        .onePair, .flush, .highCard]) := by
  by_cases h5 : r = 5
  · left; subst h5; exact ⟨rfl, freqRanking_five⟩
  right; by_cases h6 : r = 6
  · left; subst h6; exact ⟨rfl, freqRanking_six⟩
  right; by_cases h7 : r = 7
  · left; subst h7; exact ⟨rfl, freqRanking_seven⟩
  right; by_cases h12 : r ≤ 12
  · left; exact ⟨by omega, h12, freqRanking_eight_to_twelve (by omega) h12⟩
  right; by_cases h14 : r ≤ 14
  · left
    have h13 : r = 13 ∨ r = 14 := by omega
    exact ⟨h13, freqRanking_thirteen_to_fourteen h13⟩
  right; by_cases h18 : r ≤ 18
  · left; exact ⟨by omega, h18, freqRanking_fifteen_to_eighteen (by omega) h18⟩
  right; by_cases h35 : r ≤ 35
  · left; exact ⟨by omega, h35, freqRanking_nineteen_to_thirtyFive (by omega) h35⟩
  right; by_cases h306 : r ≤ 306
  · left; exact ⟨by omega, h306, freqRanking_thirtySix_to_306 (by omega) h306⟩
  right; by_cases h760 : r ≤ 760
  · left; exact ⟨by omega, h760, freqRanking_307_to_760 (by omega) h760⟩
  right; exact ⟨by omega, freqRanking_ge_761 (by omega)⟩

/-! ### Section 3 erratum and boundary strictness (`poker_arxiv.tex:74`) -/

/-- At `r = 5`, every 7-card hand contains at least one pair, so
`freq 5 .onePair = freq 5 .highCard`. -/
theorem freq_five_onePair_eq_highCard :
    freq 5 .onePair = freq 5 .highCard ∧ freq 5 .onePair = 77520 := by
  simp only [freq_five_eq]; decide

/-- At `r = 6`, every 7-card hand contains at least one pair, so
`freq 6 .onePair = freq 6 .highCard`. -/
theorem freq_six_onePair_eq_highCard :
    freq 6 .onePair = freq 6 .highCard ∧ freq 6 .onePair = 346104 := by
  simp only [freq_six_eq]; decide

/-- Section 3 erratum witness (`r = 5`): `highCard` does not strictly trail `onePair`. -/
theorem erratum_highCard_not_strictly_lowest_five : ¬ freqBeats 5 .highCard .onePair := by
  rw [freqBeats_iff, freq_five_onePair_eq_highCard.1]; exact Nat.lt_irrefl _

/-- Section 3 erratum witness (`r = 6`): `highCard` does not strictly trail `onePair`. -/
theorem erratum_highCard_not_strictly_lowest_six : ¬ freqBeats 6 .highCard .onePair := by
  rw [freqBeats_iff, freq_six_onePair_eq_highCard.1]; exact Nat.lt_irrefl _

/-- Counterexample to the Section 3 p. 2 claim that `HC` is always strictly lowest for `r ≥ 5`. -/
theorem erratum_highCard_lowest_counterexample :
    ∃ r : ℕ, 5 ≤ r ∧ ∃ h : HandType, h ≠ .highCard ∧ ¬ freqBeats r .highCard h :=
  ⟨5, le_rfl, .onePair, by decide, erratum_highCard_not_strictly_lowest_five⟩

/-- Sharp boundary for `onePair` beating `highCard` in `freqBeats`: iff `7 ≤ r`. -/
theorem freq_onePair_lt_highCard_iff {r : ℕ} (hr : 5 ≤ r) :
    freqBeats r .highCard .onePair ↔ 7 ≤ r := by
  rw [freqBeats_iff]
  constructor
  · intro hlt
    by_contra hlt7
    rcases (by omega : r = 5 ∨ r = 6) with rfl | rfl
    · exact absurd hlt (by rw [freq_five_onePair_eq_highCard.1]; exact Nat.lt_irrefl _)
    · exact absurd hlt (by rw [freq_six_onePair_eq_highCard.1]; exact Nat.lt_irrefl _)
  · exact freq_onePair_lt_highCard_ge_seven

private theorem freq_lt_highCard_of_ge_seven {r : ℕ} (hr : 7 ≤ r) {h : HandType}
    (hne : h ≠ .highCard) : freq r h < freq r .highCard := by
  have h1p := freq_onePair_lt_highCard_ge_seven hr
  have h2p := (freq_twoPair_lt_onePair_ge_six (by omega)).trans h1p
  have h3x := (freq_threeOfAKind_lt_twoPair_ge_five (by omega)).trans h2p
  have hfh := (freq_fullHouse_lt_threeOfAKind_ge_five (by omega)).trans h3x
  have h4x := (freq_fourOfAKind_lt_fullHouse_ge_five (by omega)).trans hfh
  cases h with
  | highCard => exact absurd rfl hne
  | onePair => exact h1p
  | twoPair => exact h2p
  | threeOfAKind => exact h3x
  | fullHouse => exact hfh
  | fourOfAKind => exact h4x
  | straight => exact freq_straight_lt_highCard_ge_seven hr
  | flush => exact freq_flush_lt_highCard_ge_six (by omega)
  | straightFlush => exact (freq_straightFlush_lt_fourOfAKind_ge_six (by omega)).trans h4x

/-- `highCard` strictly trails every other hand type iff `7 ≤ r`. -/
theorem freqBeats_highCard_iff {r : ℕ} (hr : 5 ≤ r) :
    (∀ h : HandType, h ≠ .highCard → freqBeats r .highCard h) ↔ 7 ≤ r := by
  constructor
  · intro hall; exact (freq_onePair_lt_highCard_iff hr).mp (hall .onePair (by decide))
  · intro hr7 h hne; rw [freqBeats_iff]; exact freq_lt_highCard_of_ge_seven hr7 hne

/-- Sharp boundary for `straightFlush` strictly outranking `flush`: iff `6 ≤ r`. -/
theorem freq_straightFlush_lt_flush_iff {r : ℕ} (hr : 5 ≤ r) :
    freqBeats r .flush .straightFlush ↔ 6 ≤ r := by
  rw [freqBeats_iff]
  constructor
  · intro hlt
    by_contra hlt6
    have hr5 : r = 5 := by omega
    subst hr5
    exact absurd hlt (by rw [freq_five_flush_eq_straightFlush.1]; exact Nat.lt_irrefl _)
  · exact freq_straightFlush_lt_flush_ge_six

private theorem freq_straightFlush_lt_of_ge_six {r : ℕ} (hr : 6 ≤ r) {h : HandType}
    (hne : h ≠ .straightFlush) : freq r .straightFlush < freq r h := by
  have h4x := freq_straightFlush_lt_fourOfAKind_ge_six hr
  have hfh := h4x.trans (freq_fourOfAKind_lt_fullHouse_ge_five (by omega))
  have h3x := hfh.trans (freq_fullHouse_lt_threeOfAKind_ge_five (by omega))
  have h2p := h3x.trans (freq_threeOfAKind_lt_twoPair_ge_five (by omega))
  have h1p := h2p.trans (freq_twoPair_lt_onePair_ge_six hr)
  cases h with
  | straightFlush => exact absurd rfl hne
  | flush => exact freq_straightFlush_lt_flush_ge_six hr
  | fourOfAKind => exact h4x
  | straight => exact freq_straightFlush_lt_straight_ge_six hr
  | fullHouse => exact hfh
  | threeOfAKind => exact h3x
  | twoPair => exact h2p
  | onePair => exact h1p
  | highCard =>
      exact (freq_straightFlush_lt_flush_ge_six hr).trans (freq_flush_lt_highCard_ge_six hr)

/-- `straightFlush` strictly outranks every other hand type iff `6 ≤ r`. -/
theorem freqBeats_straightFlush_iff {r : ℕ} (hr : 5 ≤ r) :
    (∀ h : HandType, h ≠ .straightFlush → freqBeats r h .straightFlush) ↔ 6 ≤ r := by
  constructor
  · intro hall; exact (freq_straightFlush_lt_flush_iff hr).mp (hall .flush (by decide))
  · intro hr6 h hne; rw [freqBeats_iff]; exact freq_straightFlush_lt_of_ge_six hr6 hne

/-- For all `r ≥ 5`, straight flushes have the smallest inclusive frequency among all nine hand
types (tying with flushes at `r = 5` and strictly smallest for `r ≥ 6`). -/
theorem freq_straightFlush_le_of_ge_five {r : ℕ} (hr : 5 ≤ r) (h : HandType) :
    freq r .straightFlush ≤ freq r h := by
  rcases (by omega : r = 5 ∨ 6 ≤ r) with rfl | hr6
  · cases h <;> simp only [freq_five_eq] <;> decide
  · by_cases heq : h = .straightFlush
    · subst heq; exact le_rfl
    · exact (freq_straightFlush_lt_of_ge_six hr6 heq).le

/-- For `r ≥ 7`, `canonicalFreqBeats r` coincides identically with `freqBeats r`. -/
theorem canonicalFreqBeats_eq_freqBeats {r : ℕ} (hr : 7 ≤ r) :
    canonicalFreqBeats r = freqBeats r :=
  canonicalFreqBeats_eq_freqBeats_of_ends
    (fun _ hne ↦ freq_lt_highCard_of_ge_seven hr hne)
    (fun _ hne ↦ freq_straightFlush_lt_of_ge_six (by omega) hne)

/-- `canonicalFreqBeats r` equals `freqBeats r` (for `r ≥ 5`) iff `7 ≤ r`. -/
theorem canonicalFreqBeats_eq_freqBeats_iff {r : ℕ} (hr : 5 ≤ r) :
    canonicalFreqBeats r = freqBeats r ↔ 7 ≤ r := by
  constructor
  · intro heq
    have hc : canonicalFreqBeats r .highCard .onePair :=
      (canonicalFreqBeats_highCard_left r .onePair).mpr (by decide)
    rw [heq] at hc
    exact (freq_onePair_lt_highCard_iff hr).mp hc
  · exact canonicalFreqBeats_eq_freqBeats

/-- For all `r ≥ 5`, `fullHouse` is strictly rarer than `threeOfAKind`. -/
theorem freq_fullHouse_lt_threeOfAKind {r : ℕ} (hr : 5 ≤ r) :
    freq r .fullHouse < freq r .threeOfAKind :=
  freq_fullHouse_lt_threeOfAKind_ge_five hr

/-- For all `r ≥ 5`, `twoPair` is strictly rarer than `onePair`. -/
theorem freq_twoPair_lt_onePair {r : ℕ} (hr : 5 ≤ r) :
    freq r .twoPair < freq r .onePair := by
  rcases (by omega : r = 5 ∨ 6 ≤ r) with rfl | hr6
  · simp only [freq_five_eq]; decide
  · exact freq_twoPair_lt_onePair_ge_six hr6

/-! ### Special decks (`r = 9`, `r = 13`) and Facts 1--3 (`poker_arxiv.tex:53, 264-283`) -/

/-- Short-deck (`r = 9`, 36 cards): flushes are rarer than, and hence outrank, full houses. -/
theorem shortDeck_flush_beats_fullHouse : freqBeats 9 .fullHouse .flush :=
  (freqBeats_iff_idxOf_lt_of_chain (freqRanking_eight_to_twelve (by decide) (by decide))
    (fun h ↦ by cases h <;> decide) .fullHouse .flush).mpr (by decide)

/-- Short-deck (`r = 9`, 36 cards): complete strict frequency ranking
`SF < 4X < FL < FH < ST < 3X < 2P < 1P < HC`. -/
theorem shortDeck_freqRanking :
    StrictFreqChain 9
      [.straightFlush, .fourOfAKind, .flush, .fullHouse, .straight, .threeOfAKind,
        .twoPair, .onePair, .highCard] :=
  freqRanking_eight_to_twelve (by decide) (by decide)

/-- Standard 52-card deck (`r = 13`): complete strict frequency ranking
`SF < 4X < FH < FL < ST < 3X < 2P < 1P < HC`. -/
theorem standardDeck_freqRanking :
    StrictFreqChain 13
      [.straightFlush, .fourOfAKind, .fullHouse, .flush, .straight, .threeOfAKind,
        .twoPair, .onePair, .highCard] :=
  freqRanking_thirteen_to_fourteen (Or.inl rfl)

/-- A standard `r = 13` deck has `52` cards. -/
theorem deck_card_count_13 : Fintype.card (Card 13) = 52 := by
  rw [card_card]

/-- A threshold `r = 761` deck has `3044` cards. -/
theorem deck_card_count_761 : Fintype.card (Card 761) = 3044 := by
  rw [card_card]

private theorem freq_flush_lt_onePair_le_306 {r : ℕ} (hr5 : 5 ≤ r) (hr306 : r ≤ 306) :
    freq r .flush < freq r .onePair := by
  rcases (by omega : r = 5 ∨ 6 ≤ r) with rfl | hr6
  · simp only [freq_five_eq]; decide
  · exact freq_flush_lt_onePair_6_to_306 hr6 hr306

/-- Fact 1 (`poker_arxiv.tex:264-266`): for `r ≥ 5`, flushes rank strictly below one-pair hands
(i.e. `freq r .onePair < freq r .flush`) if and only if `307 ≤ r`. -/
theorem fact1_flush_below_onePair_iff {r : ℕ} (hr : 5 ≤ r) :
    freqBeats r .flush .onePair ↔ 307 ≤ r := by
  constructor
  · intro hb
    by_contra hlt
    rw [freqBeats_iff] at hb
    exact Nat.lt_asymm hb (freq_flush_lt_onePair_le_306 hr (by omega))
  · intro hr307; rw [freqBeats_iff]; exact freq_onePair_lt_flush_ge_307 hr307

/-- Companion to Fact 1: for `r ≥ 5`, flushes rank strictly above one-pair hands iff `r ≤ 306`. -/
theorem fact1_flush_above_onePair_iff {r : ℕ} (hr : 5 ≤ r) :
    freqBeats r .onePair .flush ↔ r ≤ 306 := by
  constructor
  · intro hb
    by_contra hge
    rw [freqBeats_iff] at hb
    exact Nat.lt_asymm hb (freq_onePair_lt_flush_ge_307 (by omega))
  · intro hr306; rw [freqBeats_iff]; exact freq_flush_lt_onePair_le_306 hr hr306

/-- Fact 1 (`IsLeast` form): `r = 307` is the smallest deck rank count `r ≥ 5` for which
flushes rank strictly below one-pair hands. -/
theorem fact1_min_flush_below_onePair :
    IsLeast {r : ℕ | 5 ≤ r ∧ freqBeats r .flush .onePair} 307 := by
  refine ⟨⟨by decide, (fact1_flush_below_onePair_iff (by decide)).mpr le_rfl⟩, ?_⟩
  rintro r ⟨hr5, hb⟩
  exact (fact1_flush_below_onePair_iff hr5).mp hb

/-- Fact 2 (`poker_arxiv.tex:268-270`): for `r ≥ 5`, straights are strictly rarer than every
hand type other than straight flushes (and straights) if and only if `761 ≤ r`. -/
theorem fact2_straight_rarest_nonSF_iff {r : ℕ} (hr : 5 ≤ r) :
    (∀ h : HandType, h ≠ .straightFlush → h ≠ .straight → freqBeats r h .straight) ↔ 761 ≤ r := by
  constructor
  · intro hall
    by_contra hlt761
    have h4x : freqBeats r .fourOfAKind .straight := hall .fourOfAKind (by decide) (by decide)
    rw [freqBeats_iff] at h4x
    have hlt_4x : freq r .fourOfAKind < freq r .straight := by
      rcases (by omega : r = 5 ∨ 6 ≤ r) with rfl | hr6
      · simp only [freq_five_eq]; decide
      · exact freq_fourOfAKind_lt_straight_6_to_760 hr6 (by omega)
    exact Nat.lt_asymm h4x hlt_4x
  · intro hr761 h hnsf hnst
    exact (freqBeats_iff_idxOf_lt_of_chain (freqRanking_ge_761 hr761)
      (fun x ↦ by cases x <;> decide) h .straight).mpr
      (by cases h <;> first | exact absurd rfl hnsf | exact absurd rfl hnst | decide)

/-- Fact 2 (`IsLeast` form): `r = 761` is the smallest deck rank count `r ≥ 5` for which
straights are strictly rarer than every non-straight-flush hand type. -/
theorem fact2_min_straight_rarest_nonSF :
    IsLeast {r : ℕ | 5 ≤ r ∧
      ∀ h : HandType, h ≠ .straightFlush → h ≠ .straight → freqBeats r h .straight} 761 := by
  refine ⟨⟨by decide, (fact2_straight_rarest_nonSF_iff (by decide)).mpr le_rfl⟩, ?_⟩
  rintro r ⟨hr5, hall⟩
  exact (fact2_straight_rarest_nonSF_iff hr5).mp hall

/-- Fact 3 (`poker_arxiv.tex:278-280`): for all `r ≥ 761`, the strict frequency ranking
`freqBeats r` is identical to `freqBeats 761`. -/
theorem fact3_frequency_ranking_stable {r : ℕ} (hr : 761 ≤ r) (h₁ h₀ : HandType) :
    freqBeats r h₁ h₀ ↔ freqBeats 761 h₁ h₀ := by
  rw [freqBeats_iff_idxOf_lt_of_chain (freqRanking_ge_761 hr)
      (fun x ↦ by cases x <;> decide) h₁ h₀,
    freqBeats_iff_idxOf_lt_of_chain (freqRanking_ge_761 le_rfl)
      (fun x ↦ by cases x <;> decide) h₁ h₀]

/-- Fact 3 for `canonicalFreqBeats`: `canonicalFreqBeats r = canonicalFreqBeats 761`
for `r ≥ 761`. -/
theorem fact3_canonicalFreqBeats_stable {r : ℕ} (hr : 761 ≤ r) :
    canonicalFreqBeats r = canonicalFreqBeats 761 := by
  rw [canonicalFreqBeats_eq_freqBeats (by omega), canonicalFreqBeats_eq_freqBeats (by decide)]
  funext h₁ h₀; exact propext (fact3_frequency_ranking_stable hr h₁ h₀)

/-- Fact 3 threshold sharpness: the `r = 760` (`3040`-card) and `r = 761` (`3044`-card) rankings
differ at `(straight, fourOfAKind)`. -/
theorem fact3_threshold_sharp :
    freqBeats 760 .straight .fourOfAKind ∧
      freqBeats 761 .fourOfAKind .straight ∧
      ¬ (∀ h₁ h₀ : HandType, freqBeats 760 h₁ h₀ ↔ freqBeats 761 h₁ h₀) := by
  have h760 : freqBeats 760 .straight .fourOfAKind :=
    (freqBeats_iff_idxOf_lt_of_chain (freqRanking_307_to_760 (by decide) le_rfl)
      (fun x ↦ by cases x <;> decide) .straight .fourOfAKind).mpr (by decide)
  have h761 : freqBeats 761 .fourOfAKind .straight :=
    (freqBeats_iff_idxOf_lt_of_chain (freqRanking_ge_761 le_rfl)
      (fun x ↦ by cases x <;> decide) .fourOfAKind .straight).mpr (by decide)
  refine ⟨h760, h761, fun hall ↦ ?_⟩
  have hbad := (hall .straight .fourOfAKind).mp h760
  rw [freqBeats_iff] at hbad h761
  exact Nat.lt_asymm hbad h761

/-- Fact 3 (`IsLeast` form): `r₀ = 761` is the smallest threshold `r₀ ≥ 5` from which
`freqBeats r` stabilizes for all `r ≥ r₀`. -/
theorem fact3_min_stable_threshold :
    IsLeast {r₀ : ℕ | 5 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → freqBeats r = freqBeats r₀} 761 := by
  refine ⟨⟨by decide, fun r hr ↦ ?_⟩, ?_⟩
  · funext h₁ h₀
    exact propext (fact3_frequency_ranking_stable hr h₁ h₀)
  · rintro r₀ ⟨hr5, hstab⟩
    by_contra hlt
    have h761 : freqBeats 761 .fourOfAKind .straight := fact3_threshold_sharp.2.1
    have hr0 : freqBeats r₀ .straight .fourOfAKind := by
      rw [freqBeats_iff]
      rcases (by omega : r₀ = 5 ∨ (6 ≤ r₀ ∧ r₀ ≤ 760)) with rfl | ⟨hr6, hr760⟩
      · simp only [freq_five_eq]; decide
      · exact freq_fourOfAKind_lt_straight_6_to_760 hr6 hr760
    have heq : freqBeats 761 = freqBeats r₀ := hstab 761 (by omega)
    rw [← heq, freqBeats_iff] at hr0
    rw [freqBeats_iff] at h761
    exact Nat.lt_asymm h761 hr0

/-- Fact 3 (`IsLeast` form for `canonicalFreqBeats`): `r₀ = 761` is the smallest threshold
`r₀ ≥ 5` from which `canonicalFreqBeats r` stabilizes for all `r ≥ r₀`. -/
theorem fact3_min_stable_threshold_canonical :
    IsLeast
      {r₀ : ℕ | 5 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → canonicalFreqBeats r = canonicalFreqBeats r₀}
      761 := by
  refine ⟨⟨by decide, fun r hr ↦ fact3_canonicalFreqBeats_stable hr⟩, ?_⟩
  rintro r₀ ⟨hr5, hstab⟩
  by_contra hlt
  have h761 : freqBeats 761 .fourOfAKind .straight := fact3_threshold_sharp.2.1
  have hr0 : freqBeats r₀ .straight .fourOfAKind := by
    rw [freqBeats_iff]
    rcases (by omega : r₀ = 5 ∨ (6 ≤ r₀ ∧ r₀ ≤ 760)) with rfl | ⟨hr6, hr760⟩
    · simp only [freq_five_eq]; decide
    · exact freq_fourOfAKind_lt_straight_6_to_760 hr6 hr760
  have heq : canonicalFreqBeats 761 = canonicalFreqBeats r₀ := hstab 761 (by omega)
  have hcan0 : canonicalFreqBeats r₀ .straight .fourOfAKind :=
    (canonicalFreqBeats_of_ne r₀ (by decide) (by decide) (by decide) (by decide)).mpr hr0
  rw [← heq, canonicalFreqBeats_of_ne 761 (by decide) (by decide) (by decide) (by decide)] at hcan0
  rw [freqBeats_iff] at h761 hcan0
  exact Nat.lt_asymm h761 hcan0

end

end Papers.arxiv_2511_06145
