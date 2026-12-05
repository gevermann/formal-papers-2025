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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Generalized-Deck Poker Hand Rankings

Core deck, card, seven-card hand, inclusive five-card hand containment, frequency,
frequency-ranking, and showdown-frequency definitions for a 4-suit, `r`-rank deck.

## Main declarations

- `Papers.arxiv_2511_06145.Suit`: the four standard card suits.
- `Papers.arxiv_2511_06145.Card`: a playing card with rank in `Fin r` and a `Suit`.
- `Papers.arxiv_2511_06145.SevenCardHands`: the `Finset` of all 7-card hands from a `4r` deck.
- `Papers.arxiv_2511_06145.HandType`: the nine standard poker hand types (`HC` through `SF`).
- `Papers.arxiv_2511_06145.ContainsHand`: inclusive hand-type containment in a 7-card hand.
- `Papers.arxiv_2511_06145.freq`: inclusive frequency `freq_r(h)` over 7-card hands.
- `Papers.arxiv_2511_06145.showdownFreq`: showdown frequency relative to a hand ranking.

## Source correspondence

- `poker_arxiv.tex` (`arXiv:2511.06145v1`), Sections 1--3.1.

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2511_06145

public section

/-- The four standard suits in a playing-card deck. -/
inductive Suit : Type
  | spades
  | hearts
  | clubs
  | diamonds
  deriving DecidableEq, Repr

/-- Explicit equivalence between `Suit` and `Fin 4`. -/
def suitEquivFin4 : Suit ≃ Fin 4 where
  toFun
    | .spades => 0
    | .hearts => 1
    | .clubs => 2
    | .diamonds => 3
  invFun
    | 0 => .spades
    | 1 => .hearts
    | 2 => .clubs
    | 3 => .diamonds
  left_inv σ := by cases σ <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeSuit : Fintype Suit :=
  Fintype.ofEquiv (Fin 4) suitEquivFin4.symm

@[simp]
theorem card_suit : Fintype.card Suit = 4 := by
  rw [Fintype.card_congr suitEquivFin4, Fintype.card_fin]

/-- A playing card from a deck with `r` ranks and 4 suits. -/
@[ext]
structure Card (r : ℕ) : Type where
  /-- The rank of the card in `Fin r`. -/
  rank : Fin r
  /-- The suit of the card. -/
  suit : Suit
  deriving DecidableEq, Repr

/-- Explicit equivalence between `Card r` and `Fin r × Suit`. -/
def cardEquivProd (r : ℕ) : Card r ≃ Fin r × Suit where
  toFun c := (c.rank, c.suit)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeCard (r : ℕ) : Fintype (Card r) :=
  Fintype.ofEquiv (Fin r × Suit) (cardEquivProd r).symm

@[simp]
theorem card_card (r : ℕ) : Fintype.card (Card r) = 4 * r := by
  rw [Fintype.card_congr (cardEquivProd r), Fintype.card_prod, Fintype.card_fin, card_suit]
  ring

/-- The set `S_r` of all 7-card hands drawn from a 4-suit, `r`-rank deck. -/
@[expose] def SevenCardHands (r : ℕ) : Finset (Finset (Card r)) :=
  (Finset.univ : Finset (Card r)).powersetCard 7

theorem sevenCardHands_def (r : ℕ) :
    SevenCardHands r = (Finset.univ : Finset (Card r)).powersetCard 7 := rfl

@[simp]
theorem mem_sevenCardHands {r : ℕ} {s : Finset (Card r)} :
    s ∈ SevenCardHands r ↔ s.card = 7 := by
  simp [SevenCardHands, Finset.mem_powersetCard]

@[simp]
theorem card_sevenCardHands (r : ℕ) :
    (SevenCardHands r).card = (4 * r).choose 7 := by
  rw [SevenCardHands, Finset.card_powersetCard, Finset.card_univ, card_card]

/-- The nine poker hand types in standard increasing order of strength. -/
inductive HandType : Type
  | highCard
  | onePair
  | twoPair
  | threeOfAKind
  | straight
  | flush
  | fullHouse
  | fourOfAKind
  | straightFlush
  deriving DecidableEq, Repr

/-- Explicit equivalence between `HandType` and `Fin 9`. -/
def handTypeEquivFin9 : HandType ≃ Fin 9 where
  toFun
    | .highCard => 0
    | .onePair => 1
    | .twoPair => 2
    | .threeOfAKind => 3
    | .straight => 4
    | .flush => 5
    | .fullHouse => 6
    | .fourOfAKind => 7
    | .straightFlush => 8
  invFun
    | 0 => .highCard
    | 1 => .onePair
    | 2 => .twoPair
    | 3 => .threeOfAKind
    | 4 => .straight
    | 5 => .flush
    | 6 => .fullHouse
    | 7 => .fourOfAKind
    | 8 => .straightFlush
  left_inv h := by cases h <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeHandType : Fintype HandType :=
  Fintype.ofEquiv (Fin 9) handTypeEquivFin9.symm

@[simp]
theorem card_handType : Fintype.card HandType = 9 := by
  rw [Fintype.card_congr handTypeEquivFin9, Fintype.card_fin]

/-- Number of cards of rank `k` in a hand `H`. -/
@[expose] def rankCount {r : ℕ} (H : Finset (Card r)) (k : Fin r) : ℕ :=
  (H.filter (fun c ↦ c.rank = k)).card

theorem rankCount_def {r : ℕ} (H : Finset (Card r)) (k : Fin r) :
    rankCount H k = (H.filter (fun c ↦ c.rank = k)).card := rfl

/-- Number of cards of suit `σ` in a hand `H`. -/
@[expose] def suitCount {r : ℕ} (H : Finset (Card r)) (σ : Suit) : ℕ :=
  (H.filter (fun c ↦ c.suit = σ)).card

theorem suitCount_def {r : ℕ} (H : Finset (Card r)) (σ : Suit) :
    suitCount H σ = (H.filter (fun c ↦ c.suit = σ)).card := rfl

/-- Five consecutive ranks `{a, a + 1, a + 2, a + 3, a + 4}` in `Fin r`. -/
@[expose] def straightWindow (r a : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun k ↦ a ≤ k.val ∧ k.val ≤ a + 4)

theorem straightWindow_def (r a : ℕ) :
    straightWindow r a = Finset.univ.filter (fun k ↦ a ≤ k.val ∧ k.val ≤ a + 4) := rfl

@[simp]
theorem mem_straightWindow {r a : ℕ} {k : Fin r} :
    k ∈ straightWindow r a ↔ a ≤ k.val ∧ k.val ≤ a + 4 := by
  simp [straightWindow]

/-- The Ace-low wheel rank set `{0, 1, 2, 3, r - 1}` in `Fin r`. -/
@[expose] def wheelRanks (r : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun k ↦ k.val < 4 ∨ k.val = r - 1)

theorem wheelRanks_def (r : ℕ) :
    wheelRanks r = Finset.univ.filter (fun k ↦ k.val < 4 ∨ k.val = r - 1) := rfl

@[simp]
theorem mem_wheelRanks {r : ℕ} {k : Fin r} :
    k ∈ wheelRanks r ↔ k.val < 4 ∨ k.val = r - 1 := by
  simp [wheelRanks]

/-- Predicate stating that `R` is a valid 5-rank straight set (consecutive or wheel). -/
@[expose] def IsStraightRanks (r : ℕ) (R : Finset (Fin r)) : Prop :=
  (∃ a : ℕ, a ∈ Finset.range r ∧ a + 4 < r ∧ R = straightWindow r a) ∨
    (5 ≤ r ∧ R = wheelRanks r)

instance instDecidableIsStraightRanks (r : ℕ) (R : Finset (Fin r)) :
    Decidable (IsStraightRanks r R) :=
  inferInstanceAs (Decidable ((∃ a ∈ Finset.range r, a + 4 < r ∧ R = straightWindow r a) ∨
    (5 ≤ r ∧ R = wheelRanks r)))

theorem isStraightRanks_iff {r : ℕ} {R : Finset (Fin r)} :
    IsStraightRanks r R ↔
      (∃ a : ℕ, a + 4 < r ∧ R = straightWindow r a) ∨ (5 ≤ r ∧ R = wheelRanks r) := by
  unfold IsStraightRanks
  constructor
  · rintro (⟨a, _, ha, hR⟩ | h)
    · exact Or.inl ⟨a, ha, hR⟩
    · exact Or.inr h
  · rintro (⟨a, ha, hR⟩ | h)
    · exact Or.inl ⟨a, Finset.mem_range.mpr (by omega), ha, hR⟩
    · exact Or.inr h

/-- Inclusive five-card hand-type predicate on a 5-card subset `H`.
Four-of-a-kind is treated as containing two pairs (Paper Footnote 1), and a royal flush
is a straight flush. -/
@[expose] def IsFiveCardType {r : ℕ} (h : HandType) (H : Finset (Card r)) : Prop :=
  match h with
  | .highCard => True
  | .onePair => ∃ k : Fin r, 2 ≤ rankCount H k
  | .twoPair =>
      (∃ k₁ : Fin r, ∃ k₂ : Fin r, k₁ ≠ k₂ ∧ 2 ≤ rankCount H k₁ ∧ 2 ≤ rankCount H k₂) ∨
        (∃ k : Fin r, 4 ≤ rankCount H k)
  | .threeOfAKind => ∃ k : Fin r, 3 ≤ rankCount H k
  | .straight => IsStraightRanks r (H.image Card.rank)
  | .flush => ∃ σ : Suit, suitCount H σ = 5
  | .fullHouse =>
      ∃ k₁ : Fin r, ∃ k₂ : Fin r, k₁ ≠ k₂ ∧ 3 ≤ rankCount H k₁ ∧ 2 ≤ rankCount H k₂
  | .fourOfAKind => ∃ k : Fin r, 4 ≤ rankCount H k
  | .straightFlush =>
      IsStraightRanks r (H.image Card.rank) ∧ ∃ σ : Suit, suitCount H σ = 5

instance instDecidableIsFiveCardType {r : ℕ} (h : HandType) (H : Finset (Card r)) :
    Decidable (IsFiveCardType h H) := by
  cases h <;> unfold IsFiveCardType <;> infer_instance

/-- Inclusive containment of hand type `h` inside a 7-card hand `s`: there exists a 5-card
subset `H ⊆ s` satisfying `IsFiveCardType h H`. -/
@[expose] def ContainsHand (r : ℕ) (h : HandType) (s : Finset (Card r)) : Prop :=
  ∃ H ∈ s.powersetCard 5, IsFiveCardType h H

instance instDecidableContainsHand (r : ℕ) (h : HandType) (s : Finset (Card r)) :
    Decidable (ContainsHand r h s) :=
  Finset.decidableExistsAndFinset

theorem containsHand_iff_subset {r : ℕ} {h : HandType} {s : Finset (Card r)} :
    ContainsHand r h s ↔ ∃ H ⊆ s, H.card = 5 ∧ IsFiveCardType h H := by
  simp [ContainsHand, Finset.mem_powersetCard, and_assoc]

/-- Inclusive frequency `freq_r(h)`: number of 7-card hands containing hand type `h`. -/
@[expose] def freq (r : ℕ) (h : HandType) : ℕ :=
  ((SevenCardHands r).filter (ContainsHand r h)).card

theorem freq_def (r : ℕ) (h : HandType) :
    freq r h = ((SevenCardHands r).filter (ContainsHand r h)).card := rfl

/-- Strict frequency comparison: `h₁` is strictly less ranked (more common) than `h₀`
exactly when `freq r h₀ < freq r h₁`. -/
@[expose] def freqBeats (r : ℕ) (h₁ h₀ : HandType) : Prop :=
  freq r h₀ < freq r h₁

@[simp]
theorem freqBeats_iff (r : ℕ) (h₁ h₀ : HandType) :
    freqBeats r h₁ h₀ ↔ freq r h₀ < freq r h₁ := Iff.rfl

/-- Canonical frequency ranking extending `freqBeats` by fixing `highCard` strictly lowest
and `straightFlush` strictly highest (resolving ties at `r = 5, 6`). -/
@[expose] def canonicalFreqBeats (r : ℕ) (h₁ h₀ : HandType) : Prop :=
  if h₁ = .highCard then h₀ ≠ .highCard
  else if h₀ = .highCard then False
  else if h₀ = .straightFlush then h₁ ≠ .straightFlush
  else if h₁ = .straightFlush then False
  else freq r h₀ < freq r h₁

/-- Showdown frequency `showdown-freq_r(h; rk)` relative to a strict ranking `gt`
where `gt h h'` means `h'` outranks `h`. -/
@[expose] noncomputable def showdownFreq (r : ℕ) (h : HandType)
    (gt : HandType → HandType → Prop) : ℕ := by
  classical
  exact ((SevenCardHands r).filter
    (fun s ↦ ContainsHand r h s ∧ ∀ h' : HandType, gt h h' → ¬ ContainsHand r h' s)).card

theorem showdownFreq_def (r : ℕ) (h : HandType) (gt : HandType → HandType → Prop)
    [DecidableRel gt] :
    showdownFreq r h gt = ((SevenCardHands r).filter
      (fun s ↦ ContainsHand r h s ∧ ∀ h' : HandType, gt h h' → ¬ ContainsHand r h' s)).card := by
  classical
  simp only [showdownFreq]
  congr 1
  ext s
  simp

/-- Strict showdown comparison derived from `gt`: `h₀` outranks `h₁` when `h₀` has strictly
smaller showdown frequency than `h₁`. -/
@[expose] noncomputable def showdownBeats (r : ℕ) (gt : HandType → HandType → Prop)
    (h₁ h₀ : HandType) : Prop :=
  showdownFreq r h₀ gt < showdownFreq r h₁ gt

@[simp]
theorem showdownBeats_iff (r : ℕ) (gt : HandType → HandType → Prop) (h₁ h₀ : HandType) :
    showdownBeats r gt h₁ h₀ ↔ showdownFreq r h₀ gt < showdownFreq r h₁ gt := Iff.rfl

/-- `n`-step iterated showdown ranking starting from `gt₀`. -/
@[expose] noncomputable def iterShowdownBeats (r : ℕ) (gt₀ : HandType → HandType → Prop) :
    ℕ → HandType → HandType → Prop
  | 0 => gt₀
  | n + 1 => showdownBeats r (iterShowdownBeats r gt₀ n)

@[simp]
theorem iterShowdownBeats_zero (r : ℕ) (gt₀ : HandType → HandType → Prop) :
    iterShowdownBeats r gt₀ 0 = gt₀ := rfl

@[simp]
theorem iterShowdownBeats_succ (r : ℕ) (gt₀ : HandType → HandType → Prop) (n : ℕ) :
    iterShowdownBeats r gt₀ (n + 1) = showdownBeats r (iterShowdownBeats r gt₀ n) := rfl

/-! ### Basic properties of `rankCount`, `suitCount`, and `straightWindow` / `wheelRanks` -/

@[simp]
theorem card_straightWindow {r a : ℕ} (ha : a + 4 < r) :
    (straightWindow r a).card = 5 := by
  let f : Fin 5 → Fin r := fun i ↦ ⟨a + i.val, by omega⟩
  have hmem : ∀ i : Fin 5, f i ∈ straightWindow r a := fun i ↦ by
    simp only [straightWindow, Finset.mem_filter, Finset.mem_univ, true_and, f]
    omega
  have hinj : Function.Injective f := fun i j hij ↦ by
    ext
    have := congrArg Fin.val hij
    simp only [f] at this
    omega
  have hsurj : ∀ k ∈ straightWindow r a, ∃ i : Fin 5, f i = k := fun k hk ↦ by
    simp only [straightWindow, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.val - a, by omega⟩, ?_⟩
    ext
    simp only [f]
    omega
  have hbij : (straightWindow r a).card = (Finset.univ : Finset (Fin 5)).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ f i) (fun i _ ↦ hmem i)
      (fun i _ j _ hij ↦ hinj hij) (fun k hk ↦ ?_)
    rcases hsurj k hk with ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, hi⟩
  simpa using hbij

private theorem wheelRanks_eq_insert {r : ℕ} (hr : 5 ≤ r) :
    wheelRanks r = insert ⟨r - 1, by omega⟩
      ((Finset.univ : Finset (Fin 4)).image (fun i ↦ ⟨i.val, by omega⟩)) := by
  ext k
  simp only [wheelRanks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_image]
  constructor
  · rintro (hk | hk)
    · right; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    · left; exact Fin.ext hk
  · rintro (rfl | ⟨i, rfl⟩)
    · right; rfl
    · left; exact i.isLt

@[simp]
theorem card_wheelRanks {r : ℕ} (hr : 5 ≤ r) : (wheelRanks r).card = 5 := by
  rw [wheelRanks_eq_insert hr, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · simp
  · intro i j h
    have hv := congrArg Fin.val h
    exact Fin.ext hv
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have hv := congrArg Fin.val hi
    have hilt := i.isLt
    dsimp only at hv
    omega

theorem card_eq_five_of_isStraightRanks {r : ℕ} {R : Finset (Fin r)}
    (hR : IsStraightRanks r R) : R.card = 5 := by
  rw [isStraightRanks_iff] at hR
  rcases hR with ⟨a, ha, rfl⟩ | ⟨hr, rfl⟩
  · exact card_straightWindow ha
  · exact card_wheelRanks hr

theorem rankCount_le_four {r : ℕ} (H : Finset (Card r)) (k : Fin r) : rankCount H k ≤ 4 := by
  unfold rankCount
  calc
    (H.filter (fun c ↦ c.rank = k)).card
        ≤ (Finset.univ.filter (fun c : Card r ↦ c.rank = k)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ = (Finset.univ : Finset Suit).card := by
          symm
          refine Finset.card_bij (fun σ _ ↦ ⟨k, σ⟩) (fun σ _ ↦ by simp)
            (fun σ₁ _ σ₂ _ h ↦ by simpa using congrArg Card.suit h)
            (fun c hc ↦ ⟨c.suit, Finset.mem_univ _, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              ext <;> simp [hc]⟩)
    _ = 4 := by rw [Finset.card_univ, card_suit]

theorem sum_rankCount {r : ℕ} (H : Finset (Card r)) : ∑ k : Fin r, rankCount H k = H.card := by
  unfold rankCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext c
    simp
  · intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    intro c hc₁ hc₂
    exact hne (hc₁.2.symm.trans hc₂.2)

theorem sum_suitCount {r : ℕ} (H : Finset (Card r)) : ∑ σ : Suit, suitCount H σ = H.card := by
  unfold suitCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext c
    simp
  · intro σ₁ _ σ₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    intro c hc₁ hc₂
    exact hne (hc₁.2.symm.trans hc₂.2)

theorem rankCount_mono {r : ℕ} {H s : Finset (Card r)} (hs : H ⊆ s) (k : Fin r) :
    rankCount H k ≤ rankCount s k :=
  Finset.card_le_card (Finset.filter_subset_filter _ hs)

theorem suitCount_mono {r : ℕ} {H s : Finset (Card r)} (hs : H ⊆ s) (σ : Suit) :
    suitCount H σ ≤ suitCount s σ :=
  Finset.card_le_card (Finset.filter_subset_filter _ hs)

/-! ### Exact 7-card characterizations (`containsHand_iff`) and inclusion/disjointness -/

theorem containsHand_highCard_iff {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ContainsHand r .highCard s ↔ True := by
  rw [containsHand_iff_subset, iff_true]
  obtain ⟨H, hHs, hH⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ s.card)
  exact ⟨H, hHs, hH, trivial⟩

theorem containsHand_onePair_iff {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ContainsHand r .onePair s ↔ ∃ k : Fin r, 2 ≤ rankCount s k := by
  rw [containsHand_iff_subset]
  constructor
  · rintro ⟨H, hHs, _, k, hk⟩
    exact ⟨k, hk.trans (rankCount_mono hHs k)⟩
  · rintro ⟨k, hk⟩
    let A := s.filter (fun c ↦ c.rank = k)
    obtain ⟨A₂, hA₂A, hA₂card⟩ := Finset.exists_subset_card_eq hk
    have hdisj : Disjoint A₂ (s \ A₂) := disjoint_sdiff_self_right
    have hrem : 3 ≤ (s \ A₂).card := by
      have hA₂s : A₂ ⊆ s := hA₂A.trans (Finset.filter_subset _ _)
      rw [Finset.card_sdiff_of_subset hA₂s, hs, hA₂card]
      omega
    obtain ⟨B, hBs, hBcard⟩ := Finset.exists_subset_card_eq hrem
    have hdisjAB : Disjoint A₂ B := Finset.disjoint_of_subset_right hBs hdisj
    refine ⟨A₂ ∪ B, Finset.union_subset (hA₂A.trans (Finset.filter_subset _ _))
      (hBs.trans Finset.sdiff_subset), ?_, k, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjAB, hA₂card, hBcard]
    · have hA₂sub : A₂ ⊆ (A₂ ∪ B).filter (fun c ↦ c.rank = k) := by
        intro c hc
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_union_left B hc, (Finset.mem_filter.mp (hA₂A hc)).2⟩
      exact hA₂card ▸ Finset.card_le_card hA₂sub

theorem containsHand_twoPair_iff {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ContainsHand r .twoPair s ↔
      (∃ k₁ : Fin r, ∃ k₂ : Fin r, k₁ ≠ k₂ ∧ 2 ≤ rankCount s k₁ ∧ 2 ≤ rankCount s k₂) ∨
        (∃ k : Fin r, 4 ≤ rankCount s k) := by
  rw [containsHand_iff_subset]
  constructor
  · rintro ⟨H, hHs, _, (⟨k₁, k₂, hne, hk₁, hk₂⟩ | ⟨k, hk⟩)⟩
    · exact Or.inl ⟨k₁, k₂, hne, hk₁.trans (rankCount_mono hHs k₁),
        hk₂.trans (rankCount_mono hHs k₂)⟩
    · exact Or.inr ⟨k, hk.trans (rankCount_mono hHs k)⟩
  · rintro (⟨k₁, k₂, hne, hk₁, hk₂⟩ | ⟨k, hk⟩)
    · obtain ⟨A₁, hA₁, hA₁card⟩ := Finset.exists_subset_card_eq hk₁
      obtain ⟨A₂, hA₂, hA₂card⟩ := Finset.exists_subset_card_eq hk₂
      have hdisj12 : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]
        intro c hc₁ hc₂
        have hc₁r := (Finset.mem_filter.mp (hA₁ hc₁)).2
        have hc₂r := (Finset.mem_filter.mp (hA₂ hc₂)).2
        exact hne (hc₁r.symm.trans hc₂r)
      have h12sub : A₁ ∪ A₂ ⊆ s :=
        Finset.union_subset (hA₁.trans (Finset.filter_subset _ _))
          (hA₂.trans (Finset.filter_subset _ _))
      have h12card : (A₁ ∪ A₂).card = 4 := by
        rw [Finset.card_union_of_disjoint hdisj12, hA₁card, hA₂card]
      have hrem : 1 ≤ (s \ (A₁ ∪ A₂)).card := by
        rw [Finset.card_sdiff_of_subset h12sub, hs, h12card]
        omega
      obtain ⟨B, hBs, hBcard⟩ := Finset.exists_subset_card_eq hrem
      have hdisjB : Disjoint (A₁ ∪ A₂) B :=
        Finset.disjoint_of_subset_right hBs disjoint_sdiff_self_right
      refine ⟨(A₁ ∪ A₂) ∪ B, Finset.union_subset h12sub (hBs.trans Finset.sdiff_subset), ?_,
        Or.inl ⟨k₁, k₂, hne, ?_, ?_⟩⟩
      · rw [Finset.card_union_of_disjoint hdisjB, h12card, hBcard]
      · have hsub : A₁ ⊆ ((A₁ ∪ A₂) ∪ B).filter (fun c ↦ c.rank = k₁) := fun c hc ↦
          Finset.mem_filter.mpr ⟨Finset.mem_union_left B (Finset.mem_union_left A₂ hc),
            (Finset.mem_filter.mp (hA₁ hc)).2⟩
        exact hA₁card ▸ Finset.card_le_card hsub
      · have hsub : A₂ ⊆ ((A₁ ∪ A₂) ∪ B).filter (fun c ↦ c.rank = k₂) := fun c hc ↦
          Finset.mem_filter.mpr ⟨Finset.mem_union_left B (Finset.mem_union_right A₁ hc),
            (Finset.mem_filter.mp (hA₂ hc)).2⟩
        exact hA₂card ▸ Finset.card_le_card hsub
    · obtain ⟨A, hA, hAcard⟩ := Finset.exists_subset_card_eq hk
      have hAsub : A ⊆ s := hA.trans (Finset.filter_subset _ _)
      have hrem : 1 ≤ (s \ A).card := by
        rw [Finset.card_sdiff_of_subset hAsub, hs, hAcard]
        omega
      obtain ⟨B, hBs, hBcard⟩ := Finset.exists_subset_card_eq hrem
      have hdisjB : Disjoint A B :=
        Finset.disjoint_of_subset_right hBs disjoint_sdiff_self_right
      refine ⟨A ∪ B, Finset.union_subset hAsub (hBs.trans Finset.sdiff_subset), ?_,
        Or.inr ⟨k, ?_⟩⟩
      · rw [Finset.card_union_of_disjoint hdisjB, hAcard, hBcard]
      · have hsub : A ⊆ (A ∪ B).filter (fun c ↦ c.rank = k) := fun c hc ↦
          Finset.mem_filter.mpr ⟨Finset.mem_union_left B hc, (Finset.mem_filter.mp (hA hc)).2⟩
        exact hAcard ▸ Finset.card_le_card hsub

theorem containsHand_threeOfAKind_iff {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ContainsHand r .threeOfAKind s ↔ ∃ k : Fin r, 3 ≤ rankCount s k := by
  rw [containsHand_iff_subset]
  constructor
  · rintro ⟨H, hHs, _, k, hk⟩
    exact ⟨k, hk.trans (rankCount_mono hHs k)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨A, hA, hAcard⟩ := Finset.exists_subset_card_eq hk
    have hAsub : A ⊆ s := hA.trans (Finset.filter_subset _ _)
    have hrem : 2 ≤ (s \ A).card := by
      rw [Finset.card_sdiff_of_subset hAsub, hs, hAcard]
      omega
    obtain ⟨B, hBs, hBcard⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint A B :=
      Finset.disjoint_of_subset_right hBs disjoint_sdiff_self_right
    refine ⟨A ∪ B, Finset.union_subset hAsub (hBs.trans Finset.sdiff_subset), ?_, k, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
    · have hsub : A ⊆ (A ∪ B).filter (fun c ↦ c.rank = k) := fun c hc ↦
        Finset.mem_filter.mpr ⟨Finset.mem_union_left B hc, (Finset.mem_filter.mp (hA hc)).2⟩
      exact hAcard ▸ Finset.card_le_card hsub

theorem containsHand_fullHouse_iff {r : ℕ} {s : Finset (Card r)} :
    ContainsHand r .fullHouse s ↔
      ∃ k₁ : Fin r, ∃ k₂ : Fin r, k₁ ≠ k₂ ∧ 3 ≤ rankCount s k₁ ∧ 2 ≤ rankCount s k₂ := by
  rw [containsHand_iff_subset]
  constructor
  · rintro ⟨H, hHs, _, k₁, k₂, hne, hk₁, hk₂⟩
    exact ⟨k₁, k₂, hne, hk₁.trans (rankCount_mono hHs k₁), hk₂.trans (rankCount_mono hHs k₂)⟩
  · rintro ⟨k₁, k₂, hne, hk₁, hk₂⟩
    obtain ⟨A₁, hA₁, hA₁card⟩ := Finset.exists_subset_card_eq hk₁
    obtain ⟨A₂, hA₂, hA₂card⟩ := Finset.exists_subset_card_eq hk₂
    have hdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      exact hne ((Finset.mem_filter.mp (hA₁ hc₁)).2.symm.trans (Finset.mem_filter.mp (hA₂ hc₂)).2)
    refine ⟨A₁ ∪ A₂, Finset.union_subset (hA₁.trans (Finset.filter_subset _ _))
      (hA₂.trans (Finset.filter_subset _ _)), ?_, k₁, k₂, hne, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hA₁card, hA₂card]
    · have hsub : A₁ ⊆ (A₁ ∪ A₂).filter (fun c ↦ c.rank = k₁) := fun c hc ↦
        Finset.mem_filter.mpr ⟨Finset.mem_union_left A₂ hc, (Finset.mem_filter.mp (hA₁ hc)).2⟩
      exact hA₁card ▸ Finset.card_le_card hsub
    · have hsub : A₂ ⊆ (A₁ ∪ A₂).filter (fun c ↦ c.rank = k₂) := fun c hc ↦
        Finset.mem_filter.mpr ⟨Finset.mem_union_right A₁ hc, (Finset.mem_filter.mp (hA₂ hc)).2⟩
      exact hA₂card ▸ Finset.card_le_card hsub

theorem containsHand_fourOfAKind_iff {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ContainsHand r .fourOfAKind s ↔ ∃ k : Fin r, 4 ≤ rankCount s k := by
  rw [containsHand_iff_subset]
  constructor
  · rintro ⟨H, hHs, _, k, hk⟩
    exact ⟨k, hk.trans (rankCount_mono hHs k)⟩
  · rintro ⟨k, hk⟩
    obtain ⟨A, hA, hAcard⟩ := Finset.exists_subset_card_eq hk
    have hAsub : A ⊆ s := hA.trans (Finset.filter_subset _ _)
    have hrem : 1 ≤ (s \ A).card := by
      rw [Finset.card_sdiff_of_subset hAsub, hs, hAcard]
      omega
    obtain ⟨B, hBs, hBcard⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint A B :=
      Finset.disjoint_of_subset_right hBs disjoint_sdiff_self_right
    refine ⟨A ∪ B, Finset.union_subset hAsub (hBs.trans Finset.sdiff_subset), ?_, k, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
    · have hsub : A ⊆ (A ∪ B).filter (fun c ↦ c.rank = k) := fun c hc ↦
        Finset.mem_filter.mpr ⟨Finset.mem_union_left B hc, (Finset.mem_filter.mp (hA hc)).2⟩
      exact hAcard ▸ Finset.card_le_card hsub

theorem containsHand_flush_iff {r : ℕ} {s : Finset (Card r)} :
    ContainsHand r .flush s ↔ ∃ σ : Suit, 5 ≤ suitCount s σ := by
  rw [containsHand_iff_subset]
  constructor
  · rintro ⟨H, hHs, _, σ, hσ⟩
    exact ⟨σ, hσ ▸ suitCount_mono hHs σ⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨H, hH, hHcard⟩ := Finset.exists_subset_card_eq hσ
    refine ⟨H, hH.trans (Finset.filter_subset _ _), hHcard, σ, ?_⟩
    have hfilt : H.filter (fun c ↦ c.suit = σ) = H := by
      ext c
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hc
      exact (Finset.mem_filter.mp (hH hc)).2
    rw [suitCount_def, hfilt, hHcard]

theorem containsHand_straight_iff {r : ℕ} {s : Finset (Card r)} :
    ContainsHand r .straight s ↔
      ∃ R : Finset (Fin r), IsStraightRanks r R ∧ R ⊆ s.image Card.rank := by
  rw [containsHand_iff_subset]
  constructor
  · rintro ⟨H, hHs, _, hH⟩
    exact ⟨H.image Card.rank, hH, Finset.image_subset_image hHs⟩
  · rintro ⟨R, hR, hRs⟩
    have hRcard : R.card = 5 := card_eq_five_of_isStraightRanks hR
    have hex : ∀ k ∈ R, ∃ c ∈ s, c.rank = k := fun k hk ↦ by
      simpa [Finset.mem_image] using hRs hk
    choose f hf using hex
    let H := R.attach.image (fun k ↦ f k.1 k.2)
    have hinj : Function.Injective (fun k : {k // k ∈ R} ↦ f k.1 k.2) := by
      intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq
      have hrk := congrArg Card.rank heq
      rw [(hf k₁ hk₁).2, (hf k₂ hk₂).2] at hrk
      exact Subtype.ext hrk
    have hHcard : H.card = 5 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hRcard]
    have hHs : H ⊆ s := by
      intro c hc
      rw [Finset.mem_image] at hc
      rcases hc with ⟨⟨k, hk⟩, _, rfl⟩
      exact (hf k hk).1
    have hHim : H.image Card.rank = R := by
      ext k
      simp only [H, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨c, ⟨k', hk', rfl⟩, rfl⟩
        rw [(hf k' hk').2]
        exact hk'
      · intro hk
        exact ⟨f k hk, ⟨k, hk, rfl⟩, (hf k hk).2⟩
    refine ⟨H, hHs, hHcard, ?_⟩
    rw [IsFiveCardType, hHim]
    exact hR

theorem containsHand_straightFlush_iff {r : ℕ} {s : Finset (Card r)} :
    ContainsHand r .straightFlush s ↔
      ∃ σ : Suit, ∃ R : Finset (Fin r),
        IsStraightRanks r R ∧ R ⊆ (s.filter (fun c ↦ c.suit = σ)).image Card.rank := by
  rw [containsHand_iff_subset]
  constructor
  · rintro ⟨H, hHs, hHcard, hst, σ, hσ⟩
    refine ⟨σ, H.image Card.rank, hst, ?_⟩
    apply Finset.image_subset_image
    intro c hc
    have hcard_eq : (H.filter (fun c ↦ c.suit = σ)).card = H.card := by
      rw [← suitCount_def, hσ, hHcard]
    have hfilt : H.filter (fun c ↦ c.suit = σ) = H :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard_eq.symm)
    have hc' : c ∈ H.filter (fun c ↦ c.suit = σ) := hfilt.symm ▸ hc
    exact Finset.mem_filter.mpr ⟨hHs hc, (Finset.mem_filter.mp hc').2⟩
  · rintro ⟨σ, R, hR, hRs⟩
    let H := R.image (fun k ↦ (⟨k, σ⟩ : Card r))
    have hinj : Function.Injective (fun k : Fin r ↦ (⟨k, σ⟩ : Card r)) := fun k₁ k₂ h ↦
      congrArg Card.rank h
    have hHcard : H.card = 5 := by
      rw [Finset.card_image_of_injective _ hinj, card_eq_five_of_isStraightRanks hR]
    have hHs : H ⊆ s := by
      intro c hc
      rw [Finset.mem_image] at hc
      rcases hc with ⟨k, hkR, rfl⟩
      obtain ⟨c', hc', hc'rk⟩ := Finset.mem_image.mp (hRs hkR)
      rw [Finset.mem_filter] at hc'
      have hce : c' = ⟨k, σ⟩ := by
        ext
        · exact congrArg Fin.val hc'rk
        · exact hc'.2
      exact hce ▸ hc'.1
    have hHim : H.image Card.rank = R := by
      ext k
      simp [H]
    have hsuit : suitCount H σ = 5 := by
      rw [suitCount_def]
      have hfilt : H.filter (fun c ↦ c.suit = σ) = H := by
        ext c
        simp only [H, Finset.mem_filter, Finset.mem_image, and_iff_left_iff_imp]
        rintro ⟨k, _, rfl⟩
        rfl
      rw [hfilt, hHcard]
    exact ⟨H, hHs, hHcard, hHim ▸ hR, σ, hsuit⟩

/-! ### Structural containment and disjointness lemmas for 7-card hands -/

theorem containsHand_fullHouse_implies_threeOfAKind {r : ℕ} {s : Finset (Card r)}
    (hs : s.card = 7) (h : ContainsHand r .fullHouse s) : ContainsHand r .threeOfAKind s := by
  rw [containsHand_fullHouse_iff] at h
  rw [containsHand_threeOfAKind_iff hs]
  rcases h with ⟨k₁, _, _, hk₁, _⟩
  exact ⟨k₁, hk₁⟩

theorem containsHand_fourOfAKind_implies_threeOfAKind {r : ℕ} {s : Finset (Card r)}
    (hs : s.card = 7) (h : ContainsHand r .fourOfAKind s) : ContainsHand r .threeOfAKind s := by
  rw [containsHand_fourOfAKind_iff hs] at h
  rw [containsHand_threeOfAKind_iff hs]
  rcases h with ⟨k, hk⟩
  exact ⟨k, by omega⟩

theorem containsHand_fourOfAKind_implies_twoPair {r : ℕ} {s : Finset (Card r)}
    (hs : s.card = 7) (h : ContainsHand r .fourOfAKind s) : ContainsHand r .twoPair s := by
  rw [containsHand_fourOfAKind_iff hs] at h
  rw [containsHand_twoPair_iff hs]
  exact Or.inr h

theorem containsHand_fullHouse_implies_twoPair {r : ℕ} {s : Finset (Card r)}
    (hs : s.card = 7) (h : ContainsHand r .fullHouse s) : ContainsHand r .twoPair s := by
  rw [containsHand_fullHouse_iff] at h
  rw [containsHand_twoPair_iff hs]
  rcases h with ⟨k₁, k₂, hne, hk₁, hk₂⟩
  exact Or.inl ⟨k₁, k₂, hne, by omega, hk₂⟩

theorem containsHand_twoPair_implies_onePair {r : ℕ} {s : Finset (Card r)}
    (hs : s.card = 7) (h : ContainsHand r .twoPair s) : ContainsHand r .onePair s := by
  rw [containsHand_twoPair_iff hs] at h
  rw [containsHand_onePair_iff hs]
  rcases h with ⟨k₁, _, _, hk₁, _⟩ | ⟨k, hk⟩
  · exact ⟨k₁, hk₁⟩
  · exact ⟨k, by omega⟩

theorem containsHand_threeOfAKind_implies_onePair {r : ℕ} {s : Finset (Card r)}
    (hs : s.card = 7) (h : ContainsHand r .threeOfAKind s) : ContainsHand r .onePair s := by
  rw [containsHand_threeOfAKind_iff hs] at h
  rw [containsHand_onePair_iff hs]
  rcases h with ⟨k, hk⟩
  exact ⟨k, by omega⟩

theorem containsHand_straightFlush_implies_straight {r : ℕ} {s : Finset (Card r)}
    (h : ContainsHand r .straightFlush s) : ContainsHand r .straight s := by
  rw [containsHand_straightFlush_iff] at h
  rw [containsHand_straight_iff]
  rcases h with ⟨σ, R, hR, hRs⟩
  exact ⟨R, hR, hRs.trans (Finset.image_subset_image (Finset.filter_subset _ _))⟩

theorem containsHand_straightFlush_implies_flush {r : ℕ} {s : Finset (Card r)}
    (h : ContainsHand r .straightFlush s) : ContainsHand r .flush s := by
  rw [containsHand_straightFlush_iff] at h
  rw [containsHand_flush_iff]
  rcases h with ⟨σ, R, hR, hRs⟩
  refine ⟨σ, ?_⟩
  have hcard5 : R.card = 5 := card_eq_five_of_isStraightRanks hR
  calc
    5 = R.card := hcard5.symm
    _ ≤ ((s.filter (fun c ↦ c.suit = σ)).image Card.rank).card := Finset.card_le_card hRs
    _ ≤ (s.filter (fun c ↦ c.suit = σ)).card := Finset.card_image_le

theorem card_image_rank_ge_five_of_straight {r : ℕ} {s : Finset (Card r)}
    (h : ContainsHand r .straight s) : 5 ≤ (s.image Card.rank).card := by
  rw [containsHand_straight_iff] at h
  rcases h with ⟨R, hR, hRs⟩
  calc
    5 = R.card := (card_eq_five_of_isStraightRanks hR).symm
    _ ≤ (s.image Card.rank).card := Finset.card_le_card hRs

theorem card_image_rank_ge_five_of_flush {r : ℕ} {s : Finset (Card r)}
    (h : ContainsHand r .flush s) : 5 ≤ (s.image Card.rank).card := by
  rw [containsHand_flush_iff] at h
  rcases h with ⟨σ, hσ⟩
  have hinj : Set.InjOn Card.rank (s.filter (fun c ↦ c.suit = σ) : Set (Card r)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
    ext
    · exact congrArg Fin.val heq
    · exact hc₁.2.trans hc₂.2.symm
  calc
    5 ≤ (s.filter (fun c ↦ c.suit = σ)).card := hσ
    _ = ((s.filter (fun c ↦ c.suit = σ)).image Card.rank).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (s.image Card.rank).card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))

theorem card_image_rank_le_four_of_fullHouse {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7)
    (h : ContainsHand r .fullHouse s) : (s.image Card.rank).card ≤ 4 := by
  rw [containsHand_fullHouse_iff] at h
  rcases h with ⟨k₁, k₂, hne, hk₁, hk₂⟩
  let R := s.image Card.rank
  have hk₁R : k₁ ∈ R := by
    have hpos : 0 < (s.filter (fun c ↦ c.rank = k₁)).card := by rw [← rankCount_def]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hc
    exact Finset.mem_image.mpr ⟨c, hc.1, hc.2⟩
  have hk₂R : k₂ ∈ R := by
    have hpos : 0 < (s.filter (fun c ↦ c.rank = k₂)).card := by rw [← rankCount_def]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hc
    exact Finset.mem_image.mpr ⟨c, hc.1, hc.2⟩
  have hpart : s.card = ∑ k ∈ R, rankCount s k := by
    rw [← sum_rankCount s]
    symm
    apply Finset.sum_subset (Finset.subset_univ R)
    intro k _ hkR
    rw [rankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc heq
    exact hkR (Finset.mem_image.mpr ⟨c, hc, heq⟩)
  have hge1 : ∀ k ∈ R, 1 ≤ rankCount s k := fun k hk ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
  have hrest : (R \ {k₁, k₂}).card ≤ ∑ k ∈ R \ {k₁, k₂}, rankCount s k := by
    calc
      (R \ {k₁, k₂}).card = ∑ _ ∈ R \ {k₁, k₂}, 1 := by simp
      _ ≤ ∑ k ∈ R \ {k₁, k₂}, rankCount s k :=
            Finset.sum_le_sum (fun k hk ↦ hge1 k (Finset.sdiff_subset hk))
  have h12sub : {k₁, k₂} ⊆ R := Finset.insert_subset hk₁R (Finset.singleton_subset_iff.mpr hk₂R)
  have hsum : rankCount s k₁ + rankCount s k₂ + ∑ k ∈ R \ {k₁, k₂}, rankCount s k = 7 := by
    rw [← hs, hpart, ← Finset.sum_sdiff h12sub, Finset.sum_pair hne]
    ring
  have hRcard : R.card = 2 + (R \ {k₁, k₂}).card := by
    rw [← Finset.card_sdiff_add_card_inter R {k₁, k₂},
      Finset.inter_eq_right.mpr h12sub, Finset.card_pair hne]
    ring
  change R.card ≤ 4
  omega

theorem card_image_rank_le_four_of_fourOfAKind {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7)
    (h : ContainsHand r .fourOfAKind s) : (s.image Card.rank).card ≤ 4 := by
  rw [containsHand_fourOfAKind_iff hs] at h
  rcases h with ⟨k₀, hk₀⟩
  let R := s.image Card.rank
  have hk₀R : k₀ ∈ R := by
    have hpos : 0 < (s.filter (fun c ↦ c.rank = k₀)).card := by rw [← rankCount_def]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hc
    exact Finset.mem_image.mpr ⟨c, hc.1, hc.2⟩
  have hpart : s.card = ∑ k ∈ R, rankCount s k := by
    rw [← sum_rankCount s]
    symm
    apply Finset.sum_subset (Finset.subset_univ R)
    intro k _ hkR
    rw [rankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc heq
    exact hkR (Finset.mem_image.mpr ⟨c, hc, heq⟩)
  have hge1 : ∀ k ∈ R, 1 ≤ rankCount s k := fun k hk ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
  have hrest : (R \ {k₀}).card ≤ ∑ k ∈ R \ {k₀}, rankCount s k := by
    calc
      (R \ {k₀}).card = ∑ _ ∈ R \ {k₀}, 1 := by simp
      _ ≤ ∑ k ∈ R \ {k₀}, rankCount s k :=
            Finset.sum_le_sum (fun k hk ↦ hge1 k (Finset.sdiff_subset hk))
  have hsub : {k₀} ⊆ R := Finset.singleton_subset_iff.mpr hk₀R
  have hsum : rankCount s k₀ + ∑ k ∈ R \ {k₀}, rankCount s k = 7 := by
    rw [← hs, hpart, ← Finset.sum_sdiff hsub, Finset.sum_singleton]
    ring
  have hRcard : R.card = 1 + (R \ {k₀}).card := by
    rw [← Finset.card_sdiff_add_card_inter R {k₀},
      Finset.inter_eq_right.mpr hsub, Finset.card_singleton]
    ring
  change R.card ≤ 4
  omega

theorem not_fullHouse_of_straight {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7)
    (hst : ContainsHand r .straight s) : ¬ ContainsHand r .fullHouse s := fun hfh ↦ by
  have h1 := card_image_rank_ge_five_of_straight hst
  have h2 := card_image_rank_le_four_of_fullHouse hs hfh
  omega

theorem not_fourOfAKind_of_straight {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7)
    (hst : ContainsHand r .straight s) : ¬ ContainsHand r .fourOfAKind s := fun h4x ↦ by
  have h1 := card_image_rank_ge_five_of_straight hst
  have h2 := card_image_rank_le_four_of_fourOfAKind hs h4x
  omega

theorem not_fullHouse_of_flush {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7)
    (hfl : ContainsHand r .flush s) : ¬ ContainsHand r .fullHouse s := fun hfh ↦ by
  have h1 := card_image_rank_ge_five_of_flush hfl
  have h2 := card_image_rank_le_four_of_fullHouse hs hfh
  omega

theorem not_fourOfAKind_of_flush {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7)
    (hfl : ContainsHand r .flush s) : ¬ ContainsHand r .fourOfAKind s := fun h4x ↦ by
  have h1 := card_image_rank_ge_five_of_flush hfl
  have h2 := card_image_rank_le_four_of_fourOfAKind hs h4x
  omega

end

end Papers.arxiv_2511_06145
