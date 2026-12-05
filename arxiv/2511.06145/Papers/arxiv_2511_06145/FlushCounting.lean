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

public import Papers.arxiv_2511_06145.Defs
public import Papers.arxiv_2511_06145.StraightCounting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counting Flush and Straight-Flush Hands

Exact enumeration of 7-card flush and straight-flush hands in a 4-suit, `r`-rank deck,
together with the `r = 5` equivalence between flushes and straight flushes.

## Main declarations

- `Papers.arxiv_2511_06145.flush_suit_unique`: uniqueness of a 5+-card suit in a 7-card hand.
- `Papers.arxiv_2511_06145.containsHand_straightFlush_of_flush_iff`: reduction of straight-flush
  containment inside a flush hand to straight containment in the flush suit's ranks.
- `Papers.arxiv_2511_06145.freq_flush`, `Papers.arxiv_2511_06145.freq_straightFlush`:
  exact inclusive frequencies of flushes and straight flushes for all `r : ℕ`.
- `Papers.arxiv_2511_06145.containsHand_five_flush_iff_straightFlush`,
  `Papers.arxiv_2511_06145.freq_five_flush_eq_straightFlush`: equivalence at `r = 5`.
- `Papers.arxiv_2511_06145.royalFlushRanks`, `Papers.arxiv_2511_06145.IsRoyalFlush`,
  `Papers.arxiv_2511_06145.isRoyalFlush_implies_straightFlush`,
  `Papers.arxiv_2511_06145.containsHand_royalFlush_implies_straightFlush`: royal-flush
  specialization of straight flushes (Paper Footnote 1).
- `Papers.arxiv_2511_06145.sevenCardHands_nonempty_of_ge_two`,
  `Papers.arxiv_2511_06145.exists_containsHand_of_ge_five`: intended-domain non-vacuity
  witnesses for 7-card hands and all nine hand types.

## Source correspondence

- `poker_arxiv.tex` (`arXiv:2511.06145v1`), Section 2 (Footnote 1),
  Section 3, and Section 4 (Table 2, `SF` and `FL` rows).

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2511_06145

public section

/-- A 7-card hand can have at most one suit with at least 5 cards. -/
theorem flush_suit_unique {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7)
    {σ₁ σ₂ : Suit} (h₁ : 5 ≤ suitCount s σ₁) (h₂ : 5 ≤ suitCount s σ₂) : σ₁ = σ₂ := by
  by_contra hne
  have hsub : ({σ₁, σ₂} : Finset Suit) ⊆ Finset.univ := Finset.subset_univ _
  have hle : ∑ σ ∈ ({σ₁, σ₂} : Finset Suit), suitCount s σ ≤ ∑ σ : Suit, suitCount s σ :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne, sum_suitCount, hs] at hle
  omega

/-- In a 7-card hand with at least 5 cards of suit `σ`, straight-flush containment reduces
to straight containment within the ranks of suit `σ`. -/
theorem containsHand_straightFlush_of_flush_iff {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7)
    {σ : Suit} (hσ : 5 ≤ suitCount s σ) :
    ContainsHand r .straightFlush s ↔
      HasStraightSubset r ((s.filter (fun c ↦ c.suit = σ)).image Card.rank) := by
  rw [containsHand_straightFlush_iff_hasStraightSubset]
  constructor
  · rintro ⟨τ, hτ⟩
    have hτ5 : 5 ≤ suitCount s τ := by
      rw [hasStraightSubset_iff] at hτ
      rcases hτ with ⟨R, hR, hRs⟩
      calc
        5 = R.card := (card_eq_five_of_isStraightRanks hR).symm
        _ ≤ ((s.filter (fun c ↦ c.suit = τ)).image Card.rank).card := Finset.card_le_card hRs
        _ ≤ suitCount s τ := Finset.card_image_le
    exact flush_suit_unique hs hτ5 hσ ▸ hτ
  · intro h
    exact ⟨σ, h⟩

/-! ### Decomposition of flush hands into `(A, B)` pairs -/

/-- Cards in the 4-suit, `r`-rank deck whose suit is not `σ`. -/
@[expose] def offSuit (r : ℕ) (σ : Suit) : Finset (Card r) :=
  (Finset.univ : Finset (Card r)).filter (fun c ↦ c.suit ≠ σ)

theorem offSuit_def (r : ℕ) (σ : Suit) :
    offSuit r σ = (Finset.univ : Finset (Card r)).filter (fun c ↦ c.suit ≠ σ) := rfl

@[simp]
theorem mem_offSuit {r : ℕ} {σ : Suit} {c : Card r} :
    c ∈ offSuit r σ ↔ c.suit ≠ σ := by
  simp [offSuit]

private theorem card_suit_erase (σ : Suit) :
    ((Finset.univ : Finset Suit).erase σ).card = 3 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ, card_suit]

/-- Number of cards in the deck whose suit differs from `σ`. -/
theorem card_offSuit (r : ℕ) (σ : Suit) : (offSuit r σ).card = 3 * r := by
  let S := (Finset.univ : Finset (Fin r)) ×ˢ ((Finset.univ : Finset Suit).erase σ)
  have hScard : S.card = 3 * r := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_suit_erase]
    ring
  rw [← hScard]
  symm
  refine Finset.card_bij (fun p _ ↦ (⟨p.1, p.2⟩ : Card r)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ ?_) (fun c hc ↦ ?_)
  · simp only [S, Finset.mem_product, Finset.mem_erase] at hp
    simp only [offSuit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp.2.1
  · ext
    · exact congrArg (fun c ↦ c.rank.val) h
    · exact congrArg Card.suit h
  · simp only [offSuit, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨(c.rank, c.suit), ?_, by ext <;> rfl⟩
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact hc

/-- Combine a rank set `A` in suit `σ` with an off-suit card set `B` into a single hand. -/
@[expose] def mkFlushHand {r : ℕ} (σ : Suit) (A : Finset (Fin r)) (B : Finset (Card r)) :
    Finset (Card r) :=
  A.image (fun x ↦ (⟨x, σ⟩ : Card r)) ∪ B

theorem mkFlushHand_def {r : ℕ} (σ : Suit) (A : Finset (Fin r)) (B : Finset (Card r)) :
    mkFlushHand σ A B = A.image (fun x ↦ (⟨x, σ⟩ : Card r)) ∪ B := rfl

private theorem mkFlushHand_disjoint {r : ℕ} {σ : Suit} {A : Finset (Fin r)}
    {B : Finset (Card r)} (hB : B ⊆ offSuit r σ) :
    Disjoint (A.image (fun x ↦ (⟨x, σ⟩ : Card r))) B := by
  rw [Finset.disjoint_left]
  intro c hcA hcB
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hcA
  exact (Finset.mem_filter.mp (hB hcB)).2 rfl

private theorem card_image_suit (r : ℕ) (σ : Suit) (A : Finset (Fin r)) :
    (A.image (fun x ↦ (⟨x, σ⟩ : Card r))).card = A.card :=
  Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Card.rank h)

/-- Cardinality of `mkFlushHand σ A B` when `B ⊆ offSuit r σ`. -/
theorem mkFlushHand_card {r : ℕ} {σ : Suit} {A : Finset (Fin r)}
    {B : Finset (Card r)} (hB : B ⊆ offSuit r σ) :
    (mkFlushHand σ A B).card = A.card + B.card := by
  rw [mkFlushHand, Finset.card_union_of_disjoint (mkFlushHand_disjoint hB), card_image_suit]

/-- Cards of suit `σ` inside `mkFlushHand σ A B` when `B ⊆ offSuit r σ`. -/
theorem mkFlushHand_filter_suit {r : ℕ} {σ : Suit} {A : Finset (Fin r)}
    {B : Finset (Card r)} (hB : B ⊆ offSuit r σ) :
    (mkFlushHand σ A B).filter (fun c ↦ c.suit = σ) =
      A.image (fun x ↦ (⟨x, σ⟩ : Card r)) := by
  ext c
  simp only [mkFlushHand, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(⟨x, hx, rfl⟩ | hcB), hsuit⟩
    · exact ⟨x, hx, rfl⟩
    · exact absurd hsuit (Finset.mem_filter.mp (hB hcB)).2
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Or.inl ⟨x, hx, rfl⟩, rfl⟩

/-- Off-suit cards inside `mkFlushHand σ A B` when `B ⊆ offSuit r σ`. -/
theorem mkFlushHand_filter_ne_suit {r : ℕ} {σ : Suit} {A : Finset (Fin r)}
    {B : Finset (Card r)} (hB : B ⊆ offSuit r σ) :
    (mkFlushHand σ A B).filter (fun c ↦ c.suit ≠ σ) = B := by
  ext c
  simp only [mkFlushHand, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨(⟨x, _, rfl⟩ | hcB), hne⟩
    · exact absurd rfl hne
    · exact hcB
  · intro hcB
    exact ⟨Or.inr hcB, (Finset.mem_filter.mp (hB hcB)).2⟩

/-- Number of cards of suit `σ` in `mkFlushHand σ A B`. -/
theorem mkFlushHand_suitCount {r : ℕ} {σ : Suit} {A : Finset (Fin r)}
    {B : Finset (Card r)} (hB : B ⊆ offSuit r σ) :
    suitCount (mkFlushHand σ A B) σ = A.card := by
  rw [suitCount_def, mkFlushHand_filter_suit hB, card_image_suit]

/-- Rank set of the `σ`-suited cards in `mkFlushHand σ A B`. -/
theorem mkFlushHand_suit_ranks {r : ℕ} {σ : Suit} {A : Finset (Fin r)}
    {B : Finset (Card r)} (hB : B ⊆ offSuit r σ) :
    ((mkFlushHand σ A B).filter (fun c ↦ c.suit = σ)).image Card.rank = A := by
  rw [mkFlushHand_filter_suit hB]
  ext x
  simp

/-- Rank set of `mkFlushHand σ A B`. -/
theorem mkFlushHand_image_rank {r : ℕ} (σ : Suit) (A : Finset (Fin r))
    (B : Finset (Card r)) :
    (mkFlushHand σ A B).image Card.rank = A ∪ B.image Card.rank := by
  rw [mkFlushHand, Finset.image_union]
  congr 1
  ext x
  simp

/-- Rank multiplicity of `x` in `mkFlushHand σ A B`. -/
theorem mkFlushHand_rankCount {r : ℕ} {σ : Suit} {A : Finset (Fin r)}
    {B : Finset (Card r)} (hB : B ⊆ offSuit r σ) (x : Fin r) :
    rankCount (mkFlushHand σ A B) x = (if x ∈ A then 1 else 0) + rankCount B x := by
  rw [rankCount_def, mkFlushHand, Finset.filter_union]
  have hdisj : Disjoint ((A.image (fun y ↦ (⟨y, σ⟩ : Card r))).filter (fun c ↦ c.rank = x))
      (B.filter (fun c ↦ c.rank = x)) :=
    (mkFlushHand_disjoint hB).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.card_union_of_disjoint hdisj, rankCount_def B x]
  congr 1
  by_cases hx : x ∈ A
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
    have heq : (A.image (fun y ↦ (⟨y, σ⟩ : Card r))).filter (fun c ↦ c.rank = x) =
        {⟨x, σ⟩} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨y, _, rfl⟩, rfl⟩; rfl
      · rintro rfl; exact ⟨⟨x, hx, rfl⟩, rfl⟩
    rw [heq, Finset.card_singleton]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro c hc heq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    exact hx (heq ▸ hy)

/-- Pairs `(A, B)` with `|A| = k` and `B ⊆ offSuit r σ` of cardinality `7 - k`. -/
@[expose] def flushPairs (r : ℕ) (σ : Suit) (k : ℕ) :
    Finset ((_ : Finset (Fin r)) × Finset (Card r)) :=
  ((Finset.univ : Finset (Fin r)).powersetCard k).sigma
    (fun _A ↦ (offSuit r σ).powersetCard (7 - k))

theorem flushPairs_def (r : ℕ) (σ : Suit) (k : ℕ) :
    flushPairs r σ k = ((Finset.univ : Finset (Fin r)).powersetCard k).sigma
      (fun _A ↦ (offSuit r σ).powersetCard (7 - k)) := rfl

@[simp]
theorem mem_flushPairs {r : ℕ} {σ : Suit} {k : ℕ} {p : (_ : Finset (Fin r)) × Finset (Card r)} :
    p ∈ flushPairs r σ k ↔ p.1.card = k ∧ p.2 ⊆ offSuit r σ ∧ p.2.card = 7 - k := by
  simp [flushPairs, Finset.mem_sigma, Finset.mem_powersetCard]

private theorem card_filter_suitCount_eq {r k : ℕ} (hk : k ≤ 7) (σ : Suit)
    (Q : Finset (Card r) → Prop) [DecidablePred Q] :
    ((SevenCardHands r).filter (fun s ↦ suitCount s σ = k ∧ Q s)).card =
      ((flushPairs r σ k).filter (fun p ↦ Q (mkFlushHand σ p.1 p.2))).card := by
  symm
  refine Finset.card_bij (fun p _ ↦ mkFlushHand σ p.1 p.2) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun s hs ↦ ?_)
  · simp only [flushPairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hp
    rcases hp with ⟨⟨hA, hBsub, hBcard⟩, hQ⟩
    simp only [Finset.mem_filter, mem_sevenCardHands]
    refine ⟨?_, mkFlushHand_suitCount hBsub ▸ hA, hQ⟩
    rw [mkFlushHand_card hBsub, hA, hBcard]
    omega
  · simp only [flushPairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hp₁ hp₂
    have hAeq : p₁.1 = p₂.1 := by
      have h1 := mkFlushHand_suit_ranks (A := p₁.1) hp₁.1.2.1
      have h2 := mkFlushHand_suit_ranks (A := p₂.1) hp₂.1.2.1
      rw [← h1, ← h2, heq]
    have hBeq : p₁.2 = p₂.2 := by
      have h1 := mkFlushHand_filter_ne_suit (A := p₁.1) hp₁.1.2.1
      have h2 := mkFlushHand_filter_ne_suit (A := p₂.1) hp₂.1.2.1
      rw [← h1, ← h2, heq]
    rcases p₁ with ⟨A₁, B₁⟩
    rcases p₂ with ⟨A₂, B₂⟩
    dsimp only at hAeq hBeq
    subst hAeq; subst hBeq; rfl
  · simp only [Finset.mem_filter, mem_sevenCardHands] at hs
    rcases hs with ⟨hscard, hsuit, hQ⟩
    let A := (s.filter (fun c ↦ c.suit = σ)).image Card.rank
    let B := s.filter (fun c ↦ c.suit ≠ σ)
    have hinj : Set.InjOn Card.rank (s.filter (fun c ↦ c.suit = σ) : Set (Card r)) := by
      intro c₁ hc₁ c₂ hc₂ h
      rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
      ext
      · exact congrArg Fin.val h
      · exact hc₁.2.trans hc₂.2.symm
    have hAcard : A.card = k := by
      rw [Finset.card_image_of_injOn hinj, ← suitCount_def, hsuit]
    have hBsub : B ⊆ offSuit r σ := by
      intro c hc
      rw [Finset.mem_filter] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩
    have hs_eq : mkFlushHand σ A B = s := by
      ext c
      simp only [mkFlushHand, A, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro (⟨x, ⟨c', ⟨hc's, hc'σ⟩, rfl⟩, rfl⟩ | ⟨hcs, _⟩)
        · convert hc's
          exact hc'σ.symm
        · exact hcs
      · intro hcs
        by_cases hcσ : c.suit = σ
        · left
          refine ⟨c.rank, ⟨c, ⟨hcs, hcσ⟩, rfl⟩, ?_⟩
          ext <;> simp [hcσ]
        · exact Or.inr ⟨hcs, hcσ⟩
    have hBcard : B.card = 7 - k := by
      have htot := mkFlushHand_card (A := A) hBsub
      rw [hs_eq, hscard, hAcard] at htot
      omega
    refine ⟨⟨A, B⟩, ?_, hs_eq⟩
    simp only [flushPairs, Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨⟨hAcard, hBsub, hBcard⟩, hs_eq.symm ▸ hQ⟩

/-- Exact decomposition of flush hands satisfying `Q` by flush suit and flush-suit size
`k ∈ {5, 6, 7}`. -/
theorem card_filter_flush_decomp {r : ℕ} (Q : Finset (Card r) → Prop) [DecidablePred Q] :
    ((SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧ Q s)).card =
      ∑ σ : Suit, ((((flushPairs r σ 5).filter (fun p ↦ Q (mkFlushHand σ p.1 p.2))).card +
        ((flushPairs r σ 6).filter (fun p ↦ Q (mkFlushHand σ p.1 p.2))).card) +
        ((flushPairs r σ 7).filter (fun p ↦ Q (mkFlushHand σ p.1 p.2))).card) := by
  let F := (SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧ Q s)
  let Fσ : Suit → Finset (Finset (Card r)) := fun σ ↦
    (SevenCardHands r).filter (fun s ↦ 5 ≤ suitCount s σ ∧ Q s)
  have hFeq : F = Finset.univ.biUnion Fσ := by
    ext s
    simp only [F, Fσ, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      containsHand_flush_iff]
    tauto
  have hdisj : ((Finset.univ : Finset Suit) : Set Suit).PairwiseDisjoint Fσ := by
    intro σ₁ _ σ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Fσ, Finset.mem_filter, mem_sevenCardHands] at hs₁ hs₂
    exact hne (flush_suit_unique hs₁.1 hs₁.2.1 hs₂.2.1)
  change F.card = _
  rw [hFeq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
  let Fk : ℕ → Finset (Finset (Card r)) := fun k ↦
    (SevenCardHands r).filter (fun s ↦ suitCount s σ = k ∧ Q s)
  have hFσ_eq : Fσ σ = (Fk 5 ∪ Fk 6) ∪ Fk 7 := by
    ext s
    simp only [Fσ, Fk, Finset.mem_union, Finset.mem_filter, mem_sevenCardHands]
    constructor
    · rintro ⟨hs7, h5, hQ⟩
      have hle : suitCount s σ ≤ 7 := by
        rw [← hs7]
        exact Finset.card_filter_le _ _
      have hk : suitCount s σ = 5 ∨ suitCount s σ = 6 ∨ suitCount s σ = 7 := by omega
      rcases hk with h | h | h
      · exact Or.inl (Or.inl ⟨hs7, h, hQ⟩)
      · exact Or.inl (Or.inr ⟨hs7, h, hQ⟩)
      · exact Or.inr ⟨hs7, h, hQ⟩
    · rintro ((⟨hs7, h5, hQ⟩ | ⟨hs7, h6, hQ⟩) | ⟨hs7, h7, hQ⟩) <;>
        exact ⟨hs7, by omega, hQ⟩
  have hd56 : Disjoint (Fk 5) (Fk 6) := by
    rw [Finset.disjoint_left]
    intro s h5 h6
    simp only [Fk, Finset.mem_filter] at h5 h6
    omega
  have hd567 : Disjoint (Fk 5 ∪ Fk 6) (Fk 7) := by
    rw [Finset.disjoint_left]
    intro s h56 h7
    simp only [Fk, Finset.mem_union, Finset.mem_filter] at h56 h7
    rcases h56 with h5 | h6 <;> omega
  rw [hFσ_eq, Finset.card_union_of_disjoint hd567, Finset.card_union_of_disjoint hd56,
    card_filter_suitCount_eq (by omega) σ Q,
    card_filter_suitCount_eq (by omega) σ Q,
    card_filter_suitCount_eq (by omega) σ Q]

/-! ### Exact frequencies of flushes and straight flushes -/

private theorem card_flushPairs (r : ℕ) (σ : Suit) (k : ℕ) :
    (flushPairs r σ k).card = r.choose k * (3 * r).choose (7 - k) := by
  rw [flushPairs, Finset.card_sigma, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, Finset.card_powersetCard, card_offSuit, Nat.nsmul_eq_mul]

/-- Exact number of 7-card hands containing a flush. -/
theorem freq_flush (r : ℕ) :
    freq r .flush =
      4 * r.choose 5 * (3 * r).choose 2 + 4 * r.choose 6 * (3 * r).choose 1 + 4 * r.choose 7 := by
  have heq : (SevenCardHands r).filter (ContainsHand r .flush) =
      (SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧ True) := by
    ext s; simp
  rw [freq_def, heq, card_filter_flush_decomp (fun _ ↦ True)]
  simp only [Finset.filter_true, card_flushPairs]
  rw [Finset.sum_const, Finset.card_univ, card_suit, Nat.nsmul_eq_mul]
  have hc0 : (3 * r).choose (7 - 7) = 1 := Nat.choose_zero_right _
  rw [show 7 - 5 = 2 from rfl, show 7 - 6 = 1 from rfl, hc0]
  ring

private theorem card_flushPairs_straightFlush (r : ℕ) (σ : Suit) (k : ℕ) (hk5 : 5 ≤ k)
    (hk7 : k ≤ 7) :
    ((flushPairs r σ k).filter
        (fun p ↦ ContainsHand r .straightFlush (mkFlushHand σ p.1 p.2))).card =
      (straightRankSubsets r k).card * (3 * r).choose (7 - k) := by
  have hiff : ∀ p ∈ flushPairs r σ k,
      ContainsHand r .straightFlush (mkFlushHand σ p.1 p.2) ↔ HasStraightSubset r p.1 := by
    intro p hp
    simp only [flushPairs, Finset.mem_sigma, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hp
    have hcard : (mkFlushHand σ p.1 p.2).card = 7 := by
      rw [mkFlushHand_card hp.2.1, hp.1, hp.2.2]; omega
    have h5 : 5 ≤ suitCount (mkFlushHand σ p.1 p.2) σ := by
      rw [mkFlushHand_suitCount hp.2.1, hp.1]; exact hk5
    rw [containsHand_straightFlush_of_flush_iff hcard h5, mkFlushHand_suit_ranks hp.2.1]
  rw [Finset.filter_congr hiff]
  have hsigma : (flushPairs r σ k).filter (fun p ↦ HasStraightSubset r p.1) =
      (straightRankSubsets r k).sigma (fun _A ↦ (offSuit r σ).powersetCard (7 - k)) := by
    ext ⟨A, B⟩
    simp only [flushPairs, Finset.mem_filter, Finset.mem_sigma, mem_straightRankSubsets,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [hsigma, Finset.card_sigma, Finset.sum_const, Finset.card_powersetCard, card_offSuit,
    Nat.nsmul_eq_mul]

/-- Exact number of 7-card hands containing a straight flush in terms of `straightRankSubsets`. -/
theorem freq_straightFlush (r : ℕ) :
    freq r .straightFlush =
      4 * ((straightRankSubsets r 5).card * (3 * r).choose 2 +
        (straightRankSubsets r 6).card * (3 * r).choose 1 +
        (straightRankSubsets r 7).card) := by
  have heq : (SevenCardHands r).filter (ContainsHand r .straightFlush) =
      (SevenCardHands r).filter
        (fun s ↦ ContainsHand r .flush s ∧ ContainsHand r .straightFlush s) := by
    ext s
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hs, hsf⟩ ↦ ⟨hs, containsHand_straightFlush_implies_flush hsf, hsf⟩,
      fun ⟨hs, _, hsf⟩ ↦ ⟨hs, hsf⟩⟩
  rw [freq_def, heq, card_filter_flush_decomp (ContainsHand r .straightFlush)]
  have hbody : ∀ σ : Suit,
      ((((flushPairs r σ 5).filter
          (fun p ↦ ContainsHand r .straightFlush (mkFlushHand σ p.1 p.2))).card +
        ((flushPairs r σ 6).filter
          (fun p ↦ ContainsHand r .straightFlush (mkFlushHand σ p.1 p.2))).card) +
        ((flushPairs r σ 7).filter
          (fun p ↦ ContainsHand r .straightFlush (mkFlushHand σ p.1 p.2))).card) =
        (straightRankSubsets r 5).card * (3 * r).choose 2 +
          (straightRankSubsets r 6).card * (3 * r).choose 1 +
          (straightRankSubsets r 7).card := fun σ ↦ by
    rw [card_flushPairs_straightFlush r σ 5 (by omega) (by omega),
      card_flushPairs_straightFlush r σ 6 (by omega) (by omega),
      card_flushPairs_straightFlush r σ 7 (by omega) (by omega),
      show 7 - 5 = 2 from rfl, show 7 - 6 = 1 from rfl,
      show (3 * r).choose (7 - 7) = 1 from Nat.choose_zero_right _, mul_one, add_assoc]
  simp only [hbody]
  rw [Finset.sum_const, Finset.card_univ, card_suit, Nat.nsmul_eq_mul]

/-! ### Equivalence of flush and straight flush at `r = 5` -/

/-- In a 5-rank deck, a 7-card hand contains a flush if and only if it contains a straight
flush. -/
theorem containsHand_five_flush_iff_straightFlush {s : Finset (Card 5)} (hs : s.card = 7) :
    ContainsHand 5 .flush s ↔ ContainsHand 5 .straightFlush s := by
  constructor
  · intro hfl
    obtain ⟨σ, hσ⟩ := containsHand_flush_iff.mp hfl
    rw [containsHand_straightFlush_of_flush_iff hs hσ]
    let A := (s.filter (fun c ↦ c.suit = σ)).image Card.rank
    have hinj : Set.InjOn Card.rank (s.filter (fun c ↦ c.suit = σ) : Set (Card 5)) := by
      intro c₁ hc₁ c₂ hc₂ h
      rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
      ext
      · exact congrArg Fin.val h
      · exact hc₁.2.trans hc₂.2.symm
    have hA5 : 5 ≤ A.card := by
      rw [Finset.card_image_of_injOn hinj, ← suitCount_def]
      exact hσ
    have hAuniv : A = Finset.univ :=
      Finset.eq_univ_of_card A (le_antisymm (by simpa using Finset.card_le_univ A) hA5)
    change HasStraightSubset 5 A
    rw [hAuniv]
    exact Or.inr ⟨le_rfl, Finset.subset_univ _⟩
  · exact containsHand_straightFlush_implies_flush

/-- In a 5-rank deck, flushes and straight flushes have identical frequency `420`. -/
theorem freq_five_flush_eq_straightFlush :
    freq 5 .flush = freq 5 .straightFlush ∧ freq 5 .flush = 420 := by
  have heq : freq 5 .flush = freq 5 .straightFlush := by
    simp only [freq_def]
    congr 1
    refine Finset.filter_congr (fun s hs ↦ ?_)
    exact containsHand_five_flush_iff_straightFlush (mem_sevenCardHands.mp hs)
  refine ⟨heq, ?_⟩
  rw [freq_flush]
  decide

/-! ### Royal flush (Paper Footnote 1) -/

/-- The five highest ranks `{r - 5, r - 4, r - 3, r - 2, r - 1}` forming a royal flush in an
`r`-rank deck (Paper Footnote 1). -/
@[expose] def royalFlushRanks (r : ℕ) : Finset (Fin r) :=
  straightWindow r (r - 5)

theorem royalFlushRanks_def (r : ℕ) :
    royalFlushRanks r = straightWindow r (r - 5) := rfl

@[simp]
theorem mem_royalFlushRanks {r : ℕ} {k : Fin r} :
    k ∈ royalFlushRanks r ↔ r - 5 ≤ k.val ∧ k.val ≤ r - 5 + 4 := by
  simp [royalFlushRanks]

@[simp]
theorem card_royalFlushRanks {r : ℕ} (hr : 5 ≤ r) : (royalFlushRanks r).card = 5 :=
  card_straightWindow (by omega)

/-- Predicate stating that a 5-card hand `H` is a royal flush: five same-suit cards of ranks
`royalFlushRanks r` (Paper Footnote 1). -/
@[expose] def IsRoyalFlush {r : ℕ} (H : Finset (Card r)) : Prop :=
  5 ≤ r ∧ H.image Card.rank = royalFlushRanks r ∧ ∃ σ : Suit, suitCount H σ = 5

theorem isRoyalFlush_iff {r : ℕ} {H : Finset (Card r)} :
    IsRoyalFlush H ↔
      5 ≤ r ∧ H.image Card.rank = royalFlushRanks r ∧ ∃ σ : Suit, suitCount H σ = 5 :=
  Iff.rfl

/-- Every royal flush is a straight flush (Paper Footnote 1). -/
theorem isRoyalFlush_implies_straightFlush {r : ℕ} {H : Finset (Card r)} (h : IsRoyalFlush H) :
    IsFiveCardType .straightFlush H := by
  rcases h with ⟨hr, him, σ, hσ⟩
  refine ⟨isStraightRanks_iff.mpr (Or.inl ⟨r - 5, by omega, him⟩), σ, hσ⟩

/-- Any 7-card hand containing a 5-card royal flush contains a straight flush
(Paper Footnote 1). -/
theorem containsHand_royalFlush_implies_straightFlush {r : ℕ} {s : Finset (Card r)}
    (h : ∃ H ∈ s.powersetCard 5, IsRoyalFlush H) : ContainsHand r .straightFlush s := by
  rcases h with ⟨H, hH, hrf⟩
  exact ⟨H, hH, isRoyalFlush_implies_straightFlush hrf⟩

/-! ### Intended-domain non-vacuity witnesses -/

/-- For `r ≥ 2`, the 4-suit, `r`-rank deck has at least 8 cards, so `SevenCardHands r` is
nonempty. -/
theorem sevenCardHands_nonempty_of_ge_two {r : ℕ} (hr : 2 ≤ r) : (SevenCardHands r).Nonempty := by
  have hle : 7 ≤ (Finset.univ : Finset (Card r)).card := by
    rw [Finset.card_univ, card_card]
    omega
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq hle
  exact ⟨s, mem_sevenCardHands.mpr hs⟩

private theorem exists_sevenCardHand_of_fiveCardType {r : ℕ} (hr : 2 ≤ r) {h : HandType}
    {H : Finset (Card r)} (hcard : H.card = 5) (htype : IsFiveCardType h H) :
    ∃ s ∈ SevenCardHands r, ContainsHand r h s := by
  have hrem : 2 ≤ (Finset.univ \ H).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ, card_card, hcard]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrem
  have hdisj : Disjoint H B := Finset.disjoint_of_subset_right hBsub disjoint_sdiff_self_right
  refine ⟨H ∪ B, mem_sevenCardHands.mpr ?_, containsHand_iff_subset.mpr
    ⟨H, Finset.subset_union_left, hcard, htype⟩⟩
  rw [Finset.card_union_of_disjoint hdisj, hcard, hBcard]

private theorem exists_straightFlush_of_ge_five {r : ℕ} (hr : 5 ≤ r) :
    ∃ s ∈ SevenCardHands r, ContainsHand r .straightFlush s := by
  let f : Fin r → Card r := fun k ↦ ⟨k, .spades⟩
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Card.rank h
  let H : Finset (Card r) := (royalFlushRanks r).image f
  have hHcard : H.card = 5 := by
    rw [Finset.card_image_of_injective _ hf, card_royalFlushRanks hr]
  have hHim : H.image Card.rank = royalFlushRanks r := by
    ext k
    simp [H, f]
  have hHsuit : suitCount H .spades = 5 := by
    rw [suitCount_def]
    have hfilt : H.filter (fun c ↦ c.suit = .spades) = H := by
      ext c
      simp only [H, f, Finset.mem_filter, Finset.mem_image, and_iff_left_iff_imp]
      rintro ⟨k, _, rfl⟩
      rfl
    rw [hfilt, hHcard]
  exact exists_sevenCardHand_of_fiveCardType (by omega) hHcard
    (isRoyalFlush_implies_straightFlush ⟨hr, hHim, .spades, hHsuit⟩)

private theorem exists_fullHouse_of_ge_two {r : ℕ} (hr : 2 ≤ r) :
    ∃ s ∈ SevenCardHands r, ContainsHand r .fullHouse s := by
  let k₀ : Fin r := ⟨0, by omega⟩
  let k₁ : Fin r := ⟨1, by omega⟩
  have hk01 : k₀ ≠ k₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp only [k₀, k₁] at this
    omega
  let f₀ : Fin 3 → Card r := fun i ↦ ⟨k₀, suitEquivFin4.symm ⟨i.val, by omega⟩⟩
  let f₁ : Fin 2 → Card r := fun i ↦ ⟨k₁, suitEquivFin4.symm ⟨i.val, by omega⟩⟩
  have hf₀ : Function.Injective f₀ := fun i j hij ↦ by
    have hs := suitEquivFin4.symm.injective (congrArg Card.suit hij)
    exact Fin.ext (Fin.mk.inj hs)
  have hf₁ : Function.Injective f₁ := fun i j hij ↦ by
    have hs := suitEquivFin4.symm.injective (congrArg Card.suit hij)
    exact Fin.ext (Fin.mk.inj hs)
  let A₀ : Finset (Card r) := Finset.univ.image f₀
  let A₁ : Finset (Card r) := Finset.univ.image f₁
  have hA₀card : A₀.card = 3 := by
    rw [Finset.card_image_of_injective _ hf₀, Finset.card_univ, Fintype.card_fin]
  have hA₁card : A₁.card = 2 := by
    rw [Finset.card_image_of_injective _ hf₁, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro c hc₀ hc₁
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc₀
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc₁
    exact hk01 (congrArg Card.rank hj).symm
  have hHcard : (A₀ ∪ A₁).card = 5 := by
    rw [Finset.card_union_of_disjoint hdisj, hA₀card, hA₁card]
  have hrk₀ : 3 ≤ rankCount (A₀ ∪ A₁) k₀ := by
    have hsub : A₀ ⊆ (A₀ ∪ A₁).filter (fun c ↦ c.rank = k₀) := fun c hc ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left A₁ hc, rfl⟩
    exact hA₀card ▸ Finset.card_le_card hsub
  have hrk₁ : 2 ≤ rankCount (A₀ ∪ A₁) k₁ := by
    have hsub : A₁ ⊆ (A₀ ∪ A₁).filter (fun c ↦ c.rank = k₁) := fun c hc ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right A₀ hc, rfl⟩
    exact hA₁card ▸ Finset.card_le_card hsub
  exact exists_sevenCardHand_of_fiveCardType hr hHcard ⟨k₀, k₁, hk01, hrk₀, hrk₁⟩

private theorem exists_fourOfAKind_of_ge_two {r : ℕ} (hr : 2 ≤ r) :
    ∃ s ∈ SevenCardHands r, ContainsHand r .fourOfAKind s := by
  let k₀ : Fin r := ⟨0, by omega⟩
  let k₁ : Fin r := ⟨1, by omega⟩
  have hk01 : k₀ ≠ k₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp only [k₀, k₁] at this
    omega
  let f₀ : Suit → Card r := fun σ ↦ ⟨k₀, σ⟩
  have hf₀ : Function.Injective f₀ := fun _ _ h ↦ congrArg Card.suit h
  let B₀ : Finset (Card r) := Finset.univ.image f₀
  let c₁ : Card r := ⟨k₁, .spades⟩
  have hc₁ : c₁ ∉ B₀ := by
    intro hmem
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact hk01 (congrArg Card.rank hσ)
  have hB₀card : B₀.card = 4 := by
    rw [Finset.card_image_of_injective _ hf₀, Finset.card_univ, card_suit]
  have hHcard : (insert c₁ B₀).card = 5 := by
    rw [Finset.card_insert_of_notMem hc₁, hB₀card]
  have hrk₀ : 4 ≤ rankCount (insert c₁ B₀) k₀ := by
    have hsub : B₀ ⊆ (insert c₁ B₀).filter (fun c ↦ c.rank = k₀) := fun c hc ↦ by
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hc, rfl⟩
    exact hB₀card ▸ Finset.card_le_card hsub
  exact exists_sevenCardHand_of_fiveCardType hr hHcard ⟨k₀, hrk₀⟩

/-- For `r ≥ 5`, every poker hand type `h : HandType` is realized by at least one 7-card hand
in `SevenCardHands r`. -/
theorem exists_containsHand_of_ge_five {r : ℕ} (hr : 5 ≤ r) (h : HandType) :
    ∃ s ∈ SevenCardHands r, ContainsHand r h s := by
  have hr2 : 2 ≤ r := by omega
  cases h with
  | highCard =>
      obtain ⟨s, hs, _⟩ := exists_straightFlush_of_ge_five hr
      exact ⟨s, hs, (containsHand_highCard_iff (mem_sevenCardHands.mp hs)).mpr trivial⟩
  | onePair =>
      obtain ⟨s, hs, hfh⟩ := exists_fullHouse_of_ge_two hr2
      have hs7 := mem_sevenCardHands.mp hs
      exact ⟨s, hs, containsHand_twoPair_implies_onePair hs7
        (containsHand_fullHouse_implies_twoPair hs7 hfh)⟩
  | twoPair =>
      obtain ⟨s, hs, hfh⟩ := exists_fullHouse_of_ge_two hr2
      exact ⟨s, hs, containsHand_fullHouse_implies_twoPair (mem_sevenCardHands.mp hs) hfh⟩
  | threeOfAKind =>
      obtain ⟨s, hs, hfh⟩ := exists_fullHouse_of_ge_two hr2
      exact ⟨s, hs, containsHand_fullHouse_implies_threeOfAKind (mem_sevenCardHands.mp hs) hfh⟩
  | straight =>
      obtain ⟨s, hs, hsf⟩ := exists_straightFlush_of_ge_five hr
      exact ⟨s, hs, containsHand_straightFlush_implies_straight hsf⟩
  | flush =>
      obtain ⟨s, hs, hsf⟩ := exists_straightFlush_of_ge_five hr
      exact ⟨s, hs, containsHand_straightFlush_implies_flush hsf⟩
  | fullHouse =>
      exact exists_fullHouse_of_ge_two hr2
  | fourOfAKind =>
      exact exists_fourOfAKind_of_ge_two hr2
  | straightFlush =>
      exact exists_straightFlush_of_ge_five hr

end

end Papers.arxiv_2511_06145
