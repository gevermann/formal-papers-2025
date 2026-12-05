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

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2511_06145.Defs
public import Papers.arxiv_2511_06145.StraightCounting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-Multiplicity Profile Counting for Seven-Card Hands

Uniform counting of 7-card hands grouped by their rank-multiplicity signature `(c₄, c₃, c₂, c₁)`
(counts of ranks appearing 4, 3, 2, or 1 times), the subset of each signature whose support
rank set contains a 5-card straight, shape characterizations of all rank-multiplicity hand
types, and exact frequency formulas valid for arbitrary `r : ℕ`.

## Main declarations

- `Papers.arxiv_2511_06145.rankSetOfCount`: set of ranks appearing exactly `j` times in `s`.
- `Papers.arxiv_2511_06145.HasShape`: predicate that `s` has rank-multiplicity signature
  `(c₄, c₃, c₂, c₁)`.
- `Papers.arxiv_2511_06145.card_sevenCardHands_filter_hasShape`: exact count of 7-card
  hands of any valid shape `(c₄, c₃, c₂, c₁)`.
- `Papers.arxiv_2511_06145.card_sevenCardHands_filter_hasShape_straight`: exact count of
  7-card hands of a `(0, c₃, c₂, c₁)` shape containing a straight.
- `Papers.arxiv_2511_06145.freq_highCard`, `Papers.arxiv_2511_06145.freq_fourOfAKind`,
  `Papers.arxiv_2511_06145.freq_onePair`, `Papers.arxiv_2511_06145.freq_fullHouse_shapes`,
  `Papers.arxiv_2511_06145.freq_threeOfAKind_shapes`,
  `Papers.arxiv_2511_06145.freq_twoPair_shapes`,
  `Papers.arxiv_2511_06145.freq_straight_shapes`: exact frequency formulas for all `r : ℕ`.
- `Papers.arxiv_2511_06145.sum_freq_gt_card_sevenCardHands`: strict inequality
  `(4 * r).choose 7 < ∑ h, freq r h` for `r ≥ 5`.

## Source correspondence

- `poker_arxiv.tex` (`arXiv:2511.06145v1`), Section 3,
  Subsection 3.1, and Section 4 (Table 2).

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2511_06145

public section

/-- Ranks appearing with exact multiplicity `j` in a hand `s`. -/
@[expose] def rankSetOfCount {r : ℕ} (s : Finset (Card r)) (j : ℕ) : Finset (Fin r) :=
  Finset.univ.filter (fun k ↦ rankCount s k = j)

theorem rankSetOfCount_def {r : ℕ} (s : Finset (Card r)) (j : ℕ) :
    rankSetOfCount s j = Finset.univ.filter (fun k ↦ rankCount s k = j) := rfl

@[simp]
theorem mem_rankSetOfCount {r : ℕ} {s : Finset (Card r)} {j : ℕ} {k : Fin r} :
    k ∈ rankSetOfCount s j ↔ rankCount s k = j := by
  simp [rankSetOfCount]

theorem disjoint_rankSetOfCount {r : ℕ} (s : Finset (Card r)) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (rankSetOfCount s j₁) (rankSetOfCount s j₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_rankSetOfCount] at hk₁ hk₂
  exact hne (hk₁.symm.trans hk₂)

/-- Predicate that a 7-card hand `s` has `c₄, c₃, c₂, c₁` ranks of multiplicities `4, 3, 2, 1`. -/
@[expose] def HasShape {r : ℕ} (c₄ c₃ c₂ c₁ : ℕ) (s : Finset (Card r)) : Prop :=
  (rankSetOfCount s 4).card = c₄ ∧ (rankSetOfCount s 3).card = c₃ ∧
    (rankSetOfCount s 2).card = c₂ ∧ (rankSetOfCount s 1).card = c₁

instance instDecidableHasShape {r : ℕ} (c₄ c₃ c₂ c₁ : ℕ) :
    DecidablePred (HasShape (r := r) c₄ c₃ c₂ c₁) :=
  fun s ↦ inferInstanceAs (Decidable ((rankSetOfCount s 4).card = c₄ ∧
    (rankSetOfCount s 3).card = c₃ ∧ (rankSetOfCount s 2).card = c₂ ∧
    (rankSetOfCount s 1).card = c₁))

@[simp]
theorem hasShape_iff {r : ℕ} {c₄ c₃ c₂ c₁ : ℕ} {s : Finset (Card r)} :
    HasShape c₄ c₃ c₂ c₁ s ↔
      (rankSetOfCount s 4).card = c₄ ∧ (rankSetOfCount s 3).card = c₃ ∧
        (rankSetOfCount s 2).card = c₂ ∧ (rankSetOfCount s 1).card = c₁ :=
  Iff.rfl

/-- Every 7-card hand satisfies `4 * c₄ + 3 * c₃ + 2 * c₂ + c₁ = 7` for its rank-multiplicity
counts. -/
theorem sum_shape_of_card_seven {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    4 * (rankSetOfCount s 4).card + 3 * (rankSetOfCount s 3).card +
      2 * (rankSetOfCount s 2).card + (rankSetOfCount s 1).card = 7 := by
  have hpart : (Finset.univ : Finset (Fin r)) =
      rankSetOfCount s 4 ∪ rankSetOfCount s 3 ∪ rankSetOfCount s 2 ∪
        rankSetOfCount s 1 ∪ rankSetOfCount s 0 := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, mem_rankSetOfCount, true_iff]
    have hle := rankCount_le_four s k
    omega
  have hsum : ∑ k : Fin r, rankCount s k =
      4 * (rankSetOfCount s 4).card + 3 * (rankSetOfCount s 3).card +
        2 * (rankSetOfCount s 2).card + (rankSetOfCount s 1).card := by
    rw [hpart,
      Finset.sum_union (by simp [disjoint_rankSetOfCount s]),
      Finset.sum_union (by simp [disjoint_rankSetOfCount s]),
      Finset.sum_union (by simp [disjoint_rankSetOfCount s]),
      Finset.sum_union (disjoint_rankSetOfCount s (by decide))]
    have hconst : ∀ j : ℕ, ∑ k ∈ rankSetOfCount s j, rankCount s k =
        j * (rankSetOfCount s j).card := fun j ↦ by
      rw [Finset.sum_congr rfl (fun k hk ↦ mem_rankSetOfCount.mp hk), Finset.sum_const,
        Nat.nsmul_eq_mul, mul_comm]
    rw [hconst 4, hconst 3, hconst 2, hconst 1, hconst 0]
    ring
  rw [← hsum, sum_rankCount s, hs]

/-- The image of ranks of `s` equals the union of `rankSetOfCount s j` for `j ∈ {1, 2, 3, 4}`. -/
theorem image_rank_eq_union {r : ℕ} (s : Finset (Card r)) :
    s.image Card.rank =
      rankSetOfCount s 4 ∪ rankSetOfCount s 3 ∪ rankSetOfCount s 2 ∪ rankSetOfCount s 1 := by
  ext k
  simp only [Finset.mem_image, Finset.mem_union, mem_rankSetOfCount]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hpos : 0 < rankCount s c.rank :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
    have hle := rankCount_le_four s c.rank
    omega
  · intro hk
    have hpos : 0 < (s.filter (fun c ↦ c.rank = k)).card := by
      rw [← rankCount_def]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hc
    exact ⟨c, hc.1, hc.2⟩

/-- Number of distinct ranks appearing in a hand of shape `(c₄, c₃, c₂, c₁)`. -/
theorem card_image_rank_of_hasShape {r c₄ c₃ c₂ c₁ : ℕ} {s : Finset (Card r)}
    (h : HasShape c₄ c₃ c₂ c₁ s) :
    (s.image Card.rank).card = c₄ + c₃ + c₂ + c₁ := by
  rw [image_rank_eq_union,
    Finset.card_union_of_disjoint
      (by simp [disjoint_rankSetOfCount s]),
    Finset.card_union_of_disjoint
      (by simp [disjoint_rankSetOfCount s]),
    Finset.card_union_of_disjoint (disjoint_rankSetOfCount s (by decide))]
  rw [hasShape_iff] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Rank-multiplicity signatures are uniquely determined by the hand `s`. -/
theorem hasShape_unique {r c₄ c₃ c₂ c₁ d₄ d₃ d₂ d₁ : ℕ} {s : Finset (Card r)}
    (hc : HasShape c₄ c₃ c₂ c₁ s) (hd : HasShape d₄ d₃ d₂ d₁ s) :
    (c₄, c₃, c₂, c₁) = (d₄, d₃, d₂, d₁) := by
  rw [hasShape_iff] at hc hd
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩
  rcases hd with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Hands filtered by distinct rank-multiplicity signatures are disjoint. -/
theorem disjoint_filter_hasShape {r c₄ c₃ c₂ c₁ d₄ d₃ d₂ d₁ : ℕ} (S : Finset (Finset (Card r)))
    (hne : (c₄, c₃, c₂, c₁) ≠ (d₄, d₃, d₂, d₁)) :
    Disjoint (S.filter (HasShape c₄ c₃ c₂ c₁)) (S.filter (HasShape d₄ d₃ d₂ d₁)) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  exact hne (hasShape_unique (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2)

/-- Every 7-card hand belongs to one of the 11 valid rank-multiplicity signatures. -/
theorem hasShape_of_card_seven {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    HasShape 1 1 0 0 s ∨ HasShape 1 0 1 1 s ∨ HasShape 1 0 0 3 s ∨
      HasShape 0 2 0 1 s ∨ HasShape 0 1 2 0 s ∨ HasShape 0 1 1 2 s ∨
      HasShape 0 1 0 4 s ∨ HasShape 0 0 3 1 s ∨ HasShape 0 0 2 3 s ∨
      HasShape 0 0 1 5 s ∨ HasShape 0 0 0 7 s := by
  have h7 := sum_shape_of_card_seven hs
  simp only [hasShape_iff]
  rcases (by omega : (rankSetOfCount s 4).card = 1 ∨ (rankSetOfCount s 4).card = 0) with
    h4 | h4 <;>
    [rcases (by omega : (rankSetOfCount s 3).card = 1 ∨ (rankSetOfCount s 3).card = 0) with
      h3 | h3;
     rcases (by omega : (rankSetOfCount s 3).card = 2 ∨ (rankSetOfCount s 3).card = 1 ∨
      (rankSetOfCount s 3).card = 0) with h3 | h3 | h3]
  · left; omega
  · rcases (by omega : (rankSetOfCount s 2).card = 1 ∨ (rankSetOfCount s 2).card = 0) with
      h2 | h2
    · right; left; omega
    · right; right; left; omega
  · right; right; right; left; omega
  · rcases (by omega : (rankSetOfCount s 2).card = 2 ∨ (rankSetOfCount s 2).card = 1 ∨
      (rankSetOfCount s 2).card = 0) with h2 | h2 | h2
    · right; right; right; right; left; omega
    · right; right; right; right; right; left; omega
    · right; right; right; right; right; right; left; omega
  · rcases (by omega : (rankSetOfCount s 2).card = 3 ∨ (rankSetOfCount s 2).card = 2 ∨
      (rankSetOfCount s 2).card = 1 ∨ (rankSetOfCount s 2).card = 0) with h2 | h2 | h2 | h2
    · right; right; right; right; right; right; right; left; omega
    · right; right; right; right; right; right; right; right; left; omega
    · right; right; right; right; right; right; right; right; right; left; omega
    · right; right; right; right; right; right; right; right; right; right; omega

/-! ### Exact count of 7-card hands with a fixed rank-count profile `f : Fin r → ℕ` -/

private theorem card_filter_rankCount_eq {r : ℕ} (f : Fin r → ℕ)
    (hsum : ∑ k : Fin r, f k = 7) :
    ((SevenCardHands r).filter (fun s ↦ ∀ k : Fin r, rankCount s k = f k)).card =
      ∏ k : Fin r, (4 : ℕ).choose (f k) := by
  let L := (SevenCardHands r).filter (fun s ↦ ∀ k : Fin r, rankCount s k = f k)
  let P := Fintype.piFinset (fun k : Fin r ↦ (Finset.univ : Finset Suit).powersetCard (f k))
  have hPcard : P.card = ∏ k : Fin r, (4 : ℕ).choose (f k) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl (fun k _ ↦ ?_)
    rw [Finset.card_powersetCard, Finset.card_univ, card_suit]
  change L.card = _
  rw [← hPcard]
  refine Finset.card_bij
    (fun s _ k ↦ (s.filter (fun c ↦ c.rank = k)).image Card.suit)
    (fun s hs ↦ ?_) (fun s₁ _ s₂ _ heq ↦ ?_) (fun g hg ↦ ?_)
  · simp only [L, Finset.mem_filter, mem_sevenCardHands] at hs
    rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injOn, ← rankCount_def, hs.2 k]
    intro c₁ hc₁ c₂ hc₂ hsu
    rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
    ext
    · exact congrArg Fin.val (hc₁.2.trans hc₂.2.symm)
    · exact hsu
  · ext c
    have hmem : ∀ s : Finset (Card r),
        c ∈ s ↔ c.suit ∈ (s.filter (fun x ↦ x.rank = c.rank)).image Card.suit := fun s ↦ by
      simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨c, ⟨h, rfl⟩, rfl⟩, fun ⟨x, ⟨hx, hxr⟩, hxs⟩ ↦ Card.ext hxr hxs ▸ hx⟩
    rw [hmem s₁, hmem s₂, congrFun heq c.rank]
  · rw [Fintype.mem_piFinset] at hg
    let s : Finset (Card r) :=
      Finset.univ.biUnion (fun k ↦ (g k).image (fun σ ↦ (⟨k, σ⟩ : Card r)))
    have hfilt : ∀ k : Fin r, s.filter (fun c ↦ c.rank = k) =
        (g k).image (fun σ ↦ (⟨k, σ⟩ : Card r)) := fun k ↦ by
      ext c
      simp only [s, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨k', σ, hσ, rfl⟩, hk'⟩
        dsimp only at hk'
        subst hk'
        exact ⟨σ, hσ, rfl⟩
      · rintro ⟨σ, hσ, rfl⟩
        exact ⟨⟨k, σ, hσ, rfl⟩, rfl⟩
    have hrc : ∀ k : Fin r, rankCount s k = f k := fun k ↦ by
      rw [rankCount_def, hfilt k,
        Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Card.suit h)]
      exact (Finset.mem_powersetCard.mp (hg k)).2
    have hscard : s.card = 7 := by
      rw [← sum_rankCount s]
      simpa [hrc] using hsum
    refine ⟨s, ?_, ?_⟩
    · simp only [L, Finset.mem_filter, mem_sevenCardHands]
      exact ⟨hscard, hrc⟩
    · ext k σ
      simp [hfilt k]

/-! ### Uniform shape-counting theorems -/

private def profileOfSets {r : ℕ} (S₄ S₃ S₂ S₁ : Finset (Fin r)) : Fin r → ℕ :=
  fun k ↦ if k ∈ S₄ then 4 else if k ∈ S₃ then 3 else if k ∈ S₂ then 2 else if k ∈ S₁ then 1 else 0

private def profileFiber {r : ℕ} (S₄ S₃ S₂ S₁ : Finset (Fin r)) : Finset (Finset (Card r)) :=
  (SevenCardHands r).filter (fun s ↦ ∀ k : Fin r, rankCount s k = profileOfSets S₄ S₃ S₂ S₁ k)

private theorem prod_choose_profile {r : ℕ} (S₄ S₃ S₂ S₁ : Finset (Fin r))
    (h43 : Disjoint S₄ S₃) (h42 : Disjoint S₄ S₂) (h41 : Disjoint S₄ S₁)
    (h32 : Disjoint S₃ S₂) (h31 : Disjoint S₃ S₁) (h21 : Disjoint S₂ S₁) :
    ∏ k : Fin r, (4 : ℕ).choose (profileOfSets S₄ S₃ S₂ S₁ k) =
      4 ^ (S₃.card + S₁.card) * 6 ^ S₂.card := by
  have hval : ∀ k : Fin r, (4 : ℕ).choose (profileOfSets S₄ S₃ S₂ S₁ k) =
      (if k ∈ S₃ then 4 else 1) * (if k ∈ S₂ then 6 else 1) * (if k ∈ S₁ then 4 else 1) := by
    have hc2 : (4 : ℕ).choose 2 = 6 := rfl
    have hc1 : (4 : ℕ).choose 1 = 4 := rfl
    have hc0 : (4 : ℕ).choose 0 = 1 := rfl
    intro k
    simp only [profileOfSets]
    by_cases hk4 : k ∈ S₄
    · simp [hk4, Finset.disjoint_left.mp h43 hk4, Finset.disjoint_left.mp h42 hk4,
        Finset.disjoint_left.mp h41 hk4]
    · by_cases hk3 : k ∈ S₃
      · simp [hk4, hk3, Finset.disjoint_left.mp h32 hk3, Finset.disjoint_left.mp h31 hk3]
      · by_cases hk2 : k ∈ S₂
        · simp [hk4, hk3, hk2, Finset.disjoint_left.mp h21 hk2, hc2]
        · by_cases hk1 : k ∈ S₁ <;> simp [hk4, hk3, hk2, hk1, hc1, hc0]
  simp_rw [hval, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]
  rw [pow_add]
  ring

private theorem sum_profile {r : ℕ} (S₄ S₃ S₂ S₁ : Finset (Fin r))
    (h43 : Disjoint S₄ S₃) (h42 : Disjoint S₄ S₂) (h41 : Disjoint S₄ S₁)
    (h32 : Disjoint S₃ S₂) (h31 : Disjoint S₃ S₁) (h21 : Disjoint S₂ S₁) :
    ∑ k : Fin r, profileOfSets S₄ S₃ S₂ S₁ k =
      4 * S₄.card + 3 * S₃.card + 2 * S₂.card + S₁.card := by
  have hval : ∀ k : Fin r, profileOfSets S₄ S₃ S₂ S₁ k =
      (if k ∈ S₄ then 4 else 0) + (if k ∈ S₃ then 3 else 0) +
        (if k ∈ S₂ then 2 else 0) + (if k ∈ S₁ then 1 else 0) := by
    intro k
    simp only [profileOfSets]
    by_cases hk4 : k ∈ S₄
    · simp [hk4, Finset.disjoint_left.mp h43 hk4, Finset.disjoint_left.mp h42 hk4,
        Finset.disjoint_left.mp h41 hk4]
    · by_cases hk3 : k ∈ S₃
      · simp [hk4, hk3, Finset.disjoint_left.mp h32 hk3, Finset.disjoint_left.mp h31 hk3]
      · by_cases hk2 : k ∈ S₂
        · simp [hk4, hk3, hk2, Finset.disjoint_left.mp h21 hk2]
        · by_cases hk1 : k ∈ S₁ <;> simp [hk4, hk3, hk2, hk1]
  simp_rw [hval, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Nat.nsmul_eq_mul]
  ring

private theorem rankSetOfCount_eq_of_profile {r : ℕ} {s : Finset (Card r)}
    {S₄ S₃ S₂ S₁ : Finset (Fin r)}
    (h43 : Disjoint S₄ S₃) (h42 : Disjoint S₄ S₂) (h41 : Disjoint S₄ S₁)
    (h32 : Disjoint S₃ S₂) (h31 : Disjoint S₃ S₁) (h21 : Disjoint S₂ S₁)
    (hprof : ∀ k : Fin r, rankCount s k = profileOfSets S₄ S₃ S₂ S₁ k) :
    rankSetOfCount s 4 = S₄ ∧ rankSetOfCount s 3 = S₃ ∧
      rankSetOfCount s 2 = S₂ ∧ rankSetOfCount s 1 = S₁ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext k <;> rw [mem_rankSetOfCount, hprof k] <;>
    simp only [profileOfSets]
  all_goals
    by_cases hk4 : k ∈ S₄
    · simp [hk4, Finset.disjoint_left.mp h43 hk4, Finset.disjoint_left.mp h42 hk4,
        Finset.disjoint_left.mp h41 hk4]
    · by_cases hk3 : k ∈ S₃
      · simp [hk4, hk3, Finset.disjoint_left.mp h32 hk3, Finset.disjoint_left.mp h31 hk3]
      · by_cases hk2 : k ∈ S₂
        · simp [hk4, hk3, hk2, Finset.disjoint_left.mp h21 hk2]
        · by_cases hk1 : k ∈ S₁ <;> simp [hk4, hk3, hk2, hk1]

private theorem rankCount_eq_profile_self {r : ℕ} (s : Finset (Card r)) (k : Fin r) :
    rankCount s k = profileOfSets (rankSetOfCount s 4) (rankSetOfCount s 3)
      (rankSetOfCount s 2) (rankSetOfCount s 1) k := by
  simp only [profileOfSets, mem_rankSetOfCount]
  have hle := rankCount_le_four s k
  split_ifs <;> omega

private theorem card_profileFiber {r : ℕ} (S₄ S₃ S₂ S₁ : Finset (Fin r))
    (h43 : Disjoint S₄ S₃) (h42 : Disjoint S₄ S₂) (h41 : Disjoint S₄ S₁)
    (h32 : Disjoint S₃ S₂) (h31 : Disjoint S₃ S₁) (h21 : Disjoint S₂ S₁)
    (hsum : 4 * S₄.card + 3 * S₃.card + 2 * S₂.card + S₁.card = 7) :
    (profileFiber S₄ S₃ S₂ S₁).card = 4 ^ (S₃.card + S₁.card) * 6 ^ S₂.card := by
  rw [profileFiber,
    card_filter_rankCount_eq _ (by rw [sum_profile S₄ S₃ S₂ S₁ h43 h42 h41 h32 h31 h21, hsum]),
    prod_choose_profile S₄ S₃ S₂ S₁ h43 h42 h41 h32 h31 h21]

/-- Exact count of 7-card hands having rank-multiplicity signature `(c₄, c₃, c₂, c₁)`. -/
theorem card_sevenCardHands_filter_hasShape {r c₄ c₃ c₂ c₁ : ℕ}
    (hsum : 4 * c₄ + 3 * c₃ + 2 * c₂ + c₁ = 7) :
    ((SevenCardHands r).filter (HasShape c₄ c₃ c₂ c₁)).card =
      r.choose c₄ * (r - c₄).choose c₃ * (r - c₄ - c₃).choose c₂ *
        (r - c₄ - c₃ - c₂).choose c₁ * (4 ^ (c₃ + c₁) * 6 ^ c₂) := by
  let U : Finset (Fin r) := Finset.univ
  let T := (U.powersetCard c₄).sigma fun S₄ ↦
    ((U \ S₄).powersetCard c₃).sigma fun S₃ ↦
      (((U \ S₄) \ S₃).powersetCard c₂).sigma fun S₂ ↦
        ((((U \ S₄) \ S₃) \ S₂).powersetCard c₁)
  let fib := fun t : (_ : Finset (Fin r)) × (_ : Finset (Fin r)) ×
      (_ : Finset (Fin r)) × Finset (Fin r) ↦
    profileFiber t.1 t.2.1 t.2.2.1 t.2.2.2
  have hdisjT : ∀ t ∈ T, Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2.1 ∧ Disjoint t.1 t.2.2.2 ∧
      Disjoint t.2.1 t.2.2.1 ∧ Disjoint t.2.1 t.2.2.2 ∧ Disjoint t.2.2.1 t.2.2.2 ∧
      t.1.card = c₄ ∧ t.2.1.card = c₃ ∧ t.2.2.1.card = c₂ ∧ t.2.2.2.card = c₁ := by
    rintro ⟨S₄, S₃, S₂, S₁⟩ ht
    simp only [T, Finset.mem_sigma, Finset.mem_powersetCard] at ht
    rcases ht with ⟨⟨_, hc4⟩, ⟨hS3, hc3⟩, ⟨hS2, hc2⟩, ⟨hS1, hc1⟩⟩
    rw [Finset.subset_sdiff] at hS3 hS2 hS1
    rw [Finset.subset_sdiff] at hS2 hS1
    rw [Finset.subset_sdiff] at hS1
    exact ⟨hS3.2.symm, hS2.1.2.symm, hS1.1.1.2.symm, hS2.2.symm, hS1.1.2.symm, hS1.2.symm,
      hc4, hc3, hc2, hc1⟩
  have heq : (SevenCardHands r).filter (HasShape c₄ c₃ c₂ c₁) = T.biUnion fib := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hs, hshape⟩
      rw [hasShape_iff] at hshape
      rcases hshape with ⟨hc4, hc3, hc2, hc1⟩
      refine ⟨⟨rankSetOfCount s 4, rankSetOfCount s 3, rankSetOfCount s 2, rankSetOfCount s 1⟩,
        ?_, ?_⟩
      · simp only [T, U, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_sdiff,
          Finset.subset_univ, true_and]
        exact ⟨hc4, ⟨(disjoint_rankSetOfCount s (by decide)).symm, hc3⟩,
          ⟨⟨(disjoint_rankSetOfCount s (by decide)).symm,
            (disjoint_rankSetOfCount s (by decide)).symm⟩, hc2⟩,
          ⟨⟨⟨(disjoint_rankSetOfCount s (by decide)).symm,
            (disjoint_rankSetOfCount s (by decide)).symm⟩,
            (disjoint_rankSetOfCount s (by decide)).symm⟩, hc1⟩⟩
      · simp only [fib, profileFiber, Finset.mem_filter]
        exact ⟨hs, rankCount_eq_profile_self s⟩
    · rintro ⟨t, ht, hs⟩
      obtain ⟨d43, d42, d41, d32, d31, d21, hc4, hc3, hc2, hc1⟩ := hdisjT t ht
      simp only [fib, profileFiber, Finset.mem_filter] at hs
      obtain ⟨e4, e3, e2, e1⟩ :=
        rankSetOfCount_eq_of_profile d43 d42 d41 d32 d31 d21 hs.2
      exact ⟨hs.1, hasShape_iff.mpr ⟨by rw [e4, hc4], by rw [e3, hc3],
        by rw [e2, hc2], by rw [e1, hc1]⟩⟩
  have hpw : (T : Set _).PairwiseDisjoint fib := by
    rintro ⟨S₄, S₃, S₂, S₁⟩ hS ⟨T₄, T₃, T₂, T₁⟩ hT hne
    rw [Finset.mem_coe] at hS hT
    obtain ⟨s43, s42, s41, s32, s31, s21, _⟩ := hdisjT _ hS
    obtain ⟨t43, t42, t41, t32, t31, t21, _⟩ := hdisjT _ hT
    simp only [Function.onFun, Finset.disjoint_left, fib, profileFiber, Finset.mem_filter]
    intro s hsS hsT
    obtain ⟨es4, es3, es2, es1⟩ := rankSetOfCount_eq_of_profile s43 s42 s41 s32 s31 s21 hsS.2
    obtain ⟨et4, et3, et2, et1⟩ := rankSetOfCount_eq_of_profile t43 t42 t41 t32 t31 t21 hsT.2
    have h4 : S₄ = T₄ := es4.symm.trans et4
    have h3 : S₃ = T₃ := es3.symm.trans et3
    have h2 : S₂ = T₂ := es2.symm.trans et2
    have h1 : S₁ = T₁ := es1.symm.trans et1
    subst h4 h3 h2 h1
    exact hne rfl
  have hfib_card : ∀ t ∈ T, (fib t).card = 4 ^ (c₃ + c₁) * 6 ^ c₂ := fun t ht ↦ by
    obtain ⟨d43, d42, d41, d32, d31, d21, hc4, hc3, hc2, hc1⟩ := hdisjT t ht
    rw [card_profileFiber t.1 t.2.1 t.2.2.1 t.2.2.2 d43 d42 d41 d32 d31 d21
      (by rw [hc4, hc3, hc2, hc1]; exact hsum), hc3, hc1, hc2]
  have hT_card : T.card =
      r.choose c₄ * (r - c₄).choose c₃ * (r - c₄ - c₃).choose c₂ *
        (r - c₄ - c₃ - c₂).choose c₁ := by
    simp only [T, Finset.card_sigma]
    have step1 : ∀ S₄ ∈ U.powersetCard c₄, ∀ S₃ ∈ (U \ S₄).powersetCard c₃,
        ∀ S₂ ∈ ((U \ S₄) \ S₃).powersetCard c₂,
        ((((U \ S₄) \ S₃) \ S₂).powersetCard c₁).card = (r - c₄ - c₃ - c₂).choose c₁ := by
      intro S₄ hS₄ S₃ hS₃ S₂ hS₂
      rw [Finset.mem_powersetCard] at hS₄ hS₃ hS₂
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hS₂.1,
        Finset.card_sdiff_of_subset hS₃.1, Finset.card_sdiff_of_subset hS₄.1,
        Finset.card_univ, Fintype.card_fin, hS₄.2, hS₃.2, hS₂.2]
    have step2 : ∀ S₄ ∈ U.powersetCard c₄, ∀ S₃ ∈ (U \ S₄).powersetCard c₃,
        ∑ S₂ ∈ ((U \ S₄) \ S₃).powersetCard c₂,
          ((((U \ S₄) \ S₃) \ S₂).powersetCard c₁).card =
          (r - c₄ - c₃).choose c₂ * (r - c₄ - c₃ - c₂).choose c₁ := by
      intro S₄ hS₄ S₃ hS₃
      rw [Finset.sum_congr rfl (step1 S₄ hS₄ S₃ hS₃), Finset.sum_const, Nat.nsmul_eq_mul,
        Finset.card_powersetCard]
      rw [Finset.mem_powersetCard] at hS₄ hS₃
      rw [Finset.card_sdiff_of_subset hS₃.1, Finset.card_sdiff_of_subset hS₄.1,
        Finset.card_univ, Fintype.card_fin, hS₄.2, hS₃.2]
    have step3 : ∀ S₄ ∈ U.powersetCard c₄,
        ∑ S₃ ∈ (U \ S₄).powersetCard c₃, ∑ S₂ ∈ ((U \ S₄) \ S₃).powersetCard c₂,
          ((((U \ S₄) \ S₃) \ S₂).powersetCard c₁).card =
          (r - c₄).choose c₃ * ((r - c₄ - c₃).choose c₂ * (r - c₄ - c₃ - c₂).choose c₁) := by
      intro S₄ hS₄
      rw [Finset.sum_congr rfl (step2 S₄ hS₄), Finset.sum_const, Nat.nsmul_eq_mul,
        Finset.card_powersetCard]
      rw [Finset.mem_powersetCard] at hS₄
      rw [Finset.card_sdiff_of_subset hS₄.1, Finset.card_univ, Fintype.card_fin, hS₄.2]
    rw [Finset.sum_congr rfl step3, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    ring
  rw [heq, Finset.card_biUnion hpw, Finset.sum_congr rfl hfib_card, Finset.sum_const,
    Nat.nsmul_eq_mul, hT_card]

/-- Exact count of 7-card hands of signature `(0, c₃, c₂, c₁)` that contain a straight. -/
theorem card_sevenCardHands_filter_hasShape_straight {r c₃ c₂ c₁ : ℕ}
    (hsum : 3 * c₃ + 2 * c₂ + c₁ = 7) :
    ((SevenCardHands r).filter
      (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ ContainsHand r .straight s)).card =
      (straightRankSubsets r (c₃ + c₂ + c₁)).card * (c₃ + c₂ + c₁).choose c₃ *
        (c₂ + c₁).choose c₂ * (4 ^ (c₃ + c₁) * 6 ^ c₂) := by
  let m := c₃ + c₂ + c₁
  let T := (straightRankSubsets r m).sigma fun R ↦
    (R.powersetCard c₃).sigma fun S₃ ↦ (R \ S₃).powersetCard c₂
  let fib := fun t : (_ : Finset (Fin r)) × (_ : Finset (Fin r)) × Finset (Fin r) ↦
    profileFiber ∅ t.2.1 t.2.2 ((t.1 \ t.2.1) \ t.2.2)
  have hdisjT : ∀ t ∈ T, Disjoint t.2.1 t.2.2 ∧ Disjoint t.2.1 ((t.1 \ t.2.1) \ t.2.2) ∧
      Disjoint t.2.2 ((t.1 \ t.2.1) \ t.2.2) ∧ t.2.1.card = c₃ ∧ t.2.2.card = c₂ ∧
      ((t.1 \ t.2.1) \ t.2.2).card = c₁ ∧
      t.2.1 ∪ t.2.2 ∪ ((t.1 \ t.2.1) \ t.2.2) = t.1 ∧ HasStraightSubset r t.1 := by
    rintro ⟨R, S₃, S₂⟩ ht
    simp only [T, Finset.mem_sigma, mem_straightRankSubsets, Finset.mem_powersetCard] at ht
    rcases ht with ⟨⟨hRcard, hRst⟩, ⟨hS3R, hc3⟩, ⟨hS2, hc2⟩⟩
    have h32 : Disjoint S₃ S₂ := (Finset.subset_sdiff.mp hS2).2.symm
    have h31 : Disjoint S₃ ((R \ S₃) \ S₂) :=
      Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_sdiff_self_right
    have h21 : Disjoint S₂ ((R \ S₃) \ S₂) := disjoint_sdiff_self_right
    have hc1 : ((R \ S₃) \ S₂).card = c₁ := by
      rw [Finset.card_sdiff_of_subset hS2, Finset.card_sdiff_of_subset hS3R, hRcard, hc3, hc2]
      omega
    have hunion : S₃ ∪ S₂ ∪ ((R \ S₃) \ S₂) = R := by
      rw [Finset.union_assoc, Finset.union_sdiff_of_subset hS2, Finset.union_sdiff_of_subset hS3R]
    exact ⟨h32, h31, h21, hc3, hc2, hc1, hunion, hRst⟩
  have heq : (SevenCardHands r).filter
      (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ ContainsHand r .straight s) = T.biUnion fib := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hs, hshape, hst⟩
      have hcardR : (s.image Card.rank).card = m := by
        simpa [m] using card_image_rank_of_hasShape hshape
      rw [hasShape_iff] at hshape
      rcases hshape with ⟨hc4, hc3, hc2, hc1⟩
      have he4 : rankSetOfCount s 4 = ∅ := Finset.card_eq_zero.mp hc4
      have hR_eq : s.image Card.rank =
          rankSetOfCount s 3 ∪ rankSetOfCount s 2 ∪ rankSetOfCount s 1 := by
        rw [image_rank_eq_union s, he4, Finset.empty_union]
      have h3R : rankSetOfCount s 3 ⊆ s.image Card.rank := by
        rw [hR_eq]
        exact Finset.subset_union_left.trans Finset.subset_union_left
      have h2R : rankSetOfCount s 2 ⊆ s.image Card.rank \ rankSetOfCount s 3 :=
        Finset.subset_sdiff.mpr ⟨by
          rw [hR_eq]
          exact Finset.subset_union_right.trans Finset.subset_union_left,
          disjoint_rankSetOfCount s (by decide)⟩
      have h1_eq : (s.image Card.rank \ rankSetOfCount s 3) \ rankSetOfCount s 2 =
          rankSetOfCount s 1 := by
        ext k
        rw [hR_eq]
        simp only [Finset.mem_sdiff, Finset.mem_union]
        have hd31 := Finset.disjoint_left.mp (disjoint_rankSetOfCount s (j₁ := 1) (j₂ := 3)
          (by decide))
        have hd21 := Finset.disjoint_left.mp (disjoint_rankSetOfCount s (j₁ := 1) (j₂ := 2)
          (by decide))
        tauto
      refine ⟨⟨s.image Card.rank, rankSetOfCount s 3, rankSetOfCount s 2⟩, ?_, ?_⟩
      · simp only [T, Finset.mem_sigma, mem_straightRankSubsets, Finset.mem_powersetCard]
        exact ⟨⟨hcardR, containsHand_straight_iff_hasStraightSubset.mp hst⟩,
          ⟨h3R, hc3⟩, ⟨h2R, hc2⟩⟩
      · simp only [fib, profileFiber, Finset.mem_filter]
        refine ⟨hs, fun k ↦ ?_⟩
        rw [h1_eq, ← he4]
        exact rankCount_eq_profile_self s k
    · rintro ⟨t, ht, hs⟩
      obtain ⟨d32, d31, d21, hc3, hc2, hc1, hunion, hRst⟩ := hdisjT t ht
      simp only [fib, profileFiber, Finset.mem_filter] at hs
      obtain ⟨e4, e3, e2, e1⟩ := rankSetOfCount_eq_of_profile
        (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
        (Finset.disjoint_empty_left _) d32 d31 d21 hs.2
      have himg : s.image Card.rank = t.1 := by
        rw [image_rank_eq_union, e4, e3, e2, e1, Finset.empty_union, hunion]
      exact ⟨hs.1, hasShape_iff.mpr ⟨by simp [e4], e3 ▸ hc3, e2 ▸ hc2, e1 ▸ hc1⟩,
        containsHand_straight_iff_hasStraightSubset.mpr (himg ▸ hRst)⟩
  have hpw : (T : Set _).PairwiseDisjoint fib := by
    rintro ⟨R₁, S₃, S₂⟩ hS ⟨R₂, T₃, T₂⟩ hT hne
    rw [Finset.mem_coe] at hS hT
    obtain ⟨s32, s31, s21, _, _, _, sunion, _⟩ := hdisjT _ hS
    obtain ⟨t32, t31, t21, _, _, _, tunion, _⟩ := hdisjT _ hT
    simp only [Function.onFun, Finset.disjoint_left, fib, profileFiber, Finset.mem_filter]
    intro s hsS hsT
    obtain ⟨es4, es3, es2, es1⟩ := rankSetOfCount_eq_of_profile
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) s32 s31 s21 hsS.2
    obtain ⟨et4, et3, et2, et1⟩ := rankSetOfCount_eq_of_profile
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) t32 t31 t21 hsT.2
    have h3 : S₃ = T₃ := es3.symm.trans et3
    have h2 : S₂ = T₂ := es2.symm.trans et2
    have hR : R₁ = R₂ := by
      have h1 : s.image Card.rank = R₁ := by
        rw [image_rank_eq_union, es4, es3, es2, es1, Finset.empty_union, sunion]
      have h2' : s.image Card.rank = R₂ := by
        rw [image_rank_eq_union, et4, et3, et2, et1, Finset.empty_union, tunion]
      exact h1.symm.trans h2'
    subst hR h3 h2
    exact hne rfl
  have hfib_card : ∀ t ∈ T, (fib t).card = 4 ^ (c₃ + c₁) * 6 ^ c₂ := fun t ht ↦ by
    obtain ⟨d32, d31, d21, hc3, hc2, hc1, _⟩ := hdisjT t ht
    rw [card_profileFiber ∅ t.2.1 t.2.2 ((t.1 \ t.2.1) \ t.2.2)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) d32 d31 d21 (by simp [hc3, hc2, hc1, hsum]),
      hc3, hc1, hc2]
  have hT_card : T.card =
      (straightRankSubsets r m).card * m.choose c₃ * (c₂ + c₁).choose c₂ := by
    simp only [T, Finset.card_sigma]
    have step1 : ∀ R ∈ straightRankSubsets r m, ∀ S₃ ∈ R.powersetCard c₃,
        ((R \ S₃).powersetCard c₂).card = (c₂ + c₁).choose c₂ := by
      intro R hR S₃ hS₃
      rw [mem_straightRankSubsets] at hR
      rw [Finset.mem_powersetCard] at hS₃
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hS₃.1, hR.1, hS₃.2,
        show m - c₃ = c₂ + c₁ by omega]
    have step2 : ∀ R ∈ straightRankSubsets r m,
        ∑ S₃ ∈ R.powersetCard c₃, ((R \ S₃).powersetCard c₂).card =
          m.choose c₃ * (c₂ + c₁).choose c₂ := by
      intro R hR
      rw [Finset.sum_congr rfl (step1 R hR), Finset.sum_const, Nat.nsmul_eq_mul,
        Finset.card_powersetCard, (mem_straightRankSubsets.mp hR).1]
    rw [Finset.sum_congr rfl step2, Finset.sum_const, Nat.nsmul_eq_mul]
    ring
  rw [heq, Finset.card_biUnion hpw, Finset.sum_congr rfl hfib_card, Finset.sum_const,
    Nat.nsmul_eq_mul, hT_card]

/-! ### Shape characterizations of rank-multiplicity hand types -/

private def geThreeRanks {r : ℕ} (s : Finset (Card r)) : Finset (Fin r) :=
  rankSetOfCount s 4 ∪ rankSetOfCount s 3

private def geTwoRanks {r : ℕ} (s : Finset (Card r)) : Finset (Fin r) :=
  geThreeRanks s ∪ rankSetOfCount s 2

private theorem mem_geThreeRanks {r : ℕ} (s : Finset (Card r)) {k : Fin r} :
    k ∈ geThreeRanks s ↔ 3 ≤ rankCount s k := by
  simp only [geThreeRanks, Finset.mem_union, mem_rankSetOfCount]
  have := rankCount_le_four s k
  omega

private theorem mem_geTwoRanks {r : ℕ} (s : Finset (Card r)) {k : Fin r} :
    k ∈ geTwoRanks s ↔ 2 ≤ rankCount s k := by
  simp only [geTwoRanks, Finset.mem_union, mem_geThreeRanks, mem_rankSetOfCount]
  omega

private theorem card_geThreeRanks {r : ℕ} (s : Finset (Card r)) :
    (geThreeRanks s).card = (rankSetOfCount s 4).card + (rankSetOfCount s 3).card :=
  Finset.card_union_of_disjoint (disjoint_rankSetOfCount s (by decide))

private theorem card_geTwoRanks {r : ℕ} (s : Finset (Card r)) :
    (geTwoRanks s).card =
      (rankSetOfCount s 4).card + (rankSetOfCount s 3).card + (rankSetOfCount s 2).card := by
  rw [geTwoRanks, Finset.card_union_of_disjoint, card_geThreeRanks]
  simp [geThreeRanks, disjoint_rankSetOfCount s]

private theorem fourOfAKind_iff_card {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ContainsHand r .fourOfAKind s ↔ 1 ≤ (rankSetOfCount s 4).card := by
  rw [containsHand_fourOfAKind_iff hs, Nat.succ_le_iff, Finset.card_pos]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, mem_rankSetOfCount.mpr ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, (mem_rankSetOfCount.mp hk).ge⟩⟩
  have := rankCount_le_four s k
  omega

private theorem threeOfAKind_iff_card {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ContainsHand r .threeOfAKind s ↔
      1 ≤ (rankSetOfCount s 4).card + (rankSetOfCount s 3).card := by
  rw [containsHand_threeOfAKind_iff hs, ← card_geThreeRanks, Nat.succ_le_iff, Finset.card_pos]
  simp only [Finset.Nonempty, mem_geThreeRanks]

private theorem onePair_iff_card {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ContainsHand r .onePair s ↔
      1 ≤ (rankSetOfCount s 4).card + (rankSetOfCount s 3).card + (rankSetOfCount s 2).card := by
  rw [containsHand_onePair_iff hs, ← card_geTwoRanks, Nat.succ_le_iff, Finset.card_pos]
  simp only [Finset.Nonempty, mem_geTwoRanks]

private theorem twoPair_iff_card {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ContainsHand r .twoPair s ↔
      2 ≤ (rankSetOfCount s 4).card + (rankSetOfCount s 3).card + (rankSetOfCount s 2).card ∨
        1 ≤ (rankSetOfCount s 4).card := by
  rw [containsHand_twoPair_iff hs, ← containsHand_fourOfAKind_iff hs, fourOfAKind_iff_card hs,
    ← card_geTwoRanks, show (2 ≤ (geTwoRanks s).card) ↔ 1 < (geTwoRanks s).card by omega,
    Finset.one_lt_card_iff]
  simp only [mem_geTwoRanks]
  constructor
  · rintro (⟨k₁, k₂, hne, hk1, hk2⟩ | h)
    · exact Or.inl ⟨k₁, k₂, hk1, hk2, hne⟩
    · exact Or.inr h
  · rintro (⟨k₁, k₂, hk1, hk2, hne⟩ | h)
    · exact Or.inl ⟨k₁, k₂, hne, hk1, hk2⟩
    · exact Or.inr h

private theorem fullHouse_iff_card {r : ℕ} {s : Finset (Card r)} :
    ContainsHand r .fullHouse s ↔
      1 ≤ (rankSetOfCount s 4).card + (rankSetOfCount s 3).card ∧
        2 ≤ (rankSetOfCount s 4).card + (rankSetOfCount s 3).card +
          (rankSetOfCount s 2).card := by
  rw [containsHand_fullHouse_iff, ← card_geTwoRanks, ← card_geThreeRanks]
  constructor
  · rintro ⟨k₁, k₂, hne, hk₁, hk₂⟩
    have h₁ : k₁ ∈ geThreeRanks s := (mem_geThreeRanks s).mpr hk₁
    have h₂ : k₂ ∈ geTwoRanks s := (mem_geTwoRanks s).mpr hk₂
    refine ⟨Finset.card_pos.mpr ⟨k₁, h₁⟩, ?_⟩
    have hpair : ({k₁, k₂} : Finset (Fin r)) ⊆ geTwoRanks s :=
      Finset.insert_subset (Finset.mem_union_left _ h₁) (Finset.singleton_subset_iff.mpr h₂)
    have hcard := Finset.card_le_card hpair
    rwa [Finset.card_pair hne] at hcard
  · rintro ⟨h1, h2⟩
    obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp h1
    have hk₁A : k₁ ∈ geTwoRanks s := Finset.mem_union_left _ hk₁
    have herase : 0 < ((geTwoRanks s).erase k₁).card := by
      rw [Finset.card_erase_of_mem hk₁A]; omega
    obtain ⟨k₂, hk₂⟩ := Finset.card_pos.mp herase
    rw [Finset.mem_erase] at hk₂
    exact ⟨k₁, k₂, hk₂.1.symm, (mem_geThreeRanks s).mp hk₁, (mem_geTwoRanks s).mp hk₂.2⟩

theorem containsHand_fourOfAKind_iff_shapes {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ContainsHand r .fourOfAKind s ↔
      HasShape 1 1 0 0 s ∨ HasShape 1 0 1 1 s ∨ HasShape 1 0 0 3 s := by
  have h7 := sum_shape_of_card_seven hs
  rw [fourOfAKind_iff_card hs]
  simp only [hasShape_iff]
  constructor
  · intro h
    have h4 : (rankSetOfCount s 4).card = 1 := by omega
    rcases (by omega : (rankSetOfCount s 3).card = 1 ∨ (rankSetOfCount s 3).card = 0) with
      h3 | h3
    · exact Or.inl ⟨h4, h3, by omega, by omega⟩
    · rcases (by omega : (rankSetOfCount s 2).card = 1 ∨ (rankSetOfCount s 2).card = 0) with
        h2 | h2
      · exact Or.inr (Or.inl ⟨h4, h3, h2, by omega⟩)
      · exact Or.inr (Or.inr ⟨h4, h3, h2, by omega⟩)
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega

theorem fourOfAKind_and_fullHouse_iff_shapes {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    (ContainsHand r .fourOfAKind s ∧ ContainsHand r .fullHouse s) ↔
      HasShape 1 1 0 0 s ∨ HasShape 1 0 1 1 s := by
  have h7 := sum_shape_of_card_seven hs
  rw [fourOfAKind_iff_card hs, fullHouse_iff_card]
  simp only [hasShape_iff]
  omega

theorem fourOfAKind_and_not_fullHouse_iff_shape {r : ℕ} {s : Finset (Card r)}
    (hs : s.card = 7) :
    (ContainsHand r .fourOfAKind s ∧ ¬ ContainsHand r .fullHouse s) ↔ HasShape 1 0 0 3 s := by
  have h7 := sum_shape_of_card_seven hs
  rw [fourOfAKind_iff_card hs, fullHouse_iff_card]
  simp only [hasShape_iff]
  omega

theorem fullHouse_and_not_fourOfAKind_iff_shapes {r : ℕ} {s : Finset (Card r)}
    (hs : s.card = 7) :
    (ContainsHand r .fullHouse s ∧ ¬ ContainsHand r .fourOfAKind s) ↔
      HasShape 0 2 0 1 s ∨ HasShape 0 1 2 0 s ∨ HasShape 0 1 1 2 s := by
  have h7 := sum_shape_of_card_seven hs
  rw [fullHouse_iff_card, fourOfAKind_iff_card hs]
  simp only [hasShape_iff]
  omega

theorem containsHand_fullHouse_iff_shapes {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ContainsHand r .fullHouse s ↔
      HasShape 1 1 0 0 s ∨ HasShape 1 0 1 1 s ∨ HasShape 0 2 0 1 s ∨
        HasShape 0 1 2 0 s ∨ HasShape 0 1 1 2 s := by
  have h7 := sum_shape_of_card_seven hs
  rw [fullHouse_iff_card]
  simp only [hasShape_iff]
  constructor
  · rintro ⟨h34, h234⟩
    rcases (by omega : (rankSetOfCount s 4).card = 1 ∨ (rankSetOfCount s 4).card = 0) with
      h4 | h4
    · rcases (by omega : (rankSetOfCount s 3).card = 1 ∨ (rankSetOfCount s 3).card = 0) with
        h3 | h3
      · exact Or.inl ⟨h4, h3, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨h4, h3, by omega, by omega⟩)
    · rcases (by omega : (rankSetOfCount s 3).card = 2 ∨ (rankSetOfCount s 3).card = 1) with
        h3 | h3
      · exact Or.inr (Or.inr (Or.inl ⟨h4, h3, by omega, by omega⟩))
      · rcases (by omega : (rankSetOfCount s 2).card = 2 ∨ (rankSetOfCount s 2).card = 1) with
          h2 | h2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h3, h2, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, h3, h2, by omega⟩)))
  · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega

theorem threeOfAKind_and_not_twoPair_iff_shape {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    (ContainsHand r .threeOfAKind s ∧ ¬ ContainsHand r .twoPair s) ↔ HasShape 0 1 0 4 s := by
  have h7 := sum_shape_of_card_seven hs
  rw [threeOfAKind_iff_card hs, twoPair_iff_card hs]
  simp only [hasShape_iff]
  omega

theorem threeOfAKind_not_fullHouse_not_fourOfAKind_iff_shape {r : ℕ} {s : Finset (Card r)}
    (hs : s.card = 7) :
    (ContainsHand r .threeOfAKind s ∧ ¬ ContainsHand r .fullHouse s ∧
      ¬ ContainsHand r .fourOfAKind s) ↔ HasShape 0 1 0 4 s := by
  have h7 := sum_shape_of_card_seven hs
  rw [threeOfAKind_iff_card hs, fullHouse_iff_card, fourOfAKind_iff_card hs]
  simp only [hasShape_iff]
  omega

theorem twoPair_and_not_threeOfAKind_iff_shapes {r : ℕ} {s : Finset (Card r)}
    (hs : s.card = 7) :
    (ContainsHand r .twoPair s ∧ ¬ ContainsHand r .threeOfAKind s) ↔
      HasShape 0 0 3 1 s ∨ HasShape 0 0 2 3 s := by
  have h7 := sum_shape_of_card_seven hs
  rw [twoPair_iff_card hs, threeOfAKind_iff_card hs]
  simp only [hasShape_iff]
  omega

theorem onePair_only_iff_shape {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    (ContainsHand r .onePair s ∧ ¬ ContainsHand r .twoPair s ∧
      ¬ ContainsHand r .threeOfAKind s) ↔ HasShape 0 0 1 5 s := by
  have h7 := sum_shape_of_card_seven hs
  rw [onePair_iff_card hs, twoPair_iff_card hs, threeOfAKind_iff_card hs]
  simp only [hasShape_iff]
  omega

theorem not_onePair_iff_shape {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ¬ ContainsHand r .onePair s ↔ HasShape 0 0 0 7 s := by
  have h7 := sum_shape_of_card_seven hs
  rw [onePair_iff_card hs]
  simp only [hasShape_iff]
  omega

/-! ### Exact frequency formulas for all `r : ℕ` -/

private theorem card_filter_or_disjoint {α : Type*} (S : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ x ∈ S, P x → Q x → False) :
    (S.filter (fun x ↦ P x ∨ Q x)).card = (S.filter P).card + (S.filter Q).card := by
  classical
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hxP hxQ
  exact hdisj x (Finset.mem_filter.mp hxP).1 (Finset.mem_filter.mp hxP).2
    (Finset.mem_filter.mp hxQ).2

theorem freq_highCard (r : ℕ) : freq r .highCard = (4 * r).choose 7 := by
  rw [freq_def]
  have hfilt : (SevenCardHands r).filter (ContainsHand r .highCard) = SevenCardHands r := by
    ext s
    simp only [Finset.mem_filter, and_iff_left_iff_imp, mem_sevenCardHands]
    intro hs
    exact (containsHand_highCard_iff hs).mpr trivial
  rw [hfilt, card_sevenCardHands]

theorem freq_fourOfAKind (r : ℕ) : freq r .fourOfAKind = r * (4 * r - 4).choose 3 := by
  let fullRank : Fin r → Finset (Card r) := fun k ↦ Finset.univ.filter (fun c ↦ c.rank = k)
  let otherRank : Fin r → Finset (Card r) := fun k ↦ Finset.univ.filter (fun c ↦ c.rank ≠ k)
  have hcard_full : ∀ k : Fin r, (fullRank k).card = 4 := fun k ↦ by
    rw [show (4 : ℕ) = (Finset.univ : Finset Suit).card by rw [Finset.card_univ, card_suit]]
    symm
    refine Finset.card_bij (fun σ _ ↦ ⟨k, σ⟩) (fun _ _ ↦ by simp [fullRank])
      (fun _ _ _ _ h ↦ congrArg Card.suit h) (fun c hc ↦ ⟨c.suit, Finset.mem_univ _, ?_⟩)
    simp only [fullRank, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact Card.ext hc.symm rfl
  have hcard_other : ∀ k : Fin r, (otherRank k).card = 4 * r - 4 := fun k ↦ by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Card r)))
      (fun c : Card r ↦ c.rank = k)
    rw [Finset.card_univ, card_card] at hsum
    change (fullRank k).card + (otherRank k).card = 4 * r at hsum
    rw [hcard_full k] at hsum
    omega
  let U := (Finset.univ : Finset (Fin r)).sigma (fun k ↦ (otherRank k).powersetCard 3)
  have hUcard : U.card = r * (4 * r - 4).choose 3 := by
    rw [Finset.card_sigma]
    have hcongr : ∀ k ∈ (Finset.univ : Finset (Fin r)),
        ((otherRank k).powersetCard 3).card = (4 * r - 4).choose 3 := fun k _ ↦ by
      rw [Finset.card_powersetCard, hcard_other k]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
  rw [freq_def, ← hUcard]
  symm
  refine Finset.card_bij (fun p _ ↦ fullRank p.1 ∪ p.2) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun s hs ↦ ?_)
  · simp only [U, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp
    have hdisj : Disjoint (fullRank p.1) p.2 := by
      rw [Finset.disjoint_right]
      intro c hcP hcF
      exact (Finset.mem_filter.mp (hp.1 hcP)).2 (Finset.mem_filter.mp hcF).2
    have hscard : (fullRank p.1 ∪ p.2).card = 7 := by
      rw [Finset.card_union_of_disjoint hdisj, hcard_full p.1, hp.2]
    rw [Finset.mem_filter, mem_sevenCardHands]
    refine ⟨hscard, (containsHand_fourOfAKind_iff hscard).mpr ⟨p.1, ?_⟩⟩
    rw [rankCount_def, ← hcard_full p.1]
    exact Finset.card_le_card (fun c hc ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ hc, (Finset.mem_filter.mp hc).2⟩)
  · rcases p₁ with ⟨k₁, B₁⟩
    rcases p₂ with ⟨k₂, B₂⟩
    simp only [U, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp₁ hp₂
    have hd1 : Disjoint (fullRank k₁) B₁ := by
      rw [Finset.disjoint_right]
      intro c hcB hcF
      exact (Finset.mem_filter.mp (hp₁.1 hcB)).2 (Finset.mem_filter.mp hcF).2
    have hd2 : Disjoint (fullRank k₂) B₂ := by
      rw [Finset.disjoint_right]
      intro c hcB hcF
      exact (Finset.mem_filter.mp (hp₂.1 hcB)).2 (Finset.mem_filter.mp hcF).2
    have hkeq : k₁ = k₂ := by
      by_contra hne
      have hd12 : Disjoint (fullRank k₁) (fullRank k₂) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        exact hne ((Finset.mem_filter.mp hc1).2.symm.trans (Finset.mem_filter.mp hc2).2)
      have hsub : fullRank k₁ ∪ fullRank k₂ ⊆ fullRank k₁ ∪ B₁ :=
        Finset.union_subset Finset.subset_union_left (heq.symm ▸ Finset.subset_union_left)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd1,
        hcard_full k₁, hcard_full k₂, hp₁.2] at hle
      omega
    subst hkeq
    have hBeq : B₁ = B₂ := by
      have := congrArg (fun X ↦ X \ fullRank k₁) heq
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
    subst hBeq
    rfl
  · rw [Finset.mem_filter, mem_sevenCardHands] at hs
    obtain ⟨k, hk⟩ := (containsHand_fourOfAKind_iff hs.1).mp hs.2
    have hsub_full : s.filter (fun c ↦ c.rank = k) = fullRank k :=
      Finset.eq_of_subset_of_card_le
        (Finset.filter_subset_filter _ (Finset.subset_univ _))
        (by rw [hcard_full k, ← rankCount_def]; exact hk)
    have hk_sub : fullRank k ⊆ s := hsub_full ▸ Finset.filter_subset _ _
    refine ⟨⟨k, s \ fullRank k⟩, ?_, Finset.union_sdiff_of_subset hk_sub⟩
    simp only [U, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · dsimp only [fullRank] at hc
      rw [Finset.mem_sdiff, Finset.mem_filter] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hrk ↦ hc.2 ⟨Finset.mem_univ _, hrk⟩⟩
    · rw [Finset.card_sdiff_of_subset hk_sub, hs.1, hcard_full k]

theorem freq_onePair (r : ℕ) : freq r .onePair = (4 * r).choose 7 - r.choose 7 * 4 ^ 7 := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := SevenCardHands r) (ContainsHand r .onePair)
  have hneg : (SevenCardHands r).filter (fun s ↦ ¬ ContainsHand r .onePair s) =
      (SevenCardHands r).filter (HasShape 0 0 0 7) :=
    Finset.filter_congr (fun s hs ↦ not_onePair_iff_shape (mem_sevenCardHands.mp hs))
  have h0007 : ((SevenCardHands r).filter (HasShape 0 0 0 7)).card = r.choose 7 * 4 ^ 7 := by
    rw [card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 0) (c₂ := 0) (c₁ := 7) rfl]
    simp
  rw [← freq_def, hneg, h0007, card_sevenCardHands] at hpart
  omega

theorem freq_fullHouse_shapes (r : ℕ) :
    freq r .fullHouse = r * (r - 1) * 4 + r * (r - 1) * (r - 2) * 24 +
      r.choose 2 * (r - 2) * 64 + r * (r - 1).choose 2 * 144 +
      r * (r - 1) * (r - 2).choose 2 * 384 := by
  rw [freq_def, Finset.filter_congr
    (fun s hs ↦ containsHand_fullHouse_iff_shapes (mem_sevenCardHands.mp hs))]
  rw [card_filter_or_disjoint, card_filter_or_disjoint, card_filter_or_disjoint,
    card_filter_or_disjoint]
  · rw [card_sevenCardHands_filter_hasShape (c₄ := 1) (c₃ := 1) (c₂ := 0) (c₁ := 0) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 1) (c₃ := 0) (c₂ := 1) (c₁ := 1) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 2) (c₂ := 0) (c₁ := 1) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 1) (c₂ := 2) (c₁ := 0) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 1) (c₂ := 1) (c₁ := 2) rfl]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.sub_sub]
    ring
  · rintro s _ h1 h2; exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s _ h1 (h2 | h2) <;> exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s _ h1 (h2 | h2 | h2) <;> exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s _ h1 (h2 | h2 | h2 | h2) <;> exact absurd (hasShape_unique h1 h2) (by decide)

theorem freq_threeOfAKind_shapes (r : ℕ) :
    freq r .threeOfAKind = freq r .fourOfAKind + r.choose 2 * (r - 2) * 64 +
      r * (r - 1).choose 2 * 144 + r * (r - 1) * (r - 2).choose 2 * 384 +
      r * (r - 1).choose 4 * 1024 := by
  have hcongr : (SevenCardHands r).filter (ContainsHand r .threeOfAKind) =
      (SevenCardHands r).filter (fun s ↦ ContainsHand r .fourOfAKind s ∨
        HasShape 0 2 0 1 s ∨ HasShape 0 1 2 0 s ∨ HasShape 0 1 1 2 s ∨ HasShape 0 1 0 4 s) := by
    refine Finset.filter_congr (fun s hs ↦ ?_)
    have hs7 := mem_sevenCardHands.mp hs
    have hfh := fullHouse_and_not_fourOfAKind_iff_shapes hs7
    have h3x := threeOfAKind_not_fullHouse_not_fourOfAKind_iff_shape hs7
    have h43 := containsHand_fourOfAKind_implies_threeOfAKind hs7
    have hfh3 := containsHand_fullHouse_implies_threeOfAKind hs7
    tauto
  rw [freq_def, hcongr, card_filter_or_disjoint, card_filter_or_disjoint,
    card_filter_or_disjoint, card_filter_or_disjoint, ← freq_def]
  · rw [card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 2) (c₂ := 0) (c₁ := 1) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 1) (c₂ := 2) (c₁ := 0) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 1) (c₂ := 1) (c₁ := 2) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 1) (c₂ := 0) (c₁ := 4) rfl]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.sub_sub]
    ring
  · rintro s _ h1 h2; exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s _ h1 (h2 | h2) <;> exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s _ h1 (h2 | h2 | h2) <;> exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s hs h4 (h2 | h2 | h2 | h2)
    all_goals
      rcases (containsHand_fourOfAKind_iff_shapes (mem_sevenCardHands.mp hs)).mp h4 with
        h1 | h1 | h1 <;> exact absurd (hasShape_unique h1 h2) (by decide)

theorem freq_twoPair_shapes (r : ℕ) :
    freq r .twoPair = freq r .fourOfAKind + r.choose 2 * (r - 2) * 64 +
      r * (r - 1).choose 2 * 144 + r * (r - 1) * (r - 2).choose 2 * 384 +
      r.choose 3 * (r - 3) * 864 + r.choose 2 * (r - 2).choose 3 * 2304 := by
  have hcongr : (SevenCardHands r).filter (ContainsHand r .twoPair) =
      (SevenCardHands r).filter (fun s ↦ ContainsHand r .fourOfAKind s ∨
        HasShape 0 2 0 1 s ∨ HasShape 0 1 2 0 s ∨ HasShape 0 1 1 2 s ∨
        HasShape 0 0 3 1 s ∨ HasShape 0 0 2 3 s) := by
    refine Finset.filter_congr (fun s hs ↦ ?_)
    have hs7 := mem_sevenCardHands.mp hs
    have h7 := sum_shape_of_card_seven hs7
    rw [twoPair_iff_card hs7, fourOfAKind_iff_card hs7]
    simp only [hasShape_iff]
    omega
  rw [freq_def, hcongr, card_filter_or_disjoint, card_filter_or_disjoint,
    card_filter_or_disjoint, card_filter_or_disjoint, card_filter_or_disjoint, ← freq_def]
  · rw [card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 2) (c₂ := 0) (c₁ := 1) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 1) (c₂ := 2) (c₁ := 0) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 1) (c₂ := 1) (c₁ := 2) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 0) (c₂ := 3) (c₁ := 1) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 0) (c₂ := 2) (c₁ := 3) rfl]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.sub_sub]
    ring
  · rintro s _ h1 h2; exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s _ h1 (h2 | h2) <;> exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s _ h1 (h2 | h2 | h2) <;> exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s _ h1 (h2 | h2 | h2 | h2) <;> exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s hs h4 (h2 | h2 | h2 | h2 | h2)
    all_goals
      rcases (containsHand_fourOfAKind_iff_shapes (mem_sevenCardHands.mp hs)).mp h4 with
        h1 | h1 | h1 <;> exact absurd (hasShape_unique h1 h2) (by decide)

theorem freq_straight_shapes (r : ℕ) :
    freq r .straight = (straightRankSubsets r 5).card * 28160 +
      (straightRankSubsets r 6).card * 36864 +
      (straightRankSubsets r 7).card * 16384 := by
  have hcongr : (SevenCardHands r).filter (ContainsHand r .straight) =
      (SevenCardHands r).filter (fun s ↦
        (HasShape 0 1 0 4 s ∧ ContainsHand r .straight s) ∨
        (HasShape 0 0 2 3 s ∧ ContainsHand r .straight s) ∨
        (HasShape 0 0 1 5 s ∧ ContainsHand r .straight s) ∨
        (HasShape 0 0 0 7 s ∧ ContainsHand r .straight s)) := by
    refine Finset.filter_congr (fun s hs ↦ ?_)
    have hs7 := mem_sevenCardHands.mp hs
    constructor
    · intro hst
      have hge5 := card_image_rank_ge_five_of_straight hst
      have h7 := sum_shape_of_card_seven hs7
      have hself : HasShape (rankSetOfCount s 4).card (rankSetOfCount s 3).card
          (rankSetOfCount s 2).card (rankSetOfCount s 1).card s :=
        hasShape_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
      rw [card_image_rank_of_hasShape hself] at hge5
      simp only [hasShape_iff]
      have h4 : (rankSetOfCount s 4).card = 0 := by omega
      rcases (by omega : (rankSetOfCount s 3).card = 1 ∨ (rankSetOfCount s 3).card = 0) with
        h3 | h3
      · exact Or.inl ⟨⟨h4, h3, by omega, by omega⟩, hst⟩
      · rcases (by omega : (rankSetOfCount s 2).card = 2 ∨ (rankSetOfCount s 2).card = 1 ∨
          (rankSetOfCount s 2).card = 0) with h2 | h2 | h2
        · exact Or.inr (Or.inl ⟨⟨h4, h3, h2, by omega⟩, hst⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨h4, h3, h2, by omega⟩, hst⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨h4, h3, h2, by omega⟩, hst⟩))
    · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  rw [freq_def, hcongr, card_filter_or_disjoint, card_filter_or_disjoint,
    card_filter_or_disjoint]
  · rw [card_sevenCardHands_filter_hasShape_straight (by decide),
      card_sevenCardHands_filter_hasShape_straight (by decide),
      card_sevenCardHands_filter_hasShape_straight (by decide),
      card_sevenCardHands_filter_hasShape_straight (by decide)]
    have hc : (5 : ℕ).choose 2 = 10 := rfl
    simp only [Nat.zero_add, Nat.add_zero, Nat.choose_zero_right, Nat.choose_one_right, hc]
    ring
  · rintro s _ ⟨h1, _⟩ ⟨h2, _⟩; exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s _ ⟨h1, _⟩ (⟨h2, _⟩ | ⟨h2, _⟩) <;> exact absurd (hasShape_unique h1 h2) (by decide)
  · rintro s _ ⟨h1, _⟩ (⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩) <;>
      exact absurd (hasShape_unique h1 h2) (by decide)

theorem sum_freq_gt_card_sevenCardHands {r : ℕ} (hr : 5 ≤ r) :
    (4 * r).choose 7 < ∑ h : HandType, freq r h := by
  have hle : ∑ h ∈ ({.highCard, .fourOfAKind} : Finset HandType), freq r h ≤
      ∑ h : HandType, freq r h :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair (by decide), freq_highCard, freq_fourOfAKind] at hle
  have hpos : 0 < r * (4 * r - 4).choose 3 :=
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  omega

end

end Papers.arxiv_2511_06145
