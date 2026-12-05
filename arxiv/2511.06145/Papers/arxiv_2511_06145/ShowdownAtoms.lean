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
public import Papers.arxiv_2511_06145.Defs
public import Papers.arxiv_2511_06145.FlushCounting
public import Papers.arxiv_2511_06145.ProfileCounting
public import Papers.arxiv_2511_06145.StraightCounting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Boolean Atom Decomposition of Seven-Card Poker Showdown Frequencies

Partition of `SevenCardHands r` into 22 mutually disjoint Boolean atoms `HandAtom` on which
`ContainsHand r h s` is constant for every `h : HandType`, exact closed-form counts
`atomCount r a` for all `r : ℕ`, and reduction of `showdownFreq r h gt` to a finite sum over
`HandAtom`.

## Main declarations

- `Papers.arxiv_2511_06145.HandAtom`: the 22 disjoint Boolean atoms partitioning `S_r`.
- `Papers.arxiv_2511_06145.atomPred`, `atomHas`, `atomCount`: atom predicate, Boolean hand
  containment indicator, and closed-form cardinality for all `r : ℕ`.
- `Papers.arxiv_2511_06145.containsHand_iff_atomHas`, `atomCount_eq`: invariance and counts.
- `Papers.arxiv_2511_06145.showdownFreq_eq_sum_atoms`, `showdownFreq_eq_sum_atomCount`,
  `sum_atomCount`: master showdown-frequency formulas and total-hand sum check.

## Source correspondence

- `poker_arxiv.tex` (`arXiv:2511.06145v1`), Section 3.1 and
  Section 4 (Table 1 and Table 2).

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2511_06145

public section

/-- The 22 Boolean atoms partitioning `SevenCardHands r` and determining `ContainsHand r h` for
every `h : HandType`. -/
inductive HandAtom : Type
  | fhAndFourOfAKind | fourOfAKindOnly | fhNotFourOfAKind | threePair
  | twoPairSF | twoPairFl | twoPairSt | twoPairNone
  | threeOfAKindSF | threeOfAKindFl | threeOfAKindSt | threeOfAKindNone
  | onePairSF | onePairFlSt | onePairFl | onePairSt | onePairNone
  | noPairSF | noPairFlSt | noPairFl | noPairSt | noPairNone
  deriving DecidableEq, Repr

/-- Explicit equivalence between `HandAtom` and `Fin 22`. -/
@[expose] def handAtomEquivFin22 : HandAtom ≃ Fin 22 where
  toFun
    | .fhAndFourOfAKind => 0 | .fourOfAKindOnly => 1 | .fhNotFourOfAKind => 2 | .threePair => 3
    | .twoPairSF => 4 | .twoPairFl => 5 | .twoPairSt => 6 | .twoPairNone => 7
    | .threeOfAKindSF => 8 | .threeOfAKindFl => 9 | .threeOfAKindSt => 10
    | .threeOfAKindNone => 11 | .onePairSF => 12 | .onePairFlSt => 13 | .onePairFl => 14
    | .onePairSt => 15 | .onePairNone => 16 | .noPairSF => 17 | .noPairFlSt => 18
    | .noPairFl => 19 | .noPairSt => 20 | .noPairNone => 21
  invFun
    | 0 => .fhAndFourOfAKind | 1 => .fourOfAKindOnly | 2 => .fhNotFourOfAKind | 3 => .threePair
    | 4 => .twoPairSF | 5 => .twoPairFl | 6 => .twoPairSt | 7 => .twoPairNone
    | 8 => .threeOfAKindSF | 9 => .threeOfAKindFl | 10 => .threeOfAKindSt
    | 11 => .threeOfAKindNone | 12 => .onePairSF | 13 => .onePairFlSt | 14 => .onePairFl
    | 15 => .onePairSt | 16 => .onePairNone | 17 => .noPairSF | 18 => .noPairFlSt
    | 19 => .noPairFl | 20 => .noPairSt | ⟨21, _⟩ => .noPairNone
    | ⟨n + 22, h⟩ => absurd h (by omega)
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeHandAtom : Fintype HandAtom :=
  Fintype.ofEquiv (Fin 22) handAtomEquivFin22.symm

/-- There are exactly 22 Boolean atoms in `HandAtom`. -/
@[simp] theorem card_handAtom : Fintype.card HandAtom = 22 := by
  rw [Fintype.card_congr handAtomEquivFin22, Fintype.card_fin]

/-- Predicate selecting the 7-card hands belonging to atom `a`. -/
@[expose] def atomPred (r : ℕ) (a : HandAtom) : Finset (Card r) → Prop :=
  let fl := ContainsHand r .flush; let st := ContainsHand r .straight
  let sf := ContainsHand r .straightFlush
  match a with
  | .fhAndFourOfAKind => fun s ↦ HasShape 1 1 0 0 s ∨ HasShape 1 0 1 1 s
  | .fourOfAKindOnly => HasShape 1 0 0 3
  | .fhNotFourOfAKind => fun s ↦ HasShape 0 2 0 1 s ∨ HasShape 0 1 2 0 s ∨ HasShape 0 1 1 2 s
  | .threePair => HasShape 0 0 3 1
  | .twoPairSF => fun s ↦ HasShape 0 0 2 3 s ∧ sf s
  | .twoPairFl => fun s ↦ HasShape 0 0 2 3 s ∧ fl s ∧ ¬ st s
  | .twoPairSt => fun s ↦ HasShape 0 0 2 3 s ∧ st s ∧ ¬ fl s
  | .twoPairNone => fun s ↦ HasShape 0 0 2 3 s ∧ ¬ fl s ∧ ¬ st s
  | .threeOfAKindSF => fun s ↦ HasShape 0 1 0 4 s ∧ sf s
  | .threeOfAKindFl => fun s ↦ HasShape 0 1 0 4 s ∧ fl s ∧ ¬ st s
  | .threeOfAKindSt => fun s ↦ HasShape 0 1 0 4 s ∧ st s ∧ ¬ fl s
  | .threeOfAKindNone => fun s ↦ HasShape 0 1 0 4 s ∧ ¬ fl s ∧ ¬ st s
  | .onePairSF => fun s ↦ HasShape 0 0 1 5 s ∧ sf s
  | .onePairFlSt => fun s ↦ HasShape 0 0 1 5 s ∧ fl s ∧ st s ∧ ¬ sf s
  | .onePairFl => fun s ↦ HasShape 0 0 1 5 s ∧ fl s ∧ ¬ st s
  | .onePairSt => fun s ↦ HasShape 0 0 1 5 s ∧ st s ∧ ¬ fl s
  | .onePairNone => fun s ↦ HasShape 0 0 1 5 s ∧ ¬ fl s ∧ ¬ st s
  | .noPairSF => fun s ↦ HasShape 0 0 0 7 s ∧ sf s
  | .noPairFlSt => fun s ↦ HasShape 0 0 0 7 s ∧ fl s ∧ st s ∧ ¬ sf s
  | .noPairFl => fun s ↦ HasShape 0 0 0 7 s ∧ fl s ∧ ¬ st s
  | .noPairSt => fun s ↦ HasShape 0 0 0 7 s ∧ st s ∧ ¬ fl s
  | .noPairNone => fun s ↦ HasShape 0 0 0 7 s ∧ ¬ fl s ∧ ¬ st s

instance instDecidableAtomPred (r : ℕ) (a : HandAtom) : DecidablePred (atomPred r a) :=
  fun s ↦ by cases a <;> dsimp only [atomPred] <;> infer_instance

/-- Boolean truth value of `ContainsHand r h s` for any 7-card hand `s` in atom `a`. -/
@[expose] def atomHas (a : HandAtom) (h : HandType) : Bool :=
  match h with
  | .highCard => true
  | .onePair => match a with
      | .noPairSF | .noPairFlSt | .noPairFl | .noPairSt | .noPairNone => false | _ => true
  | .twoPair => match a with
      | .fhAndFourOfAKind | .fourOfAKindOnly | .fhNotFourOfAKind | .threePair
      | .twoPairSF | .twoPairFl | .twoPairSt | .twoPairNone => true | _ => false
  | .threeOfAKind => match a with
      | .fhAndFourOfAKind | .fourOfAKindOnly | .fhNotFourOfAKind | .threeOfAKindSF
      | .threeOfAKindFl | .threeOfAKindSt | .threeOfAKindNone => true | _ => false
  | .fullHouse => match a with | .fhAndFourOfAKind | .fhNotFourOfAKind => true | _ => false
  | .fourOfAKind => match a with | .fhAndFourOfAKind | .fourOfAKindOnly => true | _ => false
  | .straight => match a with
      | .twoPairSF | .twoPairSt | .threeOfAKindSF | .threeOfAKindSt | .onePairSF
      | .onePairFlSt | .onePairSt | .noPairSF | .noPairFlSt | .noPairSt => true | _ => false
  | .flush => match a with
      | .twoPairSF | .twoPairFl | .threeOfAKindSF | .threeOfAKindFl | .onePairSF
      | .onePairFlSt | .onePairFl | .noPairSF | .noPairFlSt | .noPairFl => true | _ => false
  | .straightFlush => match a with
      | .twoPairSF | .threeOfAKindSF | .onePairSF | .noPairSF => true | _ => false

/-- Closed-form cardinality of atom `a` in `SevenCardHands r` for arbitrary `r : ℕ`. -/
@[expose] def atomCount (r : ℕ) (a : HandAtom) : ℕ :=
  let sr5 := (straightRankSubsets r 5).card; let sr6 := (straightRankSubsets r 6).card
  let sr7 := (straightRankSubsets r 7).card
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

/-! ### Partition, uniqueness, and Boolean atom invariance -/

/-- When a flush hand has exactly 5 distinct ranks, straight containment coincides with
straight-flush containment. -/
theorem containsHand_straightFlush_iff_straight_of_flush_of_card_rank_eq_five {r : ℕ}
    {s : Finset (Card r)} (hfl : ContainsHand r .flush s)
    (hcard5 : (s.image Card.rank).card = 5) :
    ContainsHand r .straightFlush s ↔ ContainsHand r .straight s := by
  refine ⟨containsHand_straightFlush_implies_straight, fun hst ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := containsHand_flush_iff.mp hfl
  let A := (s.filter (fun c ↦ c.suit = σ)).image Card.rank
  have hinj : Set.InjOn Card.rank (s.filter (fun c ↦ c.suit = σ) : Set (Card r)) :=
    fun _ hc₁ _ hc₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
      exact Card.ext heq (hc₁.2.trans hc₂.2.symm)
  have hAeq : A = s.image Card.rank := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_image (Finset.filter_subset _ _))
    (by rw [hcard5, Finset.card_image_of_injOn hinj, ← suitCount_def]; exact hσ)
  rw [containsHand_straightFlush_iff_hasStraightSubset]
  exact ⟨σ, by rw [show ((s.filter (fun c ↦ c.suit = σ)).image Card.rank) = A from rfl, hAeq]
               exact containsHand_straight_iff_hasStraightSubset.mp hst⟩

private def atomGroup : HandAtom → Fin 8
  | .fhAndFourOfAKind => 0 | .fourOfAKindOnly => 1 | .fhNotFourOfAKind => 2 | .threePair => 3
  | .twoPairSF | .twoPairFl | .twoPairSt | .twoPairNone => 4
  | .threeOfAKindSF | .threeOfAKindFl | .threeOfAKindSt | .threeOfAKindNone => 5
  | .onePairSF | .onePairFlSt | .onePairFl | .onePairSt | .onePairNone => 6
  | .noPairSF | .noPairFlSt | .noPairFl | .noPairSt | .noPairNone => 7

private def atomSFClass : HandAtom → Fin 5
  | .twoPairSF | .threeOfAKindSF | .onePairSF | .noPairSF => 0
  | .onePairFlSt | .noPairFlSt => 1 | .twoPairFl | .threeOfAKindFl | .onePairFl | .noPairFl => 2
  | .twoPairSt | .threeOfAKindSt | .onePairSt | .noPairSt => 3 | _ => 4

private def groupPred (r : ℕ) (g : Fin 8) (s : Finset (Card r)) : Prop :=
  match g with
  | 0 => HasShape 1 1 0 0 s ∨ HasShape 1 0 1 1 s | 1 => HasShape 1 0 0 3 s
  | 2 => HasShape 0 2 0 1 s ∨ HasShape 0 1 2 0 s ∨ HasShape 0 1 1 2 s
  | 3 => HasShape 0 0 3 1 s | 4 => HasShape 0 0 2 3 s | 5 => HasShape 0 1 0 4 s
  | 6 => HasShape 0 0 1 5 s | 7 => HasShape 0 0 0 7 s

private def sfClassPred (r : ℕ) (c : Fin 5) (s : Finset (Card r)) : Prop :=
  match c with
  | 0 => ContainsHand r .straightFlush s
  | 1 => ContainsHand r .flush s ∧ ContainsHand r .straight s ∧ ¬ ContainsHand r .straightFlush s
  | 2 => ContainsHand r .flush s ∧ ¬ ContainsHand r .straight s
  | 3 => ContainsHand r .straight s ∧ ¬ ContainsHand r .flush s
  | 4 => ¬ ContainsHand r .flush s ∧ ¬ ContainsHand r .straight s

private theorem atomPred_iff_group_sf (r : ℕ) (a : HandAtom) (s : Finset (Card r)) :
    atomPred r a s ↔
      groupPred r (atomGroup a) s ∧ (4 ≤ atomGroup a → sfClassPred r (atomSFClass a) s) := by
  cases a <;> simp [atomPred, atomGroup, atomSFClass, groupPred, sfClassPred]

private theorem groupPred_unique {r : ℕ} {g₁ g₂ : Fin 8} {s : Finset (Card r)}
    (h₁ : groupPred r g₁ s) (h₂ : groupPred r g₂ s) : g₁ = g₂ := by
  let f : ℕ → ℕ → ℕ → Fin 8 := fun c4 c3 c2 ↦
    if c4 = 1 ∧ (c3 = 1 ∨ c2 = 1) then 0 else if c4 = 1 then 1
    else if 1 ≤ c3 ∧ 2 ≤ c3 + c2 then 2 else if c2 = 3 then 3
    else if c2 = 2 then 4 else if c3 = 1 then 5 else if c2 = 1 then 6 else 7
  have heq : ∀ g, groupPred r g s → g = f (rankSetOfCount s 4).card
      (rankSetOfCount s 3).card (rankSetOfCount s 2).card := fun g hg ↦ by
    fin_cases g <;> simp only [groupPred, hasShape_iff] at hg <;> first
      | (rcases hg with h | h <;> simp [f, h.1, h.2.1, h.2.2.1])
      | (rcases hg with h | h | h <;> simp [f, h.1, h.2.1, h.2.2.1])
      | simp [f, hg.1, hg.2.1, hg.2.2.1]
  exact (heq g₁ h₁).trans (heq g₂ h₂).symm

private theorem sfClassPred_unique {r : ℕ} {c₁ c₂ : Fin 5} {s : Finset (Card r)}
    (h₁ : sfClassPred r c₁ s) (h₂ : sfClassPred r c₂ s) : c₁ = c₂ := by
  let f : Bool → Bool → Bool → Fin 5 := fun sf fl st ↦
    if sf then 0 else if fl && st then 1 else if fl then 2 else if st then 3 else 4
  have heq : ∀ c, sfClassPred r c s → c = f (decide (ContainsHand r .straightFlush s))
      (decide (ContainsHand r .flush s)) (decide (ContainsHand r .straight s)) := fun c hc ↦ by
    have hst := containsHand_straightFlush_implies_straight (r := r) (s := s)
    have hfl := containsHand_straightFlush_implies_flush (r := r) (s := s)
    fin_cases c <;> simp only [sfClassPred] at hc
    exacts [by simp [f, hc], by simp [f, hc.1, hc.2.1, hc.2.2],
      by simp [f, hc.1, hc.2, decide_eq_false (fun h ↦ hc.2 (hst h))],
      by simp [f, hc.1, hc.2, decide_eq_false (fun h ↦ hc.2 (hfl h))],
      by simp [f, hc.1, hc.2, decide_eq_false (fun h ↦ hc.1 (hfl h))]]
  exact (heq c₁ h₁).trans (heq c₂ h₂).symm

/-- Any two atoms matching the same hand `s` must be identical. -/
theorem atomPred_unique {r : ℕ} {a₁ a₂ : HandAtom} {s : Finset (Card r)}
    (h₁ : atomPred r a₁ s) (h₂ : atomPred r a₂ s) : a₁ = a₂ := by
  let key : HandAtom → Fin 8 × Fin 5 :=
    fun a ↦ (atomGroup a, if 4 ≤ atomGroup a then atomSFClass a else 0)
  have hkinj : Function.Injective key := fun a b h ↦ by revert a b h; decide
  obtain ⟨hg₁, hsf₁⟩ := (atomPred_iff_group_sf r a₁ s).mp h₁
  obtain ⟨hg₂, hsf₂⟩ := (atomPred_iff_group_sf r a₂ s).mp h₂
  have hg : atomGroup a₁ = atomGroup a₂ := groupPred_unique hg₁ hg₂
  refine hkinj (Prod.ext hg ?_); dsimp only [key]
  split_ifs with hle₁ hle₂ hle₂
  exacts [sfClassPred_unique (hsf₁ hle₁) (hsf₂ hle₂), absurd (hg ▸ hle₁) hle₂,
    absurd (hg.symm ▸ hle₂) hle₁, rfl]

/-- Every 7-card hand satisfies `atomPred r a s` for some atom `a : HandAtom`. -/
theorem exists_atomPred_of_mem_sevenCardHands {r : ℕ} {s : Finset (Card r)}
    (hs : s ∈ SevenCardHands r) : ∃ a : HandAtom, atomPred r a s := by
  have h5sf : ∀ c₃ c₂ c₁ : ℕ, c₃ + c₂ + c₁ = 5 → HasShape 0 c₃ c₂ c₁ s →
      ContainsHand r .flush s → ContainsHand r .straight s →
      ContainsHand r .straightFlush s := fun _ _ _ h5sum hsh hfl hst ↦
    (containsHand_straightFlush_iff_straight_of_flush_of_card_rank_eq_five hfl
      (by simpa [h5sum] using card_image_rank_of_hasShape hsh)).mpr hst
  rcases hasShape_of_card_seven (mem_sevenCardHands.mp hs) with
    h | h | h | h | h | h | h | h | h | h | h
  exacts [⟨.fhAndFourOfAKind, Or.inl h⟩, ⟨.fhAndFourOfAKind, Or.inr h⟩, ⟨.fourOfAKindOnly, h⟩,
    ⟨.fhNotFourOfAKind, Or.inl h⟩, ⟨.fhNotFourOfAKind, Or.inr (Or.inl h)⟩,
    ⟨.fhNotFourOfAKind, Or.inr (Or.inr h)⟩,
    (by by_cases hfl : ContainsHand r .flush s <;> by_cases hst : ContainsHand r .straight s
        exacts [⟨.threeOfAKindSF, h, h5sf 1 0 4 rfl h hfl hst⟩, ⟨.threeOfAKindFl, h, hfl, hst⟩,
          ⟨.threeOfAKindSt, h, hst, hfl⟩, ⟨.threeOfAKindNone, h, hfl, hst⟩]),
    ⟨.threePair, h⟩,
    (by by_cases hfl : ContainsHand r .flush s <;> by_cases hst : ContainsHand r .straight s
        exacts [⟨.twoPairSF, h, h5sf 0 2 3 rfl h hfl hst⟩, ⟨.twoPairFl, h, hfl, hst⟩,
          ⟨.twoPairSt, h, hst, hfl⟩, ⟨.twoPairNone, h, hfl, hst⟩]),
    (by by_cases hsf : ContainsHand r .straightFlush s
        · exact ⟨.onePairSF, h, hsf⟩
        · by_cases hfl : ContainsHand r .flush s <;> by_cases hst : ContainsHand r .straight s
          exacts [⟨.onePairFlSt, h, hfl, hst, hsf⟩, ⟨.onePairFl, h, hfl, hst⟩,
            ⟨.onePairSt, h, hst, hfl⟩, ⟨.onePairNone, h, hfl, hst⟩]),
    (by by_cases hsf : ContainsHand r .straightFlush s
        · exact ⟨.noPairSF, h, hsf⟩
        · by_cases hfl : ContainsHand r .flush s <;> by_cases hst : ContainsHand r .straight s
          exacts [⟨.noPairFlSt, h, hfl, hst, hsf⟩, ⟨.noPairFl, h, hfl, hst⟩,
            ⟨.noPairSt, h, hst, hfl⟩, ⟨.noPairNone, h, hfl, hst⟩])]

private theorem groupPred_card_rank_le_four {r : ℕ} {g : Fin 8} {s : Finset (Card r)}
    (hg : groupPred r g s) (hle : g ≤ 3) : (s.image Card.rank).card ≤ 4 := by
  fin_cases g <;> try exact absurd hle (by decide)
  · rcases hg with h | h <;> rw [card_image_rank_of_hasShape h] <;> decide
  · rw [card_image_rank_of_hasShape hg]
  · rcases hg with h | h | h <;> rw [card_image_rank_of_hasShape h] <;> decide
  · rw [card_image_rank_of_hasShape hg]

private theorem groupPred_contains_iff {r : ℕ} {g : Fin 8} {s : Finset (Card r)} (hs : s.card = 7)
    (hg : groupPred r g s) :
    (ContainsHand r .onePair s ↔ g ≠ 7) ∧ (ContainsHand r .twoPair s ↔ g ≤ 4) ∧
      (ContainsHand r .threeOfAKind s ↔ g ≤ 2 ∨ g = 5) ∧
      (ContainsHand r .fullHouse s ↔ g = 0 ∨ g = 2) ∧
      (ContainsHand r .fourOfAKind s ↔ g ≤ 1) := by
  have hu : ∀ {g' : Fin 8}, groupPred r g' s → g = g' := fun h' ↦ groupPred_unique hg h'
  have h1p : ContainsHand r .onePair s ↔ g ≠ 7 := by
    rw [← not_not (a := ContainsHand r .onePair s), not_onePair_iff_shape hs]
    exact ⟨fun h7 hg7 ↦ by subst hg7; exact h7 hg, fun hne h7 ↦ hne (hu (g' := 7) h7)⟩
  have h4x : ContainsHand r .fourOfAKind s ↔ g ≤ 1 := by
    rw [containsHand_fourOfAKind_iff_shapes hs]; refine ⟨?_, fun hle ↦ ?_⟩
    · rintro (h | h | h) <;>
        [have := hu (g' := 0) (Or.inl h); have := hu (g' := 0) (Or.inr h);
         have := hu (g' := 1) h] <;> omega
    · rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
      exacts [hg.elim Or.inl (fun h ↦ Or.inr (Or.inl h)), Or.inr (Or.inr hg)]
  have hfh : ContainsHand r .fullHouse s ↔ g = 0 ∨ g = 2 := by
    rw [containsHand_fullHouse_iff_shapes hs]; refine ⟨?_, fun h ↦ ?_⟩
    · rintro (h | h | h | h | h); exacts [Or.inl (hu (g' := 0) (Or.inl h)),
        Or.inl (hu (g' := 0) (Or.inr h)), Or.inr (hu (g' := 2) (Or.inl h)),
        Or.inr (hu (g' := 2) (Or.inr (Or.inl h))), Or.inr (hu (g' := 2) (Or.inr (Or.inr h)))]
    · rcases h with rfl | rfl <;> simp only [groupPred] at hg <;> tauto
  have h3x : ContainsHand r .threeOfAKind s ↔ g ≤ 2 ∨ g = 5 := by
    refine ⟨fun h3 ↦ ?_, ?_⟩
    · by_cases h4 : ContainsHand r .fourOfAKind s
      · have := h4x.mp h4; omega
      · by_cases hfh' : ContainsHand r .fullHouse s
        · have := hfh.mp hfh'; omega
        · exact Or.inr (hu (g' := 5)
            ((threeOfAKind_not_fullHouse_not_fourOfAKind_iff_shape hs).mp ⟨h3, hfh', h4⟩))
    · rintro (hle | rfl)
      · by_cases hg1 : g ≤ 1
        exacts [containsHand_fourOfAKind_implies_threeOfAKind hs (h4x.mpr hg1),
          containsHand_fullHouse_implies_threeOfAKind hs (hfh.mpr (Or.inr (by omega)))]
      · exact ((threeOfAKind_not_fullHouse_not_fourOfAKind_iff_shape hs).mpr hg).1
  have h2p : ContainsHand r .twoPair s ↔ g ≤ 4 := by
    refine ⟨fun h2 ↦ ?_, fun hle ↦ ?_⟩
    · by_cases h3 : ContainsHand r .threeOfAKind s
      · rcases h3x.mp h3 with _ | rfl
        exacts [by omega, absurd h2 ((threeOfAKind_and_not_twoPair_iff_shape hs).mpr hg).2]
      · rcases (twoPair_and_not_threeOfAKind_iff_shapes hs).mp ⟨h2, h3⟩ with h31 | h23
        exacts [by have := hu (g' := 3) h31; omega, by have := hu (g' := 4) h23; omega]
    · by_cases hg1 : g ≤ 1
      · exact containsHand_fourOfAKind_implies_twoPair hs (h4x.mpr hg1)
      · rcases (by omega : g = 2 ∨ g = 3 ∨ g = 4) with rfl | rfl | rfl
        exacts [containsHand_fullHouse_implies_twoPair hs (hfh.mpr (Or.inr rfl)),
          ((twoPair_and_not_threeOfAKind_iff_shapes hs).mpr (Or.inl hg)).1,
          ((twoPair_and_not_threeOfAKind_iff_shapes hs).mpr (Or.inr hg)).1]
  exact ⟨h1p, h2p, h3x, hfh, h4x⟩

private theorem atomHas_eq_keyPred (a : HandAtom) :
    atomHas a .highCard = true ∧ atomHas a .onePair = decide (atomGroup a ≠ 7) ∧
      atomHas a .twoPair = decide (atomGroup a ≤ 4) ∧
      atomHas a .threeOfAKind = decide (atomGroup a ≤ 2 ∨ atomGroup a = 5) ∧
      atomHas a .fullHouse = decide (atomGroup a = 0 ∨ atomGroup a = 2) ∧
      atomHas a .fourOfAKind = decide (atomGroup a ≤ 1) ∧
      atomHas a .straight = decide (4 ≤ atomGroup a ∧
        (atomSFClass a = 0 ∨ atomSFClass a = 1 ∨ atomSFClass a = 3)) ∧
      atomHas a .flush = decide (4 ≤ atomGroup a ∧
        (atomSFClass a = 0 ∨ atomSFClass a = 1 ∨ atomSFClass a = 2)) ∧
      atomHas a .straightFlush = decide (4 ≤ atomGroup a ∧ atomSFClass a = 0) := by
  revert a; decide

private theorem sfClassPred_contains_iff {r : ℕ} {c : Fin 5} {s : Finset (Card r)}
    (hc : sfClassPred r c s) :
    (ContainsHand r .straight s ↔ c = 0 ∨ c = 1 ∨ c = 3) ∧
      (ContainsHand r .flush s ↔ c = 0 ∨ c = 1 ∨ c = 2) ∧
      (ContainsHand r .straightFlush s ↔ c = 0) := by
  have hst := containsHand_straightFlush_implies_straight (r := r) (s := s)
  have hfl := containsHand_straightFlush_implies_flush (r := r) (s := s)
  fin_cases c <;> simp only [sfClassPred] at hc
  exacts [⟨by simp [hst hc], by simp [hfl hc], by simp [hc]⟩,
    ⟨by simp [hc.2.1], by simp [hc.1], by simp [hc.2.2]⟩,
    ⟨by simp [hc.2], by simp [hc.1], ⟨fun h ↦ absurd (hst h) hc.2, fun h ↦ absurd h (by decide)⟩⟩,
    ⟨by simp [hc.1], by simp [hc.2], ⟨fun h ↦ absurd (hfl h) hc.2, fun h ↦ absurd h (by decide)⟩⟩,
    ⟨by simp [hc.2], by simp [hc.1], ⟨fun h ↦ absurd (hfl h) hc.1, fun h ↦ absurd h (by decide)⟩⟩]

/-- On every atom `a`, `ContainsHand r h s` agrees with the Boolean predicate `atomHas a h`. -/
theorem containsHand_iff_atomHas {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7)
    {a : HandAtom} (ha : atomPred r a s) (h : HandType) :
    ContainsHand r h s ↔ atomHas a h = true := by
  obtain ⟨hg, hsf⟩ := (atomPred_iff_group_sf r a s).mp ha
  have hgrp := groupPred_contains_iff hs hg; have hkey := atomHas_eq_keyPred a
  have hsf_wrap : ∀ {P Q : Prop} [Decidable Q], (4 ≤ atomGroup a → (P ↔ Q)) →
      (P → 5 ≤ (s.image Card.rank).card) → (P ↔ decide (4 ≤ atomGroup a ∧ Q) = true) :=
    fun {P Q} _ h4iff h5 ↦ by
      rw [decide_eq_true_iff]; by_cases h4 : 4 ≤ atomGroup a
      · simp [h4, h4iff h4]
      · have hno5 := groupPred_card_rank_le_four hg (by omega)
        exact ⟨fun hP ↦ absurd (h5 hP) (by omega), fun hc ↦ absurd hc.1 h4⟩
  cases h
  exacts [by rw [containsHand_highCard_iff hs, hkey.1]; simp,
    by rw [hgrp.1, hkey.2.1, decide_eq_true_iff],
    by rw [hgrp.2.1, hkey.2.2.1, decide_eq_true_iff],
    by rw [hgrp.2.2.1, hkey.2.2.2.1, decide_eq_true_iff],
    (by rw [hkey.2.2.2.2.2.2.1]; exact hsf_wrap (fun h4 ↦
          (sfClassPred_contains_iff (hsf h4)).1) card_image_rank_ge_five_of_straight),
    (by rw [hkey.2.2.2.2.2.2.2.1]; exact hsf_wrap (fun h4 ↦
          (sfClassPred_contains_iff (hsf h4)).2.1) card_image_rank_ge_five_of_flush),
    by rw [hgrp.2.2.2.1, hkey.2.2.2.2.1, decide_eq_true_iff],
    by rw [hgrp.2.2.2.2, hkey.2.2.2.2.2.1, decide_eq_true_iff],
    (by rw [hkey.2.2.2.2.2.2.2.2]; exact hsf_wrap (fun h4 ↦
          (sfClassPred_contains_iff (hsf h4)).2.2) (fun h' ↦
          card_image_rank_ge_five_of_flush (containsHand_straightFlush_implies_flush h')))]

private theorem card_filter_sum_atoms {r : ℕ} (P : Finset (Card r) → Prop) [DecidablePred P] :
    ((SevenCardHands r).filter P).card =
      ∑ a : HandAtom, ((SevenCardHands r).filter (fun s ↦ P s ∧ atomPred r a s)).card := by
  let S := (SevenCardHands r).filter P
  have hpart : S = Finset.univ.biUnion (fun a : HandAtom ↦ S.filter (atomPred r a)) := by
    ext s; simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨hs, hP⟩ ↦ let ⟨a, ha⟩ := exists_atomPred_of_mem_sevenCardHands hs
      ⟨a, ⟨hs, hP⟩, ha⟩, fun ⟨_, ⟨hs, hP⟩, _⟩ ↦ ⟨hs, hP⟩⟩
  have hdisj : ((Finset.univ : Finset HandAtom) : Set HandAtom).PairwiseDisjoint
      (fun a ↦ S.filter (atomPred r a)) := fun _ _ _ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro s hs₁ hs₂
    exact hne (atomPred_unique (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2)
  change S.card = _; rw [hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl (fun _ _ ↦ by simp only [S, Finset.filter_filter])

/-- Master showdown-frequency decomposition over the 22 Boolean atoms for any strict ranking
`gt`. -/
theorem showdownFreq_eq_sum_atoms (r : ℕ) (h : HandType)
    (gt : HandType → HandType → Prop) [DecidableRel gt] :
    showdownFreq r h gt =
      ∑ a : HandAtom,
        if atomHas a h = true ∧ ∀ h' : HandType, gt h h' → atomHas a h' = false
        then ((SevenCardHands r).filter (atomPred r a)).card
        else 0 := by
  rw [showdownFreq_def, card_filter_sum_atoms]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_); split_ifs with hcond
  · congr 1; ext s; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hs, _, ha⟩ ↦ ⟨hs, ha⟩, fun ⟨hs, ha⟩ ↦ ?_⟩
    have hs7 : s.card = 7 := mem_sevenCardHands.mp hs
    refine ⟨hs, ⟨(containsHand_iff_atomHas hs7 ha h).mpr hcond.1, fun h' hgt hc ↦ ?_⟩, ha⟩
    exact Bool.false_ne_true
      ((hcond.2 h' hgt).symm.trans ((containsHand_iff_atomHas hs7 ha h').mp hc))
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s hs ⟨⟨h1, h2⟩, ha⟩
    have hs7 : s.card = 7 := mem_sevenCardHands.mp hs
    exact hcond ⟨(containsHand_iff_atomHas hs7 ha h).mp h1, fun h' hgt ↦
      Bool.eq_false_iff.mpr fun ht ↦ h2 h' hgt ((containsHand_iff_atomHas hs7 ha h').mpr ht)⟩

/-! ### Auxiliary combinatorial, Boolean-Venn, and flush-pair lemmas -/

private theorem card_filter_or_disjoint {α : Type*} (S : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ x ∈ S, P x → Q x → False) :
    (S.filter (fun x ↦ P x ∨ Q x)).card = (S.filter P).card + (S.filter Q).card := by
  classical
  rw [Finset.filter_or, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun x hxP hxQ ↦
    hdisj x (Finset.mem_filter.mp hxP).1 (Finset.mem_filter.mp hxP).2
      (Finset.mem_filter.mp hxQ).2))]

private theorem hasShape_of_card_rank_ge_five {r : ℕ} {s : Finset (Card r)} (hs : s.card = 7) :
    ((s.image Card.rank).card = 5 → HasShape 0 1 0 4 s ∨ HasShape 0 0 2 3 s) ∧
    ((s.image Card.rank).card = 6 → HasShape 0 0 1 5 s) ∧
    ((s.image Card.rank).card = 7 → HasShape 0 0 0 7 s) := by
  have hsum := sum_shape_of_card_seven hs
  have himg := card_image_rank_of_hasShape (hasShape_iff.mpr (⟨rfl, rfl, rfl, rfl⟩ :
    HasShape (rankSetOfCount s 4).card (rankSetOfCount s 3).card
      (rankSetOfCount s 2).card (rankSetOfCount s 1).card s))
  simp only [hasShape_iff]; refine ⟨fun h5 ↦ ?_, fun h6 ↦ ?_, fun h7 ↦ ?_⟩
  · rcases (by omega : (rankSetOfCount s 3).card = 1 ∨ (rankSetOfCount s 3).card = 0) with
      h3 | h3 <;> [exact Or.inl ⟨by omega, h3, by omega, by omega⟩;
      exact Or.inr ⟨by omega, h3, by omega, by omega⟩]
  exacts [⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩]

private theorem card_fl_st_sf_partition {r : ℕ} (P : Finset (Card r) → Prop) [DecidablePred P]
    (Ntot Nsf Nfl Nst Nflst : ℕ)
    (htot : ((SevenCardHands r).filter P).card = Ntot)
    (hsf : ((SevenCardHands r).filter (fun s ↦ P s ∧ ContainsHand r .straightFlush s)).card = Nsf)
    (hfl : ((SevenCardHands r).filter (fun s ↦ P s ∧ ContainsHand r .flush s)).card = Nfl)
    (hst : ((SevenCardHands r).filter (fun s ↦ P s ∧ ContainsHand r .straight s)).card = Nst)
    (hflst : ((SevenCardHands r).filter
      (fun s ↦ P s ∧ ContainsHand r .flush s ∧ ContainsHand r .straight s)).card = Nflst) :
    ((SevenCardHands r).filter (fun s ↦ P s ∧ ContainsHand r .flush s ∧
      ContainsHand r .straight s ∧ ¬ ContainsHand r .straightFlush s)).card = Nflst - Nsf ∧
    ((SevenCardHands r).filter (fun s ↦
      P s ∧ ContainsHand r .flush s ∧ ¬ ContainsHand r .straight s)).card = Nfl - Nflst ∧
    ((SevenCardHands r).filter (fun s ↦
      P s ∧ ContainsHand r .straight s ∧ ¬ ContainsHand r .flush s)).card = Nst - Nflst ∧
    ((SevenCardHands r).filter (fun s ↦
      P s ∧ ¬ ContainsHand r .flush s ∧ ¬ ContainsHand r .straight s)).card =
      Ntot - Nst - (Nfl - Nflst) := by
  let S := (SevenCardHands r).filter P
  have hc1 := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun s ↦ ContainsHand r .flush s ∧ ContainsHand r .straight s))
    (ContainsHand r .straightFlush)
  have hc2 := Finset.card_filter_add_card_filter_not
    (s := S.filter (ContainsHand r .flush)) (ContainsHand r .straight)
  have hc3 := Finset.card_filter_add_card_filter_not
    (s := S.filter (ContainsHand r .straight)) (ContainsHand r .flush)
  have hc4 := Finset.card_filter_add_card_filter_not (s := S) (ContainsHand r .straight)
  have hc5 := Finset.card_filter_add_card_filter_not
    (s := S.filter (fun s ↦ ¬ ContainsHand r .straight s)) (ContainsHand r .flush)
  simp only [S, Finset.filter_filter, and_assoc] at hc1 hc2 hc3 hc4 hc5
  have e_sf : (SevenCardHands r).filter (fun s ↦ P s ∧ ContainsHand r .flush s ∧
      ContainsHand r .straight s ∧ ContainsHand r .straightFlush s) =
      (SevenCardHands r).filter (fun s ↦ P s ∧ ContainsHand r .straightFlush s) :=
    Finset.filter_congr (fun _ _ ↦ ⟨fun ⟨hp, _, _, h⟩ ↦ ⟨hp, h⟩, fun ⟨hp, h⟩ ↦
      ⟨hp, containsHand_straightFlush_implies_flush h,
        containsHand_straightFlush_implies_straight h, h⟩⟩)
  have hsw : ∀ (A B : Finset (Card r) → Prop) [DecidablePred A] [DecidablePred B],
      (SevenCardHands r).filter (fun s ↦ P s ∧ A s ∧ B s) =
      (SevenCardHands r).filter (fun s ↦ P s ∧ B s ∧ A s) :=
    fun _ _ _ _ ↦ Finset.filter_congr (fun _ _ ↦ by tauto)
  rw [e_sf, hsf, hflst] at hc1; rw [hflst, hfl] at hc2; rw [hst, htot] at hc4
  rw [hsw (ContainsHand r .straight) (ContainsHand r .flush), hflst, hst] at hc3
  rw [hsw (fun s ↦ ¬ ContainsHand r .straight s) (ContainsHand r .flush),
    hsw (fun s ↦ ¬ ContainsHand r .straight s) (fun s ↦ ¬ ContainsHand r .flush s)] at hc5
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem choose_two_three_mul_sub (n : ℕ) :
    (3 * n).choose 2 - 3 * n = 9 * n.choose 2 := by
  have h2 (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  apply Nat.sub_eq_of_eq_add; apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [h2, mul_add, show 2 * (9 * n.choose 2) = 9 * (2 * n.choose 2) by ring, h2]
  cases n with | zero => simp | succ m =>
    rw [show 3 * (m + 1) - 1 = 3 * m + 2 from by omega, show m + 1 - 1 = m from by omega]; ring

private def offSuitIn (r : ℕ) (σ : Suit) (S : Finset (Fin r)) : Finset (Card r) :=
  (offSuit r σ).filter (fun c ↦ c.rank ∈ S)

private theorem card_offSuitIn (r : ℕ) (σ : Suit) (S : Finset (Fin r)) :
    (offSuitIn r σ S).card = 3 * S.card := by
  let P := S ×ˢ ((Finset.univ : Finset Suit).erase σ)
  have hPcard : P.card = 3 * S.card := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ σ),
      Finset.card_univ, card_suit]; ring
  rw [← hPcard]; symm
  refine Finset.card_bij (fun p _ ↦ (⟨p.1, p.2⟩ : Card r)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Card.rank h) (congrArg Card.suit h)) (fun c hc ↦ ?_)
  · simp only [P, Finset.mem_product, Finset.mem_erase] at hp
    exact Finset.mem_filter.mpr ⟨mem_offSuit.mpr hp.2.1, hp.1⟩
  · simp only [offSuitIn, Finset.mem_filter, mem_offSuit] at hc
    exact ⟨(c.rank, c.suit), Finset.mem_product.mpr ⟨hc.2, Finset.mem_erase.mpr
      ⟨hc.1, Finset.mem_univ _⟩⟩, by ext <;> rfl⟩

private theorem card_offSuitIn_pairs_sameRank (r : ℕ) (σ : Suit) (S : Finset (Fin r)) :
    (((offSuitIn r σ S).powersetCard 2).filter (fun B ↦ (B.image Card.rank).card = 1)).card =
      3 * S.card := by
  let Q := S.sigma (fun _ : Fin r ↦ ((Finset.univ : Finset Suit).erase σ).powersetCard 2)
  have hQ : Q.card = 3 * S.card := by
    rw [Finset.card_sigma, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ, card_suit, Nat.nsmul_eq_mul,
      show (4 - 1 : ℕ).choose 2 = 3 by decide]; ring
  rw [← hQ]; symm
  refine Finset.card_bij (fun q _ ↦ q.2.image (fun τ ↦ (⟨q.1, τ⟩ : Card r)))
    (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun B hB ↦ ?_)
  · simp only [Q, Finset.mem_sigma, Finset.mem_powersetCard] at hq
    have hne : q.2.Nonempty := Finset.card_pos.mp (by rw [hq.2.2]; decide)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun c hc ↦ ?_, by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Card.suit h), hq.2.2]⟩,
      by rw [Finset.image_image, Function.comp_def]; dsimp only
         rw [Finset.image_const hne, Finset.card_singleton]⟩
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨mem_offSuit.mpr (Finset.mem_erase.mp (hq.2.1 hτ)).1, hq.1⟩
  · rcases q₁ with ⟨k₁, T₁⟩; rcases q₂ with ⟨k₂, T₂⟩
    simp only [Q, Finset.mem_sigma, Finset.mem_powersetCard] at hq₁ hq₂
    obtain ⟨τ₁, hτ₁⟩ := Finset.card_pos.mp (by rw [hq₁.2.2]; decide)
    obtain ⟨_, _, hτeq⟩ := Finset.mem_image.mp
      (heq ▸ Finset.mem_image_of_mem (fun τ ↦ (⟨k₁, τ⟩ : Card r)) hτ₁)
    have hk : k₁ = k₂ := (congrArg Card.rank hτeq).symm; subst hk
    have hT : T₁ = T₂ := by
      ext τ; simpa only [Finset.mem_image, Card.mk.injEq, true_and, exists_eq_right,
        eq_iff_iff] using congrArg (fun X ↦ (⟨k₁, τ⟩ : Card r) ∈ X) heq
    subst hT; rfl
  · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB
    rcases hB with ⟨⟨hBin, hB2⟩, hB1⟩
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hB1
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by rw [hB2]; decide)
    have hallk : ∀ c ∈ B, c.rank = k := fun c hc ↦
      Finset.mem_singleton.mp (hk ▸ Finset.mem_image_of_mem Card.rank hc)
    refine ⟨⟨k, B.image Card.suit⟩, Finset.mem_sigma.mpr ⟨hallk c₀ hc₀ ▸
      (Finset.mem_filter.mp (hBin hc₀)).2, Finset.mem_powersetCard.mpr ⟨fun τ hτ ↦ by
        obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp hτ
        exact Finset.mem_erase.mpr
          ⟨mem_offSuit.mp (Finset.mem_filter.mp (hBin hcB)).1, Finset.mem_univ _⟩,
        by rw [Finset.card_image_of_injOn (fun c₁ hc₁ c₂ hc₂ h ↦
            Card.ext ((hallk c₁ hc₁).trans (hallk c₂ hc₂).symm) h), hB2]⟩⟩, ?_⟩
    ext c; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨τ, ⟨c', hc'B, rfl⟩, rfl⟩
              exact (Card.ext (hallk c' hc'B).symm rfl : (⟨k, c'.suit⟩ : Card r) = c') ▸ hc'B,
      fun hcB ↦ ⟨c.suit, ⟨c, hcB, rfl⟩, Card.ext (hallk c hcB).symm rfl⟩⟩

private theorem card_offSuitIn_pairs_diffRank (r : ℕ) (σ : Suit) (S : Finset (Fin r)) :
    (((offSuitIn r σ S).powersetCard 2).filter (fun B ↦ (B.image Card.rank).card = 2)).card =
      9 * S.card.choose 2 := by
  let P2 := (offSuitIn r σ S).powersetCard 2
  have hsum := Finset.card_filter_add_card_filter_not (s := P2)
    (fun B ↦ (B.image Card.rank).card = 1)
  have hcongr : P2.filter (fun B ↦ ¬ (B.image Card.rank).card = 1) =
      P2.filter (fun B ↦ (B.image Card.rank).card = 2) := Finset.filter_congr (fun B hB ↦ by
    have hB2 : B.card = 2 := (Finset.mem_powersetCard.mp hB).2
    have hle : (B.image Card.rank).card ≤ 2 := hB2 ▸ Finset.card_image_le
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hB2]; decide)
    have := Finset.card_pos.mpr ⟨c.rank, Finset.mem_image_of_mem Card.rank hc⟩; omega)
  rw [hcongr, card_offSuitIn_pairs_sameRank, Finset.card_powersetCard, card_offSuitIn] at hsum
  rw [show (P2.filter (fun B ↦ (B.image Card.rank).card = 2)).card =
      (3 * S.card).choose 2 - 3 * S.card by omega, choose_two_three_mul_sub]

private theorem card_flush_by_pairs {r : ℕ} (P : Finset (Card r) → Prop) [DecidablePred P]
    (n5 n6 n7 : ℕ)
    (h5 : ∀ σ, ((flushPairs r σ 5).filter (fun p ↦ P (mkFlushHand σ p.1 p.2))).card = n5)
    (h6 : ∀ σ, ((flushPairs r σ 6).filter (fun p ↦ P (mkFlushHand σ p.1 p.2))).card = n6)
    (h7 : ∀ σ, ((flushPairs r σ 7).filter (fun p ↦ P (mkFlushHand σ p.1 p.2))).card = n7) :
    ((SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧ P s)).card =
      4 * (n5 + n6 + n7) := by
  rw [card_filter_flush_decomp P]
  simp only [h5, h6, h7, Finset.sum_const, Finset.card_univ, card_suit, Nat.nsmul_eq_mul]

private theorem card_flushPairs_sigma {r k m : ℕ} (σ : Suit) (Rset : Finset (Finset (Fin r)))
    (hRset : Rset ⊆ (Finset.univ : Finset (Fin r)).powersetCard k)
    (P : Finset (Card r) → Prop) [DecidablePred P]
    (Bfilter : Finset (Fin r) → Finset (Finset (Card r)))
    (hB_sub : ∀ A ∈ Rset, Bfilter A ⊆ (offSuit r σ).powersetCard (7 - k))
    (hB_card : ∀ A ∈ Rset, (Bfilter A).card = m)
    (hiff : ∀ p ∈ flushPairs r σ k, P (mkFlushHand σ p.1 p.2) ↔ p.1 ∈ Rset ∧ p.2 ∈ Bfilter p.1) :
    ((flushPairs r σ k).filter (fun p ↦ P (mkFlushHand σ p.1 p.2))).card = m * Rset.card := by
  have heq : (flushPairs r σ k).filter (fun p ↦ P (mkFlushHand σ p.1 p.2)) =
      Rset.sigma Bfilter := by
    ext ⟨A, B⟩; simp only [Finset.mem_filter, Finset.mem_sigma]
    refine ⟨fun ⟨hp, hP⟩ ↦ (hiff ⟨A, B⟩ hp).mp hP, fun ⟨hA, hB⟩ ↦ ?_⟩
    have hBm := Finset.mem_powersetCard.mp (hB_sub A hA hB)
    have hp : (⟨A, B⟩ : (_ : Finset (Fin r)) × Finset (Card r)) ∈ flushPairs r σ k :=
      mem_flushPairs.mpr ⟨(Finset.mem_powersetCard.mp (hRset hA)).2, hBm.1, hBm.2⟩
    exact ⟨hp, (hiff ⟨A, B⟩ hp).mpr ⟨hA, hB⟩⟩
  rw [heq, Finset.card_sigma, Finset.sum_const_nat hB_card]; ring

private theorem card_flushPairs_zero_of_rank_lt {r k m : ℕ} (σ : Suit) (hkm : m < k)
    (P : Finset (Card r) → Prop) [DecidablePred P]
    (hP : ∀ s, P s → (s.image Card.rank).card = m) :
    ((flushPairs r σ k).filter (fun p ↦ P (mkFlushHand σ p.1 p.2))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro p hp hPp
  have hm := hP _ hPp; rw [mkFlushHand_image_rank] at hm
  have := Finset.card_le_card (Finset.subset_union_left (s₁ := p.1) (s₂ := p.2.image Card.rank))
  rw [(mem_flushPairs.mp hp).1] at this; omega

private theorem flushPairs_sf_iff {r k : ℕ} (hk5 : 5 ≤ k) (hk7 : k ≤ 7) {σ : Suit}
    {p : (_ : Finset (Fin r)) × Finset (Card r)} (hp : p ∈ flushPairs r σ k) :
    ContainsHand r .straightFlush (mkFlushHand σ p.1 p.2) ↔ HasStraightSubset r p.1 := by
  have hp' := mem_flushPairs.mp hp
  have hs7 : (mkFlushHand σ p.1 p.2).card = 7 := by
    rw [mkFlushHand_card hp'.2.1, hp'.1, hp'.2.2]; omega
  have h5 : 5 ≤ suitCount (mkFlushHand σ p.1 p.2) σ := by
    rw [mkFlushHand_suitCount hp'.2.1, hp'.1]; exact hk5
  rw [containsHand_straightFlush_of_flush_iff hs7 h5, mkFlushHand_suit_ranks hp'.2.1]

/-! ### Exact counts for shapes `0104` and `0023` -/

private theorem hasShape_five_mkFlushHand_aux {r : ℕ} {σ : Suit} {A : Finset (Fin r)}
    {B : Finset (Card r)} (hA : A.card = 5) (hBsub : B ⊆ offSuit r σ) (hBcard : B.card = 2) :
    (HasShape 0 1 0 4 (mkFlushHand σ A B) ↔
      B ∈ (offSuitIn r σ A).powersetCard 2 ∧ (B.image Card.rank).card = 1) ∧
    (HasShape 0 0 2 3 (mkFlushHand σ A B) ↔
      B ∈ (offSuitIn r σ A).powersetCard 2 ∧ (B.image Card.rank).card = 2) := by
  let s := mkFlushHand σ A B
  have hs7 : s.card = 7 := by rw [mkFlushHand_card hBsub, hA, hBcard]
  have hSub5 : (s.image Card.rank).card = 5 ↔ B ∈ (offSuitIn r σ A).powersetCard 2 := by
    refine ⟨fun h5 ↦ ?_, fun hBm ↦ by
      rw [mkFlushHand_image_rank, Finset.union_eq_left.mpr (fun _ hx ↦
        let ⟨_, hc, hr⟩ := Finset.mem_image.mp hx
        hr ▸ (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hBm).1 hc)).2), hA]⟩
    rw [mkFlushHand_image_rank] at h5
    have hAB := (Finset.eq_of_subset_of_card_le Finset.subset_union_left (h5 ▸ hA.ge)).symm
    exact Finset.mem_powersetCard.mpr ⟨fun c hc ↦ Finset.mem_filter.mpr
      ⟨hBsub hc, hAB ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem Card.rank hc)⟩, hBcard⟩
  have hdisj := (hasShape_of_card_rank_ge_five hs7).1
  have hB12 : (B.image Card.rank).card = 1 ∨ (B.image Card.rank).card = 2 := by
    have hle : (B.image Card.rank).card ≤ 2 := hBcard ▸ Finset.card_image_le
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hBcard]; decide)
    have := Finset.card_pos.mpr ⟨c.rank, Finset.mem_image_of_mem Card.rank hc⟩; omega
  have h0104_iff : (s.image Card.rank).card = 5 →
      (HasShape 0 1 0 4 s ↔ (B.image Card.rank).card = 1) := fun h5 ↦ by
    refine ⟨fun hsh ↦ ?_, fun hB1 ↦ ?_⟩
    · rw [hasShape_iff] at hsh
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hsh.2.1]; decide)
      have hrc_eq := mkFlushHand_rankCount (A := A) hBsub x₀
      have hrc3 : rankCount (mkFlushHand σ A B) x₀ = 3 := mem_rankSetOfCount.mp hx₀
      have hleB : rankCount B x₀ ≤ B.card := by
        rw [rankCount_def]; exact Finset.card_filter_le _ _
      have hrcB : rankCount B x₀ = 2 := by split_ifs at hrc_eq with _ <;> omega
      have hf : B.filter (fun c ↦ c.rank = x₀) = B := Finset.eq_of_subset_of_card_le
        (Finset.filter_subset _ _) (by rw [← rankCount_def, hrcB, hBcard])
      have hsub : B.image Card.rank ⊆ {x₀} := Finset.image_subset_iff.mpr (fun c hc ↦ by
        rw [← hf, Finset.mem_filter] at hc; exact Finset.mem_singleton.mpr hc.2)
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x₀); omega
    · obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hB1
      obtain ⟨c₀, hc₀B, hc₀r⟩ := Finset.mem_image.mp (hx₀.symm ▸ Finset.mem_singleton_self x₀)
      have hx₀A : x₀ ∈ A :=
        hc₀r ▸ (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hSub5.mp h5)).1 hc₀B)).2
      have hrcB : rankCount B x₀ = 2 := by
        rw [rankCount_def, Finset.filter_true_of_mem (fun c hc ↦
          Finset.mem_singleton.mp (hx₀ ▸ Finset.mem_image_of_mem Card.rank hc)), hBcard]
      have hrc3 : rankCount s x₀ = 3 := by
        rw [mkFlushHand_rankCount hBsub x₀, hrcB, ite_eq_left_iff.mpr (fun h ↦ absurd hx₀A h)]
      exact (hdisj h5).elim id (fun h23 ↦ by
        have := Finset.card_pos.mpr ⟨x₀, mem_rankSetOfCount.mpr hrc3⟩
        rw [hasShape_iff] at h23; omega)
  have h5_of : ∀ {c₃ c₂ c₁}, c₃ + c₂ + c₁ = 5 → HasShape 0 c₃ c₂ c₁ s →
      (s.image Card.rank).card = 5 := fun h5 hsh ↦ by
    simpa [h5] using card_image_rank_of_hasShape hsh
  refine ⟨⟨fun hsh ↦ let h5 := h5_of rfl hsh; ⟨hSub5.mp h5, (h0104_iff h5).mp hsh⟩,
      fun ⟨hm, h1⟩ ↦ (h0104_iff (hSub5.mpr hm)).mpr h1⟩,
    ⟨fun hsh ↦ let h5 := h5_of rfl hsh; ⟨hSub5.mp h5, by
      have : (B.image Card.rank).card ≠ 1 := fun h1 ↦
        absurd (hasShape_unique hsh ((h0104_iff h5).mpr h1)) (by decide)
      omega⟩,
      fun ⟨hm, h2⟩ ↦ (hdisj (hSub5.mpr hm)).elim
        (fun h0104 ↦ absurd ((h0104_iff (hSub5.mpr hm)).mp h0104) (by omega)) id⟩⟩

private theorem card_0104_0023_flush_sf {r : ℕ} :
    ((SevenCardHands r).filter (fun s ↦ HasShape 0 1 0 4 s ∧ ContainsHand r .flush s)).card =
      60 * r.choose 5 ∧
    ((SevenCardHands r).filter
      (fun s ↦ HasShape 0 1 0 4 s ∧ ContainsHand r .straightFlush s)).card =
      60 * (straightRankSubsets r 5).card ∧
    ((SevenCardHands r).filter (fun s ↦ HasShape 0 0 2 3 s ∧ ContainsHand r .flush s)).card =
      360 * r.choose 5 ∧
    ((SevenCardHands r).filter
      (fun s ↦ HasShape 0 0 2 3 s ∧ ContainsHand r .straightFlush s)).card =
      360 * (straightRankSubsets r 5).card := by
  let U5 := (Finset.univ : Finset (Fin r)).powersetCard 5
  have hU5 : U5.card = r.choose 5 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let Bfive : ℕ → Suit → Finset (Fin r) → Finset (Finset (Card r)) := fun k σ A ↦
    ((offSuitIn r σ A).powersetCard 2).filter (fun B ↦ (B.image Card.rank).card = k)
  have hboth : ∀ c₃ c₂ c₁ k m : ℕ, c₃ + c₂ + c₁ = 5 →
      (∀ σ A, A.card = 5 → (Bfive k σ A).card = m) →
      (∀ σ p, p ∈ flushPairs r σ 5 →
        (HasShape 0 c₃ c₂ c₁ (mkFlushHand σ p.1 p.2) ↔ p.2 ∈ Bfive k σ p.1)) →
      ((SevenCardHands r).filter
        (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ ContainsHand r .flush s)).card = 4 * m * r.choose 5 ∧
      ((SevenCardHands r).filter
        (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ ContainsHand r .straightFlush s)).card =
        4 * m * (straightRankSubsets r 5).card := fun c₃ c₂ c₁ k m h5 hm hSh ↦ by
    have hrun : ∀ (Rset : Finset (Finset (Fin r))), Rset ⊆ U5 →
        ∀ (Q : Finset (Card r) → Prop) [DecidablePred Q],
        (∀ σ p, p ∈ flushPairs r σ 5 → (Q (mkFlushHand σ p.1 p.2) ↔ p.1 ∈ Rset)) →
        (∀ σ A, A ∈ Rset → (Bfive k σ A).card = m) →
        ((SevenCardHands r).filter
          (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ ContainsHand r .flush s ∧ Q s)).card =
          4 * m * Rset.card := fun Rset hRset Q _ hQ hmR ↦ by
      have heq : (SevenCardHands r).filter
          (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ ContainsHand r .flush s ∧ Q s) =
          (SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧
            (HasShape 0 c₃ c₂ c₁ s ∧ Q s)) := Finset.filter_congr (fun _ _ ↦ by tauto)
      have hz : ∀ {j}, 5 < j → ∀ σ, ((flushPairs r σ j).filter (fun p ↦
          HasShape 0 c₃ c₂ c₁ (mkFlushHand σ p.1 p.2) ∧ Q (mkFlushHand σ p.1 p.2))).card = 0 :=
        fun h5j σ ↦ card_flushPairs_zero_of_rank_lt (m := 5) σ h5j
          (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ Q s)
          (fun _ h ↦ by simpa [h5] using card_image_rank_of_hasShape h.1)
      rw [heq, card_flush_by_pairs (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ Q s) (m * Rset.card) 0 0
        (fun σ ↦ card_flushPairs_sigma σ Rset hRset _ (Bfive k σ) (fun _ _ _ hB ↦
          Finset.powersetCard_mono (Finset.filter_subset _ _) (Finset.mem_filter.mp hB).1)
          (hmR σ) (fun p hp ↦ by rw [hSh σ p hp, hQ σ p hp]; tauto))
        (hz (by decide)) (hz (by decide))]; ring
    have hsf_fl : (SevenCardHands r).filter
        (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ ContainsHand r .straightFlush s) =
        (SevenCardHands r).filter (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ ContainsHand r .flush s ∧
          ContainsHand r .straightFlush s) := Finset.filter_congr (fun _ _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, containsHand_straightFlush_implies_flush h2, h2⟩,
        fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩)
    refine ⟨(by
        simpa [hU5] using hrun U5 Finset.Subset.rfl (fun _ ↦ True)
          (fun _ _ hp ↦ by simp [U5, Finset.mem_powersetCard, (mem_flushPairs.mp hp).1])
          (fun σ A hA ↦ hm σ A (Finset.mem_powersetCard.mp hA).2)),
      (by
        rw [hsf_fl]; exact hrun (straightRankSubsets r 5) (Finset.filter_subset _ _)
          (ContainsHand r .straightFlush) (fun σ p hp ↦ by
            rw [flushPairs_sf_iff (by omega) (by omega) hp, mem_straightRankSubsets]
            exact ⟨fun h ↦ ⟨(mem_flushPairs.mp hp).1, h⟩, fun h ↦ h.2⟩)
          (fun σ A hA ↦ hm σ A (mem_straightRankSubsets.mp hA).1))⟩
  have h01 := hboth 1 0 4 1 15 rfl
    (fun σ A hA ↦ by simp only [Bfive]; rw [card_offSuitIn_pairs_sameRank, hA])
    (fun σ p hp ↦ let h := mem_flushPairs.mp hp
      by rw [(hasShape_five_mkFlushHand_aux h.1 h.2.1 h.2.2).1, Finset.mem_filter])
  have h02 := hboth 0 2 3 2 90 rfl
    (fun σ A hA ↦ by simp only [Bfive]; rw [card_offSuitIn_pairs_diffRank, hA]; decide)
    (fun σ p hp ↦ let h := mem_flushPairs.mp hp
      by rw [(hasShape_five_mkFlushHand_aux h.1 h.2.1 h.2.2).2, Finset.mem_filter])
  exact ⟨by simpa using h01.1, by simpa using h01.2, by simpa using h02.1, by simpa using h02.2⟩

/-! ### Exact counts for shape `0015` -/

private def newRankExtSet (r : ℕ) (σ : Suit) (A P : Finset (Fin r)) :
    Finset (Finset (Card r)) :=
  ((offSuitIn r σ (A ∪ P)).powersetCard 2) \ ((offSuitIn r σ A).powersetCard 2)

private theorem card_newRankExtSet {r : ℕ} (σ : Suit) {A P : Finset (Fin r)}
    (hA : A.card = 5) (hPsub : P ⊆ Finset.univ \ A) (hPcard : P.card = 1) :
    (newRankExtSet r σ A P).card = 48 := by
  have hsub : (offSuitIn r σ A).powersetCard 2 ⊆ (offSuitIn r σ (A ∪ P)).powersetCard 2 :=
    Finset.powersetCard_mono (fun c hc ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hc).1, Finset.mem_union_left P (Finset.mem_filter.mp hc).2⟩)
  have hcard6 : (A ∪ P).card = 6 := by
    rw [Finset.card_union_of_disjoint (Finset.subset_sdiff.mp hPsub).2.symm, hA, hPcard]
  rw [newRankExtSet, Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard,
    Finset.card_powersetCard, card_offSuitIn, card_offSuitIn, hcard6, hA]; decide

private theorem mem_newRankExtSet_iff {r : ℕ} {σ : Suit} {A P : Finset (Fin r)}
    {B : Finset (Card r)} (hA : A.card = 5) (hPsub : P ⊆ Finset.univ \ A) (hPcard : P.card = 1) :
    B ∈ newRankExtSet r σ A P ↔ B ⊆ offSuit r σ ∧ B.card = 2 ∧
      (mkFlushHand σ A B).image Card.rank = A ∪ P ∧ HasShape 0 0 1 5 (mkFlushHand σ A B) := by
  have hdisj : Disjoint A P := (Finset.subset_sdiff.mp hPsub).2.symm
  rw [newRankExtSet, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_powersetCard]
  refine ⟨fun ⟨⟨hBin, hBcard⟩, hnotA⟩ ↦ ?_, fun ⟨hBoff, hBcard, himg, _⟩ ↦ ?_⟩
  · have hBoff : B ⊆ offSuit r σ := hBin.trans (Finset.filter_subset _ _)
    obtain ⟨y, hyP⟩ := Finset.card_eq_one.mp hPcard
    have hsubAP : B.image Card.rank ⊆ A ∪ P :=
      Finset.image_subset_iff.mpr (fun c hc ↦ (Finset.mem_filter.mp (hBin hc)).2)
    have hyB : y ∈ B.image Card.rank := by
      by_contra hy; refine hnotA ⟨fun c hc ↦ Finset.mem_filter.mpr ⟨hBoff hc, ?_⟩, hBcard⟩
      exact (Finset.mem_union.mp (hsubAP (Finset.mem_image_of_mem _ hc))).resolve_right
        (fun hP ↦ hy ((Finset.mem_singleton.mp (hyP ▸ hP)) ▸ Finset.mem_image_of_mem _ hc))
    have himg : (mkFlushHand σ A B).image Card.rank = A ∪ P := by
      rw [mkFlushHand_image_rank]
      exact Finset.Subset.antisymm (Finset.union_subset Finset.subset_union_left hsubAP)
        (Finset.union_subset Finset.subset_union_left (fun _ hx ↦
          Finset.mem_union_right _ ((Finset.mem_singleton.mp (hyP ▸ hx)).symm ▸ hyB)))
    exact ⟨hBoff, hBcard, himg, (hasShape_of_card_rank_ge_five
      (by rw [mkFlushHand_card hBoff, hA, hBcard])).2.1
      (by rw [himg, Finset.card_union_of_disjoint hdisj, hA, hPcard])⟩
  · refine ⟨⟨fun c hc ↦ Finset.mem_filter.mpr ⟨hBoff hc, ?_⟩, hBcard⟩, fun ⟨hsub, _⟩ ↦ ?_⟩
    · rw [← himg, mkFlushHand_image_rank]
      exact Finset.mem_union_right A (Finset.mem_image_of_mem Card.rank hc)
    · have hAeq : (mkFlushHand σ A B).image Card.rank = A := by
        rw [mkFlushHand_image_rank, Finset.union_eq_left]
        exact fun _ hx ↦ let ⟨_, hc, hr⟩ := Finset.mem_image.mp hx
          hr ▸ (Finset.mem_filter.mp (hsub hc)).2
      have hcard := congrArg Finset.card (himg.symm.trans hAeq)
      rw [Finset.card_union_of_disjoint hdisj, hA, hPcard] at hcard; omega

private theorem card_0015_flush_of_pred {r : ℕ} (Q : Finset (Card r) → Prop) [DecidablePred Q]
    (R6 : Finset (Finset (Fin r))) (hR6 : R6 ⊆ (Finset.univ : Finset (Fin r)).powersetCard 6)
    (R5 : Finset ((_A : Finset (Fin r)) × Finset (Fin r)))
    (hR5 : R5 ⊆ ((Finset.univ : Finset (Fin r)).powersetCard 5).sigma
      (fun A ↦ (Finset.univ \ A).powersetCard 1))
    (hQ6 : ∀ σ p, p ∈ flushPairs r σ 6 → HasShape 0 0 1 5 (mkFlushHand σ p.1 p.2) →
      (Q (mkFlushHand σ p.1 p.2) ↔ p.1 ∈ R6))
    (hQ5 : ∀ σ p, p ∈ flushPairs r σ 5 → HasShape 0 0 1 5 (mkFlushHand σ p.1 p.2) →
      (Q (mkFlushHand σ p.1 p.2) ↔
        ⟨p.1, (mkFlushHand σ p.1 p.2).image Card.rank \ p.1⟩ ∈ R5)) :
    ((SevenCardHands r).filter
      (fun s ↦ HasShape 0 0 1 5 s ∧ ContainsHand r .flush s ∧ Q s)).card =
      4 * (18 * R6.card + 48 * R5.card) := by
  have heq : (SevenCardHands r).filter
      (fun s ↦ HasShape 0 0 1 5 s ∧ ContainsHand r .flush s ∧ Q s) =
      (SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧
        (HasShape 0 0 1 5 s ∧ Q s)) := Finset.filter_congr (fun _ _ ↦ by tauto)
  have hk7 : ∀ σ, ((flushPairs r σ 7).filter (fun p ↦
      HasShape 0 0 1 5 (mkFlushHand σ p.1 p.2) ∧ Q (mkFlushHand σ p.1 p.2))).card = 0 :=
    fun σ ↦ card_flushPairs_zero_of_rank_lt (m := 6) σ (by decide)
      (fun s ↦ HasShape 0 0 1 5 s ∧ Q s) (fun _ h ↦ by simpa using card_image_rank_of_hasShape h.1)
  have hk6 : ∀ σ, ((flushPairs r σ 6).filter (fun p ↦
      HasShape 0 0 1 5 (mkFlushHand σ p.1 p.2) ∧
        Q (mkFlushHand σ p.1 p.2))).card = 18 * R6.card := fun σ ↦
    card_flushPairs_sigma σ R6 hR6 (fun s ↦ HasShape 0 0 1 5 s ∧ Q s)
      (fun A ↦ (offSuitIn r σ A).powersetCard 1)
      (fun _ _ _ hB ↦ Finset.powersetCard_mono (Finset.filter_subset _ _) hB)
      (fun A hA ↦ by
        rw [Finset.card_powersetCard, card_offSuitIn, (Finset.mem_powersetCard.mp (hR6 hA)).2]
        decide)
      (by rintro ⟨A, B⟩ hp
          have hp' := mem_flushPairs.mp hp; obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hp'.2.2
          have hs7 : (mkFlushHand σ A {c}).card = 7 := by
            rw [mkFlushHand_card hp'.2.1, hp'.1, Finset.card_singleton]
          have h6_iff : HasShape 0 0 1 5 (mkFlushHand σ A {c}) ↔
              ({c} : Finset (Card r)) ∈ (offSuitIn r σ A).powersetCard 1 := by
            simp only [Finset.mem_powersetCard, Finset.singleton_subset_iff,
              Finset.card_singleton, and_true, offSuitIn, Finset.mem_filter,
              hp'.2.1 (Finset.mem_singleton_self c), true_and]
            refine ⟨fun hsh ↦ ?_, fun hcA ↦ (hasShape_of_card_rank_ge_five hs7).2.1 ?_⟩
            · have h6 : (insert c.rank A).card = 6 := by
                simpa [mkFlushHand_image_rank, Finset.union_comm] using
                  card_image_rank_of_hasShape hsh
              by_contra hnc; rw [Finset.card_insert_of_notMem hnc, hp'.1] at h6; omega
            · rw [mkFlushHand_image_rank, Finset.image_singleton, Finset.union_singleton,
                Finset.insert_eq_of_mem hcA, hp'.1]
          exact ⟨fun ⟨hsh, hQ⟩ ↦ ⟨(hQ6 σ ⟨A, {c}⟩ hp hsh).mp hQ, h6_iff.mp hsh⟩,
            fun ⟨hR, hBin⟩ ↦ ⟨h6_iff.mpr hBin, (hQ6 σ ⟨A, {c}⟩ hp (h6_iff.mpr hBin)).mpr hR⟩⟩)
  have hk5 : ∀ σ, ((flushPairs r σ 5).filter (fun p ↦
      HasShape 0 0 1 5 (mkFlushHand σ p.1 p.2) ∧
        Q (mkFlushHand σ p.1 p.2))).card = 48 * R5.card := fun σ ↦ by
    let S5 := R5.sigma (fun q ↦ newRankExtSet r σ q.1 q.2)
    have hR5m : ∀ q ∈ R5, q.1.card = 5 ∧ q.2 ⊆ Finset.univ \ q.1 ∧ q.2.card = 1 := fun q hq ↦ by
      simpa [Finset.mem_sigma, Finset.mem_powersetCard] using hR5 hq
    have hdiff : ∀ q ∈ R5, ∀ B ∈ newRankExtSet r σ q.1 q.2,
        (mkFlushHand σ q.1 B).image Card.rank \ q.1 = q.2 := fun q hq B hB ↦ by
      obtain ⟨h1, h2, h3⟩ := hR5m q hq
      rw [(mem_newRankExtSet_iff h1 h2 h3).mp hB |>.2.2.1,
        Finset.union_sdiff_cancel_left (Finset.subset_sdiff.mp h2).2.symm]
    have hS5 : S5.card = 48 * R5.card := by
      rw [Finset.card_sigma, Finset.sum_const_nat (fun q hq ↦
        let ⟨h1, h2, h3⟩ := hR5m q hq; card_newRankExtSet σ h1 h2 h3)]; ring
    rw [← hS5]; symm
    refine Finset.card_bij (fun t _ ↦ (⟨t.1.1, t.2⟩ : (_ : Finset (Fin r)) × Finset (Card r)))
      (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [S5, Finset.mem_sigma] at ht; obtain ⟨h1, h2, h3⟩ := hR5m t.1 ht.1
      obtain ⟨hBoff, hBcard, _, hsh⟩ := (mem_newRankExtSet_iff h1 h2 h3).mp ht.2
      have hp' : (⟨t.1.1, t.2⟩ : (_ : Finset (Fin r)) × Finset (Card r)) ∈ flushPairs r σ 5 :=
        mem_flushPairs.mpr ⟨h1, hBoff, hBcard⟩
      exact Finset.mem_filter.mpr ⟨hp', hsh,
        (hQ5 σ ⟨t.1.1, t.2⟩ hp' hsh).mpr ((hdiff t.1 ht.1 t.2 ht.2) ▸ ht.1)⟩
    · simp only [S5, Finset.mem_sigma] at ht₁ ht₂
      rcases t₁ with ⟨⟨A₁, P₁⟩, B₁⟩; rcases t₂ with ⟨⟨A₂, P₂⟩, B₂⟩
      have hAeq : A₁ = A₂ := congrArg Sigma.fst heq; subst hAeq
      simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq] at heq; subst heq
      have hPeq := (hdiff ⟨A₁, P₁⟩ ht₁.1 B₁ ht₁.2).symm.trans (hdiff ⟨A₁, P₂⟩ ht₂.1 B₁ ht₂.2)
      subst hPeq; rfl
    · simp only [Finset.mem_filter] at hp; rcases hp with ⟨hp', hsh, hQ⟩
      have hp'' := mem_flushPairs.mp hp'
      have himg6 : ((mkFlushHand σ p.1 p.2).image Card.rank).card = 6 := by
        simpa using card_image_rank_of_hasShape hsh
      have hsubA : p.1 ⊆ (mkFlushHand σ p.1 p.2).image Card.rank := by
        rw [mkFlushHand_image_rank]; exact Finset.subset_union_left
      let P := (mkFlushHand σ p.1 p.2).image Card.rank \ p.1
      have hPsub : P ⊆ Finset.univ \ p.1 :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
      have hPcard : P.card = 1 := by rw [Finset.card_sdiff_of_subset hsubA, himg6, hp''.1]
      have hAP : (mkFlushHand σ p.1 p.2).image Card.rank = p.1 ∪ P := by
        rw [Finset.union_sdiff_self_eq_union]; exact (Finset.union_eq_right.mpr hsubA).symm
      exact ⟨⟨⟨p.1, P⟩, p.2⟩, Finset.mem_sigma.mpr ⟨(hQ5 σ p hp' hsh).mp hQ,
        (mem_newRankExtSet_iff hp''.1 hPsub hPcard).mpr ⟨hp''.2.1, hp''.2.2, hAP, hsh⟩⟩,
        by rcases p with ⟨A, B⟩; rfl⟩
  rw [heq, card_flush_by_pairs (fun s ↦ HasShape 0 0 1 5 s ∧ Q s)
    (48 * R5.card) (18 * R6.card) 0 hk5 hk6 hk7]; ring

private theorem card_0015_flush_atoms {r : ℕ} :
    ((SevenCardHands r).filter (fun s ↦ HasShape 0 0 1 5 s ∧ ContainsHand r .flush s)).card =
      4 * (18 * r.choose 6 + 48 * (r - 5) * r.choose 5) ∧
    ((SevenCardHands r).filter
      (fun s ↦ HasShape 0 0 1 5 s ∧ ContainsHand r .straightFlush s)).card =
      4 * (18 * (straightRankSubsets r 6).card + 48 * (r - 5) * (straightRankSubsets r 5).card) ∧
    ((SevenCardHands r).filter (fun s ↦ HasShape 0 0 1 5 s ∧ ContainsHand r .flush s ∧
      ContainsHand r .straight s ∧ ¬ ContainsHand r .straightFlush s)).card =
      192 * (6 * (straightRankSubsets r 6).card - (straightRankSubsets r 5).card * (r - 5)) := by
  let R6All := (Finset.univ : Finset (Fin r)).powersetCard 6
  let R5All := ((Finset.univ : Finset (Fin r)).powersetCard 5).sigma
    (fun A ↦ (Finset.univ \ A).powersetCard 1)
  let R5SF := R5All.filter (fun p ↦ HasStraightSubset r p.1)
  let R5New := R5All.filter (fun p ↦ ¬ HasStraightSubset r p.1 ∧ HasStraightSubset r (p.1 ∪ p.2))
  have hR6All : R6All.card = r.choose 6 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hR5All : R5All.card = (r - 5) * r.choose 5 := by
    rw [Finset.card_sigma, Finset.sum_const_nat (fun A hA ↦ by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hA).2,
        Nat.choose_one_right]), Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      mul_comm]
  have hR5SF : R5SF.card = (straightRankSubsets r 5).card * (r - 5) := by
    simpa [R5SF, R5All, Nat.choose_one_right] using card_rankExt_alreadyStraight r 5 1
  have hR5New : R5New.card =
      6 * (straightRankSubsets r 6).card - (straightRankSubsets r 5).card * (r - 5) := by
    simpa [R5New, R5All, show (5 + 1 : ℕ).choose 5 = 6 from rfl, Nat.choose_one_right] using
      card_rankExt_newStraight r 5 1
  have hsf_eq : (SevenCardHands r).filter
      (fun s ↦ HasShape 0 0 1 5 s ∧ ContainsHand r .straightFlush s) =
      (SevenCardHands r).filter (fun s ↦ HasShape 0 0 1 5 s ∧
        ContainsHand r .flush s ∧ ContainsHand r .straightFlush s) := Finset.filter_congr
    (fun _ _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, containsHand_straightFlush_implies_flush h2, h2⟩,
      fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩)
  have hinfo6 : ∀ σ p, p ∈ flushPairs r σ 6 → HasShape 0 0 1 5 (mkFlushHand σ p.1 p.2) →
      (mkFlushHand σ p.1 p.2).image Card.rank = p.1 := fun σ p hp hsh ↦ by
    have h6 : (p.1 ∪ p.2.image Card.rank).card = 6 := by
      simpa [mkFlushHand_image_rank] using card_image_rank_of_hasShape hsh
    rw [mkFlushHand_image_rank]
    exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (h6 ▸ (mem_flushPairs.mp hp).1.ge)).symm
  have hinfo5 : ∀ σ p, p ∈ flushPairs r σ 5 → HasShape 0 0 1 5 (mkFlushHand σ p.1 p.2) →
      ⟨p.1, (mkFlushHand σ p.1 p.2).image Card.rank \ p.1⟩ ∈ R5All ∧
        p.1 ∪ ((mkFlushHand σ p.1 p.2).image Card.rank \ p.1) =
          (mkFlushHand σ p.1 p.2).image Card.rank := fun σ p hp hsh ↦ by
    have h6 : ((mkFlushHand σ p.1 p.2).image Card.rank).card = 6 := by
      simpa using card_image_rank_of_hasShape hsh
    have hsubA : p.1 ⊆ (mkFlushHand σ p.1 p.2).image Card.rank := by
      rw [mkFlushHand_image_rank]; exact Finset.subset_union_left
    exact ⟨by simp [R5All, Finset.mem_sigma, Finset.mem_powersetCard, (mem_flushPairs.mp hp).1,
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl,
        Finset.card_sdiff_of_subset hsubA, h6],
      by rw [Finset.union_sdiff_self_eq_union, Finset.union_eq_right]; exact hsubA⟩
  have h_all := card_0015_flush_of_pred (fun _ ↦ True) R6All Finset.Subset.rfl R5All
    Finset.Subset.rfl
    (fun σ p hp _ ↦ by simp [R6All, Finset.mem_powersetCard, (mem_flushPairs.mp hp).1])
    (fun σ p hp hsh ↦ by simp [(hinfo5 σ p hp hsh).1])
  have h_sf := card_0015_flush_of_pred (ContainsHand r .straightFlush) (straightRankSubsets r 6)
    (Finset.filter_subset _ _) R5SF (Finset.filter_subset _ _)
    (fun σ p hp _ ↦ by
      rw [flushPairs_sf_iff (by omega) (by omega) hp, mem_straightRankSubsets]
      exact ⟨fun h ↦ ⟨(mem_flushPairs.mp hp).1, h⟩, fun h ↦ h.2⟩)
    (fun σ p hp hsh ↦ by
      rw [flushPairs_sf_iff (by omega) (by omega) hp]; simp [R5SF, (hinfo5 σ p hp hsh).1])
  have h_flst := card_0015_flush_of_pred
    (fun s ↦ ContainsHand r .straight s ∧ ¬ ContainsHand r .straightFlush s) ∅
    (Finset.empty_subset _) R5New (Finset.filter_subset _ _)
    (fun σ p hp hsh ↦ by
      simp only [Finset.notMem_empty, iff_false, not_and, not_not]; intro hst
      rw [flushPairs_sf_iff (by omega) (by omega) hp, ← hinfo6 σ p hp hsh]
      exact containsHand_straight_iff_hasStraightSubset.mp hst)
    (fun σ p hp hsh ↦ by
      have hi := hinfo5 σ p hp hsh
      rw [containsHand_straight_iff_hasStraightSubset, flushPairs_sf_iff (by omega) (by omega) hp]
      simp [R5New, hi.1, hi.2]; tauto)
  simp only [and_true] at h_all
  refine ⟨by rw [h_all, hR6All, hR5All]; ring, by rw [hsf_eq, h_sf, hR5SF]; ring,
    by rw [h_flst, hR5New, Finset.card_empty]; ring⟩

/-! ### Exact counts for shape `0007` -/

private theorem hasShape_0007_mkFlushHand_iff {r k : ℕ} (hk : k ≤ 7) {σ : Suit}
    {A : Finset (Fin r)} {B : Finset (Card r)} (hA : A.card = k) (hBoff : B ⊆ offSuit r σ)
    (hBcard : B.card = 7 - k) :
    HasShape 0 0 0 7 (mkFlushHand σ A B) ↔
      B ⊆ offSuitIn r σ (Finset.univ \ A) ∧ (B.image Card.rank).card = 7 - k := by
  have hs7 : (mkFlushHand σ A B).card = 7 := by rw [mkFlushHand_card hBoff, hA, hBcard]; omega
  refine ⟨fun hsh ↦ ?_, fun ⟨hBin, hBimg⟩ ↦ ?_⟩
  · have h7 : (A ∪ B.image Card.rank).card = 7 := by
      simpa [mkFlushHand_image_rank] using card_image_rank_of_hasShape hsh
    have hle : (B.image Card.rank).card ≤ 7 - k := hBcard ▸ Finset.card_image_le
    have hci := Finset.card_union_add_card_inter A (B.image Card.rank)
    have hdisj : Disjoint A (B.image Card.rank) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    exact ⟨fun c hc ↦ Finset.mem_filter.mpr ⟨hBoff hc, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj (Finset.mem_image_of_mem _ hc)⟩⟩,
      by omega⟩
  · have hdisj : Disjoint A (B.image Card.rank) := by
      rw [Finset.disjoint_right]; intro x hx; obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBin hcB)).2).2
    exact (hasShape_of_card_rank_ge_five hs7).2.2
      (by rw [mkFlushHand_image_rank, Finset.card_union_of_disjoint hdisj, hA, hBimg]; omega)

private theorem card_0007_sf {r : ℕ} :
    ((SevenCardHands r).filter
      (fun s ↦ HasShape 0 0 0 7 s ∧ ContainsHand r .straightFlush s)).card =
      4 * ((straightRankSubsets r 7).card + 3 * (r - 6) * (straightRankSubsets r 6).card +
        9 * (r - 5).choose 2 * (straightRankSubsets r 5).card) := by
  let P : Finset (Card r) → Prop :=
    fun s ↦ HasShape 0 0 0 7 s ∧ ContainsHand r .straightFlush s
  have heq : (SevenCardHands r).filter P =
      (SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧ P s) := Finset.filter_congr
    (fun _ _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨containsHand_straightFlush_implies_flush h2, h1, h2⟩,
      fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩)
  have hsf_mem : ∀ {k}, 5 ≤ k → k ≤ 7 → ∀ {σ p}, p ∈ flushPairs r σ k →
      (ContainsHand r .straightFlush (mkFlushHand σ p.1 p.2) ↔
        p.1 ∈ straightRankSubsets r k) := fun hk5 hk7 σ p hp ↦ by
    rw [flushPairs_sf_iff hk5 hk7 hp, mem_straightRankSubsets]
    exact ⟨fun h ↦ ⟨(mem_flushPairs.mp hp).1, h⟩, fun h ↦ h.2⟩
  rw [heq, card_flush_by_pairs P (9 * (r - 5).choose 2 * (straightRankSubsets r 5).card)
    (3 * (r - 6) * (straightRankSubsets r 6).card) (straightRankSubsets r 7).card]
  · ring
  · exact fun σ ↦ card_flushPairs_sigma σ (straightRankSubsets r 5) (Finset.filter_subset _ _) P
      (fun A ↦ ((offSuitIn r σ (Finset.univ \ A)).powersetCard 2).filter
        (fun B ↦ (B.image Card.rank).card = 2))
      (fun _ _ _ hB ↦
        Finset.powersetCard_mono (Finset.filter_subset _ _) (Finset.mem_filter.mp hB).1)
      (fun A hA ↦ by
        rw [card_offSuitIn_pairs_diffRank, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, (mem_straightRankSubsets.mp hA).1])
      (fun p hp ↦ by
        have hp' := mem_flushPairs.mp hp
        simp only [P, hasShape_0007_mkFlushHand_iff (by omega) hp'.1 hp'.2.1 hp'.2.2,
          hsf_mem (by omega) (by omega) hp, Finset.mem_filter, Finset.mem_powersetCard]; tauto)
  · exact fun σ ↦ card_flushPairs_sigma σ (straightRankSubsets r 6) (Finset.filter_subset _ _) P
      (fun A ↦ (offSuitIn r σ (Finset.univ \ A)).powersetCard 1)
      (fun _ _ _ hB ↦ Finset.powersetCard_mono (Finset.filter_subset _ _) hB)
      (fun A hA ↦ by
        rw [Finset.card_powersetCard, card_offSuitIn,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          (mem_straightRankSubsets.mp hA).1, Nat.choose_one_right])
      (fun p hp ↦ by
        have hp' := mem_flushPairs.mp hp
        simp only [P, hasShape_0007_mkFlushHand_iff (by omega) hp'.1 hp'.2.1 hp'.2.2,
          hsf_mem (by omega) (by omega) hp, Finset.mem_powersetCard]
        refine ⟨fun ⟨⟨hBin, _⟩, hA⟩ ↦ ⟨hA, hBin, hp'.2.2⟩, fun ⟨hA, hBin, _⟩ ↦ ?_⟩
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hp'.2.2
        exact ⟨⟨hBin, by rw [hb, Finset.image_singleton, Finset.card_singleton]⟩, hA⟩)
  · exact fun σ ↦ by
      simpa using card_flushPairs_sigma σ (straightRankSubsets r 7) (Finset.filter_subset _ _) P
        (fun _ ↦ {∅}) (fun _ _ _ hB ↦ by simp [Finset.mem_singleton.mp hB])
        (fun _ _ ↦ Finset.card_singleton _) (fun p hp ↦ by
          have hp' := mem_flushPairs.mp hp
          simp only [P, hasShape_0007_mkFlushHand_iff (by omega) hp'.1 hp'.2.1 hp'.2.2,
            hsf_mem (by omega) (by omega) hp, Finset.mem_singleton]
          exact ⟨fun ⟨_, hA⟩ ↦ ⟨hA, Finset.card_eq_zero.mp (by omega)⟩, fun ⟨hA, hB⟩ ↦
            ⟨⟨hB ▸ Finset.empty_subset _, by rw [hB, Finset.image_empty]; rfl⟩, hA⟩⟩)

private theorem card_0007_flush_Rset {r : ℕ} (Rset : Finset (Finset (Fin r)))
    (hRset : Rset ⊆ (Finset.univ : Finset (Fin r)).powersetCard 7) :
    ((SevenCardHands r).filter (fun s ↦ ContainsHand r .flush s ∧ HasShape 0 0 0 7 s ∧
      s.image Card.rank ∈ Rset)).card = 844 * Rset.card := by
  let P : Finset (Card r) → Prop := fun s ↦ HasShape 0 0 0 7 s ∧ s.image Card.rank ∈ Rset
  have hk_Rset : ∀ (σ : Suit) (d m : ℕ), d ≤ 2 →
      (∀ D : Finset (Fin r), D.card = d →
        (((offSuitIn r σ D).powersetCard d).filter (fun B ↦ (B.image Card.rank).card = d)).card =
          m) →
      ((flushPairs r σ (7 - d)).filter (fun p ↦ P (mkFlushHand σ p.1 p.2))).card =
        (7 : ℕ).choose d * m * Rset.card := fun σ d m hd hm ↦ by
    let Md := (Rset.sigma (fun R ↦ R.powersetCard d)).sigma (fun q ↦
      ((offSuitIn r σ q.2).powersetCard d).filter (fun B ↦ (B.image Card.rank).card = d))
    have hMd : Md.card = (7 : ℕ).choose d * m * Rset.card := by
      rw [Finset.card_sigma, Finset.sum_const_nat (fun q hq ↦
        hm q.2 (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq).2).2),
        Finset.card_sigma, Finset.sum_const_nat (fun R hR ↦ by
          rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp (hRset hR)).2])]; ring
    have hBimg : ∀ {D : Finset (Fin r)} {B : Finset (Card r)},
        B ⊆ offSuitIn r σ D → D.card = d → (B.image Card.rank).card = d →
        B.image Card.rank = D := fun hs hdc hb ↦
      Finset.eq_of_subset_of_card_le (fun _ hx ↦ let ⟨_, hc, hr⟩ := Finset.mem_image.mp hx
        hr ▸ (Finset.mem_filter.mp (hs hc)).2) (by rw [hdc, hb])
    rw [← hMd]; symm
    refine Finset.card_bij
      (fun t _ ↦ (⟨t.1.1 \ t.1.2, t.2⟩ : (_ : Finset (Fin r)) × Finset (Card r)))
      (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Md, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at ht
      rcases ht with ⟨⟨hR, hDR, hD⟩, ⟨hBin, hBd⟩, hBimgd⟩
      have hR7 := (Finset.mem_powersetCard.mp (hRset hR)).2
      have hBoff : t.2 ⊆ offSuit r σ := hBin.trans (Finset.filter_subset _ _)
      have himg : (mkFlushHand σ (t.1.1 \ t.1.2) t.2).image Card.rank = t.1.1 := by
        rw [mkFlushHand_image_rank, hBimg hBin hD hBimgd, Finset.sdiff_union_of_subset hDR]
      have hAk : (t.1.1 \ t.1.2).card = 7 - d := by rw [Finset.card_sdiff_of_subset hDR, hR7, hD]
      have hBcard : t.2.card = 7 - (7 - d) := by omega
      have hsh := (hasShape_of_card_rank_ge_five (by
        rw [mkFlushHand_card hBoff, hAk, hBcard]; omega)).2.2 (by rw [himg, hR7])
      exact Finset.mem_filter.mpr ⟨mem_flushPairs.mpr ⟨hAk, hBoff, hBcard⟩, hsh,
        by dsimp only; rw [himg]; exact hR⟩
    · rcases t₁ with ⟨⟨R₁, D₁⟩, B₁⟩; rcases t₂ with ⟨⟨R₂, D₂⟩, B₂⟩
      simp only [Md, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at ht₁ ht₂
      have hA : R₁ \ D₁ = R₂ \ D₂ := congrArg Sigma.fst heq
      have hB : B₁ = B₂ := eq_of_heq (Sigma.ext_iff.mp heq).2; subst hB
      have hDeq : D₁ = D₂ := (hBimg ht₁.2.1.1 ht₁.1.2.2 ht₁.2.2).symm.trans
        (hBimg ht₂.2.1.1 ht₂.1.2.2 ht₂.2.2)
      subst hDeq
      have hReq : R₁ = R₂ := by
        rw [← Finset.sdiff_union_of_subset ht₁.1.2.1, ← Finset.sdiff_union_of_subset ht₂.1.2.1,
          hA]
      subst hReq; rfl
    · simp only [Finset.mem_filter, mem_flushPairs] at hp
      rcases hp with ⟨⟨hAk, hBoff, hBcard⟩, hsh, himgR⟩
      have h07 := (hasShape_0007_mkFlushHand_iff (by omega) hAk hBoff hBcard).mp hsh
      let D := p.2.image Card.rank; let R := p.1 ∪ D
      have hR_eq : R = (mkFlushHand σ p.1 p.2).image Card.rank := by
        dsimp only [R, D]; rw [mkFlushHand_image_rank]
      have hdisj : Disjoint p.1 D := by
        rw [Finset.disjoint_right]; intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (h07.1 hc)).2).2
      refine ⟨⟨⟨R, D⟩, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨hR_eq ▸ himgR,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right,
          by dsimp only [D]; rw [h07.2]; omega⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun c hc ↦
          Finset.mem_filter.mpr ⟨hBoff hc, Finset.mem_image_of_mem Card.rank hc⟩,
          by dsimp only; omega⟩, by dsimp only [D]; rw [h07.2]; omega⟩⟩, ?_⟩
      rcases p with ⟨A, B⟩; dsimp only [R, D]; rw [Finset.union_sdiff_cancel_right hdisj]
  have hk7 : ∀ σ, ((flushPairs r σ 7).filter (fun p ↦ P (mkFlushHand σ p.1 p.2))).card =
      Rset.card := fun σ ↦ by
    simpa using hk_Rset σ 0 1 (by omega) (fun _ _ ↦
      Finset.card_eq_one.mpr ⟨∅, by ext x; simp [Finset.powersetCard_zero]⟩)
  have hk6 : ∀ σ, ((flushPairs r σ 6).filter (fun p ↦ P (mkFlushHand σ p.1 p.2))).card =
      21 * Rset.card := fun σ ↦ by
    have h := hk_Rset σ 1 3 (by omega) (fun D hD ↦ by
      rw [Finset.filter_true_of_mem (fun B hB ↦ by
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hB).2
        rw [hc, Finset.image_singleton, Finset.card_singleton]),
        Finset.card_powersetCard, card_offSuitIn, hD, Nat.choose_one_right])
    simpa [show (7 : ℕ).choose 1 * 3 = 21 by decide] using h
  have hk5 : ∀ σ, ((flushPairs r σ 5).filter (fun p ↦ P (mkFlushHand σ p.1 p.2))).card =
      189 * Rset.card := fun σ ↦ by
    have h := hk_Rset σ 2 9 (by omega) (fun D hD ↦ by
      rw [card_offSuitIn_pairs_diffRank, hD]; decide)
    simpa [show (7 : ℕ).choose 2 * 9 = 189 by decide] using h
  rw [card_flush_by_pairs P (189 * Rset.card) (21 * Rset.card) Rset.card hk5 hk6 hk7]; ring

/-! ### Main atom-counting and showdown-frequency theorems -/

/-- Exact enumeration of every Boolean atom `a : HandAtom` in `SevenCardHands r` for all
`r : ℕ`. -/
theorem atomCount_eq (r : ℕ) (a : HandAtom) :
    ((SevenCardHands r).filter (atomPred r a)).card = atomCount r a := by
  have hflst_five : ∀ c₃ c₂ c₁ : ℕ, c₃ + c₂ + c₁ = 5 → (SevenCardHands r).filter
      (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ ContainsHand r .flush s ∧ ContainsHand r .straight s) =
      (SevenCardHands r).filter
        (fun s ↦ HasShape 0 c₃ c₂ c₁ s ∧ ContainsHand r .straightFlush s) :=
    fun _ _ _ h5sum ↦ Finset.filter_congr (fun _ _ ↦ ⟨fun ⟨hsh, hfl, hst⟩ ↦
      ⟨hsh, (containsHand_straightFlush_iff_straight_of_flush_of_card_rank_eq_five hfl
        (by simpa [h5sum] using card_image_rank_of_hasShape hsh)).mpr hst⟩,
      fun ⟨hsh, hsf⟩ ↦ ⟨hsh, containsHand_straightFlush_implies_flush hsf,
        containsHand_straightFlush_implies_straight hsf⟩⟩)
  have h0023 := card_fl_st_sf_partition (HasShape 0 0 2 3)
    (r.choose 2 * (r - 2).choose 3 * 2304) (360 * (straightRankSubsets r 5).card)
    (360 * r.choose 5) (23040 * (straightRankSubsets r 5).card)
    (360 * (straightRankSubsets r 5).card)
    (by rw [card_sevenCardHands_filter_hasShape rfl]; simp)
    card_0104_0023_flush_sf.2.2.2 card_0104_0023_flush_sf.2.2.1
    (by rw [card_sevenCardHands_filter_hasShape_straight rfl]
        simp [show (5 : ℕ).choose 2 = 10 from rfl]; ring)
    (by rw [hflst_five 0 2 3 rfl, card_0104_0023_flush_sf.2.2.2])
  have h0104 := card_fl_st_sf_partition (HasShape 0 1 0 4)
    (r * (r - 1).choose 4 * 1024) (60 * (straightRankSubsets r 5).card)
    (60 * r.choose 5) (5120 * (straightRankSubsets r 5).card)
    (60 * (straightRankSubsets r 5).card)
    (by rw [card_sevenCardHands_filter_hasShape rfl]; simp)
    card_0104_0023_flush_sf.2.1 card_0104_0023_flush_sf.1
    (by rw [card_sevenCardHands_filter_hasShape_straight rfl]; simp; ring)
    (by rw [hflst_five 1 0 4 rfl, card_0104_0023_flush_sf.2.1])
  have hflst_0015 : (SevenCardHands r).filter
      (fun s ↦ HasShape 0 0 1 5 s ∧ ContainsHand r .flush s ∧ ContainsHand r .straight s) =
      (SevenCardHands r).filter (fun s ↦
        (HasShape 0 0 1 5 s ∧ ContainsHand r .straightFlush s) ∨
        (HasShape 0 0 1 5 s ∧ ContainsHand r .flush s ∧ ContainsHand r .straight s ∧
          ¬ ContainsHand r .straightFlush s)) := by
    ext s; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hs, hsh, hfl, hst⟩; by_cases hsf : ContainsHand r .straightFlush s
      exacts [⟨hs, Or.inl ⟨hsh, hsf⟩⟩, ⟨hs, Or.inr ⟨hsh, hfl, hst, hsf⟩⟩]
    · rintro ⟨hs, ⟨hsh, hsf⟩ | ⟨hsh, hfl, hst, _⟩⟩
      exacts [⟨hs, hsh, containsHand_straightFlush_implies_flush hsf,
        containsHand_straightFlush_implies_straight hsf⟩, ⟨hs, hsh, hfl, hst⟩]
  have h0015 := card_fl_st_sf_partition (HasShape 0 0 1 5) (r * (r - 1).choose 5 * 6144)
    (4 * (18 * (straightRankSubsets r 6).card + 48 * (r - 5) * (straightRankSubsets r 5).card))
    (4 * (18 * r.choose 6 + 48 * (r - 5) * r.choose 5))
    (36864 * (straightRankSubsets r 6).card)
    (4 * (18 * (straightRankSubsets r 6).card + 48 * (r - 5) * (straightRankSubsets r 5).card) +
      192 * (6 * (straightRankSubsets r 6).card - (straightRankSubsets r 5).card * (r - 5)))
    (by rw [card_sevenCardHands_filter_hasShape rfl]; simp)
    card_0015_flush_atoms.2.1 card_0015_flush_atoms.1
    (by rw [card_sevenCardHands_filter_hasShape_straight rfl]; simp; ring)
    (by rw [hflst_0015, card_filter_or_disjoint _ _ _ (fun s _ h1 h2 ↦ h2.2.2.2 h1.2),
        card_0015_flush_atoms.2.1, card_0015_flush_atoms.2.2])
  have h0007_R : ∀ (Q : Finset (Card r) → Prop) [DecidablePred Q]
      (Rset : Finset (Finset (Fin r))), Rset ⊆ (Finset.univ : Finset (Fin r)).powersetCard 7 →
      (∀ s ∈ SevenCardHands r, HasShape 0 0 0 7 s → (Q s ↔ s.image Card.rank ∈ Rset)) →
      ((SevenCardHands r).filter
        (fun s ↦ HasShape 0 0 0 7 s ∧ ContainsHand r .flush s ∧ Q s)).card =
        844 * Rset.card := fun Q _ Rset hRset hQR ↦ by
    rw [show (SevenCardHands r).filter
        (fun s ↦ HasShape 0 0 0 7 s ∧ ContainsHand r .flush s ∧ Q s) =
        (SevenCardHands r).filter
          (fun s ↦ ContainsHand r .flush s ∧ HasShape 0 0 0 7 s ∧ s.image Card.rank ∈ Rset) from
        Finset.filter_congr (fun s hs ↦ ⟨fun ⟨hsh, hfl, hq⟩ ↦ ⟨hfl, hsh, (hQR s hs hsh).mp hq⟩,
          fun ⟨hfl, hsh, hr⟩ ↦ ⟨hsh, hfl, (hQR s hs hsh).mpr hr⟩⟩),
      card_0007_flush_Rset Rset hRset]
  have h0007 := card_fl_st_sf_partition (HasShape 0 0 0 7) (r.choose 7 * 4 ^ 7)
    (4 * ((straightRankSubsets r 7).card + 3 * (r - 6) * (straightRankSubsets r 6).card +
      9 * (r - 5).choose 2 * (straightRankSubsets r 5).card))
    (844 * r.choose 7) (16384 * (straightRankSubsets r 7).card)
    (844 * (straightRankSubsets r 7).card)
    (by rw [card_sevenCardHands_filter_hasShape rfl]; simp)
    card_0007_sf
    (by simpa [Finset.card_powersetCard, Fintype.card_fin] using (h0007_R (fun _ ↦ True)
        ((Finset.univ : Finset (Fin r)).powersetCard 7) Finset.Subset.rfl (fun s _ hsh ↦ by
          simp [Finset.mem_powersetCard, show (s.image Card.rank).card = 7 by
            simpa using card_image_rank_of_hasShape hsh])))
    (by rw [card_sevenCardHands_filter_hasShape_straight rfl]; simp; ring)
    (h0007_R (ContainsHand r .straight) (straightRankSubsets r 7) (Finset.filter_subset _ _)
      (fun s _ hsh ↦ by
        rw [containsHand_straight_iff_hasStraightSubset, mem_straightRankSubsets]
        exact ⟨fun h ↦ ⟨by simpa using card_image_rank_of_hasShape hsh, h⟩, fun h ↦ h.2⟩))
  cases a <;> dsimp only [atomPred, atomCount]
  · rw [card_filter_or_disjoint _ _ _
        (fun s _ h1 h2 ↦ absurd (hasShape_unique h1 h2) (by decide)),
      card_sevenCardHands_filter_hasShape (c₄ := 1) (c₃ := 1) (c₂ := 0) (c₁ := 0) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 1) (c₃ := 0) (c₂ := 1) (c₁ := 1) rfl]
    simp [Nat.sub_sub]
  · rw [card_sevenCardHands_filter_hasShape rfl]; simp
  · rw [card_filter_or_disjoint _ _ _ (fun s _ h1 h2 ↦ h2.elim
        (fun ha ↦ absurd (hasShape_unique h1 ha) (by decide))
        (fun hb ↦ absurd (hasShape_unique h1 hb) (by decide))),
      card_filter_or_disjoint _ _ _ (fun s _ h1 h2 ↦ absurd (hasShape_unique h1 h2) (by decide)),
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 2) (c₂ := 0) (c₁ := 1) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 1) (c₂ := 2) (c₁ := 0) rfl,
      card_sevenCardHands_filter_hasShape (c₄ := 0) (c₃ := 1) (c₂ := 1) (c₁ := 2) rfl]
    simp [Nat.sub_sub]; ring
  · rw [card_sevenCardHands_filter_hasShape rfl]; simp
  exacts [card_0104_0023_flush_sf.2.2.2, h0023.2.1, h0023.2.2.1, h0023.2.2.2,
    card_0104_0023_flush_sf.2.1, h0104.2.1, h0104.2.2.1, h0104.2.2.2,
    card_0015_flush_atoms.2.1, card_0015_flush_atoms.2.2, h0015.2.1, h0015.2.2.1, h0015.2.2.2,
    card_0007_sf, h0007.1, h0007.2.1, h0007.2.2.1, h0007.2.2.2]

/-- Explicit closed-form showdown-frequency formula in terms of `atomCount r a` for any strict
ranking `gt`. -/
theorem showdownFreq_eq_sum_atomCount (r : ℕ) (h : HandType)
    (gt : HandType → HandType → Prop) [DecidableRel gt] :
    showdownFreq r h gt =
      ∑ a : HandAtom,
        if atomHas a h = true ∧ ∀ h' : HandType, gt h h' → atomHas a h' = false
        then atomCount r a
        else 0 := by
  rw [showdownFreq_eq_sum_atoms]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_); split_ifs with _
  · exact atomCount_eq r a
  · rfl

/-- The 22 atom counts sum to the total number of 7-card hands `(4 * r).choose 7` for all
`r : ℕ`. -/
theorem sum_atomCount (r : ℕ) : ∑ a : HandAtom, atomCount r a = (4 * r).choose 7 := by
  have h := card_filter_sum_atoms (r := r) (fun _ ↦ True)
  simp only [Finset.filter_true, true_and, card_sevenCardHands] at h
  rw [h]; exact Finset.sum_congr rfl (fun a _ ↦ (atomCount_eq r a).symm)

end

end Papers.arxiv_2511_06145
