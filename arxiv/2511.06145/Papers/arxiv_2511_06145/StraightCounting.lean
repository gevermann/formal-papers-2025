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
public import Mathlib.Data.Finset.Sigma
public import Papers.arxiv_2511_06145.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Counting Straight-Containing Rank Subsets

Exact formulas for the number of `k`-element subsets (`k = 5, 6, 7`) of `Fin r` containing
a five-card straight (consecutive window or Ace-low wheel), together with rank-extension
double-counting identities used to evaluate straight-flush, straight, and flush-straight
intersections.

## Main declarations

- `Papers.arxiv_2511_06145.HasStraightSubset`: predicate that a rank `Finset` contains a
  5-rank straight.
- `Papers.arxiv_2511_06145.straightRankSubsets`: `k`-element subsets of `Fin r` satisfying
  `HasStraightSubset`.
- `Papers.arxiv_2511_06145.card_straightRankSubsets_five`,
  `Papers.arxiv_2511_06145.card_straightRankSubsets_six`,
  `Papers.arxiv_2511_06145.card_straightRankSubsets_seven`: exact formulas for `r ≥ 6`
  (and `r = 5` counterparts).
- `Papers.arxiv_2511_06145.card_rankExt_newStraight`: general double-counting identity for
  extensions `(A, P)` creating a straight that was absent in `A`.

## Source correspondence

- `poker_arxiv.tex` (`arXiv:2511.06145v1`), Section 4 (Table 2,
  `SF` and `ST` rows) and Section 3.1.

## Formalization Notes

- None.
-/

namespace Papers.arxiv_2511_06145

public section

/-- Predicate that a set of ranks `R : Finset (Fin r)` contains a valid 5-rank straight. -/
@[expose] def HasStraightSubset (r : ℕ) (R : Finset (Fin r)) : Prop :=
  (∃ a ∈ Finset.range r, a + 4 < r ∧ straightWindow r a ⊆ R) ∨
    (5 ≤ r ∧ wheelRanks r ⊆ R)

instance instDecidableHasStraightSubset (r : ℕ) (R : Finset (Fin r)) :
    Decidable (HasStraightSubset r R) :=
  inferInstanceAs (Decidable ((∃ a ∈ Finset.range r, a + 4 < r ∧ straightWindow r a ⊆ R) ∨
    (5 ≤ r ∧ wheelRanks r ⊆ R)))

theorem hasStraightSubset_iff {r : ℕ} {R : Finset (Fin r)} :
    HasStraightSubset r R ↔ ∃ S : Finset (Fin r), IsStraightRanks r S ∧ S ⊆ R := by
  constructor
  · rintro (⟨a, _, ha, hsub⟩ | ⟨hr, hsub⟩)
    · exact ⟨straightWindow r a, isStraightRanks_iff.mpr (Or.inl ⟨a, ha, rfl⟩), hsub⟩
    · exact ⟨wheelRanks r, isStraightRanks_iff.mpr (Or.inr ⟨hr, rfl⟩), hsub⟩
  · rintro ⟨S, hS, hsub⟩
    rw [isStraightRanks_iff] at hS
    rcases hS with ⟨a, ha, rfl⟩ | ⟨hr, rfl⟩
    · exact Or.inl ⟨a, Finset.mem_range.mpr (by omega), ha, hsub⟩
    · exact Or.inr ⟨hr, hsub⟩

theorem hasStraightSubset_mono {r : ℕ} {R₁ R₂ : Finset (Fin r)} (h : R₁ ⊆ R₂) :
    HasStraightSubset r R₁ → HasStraightSubset r R₂ := by
  intro h₁
  rw [hasStraightSubset_iff] at h₁ ⊢
  rcases h₁ with ⟨S, hS, hSR₁⟩
  exact ⟨S, hS, hSR₁.trans h⟩

theorem containsHand_straight_iff_hasStraightSubset {r : ℕ} {s : Finset (Card r)} :
    ContainsHand r .straight s ↔ HasStraightSubset r (s.image Card.rank) := by
  rw [containsHand_straight_iff, hasStraightSubset_iff]

theorem containsHand_straightFlush_iff_hasStraightSubset {r : ℕ} {s : Finset (Card r)} :
    ContainsHand r .straightFlush s ↔
      ∃ σ : Suit, HasStraightSubset r ((s.filter (fun c ↦ c.suit = σ)).image Card.rank) := by
  rw [containsHand_straightFlush_iff]
  simp only [hasStraightSubset_iff]

/-- The finset of `k`-element subsets of `Fin r` containing at least one straight. -/
@[expose] def straightRankSubsets (r k : ℕ) : Finset (Finset (Fin r)) :=
  ((Finset.univ : Finset (Fin r)).powersetCard k).filter (HasStraightSubset r)

@[simp]
theorem mem_straightRankSubsets {r k : ℕ} {R : Finset (Fin r)} :
    R ∈ straightRankSubsets r k ↔ R.card = k ∧ HasStraightSubset r R := by
  simp [straightRankSubsets, Finset.mem_powersetCard]

/-! ### Auxiliary lemmas for `straightWindow` and `wheelRanks` -/

private theorem straightWindow_injOn {r : ℕ} :
    Set.InjOn (straightWindow r) {a : ℕ | a + 4 < r} := by
  intro a ha b hb heq
  rw [Set.mem_ofPred_eq] at ha hb
  have ha0 : (⟨a, by omega⟩ : Fin r) ∈ straightWindow r a := by
    rw [mem_straightWindow]; dsimp only; omega
  have hb0 : (⟨b, by omega⟩ : Fin r) ∈ straightWindow r b := by
    rw [mem_straightWindow]; dsimp only; omega
  have ha_in_b : (⟨a, by omega⟩ : Fin r) ∈ straightWindow r b := heq ▸ ha0
  have hb_in_a : (⟨b, by omega⟩ : Fin r) ∈ straightWindow r a := heq.symm ▸ hb0
  rw [mem_straightWindow] at ha_in_b hb_in_a
  dsimp only at ha_in_b hb_in_a
  omega

private theorem wheelRanks_ne_straightWindow {r a : ℕ} (hr : 6 ≤ r) (_ha : a + 4 < r) :
    wheelRanks r ≠ straightWindow r a := by
  intro heq
  have h0 : (⟨0, by omega⟩ : Fin r) ∈ wheelRanks r := by
    rw [mem_wheelRanks]; left; dsimp only; omega
  have hlast : (⟨r - 1, by omega⟩ : Fin r) ∈ wheelRanks r := by
    rw [mem_wheelRanks]; right; rfl
  rw [heq, mem_straightWindow] at h0 hlast
  dsimp only at h0 hlast
  omega

private theorem straightWindow_sdiff_card {r a b : ℕ} (_ha : a + 4 < r) (hb : b + 4 < r)
    (hab : a < b) :
    (straightWindow r a \ straightWindow r b).card = min (b - a) 5 := by
  have hdiff : straightWindow r a \ straightWindow r b =
      (Finset.univ : Finset (Fin r)).filter
        (fun k ↦ a ≤ k.val ∧ k.val ≤ a + 4 ∧ k.val < b) := by
    ext k
    simp only [Finset.mem_sdiff, mem_straightWindow, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega
  rw [hdiff]
  let m := min (b - a) 5
  have hm : m ≤ 5 := min_le_right _ _
  have hmba : m ≤ b - a := min_le_left _ _
  rw [show min (b - a) 5 = (Finset.univ : Finset (Fin m)).card by simp [m]]
  symm
  refine Finset.card_bij (fun (i : Fin m) _ ↦ (⟨a + i.val, by omega⟩ : Fin r))
    (fun (i : Fin m) _ ↦ ?_) (fun i _ j _ h ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hi := i.isLt
    dsimp only [m] at hi
    omega
  · exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.val - a, by dsimp only [m]; omega⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp only; omega

/-! ### Exact count for `k = 5` -/

theorem card_straightRankSubsets_five_eq_one :
    (straightRankSubsets 5 5).card = 1 := by
  have heq : straightRankSubsets 5 5 = {Finset.univ} := by
    ext R
    simp only [mem_straightRankSubsets, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, _⟩
      exact Finset.eq_univ_of_card R (by simpa using hcard)
    · rintro rfl
      exact ⟨by simp, Or.inr ⟨le_rfl, Finset.subset_univ _⟩⟩
  rw [heq, Finset.card_singleton]

theorem card_straightRankSubsets_six_at_five :
    (straightRankSubsets 5 6).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro R hR
  rw [mem_straightRankSubsets] at hR
  have hle : R.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ R
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

theorem card_straightRankSubsets_seven_at_five :
    (straightRankSubsets 5 7).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro R hR
  rw [mem_straightRankSubsets] at hR
  have hle : R.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ R
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

theorem card_straightRankSubsets_five {r : ℕ} (hr : 6 ≤ r) :
    (straightRankSubsets r 5).card = r - 3 := by
  have heq : straightRankSubsets r 5 =
      insert (wheelRanks r) ((Finset.range (r - 4)).image (straightWindow r)) := by
    ext R
    simp only [mem_straightRankSubsets, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hcard, (⟨a, _, ha, hsub⟩ | ⟨_, hsub⟩)⟩
      · right
        refine ⟨a, by omega, ?_⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_straightWindow ha])
      · left
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_wheelRanks (by omega)])).symm
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨card_wheelRanks (by omega), Or.inr ⟨by omega, Finset.Subset.rfl⟩⟩
      · exact ⟨card_straightWindow (by omega),
          Or.inl ⟨a, Finset.mem_range.mpr (by omega), by omega, Finset.Subset.rfl⟩⟩
  rw [heq, Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
  · rw [Finset.card_range]
    omega
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    exact straightWindow_injOn (Set.mem_ofPred_eq.mpr (by have := hr; omega))
      (Set.mem_ofPred_eq.mpr (by have := hr; omega)) hab
  · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro a ha hwa
    exact wheelRanks_ne_straightWindow hr (by omega) hwa.symm

/-! ### Disjoint partition of straight-containing `k`-subsets (`k = 6, 7`, `r ≥ 6`) -/

private theorem not_wheel_of_window_zero_ext {r : ℕ} (hr : 6 ≤ r)
    {R : Finset (Fin r)}
    (hlast : ∀ k : Fin r, k.val = r - 1 → k ∉ R) :
    ¬ wheelRanks r ⊆ R := by
  intro hw
  apply hlast ⟨r - 1, by omega⟩ rfl
  exact hw (by rw [mem_wheelRanks]; right; rfl)

private theorem minimal_window_spec {r : ℕ} {R : Finset (Fin r)}
    (hnotW : ¬ wheelRanks r ⊆ R) (hnotZ : ¬ straightWindow r 0 ⊆ R)
    (hsub : HasStraightSubset r R) :
    ∃ a : ℕ, 1 ≤ a ∧ a + 4 < r ∧ straightWindow r a ⊆ R ∧
      (∀ k : Fin r, k.val = a - 1 → k ∉ R) ∧
      ∀ b : ℕ, b + 4 < r → straightWindow r b ⊆ R → a ≤ b := by
  have hex : ∃ a : ℕ, a + 4 < r ∧ straightWindow r a ⊆ R := by
    rcases hsub with ⟨a, _, ha, h⟩ | ⟨_, h⟩
    · exact ⟨a, ha, h⟩
    · exact absurd h hnotW
  classical
  let a₀ := Nat.find hex
  have ha₀ : a₀ + 4 < r ∧ straightWindow r a₀ ⊆ R := Nat.find_spec hex
  have hmin : ∀ b : ℕ, b + 4 < r → straightWindow r b ⊆ R → a₀ ≤ b := fun b hb1 hb2 ↦
    Nat.find_min' hex ⟨hb1, hb2⟩
  have hge1 : 1 ≤ a₀ := by
    by_contra h0
    have hz : a₀ = 0 := by omega
    exact hnotZ (hz ▸ ha₀.2)
  have hprev : ∀ k : Fin r, k.val = a₀ - 1 → k ∉ R := by
    intro k₀ hk₀ hmem
    have hsub_prev : straightWindow r (a₀ - 1) ⊆ R := by
      intro k hk
      rw [mem_straightWindow] at hk
      by_cases hkeq : k.val = a₀ - 1
      · have hkeq' : k = k₀ := Fin.ext (hkeq.trans hk₀.symm)
        exact hkeq' ▸ hmem
      · apply ha₀.2
        rw [mem_straightWindow]
        omega
    have hle := hmin (a₀ - 1) (by omega) hsub_prev
    omega
  exact ⟨a₀, hge1, ha₀.1, ha₀.2, hprev, hmin⟩

private theorem unique_window_of_ext {r k : ℕ} (hr : 6 ≤ r) (hk : k = 6 ∨ k = 7)
    {R : Finset (Fin r)} (hRcard : R.card = k) {a : ℕ} (ha1 : 1 ≤ a) (ha4 : a + 4 < r)
    (hsub : straightWindow r a ⊆ R) (hprev : ∀ x : Fin r, x.val = a - 1 → x ∉ R) :
    ¬ wheelRanks r ⊆ R ∧ ¬ straightWindow r 0 ⊆ R ∧
      ∀ b : ℕ, b + 4 < r → straightWindow r b ⊆ R → a ≤ b := by
  have hdiff_le : (R \ straightWindow r a).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hRcard, card_straightWindow ha4]
    rcases hk with rfl | rfl <;> omega
  have hmin : ∀ b : ℕ, b + 4 < r → straightWindow r b ⊆ R → a ≤ b := by
    intro b hb hsub_b
    by_contra hlt
    have hba : b < a := by omega
    have hinc : straightWindow r b \ straightWindow r a ⊆ R \ straightWindow r a :=
      Finset.sdiff_subset_sdiff hsub_b Finset.Subset.rfl
    have hcard_diff := Finset.card_le_card hinc
    rw [straightWindow_sdiff_card hb ha4 hba] at hcard_diff
    have hsub_1 : (⟨a - 1, by omega⟩ : Fin r) ∈ straightWindow r b := by
      rw [mem_straightWindow]; dsimp only; omega
    exact hprev ⟨a - 1, by omega⟩ rfl (hsub_b hsub_1)
  have hnotZ : ¬ straightWindow r 0 ⊆ R := fun h0 ↦ by
    have := hmin 0 (by omega) h0
    omega
  have hnotW : ¬ wheelRanks r ⊆ R := by
    intro hw
    have h0mem : (⟨0, by omega⟩ : Fin r) ∈ wheelRanks r := by
      rw [mem_wheelRanks]; left; dsimp only; omega
    have h1mem : (⟨1, by omega⟩ : Fin r) ∈ wheelRanks r := by
      rw [mem_wheelRanks]; left; dsimp only; omega
    have h2mem : (⟨2, by omega⟩ : Fin r) ∈ wheelRanks r := by
      rw [mem_wheelRanks]; left; dsimp only; omega
    by_cases ha1eq : a = 1
    · exact hprev ⟨0, by omega⟩ (by dsimp only; omega) (hw h0mem)
    · by_cases ha2eq : a = 2
      · exact hprev ⟨1, by omega⟩ (by dsimp only; omega) (hw h1mem)
      · have ha3 : 3 ≤ a := by omega
        have h3sub : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin r)) ⊆
            R \ straightWindow r a := by
          intro x hx
          rw [Finset.mem_sdiff, mem_straightWindow]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨hw h0mem, by dsimp only; omega⟩
          · exact ⟨hw h1mem, by dsimp only; omega⟩
          · exact ⟨hw h2mem, by dsimp only; omega⟩
        have h3card :
            ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin r)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair]
          · intro h; have := congrArg Fin.val h; dsimp only at this; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
              dsimp only at hv <;> omega
        have hle := Finset.card_le_card h3sub
        rw [h3card] at hle
        omega
  exact ⟨hnotW, hnotZ, hmin⟩

/-! ### Exact counts for `k = 6` and `k = 7` (`r ≥ 6`) -/

private theorem card_straightRankSubsets_ext {r d : ℕ} (hr : 6 ≤ r) (hd : d = 1 ∨ d = 2) :
    (straightRankSubsets r (5 + d)).card =
      (r - 5).choose d + (r - 6).choose d + (r - 5) * (r - 6).choose d := by
  let S := straightRankSubsets r (5 + d)
  let W := S.filter (fun R ↦ wheelRanks r ⊆ R)
  let Z := S.filter (fun R ↦ ¬ wheelRanks r ⊆ R ∧ straightWindow r 0 ⊆ R)
  let I := S.filter (fun R ↦ ¬ wheelRanks r ⊆ R ∧ ¬ straightWindow r 0 ⊆ R)
  have hS : S = W ∪ (Z ∪ I) := by
    ext R
    simp only [W, Z, I, Finset.mem_union, Finset.mem_filter]
    tauto
  have hWZ : Disjoint W (Z ∪ I) := by
    rw [Finset.disjoint_left]
    intro R hRW hRZI
    simp only [W, Z, I, Finset.mem_union, Finset.mem_filter] at hRW hRZI
    rcases hRZI with ⟨_, hnotW, _⟩ | ⟨_, hnotW, _⟩ <;> exact hnotW hRW.2
  have hZI : Disjoint Z I := by
    rw [Finset.disjoint_left]
    intro R hRZ hRI
    simp only [Z, I, Finset.mem_filter] at hRZ hRI
    exact hRI.2.2 hRZ.2.2
  have hcard_split : S.card = W.card + Z.card + I.card := by
    rw [hS, Finset.card_union_of_disjoint hWZ, Finset.card_union_of_disjoint hZI, add_assoc]
  have hWcard : W.card = (r - 5).choose d := by
    let U := (Finset.univ \ wheelRanks r).powersetCard d
    have hUcard : U.card = (r - 5).choose d := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, card_wheelRanks (by omega)]
    rw [← hUcard]
    refine Finset.card_bij (fun R _ ↦ R \ wheelRanks r) (fun R hR ↦ ?_)
      (fun R₁ hR₁ R₂ hR₂ heq ↦ ?_) (fun P hP ↦ ?_)
    · simp only [W, S, Finset.mem_filter, mem_straightRankSubsets] at hR
      simp only [U, Finset.mem_powersetCard]
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · rw [Finset.mem_sdiff] at hk ⊢
        exact ⟨Finset.mem_univ _, hk.2⟩
      · rw [Finset.card_sdiff_of_subset hR.2, hR.1.1, card_wheelRanks (by omega)]
        omega
    · simp only [W, Finset.mem_filter] at hR₁ hR₂
      rw [← Finset.union_sdiff_of_subset hR₁.2, ← Finset.union_sdiff_of_subset hR₂.2, heq]
    · simp only [U, Finset.mem_powersetCard, Finset.subset_sdiff, Finset.subset_univ,
        true_and] at hP
      refine ⟨wheelRanks r ∪ P, ?_, ?_⟩
      · simp only [W, S, Finset.mem_filter, mem_straightRankSubsets]
        have hdisj : Disjoint (wheelRanks r) P := hP.1.symm
        refine ⟨⟨?_, Or.inr ⟨by omega, Finset.subset_union_left⟩⟩, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, card_wheelRanks (by omega), hP.2]
      · exact Finset.union_sdiff_cancel_left hP.1.symm
  have hZcard : Z.card = (r - 6).choose d := by
    let baseZ := (Finset.univ \ straightWindow r 0).filter (fun k : Fin r ↦ k.val ≠ r - 1)
    let U := baseZ.powersetCard d
    have hbaseZ_eq : baseZ = (Finset.univ \ straightWindow r 0) \ {⟨r - 1, by omega⟩} := by
      ext k
      simp only [baseZ, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
    have hlast_in : (⟨r - 1, by omega⟩ : Fin r) ∈ Finset.univ \ straightWindow r 0 := by
      rw [Finset.mem_sdiff, mem_straightWindow]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    have hUcard : U.card = (r - 6).choose d := by
      rw [Finset.card_powersetCard, hbaseZ_eq,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hlast_in),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        card_straightWindow (by omega : 0 + 4 < r), Finset.card_singleton,
        show r - 5 - 1 = r - 6 from by omega]
    rw [← hUcard]
    refine Finset.card_bij (fun R _ ↦ R \ straightWindow r 0) (fun R hR ↦ ?_)
      (fun R₁ hR₁ R₂ hR₂ heq ↦ ?_) (fun P hP ↦ ?_)
    · simp only [Z, S, Finset.mem_filter, mem_straightRankSubsets] at hR
      simp only [U, Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro k hk
        rw [Finset.mem_sdiff] at hk
        simp only [baseZ, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        refine ⟨hk.2, fun hlast ↦ hR.2.1 ?_⟩
        intro x hx
        rw [mem_wheelRanks] at hx
        rcases hx with hx4 | hxr
        · exact hR.2.2 (by rw [mem_straightWindow]; omega)
        · exact (Fin.ext (hxr.trans hlast.symm)) ▸ hk.1
      · rw [Finset.card_sdiff_of_subset hR.2.2, hR.1.1, card_straightWindow (by omega : 0 + 4 < r)]
        omega
    · simp only [Z, Finset.mem_filter] at hR₁ hR₂
      rw [← Finset.union_sdiff_of_subset hR₁.2.2, ← Finset.union_sdiff_of_subset hR₂.2.2, heq]
    · simp only [U, Finset.mem_powersetCard] at hP
      have hdisj : Disjoint (straightWindow r 0) P := by
        rw [Finset.disjoint_right]
        intro k hkP hk0
        have hkbase := hP.1 hkP
        simp only [baseZ, Finset.mem_filter, Finset.mem_sdiff] at hkbase
        exact hkbase.1.2 hk0
      have hlast_notin : ∀ k : Fin r, k.val = r - 1 → k ∉ straightWindow r 0 ∪ P := by
        intro k hk hmem
        rw [Finset.mem_union, mem_straightWindow] at hmem
        rcases hmem with h0 | hPmem
        · omega
        · have hmem' := hP.1 hPmem
          simp only [baseZ, Finset.mem_filter] at hmem'
          exact hmem'.2 hk
      refine ⟨straightWindow r 0 ∪ P, ?_, ?_⟩
      · simp only [Z, S, Finset.mem_filter, mem_straightRankSubsets]
        refine ⟨⟨?_, Or.inl ⟨0, Finset.mem_range.mpr (by omega), by omega,
          Finset.subset_union_left⟩⟩,
          not_wheel_of_window_zero_ext hr hlast_notin,
          Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, card_straightWindow (by omega : 0 + 4 < r), hP.2]
      · exact Finset.union_sdiff_cancel_left hdisj
  have hIcard : I.card = (r - 5) * (r - 6).choose d := by
    let rangeA := Finset.Ico 1 (r - 4)
    let baseA : ℕ → Finset (Fin r) := fun a ↦
      (Finset.univ \ straightWindow r a).filter (fun k : Fin r ↦ k.val ≠ a - 1)
    let fiber : ℕ → Finset (Finset (Fin r)) := fun a ↦
      ((baseA a).powersetCard d).image (fun P ↦ straightWindow r a ∪ P)
    have hIeq : I = rangeA.biUnion fiber := by
      ext R
      simp only [Finset.mem_biUnion, rangeA, Finset.mem_Ico]
      constructor
      · intro hRI
        simp only [I, S, Finset.mem_filter, mem_straightRankSubsets] at hRI
        obtain ⟨a, ha1, ha4, hsub, hprev, _⟩ :=
          minimal_window_spec hRI.2.1 hRI.2.2 hRI.1.2
        refine ⟨a, ⟨ha1, by omega⟩, ?_⟩
        simp only [fiber, Finset.mem_image, Finset.mem_powersetCard]
        refine ⟨R \ straightWindow r a, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hsub⟩
        · intro k hk
          rw [Finset.mem_sdiff] at hk
          simp only [baseA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨hk.2, fun heq ↦ hprev k heq hk.1⟩
        · rw [Finset.card_sdiff_of_subset hsub, hRI.1.1, card_straightWindow ha4]
          omega
      · rintro ⟨a, ha_range, hRmem⟩
        have ha1 : 1 ≤ a := ha_range.1
        have ha4 : a + 4 < r := by omega
        simp only [fiber, Finset.mem_image, Finset.mem_powersetCard] at hRmem
        rcases hRmem with ⟨P, ⟨hPsub, hPcard⟩, rfl⟩
        have hdisj : Disjoint (straightWindow r a) P := by
          rw [Finset.disjoint_right]
          intro k hkP hka
          have hk' := hPsub hkP
          simp only [baseA, Finset.mem_filter, Finset.mem_sdiff] at hk'
          exact hk'.1.2 hka
        have hprev_notin : ∀ k : Fin r, k.val = a - 1 → k ∉ straightWindow r a ∪ P := by
          intro k hk hmem
          rw [Finset.mem_union, mem_straightWindow] at hmem
          rcases hmem with ha | hPmem
          · omega
          · have hmem' := hPsub hPmem
            simp only [baseA, Finset.mem_filter] at hmem'
            exact hmem'.2 hk
        have hcardR : (straightWindow r a ∪ P).card = 5 + d := by
          rw [Finset.card_union_of_disjoint hdisj, card_straightWindow ha4, hPcard]
        have hk67 : 5 + d = 6 ∨ 5 + d = 7 := by rcases hd with rfl | rfl <;> omega
        obtain ⟨hnotW, hnotZ, _⟩ := unique_window_of_ext hr hk67 hcardR ha1 ha4
          Finset.subset_union_left hprev_notin
        simp only [I, S, Finset.mem_filter, mem_straightRankSubsets]
        exact ⟨⟨hcardR, Or.inl ⟨a, Finset.mem_range.mpr (by omega), ha4,
          Finset.subset_union_left⟩⟩, hnotW, hnotZ⟩
    have hdisj_fiber : (rangeA : Set ℕ).PairwiseDisjoint fiber := by
      intro a ha b hb hne
      simp only [rangeA, Finset.coe_Ico, Set.mem_Ico] at ha hb
      simp only [Function.onFun, Finset.disjoint_left]
      intro R hRa hRb
      have ha4 : a + 4 < r := by omega
      have hb4 : b + 4 < r := by omega
      simp only [fiber, Finset.mem_image, Finset.mem_powersetCard] at hRa hRb
      rcases hRa with ⟨Pa, ⟨hPasub, hPacard⟩, rfl⟩
      rcases hRb with ⟨Pb, ⟨hPbsub, hPbcard⟩, heq⟩
      have hdisja : Disjoint (straightWindow r a) Pa := by
        rw [Finset.disjoint_right]
        intro k hkP hka
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hPasub hkP)).1).2 hka
      have hdisjb : Disjoint (straightWindow r b) Pb := by
        rw [Finset.disjoint_right]
        intro k hkP hkb
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hPbsub hkP)).1).2 hkb
      have hcarda : (straightWindow r a ∪ Pa).card = 5 + d := by
        rw [Finset.card_union_of_disjoint hdisja, card_straightWindow ha4, hPacard]
      have hcardb : (straightWindow r b ∪ Pb).card = 5 + d := by
        rw [Finset.card_union_of_disjoint hdisjb, card_straightWindow hb4, hPbcard]
      have hpreva : ∀ k : Fin r, k.val = a - 1 → k ∉ straightWindow r a ∪ Pa := by
        intro k hk hm
        rw [Finset.mem_union, mem_straightWindow] at hm
        rcases hm with ha_in | hP_in
        · omega
        · exact (Finset.mem_filter.mp (hPasub hP_in)).2 hk
      have hprevb : ∀ k : Fin r, k.val = b - 1 → k ∉ straightWindow r b ∪ Pb := by
        intro k hk hm
        rw [Finset.mem_union, mem_straightWindow] at hm
        rcases hm with hb_in | hP_in
        · omega
        · exact (Finset.mem_filter.mp (hPbsub hP_in)).2 hk
      have hk67 : 5 + d = 6 ∨ 5 + d = 7 := by rcases hd with rfl | rfl <;> omega
      have hmina := (unique_window_of_ext hr hk67 hcarda ha.1 ha4
        Finset.subset_union_left hpreva).2.2
      have hminb := (unique_window_of_ext hr hk67 hcardb hb.1 hb4
        Finset.subset_union_left hprevb).2.2
      have hle1 : a ≤ b := hmina b hb4 (heq ▸ Finset.subset_union_left)
      have hle2 : b ≤ a := hminb a ha4 (heq.symm ▸ Finset.subset_union_left)
      exact hne (Nat.le_antisymm hle1 hle2)
    have hfiber_card : ∀ a ∈ rangeA, (fiber a).card = (r - 6).choose d := fun a ha ↦ by
      simp only [rangeA, Finset.mem_Ico] at ha
      have ha4 : a + 4 < r := by omega
      have hbase_eq : baseA a = (Finset.univ \ straightWindow r a) \ {⟨a - 1, by omega⟩} := by
        ext k
        simp only [baseA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff]
      have hprev_in : (⟨a - 1, by omega⟩ : Fin r) ∈ Finset.univ \ straightWindow r a := by
        rw [Finset.mem_sdiff, mem_straightWindow]
        exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
      simp only [fiber]
      rw [Finset.card_image_of_injOn, Finset.card_powersetCard, hbase_eq,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hprev_in),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        card_straightWindow ha4, Finset.card_singleton,
        show r - 5 - 1 = r - 6 from by omega]
      intro P₁ hP₁ P₂ hP₂ heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hP₁ hP₂
      have hd1 : Disjoint (straightWindow r a) P₁ := by
        rw [Finset.disjoint_right]
        intro k hkP hka
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hP₁.1 hkP)).1).2 hka
      have hd2 : Disjoint (straightWindow r a) P₂ := by
        rw [Finset.disjoint_right]
        intro k hkP hka
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hP₂.1 hkP)).1).2 hka
      have := congrArg (fun X ↦ X \ straightWindow r a) heq
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
    rw [hIeq, Finset.card_biUnion hdisj_fiber, Finset.sum_congr rfl hfiber_card,
      Finset.sum_const, Nat.card_Ico]
    change (r - 4 - 1) * (r - 6).choose d = (r - 5) * (r - 6).choose d
    rw [show r - 4 - 1 = r - 5 from by omega]
  rw [hcard_split, hWcard, hZcard, hIcard]

theorem card_straightRankSubsets_six {r : ℕ} (hr : 6 ≤ r) :
    (straightRankSubsets r 6).card = r ^ 2 + 19 - 9 * r := by
  have h := card_straightRankSubsets_ext hr (d := 1) (Or.inl rfl)
  simp only [Nat.choose_one_right] at h
  have hle : 9 * r ≤ r ^ 2 + 19 := by
    have hrZ : (6 : ℤ) ≤ r := by exact_mod_cast hr
    have hprod : (2 : ℤ) ≤ ((r : ℤ) - 4) * ((r : ℤ) - 5) := by nlinarith
    zify
    linarith
  zify [hr, show 5 ≤ r by omega, hle] at h ⊢
  linarith

theorem card_straightRankSubsets_seven {r : ℕ} (hr : 6 ≤ r) :
    (straightRankSubsets r 7).card = (r - 5).choose 2 + (r - 4) * (r - 6).choose 2 := by
  have h := card_straightRankSubsets_ext hr (d := 2) (Or.inr rfl)
  rw [show 5 + 2 = 7 from rfl] at h
  have hr4 : r - 4 = 1 + (r - 5) := by omega
  rw [h, hr4, add_mul, one_mul]
  ring

/-! ### Double counting for rank extensions `(A, P)` creating a straight -/

/-- Exact cardinality of disjoint `(A, P)` pairs (`|A| = k`, `|P| = d`) whose union
`A ∪ P` contains a straight. -/
theorem card_rankExtStraightPairs (r k d : ℕ) :
    ((((Finset.univ : Finset (Fin r)).powersetCard k).sigma
      (fun A ↦ (Finset.univ \ A).powersetCard d)).filter
        (fun p ↦ HasStraightSubset r (p.1 ∪ p.2))).card =
      (k + d).choose k * (straightRankSubsets r (k + d)).card := by
  let L := (((Finset.univ : Finset (Fin r)).powersetCard k).sigma
    (fun A ↦ (Finset.univ \ A).powersetCard d)).filter
      (fun p ↦ HasStraightSubset r (p.1 ∪ p.2))
  let R := (straightRankSubsets r (k + d)).sigma (fun B ↦ B.powersetCard k)
  have hRcard : R.card = (k + d).choose k * (straightRankSubsets r (k + d)).card := by
    rw [Finset.card_sigma]
    have hsum : ∑ B ∈ straightRankSubsets r (k + d), (B.powersetCard k).card =
        ∑ _ ∈ straightRankSubsets r (k + d), (k + d).choose k := by
      refine Finset.sum_congr rfl (fun B hB ↦ ?_)
      rw [mem_straightRankSubsets] at hB
      rw [Finset.card_powersetCard, hB.1]
    rw [hsum, Finset.sum_const]
    exact mul_comm _ _
  change L.card = _
  rw [← hRcard]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1 ∪ p.2, p.1⟩) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
  · simp only [L, Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hp
    rcases hp with ⟨⟨hA, hP⟩, hst⟩
    rw [Finset.subset_sdiff] at hP
    have hdisj : Disjoint p.1 p.2 := hP.1.2.symm
    have hcard : (p.1 ∪ p.2).card = k + d := by
      rw [Finset.card_union_of_disjoint hdisj, hA, hP.2]
    simp only [R, Finset.mem_sigma, mem_straightRankSubsets, Finset.mem_powersetCard]
    exact ⟨⟨hcard, hst⟩, Finset.subset_union_left, hA⟩
  · simp only [L, Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨⟨_, hP₁⟩, _⟩
    rcases hp₂ with ⟨⟨_, hP₂⟩, _⟩
    rw [Finset.subset_sdiff] at hP₁ hP₂
    have hdisj₁ : Disjoint p₁.1 p₁.2 := hP₁.1.2.symm
    have hdisj₂ : Disjoint p₂.1 p₂.2 := hP₂.1.2.symm
    rcases p₁ with ⟨A₁, P₁⟩
    rcases p₂ with ⟨A₂, P₂⟩
    have hBeq : A₁ ∪ P₁ = A₂ ∪ P₂ := congrArg Sigma.fst heq
    have hAeq : A₁ = A₂ := by
      have := Sigma.mk.inj heq
      exact eq_of_heq this.2
    have hPeq : P₁ = P₂ := by
      have hdiff := congrArg (fun X ↦ X \ A₁) hBeq
      rw [Finset.union_sdiff_cancel_left hdisj₁, hAeq,
        Finset.union_sdiff_cancel_left hdisj₂] at hdiff
      exact hdiff
    subst hAeq; subst hPeq; rfl
  · simp only [R, Finset.mem_sigma, mem_straightRankSubsets, Finset.mem_powersetCard] at hq
    rcases hq with ⟨⟨hBcard, hBst⟩, hAB, hAcard⟩
    refine ⟨⟨q.2, q.1 \ q.2⟩, ?_, ?_⟩
    · simp only [L, Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      refine ⟨⟨hAcard, ⟨Finset.subset_sdiff.mpr
        ⟨Finset.subset_univ _, disjoint_sdiff_self_left⟩, ?_⟩⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hAB, hBcard, hAcard]
        omega
      · rw [Finset.union_sdiff_of_subset hAB]
        exact hBst
    · exact Sigma.ext (Finset.union_sdiff_of_subset hAB) (by simp)

/-- Number of disjoint `(A, P)` pairs (`|A| = k`, `|P| = d`) where `A` already has a straight. -/
theorem card_rankExt_alreadyStraight (r k d : ℕ) :
    ((((Finset.univ : Finset (Fin r)).powersetCard k).sigma
      (fun A ↦ (Finset.univ \ A).powersetCard d)).filter
        (fun p ↦ HasStraightSubset r p.1)).card =
      (straightRankSubsets r k).card * (r - k).choose d := by
  let L := (((Finset.univ : Finset (Fin r)).powersetCard k).sigma
    (fun A ↦ (Finset.univ \ A).powersetCard d)).filter (fun p ↦ HasStraightSubset r p.1)
  have hLeq : L = (straightRankSubsets r k).sigma (fun A ↦ (Finset.univ \ A).powersetCard d) := by
    ext ⟨A, P⟩
    simp only [L, Finset.mem_filter, Finset.mem_sigma, mem_straightRankSubsets,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  change L.card = _
  rw [hLeq, Finset.card_sigma]
  have hsum : ∑ A ∈ straightRankSubsets r k, ((Finset.univ \ A).powersetCard d).card =
      ∑ _ ∈ straightRankSubsets r k, (r - k).choose d := by
    refine Finset.sum_congr rfl (fun A hA ↦ ?_)
    rw [mem_straightRankSubsets] at hA
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hA.1]
  rw [hsum, Finset.sum_const]
  rfl

/-- Exact cardinality of disjoint `(A, P)` pairs (`|A| = k`, `|P| = d`) where `A` has no
straight while `A ∪ P` does. -/
theorem card_rankExt_newStraight (r k d : ℕ) :
    ((((Finset.univ : Finset (Fin r)).powersetCard k).sigma
      (fun A ↦ (Finset.univ \ A).powersetCard d)).filter
        (fun p ↦ ¬ HasStraightSubset r p.1 ∧ HasStraightSubset r (p.1 ∪ p.2))).card =
      (k + d).choose k * (straightRankSubsets r (k + d)).card -
        (straightRankSubsets r k).card * (r - k).choose d := by
  let S := ((Finset.univ : Finset (Fin r)).powersetCard k).sigma
    (fun A ↦ (Finset.univ \ A).powersetCard d)
  let S_all := S.filter (fun p ↦ HasStraightSubset r (p.1 ∪ p.2))
  let S_old := S.filter (fun p ↦ HasStraightSubset r p.1)
  let S_new := S.filter (fun p ↦ ¬ HasStraightSubset r p.1 ∧ HasStraightSubset r (p.1 ∪ p.2))
  have hsub : S_old ⊆ S_all := by
    intro p hp
    simp only [S_old, S_all, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hasStraightSubset_mono Finset.subset_union_left hp.2⟩
  have hdiff : S_all \ S_old = S_new := by
    ext p
    simp only [S_all, S_old, S_new, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  change S_new.card = _
  rw [← hdiff, Finset.card_sdiff_of_subset hsub, card_rankExtStraightPairs,
    card_rankExt_alreadyStraight]

end

end Papers.arxiv_2511_06145
