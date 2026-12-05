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
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.ToFinsupp

/-!
# Outcomes of Vector Parking Functions with a Fixed Set of Lucky Spots

This module formalizes lucky spot sets, associated bar compositions, underlying permutations of
outcomes, and multinomial enumeration of vector parking outcomes with a fixed lucky spot set `L`
from Ferreri–Harris–Martinez–Swartz (`arXiv:2508.13917`), together with a counterexample and sharp
repair when spot `1` is available (`0 < spotCapacity u 1`) yet excluded from `L`. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_13917.uLuckySpotSet`, `Papers.arxiv_2508_13917.uOutcomeLuckySpotSet`,
  `Papers.arxiv_2508_13917.one_mem_uLuckySpotSet_of_spotCapacity_pos`,
  `Papers.arxiv_2508_13917.uOutcomeLuckySpotSet_eq_empty_of_one_notMem`,
  `Papers.arxiv_2508_13917.mem_uOutcomeLuckySpotSet_iff`:
  lucky spot sets, outcomes with fixed lucky spot set `L`, and block-ascent characterization.
* `Papers.arxiv_2508_13917.gapEndSpots`, `Papers.arxiv_2508_13917.unavailableBlockCount`,
  `Papers.arxiv_2508_13917.associatedBars`, `Papers.arxiv_2508_13917.associatedComposition`,
  `Papers.arxiv_2508_13917.associatedComposition_sum`,
  `Papers.arxiv_2508_13917.associatedComposition_length`:
  bar positions and associated weak composition `δ_{u, L}` of `n` (Definition 4.1).
* `Papers.arxiv_2508_13917.underlyingList`, `Papers.arxiv_2508_13917.underlyingPerm`:
  one-line underlying permutation of a vector parking outcome (Definition 4.3).
* `Papers.arxiv_2508_13917.card_uOutcomeLuckySpotSet`,
  `Papers.arxiv_2508_13917.card_uOutcomeLuckySpotSet_eq_natMultinomial`,
  `Papers.arxiv_2508_13917.card_uOutcomeLuckySpotSet_eq_factorial_div`,
  `Papers.arxiv_2508_13917.card_uOutcomeLuckySpotSet_of_nonempty`,
  `Papers.arxiv_2508_13917.card_uOutcomeLuckySpotSet_ite`,
  `Papers.arxiv_2508_13917.erratum_thm_4_5_counterexample`:
  multinomial enumeration of outcomes with lucky spots `L` (Theorem 4.5, `Article.tex:943–960`) and
  genuine counterexample for `u = (1, 2)`, `L = {2}`.
* `Papers.arxiv_2508_13917.example_uLuckySet_1_1_3_3_3_pref_2_1_2_1_1`,
  `Papers.arxiv_2508_13917.example_4_2`, `Papers.arxiv_2508_13917.example_4_4`,
  `Papers.arxiv_2508_13917.example_4_6`, `Papers.arxiv_2508_13917.example_4_7`:
  worked examples from Section 3 (`Article.tex:579–581`) and Section 4 (`Article.tex:924–1016`).

## Source correspondence

* `Article.tex` (`arXiv:2508.13917`):
  - Section 3 (`L579–581`): `example_uLuckySet_1_1_3_3_3_pref_2_1_2_1_1`.
  - Section 4 (`\label{sec:outcomesbyspots}`, `L899–1020`):
    `uLuckySpotSet`, `uOutcomeLuckySpotSet`, `associatedBars`, `associatedComposition`,
    `underlyingList`, `underlyingPerm`, `card_uOutcomeLuckySpotSet`, `example_4_2`, `example_4_4`,
    `example_4_6`, `example_4_7`.

## Formalization Notes

* Theorem 4.5 (`Article.tex:943–947`) states that for any vector `u` of length `n` and subset `L` of
  the entries of `u`, the number of outcomes with lucky spots `L` equals `n! / (δ₁! ⋯ δ_k!)`. When
  `0 < spotCapacity u 1`, every car parking in spot `1` is lucky, so `1 ∈ uLuckySpotSet` for all
  `u`-parking functions (`one_mem_uLuckySpotSet_of_spotCapacity_pos`). For `u = (1, 2)` and
  `L = {2}` (`erratum_thm_4_5_counterexample`), `δ_{u, L} = (1, 1)` gives multinomial `2` whereas
  `uOutcomeLuckySpotSet` is empty (`0`). Requiring `0 < spotCapacity u 1 → 1 ∈ L` (automatic when
  `uOutcomeLuckySpotSet` is nonempty) restores both the multinomial count and the part-count
  formula `k = unavailableBlockCount u + L.card` (`Article.tex:916`).
-/

public section

namespace Papers.arxiv_2508_13917

open Combinatorics

/-! ### Lucky spot sets and outcome sets indexed by lucky spots -/

section LuckySpotSets

/-- The finset of lucky spots of a `u`-parking function `a`, consisting of all parking spots in
which at least one lucky car parks. -/
def uLuckySpotSet {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) : Finset ℕ :=
  (uLuckySet hu_pos hu_mono ha).image (uParkSpotOf hu_pos hu_mono ha)

/-- Definitional unfolding of `uLuckySpotSet`. -/
theorem uLuckySpotSet_def {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) :
    uLuckySpotSet hu_pos hu_mono ha =
      (uLuckySet hu_pos hu_mono ha).image (uParkSpotOf hu_pos hu_mono ha) := by rfl

@[simp, grind =]
theorem mem_uLuckySpotSet {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) (s : ℕ) :
    s ∈ uLuckySpotSet hu_pos hu_mono ha ↔
      ∃ i ∈ uLuckySet hu_pos hu_mono ha, uParkSpotOf hu_pos hu_mono ha i = s := by
  simp [uLuckySpotSet_def]

/-- Because every lucky car parks at its preferred spot, `uLuckySpotSet` also equals the image of
`uLuckySet` under the preference vector `a`. -/
theorem uLuckySpotSet_eq_image_pref {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) :
    uLuckySpotSet hu_pos hu_mono ha = (uLuckySet hu_pos hu_mono ha).image a := by
  rw [uLuckySpotSet_def]
  exact Finset.image_congr fun i hi ↦ (mem_uLuckySet hu_pos hu_mono ha i).mp hi

/-- Every lucky spot of a `u`-parking function is an entry of `u`. -/
theorem uLuckySpotSet_subset_image_u {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) :
    uLuckySpotSet hu_pos hu_mono ha ⊆ Finset.univ.image u := fun s hs ↦ by
  rcases (mem_uLuckySpotSet hu_pos hu_mono ha s).mp hs with ⟨i, _, rfl⟩
  have hpos : 0 < spotCapacity u (uParkSpotOf hu_pos hu_mono ha i) := by
    rw [← card_filter_uParkSpotOf_eq hu_pos hu_mono ha]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  rcases (spotCapacity_pos_iff u _).mp hpos with ⟨j, hj⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩

/-- Whenever spot `1` has positive capacity in `u`, spot `1` belongs to `uLuckySpotSet` for every
`u`-parking function `a`. -/
theorem one_mem_uLuckySpotSet_of_spotCapacity_pos {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    (h1 : 0 < spotCapacity u 1) : 1 ∈ uLuckySpotSet hu_pos hu_mono ha := by
  rw [← card_filter_uParkSpotOf_eq hu_pos hu_mono ha 1, Finset.card_pos] at h1
  rcases h1 with ⟨i, hi⟩
  have hspot : uParkSpotOf hu_pos hu_mono ha i = 1 := (Finset.mem_filter.mp hi).2
  exact (mem_uLuckySpotSet hu_pos hu_mono ha 1).mpr
    ⟨i, mem_uLuckySet_of_uParkSpotOf_eq_one hu_pos hu_mono ha hspot, hspot⟩

/-- The finset of outcomes of `u`-parking functions whose lucky spot set equals `L`. -/
def uOutcomeLuckySpotSet {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (L : Finset ℕ) :
    Finset (Fin (maxSpot u) → Finset (Fin n)) :=
  ((uParkingFunctions u).attach.filter fun a ↦
    uLuckySpotSet hu_pos hu_mono (mem_uParkingFunctions.mp a.2) = L).image fun a ↦
    uOutcome hu_pos hu_mono (mem_uParkingFunctions.mp a.2)

/-- Definitional unfolding of `uOutcomeLuckySpotSet`. -/
theorem uOutcomeLuckySpotSet_def {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (L : Finset ℕ) :
    uOutcomeLuckySpotSet u hu_pos hu_mono L =
      ((uParkingFunctions u).attach.filter fun a ↦
        uLuckySpotSet hu_pos hu_mono (mem_uParkingFunctions.mp a.2) = L).image fun a ↦
        uOutcome hu_pos hu_mono (mem_uParkingFunctions.mp a.2) := by rfl

@[simp, grind =]
theorem mem_uOutcomeLuckySpotSet {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (L : Finset ℕ)
    (B : Fin (maxSpot u) → Finset (Fin n)) :
    B ∈ uOutcomeLuckySpotSet u hu_pos hu_mono L ↔
      ∃ (a : Fin n → ℕ) (ha : IsUParkingFunction u a),
        uLuckySpotSet hu_pos hu_mono ha = L ∧ uOutcome hu_pos hu_mono ha = B := by
  rw [uOutcomeLuckySpotSet_def, Finset.mem_image]
  exact ⟨fun ⟨a, ha, hB⟩ ↦ ⟨a.1, mem_uParkingFunctions.mp a.2, (Finset.mem_filter.mp ha).2, hB⟩,
    fun ⟨a, ha, hL, hB⟩ ↦ ⟨⟨a, mem_uParkingFunctions.mpr ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hL⟩, hB⟩⟩

/-- Every outcome in `uOutcomeLuckySpotSet u hu_pos hu_mono L` belongs to `uOutcomeSpace u`. -/
theorem uOutcomeLuckySpotSet_subset_uOutcomeSpace {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (L : Finset ℕ) :
    uOutcomeLuckySpotSet u hu_pos hu_mono L ⊆ uOutcomeSpace u hu_pos hu_mono := fun B hB ↦ by
  rcases (mem_uOutcomeLuckySpotSet hu_pos hu_mono L B).mp hB with ⟨a, ha, _, rfl⟩
  exact (mem_uOutcomeSpace hu_pos hu_mono _).mpr ⟨a, ha, rfl⟩

/-- If spot `1` has positive capacity in `u` and `1 ∉ L`, no `u`-parking function has lucky spot
set `L`, so `uOutcomeLuckySpotSet u hu_pos hu_mono L` is empty. -/
theorem uOutcomeLuckySpotSet_eq_empty_of_one_notMem {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {L : Finset ℕ}
    (hcap : 0 < spotCapacity u 1) (h1 : 1 ∉ L) :
    uOutcomeLuckySpotSet u hu_pos hu_mono L = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun B hB ↦ by
    rcases (mem_uOutcomeLuckySpotSet hu_pos hu_mono L B).mp hB with ⟨a, ha, rfl, _⟩
    exact h1 (one_mem_uLuckySpotSet_of_spotCapacity_pos hu_pos hu_mono ha hcap)

/-- Block-ascent characterization of `uOutcomeLuckySpotSet`: for `0 < n`, `L ⊆ image u`, and
`0 < spotCapacity u 1 → 1 ∈ L`, an outcome `B ∈ uOutcomeSpace u` arises from a `u`-parking
function with lucky spot set `L` if and only if whenever spot `i + 2` is not in `L`, every car in
spot `i + 1` (`B i`) has smaller index than every car in spot `i + 2` (`B (i + 1)`). -/
theorem mem_uOutcomeLuckySpotSet_iff {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {L : Finset ℕ}
    (hL : L ⊆ Finset.univ.image u) (h1 : 0 < spotCapacity u 1 → 1 ∈ L)
    (B : Fin (maxSpot u) → Finset (Fin n)) :
    B ∈ uOutcomeLuckySpotSet u hu_pos hu_mono L ↔
      B ∈ uOutcomeSpace u hu_pos hu_mono ∧
        ∀ (i : ℕ) (hi : i + 1 < maxSpot u), i + 2 ∉ L →
          ∀ b₁ ∈ B ⟨i, Nat.lt_of_succ_lt hi⟩, ∀ b₂ ∈ B ⟨i + 1, hi⟩, b₁ < b₂ := by
  constructor
  · intro hB
    rcases (mem_uOutcomeLuckySpotSet hu_pos hu_mono L B).mp hB with ⟨a, ha, rfl, rfl⟩
    have hI : uOutcome hu_pos hu_mono ha ∈
        uOutcomeSet u hu_pos hu_mono (uLuckySet hu_pos hu_mono ha) :=
      (mem_uOutcomeSet hu_pos hu_mono _ _).mpr ⟨a, ha, rfl, rfl⟩
    obtain ⟨hBspace, _, hdesc⟩ := (mem_uOutcomeSet_iff hn hu_pos hu_mono _ _).mp hI
    refine ⟨hBspace, fun i hi hnotL b₁ hb₁ b₂ hb₂ ↦ ?_⟩
    have hne : b₁ ≠ b₂ := fun heq ↦ by
      subst heq; rw [mem_uOutcome] at hb₁ hb₂; dsimp only at hb₁ hb₂; omega
    refine (lt_or_gt_of_ne hne).resolve_right fun hgt ↦ hnotL ?_
    exact (mem_uLuckySpotSet hu_pos hu_mono ha (i + 2)).mpr
      ⟨b₂, hdesc i hi b₁ hb₁ b₂ hb₂ hgt, (mem_uOutcome hu_pos hu_mono ha ⟨i + 1, hi⟩ b₂).mp hb₂⟩
  · rintro ⟨hBspace, hasc⟩
    obtain ⟨hBcap, _⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hBspace
    let I := (Finset.univ.filter fun s : Fin (maxSpot u) ↦ s.1 + 1 ∈ L).biUnion B
    have hBI : B ∈ uOutcomeSet u hu_pos hu_mono I := by
      rw [mem_uOutcomeSet_iff hn hu_pos hu_mono I B]
      refine ⟨hBspace, fun b hb ↦ ?_, fun i hi b₁ hb₁ b₂ hb₂ hlt ↦ ?_⟩
      · have hpos : 0 < spotCapacity u 1 :=
          hBcap ⟨0, one_le_maxSpot hn hu_pos⟩ ▸ Finset.card_pos.mpr ⟨b, hb⟩
        exact Finset.mem_biUnion.mpr ⟨⟨0, one_le_maxSpot hn hu_pos⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 hpos⟩, hb⟩
      · have hiL : i + 2 ∈ L :=
          Classical.byContradiction fun hnotL ↦ not_lt_of_gt hlt (hasc i hi hnotL b₁ hb₁ b₂ hb₂)
        exact Finset.mem_biUnion.mpr ⟨⟨i + 1, hi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiL⟩, hb₂⟩
    rcases (mem_uOutcomeSet hu_pos hu_mono I B).mp hBI with ⟨a, ha, hI_eq, hB_eq⟩
    refine (mem_uOutcomeLuckySpotSet hu_pos hu_mono L B).mpr ⟨a, ha, ?_, hB_eq⟩
    ext t; constructor
    · intro ht
      rcases (mem_uLuckySpotSet hu_pos hu_mono ha t).mp ht with ⟨c, hc, rfl⟩
      rcases Finset.mem_biUnion.mp (hI_eq ▸ hc) with ⟨s, hs, hcs⟩
      have hcs' : uParkSpotOf hu_pos hu_mono ha c = s.1 + 1 := by
        rw [← mem_uOutcome hu_pos hu_mono ha s c, hB_eq]; exact hcs
      exact hcs' ▸ (Finset.mem_filter.mp hs).2
    · intro htL
      rcases Finset.mem_image.mp (hL htL) with ⟨j, _, rfl⟩
      let sf : Fin (maxSpot u) := ⟨u j - 1, by have := hu_pos j; have := le_maxSpot u j; omega⟩
      have hsf_eq : sf.1 + 1 = u j := Nat.sub_add_cancel (hu_pos j)
      have hcard_pos : 0 < (B sf).card := by
        rw [hBcap sf, hsf_eq, spotCapacity_pos_iff]; exact ⟨j, rfl⟩
      rcases Finset.card_pos.mp hcard_pos with ⟨c, hcs⟩
      have hcI : c ∈ uLuckySet hu_pos hu_mono ha := hI_eq.symm ▸ Finset.mem_biUnion.mpr
        ⟨sf, Finset.mem_filter.mpr ⟨Finset.mem_univ sf, hsf_eq ▸ htL⟩, hcs⟩
      have hcspot : uParkSpotOf hu_pos hu_mono ha c = u j := by
        rw [← hsf_eq, ← mem_uOutcome hu_pos hu_mono ha sf c, hB_eq]; exact hcs
      exact (mem_uLuckySpotSet hu_pos hu_mono ha (u j)).mpr ⟨c, hcI, hcspot⟩

end LuckySpotSets

/-! ### Associated bar positions and weak composition -/

section AssociatedComposition

/-- Available spots `s ∈ [1, maxSpot u]` immediately preceding a spot `s + 1` absent from `u`
(including `maxSpot u` itself when `0 < n`). -/
def gapEndSpots {n : ℕ} (u : Fin n → ℕ) : Finset ℕ :=
  (Finset.Icc 1 (maxSpot u)).filter fun s ↦
    s ∈ Finset.univ.image u ∧ s + 1 ∉ Finset.univ.image u

/-- Definitional unfolding of `gapEndSpots`. -/
theorem gapEndSpots_def {n : ℕ} (u : Fin n → ℕ) :
    gapEndSpots u =
      (Finset.Icc 1 (maxSpot u)).filter fun s ↦
        s ∈ Finset.univ.image u ∧ s + 1 ∉ Finset.univ.image u := by rfl

@[simp, grind =]
theorem mem_gapEndSpots {n : ℕ} (u : Fin n → ℕ) (s : ℕ) :
    s ∈ gapEndSpots u ↔
      1 ≤ s ∧ s ≤ maxSpot u ∧ s ∈ Finset.univ.image u ∧ s + 1 ∉ Finset.univ.image u := by
  simp [gapEndSpots_def, and_assoc]

/-- Number of maximal contiguous blocks of unavailable spots in `[1, maxSpot u]`, counted by
their left endpoints `s ∉ image u` satisfying `s = 1` or `s - 1 ∈ image u`. -/
def unavailableBlockCount {n : ℕ} (u : Fin n → ℕ) : ℕ :=
  ((Finset.Icc 1 (maxSpot u)).filter fun s ↦
    s ∉ Finset.univ.image u ∧ (s = 1 ∨ s - 1 ∈ Finset.univ.image u)).card

/-- Definitional unfolding of `unavailableBlockCount`. -/
theorem unavailableBlockCount_def {n : ℕ} (u : Fin n → ℕ) :
    unavailableBlockCount u =
      ((Finset.Icc 1 (maxSpot u)).filter fun s ↦
        s ∉ Finset.univ.image u ∧ (s = 1 ∨ s - 1 ∈ Finset.univ.image u)).card := by rfl

/-- Sorted list of bar positions in `{0, ..., n}` separating `u` into sub-intervals according to
`L`: one bar at `0`, one bar after the last `s` for each `s ∈ gapEndSpots u`, and one bar before
the first `ℓ` for each `ℓ ∈ L` with `1 < ℓ` (retaining multiplicity when bars coincide). -/
def associatedBars {n : ℕ} (u : Fin n → ℕ) (L : Finset ℕ) : List ℕ :=
  (({0} : Multiset ℕ) +
    (gapEndSpots u).val.map (fun s ↦ (Finset.univ.filter fun i : Fin n ↦ u i ≤ s).card) +
    (L.filter (1 < ·)).val.map
      (fun ℓ ↦ (Finset.univ.filter fun i : Fin n ↦ u i < ℓ).card)).sort (· ≤ ·)

/-- Definitional unfolding of `associatedBars`. -/
theorem associatedBars_def {n : ℕ} (u : Fin n → ℕ) (L : Finset ℕ) :
    associatedBars u L =
      (({0} : Multiset ℕ) +
        (gapEndSpots u).val.map (fun s ↦ (Finset.univ.filter fun i : Fin n ↦ u i ≤ s).card) +
        (L.filter (1 < ·)).val.map
          (fun ℓ ↦ (Finset.univ.filter fun i : Fin n ↦ u i < ℓ).card)).sort (· ≤ ·) := by rfl

/-- The associated weak composition `δ_{u, L}` of `n`, whose parts are consecutive differences of
`associatedBars u L`. -/
def associatedComposition {n : ℕ} (u : Fin n → ℕ) (L : Finset ℕ) : List ℕ :=
  List.zipWith (fun a b ↦ b - a) (associatedBars u L) (associatedBars u L).tail

/-- Definitional unfolding of `associatedComposition`. -/
theorem associatedComposition_def {n : ℕ} (u : Fin n → ℕ) (L : Finset ℕ) :
    associatedComposition u L =
      List.zipWith (fun a b ↦ b - a) (associatedBars u L) (associatedBars u L).tail := by rfl

/-- `associatedBars u L` is sorted in nondecreasing order. -/
theorem associatedBars_pairwise_le {n : ℕ} (u : Fin n → ℕ) (L : Finset ℕ) :
    (associatedBars u L).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ (· ≤ ·)

/-- Membership characterization for `associatedBars u L`. -/
theorem mem_associatedBars {n : ℕ} (u : Fin n → ℕ) (L : Finset ℕ) (b : ℕ) :
    b ∈ associatedBars u L ↔
      b = 0 ∨
        (∃ s ∈ gapEndSpots u, (Finset.univ.filter fun i : Fin n ↦ u i ≤ s).card = b) ∨
        (∃ ℓ ∈ L, 1 < ℓ ∧ (Finset.univ.filter fun i : Fin n ↦ u i < ℓ).card = b) := by
  rw [associatedBars_def, Multiset.mem_sort]
  simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, or_assoc]
  exact or_congr_right (or_congr_right
    ⟨fun ⟨ℓ, ⟨hℓL, h1⟩, hb⟩ ↦ ⟨ℓ, hℓL, h1, hb⟩, fun ⟨ℓ, hℓL, h1, hb⟩ ↦ ⟨ℓ, ⟨hℓL, h1⟩, hb⟩⟩)

/-- Every bar position in `associatedBars u L` is at most `n`. -/
theorem le_of_mem_associatedBars {n : ℕ} (u : Fin n → ℕ) (L : Finset ℕ)
    {b : ℕ} (hb : b ∈ associatedBars u L) : b ≤ n := by
  rcases (mem_associatedBars u L b).mp hb with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact Nat.zero_le n
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- `associatedBars u L` begins with `0`. -/
theorem associatedBars_eq_zero_cons {n : ℕ} (u : Fin n → ℕ) (L : Finset ℕ) :
    ∃ tl : List ℕ, associatedBars u L = 0 :: tl := by
  let rest : Multiset ℕ :=
    (gapEndSpots u).val.map (fun s ↦ (Finset.univ.filter fun i : Fin n ↦ u i ≤ s).card) +
      (L.filter (1 < ·)).val.map (fun ℓ ↦ (Finset.univ.filter fun i : Fin n ↦ u i < ℓ).card)
  refine ⟨rest.sort (· ≤ ·), ?_⟩
  rw [associatedBars_def, add_assoc, Multiset.singleton_add]
  exact Multiset.sort_cons 0 rest (· ≤ ·) fun _ _ ↦ Nat.zero_le _

/-- When `0 < n` and `u` is positive and monotone, `maxSpot u ∈ gapEndSpots u`. -/
theorem maxSpot_mem_gapEndSpots {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) : maxSpot u ∈ gapEndSpots u := by
  rw [mem_gapEndSpots]
  refine ⟨one_le_maxSpot hn hu_pos, le_rfl,
    Finset.mem_image.mpr ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, Finset.mem_univ _,
      (maxSpot_eq_last hn hu_mono).symm⟩, fun hmem ↦ ?_⟩
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  have := le_maxSpot u i; omega

/-- When `0 < n` and `u` is positive and monotone, `n ∈ associatedBars u L`. -/
theorem length_mem_associatedBars {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (L : Finset ℕ) :
    n ∈ associatedBars u L := by
  rw [mem_associatedBars]
  refine Or.inr (Or.inl ⟨maxSpot u, maxSpot_mem_gapEndSpots hn hu_pos hu_mono, ?_⟩)
  rw [Finset.filter_eq_self.mpr fun i _ ↦ le_maxSpot u i, Finset.card_univ, Fintype.card_fin]

private lemma le_getLast_of_pairwise_le {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) (hne : l ≠ [])
    {x : ℕ} (hx : x ∈ l) : x ≤ l.getLast hne := by
  induction l generalizing x with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    rcases tl with _ | ⟨b, rest⟩
    · simp_all
    · obtain ⟨hab, hrest⟩ := List.pairwise_cons.mp hl
      rw [List.getLast_cons (List.cons_ne_nil b rest)]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (hab b List.mem_cons_self).trans
          (ih hrest (List.cons_ne_nil b rest) List.mem_cons_self)
      · exact ih hrest (List.cons_ne_nil b rest) hx'

private lemma zipWith_sub_sum_of_pairwise_le :
    ∀ (a : ℕ) (l : List ℕ), (a :: l).Pairwise (· ≤ ·) → (hne : l ≠ []) →
      (List.zipWith (fun x y ↦ y - x) (a :: l) l).sum = l.getLast hne - a
  | _, [], _, hne => absurd rfl hne
  | _, [_], _, _ => by simp
  | a, b :: c :: rest, hl, _ => by
    obtain ⟨hab, hbc⟩ := List.pairwise_cons.mp hl
    have hab' : a ≤ b := hab b List.mem_cons_self
    have hble : b ≤ (b :: c :: rest).getLast (List.cons_ne_nil b (c :: rest)) :=
      le_getLast_of_pairwise_le hbc (List.cons_ne_nil b (c :: rest)) List.mem_cons_self
    rw [List.getLast_cons (List.cons_ne_nil c rest)] at hble
    rw [List.zipWith_cons_cons, List.sum_cons,
      zipWith_sub_sum_of_pairwise_le b (c :: rest) hbc (List.cons_ne_nil c rest),
      List.getLast_cons (List.cons_ne_nil c rest)]
    omega

/-- The parts of `associatedComposition u L` sum to `n`, confirming that `δ_{u, L}` is a weak
composition of `n`. -/
theorem associatedComposition_sum {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (L : Finset ℕ) :
    (associatedComposition u L).sum = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine List.sum_eq_zero_iff.mpr fun d hd ↦ ?_
    rcases List.mem_iff_getElem.mp (associatedComposition_def u L ▸ hd) with ⟨k, hk, rfl⟩
    rw [List.getElem_zipWith]
    have hk' : k < (associatedBars u L).tail.length := by
      simp only [List.length_zipWith, List.length_tail] at hk ⊢; omega
    have hle := le_of_mem_associatedBars u L (List.mem_of_mem_tail (List.getElem_mem hk'))
    omega
  · obtain ⟨tl, htl⟩ := associatedBars_eq_zero_cons u L
    have hn_mem : n ∈ 0 :: tl := htl ▸ length_mem_associatedBars hn hu_pos hu_mono L
    have htl_ne : tl ≠ [] := by rintro rfl; simp only [List.mem_singleton] at hn_mem; omega
    have hpair : (0 :: tl).Pairwise (· ≤ ·) := htl ▸ associatedBars_pairwise_le u L
    have hlast_le : tl.getLast htl_ne ≤ n :=
      le_of_mem_associatedBars u L (htl ▸ List.mem_cons_of_mem 0 (List.getLast_mem htl_ne))
    have hn_tl : n ∈ tl := (List.mem_cons.mp hn_mem).resolve_left (Nat.ne_of_gt hn)
    have hle_last : n ≤ tl.getLast htl_ne :=
      le_getLast_of_pairwise_le (List.pairwise_cons.mp hpair).2 htl_ne hn_tl
    rw [associatedComposition_def, htl, List.tail_cons,
      zipWith_sub_sum_of_pairwise_le 0 tl hpair htl_ne]
    omega

/-- Unconditional part-count formula for `associatedComposition u L`: its length equals
`(gapEndSpots u).card + (L.filter (1 < ·)).card`. -/
theorem associatedComposition_length_eq_add {n : ℕ} (u : Fin n → ℕ) (L : Finset ℕ) :
    (associatedComposition u L).length =
      (gapEndSpots u).card + (L.filter (1 < ·)).card := by
  have hbars : (associatedBars u L).length =
      1 + (gapEndSpots u).card + (L.filter (1 < ·)).card := by
    rw [associatedBars_def, Multiset.length_sort, Multiset.card_add, Multiset.card_add,
      Multiset.card_singleton, Multiset.card_map, Multiset.card_map, Finset.card_val,
      Finset.card_val]
  rw [associatedComposition_def, List.length_zipWith, List.length_tail, hbars]; omega

/-- Under `L ⊆ image u` and `0 < spotCapacity u 1 → 1 ∈ L`, the length `k` of
`associatedComposition u L` equals the number of contiguous blocks of unavailable spots plus
`L.card`. -/
theorem associatedComposition_length {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {L : Finset ℕ}
    (hL : L ⊆ Finset.univ.image u) (h1 : 0 < spotCapacity u 1 → 1 ∈ L) :
    (associatedComposition u L).length = unavailableBlockCount u + L.card := by
  rw [associatedComposition_length_eq_add]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hL0 : L = ∅ := Finset.subset_empty.mp (by simpa using hL)
    subst hL0; simp [gapEndSpots_def, unavailableBlockCount_def, maxSpot_def]
  · let Im := Finset.univ.image u
    let starts := (Finset.Icc 1 (maxSpot u)).filter fun s ↦ s ∉ Im ∧ (s = 1 ∨ s - 1 ∈ Im)
    have hbij : ((gapEndSpots u).erase (maxSpot u)).card = (starts.erase 1).card :=
      Finset.card_bij (fun s _ ↦ s + 1)
        (fun s hs ↦ by
          obtain ⟨hsne, hs⟩ := Finset.mem_erase.mp hs
          obtain ⟨hs1, hsM, hsim, hsnext⟩ := (mem_gapEndSpots u s).mp hs
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsnext, Or.inr hsim⟩⟩)
        (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
        (fun t ht ↦ by
          obtain ⟨htne, ht⟩ := Finset.mem_erase.mp ht
          obtain ⟨htIcc, htnot, htor⟩ := Finset.mem_filter.mp ht
          obtain ⟨ht1, htM⟩ := Finset.mem_Icc.mp htIcc
          exact ⟨t - 1, Finset.mem_erase.mpr ⟨by omega, (mem_gapEndSpots u (t - 1)).mpr
            ⟨by omega, by omega, htor.resolve_left htne, by rwa [Nat.sub_add_cancel ht1]⟩⟩,
            Nat.sub_add_cancel ht1⟩)
    have hgap : (gapEndSpots u).card = (starts.erase 1).card + 1 := by
      rw [← hbij, ← Finset.card_erase_add_one (maxSpot_mem_gapEndSpots hn hu_pos hu_mono)]
    have hL_pos : ∀ ℓ ∈ L, 1 ≤ ℓ := fun ℓ hℓ ↦ by
      rcases Finset.mem_image.mp (hL hℓ) with ⟨i, _, rfl⟩; exact hu_pos i
    by_cases h1im : 1 ∈ Im
    · have hstarts_eq : (starts.erase 1).card = unavailableBlockCount u := by
        rw [Finset.erase_eq_of_notMem (by simp [starts, h1im] : 1 ∉ starts)]; rfl
      have h1L : 1 ∈ L := h1 (by simpa [Im, spotCapacity_pos_iff] using h1im)
      have hLfilt : L.filter (1 < ·) = L.erase 1 := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hℓ, _⟩ ↦ ⟨by omega, hℓ⟩, fun ⟨_, hℓ⟩ ↦ ⟨hℓ, by have := hL_pos ℓ hℓ; omega⟩⟩
      have hLcard := Finset.card_erase_add_one h1L
      rw [hgap, hstarts_eq, hLfilt]; omega
    · have hstarts_eq : (starts.erase 1).card + 1 = unavailableBlockCount u :=
        Finset.card_erase_add_one
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, one_le_maxSpot hn hu_pos⟩,
            h1im, Or.inl rfl⟩)
      have hLfilt : L.filter (1 < ·) = L := Finset.filter_eq_self.mpr fun ℓ hℓ ↦ by
        have := hL_pos ℓ hℓ; have : ℓ ≠ 1 := fun heq ↦ h1im (heq ▸ hL hℓ); omega
      rw [hgap, hstarts_eq, hLfilt]

private lemma card_filter_le_eq_succ_iff {n : ℕ} {u : Fin n → ℕ} (hu_mono : Monotone u)
    {m : ℕ} (hm : m + 1 < n) (s : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ u i ≤ s).card = m + 1 ↔
      u ⟨m, Nat.lt_of_succ_lt hm⟩ ≤ s ∧ s < u ⟨m + 1, hm⟩ := by
  constructor
  · intro hcard; refine ⟨?_, ?_⟩
    · by_contra hgt
      have hsub : (Finset.univ.filter fun i : Fin n ↦ u i ≤ s) ⊆
          Finset.Iio ⟨m, Nat.lt_of_succ_lt hm⟩ := fun i hi ↦ by
        rw [Finset.mem_Iio]; by_contra hge
        have := hu_mono (not_lt.mp hge); have := (Finset.mem_filter.mp hi).2; omega
      have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio ⟨m, Nat.lt_of_succ_lt hm⟩)
      change (Finset.univ.filter fun i : Fin n ↦ u i ≤ s).card ≤ m at hle; omega
    · by_contra hle
      have hsup : Finset.Iic ⟨m + 1, hm⟩ ⊆ Finset.univ.filter fun i : Fin n ↦ u i ≤ s :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          (hu_mono (Finset.mem_Iic.mp hi)).trans (not_lt.mp hle)⟩
      have hge := (Fin.card_Iic ⟨m + 1, hm⟩).symm.trans_le (Finset.card_le_card hsup)
      change m + 1 + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ u i ≤ s).card at hge; omega
  · rintro ⟨h1, h2⟩
    have hflt : (Finset.univ.filter fun i : Fin n ↦ u i ≤ s) =
        Finset.Iic ⟨m, Nat.lt_of_succ_lt hm⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
      refine ⟨fun his ↦ ?_, fun hip ↦
        (hu_mono (show i ≤ ⟨m, Nat.lt_of_succ_lt hm⟩ from hip)).trans h1⟩
      by_contra hgt
      have := hu_mono (show (⟨m + 1, hm⟩ : Fin n) ≤ i by change m + 1 ≤ i.1; omega); omega
    rw [hflt, Fin.card_Iic]

private lemma card_filter_lt_eq_succ_iff {n : ℕ} {u : Fin n → ℕ} (hu_mono : Monotone u)
    {m : ℕ} (hm : m + 1 < n) (ℓ : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ u i < ℓ).card = m + 1 ↔
      u ⟨m, Nat.lt_of_succ_lt hm⟩ < ℓ ∧ ℓ ≤ u ⟨m + 1, hm⟩ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · have hflt : (Finset.univ.filter fun i : Fin n ↦ u i < ℓ) =
        Finset.univ.filter fun i : Fin n ↦ u i ≤ ℓ - 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hflt, card_filter_le_eq_succ_iff hu_mono hm (ℓ - 1)]; omega

/-- Interior bar characterization: for `m + 1 < n`, there is no bar at `m + 1` in
`associatedBars u L` if and only if either `u ⟨m, _⟩ = u ⟨m + 1, _⟩` or
`u ⟨m + 1, _⟩ = u ⟨m, _⟩ + 1` with `u ⟨m + 1, _⟩ ∉ L`. -/
theorem notMem_associatedBars_succ_iff {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {L : Finset ℕ}
    (hL : L ⊆ Finset.univ.image u) {m : ℕ} (hm : m + 1 < n) :
    m + 1 ∉ associatedBars u L ↔
      u ⟨m, Nat.lt_of_succ_lt hm⟩ = u ⟨m + 1, hm⟩ ∨
        (u ⟨m + 1, hm⟩ = u ⟨m, Nat.lt_of_succ_lt hm⟩ + 1 ∧ u ⟨m + 1, hm⟩ ∉ L) := by
  have hup_le : u ⟨m, Nat.lt_of_succ_lt hm⟩ ≤ u ⟨m + 1, hm⟩ :=
    hu_mono (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n) ≤ ⟨m + 1, hm⟩ from Nat.le_succ m)
  have hgap_iff :
      (∃ s ∈ gapEndSpots u, (Finset.univ.filter fun i : Fin n ↦ u i ≤ s).card = m + 1) ↔
        u ⟨m, Nat.lt_of_succ_lt hm⟩ + 1 < u ⟨m + 1, hm⟩ := by
    constructor
    · rintro ⟨s, hs, hcard⟩
      obtain ⟨h1, h2⟩ := (card_filter_le_eq_succ_iff hu_mono hm s).mp hcard
      obtain ⟨_, _, _, hsnext⟩ := (mem_gapEndSpots u s).mp hs
      by_contra hle
      have hseq : s + 1 = u ⟨m + 1, hm⟩ := by omega
      exact hsnext (Finset.mem_image.mpr ⟨⟨m + 1, hm⟩, Finset.mem_univ _, hseq.symm⟩)
    · intro hlt
      refine ⟨u ⟨m, Nat.lt_of_succ_lt hm⟩,
        (mem_gapEndSpots u (u ⟨m, Nat.lt_of_succ_lt hm⟩)).mpr ⟨hu_pos _, le_maxSpot u _,
          Finset.mem_image_of_mem u (Finset.mem_univ _), fun hmem ↦ ?_⟩,
        (card_filter_le_eq_succ_iff hu_mono hm _).mpr ⟨le_rfl, by omega⟩⟩
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      by_cases hjm : j.1 ≤ m
      · have := hu_mono (show j ≤ ⟨m, Nat.lt_of_succ_lt hm⟩ from hjm); omega
      · have := hu_mono (show (⟨m + 1, hm⟩ : Fin n) ≤ j by change m + 1 ≤ j.1; omega); omega
  have hL_iff :
      (∃ ℓ ∈ L, 1 < ℓ ∧ (Finset.univ.filter fun i : Fin n ↦ u i < ℓ).card = m + 1) ↔
        u ⟨m, Nat.lt_of_succ_lt hm⟩ < u ⟨m + 1, hm⟩ ∧ u ⟨m + 1, hm⟩ ∈ L := by
    constructor
    · rintro ⟨ℓ, hℓL, _, hcard⟩
      obtain ⟨h1, h2⟩ := (card_filter_lt_eq_succ_iff hu_mono hm ℓ).mp hcard
      rcases Finset.mem_image.mp (hL hℓL) with ⟨j, _, rfl⟩
      have hge : u ⟨m + 1, hm⟩ ≤ u j := by
        by_contra hlt_j
        have hjm : j.1 ≤ m := by
          by_contra hgt_m
          have := hu_mono (show (⟨m + 1, hm⟩ : Fin n) ≤ j by change m + 1 ≤ j.1; omega); omega
        have := hu_mono (show j ≤ ⟨m, Nat.lt_of_succ_lt hm⟩ from hjm); omega
      exact ⟨by omega, le_antisymm h2 hge ▸ hℓL⟩
    · rintro ⟨hlt, hp'L⟩
      exact ⟨u ⟨m + 1, hm⟩, hp'L, lt_of_le_of_lt (hu_pos _) hlt,
        (card_filter_lt_eq_succ_iff hu_mono hm _).mpr ⟨hlt, le_rfl⟩⟩
  rw [mem_associatedBars, hgap_iff, hL_iff]
  constructor
  · intro hnot
    rcases eq_or_lt_of_le hup_le with heq | hlt
    · exact Or.inl heq
    · refine Or.inr ⟨?_, fun hmem ↦ hnot (Or.inr (Or.inr ⟨hlt, hmem⟩))⟩
      have : ¬ u ⟨m, Nat.lt_of_succ_lt hm⟩ + 1 < u ⟨m + 1, hm⟩ :=
        fun h ↦ hnot (Or.inr (Or.inl h))
      omega
  · rintro (heq | ⟨hstep, hnotL⟩) hmem
    · rcases hmem with h0 | hgap | ⟨hlt, _⟩ <;> omega
    · rcases hmem with h0 | hgap | ⟨_, hp'L⟩
      · omega
      · omega
      · exact hnotL hp'L

end AssociatedComposition

/-! ### Underlying list and underlying permutation of an outcome -/

section UnderlyingPermutation

/-- One-line underlying list of a block tuple `B : Fin M → Finset (Fin n)`, obtained by removing
empty blocks and listing each block `B s` in increasing order across `s = 0, ..., M - 1`. -/
def underlyingList {M n : ℕ} (B : Fin M → Finset (Fin n)) : List (Fin n) :=
  (List.finRange M).flatMap fun s ↦ (B s).sort (· ≤ ·)

/-- Definitional unfolding of `underlyingList`. -/
theorem underlyingList_def {M n : ℕ} (B : Fin M → Finset (Fin n)) :
    underlyingList B = (List.finRange M).flatMap fun s ↦ (B s).sort (· ≤ ·) := by rfl

@[simp, grind =]
theorem mem_underlyingList {M n : ℕ} (B : Fin M → Finset (Fin n)) (c : Fin n) :
    c ∈ underlyingList B ↔ ∃ s : Fin M, c ∈ B s := by
  simp [underlyingList_def]

/-- Whenever the blocks of `B : Fin M → Finset (Fin n)` are pairwise disjoint, `underlyingList B`
has no duplicate entries. -/
theorem nodup_underlyingList_of_disjoint {M n : ℕ} {B : Fin M → Finset (Fin n)}
    (hdisj : ∀ s₁ s₂ : Fin M, s₁ ≠ s₂ → Disjoint (B s₁) (B s₂)) : (underlyingList B).Nodup := by
  rw [underlyingList_def, List.nodup_flatMap]
  refine ⟨fun s _ ↦ Finset.sort_nodup (B s) (· ≤ ·), (List.nodup_finRange M).imp fun {s₁ s₂} hne ↦
    List.disjoint_left.mpr fun c hc₁ hc₂ ↦ Finset.disjoint_left.mp (hdisj s₁ s₂ hne)
      ((Finset.mem_sort (· ≤ ·)).mp hc₁) ((Finset.mem_sort (· ≤ ·)).mp hc₂)⟩

/-- For every outcome `B ∈ uOutcomeSpace u hu_pos hu_mono`, `underlyingList B` is duplicate-free. -/
theorem nodup_underlyingList {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u)
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSpace u hu_pos hu_mono) :
    (underlyingList B).Nodup := by
  obtain ⟨_, huniq⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hB
  exact nodup_underlyingList_of_disjoint fun s₁ s₂ hne ↦
    Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne ((huniq c).unique hc₁ hc₂)

/-- For every outcome `B ∈ uOutcomeSpace u hu_pos hu_mono`, `underlyingList B` has length `n`. -/
theorem length_underlyingList {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u)
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSpace u hu_pos hu_mono) :
    (underlyingList B).length = n := by
  obtain ⟨_, huniq⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hB
  have hto : (underlyingList B).toFinset = Finset.univ := by
    ext c; simp only [List.mem_toFinset, mem_underlyingList, Finset.mem_univ, iff_true]
    exact ⟨_, (Classical.choose_spec (huniq c)).1⟩
  rw [← List.toFinset_card_of_nodup (nodup_underlyingList hu_pos hu_mono hB), hto,
    Finset.card_univ, Fintype.card_fin]

/-- Underlying permutation `Equiv.Perm (Fin n)` of an outcome `B ∈ uOutcomeSpace u hu_pos hu_mono`,
mapping `p : Fin n` to the `p`-th entry of `underlyingList B`. -/
noncomputable def underlyingPerm {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u)
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSpace u hu_pos hu_mono) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun p : Fin n ↦
      (underlyingList B)[p.1]'(p.2.trans_eq (length_underlyingList hu_pos hu_mono hB).symm))
    (Finite.injective_iff_bijective.mp fun _ _ heq ↦
      Fin.ext ((nodup_underlyingList hu_pos hu_mono hB).getElem_inj_iff.mp heq))

@[simp]
theorem underlyingPerm_apply {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u)
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSpace u hu_pos hu_mono) (p : Fin n) :
    underlyingPerm hu_pos hu_mono hB p =
      (underlyingList B)[p.1]'(p.2.trans_eq (length_underlyingList hu_pos hu_mono hB).symm) := by
  rfl

private def uSpotFiber {n : ℕ} (u : Fin n → ℕ) (s : Fin (maxSpot u)) : Finset (Fin n) :=
  Finset.univ.filter fun p : Fin n ↦ u p = s.1 + 1

private lemma flatMap_uSpotFiber_eq_finRange {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) :
    ((List.finRange (maxSpot u)).flatMap fun s ↦ (uSpotFiber u s).sort (· ≤ ·)) =
      List.finRange n := by
  let L₁ := (List.finRange (maxSpot u)).flatMap fun s ↦ (uSpotFiber u s).sort (· ≤ ·)
  have hnd₁ : L₁.Nodup :=
    nodup_underlyingList_of_disjoint (B := uSpotFiber u) fun s₁ s₂ hne ↦
      Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne (Fin.ext (by
        have := (Finset.mem_filter.mp hp₁).2; have := (Finset.mem_filter.mp hp₂).2; omega))
  have hto₁ : L₁.toFinset = Finset.univ := by
    ext p
    simp only [L₁, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
      Finset.mem_sort, uSpotFiber, Finset.mem_filter, Finset.mem_univ, iff_true]
    exact ⟨⟨u p - 1, by have := hu_pos p; have := le_maxSpot u p; omega⟩,
      (Nat.sub_add_cancel (hu_pos p)).symm⟩
  have hpair₁ : L₁.Pairwise (· ≤ ·) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun s _ ↦ Finset.pairwise_sort (uSpotFiber u s) (· ≤ ·),
      (List.pairwise_lt_finRange (maxSpot u)).imp fun {s₁ s₂} hlt p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    have hu₁ := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp₁)).2
    have hu₂ := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp₂)).2
    by_contra hgt; have := hu_mono (not_le.mp hgt).le; have : s₁.1 < s₂.1 := hlt; omega
  have hsort₁ : (Finset.univ : Finset (Fin n)).sort (· ≤ ·) = L₁ := by
    rw [← hto₁]; exact (List.toFinset_sort (· ≤ ·) hnd₁).mpr hpair₁
  have hto₂ : (List.finRange n).toFinset = Finset.univ := by ext p; simp
  have hsort₂ : (Finset.univ : Finset (Fin n)).sort (· ≤ ·) = List.finRange n := by
    rw [← hto₂]
    exact (List.toFinset_sort (· ≤ ·) (List.nodup_finRange n)).mpr
      ((List.pairwise_lt_finRange n).imp le_of_lt)
  exact hsort₁.symm.trans hsort₂

private lemma underlyingPerm_of_image_eq {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (π : Equiv.Perm (Fin n))
    (hmono : ∀ p₁ p₂ : Fin n, p₁ < p₂ → u p₁ = u p₂ → π p₁ < π p₂)
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSpace u hu_pos hu_mono)
    (hB_im : ∀ s : Fin (maxSpot u), B s = (uSpotFiber u s).image π) :
    underlyingPerm hu_pos hu_mono hB = π := by
  have hsort_block : ∀ s : Fin (maxSpot u),
      (B s).sort (· ≤ ·) = ((uSpotFiber u s).sort (· ≤ ·)).map π := fun s ↦ by
    have hnd := (Finset.sort_nodup (uSpotFiber u s) (· ≤ ·)).map π.injective
    have hto : (((uSpotFiber u s).sort (· ≤ ·)).map π).toFinset = B s := by ext b; simp [hB_im s]
    have hpair : (((uSpotFiber u s).sort (· ≤ ·)).map π).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
      have hle := List.pairwise_iff_getElem.mp
        (Finset.pairwise_sort (uSpotFiber u s) (· ≤ ·)) i j hi hj hij
      have hne : ((uSpotFiber u s).sort (· ≤ ·))[i] ≠ ((uSpotFiber u s).sort (· ≤ ·))[j] :=
        fun h ↦ Nat.ne_of_lt hij ((Finset.sort_nodup _ (· ≤ ·)).getElem_inj_iff.mp h)
      have hp₁ := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))).2
      have hp₂ := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj))).2
      exact (hmono _ _ (lt_of_le_of_ne hle hne) (hp₁.trans hp₂.symm)).le
    rw [← hto]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpair
  have hlist : underlyingList B = (List.finRange n).map π := by
    calc underlyingList B
        = (List.finRange (maxSpot u)).flatMap
            (fun s ↦ ((uSpotFiber u s).sort (· ≤ ·)).map π) := by
            rw [underlyingList_def]; exact List.flatMap_congr fun s _ ↦ hsort_block s
      _ = ((List.finRange (maxSpot u)).flatMap
            fun s ↦ (uSpotFiber u s).sort (· ≤ ·)).map π := (List.map_flatMap ..).symm
      _ = (List.finRange n).map π := by rw [flatMap_uSpotFiber_eq_finRange hu_pos hu_mono]
  ext p : 1; rw [underlyingPerm_apply]
  have hget : (underlyingList B)[p.1]'(p.2.trans_eq (length_underlyingList hu_pos hu_mono hB).symm)
      = ((List.finRange n).map π)[p.1]'(by simp [p.2]) := by congr 1
  rw [hget, List.getElem_map, List.getElem_finRange]; simp

/-- Every permutation `π : Equiv.Perm (Fin n)` strictly increasing on each constant-value fiber of
`u` is the `underlyingPerm` of an outcome `B ∈ uOutcomeSpace u hu_pos hu_mono`. -/
theorem exists_uOutcomeSpace_underlyingPerm_eq {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (π : Equiv.Perm (Fin n))
    (hmono : ∀ p₁ p₂ : Fin n, p₁ < p₂ → u p₁ = u p₂ → π p₁ < π p₂) :
    ∃ (B : Fin (maxSpot u) → Finset (Fin n)) (hB : B ∈ uOutcomeSpace u hu_pos hu_mono),
      underlyingPerm hu_pos hu_mono hB = π := by
  let B : Fin (maxSpot u) → Finset (Fin n) := fun s ↦ (uSpotFiber u s).image π
  have hB : B ∈ uOutcomeSpace u hu_pos hu_mono := by
    rw [mem_uOutcomeSpace_iff]; refine ⟨fun s ↦ ?_, fun b ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ π.injective, uSpotFiber, spotCapacity_def]
    · let p := π.symm b
      refine ⟨⟨u p - 1, by have := hu_pos p; have := le_maxSpot u p; omega⟩,
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p,
          (Nat.sub_add_cancel (hu_pos p)).symm⟩, π.apply_symm_apply b⟩, fun s hs ↦ ?_⟩
      rcases Finset.mem_image.mp hs with ⟨q, hq, hπq⟩
      have hqp : q = p := π.injective (hπq.trans (π.apply_symm_apply b).symm)
      subst hqp; have := (Finset.mem_filter.mp hq).2; ext; dsimp only; omega
  exact ⟨B, hB, underlyingPerm_of_image_eq hu_pos hu_mono π hmono hB (fun _ ↦ rfl)⟩

private lemma exists_perm_for_outcome {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u)
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSpace u hu_pos hu_mono) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ p₁ p₂ : Fin n, p₁ < p₂ → u p₁ = u p₂ → π p₁ < π p₂) ∧
        (∀ s : Fin (maxSpot u), B s = (uSpotFiber u s).image π) ∧
        underlyingPerm hu_pos hu_mono hB = π := by
  obtain ⟨hBcap, hBuniq⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hB
  let iso : (s : Fin (maxSpot u)) → ↥(uSpotFiber u s) ≃o ↥(B s) := fun s ↦
    ((uSpotFiber u s).orderIsoOfFin ((spotCapacity_def u (s.1 + 1)).symm)).symm.trans
      ((B s).orderIsoOfFin (hBcap s))
  let sf : Fin n → Fin (maxSpot u) :=
    fun p ↦ ⟨u p - 1, by have := hu_pos p; have := le_maxSpot u p; omega⟩
  have hsf_mem : ∀ p : Fin n, p ∈ uSpotFiber u (sf p) := fun p ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Nat.sub_add_cancel (hu_pos p)).symm⟩
  let f : Fin n → Fin n := fun p ↦ (iso (sf p) ⟨p, hsf_mem p⟩).1
  have hf_eq : ∀ (s : Fin (maxSpot u)) (p : Fin n) (hp : p ∈ uSpotFiber u s),
      f p = (iso s ⟨p, hp⟩).1 := fun s p hp ↦ by
    have hs : sf p = s := Fin.ext (by have := (Finset.mem_filter.mp hp).2; dsimp only [sf]; omega)
    cases hs; rfl
  have hf_im : ∀ s : Fin (maxSpot u), B s = (uSpotFiber u s).image f := fun s ↦ by
    ext b; simp only [Finset.mem_image]
    exact ⟨fun hb ↦ let q := (iso s).symm ⟨b, hb⟩
      ⟨q.1, q.2, (hf_eq s q.1 q.2).trans
        (congrArg Subtype.val ((iso s).apply_symm_apply ⟨b, hb⟩))⟩,
      fun ⟨p, hp, hfp⟩ ↦ hfp ▸ hf_eq s p hp ▸ (iso s ⟨p, hp⟩).2⟩
  have hf_surj : Function.Surjective f := fun b ↦ by
    have hb : b ∈ B (Classical.choose (hBuniq b)) := (Classical.choose_spec (hBuniq b)).1
    rcases Finset.mem_image.mp (hf_im _ ▸ hb) with ⟨p, _, hfp⟩; exact ⟨p, hfp⟩
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf_surj)
  have hmono : ∀ p₁ p₂ : Fin n, p₁ < p₂ → u p₁ = u p₂ → π p₁ < π p₂ := fun p₁ p₂ hlt hueq ↦ by
    have hp₂_mem : p₂ ∈ uSpotFiber u (sf p₁) := Finset.mem_filter.mpr
      ⟨Finset.mem_univ p₂, hueq.symm.trans (Nat.sub_add_cancel (hu_pos p₁)).symm⟩
    change f p₁ < f p₂; rw [hf_eq (sf p₁) p₁ (hsf_mem p₁), hf_eq (sf p₁) p₂ hp₂_mem]
    exact (iso (sf p₁)).strictMono hlt
  exact ⟨π, hmono, hf_im, underlyingPerm_of_image_eq hu_pos hu_mono π hmono hB hf_im⟩

/-- For `B ∈ uOutcomeSpace u hu_pos hu_mono`, `underlyingPerm hu_pos hu_mono hB p` belongs to block
`B s` if and only if `u p = s.1 + 1`. -/
theorem underlyingPerm_mem_block_iff {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u)
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSpace u hu_pos hu_mono)
    (p : Fin n) (s : Fin (maxSpot u)) :
    underlyingPerm hu_pos hu_mono hB p ∈ B s ↔ u p = s.1 + 1 := by
  obtain ⟨π, _, him, hπ⟩ := exists_perm_for_outcome hu_pos hu_mono hB
  rw [hπ, him s]
  simp only [Finset.mem_image, π.injective.eq_iff, exists_eq_right, uSpotFiber,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- Within any constant-value fiber of `u`, `underlyingPerm` is strictly increasing. -/
theorem underlyingPerm_lt_of_eq {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u)
    {B : Fin (maxSpot u) → Finset (Fin n)} (hB : B ∈ uOutcomeSpace u hu_pos hu_mono)
    {p₁ p₂ : Fin n} (hp : p₁ < p₂) (hu : u p₁ = u p₂) :
    underlyingPerm hu_pos hu_mono hB p₁ < underlyingPerm hu_pos hu_mono hB p₂ := by
  obtain ⟨π, hmono, _, hπ⟩ := exists_perm_for_outcome hu_pos hu_mono hB
  exact hπ ▸ hmono p₁ p₂ hp hu

/-- Outcomes in `uOutcomeSpace u hu_pos hu_mono` are uniquely determined by their
`underlyingPerm`. -/
theorem eq_of_underlyingPerm_eq {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u)
    {B₁ B₂ : Fin (maxSpot u) → Finset (Fin n)}
    (hB₁ : B₁ ∈ uOutcomeSpace u hu_pos hu_mono) (hB₂ : B₂ ∈ uOutcomeSpace u hu_pos hu_mono)
    (heq : underlyingPerm hu_pos hu_mono hB₁ = underlyingPerm hu_pos hu_mono hB₂) : B₁ = B₂ := by
  funext s; ext b
  let p := (underlyingPerm hu_pos hu_mono hB₁).symm b
  have hb₁ : b = underlyingPerm hu_pos hu_mono hB₁ p :=
    ((underlyingPerm hu_pos hu_mono hB₁).apply_symm_apply b).symm
  have hb₂ : b = underlyingPerm hu_pos hu_mono hB₂ p := heq ▸ hb₁
  conv_lhs => rw [hb₁]
  conv_rhs => rw [hb₂]
  rw [underlyingPerm_mem_block_iff hu_pos hu_mono hB₁,
    underlyingPerm_mem_block_iff hu_pos hu_mono hB₂]

end UnderlyingPermutation

/-! ### Multinomial enumeration of outcomes with fixed lucky spots and counterexample -/

section MainEnumeration

private lemma step_mono_range {n : ℕ} (f : Fin n → Fin n) {a b : ℕ} (hb : b < n)
    (hstep : ∀ m : ℕ, (hm : m + 1 < n) → a ≤ m → m + 1 ≤ b →
      f ⟨m, Nat.lt_of_succ_lt hm⟩ < f ⟨m + 1, hm⟩)
    (hab : a < b) :
    f ⟨a, Nat.lt_trans hab hb⟩ < f ⟨b, hb⟩ := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · exact hstep a hb le_rfl le_rfl
    · exact lt_trans
        (ih (Nat.lt_of_succ_lt hb) (fun m hm ham hmb ↦ hstep m hm ham (Nat.le_succ_of_le hmb)) hlt)
        (hstep b hb (Nat.le_of_lt hlt) le_rfl)

private lemma list_multinomial_nil : ([] : List ℕ).multinomial = 1 := by
  have hsup : ([] : List ℕ).toFinsupp.support = ∅ :=
    Finset.subset_empty.mp (List.toFinsupp_support_subset (l := ([] : List ℕ)))
  rw [List.multinomial, Finsupp.multinomial_eq, hsup, Nat.multinomial_empty]

private lemma list_prod_factorial_pos : ∀ (l : List ℕ), 0 < (l.map Nat.factorial).prod
  | [] => by simp
  | x :: l => Nat.mul_pos (Nat.factorial_pos x) (list_prod_factorial_pos l)

private lemma list_prod_factorial_mul_multinomial :
    ∀ (l : List ℕ), (l.map Nat.factorial).prod * l.multinomial = l.sum.factorial
  | [] => by rw [list_multinomial_nil]; rfl
  | x :: xs => by
    rw [List.map_cons, List.prod_cons, List.multinomial_cons, List.sum_cons]
    calc x.factorial * (xs.map Nat.factorial).prod * ((x + xs.sum).choose x * xs.multinomial)
        = (x + xs.sum).choose x * x.factorial *
            ((xs.map Nat.factorial).prod * xs.multinomial) := by ring
      _ = (x + xs.sum).choose x * x.factorial * xs.sum.factorial := by
          rw [list_prod_factorial_mul_multinomial xs]
      _ = (x + xs.sum).factorial := by
          have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right x xs.sum)
          rwa [Nat.add_sub_cancel_left] at h

private lemma fin_sum_getElem : ∀ (l : List ℕ), (∑ j : Fin l.length, l[j.1]) = l.sum
  | [] => by simp
  | x :: xs => by
    rw [List.sum_cons, ← fin_sum_getElem xs]
    simpa using Fin.sum_univ_succ (fun j : Fin (xs.length + 1) ↦ (x :: xs)[j.1])

private lemma fin_prod_factorial_getElem :
    ∀ (l : List ℕ), (∏ j : Fin l.length, (l[j.1]).factorial) = (l.map Nat.factorial).prod
  | [] => by simp
  | x :: xs => by
    rw [List.map_cons, List.prod_cons, ← fin_prod_factorial_getElem xs]
    simpa using Fin.prod_univ_succ (fun j : Fin (xs.length + 1) ↦ ((x :: xs)[j.1]).factorial)

private lemma list_multinomial_eq_natMultinomial (l : List ℕ) :
    l.multinomial = Nat.multinomial Finset.univ (fun j : Fin l.length ↦ l[j.1]) := by
  have hspec := Nat.multinomial_spec Finset.univ (fun j : Fin l.length ↦ l[j.1])
  rw [fin_sum_getElem l, fin_prod_factorial_getElem l,
    ← list_prod_factorial_mul_multinomial l] at hspec
  exact (Nat.mul_left_cancel (list_prod_factorial_pos l) hspec).symm

private lemma list_multinomial_eq_factorial_div (l : List ℕ) :
    l.multinomial = l.sum.factorial / (l.map Nat.factorial).prod :=
  Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt (list_prod_factorial_pos l))
    (list_prod_factorial_mul_multinomial l)

private lemma eq_on_of_strictMono_image_eq {n : ℕ} {S : Finset (Fin n)} {f g : Fin n → Fin n}
    (hf : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y)
    (hg : ∀ x ∈ S, ∀ y ∈ S, x < y → g x < g y)
    (him : S.image f = S.image g) :
    ∀ x ∈ S, f x = g x := by
  have hmap_sort : ∀ (h : Fin n → Fin n), (∀ x ∈ S, ∀ y ∈ S, x < y → h x < h y) →
      (S.image h).sort (· ≤ ·) = (S.sort (· ≤ ·)).map h := fun h hh ↦ by
    have hlt_pw : ((S.sort (· ≤ ·)).map h).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
      have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort S (· ≤ ·)) i j hi hj hij
      have hne : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] :=
        fun heq ↦ Nat.ne_of_lt hij ((Finset.sort_nodup S (· ≤ ·)).getElem_inj_iff.mp heq)
      exact hh _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
        _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)) (lt_of_le_of_ne hle hne)
    have hnd : ((S.sort (· ≤ ·)).map h).Nodup := hlt_pw.imp ne_of_lt
    have hto : ((S.sort (· ≤ ·)).map h).toFinset = S.image h := by ext z; simp
    rw [← hto]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr (hlt_pw.imp le_of_lt)
  have heq_list : (S.sort (· ≤ ·)).map f = (S.sort (· ≤ ·)).map g := by
    rw [← hmap_sort f hf, him, hmap_sort g hg]
  intro x hx
  rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx) with ⟨i, hi, rfl⟩
  have hget : ((S.sort (· ≤ ·)).map f)[i]'(by rw [List.length_map]; exact hi) =
      ((S.sort (· ≤ ·)).map g)[i]'(by rw [List.length_map]; exact hi) := by simp only [heq_list]
  simpa only [List.getElem_map] using hget

/-- Count of permutations of `Fin n` that are strictly increasing between adjacent bars of a
monotone bar list `bs` starting at `0` and ending at `n`. -/
private theorem card_perms_between_bars {n : ℕ} {bs : List ℕ}
    (hpair : bs.Pairwise (· ≤ ·)) (hle_n : ∀ b ∈ bs, b ≤ n) (hlen_ge : 2 ≤ bs.length)
    (hhead : bs[0]'(by omega) = 0) (hlast : bs[bs.length - 1]'(by omega) = n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      ∀ (p : Fin n) (hp : p.1 + 1 < n), p.1 + 1 ∉ bs → π p < π ⟨p.1 + 1, hp⟩).card =
      (List.zipWith (fun a b ↦ b - a) bs bs.tail).multinomial := by
  classical
  let k := bs.length - 1
  let lo : Fin k → ℕ := fun r ↦ bs[r.1]'(by omega)
  let hi : Fin k → ℕ := fun r ↦ bs[r.1 + 1]'(by omega)
  let d : Fin k → ℕ := fun r ↦ hi r - lo r
  let interval : Fin k → Finset (Fin n) :=
    fun r ↦ Finset.univ.filter fun i : Fin n ↦ lo r ≤ i.1 ∧ i.1 < hi r
  have hbs_mono : ∀ ⦃a b : ℕ⦄ (ha : a < bs.length) (hb : b < bs.length),
      a ≤ b → bs[a] ≤ bs[b] := fun a b ha hb hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair a b ha hb hlt
  have hhi_le_n : ∀ r : Fin k, hi r ≤ n := fun r ↦ hle_n _ (List.getElem_mem _)
  have hint_card : ∀ r : Fin k, (interval r).card = d r := fun r ↦ by
    rw [Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi' ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi').2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 (hhi_le_n r)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩), Nat.card_Ico]
  have hint_disj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (interval r₁) (interval r₂) :=
    fun r₁ r₂ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hi₁).2
      obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hi₂).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : hi r₁ ≤ lo r₂ := hbs_mono (by omega) (by omega) (by omega); omega
      · have hle : hi r₂ ≤ lo r₁ := hbs_mono (by omega) (by omega) (by omega); omega
  have hint_cover : ∀ i : Fin n, ∃ r : Fin k, i ∈ interval r := fun i ↦ by
    let S := Finset.univ.filter fun t : Fin bs.length ↦ i.1 < bs[t.1]
    have hS : S.Nonempty := ⟨⟨bs.length - 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hlast]; exact i.2⟩⟩
    let s := S.min' hS
    have hs_gt : i.1 < bs[s.1] := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hs_pos : 0 < s.1 := by
      by_contra h0; have hs0 : s.1 = 0 := by omega
      have : bs[s.1] = 0 := by simp [hs0, hhead]
      omega
    let r : Fin k := ⟨s.1 - 1, by have := s.2; omega⟩
    have hr_le : lo r ≤ i.1 := by
      by_contra hlt; push Not at hlt
      have hmin := S.min'_le ⟨r.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      change s.1 ≤ r.1 at hmin; dsimp only [r] at hmin; omega
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr_le, ?_⟩⟩
    dsimp only [hi, r]; simpa [Nat.sub_add_cancel hs_pos] using hs_gt
  have hint_biUnion : Finset.univ.biUnion interval = Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact hint_cover i
  have hd_sum : ∑ r : Fin k, d r = (Finset.univ : Finset (Fin n)).card := by
    simp only [← hint_card]
    rw [← Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ hint_disj r₁ r₂ hne), hint_biUnion]
  have hperm_eq :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        ∀ (p : Fin n) (hp : p.1 + 1 < n), p.1 + 1 ∉ bs → π p < π ⟨p.1 + 1, hp⟩) =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        ∀ r : Fin k, ∀ i₁ ∈ interval r, ∀ i₂ ∈ interval r, i₁ < i₂ → π i₁ < π i₂) := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · intro hstep r i₁ hi₁ i₂ hi₂ hlt
      obtain ⟨h1a, _⟩ := (Finset.mem_filter.mp hi₁).2
      obtain ⟨_, h2b⟩ := (Finset.mem_filter.mp hi₂).2
      refine step_mono_range π i₂.2
        (fun m hm ham hmb ↦ hstep ⟨m, Nat.lt_of_succ_lt hm⟩ hm fun hmem ↦ ?_) hlt
      rcases List.mem_iff_getElem.mp hmem with ⟨t, ht, hbst⟩
      dsimp only at hbst
      by_cases htr : t ≤ r.1
      · have hle : bs[t] ≤ lo r := hbs_mono ht (by omega) htr; omega
      · have hle : hi r ≤ bs[t] := hbs_mono (by omega) ht (by omega); omega
    · intro hint p hp hnotmem
      obtain ⟨r, hr⟩ := hint_cover p
      obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hr).2
      have hne_hi : p.1 + 1 ≠ hi r := fun heq ↦ hnotmem (heq ▸ List.getElem_mem _)
      have hp1_in : (⟨p.1 + 1, hp⟩ : Fin n) ∈ interval r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
      exact hint r p hr ⟨p.1 + 1, hp⟩ hp1_in (Nat.lt_succ_self p.1)
  rw [hperm_eq]
  have hbij :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        ∀ r : Fin k, ∀ i₁ ∈ interval r, ∀ i₂ ∈ interval r, i₁ < i₂ → π i₁ < π i₂).card =
      (Finset.univ.filter fun D : Fin k → Finset (Fin n) ↦
        (∀ r : Fin k, (D r).card = d r) ∧
          (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (D r₁) (D r₂)) ∧
          (Finset.univ.biUnion D = Finset.univ)).card := by
    refine Finset.card_bij (fun π _ r ↦ (interval r).image π)
      (fun π _ ↦ ?_) (fun π₁ hπ₁ π₂ hπ₂ heq ↦ ?_) (fun D hD ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun r ↦ (Finset.card_image_of_injective _ π.injective).trans (hint_card r),
        fun r₁ r₂ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
          rcases Finset.mem_image.mp hx₁ with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨b, hb, hab⟩
          exact Finset.disjoint_left.mp (hint_disj r₁ r₂ hne) ha (π.injective hab ▸ hb), ?_⟩
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, iff_true]
      obtain ⟨r, hr⟩ := hint_cover (π.symm x)
      exact ⟨r, π.symm x, hr, π.apply_symm_apply x⟩
    · ext i : 1; obtain ⟨r, hr⟩ := hint_cover i
      exact eq_on_of_strictMono_image_eq
        ((Finset.mem_filter.mp hπ₁).2 r) ((Finset.mem_filter.mp hπ₂).2 r) (congrFun heq r) i hr
    · obtain ⟨hDcard, _, hDbi⟩ := (Finset.mem_filter.mp hD).2
      let rOf : Fin n → Fin k := fun i ↦ Classical.choose (hint_cover i)
      have hrOf_mem : ∀ i : Fin n, i ∈ interval (rOf i) :=
        fun i ↦ Classical.choose_spec (hint_cover i)
      have hrOf_eq : ∀ (r : Fin k) {i : Fin n}, i ∈ interval r → rOf i = r :=
        fun r {i} hi' ↦ Classical.byContradiction fun hne ↦
          Finset.disjoint_left.mp (hint_disj (rOf i) r hne) (hrOf_mem i) hi'
      let iso : (r : Fin k) → ↥(interval r) ≃o ↥(D r) := fun r ↦
        ((interval r).orderIsoOfFin (hint_card r)).symm.trans ((D r).orderIsoOfFin (hDcard r))
      let f : Fin n → Fin n := fun i ↦ (iso (rOf i) ⟨i, hrOf_mem i⟩).1
      have hf_eq : ∀ (r : Fin k) (i : Fin n) (hi' : i ∈ interval r),
          f i = (iso r ⟨i, hi'⟩).1 := fun r i hi' ↦ by cases hrOf_eq r hi'; rfl
      have hf_im : ∀ r : Fin k, (interval r).image f = D r := fun r ↦ by
        ext y; simp only [Finset.mem_image]
        exact ⟨fun ⟨i, hi', hfy⟩ ↦ hfy ▸ hf_eq r i hi' ▸ (iso r ⟨i, hi'⟩).2, fun hy ↦
          let x := (iso r).symm ⟨y, hy⟩
          ⟨x.1, x.2, (hf_eq r x.1 x.2).trans
            (congrArg Subtype.val ((iso r).apply_symm_apply ⟨y, hy⟩))⟩⟩
      have hf_surj : Function.Surjective f := fun y ↦ by
        rcases Finset.mem_biUnion.mp (hDbi.symm ▸ Finset.mem_univ y) with ⟨r, _, hyr⟩
        rcases Finset.mem_image.mp (hf_im r ▸ hyr) with ⟨i, _, hfi⟩; exact ⟨i, hfi⟩
      let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf_surj)
      refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r i₁ hi₁ i₂ hi₂ hlt ↦ ?_⟩,
        funext hf_im⟩
      change f i₁ < f i₂; rw [hf_eq r i₁ hi₁, hf_eq r i₂ hi₂]; exact (iso r).strictMono hlt
  rw [hbij, card_orderedPartitions_eq_multinomial k Finset.univ d hd_sum]
  let comp := List.zipWith (fun a b ↦ b - a) bs bs.tail
  have hcomp_len : comp.length = k := by
    simp only [comp, List.length_zipWith, List.length_tail, k]; omega
  rw [list_multinomial_eq_natMultinomial comp]
  have hcast : ∀ (k' : ℕ) (hk' : comp.length = k') (d' : Fin k' → ℕ),
      (∀ j : Fin comp.length, comp[j.1] = d' ⟨j.1, hk' ▸ j.2⟩) →
      Nat.multinomial Finset.univ d' =
        Nat.multinomial Finset.univ (fun j : Fin comp.length ↦ comp[j.1]) := by
    rintro _ rfl d' hd'; exact Nat.multinomial_congr fun j _ ↦ (hd' j).symm
  exact hcast k hcomp_len d fun j ↦ by simp [comp, d, lo, hi]

/-- Repaired enumeration of outcomes with lucky spot set `L`: for positive monotone `u`,
`L ⊆ image u`, and `0 < spotCapacity u 1 → 1 ∈ L`, the number of outcomes of `u`-parking
functions with lucky spot set `L` equals the multinomial coefficient of
`associatedComposition u L`. -/
theorem card_uOutcomeLuckySpotSet {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {L : Finset ℕ}
    (hL : L ⊆ Finset.univ.image u) (h1 : 0 < spotCapacity u 1 → 1 ∈ L) :
    (uOutcomeLuckySpotSet u hu_pos hu_mono L).card =
      (associatedComposition u L).multinomial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hL0 : L = ∅ := Finset.subset_empty.mp (by simpa using hL)
    have hM0 : maxSpot u = 0 := by simp [maxSpot_def]
    subst hL0
    have hbars : associatedBars u ∅ = [0] := by simp [associatedBars_def, gapEndSpots_def]
    have hcomp : associatedComposition u ∅ = [] := by simp [associatedComposition_def, hbars]
    have ha0 : IsUParkingFunction u Fin.elim0 :=
      isUParkingFunction_iff.mpr ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    have hout_eq : uOutcomeLuckySpotSet u hu_pos hu_mono ∅ = {uOutcome hu_pos hu_mono ha0} := by
      ext B; simp only [mem_uOutcomeLuckySpotSet, Finset.mem_singleton]
      exact ⟨fun ⟨_, _, _, hB⟩ ↦ hB ▸ funext fun s ↦ (hM0 ▸ s).elim0,
        fun hB ↦ ⟨Fin.elim0, ha0, by ext t; simp [uLuckySpotSet_def, uLuckySet_def], hB.symm⟩⟩
    rw [hout_eq, Finset.card_singleton, hcomp, list_multinomial_nil]
  · let ValidPerms : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        ∀ (p : Fin n) (hp : p.1 + 1 < n), p.1 + 1 ∉ associatedBars u L → π p < π ⟨p.1 + 1, hp⟩
    have hbij_perm : (uOutcomeLuckySpotSet u hu_pos hu_mono L).card = ValidPerms.card := by
      refine Finset.card_bij
        (fun B hB ↦ underlyingPerm hu_pos hu_mono
          (uOutcomeLuckySpotSet_subset_uOutcomeSpace u hu_pos hu_mono L hB))
        (fun B hB ↦ ?_)
        (fun B₁ hB₁ B₂ hB₂ heq ↦ eq_of_underlyingPerm_eq hu_pos hu_mono
          (uOutcomeLuckySpotSet_subset_uOutcomeSpace u hu_pos hu_mono L hB₁)
          (uOutcomeLuckySpotSet_subset_uOutcomeSpace u hu_pos hu_mono L hB₂) heq)
        (fun π hπ ↦ ?_)
      · obtain ⟨hBspace, hasc⟩ := (mem_uOutcomeLuckySpotSet_iff hn hu_pos hu_mono hL h1 B).mp hB
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp hnotbar ↦ ?_⟩
        rcases (notMem_associatedBars_succ_iff hu_pos hu_mono hL hp).mp hnotbar with
          hueq | ⟨hustep, hnotL⟩
        · exact underlyingPerm_lt_of_eq hu_pos hu_mono hBspace (Nat.lt_succ_self p.1) hueq
        · let p' : Fin n := ⟨p.1 + 1, hp⟩
          have hp1 : 1 ≤ u p := hu_pos p
          have hp'M : u p' ≤ maxSpot u := le_maxSpot u p'
          have hustep' : u p' = u p + 1 := hustep
          have hi_lt : (u p - 1) + 1 < maxSpot u := by omega
          have hb₁ : underlyingPerm hu_pos hu_mono hBspace p ∈
              B ⟨u p - 1, Nat.lt_of_succ_lt hi_lt⟩ :=
            (underlyingPerm_mem_block_iff hu_pos hu_mono hBspace p _).mpr
              (Nat.sub_add_cancel hp1).symm
          have hb₂ : underlyingPerm hu_pos hu_mono hBspace p' ∈ B ⟨(u p - 1) + 1, hi_lt⟩ :=
            (underlyingPerm_mem_block_iff hu_pos hu_mono hBspace p' _).mpr (by
              dsimp only; rw [Nat.sub_add_cancel hp1]; exact hustep')
          have hnotL' : (u p - 1) + 2 ∉ L := by
            have : (u p - 1) + 2 = u p' := by omega
            rwa [this]
          exact hasc (u p - 1) hi_lt hnotL' _ hb₁ _ hb₂
      · have hπstep := (Finset.mem_filter.mp hπ).2
        have hπ_fiber : ∀ p₁ p₂ : Fin n, p₁ < p₂ → u p₁ = u p₂ → π p₁ < π p₂ :=
          fun p₁ p₂ hlt hueq ↦
            step_mono_range π p₂.2 (fun m hm ham hmb ↦ hπstep ⟨m, Nat.lt_of_succ_lt hm⟩ hm (by
              rw [notMem_associatedBars_succ_iff hu_pos hu_mono hL hm]
              refine Or.inl (le_antisymm
                (hu_mono (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n) ≤ ⟨m + 1, hm⟩ from
                  Nat.le_succ m)) ?_)
              calc u ⟨m + 1, hm⟩ ≤ u p₂ := hu_mono (show ⟨m + 1, hm⟩ ≤ p₂ from hmb)
                _ = u p₁ := hueq.symm
                _ ≤ u ⟨m, Nat.lt_of_succ_lt hm⟩ :=
                    hu_mono (show p₁ ≤ ⟨m, Nat.lt_of_succ_lt hm⟩ from ham))) hlt
        obtain ⟨B, hBspace, hBπ⟩ :=
          exists_uOutcomeSpace_underlyingPerm_eq hu_pos hu_mono π hπ_fiber
        have hBL : B ∈ uOutcomeLuckySpotSet u hu_pos hu_mono L := by
          rw [mem_uOutcomeLuckySpotSet_iff hn hu_pos hu_mono hL h1]
          refine ⟨hBspace, fun i hi hnotL b₁ hb₁ b₂ hb₂ ↦ ?_⟩
          let p₁ := (underlyingPerm hu_pos hu_mono hBspace).symm b₁
          let p₂ := (underlyingPerm hu_pos hu_mono hBspace).symm b₂
          have hb₁_eq : underlyingPerm hu_pos hu_mono hBspace p₁ = b₁ :=
            (underlyingPerm hu_pos hu_mono hBspace).apply_symm_apply b₁
          have hb₂_eq : underlyingPerm hu_pos hu_mono hBspace p₂ = b₂ :=
            (underlyingPerm hu_pos hu_mono hBspace).apply_symm_apply b₂
          have hu₁ : u p₁ = i + 1 :=
            (underlyingPerm_mem_block_iff hu_pos hu_mono hBspace p₁ _).mp (hb₁_eq.symm ▸ hb₁)
          have hu₂ : u p₂ = i + 2 :=
            (underlyingPerm_mem_block_iff hu_pos hu_mono hBspace p₂ _).mp (hb₂_eq.symm ▸ hb₂)
          have hp₁₂ : p₁ < p₂ := by by_contra hge; have := hu_mono (not_lt.mp hge); omega
          rw [← hb₁_eq, ← hb₂_eq, hBπ]
          refine step_mono_range π p₂.2
            (fun m hm ham hmb ↦ hπstep ⟨m, Nat.lt_of_succ_lt hm⟩ hm ?_) hp₁₂
          rw [notMem_associatedBars_succ_iff hu_pos hu_mono hL hm]
          have h1_le : i + 1 ≤ u ⟨m, Nat.lt_of_succ_lt hm⟩ :=
            hu₁ ▸ hu_mono (show p₁ ≤ ⟨m, Nat.lt_of_succ_lt hm⟩ from ham)
          have h2_le : u ⟨m + 1, hm⟩ ≤ i + 2 :=
            hu₂ ▸ hu_mono (show ⟨m + 1, hm⟩ ≤ p₂ from hmb)
          rcases eq_or_lt_of_le (hu_mono
            (show (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n) ≤ ⟨m + 1, hm⟩ from Nat.le_succ m)) with
              heq | hlt
          · exact Or.inl heq
          · refine Or.inr ⟨by omega, ?_⟩
            have heq₂ : u ⟨m + 1, hm⟩ = i + 2 := by omega
            rwa [heq₂]
        exact ⟨B, hBL, hBπ⟩
    rw [hbij_perm, associatedComposition_def]
    obtain ⟨tl, htl⟩ := associatedBars_eq_zero_cons u L
    have hn_mem : n ∈ 0 :: tl := htl ▸ length_mem_associatedBars hn hu_pos hu_mono L
    have htl_ne : tl ≠ [] := by rintro rfl; simp only [List.mem_singleton] at hn_mem; omega
    have hlen_ge : 2 ≤ (associatedBars u L).length := by
      rw [htl, List.length_cons]; have := List.length_pos_of_ne_nil htl_ne; omega
    have hhead : (associatedBars u L)[0]'(by omega) = 0 := by simp [htl]
    have hpair := associatedBars_pairwise_le u L
    have hn_tl : n ∈ tl := (List.mem_cons.mp hn_mem).resolve_left (Nat.ne_of_gt hn)
    have hlast_eq : tl.getLast htl_ne = n := le_antisymm
      (le_of_mem_associatedBars u L (htl ▸ List.mem_cons_of_mem 0 (List.getLast_mem htl_ne)))
      (le_getLast_of_pairwise_le (List.pairwise_cons.mp (htl ▸ hpair)).2 htl_ne hn_tl)
    have hbars_ne : associatedBars u L ≠ [] := by rw [htl]; exact List.cons_ne_nil _ _
    have hlast : (associatedBars u L)[(associatedBars u L).length - 1]'(by omega) = n := by
      rw [← List.getLast_eq_getElem hbars_ne]; simpa [htl, htl_ne] using hlast_eq
    exact card_perms_between_bars hpair (fun _ hb ↦ le_of_mem_associatedBars u L hb)
      hlen_ge hhead hlast

/-- Indexed `Nat.multinomial` formulation of `card_uOutcomeLuckySpotSet` over
`Fin (associatedComposition u L).length`. -/
theorem card_uOutcomeLuckySpotSet_eq_natMultinomial {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {L : Finset ℕ}
    (hL : L ⊆ Finset.univ.image u) (h1 : 0 < spotCapacity u 1 → 1 ∈ L) :
    (uOutcomeLuckySpotSet u hu_pos hu_mono L).card =
      Nat.multinomial Finset.univ
        (fun j : Fin (associatedComposition u L).length ↦ (associatedComposition u L)[j.1]) := by
  rw [card_uOutcomeLuckySpotSet u hu_pos hu_mono hL h1, list_multinomial_eq_natMultinomial]

/-- Explicit factorial-quotient formulation `n! / (δ₁! ⋯ δ_k!)` of
`card_uOutcomeLuckySpotSet`. -/
theorem card_uOutcomeLuckySpotSet_eq_factorial_div {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {L : Finset ℕ}
    (hL : L ⊆ Finset.univ.image u) (h1 : 0 < spotCapacity u 1 → 1 ∈ L) :
    (uOutcomeLuckySpotSet u hu_pos hu_mono L).card =
      n.factorial / ((associatedComposition u L).map Nat.factorial).prod := by
  rw [card_uOutcomeLuckySpotSet u hu_pos hu_mono hL h1,
    list_multinomial_eq_factorial_div, associatedComposition_sum hu_pos hu_mono L]

/-- Whenever `uOutcomeLuckySpotSet u hu_pos hu_mono L` is nonempty (i.e. `L` is the lucky spot set
of at least one `u`-parking function), its cardinality equals
`(associatedComposition u L).multinomial`. -/
theorem card_uOutcomeLuckySpotSet_of_nonempty {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {L : Finset ℕ}
    (hne : (uOutcomeLuckySpotSet u hu_pos hu_mono L).Nonempty) :
    (uOutcomeLuckySpotSet u hu_pos hu_mono L).card =
      (associatedComposition u L).multinomial := by
  rcases hne with ⟨B, hB⟩
  rcases (mem_uOutcomeLuckySpotSet hu_pos hu_mono L B).mp hB with ⟨a, ha, rfl, _⟩
  exact card_uOutcomeLuckySpotSet u hu_pos hu_mono
    (uLuckySpotSet_subset_image_u hu_pos hu_mono ha)
    (one_mem_uLuckySpotSet_of_spotCapacity_pos hu_pos hu_mono ha)

/-- Unconditional outcome count valid for every subset `L ⊆ image u`: the count vanishes if spot
`1` is available (`0 < spotCapacity u 1`) and `1 ∉ L`, and equals
`(associatedComposition u L).multinomial` otherwise. -/
theorem card_uOutcomeLuckySpotSet_ite {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {L : Finset ℕ}
    (hL : L ⊆ Finset.univ.image u) :
    (uOutcomeLuckySpotSet u hu_pos hu_mono L).card =
      if 0 < spotCapacity u 1 ∧ 1 ∉ L then 0 else (associatedComposition u L).multinomial := by
  split_ifs with h
  · rw [uOutcomeLuckySpotSet_eq_empty_of_one_notMem u hu_pos hu_mono h.1 h.2, Finset.card_empty]
  · refine card_uOutcomeLuckySpotSet u hu_pos hu_mono hL fun hcap ↦ ?_
    by_contra hnot1; exact h ⟨hcap, hnot1⟩

private lemma finset_val_eq_coe_of_nodup {α : Type*} {S : Finset α} {l : List α}
    (hnd : l.Nodup) (hmem : ∀ x, x ∈ S ↔ x ∈ l) : S.val = (l : Multiset α) := by
  classical
  have hto : l.toFinset = S := by ext x; simp [hmem]
  rw [← hto, List.toFinset_val, List.dedup_eq_self.mpr hnd]

private lemma list_toFinset_sup_nat {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (xs : List α), xs.toFinset.sup f = (xs.map f).foldr max 0
  | [] => by simp
  | x :: xs => by rw [List.toFinset_cons, Finset.sup_insert, list_toFinset_sup_nat f xs]; rfl

private lemma associatedBars_eq_of_list {n : ℕ} (u : Fin n → ℕ) (L : Finset ℕ)
    (lL bs : List ℕ) (hnd : lL.Nodup) (hL : ∀ x, x ∈ L ↔ x ∈ lL) (hpw : bs.Pairwise (· ≤ ·))
    (hcnt :
      let vals := (List.finRange n).map u
      let M := vals.foldr max 0
      let gaps := (List.range (M + 1)).filter fun s ↦ decide (1 ≤ s ∧ s ∈ vals ∧ s + 1 ∉ vals)
      let raw := 0 :: (gaps.map
          (fun s ↦ ((List.finRange n).filter fun i ↦ decide (u i ≤ s)).length) ++
        (lL.filter fun ℓ ↦ decide (1 < ℓ)).map
          (fun ℓ ↦ ((List.finRange n).filter fun i ↦ decide (u i < ℓ)).length))
      (raw ++ bs).all (fun x ↦ raw.count x == bs.count x) = true) :
    associatedBars u L = bs := by
  let vals := (List.finRange n).map u
  let M := vals.foldr max 0
  let gaps := (List.range (M + 1)).filter fun s ↦ decide (1 ≤ s ∧ s ∈ vals ∧ s + 1 ∉ vals)
  let raw := 0 :: (gaps.map
      (fun s ↦ ((List.finRange n).filter fun i ↦ decide (u i ≤ s)).length) ++
    (lL.filter fun ℓ ↦ decide (1 < ℓ)).map
      (fun ℓ ↦ ((List.finRange n).filter fun i ↦ decide (u i < ℓ)).length))
  have hM : maxSpot u = M := by
    have huniv : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [maxSpot_def, ← huniv, list_toFinset_sup_nat]
  have hcard_flt : ∀ (P : Fin n → Prop) [DecidablePred P],
      (Finset.univ.filter P).card = ((List.finRange n).filter fun i ↦ decide (P i)).length :=
    fun P _ ↦ by
      have hto : ((List.finRange n).filter fun i ↦ decide (P i)).toFinset =
          Finset.univ.filter P := by ext i; simp
      rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  have hgap_val : (gapEndSpots u).val = (gaps : Multiset ℕ) := by
    refine finset_val_eq_coe_of_nodup (List.nodup_range.filter _) fun s ↦ ?_
    simp only [mem_gapEndSpots, hM, gaps, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
      decide_eq_true_eq, vals, List.mem_map, List.mem_finRange, true_and, Finset.mem_image,
      Finset.mem_univ]
    tauto
  have hL_val : (L.filter (1 < ·)).val = ((lL.filter fun ℓ ↦ decide (1 < ℓ)) : Multiset ℕ) :=
    finset_val_eq_coe_of_nodup (hnd.filter _) fun ℓ ↦ by simp [hL]
  have hcoe : (associatedBars u L : Multiset ℕ) = (raw : Multiset ℕ) := by
    rw [associatedBars_def, Multiset.sort_eq, hgap_val, hL_val]; simp [raw, hcard_flt]
  have hperm_rb : List.Perm raw bs := List.perm_iff_count.mpr fun x ↦ by
    by_cases hx : x ∈ raw ++ bs
    · exact beq_iff_eq.mp (List.all_eq_true.mp hcnt x hx)
    · rw [List.mem_append, not_or] at hx
      rw [List.count_eq_zero_of_not_mem hx.1, List.count_eq_zero_of_not_mem hx.2]
  exact ((Multiset.coe_eq_coe.mp hcoe).trans hperm_rb).eq_of_pairwise'
    (associatedBars_pairwise_le u L) hpw

/-- Genuine counterexample when `0 < spotCapacity u 1` and `1 ∉ L`: for `n = 2`, `u = ![1, 2]`,
and `L = {2}`, `L` is a nonempty subset of the entries of `u` with associated composition `[1, 1]`
and multinomial `2`, yet `uOutcomeLuckySpotSet` has cardinality `0 ≠ 2`. -/
theorem erratum_thm_4_5_counterexample :
    let u : Fin 2 → ℕ := ![1, 2]
    let L : Finset ℕ := {2}
    ∃ (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u),
      L ⊆ Finset.univ.image u ∧ L.Nonempty ∧
        associatedComposition u L = [1, 1] ∧
        (associatedComposition u L).multinomial = 2 ∧
        (uOutcomeLuckySpotSet u hu_pos hu_mono L).card = 0 ∧
        (uOutcomeLuckySpotSet u hu_pos hu_mono L).card ≠
          (associatedComposition u L).multinomial := by
  dsimp only
  have hu_pos : ∀ i : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) i := by decide
  have hu_mono : Monotone (![1, 2] : Fin 2 → ℕ) := by decide
  have hbars : associatedBars (![1, 2] : Fin 2 → ℕ) {2} = [0, 1, 2] :=
    associatedBars_eq_of_list ![1, 2] {2} [2] [0, 1, 2]
      (by decide) (by simp) (by decide) (by decide)
  have hcomp : associatedComposition (![1, 2] : Fin 2 → ℕ) {2} = [1, 1] := by
    rw [associatedComposition_def, hbars]; rfl
  have hmult : (associatedComposition (![1, 2] : Fin 2 → ℕ) {2}).multinomial = 2 := by
    rw [hcomp, list_multinomial_eq_factorial_div]; decide
  have hcap1 : 0 < spotCapacity (![1, 2] : Fin 2 → ℕ) 1 := by rw [spotCapacity_def]; decide
  have hcard0 : (uOutcomeLuckySpotSet ![1, 2] hu_pos hu_mono {2}).card = 0 := by
    rw [uOutcomeLuckySpotSet_eq_empty_of_one_notMem ![1, 2] hu_pos hu_mono hcap1 (by decide),
      Finset.card_empty]
  exact ⟨hu_pos, hu_mono, by decide, by decide, hcomp, hmult, hcard0, by omega⟩

end MainEnumeration

/-! ### Worked examples -/

section Examples

private lemma isUParkingFunction_and_spot_of_witness {n : ℕ} {u a p : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {M : ℕ} (hM : Finset.univ.sup u = M)
    (h1 : ∀ i : Fin n, 1 ≤ a i ∧ a i ≤ p i ∧ p i ≤ M)
    (h2 : ∀ s ∈ Finset.Icc 1 M,
      (Finset.univ.filter fun j : Fin n ↦ p j = s).card =
        (Finset.univ.filter fun j : Fin n ↦ u j = s).card)
    (h3 : ∀ (i : Fin n) (t : ℕ), t ∈ Finset.Icc (a i) (p i - 1) →
      (Finset.univ.filter fun j : Fin n ↦ j < i ∧ p j = t).card =
        (Finset.univ.filter fun j : Fin n ↦ u j = t).card) :
    ∃ ha : IsUParkingFunction u a, uParkSpotOf hu_pos hu_mono ha = p := by
  have hcap : ∀ s : ℕ, (Finset.univ.filter fun j : Fin n ↦ p j = s).card = spotCapacity u s :=
    fun s ↦ by
      rw [spotCapacity_def]; by_cases hs : s ∈ Finset.Icc 1 M
      · exact h2 s hs
      · have hp0 : (Finset.univ.filter fun j : Fin n ↦ p j = s) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ hpj ↦
            hs (Finset.mem_Icc.mpr ⟨hpj ▸ (h1 j).1.trans (h1 j).2.1, hpj ▸ (h1 j).2.2⟩)
        have hu0 : (Finset.univ.filter fun j : Fin n ↦ u j = s) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ huj ↦
            hs (Finset.mem_Icc.mpr ⟨huj ▸ hu_pos j, huj ▸ hM ▸ Finset.le_sup (Finset.mem_univ j)⟩)
        rw [hp0, hu0]
  have hp_upf : IsUParkingFunction u p :=
    isUParkingFunction_of_card_filter_eq (fun i ↦ (h1 i).1.trans (h1 i).2.1) hu_mono hcap
  have ha : IsUParkingFunction u a :=
    isUParkingFunction_of_le hp_upf (fun i ↦ (h1 i).1) (fun i ↦ (h1 i).2.1) (fun _ ↦ le_rfl)
  refine ⟨ha, (uParkSpotOf_eq_iff hu_pos hu_mono ha p).mpr
    ⟨fun i ↦ ⟨(h1 i).2.1, maxSpot_def u ▸ hM ▸ (h1 i).2.2⟩, hcap, fun i t hat htp ↦ ?_⟩⟩
  rw [spotCapacity_def]; exact h3 i t (Finset.mem_Icc.mpr ⟨hat, by omega⟩)

private lemma finset_sort_eq_of_list {α : Type*} [LinearOrder α] (S : Finset α) (l : List α)
    (hnd : l.Nodup) (hpw : l.Pairwise (· ≤ ·)) (hmem : ∀ x, x ∈ S ↔ x ∈ l) :
    S.sort (· ≤ ·) = l := by
  have hto : l.toFinset = S := by ext x; simp [hmem]
  rw [← hto]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpw

/-- For `u = ![1, 1, 3, 3, 3]` and `a = ![2, 1, 2, 1, 1]`, cars park at `![3, 1, 3, 1, 3]`, the
0-indexed lucky car set is `{1, 3}` (`{2, 4}` in 1-indexed notation, so car `0` is not lucky), and
the lucky spot set is `{1}`. -/
theorem example_uLuckySet_1_1_3_3_3_pref_2_1_2_1_1 :
    ∃ (hu_pos : ∀ i : Fin 5, 1 ≤ (![1, 1, 3, 3, 3] : Fin 5 → ℕ) i)
      (hu_mono : Monotone (![1, 1, 3, 3, 3] : Fin 5 → ℕ))
      (ha : IsUParkingFunction ![1, 1, 3, 3, 3] ![2, 1, 2, 1, 1]),
      uParkSpotOf hu_pos hu_mono ha = ![3, 1, 3, 1, 3] ∧
        uLuckySet hu_pos hu_mono ha = ({1, 3} : Finset (Fin 5)) ∧
        (0 : Fin 5) ∉ uLuckySet hu_pos hu_mono ha ∧
        uLuckySpotSet hu_pos hu_mono ha = ({1} : Finset ℕ) := by
  have hu_pos : ∀ i : Fin 5, 1 ≤ (![1, 1, 3, 3, 3] : Fin 5 → ℕ) i := by decide
  have hu_mono : Monotone (![1, 1, 3, 3, 3] : Fin 5 → ℕ) := by decide
  obtain ⟨ha, hp⟩ := isUParkingFunction_and_spot_of_witness (a := ![2, 1, 2, 1, 1])
    (p := ![3, 1, 3, 1, 3]) hu_pos hu_mono (M := 3) (by decide) (by decide) (by decide) (by decide)
  have hl : uLuckySet hu_pos hu_mono ha = ({1, 3} : Finset (Fin 5)) := by
    ext i; simp only [mem_uLuckySet, hp]; revert i; decide
  have hls : uLuckySpotSet hu_pos hu_mono ha = ({1} : Finset ℕ) := by
    rw [uLuckySpotSet_eq_image_pref, hl]; decide
  exact ⟨hu_pos, hu_mono, ha, hp, hl, by rw [hl]; decide, hls⟩

/-- For `u = ![1, 1, 2, 4, 4, 5]`, `L = {1, 5}` yields bars `[0, 3, 5, 6]` and composition
`[3, 2, 1]`, while `L' = {1, 4}` yields bars `[0, 3, 3, 6]` and composition `[3, 0, 3]`. -/
theorem example_4_2 :
    let u : Fin 6 → ℕ := ![1, 1, 2, 4, 4, 5]
    associatedBars u {1, 5} = [0, 3, 5, 6] ∧
      associatedComposition u {1, 5} = [3, 2, 1] ∧
      associatedBars u {1, 4} = [0, 3, 3, 6] ∧
      associatedComposition u {1, 4} = [3, 0, 3] := by
  dsimp only
  have hb1 : associatedBars (![1, 1, 2, 4, 4, 5] : Fin 6 → ℕ) {1, 5} = [0, 3, 5, 6] :=
    associatedBars_eq_of_list _ {1, 5} [1, 5] [0, 3, 5, 6]
      (by decide) (by simp) (by decide) (by decide)
  have hb2 : associatedBars (![1, 1, 2, 4, 4, 5] : Fin 6 → ℕ) {1, 4} = [0, 3, 3, 6] :=
    associatedBars_eq_of_list _ {1, 4} [1, 4] [0, 3, 3, 6]
      (by decide) (by simp) (by decide) (by decide)
  exact ⟨hb1, by rw [associatedComposition_def, hb1]; rfl,
    hb2, by rw [associatedComposition_def, hb2]; rfl⟩

/-- For the 9-spot outcome `![{0}, ∅, {1, 2, 5}, ∅, ∅, {3}, {6, 7}, ∅, {4}]` (`{1} X {2,3,6} X X
{4} {7,8} X {5}` in 1-indexed notation), `underlyingList` equals `[0, 1, 2, 5, 3, 6, 7, 4]`
(`12364785` in 1-indexed notation). -/
theorem example_4_4 :
    let B : Fin 9 → Finset (Fin 8) :=
      ![{0}, ∅, {1, 2, 5}, ∅, ∅, {3}, {6, 7}, ∅, {4}]
    underlyingList B = [0, 1, 2, 5, 3, 6, 7, 4] := by
  dsimp only
  have h125 : (({1, 2, 5} : Finset (Fin 8))).sort (· ≤ ·) = [1, 2, 5] :=
    finset_sort_eq_of_list _ [1, 2, 5] (by decide) (by decide) (by simp)
  have h67 : (({6, 7} : Finset (Fin 8))).sort (· ≤ ·) = [6, 7] :=
    finset_sort_eq_of_list _ [6, 7] (by decide) (by decide) (by simp)
  simp [underlyingList_def, List.finRange_succ, h125, h67]

/-- For `u = ![1, 2, 4, 5]` and `L = {1, 5}`, the associated composition is `[2, 1, 1]` and there
are `12` outcomes with lucky spot set `{1, 5}`. -/
theorem example_4_6 :
    let u : Fin 4 → ℕ := ![1, 2, 4, 5]
    let L : Finset ℕ := {1, 5}
    ∃ (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u),
      associatedBars u L = [0, 2, 3, 4] ∧
        associatedComposition u L = [2, 1, 1] ∧
        (uOutcomeLuckySpotSet u hu_pos hu_mono L).card = 12 := by
  dsimp only
  have hu_pos : ∀ i : Fin 4, 1 ≤ (![1, 2, 4, 5] : Fin 4 → ℕ) i := by decide
  have hu_mono : Monotone (![1, 2, 4, 5] : Fin 4 → ℕ) := by decide
  have hbars : associatedBars (![1, 2, 4, 5] : Fin 4 → ℕ) {1, 5} = [0, 2, 3, 4] :=
    associatedBars_eq_of_list _ {1, 5} [1, 5] [0, 2, 3, 4]
      (by decide) (by simp) (by decide) (by decide)
  have hcomp : associatedComposition (![1, 2, 4, 5] : Fin 4 → ℕ) {1, 5} = [2, 1, 1] := by
    rw [associatedComposition_def, hbars]; rfl
  refine ⟨hu_pos, hu_mono, hbars, hcomp, ?_⟩
  rw [card_uOutcomeLuckySpotSet ![1, 2, 4, 5] hu_pos hu_mono (by decide) (fun _ ↦ by decide),
    hcomp, list_multinomial_eq_factorial_div]
  decide

/-- For `u = ![2, 2, 3, 5]` and `L = {3, 5}`, the associated composition is `[2, 1, 0, 1]` and
there are `12` outcomes with lucky spot set `{3, 5}`. -/
theorem example_4_7 :
    let u : Fin 4 → ℕ := ![2, 2, 3, 5]
    let L : Finset ℕ := {3, 5}
    ∃ (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u),
      associatedBars u L = [0, 2, 3, 3, 4] ∧
        associatedComposition u L = [2, 1, 0, 1] ∧
        (uOutcomeLuckySpotSet u hu_pos hu_mono L).card = 12 := by
  dsimp only
  have hu_pos : ∀ i : Fin 4, 1 ≤ (![2, 2, 3, 5] : Fin 4 → ℕ) i := by decide
  have hu_mono : Monotone (![2, 2, 3, 5] : Fin 4 → ℕ) := by decide
  have hbars : associatedBars (![2, 2, 3, 5] : Fin 4 → ℕ) {3, 5} = [0, 2, 3, 3, 4] :=
    associatedBars_eq_of_list _ {3, 5} [3, 5] [0, 2, 3, 3, 4]
      (by decide) (by simp) (by decide) (by decide)
  have hcomp : associatedComposition (![2, 2, 3, 5] : Fin 4 → ℕ) {3, 5} = [2, 1, 0, 1] := by
    rw [associatedComposition_def, hbars]; rfl
  have hcap0 : spotCapacity (![2, 2, 3, 5] : Fin 4 → ℕ) 1 = 0 := by
    rw [spotCapacity_def]; decide
  refine ⟨hu_pos, hu_mono, hbars, hcomp, ?_⟩
  rw [card_uOutcomeLuckySpotSet ![2, 2, 3, 5] hu_pos hu_mono (by decide)
    (fun h ↦ by rw [hcap0] at h; omega), hcomp, list_multinomial_eq_factorial_div]
  decide

end Examples

end Papers.arxiv_2508_13917
