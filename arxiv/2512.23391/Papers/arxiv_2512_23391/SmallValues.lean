module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Two-color partitions with evens in one color", arXiv:2512.23391,
   https://arxiv.org/abs/2512.23391, DOI: https://doi.org/10.1142/S1793042126500995. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23391.PartitionFamilies
public import PaperLib.Combinatorics.Overpartition.Basic

import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Small Exact Evaluations for Two-Color Partition Families

Exhaustive sorted-part listings of `Nat.Partition n`, `Nat.Partition.odds n`,
`Nat.Partition.distincts n`, and `Nat.Partition.oddDistincts n` for small `n`, together with exact
evaluations of `F`, `overpartitionCount`, `F0`–`F3`, `pBlue`, `pBarBlue`, `H`,
`oddOverpartitionCount`, and `H0`–`H3`, and joint non-vacuity witnesses for `arXiv:2512.23391` by
George E. Andrews and Mohamed El Bachraoui.

## Main declarations

- Small values of `F` and `overpartitionCount`: `overpartitionCount_four`–
  `overpartitionCount_six`, `F_zero`–`F_six`.
- Convolution formulas and small values of `F0` and `F1`: `F0_eq_sum_even_card`,
  `F1_eq_sum_odd_card`, `F0_zero`–`F0_six`, `F1_zero`–`F1_six`.
- Values of `F2`, `F3`, `pBlue`, and `pBarBlue`: `F2_zero`, `F3_zero`,
  `mexBlue_four_two_eq_two_of_not_isPartSize`, `mexBlue_four_two_eq_six_of_isPartSize`, `F2_four`,
  `F3_four`, `pBlue_four_two_four`, `pBarBlue_four_two_four`.
- Small values of `H`, `oddOverpartitionCount`, and `H0`–`H3`: `oddOverpartitionCount_three`–
  `oddOverpartitionCount_six`, `H_zero`–`H_six`, `H0_zero`–`H3_zero`, `H0_one`–`H3_one`.
- Non-vacuity witnesses: `exists_mem_F0Set_and_F1Set`, `exists_mem_F2Set_and_F3Set`,
  `exists_pBlue_four_two_witness`, `exists_mem_H0Set_to_H3Set`.

## Source correspondence

Source file: `GEA-MEL_2-color_even1colr.tex`:

- Eq. `(1.1)`: `F_zero`–`F_six`,
  `overpartitionCount_four`–`overpartitionCount_six`.
- Definition `\label{def F0-3}`: `F0_zero`–`F0_six`, `F1_zero`–`F1_six`, `F2_zero`, `F3_zero`.
- Section 1 (`n = 4` example): `F2_four`, `F3_four`, `pBlue_four_two_four`,
  `pBarBlue_four_two_four`.
- Eq. `(2.4)` and Section 2 (`n = 4` example): `H_zero`–`H_six`,
  `oddOverpartitionCount_three`–`oddOverpartitionCount_six`.
- Section 2 (`H_0`–`H_3` definitions): `H0_zero`–`H3_zero`, `H0_one`–`H3_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_23391

attribute [local grind →] TwoColorPartition.parts_pos
/-! ### Sorted-Part Listings for Small `Nat.Partition n` -/

private def partOfList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem sum_two_pow_eq_sum_image_sort {n : ℕ} (s : Finset (Nat.Partition n)) :
    ∑ p ∈ s, 2 ^ p.parts.toFinset.card =
      ∑ w ∈ s.image (fun p ↦ p.parts.sort (· ≥ ·)), 2 ^ w.toFinset.card := by
  rw [Finset.sum_image fun a _ b _ h ↦ Nat.Partition.sort_parts_injective h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
    ext a; simp [Multiset.mem_sort]
  rw [hfin]

private theorem image_sort_parts_subset {n : ℕ} {L : Finset (List ℕ)}
    (hL : (Finset.univ : Finset (Nat.Partition n)).image (fun p ↦ p.parts.sort (· ≥ ·)) = L)
    (S : Finset (Nat.Partition n)) (Q : List ℕ → Prop) [DecidablePred Q]
    (hSQ : ∀ p : Nat.Partition n, p ∈ S ↔ Q (p.parts.sort (· ≥ ·))) :
    S.image (fun p ↦ p.parts.sort (· ≥ ·)) = L.filter Q := by
  ext w
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hL ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p), (hSQ p).mp hp⟩
  · rintro ⟨hw, hQw⟩
    rw [← hL, Finset.mem_image] at hw
    obtain ⟨p, _, rfl⟩ := hw
    exact ⟨p, (hSQ p).mpr hQw, rfl⟩

private theorem card_filter_sort_eq {n : ℕ} {L : Finset (List ℕ)}
    (hL : (Finset.univ : Finset (Nat.Partition n)).image (fun p ↦ p.parts.sort (· ≥ ·)) = L)
    (P : Nat.Partition n → Prop) [DecidablePred P]
    (Q : List ℕ → Prop) [DecidablePred Q]
    (hPQ : ∀ p : Nat.Partition n, P p ↔ Q (p.parts.sort (· ≥ ·))) :
    (Finset.univ.filter P).card = (L.filter Q).card := by
  rw [← Finset.card_image_of_injective _ (Nat.Partition.sort_parts_injective (n := n)),
    image_sort_parts_subset hL _ Q fun p ↦ by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ p)]; exact hPQ p]

private theorem sort_parts_six (μ : Nat.Partition 6) :
    μ.parts.sort (· ≥ ·) = [6] ∨ μ.parts.sort (· ≥ ·) = [5, 1] ∨
      μ.parts.sort (· ≥ ·) = [4, 2] ∨ μ.parts.sort (· ≥ ·) = [4, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [3, 3] ∨ μ.parts.sort (· ≥ ·) = [3, 2, 1] ∨
      μ.parts.sort (· ≥ ·) = [3, 1, 1, 1] ∨ μ.parts.sort (· ≥ ·) = [2, 2, 2] ∨
      μ.parts.sort (· ≥ ·) = [2, 2, 1, 1] ∨ μ.parts.sort (· ≥ ·) = [2, 1, 1, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1, 1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 6 := Nat.Partition.sum_sort_parts μ
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

private theorem image_sort_parts_zero :
    (Finset.univ : Finset (Nat.Partition 0)).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun h ↦ h ▸ ⟨default, by simp⟩⟩
  have h0 : p.parts = 0 := Nat.Partition.partition_zero_parts p
  rw [← hp, h0]; simp

private theorem image_sort_parts_one :
    (Finset.univ : Finset (Nat.Partition 1)).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun h ↦ h ▸ ⟨default, by simp⟩⟩
  have h1 : p.parts = {1} := Nat.Partition.partition_one_parts p
  rw [← hp, h1]; simp

private theorem image_sort_parts_two :
    (Finset.univ : Finset (Nat.Partition 2)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[2], [1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩
    have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
    have hsum : (p.parts.sort (· ≥ ·)).sum = 2 := Nat.Partition.sum_sort_parts p
    generalize p.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
  · rintro (rfl | rfl)
    · exact ⟨partOfList 2 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩
    · exact ⟨partOfList 2 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_three :
    (Finset.univ : Finset (Nat.Partition 3)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[3], [2, 1], [1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩
    have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
    have hsum : (p.parts.sort (· ≥ ·)).sum = 3 := Nat.Partition.sum_sort_parts p
    generalize p.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp_all <;> omega
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨partOfList 3 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_four :
    (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ Nat.Partition.sort_parts_four μ, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨partOfList 4 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_five :
    (Finset.univ : Finset (Nat.Partition 5)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ Nat.Partition.sort_parts_five μ, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨partOfList 5 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_six :
    (Finset.univ : Finset (Nat.Partition 6)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[6], [5, 1], [4, 2], [4, 1, 1], [3, 3], [3, 2, 1], [3, 1, 1, 1], [2, 2, 2],
        [2, 2, 1, 1], [2, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ sort_parts_six μ, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨partOfList 6 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem card_univ_of_image_sort {n : ℕ} {L : Finset (List ℕ)}
    (hL : (Finset.univ : Finset (Nat.Partition n)).image (fun p ↦ p.parts.sort (· ≥ ·)) = L) :
    Fintype.card (Nat.Partition n) = L.card := by
  rw [← Finset.card_univ,
    ← Finset.card_image_of_injective Finset.univ (Nat.Partition.sort_parts_injective (n := n)),
    hL]

private theorem card_partition_two : Fintype.card (Nat.Partition 2) = 2 :=
  (card_univ_of_image_sort image_sort_parts_two).trans (by decide)
private theorem card_partition_three : Fintype.card (Nat.Partition 3) = 3 :=
  (card_univ_of_image_sort image_sort_parts_three).trans (by decide)
private theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 :=
  (card_univ_of_image_sort image_sort_parts_four).trans (by decide)
private theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 :=
  Nat.Partition.card_partition_five
private theorem card_partition_six : Fintype.card (Nat.Partition 6) = 11 :=
  (card_univ_of_image_sort image_sort_parts_six).trans (by decide)

/-! ### Sorted-Part Listings for Small `odds`, `distincts`, and `oddDistincts` -/

private theorem mem_odds_iff_sort {n : ℕ} (p : Nat.Partition n) :
    p ∈ Nat.Partition.odds n ↔ ∀ a ∈ p.parts.sort (· ≥ ·), a % 2 = 1 := by
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and, Multiset.mem_sort]
  refine forall₂_congr fun a _ ↦ ?_
  rw [Nat.not_even_iff_odd, Nat.odd_iff]

private theorem mem_distincts_iff_sort {n : ℕ} (p : Nat.Partition n) :
    p ∈ Nat.Partition.distincts n ↔ (p.parts.sort (· ≥ ·)).Nodup := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Multiset.coe_nodup, Multiset.sort_eq]

private theorem mem_oddDistincts_iff_sort {n : ℕ} (p : Nat.Partition n) :
    p ∈ Nat.Partition.oddDistincts n ↔
      (∀ a ∈ p.parts.sort (· ≥ ·), a % 2 = 1) ∧ (p.parts.sort (· ≥ ·)).Nodup := by
  rw [Nat.Partition.oddDistincts, Finset.mem_inter, mem_odds_iff_sort, mem_distincts_iff_sort]

private theorem image_sort_odds_of_eq {n : ℕ} {L : Finset (List ℕ)}
    (hL : (Finset.univ : Finset (Nat.Partition n)).image (fun p ↦ p.parts.sort (· ≥ ·)) = L) :
    (Nat.Partition.odds n).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      L.filter (fun w ↦ ∀ a ∈ w, a % 2 = 1) :=
  image_sort_parts_subset hL _ (fun w ↦ ∀ a ∈ w, a % 2 = 1) mem_odds_iff_sort

private theorem image_sort_distincts_of_eq {n : ℕ} {L : Finset (List ℕ)}
    (hL : (Finset.univ : Finset (Nat.Partition n)).image (fun p ↦ p.parts.sort (· ≥ ·)) = L) :
    (Nat.Partition.distincts n).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      L.filter List.Nodup :=
  image_sort_parts_subset hL _ List.Nodup mem_distincts_iff_sort

private theorem image_sort_oddDistincts_of_eq {n : ℕ} {L : Finset (List ℕ)}
    (hL : (Finset.univ : Finset (Nat.Partition n)).image (fun p ↦ p.parts.sort (· ≥ ·)) = L) :
    (Nat.Partition.oddDistincts n).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      L.filter (fun w ↦ (∀ a ∈ w, a % 2 = 1) ∧ w.Nodup) :=
  image_sort_parts_subset hL _ (fun w ↦ (∀ a ∈ w, a % 2 = 1) ∧ w.Nodup) mem_oddDistincts_iff_sort

private theorem card_image_sort {n : ℕ} {S : Finset (Nat.Partition n)} {L : Finset (List ℕ)}
    (hL : S.image (fun p ↦ p.parts.sort (· ≥ ·)) = L) : S.card = L.card := by
  rw [← Finset.card_image_of_injective S (Nat.Partition.sort_parts_injective (n := n)), hL]

private theorem image_sort_odds_zero :
    (Nat.Partition.odds 0).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[]} :=
  (image_sort_odds_of_eq image_sort_parts_zero).trans (by decide)
private theorem image_sort_odds_one :
    (Nat.Partition.odds 1).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[1]} :=
  (image_sort_odds_of_eq image_sort_parts_one).trans (by decide)
private theorem image_sort_odds_two :
    (Nat.Partition.odds 2).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[1, 1]} :=
  (image_sort_odds_of_eq image_sort_parts_two).trans (by decide)
private theorem image_sort_odds_three :
    (Nat.Partition.odds 3).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[3], [1, 1, 1]} :=
  (image_sort_odds_of_eq image_sort_parts_three).trans (by decide)
private theorem image_sort_odds_four :
    (Nat.Partition.odds 4).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[3, 1], [1, 1, 1, 1]} :=
  (image_sort_odds_of_eq image_sort_parts_four).trans (by decide)
private theorem image_sort_odds_five :
    (Nat.Partition.odds 5).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[5], [3, 1, 1], [1, 1, 1, 1, 1]} :=
  (image_sort_odds_of_eq image_sort_parts_five).trans (by decide)
private theorem image_sort_odds_six :
    (Nat.Partition.odds 6).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[5, 1], [3, 3], [3, 1, 1, 1], [1, 1, 1, 1, 1, 1]} :=
  (image_sort_odds_of_eq image_sort_parts_six).trans (by decide)

private theorem card_odds_zero : (Nat.Partition.odds 0).card = 1 :=
  (card_image_sort image_sort_odds_zero).trans (by decide)
private theorem card_odds_one : (Nat.Partition.odds 1).card = 1 :=
  (card_image_sort image_sort_odds_one).trans (by decide)
private theorem card_odds_two : (Nat.Partition.odds 2).card = 1 :=
  (card_image_sort image_sort_odds_two).trans (by decide)
private theorem card_odds_three : (Nat.Partition.odds 3).card = 2 :=
  (card_image_sort image_sort_odds_three).trans (by decide)
private theorem card_odds_four : (Nat.Partition.odds 4).card = 2 :=
  (card_image_sort image_sort_odds_four).trans (by decide)
private theorem card_odds_five : (Nat.Partition.odds 5).card = 3 :=
  (card_image_sort image_sort_odds_five).trans (by decide)
private theorem card_odds_six : (Nat.Partition.odds 6).card = 4 :=
  (card_image_sort image_sort_odds_six).trans (by decide)

private theorem image_sort_distincts_zero :
    (Nat.Partition.distincts 0).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[]} :=
  (image_sort_distincts_of_eq image_sort_parts_zero).trans (by decide)
private theorem image_sort_distincts_one :
    (Nat.Partition.distincts 1).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[1]} :=
  (image_sort_distincts_of_eq image_sort_parts_one).trans (by decide)
private theorem image_sort_distincts_two :
    (Nat.Partition.distincts 2).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[2]} :=
  (image_sort_distincts_of_eq image_sort_parts_two).trans (by decide)
private theorem image_sort_distincts_three :
    (Nat.Partition.distincts 3).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[3], [2, 1]} :=
  (image_sort_distincts_of_eq image_sort_parts_three).trans (by decide)
private theorem image_sort_distincts_four :
    (Nat.Partition.distincts 4).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[4], [3, 1]} :=
  (image_sort_distincts_of_eq image_sort_parts_four).trans (by decide)
private theorem image_sort_distincts_five :
    (Nat.Partition.distincts 5).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[5], [4, 1], [3, 2]} :=
  (image_sort_distincts_of_eq image_sort_parts_five).trans (by decide)
private theorem image_sort_distincts_six :
    (Nat.Partition.distincts 6).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[6], [5, 1], [4, 2], [3, 2, 1]} :=
  (image_sort_distincts_of_eq image_sort_parts_six).trans (by decide)

private theorem card_distincts_zero : (Nat.Partition.distincts 0).card = 1 :=
  (card_image_sort image_sort_distincts_zero).trans (by decide)
private theorem card_distincts_one : (Nat.Partition.distincts 1).card = 1 :=
  (card_image_sort image_sort_distincts_one).trans (by decide)
private theorem card_distincts_two : (Nat.Partition.distincts 2).card = 1 :=
  (card_image_sort image_sort_distincts_two).trans (by decide)
private theorem card_distincts_three : (Nat.Partition.distincts 3).card = 2 :=
  (card_image_sort image_sort_distincts_three).trans (by decide)
private theorem card_distincts_four : (Nat.Partition.distincts 4).card = 2 :=
  (card_image_sort image_sort_distincts_four).trans (by decide)
private theorem card_distincts_five : (Nat.Partition.distincts 5).card = 3 :=
  (card_image_sort image_sort_distincts_five).trans (by decide)
private theorem card_distincts_six : (Nat.Partition.distincts 6).card = 4 :=
  (card_image_sort image_sort_distincts_six).trans (by decide)

private theorem image_sort_oddDistincts_zero :
    (Nat.Partition.oddDistincts 0).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[]} :=
  (image_sort_oddDistincts_of_eq image_sort_parts_zero).trans (by decide)
private theorem image_sort_oddDistincts_one :
    (Nat.Partition.oddDistincts 1).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[1]} :=
  (image_sort_oddDistincts_of_eq image_sort_parts_one).trans (by decide)
private theorem image_sort_oddDistincts_two :
    (Nat.Partition.oddDistincts 2).image (fun p ↦ p.parts.sort (· ≥ ·)) = ∅ :=
  (image_sort_oddDistincts_of_eq image_sort_parts_two).trans (by decide)
private theorem image_sort_oddDistincts_three :
    (Nat.Partition.oddDistincts 3).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[3]} :=
  (image_sort_oddDistincts_of_eq image_sort_parts_three).trans (by decide)
private theorem image_sort_oddDistincts_four :
    (Nat.Partition.oddDistincts 4).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[3, 1]} :=
  (image_sort_oddDistincts_of_eq image_sort_parts_four).trans (by decide)
private theorem image_sort_oddDistincts_five :
    (Nat.Partition.oddDistincts 5).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[5]} :=
  (image_sort_oddDistincts_of_eq image_sort_parts_five).trans (by decide)
private theorem image_sort_oddDistincts_six :
    (Nat.Partition.oddDistincts 6).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[5, 1]} :=
  (image_sort_oddDistincts_of_eq image_sort_parts_six).trans (by decide)

private theorem card_oddDistincts_zero : (Nat.Partition.oddDistincts 0).card = 1 :=
  (card_image_sort image_sort_oddDistincts_zero).trans (by decide)
private theorem card_oddDistincts_one : (Nat.Partition.oddDistincts 1).card = 1 :=
  (card_image_sort image_sort_oddDistincts_one).trans (by decide)
private theorem card_oddDistincts_two : (Nat.Partition.oddDistincts 2).card = 0 :=
  (card_image_sort image_sort_oddDistincts_two).trans (by decide)
private theorem card_oddDistincts_three : (Nat.Partition.oddDistincts 3).card = 1 :=
  (card_image_sort image_sort_oddDistincts_three).trans (by decide)
private theorem card_oddDistincts_four : (Nat.Partition.oddDistincts 4).card = 1 :=
  (card_image_sort image_sort_oddDistincts_four).trans (by decide)
private theorem card_oddDistincts_five : (Nat.Partition.oddDistincts 5).card = 1 :=
  (card_image_sort image_sort_oddDistincts_five).trans (by decide)
private theorem card_oddDistincts_six : (Nat.Partition.oddDistincts 6).card = 1 :=
  (card_image_sort image_sort_oddDistincts_six).trans (by decide)

/-! ### Exact Small Values of `overpartitionCount` and `F` -/

/-- Exact evaluation `\overline{p}(4) = 14`. -/
theorem overpartitionCount_four : Nat.Partition.overpartitionCount 4 = 14 := by
  rw [Nat.Partition.overpartitionCount_eq_sum_two_pow, sum_two_pow_eq_sum_image_sort,
    image_sort_parts_four]; decide

/-- Exact evaluation `\overline{p}(5) = 24`. -/
theorem overpartitionCount_five : Nat.Partition.overpartitionCount 5 = 24 := by
  rw [Nat.Partition.overpartitionCount_eq_sum_two_pow, sum_two_pow_eq_sum_image_sort,
    image_sort_parts_five]; decide

/-- Exact evaluation `\overline{p}(6) = 40`. -/
theorem overpartitionCount_six : Nat.Partition.overpartitionCount 6 = 40 := by
  rw [Nat.Partition.overpartitionCount_eq_sum_two_pow, sum_two_pow_eq_sum_image_sort,
    image_sort_parts_six]; decide

/-- Exact evaluation `F(0) = 1`. -/
theorem F_zero : F 0 = 1 := by rw [F_eq_overpartitionCount, Nat.Partition.overpartitionCount_zero]
/-- Exact evaluation `F(1) = 2`. -/
theorem F_one : F 1 = 2 := by rw [F_eq_overpartitionCount, Nat.Partition.overpartitionCount_one]
/-- Exact evaluation `F(2) = 4`. -/
theorem F_two : F 2 = 4 := by rw [F_eq_overpartitionCount, Nat.Partition.overpartitionCount_two]
/-- Exact evaluation `F(3) = 8`. -/
theorem F_three : F 3 = 8 := by
  rw [F_eq_overpartitionCount, Nat.Partition.overpartitionCount_three]
/-- Exact evaluation `F(4) = 14`. -/
theorem F_four : F 4 = 14 := by rw [F_eq_overpartitionCount, overpartitionCount_four]
/-- Exact evaluation `F(5) = 24`. -/
theorem F_five : F 5 = 24 := by rw [F_eq_overpartitionCount, overpartitionCount_five]
/-- Exact evaluation `F(6) = 40`. -/
theorem F_six : F 6 = 40 := by rw [F_eq_overpartitionCount, overpartitionCount_six]

/-! ### Exact Small Values of `F0` and `F1` -/

private theorem card_filter_FSet_eq_sum_left {n : ℕ}
    (P : TwoColorPartition n → Prop) [DecidablePred P]
    (Qp : ∀ k : Fin (n + 1), Nat.Partition k.1 → Prop) [∀ k, DecidablePred (Qp k)]
    (hPQ : ∀ (k : Fin (n + 1)) (p : Nat.Partition k.1)
      (q : {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}),
      P ((fSetEquiv n).symm ⟨k, p, q⟩).1 ↔ Qp k p) :
    ((FSet n).filter P).card =
      ∑ k : Fin (n + 1),
        (Finset.univ.filter (Qp k)).card * (Nat.Partition.odds (n - k.1)).card := by
  rw [← Fintype.card_coe]
  let S₁ := {x : {π : TwoColorPartition n // π ∈ FSet n} // P x.1}
  let T := Σ k : Fin (n + 1),
    Nat.Partition k.1 × {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}
  let S₂ := {y : T // Qp y.1 y.2.1}
  let S₃ := Σ k : Fin (n + 1),
    {p : Nat.Partition k.1 // Qp k p} ×
      {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}
  have hmem : ∀ y : T, P ((fSetEquiv n).symm y).1 ↔ Qp y.1 y.2.1 :=
    fun ⟨k, p, q⟩ ↦ hPQ k p q
  have e₁ : {π : TwoColorPartition n // π ∈ (FSet n).filter P} ≃ S₁ :=
    { toFun := fun x ↦ ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have e₂ : S₁ ≃ S₂ :=
    { toFun := fun x ↦ ⟨fSetEquiv n x.1, (hmem (fSetEquiv n x.1)).mp (by
        simpa [(fSetEquiv n).symm_apply_apply x.1] using x.2)⟩
      invFun := fun y ↦ ⟨(fSetEquiv n).symm y.1, (hmem y.1).mpr y.2⟩
      left_inv := fun x ↦ Subtype.ext ((fSetEquiv n).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((fSetEquiv n).apply_symm_apply y.1) }
  have e₃ : S₂ ≃ S₃ :=
    { toFun := fun ⟨⟨k, p, q⟩, hp⟩ ↦ ⟨k, ⟨p, hp⟩, q⟩
      invFun := fun ⟨k, ⟨p, hp⟩, q⟩ ↦ ⟨⟨k, p, q⟩, hp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr ((e₁.trans e₂).trans e₃), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_subtype]

private theorem card_filter_FSet_eq_sum_parity {n : ℕ}
    (P : TwoColorPartition n → Prop) [DecidablePred P]
    (Qk : ℕ → Prop) [DecidablePred Qk]
    (hPQ : ∀ (k : Fin (n + 1)) (p : Nat.Partition k.1)
      (q : {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}),
      P ((fSetEquiv n).symm ⟨k, p, q⟩).1 ↔ Qk (n - k.1)) :
    ((FSet n).filter P).card =
      ∑ k : Fin (n + 1), if Qk (n - k.1) then
        Fintype.card (Nat.Partition k.1) * (Nat.Partition.odds (n - k.1)).card
      else 0 := by
  rw [card_filter_FSet_eq_sum_left P (fun k _ ↦ Qk (n - k.1)) hPQ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : Qk (n - k.1) <;> simp [h]

/-- Convolution formula for `F_0(n)` restricting to `Even (n - k)`. -/
theorem F0_eq_sum_even_card (n : ℕ) :
    F0 n = ∑ k : Fin (n + 1),
      if Even (n - k.1) then
        Fintype.card (Nat.Partition k.1) * (Nat.Partition.odds (n - k.1)).card
      else 0 := by
  rw [F0_def, F0Set_def]
  exact card_filter_FSet_eq_sum_parity (fun π ↦ Even (oddRedCount π)) Even
    (even_oddRedCount_fSetEquiv_symm_iff n)

/-- Convolution formula for `F_1(n)` restricting to `Odd (n - k)`. -/
theorem F1_eq_sum_odd_card (n : ℕ) :
    F1 n = ∑ k : Fin (n + 1),
      if Odd (n - k.1) then
        Fintype.card (Nat.Partition k.1) * (Nat.Partition.odds (n - k.1)).card
      else 0 := by
  rw [F1_def, F1Set_def]
  exact card_filter_FSet_eq_sum_parity (fun π ↦ Odd (oddRedCount π)) Odd
    (odd_oddRedCount_fSetEquiv_symm_iff n)

private theorem F0_eq_sum_range_mod (n : ℕ) :
    F0 n = ∑ k ∈ Finset.range (n + 1),
      if (n - k) % 2 = 0 then
        Fintype.card (Nat.Partition k) * (Nat.Partition.odds (n - k)).card
      else 0 := by
  rw [F0_eq_sum_even_card,
    Fin.sum_univ_eq_sum_range (fun k ↦
      if Even (n - k) then Fintype.card (Nat.Partition k) * (Nat.Partition.odds (n - k)).card
      else 0)]
  simp only [Nat.even_iff]

/-- Exact evaluation `F_0(0) = 1`. -/
theorem F0_zero : F0 0 = 1 := by rw [F0_eq_sum_range_mod]; simp [card_odds_zero]
/-- Exact evaluation `F_0(1) = 1`. -/
theorem F0_one : F0 1 = 1 := by
  rw [F0_eq_sum_range_mod, Finset.sum_range_succ, Finset.sum_range_one]; simp [card_odds_zero]
/-- Exact evaluation `F_0(2) = 3`. -/
theorem F0_two : F0 2 = 3 := by
  rw [F0_eq_sum_range_mod, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [card_partition_two, card_odds_zero, card_odds_two]
/-- Exact evaluation `F_0(3) = 4`. -/
theorem F0_three : F0 3 = 4 := by
  rw [F0_eq_sum_range_mod, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [card_partition_three, card_odds_zero, card_odds_two]
/-- Exact evaluation `F_0(4) = 9`. -/
theorem F0_four : F0 4 = 9 := by
  rw [F0_eq_sum_range_mod, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [card_partition_two, card_partition_four, card_odds_zero, card_odds_two, card_odds_four]
/-- Exact evaluation `F_0(5) = 12`. -/
theorem F0_five : F0 5 = 12 := by
  rw [F0_eq_sum_range_mod, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [card_partition_three, card_partition_five, card_odds_zero, card_odds_two, card_odds_four]
/-- Exact evaluation `F_0(6) = 24`. -/
theorem F0_six : F0 6 = 24 := by
  rw [F0_eq_sum_range_mod, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [card_partition_two, card_partition_four, card_partition_six,
    card_odds_zero, card_odds_two, card_odds_four, card_odds_six]

/-- Exact evaluation `F_1(0) = 0`. -/
theorem F1_zero : F1 0 = 0 := by have h := F0_add_F1 0; rw [F0_zero, F_zero] at h; omega
/-- Exact evaluation `F_1(1) = 1`. -/
theorem F1_one : F1 1 = 1 := by have h := F0_add_F1 1; rw [F0_one, F_one] at h; omega
/-- Exact evaluation `F_1(2) = 1`. -/
theorem F1_two : F1 2 = 1 := by have h := F0_add_F1 2; rw [F0_two, F_two] at h; omega
/-- Exact evaluation `F_1(3) = 4`. -/
theorem F1_three : F1 3 = 4 := by have h := F0_add_F1 3; rw [F0_three, F_three] at h; omega
/-- Exact evaluation `F_1(4) = 5`. -/
theorem F1_four : F1 4 = 5 := by have h := F0_add_F1 4; rw [F0_four, F_four] at h; omega
/-- Exact evaluation `F_1(5) = 12`. -/
theorem F1_five : F1 5 = 12 := by have h := F0_add_F1 5; rw [F0_five, F_five] at h; omega
/-- Exact evaluation `F_1(6) = 16`. -/
theorem F1_six : F1 6 = 16 := by have h := F0_add_F1 6; rw [F0_six, F_six] at h; omega

/-! ### Section 1 Example at `n = 4` (`F2`, `F3`, `pBlue`, `pBarBlue`) and `n = 0` -/

/-- Exact evaluation `F_2(0) = 1`. -/
theorem F2_zero : F2 0 = 1 := by
  rw [F2_def, F2Set_def]
  have h1 : (FSet 0).filter (fun π ↦ Even (evenPartCount π)) = {default} := by
    ext π
    rw [Finset.mem_filter, Finset.mem_singleton, mem_FSet, isEvenBlueOnly_iff,
      Subsingleton.elim π default]
    simp [evenPartCount_def]
  rw [h1, Finset.card_singleton]

/-- Exact evaluation `F_3(0) = 0`. -/
theorem F3_zero : F3 0 = 0 := by have h := F2_add_F3 0; rw [F2_zero, F_zero] at h; omega

/-- For `π : TwoColorPartition 4` with `¬ IsPartSize 2 π`, `mexBlue 4 2 π = 2`. -/
theorem mexBlue_four_two_eq_two_of_not_isPartSize {π : TwoColorPartition 4}
    (h : ¬ IsPartSize 2 π) : mexBlue 4 2 π = 2 := by
  rw [mexBlue_four_two_eq_iff]
  exact ⟨by decide, h, fun k hk1 hk2 ↦ by omega⟩

/-- For `π : TwoColorPartition 4` with `IsPartSize 2 π`, `mexBlue 4 2 π = 6`. -/
theorem mexBlue_four_two_eq_six_of_isPartSize {π : TwoColorPartition 4}
    (h : IsPartSize 2 π) : mexBlue 4 2 π = 6 := by
  rw [mexBlue_four_two_eq_iff]
  refine ⟨by decide, ?_, fun k hk1 hk2 ↦ ?_⟩
  · rw [isPartSize_iff]
    rintro ⟨x, hx, hsz⟩
    have hle := TwoColorPartition.le_of_mem_parts hx
    omega
  · have hk2' : k = 2 := by omega
    rwa [hk2']

private theorem mexBlue_four_two_mod_eight_eq_two_iff {π : TwoColorPartition 4} :
    mexBlue 4 2 π % (2 * 4) = 2 % (2 * 4) ↔ ¬ IsPartSize 2 π := by
  by_cases h : IsPartSize 2 π
  · rw [mexBlue_four_two_eq_six_of_isPartSize h]
    exact ⟨fun hm ↦ absurd hm (by decide), fun hn ↦ absurd h hn⟩
  · rw [mexBlue_four_two_eq_two_of_not_isPartSize h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

private theorem mexBlue_four_two_mod_eight_eq_six_iff {π : TwoColorPartition 4} :
    mexBlue 4 2 π % (2 * 4) = (4 + 2) % (2 * 4) ↔ IsPartSize 2 π := by
  by_cases h : IsPartSize 2 π
  · rw [mexBlue_four_two_eq_six_of_isPartSize h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [mexBlue_four_two_eq_two_of_not_isPartSize h]
    exact ⟨fun hm ↦ absurd hm (by decide), fun hn ↦ absurd hn h⟩

private theorem even_filter_even_parts_iff_sort {n : ℕ} (p : Nat.Partition n) :
    Even (p.parts.filter Even).card ↔
      ((p.parts.sort (· ≥ ·)).filter (fun a ↦ a % 2 == 0)).length % 2 = 0 := by
  have hlen : (p.parts.filter Even).card =
      ((p.parts.sort (· ≥ ·)).filter (fun a ↦ a % 2 == 0)).length := by
    have hsort : (p.parts.sort (· ≥ ·) : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
    have hflt : p.parts.filter Even =
        ↑((p.parts.sort (· ≥ ·)).filter (fun a ↦ a % 2 == 0)) := by
      conv_lhs => rw [← hsort]
      rw [Multiset.filter_coe]
      congr 1
    rw [hflt, Multiset.coe_card]
  rw [hlen, Nat.even_iff]

private theorem not_mem_two_iff_sort {n : ℕ} (p : Nat.Partition n) :
    (2 ∉ p.parts) ↔ 2 ∉ p.parts.sort (· ≥ ·) := by
  rw [Multiset.mem_sort]

/-- Exact evaluation `F_2(4) = 10`. -/
theorem F2_four : F2 4 = 10 := by
  rw [F2_def, F2Set_def,
    card_filter_FSet_eq_sum_left (fun π ↦ Even (evenPartCount π))
      (fun k p ↦ Even (p.parts.filter Even).card)
      (fun k p q ↦ by rw [evenPartCount_fSetEquiv_symm]),
    Fin.sum_univ_five]
  let Q : List ℕ → Prop := fun w ↦ (w.filter (fun a ↦ a % 2 == 0)).length % 2 = 0
  have h0 : (Finset.univ.filter fun p : Nat.Partition 0 ↦ Even (p.parts.filter Even).card).card =
      1 := (card_filter_sort_eq image_sort_parts_zero _ Q
        even_filter_even_parts_iff_sort).trans (by decide)
  have h1 : (Finset.univ.filter fun p : Nat.Partition 1 ↦ Even (p.parts.filter Even).card).card =
      1 := (card_filter_sort_eq image_sort_parts_one _ Q
        even_filter_even_parts_iff_sort).trans (by decide)
  have h2 : (Finset.univ.filter fun p : Nat.Partition 2 ↦ Even (p.parts.filter Even).card).card =
      1 := (card_filter_sort_eq image_sort_parts_two _ Q
        even_filter_even_parts_iff_sort).trans (by decide)
  have h3 : (Finset.univ.filter fun p : Nat.Partition 3 ↦ Even (p.parts.filter Even).card).card =
      2 := (card_filter_sort_eq image_sort_parts_three _ Q
        even_filter_even_parts_iff_sort).trans (by decide)
  have h4 : (Finset.univ.filter fun p : Nat.Partition 4 ↦ Even (p.parts.filter Even).card).card =
      3 := (card_filter_sort_eq image_sort_parts_four _ Q
        even_filter_even_parts_iff_sort).trans (by decide)
  dsimp
  rw [h0, h1, h2, h3, h4, card_odds_zero, card_odds_one, card_odds_two, card_odds_three,
    card_odds_four]

/-- Exact evaluation `F_3(4) = 4`. -/
theorem F3_four : F3 4 = 4 := by have h := F2_add_F3 4; rw [F2_four, F_four] at h; omega

/-- Exact evaluation `p_{4,2}(4, \mathrm{blue}) = 10`. -/
theorem pBlue_four_two_four : pBlue 4 2 4 = 10 := by
  rw [pBlue_def,
    Finset.filter_congr (s := FSet 4) fun π _ ↦ mexBlue_four_two_mod_eight_eq_two_iff,
    card_filter_FSet_eq_sum_left (fun π ↦ ¬ IsPartSize 2 π) (fun _ p ↦ 2 ∉ p.parts)
      (fun k p q ↦ by rw [isPartSize_two_fSetEquiv_symm]),
    Fin.sum_univ_five]
  let Q : List ℕ → Prop := fun w ↦ 2 ∉ w
  have h0 : (Finset.univ.filter fun p : Nat.Partition 0 ↦ 2 ∉ p.parts).card = 1 :=
    (card_filter_sort_eq image_sort_parts_zero _ Q not_mem_two_iff_sort).trans (by decide)
  have h1 : (Finset.univ.filter fun p : Nat.Partition 1 ↦ 2 ∉ p.parts).card = 1 :=
    (card_filter_sort_eq image_sort_parts_one _ Q not_mem_two_iff_sort).trans (by decide)
  have h2 : (Finset.univ.filter fun p : Nat.Partition 2 ↦ 2 ∉ p.parts).card = 1 :=
    (card_filter_sort_eq image_sort_parts_two _ Q not_mem_two_iff_sort).trans (by decide)
  have h3 : (Finset.univ.filter fun p : Nat.Partition 3 ↦ 2 ∉ p.parts).card = 2 :=
    (card_filter_sort_eq image_sort_parts_three _ Q not_mem_two_iff_sort).trans (by decide)
  have h4 : (Finset.univ.filter fun p : Nat.Partition 4 ↦ 2 ∉ p.parts).card = 3 :=
    (card_filter_sort_eq image_sort_parts_four _ Q not_mem_two_iff_sort).trans (by decide)
  dsimp
  rw [h0, h1, h2, h3, h4, card_odds_zero, card_odds_one, card_odds_two, card_odds_three,
    card_odds_four]

/-- Exact evaluation `\overline{p}_{4,2}(4, \mathrm{blue}) = 4`. -/
theorem pBarBlue_four_two_four : pBarBlue 4 2 4 = 4 := by
  rw [pBarBlue_def,
    Finset.filter_congr (s := FSet 4) fun π _ ↦ mexBlue_four_two_mod_eight_eq_six_iff]
  have hsum :
      ((FSet 4).filter fun π ↦ ¬ IsPartSize 2 π).card +
        ((FSet 4).filter fun π ↦ IsPartSize 2 π).card = (FSet 4).card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (s := FSet 4) (fun π ↦ IsPartSize 2 π)
  have hp : ((FSet 4).filter fun π ↦ ¬ IsPartSize 2 π).card = 10 := by
    have hp0 := pBlue_four_two_four
    rw [pBlue_def,
      Finset.filter_congr (s := FSet 4) fun π _ ↦ mexBlue_four_two_mod_eight_eq_two_iff] at hp0
    exact hp0
  have hf : (FSet 4).card = 14 := by rw [← F_def, F_four]
  omega

/-! ### Exact Small Values of `oddOverpartitionCount`, `H`, and `H0`–`H3` -/

/-- Exact evaluation `\overline{p}_o(3) = 4`. -/
theorem oddOverpartitionCount_three : Nat.Partition.oddOverpartitionCount 3 = 4 := by
  rw [Nat.Partition.oddOverpartitionCount_eq_sum_two_pow, sum_two_pow_eq_sum_image_sort,
    image_sort_odds_three]; decide

/-- Exact evaluation `\overline{p}_o(4) = 6`. -/
theorem oddOverpartitionCount_four : Nat.Partition.oddOverpartitionCount 4 = 6 := by
  rw [Nat.Partition.oddOverpartitionCount_eq_sum_two_pow, sum_two_pow_eq_sum_image_sort,
    image_sort_odds_four]; decide

/-- Exact evaluation `\overline{p}_o(5) = 8`. -/
theorem oddOverpartitionCount_five : Nat.Partition.oddOverpartitionCount 5 = 8 := by
  rw [Nat.Partition.oddOverpartitionCount_eq_sum_distincts_mul_oddDistincts,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [card_distincts_zero, card_distincts_one, card_distincts_two, card_distincts_four,
    card_distincts_five, card_oddDistincts_zero, card_oddDistincts_one, card_oddDistincts_two,
    card_oddDistincts_three, card_oddDistincts_four, card_oddDistincts_five]

/-- Exact evaluation `\overline{p}_o(6) = 12`. -/
theorem oddOverpartitionCount_six : Nat.Partition.oddOverpartitionCount 6 = 12 := by
  rw [Nat.Partition.oddOverpartitionCount_eq_sum_distincts_mul_oddDistincts,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [card_distincts_zero, card_distincts_one, card_distincts_two, card_distincts_three,
    card_distincts_five, card_distincts_six, card_oddDistincts_zero, card_oddDistincts_one,
    card_oddDistincts_two, card_oddDistincts_three, card_oddDistincts_four,
    card_oddDistincts_five, card_oddDistincts_six]

/-- Exact evaluation `H(0) = 1`. -/
theorem H_zero : H 0 = 1 := by
  rw [H_eq_oddOverpartitionCount, Nat.Partition.oddOverpartitionCount_zero]
/-- Exact evaluation `H(1) = 2`. -/
theorem H_one : H 1 = 2 := by
  rw [H_eq_oddOverpartitionCount, Nat.Partition.oddOverpartitionCount_one]
/-- Exact evaluation `H(2) = 2`. -/
theorem H_two : H 2 = 2 := by
  rw [H_eq_oddOverpartitionCount, Nat.Partition.oddOverpartitionCount_two]
/-- Exact evaluation `H(3) = 4`. -/
theorem H_three : H 3 = 4 := by rw [H_eq_oddOverpartitionCount, oddOverpartitionCount_three]
/-- Exact evaluation `H(4) = 6`. -/
theorem H_four : H 4 = 6 := by rw [H_eq_oddOverpartitionCount, oddOverpartitionCount_four]
/-- Exact evaluation `H(5) = 8`. -/
theorem H_five : H 5 = 8 := by rw [H_eq_oddOverpartitionCount, oddOverpartitionCount_five]
/-- Exact evaluation `H(6) = 12`. -/
theorem H_six : H 6 = 12 := by rw [H_eq_oddOverpartitionCount, oddOverpartitionCount_six]

/-- Exact evaluation `H_0(0) = 1`. -/
theorem H0_zero : H0 0 = 1 := by
  rw [H0_def, H0Set_def]
  have h1 : (HSet 0).filter (fun π ↦ Even (evenPartCount π)) = {default} := by
    ext π
    rw [Finset.mem_filter, Finset.mem_singleton, mem_HSet, isEvenBlueOnly_iff,
      isColorDistinct_iff, Subsingleton.elim π default]
    simp [evenPartCount_def]
  rw [h1, Finset.card_singleton]

/-- Exact evaluation `H_1(0) = 0`. -/
theorem H1_zero : H1 0 = 0 := by have h := H0_add_H1 0; rw [H0_zero, H_zero] at h; omega

/-- Exact evaluation `H_2(0) = 1`. -/
theorem H2_zero : H2 0 = 1 := by
  rw [H2_def, H2Set_def]
  have h1 : (HSet 0).filter (fun π ↦ Even π.parts.card) = {default} := by
    ext π
    rw [Finset.mem_filter, Finset.mem_singleton, mem_HSet, isEvenBlueOnly_iff,
      isColorDistinct_iff, Subsingleton.elim π default]
    simp
  rw [h1, Finset.card_singleton]

/-- Exact evaluation `H_3(0) = 0`. -/
theorem H3_zero : H3 0 = 0 := by have h := H2_add_H3 0; rw [H2_zero, H_zero] at h; omega

private theorem evenPartCount_eq_zero_of_one (π : TwoColorPartition 1) :
    evenPartCount π = 0 := by
  rw [evenPartCount_def]
  have hnil : π.parts.filter (fun x ↦ Even x.size) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro x hx heven
    have hpos := π.parts_pos hx
    have hle := TwoColorPartition.le_of_mem_parts hx
    have hsz : x.size = 1 := by omega
    rw [hsz] at heven
    exact absurd heven (by decide)
  rw [hnil, Multiset.card_zero]

private theorem parts_card_eq_one_of_one (π : TwoColorPartition 1) :
    π.parts.card = 1 := by
  have hmap : π.parts.map ColoredPart.size = Multiset.replicate π.parts.card 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨Multiset.card_map _ _, fun m hm ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hm
    have hpos := π.parts_pos hx
    have hle := TwoColorPartition.le_of_mem_parts hx
    omega
  have hsum := π.parts_sum
  rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  exact hsum

/-- Exact evaluation `H_0(1) = 2`. -/
theorem H0_one : H0 1 = 2 := by
  rw [H0_def, H0Set_def]
  have h1 : (HSet 1).filter (fun π ↦ Even (evenPartCount π)) = HSet 1 := by
    rw [Finset.filter_eq_self]
    intro π _
    rw [evenPartCount_eq_zero_of_one π]
    decide
  rw [h1, ← H_def, H_one]

/-- Exact evaluation `H_1(1) = 0`. -/
theorem H1_one : H1 1 = 0 := by have h := H0_add_H1 1; rw [H0_one, H_one] at h; omega

/-- Exact evaluation `H_2(1) = 0`. -/
theorem H2_one : H2 1 = 0 := by
  rw [H2_def, H2Set_def]
  have h1 : (HSet 1).filter (fun π ↦ Even π.parts.card) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro π _
    rw [parts_card_eq_one_of_one π]
    decide
  rw [h1, Finset.card_empty]

/-- Exact evaluation `H_3(1) = 2`. -/
theorem H3_one : H3 1 = 2 := by have h := H2_add_H3 1; rw [H2_one, H_one] at h; omega

/-! ### Joint Non-Vacuity Witnesses -/

private theorem isEvenBlueOnly_ofList {n : ℕ} (l : List ColoredPart) (hl : ∀ x ∈ l, 0 < x.size)
    (hs : (l.map ColoredPart.size).sum = n) (h : ∀ x ∈ l, Even x.size → x.color = .blue) :
    IsEvenBlueOnly (TwoColorPartition.ofList n l hl hs) := by
  rw [isEvenBlueOnly_iff, TwoColorPartition.ofList_parts]
  intro x hx hev
  exact h x (Multiset.mem_coe.mp hx) hev

private theorem filter_singleton_eq_zero {α : Type*} (p : α → Prop) [DecidablePred p]
    {a : α} (ha : ¬ p a) : ({a} : Multiset α).filter p = 0 := by
  rw [Multiset.filter_eq_nil]
  intro x hx
  rw [Multiset.mem_singleton] at hx
  exact hx ▸ ha

private theorem filter_singleton_eq_self {α : Type*} (p : α → Prop) [DecidablePred p]
    {a : α} (ha : p a) : ({a} : Multiset α).filter p = {a} := by
  rw [Multiset.filter_eq_self]
  intro x hx
  rw [Multiset.mem_singleton] at hx
  exact hx ▸ ha

/-- Joint non-vacuity witness showing both `F0Set 1` and `F1Set 1` are inhabited. -/
theorem exists_mem_F0Set_and_F1Set :
    (∃ π : TwoColorPartition 1, π ∈ F0Set 1) ∧
      (∃ π : TwoColorPartition 1, π ∈ F1Set 1) := by
  let π₀ : TwoColorPartition 1 := TwoColorPartition.ofList 1 [⟨1, .blue⟩] (by decide) (by decide)
  let π₁ : TwoColorPartition 1 := TwoColorPartition.ofList 1 [⟨1, .red⟩] (by decide) (by decide)
  refine ⟨⟨π₀, mem_F0Set.mpr ⟨isEvenBlueOnly_ofList _ _ _ (by simp), ?_⟩⟩,
    ⟨π₁, mem_F1Set.mpr ⟨isEvenBlueOnly_ofList _ _ _ (by simp [Nat.even_iff]), ?_⟩⟩⟩
  · rw [oddRedCount_def, TwoColorPartition.ofList_parts, Multiset.coe_singleton,
      filter_singleton_eq_zero _ (by simp)]
    decide
  · rw [oddRedCount_def, TwoColorPartition.ofList_parts, Multiset.coe_singleton,
      filter_singleton_eq_self _ ⟨by decide, rfl⟩]
    decide

/-- Joint non-vacuity witness showing both `F2Set 4` and `F3Set 4` are inhabited. -/
theorem exists_mem_F2Set_and_F3Set :
    (∃ π : TwoColorPartition 4, π ∈ F2Set 4) ∧
      (∃ π : TwoColorPartition 4, π ∈ F3Set 4) := by
  let π₂ : TwoColorPartition 4 :=
    TwoColorPartition.ofList 4 [⟨2, .blue⟩, ⟨2, .blue⟩] (by decide) (by decide)
  let π₃ : TwoColorPartition 4 := TwoColorPartition.ofList 4 [⟨4, .blue⟩] (by decide) (by decide)
  refine ⟨⟨π₂, mem_F2Set.mpr ⟨isEvenBlueOnly_ofList _ _ _ (by simp), ?_⟩⟩,
    ⟨π₃, mem_F3Set.mpr ⟨isEvenBlueOnly_ofList _ _ _ (by simp), ?_⟩⟩⟩
  · rw [evenPartCount_def, Nat.even_iff]; simp [π₂]
  · rw [evenPartCount_def, TwoColorPartition.ofList_parts, Multiset.coe_singleton,
      filter_singleton_eq_self _ (by decide)]
    decide

/-- Joint non-vacuity witness showing both `mexBlue 4 2 = 2` and `mexBlue 4 2 = 6` occur in
`FSet 4`. -/
theorem exists_pBlue_four_two_witness :
    (∃ π ∈ FSet 4, mexBlue 4 2 π = 2) ∧ (∃ π ∈ FSet 4, mexBlue 4 2 π = 6) := by
  let π₁ : TwoColorPartition 4 := TwoColorPartition.ofList 4 [⟨4, .blue⟩] (by decide) (by decide)
  let π₂ : TwoColorPartition 4 :=
    TwoColorPartition.ofList 4 [⟨2, .blue⟩, ⟨2, .blue⟩] (by decide) (by decide)
  refine ⟨⟨π₁, mem_FSet.mpr (isEvenBlueOnly_ofList _ _ _ (by simp)),
      mexBlue_four_two_eq_two_of_not_isPartSize ?_⟩,
    ⟨π₂, mem_FSet.mpr (isEvenBlueOnly_ofList _ _ _ (by simp)),
      mexBlue_four_two_eq_six_of_isPartSize ?_⟩⟩
  · rw [isPartSize_iff]
    rintro ⟨x, hx, hsz⟩
    simp only [π₁, TwoColorPartition.ofList_parts, Multiset.mem_coe, List.mem_singleton] at hx
    subst hx; simp at hsz
  · rw [isPartSize_iff]
    exact ⟨⟨2, .blue⟩, by simp [π₂], rfl⟩

/-- Joint non-vacuity witness showing `H0Set 2`, `H1Set 2`, `H2Set 2`, and `H3Set 2` are all
inhabited. -/
theorem exists_mem_H0Set_to_H3Set :
    (∃ π : TwoColorPartition 2, π ∈ H0Set 2) ∧ (∃ π : TwoColorPartition 2, π ∈ H1Set 2) ∧
      (∃ π : TwoColorPartition 2, π ∈ H2Set 2) ∧ (∃ π : TwoColorPartition 2, π ∈ H3Set 2) := by
  let π₀ : TwoColorPartition 2 :=
    TwoColorPartition.ofList 2 [⟨1, .blue⟩, ⟨1, .red⟩] (by decide) (by decide)
  let π₁ : TwoColorPartition 2 := TwoColorPartition.ofList 2 [⟨2, .blue⟩] (by decide) (by decide)
  have h₀ : π₀ ∈ HSet 2 := mem_HSet.mpr ⟨isEvenBlueOnly_ofList _ _ _ (by simp [Nat.even_iff]), by
    rw [isColorDistinct_iff, TwoColorPartition.ofList_parts]
    simp [List.nodup_cons]⟩
  have h₁ : π₁ ∈ HSet 2 := mem_HSet.mpr ⟨isEvenBlueOnly_ofList _ _ _ (by simp), by
    rw [isColorDistinct_iff, TwoColorPartition.ofList_parts]
    simp⟩
  refine ⟨⟨π₀, mem_H0Set.mpr ⟨mem_HSet.mp h₀, ?_⟩⟩, ⟨π₁, mem_H1Set.mpr ⟨mem_HSet.mp h₁, ?_⟩⟩,
    ⟨π₀, mem_H2Set.mpr ⟨mem_HSet.mp h₀, ?_⟩⟩, ⟨π₁, mem_H3Set.mpr ⟨mem_HSet.mp h₁, ?_⟩⟩⟩
  · rw [evenPartCount_def, Nat.even_iff]; simp [π₀]
  · rw [evenPartCount_def, TwoColorPartition.ofList_parts, Multiset.coe_singleton,
      filter_singleton_eq_self _ (by decide)]
    decide
  · rw [Nat.even_iff]; simp [π₀]
  · rw [Nat.odd_iff]; simp [π₁]

end Papers.arxiv_2512_23391
