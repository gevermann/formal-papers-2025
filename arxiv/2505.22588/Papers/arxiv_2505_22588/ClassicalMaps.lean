module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, James A. Sellers,
   "Overpartitions and Kaur, Rana, and Eyyunni's mex sequences", arXiv:2505.22588,
   https://arxiv.org/abs/2505.22588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22588.Defs
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Classical Partition Maps: Conjugation, Glaisher's Bijection, and the `r = 1` Correspondence

This module formalizes the classical Section 1 bijections (conjugation of distinct-part partitions
and Glaisher's base-2 odd/distinct bijection) together with Section 2's base case `r = 1`
(`Proposition \ref{r1}`) and all Section 1–2 small-`n` examples and tables from Brian Hopkins and
James A. Sellers, *Overpartitions and Kaur, Rana, and Eyyunni's Mex Sequences* (`arXiv:2505.22588`).

## Main declarations

- `Papers.arxiv_2505_22588.example_partitions_four`,
  `Papers.arxiv_2505_22588.example_overpartitions_four`: `p(4) = 5` and `\overline{p}(4) = 14`.
- `Papers.arxiv_2505_22588.hasNoGaps_iff_conjugate_mem_distincts`,
  `Papers.arxiv_2505_22588.mex_eq_largestPart_add_one_of_hasNoGaps`,
  `Papers.arxiv_2505_22588.conjugateNoGapsEquiv`,
  `Papers.arxiv_2505_22588.card_distincts_eq_card_noGaps`,
  `Papers.arxiv_2505_22588.table_conj_six`: conjugation bijection and
  Table `\label{conj}` (`n = 6`), plus sorted-parts step lemmas for `HasNoGaps`.
- `Papers.arxiv_2505_22588.glaisherEquiv`,
  `Papers.arxiv_2505_22588.card_odds_eq_card_distincts_bijective`,
  `Papers.arxiv_2505_22588.table_gl6`: Glaisher's base-`2` distinct/odd bijection and Table
  `\label{gl6}` (`n = 6`).
- `Papers.arxiv_2505_22588.rOneOverpartitionEquiv`,
  `Papers.arxiv_2505_22588.restrictedOverpartitionCount_one`,
  `Papers.arxiv_2505_22588.table_r1ex`: bijection `\overline{p}_1(n) = p(n)`
  and all 11 correspondences of Table `\label{r1ex}` (`n = 6`).

## Source correspondence

Source file: `HS_KaurRanaEyyunni_0526.tex` (`arXiv:2505.22588`):
- Section 1 (`L77-78`, `L142-146`): `example_partitions_four`, `example_overpartitions_four`.
- Section 1, Proposition (`\label{nogaps}`, `L157-162`) and Table (`\label{conj}`, `L164-172`):
  `hasNoGaps_iff_conjugate_mem_distincts`, `mex_eq_largestPart_add_one_of_hasNoGaps`,
  `conjugateNoGapsEquiv`, `card_distincts_eq_card_noGaps`, `table_conj_six`.
- Section 1, Glaisher's map (`L179-180`) and Table (`\label{gl6}`, `L183-191`):
  `glaisherEquiv`, `card_odds_eq_card_distincts_bijective`, `table_gl6`.
- Section 2, Proposition (`\label{r1}`, `L201-213`) and Table (`\label{r1ex}`, `L217-225`):
  `rOneOverpartitionEquiv`, `restrictedOverpartitionCount_one`, `table_r1ex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_22588

open Nat.Partition

/-! ### Section 1 Small Examples (`p(4) = 5` and `\overline{p}(4) = 14`) -/

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem image_sort_parts_four :
    (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ Nat.Partition.sort_parts_four p, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨partitionOfList [4] (by decide), sort_coe_of_pairwise (by decide)⟩
  · exact ⟨partitionOfList [3, 1] (by decide), sort_coe_of_pairwise (by decide)⟩
  · exact ⟨partitionOfList [2, 2] (by decide), sort_coe_of_pairwise (by decide)⟩
  · exact ⟨partitionOfList [2, 1, 1] (by decide), sort_coe_of_pairwise (by decide)⟩
  · exact ⟨partitionOfList [1, 1, 1, 1] (by decide), sort_coe_of_pairwise (by decide)⟩

/-- Section 1 (`L77-78`): exact list of sorted parts of `P(4)` and `p(4) = 5`. -/
theorem example_partitions_four :
    (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} ∧
      Fintype.card (Nat.Partition 4) = 5 := by
  refine ⟨image_sort_parts_four, ?_⟩
  rw [← Finset.card_univ,
    ← Finset.card_image_of_injective Finset.univ (Nat.Partition.sort_parts_injective (n := 4)),
    image_sort_parts_four]
  decide

/-- Section 1 (`L142-146`): `\overline{p}(4) = 14`. -/
theorem example_overpartitions_four : Nat.Partition.overpartitionCount 4 = 14 := by
  rw [Nat.Partition.overpartitionCount_eq_sum_two_pow]
  have himg :
      ∑ p : Nat.Partition 4, 2 ^ p.parts.toFinset.card =
        ∑ w ∈ (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)),
          2 ^ w.toFinset.card := by
    rw [Finset.sum_image fun a _ b _ h ↦ Nat.Partition.sort_parts_injective h]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
      ext a; simp [Multiset.mem_sort]
    rw [hfin]
  rw [himg, image_sort_parts_four]
  decide

/-! ### Conjugation and Partitions with No Gaps (`Proposition \ref{nogaps}`) -/

/-- A partition has no gaps if and only if its set of distinct part sizes is `Finset.Icc 1 λ_1`. -/
theorem hasNoGaps_iff_parts_toFinset_eq_Icc {n : ℕ} {p : Nat.Partition n} :
    HasNoGaps p ↔ p.parts.toFinset = Finset.Icc 1 p.largestPart := by
  rw [hasNoGaps_iff]
  constructor
  · intro h
    ext t
    simp only [Multiset.mem_toFinset, Finset.mem_Icc]
    refine ⟨fun ht ↦ ⟨p.parts_pos ht, Nat.Partition.le_largestPart_of_mem ht⟩, fun ⟨ht0, htle⟩ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.Partition.largestPart_zero] at htle; omega
    · exact h p.largestPart (Nat.Partition.largestPart_mem_parts hn p) t ht0 htle
  · intro heq a ha t ht0 hta
    rw [← Multiset.mem_toFinset, heq, Finset.mem_Icc]
    exact ⟨ht0, hta.trans (Nat.Partition.le_largestPart_of_mem ha)⟩

/-- A partition has no gaps if and only if its number of distinct part sizes equals its largest
part. -/
theorem numDistinctParts_eq_largestPart_iff_hasNoGaps {n : ℕ} {p : Nat.Partition n} :
    p.numDistinctParts = p.largestPart ↔ HasNoGaps p := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 p.largestPart := by
    intro a ha
    rw [Multiset.mem_toFinset] at ha
    exact Finset.mem_Icc.mpr ⟨p.parts_pos ha, Nat.Partition.le_largestPart_of_mem ha⟩
  rw [hasNoGaps_iff_parts_toFinset_eq_Icc, Nat.Partition.numDistinctParts_def]
  constructor
  · intro hcard
    exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  · intro heq
    rw [heq]
    simp

/-- A partition has no gaps if and only if its conjugate has distinct parts. -/
theorem hasNoGaps_iff_conjugate_mem_distincts {n : ℕ} {p : Nat.Partition n} :
    HasNoGaps p ↔ p.conjugate ∈ Nat.Partition.distincts n := by
  rw [← numDistinctParts_eq_largestPart_iff_hasNoGaps, ← Nat.Partition.numDistinctParts_conjugate p,
    ← Nat.Partition.card_conjugate_parts p, Nat.Partition.numDistinctParts_def,
    Multiset.toFinset_card_eq_card_iff_nodup, Nat.Partition.distincts, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- A partition has distinct parts if and only if its conjugate has no gaps. -/
theorem mem_distincts_iff_conjugate_mem_noGaps {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.distincts n ↔ p.conjugate ∈ noGapsPartitions n := by
  rw [mem_noGapsPartitions, hasNoGaps_iff_conjugate_mem_distincts,
    Nat.Partition.conjugate_conjugate]

/-- Every partition with no gaps has minimal excludant equal to `p.largestPart + 1` (`L161`). -/
theorem mex_eq_largestPart_add_one_of_hasNoGaps {n : ℕ} {p : Nat.Partition n}
    (hp : HasNoGaps p) : p.mex = p.largestPart + 1 := by
  rw [mex_eq_iff_mem]
  refine ⟨Nat.succ_pos _, fun hmem ↦ ?_, fun t ht0 hlt ↦ ?_⟩
  · have hle := Nat.Partition.le_largestPart_of_mem hmem
    omega
  · rw [← Multiset.mem_toFinset, hasNoGaps_iff_parts_toFinset_eq_Icc.mp hp, Finset.mem_Icc]
    exact ⟨ht0, by omega⟩

/-- Conjugation restricts to an explicit bijection between `distincts n` and `noGapsPartitions n`.
-/
def conjugateNoGapsEquiv (n : ℕ) :
    {p // p ∈ Nat.Partition.distincts n} ≃ {p // p ∈ noGapsPartitions n} where
  toFun p := ⟨p.1.conjugate, mem_distincts_iff_conjugate_mem_noGaps.mp p.2⟩
  invFun q := ⟨q.1.conjugate, hasNoGaps_iff_conjugate_mem_distincts.mp
    (mem_noGapsPartitions.mp q.2)⟩
  left_inv p := Subtype.ext (Nat.Partition.conjugate_conjugate p.1)
  right_inv q := Subtype.ext (Nat.Partition.conjugate_conjugate q.1)

@[simp]
theorem conjugateNoGapsEquiv_apply_val (n : ℕ) (p : {p // p ∈ Nat.Partition.distincts n}) :
    (conjugateNoGapsEquiv n p).1 = p.1.conjugate := by
  dsimp [conjugateNoGapsEquiv]

@[simp]
theorem conjugateNoGapsEquiv_symm_apply_val (n : ℕ) (q : {p // p ∈ noGapsPartitions n}) :
    ((conjugateNoGapsEquiv n).symm q).1 = q.1.conjugate := by
  dsimp [conjugateNoGapsEquiv]

/-- **Proposition `\ref{nogaps}`**: the number of partitions of `n` into distinct parts equals
the number of partitions of `n` with no gaps. -/
theorem card_distincts_eq_card_noGaps (n : ℕ) :
    (Nat.Partition.distincts n).card = (noGapsPartitions n).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (conjugateNoGapsEquiv n)

/-! ### Sorted-Parts Step Invariants for `HasNoGaps` -/

/-- Consecutive entries in the weakly decreasing sorted list of parts of a no-gaps partition drop
by at most `1` at each index (with `getD` returning `0` past the end). -/
theorem sort_parts_getD_step_of_hasNoGaps {n : ℕ} {p : Nat.Partition n} (hp : HasNoGaps p)
    (i : ℕ) :
    (p.parts.sort (· ≥ ·)).getD (i + 1) 0 ≤ (p.parts.sort (· ≥ ·)).getD i 0 ∧
      (p.parts.sort (· ≥ ·)).getD i 0 ≤ (p.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1 := by
  set l := p.parts.sort (· ≥ ·)
  have hpw : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hle : l.getD (i + 1) 0 ≤ l.getD i 0 := by
    by_cases hi1 : i + 1 < l.length
    · have hi : i < l.length := by omega
      rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi]
      exact (List.pairwise_iff_getElem.mp hpw) i (i + 1) hi hi1 (by omega)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi1)]
      exact Nat.zero_le _
  refine ⟨hle, ?_⟩
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    by_contra! hgt
    have hmem_i : l[i] ∈ p.parts := (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    have hpos_i : 0 < l[i] := p.parts_pos hmem_i
    set t := l[i] - 1
    have ht_pos : 0 < t := by omega
    have ht_le : t ≤ l[i] := Nat.sub_le _ _
    have ht_mem : t ∈ l := (Multiset.mem_sort (· ≥ ·)).mpr (hp l[i] hmem_i t ht_pos ht_le)
    obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp ht_mem
    rcases Nat.lt_trichotomy k i with hki | rfl | hik
    · have := (List.pairwise_iff_getElem.mp hpw) k i hk hi hki
      omega
    · omega
    · by_cases hi1 : i + 1 < l.length
      · rw [List.getD_eq_getElem _ _ hi1] at hgt
        have hle1 : l[k] ≤ l[i + 1] := by
          rcases eq_or_lt_of_le (by omega : i + 1 ≤ k) with rfl | hlt1
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hpw) (i + 1) k hi1 hk hlt1
        omega
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi1)] at hgt
        omega
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact Nat.zero_le _

/-- In the weakly decreasing sorted parts list `l` of a no-gaps partition, every positive integer
`t ≤ l.getD m 0` appears in `l.drop m`. -/
theorem mem_drop_of_hasNoGaps {n : ℕ} {p : Nat.Partition n} (hp : HasNoGaps p) (m t : ℕ)
    (ht0 : 0 < t) (ht : t ≤ (p.parts.sort (· ≥ ·)).getD m 0) :
    t ∈ (p.parts.sort (· ≥ ·)).drop m := by
  set l := p.parts.sort (· ≥ ·)
  have hm : m < l.length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at ht
    omega
  rw [List.getD_eq_getElem _ _ hm] at ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have h0 : 0 < (l.drop m).length := by rw [List.length_drop]; omega
    have hmem0 := List.getElem_mem h0
    simp only [List.getElem_drop, add_zero] at hmem0
    exact hmem0
  · have hmem_m : l[m] ∈ p.parts := (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hm)
    have ht_mem : t ∈ l := (Multiset.mem_sort (· ≥ ·)).mpr (hp l[m] hmem_m t ht0 hlt.le)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht_mem
    have hpw : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hmk : m ≤ k := by
      by_contra hkm
      have := (List.pairwise_iff_getElem.mp hpw) k m hk hm (by omega)
      omega
    have hk_drop : k - m < (l.drop m).length := by rw [List.length_drop]; omega
    have hmem_km := List.getElem_mem hk_drop
    have heq : (l.drop m)[k - m] = l[k] := by
      simp [List.getElem_drop, show m + (k - m) = k by omega]
    exact heq ▸ hmem_km

/-- Any partition whose sorted parts list drops by at most `1` per index (`0` past the end) has no
gaps. -/
theorem hasNoGaps_of_sorted_step {n : ℕ} {p : Nat.Partition n}
    (hstep : ∀ i, (p.parts.sort (· ≥ ·)).getD i 0 ≤ (p.parts.sort (· ≥ ·)).getD (i + 1) 0 + 1) :
    HasNoGaps p := by
  set l := p.parts.sort (· ≥ ·)
  have hmem_iff : ∀ t, t ∈ p.parts ↔ t ∈ l := fun t ↦ (Multiset.mem_sort (· ≥ ·)).symm
  rw [hasNoGaps_iff]
  intro a ha t ht0 hta
  rw [hmem_iff] at ha ⊢
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hi_le : t ≤ l.getD i 0 := by rwa [List.getD_eq_getElem _ _ hi]
  have hind : ∀ k : ℕ, k ≤ l.length → ∀ s : ℕ, 0 < s → s ≤ l.getD (l.length - k) 0 → s ∈ l := by
    intro k hk
    induction k with
    | zero =>
      intro s hs0 hsle
      rw [Nat.sub_zero, List.getD_eq_default _ _ le_rfl] at hsle
      omega
    | succ k ih =>
      intro s hs0 hsle
      have hk1 : l.length - (k + 1) < l.length := by omega
      have hsucc : l.length - (k + 1) + 1 = l.length - k := by omega
      have hsk := hstep (l.length - (k + 1))
      rw [hsucc] at hsk
      rw [List.getD_eq_getElem _ _ hk1] at hsk hsle
      rcases eq_or_lt_of_le hsle with rfl | hslt
      · exact List.getElem_mem hk1
      · exact ih (by omega) s hs0 (by omega)
  have hlen : l.length - (l.length - i) = i := by omega
  simpa [hlen] using hind (l.length - i) (Nat.sub_le _ _) t ht0 (hlen.symm ▸ hi_le)

/-! ### Table `\ref{conj}` (`n = 6`) -/

private theorem count_conjugate_parts {n : ℕ} (p : Nat.Partition n) (a : ℕ) (ha : 0 < a) :
    p.conjugate.parts.count a =
      ∑ k ∈ Finset.range p.largestPart, if (p.parts.filter (k < ·)).card = a then 1 else 0 := by
  have hmap :
      (p.conjugate.parts.map (fun x ↦ if x = a then 1 else 0)).sum = p.conjugate.parts.count a := by
    induction p.conjugate.parts using Multiset.induction with
    | empty => simp
    | cons x s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
      split_ifs <;> omega
  rw [← hmap, Nat.Partition.sum_map_conjugate_parts p (fun x ↦ if x = a then 1 else 0)
    (by simp [ha.ne'.symm]) (fun i hi ↦ Nat.Partition.le_largestPart_of_mem hi)]

private theorem conjugate_partitionOfList_eq {l m : List ℕ}
    (hl : ∀ a ∈ l, 0 < a) (hm : ∀ a ∈ m, 0 < a) (hsum : l.sum = m.sum)
    (hlmax : ∀ a ∈ l, a ≤ l.sum)
    (hcnt : ∀ a ∈ Finset.Icc 1 l.sum,
      (∑ k ∈ Finset.range l.sum,
        if ((l : Multiset ℕ).filter (k < ·)).card = a then 1 else 0) = m.count a) :
    (partitionOfList l hl).conjugate.parts = (m : Multiset ℕ) := by
  set q : Nat.Partition l.sum :=
    Equiv.cast (congrArg Nat.Partition hsum.symm) (partitionOfList m hm)
  have hq : q.parts = (m : Multiset ℕ) := by
    rw [TauCeti.parts_equivCast hsum.symm, partitionOfList_parts]
  rw [← hq]
  refine Nat.Partition.parts_eq_of_count_succ fun k ↦ ?_
  rw [count_conjugate_parts _ (k + 1) (Nat.succ_pos k), hq]
  have hzero : ∀ b ∈ Finset.range (partitionOfList l hl).largestPart,
      ((partitionOfList l hl).parts.filter (b < ·)).card = k + 1 →
      k + 1 ≤ l.sum := by
    intro b _ hcard
    calc k + 1 = ((partitionOfList l hl).parts.filter (b < ·)).card := hcard.symm
      _ ≤ (partitionOfList l hl).parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ ≤ l.sum := (partitionOfList l hl).card_parts_le
  by_cases hle : k + 1 ≤ l.sum
  · have hk_mem : k + 1 ∈ Finset.Icc 1 l.sum := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hle⟩
    have hrange : (partitionOfList l hl).largestPart ≤ l.sum := by
      rcases Nat.eq_zero_or_pos l.sum with h0 | hpos
      · omega
      · exact hlmax _ (Multiset.mem_coe.mp
          (partitionOfList_parts l hl ▸ Nat.Partition.largestPart_mem_parts hpos _))
    have htail : ∀ b ∈ Finset.Ico (partitionOfList l hl).largestPart l.sum,
        (if ((l : Multiset ℕ).filter (b < ·)).card = k + 1 then 1 else 0) = 0 := by
      intro b hb
      rw [Finset.mem_Ico] at hb
      have hfil : ((l : Multiset ℕ).filter (b < ·)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro x hx
        have hxle : x ≤ (partitionOfList l hl).largestPart :=
          Nat.Partition.le_largestPart_of_mem hx
        omega
      simp [hfil]
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun b ↦ if ((l : Multiset ℕ).filter (b < ·)).card = k + 1 then 1 else 0) hrange
    have hico : ∑ b ∈ Finset.Ico (partitionOfList l hl).largestPart l.sum,
        (if ((l : Multiset ℕ).filter (b < ·)).card = k + 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero htail
    rw [hico, add_zero] at hsplit
    rw [partitionOfList_parts, hsplit, hcnt _ hk_mem, Multiset.coe_count]
  · have hl_zero :
        (∑ b ∈ Finset.range (partitionOfList l hl).largestPart,
          if ((partitionOfList l hl).parts.filter (b < ·)).card = k + 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (hzero b hb heq) hle
    have hm_not : k + 1 ∉ m := fun hmem ↦ hle (hsum ▸ List.le_sum_of_mem hmem)
    rw [hl_zero, Multiset.coe_count, List.count_eq_zero.mpr hm_not]

private theorem distincts_six_list {p : Nat.Partition 6} (hp : p ∈ Nat.Partition.distincts 6) :
    p.parts.sort (· ≥ ·) ∈ ({[6], [5, 1], [4, 2], [3, 2, 1]} : Finset (List ℕ)) := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  set l := p.parts.sort (· ≥ ·)
  have hpw : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hnd : l.Nodup := Multiset.coe_nodup.mp (by rw [Multiset.sort_eq]; exact hp)
  have hpos : ∀ x ∈ l, 0 < x := fun x hx ↦ p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
  have hsum : l.sum = 6 := Nat.Partition.sum_sort_parts p
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; simp
  · simp only [List.sum_cons, List.sum_nil, add_zero, List.pairwise_cons,
      forall_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hsum hpw hnd hpos
    have ha' : 1 ≤ a := hpos a (Or.inl rfl)
    have hb' : 1 ≤ b := hpos b (Or.inr rfl)
    have hcases : (a = 5 ∧ b = 1) ∨ (a = 4 ∧ b = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · simp only [List.sum_cons, List.sum_nil, add_zero, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.nodup_cons] at hsum hpw hnd hpos
    have : c = 1 ∧ b = 2 ∧ a = 3 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := this
    simp
  · simp only [List.sum_cons, List.pairwise_cons, List.mem_cons, List.nodup_cons]
      at hsum hpw hnd hpos
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hd : 0 < d := hpos d (by simp)
    have h1 : b ≤ a := hpw.1 b (by simp)
    have h2 : c ≤ b := hpw.2.1 c (by simp)
    have h3 : d ≤ c := hpw.2.2.1 d (by simp)
    have hne1 : a ≠ b := fun h ↦ hnd.1 (h ▸ by simp)
    have hne2 : b ≠ c := fun h ↦ hnd.2.1 (h ▸ by simp)
    have hne3 : c ≠ d := fun h ↦ hnd.2.2.1 (h ▸ by simp)
    omega

/-- Membership criterion for `partitionOfList l hl` in `Nat.Partition.distincts l.sum`. -/
theorem mem_distincts_partitionOfList (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hn : l.Nodup) :
    partitionOfList l hl ∈ Nat.Partition.distincts l.sum := by
  rw [Nat.Partition.distincts, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by rw [partitionOfList_parts, Multiset.coe_nodup]; exact hn⟩

/-- **Table `\ref{conj}`** (`n = 6`, `L164-172`): the 4 distinct partitions of `6` match the 4
no-gap partitions of `6` under conjugation, and `|(noGapsPartitions 6)| = 4`. -/
theorem table_conj_six :
    (Nat.Partition.distincts 6).card = 4 ∧
      (noGapsPartitions 6).card = 4 ∧
      (partitionOfList [6] (by decide)).conjugate =
        partitionOfList [1, 1, 1, 1, 1, 1] (by decide) ∧
      (partitionOfList [5, 1] (by decide)).conjugate =
        partitionOfList [2, 1, 1, 1, 1] (by decide) ∧
      (partitionOfList [4, 2] (by decide)).conjugate =
        partitionOfList [2, 2, 1, 1] (by decide) ∧
      (partitionOfList [3, 2, 1] (by decide)).conjugate =
        partitionOfList [3, 2, 1] (by decide) := by
  have hcard : (Nat.Partition.distincts 6).card = 4 := by
    rw [← Finset.card_image_of_injective _ (Nat.Partition.sort_parts_injective (n := 6))]
    have himg : (Nat.Partition.distincts 6).image (fun p ↦ p.parts.sort (· ≥ ·)) =
        {[6], [5, 1], [4, 2], [3, 2, 1]} := by
      ext w
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨p, hp, hw⟩ ↦ hw ▸ by simpa using distincts_six_list hp, ?_⟩
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨partitionOfList [6] (by decide),
          mem_distincts_partitionOfList [6] (by decide) (by decide),
          sort_coe_of_pairwise (by decide)⟩
      · exact ⟨partitionOfList [5, 1] (by decide),
          mem_distincts_partitionOfList [5, 1] (by decide) (by decide),
          sort_coe_of_pairwise (by decide)⟩
      · exact ⟨partitionOfList [4, 2] (by decide),
          mem_distincts_partitionOfList [4, 2] (by decide) (by decide),
          sort_coe_of_pairwise (by decide)⟩
      · exact ⟨partitionOfList [3, 2, 1] (by decide),
          mem_distincts_partitionOfList [3, 2, 1] (by decide) (by decide),
          sort_coe_of_pairwise (by decide)⟩
    rw [himg]; decide
  refine ⟨hcard, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← card_distincts_eq_card_noGaps, hcard]
  · exact Nat.Partition.ext (conjugate_partitionOfList_eq (l := [6]) (m := [1, 1, 1, 1, 1, 1])
      (by decide) (by decide) rfl (by decide) (by decide))
  · exact Nat.Partition.ext (conjugate_partitionOfList_eq (l := [5, 1]) (m := [2, 1, 1, 1, 1])
      (by decide) (by decide) rfl (by decide) (by decide))
  · exact Nat.Partition.ext (conjugate_partitionOfList_eq (l := [4, 2]) (m := [2, 2, 1, 1])
      (by decide) (by decide) rfl (by decide) (by decide))
  · exact Nat.Partition.ext (conjugate_partitionOfList_eq (l := [3, 2, 1]) (m := [3, 2, 1])
      (by decide) (by decide) rfl (by decide) (by decide))

/-! ### Glaisher's Base-2 Bijection (`L179-191`) -/

private def twoVal (b : ℕ) : ℕ :=
  if h : 0 < b ∧ 2 ∣ b then twoVal (b / 2) + 1 else 0
termination_by b
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private def twoCompl (b : ℕ) : ℕ :=
  if h : 0 < b ∧ 2 ∣ b then twoCompl (b / 2) else b
termination_by b
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private theorem twoPow_mul_twoCompl (b : ℕ) : 2 ^ twoVal b * twoCompl b = b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rw [twoVal, twoCompl]
    split_ifs with h
    · rw [pow_succ', mul_assoc, ih (b / 2) (Nat.div_lt_self h.1 (by decide))]
      exact Nat.mul_div_cancel' h.2
    · simp

private theorem odd_twoCompl {b : ℕ} (hb : 0 < b) : Odd (twoCompl b) := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rw [twoCompl]
    split_ifs with h
    · have hle : 2 ≤ b := Nat.le_of_dvd hb h.2
      exact ih (b / 2) (Nat.div_lt_self hb (by decide)) (by omega)
    · rw [Nat.odd_iff]
      have hdvd : ¬ 2 ∣ b := fun hd ↦ h ⟨hb, hd⟩
      omega

private theorem twoVal_and_twoCompl_two_pow_mul {c : ℕ} (hc : Odd c) (e : ℕ) :
    twoVal (2 ^ e * c) = e ∧ twoCompl (2 ^ e * c) = c := by
  have hc0 : 0 < c := by obtain ⟨k, rfl⟩ := hc; omega
  have hnot : ¬ 2 ∣ c := by rw [Nat.dvd_iff_mod_eq_zero]; obtain ⟨k, rfl⟩ := hc; omega
  induction e with
  | zero =>
    simp only [pow_zero, one_mul]
    rw [twoVal, twoCompl]
    split_ifs with h
    · exact absurd h.2 hnot
    · exact ⟨rfl, rfl⟩
  | succ e ih =>
    rw [pow_succ', mul_assoc, twoVal, twoCompl]
    have hpos : 0 < 2 * (2 ^ e * c) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) hc0)
    split_ifs with h
    · rw [Nat.mul_div_right _ (by decide), ih.1, ih.2]; exact ⟨rfl, rfl⟩
    · exact absurd ⟨hpos, dvd_mul_right 2 _⟩ h

private theorem twoVal_two_pow_mul {c : ℕ} (hc : Odd c) (e : ℕ) :
    twoVal (2 ^ e * c) = e := (twoVal_and_twoCompl_two_pow_mul hc e).1

private theorem twoCompl_two_pow_mul {c : ℕ} (hc : Odd c) (e : ℕ) :
    twoCompl (2 ^ e * c) = c := (twoVal_and_twoCompl_two_pow_mul hc e).2

private def binaryDigits (m : ℕ) : Multiset ℕ :=
  if h : m = 0 then 0
  else Multiset.replicate (m % 2) 1 + (binaryDigits (m / 2)).map (2 * ·)
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem multiset_sum_map_mul_left (k : ℕ) (s : Multiset ℕ) :
    (s.map (k * ·)).sum = k * s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih, mul_add]

private theorem multiset_sum_map_mul_right (k : ℕ) (s : Multiset ℕ) :
    (s.map (· * k)).sum = s.sum * k := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih, add_mul]

private theorem mem_binaryDigits_exists_pow {m x : ℕ} (hx : x ∈ binaryDigits m) :
    ∃ e : ℕ, x = 2 ^ e := by
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    rw [binaryDigits] at hx
    split_ifs at hx with hm
    · simp at hx
    · rcases Multiset.mem_add.mp hx with hx | hx
      · exact ⟨0, (Multiset.mem_replicate.mp hx).2⟩
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨e, rfl⟩ := ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide)) hy
        exact ⟨e + 1, by rw [pow_succ']⟩

private theorem sum_binaryDigits (m : ℕ) : (binaryDigits m).sum = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [binaryDigits]
    split_ifs with hm
    · subst hm; simp
    · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
        multiset_sum_map_mul_left,
        ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide))]
      omega

private theorem count_binaryDigits_pow (m e : ℕ) :
    (binaryDigits m).count (2 ^ e) = (m / 2 ^ e) % 2 := by
  induction m using Nat.strong_induction_on generalizing e with
  | ind m ih =>
    rw [binaryDigits]
    split_ifs with hm
    · subst hm; simp
    · rw [Multiset.count_add]
      cases e with
      | zero =>
        simp only [pow_zero, Nat.div_one, Multiset.count_replicate_self]
        have h0 : ((binaryDigits (m / 2)).map (2 * ·)).count 1 = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ by
            obtain ⟨_, _, hy⟩ := Multiset.mem_map.mp hmem; omega
        omega
      | succ e =>
        rw [pow_succ']
        have hrep : (Multiset.replicate (m % 2) 1).count (2 * 2 ^ e) = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ by
            have hpow : 0 < 2 ^ e := Nat.pow_pos (by decide)
            have heq := (Multiset.mem_replicate.mp hmem).2
            omega
        have hmap : ((binaryDigits (m / 2)).map (2 * ·)).count (2 * 2 ^ e) =
            (binaryDigits (m / 2)).count (2 ^ e) :=
          Multiset.count_map_eq_count' (2 * ·) _ (fun _ _ h ↦ by dsimp at h; omega) (2 ^ e)
        rw [hrep, zero_add, hmap,
          ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide)) e,
          Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ e), mul_comm (2 ^ e) 2]

private theorem sum_binary_digits_eq_self :
    ∀ {K m : ℕ}, m < 2 ^ K → ∑ e ∈ Finset.range K, ((m / 2 ^ e) % 2) * 2 ^ e = m
  | 0, m, hm => by
    have hm0 : m = 0 := by simpa using hm
    subst hm0; simp
  | K + 1, m, hm => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one, pow_succ']
    have hpull :
        ∑ k ∈ Finset.range K, (m / (2 * 2 ^ k) % 2) * (2 * 2 ^ k) =
          2 * ∑ k ∈ Finset.range K, ((m / 2 / 2 ^ k) % 2) * 2 ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ k), mul_comm (2 ^ k) 2, mul_left_comm]
    have hlt : m / 2 < 2 ^ K := by
      rw [pow_succ'] at hm; omega
    rw [hpull, sum_binary_digits_eq_self hlt]
    omega

private theorem binary_digit_of_sum_lt_two :
    ∀ {K : ℕ} {d : ℕ → ℕ}, (∀ k < K, d k < 2) → ∀ {e : ℕ}, e < K →
      ((∑ k ∈ Finset.range K, d k * 2 ^ k) / 2 ^ e) % 2 = d e
  | 0, _, _, _, he => absurd he (Nat.not_lt_zero _)
  | K + 1, d, hd, e, he => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ']
    have hpull :
        ∑ k ∈ Finset.range K, d (k + 1) * (2 * 2 ^ k) =
          2 * ∑ k ∈ Finset.range K, d (k + 1) * 2 ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm (d (k + 1)) 2 (2 ^ k)
    rw [hpull]
    set S := ∑ k ∈ Finset.range K, d (k + 1) * 2 ^ k
    have hd0 : d 0 < 2 := hd 0 (Nat.zero_lt_succ K)
    cases e with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      omega
    | succ e =>
      have hdiv : (2 * S + d 0) / 2 ^ (e + 1) = S / 2 ^ e := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * S + d 0) / 2 = S by omega]
      rw [hdiv]
      exact binary_digit_of_sum_lt_two (d := fun k ↦ d (k + 1))
        (fun k hk ↦ hd (k + 1) (Nat.succ_lt_succ hk)) (Nat.lt_of_succ_lt_succ he)

private def glaisherSplitMultiset (t : Multiset ℕ) : Multiset ℕ :=
  t.bind fun b ↦ Multiset.replicate (2 ^ twoVal b) (twoCompl b)

private theorem sum_glaisherSplitMultiset (t : Multiset ℕ) :
    (glaisherSplitMultiset t).sum = t.sum := by
  dsimp [glaisherSplitMultiset]
  induction t using Multiset.induction with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.cons_bind, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      twoPow_mul_twoCompl, ih, Multiset.sum_cons]

private theorem odd_of_mem_glaisherSplitMultiset {t : Multiset ℕ} (ht : ∀ b ∈ t, 0 < b)
    {c : ℕ} (hc : c ∈ glaisherSplitMultiset t) : Odd c := by
  dsimp [glaisherSplitMultiset] at hc
  obtain ⟨b, hb, hcb⟩ := Multiset.mem_bind.mp hc
  rw [(Multiset.mem_replicate.mp hcb).2]
  exact odd_twoCompl (ht b hb)

private theorem lt_two_pow_mul_of_le {n K e c : ℕ} (hnK : n < 2 ^ K) (hKe : K ≤ e)
    (hc0 : 0 < c) : n < 2 ^ e * c :=
  lt_of_lt_of_le hnK
    ((Nat.pow_le_pow_right (by decide) hKe).trans (Nat.le_mul_of_pos_right _ hc0))

private theorem count_glaisherSplitMultiset_of_odd {n : ℕ} {t : Multiset ℕ}
    (ht_pos : ∀ b ∈ t, 0 < b) (ht_le : ∀ b ∈ t, b ≤ n) {c : ℕ} (hc : Odd c) :
    (glaisherSplitMultiset t).count c =
      ∑ e ∈ Finset.range n, t.count (2 ^ e * c) * 2 ^ e := by
  have hc0 : 0 < c := by obtain ⟨k, rfl⟩ := hc; omega
  dsimp [glaisherSplitMultiset]
  induction t using Multiset.induction with
  | empty => simp
  | cons b t ih =>
    have hb0 : 0 < b := ht_pos b (Multiset.mem_cons_self b t)
    have hbn : b ≤ n := ht_le b (Multiset.mem_cons_self b t)
    have iht := ih (fun x hx ↦ ht_pos x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ ht_le x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.cons_bind, Multiset.count_add, iht]
    have hsplit :
        ∑ e ∈ Finset.range n, (b ::ₘ t).count (2 ^ e * c) * 2 ^ e =
          (∑ e ∈ Finset.range n, (if 2 ^ e * c = b then 2 ^ e else 0)) +
            ∑ e ∈ Finset.range n, t.count (2 ^ e * c) * 2 ^ e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Multiset.count_cons]
      split_ifs with heq
      · rw [add_mul, one_mul, add_comm]
      · simp
    rw [hsplit]
    congr 1
    by_cases hcb : c = twoCompl b
    · rw [Multiset.count_replicate]
      simp only [hcb.symm, ↓reduceIte]
      have hbfac : b = 2 ^ twoVal b * c := by rw [hcb, twoPow_mul_twoCompl]
      have hval_lt : twoVal b < n := by
        by_contra hge
        have hgt := lt_two_pow_mul_of_le (Nat.lt_pow_self (by decide)) (Nat.not_lt.mp hge) hc0
        omega
      rw [Finset.sum_eq_single (twoVal b)]
      · simp [hbfac.symm]
      · intro e _ hne
        split_ifs with heq
        · exfalso; apply hne
          have hv := congr_arg twoVal heq
          rwa [twoVal_two_pow_mul hc e] at hv
        · rfl
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hval_lt) hnot
    · rw [Multiset.count_replicate]
      simp only [Ne.symm hcb, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      split_ifs with heq
      · exfalso; apply hcb
        have hcpl := congr_arg twoCompl heq
        rwa [twoCompl_two_pow_mul hc e] at hcpl
      · rfl

private def glaisherMergeMultiset (s : Multiset ℕ) : Multiset ℕ :=
  s.toFinset.val.bind fun c ↦ (binaryDigits (s.count c)).map (· * c)

private theorem sum_glaisherMergeMultiset (s : Multiset ℕ) :
    (glaisherMergeMultiset s).sum = s.sum := by
  dsimp [glaisherMergeMultiset]
  rw [Multiset.sum_bind]
  change (∑ c ∈ s.toFinset, ((binaryDigits (s.count c)).map (· * c)).sum) = s.sum
  have hterm :
      (∑ c ∈ s.toFinset, ((binaryDigits (s.count c)).map (· * c)).sum) =
        ∑ c ∈ s.toFinset, s.count c • c :=
    Finset.sum_congr rfl fun c _ ↦ by
      rw [multiset_sum_map_mul_right, sum_binaryDigits, smul_eq_mul]
  rw [hterm, Finset.sum_multiset_count]

private theorem pos_of_mem_glaisherMergeMultiset {s : Multiset ℕ} (hs : ∀ c ∈ s, 0 < c)
    {b : ℕ} (hb : b ∈ glaisherMergeMultiset s) : 0 < b := by
  dsimp [glaisherMergeMultiset] at hb
  obtain ⟨c, hc, hbc⟩ := Multiset.mem_bind.mp hb
  rw [Multiset.mem_dedup] at hc
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hbc
  obtain ⟨e, rfl⟩ := mem_binaryDigits_exists_pow hx
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (hs c hc)

private theorem count_glaisherMergeMultiset_two_pow_mul {s : Multiset ℕ}
    (hs : ∀ x ∈ s, Odd x) {c : ℕ} (hc : Odd c) (e : ℕ) :
    (glaisherMergeMultiset s).count (2 ^ e * c) = (s.count c / 2 ^ e) % 2 := by
  have hc0 : 0 < c := by obtain ⟨k, rfl⟩ := hc; omega
  dsimp [glaisherMergeMultiset]
  rw [Multiset.count_bind]
  change (∑ x ∈ s.toFinset, ((binaryDigits (s.count x)).map (· * x)).count (2 ^ e * c)) =
    (s.count c / 2 ^ e) % 2
  have hother : ∀ x ∈ s.toFinset, x ≠ c →
      ((binaryDigits (s.count x)).map (· * x)).count (2 ^ e * c) = 0 := by
    intro x hx hne
    rw [Multiset.mem_toFinset] at hx
    refine Multiset.count_eq_zero.mpr fun hmem ↦ hne ?_
    obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.mp hmem
    obtain ⟨e', rfl⟩ := mem_binaryDigits_exists_pow hy
    have hcpl := congr_arg twoCompl hyx
    rwa [twoCompl_two_pow_mul (hs x hx) e', twoCompl_two_pow_mul hc e] at hcpl
  by_cases hcs : c ∈ s.toFinset
  · rw [Finset.sum_eq_single c hother (fun hnot ↦ absurd hcs hnot),
      Multiset.count_map_eq_count' (· * c) _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hc0 h)
        (2 ^ e),
      count_binaryDigits_pow]
  · rw [Finset.sum_eq_zero fun x hx ↦ hother x hx (fun heq ↦ hcs (heq ▸ hx)),
      Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hcs)]
    simp

private def glaisherSplitPartition {n : ℕ}
    (p : {p : Nat.Partition n // p ∈ Nat.Partition.distincts n}) :
    {q : Nat.Partition n // q ∈ Nat.Partition.odds n} := by
  have hodd : ∀ c ∈ glaisherSplitMultiset p.1.parts, Odd c :=
    fun _ hc ↦ odd_of_mem_glaisherSplitMultiset (fun _ hb ↦ p.1.parts_pos hb) hc
  refine ⟨⟨glaisherSplitMultiset p.1.parts, fun hc ↦ by obtain ⟨k, rfl⟩ := hodd _ hc; omega,
    (sum_glaisherSplitMultiset p.1.parts).trans p.1.parts_sum⟩, ?_⟩
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and, Nat.not_even_iff_odd]
  exact hodd

private def glaisherMergePartition {n : ℕ}
    (q : {q : Nat.Partition n // q ∈ Nat.Partition.odds n}) :
    {p : Nat.Partition n // p ∈ Nat.Partition.distincts n} := by
  have hq_odd : ∀ c ∈ q.1.parts, Odd c := by
    have hq := q.2
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and, Nat.not_even_iff_odd] at hq
    exact hq
  refine ⟨⟨glaisherMergeMultiset q.1.parts,
    fun hb ↦ pos_of_mem_glaisherMergeMultiset (fun _ hc ↦ q.1.parts_pos hc) hb,
    (sum_glaisherMergeMultiset q.1.parts).trans q.1.parts_sum⟩, ?_⟩
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
    Multiset.nodup_iff_count_le_one]
  intro b
  by_cases hb0 : 0 < b
  · have hbfac : b = 2 ^ twoVal b * twoCompl b := (twoPow_mul_twoCompl b).symm
    rw [hbfac, count_glaisherMergeMultiset_two_pow_mul hq_odd (odd_twoCompl hb0) (twoVal b)]
    omega
  · have hb_eq : b = 0 := by omega
    subst hb_eq
    rw [Multiset.count_eq_zero.mpr fun hmem ↦
      by have := pos_of_mem_glaisherMergeMultiset (fun _ hc ↦ q.1.parts_pos hc) hmem; omega]
    decide

/-- **Glaisher's base-2 bijection (`L179-180`)**: splitting even parts in half maps partitions into
distinct parts to partitions into odd parts; inversely, merging repeated parts in pairs maps
partitions into odd parts to partitions into distinct parts. -/
def glaisherEquiv (n : ℕ) :
    {p : Nat.Partition n // p ∈ Nat.Partition.distincts n} ≃
      {q : Nat.Partition n // q ∈ Nat.Partition.odds n} where
  toFun := glaisherSplitPartition
  invFun := glaisherMergePartition
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext; ext b
    have hnodup : p.1.parts.Nodup := by
      have hp := p.2
      simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp
    have hle1 : ∀ k, p.1.parts.count k ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup
    let q := glaisherSplitPartition p
    have hq_odd : ∀ c ∈ q.1.parts, Odd c := by
      have hq := q.2
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
        true_and, Nat.not_even_iff_odd] at hq
      exact hq
    change (glaisherMergeMultiset q.1.parts).count b = p.1.parts.count b
    by_cases hb0 : 0 < b
    · set e := twoVal b
      set c := twoCompl b
      have hc : Odd c := odd_twoCompl hb0
      have hc0 : 0 < c := by obtain ⟨k, hk⟩ := hc; omega
      have hbfac : b = 2 ^ e * c := (twoPow_mul_twoCompl b).symm
      by_cases hen : e < n
      · rw [hbfac, count_glaisherMergeMultiset_two_pow_mul hq_odd hc e]
        have hq_cnt : q.1.parts.count c =
            ∑ k ∈ Finset.range n, p.1.parts.count (2 ^ k * c) * 2 ^ k :=
          count_glaisherSplitMultiset_of_odd (fun _ hx ↦ p.1.parts_pos hx)
            (fun _ hx ↦ p.1.le_of_mem_parts hx) hc
        rw [hq_cnt]
        refine binary_digit_of_sum_lt_two (fun k _ ↦ ?_) hen
        exact Nat.lt_succ_of_le (hle1 _)
      · have hgt : n < b :=
          hbfac ▸ lt_two_pow_mul_of_le (Nat.lt_pow_self (by decide)) (Nat.not_lt.mp hen) hc0
        have hlhs : (glaisherMergeMultiset q.1.parts).count b = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦
            not_lt_of_ge ((glaisherMergePartition q).1.le_of_mem_parts hmem) hgt
        rw [hlhs, Multiset.count_eq_zero.mpr fun hmem ↦ not_lt_of_ge (p.1.le_of_mem_parts hmem) hgt]
    · have hb_eq : b = 0 := by omega
      subst hb_eq
      rw [Multiset.count_eq_zero.mpr fun hmem ↦
          by have := (glaisherMergePartition q).1.parts_pos hmem; omega,
        Multiset.count_eq_zero.mpr fun hmem ↦ by have := p.1.parts_pos hmem; omega]
  right_inv q := by
    apply Subtype.ext; apply Nat.Partition.ext; ext c
    have hq_odd : ∀ a ∈ q.1.parts, Odd a := by
      have hq := q.2
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
        true_and, Nat.not_even_iff_odd] at hq
      exact hq
    let p := glaisherMergePartition q
    change (glaisherSplitMultiset p.1.parts).count c = q.1.parts.count c
    by_cases hc : Odd c
    · rw [count_glaisherSplitMultiset_of_odd (fun _ hb ↦ p.1.parts_pos hb)
        (fun _ hb ↦ p.1.le_of_mem_parts hb) hc]
      have hterms :
          ∑ e ∈ Finset.range n, p.1.parts.count (2 ^ e * c) * 2 ^ e =
            ∑ e ∈ Finset.range n, ((q.1.parts.count c / 2 ^ e) % 2) * 2 ^ e :=
        Finset.sum_congr rfl fun e _ ↦ by
          change (glaisherMergeMultiset q.1.parts).count (2 ^ e * c) * 2 ^ e = _
          rw [count_glaisherMergeMultiset_two_pow_mul hq_odd hc e]
      have hlt : q.1.parts.count c < 2 ^ n :=
        lt_of_le_of_lt ((Multiset.count_le_card c q.1.parts).trans q.1.card_parts_le)
          (Nat.lt_pow_self (by decide))
      rw [hterms, sum_binary_digits_eq_self hlt]
    · rw [Multiset.count_eq_zero.mpr fun hmem ↦
          hc (odd_of_mem_glaisherSplitMultiset (fun _ hb ↦ p.1.parts_pos hb) hmem),
        Multiset.count_eq_zero.mpr fun hmem ↦ hc (hq_odd c hmem)]

/-- Forward multiplicity formula for `glaisherEquiv` (`distincts → odds`): for odd `c`, the
multiplicity of `c` in `(glaisherEquiv n p).1` equals `∑ e < n, p.count (2 ^ e * c) * 2 ^ e`. -/
@[simp]
theorem count_parts_glaisherEquiv_of_odd {n : ℕ}
    (p : {p : Nat.Partition n // p ∈ Nat.Partition.distincts n}) {c : ℕ} (hc : Odd c) :
    (glaisherEquiv n p).1.parts.count c =
      ∑ e ∈ Finset.range n, p.1.parts.count (2 ^ e * c) * 2 ^ e :=
  count_glaisherSplitMultiset_of_odd (fun _ hb ↦ p.1.parts_pos hb)
    (fun _ hb ↦ p.1.le_of_mem_parts hb) hc

/-- Forward multiplicity formula at even integers: every even integer has multiplicity `0` in
`(glaisherEquiv n p).1`. -/
@[simp]
theorem count_parts_glaisherEquiv_of_even {n : ℕ}
    (p : {p : Nat.Partition n // p ∈ Nat.Partition.distincts n}) {b : ℕ} (hb : Even b) :
    (glaisherEquiv n p).1.parts.count b = 0 :=
  Multiset.count_eq_zero.mpr fun hmem ↦
    (Nat.not_even_iff_odd.mpr (odd_of_mem_glaisherSplitMultiset
      (fun _ hx ↦ p.1.parts_pos hx) hmem)) hb

/-- Inverse multiplicity formula for `glaisherEquiv` (`odds → distincts`): at `2 ^ e * c` with
`Odd c`, the multiplicity in `((glaisherEquiv n).symm q).1` is `(q.1.parts.count c / 2 ^ e) % 2`. -/
@[simp]
theorem count_parts_glaisherEquiv_symm_two_pow_mul {n : ℕ}
    (q : {q : Nat.Partition n // q ∈ Nat.Partition.odds n}) {c : ℕ} (hc : Odd c) (e : ℕ) :
    ((glaisherEquiv n).symm q).1.parts.count (2 ^ e * c) =
      (q.1.parts.count c / 2 ^ e) % 2 := by
  have hq_odd : ∀ a ∈ q.1.parts, Odd a := by
    have hq := q.2
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and, Nat.not_even_iff_odd] at hq
    exact hq
  exact count_glaisherMergeMultiset_two_pow_mul hq_odd hc e

/-- Combinatorial proof via Glaisher's base-`2` bijection that `#(odds n) = #(distincts n)`. -/
theorem card_odds_eq_card_distincts_bijective (n : ℕ) :
    (Nat.Partition.odds n).card = (Nat.Partition.distincts n).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (glaisherEquiv n).symm

private theorem glaisher_eq_of_lists {n : ℕ} {l m : List ℕ}
    (hl : ∀ a ∈ l, 0 < a) (hm : ∀ a ∈ m, 0 < a) (hsum_l : l.sum = n) (hsum_m : m.sum = n)
    (hld : Equiv.cast (congrArg Nat.Partition hsum_l) (partitionOfList l hl) ∈
      Nat.Partition.distincts n)
    (hm_odd : ∀ a ∈ m, Odd a)
    (hcnt : ∀ c ∈ Finset.Icc 1 n, Odd c →
      (∑ e ∈ Finset.range n, (l.count (2 ^ e * c)) * 2 ^ e) = m.count c) :
    (glaisherEquiv n ⟨Equiv.cast (congrArg Nat.Partition hsum_l) (partitionOfList l hl), hld⟩).1 =
      Equiv.cast (congrArg Nat.Partition hsum_m) (partitionOfList m hm) := by
  apply Nat.Partition.ext
  refine Nat.Partition.parts_eq_of_count_succ fun k ↦ ?_
  set p : {p : Nat.Partition n // p ∈ Nat.Partition.distincts n} :=
    ⟨Equiv.cast (congrArg Nat.Partition hsum_l) (partitionOfList l hl), hld⟩
  set q : Nat.Partition n := Equiv.cast (congrArg Nat.Partition hsum_m) (partitionOfList m hm)
  have hq_parts : q.parts = (m : Multiset ℕ) := by
    rw [TauCeti.parts_equivCast hsum_m, partitionOfList_parts]
  have hp_parts : p.1.parts = (l : Multiset ℕ) := by
    rw [TauCeti.parts_equivCast hsum_l, partitionOfList_parts]
  by_cases hodd : Odd (k + 1)
  · rw [count_parts_glaisherEquiv_of_odd p hodd, hp_parts, hq_parts, Multiset.coe_count]
    by_cases hle : k + 1 ≤ n
    · rw [← hcnt (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hle⟩) hodd]
      simp [Multiset.coe_count]
    · have hl0 : ∀ e ∈ Finset.range n, l.count (2 ^ e * (k + 1)) * 2 ^ e = 0 := by
        intro e _
        have hnot : 2 ^ e * (k + 1) ∉ l := fun hmem ↦ by
          have hmem' : 2 ^ e * (k + 1) ∈ p.1.parts := hp_parts ▸ Multiset.mem_coe.mpr hmem
          have h1 := p.1.le_of_mem_parts hmem'
          have hpow : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
          nlinarith
        rw [List.count_eq_zero.mpr hnot, zero_mul]
      have hm_not : k + 1 ∉ m := fun hmem ↦ by
        have := List.le_sum_of_mem hmem
        omega
      have hsum0 : ∑ e ∈ Finset.range n, (l : Multiset ℕ).count (2 ^ e * (k + 1)) * 2 ^ e = 0 :=
        Finset.sum_eq_zero fun e he ↦ by simpa [Multiset.coe_count] using hl0 e he
      rw [hsum0, List.count_eq_zero.mpr hm_not]
  · have hev : Even (k + 1) := Nat.not_odd_iff_even.mp hodd
    rw [count_parts_glaisherEquiv_of_even p hev, hq_parts, Multiset.coe_count, eq_comm,
      List.count_eq_zero]
    exact fun hmem ↦ (Nat.not_even_iff_odd.mpr (hm_odd _ hmem)) hev

/-- **Table `\ref{gl6}`** (`n = 6`, `L183-191`): the 4 distinct partitions of `6` match the 4 odd
partitions of `6` under Glaisher's bijection (`6 ↔ 33`, `51 ↔ 51`, `42 ↔ 1^6`, `321 ↔ 31^3`). -/
theorem table_gl6 :
    (glaisherEquiv 6 ⟨partitionOfList [6] (by decide),
        mem_distincts_partitionOfList [6] (by decide) (by decide)⟩).1 =
        partitionOfList [3, 3] (by decide) ∧
      (glaisherEquiv 6 ⟨partitionOfList [5, 1] (by decide),
        mem_distincts_partitionOfList [5, 1] (by decide) (by decide)⟩).1 =
        partitionOfList [5, 1] (by decide) ∧
      (glaisherEquiv 6 ⟨partitionOfList [4, 2] (by decide),
        mem_distincts_partitionOfList [4, 2] (by decide) (by decide)⟩).1 =
        partitionOfList [1, 1, 1, 1, 1, 1] (by decide) ∧
      (glaisherEquiv 6 ⟨partitionOfList [3, 2, 1] (by decide),
        mem_distincts_partitionOfList [3, 2, 1] (by decide) (by decide)⟩).1 =
        partitionOfList [3, 1, 1, 1] (by decide) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact glaisher_eq_of_lists (n := 6) (l := [6]) (m := [3, 3])
      (by decide) (by decide) rfl rfl
      (mem_distincts_partitionOfList [6] (by decide) (by decide)) (by decide) (by decide)
  · exact glaisher_eq_of_lists (n := 6) (l := [5, 1]) (m := [5, 1])
      (by decide) (by decide) rfl rfl
      (mem_distincts_partitionOfList [5, 1] (by decide) (by decide)) (by decide) (by decide)
  · exact glaisher_eq_of_lists (n := 6) (l := [4, 2]) (m := [1, 1, 1, 1, 1, 1])
      (by decide) (by decide) rfl rfl
      (mem_distincts_partitionOfList [4, 2] (by decide) (by decide)) (by decide) (by decide)
  · exact glaisher_eq_of_lists (n := 6) (l := [3, 2, 1]) (m := [3, 1, 1, 1])
      (by decide) (by decide) rfl rfl
      (mem_distincts_partitionOfList [3, 2, 1] (by decide) (by decide)) (by decide) (by decide)

/-! ### Parity Splitting and Proposition `\ref{r1}` (`\overline{p}_1(n) = p(n)`) -/

private theorem sigma_prod_sub_ext {α : Type*} {f g : α → ℕ}
    {P : ∀ a, Nat.Partition (f a) → Prop} {Q : ∀ a, Nat.Partition (g a) → Prop}
    {x y : Σ a : α, {p : Nat.Partition (f a) // P a p} × {q : Nat.Partition (g a) // Q a q}}
    (h1 : x.1 = y.1) (h2 : x.2.1.1.parts = y.2.1.1.parts) (h3 : x.2.2.1.parts = y.2.2.1.parts) :
    x = y := by
  obtain ⟨a₁, ⟨p₁, _⟩, ⟨q₁, _⟩⟩ := x
  obtain ⟨a₂, ⟨p₂, _⟩, ⟨q₂, _⟩⟩ := y
  dsimp at h1 h2 h3
  subst h1
  exact congrArg (Sigma.mk a₁)
    (Prod.ext (Subtype.ext (Nat.Partition.ext h2)) (Subtype.ext (Nat.Partition.ext h3)))

/-- Canonical parity splitting of an arbitrary partition `κ : Nat.Partition n` into its odd parts
(summing to `k ≤ n`) and its even parts (summing to `n - k`). -/
def paritySplitEquiv (n : ℕ) :
    Nat.Partition n ≃
      Σ k : Fin (n + 1),
        {o // o ∈ Nat.Partition.odds k.1} ×
          {e // e ∈ Nat.Partition.restricted (n - k.1) Even} where
  toFun p :=
    let oParts := p.parts.filter Odd
    let eParts := p.parts.filter Even
    have hsplit : oParts + eParts = p.parts := by
      have h := Multiset.filter_add_not Odd p.parts
      rwa [show p.parts.filter (fun a ↦ ¬ Odd a) = eParts from by
        congr 1; ext a; exact Nat.not_odd_iff_even] at h
    have hsum : oParts.sum + eParts.sum = n := by
      rw [← Multiset.sum_add, hsplit, p.parts_sum]
    let k : Fin (n + 1) := ⟨oParts.sum, Nat.lt_succ_of_le (by omega)⟩
    let o : Nat.Partition k.1 :=
      ⟨oParts, fun hi ↦ p.parts_pos (Multiset.mem_of_mem_filter hi), rfl⟩
    let e : Nat.Partition (n - k.1) :=
      ⟨eParts, fun hi ↦ p.parts_pos (Multiset.mem_of_mem_filter hi), by
        change eParts.sum = n - oParts.sum; omega⟩
    ⟨k, ⟨o, by
        simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
          Finset.mem_univ, true_and, Nat.not_even_iff_odd]
        exact fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩,
      ⟨e, by
        simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩⟩
  invFun y :=
    ⟨y.2.1.1.parts + y.2.2.1.parts,
      fun ha ↦ (Multiset.mem_add.mp ha).elim y.2.1.1.parts_pos y.2.2.1.parts_pos,
      by
        rw [Multiset.sum_add, y.2.1.1.parts_sum, y.2.2.1.parts_sum]
        have hk : y.1.1 ≤ n := Nat.lt_succ_iff.mp y.1.2
        omega⟩
  left_inv p := by
    apply Nat.Partition.ext
    dsimp
    have h := Multiset.filter_add_not Odd p.parts
    rwa [show p.parts.filter (fun a ↦ ¬ Odd a) = p.parts.filter Even from by
      congr 1; ext a; exact Nat.not_odd_iff_even] at h
  right_inv y := by
    obtain ⟨k, ⟨o, ho⟩, ⟨e, he⟩⟩ := y
    have ho_odd : ∀ a ∈ o.parts, Odd a := by
      simpa only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and, Nat.not_even_iff_odd] using ho
    have he_ev : ∀ a ∈ e.parts, Even a := by
      simpa only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] using he
    have hfo : (o.parts + e.parts).filter Odd = o.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr ho_odd,
        Multiset.filter_eq_nil.mpr fun a ha ↦ Nat.not_odd_iff_even.mpr (he_ev a ha), add_zero]
    have hfe : (o.parts + e.parts).filter Even = e.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr
        fun a ha ↦ Nat.not_even_iff_odd.mpr (ho_odd a ha), zero_add,
        Multiset.filter_eq_self.mpr he_ev]
    refine sigma_prod_sub_ext (Fin.ext ?_) hfo hfe
    dsimp; rw [hfo, o.parts_sum]

@[simp]
theorem paritySplitEquiv_apply_fst_val (n : ℕ) (p : Nat.Partition n) :
    (paritySplitEquiv n p).1.1 = (p.parts.filter Odd).sum := by
  dsimp [paritySplitEquiv]

@[simp]
theorem paritySplitEquiv_apply_snd_fst_parts (n : ℕ) (p : Nat.Partition n) :
    (paritySplitEquiv n p).2.1.1.parts = p.parts.filter Odd := by
  dsimp [paritySplitEquiv]

@[simp]
theorem paritySplitEquiv_apply_snd_snd_parts (n : ℕ) (p : Nat.Partition n) :
    (paritySplitEquiv n p).2.2.1.parts = p.parts.filter Even := by
  dsimp [paritySplitEquiv]

@[simp]
theorem paritySplitEquiv_symm_apply_parts (n : ℕ)
    (y : Σ k : Fin (n + 1),
      {o // o ∈ Nat.Partition.odds k.1} × {e // e ∈ Nat.Partition.restricted (n - k.1) Even}) :
    ((paritySplitEquiv n).symm y).parts = y.2.1.1.parts + y.2.2.1.parts := by
  dsimp [paritySplitEquiv]

private def restricted_one_equiv_even (m : ℕ) :
    {q // q ∈ Nat.Partition.restricted m Even} ≃
      {q // q ∈ Nat.Partition.restricted m (fun a ↦ 1 < a ∧ a % 2 = (1 + 1) % 2)} :=
  Equiv.subtypeEquivRight fun q ↦ by
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall₂_congr fun a ha ↦ ?_
    have hapos : 0 < a := q.parts_pos ha
    rw [Nat.even_iff]
    omega

/-- **Proposition `\ref{r1}` (`L201-213`)**: bijection between ordinary partitions `P(n)` and
restricted overpartitions `\overline{P}_1(n)` (overpartitions whose non-overlined parts are even),
obtained by applying Glaisher's map to odd parts (overlining the resulting distinct parts) while
keeping even parts non-overlined. -/
def rOneOverpartitionEquiv (n : ℕ) :
    Nat.Partition n ≃ {x // x ∈ restrictedOverpartitions 1 n} :=
  ((paritySplitEquiv n).trans
    (Equiv.sigmaCongrRight fun k ↦
      Equiv.prodCongr (glaisherEquiv k.1).symm (restricted_one_equiv_even (n - k.1)))).trans
    (restrictedOverpartitionsEquiv 1 n).symm

@[simp]
theorem rOneOverpartitionEquiv_apply_fst_parts (n : ℕ) (p : Nat.Partition n) :
    (rOneOverpartitionEquiv n p).1.1.parts =
      ((glaisherEquiv (paritySplitEquiv n p).1.1).symm (paritySplitEquiv n p).2.1).1.parts +
        (paritySplitEquiv n p).2.2.1.parts := by
  dsimp [rOneOverpartitionEquiv]
  rw [restrictedOverpartitionsEquiv_symm_apply_fst_parts]
  rfl

@[simp]
theorem rOneOverpartitionEquiv_apply_snd (n : ℕ) (p : Nat.Partition n) :
    (rOneOverpartitionEquiv n p).1.2 =
      ((glaisherEquiv (paritySplitEquiv n p).1.1).symm
        (paritySplitEquiv n p).2.1).1.parts.toFinset := by
  dsimp [rOneOverpartitionEquiv]
  rw [restrictedOverpartitionsEquiv_symm_apply_snd]
  rfl

/-- **Proposition `\ref{r1}` (`L201-203`)**: for every `n`, `\overline{p}_1(n) = p(n)`. -/
theorem restrictedOverpartitionCount_one (n : ℕ) :
    restrictedOverpartitionCount 1 n = Fintype.card (Nat.Partition n) := by
  rw [restrictedOverpartitionCount_def, ← Fintype.card_coe]
  exact (Fintype.card_congr (rOneOverpartitionEquiv n)).symm

private theorem rOne_eq_of_lists {p_list o_list d_list e_list : List ℕ}
    (hp : ∀ a ∈ p_list, 0 < a) (hd : ∀ a ∈ d_list, 0 < a) (he : ∀ a ∈ e_list, 0 < a)
    (hsum_p : p_list.sum = 6) (hsum_split : d_list.sum + e_list.sum = 6)
    (hpo : (p_list.filter (fun a ↦ decide (Odd a))).Perm o_list)
    (hpe : (p_list.filter (fun a ↦ decide (Even a))).Perm e_list)
    (hcnt : o_list.count 1 % 2 = d_list.count 1 ∧
      (o_list.count 1 / 2) % 2 = d_list.count 2 ∧
      o_list.count 3 % 2 = d_list.count 3 ∧
      (o_list.count 1 / 4) % 2 = d_list.count 4 ∧
      o_list.count 5 % 2 = d_list.count 5 ∧
      (o_list.count 3 / 2) % 2 = d_list.count 6) :
    let κ : Nat.Partition 6 :=
      Equiv.cast (congrArg Nat.Partition hsum_p) (partitionOfList p_list hp)
    (rOneOverpartitionEquiv 6 κ).1 =
      (⟨(d_list : Multiset ℕ) + (e_list : Multiset ℕ),
        fun ha ↦ (Multiset.mem_add.mp ha).elim
          (fun h ↦ hd _ (Multiset.mem_coe.mp h)) (fun h ↦ he _ (Multiset.mem_coe.mp h)),
        by simpa [Multiset.sum_coe] using hsum_split⟩, d_list.toFinset) := by
  dsimp only
  set κ : Nat.Partition 6 := Equiv.cast (congrArg Nat.Partition hsum_p) (partitionOfList p_list hp)
  have hκ : κ.parts = (p_list : Multiset ℕ) := by
    rw [TauCeti.parts_equivCast hsum_p, partitionOfList_parts]
  have hf2 : (paritySplitEquiv 6 κ).2.1.1.parts = (o_list : Multiset ℕ) := by
    rw [paritySplitEquiv_apply_snd_fst_parts, hκ, Multiset.filter_coe]
    exact Multiset.coe_eq_coe.mpr hpo
  have hf3 : (paritySplitEquiv 6 κ).2.2.1.parts = (e_list : Multiset ℕ) := by
    rw [paritySplitEquiv_apply_snd_snd_parts, hκ, Multiset.filter_coe]
    exact Multiset.coe_eq_coe.mpr hpe
  set m := (paritySplitEquiv 6 κ).1.1
  set dPart := ((glaisherEquiv m).symm (paritySplitEquiv 6 κ).2.1).1
  have hgl : dPart.parts = (d_list : Multiset ℕ) := by
    have hq_parts : dPart.parts = ((partitionOfList d_list hd).parts) := by
      refine Nat.Partition.parts_eq_of_count_succ fun k ↦ ?_
      rw [partitionOfList_parts, Multiset.coe_count]
      by_cases hle : k + 1 ≤ 6
      · have hle' : k ≤ 5 := by omega
        interval_cases k
        · have hc := count_parts_glaisherEquiv_symm_two_pow_mul
            (paritySplitEquiv 6 κ).2.1 (⟨0, rfl⟩ : Odd 1) 0
          rw [pow_zero, one_mul, Nat.div_one, hf2, Multiset.coe_count] at hc
          exact hc.trans hcnt.1
        · have hc := count_parts_glaisherEquiv_symm_two_pow_mul
            (paritySplitEquiv 6 κ).2.1 (⟨0, rfl⟩ : Odd 1) 1
          rw [pow_one, mul_one, hf2, Multiset.coe_count] at hc
          exact hc.trans hcnt.2.1
        · have hc := count_parts_glaisherEquiv_symm_two_pow_mul
            (paritySplitEquiv 6 κ).2.1 (⟨1, rfl⟩ : Odd 3) 0
          rw [pow_zero, one_mul, Nat.div_one, hf2, Multiset.coe_count] at hc
          exact hc.trans hcnt.2.2.1
        · have hc := count_parts_glaisherEquiv_symm_two_pow_mul
            (paritySplitEquiv 6 κ).2.1 (⟨0, rfl⟩ : Odd 1) 2
          rw [show (2 : ℕ) ^ 2 * 1 = 4 by decide, hf2, Multiset.coe_count] at hc
          exact hc.trans hcnt.2.2.2.1
        · have hc := count_parts_glaisherEquiv_symm_two_pow_mul
            (paritySplitEquiv 6 κ).2.1 (⟨2, rfl⟩ : Odd 5) 0
          rw [pow_zero, one_mul, Nat.div_one, hf2, Multiset.coe_count] at hc
          exact hc.trans hcnt.2.2.2.2.1
        · have hc := count_parts_glaisherEquiv_symm_two_pow_mul
            (paritySplitEquiv 6 κ).2.1 (⟨1, rfl⟩ : Odd 3) 1
          rw [show (2 : ℕ) ^ 1 * 3 = 6 by decide, pow_one, hf2, Multiset.coe_count] at hc
          exact hc.trans hcnt.2.2.2.2.2
      · have hnot1 : k + 1 ∉ dPart.parts := fun hmem ↦ by
          have := dPart.le_of_mem_parts hmem
          omega
        have hnot2 : k + 1 ∉ d_list := fun hmem ↦ by
          have := List.le_sum_of_mem hmem
          omega
        rw [Multiset.count_eq_zero.mpr hnot1, List.count_eq_zero.mpr hnot2]
    simpa [partitionOfList_parts] using hq_parts
  ext1
  · ext1
    rw [rOneOverpartitionEquiv_apply_fst_parts]
    change dPart.parts + (paritySplitEquiv 6 κ).2.2.1.parts = (d_list : Multiset ℕ) + e_list
    rw [hgl, hf3]
  · rw [rOneOverpartitionEquiv_apply_snd]
    change dPart.parts.toFinset = d_list.toFinset
    rw [hgl]
    simp

private theorem rOne_pair_check {p_list o_list d_list e_list : List ℕ}
    (hp : ∀ a ∈ p_list, 0 < a) (hd : ∀ a ∈ d_list, 0 < a) (he : ∀ a ∈ e_list, 0 < a)
    (hsum_p : p_list.sum = 6) (hsum_split : d_list.sum + e_list.sum = 6)
    (hpo : (p_list.filter (fun a ↦ decide (Odd a))).Perm o_list)
    (hpe : (p_list.filter (fun a ↦ decide (Even a))).Perm e_list)
    (hcnt : o_list.count 1 % 2 = d_list.count 1 ∧
      (o_list.count 1 / 2) % 2 = d_list.count 2 ∧
      o_list.count 3 % 2 = d_list.count 3 ∧
      (o_list.count 1 / 4) % 2 = d_list.count 4 ∧
      o_list.count 5 % 2 = d_list.count 5 ∧
      (o_list.count 3 / 2) % 2 = d_list.count 6) :
    let κ : Nat.Partition 6 :=
      Equiv.cast (congrArg Nat.Partition hsum_p) (partitionOfList p_list hp)
    (rOneOverpartitionEquiv 6 κ).1.1.parts = (d_list : Multiset ℕ) + e_list ∧
      (rOneOverpartitionEquiv 6 κ).1.2 = d_list.toFinset := by
  have h := rOne_eq_of_lists hp hd he hsum_p hsum_split hpo hpe hcnt
  exact ⟨congrArg (fun x ↦ x.1.parts) h, congrArg Prod.snd h⟩

/-- **Table `\ref{r1ex}`** (`n = 6`, `L217-225`): verifies all `p(6) = 11` correspondences
between ordinary partitions of `6` and overpartitions in `\overline{P}_1(6)`. -/
theorem table_r1ex :
    let overEq (p_list d_list e_list : List ℕ) (hp : ∀ a ∈ p_list, 0 < a)
        (hsum : p_list.sum = 6) : Prop :=
      let κ : Nat.Partition 6 :=
        Equiv.cast (congrArg Nat.Partition hsum) (partitionOfList p_list hp)
      (rOneOverpartitionEquiv 6 κ).1.1.parts = (d_list : Multiset ℕ) + e_list ∧
        (rOneOverpartitionEquiv 6 κ).1.2 = d_list.toFinset
    overEq [6] [] [6] (by decide) rfl ∧
      overEq [5, 1] [5, 1] [] (by decide) rfl ∧
      overEq [4, 2] [] [4, 2] (by decide) rfl ∧
      overEq [4, 1, 1] [2] [4] (by decide) rfl ∧
      overEq [3, 3] [6] [] (by decide) rfl ∧
      overEq [3, 2, 1] [3, 1] [2] (by decide) rfl ∧
      overEq [3, 1, 1, 1] [3, 2, 1] [] (by decide) rfl ∧
      overEq [2, 2, 2] [] [2, 2, 2] (by decide) rfl ∧
      overEq [2, 2, 1, 1] [2] [2, 2] (by decide) rfl ∧
      overEq [2, 1, 1, 1, 1] [4] [2] (by decide) rfl ∧
      overEq [1, 1, 1, 1, 1, 1] [4, 2] [] (by decide) rfl := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rOne_pair_check (o_list := []) (by decide) (by decide) (by decide) rfl rfl (by decide)
      (by decide) (by decide)
  · exact rOne_pair_check (o_list := [5, 1]) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide)
  · exact rOne_pair_check (o_list := []) (by decide) (by decide) (by decide) rfl rfl (by decide)
      (by decide) (by decide)
  · exact rOne_pair_check (o_list := [1, 1]) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide)
  · exact rOne_pair_check (o_list := [3, 3]) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide)
  · exact rOne_pair_check (o_list := [3, 1]) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide)
  · exact rOne_pair_check (o_list := [3, 1, 1, 1]) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide)
  · exact rOne_pair_check (o_list := []) (by decide) (by decide) (by decide) rfl rfl (by decide)
      (by decide) (by decide)
  · exact rOne_pair_check (o_list := [1, 1]) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide)
  · exact rOne_pair_check (o_list := [1, 1, 1, 1]) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide)
  · exact rOne_pair_check (o_list := [1, 1, 1, 1, 1, 1]) (by decide) (by decide) (by decide) rfl rfl
      (by decide) (by decide) (by decide)

end Papers.arxiv_2505_22588

