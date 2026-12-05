module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molly Lynch, Michael Weselcouch,
   "Generalized Hockey Stick Theorem", arXiv:2506.16463 (v1), https://arxiv.org/abs/2506.16463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16463.Defs
public import PaperLib.Combinatorics.Enumerative.CylindricPartition.LatticePath

import Mathlib.Data.Nat.Choose.Sum

/-!
# Lattice Sequences, Lattice Path Equivalence, and Path Statistics

This module formalizes properties of lattice sequences, the finite enumeration of
`\mathcal{L}(m, n)`, the canonical equivalence with `CylindricPartition.LatticePath (0, 0) (m, n)`,
ascent sets `\mathrm{asc}(L)`, and path statistics `\omega_\eta`, `\gamma_\eta`, `\mu_\eta`
from Section 2.4 of Molly Lynch and Michael Weselcouch, *Generalized Hockey Stick Theorem*
(`arXiv:2506.16463`). All results are proved under standard Lean axioms.

## Main declarations

* `LatticeSequence.entries_length_eq`, `LatticeSequence.entry_mono`, `LatticeSequence.ext_entry`:
  Structural indexing and extensionality API for lattice sequences.
* `LatticeSequence.subseq_append_subseq`, `shiftAdd_shiftSub`: Slice and shift lemmas.
* `mem_latticeSequences_iff`, `card_latticeSequences`: Membership characterization and binomial
  enumeration `|\mathcal{L}(m, n)| = \binom{m+n}{m}`.
* `latticeSequencesEquivLatticePath`, `latticeSequencesEquivLatticePath_apply_eastHeight`:
  Canonical equivalence between `\mathcal{L}(m, n)` and northeast lattice paths from `(0, 0)`
  to `(m, n)`.
* `mem_ascentSet_iff`, `ascentSetList_subseq_zero_eq`: Ascent set characterization and prefix
  restriction.
* `LatticeSequence.omega`, `LatticeSequence.gamma`, `LatticeSequence.mu` API lemmas: Boundary
  jump, last pre-`\eta` ascent, and shelf-length identities.

## Source correspondence

* Section 2.4 (lattice sequence properties, slicing, shifts): `LatticeSequence.entries_length_eq`,
  `LatticeSequence.entry_mono`, `LatticeSequence.subseq_append_subseq`, `shiftAdd_shiftSub`.
* Section 2.4 (`\mathcal{L}(m, n)`): `mem_latticeSequences_iff`, `card_latticeSequences`,
  `latticeSequencesEquivLatticePath`.
* Section 2.4 (Definition of `\mathrm{asc}(L)` and worked example): `mem_ascentSet_iff`,
  `exampleAscentSeq`, `exampleAscentSeq_mem`, `exampleAscentSeq_ascentSet`.
* Section 2.4 (`\omega_\eta`, `\gamma_\eta`, `\mu_\eta` and worked example at `\eta = 9`):
  `LatticeSequence.mu_int_eq`, `LatticeSequence.entry_eq_of_sub_mu_le`, `exampleStatsSeq`,
  `exampleStatsSeq_omega`, `exampleStatsSeq_gamma`, `exampleStatsSeq_mu`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16463

open PaperLib

/-! ### Lattice sequences -/

namespace LatticeSequence

theorem width_def (L : LatticeSequence) : L.width = L.entries.length - 2 := rfl
theorem entries_length_eq (L : LatticeSequence) : L.entries.length = L.width + 2 := by
  have := L.two_le_length; rw [width_def]; omega
theorem height_def (L : LatticeSequence) :
    L.height = L.entries.getLast (by intro h; have := L.two_le_length; simp [h] at this) := rfl
theorem entry_def (L : LatticeSequence) (i : ℕ) : L.entry i = L.entries.getD i 0 := rfl

theorem entry_eq_getElem (L : LatticeSequence) {i : ℕ} (hi : i < L.entries.length) :
    L.entry i = L.entries[i] := by
  simp [entry_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem entry_eq_zero_of_gt (L : LatticeSequence) {i : ℕ} (hi : L.width + 1 < i) :
    L.entry i = 0 := by
  have hlen : L.entries.length ≤ i := by rw [L.entries_length_eq]; omega
  simp [entry_def, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

@[simp] theorem entry_zero (L : LatticeSequence) : L.entry 0 = 0 := by
  have hpos : 0 < L.entries.length := by have := L.two_le_length; omega
  rw [L.entry_eq_getElem hpos, ← List.head_eq_getElem]; exact L.head_eq_zero

@[simp] theorem entry_width_add_one (L : LatticeSequence) : L.entry (L.width + 1) = L.height := by
  have hlt : L.width + 1 < L.entries.length := by rw [L.entries_length_eq]; omega
  rw [L.entry_eq_getElem hlt, height_def, List.getLast_eq_getElem]
  congr 1; rw [L.entries_length_eq]; omega

theorem entry_mono (L : LatticeSequence) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L.width + 1) :
    L.entry i ≤ L.entry j := by
  have hjlt : j < L.entries.length := by rw [L.entries_length_eq]; omega
  have hilt : i < L.entries.length := Nat.lt_of_le_of_lt hij hjlt
  rw [L.entry_eq_getElem hilt, L.entry_eq_getElem hjlt]
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp L.monotone i j hilt hjlt hlt

theorem entry_le_height (L : LatticeSequence) (i : ℕ) : L.entry i ≤ L.height := by
  by_cases hi : i ≤ L.width + 1
  · simpa [entry_width_add_one] using L.entry_mono hi le_rfl
  · rw [L.entry_eq_zero_of_gt (Nat.lt_of_not_ge hi)]; exact Nat.zero_le _

theorem mem_entries_le_height (L : LatticeSequence) {x : ℕ} (hx : x ∈ L.entries) :
    x ≤ L.height := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [← L.entry_eq_getElem hi]; exact L.entry_le_height i

theorem ext_entry {L₁ L₂ : LatticeSequence} (hw : L₁.width = L₂.width)
    (he : ∀ i ≤ L₁.width + 1, L₁.entry i = L₂.entry i) : L₁ = L₂ := by
  apply LatticeSequence.ext; apply List.ext_getElem
  · rw [L₁.entries_length_eq, L₂.entries_length_eq, hw]
  · intro i h1 h2
    have hi : i ≤ L₁.width + 1 := by rw [L₁.entries_length_eq] at h1; omega
    rw [← L₁.entry_eq_getElem h1, ← L₂.entry_eq_getElem h2]; exact he i hi

/-! ### Subsequences, suffixes, and shifts -/

theorem subseq_def (L : LatticeSequence) (i j : ℕ) :
    L.subseq i j = (L.entries.drop i).take (j + 1 - i) := rfl
theorem suffix_def (L : LatticeSequence) (i : ℕ) : L.suffix i = L.entries.drop i := rfl
@[simp] theorem subseq_length (L : LatticeSequence) (i j : ℕ) :
    (L.subseq i j).length = min (j + 1 - i) (L.entries.length - i) := by simp [subseq_def]
theorem subseq_zero_length (L : LatticeSequence) {η : ℕ} (hη : η ≤ L.width + 1) :
    (L.subseq 0 η).length = η + 1 := by rw [subseq_length, L.entries_length_eq]; omega
theorem subseq_length_of_le (L : LatticeSequence) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ L.width + 1) : (L.subseq i j).length = j + 1 - i := by
  rw [subseq_length, L.entries_length_eq]; omega

@[simp] theorem subseq_zero_width_add_one (L : LatticeSequence) :
    L.subseq 0 (L.width + 1) = L.entries := by
  rw [subseq_def, List.drop_zero, show L.width + 1 + 1 = L.entries.length from by
    rw [L.entries_length_eq]]
  exact List.take_length

theorem getD_subseq (L : LatticeSequence) {i j k : ℕ} (hk : k < j + 1 - i) :
    (L.subseq i j).getD k 0 = L.entry (i + k) := by
  rw [subseq_def, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk,
    List.getElem?_drop, ← List.getD_eq_getElem?_getD, entry_def]

theorem getD_subseq_zero (L : LatticeSequence) {η k : ℕ} (hk : k ≤ η) :
    (L.subseq 0 η).getD k 0 = L.entry k := by
  simpa using L.getD_subseq (i := 0) (j := η) (k := k) (by omega)

@[simp] theorem suffix_zero (L : LatticeSequence) : L.suffix 0 = L.entries := by simp [suffix_def]
@[simp] theorem suffix_length (L : LatticeSequence) (i : ℕ) :
    (L.suffix i).length = L.entries.length - i := by simp [suffix_def]
theorem getD_suffix (L : LatticeSequence) (i k : ℕ) :
    (L.suffix i).getD k 0 = L.entry (i + k) := by
  simp [suffix_def, entry_def, List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem subseq_zero_append_suffix (L : LatticeSequence) (i : ℕ) :
    L.subseq 0 i ++ L.suffix (i + 1) = L.entries := by simp [subseq_def, suffix_def]

theorem subseq_append_subseq (L : LatticeSequence) {i m j : ℕ}
    (him : i ≤ m + 1) (hmj : m + 1 ≤ j + 1) :
    L.subseq i m ++ L.subseq (m + 1) j = L.subseq i j := by
  simp only [subseq_def]
  have hdrop : (L.entries.drop i).drop (m + 1 - i) = L.entries.drop (m + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [← hdrop, ← List.take_add]; congr 1; omega

end LatticeSequence

theorem shiftAdd_def (s : List ℕ) (a : ℕ) : shiftAdd s a = s.map (· + a) := rfl
@[simp] theorem shiftAdd_nil (a : ℕ) : shiftAdd [] a = [] := rfl
@[simp] theorem shiftAdd_cons (x : ℕ) (s : List ℕ) (a : ℕ) :
    shiftAdd (x :: s) a = (x + a) :: shiftAdd s a := rfl
@[simp] theorem shiftAdd_length (s : List ℕ) (a : ℕ) :
    (shiftAdd s a).length = s.length := by simp [shiftAdd_def]
@[simp] theorem shiftAdd_append (s t : List ℕ) (a : ℕ) :
    shiftAdd (s ++ t) a = shiftAdd s a ++ shiftAdd t a := by simp [shiftAdd_def]
@[simp] theorem shiftAdd_zero (s : List ℕ) : shiftAdd s 0 = s := by simp [shiftAdd_def]

theorem shiftAdd_shiftAdd (s : List ℕ) (a b : ℕ) :
    shiftAdd (shiftAdd s a) b = shiftAdd s (a + b) := by
  simp [shiftAdd_def, List.map_map, Function.comp_def, Nat.add_assoc]

theorem getD_shiftAdd (s : List ℕ) (a i : ℕ) (hi : i < s.length) :
    (shiftAdd s a).getD i 0 = s.getD i 0 + a := by
  simp [shiftAdd_def, List.getD_eq_getElem?_getD, hi]

theorem shiftSub_def (s : List ℕ) (a : ℕ) : shiftSub s a = s.map (· - a) := rfl
@[simp] theorem shiftSub_nil (a : ℕ) : shiftSub [] a = [] := rfl
@[simp] theorem shiftSub_cons (x : ℕ) (s : List ℕ) (a : ℕ) :
    shiftSub (x :: s) a = (x - a) :: shiftSub s a := rfl
@[simp] theorem shiftSub_length (s : List ℕ) (a : ℕ) :
    (shiftSub s a).length = s.length := by simp [shiftSub_def]
@[simp] theorem shiftSub_append (s t : List ℕ) (a : ℕ) :
    shiftSub (s ++ t) a = shiftSub s a ++ shiftSub t a := by simp [shiftSub_def]
@[simp] theorem shiftSub_zero (s : List ℕ) : shiftSub s 0 = s := by simp [shiftSub_def]

@[simp] theorem shiftSub_shiftAdd (s : List ℕ) (a : ℕ) : shiftSub (shiftAdd s a) a = s := by
  simp [shiftSub_def, shiftAdd_def, List.map_map, Function.comp_def]

theorem shiftAdd_shiftSub (s : List ℕ) (a : ℕ) (h : ∀ x ∈ s, a ≤ x) :
    shiftAdd (shiftSub s a) a = s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [Nat.sub_add_cancel h.1, ih h.2]

theorem getD_shiftSub (s : List ℕ) (a i : ℕ) :
    (shiftSub s a).getD i 0 = s.getD i 0 - a := by
  by_cases hi : i < s.length
  · simp [shiftSub_def, List.getD_eq_getElem?_getD, hi]
  · have hle : s.length ≤ i := Nat.le_of_not_lt hi
    have hle' : (shiftSub s a).length ≤ i := by simpa using hle
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle, List.getElem?_eq_none hle']

theorem pairwise_le_shiftAdd {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (a : ℕ) :
    (shiftAdd s a).Pairwise (· ≤ ·) := by
  rw [shiftAdd_def, List.pairwise_map]; exact hs.imp fun hab ↦ Nat.add_le_add_right hab a

theorem pairwise_le_shiftSub {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (a : ℕ) :
    (shiftSub s a).Pairwise (· ≤ ·) := by
  rw [shiftSub_def, List.pairwise_map]; exact hs.imp fun hab ↦ Nat.sub_le_sub_right hab a

/-! ### Enumeration of `\mathcal{L}(m, n)` -/

namespace LatticeSequence

theorem snocClamp_def (L : LatticeSequence) (n : ℕ) :
    (L.snocClamp n).entries = L.entries ++ [max L.height n] := rfl

@[simp] theorem width_snocClamp (L : LatticeSequence) (n : ℕ) :
    (L.snocClamp n).width = L.width + 1 := by
  rw [width_def, snocClamp_def, List.length_append, List.length_singleton, L.entries_length_eq]
  omega

@[simp] theorem height_snocClamp (L : LatticeSequence) (n : ℕ) :
    (L.snocClamp n).height = max L.height n := by simp [height_def, snocClamp_def]

theorem entries_snocClamp_of_le (L : LatticeSequence) {n : ℕ} (hn : L.height ≤ n) :
    (L.snocClamp n).entries = L.entries ++ [n] := by simp [snocClamp_def, max_eq_right hn]

theorem snocClamp_injective (n : ℕ) :
    Function.Injective (fun L : LatticeSequence ↦ L.snocClamp n) := by
  intro L₁ L₂ h
  have hent := congrArg LatticeSequence.entries h
  simp only [snocClamp_def] at hent
  apply LatticeSequence.ext
  simpa [List.dropLast_append_of_ne_nil] using congrArg List.dropLast hent

end LatticeSequence

private theorem latticeSequences_zero (n : ℕ) :
    latticeSequences 0 n = {⟨[0, n], by simp, by simp, by simp⟩} := by
  rw [latticeSequences_def]; rfl

private theorem latticeSequences_succ (m n : ℕ) :
    latticeSequences (m + 1) n =
      (Finset.range (n + 1)).biUnion fun a ↦
        (latticeSequences m a).image fun L ↦ L.snocClamp n := by
  simp only [latticeSequences_def]; rfl

@[simp, grind =]
theorem mem_latticeSequences_iff (L : LatticeSequence) (m n : ℕ) :
    L ∈ latticeSequences m n ↔ L.width = m ∧ L.height = n := by
  induction m generalizing L n with
  | zero =>
    rw [latticeSequences_zero, Finset.mem_singleton]
    constructor
    · rintro rfl; refine ⟨?_, ?_⟩ <;> simp [LatticeSequence.width_def, LatticeSequence.height_def]
    · rintro ⟨hw, hh⟩
      apply LatticeSequence.ext_entry
      · rw [hw]; rfl
      · intro i hi; rw [hw] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [L.entry_zero]; rfl
        · rw [← L.entry_width_add_one, hw] at hh; exact hh
  | succ m ih =>
    rw [latticeSequences_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨L', hL', rfl⟩
      obtain ⟨hw', hh'⟩ := (ih L' a).mp hL'
      have hale : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      exact ⟨by simp [hw'], by simp [hh', max_eq_right hale]⟩
    · rintro ⟨hw, hh⟩
      have hlen : L.entries.length = m + 3 := by rw [L.entries_length_eq, hw]
      have hne : L.entries ≠ [] := by intro h; simp [h] at hlen
      let L' : LatticeSequence :=
        { entries := L.entries.dropLast
          two_le_length := by simp [hlen]
          head_eq_zero := by
            have hpos : 0 < L.entries.dropLast.length := by simp [hlen]
            rw [List.head_eq_getElem, List.getElem_dropLast hpos, ← List.head_eq_getElem hne]
            exact L.head_eq_zero
          monotone := L.monotone.sublist (List.dropLast_prefix _).sublist }
      have hL'w : L'.width = m := by simp [L', LatticeSequence.width_def, hlen]
      have hL'h : L'.height ≤ n := by
        rw [← hh, ← L.entry_width_add_one, hw, ← L'.entry_width_add_one, hL'w]
        have hlt1 : m + 1 < L'.entries.length := by rw [L'.entries_length_eq, hL'w]; omega
        have hlt2 : m + 1 < L.entries.length := by rw [hlen]; omega
        rw [L'.entry_eq_getElem hlt1, show L'.entries[m + 1] = L.entries[m + 1] by
          simp [L', List.getElem_dropLast], ← L.entry_eq_getElem hlt2]
        exact L.entry_mono (by omega) (by rw [hw])
      refine ⟨L'.height, Finset.mem_range.mpr (Nat.lt_succ_of_le hL'h), Finset.mem_image.mpr ?_⟩
      refine ⟨L', (ih L' L'.height).mpr ⟨hL'w, rfl⟩, LatticeSequence.ext ?_⟩
      rw [L'.entries_snocClamp_of_le hL'h]
      have hlast : L.entries.getLast hne = n := hh
      simpa [L', ← hlast] using List.dropLast_append_getLast hne

/-- The cardinality of `\mathcal{L}(m, n)` equals `\binom{m + n}{m}`. -/
theorem card_latticeSequences (m n : ℕ) :
    (latticeSequences m n).card = (m + n).choose m := by
  induction m generalizing n with
  | zero => rw [latticeSequences_zero, Finset.card_singleton]; simp
  | succ m ih =>
    rw [latticeSequences_succ, Finset.card_biUnion]
    · calc
        ∑ a ∈ Finset.range (n + 1), ((latticeSequences m a).image (·.snocClamp n)).card
          = ∑ a ∈ Finset.range (n + 1), (a + m).choose m := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.card_image_of_injective _ (LatticeSequence.snocClamp_injective n), ih a,
              Nat.add_comm]
        _ = (n + m + 1).choose (m + 1) := Nat.sum_range_add_choose n m
        _ = (m + 1 + n).choose (m + 1) := by congr 1; omega
    · intro a₁ _ a₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
      rintro L ⟨L₁, hL₁, rfl⟩ ⟨L₂, hL₂, heq⟩
      have h12 := LatticeSequence.snocClamp_injective n heq
      subst h12
      rw [mem_latticeSequences_iff] at hL₁ hL₂
      exact hne (hL₁.2.symm.trans hL₂.2)

/-! ### Canonical `CylindricPartition.LatticePath` bridge -/

private theorem range_entry_pairwise {m : ℕ} {L : LatticeSequence} (hw : L.width = m) :
    ((List.range m).map fun t ↦ (L.entry (t + 1) : ℤ)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map, List.length_range] at hi hj
  simp only [List.getElem_map, List.getElem_range]
  exact Int.ofNat_le.mpr (L.entry_mono (by omega) (by omega))

private theorem range_entry_bounds (m : ℕ) {n : ℕ} {L : LatticeSequence} (hh : L.height = n)
    (h : ℤ) (hm : h ∈ (List.range m).map fun t ↦ (L.entry (t + 1) : ℤ)) : 0 ≤ h ∧ h ≤ n := by
  simp only [List.mem_map, List.mem_range] at hm
  rcases hm with ⟨t, _, rfl⟩
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (hh ▸ L.entry_le_height (t + 1))⟩

/-- Canonical equivalence between `\mathcal{L}(m, n)` and northeast lattice paths from `(0, 0)`
to `(m, n)`, sending a lattice sequence `(L_0, L_1, \dots, L_{m+1})` to the path whose `(t + 1)`-st
horizontal step lies at height `L_{t + 1}`. -/
def latticeSequencesEquivLatticePath (m n : ℕ) :
    {L : LatticeSequence // L ∈ latticeSequences m n} ≃
      CylindricPartition.LatticePath (0, 0) (m, n) where
  toFun
    | ⟨L, hL⟩ =>
      have hwh := (mem_latticeSequences_iff L m n).mp hL
      { steps := CylindricPartition.stepsOfEastHeights 0 n
          ((List.range m).map fun t ↦ (L.entry (t + 1) : ℤ))
        endPoint_eq := by
          rw [CylindricPartition.endPoint_def, CylindricPartition.count_false_stepsOfEastHeights,
            CylindricPartition.count_true_stepsOfEastHeights (Int.natCast_nonneg n)
              (range_entry_pairwise hwh.1) (range_entry_bounds m hwh.2)]
          simp }
  invFun P :=
    have hcf : P.steps.count false = m := by have h := P.count_false; dsimp only at h; omega
    have hct : P.steps.count true = n := by have h := P.count_true; dsimp only at h; omega
    have helen : (CylindricPartition.eastHeights 0 P.steps).length = m := by
      rw [CylindricPartition.eastHeights_length, hcf]
    have heb : ∀ h ∈ CylindricPartition.eastHeights 0 P.steps, 0 ≤ h ∧ h ≤ n := fun h hm ↦ by
      have := CylindricPartition.eastHeights_bounds 0 P.steps h hm; omega
    let L : LatticeSequence :=
      { entries := 0 :: ((CylindricPartition.eastHeights 0 P.steps).map Int.toNat ++ [n])
        two_le_length := by simp
        head_eq_zero := rfl
        monotone := by
          rw [List.pairwise_cons]
          refine ⟨fun x _ ↦ Nat.zero_le x, List.pairwise_append.mpr ⟨?_,
            List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩⟩
          · exact (CylindricPartition.eastHeights_pairwise_le 0 P.steps).map Int.toNat
              fun a b hab ↦ Int.toNat_le_toNat hab
          · simp only [List.mem_map, List.mem_singleton] at hx hy
            rcases hx with ⟨h, hm, rfl⟩; subst hy; have := (heb h hm).2; omega }
    ⟨L, (mem_latticeSequences_iff L m n).mpr
      ⟨by simp [L, LatticeSequence.width_def, helen], by simp [L, LatticeSequence.height_def]⟩⟩
  left_inv := by
    rintro ⟨L, hL⟩
    ext1
    apply LatticeSequence.ext
    have hwh := (mem_latticeSequences_iff L m n).mp hL
    have heh : CylindricPartition.eastHeights 0 (CylindricPartition.stepsOfEastHeights 0 n
        ((List.range m).map fun t ↦ (L.entry (t + 1) : ℤ))) =
        (List.range m).map fun t ↦ (L.entry (t + 1) : ℤ) :=
      CylindricPartition.eastHeights_stepsOfEastHeights (range_entry_pairwise hwh.1)
        fun h hm ↦ (range_entry_bounds m hwh.2 h hm).1
    dsimp only
    rw [heh]
    simp only [List.map_map, Function.comp_def, Int.toNat_natCast]
    apply List.ext_getElem
    · simp [L.entries_length_eq, hwh.1]
    · intro j h1 h2
      have hj : j ≤ m + 1 := by rw [L.entries_length_eq, hwh.1] at h2; omega
      rw [← L.entry_eq_getElem h2]
      cases j with
      | zero => exact L.entry_zero.symm
      | succ j =>
        rcases Nat.lt_or_eq_of_le (by omega : j ≤ m) with hjlt | rfl
        · have hsub : j < (List.map (fun x ↦ L.entry (x + 1)) (List.range m)).length := by
            simp; omega
          simp only [List.getElem_cons_succ, List.getElem_append_left hsub, List.getElem_map,
            List.getElem_range]
        · simp only [List.getElem_cons_succ]
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
          rw [← hwh.1, L.entry_width_add_one, hwh.2]
  right_inv P := by
    have hcf : P.steps.count false = m := by have h := P.count_false; dsimp only at h; omega
    have hct : P.steps.count true = n := by have h := P.count_true; dsimp only at h; omega
    have helen : (CylindricPartition.eastHeights 0 P.steps).length = m := by
      rw [CylindricPartition.eastHeights_length, hcf]
    have heb : ∀ h ∈ CylindricPartition.eastHeights 0 P.steps, 0 ≤ h ∧ h ≤ n := fun h hm ↦ by
      have := CylindricPartition.eastHeights_bounds 0 P.steps h hm; omega
    have hct : P.steps.count true = n := by have h := P.count_true; dsimp only at h; omega
    cases P with
    | mk steps endPoint_eq =>
      simp only [CylindricPartition.LatticePath.mk.injEq]
      dsimp only at helen heb hct ⊢
      change CylindricPartition.stepsOfEastHeights 0 n ((List.range m).map fun t ↦
        ((0 :: ((CylindricPartition.eastHeights 0 steps).map Int.toNat ++ [n])).getD (t + 1) 0 :
          ℤ)) = steps
      have heq : ((List.range m).map fun t ↦
          ((0 :: ((CylindricPartition.eastHeights 0 steps).map Int.toNat ++ [n])).getD (t + 1) 0 :
            ℤ)) = CylindricPartition.eastHeights 0 steps := by
        apply List.ext_getElem
        · simp [helen]
        · intro t ht1 ht2
          simp only [List.length_map, List.length_range] at ht1
          have hlt : t + 1 < (0 :: ((CylindricPartition.eastHeights 0 steps).map Int.toNat ++
              [n])).length := by simp [helen]; omega
          have hsub : t < ((CylindricPartition.eastHeights 0 steps).map Int.toNat).length := by
            simp [helen]; omega
          simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_cons_succ,
            List.getElem_append_left hsub]
          have h0 := (heb ((CylindricPartition.eastHeights 0 steps)[t]'ht2)
            (List.getElem_mem ht2)).1
          omega
      rw [heq, show (n : ℤ) = 0 + (steps.count true : ℤ) by omega,
        CylindricPartition.stepsOfEastHeights_eastHeights]

@[simp] theorem latticeSequencesEquivLatticePath_apply_eastHeight (m n : ℕ)
    (L : {L : LatticeSequence // L ∈ latticeSequences m n})
    (t : Fin ((m : ℤ) - 0).toNat) :
    (latticeSequencesEquivLatticePath m n L).eastHeight t = (L.1.entry (t.1 + 1) : ℤ) := by
  have hwh := (mem_latticeSequences_iff L.1 m n).mp L.2
  rw [PaperLib.CylindricPartition.LatticePath.eastHeight_def]
  simp only [latticeSequencesEquivLatticePath, Equiv.coe_fn_mk,
    CylindricPartition.eastHeights_stepsOfEastHeights (range_entry_pairwise hwh.1)
      (fun h hm ↦ (range_entry_bounds m hwh.2 h hm).1),
    List.getElem_map, List.getElem_range]

theorem latticeSequencesEquivLatticePath_yMin (m n : ℕ)
    (L : {L : LatticeSequence // L ∈ latticeSequences m n}) {i : ℕ} (hi : i ≤ m) :
    (latticeSequencesEquivLatticePath m n L).yMin i = (L.1.entry i : ℤ) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp [PaperLib.CylindricPartition.LatticePath.yMin_def]
  · rw [PaperLib.CylindricPartition.LatticePath.yMin_def,
      dite_eq_left ⟨by dsimp only; omega, by dsimp only; omega⟩,
      latticeSequencesEquivLatticePath_apply_eastHeight]
    exact congrArg (fun k ↦ (L.1.entry k : ℤ)) (by dsimp only; omega)

theorem latticeSequencesEquivLatticePath_yMax (m n : ℕ)
    (L : {L : LatticeSequence // L ∈ latticeSequences m n}) {i : ℕ} (hi : i ≤ m) :
    (latticeSequencesEquivLatticePath m n L).yMax i = (L.1.entry (i + 1) : ℤ) := by
  rcases Nat.lt_or_eq_of_le hi with hi_lt | rfl
  · rw [PaperLib.CylindricPartition.LatticePath.yMax_def,
      dite_eq_left ⟨by dsimp only; omega, by dsimp only; omega⟩,
      latticeSequencesEquivLatticePath_apply_eastHeight]
    exact congrArg (fun k ↦ (L.1.entry k : ℤ)) (by dsimp only; omega)
  · have hwh := (mem_latticeSequences_iff L.1 i n).mp L.2
    rw [PaperLib.CylindricPartition.LatticePath.yMax_def, dite_eq_right (by dsimp only; omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp only; omega) h)]
    dsimp only
    exact congrArg (Nat.cast : ℕ → ℤ)
      (hwh.2.symm.trans (L.1.entry_width_add_one.symm.trans (congrArg L.1.entry (by omega))))

/-! ### Ascent set -/

theorem ascentSetList_def (s : List ℕ) :
    ascentSetList s = (Finset.range (s.length - 1)).filter fun i ↦
      s.getD i 0 < s.getD (i + 1) 0 := rfl

@[simp, grind =] theorem mem_ascentSetList_iff (s : List ℕ) (i : ℕ) :
    i ∈ ascentSetList s ↔ i + 1 < s.length ∧ s.getD i 0 < s.getD (i + 1) 0 := by
  rw [ascentSetList_def, Finset.mem_filter, Finset.mem_range]
  exact and_congr_left fun _ ↦ by omega

theorem LatticeSequence.ascentSet_def (L : LatticeSequence) :
    L.ascentSet = ascentSetList L.entries := rfl

@[simp, grind =] theorem mem_ascentSet_iff (L : LatticeSequence) (i : ℕ) :
    i ∈ L.ascentSet ↔ i ≤ L.width ∧ L.entry i < L.entry (i + 1) := by
  rw [LatticeSequence.ascentSet_def, mem_ascentSetList_iff, L.entries_length_eq]
  simp only [LatticeSequence.entry_def]; omega

theorem mem_ascentSet_iff_yMin_lt_yMax (m n : ℕ)
    (L : {L : LatticeSequence // L ∈ latticeSequences m n}) (i : ℕ) :
    i ∈ L.1.ascentSet ↔
      i ≤ m ∧
        (latticeSequencesEquivLatticePath m n L).yMin i <
          (latticeSequencesEquivLatticePath m n L).yMax i := by
  have hw := ((mem_latticeSequences_iff L.1 m n).mp L.2).1
  rw [mem_ascentSet_iff, hw]
  refine and_congr_right fun hi ↦ ?_
  rw [latticeSequencesEquivLatticePath_yMin m n L hi,
    latticeSequencesEquivLatticePath_yMax m n L hi]
  exact Int.ofNat_lt.symm

theorem mem_ascentSetList_subseq_zero (L : LatticeSequence) {η i : ℕ}
    (hη : η ≤ L.width + 1) :
    i ∈ ascentSetList (L.subseq 0 η) ↔ i < η ∧ L.entry i < L.entry (i + 1) := by
  rw [mem_ascentSetList_iff, L.subseq_zero_length hη]
  constructor
  · rintro ⟨hi, hlt⟩
    have hi' : i < η := by omega
    rw [L.getD_subseq_zero (Nat.le_of_lt hi'), L.getD_subseq_zero hi'] at hlt; exact ⟨hi', hlt⟩
  · rintro ⟨hi, hlt⟩
    refine ⟨by omega, ?_⟩; rwa [L.getD_subseq_zero (Nat.le_of_lt hi), L.getD_subseq_zero hi]

theorem ascentSetList_subseq_zero_eq (L : LatticeSequence) {η : ℕ}
    (hη : η ≤ L.width + 1) :
    ascentSetList (L.subseq 0 η) = L.ascentSet.filter (· < η) := by
  ext i
  rw [mem_ascentSetList_subseq_zero L hη, Finset.mem_filter, mem_ascentSet_iff]
  exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨⟨by omega, hlt⟩, hi⟩, fun ⟨⟨_, hlt⟩, hi⟩ ↦ ⟨hi, hlt⟩⟩

/-- Concrete lattice sequence `(0, 0, 0, 2, 3, 5) \in \mathcal{L}(4, 5)` for the ascent-set
example. -/
def exampleAscentSeq : LatticeSequence where
  entries := [0, 0, 0, 2, 3, 5]
  two_le_length := by simp
  head_eq_zero := rfl
  monotone := by simp

theorem exampleAscentSeq_mem : exampleAscentSeq ∈ latticeSequences 4 5 := by
  rw [mem_latticeSequences_iff]; decide

theorem exampleAscentSeq_ascentSet : exampleAscentSeq.ascentSet = {2, 3, 4} := by decide

/-! ### Statistics `\omega`, `\gamma`, `\mu` -/

namespace LatticeSequence

theorem omega_def (η : ℕ) (L : LatticeSequence) :
    L.omega η = L.entry (η + 1) - L.entry η := rfl

theorem gamma_def (η : ℕ) (L : LatticeSequence) :
    L.gamma η =
      let S := ascentSetList (L.subseq 0 η)
      if h : S.Nonempty then (S.max' h : ℤ) else -1 := rfl

theorem mu_def (η : ℕ) (L : LatticeSequence) :
    L.mu η =
      let S := ascentSetList (L.subseq 0 η)
      if h : S.Nonempty then η - 1 - S.max' h else η := rfl

theorem gamma_lt_eta (L : LatticeSequence) (η : ℕ) : L.gamma η < η := by
  rw [gamma_def]; dsimp only
  split_ifs with h
  · have hmem := (mem_ascentSetList_iff _ _).mp (Finset.max'_mem _ h)
    have hlen : (L.subseq 0 η).length ≤ η + 1 := by rw [L.subseq_length]; omega
    exact Int.ofNat_lt.mpr (by omega)
  · omega

theorem neg_one_le_gamma (L : LatticeSequence) (η : ℕ) : -1 ≤ L.gamma η := by
  rw [gamma_def]; dsimp only; split_ifs <;> omega

theorem mu_int_eq (L : LatticeSequence) {η : ℕ} (hη : η ≤ L.width + 1) :
    (L.mu η : ℤ) = (η : ℤ) - 1 - L.gamma η := by
  rw [mu_def, gamma_def]; dsimp only
  split_ifs with h
  · have hlt := ((mem_ascentSetList_subseq_zero L hη).mp (Finset.max'_mem _ h)).1; omega
  · omega

theorem mu_le_eta (L : LatticeSequence) {η : ℕ} (hη : η ≤ L.width + 1) : L.mu η ≤ η := by
  have hmu := L.mu_int_eq hη; have hgam := L.neg_one_le_gamma η; omega

theorem gamma_eq_neg_one_iff (L : LatticeSequence) {η : ℕ} (hη : η ≤ L.width + 1) :
    L.gamma η = -1 ↔ ∀ i ≤ η, L.entry i = 0 := by
  rw [gamma_def]; dsimp only
  have hS : ¬ (ascentSetList (L.subseq 0 η)).Nonempty ↔ ∀ i ≤ η, L.entry i = 0 := by
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem]
    simp_rw [mem_ascentSetList_subseq_zero L hη]
    constructor
    · intro h i hi
      induction i with
      | zero => exact L.entry_zero
      | succ i ih =>
        have hle := L.entry_mono (by omega : i ≤ i + 1) (by omega)
        have hnot : ¬ (L.entry i < L.entry (i + 1)) := fun hlt ↦ h i ⟨by omega, hlt⟩
        have heq : L.entry (i + 1) = L.entry i := by omega
        rw [heq]; exact ih (by omega)
    · intro h i ⟨hi, hlt⟩
      rw [h i (Nat.le_of_lt hi), h (i + 1) hi] at hlt; exact (Nat.lt_irrefl 0) hlt
  split_ifs with h
  · refine ⟨fun heq ↦ ?_, fun hall ↦ absurd h (hS.mpr hall)⟩
    exfalso
    have h0 : (0 : ℤ) ≤ ((ascentSetList (L.subseq 0 η)).max' h : ℤ) := Int.natCast_nonneg _
    omega
  · exact ⟨fun _ ↦ hS.mp h, fun _ ↦ rfl⟩

theorem mu_eq_eta_of_gamma_eq_neg_one (L : LatticeSequence) {η : ℕ}
    (hg : L.gamma η = -1) : L.mu η = η := by
  rw [gamma_def] at hg; rw [mu_def]; dsimp only at hg ⊢; split_ifs at hg ⊢; omega

theorem gamma_nonneg_of_mu_lt_self (L : LatticeSequence) {η : ℕ} (hmu : L.mu η < η) :
    0 ≤ L.gamma η := by
  rw [mu_def] at hmu; rw [gamma_def]; dsimp only at hmu ⊢
  split_ifs at hmu ⊢ with h
  · exact Int.natCast_nonneg _
  · exact absurd hmu (Nat.lt_irrefl η)

theorem gamma_nonneg_of_mu_lt (L : LatticeSequence) {η : ℕ} (hη : η ≤ L.width + 1)
    (hmu : L.mu η < η) : 0 ≤ L.gamma η ∧ 1 ≤ L.entry η := by
  refine ⟨L.gamma_nonneg_of_mu_lt_self hmu, ?_⟩
  by_contra hlt
  have h0 : L.entry η = 0 := by omega
  have hg1 := (L.gamma_eq_neg_one_iff hη).mpr fun i hi ↦ by have := L.entry_mono hi hη; omega
  have := L.gamma_nonneg_of_mu_lt_self hmu; omega

theorem entry_lt_succ_of_gamma_nonneg (L : LatticeSequence) {η : ℕ} (hg : 0 ≤ L.gamma η) :
    L.entry (L.gamma η).toNat < L.entry ((L.gamma η).toNat + 1) := by
  rw [gamma_def] at hg ⊢; dsimp only at hg ⊢
  split_ifs at hg ⊢ with h
  · have hmem := (mem_ascentSetList_iff _ _).mp (Finset.max'_mem _ h)
    have hlen : (L.subseq 0 η).length ≤ η + 1 := by rw [L.subseq_length]; omega
    have hlt : (ascentSetList (L.subseq 0 η)).max' h < η := by omega
    have hsub := hmem.2
    rw [L.getD_subseq_zero (Nat.le_of_lt hlt), L.getD_subseq_zero (by omega)] at hsub
    simpa using hsub
  · omega

theorem entry_eq_of_gamma_lt_le (L : LatticeSequence) {η i : ℕ}
    (hη : η ≤ L.width + 1) (hlo : L.gamma η < i) (hhi : i ≤ η) :
    L.entry i = L.entry η := by
  apply Nat.le_antisymm (L.entry_mono hhi hη)
  by_contra hlt
  have hdiff : L.entry i < L.entry η := Nat.lt_of_not_ge hlt
  have hex : ∃ j, i ≤ j ∧ j < η ∧ L.entry j < L.entry (j + 1) := by
    clear hlo hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hhi
    clear hhi
    induction d with
    | zero => simp at hdiff
    | succ d ih =>
      rw [← Nat.add_assoc] at hη hdiff ⊢
      by_cases hlast : L.entry (i + d) < L.entry (i + d + 1)
      · exact ⟨i + d, by omega, by omega, hlast⟩
      · have hle := L.entry_mono (by omega : i + d ≤ i + d + 1) hη
        have heq : L.entry (i + d) = L.entry (i + d + 1) := by omega
        rw [← heq] at hdiff
        obtain ⟨j, hj1, hj2, hj3⟩ := ih (by omega) hdiff
        exact ⟨j, hj1, by omega, hj3⟩
  obtain ⟨j, hij, hjη, hjlt⟩ := hex
  have hjmem : j ∈ ascentSetList (L.subseq 0 η) :=
    (mem_ascentSetList_subseq_zero L hη).mpr ⟨hjη, hjlt⟩
  have hlemax := Finset.le_max' _ _ hjmem
  rw [gamma_def] at hlo; dsimp only at hlo
  split_ifs at hlo
  · omega
  · exact absurd (⟨j, hjmem⟩ : (ascentSetList (L.subseq 0 η)).Nonempty) ‹_›

theorem entry_eq_of_sub_mu_le (L : LatticeSequence) {η j : ℕ}
    (hη : η ≤ L.width + 1) (hlo : η - L.mu η ≤ j) (hhi : j ≤ η) :
    L.entry j = L.entry η := by
  have hmu := L.mu_int_eq hη; have hmule := L.mu_le_eta hη
  exact L.entry_eq_of_gamma_lt_le hη (by omega) hhi

theorem omega_add_entry (L : LatticeSequence) {η : ℕ} (hη : η ≤ L.width) :
    L.entry η + L.omega η = L.entry (η + 1) := by
  have hle := L.entry_mono (by omega : η ≤ η + 1) (by omega); rw [omega_def]; omega

theorem omega_le_height (L : LatticeSequence) (η : ℕ) : L.omega η ≤ L.height := by
  rw [omega_def]; exact Nat.le_trans (Nat.sub_le _ _) (L.entry_le_height (η + 1))

end LatticeSequence

/-- Concrete lattice sequence `(0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 4, 4, 4, 4)` for the statistics
example at `\eta = 9`. -/
def exampleStatsSeq : LatticeSequence where
  entries := [0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 4, 4, 4, 4]
  two_le_length := by simp
  head_eq_zero := rfl
  monotone := by simp

theorem exampleStatsSeq_mem : exampleStatsSeq ∈ latticeSequences 12 4 := by
  rw [mem_latticeSequences_iff]; decide

theorem exampleStatsSeq_omega : exampleStatsSeq.omega 9 = 2 := by decide
theorem exampleStatsSeq_gamma : exampleStatsSeq.gamma 9 = 4 := by decide
theorem exampleStatsSeq_mu : exampleStatsSeq.mu 9 = 4 := by decide

end Papers.arxiv_2506_16463
