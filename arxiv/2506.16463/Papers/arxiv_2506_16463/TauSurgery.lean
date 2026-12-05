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

public import Papers.arxiv_2506_16463.LabeledTableaux
public import Papers.arxiv_2506_16463.LatticeSequences

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

/-!
# Labeled Lattice Sequences and Lattice-Sequence Surgery

This module formalizes Section 2.5 (labeled lattice sequences of type `(k, n, r)` and shape-fiber
enumeration `\label{Labeled Sequences}`) and the Section 3 pivot `\nu` and lattice-sequence
surgery constructors (`tauSeqCase1`, `tauSeqCase3`, `tauSeqCase4`, `tauSeqCase5`) of Molly Lynch
and Michael Weselcouch, *Generalized Hockey Stick Theorem* (`arXiv:2506.16463`,
`main.tex` lines 449–699), under standard Lean axioms.

## Main declarations

* `labeledLatticeSequences_def`, `mem_labeledLatticeSequences_iff`,
  `card_filter_shape_labeledLatticeSequences`: Membership and shape-fiber cardinality for
  `labeledLatticeSequences k n r`.
* `nu_def`, `two_le_nu`, `nu_lt_eta`, `nu_int_eq`, `nu_add_eq`: Pivot index bounds and
  identities on non-empty-tableau labeled lattice sequences.
* `tauSeqCase1`, `tauSeqCase3`, `tauSeqCase4`, `tauSeqCase5`: Lattice-sequence surgery
  constructors, together with `_def`, `_width`, `_entry`, and `gamma`/`mu` shift lemmas.
-/

@[expose] public section

namespace Papers.arxiv_2506_16463

open scoped BigOperators Finset

/-! ### Section 2.5: Labeled Lattice Sequences -/

/-- Definitional unfolding of `labeledLatticeSequences`. -/
theorem labeledLatticeSequences_def (k n r : ℕ) :
    labeledLatticeSequences k n r =
      (boundedCompositions k r).biUnion fun α ↦
        (labeledTableaux α r) ×ˢ (latticeSequences (r * k + n + 1 + α.length) (k - α.sum)) :=
  rfl

/-- Membership characterization for `labeledLatticeSequences k n r`. -/
@[simp, grind =]
theorem mem_labeledLatticeSequences_iff {k n r : ℕ} {x : LabeledTableau × LatticeSequence} :
    x ∈ labeledLatticeSequences k n r ↔
      x.1.shape ∈ boundedCompositions k r ∧
      x.1 ∈ labeledTableaux x.1.shape r ∧
      x.2 ∈ latticeSequences (r * k + n + 1 + x.1.shape.length) (k - x.1.shape.sum) := by
  rw [labeledLatticeSequences_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨α, hα, hx⟩
    rw [Finset.mem_product] at hx
    rcases hx with ⟨ht, hL⟩
    have hshape : x.1.shape = α := (mem_labeledTableaux_iff.mp ht).1
    subst hshape
    exact ⟨hα, ht, hL⟩
  · rintro ⟨hα, ht, hL⟩
    exact ⟨x.1.shape, hα, Finset.mem_product.mpr ⟨ht, hL⟩⟩

private lemma filter_shape_labeledLatticeSequences_eq (k n r : ℕ) {α : List ℕ}
    (hα : α ∈ boundedCompositions k r) :
    {x ∈ labeledLatticeSequences k n r | x.1.shape = α} =
      (labeledTableaux α r) ×ˢ (latticeSequences (r * k + n + 1 + α.length) (k - α.sum)) := by
  ext x
  simp only [Finset.mem_filter, mem_labeledLatticeSequences_iff, Finset.mem_product]
  constructor
  · rintro ⟨⟨_, ht, hL⟩, rfl⟩
    exact ⟨ht, hL⟩
  · rintro ⟨ht, hL⟩
    have hshape : x.1.shape = α := (mem_labeledTableaux_iff.mp ht).1
    exact ⟨⟨by rw [hshape]; exact hα, by rw [hshape]; exact ht, by rw [hshape]; exact hL⟩, hshape⟩

private lemma sum_le_mul_add_one (k n r : ℕ) {α : List ℕ} (hα : α ∈ boundedCompositions k r) :
    α.sum ≤ (r + 1) * k + n + 1 := by
  have hsum : α.sum ≤ k := (mem_boundedCompositions_iff.mp hα).1
  have hmul : k ≤ (r + 1) * k := by rw [Nat.add_one_mul]; omega
  omega

/-- The number of labeled lattice sequences of type `(k, n, r)` whose tableau has shape
`α ∈ boundedCompositions k r`. -/
theorem card_filter_shape_labeledLatticeSequences (k n r : ℕ) {α : List ℕ}
    (hα : α ∈ boundedCompositions k r) :
    ({x ∈ labeledLatticeSequences k n r | x.1.shape = α}).card =
      (∏ j : Fin α.length, r.choose (α[j] - 1)) *
        ((r + 1) * k + n + 1 - α.sum + α.length).choose (k - α.sum) := by
  have hpos : ∀ a ∈ α, 1 ≤ a := fun a ha ↦ by
    have hbd := (mem_boundedCompositions_iff.mp hα).2 a ha
    omega
  have hsum : α.sum ≤ k := (mem_boundedCompositions_iff.mp hα).1
  have hle : r * k + n + 1 + α.length ≤ r * k + n + 1 + α.length + (k - α.sum) := by omega
  have hmul : (r + 1) * k = r * k + k := Nat.add_one_mul r k
  have htop : r * k + n + 1 + α.length + (k - α.sum) =
      (r + 1) * k + n + 1 - α.sum + α.length := by
    have hbd := sum_le_mul_add_one k n r hα
    omega
  rw [filter_shape_labeledLatticeSequences_eq k n r hα, Finset.card_product,
    card_labeledTableaux hpos, card_latticeSequences, ← Nat.choose_symm hle,
    Nat.add_sub_cancel_left, htop]

/-! ### Section 3 Setup: The Pivot `nu` and Invariants -/

/-- Definitional unfolding of `nu`. -/
theorem nu_def (k n r : ℕ) (t : LabeledTableau) (L : LatticeSequence) :
    nu k n r t L = (r * k + n + 1) - 1 - r * L.omega (r * k + n + 1) - t.firstLabel :=
  rfl

/-- Upper bound `t.shape.sum ≤ k` for `(t, L) ∈ labeledLatticeSequences k n r`. -/
theorem shape_sum_le_of_mem {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) : t.shape.sum ≤ k :=
  (mem_boundedCompositions_iff.mp (mem_labeledLatticeSequences_iff.mp hx).1).1

/-- Part bounds `2 ≤ a ≤ r + 1` for parts `a` of `t.shape` in `labeledLatticeSequences k n r`. -/
theorem shape_bounds_of_mem {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) : ∀ a ∈ t.shape, 2 ≤ a ∧ a ≤ r + 1 :=
  (mem_boundedCompositions_iff.mp (mem_labeledLatticeSequences_iff.mp hx).1).2

/-- Width identity `L.width = r * k + n + 1 + t.shape.length` for members of
`labeledLatticeSequences k n r`. -/
theorem width_eq_of_mem {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) :
    L.width = r * k + n + 1 + t.shape.length :=
  ((mem_latticeSequences_iff L _ _).mp (mem_labeledLatticeSequences_iff.mp hx).2.2).1

/-- Height identity `L.height = k - t.shape.sum` for members of `labeledLatticeSequences k n r`. -/
theorem height_eq_of_mem {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) : L.height = k - t.shape.sum :=
  ((mem_latticeSequences_iff L _ _).mp (mem_labeledLatticeSequences_iff.mp hx).2.2).2

/-- Row-0 size bounds `2 ≤ t.rowSize 0 ≤ r + 1` when `t.rows ≠ []`. -/
theorem two_le_rowSize_of_rows_ne_nil {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) (hne : t.rows ≠ []) :
    2 ≤ t.rowSize 0 ∧ t.rowSize 0 ≤ r + 1 := by
  have hlen : 0 < t.shape.length := by rw [t.shape_length]; exact List.length_pos_iff.mpr hne
  have hmem : t.shape[0] ∈ t.shape := List.getElem_mem hlen
  have hget : t.rowSize 0 = t.shape[0] := by
    rw [t.rowSize_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
      Option.getD_some]
  rw [hget]
  exact shape_bounds_of_mem hx _ hmem

/-- Positivity `1 ≤ r` when `t.rows ≠ []` for `(t, L) ∈ labeledLatticeSequences k n r`. -/
theorem one_le_r_of_rows_ne_nil {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) (hne : t.rows ≠ []) : 1 ≤ r := by
  have hrow := two_le_rowSize_of_rows_ne_nil hx hne; omega

/-- Lower bounds `2 ≤ t.shape.sum` and `2 ≤ k` when `t.rows ≠ []`. -/
theorem two_le_shape_sum_of_rows_ne_nil {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) (hne : t.rows ≠ []) :
    2 ≤ t.shape.sum ∧ 2 ≤ k := by
  have hsum_le := shape_sum_le_of_mem hx
  have hrow := two_le_rowSize_of_rows_ne_nil hx hne
  have hlen : 0 < t.shape.length := by rw [t.shape_length]; exact List.length_pos_iff.mpr hne
  have hmem : t.shape[0] ∈ t.shape := List.getElem_mem hlen
  have hle : t.shape[0] ≤ t.shape.sum := List.le_sum_of_mem hmem
  have hget : t.rowSize 0 = t.shape[0] := by
    rw [t.rowSize_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
      Option.getD_some]
  have hsum : 2 ≤ t.shape.sum := by omega
  exact ⟨hsum, le_trans hsum hsum_le⟩

/-- Upper bound `t.firstLabel < r` when `t.rows ≠ []`. -/
theorem firstLabel_lt_of_rows_ne_nil {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) (hne : t.rows ≠ []) : t.firstLabel < r := by
  have ht := (mem_labeledLatticeSequences_iff.mp hx).2.1
  exact LabeledTableau.firstLabel_lt ht (two_le_rowSize_of_rows_ne_nil hx hne).1

/-- Equality `t.shape.headD 0 = t.rowSize 0` for any labeled tableau `t`. -/
theorem shape_headD_eq_rowSize (t : LabeledTableau) : t.shape.headD 0 = t.rowSize 0 := by
  rw [t.rowSize_def, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD]

private lemma nu_add_bound {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) (hne : t.rows ≠ []) :
    r * L.omega (r * k + n + 1) + t.firstLabel + 2 ≤ r * k := by
  have hheq := height_eq_of_mem hx
  have hr : 1 ≤ r := one_le_r_of_rows_ne_nil hx hne
  have hk := two_le_shape_sum_of_rows_ne_nil hx hne
  have hfl : t.firstLabel < r := firstLabel_lt_of_rows_ne_nil hx hne
  have hω : L.omega (r * k + n + 1) ≤ k - 2 := by
    have h1 := L.omega_le_height (r * k + n + 1); rw [hheq] at h1; omega
  have hm1 : r * L.omega (r * k + n + 1) ≤ r * (k - 2) := Nat.mul_le_mul_left r hω
  have hm2 : r * (k - 2) + r = r * (k - 1) := by
    rw [← Nat.mul_add_one, show k - 2 + 1 = k - 1 by omega]
  have hm3 : r * (k - 1) + r = r * k := by
    rw [← Nat.mul_add_one, show k - 1 + 1 = k by omega]
  omega

/-- For `(t, L) ∈ labeledLatticeSequences k n r` with `t.rows ≠ []`, `nu k n r t L ≥ 2`. -/
theorem two_le_nu {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) (hne : t.rows ≠ []) :
    2 ≤ nu k n r t L := by
  have hbd := nu_add_bound hx hne; rw [nu_def]; omega

/-- For `(t, L) ∈ labeledLatticeSequences k n r` with `t.rows ≠ []`,
`nu k n r t L < r * k + n + 1`. -/
theorem nu_lt_eta {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) (hne : t.rows ≠ []) :
    nu k n r t L < r * k + n + 1 := by
  have hbd := nu_add_bound hx hne; rw [nu_def]; omega

/-- Integer identity for `nu` showing that no truncated subtraction occurs when
`(t, L) ∈ labeledLatticeSequences k n r` and `t.rows ≠ []`. -/
theorem nu_int_eq {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) (hne : t.rows ≠ []) :
    (nu k n r t L : ℤ) =
      (r * k + n + 1 : ℤ) - 1 - (r : ℤ) * (L.omega (r * k + n + 1) : ℤ) -
        (t.firstLabel : ℤ) := by
  have hbd := nu_add_bound hx hne; rw [nu_def]; omega

/-- Natural-number identity `nu k n r t L + r * L.omega (r * k + n + 1) + t.firstLabel = r * k + n`
when `t.rows ≠ []`. -/
theorem nu_add_eq {k n r : ℕ} {t : LabeledTableau} {L : LatticeSequence}
    (hx : (t, L) ∈ labeledLatticeSequences k n r) (hne : t.rows ≠ []) :
    nu k n r t L + r * L.omega (r * k + n + 1) + t.firstLabel = r * k + n := by
  have hbd := nu_add_bound hx hne; rw [nu_def]; omega

/-! ### Lattice-Sequence Surgery Helpers -/

private lemma pairwise_le_last {s : List ℕ} (hs : s.Pairwise (· ≤ ·)) (hne : s ≠ [])
    {a : ℕ} (ha : a ∈ s) : a ≤ s.getLast hne := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  rw [List.getLast_eq_getElem]
  have hlen : 0 < s.length := List.length_pos_iff.mpr hne
  rcases Nat.eq_or_lt_of_le (show i ≤ s.length - 1 by omega) with h | h
  · simp [h]
  · exact List.pairwise_iff_getElem.mp hs i (s.length - 1) hi (by omega) h

private lemma pairwise_head_le {t : List ℕ} (ht : t.Pairwise (· ≤ ·)) (hne : t ≠ [])
    {b : ℕ} (hb : b ∈ t) : t.head hne ≤ b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  rw [List.head_eq_getElem]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp ht 0 j (by omega) hj hjpos

private lemma pairwise_append_of_le {s t : List ℕ} (hs : s.Pairwise (· ≤ ·))
    (ht : t.Pairwise (· ≤ ·)) (hlast : ∀ a ∈ s.getLast?, ∀ b ∈ t.head?, a ≤ b) :
    (s ++ t).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨hs, ht, fun a ha b hb ↦ ?_⟩
  have hsne : s ≠ [] := List.ne_nil_of_mem ha
  have htne : t ≠ [] := List.ne_nil_of_mem hb
  exact le_trans (pairwise_le_last hs hsne ha)
    (le_trans (hlast _ (List.getLast?_eq_some_getLast hsne) _ (List.head?_eq_some_head htne))
      (pairwise_head_le ht htne hb))

private lemma pairwise_subseq (L : LatticeSequence) (i j : ℕ) :
    (L.subseq i j).Pairwise (· ≤ ·) := by
  rw [L.subseq_def]
  exact L.monotone.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

private lemma pairwise_suffix (L : LatticeSequence) (i : ℕ) :
    (L.suffix i).Pairwise (· ≤ ·) := by
  rw [L.suffix_def]; exact L.monotone.sublist (List.drop_sublist _ _)

private lemma list_getD_eq_getElem' {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_append_lt {A B : List ℕ} {j : ℕ} (hj : j < A.length) :
    (A ++ B).getD j 0 = A.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private lemma getD_append_ge {A B : List ℕ} {j : ℕ} (hj : A.length ≤ j) :
    (A ++ B).getD j 0 = B.getD (j - A.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hj]

private lemma subseq_ne_nil_of_le (L : LatticeSequence) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ L.width + 1) : L.subseq i j ≠ [] := by
  rw [← List.length_pos_iff, L.subseq_length_of_le hij hj]; omega

private lemma suffix_ne_nil_of_le (L : LatticeSequence) {i : ℕ}
    (hi : i ≤ L.width + 1) : L.suffix i ≠ [] := by
  rw [← List.length_pos_iff, L.suffix_length, L.entries_length_eq]; omega

private lemma head?_subseq_of_le (L : LatticeSequence) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ L.width + 1) : (L.subseq i j).head? = some (L.entry i) := by
  have hne := subseq_ne_nil_of_le L hij hj
  have hpos : 0 < (L.subseq i j).length := List.length_pos_iff.mpr hne
  rw [List.head?_eq_some_head hne, List.head_eq_getElem, ← list_getD_eq_getElem' hpos,
    L.getD_subseq (by omega), add_zero]

private lemma getLast?_subseq_of_le (L : LatticeSequence) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ L.width + 1) : (L.subseq i j).getLast? = some (L.entry j) := by
  have hne := subseq_ne_nil_of_le L hij hj
  have hlen := L.subseq_length_of_le hij hj
  have hlt : (L.subseq i j).length - 1 < (L.subseq i j).length := by omega
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, ← list_getD_eq_getElem' hlt,
    L.getD_subseq (by omega), show i + ((L.subseq i j).length - 1) = j by omega]

private lemma head?_suffix_of_le (L : LatticeSequence) {i : ℕ} (hi : i ≤ L.width + 1) :
    (L.suffix i).head? = some (L.entry i) := by
  have hne := suffix_ne_nil_of_le L hi
  have hpos : 0 < (L.suffix i).length := List.length_pos_iff.mpr hne
  rw [List.head?_eq_some_head hne, List.head_eq_getElem, ← list_getD_eq_getElem' hpos,
    L.getD_suffix, add_zero]

private lemma head?_shiftAdd (s : List ℕ) (a : ℕ) :
    (shiftAdd s a).head? = s.head?.map (· + a) := by rw [shiftAdd_def, List.head?_map]

private lemma head?_shiftSub (s : List ℕ) (a : ℕ) :
    (shiftSub s a).head? = s.head?.map (· - a) := by rw [shiftSub_def, List.head?_map]

private lemma getLast?_shiftAdd (s : List ℕ) (a : ℕ) :
    (shiftAdd s a).getLast? = s.getLast?.map (· + a) := by rw [shiftAdd_def, List.getLast?_map]

private lemma getLast?_shiftSub (s : List ℕ) (a : ℕ) :
    (shiftSub s a).getLast? = s.getLast?.map (· - a) := by rw [shiftSub_def, List.getLast?_map]

private lemma head_eq_zero_of_subseq_prefix (L : LatticeSequence) (i : ℕ) (rest : List ℕ)
    (hne : L.subseq 0 i ++ rest ≠ []) :
    (L.subseq 0 i ++ rest).head hne = 0 := by
  have hlen : 2 ≤ L.entries.length := L.two_le_length
  have hpos : 0 < (L.subseq 0 i).length := by rw [L.subseq_length]; omega
  rw [List.head_eq_getElem, List.getElem_append_left hpos, ← list_getD_eq_getElem' hpos,
    L.getD_subseq_zero (Nat.zero_le i), L.entry_zero]

/-- Case 1 lattice-sequence transformation: shifts `(g, η]` down by `1`, inserts `L_η - 1 + q`
at `η + 1`, and shifts `(η, ...]` down by `2`. Returns `L` if the validity guard fails. -/
def tauSeqCase1 (η g q : ℕ) (L : LatticeSequence) : LatticeSequence :=
  if h : g < η ∧ η ≤ L.width ∧ L.entry g < L.entry (g + 1) ∧ q + 1 ≤ L.omega η then
    { entries := L.subseq 0 g ++
        (shiftSub (L.subseq (g + 1) η) 1 ++
          ([L.entry η - 1 + q] ++ shiftSub (L.suffix (η + 1)) 2))
      two_le_length := by
        have h1 : 0 < (L.subseq 0 g).length :=
          List.length_pos_iff.mpr (subseq_ne_nil_of_le L (Nat.zero_le g) (by omega))
        simp only [List.length_append, List.length_singleton]
        omega
      head_eq_zero := by exact head_eq_zero_of_subseq_prefix L g _ _
      monotone := by
        have hg1 : 1 ≤ L.entry (g + 1) := by have := h.2.2.1; omega
        have hgη : L.entry (g + 1) ≤ L.entry η := L.entry_mono (by omega) (by omega)
        have hη1 : 1 ≤ L.entry η := le_trans hg1 hgη
        have hηle : L.entry η ≤ L.entry (η + 1) := L.entry_mono (by omega) (by omega)
        have hω : q + 1 ≤ L.entry (η + 1) - L.entry η := by
          simpa [LatticeSequence.omega_def] using h.2.2.2
        have hcd : ([L.entry η - 1 + q] ++ shiftSub (L.suffix (η + 1)) 2).Pairwise (· ≤ ·) := by
          refine pairwise_append_of_le (List.pairwise_singleton _ _)
            (pairwise_le_shiftSub (pairwise_suffix L (η + 1)) 2) ?_
          intro a ha b hb
          rw [head?_shiftSub, head?_suffix_of_le L (by omega)] at hb
          simp only [List.getLast?_singleton, Option.mem_some_iff, Option.map_some] at ha hb
          subst ha; subst hb
          omega
        have hbcd : (shiftSub (L.subseq (g + 1) η) 1 ++
            ([L.entry η - 1 + q] ++ shiftSub (L.suffix (η + 1)) 2)).Pairwise (· ≤ ·) := by
          refine pairwise_append_of_le (pairwise_le_shiftSub (pairwise_subseq L (g + 1) η) 1)
            hcd ?_
          intro a ha b hb
          rw [getLast?_shiftSub, getLast?_subseq_of_le L (by omega) (by omega)] at ha
          rw [List.singleton_append, List.head?_cons] at hb
          simp only [Option.mem_some_iff, Option.map_some] at ha hb
          subst ha; subst hb
          omega
        refine pairwise_append_of_le (pairwise_subseq L 0 g) hbcd ?_
        intro a ha b hb
        have hsub_ne : shiftSub (L.subseq (g + 1) η) 1 ≠ [] := by
          simp only [ne_eq, shiftSub_def, List.map_eq_nil_iff]
          exact subseq_ne_nil_of_le L (by omega) (by omega)
        rw [List.head?_append_of_ne_nil _ hsub_ne, head?_shiftSub,
          head?_subseq_of_le L (by omega) (by omega)] at hb
        rw [getLast?_subseq_of_le L (Nat.zero_le g) (by omega)] at ha
        simp only [Option.mem_some_iff, Option.map_some] at ha hb
        subst ha; subst hb
        have hlt := h.2.2.1
        omega }
  else L

/-- Definitional unfolding of `tauSeqCase1`. -/
theorem tauSeqCase1_def (η g q : ℕ) (L : LatticeSequence) :
    (tauSeqCase1 η g q L).entries =
      if g < η ∧ η ≤ L.width ∧ L.entry g < L.entry (g + 1) ∧ q + 1 ≤ L.omega η then
        L.subseq 0 g ++ (shiftSub (L.subseq (g + 1) η) 1 ++
          ([L.entry η - 1 + q] ++ shiftSub (L.suffix (η + 1)) 2))
      else L.entries := by
  by_cases h : g < η ∧ η ≤ L.width ∧ L.entry g < L.entry (g + 1) ∧ q + 1 ≤ L.omega η
  · rw [tauSeqCase1, dite_eq_left h, ite_eq_left h]
  · rw [tauSeqCase1, dite_eq_right h, ite_eq_right h]

/-- Width of `tauSeqCase1 η g q L` under its validity guard. -/
theorem tauSeqCase1_width {η g q : ℕ} {L : LatticeSequence}
    (h : g < η ∧ η ≤ L.width ∧ L.entry g < L.entry (g + 1) ∧ q + 1 ≤ L.omega η) :
    (tauSeqCase1 η g q L).width = L.width + 1 := by
  rw [LatticeSequence.width_def, tauSeqCase1_def, ite_eq_left h]
  simp only [List.length_append, shiftSub_length, List.length_singleton]
  rw [L.subseq_zero_length (by omega), L.subseq_length_of_le (by omega) (by omega),
    L.suffix_length, L.entries_length_eq]
  omega

/-- Entry formula for `tauSeqCase1 η g q L` under its validity guard. -/
theorem tauSeqCase1_entry {η g q j : ℕ} {L : LatticeSequence}
    (h : g < η ∧ η ≤ L.width ∧ L.entry g < L.entry (g + 1) ∧ q + 1 ≤ L.omega η)
    (hj : j ≤ L.width + 2) :
    (tauSeqCase1 η g q L).entry j =
      if j ≤ g then L.entry j
      else if j ≤ η then L.entry j - 1
      else if j = η + 1 then L.entry η - 1 + q
      else L.entry (j - 1) - 2 := by
  rw [LatticeSequence.entry_def, tauSeqCase1_def, ite_eq_left h]
  have hA : (L.subseq 0 g).length = g + 1 := L.subseq_zero_length (by omega)
  have hB : (shiftSub (L.subseq (g + 1) η) 1).length = η - g := by
    rw [shiftSub_length, L.subseq_length_of_le (by omega) (by omega)]
    omega
  split_ifs with hjg hjη hj1
  · rw [getD_append_lt (by omega), L.getD_subseq_zero hjg]
  · rw [getD_append_ge (by omega), getD_append_lt (by omega), getD_shiftSub, hA,
      L.getD_subseq (by omega), show g + 1 + (j - (g + 1)) = j by omega]
  · subst hj1
    have hjA : (L.subseq 0 g).length ≤ η + 1 := by omega
    have hjB : (shiftSub (L.subseq (g + 1) η) 1).length ≤ η + 1 - (L.subseq 0 g).length := by omega
    have hjC : η + 1 - (L.subseq 0 g).length - (shiftSub (L.subseq (g + 1) η) 1).length <
        ([L.entry η - 1 + q] : List ℕ).length := by
      simp only [List.length_singleton]
      omega
    rw [getD_append_ge hjA, getD_append_ge hjB, getD_append_lt hjC, hA, hB,
      show η + 1 - (g + 1) - (η - g) = 0 by omega]
    rfl
  · have hjA : (L.subseq 0 g).length ≤ j := by omega
    have hjB : (shiftSub (L.subseq (g + 1) η) 1).length ≤ j - (L.subseq 0 g).length := by omega
    have hjC : ([L.entry η - 1 + q] : List ℕ).length ≤
        j - (L.subseq 0 g).length - (shiftSub (L.subseq (g + 1) η) 1).length := by
      simp only [List.length_singleton]
      omega
    rw [getD_append_ge hjA, getD_append_ge hjB, getD_append_ge hjC, getD_shiftSub,
      L.getD_suffix, hA, hB]
    simp only [List.length_singleton]
    have hidx : η + 1 + (j - (g + 1) - (η - g) - 1) = j - 1 := by omega
    rw [hidx]

/-- Case 3 lattice-sequence transformation: shifts `(ν, η]` up by `1` and `(η + 1, ...]` up by
`2`, dropping entry `η + 1`. Returns `L` if the validity guard fails. -/
def tauSeqCase3 (η ν : ℕ) (L : LatticeSequence) : LatticeSequence :=
  if h : ν < η ∧ η + 1 ≤ L.width then
    { entries := L.subseq 0 ν ++ (shiftAdd (L.subseq (ν + 1) η) 1 ++ shiftAdd (L.suffix (η + 2)) 2)
      two_le_length := by
        have h1 : 0 < (L.subseq 0 ν).length :=
          List.length_pos_iff.mpr (subseq_ne_nil_of_le L (Nat.zero_le ν) (by omega))
        have h2 : 0 < (L.subseq (ν + 1) η).length :=
          List.length_pos_iff.mpr (subseq_ne_nil_of_le L (by omega) (by omega))
        simp only [List.length_append, shiftAdd_length]
        omega
      head_eq_zero := by exact head_eq_zero_of_subseq_prefix L ν _ _
      monotone := by
        have hbc : (shiftAdd (L.subseq (ν + 1) η) 1 ++
            shiftAdd (L.suffix (η + 2)) 2).Pairwise (· ≤ ·) := by
          refine pairwise_append_of_le (pairwise_le_shiftAdd (pairwise_subseq L (ν + 1) η) 1)
            (pairwise_le_shiftAdd (pairwise_suffix L (η + 2)) 2) ?_
          intro a ha b hb
          rw [getLast?_shiftAdd, getLast?_subseq_of_le L (by omega) (by omega)] at ha
          rw [head?_shiftAdd, head?_suffix_of_le L (by omega)] at hb
          simp only [Option.mem_some_iff, Option.map_some] at ha hb
          subst ha; subst hb
          have hle := L.entry_mono (by omega : η ≤ η + 2) (by omega)
          omega
        refine pairwise_append_of_le (pairwise_subseq L 0 ν) hbc ?_
        intro a ha b hb
        have hsub_ne : shiftAdd (L.subseq (ν + 1) η) 1 ≠ [] := by
          simp only [ne_eq, shiftAdd_def, List.map_eq_nil_iff]
          exact subseq_ne_nil_of_le L (by omega) (by omega)
        rw [List.head?_append_of_ne_nil _ hsub_ne, head?_shiftAdd,
          head?_subseq_of_le L (by omega) (by omega)] at hb
        rw [getLast?_subseq_of_le L (Nat.zero_le ν) (by omega)] at ha
        simp only [Option.mem_some_iff, Option.map_some] at ha hb
        subst ha; subst hb
        have hle := L.entry_mono (by omega : ν ≤ ν + 1) (by omega)
        omega }
  else L

/-- Definitional unfolding of `tauSeqCase3`. -/
theorem tauSeqCase3_def (η ν : ℕ) (L : LatticeSequence) :
    (tauSeqCase3 η ν L).entries =
      if ν < η ∧ η + 1 ≤ L.width then
        L.subseq 0 ν ++ (shiftAdd (L.subseq (ν + 1) η) 1 ++ shiftAdd (L.suffix (η + 2)) 2)
      else L.entries := by
  by_cases h : ν < η ∧ η + 1 ≤ L.width
  · rw [tauSeqCase3, dite_eq_left h, ite_eq_left h]
  · rw [tauSeqCase3, dite_eq_right h, ite_eq_right h]

/-- Width of `tauSeqCase3 η ν L` under its validity guard. -/
theorem tauSeqCase3_width {η ν : ℕ} {L : LatticeSequence} (h : ν < η ∧ η + 1 ≤ L.width) :
    (tauSeqCase3 η ν L).width = L.width - 1 := by
  rw [LatticeSequence.width_def, tauSeqCase3_def, ite_eq_left h]
  simp only [List.length_append, shiftAdd_length]
  rw [L.subseq_zero_length (by omega), L.subseq_length_of_le (by omega) (by omega),
    L.suffix_length, L.entries_length_eq]
  omega

/-- Entry formula for `tauSeqCase3 η ν L` under its validity guard. -/
theorem tauSeqCase3_entry {η ν j : ℕ} {L : LatticeSequence}
    (h : ν < η ∧ η + 1 ≤ L.width) (hj : j ≤ L.width) :
    (tauSeqCase3 η ν L).entry j =
      if j ≤ ν then L.entry j
      else if j ≤ η then L.entry j + 1
      else L.entry (j + 1) + 2 := by
  rw [LatticeSequence.entry_def, tauSeqCase3_def, ite_eq_left h]
  have hA : (L.subseq 0 ν).length = ν + 1 := L.subseq_zero_length (by omega)
  have hB : (shiftAdd (L.subseq (ν + 1) η) 1).length = η - ν := by
    rw [shiftAdd_length, L.subseq_length_of_le (by omega) (by omega)]
    omega
  split_ifs with hjν hjη
  · rw [getD_append_lt (by omega), L.getD_subseq_zero hjν]
  · have hltB : j - (ν + 1) < (L.subseq (ν + 1) η).length := by
      rw [L.subseq_length_of_le (by omega) (by omega)]
      omega
    rw [getD_append_ge (by omega), getD_append_lt (by omega), hA,
      getD_shiftAdd _ 1 _ hltB, L.getD_subseq (by omega),
      show ν + 1 + (j - (ν + 1)) = j by omega]
  · have hltC : j - (ν + 1) - (η - ν) < (L.suffix (η + 2)).length := by
      rw [L.suffix_length, L.entries_length_eq]
      omega
    rw [getD_append_ge (by omega), getD_append_ge (by omega), hA, hB,
      getD_shiftAdd _ 2 _ hltC, L.getD_suffix,
      show η + 2 + (j - (ν + 1) - (η - ν)) = j + 1 by omega]

/-- Case 4 lattice-sequence transformation: shifts `(ν, ...]` up by `1`. Returns `L` if the
validity guard fails. -/
def tauSeqCase4 (ν : ℕ) (L : LatticeSequence) : LatticeSequence :=
  if h : ν ≤ L.width then
    { entries := L.subseq 0 ν ++ shiftAdd (L.suffix (ν + 1)) 1
      two_le_length := by
        have h1 : 0 < (L.subseq 0 ν).length :=
          List.length_pos_iff.mpr (subseq_ne_nil_of_le L (Nat.zero_le ν) (by omega))
        have h2 : 0 < (L.suffix (ν + 1)).length :=
          List.length_pos_iff.mpr (suffix_ne_nil_of_le L (by omega))
        simp only [List.length_append, shiftAdd_length]
        omega
      head_eq_zero := by exact head_eq_zero_of_subseq_prefix L ν _ _
      monotone := by
        refine pairwise_append_of_le (pairwise_subseq L 0 ν)
          (pairwise_le_shiftAdd (pairwise_suffix L (ν + 1)) 1) ?_
        intro a ha b hb
        rw [getLast?_subseq_of_le L (Nat.zero_le ν) (by omega)] at ha
        rw [head?_shiftAdd, head?_suffix_of_le L (by omega)] at hb
        simp only [Option.mem_some_iff, Option.map_some] at ha hb
        subst ha; subst hb
        have hle := L.entry_mono (by omega : ν ≤ ν + 1) (by omega)
        omega }
  else L

/-- Definitional unfolding of `tauSeqCase4`. -/
theorem tauSeqCase4_def (ν : ℕ) (L : LatticeSequence) :
    (tauSeqCase4 ν L).entries =
      if ν ≤ L.width then L.subseq 0 ν ++ shiftAdd (L.suffix (ν + 1)) 1 else L.entries := by
  by_cases h : ν ≤ L.width
  · rw [tauSeqCase4, dite_eq_left h, ite_eq_left h]
  · rw [tauSeqCase4, dite_eq_right h, ite_eq_right h]

/-- Width of `tauSeqCase4 ν L` under its validity guard. -/
theorem tauSeqCase4_width {ν : ℕ} {L : LatticeSequence} (h : ν ≤ L.width) :
    (tauSeqCase4 ν L).width = L.width := by
  rw [LatticeSequence.width_def, tauSeqCase4_def, ite_eq_left h]
  simp only [List.length_append, shiftAdd_length]
  rw [L.subseq_zero_length (by omega), L.suffix_length, L.entries_length_eq]
  omega

/-- Entry formula for `tauSeqCase4 ν L` under its validity guard. -/
theorem tauSeqCase4_entry {ν j : ℕ} {L : LatticeSequence}
    (h : ν ≤ L.width) (hj : j ≤ L.width + 1) :
    (tauSeqCase4 ν L).entry j = if j ≤ ν then L.entry j else L.entry j + 1 := by
  rw [LatticeSequence.entry_def, tauSeqCase4_def, ite_eq_left h]
  have hA : (L.subseq 0 ν).length = ν + 1 := L.subseq_zero_length (by omega)
  split_ifs with hjν
  · rw [getD_append_lt (by omega), L.getD_subseq_zero hjν]
  · have hltB : j - (ν + 1) < (L.suffix (ν + 1)).length := by
      rw [L.suffix_length, L.entries_length_eq]
      omega
    rw [getD_append_ge (by omega), hA, getD_shiftAdd _ 1 _ hltB, L.getD_suffix,
      show ν + 1 + (j - (ν + 1)) = j by omega]

/-- Case 5 lattice-sequence transformation: shifts `(g, ...]` down by `1`. Returns `L` if the
validity guard fails. -/
def tauSeqCase5 (g : ℕ) (L : LatticeSequence) : LatticeSequence :=
  if h : g ≤ L.width ∧ L.entry g < L.entry (g + 1) then
    { entries := L.subseq 0 g ++ shiftSub (L.suffix (g + 1)) 1
      two_le_length := by
        have h1 : 0 < (L.subseq 0 g).length :=
          List.length_pos_iff.mpr (subseq_ne_nil_of_le L (Nat.zero_le g) (by omega))
        have h2 : 0 < (L.suffix (g + 1)).length :=
          List.length_pos_iff.mpr (suffix_ne_nil_of_le L (by omega))
        simp only [List.length_append, shiftSub_length]
        omega
      head_eq_zero := by exact head_eq_zero_of_subseq_prefix L g _ _
      monotone := by
        refine pairwise_append_of_le (pairwise_subseq L 0 g)
          (pairwise_le_shiftSub (pairwise_suffix L (g + 1)) 1) ?_
        intro a ha b hb
        rw [getLast?_subseq_of_le L (Nat.zero_le g) (by omega)] at ha
        rw [head?_shiftSub, head?_suffix_of_le L (by omega)] at hb
        simp only [Option.mem_some_iff, Option.map_some] at ha hb
        subst ha; subst hb
        have hlt := h.2
        omega }
  else L

/-- Definitional unfolding of `tauSeqCase5`. -/
theorem tauSeqCase5_def (g : ℕ) (L : LatticeSequence) :
    (tauSeqCase5 g L).entries =
      if g ≤ L.width ∧ L.entry g < L.entry (g + 1) then
        L.subseq 0 g ++ shiftSub (L.suffix (g + 1)) 1
      else L.entries := by
  by_cases h : g ≤ L.width ∧ L.entry g < L.entry (g + 1)
  · rw [tauSeqCase5, dite_eq_left h, ite_eq_left h]
  · rw [tauSeqCase5, dite_eq_right h, ite_eq_right h]

/-- Width of `tauSeqCase5 g L` under its validity guard. -/
theorem tauSeqCase5_width {g : ℕ} {L : LatticeSequence}
    (h : g ≤ L.width ∧ L.entry g < L.entry (g + 1)) :
    (tauSeqCase5 g L).width = L.width := by
  rw [LatticeSequence.width_def, tauSeqCase5_def, ite_eq_left h]
  simp only [List.length_append, shiftSub_length]
  rw [L.subseq_zero_length (by omega), L.suffix_length, L.entries_length_eq]
  omega

/-- Entry formula for `tauSeqCase5 g L` under its validity guard. -/
theorem tauSeqCase5_entry {g j : ℕ} {L : LatticeSequence}
    (h : g ≤ L.width ∧ L.entry g < L.entry (g + 1)) :
    (tauSeqCase5 g L).entry j = if j ≤ g then L.entry j else L.entry j - 1 := by
  rw [LatticeSequence.entry_def, tauSeqCase5_def, ite_eq_left h]
  have hA : (L.subseq 0 g).length = g + 1 := L.subseq_zero_length (by omega)
  split_ifs with hjg
  · rw [getD_append_lt (by omega), L.getD_subseq_zero hjg]
  · rw [getD_append_ge (by omega), hA, getD_shiftSub, L.getD_suffix,
      show g + 1 + (j - (g + 1)) = j by omega]

/-! ### Ascent, `gamma`, and `mu` Lemmas under `tau` Transformations -/

/-- Monotonicity of `gamma` and `mu` under shifting entries strictly past `g` down by `1`. -/
theorem gamma_le_mu_ge_of_shiftSub {L L' : LatticeSequence} {η g : ℕ}
    (hη : η ≤ L.width + 1) (hη' : η ≤ L'.width + 1) (hg : g < η)
    (hlt : L.entry g < L.entry (g + 1))
    (hent : ∀ j ≤ η, L'.entry j = if j ≤ g then L.entry j else L.entry j - 1) :
    L'.gamma η ≤ L.gamma η ∧ L.mu η ≤ L'.mu η := by
  have hsub : ascentSetList (L'.subseq 0 η) ⊆ ascentSetList (L.subseq 0 η) := by
    intro i hi
    rw [mem_ascentSetList_subseq_zero L' hη'] at hi
    rw [mem_ascentSetList_subseq_zero L hη]
    refine ⟨hi.1, ?_⟩
    have h1 := hent i (Nat.le_of_lt hi.1)
    have h2 := hent (i + 1) hi.1
    have hlt' := hi.2
    rw [h1, h2] at hlt'
    split_ifs at hlt' with hi1 hi2
    · exact hlt'
    · have hieq : i = g := by omega
      subst hieq
      exact hlt
    · omega
    · omega
  have hgam : L'.gamma η ≤ L.gamma η := by
    rw [LatticeSequence.gamma_def]; dsimp only
    split_ifs with hne'
    · have hne : (ascentSetList (L.subseq 0 η)).Nonempty := hne'.mono hsub
      rw [LatticeSequence.gamma_def]; dsimp only; rw [dite_eq_left hne]
      exact Int.ofNat_le.mpr (Finset.max'_le _ _ _ fun x hx ↦ Finset.le_max' _ x (hsub hx))
    · exact L.neg_one_le_gamma η
  have hmu1 := L.mu_int_eq hη
  have hmu2 := L'.mu_int_eq hη'
  exact ⟨hgam, by omega⟩

/-- Exact values of `gamma` and `mu` under shifting entries strictly past `ν` up by `1`. -/
theorem gamma_eq_mu_eq_of_shiftAdd {L L' : LatticeSequence} {η ν : ℕ}
    (hη : η ≤ L.width + 1) (hη' : η ≤ L'.width + 1) (hν : ν < η)
    (hγ : L.gamma η ≤ (ν : ℤ))
    (hent : ∀ j ≤ η, L'.entry j = if j ≤ ν then L.entry j else L.entry j + 1) :
    L'.gamma η = (ν : ℤ) ∧ L'.mu η = η - 1 - ν := by
  have hmemν : ν ∈ ascentSetList (L'.subseq 0 η) := by
    rw [mem_ascentSetList_subseq_zero L' hη']
    refine ⟨hν, ?_⟩
    rw [hent ν (Nat.le_of_lt hν), hent (ν + 1) hν, ite_eq_left le_rfl,
      ite_eq_right (by omega : ¬ (ν + 1 ≤ ν))]
    have hle := L.entry_mono (by omega : ν ≤ ν + 1) (by omega); omega
  have hmax : ∀ i ∈ ascentSetList (L'.subseq 0 η), i ≤ ν := by
    intro i hi
    rw [mem_ascentSetList_subseq_zero L' hη'] at hi
    by_contra hgt
    have hlti : ν < i := Nat.lt_of_not_ge hgt
    have hi1 : ¬ i ≤ ν := by omega
    have hi2 : ¬ i + 1 ≤ ν := by omega
    have h1 := hent i (Nat.le_of_lt hi.1)
    have h2 := hent (i + 1) hi.1
    rw [h1, h2, ite_eq_right hi1, ite_eq_right hi2] at hi
    have himem : i ∈ ascentSetList (L.subseq 0 η) :=
      (mem_ascentSetList_subseq_zero L hη).mpr ⟨hi.1, by omega⟩
    have hle : i ≤ (ascentSetList (L.subseq 0 η)).max' ⟨i, himem⟩ := Finset.le_max' _ i himem
    have hgam_eq : L.gamma η = ((ascentSetList (L.subseq 0 η)).max' ⟨i, himem⟩ : ℤ) := by
      rw [LatticeSequence.gamma_def]; dsimp only; exact dite_eq_left ⟨i, himem⟩
    omega
  have hne : (ascentSetList (L'.subseq 0 η)).Nonempty := ⟨ν, hmemν⟩
  have hmax_eq : (ascentSetList (L'.subseq 0 η)).max' hne = ν :=
    le_antisymm (Finset.max'_le _ _ _ hmax) (Finset.le_max' _ ν hmemν)
  constructor
  · rw [LatticeSequence.gamma_def]; dsimp only; rw [dite_eq_left hne, hmax_eq]
  · rw [LatticeSequence.mu_def]; dsimp only; rw [dite_eq_left hne, hmax_eq]

end Papers.arxiv_2506_16463
