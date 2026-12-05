module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yorick Herrmann, Connor Hill, Merlin
   Phillips, Daniel Flores, Steven J. Miller, Steven Senger, "Additional Constructions of
   Sequences of Alternating Sum and Difference Dominated Sets", arXiv:2509.12829 (v1),
   https://arxiv.org/abs/2509.12829v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12829.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Punctured Discrete Intervals and Nathanson's Parametric MSTD Construction

This module formalizes under standard Lean axioms the punctured-interval sumset/difference-set
lemma and Nathanson's parametric construction of More Sums Than Differences (MSTD) sets from the
first part of Subsection 2.2 of Herrmann, Hill, Phillips, Flores, Miller, and Senger, *Additional
Constructions of Sequences of Alternating Sum and Difference Dominated Sets* (`arXiv:2509.12829v1`).

1. **Punctured discrete intervals**:
   for `m, r : ℕ` with `4 ≤ m` and `2 ≤ r ≤ m - 3`, the punctured interval
   `B = [0, m - 1] \ {r}` satisfies `B + B = [0, 2m - 2]` and `B - B = [-(m - 1), m - 1]`.
2. **Nathanson's parametric MSTD family**:
   for integers `m ≥ 4`, `1 ≤ d ≤ m - 1` with `2 * d ≠ m`, and `k ≥ 3` when `2 * d < m` (`k ≥ 4`
   when `m < 2 * d`), the symmetric core `A* = B ∪ L ∪ (a* - B)` with `a* = (k + 1)m - 2d` is
   symmetric at `a*`, while adjoining `m` yields an MSTD set `A = A* ∪ {m}` satisfying
   `2m ∈ (A + A) \ (A* + A*)` and `A* - {m} ⊂ A* - A*`.
3. **Intended-domain specializations across both parameter branches**:
   `(m, d, k) = (4, 1, 3)` (`2 * d < m`) recovers Conway's minimal MSTD set `conwaySet`, and
   `(m, d, k) = (4, 3, 4)` (`m < 2 * d`) yields the 10-element MSTD set
   `{0, 1, 2, 4, 5, 9, 13, 14, 15, 16}`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2509_12829`:

* `puncturedInterval`, `puncturedInterval_def`, `mem_puncturedInterval`,
  `puncturedInterval_eq_sdiff`, `puncturedInterval_add_self`, `puncturedInterval_sub_self`,
  `puncturedInterval_sumset_and_diffset`, `puncturedInterval_five_two`:
  punctured discrete interval `B = [0, m - 1] \ {r}` and its sumset/difference-set identities.
* `nathansonB`, `nathansonB_def`, `mem_nathansonB`, `nathansonB_eq_puncturedInterval`,
  `card_nathansonB_int`, `nathansonL`, `nathansonL_def`, `mem_nathansonL`, `nathansonCenter`,
  `nathansonCenter_def`, `nathansonSymmSet`, `nathansonSymmSet_def`, `mem_nathansonSymmSet`,
  `nathansonSet`, `nathansonSet_def`, `mem_nathansonSet`:
  blocks and sets of Nathanson's MSTD construction.
* `three_le_k_of_nathanson`, `two_mul_lt_reflectAt_nathansonB`, `notMem_nathansonSymmSet_self`,
  `isSymmetricAt_nathansonL`, `isSymmetricAt_union_reflectAt`, `isSymmetricAt_nathansonSymmSet`,
  `two_mul_notMem_add_self_nathansonSymmSet`, `two_mul_mem_nathansonSet_sdiff_symmSet`,
  `nathansonSymmSet_sub_singleton_subset`, `singleton_sub_nathansonSymmSet_subset`,
  `nathansonSymmSet_sub_singleton_ssubset`, `nathansonSet_sub_self_eq_symmSet`,
  `isMSTD_nathansonSet`, `nathanson_mstd_theorem`:
  reflection symmetry, missing sum `2m`, difference absorption, and MSTD theorem.
* `conwaySet_eq_nathansonSet`, `nathansonSet_four_three_four_eq`,
  `isMSTD_nathansonSet_four_three_four`:
  concrete realizations of both branches `2 * d < m` and `m < 2 * d`.

## Source correspondence

Corresponds to `AdditionalConstructionsOfAlternatingSequences.tex`,
Subsection 2.2 (lines 351–374, 893):

* Theorem `\label{NathansonTheorem1}` (lines 353–370): `nathansonB`, `nathansonL`,
  `nathansonCenter`, `nathansonSymmSet`, `nathansonSet`, `isSymmetricAt_nathansonSymmSet`,
  `two_mul_mem_nathansonSet_sdiff_symmSet`, `nathansonSymmSet_sub_singleton_ssubset`,
  `isMSTD_nathansonSet`, `nathanson_mstd_theorem`.
* Lemma `\label{lemma1}` (lines 372–374): `puncturedInterval`, `puncturedInterval_add_self`,
  `puncturedInterval_sub_self`, `puncturedInterval_sumset_and_diffset`.
* Conway specialization of Nathanson's construction (line 893): `conwaySet_eq_nathansonSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open PaperLib
open scoped Pointwise

namespace Papers.arxiv_2509_12829

/-! ### Punctured Discrete Intervals -/

/-- The punctured discrete integer interval `[0, m - 1] \ {r}`, modeled as
`(Icc 0 (m - 1)).erase r`. -/
def puncturedInterval (m r : ℤ) : Finset ℤ :=
  (Icc 0 (m - 1)).erase r

/-- Definitional unfolding of `puncturedInterval`. -/
theorem puncturedInterval_def (m r : ℤ) :
    puncturedInterval m r = (Icc 0 (m - 1)).erase r :=
  rfl

/-- Membership characterization for `puncturedInterval m r`. -/
@[simp, grind =]
theorem mem_puncturedInterval {m r x : ℤ} :
    x ∈ puncturedInterval m r ↔ x ≠ r ∧ 0 ≤ x ∧ x ≤ m - 1 := by
  rw [puncturedInterval_def, mem_erase, mem_Icc]

/-- Equivalence between `puncturedInterval m r` and `Icc 0 (m - 1) \ {r}`. -/
theorem puncturedInterval_eq_sdiff (m r : ℤ) :
    puncturedInterval m r = Icc 0 (m - 1) \ {r} := by
  ext x
  simp only [mem_puncturedInterval, mem_sdiff, mem_Icc, mem_singleton]
  tauto

/-- Sumset of a punctured discrete interval `[0, m - 1] \ {r}` with itself for `4 ≤ m` and
`2 ≤ r ≤ m - 3`: removing an interior element at distance at least `2` from both endpoints leaves
the sumset `[0, 2m - 2]` intact. -/
theorem puncturedInterval_add_self {m r : ℕ} (hm : 4 ≤ m) (hr₁ : 2 ≤ r) (hr₂ : r ≤ m - 3) :
    puncturedInterval (m : ℤ) (r : ℤ) + puncturedInterval (m : ℤ) (r : ℤ) =
      Icc 0 (2 * (m : ℤ) - 2) := by
  ext z
  simp only [mem_add, mem_puncturedInterval, mem_Icc]
  refine ⟨fun ⟨x, ⟨_, _, _⟩, y, ⟨_, _, _⟩, h⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hz0, hzm⟩ ↦ ?_⟩
  by_cases hz_low : z ≤ (m : ℤ) - 1
  · by_cases hzr : z = (r : ℤ)
    · exact ⟨1, ⟨by omega, by omega, by omega⟩, z - 1, ⟨by omega, by omega, by omega⟩, by omega⟩
    · exact ⟨0, ⟨by omega, by omega, by omega⟩, z, ⟨hzr, hz0, hz_low⟩, by omega⟩
  · by_cases hzr : z - ((m : ℤ) - 1) = (r : ℤ)
    · exact ⟨(m : ℤ) - 2, ⟨by omega, by omega, by omega⟩, z - ((m : ℤ) - 2),
        ⟨by omega, by omega, by omega⟩, by omega⟩
    · exact ⟨(m : ℤ) - 1, ⟨by omega, by omega, by omega⟩, z - ((m : ℤ) - 1),
        ⟨hzr, by omega, by omega⟩, by omega⟩

/-- Difference set of a punctured discrete interval `[0, m - 1] \ {r}` with itself for `4 ≤ m` and
`2 ≤ r ≤ m - 3`. -/
theorem puncturedInterval_sub_self {m r : ℕ} (hm : 4 ≤ m) (hr₁ : 2 ≤ r) (hr₂ : r ≤ m - 3) :
    puncturedInterval (m : ℤ) (r : ℤ) - puncturedInterval (m : ℤ) (r : ℤ) =
      Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1) := by
  ext z
  simp only [mem_sub, mem_puncturedInterval, mem_Icc]
  refine ⟨fun ⟨x, ⟨_, _, _⟩, y, ⟨_, _, _⟩, h⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hz_lo, hz_hi⟩ ↦ ?_⟩
  by_cases hz0 : 0 ≤ z
  · by_cases hzr : z = (r : ℤ)
    · exact ⟨z + 1, ⟨by omega, by omega, by omega⟩, 1, ⟨by omega, by omega, by omega⟩, by omega⟩
    · exact ⟨z, ⟨hzr, hz0, hz_hi⟩, 0, ⟨by omega, by omega, by omega⟩, by omega⟩
  · by_cases hzr : -z = (r : ℤ)
    · exact ⟨1, ⟨by omega, by omega, by omega⟩, 1 - z, ⟨by omega, by omega, by omega⟩, by omega⟩
    · exact ⟨0, ⟨by omega, by omega, by omega⟩, -z, ⟨hzr, by omega, by omega⟩, by omega⟩

/-- Combined sumset and difference-set identity for the punctured discrete interval
`B = [0, m - 1] \ {r}` (`4 ≤ m`, `2 ≤ r`, `r ≤ m - 3`). -/
theorem puncturedInterval_sumset_and_diffset {m r : ℕ} (hm : 4 ≤ m) (hr₁ : 2 ≤ r)
    (hr₂ : r ≤ m - 3) :
    puncturedInterval (m : ℤ) (r : ℤ) + puncturedInterval (m : ℤ) (r : ℤ) =
        Icc 0 (2 * (m : ℤ) - 2) ∧
      puncturedInterval (m : ℤ) (r : ℤ) - puncturedInterval (m : ℤ) (r : ℤ) =
        Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1) :=
  ⟨puncturedInterval_add_self hm hr₁ hr₂, puncturedInterval_sub_self hm hr₁ hr₂⟩

/-- Concrete non-vacuity instance of `puncturedInterval_sumset_and_diffset` at `m = 5, r = 2`
(`B = {0, 1, 3, 4}`). -/
theorem puncturedInterval_five_two :
    puncturedInterval 5 2 + puncturedInterval 5 2 = Icc 0 8 ∧
      puncturedInterval 5 2 - puncturedInterval 5 2 = Icc (-4) 4 :=
  puncturedInterval_sumset_and_diffset (m := 5) (r := 2) (by omega) le_rfl (by omega)

/-! ### Nathanson's MSTD Family -/

/-- The punctured base block `B = [0, m - 1] \ {d}` in Nathanson's MSTD construction. -/
def nathansonB (m d : ℤ) : Finset ℤ :=
  Icc 0 (m - 1) \ {d}

/-- Definitional unfolding of `nathansonB`. -/
theorem nathansonB_def (m d : ℤ) : nathansonB m d = Icc 0 (m - 1) \ {d} :=
  rfl

/-- Membership characterization for `nathansonB m d`. -/
@[simp, grind =]
theorem mem_nathansonB {m d x : ℤ} : x ∈ nathansonB m d ↔ 0 ≤ x ∧ x ≤ m - 1 ∧ x ≠ d := by
  simp only [nathansonB_def, mem_sdiff, mem_Icc, mem_singleton]
  tauto

/-- `nathansonB m d` agrees with `puncturedInterval m d`. -/
theorem nathansonB_eq_puncturedInterval (m d : ℤ) : nathansonB m d = puncturedInterval m d :=
  (puncturedInterval_eq_sdiff m d).symm

/-- For `4 ≤ m` and `1 ≤ d ≤ m - 1`, `nathansonB m d` has cardinality `m - 1`. -/
theorem card_nathansonB_int {m d : ℤ} (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) :
    (#(nathansonB m d) : ℤ) = m - 1 := by
  rw [nathansonB_eq_puncturedInterval, puncturedInterval_def,
    card_erase_of_mem (mem_Icc.mpr ⟨by omega, hd₂⟩)]
  have hc : (#(Icc (0 : ℤ) (m - 1)) : ℤ) = m := by
    rw [Int.card_Icc_of_le _ _ (by omega)]
    ring
  omega

/-- The arithmetic-progression middle block `L = {j * m - d | 1 ≤ j ≤ k}` in Nathanson's MSTD
construction. -/
def nathansonL (m d k : ℤ) : Finset ℤ :=
  (Icc 1 k).image (fun j : ℤ ↦ j * m - d)

/-- Definitional unfolding of `nathansonL`. -/
theorem nathansonL_def (m d k : ℤ) :
    nathansonL m d k = (Icc 1 k).image (fun j : ℤ ↦ j * m - d) :=
  rfl

/-- Membership characterization for `nathansonL m d k`. -/
@[simp, grind =]
theorem mem_nathansonL {m d k x : ℤ} :
    x ∈ nathansonL m d k ↔ ∃ j : ℤ, (1 ≤ j ∧ j ≤ k) ∧ j * m - d = x := by
  simp only [nathansonL_def, mem_image, mem_Icc]

/-- The center of reflection `a* = (k + 1) * m - 2 * d` in Nathanson's MSTD construction. -/
def nathansonCenter (m d k : ℤ) : ℤ :=
  (k + 1) * m - 2 * d

/-- Definitional unfolding of `nathansonCenter`. -/
theorem nathansonCenter_def (m d k : ℤ) : nathansonCenter m d k = (k + 1) * m - 2 * d :=
  rfl

/-- The symmetric precursor `A* = B ∪ L ∪ (a* - B)` in Nathanson's MSTD construction. -/
def nathansonSymmSet (m d k : ℤ) : Finset ℤ :=
  nathansonB m d ∪ nathansonL m d k ∪ Finset.reflectAt (nathansonCenter m d k) (nathansonB m d)

/-- Definitional unfolding of `nathansonSymmSet`. -/
theorem nathansonSymmSet_def (m d k : ℤ) :
    nathansonSymmSet m d k =
      nathansonB m d ∪ nathansonL m d k ∪
        Finset.reflectAt (nathansonCenter m d k) (nathansonB m d) :=
  rfl

/-- Membership characterization for `nathansonSymmSet m d k`. -/
theorem mem_nathansonSymmSet {m d k x : ℤ} :
    x ∈ nathansonSymmSet m d k ↔
      x ∈ nathansonB m d ∨ x ∈ nathansonL m d k ∨
        nathansonCenter m d k - x ∈ nathansonB m d := by
  simp only [nathansonSymmSet_def, mem_union, Finset.mem_reflectAt, or_assoc]

/-- Nathanson's MSTD set `A = A* ∪ {m}`. -/
def nathansonSet (m d k : ℤ) : Finset ℤ :=
  nathansonSymmSet m d k ∪ {m}

/-- Definitional unfolding of `nathansonSet`. -/
theorem nathansonSet_def (m d k : ℤ) : nathansonSet m d k = nathansonSymmSet m d k ∪ {m} :=
  rfl

/-- Membership characterization for `nathansonSet m d k`. -/
@[simp, grind =]
theorem mem_nathansonSet {m d k x : ℤ} :
    x ∈ nathansonSet m d k ↔ x ∈ nathansonSymmSet m d k ∨ x = m := by
  simp only [nathansonSet_def, mem_union, mem_singleton]

/-- Under Nathanson's parameter threshold on `k` with `2 * d ≠ m`, one always has `3 ≤ k`. -/
theorem three_le_k_of_nathanson {m d k : ℤ} (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) : 3 ≤ k := by
  rcases lt_or_gt_of_ne hd_half with hlt | hgt
  · exact hk.1 hlt
  · have := hk.2 hgt
    omega

/-- Every element in the reflected upper block `Finset.reflectAt (nathansonCenter m d k)
(nathansonB m d)` strictly exceeds `2 * m` under Nathanson's parameter conditions. -/
theorem two_mul_lt_reflectAt_nathansonB {m d k x : ℤ}
    (hm : 4 ≤ m) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k))
    (hx : x ∈ Finset.reflectAt (nathansonCenter m d k) (nathansonB m d)) : 2 * m < x := by
  rw [Finset.mem_reflectAt, mem_nathansonB, nathansonCenter_def] at hx
  rcases lt_or_gt_of_ne hd_half with hlt | hgt
  · have := hk.1 hlt
    nlinarith
  · have := hk.2 hgt
    nlinarith

private lemma nathansonSymmSet_nonneg {m d k x : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) (hx : x ∈ nathansonSymmSet m d k) :
    0 ≤ x := by
  rcases mem_nathansonSymmSet.mp hx with hxB | hxL | hxR
  · exact (mem_nathansonB.mp hxB).1
  · obtain ⟨j, ⟨hj1, _⟩, rfl⟩ := mem_nathansonL.mp hxL
    nlinarith
  · have := two_mul_lt_reflectAt_nathansonB hm hd₂ hd_half hk (Finset.mem_reflectAt.mpr hxR)
    omega

private lemma mul_ne_of_lt_abs {c m u : ℤ} (h1 : -m < u) (h2 : u < m) (h0 : u ≠ 0) :
    c * m ≠ u := by
  intro heq
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · nlinarith
  · exact h0 (by linarith)
  · nlinarith

private lemma mul_ne_two_mul_d {c m d : ℤ} (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1)
    (hd_half : 2 * d ≠ m) :
    c * m ≠ 2 * d := by
  intro heq
  rcases lt_trichotomy c 1 with hlt | rfl | hgt
  · rcases le_or_gt c (-1) with hneg | hz
    · nlinarith
    · have hc0 : c = 0 := by omega
      rw [hc0] at heq
      omega
  · exact hd_half (by linarith)
  · nlinarith

private lemma union_singleton_sub_self_eq {S : Finset ℤ} {a : ℤ} (hS : S.Nonempty)
    (hsub : ({a} : Finset ℤ) - S ⊆ S - S) : (S ∪ {a}) - (S ∪ {a}) = S - S := by
  refine Subset.antisymm (fun z hz ↦ ?_) (sub_subset_sub subset_union_left subset_union_left)
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz
  rcases mem_union.mp hx with hxS | hxa <;> rcases mem_union.mp hy with hyS | hya
  · exact sub_mem_sub hxS hyS
  · rw [mem_singleton.mp hya, ← neg_mem_sub_self]
    have heq : -(x - a) = a - x := by omega
    exact heq ▸ hsub (sub_mem_sub (mem_singleton_self a) hxS)
  · rw [mem_singleton.mp hxa]
    exact hsub (sub_mem_sub (mem_singleton_self a) hyS)
  · rw [mem_singleton.mp hxa, mem_singleton.mp hya, sub_self]
    exact zero_mem_sub_self hS

/-- `m` does not belong to `nathansonSymmSet m d k` under Nathanson's parameter conditions. -/
theorem notMem_nathansonSymmSet_self {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    m ∉ nathansonSymmSet m d k := by
  intro hm_mem
  rcases mem_nathansonSymmSet.mp hm_mem with hmB | hmL | hmR
  · have := (mem_nathansonB.mp hmB).2.1
    omega
  · obtain ⟨j, _, hjm⟩ := mem_nathansonL.mp hmL
    exact mul_ne_of_lt_abs (c := j - 1) (m := m) (u := d) (by omega) (by omega) (by omega)
      (by linarith)
  · have := two_mul_lt_reflectAt_nathansonB hm hd₂ hd_half hk (Finset.mem_reflectAt.mpr hmR)
    omega

/-- The middle progression `nathansonL m d k` is symmetric with respect to
`nathansonCenter m d k`. -/
theorem isSymmetricAt_nathansonL (m d k : ℤ) :
    IsSymmetricAt (nathansonCenter m d k) (nathansonL m d k) := by
  rw [isSymmetricAt_iff_forall_mem]
  intro x hx
  obtain ⟨j, ⟨hj1, hjk⟩, rfl⟩ := mem_nathansonL.mp hx
  exact mem_nathansonL.mpr ⟨k + 1 - j, ⟨by omega, by omega⟩, by rw [nathansonCenter_def]; ring⟩

/-- Any union `B ∪ Finset.reflectAt a B` is symmetric with respect to `a`. -/
theorem isSymmetricAt_union_reflectAt (a : ℤ) (B : Finset ℤ) :
    IsSymmetricAt a (B ∪ Finset.reflectAt a B) := by
  rw [isSymmetricAt_iff_forall_mem]
  intro x hx
  rcases mem_union.mp hx with hxB | hxR
  · exact mem_union_right _ (Finset.mem_reflectAt.mpr (by simpa using hxB))
  · exact mem_union_left _ (Finset.mem_reflectAt.mp hxR)

/-- `nathansonSymmSet m d k` is symmetric with respect to `nathansonCenter m d k`. -/
theorem isSymmetricAt_nathansonSymmSet (m d k : ℤ) :
    IsSymmetricAt (nathansonCenter m d k) (nathansonSymmSet m d k) := by
  have heq : nathansonSymmSet m d k =
      (nathansonB m d ∪ Finset.reflectAt (nathansonCenter m d k) (nathansonB m d)) ∪
        nathansonL m d k := by
    ext x
    simp only [nathansonSymmSet_def, mem_union]
    tauto
  exact heq ▸ (isSymmetricAt_union_reflectAt _ _).union (isSymmetricAt_nathansonL m d k)

/-- `2 * m` does not belong to `nathansonSymmSet m d k + nathansonSymmSet m d k`. -/
theorem two_mul_notMem_add_self_nathansonSymmSet {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    2 * m ∉ nathansonSymmSet m d k + nathansonSymmSet m d k := by
  intro hmem
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.mp hmem
  have hx0 := nathansonSymmSet_nonneg hm hd₁ hd₂ hd_half hk hx
  have hy0 := nathansonSymmSet_nonneg hm hd₁ hd₂ hd_half hk hy
  have hBL : ∀ z ∈ nathansonSymmSet m d k,
      z ≤ 2 * m → z ∈ nathansonB m d ∨ z ∈ nathansonL m d k :=
    fun z hz hle ↦ by
      rcases mem_nathansonSymmSet.mp hz with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · have := two_mul_lt_reflectAt_nathansonB hm hd₂ hd_half hk (Finset.mem_reflectAt.mpr h)
        omega
  rcases hBL x hx (by omega) with hxB | hxL <;> rcases hBL y hy (by omega) with hyB | hyL
  · rw [mem_nathansonB] at hxB hyB
    omega
  · rw [mem_nathansonB] at hxB
    obtain ⟨j, _, rfl⟩ := mem_nathansonL.mp hyL
    exact mul_ne_of_lt_abs (c := 2 - j) (m := m) (u := x - d) (by omega) (by omega) (by omega)
      (by linarith)
  · rw [mem_nathansonB] at hyB
    obtain ⟨j, _, rfl⟩ := mem_nathansonL.mp hxL
    exact mul_ne_of_lt_abs (c := 2 - j) (m := m) (u := y - d) (by omega) (by omega) (by omega)
      (by linarith)
  · obtain ⟨i, _, rfl⟩ := mem_nathansonL.mp hxL
    obtain ⟨j, _, rfl⟩ := mem_nathansonL.mp hyL
    exact mul_ne_two_mul_d (c := i + j - 2) hd₁ hd₂ hd_half (by linarith)

/-- `2 * m` belongs to `(A + A) \ (A* + A*)` for Nathanson's set `A = nathansonSet m d k` and
`A* = nathansonSymmSet m d k`. -/
theorem two_mul_mem_nathansonSet_sdiff_symmSet {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    2 * m ∈ (nathansonSet m d k + nathansonSet m d k) \
      (nathansonSymmSet m d k + nathansonSymmSet m d k) := by
  refine mem_sdiff.mpr ⟨?_, two_mul_notMem_add_self_nathansonSymmSet hm hd₁ hd₂ hd_half hk⟩
  have hm_mem : m ∈ nathansonSet m d k := mem_nathansonSet.mpr (Or.inr rfl)
  exact (show m + m = 2 * m by ring) ▸ add_mem_add hm_mem hm_mem

private lemma d_mem_sub_self_nathansonSymmSet {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    d ∈ nathansonSymmSet m d k - nathansonSymmSet m d k := by
  have hk3 := three_le_k_of_nathanson hd_half hk
  have hB : ∀ b, 0 ≤ b → b ≤ m - 1 → b ≠ d → b ∈ nathansonSymmSet m d k := fun b h1 h2 h3 ↦
    mem_nathansonSymmSet.mpr (Or.inl (mem_nathansonB.mpr ⟨h1, h2, h3⟩))
  by_cases hd1 : d = 1
  · subst hd1
    exact mem_sub.mpr ⟨3, hB 3 (by omega) (by omega) (by omega),
      2, hB 2 (by omega) (by omega) (by omega), by omega⟩
  · by_cases hdm1 : d = m - 1
    · subst hdm1
      have hL : 2 * m - (m - 1) ∈ nathansonSymmSet m (m - 1) k :=
        mem_nathansonSymmSet.mpr (Or.inr (Or.inl
          (mem_nathansonL.mpr ⟨2, ⟨by omega, by omega⟩, rfl⟩)))
      exact mem_sub.mpr ⟨2 * m - (m - 1), hL, 2, hB 2 (by omega) (by omega) (by omega), by omega⟩
    · exact mem_sub.mpr ⟨d + 1, hB (d + 1) (by omega) (by omega) (by omega),
        1, hB 1 (by omega) (by omega) (by omega), by omega⟩

/-- Pointwise inclusion `A* - {m} ⊆ A* - A*` in Nathanson's MSTD construction. -/
theorem nathansonSymmSet_sub_singleton_subset {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    nathansonSymmSet m d k - {m} ⊆ nathansonSymmSet m d k - nathansonSymmSet m d k := by
  have hk3 := three_le_k_of_nathanson hd_half hk
  have hneg_d := neg_mem_sub_self.mpr (d_mem_sub_self_nathansonSymmSet hm hd₁ hd₂ hd_half hk)
  have hB : ∀ b, 0 ≤ b → b ≤ m - 1 → b ≠ d → b ∈ nathansonSymmSet m d k := fun b h1 h2 h3 ↦
    mem_nathansonSymmSet.mpr (Or.inl (mem_nathansonB.mpr ⟨h1, h2, h3⟩))
  have hL : ∀ j, 1 ≤ j → j ≤ k → j * m - d ∈ nathansonSymmSet m d k := fun j h1 h2 ↦
    mem_nathansonSymmSet.mpr (Or.inr (Or.inl (mem_nathansonL.mpr ⟨j, ⟨h1, h2⟩, rfl⟩)))
  have hR : ∀ b, 0 ≤ b → b ≤ m - 1 → b ≠ d →
      nathansonCenter m d k - b ∈ nathansonSymmSet m d k := fun b h1 h2 h3 ↦ by
    refine mem_nathansonSymmSet.mpr (Or.inr (Or.inr ?_))
    simpa using mem_nathansonB.mpr ⟨h1, h2, h3⟩
  have h0B := hB 0 le_rfl (by omega) (by omega)
  intro z hz
  obtain ⟨x, hx, u, hu, rfl⟩ := mem_sub.mp hz
  rw [mem_singleton.mp hu]
  rcases mem_nathansonSymmSet.mp hx with hxB | hxL | hxR
  · rw [mem_nathansonB] at hxB
    by_cases hx0 : x = 0
    · exact hx0 ▸ mem_sub.mpr ⟨1 * m - d, hL 1 le_rfl (by omega),
        2 * m - d, hL 2 (by omega) (by omega), by ring⟩
    · by_cases hmb : m - x = d
      · exact (show x - m = -d by omega) ▸ hneg_d
      · exact mem_sub.mpr ⟨0, h0B, m - x, hB (m - x) (by omega) (by omega) hmb, by omega⟩
  · obtain ⟨j, ⟨hj1, hjk⟩, rfl⟩ := mem_nathansonL.mp hxL
    by_cases hj_one : j = 1
    · exact hj_one ▸ (show 1 * m - d - m = -d by ring) ▸ hneg_d
    · exact mem_sub.mpr ⟨(j - 1) * m - d, hL (j - 1) (by omega) (by omega), 0, h0B, by ring⟩
  · rw [mem_nathansonB, nathansonCenter_def] at hxR
    let b := (k + 1) * m - 2 * d - x
    have hb0 : 0 ≤ b := hxR.1
    have hbm : b ≤ m - 1 := hxR.2.1
    have hbd : b ≠ d := hxR.2.2
    rw [show x - m = k * m - 2 * d - b by dsimp [b]; ring]
    by_cases hb_zero : b = 0
    · rw [hb_zero, sub_zero]
      by_cases hd_end : d = 1 ∨ d = m - 1
      · exact mem_sub.mpr ⟨nathansonCenter m d k - (m - 2), hR (m - 2) (by omega) (by omega)
          (by omega), 2, hB 2 (by omega) (by omega) (by omega), by rw [nathansonCenter_def]; ring⟩
      · exact mem_sub.mpr ⟨nathansonCenter m d k - (m - 1), hR (m - 1) (by omega) (by omega)
          (by omega), 1, hB 1 (by omega) (by omega) (by omega), by rw [nathansonCenter_def]; ring⟩
    · by_cases hbd_lt : b + d ≤ m - 1
      · exact mem_sub.mpr ⟨k * m - d, hL k (by omega) le_rfl,
          b + d, hB (b + d) (by omega) hbd_lt (by omega), by ring⟩
      · by_cases hbdm : b + d - m = d
        · have hk4 := hk.2 (by omega)
          rw [show b = 2 * d - m by omega]
          by_cases hdm1 : d = m - 1
          · rw [hdm1]
            exact mem_sub.mpr ⟨(k - 1) * m - (m - 1),
              hdm1 ▸ hL (k - 1) (by omega) (by omega),
              m - 3, hdm1 ▸ hB (m - 3) (by omega) (by omega) (by omega), by ring⟩
          · exact mem_sub.mpr ⟨nathansonCenter m d k - (d - 1),
              hR (d - 1) (by omega) (by omega) (by omega),
              d + 1, hB (d + 1) (by omega) (by omega) (by omega),
              by rw [nathansonCenter_def]; ring⟩
        · exact mem_sub.mpr ⟨(k - 1) * m - d, hL (k - 1) (by omega) (by omega),
            b + d - m, hB (b + d - m) (by omega) (by omega) hbdm, by ring⟩

/-- Reflected inclusion `{m} - A* ⊆ A* - A*` in Nathanson's MSTD construction. -/
theorem singleton_sub_nathansonSymmSet_subset {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    ({m} : Finset ℤ) - nathansonSymmSet m d k ⊆
      nathansonSymmSet m d k - nathansonSymmSet m d k := by
  intro z hz
  obtain ⟨u, hu, x, hx, rfl⟩ := mem_sub.mp hz
  rw [mem_singleton.mp hu, ← neg_mem_sub_self, show -(m - x) = x - m by omega]
  exact nathansonSymmSet_sub_singleton_subset hm hd₁ hd₂ hd_half hk
    (sub_mem_sub hx (mem_singleton_self m))

/-- Strict inclusion `A* - {m} ⊂ A* - A*` in Nathanson's MSTD construction (`0 ∈ A* - A*`, whereas
`0 ∉ A* - {m}` since `m ∉ A*`). -/
theorem nathansonSymmSet_sub_singleton_ssubset {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    nathansonSymmSet m d k - {m} ⊂ nathansonSymmSet m d k - nathansonSymmSet m d k := by
  refine (ssubset_iff_of_subset
    (nathansonSymmSet_sub_singleton_subset hm hd₁ hd₂ hd_half hk)).mpr ?_
  have h0B : (0 : ℤ) ∈ nathansonSymmSet m d k :=
    mem_nathansonSymmSet.mpr (Or.inl (mem_nathansonB.mpr ⟨le_rfl, by omega, by omega⟩))
  refine ⟨0, zero_mem_sub_self ⟨0, h0B⟩, fun h0_mem ↦ ?_⟩
  obtain ⟨x, hx, u, hu, hxu⟩ := mem_sub.mp h0_mem
  rw [mem_singleton.mp hu] at hxu
  exact notMem_nathansonSymmSet_self hm hd₁ hd₂ hd_half hk ((show x = m by omega) ▸ hx)

/-- The difference set of `nathansonSet m d k` equals the difference set of its symmetric core
`nathansonSymmSet m d k`. -/
theorem nathansonSet_sub_self_eq_symmSet {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    nathansonSet m d k - nathansonSet m d k =
      nathansonSymmSet m d k - nathansonSymmSet m d k := by
  have h0B : (0 : ℤ) ∈ nathansonSymmSet m d k :=
    mem_nathansonSymmSet.mpr (Or.inl (mem_nathansonB.mpr ⟨le_rfl, by omega, by omega⟩))
  exact union_singleton_sub_self_eq ⟨0, h0B⟩
    (singleton_sub_nathansonSymmSet_subset hm hd₁ hd₂ hd_half hk)

/-- Nathanson's set `nathansonSet m d k` is MSTD under Nathanson's parameter conditions. -/
theorem isMSTD_nathansonSet {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    IsMSTD (nathansonSet m d k) := by
  rw [isMSTD_iff, nathansonSet_sub_self_eq_symmSet hm hd₁ hd₂ hd_half hk,
    ← (isSymmetricAt_nathansonSymmSet m d k).card_add_self_eq_card_sub_self]
  apply card_lt_card
  have hsub : nathansonSymmSet m d k + nathansonSymmSet m d k ⊆
      nathansonSet m d k + nathansonSet m d k :=
    add_subset_add subset_union_left subset_union_left
  obtain ⟨h1, h2⟩ := mem_sdiff.mp (two_mul_mem_nathansonSet_sdiff_symmSet hm hd₁ hd₂ hd_half hk)
  exact (ssubset_iff_of_subset hsub).mpr ⟨2 * m, h1, h2⟩

/-- **Nathanson's MSTD theorem**: for integers `m ≥ 4`, `1 ≤ d ≤ m - 1` with `2 * d ≠ m`, and
`k ≥ 3` if `2 * d < m` (`k ≥ 4` if `m < 2 * d`), `A = nathansonSet m d k` is MSTD,
`2 * m ∈ (A + A) \ (A* + A*)`, and `A* - {m} ⊂ A* - A*`. -/
theorem nathanson_mstd_theorem {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    IsMSTD (nathansonSet m d k) ∧
      2 * m ∈ (nathansonSet m d k + nathansonSet m d k) \
        (nathansonSymmSet m d k + nathansonSymmSet m d k) ∧
      nathansonSymmSet m d k - {m} ⊂ nathansonSymmSet m d k - nathansonSymmSet m d k :=
  ⟨isMSTD_nathansonSet hm hd₁ hd₂ hd_half hk,
    two_mul_mem_nathansonSet_sdiff_symmSet hm hd₁ hd₂ hd_half hk,
    nathansonSymmSet_sub_singleton_ssubset hm hd₁ hd₂ hd_half hk⟩

/-! ### Concrete Realizations of Both Parameter Branches -/

/-- Specializing Nathanson's construction to `(m, d, k) = (4, 1, 3)` (`2 * d < m` branch) recovers
Conway's 8-element MSTD set `{0, 2, 3, 4, 7, 11, 12, 14}`. -/
theorem conwaySet_eq_nathansonSet : conwaySet = nathansonSet 4 1 3 := by
  decide

/-- Explicit set of elements for `(m, d, k) = (4, 3, 4)` (`m < 2 * d` branch of Nathanson's MSTD
construction). -/
theorem nathansonSet_four_three_four_eq :
    nathansonSet 4 3 4 = {0, 1, 2, 4, 5, 9, 12, 13, 14} := by
  decide

/-- Concrete MSTD instance of Nathanson's construction on the `m < 2 * d` (`k ≥ 4`) branch at
`(m, d, k) = (4, 3, 4)`. -/
theorem isMSTD_nathansonSet_four_three_four : IsMSTD (nathansonSet 4 3 4) :=
  isMSTD_nathansonSet le_rfl (by omega) (by omega) (by omega) ⟨fun h ↦ by omega, fun _ ↦ le_rfl⟩

end Papers.arxiv_2509_12829
