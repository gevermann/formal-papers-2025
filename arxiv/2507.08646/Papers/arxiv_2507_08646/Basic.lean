module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Melvyn B. Nathanson, "Additive sumset sizes with tetrahedral differences", arXiv:2507.08646,
https://arxiv.org/abs/2507.08646. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_08646/README.md. -/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import PaperLib.Combinatorics.Additive.SumsetSize.Basic
public import PaperLib.Combinatorics.Additive.SumsetSizes
public import PaperLib.Combinatorics.Additive.IntegerSumset.Affine

import Mathlib.Data.Sym.Card

/-!
# Foundations for Additive Sumset Sizes with Tetrahedral Differences

This module establishes foundational definitions and combinatorial identities for the sumset size
range problem in `arXiv:2507.08646`:

1. **Sumset size ranges**: `sumsetSizeRange` (a transparent abbreviation for the canonical
   additive-monoid carrier `Finset.nsmulSumsetSizeSet`), its unfolding and membership API, the
   bridge theorem `sumsetSizeRange_eq_sumsetSizeSet` identifying it with the `AddCommSemigroup`
   carrier `Finset.sumsetSizeSet` for positive `h : ℕ+`, and invariance under rational affine
   equivalence (`Finset.IsAffineEquiv`).
2. **Symmetric powers and `B_h`-sets**: identification of `h • A` as the image of `A.sym h`
   under multiset summation, the stars-and-bars bound `#(h • A) ≤ (h + #A - 1).choose (#A - 1)`
   (recalling `Finset.card_nsmul_le_choose_add_sub_one` and
   `Finset.card_nsmul_le_choose_card_sub_one`), and equality characterization via
   `Set.IsAddSidonOfOrder (A : Set α) h 1`.
3. **Binomial union expansion**: expansion of `j • (A ∪ B)` and `j • insert c B` as finite
   unions over `Finset.range (j + 1)`.
4. **Tetrahedral numbers and hockey-stick sums**: `tetrahedral` ($f_3^j = \binom{j+2}{3}$) and
   summation identities for triangular numbers.

## Main declarations

* `Papers.arxiv_2507_08646.sumsetSizeRange`, `Papers.arxiv_2507_08646.sumsetSizeRange_def`,
  `Papers.arxiv_2507_08646.mem_sumsetSizeRange_iff`,
  `Papers.arxiv_2507_08646.card_nsmul_mem_sumsetSizeRange`,
  `Papers.arxiv_2507_08646.sumsetSizeRange_eq_sumsetSizeSet`:
  the set of cardinalities `#(h • A)` as `A` ranges over `k`-element finite subsets of `G`
  (`Finset.nsmulSumsetSizeSet`), together with its identification with `Finset.sumsetSizeSet` for
  positive `h : ℕ+`.
* `Papers.arxiv_2507_08646.isAffineEquiv_card_nsmul_mem_sumsetSizeRange`: rational affine
  equivalence preserves membership in `sumsetSizeRange ℤ`.
* `Papers.arxiv_2507_08646.image_sym_sum`, `Papers.arxiv_2507_08646.card_sym_eq_choose`,
  `Papers.arxiv_2507_08646.card_nsmul_le_choose`,
  `Papers.arxiv_2507_08646.card_nsmul_le_choose_sub_one`,
  `Papers.arxiv_2507_08646.card_nsmul_eq_choose_iff_isAddSidonOfOrder`,
  `Papers.arxiv_2507_08646.card_nsmul_eq_choose_of_isAddSidonOfOrder`: symmetric-power surjection
  onto `h • A`, stars-and-bars upper bound, and characterization of equality by additive
  $B_h[1]$ sets.
* `Papers.arxiv_2507_08646.nsmul_union_eq_biUnion`,
  `Papers.arxiv_2507_08646.nsmul_insert_singleton_eq_biUnion`: binomial union expansions for
  iterated pointwise sumsets.
* `Papers.arxiv_2507_08646.tetrahedral`, `Papers.arxiv_2507_08646.tetrahedral_def`,
  `Papers.arxiv_2507_08646.tetrahedral_zero`, `Papers.arxiv_2507_08646.tetrahedral_one`,
  `Papers.arxiv_2507_08646.tetrahedral_two`,
  `Papers.arxiv_2507_08646.sum_triangular_eq_tetrahedral`,
  `Papers.arxiv_2507_08646.sum_range_choose_two`,
  `Papers.arxiv_2507_08646.sum_range_sub_choose_two`: tetrahedral numbers and hockey-stick
  summation identities.

## Source correspondence

Corresponds to the introductory sumset size section (`\label{h-adic:basicIneq}`, Footnote 1) and
supporting binomial and tetrahedral preliminaries in
`Nathanson-Tetrahedral_differences.tex` (`arXiv:2507.08646`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_08646

open Finset
open scoped Pointwise

section SumsetSizeRange

/-- The set of cardinalities `#(h • A)` attained by `h`-fold pointwise sums of `k`-element finite
subsets `A` of an additive commutative monoid `G` (`Finset.nsmulSumsetSizeSet`). -/
noncomputable abbrev sumsetSizeRange (G : Type*) [AddCommMonoid G] (h k : ℕ) : Set ℕ :=
  Finset.nsmulSumsetSizeSet G h k

/-- Set-builder unfolding of `sumsetSizeRange`. -/
theorem sumsetSizeRange_def (G : Type*) [AddCommMonoid G] [DecidableEq G] (h k : ℕ) :
    sumsetSizeRange G h k = {m : ℕ | ∃ A : Finset G, #A = k ∧ #(h • A) = m} := by
  ext m
  exact Finset.mem_nsmulSumsetSizeSet_iff

/-- Membership characterization for `sumsetSizeRange`. -/
theorem mem_sumsetSizeRange_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] {h k m : ℕ} :
    m ∈ sumsetSizeRange G h k ↔ ∃ A : Finset G, #A = k ∧ #(h • A) = m :=
  Finset.mem_nsmulSumsetSizeSet_iff

/-- The cardinality of `h • A` lies in `sumsetSizeRange G h #A`. -/
theorem card_nsmul_mem_sumsetSizeRange {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (h : ℕ) (A : Finset G) : #(h • A) ∈ sumsetSizeRange G h #A :=
  Finset.card_nsmul_mem_sumsetSizeSet h A

/-- For positive `h : ℕ+`, the additive-monoid carrier `sumsetSizeRange G (h : ℕ) k`
(`Finset.nsmulSumsetSizeSet`) coincides with the additive-semigroup carrier
`Finset.sumsetSizeSet G h k`. -/
theorem sumsetSizeRange_eq_sumsetSizeSet (G : Type*) [AddCommMonoid G] [DecidableEq G]
    (h : ℕ+) (k : ℕ) :
    sumsetSizeRange G (h : ℕ) k = Finset.sumsetSizeSet G h k := by
  ext m
  simp only [Finset.mem_nsmulSumsetSizeSet_iff, Finset.mem_sumsetSizeSet_iff,
    Finset.pnatSumset_eq_nsmul]

/-- If `A` and `B` are rationally affinely equivalent integer finsets, then `#(h • A)` belongs to
`sumsetSizeRange ℤ h #B`. -/
theorem isAffineEquiv_card_nsmul_mem_sumsetSizeRange {A B : Finset ℤ}
    (hAB : PaperLib.Finset.IsAffineEquiv A B) (h : ℕ) :
    #(h • A) ∈ sumsetSizeRange ℤ h #B := by
  rw [hAB.card_nsmul_eq h]
  exact card_nsmul_mem_sumsetSizeRange h B

end SumsetSizeRange

section SymSum

/-- The `h`-fold pointwise sumset `h • A` equals the image of `A.sym h` under multiset
summation. -/
theorem image_sym_sum {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (A : Finset α) (h : ℕ) :
    (A.sym h).image (fun m : Sym α h ↦ (m : Multiset α).sum) = h • A := by
  induction h with
  | zero =>
    rw [sym_zero, zero_nsmul, image_singleton]
    rfl
  | succ h ih =>
    ext x
    rw [succ_nsmul, mem_add, mem_image]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨a, m', rfl⟩ := Sym.exists_eq_cons_of_succ m
      rw [mem_sym_iff] at hm
      have ha : a ∈ A := hm a (Sym.mem_cons_self a m')
      have hm' : m' ∈ A.sym h := mem_sym_iff.mpr fun b hb ↦ hm b (Sym.mem_cons_of_mem hb)
      have hsum : (m' : Multiset α).sum ∈ h • A := by
        rw [← ih]
        exact mem_image_of_mem _ hm'
      refine ⟨(m' : Multiset α).sum, hsum, a, ha, ?_⟩
      rw [Sym.coe_cons, Multiset.sum_cons, add_comm]
    · rintro ⟨y, hy, a, ha, rfl⟩
      rw [← ih, mem_image] at hy
      obtain ⟨m', hm', rfl⟩ := hy
      refine ⟨a ::ₛ m', mem_sym_iff.mpr fun b hb ↦ ?_, ?_⟩
      · rw [Sym.mem_cons] at hb
        exact hb.elim (fun hba ↦ hba ▸ ha) (mem_sym_iff.mp hm' b)
      · rw [Sym.coe_cons, Multiset.sum_cons, add_comm]

/-- The cardinality of the `h`-th symmetric power `A.sym h` equals `(#A + h - 1).choose h`. -/
theorem card_sym_eq_choose {α : Type*} [DecidableEq α] (A : Finset α) (h : ℕ) :
    #(A.sym h) = (#A + h - 1).choose h := by
  let g : ↥A ↪ α := Function.Embedding.subtype (· ∈ A)
  have hmap : (univ : Finset ↥A).map g = A := by
    ext x
    simp [g]
  calc #(A.sym h)
      = #(((univ : Finset ↥A).map g).sym h) := by rw [hmap]
    _ = #(((univ : Finset ↥A).sym h).map ⟨Sym.map g, Sym.map_injective g.injective h⟩) := by
        rw [sym_map]
    _ = #((univ : Finset ↥A).sym h) := card_map _
    _ = Fintype.card (Sym ↥A h) := by rw [sym_univ, card_univ]
    _ = (Fintype.card ↥A + h - 1).choose h := Sym.card_sym_eq_choose (α := ↥A) h
    _ = (#A + h - 1).choose h := by rw [Fintype.card_coe]

/-- Stars-and-bars upper bound on the cardinality of an `h`-fold pointwise sumset:
`#(h • A) ≤ (#A + h - 1).choose h`. -/
theorem card_nsmul_le_choose {α : Type*} [AddCommMonoid α] [DecidableEq α]
    (A : Finset α) (h : ℕ) : #(h • A) ≤ (#A + h - 1).choose h :=
  Finset.card_nsmul_le_choose_add_sub_one h A

/-- Stars-and-bars upper bound on the cardinality of an `h`-fold pointwise sumset of a nonempty
finite set: `#(h • A) ≤ (h + #A - 1).choose (#A - 1)` when `1 ≤ #A`. -/
theorem card_nsmul_le_choose_sub_one {α : Type*} [AddCommMonoid α] [DecidableEq α]
    {A : Finset α} {h : ℕ} (hA : 1 ≤ #A) :
    #(h • A) ≤ (h + #A - 1).choose (#A - 1) :=
  Finset.card_nsmul_le_choose_card_sub_one (Finset.card_pos.mp hA) h

/-- When `1 ≤ #A`, the `h`-fold pointwise sumset `h • A` attains the stars-and-bars upper bound
`(h + #A - 1).choose (#A - 1)` if and only if `(A : Set α)` is an additive $B_h[1]$ set. -/
theorem card_nsmul_eq_choose_iff_isAddSidonOfOrder
    {α : Type*} [AddCommMonoid α] [DecidableEq α] {A : Finset α} {h : ℕ} (hA : 1 ≤ #A) :
    #(h • A) = (h + #A - 1).choose (#A - 1) ↔ Set.IsAddSidonOfOrder (A : Set α) h 1 := by
  let f : Sym α h → α := fun m ↦ (m : Multiset α).sum
  have hle : h ≤ #A + h - 1 := by omega
  have hsub : #A + h - 1 - h = #A - 1 := by omega
  have hchoose : (h + #A - 1).choose (#A - 1) = #(A.sym h) := by
    rw [card_sym_eq_choose, ← Nat.choose_symm hle, hsub, add_comm #A h]
  rw [← image_sym_sum A h, hchoose, card_image_iff,
    Set.isAddSidonOfOrder_coe_iff_card_filter_le]
  change (A.sym h : Set (Sym α h)).InjOn f ↔
    ∀ p ∈ (A.sym h).image f, ((A.sym h).filter fun m ↦ f m = p).card ≤ 1
  refine ⟨fun hinj p _ ↦ ?_, fun hcard m₁ hm₁ m₂ hm₂ hsum ↦ ?_⟩
  · refine card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    rw [mem_filter] at hm₁ hm₂
    exact hinj hm₁.1 hm₂.1 (hm₁.2.trans hm₂.2.symm)
  · have hm₁' : m₁ ∈ A.sym h := mem_coe.mp hm₁
    have hm₂' : m₂ ∈ A.sym h := mem_coe.mp hm₂
    have hp : f m₁ ∈ (A.sym h).image f := mem_image_of_mem f hm₁'
    exact card_le_one.mp (hcard (f m₁) hp) _ (mem_filter.mpr ⟨hm₁', rfl⟩)
      _ (mem_filter.mpr ⟨hm₂', hsum.symm⟩)

/-- When `1 ≤ #A` and `(A : Set α)` is an additive $B_h[1]$ set, the `h`-fold pointwise sumset
`h • A` has cardinality `(h + #A - 1).choose (#A - 1)`. -/
theorem card_nsmul_eq_choose_of_isAddSidonOfOrder
    {α : Type*} [AddCommMonoid α] [DecidableEq α] {A : Finset α} {h : ℕ} (hA : 1 ≤ #A)
    (hSidon : Set.IsAddSidonOfOrder (A : Set α) h 1) :
    #(h • A) = (h + #A - 1).choose (#A - 1) :=
  (card_nsmul_eq_choose_iff_isAddSidonOfOrder hA).mpr hSidon

end SymSum

section BinomialUnion

/-- Binomial union expansion for the `j`-fold pointwise sumset of `A ∪ B`. -/
theorem nsmul_union_eq_biUnion {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (j : ℕ) (A B : Finset G) :
    j • (A ∪ B) = (Finset.range (j + 1)).biUnion fun k ↦ (j - k) • A + k • B := by
  induction j with
  | zero =>
    ext x
    simp [Finset.mem_zero]
  | succ j ih =>
    ext x
    rw [succ_nsmul, mem_add, mem_biUnion]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [ih, mem_biUnion] at hy
      obtain ⟨k, hk, hyk⟩ := hy
      rw [mem_range] at hk
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hyk
      rcases mem_union.mp hz with hzA | hzB
      · refine ⟨k, mem_range.mpr (by omega), ?_⟩
        have hsub : j + 1 - k = j - k + 1 := by omega
        rw [hsub, succ_nsmul]
        exact mem_add.mpr ⟨u + z, add_mem_add hu hzA, v, hv, add_right_comm u z v⟩
      · refine ⟨k + 1, mem_range.mpr (by omega), ?_⟩
        have hsub : j + 1 - (k + 1) = j - k := Nat.succ_sub_succ j k
        rw [hsub, succ_nsmul]
        exact mem_add.mpr ⟨u, hu, v + z, add_mem_add hv hzB, (add_assoc u v z).symm⟩
    · rintro ⟨k, hk, hxk⟩
      rw [mem_range] at hk
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hxk
      cases k with
      | zero =>
        rw [zero_nsmul, mem_zero] at hv
        subst hv
        rw [Nat.sub_zero, succ_nsmul] at hu
        obtain ⟨y, hy, a, ha, rfl⟩ := mem_add.mp hu
        have hyu : y ∈ j • (A ∪ B) := by
          rw [ih, mem_biUnion]
          refine ⟨0, mem_range.mpr (Nat.zero_lt_succ j), ?_⟩
          rw [Nat.sub_zero, zero_nsmul]
          exact mem_add.mpr ⟨y, hy, 0, mem_zero.mpr rfl, add_zero y⟩
        exact ⟨y, hyu, a, mem_union_left B ha, (add_zero (y + a)).symm⟩
      | succ k' =>
        rw [Nat.succ_sub_succ] at hu
        rw [succ_nsmul] at hv
        obtain ⟨v', hv', b, hb, rfl⟩ := mem_add.mp hv
        have huv' : u + v' ∈ j • (A ∪ B) := by
          rw [ih, mem_biUnion]
          exact ⟨k', mem_range.mpr (by omega), add_mem_add hu hv'⟩
        exact ⟨u + v', huv', b, mem_union_right A hb, add_assoc u v' b⟩

/-- Binomial union expansion for the `j`-fold pointwise sumset of `insert c B`. -/
theorem nsmul_insert_singleton_eq_biUnion {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (j : ℕ) (c : G) (B : Finset G) :
    j • insert c B = (Finset.range (j + 1)).biUnion fun i ↦ (j - i) • B + {i • c} := by
  have hins : insert c B = B ∪ {c} := by
    ext x
    simp only [mem_insert, mem_union, mem_singleton]
    tauto
  rw [hins, nsmul_union_eq_biUnion]
  refine biUnion_congr rfl fun i _ ↦ ?_
  rw [nsmul_singleton]

end BinomialUnion

section Tetrahedral

/-- The `j`-th tetrahedral number `f_3^j = (j + 2).choose 3`. -/
def tetrahedral (j : ℕ) : ℕ :=
  (j + 2).choose 3

/-- Definitional equality unfolding `tetrahedral`. -/
theorem tetrahedral_def (j : ℕ) : tetrahedral j = (j + 2).choose 3 :=
  rfl

/-- The `0`-th tetrahedral number equals `0`. -/
@[simp]
theorem tetrahedral_zero : tetrahedral 0 = 0 :=
  rfl

/-- The `1`-st tetrahedral number equals `1`. -/
@[simp]
theorem tetrahedral_one : tetrahedral 1 = 1 :=
  rfl

/-- The `2`-nd tetrahedral number equals `4`. -/
@[simp]
theorem tetrahedral_two : tetrahedral 2 = 4 :=
  rfl

/-- The `j`-th tetrahedral number equals the sum of the first `j` triangular numbers
`∑ r ∈ Finset.Icc 1 j, (r + 1).choose 2`. -/
theorem sum_triangular_eq_tetrahedral (j : ℕ) :
    ∑ r ∈ Finset.Icc 1 j, (r + 1).choose 2 = tetrahedral j := by
  rw [tetrahedral_def, ← Nat.sum_Icc_choose (j + 1) 2]
  refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    omega
  · intro r₁ _ r₂ _ h
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨m - 1, Finset.mem_Icc.mpr (by omega), by omega⟩

/-- Hockey-stick identity on `Finset.range n`:
`∑ i ∈ Finset.range n, (i + 2).choose 2 = (n + 2).choose 3`. -/
theorem sum_range_choose_two (n : ℕ) :
    ∑ i ∈ Finset.range n, (i + 2).choose 2 = (n + 2).choose 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ (n + 2) 2]

/-- Reflected hockey-stick identity on `Finset.range (n + 1)`:
`∑ i ∈ Finset.range (n + 1), (n - i + 2).choose 2 = (n + 3).choose 3`. -/
theorem sum_range_sub_choose_two (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n - i + 2).choose 2 = (n + 3).choose 3 := by
  have hrefl := Finset.sum_range_reflect (fun i ↦ (i + 2).choose 2) (n + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  rw [hrefl, sum_range_choose_two]

end Tetrahedral

end Papers.arxiv_2507_08646

end
