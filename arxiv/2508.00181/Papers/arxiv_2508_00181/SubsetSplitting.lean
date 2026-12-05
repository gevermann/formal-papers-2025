module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Flores, Elisenda Molina, Juan
   Tejada, "Measuring leadership and productivity in an organisational structure",
   arXiv:2508.00181, https://arxiv.org/abs/2508.00181v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.SpanningOutForest

import Mathlib.Algebra.BigOperators.Field

/-!
# Subset Parent-Choice Splitting for Maximal Spanning Out-Forests

This module develops subset-based parent-choice decompositions for
`Digraph.maximalSpanningOutForestFinset` over any subset `S ⊆ D.nonSourceFinset`:

- `ParentChoiceFinOn` and `ParentChoiceFinOff`: dependent parent choices on `S` and on
  `D.nonSourceFinset \ S`.
- `ofParentChoiceFinPair`: realization of a pair `(f, g)` as a maximal spanning out-forest of `D`,
  with adjacency, spanning-subdigraph, and out-forest API lemmas.
- `maximalOutForestFinsetEquivProdSubset`: canonical bijection
  `D.maximalSpanningOutForestFinset ≃ ParentChoiceFinOn D S × ParentChoiceFinOff D S`.
- `sum_maximalSpanningOutForestFinset_split_subset` and
  `avg_maximalSpanningOutForestFinset_split_subset`: sum and uniform-average splitting identities
  isolating parent choices inside `S` from those outside `S`.

## Main declarations

- `Papers.arxiv_2508_00181.ParentChoiceFinOn`,
  `Papers.arxiv_2508_00181.ParentChoiceFinOff`,
  `Papers.arxiv_2508_00181.ofParentChoiceFinPair`,
  `Papers.arxiv_2508_00181.ofParentChoiceFinPair_adj_of_mem`,
  `Papers.arxiv_2508_00181.ofParentChoiceFinPair_adj_of_notMem`,
  `Papers.arxiv_2508_00181.ofParentChoiceFinPair_le`,
  `Papers.arxiv_2508_00181.isOutForest_ofParentChoiceFinPair`,
  `Papers.arxiv_2508_00181.isMaximalSpanningOutForest_ofParentChoiceFinPair`,
  `Papers.arxiv_2508_00181.nonempty_parentChoiceFinOn`,
  `Papers.arxiv_2508_00181.card_parentChoiceFinOn_pos`,
  `Papers.arxiv_2508_00181.card_parentChoiceFinOn`,
  `Papers.arxiv_2508_00181.nonempty_parentChoiceFinOff`,
  `Papers.arxiv_2508_00181.card_parentChoiceFinOff_pos`,
  `Papers.arxiv_2508_00181.card_parentChoiceFinOff`,
  `Papers.arxiv_2508_00181.maximalOutForestFinsetEquivProdSubset`,
  `Papers.arxiv_2508_00181.sum_maximalSpanningOutForestFinset_split_subset`,
  `Papers.arxiv_2508_00181.avg_maximalSpanningOutForestFinset_split_subset`

## Source correspondence

- `Productivity.tex` (`arXiv:2508.00181`):
  - Subset parent-choice decompositions for local-digraph invariance:
    `ParentChoiceFinOn`, `ParentChoiceFinOff`, `ofParentChoiceFinPair`,
    `maximalOutForestFinsetEquivProdSubset`, `sum_maximalSpanningOutForestFinset_split_subset`,
    `avg_maximalSpanningOutForestFinset_split_subset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation

section SubsetSplit

private lemma nonempty_inNeighborsFinset_of_mem_nonSourceFinset' {N : Type*} [Fintype N]
    {D : Digraph N} {v : N} (hv : v ∈ D.nonSourceFinset) :
    Nonempty (D.inNeighborsFinset v) := by
  have hv_ns : ¬ D.IsSource v := mem_nonSourceFinset.mp hv
  have hex : ∃ u : N, D.Adj u v := by
    by_contra hnone
    push Not at hnone
    exact hv_ns hnone
  exact ⟨⟨hex.choose, mem_inNeighborsFinset.mpr hex.choose_spec⟩⟩

/-- Dependent parent choice on a vertex subset `S`. -/
abbrev ParentChoiceFinOn {N : Type*} [Fintype N] (D : Digraph N) (S : Finset N) :=
  ∀ v : S, D.inNeighborsFinset v.1

/-- Dependent parent choice on all non-source vertices of `D` outside `S`. -/
abbrev ParentChoiceFinOff {N : Type*} [Fintype N] [DecidableEq N]
    (D : Digraph N) (S : Finset N) :=
  ∀ v : ↥(D.nonSourceFinset \ S), D.inNeighborsFinset v.1

/-- The partial subdigraph of `D` realized by a pair `(f, g)` of parent choices on `S` and on
`D.nonSourceFinset \ S`. -/
noncomputable def ofParentChoiceFinPair {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {S : Finset N} (f : ParentChoiceFinOn D S)
    (g : ParentChoiceFinOff D S) : Digraph N where
  Adj u v :=
    (∃ hv : v ∈ S, (f ⟨v, hv⟩).1 = u) ∨
      (∃ hv : v ∈ D.nonSourceFinset \ S, (g ⟨v, hv⟩).1 = u)

/-- Definitional unfolding of `ofParentChoiceFinPair`. -/
lemma ofParentChoiceFinPair_def {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {S : Finset N} (f : ParentChoiceFinOn D S)
    (g : ParentChoiceFinOff D S) :
    ofParentChoiceFinPair f g =
      ⟨fun u v ↦
        (∃ hv : v ∈ S, (f ⟨v, hv⟩).1 = u) ∨
          (∃ hv : v ∈ D.nonSourceFinset \ S, (g ⟨v, hv⟩).1 = u)⟩ :=
  rfl

@[simp, grind =] theorem ofParentChoiceFinPair_adj {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {S : Finset N} (f : ParentChoiceFinOn D S)
    (g : ParentChoiceFinOff D S) (u v : N) :
    (ofParentChoiceFinPair f g).Adj u v ↔
      (∃ hv : v ∈ S, (f ⟨v, hv⟩).1 = u) ∨
        (∃ hv : v ∈ D.nonSourceFinset \ S, (g ⟨v, hv⟩).1 = u) :=
  .rfl

/-- Adjacency into `v ∈ S` in `ofParentChoiceFinPair f g` selects `(f ⟨v, hv⟩).1`. -/
theorem ofParentChoiceFinPair_adj_of_mem {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {S : Finset N} (f : ParentChoiceFinOn D S)
    (g : ParentChoiceFinOff D S) {u v : N} (hv : v ∈ S) :
    (ofParentChoiceFinPair f g).Adj u v ↔ (f ⟨v, hv⟩).1 = u := by
  rw [ofParentChoiceFinPair_adj]
  constructor
  · rintro (⟨hv', rfl⟩ | ⟨hv_diff, _⟩)
    · rfl
    · exact absurd hv (Finset.mem_sdiff.mp hv_diff).2
  · intro hu
    exact .inl ⟨hv, hu⟩

/-- Adjacency into `v ∈ D.nonSourceFinset \ S` in `ofParentChoiceFinPair f g` selects
`(g ⟨v, hv⟩).1`. -/
theorem ofParentChoiceFinPair_adj_of_notMem {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {S : Finset N} (f : ParentChoiceFinOn D S)
    (g : ParentChoiceFinOff D S) {u v : N} (hv : v ∈ D.nonSourceFinset \ S) :
    (ofParentChoiceFinPair f g).Adj u v ↔ (g ⟨v, hv⟩).1 = u := by
  rw [ofParentChoiceFinPair_adj]
  constructor
  · rintro (⟨hvS, _⟩ | ⟨hv', rfl⟩)
    · exact absurd hvS (Finset.mem_sdiff.mp hv).2
    · rfl
  · intro hu
    exact .inr ⟨hv, hu⟩

/-- Every `ofParentChoiceFinPair f g` is a spanning subdigraph of `D`. -/
theorem ofParentChoiceFinPair_le {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {S : Finset N} (f : ParentChoiceFinOn D S)
    (g : ParentChoiceFinOff D S) :
    ofParentChoiceFinPair f g ≤ D := by
  intro u v huv
  rcases (ofParentChoiceFinPair_adj f g u v).mp huv with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
  · exact mem_inNeighborsFinset.mp (f ⟨v, hv⟩).2
  · exact mem_inNeighborsFinset.mp (g ⟨v, hv⟩).2

/-- On an acyclic digraph `D`, every `ofParentChoiceFinPair f g` is an out-forest. -/
theorem isOutForest_ofParentChoiceFinPair {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) {S : Finset N} (f : ParentChoiceFinOn D S)
    (g : ParentChoiceFinOff D S) :
    (ofParentChoiceFinPair f g).IsOutForest := by
  rw [isOutForest_iff]
  refine ⟨hD.anti (ofParentChoiceFinPair_le f g), fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  rcases (ofParentChoiceFinPair_adj f g u₁ v).mp h₁ with ⟨hv₁, rfl⟩ | ⟨hv₁, rfl⟩ <;>
    rcases (ofParentChoiceFinPair_adj f g u₂ v).mp h₂ with ⟨hv₂, rfl⟩ | ⟨hv₂, rfl⟩
  · rfl
  · exact absurd hv₁ (Finset.mem_sdiff.mp hv₂).2
  · exact absurd hv₂ (Finset.mem_sdiff.mp hv₁).2
  · rfl

/-- On an acyclic digraph `D`, `ofParentChoiceFinPair f g` is a maximal spanning out-forest of
`D`. -/
theorem isMaximalSpanningOutForest_ofParentChoiceFinPair {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) {S : Finset N} (f : ParentChoiceFinOn D S)
    (g : ParentChoiceFinOff D S) :
    D.IsMaximalSpanningOutForest (ofParentChoiceFinPair f g) := by
  rw [hD.isMaximalSpanningOutForest_iff]
  refine ⟨ofParentChoiceFinPair_le f g, isOutForest_ofParentChoiceFinPair hD f g,
    fun v hv hs ↦ ?_⟩
  by_cases hvS : v ∈ S
  · exact hs (f ⟨v, hvS⟩).1 ((ofParentChoiceFinPair_adj_of_mem f g hvS).mpr rfl)
  · have hv_diff : v ∈ D.nonSourceFinset \ S :=
      Finset.mem_sdiff.mpr ⟨mem_nonSourceFinset.mpr hv, hvS⟩
    exact hs (g ⟨v, hv_diff⟩).1 ((ofParentChoiceFinPair_adj_of_notMem f g hv_diff).mpr rfl)

/-- Every subset `S ⊆ D.nonSourceFinset` admits at least one parent choice `ParentChoiceFinOn D S`.
-/
theorem nonempty_parentChoiceFinOn {N : Type*} [Fintype N] {D : Digraph N} {S : Finset N}
    (hS : S ⊆ D.nonSourceFinset) :
    Nonempty (ParentChoiceFinOn D S) :=
  ⟨fun v ↦ Classical.choice (nonempty_inNeighborsFinset_of_mem_nonSourceFinset' (hS v.2))⟩

/-- The cardinality of `ParentChoiceFinOn D S` is positive when `S ⊆ D.nonSourceFinset`. -/
theorem card_parentChoiceFinOn_pos {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {S : Finset N} (hS : S ⊆ D.nonSourceFinset) :
    0 < Fintype.card (ParentChoiceFinOn D S) :=
  @Fintype.card_pos (ParentChoiceFinOn D S) _ (nonempty_parentChoiceFinOn hS)

/-- The cardinality of `ParentChoiceFinOn D S` equals `∏ v ∈ S, D.inDegree v`. -/
theorem card_parentChoiceFinOn {N : Type*} [Fintype N] [DecidableEq N]
    (D : Digraph N) (S : Finset N) :
    Fintype.card (ParentChoiceFinOn D S) = ∏ v ∈ S, D.inDegree v := by
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_coe, card_inNeighborsFinset]
  exact Finset.prod_coe_sort S D.inDegree

/-- Every digraph on a finite vertex type admits at least one parent choice on
`D.nonSourceFinset \ S`. -/
theorem nonempty_parentChoiceFinOff {N : Type*} [Fintype N] [DecidableEq N]
    (D : Digraph N) (S : Finset N) :
    Nonempty (ParentChoiceFinOff D S) :=
  ⟨fun v ↦ Classical.choice
    (nonempty_inNeighborsFinset_of_mem_nonSourceFinset' (Finset.mem_sdiff.mp v.2).1)⟩

/-- The cardinality of `ParentChoiceFinOff D S` is always positive. -/
theorem card_parentChoiceFinOff_pos {N : Type*} [Fintype N] [DecidableEq N]
    (D : Digraph N) (S : Finset N) :
    0 < Fintype.card (ParentChoiceFinOff D S) :=
  @Fintype.card_pos (ParentChoiceFinOff D S) _ (nonempty_parentChoiceFinOff D S)

/-- The cardinality of `ParentChoiceFinOff D S` equals `∏ v ∈ D.nonSourceFinset \ S, D.inDegree v`.
-/
theorem card_parentChoiceFinOff {N : Type*} [Fintype N] [DecidableEq N]
    (D : Digraph N) (S : Finset N) :
    Fintype.card (ParentChoiceFinOff D S) = ∏ v ∈ D.nonSourceFinset \ S, D.inDegree v := by
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_coe, card_inNeighborsFinset]
  exact Finset.prod_coe_sort (D.nonSourceFinset \ S) D.inDegree

/-- Canonical splitting bijection decomposing `D.maximalSpanningOutForestFinset` into parent
choices on `S` and on `D.nonSourceFinset \ S`. -/
noncomputable def maximalOutForestFinsetEquivProdSubset {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) {S : Finset N} (hS : S ⊆ D.nonSourceFinset) :
    D.maximalSpanningOutForestFinset ≃ ParentChoiceFinOn D S × ParentChoiceFinOff D S :=
  hD.maximalOutForestFinsetEquivPi.trans
    { toFun := fun h ↦
        (fun v ↦ h ⟨v.1, hS v.2⟩, fun v ↦ h ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩)
      invFun := fun fg v ↦
        if hv : v.1 ∈ S then fg.1 ⟨v.1, hv⟩
        else fg.2 ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩
      left_inv := fun h ↦ by
        funext v
        by_cases hv : v.1 ∈ S <;> simp [hv]
      right_inv := fun fg ↦ by
        refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
        · simp [v.2]
        · have hnv : v.1 ∉ S := (Finset.mem_sdiff.mp v.2).2
          simp [hnv] }

@[simp] theorem maximalOutForestFinsetEquivProdSubset_symm_val {N : Type*} [Fintype N]
    [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) {S : Finset N}
    (hS : S ⊆ D.nonSourceFinset) (f : ParentChoiceFinOn D S)
    (g : ParentChoiceFinOff D S) :
    ((maximalOutForestFinsetEquivProdSubset hD hS).symm (f, g)).1 =
      ofParentChoiceFinPair f g := by
  change (hD.maximalOutForestFinsetEquivPi.symm fun v ↦
    if hv : v.1 ∈ S then f ⟨v.1, hv⟩
    else g ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).1 = _
  rw [hD.maximalOutForestFinsetEquivPi_symm_val]
  ext u v
  rw [ofParentChoice_adj, ofParentChoiceFinPair_adj]
  constructor
  · rintro ⟨hv, hu⟩
    rw [parentChoiceEquivPi_symm_apply] at hu
    by_cases hvS : v ∈ S
    · refine .inl ⟨hvS, ?_⟩
      simpa [hvS] using hu
    · have hv_diff : v ∈ D.nonSourceFinset \ S :=
        Finset.mem_sdiff.mpr ⟨mem_nonSourceFinset.mpr hv, hvS⟩
      refine .inr ⟨hv_diff, ?_⟩
      simpa [hvS] using hu
  · rintro (⟨hvS, rfl⟩ | ⟨hv_diff, rfl⟩)
    · have hv : ¬ D.IsSource v := mem_nonSourceFinset.mp (hS hvS)
      refine ⟨hv, ?_⟩
      rw [parentChoiceEquivPi_symm_apply]
      simp [hvS]
    · have hv : ¬ D.IsSource v := mem_nonSourceFinset.mp (Finset.mem_sdiff.mp hv_diff).1
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hv_diff).2
      refine ⟨hv, ?_⟩
      rw [parentChoiceEquivPi_symm_apply]
      simp [hvS]

/-- Splitting a sum over `D.maximalSpanningOutForestFinset` into parent choices on `S` and on
`D.nonSourceFinset \ S`. -/
theorem sum_maximalSpanningOutForestFinset_split_subset {N : Type*} [Fintype N] [DecidableEq N]
    {β : Type*} [AddCommMonoid β] {D : Digraph N} (hD : D.IsAcyclic) {S : Finset N}
    (hS : S ⊆ D.nonSourceFinset) (φ : Digraph N → β) :
    ∑ F ∈ D.maximalSpanningOutForestFinset, φ F =
      ∑ f : ParentChoiceFinOn D S, ∑ g : ParentChoiceFinOff D S,
        φ (ofParentChoiceFinPair f g) := by
  rw [← Finset.sum_coe_sort D.maximalSpanningOutForestFinset φ]
  have heq := Fintype.sum_equiv (maximalOutForestFinsetEquivProdSubset hD hS) (fun F ↦ φ F.1)
    (fun fg ↦ φ (ofParentChoiceFinPair fg.1 fg.2)) fun F ↦ by
      have hleft : ((maximalOutForestFinsetEquivProdSubset hD hS).symm
          ((maximalOutForestFinsetEquivProdSubset hD hS F).1,
            (maximalOutForestFinsetEquivProdSubset hD hS F).2)).1 = F.1 :=
        congrArg Subtype.val ((maximalOutForestFinsetEquivProdSubset hD hS).left_inv F)
      rw [← hleft, maximalOutForestFinsetEquivProdSubset_symm_val]
  rw [heq, Fintype.sum_prod_type]

/-- Exact average formula over `D.maximalSpanningOutForestFinset` split across parent choices on
`S` and on `D.nonSourceFinset \ S`. -/
theorem avg_maximalSpanningOutForestFinset_split_subset {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) {S : Finset N} (hS : S ⊆ D.nonSourceFinset)
    (φ : Digraph N → ℝ) :
    (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset, φ F =
      (Fintype.card (ParentChoiceFinOn D S) : ℝ)⁻¹ *
        ∑ f : ParentChoiceFinOn D S,
          (Fintype.card (ParentChoiceFinOff D S) : ℝ)⁻¹ *
            ∑ g : ParentChoiceFinOff D S, φ (ofParentChoiceFinPair f g) := by
  have hcard : D.maximalSpanningOutForestFinset.card =
      Fintype.card (ParentChoiceFinOn D S) * Fintype.card (ParentChoiceFinOff D S) := by
    rw [← Fintype.card_coe D.maximalSpanningOutForestFinset,
      Fintype.card_congr (maximalOutForestFinsetEquivProdSubset hD hS), Fintype.card_prod]
  rw [hcard, sum_maximalSpanningOutForestFinset_split_subset hD hS φ,
    Nat.cast_mul, mul_inv_rev, mul_comm (Fintype.card (ParentChoiceFinOff D S) : ℝ)⁻¹,
    mul_assoc]
  congr 1
  rw [Finset.mul_sum]

end SubsetSplit

end Papers.arxiv_2508_00181
