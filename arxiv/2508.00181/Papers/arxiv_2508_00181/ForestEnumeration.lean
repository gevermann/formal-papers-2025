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
# Maximal Spanning Out-Forest Enumeration and Single-Vertex Parent-Choice Splitting

This module develops finite enumeration formulas and single-vertex parent-choice decompositions for
the finset `Digraph.maximalSpanningOutForestFinset` of maximal spanning out-forests of a finite
acyclic digraph `D`:

1. **Product enumeration formula and arc-deletion counts**:
   `card_maximalSpanningOutForestFinset_eq_prod` ($|\mathcal{F}^\Gamma| =
   \prod_{v \notin \mathrm{So}(\Gamma)} \delta^-_\Gamma(v)$), positivity
   `card_maximalSpanningOutForestFinset_pos`, and arc-deletion cardinality formulas
   `card_maximalSpanningOutForestFinset_deleteArc_of_inDegree_eq_one`,
   `card_maximalSpanningOutForestFinset_deleteArc_of_two_le_inDegree`, and
   `card_maximalSpanningOutForestFinset_deleteArc_mul`.
2. **Single-vertex parent-choice splitting at `j₀`**:
   `ParentChoiceFinRest` (parent choices on `D.nonSourceFinset.erase j₀`), realization
   `ofParentChoiceFinRest`, equivalence `maximalOutForestFinsetEquivProd`, sum splitting
   `sum_maximalSpanningOutForestFinset_split_at`, and exact fiber-average identities comparing `D`
   with `D.deleteArc i₀ j₀` in both the unique-parent (`D.inDegree j₀ = 1`) and competing-parent
   (`2 ≤ D.inDegree j₀`) regimes.

## Main declarations

- `Papers.arxiv_2508_00181.card_maximalSpanningOutForestFinset_eq_prod`,
  `Papers.arxiv_2508_00181.card_maximalSpanningOutForestFinset_pos`,
  `Papers.arxiv_2508_00181.card_maximalSpanningOutForestFinset_deleteArc_of_inDegree_eq_one`,
  `Papers.arxiv_2508_00181.card_maximalSpanningOutForestFinset_deleteArc_of_two_le_inDegree`,
  `Papers.arxiv_2508_00181.card_maximalSpanningOutForestFinset_deleteArc_mul`
- `Papers.arxiv_2508_00181.ParentChoiceFinRest`,
  `Papers.arxiv_2508_00181.ofParentChoiceFinRest`,
  `Papers.arxiv_2508_00181.ofParentChoiceFinRest_le`,
  `Papers.arxiv_2508_00181.isOutForest_ofParentChoiceFinRest`,
  `Papers.arxiv_2508_00181.isSource_ofParentChoiceFinRest_self`,
  `Papers.arxiv_2508_00181.ofParentChoiceFinRest_sup_singleton_isOutForest`,
  `Papers.arxiv_2508_00181.ofParentChoiceFinRest_sup_singleton_isMaximalSpanningOutForest`,
  `Papers.arxiv_2508_00181.maximalOutForestFinsetEquivProd`,
  `Papers.arxiv_2508_00181.sum_maximalSpanningOutForestFinset_split_at`,
  `Papers.arxiv_2508_00181.nonempty_parentChoiceFinRest`,
  `Papers.arxiv_2508_00181.card_parentChoiceFinRest_pos`,
  `Papers.arxiv_2508_00181.avg_maximalSpanningOutForestFinset_split_at`,
  `Papers.arxiv_2508_00181.avg_maximalSpanningOutForestFinset_of_inDegree_eq_one`,
  `Papers.arxiv_2508_00181.avg_maximalSpanningOutForestFinset_deleteArc_of_inDegree_eq_one`,
  `Papers.arxiv_2508_00181.avg_maximalSpanningOutForestFinset_deleteArc_split_at`

## Source correspondence

- `Productivity.tex` (`arXiv:2508.00181`):
  - Eq. `(2)` (`\label{cardinal-max-forests}`, L688):
    `card_maximalSpanningOutForestFinset_eq_prod`,
    `card_maximalSpanningOutForestFinset_pos`,
    `card_maximalSpanningOutForestFinset_deleteArc_of_inDegree_eq_one`,
    `card_maximalSpanningOutForestFinset_deleteArc_of_two_le_inDegree`,
    `card_maximalSpanningOutForestFinset_deleteArc_mul`.
  - Fiber parent-choice decompositions for maximal spanning out-forests under arc deletion:
    `ParentChoiceFinRest`,
    `ofParentChoiceFinRest`, `maximalOutForestFinsetEquivProd`,
    `sum_maximalSpanningOutForestFinset_split_at`, `avg_maximalSpanningOutForestFinset_split_at`,
    `avg_maximalSpanningOutForestFinset_of_inDegree_eq_one`,
    `avg_maximalSpanningOutForestFinset_deleteArc_of_inDegree_eq_one`,
    `avg_maximalSpanningOutForestFinset_deleteArc_split_at`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation

section SharedHelpers

private lemma mem_nonSourceFinset_of_adj {N : Type*} [Fintype N] {D : Digraph N}
    {u v : N} (huv : D.Adj u v) : v ∈ D.nonSourceFinset :=
  mem_nonSourceFinset.mpr fun hs ↦ hs u huv

private lemma nonempty_inNeighborsFinset_of_mem_nonSourceFinset {N : Type*} [Fintype N]
    {D : Digraph N} {v : N} (hv : v ∈ D.nonSourceFinset) :
    Nonempty (D.inNeighborsFinset v) := by
  have hv_ns : ¬ D.IsSource v := mem_nonSourceFinset.mp hv
  have hex : ∃ u : N, D.Adj u v := by
    by_contra hnone
    push Not at hnone
    exact hv_ns hnone
  exact ⟨⟨hex.choose, mem_inNeighborsFinset.mpr hex.choose_spec⟩⟩

end SharedHelpers

section CardinalityAndDeleteArc

private lemma nonSourceFinset_deleteArc_of_inDegree_eq_one {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {i₀ j₀ : N} (hadj : D.Adj i₀ j₀) (hdeg : D.inDegree j₀ = 1) :
    (D.deleteArc i₀ j₀).nonSourceFinset = D.nonSourceFinset.erase j₀ := by
  have hdel_deg : (D.deleteArc i₀ j₀).inDegree j₀ = 0 := by
    have hadd := inDegree_deleteArc_self_add_one hadj
    omega
  have hj₀_src : (D.deleteArc i₀ j₀).IsSource j₀ :=
    isSource_iff_inDegree_eq_zero.mpr hdel_deg
  ext v
  simp only [mem_nonSourceFinset, Finset.mem_erase]
  by_cases hv : v = j₀
  · subst hv
    simp [hj₀_src]
  · simp [hv, isSource_deleteArc_iff_of_ne hv]

private lemma nonSourceFinset_deleteArc_of_two_le_inDegree {N : Type*} [Fintype N]
    {D : Digraph N} {i₀ j₀ : N} (hadj : D.Adj i₀ j₀) (hdeg : 2 ≤ D.inDegree j₀) :
    (D.deleteArc i₀ j₀).nonSourceFinset = D.nonSourceFinset := by
  have hdel_pos : (D.deleteArc i₀ j₀).inDegree j₀ ≠ 0 := by
    have hadd := inDegree_deleteArc_self_add_one hadj
    omega
  have hj₀_ns : ¬ (D.deleteArc i₀ j₀).IsSource j₀ := by
    rwa [isSource_iff_inDegree_eq_zero]
  ext v
  simp only [mem_nonSourceFinset]
  by_cases hv : v = j₀
  · subst hv
    exact ⟨fun _ hs ↦ hs i₀ hadj, fun _ ↦ hj₀_ns⟩
  · simp [isSource_deleteArc_iff_of_ne hv]

/-- **Enumeration of maximal spanning out-forests**: on a finite acyclic digraph `D`, the number
of maximal spanning out-forests equals the product of the indegrees of all non-source vertices. -/
theorem card_maximalSpanningOutForestFinset_eq_prod {N : Type*} [Fintype N]
    {D : Digraph N} (hD : D.IsAcyclic) :
    D.maximalSpanningOutForestFinset.card = ∏ v ∈ D.nonSourceFinset, D.inDegree v :=
  hD.card_maximalSpanningOutForestFinset

/-- Every finite acyclic digraph has a positive number of maximal spanning out-forests. -/
theorem card_maximalSpanningOutForestFinset_pos {N : Type*} [Finite N]
    {D : Digraph N} (hD : D.IsAcyclic) :
    0 < D.maximalSpanningOutForestFinset.card :=
  hD.nonempty_maximalSpanningOutForestFinset.card_pos

/-- Deleting an arc `(i₀, j₀)` whose head `j₀` has indegree `1` leaves the number of maximal
spanning out-forests unchanged. -/
theorem card_maximalSpanningOutForestFinset_deleteArc_of_inDegree_eq_one {N : Type*} [Fintype N]
    {D : Digraph N} (hD : D.IsAcyclic) {i₀ j₀ : N} (hadj : D.Adj i₀ j₀)
    (hdeg : D.inDegree j₀ = 1) :
    (D.deleteArc i₀ j₀).maximalSpanningOutForestFinset.card =
      D.maximalSpanningOutForestFinset.card := by
  classical
  have hdel_acyc : (D.deleteArc i₀ j₀).IsAcyclic := hD.anti (D.deleteArc_le i₀ j₀)
  rw [card_maximalSpanningOutForestFinset_eq_prod hdel_acyc,
    card_maximalSpanningOutForestFinset_eq_prod hD,
    nonSourceFinset_deleteArc_of_inDegree_eq_one hadj hdeg]
  have hprod_eq : ∏ v ∈ D.nonSourceFinset.erase j₀, (D.deleteArc i₀ j₀).inDegree v =
      ∏ v ∈ D.nonSourceFinset.erase j₀, D.inDegree v := by
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    exact inDegree_deleteArc_of_ne (Finset.ne_of_mem_erase hv)
  rw [hprod_eq, ← Finset.mul_prod_erase D.nonSourceFinset D.inDegree
    (mem_nonSourceFinset_of_adj hadj), hdeg, one_mul]

/-- Deleting an arc `(i₀, j₀)` whose head `j₀` has indegree at least `2` replaces the factor
`D.inDegree j₀` in the maximal spanning out-forest count with `D.inDegree j₀ - 1`. -/
theorem card_maximalSpanningOutForestFinset_deleteArc_of_two_le_inDegree {N : Type*}
    [Fintype N] [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) {i₀ j₀ : N}
    (hadj : D.Adj i₀ j₀) (hdeg : 2 ≤ D.inDegree j₀) :
    (D.deleteArc i₀ j₀).maximalSpanningOutForestFinset.card =
      (D.inDegree j₀ - 1) * ∏ v ∈ D.nonSourceFinset.erase j₀, D.inDegree v := by
  have hdel_acyc : (D.deleteArc i₀ j₀).IsAcyclic := hD.anti (D.deleteArc_le i₀ j₀)
  rw [card_maximalSpanningOutForestFinset_eq_prod hdel_acyc,
    nonSourceFinset_deleteArc_of_two_le_inDegree hadj hdeg,
    ← Finset.mul_prod_erase D.nonSourceFinset (D.deleteArc i₀ j₀).inDegree
      (mem_nonSourceFinset_of_adj hadj)]
  have hdel_deg : (D.deleteArc i₀ j₀).inDegree j₀ = D.inDegree j₀ - 1 := by
    have hadd := inDegree_deleteArc_self_add_one hadj
    omega
  rw [hdel_deg]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  exact inDegree_deleteArc_of_ne (Finset.ne_of_mem_erase hv)

/-- Cross-multiplication identity relating the maximal spanning out-forest counts of `D` and
`D.deleteArc i₀ j₀` when `2 ≤ D.inDegree j₀`. -/
theorem card_maximalSpanningOutForestFinset_deleteArc_mul {N : Type*} [Fintype N]
    {D : Digraph N} (hD : D.IsAcyclic) {i₀ j₀ : N} (hadj : D.Adj i₀ j₀)
    (hdeg : 2 ≤ D.inDegree j₀) :
    D.inDegree j₀ * (D.deleteArc i₀ j₀).maximalSpanningOutForestFinset.card =
      (D.inDegree j₀ - 1) * D.maximalSpanningOutForestFinset.card := by
  classical
  rw [card_maximalSpanningOutForestFinset_deleteArc_of_two_le_inDegree hD hadj hdeg,
    card_maximalSpanningOutForestFinset_eq_prod hD,
    ← Finset.mul_prod_erase D.nonSourceFinset D.inDegree (mem_nonSourceFinset_of_adj hadj)]
  ring

end CardinalityAndDeleteArc

section SingleVertexSplit

/-- Dependent parent choice on all non-source vertices of `D` except `j₀`. -/
abbrev ParentChoiceFinRest {N : Type*} [Fintype N] [DecidableEq N] (D : Digraph N) (j₀ : N) :=
  ∀ v : (D.nonSourceFinset.erase j₀), D.inNeighborsFinset v.1

/-- The partial subdigraph of `D` realized by a parent choice `g : ParentChoiceFinRest D j₀` on all
non-source vertices other than `j₀` (leaving `j₀` as a source). -/
noncomputable def ofParentChoiceFinRest {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {j₀ : N} (g : ParentChoiceFinRest D j₀) : Digraph N where
  Adj u v := ∃ hv : v ∈ D.nonSourceFinset.erase j₀, (g ⟨v, hv⟩).1 = u

/-- Definitional unfolding of `ofParentChoiceFinRest`. -/
lemma ofParentChoiceFinRest_def {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {j₀ : N} (g : ParentChoiceFinRest D j₀) :
    ofParentChoiceFinRest g =
      ⟨fun u v ↦ ∃ hv : v ∈ D.nonSourceFinset.erase j₀, (g ⟨v, hv⟩).1 = u⟩ :=
  rfl

@[simp, grind =] theorem ofParentChoiceFinRest_adj {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {j₀ : N} (g : ParentChoiceFinRest D j₀) (u v : N) :
    (ofParentChoiceFinRest g).Adj u v ↔
      ∃ hv : v ∈ D.nonSourceFinset.erase j₀, (g ⟨v, hv⟩).1 = u :=
  .rfl

/-- Every `ofParentChoiceFinRest g` is a spanning subdigraph of `D`. -/
theorem ofParentChoiceFinRest_le {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {j₀ : N} (g : ParentChoiceFinRest D j₀) :
    ofParentChoiceFinRest g ≤ D := by
  intro u v huv
  obtain ⟨hv, rfl⟩ := (ofParentChoiceFinRest_adj g u v).mp huv
  exact mem_inNeighborsFinset.mp (g ⟨v, hv⟩).2

/-- On an acyclic digraph `D`, every `ofParentChoiceFinRest g` is an out-forest. -/
theorem isOutForest_ofParentChoiceFinRest {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) {j₀ : N} (g : ParentChoiceFinRest D j₀) :
    (ofParentChoiceFinRest g).IsOutForest := by
  rw [isOutForest_iff]
  refine ⟨hD.anti (ofParentChoiceFinRest_le g), fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  obtain ⟨hv₁, rfl⟩ := (ofParentChoiceFinRest_adj g u₁ v).mp h₁
  obtain ⟨hv₂, rfl⟩ := (ofParentChoiceFinRest_adj g u₂ v).mp h₂
  rfl

/-- Vertex `j₀` is always a source in `ofParentChoiceFinRest g`. -/
@[simp] theorem isSource_ofParentChoiceFinRest_self {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {j₀ : N} (g : ParentChoiceFinRest D j₀) :
    (ofParentChoiceFinRest g).IsSource j₀ := by
  rw [isSource_iff]
  intro u hu
  obtain ⟨hj₀, -⟩ := (ofParentChoiceFinRest_adj g u j₀).mp hu
  exact (Finset.mem_erase.mp hj₀).1 rfl

/-- Grafting an incoming arc `(p, j₀)` of an acyclic digraph `D` onto `ofParentChoiceFinRest g`
produces an out-forest. -/
theorem ofParentChoiceFinRest_sup_singleton_isOutForest {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) {j₀ : N} (g : ParentChoiceFinRest D j₀)
    {p : N} (hp : D.Adj p j₀) :
    (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}).IsOutForest := by
  refine (isOutForest_ofParentChoiceFinRest hD g).sup_singleton_isOutForest
    (isSource_ofParentChoiceFinRest_self g) fun hjp ↦ ?_
  have hjpD : ReflTransGen D.Adj j₀ p := ReflTransGen.mono (ofParentChoiceFinRest_le g) _ _ hjp
  exact hD j₀ (TransGen.tail' hjpD hp)

/-- Grafting an incoming arc `(p, j₀)` of an acyclic digraph `D` onto `ofParentChoiceFinRest g`
produces a maximal spanning out-forest of `D`. -/
theorem ofParentChoiceFinRest_sup_singleton_isMaximalSpanningOutForest {N : Type*}
    [Fintype N] [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) {j₀ : N}
    (g : ParentChoiceFinRest D j₀) {p : N} (hp : D.Adj p j₀) :
    D.IsMaximalSpanningOutForest (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) := by
  rw [hD.isMaximalSpanningOutForest_iff]
  refine ⟨sup_le (ofParentChoiceFinRest_le g) ?_,
    ofParentChoiceFinRest_sup_singleton_isOutForest hD g hp, fun v hv hs ↦ ?_⟩
  · intro u v huv
    simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at huv
    exact huv.1 ▸ huv.2 ▸ hp
  · by_cases hvj : v = j₀
    · subst hvj
      exact hs p (.inr (by simp))
    · have hv_mem : v ∈ D.nonSourceFinset.erase j₀ :=
        Finset.mem_erase.mpr ⟨hvj, mem_nonSourceFinset.mpr hv⟩
      exact hs (g ⟨v, hv_mem⟩).1 (.inl ((ofParentChoiceFinRest_adj g _ _).mpr ⟨hv_mem, rfl⟩))

/-- In `ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}`, the unique incoming arc to `j₀` is from
`p`. -/
theorem ofParentChoiceFinRest_sup_singleton_adj_right {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {j₀ : N} (g : ParentChoiceFinRest D j₀) (p u : N) :
    (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}).Adj u j₀ ↔ u = p := by
  rw [sup_adj, ofParentChoiceFinRest_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq]
  exact ⟨fun h ↦ h.elim (fun ⟨hj, _⟩ ↦ absurd rfl (Finset.mem_erase.mp hj).1) And.left,
    fun h ↦ .inr ⟨h, rfl⟩⟩

/-- Away from `j₀`, adjacency in `ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}` agrees with
`ofParentChoiceFinRest g`. -/
theorem ofParentChoiceFinRest_sup_singleton_adj_of_ne {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {j₀ : N} (g : ParentChoiceFinRest D j₀) (p u : N) {v : N}
    (hv : v ≠ j₀) :
    (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}).Adj u v ↔
      (ofParentChoiceFinRest g).Adj u v := by
  simp [hv]

/-- Canonical splitting bijection decomposing `D.maximalSpanningOutForestFinset` into the parent
choice on `D.nonSourceFinset.erase j₀` and the parent choice at `j₀`. -/
noncomputable def maximalOutForestFinsetEquivProd {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) {j₀ : N} (hj₀ : j₀ ∈ D.nonSourceFinset) :
    D.maximalSpanningOutForestFinset ≃ ParentChoiceFinRest D j₀ × D.inNeighborsFinset j₀ :=
  hD.maximalOutForestFinsetEquivPi.trans
    { toFun := fun h ↦ (fun v ↦ h ⟨v.1, Finset.mem_of_mem_erase v.2⟩, h ⟨j₀, hj₀⟩)
      invFun := fun gp v ↦
        if hv : v.1 = j₀ then ⟨gp.2.1, hv ▸ gp.2.2⟩
        else gp.1 ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩
      left_inv := fun h ↦ by
        funext v
        by_cases hv : v.1 = j₀
        · rcases v with ⟨v, hv_mem⟩
          dsimp only at hv
          subst hv
          simp
        · simp [hv]
      right_inv := fun gp ↦ by
        refine Prod.ext (funext fun v ↦ ?_) ?_
        · have hv : v.1 ≠ j₀ := (Finset.mem_erase.mp v.2).1
          simp [hv]
        · simp }

@[simp] theorem maximalOutForestFinsetEquivProd_symm_val {N : Type*} [Fintype N]
    [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) {j₀ : N}
    (hj₀ : j₀ ∈ D.nonSourceFinset) (g : ParentChoiceFinRest D j₀)
    (p : D.inNeighborsFinset j₀) :
    ((maximalOutForestFinsetEquivProd hD hj₀).symm (g, p)).1 =
      ofParentChoiceFinRest g ⊔ ofArcSet {(p.1, j₀)} := by
  change (hD.maximalOutForestFinsetEquivPi.symm fun v ↦
    if hv : v.1 = j₀ then ⟨p.1, hv ▸ p.2⟩
    else g ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩).1 = _
  rw [hD.maximalOutForestFinsetEquivPi_symm_val]
  ext u v
  rw [ofParentChoice_adj, sup_adj, ofParentChoiceFinRest_adj, ofArcSet_adj,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hv, hu⟩
    rw [parentChoiceEquivPi_symm_apply] at hu
    by_cases hvj : v = j₀
    · refine .inr ⟨?_, hvj⟩
      subst hvj
      simpa using hu.symm
    · have hv_mem : v ∈ D.nonSourceFinset.erase j₀ :=
        Finset.mem_erase.mpr ⟨hvj, mem_nonSourceFinset.mpr hv⟩
      refine .inl ⟨hv_mem, ?_⟩
      simpa [hvj] using hu
  · rintro (⟨hv_mem, rfl⟩ | ⟨hup, hvj⟩)
    · have hvj : v ≠ j₀ := (Finset.mem_erase.mp hv_mem).1
      have hv : ¬ D.IsSource v := mem_nonSourceFinset.mp (Finset.mem_of_mem_erase hv_mem)
      refine ⟨hv, ?_⟩
      rw [parentChoiceEquivPi_symm_apply]
      simp [hvj]
    · have hj₀_ns : ¬ D.IsSource j₀ := mem_nonSourceFinset.mp hj₀
      rw [hup, hvj]
      refine ⟨hj₀_ns, ?_⟩
      rw [parentChoiceEquivPi_symm_apply]
      simp

/-- Splitting a sum over `D.maximalSpanningOutForestFinset` by fixing parent choices outside `j₀`
and summing over `p ∈ D.inNeighborsFinset j₀`. -/
theorem sum_maximalSpanningOutForestFinset_split_at {N : Type*} [Fintype N] [DecidableEq N]
    {β : Type*} [AddCommMonoid β] {D : Digraph N} (hD : D.IsAcyclic) {j₀ : N}
    (hj₀ : j₀ ∈ D.nonSourceFinset) (φ : Digraph N → β) :
    ∑ F ∈ D.maximalSpanningOutForestFinset, φ F =
      ∑ g : ParentChoiceFinRest D j₀, ∑ p ∈ D.inNeighborsFinset j₀,
        φ (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) := by
  rw [← Finset.sum_coe_sort D.maximalSpanningOutForestFinset φ]
  have heq := Fintype.sum_equiv (maximalOutForestFinsetEquivProd hD hj₀) (fun F ↦ φ F.1)
    (fun gp ↦ φ (ofParentChoiceFinRest gp.1 ⊔ ofArcSet {(gp.2.1, j₀)})) fun F ↦ by
      have hleft : ((maximalOutForestFinsetEquivProd hD hj₀).symm
          ((maximalOutForestFinsetEquivProd hD hj₀ F).1,
            (maximalOutForestFinsetEquivProd hD hj₀ F).2)).1 = F.1 :=
        congrArg Subtype.val ((maximalOutForestFinsetEquivProd hD hj₀).left_inv F)
      rw [← hleft, maximalOutForestFinsetEquivProd_symm_val]
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact Finset.sum_coe_sort (D.inNeighborsFinset j₀)
    fun p ↦ φ (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)})

/-- Every digraph on a finite vertex type admits at least one parent choice on
`D.nonSourceFinset.erase j₀`. -/
theorem nonempty_parentChoiceFinRest {N : Type*} [Fintype N] [DecidableEq N]
    (D : Digraph N) (j₀ : N) :
    Nonempty (ParentChoiceFinRest D j₀) :=
  ⟨fun v ↦ Classical.choice
    (nonempty_inNeighborsFinset_of_mem_nonSourceFinset (Finset.mem_of_mem_erase v.2))⟩

/-- The cardinality of `ParentChoiceFinRest D j₀` is always positive. -/
theorem card_parentChoiceFinRest_pos {N : Type*} [Fintype N] [DecidableEq N]
    (D : Digraph N) (j₀ : N) :
    0 < Fintype.card (ParentChoiceFinRest D j₀) :=
  @Fintype.card_pos (ParentChoiceFinRest D j₀) _ (nonempty_parentChoiceFinRest D j₀)

/-- The cardinality of `ParentChoiceFinRest D j₀` equals
`∏ v ∈ D.nonSourceFinset.erase j₀, D.inDegree v`. -/
theorem card_parentChoiceFinRest {N : Type*} [Fintype N] [DecidableEq N]
    (D : Digraph N) (j₀ : N) :
    Fintype.card (ParentChoiceFinRest D j₀) =
      ∏ v ∈ D.nonSourceFinset.erase j₀, D.inDegree v := by
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_coe, card_inNeighborsFinset]
  exact Finset.prod_coe_sort (D.nonSourceFinset.erase j₀) D.inDegree

private lemma card_maximalSpanningOutForestFinset_eq_card_rest_mul {N : Type*} [Fintype N]
    [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) {j₀ : N}
    (hj₀ : j₀ ∈ D.nonSourceFinset) :
    D.maximalSpanningOutForestFinset.card =
      Fintype.card (ParentChoiceFinRest D j₀) * (D.inNeighborsFinset j₀).card := by
  rw [← Fintype.card_coe D.maximalSpanningOutForestFinset,
    Fintype.card_congr (maximalOutForestFinsetEquivProd hD hj₀),
    Fintype.card_prod, Fintype.card_coe]

/-- Exact fiber-average formula over `D.maximalSpanningOutForestFinset` split at a non-source
vertex `j₀`. -/
theorem avg_maximalSpanningOutForestFinset_split_at {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) {j₀ : N} (hj₀ : j₀ ∈ D.nonSourceFinset)
    (φ : Digraph N → ℝ) :
    (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset, φ F =
      (Fintype.card (ParentChoiceFinRest D j₀) : ℝ)⁻¹ *
        ∑ g : ParentChoiceFinRest D j₀,
          ((D.inNeighborsFinset j₀).card : ℝ)⁻¹ *
            ∑ p ∈ D.inNeighborsFinset j₀,
              φ (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) := by
  rw [card_maximalSpanningOutForestFinset_eq_card_rest_mul hD hj₀,
    sum_maximalSpanningOutForestFinset_split_at hD hj₀ φ,
    Nat.cast_mul, mul_inv_rev, mul_comm ((D.inNeighborsFinset j₀).card : ℝ)⁻¹, mul_assoc]
  congr 1
  rw [Finset.mul_sum]

/-- Fiber-average formula over `D.maximalSpanningOutForestFinset` when `(i₀, j₀)` is the unique
incoming arc into `j₀`. -/
theorem avg_maximalSpanningOutForestFinset_of_inDegree_eq_one {N : Type*} [Fintype N]
    [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) {i₀ j₀ : N} (hadj : D.Adj i₀ j₀)
    (hdeg : D.inDegree j₀ = 1) (φ : Digraph N → ℝ) :
    (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset, φ F =
      (Fintype.card (ParentChoiceFinRest D j₀) : ℝ)⁻¹ *
        ∑ g : ParentChoiceFinRest D j₀,
          φ (ofParentChoiceFinRest g ⊔ ofArcSet {(i₀, j₀)}) := by
  have hj₀ : j₀ ∈ D.nonSourceFinset := mem_nonSourceFinset_of_adj hadj
  have hcard1 : (D.inNeighborsFinset j₀).card = 1 := by
    rw [card_inNeighborsFinset, hdeg]
  have hsing : D.inNeighborsFinset j₀ = {i₀} :=
    Finset.card_eq_one.mp hcard1 |> fun ⟨u, hu⟩ ↦ by
      have hi₀u : i₀ = u := Finset.mem_singleton.mp (hu ▸ mem_inNeighborsFinset.mpr hadj)
      exact hi₀u ▸ hu
  rw [avg_maximalSpanningOutForestFinset_split_at hD hj₀ φ, hsing]
  simp

private def parentChoiceFinRestDeleteArcEquiv {N : Type*} [Fintype N] [DecidableEq N]
    (D : Digraph N) (i₀ j₀ : N) :
    ParentChoiceFinRest (D.deleteArc i₀ j₀) j₀ ≃ ParentChoiceFinRest D j₀ where
  toFun g v := ⟨(g ⟨v.1, by
    have hv_ne : v.1 ≠ j₀ := (Finset.mem_erase.mp v.2).1
    have hv_ns : ¬ (D.deleteArc i₀ j₀).IsSource v.1 := by
      rw [isSource_deleteArc_iff_of_ne hv_ne]
      exact mem_nonSourceFinset.mp (Finset.mem_of_mem_erase v.2)
    exact Finset.mem_erase.mpr ⟨hv_ne, mem_nonSourceFinset.mpr hv_ns⟩⟩).1, by
      have hv_ne : v.1 ≠ j₀ := (Finset.mem_erase.mp v.2).1
      rw [← inNeighborsFinset_deleteArc_of_ne hv_ne]
      exact (g _).2⟩
  invFun g v := ⟨(g ⟨v.1, by
    have hv_ne : v.1 ≠ j₀ := (Finset.mem_erase.mp v.2).1
    have hv_ns : ¬ D.IsSource v.1 := by
      rw [← isSource_deleteArc_iff_of_ne hv_ne]
      exact mem_nonSourceFinset.mp (Finset.mem_of_mem_erase v.2)
    exact Finset.mem_erase.mpr ⟨hv_ne, mem_nonSourceFinset.mpr hv_ns⟩⟩).1, by
      have hv_ne : v.1 ≠ j₀ := (Finset.mem_erase.mp v.2).1
      rw [inNeighborsFinset_deleteArc_of_ne hv_ne]
      exact (g _).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma ofParentChoiceFinRest_deleteArc {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {i₀ j₀ : N} (g : ParentChoiceFinRest (D.deleteArc i₀ j₀) j₀) :
    ofParentChoiceFinRest g =
      ofParentChoiceFinRest (parentChoiceFinRestDeleteArcEquiv D i₀ j₀ g) := by
  ext u v
  simp only [ofParentChoiceFinRest_adj]
  constructor
  · rintro ⟨hv, rfl⟩
    have hv_ne : v ≠ j₀ := (Finset.mem_erase.mp hv).1
    have hv_ns : ¬ D.IsSource v := by
      rw [← isSource_deleteArc_iff_of_ne hv_ne]
      exact mem_nonSourceFinset.mp (Finset.mem_of_mem_erase hv)
    exact ⟨Finset.mem_erase.mpr ⟨hv_ne, mem_nonSourceFinset.mpr hv_ns⟩, rfl⟩
  · rintro ⟨hv, rfl⟩
    have hv_ne : v ≠ j₀ := (Finset.mem_erase.mp hv).1
    have hv_ns : ¬ (D.deleteArc i₀ j₀).IsSource v := by
      rw [isSource_deleteArc_iff_of_ne hv_ne]
      exact mem_nonSourceFinset.mp (Finset.mem_of_mem_erase hv)
    exact ⟨Finset.mem_erase.mpr ⟨hv_ne, mem_nonSourceFinset.mpr hv_ns⟩, rfl⟩

/-- Exact fiber-average formula for `(D.deleteArc i₀ j₀).maximalSpanningOutForestFinset` when
`(i₀, j₀)` is the unique incoming arc into `j₀`. -/
theorem avg_maximalSpanningOutForestFinset_deleteArc_of_inDegree_eq_one {N : Type*} [Fintype N]
    [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) {i₀ j₀ : N} (hadj : D.Adj i₀ j₀)
    (hdeg : D.inDegree j₀ = 1) (φ : Digraph N → ℝ) :
    ((D.deleteArc i₀ j₀).maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ (D.deleteArc i₀ j₀).maximalSpanningOutForestFinset, φ F =
      (Fintype.card (ParentChoiceFinRest D j₀) : ℝ)⁻¹ *
        ∑ g : ParentChoiceFinRest D j₀, φ (ofParentChoiceFinRest g) := by
  let D' := D.deleteArc i₀ j₀
  have hD' : D'.IsAcyclic := hD.anti (D.deleteArc_le i₀ j₀)
  have hns : D'.nonSourceFinset = D.nonSourceFinset.erase j₀ :=
    nonSourceFinset_deleteArc_of_inDegree_eq_one hadj hdeg
  let ePi : (∀ v : D'.nonSourceFinset, D'.inNeighborsFinset v.1) ≃ ParentChoiceFinRest D j₀ :=
    { toFun := fun f v ↦ ⟨(f ⟨v.1, by rw [hns]; exact v.2⟩).1, by
        have hv_ne : v.1 ≠ j₀ := (Finset.mem_erase.mp v.2).1
        rw [← inNeighborsFinset_deleteArc_of_ne hv_ne]
        exact (f _).2⟩
      invFun := fun g v ↦ ⟨(g ⟨v.1, by rw [← hns]; exact v.2⟩).1, by
        have hv_ne : v.1 ≠ j₀ := (Finset.mem_erase.mp (by rw [← hns]; exact v.2)).1
        rw [inNeighborsFinset_deleteArc_of_ne hv_ne]
        exact (g _).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : D'.maximalSpanningOutForestFinset ≃ ParentChoiceFinRest D j₀ :=
    hD'.maximalOutForestFinsetEquivPi.trans ePi
  have hcard :
      D'.maximalSpanningOutForestFinset.card = Fintype.card (ParentChoiceFinRest D j₀) := by
    rw [← Fintype.card_coe D'.maximalSpanningOutForestFinset]
    exact Fintype.card_congr e
  have hval : ∀ g : ParentChoiceFinRest D j₀,
      (e.symm g).1 = ofParentChoiceFinRest g := by
    intro g
    change (hD'.maximalOutForestFinsetEquivPi.symm (ePi.symm g)).1 = _
    rw [hD'.maximalOutForestFinsetEquivPi_symm_val]
    ext u v
    rw [ofParentChoice_adj, ofParentChoiceFinRest_adj]
    constructor
    · rintro ⟨hv, hu⟩
      rw [parentChoiceEquivPi_symm_apply] at hu
      have hv_mem : v ∈ D.nonSourceFinset.erase j₀ := by
        rw [← hns]
        exact mem_nonSourceFinset.mpr hv
      exact ⟨hv_mem, hu⟩
    · rintro ⟨hv, rfl⟩
      have hv_ns : ¬ D'.IsSource v := by
        rw [← mem_nonSourceFinset, hns]
        exact hv
      refine ⟨hv_ns, ?_⟩
      rw [parentChoiceEquivPi_symm_apply]
      rfl
  rw [hcard]
  congr 1
  rw [← Finset.sum_coe_sort D'.maximalSpanningOutForestFinset φ]
  refine Fintype.sum_equiv e (fun F ↦ φ F.1) (fun g ↦ φ (ofParentChoiceFinRest g)) fun F ↦ ?_
  have hF : (e.symm (e F)).1 = F.1 := congrArg Subtype.val (e.left_inv F)
  rw [← hF, hval (e F)]

/-- Exact fiber-average formula for `(D.deleteArc i₀ j₀).maximalSpanningOutForestFinset` split at
`j₀` when `2 ≤ D.inDegree j₀`. -/
theorem avg_maximalSpanningOutForestFinset_deleteArc_split_at {N : Type*} [Fintype N]
    [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) {i₀ j₀ : N} (hadj : D.Adj i₀ j₀)
    (hdeg : 2 ≤ D.inDegree j₀) (φ : Digraph N → ℝ) :
    ((D.deleteArc i₀ j₀).maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ (D.deleteArc i₀ j₀).maximalSpanningOutForestFinset, φ F =
      (Fintype.card (ParentChoiceFinRest D j₀) : ℝ)⁻¹ *
        ∑ g : ParentChoiceFinRest D j₀,
          (((D.inNeighborsFinset j₀).erase i₀).card : ℝ)⁻¹ *
            ∑ p ∈ (D.inNeighborsFinset j₀).erase i₀,
              φ (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) := by
  have hdel_acyc : (D.deleteArc i₀ j₀).IsAcyclic := hD.anti (D.deleteArc_le i₀ j₀)
  have hj₀_del : j₀ ∈ (D.deleteArc i₀ j₀).nonSourceFinset := by
    rw [nonSourceFinset_deleteArc_of_two_le_inDegree hadj hdeg]
    exact mem_nonSourceFinset_of_adj hadj
  rw [avg_maximalSpanningOutForestFinset_split_at hdel_acyc hj₀_del φ]
  rw [Fintype.card_congr (parentChoiceFinRestDeleteArcEquiv D i₀ j₀)]
  congr 1
  refine Fintype.sum_equiv (parentChoiceFinRestDeleteArcEquiv D i₀ j₀) _ _ fun g ↦ ?_
  rw [inNeighborsFinset_deleteArc_self, ← ofParentChoiceFinRest_deleteArc g]

end SingleVertexSplit

end Papers.arxiv_2508_00181
