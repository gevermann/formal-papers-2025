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

public import Papers.arxiv_2508_00181.ArcDeletion

/-!
# Worked Examples on 5-Vertex Organisational Structures

This module formalizes the 5-vertex worked examples from Sections 2, 3, and 5 of
Flores–Molina–Tejada (note that the 4-vertex and 6-vertex Section 4 examples `exampleGammaOne`,
`exampleGammaTwo`, and `exampleMaxProd` are formalized in `Productivity.lean`, and the non-convex
counterexample on `fiveNodeDigraph` is formalized in `ConvexityExample.lean`):

1. **5-vertex running example (Examples 1 & 2, L260–312, L405–412)**:
   `exampleOneDigraph` on `Fin 5` (arcs `{0 → 1, 0 → 2, 1 → 3, 4 → 1}` representing
   `{1 → 2, 1 → 3, 2 → 4, 5 → 2}`), its two maximal spanning out-forests `exampleOneForest₁`
   and `exampleOneForest₂`, the exact `averageForest` formulas for arbitrary TU games `v`, and
   the attachment-game payoff vector `(3/2, 1, 0, 0, 1/2)`.
2. **5-vertex 6-forest example (`\label{short-example-forests-family}`, L696–846, L930–932,
   L946–959)**:
   `fiveNodeDigraph` on `Fin 5` (`{0 → 2, 1 → 2, 3 → 2, 3 → 1, 4 → 3, 0 → 3}`), its six
   maximal spanning out-forests `fiveNodeForest i j` (`i ∈ {0, 4}`, `j ∈ {0, 1, 3}`),
   invariance under deleting `(0, 2)` at `2` and under deleting `(3, 1)` at `1` and `2`, and
   exact evaluation of `directCompetitors` (`{1, 3}`) and `indirectCompetitors` (`{0, 3, 4}`).

## Main declarations

- `Papers.arxiv_2508_00181.exampleOneDigraph`,
  `Papers.arxiv_2508_00181.exampleOneForest₁`,
  `Papers.arxiv_2508_00181.exampleOneForest₂`,
  `Papers.arxiv_2508_00181.maximalSpanningOutForestFinset_exampleOneDigraph`,
  `Papers.arxiv_2508_00181.averageForest_exampleOneDigraph_eq`,
  `Papers.arxiv_2508_00181.averageForest_exampleOneDigraph_attachment`
- `Papers.arxiv_2508_00181.fiveNodeDigraph`,
  `Papers.arxiv_2508_00181.fiveNodeForest`,
  `Papers.arxiv_2508_00181.isAcyclic_fiveNodeDigraph`,
  `Papers.arxiv_2508_00181.maximalSpanningOutForestFinset_fiveNodeDigraph`,
  `Papers.arxiv_2508_00181.averageForest_fiveNodeDigraph_deleteArc_02_2`,
  `Papers.arxiv_2508_00181.averageForest_fiveNodeDigraph_deleteArc_31_eq`,
  `Papers.arxiv_2508_00181.directCompetitors_fiveNodeDigraph_02`,
  `Papers.arxiv_2508_00181.indirectCompetitors_fiveNodeDigraph_02`,
  `Papers.arxiv_2508_00181.example_competitors_effects_fiveNodeDigraph`

## Source correspondence

Anchored to `Productivity.tex` (`arXiv:2508.00181`):

- `\label{example1}` (L260–312) and `\label{example2}` (L405–412): `exampleOneDigraph`,
  `exampleOneForest₁`, `exampleOneForest₂`, `maximalSpanningOutForestFinset_exampleOneDigraph`,
  `averageForest_exampleOneDigraph_eq`, `averageForest_exampleOneDigraph_attachment`.
- `\label{short-example-forests-family}` (L696–846), L930–932, and L946–959: `fiveNodeDigraph`,
  `fiveNodeForest`, `maximalSpanningOutForestFinset_fiveNodeDigraph`,
  `averageForest_fiveNodeDigraph_deleteArc_*`, `directCompetitors_fiveNodeDigraph_02`,
  `indirectCompetitors_fiveNodeDigraph_02`, `example_competitors_effects_fiveNodeDigraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation GameTheory

section Helpers

private lemma isAcyclic_of_rank_lt {n : ℕ} {D : Digraph (Fin n)} (ord : Fin n → ℕ)
    (hord : ∀ ⦃u v : Fin n⦄, D.Adj u v → ord u < ord v) : D.IsAcyclic := by
  have htr : ∀ ⦃u v : Fin n⦄, TransGen D.Adj u v → ord u < ord v := by
    intro u v huv
    induction huv with
    | single h => exact hord h
    | tail _ h ih => exact lt_trans ih (hord h)
  exact fun v hv ↦ Nat.lt_irrefl _ (htr hv)

end Helpers

section ExampleOneAndTwo

/-- The 5-vertex running-example digraph on `Fin 5` with arcs `0 → 1`, `0 → 2`, `1 → 3`, and
`4 → 1` (representing `{1 → 2, 1 → 3, 2 → 4, 5 → 2}`). -/
def exampleOneDigraph : Digraph (Fin 5) :=
  ofArcSet {(0, 1), (0, 2), (1, 3), (4, 1)}

/-- Definitional unfolding of `exampleOneDigraph`. -/
theorem exampleOneDigraph_def :
    exampleOneDigraph = ofArcSet {(0, 1), (0, 2), (1, 3), (4, 1)} := rfl

/-- Adjacency characterization for `exampleOneDigraph`. -/
@[simp, grind =] theorem exampleOneDigraph_adj (u v : Fin 5) :
    exampleOneDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 4 ∧ v = 1) := by
  simp [exampleOneDigraph_def]

/-- First maximal spanning out-forest `F₁` of `exampleOneDigraph` (`{0 → 2, 0 → 1, 1 → 3}`). -/
def exampleOneForest₁ : Digraph (Fin 5) :=
  ofArcSet {(0, 2), (0, 1), (1, 3)}

/-- Definitional unfolding of `exampleOneForest₁`. -/
theorem exampleOneForest₁_def :
    exampleOneForest₁ = ofArcSet {(0, 2), (0, 1), (1, 3)} := rfl

/-- Adjacency characterization for `exampleOneForest₁`. -/
@[simp, grind =] theorem exampleOneForest₁_adj (u v : Fin 5) :
    exampleOneForest₁.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := by
  simp [exampleOneForest₁_def]

/-- Second maximal spanning out-forest `F₂` of `exampleOneDigraph` (`{0 → 2, 4 → 1, 1 → 3}`). -/
def exampleOneForest₂ : Digraph (Fin 5) :=
  ofArcSet {(0, 2), (4, 1), (1, 3)}

/-- Definitional unfolding of `exampleOneForest₂`. -/
theorem exampleOneForest₂_def :
    exampleOneForest₂ = ofArcSet {(0, 2), (4, 1), (1, 3)} := rfl

/-- Adjacency characterization for `exampleOneForest₂`. -/
@[simp, grind =] theorem exampleOneForest₂_adj (u v : Fin 5) :
    exampleOneForest₂.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := by
  simp [exampleOneForest₂_def]

/-- `exampleOneDigraph` is directed acyclic. -/
theorem isAcyclic_exampleOneDigraph : exampleOneDigraph.IsAcyclic := by
  refine isAcyclic_of_rank_lt (![0, 1, 2, 3, 0] : Fin 5 → ℕ) fun u v huv ↦ ?_
  fin_cases u <;> fin_cases v <;> simp_all

private lemma exampleOneDigraph_nonSourceFinset :
    exampleOneDigraph.nonSourceFinset = {1, 2, 3} := by
  ext v
  simp only [mem_nonSourceFinset, isSource_iff, not_forall, not_not, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases v
  · exact ⟨fun ⟨u, hu⟩ ↦ by fin_cases u <;> simp at hu, fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨0, by simp⟩⟩
  · exact ⟨fun _ ↦ .inr (.inl rfl), fun _ ↦ ⟨0, by simp⟩⟩
  · exact ⟨fun _ ↦ .inr (.inr rfl), fun _ ↦ ⟨1, by simp⟩⟩
  · exact ⟨fun ⟨u, hu⟩ ↦ by fin_cases u <;> simp at hu, fun h ↦ by simp at h⟩

private lemma exampleOneDigraph_inNeighborsFinset_1 :
    exampleOneDigraph.inNeighborsFinset 1 = {0, 4} := by
  ext u
  fin_cases u <;> simp [mem_inNeighborsFinset]

private lemma exampleOneDigraph_inNeighborsFinset_2 :
    exampleOneDigraph.inNeighborsFinset 2 = {0} := by
  ext u
  fin_cases u <;> simp [mem_inNeighborsFinset]

private lemma exampleOneDigraph_inNeighborsFinset_3 :
    exampleOneDigraph.inNeighborsFinset 3 = {1} := by
  ext u
  fin_cases u <;> simp [mem_inNeighborsFinset]

/-- `exampleOneDigraph` has exactly `2` maximal spanning out-forests. -/
theorem card_maximalSpanningOutForestFinset_exampleOneDigraph :
    exampleOneDigraph.maximalSpanningOutForestFinset.card = 2 := by
  rw [isAcyclic_exampleOneDigraph.card_maximalSpanningOutForestFinset,
    exampleOneDigraph_nonSourceFinset]
  have hd1 : exampleOneDigraph.inDegree 1 = 2 := by
    rw [← card_inNeighborsFinset, exampleOneDigraph_inNeighborsFinset_1,
      Finset.card_pair (by decide)]
  have hd2 : exampleOneDigraph.inDegree 2 = 1 := by
    rw [← card_inNeighborsFinset, exampleOneDigraph_inNeighborsFinset_2, Finset.card_singleton]
  have hd3 : exampleOneDigraph.inDegree 3 = 1 := by
    rw [← card_inNeighborsFinset, exampleOneDigraph_inNeighborsFinset_3, Finset.card_singleton]
  rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide), hd1, hd2, hd3]
  norm_num

private lemma exampleOneForest₁_mem :
    exampleOneForest₁ ∈ exampleOneDigraph.maximalSpanningOutForestFinset := by
  rw [mem_maximalSpanningOutForestFinset,
    isAcyclic_exampleOneDigraph.isMaximalSpanningOutForest_iff]
  have hle : exampleOneForest₁ ≤ exampleOneDigraph := by
    intro u v huv; fin_cases u <;> fin_cases v <;> simp_all
  refine ⟨hle, ⟨isAcyclic_exampleOneDigraph.anti hle, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩, fun v hv hs ↦ ?_⟩
  · fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v <;> simp_all
  · have hns : v ∈ exampleOneDigraph.nonSourceFinset := mem_nonSourceFinset.mpr hv
    rw [exampleOneDigraph_nonSourceFinset] at hns
    simp only [Finset.mem_insert, Finset.mem_singleton] at hns
    rcases hns with rfl | rfl | rfl
    · exact hs 0 (by simp)
    · exact hs 0 (by simp)
    · exact hs 1 (by simp)

private lemma exampleOneForest₂_mem :
    exampleOneForest₂ ∈ exampleOneDigraph.maximalSpanningOutForestFinset := by
  rw [mem_maximalSpanningOutForestFinset,
    isAcyclic_exampleOneDigraph.isMaximalSpanningOutForest_iff]
  have hle : exampleOneForest₂ ≤ exampleOneDigraph := by
    intro u v huv; fin_cases u <;> fin_cases v <;> simp_all
  refine ⟨hle, ⟨isAcyclic_exampleOneDigraph.anti hle, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩, fun v hv hs ↦ ?_⟩
  · fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v <;> simp_all
  · have hns : v ∈ exampleOneDigraph.nonSourceFinset := mem_nonSourceFinset.mpr hv
    rw [exampleOneDigraph_nonSourceFinset] at hns
    simp only [Finset.mem_insert, Finset.mem_singleton] at hns
    rcases hns with rfl | rfl | rfl
    · exact hs 4 (by simp)
    · exact hs 0 (by simp)
    · exact hs 1 (by simp)

private lemma exampleOneForest_ne : exampleOneForest₁ ≠ exampleOneForest₂ := by
  intro h
  have h01 : exampleOneForest₁.Adj 0 1 := by simp
  rw [h] at h01
  simp at h01

/-- `exampleOneDigraph` has maximal spanning out-forests `{exampleOneForest₁, exampleOneForest₂}`.
-/
theorem maximalSpanningOutForestFinset_exampleOneDigraph :
    let _ := Classical.decEq (Digraph (Fin 5))
    exampleOneDigraph.maximalSpanningOutForestFinset = {exampleOneForest₁, exampleOneForest₂} := by
  classical
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro F hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl
    · exact exampleOneForest₁_mem
    · exact exampleOneForest₂_mem
  · rw [Finset.card_pair exampleOneForest_ne, card_maximalSpanningOutForestFinset_exampleOneDigraph]

private lemma ex1_f1_closed_0 : exampleOneForest₁.closedSuccessorsFinset 0 = {0, 1, 2, 3} := by
  ext x
  simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h01 : exampleOneForest₁.Adj 0 1 := by simp
  have h02 : exampleOneForest₁.Adj 0 2 := by simp
  have h13 : exampleOneForest₁.Adj 1 3 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl | rfl | rfl)
    · exact .refl
    · exact .single h01
    · exact .single h02
    · exact (ReflTransGen.single h01).tail h13

private lemma ex1_f1_closed_1 : exampleOneForest₁.closedSuccessorsFinset 1 = {1, 3} := by
  ext x
  simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h13 : exampleOneForest₁.Adj 1 3 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single h13

private lemma ex1_f2_closed_0 : exampleOneForest₂.closedSuccessorsFinset 0 = {0, 2} := by
  ext x
  simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h02 : exampleOneForest₂.Adj 0 2 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single h02

private lemma ex1_f2_closed_1 : exampleOneForest₂.closedSuccessorsFinset 1 = {1, 3} := by
  ext x
  simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h13 : exampleOneForest₂.Adj 1 3 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single h13

private lemma ex1_f2_closed_4 : exampleOneForest₂.closedSuccessorsFinset 4 = {4, 1, 3} := by
  ext x
  simp only [mem_closedSuccessorsFinset, Finset.mem_insert, Finset.mem_singleton]
  have h41 : exampleOneForest₂.Adj 4 1 := by simp
  have h13 : exampleOneForest₂.Adj 1 3 := by simp
  constructor
  · intro h; induction h with
    | refl => exact .inl rfl
    | @tail a b _ hab _ => fin_cases a <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact .refl
    · exact .single h41
    · exact (ReflTransGen.single h41).tail h13

/-- Exact `averageForest` formulas on `exampleOneDigraph` for an arbitrary TU game `v`. -/
theorem averageForest_exampleOneDigraph_eq (v : TuGame (Fin 5) ℝ) :
    averageForest exampleOneDigraph v 0 =
        (1 / 2 : ℝ) * (v {0, 1, 2, 3} - v {1, 3} - v {2}) + (1 / 2 : ℝ) * (v {0, 2} - v {2}) ∧
      averageForest exampleOneDigraph v 1 = v {1, 3} - v {3} ∧
      averageForest exampleOneDigraph v 2 = v {2} ∧
      averageForest exampleOneDigraph v 3 = v {3} ∧
      averageForest exampleOneDigraph v 4 =
        (1 / 2 : ℝ) * v {4} + (1 / 2 : ℝ) * (v {4, 1, 3} - v {1, 3}) := by
  classical
  have hs1_2 : exampleOneForest₁.IsSink 2 := fun w hw ↦ by fin_cases w <;> simp at hw
  have hs2_2 : exampleOneForest₂.IsSink 2 := fun w hw ↦ by fin_cases w <;> simp at hw
  have hs1_3 : exampleOneForest₁.IsSink 3 := fun w hw ↦ by fin_cases w <;> simp at hw
  have hs2_3 : exampleOneForest₂.IsSink 3 := fun w hw ↦ by fin_cases w <;> simp at hw
  have hs1_4 : exampleOneForest₁.IsSink 4 := fun w hw ↦ by fin_cases w <;> simp at hw
  have hout1_0 : exampleOneForest₁.outNeighborsFinset 0 = {1, 2} := by
    ext x; fin_cases x <;> simp [mem_outNeighborsFinset]
  have hout2_0 : exampleOneForest₂.outNeighborsFinset 0 = {2} := by
    ext x; fin_cases x <;> simp [mem_outNeighborsFinset]
  have hout1_1 : exampleOneForest₁.outNeighborsFinset 1 = {3} := by
    ext x; fin_cases x <;> simp [mem_outNeighborsFinset]
  have hout2_1 : exampleOneForest₂.outNeighborsFinset 1 = {3} := by
    ext x; fin_cases x <;> simp [mem_outNeighborsFinset]
  have hout2_4 : exampleOneForest₂.outNeighborsFinset 4 = {1} := by
    ext x; fin_cases x <;> simp [mem_outNeighborsFinset]
  have hcl_2 : ∀ F : Digraph (Fin 5), F.IsSink 2 → F.closedSuccessorsFinset 2 = {2} := by
    intro F hF; ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_singleton]
    exact ⟨fun h ↦ hF.eq_of_reflTransGen h, fun hx ↦ hx ▸ .refl⟩
  have hcl_3 : ∀ F : Digraph (Fin 5), F.IsSink 3 → F.closedSuccessorsFinset 3 = {3} := by
    intro F hF; ext x; simp only [mem_closedSuccessorsFinset, Finset.mem_singleton]
    exact ⟨fun h ↦ hF.eq_of_reflTransGen h, fun hx ↦ hx ▸ .refl⟩
  have hm0_1 : marginalContribVec exampleOneForest₁ v 0 = v {0, 1, 2, 3} - v {1, 3} - v {2} := by
    rw [marginalContribVec_def, ex1_f1_closed_0, hout1_0,
      Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2), ex1_f1_closed_1, hcl_2 _ hs1_2]
    ring
  have hm0_2 : marginalContribVec exampleOneForest₂ v 0 = v {0, 2} - v {2} := by
    rw [marginalContribVec_def, ex1_f2_closed_0, hout2_0, Finset.sum_singleton, hcl_2 _ hs2_2]
  have hm1_1 : marginalContribVec exampleOneForest₁ v 1 = v {1, 3} - v {3} := by
    rw [marginalContribVec_def, ex1_f1_closed_1, hout1_1, Finset.sum_singleton, hcl_3 _ hs1_3]
  have hm1_2 : marginalContribVec exampleOneForest₂ v 1 = v {1, 3} - v {3} := by
    rw [marginalContribVec_def, ex1_f2_closed_1, hout2_1, Finset.sum_singleton, hcl_3 _ hs2_3]
  have hm4_1 : marginalContribVec exampleOneForest₁ v 4 = v {4} :=
    marginalContribVec_of_isSink v hs1_4
  have hm4_2 : marginalContribVec exampleOneForest₂ v 4 = v {4, 1, 3} - v {1, 3} := by
    rw [marginalContribVec_def, ex1_f2_closed_4, hout2_4, Finset.sum_singleton, ex1_f2_closed_1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [averageForest_def, maximalSpanningOutForestFinset_exampleOneDigraph,
      Finset.card_pair exampleOneForest_ne, Finset.sum_pair exampleOneForest_ne, hm0_1, hm0_2]
    ring
  · rw [averageForest_def, maximalSpanningOutForestFinset_exampleOneDigraph,
      Finset.card_pair exampleOneForest_ne, Finset.sum_pair exampleOneForest_ne, hm1_1, hm1_2]
    ring
  · rw [averageForest_def, maximalSpanningOutForestFinset_exampleOneDigraph,
      Finset.card_pair exampleOneForest_ne, Finset.sum_pair exampleOneForest_ne,
      marginalContribVec_of_isSink v hs1_2, marginalContribVec_of_isSink v hs2_2]
    ring
  · rw [averageForest_def, maximalSpanningOutForestFinset_exampleOneDigraph,
      Finset.card_pair exampleOneForest_ne, Finset.sum_pair exampleOneForest_ne,
      marginalContribVec_of_isSink v hs1_3, marginalContribVec_of_isSink v hs2_3]
    ring
  · rw [averageForest_def, maximalSpanningOutForestFinset_exampleOneDigraph,
      Finset.card_pair exampleOneForest_ne, Finset.sum_pair exampleOneForest_ne, hm4_1, hm4_2]
    ring

/-- Under the attachment game `TuGame.attachment`, the Average Forest payoff vector on
`exampleOneDigraph` equals `(3 / 2, 1, 0, 0, 1 / 2)`. -/
theorem averageForest_exampleOneDigraph_attachment :
    averageForest exampleOneDigraph TuGame.attachment 0 = 3 / 2 ∧
      averageForest exampleOneDigraph TuGame.attachment 1 = 1 ∧
      averageForest exampleOneDigraph TuGame.attachment 2 = 0 ∧
      averageForest exampleOneDigraph TuGame.attachment 3 = 0 ∧
      averageForest exampleOneDigraph TuGame.attachment 4 = 1 / 2 := by
  have h := averageForest_exampleOneDigraph_eq TuGame.attachment
  have h0123 : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4 := by decide
  have h413 : ({4, 1, 3} : Finset (Fin 5)).card = 3 := by decide
  have h13 : ({1, 3} : Finset (Fin 5)).card = 2 := by decide
  have h02 : ({0, 2} : Finset (Fin 5)).card = 2 := by decide
  simp only [TuGame.attachment_apply, Finset.insert_nonempty, Finset.singleton_nonempty,
    ↓reduceIte, h0123, h413, h13, h02, Finset.card_singleton] at h
  norm_num at h
  exact h

end ExampleOneAndTwo

section FiveNodeDigraph

/-- The 5-vertex six-forest digraph on `Fin 5` with arcs
`{0 → 2, 1 → 2, 3 → 2, 3 → 1, 4 → 3, 0 → 3}` (representing
`{1 → 3, 2 → 3, 4 → 3, 4 → 2, 5 → 4, 1 → 4}`). -/
def fiveNodeDigraph : Digraph (Fin 5) :=
  ofArcSet {(0, 2), (1, 2), (3, 2), (3, 1), (4, 3), (0, 3)}

/-- Definitional unfolding of `fiveNodeDigraph`. -/
theorem fiveNodeDigraph_def :
    fiveNodeDigraph = ofArcSet {(0, 2), (1, 2), (3, 2), (3, 1), (4, 3), (0, 3)} := rfl

/-- Adjacency characterization for `fiveNodeDigraph`. -/
@[simp, grind =] theorem fiveNodeDigraph_adj (u v : Fin 5) :
    fiveNodeDigraph.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 2) ∨
        (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 3) ∨ (u = 0 ∧ v = 3) := by
  simp [fiveNodeDigraph_def]

private lemma fiveNodeDigraph_rank_lt {u v : Fin 5} (h : fiveNodeDigraph.Adj u v) :
    (![0, 2, 3, 1, 0] : Fin 5 → ℕ) u < (![0, 2, 3, 1, 0] : Fin 5 → ℕ) v := by
  fin_cases u <;> fin_cases v <;> simp_all

private lemma fiveNodeDigraph_transGen_rank_lt {a b : Fin 5}
    (hab : TransGen fiveNodeDigraph.Adj a b) :
    (![0, 2, 3, 1, 0] : Fin 5 → ℕ) a < (![0, 2, 3, 1, 0] : Fin 5 → ℕ) b := by
  induction hab with
  | single h => exact fiveNodeDigraph_rank_lt h
  | tail _ h ih => exact lt_trans ih (fiveNodeDigraph_rank_lt h)

/-- `fiveNodeDigraph` is directed acyclic. -/
theorem isAcyclic_fiveNodeDigraph : fiveNodeDigraph.IsAcyclic :=
  isAcyclic_of_rank_lt (![0, 2, 3, 1, 0] : Fin 5 → ℕ) fun _ _ huv ↦ fiveNodeDigraph_rank_lt huv

/-- Parameterized spanning out-forest `F_{i,j}` of `fiveNodeDigraph` with arcs
`{3 → 1, i → 3, j → 2}` (`i ∈ {0, 4}`, `j ∈ {0, 1, 3}`). -/
def fiveNodeForest (i j : Fin 5) : Digraph (Fin 5) :=
  ofArcSet {(3, 1), (i, 3), (j, 2)}

/-- Definitional unfolding of `fiveNodeForest`. -/
theorem fiveNodeForest_def (i j : Fin 5) :
    fiveNodeForest i j = ofArcSet {(3, 1), (i, 3), (j, 2)} := rfl

/-- Adjacency characterization for `fiveNodeForest`. -/
@[simp, grind =] theorem fiveNodeForest_adj (i j u v : Fin 5) :
    (fiveNodeForest i j).Adj u v ↔
      (u = 3 ∧ v = 1) ∨ (u = i ∧ v = 3) ∨ (u = j ∧ v = 2) := by
  simp [fiveNodeForest_def]

/-- Non-source vertices `{1, 2, 3}` of `fiveNodeDigraph`. -/
theorem fiveNodeDigraph_nonSourceFinset :
    fiveNodeDigraph.nonSourceFinset = {1, 2, 3} := by
  ext v
  simp only [mem_nonSourceFinset, isSource_iff, not_forall, not_not, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases v
  · exact ⟨fun ⟨u, hu⟩ ↦ by fin_cases u <;> simp at hu, fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨3, by simp⟩⟩
  · exact ⟨fun _ ↦ .inr (.inl rfl), fun _ ↦ ⟨0, by simp⟩⟩
  · exact ⟨fun _ ↦ .inr (.inr rfl), fun _ ↦ ⟨0, by simp⟩⟩
  · exact ⟨fun ⟨u, hu⟩ ↦ by fin_cases u <;> simp at hu, fun h ↦ by simp at h⟩

/-- Immediate predecessors `{3}` of vertex `1` in `fiveNodeDigraph`. -/
theorem fiveNodeDigraph_inNeighborsFinset_1 :
    fiveNodeDigraph.inNeighborsFinset 1 = {3} := by
  ext u; fin_cases u <;> simp [mem_inNeighborsFinset]

/-- Immediate predecessors `{0, 1, 3}` of vertex `2` in `fiveNodeDigraph`. -/
theorem fiveNodeDigraph_inNeighborsFinset_2 :
    fiveNodeDigraph.inNeighborsFinset 2 = {0, 1, 3} := by
  ext u; fin_cases u <;> simp [mem_inNeighborsFinset]

/-- Immediate predecessors `{0, 4}` of vertex `3` in `fiveNodeDigraph`. -/
theorem fiveNodeDigraph_inNeighborsFinset_3 :
    fiveNodeDigraph.inNeighborsFinset 3 = {0, 4} := by
  ext u; fin_cases u <;> simp [mem_inNeighborsFinset]

/-- `fiveNodeDigraph` has exactly `6` maximal spanning out-forests. -/
theorem card_maximalSpanningOutForestFinset_fiveNodeDigraph :
    fiveNodeDigraph.maximalSpanningOutForestFinset.card = 6 := by
  rw [isAcyclic_fiveNodeDigraph.card_maximalSpanningOutForestFinset,
    fiveNodeDigraph_nonSourceFinset]
  have hd1 : fiveNodeDigraph.inDegree 1 = 1 := by
    rw [← card_inNeighborsFinset, fiveNodeDigraph_inNeighborsFinset_1, Finset.card_singleton]
  have hd2 : fiveNodeDigraph.inDegree 2 = 3 := by
    rw [← card_inNeighborsFinset, fiveNodeDigraph_inNeighborsFinset_2]
    decide
  have hd3 : fiveNodeDigraph.inDegree 3 = 2 := by
    rw [← card_inNeighborsFinset, fiveNodeDigraph_inNeighborsFinset_3, Finset.card_pair (by decide)]
  rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide), hd1, hd2, hd3]
  norm_num

/-- Each `fiveNodeForest i j` with `i ∈ {0, 4}` and `j ∈ {0, 1, 3}` is a maximal spanning
out-forest of `fiveNodeDigraph`. -/
theorem fiveNodeForest_mem {i j : Fin 5} (hi : i = 0 ∨ i = 4) (hj : j = 0 ∨ j = 1 ∨ j = 3) :
    fiveNodeForest i j ∈ fiveNodeDigraph.maximalSpanningOutForestFinset := by
  rw [mem_maximalSpanningOutForestFinset,
    isAcyclic_fiveNodeDigraph.isMaximalSpanningOutForest_iff]
  have hle : fiveNodeForest i j ≤ fiveNodeDigraph := by
    intro u v huv
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      fin_cases u <;> fin_cases v <;> simp_all
  refine ⟨hle, ⟨isAcyclic_fiveNodeDigraph.anti hle, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩, fun v hv hs ↦ ?_⟩
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v <;> simp_all
  · have hns : v ∈ fiveNodeDigraph.nonSourceFinset := mem_nonSourceFinset.mpr hv
    rw [fiveNodeDigraph_nonSourceFinset] at hns
    simp only [Finset.mem_insert, Finset.mem_singleton] at hns
    rcases hns with rfl | rfl | rfl
    · exact hs 3 (by simp)
    · exact hs j (by simp)
    · exact hs i (by simp)

/-- Injectivity of `fiveNodeForest` in its parameters `(i, j)`. -/
theorem fiveNodeForest_inj {i₁ i₂ j₁ j₂ : Fin 5}
    (h : fiveNodeForest i₁ j₁ = fiveNodeForest i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi : (fiveNodeForest i₁ j₁).Adj i₁ 3 := by simp
  have hj : (fiveNodeForest i₁ j₁).Adj j₁ 2 := by simp
  rw [h] at hi hj
  simp only [fiveNodeForest_adj, Fin.reduceEq, and_false, false_or, or_false, and_true] at hi hj
  exact ⟨hi, hj⟩

/-- Distinctness of `fiveNodeForest` for distinct parameter pairs. -/
theorem fiveNodeForest_ne {i₁ j₁ i₂ j₂ : Fin 5} (h : i₁ ≠ i₂ ∨ j₁ ≠ j₂) :
    fiveNodeForest i₁ j₁ ≠ fiveNodeForest i₂ j₂ := fun heq ↦ by
  have hinj := fiveNodeForest_inj heq
  rcases h with hi | hj
  · exact hi hinj.1
  · exact hj hinj.2

/-- Equality characterization of `fiveNodeForest` in its parameters `(i, j)`. -/
@[simp] theorem fiveNodeForest_eq_iff {i₁ j₁ i₂ j₂ : Fin 5} :
    fiveNodeForest i₁ j₁ = fiveNodeForest i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fiveNodeForest_inj, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

/-- `fiveNodeDigraph.maximalSpanningOutForestFinset` consists precisely of the six forests
`fiveNodeForest i j` for `i ∈ {0, 4}` and `j ∈ {0, 1, 3}`. -/
theorem maximalSpanningOutForestFinset_fiveNodeDigraph :
    let _ := Classical.decEq (Digraph (Fin 5))
    fiveNodeDigraph.maximalSpanningOutForestFinset =
      {fiveNodeForest 0 0, fiveNodeForest 0 1, fiveNodeForest 0 3,
        fiveNodeForest 4 0, fiveNodeForest 4 1, fiveNodeForest 4 3} := by
  classical
  have hcard :
      ({fiveNodeForest 0 0, fiveNodeForest 0 1, fiveNodeForest 0 3,
          fiveNodeForest 4 0, fiveNodeForest 4 1, fiveNodeForest 4 3} :
        Finset (Digraph (Fin 5))).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by simp)]
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro F hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fiveNodeForest_mem (.inl rfl) (.inl rfl)
    · exact fiveNodeForest_mem (.inl rfl) (.inr (.inl rfl))
    · exact fiveNodeForest_mem (.inl rfl) (.inr (.inr rfl))
    · exact fiveNodeForest_mem (.inr rfl) (.inl rfl)
    · exact fiveNodeForest_mem (.inr rfl) (.inr (.inl rfl))
    · exact fiveNodeForest_mem (.inr rfl) (.inr (.inr rfl))
  · rw [hcard, card_maximalSpanningOutForestFinset_fiveNodeDigraph]

/-- Deleting `(0, 2)` leaves `averageForest` unchanged at vertex `2`. -/
theorem averageForest_fiveNodeDigraph_deleteArc_02_2 (v : TuGame (Fin 5) ℝ) :
    averageForest (fiveNodeDigraph.deleteArc 0 2) v 2 = averageForest fiveNodeDigraph v 2 := by
  have hadj : fiveNodeDigraph.Adj 0 2 := by simp
  have hnot : (2 : Fin 5) ∉ fiveNodeDigraph.strictSuccessorsFinset 2 := by
    rw [mem_strictSuccessorsFinset]
    exact isAcyclic_fiveNodeDigraph 2
  exact (averageForest_eq_deleteArc_of_localDigraph_eq isAcyclic_fiveNodeDigraph v hadj
    ((localDigraph_eq_deleteArc_iff hadj 2).mpr hnot)).symm

/-- Deleting `(3, 1)` preserves the count of `6` maximal spanning out-forests and leaves
`averageForest` unchanged at both vertices `1` and `2`. -/
theorem averageForest_fiveNodeDigraph_deleteArc_31_eq (v : TuGame (Fin 5) ℝ) :
    (fiveNodeDigraph.deleteArc 3 1).maximalSpanningOutForestFinset.card = 6 ∧
      averageForest (fiveNodeDigraph.deleteArc 3 1) v 1 = averageForest fiveNodeDigraph v 1 ∧
      averageForest (fiveNodeDigraph.deleteArc 3 1) v 2 = averageForest fiveNodeDigraph v 2 := by
  have hadj : fiveNodeDigraph.Adj 3 1 := by simp
  have hdeg : fiveNodeDigraph.inDegree 1 = 1 := by
    rw [← card_inNeighborsFinset, fiveNodeDigraph_inNeighborsFinset_1, Finset.card_singleton]
  have hcard : (fiveNodeDigraph.deleteArc 3 1).maximalSpanningOutForestFinset.card = 6 := by
    rw [card_maximalSpanningOutForestFinset_deleteArc_of_inDegree_eq_one isAcyclic_fiveNodeDigraph
      hadj hdeg, card_maximalSpanningOutForestFinset_fiveNodeDigraph]
  have h1_not : (1 : Fin 5) ∉ fiveNodeDigraph.strictSuccessorsFinset 1 := by
    rw [mem_strictSuccessorsFinset]
    exact isAcyclic_fiveNodeDigraph 1
  have h2_not : (1 : Fin 5) ∉ fiveNodeDigraph.strictSuccessorsFinset 2 := by
    rw [mem_strictSuccessorsFinset]
    intro h21
    have h12 : fiveNodeDigraph.Adj 1 2 := by simp
    exact isAcyclic_fiveNodeDigraph 1 (TransGen.head h12 h21)
  have heq1 := averageForest_eq_deleteArc_of_localDigraph_eq isAcyclic_fiveNodeDigraph v hadj
    ((localDigraph_eq_deleteArc_iff hadj 1).mpr h1_not)
  have heq2 := averageForest_eq_deleteArc_of_localDigraph_eq isAcyclic_fiveNodeDigraph v hadj
    ((localDigraph_eq_deleteArc_iff hadj 2).mpr h2_not)
  exact ⟨hcard, heq1.symm, heq2.symm⟩

/-- For `(0, 2)` in `fiveNodeDigraph`, `directCompetitors = {1, 3}`. -/
theorem directCompetitors_fiveNodeDigraph_02 :
    directCompetitors fiveNodeDigraph 0 2 = {1, 3} := by
  ext u
  fin_cases u <;> simp [mem_directCompetitors]

/-- For `(0, 2)` in `fiveNodeDigraph`, `indirectCompetitors = {0, 3, 4}`. -/
theorem indirectCompetitors_fiveNodeDigraph_02 :
    indirectCompetitors fiveNodeDigraph 0 2 = {0, 3, 4} := by
  ext u
  rw [mem_indirectCompetitors]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases u
  · exact ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨3, by decide, by simp, .single (by simp)⟩⟩
  · constructor
    · rintro ⟨k, -, hk2, h1k⟩
      have hlt := fiveNodeDigraph_transGen_rank_lt h1k
      fin_cases k <;> simp_all
    · intro h; simp at h
  · constructor
    · rintro ⟨k, -, hk2, h2k⟩
      have hlt := fiveNodeDigraph_transGen_rank_lt h2k
      fin_cases k <;> simp_all
    · intro h; simp at h
  · exact ⟨fun _ ↦ .inr (.inl rfl), fun _ ↦ ⟨1, by decide, by simp, .single (by simp)⟩⟩
  · exact ⟨fun _ ↦ .inr (.inr rfl), fun _ ↦ ⟨3, by decide, by simp, .single (by simp)⟩⟩

/-- Summary of the competitor sets and `averageForest` deletion inequalities on `fiveNodeDigraph`
when deleting `(0, 2)` for a superadditive TU game `v` (and convex `v` for players `3` and `4`). -/
theorem example_competitors_effects_fiveNodeDigraph {v : TuGame (Fin 5) ℝ}
    (hv_sup : v.IsSuperadditive) :
    (directCompetitors fiveNodeDigraph 0 2 \ indirectCompetitors fiveNodeDigraph 0 2 = {1} ∧
      (0 : Fin 5) ∈ indirectCompetitors fiveNodeDigraph 0 2 ∧
      indirectCompetitors fiveNodeDigraph 0 2 \ fiveNodeDigraph.closedPredecessorsFinset 0 =
        {3, 4} ∧
      averageForest fiveNodeDigraph v 1 ≤ averageForest (fiveNodeDigraph.deleteArc 0 2) v 1) ∧
    (v.IsConvex →
      averageForest fiveNodeDigraph v 3 ≤ averageForest (fiveNodeDigraph.deleteArc 0 2) v 3 ∧
      averageForest fiveNodeDigraph v 4 ≤ averageForest (fiveNodeDigraph.deleteArc 0 2) v 4) := by
  let S : OrgSituation (Fin 5) :=
    OrgSituation.ofDecidable fiveNodeDigraph v isAcyclic_fiveNodeDigraph hv_sup
  have hdc_sdiff :
      directCompetitors fiveNodeDigraph 0 2 \ indirectCompetitors fiveNodeDigraph 0 2 = {1} := by
    rw [directCompetitors_fiveNodeDigraph_02, indirectCompetitors_fiveNodeDigraph_02]
    decide
  have h0_ic : (0 : Fin 5) ∈ indirectCompetitors fiveNodeDigraph 0 2 := by
    rw [indirectCompetitors_fiveNodeDigraph_02]
    decide
  have hic_sdiff :
      indirectCompetitors fiveNodeDigraph 0 2 \ fiveNodeDigraph.closedPredecessorsFinset 0 =
        {3, 4} := by
    have hcp0 : fiveNodeDigraph.closedPredecessorsFinset 0 = {0} := by
      ext x
      simp only [mem_closedPredecessorsFinset, Finset.mem_singleton]
      constructor
      · intro hx0
        rcases reflTransGen_iff_eq_or_transGen.mp hx0 with rfl | hxtr
        · rfl
        · have hlt := fiveNodeDigraph_transGen_rank_lt hxtr
          fin_cases x <;> simp at hlt
      · rintro rfl; exact .refl
    rw [indirectCompetitors_fiveNodeDigraph_02, hcp0]
    decide
  have hadj02 : fiveNodeDigraph.Adj 0 2 := by simp
  have h1_le :
      averageForest fiveNodeDigraph v 1 ≤ averageForest (fiveNodeDigraph.deleteArc 0 2) v 1 := by
    have h1_not : ∀ j ∈ fiveNodeDigraph.inNeighborsFinset 2,
        (1 : Fin 5) ∉ fiveNodeDigraph.strictPredecessorsFinset j := by
      intro j hj h1j
      rw [fiveNodeDigraph_inNeighborsFinset_2] at hj
      have hlt := fiveNodeDigraph_transGen_rank_lt (mem_strictPredecessorsFinset.mp h1j)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> exact absurd hlt (by decide)
    have hres := averageForest_le_deleteArc_of_mem_directCompetitors S hadj02
      (mem_directCompetitors.mpr ⟨by decide, by simp [S]⟩) h1_not
    rwa [OrgSituation.averageForest_def] at hres
  refine ⟨⟨hdc_sdiff, h0_ic, hic_sdiff, h1_le⟩, fun hv_conv ↦ ⟨?_, ?_⟩⟩
  · have h3_mem : (3 : Fin 5) ∈
        indirectCompetitors S.digraph 0 2 \ S.digraph.closedPredecessorsFinset 0 := by
      simp only [S, OrgSituation.ofDecidable_digraph]
      rw [hic_sdiff]
      decide
    have hres := averageForest_le_deleteArc_of_mem_indirectCompetitors S hv_conv hadj02 h3_mem
    rwa [OrgSituation.averageForest_def] at hres
  · have h4_mem : (4 : Fin 5) ∈
        indirectCompetitors S.digraph 0 2 \ S.digraph.closedPredecessorsFinset 0 := by
      simp only [S, OrgSituation.ofDecidable_digraph]
      rw [hic_sdiff]
      decide
    have hres := averageForest_le_deleteArc_of_mem_indirectCompetitors S hv_conv hadj02 h4_mem
    rwa [OrgSituation.averageForest_def] at hres

end FiveNodeDigraph

end Papers.arxiv_2508_00181
