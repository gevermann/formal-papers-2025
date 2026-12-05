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

public import Papers.arxiv_2508_00181.ForestEnumeration
public import Papers.arxiv_2508_00181.LocalDigraph
public import Papers.arxiv_2508_00181.LocalInvariance

import Mathlib.Tactic.Positivity

/-!
# Direct, Indirect, and Cycle-Free Effects of Deleting Reporting Relationships

This module completes the analysis of arc deletion for the Average Forest (`averageForest`)
leadership measure in hierarchical organisational structures:

1. **Direct effects under superadditivity**:
   `averageForest_le_deleteArc_of_mem_directCompetitors` and `averageForest_deleteArc_le_self`,
   comparing `averageForest` before and after deleting `(i₀, j₀)` for non-conflicted direct
   competitors and for `i₀` itself.
2. **Indirect effects under convexity and the cycle-free dichotomy**:
   `averageForest_le_deleteArc_of_isConvex_of_notMem_closedPredecessors`,
   `averageForest_le_deleteArc_of_mem_indirectCompetitors`,
   `averageForest_le_deleteArc_of_mem_directCompetitors_of_isConvex`,
   `averageForest_deleteArc_le_of_mem_strictPredecessors_repaired`,
   `not_averageForest_deleteArc_le_of_strictPred_mem_dc`, competitor disjointness lemmas for
   oriented forests (`D.IsOrientedForest`), `strictPredecessorsFinset_eq_of_adj`, and the
   resulting positional trichotomy `averageForest_trichotomy_of_isOrientedForest`.

## Main declarations

- `Papers.arxiv_2508_00181.averageForest_le_deleteArc_of_mem_directCompetitors`,
  `Papers.arxiv_2508_00181.averageForest_deleteArc_le_self`
- `Papers.arxiv_2508_00181.averageForest_le_deleteArc_of_isConvex_of_notMem_closedPredecessors`,
  `Papers.arxiv_2508_00181.averageForest_le_deleteArc_of_mem_indirectCompetitors`,
  `Papers.arxiv_2508_00181.averageForest_le_deleteArc_of_mem_directCompetitors_of_isConvex`,
  `Papers.arxiv_2508_00181.averageForest_deleteArc_le_of_mem_strictPredecessors_repaired`,
  `Papers.arxiv_2508_00181.not_averageForest_deleteArc_le_of_strictPred_mem_dc`,
  `Papers.arxiv_2508_00181.not_mem_indirectCompetitors_of_isOrientedForest`,
  `Papers.arxiv_2508_00181.disjoint_closedPredecessorsFinset_directCompetitors`,
  `Papers.arxiv_2508_00181.disjoint_closedPredecessorsFinset_indirectCompetitors`,
  `Papers.arxiv_2508_00181.strictPredecessorsFinset_eq_of_adj`,
  `Papers.arxiv_2508_00181.averageForest_trichotomy_of_isOrientedForest`,
  `Papers.arxiv_2508_00181.exists_isOrientedForest_arcDeletion_witness`

## Source correspondence

Anchored to `Productivity.tex` (`arXiv:2508.00181`, Section 5):

- `\label{direct-competitors-effect}` (L963–1065):
  `averageForest_le_deleteArc_of_mem_directCompetitors`, `averageForest_deleteArc_le_self`.
- `\label{indirect-competitors-effect}`, Remark (L1081), and cycle-free remark (L1069–1163):
  `averageForest_le_deleteArc_of_isConvex_of_notMem_closedPredecessors`,
  `averageForest_le_deleteArc_of_mem_indirectCompetitors`,
  `averageForest_le_deleteArc_of_mem_directCompetitors_of_isConvex`,
  `averageForest_deleteArc_le_of_mem_strictPredecessors_repaired`,
  `not_averageForest_deleteArc_le_of_strictPred_mem_dc`,
  `not_mem_indirectCompetitors_of_isOrientedForest`,
  `disjoint_closedPredecessorsFinset_directCompetitors`,
  `disjoint_closedPredecessorsFinset_indirectCompetitors`,
  `strictPredecessorsFinset_eq_of_adj`,
  `averageForest_trichotomy_of_isOrientedForest`.

## Formalization Notes

1. **Indirect subordinate reduction effect (L1076)**: the hypothesis
   $k \in P_\Gamma(i_0) \setminus IC(i_0, j_0)$ omits $k \notin DC(i_0, j_0)$; on the 3-vertex
   transitive tournament `{(0, 1), (1, 2), (0, 2)}` with `TuGame.attachment`, deleting `(1, 2)`
   has `0 ∈ P(1) \ IC(1, 2)` and `1 ∉ IC(1, 2)`, yet strictly increases `AF_0` from `3 / 2` to
   `2`. `averageForest_deleteArc_le_of_mem_strictPredecessors_repaired` adds `k ∉ DC(i₀, j₀)`.
2. **Remark on direct competitors (L1081)**: the prose cites condition `(iv)` when generalizing
   `(i)` to direct competitors that are predecessors of other direct competitors; this is
   indirect competition reduction `(iii)`
   (`averageForest_le_deleteArc_of_mem_directCompetitors_of_isConvex`).
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation GameTheory

section SharedHelpers

private lemma mem_nonSourceFinset_of_adj'' {N : Type*} [Fintype N] {D : Digraph N}
    {u v : N} (huv : D.Adj u v) : v ∈ D.nonSourceFinset :=
  mem_nonSourceFinset.mpr fun hs ↦ hs u huv

private lemma two_le_inDegree_of_adj_ne {N : Type*} [Fintype N]
    {D : Digraph N} {p i₀ j₀ : N} (hp : D.Adj p j₀) (hi₀ : D.Adj i₀ j₀) (hne : p ≠ i₀) :
    2 ≤ D.inDegree j₀ := by
  classical
  rw [← card_inNeighborsFinset]
  have hsub : {p, i₀} ⊆ D.inNeighborsFinset j₀ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_inNeighborsFinset.mpr ‹_›
  calc
    2 = ({p, i₀} : Finset N).card := (Finset.card_pair hne).symm
    _ ≤ (D.inNeighborsFinset j₀).card := Finset.card_le_card hsub

private lemma fiber_avg_le_erase_of_subset {α : Type*} [DecidableEq α]
    {U B : Finset α} {i₀ : α} (hi₀ : i₀ ∈ U) (hU : 2 ≤ U.card)
    (hBU : B ⊆ U.erase i₀) {M : α → ℝ} {M₀ : ℝ}
    (hconst : ∀ p ∈ U \ B, M p = M₀) (hle : ∀ p ∈ B, M₀ ≤ M p) :
    (U.card : ℝ)⁻¹ * ∑ p ∈ U, M p ≤
      ((U.erase i₀).card : ℝ)⁻¹ * ∑ p ∈ U.erase i₀, M p := by
  let U' := U.erase i₀
  have hBsubU : B ⊆ U := hBU.trans (Finset.erase_subset i₀ U)
  have hU'_card : U'.card + 1 = U.card := Finset.card_erase_add_one hi₀
  have hU_pos : (0 : ℝ) < U.card := by positivity
  have hU'_pos : (0 : ℝ) < U'.card := by
    have hpos : 0 < U'.card := by omega
    exact Nat.cast_pos.mpr hpos
  have hsplit_U : ∑ p ∈ U, M p = (U.card : ℝ) * M₀ + ∑ p ∈ B, (M p - M₀) := by
    have hdiff : ∑ p ∈ U, (M p - M₀) = ∑ p ∈ B, (M p - M₀) := by
      rw [← Finset.sum_sdiff hBsubU]
      have hz : ∑ p ∈ U \ B, (M p - M₀) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ sub_eq_zero.mpr (hconst p hp)
      rw [hz, zero_add]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hdiff
    linarith
  have hsplit_U' : ∑ p ∈ U', M p = (U'.card : ℝ) * M₀ + ∑ p ∈ B, (M p - M₀) := by
    have hdiff : ∑ p ∈ U', (M p - M₀) = ∑ p ∈ B, (M p - M₀) := by
      rw [← Finset.sum_sdiff hBU]
      have hz : ∑ p ∈ U' \ B, (M p - M₀) = 0 :=
        Finset.sum_eq_zero fun p hp ↦
          sub_eq_zero.mpr (hconst p (Finset.mem_sdiff.mpr
            ⟨Finset.erase_subset i₀ U (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩))
      rw [hz, zero_add]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hdiff
    linarith
  have hLHS : (U.card : ℝ)⁻¹ * ∑ p ∈ U, M p =
      M₀ + (U.card : ℝ)⁻¹ * ∑ p ∈ B, (M p - M₀) := by
    rw [hsplit_U, mul_add, ← mul_assoc, inv_mul_cancel₀ hU_pos.ne', one_mul]
  have hRHS : (U'.card : ℝ)⁻¹ * ∑ p ∈ U', M p =
      M₀ + (U'.card : ℝ)⁻¹ * ∑ p ∈ B, (M p - M₀) := by
    rw [hsplit_U', mul_add, ← mul_assoc, inv_mul_cancel₀ hU'_pos.ne', one_mul]
  have hsum_nonneg : 0 ≤ ∑ p ∈ B, (M p - M₀) :=
    Finset.sum_nonneg fun p hp ↦ sub_nonneg.mpr (hle p hp)
  have hinv_le : (U.card : ℝ)⁻¹ ≤ (U'.card : ℝ)⁻¹ :=
    inv_anti₀ hU'_pos (Nat.cast_le.mpr Finset.card_erase_le)
  rw [hLHS, hRHS]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hinv_le hsum_nonneg) M₀

private lemma fiber_erase_avg_le_of_eq_on_erase {α : Type*} [DecidableEq α]
    {U : Finset α} {i₀ : α} (hi₀ : i₀ ∈ U) (hU : 2 ≤ U.card)
    {M : α → ℝ} {M₀ : ℝ}
    (hconst : ∀ p ∈ U.erase i₀, M p = M₀) (hle : M₀ ≤ M i₀) :
    ((U.erase i₀).card : ℝ)⁻¹ * ∑ p ∈ U.erase i₀, M p ≤
      (U.card : ℝ)⁻¹ * ∑ p ∈ U, M p := by
  let U' := U.erase i₀
  have hU'_card : U'.card + 1 = U.card := Finset.card_erase_add_one hi₀
  have hU_pos : (0 : ℝ) < U.card := by positivity
  have hU'_pos : (0 : ℝ) < U'.card := by
    have hpos : 0 < U'.card := by omega
    exact Nat.cast_pos.mpr hpos
  have hsum_U' : ∑ p ∈ U', M p = (U'.card : ℝ) * M₀ := by
    calc
      ∑ p ∈ U', M p = ∑ _p ∈ U', M₀ := Finset.sum_congr rfl fun p hp ↦ hconst p hp
      _ = (U'.card : ℝ) * M₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hLHS : (U'.card : ℝ)⁻¹ * ∑ p ∈ U', M p = M₀ := by
    rw [hsum_U', ← mul_assoc, inv_mul_cancel₀ hU'_pos.ne', one_mul]
  have hsum_U : ∑ p ∈ U, M p = (U.card : ℝ) * M₀ + (M i₀ - M₀) := by
    have hsplit : ∑ p ∈ U, M p = M i₀ + ∑ p ∈ U', M p := (Finset.add_sum_erase U M hi₀).symm
    have hcast : (U.card : ℝ) = (U'.card : ℝ) + 1 := by exact_mod_cast hU'_card.symm
    rw [hsplit, hsum_U', hcast]
    ring
  have hRHS : (U.card : ℝ)⁻¹ * ∑ p ∈ U, M p = M₀ + (U.card : ℝ)⁻¹ * (M i₀ - M₀) := by
    rw [hsum_U, mul_add, ← mul_assoc, inv_mul_cancel₀ hU_pos.ne', one_mul]
  rw [hLHS, hRHS]
  have hnonneg : 0 ≤ (U.card : ℝ)⁻¹ * (M i₀ - M₀) :=
    mul_nonneg (inv_nonneg.mpr hU_pos.le) (sub_nonneg.mpr hle)
  linarith

private lemma averageForest_le_deleteArc_of_fiber_le {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) (v : TuGame N ℝ) {i₀ j₀ k : N}
    (hadj : D.Adj i₀ j₀) (hdeg : 2 ≤ D.inDegree j₀)
    (hfiber : ∀ g : ParentChoiceFinRest D j₀,
      ((D.inNeighborsFinset j₀).card : ℝ)⁻¹ *
          ∑ p ∈ D.inNeighborsFinset j₀,
            marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k ≤
        (((D.inNeighborsFinset j₀).erase i₀).card : ℝ)⁻¹ *
          ∑ p ∈ (D.inNeighborsFinset j₀).erase i₀,
            marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k) :
    averageForest D v k ≤ averageForest (D.deleteArc i₀ j₀) v k := by
  have hj₀ : j₀ ∈ D.nonSourceFinset := mem_nonSourceFinset_of_adj'' hadj
  rw [averageForest_def, averageForest_def,
    avg_maximalSpanningOutForestFinset_split_at hD hj₀,
    avg_maximalSpanningOutForestFinset_deleteArc_split_at hD hadj hdeg]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hfiber g)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma averageForest_deleteArc_le_of_fiber_le {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) (v : TuGame N ℝ) {i₀ j₀ k : N}
    (hadj : D.Adj i₀ j₀) (hdeg : 2 ≤ D.inDegree j₀)
    (hfiber : ∀ g : ParentChoiceFinRest D j₀,
      (((D.inNeighborsFinset j₀).erase i₀).card : ℝ)⁻¹ *
          ∑ p ∈ (D.inNeighborsFinset j₀).erase i₀,
            marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k ≤
        ((D.inNeighborsFinset j₀).card : ℝ)⁻¹ *
          ∑ p ∈ D.inNeighborsFinset j₀,
            marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k) :
    averageForest (D.deleteArc i₀ j₀) v k ≤ averageForest D v k := by
  have hj₀ : j₀ ∈ D.nonSourceFinset := mem_nonSourceFinset_of_adj'' hadj
  rw [averageForest_def, averageForest_def,
    avg_maximalSpanningOutForestFinset_split_at hD hj₀,
    avg_maximalSpanningOutForestFinset_deleteArc_split_at hD hadj hdeg]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hfiber g)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma averageForest_deleteArc_le_of_inDegree_eq_one_of_fiber_le {N : Type*} [Fintype N]
    [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) (v : TuGame N ℝ) {i₀ j₀ k : N}
    (hadj : D.Adj i₀ j₀) (hdeg : D.inDegree j₀ = 1)
    (hfiber : ∀ g : ParentChoiceFinRest D j₀,
      marginalContribVec (ofParentChoiceFinRest g) v k ≤
        marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(i₀, j₀)}) v k) :
    averageForest (D.deleteArc i₀ j₀) v k ≤ averageForest D v k := by
  rw [averageForest_def, averageForest_def,
    avg_maximalSpanningOutForestFinset_of_inDegree_eq_one hD hadj hdeg,
    avg_maximalSpanningOutForestFinset_deleteArc_of_inDegree_eq_one hD hadj hdeg]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hfiber g)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma not_reflTransGen_j₀_of_adj {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) {j₀ p : N} (hp : D.Adj p j₀)
    (g : ParentChoiceFinRest D j₀) :
    ¬ ReflTransGen (ofParentChoiceFinRest g).Adj j₀ p := by
  intro hjp
  have hjpD : ReflTransGen D.Adj j₀ p := ReflTransGen.mono (ofParentChoiceFinRest_le g) _ _ hjp
  exact hD j₀ (TransGen.tail' hjpD hp)

private lemma marginalContribVec_le_sup_singleton_self {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) {j₀ k : N} (g : ParentChoiceFinRest D j₀)
    (hk : D.Adj k j₀) {v : TuGame N ℝ} (hv : v.IsSuperadditive) :
    marginalContribVec (ofParentChoiceFinRest g) v k ≤
      marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(k, j₀)}) v k := by
  let F₀ := ofParentChoiceFinRest g
  let Fk := F₀ ⊔ ofArcSet {(k, j₀)}
  have hF₀ : F₀.IsOutForest := isOutForest_ofParentChoiceFinRest hD g
  have hj₀ : F₀.IsSource j₀ := isSource_ofParentChoiceFinRest_self g
  have hnk : ¬ ReflTransGen F₀.Adj j₀ k := not_reflTransGen_j₀_of_adj hD hk g
  have hk_mem : k ∈ F₀.closedSuccessorsFinset k := self_mem_closedSuccessorsFinset F₀ k
  have hdisj : Disjoint (F₀.closedSuccessorsFinset k) (F₀.closedSuccessorsFinset j₀) :=
    hF₀.disjoint_closedSuccessorsFinset_of_mem hj₀ hnk hk_mem
  have hclosed_k : Fk.closedSuccessorsFinset k =
      F₀.closedSuccessorsFinset k ∪ F₀.closedSuccessorsFinset j₀ :=
    closedSuccessorsFinset_sup_singleton_of_mem hk_mem
  have hclosed_j₀ : Fk.closedSuccessorsFinset j₀ = F₀.closedSuccessorsFinset j₀ := by
    refine closedSuccessorsFinset_sup_singleton_of_notMem ?_
    rw [mem_closedSuccessorsFinset]
    exact hnk
  have hout_k : Fk.outNeighborsFinset k = insert j₀ (F₀.outNeighborsFinset k) :=
    outNeighborsFinset_sup_singleton_eq F₀ k j₀
  have hj₀_not_out : j₀ ∉ F₀.outNeighborsFinset k := by
    rw [mem_outNeighborsFinset]
    exact fun hkj ↦ hj₀ k hkj
  have hsum_out : ∑ j ∈ Fk.outNeighborsFinset k, v (Fk.closedSuccessorsFinset j) =
      v (F₀.closedSuccessorsFinset j₀) +
        ∑ j ∈ F₀.outNeighborsFinset k, v (F₀.closedSuccessorsFinset j) := by
    rw [hout_k, Finset.sum_insert hj₀_not_out, hclosed_j₀]
    congr 1
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hkc_not : k ∉ F₀.closedSuccessorsFinset c := by
      rw [mem_closedSuccessorsFinset]
      intro hck
      exact hF₀.isAcyclic k (TransGen.head' (mem_outNeighborsFinset.mp hc) hck)
    rw [closedSuccessorsFinset_sup_singleton_of_notMem hkc_not]
  have hsup : v (F₀.closedSuccessorsFinset k) + v (F₀.closedSuccessorsFinset j₀) ≤
      v (F₀.closedSuccessorsFinset k ∪ F₀.closedSuccessorsFinset j₀) := hv hdisj
  rw [marginalContribVec_def, marginalContribVec_def, hclosed_k, hsum_out]
  linarith

private lemma marginalContribVec_le_sup_singleton_of_mem {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hD : D.IsAcyclic) {j₀ p k : N} (g : ParentChoiceFinRest D j₀)
    (hp : D.Adj p j₀) (hkp : p ∈ (ofParentChoiceFinRest g).closedSuccessorsFinset k)
    (hne : p ≠ k) {v : TuGame N ℝ} (hv : v.IsConvex) :
    marginalContribVec (ofParentChoiceFinRest g) v k ≤
      marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k := by
  let F₀ := ofParentChoiceFinRest g
  let Fp := F₀ ⊔ ofArcSet {(p, j₀)}
  have hF₀ : F₀.IsOutForest := isOutForest_ofParentChoiceFinRest hD g
  have hj₀ : F₀.IsSource j₀ := isSource_ofParentChoiceFinRest_self g
  have hnp : ¬ ReflTransGen F₀.Adj j₀ p := not_reflTransGen_j₀_of_adj hD hp g
  have hkp_tr : TransGen F₀.Adj k p := by
    rcases reflTransGen_iff_eq_or_transGen.mp (mem_closedSuccessorsFinset.mp hkp) with rfl | htr
    · exact absurd rfl hne
    · exact htr
  obtain ⟨c, ⟨hkc, hcp⟩, huniq⟩ := hF₀.existsUnique_adj_reflTransGen hkp_tr
  have hc_out : c ∈ F₀.outNeighborsFinset k := mem_outNeighborsFinset.mpr hkc
  have hcp_mem : p ∈ F₀.closedSuccessorsFinset c := mem_closedSuccessorsFinset.mpr hcp
  have hdisj : Disjoint (F₀.closedSuccessorsFinset k) (F₀.closedSuccessorsFinset j₀) :=
    hF₀.disjoint_closedSuccessorsFinset_of_mem hj₀ hnp hkp
  have hclosed_k : Fp.closedSuccessorsFinset k =
      F₀.closedSuccessorsFinset k ∪ F₀.closedSuccessorsFinset j₀ :=
    closedSuccessorsFinset_sup_singleton_of_mem hkp
  have hclosed_c : Fp.closedSuccessorsFinset c =
      F₀.closedSuccessorsFinset c ∪ F₀.closedSuccessorsFinset j₀ :=
    closedSuccessorsFinset_sup_singleton_of_mem hcp_mem
  have hout_k : Fp.outNeighborsFinset k = F₀.outNeighborsFinset k :=
    outNeighborsFinset_sup_singleton_of_ne F₀ hne.symm
  have hsum_F₀ : ∑ j ∈ F₀.outNeighborsFinset k, v (F₀.closedSuccessorsFinset j) =
      v (F₀.closedSuccessorsFinset c) +
        ∑ j ∈ (F₀.outNeighborsFinset k).erase c, v (F₀.closedSuccessorsFinset j) :=
    (Finset.add_sum_erase _ _ hc_out).symm
  have hsum_Fp : ∑ j ∈ Fp.outNeighborsFinset k, v (Fp.closedSuccessorsFinset j) =
      v (F₀.closedSuccessorsFinset c ∪ F₀.closedSuccessorsFinset j₀) +
        ∑ j ∈ (F₀.outNeighborsFinset k).erase c, v (F₀.closedSuccessorsFinset j) := by
    rw [hout_k, ← Finset.add_sum_erase _ (fun j ↦ v (Fp.closedSuccessorsFinset j)) hc_out,
      hclosed_c]
    congr 1
    refine Finset.sum_congr rfl fun c' hc' ↦ ?_
    have hc'_not : p ∉ F₀.closedSuccessorsFinset c' := by
      intro hc'p
      have heq : c' = c := huniq c'
        ⟨mem_outNeighborsFinset.mp (Finset.mem_of_mem_erase hc'),
          mem_closedSuccessorsFinset.mp hc'p⟩
      exact Finset.ne_of_mem_erase hc' heq
    rw [closedSuccessorsFinset_sup_singleton_of_notMem hc'_not]
  have hsub : F₀.closedSuccessorsFinset c ⊆ F₀.closedSuccessorsFinset k := by
    intro w hw
    rw [mem_closedSuccessorsFinset] at hw ⊢
    exact .head hkc hw
  have hconv := hv.sub_le_sub_of_subset hsub hdisj
  rw [marginalContribVec_def, marginalContribVec_def, hclosed_k, hsum_F₀, hsum_Fp]
  linarith

private lemma marginalContribVec_le_sup_singleton_of_mem_or_self {N : Type*} [Fintype N]
    [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) {j₀ p k : N}
    (g : ParentChoiceFinRest D j₀) (hp : D.Adj p j₀)
    (hkp : p ∈ (ofParentChoiceFinRest g).closedSuccessorsFinset k) {v : TuGame N ℝ}
    (hv : v.IsConvex) :
    marginalContribVec (ofParentChoiceFinRest g) v k ≤
      marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k := by
  by_cases hpk : p = k
  · subst hpk
    exact marginalContribVec_le_sup_singleton_self hD g hp hv.isSuperadditive
  · exact marginalContribVec_le_sup_singleton_of_mem hD g hp hkp hpk hv

end SharedHelpers

section DirectEffects

/-- **Direct competition reduction effect**: under superadditivity, deleting `(i₀, j₀)` cannot
decrease `averageForest` for a direct competitor `i_k ∈ directCompetitors S.digraph i₀ j₀` that
is not a strict predecessor of any immediate predecessor of `j₀`. -/
theorem averageForest_le_deleteArc_of_mem_directCompetitors {N : Type*} [Fintype N] [DecidableEq N]
    (S : OrgSituation N) {i₀ j₀ i_k : N} (hadj : S.digraph.Adj i₀ j₀)
    (hik : i_k ∈ directCompetitors S.digraph i₀ j₀)
    (hnot : ∀ j ∈ S.digraph.inNeighborsFinset j₀,
      i_k ∉ S.digraph.strictPredecessorsFinset j) :
    S.averageForest i_k ≤ averageForest (S.digraph.deleteArc i₀ j₀) S.game i_k := by
  let D := S.digraph
  obtain ⟨hne, hik_adj⟩ := mem_directCompetitors.mp hik
  have hdeg : 2 ≤ D.inDegree j₀ := two_le_inDegree_of_adj_ne hik_adj hadj hne
  have hi₀_mem : i₀ ∈ D.inNeighborsFinset j₀ := mem_inNeighborsFinset.mpr hadj
  have hik_mem : i_k ∈ D.inNeighborsFinset j₀ := mem_inNeighborsFinset.mpr hik_adj
  have hU : 2 ≤ (D.inNeighborsFinset j₀).card := by rwa [card_inNeighborsFinset]
  rw [OrgSituation.averageForest_def]
  refine averageForest_le_deleteArc_of_fiber_le S.acyclic S.game hadj hdeg fun g ↦ ?_
  let M : N → ℝ := fun p ↦
    marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) S.game i_k
  let M₀ : ℝ := marginalContribVec (ofParentChoiceFinRest g) S.game i_k
  have hconst : ∀ p ∈ D.inNeighborsFinset j₀ \ {i_k}, M p = M₀ := by
    intro p hp
    obtain ⟨hp_in, hp_ne⟩ := Finset.mem_sdiff.mp hp
    have hnot_closed : p ∉ (ofParentChoiceFinRest g).closedSuccessorsFinset i_k := by
      intro hkp
      rcases reflTransGen_iff_eq_or_transGen.mp (mem_closedSuccessorsFinset.mp hkp) with
          heq | htr
      · exact hp_ne (Finset.mem_singleton.mpr heq)
      · exact hnot p hp_in (mem_strictPredecessorsFinset.mpr
          (TransGen.mono (ofParentChoiceFinRest_le g) _ _ htr))
    exact marginalContribVec_sup_singleton_eq_of_notMem g S.game hnot_closed
  have hle : ∀ p ∈ ({i_k} : Finset N), M₀ ≤ M p := by
    intro p hp
    rw [Finset.mem_singleton.mp hp]
    exact marginalContribVec_le_sup_singleton_self S.acyclic g hik_adj S.isSuperadditive
  have hB : ({i_k} : Finset N) ⊆ (D.inNeighborsFinset j₀).erase i₀ :=
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, hik_mem⟩)
  exact fiber_avg_le_erase_of_subset hi₀_mem hU hB hconst hle

/-- **Direct subordinate reduction effect**: under superadditivity, if `i₀` is not an indirect
competitor of itself over `j₀`, deleting `(i₀, j₀)` cannot increase `averageForest` at `i₀`. -/
theorem averageForest_deleteArc_le_self {N : Type*} [Fintype N] [DecidableEq N]
    (S : OrgSituation N) {i₀ j₀ : N} (hadj : S.digraph.Adj i₀ j₀)
    (hnot : i₀ ∉ indirectCompetitors S.digraph i₀ j₀) :
    averageForest (S.digraph.deleteArc i₀ j₀) S.game i₀ ≤ S.averageForest i₀ := by
  let D := S.digraph
  rw [OrgSituation.averageForest_def]
  have hj₀_pos : 1 ≤ D.inDegree j₀ := by
    rw [← card_inNeighborsFinset]
    exact Finset.card_pos.mpr ⟨i₀, mem_inNeighborsFinset.mpr hadj⟩
  rcases eq_or_lt_of_le hj₀_pos with h1 | hgt1
  · refine averageForest_deleteArc_le_of_inDegree_eq_one_of_fiber_le
      S.acyclic S.game hadj h1.symm fun g ↦ ?_
    exact marginalContribVec_le_sup_singleton_self S.acyclic g hadj S.isSuperadditive
  · have hdeg : 2 ≤ D.inDegree j₀ := hgt1
    have hi₀_mem : i₀ ∈ D.inNeighborsFinset j₀ := mem_inNeighborsFinset.mpr hadj
    have hU : 2 ≤ (D.inNeighborsFinset j₀).card := by rwa [card_inNeighborsFinset]
    refine averageForest_deleteArc_le_of_fiber_le S.acyclic S.game hadj hdeg fun g ↦ ?_
    let M : N → ℝ := fun p ↦
      marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) S.game i₀
    let M₀ : ℝ := marginalContribVec (ofParentChoiceFinRest g) S.game i₀
    have hconst : ∀ p ∈ (D.inNeighborsFinset j₀).erase i₀, M p = M₀ := by
      intro p hp
      obtain ⟨hp_ne, hp_adj⟩ := Finset.mem_erase.mp hp
      have hnot_closed : p ∉ (ofParentChoiceFinRest g).closedSuccessorsFinset i₀ := by
        intro hi₀p
        rcases reflTransGen_iff_eq_or_transGen.mp (mem_closedSuccessorsFinset.mp hi₀p) with
            heq | htr
        · exact hp_ne heq
        · exact hnot (mem_indirectCompetitors.mpr
            ⟨p, hp_ne, mem_inNeighborsFinset.mp hp_adj,
              TransGen.mono (ofParentChoiceFinRest_le g) _ _ htr⟩)
      exact marginalContribVec_sup_singleton_eq_of_notMem g S.game hnot_closed
    have hle : M₀ ≤ M i₀ :=
      marginalContribVec_le_sup_singleton_self S.acyclic g hadj S.isSuperadditive
    exact fiber_erase_avg_le_of_eq_on_erase hi₀_mem hU hconst hle

end DirectEffects

section IndirectEffectsAndCycleFree

/-- Under convexity, if `2 ≤ D.inDegree j₀` and `k` is not a closed predecessor of `i₀`,
deleting `(i₀, j₀)` cannot decrease `averageForest` at `k`. -/
theorem averageForest_le_deleteArc_of_isConvex_of_notMem_closedPredecessors {N : Type*}
    [Fintype N] [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) {v : TuGame N ℝ}
    (hv : v.IsConvex) {i₀ j₀ k : N} (hadj : D.Adj i₀ j₀) (hdeg : 2 ≤ D.inDegree j₀)
    (hk : k ∉ D.closedPredecessorsFinset i₀) :
    averageForest D v k ≤ averageForest (D.deleteArc i₀ j₀) v k := by
  have hi₀_mem : i₀ ∈ D.inNeighborsFinset j₀ := mem_inNeighborsFinset.mpr hadj
  have hU : 2 ≤ (D.inNeighborsFinset j₀).card := by rwa [card_inNeighborsFinset]
  refine averageForest_le_deleteArc_of_fiber_le hD v hadj hdeg fun g ↦ ?_
  let M : N → ℝ := fun p ↦
    marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) v k
  let M₀ : ℝ := marginalContribVec (ofParentChoiceFinRest g) v k
  let B : Finset N :=
    ((D.inNeighborsFinset j₀).erase i₀).filter
      fun p ↦ p ∈ (ofParentChoiceFinRest g).closedSuccessorsFinset k
  have hi₀_not_closed : i₀ ∉ (ofParentChoiceFinRest g).closedSuccessorsFinset k := by
    intro hki₀
    rw [mem_closedSuccessorsFinset] at hki₀
    exact hk (mem_closedPredecessorsFinset.mpr
      (ReflTransGen.mono (ofParentChoiceFinRest_le g) _ _ hki₀))
  have hconst : ∀ p ∈ D.inNeighborsFinset j₀ \ B, M p = M₀ := by
    intro p hp
    obtain ⟨hp_in, hp_not_B⟩ := Finset.mem_sdiff.mp hp
    have hnot_closed : p ∉ (ofParentChoiceFinRest g).closedSuccessorsFinset k := by
      by_cases hpi₀ : p = i₀
      · exact hpi₀ ▸ hi₀_not_closed
      · intro hkp
        exact hp_not_B (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hpi₀, hp_in⟩, hkp⟩)
    exact marginalContribVec_sup_singleton_eq_of_notMem g v hnot_closed
  have hle : ∀ p ∈ B, M₀ ≤ M p := by
    intro p hp
    obtain ⟨hp_er, hkp⟩ := Finset.mem_filter.mp hp
    have hp_adj : D.Adj p j₀ := mem_inNeighborsFinset.mp (Finset.mem_of_mem_erase hp_er)
    exact marginalContribVec_le_sup_singleton_of_mem_or_self hD g hp_adj hkp hv
  exact fiber_avg_le_erase_of_subset hi₀_mem hU (Finset.filter_subset _ _) hconst hle

/-- **Indirect competition reduction effect**: under convexity, deleting `(i₀, j₀)` cannot
decrease `averageForest` for any `k ∈ indirectCompetitors S.digraph i₀ j₀ \
S.digraph.closedPredecessorsFinset i₀`. -/
theorem averageForest_le_deleteArc_of_mem_indirectCompetitors {N : Type*} [Fintype N]
    [DecidableEq N] (S : OrgSituation N) (hv : S.game.IsConvex) {i₀ j₀ k : N}
    (hadj : S.digraph.Adj i₀ j₀)
    (hk : k ∈ indirectCompetitors S.digraph i₀ j₀ \ S.digraph.closedPredecessorsFinset i₀) :
    S.averageForest k ≤ averageForest (S.digraph.deleteArc i₀ j₀) S.game k := by
  obtain ⟨hk_ic, hk_not⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨p, hp_ne, hp_adj, -⟩ := mem_indirectCompetitors.mp hk_ic
  have hdeg : 2 ≤ S.digraph.inDegree j₀ := two_le_inDegree_of_adj_ne hp_adj hadj hp_ne
  rw [OrgSituation.averageForest_def]
  exact averageForest_le_deleteArc_of_isConvex_of_notMem_closedPredecessors
    S.acyclic hv hadj hdeg hk_not

/-- Under convexity, deleting `(i₀, j₀)` cannot decrease `averageForest` for any direct competitor
`k ∈ directCompetitors S.digraph i₀ j₀ \ S.digraph.closedPredecessorsFinset i₀`, even when `k` is
also a strict predecessor of other direct competitors. -/
theorem averageForest_le_deleteArc_of_mem_directCompetitors_of_isConvex {N : Type*} [Fintype N]
    [DecidableEq N] (S : OrgSituation N) (hv : S.game.IsConvex) {i₀ j₀ k : N}
    (hadj : S.digraph.Adj i₀ j₀)
    (hk : k ∈ directCompetitors S.digraph i₀ j₀ \ S.digraph.closedPredecessorsFinset i₀) :
    S.averageForest k ≤ averageForest (S.digraph.deleteArc i₀ j₀) S.game k := by
  obtain ⟨hk_dc, hk_not⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨hk_ne, hk_adj⟩ := mem_directCompetitors.mp hk_dc
  have hdeg : 2 ≤ S.digraph.inDegree j₀ := two_le_inDegree_of_adj_ne hk_adj hadj hk_ne
  rw [OrgSituation.averageForest_def]
  exact averageForest_le_deleteArc_of_isConvex_of_notMem_closedPredecessors
    S.acyclic hv hadj hdeg hk_not

/-- **Repaired indirect subordinate reduction effect**: under convexity, if
`k ∈ S.digraph.strictPredecessorsFinset i₀` lies in neither `directCompetitors S.digraph i₀ j₀`
nor `indirectCompetitors S.digraph i₀ j₀`, then deleting `(i₀, j₀)` cannot increase
`averageForest` at `k`. -/
theorem averageForest_deleteArc_le_of_mem_strictPredecessors_repaired {N : Type*} [Fintype N]
    [DecidableEq N] (S : OrgSituation N) (hv : S.game.IsConvex) {i₀ j₀ k : N}
    (hadj : S.digraph.Adj i₀ j₀)
    (hk : k ∈ S.digraph.strictPredecessorsFinset i₀)
    (hk_not_dc : k ∉ directCompetitors S.digraph i₀ j₀)
    (hk_not_ic : k ∉ indirectCompetitors S.digraph i₀ j₀) :
    averageForest (S.digraph.deleteArc i₀ j₀) S.game k ≤ S.averageForest k := by
  let D := S.digraph
  rw [OrgSituation.averageForest_def]
  have hne_ki₀ : k ≠ i₀ := fun heq ↦ by
    have htr := mem_strictPredecessorsFinset.mp hk
    rw [heq] at htr
    exact S.acyclic i₀ htr
  have hi₀_le : ∀ g : ParentChoiceFinRest D j₀,
      marginalContribVec (ofParentChoiceFinRest g) S.game k ≤
        marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(i₀, j₀)}) S.game k := by
    intro g
    by_cases hki₀ : i₀ ∈ (ofParentChoiceFinRest g).closedSuccessorsFinset k
    · exact marginalContribVec_le_sup_singleton_of_mem S.acyclic g hadj hki₀ hne_ki₀.symm hv
    · exact (marginalContribVec_sup_singleton_eq_of_notMem g S.game hki₀).symm.le
  have hj₀_pos : 1 ≤ D.inDegree j₀ := by
    rw [← card_inNeighborsFinset]
    exact Finset.card_pos.mpr ⟨i₀, mem_inNeighborsFinset.mpr hadj⟩
  rcases eq_or_lt_of_le hj₀_pos with h1 | hgt1
  · exact averageForest_deleteArc_le_of_inDegree_eq_one_of_fiber_le
      S.acyclic S.game hadj h1.symm hi₀_le
  · have hdeg : 2 ≤ D.inDegree j₀ := hgt1
    have hi₀_mem : i₀ ∈ D.inNeighborsFinset j₀ := mem_inNeighborsFinset.mpr hadj
    have hU : 2 ≤ (D.inNeighborsFinset j₀).card := by rwa [card_inNeighborsFinset]
    refine averageForest_deleteArc_le_of_fiber_le S.acyclic S.game hadj hdeg fun g ↦ ?_
    let M : N → ℝ := fun p ↦
      marginalContribVec (ofParentChoiceFinRest g ⊔ ofArcSet {(p, j₀)}) S.game k
    let M₀ : ℝ := marginalContribVec (ofParentChoiceFinRest g) S.game k
    have hconst : ∀ p ∈ (D.inNeighborsFinset j₀).erase i₀, M p = M₀ := by
      intro p hp
      obtain ⟨hp_ne, hp_in⟩ := Finset.mem_erase.mp hp
      have hp_adj : D.Adj p j₀ := mem_inNeighborsFinset.mp hp_in
      have hnot_closed : p ∉ (ofParentChoiceFinRest g).closedSuccessorsFinset k := by
        intro hkp
        rcases reflTransGen_iff_eq_or_transGen.mp (mem_closedSuccessorsFinset.mp hkp) with
            heq | htr
        · subst heq
          exact hk_not_dc (mem_directCompetitors.mpr ⟨hp_ne, hp_adj⟩)
        · exact hk_not_ic (mem_indirectCompetitors.mpr
            ⟨p, hp_ne, hp_adj, TransGen.mono (ofParentChoiceFinRest_le g) _ _ htr⟩)
      exact marginalContribVec_sup_singleton_eq_of_notMem g S.game hnot_closed
    exact fiber_erase_avg_le_of_eq_on_erase hi₀_mem hU hconst (hi₀_le g)

/-- Witness showing that omitting `k ∉ directCompetitors` in the indirect subordinate reduction
effect fails on `Fin 3` (`{(0, 1), (1, 2), (0, 2)}` with `TuGame.attachment`, deleting `(1, 2)`).
-/
theorem not_averageForest_deleteArc_le_of_strictPred_mem_dc :
    ∃ (S : OrgSituation (Fin 3)) (i₀ j₀ k : Fin 3),
      S.game.IsConvex ∧
        S.digraph.Adj i₀ j₀ ∧ i₀ ∉ indirectCompetitors S.digraph i₀ j₀ ∧
        k ∈ S.digraph.strictPredecessorsFinset i₀ ∧ k ∉ indirectCompetitors S.digraph i₀ j₀ ∧
        S.averageForest k < averageForest (S.digraph.deleteArc i₀ j₀) S.game k := by
  let D : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 2), (0, 2)}
  let Fa : Digraph (Fin 3) := ofArcSet {(0, 1)} ⊔ ofArcSet {(0, 2)}
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨hD, -, hFa_out, hFa_mc, -, -, hAF_D, -⟩ := averageForest_tri_attachment h01 h02 h12
  let S : OrgSituation (Fin 3) := OrgSituation.ofDecidable D TuGame.attachment hD
    TuGame.isSuperadditive_attachment
  have h12_adj : D.Adj 1 2 := by simp [D]
  have h1_not_ic : (1 : Fin 3) ∉ indirectCompetitors D 1 2 := by
    rw [mem_indirectCompetitors]
    rintro ⟨p, hp1, hp2, h1p⟩
    simp only [D, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp2
    have hp0 : p = 0 := by omega
    subst hp0
    exact hD 0 (TransGen.head (by simp) h1p)
  have h0_pred1 : (0 : Fin 3) ∈ D.strictPredecessorsFinset 1 :=
    mem_strictPredecessorsFinset.mpr (.single (by simp [D]))
  have h0_not_ic : (0 : Fin 3) ∉ indirectCompetitors D 1 2 := by
    rw [mem_indirectCompetitors]
    rintro ⟨p, hp1, hp2, h0p⟩
    simp only [D, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp2
    have hp0 : p = 0 := by omega
    subst hp0
    exact hD 0 h0p
  have hdel_eq : D.deleteArc 1 2 = Fa := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [D, Fa, deleteArc_adj]
  have hAF_del : averageForest (D.deleteArc 1 2) TuGame.attachment 0 = 2 := by
    rw [hdel_eq, averageForest_of_isOutForest hFa_out, hFa_mc]
  refine ⟨S, 1, 2, 0, TuGame.isConvex_attachment,
    h12_adj, h1_not_ic, h0_pred1, h0_not_ic, ?_⟩
  change averageForest D TuGame.attachment 0 < averageForest (D.deleteArc 1 2) TuGame.attachment 0
  rw [hAF_D, hAF_del]
  norm_num

private lemma walk_avoiding_of_reflTransGen {N : Type*} {D : Digraph N}
    (hfor : D.IsOrientedForest) {j₀ x y : N} (hxy : ReflTransGen D.Adj x y)
    (hnj : ¬ ReflTransGen D.Adj j₀ y) :
    ∃ w : D.toSimpleGraphInclusive.Walk x y, j₀ ∉ w.support := by
  induction hxy with
  | refl =>
    have hne : j₀ ≠ x := fun heq ↦ hnj (heq ▸ .refl)
    exact ⟨.nil, by simp [hne]⟩
  | @tail a b _ hab ih =>
    have hna : ¬ ReflTransGen D.Adj j₀ a := fun hja ↦ hnj (hja.tail hab)
    obtain ⟨wa, hwa⟩ := ih hna
    have hne_ab : a ≠ b := hfor.isLoopless.ne_of_adj hab
    have habG : D.toSimpleGraphInclusive.Adj a b := ⟨hne_ab, .inl hab⟩
    have hne_jb : j₀ ≠ b := fun heq ↦ hnj (heq ▸ .refl)
    refine ⟨wa.concat habG, ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hwa h
    · exact hne_jb h

private lemma not_reflTransGen_and_reflTransGen_of_isOrientedForest {N : Type*} {D : Digraph N}
    (hfor : D.IsOrientedForest) {i₀ j₀ p u : N} (hi₀ : D.Adj i₀ j₀) (hp : D.Adj p j₀)
    (hne : p ≠ i₀) (hui₀ : ReflTransGen D.Adj u i₀) (hup : ReflTransGen D.Adj u p) :
    False := by
  classical
  have hacyc : D.IsAcyclic := hfor.isAcyclic
  have hnj₀i₀ : ¬ ReflTransGen D.Adj j₀ i₀ := fun h ↦ hacyc j₀ (TransGen.tail' h hi₀)
  have hnj₀p : ¬ ReflTransGen D.Adj j₀ p := fun h ↦ hacyc j₀ (TransGen.tail' h hp)
  obtain ⟨w₁, hw₁⟩ := walk_avoiding_of_reflTransGen hfor hui₀ hnj₀i₀
  obtain ⟨w₂, hw₂⟩ := walk_avoiding_of_reflTransGen hfor hup hnj₀p
  let G := D.toSimpleGraphInclusive
  let w : G.Walk i₀ p := w₁.reverse.append w₂
  have hw_not : j₀ ∉ w.support := by
    intro hj₀
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hj₀ with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      exact hw₁ h1
    · exact hw₂ h2
  have hne_i₀j₀ : i₀ ≠ j₀ := hfor.isLoopless.ne_of_adj hi₀
  have hne_pj₀ : p ≠ j₀ := hfor.isLoopless.ne_of_adj hp
  have hi₀j₀G : G.Adj i₀ j₀ := ⟨hne_i₀j₀, .inl hi₀⟩
  have hpj₀G : G.Adj p j₀ := ⟨hne_pj₀, .inl hp⟩
  let q₁ : G.Walk i₀ p := SimpleGraph.Walk.cons hi₀j₀G (SimpleGraph.Walk.cons hpj₀G.symm .nil)
  have hq₁_path : q₁.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil]
    simp [hne_i₀j₀, hne_pj₀.symm, hne.symm]
  have hpath_eq : (⟨q₁, hq₁_path⟩ : G.Path i₀ p) = w.toPath :=
    hfor.isAcyclic_toSimpleGraphInclusive.subsingleton_path i₀ p |>.elim _ _
  have hj₀_q₁ : j₀ ∈ q₁.support := by simp [q₁]
  have hj₀_toPath : j₀ ∈ (w.toPath : G.Walk i₀ p).support := by
    have hsupp := congrArg (fun x : G.Path i₀ p ↦ (x : G.Walk i₀ p).support) hpath_eq
    exact hsupp ▸ hj₀_q₁
  exact hw_not (SimpleGraph.Walk.support_toPath_subset_support w hj₀_toPath)

/-- In an oriented forest `D`, `i₀` cannot be an indirect competitor of itself over `j₀`. -/
theorem not_mem_indirectCompetitors_of_isOrientedForest {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} (hfor : D.IsOrientedForest) {i₀ j₀ : N} (hadj : D.Adj i₀ j₀) :
    i₀ ∉ indirectCompetitors D i₀ j₀ := by
  rw [mem_indirectCompetitors]
  rintro ⟨p, hp_ne, hp_adj, hi₀p⟩
  exact not_reflTransGen_and_reflTransGen_of_isOrientedForest hfor hadj hp_adj hp_ne
    .refl hi₀p.to_reflTransGen

/-- In an oriented forest `D`, `D.closedPredecessorsFinset i₀` and `directCompetitors D i₀ j₀`
are disjoint. -/
theorem disjoint_closedPredecessorsFinset_directCompetitors {N : Type*}
    [Fintype N] [DecidableEq N] {D : Digraph N} (hfor : D.IsOrientedForest) {i₀ j₀ : N}
    (hadj : D.Adj i₀ j₀) :
    Disjoint (D.closedPredecessorsFinset i₀) (directCompetitors D i₀ j₀) := by
  rw [Finset.disjoint_left]
  intro k hk_cp hk_dc
  rw [mem_closedPredecessorsFinset] at hk_cp
  obtain ⟨hk_ne, hk_adj⟩ := mem_directCompetitors.mp hk_dc
  exact not_reflTransGen_and_reflTransGen_of_isOrientedForest hfor hadj hk_adj hk_ne hk_cp .refl

/-- In an oriented forest `D`, `D.closedPredecessorsFinset i₀` and `indirectCompetitors D i₀ j₀`
are disjoint. -/
theorem disjoint_closedPredecessorsFinset_indirectCompetitors {N : Type*}
    [Fintype N] [DecidableEq N] {D : Digraph N} (hfor : D.IsOrientedForest) {i₀ j₀ : N}
    (hadj : D.Adj i₀ j₀) :
    Disjoint (D.closedPredecessorsFinset i₀) (indirectCompetitors D i₀ j₀) := by
  rw [Finset.disjoint_left]
  intro k hk_cp hk_ic
  rw [mem_closedPredecessorsFinset] at hk_cp
  obtain ⟨p, hp_ne, hp_adj, hkp⟩ := mem_indirectCompetitors.mp hk_ic
  exact not_reflTransGen_and_reflTransGen_of_isOrientedForest hfor hadj hp_adj hp_ne
    hk_cp hkp.to_reflTransGen

/-- For any arc `(i₀, j₀)` of a digraph `D`, the strict predecessors of `j₀` decompose as
`D.closedPredecessorsFinset i₀ ∪ directCompetitors D i₀ j₀ ∪ indirectCompetitors D i₀ j₀`. -/
theorem strictPredecessorsFinset_eq_of_adj {N : Type*} [Fintype N] [DecidableEq N]
    {D : Digraph N} {i₀ j₀ : N} (hadj : D.Adj i₀ j₀) :
    D.strictPredecessorsFinset j₀ =
      D.closedPredecessorsFinset i₀ ∪ directCompetitors D i₀ j₀ ∪ indirectCompetitors D i₀ j₀ := by
  ext k
  simp only [mem_strictPredecessorsFinset, Finset.mem_union, mem_closedPredecessorsFinset,
    mem_directCompetitors, mem_indirectCompetitors]
  constructor
  · intro hkj
    obtain ⟨p, hkp, hpj⟩ := TransGen.tail'_iff.mp hkj
    by_cases hpi₀ : p = i₀
    · exact .inl (.inl (hpi₀ ▸ hkp))
    · rcases reflTransGen_iff_eq_or_transGen.mp hkp with rfl | htr
      · exact .inl (.inr ⟨hpi₀, hpj⟩)
      · exact .inr ⟨p, hpi₀, hpj, htr⟩
  · rintro ((hki₀ | ⟨-, hkj⟩) | ⟨p, -, hpj, hkp⟩)
    · exact TransGen.tail' hki₀ hadj
    · exact .single hkj
    · exact TransGen.tail' hkp.to_reflTransGen hpj

/-- **Cycle-free trichotomy**: in an organisational situation whose underlying digraph is an
oriented forest (`S.digraph.IsOrientedForest`) and whose game is convex, deleting `(i₀, j₀)`
cannot increase `averageForest` on `closedPredecessorsFinset i₀`, cannot decrease it on
`directCompetitors ∪ indirectCompetitors`, and leaves it unchanged elsewhere. -/
theorem averageForest_trichotomy_of_isOrientedForest {N : Type*} [Fintype N] [DecidableEq N]
    (S : OrgSituation N) (hfor : S.digraph.IsOrientedForest) (hv : S.game.IsConvex)
    {i₀ j₀ : N} (hadj : S.digraph.Adj i₀ j₀) (k : N) :
    (k ∈ S.digraph.closedPredecessorsFinset i₀ ∧
      averageForest (S.digraph.deleteArc i₀ j₀) S.game k ≤ S.averageForest k) ∨
    (k ∈ directCompetitors S.digraph i₀ j₀ ∪ indirectCompetitors S.digraph i₀ j₀ ∧
      S.averageForest k ≤ averageForest (S.digraph.deleteArc i₀ j₀) S.game k) ∨
    (k ∉ S.digraph.strictPredecessorsFinset j₀ ∧
      S.averageForest k = averageForest (S.digraph.deleteArc i₀ j₀) S.game k) := by
  have hi₀_not : i₀ ∉ indirectCompetitors S.digraph i₀ j₀ :=
    not_mem_indirectCompetitors_of_isOrientedForest hfor hadj
  by_cases hk_cp : k ∈ S.digraph.closedPredecessorsFinset i₀
  · refine .inl ⟨hk_cp, ?_⟩
    by_cases hki₀ : k = i₀
    · subst hki₀
      exact averageForest_deleteArc_le_self S hadj hi₀_not
    · have hk_sp : k ∈ S.digraph.strictPredecessorsFinset i₀ := by
        rw [mem_strictPredecessorsFinset]
        rcases reflTransGen_iff_eq_or_transGen.mp (mem_closedPredecessorsFinset.mp hk_cp) with
            heq | htr
        · exact absurd heq.symm hki₀
        · exact htr
      have hk_not_dc : k ∉ directCompetitors S.digraph i₀ j₀ :=
        Finset.disjoint_left.mp
          (disjoint_closedPredecessorsFinset_directCompetitors hfor hadj) hk_cp
      have hk_not_ic : k ∉ indirectCompetitors S.digraph i₀ j₀ :=
        Finset.disjoint_left.mp
          (disjoint_closedPredecessorsFinset_indirectCompetitors hfor hadj) hk_cp
      exact averageForest_deleteArc_le_of_mem_strictPredecessors_repaired
        S hv hadj hk_sp hk_not_dc hk_not_ic
  · by_cases hk_dc : k ∈ directCompetitors S.digraph i₀ j₀
    · refine .inr (.inl ⟨Finset.mem_union_left _ hk_dc, ?_⟩)
      exact averageForest_le_deleteArc_of_mem_directCompetitors_of_isConvex S hv hadj
        (Finset.mem_sdiff.mpr ⟨hk_dc, hk_cp⟩)
    · by_cases hk_ic : k ∈ indirectCompetitors S.digraph i₀ j₀
      · refine .inr (.inl ⟨Finset.mem_union_right _ hk_ic, ?_⟩)
        exact averageForest_le_deleteArc_of_mem_indirectCompetitors S hv hadj
          (Finset.mem_sdiff.mpr ⟨hk_ic, hk_cp⟩)
      · have hk_not_sp : k ∉ S.digraph.strictPredecessorsFinset j₀ := by
          rw [strictPredecessorsFinset_eq_of_adj hadj]
          simp [hk_cp, hk_dc, hk_ic]
        have hj₀_not : j₀ ∉ S.digraph.strictSuccessorsFinset k := by
          rw [mem_strictSuccessorsFinset]
          intro hkj
          exact hk_not_sp (mem_strictPredecessorsFinset.mpr hkj)
        refine .inr (.inr ⟨hk_not_sp, ?_⟩)
        exact S.averageForest_eq_deleteArc_of_localDigraph_eq hadj
          ((localDigraph_eq_deleteArc_iff hadj k).mpr hj₀_not)

/-- Non-vacuity witness for `averageForest_le_deleteArc_of_mem_directCompetitors`,
`averageForest_deleteArc_le_self`, `averageForest_deleteArc_le_of_mem_strictPredecessors_repaired`,
and `averageForest_trichotomy_of_isOrientedForest`, realized on `Fin 4` by the oriented forest
`{(0, 1), (1, 2), (3, 2)}` (which is not an out-forest) and `TuGame.attachment`, deleting
`(1, 2)`. -/
theorem exists_isOrientedForest_arcDeletion_witness :
    ∃ (S : OrgSituation (Fin 4)) (i₀ j₀ k_pred k_dc : Fin 4),
      S.digraph.IsOrientedForest ∧
        ¬ S.digraph.IsOutForest ∧
        S.game.IsConvex ∧
        S.digraph.Adj i₀ j₀ ∧
        i₀ ∉ indirectCompetitors S.digraph i₀ j₀ ∧
        k_pred ∈ S.digraph.strictPredecessorsFinset i₀ ∧
        k_pred ∉ directCompetitors S.digraph i₀ j₀ ∧
        k_pred ∉ indirectCompetitors S.digraph i₀ j₀ ∧
        k_dc ∈ directCompetitors S.digraph i₀ j₀ ∧
        (∀ j ∈ S.digraph.inNeighborsFinset j₀,
          k_dc ∉ S.digraph.strictPredecessorsFinset j) ∧
        averageForest (S.digraph.deleteArc i₀ j₀) S.game i₀ ≤ S.averageForest i₀ ∧
        averageForest (S.digraph.deleteArc i₀ j₀) S.game k_pred ≤ S.averageForest k_pred ∧
        S.averageForest k_dc ≤ averageForest (S.digraph.deleteArc i₀ j₀) S.game k_dc := by
  let D : Digraph (Fin 4) := ofArcSet {(0, 1), (1, 2), (3, 2)}
  have h_orient : D.IsOriented := by
    rw [Digraph.isOriented_iff]
    intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp [D] at huv hvu
  have h_graph : D.toSimpleGraphInclusive = SimpleGraph.pathGraph 4 := by
    ext u v
    fin_cases u <;> fin_cases v <;>
      simp [D, toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
  have hfor : D.IsOrientedForest := by
    rw [Digraph.isOrientedForest_iff]
    exact ⟨h_orient, h_graph ▸ SimpleGraph.isAcyclic_pathGraph 4⟩
  have hacyc : D.IsAcyclic := hfor.isAcyclic
  have hnot_out : ¬ D.IsOutForest := by
    intro hout
    have h13 : (1 : Fin 4) = 3 :=
      (Digraph.isOutForest_iff.mp hout).2 1 3 2 (by simp [D]) (by simp [D])
    exact absurd h13 (by decide)
  let S : OrgSituation (Fin 4) := OrgSituation.ofDecidable D TuGame.attachment hacyc
    TuGame.isSuperadditive_attachment
  have hconv : S.game.IsConvex := TuGame.isConvex_attachment
  have h12_adj : D.Adj 1 2 := by simp [D]
  have h1_not_ic : (1 : Fin 4) ∉ indirectCompetitors D 1 2 :=
    not_mem_indirectCompetitors_of_isOrientedForest hfor h12_adj
  have h0_pred1 : (0 : Fin 4) ∈ D.strictPredecessorsFinset 1 :=
    mem_strictPredecessorsFinset.mpr (.single (by simp [D]))
  have h0_cp1 : (0 : Fin 4) ∈ D.closedPredecessorsFinset 1 :=
    mem_closedPredecessorsFinset.mpr (.single (by simp [D]))
  have h0_not_dc : (0 : Fin 4) ∉ directCompetitors D 1 2 :=
    Finset.disjoint_left.mp
      (disjoint_closedPredecessorsFinset_directCompetitors hfor h12_adj) h0_cp1
  have h0_not_ic : (0 : Fin 4) ∉ indirectCompetitors D 1 2 :=
    Finset.disjoint_left.mp
      (disjoint_closedPredecessorsFinset_indirectCompetitors hfor h12_adj) h0_cp1
  have h3_dc : (3 : Fin 4) ∈ directCompetitors D 1 2 :=
    mem_directCompetitors.mpr ⟨by decide, by simp [D]⟩
  have h3_not_pred : ∀ j ∈ D.inNeighborsFinset 2,
      (3 : Fin 4) ∉ D.strictPredecessorsFinset j := by
    intro j hj h3j
    have hj2 : D.Adj j 2 := mem_inNeighborsFinset.mp hj
    obtain ⟨w, h3w, hwj⟩ := TransGen.head'_iff.mp (mem_strictPredecessorsFinset.mp h3j)
    have hw2 : w = 2 := by fin_cases w <;> simp [D] at h3w; rfl
    subst hw2
    exact hacyc 2 (TransGen.tail' hwj hj2)
  refine ⟨S, 1, 2, 0, 3, hfor, hnot_out, hconv, h12_adj, h1_not_ic, h0_pred1, h0_not_dc,
    h0_not_ic, h3_dc, h3_not_pred, ?_, ?_, ?_⟩
  · exact averageForest_deleteArc_le_self S h12_adj h1_not_ic
  · exact averageForest_deleteArc_le_of_mem_strictPredecessors_repaired
      S hconv h12_adj h0_pred1 h0_not_dc h0_not_ic
  · exact averageForest_le_deleteArc_of_mem_directCompetitors S h12_adj h3_dc h3_not_pred

end IndirectEffectsAndCycleFree

end Papers.arxiv_2508_00181
