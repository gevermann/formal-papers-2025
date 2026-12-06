module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302 (v2), https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11302.Defs

import PaperLib.Combinatorics.Digraph.RobustCriteria
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_11302.BadVertices
import Papers.arxiv_2511_11302.Prep
import Papers.arxiv_2511_11302.ProperPathsCore
import Papers.arxiv_2511_11302.ProperPathsExtend
import Papers.arxiv_2511_11302.SpecialArcs

/-!
# Vertex-Disjoint Proper Paths (Lemma 4.5)

Formalizes Lemma 4.5 of *Ore-type condition for antidirected Hamilton
cycles in oriented graphs* (`arXiv:2511.11302`): for every `ε`-nice partition `(A, B, C, D_part)`
of an oriented graph `D` with `σ_{+-}(D) ≥ (3n + 2) / 4` (`0 < 1/n ≪ ε ≪ 1`), there exists `δ`
with `ε ≤ δ < 1` and two vertex-disjoint `D`-proper paths `P₁` and `P₂`.

## Main declarations

- `Papers.arxiv_2511_11302.exists_two_disjoint_dProperPaths_le`
- `Papers.arxiv_2511_11302.exists_two_disjoint_dProperPaths`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4: `exists_two_disjoint_dProperPaths_le`,
    `exists_two_disjoint_dProperPaths`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2511_11302

section ProperPaths

private lemma card_diff_of_reassigned {V : Type*}
    {X₁ X₀ Bad₀ : Finset V} (hiff : ∀ v : V, v ∉ Bad₀ → (v ∈ X₁ ↔ v ∈ X₀)) :
    (#X₀ : ℝ) - (#Bad₀ : ℝ) ≤ (#X₁ : ℝ) ∧ (#X₁ : ℝ) ≤ (#X₀ : ℝ) + (#Bad₀ : ℝ) := by
  classical
  have hsub1 : X₀ ⊆ X₁ ∪ Bad₀ := fun v hv ↦
    if hb : v ∈ Bad₀ then mem_union_right _ hb
    else mem_union_left _ ((hiff v hb).mpr hv)
  have hsub2 : X₁ ⊆ X₀ ∪ Bad₀ := fun v hv ↦
    if hb : v ∈ Bad₀ then mem_union_right _ hb
    else mem_union_left _ ((hiff v hb).mp hv)
  have hc1 : (#X₀ : ℝ) ≤ (#X₁ : ℝ) + (#Bad₀ : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
  have hc2 : (#X₁ : ℝ) ≤ (#X₀ : ℝ) + (#Bad₀ : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
  exact ⟨by linarith only [hc1], hc2⟩

private lemma nice₁_of_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    (hA₁_le_C₁ : #A₁ ≤ #C₁) :
    IsNicePartition D δ₁ (K + 2) A₁ B₁ C₁ D₁ := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_100k; omega)
  have hBad₀_card : (#Bad₀ : ℝ) ≤ δ₀ * n := ctx.hBad₀_card
  have hA_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).1
  have hB_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).2.1
  have hC_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).2.2.1
  have hD_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).2.2.2
  have hB₀_bounds := abs_le.mp ctx.hB₀_bounds
  have hD₀_bounds := abs_le.mp ctx.hD₀_bounds
  have hAC₀_bounds := abs_le.mp ctx.hAC₀_bounds
  rw [hn_eq] at hB₀_bounds hD₀_bounds hAC₀_bounds
  have hε_le_δ₁ : ε ≤ δ₁ := by
    have h1 : ε ^ 2 ≤ (δ₁ / 2) ^ 2 := by linarith only [ctx.hsq_le_δ₁, ctx.hδ₀_pos]
    nlinarith only [h1, ctx.hε0, ctx.hδ₁_pos]
  have hK_mul_n : K * ε * n ≤ K * δ₁ * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_le_δ₁ ctx.hK) hn_pos.le
  have h2δ₀n : 2 * δ₀ * n ≤ 2 * δ₁ * n :=
    mul_le_mul_of_nonneg_right (by linarith only [ctx.hδ₀_le_δ₁]) hn_pos.le
  have h1δ₀n : δ₀ * n ≤ 2 * δ₁ * n :=
    mul_le_mul_of_nonneg_right (by linarith only [ctx.hδ₀_le_δ₁, ctx.hδ₀_pos]) hn_pos.le
  have hmul_sum : (K + 2) * δ₁ * n = K * δ₁ * n + 2 * δ₁ * n := by ring
  refine
    { part := ctx.hP₁
      card_A_le_C := hA₁_le_C₁
      card_AC_close := abs_le.mpr (by
        rw [hn_eq]
        exact ⟨by linarith only [hAC₀_bounds.1, hA_diff.1, hC_diff.1, hBad₀_card, hK_mul_n,
            h2δ₀n, hmul_sum],
          by linarith only [hAC₀_bounds.2, hA_diff.2, hC_diff.2, hBad₀_card, hK_mul_n,
            h2δ₀n, hmul_sum]⟩)
      card_B_close := abs_le.mpr (by
        rw [hn_eq]
        exact ⟨by linarith only [hB₀_bounds.1, hB_diff.1, hBad₀_card, hK_mul_n, h1δ₀n,
            hmul_sum],
          by linarith only [hB₀_bounds.2, hB_diff.2, hBad₀_card, hK_mul_n, h1δ₀n,
            hmul_sum]⟩)
      card_D_close := abs_le.mpr (by
        rw [hn_eq]
        exact ⟨by linarith only [hD₀_bounds.1, hD_diff.1, hBad₀_card, hK_mul_n, h1δ₀n,
            hmul_sum],
          by linarith only [hD₀_bounds.2, hD_diff.2, hBad₀_card, hK_mul_n, h1δ₀n,
            hmul_sum]⟩)
      arcCount_AD_CD_le := ?_ }
  have hsub_AD : A₁ ∪ D₁ ⊆ (A₀ ∪ D₀) ∪ Bad₀ := by
    intro x hx
    by_cases hb : x ∈ Bad₀
    · exact mem_union_right _ hb
    · refine mem_union_left _ ?_
      rcases mem_union.mp hx with h | h
      · exact mem_union_left _ ((ctx.hgood_mem x hb).1.mp h)
      · exact mem_union_right _ ((ctx.hgood_mem x hb).2.2.2.mp h)
  have hsub_CD : C₁ ∪ D₁ ⊆ (C₀ ∪ D₀) ∪ Bad₀ := by
    intro x hx
    by_cases hb : x ∈ Bad₀
    · exact mem_union_right _ hb
    · refine mem_union_left _ ?_
      rcases mem_union.mp hx with h | h
      · exact mem_union_left _ ((ctx.hgood_mem x hb).2.2.1.mp h)
      · exact mem_union_right _ ((ctx.hgood_mem x hb).2.2.2.mp h)
  have harc_le : D.arcCountBetween (A₁ ∪ D₁) (C₁ ∪ D₁) ≤
      D.arcCountBetween (A₀ ∪ D₀) (C₀ ∪ D₀) + #Bad₀ * Fintype.card V +
        Fintype.card V * #Bad₀ := by
    have hm := (D.arcCountBetween_mono_left hsub_AD _).trans
      (D.arcCountBetween_mono_right _ hsub_CD)
    have h1 : D.arcCountBetween ((A₀ ∪ D₀) ∪ Bad₀) ((C₀ ∪ D₀) ∪ Bad₀) ≤
        D.arcCountBetween (A₀ ∪ D₀) ((C₀ ∪ D₀) ∪ Bad₀) +
          D.arcCountBetween Bad₀ ((C₀ ∪ D₀) ∪ Bad₀) := by
      rw [← union_sdiff_self_eq_union (s := A₀ ∪ D₀) (t := Bad₀),
        D.arcCountBetween_union_left disjoint_sdiff_self_right]
      exact Nat.add_le_add_left (D.arcCountBetween_mono_left sdiff_subset _) _
    have h2 : D.arcCountBetween (A₀ ∪ D₀) ((C₀ ∪ D₀) ∪ Bad₀) ≤
        D.arcCountBetween (A₀ ∪ D₀) (C₀ ∪ D₀) + D.arcCountBetween (A₀ ∪ D₀) Bad₀ := by
      rw [← union_sdiff_self_eq_union (s := C₀ ∪ D₀) (t := Bad₀),
        D.arcCountBetween_union_right _ disjoint_sdiff_self_right]
      exact Nat.add_le_add_left (D.arcCountBetween_mono_right _ sdiff_subset) _
    have h3 : D.arcCountBetween Bad₀ ((C₀ ∪ D₀) ∪ Bad₀) ≤ #Bad₀ * Fintype.card V :=
      (D.arcCountBetween_le_mul _ _).trans (Nat.mul_le_mul_left _ (card_le_univ _))
    have h4 : D.arcCountBetween (A₀ ∪ D₀) Bad₀ ≤ Fintype.card V * #Bad₀ :=
      (D.arcCountBetween_le_mul _ _).trans (Nat.mul_le_mul_right _ (card_le_univ _))
    omega
  have harc_r : (D.arcCountBetween (A₁ ∪ D₁) (C₁ ∪ D₁) : ℝ) ≤
      (D.arcCountBetween (A₀ ∪ D₀) (C₀ ∪ D₀) : ℝ) +
        (#Bad₀ : ℝ) * n + n * (#Bad₀ : ℝ) := by
    rw [← hn_eq]; exact_mod_cast harc_le
  have harc₀_r := ctx.harc₀
  rw [hn_eq] at harc₀_r ⊢
  have hsq1 : (ε ^ 2 + 2 * δ₀) * n ^ 2 ≤ (δ₁ / 2) ^ 2 * n ^ 2 :=
    mul_le_mul_of_nonneg_right ctx.hsq_le_δ₁ (sq_nonneg n)
  have hsq2 : (δ₁ / 2) ^ 2 * n ^ 2 ≤ δ₁ ^ 2 * n ^ 2 := by
    have h1 : (δ₁ / 2) ^ 2 ≤ δ₁ ^ 2 := by nlinarith only [ctx.hδ₁_pos]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg n)
  have hBadn : (#Bad₀ : ℝ) * n ≤ δ₀ * n ^ 2 := by
    have : (#Bad₀ : ℝ) * n ≤ (δ₀ * n) * n := mul_le_mul_of_nonneg_right hBad₀_card hn_pos.le
    linarith only [this, show (δ₀ * n) * n = δ₀ * n ^ 2 by ring]
  linarith only [harc_r, harc₀_r, hBadn, hsq1, hsq2,
    show (ε ^ 2 + 2 * δ₀) * n ^ 2 = ε ^ 2 * n ^ 2 + δ₀ * n ^ 2 + δ₀ * n ^ 2 by ring]

private lemma good₁_of_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀) :
    ∀ v : V, v ∉ Bad₀ → IsGoodVertex D δ₁ A₁ B₁ C₁ D₁ v := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_100k; omega)
  have hBad₀_card : (#Bad₀ : ℝ) ≤ δ₀ * n := ctx.hBad₀_card
  have hA_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).1
  have hB_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).2.1
  have hC_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).2.2.1
  have hD_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).2.2.2
  intro v hv
  have hg₀ : IsGoodVertex D δ₀ A₀ B₀ C₀ D₀ v := by
    by_contra hnot; exact hv ((ctx.hBad₀_eq v).mpr hnot)
  have hdeg_diff : ∀ (X₁ X₀ : Finset V),
      (∀ w : V, w ∉ Bad₀ → (w ∈ X₁ ↔ w ∈ X₀)) →
      (outDegreeIn D v X₀ : ℝ) - (#Bad₀ : ℝ) ≤ (outDegreeIn D v X₁ : ℝ) ∧
      (inDegreeIn D v X₀ : ℝ) - (#Bad₀ : ℝ) ≤ (inDegreeIn D v X₁ : ℝ) := by
    intro X₁ X₀ hiff
    have hsub1 : outNeighborsIn D v X₀ ⊆ outNeighborsIn D v X₁ ∪ Bad₀ := by
      intro w hw
      obtain ⟨hwX₀, hvw⟩ := mem_outNeighborsIn_iff.mp hw
      by_cases hwb : w ∈ Bad₀
      · exact mem_union_right _ hwb
      · exact mem_union_left _ (mem_outNeighborsIn_iff.mpr ⟨(hiff w hwb).mpr hwX₀, hvw⟩)
    have hsub2 : inNeighborsIn D v X₀ ⊆ inNeighborsIn D v X₁ ∪ Bad₀ := by
      intro w hw
      obtain ⟨hwX₀, hwv⟩ := mem_inNeighborsIn_iff.mp hw
      by_cases hwb : w ∈ Bad₀
      · exact mem_union_right _ hwb
      · exact mem_union_left _ (mem_inNeighborsIn_iff.mpr ⟨(hiff w hwb).mpr hwX₀, hwv⟩)
    have hc1 : (outDegreeIn D v X₀ : ℝ) ≤ (outDegreeIn D v X₁ : ℝ) + (#Bad₀ : ℝ) := by
      exact_mod_cast (card_le_card hsub1).trans (card_union_le _ _)
    have hc2 : (inDegreeIn D v X₀ : ℝ) ≤ (inDegreeIn D v X₁ : ℝ) + (#Bad₀ : ℝ) := by
      exact_mod_cast (card_le_card hsub2).trans (card_union_le _ _)
    exact ⟨by linarith only [hc1], by linarith only [hc2]⟩
  have hdA := hdeg_diff A₁ A₀ fun w hw ↦ (ctx.hgood_mem w hw).1
  have hdB := hdeg_diff B₁ B₀ fun w hw ↦ (ctx.hgood_mem w hw).2.1
  have hdC := hdeg_diff C₁ C₀ fun w hw ↦ (ctx.hgood_mem w hw).2.2.1
  have hdD := hdeg_diff D₁ D₀ fun w hw ↦ (ctx.hgood_mem w hw).2.2.2
  have hδ_gap : 3 * δ₀ * n ≤ δ₁ * n :=
    mul_le_mul_of_nonneg_right ctx.h3δ₀_le_δ₁ hn_pos.le
  obtain ⟨hgA, hgB, hgC, hgD⟩ := hg₀
  obtain ⟨hmA, hmB, hmC, hmD⟩ := ctx.hgood_mem v hv
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_, fun hc ↦ ?_, fun hd ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hgA (hmA.mp ha)
    rw [hn_eq] at h1 h2 h3 h4 ⊢
    exact ⟨by linarith only [h1, hA_diff.2, hdA.1, hBad₀_card, hδ_gap],
      by linarith only [h2, hA_diff.2, hdA.2, hBad₀_card, hδ_gap],
      by linarith only [h3, hB_diff.2, hdB.1, hBad₀_card, hδ_gap],
      by linarith only [h4, hD_diff.2, hdD.2, hBad₀_card, hδ_gap]⟩
  · obtain ⟨h1, h2⟩ := hgB (hmB.mp hb)
    rw [hn_eq] at h1 h2 ⊢
    exact ⟨by linarith only [h1, hC_diff.2, hdC.1, hBad₀_card, hδ_gap],
      by linarith only [h2, hA_diff.2, hdA.2, hBad₀_card, hδ_gap]⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hgC (hmC.mp hc)
    rw [hn_eq] at h1 h2 h3 h4 ⊢
    exact ⟨by linarith only [h1, hC_diff.2, hdC.1, hBad₀_card, hδ_gap],
      by linarith only [h2, hC_diff.2, hdC.2, hBad₀_card, hδ_gap],
      by linarith only [h3, hD_diff.2, hdD.1, hBad₀_card, hδ_gap],
      by linarith only [h4, hB_diff.2, hdB.2, hBad₀_card, hδ_gap]⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hgD (hmD.mp hd)
    rw [hn_eq] at h1 h2 h3 h4 ⊢
    exact ⟨by linarith only [h1, hC_diff.2, hdB.1, hBad₀_card, hδ_gap],
      by linarith only [h2, hA_diff.2, hdB.2, hBad₀_card, hδ_gap],
      by linarith only [h3, hA_diff.2, hdA.1, hBad₀_card, hδ_gap],
      by linarith only [h4, hC_diff.2, hdC.2, hBad₀_card, hδ_gap]⟩

private lemma inAD₁_of_B₁_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    (hD₀_lb : (Fintype.card V : ℝ) / 5 ≤ (#D₀ : ℝ))
    (hin_AD₁_transfer : ∀ x : V, (Fintype.card V : ℝ) / 100 ≤ (inDegreeIn D x (A₀ ∪ D₀) : ℝ) →
      (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D x (A₁ ∪ D₁) : ℝ)) :
    ∀ x ∈ B₁, (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D x (A₁ ∪ D₁) : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_100k; omega)
  have hn_big : (100000 : ℝ) ≤ n := Nat.cast_le.mpr ctx.hn_100k
  have hδ₀_le_1000 : δ₀ ≤ 1 / 1000 := ctx.hδ₀_le_δ₁.trans ctx.hδ₁_le_1000
  have hε_le_1000 : ε ≤ 1 / 1000 := by
    have : ε ≤ δ₁ := by
      have h1 : ε ^ 2 ≤ (δ₁ / 2) ^ 2 := by linarith only [ctx.hsq_le_δ₁, ctx.hδ₀_pos]
      nlinarith only [h1, ctx.hε0, ctx.hδ₁_pos]
    exact this.trans ctx.hδ₁_le_1000
  have hδ₀n_le : δ₀ * n ≤ n / 1000 :=
    (mul_le_mul_of_nonneg_right hδ₀_le_1000 hn_pos.le).trans (by linarith only [hn_pos])
  have hεn_le : ε * n ≤ n / 1000 :=
    (mul_le_mul_of_nonneg_right hε_le_1000 hn_pos.le).trans (by linarith only [hn_pos])
  have hBad₀_card : (#Bad₀ : ℝ) ≤ δ₀ * n := ctx.hBad₀_card
  have hB₀_bounds := abs_le.mp ctx.hB₀_bounds
  rw [hn_eq] at hB₀_bounds hD₀_lb
  have hKεn : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right ctx.hKε hn_pos.le
  intro x hxB₁
  by_cases hxBad : x ∈ Bad₀
  · exact hin_AD₁_transfer x (ctx.hacc_B₁ x hxBad hxB₁).1
  · have hxB₀ : x ∈ B₀ := (ctx.hgood_mem x hxBad).2.1.mp hxB₁
    have hg₀ : IsGoodVertex D δ₀ A₀ B₀ C₀ D₀ x := by
      by_contra hnot; exact hxBad ((ctx.hBad₀_eq x).mpr hnot)
    by_cases hA₀_big : n / 50 ≤ (#A₀ : ℝ)
    · obtain ⟨_, hgB, _, _⟩ := hg₀
      obtain ⟨_, hx_inA₀⟩ := hgB hxB₀
      have hsub : inNeighborsIn D x A₀ ⊆ inNeighborsIn D x (A₁ ∪ D₁) ∪ Bad₀ := by
        intro w hw
        obtain ⟨hwA₀, hwx⟩ := mem_inNeighborsIn_iff.mp hw
        by_cases hwb : w ∈ Bad₀
        · exact mem_union_right _ hwb
        · exact mem_union_left _
            (mem_inNeighborsIn_iff.mpr ⟨mem_union_left _ ((ctx.hgood_mem w hwb).1.mpr hwA₀), hwx⟩)
      have h1 : (inDegreeIn D x A₀ : ℝ) ≤ (inDegreeIn D x (A₁ ∪ D₁) : ℝ) + (#Bad₀ : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      rw [hn_eq] at hx_inA₀ ⊢
      linarith only [hA₀_big, hx_inA₀, h1, hBad₀_card, hδ₀n_le, hn_big]
    · push Not at hA₀_big
      by_cases hx_in₀ : n / 100 ≤ (inDegreeIn D x (A₀ ∪ D₀) : ℝ)
      · exact hin_AD₁_transfer x hx_in₀
      · push Not at hx_in₀
        exfalso
        have harc_D₀ : (D.arcCountBetween D₀ D₀ : ℝ) ≤ ε ^ 2 * n ^ 2 := by
          have hm : (D.arcCountBetween D₀ D₀ : ℝ) ≤
              (D.arcCountBetween (A₀ ∪ D₀) (C₀ ∪ D₀) : ℝ) :=
            Nat.cast_le.mpr ((D.arcCountBetween_mono_left subset_union_right _).trans
              (D.arcCountBetween_mono_right _ subset_union_right))
          have harc₀ := ctx.harc₀
          rw [hn_eq] at harc₀
          linarith only [hm, harc₀]
        let HighD₀ : Finset V := D₀.filter (fun d ↦ ε * n ≤ (outDegreeIn D d D₀ : ℝ))
        have hHigh_card : (#HighD₀ : ℝ) ≤ ε * n := by
          have h1 := card_outDegreeIn_ge_of_arcCountBetween_le D D₀ D₀ ctx.hε0 hn_pos
            (by rw [hn_eq]; exact harc_D₀)
          have hdiv : ε ^ 2 / ε = ε := by field_simp [ctx.hε0.ne']
          rw [hn_eq] at h1
          rwa [hdiv] at h1
        let Forb_d : Finset V := HighD₀ ∪ inNeighborsIn D x D₀
        have hForb_card : (#Bad₀ : ℝ) + (#Forb_d : ℝ) < (#D₀ : ℝ) := by
          have hsub_in : inDegreeIn D x D₀ ≤ inDegreeIn D x (A₀ ∪ D₀) :=
            inDegreeIn_mono x subset_union_right
          have h1 : (#Forb_d : ℝ) ≤ (#HighD₀ : ℝ) + (inDegreeIn D x D₀ : ℝ) := by
            exact_mod_cast card_union_le _ _
          have h2 : (inDegreeIn D x D₀ : ℝ) ≤ (inDegreeIn D x (A₀ ∪ D₀) : ℝ) :=
            Nat.cast_le.mpr hsub_in
          linarith only [hD₀_lb, hBad₀_card, hδ₀n_le, hHigh_card, hεn_le, h1, h2, hx_in₀, hn_big]
        obtain ⟨d, hdD₀, hd_good_not, hd_not_Forb⟩ :=
          exists_good_choice_of_deg_ge (Bad := Bad₀) (Forb := Forb_d) le_rfl hForb_card
        have hd_outD₀ : (outDegreeIn D d D₀ : ℝ) < ε * n := by
          by_contra hge; push Not at hge
          exact hd_not_Forb (mem_union_left _ (mem_filter.mpr ⟨hdD₀, hge⟩))
        have hdx_not : ¬ D.Adj d x := fun hdx ↦
          hd_not_Forb (mem_union_right _ (mem_inNeighborsIn_iff.mpr ⟨hdD₀, hdx⟩))
        have hdx_ne : d ≠ x :=
          fun h ↦ disjoint_left.mp ctx.hP₀.disj_BD hxB₀ (h ▸ hdD₀)
        have hore_dx : (3 * n + 2) / 4 ≤ (D.outDegree d : ℝ) + (D.inDegree x : ℝ) := by
          have ho : (oreSum D : ℝ) ≤ (D.outDegree d : ℝ) + (D.inDegree x : ℝ) := by
            exact_mod_cast oreSum_le hdx_ne hdx_not
          have hc := ctx.hore
          rw [hn_eq] at hc
          linarith only [hc, ho]
        have hd_good : IsGoodVertex D δ₀ A₀ B₀ C₀ D₀ d := by
          by_contra hnot; exact hd_good_not ((ctx.hBad₀_eq d).mpr hnot)
        have hd_out_ub : (D.outDegree d : ℝ) ≤ (#A₀ : ℝ) + (#B₀ : ℝ) + δ₀ * n + ε * n := by
          have hsum : D.outDegree d = outDegreeIn D d A₀ + outDegreeIn D d B₀ +
              outDegreeIn D d C₀ + outDegreeIn D d D₀ := by
            have huniv : A₀ ∪ B₀ ∪ C₀ ∪ D₀ = univ := ctx.hP₀.union_eq
            rw [← outDegreeIn_univ, ← huniv,
              outDegreeIn_union_of_disjoint D d (disjoint_union_left.mpr
                ⟨disjoint_union_left.mpr ⟨ctx.hP₀.disj_AD, ctx.hP₀.disj_BD⟩, ctx.hP₀.disj_CD⟩),
              outDegreeIn_union_of_disjoint D d
                (disjoint_union_left.mpr ⟨ctx.hP₀.disj_AC, ctx.hP₀.disj_BC⟩),
              outDegreeIn_union_of_disjoint D d ctx.hP₀.disj_AB]
          have hA_le : (outDegreeIn D d A₀ : ℝ) ≤ (#A₀ : ℝ) :=
            Nat.cast_le.mpr (outDegreeIn_le_card D d A₀)
          have hB_le : (outDegreeIn D d B₀ : ℝ) ≤ (#B₀ : ℝ) :=
            Nat.cast_le.mpr (outDegreeIn_le_card D d B₀)
          have hC_le : (outDegreeIn D d C₀ : ℝ) ≤ δ₀ * n := by
            obtain ⟨_, _, _, hd_props⟩ := hd_good
            obtain ⟨_, _, _, hd_inC⟩ := hd_props hdD₀
            have hori : (outDegreeIn D d C₀ : ℝ) + (inDegreeIn D d C₀ : ℝ) ≤ (#C₀ : ℝ) := by
              exact_mod_cast outDegreeIn_add_inDegreeIn_le ctx.hD d C₀
            rw [hn_eq] at hd_inC
            linarith only [hd_inC, hori]
          have hsumr : (D.outDegree d : ℝ) = (outDegreeIn D d A₀ : ℝ) +
              (outDegreeIn D d B₀ : ℝ) + (outDegreeIn D d C₀ : ℝ) +
              (outDegreeIn D d D₀ : ℝ) := by exact_mod_cast hsum
          linarith only [hsumr, hA_le, hB_le, hC_le, hd_outD₀]
        have hx_in_ub : (D.inDegree x : ℝ) ≤
            (inDegreeIn D x (A₀ ∪ D₀) : ℝ) + (#B₀ : ℝ) + δ₀ * n := by
          have hsum : D.inDegree x = inDegreeIn D x (A₀ ∪ D₀) +
              inDegreeIn D x B₀ + inDegreeIn D x C₀ := by
            have huniv : A₀ ∪ D₀ ∪ B₀ ∪ C₀ = univ := by
              rw [← ctx.hP₀.union_eq]; ext w; simp only [mem_union]; tauto
            have hd1 : Disjoint (A₀ ∪ D₀) B₀ :=
              disjoint_union_left.mpr ⟨ctx.hP₀.disj_AB, ctx.hP₀.disj_BD.symm⟩
            have hd2 : Disjoint (A₀ ∪ D₀ ∪ B₀) C₀ :=
              disjoint_union_left.mpr ⟨disjoint_union_left.mpr
                ⟨ctx.hP₀.disj_AC, ctx.hP₀.disj_CD.symm⟩, ctx.hP₀.disj_BC⟩
            rw [← inDegreeIn_univ, ← huniv, inDegreeIn_union_of_disjoint D x hd2,
              inDegreeIn_union_of_disjoint D x hd1]
          have hB_le : (inDegreeIn D x B₀ : ℝ) ≤ (#B₀ : ℝ) :=
            Nat.cast_le.mpr (inDegreeIn_le_card D x B₀)
          have hC_le : (inDegreeIn D x C₀ : ℝ) ≤ δ₀ * n := by
            obtain ⟨_, hx_props, _, _⟩ := hg₀
            obtain ⟨hx_outC, _⟩ := hx_props hxB₀
            have hori : (outDegreeIn D x C₀ : ℝ) + (inDegreeIn D x C₀ : ℝ) ≤ (#C₀ : ℝ) := by
              exact_mod_cast outDegreeIn_add_inDegreeIn_le ctx.hD x C₀
            rw [hn_eq] at hx_outC
            linarith only [hx_outC, hori]
          have hsumr : (D.inDegree x : ℝ) = (inDegreeIn D x (A₀ ∪ D₀) : ℝ) +
              (inDegreeIn D x B₀ : ℝ) + (inDegreeIn D x C₀ : ℝ) := by exact_mod_cast hsum
          linarith only [hsumr, hB_le, hC_le]
        linarith only [hore_dx, hd_out_ub, hx_in_ub, hA₀_big, hB₀_bounds.2,
          hKεn, hδ₀n_le, hεn_le, hx_in₀, hn_big]

private lemma reassigned_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀) :
    (0 < (Fintype.card V : ℝ)) ∧ ((100000 : ℝ) ≤ (Fintype.card V : ℝ)) ∧
    (δ₀ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) / 1000) ∧
    (δ₁ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) / 1000) ∧
    ((#Bad₀ : ℝ) ≤ δ₀ * (Fintype.card V : ℝ)) := by
  have hn_pos : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by have := ctx.hn_100k; omega)
  have hn_big : (100000 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr ctx.hn_100k
  have hδ₁n_le : δ₁ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) / 1000 :=
    (mul_le_mul_of_nonneg_right ctx.hδ₁_le_1000 hn_pos.le).trans (by linarith only [hn_pos])
  have hδ₀n_le : δ₀ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) / 1000 :=
    (mul_le_mul_of_nonneg_right (ctx.hδ₀_le_δ₁.trans ctx.hδ₁_le_1000) hn_pos.le).trans
      (by linarith only [hn_pos])
  exact ⟨hn_pos, hn_big, hδ₀n_le, hδ₁n_le, ctx.hBad₀_card⟩

private lemma transfer_card_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    {d₀ d₁ : ℕ} (hle : (d₀ : ℝ) ≤ (d₁ : ℝ) + (#Bad₀ : ℝ))
    (hx : (Fintype.card V : ℝ) / 100 ≤ (d₀ : ℝ)) :
    (Fintype.card V : ℝ) / 150 ≤ (d₁ : ℝ) := by
  obtain ⟨_, hn_big, hδ₀n_le, _, hBad₀_card⟩ := reassigned_bounds ctx
  linarith only [hx, hle, hBad₀_card, hδ₀n_le, hn_big]

private lemma in_AD₁_transfer_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    {x : V} (hx : (Fintype.card V : ℝ) / 100 ≤ (inDegreeIn D x (A₀ ∪ D₀) : ℝ)) :
    (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D x (A₁ ∪ D₁) : ℝ) := by
  have hsub : inNeighborsIn D x (A₀ ∪ D₀) ⊆ inNeighborsIn D x (A₁ ∪ D₁) ∪ Bad₀ := by
    intro w hw
    obtain ⟨hwAD₀, hwx⟩ := mem_inNeighborsIn_iff.mp hw
    by_cases hwb : w ∈ Bad₀
    · exact mem_union_right _ hwb
    · refine mem_union_left _ (mem_inNeighborsIn_iff.mpr ⟨?_, hwx⟩)
      rcases mem_union.mp hwAD₀ with h | h
      · exact mem_union_left _ ((ctx.hgood_mem w hwb).1.mpr h)
      · exact mem_union_right _ ((ctx.hgood_mem w hwb).2.2.2.mpr h)
  exact transfer_card_reassigned ctx
    (by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)) hx

private lemma out_CD₁_transfer_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    {x : V} (hx : (Fintype.card V : ℝ) / 100 ≤ (outDegreeIn D x (C₀ ∪ D₀) : ℝ)) :
    (Fintype.card V : ℝ) / 150 ≤ (outDegreeIn D x (C₁ ∪ D₁) : ℝ) := by
  have hsub : outNeighborsIn D x (C₀ ∪ D₀) ⊆ outNeighborsIn D x (C₁ ∪ D₁) ∪ Bad₀ := by
    intro w hw
    obtain ⟨hwCD₀, hxw⟩ := mem_outNeighborsIn_iff.mp hw
    by_cases hwb : w ∈ Bad₀
    · exact mem_union_right _ hwb
    · refine mem_union_left _ (mem_outNeighborsIn_iff.mpr ⟨?_, hxw⟩)
      rcases mem_union.mp hwCD₀ with h | h
      · exact mem_union_left _ ((ctx.hgood_mem w hwb).2.2.1.mpr h)
      · exact mem_union_right _ ((ctx.hgood_mem w hwb).2.2.2.mpr h)
  exact transfer_card_reassigned ctx
    (by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)) hx

private lemma out_AB₁_transfer_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    {x : V} (hx : (Fintype.card V : ℝ) / 100 ≤ (outDegreeIn D x (A₀ ∪ B₀) : ℝ)) :
    (Fintype.card V : ℝ) / 150 ≤ (outDegreeIn D x (A₁ ∪ B₁) : ℝ) := by
  have hsub : outNeighborsIn D x (A₀ ∪ B₀) ⊆ outNeighborsIn D x (A₁ ∪ B₁) ∪ Bad₀ := by
    intro w hw
    obtain ⟨hwAB₀, hxw⟩ := mem_outNeighborsIn_iff.mp hw
    by_cases hwb : w ∈ Bad₀
    · exact mem_union_right _ hwb
    · refine mem_union_left _ (mem_outNeighborsIn_iff.mpr ⟨?_, hxw⟩)
      rcases mem_union.mp hwAB₀ with h | h
      · exact mem_union_left _ ((ctx.hgood_mem w hwb).1.mpr h)
      · exact mem_union_right _ ((ctx.hgood_mem w hwb).2.1.mpr h)
  exact transfer_card_reassigned ctx
    (by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)) hx

private lemma in_BC₁_transfer_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    {x : V} (hx : (Fintype.card V : ℝ) / 100 ≤ (inDegreeIn D x (B₀ ∪ C₀) : ℝ)) :
    (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D x (B₁ ∪ C₁) : ℝ) := by
  have hsub : inNeighborsIn D x (B₀ ∪ C₀) ⊆ inNeighborsIn D x (B₁ ∪ C₁) ∪ Bad₀ := by
    intro w hw
    obtain ⟨hwBC₀, hwx⟩ := mem_inNeighborsIn_iff.mp hw
    by_cases hwb : w ∈ Bad₀
    · exact mem_union_right _ hwb
    · refine mem_union_left _ (mem_inNeighborsIn_iff.mpr ⟨?_, hwx⟩)
      rcases mem_union.mp hwBC₀ with h | h
      · exact mem_union_left _ ((ctx.hgood_mem w hwb).2.1.mpr h)
      · exact mem_union_right _ ((ctx.hgood_mem w hwb).2.2.1.mpr h)
  exact transfer_card_reassigned ctx
    (by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)) hx

private lemma out_AB₁_of_AD₁_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    (hgood₁ : ∀ v : V, v ∉ Bad₀ → IsGoodVertex D δ₁ A₁ B₁ C₁ D₁ v) :
    ∀ x ∈ A₁ ∪ D₁, (Fintype.card V : ℝ) / 150 ≤ (outDegreeIn D x (A₁ ∪ B₁) : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  obtain ⟨hn_pos, hn_big, hδ₀n_le, hδ₁n_le, hBad₀_card⟩ := reassigned_bounds ctx
  have hB_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).2.1
  have hB₀_bounds := abs_le.mp ctx.hB₀_bounds
  have hAC₀_bounds := abs_le.mp ctx.hAC₀_bounds
  rw [hn_eq] at hn_pos hn_big hδ₀n_le hδ₁n_le hBad₀_card hB₀_bounds hAC₀_bounds
  have hKεn : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right ctx.hKε hn_pos.le
  intro x hx
  by_cases hxBad : x ∈ Bad₀
  · rcases mem_union.mp hx with hxA | hxD
    · exact out_AB₁_transfer_reassigned ctx (ctx.hacc_A₁ x hxBad hxA).2
    · exact out_AB₁_transfer_reassigned ctx (ctx.hacc_D₁ x hxBad hxD).2
  · rcases mem_union.mp hx with hxA | hxD
    · obtain ⟨hgA, _, _, _⟩ := hgood₁ x hxBad
      obtain ⟨_, _, hx_outB, _⟩ := hgA hxA
      have hB₁_lb : n / 5 ≤ (#B₁ : ℝ) := by
        linarith only [hB₀_bounds.1, hB_diff.1, hBad₀_card, hδ₀n_le, hKεn]
      have hle : (outDegreeIn D x B₁ : ℝ) ≤ (outDegreeIn D x (A₁ ∪ B₁) : ℝ) :=
        Nat.cast_le.mpr (outDegreeIn_mono x subset_union_right)
      rw [hn_eq] at hx_outB ⊢
      linarith only [hB₁_lb, hx_outB, hle, hδ₁n_le, hn_big]
    · have hxD₀ : x ∈ D₀ := (ctx.hgood_mem x hxBad).2.2.2.mp hxD
      have hg₀ : IsGoodVertex D δ₀ A₀ B₀ C₀ D₀ x := by
        by_contra hnot; exact hxBad ((ctx.hBad₀_eq x).mpr hnot)
      obtain ⟨_, _, _, hgD⟩ := hg₀
      obtain ⟨hx_outB, _, hx_outA, _⟩ := hgD hxD₀
      have hsum : (outDegreeIn D x (A₀ ∪ B₀) : ℝ) =
          (outDegreeIn D x A₀ : ℝ) + (outDegreeIn D x B₀ : ℝ) := by
        exact_mod_cast outDegreeIn_union_of_disjoint D x ctx.hP₀.disj_AB
      have hAB₀_ge : (Fintype.card V : ℝ) / 100 ≤ (outDegreeIn D x (A₀ ∪ B₀) : ℝ) := by
        have hA0_nn : 0 ≤ (#A₀ : ℝ) := Nat.cast_nonneg _
        rw [hn_eq] at hx_outA hx_outB ⊢
        linarith only [hsum, hx_outA, hx_outB, hAC₀_bounds.1, hA0_nn, hKεn, hδ₀n_le, hn_big]
      exact out_AB₁_transfer_reassigned ctx hAB₀_ge

private lemma in_BC₁_of_CD₁_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    (hgood₁ : ∀ v : V, v ∉ Bad₀ → IsGoodVertex D δ₁ A₁ B₁ C₁ D₁ v) :
    ∀ x ∈ C₁ ∪ D₁, (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D x (B₁ ∪ C₁) : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  obtain ⟨hn_pos, hn_big, hδ₀n_le, hδ₁n_le, hBad₀_card⟩ := reassigned_bounds ctx
  have hB_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).2.1
  have hB₀_bounds := abs_le.mp ctx.hB₀_bounds
  have hAC₀_bounds := abs_le.mp ctx.hAC₀_bounds
  rw [hn_eq] at hn_pos hn_big hδ₀n_le hδ₁n_le hBad₀_card hB₀_bounds hAC₀_bounds
  have hKεn : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right ctx.hKε hn_pos.le
  intro x hx
  by_cases hxBad : x ∈ Bad₀
  · rcases mem_union.mp hx with hxC | hxD
    · exact in_BC₁_transfer_reassigned ctx (ctx.hacc_C₁ x hxBad hxC).1
    · exact in_BC₁_transfer_reassigned ctx (ctx.hacc_D₁ x hxBad hxD).1
  · rcases mem_union.mp hx with hxC | hxD
    · obtain ⟨_, _, hgC, _⟩ := hgood₁ x hxBad
      obtain ⟨_, _, _, hx_inB⟩ := hgC hxC
      have hB₁_lb : n / 5 ≤ (#B₁ : ℝ) := by
        linarith only [hB₀_bounds.1, hB_diff.1, hBad₀_card, hδ₀n_le, hKεn]
      have hle : (inDegreeIn D x B₁ : ℝ) ≤ (inDegreeIn D x (B₁ ∪ C₁) : ℝ) :=
        Nat.cast_le.mpr (inDegreeIn_mono x subset_union_left)
      rw [hn_eq] at hx_inB ⊢
      linarith only [hB₁_lb, hx_inB, hle, hδ₁n_le, hn_big]
    · have hxD₀ : x ∈ D₀ := (ctx.hgood_mem x hxBad).2.2.2.mp hxD
      have hg₀ : IsGoodVertex D δ₀ A₀ B₀ C₀ D₀ x := by
        by_contra hnot; exact hxBad ((ctx.hBad₀_eq x).mpr hnot)
      obtain ⟨_, _, _, hgD⟩ := hg₀
      obtain ⟨_, hx_inB, _, hx_inC⟩ := hgD hxD₀
      have hsum : (inDegreeIn D x (B₀ ∪ C₀) : ℝ) =
          (inDegreeIn D x B₀ : ℝ) + (inDegreeIn D x C₀ : ℝ) := by
        exact_mod_cast inDegreeIn_union_of_disjoint D x ctx.hP₀.disj_BC
      have hBC₀_ge : (Fintype.card V : ℝ) / 100 ≤ (inDegreeIn D x (B₀ ∪ C₀) : ℝ) := by
        have hC0_nn : 0 ≤ (#C₀ : ℝ) := Nat.cast_nonneg _
        rw [hn_eq] at hx_inB hx_inC ⊢
        linarith only [hsum, hx_inB, hx_inC, hAC₀_bounds.1, hC0_nn, hKεn, hδ₀n_le, hn_big]
      exact in_BC₁_transfer_reassigned ctx hBC₀_ge

private lemma extend_sp_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    (hC₁_lb : (Fintype.card V : ℝ) / 5 ≤ (#C₁ : ℝ))
    (hD₁_lb : (Fintype.card V : ℝ) / 5 ≤ (#D₁ : ℝ))
    (hgood₁ : ∀ v : V, v ∉ Bad₀ → IsGoodVertex D δ₁ A₁ B₁ C₁ D₁ v)
    (hin_AD₁_of_B₁ : ∀ x ∈ B₁, (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D x (A₁ ∪ D₁) : ℝ))
    (hout_CD₁_of_BC₁ : ∀ x ∈ B₁ ∪ C₁, (Fintype.card V : ℝ) / 150 ≤ (outDegreeIn D x (C₁ ∪ D₁) : ℝ))
    (hin_AD₁_of_AB₁ : ∀ x ∈ A₁ ∪ B₁, (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D x (A₁ ∪ D₁) : ℝ))
    (hout_AB₁_of_AD₁ : ∀ x ∈ A₁ ∪ D₁, (Fintype.card V : ℝ) / 150 ≤ (outDegreeIn D x (A₁ ∪ B₁) : ℝ))
    (hin_BC₁_of_CD₁ : ∀ x ∈ C₁ ∪ D₁, (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D x (B₁ ∪ C₁) : ℝ))
    {u v : V} {W : Finset V}
    (hsp : IsSpecialArc D A₁ B₁ C₁ D₁ u v) (hW : #W ≤ 20) (huW : u ∉ W) (hvW : v ∉ W) :
    ∃ (k : ℕ) (P : Fin (k + 1) → V),
      Odd k ∧ IsDProperPath D δ₁ A₀ B₀ C₀ D₀ k P ∧ Disjoint (univ.image P) W := by
  have htransport : ∀ {k : ℕ} {P : Fin (k + 1) → V},
      IsDProperPath D δ₁ A₁ B₁ C₁ D₁ k P → P 0 ∉ Bad₀ → P (Fin.last k) ∉ Bad₀ →
      IsDProperPath D δ₁ A₀ B₀ C₀ D₀ k P := by
    intro k P hP h0 hlast
    have hg0 : IsGoodVertex D δ₀ A₀ B₀ C₀ D₀ (P 0) := by
      by_contra hnot; exact h0 ((ctx.hBad₀_eq (P 0)).mpr hnot)
    have hglast : IsGoodVertex D δ₀ A₀ B₀ C₀ D₀ (P (Fin.last k)) := by
      by_contra hnot; exact hlast ((ctx.hBad₀_eq (P (Fin.last k))).mpr hnot)
    exact
      { injective := hP.injective
        one_le_k := hP.one_le_k
        order_le_ten := hP.order_le_ten
        step_adj := hP.step_adj
        last_forward := hP.last_forward
        start_good := ⟨(ctx.hgood_mem (P 0) h0).2.2.2.mp hP.start_good.1,
          isGoodVertex_mono_delta ctx.hδ₀_le_δ₁ hg0⟩
        end_good := ⟨(ctx.hgood_mem (P (Fin.last k)) hlast).2.2.2.mp hP.end_good.1,
          isGoodVertex_mono_delta ctx.hδ₀_le_δ₁ hglast⟩ }
  have hBad₀_card_δ₁ : (#Bad₀ : ℝ) ≤ δ₁ * (Fintype.card V : ℝ) := by
    have hn_pos : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have h1 : δ₀ * (Fintype.card V : ℝ) ≤ δ₁ * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right ctx.hδ₀_le_δ₁ hn_pos
    exact ctx.hBad₀_card.trans h1
  rcases hsp with ⟨huv, ⟨hu_AD, hv_CD⟩ | ⟨hu_BC, hv_AB⟩⟩
  · obtain ⟨k, P, hk, hP, h0, hlast, hdisj⟩ :=
      extend_backward_specialArc ctx.hD ctx.hδ₁_le_4M ctx.hn_100k hC₁_lb hD₁_lb
        hin_AD₁_of_B₁ hgood₁ hBad₀_card_δ₁ huv
        (hout_AB₁_of_AD₁ u hu_AD) (hin_BC₁_of_CD₁ v hv_CD) hW huW hvW
    exact ⟨k, P, hk, htransport hP h0 hlast, hdisj⟩
  · obtain ⟨k, P, hk, hP, h0, hlast, hdisj⟩ :=
      extend_forward_specialArc ctx.hD ctx.hδ₁_le_4M ctx.hn_100k hC₁_lb hD₁_lb
        hgood₁ hBad₀_card_δ₁ huv
        (hout_CD₁_of_BC₁ u hu_BC) (hin_AD₁_of_AB₁ v hv_AB) hW huW hvW
    exact ⟨k, P, hk, htransport hP h0 hlast, hdisj⟩

private lemma out_CD₁_of_BC₁_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    (hC₁_lb : (Fintype.card V : ℝ) / 5 ≤ (#C₁ : ℝ))
    (hD₁_lb : (Fintype.card V : ℝ) / 5 ≤ (#D₁ : ℝ))
    (hgood₁ : ∀ v : V, v ∉ Bad₀ → IsGoodVertex D δ₁ A₁ B₁ C₁ D₁ v) :
    ∀ x ∈ B₁ ∪ C₁, (Fintype.card V : ℝ) / 150 ≤ (outDegreeIn D x (C₁ ∪ D₁) : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_100k; omega)
  have hn_big : (100000 : ℝ) ≤ n := Nat.cast_le.mpr ctx.hn_100k
  have hδ₁n_le : δ₁ * n ≤ n / 1000 :=
    (mul_le_mul_of_nonneg_right ctx.hδ₁_le_1000 hn_pos.le).trans (by linarith only [hn_pos])
  intro x hx
  by_cases hxBad : x ∈ Bad₀
  · rcases mem_union.mp hx with hxB | hxC
    · exact out_CD₁_transfer_reassigned ctx (ctx.hacc_B₁ x hxBad hxB).2
    · exact out_CD₁_transfer_reassigned ctx (ctx.hacc_C₁ x hxBad hxC).2
  · obtain ⟨_, hgB, hgC, _⟩ := hgood₁ x hxBad
    rcases mem_union.mp hx with hxB | hxC
    · obtain ⟨hx_outC, _⟩ := hgB hxB
      have hle : (outDegreeIn D x C₁ : ℝ) ≤ (outDegreeIn D x (C₁ ∪ D₁) : ℝ) :=
        Nat.cast_le.mpr (outDegreeIn_mono x subset_union_left)
      rw [hn_eq] at hC₁_lb hx_outC ⊢
      linarith only [hC₁_lb, hx_outC, hle, hδ₁n_le, hn_big]
    · obtain ⟨_, _, hx_outD, _⟩ := hgC hxC
      have hle : (outDegreeIn D x D₁ : ℝ) ≤ (outDegreeIn D x (C₁ ∪ D₁) : ℝ) :=
        Nat.cast_le.mpr (outDegreeIn_mono x subset_union_right)
      rw [hn_eq] at hD₁_lb hx_outD ⊢
      linarith only [hD₁_lb, hx_outD, hle, hδ₁n_le, hn_big]

private lemma in_AD₁_of_AB₁_reassigned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    (hD₁_lb : (Fintype.card V : ℝ) / 5 ≤ (#D₁ : ℝ))
    (hgood₁ : ∀ v : V, v ∉ Bad₀ → IsGoodVertex D δ₁ A₁ B₁ C₁ D₁ v)
    (hin_AD₁_of_B₁ : ∀ x ∈ B₁, (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D x (A₁ ∪ D₁) : ℝ)) :
    ∀ x ∈ A₁ ∪ B₁, (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D x (A₁ ∪ D₁) : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_100k; omega)
  have hn_big : (100000 : ℝ) ≤ n := Nat.cast_le.mpr ctx.hn_100k
  have hδ₁n_le : δ₁ * n ≤ n / 1000 :=
    (mul_le_mul_of_nonneg_right ctx.hδ₁_le_1000 hn_pos.le).trans (by linarith only [hn_pos])
  intro x hx
  rcases mem_union.mp hx with hxA | hxB
  · by_cases hxBad : x ∈ Bad₀
    · exact in_AD₁_transfer_reassigned ctx (ctx.hacc_A₁ x hxBad hxA).1
    · obtain ⟨hgA, _, _, _⟩ := hgood₁ x hxBad
      obtain ⟨_, _, _, hx_inD⟩ := hgA hxA
      have hle : (inDegreeIn D x D₁ : ℝ) ≤ (inDegreeIn D x (A₁ ∪ D₁) : ℝ) :=
        Nat.cast_le.mpr (inDegreeIn_mono x subset_union_right)
      rw [hn_eq] at hD₁_lb hx_inD ⊢
      linarith only [hD₁_lb, hx_inD, hle, hδ₁n_le, hn_big]
  · exact hin_AD₁_of_B₁ x hxB

private lemma exists_two_disjoint_dProperPaths_of_ctx_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀)
    (hA₁_le_C₁ : #A₁ ≤ #C₁)
    (hsp_prop : ∀ (E : Digraph V),
      E.IsOriented → (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum E : ℝ) →
      ∀ {A B C D_part : Finset V},
        IsNicePartition E δ₁ (K + 2) A B C D_part →
        ∃ u₁ v₁ u₂ v₂ : V,
          IsSpecialArc E A B C D_part u₁ v₁ ∧
          IsSpecialArc E A B C D_part u₂ v₂ ∧
          Disjoint ({u₁, v₁} : Finset V) ({u₂, v₂} : Finset V)) :
    ∃ (k₁ k₂ : ℕ) (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V),
      Odd k₁ ∧ Odd k₂ ∧
      IsDProperPath D δ₁ A₀ B₀ C₀ D₀ k₁ P₁ ∧
      IsDProperPath D δ₁ A₀ B₀ C₀ D₀ k₂ P₂ ∧
      Disjoint (univ.image P₁) (univ.image P₂) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_100k; omega)
  have hδ₀n_le : δ₀ * n ≤ n / 1000 :=
    (mul_le_mul_of_nonneg_right (ctx.hδ₀_le_δ₁.trans ctx.hδ₁_le_1000) hn_pos.le).trans
      (by linarith only [hn_pos])
  have hBad₀_card : (#Bad₀ : ℝ) ≤ δ₀ * n := ctx.hBad₀_card
  have hA_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).1
  have hC_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).2.2.1
  have hD_diff := card_diff_of_reassigned fun v hv ↦ (ctx.hgood_mem v hv).2.2.2
  have hD₀_bounds := abs_le.mp ctx.hD₀_bounds
  have hAC₀_bounds := abs_le.mp ctx.hAC₀_bounds
  rw [hn_eq] at hD₀_bounds hAC₀_bounds
  have hKεn : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right ctx.hKε hn_pos.le
  have hA₁_le_C₁r : (#A₁ : ℝ) ≤ (#C₁ : ℝ) := Nat.cast_le.mpr hA₁_le_C₁
  have hC₁_lb : (Fintype.card V : ℝ) / 5 ≤ (#C₁ : ℝ) := by
    rw [hn_eq]
    linarith only [hAC₀_bounds.1, hA_diff.1, hC_diff.1, hA₁_le_C₁r, hBad₀_card, hδ₀n_le, hKεn]
  have hD₁_lb : (Fintype.card V : ℝ) / 5 ≤ (#D₁ : ℝ) := by
    rw [hn_eq]
    linarith only [hD₀_bounds.1, hD_diff.1, hBad₀_card, hδ₀n_le, hKεn]
  have hD₀_lb : (Fintype.card V : ℝ) / 5 ≤ (#D₀ : ℝ) := by
    rw [hn_eq]
    linarith only [hD₀_bounds.1, hKεn]
  have hnice₁ : IsNicePartition D δ₁ (K + 2) A₁ B₁ C₁ D₁ := nice₁_of_reassigned ctx hA₁_le_C₁
  have hgood₁ : ∀ v : V, v ∉ Bad₀ → IsGoodVertex D δ₁ A₁ B₁ C₁ D₁ v := good₁_of_reassigned ctx
  have hin_AD₁_of_B₁ :=
    inAD₁_of_B₁_reassigned ctx hD₀_lb fun x hx ↦ in_AD₁_transfer_reassigned ctx hx
  have hout_CD₁_of_BC₁ := out_CD₁_of_BC₁_reassigned ctx hC₁_lb hD₁_lb hgood₁
  have hin_AD₁_of_AB₁ := in_AD₁_of_AB₁_reassigned ctx hD₁_lb hgood₁ hin_AD₁_of_B₁
  have hout_AB₁_of_AD₁ := out_AB₁_of_AD₁_reassigned ctx hgood₁
  have hin_BC₁_of_CD₁ := in_BC₁_of_CD₁_reassigned ctx hgood₁
  obtain ⟨u₁, v₁, u₂, v₂, hsp₁, hsp₂, hsp_disj⟩ := hsp_prop D ctx.hD ctx.hore hnice₁
  have hW₁_card : #({u₂, v₂} : Finset V) ≤ 20 :=
    (card_insert_le u₂ {v₂}).trans (by simp)
  have hu₁_not_W₁ : u₁ ∉ ({u₂, v₂} : Finset V) :=
    disjoint_left.mp hsp_disj (mem_insert_self u₁ {v₁})
  have hv₁_not_W₁ : v₁ ∉ ({u₂, v₂} : Finset V) :=
    disjoint_left.mp hsp_disj (mem_insert_of_mem (mem_singleton_self v₁))
  obtain ⟨k₁, P₁, hk₁, hP₁, hP₁_disj⟩ :=
    extend_sp_reassigned ctx hC₁_lb hD₁_lb hgood₁ hin_AD₁_of_B₁ hout_CD₁_of_BC₁
      hin_AD₁_of_AB₁ hout_AB₁_of_AD₁ hin_BC₁_of_CD₁ hsp₁ hW₁_card hu₁_not_W₁ hv₁_not_W₁
  have hW₂_card : #(univ.image P₁) ≤ 20 := by
    calc #(univ.image P₁) ≤ #(univ : Finset (Fin (k₁ + 1))) := card_image_le
      _ = k₁ + 1 := card_fin _
      _ ≤ 20 := by have := hP₁.order_le_ten; omega
  have hu₂_not_W₂ : u₂ ∉ univ.image P₁ :=
    disjoint_right.mp hP₁_disj (mem_insert_self u₂ {v₂})
  have hv₂_not_W₂ : v₂ ∉ univ.image P₁ :=
    disjoint_right.mp hP₁_disj (mem_insert_of_mem (mem_singleton_self v₂))
  obtain ⟨k₂, P₂, hk₂, hP₂, hP₂_disj⟩ :=
    extend_sp_reassigned ctx hC₁_lb hD₁_lb hgood₁ hin_AD₁_of_B₁ hout_CD₁_of_BC₁
      hin_AD₁_of_AB₁ hout_AB₁_of_AD₁ hin_BC₁_of_CD₁ hsp₂ hW₂_card hu₂_not_W₂ hv₂_not_W₂
  exact ⟨k₁, k₂, P₁, P₂, hk₁, hk₂, hP₁, hP₂, hP₂_disj.symm⟩

/-- **Two vertex-disjoint `D`-proper paths with prescribed `δ` ceiling (Lemma 4.5)**:
given `K ≥ 0` and `δ_max > 0`, for sufficiently small `ε > 0` (`ε ≪ 1`) and sufficiently large `n`,
any `n`-vertex oriented graph `D` with `σ_{+-}(D) ≥ (3n + 2) / 4` and an `(ε, K)`-nice partition
`(A, B, C, D_part)` contains two vertex-disjoint `D`-proper paths `P₁` and `P₂` with respect to
some `δ` satisfying `ε ≤ δ ≤ δ_max`. -/
theorem exists_two_disjoint_dProperPaths_le {K δ_max : ℝ} (hK : 0 ≤ K) (hδ_max : 0 < δ_max) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ δ : ℝ, ε ≤ δ ∧ δ ≤ δ_max ∧
        ∃ n₀ : ℕ, 100000 ≤ n₀ ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
            D.IsOriented → n₀ ≤ Fintype.card V →
            (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum D : ℝ) →
            ∀ {A₀ B₀ C₀ D₀ : Finset V},
              IsNicePartition D ε K A₀ B₀ C₀ D₀ →
              ∃ (k₁ k₂ : ℕ) (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V),
                IsDProperPath D δ A₀ B₀ C₀ D₀ k₁ P₁ ∧
                IsDProperPath D δ A₀ B₀ C₀ D₀ k₂ P₂ ∧
                Disjoint (univ.image P₁) (univ.image P₂) := by
  classical
  obtain ⟨δ_sp, hδ_sp_pos, hsp_fn⟩ := exists_disjoint_specialArcs (K := K + 2) (by positivity)
  let δ_cap : ℝ := min δ_max (min (1 / 1000) (min δ_sp (1 / 4000000)))
  have hδ_cap_pos : 0 < δ_cap := by positivity
  let δ₀_max : ℝ := min (δ_cap / 3) ((δ_cap / 4) ^ 2)
  have hδ₀_max_pos : 0 < δ₀_max := by positivity
  obtain ⟨ε_bad, hε_bad_pos, hbad_fn⟩ :=
    exists_badVertices_bound_of_nicePartition_le (c₀ := 0) (by norm_num) hK hδ₀_max_pos
  let ε_K : ℝ := 1 / (100 * (K + 1))
  let ε_cap : ℝ := min ε_bad (min ε_K (min (δ_cap / 4) ((δ_cap / 4) ^ 2)))
  refine ⟨ε_cap, by positivity, fun {ε} hε0 hεε_cap ↦ ?_⟩
  have hε_le_bad : ε ≤ ε_bad := hεε_cap.trans (min_le_left _ _)
  have hε_le_K : ε ≤ ε_K := hεε_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le_q : ε ≤ δ_cap / 4 :=
    hεε_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_le_q2 : ε ≤ (δ_cap / 4) ^ 2 :=
    hεε_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨δ₀, hε_le_δ₀, hδ₀_le_max, n_bad, _, hbad_prop⟩ := hbad_fn hε0 hε_le_bad
  have hδ₀_pos : 0 < δ₀ := lt_of_lt_of_le hε0 hε_le_δ₀
  have hδ₀_le_third : δ₀ ≤ δ_cap / 3 := hδ₀_le_max.trans (min_le_left _ _)
  have hδ₀_le_q2 : δ₀ ≤ (δ_cap / 4) ^ 2 := hδ₀_le_max.trans (min_le_right _ _)
  let δ₁ : ℝ := max (3 * δ₀) (2 * Real.sqrt (ε ^ 2 + 2 * δ₀))
  have h3δ₀_le_δ₁ : 3 * δ₀ ≤ δ₁ := le_max_left _ _
  have h2sq_le_δ₁ : 2 * Real.sqrt (ε ^ 2 + 2 * δ₀) ≤ δ₁ := le_max_right _ _
  have hδ₁_pos : 0 < δ₁ := by linarith
  have hδ₁_le_cap : δ₁ ≤ δ_cap := by
    refine max_le (by linarith only [hδ₀_le_third]) ?_
    have hε2 : ε ^ 2 ≤ (δ_cap / 4) ^ 2 := by
      have : ε ≤ 1 := hε_le_q.trans (by
        have : δ_cap ≤ 1 / 1000 := (min_le_right _ _).trans (min_le_left _ _)
        linarith)
      nlinarith
    have hsum : ε ^ 2 + 2 * δ₀ ≤ (δ_cap / 2) ^ 2 := by
      have : (δ_cap / 4) ^ 2 + 2 * (δ_cap / 4) ^ 2 ≤ (δ_cap / 2) ^ 2 := by nlinarith
      linarith only [hε2, hδ₀_le_q2, this]
    have hrt : Real.sqrt (ε ^ 2 + 2 * δ₀) ≤ δ_cap / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
    linarith
  have hδ₁_le_max : δ₁ ≤ δ_max := hδ₁_le_cap.trans (min_le_left _ _)
  have hδ₁_le_1000 : δ₁ ≤ 1 / 1000 :=
    hδ₁_le_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁_le_sp : δ₁ ≤ δ_sp :=
    hδ₁_le_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ₁_le_4M : δ₁ ≤ 1 / 4000000 :=
    hδ₁_le_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ₀_le_δ₁ : δ₀ ≤ δ₁ := by linarith
  have hε_le_δ₁ : ε ≤ δ₁ := hε_le_δ₀.trans hδ₀_le_δ₁
  have hsq_le_δ₁ : ε ^ 2 + 2 * δ₀ ≤ (δ₁ / 2) ^ 2 := by
    have hrt : Real.sqrt (ε ^ 2 + 2 * δ₀) ≤ δ₁ / 2 := by linarith
    exact (Real.sqrt_le_iff.mp hrt).2
  have hKε : K * ε ≤ 1 / 100 := by
    have h1 : ε ≤ 1 / (100 * (K + 1)) := hε_le_K
    have h2 : ε * (100 * (K + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hK, hε0]
  obtain ⟨n_sp, _, hsp_prop⟩ := hsp_fn hδ₁_pos hδ₁_le_sp
  refine ⟨δ₁, hε_le_δ₁, hδ₁_le_max, max 100000 (max n_bad n_sp), le_max_left _ _,
    fun {V} _ _ D hD hn₀ hore {A₀ B₀ C₀ D₀} hnice ↦ ?_⟩
  have hn_100k : 100000 ≤ Fintype.card V := (le_max_left _ _).trans hn₀
  have hn_bad : n_bad ≤ Fintype.card V :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn₀
  have hn_sp : n_sp ≤ Fintype.card V :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn₀
  let n : ℝ := (Fintype.card V : ℝ)
  have hore_zero : (3 / 4 - 0 * ε) * n ≤ (oreSum D : ℝ) := by linarith only [hore]
  have hbad_δ₀ := hbad_prop D hD hn_bad hore_zero hnice
  let Bad₀ : Finset V := univ.filter (fun v ↦ IsBadVertex D δ₀ A₀ B₀ C₀ D₀ v)
  let tag : V → Fin 4 := fun v ↦
    if v ∉ Bad₀ then
      if v ∈ A₀ then 0 else if v ∈ B₀ then 1 else if v ∈ C₀ then 2 else 3
    else
      if IsAcceptable D (A₀ ∪ D₀) (A₀ ∪ B₀) v then 0
      else if IsAcceptable D (A₀ ∪ D₀) (C₀ ∪ D₀) v then 1
      else if IsAcceptable D (B₀ ∪ C₀) (C₀ ∪ D₀) v then 2
      else 3
  let A₁ : Finset V := univ.filter (fun v ↦ tag v = 0)
  let B₁ : Finset V := univ.filter (fun v ↦ tag v = 1)
  let C₁ : Finset V := univ.filter (fun v ↦ tag v = 2)
  let D₁ : Finset V := univ.filter (fun v ↦ tag v = 3)
  have hP₁ : IsPartition4 A₁ B₁ C₁ D₁ :=
    { disj_AB := disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [A₁, B₁, mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      disj_AC := disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [A₁, C₁, mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      disj_AD := disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [A₁, D₁, mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      disj_BC := disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [B₁, C₁, mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      disj_BD := disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [B₁, D₁, mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      disj_CD := disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [C₁, D₁, mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      union_eq := by
        ext v
        simp only [A₁, B₁, C₁, D₁, mem_union, mem_filter, mem_univ, true_and, iff_true]
        rcases htv : tag v with ⟨val, hval⟩
        interval_cases val
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr rfl }
  have hgood_mem : ∀ v : V, v ∉ Bad₀ →
      (v ∈ A₁ ↔ v ∈ A₀) ∧ (v ∈ B₁ ↔ v ∈ B₀) ∧ (v ∈ C₁ ↔ v ∈ C₀) ∧ (v ∈ D₁ ↔ v ∈ D₀) := by
    intro v hv
    have htag : tag v = if v ∈ A₀ then 0 else if v ∈ B₀ then 1 else if v ∈ C₀ then 2 else 3 := by
      simp only [tag, hv, not_false_eq_true, ↓reduceIte]
    rcases hnice.part.mem_cases v with ha | hb | hc | hd
    · have hb : v ∉ B₀ := disjoint_left.mp hnice.part.disj_AB ha
      have hc : v ∉ C₀ := disjoint_left.mp hnice.part.disj_AC ha
      have hd : v ∉ D₀ := disjoint_left.mp hnice.part.disj_AD ha
      have ht : tag v = 0 := by simp [htag, ha]
      simp [A₁, B₁, C₁, D₁, ht, ha, hb, hc, hd]
    · have ha : v ∉ A₀ := disjoint_right.mp hnice.part.disj_AB hb
      have hc : v ∉ C₀ := disjoint_left.mp hnice.part.disj_BC hb
      have hd : v ∉ D₀ := disjoint_left.mp hnice.part.disj_BD hb
      have ht : tag v = 1 := by simp [htag, ha, hb]
      simp [A₁, B₁, C₁, D₁, ht, ha, hb, hc, hd]
    · have ha : v ∉ A₀ := disjoint_right.mp hnice.part.disj_AC hc
      have hb : v ∉ B₀ := disjoint_right.mp hnice.part.disj_BC hc
      have hd : v ∉ D₀ := disjoint_left.mp hnice.part.disj_CD hc
      have ht : tag v = 2 := by simp [htag, ha, hb, hc]
      simp [A₁, B₁, C₁, D₁, ht, ha, hb, hc, hd]
    · have ha : v ∉ A₀ := disjoint_right.mp hnice.part.disj_AD hd
      have hb : v ∉ B₀ := disjoint_right.mp hnice.part.disj_BD hd
      have hc : v ∉ C₀ := disjoint_right.mp hnice.part.disj_CD hd
      have ht : tag v = 3 := by simp [htag, ha, hb, hc]
      simp [A₁, B₁, C₁, D₁, ht, ha, hb, hc, hd]
  let ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ :=
    { hK := hK
      hε0 := hε0
      hδ₀_pos := hδ₀_pos
      hδ₁_pos := hδ₁_pos
      hδ₀_le_δ₁ := hδ₀_le_δ₁
      hδ₁_le_1000 := hδ₁_le_1000
      hδ₁_le_4M := hδ₁_le_4M
      h3δ₀_le_δ₁ := h3δ₀_le_δ₁
      hsq_le_δ₁ := hsq_le_δ₁
      hKε := hKε
      hD := hD
      hn_100k := hn_100k
      hore := hore
      hP₀ := hnice.part
      hAC₀_bounds := hnice.card_AC_close
      hB₀_bounds := hnice.card_B_close
      hD₀_bounds := hnice.card_D_close
      harc₀ := hnice.arcCount_AD_CD_le
      hBad₀_eq := fun v ↦ by simp [Bad₀]
      hBad₀_card := hbad_δ₀
      hP₁ := hP₁
      hgood_mem := hgood_mem
      hacc_A₁ := fun v hv hvA₁ ↦ by
        simp only [A₁, mem_filter, mem_univ, true_and, tag, hv, not_true_eq_false,
          ↓reduceIte] at hvA₁
        by_cases h1 : IsAcceptable D (A₀ ∪ D₀) (A₀ ∪ B₀) v
        · exact h1
        · simp only [h1, ↓reduceIte] at hvA₁
          split_ifs at hvA₁ <;> cases hvA₁
      hacc_B₁ := fun v hv hvB₁ ↦ by
        simp only [B₁, mem_filter, mem_univ, true_and, tag, hv, not_true_eq_false,
          ↓reduceIte] at hvB₁
        by_cases h1 : IsAcceptable D (A₀ ∪ D₀) (A₀ ∪ B₀) v
        · simp only [h1, ↓reduceIte] at hvB₁; cases hvB₁
        · by_cases h2 : IsAcceptable D (A₀ ∪ D₀) (C₀ ∪ D₀) v
          · exact h2
          · simp only [h1, h2, ↓reduceIte] at hvB₁
            split_ifs at hvB₁ <;> cases hvB₁
      hacc_C₁ := fun v hv hvC₁ ↦ by
        simp only [C₁, mem_filter, mem_univ, true_and, tag, hv, not_true_eq_false,
          ↓reduceIte] at hvC₁
        by_cases h1 : IsAcceptable D (A₀ ∪ D₀) (A₀ ∪ B₀) v
        · simp only [h1, ↓reduceIte] at hvC₁; cases hvC₁
        · by_cases h2 : IsAcceptable D (A₀ ∪ D₀) (C₀ ∪ D₀) v
          · simp only [h1, h2, ↓reduceIte] at hvC₁; cases hvC₁
          · by_cases h3 : IsAcceptable D (B₀ ∪ C₀) (C₀ ∪ D₀) v
            · exact h3
            · simp only [h1, h2, h3, ↓reduceIte] at hvC₁; cases hvC₁
      hacc_D₁ := fun v hv hvD₁ ↦ by
        simp only [D₁, mem_filter, mem_univ, true_and, tag, hv, not_true_eq_false,
          ↓reduceIte] at hvD₁
        rcases exists_reassign_tag hD hn_100k hore hnice.part v with r1 | r2 | r3 | r4
        · simp only [r1, ↓reduceIte] at hvD₁; cases hvD₁
        · by_cases h1 : IsAcceptable D (A₀ ∪ D₀) (A₀ ∪ B₀) v
          · simp only [h1, ↓reduceIte] at hvD₁; cases hvD₁
          · simp only [h1, r2, ↓reduceIte] at hvD₁; cases hvD₁
        · by_cases h1 : IsAcceptable D (A₀ ∪ D₀) (A₀ ∪ B₀) v
          · simp only [h1, ↓reduceIte] at hvD₁; cases hvD₁
          · by_cases h2 : IsAcceptable D (A₀ ∪ D₀) (C₀ ∪ D₀) v
            · simp only [h1, h2, ↓reduceIte] at hvD₁; cases hvD₁
            · simp only [h1, h2, r3, ↓reduceIte] at hvD₁; cases hvD₁
        · exact r4 }
  by_cases hA₁_le_C₁ : #A₁ ≤ #C₁
  · obtain ⟨k₁, k₂, P₁, P₂, _, _, hP₁, hP₂, hdisj⟩ :=
      exists_two_disjoint_dProperPaths_of_ctx_le ctx hA₁_le_C₁
        (fun E hE hEore {_ _ _ _} hN ↦ hsp_prop E hE hn_sp hEore hN)
    exact ⟨k₁, k₂, P₁, P₂, hP₁, hP₂, hdisj⟩
  · push Not at hA₁_le_C₁
    obtain ⟨k₁, k₂, Q₁, Q₂, hk₁, hk₂, hQ₁, hQ₂, hdisj⟩ :=
      exists_two_disjoint_dProperPaths_of_ctx_le ctx.reverse_swapAC hA₁_le_C₁.le
        (fun E hE hEore {_ _ _ _} hN ↦ hsp_prop E hE hn_sp hEore hN)
    refine ⟨k₁, k₂, fun i : Fin (k₁ + 1) ↦ Q₁ i.rev, fun i : Fin (k₂ + 1) ↦ Q₂ i.rev,
      isDProperPath_reverse_swapAC hk₁ hQ₁, isDProperPath_reverse_swapAC hk₂ hQ₂, ?_⟩
    have himg₁ : univ.image (fun i : Fin (k₁ + 1) ↦ Q₁ i.rev) = univ.image Q₁ := by
      ext x; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa using hi⟩⟩
    have himg₂ : univ.image (fun i : Fin (k₂ + 1) ↦ Q₂ i.rev) = univ.image Q₂ := by
      ext x; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa using hi⟩⟩
    rwa [himg₁, himg₂]

/-- **Two vertex-disjoint `D`-proper paths (Lemma 4.5)**:
given `K ≥ 0`, for sufficiently small `ε > 0` (`ε ≪ 1`) and sufficiently large `n`, any
`n`-vertex oriented graph `D` with `σ_{+-}(D) ≥ (3n + 2) / 4` and an `(ε, K)`-nice partition
`(A, B, C, D_part)` contains two vertex-disjoint `D`-proper paths `P₁` and `P₂` with respect to
some `δ` satisfying `ε ≤ δ ≤ 1 / 1000`. -/
theorem exists_two_disjoint_dProperPaths {K : ℝ} (hK : 0 ≤ K) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ δ : ℝ, ε ≤ δ ∧ δ ≤ 1 / 1000 ∧
        ∃ n₀ : ℕ, 100000 ≤ n₀ ∧
          ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
            D.IsOriented → n₀ ≤ Fintype.card V →
            (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum D : ℝ) →
            ∀ {A₀ B₀ C₀ D₀ : Finset V},
              IsNicePartition D ε K A₀ B₀ C₀ D₀ →
              ∃ (k₁ k₂ : ℕ) (P₁ : Fin (k₁ + 1) → V) (P₂ : Fin (k₂ + 1) → V),
                IsDProperPath D δ A₀ B₀ C₀ D₀ k₁ P₁ ∧
                IsDProperPath D δ A₀ B₀ C₀ D₀ k₂ P₂ ∧
                Disjoint (univ.image P₁) (univ.image P₂) :=
  exists_two_disjoint_dProperPaths_le hK (by norm_num)

end ProperPaths

end Papers.arxiv_2511_11302
