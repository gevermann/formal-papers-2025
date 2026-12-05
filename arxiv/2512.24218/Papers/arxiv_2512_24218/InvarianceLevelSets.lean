module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
   Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
   https://arxiv.org/abs/2512.24218, DOI: https://doi.org/10.23952/cot.2027.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24218.Defs
public import Papers.arxiv_2512_24218.EuclideanDefs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2512_24218.JacobiIntegrability
import Papers.arxiv_2512_24218.LevelSetGraph
import Papers.arxiv_2512_24218.NikliborcPDE
import Papers.arxiv_2512_24218.NormalSolutionLemmas
import Papers.arxiv_2512_24218.SubmanifoldDefs

/-!
# Local and Global Invariance of Level Sets (Proposition 2 and Corollary 1)

Formalization of Proposition 2 and Corollary 1 of Yuhki Hosoya's
"An Equivalence Result on the Order of Differentiability in Frobenius' Theorem"
(`arXiv:2512.24218v3`), establishing local monotone-transformation invariance from uniqueness of
Nikliborc PDE solutions and global monotone-transformation invariance on connected domains with
connected level sets.

## Main declarations

- **Proposition 2**:
  `TotalDiffEq.exists_isIncreasingTransformOn_of_isRegularSolutionAround`,
  `TotalDiffEq.exists_isMonotoneTransformOn_of_isNormalSolutionAround`.
- **Corollary 1**:
  `TotalDiffEq.isIncreasingTransformOn_of_isRegularSolution_of_isConnected_levelSets`,
  `TotalDiffEq.isMonotoneTransformOn_of_isNormalSolution_of_isConnected_levelSets`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 3.3, Proposition 2 (`\label{prop2}`, lines 342-368): local invariance of level sets via
  uniqueness of solutions to the Nikliborc PDE on an open coordinate box.
- Section 3.3, Corollary 1 (`\label{COR}`, lines 372-382): global transformation invariance on
  connected open sets with connected level sets.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

section Helpers

private lemma joinLast_add_smul_eVec_lastIdx' {n : ℕ} [NeZero n]
    (y : EuclideanSpace ℝ (Fin (n - 1))) (a t : ℝ) :
    joinLast y a + t • eVec (lastIdx n) = joinLast y (a + t) := by
  ext k
  rcases eq_lastIdx_or_exists_castInit k with rfl | ⟨i, rfl⟩
  · simp
  · simp [castInit_ne_lastIdx]

private lemma add_smul_eVec_lastIdx_eq_joinLast' {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    x + t • eVec (lastIdx n) = joinLast (projInit x) (coordLast x + t) := by
  conv_lhs => rw [← joinLast_projInit_coordLast x]
  exact joinLast_add_smul_eVec_lastIdx' _ _ _

private lemma isRegularSolutionAround_comp_swapCoordLIE {n : ℕ} (i j : Fin n)
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsRegularSolutionAround U g xStar V u) :
    IsRegularSolutionAround (swapCoordLIE i j ⁻¹' U)
      (swapCoordLIE i j ∘ g ∘ swapCoordLIE i j)
      (swapCoordLIE i j xStar) (swapCoordLIE i j ⁻¹' V) (u ∘ swapCoordLIE i j) := by
  let L := swapCoordLIE i j
  rcases isRegularSolutionAround_iff.1 h with ⟨hxV, hu, hV_conn, hreg⟩
  refine isRegularSolutionAround_iff.2 ⟨by simpa [L] using hxV, ?_⟩
  refine isRegularSolution_iff.2 ⟨hu.comp_swapCoordLIE i j, ?_, ?_⟩
  · have himg : L ⁻¹' V = L.symm '' V := by
      ext y
      simp only [mem_preimage, mem_image]
      exact ⟨fun hy ↦ ⟨L y, hy, by simp [L]⟩, fun ⟨z, hz, hzy⟩ ↦ by subst hzy; simpa [L] using hz⟩
    rw [himg]
    exact hV_conn.image L.symm L.symm.continuous.continuousOn
  · intro x hx
    obtain ⟨δ, hδ, hmono⟩ := hreg (L x) hx
    refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
    have heq (r : ℝ) :
        (u ∘ swapCoordLIE i j) (x + r • (swapCoordLIE i j ∘ g ∘ swapCoordLIE i j) x) =
          u (L x + r • g (L x)) := by
      simp only [Function.comp_apply, map_add, map_smul, swapCoordLIE_self_apply]
      rfl
    dsimp only
    rw [heq s, heq t]
    exact hmono hs ht hst

private lemma strictMonoOn_Icc_of_local_strictMonoOn {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hloc : ∀ c ∈ Icc a b, ∃ r > 0, StrictMonoOn φ (Icc a b ∩ Ioo (c - r) (c + r))) :
    StrictMonoOn φ (Icc a b) := by
  let S : Set ℝ := {t ∈ Icc a b | StrictMonoOn φ (Icc a t)}
  have haS : a ∈ S := ⟨left_mem_Icc.2 hab, fun x hx y hy hlt ↦ by
    have hx1 : a ≤ x := hx.1
    have hy2 : y ≤ a := hy.2
    linarith⟩
  have hS_ne : S.Nonempty := ⟨a, haS⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ Icc a b :=
    ⟨le_csSup hS_bdd haS, csSup_le hS_ne fun _ ht ↦ ht.1.2⟩
  obtain ⟨r, hr_pos, hr_mono⟩ := hloc tStar htStar_mem
  have h_extend : ∀ u ∈ Icc a b, u < tStar + r → StrictMonoOn φ (Icc a u) := by
    intro u hu hu_hi
    by_cases hle : u ≤ a
    · intro x hx y hy hlt
      linarith [hx.1, hx.2, hy.1, hy.2, hlt, hle]
    · have hau : a < u := lt_of_not_ge hle
      by_cases ht_eq_a : tStar = a
      · intro x hx y hy hlt
        have hx' : x ∈ Icc a b ∩ Ioo (tStar - r) (tStar + r) :=
          ⟨⟨hx.1, le_trans hx.2 hu.2⟩,
            ⟨by linarith [hx.1, ht_eq_a], lt_of_le_of_lt hx.2 hu_hi⟩⟩
        have hy' : y ∈ Icc a b ∩ Ioo (tStar - r) (tStar + r) :=
          ⟨⟨hy.1, le_trans hy.2 hu.2⟩,
            ⟨by linarith [hy.1, ht_eq_a], lt_of_le_of_lt hy.2 hu_hi⟩⟩
        exact hr_mono hx' hy' hlt
      · have ha_lt_t : a < tStar := lt_of_le_of_ne htStar_mem.1 (Ne.symm ht_eq_a)
        have hlt_max : max a (tStar - r / 2) < tStar :=
          max_lt ha_lt_t (sub_lt_self tStar (half_pos hr_pos))
        obtain ⟨s, hsS, hs_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt_max
        have hs_in : s ∈ Icc a b ∩ Ioo (tStar - r) (tStar + r) :=
          ⟨hsS.1, ⟨by linarith [(le_max_right a _).trans_lt hs_gt],
            lt_of_le_of_lt (le_csSup hS_bdd hsS) (lt_add_of_pos_right _ hr_pos)⟩⟩
        intro x hx y hy hlt
        rcases le_or_gt y s with hys | hsy
        · exact hsS.2 ⟨hx.1, hlt.le.trans hys⟩ ⟨hy.1, hys⟩ hlt
        · have hy' : y ∈ Icc a b ∩ Ioo (tStar - r) (tStar + r) :=
            ⟨⟨hy.1, le_trans hy.2 hu.2⟩,
              ⟨by linarith [hs_in.2.1], lt_of_le_of_lt hy.2 hu_hi⟩⟩
          rcases le_or_gt x s with hxs | hsx
          · have h1 : φ x ≤ φ s := by
              rcases eq_or_lt_of_le hxs with rfl | hlt_xs
              · exact le_rfl
              · exact (hsS.2 ⟨hx.1, hxs⟩ ⟨hsS.1.1, le_rfl⟩ hlt_xs).le
            exact h1.trans_lt (hr_mono hs_in hy' hsy)
          · have hx' : x ∈ Icc a b ∩ Ioo (tStar - r) (tStar + r) :=
              ⟨⟨hx.1, le_trans hx.2 hu.2⟩,
                ⟨by linarith [hs_in.2.1], lt_of_le_of_lt hx.2 hu_hi⟩⟩
            exact hr_mono hx' hy' hlt
  by_cases htStar_eq_b : tStar = b
  · exact h_extend b (right_mem_Icc.2 hab) (by linarith [htStar_eq_b])
  · have ht_lt_b : tStar < b := lt_of_le_of_ne htStar_mem.2 htStar_eq_b
    let u : ℝ := min b (tStar + r / 2)
    have hu_mem : u ∈ Icc a b :=
      ⟨le_trans htStar_mem.1 (le_min ht_lt_b.le (by linarith)), min_le_left _ _⟩
    have hu_hi : u < tStar + r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have huS : u ∈ S := ⟨hu_mem, h_extend u hu_mem hu_hi⟩
    have hu_le : u ≤ tStar := le_csSup hS_bdd huS
    have ht_lt_u : tStar < u := lt_min ht_lt_b (lt_add_of_pos_right _ (half_pos hr_pos))
    linarith

private lemma strictMonoOn_of_convex_of_local_strictMonoOn {J : Set ℝ} (hJ : Convex ℝ J)
    {φ : ℝ → ℝ} (hloc : ∀ c ∈ J, ∃ r > 0, StrictMonoOn φ (J ∩ Ioo (c - r) (c + r))) :
    StrictMonoOn φ J := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ J := hJ.ordConnected.out ha hb
  have hmono : StrictMonoOn φ (Icc a b) :=
    strictMonoOn_Icc_of_local_strictMonoOn hab.le fun c hc ↦
      let ⟨r, hr, hrm⟩ := hloc c (hsub hc)
      ⟨r, hr, hrm.mono (Set.inter_subset_inter_left _ hsub)⟩
  exact hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

private lemma isConstant_on_Icc_of_locallyConstant {f : ℝ → ℝ}
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, f s = f t) :
    f 1 = f 0 := by
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∀ r ∈ Icc (0 : ℝ) t, f r = f 0}
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.2 zero_le_one, fun r hr ↦ by
    have : r = 0 := le_antisymm hr.2 hr.1
    rw [this]⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd h0S, csSup_le hS_ne fun _ ht ↦ ht.1.2⟩
  obtain ⟨r, hr_pos, hr_eq⟩ := Metric.mem_nhdsWithin_iff.1 (hloc tStar htStar_mem)
  have htStar_val : f tStar = f 0 := by
    by_cases ht0 : tStar = 0
    · rw [ht0]
    · have ht_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1 (Ne.symm ht0)
      obtain ⟨s, hsS, hs_gt⟩ :=
        exists_lt_of_lt_csSup hS_ne (max_lt ht_pos (sub_lt_self tStar hr_pos))
      have hs_lo : tStar - r < s := lt_of_le_of_lt (le_max_right _ _) hs_gt
      have hs_Icc : s ∈ ball tStar r ∩ Icc (0 : ℝ) 1 :=
        ⟨Metric.mem_ball.2 <| by
          rw [Real.dist_eq, abs_sub_lt_iff]
          exact ⟨by linarith [le_csSup hS_bdd hsS], by linarith⟩, hsS.1⟩
      have heq1 : f s = f tStar := hr_eq hs_Icc
      have heq2 : f s = f 0 := hsS.2 s ⟨hsS.1.1, le_rfl⟩
      exact heq1.symm.trans heq2
  have h_extend : ∀ u ∈ Icc (0 : ℝ) 1, u < tStar + r → u ∈ S := by
    intro u hu hu_hi
    refine ⟨hu, fun z hz ↦ ?_⟩
    by_cases hzt : z < tStar
    · obtain ⟨s, hsS, hzs⟩ := exists_lt_of_lt_csSup hS_ne hzt
      exact hsS.2 z ⟨hz.1, hzs.le⟩
    · have htz : tStar ≤ z := le_of_not_gt hzt
      have hz_Icc : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, le_trans hz.2 hu.2⟩
      have hz_ball : z ∈ ball tStar r := Metric.mem_ball.2 <| by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hz.2, hu_hi], by linarith⟩
      exact (hr_eq ⟨hz_ball, hz_Icc⟩).trans htStar_val
  by_cases ht1 : tStar = 1
  · have h1S : (1 : ℝ) ∈ S := h_extend 1 (right_mem_Icc.2 zero_le_one) (by linarith [ht1])
    exact h1S.2 1 (right_mem_Icc.2 zero_le_one)
  · have ht_lt_one : tStar < 1 := lt_of_le_of_ne htStar_mem.2 ht1
    let u : ℝ := min 1 (tStar + r / 2)
    have huS : u ∈ S :=
      h_extend u ⟨le_trans htStar_mem.1 (le_min ht_lt_one.le (by linarith)), min_le_left _ _⟩
        (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hu_le : u ≤ tStar := le_csSup hS_bdd huS
    have ht_lt_u : tStar < u := lt_min ht_lt_one (lt_add_of_pos_right _ (half_pos hr_pos))
    linarith

end Helpers

/-! ### 1. Proposition 2 (`\label{prop2}`, `LI4.tex:342-368`) -/

section Proposition2

/-- Core local increasing-transform lemma when `coordLast (g xStar) ≠ 0` and both `u₁, u₂` are
normal solutions strictly increasing in the last coordinate around `xStar`. -/
private lemma exists_openBox_isIncreasingTransformOn_of_lastCoord {n : ℕ} [NeZero n]
    {U V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g)
    (hu₁ : IsNormalSolutionAround U g xStar V₁ u₁)
    (hu₂ : IsNormalSolutionAround U g xStar V₂ u₂)
    (hlastStar : coordLast (g xStar) ≠ 0)
    (hmono₁ : ∃ η > 0, StrictMonoOn (fun t : ℝ ↦ u₁ (xStar + t • eVec (lastIdx n))) (Ioo (-η) η))
    (hmono₂ : ∃ η > 0, StrictMonoOn (fun t : ℝ ↦ u₂ (xStar + t • eVec (lastIdx n))) (Ioo (-η) η)) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen W ∧ xStar ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ IsIncreasingTransformOn W u₁ u₂ := by
  let V : Set (EuclideanSpace ℝ (Fin n)) := V₁ ∩ V₂
  have hV_open : IsOpen V := hu₁.2.isOpen.inter hu₂.2.isOpen
  have hxStarV : xStar ∈ V := ⟨hu₁.1, hu₂.1⟩
  have hu₁V : IsNormalSolutionAround U g xStar V u₁ :=
    ⟨hxStarV, hu₁.2.restrict_isOpen hV_open inter_subset_left⟩
  have hu₂V : IsNormalSolutionAround U g xStar V u₂ :=
    ⟨hxStarV, hu₂.2.restrict_isOpen hV_open inter_subset_right⟩
  have hg_contV : ContinuousOn g V := hg_lip.continuousOn.mono hu₁V.2.subset
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ V | coordLast (g x) ≠ 0}
  have hS_open : IsOpen S :=
    (continuous_coordLast.comp_continuousOn hg_contV).isOpen_inter_preimage hV_open
      isOpen_compl_singleton
  obtain ⟨r, hr_pos, hr_sub⟩ := exists_closedBox_subset_of_isOpen hS_open ⟨hxStarV, hlastStar⟩
  let ε : ℝ := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  have hclosed_S : closedBox xStar ε ⊆ S :=
    (closedBox_subset_closedBox (half_le_self hr_pos.le)).trans hr_sub
  have hclosed_V : closedBox xStar ε ⊆ V := hclosed_S.trans fun _ hx ↦ hx.1
  have hopen_V : openBox xStar ε ⊆ V := (openBox_subset_closedBox xStar ε).trans hclosed_V
  have hlast_box : ∀ x ∈ closedBox xStar ε, coordLast (g x) ≠ 0 := fun x hx ↦ (hclosed_S hx).2
  have hlast_open : ∀ x ∈ openBox xStar ε, coordLast (g x) ≠ 0 :=
    fun x hx ↦ hlast_box x (openBox_subset_closedBox xStar ε hx)
  have h_icc_mono : ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsNormalSolutionAround U g xStar V u →
      (∃ η > 0, StrictMonoOn (fun t : ℝ ↦ u (xStar + t • eVec (lastIdx n))) (Ioo (-η) η)) →
      StrictMonoOn (fun t : ℝ ↦ u (xStar + t • eVec (lastIdx n))) (Icc (-ε) ε) ∧
      StrictMonoOn (fun t : ℝ ↦ u (joinLast (projInit xStar) t))
        (Icc (coordLast xStar - ε) (coordLast xStar + ε)) := by
    intro u hu hm_ex
    obtain ⟨η, hη_pos, hη_mono⟩ := hm_ex
    have hline_mono : IsMonotoneIntervalOn (fun t : ℝ ↦ u (xStar + t • eVec (lastIdx n)))
        (Icc (-ε) ε) := by
      refine isMonotoneIntervalOn_line_of_isNormalSolution hu.2 (a := -ε) (b := ε) ?_ ?_
      · intro t ht
        refine hclosed_V ?_
        rw [add_smul_eVec_lastIdx_eq_joinLast']
        exact joinLast_mem_closedBox_iff.2 ⟨center_mem_closedBox hε_pos.le,
          ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      · intro t ht
        rw [add_smul_eVec_lastIdx_eq_joinLast']
        have hmem : joinLast (projInit xStar) (coordLast xStar + t) ∈ closedBox xStar ε :=
          joinLast_mem_closedBox_iff.2 ⟨center_mem_closedBox hε_pos.le,
            ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
        simpa [coordLast_def] using hlast_box _ hmem
    have hstrict : StrictMonoOn (fun t : ℝ ↦ u (xStar + t • eVec (lastIdx n))) (Icc (-ε) ε) := by
      rcases isMonotoneIntervalOn_iff.1 hline_mono with hm | ha
      · exact hm
      · exfalso
        let s : ℝ := min η ε / 2
        have hs_pos : 0 < s := half_pos (lt_min hη_pos hε_pos)
        have hs_lt_η : s < η :=
          lt_of_lt_of_le (half_lt_self (lt_min hη_pos hε_pos)) (min_le_left _ _)
        have hs_lt_ε : s < ε :=
          lt_of_lt_of_le (half_lt_self (lt_min hη_pos hε_pos)) (min_le_right _ _)
        have h1 := hη_mono ⟨neg_lt_zero.2 hη_pos, hη_pos⟩
          ⟨lt_trans (neg_lt_zero.2 hη_pos) hs_pos, hs_lt_η⟩ hs_pos
        have h2 := ha ⟨neg_nonpos.2 hε_pos.le, hε_pos.le⟩
          ⟨le_trans (neg_nonpos.2 hε_pos.le) hs_pos.le, hs_lt_ε.le⟩ hs_pos
        exact lt_asymm h1 h2
    refine ⟨hstrict, fun s hs t ht hst ↦ ?_⟩
    have heqs : xStar + (s - coordLast xStar) • eVec (lastIdx n) = joinLast (projInit xStar) s := by
      rw [add_smul_eVec_lastIdx_eq_joinLast']; ring_nf
    have heqt : xStar + (t - coordLast xStar) • eVec (lastIdx n) = joinLast (projInit xStar) t := by
      rw [add_smul_eVec_lastIdx_eq_joinLast']; ring_nf
    simpa only [heqs, heqt] using hstrict ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (sub_lt_sub_right hst (coordLast xStar))
  obtain ⟨hstrict₁, hm₁⟩ := h_icc_mono u₁ hu₁V hmono₁
  obtain ⟨hstrict₂, hm₂⟩ := h_icc_mono u₂ hu₂V hmono₂
  obtain ⟨δ₁, hδ₁, hδ₁ε, hsep₁⟩ := exists_delta_sep_of_strictMonoOn_lastCoord hV_open
    hu₁V.2.continuousOn hε_pos hclosed_V hm₁
  obtain ⟨δ₂, hδ₂, hδ₂ε, hsep₂⟩ := exists_delta_sep_of_strictMonoOn_lastCoord hV_open
    hu₂V.2.continuousOn hε_pos hclosed_V hm₂
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) hδ₁ε
  have hend : ∀ y ∈ openBox (projInit xStar) δ,
      joinLast y (coordLast xStar - ε) ∈ V ∧ joinLast y (coordLast xStar + ε) ∈ V := fun y hy ↦ by
    have hyc : y ∈ closedBox (projInit xStar) ε :=
      (openBox_subset_closedBox _ _).trans (closedBox_subset_closedBox hδε.le) hy
    exact ⟨hclosed_V (joinLast_mem_closedBox_iff.2 ⟨hyc, ⟨le_rfl, by linarith⟩⟩),
      hclosed_V (joinLast_mem_closedBox_iff.2 ⟨hyc, ⟨by linarith, le_rfl⟩⟩)⟩
  have hsep₁' : ∀ y ∈ openBox (projInit xStar) δ,
      ∀ z ∈ Ioo (coordLast xStar - δ) (coordLast xStar + δ),
        u₁ (joinLast y (coordLast xStar - ε)) < u₁ (joinLast (projInit xStar) z) ∧
        u₁ (joinLast (projInit xStar) z) < u₁ (joinLast y (coordLast xStar + ε)) := fun y hy z hz ↦
    hsep₁ y (openBox_subset_openBox (min_le_left _ _) hy) z
      ⟨by linarith [hz.1, min_le_left δ₁ δ₂], by linarith [hz.2, min_le_left δ₁ δ₂]⟩
  have hsep₂' : ∀ y ∈ openBox (projInit xStar) δ,
      ∀ z ∈ Ioo (coordLast xStar - δ) (coordLast xStar + δ),
        u₂ (joinLast y (coordLast xStar - ε)) < u₂ (joinLast (projInit xStar) z) ∧
        u₂ (joinLast (projInit xStar) z) < u₂ (joinLast y (coordLast xStar + ε)) := fun y hy z hz ↦
    hsep₂ y (openBox_subset_openBox (min_le_right _ _) hy) z
      ⟨by linarith [hz.1, min_le_right δ₁ δ₂], by linarith [hz.2, min_le_right δ₁ δ₂]⟩
  obtain ⟨hgraph₁, -⟩ := exists_levelSetGraph_of_isNormalSolutionAround hg_lip hu₁V
    ⟨ε, hε_pos, hstrict₁.mono Ioo_subset_Icc_self⟩ hε_pos hopen_V hlast_open hδ hδε hend hsep₁'
  obtain ⟨hgraph₂, -⟩ := exists_levelSetGraph_of_isNormalSolutionAround hg_lip hu₂V
    ⟨ε, hε_pos, hstrict₂.mono Ioo_subset_Icc_self⟩ hε_pos hopen_V hlast_open hδ hδε hend hsep₂'
  let U₀ : Set (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := {p | joinLast p.1 p.2 ∈ openBox xStar ε}
  have hU₀_open : IsOpen U₀ := isOpen_setOf_joinLast_mem (isOpen_openBox xStar ε)
  have hf_lip : LocallyLipschitzOn U₀ (nikliborcRatioField g) :=
    locallyLipschitzOn_nikliborcRatioField (hg_lip.mono (hopen_V.trans hu₁V.2.subset)) hlast_open
  let W_y : Set (EuclideanSpace ℝ (Fin (n - 1))) := openBox (projInit xStar) δ
  have hW_y_open : IsOpen W_y := isOpen_openBox (projInit xStar) δ
  have hW_y_star : StarConvex ℝ (projInit xStar) W_y :=
    (convex_openBox (projInit xStar) δ).starConvex (center_mem_openBox hδ)
  let I_δ : Set ℝ := Ioo (coordLast xStar - δ) (coordLast xStar + δ)
  let J_ε : Set ℝ := Ioo (coordLast xStar - ε) (coordLast xStar + ε)
  let c_lo : ℝ := u₁ (joinLast (projInit xStar) (coordLast xStar - δ / 2))
  let c_hi : ℝ := u₁ (joinLast (projInit xStar) (coordLast xStar + δ / 2))
  have hc_lo : c_lo < u₁ xStar := by
    have heq : xStar = joinLast (projInit xStar) (coordLast xStar) :=
      (joinLast_projInit_coordLast xStar).symm
    conv_rhs => rw [heq]
    exact hm₁ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hc_hi : u₁ xStar < c_hi := by
    have heq : xStar = joinLast (projInit xStar) (coordLast xStar) :=
      (joinLast_projInit_coordLast xStar).symm
    conv_lhs => rw [heq]
    exact hm₁ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  let B : Set (EuclideanSpace ℝ (Fin n)) := openBox xStar δ ∩ (V ∩ u₁ ⁻¹' Ioo c_lo c_hi)
  have hB_open : IsOpen B :=
    (isOpen_openBox xStar δ).inter (hu₁V.2.continuousOn.isOpen_inter_preimage hV_open isOpen_Ioo)
  have hxStarB : xStar ∈ B := ⟨center_mem_openBox hδ, hxStarV, hc_lo, hc_hi⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := exists_closedBox_subset_of_isOpen hB_open hxStarB
  let W : Set (EuclideanSpace ℝ (Fin n)) := openBox xStar ρ
  have hW_open : IsOpen W := isOpen_openBox xStar ρ
  have hxStarW : xStar ∈ W := center_mem_openBox hρ_pos
  have hWB : W ⊆ B := (openBox_subset_closedBox xStar ρ).trans hρ_sub
  have hWV : W ⊆ V := hWB.trans fun _ hx ↦ hx.2.1
  let ψ₁ : ℝ → ℝ := fun z ↦ u₁ (joinLast (projInit xStar) z)
  let ψ₂ : ℝ → ℝ := fun z ↦ u₂ (joinLast (projInit xStar) z)
  have hψ₁_cont : ContinuousOn ψ₁ (Icc (coordLast xStar - δ / 2) (coordLast xStar + δ / 2)) := by
    refine hu₁V.2.continuousOn.comp (continuous_joinLast.comp
      (continuous_const.prodMk continuous_id) |>.continuousOn) fun z hz ↦ hclosed_V ?_
    exact joinLast_mem_closedBox_iff.2 ⟨center_mem_closedBox hε_pos.le,
      ⟨by linarith [hz.1, hδε], by linarith [hz.2, hδε]⟩⟩
  have hz_mem_of_x : ∀ x ∈ W, ∃ z ∈ I_δ, u₁ x = ψ₁ z ∧ u₂ x = ψ₂ z := by
    intro x hxW
    have hxB := hWB hxW
    obtain ⟨z, hz_icc, hz_eq⟩ := intermediate_value_Icc (by linarith :
      coordLast xStar - δ / 2 ≤ coordLast xStar + δ / 2) hψ₁_cont ⟨hxB.2.2.1.le, hxB.2.2.2.le⟩
    have hzI : z ∈ I_δ := ⟨by linarith [hz_icc.1], by linarith [hz_icc.2]⟩
    obtain ⟨E₁, -, hE₁_pde, hE₁_prop, -⟩ := hgraph₁ z hzI
    obtain ⟨E₂, -, hE₂_pde, hE₂_prop, -⟩ := hgraph₂ z hzI
    have heq_E : EqOn E₁ E₂ W_y :=
      eqOn_of_isNikliborcPDESolution hU₀_open hf_lip hW_y_open hW_y_star hE₁_pde hE₂_pde
    have hxB1 : joinLast (projInit x) (coordLast x) ∈ openBox xStar δ := by
      simpa only [joinLast_projInit_coordLast] using hxB.1
    have hx_split := joinLast_mem_openBox_iff.1 hxB1
    have hyW_y : projInit x ∈ W_y := hx_split.1
    have hx_last_J : coordLast x ∈ J_ε :=
      ⟨by linarith [hx_split.2.1, hδε], by linarith [hx_split.2.2, hδε]⟩
    have hE₁_eq : coordLast x = E₁ (projInit x) :=
      (hE₁_prop (projInit x) hyW_y).2.2.1 (coordLast x) hx_last_J <| by
        simpa only [joinLast_projInit_coordLast] using hz_eq.symm
    have hx_join₂ : x = joinLast (projInit x) (E₂ (projInit x)) := by
      conv_lhs => rw [← joinLast_projInit_coordLast x, hE₁_eq, heq_E hyW_y]
    refine ⟨z, hzI, hz_eq.symm, ?_⟩
    rw [hx_join₂]
    exact (hE₂_prop (projInit x) hyW_y).2.1
  classical
  let φ : ℝ → ℝ := fun c ↦ if hc : ∃ z ∈ I_δ, ψ₁ z = c then ψ₂ (Classical.choose hc) else 0
  have hφ_eq : ∀ x ∈ W, u₂ x = φ (u₁ x) := by
    intro x hxW
    obtain ⟨z, hzI, hz₁, hz₂⟩ := hz_mem_of_x x hxW
    have hex : ∃ z' ∈ I_δ, ψ₁ z' = u₁ x := ⟨z, hzI, hz₁.symm⟩
    have hch := Classical.choose_spec hex
    have hmono₁_I : StrictMonoOn ψ₁ I_δ :=
      hm₁.mono fun t ht ↦ ⟨by linarith [ht.1, hδε], by linarith [ht.2, hδε]⟩
    have hz_ch : Classical.choose hex = z :=
      hmono₁_I.injOn hch.1 hzI (hch.2.trans hz₁)
    simp only [φ, hex, ↓reduceDIte, hz_ch]
    exact hz₂
  have hφ_mono : StrictMonoOn φ (u₁ '' W) := by
    rintro c₁ ⟨x₁, hx₁W, rfl⟩ c₂ ⟨x₂, hx₂W, rfl⟩ hlt
    obtain ⟨z₁, hz₁I, hz₁_eq, hz₁₂⟩ := hz_mem_of_x x₁ hx₁W
    obtain ⟨z₂, hz₂I, hz₂_eq, hz₂₂⟩ := hz_mem_of_x x₂ hx₂W
    have hmono₁_I : StrictMonoOn ψ₁ I_δ :=
      hm₁.mono fun t ht ↦ ⟨by linarith [ht.1, hδε], by linarith [ht.2, hδε]⟩
    have hmono₂_I : StrictMonoOn ψ₂ I_δ :=
      hm₂.mono fun t ht ↦ ⟨by linarith [ht.1, hδε], by linarith [ht.2, hδε]⟩
    have hz_lt : z₁ < z₂ := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · linarith
      · exact absurd (hmono₁_I hz₂I hz₁I hgt) (not_lt.2 (by linarith [hz₁_eq, hz₂_eq]))
    rw [← hφ_eq x₁ hx₁W, ← hφ_eq x₂ hx₂W, hz₁₂, hz₂₂]
    exact hmono₂_I hz₁I hz₂I hz_lt
  exact ⟨W, hW_open, hxStarW, hWV, φ, hφ_mono, hφ_eq⟩

/-- **Proposition 2 (`\label{prop2}`, `LI4.tex:342-368`, regular solutions):**
If `g : U → ℝ^n \ {0}` is locally Lipschitz on open `U` and `u₁, u₂` are local regular solutions
around `xStar`, then there exists an open neighborhood `W ⊆ V₁ ∩ V₂` of `xStar` on which `u₂` is a
strictly increasing transform of `u₁`. -/
theorem exists_isIncreasingTransformOn_of_isRegularSolutionAround {n : ℕ}
    {U V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hu₁ : IsRegularSolutionAround U g xStar V₁ u₁)
    (hu₂ : IsRegularSolutionAround U g xStar V₂ u₂) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen W ∧ xStar ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ IsIncreasingTransformOn W u₁ u₂ := by
  have hxStarU : xStar ∈ U := hu₁.2.1.subset hu₁.1
  have hgx0 : g xStar ≠ 0 := hg0 xStar hxStarU
  have : NeZero n := neZero_of_vec_ne_zero hgx0
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, g xStar k₀ ≠ 0 := by
    by_contra! hzero
    exact hgx0 (by ext k; exact hzero k)
  let L := swapCoordLIE k₀ (lastIdx n)
  let U' : Set (EuclideanSpace ℝ (Fin n)) := L ⁻¹' U
  let V₁' : Set (EuclideanSpace ℝ (Fin n)) := L ⁻¹' V₁
  let V₂' : Set (EuclideanSpace ℝ (Fin n)) := L ⁻¹' V₂
  let g' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := L ∘ g ∘ L
  let x' : EuclideanSpace ℝ (Fin n) := L xStar
  let u₁' : EuclideanSpace ℝ (Fin n) → ℝ := u₁ ∘ L
  let u₂' : EuclideanSpace ℝ (Fin n) → ℝ := u₂ ∘ L
  have hg'_lip : LocallyLipschitzOn U' g' := (locallyLipschitzOn_comp_swapCoordLIE_iff k₀
    (lastIdx n)).2 fun x hx ↦ by
      obtain ⟨K, t, ht, hLt⟩ := hg_lip hx
      exact ⟨‖L.toContinuousLinearMap‖₊ * K, t, ht,
        L.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hLt⟩
  have hg'0 : ∀ x ∈ U', g' x ≠ 0 := fun x hx h0 ↦
    hg0 (L x) hx (by simpa [g', L] using congrArg L h0)
  have hu₁' : IsRegularSolutionAround U' g' x' V₁' u₁' :=
    isRegularSolutionAround_comp_swapCoordLIE k₀ (lastIdx n) hu₁
  have hu₂' : IsRegularSolutionAround U' g' x' V₂' u₂' :=
    isRegularSolutionAround_comp_swapCoordLIE k₀ (lastIdx n) hu₂
  have hlast' : coordLast (g' x') ≠ 0 := by
    simpa [g', x', L, coordLast_def] using hk₀
  have hinner_eq : ⟪g' x', eVec (lastIdx n)⟫ = coordLast (g' x') := by
    simp [coordLast_def]
  rcases lt_or_gt_of_ne hlast' with hneg | hpos
  · have hpos_neg : 0 < ⟪g' x', -eVec (lastIdx n)⟫ := by
      rw [inner_neg_right, hinner_eq]
      exact neg_pos.2 hneg
    obtain ⟨η₁, hη₁, -, hm₁⟩ :=
      hu₁'.2.strictMonoOn_around_zero_of_inner_pos hg'_lip hg'0 hu₁'.1 hpos_neg
    obtain ⟨η₂, hη₂, -, hm₂⟩ :=
      hu₂'.2.strictMonoOn_around_zero_of_inner_pos hg'_lip hg'0 hu₂'.1 hpos_neg
    have hm₁_neg :
        StrictMonoOn (fun t : ℝ ↦ (-u₁') (x' + t • eVec (lastIdx n))) (Ioo (-η₁) η₁) := by
      intro s hs t ht hst
      have hnt : -t ∈ Ioo (-η₁) η₁ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hns : -s ∈ Ioo (-η₁) η₁ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simpa [smul_neg, ← sub_eq_add_neg, neg_smul] using neg_lt_neg (hm₁ hnt hns (neg_lt_neg hst))
    have hm₂_neg :
        StrictMonoOn (fun t : ℝ ↦ (-u₂') (x' + t • eVec (lastIdx n))) (Ioo (-η₂) η₂) := by
      intro s hs t ht hst
      have hnt : -t ∈ Ioo (-η₂) η₂ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hns : -s ∈ Ioo (-η₂) η₂ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      simpa [smul_neg, ← sub_eq_add_neg, neg_smul] using neg_lt_neg (hm₂ hnt hns (neg_lt_neg hst))
    obtain ⟨W', hW'_open, hx'W', hW'_sub, φ, hφ_mono, hφ_eq⟩ :=
      exists_openBox_isIncreasingTransformOn_of_lastCoord hg'_lip
        ⟨hu₁'.1, hu₁'.2.1.neg⟩ ⟨hu₂'.1, hu₂'.2.1.neg⟩ hlast' ⟨η₁, hη₁, hm₁_neg⟩ ⟨η₂, hη₂, hm₂_neg⟩
    let W : Set (EuclideanSpace ℝ (Fin n)) := L ⁻¹' W'
    refine ⟨W, L.toHomeomorph.isOpen_preimage.2 hW'_open, by simpa [W, x', L] using hx'W',
      fun x hx ↦ by simpa [V₁', V₂', L] using hW'_sub hx, fun c ↦ -φ (-c), ?_, ?_⟩
    · rintro c₁ ⟨x₁, hx₁, rfl⟩ c₂ ⟨x₂, hx₂, rfl⟩ hlt
      have h1 : -u₁ x₁ ∈ (-u₁') '' W' := ⟨L x₁, hx₁, by simp [u₁', L]⟩
      have h2 : -u₁ x₂ ∈ (-u₁') '' W' := ⟨L x₂, hx₂, by simp [u₁', L]⟩
      exact neg_lt_neg (hφ_mono h2 h1 (neg_lt_neg hlt))
    · intro x hx
      have heq := hφ_eq (L x) hx
      simp only [Pi.neg_apply, u₁', u₂', Function.comp_apply, L, swapCoordLIE_self_apply] at heq ⊢
      linarith
  · have hpos' : 0 < ⟪g' x', eVec (lastIdx n)⟫ := by rwa [hinner_eq]
    obtain ⟨η₁, hη₁, -, hm₁⟩ :=
      hu₁'.2.strictMonoOn_around_zero_of_inner_pos hg'_lip hg'0 hu₁'.1 hpos'
    obtain ⟨η₂, hη₂, -, hm₂⟩ :=
      hu₂'.2.strictMonoOn_around_zero_of_inner_pos hg'_lip hg'0 hu₂'.1 hpos'
    obtain ⟨W', hW'_open, hx'W', hW'_sub, φ, hφ_mono, hφ_eq⟩ :=
      exists_openBox_isIncreasingTransformOn_of_lastCoord hg'_lip
        ⟨hu₁'.1, hu₁'.2.1⟩ ⟨hu₂'.1, hu₂'.2.1⟩ hlast' ⟨η₁, hη₁, hm₁⟩ ⟨η₂, hη₂, hm₂⟩
    let W : Set (EuclideanSpace ℝ (Fin n)) := L ⁻¹' W'
    refine ⟨W, L.toHomeomorph.isOpen_preimage.2 hW'_open, by simpa [W, x', L] using hx'W',
      fun x hx ↦ by simpa [V₁', V₂', L] using hW'_sub hx, φ, ?_, fun x hx ↦ ?_⟩
    · rintro c₁ ⟨x₁, hx₁, rfl⟩ c₂ ⟨x₂, hx₂, rfl⟩ hlt
      exact hφ_mono ⟨L x₁, hx₁, by simp [u₁', L]⟩ ⟨L x₂, hx₂, by simp [u₁', L]⟩ hlt
    · simpa [u₁', u₂', L] using hφ_eq (L x) hx

/-- **Proposition 2 (`\label{prop2}`, `LI4.tex:342-368`, normal solutions):**
If `g : U → ℝ^n \ {0}` is locally Lipschitz on open `U` and `u₁, u₂` are local normal solutions
around `xStar`, then there exists an open neighborhood `W ⊆ V₁ ∩ V₂` of `xStar` on which `u₂` is a
monotone (strictly increasing or strictly decreasing) transform of `u₁`. -/
theorem exists_isMonotoneTransformOn_of_isNormalSolutionAround {n : ℕ}
    {U V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hu₁ : IsNormalSolutionAround U g xStar V₁ u₁)
    (hu₂ : IsNormalSolutionAround U g xStar V₂ u₂) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen W ∧ xStar ∈ W ∧ W ⊆ V₁ ∩ V₂ ∧ IsMonotoneTransformOn W u₁ u₂ := by
  let V : Set (EuclideanSpace ℝ (Fin n)) := V₁ ∩ V₂
  have hV_open : IsOpen V := hu₁.2.isOpen.inter hu₂.2.isOpen
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hV_open xStar ⟨hu₁.1, hu₂.1⟩
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball xStar r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_conn : IsConnected B :=
    ⟨⟨xStar, Metric.mem_ball_self hr_pos⟩, (convex_ball xStar r).isPreconnected⟩
  have hu₁B : IsNormalSolution U g B u₁ :=
    hu₁.2.restrict_isOpen hB_open (hball.trans inter_subset_left)
  have hu₂B : IsNormalSolution U g B u₂ :=
    hu₂.2.restrict_isOpen hB_open (hball.trans inter_subset_right)
  have hxStarB : xStar ∈ B := Metric.mem_ball_self hr_pos
  rcases isRegularSolution_or_neg hg_lip hg0 hu₁B hB_conn with hreg₁ | hreg₁ <;>
    rcases isRegularSolution_or_neg hg_lip hg0 hu₂B hB_conn with hreg₂ | hreg₂
  · obtain ⟨W, hW_open, hxW, hWB, hinc⟩ :=
      exists_isIncreasingTransformOn_of_isRegularSolutionAround hg_lip hg0
        ⟨hxStarB, hreg₁⟩ ⟨hxStarB, hreg₂⟩
    exact ⟨W, hW_open, hxW, hWB.trans fun x hx ↦ hball hx.1, hinc.isMonotoneTransformOn⟩
  · obtain ⟨W, hW_open, hxW, hWB, φ, hφ_mono, hφ_eq⟩ :=
      exists_isIncreasingTransformOn_of_isRegularSolutionAround hg_lip hg0
        ⟨hxStarB, hreg₁⟩ ⟨hxStarB, hreg₂⟩
    refine ⟨W, hW_open, hxW, hWB.trans fun x hx ↦ hball hx.1, fun c ↦ -φ c, Or.inr ?_,
      fun x hx ↦ by have := hφ_eq x hx; simp only [Pi.neg_apply] at this; linarith⟩
    intro c₁ hc₁ c₂ hc₂ hlt
    exact neg_lt_neg (hφ_mono hc₁ hc₂ hlt)
  · obtain ⟨W, hW_open, hxW, hWB, φ, hφ_mono, hφ_eq⟩ :=
      exists_isIncreasingTransformOn_of_isRegularSolutionAround hg_lip hg0
        ⟨hxStarB, hreg₁⟩ ⟨hxStarB, hreg₂⟩
    refine ⟨W, hW_open, hxW, hWB.trans fun x hx ↦ hball hx.1, fun c ↦ φ (-c), Or.inr ?_,
      fun x hx ↦ by simpa using hφ_eq x hx⟩
    rintro c₁ ⟨x₁, hx₁, rfl⟩ c₂ ⟨x₂, hx₂, rfl⟩ hlt
    exact hφ_mono ⟨x₂, hx₂, rfl⟩ ⟨x₁, hx₁, rfl⟩ (neg_lt_neg hlt)
  · obtain ⟨W, hW_open, hxW, hWB, φ, hφ_mono, hφ_eq⟩ :=
      exists_isIncreasingTransformOn_of_isRegularSolutionAround hg_lip hg0
        ⟨hxStarB, hreg₁⟩ ⟨hxStarB, hreg₂⟩
    refine ⟨W, hW_open, hxW, hWB.trans fun x hx ↦ hball hx.1, fun c ↦ -φ (-c), Or.inl ?_,
      fun x hx ↦ by have := hφ_eq x hx; simp only [Pi.neg_apply] at this; linarith⟩
    rintro c₁ ⟨x₁, hx₁, rfl⟩ c₂ ⟨x₂, hx₂, rfl⟩ hlt
    exact neg_lt_neg (hφ_mono ⟨x₂, hx₂, rfl⟩ ⟨x₁, hx₁, rfl⟩ (neg_lt_neg hlt))

end Proposition2

/-! ### 2. Corollary 1 (`\label{COR}`, `LI4.tex:372-382`) -/

section Corollary1

private lemma levelSet_subset_of_isConnected_levelSet {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hu₁ : IsNormalSolution U g V u₁) (hu₂ : IsNormalSolution U g V u₂)
    (hconn₁ : ∀ c ∈ u₁ '' V, IsConnected {x ∈ V | u₁ x = c})
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ V) :
    {x ∈ V | u₁ x = u₁ x₀} ⊆ {x ∈ V | u₂ x = u₂ x₀} := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  let X : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ V | u₁ y = u₁ x₀}
  have hX_man : IsEuclideanSubmanifold 1 (n - 1) X := hu₁.2.2.2.1 (u₁ x₀)
  have hX_conn : IsConnected X := hconn₁ (u₁ x₀) ⟨x₀, hx₀, rfl⟩
  have hX_path : IsPathConnected X :=
    (isPathConnected_iff_isConnected_of_isEuclideanSubmanifold hX_man).2 hX_conn
  obtain ⟨γ, hγ⟩ := hX_path.joinedIn x₀ ⟨hx₀, rfl⟩ x hx
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, u₂ (γ.extend s) = u₂ (γ.extend t) := by
    intro t ht
    have hγt_X : γ.extend t ∈ X := by
      change IccExtend zero_le_one γ t ∈ X
      rw [Set.IccExtend_of_mem zero_le_one γ ht]
      exact hγ ⟨t, ht⟩
    obtain ⟨W, hW_open, hγt_W, _, hmono⟩ :=
      exists_isMonotoneTransformOn_of_isNormalSolutionAround hg_lip hg0
        ⟨hγt_X.1, hu₁⟩ ⟨hγt_X.1, hu₂⟩
    have hpre : γ.extend ⁻¹' W ∈ 𝓝[Icc (0 : ℝ) 1] t :=
      (γ.continuous_extend.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (hW_open.mem_nhds hγt_W)
    filter_upwards [hpre, self_mem_nhdsWithin] with s hsW hsI
    have hγs_X : γ.extend s ∈ X := by
      change IccExtend zero_le_one γ s ∈ X
      rw [Set.IccExtend_of_mem zero_le_one γ hsI]
      exact hγ ⟨s, hsI⟩
    have hlev : {y ∈ W | u₁ y = u₁ (γ.extend t)} = {y ∈ W | u₂ y = u₂ (γ.extend t)} :=
      hmono.levelSet_eq hγt_W
    have hs_mem : γ.extend s ∈ {y ∈ W | u₁ y = u₁ (γ.extend t)} :=
      ⟨hsW, hγs_X.2.trans hγt_X.2.symm⟩
    rw [hlev] at hs_mem
    exact hs_mem.2
  have hconst := isConstant_on_Icc_of_locallyConstant hloc
  have hext0 : γ.extend 0 = x₀ := by
    change IccExtend zero_le_one γ 0 = x₀
    rw [Set.IccExtend_of_mem zero_le_one γ (left_mem_Icc.2 zero_le_one)]
    exact γ.source
  have hext1 : γ.extend 1 = x := by
    change IccExtend zero_le_one γ 1 = x
    rw [Set.IccExtend_of_mem zero_le_one γ (right_mem_Icc.2 zero_le_one)]
    exact γ.target
  rw [hext0, hext1] at hconst
  exact hconst

/-- **Corollary 1 (`\label{COR}`, `LI4.tex:372-382`, regular solutions):**
If `g : U → ℝ^n \ {0}` is locally Lipschitz on open `U`, `V ⊆ U` is open and connected, and
`u₁, u₂` are regular solutions on `V` all of whose nonempty level sets in `V` are connected, then
`u₂` is a strictly increasing transform of `u₁` on `V`. -/
theorem isIncreasingTransformOn_of_isRegularSolution_of_isConnected_levelSets {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hu₁ : IsRegularSolution U g V u₁) (hu₂ : IsRegularSolution U g V u₂)
    (hconn₁ : ∀ c ∈ u₁ '' V, IsConnected {x ∈ V | u₁ x = c})
    (hconn₂ : ∀ c ∈ u₂ '' V, IsConnected {x ∈ V | u₂ x = c}) :
    IsIncreasingTransformOn V u₁ u₂ := by
  classical
  have hlev_eq : ∀ x₀ ∈ V, {x ∈ V | u₁ x = u₁ x₀} = {x ∈ V | u₂ x = u₂ x₀} := fun x₀ hx₀ ↦
    Subset.antisymm
      (levelSet_subset_of_isConnected_levelSet hg_lip hg0 hu₁.1 hu₂.1 hconn₁ hx₀)
      (levelSet_subset_of_isConnected_levelSet hg_lip hg0 hu₂.1 hu₁.1 hconn₂ hx₀)
  let φ : ℝ → ℝ := fun c ↦ if hc : c ∈ u₁ '' V then u₂ (Classical.choose hc) else 0
  have hφ_eq : ∀ x ∈ V, u₂ x = φ (u₁ x) := by
    intro x hx
    have hc : u₁ x ∈ u₁ '' V := ⟨x, hx, rfl⟩
    let y : EuclideanSpace ℝ (Fin n) := Classical.choose hc
    have hy : y ∈ V ∧ u₁ y = u₁ x := Classical.choose_spec hc
    have hy_lev : y ∈ {z ∈ V | u₁ z = u₁ x} := ⟨hy.1, hy.2⟩
    rw [hlev_eq x hx] at hy_lev
    simp only [φ, hc, ↓reduceDIte]
    exact hy_lev.2.symm
  let J : Set ℝ := u₁ '' V
  have hJ_conn : IsConnected J := hu₁.2.1.image u₁ hu₁.1.continuousOn
  have hJ_conv : Convex ℝ J := hJ_conn.isPreconnected.convex
  have hφ_loc : ∀ c ∈ J, ∃ r > 0, StrictMonoOn φ (J ∩ Ioo (c - r) (c + r)) := by
    rintro c ⟨x₀, hx₀V, rfl⟩
    obtain ⟨W, hW_open, hx₀W, hWV, ψ, hψ_mono, hψ_eq⟩ :=
      exists_isIncreasingTransformOn_of_isRegularSolutionAround hg_lip hg0
        ⟨hx₀V, hu₁⟩ ⟨hx₀V, hu₂⟩
    obtain ⟨δ, hδ, hreg⟩ := hu₁.2.2 x₀ hx₀V
    have hcont : Continuous (fun t : ℝ ↦ x₀ + t • g x₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : (fun t : ℝ ↦ x₀ + t • g x₀) ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.tendsto.eventually (hW_open.mem_nhds (by simpa using hx₀W))
    obtain ⟨η₁, hη₁, hη₁W⟩ := Metric.mem_nhds_iff.1 hnhds
    let η : ℝ := min (δ / 2) (η₁ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos hη₁)
    have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hη_lt_η₁ : η < η₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₁)
    let c_lo : ℝ := u₁ (x₀ + (-η) • g x₀)
    let c_hi : ℝ := u₁ (x₀ + η • g x₀)
    have hc_lo_lt : c_lo < u₁ x₀ := by
      have h := hreg ⟨neg_lt_neg hη_lt_δ, (neg_lt_zero.2 hη_pos).trans hδ⟩
        ⟨neg_lt_zero.2 hδ, hδ⟩ (neg_lt_zero.2 hη_pos)
      simpa [c_lo] using h
    have hc_hi_gt : u₁ x₀ < c_hi := by
      have h := hreg ⟨neg_lt_zero.2 hδ, hδ⟩ ⟨(neg_lt_zero.2 hδ).trans hη_pos, hη_lt_δ⟩ hη_pos
      simpa [c_hi] using h
    let r : ℝ := min (u₁ x₀ - c_lo) (c_hi - u₁ x₀)
    have hr_pos : 0 < r := lt_min (sub_pos.2 hc_lo_lt) (sub_pos.2 hc_hi_gt)
    have hline_W : ∀ t ∈ Icc (-η) η, x₀ + t • g x₀ ∈ W := fun t ht ↦
      hη₁W <| Metric.mem_ball.2 <| by
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hline_cont : ContinuousOn (fun t : ℝ ↦ u₁ (x₀ + t • g x₀)) (Icc (-η) η) :=
      hu₁.1.continuousOn.comp hcont.continuousOn fun t ht ↦ (hWV (hline_W t ht)).1
    refine ⟨r, hr_pos, fun a ha b hb hab ↦ ?_⟩
    have ha_icc : a ∈ Icc c_lo c_hi :=
      ⟨by linarith [ha.2.1, min_le_left (u₁ x₀ - c_lo) (c_hi - u₁ x₀)],
       by linarith [ha.2.2, min_le_right (u₁ x₀ - c_lo) (c_hi - u₁ x₀)]⟩
    have hb_icc : b ∈ Icc c_lo c_hi :=
      ⟨by linarith [hb.2.1, min_le_left (u₁ x₀ - c_lo) (c_hi - u₁ x₀)],
       by linarith [hb.2.2, min_le_right (u₁ x₀ - c_lo) (c_hi - u₁ x₀)]⟩
    obtain ⟨ta, hta, hta_eq⟩ := intermediate_value_Icc (by linarith : -η ≤ η) hline_cont ha_icc
    obtain ⟨tb, htb, htb_eq⟩ := intermediate_value_Icc (by linarith : -η ≤ η) hline_cont hb_icc
    have haW : a ∈ u₁ '' W := ⟨x₀ + ta • g x₀, hline_W ta hta, hta_eq⟩
    have hbW : b ∈ u₁ '' W := ⟨x₀ + tb • g x₀, hline_W tb htb, htb_eq⟩
    have hφa : φ a = ψ a := by
      rw [← hta_eq, ← hφ_eq _ (hWV (hline_W ta hta)).1, hψ_eq _ (hline_W ta hta)]
    have hφb : φ b = ψ b := by
      rw [← htb_eq, ← hφ_eq _ (hWV (hline_W tb htb)).1, hψ_eq _ (hline_W tb htb)]
    rw [hφa, hφb]
    exact hψ_mono haW hbW hab
  exact ⟨φ, strictMonoOn_of_convex_of_local_strictMonoOn hJ_conv hφ_loc, hφ_eq⟩

/-- **Corollary 1 (`\label{COR}`, `LI4.tex:372-382`, normal solutions):**
If `g : U → ℝ^n \ {0}` is locally Lipschitz on open `U`, `V ⊆ U` is open and connected, and
`u₁, u₂` are normal solutions on `V` all of whose nonempty level sets in `V` are connected, then
`u₂` is a monotone (strictly increasing or strictly decreasing) transform of `u₁` on `V`. -/
theorem isMonotoneTransformOn_of_isNormalSolution_of_isConnected_levelSets {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hu₁ : IsNormalSolution U g V u₁) (hu₂ : IsNormalSolution U g V u₂)
    (hV_conn : IsConnected V)
    (hconn₁ : ∀ c ∈ u₁ '' V, IsConnected {x ∈ V | u₁ x = c})
    (hconn₂ : ∀ c ∈ u₂ '' V, IsConnected {x ∈ V | u₂ x = c}) :
    IsMonotoneTransformOn V u₁ u₂ := by
  have hneg_conn : ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ},
      (∀ c ∈ u '' V, IsConnected {x ∈ V | u x = c}) →
      ∀ c ∈ (-u) '' V, IsConnected {x ∈ V | (-u) x = c} := by
    rintro u hconn c ⟨x, hxV, rfl⟩
    have hset : {y ∈ V | (-u) y = (-u) x} = {y ∈ V | u y = u x} := by
      ext y
      exact and_congr_right fun _ ↦ neg_inj
    rw [hset]
    exact hconn (u x) ⟨x, hxV, rfl⟩
  rcases isRegularSolution_or_neg hg_lip hg0 hu₁ hV_conn with hreg₁ | hreg₁ <;>
    rcases isRegularSolution_or_neg hg_lip hg0 hu₂ hV_conn with hreg₂ | hreg₂
  · exact (isIncreasingTransformOn_of_isRegularSolution_of_isConnected_levelSets
      hg_lip hg0 hreg₁ hreg₂ hconn₁ hconn₂).isMonotoneTransformOn
  · obtain ⟨φ, hφ_mono, hφ_eq⟩ :=
      isIncreasingTransformOn_of_isRegularSolution_of_isConnected_levelSets
        hg_lip hg0 hreg₁ hreg₂ hconn₁ (hneg_conn hconn₂)
    refine ⟨fun c ↦ -φ c, Or.inr fun c₁ hc₁ c₂ hc₂ hlt ↦ neg_lt_neg (hφ_mono hc₁ hc₂ hlt),
      fun x hx ↦ by have := hφ_eq x hx; simp only [Pi.neg_apply] at this; linarith⟩
  · obtain ⟨φ, hφ_mono, hφ_eq⟩ :=
      isIncreasingTransformOn_of_isRegularSolution_of_isConnected_levelSets
        hg_lip hg0 hreg₁ hreg₂ (hneg_conn hconn₁) hconn₂
    refine ⟨fun c ↦ φ (-c), Or.inr ?_, fun x hx ↦ by simpa using hφ_eq x hx⟩
    rintro c₁ ⟨x₁, hx₁, rfl⟩ c₂ ⟨x₂, hx₂, rfl⟩ hlt
    exact hφ_mono ⟨x₂, hx₂, rfl⟩ ⟨x₁, hx₁, rfl⟩ (neg_lt_neg hlt)
  · obtain ⟨φ, hφ_mono, hφ_eq⟩ :=
      isIncreasingTransformOn_of_isRegularSolution_of_isConnected_levelSets
        hg_lip hg0 hreg₁ hreg₂ (hneg_conn hconn₁) (hneg_conn hconn₂)
    refine ⟨fun c ↦ -φ (-c), Or.inl ?_,
      fun x hx ↦ by have := hφ_eq x hx; simp only [Pi.neg_apply] at this; linarith⟩
    rintro c₁ ⟨x₁, hx₁, rfl⟩ c₂ ⟨x₂, hx₂, rfl⟩ hlt
    exact neg_lt_neg (hφ_mono ⟨x₂, hx₂, rfl⟩ ⟨x₁, hx₁, rfl⟩ (neg_lt_neg hlt))

end Corollary1

end TotalDiffEq

end Papers.arxiv_2512_24218
