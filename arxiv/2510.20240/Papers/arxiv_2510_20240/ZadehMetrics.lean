module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20240.ZadehExtension

/-!
# Fuzzy Metric Comparisons, Level-Set Estimates, and Bundled Zadeh Metric Spaces

This module formalizes Proposition 2.5, Lemmas 2.6 and 2.7, the four fuzzy metric space wrappers
(`FuzzySup`, `FuzzySkorokhod`, `FuzzySendograph`, `FuzzyEndograph`), and the continuous bundled
Zadeh extensions (`zadehSup`, `zadehSkorokhod`, `zadehSendograph`, `zadehEndograph`) from
Section 2.2 of *Li-Yorke chaos on fuzzy dynamical systems* by Illych Álvarez and Antoni
López-Martínez (`arXiv:2510.20240v2`).

## Main declarations

- `distEndograph_le_distSendograph`, `distSendograph_le_distSkorokhod`, `distSkorokhod_le_distSup`,
  `distEndograph_le_one`, `dist_levelSet_zero_le_distSendograph`,
  `max_dist_levelSet_zero_one_le_distSkorokhod`
- `distSup_charFuzzy_eq_max`, `distSkorokhod_charFuzzy_eq_max`, `distSup_charFuzzy_singleton`,
  `distSkorokhod_charFuzzy_singleton`, `distSendograph_charFuzzy_singleton`,
  `dist_charFuzzy_singleton_eq_sSup`, `distSup_charFuzzy`, `distSkorokhod_charFuzzy`,
  `distSendograph_charFuzzy`, `distEndograph_charFuzzy`
- `dist_levelSet_le_distEndograph_charFuzzy`, `dist_levelSet_le_distSendograph_charFuzzy`,
  `exists_levelSet_gt_of_lt_min_distSendograph_charFuzzy`,
  `exists_levelSet_gt_of_lt_min_distEndograph_charFuzzy`
- `FuzzySup`, `FuzzySkorokhod`, `FuzzySendograph`, `FuzzyEndograph`, `zadehSup`, `zadehSkorokhod`,
  `zadehSendograph`, `zadehEndograph`

## Source correspondence

`arXiv:2510.20240v2` (`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`),
Section 2, Subsection 2.2 (lines 423–488):
- `\label{Pro:fuzzy.metrics}`: `distEndograph_le_distSendograph`,
  `distSendograph_le_distSkorokhod`, `distSkorokhod_le_distSup`, `distEndograph_le_one`,
  `distSendograph_charFuzzy_singleton`, `distSkorokhod_charFuzzy_singleton`,
  `distSup_charFuzzy_singleton`, `dist_charFuzzy_singleton_eq_sSup`,
  `distSkorokhod_charFuzzy_eq_max`, `distSup_charFuzzy_eq_max`, `distEndograph_charFuzzy`,
  `distSendograph_charFuzzy`, `distSkorokhod_charFuzzy`, `distSup_charFuzzy`,
  `dist_levelSet_zero_le_distSendograph`, `max_dist_levelSet_zero_one_le_distSkorokhod`
- `\label{Lem:key}`: `dist_levelSet_le_distEndograph_charFuzzy`
- `\label{Lem:key2}`: `dist_levelSet_le_distSendograph_charFuzzy`,
  `exists_levelSet_gt_of_lt_min_distSendograph_charFuzzy`,
  `exists_levelSet_gt_of_lt_min_distEndograph_charFuzzy`
- Section 2.2 lines 421 and 487: `FuzzySup`, `FuzzySkorokhod`, `FuzzySendograph`, `FuzzyEndograph`,
  `zadehSup`, `zadehSkorokhod`, `zadehSendograph`, `zadehEndograph`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_20240

open Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma pos_timeChange01_iff (ξ : ProbabilityTheory.TimeChange01) {α : unitInterval} :
    0 < ξ α ↔ 0 < α :=
  ⟨fun h ↦ by simpa using ξ⁻¹.strictMono h, fun h ↦ (ξ.map_zero).symm.trans_lt (ξ.strictMono h)⟩

private lemma dist_prod_eq_max {Y : Type*} [MetricSpace Y] (x y : Y) (α β : unitInterval) :
    dist (x, α) (y, β) = max (dist x y) |(α : ℝ) - (β : ℝ)| := by
  rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]

private lemma coe_one_unitInterval : ((1 : unitInterval) : ℝ) = 1 := rfl

private lemma dist_prod_zero_right {X : Type*} [MetricSpace X] (x : X) (α : unitInterval) :
    dist (x, α) (x, (0 : unitInterval)) = (α : ℝ) := by
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  rw [dist_prod_eq_max, dist_self, h0, sub_zero, abs_of_nonneg α.2.1, max_eq_right α.2.1]

section MetricComparisonsAndKeyLemmas
variable {X : Type*} [MetricSpace X]

private lemma mem_endograph_charFuzzy_of_mem {K : NonemptyCompacts X} {x : X} (hx : x ∈ K)
    (α : unitInterval) : (x, α) ∈ (charFuzzy K).endograph.1 :=
  mem_endograph_iff.mpr ((charFuzzy_apply_of_mem hx).symm ▸ α.2.2)

private lemma mem_sendograph_charFuzzy_of_mem {K : NonemptyCompacts X} {x : X} (hx : x ∈ K)
    (α : unitInterval) : (x, α) ∈ (charFuzzy K).sendograph :=
  mem_sendograph_iff.mpr ⟨(levelSet_charFuzzy K 0).symm ▸ hx,
    (charFuzzy_apply_of_mem hx).symm ▸ α.2.2⟩

private lemma mem_of_mem_endograph_charFuzzy_of_pos {K : NonemptyCompacts X} {x : X}
    {α : unitInterval} (h : (x, α) ∈ (charFuzzy K).endograph.1) (hα : 0 < (α : ℝ)) : x ∈ K := by
  by_contra hnot
  linarith [mem_endograph_iff.mp h, charFuzzy_apply_of_notMem hnot]

/-- Endograph distance is bounded above by sendograph distance: `d_E(u, v) ≤ d_S(u, v)`. -/
theorem distEndograph_le_distSendograph (u v : NormalFuzzySet X) :
    distEndograph u v ≤ distSendograph u v := by
  have h0 : 0 ≤ distSendograph u v := distSendograph_nonneg u v
  rcases (distSendograph_le_iff h0).mp le_rfl with ⟨huv, hvu⟩
  refine (distEndograph_le_iff h0).mpr ⟨fun ⟨x, α⟩ hxα ↦ ?_, fun ⟨y, β⟩ hyβ ↦ ?_⟩
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := α)) with hα0 | hαpos
    · subst hα0; exact ⟨(x, 0), mem_endograph_iff.mpr (v.nonneg x), by simp [h0]⟩
    · rcases huv ((mem_sendograph_iff_of_pos hαpos).mpr ((mem_endograph_iff_of_pos hαpos).mp hxα))
        with ⟨q, hq, hxq⟩
      exact ⟨q, (mem_sendograph_iff.mp hq).2, hxq⟩
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := β)) with hβ0 | hβpos
    · subst hβ0; exact ⟨(y, 0), mem_endograph_iff.mpr (u.nonneg y), by simp [h0]⟩
    · rcases hvu ((mem_sendograph_iff_of_pos hβpos).mpr ((mem_endograph_iff_of_pos hβpos).mp hyβ))
        with ⟨p, hp, hyp⟩
      exact ⟨p, (mem_sendograph_iff.mp hp).2, hyp⟩

/-- Sendograph distance is bounded above by Skorokhod distance: `d_S(u, v) ≤ d_0(u, v)`. -/
theorem distSendograph_le_distSkorokhod (u v : NormalFuzzySet X) :
    distSendograph u v ≤ distSkorokhod u v := by
  refine le_csInf (nonempty_skorokhodSet u v) fun ε ⟨hε, ξ, hξ, hd⟩ ↦ ?_
  rw [sSup_range_abs_sub_eq_timeChangeDist] at hξ
  refine (distSendograph_le_iff hε.le).mpr ⟨fun ⟨x, α⟩ hxα ↦ ?_, fun ⟨y, β⟩ hyβ ↦ ?_⟩
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := α)) with hα0 | hαpos
    · subst hα0
      have hd0 : dist (u.levelSet 0) (v.levelSet 0) ≤ ε := by
        simpa using (dist_levelSet_le_distSup u (v.compTimeChange ξ) 0).trans hd
      rcases ((dist_nonemptyCompacts_le_iff _ _ hε.le).mp hd0).1 (mem_sendograph_iff.mp hxα).1
        with ⟨y, hy0, hxy⟩
      refine ⟨(y, 0), mem_sendograph_iff.mpr ⟨hy0, v.nonneg y⟩, ?_⟩
      rw [dist_prod_eq_max]; simpa [hε.le] using hxy
    · have hdα : dist (u.levelSet α) (v.levelSet (ξ⁻¹ α)) ≤ ε := by
        simpa using (dist_levelSet_le_distSup u (v.compTimeChange ξ) α).trans hd
      rcases ((dist_nonemptyCompacts_le_iff _ _ hε.le).mp hdα).1
        ((mem_sendograph_iff_of_pos hαpos).mp hxα) with ⟨y, hy, hxy⟩
      have hpos' : 0 < ξ⁻¹ α := (pos_timeChange01_iff ξ⁻¹).mpr hαpos
      refine ⟨(y, ξ⁻¹ α), (mem_sendograph_iff_of_pos hpos').mpr hy, ?_⟩
      rw [dist_prod_eq_max]; refine max_le hxy ?_
      have heq : |(α : ℝ) - (ξ⁻¹ α : ℝ)| = |(ξ (ξ⁻¹ α) : ℝ) - (ξ⁻¹ α : ℝ)| := by simp
      exact heq ▸ (ProbabilityTheory.abs_sub_le_timeChangeDist ξ (ξ⁻¹ α)).trans hξ
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := β)) with hβ0 | hβpos
    · subst hβ0
      have hd0 : dist (u.levelSet 0) (v.levelSet 0) ≤ ε := by
        simpa using (dist_levelSet_le_distSup u (v.compTimeChange ξ) 0).trans hd
      rcases ((dist_nonemptyCompacts_le_iff _ _ hε.le).mp hd0).2 (mem_sendograph_iff.mp hyβ).1
        with ⟨x, hx0, hyx⟩
      refine ⟨(x, 0), mem_sendograph_iff.mpr ⟨hx0, u.nonneg x⟩, ?_⟩
      rw [dist_prod_eq_max]; simpa [hε.le] using hyx
    · have hdβ : dist (u.levelSet (ξ β)) (v.levelSet β) ≤ ε := by
        simpa using (dist_levelSet_le_distSup u (v.compTimeChange ξ) (ξ β)).trans hd
      rcases ((dist_nonemptyCompacts_le_iff _ _ hε.le).mp hdβ).2
        ((mem_sendograph_iff_of_pos hβpos).mp hyβ) with ⟨x, hx, hyx⟩
      have hpos' : 0 < ξ β := (pos_timeChange01_iff ξ).mpr hβpos
      refine ⟨(x, ξ β), (mem_sendograph_iff_of_pos hpos').mpr hx, ?_⟩
      rw [dist_prod_eq_max, abs_sub_comm]
      exact max_le hyx ((ProbabilityTheory.abs_sub_le_timeChangeDist ξ β).trans hξ)

@[simp] lemma distSkorokhod_eq_zero_iff {u v : NormalFuzzySet X} :
    distSkorokhod u v = 0 ↔ u = v :=
  ⟨fun h ↦ distSendograph_eq_zero_iff.mp
    (le_antisymm ((distSendograph_le_distSkorokhod u v).trans_eq h) (distSendograph_nonneg u v)),
   fun h ↦ h ▸ distSkorokhod_self u⟩

/-- Skorokhod distance is bounded above by supremum distance: `d_0(u, v) ≤ d_∞(u, v)`. -/
theorem distSkorokhod_le_distSup (u v : NormalFuzzySet X) : distSkorokhod u v ≤ distSup u v :=
  distSkorokhod_le_of_witness 1
    (by rw [sSup_range_abs_sub_eq_timeChangeDist, ProbabilityTheory.timeChangeDist_one]
        exact distSup_nonneg u v) (by simp)

/-- Endograph distance on `NormalFuzzySet X` is bounded above by `1`. -/
theorem distEndograph_le_one (u v : NormalFuzzySet X) : distEndograph u v ≤ 1 :=
  (distEndograph_le_iff zero_le_one).mpr
    ⟨fun ⟨x, α⟩ _ ↦ ⟨(x, 0), mem_endograph_iff.mpr (v.nonneg x),
      (dist_prod_zero_right x α).trans_le α.2.2⟩,
     fun ⟨x, α⟩ _ ↦ ⟨(x, 0), mem_endograph_iff.mpr (u.nonneg x),
      (dist_prod_zero_right x α).trans_le α.2.2⟩⟩

/-- Zero-level Hausdorff distance is bounded above by `distSendograph u v`. -/
theorem dist_levelSet_zero_le_distSendograph (u v : NormalFuzzySet X) :
    dist (u.levelSet 0) (v.levelSet 0) ≤ distSendograph u v := by
  have h0 : 0 ≤ distSendograph u v := distSendograph_nonneg u v
  rcases (distSendograph_le_iff h0).mp le_rfl with ⟨huv, hvu⟩
  refine (dist_nonemptyCompacts_le_iff _ _ h0).mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases huv ((mem_sendograph_iff (p := (x, 0))).mpr ⟨hx, u.nonneg x⟩) with ⟨⟨y, β⟩, hyβ, hxy⟩
    rw [dist_prod_eq_max] at hxy
    exact ⟨y, (mem_sendograph_iff.mp hyβ).1, (le_max_left _ _).trans hxy⟩
  · rcases hvu ((mem_sendograph_iff (p := (y, 0))).mpr ⟨hy, v.nonneg y⟩) with ⟨⟨x, α⟩, hxα, hyx⟩
    rw [dist_prod_eq_max] at hyx
    exact ⟨x, (mem_sendograph_iff.mp hxα).1, (le_max_left _ _).trans hyx⟩

/-- Both zero-level and one-level Hausdorff distances are bounded above by `distSkorokhod u v`. -/
theorem max_dist_levelSet_zero_one_le_distSkorokhod (u v : NormalFuzzySet X) :
    max (dist (u.levelSet 0) (v.levelSet 0)) (dist (u.levelSet 1) (v.levelSet 1)) ≤
      distSkorokhod u v := by
  refine le_csInf (nonempty_skorokhodSet u v) fun ε ⟨_, ξ, _, hd⟩ ↦ max_le ?_ ?_
  · simpa using (dist_levelSet_le_distSup u (v.compTimeChange ξ) 0).trans hd
  · simpa using (dist_levelSet_le_distSup u (v.compTimeChange ξ) 1).trans hd

/-- Exact formula `d_∞(χ_K, u) = max (d_H(K, u_0)) (d_H(K, u_1))`. -/
theorem distSup_charFuzzy_eq_max (K : NonemptyCompacts X) (u : NormalFuzzySet X) :
    distSup (charFuzzy K) u = max (dist K (u.levelSet 0)) (dist K (u.levelSet 1)) := by
  refine le_antisymm (distSup_le_iff.mpr fun α ↦ ?_)
    (max_le (by simpa using dist_levelSet_le_distSup (charFuzzy K) u 0)
      (by simpa using dist_levelSet_le_distSup (charFuzzy K) u 1))
  rw [levelSet_charFuzzy]
  let M : ℝ := max (dist K (u.levelSet 0)) (dist K (u.levelSet 1))
  rcases (dist_nonemptyCompacts_le_iff K (u.levelSet 0) dist_nonneg).mp le_rfl with ⟨_, hu0K⟩
  rcases (dist_nonemptyCompacts_le_iff K (u.levelSet 1) dist_nonneg).mp le_rfl with ⟨hKu1, _⟩
  refine (dist_nonemptyCompacts_le_iff K (u.levelSet α)
    (dist_nonneg.trans (le_max_left _ _))).mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hKu1 hx with ⟨y, hy1, hxy⟩
    exact ⟨y, u.levelSet_antitone unitInterval.le_one' hy1, hxy.trans (le_max_right _ _)⟩
  · rcases hu0K (u.levelSet_subset_levelSet_zero α hy) with ⟨x, hxK, hyx⟩
    exact ⟨x, hxK, hyx.trans (le_max_left _ _)⟩

/-- Exact formula `d_0(χ_K, u) = max (d_H(K, u_0)) (d_H(K, u_1))`. -/
theorem distSkorokhod_charFuzzy_eq_max (K : NonemptyCompacts X) (u : NormalFuzzySet X) :
    distSkorokhod (charFuzzy K) u = max (dist K (u.levelSet 0)) (dist K (u.levelSet 1)) :=
  le_antisymm
    ((distSkorokhod_le_distSup (charFuzzy K) u).trans_eq (distSup_charFuzzy_eq_max K u))
    (by simpa using max_dist_levelSet_zero_one_le_distSkorokhod (charFuzzy K) u)

/-- Exact formula `d_∞(χ_{x}, u) = d_H({x}, u_0)` for singleton crisp fuzzy sets. -/
theorem distSup_charFuzzy_singleton (x : X) (u : NormalFuzzySet X) :
    distSup (charFuzzy (singletonCompact x)) u = dist (singletonCompact x) (u.levelSet 0) := by
  rw [distSup_charFuzzy_eq_max, max_eq_left_iff, dist_singletonCompact_eq_sSup,
    dist_singletonCompact_eq_sSup]
  have hcomp0 : IsCompact ((dist x ·) '' (u.levelSet 0 : Set X)) :=
    (u.levelSet 0).isCompact.image (continuous_const.dist continuous_id)
  exact csSup_le_csSup hcomp0.bddAbove ((u.levelSet 1).nonempty.image _)
    (Set.image_mono (u.levelSet_subset_levelSet_zero 1))

/-- Exact formula `d_0(χ_{x}, u) = d_H({x}, u_0)` for singleton crisp fuzzy sets. -/
theorem distSkorokhod_charFuzzy_singleton (x : X) (u : NormalFuzzySet X) :
    distSkorokhod (charFuzzy (singletonCompact x)) u = dist (singletonCompact x) (u.levelSet 0) :=
  (distSkorokhod_charFuzzy_eq_max (singletonCompact x) u).trans
    ((distSup_charFuzzy_eq_max (singletonCompact x) u).symm.trans (distSup_charFuzzy_singleton x u))

/-- Exact formula `d_S(χ_{x}, u) = d_H({x}, u_0)` for singleton crisp fuzzy sets. -/
theorem distSendograph_charFuzzy_singleton (x : X) (u : NormalFuzzySet X) :
    distSendograph (charFuzzy (singletonCompact x)) u = dist (singletonCompact x) (u.levelSet 0) :=
  le_antisymm
    ((distSendograph_le_distSkorokhod _ u).trans_eq (distSkorokhod_charFuzzy_singleton x u))
    (by simpa using dist_levelSet_zero_le_distSendograph (charFuzzy (singletonCompact x)) u)

/-- Explicit supremum formula `d_S(χ_{x}, u) = d_0(χ_{x}, u) = d_∞(χ_{x}, u) = sSup (dist x '' u_0)`
for singleton crisp fuzzy sets. -/
theorem dist_charFuzzy_singleton_eq_sSup (x : X) (u : NormalFuzzySet X) :
    distSendograph (charFuzzy (singletonCompact x)) u =
        sSup ((dist x ·) '' (u.levelSet 0 : Set X)) ∧
      distSkorokhod (charFuzzy (singletonCompact x)) u =
        sSup ((dist x ·) '' (u.levelSet 0 : Set X)) ∧
      distSup (charFuzzy (singletonCompact x)) u =
        sSup ((dist x ·) '' (u.levelSet 0 : Set X)) :=
  ⟨(distSendograph_charFuzzy_singleton x u).trans (dist_singletonCompact_eq_sSup x (u.levelSet 0)),
   (distSkorokhod_charFuzzy_singleton x u).trans (dist_singletonCompact_eq_sSup x (u.levelSet 0)),
   (distSup_charFuzzy_singleton x u).trans (dist_singletonCompact_eq_sSup x (u.levelSet 0))⟩

/-- Supremum distance between two crisp normal fuzzy sets equals `dist K L`. -/
theorem distSup_charFuzzy (K L : NonemptyCompacts X) :
    distSup (charFuzzy K) (charFuzzy L) = dist K L := by simp [distSup_charFuzzy_eq_max]

/-- Skorokhod distance between two crisp normal fuzzy sets equals `dist K L`. -/
theorem distSkorokhod_charFuzzy (K L : NonemptyCompacts X) :
    distSkorokhod (charFuzzy K) (charFuzzy L) = dist K L := by simp [distSkorokhod_charFuzzy_eq_max]

/-- Sendograph distance between two crisp normal fuzzy sets equals `dist K L`. -/
theorem distSendograph_charFuzzy (K L : NonemptyCompacts X) :
    distSendograph (charFuzzy K) (charFuzzy L) = dist K L :=
  le_antisymm
    ((distSendograph_le_distSkorokhod _ _).trans_eq (distSkorokhod_charFuzzy K L))
    (by simpa using dist_levelSet_zero_le_distSendograph (charFuzzy K) (charFuzzy L))

/-- Endograph distance between two crisp normal fuzzy sets equals `min (dist K L) 1`. -/
theorem distEndograph_charFuzzy (K L : NonemptyCompacts X) :
    distEndograph (charFuzzy K) (charFuzzy L) = min (dist K L) 1 := by
  refine le_antisymm (le_min
    ((distEndograph_le_distSendograph _ _).trans_eq (distSendograph_charFuzzy K L))
    (distEndograph_le_one _ _)) ?_
  let ε : ℝ := distEndograph (charFuzzy K) (charFuzzy L)
  by_cases hε1 : 1 ≤ ε
  · exact (min_le_right _ _).trans hε1
  · push Not at hε1
    have hε0 : 0 ≤ ε := distEndograph_nonneg _ _
    rcases (distEndograph_le_iff hε0).mp le_rfl with ⟨hKL, hLK⟩
    refine (min_le_left _ _).trans ((dist_nonemptyCompacts_le_iff K L hε0).mpr
      ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩)
    · rcases hKL (mem_endograph_charFuzzy_of_mem hx 1) with ⟨⟨y, β⟩, hyβ, hxy⟩
      rw [dist_prod_eq_max, coe_one_unitInterval] at hxy
      have hβ_pos : 0 < (β : ℝ) := by linarith [(abs_le.mp ((le_max_right _ _).trans hxy)).2]
      exact ⟨y, mem_of_mem_endograph_charFuzzy_of_pos hyβ hβ_pos, (le_max_left _ _).trans hxy⟩
    · rcases hLK (mem_endograph_charFuzzy_of_mem hy 1) with ⟨⟨x, α⟩, hxα, hyx⟩
      rw [dist_prod_eq_max, coe_one_unitInterval] at hyx
      have hα_pos : 0 < (α : ℝ) := by linarith [(abs_le.mp ((le_max_right _ _).trans hyx)).2]
      exact ⟨x, mem_of_mem_endograph_charFuzzy_of_pos hxα hα_pos, (le_max_left _ _).trans hyx⟩

/-- Endograph key level-set bound: if `δ = distEndograph (charFuzzy K) u < 1 / 2`, then
`dist K (u.levelSet α) ≤ δ` for every `α : unitInterval` with `δ < α ≤ 1 - δ`. -/
theorem dist_levelSet_le_distEndograph_charFuzzy {K : NonemptyCompacts X} {u : NormalFuzzySet X}
    (hδ : distEndograph (charFuzzy K) u < 1 / 2) (α : unitInterval)
    (hα₁ : distEndograph (charFuzzy K) u < (α : ℝ))
    (hα₂ : (α : ℝ) ≤ 1 - distEndograph (charFuzzy K) u) :
    dist K (u.levelSet α) ≤ distEndograph (charFuzzy K) u := by
  let δ : ℝ := distEndograph (charFuzzy K) u
  have hδ0 : 0 ≤ δ := distEndograph_nonneg _ _
  let γ : unitInterval := ⟨1 - δ, by linarith, sub_le_self 1 hδ0⟩
  have hγ_pos : 0 < γ := show (0 : ℝ) < 1 - δ by linarith
  have hα_pos : 0 < α := hδ0.trans_lt hα₁
  rcases (distEndograph_le_iff hδ0).mp le_rfl with ⟨hKu, huK⟩
  refine (dist_nonemptyCompacts_le_iff K (u.levelSet α) hδ0).mpr ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hKu (mem_endograph_charFuzzy_of_mem hx 1) with ⟨⟨y, β⟩, hyβ, hxy⟩
    rw [dist_prod_eq_max, coe_one_unitInterval] at hxy
    have hβ_ge : 1 - δ ≤ (β : ℝ) := by linarith [(abs_le.mp ((le_max_right _ _).trans hxy)).2]
    have hyγ : y ∈ u.levelSet γ :=
      (u.mem_levelSet_iff_of_pos hγ_pos).mpr (hβ_ge.trans (mem_endograph_iff.mp hyβ))
    exact ⟨y, u.levelSet_antitone (show α ≤ γ from hα₂) hyγ, (le_max_left _ _).trans hxy⟩
  · rcases huK ((mem_endograph_iff_of_pos hα_pos).mpr hy) with ⟨⟨x, β⟩, hxβ, hyx⟩
    rw [dist_prod_eq_max] at hyx
    have hβ_pos : 0 < (β : ℝ) := by linarith [(abs_le.mp ((le_max_right _ _).trans hyx)).2]
    exact ⟨x, mem_of_mem_endograph_charFuzzy_of_pos hxβ hβ_pos, (le_max_left _ _).trans hyx⟩

/-- Sendograph level-set bound: if `δ = distSendograph (charFuzzy K) u < 1`, then
`dist K (u.levelSet α) ≤ δ` for every `α : unitInterval` with `α ≤ 1 - δ`. -/
theorem dist_levelSet_le_distSendograph_charFuzzy {K : NonemptyCompacts X} {u : NormalFuzzySet X}
    (hδ : distSendograph (charFuzzy K) u < 1) (α : unitInterval)
    (hα : (α : ℝ) ≤ 1 - distSendograph (charFuzzy K) u) :
    dist K (u.levelSet α) ≤ distSendograph (charFuzzy K) u := by
  let δ : ℝ := distSendograph (charFuzzy K) u
  have hδ0 : 0 ≤ δ := distSendograph_nonneg _ _
  let γ : unitInterval := ⟨1 - δ, sub_nonneg.mpr hδ.le, sub_le_self 1 hδ0⟩
  have hγ_pos : 0 < γ := show (0 : ℝ) < 1 - δ from sub_pos.mpr hδ
  rcases (distSendograph_le_iff hδ0).mp le_rfl with ⟨hKu, _⟩
  have hu0 : dist K (u.levelSet 0) ≤ δ := by
    simpa using dist_levelSet_zero_le_distSendograph (charFuzzy K) u
  rcases (dist_nonemptyCompacts_le_iff K (u.levelSet 0) hδ0).mp hu0 with ⟨_, hu0K⟩
  refine (dist_nonemptyCompacts_le_iff K (u.levelSet α) hδ0).mpr ⟨fun x hx ↦ ?_,
    fun y hy ↦ hu0K (u.levelSet_subset_levelSet_zero α hy)⟩
  rcases hKu (mem_sendograph_charFuzzy_of_mem hx 1) with ⟨⟨y, β⟩, hyβ, hxy⟩
  rw [dist_prod_eq_max, coe_one_unitInterval] at hxy
  have hβ_ge : 1 - δ ≤ (β : ℝ) := by linarith [(abs_le.mp ((le_max_right _ _).trans hxy)).2]
  have hyγ : y ∈ u.levelSet γ :=
    (u.mem_levelSet_iff_of_pos hγ_pos).mpr (hβ_ge.trans (mem_sendograph_iff.mp hyβ).2)
  exact ⟨y, u.levelSet_antitone (show α ≤ γ from hα) hyγ, (le_max_left _ _).trans hxy⟩

/-- Sendograph level-set separation witness: if `0 < ε < min (distSendograph (charFuzzy K) u) 1`,
then some `α : unitInterval` with `α ≤ 1 - ε` satisfies `ε < dist K (u.levelSet α)`. -/
theorem exists_levelSet_gt_of_lt_min_distSendograph_charFuzzy {K : NonemptyCompacts X}
    {u : NormalFuzzySet X} {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ε < min (distSendograph (charFuzzy K) u) 1) :
    ∃ α : unitInterval, (α : ℝ) ≤ 1 - ε ∧ ε < dist K (u.levelSet α) := by
  by_contra! hle
  obtain ⟨hε_dS, hε1⟩ := lt_min_iff.mp hε
  let γ : unitInterval := ⟨1 - ε, sub_nonneg.mpr hε1.le, sub_le_self 1 hε₀.le⟩
  have hγ_pos : 0 < γ := show (0 : ℝ) < 1 - ε from sub_pos.mpr hε1
  rcases (dist_nonemptyCompacts_le_iff K (u.levelSet 0) hε₀.le).mp
    (hle 0 (by simp [hε1.le])) with ⟨_, hu0K⟩
  rcases (dist_nonemptyCompacts_le_iff K (u.levelSet γ) hε₀.le).mp
    (hle γ le_rfl) with ⟨hKuγ, _⟩
  refine hε_dS.not_ge ((distSendograph_le_iff hε₀.le).mpr
    ⟨fun ⟨x, α⟩ hxα ↦ ?_, fun ⟨y, α⟩ hyα ↦ ?_⟩)
  · have hxK : x ∈ K := by simpa using (mem_sendograph_iff.mp hxα).1
    rcases hKuγ hxK with ⟨y, hyγ, hxy⟩
    have hy0 : y ∈ u.levelSet 0 := u.levelSet_subset_levelSet_zero γ hyγ
    have huy : 1 - ε ≤ u y := (u.mem_levelSet_iff_of_pos hγ_pos).mp hyγ
    by_cases hα : (α : ℝ) ≤ 1 - ε
    · refine ⟨(y, α), mem_sendograph_iff.mpr ⟨hy0, hα.trans huy⟩, ?_⟩
      rw [dist_prod_eq_max]; simpa [hε₀.le] using hxy
    · refine ⟨(y, γ), mem_sendograph_iff.mpr ⟨hy0, huy⟩, ?_⟩
      rw [dist_prod_eq_max]; exact max_le hxy (abs_le.mpr ⟨by linarith, by linarith [α.2.2]⟩)
  · rcases hu0K (mem_sendograph_iff.mp hyα).1 with ⟨x, hxK, hyx⟩
    refine ⟨(x, α), mem_sendograph_charFuzzy_of_mem hxK α, ?_⟩
    rw [dist_prod_eq_max]; simpa [hε₀.le] using hyx

/-- Endograph level-set separation witness: if
`0 < ε < min (distEndograph (charFuzzy K) u) (1 / 2)`, then some `α : unitInterval` with
`ε < α ≤ 1 - ε` satisfies `ε < dist K (u.levelSet α)`. -/
theorem exists_levelSet_gt_of_lt_min_distEndograph_charFuzzy {K : NonemptyCompacts X}
    {u : NormalFuzzySet X} {ε : ℝ} (hε₀ : 0 < ε)
    (hε : ε < min (distEndograph (charFuzzy K) u) (1 / 2)) :
    ∃ α : unitInterval, ε < (α : ℝ) ∧ (α : ℝ) ≤ 1 - ε ∧ ε < dist K (u.levelSet α) := by
  by_contra! hle
  obtain ⟨hε_dE, hε_half⟩ := lt_min_iff.mp hε
  let γ : unitInterval := ⟨1 - ε, by linarith, sub_le_self 1 hε₀.le⟩
  have hγ_gt : ε < (γ : ℝ) := show ε < 1 - ε by linarith
  have hγ_pos : 0 < γ := hε₀.trans hγ_gt
  rcases (dist_nonemptyCompacts_le_iff K (u.levelSet γ) hε₀.le).mp
    (hle γ hγ_gt le_rfl) with ⟨hKuγ, _⟩
  refine hε_dE.not_ge ((distEndograph_le_iff hε₀.le).mpr
    ⟨fun ⟨x, α⟩ hxα ↦ ?_, fun ⟨y, α⟩ hyα ↦ ?_⟩)
  · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := α)) with hα0 | hαpos
    · subst hα0; exact ⟨(x, 0), mem_endograph_iff.mpr (u.nonneg x), by simp [hε₀.le]⟩
    · rcases hKuγ (mem_of_mem_endograph_charFuzzy_of_pos hxα hαpos) with ⟨y, hyγ, hxy⟩
      have huy : 1 - ε ≤ u y := (u.mem_levelSet_iff_of_pos hγ_pos).mp hyγ
      by_cases hα : (α : ℝ) ≤ 1 - ε
      · refine ⟨(y, α), mem_endograph_iff.mpr (hα.trans huy), ?_⟩
        rw [dist_prod_eq_max]; simpa [hε₀.le] using hxy
      · refine ⟨(y, γ), mem_endograph_iff.mpr huy, ?_⟩
        rw [dist_prod_eq_max]; exact max_le hxy (abs_le.mpr ⟨by linarith, by linarith [α.2.2]⟩)
  · by_cases hα : (α : ℝ) ≤ ε
    · exact ⟨(y, 0), mem_endograph_iff.mpr ((charFuzzy K).nonneg y),
        (dist_prod_zero_right y α).trans_le hα⟩
    · push Not at hα
      let β : unitInterval := min α γ
      have hβ_gt : ε < (β : ℝ) := lt_min hα hγ_gt
      have hyβ : y ∈ u.levelSet β := (u.mem_levelSet_iff_of_pos (hε₀.trans hβ_gt)).mpr
        ((min_le_left (α : ℝ) (1 - ε)).trans (mem_endograph_iff.mp hyα))
      rcases ((dist_nonemptyCompacts_le_iff K (u.levelSet β) hε₀.le).mp
        (hle β hβ_gt (min_le_right (α : ℝ) (1 - ε)))).2 hyβ with ⟨x, hxK, hyx⟩
      refine ⟨(x, α), mem_endograph_charFuzzy_of_mem hxK α, ?_⟩
      rw [dist_prod_eq_max]; simpa [hε₀.le] using hyx

end MetricComparisonsAndKeyLemmas

section MetricWrappersAndContinuousZadeh

/-- The space $\mathcal{F}_\infty(X)$ of normal fuzzy sets equipped with $d_\infty$. -/
@[ext] structure FuzzySup (X : Type*) [TopologicalSpace X] where
  /-- Wrap a normal fuzzy set as an element of `FuzzySup X`. -/ ofFuzzy ::
  /-- Underlying normal fuzzy set of an element of `FuzzySup X`. -/ toFuzzy : NormalFuzzySet X

namespace FuzzySup
section Topological
variable {X : Type*} [TopologicalSpace X]

/-- Canonical equivalence between `NormalFuzzySet X` and `FuzzySup X`. -/
def equivFuzzy : NormalFuzzySet X ≃ FuzzySup X := ⟨ofFuzzy, toFuzzy, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma equivFuzzy_apply (u : NormalFuzzySet X) : equivFuzzy u = ofFuzzy u := rfl
@[simp, grind =] lemma equivFuzzy_symm_apply (u : FuzzySup X) : equivFuzzy.symm u = u.toFuzzy := rfl
@[simp] lemma ofFuzzy_toFuzzy (u : FuzzySup X) : ofFuzzy u.toFuzzy = u := rfl
@[simp] lemma toFuzzy_ofFuzzy (u : NormalFuzzySet X) : (ofFuzzy u).toFuzzy = u := rfl
/-- `FuzzySup.ofFuzzy` is injective. -/
theorem ofFuzzy_injective : Function.Injective (ofFuzzy (X := X)) := equivFuzzy.injective
end Topological

section Metric
variable {X : Type*} [MetricSpace X]

/-- Metric space structure on `FuzzySup X` given by `distSup`. -/
noncomputable instance instMetricSpace : MetricSpace (FuzzySup X) where
  dist u v := distSup u.toFuzzy v.toFuzzy
  dist_self u := distSup_self u.toFuzzy
  dist_comm u v := distSup_comm u.toFuzzy v.toFuzzy
  dist_triangle u v w := distSup_triangle u.toFuzzy v.toFuzzy w.toFuzzy
  eq_of_dist_eq_zero h := FuzzySup.ext (distSup_eq_zero_iff.mp h)

@[simp, grind =] lemma dist_ofFuzzy (u v : NormalFuzzySet X) :
    dist (ofFuzzy u) (ofFuzzy v) = distSup u v := rfl

/-- The crisp embedding `K ↦ FuzzySup.ofFuzzy (charFuzzy K)` is an isometry. -/
theorem isometry_ofFuzzy_charFuzzy :
    Isometry (fun K : NonemptyCompacts X ↦ ofFuzzy (charFuzzy K)) :=
  Isometry.of_dist_eq fun K L ↦ by simp [distSup_charFuzzy]
end Metric
end FuzzySup

/-- The space $\mathcal{F}_0(X)$ of normal fuzzy sets equipped with the Skorokhod metric $d_0$. -/
@[ext] structure FuzzySkorokhod (X : Type*) [TopologicalSpace X] where
  /-- Wrap a normal fuzzy set as an element of `FuzzySkorokhod X`. -/ ofFuzzy ::
  /-- Underlying normal fuzzy set of an element of `FuzzySkorokhod X`. -/ toFuzzy : NormalFuzzySet X

namespace FuzzySkorokhod
section Topological
variable {X : Type*} [TopologicalSpace X]

/-- Canonical equivalence between `NormalFuzzySet X` and `FuzzySkorokhod X`. -/
def equivFuzzy : NormalFuzzySet X ≃ FuzzySkorokhod X :=
  ⟨ofFuzzy, toFuzzy, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma equivFuzzy_apply (u : NormalFuzzySet X) : equivFuzzy u = ofFuzzy u := rfl
@[simp, grind =] lemma equivFuzzy_symm_apply (u : FuzzySkorokhod X) :
    equivFuzzy.symm u = u.toFuzzy := rfl
@[simp] lemma ofFuzzy_toFuzzy (u : FuzzySkorokhod X) : ofFuzzy u.toFuzzy = u := rfl
@[simp] lemma toFuzzy_ofFuzzy (u : NormalFuzzySet X) : (ofFuzzy u).toFuzzy = u := rfl
/-- `FuzzySkorokhod.ofFuzzy` is injective. -/
theorem ofFuzzy_injective : Function.Injective (ofFuzzy (X := X)) := equivFuzzy.injective
end Topological

section Metric
variable {X : Type*} [MetricSpace X]

/-- Metric space structure on `FuzzySkorokhod X` given by `distSkorokhod`. -/
noncomputable instance instMetricSpace : MetricSpace (FuzzySkorokhod X) where
  dist u v := distSkorokhod u.toFuzzy v.toFuzzy
  dist_self u := distSkorokhod_self u.toFuzzy
  dist_comm u v := distSkorokhod_comm u.toFuzzy v.toFuzzy
  dist_triangle u v w := distSkorokhod_triangle u.toFuzzy v.toFuzzy w.toFuzzy
  eq_of_dist_eq_zero h := FuzzySkorokhod.ext (distSkorokhod_eq_zero_iff.mp h)

@[simp, grind =] lemma dist_ofFuzzy (u v : NormalFuzzySet X) :
    dist (ofFuzzy u) (ofFuzzy v) = distSkorokhod u v := rfl

/-- The crisp embedding `K ↦ FuzzySkorokhod.ofFuzzy (charFuzzy K)` is an isometry. -/
theorem isometry_ofFuzzy_charFuzzy :
    Isometry (fun K : NonemptyCompacts X ↦ ofFuzzy (charFuzzy K)) :=
  Isometry.of_dist_eq fun K L ↦ by simp [distSkorokhod_charFuzzy]
end Metric
end FuzzySkorokhod

/-- The space $\mathcal{F}_S(X)$ of normal fuzzy sets equipped with the sendograph metric $d_S$. -/
@[ext] structure FuzzySendograph (X : Type*) [TopologicalSpace X] where
  /-- Wrap a normal fuzzy set as an element of `FuzzySendograph X`. -/ ofFuzzy ::
  /-- Underlying normal fuzzy set of an element of `FuzzySendograph X`. -/
  toFuzzy : NormalFuzzySet X

namespace FuzzySendograph
section Topological
variable {X : Type*} [TopologicalSpace X]

/-- Canonical equivalence between `NormalFuzzySet X` and `FuzzySendograph X`. -/
def equivFuzzy : NormalFuzzySet X ≃ FuzzySendograph X :=
  ⟨ofFuzzy, toFuzzy, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma equivFuzzy_apply (u : NormalFuzzySet X) : equivFuzzy u = ofFuzzy u := rfl
@[simp, grind =] lemma equivFuzzy_symm_apply (u : FuzzySendograph X) :
    equivFuzzy.symm u = u.toFuzzy := rfl
@[simp] lemma ofFuzzy_toFuzzy (u : FuzzySendograph X) : ofFuzzy u.toFuzzy = u := rfl
@[simp] lemma toFuzzy_ofFuzzy (u : NormalFuzzySet X) : (ofFuzzy u).toFuzzy = u := rfl
/-- `FuzzySendograph.ofFuzzy` is injective. -/
theorem ofFuzzy_injective : Function.Injective (ofFuzzy (X := X)) := equivFuzzy.injective
end Topological

section Metric
variable {X : Type*} [MetricSpace X]

/-- Metric space structure on `FuzzySendograph X` given by `distSendograph`. -/
noncomputable instance instMetricSpace : MetricSpace (FuzzySendograph X) where
  dist u v := distSendograph u.toFuzzy v.toFuzzy
  dist_self u := distSendograph_self u.toFuzzy
  dist_comm u v := distSendograph_comm u.toFuzzy v.toFuzzy
  dist_triangle u v w := distSendograph_triangle u.toFuzzy v.toFuzzy w.toFuzzy
  eq_of_dist_eq_zero h := FuzzySendograph.ext (distSendograph_eq_zero_iff.mp h)

@[simp, grind =] lemma dist_ofFuzzy (u v : NormalFuzzySet X) :
    dist (ofFuzzy u) (ofFuzzy v) = distSendograph u v := rfl

/-- The crisp embedding `K ↦ FuzzySendograph.ofFuzzy (charFuzzy K)` is an isometry. -/
theorem isometry_ofFuzzy_charFuzzy :
    Isometry (fun K : NonemptyCompacts X ↦ ofFuzzy (charFuzzy K)) :=
  Isometry.of_dist_eq fun K L ↦ by simp [distSendograph_charFuzzy]
end Metric
end FuzzySendograph

/-- The space $\mathcal{F}_E(X)$ of normal fuzzy sets equipped with the endograph metric $d_E$. -/
@[ext] structure FuzzyEndograph (X : Type*) [TopologicalSpace X] where
  /-- Wrap a normal fuzzy set as an element of `FuzzyEndograph X`. -/ ofFuzzy ::
  /-- Underlying normal fuzzy set of an element of `FuzzyEndograph X`. -/ toFuzzy : NormalFuzzySet X

namespace FuzzyEndograph
section Topological
variable {X : Type*} [TopologicalSpace X]

/-- Canonical equivalence between `NormalFuzzySet X` and `FuzzyEndograph X`. -/
def equivFuzzy : NormalFuzzySet X ≃ FuzzyEndograph X :=
  ⟨ofFuzzy, toFuzzy, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma equivFuzzy_apply (u : NormalFuzzySet X) : equivFuzzy u = ofFuzzy u := rfl
@[simp, grind =] lemma equivFuzzy_symm_apply (u : FuzzyEndograph X) :
    equivFuzzy.symm u = u.toFuzzy := rfl
@[simp] lemma ofFuzzy_toFuzzy (u : FuzzyEndograph X) : ofFuzzy u.toFuzzy = u := rfl
@[simp] lemma toFuzzy_ofFuzzy (u : NormalFuzzySet X) : (ofFuzzy u).toFuzzy = u := rfl
/-- `FuzzyEndograph.ofFuzzy` is injective. -/
theorem ofFuzzy_injective : Function.Injective (ofFuzzy (X := X)) := equivFuzzy.injective
end Topological

section Metric
variable {X : Type*} [MetricSpace X]

/-- Metric space structure on `FuzzyEndograph X` given by `distEndograph`. -/
noncomputable instance instMetricSpace : MetricSpace (FuzzyEndograph X) where
  dist u v := distEndograph u.toFuzzy v.toFuzzy
  dist_self u := distEndograph_self u.toFuzzy
  dist_comm u v := distEndograph_comm u.toFuzzy v.toFuzzy
  dist_triangle u v w := distEndograph_triangle u.toFuzzy v.toFuzzy w.toFuzzy
  eq_of_dist_eq_zero h := FuzzyEndograph.ext (distEndograph_eq_zero_iff.mp h)

@[simp, grind =] lemma dist_ofFuzzy (u v : NormalFuzzySet X) :
    dist (ofFuzzy u) (ofFuzzy v) = distEndograph u v := rfl
end Metric
end FuzzyEndograph

section ContinuousZadehMaps
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

private lemma exists_pos_forall_mem_isCompact_dist_le (f : C(X, Y)) {K : Set X} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ x' : X, dist x x' ≤ δ → dist (f x) (f x') ≤ ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ hx.elim⟩
  have hcont : ∀ x : K, ∃ r > 0, ∀ z : X, dist z x.1 < r → dist (f z) (f x.1) < ε / 2 := fun x ↦ by
    obtain ⟨r, hr0, hr⟩ :=
      Metric.continuousAt_iff.mp f.continuous.continuousAt (ε / 2) (half_pos hε)
    exact ⟨r, hr0, fun z hz ↦ hr hz⟩
  choose r hr_pos hr using hcont
  obtain ⟨T, hcov⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (r x / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨x, hx⟩))⟩)
  have hT_ne : T.Nonempty := by
    rcases hKne with ⟨x₀, hx₀⟩; rcases Set.mem_iUnion₂.mp (hcov hx₀) with ⟨p, hpT, -⟩
    exact ⟨p, hpT⟩
  have hinf_pos : 0 < T.inf' hT_ne r := (Finset.lt_inf'_iff hT_ne).mpr fun p _ ↦ hr_pos p
  refine ⟨(T.inf' hT_ne r) / 3, by positivity, fun x hx x' hxx' ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨p, hpT, hxp⟩
  have hinf : T.inf' hT_ne r ≤ r p := Finset.inf'_le r hpT
  have hrp : 0 < r p := hr_pos p
  have hdx : dist x p.1 < r p := (Metric.mem_ball.mp hxp).trans (half_lt_self hrp)
  have hdx' : dist x' p.1 < r p := by
    linarith [dist_triangle x' x p.1, dist_comm x' x, Metric.mem_ball.mp hxp]
  linarith [dist_triangle (f x) (f p.1) (f x'), dist_comm (f p.1) (f x'),
    hr p x hdx, hr p x' hdx']

private lemma distSup_zadehMap_le_of_forall_mem_levelSet_zero (f : C(X, Y))
    {u v : NormalFuzzySet X} {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hmod : ∀ x ∈ u.levelSet 0, ∀ x' : X, dist x x' ≤ δ → dist (f x) (f x') ≤ η)
    (hd : distSup u v ≤ δ) : distSup (zadehMap f u) (zadehMap f v) ≤ η := by
  refine distSup_le_iff.mpr fun α ↦ ?_
  rw [levelSet_zadehMap, levelSet_zadehMap]
  rcases (dist_nonemptyCompacts_le_iff (u.levelSet α) (v.levelSet α) hδ).mp
    ((dist_levelSet_le_distSup u v α).trans hd) with ⟨huv, hvu⟩
  refine (dist_nonemptyCompacts_le_iff _ _ hη).mpr ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; rcases huv hx with ⟨x', hx', hxx'⟩
    exact ⟨f x', ⟨x', hx', rfl⟩, hmod x (u.levelSet_subset_levelSet_zero α hx) x' hxx'⟩
  · rintro _ ⟨x', hx', rfl⟩; rcases hvu hx' with ⟨x, hx, hx'x⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, dist_comm (f x') (f x) ▸
      hmod x (u.levelSet_subset_levelSet_zero α hx) x' (dist_comm x x' ▸ hx'x)⟩

/-- Continuity of `zadehMap f` with respect to the supremum metric $d_\infty$. -/
theorem continuous_zadehMap_sup (f : C(X, Y)) :
    Continuous (fun u : FuzzySup X ↦ FuzzySup.ofFuzzy (zadehMap f u.toFuzzy)) := by
  rw [Metric.continuous_iff]; intro u ε hε
  obtain ⟨δ, hδ, hmod⟩ := exists_pos_forall_mem_isCompact_dist_le f
    (u.toFuzzy.levelSet 0).isCompact (half_pos hε)
  refine ⟨δ, hδ, fun v hvu ↦ ?_⟩
  change distSup (zadehMap f v.toFuzzy) (zadehMap f u.toFuzzy) < ε; rw [distSup_comm]
  exact (distSup_zadehMap_le_of_forall_mem_levelSet_zero f hδ.le (half_pos hε).le hmod
    (distSup_comm u.toFuzzy v.toFuzzy ▸ hvu.le)).trans_lt (half_lt_self hε)

/-- Bundled continuous Zadeh extension
$\widehat{f} : \mathcal{F}_\infty(X) \to \mathcal{F}_\infty(Y)$ for the supremum metric
$d_\infty$. -/
noncomputable def zadehSup (f : C(X, Y)) : C(FuzzySup X, FuzzySup Y) :=
  ⟨fun u ↦ .ofFuzzy (zadehMap f u.toFuzzy), continuous_zadehMap_sup f⟩

/-- Definitional unfolding of `zadehSup`. -/
lemma zadehSup_def (f : C(X, Y)) :
    zadehSup f = ⟨fun u ↦ .ofFuzzy (zadehMap f u.toFuzzy), continuous_zadehMap_sup f⟩ := rfl
@[simp, grind =] lemma zadehSup_apply_ofFuzzy (f : C(X, Y)) (u : NormalFuzzySet X) :
    zadehSup f (.ofFuzzy u) = .ofFuzzy (zadehMap f u) := rfl
/-- Iterating `zadehSup f` on `FuzzySup.ofFuzzy u` wraps `(zadehMap f)^[n] u`. -/
@[simp, grind =] theorem iterate_zadehSup_ofFuzzy (f : C(X, X)) (n : ℕ) (u : NormalFuzzySet X) :
    (⇑(zadehSup f))^[n] (.ofFuzzy u) = .ofFuzzy ((zadehMap f)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

/-- Continuity of `zadehMap f` with respect to the Skorokhod metric $d_0$. -/
theorem continuous_zadehMap_skorokhod (f : C(X, Y)) :
    Continuous (fun u : FuzzySkorokhod X ↦ FuzzySkorokhod.ofFuzzy (zadehMap f u.toFuzzy)) := by
  rw [Metric.continuous_iff]; intro u ε hε
  obtain ⟨δ, hδ, hmod⟩ := exists_pos_forall_mem_isCompact_dist_le f
    (u.toFuzzy.levelSet 0).isCompact (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun v hvu ↦ ?_⟩
  change distSkorokhod (zadehMap f v.toFuzzy) (zadehMap f u.toFuzzy) < ε; rw [distSkorokhod_comm]
  have huv : dist u v < min δ (ε / 2) := dist_comm u v ▸ hvu
  obtain ⟨ξ, hξ, hd⟩ := exists_timeChange01_of_distSkorokhod_lt huv
  have hsup : distSup (zadehMap f u.toFuzzy) ((zadehMap f v.toFuzzy).compTimeChange ξ) ≤ ε / 2 := by
    rw [← zadehMap_compTimeChange]
    exact distSup_zadehMap_le_of_forall_mem_levelSet_zero f hδ.le (half_pos hε).le hmod
      (hd.le.trans (min_le_left _ _))
  exact (distSkorokhod_le_of_witness ξ (hξ.le.trans (min_le_right _ _)) hsup).trans_lt
    (half_lt_self hε)

/-- Bundled continuous Zadeh extension $\widehat{f} : \mathcal{F}_0(X) \to \mathcal{F}_0(Y)$
for the Skorokhod metric $d_0$. -/
noncomputable def zadehSkorokhod (f : C(X, Y)) : C(FuzzySkorokhod X, FuzzySkorokhod Y) :=
  ⟨fun u ↦ .ofFuzzy (zadehMap f u.toFuzzy), continuous_zadehMap_skorokhod f⟩

/-- Definitional unfolding of `zadehSkorokhod`. -/
lemma zadehSkorokhod_def (f : C(X, Y)) :
    zadehSkorokhod f =
      ⟨fun u ↦ .ofFuzzy (zadehMap f u.toFuzzy), continuous_zadehMap_skorokhod f⟩ := rfl
@[simp, grind =] lemma zadehSkorokhod_apply_ofFuzzy (f : C(X, Y)) (u : NormalFuzzySet X) :
    zadehSkorokhod f (.ofFuzzy u) = .ofFuzzy (zadehMap f u) := rfl
/-- Iterating `zadehSkorokhod f` on `FuzzySkorokhod.ofFuzzy u` wraps `(zadehMap f)^[n] u`. -/
@[simp, grind =] theorem iterate_zadehSkorokhod_ofFuzzy (f : C(X, X)) (n : ℕ)
    (u : NormalFuzzySet X) :
    (⇑(zadehSkorokhod f))^[n] (.ofFuzzy u) = .ofFuzzy ((zadehMap f)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

/-- Continuity of `zadehMap f` with respect to the sendograph metric $d_S$. -/
theorem continuous_zadehMap_sendograph (f : C(X, Y)) :
    Continuous (fun u : FuzzySendograph X ↦ FuzzySendograph.ofFuzzy (zadehMap f u.toFuzzy)) := by
  let g := hyperMap (f.prodMap (ContinuousMap.id unitInterval))
  rw [Metric.continuous_iff]; intro u ε hε
  obtain ⟨δ, hδ, hg⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt ε hε
  refine ⟨δ, hδ, fun v hvu ↦ ?_⟩
  change dist (zadehMap f v.toFuzzy).sendograph (zadehMap f u.toFuzzy).sendograph < ε
  rw [sendograph_zadehMap, sendograph_zadehMap]; exact hg hvu

/-- Bundled continuous Zadeh extension $\widehat{f} : \mathcal{F}_S(X) \to \mathcal{F}_S(Y)$
for the sendograph metric $d_S$. -/
noncomputable def zadehSendograph (f : C(X, Y)) : C(FuzzySendograph X, FuzzySendograph Y) :=
  ⟨fun u ↦ .ofFuzzy (zadehMap f u.toFuzzy), continuous_zadehMap_sendograph f⟩

/-- Definitional unfolding of `zadehSendograph`. -/
lemma zadehSendograph_def (f : C(X, Y)) :
    zadehSendograph f =
      ⟨fun u ↦ .ofFuzzy (zadehMap f u.toFuzzy), continuous_zadehMap_sendograph f⟩ := rfl
@[simp, grind =] lemma zadehSendograph_apply_ofFuzzy (f : C(X, Y)) (u : NormalFuzzySet X) :
    zadehSendograph f (.ofFuzzy u) = .ofFuzzy (zadehMap f u) := rfl
/-- Iterating `zadehSendograph f` on `FuzzySendograph.ofFuzzy u` wraps `(zadehMap f)^[n] u`. -/
@[simp, grind =] theorem iterate_zadehSendograph_ofFuzzy (f : C(X, X)) (n : ℕ)
    (u : NormalFuzzySet X) :
    (⇑(zadehSendograph f))^[n] (.ofFuzzy u) = .ofFuzzy ((zadehMap f)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

/-- Continuity of `zadehMap f` with respect to the endograph metric $d_E$. -/
theorem continuous_zadehMap_endograph (f : C(X, Y)) :
    Continuous (fun u : FuzzyEndograph X ↦ FuzzyEndograph.ofFuzzy (zadehMap f u.toFuzzy)) := by
  rw [Metric.continuous_iff]; intro u ε hε
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨δ₀, hδ₀, hmod⟩ := exists_pos_forall_mem_isCompact_dist_le f
    (u.toFuzzy.levelSet 0).isCompact hη
  let δ : ℝ := min δ₀ η
  have hδ : 0 < δ := lt_min hδ₀ hη
  refine ⟨δ, hδ, fun v hvu ↦ ?_⟩
  change distEndograph (zadehMap f v.toFuzzy) (zadehMap f u.toFuzzy) < ε; rw [distEndograph_comm]
  have huv_le : distEndograph u.toFuzzy v.toFuzzy ≤ δ := (dist_comm u v ▸ hvu).le
  rcases (distEndograph_le_iff hδ.le).mp huv_le with ⟨huv, hvu_sub⟩
  refine ((distEndograph_le_iff hη.le).mpr ⟨fun ⟨y, α⟩ hyα ↦ ?_, fun ⟨y', β⟩ hy'β ↦ ?_⟩).trans_lt
    (half_lt_self hε)
  · by_cases hα : (α : ℝ) ≤ η
    · exact ⟨(y, 0), mem_endograph_iff.mpr ((zadehMap f v.toFuzzy).nonneg y),
        (dist_prod_zero_right y α).trans_le hα⟩
    · push Not at hα; have hαpos : 0 < α := hη.trans hα
      have hy_lvl : y ∈ hyperMap f (u.toFuzzy.levelSet α) := by
        rw [← levelSet_zadehMap]; exact (mem_endograph_iff_of_pos hαpos).mp hyα
      rcases hy_lvl with ⟨x, hx, rfl⟩
      rcases huv ((mem_endograph_iff_of_pos hαpos).mpr hx) with ⟨⟨x', β⟩, hx'β, hxx'⟩
      rw [dist_prod_eq_max] at hxx'
      refine ⟨(f x', β), mem_endograph_iff.mpr
        ((mem_endograph_iff.mp hx'β).trans (le_zadehRaw_apply f v.toFuzzy x')), ?_⟩
      rw [dist_prod_eq_max]
      exact max_le (hmod x (u.toFuzzy.levelSet_subset_levelSet_zero α hx) x'
        (((le_max_left _ _).trans hxx').trans (min_le_left _ _)))
        (((le_max_right _ _).trans hxx').trans (min_le_right _ _))
  · by_cases hβ : (β : ℝ) ≤ η
    · exact ⟨(y', 0), mem_endograph_iff.mpr ((zadehMap f u.toFuzzy).nonneg y'),
        (dist_prod_zero_right y' β).trans_le hβ⟩
    · push Not at hβ; have hβpos : 0 < β := hη.trans hβ
      have hy'_lvl : y' ∈ hyperMap f (v.toFuzzy.levelSet β) := by
        rw [← levelSet_zadehMap]; exact (mem_endograph_iff_of_pos hβpos).mp hy'β
      rcases hy'_lvl with ⟨x', hx', rfl⟩
      rcases hvu_sub ((mem_endograph_iff_of_pos hβpos).mpr hx') with ⟨⟨x, α⟩, hxα, hx'x⟩
      rw [dist_prod_eq_max] at hx'x
      have habs : |(β : ℝ) - (α : ℝ)| ≤ δ := (le_max_right _ _).trans hx'x
      have hα_pos : 0 < (α : ℝ) := by linarith [(abs_le.mp habs).2, min_le_right δ₀ η]
      have hx0 : x ∈ u.toFuzzy.levelSet 0 := by
        change x ∈ (u.toFuzzy.levelSet 0 : Set X); rw [u.toFuzzy.coe_levelSet_zero]
        exact subset_closure (hα_pos.trans_le (mem_endograph_iff.mp hxα))
      refine ⟨(f x, α), mem_endograph_iff.mpr
        ((mem_endograph_iff.mp hxα).trans (le_zadehRaw_apply f u.toFuzzy x)), ?_⟩
      rw [dist_prod_eq_max]
      exact max_le (dist_comm (f x') (f x) ▸ hmod x hx0 x'
        (dist_comm x x' ▸ ((le_max_left _ _).trans hx'x).trans (min_le_left _ _)))
        (habs.trans (min_le_right _ _))

/-- Bundled continuous Zadeh extension $\widehat{f} : \mathcal{F}_E(X) \to \mathcal{F}_E(Y)$
for the endograph metric $d_E$. -/
noncomputable def zadehEndograph (f : C(X, Y)) : C(FuzzyEndograph X, FuzzyEndograph Y) :=
  ⟨fun u ↦ .ofFuzzy (zadehMap f u.toFuzzy), continuous_zadehMap_endograph f⟩

/-- Definitional unfolding of `zadehEndograph`. -/
lemma zadehEndograph_def (f : C(X, Y)) :
    zadehEndograph f =
      ⟨fun u ↦ .ofFuzzy (zadehMap f u.toFuzzy), continuous_zadehMap_endograph f⟩ := rfl
@[simp, grind =] lemma zadehEndograph_apply_ofFuzzy (f : C(X, Y)) (u : NormalFuzzySet X) :
    zadehEndograph f (.ofFuzzy u) = .ofFuzzy (zadehMap f u) := rfl
/-- Iterating `zadehEndograph f` on `FuzzyEndograph.ofFuzzy u` wraps `(zadehMap f)^[n] u`. -/
@[simp, grind =] theorem iterate_zadehEndograph_ofFuzzy (f : C(X, X)) (n : ℕ)
    (u : NormalFuzzySet X) :
    (⇑(zadehEndograph f))^[n] (.ofFuzzy u) = .ofFuzzy ((zadehMap f)^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

end ContinuousZadehMaps
end MetricWrappersAndContinuousZadeh

end Papers.arxiv_2510_20240
