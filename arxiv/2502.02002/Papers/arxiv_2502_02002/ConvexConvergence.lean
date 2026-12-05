module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Aadi Rane,
   Peter Richtárik, "The Ball-Proximal (="Broximal") Point Method: a New Algorithm, Convergence
   Theory, and Applications", arXiv:2502.02002 (arXiv:2502.02002v2),
   https://arxiv.org/abs/2502.02002. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_02002/README.md.
-/

public import Papers.arxiv_2502_02002.Defs

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex Convergence Theory for the Ball-Proximal Point Method

This module formalizes Section 7 and Appendix D of
`arXiv:2502.02002v2` (`arXiv:2502.02002`) on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations and source correspondence

- First brox theorem: `brox_nonempty`, `exists_isBPMSeq`,
  `brox_eq_closedBall_inter_minimizers`, `brox_subset_minimizers_of_inter_nonempty`,
  `existsUnique_mem_brox_and_norm_sub_eq`.
- Second brox theorem: `exists_nonneg_smul_sub_mem_subdifferential_of_mem_brox`,
  `exists_nonneg_forall_mem_brox_subdifferential`, `exists_nonneg_toReal_le_of_mem_brox`,
  `exists_nonneg_realBrox_le`.
- Convex `BPM` convergence:
  `bpm_mem_minimizers_of_inter_nonempty`, `bpm_mem_minimizers_add`,
  `bpm_norm_sub_eq_and_dist_sq_le`, `bpm_antitone_infDist_minimizers`,
  `bpm_mem_minimizers_of_sum_sq_ge`, `bpm_const_step_mem_minimizers`,
  `bpm_suboptimality_one_step_le`, `subdifferential_erealOfReal_eq_singleton_gradient`,
  `bpm_norm_gradient_le`, `bpm_weighted_norm_gradient_sum_le_realOptVal`,
  `bpm_weighted_norm_gradient_sum_le`, `bpm_suboptimality_prod_le`.
- Constant-step `O(1 / K)` rate and
  non-vacuity witness: `bpm_suboptimality_sublinear_le`, `nonsmoothConeBallObj`,
  `exists_nonsmoothConeBall_bpm_witness`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2502_02002

open Filter Metric Set TauCeti Topology VariationalAnalysis
open scoped Pointwise RealInnerProductSpace

private lemma toReal_lt_toReal_of_lt {a b : EReal} (hab : a < b) (ha : a ≠ ⊥) (hb : b ≠ ⊤) :
    a.toReal < b.toReal := by
  rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (ne_top_of_lt hab) ha,
    EReal.coe_toReal hb (ne_bot_of_gt hab)]; exact hab

private lemma sub_le_mul_norm_of_add_inner_le {d : ℕ} {a b c : ℝ}
    {x u y : EuclideanSpace ℝ (Fin d)} (hc : 0 ≤ c) (h : a + c * ⟪x - u, y - u⟫ ≤ b) :
    a - b ≤ c * (‖x - u‖ * ‖u - y‖) := by
  rw [show ⟪x - u, y - u⟫ = -⟪x - u, u - y⟫ by rw [← inner_neg_right, neg_sub]] at h
  linarith [mul_le_mul_of_nonneg_left (real_inner_le_norm (x - u) (u - y)) hc]

section FirstBroxTheorem

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal}

/-- Lower semicontinuous extended-real objectives attain their minimum on `closedBall x t`. -/
theorem brox_nonempty (hf_lsc : LowerSemicontinuous f) {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) : (brox f t x).Nonempty :=
  (hf_lsc.lowerSemicontinuousOn (closedBall x t)).exists_isMinOn
    ⟨x, mem_closedBall_self ht⟩ (isCompact_closedBall x t)

/-- Existence of a `BPM` trajectory from any starting point `x₀` under nonnegative radii. -/
theorem exists_isBPMSeq (hf_lsc : LowerSemicontinuous f) {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin d), x 0 = x₀ ∧ IsBPMSeq f t x := by
  let x : ℕ → EuclideanSpace ℝ (Fin d) :=
    Nat.rec x₀ fun k xk ↦ (brox_nonempty hf_lsc (ht k) xk).choose
  exact ⟨x, rfl, fun k ↦ (brox_nonempty hf_lsc (ht k) (x k)).choose_spec⟩

/-- Whenever `closedBall x t` meets `minimizers f`, `brox f t x = closedBall x t ∩ minimizers f`. -/
theorem brox_eq_closedBall_inter_minimizers {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hinter : (closedBall x t ∩ minimizers f).Nonempty) :
    brox f t x = closedBall x t ∩ minimizers f := by
  obtain ⟨z₀, hz₀_ball, hz₀_min⟩ := hinter; ext u
  rw [mem_brox_iff, mem_inter_iff, mem_minimizers_iff]
  exact ⟨fun ⟨hu_b, hu_m⟩ ↦
      ⟨hu_b, fun y ↦ (hu_m z₀ hz₀_ball).trans (mem_minimizers_iff.1 hz₀_min y)⟩,
    fun ⟨hu_b, hu_m⟩ ↦ ⟨hu_b, fun z _ ↦ hu_m z⟩⟩

/-- When `closedBall x t` meets `minimizers f`, `brox f t x` is nonempty and lies in
`minimizers f`. -/
theorem brox_subset_minimizers_of_inter_nonempty {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hinter : (closedBall x t ∩ minimizers f).Nonempty) :
    (brox f t x).Nonempty ∧ brox f t x ⊆ minimizers f := by
  rw [brox_eq_closedBall_inter_minimizers hinter]; exact ⟨hinter, inter_subset_right⟩

private lemma norm_sub_eq_of_mem_brox (hf_prop : IsProperPotential f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    {x u : EuclideanSpace ℝ (Fin d)} (hx : x ∈ effDom f) {t : ℝ} (ht : 0 ≤ t)
    (hempty : closedBall x t ∩ minimizers f = ∅) (hu : u ∈ brox f t x) : ‖x - u‖ = t := by
  refine le_antisymm (norm_sub_rev x u ▸ norm_sub_le_of_mem_brox hu) (not_lt.1 fun hlt ↦ ?_)
  have hu_not_min : u ∉ minimizers f := fun hu_min ↦ by
    have hmem : u ∈ closedBall x t ∩ minimizers f := ⟨hu.1, hu_min⟩; rwa [hempty] at hmem
  rw [mem_minimizers_iff] at hu_not_min; push Not at hu_not_min; obtain ⟨y, hfy_lt⟩ := hu_not_min
  have hu_top : f u ≠ ⊤ := mem_effDom_of_mem_brox ht hx hu
  have htoReal_lt := toReal_lt_toReal_of_lt hfy_lt (hf_prop.ne_bot y) hu_top
  have hyu_pos : 0 < ‖y - u‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hfy_lt.ne (congrArg f h))
  let θ : ℝ := min (1 / 2) ((t - ‖x - u‖) / (2 * ‖y - u‖))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos (sub_pos.2 hlt) (by positivity))
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z : EuclideanSpace ℝ (Fin d) := (1 - θ) • u + θ • y
  have hz_ball : z ∈ closedBall x t := by
    rw [mem_closedBall, dist_eq_norm, show z - x = (u - x) + θ • (y - u) by dsimp [z]; module]
    have htri := norm_add_le (u - x) (θ • (y - u))
    rw [norm_sub_rev u x, norm_smul, Real.norm_of_nonneg hθ0.le] at htri
    have hmul := mul_le_mul_of_nonneg_right
      (min_le_right (1 / 2) ((t - ‖x - u‖) / (2 * ‖y - u‖))) hyu_pos.le
    linarith [show (t - ‖x - u‖) / (2 * ‖y - u‖) * ‖y - u‖ = (t - ‖x - u‖) / 2 by
      field_simp [hyu_pos.ne']]
  have hconv_z := le_coe_of_convex_epigraph hf_conv hu_top (ne_top_of_lt hfy_lt)
    (sub_nonneg.2 hθ1.le) hθ0.le (sub_add_cancel 1 θ)
  have hfz_lt : f z < f u := hconv_z.trans_lt (by
    conv_rhs => rw [← EReal.coe_toReal hu_top (hf_prop.ne_bot u)]
    exact EReal.coe_lt_coe_iff.2 (by nlinarith))
  exact not_le_of_gt hfz_lt ((mem_brox_iff.1 hu).2 z hz_ball)

private lemma subsingleton_brox_of_inter_empty (hf_prop : IsProperPotential f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ effDom f) {t : ℝ} (ht : 0 ≤ t)
    (hempty : closedBall x t ∩ minimizers f = ∅) : (brox f t x).Subsingleton := by
  intro u₁ hu₁ u₂ hu₂
  have hn₁ := norm_sub_eq_of_mem_brox hf_prop hf_conv hx ht hempty hu₁
  have hn₂ := norm_sub_eq_of_mem_brox hf_prop hf_conv hx ht hempty hu₂
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
  have hm_ball : m ∈ closedBall x t :=
    convex_closedBall x t hu₁.1 hu₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hu₁_top := mem_effDom_of_mem_brox ht hx hu₁; have hu₂_top := mem_effDom_of_mem_brox ht hx hu₂
  have hfu₂_le := EReal.toReal_le_toReal ((mem_brox_iff.1 hu₂).2 u₁ hu₁.1)
    (hf_prop.ne_bot u₂) hu₁_top
  have hfm_le : f m ≤ f u₁ := (le_coe_of_convex_epigraph hf_conv hu₁_top hu₂_top
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)).trans (by
      conv_rhs => rw [← EReal.coe_toReal hu₁_top (hf_prop.ne_bot u₁)]
      exact EReal.coe_le_coe_iff.2 (by linarith))
  have hm_brox := mem_brox_iff.2 ⟨hm_ball, fun z hz ↦ hfm_le.trans ((mem_brox_iff.1 hu₁).2 z hz)⟩
  have hnm := norm_sub_eq_of_mem_brox hf_prop hf_conv hx ht hempty hm_brox
  have hpar1 := norm_add_sq_real (x - u₁) (x - u₂); have hpar2 := norm_sub_sq_real (x - u₁) (x - u₂)
  rw [show (x - u₁) + (x - u₂) = (2 : ℝ) • (x - m) by dsimp [m]; module, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hnm, hn₁, hn₂] at hpar1
  rw [show (x - u₁) - (x - u₂) = u₂ - u₁ by abel, hn₁, hn₂] at hpar2
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith)))).symm

/-- For proper, lower semicontinuous, convex `f`, `x ∈ effDom f`, and `t ≥ 0`, if
`closedBall x t ∩ minimizers f = ∅`, then `brox f t x` is a singleton on `‖x - u‖ = t`. -/
theorem existsUnique_mem_brox_and_norm_sub_eq (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ effDom f) {t : ℝ} (ht : 0 ≤ t)
    (hempty : closedBall x t ∩ minimizers f = ∅) :
    (∃! u, u ∈ brox f t x) ∧ ∀ u ∈ brox f t x, ‖x - u‖ = t := by
  obtain ⟨u₀, hu₀⟩ := brox_nonempty hf_lsc ht x
  have hsub := subsingleton_brox_of_inter_empty hf_prop hf_conv hx ht hempty
  exact ⟨⟨u₀, hu₀, fun u hu ↦ hsub hu hu₀⟩,
    fun u hu ↦ norm_sub_eq_of_mem_brox hf_prop hf_conv hx ht hempty hu⟩

end FirstBroxTheorem

private lemma intrinsicInterior_inter_closedBall_nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : Convex ℝ s) {x : E} (hx : x ∈ s) {t : ℝ} (ht : 0 < t) :
    (intrinsicInterior ℝ s ∩ intrinsicInterior ℝ (closedBall x t)).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := Set.Nonempty.intrinsicInterior hs ⟨x, hx⟩
  have hball_ri : ball x t ⊆ intrinsicInterior ℝ (closedBall x t) :=
    (interior_maximal ball_subset_closedBall isOpen_ball).trans interior_subset_intrinsicInterior
  rcases eq_or_ne z₀ x with rfl | hzx
  · exact ⟨z₀, hz₀, hball_ri (mem_ball_self ht)⟩
  · have hpos : 0 < ‖z₀ - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
    let θ : ℝ := min (1 / 2) (t / (2 * ‖z₀ - x‖))
    have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos ht (by positivity))
    have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let w : E := AffineMap.lineMap z₀ x (1 - θ)
    have hw_ri := hs.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz₀
      (subset_intrinsicClosure hx)
      (lineMap_mem_openSegment ℝ z₀ x ⟨sub_pos.2 hθ1, sub_lt_self 1 hθ0⟩)
    have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (t / (2 * ‖z₀ - x‖))) hpos.le
    refine ⟨w, hw_ri, hball_ri ?_⟩
    rw [mem_ball, dist_eq_norm, show w = θ • (z₀ - x) + x by
      dsimp [w]; rw [AffineMap.lineMap_apply_one_sub, AffineMap.lineMap_apply_module'],
      add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hθ0.le]
    linarith [show t / (2 * ‖z₀ - x‖) * ‖z₀ - x‖ = t / 2 by field_simp [hpos.ne']]

section SecondBroxTheorem

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal}

/-- Second brox theorem: for proper convex `f`, `x ∈ effDom f`, `t > 0`, and `u ∈ brox f t x`,
there exists `c ≥ 0` with `c • (x - u) ∈ ∂f(u)` and `f u + c * ⟪x - u, y - u⟫ ≤ f y`. -/
theorem exists_nonneg_smul_sub_mem_subdifferential_of_mem_brox (hf_prop : IsProperPotential f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    {x u : EuclideanSpace ℝ (Fin d)} (hx : x ∈ effDom f) {t : ℝ} (ht : 0 < t)
    (hu : u ∈ brox f t x) : ∃ c : ℝ, 0 ≤ c ∧
      c • (x - u) ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) f u ∧
      ∀ y : EuclideanSpace ℝ (Fin d), f u + ((c * ⟪x - u, y - u⟫ : ℝ) : EReal) ≤ f y := by
  suffices hsub : ∃ c : ℝ, 0 ≤ c ∧
      c • (x - u) ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) f u by
    obtain ⟨c, hc, hmem⟩ := hsub; refine ⟨c, hc, hmem, fun y ↦ ?_⟩
    have hle := add_le_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) hmem y
    rwa [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm] at hle
  by_cases hu_min : u ∈ minimizers f
  · refine ⟨0, le_rfl, ?_⟩; rw [zero_smul, mem_subdifferential_iff]
    exact ⟨hf_prop.ne_bot u, mem_effDom_of_mem_brox ht.le hx hu,
      fun y ↦ by simpa using mem_minimizers_iff.1 hu_min y⟩
  · have hempty : closedBall x t ∩ minimizers f = ∅ := eq_empty_iff_forall_notMem.2
      fun z hz ↦ hu_min ((brox_subset_minimizers_of_inter_nonempty ⟨z, hz⟩).2 hu)
    have hbdry := norm_sub_eq_of_mem_brox hf_prop hf_conv hx ht.le hempty hu
    let g := charIndicator (closedBall x t)
    have hg_prop : IsProperPotential g :=
      ⟨charIndicator_ne_bot _, x, by simp [g, charIndicator_of_mem (mem_closedBall_self ht.le)]⟩
    have hg_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | g p.1 ≤ p.2} :=
      convex_epigraph_charIndicator_iff.2 (convex_closedBall x t)
    have hri : (intrinsicInterior ℝ (effDom f) ∩ intrinsicInterior ℝ (effDom g)).Nonempty := by
      rw [effDom_def, effDom_def, setOf_charIndicator_ne_top]
      exact intrinsicInterior_inter_closedBall_nonempty (convex_setOf_ne_top hf_conv) hx ht
    have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈
        subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (fun z ↦ f z + g z) u :=
      (isMinOn_iff_zero_mem_subdifferential_add_charIndicator
        (B := innerₗ (EuclideanSpace ℝ (Fin d))) hu.1 (fun z _ ↦ hf_prop.ne_bot z)
        (hf_prop.ne_bot u) (mem_effDom_of_mem_brox ht.le hx hu)).1 hu.2
    rw [subdifferential_add_eq_of_intrinsicInterior_inter
      hf_prop hg_prop hf_conv hg_conv hri u] at hzero
    rcases Set.mem_add.1 hzero with ⟨v, hv, w, hw, hvw⟩
    rw [subdifferential_charIndicator_eq_convexNormalCone,
      convexNormalCone_closedBall_of_norm_eq ht hbdry, mem_ofPred] at hw
    rcases hw with ⟨c, hc, rfl⟩
    exact ⟨c, hc, (show v = c • (x - u) by rw [eq_neg_of_add_eq_zero_left hvw]; module) ▸ hv⟩

/-- Uniform-in-`u` formulation of the second brox theorem over all `u ∈ brox f t x`. -/
theorem exists_nonneg_forall_mem_brox_subdifferential (hf_prop : IsProperPotential f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ effDom f) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u ∈ brox f t x,
      c • (x - u) ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) f u ∧
      ∀ y : EuclideanSpace ℝ (Fin d), f u + ((c * ⟪x - u, y - u⟫ : ℝ) : EReal) ≤ f y := by
  by_cases hinter : (closedBall x t ∩ minimizers f).Nonempty
  · refine ⟨0, le_rfl, fun u hu ↦ ?_⟩
    have hu_min := (brox_subset_minimizers_of_inter_nonempty hinter).2 hu
    refine ⟨?_, fun y ↦ by simpa using mem_minimizers_iff.1 hu_min y⟩
    rw [zero_smul, mem_subdifferential_iff]; exact ⟨hf_prop.ne_bot u,
      mem_effDom_of_mem_brox ht.le hx hu, fun y ↦ by simpa using mem_minimizers_iff.1 hu_min y⟩
  · rcases (brox f t x).eq_empty_or_nonempty with he | ⟨u₀, hu₀⟩
    · exact ⟨0, le_rfl, fun u hu ↦ False.elim (by rwa [he] at hu)⟩
    · obtain ⟨c, hc, hs, hi⟩ :=
        exists_nonneg_smul_sub_mem_subdifferential_of_mem_brox hf_prop hf_conv hx ht hu₀
      have hsing := subsingleton_brox_of_inter_empty hf_prop hf_conv hx ht.le
        (not_nonempty_iff_eq_empty.1 hinter)
      exact ⟨c, hc, fun u hu ↦ hsing hu hu₀ ▸ ⟨hs, hi⟩⟩

/-- Real-representative (`toReal`) form of the second brox theorem on `effDom f`. -/
theorem exists_nonneg_toReal_le_of_mem_brox (hf_prop : IsProperPotential f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    {x u : EuclideanSpace ℝ (Fin d)} (hx : x ∈ effDom f) {t : ℝ} (ht : 0 < t)
    (hu : u ∈ brox f t x) : ∃ c : ℝ, 0 ≤ c ∧
      c • (x - u) ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) f u ∧
      ∀ y ∈ effDom f, (f u).toReal + c * ⟪x - u, y - u⟫ ≤ (f y).toReal := by
  obtain ⟨c, hc, hmem, _⟩ :=
    exists_nonneg_smul_sub_mem_subdifferential_of_mem_brox hf_prop hf_conv hx ht hu
  refine ⟨c, hc, hmem, fun y hy ↦ ?_⟩
  have hle := toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin d))) hmem hy
  rwa [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm] at hle

end SecondBroxTheorem

/-- Real-valued specialization of the second brox theorem for `ConvexOn ℝ Set.univ f`. -/
theorem exists_nonneg_realBrox_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {x u : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 < t)
    (hu : u ∈ realBrox f t x) : ∃ c : ℝ, 0 ≤ c ∧
      c • (x - u) ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (erealOfReal f) u ∧
      ∀ y : EuclideanSpace ℝ (Fin d), f u + c * ⟪x - u, y - u⟫ ≤ f y := by
  have hu' : u ∈ brox (erealOfReal f) t x := by rwa [brox_erealOfReal]
  obtain ⟨c, hc, hmem, hineq⟩ := exists_nonneg_toReal_le_of_mem_brox
    (isProperPotential_erealOfReal f) (convex_epigraph_erealOfReal_iff.2 hf_conv) (by simp) ht hu'
  exact ⟨c, hc, hmem, fun y ↦ by simpa using hineq y (by simp)⟩

section ConvexBPM

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EReal} {t : ℕ → ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin d)}

/-- If `minimizers f ∩ closedBall (x k) (t k)` is nonempty, then `x (k + 1) ∈ minimizers f`. -/
theorem bpm_mem_minimizers_of_inter_nonempty (hseq : IsBPMSeq f t x) {k : ℕ}
    (hinter : (minimizers f ∩ closedBall (x k) (t k)).Nonempty) : x (k + 1) ∈ minimizers f :=
  (brox_subset_minimizers_of_inter_nonempty (inter_comm _ _ ▸ hinter)).2 (hseq k)

/-- Once `x k ∈ minimizers f` under nonnegative radii, `x (k + m) ∈ minimizers f` for all `m`. -/
theorem bpm_mem_minimizers_add (hseq : IsBPMSeq f t x) (ht : ∀ k, 0 ≤ t k) {k : ℕ}
    (hxk : x k ∈ minimizers f) (m : ℕ) : x (k + m) ∈ minimizers f := by
  induction m with
  | zero => simpa using hxk
  | succ m ih =>
      rw [← add_assoc, mem_minimizers_iff]
      exact fun y ↦ (apply_le_self_of_mem_brox (ht (k + m)) (hseq (k + m))).trans
        (mem_minimizers_iff.1 ih y)

private lemma bpm_norm_sub_eq_and_norm_sub_sq_le (hf_prop : IsProperPotential f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hseq : IsBPMSeq f t x) (ht : ∀ k, 0 < t k) (hx₀ : x 0 ∈ effDom f) {k : ℕ}
    (hempty : minimizers f ∩ closedBall (x k) (t k) = ∅) : ‖x (k + 1) - x k‖ = t k ∧
      ∀ x_star ∈ minimizers f, ‖x (k + 1) - x_star‖ ^ 2 ≤ ‖x k - x_star‖ ^ 2 - t k ^ 2 := by
  have hdom := (mem_effDom_and_antitone_of_isBPMSeq hseq (fun j ↦ (ht j).le) hx₀).1
  have hempty' : closedBall (x k) (t k) ∩ minimizers f = ∅ := by rwa [inter_comm]
  have hnorm_rev := norm_sub_eq_of_mem_brox hf_prop hf_conv (hdom k) (ht k).le hempty' (hseq k)
  refine ⟨by rwa [norm_sub_rev], fun x_star hx_star ↦ ?_⟩
  have hxk1_not : x (k + 1) ∉ minimizers f := fun hmin ↦ by
    have hmem : x (k + 1) ∈ closedBall (x k) (t k) ∩ minimizers f := ⟨(hseq k).1, hmin⟩
    rwa [hempty'] at hmem
  obtain ⟨c, hc, _, hineq⟩ := exists_nonneg_toReal_le_of_mem_brox
    hf_prop hf_conv (hdom k) (ht k) (hseq k)
  have hsub := hineq x_star (mem_effDom_of_mem_minimizers hf_prop hx_star)
  have hlt : f x_star < f (x (k + 1)) := lt_of_le_of_ne (mem_minimizers_iff.1 hx_star _) fun heq ↦
    hxk1_not (mem_minimizers_iff.2 fun y ↦ heq ▸ mem_minimizers_iff.1 hx_star y)
  have hpos_f := toReal_lt_toReal_of_lt hlt (hf_prop.ne_bot x_star) (hdom (k + 1))
  have hprod_neg : c * ⟪x k - x (k + 1), x_star - x (k + 1)⟫ < 0 := by linarith
  have hc_pos : 0 < c := lt_of_le_of_ne hc fun hc0 ↦ by simp [← hc0] at hprod_neg
  have hinner_neg : ⟪x k - x (k + 1), x_star - x (k + 1)⟫ < 0 := by
    by_contra hnn; push Not at hnn; linarith [mul_nonneg hc_pos.le hnn]
  have h3pt := inner_sub_sub_eq_half_norm_sq (x k) x_star (x (k + 1))
  rw [hnorm_rev] at h3pt; linarith

/-- Active-step distance contraction of `BPM`: when `minimizers f ∩ closedBall (x k) (t k) = ∅`,
`‖x (k + 1) - x k‖ = t k`, squared distance to every `x_star ∈ minimizers f` drops by `t k ^ 2`,
and when `(minimizers f).Nonempty`, `infDist (x (k + 1)) (minimizers f) ^ 2` drops by `t k ^ 2`. -/
theorem bpm_norm_sub_eq_and_dist_sq_le (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hseq : IsBPMSeq f t x) (ht : ∀ k, 0 < t k) (hx₀ : x 0 ∈ effDom f) {k : ℕ}
    (hempty : minimizers f ∩ closedBall (x k) (t k) = ∅) : ‖x (k + 1) - x k‖ = t k ∧
      (∀ x_star ∈ minimizers f, ‖x (k + 1) - x_star‖ ^ 2 ≤ ‖x k - x_star‖ ^ 2 - t k ^ 2) ∧
      ((minimizers f).Nonempty → infDist (x (k + 1)) (minimizers f) ^ 2 ≤
        infDist (x k) (minimizers f) ^ 2 - t k ^ 2) := by
  obtain ⟨hnorm, hpt⟩ := bpm_norm_sub_eq_and_norm_sub_sq_le hf_prop hf_conv hseq ht hx₀ hempty
  refine ⟨hnorm, hpt, fun hmin_ne ↦ ?_⟩
  obtain ⟨x_star, hx_star, hd⟩ := (isClosed_minimizers hf_lsc).exists_infDist_eq_dist hmin_ne (x k)
  rw [dist_eq_norm] at hd
  have hle : infDist (x (k + 1)) (minimizers f) ≤ ‖x (k + 1) - x_star‖ := by
    simpa [dist_eq_norm] using infDist_le_dist_of_mem hx_star
  nlinarith [infDist_nonneg (x := x (k + 1)) (s := minimizers f),
    norm_nonneg (x (k + 1) - x_star), hpt x_star hx_star, congrArg (· ^ 2) hd]

/-- Unconditional monotonicity of `infDist (x k) (minimizers f)` along `BPM` iterates. -/
theorem bpm_antitone_infDist_minimizers (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hseq : IsBPMSeq f t x) (ht : ∀ k, 0 < t k) (hx₀ : x 0 ∈ effDom f)
    (hmin_ne : (minimizers f).Nonempty) : Antitone (fun k ↦ infDist (x k) (minimizers f)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hinter : (minimizers f ∩ closedBall (x k) (t k)).Nonempty
  · rw [infDist_zero_of_mem (bpm_mem_minimizers_of_inter_nonempty hseq hinter)]
    exact infDist_nonneg
  · have hsq := (bpm_norm_sub_eq_and_dist_sq_le hf_prop hf_lsc hf_conv hseq ht hx₀
      (not_nonempty_iff_eq_empty.1 hinter)).2.2 hmin_ne
    nlinarith [infDist_nonneg (x := x (k + 1)) (s := minimizers f),
      infDist_nonneg (x := x k) (s := minimizers f), sq_pos_of_pos (ht k)]

private lemma inter_empty_of_later_notMem_minimizers (hseq : IsBPMSeq f t x) (ht : ∀ j, 0 ≤ t j)
    {k K : ℕ} (hk : k < K) (hxK : x K ∉ minimizers f) :
    minimizers f ∩ closedBall (x k) (t k) = ∅ := by
  by_contra hne
  have hmin := bpm_mem_minimizers_add hseq ht
    (bpm_mem_minimizers_of_inter_nonempty hseq (nonempty_iff_ne_empty.2 hne)) (K - (k + 1))
  rw [show k + 1 + (K - (k + 1)) = K by omega] at hmin; exact hxK hmin

private lemma bpm_norm_sub_le_init_of_notMem_minimizers (hf_prop : IsProperPotential f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hseq : IsBPMSeq f t x) (ht : ∀ k, 0 < t k) (hx₀ : x 0 ∈ effDom f)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ minimizers f)
    {K : ℕ} (hxK : x K ∉ minimizers f) : ∀ j ≤ K, ‖x j - x_star‖ ≤ ‖x 0 - x_star‖ := by
  intro j hj; induction j with
  | zero => exact le_rfl
  | succ m ih =>
      have hmK := Nat.lt_of_succ_le hj
      have hsq := (bpm_norm_sub_eq_and_norm_sub_sq_le hf_prop hf_conv hseq ht hx₀
        (inter_empty_of_later_notMem_minimizers hseq (fun i ↦ (ht i).le) hmK hxK)).2 x_star hx_star
      exact (by nlinarith [sq_pos_of_pos (ht m), norm_nonneg (x (m + 1) - x_star),
        norm_nonneg (x m - x_star)] : ‖x (m + 1) - x_star‖ ≤ ‖x m - x_star‖).trans (ih hmK.le)

/-- Finite-step global convergence of `BPM` when `infDist (x 0) (minimizers f) ^ 2` is bounded by
`∑ k ∈ Finset.range K, t k ^ 2`. -/
theorem bpm_mem_minimizers_of_sum_sq_ge (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hseq : IsBPMSeq f t x) (ht : ∀ k, 0 < t k) (hx₀ : x 0 ∈ effDom f)
    (hmin_ne : (minimizers f).Nonempty) {K : ℕ}
    (hsum : infDist (x 0) (minimizers f) ^ 2 ≤ ∑ k ∈ Finset.range K, t k ^ 2) :
    x K ∈ minimizers f := by
  by_contra hxK
  have hterm : ∀ k ∈ Finset.range K, t k ^ 2 ≤
      infDist (x k) (minimizers f) ^ 2 - infDist (x (k + 1)) (minimizers f) ^ 2 := fun k hk ↦ by
    linarith [(bpm_norm_sub_eq_and_dist_sq_le hf_prop hf_lsc hf_conv hseq ht hx₀
      (inter_empty_of_later_notMem_minimizers hseq (fun j ↦ (ht j).le)
        (Finset.mem_range.1 hk) hxK)).2.2 hmin_ne]
  have htel := (Finset.sum_le_sum hterm).trans_eq
    (Finset.sum_range_sub' (fun j ↦ infDist (x j) (minimizers f) ^ 2) K)
  exact hxK ((isClosed_minimizers hf_lsc).mem_iff_infDist_zero hmin_ne |>.2
    (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))))

/-- Constant-step finite convergence at `K = ⌈infDist (x 0) (minimizers f) ^ 2 / t₀ ^ 2⌉₊`. -/
theorem bpm_const_step_mem_minimizers (hf_prop : IsProperPotential f)
    (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hseq : IsBPMSeq f (fun _ ↦ t₀) x) (hx₀ : x 0 ∈ effDom f)
    (hmin_ne : (minimizers f).Nonempty) :
    x ⌈infDist (x 0) (minimizers f) ^ 2 / t₀ ^ 2⌉₊ ∈ minimizers f := by
  refine bpm_mem_minimizers_of_sum_sq_ge hf_prop hf_lsc hf_conv hseq (fun _ ↦ ht₀) hx₀ hmin_ne ?_
  simpa [Finset.sum_const, nsmul_eq_mul] using
    (div_le_iff₀ (sq_pos_of_pos ht₀)).1 (Nat.le_ceil (infDist (x 0) (minimizers f) ^ 2 / t₀ ^ 2))

/-- One-step function-value contraction of `BPM` for proper convex `f`. -/
theorem bpm_suboptimality_one_step_le (hf_prop : IsProperPotential f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hseq : IsBPMSeq f t x) (ht : ∀ k, 0 < t k) (hx₀ : x 0 ∈ effDom f)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ minimizers f) (k : ℕ) :
    (f (x (k + 1))).toReal - (f x_star).toReal ≤
      (1 + t k / ‖x (k + 1) - x_star‖)⁻¹ * ((f (x k)).toReal - (f x_star).toReal) := by
  have hdom := (mem_effDom_and_antitone_of_isBPMSeq hseq (fun j ↦ (ht j).le) hx₀).1
  have hfk_ge := EReal.toReal_le_toReal (mem_minimizers_iff.1 hx_star (x k))
    (hf_prop.ne_bot x_star) (hdom k)
  have hfac_pos : 0 < 1 + t k / ‖x (k + 1) - x_star‖ :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (ht k).le (norm_nonneg _))
  by_cases hxk1_min : x (k + 1) ∈ minimizers f
  · rw [(apply_eq_optVal_of_mem_minimizers hxk1_min).trans
      (apply_eq_optVal_of_mem_minimizers hx_star).symm, sub_self]
    exact mul_nonneg (inv_nonneg.2 hfac_pos.le) (sub_nonneg.2 hfk_ge)
  · have hempty := eq_empty_iff_forall_notMem.2 fun z hz ↦
      hxk1_min (bpm_mem_minimizers_of_inter_nonempty hseq ⟨z, hz⟩)
    have hnorm_rev : ‖x k - x (k + 1)‖ = t k := norm_sub_rev (x k) (x (k + 1)) ▸
      (bpm_norm_sub_eq_and_norm_sub_sq_le hf_prop hf_conv hseq ht hx₀ hempty).1
    have hd_pos : 0 < ‖x (k + 1) - x_star‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦ hxk1_min (heq ▸ hx_star))
    obtain ⟨c, hc, _, hineq⟩ := exists_nonneg_toReal_le_of_mem_brox
      hf_prop hf_conv (hdom k) (ht k) (hseq k)
    have h_at_xk := hineq (x k) (hdom k); rw [real_inner_self_eq_norm_sq, hnorm_rev] at h_at_xk
    have hsub_le := sub_le_mul_norm_of_add_inner_le hc
      (hineq x_star (mem_effDom_of_mem_minimizers hf_prop hx_star)); rw [hnorm_rev] at hsub_le
    have hmul := mul_le_mul_of_nonneg_right hsub_le (div_pos (ht k) hd_pos).le
    have hcomb : (1 + t k / ‖x (k + 1) - x_star‖) *
        ((f (x (k + 1))).toReal - (f x_star).toReal) ≤ (f (x k)).toReal - (f x_star).toReal := by
      linarith [show c * (t k * ‖x (k + 1) - x_star‖) * (t k / ‖x (k + 1) - x_star‖) =
        c * t k ^ 2 by field_simp [hd_pos.ne']]
    have hinv_mul := mul_le_mul_of_nonneg_left hcomb (inv_pos.2 hfac_pos).le
    rwa [inv_mul_cancel_left₀ hfac_pos.ne'] at hinv_mul

/-- Multi-step linear-type product suboptimality bound for `BPM` on proper convex objectives. -/
theorem bpm_suboptimality_prod_le (hf_prop : IsProperPotential f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    (hseq : IsBPMSeq f t x) (ht : ∀ k, 0 < t k) (hx₀ : x 0 ∈ effDom f)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ minimizers f) (K : ℕ) :
    (f (x K)).toReal - (f x_star).toReal ≤ (∏ k ∈ Finset.range K, (1 + t k / ‖x 0 - x_star‖)⁻¹) *
      ((f (x 0)).toReal - (f x_star).toReal) := by
  have hdom := (mem_effDom_and_antitone_of_isBPMSeq hseq (fun j ↦ (ht j).le) hx₀).1
  have hΔ_nn : ∀ j, 0 ≤ (f (x j)).toReal - (f x_star).toReal := fun j ↦ sub_nonneg.2
    (EReal.toReal_le_toReal (mem_minimizers_iff.1 hx_star (x j)) (hf_prop.ne_bot x_star) (hdom j))
  by_cases hxK : x K ∈ minimizers f
  · rw [(apply_eq_optVal_of_mem_minimizers hxK).trans
      (apply_eq_optVal_of_mem_minimizers hx_star).symm, sub_self]
    exact mul_nonneg (Finset.prod_nonneg fun k _ ↦ inv_nonneg.2
      (add_nonneg zero_le_one (div_nonneg (ht k).le (norm_nonneg _)))) (hΔ_nn 0)
  · have hdist_le := bpm_norm_sub_le_init_of_notMem_minimizers hf_prop hf_conv hseq ht hx₀
      hx_star hxK
    suffices hind : ∀ m ≤ K, (f (x m)).toReal - (f x_star).toReal ≤
        (∏ k ∈ Finset.range m, (1 + t k / ‖x 0 - x_star‖)⁻¹) *
          ((f (x 0)).toReal - (f x_star).toReal) from hind K le_rfl
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
        have hm1_not : x (m + 1) ∉ minimizers f := fun hmin ↦ by
          have h := bpm_mem_minimizers_add hseq (fun j ↦ (ht j).le) hmin (K - (m + 1))
          rw [show m + 1 + (K - (m + 1)) = K by omega] at h; exact hxK h
        have hdm1_pos : 0 < ‖x (m + 1) - x_star‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦ hm1_not (heq ▸ hx_star))
        have hdiv_le := div_le_div_of_nonneg_left (ht m).le hdm1_pos (hdist_le (m + 1) hm)
        have hfac_pos :=
          add_pos_of_pos_of_nonneg one_pos (div_nonneg (ht m).le (norm_nonneg (x 0 - x_star)))
        have hstep := (bpm_suboptimality_one_step_le hf_prop hf_conv hseq ht hx₀ hx_star m).trans
          (mul_le_mul_of_nonneg_right (inv_anti₀ hfac_pos (add_le_add_right hdiv_le 1)) (hΔ_nn m))
        refine hstep.trans ((mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm))
          (inv_nonneg.2 hfac_pos.le)).trans_eq ?_)
        rw [Finset.prod_range_succ]; ring

/-- Constant-radius `O(1 / K)` sublinear convergence guarantee for `BPM` (`K ≥ 1`, `t₀ > 0`). -/
theorem bpm_suboptimality_sublinear_le (hf_prop : IsProperPotential f)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | f p.1 ≤ p.2})
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hseq : IsBPMSeq f (fun _ ↦ t₀) x) (hx₀ : x 0 ∈ effDom f)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ minimizers f) {K : ℕ} (hK : 1 ≤ K) :
    (f (x K)).toReal - (f x_star).toReal ≤ (2 * ‖x 0 - x_star‖ / (2 * ‖x 0 - x_star‖ + t₀)) *
      (‖x 0 - x_star‖ ^ 2 / (2 * (K : ℝ) * t₀ ^ 2)) * ((f (x 0)).toReal - (f x_star).toReal) := by
  obtain ⟨hdom, hanti_f⟩ := mem_effDom_and_antitone_of_isBPMSeq hseq (fun _ ↦ ht₀.le) hx₀
  have hstar_dom := mem_effDom_of_mem_minimizers hf_prop hx_star
  let d₀ : ℝ := ‖x 0 - x_star‖; let Δ : ℕ → ℝ := fun j ↦ (f (x j)).toReal - (f x_star).toReal
  have hΔ_nn : ∀ j, 0 ≤ Δ j := fun j ↦ sub_nonneg.2
    (EReal.toReal_le_toReal (mem_minimizers_iff.1 hx_star (x j)) (hf_prop.ne_bot x_star) (hdom j))
  have hΔ_anti : Antitone Δ := fun i j hij ↦
    sub_le_sub_right (EReal.toReal_le_toReal (hanti_f hij) (hf_prop.ne_bot (x j)) (hdom i)) _
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  by_cases hxK : x K ∈ minimizers f
  · change (f (x K)).toReal - (f x_star).toReal ≤
      (2 * d₀ / (2 * d₀ + t₀)) * (d₀ ^ 2 / (2 * (K : ℝ) * t₀ ^ 2)) * Δ 0
    rw [(apply_eq_optVal_of_mem_minimizers hxK).trans
      (apply_eq_optVal_of_mem_minimizers hx_star).symm, sub_self]
    have hd₀_nn : 0 ≤ d₀ := norm_nonneg _; have hΔ0_nn : 0 ≤ Δ 0 := hΔ_nn 0; positivity
  · have hd₀_pos : 0 < d₀ := norm_pos_iff.2 (sub_ne_zero.2 fun heq ↦ hxK <| by
      have h := bpm_mem_minimizers_add hseq (fun _ ↦ ht₀.le) (heq ▸ hx_star) K; rwa [zero_add] at h)
    have hstep_info : ∀ k < K, ‖x k - x (k + 1)‖ = t₀ ∧
        ‖x (k + 1) - x_star‖ ^ 2 ≤ ‖x k - x_star‖ ^ 2 - t₀ ^ 2 := fun k hk ↦ by
      have hempty := inter_empty_of_later_notMem_minimizers hseq (fun _ ↦ ht₀.le) hk hxK
      obtain ⟨hn, hsq⟩ := bpm_norm_sub_eq_and_norm_sub_sq_le hf_prop hf_conv hseq
        (fun _ ↦ ht₀) hx₀ hempty
      rw [norm_sub_rev] at hn; exact ⟨hn, hsq x_star hx_star⟩
    have hdist_le := bpm_norm_sub_le_init_of_notMem_minimizers hf_prop hf_conv hseq
      (fun _ ↦ ht₀) hx₀ hx_star hxK
    let hex := fun k ↦ exists_nonneg_toReal_le_of_mem_brox hf_prop hf_conv (hdom k) ht₀ (hseq k)
    let c : ℕ → ℝ := fun k ↦ (hex k).choose
    have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ (hex k).choose_spec.1
    have hc_ineq : ∀ k, ∀ y ∈ effDom f,
        (f (x (k + 1))).toReal + c k * ⟪x k - x (k + 1), y - x (k + 1)⟫ ≤ (f y).toReal :=
      fun k ↦ (hex k).choose_spec.2.2
    have hterm_upper : ∀ k < K, Δ (k + 1) + c k * t₀ ^ 2 / 2 ≤
        (Δ 0 / (2 * t₀ ^ 2)) * (‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2) := fun k hk ↦ by
      obtain ⟨hn_k, hsq_k⟩ := hstep_info k hk; have h_star := hc_ineq k x_star hstar_dom
      have h3pt := inner_sub_sub_eq_half_norm_sq (x k) x_star (x (k + 1)); rw [hn_k] at h3pt
      have h1 : Δ (k + 1) + c k * t₀ ^ 2 / 2 ≤
          (c k / 2) * (‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2) := by
        dsimp [Δ]; nlinarith [hc_nn k]
      have h_xk := hc_ineq k (x k) (hdom k); rw [real_inner_self_eq_norm_sq, hn_k] at h_xk
      have hc_le : c k ≤ Δ 0 / t₀ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos ht₀)]
        have hle0 := hΔ_anti (Nat.zero_le k); have hnn1 := hΔ_nn (k + 1)
        dsimp [Δ] at hle0 hnn1 ⊢; linarith
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by nlinarith [sq_pos_of_pos ht₀]))
      linarith [show Δ 0 / t₀ ^ 2 / 2 = Δ 0 / (2 * t₀ ^ 2) by ring]
    have hc_step : ∀ k, k + 1 < K → c (k + 1) ≤ c k := fun k hk1 ↦ by
      have hn_k := (hstep_info k (Nat.lt_of_succ_lt hk1)).1
      have hn_k1 := (hstep_info (k + 1) hk1).1
      have h_low := hc_ineq (k + 1) (x (k + 1)) (hdom (k + 1))
      rw [real_inner_self_eq_norm_sq, hn_k1] at h_low
      have h_high := sub_le_mul_norm_of_add_inner_le (hc_nn k)
        (hc_ineq k (x (k + 2)) (hdom (k + 2)))
      rw [hn_k, hn_k1] at h_high; exact le_of_mul_le_mul_right (by nlinarith) (sq_pos_of_pos ht₀)
    have hc_last_le : ∀ k < K, c (K - 1) ≤ c k := fun k hk ↦ by
      suffices ∀ j, k + j < K → c (k + j) ≤ c k by
        rw [show K - 1 = k + (K - 1 - k) by omega]; exact this (K - 1 - k) (by omega)
      intro j; induction j with
      | zero => simp
      | succ j ih => exact fun hkj ↦ (hc_step (k + j) hkj).trans (ih (by omega))
    have hc_last_lower : (t₀ / (2 * d₀)) * Δ K ≤ c (K - 1) * t₀ ^ 2 / 2 := by
      have hm_succ : K - 1 + 1 = K := by omega
      have h_star := sub_le_mul_norm_of_add_inner_le (hc_nn (K - 1))
        (hc_ineq (K - 1) x_star hstar_dom)
      have hn_m := (hstep_info (K - 1) (by omega)).1
      rw [hm_succ] at h_star hn_m; rw [hn_m] at h_star
      have hΔK_le : Δ K ≤ c (K - 1) * (t₀ * d₀) := h_star.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hdist_le K le_rfl) ht₀.le) (hc_nn (K - 1)))
      have hmul := mul_le_mul_of_nonneg_left hΔK_le (div_pos ht₀ (by positivity : 0 < 2 * d₀)).le
      linarith [show t₀ / (2 * d₀) * (c (K - 1) * (t₀ * d₀)) = c (K - 1) * t₀ ^ 2 / 2 by
        field_simp [hd₀_pos.ne']]
    have hsum_term : ∀ k ∈ Finset.range K, ((2 * d₀ + t₀) / (2 * d₀)) * Δ K ≤
        (Δ 0 / (2 * t₀ ^ 2)) * (‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2) := fun k hk ↦ by
      have hk_lt := Finset.mem_range.1 hk; have hΔ_le : Δ K ≤ Δ (k + 1) := hΔ_anti (by omega)
      have hc_le : c (K - 1) * t₀ ^ 2 / 2 ≤ c k * t₀ ^ 2 / 2 := by
        nlinarith [hc_last_le k hk_lt, sq_pos_of_pos ht₀]
      rw [show (2 * d₀ + t₀) / (2 * d₀) = 1 + t₀ / (2 * d₀) by field_simp [hd₀_pos.ne']]
      exact (by linarith : (1 + t₀ / (2 * d₀)) * Δ K ≤ Δ (k + 1) + c k * t₀ ^ 2 / 2).trans
        (hterm_upper k hk_lt)
    have hsum := Finset.sum_le_sum hsum_term
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun j ↦ ‖x j - x_star‖ ^ 2) K] at hsum
    have htele_le := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg ‖x K - x_star‖] : d₀ ^ 2 - ‖x K - x_star‖ ^ 2 ≤ d₀ ^ 2)
      (div_nonneg (hΔ_nn 0) (by positivity : 0 ≤ 2 * t₀ ^ 2))
    have hmain : ((K : ℝ) * ((2 * d₀ + t₀) / (2 * d₀))) * Δ K ≤ (Δ 0 / (2 * t₀ ^ 2)) * d₀ ^ 2 := by
      linarith [hsum.trans htele_le]
    change Δ K ≤ (2 * d₀ / (2 * d₀ + t₀)) * (d₀ ^ 2 / (2 * (K : ℝ) * t₀ ^ 2)) * Δ 0
    have hden_pos : 0 < 2 * d₀ + t₀ := by positivity
    refine ((le_div_iff₀' (by positivity)).2 hmain).trans_eq ?_
    field_simp [hK_pos.ne', ht₀.ne', hd₀_pos.ne', hden_pos.ne']

end ConvexBPM

section SmoothRealBPM

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℕ → ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin d)}

/-- For differentiable convex `f : ℝ^d → ℝ`, `∂(erealOfReal f)(u) = {gradient f u}`. -/
theorem subdifferential_erealOfReal_eq_singleton_gradient (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) (u : EuclideanSpace ℝ (Fin d)) :
    subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (erealOfReal f) u = {gradient f u} := by
  have htoReal : (fun x' ↦ (erealOfReal f x').toReal) = f := by ext x'; simp
  have hdom : ∀ᶠ x' in 𝓝 u, erealOfReal f x' ≠ ⊤ :=
    Eventually.of_forall fun x' ↦ EReal.coe_ne_top (f x')
  ext g; rw [mem_singleton_iff]; refine ⟨fun hg ↦ ?_, fun hge ↦ ?_⟩
  · have hgrad := gradient_toReal_eq_of_mem_subdifferential hg hdom (htoReal.symm ▸ hf_diff u)
    rwa [htoReal, eq_comm] at hgrad
  · subst hge; have hmem := gradient_toReal_mem_subdifferential
      (convex_epigraph_erealOfReal_iff.2 hf_conv) (fun x' ↦ EReal.coe_ne_bot (f x'))
      (EReal.coe_ne_top (f u)) (htoReal.symm ▸ hf_diff u)
    rwa [htoReal] at hmem

private lemma real_bpm_step_descent_and_grad_le (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) (hseq : IsRealBPMSeq f t x) (ht : ∀ k, 0 < t k) (k : ℕ) :
    t k * ‖gradient f (x (k + 1))‖ ≤ f (x k) - f (x (k + 1)) ∧
      ‖gradient f (x (k + 1))‖ ≤ ‖gradient f (x k)‖ := by
  by_cases hg0 : gradient f (x (k + 1)) = 0
  · rw [hg0, norm_zero, mul_zero]
    exact ⟨sub_nonneg.2 ((mem_realBrox_iff.1 (hseq k)).2 (x k) (mem_closedBall_self (ht k).le)),
      norm_nonneg _⟩
  · obtain ⟨c, hc, hsub, hineq⟩ := exists_nonneg_realBrox_le hf_conv (ht k) (hseq k)
    rw [subdifferential_erealOfReal_eq_singleton_gradient hf_diff hf_conv (x (k + 1)),
      mem_singleton_iff] at hsub
    have hxk1_not_min : x (k + 1) ∉ minimizers (erealOfReal f) := fun hmin ↦ by
      have hzero_sub : (0 : EuclideanSpace ℝ (Fin d)) ∈
          subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (erealOfReal f) (x (k + 1)) :=
        (mem_subdifferential_iff _).2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
          fun y ↦ by simpa using mem_minimizers_iff.1 hmin y⟩
      rw [subdifferential_erealOfReal_eq_singleton_gradient hf_diff hf_conv (x (k + 1)),
        mem_singleton_iff] at hzero_sub; exact hg0 hzero_sub.symm
    have hempty : closedBall (x k) (t k) ∩ minimizers (erealOfReal f) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun z hz ↦ hxk1_not_min
        ((brox_subset_minimizers_of_inter_nonempty ⟨z, hz⟩).2 (by simpa using hseq k))
    have hnorm_rev := norm_sub_eq_of_mem_brox (isProperPotential_erealOfReal f)
      (convex_epigraph_erealOfReal_iff.2 hf_conv) (by simp) (ht k).le hempty (by simpa using hseq k)
    have h_at_xk := hineq (x k); rw [real_inner_self_eq_norm_sq, hnorm_rev] at h_at_xk
    have hdesc : t k * ‖gradient f (x (k + 1))‖ ≤ f (x k) - f (x (k + 1)) := by
      rw [← hsub, norm_smul, Real.norm_of_nonneg hc, hnorm_rev]; nlinarith
    have hmem_xk : gradient f (x k) ∈
        subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (erealOfReal f) (x k) := by
      rw [subdifferential_erealOfReal_eq_singleton_gradient hf_diff hf_conv]; exact mem_singleton _
    have hup_raw := toReal_add_le_toReal_of_mem_subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin d))) hmem_xk (x' := x (k + 1)) (EReal.coe_ne_top _)
    simp only [erealOfReal_apply, EReal.toReal_coe, innerₗ_apply_apply] at hup_raw
    have hneg : ⟪x (k + 1) - x k, gradient f (x k)⟫ = -⟪x k - x (k + 1), gradient f (x k)⟫ := by
      rw [← inner_neg_left, neg_sub]
    have hcs := (real_inner_le_norm (x k - x (k + 1)) (gradient f (x k))).trans_eq
      (by rw [hnorm_rev])
    exact ⟨hdesc, le_of_mul_le_mul_left (hdesc.trans (by linarith)) (ht k)⟩

/-- Gradient-norm monotonicity `‖gradient f (x (k + 1))‖ ≤ ‖gradient f (x k)‖` along `BPM`. -/
theorem bpm_norm_gradient_le (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hseq : IsRealBPMSeq f t x) (ht : ∀ k, 0 < t k) (k : ℕ) :
    ‖gradient f (x (k + 1))‖ ≤ ‖gradient f (x k)‖ :=
  (real_bpm_step_descent_and_grad_le hf_diff hf_conv hseq ht k).2

/-- Weighted gradient-norm ergodic bound of `BPM` relative to `realOptVal f`. -/
theorem bpm_weighted_norm_gradient_sum_le_realOptVal (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) (hbdd : BddBelow (Set.range f))
    (hseq : IsRealBPMSeq f t x) (ht : ∀ k, 0 < t k) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, (t k / ∑ j ∈ Finset.range K, t j) * ‖gradient f (x (k + 1))‖ ≤
      (f (x 0) - realOptVal f) / ∑ j ∈ Finset.range K, t j := by
  let S : ℝ := ∑ j ∈ Finset.range K, t j
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ ht j) (Finset.nonempty_range_iff.2 (by omega))
  have hsum_raw := (Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦
    (real_bpm_step_descent_and_grad_le hf_diff hf_conv hseq ht k).1).trans
    ((Finset.sum_range_sub' (fun j ↦ f (x j)) K).trans_le
      (sub_le_sub_left (ciInf_le hbdd (x K)) (f (x 0))))
  have hdiv := div_le_div_of_nonneg_right hsum_raw hS_pos.le
  have hrew : (∑ k ∈ Finset.range K, t k * ‖gradient f (x (k + 1))‖) / S =
      ∑ k ∈ Finset.range K, (t k / S) * ‖gradient f (x (k + 1))‖ := by
    simp only [Finset.sum_div, ← div_mul_eq_mul_div]
  rwa [hrew] at hdiv

/-- Weighted gradient-norm ergodic bound of `BPM` at any `x_star ∈ realMinimizers f`. -/
theorem bpm_weighted_norm_gradient_sum_le (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) (hseq : IsRealBPMSeq f t x) (ht : ∀ k, 0 < t k)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ realMinimizers f)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, (t k / ∑ j ∈ Finset.range K, t j) * ‖gradient f (x (k + 1))‖ ≤
      (f (x 0) - f x_star) / ∑ j ∈ Finset.range K, t j := by
  have hbdd : BddBelow (Set.range f) :=
    ⟨f x_star, by rintro _ ⟨y, rfl⟩; exact mem_realMinimizers_iff.1 hx_star y⟩
  rw [apply_eq_realOptVal_of_mem_realMinimizers hx_star]
  exact bpm_weighted_norm_gradient_sum_le_realOptVal hf_diff hf_conv hbdd hseq ht hK

end SmoothRealBPM

/-- Constrained nonsmooth convex objective `f(z) = ‖z‖ + δ_{B_2(0)}(z)` on `ℝ^2`. -/
def nonsmoothConeBallObj (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (‖z‖ : EReal) + charIndicator (closedBall 0 2) z

private lemma lowerSemicontinuous_nonsmoothConeBallObj :
    LowerSemicontinuous nonsmoothConeBallObj := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y; induction y with
  | bot =>
      convert isClosed_empty using 1; ext z; simp only [mem_preimage, mem_Iic, mem_empty_iff_false,
        iff_false]; exact not_le_of_gt (EReal.bot_lt_zero.trans_le
        (add_nonneg (EReal.coe_nonneg.2 (norm_nonneg z)) (charIndicator_nonneg _ z)))
  | top => convert isClosed_univ using 1; ext z; simp
  | coe r =>
      have heq : nonsmoothConeBallObj ⁻¹' Iic (r : EReal) =
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ∩ {z | ‖z‖ ≤ r} := by
        ext z; by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 <;>
          simp [nonsmoothConeBallObj, hz]
      rw [heq]; exact isClosed_closedBall.inter (isClosed_le continuous_norm continuous_const)

private lemma convex_epigraph_nonsmoothConeBallObj :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | nonsmoothConeBallObj p.1 ≤ p.2} := by
  rintro ⟨z₁, r₁⟩ hr₁ ⟨z₂, r₂⟩ hr₂ a b ha hb hab
  simp only [mem_ofPred, nonsmoothConeBallObj] at hr₁ hr₂ ⊢
  have hmem : ∀ z (r : ℝ), (‖z‖ : EReal) + charIndicator (closedBall 0 2) z ≤ r →
      z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := fun z r hr ↦ by
    by_contra hnot; rw [charIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hr
    exact EReal.coe_ne_top r hr
  have hz₁ := hmem z₁ r₁ hr₁; have hz₂ := hmem z₂ r₂ hr₂
  rw [charIndicator_of_mem hz₁, add_zero, EReal.coe_le_coe_iff] at hr₁
  rw [charIndicator_of_mem hz₂, add_zero, EReal.coe_le_coe_iff] at hr₂
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    charIndicator_of_mem (convex_closedBall 0 2 hz₁ hz₂ ha hb hab), add_zero, EReal.coe_le_coe_iff]
  have htri := (norm_add_le (a • z₁) (b • z₂)).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  nlinarith

private lemma minimizers_nonsmoothConeBallObj : minimizers nonsmoothConeBallObj = {0} := by
  ext z; rw [mem_minimizers_iff, mem_singleton_iff]
  have hz0 : nonsmoothConeBallObj 0 = 0 := by
    simp [nonsmoothConeBallObj, mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨fun hz ↦ ?_, fun h0 ↦ ?_⟩
  · have hle : nonsmoothConeBallObj z ≤ 0 := hz0 ▸ hz 0
    have hnorm_le : (‖z‖ : EReal) ≤ nonsmoothConeBallObj z := by
      simpa [nonsmoothConeBallObj] using add_le_add_right (charIndicator_nonneg _ z) (‖z‖ : EReal)
    exact norm_le_zero_iff.1 (EReal.coe_le_coe_iff.1 (hnorm_le.trans hle))
  · subst h0; intro y; rw [hz0]
    exact add_nonneg (EReal.coe_nonneg.2 (norm_nonneg y)) (charIndicator_nonneg _ y)

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` verifying properness, lower
semicontinuity, convexity, nontrivial effective domain, active boundary step, finite convergence,
and the `O(1 / K)` rate on `nonsmoothConeBallObj`. -/
theorem exists_nonsmoothConeBall_bpm_witness :
    IsProperPotential nonsmoothConeBallObj ∧ LowerSemicontinuous nonsmoothConeBallObj ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | nonsmoothConeBallObj p.1 ≤ p.2} ∧
      effDom nonsmoothConeBallObj ≠ Set.univ ∧
      ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
        x 0 = EuclideanSpace.single 0 1 ∧ x 0 ∈ effDom nonsmoothConeBallObj ∧
        IsBPMSeq nonsmoothConeBallObj (fun _ ↦ (1 / 2 : ℝ)) x ∧
        closedBall (x 0) (1 / 2) ∩ minimizers nonsmoothConeBallObj = ∅ ∧
        ‖x 1 - x 0‖ = 1 / 2 ∧ x 4 = 0 ∧
        ∀ K ≥ 1, (nonsmoothConeBallObj (x K)).toReal - (nonsmoothConeBallObj 0).toReal ≤
          (2 * ‖x 0 - 0‖ / (2 * ‖x 0 - 0‖ + 1 / 2)) *
            (‖x 0 - 0‖ ^ 2 / (2 * (K : ℝ) * (1 / 2 : ℝ) ^ 2)) *
            ((nonsmoothConeBallObj (x 0)).toReal - (nonsmoothConeBallObj 0).toReal) := by
  have hprop : IsProperPotential nonsmoothConeBallObj :=
    ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, charIndicator_ne_bot _ _⟩,
      0, by simp [nonsmoothConeBallObj, mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)]⟩
  have hlsc := lowerSemicontinuous_nonsmoothConeBallObj
  have hconv := convex_epigraph_nonsmoothConeBallObj
  have hdom_ne : effDom nonsmoothConeBallObj ≠ Set.univ := fun huniv ↦ by
    have hmem : EuclideanSpace.single (0 : Fin 2) (3 : ℝ) ∈ effDom nonsmoothConeBallObj :=
      huniv ▸ mem_univ _
    have hnot : EuclideanSpace.single (0 : Fin 2) (3 : ℝ) ∉
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rw [mem_closedBall, dist_zero_right, PiLp.norm_single,
        Real.norm_of_nonneg (by norm_num)]; norm_num
    exact (mem_effDom_iff.1 hmem) (by simp [nonsmoothConeBallObj, charIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)])
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx₀_norm : ‖x₀‖ = 1 := by dsimp [x₀]; rw [PiLp.norm_single, Real.norm_of_nonneg zero_le_one]
  have hx₀_dom : x₀ ∈ effDom nonsmoothConeBallObj := by
    have hx₀_ball : x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rw [mem_closedBall, dist_zero_right, hx₀_norm]; norm_num
    simp [mem_effDom_iff, nonsmoothConeBallObj, charIndicator_of_mem hx₀_ball]
  obtain ⟨x, hx0_eq, hseq⟩ :=
    exists_isBPMSeq hlsc (fun _ ↦ by norm_num : ∀ _ : ℕ, (0 : ℝ) ≤ 1 / 2) x₀
  have h0_min : (0 : EuclideanSpace ℝ (Fin 2)) ∈ minimizers nonsmoothConeBallObj := by
    rw [minimizers_nonsmoothConeBallObj]; exact mem_singleton 0
  have hempty : closedBall (x 0) (1 / 2) ∩ minimizers nonsmoothConeBallObj = ∅ := by
    rw [minimizers_nonsmoothConeBallObj, hx0_eq, eq_empty_iff_forall_notMem]
    rintro z ⟨hz_ball, rfl⟩; rw [mem_closedBall, dist_zero_left, hx₀_norm] at hz_ball
    norm_num at hz_ball
  have hx0_dom' : x 0 ∈ effDom nonsmoothConeBallObj := hx0_eq ▸ hx₀_dom
  have hstep1 := (bpm_norm_sub_eq_and_dist_sq_le hprop hlsc hconv hseq (fun _ ↦ by norm_num)
    hx0_dom' (by rwa [inter_comm])).1
  have hx4_min : x 4 ∈ minimizers nonsmoothConeBallObj := by
    refine bpm_mem_minimizers_of_sum_sq_ge hprop hlsc hconv hseq (fun _ ↦ by norm_num)
      hx0_dom' ⟨0, h0_min⟩ ?_
    rw [minimizers_nonsmoothConeBallObj, infDist_singleton, dist_zero_right, hx0_eq, hx₀_norm]
    norm_num
  rw [minimizers_nonsmoothConeBallObj, mem_singleton_iff] at hx4_min
  exact ⟨hprop, hlsc, hconv, hdom_ne, x, hx0_eq, hx0_dom', hseq, hempty, hstep1, hx4_min,
    fun K hK ↦ bpm_suboptimality_sublinear_le hprop hconv (by norm_num) hseq hx0_dom' h0_min hK⟩

end Papers.arxiv_2502_02002
