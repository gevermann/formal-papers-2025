module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin, "A Fully
   Adaptive Frank-Wolfe Algorithm for Relatively Smooth Problems and Its Application to
   Centralized Distributed Optimization", arXiv:2507.05669 (v2),
   https://arxiv.org/abs/2507.05669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05669.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Connected.Basic

/-!
# Linear Convergence Rate of Fully Adaptive Frank–Wolfe under Relative Strong Convexity

Formalization of the linear convergence analysis from Vyguzov and Stonyakin,
*A Fully Adaptive Frank-Wolfe Algorithm for Relatively Smooth Problems and Its Application to
Centralized Distributed Optimization* (`arXiv:2507.05669v2`).

## Main declarations

* `Papers.arxiv_2507_05669.distToFrontier` and `Papers.arxiv_2507_05669.bregmanDiam`: distance
  from a point to the topological frontier `frontier Q` and Bregman diameter
  `sSup_{x, y ∈ Q} V_h(x, y)`.
* `Papers.arxiv_2507_05669.closedBall_subset_of_mem_interior_of_lt_sInf_frontier`,
  `Papers.arxiv_2507_05669.distToFrontier_pos_of_mem_interior`, and
  `Papers.arxiv_2507_05669.closedBall_distToFrontier_subset`: closed-ball containment around an
  interior point up to its distance to the topological frontier.
* `Papers.arxiv_2507_05669.neg_inner_lmo_ge_mul_norm`: gradient norm lower bound
  `δ * ‖gf x‖ ≤ -⟪gf x, s - x⟫_ℝ` when `Metric.closedBall xStar δ ⊆ Q`.
* `Papers.arxiv_2507_05669.scaling_condition_of_interior_minimizer`,
  `Papers.arxiv_2507_05669.scaling_condition_of_mem_interior_of_lt_sInf_frontier`, and
  `Papers.arxiv_2507_05669.scaling_condition_of_interior_minimizer_exact`: explicit Bregman
  scaling parameter `τ = (δ / D) * (ε / D_V)` for an interior minimizer.
* `Papers.arxiv_2507_05669.linearContractionFactor`: per-iteration contraction factor `1 / 2`
  when `α = 1` and
  `1 - min (1 / 2) ((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *`
  `((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1)))` otherwise.
* `Papers.arxiv_2507_05669.young_rpow_progress_bound`: weighted Young inequality bridge
  bounding `(γ ^ (γ / (γ - 1)) / (γ - 1)) * μEff ^ (1 / (γ - 1)) * hk` by
  `GStar * (GStar / VStar) ^ (1 / (γ - 1))` when `hk ≤ GStar - μEff * VStar`.
* `Papers.arxiv_2507_05669.adaptiveFW_one_step_linear_contract`,
  `Papers.arxiv_2507_05669.adaptiveFW_linear_rate`, and
  `Papers.arxiv_2507_05669.adaptiveFW_linear_rate_pow`: one-step, product, and uniform geometric
  linear convergence under relative strong convexity and the Bregman scaling condition.
* `Papers.arxiv_2507_05669.adaptiveFW_linear_rate_interior` and
  `Papers.arxiv_2507_05669.adaptiveFW_linear_rate_interior_exact`: linear convergence
  specializations for an interior minimizer.
* `Papers.arxiv_2507_05669.counterexample_unclipped_linear_factor` and
  `Papers.arxiv_2507_05669.counterexample_literal_strong_conv_theorem`: explicit parameter and
  full `EuclideanSpace ℝ (Fin 1)` witnesses showing that the literal unclipped expressions in
  Theorem 2 (`FW_rs_distributed_and_full_adaptive_long_version.tex:474-482`) and Corollary 1
  (`FW_rs_distributed_and_full_adaptive_long_version.tex:542-550`) can become strictly negative and
  violate the claimed contraction bounds.

## Source correspondence

Read against
`FW_rs_distributed_and_full_adaptive_long_version.tex`
(`arXiv:2507.05669v2`):

* Section 2.3, Eq. (15) (`FW_rs_distributed_and_full_adaptive_long_version.tex:450`):
  `Papers.arxiv_2507_05669.neg_inner_lmo_ge_mul_norm`.
* Lemma 4 (`FW_rs_distributed_and_full_adaptive_long_version.tex:438-446`):
  `Papers.arxiv_2507_05669.scaling_condition_of_interior_minimizer`,
  `Papers.arxiv_2507_05669.scaling_condition_of_mem_interior_of_lt_sInf_frontier`,
  `Papers.arxiv_2507_05669.scaling_condition_of_interior_minimizer_exact`.
* Theorem 2 (`FW_rs_distributed_and_full_adaptive_long_version.tex:474-482`):
  `Papers.arxiv_2507_05669.adaptiveFW_one_step_linear_contract`,
  `Papers.arxiv_2507_05669.adaptiveFW_linear_rate`,
  `Papers.arxiv_2507_05669.adaptiveFW_linear_rate_pow`.
* Corollary 1 (`FW_rs_distributed_and_full_adaptive_long_version.tex:542-550`):
  `Papers.arxiv_2507_05669.adaptiveFW_linear_rate_interior`,
  `Papers.arxiv_2507_05669.adaptiveFW_linear_rate_interior_exact`.

## Formalization Notes

In Theorem 2 (`FW_rs_distributed_and_full_adaptive_long_version.tex:474-482`) and Corollary 1
(`FW_rs_distributed_and_full_adaptive_long_version.tex:542-550`) of `arXiv:2507.05669v2`, the
source displays the unclipped contraction expression
`1 - (γ_min ^ (γ_min / (γ_min - 1)) / (γ_min + 1)) *`
`((τ * μ) / (2 * L_max)) ^ (1 / (γ_min - 1))`
(with `τ` replaced by `(δ / (2 * D)) * (ε / D_V)` in Corollary 1): it omits the outer
`min (1 / 2) ·` guard and `1 / 2` prefactor appearing in the proof at lines 491-492 and 528-529,
writes `γ_min + 1` in the denominator in place of `γ_min - 1`, writes `μ / (2 * L_max)` without the
factor `L` from Definition 1 (Eq. (6), line 103), applies Eq. (9) (line 175) in the reverse
direction at lines 528-533, and introduces an extra `1 / 2` in Corollary 1's `δ / (2 * D)`. Pairing
`young_rpow_progress_bound` with `IsRelativelyStronglyConvexOn`, `SatisfiesScalingConditionOn`, and
`adaptiveFW_progress_le` yields the exact unconditional contraction factor `linearContractionFactor`
(and `τ = (δ / D) * (ε / D_V)` from Lemma 4).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05669

open Set Real PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

/-! ### Interior minimizer ball containment and Bregman scaling parameter -/

section InteriorScaling

/-- Distance from `xStar` to the topological frontier `frontier Q`. -/
@[nolint defsWithUnderscore]
def distToFrontier {H : Type*} [NormedAddCommGroup H] (Q : Set H) (xStar : H) : ℝ :=
  sInf ((fun y ↦ ‖xStar - y‖) '' frontier Q)

/-- Definitional unfolding of `distToFrontier`. -/
theorem distToFrontier_def {H : Type*} [NormedAddCommGroup H] (Q : Set H) :
    distToFrontier Q = fun xStar ↦ sInf ((fun y ↦ ‖xStar - y‖) '' frontier Q) :=
  (rfl)

/-- Evaluation of `distToFrontier` at a point `xStar`. -/
@[grind =]
theorem distToFrontier_apply {H : Type*} [NormedAddCommGroup H] (Q : Set H) (xStar : H) :
    distToFrontier Q xStar = sInf ((fun y ↦ ‖xStar - y‖) '' frontier Q) :=
  (rfl)

/-- Bregman diameter `sSup_{x, y ∈ Q} V_h(x, y)` of a set `Q` with respect to `h`. -/
@[nolint defsWithUnderscore]
def bregmanDiam {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : H → ℝ) (Q : Set H) : ℝ :=
  sSup ((fun p : H × H ↦ bregmanDivergence h p.1 p.2) '' (Q ×ˢ Q))

/-- Definitional unfolding of `bregmanDiam`. -/
theorem bregmanDiam_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (h : H → ℝ) :
    bregmanDiam h = fun Q ↦ sSup ((fun p : H × H ↦ bregmanDivergence h p.1 p.2) '' (Q ×ˢ Q)) :=
  (rfl)

/-- Evaluation of `bregmanDiam` at a set `Q`. -/
@[grind =]
theorem bregmanDiam_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : H → ℝ) (Q : Set H) :
    bregmanDiam h Q = sSup ((fun p : H × H ↦ bregmanDivergence h p.1 p.2) '' (Q ×ˢ Q)) :=
  (rfl)

/-- If `Q : Set H` is closed, `xStar ∈ interior Q`, and `δ` is strictly less than
`sInf ((fun y ↦ ‖xStar - y‖) '' frontier Q)`, then `Metric.closedBall xStar δ ⊆ Q`. -/
theorem closedBall_subset_of_mem_interior_of_lt_sInf_frontier {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : Set H} (hQ : IsClosed Q) {xStar : H}
    (hxStar : xStar ∈ interior Q) {δ : ℝ}
    (hδ_lt : δ < sInf ((fun y ↦ ‖xStar - y‖) '' frontier Q)) :
    Metric.closedBall xStar δ ⊆ Q := by
  intro z hz_ball
  by_contra hzQ
  let γ : ℝ → H := fun t ↦ xStar + t • (z - xStar)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' interior Q := by
    refine ⟨left_mem_Icc.2 zero_le_one, ?_⟩
    simpa [γ] using hxStar
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' Qᶜ := by
    refine ⟨right_mem_Icc.2 zero_le_one, ?_⟩
    simpa [γ] using hzQ
  have hnot_sub : ¬ (Icc (0 : ℝ) 1 ⊆ γ ⁻¹' interior Q ∪ γ ⁻¹' Qᶜ) := by
    intro hsub
    have hinter := isPreconnected_Icc (γ ⁻¹' interior Q) (γ ⁻¹' Qᶜ)
      (isOpen_interior.preimage hγ_cont) (hQ.isOpen_compl.preimage hγ_cont)
      hsub ⟨0, h0_mem⟩ ⟨1, h1_mem⟩
    rcases hinter with ⟨t, _, ht_int, ht_compl⟩
    exact ht_compl (interior_subset ht_int)
  rw [not_subset] at hnot_sub
  rcases hnot_sub with ⟨t, ht_Icc, ht_not⟩
  rw [mem_union, not_or, mem_preimage, mem_preimage, mem_compl_iff, not_not] at ht_not
  have ht_fr : γ t ∈ frontier Q := by
    change γ t ∈ closure Q \ interior Q
    rw [hQ.closure_eq]
    exact ⟨ht_not.2, ht_not.1⟩
  have hbdd : BddBelow ((fun y ↦ ‖xStar - y‖) '' frontier Q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact norm_nonneg _
  have hinf_le : sInf ((fun y ↦ ‖xStar - y‖) '' frontier Q) ≤ ‖xStar - γ t‖ :=
    csInf_le hbdd ⟨γ t, ht_fr, rfl⟩
  have hsub_eq : xStar - γ t = t • (xStar - z) := by
    dsimp [γ]
    module
  have hnorm_y : ‖xStar - γ t‖ ≤ δ := by
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg ht_Icc.1]
    have hz_norm : ‖xStar - z‖ ≤ δ := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.mem_closedBall.1 hz_ball
    calc
      t * ‖xStar - z‖ ≤ 1 * ‖xStar - z‖ :=
        mul_le_mul_of_nonneg_right ht_Icc.2 (norm_nonneg _)
      _ = ‖xStar - z‖ := one_mul _
      _ ≤ δ := hz_norm
  linarith

/-- If `xStar ∈ interior Q` and `frontier Q` is nonempty, then `0 < distToFrontier Q xStar`. -/
theorem distToFrontier_pos_of_mem_interior {H : Type*} [NormedAddCommGroup H]
    {Q : Set H} {xStar : H} (hxStar : xStar ∈ interior Q) (hne : (frontier Q).Nonempty) :
    0 < distToFrontier Q xStar := by
  rcases Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hxStar) with ⟨r, hr_pos, hr_sub⟩
  refine hr_pos.trans_le ?_
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  by_contra hlt
  push Not at hlt
  have hy_ball : y ∈ Metric.ball xStar r := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact hlt
  exact hy.2 (hr_sub hy_ball)

/-- If `Q` is closed, `xStar ∈ interior Q`, and `frontier Q` is nonempty, then the closed ball of
radius `distToFrontier Q xStar` centered at `xStar` is contained in `Q`. -/
theorem closedBall_distToFrontier_subset {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : Set H} (hQ : IsClosed Q) {xStar : H} (hxStar : xStar ∈ interior Q)
    (hne : (frontier Q).Nonempty) :
    Metric.closedBall xStar (distToFrontier Q xStar) ⊆ Q := by
  have hδ_pos : 0 < distToFrontier Q xStar := distToFrontier_pos_of_mem_interior hxStar hne
  rw [← closure_ball xStar hδ_pos.ne', hQ.closure_subset_iff]
  intro z hz
  have hdist_lt : dist z xStar < sInf ((fun y ↦ ‖xStar - y‖) '' frontier Q) :=
    Metric.mem_ball.1 hz
  have hsub := closedBall_subset_of_mem_interior_of_lt_sInf_frontier hQ hxStar hdist_lt
  exact hsub (Metric.mem_closedBall.2 le_rfl)

/-- **Gradient norm bound.** If `f` is convex on `Q` with gradient `gf`,
`xStar ∈ Q` minimizes `f` on `Q`, `Metric.closedBall xStar δ ⊆ Q` with `0 ≤ δ`, and `s` is an LMO
response for `gf x` at `x ∈ Q`, then `δ * ‖gf x‖ ≤ -⟪gf x, s - x⟫_ℝ`. -/
theorem neg_inner_lmo_ge_mul_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Set H} {f : H → ℝ} {gf : H → H}
    (hconv : ConvexOn ℝ Q f) (hf : ∀ y ∈ Q, HasGradientAt f (gf y) y)
    {xStar x s : H} {δ : ℝ} (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hδ : 0 ≤ δ) (hball : Metric.closedBall xStar δ ⊆ Q) (hx : x ∈ Q)
    (hs : Optimization.IsLinearMinOracle Q (gf x) s) :
    δ * ‖gf x‖ ≤ -⟪gf x, s - x⟫_ℝ := by
  by_cases hg0 : gf x = 0
  · simp [hg0]
  · have hgnorm : 0 < ‖gf x‖ := norm_pos_iff.2 hg0
    let z := xStar - (δ / ‖gf x‖) • gf x
    have hz_ball : z ∈ Metric.closedBall xStar δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : z - xStar = -((δ / ‖gf x‖) • gf x) := by
        dsimp [z]
        module
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hδ hgnorm.le),
        div_mul_cancel₀ _ hgnorm.ne']
    have hzQ : z ∈ Q := hball hz_ball
    have hlmo : -⟪gf x, z - x⟫_ℝ ≤ -⟪gf x, s - x⟫_ℝ := by
      have hle := hs.inner_le hzQ
      have hsub1 : ⟪gf x, z - x⟫_ℝ = ⟪gf x, z⟫_ℝ - ⟪gf x, x⟫_ℝ := inner_sub_right _ _ _
      have hsub2 : ⟪gf x, s - x⟫_ℝ = ⟪gf x, s⟫_ℝ - ⟪gf x, x⟫_ℝ := inner_sub_right _ _ _
      linarith
    have hgap := (sub_le_neg_inner_of_convexOn hconv hf hx hxStar hs).1
    have hmin_x : 0 ≤ f x - f xStar := sub_nonneg.2 (isMinOn_iff.1 hmin x hx)
    have hdir : -⟪gf x, z - x⟫_ℝ = -⟪gf x, xStar - x⟫_ℝ + δ * ‖gf x‖ := by
      have hsplit : z - x = (xStar - x) - (δ / ‖gf x‖) • gf x := by
        dsimp [z]
        module
      rw [hsplit, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcancel : (δ / ‖gf x‖) * ‖gf x‖ ^ 2 = δ * ‖gf x‖ := by
        field_simp [hgnorm.ne']
      linarith
    linarith

/-- **Bregman scaling parameter.** Under the hypotheses of
`neg_inner_lmo_ge_mul_norm`, if `0 < D`, `0 < D_V`, `0 < ε`, `ε ≤ bregmanDivergence h xStar x`,
`0 < bregmanDivergence h s x ≤ D_V`, and `0 < ‖xStar - x‖ ≤ D`, then `(x, s)` satisfies the
Bregman scaling condition with parameter `(δ / D) * (ε / D_V)`. -/
theorem scaling_condition_of_interior_minimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Set H} {h f : H → ℝ} {gf : H → H}
    (hconv : ConvexOn ℝ Q f) (hf : ∀ y ∈ Q, HasGradientAt f (gf y) y)
    {xStar x s : H} {δ D D_V ε : ℝ} (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hδ : 0 ≤ δ) (hball : Metric.closedBall xStar δ ⊆ Q) (hx : x ∈ Q)
    (hs : Optimization.IsLinearMinOracle Q (gf x) s) (hD : 0 < D) (hDV : 0 < D_V) (hε : 0 < ε)
    (hVxStar : ε ≤ bregmanDivergence h xStar x)
    (hVsx_pos : 0 < bregmanDivergence h s x) (hVsx_le : bregmanDivergence h s x ≤ D_V)
    (hdist : 0 < ‖xStar - x‖ ∧ ‖xStar - x‖ ≤ D) :
    SatisfiesScalingConditionOn h gf xStar ((δ / D) * (ε / D_V)) x s := by
  rw [satisfiesScalingConditionOn_iff]
  have hgnorm := neg_inner_lmo_ge_mul_norm hconv hf hxStar hmin hδ hball hx hs
  have hgap := (sub_le_neg_inner_of_convexOn hconv hf hx hxStar hs).1
  have hmin_x : 0 ≤ f x - f xStar := sub_nonneg.2 (isMinOn_iff.1 hmin x hx)
  have hGstar_nn : 0 ≤ -⟪gf x, xStar - x⟫_ℝ := hmin_x.trans hgap
  have hVxStar_pos : 0 < bregmanDivergence h xStar x := hε.trans_le hVxStar
  have hcs : -⟪gf x, xStar - x⟫_ℝ ≤ ‖gf x‖ * D := by
    calc
      -⟪gf x, xStar - x⟫_ℝ = ⟪gf x, -(xStar - x)⟫_ℝ := by rw [inner_neg_right]
      _ ≤ ‖gf x‖ * ‖-(xStar - x)‖ := real_inner_le_norm _ _
      _ = ‖gf x‖ * ‖xStar - x‖ := by rw [norm_neg]
      _ ≤ ‖gf x‖ * D := mul_le_mul_of_nonneg_left hdist.2 (norm_nonneg _)
  have hGstar_div_D : (-⟪gf x, xStar - x⟫_ℝ) / D ≤ ‖gf x‖ :=
    (div_le_iff₀ hD).2 hcs
  have hstep1 :
      (δ / D_V) * ((-⟪gf x, xStar - x⟫_ℝ) / D) ≤
        (-⟪gf x, s - x⟫_ℝ) / bregmanDivergence h s x := by
    calc
      (δ / D_V) * ((-⟪gf x, xStar - x⟫_ℝ) / D) ≤ (δ / D_V) * ‖gf x‖ :=
        mul_le_mul_of_nonneg_left hGstar_div_D (div_nonneg hδ hDV.le)
      _ = (δ * ‖gf x‖) / D_V := by ring
      _ ≤ (-⟪gf x, s - x⟫_ℝ) / D_V := div_le_div_of_nonneg_right hgnorm hDV.le
      _ ≤ (-⟪gf x, s - x⟫_ℝ) / bregmanDivergence h s x :=
        div_le_div_of_nonneg_left (mul_nonneg hδ (norm_nonneg _) |>.trans hgnorm)
          hVsx_pos hVsx_le
  have hε_ratio : ε / bregmanDivergence h xStar x ≤ 1 :=
    (div_le_one hVxStar_pos).2 hVxStar
  have hrearr :
      ((δ / D) * (ε / D_V)) * ((-⟪gf x, xStar - x⟫_ℝ) / bregmanDivergence h xStar x) =
        (ε / bregmanDivergence h xStar x) * ((δ / D_V) * ((-⟪gf x, xStar - x⟫_ℝ) / D)) := by
    ring
  rw [hrearr]
  calc
    (ε / bregmanDivergence h xStar x) * ((δ / D_V) * ((-⟪gf x, xStar - x⟫_ℝ) / D))
      ≤ 1 * ((δ / D_V) * ((-⟪gf x, xStar - x⟫_ℝ) / D)) :=
        mul_le_mul_of_nonneg_right hε_ratio
          (mul_nonneg (div_nonneg hδ hDV.le) (div_nonneg hGstar_nn hD.le))
    _ = (δ / D_V) * ((-⟪gf x, xStar - x⟫_ℝ) / D) := one_mul _
    _ ≤ (-⟪gf x, s - x⟫_ℝ) / bregmanDivergence h s x := hstep1

/-- Variant of `scaling_condition_of_interior_minimizer` deduced directly from `xStar ∈ interior Q`
with `0 ≤ δ < sInf ((fun y ↦ ‖xStar - y‖) '' frontier Q)` on a closed set `Q`. -/
theorem scaling_condition_of_mem_interior_of_lt_sInf_frontier {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Set H}
    {h f : H → ℝ} {gf : H → H} (hQ : IsClosed Q) (hconv : ConvexOn ℝ Q f)
    (hf : ∀ y ∈ Q, HasGradientAt f (gf y) y) {xStar x s : H} {δ D D_V ε : ℝ}
    (hxStar_int : xStar ∈ interior Q)
    (hmin : IsMinOn f Q xStar) (hδ : 0 ≤ δ)
    (hδ_lt : δ < sInf ((fun y ↦ ‖xStar - y‖) '' frontier Q)) (hx : x ∈ Q)
    (hs : Optimization.IsLinearMinOracle Q (gf x) s) (hD : 0 < D) (hDV : 0 < D_V) (hε : 0 < ε)
    (hVxStar : ε ≤ bregmanDivergence h xStar x)
    (hVsx_pos : 0 < bregmanDivergence h s x) (hVsx_le : bregmanDivergence h s x ≤ D_V)
    (hdist : 0 < ‖xStar - x‖ ∧ ‖xStar - x‖ ≤ D) :
    SatisfiesScalingConditionOn h gf xStar ((δ / D) * (ε / D_V)) x s :=
  scaling_condition_of_interior_minimizer hconv hf (interior_subset hxStar_int) hmin hδ
    (closedBall_subset_of_mem_interior_of_lt_sInf_frontier hQ hxStar_int hδ_lt)
    hx hs hD hDV hε hVxStar hVsx_pos hVsx_le hdist

/-- Exact form of Lemma 4 stated directly in terms of
`distToFrontier Q xStar`, `Metric.diam Q`, and `bregmanDiam h Q`. -/
theorem scaling_condition_of_interior_minimizer_exact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Set H} {h f : H → ℝ} {gf : H → H}
    (hQ : IsClosed Q) (hQ_bdd : Bornology.IsBounded Q)
    (hV_bdd : BddAbove ((fun p : H × H ↦ bregmanDivergence h p.1 p.2) '' (Q ×ˢ Q)))
    (hconv : ConvexOn ℝ Q f) (hf : ∀ y ∈ Q, HasGradientAt f (gf y) y)
    {xStar x s : H} {ε : ℝ} (hxStar : xStar ∈ interior Q) (hne : (frontier Q).Nonempty)
    (hmin : IsMinOn f Q xStar) (hx : x ∈ Q) (hx_ne : x ≠ xStar)
    (hs : Optimization.IsLinearMinOracle Q (gf x) s) (hε : 0 < ε)
    (hVxStar : ε ≤ bregmanDivergence h xStar x)
    (hVsx_pos : 0 < bregmanDivergence h s x) :
    SatisfiesScalingConditionOn h gf xStar
      ((distToFrontier Q xStar / Metric.diam Q) * (ε / bregmanDiam h Q)) x s := by
  have hδ_pos : 0 < distToFrontier Q xStar := distToFrontier_pos_of_mem_interior hxStar hne
  have hball : Metric.closedBall xStar (distToFrontier Q xStar) ⊆ Q :=
    closedBall_distToFrontier_subset hQ hxStar hne
  have hdist_pos : 0 < ‖xStar - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx_ne.symm)
  have hdist_le : ‖xStar - x‖ ≤ Metric.diam Q := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hQ_bdd (interior_subset hxStar) hx
  have hD : 0 < Metric.diam Q := hdist_pos.trans_le hdist_le
  have hVsx_le : bregmanDivergence h s x ≤ bregmanDiam h Q :=
    le_csSup hV_bdd ⟨(s, x), ⟨hs.mem, hx⟩, rfl⟩
  have hDV : 0 < bregmanDiam h Q := hVsx_pos.trans_le hVsx_le
  exact scaling_condition_of_interior_minimizer hconv hf (interior_subset hxStar) hmin
    hδ_pos.le hball hx hs hD hDV hε hVxStar hVsx_pos hVsx_le ⟨hdist_pos, hdist_le⟩

end InteriorScaling

/-! ### Linear contraction factor, Young inequality bound, and convergence theorem -/

section LinearConvergence

/-- Per-iteration linear contraction factor for the doubly adaptive Frank–Wolfe method under
relative strong convexity: `1 / 2` when `α = 1`, and
`1 - min (1 / 2) ((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *`
`((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1)))` otherwise. -/
@[nolint defsWithUnderscore]
def linearContractionFactor (τ μ L LMax γMin : ℝ) (α : ℝ) : ℝ :=
  if α = 1 then 1 / 2
  else
    1 - min (1 / 2)
      ((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
        ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1)))

/-- Definitional unfolding of `linearContractionFactor`. -/
theorem linearContractionFactor_def (τ μ L LMax γMin : ℝ) :
    linearContractionFactor τ μ L LMax γMin = fun α ↦
      if α = 1 then 1 / 2
      else
        1 - min (1 / 2)
          ((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
            ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1))) :=
  (rfl)

/-- Evaluation of `linearContractionFactor` at a full unit step `α = 1`. -/
@[simp, grind =]
theorem linearContractionFactor_of_eq_one {τ μ L LMax γMin α : ℝ} (hα : α = 1) :
    linearContractionFactor τ μ L LMax γMin α = 1 / 2 :=
  ite_eq_left_iff.2 fun h ↦ absurd hα h

/-- Evaluation of `linearContractionFactor` when `α ≠ 1`. -/
@[simp, grind =]
theorem linearContractionFactor_of_ne_one {τ μ L LMax γMin α : ℝ} (hα : α ≠ 1) :
    linearContractionFactor τ μ L LMax γMin α =
      1 - min (1 / 2)
        ((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
          ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1))) :=
  ite_eq_right_iff.2 fun h ↦ absurd h hα

/-- For positive `τ, μ, L, LMax` and `1 < γMin`, `linearContractionFactor` lies strictly in
`(0, 1)`. -/
theorem linearContractionFactor_mem_Ico {τ μ L LMax γMin α : ℝ}
    (hτ : 0 < τ) (hμ : 0 < μ) (hL : 0 < L) (hLMax : 0 < LMax) (hγMin : 1 < γMin) :
    0 < linearContractionFactor τ μ L LMax γMin α ∧
      linearContractionFactor τ μ L LMax γMin α < 1 := by
  by_cases hα : α = 1
  · rw [linearContractionFactor_of_eq_one hα]
    norm_num
  · rw [linearContractionFactor_of_ne_one hα]
    have hγMin_pos : 0 < γMin := by linarith
    have hγMin1 : 0 < γMin - 1 := sub_pos.2 hγMin
    have hbase : 0 < (τ * μ * L) / (2 * LMax) := by positivity
    have hpow1 : 0 < γMin ^ (γMin / (γMin - 1)) := rpow_pos_of_pos hγMin_pos _
    have hpow2 : 0 < ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1)) := rpow_pos_of_pos hbase _
    have hterm :
        0 < (1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
          ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1)) := by
      positivity
    have hmin_pos :
        0 < min (1 / 2)
          ((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
            ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1))) :=
      lt_min (by norm_num) hterm
    have hmin_le :
        min (1 / 2)
          ((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
            ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1))) ≤ 1 / 2 :=
      min_le_left _ _
    exact ⟨by linarith, by linarith⟩

/-- Uniform upper bound
`linearContractionFactor τ μ L LMax γMin α ≤ linearContractionFactor τ μ L LMax γMin 0`
for every step size `α`, since `1 / 2 ≤ linearContractionFactor τ μ L LMax γMin 0`. -/
theorem linearContractionFactor_le_zero_step {τ μ L LMax γMin : ℝ} (α : ℝ) :
    linearContractionFactor τ μ L LMax γMin α ≤
      linearContractionFactor τ μ L LMax γMin 0 := by
  rw [linearContractionFactor_of_ne_one zero_ne_one]
  by_cases hα : α = 1
  · rw [linearContractionFactor_of_eq_one hα]
    have hmin_le :
        min (1 / 2)
          ((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
            ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1))) ≤ 1 / 2 :=
      min_le_left _ _
    linarith
  · rw [linearContractionFactor_of_ne_one hα]

private theorem young_geom_mean_identity {GStar VStar μEff γ : ℝ}
    (hGStar : 0 < GStar) (hVStar : 0 < VStar) (hμEff : 0 < μEff) (hγ : 1 < γ) :
    let c := (γ ^ (γ / (γ - 1)) / (γ - 1)) * μEff ^ (1 / (γ - 1))
    let p₁ := γ * c * μEff * VStar
    let p₂ := (γ / (γ - 1)) * GStar * (GStar / VStar) ^ (1 / (γ - 1))
    p₁ ^ (1 / γ) * p₂ ^ ((γ - 1) / γ) = c * GStar := by
  intro c p₁ p₂
  have hγ_pos : 0 < γ := by linarith
  have hγ1_pos : 0 < γ - 1 := sub_pos.2 hγ
  have hp₁_rw :
      p₁ =
        (γ ^ (1 + γ / (γ - 1)) * (γ - 1) ^ (-1 : ℝ)) *
          (μEff ^ (1 / (γ - 1) + 1) * VStar ^ (1 : ℝ)) := by
    have hγ_mul : γ * γ ^ (γ / (γ - 1)) = γ ^ (1 + γ / (γ - 1)) := by
      conv_lhs => arg 1; rw [← rpow_one γ]
      rw [← rpow_add hγ_pos]
    have hμ_mul : μEff ^ (1 / (γ - 1)) * μEff = μEff ^ (1 / (γ - 1) + 1) := by
      conv_lhs => arg 2; rw [← rpow_one μEff]
      rw [← rpow_add hμEff]
    have hγ1_inv : (γ - 1)⁻¹ = (γ - 1) ^ (-1 : ℝ) := (rpow_neg_one (γ - 1)).symm
    have hV_one : VStar = VStar ^ (1 : ℝ) := (rpow_one VStar).symm
    dsimp [p₁, c]
    calc
      γ * (γ ^ (γ / (γ - 1)) / (γ - 1) * μEff ^ (1 / (γ - 1))) * μEff * VStar
        = ((γ * γ ^ (γ / (γ - 1))) * (γ - 1)⁻¹) * ((μEff ^ (1 / (γ - 1)) * μEff) * VStar) := by
            ring
      _ = (γ ^ (1 + γ / (γ - 1)) * (γ - 1) ^ (-1 : ℝ)) *
            (μEff ^ (1 / (γ - 1) + 1) * VStar ^ (1 : ℝ)) := by
            rw [hγ_mul, hγ1_inv, hμ_mul, ← hV_one]
  have hp₂_rw :
      p₂ =
        (γ ^ (1 : ℝ) * (γ - 1) ^ (-1 : ℝ)) *
          (GStar ^ (1 + 1 / (γ - 1)) * VStar ^ (-(1 / (γ - 1)))) := by
    have hG_mul : GStar * GStar ^ (1 / (γ - 1)) = GStar ^ (1 + 1 / (γ - 1)) := by
      conv_lhs => arg 1; rw [← rpow_one GStar]
      rw [← rpow_add hGStar]
    have hGV_div :
        (GStar / VStar) ^ (1 / (γ - 1)) = GStar ^ (1 / (γ - 1)) * VStar ^ (-(1 / (γ - 1))) := by
      rw [div_rpow hGStar.le hVStar.le, div_eq_mul_inv, ← rpow_neg hVStar.le]
    have hγ_one : γ = γ ^ (1 : ℝ) := (rpow_one γ).symm
    have hγ1_inv : (γ - 1)⁻¹ = (γ - 1) ^ (-1 : ℝ) := (rpow_neg_one (γ - 1)).symm
    dsimp [p₂]
    calc
      γ / (γ - 1) * GStar * (GStar / VStar) ^ (1 / (γ - 1))
        = (γ * (γ - 1)⁻¹) * ((GStar * GStar ^ (1 / (γ - 1))) * VStar ^ (-(1 / (γ - 1)))) := by
            rw [hGV_div]
            ring
      _ = (γ ^ (1 : ℝ) * (γ - 1) ^ (-1 : ℝ)) *
            (GStar ^ (1 + 1 / (γ - 1)) * VStar ^ (-(1 / (γ - 1)))) := by
            rw [← hγ_one, hγ1_inv, hG_mul]
  rw [hp₁_rw, hp₂_rw, mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity),
    ← rpow_mul hγ_pos.le, ← rpow_mul hγ1_pos.le, ← rpow_mul hμEff.le, ← rpow_mul hVStar.le,
    ← rpow_mul hγ_pos.le, ← rpow_mul hγ1_pos.le, ← rpow_mul hGStar.le, ← rpow_mul hVStar.le]
  have hγ_comb :
      γ ^ ((1 + γ / (γ - 1)) * (1 / γ)) * γ ^ (1 * ((γ - 1) / γ)) = γ ^ (γ / (γ - 1)) := by
    rw [← rpow_add hγ_pos]
    congr 1
    field_simp
    ring
  have hγ1_comb :
      (γ - 1) ^ ((-1 : ℝ) * (1 / γ)) * (γ - 1) ^ ((-1 : ℝ) * ((γ - 1) / γ)) = (γ - 1)⁻¹ := by
    rw [← rpow_add hγ1_pos]
    have hexp : (-1 : ℝ) * (1 / γ) + (-1 : ℝ) * ((γ - 1) / γ) = -1 := by
      field_simp
      ring
    rw [hexp, rpow_neg_one]
  have hμ_comb : μEff ^ ((1 / (γ - 1) + 1) * (1 / γ)) = μEff ^ (1 / (γ - 1)) := by
    congr 1
    field_simp
    ring
  have hG_comb : GStar ^ ((1 + 1 / (γ - 1)) * ((γ - 1) / γ)) = GStar := by
    have hexp : (1 + 1 / (γ - 1)) * ((γ - 1) / γ) = 1 := by
      field_simp
      ring
    rw [hexp, rpow_one]
  have hV_comb :
      VStar ^ ((1 : ℝ) * (1 / γ)) * VStar ^ ((-(1 / (γ - 1))) * ((γ - 1) / γ)) = 1 := by
    rw [← rpow_add hVStar]
    have hexp : (1 : ℝ) * (1 / γ) + (-(1 / (γ - 1))) * ((γ - 1) / γ) = 0 := by
      field_simp
      ring
    rw [hexp, rpow_zero]
  dsimp [c]
  calc
    (γ ^ ((1 + γ / (γ - 1)) * (1 / γ)) * (γ - 1) ^ ((-1 : ℝ) * (1 / γ)) *
        (μEff ^ ((1 / (γ - 1) + 1) * (1 / γ)) * VStar ^ ((1 : ℝ) * (1 / γ)))) *
      (γ ^ ((1 : ℝ) * ((γ - 1) / γ)) * (γ - 1) ^ ((-1 : ℝ) * ((γ - 1) / γ)) *
        (GStar ^ ((1 + 1 / (γ - 1)) * ((γ - 1) / γ)) *
          VStar ^ ((-(1 / (γ - 1))) * ((γ - 1) / γ))))
      = (γ ^ ((1 + γ / (γ - 1)) * (1 / γ)) * γ ^ (1 * ((γ - 1) / γ))) *
          ((γ - 1) ^ ((-1 : ℝ) * (1 / γ)) * (γ - 1) ^ ((-1 : ℝ) * ((γ - 1) / γ))) *
          μEff ^ ((1 / (γ - 1) + 1) * (1 / γ)) *
          GStar ^ ((1 + 1 / (γ - 1)) * ((γ - 1) / γ)) *
          (VStar ^ ((1 : ℝ) * (1 / γ)) * VStar ^ ((-(1 / (γ - 1))) * ((γ - 1) / γ))) := by
        ring
    _ = γ ^ (γ / (γ - 1)) * (γ - 1)⁻¹ * μEff ^ (1 / (γ - 1)) * GStar * 1 := by
        rw [hγ_comb, hγ1_comb, hμ_comb, hG_comb, hV_comb]
    _ = γ ^ (γ / (γ - 1)) / (γ - 1) * μEff ^ (1 / (γ - 1)) * GStar := by
        rw [mul_one, ← div_eq_mul_inv]

/-- Weighted Young inequality bridge bounding the scaled optimality gap in terms of the dual gap
and Bregman divergence to `xStar`. -/
theorem young_rpow_progress_bound {GStar VStar μEff γ hk : ℝ}
    (hGStar : 0 < GStar) (hVStar : 0 < VStar) (hμEff : 0 < μEff) (hγ : 1 < γ)
    (hhk : hk ≤ GStar - μEff * VStar) :
    (γ ^ (γ / (γ - 1)) / (γ - 1)) * μEff ^ (1 / (γ - 1)) * hk ≤
      GStar * (GStar / VStar) ^ (1 / (γ - 1)) := by
  have hγ_pos : 0 < γ := by linarith
  have hγ1_pos : 0 < γ - 1 := sub_pos.2 hγ
  set c := (γ ^ (γ / (γ - 1)) / (γ - 1)) * μEff ^ (1 / (γ - 1))
  have hc_pos : 0 < c := by positivity
  set p₁ := γ * c * μEff * VStar
  set p₂ := (γ / (γ - 1)) * GStar * (GStar / VStar) ^ (1 / (γ - 1))
  have hw₁ : 0 ≤ 1 / γ := by positivity
  have hw₂ : 0 ≤ (γ - 1) / γ := by positivity
  have hw : 1 / γ + (γ - 1) / γ = 1 := by
    field_simp
    ring
  have hyoung :=
    Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ (by positivity : 0 ≤ p₁) (by positivity : 0 ≤
      p₂) hw
  have hgeom : p₁ ^ (1 / γ) * p₂ ^ ((γ - 1) / γ) = c * GStar :=
    young_geom_mean_identity hGStar hVStar hμEff hγ
  have harith1 : (1 / γ) * p₁ = c * μEff * VStar := by
    dsimp [p₁]
    field_simp
  have harith2 : ((γ - 1) / γ) * p₂ = GStar * (GStar / VStar) ^ (1 / (γ - 1)) := by
    dsimp [p₂]
    field_simp
  rw [hgeom, harith1, harith2] at hyoung
  calc
    c * hk ≤ c * (GStar - μEff * VStar) := mul_le_mul_of_nonneg_left hhk hc_pos.le
    _ = c * GStar - c * μEff * VStar := by ring
    _ ≤ GStar * (GStar / VStar) ^ (1 / (γ - 1)) := by linarith

/-- One-step linear contraction of the optimality gap `f xNext - f xStar` under relative strong
convexity and the Bregman scaling condition. -/
theorem adaptiveFW_one_step_linear_contract {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Set H} {h f : H → ℝ} {gf : H → H}
    {x xNext s xStar : H} {μ L LStep γ α τ LMax γMin : ℝ}
    (hconv : ConvexOn ℝ Q f) (hf : ∀ y ∈ Q, HasGradientAt f (gf y) y)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hrsc : IsRelativelyStronglyConvexOn Q μ L h f) (hμ : 0 < μ) (hL : 0 < L)
    (hstep : IsAdaptiveFWStepOn Q h f gf x xNext s LStep γ α)
    (hVsx : 0 ≤ bregmanDivergence h s x) (hVxStar : 0 < bregmanDivergence h xStar x)
    (hscale : SatisfiesScalingConditionOn h gf xStar τ x s) (hτ : 0 < τ)
    (hLMax : LStep ≤ LMax) (hγMin_gt : 1 < γMin) (hγMin_le : γMin ≤ γ) :
    f xNext - f xStar ≤ (f x - f xStar) * linearContractionFactor τ μ L LMax γMin α := by
  obtain ⟨hx, hs, hLStep, hγ, hα_eq, _, hdesc⟩ := isAdaptiveFWStepOn_iff.1 hstep
  have hG_nn : 0 ≤ -⟪gf x, s - x⟫_ℝ := neg_inner_sub_nonneg_of_isLinearMinOracle hs hx
  have hgap := sub_le_neg_inner_of_convexOn hconv hf hx hxStar hs
  have hx_ge_xStar : 0 ≤ f x - f xStar := sub_nonneg.2 (isMinOn_iff.1 hmin x hx)
  by_cases hα1 : α = 1
  · rw [linearContractionFactor_of_eq_one hα1]
    by_cases hVsx0 : bregmanDivergence h s x ≤ 0
    · have hVeq : bregmanDivergence h s x = 0 := le_antisymm hVsx0 hVsx
      rw [hα1, hVeq] at hdesc
      simp only [one_mul, mul_zero, add_zero] at hdesc
      have hgap_s : f x - f xStar ≤ -⟪gf x, s - x⟫_ℝ := hgap.1.trans hgap.2
      linarith
    · push Not at hVsx0
      have h2LV : 2 * LStep * bregmanDivergence h s x ≤ -⟪gf x, s - x⟫_ℝ :=
        (adaptiveStepSize_eq_one_iff hLStep hγ.1 hG_nn hVsx0).1 (hα_eq ▸ hα1)
      rw [hα1] at hdesc
      simp only [one_rpow, one_mul] at hdesc
      have hgap_s : f x - f xStar ≤ -⟪gf x, s - x⟫_ℝ := hgap.1.trans hgap.2
      linarith
  · rw [linearContractionFactor_of_ne_one hα1]
    have hLMax_pos : 0 < LMax := hLStep.trans_le hLMax
    have hγMin_pos : 0 < γMin := by linarith
    have hγMin1 : 0 < γMin - 1 := sub_pos.2 hγMin_gt
    have hprog := adaptiveFW_progress_le hstep hVsx hLMax hγMin_gt hγMin_le
    set G := -⟪gf x, s - x⟫_ℝ
    set V := bregmanDivergence h s x
    set GStar := -⟪gf x, xStar - x⟫_ℝ
    set VStar := bregmanDivergence h xStar x
    set m1 := min (1 / 2) ((1 / 2) * (G / (2 * LMax * V)) ^ (1 / (γMin - 1)))
    set m2 :=
      min (1 / 2)
        ((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
          ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1)))
    have hm1_nn : 0 ≤ m1 :=
      le_min (by norm_num)
        (mul_nonneg (by norm_num) (rpow_nonneg (div_nonneg hG_nn (by positivity)) _))
    have hprog_neg : f xNext - f x ≤ -G * m1 := by
      have hneg : ⟪gf x, s - x⟫_ℝ = -G := by simp [G]
      rw [hneg] at hprog
      linarith
    have hm2_gap : m2 * (f x - f xStar) ≤ G * m1 := by
      by_cases hGStar0 : GStar ≤ 0
      · have hhk0 : f x - f xStar = 0 := le_antisymm (hgap.1.trans hGStar0) hx_ge_xStar
        rw [hhk0, mul_zero]
        exact mul_nonneg hG_nn hm1_nn
      · push Not at hGStar0
        have hrsc_x : f x - f xStar ≤ GStar - (μ * L) * VStar := by
          have h1 := (isRelativelyStronglyConvexOn_iff.1 hrsc) xStar hxStar x hx
          have hf' := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf x hx)
          rw [hf'.fderiv, innerSL_apply_apply] at h1
          dsimp [GStar, VStar]
          linarith
        have hyoung :=
          young_rpow_progress_bound hGStar0 hVxStar (mul_pos hμ hL) hγMin_gt hrsc_x
        have hscale_div :
            (τ / (2 * LMax)) * (GStar / VStar) ≤ G / (2 * LMax * V) := by
          have hsc := div_le_div_of_nonneg_right
            (satisfiesScalingConditionOn_iff.1 hscale) (by positivity : 0 ≤ 2 * LMax)
          have hlhs :
              (τ * (GStar / VStar)) / (2 * LMax) = (τ / (2 * LMax)) * (GStar / VStar) := by
            ring
          have hrhs : (G / V) / (2 * LMax) = G / (2 * LMax * V) := by
            rw [div_div, mul_comm V (2 * LMax)]
          rwa [hlhs, hrhs] at hsc
        have hpow_scale :
            (τ / (2 * LMax)) ^ (1 / (γMin - 1)) * (GStar / VStar) ^ (1 / (γMin - 1)) ≤
              (G / (2 * LMax * V)) ^ (1 / (γMin - 1)) := by
          rw [← mul_rpow (by positivity) (by positivity)]
          exact rpow_le_rpow (by positivity) hscale_div (by positivity)
        have hpow_split :
            ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1)) =
              (τ / (2 * LMax)) ^ (1 / (γMin - 1)) * (μ * L) ^ (1 / (γMin - 1)) := by
          have hbase_eq :
              (τ * μ * L) / (2 * LMax) = (τ / (2 * LMax)) * (μ * L) := by
            ring
          rw [hbase_eq, mul_rpow (by positivity) (by positivity)]
        have hbranch2 :
            ((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
                ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1))) * (f x - f xStar) ≤
              G * ((1 / 2) * (G / (2 * LMax * V)) ^ (1 / (γMin - 1))) := by
          calc
            ((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
                  ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1))) * (f x - f xStar)
              = ((1 / 2) * (τ / (2 * LMax)) ^ (1 / (γMin - 1))) *
                  ((γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
                    (μ * L) ^ (1 / (γMin - 1)) * (f x - f xStar)) := by
                  rw [hpow_split]
                  ring
            _ ≤ ((1 / 2) * (τ / (2 * LMax)) ^ (1 / (γMin - 1))) *
                  (GStar * (GStar / VStar) ^ (1 / (γMin - 1))) :=
                mul_le_mul_of_nonneg_left hyoung (by positivity)
            _ = GStar *
                  ((1 / 2) *
                    ((τ / (2 * LMax)) ^ (1 / (γMin - 1)) *
                      (GStar / VStar) ^ (1 / (γMin - 1)))) := by
                ring
            _ ≤ GStar * ((1 / 2) * (G / (2 * LMax * V)) ^ (1 / (γMin - 1))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpow_scale (by norm_num)) hGStar0.le
            _ ≤ G * ((1 / 2) * (G / (2 * LMax * V)) ^ (1 / (γMin - 1))) :=
                mul_le_mul_of_nonneg_right hgap.2 (by positivity)
        have hbranch1 : (1 / 2 : ℝ) * (f x - f xStar) ≤ G * (1 / 2) := by
          have hgap_s : f x - f xStar ≤ G := hgap.1.trans hgap.2
          linarith
        have hmin_prod :
            m2 * (f x - f xStar) =
              min ((1 / 2) * (f x - f xStar))
                (((1 / 2) * (γMin ^ (γMin / (γMin - 1)) / (γMin - 1)) *
                    ((τ * μ * L) / (2 * LMax)) ^ (1 / (γMin - 1))) * (f x - f xStar)) :=
          min_mul_of_nonneg _ _ hx_ge_xStar
        have hmin_rhs :
            G * m1 =
              min (G * (1 / 2)) (G * ((1 / 2) * (G / (2 * LMax * V)) ^ (1 / (γMin - 1)))) :=
          mul_min_of_nonneg _ _ hG_nn
        rw [hmin_prod, hmin_rhs]
        exact min_le_min hbranch1 hbranch2
    calc
      f xNext - f xStar = (f x - f xStar) + (f xNext - f x) := by ring
      _ ≤ (f x - f xStar) + (-G * m1) := add_le_add_right hprog_neg _
      _ ≤ (f x - f xStar) - m2 * (f x - f xStar) := by linarith
      _ = (f x - f xStar) * (1 - m2) := by ring

/-- **Theorem 2.** Under `(μ, L)`-relative strong convexity
(`μ, L > 0`) and the Bregman scaling condition with parameter `τ > 0`, every `k`-step trajectory
of the doubly adaptive Frank–Wolfe method satisfies
`f (x k) - f xStar ≤ (f (x 0) - f xStar) *`
`∏ i ∈ Finset.range k, linearContractionFactor τ μ L LMax γMin (αSeq i)`. -/
theorem adaptiveFW_linear_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Set H} {h f : H → ℝ} {gf : H → H}
    {x s : ℕ → H} {LSeq γSeq αSeq : ℕ → ℝ} {xStar : H} {μ L τ : ℝ} {k : ℕ}
    (hconv : ConvexOn ℝ Q f) (hf : ∀ y ∈ Q, HasGradientAt f (gf y) y)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hrsc : IsRelativelyStronglyConvexOn Q μ L h f) (hμ : 0 < μ) (hL : 0 < L)
    (hVsx : ∀ i < k, 0 ≤ bregmanDivergence h (s i) (x i))
    (hVxStar : ∀ i < k, 0 < bregmanDivergence h xStar (x i))
    (hscale : ∀ i < k, SatisfiesScalingConditionOn h gf xStar τ (x i) (s i))
    (hτ : 0 < τ) (hrun : IsAdaptiveFWRunOn Q h f gf x s LSeq γSeq αSeq) :
    let LMax := (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one LSeq
    let γMin := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γSeq
    f (x k) - f xStar ≤
      (f (x 0) - f xStar) *
        ∏ i ∈ Finset.range k, linearContractionFactor τ μ L LMax γMin (αSeq i) := by
  intro LMax γMin
  have hrun' := isAdaptiveFWRunOn_iff.1 hrun
  have hstep' := fun i ↦ isAdaptiveFWStepOn_iff.1 (hrun' i)
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.zero_lt_succ k)
  have hLMax_pos : 0 < LMax :=
    (hstep' 0).2.2.1.trans_le (Finset.le_sup' LSeq h0_mem)
  have hγMin_gt : 1 < γMin :=
    (Finset.lt_inf'_iff Finset.nonempty_range_add_one).2 fun i _ ↦ (hstep' i).2.2.2.1.1
  have hpref : ∀ m ≤ k,
      f (x m) - f xStar ≤
        (f (x 0) - f xStar) *
          ∏ i ∈ Finset.range m, linearContractionFactor τ μ L LMax γMin (αSeq i) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hmk
      have hlt : m < k := Nat.lt_of_succ_le hmk
      have hm_mem : m ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_lt hlt)
      have hLStep : LSeq m ≤ LMax := Finset.le_sup' LSeq hm_mem
      have hγMin_le : γMin ≤ γSeq m := Finset.inf'_le γSeq hm_mem
      have hstep_c := adaptiveFW_one_step_linear_contract hconv hf hxStar hmin hrsc hμ hL
        (hrun' m) (hVsx m hlt) (hVxStar m hlt) (hscale m hlt) hτ hLStep hγMin_gt hγMin_le
      have hfac_nn : 0 ≤ linearContractionFactor τ μ L LMax γMin (αSeq m) :=
        (linearContractionFactor_mem_Ico hτ hμ hL hLMax_pos hγMin_gt).1.le
      calc
        f (x (m + 1)) - f xStar ≤
            (f (x m) - f xStar) * linearContractionFactor τ μ L LMax γMin (αSeq m) := hstep_c
        _ ≤ ((f (x 0) - f xStar) *
              ∏ i ∈ Finset.range m, linearContractionFactor τ μ L LMax γMin (αSeq i)) *
              linearContractionFactor τ μ L LMax γMin (αSeq m) :=
          mul_le_mul_of_nonneg_right (ih hlt.le) hfac_nn
        _ = (f (x 0) - f xStar) *
              ∏ i ∈ Finset.range (m + 1), linearContractionFactor τ μ L LMax γMin (αSeq i) := by
          rw [Finset.prod_range_succ, mul_assoc]
  exact hpref k le_rfl

/-- Geometric `k`-th power specialization of `adaptiveFW_linear_rate` obtained by bounding each
per-iteration factor `linearContractionFactor τ μ L LMax γMin (αSeq i)` by the worst-case factor
`linearContractionFactor τ μ L LMax γMin 0`. -/
theorem adaptiveFW_linear_rate_pow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Set H} {h f : H → ℝ} {gf : H → H}
    {x s : ℕ → H} {LSeq γSeq αSeq : ℕ → ℝ} {xStar : H} {μ L τ : ℝ} {k : ℕ}
    (hconv : ConvexOn ℝ Q f) (hf : ∀ y ∈ Q, HasGradientAt f (gf y) y)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hrsc : IsRelativelyStronglyConvexOn Q μ L h f) (hμ : 0 < μ) (hL : 0 < L)
    (hVsx : ∀ i < k, 0 ≤ bregmanDivergence h (s i) (x i))
    (hVxStar : ∀ i < k, 0 < bregmanDivergence h xStar (x i))
    (hscale : ∀ i < k, SatisfiesScalingConditionOn h gf xStar τ (x i) (s i))
    (hτ : 0 < τ) (hrun : IsAdaptiveFWRunOn Q h f gf x s LSeq γSeq αSeq) :
    let LMax := (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one LSeq
    let γMin := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γSeq
    f (x k) - f xStar ≤
      (f (x 0) - f xStar) * (linearContractionFactor τ μ L LMax γMin 0) ^ k := by
  intro LMax γMin
  have hstep' := fun i ↦ isAdaptiveFWStepOn_iff.1 (isAdaptiveFWRunOn_iff.1 hrun i)
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.zero_lt_succ k)
  have hLMax_pos : 0 < LMax :=
    (hstep' 0).2.2.1.trans_le (Finset.le_sup' LSeq h0_mem)
  have hγMin_gt : 1 < γMin :=
    (Finset.lt_inf'_iff Finset.nonempty_range_add_one).2 fun i _ ↦ (hstep' i).2.2.2.1.1
  have hrate := adaptiveFW_linear_rate hconv hf hxStar hmin hrsc hμ hL
    hVsx hVxStar hscale hτ hrun
  have hgap0 : 0 ≤ f (x 0) - f xStar := sub_nonneg.2 (isMinOn_iff.1 hmin (x 0) (hstep' 0).1)
  have hfac0_nn : 0 ≤ linearContractionFactor τ μ L LMax γMin 0 :=
    (linearContractionFactor_mem_Ico hτ hμ hL hLMax_pos hγMin_gt).1.le
  have hprod_le : ∀ m : ℕ,
      (∏ i ∈ Finset.range m, linearContractionFactor τ μ L LMax γMin (αSeq i)) ≤
        (linearContractionFactor τ μ L LMax γMin 0) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (linearContractionFactor_le_zero_step (αSeq m))
        (linearContractionFactor_mem_Ico hτ hμ hL hLMax_pos hγMin_gt).1.le
        (pow_nonneg hfac0_nn _)
  exact hrate.trans (mul_le_mul_of_nonneg_left (hprod_le k) hgap0)

/-- **Corollary 1.** Combining
`scaling_condition_of_interior_minimizer` and `adaptiveFW_linear_rate`, when
`Metric.closedBall xStar δ ⊆ Q` (`0 < δ`), `ε ≤ bregmanDivergence h xStar (x i)` (`0 < ε`),
`0 < bregmanDivergence h (s i) (x i) ≤ D_V`, and `0 < ‖xStar - x i‖ ≤ D` for all `i < k`, the
doubly adaptive Frank–Wolfe method contracts linearly with parameter `τ = (δ / D) * (ε / D_V)`. -/
theorem adaptiveFW_linear_rate_interior {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Set H} {h f : H → ℝ} {gf : H → H}
    {x s : ℕ → H} {LSeq γSeq αSeq : ℕ → ℝ} {xStar : H} {μ L δ D D_V ε : ℝ} {k : ℕ}
    (hconv : ConvexOn ℝ Q f) (hf : ∀ y ∈ Q, HasGradientAt f (gf y) y)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hrsc : IsRelativelyStronglyConvexOn Q μ L h f) (hμ : 0 < μ) (hL : 0 < L)
    (hδ : 0 < δ) (hball : Metric.closedBall xStar δ ⊆ Q)
    (hD : 0 < D) (hDV : 0 < D_V) (hε : 0 < ε)
    (hVxStar : ∀ i < k, ε ≤ bregmanDivergence h xStar (x i))
    (hVsx_pos : ∀ i < k, 0 < bregmanDivergence h (s i) (x i))
    (hVsx_le : ∀ i < k, bregmanDivergence h (s i) (x i) ≤ D_V)
    (hdist_pos : ∀ i < k, 0 < ‖xStar - x i‖)
    (hdist_le : ∀ i < k, ‖xStar - x i‖ ≤ D)
    (hrun : IsAdaptiveFWRunOn Q h f gf x s LSeq γSeq αSeq) :
    let LMax := (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one LSeq
    let γMin := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γSeq
    f (x k) - f xStar ≤
      (f (x 0) - f xStar) *
        ∏ i ∈ Finset.range k,
          linearContractionFactor ((δ / D) * (ε / D_V)) μ L LMax γMin (αSeq i) := by
  have hstep' := fun i ↦ isAdaptiveFWStepOn_iff.1 (isAdaptiveFWRunOn_iff.1 hrun i)
  have hτ : 0 < (δ / D) * (ε / D_V) := by positivity
  have hscale :
      ∀ i < k, SatisfiesScalingConditionOn h gf xStar ((δ / D) * (ε / D_V)) (x i) (s i) :=
    fun i hi ↦ scaling_condition_of_interior_minimizer hconv hf hxStar hmin hδ.le hball
      (hstep' i).1 (hstep' i).2.1 hD hDV hε (hVxStar i hi) (hVsx_pos i hi) (hVsx_le i hi)
      ⟨hdist_pos i hi, hdist_le i hi⟩
  exact adaptiveFW_linear_rate hconv hf hxStar hmin hrsc hμ hL
    (fun i hi ↦ (hVsx_pos i hi).le) (fun i hi ↦ hε.trans_le (hVxStar i hi)) hscale hτ hrun

/-- Exact interior-minimizer specialization of Corollary 1 stated directly in terms of
`distToFrontier Q xStar`,
`Metric.diam Q`, and `bregmanDiam h Q`. -/
theorem adaptiveFW_linear_rate_interior_exact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : Set H} {h f : H → ℝ} {gf : H → H}
    {x s : ℕ → H} {LSeq γSeq αSeq : ℕ → ℝ} {xStar : H} {μ L ε : ℝ} {k : ℕ}
    (hQ : IsClosed Q) (hQ_bdd : Bornology.IsBounded Q)
    (hV_bdd : BddAbove ((fun p : H × H ↦ bregmanDivergence h p.1 p.2) '' (Q ×ˢ Q)))
    (hconv : ConvexOn ℝ Q f) (hf : ∀ y ∈ Q, HasGradientAt f (gf y) y)
    (hxStar : xStar ∈ interior Q) (hne : (frontier Q).Nonempty)
    (hmin : IsMinOn f Q xStar)
    (hrsc : IsRelativelyStronglyConvexOn Q μ L h f) (hμ : 0 < μ) (hL : 0 < L)
    (hε : 0 < ε)
    (hVxStar : ∀ i < k, ε ≤ bregmanDivergence h xStar (x i))
    (hVsx_pos : ∀ i < k, 0 < bregmanDivergence h (s i) (x i))
    (hx_ne : ∀ i < k, x i ≠ xStar)
    (hrun : IsAdaptiveFWRunOn Q h f gf x s LSeq γSeq αSeq) :
    let LMax := (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one LSeq
    let γMin := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one γSeq
    let τ := (distToFrontier Q xStar / Metric.diam Q) * (ε / bregmanDiam h Q)
    f (x k) - f xStar ≤
      (f (x 0) - f xStar) *
        ∏ i ∈ Finset.range k, linearContractionFactor τ μ L LMax γMin (αSeq i) := by
  intro LMax γMin τ
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hstep' := fun i ↦ isAdaptiveFWStepOn_iff.1 (isAdaptiveFWRunOn_iff.1 hrun i)
    have hδ_pos : 0 < distToFrontier Q xStar := distToFrontier_pos_of_mem_interior hxStar hne
    have hball : Metric.closedBall xStar (distToFrontier Q xStar) ⊆ Q :=
      closedBall_distToFrontier_subset hQ hxStar hne
    have hdist_pos : ∀ i < k, 0 < ‖xStar - x i‖ := fun i hi ↦
      norm_pos_iff.2 (sub_ne_zero.2 (hx_ne i hi).symm)
    have hdist_le : ∀ i < k, ‖xStar - x i‖ ≤ Metric.diam Q := fun i hi ↦ by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hQ_bdd (interior_subset hxStar) (hstep' i).1
    have hD : 0 < Metric.diam Q := (hdist_pos 0 hk_pos).trans_le (hdist_le 0 hk_pos)
    have hVsx_le : ∀ i < k, bregmanDivergence h (s i) (x i) ≤ bregmanDiam h Q := fun i hi ↦
      le_csSup hV_bdd ⟨(s i, x i), ⟨(hstep' i).2.1.mem, (hstep' i).1⟩, rfl⟩
    have hDV : 0 < bregmanDiam h Q := (hVsx_pos 0 hk_pos).trans_le (hVsx_le 0 hk_pos)
    exact adaptiveFW_linear_rate_interior hconv hf (interior_subset hxStar) hmin hrsc hμ hL
      hδ_pos hball hD hDV hε hVxStar hVsx_pos hVsx_le hdist_pos hdist_le hrun

end LinearConvergence

/-! ### Counterexamples to unclipped contraction expressions -/

section Counterexample

/-- Explicit rational witness (`τ = 10`, `γ = 3 / 2`, `μ = 2`, `L = 1`) showing that the unclipped
contraction expression
`1 - (γ ^ (γ / (γ - 1)) / (γ + 1)) * ((τ * μ) / (2 * L)) ^ (1 / (γ - 1))` from Theorem 2
(`FW_rs_distributed_and_full_adaptive_long_version.tex:474-482`)
evaluates to `-134 < 0` on valid parameters. -/
theorem counterexample_unclipped_linear_factor :
    ∃ τ γ μ L : ℝ,
      0 < τ ∧
      γ ∈ Ioc (1 : ℝ) 2 ∧
      0 < μ ∧
      0 < L ∧
      1 - (γ ^ (γ / (γ - 1)) / (γ + 1)) * ((τ * μ) / (2 * L)) ^ (1 / (γ - 1)) < 0 := by
  refine ⟨10, 3 / 2, 2, 1, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  have h1 : (3 / 2 : ℝ) ^ ((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1)) = (3 / 2 : ℝ) ^ (3 : ℕ) := by
    have hexp : (3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1) = (3 : ℝ) := by norm_num
    rw [hexp, Real.rpow_ofNat]
  have h2 : ((10 * 2 : ℝ) / (2 * 1)) ^ (1 / ((3 / 2 : ℝ) - 1)) = (10 : ℝ) ^ (2 : ℕ) := by
    have hbase : (10 * 2 : ℝ) / (2 * 1) = 10 := by norm_num
    have hexp : (1 : ℝ) / ((3 / 2 : ℝ) - 1) = (2 : ℝ) := by norm_num
    rw [hbase, hexp, Real.rpow_two]
  rw [h1, h2]
  norm_num

private theorem norm_euclidean_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private theorem norm_euclidean_single_zero (a : ℝ) :
    ‖(EuclideanSpace.single 0 a : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [norm_euclidean_fin1]
  simp [EuclideanSpace.single]

private theorem hasGradientAt_scaled_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) (x : H) :
    HasGradientAt (fun z : H ↦ c * ‖z‖ ^ 2) ((2 * c) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_tendsto]
  have hfun :
      (fun y : H ↦
        ‖y - x‖⁻¹ * ‖c * ‖y‖ ^ 2 - c * ‖x‖ ^ 2 - innerSL ℝ ((2 * c) • x) (y - x)‖) =
        fun y : H ↦ |c| * ‖y - x‖ := by
    ext y
    have hrem : c * ‖y‖ ^ 2 - c * ‖x‖ ^ 2 - innerSL ℝ ((2 * c) • x) (y - x) =
        c * ‖y - x‖ ^ 2 := by
      simp only [innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
      ring
    rw [hrem, norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_of_nonneg (norm_nonneg _), sq]
    by_cases hyx : ‖y - x‖ = 0
    · simp [hyx]
    · field_simp [hyx]
  rw [hfun]
  have hcont : Continuous (fun y : H ↦ |c| * ‖y - x‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  simpa using hcont.tendsto x

private theorem bregmanDivergence_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x y : H) :
    bregmanDivergence (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  have hh := hasGradientAt_scaled_norm_sq (1 / 2 : ℝ) y
  have h21 : (2 * (1 / 2 : ℝ)) • y = y := by simp
  rw [h21] at hh
  rw [bregmanDivergence_def, (hasGradientAt_iff_hasFDerivAt_innerSL.mp hh).fderiv,
    innerSL_apply_apply]
  have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪y, x - y⟫_ℝ - ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  linarith

private theorem isLinearMinOracle_unitBall_one_pos {v : EuclideanSpace ℝ (Fin 1)} (hv : 0 < v 0) :
    Optimization.IsLinearMinOracle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) v
      (EuclideanSpace.single 0 (-1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_euclidean_single_zero]
    norm_num
  · intro y hy
    have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hy0_abs : |y 0| ≤ 1 := by
      rwa [← norm_euclidean_fin1]
    have hy0_ge : -1 ≤ y 0 := (abs_le.1 hy0_abs).1
    have hinner_y : ⟪v, y⟫_ℝ = v 0 * y 0 := by
      rw [PiLp.inner_apply]
      simp [mul_comm]
    rw [EuclideanSpace.inner_single_right, hinner_y]
    simp only [RCLike.conj_to_real]
    nlinarith

private theorem isLinearMinOracle_unitBall_zero :
    Optimization.IsLinearMinOracle (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) 0 0 :=
  ⟨Metric.mem_closedBall_self zero_le_one, fun _ _ ↦ by simp⟩

private theorem distToFrontier_unitBall_zero :
    distToFrontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) 0 = 1 := by
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he1_fr : e1 ∈ frontier Q := by
    change e1 ∈ closure Q \ interior Q
    rw [Metric.isClosed_closedBall.closure_eq]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_euclidean_single_zero]
      norm_num
    · intro hint
      rcases Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hint) with ⟨r, hr_pos, hr_sub⟩
      let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 + r / 2)
      have hz_ball : z ∈ Metric.ball e1 r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - e1 = EuclideanSpace.single 0 (r / 2) := by
          ext i
          fin_cases i
          simp [z, e1, EuclideanSpace.single]
        rw [hsub, norm_euclidean_single_zero, abs_of_nonneg (by positivity)]
        linarith
      have hzQ : z ∈ Q := interior_subset (hr_sub hz_ball)
      rw [Metric.mem_closedBall, dist_zero_right, norm_euclidean_single_zero,
        abs_of_nonneg (by positivity)] at hzQ
      linarith
  have hbdd : BddBelow ((fun y ↦ ‖(0 : EuclideanSpace ℝ (Fin 1)) - y‖) '' frontier Q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact norm_nonneg _
  apply le_antisymm
  · calc
      distToFrontier Q 0 ≤ ‖(0 : EuclideanSpace ℝ (Fin 1)) - e1‖ :=
        csInf_le hbdd ⟨e1, he1_fr, rfl⟩
      _ = 1 := by
        rw [zero_sub, norm_neg, norm_euclidean_single_zero]
        norm_num
  · refine le_csInf ⟨‖(0 : EuclideanSpace ℝ (Fin 1)) - e1‖, e1, he1_fr, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy_cl : y ∈ Q := by
      have hmem : y ∈ closure Q := hy.1
      rwa [Metric.isClosed_closedBall.closure_eq] at hmem
    have hy_not_int : y ∉ interior Q := hy.2
    have hy_not_ball : y ∉ Metric.ball 0 1 := fun hb ↦
      hy_not_int ((Metric.isOpen_ball.subset_interior_iff.2 Metric.ball_subset_closedBall) hb)
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hy_not_ball
    simpa [zero_sub, norm_neg] using hy_not_ball

private theorem bregmanDiam_half_norm_sq_unitBall :
    bregmanDiam (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let ePos : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let eNeg : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 : ℝ)
  have hePos : ePos ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_euclidean_single_zero]
    norm_num
  have heNeg : eNeg ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_euclidean_single_zero]
    norm_num
  have hbdd : BddAbove ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      bregmanDivergence h p.1 p.2) '' (Q ×ˢ Q)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    dsimp only [h]
    rw [bregmanDivergence_half_norm_sq]
    have hp1 : ‖p.1‖ ≤ 1 := by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hp.1
    have hp2 : ‖p.2‖ ≤ 1 := by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hp.2
    have hdiff : ‖p.1 - p.2‖ ≤ 2 := by
      calc
        ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hp1 hp2
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (p.1 - p.2)]
  apply le_antisymm
  · refine csSup_le ⟨bregmanDivergence h ePos eNeg, (ePos, eNeg), ⟨hePos, heNeg⟩, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    dsimp only [h]
    rw [bregmanDivergence_half_norm_sq]
    have hp1 : ‖p.1‖ ≤ 1 := by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hp.1
    have hp2 : ‖p.2‖ ≤ 1 := by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hp.2
    have hdiff : ‖p.1 - p.2‖ ≤ 2 := by
      calc
        ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hp1 hp2
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (p.1 - p.2)]
  · have hpair : bregmanDivergence h ePos eNeg = 2 := by
      dsimp only [h]
      rw [bregmanDivergence_half_norm_sq]
      have hdiff : ePos - eNeg = EuclideanSpace.single 0 (2 : ℝ) := by
        ext i
        fin_cases i
        simp [ePos, eNeg, EuclideanSpace.single]
        norm_num
      rw [hdiff, norm_euclidean_single_zero]
      norm_num
    calc
      (2 : ℝ) = bregmanDivergence h ePos eNeg := hpair.symm
      _ ≤ bregmanDiam h Q := le_csSup hbdd ⟨(ePos, eNeg), ⟨hePos, heNeg⟩, rfl⟩

/-- Full real-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` (`Q = Metric.closedBall 0 1`,
`f x = (1 / 1000) * ‖x‖ ^ 2`, `h x = (1 / 2) * ‖x‖ ^ 2`, `xStar = 0`,
`x 0 = EuclideanSpace.single 0 (1 / 2)`): every hypothesis of Theorem 2
(`FW_rs_distributed_and_full_adaptive_long_version.tex:474-482`) and
Corollary 1 (`FW_rs_distributed_and_full_adaptive_long_version.tex:542-550`) holds with `α 0 < 1`,
`0 < f (x 0) - f xStar`, `0 ≤ f (x 1) - f xStar`, `LMax = 1 / 500`, `γMin = 2`, and `τ = 1 / 32`,
whereas both the Theorem 2 display `φ₁ = -113 / 12` and the Corollary 1 display `φ₁Cor = -101 / 24`
are strictly negative and violate the claimed contraction inequalities at `k = 1`. -/
theorem counterexample_literal_strong_conv_theorem :
    let Q : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 1000 : ℝ) * ‖x‖ ^ 2
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    ∃ (gf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x s : ℕ → EuclideanSpace ℝ (Fin 1)) (LSeq γSeq αSeq : ℕ → ℝ) (μ L ε : ℝ),
      Convex ℝ Q ∧
      IsCompact Q ∧
      IsClosed Q ∧
      Bornology.IsBounded Q ∧
      BddAbove ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        bregmanDivergence h p.1 p.2) '' (Q ×ˢ Q)) ∧
      ConvexOn ℝ Q f ∧
      ConvexOn ℝ Q h ∧
      (∀ y ∈ Q, HasGradientAt f (gf y) y) ∧
      xStar ∈ interior Q ∧
      x 0 ∈ interior Q ∧
      (frontier Q).Nonempty ∧
      IsMinOn f Q xStar ∧
      Optimization.IsRelativelySmoothOn Q L h f ∧
      HasTriangleScalingOn Q 2 h ∧
      IsRelativelyStronglyConvexOn Q μ L h f ∧
      0 < μ ∧
      0 < L ∧
      0 < ε ∧
      x 0 = EuclideanSpace.single 0 (1 / 2 : ℝ) ∧
      ε ≤ bregmanDivergence h xStar (x 0) ∧
      0 < bregmanDivergence h (s 0) (x 0) ∧
      x 0 ≠ xStar ∧
      LSeq 0 = 1 / 500 ∧
      (∀ k : ℕ, LSeq (k + 1) = LSeq k / 2) ∧
      IsAdaptiveFWRunOn Q h f gf x s LSeq γSeq αSeq ∧
      αSeq 0 < 1 ∧
      0 < f (x 0) - f xStar ∧
      0 ≤ f (x 1) - f xStar ∧
      let LMax := (Finset.range 2).sup' Finset.nonempty_range_add_one LSeq
      let γMin := (Finset.range 2).inf' Finset.nonempty_range_add_one γSeq
      let τ := (distToFrontier Q xStar / Metric.diam Q) * (ε / bregmanDiam h Q)
      let φ₁ :=
        1 - (γMin ^ (γMin / (γMin - 1)) / (γMin + 1)) *
          ((τ * μ) / (2 * LMax)) ^ (1 / (γMin - 1))
      let φ₁Cor :=
        1 - (γMin ^ (γMin / (γMin - 1)) / (γMin + 1)) *
          ((distToFrontier Q xStar / (2 * Metric.diam Q)) *
            (ε / bregmanDiam h Q) * (μ / (2 * LMax))) ^ (1 / (γMin - 1))
      SatisfiesScalingConditionOn h gf xStar τ (x 0) (s 0) ∧
      φ₁ < 0 ∧
      φ₁Cor < 0 ∧
      ¬ (f (x 1) - f xStar ≤ (f (x 0) - f xStar) * φ₁) ∧
      ¬ (f (x 1) - f xStar ≤ (f (x 0) - f xStar) * φ₁Cor) := by
  intro Q f h xStar
  let gf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun y ↦ (1 / 500 : ℝ) • y
  let x : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun n ↦ if n = 0 then EuclideanSpace.single 0 (1 / 2 : ℝ) else 0
  let s : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun n ↦ if n = 0 then EuclideanSpace.single 0 (-1 : ℝ) else 0
  let LSeq : ℕ → ℝ := fun k ↦ (1 / 500 : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
  let γSeq : ℕ → ℝ := fun _ ↦ 2
  let αSeq : ℕ → ℝ := fun n ↦ if n = 0 then 1 / 3 else 1
  refine ⟨gf, x, s, LSeq, γSeq, αSeq, 1, 1 / 500, 1 / 8, ?_⟩
  have hL0 : LSeq 0 = 1 / 500 := by simp [LSeq]
  have hL_halve : ∀ k : ℕ, LSeq (k + 1) = LSeq k / 2 := by
    intro k
    dsimp [LSeq]
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
    ring
  have hf_grad : ∀ y : EuclideanSpace ℝ (Fin 1), HasGradientAt f (gf y) y := by
    intro y
    have hg := hasGradientAt_scaled_norm_sq (1 / 1000 : ℝ) y
    have hcoeff : (2 * (1 / 1000 : ℝ)) • y = gf y := by
      dsimp [gf]
      norm_num
    rwa [hcoeff] at hg
  have hquad_id : ∀ y z : EuclideanSpace ℝ (Fin 1),
      f y = f z + ⟪gf z, y - z⟫_ℝ + (1 / 500 : ℝ) * bregmanDivergence h y z := by
    intro y z
    dsimp only [h]
    rw [bregmanDivergence_half_norm_sq]
    have hnorm : ‖y - z‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪z, y - z⟫_ℝ - ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
      ring
    dsimp [f, gf]
    rw [inner_smul_left, RCLike.conj_to_real, hnorm]
    ring
  have hconv : ConvexOn ℝ Q f := by
    refine ⟨convex_closedBall 0 1, ?_⟩
    intro y _ z _ a b ha hb hab
    have hy_eq := hquad_id z y
    have hnorm_nn : 0 ≤ ‖z - y‖ ^ 2 := sq_nonneg _
    have hpoint : (a • y + b • z) - y = b • (z - y) := by
      calc
        (a • y + b • z) - y = (a • y + b • z) - (a + b) • y := by rw [hab, one_smul]
        _ = b • (z - y) := by module
    have hdiff_comb : ‖(a • y + b • z) - y‖ = b * ‖z - y‖ := by
      rw [hpoint, norm_smul, Real.norm_of_nonneg hb]
    have hcomb_eq := hquad_id (a • y + b • z) y
    rw [hpoint, inner_smul_right] at hcomb_eq
    dsimp only [h] at hcomb_eq
    rw [bregmanDivergence_half_norm_sq, hdiff_comb] at hcomb_eq
    have hsq_le : (b * ‖z - y‖) ^ 2 ≤ b * ‖z - y‖ ^ 2 := by
      have hb_le : b ≤ 1 := by linarith
      calc
        (b * ‖z - y‖) ^ 2 = b * (b * ‖z - y‖ ^ 2) := by ring
        _ ≤ b * (1 * ‖z - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb_le hnorm_nn) hb
        _ = b * ‖z - y‖ ^ 2 := by ring
    have ha_eq : a * f y + b * f z = f y + b * (f z - f y) := by
      calc
        a * f y + b * f z = (a + b) * f y + b * (f z - f y) := by ring
        _ = f y + b * (f z - f y) := by rw [hab, one_mul]
    rw [smul_eq_mul, smul_eq_mul, ha_eq]
    have hstep : f (a • y + b • z) ≤
      f y + b * (⟪gf y, z - y⟫_ℝ + (1 / 500 : ℝ) * ((1 / 2 : ℝ) * ‖z - y‖ ^ 2)) := by
      nlinarith
    have hfz_sub : f z - f y = ⟪gf y, z - y⟫_ℝ + (1 / 500 : ℝ) * ((1 / 2 : ℝ) * ‖z - y‖ ^ 2) := by
      dsimp only [h] at hy_eq
      rw [hy_eq, bregmanDivergence_half_norm_sq]
      ring
    rw [hfz_sub]
    exact hstep
  have hh_conv : ConvexOn ℝ Q h := by
    have hh_eq : (fun y ↦ (500 : ℝ) • f y) = h := by
      funext y
      dsimp [f, h]
      ring
    exact hh_eq ▸ hconv.smul (by norm_num)
  have hV_bdd : BddAbove ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      bregmanDivergence h p.1 p.2) '' (Q ×ˢ Q)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    dsimp only [h]
    rw [bregmanDivergence_half_norm_sq]
    have hp1 : ‖p.1‖ ≤ 1 := by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hp.1
    have hp2 : ‖p.2‖ ≤ 1 := by simpa [Q, Metric.mem_closedBall, dist_zero_right] using hp.2
    have hdiff : ‖p.1 - p.2‖ ≤ 2 := by
      calc
        ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hp1 hp2
        _ = 2 := by norm_num
    nlinarith [norm_nonneg (p.1 - p.2)]
  have hx0_norm : ‖x 0‖ = 1 / 2 := by
    simp [x]
  have hs0_sub_x0 : s 0 - x 0 = EuclideanSpace.single 0 (-3 / 2 : ℝ) := by
    ext i
    fin_cases i
    simp [s, x, EuclideanSpace.single]
    norm_num
  have hG0 : -⟪gf (x 0), s 0 - x 0⟫_ℝ = 3 / 2000 := by
    rw [hs0_sub_x0]
    dsimp [gf, x]
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]
    norm_num
  have hV0 : bregmanDivergence h (s 0) (x 0) = 9 / 8 := by
    dsimp only [h]
    rw [bregmanDivergence_half_norm_sq, hs0_sub_x0, norm_euclidean_single_zero]
    norm_num
  have hGStar0 : -⟪gf (x 0), xStar - x 0⟫_ℝ = 1 / 2000 := by
    have hxStar_sub : xStar - x 0 = EuclideanSpace.single 0 (-1 / 2 : ℝ) := by
      ext i
      fin_cases i
      simp [xStar, x, EuclideanSpace.single]
      norm_num
    rw [hxStar_sub]
    dsimp [gf, x]
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single]
    norm_num
  have hVStar0 : bregmanDivergence h xStar (x 0) = 1 / 8 := by
    dsimp only [h]
    rw [bregmanDivergence_half_norm_sq]
    have hxStar_sub : xStar - x 0 = EuclideanSpace.single 0 (-1 / 2 : ℝ) := by
      ext i
      fin_cases i
      simp [xStar, x, EuclideanSpace.single]
      norm_num
    rw [hxStar_sub, norm_euclidean_single_zero]
    norm_num
  have hrun : IsAdaptiveFWRunOn Q h f gf x s LSeq γSeq αSeq := by
    rw [isAdaptiveFWRunOn_iff]
    intro k
    rw [isAdaptiveFWStepOn_iff]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · refine ⟨?_, ?_, by rw [hL0]; norm_num, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, hx0_norm]
        norm_num
      · have hgf0_pos : 0 < (gf (x 0)) 0 := by
          simp [gf, x, EuclideanSpace.single]
        exact isLinearMinOracle_unitBall_one_pos hgf0_pos
      · rw [hL0]
        dsimp [αSeq, γSeq]
        rw [hG0, hV0, adaptiveStepSize_of_pos (by norm_num)]
        have hratio : ((3 / 2000 : ℝ) / (2 * (1 / 500) * (9 / 8))) ^ (1 / ((2 : ℝ) - 1)) =
          1 / 3 := by
          norm_num
        rw [hratio]
        norm_num
      · ext i
        fin_cases i
        simp [x, s, αSeq, EuclideanSpace.single]
        norm_num
      · have hx1_eq : x 1 = 0 := by simp [x]
        have hfx0 : f (x 0) = 1 / 4000 := by
          dsimp [f]
          rw [hx0_norm]
          norm_num
        have hfx1 : f (x 1) = 0 := by simp [f, hx1_eq]
        have hinner0 : ⟪gf (x 0), s 0 - x 0⟫_ℝ = -(3 / 2000 : ℝ) := by linarith
        rw [hfx1, hfx0, hinner0, hV0, hL0]
        dsimp [αSeq, γSeq]
        norm_num
    · have hk0 : k ≠ 0 := hk_pos.ne'
      have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hxk : x k = 0 := ite_eq_right fun h0 ↦ absurd h0 hk0
      have hxk1 : x (k + 1) = 0 := ite_eq_right fun h0 ↦ absurd h0 hk1
      have hsk : s k = 0 := ite_eq_right fun h0 ↦ absurd h0 hk0
      have hαk : αSeq k = 1 := ite_eq_right fun h0 ↦ absurd h0 hk0
      rw [hxk, hxk1, hsk, hαk]
      refine ⟨Metric.mem_closedBall_self zero_le_one, ?_, by dsimp [LSeq]; positivity,
        ⟨by norm_num, by norm_num⟩, ?_, by simp, ?_⟩
      · have hgf0 : gf 0 = 0 := by simp [gf]
        rw [hgf0]
        exact isLinearMinOracle_unitBall_zero
      · dsimp only [h]
        rw [bregmanDivergence_half_norm_sq]
        simp [adaptiveStepSize_of_nonpos]
      · dsimp only [f, h]
        rw [bregmanDivergence_half_norm_sq]
        simp
  have hdiam : Metric.diam Q = 2 := by
    simpa [Q] using Metric.diam_closedBall_eq (0 : EuclideanSpace ℝ (Fin 1)) zero_le_one
  refine ⟨convex_closedBall 0 1, isCompact_closedBall 0 1, Metric.isClosed_closedBall,
    Metric.isBounded_closedBall, hV_bdd, hconv, hh_conv, fun y _ ↦ hf_grad y, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, by norm_num, by norm_num, by norm_num, rfl, by rw [hVStar0], by rw [hV0]; norm_num,
    ?_, hL0, hL_halve, hrun, ?_, ?_, ?_, ?_⟩
  · exact (Metric.isOpen_ball.subset_interior_iff.2 Metric.ball_subset_closedBall)
      (Metric.mem_ball_self zero_lt_one)
  · exact (Metric.isOpen_ball.subset_interior_iff.2 Metric.ball_subset_closedBall)
      (by rw [Metric.mem_ball, dist_zero_right, hx0_norm]; norm_num)
  · refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    change EuclideanSpace.single 0 (1 : ℝ) ∈ closure Q \ interior Q
    rw [Metric.isClosed_closedBall.closure_eq]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_euclidean_single_zero]
      norm_num
    · intro hint
      rcases Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hint) with ⟨r, hr_pos, hr_sub⟩
      let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 + r / 2)
      have hz_ball : z ∈ Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - EuclideanSpace.single 0 (1 : ℝ) = EuclideanSpace.single 0 (r / 2) := by
          ext i
          fin_cases i
          simp [z, EuclideanSpace.single]
        rw [hsub, norm_euclidean_single_zero, abs_of_nonneg (by positivity)]
        linarith
      have hzQ : z ∈ Q := interior_subset (hr_sub hz_ball)
      rw [Metric.mem_closedBall, dist_zero_right, norm_euclidean_single_zero,
        abs_of_nonneg (by positivity)] at hzQ
      linarith
  · intro y _
    dsimp [f, xStar]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · rw [Optimization.isRelativelySmoothOn_iff]
    intro y hy z hz
    have hf' := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_grad z)
    rw [hf'.fderiv, innerSL_apply_apply]
    linarith [hquad_id y z]
  · rw [hasTriangleScalingOn_iff]
    intro u _ v _ w _ θ _
    have hcomb : ((1 - θ) • u + θ • v) - ((1 - θ) • u + θ • w) = θ • (v - w) := by module
    dsimp only [h]
    rw [bregmanDivergence_half_norm_sq, bregmanDivergence_half_norm_sq, hcomb, norm_smul,
      Real.norm_eq_abs, Real.rpow_two, mul_pow, sq_abs]
    have heq : (1 / 2 : ℝ) * (θ ^ 2 * ‖v - w‖ ^ 2) = θ ^ 2 * ((1 / 2 : ℝ) * ‖v - w‖ ^ 2) := by
      ring
    rw [heq]
  · rw [isRelativelyStronglyConvexOn_iff]
    intro y hy z hz
    have hf' := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_grad z)
    rw [hf'.fderiv, innerSL_apply_apply]
    have hmul : (1 : ℝ) * (1 / 500) = 1 / 500 := by norm_num
    rw [hmul]
    linarith [hquad_id y z]
  · intro h0
    have hn : ‖x 0‖ = ‖xStar‖ := congrArg norm h0
    simp [xStar, hx0_norm] at hn
  · dsimp [αSeq]
    norm_num
  · dsimp [f, xStar]
    rw [hx0_norm]
    norm_num
  · have hx1 : x 1 = 0 := by simp [x]
    dsimp [f, xStar]
    rw [hx1]
    norm_num
  · intro LMax γMin τ φ₁ φ₁Cor
    have hLMax : LMax = 1 / 500 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp [LSeq]
        · simp [LSeq]
          norm_num
      · have h0 : (0 : ℕ) ∈ Finset.range 2 := Finset.mem_range.2 (Nat.zero_lt_succ 1)
        calc
          (1 / 500 : ℝ) = LSeq 0 := by simp [LSeq]
          _ ≤ LMax := Finset.le_sup' LSeq h0
    have hγMin : γMin = 2 := by
      dsimp [γMin, γSeq]
      exact Finset.inf'_const _ _
    have hτ_val : τ = 1 / 32 := by
      dsimp [τ]
      rw [distToFrontier_unitBall_zero, hdiam, bregmanDiam_half_norm_sq_unitBall]
      norm_num
    have hscale0 : SatisfiesScalingConditionOn h gf xStar τ (x 0) (s 0) := by
      rw [satisfiesScalingConditionOn_iff, hτ_val, hG0, hV0, hGStar0, hVStar0]
      norm_num
    have hpow_two : (2 : ℝ) ^ ((2 : ℝ) / ((2 : ℝ) - 1)) = 4 := by
      have hexp : (2 : ℝ) / ((2 : ℝ) - 1) = (2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_two]
      norm_num
    have hφ₁_eq : φ₁ = -113 / 12 := by
      dsimp [φ₁]
      rw [hLMax, hγMin, hτ_val, hpow_two]
      have hpow2 :
          (((1 / 32 : ℝ) * 1) / (2 * (1 / 500))) ^ (1 / ((2 : ℝ) - 1)) = 125 / 16 := by
        have hbase : ((1 / 32 : ℝ) * 1) / (2 * (1 / 500)) = 125 / 16 := by norm_num
        have hexp : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
        rw [hbase, hexp, Real.rpow_one]
      rw [hpow2]
      norm_num
    have hφ₁_neg : φ₁ < 0 := by
      rw [hφ₁_eq]
      norm_num
    have hφ₁Cor_eq : φ₁Cor = -101 / 24 := by
      dsimp [φ₁Cor]
      rw [hLMax, hγMin, distToFrontier_unitBall_zero, hdiam, bregmanDiam_half_norm_sq_unitBall,
        hpow_two]
      have hpow2 :
          ((1 / (2 * (2 : ℝ))) * ((1 / 8 : ℝ) / 2) * (1 / (2 * (1 / 500)))) ^
            (1 / ((2 : ℝ) - 1)) = 125 / 32 := by
        have hbase :
            (1 / (2 * (2 : ℝ))) * ((1 / 8 : ℝ) / 2) * (1 / (2 * (1 / 500))) = 125 / 32 := by
          norm_num
        have hexp : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
        rw [hbase, hexp, Real.rpow_one]
      rw [hpow2]
      norm_num
    have hφ₁Cor_neg : φ₁Cor < 0 := by
      rw [hφ₁Cor_eq]
      norm_num
    have hgap0_pos : 0 < f (x 0) - f xStar := by
      dsimp [f, xStar]
      rw [hx0_norm]
      norm_num
    have hgap1_eq : f (x 1) - f xStar = 0 := by
      have hx1 : x 1 = 0 := by simp [x]
      dsimp [f, xStar]
      rw [hx1]
      norm_num
    refine ⟨hscale0, hφ₁_neg, hφ₁Cor_neg, ?_, ?_⟩
    · rw [hgap1_eq, not_le]
      exact mul_neg_of_pos_of_neg hgap0_pos hφ₁_neg
    · rw [hgap1_eq, not_le]
      exact mul_neg_of_pos_of_neg hgap0_pos hφ₁Cor_neg

end Counterexample

end Papers.arxiv_2507_05669
