module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10806.GradientBounds
public import Papers.arxiv_2501_10806.MinimaxEnvelope
public import Papers.arxiv_2501_10806.Projected

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Convex Gradient-Descent Case and Strongly Concave–Convex Minimax TTSGDA

Formalizes the Section 4 convex gradient-descent specialization
and the Subsection 5.1 / Appendix D.1 minimax Two-Time-Scale Stochastic Gradient Descent Ascent
(TTSGDA) application.

## Main declarations

* `Papers.arxiv_2501_10806.isCocoercive_grad_of_convexOn`,
  `Papers.arxiv_2501_10806.isMinOn_univ_iff_grad_eq_zero_of_convexOn`,
  `Papers.arxiv_2501_10806.convex_gradient_convergence`,
  `Papers.arxiv_2501_10806.exists_stepSize_convex_gradient_optimal`
* `Papers.arxiv_2501_10806.IsMinimaxSaddlePoint`,
  `Papers.arxiv_2501_10806.isMinimaxSaddlePoint_def`,
  `Papers.arxiv_2501_10806.isMinimaxSaddlePoint_iff`,
  `Papers.arxiv_2501_10806.isMinimaxSaddlePoint_iff_eq_minimaxMaximizer_and_grad_eq_zero`,
  `Papers.arxiv_2501_10806.strongConcaveOn_restrict`,
  `Papers.arxiv_2501_10806.norm_fderiv_minimaxEnvelope`,
  `Papers.arxiv_2501_10806.minimaxFastScale`,
  `Papers.arxiv_2501_10806.minimaxContractionFactor`,
  `Papers.arxiv_2501_10806.minimaxSlowScale`,
  `Papers.arxiv_2501_10806.minimaxCoupledLip`
* `Papers.arxiv_2501_10806.minimax_ttsgda_convergence`,
  `Papers.arxiv_2501_10806.corollary_minimax_optimal_66`,
  `Papers.arxiv_2501_10806.corollary_minimax`,
  `Papers.arxiv_2501_10806.exists_nontrivial_minimax_convergent`

## Source correspondence

* Section `\label{sec:gradient-result}` (line 308), Subsection `\label{subsec:minimax}`
  (lines 331–350), and Appendix D.1 (lines 1142–1158) in
  `article_arXiv.tex`.

## Formalization Notes

* Same `γ₂` threshold repair `(1 - μ) * α` in place of `μ * α` (Erratum 1),
  `gradSmoothnessConst μ L = L * (L / (1 - μ) + 1) + 1` (Erratum 2b), and explicit saddle-point
  existence alongside the constrained envelope `Φ_X(y) = sSup ((fun x ↦ H x y) '' X)` (Erratum 3).
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_10806

private lemma linear_growth_of_joint_lip {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) (x : E₁) (y : E₂) :
    ‖f x y‖ + ‖g x y‖ ≤ (‖f 0 0‖ + ‖g 0 0‖ + L) * (1 + ‖x‖ + ‖y‖) := by
  have hf := norm_add_le (f x y - f 0 0) (f 0 0)
  have hg := norm_add_le (g x y - g 0 0) (g 0 0)
  rw [sub_add_cancel] at hf hg
  have h0 : ‖f x y - f 0 0‖ + ‖g x y - g 0 0‖ ≤ L * (‖x‖ + ‖y‖) := by
    simpa only [sub_zero] using hL x 0 y 0
  have hc0 : 0 ≤ ‖f 0 0‖ + ‖g 0 0‖ := by positivity
  have hxy : 0 ≤ ‖x‖ + ‖y‖ := by positivity
  nlinarith

private lemma condExp_norm_sq_smul_le {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂} (hM_L2 : ∀ k, MemLp (M k) 2 P)
    (hM'_L2 : ∀ k, MemLp (M' k) 2 P) {c₂ : ℝ} {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂}
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) (s t : ℝ) (k : ℕ) :
    P[fun ω ↦ ‖s • M k ω‖ ^ 2 + ‖t • M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ (max (s ^ 2) (t ^ 2) * max c₂ 0) * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := by
  let cs : ℝ := max (s ^ 2) (t ^ 2)
  have hcs_nn : 0 ≤ cs := le_trans (sq_nonneg s) (le_max_left _ _)
  have hpt : (fun ω ↦ ‖s • M k ω‖ ^ 2 + ‖t • M' k ω‖ ^ 2) ≤
      fun ω ↦ cs * (‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2) := fun ω ↦ by
    dsimp only; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs]
    nlinarith [le_max_left (s ^ 2) (t ^ 2), le_max_right (s ^ 2) (t ^ 2),
      sq_nonneg ‖M k ω‖, sq_nonneg ‖M' k ω‖]
  have hint1 : Integrable (fun ω ↦ ‖s • M k ω‖ ^ 2 + ‖t • M' k ω‖ ^ 2) P :=
    (((hM_L2 k).const_smul s).integrable_norm_pow (by norm_num)).add
      (((hM'_L2 k).const_smul t).integrable_norm_pow (by norm_num))
  have hint2 : Integrable (fun ω ↦ cs * (‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2)) P :=
    (((hM_L2 k).integrable_norm_pow (by norm_num)).add
      ((hM'_L2 k).integrable_norm_pow (by norm_num))).const_mul cs
  filter_upwards [condExp_mono hint1 hint2 (ae_of_all P hpt),
    condExp_smul cs (fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2) (ℱ k), hvar k] with ω h1 h2 h3
  have h4 := mul_le_mul_of_nonneg_right (le_max_left c₂ 0)
    (show 0 ≤ 1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) hcs_nn
  linarith [show P[fun ω ↦ cs * (‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2) | ℱ k] ω =
    cs * P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ω from h2]

private lemma exists_rescaled_optimal_params {s t μ Lfg a b : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hμ1 : μ < 1) (hLfg : 0 < Lfg)
    (ha : 1 / 2 < a) (hab : a < b) (hb : b < 1) (h32 : 3 * a ≤ 2 * b) :
    ∃ α β K₁ : ℝ, 0 < α ∧ 0 < β ∧ 1 ≤ K₁ ∧ IsMainStepSize (α / s) (β / t) a b K₁ ∧
      2 * Lfg ^ 2 * (β / t) ≤ (1 - μ) * (α / s) ∧
      max ((2 * a / ((1 - μ) * (α / s))) ^ (1 / (1 - a)))
        ((2 * b / (β / t)) ^ (1 / (1 - b))) ≤ K₁ := by
  have hμ'_pos : 0 < 1 - μ := sub_pos.mpr hμ1
  let β' : ℝ := min (1 / 8) ((1 - μ) / (4 * Lfg ^ 2))
  let K₁ : ℝ := max 1 (max ((2 * a / ((1 - μ) * (1 / 2))) ^ (1 / (1 - a)))
    ((2 * b / β') ^ (1 / (1 - b))))
  have hβ'_pos : 0 < β' := lt_min (by norm_num) (by positivity)
  have hα_div : (s * (1 / 2)) / s = 1 / 2 := by field_simp [hs.ne']
  have hβ_div : (t * β') / t = β' := by field_simp [ht.ne']
  refine ⟨s * (1 / 2), t * β', K₁, by positivity, by positivity, le_max_left _ _, ?_, ?_, ?_⟩
  · rw [hα_div, hβ_div]
    refine isMainStepSize_of_three_mul_le (by norm_num) le_rfl hβ'_pos
      ((min_le_left _ _).trans (by norm_num)) ha hab hb (le_max_left _ _) h32 ?_
    have hsq : β' ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ hβ'_pos.le (min_le_left _ _) 2
    linarith [show (1 / 8 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 3 by norm_num]
  · rw [hα_div, hβ_div]
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (1 / 8) ((1 - μ) / (4 * Lfg ^ 2)))
      (show 0 ≤ 2 * Lfg ^ 2 by positivity)
    have hsimp : 2 * Lfg ^ 2 * ((1 - μ) / (4 * Lfg ^ 2)) = (1 - μ) * (1 / 2) := by
      field_simp [hLfg.ne']; ring
    linarith only [hmul, hsimp]
  · rw [hα_div, hβ_div]; exact le_max_right _ _

/-! ### 1. Convex Gradient-Descent Case -/

section ConvexGradient

/-- Baillon–Haddad `(1 / gradSmoothnessConst μ L)`-cocoercivity of `gradJ` when `J` is convex on
`Set.univ` and `g (x*(y), y) - y = -gradJ y`. -/
theorem isCocoercive_grad_of_convexOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {J : E₂ → ℝ} {gradJ : E₂ → E₂} {μ L : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL0 : 0 ≤ L) (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hJ_fderiv : ∀ y, HasFDerivAt J (innerSL ℝ (gradJ y)) y)
    (hg_grad : ∀ y, g (fixedPointMap f hμ0 hμ1 hf_contr y) y - y = -gradJ y)
    (hJ_conv : ConvexOn ℝ univ J) : IsCocoercive (1 / gradSmoothnessConst μ L) gradJ := by
  have hLJ_pos : 0 < gradSmoothnessConst μ L := gradSmoothnessConst_pos hμ1 hL0
  have hsmooth := hasLipschitzGrad_of_fixedPointMap hμ0 hμ1 hf_contr hL0 hfg_lip hJ_fderiv hg_grad
  intro y₁ y₂
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLJ_pos hJ_conv
    hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq y₁ y₂
  rw [one_div_mul_eq_div, div_le_iff₀ hLJ_pos, mul_comm]; exact hbh

/-- Global minimizers of a convex differentiable function `J : E₂ → ℝ` on `Set.univ` coincide
with stationary points `gradJ y = 0`. -/
theorem isMinOn_univ_iff_grad_eq_zero_of_convexOn {E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {J : E₂ → ℝ} {gradJ : E₂ → E₂}
    (hJ_conv : ConvexOn ℝ univ J) (hJ_fderiv : ∀ y, HasFDerivAt J (innerSL ℝ (gradJ y)) y)
    (yStar : E₂) : IsMinOn J univ yStar ↔ gradJ yStar = 0 := by
  constructor
  · intro hmin
    have hd0 := IsLocalMin.hasFDerivAt_eq_zero
      (Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)) (hJ_fderiv yStar)
    have hinner : ⟪gradJ yStar, gradJ yStar⟫_ℝ = 0 := by
      simpa only [innerSL_apply_apply, zero_apply] using DFunLike.congr_fun hd0 (gradJ yStar)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hinner; exact hinner
  · intro hstat y _
    have hsup := hJ_conv.add_inner_le_of_hasFDerivAt (hJ_fderiv yStar) y
    rw [hstat, inner_zero_left, add_zero] at hsup; exact hsup

/-- **Section 4 convex gradient-descent convergence (`\label{sec:gradient-result}`, line 308)**:
when `J` is convex on `Set.univ` with a global minimizer, rescaling the slower update by
`2 / gradSmoothnessConst μ L` reduces the unprojected iteration to `theorem_main`. -/
theorem convex_gradient_convergence {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [ProperSpace E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {J : E₂ → ℝ} {gradJ : E₂ → E₂} {μ L c₂ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hf_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL0 : 0 ≤ L) (hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hJ_fderiv : ∀ y, HasFDerivAt J (innerSL ℝ (gradJ y)) y)
    (hg_grad : ∀ y, g (fixedPointMap f hμ0 hμ1 hf_contr y) y - y = -gradJ y)
    (hJ_conv : ConvexOn ℝ univ J) (hJ_min : ∃ yStar : E₂, IsMinOn J univ yStar)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂} {α β a b K₁ : ℝ}
    (hstep : IsMainStepSize α ((gradSmoothnessConst μ L / 2) * β) a b K₁)
    (hβα : 2 * (2 * L + 3) ^ 2 * ((gradSmoothnessConst μ L / 2) * β) ≤ (1 - μ) * α)
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω =
      x k ω + polyStepSize α K₁ a k • (f (x k ω) (y k ω) - x k ω + M k ω))
    (hy_rec : ∀ k ω, y (k + 1) ω =
      y k ω + polyStepSize β K₁ b k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2))
    (hK₁_ge : max ((2 * a / ((1 - μ) * α)) ^ (1 / (1 - a)))
      ((2 * b / ((gradSmoothnessConst μ L / 2) * β)) ^ (1 / (1 - b))) ≤ K₁) :
    let xStar := fixedPointMap f hμ0 hμ1 hf_contr
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xStar (y k ω)‖ ^ 2 ∂P ≤ C₁ / ((k : ℝ) + 1) ^ a ∧
      ∫ ω, ‖gradJ (y k ω)‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 - b)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xStar (y k ω)‖) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∃ yStar : E₂, IsMinOn J univ yStar ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (y k ω) {y : E₂ | IsMinOn J univ y}) atTop (𝓝 0) := by
  intro xStar
  let LJ : ℝ := gradSmoothnessConst μ L; let t : ℝ := 2 / LJ
  have hLJ_ge1 : 1 ≤ LJ := one_le_gradSmoothnessConst hμ1 hL0
  have hLJ_pos : 0 < LJ := gradSmoothnessConst_pos hμ1 hL0
  have ht_pos : 0 < t := by positivity
  have ht_le2 : t ≤ 2 := by dsimp only [t]; rw [div_le_iff₀ hLJ_pos]; linarith
  let gScaled : E₁ → E₂ → E₂ := fun u v ↦ v + t • (g u v - v)
  have hL_fg : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖gScaled x₁ y₁ - gScaled x₂ y₂‖ ≤
      (2 * L + 3) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := fun x₁ x₂ y₁ y₂ ↦ by
    have hg_bd : ‖gScaled x₁ y₁ - gScaled x₂ y₂‖ ≤
        ‖y₁ - y₂‖ + t * (‖g x₁ y₁ - g x₂ y₂‖ + ‖y₁ - y₂‖) := by
      rw [show gScaled x₁ y₁ - gScaled x₂ y₂ = (y₁ - y₂) + t • ((g x₁ y₁ - g x₂ y₂) - (y₁ - y₂)) by
        dsimp only [gScaled]; module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; gcongr; exact norm_sub_le _ _
    have hfg := hfg_lip x₁ x₂ y₁ y₂
    have hf_nn := norm_nonneg (f x₁ y₁ - f x₂ y₂); have hg_nn := norm_nonneg (g x₁ y₁ - g x₂ y₂)
    have hy_nn := norm_nonneg (y₁ - y₂); nlinarith [norm_nonneg (x₁ - x₂)]
  have hco := isCocoercive_grad_of_convexOn hμ0 hμ1 hf_contr hL0 hfg_lip hJ_fderiv hg_grad hJ_conv
  have hh : ∀ y₁ y₂, ‖gScaled (xStar y₁) y₁ - gScaled (xStar y₂) y₂‖ ≤ ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    have heq : ∀ w, gScaled (xStar w) w = w - (2 * (1 / LJ)) • gradJ w := fun w ↦ by
      dsimp only [gScaled, t]; rw [hg_grad w, smul_neg, ← sub_eq_add_neg]; congr 2; ring
    rw [heq y₁, heq y₂]; exact nonexpansive_of_isCocoercive (by positivity) hco y₁ y₂
  have hfix_iff : ∀ w, gScaled (xStar w) w = w ↔ gradJ w = 0 := fun w ↦ by
    dsimp only [gScaled]; rw [hg_grad w, add_eq_left, smul_eq_zero, neg_eq_zero]
    exact ⟨fun h ↦ h.resolve_left ht_pos.ne', fun h ↦ Or.inr h⟩
  have hY_ne : ∃ yStar : E₂, gScaled (xStar yStar) yStar = yStar := by
    obtain ⟨yStar, hyStar⟩ := hJ_min
    exact ⟨yStar, (hfix_iff yStar).mpr
      ((isMinOn_univ_iff_grad_eq_zero_of_convexOn hJ_conv hJ_fderiv yStar).mp hyStar)⟩
  have hy_rec' : ∀ k ω, y (k + 1) ω = y k ω +
      polyStepSize ((LJ / 2) * β) K₁ b k • (gScaled (x k ω) (y k ω) - y k ω + (t • M' k ω)) :=
    fun k ω ↦ by
      rw [hy_rec k ω]; congr 1; dsimp only [gScaled]
      rw [add_sub_cancel_left, ← smul_add, smul_smul]
      congr 1; simp only [polyStepSize_apply, t]; field_simp [hLJ_pos.ne']
  have hvar' : ∀ k, P[fun ω ↦ ‖(1 : ℝ) • M k ω‖ ^ 2 + ‖t • M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ (max ((1 : ℝ) ^ 2) (t ^ 2) * max c₂ 0) * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) :=
    fun k ↦ condExp_norm_sq_smul_le hM_L2 hM'_L2 hvar 1 t k
  simp only [one_smul] at hvar'
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, hfast_ae, hy_ae, hdist_ae⟩ :=
    theorem_main hμ0 hμ1 hf_contr hL_fg (linear_growth_of_joint_lip (by positivity) hL_fg) hh
      hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec'
      hM_md (hM'_md.const_smul t) hM_L2 (fun k ↦ (hM'_L2 k).const_smul t) hvar' hY_ne hK₁_ge
  refine ⟨⟨C₁, (LJ / 2) ^ 2 * C₂, hC₁, by positivity, fun k ↦ ⟨(hbd k).1, ?_⟩⟩, hfast_ae, ?_, ?_⟩
  · have hgrad_sq : ∀ w, ‖gradJ w‖ ^ 2 = (LJ / 2) ^ 2 * ‖gScaled (xStar w) w - w‖ ^ 2 := fun w ↦ by
      dsimp only [gScaled, t]
      rw [hg_grad w, add_sub_cancel_left, norm_smul, norm_neg,
        Real.norm_of_nonneg (by positivity), mul_pow]; field_simp [hLJ_pos.ne']
    simp_rw [hgrad_sq]; rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hbd k).2 (sq_nonneg _)).trans_eq (by ring)
  · filter_upwards [hy_ae] with ω ⟨yStar, hfix, hlim⟩
    exact ⟨yStar, (isMinOn_univ_iff_grad_eq_zero_of_convexOn hJ_conv hJ_fderiv yStar).mpr
      ((hfix_iff yStar).mp hfix), hlim⟩
  · have hset : {w : E₂ | gScaled (xStar w) w = w} = {w : E₂ | IsMinOn J univ w} := by
      ext w; rw [mem_ofPred_eq, mem_ofPred_eq, hfix_iff,
        isMinOn_univ_iff_grad_eq_zero_of_convexOn hJ_conv hJ_fderiv]
    dsimp only [xStar] at hset; simpa only [hset] using hdist_ae

/-- Optimal-rate step-size existence corollary for the Section 4 convex gradient-descent case:
for any `0 < ε < 1 / 4`, there exist `α > 0`, `β > 0`, and `K₁ ≥ 1` achieving
`𝔼[‖x_k - x*(y_k)‖^2 + ‖∇J(y_k)‖^2] ≤ C / (k + 1)^(1 / 4 - ε)` and almost-sure convergence
to `argmin J`. -/
theorem exists_stepSize_convex_gradient_optimal (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [ProperSpace E₂]
    (μ L ε : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hL0 : 0 ≤ L) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ α β K₁ : ℝ, 0 < α ∧ 0 < β ∧ 1 ≤ K₁ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {J : E₂ → ℝ}
        {gradJ : E₂ → E₂} {c₂ : ℝ} {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂}
        {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂},
        (∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) →
        (∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) →
        (∀ y, HasFDerivAt J (innerSL ℝ (gradJ y)) y) →
        (∀ hμ_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖,
          ∀ y, g (fixedPointMap f hμ0 hμ1 hμ_contr y) y - y = -gradJ y) →
        ConvexOn ℝ univ J → (∃ yStar : E₂, IsMinOn J univ yStar) →
        StronglyMeasurable[ℱ 0] (x 0) → MemLp (x 0) 2 P →
        StronglyMeasurable[ℱ 0] (y 0) → MemLp (y 0) 2 P →
        (∀ k ω, x (k + 1) ω = x k ω +
          polyStepSize α K₁ (1 / 2 + (2 / 3) * ε) k • (f (x k ω) (y k ω) - x k ω + M k ω)) →
        (∀ k ω, y (k + 1) ω = y k ω +
          polyStepSize β K₁ (3 / 4 + ε) k • (g (x k ω) (y k ω) - y k ω + M' k ω)) →
        IsMartingaleDifference M ℱ P → IsMartingaleDifference M' ℱ P →
        (∀ k, MemLp (M k) 2 P) → (∀ k, MemLp (M' k) 2 P) →
        (∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) →
        ∀ hμ_contr : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖,
          let xStar := fixedPointMap f hμ0 hμ1 hμ_contr
          (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
            ∫ ω, (‖x k ω - xStar (y k ω)‖ ^ 2 + ‖gradJ (y k ω)‖ ^ 2) ∂P ≤
              C / ((k : ℝ) + 1) ^ (1 / 4 - ε)) ∧
          (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xStar (y k ω)‖) atTop (𝓝 0)) ∧
          (∀ᵐ ω ∂P, ∃ yStar : E₂, IsMinOn J univ yStar ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
          ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (y k ω) {y : E₂ | IsMinOn J univ y})
            atTop (𝓝 0) := by
  let LJ : ℝ := gradSmoothnessConst μ L
  have hLJ_pos : 0 < LJ := gradSmoothnessConst_pos hμ1 hL0
  obtain ⟨α, β, K₁, hα, hβ, hK₁, hstep, hβα, hK₁_ge⟩ :=
    exists_rescaled_optimal_params (s := 1) (t := 2 / LJ) (Lfg := 2 * L + 3)
      (a := 1 / 2 + (2 / 3) * ε) (b := 3 / 4 + ε) zero_lt_one (by positivity) hμ1
      (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
  have hβ_eq : β / (2 / LJ) = (LJ / 2) * β := by field_simp [hLJ_pos.ne']
  rw [div_one, hβ_eq] at hstep hβα hK₁_ge
  refine ⟨α, β, K₁, hα, hβ, hK₁,
    fun {Ω mΩ P _ ℱ f g J gradJ c₂ x y M M'} _ hfg_lip hJ_fderiv hg_grad hJ_conv
      hJ_min hx0_m hx0_L2 hy0_m hy0_L2 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hμ_contr ↦ ?_⟩
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, hfast_ae, hy_ae, hdist_ae⟩ :=
    convex_gradient_convergence hμ0 hμ1 hμ_contr hL0 hfg_lip hJ_fderiv (hg_grad hμ_contr)
      hJ_conv hJ_min hstep hβα hx0_m hx0_L2 hy0_m hy0_L2 hx_rec hy_rec
      hM_md hM'_md hM_L2 hM'_L2 hvar hK₁_ge
  refine ⟨⟨C₁ + C₂, by positivity, fun k ↦ ?_⟩, hfast_ae, hy_ae, hdist_ae⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow := Real.rpow_le_rpow_of_exponent_le hk1
    (show 1 / 4 - ε ≤ 1 / 2 + (2 / 3) * ε by linarith)
  have hbd1 := (hbd k).1.trans
    (div_le_div_of_nonneg_left hC₁.le (Real.rpow_pos_of_pos (by positivity) _) hpow)
  have hbd2 : ∫ ω, ‖gradJ (y k ω)‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 / 4 - ε) := by
    simpa only [show 1 - (3 / 4 + ε) = 1 / 4 - ε by ring] using (hbd k).2
  obtain ⟨_, hyk_m, hxk_L2, hyk_L2⟩ := gradIter_stronglyAdapted_memLp_two hL0 hfg_lip
    hM_md hM'_md hM_L2 hM'_L2 hx0_m hy0_m hx0_L2 hy0_L2 hx_rec hy_rec k
  obtain ⟨hxStar_L2, _, hgrad_L2⟩ :=
    memLp_two_xStar_and_gradJ hμ0 hμ1 hμ_contr hL0 hfg_lip (hg_grad hμ_contr) hyk_m hyk_L2
  rw [integral_add (f := fun ω ↦ ‖x k ω - fixedPointMap f hμ0 hμ1 hμ_contr (y k ω)‖ ^ 2)
    ((hxk_L2.sub hxStar_L2).integrable_norm_pow (by norm_num))
    (hgrad_L2.integrable_norm_pow (by norm_num))]
  linarith [show C₁ / ((k : ℝ) + 1) ^ (1 / 4 - ε) + C₂ / ((k : ℝ) + 1) ^ (1 / 4 - ε) =
    (C₁ + C₂) / ((k : ℝ) + 1) ^ (1 / 4 - ε) by ring]

end ConvexGradient

/-! ### 2. Minimax Saddle Points and TTSGDA Scaling Constants -/

section MinimaxConstants

/-- A pair `(xStar, yStar) ∈ X × E₂` is a saddle point of `H : E₁ → E₂ → ℝ` on `X × Set.univ`. -/
@[expose] def IsMinimaxSaddlePoint {E₁ E₂ : Type*} (X : Set E₁) (H : E₁ → E₂ → ℝ)
    (xStar : E₁) (yStar : E₂) : Prop :=
  xStar ∈ X ∧ (∀ x ∈ X, H x yStar ≤ H xStar yStar) ∧ ∀ y : E₂, H xStar yStar ≤ H xStar y

/-- Definitional expansion of `IsMinimaxSaddlePoint`. -/
lemma isMinimaxSaddlePoint_def {E₁ E₂ : Type*} (X : Set E₁) (H : E₁ → E₂ → ℝ)
    (xStar : E₁) (yStar : E₂) :
    IsMinimaxSaddlePoint X H xStar yStar =
      (xStar ∈ X ∧ (∀ x ∈ X, H x yStar ≤ H xStar yStar) ∧ ∀ y : E₂, H xStar yStar ≤ H xStar y) :=
  rfl

/-- Characterization of `IsMinimaxSaddlePoint`. -/
@[simp, grind =]
lemma isMinimaxSaddlePoint_iff {E₁ E₂ : Type*} {X : Set E₁} {H : E₁ → E₂ → ℝ}
    {xStar : E₁} {yStar : E₂} :
    IsMinimaxSaddlePoint X H xStar yStar ↔
      xStar ∈ X ∧ (∀ x ∈ X, H x yStar ≤ H xStar yStar) ∧ ∀ y : E₂, H xStar yStar ≤ H xStar y :=
  Iff.rfl

/-- Equivalence between minimax saddle points `(xStar, yStar)` of a strongly concave–convex
differentiable objective `H` and stationary points `xStar = xHat yStar`, `gy xStar yStar = 0`. -/
theorem isMinimaxSaddlePoint_iff_eq_minimaxMaximizer_and_grad_eq_zero {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ρ : ℝ} (hρ : 0 < ρ)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ H x y') (innerSL ℝ (gy x y)) y)
    (hconc_X : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y))
    (hconv_y : ∀ x ∈ X, ConvexOn ℝ univ (fun y ↦ H x y)) (xStar : E₁) (yStar : E₂) :
    IsMinimaxSaddlePoint X H xStar yStar ↔
      xStar = minimaxMaximizer hX_ne hX_closed hρ hdx hconc_X yStar ∧ gy xStar yStar = 0 := by
  constructor
  · rintro ⟨hxX, hmax, hmin⟩
    have hx_eq := minimaxMaximizer_eq_of_isMaxOn hX_ne hX_closed hρ hdx hconc_X hxX hmax
    have hd0 := IsLocalMin.hasFDerivAt_eq_zero (Filter.Eventually.of_forall hmin) (hdy xStar yStar)
    have hinner : ⟪gy xStar yStar, gy xStar yStar⟫_ℝ = 0 := by
      simpa only [innerSL_apply_apply, zero_apply] using DFunLike.congr_fun hd0 (gy xStar yStar)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hinner; exact ⟨hx_eq, hinner⟩
  · rintro ⟨rfl, hstat⟩
    have hsp :=
      isSaddlePoint_of_minimaxEnvelopeGrad_eq_zero hX_ne hX_closed hρ hdx hdy hconc_X hconv_y hstat
    exact ⟨minimaxMaximizer_mem hX_ne hX_closed hρ hdx hconc_X yStar, hsp.1, hsp.2⟩

/-- Fast-time-scale step rescaling factor `s = ρ / (max L ρ) ^ 2` for minimax TTSGDA. -/
@[expose] noncomputable def minimaxFastScale (ρ L : ℝ) : ℝ := ρ / (max L ρ) ^ 2
/-- Definitional expansion of `minimaxFastScale`. -/
lemma minimaxFastScale_def (ρ L : ℝ) : minimaxFastScale ρ L = ρ / (max L ρ) ^ 2 := rfl

/-- Contraction modulus `μ = √(1 - ρ ^ 2 / (max L ρ) ^ 2)` of the rescaled fast map. -/
@[expose] noncomputable def minimaxContractionFactor (ρ L : ℝ) : ℝ :=
  Real.sqrt (1 - ρ ^ 2 / (max L ρ) ^ 2)
/-- Definitional expansion of `minimaxContractionFactor`. -/
lemma minimaxContractionFactor_def (ρ L : ℝ) :
    minimaxContractionFactor ρ L = Real.sqrt (1 - ρ ^ 2 / (max L ρ) ^ 2) := rfl

/-- Slow-time-scale step rescaling factor `t = 2 / (max L ρ * (max L ρ / ρ + 1))`. -/
@[expose] noncomputable def minimaxSlowScale (ρ L : ℝ) : ℝ := 2 / (max L ρ * (max L ρ / ρ + 1))
/-- Definitional expansion of `minimaxSlowScale`. -/
lemma minimaxSlowScale_def (ρ L : ℝ) :
    minimaxSlowScale ρ L = 2 / (max L ρ * (max L ρ / ρ + 1)) := rfl

/-- Joint Lipschitz constant `1 + (minimaxFastScale ρ L + minimaxSlowScale ρ L) * max L ρ`. -/
@[expose] noncomputable def minimaxCoupledLip (ρ L : ℝ) : ℝ :=
  1 + (minimaxFastScale ρ L + minimaxSlowScale ρ L) * max L ρ
/-- Definitional expansion of `minimaxCoupledLip`. -/
lemma minimaxCoupledLip_def (ρ L : ℝ) :
    minimaxCoupledLip ρ L = 1 + (minimaxFastScale ρ L + minimaxSlowScale ρ L) * max L ρ := rfl

/-- Restriction of a `ρ`-strongly concave function on `Set.univ` to a convex subset `X`. -/
lemma strongConcaveOn_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX_conv : Convex ℝ X) {ρ : ℝ} {φ : E → ℝ} (hconc : StrongConcaveOn univ ρ φ) :
    StrongConcaveOn X ρ φ :=
  ⟨hX_conv, fun u₁ _ u₂ _ _ _ ha hb hab ↦ hconc.2 (mem_univ u₁) (mem_univ u₂) ha hb hab⟩

/-- Norm identity between the Fréchet derivative of the minimax envelope `minimaxEnvelope X H` and
the partial `y`-gradient evaluated at `minimaxMaximizer`:
`‖fderiv ℝ (minimaxEnvelope X H) y‖ = ‖gy (xHat y) y‖`. -/
theorem norm_fderiv_minimaxEnvelope {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ H x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hlip_y : ∀ x₁ x₂ y₁ y₂, ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hconc_X : ∀ y, StrongConcaveOn X ρ (fun x ↦ H x y)) (y : E₂) :
    ‖fderiv ℝ (minimaxEnvelope X H) y‖ =
      ‖gy (minimaxMaximizer hX_ne hX_closed hρ hdx hconc_X y) y‖ := by
  rw [(hasFDerivAt_minimaxEnvelope hX_ne hX_closed hρ hL hdx hdy hlip_x hlip_y hconc_X y).fderiv,
    innerSL_apply_norm]

end MinimaxConstants

/-! ### 3. Minimax TTSGDA Convergence -/

section MinimaxConvergence

/-- **Minimax TTSGDA convergence**: for a `ρ`-strongly concave in `x`,
convex in `y`, jointly `L`-smooth objective `H` on a nonempty closed convex set `X` admitting a
saddle point, projected TTSGDA achieves `O(1 / (k + 1)^a)` tracking
error, `O(1 / (k + 1)^(1 - b))` squared envelope gradient norm, and almost-sure convergence to
the saddle-point set of `H` on `X × E₂` for arbitrary `L²` initializations. -/
theorem minimax_ttsgda_convergence {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [ProperSpace E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ρ L c₂ : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ H x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hlip_y : ∀ x₁ x₂ y₁ y₂, ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hconc : ∀ y, StrongConcaveOn univ ρ (fun x ↦ H x y))
    (hconv_y : ∀ x ∈ X, ConvexOn ℝ univ (fun y ↦ H x y))
    (hsaddle : ∃ xStar yStar, IsMinimaxSaddlePoint X H xStar yStar)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂} {α β a b K₁ : ℝ}
    (hstep : IsMainStepSize (α / minimaxFastScale ρ L) (β / minimaxSlowScale ρ L) a b K₁)
    (hβα : 2 * (minimaxCoupledLip ρ L) ^ 2 * (β / minimaxSlowScale ρ L) ≤
      (1 - minimaxContractionFactor ρ L) * (α / minimaxFastScale ρ L))
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = GameTheory.hilbertProjection X hX_ne hX_closed.isComplete
      hX_conv (x k ω + polyStepSize α K₁ a k • (gx (x k ω) (y k ω) + M k ω)))
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω +
      polyStepSize β K₁ b k • (-gy (x k ω) (y k ω) + M' k ω))
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2))
    (hK₁_ge : max ((2 * a / ((1 - minimaxContractionFactor ρ L) * (α / minimaxFastScale ρ L))) ^
        (1 / (1 - a)))
      ((2 * b / (β / minimaxSlowScale ρ L)) ^ (1 / (1 - b))) ≤ K₁) :
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - minimaxMaximizer hX_ne hX_closed hρ hdx
          (fun w ↦ strongConcaveOn_restrict hX_conv (hconc w)) (y k ω)‖ ^ 2 ∂P ≤
        C₁ / ((k : ℝ) + 1) ^ a ∧
      ∫ ω, ‖fderiv ℝ (minimaxEnvelope X H) (y k ω)‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 - b) ∧
      ∫ ω, ‖gy (minimaxMaximizer hX_ne hX_closed hρ hdx
          (fun w ↦ strongConcaveOn_restrict hX_conv (hconc w)) (y k ω)) (y k ω)‖ ^ 2 ∂P ≤
        C₂ / ((k : ℝ) + 1) ^ (1 - b)) ∧
    (∀ᵐ ω ∂P, ∃ xStar yStar, IsMinimaxSaddlePoint X H xStar yStar ∧
      Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ Metric.infDist (x k ω, y k ω) {p : E₁ × E₂ | IsMinimaxSaddlePoint X H p.1 p.2})
      atTop (𝓝 0) := by
  let hconc_X : ∀ w, StrongConcaveOn X ρ (fun u ↦ H u w) :=
    fun w ↦ strongConcaveOn_restrict hX_conv (hconc w)
  let xHat := minimaxMaximizer hX_ne hX_closed hρ hdx hconc_X
  let L₁ : ℝ := max L ρ
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le hρ (le_max_right L ρ)
  let s : ℝ := minimaxFastScale ρ L; let μ : ℝ := minimaxContractionFactor ρ L
  let t : ℝ := minimaxSlowScale ρ L; let Lfg : ℝ := minimaxCoupledLip ρ L
  have hs_pos : 0 < s := by dsimp only [s]; rw [minimaxFastScale_def]; positivity
  have ht_pos : 0 < t := by dsimp only [t]; rw [minimaxSlowScale_def]; positivity
  have hLfg_pos : 0 < Lfg := by dsimp only [Lfg]; rw [minimaxCoupledLip_def]; positivity
  let f : E₁ → E₂ → E₁ := fun u v ↦ u + s • gx u v
  let g : E₁ → E₂ → E₂ := fun u v ↦ v - t • gy u v
  have hlip_x₁ : ∀ x₁ x₂ y₁ y₂, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L₁ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
    fun x₁ x₂ y₁ y₂ ↦ (hlip_x x₁ x₂ y₁ y₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left L ρ) (by positivity))
  have hlip_y₁ : ∀ x₁ x₂ y₁ y₂, ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ L₁ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
    fun x₁ x₂ y₁ y₂ ↦ (hlip_y x₁ x₂ y₁ y₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left L ρ) (by positivity))
  have hf_contr_all : 0 ≤ μ ∧ μ < 1 ∧ ∀ x₁ x₂ v, ‖f x₁ v - f x₂ v‖ ≤ μ * ‖x₁ - x₂‖ := by
    have hmono : ∀ v, IsStronglyMonotoneOperator ρ (fun u ↦ -gx u v) := fun v x₁ x₂ ↦ by
      have hsc := Optimization.mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn
        (hconc v) (mem_univ x₁) (mem_univ x₂) (hdx x₁ v) (hdx x₂ v)
      have hinner : -⟪gx x₂ v - gx x₁ v, x₂ - x₁⟫_ℝ = ⟪-gx x₁ v - -gx x₂ v, x₁ - x₂⟫_ℝ := by
        rw [← inner_neg_left, show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, ← inner_neg_left]
        congr 1; abel
      rw [norm_sub_rev] at hsc; linarith
    have hlip_neg : ∀ v x₁ x₂, ‖(-gx x₁ v) - (-gx x₂ v)‖ ≤ L₁ * ‖x₁ - x₂‖ := fun v x₁ x₂ ↦ by
      rw [neg_sub_neg, norm_sub_rev]
      simpa only [sub_self, norm_zero, add_zero] using hlip_x₁ x₁ x₂ v v
    have hμ_lt : μ < 1 := by
      have hpos : 0 < ρ ^ 2 / L₁ ^ 2 := div_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hL₁_pos)
      dsimp only [μ, L₁] at hpos ⊢
      rw [minimaxContractionFactor_def, Real.sqrt_lt' zero_lt_one]; linarith
    refine ⟨Real.sqrt_nonneg _, hμ_lt, fun x₁ x₂ v ↦ ?_⟩
    have hv := (contraction_of_isStronglyMonotoneOperator_of_lipschitz
      hρ hL₁_pos (le_max_right L ρ) (hmono v) (hlip_neg v)).2.2 x₁ x₂
    have hsub : f x₁ v - f x₂ v = (x₁ - s • (-gx x₁ v)) - (x₂ - s • (-gx x₂ v)) := by
      dsimp only [f, s, L₁]; rw [minimaxFastScale_def, smul_neg, smul_neg]; abel
    rw [hsub]; simpa only [s, μ, L₁, minimaxContractionFactor_def, minimaxFastScale_def] using hv
  obtain ⟨hμ0, hμ1, hμ⟩ := hf_contr_all
  have hxHat_eq : projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ = xHat := by
    ext v; refine (projFixedPointMap_unique X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ ?_).symm
    exact (eq_minimaxMaximizer_iff_hilbertProjection_eq
      hX_ne hX_closed hX_conv hρ hs_pos hdx hconc_X v (xHat v)).mp rfl
  have hco := isCocoercive_minimaxEnvelopeGrad
    hX_ne hX_closed hρ hL₁_pos hdx hdy hlip_x₁ hlip_y₁ hconc_X hconv_y
  have hh : ∀ y₁ y₂, ‖g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y₁) y₁ -
      g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y₂) y₂‖ ≤ ‖y₁ - y₂‖ :=
    fun y₁ y₂ ↦ by
      rw [hxHat_eq]
      have ht_eq : t = 2 * (1 / (L₁ * (L₁ / ρ + 1))) := by
        dsimp only [t, L₁]; rw [minimaxSlowScale_def]; ring
      dsimp only [g]; rw [ht_eq]; exact nonexpansive_of_isCocoercive (by positivity) hco y₁ y₂
  have hfg_lip : ∀ x₁ x₂ y₁ y₂,
      ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤ Lfg * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
    fun x₁ x₂ y₁ y₂ ↦ by
      have hf_bd : ‖f x₁ y₁ - f x₂ y₂‖ ≤ ‖x₁ - x₂‖ + s * L₁ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
        rw [show f x₁ y₁ - f x₂ y₂ = (x₁ - x₂) + s • (gx x₁ y₁ - gx x₂ y₂) by
          dsimp only [f]; module]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_assoc]; gcongr; exact hlip_x₁ x₁ x₂ y₁ y₂
      have hg_bd : ‖g x₁ y₁ - g x₂ y₂‖ ≤ ‖y₁ - y₂‖ + t * L₁ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
        rw [show g x₁ y₁ - g x₂ y₂ = (y₁ - y₂) - t • (gy x₁ y₁ - gy x₂ y₂) by
          dsimp only [g]; module]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_assoc]; gcongr; exact hlip_y₁ x₁ x₂ y₁ y₂
      dsimp only [Lfg]; rw [minimaxCoupledLip_def]; linarith
  have hfix_iff : ∀ w, g (xHat w) w = w ↔ gy (xHat w) w = 0 := fun w ↦ by
    dsimp only [g]; rw [sub_eq_self, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left ht_pos.ne', fun h ↦ Or.inr h⟩
  have hY_ne : ∃ yStar : E₂,
      g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ yStar) yStar = yStar := by
    rw [hxHat_eq]; obtain ⟨xStar, yStar, hsp⟩ := hsaddle
    obtain ⟨rfl, hstat⟩ := (isMinimaxSaddlePoint_iff_eq_minimaxMaximizer_and_grad_eq_zero
      hX_ne hX_closed hρ hdx hdy hconc_X hconv_y xStar yStar).mp hsp
    exact ⟨yStar, (hfix_iff yStar).mpr hstat⟩
  have hx_rec' : ∀ k ω, x (k + 1) ω = GameTheory.hilbertProjection X hX_ne hX_closed.isComplete
      hX_conv (x k ω + polyStepSize (α / s) K₁ a k • (f (x k ω) (y k ω) - x k ω + (s • M k ω))) :=
    fun k ω ↦ by
      rw [hx_rec k ω]; congr 2; dsimp only [f]
      rw [add_sub_cancel_left, ← smul_add, smul_smul, polyStepSize_apply, polyStepSize_apply]
      congr 1; field_simp [hs_pos.ne']
  have hy_rec' : ∀ k ω, y (k + 1) ω = y k ω +
      polyStepSize (β / t) K₁ b k • (g (x k ω) (y k ω) - y k ω + (t • M' k ω)) :=
    fun k ω ↦ by
      rw [hy_rec k ω]; congr 1; dsimp only [g]
      rw [sub_sub_cancel_left, ← smul_neg, ← smul_add, smul_smul, polyStepSize_apply,
        polyStepSize_apply]
      congr 1; field_simp [ht_pos.ne']
  obtain ⟨⟨C₁', C₂', hC₁', hC₂', hbd⟩, hfast_ae, hy_ae, _⟩ :=
    theorem_main_projected hX_ne hX_closed hX_conv hμ0 hμ1 hμ hfg_lip
      (linear_growth_of_joint_lip hLfg_pos.le hfg_lip) hh hY_ne
      hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec' hy_rec'
      (hM_md.const_smul s) (hM'_md.const_smul t)
      (fun k ↦ (hM_L2 k).const_smul s) (fun k ↦ (hM'_L2 k).const_smul t)
      (condExp_norm_sq_smul_le hM_L2 hM'_L2 hvar s t) hK₁_ge
  simp_rw [hxHat_eq] at hbd hfast_ae hy_ae
  have hxHat_cont := continuous_minimaxMaximizer hX_ne hX_closed hρ
    (le_trans hL (le_max_left L ρ)) hdx hlip_x₁ hconc_X
  have hsaddle_ae : ∀ᵐ ω ∂P, ∃ xStar yStar, IsMinimaxSaddlePoint X H xStar yStar ∧
      Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar) := by
    filter_upwards [hfast_ae, hy_ae] with ω hfast ⟨yStar, hfix, hy_lim⟩
    have hsp := (isMinimaxSaddlePoint_iff_eq_minimaxMaximizer_and_grad_eq_zero
      hX_ne hX_closed hρ hdx hdy hconc_X hconv_y (xHat yStar) yStar).mpr
      ⟨rfl, (hfix_iff yStar).mp hfix⟩
    have hx_lim : Tendsto (fun k ↦ x k ω) atTop (𝓝 (xHat yStar)) := by
      dsimp only [xHat] at hfast ⊢
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
        (tendsto_zero_iff_norm_tendsto_zero.mpr hfast).add ((hxHat_cont.tendsto yStar).comp hy_lim)
    exact ⟨xHat yStar, yStar, hsp, hx_lim, hy_lim⟩
  have hgy_bound : ∀ k : ℕ,
      ∫ ω, ‖gy (xHat (y k ω)) (y k ω)‖ ^ 2 ∂P ≤ (C₂' / t ^ 2) / ((k : ℝ) + 1) ^ (1 - b) :=
    fun k ↦ by
      have hgy_sq : ∀ w, ‖gy (xHat w) w‖ ^ 2 = (1 / t ^ 2) * ‖g (xHat w) w - w‖ ^ 2 := fun w ↦ by
        dsimp only [g]
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
        field_simp [ht_pos.ne']
      simp_rw [hgy_sq]; rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hbd k).2 (by positivity)).trans_eq (by ring)
  refine ⟨⟨C₁', C₂' / t ^ 2, hC₁', by positivity, fun k ↦ ⟨(hbd k).1, ?_, hgy_bound k⟩⟩,
    hsaddle_ae, ?_⟩
  · simp_rw [norm_fderiv_minimaxEnvelope hX_ne hX_closed hρ hL hdx hdy hlip_x hlip_y hconc_X]
    exact hgy_bound k
  · filter_upwards [hsaddle_ae] with ω ⟨xStar, yStar, hsp, hx_lim, hy_lim⟩
    have hdist_lim := tendsto_iff_dist_tendsto_zero.mp (hx_lim.prodMk_nhds hy_lim)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_lim
      (fun _ ↦ Metric.infDist_nonneg) (fun _ ↦ Metric.infDist_le_dist_of_mem hsp)

/-- Optimal-rate minimax TTSGDA specialization with `a = 1 / 2 + (66 / 100) * ε` and
`b = 3 / 4 + ε` (`0 < ε < 1 / 4`), matching the step-size exponents in `\label{coro:minimax}`. -/
theorem corollary_minimax_optimal_66 {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [ProperSpace E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ρ L c₂ : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ H x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hlip_y : ∀ x₁ x₂ y₁ y₂, ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hconc : ∀ y, StrongConcaveOn univ ρ (fun x ↦ H x y))
    (hconv_y : ∀ x ∈ X, ConvexOn ℝ univ (fun y ↦ H x y))
    (hsaddle : ∃ xStar yStar, IsMinimaxSaddlePoint X H xStar yStar)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    {ε α β K₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < α / minimaxFastScale ρ L) (hα1 : α / minimaxFastScale ρ L ≤ 1 / 2)
    (hβ0 : 0 < β / minimaxSlowScale ρ L) (hβ1 : β / minimaxSlowScale ρ L ≤ 1 / 2)
    (hβ2α3 : (β / minimaxSlowScale ρ L) ^ 2 ≤ (α / minimaxFastScale ρ L) ^ 3)
    (hK₁ : 1 ≤ K₁)
    (hβα : 2 * (minimaxCoupledLip ρ L) ^ 2 * (β / minimaxSlowScale ρ L) ≤
      (1 - minimaxContractionFactor ρ L) * (α / minimaxFastScale ρ L))
    (hK₁_ge : max ((2 * (1 / 2 + (66 / 100) * ε) /
        ((1 - minimaxContractionFactor ρ L) * (α / minimaxFastScale ρ L))) ^
        (1 / (1 - (1 / 2 + (66 / 100) * ε))))
      ((2 * (3 / 4 + ε) / (β / minimaxSlowScale ρ L)) ^ (1 / (1 - (3 / 4 + ε)))) ≤ K₁)
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = GameTheory.hilbertProjection X hX_ne hX_closed.isComplete
      hX_conv (x k ω + polyStepSize α K₁ (1 / 2 + (66 / 100) * ε) k •
        (gx (x k ω) (y k ω) + M k ω)))
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω +
      polyStepSize β K₁ (3 / 4 + ε) k • (-gy (x k ω) (y k ω) + M' k ω))
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) :
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - minimaxMaximizer hX_ne hX_closed hρ hdx
          (fun w ↦ strongConcaveOn_restrict hX_conv (hconc w)) (y k ω)‖ ^ 2 ∂P ≤
        C₁ / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
      ∫ ω, ‖fderiv ℝ (minimaxEnvelope X H) (y k ω)‖ ^ 2 ∂P ≤
        C₂ / ((k : ℝ) + 1) ^ (1 / 4 - ε) ∧
      ∫ ω, ‖gy (minimaxMaximizer hX_ne hX_closed hρ hdx
          (fun w ↦ strongConcaveOn_restrict hX_conv (hconc w)) (y k ω)) (y k ω)‖ ^ 2 ∂P ≤
        C₂ / ((k : ℝ) + 1) ^ (1 / 4 - ε)) ∧
    (∀ᵐ ω ∂P, ∃ xStar yStar, IsMinimaxSaddlePoint X H xStar yStar ∧
      Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ Metric.infDist (x k ω, y k ω) {p : E₁ × E₂ | IsMinimaxSaddlePoint X H p.1 p.2})
      atTop (𝓝 0) := by
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, hsaddle_ae, hdist_ae⟩ :=
    minimax_ttsgda_convergence hX_ne hX_closed hX_conv hρ hL hdx hdy hlip_x hlip_y hconc hconv_y
      hsaddle (isMainStepSize_optimal_66 hε0 hε1 hα0 hα1 hβ0 hβ1 hβ2α3 hK₁)
      hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hK₁_ge
  have h14 : 1 - (3 / 4 + ε) = 1 / 4 - ε := by ring
  refine ⟨⟨C₁, C₂, hC₁, hC₂, fun k ↦ ⟨rate_half_le_of_le hC₁.le (by linarith)
    (fun j ↦ (hbd j).1) k, ?_, ?_⟩⟩, hsaddle_ae, hdist_ae⟩
  · simpa only [h14] using (hbd k).2.1
  · simpa only [h14] using (hbd k).2.2

/-- **Corollary `\label{coro:minimax}` (existential step-size form)**: for any `0 < ε < 1 / 4`,
there exist step-size parameters `α > 0`, `β > 0`, and `K₁ ≥ 1` (depending only on `(ρ, L, ε)`)
such that for every probability space, `L²` initialization, and bounded-variance
martingale-difference noise sequence, projected TTSGDA achieves
`𝔼[‖x_k - xHat(y_k)‖^2] ≤ O(1 / (k + 1)^(1 / 2))`,
`𝔼[‖∇Φ_X(y_k)‖^2] ≤ O(1 / (k + 1)^(1 / 4 - ε))`, and almost-sure convergence to a saddle point
of `H` on `X × E₂`. -/
theorem corollary_minimax {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [ProperSpace E₂]
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {H : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ H x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ H x y') (innerSL ℝ (gy x y)) y)
    (hlip_x : ∀ x₁ x₂ y₁ y₂, ‖gx x₁ y₁ - gx x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hlip_y : ∀ x₁ x₂ y₁ y₂, ‖gy x₁ y₁ - gy x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hconc : ∀ y, StrongConcaveOn univ ρ (fun x ↦ H x y))
    (hconv_y : ∀ x ∈ X, ConvexOn ℝ univ (fun y ↦ H x y))
    (hsaddle : ∃ xStar yStar, IsMinimaxSaddlePoint X H xStar yStar)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ α β K₁ : ℝ, 0 < α ∧ 0 < β ∧ 1 ≤ K₁ ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} {c₂ : ℝ} {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂}
        {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂},
        StronglyMeasurable[ℱ 0] (x 0) → MemLp (x 0) 2 P →
        StronglyMeasurable[ℱ 0] (y 0) → MemLp (y 0) 2 P →
        (∀ k ω, x (k + 1) ω = GameTheory.hilbertProjection X hX_ne hX_closed.isComplete
          hX_conv (x k ω + polyStepSize α K₁ (1 / 2 + (66 / 100) * ε) k •
            (gx (x k ω) (y k ω) + M k ω))) →
        (∀ k ω, y (k + 1) ω = y k ω +
          polyStepSize β K₁ (3 / 4 + ε) k • (-gy (x k ω) (y k ω) + M' k ω)) →
        IsMartingaleDifference M ℱ P → IsMartingaleDifference M' ℱ P →
        (∀ k, MemLp (M k) 2 P) → (∀ k, MemLp (M' k) 2 P) →
        (∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) →
        (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ k : ℕ,
          ∫ ω, ‖x k ω - minimaxMaximizer hX_ne hX_closed hρ hdx
              (fun w ↦ strongConcaveOn_restrict hX_conv (hconc w)) (y k ω)‖ ^ 2 ∂P ≤
            C₁ / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
          ∫ ω, ‖fderiv ℝ (minimaxEnvelope X H) (y k ω)‖ ^ 2 ∂P ≤
            C₂ / ((k : ℝ) + 1) ^ (1 / 4 - ε) ∧
          ∫ ω, ‖gy (minimaxMaximizer hX_ne hX_closed hρ hdx
              (fun w ↦ strongConcaveOn_restrict hX_conv (hconc w)) (y k ω)) (y k ω)‖ ^ 2 ∂P ≤
            C₂ / ((k : ℝ) + 1) ^ (1 / 4 - ε)) ∧
        (∀ᵐ ω ∂P, ∃ xStar yStar, IsMinimaxSaddlePoint X H xStar yStar ∧
          Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
        ∀ᵐ ω ∂P, Tendsto
          (fun k ↦ Metric.infDist (x k ω, y k ω) {p : E₁ × E₂ | IsMinimaxSaddlePoint X H p.1 p.2})
          atTop (𝓝 0) := by
  let L₁ : ℝ := max L ρ
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le hρ (le_max_right L ρ)
  have hs_pos : 0 < minimaxFastScale ρ L := by rw [minimaxFastScale_def]; positivity
  have ht_pos : 0 < minimaxSlowScale ρ L := by rw [minimaxSlowScale_def]; positivity
  have hLfg_pos : 0 < minimaxCoupledLip ρ L := by rw [minimaxCoupledLip_def]; positivity
  have hμ_lt : minimaxContractionFactor ρ L < 1 := by
    have hfrac_pos : 0 < ρ ^ 2 / L₁ ^ 2 := div_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hL₁_pos)
    have hfrac_le : ρ ^ 2 / L₁ ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hL₁_pos)]; exact pow_le_pow_left₀ hρ.le (le_max_right L ρ) 2
    dsimp only [L₁] at hfrac_pos hfrac_le
    rw [minimaxContractionFactor_def, Real.sqrt_lt' zero_lt_one]; linarith
  obtain ⟨α, β, K₁, hα, hβ, hK₁, hstep, hβα, hK₁_ge⟩ :=
    exists_rescaled_optimal_params (a := 1 / 2 + (66 / 100) * ε) (b := 3 / 4 + ε)
      hs_pos ht_pos hμ_lt hLfg_pos (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨α, β, K₁, hα, hβ, hK₁,
    fun hx_m0 hx_L2 hy_m0 hy_L2 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar ↦ ?_⟩
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, hsaddle_ae, hdist_ae⟩ :=
    minimax_ttsgda_convergence (a := 1 / 2 + (66 / 100) * ε) (b := 3 / 4 + ε)
      hX_ne hX_closed hX_conv hρ hL hdx hdy hlip_x hlip_y hconc hconv_y
      hsaddle hstep hβα hx_m0 hx_L2 hy_m0 hy_L2 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
      hvar hK₁_ge
  have h14 : 1 - (3 / 4 + ε) = 1 / 4 - ε := by ring
  refine ⟨⟨C₁, C₂, hC₁, hC₂, fun k ↦ ⟨rate_half_le_of_le hC₁.le (by linarith)
    (fun j ↦ (hbd j).1) k, ?_, ?_⟩⟩, hsaddle_ae, hdist_ae⟩
  · simpa only [h14] using (hbd k).2.1
  · simpa only [h14] using (hbd k).2.2

end MinimaxConvergence

/-! ### 4. Nontrivial Non-Vacuity Witness -/

section Witness

private lemma hasFDerivAt_real_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasFDerivAt f (innerSL ℝ f') x := by
  have heq : (ContinuousLinearMap.id ℝ ℝ).smulRight f' = innerSL ℝ f' := by
    ext; simp [innerSL_apply_apply]
  rw [← heq]; exact h.hasFDerivAt

private def witnessSet : Set ℝ := Set.Icc (-1 : ℝ) 1

private lemma witnessSet_nonempty : witnessSet.Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩⟩

private lemma witnessSet_closed : IsClosed witnessSet := isClosed_Icc

private lemma witnessSet_convex : Convex ℝ witnessSet := convex_Icc (-1 : ℝ) 1

private lemma witnessSet_bounded : Bornology.IsBounded witnessSet :=
  Metric.isBounded_Icc (-1 : ℝ) 1

private noncomputable def witnessObj (u v : ℝ) : ℝ := -(1 / 2 : ℝ) * u ^ 2 + u * v

private def witnessGx (u v : ℝ) : ℝ := -u + v

private def witnessGy (u _ : ℝ) : ℝ := u

private lemma witnessObj_hasFDerivAt_x (u v : ℝ) :
    HasFDerivAt (fun u' ↦ witnessObj u' v) (innerSL ℝ (witnessGx u v)) u := by
  have h1 : HasDerivAt (fun u' : ℝ ↦ -(1 / 2 : ℝ) * (u' * u') + u' * v)
      (-(1 / 2 : ℝ) * (1 * u + u * 1) + 1 * v) u :=
    (((hasDerivAt_id u).mul (hasDerivAt_id u)).const_mul (-(1 / 2 : ℝ))).add
      ((hasDerivAt_id u).mul_const v)
  have heq : (fun u' : ℝ ↦ -(1 / 2 : ℝ) * (u' * u') + u' * v) = (fun u' ↦ witnessObj u' v) := by
    ext u'; dsimp only [witnessObj]; ring
  rw [heq, show -(1 / 2 : ℝ) * (1 * u + u * 1) + 1 * v = witnessGx u v by
    dsimp only [witnessGx]; ring] at h1
  exact hasFDerivAt_real_of_hasDerivAt h1

private lemma witnessObj_hasFDerivAt_y (u v : ℝ) :
    HasFDerivAt (fun v' ↦ witnessObj u v') (innerSL ℝ (witnessGy u v)) v := by
  have h1 : HasDerivAt (fun v' : ℝ ↦ -(1 / 2 : ℝ) * u ^ 2 + u * v') (0 + u * 1) v :=
    (hasDerivAt_const v (-(1 / 2 : ℝ) * u ^ 2)).add ((hasDerivAt_id v).const_mul u)
  rw [show (0 : ℝ) + u * 1 = witnessGy u v by dsimp only [witnessGy]; ring] at h1
  exact hasFDerivAt_real_of_hasDerivAt h1

private lemma witnessGx_lip (x₁ x₂ y₁ y₂ : ℝ) :
    ‖witnessGx x₁ y₁ - witnessGx x₂ y₂‖ ≤ (1 : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  rw [show witnessGx x₁ y₁ - witnessGx x₂ y₂ = -(x₁ - x₂) + (y₁ - y₂) by
    dsimp only [witnessGx]; ring, one_mul]
  exact (norm_add_le _ _).trans (by rw [norm_neg])

private lemma witnessGy_lip (x₁ x₂ y₁ y₂ : ℝ) :
    ‖witnessGy x₁ y₁ - witnessGy x₂ y₂‖ ≤ (1 : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  dsimp only [witnessGy]; linarith [norm_nonneg (y₁ - y₂)]

private lemma witnessObj_strongConcave (v : ℝ) :
    StrongConcaveOn univ (1 : ℝ) (fun u ↦ witnessObj u v) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b _ _ hab ↦ ?_⟩
  dsimp only [witnessObj]; simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hid : -(1 / 2 : ℝ) * (a * u₁ + b * u₂) ^ 2 + (a * u₁ + b * u₂) * v -
      (a * (-(1 / 2 : ℝ) * u₁ ^ 2 + u₁ * v) + b * (-(1 / 2 : ℝ) * u₂ ^ 2 + u₂ * v) +
        (1 : ℝ) / 2 * (a * b * (u₁ - u₂) ^ 2)) =
      ((1 / 2 : ℝ) * (a * u₁ ^ 2 + b * u₂ ^ 2)) * (1 - (a + b)) := by ring
  rw [hab, sub_self, mul_zero] at hid; linarith only [hid]

private lemma witnessObj_convex_y :
    ∀ u ∈ witnessSet, ConvexOn ℝ univ (fun v ↦ witnessObj u v) := fun u _ ↦ by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b _ _ hab ↦ ?_⟩
  dsimp only [witnessObj]; simp only [smul_eq_mul]
  have hid : -(1 / 2 : ℝ) * u ^ 2 + u * (a * v₁ + b * v₂) -
      (a * (-(1 / 2 : ℝ) * u ^ 2 + u * v₁) + b * (-(1 / 2 : ℝ) * u ^ 2 + u * v₂)) =
      -(1 / 2 : ℝ) * u ^ 2 * (1 - (a + b)) := by ring
  rw [hab, sub_self, mul_zero] at hid; linarith only [hid]

private lemma witnessObj_saddle : IsMinimaxSaddlePoint witnessSet witnessObj 0 0 :=
  ⟨⟨by norm_num, by norm_num⟩,
    fun u _ ↦ by dsimp only [witnessObj]; have hsq := sq_nonneg u; linarith only [hsq],
    fun v ↦ by dsimp only [witnessObj]; norm_num⟩

private lemma witnessObj_minimaxMaximizer_eq (v : ℝ) :
    minimaxMaximizer witnessSet_nonempty witnessSet_closed zero_lt_one witnessObj_hasFDerivAt_x
      (fun w ↦ strongConcaveOn_restrict witnessSet_convex (witnessObj_strongConcave w)) v =
      max (-1) (min 1 v) := by
  symm
  refine minimaxMaximizer_eq_of_isMaxOn witnessSet_nonempty witnessSet_closed zero_lt_one
    witnessObj_hasFDerivAt_x _
    ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 v)⟩ fun u hu ↦ ?_
  change -(1 / 2 : ℝ) * u ^ 2 + u * v ≤
    -(1 / 2 : ℝ) * (max (-1) (min 1 v)) ^ 2 + (max (-1) (min 1 v)) * v
  have hu_lo : -1 ≤ u := hu.1
  have hu_hi : u ≤ 1 := hu.2
  rcases le_total 1 v with hv1 | hv1
  · rw [min_eq_left hv1, show max (-1 : ℝ) 1 = 1 by norm_num, ← sub_nonneg,
      show -(1 / 2 : ℝ) * 1 ^ 2 + 1 * v - (-(1 / 2 : ℝ) * u ^ 2 + u * v) =
        (1 / 2 : ℝ) * (u - 1) ^ 2 + (1 - u) * (v - 1) by ring]
    exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hu_hi) (sub_nonneg.mpr hv1))
  · rcases le_total v (-1) with hv2 | hv2
    · rw [min_eq_right hv1, max_eq_left hv2, ← sub_nonneg,
        show -(1 / 2 : ℝ) * (-1 : ℝ) ^ 2 + (-1 : ℝ) * v - (-(1 / 2 : ℝ) * u ^ 2 + u * v) =
          (1 / 2 : ℝ) * (u + 1) ^ 2 + (u + 1) * (-1 - v) by ring]
      exact add_nonneg (by positivity)
        (mul_nonneg (by linarith only [hu_lo]) (by linarith only [hv2]))
    · rw [min_eq_right hv1, max_eq_right hv2, ← sub_nonneg,
        show -(1 / 2 : ℝ) * v ^ 2 + v * v - (-(1 / 2 : ℝ) * u ^ 2 + u * v) =
          (1 / 2 : ℝ) * (u - v) ^ 2 by ring]
      positivity

private noncomputable def minimaxWitnessSeq (d : ℕ → Bool → ℝ) (α β K₁ a b : ℝ) :
    ℕ → Bool → ℝ × ℝ
  | 0, _ => (2, 1)
  | k + 1, ω =>
    let xy := minimaxWitnessSeq d α β K₁ a b k ω
    (GameTheory.hilbertProjection witnessSet witnessSet_nonempty witnessSet_closed.isComplete
        witnessSet_convex (xy.1 + polyStepSize α K₁ a k • (witnessGx xy.1 xy.2 + d k ω)),
     xy.2 + polyStepSize β K₁ b k • (-witnessGy xy.1 xy.2 + d k ω))

private lemma witness_condExp_var_le {P : Measure Bool} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool)} {d x y : ℕ → Bool → ℝ}
    (hd_false : d 0 false = -1) (hd_true : d 0 true = 1)
    (hd_succ : ∀ m ω, d (m + 1) ω = 0) (k : ℕ) :
    P[fun ω ↦ ‖d k ω‖ ^ 2 + ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ (2 : ℝ) * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := by
  have hpt : (fun ω ↦ ‖d k ω‖ ^ 2 + ‖d k ω‖ ^ 2) ≤ fun _ ↦ (2 : ℝ) := fun ω ↦ by
    dsimp only
    cases k with
    | zero => cases ω <;> [rw [hd_false]; rw [hd_true]] <;> norm_num
    | succ m => rw [hd_succ m ω]; norm_num
  filter_upwards [condExp_mono Integrable.of_finite Integrable.of_finite (ae_of_all _ hpt)]
    with ω hω
  rw [condExp_const (ℱ.le k) (2 : ℝ)] at hω
  have hx2 := sq_nonneg ‖x k ω‖
  have hy2 := sq_nonneg ‖y k ω‖
  linarith only [hω, hx2, hy2]

/-- Non-vacuity witness instantiating `corollary_minimax` on `E₁ = E₂ = ℝ`, `X = [-1, 1]`,
`H(x, y) = -(1 / 2) * x ^ 2 + x * y` (unique saddle point `(0, 0)`), fair-coin Rademacher
martingale-difference noise (`M ≠ 0`, `M' ≠ 0`), `x 0 = 2 ∉ X`, `y 0 = 1`, and `ε = 1 / 8`. -/
theorem exists_nontrivial_minimax_convergent :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : Set ℝ) (H : ℝ → ℝ → ℝ) (M M' : ℕ → Bool → ℝ)
      (x y : ℕ → Bool → ℝ) (C₁ C₂ : ℝ),
      IsProbabilityMeasure P ∧ IsClosed X ∧ Convex ℝ X ∧ Bornology.IsBounded X ∧
      IsMartingaleDifference M ℱ P ∧ IsMartingaleDifference M' ℱ P ∧
      M ≠ 0 ∧ M' ≠ 0 ∧ x 0 true ∉ X ∧ y 0 true = 1 ∧
      IsMinimaxSaddlePoint X H 0 0 ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ k : ℕ, ∫ ω, ‖x k ω - max (-1) (min 1 (y k ω))‖ ^ 2 ∂P ≤
          C₁ / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
        ∫ ω, ‖fderiv ℝ (minimaxEnvelope X H) (y k ω)‖ ^ 2 ∂P ≤
          C₂ / ((k : ℝ) + 1) ^ (1 / 8 : ℝ) ∧
        ∫ ω, ‖max (-1) (min 1 (y k ω))‖ ^ 2 ∂P ≤ C₂ / ((k : ℝ) + 1) ^ (1 / 8 : ℝ)) ∧
      (∀ᵐ ω ∂P, ∃ xStar yStar, IsMinimaxSaddlePoint X H xStar yStar ∧
        Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) := by
  obtain ⟨P, ℱ, d, hP, hd_md, hd_false, hd_true, hd_succ, _⟩ :=
    MeasureTheory.exists_nontrivial_isMartingaleDifference_bool
  obtain ⟨α, β, K₁, _, _, _, hcoro⟩ := corollary_minimax
    witnessSet_nonempty witnessSet_closed witnessSet_convex zero_lt_one zero_le_one
    witnessObj_hasFDerivAt_x witnessObj_hasFDerivAt_y witnessGx_lip witnessGy_lip
    witnessObj_strongConcave witnessObj_convex_y ⟨0, 0, witnessObj_saddle⟩
    (ε := 1 / 8) (by norm_num) (by norm_num)
  let seq := minimaxWitnessSeq d α β K₁ (1 / 2 + (66 / 100) * (1 / 8)) (3 / 4 + (1 / 8 : ℝ))
  let x : ℕ → Bool → ℝ := fun k ω ↦ (seq k ω).1
  let y : ℕ → Bool → ℝ := fun k ω ↦ (seq k ω).2
  obtain ⟨⟨C₁, C₂, hC₁, hC₂, hbd⟩, hsaddle_ae, _⟩ := hcoro (P := P) (ℱ := ℱ) (c₂ := 2)
    (x := x) (y := y) (M := d) (M' := d)
    (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (x 0)) (memLp_const 2)
    (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (y 0)) (memLp_const 1)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hd_md hd_md (fun _ ↦ MemLp.of_discrete) (fun _ ↦ MemLp.of_discrete)
    (witness_condExp_var_le hd_false hd_true hd_succ)
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_fun h0 0) true; rw [hd_true] at h; norm_num at h
  have hx0_not_mem : x 0 true ∉ witnessSet := by
    change (2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 → False; norm_num
  have h18 : (1 / 4 : ℝ) - (1 / 8 : ℝ) = 1 / 8 := by norm_num
  refine ⟨P, ℱ, witnessSet, witnessObj, d, d, x, y, C₁, C₂, hP, witnessSet_closed,
    witnessSet_convex, witnessSet_bounded, hd_md, hd_md, hd_ne, hd_ne, hx0_not_mem, rfl,
    witnessObj_saddle, hC₁, hC₂, fun k ↦ ?_, hsaddle_ae⟩
  obtain ⟨hbd1, hbd2, hbd3⟩ := hbd k
  refine ⟨?_, ?_, ?_⟩
  · simpa only [witnessObj_minimaxMaximizer_eq] using hbd1
  · simpa only [h18] using hbd2
  · dsimp only [witnessGy] at hbd3
    simpa only [witnessObj_minimaxMaximizer_eq, h18] using hbd3

end Witness

end Papers.arxiv_2501_10806
