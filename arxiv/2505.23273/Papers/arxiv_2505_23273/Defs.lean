/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WirtingerMeanValue
public import PaperLib.Optimization.VariationalAnalysis.HuberCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Robust Sparse Phase Retrieval via Huber Loss and $\ell_{1/2}$ Regularization: Preliminaries

This module formalizes the foundational objects and preliminary variational-analytic and
Wirtinger-calculus results for robust sparse phase retrieval over real and complex Euclidean spaces
`EuclideanSpace 𝕜 (Fin p)` (`[RCLike 𝕜]`):

1. **Scaled Huber loss (`huberScore`) and clamped derivative (`huberScoreDeriv`)**: algebraic
   scaling bridge to `VariationalAnalysis.huberLoss` and `VariationalAnalysis.huberDeriv`,
   piecewise quadratic/linear regime formulas, radial lower and upper envelopes, `1`-Lipschitz
   derivative bounds, $C^1$ regularity, convexity, Bregman nonnegativity, and piecewise $C^\infty$
   smoothness away from the knots `±α`.
2. **Phase retrieval model and $\ell_{1/2}$-regularized Huber objective**: noisy quadratic
   intensity measurements `prMeasurement`, the $\ell_{1/2}$ quasi-norm power `halfNormPow` (with
   the embedding inequality `Real.sqrt ‖x‖ ≤ halfNormPow x`), empirical Huber phase retrieval loss
   `huberPRLoss`, regularized objective `huberPRObjective`, and coordinate support, $\ell_0$
   sparsity, and minimum nonzero entry magnitude (`signalSupport`, `l0Norm`, `minNonzeroMag`).
3. **Wirtinger conjugate coordinates and integral Taylor identity**: coordinatewise conjugation
   `conjVec`, Riesz Wirtinger column components `wirtingerGradHol` and `wirtingerGradAnti`, the
   first-order integral Taylor expansion on `EuclideanSpace ℂ (Fin d)` (both real-part and exact
   complex forms), and a counterexample refuting the swapped block ordering printed in the source
   preliminaries.
4. **Limiting subdifferential sum-and-scaling calculus and Fermat optimality**: positive scalar
   homogeneity of Fréchet and Mordukhovich subdifferentials, the exact $C^1$-plus-scaled-nonsmooth
   sum rule, and local-minimizer stationarity.
5. **Semialgebraic Kurdyka–Łojasiewicz property with rational exponent**: upgrading real
   Łojasiewicz exponents to rational KL exponents `ϱ : ℚ` with `(ϱ : ℝ) ∈ [0, 1)` on both
   `Fin d → ℝ` and `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `Papers.«arxiv-2505.23273».huberScore`, `Papers.«arxiv-2505.23273».huberScoreDeriv`
* `Papers.«arxiv-2505.23273».mul_abs_sub_sq_div_two_le_huberScore`,
  `Papers.«arxiv-2505.23273».huberScore_le_mul_abs`,
  `Papers.«arxiv-2505.23273».huberScore_le_sq_div_two`,
  `Papers.«arxiv-2505.23273».abs_huberScoreDeriv_le`,
  `Papers.«arxiv-2505.23273».abs_huberScoreDeriv_sub_le`,
  `Papers.«arxiv-2505.23273».lipschitzWith_one_huberScoreDeriv`
* `Papers.«arxiv-2505.23273».hasDerivAt_huberScore`,
  `Papers.«arxiv-2505.23273».contDiff_one_huberScore`,
  `Papers.«arxiv-2505.23273».convexOn_huberScore`,
  `Papers.«arxiv-2505.23273».bregman_huberScore_nonneg`
* `Papers.«arxiv-2505.23273».prMeasurement`, `Papers.«arxiv-2505.23273».halfNormPow`,
  `Papers.«arxiv-2505.23273».huberPRLoss`, `Papers.«arxiv-2505.23273».huberPRObjective`,
  `Papers.«arxiv-2505.23273».sqrt_norm_le_halfNormPow`,
  `Papers.«arxiv-2505.23273».mul_sqrt_norm_le_huberPRObjective`
* `Papers.«arxiv-2505.23273».signalSupport`, `Papers.«arxiv-2505.23273».l0Norm`,
  `Papers.«arxiv-2505.23273».minNonzeroMag`
* `Papers.«arxiv-2505.23273».conjVec`, `Papers.«arxiv-2505.23273».wirtingerGradHol`,
  `Papers.«arxiv-2505.23273».wirtingerGradAnti`,
  `Papers.«arxiv-2505.23273».wirtinger_integral_taylor_eq`,
  `Papers.«arxiv-2505.23273».wirtinger_integral_taylor_complex_eq`,
  `Papers.«arxiv-2505.23273».not_wirtinger_integral_taylor_swapped_order`
* `Papers.«arxiv-2505.23273».mem_frechetSubdiff_smul_iff`,
  `Papers.«arxiv-2505.23273».mem_limitingSubdiff_smul_iff`,
  `Papers.«arxiv-2505.23273».limitingSubdiff_add_smul_eq`,
  `Papers.«arxiv-2505.23273».zero_mem_fderiv_add_smul_limitingSubdiff_of_isLocalMin`
* `Papers.«arxiv-2505.23273».exists_rat_exponent_subdiffKL_of_isSemialgebraicEReal`,
  `Papers.«arxiv-2505.23273».exists_rat_exponent_subdiffKL_euclidean_of_isSemialgebraicEReal`

## Source correspondence

Anchored to `IP2025.tex` (Sections 1–2, lines 373–545, and line 599):

* `\label{pr}` (line 378): `prMeasurement`, `prMeasurement_def`, `prMeasurement_apply`.
* `\label{min-HPR}` (lines 426–436, 464): `huberScore`, `halfNormPow`, `huberPRLoss`,
  `huberPRObjective`, `signalSupport`, `l0Norm`, `minNonzeroMag`, and associated bounds.
* `\label{hd-Lip}` (lines 466–470): `huberScoreDeriv`, `abs_huberScoreDeriv_le`,
  `abs_huberScoreDeriv_sub_le`, `lipschitzWith_one_huberScoreDeriv`.
* `\label{huber-ulb}` (line 599): `mul_abs_sub_sq_div_two_le_huberScore`,
  `huberScore_le_mul_abs`, `huberScore_le_sq_div_two`.
* `\label{mvt-com}` (lines 494–501, 858–862): `conjVec`, `wirtingerGradHol`, `wirtingerGradAnti`,
  `inner_wirtingerGradHol_eq_conjWirtingerDeriv`,
  `inner_conjVec_wirtingerGradAnti_eq_wirtingerDeriv`, `wirtinger_integral_taylor_eq`,
  `wirtinger_integral_taylor_complex_eq`, `not_wirtinger_integral_taylor_swapped_order`.
* `\label{opt-diff}` (lines 514–520): `mem_frechetSubdiff_smul_iff`,
  `mem_limitingSubdiff_smul_iff`, `limitingSubdiff_add_smul_eq`,
  `zero_mem_fderiv_add_smul_limitingSubdiff_of_isLocalMin`.
* `\label{semialg-prop}` (lines 541–543):
  `exists_rat_exponent_subdiffKL_of_isSemialgebraicEReal`,
  `exists_rat_exponent_subdiffKL_euclidean_of_isSemialgebraicEReal`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology NNReal

namespace Papers.arxiv_2505_23273

/-! ### 1. Scaled Huber Score and Clamped Derivative -/

section HuberScore

/-- The scaled Huber loss $h_\alpha(u)$, equal to $u^2 / 2$ when $|u| \le \alpha$ and
$\alpha |u| - \alpha^2 / 2$ when $|u| > \alpha$. -/
noncomputable def huberScore (α u : ℝ) : ℝ :=
  if |u| ≤ α then u ^ 2 / 2 else α * |u| - α ^ 2 / 2

/-- The clamped derivative $h'_\alpha(u) = \min(\max(u, -\alpha), \alpha)$ of `huberScore α`. -/
noncomputable def huberScoreDeriv (α u : ℝ) : ℝ :=
  min (max u (-α)) α

/-- Definitional unfolding of `huberScore`. -/
theorem huberScore_def (α u : ℝ) :
    huberScore α u = if |u| ≤ α then u ^ 2 / 2 else α * |u| - α ^ 2 / 2 := rfl

/-- Definitional unfolding of `huberScoreDeriv`. -/
theorem huberScoreDeriv_def (α u : ℝ) :
    huberScoreDeriv α u = min (max u (-α)) α := rfl

@[simp, grind =]
theorem huberScore_of_abs_le {α u : ℝ} (h : |u| ≤ α) : huberScore α u = u ^ 2 / 2 := by
  simp [huberScore_def, h]

/-- Linear-regime formula for `huberScore` when `α < |u|`. -/
theorem huberScore_of_lt_abs {α u : ℝ} (h : α < |u|) :
    huberScore α u = α * |u| - α ^ 2 / 2 := by
  simp [huberScore_def, not_le.2 h]

/-- For `0 < α`, `huberScore α u` equals `α * VariationalAnalysis.huberLoss α u`. -/
theorem huberScore_eq_mul_huberLoss {α : ℝ} (hα : 0 < α) (u : ℝ) :
    huberScore α u = α * VariationalAnalysis.huberLoss α u := by
  by_cases h : |u| ≤ α
  · rw [huberScore_of_abs_le h, VariationalAnalysis.huberLoss_of_abs_le h]
    field_simp [hα.ne']
  · have hlt : α < |u| := lt_of_not_ge h
    rw [huberScore_of_lt_abs hlt, VariationalAnalysis.huberLoss_of_lt_abs hlt]
    ring

@[simp, grind =]
theorem huberScoreDeriv_of_abs_le {α u : ℝ} (h : |u| ≤ α) : huberScoreDeriv α u = u := by
  obtain ⟨hl, hr⟩ := abs_le.1 h
  rw [huberScoreDeriv_def, max_eq_left hl, min_eq_left hr]

/-- Upper saturation of `huberScoreDeriv` when `α < |u|` and `0 ≤ u`. -/
theorem huberScoreDeriv_of_lt_abs_of_nonneg {α u : ℝ} (h : α < |u|) (hu : 0 ≤ u) :
    huberScoreDeriv α u = α := by
  have hlt : α < u := by rwa [abs_of_nonneg hu] at h
  rw [huberScoreDeriv_def, min_eq_right (hlt.le.trans (le_max_left u (-α)))]

/-- Lower saturation of `huberScoreDeriv` when `0 ≤ α`, `α < |u|`, and `u < 0`. -/
theorem huberScoreDeriv_of_lt_abs_of_neg {α u : ℝ} (hα : 0 ≤ α) (h : α < |u|) (hu : u < 0) :
    huberScoreDeriv α u = -α := by
  have hlt : u < -α := by rw [abs_of_neg hu] at h; linarith
  rw [huberScoreDeriv_def, max_eq_right hlt.le, min_eq_left (by linarith)]

/-- For `0 < α`, `huberScoreDeriv α u` equals `α * VariationalAnalysis.huberDeriv α u`. -/
theorem huberScoreDeriv_eq_mul_huberDeriv {α : ℝ} (hα : 0 < α) (u : ℝ) :
    huberScoreDeriv α u = α * VariationalAnalysis.huberDeriv α u := by
  by_cases h : |u| ≤ α
  · rw [huberScoreDeriv_of_abs_le h, VariationalAnalysis.huberDeriv_of_abs_le h,
      mul_div_cancel₀ _ hα.ne']
  · have hlt : α < |u| := lt_of_not_ge h
    rcases le_or_gt 0 u with hu | hu
    · rw [huberScoreDeriv_of_lt_abs_of_nonneg hlt hu,
        VariationalAnalysis.huberDeriv_of_lt_abs_of_nonneg hlt hu, mul_one]
    · rw [huberScoreDeriv_of_lt_abs_of_neg hα.le hlt hu,
        VariationalAnalysis.huberDeriv_of_lt_abs_of_neg hlt hu, mul_neg_one]

private lemma huberScore_zero_param (u : ℝ) : huberScore 0 u = 0 := by
  by_cases h : |u| ≤ 0
  · rw [huberScore_of_abs_le h, abs_nonpos_iff.1 h]; ring
  · rw [huberScore_of_lt_abs (lt_of_not_ge h)]; ring

private lemma huberScoreDeriv_zero_param (u : ℝ) : huberScoreDeriv 0 u = 0 := by
  rw [huberScoreDeriv_def, neg_zero, min_eq_right (le_max_right u 0)]

/-- Evaluation of `huberScore α` at `0` for `0 ≤ α`. -/
theorem huberScore_zero {α : ℝ} (hα : 0 ≤ α) : huberScore α 0 = 0 := by
  rw [huberScore_of_abs_le (by simpa using hα)]; ring

@[simp]
theorem huberScore_neg (α u : ℝ) : huberScore α (-u) = huberScore α u := by
  simp [huberScore_def]

/-- Nonnegativity of `huberScore α u` for `0 ≤ α`. -/
theorem huberScore_nonneg {α : ℝ} (hα : 0 ≤ α) (u : ℝ) : 0 ≤ huberScore α u := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [huberScore_zero_param]
  · rw [huberScore_eq_mul_huberLoss hα_pos u]
    exact mul_nonneg hα (VariationalAnalysis.huberLoss_nonneg hα u)

/-- Lower linear envelope `α * |u| - α ^ 2 / 2 ≤ huberScore α u` for `0 ≤ α`. -/
theorem mul_abs_sub_sq_div_two_le_huberScore {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    α * |u| - α ^ 2 / 2 ≤ huberScore α u := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [huberScore_zero_param]; norm_num
  · by_cases h : |u| ≤ α
    · rw [huberScore_of_abs_le h]
      have hdiff : u ^ 2 / 2 - (α * |u| - α ^ 2 / 2) = (|u| - α) ^ 2 / 2 := by
        rw [← sq_abs u]; ring
      linarith [div_nonneg (sq_nonneg (|u| - α)) zero_le_two, hα_pos]
    · rw [huberScore_of_lt_abs (lt_of_not_ge h)]

/-- Upper absolute-value envelope `huberScore α u ≤ α * |u|` for `0 ≤ α`. -/
theorem huberScore_le_mul_abs {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    huberScore α u ≤ α * |u| := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [huberScore_zero_param, zero_mul]
  · by_cases h : |u| ≤ α
    · rw [huberScore_of_abs_le h]
      have h1 : u ^ 2 ≤ α * |u| := by
        rw [← sq_abs u, sq]
        exact mul_le_mul_of_nonneg_right h (abs_nonneg u)
      have h2 : 0 ≤ α * |u| := mul_nonneg hα_pos.le (abs_nonneg u)
      linarith
    · rw [huberScore_of_lt_abs (lt_of_not_ge h)]
      linarith [div_nonneg (sq_nonneg α) zero_le_two]

/-- Global quadratic upper bound `huberScore α u ≤ u ^ 2 / 2` for `0 ≤ α`. -/
theorem huberScore_le_sq_div_two {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    huberScore α u ≤ u ^ 2 / 2 := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [huberScore_zero_param]; positivity
  · rw [huberScore_eq_mul_huberLoss hα_pos u]
    exact VariationalAnalysis.mul_huberLoss_le_sq_div_two hα u

/-- Evaluation of `huberScoreDeriv α` at `0` for `0 ≤ α`. -/
theorem huberScoreDeriv_zero {α : ℝ} (hα : 0 ≤ α) : huberScoreDeriv α 0 = 0 :=
  huberScoreDeriv_of_abs_le (by simpa using hα)

@[simp]
theorem huberScoreDeriv_neg {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    huberScoreDeriv α (-u) = -huberScoreDeriv α u := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp [huberScoreDeriv_zero_param]
  · rw [huberScoreDeriv_eq_mul_huberDeriv hα_pos (-u),
      huberScoreDeriv_eq_mul_huberDeriv hα_pos u,
      VariationalAnalysis.huberDeriv_neg hα u, mul_neg]

/-- Uniform bound `|huberScoreDeriv α u| ≤ α` for `0 ≤ α`. -/
theorem abs_huberScoreDeriv_le {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    |huberScoreDeriv α u| ≤ α := by
  rw [huberScoreDeriv_def, abs_le]
  exact ⟨le_min (le_max_right u (-α)) (by linarith), min_le_right _ _⟩

/-- Nonexpansiveness `|huberScoreDeriv α u - huberScoreDeriv α v| ≤ |u - v|` for `0 ≤ α`. -/
theorem abs_huberScoreDeriv_sub_le {α : ℝ} (hα : 0 ≤ α) (u v : ℝ) :
    |huberScoreDeriv α u - huberScoreDeriv α v| ≤ |u - v| := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp [huberScoreDeriv_zero_param]
  · rw [huberScoreDeriv_eq_mul_huberDeriv hα_pos u, huberScoreDeriv_eq_mul_huberDeriv hα_pos v]
    exact VariationalAnalysis.abs_mul_huberDeriv_sub_le hα u v

/-- `huberScoreDeriv α` is globally `1`-Lipschitz for `0 ≤ α`. -/
theorem lipschitzWith_one_huberScoreDeriv {α : ℝ} (hα : 0 ≤ α) :
    LipschitzWith 1 (huberScoreDeriv α) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [Real.dist_eq, one_mul] using abs_huberScoreDeriv_sub_le hα u v

/-- Everywhere differentiability of `huberScore α` with derivative `huberScoreDeriv α u` for
`0 < α`. -/
theorem hasDerivAt_huberScore {α : ℝ} (hα : 0 < α) (u : ℝ) :
    HasDerivAt (huberScore α) (huberScoreDeriv α u) u := by
  rw [show huberScore α = fun t ↦ α * VariationalAnalysis.huberLoss α t from
      funext (huberScore_eq_mul_huberLoss hα),
    huberScoreDeriv_eq_mul_huberDeriv hα u]
  exact (VariationalAnalysis.hasDerivAt_huberLoss hα u).const_mul α

@[simp]
theorem deriv_huberScore {α : ℝ} (hα : 0 < α) (u : ℝ) :
    deriv (huberScore α) u = huberScoreDeriv α u :=
  (hasDerivAt_huberScore hα u).deriv

/-- `huberScore α` is continuously differentiable ($C^1$) on `ℝ` for every `0 < α`. -/
theorem contDiff_one_huberScore {α : ℝ} (hα : 0 < α) : ContDiff ℝ 1 (huberScore α) := by
  rw [show huberScore α = fun t ↦ α * VariationalAnalysis.huberLoss α t from
      funext (huberScore_eq_mul_huberLoss hα)]
  exact contDiff_const.mul (VariationalAnalysis.contDiff_one_huberLoss hα)

/-- Continuity of `huberScore α` on `ℝ` for every `α : ℝ`. -/
@[fun_prop]
theorem continuous_huberScore (α : ℝ) : Continuous (huberScore α) := by
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · have heq : huberScore α = fun u ↦ α * |u| - α ^ 2 / 2 :=
      funext fun u ↦ huberScore_of_lt_abs (hneg.trans_le (abs_nonneg u))
    rw [heq]
    fun_prop
  · rw [show huberScore 0 = fun _ ↦ (0 : ℝ) from funext huberScore_zero_param]
    exact continuous_const
  · exact (contDiff_one_huberScore hpos).continuous

/-- Continuity of `huberScoreDeriv α` on `ℝ` for every `α : ℝ`. -/
@[fun_prop]
theorem continuous_huberScoreDeriv (α : ℝ) : Continuous (huberScoreDeriv α) := by
  rw [show huberScoreDeriv α = fun u ↦ min (max u (-α)) α from funext (huberScoreDeriv_def α)]
  fun_prop

/-- Global convexity of `huberScore α` on `ℝ` for `0 < α`. -/
theorem convexOn_huberScore {α : ℝ} (hα : 0 < α) : ConvexOn ℝ Set.univ (huberScore α) := by
  rw [show huberScore α = fun t ↦ α * VariationalAnalysis.huberLoss α t from
      funext (huberScore_eq_mul_huberLoss hα)]
  exact (VariationalAnalysis.convexOn_huberLoss hα).smul hα.le

/-- First-order convexity (Bregman nonnegativity) inequality for `huberScore α` (`0 < α`). -/
theorem bregman_huberScore_nonneg {α : ℝ} (hα : 0 < α) (x y : ℝ) :
    huberScoreDeriv α x * (y - x) ≤ huberScore α y - huberScore α x := by
  rw [huberScore_eq_mul_huberLoss hα y, huberScore_eq_mul_huberLoss hα x,
    huberScoreDeriv_eq_mul_huberDeriv hα x]
  have hb := mul_nonneg hα.le (VariationalAnalysis.bregman_huberLoss_nonneg hα x y)
  linarith

/-- Derivative of `huberScoreDeriv α` in the interior quadratic region `|u| < α`. -/
theorem hasDerivAt_huberScoreDeriv_of_abs_lt {α u : ℝ} (hu : |u| < α) :
    HasDerivAt (huberScoreDeriv α) 1 u := by
  have hnhds : huberScoreDeriv α =ᶠ[𝓝 u] fun t : ℝ ↦ t :=
    Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds hu)
      fun t (ht : |t| < α) ↦ huberScoreDeriv_of_abs_le ht.le
  exact (hasDerivAt_id u).congr_of_eventuallyEq hnhds

/-- Derivative of `huberScoreDeriv α` in the exterior linear region `α < |u|` (`0 ≤ α`). -/
theorem hasDerivAt_huberScoreDeriv_of_lt_abs {α u : ℝ} (hα : 0 ≤ α) (hu : α < |u|) :
    HasDerivAt (huberScoreDeriv α) 0 u := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rw [show huberScoreDeriv 0 = fun _ : ℝ ↦ (0 : ℝ) from funext huberScoreDeriv_zero_param]
    exact hasDerivAt_const u 0
  · rw [show huberScoreDeriv α = fun t ↦ α * VariationalAnalysis.huberDeriv α t from
        funext (huberScoreDeriv_eq_mul_huberDeriv hα_pos)]
    simpa using (VariationalAnalysis.hasDerivAt_huberDeriv_of_lt_abs hα hu).const_mul α

/-- Away from the knots `{±α}`, `huberScore α` is $C^\infty$ of every order `n` (`0 < α`). -/
theorem contDiffAt_huberScore_of_abs_ne {α u : ℝ} (hα : 0 < α) (hu : |u| ≠ α)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (huberScore α) u := by
  rw [show huberScore α = fun t ↦ α * VariationalAnalysis.huberLoss α t from
      funext (huberScore_eq_mul_huberLoss hα)]
  exact contDiffAt_const.mul (VariationalAnalysis.contDiffAt_huberLoss_of_abs_ne hα hu)

end HuberScore

/-! ### 2. Phase Retrieval Model, Regularized Huber Objective, and Signal Statistics -/

section PhaseRetrievalModel

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∑ i ∈ t, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have iht := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith

/-- Noisy phase retrieval intensity measurement $b = |\langle a, x \rangle|^2 + \varepsilon$ on
`EuclideanSpace 𝕜 (Fin p)`. -/
noncomputable def prMeasurement {p : ℕ} (a x : EuclideanSpace 𝕜 (Fin p)) (ε : ℝ) : ℝ :=
  ‖⟪a, x⟫_𝕜‖ ^ 2 + ε

/-- Definitional unfolding of `prMeasurement`. -/
theorem prMeasurement_def {p : ℕ} (a x : EuclideanSpace 𝕜 (Fin p)) (ε : ℝ) :
    prMeasurement a x ε = ‖⟪a, x⟫_𝕜‖ ^ 2 + ε := rfl

@[simp, grind =]
theorem prMeasurement_apply {p : ℕ} (a x : EuclideanSpace 𝕜 (Fin p)) (ε : ℝ) :
    prMeasurement a x ε = ‖⟪a, x⟫_𝕜‖ ^ 2 + ε := rfl

/-- The $\ell_{1/2}$ regularizer $\|\mathbf{x}\|_{1/2}^{1/2} = \sum_{j=1}^p |x_j|^{1/2}$ on
`EuclideanSpace 𝕜 (Fin p)`. -/
noncomputable def halfNormPow {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) : ℝ :=
  ∑ j : Fin p, Real.sqrt ‖x j‖

/-- Definitional unfolding of `halfNormPow`. -/
theorem halfNormPow_def {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) :
    halfNormPow x = ∑ j : Fin p, Real.sqrt ‖x j‖ := rfl

@[simp]
theorem halfNormPow_zero {p : ℕ} : halfNormPow (0 : EuclideanSpace 𝕜 (Fin p)) = 0 := by
  simp [halfNormPow_def]

@[simp]
theorem halfNormPow_neg {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) :
    halfNormPow (-x) = halfNormPow x := by
  simp [halfNormPow_def]

/-- Nonnegativity of `halfNormPow x`. -/
theorem halfNormPow_nonneg {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) : 0 ≤ halfNormPow x :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- `halfNormPow x` vanishes if and only if `x = 0`. -/
theorem halfNormPow_eq_zero_iff {p : ℕ} {x : EuclideanSpace 𝕜 (Fin p)} :
    halfNormPow x = 0 ↔ x = 0 := by
  rw [halfNormPow_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _]
  constructor
  · intro h
    ext j
    have hj := Real.sqrt_eq_zero (norm_nonneg (x j)) |>.1 (h j (Finset.mem_univ j))
    exact norm_eq_zero.1 hj
  · rintro rfl _ _
    simp

/-- Continuity of `halfNormPow` on `EuclideanSpace 𝕜 (Fin p)`. -/
@[fun_prop]
theorem continuous_halfNormPow {p : ℕ} :
    Continuous (halfNormPow : EuclideanSpace 𝕜 (Fin p) → ℝ) := by
  rw [show (halfNormPow : EuclideanSpace 𝕜 (Fin p) → ℝ) =
      fun x ↦ ∑ j : Fin p, Real.sqrt ‖x j‖ from funext halfNormPow_def]
  have hj : ∀ j : Fin p, Continuous (fun x : EuclideanSpace 𝕜 (Fin p) ↦ Real.sqrt ‖x j‖) :=
    fun j ↦ Real.continuous_sqrt.comp ((PiLp.continuous_apply 2 _ j).norm)
  fun_prop

/-- Scalar homogeneity `halfNormPow (c • x) = Real.sqrt ‖c‖ * halfNormPow x`. -/
theorem halfNormPow_smul {p : ℕ} (c : 𝕜) (x : EuclideanSpace 𝕜 (Fin p)) :
    halfNormPow (c • x) = Real.sqrt ‖c‖ * halfNormPow x := by
  rw [halfNormPow_def, halfNormPow_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, norm_mul, Real.sqrt_mul (norm_nonneg c)]

/-- Unit-modulus phase invariance of `halfNormPow`. -/
theorem halfNormPow_smul_of_norm_eq_one {p : ℕ} {c : 𝕜} (hc : ‖c‖ = 1)
    (x : EuclideanSpace 𝕜 (Fin p)) :
    halfNormPow (c • x) = halfNormPow x := by
  rw [halfNormPow_smul, hc, Real.sqrt_one, one_mul]

/-- Embedding bound `Real.sqrt ‖x‖ ≤ halfNormPow x` relating the Euclidean norm to the
$\ell_{1/2}$ regularizer. -/
theorem sqrt_norm_le_halfNormPow {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) :
    Real.sqrt ‖x‖ ≤ halfNormPow x := by
  have h1 : ‖x‖ ≤ ∑ j : Fin p, ‖x j‖ := by
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun j _ ↦ norm_nonneg (x j),
      sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ norm_nonneg (x j)⟩
  have h2 : (∑ j : Fin p, ‖x j‖) ≤ halfNormPow x ^ 2 := by
    rw [halfNormPow_def]
    have hsq : (∑ j : Fin p, ‖x j‖) = ∑ j : Fin p, Real.sqrt ‖x j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ (Real.sq_sqrt (norm_nonneg (x j))).symm
    rw [hsq]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ Real.sqrt_nonneg _
  exact Real.sqrt_le_iff.2 ⟨halfNormPow_nonneg x, h1.trans h2⟩

/-- Empirical Huber phase retrieval loss
$f(\mathbf{x}) = \frac{1}{n} \sum_{i=1}^n h_\alpha(|\langle \mathbf{a}_i, \mathbf{x}\rangle|^2
- b_i)$. -/
noncomputable def huberPRLoss {n p : ℕ} (α : ℝ) (a : Fin n → EuclideanSpace 𝕜 (Fin p))
    (b : Fin n → ℝ) (x : EuclideanSpace 𝕜 (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, huberScore α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i)

/-- Definitional unfolding of `huberPRLoss`. -/
theorem huberPRLoss_def {n p : ℕ} (α : ℝ) (a : Fin n → EuclideanSpace 𝕜 (Fin p))
    (b : Fin n → ℝ) (x : EuclideanSpace 𝕜 (Fin p)) :
    huberPRLoss α a b x = (1 / (n : ℝ)) * ∑ i : Fin n, huberScore α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i) :=
  rfl

/-- Nonnegativity of `huberPRLoss α a b x` for `0 ≤ α`. -/
theorem huberPRLoss_nonneg {n p : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ) (x : EuclideanSpace 𝕜 (Fin p)) :
    0 ≤ huberPRLoss α a b x := by
  rw [huberPRLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ huberScore_nonneg hα _)

@[simp]
theorem huberPRLoss_neg {n p : ℕ} (α : ℝ) (a : Fin n → EuclideanSpace 𝕜 (Fin p))
    (b : Fin n → ℝ) (x : EuclideanSpace 𝕜 (Fin p)) :
    huberPRLoss α a b (-x) = huberPRLoss α a b x := by
  simp [huberPRLoss_def]

/-- Unit-modulus phase invariance of `huberPRLoss`. -/
theorem huberPRLoss_smul_of_norm_eq_one {n p : ℕ} (α : ℝ) (a : Fin n → EuclideanSpace 𝕜 (Fin p))
    (b : Fin n → ℝ) {c : 𝕜} (hc : ‖c‖ = 1) (x : EuclideanSpace 𝕜 (Fin p)) :
    huberPRLoss α a b (c • x) = huberPRLoss α a b x := by
  rw [huberPRLoss_def, huberPRLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, norm_mul, hc, one_mul]

/-- Continuity of `huberPRLoss α a b` on `EuclideanSpace 𝕜 (Fin p)`. -/
@[fun_prop]
theorem continuous_huberPRLoss {n p : ℕ} (α : ℝ) (a : Fin n → EuclideanSpace 𝕜 (Fin p))
    (b : Fin n → ℝ) :
    Continuous (huberPRLoss α a b) := by
  rw [show huberPRLoss α a b =
      fun x ↦ (1 / (n : ℝ)) * ∑ i : Fin n, huberScore α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i) from
      funext (huberPRLoss_def α a b)]
  have hi : ∀ i : Fin n,
      Continuous (fun x : EuclideanSpace 𝕜 (Fin p) ↦ huberScore α (‖⟪a i, x⟫_𝕜‖ ^ 2 - b i)) :=
    fun i ↦ (continuous_huberScore α).comp
      ((((continuous_const.inner continuous_id).norm.pow 2)).sub continuous_const)
  fun_prop

/-- Regularized Huber phase retrieval objective
$F(\mathbf{x}) = f(\mathbf{x}) + \lambda \|\mathbf{x}\|_{1/2}^{1/2}$. -/
noncomputable def huberPRObjective {n p : ℕ} (α lam : ℝ) (a : Fin n → EuclideanSpace 𝕜 (Fin p))
    (b : Fin n → ℝ) (x : EuclideanSpace 𝕜 (Fin p)) : ℝ :=
  huberPRLoss α a b x + lam * halfNormPow x

/-- Definitional unfolding of `huberPRObjective`. -/
theorem huberPRObjective_def {n p : ℕ} (α lam : ℝ) (a : Fin n → EuclideanSpace 𝕜 (Fin p))
    (b : Fin n → ℝ) (x : EuclideanSpace 𝕜 (Fin p)) :
    huberPRObjective α lam a b x = huberPRLoss α a b x + lam * halfNormPow x := rfl

/-- Nonnegativity of `huberPRObjective α lam a b x` for `0 ≤ α` and `0 ≤ lam`. -/
theorem huberPRObjective_nonneg {n p : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ) (x : EuclideanSpace 𝕜 (Fin p)) :
    0 ≤ huberPRObjective α lam a b x :=
  add_nonneg (huberPRLoss_nonneg hα a b x) (mul_nonneg hlam (halfNormPow_nonneg x))

@[simp]
theorem huberPRObjective_neg {n p : ℕ} (α lam : ℝ) (a : Fin n → EuclideanSpace 𝕜 (Fin p))
    (b : Fin n → ℝ) (x : EuclideanSpace 𝕜 (Fin p)) :
    huberPRObjective α lam a b (-x) = huberPRObjective α lam a b x := by
  simp [huberPRObjective_def]

/-- Unit-modulus phase invariance of `huberPRObjective`. -/
theorem huberPRObjective_smul_of_norm_eq_one {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ) {c : 𝕜} (hc : ‖c‖ = 1)
    (x : EuclideanSpace 𝕜 (Fin p)) :
    huberPRObjective α lam a b (c • x) = huberPRObjective α lam a b x := by
  rw [huberPRObjective_def, huberPRObjective_def, huberPRLoss_smul_of_norm_eq_one α a b hc x,
    halfNormPow_smul_of_norm_eq_one hc x]

/-- Continuity of `huberPRObjective α lam a b` on `EuclideanSpace 𝕜 (Fin p)`. -/
@[fun_prop]
theorem continuous_huberPRObjective {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ) :
    Continuous (huberPRObjective α lam a b) := by
  rw [show huberPRObjective α lam a b = fun x ↦ huberPRLoss α a b x + lam * halfNormPow x from
      funext (huberPRObjective_def α lam a b)]
  exact (continuous_huberPRLoss α a b).add (continuous_const.mul continuous_halfNormPow)

/-- Coercivity lower bound `lam * Real.sqrt ‖x‖ ≤ huberPRObjective α lam a b x` for `0 ≤ α` and
`0 ≤ lam`. -/
theorem mul_sqrt_norm_le_huberPRObjective {n p : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (a : Fin n → EuclideanSpace 𝕜 (Fin p)) (b : Fin n → ℝ) (x : EuclideanSpace 𝕜 (Fin p)) :
    lam * Real.sqrt ‖x‖ ≤ huberPRObjective α lam a b x := by
  rw [huberPRObjective_def]
  linarith [huberPRLoss_nonneg hα a b x,
    mul_le_mul_of_nonneg_left (sqrt_norm_le_halfNormPow x) hlam]

/-- Coordinate support `{j : Fin p | x j ≠ 0}` of a signal `x : EuclideanSpace 𝕜 (Fin p)` as a
`Finset (Fin p)`. -/
noncomputable def signalSupport {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) : Finset (Fin p) := by
  classical exact {j : Fin p | x j ≠ 0}.toFinset

/-- Definitional unfolding of `signalSupport`. -/
theorem signalSupport_def {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) :
    signalSupport x = (by classical exact {j : Fin p | x j ≠ 0}.toFinset) := rfl

@[simp, grind =]
theorem mem_signalSupport {p : ℕ} {x : EuclideanSpace 𝕜 (Fin p)} {j : Fin p} :
    j ∈ signalSupport x ↔ x j ≠ 0 := by
  classical simp [signalSupport_def]

/-- `signalSupport x` is nonempty if and only if `x ≠ 0`. -/
theorem signalSupport_nonempty_iff {p : ℕ} {x : EuclideanSpace 𝕜 (Fin p)} :
    (signalSupport x).Nonempty ↔ x ≠ 0 := by
  constructor
  · rintro ⟨j, hj⟩ rfl
    exact mem_signalSupport.1 hj rfl
  · intro hx
    by_contra hne
    apply hx
    ext j
    by_contra hj
    exact hne ⟨j, mem_signalSupport.2 hj⟩

@[simp]
theorem signalSupport_zero {p : ℕ} : signalSupport (0 : EuclideanSpace 𝕜 (Fin p)) = ∅ := by
  ext j; simp

@[simp]
theorem signalSupport_neg {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) :
    signalSupport (-x) = signalSupport x := by
  ext j; simp

/-- The $\ell_0$ sparsity count $\|\mathbf{x}\|_0 = |\mathrm{supp}(\mathbf{x})|$ of a signal
`x : EuclideanSpace 𝕜 (Fin p)`. -/
noncomputable def l0Norm {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) : ℕ :=
  (signalSupport x).card

/-- Definitional unfolding of `l0Norm`. -/
theorem l0Norm_def {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) :
    l0Norm x = (signalSupport x).card := rfl

@[simp]
theorem l0Norm_zero {p : ℕ} : l0Norm (0 : EuclideanSpace 𝕜 (Fin p)) = 0 := by
  simp [l0Norm_def]

@[simp]
theorem l0Norm_neg {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) : l0Norm (-x) = l0Norm x := by
  simp [l0Norm_def]

/-- `0 < l0Norm x` if and only if `x ≠ 0`. -/
theorem l0Norm_pos_iff {p : ℕ} {x : EuclideanSpace 𝕜 (Fin p)} :
    0 < l0Norm x ↔ x ≠ 0 := by
  rw [l0Norm_def, Finset.card_pos, signalSupport_nonempty_iff]

/-- Minimum nonzero coordinate magnitude $|\mathbf{x}|_{\mathrm{min}} = \min_{|x_j| > 0} |x_j|$
(taking the value `0` when `x = 0`). -/
noncomputable def minNonzeroMag {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) : ℝ :=
  if h : (signalSupport x).Nonempty then (signalSupport x).inf' h (fun j ↦ ‖x j‖) else 0

/-- Definitional unfolding of `minNonzeroMag`. -/
theorem minNonzeroMag_def {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) :
    minNonzeroMag x =
      if h : (signalSupport x).Nonempty then (signalSupport x).inf' h (fun j ↦ ‖x j‖) else 0 :=
  rfl

@[simp]
theorem minNonzeroMag_zero {p : ℕ} : minNonzeroMag (0 : EuclideanSpace 𝕜 (Fin p)) = 0 := by
  simp [minNonzeroMag_def]

@[simp]
theorem minNonzeroMag_neg {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) :
    minNonzeroMag (-x) = minNonzeroMag x := by
  simp only [minNonzeroMag_def, signalSupport_neg, PiLp.neg_apply, norm_neg]

/-- Nonnegativity of `minNonzeroMag x`. -/
theorem minNonzeroMag_nonneg {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) : 0 ≤ minNonzeroMag x := by
  rw [minNonzeroMag_def]
  split_ifs with h
  · exact (Finset.le_inf'_iff h (fun j ↦ ‖x j‖)).2 fun j _ ↦ norm_nonneg (x j)
  · exact le_rfl

/-- `0 < minNonzeroMag x` if and only if `x ≠ 0`. -/
theorem minNonzeroMag_pos_iff {p : ℕ} {x : EuclideanSpace 𝕜 (Fin p)} :
    0 < minNonzeroMag x ↔ x ≠ 0 := by
  rw [minNonzeroMag_def]
  split_ifs with h
  · rw [Finset.lt_inf'_iff h]
    exact ⟨fun _ ↦ signalSupport_nonempty_iff.1 h,
      fun _ j hj ↦ norm_pos_iff.2 (mem_signalSupport.1 hj)⟩
  · simp [signalSupport_nonempty_iff.not.1 h]

/-- `minNonzeroMag x` bounds every nonzero coordinate magnitude `‖x j‖` from below. -/
theorem minNonzeroMag_le_norm_coord {p : ℕ} {x : EuclideanSpace 𝕜 (Fin p)} {j : Fin p}
    (hj : x j ≠ 0) :
    minNonzeroMag x ≤ ‖x j‖ := by
  have hj_mem : j ∈ signalSupport x := mem_signalSupport.2 hj
  have hne : (signalSupport x).Nonempty := ⟨j, hj_mem⟩
  simp only [minNonzeroMag_def, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun i ↦ ‖x i‖) hj_mem

/-- Every nonzero signal `x ≠ 0` attains `minNonzeroMag x` at some `j ∈ signalSupport x`. -/
theorem exists_norm_coord_eq_minNonzeroMag {p : ℕ} {x : EuclideanSpace 𝕜 (Fin p)} (hx : x ≠ 0) :
    ∃ j ∈ signalSupport x, ‖x j‖ = minNonzeroMag x := by
  have hne : (signalSupport x).Nonempty := signalSupport_nonempty_iff.2 hx
  simp only [minNonzeroMag_def, hne, ↓reduceDIte]
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' hne (fun i ↦ ‖x i‖)
  exact ⟨j, hj, heq.symm⟩

/-- `minNonzeroMag x` never exceeds the Euclidean norm `‖x‖`. -/
theorem minNonzeroMag_le_norm {p : ℕ} (x : EuclideanSpace 𝕜 (Fin p)) :
    minNonzeroMag x ≤ ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨j, _, hj⟩ := exists_norm_coord_eq_minNonzeroMag hx
    rw [← hj]
    exact PiLp.norm_apply_le x j

end PhaseRetrievalModel

/-! ### 3. Wirtinger Conjugate Coordinates and Integral Taylor Expansion -/

section WirtingerTaylor

/-- Coordinatewise complex conjugation $\overline{\mathbf{z}}$ on `EuclideanSpace ℂ (Fin d)`. -/
noncomputable def conjVec {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun i ↦ starRingEnd ℂ (z.ofLp i)

/-- Definitional unfolding of `conjVec`. -/
theorem conjVec_def {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    conjVec z = WithLp.toLp 2 fun i ↦ starRingEnd ℂ (z.ofLp i) := rfl

@[simp]
theorem conjVec_apply {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    conjVec z i = starRingEnd ℂ (z i) := rfl

@[simp]
theorem conjVec_conjVec {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    conjVec (conjVec z) = z := by
  ext i; simp

@[simp]
theorem conjVec_zero {d : ℕ} : conjVec (0 : EuclideanSpace ℂ (Fin d)) = 0 := by
  ext i; simp

@[simp]
theorem conjVec_add {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) :
    conjVec (x + y) = conjVec x + conjVec y := by
  ext i; simp

@[simp]
theorem conjVec_sub {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) :
    conjVec (x - y) = conjVec x - conjVec y := by
  ext i; simp

@[simp]
theorem conjVec_smul {d : ℕ} (c : ℂ) (z : EuclideanSpace ℂ (Fin d)) :
    conjVec (c • z) = starRingEnd ℂ c • conjVec z := by
  ext i; simp

@[simp]
theorem norm_conjVec {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) : ‖conjVec z‖ = ‖z‖ := by
  simp [EuclideanSpace.norm_eq]

/-- Complex conjugation swaps or conjugates the Hermitian inner product on
`EuclideanSpace ℂ (Fin d)`. -/
theorem inner_conjVec_conjVec {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) :
    ⟪conjVec x, conjVec y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conjVec_apply, RingHomCompTriple.comp_apply,
    RingHom.id_apply, map_sum, map_mul]

/-- The holomorphic Riesz Wirtinger gradient column $\nabla_{\mathbf{z}} \varphi(\mathbf{z}) =
(\partial\varphi/\partial\mathbf{z})^{\mathrm{H}}$ of `φ : EuclideanSpace ℂ (Fin d) → ℝ` at `z`. -/
noncomputable def wirtingerGradHol {d : ℕ} (φ : EuclideanSpace ℂ (Fin d) → ℝ)
    (z : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    starRingEnd ℂ (TauCeti.wirtingerDeriv (fun w ↦ (φ w : ℂ)) z (EuclideanSpace.single i 1))

/-- Definitional unfolding of `wirtingerGradHol`. -/
theorem wirtingerGradHol_def {d : ℕ} (φ : EuclideanSpace ℂ (Fin d) → ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    wirtingerGradHol φ z = WithLp.toLp 2 fun i ↦
      starRingEnd ℂ (TauCeti.wirtingerDeriv (fun w ↦ (φ w : ℂ)) z (EuclideanSpace.single i 1)) :=
  rfl

@[simp]
theorem wirtingerGradHol_apply {d : ℕ} (φ : EuclideanSpace ℂ (Fin d) → ℝ)
    (z : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    wirtingerGradHol φ z i =
      starRingEnd ℂ (TauCeti.wirtingerDeriv (fun w ↦ (φ w : ℂ)) z (EuclideanSpace.single i 1)) :=
  rfl

/-- The conjugate-holomorphic Riesz Wirtinger gradient column
$\nabla_{\overline{\mathbf{z}}} \varphi(\mathbf{z}) =
(\partial\varphi/\partial\overline{\mathbf{z}})^{\mathrm{H}} =
\overline{\nabla_{\mathbf{z}}\varphi(\mathbf{z})}$ of `φ : EuclideanSpace ℂ (Fin d) → ℝ` at `z`. -/
noncomputable def wirtingerGradAnti {d : ℕ} (φ : EuclideanSpace ℂ (Fin d) → ℝ)
    (z : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  conjVec (wirtingerGradHol φ z)

/-- Definitional unfolding of `wirtingerGradAnti`. -/
theorem wirtingerGradAnti_def {d : ℕ} (φ : EuclideanSpace ℂ (Fin d) → ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    wirtingerGradAnti φ z = conjVec (wirtingerGradHol φ z) := rfl

@[simp]
theorem wirtingerGradAnti_apply {d : ℕ} (φ : EuclideanSpace ℂ (Fin d) → ℝ)
    (z : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    wirtingerGradAnti φ z i =
      TauCeti.wirtingerDeriv (fun w ↦ (φ w : ℂ)) z (EuclideanSpace.single i 1) := by
  simp [wirtingerGradAnti_def]

/-- Riesz representation of the conjugate Wirtinger derivative:
`⟪v, wirtingerGradHol φ z⟫_ℂ = \bar∂(ofReal ∘ φ)(z) v`. -/
theorem inner_wirtingerGradHol_eq_conjWirtingerDeriv {d : ℕ}
    (φ : EuclideanSpace ℂ (Fin d) → ℝ) (z v : EuclideanSpace ℂ (Fin d)) :
    ⟪v, wirtingerGradHol φ z⟫_ℂ = TauCeti.conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) z v := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℂ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.map_smulₛₗ, smul_eq_mul,
    TauCeti.conjWirtingerDeriv_ofReal_comp_apply φ z (EuclideanSpace.single i 1),
    wirtingerGradHol_apply, RCLike.inner_apply, mul_comm]

/-- Riesz representation of the holomorphic Wirtinger derivative via `conjVec` and
`wirtingerGradAnti`: `⟪conjVec v, wirtingerGradAnti φ z⟫_ℂ = ∂(ofReal ∘ φ)(z) v`. -/
theorem inner_conjVec_wirtingerGradAnti_eq_wirtingerDeriv {d : ℕ}
    (φ : EuclideanSpace ℂ (Fin d) → ℝ) (z v : EuclideanSpace ℂ (Fin d)) :
    ⟪conjVec v, wirtingerGradAnti φ z⟫_ℂ = TauCeti.wirtingerDeriv (fun w ↦ (φ w : ℂ)) z v := by
  rw [wirtingerGradAnti_def, inner_conjVec_conjVec, inner_wirtingerGradHol_eq_conjWirtingerDeriv,
    TauCeti.conjWirtingerDeriv_ofReal_comp_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Identification of `wirtingerGradHol φ z` from the real directional derivative identity
`fderiv ℝ φ z v = 2 * (⟪g, v⟫_ℂ).re`. -/
theorem wirtingerGradHol_eq_of_fderiv {d : ℕ} {φ : EuclideanSpace ℂ (Fin d) → ℝ}
    {z g : EuclideanSpace ℂ (Fin d)} (hφ : DifferentiableAt ℝ φ z)
    (hgrad : ∀ v : EuclideanSpace ℂ (Fin d), fderiv ℝ φ z v = 2 * (⟪g, v⟫_ℂ).re) :
    wirtingerGradHol φ z = g := by
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [inner_wirtingerGradHol_eq_conjWirtingerDeriv,
    Complex.conjWirtingerDeriv_ofReal_eq_inner hφ hgrad v]

/-- **Complex Integral Taylor Expansion in Wirtinger Coordinates**: for every `C¹` function
`φ : EuclideanSpace ℂ (Fin d) → ℝ` and all `z, z₀`, `(φ z : ℂ)` equals `(φ z₀ : ℂ)` plus the
segment integral of `⟪z - z₀, wirtingerGradHol φ (z₀ + t • (z - z₀))⟫_ℂ +
⟪conjVec (z - z₀), wirtingerGradAnti φ (z₀ + t • (z - z₀))⟫_ℂ`. -/
theorem wirtinger_integral_taylor_complex_eq {d : ℕ} {φ : EuclideanSpace ℂ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (z z₀ : EuclideanSpace ℂ (Fin d)) :
    (φ z : ℂ) = (φ z₀ : ℂ) + ∫ t in (0 : ℝ)..1,
      (⟪z - z₀, wirtingerGradHol φ (z₀ + t • (z - z₀))⟫_ℂ +
        ⟪conjVec (z - z₀), wirtingerGradAnti φ (z₀ + t • (z - z₀))⟫_ℂ) := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have heq : (fun t : ℝ ↦
      ⟪z - z₀, wirtingerGradHol φ (z₀ + t • (z - z₀))⟫_ℂ +
        ⟪conjVec (z - z₀), wirtingerGradAnti φ (z₀ + t • (z - z₀))⟫_ℂ) =
      fun t : ℝ ↦
        TauCeti.wirtingerDeriv (fun w ↦ (φ w : ℂ)) (z₀ + t • (z - z₀)) (z - z₀) +
          TauCeti.conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) (z₀ + t • (z - z₀)) (z - z₀) := by
    funext t
    rw [inner_wirtingerGradHol_eq_conjWirtingerDeriv,
      inner_conjVec_wirtingerGradAnti_eq_wirtingerDeriv, add_comm]
  have hint : IntervalIntegrable
      (fun t : ℝ ↦
        TauCeti.wirtingerDeriv (fun w ↦ (φ w : ℂ)) (z₀ + t • (z - z₀)) (z - z₀) +
          TauCeti.conjWirtingerDeriv (fun w ↦ (φ w : ℂ)) (z₀ + t • (z - z₀)) (z - z₀))
      volume 0 1 := by
    have hcont : Continuous (fun t : ℝ ↦
        fderiv ℝ (fun w ↦ (φ w : ℂ)) (z₀ + t • (z - z₀)) (z - z₀)) := by
      have hc : ContDiff ℝ 1 (fun w : EuclideanSpace ℂ (Fin d) ↦ (φ w : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp hφ
      exact ((hc.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
    exact (hcont.congr fun t ↦ (TauCeti.wirtingerDeriv_add_conjWirtingerDeriv _ _ _).symm
      ).intervalIntegrable 0 1
  rw [heq, Complex.integral_wirtingerDeriv_add_conjWirtingerDeriv_eq_sub
    (fun t _ ↦ hdiff.differentiableAt) hint]
  push_cast
  ring

/-- **Real Integral Taylor Expansion in Wirtinger Coordinates**: for every `C¹` function
`φ : EuclideanSpace ℂ (Fin d) → ℝ` and all `z, z₀`, `φ z` equals `φ z₀` plus the real part of the
segment Wirtinger integral. -/
theorem wirtinger_integral_taylor_eq {d : ℕ} {φ : EuclideanSpace ℂ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (z z₀ : EuclideanSpace ℂ (Fin d)) :
    φ z = φ z₀ + (∫ t in (0 : ℝ)..1,
      (⟪z - z₀, wirtingerGradHol φ (z₀ + t • (z - z₀))⟫_ℂ +
        ⟪conjVec (z - z₀), wirtingerGradAnti φ (z₀ + t • (z - z₀))⟫_ℂ)).re := by
  have h := congrArg Complex.re (wirtinger_integral_taylor_complex_eq hφ z z₀)
  simpa using h

/-- **Counterexample to the swapped Wirtinger block ordering**: with the reversed block ordering
`[wirtingerGradAnti, wirtingerGradHol]` on `d = 1`, `φ w = ‖w‖ ^ 2`, `z₀ = 0`, and
`z = I • EuclideanSpace.single 0 1`, the integral Taylor formula yields `-1` instead of `1`,
refuting both the complex and real-part identities. -/
theorem not_wirtinger_integral_taylor_swapped_order :
    ∃ (φ : EuclideanSpace ℂ (Fin 1) → ℝ) (z z₀ : EuclideanSpace ℂ (Fin 1)),
      ContDiff ℝ 1 φ ∧
      (φ z : ℂ) ≠ (φ z₀ : ℂ) + ∫ t in (0 : ℝ)..1,
        (⟪z - z₀, wirtingerGradAnti φ (z₀ + t • (z - z₀))⟫_ℂ +
          ⟪conjVec (z - z₀), wirtingerGradHol φ (z₀ + t • (z - z₀))⟫_ℂ) ∧
      φ z ≠ φ z₀ + (∫ t in (0 : ℝ)..1,
        (⟪z - z₀, wirtingerGradAnti φ (z₀ + t • (z - z₀))⟫_ℂ +
          ⟪conjVec (z - z₀), wirtingerGradHol φ (z₀ + t • (z - z₀))⟫_ℂ)).re := by
  let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
  let φ : EuclideanSpace ℂ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2
  have hφ_eq : φ = fun w ↦ ‖⟪e₀, w⟫_ℂ‖ ^ 2 := by
    funext w
    have hinner : ⟪e₀, w⟫_ℂ = w 0 := by simp [e₀, PiLp.inner_apply, RCLike.inner_apply]
    have hnorm : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp
    dsimp only [φ]
    rw [hinner, hnorm]
  have hφ_cd : ContDiff ℝ 1 φ := by
    let p : EuclideanSpace ℂ (Fin 1) →L[ℝ] ℂ :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ
    have hpeq : φ = fun w ↦ (Complex.reCLM (p w)) ^ 2 + (Complex.imCLM (p w)) ^ 2 := by
      funext w
      have hnorm : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp
      change ‖w‖ ^ 2 = (w 0).re ^ 2 + (w 0).im ^ 2
      rw [hnorm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hpeq]
    exact (((Complex.reCLM.comp p).contDiff).pow 2).add (((Complex.imCLM.comp p).contDiff).pow 2)
  have hgradHol : ∀ w : EuclideanSpace ℂ (Fin 1), wirtingerGradHol φ w = w := fun w ↦ by
    refine wirtingerGradHol_eq_of_fderiv (hφ_cd.differentiable one_ne_zero).differentiableAt
      fun v ↦ ?_
    rw [hφ_eq, Complex.fderiv_normSq_inner_apply]
    have hew : ⟪e₀, w⟫_ℂ • e₀ = w := by
      ext i; fin_cases i
      simp [e₀, PiLp.inner_apply, RCLike.inner_apply]
    rw [hew]
  let z : EuclideanSpace ℂ (Fin 1) := Complex.I • e₀
  have hφz : φ z = 1 := by simp [φ, z, e₀, norm_smul]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hint_eq : (∫ t in (0 : ℝ)..1,
      (⟪z - 0, wirtingerGradAnti φ (0 + t • (z - 0))⟫_ℂ +
        ⟪conjVec (z - 0), wirtingerGradHol φ (0 + t • (z - 0))⟫_ℂ)) = (-1 : ℂ) := by
    have hzc : ⟪z, conjVec z⟫_ℂ = (-1 : ℂ) := by
      simp [z, e₀, PiLp.inner_apply]
    have hcz : ⟪conjVec z, z⟫_ℂ = (-1 : ℂ) := by
      simp [z, e₀, PiLp.inner_apply]
    have hfun : (fun t : ℝ ↦
        ⟪z - 0, wirtingerGradAnti φ (0 + t • (z - 0))⟫_ℂ +
          ⟪conjVec (z - 0), wirtingerGradHol φ (0 + t • (z - 0))⟫_ℂ) =
        fun t : ℝ ↦ ((-2 : ℂ) * (t : ℂ)) := by
      funext t
      have htz : t • z = (t : ℂ) • z := (Complex.coe_smul t z).symm
      rw [sub_zero, zero_add, wirtingerGradAnti_def, hgradHol, htz, conjVec_smul,
        Complex.conj_ofReal, inner_smul_right, inner_smul_right, hzc, hcz]
      ring
    rw [hfun]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -(t : ℂ) ^ 2) (f' := fun t : ℝ ↦ (-2 : ℂ) * (t : ℂ))
      (fun t _ ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
          (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
        exact ((hd.pow 2).neg).congr_deriv (by ring))
      ((continuous_const.mul Complex.continuous_ofReal).intervalIntegrable 0 1)
    simpa using hftc
  refine ⟨φ, z, 0, hφ_cd, ?_, ?_⟩ <;>
    · rw [hφz, hφ0, hint_eq]
      norm_num

end WirtingerTaylor

/-! ### 4. Limiting Subdifferential Scaling, Smooth-Plus-Nonsmooth Sum Rule, and Fermat Rule -/

section SubdiffSumScale

private lemma ereal_coe_inv_mul_coe_mul {lam : ℝ} (hlam : 0 < lam) (z : EReal) :
    ((lam⁻¹ : ℝ) : EReal) * ((lam : EReal) * z) = z := by
  induction z with
  | bot => rw [EReal.coe_mul_bot_of_pos hlam, EReal.coe_mul_bot_of_pos (inv_pos.2 hlam)]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hlam.ne']
  | top => rw [EReal.coe_mul_top_of_pos hlam, EReal.coe_mul_top_of_pos (inv_pos.2 hlam)]

private lemma ereal_toReal_coe_mul_of_pos {lam : ℝ} (hlam : 0 < lam) (z : EReal) :
    ((lam : EReal) * z).toReal = lam * z.toReal := by
  induction z with
  | bot => simp [EReal.coe_mul_bot_of_pos hlam]
  | coe r => rw [← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe]
  | top => simp [EReal.coe_mul_top_of_pos hlam]

private lemma smul_mem_frechetSubdiff_of_pos {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {lam : ℝ} (hlam : 0 < lam) {u : E} {η : E →L[ℝ] ℝ}
    (hη : η ∈ VariationalAnalysis.frechetSubdiff φ u) :
    lam • η ∈ VariationalAnalysis.frechetSubdiff (fun v ↦ (lam : EReal) * φ v) u := by
  rw [VariationalAnalysis.mem_frechetSubdiff_iff] at hη ⊢
  have hbot : (lam : EReal) * φ u ≠ ⊥ := by
    intro hb
    apply hη.1
    have := congrArg (((lam⁻¹ : ℝ) : EReal) * ·) hb
    rwa [ereal_coe_inv_mul_coe_mul hlam, EReal.coe_mul_bot_of_pos (inv_pos.2 hlam)] at this
  have htop : (lam : EReal) * φ u ≠ ⊤ := by
    intro ht
    apply hη.2.1
    have := congrArg (((lam⁻¹ : ℝ) : EReal) * ·) ht
    rwa [ereal_coe_inv_mul_coe_mul hlam, EReal.coe_mul_top_of_pos (inv_pos.2 hlam)] at this
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  filter_upwards [hη.2.2 (ε / lam) (div_pos hε hlam)] with y hy
  rw [ereal_toReal_coe_mul_of_pos hlam]
  have hlin : lam * (φ u).toReal + (lam • η) (y - u) - ε * ‖y - u‖ =
      lam * ((φ u).toReal + η (y - u) - (ε / lam) * ‖y - u‖) := by
    change lam * (φ u).toReal + lam * η (y - u) - ε * ‖y - u‖ = _
    field_simp [hlam.ne']
  rw [hlin, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.2 hlam.le)

/-- Positive scalar homogeneity of the Fréchet subdifferential (`0 < lam`). -/
theorem mem_frechetSubdiff_smul_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {lam : ℝ} (hlam : 0 < lam) {u : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ VariationalAnalysis.frechetSubdiff (fun v ↦ (lam : EReal) * φ v) u ↔
      ∃ η ∈ VariationalAnalysis.frechetSubdiff φ u, ξ = lam • η := by
  constructor
  · intro hξ
    have hinv := smul_mem_frechetSubdiff_of_pos (inv_pos.2 hlam) hξ
    have hfun : (fun v ↦ ((lam⁻¹ : ℝ) : EReal) * ((lam : EReal) * φ v)) = φ :=
      funext fun v ↦ ereal_coe_inv_mul_coe_mul hlam (φ v)
    rw [hfun] at hinv
    exact ⟨lam⁻¹ • ξ, hinv, (smul_inv_smul₀ hlam.ne' ξ).symm⟩
  · rintro ⟨η, hη, rfl⟩
    exact smul_mem_frechetSubdiff_of_pos hlam hη

private lemma smul_mem_limitingSubdiff_of_pos {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {lam : ℝ} (hlam : 0 < lam) {u : E} {η : E →L[ℝ] ℝ}
    (hη : η ∈ VariationalAnalysis.limitingSubdiff φ u) :
    lam • η ∈ VariationalAnalysis.limitingSubdiff (fun v ↦ (lam : EReal) * φ v) u := by
  rw [VariationalAnalysis.mem_limitingSubdiff_iff] at hη ⊢
  rcases hη with ⟨hbot, htop, xseq, ηseq, hmem, hx, hval, hη_lim⟩
  have hbot' : (lam : EReal) * φ u ≠ ⊥ := by
    intro hb; apply hbot
    have := congrArg (((lam⁻¹ : ℝ) : EReal) * ·) hb
    rwa [ereal_coe_inv_mul_coe_mul hlam, EReal.coe_mul_bot_of_pos (inv_pos.2 hlam)] at this
  have htop' : (lam : EReal) * φ u ≠ ⊤ := by
    intro ht; apply htop
    have := congrArg (((lam⁻¹ : ℝ) : EReal) * ·) ht
    rwa [ereal_coe_inv_mul_coe_mul hlam, EReal.coe_mul_top_of_pos (inv_pos.2 hlam)] at this
  refine ⟨hbot', htop', xseq, fun n ↦ lam • ηseq n,
    fun n ↦ smul_mem_frechetSubdiff_of_pos hlam (hmem n), hx, ?_, hη_lim.const_smul lam⟩
  rw [ereal_toReal_coe_mul_of_pos hlam]
  exact (hval.const_mul lam).congr fun n ↦ (ereal_toReal_coe_mul_of_pos hlam (φ (xseq n))).symm

/-- Positive scalar homogeneity of the limiting subdifferential (`0 < lam`). -/
theorem mem_limitingSubdiff_smul_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {lam : ℝ} (hlam : 0 < lam) {u : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ VariationalAnalysis.limitingSubdiff (fun v ↦ (lam : EReal) * φ v) u ↔
      ∃ η ∈ VariationalAnalysis.limitingSubdiff φ u, ξ = lam • η := by
  constructor
  · intro hξ
    have hinv := smul_mem_limitingSubdiff_of_pos (inv_pos.2 hlam) hξ
    have hfun : (fun v ↦ ((lam⁻¹ : ℝ) : EReal) * ((lam : EReal) * φ v)) = φ :=
      funext fun v ↦ ereal_coe_inv_mul_coe_mul hlam (φ v)
    rw [hfun] at hinv
    exact ⟨lam⁻¹ • ξ, hinv, (smul_inv_smul₀ hlam.ne' ξ).symm⟩
  · rintro ⟨η, hη, rfl⟩
    exact smul_mem_limitingSubdiff_of_pos hlam hη

/-- **Smooth-plus-scaled-nonsmooth sum rule for `limitingSubdiff`**: if `φ₁ : E → ℝ` is $C^1$ at
`u` and `0 < lam`, then the limiting subdifferential of `v ↦ (φ₁ v : EReal) + (lam : EReal) * φ₂ v`
at `u` equals `(fun ξ ↦ fderiv ℝ φ₁ u + lam • ξ) '' limitingSubdiff φ₂ u`. -/
theorem limitingSubdiff_add_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ₁ : E → ℝ} {φ₂ : E → EReal} {lam : ℝ} {u : E}
    (hφ₁ : ContDiffAt ℝ 1 φ₁ u) (hlam : 0 < lam) :
    VariationalAnalysis.limitingSubdiff (fun v ↦ (φ₁ v : EReal) + (lam : EReal) * φ₂ v) u =
      (fun ξ ↦ fderiv ℝ φ₁ u + lam • ξ) '' VariationalAnalysis.limitingSubdiff φ₂ u := by
  ext ζ
  have hcomm : (fun v ↦ (φ₁ v : EReal) + (lam : EReal) * φ₂ v) =
      fun v ↦ (lam : EReal) * φ₂ v + (φ₁ v : EReal) :=
    funext fun v ↦ add_comm _ _
  rw [hcomm, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hφ₁,
    mem_limitingSubdiff_smul_iff hlam, Set.mem_image]
  refine exists_congr fun ξ ↦ and_congr_right fun _ ↦ ?_
  rw [sub_eq_iff_eq_add', eq_comm]

/-- **Composite Fermat optimality rule**: at any local minimizer `u` of
`v ↦ (φ₁ v : EReal) + (lam : EReal) * φ₂ v` with `ContDiffAt ℝ 1 φ₁ u`, `0 < lam`, and finite
`φ₂ u`, `0` belongs to `(fun ξ ↦ fderiv ℝ φ₁ u + lam • ξ) '' limitingSubdiff φ₂ u`. -/
theorem zero_mem_fderiv_add_smul_limitingSubdiff_of_isLocalMin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ₁ : E → ℝ} {φ₂ : E → EReal} {lam : ℝ} {u : E}
    (hmin : IsLocalMin (fun v ↦ (φ₁ v : EReal) + (lam : EReal) * φ₂ v) u)
    (hφ₁ : ContDiffAt ℝ 1 φ₁ u) (hlam : 0 < lam)
    (hbot : φ₂ u ≠ ⊥) (htop : φ₂ u ≠ ⊤) :
    (0 : E →L[ℝ] ℝ) ∈
      (fun ξ ↦ fderiv ℝ φ₁ u + lam • ξ) '' VariationalAnalysis.limitingSubdiff φ₂ u := by
  rw [← limitingSubdiff_add_smul_eq hφ₁ hlam]
  have hsum_eq : (φ₁ u : EReal) + (lam : EReal) * φ₂ u =
      (((φ₁ u + lam * (φ₂ u).toReal : ℝ) : EReal)) := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot]
    rw [← EReal.coe_mul, ← EReal.coe_add]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
    (by rw [hsum_eq]; exact EReal.coe_ne_bot _)
    (by rw [hsum_eq]; exact EReal.coe_ne_top _) hmin

end SubdiffSumScale

/-! ### 5. Semialgebraic Kurdyka–Łojasiewicz Property with Rational Exponent -/

section SemialgebraicRatKL

private lemma isDesingularizingOn_mul_rpow {η c p : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    TauCeti.IsDesingularizingOn η (fun t ↦ c * t ^ p) := by
  rw [TauCeti.isDesingularizingOn_iff]
  refine ⟨hη, by rw [Real.zero_rpow hp0.ne', mul_zero],
    continuousOn_const.mul (Real.continuous_rpow_const hp0.le).continuousOn,
    ((Real.concaveOn_rpow hp0.le hp1).smul hc.le).subset
      Set.Ico_subset_Ici_self (convex_Ico 0 η), fun r hr ↦ ?_⟩
  have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ p) (c * (p * r ^ (p - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')).const_mul c
  exact ⟨hd.differentiableAt,
    hd.deriv.symm ▸ mul_pos hc (mul_pos hp0 (Real.rpow_pos_of_pos hr.1 _))⟩

/-- **Semialgebraic Kurdyka–Łojasiewicz Theorem with Rational Exponent on `Fin d → ℝ`**: every
semialgebraic extended-real functional `φ : (Fin d → ℝ) → EReal` satisfies the subdifferential KL
inequality near every point `x₀` at level `(φ x₀).toReal` with desingularizing profile
`t ↦ c * t ^ (1 - (ϱ : ℝ))` for some `c > 0` and rational KL exponent `ϱ : ℚ` with
`(ϱ : ℝ) ∈ Set.Ico 0 1`. -/
theorem exists_rat_exponent_subdiffKL_of_isSemialgebraicEReal {d : ℕ}
    {φ : (Fin d → ℝ) → EReal} (hφ : VariationalAnalysis.IsSemialgebraicEReal φ)
    (x₀ : Fin d → ℝ) :
    ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ ϱ : ℚ,
      (ϱ : ℝ) ∈ Set.Ico 0 1 ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn φ U (φ x₀).toReal η
        (fun t ↦ c * t ^ (1 - (ϱ : ℝ))) := by
  obtain ⟨U, hU, η₀, c₀, θ, hc₀, hθ, hkl⟩ :=
    VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal hφ x₀
  have hη₀ : 0 < η₀ := hkl.1.eta_pos
  have hrat : ∃ ϱ : ℚ, (ϱ : ℝ) ∈ Set.Ico 0 1 ∧ θ ≤ (ϱ : ℝ) := by
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    · obtain ⟨ϱ, h1, h2⟩ := exists_rat_btwn hθ.2
      exact ⟨ϱ, ⟨(hθ_pos.trans h1).le, h2⟩, h1.le⟩
  obtain ⟨ϱ, hϱ_mem, hθ_le⟩ := hrat
  let η : ℝ := min η₀ 1
  have hη_pos : 0 < η := lt_min hη₀ zero_lt_one
  have hp_pos : 0 < 1 - (ϱ : ℝ) := sub_pos.2 hϱ_mem.2
  have hp_le : 1 - (ϱ : ℝ) ≤ 1 := by linarith [hϱ_mem.1]
  let c : ℝ := c₀ / (1 - (ϱ : ℝ))
  have hc_pos : 0 < c := div_pos hc₀ hp_pos
  refine ⟨U, hU, η, hη_pos, c, hc_pos, ϱ, hϱ_mem,
    VariationalAnalysis.satisfiesSubdiffKLOn_iff.2
      ⟨isDesingularizingOn_mul_rpow hη_pos hc_pos hp_pos hp_le,
        fun x hx hbot htop hval ξ hξ ↦ ?_⟩⟩
  have hval₀ : (φ x).toReal ∈ Set.Ioo (φ x₀).toReal ((φ x₀).toReal + η₀) :=
    ⟨hval.1, by linarith [hval.2, min_le_left η₀ 1]⟩
  have hbase := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).2 x hx hbot htop hval₀ ξ hξ
  set r : ℝ := (φ x).toReal - (φ x₀).toReal
  have hr_pos : 0 < r := sub_pos.2 hval.1
  have hr_le_one : r ≤ 1 := by
    have hr_lt : r < η := by linarith [hval.2]
    exact hr_lt.le.trans (min_le_right _ _)
  rw [TauCeti.deriv_lojasiewiczProfile hθ.2 hr_pos] at hbase
  have hd : HasDerivAt (fun t : ℝ ↦ c * t ^ (1 - (ϱ : ℝ))) (c₀ * r ^ (-(ϱ : ℝ))) r := by
    refine ((Real.hasDerivAt_rpow_const (x := r) (p := 1 - (ϱ : ℝ))
      (Or.inl hr_pos.ne')).const_mul c).congr_deriv ?_
    have hsub : (1 : ℝ) - (ϱ : ℝ) - 1 = -(ϱ : ℝ) := by ring
    rw [hsub]
    dsimp [c]
    field_simp [hp_pos.ne']
  rw [hd.deriv]
  have hrpow : r ^ (-θ) ≤ r ^ (-(ϱ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one (neg_le_neg hθ_le)
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow hc₀.le) (norm_nonneg ξ))

/-- **Semialgebraic Kurdyka–Łojasiewicz Theorem with Rational Exponent on
`EuclideanSpace ℝ (Fin d)`**: if `ψ : EuclideanSpace ℝ (Fin d) → EReal` pulls back along
`(EuclideanSpace.equiv (Fin d) ℝ).symm` to an `IsSemialgebraicEReal` function, then at every
`x₀ : EuclideanSpace ℝ (Fin d)` there exist `U ∈ 𝓝 x₀`, `η > 0`, `c > 0`, and `ϱ : ℚ` with
`(ϱ : ℝ) ∈ Set.Ico 0 1` such that `ψ` satisfies `SatisfiesSubdiffKLOn` with profile
`t ↦ c * t ^ (1 - (ϱ : ℝ))`. -/
theorem exists_rat_exponent_subdiffKL_euclidean_of_isSemialgebraicEReal {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EReal}
    (hψ : VariationalAnalysis.IsSemialgebraicEReal
      (ψ ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ ϱ : ℚ,
      (ϱ : ℝ) ∈ Set.Ico 0 1 ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn ψ U (ψ x₀).toReal η
        (fun t ↦ c * t ^ (1 - (ϱ : ℝ))) := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  obtain ⟨U₀, hU₀, η, hη_pos, c₀, hc₀_pos, ϱ, hϱ_mem, hkl⟩ :=
    exists_rat_exponent_subdiffKL_of_isSemialgebraicEReal hψ (e.symm x₀)
  let C : ℝ := ‖(e : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1
  have hC_pos : 0 < C := by positivity
  have hp_pos : 0 < 1 - (ϱ : ℝ) := sub_pos.2 hϱ_mem.2
  have hp_le : 1 - (ϱ : ℝ) ≤ 1 := by linarith [hϱ_mem.1]
  refine ⟨e.symm ⁻¹' U₀, (e.symm.continuous.continuousAt (x := x₀)).preimage_mem_nhds hU₀,
    η, hη_pos, C * c₀, mul_pos hC_pos hc₀_pos, ϱ, hϱ_mem,
    VariationalAnalysis.satisfiesSubdiffKLOn_iff.2
      ⟨isDesingularizingOn_mul_rpow hη_pos (mul_pos hC_pos hc₀_pos) hp_pos hp_le,
        fun y hy hbot htop hval ζ hζ ↦ ?_⟩⟩
  have he_x₀ : (ψ ∘ e) (e.symm x₀) = ψ x₀ := by simp
  have he_y : (ψ ∘ e) (e.symm y) = ψ y := by simp
  set ξ : (Fin d → ℝ) →L[ℝ] ℝ := ζ.comp (e : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hξ_mem : ξ ∈ VariationalAnalysis.limitingSubdiff (ψ ∘ e) (e.symm y) :=
    (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e).2
      (by simpa using hζ)
  have hbase := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).2 (e.symm y) hy
    (by rwa [he_y]) (by rwa [he_y]) (by rwa [he_y, he_x₀]) ξ hξ_mem
  rw [he_y, he_x₀] at hbase
  set r : ℝ := (ψ y).toReal - (ψ x₀).toReal
  have hr_mem : r ∈ Set.Ioo 0 η := ⟨sub_pos.2 hval.1, by linarith [hval.2]⟩
  have hdiff₀ := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).1.differentiableAt hr_mem
  have hd_pos := (VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hkl).1.deriv_pos hr_mem
  have hderiv_scale : deriv (fun t ↦ (C * c₀) * t ^ (1 - (ϱ : ℝ))) r =
      C * deriv (fun t ↦ c₀ * t ^ (1 - (ϱ : ℝ))) r := by
    have hfun : (fun t : ℝ ↦ (C * c₀) * t ^ (1 - (ϱ : ℝ))) =
        fun t ↦ C * (c₀ * t ^ (1 - (ϱ : ℝ))) := funext fun t ↦ mul_assoc C c₀ _
    rw [hfun]
    exact (hdiff₀.hasDerivAt.const_mul C).deriv
  have hnorm : ‖ξ‖ ≤ C * ‖ζ‖ := by
    calc ‖ξ‖ ≤ ‖ζ‖ * ‖(e : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ :=
          ζ.opNorm_comp_le (e : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
      _ = ‖(e : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖ζ‖ := mul_comm _ _
      _ ≤ C * ‖ζ‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg ζ)
  rw [hderiv_scale, mul_comm C, mul_assoc]
  exact hbase.trans (mul_le_mul_of_nonneg_left hnorm hd_pos.le)

end SemialgebraicRatKL

end Papers.arxiv_2505_23273
