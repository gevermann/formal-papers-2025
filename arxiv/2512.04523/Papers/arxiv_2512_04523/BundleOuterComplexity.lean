module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Thomas Madden, Yang Zheng,
   "An accelerated proximal bundle method for convex optimization", arXiv:2512.04523 (v2),
   https://arxiv.org/abs/2512.04523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04523.BundleTermination
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Double-Loop Proximal Bundle Outer-Loop Convergence and Total Complexity

Formalization of the outer-loop monotonicity, $\mathcal{O}(1/K)$ convergence rate, and total
$\mathcal{O}(1/\varepsilon)$ inner-plus-outer iteration complexity of the double-loop proximal
bundle method (`alg:bundle`, `lemma:descent-step`) from Feng-Yi Liao, Thomas Madden, and
Yang Zheng, *An accelerated proximal bundle method for convex optimization* (`arXiv:2512.04523v2`).

## Main declarations

* `Papers.«arxiv-2512.04523».proxDescentOutput_obj_le`,
  `Papers.«arxiv-2512.04523».doubleLoopPBM_obj_antitone`,
  `Papers.«arxiv-2512.04523».doubleLoopPBM_antitone`:
  objective monotonicity along `ProxDescent` and double-loop PBM trajectories.
* `Papers.«arxiv-2512.04523».doubleLoopPBM_convergence`,
  `Papers.«arxiv-2512.04523».doubleLoopPBM_convergence_of_hasLipschitzGrad`:
  $\mathcal{O}(1/K)$ outer-loop convergence rate.
* `Papers.«arxiv-2512.04523».doubleLoopPBM_total_iters_le`,
  `Papers.«arxiv-2512.04523».doubleLoopPBM_total_iters_bound`:
  total $\mathcal{O}(1/\varepsilon)$ inner-plus-outer iteration complexity.

## Source correspondence

Read against `main.tex` (`arXiv:2512.04523v2`):

* `\label{alg:bundle}`, `\label{lemma:descent-step}` (outer loop and total complexity):
  `proxDescentOutput_obj_le`, `doubleLoopPBM_obj_antitone`, `doubleLoopPBM_antitone`,
  `doubleLoopPBM_convergence`, `doubleLoopPBM_convergence_of_hasLipschitzGrad`,
  `doubleLoopPBM_total_iters_le`, `doubleLoopPBM_total_iters_bound`.
-/

public section

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_04523

section OuterLoopComplexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any `ProxDescent(yₖ, β, ρ)` output with `0 ≤ β` and `0 ≤ ρ` achieves non-increasing objective
value `f xNext ≤ f yₖ`. -/
theorem proxDescentOutput_obj_le {f : E → ℝ} {β ρ : ℝ}
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) {yₖ xNext : E} {numNullSteps : ℕ}
    (hout : IsProxDescentOutput f β ρ yₖ xNext numNullSteps) :
    f xNext ≤ f yₖ := by
  obtain ⟨z, fModel, hbm, _, hdesc, rfl⟩ := hout
  have hval : bundleSubproblemVal fModel ρ yₖ z numNullSteps ≤ f yₖ :=
    bundleSubproblemVal_le_self hbm numNullSteps
  rw [bundleSubproblemVal_def] at hval
  have hnorm : 0 ≤ ρ / 2 * ‖z (numNullSteps + 1) - yₖ‖ ^ 2 := by positivity
  have hgap : 0 ≤ f yₖ - fModel numNullSteps (z (numNullSteps + 1)) := by linarith
  have hmul : 0 ≤ β * (f yₖ - fModel numNullSteps (z (numNullSteps + 1))) :=
    mul_nonneg hβ hgap
  rw [satisfiesDescentTest_iff] at hdesc
  linarith

/-- Stepwise objective monotonicity `f (y (k + 1)) ≤ f (y k)` along a double-loop PBM trajectory
(`alg:bundle`, `lemma:descent-step`). -/
theorem doubleLoopPBM_obj_antitone {f : E → ℝ} {β ρ : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) {y : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hdouble : IsDoubleLoopPBMSeq f β ρ y numNullSteps) (k : ℕ) :
    f (y (k + 1)) ≤ f (y k) :=
  proxDescentOutput_obj_le hβ.le hρ.le (hdouble k)

/-- Global antitonicity `Antitone (f ∘ y)` of objective values along a double-loop PBM
trajectory. -/
theorem doubleLoopPBM_antitone {f : E → ℝ} {β ρ : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) {y : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hdouble : IsDoubleLoopPBMSeq f β ρ y numNullSteps) :
    Antitone (f ∘ y) :=
  antitone_nat_of_succ_le (doubleLoopPBM_obj_antitone hβ hρ hdouble)

private lemma doubleLoopPBM_pointwise_convergence {f : E → ℝ} {β ρ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {xStar : E} (hxStar : xStar ∈ optSet f)
    {y : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hdouble : IsDoubleLoopPBMSeq f β ρ y numNullSteps) {K : ℕ} (hK : 1 ≤ K) :
    f (y K) - optVal f ≤
      (((1 - β) / β) * (f (y 0) - optVal f) + ρ / 2 * ‖y 0 - xStar‖ ^ 2) / (K : ℝ) := by
  let Φ : ℕ → ℝ := fun k ↦
    ((1 - β) / β) * (f (y k) - optVal f) + ρ / 2 * ‖y k - xStar‖ ^ 2
  have hstep : ∀ k : ℕ, (f (y (k + 1)) - optVal f) + Φ (k + 1) ≤ Φ k := by
    intro k
    obtain ⟨z, fModel, hbm, _, hdesc, hyNext⟩ := hdouble k
    rw [satisfiesDescentTest_iff, ← hyNext] at hdesc
    have hgrowth := prox_subproblem_quad_growth (hbm.model_convex (numNullSteps k)) hρ
      (hbm.trial_min (numNullSteps k)) xStar
    rw [← hyNext] at hgrowth
    have hlow : fModel (numNullSteps k) xStar ≤ f xStar :=
      hbm.lower_approx (numNullSteps k) xStar
    have hxStar_val : f xStar = optVal f := eq_optVal_of_mem_optSet hxStar
    have hnorm1 : ‖xStar - y (k + 1)‖ ^ 2 = ‖y (k + 1) - xStar‖ ^ 2 := by rw [norm_sub_rev]
    have hnorm2 : ‖xStar - y k‖ ^ 2 = ‖y k - xStar‖ ^ 2 := by rw [norm_sub_rev]
    rw [hnorm1, hnorm2] at hgrowth
    have hprox_nn : 0 ≤ ρ / 2 * ‖y (k + 1) - y k‖ ^ 2 := by positivity
    have hquad : fModel (numNullSteps k) (y (k + 1)) + ρ / 2 * ‖y (k + 1) - xStar‖ ^ 2 ≤
        optVal f + ρ / 2 * ‖y k - xStar‖ ^ 2 := by
      linarith
    have hβ_div : β * ((1 - β) / β) = 1 - β := mul_div_cancel₀ (1 - β) hβ0.ne'
    have halg : β * ((f (y (k + 1)) - optVal f) + Φ (k + 1) - Φ k) =
        (f (y (k + 1)) - f (y k) + β * (f (y k) - fModel (numNullSteps k) (y (k + 1)))) +
        β * (fModel (numNullSteps k) (y (k + 1)) + ρ / 2 * ‖y (k + 1) - xStar‖ ^ 2 -
          (optVal f + ρ / 2 * ‖y k - xStar‖ ^ 2)) := by
      simp only [Φ]
      linear_combination ((f (y (k + 1)) - optVal f) - (f (y k) - optVal f)) * hβ_div
    have hterm1 : f (y (k + 1)) - f (y k) +
        β * (f (y k) - fModel (numNullSteps k) (y (k + 1))) ≤ 0 := by
      linarith
    have hterm2 : β * (fModel (numNullSteps k) (y (k + 1)) + ρ / 2 * ‖y (k + 1) - xStar‖ ^ 2 -
        (optVal f + ρ / 2 * ‖y k - xStar‖ ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ0.le (by linarith)
    have hprod_le : β * ((f (y (k + 1)) - optVal f) + Φ (k + 1) - Φ k) ≤ 0 := by linarith
    have hdiff_le : (f (y (k + 1)) - optVal f) + Φ (k + 1) - Φ k ≤ 0 :=
      nonpos_of_mul_nonpos_right hprod_le hβ0
    linarith
  have hsum_le : ∀ m : ℕ, ∑ k ∈ range m, (f (y (k + 1)) - optVal f) + Φ m ≤ Φ 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      linarith [hstep m]
  have hΦK_nn : 0 ≤ Φ K := by
    have hgap_nn : 0 ≤ f (y K) - optVal f := sub_nonneg.2 (optVal_le_of_mem_optSet hxStar (y K))
    have h1β_nn : 0 ≤ (1 - β) / β := div_nonneg (sub_nonneg.2 hβ1.le) hβ0.le
    have hnorm_nn : 0 ≤ ρ / 2 * ‖y K - xStar‖ ^ 2 := by positivity
    simp only [Φ]
    nlinarith
  have hsum_bd : ∑ k ∈ range K, (f (y (k + 1)) - optVal f) ≤ Φ 0 := by
    linarith [hsum_le K]
  dsimp only [Φ] at hsum_bd
  have hant : Antitone (f ∘ y) := doubleLoopPBM_antitone hβ0 hρ hdouble
  have hK_mul : (f (y K) - optVal f) * (K : ℝ) ≤
      ∑ k ∈ range K, (f (y (k + 1)) - optVal f) := by
    calc (f (y K) - optVal f) * (K : ℝ)
        = ∑ _k ∈ range K, (f (y K) - optVal f) := by
          simp [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ k ∈ range K, (f (y (k + 1)) - optVal f) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hle : k + 1 ≤ K := mem_range.mp hk
          exact sub_le_sub_right (hant hle) (optVal f)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  exact (le_div_iff₀ hK_pos).2 (by linarith)

/-- Outer-loop $\mathcal{O}(1/K)$ convergence rate of the double-loop proximal bundle method
(`alg:bundle`, `lemma:descent-step`): for `0 < β < 1`, `0 < ρ`, `(optSet f).Nonempty`, and `1 ≤ K`,
`f (y K) - optVal f ≤ (((1 - β) / β) * (f (y 0) - optVal f) +
  (ρ / 2) * Metric.infDist (y 0) (optSet f) ^ 2) / K`. -/
theorem doubleLoopPBM_convergence {f : E → ℝ} {β ρ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    (hne : (optSet f).Nonempty)
    {y : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hdouble : IsDoubleLoopPBMSeq f β ρ y numNullSteps) {K : ℕ} (hK : 1 ≤ K) :
    f (y K) - optVal f ≤
      (((1 - β) / β) * (f (y 0) - optVal f) +
        ρ / 2 * Metric.infDist (y 0) (optSet f) ^ 2) / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  set a := ((1 - β) / β) * (f (y 0) - optVal f)
  set b := (K : ℝ) * (f (y K) - optVal f)
  have hinf : b - a ≤ ρ / 2 * Metric.infDist (y 0) (optSet f) ^ 2 := by
    by_cases hba : b - a ≤ 0
    · have hnn : 0 ≤ ρ / 2 * Metric.infDist (y 0) (optSet f) ^ 2 := by positivity
      linarith
    · push Not at hba
      refine le_mul_infDist_sq_of_forall_mem hne (y 0) (by positivity) hba.le
        fun xStar hxStar ↦ ?_
      have hpt := (le_div_iff₀ hK_pos).1
        (doubleLoopPBM_pointwise_convergence hβ0 hβ1 hρ hxStar hdouble hK)
      rw [dist_eq_norm]
      linarith
  rw [le_div_iff₀ hK_pos]
  linarith

private lemma sub_optVal_le_half_mul_infDist_sq {f : E → ℝ} {g : E → E} {M : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f g) (hne : (optSet f).Nonempty) (x : E) :
    f x - optVal f ≤ M / 2 * Metric.infDist x (optSet f) ^ 2 := by
  have hM : 0 ≤ M := hsmooth.nonneg
  obtain ⟨x₀Star, hx₀Star⟩ := hne
  have hsub_nn : 0 ≤ f x - optVal f := sub_nonneg.2 (optVal_le_of_mem_optSet hx₀Star x)
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hpt := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hx₀Star x
    rw [eq_optVal_of_mem_optSet hx₀Star] at hpt
    simp only [zero_div, zero_mul] at hpt ⊢
    linarith
  · refine le_mul_infDist_sq_of_forall_mem ⟨x₀Star, hx₀Star⟩ x (by positivity) hsub_nn
      fun xStar hxStar ↦ ?_
    have hpt := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hxStar x
    rw [eq_optVal_of_mem_optSet hxStar, ← dist_eq_norm] at hpt
    linarith

/-- Smooth outer-loop $\mathcal{O}(1/K)$ convergence corollary for `M`-smooth `f`
(`lemma:descent-step`): bounding
`f (y 0) - optVal f ≤ (M / 2) * Metric.infDist (y 0) (optSet f) ^ 2` gives
`f (y K) - optVal f ≤ (((1 - β) / β) * (M / 2) + ρ / 2) *
  Metric.infDist (y 0) (optSet f) ^ 2 / K`. -/
theorem doubleLoopPBM_convergence_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    (hne : (optSet f).Nonempty)
    {y : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hdouble : IsDoubleLoopPBMSeq f β ρ y numNullSteps) {K : ℕ} (hK : 1 ≤ K) :
    f (y K) - optVal f ≤
      (((1 - β) / β * (M / 2) + ρ / 2) * Metric.infDist (y 0) (optSet f) ^ 2) / (K : ℝ) := by
  have hconv_bd := doubleLoopPBM_convergence hβ0 hβ1 hρ hne hdouble hK
  have hinit_bd := sub_optVal_le_half_mul_infDist_sq hsmooth hne (y 0)
  have h1β_nn : 0 ≤ (1 - β) / β := div_nonneg (sub_nonneg.2 hβ1.le) hβ0.le
  have hmul : ((1 - β) / β) * (f (y 0) - optVal f) ≤
      ((1 - β) / β) * (M / 2 * Metric.infDist (y 0) (optSet f) ^ 2) :=
    mul_le_mul_of_nonneg_left hinit_bd h1β_nn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hnum : ((1 - β) / β) * (f (y 0) - optVal f) +
      ρ / 2 * Metric.infDist (y 0) (optSet f) ^ 2 ≤
      ((1 - β) / β * (M / 2) + ρ / 2) * Metric.infDist (y 0) (optSet f) ^ 2 := by
    linarith
  exact hconv_bd.trans (div_le_div_of_nonneg_right hnum hK_pos.le)

/-- Total inner-plus-outer iteration complexity $\mathcal{O}(1/\varepsilon)$ of the double-loop
proximal bundle method (`alg:bundle`, `lemma:descent-step`): for any `ε > 0`, taking
`K = max 1 ⌈((((1 - β) / β) * (M / 2) + ρ / 2) * Metric.infDist (y 0) (optSet f) ^ 2) / ε⌉₊`
yields `f (y K) - optVal f ≤ ε` while the cumulative inner+outer step count
`∑ k ∈ range K, (numNullSteps k + 1)` is bounded by
`(16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) * (C₀ / ε + 1)`. -/
theorem doubleLoopPBM_total_iters_le {f : E → ℝ} {g : E → E} {M ρ β ε : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    (hne : (optSet f).Nonempty) (hε : 0 < ε)
    {y : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hdouble : IsDoubleLoopPBMSeq f β ρ y numNullSteps) :
    ∃ K : ℕ, 1 ≤ K ∧ f (y K) - optVal f ≤ ε ∧
      ((∑ k ∈ range K, (numNullSteps k + 1) : ℕ) : ℝ) ≤
        (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) *
          (((((1 - β) / β) * (M / 2) + ρ / 2) *
            Metric.infDist (y 0) (optSet f) ^ 2) / ε + 1) := by
  have hM : 0 ≤ M := hsmooth.nonneg
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  set C₀ := (((1 - β) / β) * (M / 2) + ρ / 2) * Metric.infDist (y 0) (optSet f) ^ 2
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hdiv_nn : 0 ≤ C₀ / ε := div_nonneg hC₀_nn hε.le
  set K := max 1 ⌈C₀ / ε⌉₊
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK1)
  refine ⟨K, hK1, ?_, ?_⟩
  · have hconv_bd :=
      doubleLoopPBM_convergence_of_hasLipschitzGrad hsmooth hβ0 hβ1 hρ hne hdouble hK1
    have hle_K : C₀ / ε ≤ (K : ℝ) :=
      (Nat.le_ceil (C₀ / ε)).trans (by exact_mod_cast le_max_right 1 ⌈C₀ / ε⌉₊)
    have hmul : C₀ ≤ ε * (K : ℝ) := by
      have h1 := (div_le_iff₀ hε).1 hle_K
      linarith
    have hdiv_K : C₀ / (K : ℝ) ≤ ε := (div_le_iff₀ hK_pos).2 hmul
    exact hconv_bd.trans hdiv_K
  · have hsum : ((∑ k ∈ range K, (numNullSteps k + 1) : ℕ) : ℝ) ≤
        (K : ℝ) * (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) :=
      sum_add_one_le_mul_of_forall_le fun k _ ↦
        proxDescentOutput_inner_iters_le hconv hsmooth hβ0 hβ1 hρ (hdouble k)
    have hK_le : (K : ℝ) ≤ C₀ / ε + 1 := by
      rcases le_or_gt ⌈C₀ / ε⌉₊ 1 with hle | hgt
      · have hK_eq : K = 1 := max_eq_left hle
        rw [hK_eq]
        norm_num
        exact hdiv_nn
      · have hK_eq : K = ⌈C₀ / ε⌉₊ := max_eq_right hgt.le
        rw [hK_eq]
        exact (Nat.ceil_lt_add_one hdiv_nn).le
    have hconst_nn : 0 ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by positivity
    calc ((∑ k ∈ range K, (numNullSteps k + 1) : ℕ) : ℝ)
        ≤ (K : ℝ) * (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) := hsum
      _ ≤ (C₀ / ε + 1) * (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) :=
          mul_le_mul_of_nonneg_right hK_le hconst_nn
      _ = (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) * (C₀ / ε + 1) := by ring

/-- Universal horizon form of the $\mathcal{O}(1/\varepsilon)$ total iteration complexity for
`alg:bundle` (`lemma:descent-step`). -/
theorem doubleLoopPBM_total_iters_bound {f : E → ℝ} {g : E → E} {M ρ β ε : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    (hne : (optSet f).Nonempty) (hε : 0 < ε)
    {y : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hdouble : IsDoubleLoopPBMSeq f β ρ y numNullSteps) :
    (∀ T : ℕ, (T : ℝ) ≤
        ((((1 - β) / β) * (M / 2) + ρ / 2) * Metric.infDist (y 0) (optSet f) ^ 2) / ε →
      ((∑ k ∈ range T, (numNullSteps k + 1) : ℕ) : ℝ) ≤
        (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) *
          (((((1 - β) / β) * (M / 2) + ρ / 2) *
            Metric.infDist (y 0) (optSet f) ^ 2) / ε)) ∧
    (∀ K : ℕ, 1 ≤ K →
      ((((1 - β) / β) * (M / 2) + ρ / 2) * Metric.infDist (y 0) (optSet f) ^ 2) / ε ≤ (K : ℝ) →
      f (y K) - optVal f ≤ ε) := by
  have hM : 0 ≤ M := hsmooth.nonneg
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  set C₀ := (((1 - β) / β) * (M / 2) + ρ / 2) * Metric.infDist (y 0) (optSet f) ^ 2
  refine ⟨fun T hT ↦ ?_, fun K hK1 hK ↦ ?_⟩
  · have hsum : ((∑ k ∈ range T, (numNullSteps k + 1) : ℕ) : ℝ) ≤
        (T : ℝ) * (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) :=
      sum_add_one_le_mul_of_forall_le fun k _ ↦
        proxDescentOutput_inner_iters_le hconv hsmooth hβ0 hβ1 hρ (hdouble k)
    have hconst_nn : 0 ≤ 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3) := by positivity
    calc ((∑ k ∈ range T, (numNullSteps k + 1) : ℕ) : ℝ)
        ≤ (T : ℝ) * (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) := hsum
      _ ≤ (C₀ / ε) * (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) :=
          mul_le_mul_of_nonneg_right hT hconst_nn
      _ = (16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)) * (C₀ / ε) := by ring
  · have hconv_bd :=
      doubleLoopPBM_convergence_of_hasLipschitzGrad hsmooth hβ0 hβ1 hρ hne hdouble hK1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK1)
    have hmul : C₀ ≤ ε * (K : ℝ) := by
      have h1 := (div_le_iff₀ hε).1 hK
      linarith
    have hdiv_K : C₀ / (K : ℝ) ≤ ε := (div_le_iff₀ hK_pos).2 hmul
    exact hconv_bd.trans hdiv_K

end OuterLoopComplexity

end Papers.arxiv_2512_04523
