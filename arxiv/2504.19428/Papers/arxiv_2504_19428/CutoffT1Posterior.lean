/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.CutoffT1Bounds

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Single-Founder Cutoff Posterior and Improper Uniform Posterior Law on $T_1$

Formalizes the single-founder ($x_0 \to 0^+$) cutoff posterior density
`singleFounderCutoffPosteriorT1` on $(0, \Lambda]$, its dominated-convergence derivation from
`cutoffPosteriorT1`, the improper-cutoff ($\Lambda \to \infty$) limiting posterior density
`unifT1PosteriorDensity` on $(0, \infty)$ with drift-sign symmetry
$\alpha \leftrightarrow |\alpha|$, its derivative representation, and the induced genuine
probability measure `unifT1PosteriorMeasure` from Burden and Griffiths, *The Feller diffusion
conditioned on a single ancestral founder* (`arXiv:2504.19428`). All declarations are proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.19428».singleFounderCutoffPosteriorT1`,
  `Papers.«arxiv-2504.19428».integrableOn_fellerMu_div_fellerBeta_mul_exp`,
  `Papers.«arxiv-2504.19428».integral_fellerMu_div_fellerBeta_mul_exp_Ioc`,
  `Papers.«arxiv-2504.19428».integral_singleFounderCutoffPosteriorT1_eq_one`,
  `Papers.«arxiv-2504.19428».tendsto_cutoffPosteriorT1_x0`: single-founder cutoff posterior density
  on $(0, \Lambda]$, exact evaluation $\frac{2}{x} e^{-x / \beta(\Lambda; \alpha)}$ of its
  normalizing integral, unit normalization, and $x_0 \to 0^+$ convergence from `cutoffPosteriorT1`.
* `Papers.«arxiv-2504.19428».unifT1PosteriorDensity`,
  `Papers.«arxiv-2504.19428».unifT1PosteriorDensity_hasDerivAt`,
  `Papers.«arxiv-2504.19428».unifT1PosteriorDensity_eq_deriv`,
  `Papers.«arxiv-2504.19428».lemma_posteriorT1_limit`,
  `Papers.«arxiv-2504.19428».integral_unifT1PosteriorDensity_eq_one`: improper-uniform-$T_1$
  posterior density $\frac{x}{2}\frac{\mu(t; |\alpha|)}{\beta(t; |\alpha|)}
  e^{-x / \beta(t; |\alpha|)} = \frac{d}{dt} e^{-x / \beta(t; |\alpha|)}$, $\Lambda \to \infty$
  posterior convergence for all $\alpha \in \mathbb{R}$, and unit normalization on $(0, \infty)$.
* `Papers.«arxiv-2504.19428».unifT1PosteriorMeasure`,
  `Papers.«arxiv-2504.19428».isProbabilityMeasure_unifT1PosteriorMeasure`: genuine probability
  measure on $\mathbb{R}$ with Lebesgue density `unifT1PosteriorDensity`.

## Source correspondence

* Section 5 (`\label{sec:UnifT1}`):
  - Definition (single-founder cutoff uniform prior posterior on $T_1$):
    `singleFounderCutoffPosteriorT1`, `integral_fellerMu_div_fellerBeta_mul_exp_Ioc`,
    `integral_singleFounderCutoffPosteriorT1_eq_one`, `tendsto_cutoffPosteriorT1_x0`.
  - Lemma 4 (`\label{lemma:PosteriorT1}`, `\label{uniformPosteriorT1}`):
    `unifT1PosteriorDensity`, `unifT1PosteriorDensity_hasDerivAt`,
    `unifT1PosteriorDensity_eq_deriv`, `lemma_posteriorT1_limit`,
    `integral_unifT1PosteriorDensity_eq_one`, `unifT1PosteriorMeasure`,
    `isProbabilityMeasure_unifT1PosteriorMeasure`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Single-Founder Cutoff Posterior Density on $T_1$ -/

/-- Single-founder ($x_0 \to 0^+$) cutoff posterior density of $T_1$ given $X(T_1) = x > 0$ and a
uniform prior on $[0, \Lambda]$:
$$f_{T_1 \mid X(T_1) = x}^{(\Lambda)}(t) =
\frac{\frac{\mu(t; \alpha)}{\beta(t; \alpha)} e^{-x / \beta(t; \alpha)}}
{\int_0^\Lambda \frac{\mu(\xi; \alpha)}{\beta(\xi; \alpha)} e^{-x / \beta(\xi; \alpha)}\,d\xi},
\qquad 0 < t \le \Lambda.$$ -/
def singleFounderCutoffPosteriorT1 (α Λ x t : ℝ) : ℝ :=
  if 0 < t ∧ t ≤ Λ then
    (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t)) /
      ∫ ξ in Set.Ioc 0 Λ, fellerMu α ξ / fellerBeta α ξ * Real.exp (-x / fellerBeta α ξ)
  else 0

/-- Definitional unfolding of `singleFounderCutoffPosteriorT1`. -/
theorem singleFounderCutoffPosteriorT1_def (α Λ x t : ℝ) :
    singleFounderCutoffPosteriorT1 α Λ x t =
      if 0 < t ∧ t ≤ Λ then
        (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t)) /
          ∫ ξ in Set.Ioc 0 Λ, fellerMu α ξ / fellerBeta α ξ * Real.exp (-x / fellerBeta α ξ)
      else 0 := (rfl)

/-- On $(0, \Lambda]$, `singleFounderCutoffPosteriorT1` evaluates to the normalized single-founder
kernel. -/
@[simp, grind =]
theorem singleFounderCutoffPosteriorT1_of_mem (α Λ x : ℝ) {t : ℝ} (ht0 : 0 < t) (htΛ : t ≤ Λ) :
    singleFounderCutoffPosteriorT1 α Λ x t =
      (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t)) /
        ∫ ξ in Set.Ioc 0 Λ, fellerMu α ξ / fellerBeta α ξ * Real.exp (-x / fellerBeta α ξ) := by
  simp [singleFounderCutoffPosteriorT1_def, ht0, htΛ]

/-- Outside $(0, \Lambda]$, `singleFounderCutoffPosteriorT1` vanishes. -/
theorem singleFounderCutoffPosteriorT1_of_notMem (α Λ x : ℝ) {t : ℝ} (ht : ¬(0 < t ∧ t ≤ Λ)) :
    singleFounderCutoffPosteriorT1 α Λ x t = 0 := by
  simp [singleFounderCutoffPosteriorT1_def, ht]

/-- Nonnegativity of `singleFounderCutoffPosteriorT1`. -/
theorem singleFounderCutoffPosteriorT1_nonneg (α Λ x t : ℝ) :
    0 ≤ singleFounderCutoffPosteriorT1 α Λ x t := by
  rw [singleFounderCutoffPosteriorT1_def]
  split_ifs with h
  · have hμ := fellerMu_pos α h.1
    have hβ := fellerBeta_pos α h.1
    refine div_nonneg (by positivity) ?_
    exact setIntegral_nonneg measurableSet_Ioc fun ξ hξ ↦ by
      have hμ' := fellerMu_pos α hξ.1; have hβ' := fellerBeta_pos α hξ.1; positivity
  · exact le_rfl

/-- Integrability of $\xi \mapsto (\mu(\xi; \alpha) / \beta(\xi; \alpha))
e^{-x / \beta(\xi; \alpha)}$ on $(0, \infty)$ for all $\alpha \in \mathbb{R}$ and $x > 0$. -/
theorem integrableOn_fellerMu_div_fellerBeta_mul_exp (α : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun ξ ↦ fellerMu α ξ / fellerBeta α ξ * Real.exp (-x / fellerBeta α ξ))
      (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else (2 / x) * Real.exp (-x / fellerBeta α t)
  have hlim_zero : Tendsto (fun t ↦ (2 / x) * Real.exp (-x / fellerBeta α t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ -x * (fellerBeta α t)⁻¹) (𝓝[>] 0) atBot :=
      (tendsto_inv_fellerBeta_nhdsGT_zero α).const_mul_atTop_of_neg (neg_lt_zero.mpr hx)
    have h2 : Tendsto (fun t ↦ Real.exp (-x / fellerBeta α t)) (𝓝[>] 0) (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp h1).congr fun t ↦ by
        change Real.exp (-x * (fellerBeta α t)⁻¹) = _; rw [div_eq_mul_inv]
    simpa using h2.const_mul (2 / x)
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g], ← Set.Ioi_union_left, nhdsWithin_union,
      tendsto_sup]
    refine ⟨hlim_zero.congr' ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [g, not_le.mpr ht]
    · rw [nhdsWithin_singleton]; simpa [g] using tendsto_pure_nhds g 0
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g
      ((fellerMu α t / fellerBeta α t) * Real.exp (-x / fellerBeta α t)) t := by
    intro t ht
    have h1 := (hasDerivAt_exp_neg_div_fellerBeta α (x := x) ht).const_mul (2 / x)
    have heq : (fun s ↦ (2 / x) * Real.exp (-x / fellerBeta α s)) =ᶠ[𝓝 t] g := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
      simp [g, not_le.mpr hs]
    have h2 := h1.congr_of_eventuallyEq heq.symm
    have hval : (2 / x) * (x * fellerMu α t / (2 * fellerBeta α t) *
        Real.exp (-x / fellerBeta α t)) =
        (fellerMu α t / fellerBeta α t) * Real.exp (-x / fellerBeta α t) := by
      field_simp [hx.ne']
    rwa [hval] at h2
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ (fellerMu α t / fellerBeta α t) * Real.exp (-x / fellerBeta α t) := fun t ht ↦
    mul_nonneg (div_nonneg (fellerMu_pos α ht).le (fellerBeta_pos α ht).le) (Real.exp_pos _).le
  have hlim_top : Tendsto g atTop
      (𝓝 (if 0 ≤ α then 2 / x else (2 / x) * Real.exp (2 * α * x))) := by
    have heq : (fun t ↦ (2 / x) * Real.exp (-x / fellerBeta α t)) =ᶠ[atTop] g := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [g, not_le.mpr ht]
    refine Tendsto.congr' heq ?_
    split_ifs with hα
    · have h1 : Tendsto (fun t ↦ -x * (fellerBeta α t)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_fellerBeta_atTop_of_nonneg hα).const_mul (-x)
      have h2 : Tendsto (fun t ↦ Real.exp (-x / fellerBeta α t)) atTop (𝓝 1) := by
        have hc : Tendsto (fun t ↦ Real.exp (-x * (fellerBeta α t)⁻¹)) atTop (𝓝 1) := by
          simpa only [Function.comp_def, Real.exp_zero] using
            (Real.continuous_exp.tendsto 0).comp h1
        exact hc.congr fun t ↦ by rw [div_eq_mul_inv]
      simpa using h2.const_mul (2 / x)
    · push Not at hα
      have h1 : Tendsto (fun t ↦ -x * (fellerBeta α t)⁻¹) atTop (𝓝 (2 * α * x)) := by
        have h := (tendsto_inv_fellerBeta_atTop_of_neg hα).const_mul (-x)
        rwa [show -x * (-2 * α) = 2 * α * x by ring] at h
      have h2 : Tendsto (fun t ↦ Real.exp (-x / fellerBeta α t)) atTop
          (𝓝 (Real.exp (2 * α * x))) :=
        ((Real.continuous_exp.tendsto (2 * α * x)).comp h1).congr fun t ↦ by
          change Real.exp (-x * (fellerBeta α t)⁻¹) = _; rw [div_eq_mul_inv]
      exact h2.const_mul (2 / x)
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg hlim_top

/-- Exact evaluation of the finite-cutoff single-founder normalizing integral: for $\Lambda > 0$
and $x > 0$,
$$\int_0^\Lambda \frac{\mu(\xi; \alpha)}{\beta(\xi; \alpha)} e^{-x / \beta(\xi; \alpha)}\,d\xi =
\frac{2}{x} e^{-x / \beta(\Lambda; \alpha)}.$$ -/
theorem integral_fellerMu_div_fellerBeta_mul_exp_Ioc (α : ℝ) {Λ x : ℝ} (hΛ : 0 < Λ) (hx : 0 < x) :
    ∫ ξ in Set.Ioc 0 Λ, fellerMu α ξ / fellerBeta α ξ * Real.exp (-x / fellerBeta α ξ) =
      (2 / x) * Real.exp (-x / fellerBeta α Λ) := by
  have hint := integrableOn_fellerMu_div_fellerBeta_mul_exp α hx
  have hfull := integral_fellerMu_div_fellerBeta_mul_exp α hx
  let g : ℝ → ℝ := fun t ↦ (2 / x) * Real.exp (-x / fellerBeta α t)
  have hderiv : ∀ t ∈ Set.Ici Λ, HasDerivAt g
      (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t)) t := fun t ht ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le hΛ ht
    have h1 := (hasDerivAt_exp_neg_div_fellerBeta α (x := x) ht0).const_mul (2 / x)
    have hval : (2 / x) * (x * fellerMu α t / (2 * fellerBeta α t) *
        Real.exp (-x / fellerBeta α t)) =
        fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t) := by
      field_simp [hx.ne']
    rwa [hval] at h1
  have hlim_top : Tendsto g atTop
      (𝓝 (if 0 ≤ α then 2 / x else (2 / x) * Real.exp (2 * α * x))) := by
    split_ifs with hα
    · have h1 : Tendsto (fun t ↦ -x * (fellerBeta α t)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_fellerBeta_atTop_of_nonneg hα).const_mul (-x)
      have h2 : Tendsto (fun t ↦ Real.exp (-x / fellerBeta α t)) atTop (𝓝 1) := by
        have hc : Tendsto (fun t ↦ Real.exp (-x * (fellerBeta α t)⁻¹)) atTop (𝓝 1) := by
          simpa only [Function.comp_def, Real.exp_zero] using
            (Real.continuous_exp.tendsto 0).comp h1
        exact hc.congr fun t ↦ by rw [div_eq_mul_inv]
      simpa [g] using h2.const_mul (2 / x)
    · push Not at hα
      have h1 : Tendsto (fun t ↦ -x * (fellerBeta α t)⁻¹) atTop (𝓝 (2 * α * x)) := by
        have h := (tendsto_inv_fellerBeta_atTop_of_neg hα).const_mul (-x)
        rwa [show -x * (-2 * α) = 2 * α * x by ring] at h
      have h2 : Tendsto (fun t ↦ Real.exp (-x / fellerBeta α t)) atTop
          (𝓝 (Real.exp (2 * α * x))) :=
        ((Real.continuous_exp.tendsto (2 * α * x)).comp h1).congr fun t ↦ by
          change Real.exp (-x * (fellerBeta α t)⁻¹) = _; rw [div_eq_mul_inv]
      simpa [g] using h2.const_mul (2 / x)
  have htail : ∫ t in Set.Ioi Λ, fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t) =
      (if 0 ≤ α then 2 / x else (2 / x) * Real.exp (2 * α * x)) - g Λ :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t ht ↦ by
      have ht0 : 0 < t := lt_trans hΛ ht
      have := fellerMu_pos α ht0; have := fellerBeta_pos α ht0; positivity) hlim_top
  rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le] at hfull
  rw [setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hΛ.le)),
    htail] at hfull
  dsimp only [g] at hfull
  linarith

/-- Unit normalization of `singleFounderCutoffPosteriorT1` on $(0, \infty)$ for $\Lambda, x > 0$.
-/
theorem integral_singleFounderCutoffPosteriorT1_eq_one (α : ℝ) {Λ x : ℝ} (hΛ : 0 < Λ)
    (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), singleFounderCutoffPosteriorT1 α Λ x t = 1 := by
  have hden := integral_fellerMu_div_fellerBeta_mul_exp_Ioc α hΛ hx
  have hden_pos : 0 < (2 / x) * Real.exp (-x / fellerBeta α Λ) := by positivity
  have hint : IntegrableOn (singleFounderCutoffPosteriorT1 α Λ x) (Set.Ioi 0) := by
    have hb := integrableOn_fellerMu_div_fellerBeta_mul_exp α hx
    rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le, integrableOn_union]
    refine ⟨IntegrableOn.congr_fun ((hb.mono_set Set.Ioc_subset_Ioi_self).div_const _)
      (fun t ht ↦ (singleFounderCutoffPosteriorT1_of_mem α Λ x ht.1 ht.2).symm) measurableSet_Ioc,
      IntegrableOn.congr_fun integrableOn_zero (fun t ht ↦ by
        simp [singleFounderCutoffPosteriorT1_def, not_le.mpr (Set.mem_Ioi.mp ht)])
        measurableSet_Ioi⟩
  rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
    (hint.mono_set (Set.Ioi_subset_Ioi hΛ.le))]
  have h1 : ∫ t in Set.Ioc 0 Λ, singleFounderCutoffPosteriorT1 α Λ x t = 1 := by
    have heq : Set.EqOn (singleFounderCutoffPosteriorT1 α Λ x)
        (fun t ↦ (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t)) /
          ∫ ξ in Set.Ioc 0 Λ, fellerMu α ξ / fellerBeta α ξ * Real.exp (-x / fellerBeta α ξ))
        (Set.Ioc 0 Λ) := fun t ht ↦ singleFounderCutoffPosteriorT1_of_mem α Λ x ht.1 ht.2
    rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_div, hden, div_self hden_pos.ne']
  have h2 : ∫ t in Set.Ioi Λ, singleFounderCutoffPosteriorT1 α Λ x t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      simp [singleFounderCutoffPosteriorT1_def, not_le.mpr ht]
  rw [h1, h2, add_zero]

/-- Single-founder ($x_0 \to 0^+$) limit of the cutoff posterior density `cutoffPosteriorT1`:
for fixed $\Lambda > 0$, $x > 0$, and $0 < t \le \Lambda$,
$$\lim_{x_0 \to 0^+} f_{T_1 \mid X(T_1) = x}^{(\Lambda)}(t; x_0) =
f_{T_1 \mid X(T_1) = x}^{(\Lambda)}(t).$$ -/
theorem tendsto_cutoffPosteriorT1_x0 (α : ℝ) {Λ x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (htΛ : t ≤ Λ) :
    Tendsto (fun x₀ ↦ cutoffPosteriorT1 α Λ x₀ x t) (𝓝[>] 0)
      (𝓝 (singleFounderCutoffPosteriorT1 α Λ x t)) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le ht htΛ
  let C : ℝ := 1 + 2 * |α| * fellerBeta α Λ
  have hC : 0 < C := by have := fellerBeta_pos α hΛ; positivity
  let δ : ℝ := x / (16 * C)
  have hδ : 0 < δ := by positivity
  let dom : ℝ → ℝ := fun ξ ↦ fellerMu α ξ / fellerBeta α ξ * Real.exp (-(x / 2) / fellerBeta α ξ)
  have hdom_int : IntegrableOn dom (Set.Ioc 0 Λ) :=
    (integrableOn_fellerMu_div_fellerBeta_mul_exp α (half_pos hx)).mono_set Set.Ioc_subset_Ioi_self
  have hden_tend : Tendsto
      (fun x₀ ↦ ∫ ξ in Set.Ioc 0 Λ, fellerRegularDensity α x₀ x ξ / x₀) (𝓝[>] 0)
      (𝓝 (∫ ξ in Set.Ioc 0 Λ,
        fellerMu α ξ / fellerBeta α ξ * Real.exp (-x / fellerBeta α ξ))) := by
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
      exact (((continuousOn_fellerRegularDensity_t α hx₀ hx).mono
        Set.Ioc_subset_Ioi_self).div_const x₀).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioc_mem_nhdsGT hδ] with x₀ hx₀
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      have hnn : 0 ≤ fellerRegularDensity α x₀ x ξ / x₀ :=
        div_nonneg (fellerRegularDensity_nonneg α hx₀.1.le x hξ.1) hx₀.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact fellerRegularDensity_le_small_x0 α hx₀.1 hx hξ.1 hξ.2 hx₀.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      exact fellerRegularDensity_div_x0_tendsto α hx hξ.1
  have hnum_tend := fellerRegularDensity_div_x0_tendsto α hx ht
  have hden_ne : ∫ ξ in Set.Ioc 0 Λ,
      fellerMu α ξ / fellerBeta α ξ * Real.exp (-x / fellerBeta α ξ) ≠ 0 := by
    rw [integral_fellerMu_div_fellerBeta_mul_exp_Ioc α hΛ hx]; positivity
  have hquot := hnum_tend.div hden_tend hden_ne
  rw [← singleFounderCutoffPosteriorT1_of_mem α Λ x ht htΛ] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
  rw [cutoffPosteriorT1_of_mem α Λ x₀ x ht htΛ]
  change (fellerRegularDensity α x₀ x t / x₀) /
      (∫ ξ in Set.Ioc 0 Λ, fellerRegularDensity α x₀ x ξ / x₀) = _
  rw [integral_div]
  field_simp [hx₀.ne']

/-! ### Improper-Uniform-$T_1$ Posterior Density and Probability Measure -/

/-- Improper-uniform-$T_1$ posterior density of $T_1$ given $X(T_1) = x > 0$:
$$f_{T_1 \mid X(T_1) = x}^{\mathrm{unif}\,T_1}(t) =
\frac{x}{2} \frac{\mu(t; |\alpha|)}{\beta(t; |\alpha|)} e^{-x / \beta(t; |\alpha|)},
\qquad t > 0,$$
and $0$ for $t \le 0$. -/
def unifT1PosteriorDensity (α x t : ℝ) : ℝ :=
  if 0 < t then (x / 2) * (fellerMu |α| t / fellerBeta |α| t) * Real.exp (-x / fellerBeta |α| t)
  else 0

/-- Definitional unfolding of `unifT1PosteriorDensity`. -/
theorem unifT1PosteriorDensity_def (α x t : ℝ) :
    unifT1PosteriorDensity α x t =
      if 0 < t then
        (x / 2) * (fellerMu |α| t / fellerBeta |α| t) * Real.exp (-x / fellerBeta |α| t)
      else 0 := (rfl)

/-- For $t > 0$, `unifT1PosteriorDensity` evaluates to
$\frac{x}{2} \frac{\mu(t; |\alpha|)}{\beta(t; |\alpha|)} e^{-x / \beta(t; |\alpha|)}$. -/
@[simp, grind =]
theorem unifT1PosteriorDensity_of_pos (α x : ℝ) {t : ℝ} (ht : 0 < t) :
    unifT1PosteriorDensity α x t =
      (x / 2) * (fellerMu |α| t / fellerBeta |α| t) * Real.exp (-x / fellerBeta |α| t) := by
  simp [unifT1PosteriorDensity_def, ht]

/-- On $t \le 0$, `unifT1PosteriorDensity` vanishes. -/
theorem unifT1PosteriorDensity_of_nonpos (α x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    unifT1PosteriorDensity α x t = 0 := by
  simp [unifT1PosteriorDensity_def, not_lt.mpr ht]

/-- Nonnegativity of `unifT1PosteriorDensity` for $x \ge 0$. -/
theorem unifT1PosteriorDensity_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    0 ≤ unifT1PosteriorDensity α x t := by
  rw [unifT1PosteriorDensity_def]
  split_ifs with ht
  · have hμ := fellerMu_pos |α| ht; have hβ := fellerBeta_pos |α| ht; positivity
  · exact le_rfl

/-- Borel measurability of `unifT1PosteriorDensity α x`. -/
theorem measurable_unifT1PosteriorDensity (α x : ℝ) :
    Measurable (unifT1PosteriorDensity α x) := by
  have hfun : unifT1PosteriorDensity α x = (Set.Ioi (0 : ℝ)).indicator
      (fun t ↦ (x / 2) * (fellerMu |α| t / fellerBeta |α| t) *
        Real.exp (-x / fellerBeta |α| t)) := by
    ext t; by_cases ht : 0 < t
    · simp [ht]
    · rw [Set.indicator_of_notMem ht, unifT1PosteriorDensity_of_nonpos α x (not_lt.mp ht)]
  rw [hfun]
  exact ((measurable_const.mul ((measurable_fellerMu |α|).div
    (measurable_fellerBeta |α|))).mul (Real.measurable_exp.comp
    (measurable_const.div (measurable_fellerBeta |α|)))).indicator measurableSet_Ioi

/-- Integrability of `unifT1PosteriorDensity α x` on $(0, \infty)$ for $x > 0$. -/
theorem integrableOn_unifT1PosteriorDensity_Ioi (α : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (unifT1PosteriorDensity α x) (Set.Ioi 0) := by
  refine IntegrableOn.congr_fun
    ((integrableOn_fellerMu_div_fellerBeta_mul_exp |α| hx).const_mul (x / 2))
    (fun t ht ↦ ?_) measurableSet_Ioi
  rw [unifT1PosteriorDensity_of_pos α x ht]; ring

/-- Integrability of `unifT1PosteriorDensity α x` over $\mathbb{R}$ for $x > 0$. -/
theorem integrable_unifT1PosteriorDensity (α : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (unifT1PosteriorDensity α x) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨IntegrableOn.congr_fun integrableOn_zero
    (fun t ht ↦ (unifT1PosteriorDensity_of_nonpos α x ht).symm) measurableSet_Iic,
    integrableOn_unifT1PosteriorDensity_Ioi α hx⟩

/-- Derivative identity for `unifT1PosteriorDensity`: for $t > 0$,
$$\frac{d}{dt} e^{-x / \beta(t; |\alpha|)} =
f_{T_1 \mid X(T_1) = x}^{\mathrm{unif}\,T_1}(t).$$ -/
theorem unifT1PosteriorDensity_hasDerivAt (α x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ Real.exp (-x / fellerBeta |α| s)) (unifT1PosteriorDensity α x t) t := by
  rw [unifT1PosteriorDensity_of_pos α x ht]
  convert hasDerivAt_exp_neg_div_fellerBeta |α| (x := x) ht using 1
  ring

/-- Pointwise `deriv` representation of `unifT1PosteriorDensity` for $t > 0$:
`unifT1PosteriorDensity α x t = deriv (fun s ↦ Real.exp (-x / fellerBeta |α| s)) t`. -/
theorem unifT1PosteriorDensity_eq_deriv (α x : ℝ) {t : ℝ} (ht : 0 < t) :
    unifT1PosteriorDensity α x t = deriv (fun s ↦ Real.exp (-x / fellerBeta |α| s)) t :=
  (unifT1PosteriorDensity_hasDerivAt α x ht).deriv.symm

/-- Improper-cutoff ($\Lambda \to \infty$) convergence of the single-founder posterior density:
for any drift $\alpha \in \mathbb{R}$, $x > 0$, and $t > 0$,
`singleFounderCutoffPosteriorT1 α Λ x t` converges as $\Lambda \to \infty$ to
`unifT1PosteriorDensity α x t`. -/
theorem lemma_posteriorT1_limit (α : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Tendsto (fun Λ ↦ singleFounderCutoffPosteriorT1 α Λ x t) atTop
      (𝓝 (unifT1PosteriorDensity α x t)) := by
  have hβ := fellerBeta_pos α ht
  have h_eq : ∀ Λ : ℝ, t ≤ Λ →
      singleFounderCutoffPosteriorT1 α Λ x t =
        (x / 2) * (fellerMu α t / fellerBeta α t) *
          Real.exp (-x * ((fellerBeta α t)⁻¹ - (fellerBeta α Λ)⁻¹)) := fun Λ hΛ ↦ by
    have hΛ_pos : 0 < Λ := lt_of_lt_of_le ht hΛ
    have hexp_eq : Real.exp (-x / fellerBeta α t) / Real.exp (-x / fellerBeta α Λ) =
        Real.exp (-x * ((fellerBeta α t)⁻¹ - (fellerBeta α Λ)⁻¹)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [singleFounderCutoffPosteriorT1_of_mem α Λ x ht hΛ,
      integral_fellerMu_div_fellerBeta_mul_exp_Ioc α hΛ_pos hx]
    have h1 : fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t) /
        (2 / x * Real.exp (-x / fellerBeta α Λ)) =
        (x / 2) * (fellerMu α t / fellerBeta α t) *
          (Real.exp (-x / fellerBeta α t) / Real.exp (-x / fellerBeta α Λ)) := by
      field_simp [hx.ne', hβ.ne', (Real.exp_pos _).ne']
    rw [h1, hexp_eq]
  have hev_eq : (fun Λ ↦ singleFounderCutoffPosteriorT1 α Λ x t) =ᶠ[atTop]
      fun Λ ↦ (x / 2) * (fellerMu α t / fellerBeta α t) *
        Real.exp (-x * ((fellerBeta α t)⁻¹ - (fellerBeta α Λ)⁻¹)) := by
    filter_upwards [eventually_ge_atTop t] with Λ hΛ
    exact h_eq Λ hΛ
  refine Tendsto.congr' hev_eq.symm ?_
  rw [unifT1PosteriorDensity_of_pos α x ht]
  rcases le_total 0 α with hα | hα
  · have hlim_inv := tendsto_inv_fellerBeta_atTop_of_nonneg hα
    have hexp_lim : Tendsto (fun Λ ↦ Real.exp (-x * ((fellerBeta α t)⁻¹ - (fellerBeta α Λ)⁻¹)))
        atTop (𝓝 (Real.exp (-x * ((fellerBeta α t)⁻¹ - 0)))) :=
      (Real.continuous_exp.tendsto _).comp
        (((tendsto_const_nhds.sub hlim_inv).const_mul (-x)))
    have hfull := hexp_lim.const_mul ((x / 2) * (fellerMu α t / fellerBeta α t))
    rw [abs_of_nonneg hα]
    simpa [sub_zero, ← div_eq_mul_inv, neg_div] using hfull
  · rcases hα.eq_or_lt with rfl | hneg
    · have hlim_inv := tendsto_inv_fellerBeta_atTop_of_nonneg le_rfl
      have hexp_lim : Tendsto (fun Λ ↦ Real.exp (-x * ((fellerBeta 0 t)⁻¹ - (fellerBeta 0 Λ)⁻¹)))
          atTop (𝓝 (Real.exp (-x * ((fellerBeta 0 t)⁻¹ - 0)))) :=
        (Real.continuous_exp.tendsto _).comp
          (((tendsto_const_nhds.sub hlim_inv).const_mul (-x)))
      have hfull := hexp_lim.const_mul ((x / 2) * (fellerMu 0 t / fellerBeta 0 t))
      rw [abs_zero]
      simpa only [sub_zero, div_eq_mul_inv, neg_mul] using hfull
    · have hlim_inv := tendsto_inv_fellerBeta_atTop_of_neg hneg
      have hexp_lim : Tendsto (fun Λ ↦ Real.exp (-x * ((fellerBeta α t)⁻¹ - (fellerBeta α Λ)⁻¹)))
          atTop (𝓝 (Real.exp (-x * ((fellerBeta α t)⁻¹ - (-2 * α))))) :=
        (Real.continuous_exp.tendsto _).comp
          (((tendsto_const_nhds.sub hlim_inv).const_mul (-x)))
      have harg : (fellerBeta α t)⁻¹ - (-2 * α) = (fellerBeta |α| t)⁻¹ := by
        have h1 := fellerMu_sub_inv_fellerBeta α ht
        have h2 := fellerBeta_neg_eq_inv_fellerMu α ht
        rw [abs_of_neg hneg, h2, inv_inv]
        linarith
      rw [harg] at hexp_lim
      have hfull := hexp_lim.const_mul ((x / 2) * (fellerMu α t / fellerBeta α t))
      have hfull' : Tendsto
          (fun Λ ↦ (x / 2) * (fellerMu α t / fellerBeta α t) *
            Real.exp (-x * ((fellerBeta α t)⁻¹ - (fellerBeta α Λ)⁻¹)))
          atTop (𝓝 ((x / 2) * (fellerMu |α| t / fellerBeta |α| t) *
            Real.exp (-x / fellerBeta |α| t))) := by
        simpa [fellerMu_div_fellerBeta_abs α ht, div_eq_mul_inv, neg_mul] using hfull
      exact hfull'

/-- Unit normalization of `unifT1PosteriorDensity` on $(0, \infty)$ for $x > 0$:
$\int_0^\infty f_{T_1 \mid X(T_1) = x}^{\mathrm{unif}\,T_1}(t)\,dt = 1$. -/
theorem integral_unifT1PosteriorDensity_eq_one (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), unifT1PosteriorDensity α x t = 1 := by
  have heq : Set.EqOn (unifT1PosteriorDensity α x)
      (fun t ↦ (x / 2) * (fellerMu |α| t / fellerBeta |α| t * Real.exp (-x / fellerBeta |α| t)))
      (Set.Ioi 0) := fun t ht ↦ by
    rw [unifT1PosteriorDensity_of_pos α x ht]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_fellerMu_div_fellerBeta_mul_exp |α| hx,
    ite_eq_left_iff.mpr fun h ↦ absurd (abs_nonneg α) h]
  field_simp [hx.ne']

/-- Posterior probability measure of $T_1$ given $X(T_1) = x$ under the improper uniform prior on
$T_1$, defined via Lebesgue density `unifT1PosteriorDensity α x`. -/
def unifT1PosteriorMeasure (α x : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (unifT1PosteriorDensity α x t)

/-- Definitional unfolding of `unifT1PosteriorMeasure`. -/
theorem unifT1PosteriorMeasure_def (α x : ℝ) :
    unifT1PosteriorMeasure α x =
      volume.withDensity fun t ↦ ENNReal.ofReal (unifT1PosteriorDensity α x t) := (rfl)

/-- For $x > 0$, `unifT1PosteriorMeasure α x` is a genuine probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_unifT1PosteriorMeasure (α : ℝ) {x : ℝ} (hx : 0 < x) :
    IsProbabilityMeasure (unifT1PosteriorMeasure α x) := by
  have hint := integrable_unifT1PosteriorDensity α hx
  have htot : ∫ t : ℝ, unifT1PosteriorDensity α x t = 1 := by
    have hind : (Set.Ioi (0 : ℝ)).indicator (unifT1PosteriorDensity α x) =
        unifT1PosteriorDensity α x := by
      ext t; by_cases ht : 0 < t
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, unifT1PosteriorDensity_of_nonpos α x (not_lt.mp ht)]
    rw [← hind, integral_indicator measurableSet_Ioi]
    exact integral_unifT1PosteriorDensity_eq_one α hx
  constructor
  rw [unifT1PosteriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hlint : ∫⁻ t : ℝ, ENNReal.ofReal (unifT1PosteriorDensity α x t) =
      ENNReal.ofReal (∫ t : ℝ, unifT1PosteriorDensity α x t) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun t ↦ unifT1PosteriorDensity_nonneg α hx.le t)).symm
  rw [hlint, htot, ENNReal.ofReal_one]

end Papers.arxiv_2504_19428
