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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2504_19428.MuBeta

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Monotonicity, Asymptotics, Improper Integrals, and Time-Change Inverse for $\mu$, $\beta$, $U$

Develops strict monotonicity, small-time and large-time asymptotic limits, improper integrals, and
the explicit elementary inverse time-change `fellerInvBetaTimeChange` for the Feller diffusion
parameter functions $\mu(t; \alpha)$, $\beta(t; \alpha)$, and $U(t, s; \alpha)$ from Burden and
Griffiths, *The Feller diffusion conditioned on a single ancestral founder* (`arXiv:2504.19428`).

## Main declarations

* Monotonicity (`strictMonoOn_fellerBeta`, `strictAntiOn_inv_fellerBeta`, `strictAntiOn_fellerMu`,
  `inv_fellerBeta_sub_pos`, `fellerBeta_div_fellerBeta_lt_one`).
* Asymptotic limits (`tendsto_inv_fellerBeta_atTop_of_nonneg`, `tendsto_inv_fellerBeta_abs_atTop`,
  `tendsto_fellerMu_atTop_of_nonneg`, `tendsto_fellerMu_abs_atTop`,
  `tendsto_inv_fellerBeta_atTop_of_neg`, `tendsto_fellerBeta_nhdsGT_zero`,
  `tendsto_inv_fellerBeta_nhdsGT_zero`, `tendsto_fellerMu_sub_div_fellerMu_atTop`,
  `tendsto_fellerBeta_div_fellerBeta_sub_atTop`, `tendsto_fellerU_abs_atTop`).
* Exponential derivative and improper integral (`hasDerivAt_exp_neg_div_fellerBeta`,
  `integral_fellerMu_div_fellerBeta_mul_exp`).
* Explicit elementary inverse time-change (`fellerInvBetaTimeChange`,
  `fellerInvBetaTimeChange_of_pos`, `fellerInvBetaTimeChange_pos`,
  `fellerInvBetaTimeChange_left`, `fellerInvBetaTimeChange_right`,
  `continuousOn_fellerInvBetaTimeChange`, `measurable_fellerInvBetaTimeChange`,
  `strictAntiOn_fellerInvBetaTimeChange`).

## Source correspondence

* Section 3.1, Section 4 (`\label{sec:TInfLimit}`), and Section 5 (`\label{sec:UnifT1}`):
  monotonicity, $t \to 0^+$ and $t \to \infty$ limits, and the explicit inverse of
  $s \mapsto x / \beta(s; |\alpha|)$ on $(0, \infty)$.
* Appendix A (`\label{sec:MuBetaIdentities}`): `hasDerivAt_exp_neg_div_fellerBeta`,
  `integral_fellerMu_div_fellerBeta_mul_exp`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_19428

/-! ### Monotonicity, Asymptotic Limits, and Improper Integrals -/

/-- For any drift $\alpha \in \mathbb{R}$, $t \mapsto \beta(t; \alpha)$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_fellerBeta (α : ℝ) : StrictMonoOn (fellerBeta α) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_fellerBeta α) fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [(hasDerivAt_fellerBeta α t).deriv]
  exact div_pos (Real.exp_pos _) two_pos

/-- For any drift $\alpha \in \mathbb{R}$, $t \mapsto \beta(t; \alpha)^{-1}$ is strictly decreasing
on $(0, \infty)$. -/
theorem strictAntiOn_inv_fellerBeta (α : ℝ) :
    StrictAntiOn (fun t ↦ (fellerBeta α t)⁻¹) (Set.Ioi 0) := by
  intro s hs t ht hst
  exact inv_strictAnti₀ (fellerBeta_pos α hs) (strictMonoOn_fellerBeta α hs ht hst)

/-- For any drift $\alpha \in \mathbb{R}$, $t \mapsto \mu(t; \alpha)$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_fellerMu (α : ℝ) : StrictAntiOn (fellerMu α) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_fellerMu α) fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [(hasDerivAt_fellerMu α ht).deriv]
  exact neg_neg_of_pos (div_pos (fellerMu_pos α ht) (mul_pos two_pos (fellerBeta_pos α ht)))

/-- For any drift $\alpha \in \mathbb{R}$ and times $0 < s < t$,
$\beta(s; \alpha)^{-1} - \beta(t; \alpha)^{-1} > 0$. -/
theorem inv_fellerBeta_sub_pos (α : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    0 < (fellerBeta α s)⁻¹ - (fellerBeta α t)⁻¹ :=
  sub_pos.mpr (strictAntiOn_inv_fellerBeta α hs (lt_trans hs hst) hst)

/-- For any drift $\alpha \in \mathbb{R}$ and times $0 < s < t$,
$\beta(s; \alpha) / \beta(t; \alpha) < 1$. -/
theorem fellerBeta_div_fellerBeta_lt_one (α : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    fellerBeta α s / fellerBeta α t < 1 :=
  (div_lt_one (fellerBeta_pos α (lt_trans hs hst))).mpr
    (strictMonoOn_fellerBeta α hs (lt_trans hs hst) hst)

/-- For any nonnegative drift $\alpha \ge 0$, $\lim_{t \to \infty} \beta(t; \alpha)^{-1} = 0$. -/
theorem tendsto_inv_fellerBeta_atTop_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun t ↦ (fellerBeta α t)⁻¹) atTop (𝓝 0) := by
  rcases hα.eq_or_lt with rfl | hpos
  · have hfun : (fun t ↦ (fellerBeta 0 t)⁻¹) = fun t ↦ 2 * t⁻¹ := by
      ext t; simp [fellerBeta_zero_left, div_eq_mul_inv]
    rw [hfun]
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
  · have hexp : Tendsto (fun t ↦ Real.exp (α * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hpos)
    have hbeta : Tendsto (fellerBeta α) atTop atTop := by
      have hfun : fellerBeta α = fun t ↦ (Real.exp (α * t) - 1) / (2 * α) := by
        ext t; exact fellerBeta_of_ne_zero hpos.ne' t
      rw [hfun]
      exact (hexp.atTop_add tendsto_const_nhds).atTop_div_const (by linarith)
    exact tendsto_inv_atTop_zero.comp hbeta

/-- For any drift $\alpha \in \mathbb{R}$, $\lim_{t \to \infty} \beta(t; |\alpha|)^{-1} = 0$. -/
theorem tendsto_inv_fellerBeta_abs_atTop (α : ℝ) :
    Tendsto (fun t ↦ (fellerBeta |α| t)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_fellerBeta_atTop_of_nonneg (abs_nonneg α)

/-- For any nonnegative drift $\alpha \ge 0$, $\lim_{t \to \infty} \mu(t; \alpha) = 2\alpha$. -/
theorem tendsto_fellerMu_atTop_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fellerMu α) atTop (𝓝 (2 * α)) := by
  have hinv := (tendsto_inv_fellerBeta_atTop_of_nonneg hα).add_const (2 * α)
  rw [zero_add] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hsub := fellerMu_sub_inv_fellerBeta α ht
  linarith

/-- For any drift $\alpha \in \mathbb{R}$, $\lim_{t \to \infty} \mu(t; |\alpha|) = 2|\alpha|$. -/
theorem tendsto_fellerMu_abs_atTop (α : ℝ) :
    Tendsto (fellerMu |α|) atTop (𝓝 (2 * |α|)) :=
  tendsto_fellerMu_atTop_of_nonneg (abs_nonneg α)

/-- For any negative drift $\alpha < 0$, $\lim_{t \to \infty} \beta(t; \alpha)^{-1} = -2\alpha$. -/
theorem tendsto_inv_fellerBeta_atTop_of_neg {α : ℝ} (hα : α < 0) :
    Tendsto (fun t ↦ (fellerBeta α t)⁻¹) atTop (𝓝 (-2 * α)) := by
  have hexp : Tendsto (fun t ↦ Real.exp (α * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hα)
  have hbeta : Tendsto (fellerBeta α) atTop (𝓝 (-1 / (2 * α))) := by
    have hfun : fellerBeta α = fun t ↦ (Real.exp (α * t) - 1) / (2 * α) := by
      ext t; exact fellerBeta_of_ne_zero hα.ne t
    rw [hfun]
    simpa using (hexp.sub_const 1).div_const (2 * α)
  have hne : -1 / (2 * α) ≠ 0 := by
    have : (2 : ℝ) * α ≠ 0 := by linarith
    exact div_ne_zero (by norm_num) this
  have hinv := hbeta.inv₀ hne
  have hval : (-1 / (2 * α))⁻¹ = -2 * α := by field_simp [hα.ne]
  rwa [hval] at hinv

/-- For any drift $\alpha \in \mathbb{R}$, $\beta(t; \alpha) \to 0^+$ as $t \to 0^+$. -/
theorem tendsto_fellerBeta_nhdsGT_zero (α : ℝ) :
    Tendsto (fellerBeta α) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · by_cases hα : α = 0
    · subst hα
      have hfun : fellerBeta 0 = fun t ↦ t / 2 := by ext t; exact fellerBeta_zero_left t
      rw [hfun]
      have hcont : Continuous (fun t : ℝ ↦ t / 2) := continuous_id.div_const 2
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hfun : fellerBeta α = fun t ↦ (Real.exp (α * t) - 1) / (2 * α) := by
        ext t; exact fellerBeta_of_ne_zero hα t
      rw [hfun]
      have hcont : Continuous (fun t ↦ (Real.exp (α * t) - 1) / (2 * α)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          continuous_const).div_const (2 * α)
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fellerBeta_pos α ht

/-- For any drift $\alpha \in \mathbb{R}$, $\beta(t; \alpha)^{-1} \to +\infty$ as $t \to 0^+$. -/
theorem tendsto_inv_fellerBeta_nhdsGT_zero (α : ℝ) :
    Tendsto (fun t ↦ (fellerBeta α t)⁻¹) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_fellerBeta_nhdsGT_zero α)

/-- For any drift $\alpha \in \mathbb{R}$ and shift $s \in \mathbb{R}$,
$\lim_{t \to \infty} \mu(t - s; |\alpha|) / \mu(t; |\alpha|) = 1$. -/
theorem tendsto_fellerMu_sub_div_fellerMu_atTop (α : ℝ) (s : ℝ) :
    Tendsto (fun t ↦ fellerMu |α| (t - s) / fellerMu |α| t) atTop (𝓝 1) := by
  by_cases hα : α = 0
  · subst hα
    simp only [abs_zero, fellerMu_zero_left]
    have hlim : Tendsto (fun t ↦ (1 - s * t⁻¹)⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t ↦ 1 - s * t⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul s)
      simpa using h1.inv₀ one_ne_zero
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 s)] with t ht
    have ht0 : t ≠ 0 := (lt_of_le_of_lt (le_max_left 0 s) ht).ne'
    have hts : t - s ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right 0 s) ht).ne'
    field_simp [ht0, hts]
  · have habs : 0 < |α| := abs_pos.mpr hα
    have hsub : Tendsto (fun t ↦ t - s) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -s))
    have h1 : Tendsto (fun t ↦ fellerMu |α| (t - s)) atTop (𝓝 (2 * |α|)) :=
      (tendsto_fellerMu_abs_atTop α).comp hsub
    have h2 := tendsto_fellerMu_abs_atTop α
    have hne : 2 * |α| ≠ 0 := by positivity
    have hdiv : Tendsto (fun t ↦ fellerMu |α| (t - s) / fellerMu |α| t) atTop
        (𝓝 (2 * |α| / (2 * |α|))) :=
      h1.div h2 hne
    rwa [div_self hne] at hdiv

/-- For any drift $\alpha \in \mathbb{R}$ and shift $s \in \mathbb{R}$,
$\lim_{t \to \infty} \beta(t; |\alpha|) / \beta(t - s; |\alpha|) = e^{|\alpha| s}$. -/
theorem tendsto_fellerBeta_div_fellerBeta_sub_atTop (α : ℝ) (s : ℝ) :
    Tendsto (fun t ↦ fellerBeta |α| t / fellerBeta |α| (t - s)) atTop
      (𝓝 (Real.exp (|α| * s))) := by
  have hmu := tendsto_fellerMu_sub_div_fellerMu_atTop α s
  have hmul : Tendsto (fun t ↦ Real.exp (|α| * s) * (fellerMu |α| (t - s) / fellerMu |α| t))
      atTop (𝓝 (Real.exp (|α| * s))) := by
    simpa using hmu.const_mul (Real.exp (|α| * s))
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 s)] with t ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left 0 s) ht
  have hts : 0 < t - s := sub_pos.mpr (lt_of_le_of_lt (le_max_right 0 s) ht)
  have hmb_t := fellerMu_mul_fellerBeta |α| ht0
  have hmb_ts := fellerMu_mul_fellerBeta |α| hts
  have hne_mu_t := fellerMu_ne_zero |α| ht0
  have hne_beta_ts := fellerBeta_ne_zero |α| hts
  have hexp : Real.exp (|α| * s) * Real.exp (|α| * (t - s)) = Real.exp (|α| * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hbt : fellerBeta |α| t = Real.exp (|α| * t) / fellerMu |α| t :=
    eq_div_of_mul_eq hne_mu_t (by linarith [mul_comm (fellerMu |α| t) (fellerBeta |α| t)])
  have hmu_ts : fellerMu |α| (t - s) = Real.exp (|α| * (t - s)) / fellerBeta |α| (t - s) :=
    eq_div_of_mul_eq hne_beta_ts hmb_ts
  rw [hbt, hmu_ts]
  field_simp [hne_mu_t, hne_beta_ts]
  linarith [hexp]

/-- For any drift $\alpha \in \mathbb{R}$ and fixed $s \in \mathbb{R}$,
$\lim_{t \to \infty} U(t, s; |\alpha|) = \mu(s; |\alpha|)$. -/
theorem tendsto_fellerU_abs_atTop (α s : ℝ) :
    Tendsto (fun t ↦ fellerU |α| t s) atTop (𝓝 (fellerMu |α| s)) := by
  have hsub : Tendsto (fun t ↦ t - s) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -s))
  have hinv := (tendsto_inv_fellerBeta_abs_atTop α).comp hsub
  simpa [fellerU_def] using hinv.add_const (fellerMu |α| s)

/-- For any drift $\alpha \in \mathbb{R}$, $x \in \mathbb{R}$, and $t > 0$,
$\frac{d}{dt} e^{-x / \beta(t; \alpha)} = \frac{x\,\mu(t; \alpha)}{2\beta(t; \alpha)}
e^{-x / \beta(t; \alpha)}$. -/
theorem hasDerivAt_exp_neg_div_fellerBeta (α : ℝ) {x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ Real.exp (-x / fellerBeta α s))
      (x * fellerMu α t / (2 * fellerBeta α t) * Real.exp (-x / fellerBeta α t)) t := by
  have hinv := hasDerivAt_inv_fellerBeta α ht
  have hmul : HasDerivAt (fun s ↦ -x * (fellerBeta α s)⁻¹)
      (-x * -(fellerMu α t / (2 * fellerBeta α t))) t :=
    hinv.const_mul (-x)
  have hexp := hmul.exp
  have hfun : (fun s ↦ Real.exp (-x * (fellerBeta α s)⁻¹)) =
      fun s ↦ Real.exp (-x / fellerBeta α s) := by
    ext s; rw [div_eq_mul_inv]
  rw [hfun] at hexp
  have hderiv : Real.exp (-x * (fellerBeta α t)⁻¹) *
      (-x * -(fellerMu α t / (2 * fellerBeta α t))) =
      x * fellerMu α t / (2 * fellerBeta α t) * Real.exp (-x / fellerBeta α t) := by
    rw [← div_eq_mul_inv]
    ring
  rwa [hderiv] at hexp

/-- Evaluation of the improper integral
$\int_0^\infty \frac{\mu(t; \alpha)}{\beta(t; \alpha)} e^{-x / \beta(t; \alpha)}\,dt$, equal to
$2 / x$ for $\alpha \ge 0$ and $(2 / x)\,e^{2\alpha x}$ for $\alpha < 0$, valid for all $x > 0$. -/
theorem integral_fellerMu_div_fellerBeta_mul_exp (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), (fellerMu α t / fellerBeta α t) * Real.exp (-x / fellerBeta α t) =
      if 0 ≤ α then 2 / x else (2 / x) * Real.exp (2 * α * x) := by
  let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else (2 / x) * Real.exp (-x / fellerBeta α t)
  have hg_zero : g 0 = 0 := by simp [g]
  have hlim_zero : Tendsto (fun t ↦ (2 / x) * Real.exp (-x / fellerBeta α t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ -x * (fellerBeta α t)⁻¹) (𝓝[>] 0) atBot :=
      (tendsto_inv_fellerBeta_nhdsGT_zero α).const_mul_atTop_of_neg (neg_lt_zero.mpr hx)
    have h2 : Tendsto (fun t ↦ Real.exp (-x / fellerBeta α t)) (𝓝[>] 0) (𝓝 0) := by
      have hcomp : Tendsto (fun t ↦ Real.exp (-x * (fellerBeta α t)⁻¹)) (𝓝[>] 0) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h1
      exact hcomp.congr fun t ↦ by rw [div_eq_mul_inv]
    simpa using h2.const_mul (2 / x)
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, hg_zero]
    rw [← Set.Ioi_union_left, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, ?_⟩
    · refine hlim_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [g, not_le.mpr ht]
    · rw [nhdsWithin_singleton]
      simpa [hg_zero] using tendsto_pure_nhds g 0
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
    mul_nonneg (div_nonneg (fellerMu_pos α ht).le (fellerBeta_pos α ht).le)
      (Real.exp_pos _).le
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
        have hcomp : Tendsto (fun t ↦ Real.exp (-x * (fellerBeta α t)⁻¹)) atTop
            (𝓝 (Real.exp 0)) :=
          (Real.continuous_exp.tendsto 0).comp h1
        rw [Real.exp_zero] at hcomp
        exact hcomp.congr fun t ↦ by rw [div_eq_mul_inv]
      simpa using h2.const_mul (2 / x)
    · push Not at hα
      have h1 : Tendsto (fun t ↦ -x * (fellerBeta α t)⁻¹) atTop (𝓝 (-x * (-2 * α))) :=
        (tendsto_inv_fellerBeta_atTop_of_neg hα).const_mul (-x)
      have h2 : Tendsto (fun t ↦ Real.exp (-x / fellerBeta α t)) atTop
          (𝓝 (Real.exp (2 * α * x))) := by
        have hmul : -x * (-2 * α) = 2 * α * x := by ring
        rw [hmul] at h1
        have hcomp : Tendsto (fun t ↦ Real.exp (-x * (fellerBeta α t)⁻¹)) atTop
            (𝓝 (Real.exp (2 * α * x))) :=
          (Real.continuous_exp.tendsto (2 * α * x)).comp h1
        exact hcomp.congr fun t ↦ by rw [div_eq_mul_inv]
      exact h2.const_mul (2 / x)
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim_top
  simpa [hg_zero] using hint

/-! ### Explicit Elementary Inverse Time-Change -/

/-- Explicit inverse of the decreasing intensity map $s \mapsto x / \beta(s; |\alpha|)$ on
$(0, \infty)$ for $x > 0$: equals $2x / u$ when $\alpha = 0$ and
$|\alpha|^{-1} \log(1 + 2|\alpha|x / u)$ when $\alpha \ne 0$ for $u > 0$, and $0$ for $u \le 0$. -/
noncomputable def fellerInvBetaTimeChange (α x u : ℝ) : ℝ :=
  if 0 < u then
    if α = 0 then 2 * x / u else |α|⁻¹ * Real.log (1 + 2 * |α| * x / u)
  else 0

/-- Definitional unfolding of `fellerInvBetaTimeChange`. -/
theorem fellerInvBetaTimeChange_def (α x u : ℝ) :
    fellerInvBetaTimeChange α x u =
      if 0 < u then
        if α = 0 then 2 * x / u else |α|⁻¹ * Real.log (1 + 2 * |α| * x / u)
      else 0 := by
  rfl

/-- Evaluation of `fellerInvBetaTimeChange` for $u > 0$. -/
@[simp, grind =]
theorem fellerInvBetaTimeChange_of_pos (α x : ℝ) {u : ℝ} (hu : 0 < u) :
    fellerInvBetaTimeChange α x u =
      if α = 0 then 2 * x / u else |α|⁻¹ * Real.log (1 + 2 * |α| * x / u) := by
  simp [fellerInvBetaTimeChange_def, hu]

/-- Positivity of `fellerInvBetaTimeChange` for $x > 0$ and $u > 0$. -/
theorem fellerInvBetaTimeChange_pos (α : ℝ) {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    0 < fellerInvBetaTimeChange α x u := by
  rw [fellerInvBetaTimeChange_of_pos α x hu]
  split_ifs with hα
  · positivity
  · have habs : 0 < |α| := abs_pos.mpr hα
    have hgt : 1 < 1 + 2 * |α| * x / u := by
      have : 0 < 2 * |α| * x / u := by positivity
      linarith
    exact mul_pos (inv_pos.mpr habs) (Real.log_pos hgt)

/-- Left-inverse identity on $(0, \infty)$: for $x > 0$ and $s > 0$,
`fellerInvBetaTimeChange α x (x / fellerBeta |α| s) = s`. -/
theorem fellerInvBetaTimeChange_left (α : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    fellerInvBetaTimeChange α x (x / fellerBeta |α| s) = s := by
  have hβ : 0 < fellerBeta |α| s := fellerBeta_pos |α| hs
  have hu : 0 < x / fellerBeta |α| s := div_pos hx hβ
  rw [fellerInvBetaTimeChange_of_pos α x hu]
  split_ifs with hα
  · subst hα
    simp only [abs_zero, fellerBeta_zero_left]
    field_simp [hx.ne', hs.ne']
  · have habs : 0 < |α| := abs_pos.mpr hα
    rw [fellerBeta_of_ne_zero habs.ne']
    have hexp_gt : 1 < Real.exp (|α| * s) := Real.one_lt_exp_iff.mpr (mul_pos habs hs)
    have hexp_ne : Real.exp (|α| * s) - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
    have harg : 1 + 2 * |α| * x / (x / ((Real.exp (|α| * s) - 1) / (2 * |α|))) =
        Real.exp (|α| * s) := by
      field_simp [habs.ne', hx.ne', hexp_ne]
      ring
    rw [harg, Real.log_exp]
    field_simp [habs.ne']

/-- Right-inverse identity on $(0, \infty)$: for $x > 0$ and $u > 0$,
`x / fellerBeta |α| (fellerInvBetaTimeChange α x u) = u`. -/
theorem fellerInvBetaTimeChange_right (α : ℝ) {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    x / fellerBeta |α| (fellerInvBetaTimeChange α x u) = u := by
  rw [fellerInvBetaTimeChange_of_pos α x hu]
  split_ifs with hα
  · subst hα
    simp only [abs_zero, fellerBeta_zero_left]
    field_simp [hx.ne', hu.ne']
  · have habs : 0 < |α| := abs_pos.mpr hα
    rw [fellerBeta_of_ne_zero habs.ne']
    have hmul : |α| * (|α|⁻¹ * Real.log (1 + 2 * |α| * x / u)) =
        Real.log (1 + 2 * |α| * x / u) := by
      field_simp [habs.ne']
    have harg_pos : 0 < 1 + 2 * |α| * x / u := by positivity
    rw [hmul, Real.exp_log harg_pos]
    field_simp [habs.ne', hx.ne', hu.ne']
    ring

/-- Continuity of `fellerInvBetaTimeChange α x` on $(0, \infty)$ for $x > 0$. -/
theorem continuousOn_fellerInvBetaTimeChange (α : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fellerInvBetaTimeChange α x) (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun u ↦ if α = 0 then 2 * x / u else |α|⁻¹ * Real.log (1 + 2 * |α| * x / u))
      (Set.Ioi 0) := by
    by_cases hα : α = 0
    · simp only [hα, ↓reduceIte]
      exact continuousOn_const.div continuousOn_id fun u hu ↦ ne_of_gt hu
    · simp only [hα, ↓reduceIte]
      have habs : 0 < |α| := abs_pos.mpr hα
      refine continuousOn_const.mul (ContinuousOn.log
        (continuousOn_const.add
          (continuousOn_const.div continuousOn_id fun u hu ↦ ne_of_gt hu))
        fun u (hu : 0 < u) ↦ ?_)
      positivity
  exact hcont.congr fun u hu ↦ fellerInvBetaTimeChange_of_pos α x hu

/-- Borel measurability of `fellerInvBetaTimeChange α x`. -/
@[fun_prop]
theorem measurable_fellerInvBetaTimeChange (α x : ℝ) :
    Measurable (fellerInvBetaTimeChange α x) := by
  change Measurable (fun u ↦ fellerInvBetaTimeChange α x u)
  simp_rw [fellerInvBetaTimeChange_def]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  by_cases hα : α = 0
  · simp only [hα, ↓reduceIte]
    exact measurable_const.div measurable_id
  · simp only [hα, ↓reduceIte]
    exact measurable_const.mul
      (Real.measurable_log.comp (measurable_const.add (measurable_const.div measurable_id)))

/-- Strict antitonicity of `fellerInvBetaTimeChange α x` on $(0, \infty)$ for $x > 0$. -/
theorem strictAntiOn_fellerInvBetaTimeChange (α : ℝ) {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fellerInvBetaTimeChange α x) (Set.Ioi 0) := by
  intro u₁ (hu₁ : 0 < u₁) u₂ (hu₂ : 0 < u₂) hu12
  rw [fellerInvBetaTimeChange_of_pos α x hu₁, fellerInvBetaTimeChange_of_pos α x hu₂]
  split_ifs with hα
  · exact div_lt_div_of_pos_left (mul_pos two_pos hx) hu₁ hu12
  · have habs : 0 < |α| := abs_pos.mpr hα
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr habs)
    refine Real.log_lt_log (by positivity) ?_
    have hdiv : 2 * |α| * x / u₂ < 2 * |α| * x / u₁ :=
      div_lt_div_of_pos_left (by positivity) hu₁ hu12
    linarith

end Papers.arxiv_2504_19428
