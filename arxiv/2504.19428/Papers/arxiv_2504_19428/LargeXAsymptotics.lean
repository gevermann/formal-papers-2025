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

public import Papers.arxiv_2504_19428.DecreasingPoisson
public import Papers.arxiv_2504_19428.InfT1Limit

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Large-Population Shifted Asymptotics ($X(t) = x \to \infty$) and Limiting Coalescent Laws

Formalizes the supercritical single-founder Gumbel growth-shift limit, the $x \to \infty$ shifted
timescale `shiftedS` and asymptotic expansions of $\beta(s)$, $\mu(s)$, and $e^{-x / \beta(s)}$,
and the limiting marginal/joint shifted coalescent distributions and decreasing-intensity Poisson
random measure realizations on $\mathbb{R}$ in Burden and Griffiths, *The Feller diffusion
conditioned on a single ancestral founder* (`arXiv:2504.19428`), proved under standard Lean axioms
in `Papers.«arxiv-2504.19428»`.

## Main declarations

* Supercritical single-founder Gumbel log-growth shift:
  `Papers.«arxiv-2504.19428».tendsto_singleFounderShift_gumbel_cdf`.
* Shifted timescale and asymptotic expansions:
  `Papers.«arxiv-2504.19428».shiftedS`, `Papers.«arxiv-2504.19428».mul_shiftedS_sub_log`,
  `Papers.«arxiv-2504.19428».exp_mul_shiftedS`,
  `Papers.«arxiv-2504.19428».tendsto_shiftedS_atTop_of_ne_zero`,
  `Papers.«arxiv-2504.19428».fellerBeta_shiftedS_abs`,
  `Papers.«arxiv-2504.19428».fellerBeta_shiftedS`,
  `Papers.«arxiv-2504.19428».fellerMu_shiftedS_abs_isBigO`,
  `Papers.«arxiv-2504.19428».fellerMu_shiftedS_isBigO`,
  `Papers.«arxiv-2504.19428».exp_neg_div_fellerBeta_abs_isBigO`,
  `Papers.«arxiv-2504.19428».exp_neg_div_fellerBeta_isBigO`,
  `Papers.«arxiv-2504.19428».tendsto_x_div_fellerBeta_shiftedS`,
  `Papers.«arxiv-2504.19428».tendsto_fellerMu_shiftedS`,
  `Papers.«arxiv-2504.19428».tendsto_rate_shiftedS`,
  `Papers.«arxiv-2504.19428».tendsto_exp_neg_x_div_fellerBeta_shiftedS`.
* Limiting shifted coalescent densities and Poisson random measure laws:
  `Papers.«arxiv-2504.19428».largeXInfT1CoalescentDensity`,
  `Papers.«arxiv-2504.19428».tendsto_infT1CoalescentDensity_shiftedS_abs`,
  `Papers.«arxiv-2504.19428».tendsto_infT1CoalescentDensity_shiftedS`,
  `Papers.«arxiv-2504.19428».largeXInfT1JointCoalescentDensity`,
  `Papers.«arxiv-2504.19428».tendsto_infT1JointCoalescentDensity_shiftedS_abs`,
  `Papers.«arxiv-2504.19428».tendsto_infT1JointCoalescentDensity_shiftedS`,
  `Papers.«arxiv-2504.19428».largeXInfT1TimeChange`,
  `Papers.«arxiv-2504.19428».hasLaw_largeXInfT1_ancestorCount`,
  `Papers.«arxiv-2504.19428».hasLaw_largeXInfT1_coalescentTime`,
  `Papers.«arxiv-2504.19428».hasLaw_largeXInfT1_jointCoalescentTimes`,
  `Papers.«arxiv-2504.19428».integral_largeXInfT1CoalescentDensity_eq_one`,
  `Papers.«arxiv-2504.19428».integral_largeXInfT1JointCoalescentDensity_eq_one`.

## Source correspondence

* Section 8 (`\label{sec:LargeXDistribs}`) of
  `paper_SingleFounder_v56_arxiv.tex`:
  - Footnote 1 (line 1138, asymptotic standard Gumbel distribution of $\alpha C$ from
    Lemma `\label{lemma:OConnell}`): `tendsto_singleFounderShift_gumbel_cdf`.
  - Eq. `\label{shiftedS}` and asymptotic identities for $\mu(s)$, $\beta(s)$, and
    $e^{-x / \beta(s)}$: `shiftedS`, `mul_shiftedS_sub_log`, `exp_mul_shiftedS`,
    `fellerBeta_shiftedS`, `fellerMu_shiftedS_isBigO`, `exp_neg_div_fellerBeta_isBigO`.
  - Theorem 11 (`\label{theorem:LargeXDistribs}`, marginal and joint shifted coalescent densities)
    and Remark (`|\alpha|` extension to subcritical diffusions):
    `largeXInfT1CoalescentDensity`, `tendsto_infT1CoalescentDensity_shiftedS`,
    `tendsto_infT1CoalescentDensity_shiftedS_abs`, `largeXInfT1JointCoalescentDensity`,
    `tendsto_infT1JointCoalescentDensity_shiftedS`,
    `tendsto_infT1JointCoalescentDensity_shiftedS_abs`, `largeXInfT1TimeChange`,
    `hasLaw_largeXInfT1_ancestorCount`, `hasLaw_largeXInfT1_coalescentTime`,
    `hasLaw_largeXInfT1_jointCoalescentTimes`, `integral_largeXInfT1CoalescentDensity_eq_one`,
    `integral_largeXInfT1JointCoalescentDensity_eq_one`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Supercritical Single-Founder Gumbel Growth Shift -/

/-- For a supercritical single-founder Feller diffusion ($\alpha > 0$) conditioned on
non-extinction (`singleFounderFinalMeasure α t`), the cumulative distribution function of the
logarithmic growth shift $\alpha C_t := \alpha t - \log(2\alpha X(t))$ converges at every
$c \in \mathbb{R}$ as $t \to \infty$ to the standard Gumbel cumulative distribution function
$\exp(-e^{-c})$. -/
theorem tendsto_singleFounderShift_gumbel_cdf {α : ℝ} (hα : 0 < α) (c : ℝ) :
    Tendsto
      (fun t ↦ (singleFounderFinalMeasure α t).real
        {x : ℝ | 0 < x ∧ α * t - Real.log (2 * α * x) ≤ c})
      atTop (𝓝 (Real.exp (-Real.exp (-c)))) := by
  have h2α : 0 < 2 * α := mul_pos two_pos hα
  have hset : ∀ t : ℝ, {x : ℝ | 0 < x ∧ α * t - Real.log (2 * α * x) ≤ c} =
      Set.Ici (Real.exp (α * t - c) / (2 * α)) := fun t ↦ by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ici]; constructor
    · rintro ⟨hx, hle⟩
      have h2αx : 0 < 2 * α * x := mul_pos h2α hx
      have hsub : α * t - c ≤ Real.log (2 * α * x) := by linarith
      have hexp_le : Real.exp (α * t - c) ≤ 2 * α * x := by
        simpa only [Real.exp_log h2αx] using Real.exp_monotone hsub
      exact (div_le_iff₀ h2α).mpr (by linarith)
    · intro hx_ge
      have hx : 0 < x := lt_of_lt_of_le (div_pos (Real.exp_pos _) h2α) hx_ge
      have hexp_le : Real.exp (α * t - c) ≤ 2 * α * x := by linarith [(div_le_iff₀ h2α).mp hx_ge]
      have hsub : α * t - c ≤ Real.log (2 * α * x) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
      exact ⟨hx, by linarith⟩
  have hev : (fun t ↦ (singleFounderFinalMeasure α t).real
        {x : ℝ | 0 < x ∧ α * t - Real.log (2 * α * x) ≤ c}) =ᶠ[atTop]
      fun t ↦ Real.exp (-(fellerMu α t / (2 * α)) * Real.exp (-c)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hset t, singleFounderFinalMeasure_def]
    have hβ : 0 < fellerBeta α t := fellerBeta_pos α ht
    let u : ℝ := Real.exp (α * t - c) / (2 * α)
    have hu_nonneg : 0 ≤ u := (div_pos (Real.exp_pos _) h2α).le
    have hIci : (expMeasure (fellerBeta α t)⁻¹).real (Set.Ici u) =
        (expMeasure (fellerBeta α t)⁻¹).real (Set.Ioi u) := by
      simp only [Measure.real, ← Set.Ioi_union_left]
      rw [measure_union (Set.disjoint_singleton_right.mpr (Set.notMem_Ioi.mpr le_rfl))
        (measurableSet_singleton u), measure_singleton, add_zero]
    rw [hIci, TauCeti.Probability.measureReal_Ioi_expMeasure (inv_pos.mpr hβ) u,
      ite_eq_left_iff.mpr fun h ↦ (h hu_nonneg).elim]
    congr 1
    have hmb : Real.exp (α * t) = fellerMu α t * fellerBeta α t :=
      (fellerMu_mul_fellerBeta α ht).symm
    dsimp only [u]; rw [sub_eq_add_neg, Real.exp_add, hmb]; field_simp [hβ.ne', h2α.ne']
  refine Tendsto.congr' hev.symm ?_
  have hμ : Tendsto (fun t ↦ fellerMu α t / (2 * α)) atTop (𝓝 1) := by
    simpa [div_self h2α.ne'] using (tendsto_fellerMu_atTop_of_nonneg hα.le).div_const (2 * α)
  have harg : Tendsto (fun t ↦ -(fellerMu α t / (2 * α)) * Real.exp (-c)) atTop
      (𝓝 (-Real.exp (-c))) := by simpa using hμ.neg.mul_const (Real.exp (-c))
  exact (Real.continuous_exp.tendsto _).comp harg

/-! ### Shifted Timescale and Asymptotic Expansions as $x \to \infty$ -/

/-- Shifted backward time scale $s = \tilde{s} + |\alpha|^{-1} \log(2|\alpha|x)$ satisfying
$|\alpha|\tilde{s} = |\alpha|s - \log(2|\alpha|x)$ for $\alpha \ne 0$ and $x > 0$. -/
def shiftedS (α x sTilde : ℝ) : ℝ := sTilde + |α|⁻¹ * Real.log (2 * |α| * x)

/-- Definitional unfolding of `shiftedS`. -/
theorem shiftedS_def (α x sTilde : ℝ) :
    shiftedS α x sTilde = sTilde + |α|⁻¹ * Real.log (2 * |α| * x) := (rfl)

/-- For $\alpha > 0$, `shiftedS α x sTilde = sTilde + α⁻¹ * Real.log (2 * α * x)`. -/
@[simp, grind =]
theorem shiftedS_of_pos {α : ℝ} (hα : 0 < α) (x sTilde : ℝ) :
    shiftedS α x sTilde = sTilde + α⁻¹ * Real.log (2 * α * x) := by
  rw [shiftedS_def, abs_of_pos hα]

/-- Drift-sign invariance of `shiftedS`. -/
@[simp, grind =]
theorem shiftedS_abs (α x sTilde : ℝ) : shiftedS |α| x sTilde = shiftedS α x sTilde := by
  simp [shiftedS_def]

/-- Linear relation $|\alpha| \tilde{s} = |\alpha| s - \log(2|\alpha|x)$ for $\alpha \ne 0$. -/
theorem mul_shiftedS_sub_log {α : ℝ} (hα : α ≠ 0) (x sTilde : ℝ) :
    |α| * shiftedS α x sTilde - Real.log (2 * |α| * x) = |α| * sTilde := by
  have habs : |α| ≠ 0 := abs_ne_zero.mpr hα
  rw [shiftedS_def]; field_simp [habs]; ring

/-- Exponential identity $\exp(|\alpha| s) = 2|\alpha| x \exp(|\alpha|\tilde{s})$ under
$s = \mathrm{shiftedS}\,\alpha\,x\,\tilde{s}$ for $\alpha \ne 0$ and $x > 0$. -/
theorem exp_mul_shiftedS {α x : ℝ} (hα : α ≠ 0) (hx : 0 < x) (sTilde : ℝ) :
    Real.exp (|α| * shiftedS α x sTilde) = 2 * |α| * x * Real.exp (|α| * sTilde) := by
  have habs : 0 < |α| := abs_pos.mpr hα
  have h2αx : 0 < 2 * |α| * x := by positivity
  rw [shiftedS_def]
  have harg : |α| * (sTilde + |α|⁻¹ * Real.log (2 * |α| * x)) =
      Real.log (2 * |α| * x) + |α| * sTilde := by field_simp [habs.ne']; ring
  rw [harg, Real.exp_add, Real.exp_log h2αx]

/-- `shiftedS α x sTilde` diverges to $+\infty$ as $x \to +\infty$ for $\alpha \ne 0$. -/
theorem tendsto_shiftedS_atTop_of_ne_zero {α : ℝ} (hα : α ≠ 0) (sTilde : ℝ) :
    Tendsto (fun x : ℝ ↦ shiftedS α x sTilde) atTop atTop := by
  have habs : 0 < |α| := abs_pos.mpr hα
  have h1 : Tendsto (fun x : ℝ ↦ 2 * |α| * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h2 : Tendsto (fun x : ℝ ↦ Real.log (2 * |α| * x)) atTop atTop :=
    Real.tendsto_log_atTop.comp h1
  exact tendsto_const_nhds.add_atTop (h2.const_mul_atTop (inv_pos.mpr habs))

/-- Exact identity
$\beta(\tilde{s} + |\alpha|^{-1}\log(2|\alpha|x); |\alpha|) = x e^{|\alpha|\tilde{s}} -
(2|\alpha|)^{-1}$ for $\alpha \ne 0$ and $x > 0$. -/
theorem fellerBeta_shiftedS_abs {α : ℝ} (hα : α ≠ 0) {x : ℝ} (hx : 0 < x) (sTilde : ℝ) :
    fellerBeta |α| (shiftedS α x sTilde) = x * Real.exp (|α| * sTilde) - (2 * |α|)⁻¹ := by
  have habs : 0 < |α| := abs_pos.mpr hα
  rw [fellerBeta_of_ne_zero habs.ne', exp_mul_shiftedS hα hx sTilde]; field_simp [habs.ne']

/-- Exact identity
$\beta(\tilde{s} + \alpha^{-1}\log(2\alpha x); \alpha) = x e^{\alpha\tilde{s}} - (2\alpha)^{-1}$
for $\alpha > 0$ and $x > 0$. -/
theorem fellerBeta_shiftedS {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : 0 < x) (sTilde : ℝ) :
    fellerBeta α (shiftedS α x sTilde) = x * Real.exp (α * sTilde) - (2 * α)⁻¹ := by
  simpa [abs_of_pos hα] using fellerBeta_shiftedS_abs hα.ne' hx sTilde

/-- Second-order asymptotic expansion of $\mu(s; |\alpha|)$ under `shiftedS` for $\alpha \ne 0$:
$$\mu(s; |\alpha|) = 2|\alpha| + x^{-1} e^{-|\alpha|\tilde{s}} + \mathcal{O}(x^{-2})
\qquad (x \to \infty).$$ -/
theorem fellerMu_shiftedS_abs_isBigO {α : ℝ} (hα : α ≠ 0) (sTilde : ℝ) :
    (fun x : ℝ ↦ fellerMu |α| (shiftedS α x sTilde) -
      (2 * |α| + x⁻¹ * Real.exp (-|α| * sTilde))) =O[atTop] (fun x : ℝ ↦ (x ^ 2)⁻¹) := by
  have habs : 0 < |α| := abs_pos.mpr hα
  let a : ℝ := Real.exp (|α| * sTilde); have ha_pos : 0 < a := Real.exp_pos _
  let c : ℝ := (2 * |α|)⁻¹; have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  rw [Asymptotics.isBigO_iff]; refine ⟨2 * c / a ^ 2, ?_⟩
  have hs_pos : ∀ᶠ x : ℝ in atTop, 0 < shiftedS α x sTilde :=
    (tendsto_shiftedS_atTop_of_ne_zero hα sTilde).eventually (eventually_gt_atTop 0)
  filter_upwards [hs_pos, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * c / a)]
    with x hsx hx hlarge
  have hax : 2 * c ≤ a * x := by rw [mul_comm a x]; exact (div_le_iff₀ ha_pos).mp hlarge
  have hβ_eq : fellerBeta |α| (shiftedS α x sTilde) = a * x - c := by
    rw [fellerBeta_shiftedS_abs hα hx sTilde]; dsimp only [a, c]; ring
  have hβ_lb : a * x / 2 ≤ a * x - c := by linarith
  have hβ_pos : 0 < a * x - c := lt_of_lt_of_le (by positivity) hβ_lb
  have hμ_eq : fellerMu |α| (shiftedS α x sTilde) = 2 * |α| + (a * x - c)⁻¹ := by
    have hsub := fellerMu_sub_inv_fellerBeta |α| hsx; rw [hβ_eq] at hsub; linarith
  have hainv : a⁻¹ = Real.exp (-|α| * sTilde) := by
    dsimp only [a]; rw [← Real.exp_neg]; congr 1; ring
  have hdiff : fellerMu |α| (shiftedS α x sTilde) -
      (2 * |α| + x⁻¹ * Real.exp (-|α| * sTilde)) = c / ((a * x - c) * a * x) := by
    rw [hμ_eq, ← hainv]; field_simp [hβ_pos.ne', ha_pos.ne', hx.ne']; ring
  rw [hdiff, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hden_lb : (a ^ 2 / 2) * x ^ 2 ≤ (a * x - c) * a * x := by
    calc (a ^ 2 / 2) * x ^ 2 = (a * x / 2) * (a * x) := by ring
      _ ≤ (a * x - c) * (a * x) := mul_le_mul_of_nonneg_right hβ_lb (by positivity)
      _ = (a * x - c) * a * x := by ring
  calc c / ((a * x - c) * a * x) ≤ c / ((a ^ 2 / 2) * x ^ 2) :=
        div_le_div_of_nonneg_left hc_pos.le (by positivity) hden_lb
    _ = 2 * c / a ^ 2 * (x ^ 2)⁻¹ := by field_simp [ha_pos.ne', hx.ne']

/-- Second-order asymptotic expansion of $\mu(s; \alpha)$ under `shiftedS` for supercritical
$\alpha > 0$:
$$\mu(s; \alpha) = 2\alpha + x^{-1} e^{-\alpha\tilde{s}} + \mathcal{O}(x^{-2})
\qquad (x \to \infty).$$ -/
theorem fellerMu_shiftedS_isBigO {α : ℝ} (hα : 0 < α) (sTilde : ℝ) :
    (fun x : ℝ ↦ fellerMu α (shiftedS α x sTilde) -
      (2 * α + x⁻¹ * Real.exp (-α * sTilde))) =O[atTop] (fun x : ℝ ↦ (x ^ 2)⁻¹) := by
  simpa [abs_of_pos hα] using fellerMu_shiftedS_abs_isBigO hα.ne' sTilde

private lemma inv_beta_shifted_sub_isBigO {α : ℝ} (hα : α ≠ 0) (sTilde : ℝ) :
    (fun x : ℝ ↦ x / fellerBeta |α| (shiftedS α x sTilde) - Real.exp (-|α| * sTilde)) =O[atTop]
      (fun x : ℝ ↦ x⁻¹) := by
  have habs : 0 < |α| := abs_pos.mpr hα
  let a : ℝ := Real.exp (|α| * sTilde); have ha_pos : 0 < a := Real.exp_pos _
  let c : ℝ := (2 * |α|)⁻¹; have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  rw [Asymptotics.isBigO_iff]; refine ⟨2 * c / a ^ 2, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * c / a)]
    with x hx hlarge
  have hax : 2 * c ≤ a * x := by rw [mul_comm a x]; exact (div_le_iff₀ ha_pos).mp hlarge
  have hβ_lb : a * x / 2 ≤ a * x - c := by linarith
  have hβ_pos : 0 < a * x - c := lt_of_lt_of_le (by positivity) hβ_lb
  have hainv : a⁻¹ = Real.exp (-|α| * sTilde) := by
    dsimp only [a]; rw [← Real.exp_neg]; congr 1; ring
  have hdiff : x / fellerBeta |α| (shiftedS α x sTilde) - Real.exp (-|α| * sTilde) =
      c / ((a * x - c) * a) := by
    rw [fellerBeta_shiftedS_abs hα hx sTilde, ← hainv]
    change x / (x * a - c) - a⁻¹ = c / ((a * x - c) * a)
    have hxa : x * a - c ≠ 0 := by linarith
    field_simp [hxa, hβ_pos.ne', ha_pos.ne']; ring
  rw [hdiff, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc c / ((a * x - c) * a) ≤ c / ((a * x / 2) * a) :=
        div_le_div_of_nonneg_left hc_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right hβ_lb ha_pos.le)
    _ = 2 * c / a ^ 2 * x⁻¹ := by field_simp [ha_pos.ne', hx.ne']

/-- First-order asymptotic expansion of $e^{-x / \beta(s; |\alpha|)}$ under `shiftedS` for
$\alpha \ne 0$:
$$e^{-x / \beta(s; |\alpha|)} - \exp(-e^{-|\alpha|\tilde{s}}) = \mathcal{O}(x^{-1})
\qquad (x \to \infty).$$ -/
theorem exp_neg_div_fellerBeta_abs_isBigO {α : ℝ} (hα : α ≠ 0) (sTilde : ℝ) :
    (fun x : ℝ ↦ Real.exp (-x / fellerBeta |α| (shiftedS α x sTilde)) -
      Real.exp (-Real.exp (-|α| * sTilde))) =O[atTop] (fun x : ℝ ↦ x⁻¹) := by
  have hsubO := inv_beta_shifted_sub_isBigO hα sTilde
  have hlim0 : Tendsto
      (fun x : ℝ ↦ -(x / fellerBeta |α| (shiftedS α x sTilde) - Real.exp (-|α| * sTilde)))
      atTop (𝓝 0) := by simpa using (hsubO.trans_tendsto tendsto_inv_atTop_zero).neg
  have hexp1 : (fun u : ℝ ↦ Real.exp u - 1) =O[𝓝 0] id :=
    (Real.exp_sub_sum_range_isBigO_pow 1).congr (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hprod := ((hexp1.comp_tendsto hlim0).trans hsubO.neg_left).const_mul_left
    (Real.exp (-Real.exp (-|α| * sTilde)))
  refine hprod.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with x
  dsimp only [Function.comp_def]
  have hexp_split : Real.exp (-x / fellerBeta |α| (shiftedS α x sTilde)) =
      Real.exp (-Real.exp (-|α| * sTilde)) *
        Real.exp (-(x / fellerBeta |α| (shiftedS α x sTilde) - Real.exp (-|α| * sTilde))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]; ring

/-- First-order relative asymptotic expansion of $e^{-x / \beta(s; \alpha)}$ under `shiftedS` for
supercritical $\alpha > 0$:
$$e^{-x / \beta(s; \alpha)} / \exp(-e^{-\alpha\tilde{s}}) - 1 = \mathcal{O}(x^{-1})
\qquad (x \to \infty).$$ -/
theorem exp_neg_div_fellerBeta_isBigO {α : ℝ} (hα : 0 < α) (sTilde : ℝ) :
    (fun x : ℝ ↦ Real.exp (-x / fellerBeta α (shiftedS α x sTilde)) /
      Real.exp (-Real.exp (-α * sTilde)) - 1) =O[atTop] (fun x : ℝ ↦ x⁻¹) := by
  have h := (exp_neg_div_fellerBeta_abs_isBigO hα.ne' sTilde).const_mul_left
    (Real.exp (-Real.exp (-α * sTilde)))⁻¹
  refine h.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with x; simp only [abs_of_pos hα]
  field_simp [(Real.exp_pos (-Real.exp (-α * sTilde))).ne']

/-! ### Pointwise Limits Under `shiftedS` -/

/-- Pointwise limit $\lim_{x \to \infty} x / \beta(\mathrm{shiftedS}\,\alpha\,x\,\tilde{s};
|\alpha|) = e^{-|\alpha|\tilde{s}}$ for $\alpha \ne 0$. -/
theorem tendsto_x_div_fellerBeta_shiftedS {α : ℝ} (hα : α ≠ 0) (sTilde : ℝ) :
    Tendsto (fun x : ℝ ↦ x / fellerBeta |α| (shiftedS α x sTilde)) atTop
      (𝓝 (Real.exp (-|α| * sTilde))) := by
  have h := (inv_beta_shifted_sub_isBigO hα sTilde).trans_tendsto tendsto_inv_atTop_zero
  simpa using h.add_const (Real.exp (-|α| * sTilde))

/-- Pointwise limit $\lim_{x \to \infty} \mu(\mathrm{shiftedS}\,\alpha\,x\,\tilde{s}; |\alpha|) =
2|\alpha|$ for $\alpha \ne 0$. -/
theorem tendsto_fellerMu_shiftedS {α : ℝ} (hα : α ≠ 0) (sTilde : ℝ) :
    Tendsto (fun x : ℝ ↦ fellerMu |α| (shiftedS α x sTilde)) atTop (𝓝 (2 * |α|)) :=
  (tendsto_fellerMu_abs_atTop α).comp (tendsto_shiftedS_atTop_of_ne_zero hα sTilde)

/-- Pointwise limit of the coalescent hazard rate
$x \mu(s; |\alpha|) / (2\beta(s; |\alpha|)) \to |\alpha| e^{-|\alpha|\tilde{s}}$ under `shiftedS`
as $x \to \infty$ for $\alpha \ne 0$. -/
theorem tendsto_rate_shiftedS {α : ℝ} (hα : α ≠ 0) (sTilde : ℝ) :
    Tendsto (fun x : ℝ ↦ x * fellerMu |α| (shiftedS α x sTilde) /
      (2 * fellerBeta |α| (shiftedS α x sTilde))) atTop
      (𝓝 (|α| * Real.exp (-|α| * sTilde))) := by
  have h1 := tendsto_x_div_fellerBeta_shiftedS hα sTilde
  have h2 := (tendsto_fellerMu_shiftedS hα sTilde).div_const 2
  have hval : Real.exp (-|α| * sTilde) * (2 * |α| / 2) = |α| * Real.exp (-|α| * sTilde) := by ring
  refine ((h1.mul h2).congr fun x ↦ ?_).trans (by rw [hval])
  ring

/-- Pointwise limit $\lim_{x \to \infty} \exp(-x / \beta(\mathrm{shiftedS}\,\alpha\,x\,\tilde{s};
|\alpha|)) = \exp(-e^{-|\alpha|\tilde{s}})$ for $\alpha \ne 0$. -/
theorem tendsto_exp_neg_x_div_fellerBeta_shiftedS {α : ℝ} (hα : α ≠ 0) (sTilde : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (-x / fellerBeta |α| (shiftedS α x sTilde))) atTop
      (𝓝 (Real.exp (-Real.exp (-|α| * sTilde)))) := by
  have h := (exp_neg_div_fellerBeta_abs_isBigO hα sTilde).trans_tendsto tendsto_inv_atTop_zero
  simpa using h.add_const (Real.exp (-Real.exp (-|α| * sTilde)))

/-! ### Limiting Marginal and Joint Shifted Coalescent Densities -/

/-- Limiting marginal probability density of the shifted coalescent time $\tilde{T}_k$ ($k \ge 2$)
as $x \to \infty$, supported on all $\tilde{s} \in \mathbb{R}$:
$$f_{\tilde{T}_k}^{\mathrm{inf}\,T_1}(\tilde{s}) =
\frac{|\alpha|}{(k - 2)!} e^{-|\alpha|(k - 1)\tilde{s}} e^{-e^{-|\alpha|\tilde{s}}}.$$ -/
def largeXInfT1CoalescentDensity (α : ℝ) (k : ℕ) (sTilde : ℝ) : ℝ :=
  if 2 ≤ k then
    (|α| / ((k - 2)! : ℝ)) * Real.exp (-|α| * ((k - 1 : ℕ) : ℝ) * sTilde) *
      Real.exp (-Real.exp (-|α| * sTilde))
  else 0

/-- Definitional unfolding of `largeXInfT1CoalescentDensity`. -/
theorem largeXInfT1CoalescentDensity_def (α : ℝ) (k : ℕ) (sTilde : ℝ) :
    largeXInfT1CoalescentDensity α k sTilde =
      if 2 ≤ k then
        (|α| / ((k - 2)! : ℝ)) * Real.exp (-|α| * ((k - 1 : ℕ) : ℝ) * sTilde) *
          Real.exp (-Real.exp (-|α| * sTilde))
      else 0 :=
  (rfl)

/-- Evaluation of `largeXInfT1CoalescentDensity` for $k \ge 2$. -/
@[simp, grind =]
theorem largeXInfT1CoalescentDensity_of_ge_two (α : ℝ) {k : ℕ} (hk : 2 ≤ k) (sTilde : ℝ) :
    largeXInfT1CoalescentDensity α k sTilde =
      (|α| / ((k - 2)! : ℝ)) * Real.exp (-|α| * ((k - 1 : ℕ) : ℝ) * sTilde) *
        Real.exp (-Real.exp (-|α| * sTilde)) := by
  simp [largeXInfT1CoalescentDensity_def, hk]

/-- Supercritical ($\alpha > 0$) evaluation of `largeXInfT1CoalescentDensity` for $k \ge 2$. -/
theorem largeXInfT1CoalescentDensity_of_pos {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 2 ≤ k)
    (sTilde : ℝ) :
    largeXInfT1CoalescentDensity α k sTilde =
      (α / ((k - 2)! : ℝ)) * Real.exp (-α * ((k - 1 : ℕ) : ℝ) * sTilde) *
        Real.exp (-Real.exp (-α * sTilde)) := by
  simp [hk, abs_of_pos hα]

/-- Nonnegativity of `largeXInfT1CoalescentDensity`. -/
theorem largeXInfT1CoalescentDensity_nonneg (α : ℝ) (k : ℕ) (sTilde : ℝ) :
    0 ≤ largeXInfT1CoalescentDensity α k sTilde := by
  rw [largeXInfT1CoalescentDensity_def]; split_ifs
  · positivity
  · exact le_rfl

/-- For $\alpha \ne 0$, $k \ge 2$, and all $\tilde{s} \in \mathbb{R}$, `infT1CoalescentDensity`
evaluated along `shiftedS α x sTilde` converges pointwise as $x \to \infty$ to
`largeXInfT1CoalescentDensity α k sTilde`. -/
theorem tendsto_infT1CoalescentDensity_shiftedS_abs {α : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    (sTilde : ℝ) :
    Tendsto (fun x ↦ infT1CoalescentDensity α x k (shiftedS α x sTilde)) atTop
      (𝓝 (largeXInfT1CoalescentDensity α k sTilde)) := by
  have hs_pos : ∀ᶠ x : ℝ in atTop, 0 < shiftedS α x sTilde :=
    (tendsto_shiftedS_atTop_of_ne_zero hα sTilde).eventually (eventually_gt_atTop 0)
  have hev : (fun x ↦ infT1CoalescentDensity α x k (shiftedS α x sTilde)) =ᶠ[atTop] fun x ↦
      (x / fellerBeta |α| (shiftedS α x sTilde)) ^ (k - 2) / ((k - 2)! : ℝ) *
        (x * fellerMu |α| (shiftedS α x sTilde) /
          (2 * fellerBeta |α| (shiftedS α x sTilde))) *
        Real.exp (-x / fellerBeta |α| (shiftedS α x sTilde)) := by
    filter_upwards [hs_pos] with x hsx
    exact infT1CoalescentDensity_of_mem α x hk hsx
  refine Tendsto.congr' hev.symm ?_
  rw [largeXInfT1CoalescentDensity_of_ge_two α hk sTilde]
  have h1 := ((tendsto_x_div_fellerBeta_shiftedS hα sTilde).pow (k - 2)).div_const ((k - 2)! : ℝ)
  have h2 := tendsto_rate_shiftedS hα sTilde
  have h3 := tendsto_exp_neg_x_div_fellerBeta_shiftedS hα sTilde
  convert (h1.mul h2).mul h3 using 2
  have hexp_pow : Real.exp (-|α| * sTilde) ^ (k - 2) * (|α| * Real.exp (-|α| * sTilde)) =
      |α| * Real.exp (-|α| * ((k - 1 : ℕ) : ℝ) * sTilde) := by
    rw [← Real.exp_nat_mul]
    have hmul : Real.exp ((k - 2 : ℕ) * (-|α| * sTilde)) * Real.exp (-|α| * sTilde) =
        Real.exp (-|α| * ((k - 1 : ℕ) : ℝ) * sTilde) := by
      rw [← Real.exp_add]; congr 1
      have hk1 : ((k - 1 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k - 1 = k - 2 + 1 by omega)
      rw [hk1]; ring
    calc
      Real.exp ((k - 2 : ℕ) * (-|α| * sTilde)) * (|α| * Real.exp (-|α| * sTilde))
        = |α| * (Real.exp ((k - 2 : ℕ) * (-|α| * sTilde)) * Real.exp (-|α| * sTilde)) := by ring
      _ = |α| * Real.exp (-|α| * ((k - 1 : ℕ) : ℝ) * sTilde) := by rw [hmul]
  calc
    |α| / ((k - 2)! : ℝ) * Real.exp (-|α| * ((k - 1 : ℕ) : ℝ) * sTilde) *
        Real.exp (-Real.exp (-|α| * sTilde))
      = (|α| * Real.exp (-|α| * ((k - 1 : ℕ) : ℝ) * sTilde)) / ((k - 2)! : ℝ) *
          Real.exp (-Real.exp (-|α| * sTilde)) := by ring
    _ = (Real.exp (-|α| * sTilde) ^ (k - 2) * (|α| * Real.exp (-|α| * sTilde))) /
          ((k - 2)! : ℝ) * Real.exp (-Real.exp (-|α| * sTilde)) := by rw [hexp_pow]
    _ = _ := by ring

/-- Supercritical ($\alpha > 0$) $x \to \infty$ pointwise limit of `infT1CoalescentDensity` under
`shiftedS`. -/
theorem tendsto_infT1CoalescentDensity_shiftedS {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 2 ≤ k)
    (sTilde : ℝ) :
    Tendsto (fun x ↦ infT1CoalescentDensity α x k (shiftedS α x sTilde)) atTop
      (𝓝 (largeXInfT1CoalescentDensity α k sTilde)) :=
  tendsto_infT1CoalescentDensity_shiftedS_abs hα.ne' hk sTilde

/-- Limiting joint probability density of the shifted coalescent times
$(\tilde{T}_2, \ldots, \tilde{T}_k)$ ($k \ge 2$) as $x \to \infty$, supported on
`orderedAntiReal (k - 1)`:
$$f_{\tilde{T}_2, \ldots, \tilde{T}_k}^{\mathrm{inf}\,T_1}(\tilde{s}_2, \ldots, \tilde{s}_k) =
\left(\prod_{j = 2}^k |\alpha| e^{-|\alpha|\tilde{s}_j}\right) e^{-e^{-|\alpha|\tilde{s}_k}}.$$ -/
def largeXInfT1JointCoalescentDensity (α : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (sTilde : Fin (k - 1) → ℝ) : ℝ := by
  classical
  exact if sTilde ∈ orderedAntiReal (k - 1) then
    (∏ j : Fin (k - 1), |α| * Real.exp (-|α| * sTilde j)) *
      Real.exp (-Real.exp (-|α| * sTilde ⟨k - 2, by omega⟩))
  else 0

/-- Definitional unfolding of `largeXInfT1JointCoalescentDensity`. -/
theorem largeXInfT1JointCoalescentDensity_def (α : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (sTilde : Fin (k - 1) → ℝ) :
    largeXInfT1JointCoalescentDensity α k hk sTilde =
      (orderedAntiReal (k - 1)).indicator
        (fun v ↦ (∏ j : Fin (k - 1), |α| * Real.exp (-|α| * v j)) *
          Real.exp (-Real.exp (-|α| * v ⟨k - 2, by omega⟩))) sTilde := by
  classical
  change (if sTilde ∈ orderedAntiReal (k - 1) then _ else 0) = _
  rw [Set.indicator]

/-- Evaluation of `largeXInfT1JointCoalescentDensity` on `orderedAntiReal (k - 1)`. -/
@[simp, grind =]
theorem largeXInfT1JointCoalescentDensity_of_mem (α : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {sTilde : Fin (k - 1) → ℝ} (hs : sTilde ∈ orderedAntiReal (k - 1)) :
    largeXInfT1JointCoalescentDensity α k hk sTilde =
      (∏ j : Fin (k - 1), |α| * Real.exp (-|α| * sTilde j)) *
        Real.exp (-Real.exp (-|α| * sTilde ⟨k - 2, by omega⟩)) := by
  rw [largeXInfT1JointCoalescentDensity_def, Set.indicator_of_mem hs]

/-- `largeXInfT1JointCoalescentDensity` vanishes outside `orderedAntiReal (k - 1)`. -/
theorem largeXInfT1JointCoalescentDensity_of_notMem (α : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {sTilde : Fin (k - 1) → ℝ} (hs : sTilde ∉ orderedAntiReal (k - 1)) :
    largeXInfT1JointCoalescentDensity α k hk sTilde = 0 := by
  rw [largeXInfT1JointCoalescentDensity_def, Set.indicator_of_notMem hs]

/-- Nonnegativity of `largeXInfT1JointCoalescentDensity`. -/
theorem largeXInfT1JointCoalescentDensity_nonneg (α : ℝ) {k : ℕ} (hk : 2 ≤ k)
    (sTilde : Fin (k - 1) → ℝ) :
    0 ≤ largeXInfT1JointCoalescentDensity α k hk sTilde := by
  by_cases hs : sTilde ∈ orderedAntiReal (k - 1)
  · rw [largeXInfT1JointCoalescentDensity_of_mem α hk hs]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (Real.exp_pos _).le
  · rw [largeXInfT1JointCoalescentDensity_of_notMem α hk hs]

private lemma tendsto_finset_prod_atTop {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- For $\alpha \ne 0$, $k \ge 2$, and $\tilde{s} \in \mathrm{orderedAntiReal}\,(k - 1)$,
`infT1JointCoalescentDensity` evaluated coordinatewise along `shiftedS α x` converges as
$x \to \infty$ to `largeXInfT1JointCoalescentDensity α k hk sTilde`. -/
theorem tendsto_infT1JointCoalescentDensity_shiftedS_abs {α : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    {sTilde : Fin (k - 1) → ℝ} (hs : sTilde ∈ orderedAntiReal (k - 1)) :
    Tendsto
      (fun x ↦ infT1JointCoalescentDensity α x k hk (fun j ↦ shiftedS α x (sTilde j))) atTop
      (𝓝 (largeXInfT1JointCoalescentDensity α k hk sTilde)) := by
  have hanti : StrictAnti sTilde := mem_orderedAntiReal_iff.mp hs
  let last : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hlast_pos : ∀ᶠ x : ℝ in atTop, 0 < shiftedS α x (sTilde last) :=
    (tendsto_shiftedS_atTop_of_ne_zero hα (sTilde last)).eventually (eventually_gt_atTop 0)
  have hev : (fun x ↦ infT1JointCoalescentDensity α x k hk (fun j ↦ shiftedS α x (sTilde j)))
      =ᶠ[atTop] fun x ↦
        (∏ j : Fin (k - 1),
          x * fellerMu |α| (shiftedS α x (sTilde j)) /
            (2 * fellerBeta |α| (shiftedS α x (sTilde j)))) *
          Real.exp (-x / fellerBeta |α| (shiftedS α x (sTilde last))) := by
    filter_upwards [hlast_pos] with x hpos
    have hmem : (fun j ↦ shiftedS α x (sTilde j)) ∈ orderedAntiPos (k - 1) := by
      refine mem_orderedAntiPos_iff.mpr ⟨fun j ↦ ?_, fun a b hab ↦ ?_⟩
      · have hj_le : j ≤ last := Fin.le_def.mpr (by dsimp only [last]; omega)
        rcases eq_or_lt_of_le hj_le with rfl | hj_lt
        · exact hpos
        · have hlt : sTilde last < sTilde j := hanti hj_lt
          linarith [shiftedS_def α x (sTilde last), shiftedS_def α x (sTilde j)]
      · have hlt : sTilde b < sTilde a := hanti hab
        linarith [shiftedS_def α x (sTilde a), shiftedS_def α x (sTilde b)]
    exact infT1JointCoalescentDensity_of_mem α x hk hmem
  refine Tendsto.congr' hev.symm ?_
  rw [largeXInfT1JointCoalescentDensity_of_mem α hk hs]
  have hprod_tend : Tendsto
      (fun x ↦ ∏ j : Fin (k - 1),
        x * fellerMu |α| (shiftedS α x (sTilde j)) /
          (2 * fellerBeta |α| (shiftedS α x (sTilde j))))
      atTop (𝓝 (∏ j : Fin (k - 1), |α| * Real.exp (-|α| * sTilde j))) :=
    tendsto_finset_prod_atTop _ fun j _ ↦ tendsto_rate_shiftedS hα (sTilde j)
  exact hprod_tend.mul (tendsto_exp_neg_x_div_fellerBeta_shiftedS hα (sTilde last))

/-- Supercritical ($\alpha > 0$) $x \to \infty$ pointwise limit of `infT1JointCoalescentDensity`
under `shiftedS`. -/
theorem tendsto_infT1JointCoalescentDensity_shiftedS {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 2 ≤ k)
    {sTilde : Fin (k - 1) → ℝ} (hs : sTilde ∈ orderedAntiReal (k - 1)) :
    Tendsto
      (fun x ↦ infT1JointCoalescentDensity α x k hk (fun j ↦ shiftedS α x (sTilde j))) atTop
      (𝓝 (largeXInfT1JointCoalescentDensity α k hk sTilde)) :=
  tendsto_infT1JointCoalescentDensity_shiftedS_abs hα.ne' hk hs

/-! ### Explicit Decreasing-Intensity Poisson Realization on $\mathbb{R}$ -/

/-- Explicit smooth strictly decreasing inverse $G(u) = -|\alpha|^{-1} \log u$ ($u > 0$) for the
limiting cumulative intensity $\Phi(\tilde{s}) = e^{-|\alpha|\tilde{s}}$ on $\mathbb{R}$. -/
def largeXInfT1TimeChange (α u : ℝ) : ℝ :=
  if 0 < u then -|α|⁻¹ * Real.log u else 0

/-- Definitional unfolding of `largeXInfT1TimeChange`. -/
theorem largeXInfT1TimeChange_def (α u : ℝ) :
    largeXInfT1TimeChange α u = if 0 < u then -|α|⁻¹ * Real.log u else 0 :=
  (rfl)

/-- Evaluation of `largeXInfT1TimeChange` for $u > 0$. -/
@[simp, grind =]
theorem largeXInfT1TimeChange_of_pos (α : ℝ) {u : ℝ} (hu : 0 < u) :
    largeXInfT1TimeChange α u = -|α|⁻¹ * Real.log u := by
  simp [largeXInfT1TimeChange_def, hu]

private lemma largeXPhi_deriv {α : ℝ} (hα : α ≠ 0) :
    ∀ s : ℝ, HasDerivAt (fun v ↦ Real.exp (-|α| * v)) (-(|α| * Real.exp (-|α| * s))) s ∧
      0 < |α| * Real.exp (-|α| * s) := by
  intro s
  have habs : 0 < |α| := abs_pos.mpr hα
  have h1 : HasDerivAt (fun v : ℝ ↦ -|α| * v) (-|α|) s := by
    simpa using (hasDerivAt_id s).const_mul (-|α|)
  have h2 : HasDerivAt (fun v ↦ Real.exp (-|α| * v)) (-(|α| * Real.exp (-|α| * s))) s := by
    convert h1.exp using 1; ring
  exact ⟨h2, by positivity⟩

private lemma largeXPhi_atBot {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fun v : ℝ ↦ Real.exp (-|α| * v)) atBot atTop := by
  have habs : 0 < |α| := abs_pos.mpr hα
  have hlin : Tendsto (fun v : ℝ ↦ -|α| * v) atBot atTop :=
    tendsto_id.const_mul_atBot_of_neg (neg_lt_zero.mpr habs)
  exact Real.tendsto_exp_atTop.comp hlin

private lemma largeXPhi_atTop {α : ℝ} (hα : α ≠ 0) :
    Tendsto (fun v : ℝ ↦ Real.exp (-|α| * v)) atTop (𝓝 0) := by
  have habs : 0 < |α| := abs_pos.mpr hα
  have hlin : Tendsto (fun v : ℝ ↦ -|α| * v) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr habs)
  exact Real.tendsto_exp_atBot.comp hlin

private lemma measurable_largeXInfT1TimeChange (α : ℝ) :
    Measurable (largeXInfT1TimeChange α) := by
  have heq : largeXInfT1TimeChange α = (Set.Ioi 0).piecewise (fun u ↦ -|α|⁻¹ * Real.log u) 0 := by
    ext u; by_cases hu : 0 < u <;> simp [largeXInfT1TimeChange_def, hu, Set.piecewise]
  rw [heq]
  exact Measurable.piecewise measurableSet_Ioi
    (measurable_const.mul Real.measurable_log) measurable_const

private lemma largeXInfT1TimeChange_left {α : ℝ} (hα : α ≠ 0) (s : ℝ) :
    largeXInfT1TimeChange α (Real.exp (-|α| * s)) = s := by
  have habs : |α| ≠ 0 := abs_ne_zero.mpr hα
  rw [largeXInfT1TimeChange_of_pos α (Real.exp_pos _), Real.log_exp]
  field_simp [habs]

private lemma largeXInfT1TimeChange_right {α : ℝ} (hα : α ≠ 0) {u : ℝ} (hu : 0 < u) :
    Real.exp (-|α| * largeXInfT1TimeChange α u) = u := by
  have habs : |α| ≠ 0 := abs_ne_zero.mpr hα
  rw [largeXInfT1TimeChange_of_pos α hu]
  have harg : -|α| * (-|α|⁻¹ * Real.log u) = Real.log u := by field_simp [habs]
  rw [harg, Real.exp_log hu]

/-- Shifted-Poisson law of the shifted ancestral count $1 + N((\tilde{s}, \infty))$ on $\mathbb{R}$
with rate $e^{-|\alpha|\tilde{s}}$, constructed via `largeXInfT1TimeChange` from a unit-rate
Poisson random measure on `ℝ≥0`. -/
theorem hasLaw_largeXInfT1_ancestorCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {α : ℝ} (hα : α ≠ 0) (sTilde : ℝ) :
    HasLaw
      (fun ω ↦
        1 + ⌊(((M ω).map fun u : ℝ≥0 ↦ largeXInfT1TimeChange α (u : ℝ)) (Ioi sTilde)).toNNReal⌋₊)
      ((poissonMeasure (Real.exp (-|α| * sTilde)).toNNReal).map (· + 1)) P := by
  have hm : Measurable (fun n : ℕ ↦ 1 + n) := measurable_const.add measurable_id
  have hcnt := hasLaw_decreasing_count_real hM (largeXPhi_deriv hα) (largeXPhi_atBot hα)
    (largeXPhi_atTop hα) (measurable_largeXInfT1TimeChange α)
    (largeXInfT1TimeChange_left hα) (fun _ hu ↦ largeXInfT1TimeChange_right hα hu) sTilde
  have hcomp := (hasLaw_map (P := poissonMeasure (Real.exp (-|α| * sTilde)).toNNReal)
    hm.aemeasurable).comp hcnt
  have hmap_eq :
      (poissonMeasure (Real.exp (-|α| * sTilde)).toNNReal).map (fun n ↦ 1 + n) =
        (poissonMeasure (Real.exp (-|α| * sTilde)).toNNReal).map (· + 1) := by
    congr 1; funext n; omega
  rwa [hmap_eq] at hcomp

/-- Marginal density law of $\tilde{T}_k = -|\alpha|^{-1}\log E_{k - 2}$ ($k \ge 2$) on
$\mathbb{R}$ from a unit-rate Poisson random measure on `ℝ≥0`. -/
theorem hasLaw_largeXInfT1_coalescentTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {α : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    HasLaw (fun ω ↦ largeXInfT1TimeChange α ((M ω).occurrenceTime (k - 2)).toReal)
      (volume.withDensity fun s : ℝ ↦
        ENNReal.ofReal (largeXInfT1CoalescentDensity α k s)) P := by
  have hlaw := hasLaw_decreasing_time_real hM (largeXPhi_deriv hα) (largeXPhi_atBot hα)
    (largeXPhi_atTop hα) (measurable_largeXInfT1TimeChange α)
    (largeXInfT1TimeChange_left hα) (k := k - 1) (by omega)
  have heq : (fun s : ℝ ↦ ENNReal.ofReal
      (Real.exp (-|α| * s) ^ (k - 1 - 1) / ((k - 1 - 1)! : ℝ) *
        (|α| * Real.exp (-|α| * s)) * Real.exp (-Real.exp (-|α| * s)))) =
      fun s : ℝ ↦ ENNReal.ofReal (largeXInfT1CoalescentDensity α k s) := by
    ext s; rw [largeXInfT1CoalescentDensity_of_ge_two α hk s]; congr 1
    rw [show k - 1 - 1 = k - 2 by omega, ← Real.exp_nat_mul]
    have hexp : Real.exp ((k - 2 : ℕ) * (-|α| * s)) * Real.exp (-|α| * s) =
        Real.exp (-|α| * ((k - 1 : ℕ) : ℝ) * s) := by
      rw [← Real.exp_add]; congr 1
      have hk1 : ((k - 1 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k - 1 = k - 2 + 1 by omega)
      rw [hk1]; ring
    calc Real.exp ((k - 2 : ℕ) * (-|α| * s)) / ((k - 2)! : ℝ) * (|α| * Real.exp (-|α| * s)) *
            Real.exp (-Real.exp (-|α| * s))
        = (|α| / ((k - 2)! : ℝ)) *
            (Real.exp ((k - 2 : ℕ) * (-|α| * s)) * Real.exp (-|α| * s)) *
            Real.exp (-Real.exp (-|α| * s)) := by ring
      _ = _ := by rw [hexp]
  rw [heq] at hlaw
  simpa only [show k - 1 - 1 = k - 2 by omega] using hlaw

/-- Joint density law of $(\tilde{T}_2, \ldots, \tilde{T}_k)$ ($k \ge 2$) on
`orderedAntiReal (k - 1)` from a unit-rate Poisson random measure on `ℝ≥0`. -/
theorem hasLaw_largeXInfT1_jointCoalescentTimes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume)
    {α : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    HasLaw (fun ω (i : Fin (k - 1)) ↦
        largeXInfT1TimeChange α ((M ω).occurrenceTime i.1).toReal)
      (volume.withDensity fun s : Fin (k - 1) → ℝ ↦
        ENNReal.ofReal (largeXInfT1JointCoalescentDensity α k hk s)) P := by
  have hlaw := hasLaw_decreasing_times_joint_real hM (largeXPhi_deriv hα) (largeXPhi_atBot hα)
    (largeXPhi_atTop hα) (measurable_largeXInfT1TimeChange α)
    (largeXInfT1TimeChange_left hα) (fun _ hu ↦ largeXInfT1TimeChange_right hα hu)
    (k := k - 1) (by omega)
  have heq : (fun s : Fin (k - 1) → ℝ ↦ ENNReal.ofReal ((orderedAntiReal (k - 1)).indicator
      (fun v ↦ (∏ j : Fin (k - 1), |α| * Real.exp (-|α| * v j)) *
        Real.exp (-Real.exp (-|α| * v ⟨k - 1 - 1, by omega⟩))) s)) =
      fun s : Fin (k - 1) → ℝ ↦
        ENNReal.ofReal (largeXInfT1JointCoalescentDensity α k hk s) := by
    ext s; rw [largeXInfT1JointCoalescentDensity_def]; simp only [show k - 1 - 1 = k - 2 by omega]
  rwa [heq] at hlaw

private lemma measurable_largeXInfT1CoalescentDensity (α : ℝ) (k : ℕ) :
    Measurable (largeXInfT1CoalescentDensity α k) := by
  by_cases hk : 2 ≤ k
  · rw [show largeXInfT1CoalescentDensity α k = fun s ↦
        (|α| / ((k - 2)! : ℝ)) * Real.exp (-|α| * ((k - 1 : ℕ) : ℝ) * s) *
          Real.exp (-Real.exp (-|α| * s)) by
      ext s; exact largeXInfT1CoalescentDensity_of_ge_two α hk s]
    fun_prop
  · rw [show largeXInfT1CoalescentDensity α k = fun _ ↦ 0 by
      ext s; simp [largeXInfT1CoalescentDensity_def, hk]]
    exact measurable_const

private lemma measurable_largeXInfT1JointCoalescentDensity (α : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    Measurable (largeXInfT1JointCoalescentDensity α k hk) := by
  let last : Fin (k - 1) := ⟨k - 2, by omega⟩
  rw [show largeXInfT1JointCoalescentDensity α k hk =
      (orderedAntiReal (k - 1)).indicator fun v ↦
        (∏ j : Fin (k - 1), |α| * Real.exp (-|α| * v j)) *
          Real.exp (-Real.exp (-|α| * v last)) by
    ext v; exact largeXInfT1JointCoalescentDensity_def α k hk v]
  refine ((Finset.measurable_prod _ fun j _ ↦ ?_).mul ?_).indicator
    (measurableSet_orderedAntiReal (k - 1))
  · exact measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply j)))
  · exact Real.measurable_exp.comp
      (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply last))).neg

/-- Normalization of `largeXInfT1CoalescentDensity` over $\mathbb{R}$ for $\alpha \ne 0$ and
$k \ge 2$. -/
theorem integral_largeXInfT1CoalescentDensity_eq_one {α : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    ∫ s : ℝ, largeXInfT1CoalescentDensity α k s = 1 := by
  have hM := isPoissonRandomMeasure_poissonLaw nnvolume
  let _ := hM.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (volume.withDensity fun s : ℝ ↦
      ENNReal.ofReal (largeXInfT1CoalescentDensity α k s)) :=
    (hasLaw_largeXInfT1_coalescentTime hM hα hk).isProbabilityMeasure_iff.mp inferInstance
  have hlint : ∫⁻ s : ℝ, ENNReal.ofReal (largeXInfT1CoalescentDensity α k s) = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using hprob.measure_univ
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun s ↦ largeXInfT1CoalescentDensity_nonneg α k s)
    (measurable_largeXInfT1CoalescentDensity α k).aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-- Normalization of `largeXInfT1JointCoalescentDensity` over `orderedAntiReal (k - 1)` for
$\alpha \ne 0$ and $k \ge 2$. -/
theorem integral_largeXInfT1JointCoalescentDensity_eq_one {α : ℝ} (hα : α ≠ 0) {k : ℕ}
    (hk : 2 ≤ k) :
    ∫ s in orderedAntiReal (k - 1), largeXInfT1JointCoalescentDensity α k hk s = 1 := by
  have hM := isPoissonRandomMeasure_poissonLaw nnvolume
  let _ := hM.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (volume.withDensity fun s : Fin (k - 1) → ℝ ↦
      ENNReal.ofReal (largeXInfT1JointCoalescentDensity α k hk s)) :=
    (hasLaw_largeXInfT1_jointCoalescentTimes hM hα hk).isProbabilityMeasure_iff.mp inferInstance
  have hlint : ∫⁻ s : Fin (k - 1) → ℝ,
      ENNReal.ofReal (largeXInfT1JointCoalescentDensity α k hk s) = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using hprob.measure_univ
  have hind : (orderedAntiReal (k - 1)).indicator (largeXInfT1JointCoalescentDensity α k hk) =
      largeXInfT1JointCoalescentDensity α k hk := by
    ext s; by_cases hs : s ∈ orderedAntiReal (k - 1)
    · rw [Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, largeXInfT1JointCoalescentDensity_of_notMem α hk hs]
  rw [← integral_indicator (measurableSet_orderedAntiReal (k - 1)), hind,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun s ↦ largeXInfT1JointCoalescentDensity_nonneg α hk s)
      (measurable_largeXInfT1JointCoalescentDensity α hk).aestronglyMeasurable,
    hlint, ENNReal.toReal_one]

end Papers.arxiv_2504_19428

end
