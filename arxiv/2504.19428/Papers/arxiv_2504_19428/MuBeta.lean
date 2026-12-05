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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Feller Diffusion Parameter Functions $\mu$, $\beta$, and $U$

Defines and develops the algebraic, differential, and sign-symmetry API for the Feller diffusion
parameter functions $\mu(t; \alpha)$, $\beta(t; \alpha)$, and $U(t, s; \alpha)$ appearing in
Burden and Griffiths, *The Feller diffusion conditioned on a single ancestral founder*
(`arXiv:2504.19428`).

## Main declarations

* `Papers.«arxiv-2504.19428».fellerMu`: the parameter function $\mu(t; \alpha)$.
* `Papers.«arxiv-2504.19428».fellerBeta`: the parameter function $\beta(t; \alpha)$.
* `Papers.«arxiv-2504.19428».fellerU`: the combined parameter $U(t, s; \alpha)$.
* Positivity, continuity, measurability, and $\alpha \to 0$ continuity (`fellerMu_pos`,
  `fellerBeta_pos`, `fellerU_pos`, `continuousOn_fellerMu`, `continuousOn_fellerBeta`,
  `measurable_fellerMu`, `measurable_fellerBeta`, `tendsto_fellerMu_alpha_zero`,
  `tendsto_fellerBeta_alpha_zero`).
* Algebraic, derivative, and sign-symmetry identities (`fellerMu_mul_fellerBeta`,
  `fellerMu_sub_inv_fellerBeta`, `hasDerivAt_fellerMu`, `hasDerivAt_inv_fellerBeta`,
  `hasDerivAt_fellerBeta`, `inv_fellerBeta_sub_mul_sub`, `fellerU_symm`,
  `fellerMu_div_fellerBeta_mul_fellerU`, `inv_fellerBeta_sub_eq_fellerMu_sub`,
  `fellerU_identity2`, `fellerMu_mul_fellerBeta_neg`, `fellerBeta_neg_eq_inv_fellerMu`,
  `fellerMu_div_fellerBeta_abs`, `inv_fellerBeta_sub_abs`, `fellerU_abs`,
  `fellerMu_div_fellerBeta_eq_sinh`).

## Source correspondence

* Section 2.1 (`\label{mubetaDef}`): `fellerMu`, `fellerBeta`.
* Appendix A (`\label{sec:MuBetaIdentities}`):
  - `\label{mubetaIdentity1}`: `fellerMu_mul_fellerBeta`, `fellerMu_sub_inv_fellerBeta`,
    `hasDerivAt_fellerMu`, `hasDerivAt_inv_fellerBeta`, `hasDerivAt_fellerBeta`.
  - Unnumbered second equation of Appendix A: `inv_fellerBeta_sub_mul_sub`.
  - `\label{UtsDefn}`: `fellerU`, `fellerU_symm`.
  - `\label{UIdentity1}`: `fellerMu_div_fellerBeta_mul_fellerU`,
    `inv_fellerBeta_sub_eq_fellerMu_sub`.
  - `\label{UIdentity2}`: `fellerU_identity2`.
  - `\label{mubetaIdentity3}`: `fellerMu_mul_fellerBeta_neg`, `fellerBeta_neg_eq_inv_fellerMu`.
  - `\label{mubetaIdentity4}`: `fellerMu_div_fellerBeta_abs`, `inv_fellerBeta_sub_abs`,
    `fellerMu_div_fellerBeta_eq_sinh`.
  - `\label{UIdentity3}`: `fellerU_abs`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_19428

/-! ### Definitions and Basic Evaluation Lemmas -/

/-- The Feller diffusion parameter function $\mu(t; \alpha)$, defined as $2 / t$ for $\alpha = 0$
and $2\alpha e^{\alpha t} / (e^{\alpha t} - 1)$ for $\alpha \ne 0$. -/
noncomputable def fellerMu (α t : ℝ) : ℝ :=
  if α = 0 then 2 / t else 2 * α * Real.exp (α * t) / (Real.exp (α * t) - 1)

/-- Definitional unfolding of `fellerMu`. -/
theorem fellerMu_def (α t : ℝ) :
    fellerMu α t = if α = 0 then 2 / t else 2 * α * Real.exp (α * t) / (Real.exp (α * t) - 1) := by
  rfl

/-- Evaluation of `fellerMu` at the critical drift $\alpha = 0$. -/
@[simp, grind =]
theorem fellerMu_zero_left (t : ℝ) : fellerMu 0 t = 2 / t := by
  simp [fellerMu_def]

/-- Evaluation of `fellerMu` at a nonzero drift $\alpha \ne 0$. -/
theorem fellerMu_of_ne_zero {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    fellerMu α t = 2 * α * Real.exp (α * t) / (Real.exp (α * t) - 1) := by
  simp [fellerMu_def, hα]

/-- The Feller diffusion parameter function $\beta(t; \alpha)$, defined as $t / 2$ for $\alpha = 0$
and $(e^{\alpha t} - 1) / (2\alpha)$ for $\alpha \ne 0$. -/
noncomputable def fellerBeta (α t : ℝ) : ℝ :=
  if α = 0 then t / 2 else (Real.exp (α * t) - 1) / (2 * α)

/-- Definitional unfolding of `fellerBeta`. -/
theorem fellerBeta_def (α t : ℝ) :
    fellerBeta α t = if α = 0 then t / 2 else (Real.exp (α * t) - 1) / (2 * α) := by
  rfl

/-- Evaluation of `fellerBeta` at the critical drift $\alpha = 0$. -/
@[simp, grind =]
theorem fellerBeta_zero_left (t : ℝ) : fellerBeta 0 t = t / 2 := by
  simp [fellerBeta_def]

/-- Evaluation of `fellerBeta` at a nonzero drift $\alpha \ne 0$. -/
theorem fellerBeta_of_ne_zero {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    fellerBeta α t = (Real.exp (α * t) - 1) / (2 * α) := by
  simp [fellerBeta_def, hα]

/-- The combined Feller parameter $U(t, s; \alpha) = \beta(t - s; \alpha)^{-1} + \mu(s; \alpha)$. -/
noncomputable def fellerU (α t s : ℝ) : ℝ :=
  (fellerBeta α (t - s))⁻¹ + fellerMu α s

/-- Definitional unfolding of `fellerU`. -/
theorem fellerU_def (α t s : ℝ) :
    fellerU α t s = (fellerBeta α (t - s))⁻¹ + fellerMu α s := by
  rfl

private lemma exp_mul_sub_one_ne_zero {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    Real.exp (α * t) - 1 ≠ 0 := by
  intro h
  have h1 : Real.exp (α * t) = Real.exp 0 := by
    rw [Real.exp_zero]
    exact sub_eq_zero.mp h
  have h2 : α * t = 0 := Real.exp_injective h1
  rcases mul_eq_zero.mp h2 with rfl | ht0
  · exact hα rfl
  · exact ht.ne' ht0

private lemma exp_mul_sub_exp_mul_ne_zero {α t s : ℝ} (hα : α ≠ 0) (hst : s < t) :
    Real.exp (α * t) - Real.exp (α * s) ≠ 0 := by
  intro h
  have h1 : Real.exp (α * t) = Real.exp (α * s) := sub_eq_zero.mp h
  have h2 : α * t = α * s := Real.exp_injective h1
  have h3 : α * (t - s) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with rfl | hts0
  · exact hα rfl
  · exact (sub_pos.mpr hst).ne' hts0

/-! ### Positivity, Nonvanishing, Continuity, and Measurability -/

/-- For any drift $\alpha \in \mathbb{R}$ and time $t > 0$, $\mu(t; \alpha) > 0$. -/
theorem fellerMu_pos (α : ℝ) {t : ℝ} (ht : 0 < t) : 0 < fellerMu α t := by
  by_cases hα : α = 0
  · subst hα; simp only [fellerMu_zero_left]; positivity
  · rw [fellerMu_of_ne_zero hα]
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hexp : Real.exp (α * t) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hneg ht)
      exact div_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)) (by linarith)
    · have hexp : 1 < Real.exp (α * t) := Real.one_lt_exp_iff.mpr (mul_pos hpos ht)
      exact div_pos (mul_pos (by linarith) (Real.exp_pos _)) (by linarith)

/-- For any drift $\alpha \in \mathbb{R}$ and time $t > 0$, $\beta(t; \alpha) > 0$. -/
theorem fellerBeta_pos (α : ℝ) {t : ℝ} (ht : 0 < t) : 0 < fellerBeta α t := by
  by_cases hα : α = 0
  · subst hα; simp only [fellerBeta_zero_left]; positivity
  · rw [fellerBeta_of_ne_zero hα]
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hexp : Real.exp (α * t) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hneg ht)
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · have hexp : 1 < Real.exp (α * t) := Real.one_lt_exp_iff.mpr (mul_pos hpos ht)
      exact div_pos (by linarith) (by linarith)

/-- For any drift $\alpha \in \mathbb{R}$ and times $0 < s < t$, $U(t, s; \alpha) > 0$. -/
theorem fellerU_pos (α : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s < t) : 0 < fellerU α t s := by
  rw [fellerU_def]
  exact add_pos (inv_pos.mpr (fellerBeta_pos α (sub_pos.mpr hst))) (fellerMu_pos α hs)

/-- For any drift $\alpha \in \mathbb{R}$ and time $t > 0$, $\mu(t; \alpha) \ne 0$. -/
theorem fellerMu_ne_zero (α : ℝ) {t : ℝ} (ht : 0 < t) : fellerMu α t ≠ 0 :=
  (fellerMu_pos α ht).ne'

/-- For any drift $\alpha \in \mathbb{R}$ and time $t > 0$, $\beta(t; \alpha) \ne 0$. -/
theorem fellerBeta_ne_zero (α : ℝ) {t : ℝ} (ht : 0 < t) : fellerBeta α t ≠ 0 :=
  (fellerBeta_pos α ht).ne'

/-- For any drift $\alpha \in \mathbb{R}$ and times $0 < s < t$, $U(t, s; \alpha) \ne 0$. -/
theorem fellerU_ne_zero (α : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s < t) : fellerU α t s ≠ 0 :=
  (fellerU_pos α hs hst).ne'

/-- For any drift $\alpha \in \mathbb{R}$, $t \mapsto \mu(t; \alpha)$ is continuous on
$(0, \infty)$. -/
theorem continuousOn_fellerMu (α : ℝ) : ContinuousOn (fellerMu α) (Set.Ioi 0) := by
  by_cases hα : α = 0
  · subst hα
    have hfun : fellerMu 0 = fun t ↦ 2 / t := by ext t; exact fellerMu_zero_left t
    rw [hfun]
    exact continuousOn_const.div continuousOn_id fun t ht ↦ ne_of_gt ht
  · have hfun : fellerMu α = fun t ↦ 2 * α * Real.exp (α * t) / (Real.exp (α * t) - 1) := by
      ext t; exact fellerMu_of_ne_zero hα t
    rw [hfun]
    refine (continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn).div
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.sub
        continuousOn_const) fun t ht ↦ exp_mul_sub_one_ne_zero hα ht

/-- For any drift $\alpha \in \mathbb{R}$, $t \mapsto \beta(t; \alpha)$ is continuous on
$(0, \infty)$. -/
theorem continuousOn_fellerBeta (α : ℝ) : ContinuousOn (fellerBeta α) (Set.Ioi 0) := by
  by_cases hα : α = 0
  · subst hα
    have hfun : fellerBeta 0 = fun t ↦ t / 2 := by ext t; exact fellerBeta_zero_left t
    rw [hfun]
    exact continuousOn_id.div_const 2
  · have hfun : fellerBeta α = fun t ↦ (Real.exp (α * t) - 1) / (2 * α) := by
      ext t; exact fellerBeta_of_ne_zero hα t
    rw [hfun]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.sub
      continuousOn_const).div_const (2 * α)

/-- For any drift $\alpha \in \mathbb{R}$, $t \mapsto \mu(t; \alpha)$ is Borel measurable. -/
theorem measurable_fellerMu (α : ℝ) : Measurable (fellerMu α) := by
  by_cases hα : α = 0
  · subst hα
    have hfun : fellerMu 0 = fun t ↦ 2 / t := by ext t; exact fellerMu_zero_left t
    rw [hfun]
    exact measurable_const.div measurable_id
  · have hfun : fellerMu α = fun t ↦ 2 * α * Real.exp (α * t) / (Real.exp (α * t) - 1) := by
      ext t; exact fellerMu_of_ne_zero hα t
    rw [hfun]
    exact (measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).div
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).sub
        measurable_const)

/-- For any drift $\alpha \in \mathbb{R}$, $t \mapsto \beta(t; \alpha)$ is Borel measurable. -/
theorem measurable_fellerBeta (α : ℝ) : Measurable (fellerBeta α) := by
  by_cases hα : α = 0
  · subst hα
    have hfun : fellerBeta 0 = fun t ↦ t / 2 := by ext t; exact fellerBeta_zero_left t
    rw [hfun]
    exact measurable_id.div_const 2
  · have hfun : fellerBeta α = fun t ↦ (Real.exp (α * t) - 1) / (2 * α) := by
      ext t; exact fellerBeta_of_ne_zero hα t
    rw [hfun]
    exact ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).sub
      measurable_const).div_const (2 * α)

/-- For any fixed $t \in \mathbb{R}$,
$\lim_{\alpha \to 0} \beta(t; \alpha) = \beta(t; 0) = t / 2$. -/
theorem tendsto_fellerBeta_alpha_zero (t : ℝ) :
    Tendsto (fun α ↦ fellerBeta α t) (𝓝 0) (𝓝 (fellerBeta 0 t)) := by
  have hderiv : HasDerivAt (fun α ↦ Real.exp (α * t)) t 0 := by
    have h1 : HasDerivAt (fun α ↦ α * t) t 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const t
    simpa using h1.exp
  have hslope : Tendsto (fun α ↦ (Real.exp (α * t) - 1) / α) (𝓝[≠] 0) (𝓝 t) := by
    simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, inv_mul_eq_div] using hderiv
  have hhalf : Tendsto (fun α ↦ (Real.exp (α * t) - 1) / α / 2) (𝓝[≠] 0) (𝓝 (t / 2)) :=
    hslope.div_const 2
  have hlim : Tendsto (fun α ↦ fellerBeta α t) (𝓝[≠] 0) (𝓝 (fellerBeta 0 t)) := by
    rw [fellerBeta_zero_left]
    refine hhalf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
    rw [fellerBeta_of_ne_zero hα]
    ring
  exact continuousAt_iff_punctured_nhds.mpr hlim

/-- For any fixed time $t > 0$, $\lim_{\alpha \to 0} \mu(t; \alpha) = \mu(t; 0) = 2 / t$. -/
theorem tendsto_fellerMu_alpha_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun α ↦ fellerMu α t) (𝓝 0) (𝓝 (fellerMu 0 t)) := by
  have hbeta := tendsto_fellerBeta_alpha_zero t
  have hexp : Tendsto (fun α ↦ Real.exp (α * t)) (𝓝 0) (𝓝 1) := by
    have hcont : Continuous (fun α ↦ Real.exp (α * t)) :=
      Real.continuous_exp.comp (continuous_id.mul continuous_const)
    simpa using hcont.tendsto 0
  have hdiv : Tendsto (fun α ↦ Real.exp (α * t) / fellerBeta α t) (𝓝 0)
      (𝓝 (1 / fellerBeta 0 t)) :=
    hexp.div hbeta (fellerBeta_ne_zero 0 ht)
  have hval : 1 / fellerBeta 0 t = fellerMu 0 t := by
    simp only [fellerBeta_zero_left, fellerMu_zero_left]
    field_simp
  rw [hval] at hdiv
  refine hdiv.congr fun α ↦ ?_
  by_cases hα : α = 0
  · subst hα
    simp only [zero_mul, Real.exp_zero, fellerBeta_zero_left, fellerMu_zero_left]
    field_simp
  · rw [fellerBeta_of_ne_zero hα, fellerMu_of_ne_zero hα]
    have hne := exp_mul_sub_one_ne_zero hα ht
    field_simp [hne, hα]

/-! ### Algebraic, Differential, and Sign-Symmetry Identities -/

/-- For any drift $\alpha \in \mathbb{R}$ and time $t > 0$,
$\mu(t; \alpha)\,\beta(t; \alpha) = e^{\alpha t}$. -/
theorem fellerMu_mul_fellerBeta (α : ℝ) {t : ℝ} (ht : 0 < t) :
    fellerMu α t * fellerBeta α t = Real.exp (α * t) := by
  by_cases hα : α = 0
  · subst hα
    simp only [fellerMu_zero_left, fellerBeta_zero_left, zero_mul, Real.exp_zero]
    field_simp [ht.ne']
  · rw [fellerMu_of_ne_zero hα, fellerBeta_of_ne_zero hα]
    have hne := exp_mul_sub_one_ne_zero hα ht
    field_simp [hne, hα]

/-- For any drift $\alpha \in \mathbb{R}$ and time $t > 0$,
$\mu(t; \alpha) - \beta(t; \alpha)^{-1} = 2\alpha$. -/
theorem fellerMu_sub_inv_fellerBeta (α : ℝ) {t : ℝ} (ht : 0 < t) :
    fellerMu α t - (fellerBeta α t)⁻¹ = 2 * α := by
  by_cases hα : α = 0
  · subst hα
    simp only [fellerMu_zero_left, fellerBeta_zero_left, inv_div, sub_self, mul_zero]
  · rw [fellerMu_of_ne_zero hα, fellerBeta_of_ne_zero hα, inv_div]
    have hne := exp_mul_sub_one_ne_zero hα ht
    field_simp [hne]

/-- For any drift $\alpha \in \mathbb{R}$ and $t \in \mathbb{R}$,
$\frac{d}{dt}\beta(t; \alpha) = \frac{1}{2} e^{\alpha t}$. -/
theorem hasDerivAt_fellerBeta (α t : ℝ) :
    HasDerivAt (fellerBeta α) (Real.exp (α * t) / 2) t := by
  by_cases hα : α = 0
  · subst hα
    have hfun : fellerBeta 0 = fun s ↦ s / 2 := by ext s; exact fellerBeta_zero_left s
    rw [hfun]
    simpa using (hasDerivAt_id t).div_const 2
  · have hfun : fellerBeta α = fun s ↦ (Real.exp (α * s) - 1) / (2 * α) := by
      ext s; exact fellerBeta_of_ne_zero hα s
    rw [hfun]
    have h1 : HasDerivAt (fun s ↦ α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have h2 : HasDerivAt (fun s ↦ Real.exp (α * s) - 1) (Real.exp (α * t) * α) t := by
      simpa using h1.exp.sub_const 1
    have h3 : HasDerivAt (fun s ↦ (Real.exp (α * s) - 1) / (2 * α))
        (Real.exp (α * t) * α / (2 * α)) t :=
      h2.div_const (2 * α)
    have hval : Real.exp (α * t) * α / (2 * α) = Real.exp (α * t) / 2 := by
      field_simp [hα]
    rwa [hval] at h3

/-- For any drift $\alpha \in \mathbb{R}$ and time $t > 0$,
$\frac{d}{dt}\bigl(\beta(t; \alpha)^{-1}\bigr) = -\frac{\mu(t; \alpha)}{2\beta(t; \alpha)}$. -/
theorem hasDerivAt_inv_fellerBeta (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (fellerBeta α s)⁻¹) (-(fellerMu α t / (2 * fellerBeta α t))) t := by
  have hbeta := hasDerivAt_fellerBeta α t
  have hne := fellerBeta_ne_zero α ht
  have hinv := hbeta.inv hne
  have hval : -(Real.exp (α * t) / 2) / fellerBeta α t ^ 2 =
      -(fellerMu α t / (2 * fellerBeta α t)) := by
    have hmb := fellerMu_mul_fellerBeta α ht
    rw [← hmb]
    field_simp [hne]
  rwa [hval] at hinv

/-- For any drift $\alpha \in \mathbb{R}$ and time $t > 0$,
$\frac{d}{dt}\mu(t; \alpha) = -\frac{\mu(t; \alpha)}{2\beta(t; \alpha)}$. -/
theorem hasDerivAt_fellerMu (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fellerMu α) (-(fellerMu α t / (2 * fellerBeta α t))) t := by
  have hinv := (hasDerivAt_inv_fellerBeta α ht).add_const (2 * α)
  have heq : (fun s ↦ (fellerBeta α s)⁻¹ + 2 * α) =ᶠ[𝓝 t] fellerMu α := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hsub := fellerMu_sub_inv_fellerBeta α hs
    linarith
  exact hinv.congr_of_eventuallyEq heq.symm

/-- For any drift $\alpha \in \mathbb{R}$ and times $0 < s < t$,
$(\beta(s; \alpha)^{-1} - \beta(t; \alpha)^{-1})(\beta(t - s; \alpha)^{-1} - \beta(t; \alpha)^{-1})
= \mu(t; \alpha) / \beta(t; \alpha)$. -/
theorem inv_fellerBeta_sub_mul_sub (α : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s < t) :
    ((fellerBeta α s)⁻¹ - (fellerBeta α t)⁻¹) *
      ((fellerBeta α (t - s))⁻¹ - (fellerBeta α t)⁻¹) =
      fellerMu α t / fellerBeta α t := by
  have ht : 0 < t := lt_trans hs hst
  have hts : 0 < t - s := sub_pos.mpr hst
  by_cases hα : α = 0
  · subst hα
    simp only [fellerBeta_zero_left, fellerMu_zero_left, inv_div]
    field_simp [hs.ne', ht.ne', hts.ne']
    ring
  · rw [fellerBeta_of_ne_zero hα, fellerBeta_of_ne_zero hα, fellerBeta_of_ne_zero hα,
      fellerMu_of_ne_zero hα]
    have h1 := exp_mul_sub_one_ne_zero hα hs
    have h2 := exp_mul_sub_one_ne_zero hα ht
    have h3 := exp_mul_sub_one_ne_zero hα hts
    have h4 := exp_mul_sub_exp_mul_ne_zero hα hst
    have hexp : Real.exp (α * (t - s)) * Real.exp (α * s) = Real.exp (α * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_s : Real.exp (α * s) ≠ 0 := (Real.exp_pos _).ne'
    have hrewrite : Real.exp (α * (t - s)) = Real.exp (α * t) / Real.exp (α * s) :=
      eq_div_of_mul_eq hexp_s hexp
    rw [hrewrite] at h3 ⊢
    field_simp [h1, h2, h3, h4, hexp_s, hα]
    ring

/-- Symmetry of $U(t, s; \alpha)$ in $s \leftrightarrow t - s$ for $0 < s < t$:
$U(t, s; \alpha) = U(t, t - s; \alpha)$. -/
theorem fellerU_symm (α : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s < t) :
    fellerU α t s = fellerU α t (t - s) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  rw [fellerU_def, fellerU_def, sub_sub_cancel]
  have h1 := fellerMu_sub_inv_fellerBeta α hs
  have h2 := fellerMu_sub_inv_fellerBeta α hts
  linarith

/-- For any drift $\alpha \in \mathbb{R}$ and times $0 < s < t$,
$\frac{\mu(s; \alpha)}{\beta(s; \alpha)\, U(t, s; \alpha)} = \beta(s; \alpha)^{-1} -
\beta(t; \alpha)^{-1}$. -/
theorem fellerMu_div_fellerBeta_mul_fellerU (α : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s < t) :
    fellerMu α s / fellerBeta α s / fellerU α t s =
      (fellerBeta α s)⁻¹ - (fellerBeta α t)⁻¹ := by
  have ht : 0 < t := lt_trans hs hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hU_ne := fellerU_ne_zero α hs hst
  rw [div_eq_iff hU_ne]
  by_cases hα : α = 0
  · subst hα
    simp only [fellerU_def, fellerMu_zero_left, fellerBeta_zero_left, inv_div]
    field_simp [hs.ne', ht.ne', hts.ne']
    ring
  · rw [fellerU_def, fellerMu_of_ne_zero hα, fellerBeta_of_ne_zero hα,
      fellerBeta_of_ne_zero hα, fellerBeta_of_ne_zero hα]
    have h1 := exp_mul_sub_one_ne_zero hα hs
    have h2 := exp_mul_sub_one_ne_zero hα ht
    have h3 := exp_mul_sub_one_ne_zero hα hts
    have h4 := exp_mul_sub_exp_mul_ne_zero hα hst
    have hexp : Real.exp (α * (t - s)) * Real.exp (α * s) = Real.exp (α * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_s : Real.exp (α * s) ≠ 0 := (Real.exp_pos _).ne'
    have hrewrite : Real.exp (α * (t - s)) = Real.exp (α * t) / Real.exp (α * s) :=
      eq_div_of_mul_eq hexp_s hexp
    rw [hrewrite] at h3 ⊢
    field_simp [h1, h2, h3, h4, hexp_s, hα]
    ring

/-- For any drift $\alpha \in \mathbb{R}$ and times $s, t > 0$,
$\beta(s; \alpha)^{-1} - \beta(t; \alpha)^{-1} = \mu(s; \alpha) - \mu(t; \alpha)$. -/
theorem inv_fellerBeta_sub_eq_fellerMu_sub (α : ℝ) {t s : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (fellerBeta α s)⁻¹ - (fellerBeta α t)⁻¹ = fellerMu α s - fellerMu α t := by
  have h1 := fellerMu_sub_inv_fellerBeta α hs
  have h2 := fellerMu_sub_inv_fellerBeta α ht
  linarith

/-- For any drift $\alpha \in \mathbb{R}$ and times $0 < s < t$,
$\frac{\mu(s; \alpha)}{\beta(s; \alpha)} U(t, s; \alpha)^{-2}
\frac{\mu(t - s; \alpha)}{\beta(t - s; \alpha)} = \frac{\mu(t; \alpha)}{\beta(t; \alpha)}$. -/
theorem fellerU_identity2 (α : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s < t) :
    (fellerMu α s / fellerBeta α s) * (fellerU α t s ^ 2)⁻¹ *
      (fellerMu α (t - s) / fellerBeta α (t - s)) =
      fellerMu α t / fellerBeta α t := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hts_lt : t - s < t := sub_lt_self t hs
  have h1 := fellerMu_div_fellerBeta_mul_fellerU α hs hst
  have h2 := fellerMu_div_fellerBeta_mul_fellerU α hts hts_lt
  rw [← fellerU_symm α hs hst] at h2
  have hprod := inv_fellerBeta_sub_mul_sub α hs hst
  rw [← h1, ← h2] at hprod
  rw [← hprod]
  have hU_ne := fellerU_ne_zero α hs hst
  field_simp [hU_ne]

/-- Reflection symmetry between supercritical and subcritical drifts: for any
$\alpha \in \mathbb{R}$ and $t > 0$, $\mu(t; \alpha)\,\beta(t; -\alpha) = 1$. -/
theorem fellerMu_mul_fellerBeta_neg (α : ℝ) {t : ℝ} (ht : 0 < t) :
    fellerMu α t * fellerBeta (-α) t = 1 := by
  by_cases hα : α = 0
  · subst hα
    simp only [neg_zero, fellerMu_zero_left, fellerBeta_zero_left]
    field_simp [ht.ne']
  · have hneg : -α ≠ 0 := neg_ne_zero.mpr hα
    rw [fellerMu_of_ne_zero hα, fellerBeta_of_ne_zero hneg]
    have hne := exp_mul_sub_one_ne_zero hα ht
    have hexp : Real.exp (-α * t) = (Real.exp (α * t))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    have hexp_ne : Real.exp (α * t) ≠ 0 := (Real.exp_pos _).ne'
    rw [hexp]
    field_simp [hne, hα, hexp_ne]
    ring

/-- For any $\alpha \in \mathbb{R}$ and $t > 0$,
$\beta(t; -\alpha) = \mu(t; \alpha)^{-1}$. -/
theorem fellerBeta_neg_eq_inv_fellerMu (α : ℝ) {t : ℝ} (ht : 0 < t) :
    fellerBeta (-α) t = (fellerMu α t)⁻¹ :=
  eq_inv_of_mul_eq_one_right (fellerMu_mul_fellerBeta_neg α ht)

private lemma fellerMu_neg_eq_inv_fellerBeta (α : ℝ) {t : ℝ} (ht : 0 < t) :
    fellerMu (-α) t = (fellerBeta α t)⁻¹ := by
  have h := fellerBeta_neg_eq_inv_fellerMu (-α) ht
  rw [neg_neg] at h
  rw [h, inv_inv]

/-- Sign invariance of the ratio $\mu / \beta$: for any $\alpha \in \mathbb{R}$ and $t > 0$,
$\mu(t; \alpha) / \beta(t; \alpha) = \mu(t; |\alpha|) / \beta(t; |\alpha|)$. -/
theorem fellerMu_div_fellerBeta_abs (α : ℝ) {t : ℝ} (ht : 0 < t) :
    fellerMu α t / fellerBeta α t = fellerMu |α| t / fellerBeta |α| t := by
  rcases le_total 0 α with hα | hα
  · rw [abs_of_nonneg hα]
  · rw [abs_of_nonpos hα, fellerMu_neg_eq_inv_fellerBeta α ht,
      fellerBeta_neg_eq_inv_fellerMu α ht, inv_div_inv]

/-- Sign invariance of $\beta(s; \alpha)^{-1} - \beta(t; \alpha)^{-1}$ for any
$\alpha \in \mathbb{R}$ and times $s, t > 0$. -/
theorem inv_fellerBeta_sub_abs (α : ℝ) {t s : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (fellerBeta α s)⁻¹ - (fellerBeta α t)⁻¹ =
      (fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹ := by
  rcases le_total 0 α with hα | hα
  · rw [abs_of_nonneg hα]
  · rw [abs_of_nonpos hα, fellerBeta_neg_eq_inv_fellerMu α hs,
      fellerBeta_neg_eq_inv_fellerMu α ht, inv_inv, inv_inv,
      inv_fellerBeta_sub_eq_fellerMu_sub α hs ht]

/-- Sign invariance of $U(t, s; \alpha)$: for any $\alpha \in \mathbb{R}$ and $0 < s < t$,
$U(t, s; \alpha) = U(t, s; |\alpha|)$. -/
theorem fellerU_abs (α : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s < t) :
    fellerU α t s = fellerU |α| t s := by
  have hts : 0 < t - s := sub_pos.mpr hst
  rcases le_total 0 α with hα | hα
  · rw [abs_of_nonneg hα]
  · rw [abs_of_nonpos hα, fellerU_def, fellerU_def,
      fellerBeta_neg_eq_inv_fellerMu α hts, fellerMu_neg_eq_inv_fellerBeta α hs, inv_inv,
      add_comm]
    have h1 := fellerMu_sub_inv_fellerBeta α hs
    have h2 := fellerMu_sub_inv_fellerBeta α hts
    linarith

/-- Hyperbolic-sine representation of $\mu(t; \alpha) / \beta(t; \alpha)$ for $\alpha \ne 0$ and
$t > 0$: $\mu(t; \alpha) / \beta(t; \alpha) = \alpha^2 / \sinh(\alpha t / 2)^2$. -/
theorem fellerMu_div_fellerBeta_eq_sinh {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    fellerMu α t / fellerBeta α t = α ^ 2 / (Real.sinh (α * t / 2)) ^ 2 := by
  rw [fellerMu_of_ne_zero hα, fellerBeta_of_ne_zero hα, Real.sinh_eq]
  have hne := exp_mul_sub_one_ne_zero hα ht
  have hexp_half : Real.exp (α * t / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hsq : Real.exp (α * t / 2) * Real.exp (α * t / 2) = Real.exp (α * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : Real.exp (-(α * t / 2)) = (Real.exp (α * t / 2))⁻¹ := Real.exp_neg _
  have hsinh_ne : (Real.exp (α * t / 2) - Real.exp (-(α * t / 2))) / 2 ≠ 0 := by
    rw [hneg]
    intro h
    have h0 : Real.exp (α * t / 2) - (Real.exp (α * t / 2))⁻¹ = 0 := by linarith
    have h1 : Real.exp (α * t / 2) * Real.exp (α * t / 2) = 1 := by
      field_simp [hexp_half] at h0
      linarith
    rw [hsq] at h1
    exact hne (sub_eq_zero.mpr h1)
  rw [hneg] at hsinh_ne ⊢
  rw [← hsq] at hne ⊢
  field_simp [hne, hexp_half, hα, hsinh_ne]

end Papers.arxiv_2504_19428
