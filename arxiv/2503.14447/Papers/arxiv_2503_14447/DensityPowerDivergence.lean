module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Density Power Divergence Kernel and Functional (`arXiv:2503.14447`, Section 2)

This module formalizes the pointwise density power divergence (DPD) kernel and the
measure-theoretic DPD functional from Section 2 (`\label{sec:2}`, lines 114–128) of
`TestWaldLL.tex`.

## Main declarations

* **Pointwise DPD kernel**:
  - `dpdKernel`, `dpdKernel_def`, `dpdKernel_zero`, `dpdKernel_ne_zero`, `dpdKernel_pos`,
    `dpdKernel_self`, `dpdKernel_one`.
  - `dpdKernel_nonneg_of_pos`, `dpdKernel_nonneg`: nonnegativity via Young's inequality
    (`Real.geom_mean_le_arith_mean2_weighted`) for $\tau > 0$ and logarithmic tangent bound at
    $\tau = 0$.
  - `dpdKernel_eq_zero_iff`, `dpdKernel_zero_eq_zero_iff`: equality characterization
    $k_\tau(u, v) = 0 \iff u = v$.
  - `tendsto_dpdKernel_zero`: right-hand limit $\tau \to 0^+$ to the KL kernel.
* **Density power divergence functional**:
  - `densityPowerDivergence`, `densityPowerDivergence_def`, `integrable_dpdKernel_of_integrable`.
  - `densityPowerDivergence_nonneg`, `densityPowerDivergence_eq_zero_iff`,
    `densityPowerDivergence_zero_nonneg`, `densityPowerDivergence_zero_eq_zero_iff`: divergence
    nonnegativity and a.e.-equality characterization.
  - `densityPowerDivergence_zero_eq_kl`, `densityPowerDivergence_one_eq_l2_sq`: reductions to
    Kullback–Leibler divergence ($\tau = 0$) and squared $L^2$ distance ($\tau = 1$).
  - `densityPowerDivergence_zero_ne_int_g_log_f`,
    `densityPowerDivergence_zero_pos_and_int_g_log_f_neg`: explicit discrete and Lebesgue
    counterexamples refuting the $\tau = 0$ display omitting $\log g$ and the minus sign.

## Source correspondence

From `TestWaldLL.tex` (Section 2, lines 114–128):
* Eq. `\label{W1.1411}`: `dpdKernel`, `densityPowerDivergence`, `densityPowerDivergence_nonneg`,
  `densityPowerDivergence_eq_zero_iff`, `tendsto_dpdKernel_zero`,
  `densityPowerDivergence_zero_eq_kl`, `densityPowerDivergence_one_eq_l2_sq`.

## Formalization Notes

* Unlabelled display on line 124 of `TestWaldLL.tex` (`arXiv:2503.14447v1`) writes
  $d_0(g, f) = \int g(x)\log f(x)\,dx$, omitting the $g(x)\log g(x)$ term and the minus sign from
  the Kullback–Leibler divergence $\int g(x)\log(g(x)/f(x))\,dx$; refuted by
  `densityPowerDivergence_zero_ne_int_g_log_f` and
  `densityPowerDivergence_zero_pos_and_int_g_log_f_neg`, and repaired in
  `densityPowerDivergence_zero_eq_kl`.
-/

public section

namespace Papers.arxiv_2503_14447

open Filter MeasureTheory Set
open scoped Topology

/-! ### Private analytic helpers -/

private lemma tendsto_rpow_sub_one_div_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τ : ℝ ↦ (a ^ τ - 1) / τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log a)) := by
  have hderiv : HasDerivAt (fun τ : ℝ ↦ a ^ τ) (Real.log a) 0 := by
    simpa [Real.rpow_zero, one_mul] using (Real.hasStrictDerivAt_const_rpow ha 0).hasDerivAt
  have hslope := hderiv.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ _
  simp [Real.rpow_zero, smul_eq_mul, div_eq_inv_mul]

private lemma tendsto_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τ : ℝ ↦ a ^ τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : ContinuousAt (fun τ : ℝ ↦ a ^ τ) 0 :=
    (Real.hasStrictDerivAt_const_rpow ha 0).hasDerivAt.continuousAt
  simpa [Real.rpow_zero] using hcont.continuousWithinAt.tendsto

/-! ### Pointwise DPD kernel -/

section Kernel

/-- Pointwise density power divergence (DPD) kernel `dpdKernel τ u v` with tuning parameter `τ`,
model density value `u`, and true density value `v`. At `τ = 0`, it equals the Kullback–Leibler
integrand `v * Real.log (v / u) - v + u`. -/
noncomputable def dpdKernel (τ u v : ℝ) : ℝ :=
  if τ = 0 then v * Real.log (v / u) - v + u
  else u ^ (1 + τ) - (1 + 1 / τ) * u ^ τ * v + (1 / τ) * v ^ (1 + τ)

/-- Definitional unfolding of `dpdKernel`. -/
theorem dpdKernel_def (τ u v : ℝ) :
    dpdKernel τ u v =
      if τ = 0 then v * Real.log (v / u) - v + u
      else u ^ (1 + τ) - (1 + 1 / τ) * u ^ τ * v + (1 / τ) * v ^ (1 + τ) := by
  rfl

/-- Evaluation of `dpdKernel` at `τ = 0`. -/
@[simp]
theorem dpdKernel_zero (u v : ℝ) :
    dpdKernel 0 u v = v * Real.log (v / u) - v + u := by
  simp [dpdKernel]

/-- Evaluation of `dpdKernel` when `τ ≠ 0`. -/
theorem dpdKernel_ne_zero {τ : ℝ} (hτ : τ ≠ 0) (u v : ℝ) :
    dpdKernel τ u v = u ^ (1 + τ) - (1 + 1 / τ) * u ^ τ * v + (1 / τ) * v ^ (1 + τ) := by
  simp [dpdKernel, hτ]

/-- Evaluation of `dpdKernel` when `0 < τ`. -/
@[simp]
theorem dpdKernel_pos {τ : ℝ} (hτ : 0 < τ) (u v : ℝ) :
    dpdKernel τ u v = u ^ (1 + τ) - (1 + 1 / τ) * u ^ τ * v + (1 / τ) * v ^ (1 + τ) :=
  dpdKernel_ne_zero hτ.ne' u v

/-- The pointwise DPD kernel vanishes on equal nonnegative inputs for any parameter `τ`. -/
theorem dpdKernel_self {τ u : ℝ} (hu : 0 ≤ u) : dpdKernel τ u u = 0 := by
  by_cases hτ : τ = 0
  · subst hτ
    by_cases hu0 : u = 0
    · simp [hu0]
    · simp [div_self hu0]
  · rw [dpdKernel_ne_zero hτ]
    by_cases h1 : 1 + τ = 0
    · have hτ1 : τ = -1 := by linarith
      subst hτ1
      rcases hu.eq_or_lt with rfl | _
      · simp
      · simp [Real.rpow_neg_one]
    · have h1' : τ + 1 ≠ 0 := fun h ↦ h1 (by linarith)
      have hmul : u ^ τ * u = u ^ (1 + τ) := by
        rw [← Real.rpow_add_one' hu h1', add_comm τ 1]
      rw [mul_assoc, hmul]
      ring

/-- At `τ = 1`, the pointwise DPD kernel reduces to `(u - v) ^ 2`. -/
theorem dpdKernel_one (u v : ℝ) : dpdKernel 1 u v = (u - v) ^ 2 := by
  rw [dpdKernel_pos one_pos]
  norm_num
  ring

private lemma dpdKernel_young_setup {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ (1 + τ)) ^ (τ / (1 + τ)) * (v ^ (1 + τ)) ^ (1 / (1 + τ)) = u ^ τ * v ∧
      (1 + 1 / τ) * ((τ / (1 + τ)) * u ^ (1 + τ) + (1 / (1 + τ)) * v ^ (1 + τ) -
        u ^ τ * v) = dpdKernel τ u v := by
  have h1τ : (0 : ℝ) < 1 + τ := by linarith
  have hp1 : (u ^ (1 + τ)) ^ (τ / (1 + τ)) = u ^ τ := by
    rw [← Real.rpow_mul hu, mul_div_cancel₀ _ h1τ.ne']
  have hp2 : (v ^ (1 + τ)) ^ (1 / (1 + τ)) = v := by
    rw [← Real.rpow_mul hv, mul_one_div_cancel h1τ.ne', Real.rpow_one]
  refine ⟨by rw [hp1, hp2], ?_⟩
  rw [dpdKernel_pos hτ]
  field_simp
  ring

/-- Nonnegativity of `dpdKernel τ u v` for `0 < τ` and `0 ≤ u, v`, proved via Young's
inequality. -/
theorem dpdKernel_nonneg_of_pos {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ dpdKernel τ u v := by
  have h1τ : (0 : ℝ) < 1 + τ := by linarith
  have hw₁ : 0 < τ / (1 + τ) := div_pos hτ h1τ
  have hw₂ : 0 < 1 / (1 + τ) := div_pos one_pos h1τ
  have hw : τ / (1 + τ) + 1 / (1 + τ) = 1 := by
    rw [← add_div, add_comm τ 1, div_self h1τ.ne']
  have hY := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
    (Real.rpow_nonneg hu (1 + τ)) (Real.rpow_nonneg hv (1 + τ)) hw
  obtain ⟨hlhs, hid⟩ := dpdKernel_young_setup hτ hu hv
  rw [hlhs] at hY
  rw [← hid]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hY)

/-- Nonnegativity of `dpdKernel τ u v` for `0 ≤ τ` and `0 < u, v`. -/
theorem dpdKernel_nonneg {τ u v : ℝ} (hτ : 0 ≤ τ) (hu : 0 < u) (hv : 0 < v) :
    0 ≤ dpdKernel τ u v := by
  rcases hτ.eq_or_lt with rfl | hpos
  · rw [dpdKernel_zero]
    have hlog := Real.self_sub_one_le_mul_log (div_nonneg hv.le hu.le)
    have hmul := mul_le_mul_of_nonneg_left hlog hu.le
    have hdiv : u * (v / u - 1) = v - u := by field_simp
    have hdiv2 : u * (v / u * Real.log (v / u)) = v * Real.log (v / u) := by field_simp
    rw [hdiv, hdiv2] at hmul
    linarith
  · exact dpdKernel_nonneg_of_pos hpos hu.le hv.le

/-- For `0 < τ` and `0 ≤ u, v`, the DPD kernel vanishes if and only if `u = v`. -/
theorem dpdKernel_eq_zero_iff {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    dpdKernel τ u v = 0 ↔ u = v := by
  have h1τ : (0 : ℝ) < 1 + τ := by linarith
  have hw₁ : 0 < τ / (1 + τ) := div_pos hτ h1τ
  have hw₂ : 0 < 1 / (1 + τ) := div_pos one_pos h1τ
  have hw : τ / (1 + τ) + 1 / (1 + τ) = 1 := by
    rw [← add_div, add_comm τ 1, div_self h1τ.ne']
  obtain ⟨hlhs, hid⟩ := dpdKernel_young_setup hτ hu hv
  have hc : (1 + 1 / τ) ≠ 0 := by positivity
  rw [← hid, mul_eq_zero, or_iff_right hc, sub_eq_zero, eq_comm, ← hlhs]
  rw [Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw₁ hw₂
    (Real.rpow_nonneg hu (1 + τ)) (Real.rpow_nonneg hv (1 + τ)) hw]
  constructor
  · intro hpow
    exact le_antisymm
      ((Real.rpow_le_rpow_iff hu hv h1τ).mp hpow.le)
      ((Real.rpow_le_rpow_iff hv hu h1τ).mp hpow.ge)
  · rintro rfl
    rfl

/-- At `τ = 0` and for `0 < u, v`, the DPD kernel vanishes if and only if `u = v`. -/
theorem dpdKernel_zero_eq_zero_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    dpdKernel 0 u v = 0 ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    have hdiv_ne : v / u ≠ 1 := by
      intro hdiv
      exact hne ((div_eq_one_iff_eq hu.ne').mp hdiv).symm
    have hlt := Real.self_sub_one_lt_mul_log (div_nonneg hv.le hu.le) hdiv_ne
    have hmul := mul_lt_mul_of_pos_left hlt hu
    have h1 : u * (v / u - 1) = v - u := by field_simp
    have h2 : u * (v / u * Real.log (v / u)) = v * Real.log (v / u) := by field_simp
    rw [h1, h2] at hmul
    rw [dpdKernel_zero] at h
    linarith
  · rintro rfl
    exact dpdKernel_self hu.le

/-- Right-hand limit of `dpdKernel τ u v` as `τ → 0⁺` equals `dpdKernel 0 u v`. -/
theorem tendsto_dpdKernel_zero {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun τ ↦ dpdKernel τ u v) (nhdsWithin 0 (Set.Ioi 0)) (nhds (dpdKernel 0 u v)) := by
  have hlim : Tendsto
      (fun τ : ℝ ↦ u ^ τ * (u - v) + v * ((v ^ τ - 1) / τ - (u ^ τ - 1) / τ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 * (u - v) + v * (Real.log v - Real.log u))) :=
    ((tendsto_rpow_nhdsGT_zero hu).mul tendsto_const_nhds).add
      (tendsto_const_nhds.mul
        ((tendsto_rpow_sub_one_div_zero hv).sub (tendsto_rpow_sub_one_div_zero hu)))
  have hval : 1 * (u - v) + v * (Real.log v - Real.log u) = dpdKernel 0 u v := by
    rw [dpdKernel_zero, Real.log_div hv.ne' hu.ne']
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  rw [dpdKernel_pos hτ, Real.rpow_add hu, Real.rpow_add hv, Real.rpow_one, Real.rpow_one]
  field_simp
  ring

end Kernel

/-! ### Density power divergence functional -/

section Functional

/-- Density power divergence between a true density `g` and a model density `f` with respect to a
dominating measure `μ` and tuning parameter `τ`. -/
noncomputable def densityPowerDivergence {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (τ : ℝ) (g f : α → ℝ) : ℝ :=
  ∫ x, dpdKernel τ (f x) (g x) ∂μ

/-- Definitional unfolding of `densityPowerDivergence`. -/
theorem densityPowerDivergence_def {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (τ : ℝ) (g f : α → ℝ) :
    densityPowerDivergence μ τ g f = ∫ x, dpdKernel τ (f x) (g x) ∂μ := by
  rfl

/-- Integrability of `fun x ↦ dpdKernel τ (f x) (g x)` when `τ ≠ 0` and each constituent term is
integrable. -/
theorem integrable_dpdKernel_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {τ : ℝ} (hτ : τ ≠ 0) {g f : α → ℝ}
    (hf1 : Integrable (fun x ↦ f x ^ (1 + τ)) μ)
    (hfg : Integrable (fun x ↦ f x ^ τ * g x) μ)
    (hg1 : Integrable (fun x ↦ g x ^ (1 + τ)) μ) :
    Integrable (fun x ↦ dpdKernel τ (f x) (g x)) μ := by
  have heq : (fun x ↦ dpdKernel τ (f x) (g x)) =
      (fun x ↦ (f x ^ (1 + τ) - (1 + 1 / τ) * (f x ^ τ * g x)) + (1 / τ) * g x ^ (1 + τ)) := by
    ext x
    rw [dpdKernel_ne_zero hτ]
    ring
  rw [heq]
  exact (hf1.sub (hfg.const_mul (1 + 1 / τ))).add (hg1.const_mul (1 / τ))

/-- Nonnegativity of `densityPowerDivergence` for `0 < τ` and a.e. nonnegative integrable
functions. -/
theorem densityPowerDivergence_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} {τ : ℝ}
    {g f : α → ℝ} (hτ : 0 < τ) (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hint : Integrable (fun x ↦ dpdKernel τ (f x) (g x)) μ) :
    0 ≤ densityPowerDivergence μ τ g f := by
  rw [densityPowerDivergence_def]
  conv_lhs => rw [← integral_zero (α := α) (G := ℝ) (μ := μ)]
  refine integral_mono_ae (integrable_zero α ℝ μ) hint ?_
  filter_upwards [hf, hg] with x hfx hgx
  exact dpdKernel_nonneg_of_pos hτ hfx hgx

/-- For `0 < τ` and a.e. nonnegative densities with integrable DPD kernel, the divergence vanishes
if and only if `f =ᵐ[μ] g`. -/
theorem densityPowerDivergence_eq_zero_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {τ : ℝ} {g f : α → ℝ} (hτ : 0 < τ) (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hint : Integrable (fun x ↦ dpdKernel τ (f x) (g x)) μ) :
    densityPowerDivergence μ τ g f = 0 ↔ f =ᵐ[μ] g := by
  rw [densityPowerDivergence_def, integral_eq_zero_iff_of_nonneg_ae ?_ hint]
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [h, hf, hg] with x hkx hfx hgx
      exact (dpdKernel_eq_zero_iff hτ hfx hgx).mp hkx
    · filter_upwards [h, hf, hg] with x hfgx hfx hgx
      exact (dpdKernel_eq_zero_iff hτ hfx hgx).mpr hfgx
  · filter_upwards [hf, hg] with x hfx hgx
    exact dpdKernel_nonneg_of_pos hτ hfx hgx

/-- Nonnegativity of `densityPowerDivergence` at `τ = 0` for a.e. positive functions with
integrable kernel. -/
theorem densityPowerDivergence_zero_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g f : α → ℝ} (hg : ∀ᵐ x ∂μ, 0 < g x) (hf : ∀ᵐ x ∂μ, 0 < f x)
    (hint : Integrable (fun x ↦ dpdKernel 0 (f x) (g x)) μ) :
    0 ≤ densityPowerDivergence μ 0 g f := by
  rw [densityPowerDivergence_def]
  conv_lhs => rw [← integral_zero (α := α) (G := ℝ) (μ := μ)]
  refine integral_mono_ae (integrable_zero α ℝ μ) hint ?_
  filter_upwards [hf, hg] with x hfx hgx
  exact dpdKernel_nonneg le_rfl hfx hgx

/-- At `τ = 0` and for a.e. positive densities with integrable DPD kernel, the divergence vanishes
if and only if `f =ᵐ[μ] g`. -/
theorem densityPowerDivergence_zero_eq_zero_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g f : α → ℝ} (hg : ∀ᵐ x ∂μ, 0 < g x) (hf : ∀ᵐ x ∂μ, 0 < f x)
    (hint : Integrable (fun x ↦ dpdKernel 0 (f x) (g x)) μ) :
    densityPowerDivergence μ 0 g f = 0 ↔ f =ᵐ[μ] g := by
  rw [densityPowerDivergence_def, integral_eq_zero_iff_of_nonneg_ae ?_ hint]
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [h, hf, hg] with x hkx hfx hgx
      exact (dpdKernel_zero_eq_zero_iff hfx hgx).mp hkx
    · filter_upwards [h, hf, hg] with x hfgx hfx hgx
      exact (dpdKernel_zero_eq_zero_iff hfx hgx).mpr hfgx
  · filter_upwards [hf, hg] with x hfx hgx
    exact dpdKernel_nonneg le_rfl hfx hgx

/-- When `g` and `f` both integrate to `1`, `densityPowerDivergence μ 0 g f` coincides with the
Kullback–Leibler divergence `∫ x, g x * Real.log (g x / f x) ∂μ`. -/
theorem densityPowerDivergence_zero_eq_kl {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g f : α → ℝ} (hg : ∫ x, g x ∂μ = 1) (hf : ∫ x, f x ∂μ = 1) :
    densityPowerDivergence μ 0 g f = ∫ x, g x * Real.log (g x / f x) ∂μ := by
  have hg_int : Integrable g μ := integrable_of_integral_eq_one hg
  have hf_int : Integrable f μ := integrable_of_integral_eq_one hf
  simp only [densityPowerDivergence_def, dpdKernel_zero]
  by_cases hkl : Integrable (fun x ↦ g x * Real.log (g x / f x)) μ
  · have hsub_int : Integrable (fun x ↦ g x * Real.log (g x / f x) - g x) μ := hkl.sub hg_int
    rw [integral_add hsub_int hf_int, integral_sub hkl hg_int, hg, hf]
    ring
  · have hnot : ¬Integrable (fun x ↦ g x * Real.log (g x / f x) - g x + f x) μ := by
      intro hint
      apply hkl
      have hrec : Integrable (fun x ↦ (g x * Real.log (g x / f x) - g x + f x) + g x - f x) μ :=
        (hint.add hg_int).sub hf_int
      refine hrec.congr (ae_of_all μ fun x ↦ ?_)
      ring
    rw [integral_undef hnot, integral_undef hkl]

/-- At `τ = 1`, `densityPowerDivergence` equals the squared $L^2(\mu)$ distance between `f` and
`g`. -/
theorem densityPowerDivergence_one_eq_l2_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g f : α → ℝ) :
    densityPowerDivergence μ 1 g f = ∫ x, (f x - g x) ^ 2 ∂μ := by
  simp_rw [densityPowerDivergence_def, dpdKernel_one]

/-- Counterexample refuting `d₀(g, f) = ∫ g log f`: on `Bool` with counting measure and positive
probability density `g = f = (1/3, 2/3)`, `densityPowerDivergence μ 0 g f = 0`, whereas
`∫ x, g x * Real.log (f x) ∂μ < 0` (and hence is nonzero). -/
theorem densityPowerDivergence_zero_ne_int_g_log_f :
    ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α) (g f : α → ℝ),
      (∀ x, 0 < g x) ∧ (∀ x, 0 < f x) ∧ (∫ x, g x ∂μ = 1) ∧ (∫ x, f x ∂μ = 1) ∧
        densityPowerDivergence μ 0 g f = 0 ∧
        ∫ x, g x * Real.log (f x) ∂μ ≠ 0 ∧
        densityPowerDivergence μ 0 g f ≠ ∫ x, g x * Real.log (f x) ∂μ := by
  let μ : Measure Bool := Measure.count
  let g : Bool → ℝ := fun b ↦ if b then 1 / 3 else 2 / 3
  have hdpd0 : densityPowerDivergence μ 0 g g = 0 := by
    simp only [densityPowerDivergence_def, dpdKernel_zero, μ, integral_count, Fintype.sum_bool, g]
    norm_num
  have hneg : ∫ x, g x * Real.log (g x) ∂μ < 0 := by
    simp only [μ, integral_count, Fintype.sum_bool, g]
    have h1 : Real.log (1 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have h2 : Real.log (2 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    norm_num
    nlinarith
  refine ⟨Bool, inferInstance, μ, g, g, ?_, ?_, ?_, ?_, hdpd0, hneg.ne, ?_⟩
  · intro b
    cases b <;> norm_num [g]
  · intro b
    cases b <;> norm_num [g]
  · simp only [μ, integral_count, Fintype.sum_bool, g]
    norm_num
  · simp only [μ, integral_count, Fintype.sum_bool, g]
    norm_num
  · rw [hdpd0]
    exact hneg.ne.symm

private lemma integral_ite_lt_half_Ioo_zero_one (c₁ c₂ : ℝ) :
    ∫ x : ℝ, (if x < (1 / 2 : ℝ) then c₁ else c₂) ∂(volume.restrict (Ioo (0 : ℝ) 1)) =
      (1 / 2 : ℝ) * c₁ + (1 / 2) * c₂ := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let h : ℝ → ℝ := fun x ↦ if x < (1 / 2 : ℝ) then c₁ else c₂
  have hm : MeasurableSet (Iio (1 / 2 : ℝ)) := measurableSet_Iio
  have hmeas : Measurable h := measurable_const.ite hm measurable_const
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hint : Integrable h μ := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max |c₁| |c₂|) ?_
    refine ae_of_all μ fun x ↦ ?_
    dsimp [h]
    split_ifs <;> simp
  have hsplit : ∫ x, h x ∂μ = (∫ x in Iio (1 / 2 : ℝ), h x ∂μ) +
      (∫ x in (Iio (1 / 2 : ℝ))ᶜ, h x ∂μ) :=
    (integral_add_compl hm hint).symm
  have hleft : ∫ x in Iio (1 / 2 : ℝ), h x ∂μ = (1 / 2 : ℝ) * c₁ := by
    have hcongr : ∫ x in Iio (1 / 2 : ℝ), h x ∂μ = ∫ _ in Iio (1 / 2 : ℝ), c₁ ∂μ :=
      setIntegral_congr_fun hm fun x hx ↦ by
        dsimp [h]
        split_ifs
        · rfl
        · exfalso
          linarith [mem_Iio.mp hx]
    rw [hcongr, setIntegral_const, smul_eq_mul]
    have hinter : Iio (1 / 2 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1 / 2) := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨hx1, hx2, _⟩ ↦ ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1, by linarith⟩⟩
    have hreal : μ.real (Iio (1 / 2 : ℝ)) = 1 / 2 := by
      rw [measureReal_def, Measure.restrict_apply hm, hinter, Real.volume_Ioo]
      norm_num
    rw [hreal]
  have hright : ∫ x in (Iio (1 / 2 : ℝ))ᶜ, h x ∂μ = (1 / 2 : ℝ) * c₂ := by
    have hcongr : ∫ x in (Iio (1 / 2 : ℝ))ᶜ, h x ∂μ = ∫ _ in (Iio (1 / 2 : ℝ))ᶜ, c₂ ∂μ :=
      setIntegral_congr_fun hm.compl fun x hx ↦ by
        dsimp [h]
        split_ifs with hlt
        · exfalso
          exact absurd (mem_Iio.mpr hlt) hx
        · rfl
    rw [hcongr, setIntegral_const, smul_eq_mul]
    have hinter : (Iio (1 / 2 : ℝ))ᶜ ∩ Ioo (0 : ℝ) 1 = Ico (1 / 2 : ℝ) 1 := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_Iio, not_lt, mem_Ioo, mem_Ico]
      exact ⟨fun ⟨hx1, _, hx3⟩ ↦ ⟨hx1, hx3⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1, by linarith, hx2⟩⟩
    have hreal : μ.real (Iio (1 / 2 : ℝ))ᶜ = 1 / 2 := by
      rw [measureReal_def, Measure.restrict_apply hm.compl, hinter, Real.volume_Ico]
      norm_num
    rw [hreal]
  change ∫ x, h x ∂μ = (1 / 2 : ℝ) * c₁ + (1 / 2) * c₂
  rw [hsplit, hleft, hright]

/-- Counterexample with distinct Lebesgue densities on `(0, 1)`: with
`μ = volume.restrict (Ioo 0 1)`, `g = 1`, and `f(x) = 1/2` on `(0, 1/2)` and `3/2` on `[1/2, 1)`,
we have `0 < densityPowerDivergence μ 0 g f` while `∫ x, g x * Real.log (f x) ∂μ < 0`. -/
theorem densityPowerDivergence_zero_pos_and_int_g_log_f_neg :
    let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let g : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 1 / 2 else 3 / 2
    (∀ x, 0 < g x) ∧ (∀ x, 0 < f x) ∧ (∫ x, g x ∂μ = 1) ∧ (∫ x, f x ∂μ = 1) ∧
      0 < densityPowerDivergence μ 0 g f ∧
      ∫ x, g x * Real.log (f x) ∂μ < 0 ∧
      densityPowerDivergence μ 0 g f ≠ ∫ x, g x * Real.log (f x) ∂μ := by
  intro μ g f
  have hg_int : ∫ x, g x ∂μ = 1 := by
    have h1 := integral_ite_lt_half_Ioo_zero_one 1 1
    have h2 : g = fun x : ℝ ↦ if x < (1 / 2 : ℝ) then (1 : ℝ) else 1 := by ext; simp [g]
    rw [h2, h1]
    norm_num
  have hf_int : ∫ x, f x ∂μ = 1 := by
    have h1 := integral_ite_lt_half_Ioo_zero_one (1 / 2) (3 / 2)
    change ∫ x, (if x < (1 / 2 : ℝ) then 1 / 2 else 3 / 2) ∂μ = 1
    rw [h1]
    norm_num
  have hlogf_eq : (fun x ↦ g x * Real.log (f x)) =
      fun x ↦ if x < (1 / 2 : ℝ) then Real.log (1 / 2) else Real.log (3 / 2) := by
    ext x
    dsimp [g, f]
    split_ifs <;> simp
  have hint_logf : ∫ x, g x * Real.log (f x) ∂μ =
      (1 / 2 : ℝ) * Real.log (1 / 2) + (1 / 2) * Real.log (3 / 2) := by
    rw [hlogf_eq]
    exact integral_ite_lt_half_Ioo_zero_one _ _
  have hneg : ∫ x, g x * Real.log (f x) ∂μ < 0 := by
    rw [hint_logf]
    have hsum : (1 / 2 : ℝ) * Real.log (1 / 2) + (1 / 2) * Real.log (3 / 2) =
        (1 / 2 : ℝ) * Real.log (3 / 4) := by
      rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hsum]
    have hlog34 : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  have hdpd_eq : densityPowerDivergence μ 0 g f =
      (1 / 2 : ℝ) * dpdKernel 0 (1 / 2) 1 + (1 / 2) * dpdKernel 0 (3 / 2) 1 := by
    have hker : (fun x ↦ dpdKernel 0 (f x) (g x)) =
        fun x ↦ if x < (1 / 2 : ℝ) then dpdKernel 0 (1 / 2) 1 else dpdKernel 0 (3 / 2) 1 := by
      ext x
      dsimp [g, f]
      split_ifs <;> rfl
    rw [densityPowerDivergence_def, hker]
    exact integral_ite_lt_half_Ioo_zero_one _ _
  have hdpd_pos : 0 < densityPowerDivergence μ 0 g f := by
    rw [hdpd_eq]
    have h1 : 0 < dpdKernel 0 (1 / 2 : ℝ) 1 := by
      have hne : dpdKernel 0 (1 / 2 : ℝ) 1 ≠ 0 := by
        rw [ne_eq, dpdKernel_zero_eq_zero_iff (by norm_num) one_pos]
        norm_num
      exact lt_of_le_of_ne (dpdKernel_nonneg le_rfl (by norm_num) one_pos) hne.symm
    have h2 : 0 ≤ dpdKernel 0 (3 / 2 : ℝ) 1 := dpdKernel_nonneg le_rfl (by norm_num) one_pos
    linarith
  refine ⟨fun _ ↦ one_pos, fun x ↦ by dsimp [f]; split_ifs <;> norm_num,
    hg_int, hf_int, hdpd_pos, hneg, ne_of_gt (hneg.trans hdpd_pos)⟩

end Functional

end Papers.arxiv_2503_14447
