module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giulia Bertaglia, Elisa Iacomini, and
Alex Viguerie, "Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic
Population Reconstructions", arXiv:2507.20179 (v1), https://arxiv.org/abs/2507.20179v1.
Original paper copyright (c) 2025 Giulia Bertaglia, Elisa Iacomini, and Alex Viguerie,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import TauCeti.Probability.Distributions.Weibull.Basic

import TauCeti.Probability.Distributions.Weibull.Hazard

/-!
# Convolutional Back-Calculation of Alzheimer's Incidence from Mortality

This module formalizes the continuous and discretized convolutional forward model relating
age- and time-specific disease incidence to age-binned mortality counts in Giulia Bertaglia,
Elisa Iacomini, and Alex Viguerie, *Ensemble-Based Estimation of Alzheimer's Disease Incidence
from Dynamic Population Reconstructions* (`arXiv:2507.20179v1`).

Starting from the Weibull onset-to-death delay density $\gamma(\tau)$ and its post-onset mortality
hazard (strictly increasing on $(0, \infty)$ precisely when $k > 1$), we formalize the continuous
incidence density $u(a, t)\,\lambda(a, t)$, stratum-level aggregated incidence, the cohort
convolution $d(a, t)$ mapping past incidence to deaths, age-binned death counts $d_{kj}$, the
piecewise-constant incidence basis $\phi_{rs}$ on a rectangular age-time mesh, and the discretized
forward operator $A \boldsymbol{\lambda} = \mathbf{d}$.

## Main declarations

* `Papers.arxiv_2507_20179.onsetToDeathDensity`, `Papers.arxiv_2507_20179.onsetToDeathHazard`,
  `Papers.arxiv_2507_20179.strictMonoOn_onsetToDeathHazard_of_one_lt`,
  `Papers.arxiv_2507_20179.strictMonoOn_onsetToDeathHazard_iff`: Weibull onset-to-death density
  and post-onset mortality hazard rate.
* `Papers.arxiv_2507_20179.incidenceDensity`, `Papers.arxiv_2507_20179.aggregatedIncidence`,
  `Papers.arxiv_2507_20179.alzDeathDensity`, `Papers.arxiv_2507_20179.aggregatedDeaths`:
  continuous incidence density $u(a,t)\,\lambda(a,t)$, stratum-aggregated incidence, cohort
  convolutional death density $d(a,t)$, and age-binned mortality counts $d_{kj}$.
* `Papers.arxiv_2507_20179.incidenceBasis`, `Papers.arxiv_2507_20179.piecewiseConstIncidence`,
  `Papers.arxiv_2507_20179.backcalcMatrix`,
  `Papers.arxiv_2507_20179.aggregatedDeaths_piecewiseConstIncidence_eq_mulVec_of_integrable`,
  `Papers.arxiv_2507_20179.aggregatedDeaths_piecewiseConstIncidence_onsetToDeathDensity_eq_mulVec`
  : piecewise-constant basis expansion, rectangular forward operator $A$, and exact linear-system
  equivalence $A \boldsymbol{\lambda} = \mathbf{d}$.

## Source correspondence

* `templateArxiv.tex` (`arXiv:2507.20179v1`), `\label{gammaDist}`:
  Weibull onset-to-death probability density $\gamma(\tau)$ and increasing post-onset mortality
  hazard for shape $k > 1$.
* `templateArxiv.tex`, `\label{sec:results}` (age-specific new cases $u(a, t) \cdot \lambda(a, t)$)
  and `\label{sec:incidence}`, `\label{discreteA}`: continuous incidence
  density, stratum-aggregated incidence, convolutional Alzheimer's mortality density $d(a, t)$,
  and discrete age-binned death counts $d_{kj}$.
* `templateArxiv.tex`, `\label{linearSys}`:
  piecewise-constant incidence basis $\phi_{rs}$, rectangular forward matrix $A$, and exact
  equivalence with $A \boldsymbol{\lambda} = \mathbf{d}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_20179

noncomputable section

open MeasureTheory
open scoped Matrix

/-! ### Weibull Onset-to-Death Density and Post-Onset Mortality Hazard -/

/-- The probability density function $\gamma(\tau)$ of elapsed time $\tau$ from disease onset to
death, modeled as a Weibull density with shape parameter `k` and scale parameter `ϑ`. -/
def onsetToDeathDensity (k ϑ τ : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal k ϑ τ

/-- Defining equation for `onsetToDeathDensity` in terms of `TauCeti.Probability.weibullPDFReal`. -/
theorem onsetToDeathDensity_def (k ϑ τ : ℝ) :
    onsetToDeathDensity k ϑ τ = TauCeti.Probability.weibullPDFReal k ϑ τ :=
  rfl

/-- Closed-form expression for the Weibull onset-to-death density at positive shape, scale, and
elapsed time since onset. -/
@[simp, grind =]
theorem onsetToDeathDensity_of_pos {k ϑ τ : ℝ} (hk : 0 < k) (hϑ : 0 < ϑ) (hτ : 0 < τ) :
    onsetToDeathDensity k ϑ τ =
      (k / ϑ) * (τ / ϑ) ^ (k - 1) * Real.exp (-(τ / ϑ) ^ k) := by
  rw [onsetToDeathDensity_def, TauCeti.Probability.weibullPDFReal_of_pos hk hϑ hτ]

/-- The onset-to-death density vanishes for nonpositive elapsed times $\tau \le 0$. -/
@[simp]
theorem onsetToDeathDensity_of_nonpos {k ϑ τ : ℝ} (hτ : τ ≤ 0) :
    onsetToDeathDensity k ϑ τ = 0 := by
  rw [onsetToDeathDensity_def, TauCeti.Probability.weibullPDFReal_of_nonpos hτ]

/-- The onset-to-death density vanishes when the shape parameter is nonpositive. -/
@[simp]
theorem onsetToDeathDensity_of_shape_nonpos {k ϑ τ : ℝ} (hk : k ≤ 0) :
    onsetToDeathDensity k ϑ τ = 0 := by
  rw [onsetToDeathDensity_def, TauCeti.Probability.weibullPDFReal_of_shape_nonpos hk]

/-- The onset-to-death density vanishes when the scale parameter is nonpositive. -/
@[simp]
theorem onsetToDeathDensity_of_scale_nonpos {k ϑ τ : ℝ} (hϑ : ϑ ≤ 0) :
    onsetToDeathDensity k ϑ τ = 0 := by
  rw [onsetToDeathDensity_def, TauCeti.Probability.weibullPDFReal_of_scale_nonpos hϑ]

/-- The onset-to-death density is everywhere nonnegative. -/
theorem onsetToDeathDensity_nonneg (k ϑ τ : ℝ) : 0 ≤ onsetToDeathDensity k ϑ τ := by
  rw [onsetToDeathDensity_def]
  exact TauCeti.Probability.weibullPDFReal_nonneg k ϑ τ

/-- For positive shape and scale parameters, the onset-to-death density is strictly positive
precisely on the positive half-line $\tau > 0$. -/
theorem onsetToDeathDensity_pos_iff {k ϑ τ : ℝ} (hk : 0 < k) (hϑ : 0 < ϑ) :
    0 < onsetToDeathDensity k ϑ τ ↔ 0 < τ := by
  rw [onsetToDeathDensity_def]
  exact TauCeti.Probability.weibullPDFReal_pos_iff hk hϑ

/-- Measurability of the onset-to-death density in the elapsed time parameter. -/
@[fun_prop]
theorem measurable_onsetToDeathDensity (k ϑ : ℝ) :
    Measurable (onsetToDeathDensity k ϑ) := by
  rw [funext (onsetToDeathDensity_def k ϑ)]
  exact TauCeti.Probability.measurable_weibullPDFReal k ϑ

/-- Lebesgue integrability of the onset-to-death density over $\mathbb{R}$ for all parameters. -/
theorem integrable_onsetToDeathDensity (k ϑ : ℝ) :
    Integrable (onsetToDeathDensity k ϑ) := by
  rw [funext (onsetToDeathDensity_def k ϑ)]
  exact TauCeti.Probability.integrable_weibullPDFReal k ϑ

/-- For positive shape and scale parameters, the onset-to-death density integrates to one over
$\mathbb{R}$. -/
theorem integral_onsetToDeathDensity_eq_one {k ϑ : ℝ} (hk : 0 < k) (hϑ : 0 < ϑ) :
    ∫ τ, onsetToDeathDensity k ϑ τ = 1 := by
  simp_rw [onsetToDeathDensity_def]
  exact TauCeti.Probability.integral_weibullPDFReal hk hϑ

/-- For positive shape and scale parameters, the onset-to-death density integrates to one over
the positive half-line $(0, \infty)$. -/
theorem setIntegral_onsetToDeathDensity_Ioi_eq_one {k ϑ : ℝ} (hk : 0 < k) (hϑ : 0 < ϑ) :
    ∫ τ in Set.Ioi 0, onsetToDeathDensity k ϑ τ = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦
    onsetToDeathDensity_of_nonpos (not_lt.mp hτ)]
  exact integral_onsetToDeathDensity_eq_one hk hϑ

/-- The post-onset mortality hazard rate at elapsed time $\tau$ since disease onset, defined as the
ratio of the Weibull onset-to-death density to its survival function. -/
def onsetToDeathHazard (k ϑ τ : ℝ) : ℝ :=
  onsetToDeathDensity k ϑ τ /
    (1 - ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure k ϑ) τ)

/-- Defining equation for `onsetToDeathHazard` as density divided by survival. -/
theorem onsetToDeathHazard_def (k ϑ τ : ℝ) :
    onsetToDeathHazard k ϑ τ =
      onsetToDeathDensity k ϑ τ /
        (1 - ProbabilityTheory.cdf (TauCeti.Probability.weibullMeasure k ϑ) τ) :=
  rfl

/-- Power-law formula $(k / \vartheta) (\tau / \vartheta)^{k - 1}$ for the post-onset mortality
hazard at positive shape, scale, and elapsed time. -/
@[simp, grind =]
theorem onsetToDeathHazard_of_pos {k ϑ τ : ℝ} (hk : 0 < k) (hϑ : 0 < ϑ) (hτ : 0 < τ) :
    onsetToDeathHazard k ϑ τ = (k / ϑ) * (τ / ϑ) ^ (k - 1) := by
  rw [onsetToDeathHazard_def, onsetToDeathDensity_def]
  exact TauCeti.Probability.weibullPDFReal_div_one_sub_cdf hk hϑ hτ

/-- The post-onset mortality hazard vanishes on the nonpositive half-line $\tau \le 0$. -/
@[simp]
theorem onsetToDeathHazard_of_nonpos {k ϑ τ : ℝ} (hτ : τ ≤ 0) :
    onsetToDeathHazard k ϑ τ = 0 := by
  rw [onsetToDeathHazard_def, onsetToDeathDensity_of_nonpos hτ, zero_div]

/-- At positive shape, scale, and elapsed time, the post-onset mortality hazard is strictly
positive. -/
theorem onsetToDeathHazard_pos_of_pos {k ϑ τ : ℝ} (hk : 0 < k) (hϑ : 0 < ϑ) (hτ : 0 < τ) :
    0 < onsetToDeathHazard k ϑ τ := by
  rw [onsetToDeathHazard_of_pos hk hϑ hτ]
  positivity

/-- When the Weibull shape parameter satisfies $k > 1$ and the scale satisfies $\vartheta > 0$,
the post-onset mortality hazard is strictly increasing on $(0, \infty)$, capturing increasing
mortality risk with time elapsed since onset. -/
theorem strictMonoOn_onsetToDeathHazard_of_one_lt {k ϑ : ℝ} (hk : 1 < k) (hϑ : 0 < ϑ) :
    StrictMonoOn (onsetToDeathHazard k ϑ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rw [onsetToDeathHazard_of_pos hk₀ hϑ hx', onsetToDeathHazard_of_pos hk₀ hϑ hy']
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (div_nonneg hx'.le hϑ.le) (div_lt_div_of_pos_right hxy hϑ)
      (sub_pos.mpr hk))
    (div_pos hk₀ hϑ)

/-- At unit shape $k = 1$ and positive scale $\vartheta > 0$, the post-onset mortality hazard
is constant and equal to $1 / \vartheta$ for every $\tau > 0$. -/
theorem onsetToDeathHazard_one_of_pos {ϑ τ : ℝ} (hϑ : 0 < ϑ) (hτ : 0 < τ) :
    onsetToDeathHazard 1 ϑ τ = 1 / ϑ := by
  rw [onsetToDeathHazard_of_pos zero_lt_one hϑ hτ, sub_self, Real.rpow_zero, mul_one]

/-- At unit shape $k = 1$ and positive scale $\vartheta > 0$, the post-onset mortality hazard
coincides with the constant rate $1 / \vartheta$ throughout $(0, \infty)$. -/
theorem eqOn_onsetToDeathHazard_one {ϑ : ℝ} (hϑ : 0 < ϑ) :
    Set.EqOn (onsetToDeathHazard 1 ϑ) (fun _ ↦ 1 / ϑ) (Set.Ioi 0) :=
  fun _ hτ ↦ onsetToDeathHazard_one_of_pos hϑ hτ

/-- When $0 < k < 1$ and $\vartheta > 0$, the post-onset mortality hazard is strictly decreasing
on $(0, \infty)$. -/
theorem strictAntiOn_onsetToDeathHazard_of_lt_one {k ϑ : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (hϑ : 0 < ϑ) :
    StrictAntiOn (onsetToDeathHazard k ϑ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rw [onsetToDeathHazard_of_pos hk₀ hϑ hx', onsetToDeathHazard_of_pos hk₀ hϑ hy']
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg (div_pos hx' hϑ) (div_lt_div_of_pos_right hxy hϑ)
      (sub_neg.mpr hk₁))
    (div_pos hk₀ hϑ)

/-- For positive shape $k > 0$ and scale $\vartheta > 0$, the post-onset mortality hazard is
strictly increasing on $(0, \infty)$ if and only if $k > 1$. -/
theorem strictMonoOn_onsetToDeathHazard_iff {k ϑ : ℝ} (hk : 0 < k) (hϑ : 0 < ϑ) :
    StrictMonoOn (onsetToDeathHazard k ϑ) (Set.Ioi 0) ↔ 1 < k := by
  constructor
  · intro hmono
    by_contra hle
    have hk₁ : k ≤ 1 := not_lt.mp hle
    have hϑ₂ : (0 : ℝ) < 2 * ϑ := by positivity
    have hlt : ϑ < 2 * ϑ := by linarith
    have hval := hmono hϑ hϑ₂ hlt
    rcases hk₁.eq_or_lt with rfl | hk_lt
    · rw [onsetToDeathHazard_one_of_pos hϑ hϑ, onsetToDeathHazard_one_of_pos hϑ hϑ₂] at hval
      exact lt_irrefl _ hval
    · exact lt_asymm hval
        (strictAntiOn_onsetToDeathHazard_of_lt_one hk hk_lt hϑ hϑ hϑ₂ hlt)
  · exact fun hk₁ ↦ strictMonoOn_onsetToDeathHazard_of_one_lt hk₁ hϑ

/-! ### Continuous Incidence, Stratum Aggregation, and Convolutional Death Density -/

/-- Age- and time-specific disease incidence density $u(a, t) \cdot \lambda(a, t)$, equal to the
product of the susceptible population density `u` and the disease onset hazard rate `lam`. -/
def incidenceDensity (u lam : ℝ → ℝ → ℝ) (a t : ℝ) : ℝ :=
  u a t * lam a t

/-- Defining equation for `incidenceDensity` as a two-variable function. -/
theorem incidenceDensity_def (u lam : ℝ → ℝ → ℝ) :
    incidenceDensity u lam = fun a t ↦ u a t * lam a t :=
  rfl

@[simp, grind =]
theorem incidenceDensity_apply (u lam : ℝ → ℝ → ℝ) (a t : ℝ) :
    incidenceDensity u lam a t = u a t * lam a t :=
  rfl

/-- Nonnegativity of the incidence density when population density and onset hazard are
nonnegative. -/
theorem incidenceDensity_nonneg {u lam : ℝ → ℝ → ℝ} {a t : ℝ}
    (hu : 0 ≤ u a t) (hlam : 0 ≤ lam a t) :
    0 ≤ incidenceDensity u lam a t :=
  mul_nonneg hu hlam

theorem incidenceDensity_zero_left (lam : ℝ → ℝ → ℝ) (a t : ℝ) :
    incidenceDensity 0 lam a t = 0 := by
  simp [incidenceDensity_apply]

theorem incidenceDensity_zero_right (u : ℝ → ℝ → ℝ) (a t : ℝ) :
    incidenceDensity u 0 a t = 0 := by
  simp [incidenceDensity_apply]

/-- Additivity of `incidenceDensity` in the population argument. -/
theorem incidenceDensity_add_left (u₁ u₂ lam : ℝ → ℝ → ℝ) (a t : ℝ) :
    incidenceDensity (u₁ + u₂) lam a t =
      incidenceDensity u₁ lam a t + incidenceDensity u₂ lam a t :=
  add_mul (u₁ a t) (u₂ a t) (lam a t)

/-- Additivity of `incidenceDensity` in the onset hazard argument. -/
theorem incidenceDensity_add_right (u lam₁ lam₂ : ℝ → ℝ → ℝ) (a t : ℝ) :
    incidenceDensity u (lam₁ + lam₂) a t =
      incidenceDensity u lam₁ a t + incidenceDensity u lam₂ a t :=
  mul_add (u a t) (lam₁ a t) (lam₂ a t)

/-- Scalar homogeneity of `incidenceDensity` in the population argument. -/
theorem incidenceDensity_smul_left (c : ℝ) (u lam : ℝ → ℝ → ℝ) (a t : ℝ) :
    incidenceDensity (c • u) lam a t = c * incidenceDensity u lam a t :=
  mul_assoc c (u a t) (lam a t)

/-- Scalar homogeneity of `incidenceDensity` in the onset hazard argument. -/
theorem incidenceDensity_smul_right (c : ℝ) (u lam : ℝ → ℝ → ℝ) (a t : ℝ) :
    incidenceDensity u (c • lam) a t = c * incidenceDensity u lam a t :=
  mul_left_comm (u a t) c (lam a t)

/-- Linearity of `incidenceDensity` over finite sums in the onset hazard argument. -/
theorem incidenceDensity_sum_right {ι : Type*} (s : Finset ι) (u : ℝ → ℝ → ℝ)
    (f : ι → ℝ → ℝ → ℝ) (a t : ℝ) :
    incidenceDensity u (fun x y ↦ ∑ i ∈ s, f i x y) a t =
      ∑ i ∈ s, incidenceDensity u (f i) a t := by
  simp only [incidenceDensity_apply, Finset.mul_sum]

/-- Total disease incidence aggregated over the age stratum `[aLo, aHi]` and calendar time window
`[tLo, tHi]`. -/
def aggregatedIncidence (u lam : ℝ → ℝ → ℝ) (aLo aHi tLo tHi : ℝ) : ℝ :=
  ∫ t in tLo..tHi, ∫ a in aLo..aHi, incidenceDensity u lam a t

/-- Defining equation for `aggregatedIncidence`. -/
theorem aggregatedIncidence_def (u lam : ℝ → ℝ → ℝ) :
    aggregatedIncidence u lam =
      fun aLo aHi tLo tHi ↦ ∫ t in tLo..tHi, ∫ a in aLo..aHi, incidenceDensity u lam a t :=
  rfl

@[simp, grind =]
theorem aggregatedIncidence_apply (u lam : ℝ → ℝ → ℝ) (aLo aHi tLo tHi : ℝ) :
    aggregatedIncidence u lam aLo aHi tLo tHi =
      ∫ t in tLo..tHi, ∫ a in aLo..aHi, incidenceDensity u lam a t :=
  rfl

/-- Nonnegativity of `aggregatedIncidence` over ordered age and time intervals when population and
hazard are nonnegative. -/
theorem aggregatedIncidence_nonneg {u lam : ℝ → ℝ → ℝ} {aLo aHi tLo tHi : ℝ}
    (ha : aLo ≤ aHi) (ht : tLo ≤ tHi)
    (hu : ∀ a t, 0 ≤ u a t) (hlam : ∀ a t, 0 ≤ lam a t) :
    0 ≤ aggregatedIncidence u lam aLo aHi tLo tHi := by
  rw [aggregatedIncidence_apply]
  refine intervalIntegral.integral_nonneg ht fun t _ ↦ ?_
  exact intervalIntegral.integral_nonneg ha fun a _ ↦ incidenceDensity_nonneg (hu a t) (hlam a t)

/-- Age-stratum additivity of `aggregatedIncidence` across adjacent age intervals `[a₀, a₁]` and
`[a₁, a₂]`. -/
theorem aggregatedIncidence_add_adjacent_age {u lam : ℝ → ℝ → ℝ} {a₀ a₁ a₂ tLo tHi : ℝ}
    (ha₀₁ : ∀ t ∈ Set.uIoc tLo tHi,
      IntervalIntegrable (fun a ↦ incidenceDensity u lam a t) volume a₀ a₁)
    (ha₁₂ : ∀ t ∈ Set.uIoc tLo tHi,
      IntervalIntegrable (fun a ↦ incidenceDensity u lam a t) volume a₁ a₂)
    (ht₀₁ : IntervalIntegrable
      (fun t ↦ ∫ a in a₀..a₁, incidenceDensity u lam a t) volume tLo tHi)
    (ht₁₂ : IntervalIntegrable
      (fun t ↦ ∫ a in a₁..a₂, incidenceDensity u lam a t) volume tLo tHi) :
    aggregatedIncidence u lam a₀ a₁ tLo tHi + aggregatedIncidence u lam a₁ a₂ tLo tHi =
      aggregatedIncidence u lam a₀ a₂ tLo tHi := by
  simp only [aggregatedIncidence_apply]
  rw [← intervalIntegral.integral_add ht₀₁ ht₁₂]
  exact intervalIntegral.integral_congr_ae
    (Filter.Eventually.of_forall fun t ht ↦
      intervalIntegral.integral_add_adjacent_intervals (ha₀₁ t ht) (ha₁₂ t ht))

/-- Calendar-time additivity of `aggregatedIncidence` across adjacent time windows `[t₀, t₁]` and
`[t₁, t₂]`. -/
theorem aggregatedIncidence_add_adjacent_time {u lam : ℝ → ℝ → ℝ} {aLo aHi t₀ t₁ t₂ : ℝ}
    (ht₀₁ : IntervalIntegrable
      (fun t ↦ ∫ a in aLo..aHi, incidenceDensity u lam a t) volume t₀ t₁)
    (ht₁₂ : IntervalIntegrable
      (fun t ↦ ∫ a in aLo..aHi, incidenceDensity u lam a t) volume t₁ t₂) :
    aggregatedIncidence u lam aLo aHi t₀ t₁ + aggregatedIncidence u lam aLo aHi t₁ t₂ =
      aggregatedIncidence u lam aLo aHi t₀ t₂ := by
  simp only [aggregatedIncidence_apply]
  exact intervalIntegral.integral_add_adjacent_intervals ht₀₁ ht₁₂

/-- Continuous disease-specific death density $d(a, t)$ at age $a$ and calendar time $t$, given by
convolving past cohort incidence $u(a - \tau, t - \tau)\,\lambda(a - \tau, t - \tau)$ against the
onset-to-death delay density $\gamma(\tau)$ over $\tau \in [0, t]$. -/
def alzDeathDensity (γ : ℝ → ℝ) (u lam : ℝ → ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, γ τ * u (a - τ) (t - τ) * lam (a - τ) (t - τ)

/-- Defining equation for `alzDeathDensity` as a two-variable function. -/
theorem alzDeathDensity_def (γ : ℝ → ℝ) (u lam : ℝ → ℝ → ℝ) :
    alzDeathDensity γ u lam =
      fun a t ↦ ∫ τ in (0 : ℝ)..t, γ τ * u (a - τ) (t - τ) * lam (a - τ) (t - τ) :=
  rfl

@[simp, grind =]
theorem alzDeathDensity_apply (γ : ℝ → ℝ) (u lam : ℝ → ℝ → ℝ) (a t : ℝ) :
    alzDeathDensity γ u lam a t =
      ∫ τ in (0 : ℝ)..t, γ τ * u (a - τ) (t - τ) * lam (a - τ) (t - τ) :=
  rfl

/-- Representation of `alzDeathDensity` as the cohort convolution of `γ` with
`incidenceDensity u lam`. -/
theorem alzDeathDensity_eq_integral_incidenceDensity
    (γ : ℝ → ℝ) (u lam : ℝ → ℝ → ℝ) (a t : ℝ) :
    alzDeathDensity γ u lam a t =
      ∫ τ in (0 : ℝ)..t, γ τ * incidenceDensity u lam (a - τ) (t - τ) := by
  simp only [alzDeathDensity_apply, incidenceDensity_apply, mul_assoc]

/-- At initial time $t = 0$, the convolutional death density vanishes identically. -/
theorem alzDeathDensity_zero_time (γ : ℝ → ℝ) (u lam : ℝ → ℝ → ℝ) (a : ℝ) :
    alzDeathDensity γ u lam a 0 = 0 := by
  simp [alzDeathDensity_apply]

/-- Nonnegativity of `alzDeathDensity` at nonnegative calendar time $t \ge 0$ when the delay
density, population density, and onset hazard are nonnegative. -/
theorem alzDeathDensity_nonneg {γ : ℝ → ℝ} {u lam : ℝ → ℝ → ℝ} {a t : ℝ}
    (ht : 0 ≤ t) (hγ : ∀ τ, 0 ≤ γ τ) (hu : ∀ x y, 0 ≤ u x y) (hlam : ∀ x y, 0 ≤ lam x y) :
    0 ≤ alzDeathDensity γ u lam a t := by
  rw [alzDeathDensity_apply]
  exact intervalIntegral.integral_nonneg ht fun τ _ ↦
    mul_nonneg (mul_nonneg (hγ τ) (hu (a - τ) (t - τ))) (hlam (a - τ) (t - τ))

/-- Age-bin aggregated disease deaths $d_{kj}$ at reported time `tPts j` across the age bracket
`[aGrid k.castSucc, aGrid k.succ)`. -/
def aggregatedDeaths {K J : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (γ : ℝ → ℝ) (u lam : ℝ → ℝ → ℝ) (p : Fin K × Fin J) : ℝ :=
  ∫ a in aGrid p.1.castSucc..aGrid p.1.succ, alzDeathDensity γ u lam a (tPts p.2)

/-- Defining equation for `aggregatedDeaths`. -/
theorem aggregatedDeaths_def {K J : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (γ : ℝ → ℝ) (u lam : ℝ → ℝ → ℝ) :
    aggregatedDeaths aGrid tPts γ u lam =
      fun p ↦ ∫ a in aGrid p.1.castSucc..aGrid p.1.succ, alzDeathDensity γ u lam a (tPts p.2) :=
  rfl

@[simp, grind =]
theorem aggregatedDeaths_apply {K J : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (γ : ℝ → ℝ) (u lam : ℝ → ℝ → ℝ) (p : Fin K × Fin J) :
    aggregatedDeaths aGrid tPts γ u lam p =
      ∫ a in aGrid p.1.castSucc..aGrid p.1.succ, alzDeathDensity γ u lam a (tPts p.2) :=
  rfl

/-- Nonnegativity of `aggregatedDeaths` when the age bin is ordered, the observation time is
nonnegative, and the delay kernel, population density, and onset hazard are nonnegative. -/
theorem aggregatedDeaths_nonneg {K J : ℕ} {aGrid : Fin (K + 1) → ℝ} {tPts : Fin J → ℝ}
    {γ : ℝ → ℝ} {u lam : ℝ → ℝ → ℝ} {p : Fin K × Fin J}
    (ha : aGrid p.1.castSucc ≤ aGrid p.1.succ) (ht : 0 ≤ tPts p.2)
    (hγ : ∀ τ, 0 ≤ γ τ) (hu : ∀ x y, 0 ≤ u x y) (hlam : ∀ x y, 0 ≤ lam x y) :
    0 ≤ aggregatedDeaths aGrid tPts γ u lam p := by
  rw [aggregatedDeaths_apply]
  exact intervalIntegral.integral_nonneg ha fun a _ ↦ alzDeathDensity_nonneg ht hγ hu hlam

/-! ### Piecewise-Constant Incidence Basis and Rectangular Forward Matrix -/

/-- Indicator basis function $\phi_{rs}(a, t)$ of the half-open age-time cell
`[aBasisGrid r.castSucc, aBasisGrid r.succ) × [tBasisGrid s.castSucc, tBasisGrid s.succ)`. -/
def incidenceBasis {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (q : Fin K' × Fin J') (a t : ℝ) : ℝ :=
  if a ∈ Set.Ico (aBasisGrid q.1.castSucc) (aBasisGrid q.1.succ) ∧
      t ∈ Set.Ico (tBasisGrid q.2.castSucc) (tBasisGrid q.2.succ) then 1 else 0

/-- Defining equation for `incidenceBasis`. -/
theorem incidenceBasis_def {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (q : Fin K' × Fin J') :
    incidenceBasis aBasisGrid tBasisGrid q =
      fun a t ↦ if a ∈ Set.Ico (aBasisGrid q.1.castSucc) (aBasisGrid q.1.succ) ∧
        t ∈ Set.Ico (tBasisGrid q.2.castSucc) (tBasisGrid q.2.succ) then 1 else 0 :=
  rfl

@[simp, grind =]
theorem incidenceBasis_apply {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (q : Fin K' × Fin J') (a t : ℝ) :
    incidenceBasis aBasisGrid tBasisGrid q a t =
      if a ∈ Set.Ico (aBasisGrid q.1.castSucc) (aBasisGrid q.1.succ) ∧
        t ∈ Set.Ico (tBasisGrid q.2.castSucc) (tBasisGrid q.2.succ) then 1 else 0 :=
  rfl

/-- Evaluation of `incidenceBasis` on its defining half-open age-time cell. -/
theorem incidenceBasis_of_mem {K' J' : ℕ} {aBasisGrid : Fin (K' + 1) → ℝ}
    {tBasisGrid : Fin (J' + 1) → ℝ} {q : Fin K' × Fin J'} {a t : ℝ}
    (ha : a ∈ Set.Ico (aBasisGrid q.1.castSucc) (aBasisGrid q.1.succ))
    (ht : t ∈ Set.Ico (tBasisGrid q.2.castSucc) (tBasisGrid q.2.succ)) :
    incidenceBasis aBasisGrid tBasisGrid q a t = 1 := by
  simp [incidenceBasis_apply, ha, ht]

/-- Evaluation of `incidenceBasis` outside its defining half-open age-time cell. -/
theorem incidenceBasis_of_notMem {K' J' : ℕ} {aBasisGrid : Fin (K' + 1) → ℝ}
    {tBasisGrid : Fin (J' + 1) → ℝ} {q : Fin K' × Fin J'} {a t : ℝ}
    (h : ¬ (a ∈ Set.Ico (aBasisGrid q.1.castSucc) (aBasisGrid q.1.succ) ∧
      t ∈ Set.Ico (tBasisGrid q.2.castSucc) (tBasisGrid q.2.succ))) :
    incidenceBasis aBasisGrid tBasisGrid q a t = 0 := by
  rw [incidenceBasis_apply, ite_eq_right_iff]
  exact fun hmem ↦ False.elim (h hmem)

/-- Nonnegativity of the indicator basis `incidenceBasis`. -/
theorem incidenceBasis_nonneg {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (q : Fin K' × Fin J') (a t : ℝ) :
    0 ≤ incidenceBasis aBasisGrid tBasisGrid q a t := by
  rw [incidenceBasis_apply]
  split_ifs <;> norm_num

/-- Pointwise upper bound `incidenceBasis ≤ 1`. -/
theorem incidenceBasis_le_one {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (q : Fin K' × Fin J') (a t : ℝ) :
    incidenceBasis aBasisGrid tBasisGrid q a t ≤ 1 := by
  rw [incidenceBasis_apply]
  split_ifs <;> norm_num

/-- Norm bound `‖incidenceBasis‖ ≤ 1`. -/
theorem norm_incidenceBasis_le_one {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (q : Fin K' × Fin J') (a t : ℝ) :
    ‖incidenceBasis aBasisGrid tBasisGrid q a t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (incidenceBasis_nonneg aBasisGrid tBasisGrid q a t)]
  exact incidenceBasis_le_one aBasisGrid tBasisGrid q a t

/-- Joint measurability of `incidenceBasis` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_uncurry_incidenceBasis {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (q : Fin K' × Fin J') :
    Measurable (Function.uncurry (incidenceBasis aBasisGrid tBasisGrid q)) := by
  have hset : MeasurableSet
      {z : ℝ × ℝ | z.1 ∈ Set.Ico (aBasisGrid q.1.castSucc) (aBasisGrid q.1.succ) ∧
        z.2 ∈ Set.Ico (tBasisGrid q.2.castSucc) (tBasisGrid q.2.succ)} :=
    (measurableSet_Ico.preimage measurable_fst).inter
      (measurableSet_Ico.preimage measurable_snd)
  exact Measurable.ite hset measurable_const measurable_const

/-- Measurability of `incidenceBasis` in the time coordinate for fixed age. -/
@[fun_prop]
theorem measurable_incidenceBasis {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (q : Fin K' × Fin J') (a : ℝ) :
    Measurable (incidenceBasis aBasisGrid tBasisGrid q a) :=
  (measurable_uncurry_incidenceBasis aBasisGrid tBasisGrid q).comp
    (measurable_const.prodMk measurable_id)

private lemma eq_of_mem_Ico_of_strictMono {N : ℕ} {grid : Fin (N + 1) → ℝ}
    (hgrid : StrictMono grid) {i i' : Fin N} {x : ℝ}
    (hi : x ∈ Set.Ico (grid i.castSucc) (grid i.succ))
    (hi' : x ∈ Set.Ico (grid i'.castSucc) (grid i'.succ)) :
    i = i' := by
  rcases lt_trichotomy i i' with hlt | rfl | hgt
  · exfalso
    have hle : i.succ ≤ i'.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    exact not_lt_of_ge ((hgrid.monotone hle).trans hi'.1) hi.2
  · rfl
  · exfalso
    have hle : i'.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    exact not_lt_of_ge ((hgrid.monotone hle).trans hi.1) hi'.2

/-- Piecewise-constant expansion $\sum_{r, s} \lambda_{rs}\,\phi_{rs}(a, t)$ of an age-time hazard
or population surface over the rectangular mesh determined by `aBasisGrid` and `tBasisGrid`. -/
def piecewiseConstIncidence {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (lamVec : Fin K' × Fin J' → ℝ) (a t : ℝ) : ℝ :=
  ∑ q : Fin K' × Fin J', lamVec q * incidenceBasis aBasisGrid tBasisGrid q a t

/-- Defining equation for `piecewiseConstIncidence`. -/
theorem piecewiseConstIncidence_def {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (lamVec : Fin K' × Fin J' → ℝ) :
    piecewiseConstIncidence aBasisGrid tBasisGrid lamVec =
      fun a t ↦ ∑ q : Fin K' × Fin J', lamVec q * incidenceBasis aBasisGrid tBasisGrid q a t :=
  rfl

@[simp, grind =]
theorem piecewiseConstIncidence_apply {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) (lamVec : Fin K' × Fin J' → ℝ) (a t : ℝ) :
    piecewiseConstIncidence aBasisGrid tBasisGrid lamVec a t =
      ∑ q : Fin K' × Fin J', lamVec q * incidenceBasis aBasisGrid tBasisGrid q a t :=
  rfl

/-- On strictly increasing age and time grids, the half-open cells are pairwise disjoint, so
`piecewiseConstIncidence` evaluates on cell `(r, s)` to the coefficient `lamVec (r, s)`. -/
theorem piecewiseConstIncidence_eq_of_mem {K' J' : ℕ}
    {aBasisGrid : Fin (K' + 1) → ℝ} {tBasisGrid : Fin (J' + 1) → ℝ}
    (haGrid : StrictMono aBasisGrid) (htGrid : StrictMono tBasisGrid)
    (lamVec : Fin K' × Fin J' → ℝ) {r : Fin K'} {s : Fin J'} {a t : ℝ}
    (ha : a ∈ Set.Ico (aBasisGrid r.castSucc) (aBasisGrid r.succ))
    (ht : t ∈ Set.Ico (tBasisGrid s.castSucc) (tBasisGrid s.succ)) :
    piecewiseConstIncidence aBasisGrid tBasisGrid lamVec a t = lamVec (r, s) := by
  rw [piecewiseConstIncidence_apply, Finset.sum_eq_single (r, s)]
  · rw [incidenceBasis_of_mem ha ht, mul_one]
  · intro q _ hne
    have hnot : ¬ (a ∈ Set.Ico (aBasisGrid q.1.castSucc) (aBasisGrid q.1.succ) ∧
        t ∈ Set.Ico (tBasisGrid q.2.castSucc) (tBasisGrid q.2.succ)) := by
      rintro ⟨ha', ht'⟩
      exact hne (Prod.ext (eq_of_mem_Ico_of_strictMono haGrid ha' ha)
        (eq_of_mem_Ico_of_strictMono htGrid ht' ht))
    rw [incidenceBasis_of_notMem hnot, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Pointwise orthogonality projection: multiplying a piecewise-constant expansion by the `(r, s)`
cell indicator extracts `lamVec q * incidenceBasis aBasisGrid tBasisGrid q a t` everywhere. -/
theorem piecewiseConstIncidence_mul_incidenceBasis {K' J' : ℕ}
    {aBasisGrid : Fin (K' + 1) → ℝ} {tBasisGrid : Fin (J' + 1) → ℝ}
    (haGrid : StrictMono aBasisGrid) (htGrid : StrictMono tBasisGrid)
    (lamVec : Fin K' × Fin J' → ℝ) (q : Fin K' × Fin J') (a t : ℝ) :
    piecewiseConstIncidence aBasisGrid tBasisGrid lamVec a t *
        incidenceBasis aBasisGrid tBasisGrid q a t =
      lamVec q * incidenceBasis aBasisGrid tBasisGrid q a t := by
  by_cases hmem : a ∈ Set.Ico (aBasisGrid q.1.castSucc) (aBasisGrid q.1.succ) ∧
      t ∈ Set.Ico (tBasisGrid q.2.castSucc) (tBasisGrid q.2.succ)
  · rw [piecewiseConstIncidence_eq_of_mem haGrid htGrid lamVec hmem.1 hmem.2]
  · rw [incidenceBasis_of_notMem hmem, mul_zero, mul_zero]

/-- Nonnegativity of `piecewiseConstIncidence` for nonnegative coefficient vectors. -/
theorem piecewiseConstIncidence_nonneg {K' J' : ℕ} (aBasisGrid : Fin (K' + 1) → ℝ)
    (tBasisGrid : Fin (J' + 1) → ℝ) {lamVec : Fin K' × Fin J' → ℝ}
    (hlam : ∀ q, 0 ≤ lamVec q) (a t : ℝ) :
    0 ≤ piecewiseConstIncidence aBasisGrid tBasisGrid lamVec a t := by
  rw [piecewiseConstIncidence_apply]
  exact Finset.sum_nonneg fun q _ ↦
    mul_nonneg (hlam q) (incidenceBasis_nonneg aBasisGrid tBasisGrid q a t)

/-- Rectangular discretized back-calculation forward matrix
$A \in \mathbb{R}^{(K \times J) \times (K' \times J')}$ mapping piecewise-constant incidence
coefficients to age-binned mortality counts across arbitrary observation and basis resolutions. -/
def backcalcMatrix {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    Matrix (Fin K × Fin J) (Fin K' × Fin J') ℝ :=
  Matrix.of fun p q ↦
    ∫ a in aGrid p.1.castSucc..aGrid p.1.succ,
      ∫ τ in (0 : ℝ)..tPts p.2,
        γ τ * u (a - τ) (tPts p.2 - τ) *
          incidenceBasis aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ)

/-- Defining equation for `backcalcMatrix`. -/
theorem backcalcMatrix_def {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u =
      Matrix.of fun p q ↦
        ∫ a in aGrid p.1.castSucc..aGrid p.1.succ,
          ∫ τ in (0 : ℝ)..tPts p.2,
            γ τ * u (a - τ) (tPts p.2 - τ) *
              incidenceBasis aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ) :=
  rfl

@[simp, grind =]
theorem backcalcMatrix_apply {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (p : Fin K × Fin J) (q : Fin K' × Fin J') :
    backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u p q =
      ∫ a in aGrid p.1.castSucc..aGrid p.1.succ,
        ∫ τ in (0 : ℝ)..tPts p.2,
          γ τ * u (a - τ) (tPts p.2 - τ) *
            incidenceBasis aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ) :=
  rfl

/-- Entrywise nonnegativity of `backcalcMatrix` when the age bin is ordered, the observation time
is nonnegative, and the delay kernel and population density are nonnegative. -/
theorem backcalcMatrix_apply_nonneg {K J K' J' : ℕ}
    {aGrid : Fin (K + 1) → ℝ} {tPts : Fin J → ℝ}
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    {γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {p : Fin K × Fin J} (q : Fin K' × Fin J')
    (ha : aGrid p.1.castSucc ≤ aGrid p.1.succ) (ht : 0 ≤ tPts p.2)
    (hγ : ∀ τ, 0 ≤ γ τ) (hu : ∀ x y, 0 ≤ u x y) :
    0 ≤ backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u p q := by
  rw [backcalcMatrix_apply]
  refine intervalIntegral.integral_nonneg ha fun a _ ↦ ?_
  exact intervalIntegral.integral_nonneg ht fun τ _ ↦
    mul_nonneg (mul_nonneg (hγ τ) (hu (a - τ) (tPts p.2 - τ)))
      (incidenceBasis_nonneg aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ))

/-- Exact linear-system equivalence under `IntervalIntegrable`: evaluating `aggregatedDeaths` on a
piecewise-constant incidence expansion equals the matrix-vector product
`backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u *ᵥ lamVec`. -/
theorem aggregatedDeaths_piecewiseConstIncidence_eq_mulVec {K J K' J' : ℕ}
    (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (γ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (lamVec : Fin K' × Fin J' → ℝ)
    (hInner : ∀ (p : Fin K × Fin J) (q : Fin K' × Fin J'),
      ∀ a ∈ Set.uIoc (aGrid p.1.castSucc) (aGrid p.1.succ),
        IntervalIntegrable
          (fun τ ↦ γ τ * u (a - τ) (tPts p.2 - τ) *
            incidenceBasis aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ))
          volume 0 (tPts p.2))
    (hOuter : ∀ (p : Fin K × Fin J) (q : Fin K' × Fin J'),
      IntervalIntegrable
        (fun a ↦ ∫ τ in (0 : ℝ)..tPts p.2,
          γ τ * u (a - τ) (tPts p.2 - τ) *
            incidenceBasis aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ))
        volume (aGrid p.1.castSucc) (aGrid p.1.succ)) :
    aggregatedDeaths aGrid tPts γ u (piecewiseConstIncidence aBasisGrid tBasisGrid lamVec) =
      backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u *ᵥ lamVec := by
  funext p
  rw [aggregatedDeaths_apply, Matrix.mulVec_apply_eq_sum]
  have hInnerEq : ∀ a ∈ Set.uIoc (aGrid p.1.castSucc) (aGrid p.1.succ),
      alzDeathDensity γ u (piecewiseConstIncidence aBasisGrid tBasisGrid lamVec) a (tPts p.2) =
        ∑ q : Fin K' × Fin J', lamVec q *
          ∫ τ in (0 : ℝ)..tPts p.2,
            γ τ * u (a - τ) (tPts p.2 - τ) *
              incidenceBasis aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ) := by
    intro a ha
    rw [alzDeathDensity_apply]
    have hRewrite :
        (fun τ ↦ γ τ * u (a - τ) (tPts p.2 - τ) *
          piecewiseConstIncidence aBasisGrid tBasisGrid lamVec (a - τ) (tPts p.2 - τ)) =
        fun τ ↦ ∑ q : Fin K' × Fin J', lamVec q *
          (γ τ * u (a - τ) (tPts p.2 - τ) *
            incidenceBasis aBasisGrid tBasisGrid q (a - τ) (tPts p.2 - τ)) := by
      funext τ
      rw [piecewiseConstIncidence_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    rw [hRewrite, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact intervalIntegral.integral_const_mul (lamVec q) _
    · intro q _
      exact (hInner p q a ha).const_mul (lamVec q)
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hInnerEq),
    intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, backcalcMatrix_apply, mul_comm]
  · intro q _
    exact (hOuter p q).const_mul (lamVec q)

private lemma intervalIntegrable_inner_of_integrable {K' J' : ℕ}
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    {γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hγ : Integrable γ) (hu : Continuous (Function.uncurry u))
    (q : Fin K' × Fin J') (a t₀ : ℝ) :
    IntervalIntegrable
      (fun τ ↦ γ τ * u (a - τ) (t₀ - τ) *
        incidenceBasis aBasisGrid tBasisGrid q (a - τ) (t₀ - τ))
      volume 0 t₀ := by
  rw [intervalIntegrable_iff]
  have hcont : Continuous (fun τ : ℝ ↦ u (a - τ) (t₀ - τ)) :=
    hu.comp ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont.continuousOn
  have hmeas_shift : Measurable (fun τ : ℝ ↦ (a - τ, t₀ - τ)) :=
    (measurable_const.sub measurable_id).prodMk (measurable_const.sub measurable_id)
  have hmeas : AEStronglyMeasurable
      (fun τ ↦ γ τ * u (a - τ) (t₀ - τ) *
        incidenceBasis aBasisGrid tBasisGrid q (a - τ) (t₀ - τ))
      (volume.restrict (Set.uIoc 0 t₀)) := by
    refine ((hγ.integrableOn.aestronglyMeasurable.mul
      hcont.aestronglyMeasurable).mul ?_)
    exact ((measurable_uncurry_incidenceBasis aBasisGrid tBasisGrid q).comp
      hmeas_shift).aestronglyMeasurable
  refine Integrable.mono' (hγ.norm.integrableOn.const_mul (max C 0)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
  have hτ_cc : τ ∈ Set.uIcc 0 t₀ := Set.uIoc_subset_uIcc hτ
  have hu_le : ‖u (a - τ) (t₀ - τ)‖ ≤ max C 0 := (hC τ hτ_cc).trans (le_max_left C 0)
  have hφ_le : ‖incidenceBasis aBasisGrid tBasisGrid q (a - τ) (t₀ - τ)‖ ≤ 1 :=
    norm_incidenceBasis_le_one aBasisGrid tBasisGrid q (a - τ) (t₀ - τ)
  calc
    ‖γ τ * u (a - τ) (t₀ - τ) *
        incidenceBasis aBasisGrid tBasisGrid q (a - τ) (t₀ - τ)‖ =
        ‖γ τ‖ * ‖u (a - τ) (t₀ - τ)‖ *
          ‖incidenceBasis aBasisGrid tBasisGrid q (a - τ) (t₀ - τ)‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ ‖γ τ‖ * max C 0 * 1 := by
      gcongr
    _ = max C 0 * ‖γ τ‖ := by ring

private lemma intervalIntegrable_outer_of_integrable {K' J' : ℕ}
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    {γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hγ : Integrable γ) (hu : Continuous (Function.uncurry u))
    (q : Fin K' × Fin J') (aLo aHi t₀ : ℝ) :
    IntervalIntegrable
      (fun a ↦ ∫ τ in (0 : ℝ)..t₀,
        γ τ * u (a - τ) (t₀ - τ) *
          incidenceBasis aBasisGrid tBasisGrid q (a - τ) (t₀ - τ))
      volume aLo aHi := by
  rw [intervalIntegrable_iff]
  let μa : Measure ℝ := volume.restrict (Set.uIoc aLo aHi)
  let μτ : Measure ℝ := volume.restrict (Set.uIoc 0 t₀)
  have : IsFiniteMeasure μa := Real.isFiniteMeasure_restrict_Ioc _ _
  have : IsFiniteMeasure μτ := Real.isFiniteMeasure_restrict_Ioc _ _
  have hcont : Continuous (fun z : ℝ × ℝ ↦ u (z.1 - z.2) (t₀ - z.2)) :=
    hu.comp ((continuous_fst.sub continuous_snd).prodMk (continuous_const.sub continuous_snd))
  obtain ⟨C, hC⟩ :=
    (isCompact_uIcc.prod isCompact_uIcc).exists_bound_of_continuousOn
      (s := Set.uIcc aLo aHi ×ˢ Set.uIcc 0 t₀) hcont.continuousOn
  have hmeas_shift : Measurable (fun z : ℝ × ℝ ↦ (z.1 - z.2, t₀ - z.2)) :=
    (measurable_fst.sub measurable_snd).prodMk (measurable_const.sub measurable_snd)
  have hdom : Integrable (fun z : ℝ × ℝ ↦ max C 0 * ‖γ z.2‖) (μa.prod μτ) :=
    ((hγ.norm.integrableOn (s := Set.uIoc 0 t₀)).comp_snd μa).const_mul (max C 0)
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ γ z.2 * u (z.1 - z.2) (t₀ - z.2) *
        incidenceBasis aBasisGrid tBasisGrid q (z.1 - z.2) (t₀ - z.2))
      (μa.prod μτ) := by
    refine (((hγ.integrableOn (s := Set.uIoc 0 t₀)).aestronglyMeasurable.comp_snd.mul
      hcont.aestronglyMeasurable).mul ?_)
    exact ((measurable_uncurry_incidenceBasis aBasisGrid tBasisGrid q).comp
      hmeas_shift).aestronglyMeasurable
  have hprod : Integrable
      (fun z : ℝ × ℝ ↦ γ z.2 * u (z.1 - z.2) (t₀ - z.2) *
        incidenceBasis aBasisGrid tBasisGrid q (z.1 - z.2) (t₀ - z.2))
      (μa.prod μτ) := by
    refine Integrable.mono' hdom hmeas ?_
    have hbox : ∀ᵐ z ∂μa.prod μτ, z ∈ Set.uIoc aLo aHi ×ˢ Set.uIoc 0 t₀ := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)
    filter_upwards [hbox] with z hz
    have hz_cc : z ∈ Set.uIcc aLo aHi ×ˢ Set.uIcc 0 t₀ :=
      ⟨Set.uIoc_subset_uIcc hz.1, Set.uIoc_subset_uIcc hz.2⟩
    have hu_le : ‖u (z.1 - z.2) (t₀ - z.2)‖ ≤ max C 0 :=
      (hC z hz_cc).trans (le_max_left C 0)
    have hφ_le : ‖incidenceBasis aBasisGrid tBasisGrid q (z.1 - z.2) (t₀ - z.2)‖ ≤ 1 :=
      norm_incidenceBasis_le_one aBasisGrid tBasisGrid q (z.1 - z.2) (t₀ - z.2)
    calc
      ‖γ z.2 * u (z.1 - z.2) (t₀ - z.2) *
          incidenceBasis aBasisGrid tBasisGrid q (z.1 - z.2) (t₀ - z.2)‖ =
          ‖γ z.2‖ * ‖u (z.1 - z.2) (t₀ - z.2)‖ *
            ‖incidenceBasis aBasisGrid tBasisGrid q (z.1 - z.2) (t₀ - z.2)‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ ‖γ z.2‖ * max C 0 * 1 := by
        gcongr
      _ = max C 0 * ‖γ z.2‖ := by ring
  have hint_uIoc : Integrable
      (fun a ↦ ∫ τ, γ τ * u (a - τ) (t₀ - τ) *
        incidenceBasis aBasisGrid tBasisGrid q (a - τ) (t₀ - τ) ∂μτ) μa :=
    hprod.integral_prod_left
  have hsign :
      (fun a ↦ ∫ τ in (0 : ℝ)..t₀,
        γ τ * u (a - τ) (t₀ - τ) *
          incidenceBasis aBasisGrid tBasisGrid q (a - τ) (t₀ - τ)) =
      fun a ↦ (if (0 : ℝ) ≤ t₀ then (1 : ℝ) else -1) •
        ∫ τ, γ τ * u (a - τ) (t₀ - τ) *
          incidenceBasis aBasisGrid tBasisGrid q (a - τ) (t₀ - τ) ∂μτ := by
    funext a
    exact intervalIntegral.intervalIntegral_eq_integral_uIoc _ 0 t₀ volume
  rw [IntegrableOn, hsign]
  exact hint_uIoc.smul (if (0 : ℝ) ≤ t₀ then (1 : ℝ) else -1)

/-- Automatic linear-system equivalence for any Lebesgue-integrable delay density `γ` and jointly
continuous population surface `u`, discharging all Fubini and interval-integrability obligations
on compact age-time boxes. -/
theorem aggregatedDeaths_piecewiseConstIncidence_eq_mulVec_of_integrable {K J K' J' : ℕ}
    (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    {γ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hγ : Integrable γ) (hu : Continuous (Function.uncurry u))
    (lamVec : Fin K' × Fin J' → ℝ) :
    aggregatedDeaths aGrid tPts γ u (piecewiseConstIncidence aBasisGrid tBasisGrid lamVec) =
      backcalcMatrix aGrid tPts aBasisGrid tBasisGrid γ u *ᵥ lamVec :=
  aggregatedDeaths_piecewiseConstIncidence_eq_mulVec aGrid tPts aBasisGrid tBasisGrid γ u lamVec
    (fun p q a _ ↦
      intervalIntegrable_inner_of_integrable aBasisGrid tBasisGrid hγ hu q a (tPts p.2))
    (fun p q ↦
      intervalIntegrable_outer_of_integrable aBasisGrid tBasisGrid hγ hu q
        (aGrid p.1.castSucc) (aGrid p.1.succ) (tPts p.2))

/-- Exact linear-system equivalence $A \boldsymbol{\lambda} = \mathbf{d}$ for the Weibull
onset-to-death density `onsetToDeathDensity k ϑ` and any jointly continuous population surface `u`,
requiring no manual `IntervalIntegrable` hypotheses. -/
theorem aggregatedDeaths_piecewiseConstIncidence_onsetToDeathDensity_eq_mulVec {K J K' J' : ℕ}
    (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : ℝ) {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (lamVec : Fin K' × Fin J' → ℝ) :
    aggregatedDeaths aGrid tPts (onsetToDeathDensity k ϑ) u
        (piecewiseConstIncidence aBasisGrid tBasisGrid lamVec) =
      backcalcMatrix aGrid tPts aBasisGrid tBasisGrid (onsetToDeathDensity k ϑ) u *ᵥ lamVec :=
  aggregatedDeaths_piecewiseConstIncidence_eq_mulVec_of_integrable
    aGrid tPts aBasisGrid tBasisGrid (integrable_onsetToDeathDensity k ϑ) hu lamVec

end

end Papers.arxiv_2507_20179
