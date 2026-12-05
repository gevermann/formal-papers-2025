module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_18709.GeneralOpt

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Censored Nonstationary Newsvendor: Simulation Equivalences and Raw Algorithm 2 Counterexamples

Foundational definitions and impossibility witnesses for Section `\ref{sec:censored}` and
Section `\ref{sec: Proofs Omitted in sec:censored}` of `arXiv:2509.18709v1`:
* Censored indicator simulation equivalences (`\label{sec:censored}`, lines 768–787): uncensored
  branch, discrete lost-sale indicator, continuous-demand almost-sure unbiasedness, and
  interval-level simulators (`simCdfInterval`, `simGradInterval`, `simKsDiffOn`,
  `lostSaleCdfInterval`, `lostSaleGradInterval`, `lostSaleKsDiffOn`).
* Shared epoch-partition helpers and active-set recursion (`alg2ActiveSet`).
* Literal Algorithm 2 (`alg2Raw`, `\label{alg:saacensored}`) and its censored-feedback realization
  (`alg2RawCensoredState`, `alg2RawCensoredDecision`), together with deterministic and continuous
  `IsGlobalMinSep` counterexamples (`not_alg2Raw_censored_discrete_zero_epoch`,
  `not_alg2RawCensored_discrete_zero_epoch`, `not_alg2Raw_censored_discrete_zero`,
  `not_alg2RawCensored_discrete_zero`, `not_alg2Raw_censored_continuous_minSep`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_18709

/-! ### 1. Censored Demand Simulation Equivalences -/

section CensoredSimulation

/-- When the censored observation `d_hat = min x_t d` satisfies `d_hat < x_t`, the demand `d` is
unobserved-free and `1_{d ≤ x}` equals `1_{d_hat ≤ x}` for all `x : ℝ`. -/
theorem censoredInd_eq_of_lt {x_t d x : ℝ} (h : min x_t d < x_t) :
    (if d ≤ x then (1 : ℝ) else 0) = if min x_t d ≤ x then 1 else 0 := by
  have hlt : d < x_t := by
    by_contra hge; push Not at hge; rw [min_eq_left hge] at h; exact lt_irrefl _ h
  rw [min_eq_right hlt.le]

/-- Discrete censored simulation identity on `x ≤ x_t` using a lost-sale indicator
(`lostSale = true ↔ x_t < d`). -/
theorem censoredInd_discrete_eq {x_t d x : ℝ} (hx : x ≤ x_t) (lostSale : Bool)
    (hlost : lostSale = true ↔ x_t < d) :
    (if d ≤ x then (1 : ℝ) else 0) =
      if min x_t d < x_t then (if min x_t d ≤ x then 1 else 0)
      else if x = x_t then (if lostSale then 0 else 1) else 0 := by
  by_cases hlt : min x_t d < x_t
  · simp [hlt, censoredInd_eq_of_lt hlt]
  · simp only [hlt, ↓reduceIte]
    have hx_le_d : x_t ≤ d := by
      by_contra hdn; push Not at hdn; rw [min_eq_right hdn.le] at hlt; exact hlt hdn
    by_cases heq : x = x_t
    · subst heq; simp only [↓reduceIte]
      by_cases hstrict : x < d
      · have htrue : lostSale = true := hlost.mpr hstrict
        simp [htrue, not_le.mpr hstrict]
      · have hle : d ≤ x := le_of_not_gt hstrict
        have hfalse : lostSale = false := Bool.eq_false_iff.mpr fun h ↦ hstrict (hlost.mp h)
        simp [hfalse, hle]
    · simp only [heq, ↓reduceIte]
      have hlt_x : x < x_t := lt_of_le_of_ne hx heq
      have hnot : ¬ d ≤ x := not_le_of_gt (lt_of_lt_of_le hlt_x hx_le_d)
      simp [hnot]

/-- Continuous-demand censored indicator `(1_{d_hat < x_t} · 1_{d_hat ≤ x})`, avoiding the boundary
censoring atom when `P[D = x_t] = 0`. -/
def censoredContInd (x_t d_hat x : ℝ) : ℝ :=
  if d_hat < x_t then (if d_hat ≤ x then 1 else 0) else 0

theorem censoredContInd_def (x_t d_hat x : ℝ) :
    censoredContInd x_t d_hat x =
      if d_hat < x_t then (if d_hat ≤ x then 1 else 0) else 0 := rfl

lemma censoredContInd_eq_of_ne {x_t d x : ℝ} (hx : x ≤ x_t) (hne : d ≠ x_t) :
    censoredContInd x_t (min x_t d) x = if d ≤ x then 1 else 0 := by
  rw [censoredContInd_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [min_eq_right hlt.le, hlt]
  · simp [min_eq_left hgt.le, not_le_of_gt (lt_of_le_of_lt hx hgt)]

/-- Almost-sure equivalence of continuous-demand censored simulation when `μ {ω | D ω = x_t} = 0`
and `x ≤ x_t`. -/
theorem censoredContInd_ae_eq_of_singleton_null {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Ω → ℝ} {x_t x : ℝ} (hx : x ≤ x_t) (hnull : μ {ω | D ω = x_t} = 0) :
    (fun ω ↦ censoredContInd x_t (min x_t (D ω)) x) =ᵐ[μ] (fun ω ↦ if D ω ≤ x then 1 else 0) :=
  (ae_iff.mpr (by simpa [Set.compl_def] using hnull)).mono fun ω hne ↦
    censoredContInd_eq_of_ne hx hne

/-- Under a continuous population CDF, `censoredContInd x_t (min x_t (D ω)) x` agrees a.e. with
`1_{D ω ≤ x}` for all `x ≤ x_t`. -/
theorem censoredContInd_ae_eq_of_continuous_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} (hD : Measurable D)
    (hcont : Continuous (cdf (μ.map D))) {x_t x : ℝ} (hx : x ≤ x_t) :
    (fun ω ↦ censoredContInd x_t (min x_t (D ω)) x) =ᵐ[μ] (fun ω ↦ if D ω ≤ x then 1 else 0) := by
  have _ : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hsing : (μ.map D) {x_t} = 0 := (Measure.continuousAt_cdf_iff (μ.map D) x_t).mp
    hcont.continuousAt
  have hnull : μ {ω | D ω = x_t} = 0 := by
    rw [Measure.map_apply hD (measurableSet_singleton x_t)] at hsing; exact hsing
  exact censoredContInd_ae_eq_of_singleton_null hx hnull

/-- Unbiasedness of `censoredContInd x_t (min x_t (D ω)) x` for `cdf (μ.map D) x` when
`x ≤ x_t` and `μ.map D` has continuous CDF. -/
theorem integral_censoredContInd_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} (hD : Measurable D)
    (hcont : Continuous (cdf (μ.map D))) {x_t x : ℝ} (hx : x ≤ x_t) :
    ∫ ω, censoredContInd x_t (min x_t (D ω)) x ∂μ = cdf (μ.map D) x := by
  rw [integral_congr_ae (censoredContInd_ae_eq_of_continuous_cdf hD hcont hx)]
  have hrew : (fun ω ↦ if D ω ≤ x then (1 : ℝ) else 0) =
      (D ⁻¹' Set.Iic x).indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h : D ω ≤ x <;> simp [h]
  rw [hrew, integral_indicator_one (hD measurableSet_Iic),
    ← map_measureReal_apply hD measurableSet_Iic, ← cdf_eq_real]

/-- Censored subgradient simulator `(h + b) · censoredContInd x_t d_hat x - b`. -/
def censoredSubgrad (h b x_t d_hat x : ℝ) : ℝ :=
  (h + b) * censoredContInd x_t d_hat x - b

theorem censoredSubgrad_def (h b x_t d_hat x : ℝ) :
    censoredSubgrad h b x_t d_hat x = (h + b) * censoredContInd x_t d_hat x - b := rfl

/-- Almost-sure equivalence between `censoredSubgrad` and `newsvendorSubgrad` for `x ≤ x_t` under
continuous demand CDF. -/
theorem censoredSubgrad_ae_eq_of_continuous_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} (hD : Measurable D)
    (hcont : Continuous (cdf (μ.map D))) (h b : ℝ) {x_t x : ℝ} (hx : x ≤ x_t) :
    (fun ω ↦ censoredSubgrad h b x_t (min x_t (D ω)) x) =ᵐ[μ]
      (fun ω ↦ newsvendorSubgrad h b x (D ω)) :=
  (censoredContInd_ae_eq_of_continuous_cdf hD hcont hx).mono fun ω hω ↦ by
    simp [censoredSubgrad_def, newsvendorSubgrad_def, hω]

/-- Unbiasedness of `censoredSubgrad` for `newsvendorGrad h b (μ.map D) x` when `x ≤ x_t` and
`μ.map D` has continuous CDF. -/
theorem integral_censoredSubgrad_eq_newsvendorGrad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : Ω → ℝ} (hD : Measurable D)
    (hcont : Continuous (cdf (μ.map D))) (h b : ℝ) {x_t x : ℝ} (hx : x ≤ x_t) :
    ∫ ω, censoredSubgrad h b x_t (min x_t (D ω)) x ∂μ = newsvendorGrad h b (μ.map D) x := by
  have _ : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  rw [integral_congr_ae (censoredSubgrad_ae_eq_of_continuous_cdf hD hcont h b hx)]
  have hint_sub : AEStronglyMeasurable (newsvendorSubgrad h b x) (μ.map D) := by
    have hm : Measurable (newsvendorSubgrad h b x) := by
      rw [show newsvendorSubgrad h b x =
          fun d ↦ (h + b) * (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) d - b by
        ext d; by_cases hd : d ≤ x <;> simp [newsvendorSubgrad_def, hd]]
      exact (measurable_const.mul
        (measurable_const.indicator measurableSet_Iic)).sub measurable_const
    exact hm.aestronglyMeasurable
  rw [← integral_map hD.aemeasurable hint_sub, integral_newsvendorSubgrad]

/-- Interval-level a.e. equivalence of simulated empirical CDF over `[s, t]` when `x ≤ x_k ω` and
`μ {ω | D k ω = x_k ω} = 0` for all `k ∈ [s, t]`. -/
theorem empCdfInterval_censoredCont_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D x_k : ℕ → Ω → ℝ} {s t : ℕ} {x : ℝ} (hle : ∀ k ∈ Finset.Icc s t, ∀ ω, x ≤ x_k k ω)
    (hnull : ∀ k ∈ Finset.Icc s t, μ {ω | D k ω = x_k k ω} = 0) :
    (fun ω ↦ ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t,
        censoredContInd (x_k k ω) (min (x_k k ω) (D k ω)) x) =ᵐ[μ]
      (fun ω ↦ empCdfInterval (fun k ↦ D k ω) s t x) := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc s t, D k ω ≠ x_k k ω :=
    (ae_ball_iff (Finset.countable_toSet (Finset.Icc s t))).mpr fun k hk ↦
      ae_iff.mpr (by simpa [Set.compl_def] using hnull k hk)
  refine hall.mono fun ω hω ↦ ?_
  dsimp only
  rw [empCdfInterval_def]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ censoredContInd_eq_of_ne (hle k hk ω) (hω k hk)

/-- Interval-level a.e. equivalence of simulated empirical newsvendor gradient over `[s, t]` when
`x ≤ x_k ω` and `μ {ω | D k ω = x_k k ω} = 0` for all `k ∈ [s, t]`. -/
theorem empGradInterval_censoredSubgrad_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D x_k : ℕ → Ω → ℝ} (h b : ℝ) {s t : ℕ} {x : ℝ}
    (hle : ∀ k ∈ Finset.Icc s t, ∀ ω, x ≤ x_k k ω)
    (hnull : ∀ k ∈ Finset.Icc s t, μ {ω | D k ω = x_k k ω} = 0) :
    (fun ω ↦ ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t,
        censoredSubgrad h b (x_k k ω) (min (x_k k ω) (D k ω)) x) =ᵐ[μ]
      (fun ω ↦ empGradInterval (newsvendorSubgrad h b) (fun k ↦ D k ω) s t x) := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc s t, D k ω ≠ x_k k ω :=
    (ae_ball_iff (Finset.countable_toSet (Finset.Icc s t))).mpr fun k hk ↦
      ae_iff.mpr (by simpa [Set.compl_def] using hnull k hk)
  refine hall.mono fun ω hω ↦ ?_
  dsimp only
  rw [empGradInterval_def, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [censoredSubgrad_def, newsvendorSubgrad_def,
    censoredContInd_eq_of_ne (hle k hk ω) (hω k hk)]

/-- Discrete censored demand indicator on `x ≤ x_t` using the censored observation `d_hat` and
lost-sale indicator `lostSale`. -/
def censoredDiscreteInd (x_t d_hat : ℝ) (lostSale : Bool) (x : ℝ) : ℝ :=
  if d_hat < x_t then (if d_hat ≤ x then 1 else 0)
  else if x = x_t then (if lostSale then 0 else 1) else 0

theorem censoredDiscreteInd_def (x_t d_hat : ℝ) (lostSale : Bool) (x : ℝ) :
    censoredDiscreteInd x_t d_hat lostSale x =
      if d_hat < x_t then (if d_hat ≤ x then 1 else 0)
      else if x = x_t then (if lostSale then 0 else 1) else 0 := rfl

/-- Discrete censored subgradient simulator
`(h + b) · censoredDiscreteInd x_t d_hat lostSale x - b`. -/
def censoredDiscreteSubgrad (h b x_t d_hat : ℝ) (lostSale : Bool) (x : ℝ) : ℝ :=
  (h + b) * censoredDiscreteInd x_t d_hat lostSale x - b

theorem censoredDiscreteSubgrad_def (h b x_t d_hat : ℝ) (lostSale : Bool) (x : ℝ) :
    censoredDiscreteSubgrad h b x_t d_hat lostSale x =
      (h + b) * censoredDiscreteInd x_t d_hat lostSale x - b := rfl

attribute [local instance] Classical.propDecidable in
/-- Discrete censored indicator recovery for `x ≤ x_t` when `lostSale = decide (x_t < d)`. -/
theorem censoredDiscreteInd_eq_of_le {x_t d x : ℝ} {lostSale : Bool} (hx : x ≤ x_t)
    (hlost : lostSale = decide (x_t < d)) :
    censoredDiscreteInd x_t (min x_t d) lostSale x = if d ≤ x then 1 else 0 := by
  rw [censoredDiscreteInd_def]
  exact (censoredInd_discrete_eq hx lostSale (by simp [hlost])).symm

attribute [local instance] Classical.propDecidable in
/-- Discrete censored subgradient recovery for `x ≤ x_t` when `lostSale = decide (x_t < d)`. -/
theorem censoredDiscreteSubgrad_eq_of_le {h b x_t d x : ℝ} {lostSale : Bool} (hx : x ≤ x_t)
    (hlost : lostSale = decide (x_t < d)) :
    censoredDiscreteSubgrad h b x_t (min x_t d) lostSale x = newsvendorSubgrad h b x d := by
  rw [censoredDiscreteSubgrad_def, newsvendorSubgrad_def, censoredDiscreteInd_eq_of_le hx hlost]

/-- Simulated interval empirical CDF over `[s, t]` computed from observed order and
censored-demand histories `(x, dHat)`. -/
def simCdfInterval (x dHat : ℕ → ℝ) (s t : ℕ) (y : ℝ) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, censoredContInd (x k) (dHat k) y

theorem simCdfInterval_def (x dHat : ℕ → ℝ) (s t : ℕ) (y : ℝ) :
    simCdfInterval x dHat s t y =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, censoredContInd (x k) (dHat k) y := rfl

/-- Simulated interval empirical newsvendor gradient over `[s, t]` computed from observed order
and censored-demand histories `(x, dHat)`. -/
def simGradInterval (h b : ℝ) (x dHat : ℕ → ℝ) (s t : ℕ) (y : ℝ) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s t, censoredSubgrad h b (x k) (dHat k) y

theorem simGradInterval_def (h b : ℝ) (x dHat : ℕ → ℝ) (s t : ℕ) (y : ℝ) :
    simGradInterval h b x dHat s t y =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ *
        ∑ k ∈ Finset.Icc s t, censoredSubgrad h b (x k) (dHat k) y := rfl

/-- Restricted two-interval simulated Kolmogorov-Smirnov discrepancy over `[0, u]` computed from
observed histories `(x, dHat)`. -/
def simKsDiffOn (x dHat : ℕ → ℝ) (u : ℝ) (s₁ t₁ s₂ t₂ : ℕ) : ℝ :=
  sSup ((fun y : ℝ ↦ |simCdfInterval x dHat s₁ t₁ y - simCdfInterval x dHat s₂ t₂ y|) ''
    Set.Icc 0 u)

theorem simKsDiffOn_def (x dHat : ℕ → ℝ) (u : ℝ) (s₁ t₁ s₂ t₂ : ℕ) :
    simKsDiffOn x dHat u s₁ t₁ s₂ t₂ =
      sSup ((fun y : ℝ ↦ |simCdfInterval x dHat s₁ t₁ y - simCdfInterval x dHat s₂ t₂ y|) ''
        Set.Icc 0 u) := rfl

/-- Discrete lost-sale simulated interval empirical CDF over `[s, t]` computed from `(x, dHat)`
and `lostSale`. -/
def lostSaleCdfInterval (x dHat : ℕ → ℝ) (lostSale : ℕ → Bool) (s t : ℕ) (y : ℝ) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ *
    ∑ k ∈ Finset.Icc s t, censoredDiscreteInd (x k) (dHat k) (lostSale k) y

theorem lostSaleCdfInterval_def (x dHat : ℕ → ℝ) (lostSale : ℕ → Bool) (s t : ℕ) (y : ℝ) :
    lostSaleCdfInterval x dHat lostSale s t y =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ *
        ∑ k ∈ Finset.Icc s t, censoredDiscreteInd (x k) (dHat k) (lostSale k) y := rfl

/-- Discrete lost-sale simulated interval empirical newsvendor gradient over `[s, t]` computed
from `(x, dHat)` and `lostSale`. -/
def lostSaleGradInterval (h b : ℝ) (x dHat : ℕ → ℝ) (lostSale : ℕ → Bool)
    (s t : ℕ) (y : ℝ) : ℝ :=
  ((t - s + 1 : ℕ) : ℝ)⁻¹ *
    ∑ k ∈ Finset.Icc s t, censoredDiscreteSubgrad h b (x k) (dHat k) (lostSale k) y

theorem lostSaleGradInterval_def (h b : ℝ) (x dHat : ℕ → ℝ) (lostSale : ℕ → Bool)
    (s t : ℕ) (y : ℝ) :
    lostSaleGradInterval h b x dHat lostSale s t y =
      ((t - s + 1 : ℕ) : ℝ)⁻¹ *
        ∑ k ∈ Finset.Icc s t, censoredDiscreteSubgrad h b (x k) (dHat k) (lostSale k) y := rfl

/-- Discrete lost-sale restricted two-interval Kolmogorov-Smirnov discrepancy over `[0, u]`
computed from `(x, dHat)` and `lostSale`. -/
def lostSaleKsDiffOn (x dHat : ℕ → ℝ) (lostSale : ℕ → Bool) (u : ℝ) (s₁ t₁ s₂ t₂ : ℕ) : ℝ :=
  sSup ((fun y : ℝ ↦
    |lostSaleCdfInterval x dHat lostSale s₁ t₁ y -
      lostSaleCdfInterval x dHat lostSale s₂ t₂ y|) '' Set.Icc 0 u)

theorem lostSaleKsDiffOn_def (x dHat : ℕ → ℝ) (lostSale : ℕ → Bool)
    (u : ℝ) (s₁ t₁ s₂ t₂ : ℕ) :
    lostSaleKsDiffOn x dHat lostSale u s₁ t₁ s₂ t₂ =
      sSup ((fun y : ℝ ↦
        |lostSaleCdfInterval x dHat lostSale s₁ t₁ y -
          lostSaleCdfInterval x dHat lostSale s₂ t₂ y|) '' Set.Icc 0 u) := rfl

/-- Pointwise equivalence between `simCdfInterval` and `empCdfInterval` when `y ≤ x k`,
`D k ≠ x k`, and `dHat k = min (x k) (D k)` on `[s, t]`. -/
theorem simCdfInterval_eq_empCdfInterval_of_ne {x dHat D : ℕ → ℝ} {s t : ℕ} {y : ℝ}
    (hle : ∀ k ∈ Finset.Icc s t, y ≤ x k)
    (hne : ∀ k ∈ Finset.Icc s t, D k ≠ x k)
    (hd : ∀ k ∈ Finset.Icc s t, dHat k = min (x k) (D k)) :
    simCdfInterval x dHat s t y = empCdfInterval D s t y := by
  rw [simCdfInterval_def, empCdfInterval_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hd k hk, censoredContInd_eq_of_ne (hle k hk) (hne k hk)]

/-- Pointwise equivalence between `simGradInterval` and `empGradInterval` when `y ≤ x k`,
`D k ≠ x k`, and `dHat k = min (x k) (D k)` on `[s, t]`. -/
theorem simGradInterval_eq_empGradInterval_of_ne {h b : ℝ} {x dHat D : ℕ → ℝ} {s t : ℕ} {y : ℝ}
    (hle : ∀ k ∈ Finset.Icc s t, y ≤ x k)
    (hne : ∀ k ∈ Finset.Icc s t, D k ≠ x k)
    (hd : ∀ k ∈ Finset.Icc s t, dHat k = min (x k) (D k)) :
    simGradInterval h b x dHat s t y = empGradInterval (newsvendorSubgrad h b) D s t y := by
  rw [simGradInterval_def, empGradInterval_def, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [censoredSubgrad_def, newsvendorSubgrad_def, hd k hk,
    censoredContInd_eq_of_ne (hle k hk) (hne k hk)]

/-- Pointwise equivalence between `simKsDiffOn` and `empKsDiffOn` over `[0, u]` when
`u ≤ x k`, `D k ≠ x k`, and `dHat k = min (x k) (D k)` on `[s₁, t₁] ∪ [s₂, t₂]`. -/
theorem simKsDiffOn_eq_empKsDiffOn_of_ne {x dHat D : ℕ → ℝ} {u : ℝ} {s₁ t₁ s₂ t₂ : ℕ}
    (_hu : 0 ≤ u)
    (hcond : ∀ k ∈ Finset.Icc s₁ t₁ ∪ Finset.Icc s₂ t₂,
      u ≤ x k ∧ D k ≠ x k ∧ dHat k = min (x k) (D k)) :
    simKsDiffOn x dHat u s₁ t₁ s₂ t₂ = empKsDiffOn D u s₁ t₁ s₂ t₂ := by
  rw [simKsDiffOn_def, empKsDiffOn_def]
  congr 1
  refine Set.image_congr fun y hy ↦ ?_
  have h1 : simCdfInterval x dHat s₁ t₁ y = empCdfInterval D s₁ t₁ y :=
    simCdfInterval_eq_empCdfInterval_of_ne
      (fun k hk ↦ hy.2.trans (hcond k (Finset.mem_union_left _ hk)).1)
      (fun k hk ↦ (hcond k (Finset.mem_union_left _ hk)).2.1)
      (fun k hk ↦ (hcond k (Finset.mem_union_left _ hk)).2.2)
  have h2 : simCdfInterval x dHat s₂ t₂ y = empCdfInterval D s₂ t₂ y :=
    simCdfInterval_eq_empCdfInterval_of_ne
      (fun k hk ↦ hy.2.trans (hcond k (Finset.mem_union_right _ hk)).1)
      (fun k hk ↦ (hcond k (Finset.mem_union_right _ hk)).2.1)
      (fun k hk ↦ (hcond k (Finset.mem_union_right _ hk)).2.2)
  rw [h1, h2]

/-- Interval-level a.e. equivalence between `simKsDiffOn` and `empKsDiffOn` over `[0, u]` when
`u ≤ x_k k ω` and `μ {ω | D k ω = x_k k ω} = 0` for all `k ∈ [s₁, t₁] ∪ [s₂, t₂]`. -/
theorem empKsDiffOn_censoredCont_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D x_k : ℕ → Ω → ℝ} {s₁ t₁ s₂ t₂ : ℕ} {u : ℝ}
    (hle : ∀ k ∈ Finset.Icc s₁ t₁ ∪ Finset.Icc s₂ t₂, ∀ ω, u ≤ x_k k ω)
    (hnull : ∀ k ∈ Finset.Icc s₁ t₁ ∪ Finset.Icc s₂ t₂, μ {ω | D k ω = x_k k ω} = 0) :
    (fun ω ↦ simKsDiffOn (fun k ↦ x_k k ω) (fun k ↦ min (x_k k ω) (D k ω))
        u s₁ t₁ s₂ t₂) =ᵐ[μ]
      (fun ω ↦ empKsDiffOn (fun k ↦ D k ω) u s₁ t₁ s₂ t₂) := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc s₁ t₁ ∪ Finset.Icc s₂ t₂, D k ω ≠ x_k k ω :=
    (ae_ball_iff (Finset.countable_toSet (Finset.Icc s₁ t₁ ∪ Finset.Icc s₂ t₂))).mpr fun k hk ↦
      ae_iff.mpr (by simpa [Set.compl_def] using hnull k hk)
  refine hall.mono fun ω hω ↦ ?_
  dsimp only
  rcases le_or_gt 0 u with hu | hu
  · exact simKsDiffOn_eq_empKsDiffOn_of_ne hu fun k hk ↦ ⟨hle k hk ω, hω k hk, rfl⟩
  · simp [simKsDiffOn_def, empKsDiffOn_def, Set.Icc_eq_empty_of_lt hu]

attribute [local instance] Classical.propDecidable in
/-- Pointwise equivalence between `lostSaleCdfInterval` and `empCdfInterval` when `y ≤ x k`,
`dHat k = min (x k) (D k)`, and `lostSale k = decide (x k < D k)` on `[s, t]`. -/
theorem lostSaleCdfInterval_eq_empCdfInterval_of_le {x dHat D : ℕ → ℝ}
    {lostSale : ℕ → Bool} {s t : ℕ} {y : ℝ}
    (hle : ∀ k ∈ Finset.Icc s t, y ≤ x k)
    (hd : ∀ k ∈ Finset.Icc s t, dHat k = min (x k) (D k))
    (hlost : ∀ k ∈ Finset.Icc s t, lostSale k = decide (x k < D k)) :
    lostSaleCdfInterval x dHat lostSale s t y = empCdfInterval D s t y := by
  rw [lostSaleCdfInterval_def, empCdfInterval_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hd k hk, censoredDiscreteInd_eq_of_le (hle k hk) (hlost k hk)]

attribute [local instance] Classical.propDecidable in
/-- Pointwise equivalence between `lostSaleGradInterval` and `empGradInterval` when `y ≤ x k`,
`dHat k = min (x k) (D k)`, and `lostSale k = decide (x k < D k)` on `[s, t]`. -/
theorem lostSaleGradInterval_eq_empGradInterval_of_le {h b : ℝ} {x dHat D : ℕ → ℝ}
    {lostSale : ℕ → Bool} {s t : ℕ} {y : ℝ}
    (hle : ∀ k ∈ Finset.Icc s t, y ≤ x k)
    (hd : ∀ k ∈ Finset.Icc s t, dHat k = min (x k) (D k))
    (hlost : ∀ k ∈ Finset.Icc s t, lostSale k = decide (x k < D k)) :
    lostSaleGradInterval h b x dHat lostSale s t y =
      empGradInterval (newsvendorSubgrad h b) D s t y := by
  rw [lostSaleGradInterval_def, empGradInterval_def, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hd k hk, censoredDiscreteSubgrad_eq_of_le (hle k hk) (hlost k hk)]

attribute [local instance] Classical.propDecidable in
/-- Pointwise equivalence between `lostSaleKsDiffOn` and `empKsDiffOn` over `[0, u]` when
`u ≤ x k`, `dHat k = min (x k) (D k)`, and `lostSale k = decide (x k < D k)` on
`[s₁, t₁] ∪ [s₂, t₂]`. -/
theorem lostSaleKsDiffOn_eq_empKsDiffOn_of_le {x dHat D : ℕ → ℝ}
    {lostSale : ℕ → Bool} {u : ℝ} {s₁ t₁ s₂ t₂ : ℕ}
    (hle : ∀ k ∈ Finset.Icc s₁ t₁ ∪ Finset.Icc s₂ t₂, u ≤ x k)
    (hd : ∀ k ∈ Finset.Icc s₁ t₁ ∪ Finset.Icc s₂ t₂, dHat k = min (x k) (D k))
    (hlost : ∀ k ∈ Finset.Icc s₁ t₁ ∪ Finset.Icc s₂ t₂, lostSale k = decide (x k < D k)) :
    lostSaleKsDiffOn x dHat lostSale u s₁ t₁ s₂ t₂ = empKsDiffOn D u s₁ t₁ s₂ t₂ := by
  rw [lostSaleKsDiffOn_def, empKsDiffOn_def]
  congr 1
  refine Set.image_congr fun y hy ↦ ?_
  rw [lostSaleCdfInterval_eq_empCdfInterval_of_le
      (fun k hk ↦ hy.2.trans (hle k (Finset.mem_union_left _ hk)))
      (fun k hk ↦ hd k (Finset.mem_union_left _ hk))
      (fun k hk ↦ hlost k (Finset.mem_union_left _ hk)),
    lostSaleCdfInterval_eq_empCdfInterval_of_le
      (fun k hk ↦ hy.2.trans (hle k (Finset.mem_union_right _ hk)))
      (fun k hk ↦ hd k (Finset.mem_union_right _ hk))
      (fun k hk ↦ hlost k (Finset.mem_union_right _ hk))]

end CensoredSimulation

/-! ### 2. Shared Epoch-Partition Helpers, Active Sets, and Raw Algorithm 2 (`alg2Raw`) -/
section SharedEpochHelpers
/-- Contiguous interval partition of `[0, T)` generated by an epoch-start sequence `startFn`. -/
noncomputable def mkEpochPartition (T : ℕ) (startFn : ℕ → ℕ)
    (hle : ∀ t, startFn t ≤ t) : IntervalPartition T := by
  classical
  let B : Finset ℕ := insert 0 (insert T ((Finset.range T).image startFn))
  have hpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨0, Finset.mem_insert_self 0 _⟩
  exact
    { numParts := B.card - 1
      bounds := fun i ↦ B.orderEmbOfFin rfl (i.cast (Nat.sub_add_cancel hpos))
      bounds_zero := by
        obtain ⟨j, hj⟩ : (0 : ℕ) ∈ Set.range (B.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; simp [B]
        exact Nat.eq_zero_of_le_zero (((B.orderEmbOfFin rfl).monotone (Nat.zero_le j)).trans hj.le)
      bounds_last := by
        have hBle : ∀ b ∈ B, b ≤ T := fun b hb ↦ by
          simp only [B, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hb
          rcases hb with rfl | rfl | ⟨t, ht, rfl⟩ <;> [exact Nat.zero_le T; exact le_rfl;
            exact (hle t).trans ht.le]
        obtain ⟨j, hj⟩ : T ∈ Set.range (B.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; simp [B]
        exact le_antisymm (hBle _ (Finset.orderEmbOfFin_mem B rfl _)) (hj ▸ (B.orderEmbOfFin rfl
          ).monotone (show j ≤ (Fin.last (B.card - 1)).cast _ from Nat.le_sub_one_of_lt j.isLt))
      strictMono_bounds := fun _ _ hij ↦ (B.orderEmbOfFin rfl).strictMono (by simpa using hij) }
lemma mem_range_mkEpochPartition_iff {T : ℕ} {startFn : ℕ → ℕ}
    {hle : ∀ t, startFn t ≤ t} {x : ℕ} :
    x ∈ Set.range (mkEpochPartition T startFn hle).bounds ↔
      x = 0 ∨ x = T ∨ ∃ t < T, startFn t = x := by
  classical
  let B : Finset ℕ := insert 0 (insert T ((Finset.range T).image startFn))
  suffices Set.range (mkEpochPartition T startFn hle).bounds = (B : Set ℕ) by
    rw [this]; simp [B]
  ext y; refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem B rfl _, fun hy ↦ ?_⟩
  rw [← Finset.range_orderEmbOfFin (s := B) rfl] at hy; obtain ⟨j, rfl⟩ := hy
  exact ⟨j.cast (Nat.sub_add_cancel (Finset.one_le_card.mpr
    ⟨0, Finset.mem_insert_self 0 _⟩)).symm, congrArg (B.orderEmbOfFin rfl) (by ext; rfl)⟩

lemma notMem_range_mkEpochPartition_of_between {T : ℕ} {startFn : ℕ → ℕ}
    {hle : ∀ t, startFn t ≤ t}
    (k : Fin (mkEpochPartition T startFn hle).numParts) {x : ℕ}
    (h1 : (mkEpochPartition T startFn hle).partStart k < x)
    (h2 : x < (mkEpochPartition T startFn hle).partEnd k) :
    x ∉ Set.range (mkEpochPartition T startFn hle).bounds := fun ⟨j, hj⟩ ↦ by
  have hm := (mkEpochPartition T startFn hle).strictMono_bounds.monotone
  have hlt : k.castSucc < j ∧ j < k.succ := ⟨lt_of_not_ge fun h ↦ not_le_of_gt h1 (hj ▸ hm h),
    lt_of_not_ge fun h ↦ not_le_of_gt h2 (hj ▸ hm h)⟩
  change k.val < j.val ∧ j.val < k.val + 1 at hlt; omega

lemma startFn_eq_self_of_mem_range {T : ℕ} {startFn : ℕ → ℕ} (h0 : startFn 0 = 0)
    {hle : ∀ t, startFn t ≤ t} (hidemp : ∀ t, startFn (startFn t) = startFn t) {b : ℕ}
    (hb : b ∈ Set.range (mkEpochPartition T startFn hle).bounds) (hbT : b < T) :
    startFn b = b := by
  rcases mem_range_mkEpochPartition_iff.mp hb with rfl | rfl | ⟨u, _, rfl⟩ <;>
    first | exact h0 | exact absurd hbT (lt_irrefl _) | exact hidemp u

lemma startFn_eq_partStart_of_mk {T : ℕ} {startFn : ℕ → ℕ} (h0 : startFn 0 = 0)
    {hle : ∀ t, startFn t ≤ t} (hmono : Monotone startFn)
    (hidemp : ∀ t, startFn (startFn t) = startFn t)
    (k : Fin (mkEpochPartition T startFn hle).numParts) {t : ℕ}
    (ht1 : (mkEpochPartition T startFn hle).partStart k ≤ t)
    (ht2 : t < (mkEpochPartition T startFn hle).partEnd k) :
    startFn t = (mkEpochPartition T startFn hle).partStart k := by
  have hpart : startFn ((mkEpochPartition T startFn hle).partStart k) =
      (mkEpochPartition T startFn hle).partStart k :=
    startFn_eq_self_of_mem_range h0 hidemp ⟨k.castSucc, rfl⟩
      ((mkEpochPartition T startFn hle).partStart_lt k)
  exact (eq_or_lt_of_le (hpart ▸ hmono ht1)).elim Eq.symm fun hlt ↦
    False.elim (notMem_range_mkEpochPartition_of_between k hlt
      ((hle t).trans_lt ht2) (mem_range_mkEpochPartition_iff.mpr
        (Or.inr (Or.inr ⟨t, ht2.trans_le ((mkEpochPartition T startFn hle).partEnd_le k), rfl⟩))))

lemma startFn_partEnd_eq_self_of_mk {T : ℕ} {startFn : ℕ → ℕ} (h0 : startFn 0 = 0)
    {hle : ∀ t, startFn t ≤ t} (hidemp : ∀ t, startFn (startFn t) = startFn t)
    (k : Fin (mkEpochPartition T startFn hle).numParts)
    (hk : k.val + 1 < (mkEpochPartition T startFn hle).numParts) :
    startFn ((mkEpochPartition T startFn hle).partEnd k) =
      (mkEpochPartition T startFn hle).partEnd k :=
  startFn_eq_self_of_mem_range h0 hidemp ⟨k.succ, rfl⟩ (by
    simpa [IntervalPartition.partEnd_def, (mkEpochPartition T startFn hle).bounds_last] using
      (mkEpochPartition T startFn hle).strictMono_bounds
        (show k.succ < Fin.last (mkEpochPartition T startFn hle).numParts from hk))

lemma monotone_of_step {f : ℕ → ℕ} (hle : ∀ t, f t ≤ t)
    (hstep : ∀ t, f (t + 1) = t + 1 ∨ f (t + 1) = f t) : Monotone f := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rcases hstep m with h1 | h2
    · exact ih.trans ((hle m).trans (by omega))
    · rwa [h2]

lemma idemp_of_step {f : ℕ → ℕ} (hle : ∀ t, f t ≤ t)
    (hstep : ∀ t, f (t + 1) = t + 1 ∨ f (t + 1) = f t) : ∀ t, f (f t) = f t := by
  intro t; induction t with
  | zero => have h0 : f 0 = 0 := Nat.eq_zero_of_le_zero (hle 0); simp [h0]
  | succ m ih =>
    rcases hstep m with h1 | h2
    · rw [h1, h1]
    · rw [h2, ih]

lemma mkEpochPartition_numParts_congr {T : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ t, f t ≤ t) (hg : ∀ t, g t ≤ t) (heq : ∀ t < T, f t = g t) :
    (mkEpochPartition T f hf).numParts = (mkEpochPartition T g hg).numParts := by
  classical
  have hB : insert 0 (insert T ((Finset.range T).image f)) =
      insert 0 (insert T ((Finset.range T).image g)) := by
    congr 2; exact Finset.image_congr fun t ht ↦ heq t (Finset.mem_range.mp ht)
  dsimp only [mkEpochPartition]; rw [hB]

end SharedEpochHelpers

section ActiveSetAndRawAlg2

/-- Active candidate set `X_t ⊆ [0, xBar]` maintained within an epoch starting at `l` by eliminating
points whose empirical newsvendor gradient exceeds `2 (h + b) √(log(2 T^2 / δ) / (k - l + 1))`
for `l ≤ k < t`. -/
def alg2ActiveSet (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (l : ℕ) : ℕ → Set ℝ
  | 0 => Set.Icc 0 xBar
  | t + 1 =>
      if t < l then Set.Icc 0 xBar
      else {y ∈ alg2ActiveSet T xBar h b δ D l t |
        empGradInterval (newsvendorSubgrad h b) D l t y ≤
          2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))}

@[simp]
lemma alg2ActiveSet_zero (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (l : ℕ) :
    alg2ActiveSet T xBar h b δ D l 0 = Set.Icc 0 xBar := rfl

lemma alg2ActiveSet_of_le {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {l t : ℕ} (htl : t ≤ l) :
    alg2ActiveSet T xBar h b δ D l t = Set.Icc 0 xBar := by
  cases t with
  | zero => rfl
  | succ m => simp [alg2ActiveSet, (by omega : m < l)]

lemma alg2ActiveSet_succ_of_ge {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {l t : ℕ}
    (hlt : l ≤ t) :
    alg2ActiveSet T xBar h b δ D l (t + 1) =
      {y ∈ alg2ActiveSet T xBar h b δ D l t |
        empGradInterval (newsvendorSubgrad h b) D l t y ≤
          2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))} := by
  simp [alg2ActiveSet, not_lt.mpr hlt]

lemma alg2ActiveSet_subset_Icc (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (l t : ℕ) :
    alg2ActiveSet T xBar h b δ D l t ⊆ Set.Icc 0 xBar := by
  induction t with
  | zero => exact Subset.rfl
  | succ m ih =>
    by_cases hml : m < l
    · simp [alg2ActiveSet, hml]
    · rw [alg2ActiveSet_succ_of_ge (not_lt.mp hml)]; exact fun _ hy ↦ ih hy.1

lemma alg2ActiveSet_antitone {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {l s t : ℕ}
    (hst : s ≤ t) :
    alg2ActiveSet T xBar h b δ D l t ⊆ alg2ActiveSet T xBar h b δ D l s := by
  induction t, hst using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m hsm ih =>
    by_cases hml : m < l
    · rw [alg2ActiveSet_of_le (by omega : m + 1 ≤ l), alg2ActiveSet_of_le (by omega : s ≤ l)]
    · rw [alg2ActiveSet_succ_of_ge (not_lt.mp hml)]; exact fun _ hy ↦ ih hy.1

lemma mem_alg2ActiveSet_iff {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {l t : ℕ} {y : ℝ} :
    y ∈ alg2ActiveSet T xBar h b δ D l t ↔
      y ∈ Set.Icc 0 xBar ∧ ∀ k ∈ Finset.Ico l t,
        empGradInterval (newsvendorSubgrad h b) D l k y ≤
          2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((k - l + 1 : ℕ) : ℝ)) := by
  induction t with
  | zero => simp [alg2ActiveSet]
  | succ m ih =>
    by_cases hml : m < l
    · simp [alg2ActiveSet, hml, (by omega : m + 1 ≤ l)]
    · have hlm : l ≤ m := not_lt.mp hml
      have hico : Finset.Ico l (m + 1) = insert m (Finset.Ico l m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [alg2ActiveSet_succ_of_ge hlm, Set.mem_ofPred_eq, ih, hico]
      constructor
      · rintro ⟨⟨hy0, hy_prev⟩, hym⟩
        refine ⟨hy0, fun k hk ↦ ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hym
        · exact hy_prev k hk'
      · rintro ⟨hy0, hy_all⟩
        exact ⟨⟨hy0, fun k hk ↦ hy_all k (Finset.mem_insert_of_mem hk)⟩,
          hy_all m (Finset.mem_insert_self m _)⟩

lemma alg2ActiveSet_downward {T : ℕ} {xBar h b δ : ℝ} (hhb : 0 ≤ h + b) {D : ℕ → ℝ}
    {l t : ℕ} {x y : ℝ} (hx : x ∈ alg2ActiveSet T xBar h b δ D l t) (hy0 : 0 ≤ y) (hyx : y ≤ x) :
    y ∈ alg2ActiveSet T xBar h b δ D l t := by
  rw [mem_alg2ActiveSet_iff] at hx ⊢
  refine ⟨⟨hy0, hyx.trans hx.1.2⟩, fun k hk ↦ (le_trans ?_ (hx.2 k hk))⟩
  have hlk : l ≤ k := (Finset.mem_Ico.mp hk).1
  have hcdf_mono : empCdfInterval D l k y ≤ empCdfInterval D l k x := by
    rw [empCdfInterval_def, empCdfInterval_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    by_cases hdy : D j ≤ y
    · simp [hdy, hdy.trans hyx]
    · by_cases hdx : D j ≤ x <;> simp [hdy, hdx]
  rw [empGradInterval_newsvendorSubgrad h b D hlk, empGradInterval_newsvendorSubgrad h b D hlk]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hcdf_mono hhb) b

lemma sSup_alg2ActiveSet_mem_Icc {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ}
    {l t : ℕ} (hne : (alg2ActiveSet T xBar h b δ D l t).Nonempty) :
    sSup (alg2ActiveSet T xBar h b δ D l t) ∈ Set.Icc 0 xBar := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hsub := alg2ActiveSet_subset_Icc T xBar h b δ D l t
  have hbdd : BddAbove (alg2ActiveSet T xBar h b δ D l t) := ⟨xBar, fun _ hy ↦ (hsub hy).2⟩
  exact ⟨(hsub hy₀).1.trans (le_csSup hbdd hy₀), csSup_le ⟨y₀, hy₀⟩ fun _ hy ↦ (hsub hy).2⟩

/-- Recursive state `(epochStart, activeSet)` of literal Algorithm 2 (`\label{alg:saacensored}`). -/
def alg2RawState (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) : ℕ → ℕ × Set ℝ
  | 0 => (0, Set.Icc 0 xBar)
  | t + 1 =>
      let (l, X) := alg2RawState T xBar h b δ D t
      let x := sSup X
      let X' := {y ∈ X | empGradInterval (newsvendorSubgrad h b) D l t y ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))}
      if X' = ∅ ∨ (l < t ∧ ∃ s ∈ Finset.Icc l t,
          detectThreshold T δ (t - l) (t - s + 1) < empKsDiffOn D x l (t - 1) s t) then
        (t + 1, Set.Icc 0 xBar)
      else
        (l, X')

/-- Current epoch start index `l_t` of literal Algorithm 2 (`\label{alg:saacensored}`). -/
def alg2RawEpochStart (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) : ℕ :=
  (alg2RawState T xBar h b δ D t).1

/-- Current active set `X_t` of literal Algorithm 2 (`\label{alg:saacensored}`). -/
def alg2RawActiveSet (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) : Set ℝ :=
  (alg2RawState T xBar h b δ D t).2

/-- Order quantity `x_t = sSup X_t` produced by literal Algorithm 2 (`\label{alg:saacensored}`). -/
def alg2RawDecision (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) : ℝ :=
  sSup (alg2RawActiveSet T xBar h b δ D t)

lemma alg2RawDecision_def (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RawDecision T xBar h b δ D t = sSup (alg2RawActiveSet T xBar h b δ D t) := rfl

/-- Restart trigger predicate at step `t` for literal Algorithm 2 (`\label{alg:saacensored}`). -/
def alg2RawRestartAt (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) : Prop :=
  let l := alg2RawEpochStart T xBar h b δ D t
  let X := alg2RawActiveSet T xBar h b δ D t
  let x := sSup X
  let X' := {y ∈ X | empGradInterval (newsvendorSubgrad h b) D l t y ≤
    2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))}
  X' = ∅ ∨ (l < t ∧ ∃ s ∈ Finset.Icc l t,
    detectThreshold T δ (t - l) (t - s + 1) < empKsDiffOn D x l (t - 1) s t)

lemma alg2RawRestartAt_iff (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RawRestartAt T xBar h b δ D t ↔
      {y ∈ alg2RawActiveSet T xBar h b δ D t | empGradInterval (newsvendorSubgrad h b) D
          (alg2RawEpochStart T xBar h b δ D t) t y ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
          ((t - alg2RawEpochStart T xBar h b δ D t + 1 : ℕ) : ℝ))} = ∅ ∨
      (alg2RawEpochStart T xBar h b δ D t < t ∧
        ∃ s ∈ Finset.Icc (alg2RawEpochStart T xBar h b δ D t) t,
          detectThreshold T δ (t - alg2RawEpochStart T xBar h b δ D t) (t - s + 1) <
            empKsDiffOn D (sSup (alg2RawActiveSet T xBar h b δ D t))
              (alg2RawEpochStart T xBar h b δ D t) (t - 1) s t) := Iff.rfl

attribute [local instance] Classical.propDecidable in
lemma alg2RawEpochStart_succ (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RawEpochStart T xBar h b δ D (t + 1) =
      if alg2RawRestartAt T xBar h b δ D t then t + 1
      else alg2RawEpochStart T xBar h b δ D t := by
  dsimp only [alg2RawEpochStart, alg2RawRestartAt, alg2RawActiveSet, alg2RawState]
  split_ifs with h1 <;> simp_all

lemma alg2RawEpochStart_le (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RawEpochStart T xBar h b δ D t ≤ t := by
  classical
  induction t with
  | zero => simp [alg2RawEpochStart, alg2RawState]
  | succ m ih =>
    rw [alg2RawEpochStart_succ]
    split_ifs <;> omega

lemma alg2RawEpochStart_step (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RawEpochStart T xBar h b δ D (t + 1) = t + 1 ∨
      alg2RawEpochStart T xBar h b δ D (t + 1) = alg2RawEpochStart T xBar h b δ D t := by
  classical
  rw [alg2RawEpochStart_succ]
  split_ifs <;> simp

lemma alg2RawActiveSet_eq (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RawActiveSet T xBar h b δ D t =
      alg2ActiveSet T xBar h b δ D (alg2RawEpochStart T xBar h b δ D t) t := by
  induction t with
  | zero => simp [alg2RawActiveSet, alg2RawState, alg2ActiveSet]
  | succ m ih =>
    have hm_le := alg2RawEpochStart_le T xBar h b δ D m
    dsimp only [alg2RawActiveSet, alg2RawEpochStart, alg2RawState] at ih hm_le ⊢
    split_ifs with hres
    · simp [alg2ActiveSet]
    · simp only [ih, alg2ActiveSet_succ_of_ge hm_le]

/-- Contiguous epoch partition of `[0, T)` induced by literal Algorithm 2. -/
noncomputable def alg2RawEpochPartition (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) :
    IntervalPartition T :=
  mkEpochPartition T (alg2RawEpochStart T xBar h b δ D) (alg2RawEpochStart_le T xBar h b δ D)

private lemma alg2RawEpochStart_mono (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) :
    Monotone (alg2RawEpochStart T xBar h b δ D) :=
  monotone_of_step (alg2RawEpochStart_le T xBar h b δ D)
    (alg2RawEpochStart_step T xBar h b δ D)

private lemma alg2RawEpochStart_idemp (T : ℕ) (xBar h b δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    alg2RawEpochStart T xBar h b δ D (alg2RawEpochStart T xBar h b δ D t) =
      alg2RawEpochStart T xBar h b δ D t :=
  idemp_of_step (alg2RawEpochStart_le T xBar h b δ D)
    (alg2RawEpochStart_step T xBar h b δ D) t

private lemma alg2RawEpochStart_eq_of_between {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ}
    {t k : ℕ} (hk1 : alg2RawEpochStart T xBar h b δ D t ≤ k) (hk2 : k ≤ t) :
    alg2RawEpochStart T xBar h b δ D k = alg2RawEpochStart T xBar h b δ D t := by
  have hmono := alg2RawEpochStart_mono T xBar h b δ D
  refine le_antisymm (hmono hk2) ?_
  calc alg2RawEpochStart T xBar h b δ D t
    _ = alg2RawEpochStart T xBar h b δ D (alg2RawEpochStart T xBar h b δ D t) :=
        (alg2RawEpochStart_idemp T xBar h b δ D t).symm
    _ ≤ alg2RawEpochStart T xBar h b δ D k := hmono hk1

private lemma alg2RawActiveSet_subset_of_between {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ}
    {t k : ℕ} (hk1 : alg2RawEpochStart T xBar h b δ D t ≤ k) (hk2 : k ≤ t) :
    alg2RawActiveSet T xBar h b δ D t ⊆ alg2RawActiveSet T xBar h b δ D k := by
  rw [alg2RawActiveSet_eq, alg2RawActiveSet_eq, alg2RawEpochStart_eq_of_between hk1 hk2]
  exact alg2ActiveSet_antitone hk2

/-- Nonemptiness of the active set `alg2RawActiveSet` whenever `0 ≤ xBar`. -/
lemma alg2RawActiveSet_nonempty {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar)
    (D : ℕ → ℝ) (t : ℕ) : (alg2RawActiveSet T xBar h b δ D t).Nonempty := by
  induction t with
  | zero => exact ⟨0, ⟨le_rfl, hxBar⟩⟩
  | succ m _ =>
    dsimp only [alg2RawActiveSet, alg2RawState]
    split_ifs with hres
    · exact ⟨0, ⟨le_rfl, hxBar⟩⟩
    · push Not at hres; exact hres.1

private lemma le_alg2RawDecision_of_mem_epoch {T : ℕ} {xBar h b δ : ℝ}
    {D : ℕ → ℝ} {t k : ℕ} (hk1 : alg2RawEpochStart T xBar h b δ D t ≤ k) (hk2 : k ≤ t)
    {y : ℝ} (hy : y ∈ alg2RawActiveSet T xBar h b δ D t) :
    y ≤ alg2RawDecision T xBar h b δ D k := by
  rw [alg2RawDecision_def]
  refine le_csSup ⟨xBar, fun z hz ↦ ?_⟩ (alg2RawActiveSet_subset_of_between hk1 hk2 hy)
  rw [alg2RawActiveSet_eq] at hz
  exact (alg2ActiveSet_subset_Icc T xBar h b δ D _ k hz).2

/-- Within any epoch `[l_t, t]`, `alg2RawDecision` is antitone (`x_t ≤ x_k` for `l_t ≤ k ≤ t`). -/
theorem alg2RawDecision_antitone_on_epoch {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar)
    {D : ℕ → ℝ} {t k : ℕ} (hk1 : alg2RawEpochStart T xBar h b δ D t ≤ k) (hk2 : k ≤ t) :
    alg2RawDecision T xBar h b δ D t ≤ alg2RawDecision T xBar h b δ D k := by
  rw [alg2RawDecision_def, alg2RawDecision_def]
  refine csSup_le_csSup ?_ (alg2RawActiveSet_nonempty hxBar D t)
    (alg2RawActiveSet_subset_of_between hk1 hk2)
  refine ⟨xBar, fun z hz ↦ ?_⟩
  rw [alg2RawActiveSet_eq] at hz
  exact (alg2ActiveSet_subset_Icc T xBar h b δ D _ k hz).2

/-- Censored-feedback recursive state `(epochStart, activeSet, xHist, dHatHist)` of literal
Algorithm 2 (`\label{alg:saacensored}`), reading demand strictly via `obs t x_t`. -/
def alg2RawCensoredState (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) :
    ℕ → ℕ × Set ℝ × (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (0, Set.Icc 0 xBar, fun _ ↦ 0, fun _ ↦ 0)
  | t + 1 =>
      let (l, X, xHist, dHatHist) := alg2RawCensoredState T xBar h b δ obs t
      let x := sSup X
      let dHat := obs t x
      let xHist' := fun k ↦ if k = t then x else xHist k
      let dHatHist' := fun k ↦ if k = t then dHat else dHatHist k
      let X' := {y ∈ X | simGradInterval h b xHist' dHatHist' l t y ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - l + 1 : ℕ) : ℝ))}
      if X' = ∅ ∨ (l < t ∧ ∃ s ∈ Finset.Icc l t,
          detectThreshold T δ (t - l) (t - s + 1) <
            simKsDiffOn xHist' dHatHist' x l (t - 1) s t) then
        (t + 1, Set.Icc 0 xBar, xHist', dHatHist')
      else
        (l, X', xHist', dHatHist')

/-- Current epoch start index `l_t` of censored-feedback literal Algorithm 2. -/
def alg2RawCensoredEpochStart (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) (t : ℕ) : ℕ :=
  (alg2RawCensoredState T xBar h b δ obs t).1

/-- Current active set `X_t` of censored-feedback literal Algorithm 2. -/
def alg2RawCensoredActiveSet (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) (t : ℕ) : Set ℝ :=
  (alg2RawCensoredState T xBar h b δ obs t).2.1

/-- Order quantity `x_t = sSup X_t` produced by censored-feedback literal Algorithm 2. -/
def alg2RawCensoredDecision (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) (t : ℕ) : ℝ :=
  sSup (alg2RawCensoredActiveSet T xBar h b δ obs t)

lemma alg2RawCensoredDecision_def (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) (t : ℕ) :
    alg2RawCensoredDecision T xBar h b δ obs t =
      sSup (alg2RawCensoredActiveSet T xBar h b δ obs t) := rfl

lemma alg2RawCensoredEpochStart_le (T : ℕ) (xBar h b δ : ℝ) (obs : ℕ → ℝ → ℝ) (t : ℕ) :
    alg2RawCensoredEpochStart T xBar h b δ obs t ≤ t := by
  classical
  induction t with
  | zero => simp [alg2RawCensoredEpochStart, alg2RawCensoredState]
  | succ m ih =>
    dsimp only [alg2RawCensoredEpochStart, alg2RawCensoredState] at ih ⊢
    split_ifs <;> omega

/-- Contiguous epoch partition of `[0, T)` induced by censored-feedback literal Algorithm 2. -/
noncomputable def alg2RawCensoredEpochPartition (T : ℕ) (xBar h b δ : ℝ)
    (obs : ℕ → ℝ → ℝ) : IntervalPartition T :=
  mkEpochPartition T (alg2RawCensoredEpochStart T xBar h b δ obs)
    (alg2RawCensoredEpochStart_le T xBar h b δ obs)

private lemma alg2RawCensoredState_inv {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} (t : ℕ)
    (hne : ∀ k < t, D k ≠ alg2RawDecision T xBar h b δ D k) :
    (alg2RawCensoredState T xBar h b δ (fun k x ↦ min x (D k)) t).1 =
        alg2RawEpochStart T xBar h b δ D t ∧
      (alg2RawCensoredState T xBar h b δ (fun k x ↦ min x (D k)) t).2.1 =
        alg2RawActiveSet T xBar h b δ D t ∧
      ∀ k < t,
        (alg2RawCensoredState T xBar h b δ (fun k x ↦ min x (D k)) t).2.2.1 k =
          alg2RawDecision T xBar h b δ D k ∧
        (alg2RawCensoredState T xBar h b δ (fun k x ↦ min x (D k)) t).2.2.2 k =
          min (alg2RawDecision T xBar h b δ D k) (D k) := by
  classical
  induction t with
  | zero =>
    simp [alg2RawCensoredState, alg2RawEpochStart, alg2RawActiveSet, alg2RawState]
  | succ m ih =>
    obtain ⟨hl_eq, hX_eq, hHist⟩ := ih fun k hk ↦ hne k (Nat.lt_succ_of_lt hk)
    let st := alg2RawCensoredState T xBar h b δ (fun k x ↦ min x (D k)) m
    let x := sSup st.2.1
    let xHist' := fun k ↦ if k = m then x else st.2.2.1 k
    let dHatHist' := fun k ↦ if k = m then min x (D m) else st.2.2.2 k
    have hx_raw : x = alg2RawDecision T xBar h b δ D m := by
      dsimp only [x, st]; rw [hX_eq, alg2RawDecision_def]
    have hxHist' : ∀ k ≤ m, xHist' k = alg2RawDecision T xBar h b δ D k := fun k hk ↦ by
      dsimp only [xHist', st]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · simp [hx_raw]
      · simp only [hlt.ne, ↓reduceIte]; exact (hHist k hlt).1
    have hdHatHist' : ∀ k ≤ m, dHatHist' k = min (xHist' k) (D k) := fun k hk ↦ by
      dsimp only [dHatHist', xHist', st]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · simp
      · simp only [hlt.ne, ↓reduceIte]; rw [(hHist k hlt).1, (hHist k hlt).2]
    have hHist_succ : ∀ k < m + 1, xHist' k = alg2RawDecision T xBar h b δ D k ∧
        dHatHist' k = min (alg2RawDecision T xBar h b δ D k) (D k) := fun k hk ↦ by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp hk
      exact ⟨hxHist' k hk_le, (hdHatHist' k hk_le).trans (by rw [hxHist' k hk_le])⟩
    let X'_c := {y ∈ st.2.1 | simGradInterval h b xHist' dHatHist' st.1 m y ≤
      2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((m - st.1 + 1 : ℕ) : ℝ))}
    let X'_r := {y ∈ alg2RawActiveSet T xBar h b δ D m |
      empGradInterval (newsvendorSubgrad h b) D (alg2RawEpochStart T xBar h b δ D m) m y ≤
        2 * (h + b) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
          ((m - alg2RawEpochStart T xBar h b δ D m + 1 : ℕ) : ℝ))}
    have hX'_eq : X'_c = X'_r := by
      ext y
      simp only [X'_c, X'_r, Set.mem_ofPred_eq, ← hX_eq, ← hl_eq]
      refine and_congr_right fun hy ↦ ?_
      have hy_raw : y ∈ alg2RawActiveSet T xBar h b δ D m := hX_eq ▸ hy
      have hgrad : simGradInterval h b xHist' dHatHist' st.1 m y =
          empGradInterval (newsvendorSubgrad h b) D st.1 m y :=
        simGradInterval_eq_empGradInterval_of_ne
          (fun k hk ↦ by
            have hk1 : alg2RawEpochStart T xBar h b δ D m ≤ k := hl_eq ▸ (Finset.mem_Icc.mp hk).1
            have hk2 : k ≤ m := (Finset.mem_Icc.mp hk).2
            rw [hxHist' k hk2]
            exact le_alg2RawDecision_of_mem_epoch hk1 hk2 hy_raw)
          (fun k hk ↦ by
            have hk2 : k ≤ m := (Finset.mem_Icc.mp hk).2
            rw [hxHist' k hk2]
            exact hne k (Nat.lt_succ_of_le hk2))
          (fun k hk ↦ hdHatHist' k (Finset.mem_Icc.mp hk).2)
      rw [hgrad]
    have hcond_iff :
        (X'_c = ∅ ∨ (st.1 < m ∧ ∃ s ∈ Finset.Icc st.1 m,
            detectThreshold T δ (m - st.1) (m - s + 1) <
              simKsDiffOn xHist' dHatHist' x st.1 (m - 1) s m)) ↔
          (X'_r = ∅ ∨ (alg2RawEpochStart T xBar h b δ D m < m ∧
            ∃ s ∈ Finset.Icc (alg2RawEpochStart T xBar h b δ D m) m,
              detectThreshold T δ (m - alg2RawEpochStart T xBar h b δ D m) (m - s + 1) <
                empKsDiffOn D (sSup (alg2RawActiveSet T xBar h b δ D m))
                  (alg2RawEpochStart T xBar h b δ D m) (m - 1) s m)) := by
      rcases le_or_gt 0 xBar with hxBar | hxBar
      · have hX_ne : (alg2RawActiveSet T xBar h b δ D m).Nonempty :=
          alg2RawActiveSet_nonempty hxBar D m
        have hx_nn : 0 ≤ x := by
          rw [hx_raw, alg2RawDecision_def]
          obtain ⟨y₀, hy₀⟩ := hX_ne
          have hy₀_icc : y₀ ∈ Set.Icc 0 xBar := by
            rw [alg2RawActiveSet_eq] at hy₀
            exact alg2ActiveSet_subset_Icc T xBar h b δ D _ m hy₀
          refine hy₀_icc.1.trans (le_csSup ⟨xBar, fun z hz ↦ ?_⟩ hy₀)
          rw [alg2RawActiveSet_eq] at hz
          exact (alg2ActiveSet_subset_Icc T xBar h b δ D _ m hz).2
        have hks : ∀ s ∈ Finset.Icc st.1 m,
            simKsDiffOn xHist' dHatHist' x st.1 (m - 1) s m = empKsDiffOn D x st.1 (m - 1) s m :=
          fun s hs ↦ simKsDiffOn_eq_empKsDiffOn_of_ne hx_nn fun k hk ↦ by
            have hk_le : st.1 ≤ k ∧ k ≤ m := by
              rcases Finset.mem_union.mp hk with h1 | h2
              · exact ⟨(Finset.mem_Icc.mp h1).1, (Finset.mem_Icc.mp h1).2.trans (Nat.sub_le _ _)⟩
              · exact ⟨(Finset.mem_Icc.mp hs).1.trans (Finset.mem_Icc.mp h2).1,
                  (Finset.mem_Icc.mp h2).2⟩
            refine ⟨?_, ?_, hdHatHist' k hk_le.2⟩
            · rw [hx_raw, hxHist' k hk_le.2]
              exact alg2RawDecision_antitone_on_epoch hxBar (hl_eq ▸ hk_le.1) hk_le.2
            · rw [hxHist' k hk_le.2]
              exact hne k (Nat.lt_succ_of_le hk_le.2)
        rw [hX'_eq, ← hl_eq, ← hX_eq]
        refine or_congr Iff.rfl
          (and_congr Iff.rfl (exists_congr fun s ↦ and_congr_right fun hs ↦ ?_))
        rw [hks s hs]
      · have hX_emp : alg2RawActiveSet T xBar h b δ D m = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro y hy
          rw [alg2RawActiveSet_eq] at hy
          have hy_icc := alg2ActiveSet_subset_Icc T xBar h b δ D _ m hy
          linarith [hy_icc.1, hy_icc.2]
        have hXr_emp : X'_r = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro y hy
          have : y ∈ alg2RawActiveSet T xBar h b δ D m := hy.1
          rw [hX_emp] at this
          exact this
        have hXc_emp : X'_c = ∅ := hX'_eq.trans hXr_emp
        exact ⟨fun _ ↦ Or.inl hXr_emp, fun _ ↦ Or.inl hXc_emp⟩
    have hif_c : alg2RawCensoredState T xBar h b δ (fun k x ↦ min x (D k)) (m + 1) =
        if X'_c = ∅ ∨ (st.1 < m ∧ ∃ s ∈ Finset.Icc st.1 m,
            detectThreshold T δ (m - st.1) (m - s + 1) <
              simKsDiffOn xHist' dHatHist' x st.1 (m - 1) s m) then
          (m + 1, Set.Icc 0 xBar, xHist', dHatHist') else (st.1, X'_c, xHist', dHatHist') := rfl
    have hif_r : alg2RawState T xBar h b δ D (m + 1) =
        if X'_r = ∅ ∨ (alg2RawEpochStart T xBar h b δ D m < m ∧
            ∃ s ∈ Finset.Icc (alg2RawEpochStart T xBar h b δ D m) m,
              detectThreshold T δ (m - alg2RawEpochStart T xBar h b δ D m) (m - s + 1) <
                empKsDiffOn D (sSup (alg2RawActiveSet T xBar h b δ D m))
                  (alg2RawEpochStart T xBar h b δ D m) (m - 1) s m) then
          (m + 1, Set.Icc 0 xBar) else (alg2RawEpochStart T xBar h b δ D m, X'_r) := rfl
    rw [alg2RawEpochStart, alg2RawActiveSet, hif_c, hif_r]
    by_cases hc :
        X'_c = ∅ ∨ (st.1 < m ∧ ∃ s ∈ Finset.Icc st.1 m,
          detectThreshold T δ (m - st.1) (m - s + 1) <
            simKsDiffOn xHist' dHatHist' x st.1 (m - 1) s m)
    · have hr := hcond_iff.mp hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hr)]
      exact ⟨rfl, rfl, hHist_succ⟩
    · have hr : ¬ (X'_r = ∅ ∨ (alg2RawEpochStart T xBar h b δ D m < m ∧
          ∃ s ∈ Finset.Icc (alg2RawEpochStart T xBar h b δ D m) m,
            detectThreshold T δ (m - alg2RawEpochStart T xBar h b δ D m) (m - s + 1) <
              empKsDiffOn D (sSup (alg2RawActiveSet T xBar h b δ D m))
                (alg2RawEpochStart T xBar h b δ D m) (m - 1) s m)) :=
        fun hr ↦ hc (hcond_iff.mpr hr)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
        ite_eq_right_of_eq_false _ _ (eq_false hr)]
      exact ⟨hl_eq, hX'_eq, hHist_succ⟩

/-- Whenever `D k ≠ alg2RawDecision T xBar h b δ D k` for all `k < t`, censored-feedback literal
Algorithm 2 (`obs k x = min x (D k)`) matches `alg2Raw`'s epoch start and active set at `t`. -/
theorem alg2RawCensored_eq_alg2Raw_of_ne {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {t : ℕ}
    (hne : ∀ k < t, D k ≠ alg2RawDecision T xBar h b δ D k) :
    (alg2RawCensoredState T xBar h b δ (fun k x ↦ min x (D k)) t).1 =
        alg2RawEpochStart T xBar h b δ D t ∧
      (alg2RawCensoredState T xBar h b δ (fun k x ↦ min x (D k)) t).2.1 =
        alg2RawActiveSet T xBar h b δ D t :=
  ⟨(alg2RawCensoredState_inv t hne).1, (alg2RawCensoredState_inv t hne).2.1⟩

/-- Equality of `alg2RawCensoredEpochStart` and `alg2RawEpochStart` when `D k ≠ x_k` for
`k < t`. -/
theorem alg2RawCensoredEpochStart_eq_alg2Raw_of_ne {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {t : ℕ}
    (hne : ∀ k < t, D k ≠ alg2RawDecision T xBar h b δ D k) :
    alg2RawCensoredEpochStart T xBar h b δ (fun k x ↦ min x (D k)) t =
      alg2RawEpochStart T xBar h b δ D t :=
  (alg2RawCensored_eq_alg2Raw_of_ne hne).1

/-- Equality of `alg2RawCensoredActiveSet` and `alg2RawActiveSet` when `D k ≠ x_k` for
`k < t`. -/
theorem alg2RawCensoredActiveSet_eq_alg2Raw_of_ne {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {t : ℕ}
    (hne : ∀ k < t, D k ≠ alg2RawDecision T xBar h b δ D k) :
    alg2RawCensoredActiveSet T xBar h b δ (fun k x ↦ min x (D k)) t =
      alg2RawActiveSet T xBar h b δ D t :=
  (alg2RawCensored_eq_alg2Raw_of_ne hne).2

/-- Equality of `alg2RawCensoredDecision` and `alg2RawDecision` when `D k ≠ x_k` for `k < t`. -/
theorem alg2RawCensoredDecision_eq_alg2Raw_of_ne {T : ℕ} {xBar h b δ : ℝ} {D : ℕ → ℝ} {t : ℕ}
    (hne : ∀ k < t, D k ≠ alg2RawDecision T xBar h b δ D k) :
    alg2RawCensoredDecision T xBar h b δ (fun k x ↦ min x (D k)) t =
      alg2RawDecision T xBar h b δ D t := by
  rw [alg2RawCensoredDecision_def, alg2RawDecision_def,
    alg2RawCensoredActiveSet_eq_alg2Raw_of_ne hne]

end ActiveSetAndRawAlg2

/-! ### 3. Impossibility Counterexamples for Literal Algorithm 2 (`alg2Raw`) -/

section RawAlg2Counterexamples

private lemma log_two_hundred_sq_mul_six_lt :
    Real.log (2 * (200 : ℝ) ^ 2 / ((1 : ℝ) / 3)) < 12.4 := by
  have hpow : (2 * (200 : ℝ) ^ 2 / ((1 : ℝ) / 3)) ^ (5 : ℕ) < Real.exp 62 := by
    have h1 : (2 * (200 : ℝ) ^ 2 / ((1 : ℝ) / 3)) ^ (5 : ℕ) < (2.7182818283 : ℝ) ^ (62 : ℕ) := by
      norm_num
    have h2 : (2.7182818283 : ℝ) ^ (62 : ℕ) < Real.exp 62 := by
      have hexp := Real.exp_one_gt_d9
      have hpow' : (2.7182818283 : ℝ) ^ (62 : ℕ) < (Real.exp 1) ^ (62 : ℕ) :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow'
    linarith
  have hlog : Real.log ((2 * (200 : ℝ) ^ 2 / ((1 : ℝ) / 3)) ^ (5 : ℕ)) < 62 :=
    (Real.log_lt_log (by positivity) hpow).trans_eq (Real.log_exp 62)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma log_two_pow_seventy_two_mul_six_lt :
    Real.log (2 * ((2 ^ 36 : ℕ) : ℝ) ^ 2 / ((1 : ℝ) / 3)) < 53 := by
  have hpow : 2 * ((2 ^ 36 : ℕ) : ℝ) ^ 2 / ((1 : ℝ) / 3) < Real.exp 53 := by
    have h1 : 2 * ((2 ^ 36 : ℕ) : ℝ) ^ 2 / ((1 : ℝ) / 3) < (2.7182818283 : ℝ) ^ (53 : ℕ) := by
      norm_num
    have h2 : (2.7182818283 : ℝ) ^ (53 : ℕ) < Real.exp 53 := by
      have hexp := Real.exp_one_gt_d9
      have hpow' : (2.7182818283 : ℝ) ^ (53 : ℕ) < (Real.exp 1) ^ (53 : ℕ) :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow'
    linarith
  exact (Real.log_lt_log (by positivity) hpow).trans_eq (Real.log_exp 53)

private lemma alg2Raw_zero_demand_invariant {T : ℕ} {δ : ℝ} (t : ℕ) :
    alg2RawActiveSet T 1 1 1 δ (fun _ ↦ 0) t = Set.Icc 0 1 ∧
      alg2RawDecision T 1 1 1 δ (fun _ ↦ 0) t = 1 := by
  classical
  let d₀ : ℕ → ℝ := fun _ ↦ 0
  have hemp : ∀ s₁ t₁ y, s₁ ≤ t₁ → y ∈ Set.Icc (0 : ℝ) 1 →
      empCdfInterval d₀ s₁ t₁ y = 1 := fun s₁ t₁ y hst hy ↦ by
    simp only [empCdfInterval_def, d₀, hy.1, ↓reduceIte, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, mul_one, show t₁ + 1 - s₁ = t₁ - s₁ + 1 by omega]
    exact inv_mul_cancel₀ (by positivity)
  have hact : ∀ t, alg2RawActiveSet T 1 1 1 δ d₀ t = Set.Icc 0 1 := by
    intro t; induction t with
    | zero => simp [alg2RawActiveSet, alg2RawState]
    | succ m ih =>
      have hm_le := alg2RawEpochStart_le T 1 1 1 δ d₀ m
      dsimp only [alg2RawActiveSet, alg2RawEpochStart, alg2RawState] at ih hm_le ⊢
      rw [ih]
      set l := (alg2RawState T 1 1 1 δ d₀ m).1
      set thr := 2 * ((1 : ℝ) + 1) *
        Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((m - l + 1 : ℕ) : ℝ))
      by_cases hthr : 1 ≤ thr
      · have hX' : {y ∈ Set.Icc (0 : ℝ) 1 |
            empGradInterval (newsvendorSubgrad 1 1) d₀ l m y ≤ thr} = Set.Icc 0 1 := by
          ext y; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro hy
          rw [empGradInterval_newsvendorSubgrad 1 1 d₀ hm_le y, hemp _ _ y hm_le hy]; linarith
        rw [hX']; split_ifs <;> rfl
      · have hX' : {y ∈ Set.Icc (0 : ℝ) 1 |
            empGradInterval (newsvendorSubgrad 1 1) d₀ l m y ≤ thr} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
          intro hy
          rw [empGradInterval_newsvendorSubgrad 1 1 d₀ hm_le y, hemp _ _ y hm_le hy]; linarith
        have hres_true : ({y ∈ Set.Icc (0 : ℝ) 1 |
            empGradInterval (newsvendorSubgrad 1 1) d₀ l m y ≤ thr} = ∅ ∨
          (l < m ∧ ∃ s ∈ Finset.Icc l m,
            detectThreshold T δ (m - l) (m - s + 1) <
              empKsDiffOn d₀ (sSup (Set.Icc 0 1)) l (m - 1) s m)) := Or.inl hX'
        exact congrArg Prod.snd (ite_eq_left_of_eq_true _ _ (eq_true hres_true))
  exact ⟨hact t, by rw [alg2RawDecision, hact t]; exact csSup_Icc zero_le_one⟩

/-- **Counterexample Witness A (epoch count, `\label{le:censoredlemmaS}`)**: on deterministic zero
demand `D_t ≡ 0` (`S = 0`), literal Algorithm 2 eliminates `[0, 1]` and restarts once
`4 √(L / (t - l + 1)) < 1`, producing `≥ 2 > S + 1 = 1` epochs by `T = 200`. -/
theorem not_alg2Raw_censored_discrete_zero_epoch :
    let T := 200
    let δ : ℝ := 1 / 3
    let G : ℕ → Measure ℝ := fun _ ↦ Measure.dirac 0
    let d : ℕ → ℝ := fun _ ↦ 0
    (∀ t < T, IsProbabilityMeasure (G t)) ∧
      (∀ s t, s ≤ t → t < T → ksSupInterval d G s t ≤
        Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ))) ∧
      switchCount G 0 (T - 1) = 0 ∧
      switchCount G 0 (T - 1) + 1 < (alg2RawEpochPartition T 1 1 1 δ d).numParts := by
  classical
  dsimp only
  have hL_lt := log_two_hundred_sq_mul_six_lt
  refine ⟨fun _ _ ↦ inferInstance, fun s t hst _ ↦ ?_, ?_, ?_⟩
  · have hks : ksSupInterval (fun _ ↦ (0 : ℝ)) (fun _ ↦ Measure.dirac 0) s t = 0 := by
      refine le_antisymm (ksSupInterval_le_iff.mpr fun y ↦ ?_) (ksSupInterval_nonneg _ _ _ _)
      have hcdf0 : cdf (Measure.dirac (0 : ℝ)) y = if (0 : ℝ) ≤ y then 1 else 0 := by
        rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
        by_cases hy : (0 : ℝ) ≤ y <;> simp [hy]
      rw [empCdfInterval_def, avgCdfInterval_def]
      simp_rw [hcdf0]; rw [sub_self, abs_zero]
    rw [hks]; positivity
  · simp [switchCount_def]
  · have hS0 : switchCount (fun _ : ℕ ↦ Measure.dirac (0 : ℝ)) 0 (200 - 1) = 0 := by
      simp [switchCount_def]
    rw [hS0, zero_add]
    by_contra hle; push Not at hle
    set P := alg2RawEpochPartition 200 1 1 1 (1 / 3) (fun _ ↦ 0)
    have hP_pos : 1 ≤ P.numParts := P.numParts_pos (by omega)
    have hP_eq : P.numParts = 1 := by omega
    have hstart : ∀ t < 200, alg2RawEpochStart 200 1 1 1 (1 / 3) (fun _ ↦ 0) t = 0 := by
      intro t ht
      have h0_eq : P.partStart ⟨0, hP_pos⟩ = 0 := by
        rw [IntervalPartition.partStart_def]; exact P.bounds_zero
      have h1_eq : P.partEnd ⟨0, hP_pos⟩ = 200 := by
        have hlast : (⟨0, hP_pos⟩ : Fin P.numParts).succ = Fin.last P.numParts :=
          Fin.ext (by simp [hP_eq])
        rw [IntervalPartition.partEnd_def, hlast, P.bounds_last]
      rw [← h0_eq]
      dsimp only [P, alg2RawEpochPartition] at h0_eq h1_eq
      exact startFn_eq_partStart_of_mk (by simp [alg2RawEpochStart, alg2RawState])
        (monotone_of_step (alg2RawEpochStart_le _ _ _ _ _ _) (alg2RawEpochStart_step _ _ _ _ _ _))
        (idemp_of_step (alg2RawEpochStart_le _ _ _ _ _ _) (alg2RawEpochStart_step _ _ _ _ _ _))
        ⟨0, hP_pos⟩ (by rw [h0_eq]; exact Nat.zero_le t) (by rw [h1_eq]; exact ht)
    have h198 : alg2RawEpochStart 200 1 1 1 (1 / 3) (fun _ ↦ 0) 198 = 0 := hstart 198 (by omega)
    have h199 : alg2RawEpochStart 200 1 1 1 (1 / 3) (fun _ ↦ 0) 199 = 0 := hstart 199 (by omega)
    have hX198 := (alg2Raw_zero_demand_invariant (T := 200) (δ := 1 / 3) 198).1
    have hthr : 2 * ((1 : ℝ) + 1) *
        Real.sqrt (Real.log (2 * (200 : ℝ) ^ 2 / ((1 : ℝ) / 3)) / ((198 - 0 + 1 : ℕ) : ℝ)) < 1 := by
      have hsq : Real.sqrt (Real.log (2 * (200 : ℝ) ^ 2 / ((1 : ℝ) / 3)) /
          ((198 - 0 + 1 : ℕ) : ℝ)) < 1 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        have : ((198 - 0 + 1 : ℕ) : ℝ) = 199 := by norm_num
        rw [this]; linarith
      linarith
    have hX' : {y ∈ alg2RawActiveSet 200 1 1 1 (1 / 3) (fun _ ↦ 0) 198 |
        empGradInterval (newsvendorSubgrad 1 1) (fun _ ↦ 0)
          (alg2RawEpochStart 200 1 1 1 (1 / 3) (fun _ ↦ 0) 198) 198 y ≤
          2 * ((1 : ℝ) + 1) * Real.sqrt (Real.log (2 * (200 : ℝ) ^ 2 / ((1 : ℝ) / 3)) /
            ((198 - alg2RawEpochStart 200 1 1 1 (1 / 3) (fun _ ↦ 0) 198 + 1 : ℕ) : ℝ))} = ∅ := by
      ext y; rw [hX198, h198]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hy
      simp only [empGradInterval_newsvendorSubgrad 1 1 (fun _ ↦ 0) (Nat.zero_le 198) y,
        empCdfInterval_def, hy.1, ↓reduceIte, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      norm_num at hthr ⊢; linarith
    have hres198 : alg2RawRestartAt 200 1 1 1 (1 / 3) (fun _ ↦ 0) 198 := Or.inl hX'
    have hstep199 : alg2RawEpochStart 200 1 1 1 (1 / 3) (fun _ ↦ 0) 199 = 199 := by
      rw [alg2RawEpochStart_succ, ite_eq_left_of_eq_true _ _ (eq_true hres198)]
    omega

/-- **Counterexample Witness A (general regret, `\label{thm:censored-nvp-ub-general}`)**: on
deterministic zero demand `D_t ≡ 0` (`S = 0, V = 0`), literal Algorithm 2 orders `x_t = 1` at every
step, incurring regret `T = 2^36` with probability `1` and individually violating both upper bounds
of `\label{thm:censored-nvp-ub-general}`. -/
theorem not_alg2Raw_censored_discrete_zero :
    let T := 2 ^ 36
    let h : ℝ := 1
    let b : ℝ := 1
    let xBar : ℝ := 1
    let δ : ℝ := 1 / 3
    let G : ℕ → Measure ℝ := fun _ ↦ Measure.dirac 0
    let μ : Measure (Fin T → ℝ) := Measure.pi (fun _ ↦ Measure.dirac 0)
    let D : ℕ → (Fin T → ℝ) → ℝ := fun t ω ↦ if ht : t < T then ω ⟨t, ht⟩ else 0
    let xStar : ℕ → ℝ := fun _ ↦ 0
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    IsProbabilityMeasure μ ∧
      (∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0 ∧
        xStar t ∈ Set.Icc 0 xBar ∧ IsMinOn (newsvendorCost h b (G t)) (Set.Icc 0 xBar) (xStar t)) ∧
      (∀ t < T, Measurable (D t) ∧ μ.map (D t) = G t) ∧
      iIndepFun (fun i : Fin T ↦ D i.val) μ ∧
      ¬ (1 - δ ≤ μ.real {ω |
        dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
            (fun t ↦ alg2RawDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
          32 * xBar * (h + b) *
            Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L)}) ∧
      ¬ (1 - δ ≤ μ.real {ω |
        dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
            (fun t ↦ alg2RawDecision T xBar h b δ (fun k ↦ D k ω) t) xStar T ≤
          80 * xBar * (h + b) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
            (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L}) := by
  dsimp only
  set T := 2 ^ 36
  let G : ℕ → Measure ℝ := fun _ ↦ Measure.dirac 0
  let μ : Measure (Fin T → ℝ) := Measure.pi (fun _ : Fin T ↦ Measure.dirac 0)
  let D : ℕ → (Fin T → ℝ) → ℝ := fun t ω ↦ if ht : t < T then ω ⟨t, ht⟩ else 0
  have hT_eq : (T : ℝ) = (2 : ℝ) ^ (36 : ℕ) := by norm_num [T]
  have hL_lt := log_two_pow_seventy_two_mul_six_lt
  have hsupp : (Measure.dirac (0 : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]; simp
  have hcost0 : newsvendorCost 1 1 (Measure.dirac 0) 0 = 0 := by
    rw [newsvendorCost_def, integral_dirac]; simp [newsvendorLoss_def]
  have hcost1 : newsvendorCost 1 1 (Measure.dirac 0) 1 = 1 := by
    rw [newsvendorCost_def, integral_dirac]; simp [newsvendorLoss_def]
  have hD_meas : ∀ t < T, Measurable (D t) :=
    fun t ht ↦ by dsimp [D]; simp only [ht, ↓reduceDIte]; exact measurable_pi_apply _
  have hD_map : ∀ t < T, μ.map (D t) = G t := by
    intro t ht
    have hproj : D t = Function.eval ⟨t, ht⟩ := funext fun ω ↦ by dsimp [D]; simp [ht]
    rw [hproj, (measurePreserving_eval (fun _ : Fin T ↦ Measure.dirac (0 : ℝ)) ⟨t, ht⟩).map_eq]
  refine ⟨inferInstance, fun t _ ↦ ⟨inferInstance, hsupp, by simp, fun y _ ↦ ?_⟩,
    fun t ht ↦ ⟨hD_meas t ht, hD_map t ht⟩, ?_, ?_⟩
  · change newsvendorCost 1 1 (Measure.dirac 0) 0 ≤ newsvendorCost 1 1 (Measure.dirac 0) y
    rw [hcost0, newsvendorCost_def, integral_dirac]
    exact newsvendorLoss_nonneg zero_le_one zero_le_one y 0
  · have heval : (fun i : Fin T ↦ D i.val) = fun i : Fin T ↦ Function.eval i :=
      funext fun i ↦ funext fun ω ↦ by dsimp [D]; simp [i.isLt]
    rw [heval]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  · have hS0 : switchCount G 0 (T - 1) = 0 := by simp [switchCount_def, G]
    have hV0 : tvVariation G 0 (T - 1) = 0 := by
      rw [tvVariation_def, Finset.sum_eq_zero fun _ _ ↦ by simp [G]]
    have hbd1 : 32 * (1 : ℝ) * (1 + 1) *
        Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) *
          Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3))) < (T : ℝ) := by
      rw [hS0, Nat.zero_add, Nat.cast_one, one_mul, hT_eq]
      have hsq : Real.sqrt ((2 : ℝ) ^ (36 : ℕ) *
          Real.log (2 * ((2 : ℝ) ^ (36 : ℕ)) ^ 2 / ((1 : ℝ) / 3))) < (2 : ℝ) ^ (21 : ℕ) := by
        rw [Real.sqrt_lt' (by positivity)]
        have hlog53 : Real.log (2 * ((2 : ℝ) ^ (36 : ℕ)) ^ 2 / ((1 : ℝ) / 3)) < 53 := by
          convert hL_lt using 2; norm_num
        have h1 : (2 : ℝ) ^ (36 : ℕ) * 53 < ((2 : ℝ) ^ (21 : ℕ)) ^ 2 := by norm_num
        have h2 : (2 : ℝ) ^ (36 : ℕ) * Real.log (2 * ((2 : ℝ) ^ (36 : ℕ)) ^ 2 / ((1 : ℝ) / 3)) ≤
            (2 : ℝ) ^ (36 : ℕ) * 53 := mul_le_mul_of_nonneg_left hlog53.le (by positivity)
        linarith
      have h3 : 32 * (1 : ℝ) * (1 + 1) * (2 : ℝ) ^ (21 : ℕ) < (2 : ℝ) ^ (36 : ℕ) := by norm_num
      linarith
    have hT23 : (T : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ (24 : ℕ) := by
      rw [hT_eq, ← Real.rpow_natCast (2 : ℝ) 36, ← Real.rpow_mul two_pos.le,
        show ((36 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsqL : Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3))) < 8 := by
      rw [Real.sqrt_lt' (by norm_num), hT_eq]
      have hlog53 : Real.log (2 * ((2 : ℝ) ^ (36 : ℕ)) ^ 2 / ((1 : ℝ) / 3)) < 53 := by
        convert hL_lt using 2; norm_num
      linarith
    have hbd2 : 80 * (1 : ℝ) * (1 + 1) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
        (T : ℝ) ^ ((2 : ℝ) / 3) *
          Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3))) < (T : ℝ) := by
      rw [hV0, Real.zero_rpow (by norm_num), zero_add, hT23]
      have h1 : 80 * (1 : ℝ) * (1 + 1) * 1 * (2 : ℝ) ^ (24 : ℕ) *
          Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3))) <
          80 * (1 : ℝ) * (1 + 1) * 1 * (2 : ℝ) ^ (24 : ℕ) * 8 :=
        mul_lt_mul_of_pos_left hsqL (by positivity)
      have h2 : 80 * (1 : ℝ) * (1 + 1) * 1 * (2 : ℝ) ^ (24 : ℕ) * 8 < (T : ℝ) := by
        rw [hT_eq]; norm_num
      linarith
    let E0 : Set (Fin T → ℝ) := {ω | ∀ k < T, D k ω ∈ ({0} : Set ℝ)}
    have hE0_meas : MeasurableSet E0 :=
      (show E0 = ⋂ k : Fin T, (D k.val) ⁻¹' {0} by ext ω; simp [E0, Fin.forall_iff]) ▸
        MeasurableSet.iInter fun k ↦ hD_meas k.val k.isLt (measurableSet_singleton 0)
    have hE0_prob : μ.real E0 = 1 := by
      have hcompl : μ E0ᶜ = 0 := by
        rw [show E0ᶜ = ⋃ k : Fin T, (D k.val) ⁻¹' ({0} : Set ℝ)ᶜ by
          ext ω; simp [E0, Fin.exists_iff], measure_iUnion_null_iff]
        intro k
        rw [← Measure.map_apply (hD_meas k.val k.isLt) (measurableSet_singleton 0).compl,
          hD_map k.val k.isLt, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
        simp
      have h1 := probReal_compl_eq_one_sub (μ := μ) hE0_meas
      rw [measureReal_def, hcompl, ENNReal.toReal_zero] at h1
      linarith
    let reg := fun ω ↦ dynamicRegret (fun t x ↦ newsvendorCost 1 1 (G t) x)
      (fun t ↦ alg2RawDecision T 1 1 1 (1 / 3) (fun k ↦ D k ω) t) (fun _ ↦ 0) T
    let BadT : Set (Fin T → ℝ) := {ω : Fin T → ℝ | reg ω < (T : ℝ)}
    have hdisj : Disjoint E0 BadT := by
      refine Set.disjoint_left.mpr fun ω hω hbad ↦ ?_
      have hreg : reg ω = (T : ℝ) := by
        dsimp only [reg]
        rw [dynamicRegret_def, Finset.sum_congr rfl fun t _ ↦ ?_, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one]
        have hdir : (fun k ↦ D k ω) = fun _ ↦ (0 : ℝ) := by
          ext k; by_cases hk : k < T
          · have hk0 := Set.mem_singleton_iff.mp (hω k hk)
            dsimp [D] at hk0 ⊢; simp only [hk, ↓reduceDIte] at hk0 ⊢; exact hk0
          · dsimp [D]; simp [hk]
        have hdec1 : alg2RawDecision T 1 1 1 (1 / 3) (fun k ↦ D k ω) t = 1 := by
          rw [hdir]; exact (alg2Raw_zero_demand_invariant (T := T) (δ := 1 / 3) t).2
        dsimp [G]; rw [hdec1, hcost1, hcost0, sub_zero]
      exact not_lt_of_ge hreg.ge hbad
    have hbad_le : μ.real BadT ≤ 0 := by
      have h1 := (measureReal_mono hdisj.subset_compl_left).trans_eq
        (probReal_compl_eq_one_sub (μ := μ) hE0_meas)
      linarith
    refine ⟨fun hprob1 ↦ ?_, fun hprob2 ↦ ?_⟩
    · have hle1 : μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost 1 1 (Measure.dirac 0) x)
              (fun t ↦ alg2RawDecision T 1 1 1 (1 / 3)
                (fun k ↦ if ht : k < T then ω ⟨k, ht⟩ else 0) t) (fun _ ↦ 0) T ≤
            32 * 1 * (1 + 1) *
              Real.sqrt (((switchCount (fun _ ↦ Measure.dirac 0) 0 (T - 1) + 1 : ℕ) : ℝ) *
                (T : ℝ) * Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3)))} ≤
          μ.real BadT := measureReal_mono fun _ h ↦ lt_of_le_of_lt h hbd1
      linarith
    · have hle2 : μ.real {ω |
          dynamicRegret (fun t x ↦ newsvendorCost 1 1 (Measure.dirac 0) x)
              (fun t ↦ alg2RawDecision T 1 1 1 (1 / 3)
                (fun k ↦ if ht : k < T then ω ⟨k, ht⟩ else 0) t) (fun _ ↦ 0) T ≤
            80 * 1 * (1 + 1) *
              (tvVariation (fun _ ↦ Measure.dirac 0) 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
              (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / ((1 : ℝ) / 3)))} ≤
          μ.real BadT := measureReal_mono fun _ h ↦ lt_of_le_of_lt h hbd2
      linarith

/-- **Counterexample Witness A (censored-feedback epoch count, `\label{le:censoredlemmaS}`)**:
on deterministic zero demand `D_t ≡ 0` (`S = 0`), censored-feedback literal Algorithm 2 observes
only `obs k x = min x (d k) = 0`, produces the same iterates `x_t = 1 ≠ 0` and spurious restarts
as `alg2Raw`, and produces `≥ 2 > S + 1 = 1` epochs by `T = 200`. -/
theorem not_alg2RawCensored_discrete_zero_epoch :
    let T := 200
    let δ : ℝ := 1 / 3
    let G : ℕ → Measure ℝ := fun _ ↦ Measure.dirac 0
    let d : ℕ → ℝ := fun _ ↦ 0
    (∀ t < T, IsProbabilityMeasure (G t)) ∧
      (∀ s t, s ≤ t → t < T → ksSupInterval d G s t ≤
        Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ))) ∧
      switchCount G 0 (T - 1) = 0 ∧
      switchCount G 0 (T - 1) + 1 <
        (alg2RawCensoredEpochPartition T 1 1 1 δ (fun k x ↦ min x (d k))).numParts := by
  dsimp only
  obtain ⟨h1, h2, h3, h4⟩ := not_alg2Raw_censored_discrete_zero_epoch
  refine ⟨h1, h2, h3, ?_⟩
  have hne : ∀ k : ℕ, (0 : ℝ) ≠ alg2RawDecision 200 1 1 1 (1 / 3) (fun _ ↦ 0) k := fun k ↦ by
    rw [(alg2Raw_zero_demand_invariant (T := 200) (δ := 1 / 3) k).2]
    norm_num
  have hpart :
      (alg2RawCensoredEpochPartition 200 1 1 1 (1 / 3) (fun _ x ↦ min x (0 : ℝ))).numParts =
        (alg2RawEpochPartition 200 1 1 1 (1 / 3) (fun _ ↦ 0)).numParts :=
    mkEpochPartition_numParts_congr _ _ fun t _ ↦
      alg2RawCensoredEpochStart_eq_alg2Raw_of_ne fun k _ ↦ hne k
  rwa [hpart]

/-- **Counterexample Witness A (censored-feedback general regret,
`\label{thm:censored-nvp-ub-general}`)**: on deterministic zero demand `D_t ≡ 0` (`S = 0, V = 0`),
censored-feedback literal Algorithm 2 observes only `min x (D_k ω) = 0` a.s., matches `alg2Raw`
with `x_t = 1` at every step, incurs regret `T = 2^36` with probability `1`, and individually
violates both upper bounds of `\label{thm:censored-nvp-ub-general}`. -/
theorem not_alg2RawCensored_discrete_zero :
    let T := 2 ^ 36
    let h : ℝ := 1
    let b : ℝ := 1
    let xBar : ℝ := 1
    let δ : ℝ := 1 / 3
    let G : ℕ → Measure ℝ := fun _ ↦ Measure.dirac 0
    let μ : Measure (Fin T → ℝ) := Measure.pi (fun _ ↦ Measure.dirac 0)
    let D : ℕ → (Fin T → ℝ) → ℝ := fun t ω ↦ if ht : t < T then ω ⟨t, ht⟩ else 0
    let xStar : ℕ → ℝ := fun _ ↦ 0
    let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
    IsProbabilityMeasure μ ∧
      (∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 xBar)ᶜ = 0 ∧
        xStar t ∈ Set.Icc 0 xBar ∧
        IsMinOn (newsvendorCost h b (G t)) (Set.Icc 0 xBar) (xStar t)) ∧
      (∀ t < T, Measurable (D t) ∧ μ.map (D t) = G t) ∧
      iIndepFun (fun i : Fin T ↦ D i.val) μ ∧
      ¬ (1 - δ ≤ μ.real {ω |
        dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
            (fun t ↦ alg2RawCensoredDecision T xBar h b δ
              (fun k x ↦ min x (D k ω)) t) xStar T ≤
          32 * xBar * (h + b) *
            Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) * L)}) ∧
      ¬ (1 - δ ≤ μ.real {ω |
        dynamicRegret (fun t x ↦ newsvendorCost h b (G t) x)
            (fun t ↦ alg2RawCensoredDecision T xBar h b δ
              (fun k x ↦ min x (D k ω)) t) xStar T ≤
          80 * xBar * (h + b) * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
            (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L}) := by
  dsimp only
  obtain ⟨hμ, hG, hDm, hind, hnot1, hnot2⟩ := not_alg2Raw_censored_discrete_zero
  set T := 2 ^ 36
  let μ : Measure (Fin T → ℝ) := Measure.pi (fun _ : Fin T ↦ Measure.dirac 0)
  let D : ℕ → (Fin T → ℝ) → ℝ := fun t ω ↦ if ht : t < T then ω ⟨t, ht⟩ else 0
  have hae : ∀ᵐ ω ∂μ, ∀ k : ℕ, D k ω = 0 := by
    have hfin : ∀ᵐ ω ∂μ, ∀ i : Fin T, D i.val ω = 0 := by
      rw [ae_all_iff]
      intro i
      have hnull : μ {ω | D i.val ω ≠ 0} = 0 := by
        rw [show {ω | D i.val ω ≠ 0} = (D i.val) ⁻¹' ({0} : Set ℝ)ᶜ by ext ω; simp,
          ← Measure.map_apply (hDm i.val i.isLt).1 (measurableSet_singleton 0).compl,
          (hDm i.val i.isLt).2, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
        simp
      exact ae_iff.mpr (by simpa using hnull)
    refine hfin.mono fun ω hω k ↦ ?_
    by_cases hk : k < T
    · exact hω ⟨k, hk⟩
    · dsimp [D]; simp [hk]
  have hdec_ae : ∀ᵐ ω ∂μ, ∀ t : ℕ,
      alg2RawCensoredDecision T 1 1 1 (1 / 3) (fun k x ↦ min x (D k ω)) t =
        alg2RawDecision T 1 1 1 (1 / 3) (fun k ↦ D k ω) t := by
    refine hae.mono fun ω hω t ↦ ?_
    have hdir : (fun k ↦ D k ω) = fun _ ↦ (0 : ℝ) := funext hω
    refine alg2RawCensoredDecision_eq_alg2Raw_of_ne fun k _ ↦ ?_
    rw [hdir, (alg2Raw_zero_demand_invariant (T := T) (δ := 1 / 3) k).2, hω k]
    norm_num
  have hmr : ∀ B : ℝ,
      μ.real {ω : Fin T → ℝ |
        dynamicRegret (fun t x ↦ newsvendorCost 1 1 (Measure.dirac 0) x)
            (fun t ↦ alg2RawCensoredDecision T 1 1 1 (1 / 3)
              (fun k x ↦ min x (D k ω)) t) (fun _ ↦ 0) T ≤ B} =
        μ.real {ω : Fin T → ℝ |
          dynamicRegret (fun t x ↦ newsvendorCost 1 1 (Measure.dirac 0) x)
              (fun t ↦ alg2RawDecision T 1 1 1 (1 / 3) (fun k ↦ D k ω) t)
              (fun _ ↦ 0) T ≤ B} := fun B ↦ by
    have hset :
        {ω : Fin T → ℝ |
          dynamicRegret (fun t x ↦ newsvendorCost 1 1 (Measure.dirac 0) x)
              (fun t ↦ alg2RawCensoredDecision T 1 1 1 (1 / 3)
                (fun k x ↦ min x (D k ω)) t) (fun _ ↦ 0) T ≤ B} =ᵐ[μ]
          {ω : Fin T → ℝ |
            dynamicRegret (fun t x ↦ newsvendorCost 1 1 (Measure.dirac 0) x)
                (fun t ↦ alg2RawDecision T 1 1 1 (1 / 3) (fun k ↦ D k ω) t)
                (fun _ ↦ 0) T ≤ B} := by
      refine hdec_ae.mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq]
      have hreg : dynamicRegret (fun t x ↦ newsvendorCost 1 1 (Measure.dirac 0) x)
            (fun t ↦ alg2RawCensoredDecision T 1 1 1 (1 / 3)
              (fun k x ↦ min x (D k ω)) t) (fun _ ↦ 0) T =
          dynamicRegret (fun t x ↦ newsvendorCost 1 1 (Measure.dirac 0) x)
            (fun t ↦ alg2RawDecision T 1 1 1 (1 / 3) (fun k ↦ D k ω) t) (fun _ ↦ 0) T := by
        simp only [dynamicRegret_def]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [hω t]
      rw [hreg]
    simp only [measureReal_def]; rw [measure_congr hset]
  refine ⟨hμ, hG, hDm, hind, ?_, ?_⟩
  · rw [hmr _]; exact hnot1
  · rw [hmr _]; exact hnot2

end RawAlg2Counterexamples

end Papers.arxiv_2509_18709

end
