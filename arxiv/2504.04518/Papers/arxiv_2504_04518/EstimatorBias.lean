module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Helton Saulo, "On the bias of
   the Gini coefficient estimator for zero-truncated Poisson distributions", arXiv:2504.04518
   (v1), https://arxiv.org/abs/2504.04518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04518.PopulationGini
public import Papers.arxiv_2504_04518.SampleGini

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bias of the Gini Coefficient Estimator, ZTP MLE, and Bias-Corrected Estimator

Formalizes Section 3.2 (Eqs. (14)–(15)) and Section 4 (Eq. (16) and Algorithm 1) of Roberto Vila
and Helton Saulo, *"On the bias of the Gini coefficient estimator for zero-truncated Poisson
distributions"* (`arXiv:2504.04518v1`):

1. **Closed-form expected value (Eq. (14)) and bias (Eq. (15))**:
   modified-Bessel integral representations of `E[Ĝ]` (`ztpSampleGiniExpectedValue_eq_besselI`,
   `integral_sampleGini_ztp_eq_besselI`) and `Bias(Ĝ, G) = E[Ĝ] - G` (`ztpSampleGiniBias`,
   `ztpSampleGiniBias_eq_besselI`, `sampleGiniBiasRV`, `sampleGiniBiasRV_ztp_eq_besselI`, using
   canonical `ProbabilityTheory.pairGiniMeanDiff`).
2. **Bias-corrected estimator (Eq. (16)) and ZTP maximum likelihood optimality**:
   `biasCorrectedSampleGini`, `biasCorrectedSampleGini_eq_besselI`, `ztpMle` defined canonically via
   `ProbabilityTheory.ztpMeanInv (ProbabilityTheory.sampleMean x)`, `ztpLogLik` with exact score
   equation and unique global MLE maximization (`isMaxOn_ztpLogLik_Ioi_ztpMle`,
   `ztpLogLik_lt_ztpLogLik_ztpMle`, `eq_ztpMle_of_isMaxOn_ztpLogLik_Ioi`, plus the boundary
   monotonicity `strictAntiOn_ztpLogLik_Ioi_of_sampleMean_eq_one`), `biasCorrectedSampleGiniMle`,
   exact unbiasedness at the true rate (`integral_biasCorrectedSampleGini_true_param`), Algorithm 1
   summary metrics (`mcRelativeBias`, `mcMse`), and intended-domain non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2504_04518.ztpSampleGiniExpectedValue_eq_besselI`,
  `Papers.arxiv_2504_04518.integral_sampleGini_ztp_eq_besselI`,
  `Papers.arxiv_2504_04518.ztpSampleGiniBias`,
  `Papers.arxiv_2504_04518.ztpSampleGiniBias_eq_besselI`,
  `Papers.arxiv_2504_04518.sampleGiniBiasRV`,
  `Papers.arxiv_2504_04518.sampleGiniBiasRV_ztp_eq_besselI`.
* `Papers.arxiv_2504_04518.biasCorrectedSampleGini`,
  `Papers.arxiv_2504_04518.biasCorrectedSampleGini_eq_besselI`,
  `Papers.arxiv_2504_04518.ztpMle`, `Papers.arxiv_2504_04518.ztpLogLik`,
  `Papers.arxiv_2504_04518.hasDerivAt_ztpLogLik`,
  `Papers.arxiv_2504_04518.isMaxOn_ztpLogLik_Ioi_ztpMle`,
  `Papers.arxiv_2504_04518.eq_ztpMle_of_isMaxOn_ztpLogLik_Ioi`,
  `Papers.arxiv_2504_04518.biasCorrectedSampleGiniMle`,
  `Papers.arxiv_2504_04518.integral_biasCorrectedSampleGini_true_param`,
  `Papers.arxiv_2504_04518.mcRelativeBias`, `Papers.arxiv_2504_04518.mcMse`,
  `Papers.arxiv_2504_04518.section4_simulation_grid_nonvacuous`.

## Source correspondence

* `Bias-Gini-ZTP.tex` (`arXiv:2504.04518v1`):
  - Section 3.2, Eq. (14) (`expect-Gini`): `ztpSampleGiniExpectedValue_eq_besselI`,
    `integral_sampleGini_ztp_eq_besselI`.
  - Section 3.2, Eq. (15) (`bias-gini-geometric`): `ztpSampleGiniBias`,
    `ztpSampleGiniBias_eq_besselI`, `sampleGiniBiasRV`, `sampleGiniBiasRV_ztp_eq_besselI`.
  - Section 4, Eq. (16) (`Gini-GM-BC`):
    `biasCorrectedSampleGini`, `biasCorrectedSampleGini_eq_besselI`, `ztpMle`, `ztpLogLik`,
    `isMaxOn_ztpLogLik_Ioi_ztpMle`, `eq_ztpMle_of_isMaxOn_ztpLogLik_Ioi`,
    `biasCorrectedSampleGiniMle`, `integral_biasCorrectedSampleGini_true_param`.
  - Section 4, Algorithm 1:
    `mcRelativeBias`, `mcMse`, and `section4_simulation_grid_nonvacuous`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology Interval

namespace Papers.arxiv_2504_04518

/-! ### Section 3.2: Closed-form expected value and bias -/

/-- **Closed-form expected value of the sample Gini estimator**:
For `2 ≤ n` and `0 < λ`,
`E[Ĝ] = (n λ exp (-n λ) / (1 - exp (-λ)) ^ n) * ∫_0^1 (I_0(2 λ y) + I_1(2 λ y))`
`* (exp (λ y) - 1) ^ (n - 2) dy - n exp (-λ) / ((n - 1) (1 - exp (-λ)))`. -/
theorem ztpSampleGiniExpectedValue_eq_besselI {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    ztpSampleGiniExpectedValue n r =
      (n : ℝ) * r * Real.exp (-(n : ℝ) * r) / (1 - Real.exp (-r)) ^ n *
          (∫ y in (0 : ℝ)..1,
            (Real.besselI 0 (2 * r * y) + Real.besselI 1 (2 * r * y)) *
              (Real.exp (r * y) - 1) ^ (n - 2)) -
        (n : ℝ) * Real.exp (-r) / (((n : ℝ) - 1) * (1 - Real.exp (-r))) := by
  rw [ztpSampleGiniExpectedValue_eq_decomposition hn hr, ztpExpectedValue_eq hr,
    ztpR1_eq hn hr, ztpRInfty_eq hn hr, ztpDiagGExpectedValue_eq hn hr]
  have hI0 :
      IntervalIntegrable
        (fun y : ℝ ↦ Real.besselI 0 (2 * r * y) * (Real.exp (r * y) - 1) ^ (n - 2))
        volume (0 : ℝ) 1 := by
    have hcont0 : Continuous (Real.besselI 0) := by
      simpa only [Nat.cast_zero] using Real.continuous_besselI_natCast 0
    exact ((hcont0.comp (by fun_prop)).mul (by fun_prop)).intervalIntegrable 0 1
  have hI1 :
      IntervalIntegrable
        (fun y : ℝ ↦ Real.besselI 1 (2 * r * y) * (Real.exp (r * y) - 1) ^ (n - 2))
        volume (0 : ℝ) 1 := by
    have hcont1 : Continuous (Real.besselI 1) := by
      simpa only [Nat.cast_one] using Real.continuous_besselI_natCast 1
    exact ((hcont1.comp (by fun_prop)).mul (by fun_prop)).intervalIntegrable 0 1
  have hint_add :
      (∫ y in (0 : ℝ)..1,
          (Real.besselI 0 (2 * r * y) + Real.besselI 1 (2 * r * y)) *
            (Real.exp (r * y) - 1) ^ (n - 2)) =
        (∫ y in (0 : ℝ)..1, Real.besselI 0 (2 * r * y) * (Real.exp (r * y) - 1) ^ (n - 2)) +
          (∫ y in (0 : ℝ)..1, Real.besselI 1 (2 * r * y) * (Real.exp (r * y) - 1) ^ (n - 2)) := by
    rw [← intervalIntegral.integral_add hI0 hI1]
    exact intervalIntegral.integral_congr fun y _ ↦ add_mul _ _ _
  rw [hint_add]
  have h1 : 1 - Real.exp (-r) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)))
  have hpow1 : (1 - Real.exp (-r)) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) h1
  have hpow_succ :
      (1 - Real.exp (-r)) ^ n = (1 - Real.exp (-r)) ^ (n - 1) * (1 - Real.exp (-r)) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hpow_succ]
  field_simp [h1, hpow1, hn_ne, hn1_ne, hr.ne']
  ring

/-- Random-variable formulation of `\label{expect-Gini}` for `n` i.i.d. observations
`X : Fin n → Ω → ℕ` with law `ztpMeasure r`. -/
theorem integral_sampleGini_ztp_eq_besselI {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {X : Fin n → Ω → ℕ} (h_indep : iIndepFun X P)
    (h_law : ∀ i : Fin n, HasLaw (X i) (ztpMeasure r) P) :
    (∫ ω, sampleGini n (fun i ↦ (X i ω : ℝ)) ∂P) =
      (n : ℝ) * r * Real.exp (-(n : ℝ) * r) / (1 - Real.exp (-r)) ^ n *
          (∫ y in (0 : ℝ)..1,
            (Real.besselI 0 (2 * r * y) + Real.besselI 1 (2 * r * y)) *
              (Real.exp (r * y) - 1) ^ (n - 2)) -
        (n : ℝ) * Real.exp (-r) / (((n : ℝ) - 1) * (1 - Real.exp (-r))) := by
  rw [integral_sampleGini_eq_ztpSampleGiniExpectedValue h_indep h_law,
    ztpSampleGiniExpectedValue_eq_besselI hn hr]

/-- The bias `Bias(Ĝ, G) = E[Ĝ] - G` of the sample Gini estimator relative to the population
Gini coefficient under `ZTP(λ)`. -/
def ztpSampleGiniBias (n : ℕ) (r : ℝ) : ℝ :=
  ztpSampleGiniExpectedValue n r - ztpGini r

/-- Unfolding lemma for `ztpSampleGiniBias`. -/
theorem ztpSampleGiniBias_def (n : ℕ) (r : ℝ) :
    ztpSampleGiniBias n r = ztpSampleGiniExpectedValue n r - ztpGini r := by rfl

/-- **Closed-form bias of the sample Gini estimator**:
For `2 ≤ n` and `0 < λ`, `Bias(Ĝ, G)` is given in closed form in terms of modified Bessel
functions `I_0` and `I_1`. -/
theorem ztpSampleGiniBias_eq_besselI {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    ztpSampleGiniBias n r =
      (n : ℝ) * r * Real.exp (-(n : ℝ) * r) / (1 - Real.exp (-r)) ^ n *
          (∫ y in (0 : ℝ)..1,
            (Real.besselI 0 (2 * r * y) + Real.besselI 1 (2 * r * y)) *
              (Real.exp (r * y) - 1) ^ (n - 2)) -
        (n : ℝ) * Real.exp (-r) / (((n : ℝ) - 1) * (1 - Real.exp (-r))) +
        2 * Real.exp (-r) / (1 - Real.exp (-r)) *
          (∫ t in (0 : ℝ)..r, Real.besselI 0 (2 * √(r * t)) * Real.exp (-t)) -
        Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.besselI 1 (2 * r) - 1 := by
  rw [ztpSampleGiniBias_def, ztpSampleGiniExpectedValue_eq_besselI hn hr, ztpGini_eq_besselI hr]
  ring

/-- Random-variable formulation of the bias `Bias(Ĝ, G) = E[Ĝ] - G` on a probability space
`(Ω, P)`, expressing `G` via canonical `ProbabilityTheory.pairGiniMeanDiff`. -/
def sampleGiniBiasRV {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (X : Fin n → Ω → ℝ)
    (X₁ X₂ X₀ : Ω → ℝ) (P : Measure Ω) : ℝ :=
  (∫ ω, sampleGini n (fun i ↦ X i ω) ∂P) -
    (1 / 2) * PaperLib.ProbabilityTheory.pairGiniMeanDiff X₁ X₂ P / (∫ ω, X₀ ω ∂P)

/-- Unfolding lemma for `sampleGiniBiasRV`. -/
theorem sampleGiniBiasRV_def {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (X : Fin n → Ω → ℝ)
    (X₁ X₂ X₀ : Ω → ℝ) (P : Measure Ω) :
    sampleGiniBiasRV n X X₁ X₂ X₀ P =
      (∫ ω, sampleGini n (fun i ↦ X i ω) ∂P) -
        (1 / 2) * PaperLib.ProbabilityTheory.pairGiniMeanDiff X₁ X₂ P / (∫ ω, X₀ ω ∂P) := by rfl

/-- Random-variable statement of `\label{bias-gini-geometric}` for `n` i.i.d. observations
`X : Fin n → Ω → ℕ` with law `ztpMeasure r` and independent copies `X₁, X₂, X₀` of `ZTP(r)`. -/
theorem sampleGiniBiasRV_ztp_eq_besselI {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {X : Fin n → Ω → ℕ} (h_indep : iIndepFun X P)
    (h_law : ∀ i : Fin n, HasLaw (X i) (ztpMeasure r) P)
    {X₁ X₂ X₀ : Ω → ℝ} (h_indep_pop : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) P)
    (hX₂ : HasLaw X₂ ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) P)
    (hX₀ : HasLaw X₀ ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) P) :
    sampleGiniBiasRV n (fun i ω ↦ (X i ω : ℝ)) X₁ X₂ X₀ P =
      (n : ℝ) * r * Real.exp (-(n : ℝ) * r) / (1 - Real.exp (-r)) ^ n *
          (∫ y in (0 : ℝ)..1,
            (Real.besselI 0 (2 * r * y) + Real.besselI 1 (2 * r * y)) *
              (Real.exp (r * y) - 1) ^ (n - 2)) -
        (n : ℝ) * Real.exp (-r) / (((n : ℝ) - 1) * (1 - Real.exp (-r))) +
        2 * Real.exp (-r) / (1 - Real.exp (-r)) *
          (∫ t in (0 : ℝ)..r, Real.besselI 0 (2 * √(r * t)) * Real.exp (-t)) -
        Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.besselI 1 (2 * r) - 1 := by
  rw [sampleGiniBiasRV_def, integral_sampleGini_eq_ztpSampleGiniExpectedValue h_indep h_law,
    half_pairGiniMeanDiff_div_eq_lawGiniIndex h_indep_pop hX₁ hX₂ hX₀, ← ztpGini_def,
    ← ztpSampleGiniBias_def, ztpSampleGiniBias_eq_besselI hn hr]

/-! ### Section 4: Bias-corrected Gini estimator, ZTP MLE, and
Monte Carlo study -/

/-- The bias-corrected Gini estimator `Ĝ_bc = Ĝ - Bias(Ĝ, G)` evaluated at an estimated rate
parameter `λ̂`. -/
def biasCorrectedSampleGini (n : ℕ) (x : Fin n → ℝ) (lambdaHat : ℝ) : ℝ :=
  sampleGini n x - ztpSampleGiniBias n lambdaHat

/-- Unfolding lemma for `biasCorrectedSampleGini`. -/
theorem biasCorrectedSampleGini_def (n : ℕ) (x : Fin n → ℝ) (lambdaHat : ℝ) :
    biasCorrectedSampleGini n x lambdaHat =
      sampleGini n x - ztpSampleGiniBias n lambdaHat := by rfl

/-- **Explicit formula for the bias-corrected Gini estimator `Ĝ_bc`**:
For `2 ≤ n` and `0 < λ̂`, `biasCorrectedSampleGini n x lambdaHat` expands to the closed-form
Bessel expression of Eq. (16). -/
theorem biasCorrectedSampleGini_eq_besselI {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    {lambdaHat : ℝ} (hr : 0 < lambdaHat) :
    biasCorrectedSampleGini n x lambdaHat =
      1 / ((n : ℝ) - 1) *
        ((∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), |x p.1 - x p.2|) /
          (∑ i : Fin n, x i)) -
        ((n : ℝ) * lambdaHat * Real.exp (-(n : ℝ) * lambdaHat) /
            (1 - Real.exp (-lambdaHat)) ^ n *
          (∫ y in (0 : ℝ)..1,
            (Real.besselI 0 (2 * lambdaHat * y) + Real.besselI 1 (2 * lambdaHat * y)) *
              (Real.exp (lambdaHat * y) - 1) ^ (n - 2)) -
          (n : ℝ) * Real.exp (-lambdaHat) /
            (((n : ℝ) - 1) * (1 - Real.exp (-lambdaHat))) +
          2 * Real.exp (-lambdaHat) / (1 - Real.exp (-lambdaHat)) *
            (∫ t in (0 : ℝ)..lambdaHat,
              Real.besselI 0 (2 * √(lambdaHat * t)) * Real.exp (-t)) -
          Real.exp (-2 * lambdaHat) / (1 - Real.exp (-lambdaHat)) *
            Real.besselI 1 (2 * lambdaHat) - 1) := by
  rw [biasCorrectedSampleGini_def, sampleGini_eq_sum_lt, ztpSampleGiniBias_eq_besselI hn hr]

/-- The maximum likelihood estimator `λ̂` of the zero-truncated Poisson rate parameter `λ` from
a sample `x : Fin n → ℝ`, defined canonically via `ProbabilityTheory.ztpMeanInv` and
`ProbabilityTheory.sampleMean`: `λ̂ = ztpMeanInv (sampleMean x)`. -/
def ztpMle (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (ProbabilityTheory.ztpMeanInv (ProbabilityTheory.sampleMean x) : ℝ)

/-- Unfolding lemma for `ztpMle`. -/
theorem ztpMle_def (n : ℕ) (x : Fin n → ℝ) :
    ztpMle n x = (ProbabilityTheory.ztpMeanInv (ProbabilityTheory.sampleMean x) : ℝ) := by rfl

/-- Equivalent explicit form `ztpMle n x = ztpMeanInv ((∑ i, x i) / n)`. -/
theorem ztpMle_eq_ztpMeanInv_sum_div (n : ℕ) (x : Fin n → ℝ) :
    ztpMle n x = (ProbabilityTheory.ztpMeanInv ((∑ i : Fin n, x i) / (n : ℝ)) : ℝ) := by
  rw [ztpMle_def, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]

/-- `ztpMle n x` is always nonnegative. -/
theorem ztpMle_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ ztpMle n x := by
  rw [ztpMle_def]
  exact NNReal.coe_nonneg _

/-- Whenever `1 ≤ ProbabilityTheory.sampleMean x`, `ztpMle n x` satisfies the ZTP score / moment
equation `ztpMean (ztpMle n x) = sampleMean x`. -/
theorem ztpMean_ztpMle_sampleMean {n : ℕ} {x : Fin n → ℝ}
    (hmean : 1 ≤ ProbabilityTheory.sampleMean x) :
    ProbabilityTheory.ztpMean (ztpMle n x) = ProbabilityTheory.sampleMean x := by
  rw [ztpMle_def]
  exact ProbabilityTheory.ztpMeanInv_spec hmean

/-- Whenever the sample mean `(∑_i x_i) / n` is at least `1`, `ztpMle n x` satisfies
`ztpMean (ztpMle n x) = (∑_i x_i) / n`. -/
theorem ztpMean_ztpMle {n : ℕ} {x : Fin n → ℝ}
    (hmean : 1 ≤ (∑ i : Fin n, x i) / (n : ℝ)) :
    ProbabilityTheory.ztpMean (ztpMle n x) = (∑ i : Fin n, x i) / (n : ℝ) := by
  rw [ztpMle_eq_ztpMeanInv_sum_div]
  exact ProbabilityTheory.ztpMeanInv_spec hmean

/-- Whenever `1 < ProbabilityTheory.sampleMean x`, `0 < ztpMle n x`. -/
theorem ztpMle_pos_of_one_lt_sampleMean {n : ℕ} {x : Fin n → ℝ}
    (hmean : 1 < ProbabilityTheory.sampleMean x) :
    0 < ztpMle n x := by
  rw [ztpMle_def, NNReal.coe_pos]
  exact (ProbabilityTheory.ztpMeanInv_pos_iff hmean.le).mpr hmean

/-- Whenever the sample mean `(∑_i x_i) / n` is strictly greater than `1`, the ZTP maximum
likelihood estimate `ztpMle n x` is strictly positive. -/
theorem ztpMle_pos_of_one_lt_mean {n : ℕ} {x : Fin n → ℝ}
    (hmean : 1 < (∑ i : Fin n, x i) / (n : ℝ)) :
    0 < ztpMle n x := by
  rw [ztpMle_eq_ztpMeanInv_sum_div, NNReal.coe_pos]
  exact (ProbabilityTheory.ztpMeanInv_pos_iff hmean.le).mpr hmean

/-- For `1 < (∑_i x_i) / n`, the ZTP expected value at `ztpMle n x` equals the sample mean
`(∑_i x_i) / n`. -/
theorem ztpExpectedValue_ztpMle {n : ℕ} {x : Fin n → ℝ}
    (hmean : 1 < (∑ i : Fin n, x i) / (n : ℝ)) :
    ztpExpectedValue (ztpMle n x) = (∑ i : Fin n, x i) / (n : ℝ) := by
  have hpos := ztpMle_pos_of_one_lt_mean hmean
  rw [ztpExpectedValue_eq hpos, ← ProbabilityTheory.ztpMean_of_pos hpos,
    ztpMean_ztpMle hmean.le]

/-! #### Log-likelihood and global optimality of the ZTP MLE -/

/-- The log-likelihood `ℓ(r; x) = ∑_{i=1}^n log P_r(x_i)` of a positive integer sample
`x : Fin n → ℕ` under the zero-truncated Poisson model `ZTP(r)`. -/
def ztpLogLik (n : ℕ) (x : Fin n → ℕ) (r : ℝ) : ℝ :=
  ∑ i : Fin n, Real.log (ztpPmf r (x i))

/-- Unfolding lemma for `ztpLogLik`. -/
theorem ztpLogLik_def (n : ℕ) (x : Fin n → ℕ) (r : ℝ) :
    ztpLogLik n x r = ∑ i : Fin n, Real.log (ztpPmf r (x i)) := by rfl

/-- Closed-form expansion of `ztpLogLik n x r` for `0 < r` and positive observations `1 ≤ x i`. -/
theorem ztpLogLik_eq {n : ℕ} {x : Fin n → ℕ} (hx : ∀ i : Fin n, 1 ≤ x i) {r : ℝ} (hr : 0 < r) :
    ztpLogLik n x r =
      (∑ i : Fin n, (x i : ℝ)) * Real.log r - (n : ℝ) * r -
        (n : ℝ) * Real.log (1 - Real.exp (-r)) -
        ∑ i : Fin n, Real.log ((x i).factorial : ℝ) := by
  have h1sub : 0 < 1 - Real.exp (-r) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  have hterm (i : Fin n) :
      Real.log (ztpPmf r (x i)) =
        (x i : ℝ) * Real.log r - r - Real.log (1 - Real.exp (-r)) -
          Real.log ((x i).factorial : ℝ) := by
    have hxi : x i ≠ 0 := Nat.pos_iff_ne_zero.mp (hx i)
    rw [ztpPmf_of_ne_zero r hxi]
    have hfac : ((x i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (x i))
    have hrew :
        1 / (1 - Real.exp (-r)) * (Real.exp (-r) * r ^ (x i) / ((x i).factorial : ℝ)) =
          (Real.exp (-r) * r ^ (x i)) / ((1 - Real.exp (-r)) * ((x i).factorial : ℝ)) := by
      field_simp [h1sub.ne', hfac]
    have hnum : Real.exp (-r) * r ^ (x i) ≠ 0 := by positivity
    have hden : (1 - Real.exp (-r)) * ((x i).factorial : ℝ) ≠ 0 := by positivity
    rw [hrew, Real.log_div hnum hden, Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ hr.ne'),
      Real.log_exp, Real.log_pow,
      Real.log_mul h1sub.ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (x i)))]
    ring
  simp_rw [ztpLogLik_def, hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul]

/-- Exact derivative of the ZTP log-likelihood on `(0, ∞)`:
`d/dr ℓ(r; x) = (n / r) * (sampleMean x - ztpMean r)`. -/
theorem hasDerivAt_ztpLogLik {n : ℕ} {x : Fin n → ℕ} (hx : ∀ i : Fin n, 1 ≤ x i)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (ztpLogLik n x)
      (((n : ℝ) / r) *
        (ProbabilityTheory.sampleMean (fun i ↦ (x i : ℝ)) - ProbabilityTheory.ztpMean r)) r := by
  let S : ℝ := ∑ i : Fin n, (x i : ℝ)
  let C : ℝ := ∑ i : Fin n, Real.log ((x i).factorial : ℝ)
  let g : ℝ → ℝ := fun t ↦
    S * Real.log t - (n : ℝ) * t - (n : ℝ) * Real.log (1 - Real.exp (-t)) - C
  have h1sub : 0 < 1 - Real.exp (-r) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  have hlog : HasDerivAt (fun t : ℝ ↦ S * Real.log t) (S * r⁻¹) r :=
    (Real.hasDerivAt_log hr.ne').const_mul S
  have hlin : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) r := by
    simpa only [mul_one] using (hasDerivAt_id' r).const_mul (n : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-r)) r :=
    (((hasDerivAt_neg r).exp).const_sub 1).congr_deriv (by ring)
  have hlogden :
      HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.log (1 - Real.exp (-t)))
        ((n : ℝ) * (Real.exp (-r) / (1 - Real.exp (-r)))) r :=
    (hden.log h1sub.ne').const_mul (n : ℝ)
  have hg :
      HasDerivAt g (S * r⁻¹ - (n : ℝ) - (n : ℝ) * (Real.exp (-r) / (1 - Real.exp (-r)))) r :=
    ((hlog.sub hlin).sub hlogden).sub_const C
  have hg_congr :
      HasDerivAt (ztpLogLik n x)
        (S * r⁻¹ - (n : ℝ) - (n : ℝ) * (Real.exp (-r) / (1 - Real.exp (-r)))) r :=
    hg.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun t ht ↦ ztpLogLik_eq hx ht)
  refine hg_congr.congr_deriv ?_
  rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, ProbabilityTheory.ztpMean_of_pos hr]
  change S * r⁻¹ - (n : ℝ) - (n : ℝ) * (Real.exp (-r) / (1 - Real.exp (-r))) =
    ((n : ℝ) / r) * (S / (n : ℝ) - r / (1 - Real.exp (-r)))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hr.ne', h1sub.ne', hn_ne]
    ring

/-- For any positive-count sample (`0 < n`, `∀ i, 1 ≤ x i`), the sample mean is at least `1`. -/
theorem one_le_sampleMean_of_one_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ}
    (hx : ∀ i : Fin n, 1 ≤ x i) :
    1 ≤ ProbabilityTheory.sampleMean (fun i ↦ (x i : ℝ)) := by
  rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin,
    one_le_div (Nat.cast_pos.mpr hn)]
  calc
    (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin n, (x i : ℝ) := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hx i

/-- For `0 < n` and `∀ i, 1 ≤ x i`, the score equation `deriv (ztpLogLik n x) r = 0` on `0 < r`
is equivalent to `ztpMean r = sampleMean x`. -/
theorem deriv_ztpLogLik_eq_zero_iff {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ}
    (hx : ∀ i : Fin n, 1 ≤ x i) {r : ℝ} (hr : 0 < r) :
    deriv (ztpLogLik n x) r = 0 ↔
      ProbabilityTheory.ztpMean r = ProbabilityTheory.sampleMean (fun i ↦ (x i : ℝ)) := by
  rw [(hasDerivAt_ztpLogLik hx hr).deriv, mul_eq_zero]
  have hnr : (n : ℝ) / r ≠ 0 := (div_pos (Nat.cast_pos.mpr hn) hr).ne'
  rw [or_iff_right hnr, sub_eq_zero, eq_comm]

/-- For `1 < sampleMean x` (so `0 < ztpMle`), `ztpLogLik n x` is strictly increasing on
`(0, ztpMle]` and strictly decreasing on `[ztpMle, ∞)`, so `ztpMle` strictly maximizes the ZTP
log-likelihood over all `r > 0`. -/
theorem ztpLogLik_lt_ztpLogLik_ztpMle {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ}
    (hx : ∀ i : Fin n, 1 ≤ x i)
    (hmean : 1 < ProbabilityTheory.sampleMean (fun i ↦ (x i : ℝ)))
    {r : ℝ} (hr : 0 < r) (hne : r ≠ ztpMle n (fun i ↦ (x i : ℝ))) :
    ztpLogLik n x r < ztpLogLik n x (ztpMle n (fun i ↦ (x i : ℝ))) := by
  let xR : Fin n → ℝ := fun i ↦ (x i : ℝ)
  let rHat : ℝ := ztpMle n xR
  have hrHat_pos : 0 < rHat := ztpMle_pos_of_one_lt_sampleMean hmean
  have hrHat_eq : ProbabilityTheory.ztpMean rHat = ProbabilityTheory.sampleMean xR :=
    ztpMean_ztpMle_sampleMean hmean.le
  have hcont : ContinuousOn (ztpLogLik n x) (Ioi 0) := fun t ht ↦
    (hasDerivAt_ztpLogLik hx ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (ztpLogLik n x) (Ioc 0 rHat) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 rHat) (hcont.mono Ioc_subset_Ioi_self)
      fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    rw [(hasDerivAt_ztpLogLik hx ht.1).deriv]
    have hlt : ProbabilityTheory.ztpMean t < ProbabilityTheory.ztpMean rHat :=
      ProbabilityTheory.ztpMean_strictMonoOn (mem_Ici.mpr ht.1.le) (mem_Ici.mpr hrHat_pos.le) ht.2
    have hsub : 0 < ProbabilityTheory.sampleMean xR - ProbabilityTheory.ztpMean t := by
      linarith [hrHat_eq]
    exact mul_pos (div_pos (Nat.cast_pos.mpr hn) ht.1) hsub
  have hanti : StrictAntiOn (ztpLogLik n x) (Ici rHat) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici rHat)
      (hcont.mono (Ici_subset_Ioi.mpr hrHat_pos)) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := hrHat_pos.trans ht
    rw [(hasDerivAt_ztpLogLik hx ht_pos).deriv]
    have hlt : ProbabilityTheory.ztpMean rHat < ProbabilityTheory.ztpMean t :=
      ProbabilityTheory.ztpMean_strictMonoOn (mem_Ici.mpr hrHat_pos.le) (mem_Ici.mpr ht_pos.le) ht
    have hsub : ProbabilityTheory.sampleMean xR - ProbabilityTheory.ztpMean t < 0 := by
      linarith [hrHat_eq]
    exact mul_neg_of_pos_of_neg (div_pos (Nat.cast_pos.mpr hn) ht_pos) hsub
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmono ⟨hr, hlt.le⟩ ⟨hrHat_pos, le_rfl⟩ hlt
  · exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-- Global MLE optimality: for `0 < n`, `∀ i, 1 ≤ x i`, and `1 < sampleMean x`,
`ztpMle n (fun i ↦ (x i : ℝ))` globally maximizes `ztpLogLik n x` over `Ioi 0`. -/
theorem isMaxOn_ztpLogLik_Ioi_ztpMle {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ}
    (hx : ∀ i : Fin n, 1 ≤ x i)
    (hmean : 1 < ProbabilityTheory.sampleMean (fun i ↦ (x i : ℝ))) :
    IsMaxOn (ztpLogLik n x) (Ioi 0) (ztpMle n (fun i ↦ (x i : ℝ))) := by
  intro r hr
  change ztpLogLik n x r ≤ ztpLogLik n x (ztpMle n (fun i ↦ (x i : ℝ)))
  by_cases hne : r = ztpMle n (fun i ↦ (x i : ℝ))
  · exact le_of_eq (congrArg (ztpLogLik n x) hne)
  · exact (ztpLogLik_lt_ztpLogLik_ztpMle hn hx hmean hr hne).le

/-- Uniqueness of the ZTP MLE: any global maximizer of `ztpLogLik n x` on `Ioi 0` equals
`ztpMle n (fun i ↦ (x i : ℝ))`. -/
theorem eq_ztpMle_of_isMaxOn_ztpLogLik_Ioi {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ}
    (hx : ∀ i : Fin n, 1 ≤ x i)
    (hmean : 1 < ProbabilityTheory.sampleMean (fun i ↦ (x i : ℝ)))
    {r : ℝ} (hr : 0 < r) (hmax : IsMaxOn (ztpLogLik n x) (Ioi 0) r) :
    r = ztpMle n (fun i ↦ (x i : ℝ)) := by
  by_contra hne
  have hlt := ztpLogLik_lt_ztpLogLik_ztpMle hn hx hmean hr hne
  have hle : ztpLogLik n x (ztpMle n (fun i ↦ (x i : ℝ))) ≤ ztpLogLik n x r :=
    hmax (ztpMle_pos_of_one_lt_sampleMean hmean)
  linarith

/-- Boundary regime (`sampleMean x = 1`, i.e., all observations equal `1`): `ztpLogLik n x` is
strictly decreasing on `Ioi 0`, attaining no maximizer on `(0, ∞)` and matching the convention
`ztpMle = 0`. -/
theorem strictAntiOn_ztpLogLik_Ioi_of_sampleMean_eq_one {n : ℕ} (hn : 0 < n) {x : Fin n → ℕ}
    (hx : ∀ i : Fin n, 1 ≤ x i)
    (hmean : ProbabilityTheory.sampleMean (fun i ↦ (x i : ℝ)) = 1) :
    StrictAntiOn (ztpLogLik n x) (Ioi 0) := by
  have hcont : ContinuousOn (ztpLogLik n x) (Ioi 0) := fun t ht ↦
    (hasDerivAt_ztpLogLik hx ht).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  rw [(hasDerivAt_ztpLogLik hx ht).deriv, hmean]
  have hlt : (1 : ℝ) < ProbabilityTheory.ztpMean t := by
    rw [← ProbabilityTheory.ztpMean_zero]
    exact ProbabilityTheory.ztpMean_strictMonoOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  exact mul_neg_of_pos_of_neg (div_pos (Nat.cast_pos.mpr hn) ht) (sub_neg.mpr hlt)

/-! #### Plug-in bias-corrected MLE estimator and Algorithm 1 Monte Carlo metrics -/

/-- Plug-in MLE bias-corrected Gini estimator `Ĝ_bc(x) = Ĝ(x) - Bias(Ĝ, G)|_{λ = λ̂(x)}`. -/
def biasCorrectedSampleGiniMle (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  biasCorrectedSampleGini n x (ztpMle n x)

/-- Unfolding lemma for `biasCorrectedSampleGiniMle`. -/
theorem biasCorrectedSampleGiniMle_def (n : ℕ) (x : Fin n → ℝ) :
    biasCorrectedSampleGiniMle n x = biasCorrectedSampleGini n x (ztpMle n x) := by rfl

/-- Closed-form Bessel expansion of the MLE plug-in bias-corrected Gini estimator
`biasCorrectedSampleGiniMle` when `2 ≤ n` and `1 < (∑_i x_i) / n`. -/
theorem biasCorrectedSampleGiniMle_eq_besselI {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hmean : 1 < (∑ i : Fin n, x i) / (n : ℝ)) :
    biasCorrectedSampleGiniMle n x =
      1 / ((n : ℝ) - 1) *
        ((∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), |x p.1 - x p.2|) /
          (∑ i : Fin n, x i)) -
        ((n : ℝ) * ztpMle n x * Real.exp (-(n : ℝ) * ztpMle n x) /
            (1 - Real.exp (-ztpMle n x)) ^ n *
          (∫ y in (0 : ℝ)..1,
            (Real.besselI 0 (2 * ztpMle n x * y) + Real.besselI 1 (2 * ztpMle n x * y)) *
              (Real.exp (ztpMle n x * y) - 1) ^ (n - 2)) -
          (n : ℝ) * Real.exp (-ztpMle n x) /
            (((n : ℝ) - 1) * (1 - Real.exp (-ztpMle n x))) +
          2 * Real.exp (-ztpMle n x) / (1 - Real.exp (-ztpMle n x)) *
            (∫ t in (0 : ℝ)..ztpMle n x,
              Real.besselI 0 (2 * √(ztpMle n x * t)) * Real.exp (-t)) -
          Real.exp (-2 * ztpMle n x) / (1 - Real.exp (-ztpMle n x)) *
            Real.besselI 1 (2 * ztpMle n x) - 1) :=
  biasCorrectedSampleGini_eq_besselI hn x (ztpMle_pos_of_one_lt_mean hmean)

/-- Exact unbiasedness of the bias-corrected Gini estimator evaluated at the true parameter `λ`:
`E[Ĝ_bc(X; λ)] = G`. -/
theorem integral_biasCorrectedSampleGini_true_param (n : ℕ) (r : ℝ) :
    (∫ x : Fin n → ℕ, biasCorrectedSampleGini n (fun i ↦ (x i : ℝ)) r
      ∂ztpSampleMeasure n r) = ztpGini r := by
  simp_rw [biasCorrectedSampleGini_def]
  rw [integral_sub (integrable_sampleGini_ztpSampleMeasure n r)
    (integrable_const (ztpSampleGiniBias n r)),
    ← ztpSampleGiniExpectedValue_def, integral_const, probReal_univ, one_smul,
    ztpSampleGiniBias_def]
  ring

/-- For `0 < λ`, the expected value of the oracle bias-corrected Gini estimator equals the
closed-form Bessel expression of the population Gini coefficient. -/
theorem integral_biasCorrectedSampleGini_true_param_eq_besselI (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ x : Fin n → ℕ, biasCorrectedSampleGini n (fun i ↦ (x i : ℝ)) r
      ∂ztpSampleMeasure n r) =
      1 - 2 * Real.exp (-r) / (1 - Real.exp (-r)) *
          (∫ t in (0 : ℝ)..r, Real.besselI 0 (2 * √(r * t)) * Real.exp (-t)) +
        Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.besselI 1 (2 * r) := by
  rw [integral_biasCorrectedSampleGini_true_param, ztpGini_eq_besselI hr]

/-- Monte Carlo relative bias summary metric from Algorithm 1:
`RelativeBias = |((1 / N_sim) ∑_{k=1}^{N_sim} Ĝ^(k) - G) / G|`. -/
def mcRelativeBias (Nsim : ℕ) (Ghat : Fin Nsim → ℝ) (G : ℝ) : ℝ :=
  |((1 / (Nsim : ℝ)) * (∑ k : Fin Nsim, Ghat k) - G) / G|

/-- Unfolding lemma for `mcRelativeBias`. -/
theorem mcRelativeBias_def (Nsim : ℕ) (Ghat : Fin Nsim → ℝ) (G : ℝ) :
    mcRelativeBias Nsim Ghat G =
      |((1 / (Nsim : ℝ)) * (∑ k : Fin Nsim, Ghat k) - G) / G| := by rfl

/-- `mcRelativeBias` is always nonnegative. -/
theorem mcRelativeBias_nonneg (Nsim : ℕ) (Ghat : Fin Nsim → ℝ) (G : ℝ) :
    0 ≤ mcRelativeBias Nsim Ghat G :=
  abs_nonneg _

/-- When every Monte Carlo replication equals the true Gini coefficient `G` (`Nsim ≠ 0`),
`mcRelativeBias` vanishes. -/
@[simp, grind =]
theorem mcRelativeBias_const {Nsim : ℕ} (hN : Nsim ≠ 0) (G : ℝ) :
    mcRelativeBias Nsim (fun _ ↦ G) G = 0 := by
  have hN_real : (Nsim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [mcRelativeBias_def]
  simp [hN_real]

/-- Monte Carlo mean squared error (MSE) summary metric from Algorithm 1:
`MSE = (1 / N_sim) ∑_{k=1}^{N_sim} (Ĝ^(k) - G) ^ 2`. -/
def mcMse (Nsim : ℕ) (Ghat : Fin Nsim → ℝ) (G : ℝ) : ℝ :=
  (1 / (Nsim : ℝ)) * ∑ k : Fin Nsim, (Ghat k - G) ^ 2

/-- Unfolding lemma for `mcMse`. -/
theorem mcMse_def (Nsim : ℕ) (Ghat : Fin Nsim → ℝ) (G : ℝ) :
    mcMse Nsim Ghat G = (1 / (Nsim : ℝ)) * ∑ k : Fin Nsim, (Ghat k - G) ^ 2 := by rfl

/-- `mcMse` is always nonnegative. -/
theorem mcMse_nonneg (Nsim : ℕ) (Ghat : Fin Nsim → ℝ) (G : ℝ) :
    0 ≤ mcMse Nsim Ghat G := by
  rw [mcMse_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ sq_nonneg (Ghat k - G))

/-- When every Monte Carlo replication equals the true Gini coefficient `G`, `mcMse` vanishes. -/
@[simp, grind =]
theorem mcMse_const (Nsim : ℕ) (G : ℝ) :
    mcMse Nsim (fun _ ↦ G) G = 0 := by
  simp [mcMse_def]

/-! ### Section 4.1: Specializations and intended-domain non-vacuity witnesses -/

/-- Explicit `n = 2` specialization of `\label{expect-Gini}`:
`E[Ĝ] = (2 λ exp (-2 λ) / (1 - exp (-λ)) ^ 2) * ∫_0^1 (I_0(2 λ y) + I_1(2 λ y)) dy -`
`2 exp (-λ) / (1 - exp (-λ))`. -/
theorem ztpSampleGiniExpectedValue_two_eq_besselI {r : ℝ} (hr : 0 < r) :
    ztpSampleGiniExpectedValue 2 r =
      2 * r * Real.exp (-2 * r) / (1 - Real.exp (-r)) ^ 2 *
          (∫ y in (0 : ℝ)..1, Real.besselI 0 (2 * r * y) + Real.besselI 1 (2 * r * y)) -
        2 * Real.exp (-r) / (1 - Real.exp (-r)) := by
  have h := ztpSampleGiniExpectedValue_eq_besselI (n := 2) le_rfl hr
  norm_num at h ⊢
  exact h

/-- Explicit `n = 2` specialization of `\label{bias-gini-geometric}`. -/
theorem ztpSampleGiniBias_two_eq_besselI {r : ℝ} (hr : 0 < r) :
    ztpSampleGiniBias 2 r =
      2 * r * Real.exp (-2 * r) / (1 - Real.exp (-r)) ^ 2 *
          (∫ y in (0 : ℝ)..1, Real.besselI 0 (2 * r * y) + Real.besselI 1 (2 * r * y)) -
        2 * Real.exp (-r) / (1 - Real.exp (-r)) +
        2 * Real.exp (-r) / (1 - Real.exp (-r)) *
          (∫ t in (0 : ℝ)..r, Real.besselI 0 (2 * √(r * t)) * Real.exp (-t)) -
        Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.besselI 1 (2 * r) - 1 := by
  rw [ztpSampleGiniBias_def, ztpSampleGiniExpectedValue_two_eq_besselI hr, ztpGini_eq_besselI hr]
  ring

/-- Joint intended-domain non-vacuity witness for the Section 4 Monte Carlo simulation study:
for every ZTP parameter
`λ ∈ {1/10, 1/2, 1, 2}` and sample size `n ∈ {5, 10, 30, 50}`, `2 ≤ n`, `0 < λ`,
`0 < ztpExpectedValue λ`, `0 < ztpGini λ`, and the canonical coordinate random variables on
`(Fin n → ℕ, ztpSampleMeasure n λ)` jointly satisfy the i.i.d. hypotheses of Theorem 3.1. -/
theorem section4_simulation_grid_nonvacuous :
    ∀ r ∈ ({(1 / 10 : ℝ), 1 / 2, 1, 2} : Finset ℝ),
      ∀ n ∈ ({5, 10, 30, 50} : Finset ℕ),
        2 ≤ n ∧ 0 < r ∧ 0 < ztpExpectedValue r ∧ 0 < ztpGini r ∧
          iIndepFun (fun i (x : Fin n → ℕ) ↦ x i) (ztpSampleMeasure n r) ∧
          (∀ i : Fin n, HasLaw (fun x : Fin n → ℕ ↦ x i) (ztpMeasure r) (ztpSampleMeasure n r)) ∧
          (∫ x : Fin n → ℕ, sampleGini n (fun i ↦ (x i : ℝ)) ∂ztpSampleMeasure n r) =
            (n : ℝ) * ztpExpectedValue r *
              (2 * Filter.limUnder (𝓝 (1 : ℝ)) (ztpR n r) - Filter.limUnder atTop (ztpR n r) +
                ztpDiagGExpectedValue n r) := by
  intro r hr_mem n hn_mem
  have hr : 0 < r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl <;> norm_num
  have hn : 2 ≤ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn_mem
    rcases hn_mem with rfl | rfl | rfl | rfl <;> omega
  refine ⟨hn, hr, ztpExpectedValue_pos hr, ztpGini_pos hr,
    iIndepFun_eval_ztpSampleMeasure n r, hasLaw_eval_ztpSampleMeasure n r, ?_⟩
  exact integral_sampleGini_ztp_eq_decomposition_limUnder hn hr
    (iIndepFun_eval_ztpSampleMeasure n r) (hasLaw_eval_ztpSampleMeasure n r)

end Papers.arxiv_2504_04518

end
