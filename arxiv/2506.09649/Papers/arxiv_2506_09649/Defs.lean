module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankitha E Bangera, "Mathematical proof of
   errors in Capasso's excess noise factor formula for an n-step staircase multiplier",
   arXiv:2506.09649 (v1), https://arxiv.org/abs/2506.09649v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

/-!
# Staircase Avalanche Photodiode Gain and Excess Noise Factor Definitions

Defines the Bernoulli single-step avalanche gain distribution, its mean and variance, the
multi-step mean staircase gain, Capasso's excess noise factor formulas in non-ionization fraction
and ionization probability forms (both homogeneous and inhomogeneous), the gain-based cascade
formula, and Friis' power-gain cascade noise factor formula.

## Main declarations

* `Papers.arxiv_2506_09649.stepGainMeasure`: Bernoulli probability measure on `ℝ` assigning mass
  `p` to gain `2` (impact ionization) and `1 - p` to gain `1` (no ionization).
* `Papers.arxiv_2506_09649.stepMeanGain`, `Papers.arxiv_2506_09649.stepGainVariance`: mean and
  variance of a single staircase step gain under `stepGainMeasure`.
* `Papers.arxiv_2506_09649.staircaseMeanGain`, `Papers.arxiv_2506_09649.inhomogeneousMeanGain`:
  total mean gain of an `n`-step staircase multiplier.
* `Papers.arxiv_2506_09649.capassoNoiseFactorDeltaSum`,
  `Papers.arxiv_2506_09649.capassoNoiseFactorDelta`,
  `Papers.arxiv_2506_09649.capassoNoiseFactorProb`: Capasso's homogeneous excess noise factor
  formulas.
* `Papers.arxiv_2506_09649.capassoNoiseFactorInhom`,
  `Papers.arxiv_2506_09649.capassoNoiseFactorInhomProb`,
  `Papers.arxiv_2506_09649.capassoNoiseFactorInhomDelta`,
  `Papers.arxiv_2506_09649.capassoNoiseFactorMoment`: inhomogeneous and moment-parametrized
  excess noise factor formulas.
* `Papers.arxiv_2506_09649.cascadeGainNoiseFactor`,
  `Papers.arxiv_2506_09649.friisCascadeNoiseFactor`,
  `Papers.arxiv_2506_09649.stepExcessNoiseFactor`: stage-wise cascade formulas and single-step
  excess noise factor.

## Source correspondence

Formalizes the definitions and moment identities in Section 2 (`\label{sec2}`, Equations
`\label{eqn_1}` through `\label{eqn_8}`) of `arXiv:2506.09649v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09649

open MeasureTheory ProbabilityTheory

/-- Probability distribution on `ℝ` of a single staircase multiplier step gain with impact
ionization probability `p ∈ [0, 1]`, giving gain `2` with probability `p` and gain `1` with
probability `1 - p`. -/
noncomputable def stepGainMeasure (p : unitInterval) : Measure ℝ :=
  bernoulliMeasure (2 : ℝ) (1 : ℝ) p

theorem stepGainMeasure_def (p : unitInterval) :
    stepGainMeasure p = bernoulliMeasure (2 : ℝ) (1 : ℝ) p := by rfl

instance (p : unitInterval) : IsProbabilityMeasure (stepGainMeasure p) := by
  rw [stepGainMeasure_def]
  infer_instance

/-- Mean gain `\langle m_x \rangle` of a single staircase step with ionization probability `p`. -/
noncomputable def stepMeanGain (p : unitInterval) : ℝ :=
  ∫ z, z ∂(stepGainMeasure p)

theorem stepMeanGain_def (p : unitInterval) :
    stepMeanGain p = ∫ z, z ∂(stepGainMeasure p) := by rfl

/-- Variance `\mathrm{var}(m_x)` of a single staircase step gain with ionization probability `p`. -/
noncomputable def stepGainVariance (p : unitInterval) : ℝ :=
  variance id (stepGainMeasure p)

theorem stepGainVariance_def (p : unitInterval) :
    stepGainVariance p = variance id (stepGainMeasure p) := by rfl

/-- Total mean gain `\langle m_{\mathrm{S}} \rangle` of an `n`-step staircase multiplier with
equal stepwise ionization probability `p`. -/
noncomputable def staircaseMeanGain (n : ℕ) (p : unitInterval) : ℝ :=
  ∏ _ ∈ Finset.range n, stepMeanGain p

theorem staircaseMeanGain_def (n : ℕ) (p : unitInterval) :
    staircaseMeanGain n p = ∏ _ ∈ Finset.range n, stepMeanGain p := by rfl

/-- Total mean gain `\langle m_{\mathrm{S}} \rangle` of an `n`-step staircase multiplier with
stage-dependent ionization probabilities `p : ℕ → unitInterval` indexed by `0, ..., n - 1`. -/
noncomputable def inhomogeneousMeanGain (n : ℕ) (p : ℕ → unitInterval) : ℝ :=
  ∏ j ∈ Finset.range n, stepMeanGain (p j)

theorem inhomogeneousMeanGain_def (n : ℕ) (p : ℕ → unitInterval) :
    inhomogeneousMeanGain n p = ∏ j ∈ Finset.range n, stepMeanGain (p j) := by rfl

/-- Single-step mean gain equals `1 + p` under `stepGainMeasure p`. -/
theorem stepMeanGain_eq (p : unitInterval) :
    stepMeanGain p = 1 + (p : ℝ) := by
  rw [stepMeanGain_def, stepGainMeasure_def, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

/-- Single-step mean gain in terms of the non-ionization fraction `δ = 1 - p` equals `2 - δ`. -/
theorem stepMeanGain_eq_delta (p : unitInterval) :
    stepMeanGain p = 2 - ((unitInterval.symm p : unitInterval) : ℝ) := by
  rw [stepMeanGain_eq, unitInterval.coe_symm_eq]
  ring

/-- Single-step gain variance equals `p * (1 - p)` under `stepGainMeasure p`. -/
theorem stepGainVariance_eq (p : unitInterval) :
    stepGainVariance p = (p : ℝ) * (1 - (p : ℝ)) := by
  have hmeas : AEMeasurable (id : ℝ → ℝ) (stepGainMeasure p) := aemeasurable_id
  rw [stepGainVariance_def, variance_eq_integral hmeas, stepGainMeasure_def,
    integral_bernoulliMeasure, integral_bernoulliMeasure]
  simp only [id_eq, smul_eq_mul]
  ring

/-- Single-step gain variance in terms of `δ = 1 - p` equals `(1 - δ) * δ`. -/
theorem stepGainVariance_eq_delta (p : unitInterval) :
    stepGainVariance p =
      (1 - ((unitInterval.symm p : unitInterval) : ℝ)) *
        ((unitInterval.symm p : unitInterval) : ℝ) := by
  rw [stepGainVariance_eq, unitInterval.coe_symm_eq]
  ring

/-- Homogeneous `n`-step staircase mean gain equals `(1 + p) ^ n`. -/
theorem staircaseMeanGain_eq (n : ℕ) (p : unitInterval) :
    staircaseMeanGain n p = (1 + (p : ℝ)) ^ n := by
  rw [staircaseMeanGain_def]
  simp [stepMeanGain_eq]

/-- Homogeneous `n`-step staircase mean gain in terms of `δ = 1 - p` equals `(2 - δ) ^ n`. -/
theorem staircaseMeanGain_eq_delta (n : ℕ) (p : unitInterval) :
    staircaseMeanGain n p = (2 - ((unitInterval.symm p : unitInterval) : ℝ)) ^ n := by
  rw [staircaseMeanGain_eq, unitInterval.coe_symm_eq]
  ring

/-- Finite-sum form of Capasso's excess noise factor in terms of the non-ionization fraction `δ`:
`1 + ∑_{i=1}^n (1 / (2 - δ)^i) * (δ * (1 - δ) / (2 - δ))`. -/
noncomputable def capassoNoiseFactorDeltaSum (n : ℕ) (δ : ℝ) : ℝ :=
  1 + ∑ i ∈ Finset.Icc 1 n, (1 / (2 - δ) ^ i) * (δ * (1 - δ) / (2 - δ))

theorem capassoNoiseFactorDeltaSum_def (n : ℕ) (δ : ℝ) :
    capassoNoiseFactorDeltaSum n δ =
      1 + ∑ i ∈ Finset.Icc 1 n, (1 / (2 - δ) ^ i) * (δ * (1 - δ) / (2 - δ)) := by rfl

/-- Closed-form Capasso excess noise factor in terms of the non-ionization fraction `δ`:
`1 + (δ / (2 - δ)) * (1 - (2 - δ) ^ (-n))`. -/
noncomputable def capassoNoiseFactorDelta (n : ℕ) (δ : ℝ) : ℝ :=
  1 + (δ / (2 - δ)) * (1 - (2 - δ) ^ (-(n : ℤ)))

theorem capassoNoiseFactorDelta_def (n : ℕ) (δ : ℝ) :
    capassoNoiseFactorDelta n δ = 1 + (δ / (2 - δ)) * (1 - (2 - δ) ^ (-(n : ℤ))) := by rfl

/-- Capasso's excess noise factor formula in terms of the stepwise ionization probability `p`:
`1 + ((1 - p) / (1 + p)) * (1 - (1 + p) ^ (-n))`. -/
noncomputable def capassoNoiseFactorProb (n : ℕ) (p : ℝ) : ℝ :=
  1 + ((1 - p) / (1 + p)) * (1 - (1 + p) ^ (-(n : ℤ)))

theorem capassoNoiseFactorProb_def (n : ℕ) (p : ℝ) :
    capassoNoiseFactorProb n p = 1 + ((1 - p) / (1 + p)) * (1 - (1 + p) ^ (-(n : ℤ))) := by rfl

/-- Inhomogeneous `n`-step excess noise factor in terms of stage-wise mean gains `meanM` and
stage-wise gain variances `varM` (indexed 1-based on `1, ..., n`). -/
noncomputable def capassoNoiseFactorInhom (n : ℕ) (meanM varM : ℕ → ℝ) : ℝ :=
  1 + varM 1 / (meanM 1) ^ 2 +
    ∑ i ∈ Finset.Icc 2 n,
      varM i / ((meanM i) ^ 2 * ∏ j ∈ Finset.Icc 1 (i - 1), meanM j)

theorem capassoNoiseFactorInhom_def (n : ℕ) (meanM varM : ℕ → ℝ) :
    capassoNoiseFactorInhom n meanM varM =
      1 + varM 1 / (meanM 1) ^ 2 +
        ∑ i ∈ Finset.Icc 2 n,
          varM i / ((meanM i) ^ 2 * ∏ j ∈ Finset.Icc 1 (i - 1), meanM j) := by rfl

/-- Inhomogeneous `n`-step excess noise factor in terms of stage-wise ionization probabilities
`p : ℕ → ℝ` (indexed 1-based on `1, ..., n`). -/
noncomputable def capassoNoiseFactorInhomProb (n : ℕ) (p : ℕ → ℝ) : ℝ :=
  1 + p 1 * (1 - p 1) / (1 + p 1) ^ 2 +
    ∑ i ∈ Finset.Icc 2 n,
      p i * (1 - p i) / ((1 + p i) ^ 2 * ∏ j ∈ Finset.Icc 1 (i - 1), (1 + p j))

theorem capassoNoiseFactorInhomProb_def (n : ℕ) (p : ℕ → ℝ) :
    capassoNoiseFactorInhomProb n p =
      1 + p 1 * (1 - p 1) / (1 + p 1) ^ 2 +
        ∑ i ∈ Finset.Icc 2 n,
          p i * (1 - p i) / ((1 + p i) ^ 2 * ∏ j ∈ Finset.Icc 1 (i - 1), (1 + p j)) := by rfl

/-- Inhomogeneous `n`-step excess noise factor in terms of stage-wise non-ionization fractions
`δ : ℕ → ℝ` (indexed 1-based on `1, ..., n`). -/
noncomputable def capassoNoiseFactorInhomDelta (n : ℕ) (δ : ℕ → ℝ) : ℝ :=
  1 + (1 - δ 1) * δ 1 / (2 - δ 1) ^ 2 +
    ∑ i ∈ Finset.Icc 2 n,
      (1 - δ i) * δ i / ((2 - δ i) ^ 2 * ∏ j ∈ Finset.Icc 1 (i - 1), (2 - δ j))

theorem capassoNoiseFactorInhomDelta_def (n : ℕ) (δ : ℕ → ℝ) :
    capassoNoiseFactorInhomDelta n δ =
      1 + (1 - δ 1) * δ 1 / (2 - δ 1) ^ 2 +
        ∑ i ∈ Finset.Icc 2 n,
          (1 - δ i) * δ i / ((2 - δ i) ^ 2 * ∏ j ∈ Finset.Icc 1 (i - 1), (2 - δ j)) := by rfl

/-- Homogeneous excess noise factor expressed in terms of common stepwise mean gain `meanM` and
variance `varM`: `1 + (varM / (meanM * (meanM - 1))) * (1 - 1 / meanM ^ n)`. -/
noncomputable def capassoNoiseFactorMoment (n : ℕ) (meanM varM : ℝ) : ℝ :=
  1 + (varM / (meanM * (meanM - 1))) * (1 - 1 / meanM ^ n)

theorem capassoNoiseFactorMoment_def (n : ℕ) (meanM varM : ℝ) :
    capassoNoiseFactorMoment n meanM varM =
      1 + (varM / (meanM * (meanM - 1))) * (1 - 1 / meanM ^ n) := by rfl

/-- Modified cascade noise factor formula using stage-wise gains `M` in the denominators instead
of stage-wise power gains: `F_1 + ∑_{i=2}^n (F_i - 1) / ∏_{j=1}^{i-1} M_j`. -/
noncomputable def cascadeGainNoiseFactor (n : ℕ) (F M : ℕ → ℝ) : ℝ :=
  F 1 + ∑ i ∈ Finset.Icc 2 n, (F i - 1) / ∏ j ∈ Finset.Icc 1 (i - 1), M j

theorem cascadeGainNoiseFactor_def (n : ℕ) (F M : ℕ → ℝ) :
    cascadeGainNoiseFactor n F M =
      F 1 + ∑ i ∈ Finset.Icc 2 n, (F i - 1) / ∏ j ∈ Finset.Icc 1 (i - 1), M j := by rfl

/-- Friis' total noise factor formula for an `n`-stage cascade network with stage-wise noise
factors `F` and stage-wise power gains `G`: `F_1 + ∑_{i=2}^n (F_i - 1) / ∏_{j=1}^{i-1} G_j`. -/
noncomputable def friisCascadeNoiseFactor (n : ℕ) (F G : ℕ → ℝ) : ℝ :=
  F 1 + ∑ i ∈ Finset.Icc 2 n, (F i - 1) / ∏ j ∈ Finset.Icc 1 (i - 1), G j

theorem friisCascadeNoiseFactor_def (n : ℕ) (F G : ℕ → ℝ) :
    friisCascadeNoiseFactor n F G =
      F 1 + ∑ i ∈ Finset.Icc 2 n, (F i - 1) / ∏ j ∈ Finset.Icc 1 (i - 1), G j := by rfl

/-- Single-step excess noise factor `F_x = 1 + p * (1 - p) / (1 + p) ^ 2` for ionization
probability `p`. -/
noncomputable def stepExcessNoiseFactor (p : ℝ) : ℝ :=
  1 + p * (1 - p) / (1 + p) ^ 2

theorem stepExcessNoiseFactor_def (p : ℝ) :
    stepExcessNoiseFactor p = 1 + p * (1 - p) / (1 + p) ^ 2 := by rfl

end Papers.arxiv_2506_09649
