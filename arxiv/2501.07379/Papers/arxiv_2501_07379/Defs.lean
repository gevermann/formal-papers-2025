module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Core Operators, Moments, and Hypotheses for Trait-Structured Eco-Evolutionary Dynamics

This module formalizes the foundational operators, moment functionals, Taylor remainder
identities, differential equations, structural hypotheses, and Duhamel differential inequality
tools for `arXiv:2501.07379` (*Eco-evolutionary dynamics of trait-structured, sexually reproducing
interacting populations with time-dependent birth and mortality rates*, by Manh Hong Duong,
Fabian Spill, and Blaine van Rensburg). All proofs hold under standard Lean axioms.

## Main definitions

* `offspringKernel`, `reproductionOp`, `infinitesimalOp`: Gaussian sexual reproduction kernel and
  normalized/unnormalized infinitesimal reproduction operators on trait densities, together with
  measure-valued counterparts `midpointMap`, `offspringMeasure`, and `reproductionMeasure`.
* `approxGaussianDens`, `approxGaussianMeasure`, `literalApproxGaussianDens`: Gaussian density and
  probability measure with variance `ε ^ 2`, alongside the literal prefactor formula recorded in
  the source text.
* `popSize`, `traitDist`, `densityMeasure`, `traitMeasure`, `popMeasure`,
  `limitingPopFiniteMeasure`, `meanTrait`, `centralMoment`, `absCentralMoment`, `shiftedDist`,
  `shiftedMean`, `traitAverage`: population size, normalized trait distribution, central moments,
  environmental trait-shift coordinates, and trait averages.
* `taylorRemainder2`: second-order integral Taylor-Lagrange remainder and exact expansion identity
  `eq_add_mul_deriv_add_sq_mul_taylorRemainder2`.
* `IsApproxMeanTrait`, `IsLimitingMeanTrait`, `IsSingleSpeciesSolution`, and single-species
  regularity/concentration hypotheses `HasMortalityRegularity`, `IsMortalityNonneg`,
  `IsMortalityLocallyConvex`, `IsBirthDominating`, `HasThirdDerivPolyGrowth`,
  `IsInitiallyConcentrated`, `HasInitialMeanNearLimit`, `HasBoundedInitialMass`,
  `HasControlledOptimumDrift`, and `HasUniformLagMargin`.
* `predationFactor`, `preyGrowthRate`, `literalPreyGrowthRate`, `predatorPreyMortality`,
  `IsPredatorPreySolution`: Holling Type II functional response, effective prey growth rate, and
  reduced predator-prey evolution problem.
* `le_duhamel_of_hasDerivWithinAt_Ici`, `eq_duhamel_of_hasDerivWithinAt_Ici`,
  `le_duhamel_const_of_hasDerivWithinAt_Ici`: integrating-factor Duhamel comparison and
  representation formulas for right-differentiable functions on `[0, ∞)`.

## Source correspondence

* Single-species PDE and infinitesimal operator: `\label{eqn:main}`, `\label{eqn:distribution}`.
* Central moments, Taylor remainder, and shifted coordinates: `\label{eq: central moments}`,
  `\label{eqn:distribution_shift}`.
* Approximate and limiting Gaussian/mean-trait equations:
  `\label{eqn:approximate_distribution}`, `\label{thm:main}`.
* Predator-prey reduction: `\label{eqn:evolving_prey_simplified}`, `\label{thm:IP_main}`.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory
open scoped ENNReal NNReal MeasureTheory

/-! ### 1. Infinitesimal Reproduction Operator and Gaussian Kernels -/

/-- Gaussian offspring trait dispersion kernel around the parental midpoint with segregational
scale `ε`. -/
noncomputable def offspringKernel (ε x : ℝ) : ℝ :=
  (ε * Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2) / ε ^ 2)

/-- Unapplied definitional equality for `offspringKernel`. -/
theorem offspringKernel_def :
    offspringKernel = fun ε x ↦ (ε * Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2) / ε ^ 2) := by
  rfl

/-- Pointwise evaluation of `offspringKernel`. -/
@[simp]
theorem offspringKernel_apply (ε x : ℝ) :
    offspringKernel ε x = (ε * Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2) / ε ^ 2) := by
  rfl

/-- For `0 < ε`, `offspringKernel ε` coincides with the real Gaussian probability density of mean
`0` and variance `ε ^ 2 / 2`. -/
theorem offspringKernel_eq_gaussianPDFReal {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    offspringKernel ε x =
      ProbabilityTheory.gaussianPDFReal 0
        ⟨ε ^ 2 / 2, div_nonneg (sq_nonneg ε) zero_le_two⟩ x := by
  let v : ℝ≥0 := ⟨ε ^ 2 / 2, div_nonneg (sq_nonneg ε) zero_le_two⟩
  change offspringKernel ε x = ProbabilityTheory.gaussianPDFReal 0 v x
  rw [offspringKernel_apply, ProbabilityTheory.gaussianPDFReal_def]
  have hv : (v : ℝ) = ε ^ 2 / 2 := rfl
  simp only [sub_zero, hv]
  have h1 : 2 * Real.pi * (ε ^ 2 / 2) = ε ^ 2 * Real.pi := by ring
  have h2 : (2 : ℝ) * (ε ^ 2 / 2) = ε ^ 2 := by ring
  rw [h1, h2, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]

/-- For `0 < ε`, the offspring dispersion kernel is strictly positive everywhere. -/
theorem offspringKernel_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < offspringKernel ε x := by
  rw [offspringKernel_apply]
  positivity

/-- For `0 < ε`, the offspring dispersion kernel is nonnegative everywhere. -/
theorem offspringKernel_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 ≤ offspringKernel ε x :=
  (offspringKernel_pos hε x).le

/-- Symmetry of the offspring dispersion kernel. -/
theorem offspringKernel_neg (ε x : ℝ) : offspringKernel ε (-x) = offspringKernel ε x := by
  simp [offspringKernel_apply]

/-- Continuity of `offspringKernel ε` in the trait variable. -/
@[fun_prop]
theorem continuous_offspringKernel (ε : ℝ) : Continuous (offspringKernel ε) := by
  rw [offspringKernel_def]
  fun_prop

/-- Integrability of `offspringKernel ε` with respect to Lebesgue measure on `ℝ`. -/
@[fun_prop]
theorem integrable_offspringKernel (ε : ℝ) : Integrable (offspringKernel ε) := by
  rcases lt_trichotomy 0 ε with hpos | rfl | hneg
  · let v : ℝ≥0 := ⟨ε ^ 2 / 2, div_nonneg (sq_nonneg ε) zero_le_two⟩
    exact (ProbabilityTheory.integrable_gaussianPDFReal 0 v).congr
      (Filter.Eventually.of_forall fun x ↦ (offspringKernel_eq_gaussianPDFReal hpos x).symm)
  · have heq : offspringKernel 0 = 0 := by
      ext x
      simp [offspringKernel_apply]
    rw [heq]
    exact integrable_zero ℝ ℝ volume
  · have hpos : 0 < -ε := neg_pos.mpr hneg
    let v : ℝ≥0 := ⟨(-ε) ^ 2 / 2, div_nonneg (sq_nonneg (-ε)) zero_le_two⟩
    have hint : Integrable (offspringKernel (-ε)) :=
      (ProbabilityTheory.integrable_gaussianPDFReal 0 v).congr
        (Filter.Eventually.of_forall fun x ↦ (offspringKernel_eq_gaussianPDFReal hpos x).symm)
    have heq : offspringKernel ε = fun x ↦ -offspringKernel (-ε) x := by
      ext x
      simp only [offspringKernel_apply, neg_sq]
      rw [neg_mul, inv_neg, neg_mul]
      ring
    rw [heq]
    exact hint.neg

/-- For `0 < ε`, the offspring dispersion kernel integrates to `1` over `ℝ`. -/
theorem integral_offspringKernel_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ x, offspringKernel ε x = 1 := by
  let v : ℝ≥0 := ⟨ε ^ 2 / 2, div_nonneg (sq_nonneg ε) zero_le_two⟩
  have hv : v ≠ 0 := by
    intro hv0
    have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal hv0
    have hpos : 0 < (v : ℝ) := div_pos (sq_pos_of_pos hε) two_pos
    linarith
  have heq : (∫ x, offspringKernel ε x) = ∫ x, ProbabilityTheory.gaussianPDFReal 0 v x :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun x ↦ offspringKernel_eq_gaussianPDFReal hε x)
  rw [heq]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv

/-- Normalized sexual reproduction operator acting on a trait density `q`. -/
noncomputable def reproductionOp (ε : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, ∫ y', offspringKernel ε (x - (y + y') / 2) * (q y * q y')

/-- Unapplied definitional equality for `reproductionOp`. -/
theorem reproductionOp_def :
    reproductionOp =
      fun ε q x ↦ ∫ y, ∫ y', offspringKernel ε (x - (y + y') / 2) * (q y * q y') := by
  rfl

/-- Pointwise evaluation of `reproductionOp`. -/
@[simp]
theorem reproductionOp_apply (ε : ℝ) (q : ℝ → ℝ) (x : ℝ) :
    reproductionOp ε q x =
      ∫ y, ∫ y', offspringKernel ε (x - (y + y') / 2) * (q y * q y') := by
  rfl

/-- Infinitesimal sexual reproduction operator acting on an unnormalized population density
`n`. -/
noncomputable def infinitesimalOp (ε : ℝ) (n : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ z, n z)⁻¹ * reproductionOp ε n x

/-- Unapplied definitional equality for `infinitesimalOp`. -/
theorem infinitesimalOp_def :
    infinitesimalOp = fun ε n x ↦ (∫ z, n z)⁻¹ * reproductionOp ε n x := by
  rfl

/-- Pointwise evaluation of `infinitesimalOp`. -/
@[simp]
theorem infinitesimalOp_apply (ε : ℝ) (n : ℝ → ℝ) (x : ℝ) :
    infinitesimalOp ε n x = (∫ z, n z)⁻¹ * reproductionOp ε n x := by
  rfl

/-- Equivalence of `infinitesimalOp` with the double integral over normalized parental pairs. -/
theorem infinitesimalOp_eq_double_integral (ε : ℝ) (n : ℝ → ℝ) (x : ℝ) :
    infinitesimalOp ε n x =
      ∫ y, ∫ y', offspringKernel ε (x - (y + y') / 2) * (n y * n y' / ∫ z, n z) := by
  rw [infinitesimalOp_apply, reproductionOp_apply, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y' ↦ ?_)
  dsimp only
  rw [div_eq_mul_inv]
  ring

/-- Scaling relation expressing `infinitesimalOp` on `n` via `reproductionOp` on `n / ∫ n`. -/
theorem infinitesimalOp_eq_mul_reproductionOp_div {n : ℝ → ℝ} (hρ : ∫ z, n z ≠ 0) (ε x : ℝ) :
    infinitesimalOp ε n x =
      (∫ z, n z) * reproductionOp ε (fun y ↦ n y / ∫ z, n z) x := by
  rw [infinitesimalOp_apply, reproductionOp_apply, reproductionOp_apply]
  set ρ := ∫ z, n z
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y' ↦ ?_)
  dsimp only
  field_simp [hρ]

/-- Parental midpoint map `(y, y') ↦ (y + y') / 2` on trait pairs. -/
noncomputable def midpointMap (p : ℝ × ℝ) : ℝ := (p.1 + p.2) / 2

/-- Unapplied definitional equality for `midpointMap`. -/
theorem midpointMap_def : midpointMap = fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2 := by
  rfl

/-- Pointwise evaluation of `midpointMap`. -/
@[simp]
theorem midpointMap_apply (p : ℝ × ℝ) : midpointMap p = (p.1 + p.2) / 2 := by
  rfl

/-- Continuity of the parental midpoint map. -/
@[fun_prop]
theorem continuous_midpointMap : Continuous midpointMap := by
  rw [midpointMap_def]
  fun_prop

/-- Measurability of the parental midpoint map. -/
@[fun_prop]
theorem measurable_midpointMap : Measurable midpointMap :=
  continuous_midpointMap.measurable

/-- Gaussian offspring dispersion measure on `ℝ` with mean `0` and variance `ε ^ 2 / 2`. -/
noncomputable def offspringMeasure (ε : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 ⟨ε ^ 2 / 2, div_nonneg (sq_nonneg ε) zero_le_two⟩

/-- Unapplied definitional equality for `offspringMeasure`. -/
theorem offspringMeasure_def :
    offspringMeasure = fun ε ↦
      ProbabilityTheory.gaussianReal 0 ⟨ε ^ 2 / 2, div_nonneg (sq_nonneg ε) zero_le_two⟩ := by
  rfl

/-- Pointwise evaluation of `offspringMeasure`. -/
@[simp]
theorem offspringMeasure_apply (ε : ℝ) :
    offspringMeasure ε =
      ProbabilityTheory.gaussianReal 0 ⟨ε ^ 2 / 2, div_nonneg (sq_nonneg ε) zero_le_two⟩ := by
  rfl

/-- `offspringMeasure ε` is a probability measure for every `ε : ℝ`. -/
instance instIsProbabilityMeasureOffspringMeasure (ε : ℝ) :
    IsProbabilityMeasure (offspringMeasure ε) := by
  let v : ℝ≥0 := ⟨ε ^ 2 / 2, div_nonneg (sq_nonneg ε) zero_le_two⟩
  change IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v)
  infer_instance

/-- Measure-level sexual reproduction operator via parental midpoint pushforward and additive
convolution with `offspringMeasure ε`. -/
noncomputable def reproductionMeasure (ε : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  offspringMeasure ε ∗ ((μ.prod μ).map midpointMap)

/-- Unapplied definitional equality for `reproductionMeasure`. -/
theorem reproductionMeasure_def :
    reproductionMeasure = fun ε μ ↦ offspringMeasure ε ∗ ((μ.prod μ).map midpointMap) := by
  rfl

/-- Pointwise evaluation of `reproductionMeasure`. -/
@[simp]
theorem reproductionMeasure_apply (ε : ℝ) (μ : Measure ℝ) :
    reproductionMeasure ε μ = offspringMeasure ε ∗ ((μ.prod μ).map midpointMap) := by
  rfl

/-- `reproductionMeasure ε μ` preserves probability measures. -/
theorem isProbabilityMeasure_reproductionMeasure (ε : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (reproductionMeasure ε μ) := by
  rw [reproductionMeasure_apply]
  have hmap : IsProbabilityMeasure ((μ.prod μ).map midpointMap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_midpointMap.aemeasurable).mpr inferInstance
  exact Measure.probabilitymeasure_of_probabilitymeasures_conv _ _

/-- Normalized Gaussian trait density with mean `z` and variance `ε ^ 2`. -/
noncomputable def approxGaussianDens (ε z x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal z ⟨ε ^ 2, sq_nonneg ε⟩ x

/-- Unapplied definitional equality for `approxGaussianDens`. -/
theorem approxGaussianDens_def :
    approxGaussianDens =
      fun ε z x ↦ ProbabilityTheory.gaussianPDFReal z ⟨ε ^ 2, sq_nonneg ε⟩ x := by
  rfl

/-- Pointwise evaluation of `approxGaussianDens`. -/
@[simp]
theorem approxGaussianDens_apply (ε z x : ℝ) :
    approxGaussianDens ε z x =
      ProbabilityTheory.gaussianPDFReal z ⟨ε ^ 2, sq_nonneg ε⟩ x := by
  rfl

/-- Explicit exponential formula for `approxGaussianDens`. -/
theorem approxGaussianDens_eq (ε z x : ℝ) :
    approxGaussianDens ε z x =
      (Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ * Real.exp (-(x - z) ^ 2 / (2 * ε ^ 2)) := by
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  change ProbabilityTheory.gaussianPDFReal z v x = _
  rw [ProbabilityTheory.gaussianPDFReal_def]
  rfl

/-- For `0 < ε`, simplified prefactor `(ε * √(2 * π))⁻¹` for `approxGaussianDens`. -/
theorem approxGaussianDens_eq_of_pos {ε : ℝ} (hε : 0 < ε) (z x : ℝ) :
    approxGaussianDens ε z x =
      (ε * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - z) ^ 2 / (2 * ε ^ 2)) := by
  rw [approxGaussianDens_eq, show 2 * Real.pi * ε ^ 2 = ε ^ 2 * (2 * Real.pi) by ring,
    Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]

/-- Nonnegativity of `approxGaussianDens`. -/
theorem approxGaussianDens_nonneg (ε z x : ℝ) : 0 ≤ approxGaussianDens ε z x := by
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  change 0 ≤ ProbabilityTheory.gaussianPDFReal z v x
  exact ProbabilityTheory.gaussianPDFReal_nonneg z v x

/-- Integrability of `approxGaussianDens ε z` on `ℝ`. -/
@[fun_prop]
theorem integrable_approxGaussianDens (ε z : ℝ) : Integrable (approxGaussianDens ε z) := by
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  change Integrable (ProbabilityTheory.gaussianPDFReal z v)
  exact ProbabilityTheory.integrable_gaussianPDFReal z v

/-- For `0 < ε`, `approxGaussianDens ε z` integrates to `1` over `ℝ`. -/
theorem integral_approxGaussianDens_eq_one {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    ∫ x, approxGaussianDens ε z x = 1 := by
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  have hv : v ≠ 0 := by
    intro hv0
    have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal hv0
    have hpos : 0 < (v : ℝ) := sq_pos_of_pos hε
    linarith
  change (∫ x, ProbabilityTheory.gaussianPDFReal z v x) = 1
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one z hv

/-- Gaussian probability measure on `ℝ` with mean `z` and variance `ε ^ 2`. -/
noncomputable def approxGaussianMeasure (ε z : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal z ⟨ε ^ 2, sq_nonneg ε⟩

/-- Unapplied definitional equality for `approxGaussianMeasure`. -/
theorem approxGaussianMeasure_def :
    approxGaussianMeasure = fun ε z ↦ ProbabilityTheory.gaussianReal z ⟨ε ^ 2, sq_nonneg ε⟩ := by
  rfl

/-- Pointwise evaluation of `approxGaussianMeasure`. -/
@[simp]
theorem approxGaussianMeasure_apply (ε z : ℝ) :
    approxGaussianMeasure ε z = ProbabilityTheory.gaussianReal z ⟨ε ^ 2, sq_nonneg ε⟩ := by
  rfl

/-- `approxGaussianMeasure ε z` is a probability measure for all `ε, z : ℝ`. -/
instance instIsProbabilityMeasureApproxGaussianMeasure (ε z : ℝ) :
    IsProbabilityMeasure (approxGaussianMeasure ε z) := by
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  change IsProbabilityMeasure (ProbabilityTheory.gaussianReal z v)
  infer_instance

/-- Unrepaired Gaussian formula with prefactor `(√(2 * π * ε))⁻¹` as written in the source
text. -/
noncomputable def literalApproxGaussianDens (ε z x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(x - z) ^ 2 / (2 * ε ^ 2))

/-- Unapplied definitional equality for `literalApproxGaussianDens`. -/
theorem literalApproxGaussianDens_def :
    literalApproxGaussianDens = fun ε z x ↦
      (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(x - z) ^ 2 / (2 * ε ^ 2)) := by
  rfl

/-- Pointwise evaluation of `literalApproxGaussianDens`. -/
@[simp]
theorem literalApproxGaussianDens_apply (ε z x : ℝ) :
    literalApproxGaussianDens ε z x =
      (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(x - z) ^ 2 / (2 * ε ^ 2)) := by
  rfl

/-- For `0 < ε`, `literalApproxGaussianDens ε z` equals `√ε * approxGaussianDens ε z`, so its
total mass over `ℝ` is `√ε` rather than `1` whenever `ε ≠ 1`. -/
theorem integral_literalApproxGaussianDens {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    ∫ x, literalApproxGaussianDens ε z x = Real.sqrt ε := by
  have hpre : (Real.sqrt (2 * Real.pi * ε))⁻¹ =
      Real.sqrt ε * (ε * Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [Real.sqrt_mul (by positivity) ε]
    have hsqrt : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    field_simp [hsqrt, h2pi]
    exact (Real.sq_sqrt hε.le).symm
  have hpoint :
      ∀ x, literalApproxGaussianDens ε z x = Real.sqrt ε * approxGaussianDens ε z x := by
    intro x
    rw [literalApproxGaussianDens_apply, approxGaussianDens_eq_of_pos hε, hpre, mul_assoc]
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul, integral_approxGaussianDens_eq_one hε z, mul_one]

/-! ### 2. Population Size, Trait Distribution, Central Moments, and Measure Curves -/

/-- Total population size `ρ(t) = ∫ y, n(y, t)` at time `t`. -/
noncomputable def popSize (n : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y, n y t

/-- Unapplied definitional equality for `popSize`. -/
theorem popSize_def : popSize = fun n t ↦ ∫ y, n y t := by
  rfl

/-- Pointwise evaluation of `popSize`. -/
@[simp]
theorem popSize_apply (n : ℝ → ℝ → ℝ) (t : ℝ) : popSize n t = ∫ y, n y t := by
  rfl

/-- Normalized trait probability density `q(x, t) = n(x, t) / ρ(t)`. -/
noncomputable def traitDist (n : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  n x t / popSize n t

/-- Unapplied definitional equality for `traitDist`. -/
theorem traitDist_def : traitDist = fun n x t ↦ n x t / popSize n t := by
  rfl

/-- Pointwise evaluation of `traitDist`. -/
@[simp]
theorem traitDist_apply (n : ℝ → ℝ → ℝ) (x t : ℝ) : traitDist n x t = n x t / popSize n t := by
  rfl

/-- Measure on `ℝ` with density `ENNReal.ofReal ∘ f` with respect to Lebesgue measure. -/
noncomputable def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Unapplied definitional equality for `densityMeasure`. -/
theorem densityMeasure_def :
    densityMeasure = fun f ↦ MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  rfl

/-- Pointwise evaluation of `densityMeasure`. -/
@[simp]
theorem densityMeasure_apply (f : ℝ → ℝ) :
    densityMeasure f = MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  rfl

/-- For `ε ≠ 0`, `approxGaussianMeasure ε z` coincides with `densityMeasure` of
`approxGaussianDens ε z`. -/
theorem approxGaussianMeasure_eq_densityMeasure {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    approxGaussianMeasure ε z = densityMeasure (approxGaussianDens ε z) := by
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  have hv : v ≠ 0 := by
    intro hv0
    have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal hv0
    exact pow_ne_zero 2 hε h0
  change ProbabilityTheory.gaussianReal z v = densityMeasure (approxGaussianDens ε z)
  rw [densityMeasure_apply, ProbabilityTheory.gaussianReal_of_var_ne_zero z hv]
  rfl

/-- Normalized trait distribution measure on `ℝ` at time `t`. -/
noncomputable def traitMeasure (n : ℝ → ℝ → ℝ) (t : ℝ) : Measure ℝ :=
  densityMeasure (fun x ↦ traitDist n x t)

/-- Unapplied definitional equality for `traitMeasure`. -/
theorem traitMeasure_def :
    traitMeasure = fun n t ↦ densityMeasure (fun x ↦ traitDist n x t) := by
  rfl

/-- Pointwise evaluation of `traitMeasure`. -/
@[simp]
theorem traitMeasure_apply (n : ℝ → ℝ → ℝ) (t : ℝ) :
    traitMeasure n t = densityMeasure (fun x ↦ traitDist n x t) := by
  rfl

/-- Unnormalized population measure on `ℝ` at time `t`. -/
noncomputable def popMeasure (n : ℝ → ℝ → ℝ) (t : ℝ) : Measure ℝ :=
  densityMeasure (fun x ↦ n x t)

/-- Unapplied definitional equality for `popMeasure`. -/
theorem popMeasure_def : popMeasure = fun n t ↦ densityMeasure (fun x ↦ n x t) := by
  rfl

/-- Pointwise evaluation of `popMeasure`. -/
@[simp]
theorem popMeasure_apply (n : ℝ → ℝ → ℝ) (t : ℝ) :
    popMeasure n t = densityMeasure (fun x ↦ n x t) := by
  rfl

/-- Limiting monomorphic population finite-measure curve `t ↦ ρ(t) δ_{Z₀(t)}` on `(0, ∞)`. -/
noncomputable def limitingPopFiniteMeasure (ρ Z₀ : ℝ → ℝ) (hρ : ∀ t > 0, 0 ≤ ρ t)
    (t : Set.Ioi (0 : ℝ)) : MeasureTheory.FiniteMeasure ℝ :=
  let m : ℝ≥0 := ⟨ρ t.1, hρ t.1 t.2⟩
  m • (MeasureTheory.diracProba (Z₀ t.1)).toFiniteMeasure

/-- Unapplied definitional equality for `limitingPopFiniteMeasure`. -/
theorem limitingPopFiniteMeasure_def (ρ Z₀ : ℝ → ℝ) (hρ : ∀ t > 0, 0 ≤ ρ t) :
    limitingPopFiniteMeasure ρ Z₀ hρ = fun (t : Set.Ioi (0 : ℝ)) ↦
      let m : ℝ≥0 := ⟨ρ t.1, hρ t.1 t.2⟩
      m • (MeasureTheory.diracProba (Z₀ t.1)).toFiniteMeasure := by
  rfl

/-- Pointwise evaluation of `limitingPopFiniteMeasure`. -/
@[simp]
theorem limitingPopFiniteMeasure_apply (ρ Z₀ : ℝ → ℝ) (hρ : ∀ t > 0, 0 ≤ ρ t)
    (t : Set.Ioi (0 : ℝ)) :
    limitingPopFiniteMeasure ρ Z₀ hρ t =
      (let m : ℝ≥0 := ⟨ρ t.1, hρ t.1 t.2⟩
       m • (MeasureTheory.diracProba (Z₀ t.1)).toFiniteMeasure) := by
  rfl

/-- Coercing `limitingPopFiniteMeasure` to `Measure ℝ` yields
`ENNReal.ofReal (ρ t) • dirac (Z₀ t)`. -/
theorem limitingPopFiniteMeasure_toMeasure (ρ Z₀ : ℝ → ℝ) (hρ : ∀ t > 0, 0 ≤ ρ t)
    (t : Set.Ioi (0 : ℝ)) :
    (limitingPopFiniteMeasure ρ Z₀ hρ t : Measure ℝ) =
      ENNReal.ofReal (ρ t.1) • Measure.dirac (Z₀ t.1) := by
  rw [limitingPopFiniteMeasure_apply]
  let m : ℝ≥0 := ⟨ρ t.1, hρ t.1 t.2⟩
  change ((m • (MeasureTheory.diracProba (Z₀ t.1)).toFiniteMeasure : FiniteMeasure ℝ) :
    Measure ℝ) = _
  rw [MeasureTheory.FiniteMeasure.toMeasure_smul]
  have hdirac : (((MeasureTheory.diracProba (Z₀ t.1)).toFiniteMeasure : FiniteMeasure ℝ) :
      Measure ℝ) = Measure.dirac (Z₀ t.1) := rfl
  rw [hdirac]
  ext s _
  simp only [smul_apply, ENNReal.ofReal_eq_coe_nnreal (hρ t.1 t.2)]
  rfl

/-- Continuity of `limitingPopFiniteMeasure` in the weak topology on `FiniteMeasure ℝ` when `ρ`
and `Z₀` are continuous on `(0, ∞)`. -/
theorem continuous_limitingPopFiniteMeasure {ρ Z₀ : ℝ → ℝ} (hρ : ∀ t > 0, 0 ≤ ρ t)
    (hρ_cont : ContinuousOn ρ (Set.Ioi 0)) (hZ_cont : ContinuousOn Z₀ (Set.Ioi 0)) :
    Continuous (limitingPopFiniteMeasure ρ Z₀ hρ) := by
  let mFun : Set.Ioi (0 : ℝ) → ℝ≥0 := fun t ↦ ⟨ρ t.1, hρ t.1 t.2⟩
  have hρ' : Continuous mFun :=
    Continuous.subtype_mk (hρ_cont.comp_continuous continuous_subtype_val fun t ↦ t.2) _
  have hZ' : Continuous (fun t : Set.Ioi (0 : ℝ) ↦
      (MeasureTheory.diracProba (Z₀ t.1)).toFiniteMeasure) :=
    MeasureTheory.ProbabilityMeasure.toFiniteMeasure_continuous.comp
      (MeasureTheory.continuous_diracProba.comp
        (hZ_cont.comp_continuous continuous_subtype_val fun t ↦ t.2))
  have heq : limitingPopFiniteMeasure ρ Z₀ hρ =
      fun t ↦ mFun t • (MeasureTheory.diracProba (Z₀ t.1)).toFiniteMeasure := by
    ext t s
    rw [limitingPopFiniteMeasure_apply]
  rw [heq]
  exact hρ'.smul hZ'

/-- First moment (mean trait) `M₁(t) = ∫ x, x * q(x, t)` of a trait distribution `q`. -/
noncomputable def meanTrait (q : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, x * q x t

/-- Unapplied definitional equality for `meanTrait`. -/
theorem meanTrait_def : meanTrait = fun q t ↦ ∫ x, x * q x t := by
  rfl

/-- Pointwise evaluation of `meanTrait`. -/
@[simp]
theorem meanTrait_apply (q : ℝ → ℝ → ℝ) (t : ℝ) : meanTrait q t = ∫ x, x * q x t := by
  rfl

/-- Signed central moment of order `k` around `meanTrait q t`. -/
noncomputable def centralMoment (q : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x, (x - meanTrait q t) ^ k * q x t

/-- Unapplied definitional equality for `centralMoment`. -/
theorem centralMoment_def :
    centralMoment = fun q k t ↦ ∫ x, (x - meanTrait q t) ^ k * q x t := by
  rfl

/-- Pointwise evaluation of `centralMoment`. -/
@[simp]
theorem centralMoment_apply (q : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    centralMoment q k t = ∫ x, (x - meanTrait q t) ^ k * q x t := by
  rfl

/-- Absolute central moment of order `k` around `meanTrait q t`. -/
noncomputable def absCentralMoment (q : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x, |x - meanTrait q t| ^ k * q x t

/-- Unapplied definitional equality for `absCentralMoment`. -/
theorem absCentralMoment_def :
    absCentralMoment = fun q k t ↦ ∫ x, |x - meanTrait q t| ^ k * q x t := by
  rfl

/-- Pointwise evaluation of `absCentralMoment`. -/
@[simp]
theorem absCentralMoment_apply (q : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    absCentralMoment q k t = ∫ x, |x - meanTrait q t| ^ k * q x t := by
  rfl

/-- Shifted trait distribution `Q(x, t) = q(x + X(t), t)` centered around moving optimum
`X(t)`. -/
noncomputable def shiftedDist (q : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (x t : ℝ) : ℝ :=
  q (x + X t) t

/-- Unapplied definitional equality for `shiftedDist`. -/
theorem shiftedDist_def : shiftedDist = fun q X x t ↦ q (x + X t) t := by
  rfl

/-- Pointwise evaluation of `shiftedDist`. -/
@[simp]
theorem shiftedDist_apply (q : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (x t : ℝ) :
    shiftedDist q X x t = q (x + X t) t := by
  rfl

/-- Shifted mean trait `meanTrait q t - X t`. -/
noncomputable def shiftedMean (q : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  meanTrait q t - X t

/-- Unapplied definitional equality for `shiftedMean`. -/
theorem shiftedMean_def : shiftedMean = fun q X t ↦ meanTrait q t - X t := by
  rfl

/-- Pointwise evaluation of `shiftedMean`. -/
@[simp]
theorem shiftedMean_apply (q : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (t : ℝ) :
    shiftedMean q X t = meanTrait q t - X t := by
  rfl

/-- Trait-averaged observable `∫ y, q(y, t) * φ(y)` at time `t`. -/
noncomputable def traitAverage (φ : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y, q y t * φ y

/-- Unapplied definitional equality for `traitAverage`. -/
theorem traitAverage_def : traitAverage = fun φ q t ↦ ∫ y, q y t * φ y := by
  rfl

/-- Pointwise evaluation of `traitAverage`. -/
@[simp]
theorem traitAverage_apply (φ : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (t : ℝ) :
    traitAverage φ q t = ∫ y, q y t * φ y := by
  rfl

/-- Integral representation of `shiftedMean` as the first moment of `shiftedDist`. -/
theorem shiftedMean_eq_integral {q : ℝ → ℝ → ℝ} {t : ℝ} (X : ℝ → ℝ)
    (hq1 : ∫ x, q x t = 1) (hxq : Integrable (fun x ↦ x * q x t)) :
    ∫ x, x * shiftedDist q X x t = shiftedMean q X t := by
  have hq_int : Integrable (fun x ↦ q x t) :=
    Integrable.of_integral_ne_zero (by rw [hq1]; exact one_ne_zero)
  have hshift :
      (∫ x, x * shiftedDist q X x t) = ∫ y, (y - X t) * q y t := by
    simpa [shiftedDist_apply] using
      MeasureTheory.integral_add_right_eq_self (fun y ↦ (y - X t) * q y t) (X t)
  rw [hshift]
  have hsub : (fun y ↦ (y - X t) * q y t) = fun y ↦ y * q y t - X t * q y t := by
    ext y
    ring
  rw [hsub, MeasureTheory.integral_sub hxq (hq_int.const_mul (X t)),
    MeasureTheory.integral_const_mul, hq1, mul_one, shiftedMean_apply, meanTrait_apply]

/-- Translation invariance of central moments under the environmental coordinate shift `X(t)`. -/
theorem centralMoment_shifted_eq (q : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    (∫ x, (x - shiftedMean q X t) ^ k * shiftedDist q X x t) = centralMoment q k t := by
  have heq :
      (fun x ↦ (x - shiftedMean q X t) ^ k * shiftedDist q X x t) =
        fun x ↦ ((x + X t) - meanTrait q t) ^ k * q (x + X t) t := by
    ext x
    rw [shiftedMean_apply, shiftedDist_apply]
    ring_nf
  rw [heq,
    MeasureTheory.integral_add_right_eq_self (fun y ↦ (y - meanTrait q t) ^ k * q y t) (X t),
    centralMoment_apply]

/-- Zeroth central moment of a normalized trait density equals `1`. -/
theorem centralMoment_zero {q : ℝ → ℝ → ℝ} {t : ℝ} (hq1 : ∫ x, q x t = 1) :
    centralMoment q 0 t = 1 := by
  simpa [centralMoment_apply] using hq1

/-- First central moment of a normalized trait density with integrable first moment vanishes. -/
theorem centralMoment_one {q : ℝ → ℝ → ℝ} {t : ℝ} (hq1 : ∫ x, q x t = 1)
    (hxq : Integrable (fun x ↦ x * q x t)) :
    centralMoment q 1 t = 0 := by
  have hq_int : Integrable (fun x ↦ q x t) :=
    Integrable.of_integral_ne_zero (by rw [hq1]; exact one_ne_zero)
  rw [centralMoment_apply]
  have hsub : (fun x ↦ (x - meanTrait q t) ^ 1 * q x t) =
      fun x ↦ x * q x t - meanTrait q t * q x t := by
    ext x
    ring
  rw [hsub, MeasureTheory.integral_sub hxq (hq_int.const_mul (meanTrait q t)),
    MeasureTheory.integral_const_mul, hq1, mul_one, ← meanTrait_apply, sub_self]

/-- Even signed central moments agree identically with absolute central moments. -/
theorem centralMoment_even_eq_absCentralMoment (q : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    centralMoment q (2 * k) t = absCentralMoment q (2 * k) t := by
  rw [centralMoment_apply, absCentralMoment_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [pow_mul, pow_mul, sq_abs]

/-! ### 3. Second-Order Taylor-Lagrange Integral Remainder -/

/-- Second-order Taylor-Lagrange integral remainder `∫₀¹ (1 - σ) f''(X + σ(x - X)) dσ`. -/
noncomputable def taylorRemainder2 (f : ℝ → ℝ) (X x : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..1, (1 - σ) * iteratedDeriv 2 f (X + σ * (x - X))

/-- Unapplied definitional equality for `taylorRemainder2`. -/
theorem taylorRemainder2_def :
    taylorRemainder2 =
      fun f X x ↦ ∫ σ in (0 : ℝ)..1, (1 - σ) * iteratedDeriv 2 f (X + σ * (x - X)) := by
  rfl

/-- Pointwise evaluation of `taylorRemainder2`. -/
@[simp]
theorem taylorRemainder2_apply (f : ℝ → ℝ) (X x : ℝ) :
    taylorRemainder2 f X x =
      ∫ σ in (0 : ℝ)..1, (1 - σ) * iteratedDeriv 2 f (X + σ * (x - X)) := by
  rfl

/-- Exact first-order Taylor expansion with quadratic integral remainder for `C²` functions. -/
theorem eq_add_mul_deriv_add_sq_mul_taylorRemainder2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (X x : ℝ) :
    f x = f X + (x - X) * deriv f X + (x - X) ^ 2 * taylorRemainder2 f X x := by
  have hf0 : Differentiable ℝ f := by
    simpa [iteratedDeriv_zero] using hf.differentiable_iteratedDeriv 0 (by norm_num)
  have hf1 : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by norm_num)
  have hf2_eq : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hf2_cont : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  let g : ℝ → ℝ := fun σ ↦
    f (X + σ * (x - X)) + ((1 - σ) * (x - X)) * deriv f (X + σ * (x - X))
  have hg_deriv : ∀ σ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g ((x - X) ^ 2 * ((1 - σ) * iteratedDeriv 2 f (X + σ * (x - X)))) σ := by
    intro σ _
    have hφ : HasDerivAt (fun s : ℝ ↦ X + s * (x - X)) (x - X) σ := by
      simpa using (hasDerivAt_id σ).mul_const (x - X) |>.const_add X
    have hd1 : HasDerivAt (fun s ↦ f (X + s * (x - X)))
        (deriv f (X + σ * (x - X)) * (x - X)) σ :=
      (hf0 (X + σ * (x - X))).hasDerivAt.comp σ hφ
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * (x - X)) (-(x - X)) σ := by
      simpa using ((hasDerivAt_const σ (1 : ℝ)).sub (hasDerivAt_id σ)).mul_const (x - X)
    have hd2_inner : HasDerivAt (fun s ↦ deriv f (X + s * (x - X)))
        (iteratedDeriv 2 f (X + σ * (x - X)) * (x - X)) σ := by
      rw [hf2_eq]
      exact (hf1 (X + σ * (x - X))).hasDerivAt.comp σ hφ
    have hd2 : HasDerivAt (fun s ↦ ((1 - s) * (x - X)) * deriv f (X + s * (x - X)))
        (-(x - X) * deriv f (X + σ * (x - X)) +
          ((1 - σ) * (x - X)) * (iteratedDeriv 2 f (X + σ * (x - X)) * (x - X))) σ :=
      hlin.mul hd2_inner
    refine (hd1.add hd2).congr_deriv ?_
    ring
  have hint : IntervalIntegrable
      (fun σ ↦ (x - X) ^ 2 * ((1 - σ) * iteratedDeriv 2 f (X + σ * (x - X)))) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint
  rw [intervalIntegral.integral_const_mul, ← taylorRemainder2_apply] at hftc
  have hg1 : g 1 = f x := by simp [g]
  have hg0 : g 0 = f X + (x - X) * deriv f X := by simp [g]
  linarith

/-! ### 4. Approximate and Limiting Mean Trait ODEs and Single-Species PDE Solution -/

/-- Canonical adaptive-dynamics ODE solution predicate for the approximate mean trait `Z`. -/
def IsApproxMeanTrait (m : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (z₀ : ℝ) (Z : ℝ → ℝ) : Prop :=
  Z 0 = z₀ ∧ ContinuousOn Z (Set.Ici 0) ∧
    ∀ t ≥ 0, HasDerivWithinAt Z (-deriv (fun x ↦ m x t) (Z t - X t)) (Set.Ici 0) t

/-- Unapplied definitional equality for `IsApproxMeanTrait`. -/
theorem isApproxMeanTrait_def :
    IsApproxMeanTrait = fun m X z₀ Z ↦
      Z 0 = z₀ ∧ ContinuousOn Z (Set.Ici 0) ∧
        ∀ t ≥ 0, HasDerivWithinAt Z (-deriv (fun x ↦ m x t) (Z t - X t)) (Set.Ici 0) t := by
  rfl

/-- Logical characterization of `IsApproxMeanTrait`. -/
@[simp]
theorem isApproxMeanTrait_iff {m : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {z₀ : ℝ} {Z : ℝ → ℝ} :
    IsApproxMeanTrait m X z₀ Z ↔
      Z 0 = z₀ ∧ ContinuousOn Z (Set.Ici 0) ∧
        ∀ t ≥ 0, HasDerivWithinAt Z (-deriv (fun x ↦ m x t) (Z t - X t)) (Set.Ici 0) t := by
  rfl

/-- Limiting mean trait ODE solution predicate for `Z₀` driven by limiting mortality `m₀` and
environmental shift `X₀`. -/
def IsLimitingMeanTrait (m₀ : ℝ → ℝ → ℝ) (X₀ : ℝ → ℝ) (x₀ : ℝ) (Z₀ : ℝ → ℝ) : Prop :=
  Z₀ 0 = x₀ ∧ ContinuousOn Z₀ (Set.Ici 0) ∧
    ∀ t ≥ 0, HasDerivWithinAt Z₀ (-deriv (fun x ↦ m₀ x t) (Z₀ t - X₀ t)) (Set.Ici 0) t

/-- Unapplied definitional equality for `IsLimitingMeanTrait`. -/
theorem isLimitingMeanTrait_def :
    IsLimitingMeanTrait = IsApproxMeanTrait := by
  rfl

/-- Logical characterization of `IsLimitingMeanTrait`. -/
@[simp]
theorem isLimitingMeanTrait_iff {m₀ : ℝ → ℝ → ℝ} {X₀ : ℝ → ℝ} {x₀ : ℝ} {Z₀ : ℝ → ℝ} :
    IsLimitingMeanTrait m₀ X₀ x₀ Z₀ ↔
      Z₀ 0 = x₀ ∧ ContinuousOn Z₀ (Set.Ici 0) ∧
        ∀ t ≥ 0, HasDerivWithinAt Z₀ (-deriv (fun x ↦ m₀ x t) (Z₀ t - X₀ t)) (Set.Ici 0) t := by
  rfl

/-- Equivalence between `IsLimitingMeanTrait` and `IsApproxMeanTrait`. -/
theorem isLimitingMeanTrait_iff_isApproxMeanTrait
    {m₀ : ℝ → ℝ → ℝ} {X₀ : ℝ → ℝ} {x₀ : ℝ} {Z₀ : ℝ → ℝ} :
    IsLimitingMeanTrait m₀ X₀ x₀ Z₀ ↔ IsApproxMeanTrait m₀ X₀ x₀ Z₀ := by
  rfl

/-- Classical nonnegative exponentially-decaying solution predicate for the single-species
trait-structured integro-differential evolution equation on `ℝ × [0, ∞)`. -/
def IsSingleSpeciesSolution (ε κ : ℝ) (r : ℝ → ℝ) (mTilde : ℝ → ℝ → ℝ)
    (n₀ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) : Prop :=
  0 < ε ∧
  (∀ x, ∀ t ≥ 0, 0 ≤ n x t) ∧
  (∀ t ≥ 0, 0 < popSize n t) ∧
  (∀ t ≥ 0, Continuous (fun x ↦ n x t)) ∧
  ContinuousOn (Function.uncurry n) (Set.univ ×ˢ Set.Ici 0) ∧
  (∀ x, n x 0 = n₀ x) ∧
  (∃ β > 0, ∀ T ≥ 0, ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x,
    n x t ≤ C * Real.exp (-β * |x|)) ∧
  (∀ x, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ n x s)
    ((r t * infinitesimalOp ε (fun y ↦ n y t) x -
      (mTilde x t + κ * popSize n t) * n x t) / ε ^ 2) (Set.Ici 0) t)

/-- Unapplied definitional equality for `IsSingleSpeciesSolution`. -/
theorem isSingleSpeciesSolution_def :
    IsSingleSpeciesSolution = fun ε κ r mTilde n₀ n ↦
      0 < ε ∧
      (∀ x, ∀ t ≥ 0, 0 ≤ n x t) ∧
      (∀ t ≥ 0, 0 < popSize n t) ∧
      (∀ t ≥ 0, Continuous (fun x ↦ n x t)) ∧
      ContinuousOn (Function.uncurry n) (Set.univ ×ˢ Set.Ici 0) ∧
      (∀ x, n x 0 = n₀ x) ∧
      (∃ β > 0, ∀ T ≥ 0, ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x,
        n x t ≤ C * Real.exp (-β * |x|)) ∧
      (∀ x, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ n x s)
        ((r t * infinitesimalOp ε (fun y ↦ n y t) x -
          (mTilde x t + κ * popSize n t) * n x t) / ε ^ 2) (Set.Ici 0) t) := by
  rfl

/-- Logical characterization of `IsSingleSpeciesSolution`. -/
@[simp]
theorem isSingleSpeciesSolution_iff {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ}
    {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} :
    IsSingleSpeciesSolution ε κ r mTilde n₀ n ↔
      0 < ε ∧
      (∀ x, ∀ t ≥ 0, 0 ≤ n x t) ∧
      (∀ t ≥ 0, 0 < popSize n t) ∧
      (∀ t ≥ 0, Continuous (fun x ↦ n x t)) ∧
      ContinuousOn (Function.uncurry n) (Set.univ ×ˢ Set.Ici 0) ∧
      (∀ x, n x 0 = n₀ x) ∧
      (∃ β > 0, ∀ T ≥ 0, ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x,
        n x t ≤ C * Real.exp (-β * |x|)) ∧
      (∀ x, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ n x s)
        ((r t * infinitesimalOp ε (fun y ↦ n y t) x -
          (mTilde x t + κ * popSize n t) * n x t) / ε ^ 2) (Set.Ici 0) t) := by
  rfl

/-- Every polynomial moment of `n(·, t)` is integrable for a single-species solution at
`t ≥ 0`. -/
theorem IsSingleSpeciesSolution.integrable_pow_abs_mul
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ |x| ^ k * n x t) := by
  rcases isSingleSpeciesSolution_iff.mp hsol with
    ⟨_, hn_nonneg, _, hn_cont, _, _, ⟨β, hβ, htail⟩, _⟩
  rcases htail t ht with ⟨C, hC, hbound⟩
  have hdom : Integrable (fun x : ℝ ↦ C * ((k.factorial : ℝ) / (β / 2) ^ k) *
      Real.exp (-(β / 2 * |x|))) :=
    (TauCeti.integrable_exp_neg_mul_abs (half_pos hβ)).const_mul _
  refine hdom.mono' ((continuous_abs.pow k).mul (hn_cont t ht)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k) (hn_nonneg x t ht))]
  have hhalf : 0 < β / 2 := half_pos hβ
  have hterm : ((β / 2) * |x|) ^ k / (k.factorial : ℝ) ≤ Real.exp ((β / 2) * |x|) :=
    Real.pow_div_factorial_le_exp ((β / 2) * |x|) (mul_nonneg hhalf.le (abs_nonneg x)) k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hb_pos : 0 < (β / 2) ^ k := pow_pos hhalf k
  have hpow : |x| ^ k ≤ ((k.factorial : ℝ) / (β / 2) ^ k) * Real.exp ((β / 2) * |x|) := by
    rw [mul_pow] at hterm
    calc
      |x| ^ k = (((β / 2) ^ k * |x| ^ k) / (k.factorial : ℝ)) *
          ((k.factorial : ℝ) / (β / 2) ^ k) := by field_simp [hfac_pos.ne', hb_pos.ne']
      _ ≤ Real.exp ((β / 2) * |x|) * ((k.factorial : ℝ) / (β / 2) ^ k) :=
          mul_le_mul_of_nonneg_right hterm (div_nonneg hfac_pos.le hb_pos.le)
      _ = ((k.factorial : ℝ) / (β / 2) ^ k) * Real.exp ((β / 2) * |x|) := mul_comm _ _
  calc
    |x| ^ k * n x t ≤ (((k.factorial : ℝ) / (β / 2) ^ k) * Real.exp ((β / 2) * |x|)) *
        (C * Real.exp (-β * |x|)) :=
      mul_le_mul hpow (hbound t ⟨ht, le_rfl⟩ x) (hn_nonneg x t ht)
        (mul_nonneg (div_nonneg hfac_pos.le hb_pos.le) (Real.exp_pos _).le)
    _ = C * ((k.factorial : ℝ) / (β / 2) ^ k) *
        (Real.exp ((β / 2) * |x|) * Real.exp (-β * |x|)) := by ring
    _ = C * ((k.factorial : ℝ) / (β / 2) ^ k) * Real.exp (-(β / 2 * |x|)) := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- Integrability of `n(·, t)` for any single-species solution at `t ≥ 0`. -/
theorem IsSingleSpeciesSolution.integrable
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ n x t) := by
  simpa using hsol.integrable_pow_abs_mul 0 ht

/-- Normalization `∫ x, traitDist n x t = 1` for any single-species solution at `t ≥ 0`. -/
theorem IsSingleSpeciesSolution.integral_traitDist_eq_one
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, traitDist n x t = 1 := by
  have hpos : 0 < popSize n t := (isSingleSpeciesSolution_iff.mp hsol).2.2.1 t ht
  simp_rw [traitDist_apply, div_eq_mul_inv]
  rw [MeasureTheory.integral_mul_const, ← popSize_apply, mul_inv_cancel₀ hpos.ne']

/-- `traitMeasure n t` is a probability measure for any single-species solution at `t ≥ 0`. -/
theorem IsSingleSpeciesSolution.isProbabilityMeasure_traitMeasure
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (traitMeasure n t) where
  measure_univ := by
    have hs := isSingleSpeciesSolution_iff.mp hsol
    rw [traitMeasure_apply, densityMeasure_apply, MeasureTheory.withDensity_apply _ .univ,
      Measure.restrict_univ]
    have hpos : 0 < popSize n t := hs.2.2.1 t ht
    have hnn : 0 ≤ᵐ[volume] fun x ↦ traitDist n x t :=
      Filter.Eventually.of_forall fun x ↦ by
        change 0 ≤ traitDist n x t
        rw [traitDist_apply]
        exact div_nonneg (hs.2.1 x t ht) hpos.le
    have hint : Integrable (fun x ↦ traitDist n x t) := by
      simp_rw [traitDist_apply]
      exact (hsol.integrable ht).div_const _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
      hsol.integral_traitDist_eq_one ht, ENNReal.ofReal_one]

/-! ### 5. Single-Species Structural and Initial Hypotheses -/

/-- Spatial `C³` regularity and joint space-time continuity of `m` and `∂ₓm` on `ℝ × [0, ∞)`. -/
def HasMortalityRegularity (m : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ContDiff ℝ 3 (fun x ↦ m x t)) ∧
  ContinuousOn (Function.uncurry m) (Set.univ ×ˢ Set.Ici 0) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ m x p.2) p.1) (Set.univ ×ˢ Set.Ici 0)

/-- Unapplied definitional equality for `HasMortalityRegularity`. -/
theorem hasMortalityRegularity_def :
    HasMortalityRegularity = fun m ↦
      (∀ t ≥ 0, ContDiff ℝ 3 (fun x ↦ m x t)) ∧
      ContinuousOn (Function.uncurry m) (Set.univ ×ˢ Set.Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ m x p.2) p.1) (Set.univ ×ˢ Set.Ici 0) := by
  rfl

/-- Logical characterization of `HasMortalityRegularity`. -/
@[simp]
theorem hasMortalityRegularity_iff {m : ℝ → ℝ → ℝ} :
    HasMortalityRegularity m ↔
      (∀ t ≥ 0, ContDiff ℝ 3 (fun x ↦ m x t)) ∧
      ContinuousOn (Function.uncurry m) (Set.univ ×ˢ Set.Ici 0) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun x ↦ m x p.2) p.1) (Set.univ ×ˢ Set.Ici 0) := by
  rfl

/-- Nonnegativity and vanishing spatial infimum of the shifted mortality profile `m`. -/
def IsMortalityNonneg (m : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, ∀ t ≥ 0, 0 ≤ m x t) ∧ (∀ t ≥ 0, sInf (Set.range (fun x ↦ m x t)) = 0)

/-- Unapplied definitional equality for `IsMortalityNonneg`. -/
theorem isMortalityNonneg_def :
    IsMortalityNonneg = fun m ↦
      (∀ x, ∀ t ≥ 0, 0 ≤ m x t) ∧ (∀ t ≥ 0, sInf (Set.range (fun x ↦ m x t)) = 0) := by
  rfl

/-- Logical characterization of `IsMortalityNonneg`. -/
@[simp]
theorem isMortalityNonneg_iff {m : ℝ → ℝ → ℝ} :
    IsMortalityNonneg m ↔
      (∀ x, ∀ t ≥ 0, 0 ≤ m x t) ∧ (∀ t ≥ 0, sInf (Set.range (fun x ↦ m x t)) = 0) := by
  rfl

/-- Critical point at `0` and uniform strict spatial convexity of `m` on `(-L, L)`. -/
def IsMortalityLocallyConvex (L A₀ : ℝ) (m : ℝ → ℝ → ℝ) : Prop :=
  0 < L ∧ 0 < A₀ ∧ (∀ t ≥ 0, deriv (fun x ↦ m x t) 0 = 0) ∧
    (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, A₀ ≤ iteratedDeriv 2 (fun y ↦ m y t) x)

/-- Unapplied definitional equality for `IsMortalityLocallyConvex`. -/
theorem isMortalityLocallyConvex_def :
    IsMortalityLocallyConvex = fun L A₀ m ↦
      0 < L ∧ 0 < A₀ ∧ (∀ t ≥ 0, deriv (fun x ↦ m x t) 0 = 0) ∧
        (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, A₀ ≤ iteratedDeriv 2 (fun y ↦ m y t) x) := by
  rfl

/-- Logical characterization of `IsMortalityLocallyConvex`. -/
@[simp]
theorem isMortalityLocallyConvex_iff {L A₀ : ℝ} {m : ℝ → ℝ → ℝ} :
    IsMortalityLocallyConvex L A₀ m ↔
      0 < L ∧ 0 < A₀ ∧ (∀ t ≥ 0, deriv (fun x ↦ m x t) 0 = 0) ∧
        (∀ t ≥ 0, ∀ x ∈ Set.Ioo (-L) L, A₀ ≤ iteratedDeriv 2 (fun y ↦ m y t) x) := by
  rfl

/-- Strict separation `m(x, t) < r_L < r(t)` between mortality on `[-L, L]` and birth rate. -/
def IsBirthDominating (L r_L : ℝ) (r : ℝ → ℝ) (m : ℝ → ℝ → ℝ) : Prop :=
  0 < r_L ∧ ContinuousOn r (Set.Ici 0) ∧
    (∀ t ≥ 0, ∀ x ∈ Set.Icc (-L) L, m x t < r_L) ∧ (∀ t ≥ 0, r_L < r t)

/-- Unapplied definitional equality for `IsBirthDominating`. -/
theorem isBirthDominating_def :
    IsBirthDominating = fun L r_L r m ↦
      0 < r_L ∧ ContinuousOn r (Set.Ici 0) ∧
        (∀ t ≥ 0, ∀ x ∈ Set.Icc (-L) L, m x t < r_L) ∧ (∀ t ≥ 0, r_L < r t) := by
  rfl

/-- Logical characterization of `IsBirthDominating`. -/
@[simp]
theorem isBirthDominating_iff {L r_L : ℝ} {r : ℝ → ℝ} {m : ℝ → ℝ → ℝ} :
    IsBirthDominating L r_L r m ↔
      0 < r_L ∧ ContinuousOn r (Set.Ici 0) ∧
        (∀ t ≥ 0, ∀ x ∈ Set.Icc (-L) L, m x t < r_L) ∧ (∀ t ≥ 0, r_L < r t) := by
  rfl

/-- Polynomial growth bound of degree `p - 1` (`1 < p`) on the third spatial derivative of `m`. -/
def HasThirdDerivPolyGrowth (p : ℕ) (A_m : ℝ) (m : ℝ → ℝ → ℝ) : Prop :=
  1 < p ∧ 0 < A_m ∧
    ∀ t ≥ 0, ∀ x, |iteratedDeriv 3 (fun y ↦ m y t) x| ≤ A_m * (1 + |x| ^ (p - 1))

/-- Unapplied definitional equality for `HasThirdDerivPolyGrowth`. -/
theorem hasThirdDerivPolyGrowth_def :
    HasThirdDerivPolyGrowth = fun p A_m m ↦
      1 < p ∧ 0 < A_m ∧
        ∀ t ≥ 0, ∀ x, |iteratedDeriv 3 (fun y ↦ m y t) x| ≤ A_m * (1 + |x| ^ (p - 1)) := by
  rfl

/-- Logical characterization of `HasThirdDerivPolyGrowth`. -/
@[simp]
theorem hasThirdDerivPolyGrowth_iff {p : ℕ} {A_m : ℝ} {m : ℝ → ℝ → ℝ} :
    HasThirdDerivPolyGrowth p A_m m ↔
      1 < p ∧ 0 < A_m ∧
        ∀ t ≥ 0, ∀ x, |iteratedDeriv 3 (fun y ↦ m y t) x| ≤ A_m * (1 + |x| ^ (p - 1)) := by
  rfl

/-- Initial trait concentration, high-moment dissipation gap, and exponential tail bound on
`q`. -/
def IsInitiallyConcentrated (ε L r_L η C₁ C₂ β₀ : ℝ) (p k₀ : ℕ)
    (m : ℝ → ℝ → ℝ) (q : ℝ → ℝ → ℝ) : Prop :=
  2 * k₀ ≥ p + 4 ∧ 0 < η ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < β₀ ∧
  meanTrait q 0 ∈ Set.Ioo (-L) L ∧
  centralMoment q (2 * k₀) 0 ≤ C₁ * ε ^ (2 * k₀) ∧
  (∀ t ≥ 0, ∀ x ∈ Set.Icc (-L) L, m x t ≤ r_L * (1 - 2 / (4 : ℝ) ^ k₀) - η) ∧
  (∀ x, q x 0 ≤ C₂ * Real.exp (-β₀ * |x|))

/-- Unapplied definitional equality for `IsInitiallyConcentrated`. -/
theorem isInitiallyConcentrated_def :
    IsInitiallyConcentrated = fun ε L r_L η C₁ C₂ β₀ p k₀ m q ↦
      2 * k₀ ≥ p + 4 ∧ 0 < η ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < β₀ ∧
      meanTrait q 0 ∈ Set.Ioo (-L) L ∧
      centralMoment q (2 * k₀) 0 ≤ C₁ * ε ^ (2 * k₀) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Icc (-L) L, m x t ≤ r_L * (1 - 2 / (4 : ℝ) ^ k₀) - η) ∧
      (∀ x, q x 0 ≤ C₂ * Real.exp (-β₀ * |x|)) := by
  rfl

/-- Logical characterization of `IsInitiallyConcentrated`. -/
@[simp]
theorem isInitiallyConcentrated_iff {ε L r_L η C₁ C₂ β₀ : ℝ} {p k₀ : ℕ}
    {m : ℝ → ℝ → ℝ} {q : ℝ → ℝ → ℝ} :
    IsInitiallyConcentrated ε L r_L η C₁ C₂ β₀ p k₀ m q ↔
      2 * k₀ ≥ p + 4 ∧ 0 < η ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < β₀ ∧
      meanTrait q 0 ∈ Set.Ioo (-L) L ∧
      centralMoment q (2 * k₀) 0 ≤ C₁ * ε ^ (2 * k₀) ∧
      (∀ t ≥ 0, ∀ x ∈ Set.Icc (-L) L, m x t ≤ r_L * (1 - 2 / (4 : ℝ) ^ k₀) - η) ∧
      (∀ x, q x 0 ≤ C₂ * Real.exp (-β₀ * |x|)) := by
  rfl

/-- For `0 < ε`, the polynomial bound `centralMoment q (2 * k₀) 0 ≤ C₁ * ε ^ (2 * k₀)` is
equivalent to the negative-power rescaled bound `ε ^ (-(2 * k₀ : ℝ)) * centralMoment ... ≤ C₁`. -/
theorem centralMoment_le_mul_pow_iff_rpow_neg_mul_le {ε C₁ : ℝ} (hε : 0 < ε) (k₀ : ℕ)
    (q : ℝ → ℝ → ℝ) :
    centralMoment q (2 * k₀) 0 ≤ C₁ * ε ^ (2 * k₀) ↔
      ε ^ (-(2 * k₀ : ℝ)) * centralMoment q (2 * k₀) 0 ≤ C₁ := by
  have hpow_pos : 0 < ε ^ (2 * k₀) := pow_pos hε (2 * k₀)
  have hrpow : ε ^ (-(2 * k₀ : ℝ)) = (ε ^ (2 * k₀))⁻¹ := by
    rw [Real.rpow_neg hε.le, ← Nat.cast_ofNat, ← Nat.cast_mul, Real.rpow_natCast]
  rw [hrpow, inv_mul_le_iff₀ hpow_pos, mul_comm C₁]

/-- Quantitative `O(ε)` proximity of the initial mean trait `meanTrait q 0` to `x₀ ∈ (-L, L)`. -/
def HasInitialMeanNearLimit (L x₀ K_init : ℝ) (ε : ℝ) (q : ℝ → ℝ → ℝ) : Prop :=
  x₀ ∈ Set.Ioo (-L) L ∧ |meanTrait q 0 - x₀| ≤ K_init * ε

/-- Unapplied definitional equality for `HasInitialMeanNearLimit`. -/
theorem hasInitialMeanNearLimit_def :
    HasInitialMeanNearLimit = fun L x₀ K_init ε q ↦
      x₀ ∈ Set.Ioo (-L) L ∧ |meanTrait q 0 - x₀| ≤ K_init * ε := by
  rfl

/-- Logical characterization of `HasInitialMeanNearLimit`. -/
@[simp]
theorem hasInitialMeanNearLimit_iff {L x₀ K_init ε : ℝ} {q : ℝ → ℝ → ℝ} :
    HasInitialMeanNearLimit L x₀ K_init ε q ↔
      x₀ ∈ Set.Ioo (-L) L ∧ |meanTrait q 0 - x₀| ≤ K_init * ε := by
  rfl

/-- Uniform positive lower and upper bounds `0 < ρ_m ≤ popSize n 0 ≤ ρ_M` on initial mass. -/
def HasBoundedInitialMass (ρ_m ρ_M : ℝ) (n : ℝ → ℝ → ℝ) : Prop :=
  0 < ρ_m ∧ ρ_m ≤ popSize n 0 ∧ popSize n 0 ≤ ρ_M

/-- Unapplied definitional equality for `HasBoundedInitialMass`. -/
theorem hasBoundedInitialMass_def :
    HasBoundedInitialMass = fun ρ_m ρ_M n ↦
      0 < ρ_m ∧ ρ_m ≤ popSize n 0 ∧ popSize n 0 ≤ ρ_M := by
  rfl

/-- Logical characterization of `HasBoundedInitialMass`. -/
@[simp]
theorem hasBoundedInitialMass_iff {ρ_m ρ_M : ℝ} {n : ℝ → ℝ → ℝ} :
    HasBoundedInitialMass ρ_m ρ_M n ↔
      0 < ρ_m ∧ ρ_m ≤ popSize n 0 ∧ popSize n 0 ≤ ρ_M := by
  rfl

/-- Exponentially-weighted integral bound on the derivative of the moving optimum `X`. -/
def HasControlledOptimumDrift (ε η L_X : ℝ) (X : ℝ → ℝ) : Prop :=
  0 < L_X ∧ X 0 = 0 ∧ ContDiff ℝ 1 X ∧
    ∀ t ≥ 0, ∫ s in (0 : ℝ)..t, |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s)) < ε * L_X

/-- Unapplied definitional equality for `HasControlledOptimumDrift`. -/
theorem hasControlledOptimumDrift_def :
    HasControlledOptimumDrift = fun ε η L_X X ↦
      0 < L_X ∧ X 0 = 0 ∧ ContDiff ℝ 1 X ∧
        ∀ t ≥ 0,
          ∫ s in (0 : ℝ)..t, |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s)) < ε * L_X := by
  rfl

/-- Logical characterization of `HasControlledOptimumDrift`. -/
@[simp]
theorem hasControlledOptimumDrift_iff {ε η L_X : ℝ} {X : ℝ → ℝ} :
    HasControlledOptimumDrift ε η L_X X ↔
      0 < L_X ∧ X 0 = 0 ∧ ContDiff ℝ 1 X ∧
        ∀ t ≥ 0,
          ∫ s in (0 : ℝ)..t, |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s)) < ε * L_X := by
  rfl

/-- Uniform interior lag margin `|Z t - X t| ≤ L - γ` (`0 < γ < L`) on `[0, ∞)`. -/
def HasUniformLagMargin (L γ : ℝ) (Z X : ℝ → ℝ) : Prop :=
  0 < γ ∧ γ < L ∧ ∀ t ≥ 0, |Z t - X t| ≤ L - γ

/-- Unapplied definitional equality for `HasUniformLagMargin`. -/
theorem hasUniformLagMargin_def :
    HasUniformLagMargin = fun L γ Z X ↦
      0 < γ ∧ γ < L ∧ ∀ t ≥ 0, |Z t - X t| ≤ L - γ := by
  rfl

/-- Logical characterization of `HasUniformLagMargin`. -/
@[simp]
theorem hasUniformLagMargin_iff {L γ : ℝ} {Z X : ℝ → ℝ} :
    HasUniformLagMargin L γ Z X ↔
      0 < γ ∧ γ < L ∧ ∀ t ≥ 0, |Z t - X t| ≤ L - γ := by
  rfl

/-! ### 6. Predator-Prey Functional Response and Reduced Evolution Equation -/

/-- Holling Type II predation mortality factor `F(x, I, C) = f(x) * C / (1 + h * C * I) ^ 2`. -/
noncomputable def predationFactor (f : ℝ → ℝ) (h : ℝ) (x I C : ℝ) : ℝ :=
  f x * C / (1 + h * C * I) ^ 2

/-- Unapplied definitional equality for `predationFactor`. -/
theorem predationFactor_def :
    predationFactor = fun f h x I C ↦ f x * C / (1 + h * C * I) ^ 2 := by
  rfl

/-- Pointwise evaluation of `predationFactor`. -/
@[simp]
theorem predationFactor_apply (f : ℝ → ℝ) (h : ℝ) (x I C : ℝ) :
    predationFactor f h x I C = f x * C / (1 + h * C * I) ^ 2 := by
  rfl

/-- Monomorphic per-capita prey growth rate `G(x, I) = r₁ - (F(x, I, f(x)) + κ₁ - δ(x)) * I`. -/
noncomputable def preyGrowthRate (f δ : ℝ → ℝ) (r₁ κ₁ h : ℝ) (x I : ℝ) : ℝ :=
  r₁ - (predationFactor f h x I (f x) + κ₁ - δ x) * I

/-- Unapplied definitional equality for `preyGrowthRate`. -/
theorem preyGrowthRate_def :
    preyGrowthRate = fun f δ r₁ κ₁ h x I ↦
      r₁ - (predationFactor f h x I (f x) + κ₁ - δ x) * I := by
  rfl

/-- Pointwise evaluation of `preyGrowthRate`. -/
@[simp]
theorem preyGrowthRate_apply (f δ : ℝ → ℝ) (r₁ κ₁ h : ℝ) (x I : ℝ) :
    preyGrowthRate f δ r₁ κ₁ h x I = r₁ - (predationFactor f h x I (f x) + κ₁ - δ x) * I := by
  rfl

/-- Unrepaired prey growth rate expression containing `F(x, I, f(x)) ^ 2` as written in the source
display. -/
noncomputable def literalPreyGrowthRate (f δ : ℝ → ℝ) (r₁ κ₁ h : ℝ) (x I : ℝ) : ℝ :=
  r₁ - (predationFactor f h x I (f x) ^ 2 + κ₁ - δ x) * I

/-- Unapplied definitional equality for `literalPreyGrowthRate`. -/
theorem literalPreyGrowthRate_def :
    literalPreyGrowthRate = fun f δ r₁ κ₁ h x I ↦
      r₁ - (predationFactor f h x I (f x) ^ 2 + κ₁ - δ x) * I := by
  rfl

/-- Pointwise evaluation of `literalPreyGrowthRate`. -/
@[simp]
theorem literalPreyGrowthRate_apply (f δ : ℝ → ℝ) (r₁ κ₁ h : ℝ) (x I : ℝ) :
    literalPreyGrowthRate f δ r₁ κ₁ h x I =
      r₁ - (predationFactor f h x I (f x) ^ 2 + κ₁ - δ x) * I := by
  rfl

/-- Nonlocal state-dependent mortality rate `(F(x, ρ₁(t), f̄[q₁](t)) - δ(x)) * ρ₁(t)` in the
reduced predator-prey model. -/
noncomputable def predatorPreyMortality (f δ : ℝ → ℝ) (h : ℝ) (n : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (predationFactor f h x (popSize n t) (traitAverage f (traitDist n) t) - δ x) * popSize n t

/-- Unapplied definitional equality for `predatorPreyMortality`. -/
theorem predatorPreyMortality_def :
    predatorPreyMortality = fun f δ h n x t ↦
      (predationFactor f h x (popSize n t) (traitAverage f (traitDist n) t) - δ x) *
        popSize n t := by
  rfl

/-- Pointwise evaluation of `predatorPreyMortality`. -/
@[simp]
theorem predatorPreyMortality_apply (f δ : ℝ → ℝ) (h : ℝ) (n : ℝ → ℝ → ℝ) (x t : ℝ) :
    predatorPreyMortality f δ h n x t =
      (predationFactor f h x (popSize n t) (traitAverage f (traitDist n) t) - δ x) *
        popSize n t := by
  rfl

/-- Solution predicate for the reduced trait-structured predator-prey evolution equation. -/
def IsPredatorPreySolution (ε r₁ κ₁ h : ℝ) (f δ n₀ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) : Prop :=
  IsSingleSpeciesSolution ε κ₁ (fun _ ↦ r₁) (predatorPreyMortality f δ h n) n₀ n

/-- Unapplied definitional equality for `IsPredatorPreySolution`. -/
theorem isPredatorPreySolution_def :
    IsPredatorPreySolution = fun ε r₁ κ₁ h f δ n₀ n ↦
      IsSingleSpeciesSolution ε κ₁ (fun _ ↦ r₁) (predatorPreyMortality f δ h n) n₀ n := by
  rfl

/-- Logical characterization of `IsPredatorPreySolution`. -/
@[simp]
theorem isPredatorPreySolution_iff {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} :
    IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n ↔
      0 < ε ∧
      (∀ x, ∀ t ≥ 0, 0 ≤ n x t) ∧
      (∀ t ≥ 0, 0 < popSize n t) ∧
      (∀ t ≥ 0, Continuous (fun x ↦ n x t)) ∧
      ContinuousOn (Function.uncurry n) (Set.univ ×ˢ Set.Ici 0) ∧
      (∀ x, n x 0 = n₀ x) ∧
      (∃ β > 0, ∀ T ≥ 0, ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x,
        n x t ≤ C * Real.exp (-β * |x|)) ∧
      (∀ x, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ n x s)
        ((r₁ * infinitesimalOp ε (fun y ↦ n y t) x -
          (predatorPreyMortality f δ h n x t + κ₁ * popSize n t) * n x t) / ε ^ 2)
        (Set.Ici 0) t) := by
  exact isSingleSpeciesSolution_iff

/-- Equivalence between `IsPredatorPreySolution` and `IsSingleSpeciesSolution` with mortality
`predatorPreyMortality`. -/
theorem isPredatorPreySolution_iff_isSingleSpeciesSolution
    {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} :
    IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n ↔
      IsSingleSpeciesSolution ε κ₁ (fun _ ↦ r₁) (predatorPreyMortality f δ h n) n₀ n := by
  rfl

/-- Shifting `c * popSize n t` from the competition coefficient `κ₁` into the mortality profile
preserves `IsSingleSpeciesSolution` (enabling nonnegative shifted mortality in the predator-prey
reduction). -/
theorem isSingleSpeciesSolution_predatorPrey_shift
    {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n) (c : ℝ) :
    IsSingleSpeciesSolution ε (κ₁ - c) (fun _ ↦ r₁)
      (fun x t ↦ predatorPreyMortality f δ h n x t + c * popSize n t) n₀ n := by
  rcases isPredatorPreySolution_iff.mp hsol with
    ⟨hε, hnn, hpos, hcont, huncurry, hinit, htail, hderiv⟩
  rw [isSingleSpeciesSolution_iff]
  refine ⟨hε, hnn, hpos, hcont, huncurry, hinit, htail, fun x t ht ↦ ?_⟩
  refine (hderiv x t ht).congr_deriv ?_
  ring

/-! ### 7. Duhamel Differential Inequality and Equality Helpers on `[0, ∞)` -/

/-- Integrating-factor Duhamel differential inequality on `[0, T]` for functions that are
right-differentiable within `[0, ∞)`. -/
theorem le_duhamel_of_hasDerivWithinAt_Ici {T : ℝ} (hT : 0 ≤ T)
    {u u' a b : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T))
    (ha : ContinuousOn a (Set.Icc 0 T))
    (hb : ContinuousOn b (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u (u' t) (Set.Ici 0) t)
    (hineq : ∀ t ∈ Set.Ico 0 T, u' t + a t * u t ≤ b t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t ≤ u 0 * Real.exp (-∫ τ in (0 : ℝ)..t, a τ) +
      ∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ τ in s..t, a τ) := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min T x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x, clamp x ∈ Set.Icc 0 T := fun x ↦
    ⟨le_max_left 0 _, max_le hT (min_le_left T x)⟩
  have hclamp_eq : ∀ x ∈ Set.Icc 0 T, clamp x = x := fun x hx ↦
    (max_eq_right (by simpa [min_eq_right hx.2] using hx.1)).trans (min_eq_right hx.2)
  let aExt : ℝ → ℝ := fun x ↦ a (clamp x)
  have haExt_cont : Continuous aExt := ha.comp_continuous hclamp_cont hclamp_mem
  let A : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, aExt τ
  have hA_deriv : ∀ s, HasDerivAt A (aExt s) s := fun s ↦
    (haExt_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hA_cont : Continuous A :=
    continuous_iff_continuousAt.mpr fun s ↦ (hA_deriv s).continuousAt
  have hA_eq : ∀ s ∈ Set.Icc 0 T, A s = ∫ τ in (0 : ℝ)..s, a τ := by
    intro s hs
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hτ
    exact congrArg a (hclamp_eq τ ⟨hτ.1, hτ.2.trans hs.2⟩)
  let g : ℝ → ℝ := fun s ↦ u s * Real.exp (A s)
  let g' : ℝ → ℝ := fun s ↦ (u' s + a s * u s) * Real.exp (A s)
  let φ : ℝ → ℝ := fun s ↦ b s * Real.exp (A s)
  have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    (hu.mono hsub_t).mul (Real.continuous_exp.comp hA_cont).continuousOn
  have hφ_int : IntegrableOn φ (Set.Icc 0 t) :=
    ((hb.mono hsub_t).mul (Real.continuous_exp.comp hA_cont).continuousOn).integrableOn_Icc
  have hg_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivWithinAt g (g' s) (Set.Ioi s) s := by
    intro s hs
    have hs_Ico : s ∈ Set.Ico 0 T := ⟨hs.1.le, hs.2.trans_le ht.2⟩
    have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hu_s : HasDerivWithinAt u (u' s) (Set.Ioi s) s :=
      (hderiv s hs_Ico).mono fun y hy ↦ (hs.1.trans hy).le
    have hexp_at : HasDerivAt (fun y ↦ Real.exp (A y)) (Real.exp (A s) * aExt s) s :=
      (Real.hasDerivAt_exp (A s)).comp s (hA_deriv s)
    have hexp_s : HasDerivWithinAt (fun y ↦ Real.exp (A y))
        (a s * Real.exp (A s)) (Set.Ioi s) s := by
      refine hexp_at.hasDerivWithinAt.congr_deriv ?_
      dsimp [aExt]
      rw [hclamp_eq s hs_Icc, mul_comm]
    refine (hu_s.mul hexp_s).congr_deriv ?_
    ring
  have hg_le : ∀ s ∈ Set.Ioo 0 t, g' s ≤ φ s := fun s hs ↦
    mul_le_mul_of_nonneg_right (hineq s ⟨hs.1.le, hs.2.trans_le ht.2⟩) (Real.exp_pos (A s)).le
  have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    ht.1 hg_cont hg_deriv hφ_int hg_le
  have hg0 : g 0 = u 0 := by simp [g, A]
  rw [hg0] at hftc
  have hmul := mul_le_mul_of_nonneg_right hftc (Real.exp_pos (-A t)).le
  have hlhs : (g t - u 0) * Real.exp (-A t) = u t - u 0 * Real.exp (-A t) := by
    dsimp [g]
    rw [sub_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hrhs : (∫ s in (0 : ℝ)..t, φ s) * Real.exp (-A t) =
      ∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ τ in s..t, a τ) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp [φ]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    have hadj : (∫ τ in (0 : ℝ)..s, a τ) + (∫ τ in s..t, a τ) = ∫ τ in (0 : ℝ)..t, a τ :=
      intervalIntegral.integral_add_adjacent_intervals
        ((ha.mono (Set.Icc_subset_Icc_right hsT.2)).intervalIntegrable_of_Icc hs.1)
        ((ha.mono (Set.Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hs.2)
    rw [hA_eq s hsT, hA_eq t ht]
    linarith
  rw [hlhs, hrhs, hA_eq t ht] at hmul
  linarith

/-- Integrating-factor Duhamel representation formula on `[0, T]` for `u' + a * u = b`. -/
theorem eq_duhamel_of_hasDerivWithinAt_Ici {T : ℝ} (hT : 0 ≤ T)
    {u u' a b : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T))
    (ha : ContinuousOn a (Set.Icc 0 T))
    (hb : ContinuousOn b (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u (u' t) (Set.Ici 0) t)
    (heq : ∀ t ∈ Set.Ico 0 T, u' t + a t * u t = b t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t = u 0 * Real.exp (-∫ τ in (0 : ℝ)..t, a τ) +
      ∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ τ in s..t, a τ) := by
  have hle := le_duhamel_of_hasDerivWithinAt_Ici hT hu ha hb hderiv
    (fun s hs ↦ (heq s hs).le) ht
  have hge := le_duhamel_of_hasDerivWithinAt_Ici hT
    (u := fun x ↦ -u x) (u' := fun x ↦ -u' x) (a := a) (b := fun x ↦ -b x)
    hu.neg ha hb.neg
    (fun s hs ↦ (hderiv s hs).neg)
    (fun s hs ↦ by linarith [heq s hs]) ht
  have hint_neg :
      (∫ s in (0 : ℝ)..t, -b s * Real.exp (-∫ τ in s..t, a τ)) =
        -(∫ s in (0 : ℝ)..t, b s * Real.exp (-∫ τ in s..t, a τ)) := by
    simp_rw [neg_mul]
    exact intervalIntegral.integral_neg
  linarith

/-- Constant-rate specialization of `le_duhamel_of_hasDerivWithinAt_Ici` for `u' + c * u ≤ b`. -/
theorem le_duhamel_const_of_hasDerivWithinAt_Ici {T c : ℝ} (hT : 0 ≤ T)
    {u u' b : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hb : ContinuousOn b (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u (u' t) (Set.Ici 0) t)
    (hineq : ∀ t ∈ Set.Ico 0 T, u' t + c * u t ≤ b t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t ≤ u 0 * Real.exp (-c * t) +
      ∫ s in (0 : ℝ)..t, b s * Real.exp (-c * (t - s)) := by
  have h := le_duhamel_of_hasDerivWithinAt_Ici hT hu continuousOn_const hb hderiv hineq ht
  simpa [intervalIntegral.integral_const, smul_eq_mul, neg_mul, mul_comm c] using h

/-- Constant-rate specialization of `eq_duhamel_of_hasDerivWithinAt_Ici` for `u' + c * u = b`. -/
theorem eq_duhamel_const_of_hasDerivWithinAt_Ici {T c : ℝ} (hT : 0 ≤ T)
    {u u' b : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hb : ContinuousOn b (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u (u' t) (Set.Ici 0) t)
    (heq : ∀ t ∈ Set.Ico 0 T, u' t + c * u t = b t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t = u 0 * Real.exp (-c * t) +
      ∫ s in (0 : ℝ)..t, b s * Real.exp (-c * (t - s)) := by
  have h := eq_duhamel_of_hasDerivWithinAt_Ici hT hu continuousOn_const hb hderiv heq ht
  simpa [intervalIntegral.integral_const, smul_eq_mul, neg_mul, mul_comm c] using h

end Papers.arxiv_2501_07379
