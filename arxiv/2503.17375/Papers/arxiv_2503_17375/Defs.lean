module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott A. McKinley, Gary A. Hoover,
   "Inequality and Mobility in a Minimal Model for Evolving Income Distributions",
   arXiv:2503.17375 (v1), https://arxiv.org/abs/2503.17375. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.LogNormal.Quantile
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Core Definitions, PDE Derivation, and Residual Scores for `arXiv:2503.17375v1`

This module formalizes the foundational definitions and structural properties from Sections 1.2,
2, 3 (introduction), and 4 of McKinley and Hoover (*Inequality and Mobility in a Minimal Model
for Evolving Income Distributions*, `arXiv:2503.17375v1`) under standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2503.17375».quantileOfMeasure`, `growthIncidenceCurve`, `measureGIC` —
  time-indexed quantiles and the Growth Incidence Curve (GIC).
* `Papers.«arxiv-2503.17375».mobility`, `measureMobility`, `cohortMobility` — `(P₁ → P₂)`-mobility
  and its realization via a cohort income random variable.
* `Papers.«arxiv-2503.17375».infinitesimalMean`, `infinitesimalVar`, `IsAdmissibleGrowthVar` —
  the infinitesimal mean `α(p)` and variance `β` associated with `(R, V)`.
* `Papers.«arxiv-2503.17375».IsAdmissibleInitialPDF`, `IsIncomePDFSolution`,
  `IsIncomeCDFSolution`, `IsAgentIncomeProcess` — initial density assumptions, the population PDEs
  for the PDF `f` and CDF `F`, and the companion agent-based Itô SDE model.
* `Papers.«arxiv-2503.17375».quantileResidualScore`, `gicResidualScore` — normalized squared
  percentage residual score functions `QRS` and `GICRS`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_17375

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

/-! ### Section 1.2: Quantiles, Growth Incidence Curves, and `(P₁ → P₂)`-Mobility -/

/-- Time-indexed `p`-quantile `Q_p(t)` of a family of measures `μ : ℝ → Measure ℝ`. -/
def quantileOfMeasure (μ : ℝ → Measure ℝ) (p t : ℝ) : ℝ := (μ t).quantile p

/-- Unapplied definitional equation for `quantileOfMeasure`. -/
theorem quantileOfMeasure_def :
    quantileOfMeasure = fun (μ : ℝ → Measure ℝ) (p t : ℝ) ↦ (μ t).quantile p := (rfl)

/-- Applied characterization of `quantileOfMeasure`. -/
@[simp, grind =]
theorem quantileOfMeasure_apply (μ : ℝ → Measure ℝ) (p t : ℝ) :
    quantileOfMeasure μ p t = (μ t).quantile p := (rfl)

/-- The Growth Incidence Curve (GIC): annual percentage growth rate of the `100p`-th percentile
from time `t` to `t + 1`. -/
def growthIncidenceCurve (Q : ℝ → ℝ → ℝ) (p t : ℝ) : ℝ := 100 * (Q p (t + 1) / Q p t - 1)

/-- Unapplied definitional equation for `growthIncidenceCurve`. -/
theorem growthIncidenceCurve_def :
    growthIncidenceCurve = fun (Q : ℝ → ℝ → ℝ) (p t : ℝ) ↦ 100 * (Q p (t + 1) / Q p t - 1) :=
  (rfl)

/-- Applied characterization of `growthIncidenceCurve`. -/
@[simp, grind =]
theorem growthIncidenceCurve_apply (Q : ℝ → ℝ → ℝ) (p t : ℝ) :
    growthIncidenceCurve Q p t = 100 * (Q p (t + 1) / Q p t - 1) := (rfl)

/-- The Growth Incidence Curve of a time-indexed family of income distributions `μ`. -/
def measureGIC (μ : ℝ → Measure ℝ) (p t : ℝ) : ℝ :=
  growthIncidenceCurve (quantileOfMeasure μ) p t

/-- Unapplied definitional equation for `measureGIC`. -/
theorem measureGIC_def :
    measureGIC = fun (μ : ℝ → Measure ℝ) (p t : ℝ) ↦
      growthIncidenceCurve (quantileOfMeasure μ) p t := (rfl)

/-- Applied characterization of `measureGIC`. -/
@[simp, grind =]
theorem measureGIC_apply (μ : ℝ → Measure ℝ) (p t : ℝ) :
    measureGIC μ p t = growthIncidenceCurve (quantileOfMeasure μ) p t := (rfl)

/-- The `(P₁ → P₂)`-mobility `M(T₀, T₁, T₂; P₁, P₂)` defined via the transition law
`κ T₁ x T₂` starting from `Q T₀ (P₁ / 100) T₁` and the target threshold `Q T₀ (P₂ / 100) T₂`. -/
def mobility (κ : ℝ → ℝ → ℝ → Measure ℝ) (Q : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ P₁ P₂ : ℝ) : ℝ :=
  (κ T₁ (Q T₀ (P₁ / 100) T₁) T₂).real (Set.Ici (Q T₀ (P₂ / 100) T₂))

/-- Unapplied definitional equation for `mobility`. -/
theorem mobility_def :
    mobility = fun (κ : ℝ → ℝ → ℝ → Measure ℝ) (Q : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ P₁ P₂ : ℝ) ↦
      (κ T₁ (Q T₀ (P₁ / 100) T₁) T₂).real (Set.Ici (Q T₀ (P₂ / 100) T₂)) := (rfl)

/-- Applied characterization of `mobility`. -/
@[simp, grind =]
theorem mobility_apply (κ : ℝ → ℝ → ℝ → Measure ℝ) (Q : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ P₁ P₂ : ℝ) :
    mobility κ Q T₀ T₁ T₂ P₁ P₂ =
      (κ T₁ (Q T₀ (P₁ / 100) T₁) T₂).real (Set.Ici (Q T₀ (P₂ / 100) T₂)) := (rfl)

/-- `(P₁ → P₂)`-mobility is always nonnegative. -/
theorem mobility_nonneg (κ : ℝ → ℝ → ℝ → Measure ℝ) (Q : ℝ → ℝ → ℝ → ℝ)
    (T₀ T₁ T₂ P₁ P₂ : ℝ) : 0 ≤ mobility κ Q T₀ T₁ T₂ P₁ P₂ :=
  MeasureTheory.measureReal_nonneg

/-- When the transition distribution is a probability measure, `(P₁ → P₂)`-mobility is at most
`1`. -/
theorem mobility_le_one (κ : ℝ → ℝ → ℝ → Measure ℝ) (Q : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ P₁ P₂ : ℝ)
    [IsProbabilityMeasure (κ T₁ (Q T₀ (P₁ / 100) T₁) T₂)] :
    mobility κ Q T₀ T₁ T₂ P₁ P₂ ≤ 1 :=
  MeasureTheory.measureReal_le_one

/-- Measure-valued `(P₁ → P₂)`-mobility using the quantile family `quantileOfMeasure (μ T₀)`. -/
def measureMobility (κ : ℝ → ℝ → ℝ → Measure ℝ) (μ : ℝ → ℝ → Measure ℝ)
    (T₀ T₁ T₂ P₁ P₂ : ℝ) : ℝ :=
  mobility κ (fun t₀ ↦ quantileOfMeasure (μ t₀)) T₀ T₁ T₂ P₁ P₂

/-- Unapplied definitional equation for `measureMobility`. -/
theorem measureMobility_def :
    measureMobility = fun (κ : ℝ → ℝ → ℝ → Measure ℝ) (μ : ℝ → ℝ → Measure ℝ)
      (T₀ T₁ T₂ P₁ P₂ : ℝ) ↦
      mobility κ (fun t₀ ↦ quantileOfMeasure (μ t₀)) T₀ T₁ T₂ P₁ P₂ := (rfl)

/-- Applied characterization of `measureMobility`. -/
@[simp, grind =]
theorem measureMobility_apply (κ : ℝ → ℝ → ℝ → Measure ℝ) (μ : ℝ → ℝ → Measure ℝ)
    (T₀ T₁ T₂ P₁ P₂ : ℝ) :
    measureMobility κ μ T₀ T₁ T₂ P₁ P₂ =
      mobility κ (fun t₀ ↦ quantileOfMeasure (μ t₀)) T₀ T₁ T₂ P₁ P₂ := (rfl)

/-- Cohort mobility computed directly from a stochastic process `X` on `(Ω, P)`: the probability
that `X T₂` reaches or exceeds the `P₂`-th percentile threshold `Q (P₂ / 100) T₂`. -/
def cohortMobility {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (Q : ℝ → ℝ → ℝ) (T₂ P₂ : ℝ) : ℝ :=
  P.real {ω | Q (P₂ / 100) T₂ ≤ X T₂ ω}

/-- Unapplied definitional equation for `cohortMobility`. -/
theorem cohortMobility_def {Ω : Type*} [MeasurableSpace Ω] :
    (cohortMobility : Measure Ω → (ℝ → Ω → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) =
      fun P X Q T₂ P₂ ↦ P.real {ω | Q (P₂ / 100) T₂ ≤ X T₂ ω} := (rfl)

/-- Applied characterization of `cohortMobility`. -/
@[simp, grind =]
theorem cohortMobility_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) (Q : ℝ → ℝ → ℝ) (T₂ P₂ : ℝ) :
    cohortMobility P X Q T₂ P₂ = P.real {ω | Q (P₂ / 100) T₂ ≤ X T₂ ω} := (rfl)

/-- If `X T₂` has law equal to the transition kernel starting at `Q T₀ (P₁ / 100) T₁`, then the
cohort tail probability agrees with `(P₁ → P₂)`-mobility. -/
theorem cohortMobility_eq_mobility {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {κ : ℝ → ℝ → ℝ → Measure ℝ} {Q : ℝ → ℝ → ℝ → ℝ}
    {T₀ T₁ T₂ P₁ P₂ : ℝ}
    (hX : HasLaw (X T₂) (κ T₁ (Q T₀ (P₁ / 100) T₁) T₂) P) :
    cohortMobility P X (Q T₀) T₂ P₂ = mobility κ Q T₀ T₁ T₂ P₁ P₂ := by
  rw [cohortMobility_apply, mobility_apply, ← hX.map_eq, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def,
    Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici]
  rfl

/-! ### Section 2: Growth, Variation, PDE Model, and Agent-Based Model -/

/-- Infinitesimal mean growth rate `α(p) = log (1 + R(p) / 100)`. -/
def infinitesimalMean (R : ℝ → ℝ) (p : ℝ) : ℝ := Real.log (1 + R p / 100)

/-- Unapplied definitional equation for `infinitesimalMean`. -/
theorem infinitesimalMean_def :
    infinitesimalMean = fun (R : ℝ → ℝ) (p : ℝ) ↦ Real.log (1 + R p / 100) := (rfl)

/-- Applied characterization of `infinitesimalMean`. -/
@[simp, grind =]
theorem infinitesimalMean_apply (R : ℝ → ℝ) (p : ℝ) :
    infinitesimalMean R p = Real.log (1 + R p / 100) := (rfl)

/-- Infinitesimal variance parameter `β = (1 / 2) * log (1 + (V / 100)^2)`. -/
def infinitesimalVar (V : ℝ) : ℝ := (1 / 2) * Real.log (1 + (V / 100) ^ 2)

/-- Unapplied definitional equation for `infinitesimalVar`. -/
theorem infinitesimalVar_def :
    infinitesimalVar = fun (V : ℝ) ↦ (1 / 2) * Real.log (1 + (V / 100) ^ 2) := (rfl)

/-- Applied characterization of `infinitesimalVar`. -/
@[simp, grind =]
theorem infinitesimalVar_apply (V : ℝ) :
    infinitesimalVar V = (1 / 2) * Real.log (1 + (V / 100) ^ 2) := (rfl)

/-- Admissibility of `(R, V)`: `R` is `C¹` and nondecreasing on `[0, 1]`, nonnegative on `[0, 1]`,
satisfies `R(0) > -100`, and `V ≥ 0`. -/
def IsAdmissibleGrowthVar (R : ℝ → ℝ) (V : ℝ) : Prop :=
  ContDiffOn ℝ 1 R (Set.Icc 0 1) ∧ MonotoneOn R (Set.Icc 0 1) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ R p) ∧ -100 < R 0 ∧ 0 ≤ V

/-- Unapplied definitional equation for `IsAdmissibleGrowthVar`. -/
theorem isAdmissibleGrowthVar_def :
    IsAdmissibleGrowthVar = fun (R : ℝ → ℝ) (V : ℝ) ↦
      ContDiffOn ℝ 1 R (Set.Icc 0 1) ∧ MonotoneOn R (Set.Icc 0 1) ∧
        (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ R p) ∧ -100 < R 0 ∧ 0 ≤ V := (rfl)

/-- Characterization of `IsAdmissibleGrowthVar`. -/
@[simp, grind =]
theorem isAdmissibleGrowthVar_iff (R : ℝ → ℝ) (V : ℝ) :
    IsAdmissibleGrowthVar R V ↔
      ContDiffOn ℝ 1 R (Set.Icc 0 1) ∧ MonotoneOn R (Set.Icc 0 1) ∧
        (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ R p) ∧ -100 < R 0 ∧ 0 ≤ V := Iff.rfl

/-- Exponential of `infinitesimalMean R p` when `R p > -100`. -/
theorem exp_infinitesimalMean {R : ℝ → ℝ} {p : ℝ} (hR : -100 < R p) :
    Real.exp (infinitesimalMean R p) = 1 + R p / 100 := by
  rw [infinitesimalMean_apply, Real.exp_log (by linarith)]

/-- Exponential of `2 * infinitesimalVar V`. -/
theorem exp_two_mul_infinitesimalVar (V : ℝ) :
    Real.exp (2 * infinitesimalVar V) = 1 + (V / 100) ^ 2 := by
  rw [infinitesimalVar_apply]
  have hmul : 2 * ((1 / 2 : ℝ) * Real.log (1 + (V / 100) ^ 2)) =
      Real.log (1 + (V / 100) ^ 2) := by ring
  rw [hmul, Real.exp_log (by positivity)]

/-- `infinitesimalVar V` is always nonnegative. -/
theorem infinitesimalVar_nonneg (V : ℝ) : 0 ≤ infinitesimalVar V := by
  rw [infinitesimalVar_apply]
  exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [sq_nonneg (V / 100)]))

/-- `infinitesimalVar V` is strictly positive if and only if `V ≠ 0`. -/
theorem infinitesimalVar_pos_iff {V : ℝ} : 0 < infinitesimalVar V ↔ V ≠ 0 := by
  rw [infinitesimalVar_apply, mul_pos_iff_of_pos_left (by positivity), Real.log_pos_iff
    (by positivity)]
  constructor
  · intro h hV; simp [hV] at h
  · intro hV
    have hsq : 0 < (V / 100) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hV (by norm_num))
    linarith

/-- At zero variability `V = 0`, `infinitesimalVar 0 = 0`. -/
theorem infinitesimalVar_zero : infinitesimalVar 0 = 0 := by
  simp [infinitesimalVar_apply]

/-- For admissible `(R, V)`, `infinitesimalMean R` is nondecreasing on `[0, 1]`. -/
theorem monotoneOn_infinitesimalMean {R : ℝ → ℝ} {V : ℝ} (hRV : IsAdmissibleGrowthVar R V) :
    MonotoneOn (infinitesimalMean R) (Set.Icc 0 1) := by
  intro p hp q hq hpq
  rw [infinitesimalMean_apply, infinitesimalMean_apply]
  exact Real.log_le_log (by linarith [hRV.2.2.1 p hp]) (by linarith [hRV.2.1 hp hq hpq])

/-- For admissible `(R, V)`, `infinitesimalMean R` is `C¹` on `[0, 1]`. -/
theorem contDiffOn_infinitesimalMean {R : ℝ → ℝ} {V : ℝ} (hRV : IsAdmissibleGrowthVar R V) :
    ContDiffOn ℝ 1 (infinitesimalMean R) (Set.Icc 0 1) := by
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ ↦ 1 + R p / 100) (Set.Icc 0 1) :=
    contDiffOn_const.add (hRV.1.div_const 100)
  intro p hp
  have hpos : 1 + R p / 100 ≠ 0 := by linarith [hRV.2.2.1 p hp]
  exact ((Real.contDiffAt_log.mpr hpos).contDiffWithinAt).comp p (h1 p hp)
    (fun _ _ ↦ Set.mem_univ _)

/-- Admissibility of an initial probability density function `f₀` on `(0, ∞)`. -/
def IsAdmissibleInitialPDF (f₀ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f₀ (Set.Ioi 0) ∧ (∀ x > 0, 0 ≤ f₀ x) ∧ (∀ x ≤ 0, f₀ x = 0) ∧
    (∫ x in Set.Ioi 0, f₀ x = 1) ∧
    Filter.Tendsto (fun x ↦ x ^ 2 * deriv f₀ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun x ↦ x ^ 2 * deriv f₀ x) Filter.atTop (nhds 0)

/-- Unapplied definitional equation for `IsAdmissibleInitialPDF`. -/
theorem isAdmissibleInitialPDF_def :
    IsAdmissibleInitialPDF = fun (f₀ : ℝ → ℝ) ↦
      ContDiffOn ℝ 1 f₀ (Set.Ioi 0) ∧ (∀ x > 0, 0 ≤ f₀ x) ∧ (∀ x ≤ 0, f₀ x = 0) ∧
        (∫ x in Set.Ioi 0, f₀ x = 1) ∧
        Filter.Tendsto (fun x ↦ x ^ 2 * deriv f₀ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (fun x ↦ x ^ 2 * deriv f₀ x) Filter.atTop (nhds 0) := (rfl)

/-- Characterization of `IsAdmissibleInitialPDF`. -/
@[simp, grind =]
theorem isAdmissibleInitialPDF_iff (f₀ : ℝ → ℝ) :
    IsAdmissibleInitialPDF f₀ ↔
      ContDiffOn ℝ 1 f₀ (Set.Ioi 0) ∧ (∀ x > 0, 0 ≤ f₀ x) ∧ (∀ x ≤ 0, f₀ x = 0) ∧
        (∫ x in Set.Ioi 0, f₀ x = 1) ∧
        Filter.Tendsto (fun x ↦ x ^ 2 * deriv f₀ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (fun x ↦ x ^ 2 * deriv f₀ x) Filter.atTop (nhds 0) := Iff.rfl

private lemma deriv_logNormalPDFReal {μ₀ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {x : ℝ} (hx : 0 < x) :
    deriv (TauCeti.Probability.logNormalPDFReal μ₀ v) x =
      -((√(2 * Real.pi * (v : ℝ)))⁻¹ * x⁻¹ ^ 2 * (1 + (Real.log x - μ₀) / (v : ℝ)) *
        Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ)))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let c : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹
  let g : ℝ → ℝ := fun y ↦ c * y⁻¹ * Real.exp (-(Real.log y - μ₀) ^ 2 / (2 * (v : ℝ)))
  have heq : TauCeti.Probability.logNormalPDFReal μ₀ v =ᶠ[nhds x] g := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [TauCeti.Probability.logNormalPDFReal_of_pos hy]; simp only [c, g, mul_inv]; ring
  have hd1 : HasDerivAt (fun y : ℝ ↦ c * y⁻¹) (-(c * x⁻¹ ^ 2)) x := by
    convert (hasDerivAt_inv hx.ne').const_mul c using 1; ring
  have hd_inner : HasDerivAt (fun y : ℝ ↦ -(Real.log y - μ₀) ^ 2 / (2 * (v : ℝ)))
      (-(Real.log x - μ₀) / ((v : ℝ) * x)) x := by
    have hlog := (Real.hasDerivAt_log hx.ne').sub_const μ₀
    convert ((hlog.pow 2).neg).div_const (2 * (v : ℝ)) using 1
    norm_num; field_simp [hvpos.ne', hx.ne']; ring
  have hdg : HasDerivAt g
      (-(c * x⁻¹ ^ 2) * Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ))) +
        c * x⁻¹ * (Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ))) *
          (-(Real.log x - μ₀) / ((v : ℝ) * x)))) x :=
    hd1.mul hd_inner.exp
  rw [Filter.EventuallyEq.deriv_eq heq, hdg.deriv]
  simp only [c]; field_simp [hx.ne', hvpos.ne']; ring

private lemma tendsto_one_add_mul_exp_neg_sq_atTop (a : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun s : ℝ ↦ (1 + |s| / a) * Real.exp (-s ^ 2 / (2 * a)))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun s : ℝ ↦ (1 + s / a) * Real.exp (-s / (2 * a)))
      Filter.atTop (nhds 0) := by
    have hpow0 : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-u)) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
    have hpow1 : Filter.Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hscale : Filter.Tendsto (fun s : ℝ ↦ s / (2 * a)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by positivity) tendsto_id
    have he0 : Filter.Tendsto (fun s : ℝ ↦ Real.exp (-s / (2 * a))) Filter.atTop (nhds 0) := by
      convert hpow0.comp hscale using 1; ext s; simp [neg_div]
    have he1 : Filter.Tendsto (fun s : ℝ ↦ (s / a) * Real.exp (-s / (2 * a)))
        Filter.atTop (nhds 0) := by
      have h := (hpow1.comp hscale).const_mul (2 : ℝ); rw [mul_zero] at h
      convert h using 1; ext s; simp only [Function.comp_apply, neg_div]; ring
    convert he0.add he1 using 1 <;> [ (ext s; ring); simp ]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hexp : Real.exp (-s ^ 2 / (2 * a)) ≤ Real.exp (-s / (2 * a)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (by nlinarith)) (by positivity))
  rw [abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma norm_sq_mul_deriv_logNormalPDFReal_le {μ₀ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    ‖x ^ 2 * deriv (TauCeti.Probability.logNormalPDFReal μ₀ v) x‖ ≤
      (√(2 * Real.pi * (v : ℝ)))⁻¹ * ((1 + |Real.log x - μ₀| / (v : ℝ)) *
        Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ)))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let c : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹
  rw [deriv_logNormalPDFReal hv hx]
  have hmul : x ^ 2 * -(c * x⁻¹ ^ 2 * (1 + (Real.log x - μ₀) / (v : ℝ)) *
      Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ)))) =
      -(c * (1 + (Real.log x - μ₀) / (v : ℝ)) *
        Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ)))) := by field_simp [hx.ne']
  rw [hmul, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), abs_of_pos (Real.exp_pos _)]
  have htri : |1 + (Real.log x - μ₀) / (v : ℝ)| ≤ 1 + |Real.log x - μ₀| / (v : ℝ) := by
    calc |1 + (Real.log x - μ₀) / (v : ℝ)|
        ≤ |1| + |(Real.log x - μ₀) / (v : ℝ)| := abs_add_le _ _
      _ = 1 + |Real.log x - μ₀| / (v : ℝ) := by rw [abs_one, abs_div, abs_of_pos hvpos]
  calc c * |1 + (Real.log x - μ₀) / (v : ℝ)| *
          Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ)))
      ≤ c * (1 + |Real.log x - μ₀| / (v : ℝ)) *
          Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ))) := by gcongr
    _ = c * ((1 + |Real.log x - μ₀| / (v : ℝ)) *
          Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ)))) := by ring

/-- Non-vacuity of `IsAdmissibleInitialPDF`: any nondegenerate log-normal density (`v ≠ 0`)
is an admissible initial PDF. -/
theorem isAdmissibleInitialPDF_logNormalPDFReal (μ₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsAdmissibleInitialPDF (TauCeti.Probability.logNormalPDFReal μ₀ v) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let c : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · let g : ℝ → ℝ := fun x ↦ c * x⁻¹ * Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ)))
    have hg : ContDiffOn ℝ 1 g (Set.Ioi 0) := fun x hx ↦ by
      have hxne : x ≠ 0 := ne_of_gt hx
      have h1 : ContDiffAt ℝ 1 (fun y : ℝ ↦ c * y⁻¹) x :=
        contDiffAt_const.mul (contDiffAt_inv ℝ hxne)
      have h2 : ContDiffAt ℝ 1 (fun y : ℝ ↦ -(Real.log y - μ₀) ^ 2 / (2 * (v : ℝ))) x :=
        ((((Real.contDiffAt_log.mpr hxne).sub contDiffAt_const).pow 2).neg).div_const _
      exact (h1.mul h2.exp).contDiffWithinAt
    refine hg.congr fun x hx ↦ ?_
    rw [TauCeti.Probability.logNormalPDFReal_of_pos hx]; simp only [c, g, mul_inv]; ring
  · intro x _; exact TauCeti.Probability.logNormalPDFReal_nonneg μ₀ v x
  · intro x hx; exact TauCeti.Probability.logNormalPDFReal_of_nonpos hx μ₀ v
  · have h_eq_all : ∫ x in Set.Ioi 0, TauCeti.Probability.logNormalPDFReal μ₀ v x =
        ∫ x, TauCeti.Probability.logNormalPDFReal μ₀ v x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        TauCeti.Probability.logNormalPDFReal_of_nonpos (not_lt.mp hx) μ₀ v
    rw [h_eq_all, MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (TauCeti.Probability.logNormalPDFReal_nonneg μ₀ v))
      (TauCeti.Probability.measurable_logNormalPDFReal μ₀ v).aestronglyMeasurable]
    have h1 : (fun x ↦ ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal μ₀ v x)) =
        TauCeti.Probability.logNormalPDF μ₀ v := by
      ext x; exact (TauCeti.Probability.logNormalPDF_eq_ofReal μ₀ v x).symm
    rw [h1, ← setLIntegral_univ, ← MeasureTheory.withDensity_apply _ MeasurableSet.univ,
      ← TauCeti.Probability.logNormalMeasure_eq_withDensity μ₀ hv, measure_univ,
      ENNReal.toReal_one]
  · have hlog : Filter.Tendsto (fun x : ℝ ↦ -(Real.log x - μ₀))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      have hneg : Filter.Tendsto (fun x : ℝ ↦ -Real.log x)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
        Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      simpa [sub_eq_add_neg, neg_add, add_comm] using hneg.atTop_add tendsto_const_nhds
    have hbound : Filter.Tendsto
        (fun x : ℝ ↦ c * ((1 + |Real.log x - μ₀| / (v : ℝ)) *
          Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ)))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := ((tendsto_one_add_mul_exp_neg_sq_atTop (v : ℝ) hvpos).comp hlog).const_mul c
      rw [mul_zero] at h
      convert h using 1; ext x; simp only [Function.comp_apply, abs_neg, neg_sq]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_nhdsWithin_of_forall fun x hx ↦
          norm_sq_mul_deriv_logNormalPDFReal_le hv hx))
  · have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log x - μ₀) Filter.atTop Filter.atTop := by
      simpa [sub_eq_add_neg] using
        Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := -μ₀))
    have hbound : Filter.Tendsto
        (fun x : ℝ ↦ c * ((1 + |Real.log x - μ₀| / (v : ℝ)) *
          Real.exp (-(Real.log x - μ₀) ^ 2 / (2 * (v : ℝ)))))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_one_add_mul_exp_neg_sq_atTop (v : ℝ) hvpos).comp hlog).const_mul c
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            exact norm_sq_mul_deriv_logNormalPDFReal_le hv hx))

/-- Classical solution predicate for the PDF PDE (equation `eq:defn-pde-pdf`). -/
def IsIncomePDFSolution (R : ℝ → ℝ) (V t₀ : ℝ) (f₀ : ℝ → ℝ) (f F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ≥ 0, ∀ t ≥ t₀, F x t = ∫ ξ in (0 : ℝ)..x, f ξ t) ∧
    (∀ x > 0, ∀ t > t₀,
      DifferentiableAt ℝ (f x) t ∧
        DifferentiableAt ℝ (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t) x ∧
        DifferentiableAt ℝ (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t) x ∧
        DifferentiableAt ℝ (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t)) x ∧
        deriv (f x) t + deriv (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t) x =
          deriv (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t)) x) ∧
    (∀ x ≥ 0, f x t₀ = f₀ x) ∧ (∀ t > t₀, f 0 t = 0)

/-- Unapplied definitional equation for `IsIncomePDFSolution`. -/
theorem isIncomePDFSolution_def :
    IsIncomePDFSolution = fun (R : ℝ → ℝ) (V t₀ : ℝ) (f₀ : ℝ → ℝ) (f F : ℝ → ℝ → ℝ) ↦
      (∀ x ≥ 0, ∀ t ≥ t₀, F x t = ∫ ξ in (0 : ℝ)..x, f ξ t) ∧
        (∀ x > 0, ∀ t > t₀,
          DifferentiableAt ℝ (f x) t ∧
            DifferentiableAt ℝ (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t) x ∧
            DifferentiableAt ℝ (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t) x ∧
            DifferentiableAt ℝ (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t)) x ∧
            deriv (f x) t + deriv (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t) x =
              deriv (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t)) x) ∧
        (∀ x ≥ 0, f x t₀ = f₀ x) ∧ (∀ t > t₀, f 0 t = 0) := (rfl)

/-- Characterization of `IsIncomePDFSolution`. -/
@[simp, grind =]
theorem isIncomePDFSolution_iff (R : ℝ → ℝ) (V t₀ : ℝ) (f₀ : ℝ → ℝ) (f F : ℝ → ℝ → ℝ) :
    IsIncomePDFSolution R V t₀ f₀ f F ↔
      (∀ x ≥ 0, ∀ t ≥ t₀, F x t = ∫ ξ in (0 : ℝ)..x, f ξ t) ∧
        (∀ x > 0, ∀ t > t₀,
          DifferentiableAt ℝ (f x) t ∧
            DifferentiableAt ℝ (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t) x ∧
            DifferentiableAt ℝ (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t) x ∧
            DifferentiableAt ℝ (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t)) x ∧
            deriv (f x) t + deriv (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t) x =
              deriv (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t)) x) ∧
        (∀ x ≥ 0, f x t₀ = f₀ x) ∧ (∀ t > t₀, f 0 t = 0) := Iff.rfl

/-- Classical solution predicate for the autonomous CDF PDE (equation `eq:defn-pde-cdf`). -/
def IsIncomeCDFSolution (R : ℝ → ℝ) (V t₀ : ℝ) (F₀ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x > 0, ∀ t > t₀,
    DifferentiableAt ℝ (F x) t ∧ DifferentiableAt ℝ (fun ξ ↦ F ξ t) x ∧
      DifferentiableAt ℝ (deriv (fun ξ ↦ F ξ t)) x ∧
      deriv (F x) t + (infinitesimalMean R (F x t) - 2 * infinitesimalVar V) * x *
        deriv (fun ξ ↦ F ξ t) x =
        infinitesimalVar V * x ^ 2 * deriv (deriv (fun ξ ↦ F ξ t)) x) ∧
    (∀ x ≥ 0, F x t₀ = F₀ x) ∧ (∀ t > t₀, F 0 t = 0) ∧
    (∀ t > t₀, Filter.Tendsto (fun x ↦ F x t) Filter.atTop (nhds 1))

/-- Unapplied definitional equation for `IsIncomeCDFSolution`. -/
theorem isIncomeCDFSolution_def :
    IsIncomeCDFSolution = fun (R : ℝ → ℝ) (V t₀ : ℝ) (F₀ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) ↦
      (∀ x > 0, ∀ t > t₀,
        DifferentiableAt ℝ (F x) t ∧ DifferentiableAt ℝ (fun ξ ↦ F ξ t) x ∧
          DifferentiableAt ℝ (deriv (fun ξ ↦ F ξ t)) x ∧
          deriv (F x) t + (infinitesimalMean R (F x t) - 2 * infinitesimalVar V) * x *
            deriv (fun ξ ↦ F ξ t) x =
            infinitesimalVar V * x ^ 2 * deriv (deriv (fun ξ ↦ F ξ t)) x) ∧
        (∀ x ≥ 0, F x t₀ = F₀ x) ∧ (∀ t > t₀, F 0 t = 0) ∧
        (∀ t > t₀, Filter.Tendsto (fun x ↦ F x t) Filter.atTop (nhds 1)) := (rfl)

/-- Characterization of `IsIncomeCDFSolution`. -/
@[simp, grind =]
theorem isIncomeCDFSolution_iff (R : ℝ → ℝ) (V t₀ : ℝ) (F₀ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) :
    IsIncomeCDFSolution R V t₀ F₀ F ↔
      (∀ x > 0, ∀ t > t₀,
        DifferentiableAt ℝ (F x) t ∧ DifferentiableAt ℝ (fun ξ ↦ F ξ t) x ∧
          DifferentiableAt ℝ (deriv (fun ξ ↦ F ξ t)) x ∧
          deriv (F x) t + (infinitesimalMean R (F x t) - 2 * infinitesimalVar V) * x *
            deriv (fun ξ ↦ F ξ t) x =
            infinitesimalVar V * x ^ 2 * deriv (deriv (fun ξ ↦ F ξ t)) x) ∧
        (∀ x ≥ 0, F x t₀ = F₀ x) ∧ (∀ t > t₀, F 0 t = 0) ∧
        (∀ t > t₀, Filter.Tendsto (fun x ↦ F x t) Filter.atTop (nhds 1)) := Iff.rfl

private lemma intervalIntegral_deriv_t_of_pdfPDE {R : ℝ → ℝ} {V t₀ : ℝ} {f₀ : ℝ → ℝ}
    {f F : ℝ → ℝ → ℝ} (hPDF : IsIncomePDFSolution R V t₀ f₀ f F) {t : ℝ} (ht : t₀ < t)
    (hC2 : ContDiffOn ℝ 2 (fun ξ ↦ f ξ t) (Set.Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf_int : IntervalIntegrable (fun ξ ↦ deriv (f ξ) t) volume a b) :
    ∫ ξ in a..b, deriv (f ξ) t =
      (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t) b -
        deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t) a) -
        (infinitesimalMean R (F b t) * b * f b t -
          infinitesimalMean R (F a t) * a * f a t) := by
  have hpde := (isIncomePDFSolution_iff R V t₀ f₀ f F).mp hPDF |>.2.1
  let g : ℝ → ℝ := fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t
  let h : ℝ → ℝ := fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t
  have hg_C2 : ContDiffOn ℝ 2 g (Set.Ioi 0) :=
    (contDiffOn_const.mul (contDiffOn_id.pow 2)).mul hC2
  have hg_diff2_cont : ContinuousOn (deriv (deriv g)) (Set.Ioi 0) :=
    ((hg_C2.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).deriv_of_isOpen (m := 0)
      isOpen_Ioi (by norm_num)).continuousOn
  have hIcc : Set.uIcc a b ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hab]; exact fun z hz ↦ lt_of_lt_of_le ha hz.1
  have hg_int : IntervalIntegrable (deriv (deriv g)) volume a b :=
    (hg_diff2_cont.mono hIcc).intervalIntegrable
  have hh_eq : Set.EqOn (deriv h) (fun ξ ↦ deriv (deriv g) ξ - deriv (f ξ) t)
      (Set.uIcc a b) := fun ξ hξ ↦ by linarith [(hpde ξ (hIcc hξ) t ht).2.2.2.2]
  have hh_int : IntervalIntegrable (deriv h) volume a b :=
    (hg_int.sub hf_int).congr (fun ξ hξ ↦ (hh_eq (Set.uIoc_subset_uIcc hξ)).symm)
  have h_ftc_g : ∫ ξ in a..b, deriv (deriv g) ξ = deriv g b - deriv g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ hξ ↦ (hpde ξ (hIcc hξ) t ht).2.2.2.1.hasDerivAt) hg_int
  have h_ftc_h : ∫ ξ in a..b, deriv h ξ = h b - h a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ hξ ↦ (hpde ξ (hIcc hξ) t ht).2.1.hasDerivAt) hh_int
  have h_int_sub : ∫ ξ in a..b, deriv (f ξ) t =
      (∫ ξ in a..b, deriv (deriv g) ξ) - ∫ ξ in a..b, deriv h ξ := by
    rw [← intervalIntegral.integral_sub hg_int hh_int]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    linarith [(hpde ξ (hIcc hξ) t ht).2.2.2.2]
  rw [h_int_sub, h_ftc_g, h_ftc_h]

private lemma tendsto_intervalIntegral_zero_right {φ : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hInt : IntervalIntegrable φ volume 0 b) :
    Filter.Tendsto (fun ε ↦ ∫ ξ in (0 : ℝ)..ε, φ ξ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont := intervalIntegral.continuousOn_primitive_interval' hInt Set.left_mem_uIcc
  have hlim0 := (hcont 0 Set.left_mem_uIcc).tendsto
  rw [intervalIntegral.integral_same] at hlim0
  refine hlim0.mono_left (nhdsWithin_le_of_mem ?_)
  filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
  rw [Set.uIcc_of_le hb.le]; exact ⟨hε.1.le, hε.2.le⟩

/-- Derivation of the CDF PDE (`eq:defn-pde-cdf`) from a sufficiently regular solution of the
PDF PDE (`eq:defn-pde-pdf`). -/
theorem incomeCDFPDE_of_pdfPDE {R : ℝ → ℝ} {V t₀ : ℝ} {f₀ : ℝ → ℝ} {f F : ℝ → ℝ → ℝ}
    (hPDF : IsIncomePDFSolution R V t₀ f₀ f F) {x t : ℝ} (hx : 0 < x) (ht : t₀ < t)
    (hCont : ContinuousOn (fun ξ ↦ f ξ t) (Set.Ici 0))
    (hC2 : ContDiffOn ℝ 2 (fun ξ ↦ f ξ t) (Set.Ioi 0))
    (hInt_dt : IntervalIntegrable (fun ξ ↦ deriv (f ξ) t) volume 0 x)
    (hLeibniz :
      HasDerivAt (fun τ ↦ ∫ ξ in (0 : ℝ)..x, f ξ τ) (∫ ξ in (0 : ℝ)..x, deriv (f ξ) t) t)
    (hFlux0 : Filter.Tendsto (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hDiffFlux0 : Filter.Tendsto (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    DifferentiableAt ℝ (F x) t ∧ DifferentiableAt ℝ (fun ξ ↦ F ξ t) x ∧
      DifferentiableAt ℝ (deriv (fun ξ ↦ F ξ t)) x ∧
      deriv (F x) t + (infinitesimalMean R (F x t) - 2 * infinitesimalVar V) * x *
        deriv (fun ξ ↦ F ξ t) x =
        infinitesimalVar V * x ^ 2 * deriv (deriv (fun ξ ↦ F ξ t)) x := by
  have hF_int : ∀ ξ ≥ 0, ∀ τ ≥ t₀, F ξ τ = ∫ u in (0 : ℝ)..ξ, f u τ :=
    (isIncomePDFSolution_iff R V t₀ f₀ f F).mp hPDF |>.1
  have hFt : HasDerivAt (F x) (∫ ξ in (0 : ℝ)..x, deriv (f ξ) t) t := by
    refine hLeibniz.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with τ hτ; exact hF_int x hx.le τ hτ.le
  have hF_deriv_pos : ∀ ξ > 0, HasDerivAt (fun u ↦ F u t) (f ξ t) ξ := fun ξ hξ ↦ by
    have hint : IntervalIntegrable (fun u ↦ f u t) volume 0 ξ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hξ.le]; exact hCont.mono Icc_subset_Ici_self
    have hca : ContinuousAt (fun u ↦ f u t) ξ := hC2.continuousOn.continuousAt (Ioi_mem_nhds hξ)
    have hsm : StronglyMeasurableAtFilter (fun u ↦ f u t) (nhds ξ) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun y hy ↦ hC2.continuousOn.continuousAt (Ioi_mem_nhds hy)) ξ hξ
    refine (intervalIntegral.integral_hasDerivAt_right hint hsm hca).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hξ] with u hu; exact hF_int u hu.le t ht.le
  have hFx_deriv : HasDerivAt (fun ξ ↦ F ξ t) (f x t) x := hF_deriv_pos x hx
  have hderivF_eq : (deriv (fun u ↦ F u t)) =ᶠ[nhds x] (fun ξ ↦ f ξ t) := by
    filter_upwards [Ioi_mem_nhds hx] with ξ hξ; exact (hF_deriv_pos ξ hξ).deriv
  have hfx_diff : DifferentiableAt ℝ (fun ξ ↦ f ξ t) x :=
    (hC2.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by decide)
  have hFxx_diff : DifferentiableAt ℝ (deriv (fun ξ ↦ F ξ t)) x :=
    hfx_diff.congr_of_eventuallyEq hderivF_eq
  have hFxx_eq : deriv (deriv (fun ξ ↦ F ξ t)) x = deriv (fun ξ ↦ f ξ t) x :=
    Filter.EventuallyEq.deriv_eq hderivF_eq
  let g : ℝ → ℝ := fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t
  let h : ℝ → ℝ := fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t
  have h_int_eq : ∫ ξ in (0 : ℝ)..x, deriv (f ξ) t = deriv g x - h x := by
    have h_zero := tendsto_intervalIntegral_zero_right hx hInt_dt
    have h_lim_lhs : Filter.Tendsto (fun ε ↦ ∫ ξ in ε..x, deriv (f ξ) t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ξ in (0 : ℝ)..x, deriv (f ξ) t)) := by
      have hsub_lim : Filter.Tendsto
          (fun ε ↦ (∫ ξ in (0 : ℝ)..x, deriv (f ξ) t) - ∫ ξ in (0 : ℝ)..ε, deriv (f ξ) t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ξ in (0 : ℝ)..x, deriv (f ξ) t)) := by
        simpa using tendsto_const_nhds.sub h_zero
      refine hsub_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx] with ε hε
      have h1 : IntervalIntegrable (fun ξ ↦ deriv (f ξ) t) volume 0 ε := hInt_dt.mono_set (by
        rw [Set.uIcc_of_le hε.1.le, Set.uIcc_of_le hx.le]; exact Set.Icc_subset_Icc_right hε.2.le)
      have h2 : IntervalIntegrable (fun ξ ↦ deriv (f ξ) t) volume ε x := hInt_dt.mono_set (by
        rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le hx.le]; exact Set.Icc_subset_Icc_left hε.1.le)
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have h_lim_rhs : Filter.Tendsto (fun ε ↦ (deriv g x - deriv g ε) - (h x - h ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv g x - h x)) := by
      have h1 := (tendsto_const_nhds (x := deriv g x)).sub hDiffFlux0
      have h2 := (tendsto_const_nhds (x := h x)).sub hFlux0
      simpa only [sub_zero] using h1.sub h2
    have h_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∫ ξ in ε..x, deriv (f ξ) t = (deriv g x - deriv g ε) - (h x - h ε) := by
      filter_upwards [Ioo_mem_nhdsGT hx] with ε hε
      have hf_int : IntervalIntegrable (fun ξ ↦ deriv (f ξ) t) volume ε x := hInt_dt.mono_set (by
        rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le hx.le]; exact Set.Icc_subset_Icc_left hε.1.le)
      exact intervalIntegral_deriv_t_of_pdfPDE hPDF ht hC2 hε.1 hε.2.le hf_int
    exact tendsto_nhds_unique (h_lim_lhs.congr' h_ev) h_lim_rhs
  have hdg_x : deriv g x = 2 * infinitesimalVar V * x * f x t +
      infinitesimalVar V * x ^ 2 * deriv (fun ξ ↦ f ξ t) x := by
    have hd_pref : HasDerivAt (fun ξ : ℝ ↦ infinitesimalVar V * ξ ^ 2)
        (2 * infinitesimalVar V * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (infinitesimalVar V) using 1; ring
    have hdg := (hd_pref.mul hfx_diff.hasDerivAt).deriv
    change deriv g x = _ at hdg; linarith
  refine ⟨hFt.differentiableAt, hFx_deriv.differentiableAt, hFxx_diff, ?_⟩
  rw [hFt.deriv, h_int_eq, hdg_x, hFx_deriv.deriv, hFxx_eq]
  simp only [h]; ring

/-- Conservation of total probability mass along solutions of the PDF PDE: if the flux and
diffusive flux vanish at `0⁺` and `∞`, then `d/dt ∫_{0}^∞ f(ξ, t) dξ = 0`. -/
theorem mass_conservation_of_pdfPDE {R : ℝ → ℝ} {V t₀ : ℝ} {f₀ : ℝ → ℝ} {f F : ℝ → ℝ → ℝ}
    (hPDF : IsIncomePDFSolution R V t₀ f₀ f F) {t : ℝ} (ht : t₀ < t)
    (hC2 : ContDiffOn ℝ 2 (fun ξ ↦ f ξ t) (Set.Ioi 0))
    (hInt_dt : IntegrableOn (fun ξ ↦ deriv (f ξ) t) (Set.Ioi 0))
    (hLeibniz :
      HasDerivAt (fun τ ↦ ∫ ξ in Set.Ioi 0, f ξ τ) (∫ ξ in Set.Ioi 0, deriv (f ξ) t) t)
    (hFlux0 : Filter.Tendsto (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hFluxTop : Filter.Tendsto (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t)
      Filter.atTop (nhds 0))
    (hDiffFlux0 : Filter.Tendsto (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hDiffFluxTop : Filter.Tendsto (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t))
      Filter.atTop (nhds 0)) :
    deriv (fun τ ↦ ∫ ξ in Set.Ioi 0, f ξ τ) t = 0 := by
  let g : ℝ → ℝ := fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t
  let h : ℝ → ℝ := fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t
  have h_tail : ∀ a > 0, ∫ ξ in Set.Ioi a, deriv (f ξ) t = h a - deriv g a := fun a ha ↦ by
    have h_lhs : Filter.Tendsto (fun b ↦ ∫ ξ in a..b, deriv (f ξ) t)
        Filter.atTop (nhds (∫ ξ in Set.Ioi a, deriv (f ξ) t)) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi a
        (hInt_dt.mono_set (Set.Ioi_subset_Ioi ha.le)) tendsto_id
    have h_rhs : Filter.Tendsto (fun b ↦ (deriv g b - deriv g a) - (h b - h a))
        Filter.atTop (nhds (h a - deriv g a)) := by
      have h1 : Filter.Tendsto (fun b ↦ deriv g b - deriv g a)
          Filter.atTop (nhds (0 - deriv g a)) := hDiffFluxTop.sub tendsto_const_nhds
      have h2 : Filter.Tendsto (fun b ↦ h b - h a)
          Filter.atTop (nhds (0 - h a)) := hFluxTop.sub tendsto_const_nhds
      convert h1.sub h2 using 2; ring
    have h_ev : ∀ᶠ b in Filter.atTop,
        ∫ ξ in a..b, deriv (f ξ) t = (deriv g b - deriv g a) - (h b - h a) := by
      filter_upwards [eventually_ge_atTop a] with b hab
      have hf_int : IntervalIntegrable (fun ξ ↦ deriv (f ξ) t) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact hInt_dt.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha.le))
      exact intervalIntegral_deriv_t_of_pdfPDE hPDF ht hC2 ha hab hf_int
    exact tendsto_nhds_unique (h_lhs.congr' h_ev) h_rhs
  have h_lim_lhs : Filter.Tendsto (fun a ↦ ∫ ξ in Set.Ioi a, deriv (f ξ) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ξ in Set.Ioi 0, deriv (f ξ) t)) := by
    have hInt01 : IntervalIntegrable (fun ξ ↦ deriv (f ξ) t) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hInt_dt.mono_set Set.Ioc_subset_Ioi_self
    have h_zero := tendsto_intervalIntegral_zero_right zero_lt_one hInt01
    have hsub_lim : Filter.Tendsto
        (fun a ↦ (∫ ξ in Set.Ioi 0, deriv (f ξ) t) - ∫ ξ in (0 : ℝ)..a, deriv (f ξ) t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ξ in Set.Ioi 0, deriv (f ξ) t)) := by
      simpa using tendsto_const_nhds.sub h_zero
    refine hsub_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have h_split : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := by
      ext ξ; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun hξ ↦ (le_or_gt ξ a).imp (fun hle ↦ ⟨hξ, hle⟩) id, Or.rec And.left ha.trans⟩
    have h_union := MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hInt_dt.mono_set Set.Ioc_subset_Ioi_self)
      (hInt_dt.mono_set (Set.Ioi_subset_Ioi ha.le))
    rw [← h_split, ← intervalIntegral.integral_of_le ha.le] at h_union; linarith
  have h_lim_rhs : Filter.Tendsto (fun a ↦ h a - deriv g a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [sub_zero] using hFlux0.sub hDiffFlux0
  have h_eq : Filter.Tendsto (fun a ↦ h a - deriv g a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ ξ in Set.Ioi 0, deriv (f ξ) t)) :=
    h_lim_lhs.congr' (eventually_nhdsWithin_of_forall fun a ha ↦ h_tail a ha)
  have h_int_zero : ∫ ξ in Set.Ioi 0, deriv (f ξ) t = 0 := tendsto_nhds_unique h_eq h_lim_rhs
  rw [h_int_zero] at hLeibniz
  exact hLeibniz.deriv

/-- Global mass conservation: if `f₀` is an admissible initial PDF (`∫_{0}^∞ f₀ = 1`), `f`
solves the PDF PDE with `f(·, t₀) = f₀`, the total mass `t ↦ ∫_{0}^∞ f(ξ, t) dξ` is continuous on
`[t₀, ∞)`, and the regularity/flux-vanishing hypotheses hold for every `t > t₀`, then
`∫_{0}^∞ f(ξ, t) dξ = 1` for every `t ≥ t₀`. -/
theorem mass_conservation_eq_one_of_pdfPDE {R : ℝ → ℝ} {V t₀ : ℝ} {f₀ : ℝ → ℝ}
    {f F : ℝ → ℝ → ℝ} (hInit : IsAdmissibleInitialPDF f₀)
    (hPDF : IsIncomePDFSolution R V t₀ f₀ f F)
    (hMassCont : ContinuousOn (fun τ ↦ ∫ ξ in Set.Ioi 0, f ξ τ) (Set.Ici t₀))
    (hC2 : ∀ t > t₀, ContDiffOn ℝ 2 (fun ξ ↦ f ξ t) (Set.Ioi 0))
    (hInt_dt : ∀ t > t₀, IntegrableOn (fun ξ ↦ deriv (f ξ) t) (Set.Ioi 0))
    (hLeibniz : ∀ t > t₀,
      HasDerivAt (fun τ ↦ ∫ ξ in Set.Ioi 0, f ξ τ) (∫ ξ in Set.Ioi 0, deriv (f ξ) t) t)
    (hFlux0 : ∀ t > t₀, Filter.Tendsto (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hFluxTop : ∀ t > t₀, Filter.Tendsto (fun ξ ↦ infinitesimalMean R (F ξ t) * ξ * f ξ t)
      Filter.atTop (nhds 0))
    (hDiffFlux0 : ∀ t > t₀, Filter.Tendsto (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hDiffFluxTop : ∀ t > t₀, Filter.Tendsto (deriv (fun ξ ↦ infinitesimalVar V * ξ ^ 2 * f ξ t))
      Filter.atTop (nhds 0))
    {t : ℝ} (ht : t₀ ≤ t) :
    ∫ ξ in Set.Ioi 0, f ξ t = 1 := by
  let M : ℝ → ℝ := fun τ ↦ ∫ ξ in Set.Ioi 0, f ξ τ
  have hM0 : M t₀ = 1 := by
    have hcongr : Set.EqOn (fun ξ ↦ f ξ t₀) f₀ (Set.Ioi 0) := fun ξ hξ ↦
      ((isIncomePDFSolution_iff R V t₀ f₀ f F).mp hPDF).2.2.1 ξ hξ.le
    calc M t₀ = ∫ ξ in Set.Ioi 0, f₀ ξ := setIntegral_congr_fun measurableSet_Ioi hcongr
      _ = 1 := ((isAdmissibleInitialPDF_iff f₀).mp hInit).2.2.2.1
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · exact hM0
  · have hM_diff : DifferentiableOn ℝ M (Set.Ioi t₀) := fun τ hτ ↦
      (hLeibniz τ hτ).differentiableAt.differentiableWithinAt
    have hM_deriv : Set.EqOn (deriv M) 0 (Set.Ioi t₀) := fun τ hτ ↦
      mass_conservation_of_pdfPDE hPDF hτ (hC2 τ hτ) (hInt_dt τ hτ) (hLeibniz τ hτ)
        (hFlux0 τ hτ) (hFluxTop τ hτ) (hDiffFlux0 τ hτ) (hDiffFluxTop τ hτ)
    have hconst_on_Ioi : ∀ τ > t₀, M τ = M t := fun τ hτ ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hM_diff hM_deriv hτ ht_gt
    have hlim_const : Filter.Tendsto M (nhdsWithin t₀ (Set.Ioi t₀)) (nhds (M t)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun τ hτ ↦
        (hconst_on_Ioi τ hτ).symm)
    have hlim_cont : Filter.Tendsto M (nhdsWithin t₀ (Set.Ioi t₀)) (nhds (M t₀)) :=
      (hMassCont t₀ (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono t₀ Set.Ioi_subset_Ici_self)
    exact (tendsto_nhds_unique hlim_const hlim_cont).trans hM0

/-! ### Section 2.1: Agent-Based SDE Model (`defn:agent-based-model`) -/

/-- Agent-based income process solving the SDE
`dX(t) = α(F(X(t), t)) X(t) dt + √(2β) X(t) dW(t)` for `t = t₀ + u` (`u ≥ 0`). -/
def IsAgentIncomeProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ → ℝ) (V : ℝ) (F : ℝ → ℝ → ℝ) (t₀ : ℝ≥0)
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IsItoProcess ℱ W P X
    (fun u ω ↦ infinitesimalMean R (F (X u ω) ((t₀ : ℝ) + u)) * X u ω)
    (fun u ω ↦ √(2 * infinitesimalVar V) * X u ω)

/-- Unapplied definitional equation for `IsAgentIncomeProcess`. -/
theorem isAgentIncomeProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ → ℝ) (V : ℝ) (F : ℝ → ℝ → ℝ) (t₀ : ℝ≥0) :
    IsAgentIncomeProcess (mΩ := mΩ) R V F t₀ = fun ℱ W P X ↦
      IsItoProcess ℱ W P X
        (fun u ω ↦ infinitesimalMean R (F (X u ω) ((t₀ : ℝ) + u)) * X u ω)
        (fun u ω ↦ √(2 * infinitesimalVar V) * X u ω) := (rfl)

/-- Characterization of `IsAgentIncomeProcess`. -/
@[simp, grind =]
theorem isAgentIncomeProcess_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (R : ℝ → ℝ) (V : ℝ) (F : ℝ → ℝ → ℝ) (t₀ : ℝ≥0)
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) :
    IsAgentIncomeProcess R V F t₀ ℱ W P X ↔
      IsItoProcess ℱ W P X
        (fun u ω ↦ infinitesimalMean R (F (X u ω) ((t₀ : ℝ) + u)) * X u ω)
        (fun u ω ↦ √(2 * infinitesimalVar V) * X u ω) := Iff.rfl

/-! ### Section 3: Log-Normal Variance-Mean-Median Identity & Prose Erratum -/

/-- The median of a `logNormalMeasure μ v` distribution is `exp μ`. -/
theorem median_logNormalMeasure (μ : ℝ) (v : ℝ≥0) :
    (TauCeti.Probability.logNormalMeasure μ v).quantile (1 / 2) = Real.exp μ := by
  rw [TauCeti.Probability.quantile_logNormalMeasure μ v (by norm_num)]
  norm_num [Real.erfInv_zero]

/-- Corrected Section 3 identity: for `X ~ LogNorm(μ, v)`,
`Var(X) = E[X]^2 * ((E[X] / Med(X))^2 - 1)`. -/
theorem lognormal_var_eq_mean_sq_mul_ratio (μ : ℝ) (v : ℝ≥0) :
    Var[id; TauCeti.Probability.logNormalMeasure μ v] =
      (∫ x, x ∂TauCeti.Probability.logNormalMeasure μ v) ^ 2 *
        (((∫ x, x ∂TauCeti.Probability.logNormalMeasure μ v) /
          (TauCeti.Probability.logNormalMeasure μ v).quantile (1 / 2)) ^ 2 - 1) := by
  rw [TauCeti.Probability.variance_id_logNormalMeasure,
    TauCeti.Probability.integral_id_logNormalMeasure, median_logNormalMeasure]
  have h1 : Real.exp (μ + (v : ℝ) / 2) / Real.exp μ = Real.exp ((v : ℝ) / 2) := by
    rw [Real.exp_add, mul_div_cancel_left₀ _ (Real.exp_ne_zero μ)]
  rw [h1, ← Real.exp_nat_mul ((v : ℝ) / 2) 2, ← Real.exp_nat_mul (μ + (v : ℝ) / 2) 2]
  have h2 : ((2 : ℕ) : ℝ) * ((v : ℝ) / 2) = (v : ℝ) := by push_cast; ring
  have h3 : ((2 : ℕ) : ℝ) * (μ + (v : ℝ) / 2) = 2 * μ + (v : ℝ) := by push_cast; ring
  rw [h2, h3]; ring

/-- Counterexample showing the unscaled Section 3 equation
`Var(X) = (E[X] / Med(X))^2 - 1` (missing the factor `E[X]^2`) is false in general. -/
theorem lognormal_var_ratio_missing_mean_sq_counterexample :
    ¬ ∀ (μ : ℝ) (v : ℝ≥0),
      Var[id; TauCeti.Probability.logNormalMeasure μ v] =
        ((∫ x, x ∂TauCeti.Probability.logNormalMeasure μ v) /
          (TauCeti.Probability.logNormalMeasure μ v).quantile (1 / 2)) ^ 2 - 1 := by
  intro h
  have h01 := h 0 1
  rw [TauCeti.Probability.variance_id_logNormalMeasure,
    TauCeti.Probability.integral_id_logNormalMeasure, median_logNormalMeasure] at h01
  simp only [NNReal.coe_one, mul_zero, zero_add, Real.exp_zero, div_one,
    ← Real.exp_nat_mul] at h01
  norm_num at h01
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  nlinarith

/-! ### Section 4: Residual Score Functions (`defn:residuals`) -/

private lemma sum_rel_sq_eq_zero_iff {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) :
    ∑ i : Fin n, ((a i - b i) / a i) ^ 2 = 0 ↔ ∀ i, b i = a i := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rw [sq_eq_zero_iff, div_eq_zero_iff] at hi
    rcases hi with hsub | h0
    · linarith
    · exact absurd h0 (ha i)
  · rw [h i, sub_self, zero_div, sq, mul_zero]

/-- Quantile Residual Score (QRS): normalized sum of squared percentage errors between target
quantiles `q` and model quantiles `μ.quantile (p i)`. -/
def quantileResidualScore {n : ℕ} (p q : Fin n → ℝ) (μ : Measure ℝ) : ℝ :=
  ∑ i : Fin n, ((q i - μ.quantile (p i)) / q i) ^ 2

/-- Unapplied definitional equation for `quantileResidualScore`. -/
theorem quantileResidualScore_def {n : ℕ} :
    (quantileResidualScore : (Fin n → ℝ) → (Fin n → ℝ) → Measure ℝ → ℝ) =
      fun p q μ ↦ ∑ i : Fin n, ((q i - μ.quantile (p i)) / q i) ^ 2 := (rfl)

/-- Applied characterization of `quantileResidualScore`. -/
@[simp, grind =]
theorem quantileResidualScore_apply {n : ℕ} (p q : Fin n → ℝ) (μ : Measure ℝ) :
    quantileResidualScore p q μ = ∑ i : Fin n, ((q i - μ.quantile (p i)) / q i) ^ 2 := (rfl)

/-- The quantile residual score is nonnegative. -/
theorem quantileResidualScore_nonneg {n : ℕ} (p q : Fin n → ℝ) (μ : Measure ℝ) :
    0 ≤ quantileResidualScore p q μ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- When every target quantile `q i` is nonzero, `QRS = 0` iff the model matches every target
quantile. -/
theorem quantileResidualScore_eq_zero_iff {n : ℕ} {p q : Fin n → ℝ} {μ : Measure ℝ}
    (hq : ∀ i, q i ≠ 0) :
    quantileResidualScore p q μ = 0 ↔ ∀ i, μ.quantile (p i) = q i := by
  rw [quantileResidualScore_apply]; exact sum_rel_sq_eq_zero_iff hq

/-- Growth Incidence Curve Residual Score (GICRS): normalized sum of squared percentage errors
between empirical GIC values `gicHat` and model GIC curve `gicModel` evaluated at `p`. -/
def gicResidualScore {n : ℕ} (p gicHat : Fin n → ℝ) (gicModel : ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, ((gicHat i - gicModel (p i)) / gicHat i) ^ 2

/-- Unapplied definitional equation for `gicResidualScore`. -/
theorem gicResidualScore_def {n : ℕ} :
    (gicResidualScore : (Fin n → ℝ) → (Fin n → ℝ) → (ℝ → ℝ) → ℝ) =
      fun p gicHat gicModel ↦ ∑ i : Fin n, ((gicHat i - gicModel (p i)) / gicHat i) ^ 2 := (rfl)

/-- Applied characterization of `gicResidualScore`. -/
@[simp, grind =]
theorem gicResidualScore_apply {n : ℕ} (p gicHat : Fin n → ℝ) (gicModel : ℝ → ℝ) :
    gicResidualScore p gicHat gicModel =
      ∑ i : Fin n, ((gicHat i - gicModel (p i)) / gicHat i) ^ 2 := (rfl)

/-- The GIC residual score is nonnegative. -/
theorem gicResidualScore_nonneg {n : ℕ} (p gicHat : Fin n → ℝ) (gicModel : ℝ → ℝ) :
    0 ≤ gicResidualScore p gicHat gicModel :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- When every empirical GIC value `gicHat i` is nonzero, `GICRS = 0` iff the model GIC matches
`gicHat` at every percentile `p i`. -/
theorem gicResidualScore_eq_zero_iff {n : ℕ} {p gicHat : Fin n → ℝ} {gicModel : ℝ → ℝ}
    (hgic : ∀ i, gicHat i ≠ 0) :
    gicResidualScore p gicHat gicModel = 0 ↔ ∀ i, gicModel (p i) = gicHat i := by
  rw [gicResidualScore_apply]; exact sum_rel_sq_eq_zero_iff hgic

end Papers.arxiv_2503_17375
