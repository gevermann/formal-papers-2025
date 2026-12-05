module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bondesan, Marco Menale, Giuseppe
   Toscani, Mattia Zanella, "Lotka–Volterra-type kinetic equations for interacting species",
   arXiv:2502.04160 (v2), https://arxiv.org/abs/2502.04160v2, DOI:
   https://doi.org/10.1088/1361-6544/addfa1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.InverseGamma.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Microscopic Interactions, Observables, Noise Kernels, and Fluxes for Kinetic Lotka–Volterra

Foundational definitions and properties for the kinetic predator–prey models of Andrea Bondesan,
Marco Menale, Giuseppe Toscani, and Mattia Zanella (`arXiv:2502.04160v2`), verified under standard
Lean axioms.

## Main declarations

- `posMass`, `posMean`, `posSecondMoment`, `posVariance`: macroscopic observables on `[0, ∞)` with
  canonical Gamma and inverse-Gamma distribution bridges.
- `hollingPreyResponse`, `hollingPredatorResponse`, `hollingIntraspecificResponse`,
  `interactionFreq`, `redistributionUpdate`: Holling-II functional responses, encounter
  frequencies, and environmental redistribution updates.
- `microPreyUpdate`, `microPredatorUpdate`, `microPreyUpdateUnrestricted`,
  `microLogisticPreyUpdate`: binary microscopic transition laws, positivity preservation, and
  sharpness of the `(1 - p) s₀` indicator cutoff when `p < 1`.
- `hollingNoiseAmp`, `hollingNoiseMeasure`: symmetric two-point Rademacher law realizing zero-mean
  Holling-II stochastic diffusion with bounded third moments and uniform lower support bounds.
- `l1PairDist`, `fpFlux`, and `table1Alpha`–`table1K`: planar `ℓ¹` distance, divergence-form
  Fokker–Planck flux operator, and benchmark parameter constants.

## Source correspondence

- Macroscopic observables on `ℝ₊`: `arXiv:2502.04160v2`, `\eqref{eq:means and energies}` and
  Section 3.4 Gamma / inverse-Gamma moment formulas.
- Binary microscopic updates and Holling-II responses: `\eqref{eq:microscopic Boltzmann}`,
  `\eqref{eq:deterministic effects}`, `\eqref{eq:random effects}`,
  `\eqref{eq:microscopic redistribution}`, `\eqref{eq:interaction frequencies}`, and
  `\eqref{eq:microscopic Boltzmann logistic}`.
- Positivity of microscopic updates and necessity of the `(1 - p) s₀` cutoff for `p < 1`:
  `Remark 1` (`\ref{remark:positivity of interactions}`).
- Benchmark simulation parameters: `Table 1` (`\ref{tab:parameters}`) and Section 4 (`K = 10`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_04160

open MeasureTheory

/-! ### Density observables on `[0, ∞)` and Gamma / inverse-Gamma bridges -/

/-- Total mass of a kinetic density `f` over `[0, ∞)`. -/
noncomputable def posMass (f : ℝ → ℝ) : ℝ := ∫ x in Set.Ici (0 : ℝ), f x
theorem posMass_def : posMass = fun f ↦ ∫ x in Set.Ici (0 : ℝ), f x := by rfl
@[simp, grind =] theorem posMass_apply (f : ℝ → ℝ) :
    posMass f = ∫ x in Set.Ici (0 : ℝ), f x := by rfl

/-- First moment (mean) of a kinetic density `f` over `[0, ∞)`. -/
noncomputable def posMean (f : ℝ → ℝ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x * f x
theorem posMean_def : posMean = fun f ↦ ∫ x in Set.Ici (0 : ℝ), x * f x := by rfl
@[simp, grind =] theorem posMean_apply (f : ℝ → ℝ) :
    posMean f = ∫ x in Set.Ici (0 : ℝ), x * f x := by rfl

/-- Raw second moment (energy) of a kinetic density `f` over `[0, ∞)`. -/
noncomputable def posSecondMoment (f : ℝ → ℝ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x ^ 2 * f x
theorem posSecondMoment_def :
    posSecondMoment = fun f ↦ ∫ x in Set.Ici (0 : ℝ), x ^ 2 * f x := by rfl
@[simp, grind =] theorem posSecondMoment_apply (f : ℝ → ℝ) :
    posSecondMoment f = ∫ x in Set.Ici (0 : ℝ), x ^ 2 * f x := by rfl

/-- Centered second moment (variance) of a kinetic density `f` over `[0, ∞)`. -/
noncomputable def posVariance (f : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ici (0 : ℝ), (x - posMean f) ^ 2 * f x
theorem posVariance_def :
    posVariance = fun f ↦ ∫ x in Set.Ici (0 : ℝ), (x - posMean f) ^ 2 * f x := by rfl
@[simp, grind =] theorem posVariance_apply (f : ℝ → ℝ) :
    posVariance f = ∫ x in Set.Ici (0 : ℝ), (x - posMean f) ^ 2 * f x := by rfl

/-- Nonnegativity of `posVariance f` whenever `f` is nonnegative on `[0, ∞)`. -/
theorem posVariance_nonneg {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f x) :
    0 ≤ posVariance f := by
  rw [posVariance_apply]
  exact setIntegral_nonneg measurableSet_Ici fun x hx ↦ mul_nonneg (sq_nonneg _) (hf x hx)

/-- Decomposition `posVariance f = posSecondMoment f - (posMean f) ^ 2` for unit-mass densities
integrable up to second order on `[0, ∞)`. -/
theorem posVariance_eq_secondMoment_sub_sq {f : ℝ → ℝ} (hmass : posMass f = 1)
    (hf0 : IntegrableOn f (Set.Ici (0 : ℝ)))
    (hf1 : IntegrableOn (fun x ↦ x * f x) (Set.Ici (0 : ℝ)))
    (hf2 : IntegrableOn (fun x ↦ x ^ 2 * f x) (Set.Ici (0 : ℝ))) :
    posVariance f = posSecondMoment f - (posMean f) ^ 2 := by
  set m := posMean f
  have hsub : IntegrableOn (fun x ↦ x ^ 2 * f x - 2 * m * (x * f x)) (Set.Ici (0 : ℝ)) :=
    Integrable.sub hf2 (hf1.const_mul (2 * m))
  have hexpand : (fun x ↦ (x - m) ^ 2 * f x) =
      fun x ↦ (x ^ 2 * f x - 2 * m * (x * f x)) + m ^ 2 * f x := by ext x; ring
  rw [posVariance_apply, hexpand, integral_add hsub (hf0.const_mul (m ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * m)), integral_const_mul, integral_const_mul]
  change posSecondMoment f - 2 * m * m + m ^ 2 * posMass f = posSecondMoment f - m ^ 2
  rw [hmass]; ring

private lemma setIntegral_Ici_mul_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ x in Set.Ici (0 : ℝ), g x * ProbabilityTheory.gammaPDFReal a r x =
      ∫ x, g x ∂(ProbabilityTheory.gammaMeasure a r) := by
  rw [integral_Ici_eq_integral_Ioi,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr g]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg (le_of_lt hx), smul_eq_mul, mul_comm]

/-- A Gamma probability density with positive shape `a` and rate `r` has unit mass on `[0, ∞)`. -/
theorem posMass_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    posMass (ProbabilityTheory.gammaPDFReal a r) = 1 := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  simpa [posMass_apply] using setIntegral_Ici_mul_gammaPDFReal ha hr (fun _ ↦ 1)

/-- The mean over `[0, ∞)` of `ProbabilityTheory.gammaPDFReal a r` equals `a / r`. -/
theorem posMean_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    posMean (ProbabilityTheory.gammaPDFReal a r) = a / r := by
  rw [posMean_apply, setIntegral_Ici_mul_gammaPDFReal ha hr (fun x ↦ x)]
  exact TauCeti.Probability.integral_id_gammaMeasure ha hr

/-- The variance over `[0, ∞)` of `ProbabilityTheory.gammaPDFReal a r` equals `a / r ^ 2`. -/
theorem posVariance_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    posVariance (ProbabilityTheory.gammaPDFReal a r) = a / r ^ 2 := by
  have hvar := ProbabilityTheory.variance_eq_integral (X := id)
    (μ := ProbabilityTheory.gammaMeasure a r) measurable_id.aemeasurable
  rw [posVariance_apply, setIntegral_Ici_mul_gammaPDFReal ha hr, posMean_gammaPDFReal ha hr,
    ← TauCeti.Probability.variance_id_gammaMeasure ha hr]
  simpa [TauCeti.Probability.integral_id_gammaMeasure ha hr] using hvar.symm

/-- An inverse-Gamma probability density with positive shape `a` and scale `r` has unit mass on
`[0, ∞)`. -/
theorem posMass_inverseGammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    posMass (TauCeti.Probability.inverseGammaPDFReal a r) = 1 := by
  have _ := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure ha hr
  have hcompl : ∀ x ∉ Set.Ici (0 : ℝ), TauCeti.Probability.inverseGammaPDFReal a r x = 0 :=
    fun x hx ↦ TauCeti.Probability.inverseGammaPDFReal_of_nonpos (le_of_not_ge hx) a r
  have hmeas : TauCeti.Probability.inverseGammaMeasure a r = volume.withDensity
      (fun x ↦ ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal a r x)) := by
    rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity a r]
    congr 1; ext x; exact TauCeti.Probability.inverseGammaPDF_eq_ofReal a r x
  have hint := TauCeti.Probability.integral_withDensity_ofReal (μ := volume)
    (TauCeti.Probability.measurable_inverseGammaPDFReal a r).aemeasurable
    (Filter.Eventually.of_forall (TauCeti.Probability.inverseGammaPDFReal_nonneg a r))
    (fun _ : ℝ ↦ (1 : ℝ))
  rw [posMass_apply, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  simpa [← hmeas, smul_eq_mul] using hint.symm

/-- An inverse-Gamma distribution with positive parameters fails to admit finite polynomial
moments of all orders. -/
theorem not_forall_integrable_pow_inverseGammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ¬ ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) (TauCeti.Probability.inverseGammaMeasure a r) := by
  intro h; obtain ⟨n, hn⟩ := exists_nat_gt a
  linarith [(TauCeti.Probability.integrable_pow_inverseGammaMeasure_iff ha hr n).mp (h n)]

/-! ### Holling-II functional responses, interaction frequencies, and redistribution -/

/-- Holling-type II prey predation response `Φ(y) = β * (y / (1 + y))`. -/
noncomputable def hollingPreyResponse (β y : ℝ) : ℝ := β * (y / (1 + y))
theorem hollingPreyResponse_def : hollingPreyResponse = fun β y ↦ β * (y / (1 + y)) := by rfl
@[simp, grind =] theorem hollingPreyResponse_apply (β y : ℝ) :
    hollingPreyResponse β y = β * (y / (1 + y)) := by rfl

/-- Nonnegativity of `hollingPreyResponse β y` for `0 ≤ β` and `0 ≤ y`. -/
theorem hollingPreyResponse_nonneg {β y : ℝ} (hβ : 0 ≤ β) (hy : 0 ≤ y) :
    0 ≤ hollingPreyResponse β y := by rw [hollingPreyResponse_apply]; positivity

/-- Strict upper bound `hollingPreyResponse β y < β` for `0 < β` and `0 ≤ y`. -/
theorem hollingPreyResponse_lt {β y : ℝ} (hβ : 0 < β) (hy : 0 ≤ y) :
    hollingPreyResponse β y < β := by
  rw [hollingPreyResponse_apply]
  nlinarith [(div_lt_one (by linarith : (0 : ℝ) < 1 + y)).mpr (by linarith)]

/-- Product cancellation `(1 + y) * hollingPreyResponse β y = β * y` on `[0, ∞)`. -/
theorem interactionFreq_mul_hollingPreyResponse {β y : ℝ} (hy : 0 ≤ y) :
    (1 + y) * hollingPreyResponse β y = β * y := by
  have : 1 + y ≠ 0 := by linarith
  rw [hollingPreyResponse_apply]; field_simp

/-- Holling-type II predator growth response `Ψ(x) = γ * ((x - μ) / (1 + x))`. -/
noncomputable def hollingPredatorResponse (γ μ x : ℝ) : ℝ := γ * ((x - μ) / (1 + x))
theorem hollingPredatorResponse_def :
    hollingPredatorResponse = fun γ μ x ↦ γ * ((x - μ) / (1 + x)) := by rfl
@[simp, grind =] theorem hollingPredatorResponse_apply (γ μ x : ℝ) :
    hollingPredatorResponse γ μ x = γ * ((x - μ) / (1 + x)) := by rfl

/-- Lower bound `-γ * μ ≤ hollingPredatorResponse γ μ x` for `0 ≤ γ`, `0 ≤ μ`, and `0 ≤ x`. -/
theorem neg_mul_le_hollingPredatorResponse {γ μ x : ℝ} (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hx : 0 ≤ x) :
    -γ * μ ≤ hollingPredatorResponse γ μ x := by
  rw [hollingPredatorResponse_apply, ← mul_div_assoc, le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hγ (mul_nonneg hμ hx)]

private lemma neg_mul_lt_hollingPredatorResponse {γ μ x : ℝ} (hγ : 0 < γ) (hμ : 0 ≤ μ)
    (hx : 0 < x) : -γ * μ < hollingPredatorResponse γ μ x := by
  rw [hollingPredatorResponse_apply, ← mul_div_assoc, lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos hγ hx, mul_nonneg hγ.le (mul_nonneg hμ hx.le)]

/-- Product cancellation `(1 + x) * hollingPredatorResponse γ μ x = γ * (x - μ)` on `[0, ∞)`. -/
theorem interactionFreq_mul_hollingPredatorResponse {γ μ x : ℝ} (hx : 0 ≤ x) :
    (1 + x) * hollingPredatorResponse γ μ x = γ * (x - μ) := by
  have : 1 + x ≠ 0 := by linarith
  rw [hollingPredatorResponse_apply]; field_simp

/-- Holling-type II intraspecific competition response `(α / K) * (xStar / (1 + xStar))`. -/
noncomputable def hollingIntraspecificResponse (α K xStar : ℝ) : ℝ :=
  (α / K) * (xStar / (1 + xStar))
theorem hollingIntraspecificResponse_def :
    hollingIntraspecificResponse = fun α K xStar ↦ (α / K) * (xStar / (1 + xStar)) := by rfl
@[simp, grind =] theorem hollingIntraspecificResponse_apply (α K xStar : ℝ) :
    hollingIntraspecificResponse α K xStar = (α / K) * (xStar / (1 + xStar)) := by rfl

/-- Nonnegativity of `hollingIntraspecificResponse α K xStar` on `[0, ∞)`. -/
theorem hollingIntraspecificResponse_nonneg {α K xStar : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hx : 0 ≤ xStar) : 0 ≤ hollingIntraspecificResponse α K xStar := by
  rw [hollingIntraspecificResponse_apply]; positivity

/-- Strict upper bound `hollingIntraspecificResponse α K xStar < α / K` on `[0, ∞)`. -/
theorem hollingIntraspecificResponse_lt {α K xStar : ℝ} (hα : 0 < α) (hK : 0 < K)
    (hx : 0 ≤ xStar) : hollingIntraspecificResponse α K xStar < α / K := by
  simpa [hollingIntraspecificResponse_apply, hollingPreyResponse_apply] using
    hollingPreyResponse_lt (div_pos hα hK) hx

/-- Product cancellation `(1 + xStar) * hollingIntraspecificResponse α K xStar = (α / K) * xStar`
on `[0, ∞)`. -/
theorem interactionFreq_mul_hollingIntraspecificResponse {α K xStar : ℝ} (hx : 0 ≤ xStar) :
    (1 + xStar) * hollingIntraspecificResponse α K xStar = (α / K) * xStar := by
  have : 1 + xStar ≠ 0 := by linarith
  rw [hollingIntraspecificResponse_apply]; field_simp

/-- Linear binary encounter frequency `κ(u) = 1 + u`. -/
def interactionFreq (u : ℝ) : ℝ := 1 + u
theorem interactionFreq_def : interactionFreq = fun u ↦ 1 + u := by rfl
@[simp, grind =] theorem interactionFreq_apply (u : ℝ) : interactionFreq u = 1 + u := by rfl

/-- Positivity of `interactionFreq u` for `0 ≤ u`. -/
theorem interactionFreq_pos {u : ℝ} (hu : 0 ≤ u) : 0 < interactionFreq u := by
  rw [interactionFreq_apply]; linarith

/-- Environmental redistribution microscopic update `x + rate * (z - coeff * x)`. -/
def redistributionUpdate (rate coeff x z : ℝ) : ℝ := x + rate * (z - coeff * x)
theorem redistributionUpdate_def :
    redistributionUpdate = fun rate coeff x z ↦ x + rate * (z - coeff * x) := by rfl
@[simp, grind =] theorem redistributionUpdate_apply (rate coeff x z : ℝ) :
    redistributionUpdate rate coeff x z = x + rate * (z - coeff * x) := by rfl

/-- Nonnegativity of `redistributionUpdate` when `0 ≤ rate`, `rate * coeff ≤ 1`, `0 ≤ x, z`. -/
theorem redistributionUpdate_nonneg {rate coeff x z : ℝ} (hrate : 0 ≤ rate)
    (hrc : rate * coeff ≤ 1) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 ≤ redistributionUpdate rate coeff x z := by
  rw [redistributionUpdate_apply]
  nlinarith [mul_nonneg (sub_nonneg.mpr hrc) hx, mul_nonneg hrate hz]

/-- Strict positivity of `redistributionUpdate` when `0 < rate`, `rate * coeff < 1`, `0 < x`, and
`0 ≤ z`. -/
theorem redistributionUpdate_pos {rate coeff x z : ℝ} (hrate : 0 < rate)
    (hrc : rate * coeff < 1) (hx : 0 < x) (hz : 0 ≤ z) :
    0 < redistributionUpdate rate coeff x z := by
  rw [redistributionUpdate_apply]
  nlinarith [mul_pos (sub_pos.mpr hrc) hx, mul_nonneg hrate.le hz]

/-! ### Microscopic updates, positivity with indicator cutoff, and sublinear sharpness -/

/-- Binary prey microscopic update with `(1 - p) * s₀` indicator cutoff on the noise term. -/
noncomputable def microPreyUpdate (p s₀ xBar β x y η₁ : ℝ) : ℝ :=
  x - hollingPreyResponse β y * x +
    (x / xBar) ^ p * (Set.Ici ((1 - p) * s₀)).indicator (fun _ ↦ (1 : ℝ)) x * η₁
theorem microPreyUpdate_def : microPreyUpdate = fun p s₀ xBar β x y η₁ ↦
    x - hollingPreyResponse β y * x +
      (x / xBar) ^ p * (Set.Ici ((1 - p) * s₀)).indicator (fun _ ↦ (1 : ℝ)) x * η₁ := by rfl
@[simp, grind =] theorem microPreyUpdate_apply (p s₀ xBar β x y η₁ : ℝ) :
    microPreyUpdate p s₀ xBar β x y η₁ = x - hollingPreyResponse β y * x +
      (x / xBar) ^ p * (Set.Ici ((1 - p) * s₀)).indicator (fun _ ↦ (1 : ℝ)) x * η₁ := by rfl

/-- Binary predator microscopic update with `(1 - p) * s₀` indicator cutoff on the noise term. -/
noncomputable def microPredatorUpdate (p s₀ yBar γ μ x y η₂ : ℝ) : ℝ :=
  y + hollingPredatorResponse γ μ x * y +
    (y / yBar) ^ p * (Set.Ici ((1 - p) * s₀)).indicator (fun _ ↦ (1 : ℝ)) y * η₂
theorem microPredatorUpdate_def : microPredatorUpdate = fun p s₀ yBar γ μ x y η₂ ↦
    y + hollingPredatorResponse γ μ x * y +
      (y / yBar) ^ p * (Set.Ici ((1 - p) * s₀)).indicator (fun _ ↦ (1 : ℝ)) y * η₂ := by rfl
@[simp, grind =] theorem microPredatorUpdate_apply (p s₀ yBar γ μ x y η₂ : ℝ) :
    microPredatorUpdate p s₀ yBar γ μ x y η₂ = y + hollingPredatorResponse γ μ x * y +
      (y / yBar) ^ p * (Set.Ici ((1 - p) * s₀)).indicator (fun _ ↦ (1 : ℝ)) y * η₂ := by rfl

/-- Unrestricted binary prey microscopic update omitting the indicator cutoff. -/
noncomputable def microPreyUpdateUnrestricted (p xBar β x y η₁ : ℝ) : ℝ :=
  x - hollingPreyResponse β y * x + (x / xBar) ^ p * η₁
theorem microPreyUpdateUnrestricted_def : microPreyUpdateUnrestricted = fun p xBar β x y η₁ ↦
    x - hollingPreyResponse β y * x + (x / xBar) ^ p * η₁ := by rfl
@[simp, grind =] theorem microPreyUpdateUnrestricted_apply (p xBar β x y η₁ : ℝ) :
    microPreyUpdateUnrestricted p xBar β x y η₁ =
      x - hollingPreyResponse β y * x + (x / xBar) ^ p * η₁ := by rfl

/-- Intraspecific logistic prey microscopic update (`p = 1/2`, `xBar = 1`). -/
noncomputable def microLogisticPreyUpdate (s₀ α K x xStar η₁ : ℝ) : ℝ :=
  x - hollingIntraspecificResponse α K xStar * x +
    Real.sqrt x * (Set.Ici (s₀ / 2)).indicator (fun _ ↦ (1 : ℝ)) x * η₁
theorem microLogisticPreyUpdate_def : microLogisticPreyUpdate = fun s₀ α K x xStar η₁ ↦
    x - hollingIntraspecificResponse α K xStar * x +
      Real.sqrt x * (Set.Ici (s₀ / 2)).indicator (fun _ ↦ (1 : ℝ)) x * η₁ := by rfl
@[simp, grind =] theorem microLogisticPreyUpdate_apply (s₀ α K x xStar η₁ : ℝ) :
    microLogisticPreyUpdate s₀ α K x xStar η₁ = x - hollingIntraspecificResponse α K xStar * x +
      Real.sqrt x * (Set.Ici (s₀ / 2)).indicator (fun _ ↦ (1 : ℝ)) x * η₁ := by rfl

private lemma cutoff_noise_lower_bound {p s₀ uBar c u η : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hs₀ : 0 < s₀) (huBar : 0 < uBar) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hη : -c * ((1 - p) * s₀) ^ (1 - p) * uBar ^ p ≤ η) :
    -c * u ≤ (u / uBar) ^ p * (Set.Ici ((1 - p) * s₀)).indicator (fun _ ↦ (1 : ℝ)) u * η := by
  by_cases hmem : u ∈ Set.Ici ((1 - p) * s₀)
  · rw [Set.indicator_of_mem hmem, mul_one]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp [Real.zero_rpow hp₀.ne']
    · have hpow_le : ((1 - p) * s₀) ^ (1 - p) ≤ u ^ (1 - p) :=
        Real.rpow_le_rpow (mul_nonneg (sub_nonneg.mpr hp₁) hs₀.le) hmem (sub_nonneg.mpr hp₁)
      have huBar_p : 0 < uBar ^ p := Real.rpow_pos_of_pos huBar p
      have hη' : -c * u ^ (1 - p) * uBar ^ p ≤ η := by
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hc) huBar_p.le]
      calc -c * u = -c * (u ^ p * u ^ (1 - p)) := by
            rw [← Real.rpow_add hu_pos, add_sub_cancel, Real.rpow_one]
        _ = (u ^ p / uBar ^ p) * (-c * u ^ (1 - p) * uBar ^ p) := by field_simp [huBar_p.ne']
        _ = (u / uBar) ^ p * (-c * u ^ (1 - p) * uBar ^ p) := by rw [Real.div_rpow hu huBar.le]
        _ ≤ (u / uBar) ^ p * η :=
            mul_le_mul_of_nonneg_left hη' (Real.rpow_nonneg (div_nonneg hu huBar.le) p)
  · rw [Set.indicator_of_notMem hmem]; nlinarith

/-- Nonnegativity of `microPreyUpdate` for `0 < p ≤ 1` under the cutoff noise lower bound. -/
theorem microPreyUpdate_nonneg {p s₀ xBar β x y η₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hs₀ : 0 < s₀) (hxBar : 0 < xBar) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hη : -(1 - β) * ((1 - p) * s₀) ^ (1 - p) * xBar ^ p ≤ η₁) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    0 ≤ microPreyUpdate p s₀ xBar β x y η₁ := by
  have hphi := hollingPreyResponse_lt hβ₀ hy
  have hnoise := cutoff_noise_lower_bound hp₀ hp₁ hs₀ hxBar (sub_nonneg.mpr hβ₁.le) hx
    (by simpa [neg_mul] using hη)
  rw [microPreyUpdate_apply]; nlinarith

/-- Strict positivity of `microPreyUpdate` for `0 < p ≤ 1` and `0 < x` under the cutoff bound. -/
theorem microPreyUpdate_pos {p s₀ xBar β x y η₁ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hs₀ : 0 < s₀) (hxBar : 0 < xBar) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hη : -(1 - β) * ((1 - p) * s₀) ^ (1 - p) * xBar ^ p ≤ η₁) (hy : 0 ≤ y) (hx : 0 < x) :
    0 < microPreyUpdate p s₀ xBar β x y η₁ := by
  have hphi := hollingPreyResponse_lt hβ₀ hy
  have hnoise := cutoff_noise_lower_bound hp₀ hp₁ hs₀ hxBar (sub_nonneg.mpr hβ₁.le) hx.le
    (by simpa [neg_mul] using hη)
  rw [microPreyUpdate_apply]; nlinarith

/-- Nonnegativity of `microPreyUpdate` at `p = 1` when `-(1 - β) * xBar ≤ η₁`. -/
theorem microPreyUpdate_nonneg_p_one {s₀ xBar β x y η₁ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hxBar : 0 < xBar) (hη : -(1 - β) * xBar ≤ η₁) (hy : 0 ≤ y) (hx : 0 ≤ x) :
    0 ≤ microPreyUpdate 1 s₀ xBar β x y η₁ := by
  have heq : microPreyUpdate 1 s₀ xBar β x y η₁ = microPreyUpdate 1 1 xBar β x y η₁ := by
    simp [microPreyUpdate_apply]
  rw [heq]
  exact microPreyUpdate_nonneg one_pos le_rfl one_pos hxBar hβ₀ hβ₁ (by simpa using hη) hy hx

/-- Strict positivity of `microPreyUpdate` at `p = 1` for `0 < x` when `-(1 - β) * xBar ≤ η₁`. -/
theorem microPreyUpdate_pos_p_one {s₀ xBar β x y η₁ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hxBar : 0 < xBar) (hη : -(1 - β) * xBar ≤ η₁) (hy : 0 ≤ y) (hx : 0 < x) :
    0 < microPreyUpdate 1 s₀ xBar β x y η₁ := by
  have heq : microPreyUpdate 1 s₀ xBar β x y η₁ = microPreyUpdate 1 1 xBar β x y η₁ := by
    simp [microPreyUpdate_apply]
  rw [heq]
  exact microPreyUpdate_pos one_pos le_rfl one_pos hxBar hβ₀ hβ₁ (by simpa using hη) hy hx

/-- Nonnegativity of `microPredatorUpdate` for `0 < p ≤ 1` under the cutoff noise lower bound. -/
theorem microPredatorUpdate_nonneg {p s₀ yBar γ μ x y η₂ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hs₀ : 0 < s₀) (hyBar : 0 < yBar) (hγ : 0 < γ) (hμ : 1 ≤ μ) (hγμ : γ * μ < 1)
    (hη : -(1 - γ * μ) * ((1 - p) * s₀) ^ (1 - p) * yBar ^ p ≤ η₂) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ microPredatorUpdate p s₀ yBar γ μ x y η₂ := by
  have hpsi := neg_mul_le_hollingPredatorResponse hγ.le (by linarith : 0 ≤ μ) hx
  have hnoise := cutoff_noise_lower_bound hp₀ hp₁ hs₀ hyBar (sub_nonneg.mpr hγμ.le) hy
    (by simpa [neg_mul] using hη)
  rw [microPredatorUpdate_apply]; nlinarith

/-- Strict positivity of `microPredatorUpdate` for `0 < p ≤ 1` and `0 < y` when either `0 < x` or
the cutoff noise bound holds strictly. -/
theorem microPredatorUpdate_pos {p s₀ yBar γ μ x y η₂ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hs₀ : 0 < s₀) (hyBar : 0 < yBar) (hγ : 0 < γ) (hμ : 1 ≤ μ) (hγμ : γ * μ < 1)
    (hη : -(1 - γ * μ) * ((1 - p) * s₀) ^ (1 - p) * yBar ^ p ≤ η₂) (hx : 0 ≤ x) (hy : 0 < y)
    (hstrict : 0 < x ∨ -(1 - γ * μ) * ((1 - p) * s₀) ^ (1 - p) * yBar ^ p < η₂) :
    0 < microPredatorUpdate p s₀ yBar γ μ x y η₂ := by
  rcases hstrict with hx_pos | hη_lt
  · have hpsi := neg_mul_lt_hollingPredatorResponse hγ (by linarith : 0 ≤ μ) hx_pos
    have hnoise := cutoff_noise_lower_bound hp₀ hp₁ hs₀ hyBar (sub_nonneg.mpr hγμ.le) hy.le
      (by simpa [neg_mul] using hη)
    rw [microPredatorUpdate_apply]; nlinarith
  · have hpsi := neg_mul_le_hollingPredatorResponse hγ.le (by linarith : 0 ≤ μ) hx
    rw [microPredatorUpdate_apply]
    by_cases hmem : y ∈ Set.Ici ((1 - p) * s₀)
    · rw [Set.indicator_of_mem hmem, mul_one]
      have hpow_le : ((1 - p) * s₀) ^ (1 - p) ≤ y ^ (1 - p) :=
        Real.rpow_le_rpow (mul_nonneg (sub_nonneg.mpr hp₁) hs₀.le) hmem (sub_nonneg.mpr hp₁)
      have hyBar_p : 0 < yBar ^ p := Real.rpow_pos_of_pos hyBar p
      have hη' : -(1 - γ * μ) * y ^ (1 - p) * yBar ^ p < η₂ := by
        linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_le (sub_nonneg.mpr hγμ.le)) hyBar_p.le]
      have hdiv_pos : 0 < (y / yBar) ^ p := Real.rpow_pos_of_pos (div_pos hy hyBar) p
      have hnoise : -(1 - γ * μ) * y < (y / yBar) ^ p * η₂ := by
        calc -(1 - γ * μ) * y = -(1 - γ * μ) * (y ^ p * y ^ (1 - p)) := by
              rw [← Real.rpow_add hy, add_sub_cancel, Real.rpow_one]
          _ = (y / yBar) ^ p * (-(1 - γ * μ) * y ^ (1 - p) * yBar ^ p) := by
              rw [Real.div_rpow hy.le hyBar.le]; field_simp [hyBar_p.ne']
          _ < (y / yBar) ^ p * η₂ := mul_lt_mul_of_pos_left hη' hdiv_pos
      nlinarith
    · rw [Set.indicator_of_notMem hmem]; nlinarith

/-- Nonnegativity of `microPredatorUpdate` at `p = 1` when `-(1 - γ * μ) * yBar ≤ η₂`. -/
theorem microPredatorUpdate_nonneg_p_one {s₀ yBar γ μ x y η₂ : ℝ} (hγ : 0 < γ) (hμ : 1 ≤ μ)
    (hγμ : γ * μ < 1) (hyBar : 0 < yBar) (hη : -(1 - γ * μ) * yBar ≤ η₂) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : 0 ≤ microPredatorUpdate 1 s₀ yBar γ μ x y η₂ := by
  have heq : microPredatorUpdate 1 s₀ yBar γ μ x y η₂ =
      microPredatorUpdate 1 1 yBar γ μ x y η₂ := by simp [microPredatorUpdate_apply]
  rw [heq]
  exact microPredatorUpdate_nonneg one_pos le_rfl one_pos hyBar hγ hμ hγμ
    (by simpa using hη) hx hy

/-- Strict positivity of `microPredatorUpdate` at `p = 1` for `0 < y` whenever either `0 < x` or
`-(1 - γ * μ) * yBar < η₂`. -/
theorem microPredatorUpdate_pos_p_one {s₀ yBar γ μ x y η₂ : ℝ} (hγ : 0 < γ) (hμ : 1 ≤ μ)
    (hγμ : γ * μ < 1) (hyBar : 0 < yBar) (hη : -(1 - γ * μ) * yBar ≤ η₂) (hx : 0 ≤ x)
    (hy : 0 < y) (hstrict : 0 < x ∨ -(1 - γ * μ) * yBar < η₂) :
    0 < microPredatorUpdate 1 s₀ yBar γ μ x y η₂ := by
  have heq : microPredatorUpdate 1 s₀ yBar γ μ x y η₂ =
      microPredatorUpdate 1 1 yBar γ μ x y η₂ := by simp [microPredatorUpdate_apply]
  rw [heq]
  exact microPredatorUpdate_pos one_pos le_rfl one_pos hyBar hγ hμ hγμ (by simpa using hη) hx hy
    (by simpa using hstrict)

private lemma microLogisticPreyUpdate_eq_microPreyUpdate (s₀ α K x xStar η₁ : ℝ) :
    microLogisticPreyUpdate s₀ α K x xStar η₁ =
      microPreyUpdate (1 / 2) s₀ 1 (α / K) x xStar η₁ := by
  have hset : (1 - (1 / 2 : ℝ)) * s₀ = s₀ / 2 := by ring
  rw [microLogisticPreyUpdate_apply, microPreyUpdate_apply, hollingPreyResponse_apply,
    hollingIntraspecificResponse_apply, hset, div_one, Real.sqrt_eq_rpow]

/-- Nonnegativity of `microLogisticPreyUpdate` under `0 < α`, `0 < K`, `α / K < 1`, `0 < s₀`, and
`-(1 - α / K) * √(s₀ / 2) ≤ η₁`. -/
theorem microLogisticPreyUpdate_nonneg {s₀ α K x xStar η₁ : ℝ} (hα : 0 < α) (hK : 0 < K)
    (hαK : α / K < 1) (hs₀ : 0 < s₀) (hη : -(1 - α / K) * Real.sqrt (s₀ / 2) ≤ η₁)
    (hxStar : 0 ≤ xStar) (hx : 0 ≤ x) :
    0 ≤ microLogisticPreyUpdate s₀ α K x xStar η₁ := by
  rw [microLogisticPreyUpdate_eq_microPreyUpdate]
  refine microPreyUpdate_nonneg (by norm_num) (by norm_num) hs₀ one_pos (div_pos hα hK) hαK ?_
    hxStar hx
  have hsqrt : ((1 - (1 / 2 : ℝ)) * s₀) ^ (1 - (1 / 2 : ℝ)) * (1 : ℝ) ^ (1 / 2 : ℝ) =
      Real.sqrt (s₀ / 2) := by
    rw [Real.one_rpow, mul_one, Real.sqrt_eq_rpow]; congr 1 <;> ring
  rw [mul_assoc, hsqrt]; exact hη

/-- Strict positivity of `microLogisticPreyUpdate` for `0 < x` under `0 < α`, `0 < K`,
`α / K < 1`, `0 < s₀`, and `-(1 - α / K) * √(s₀ / 2) ≤ η₁`. -/
theorem microLogisticPreyUpdate_pos {s₀ α K x xStar η₁ : ℝ} (hα : 0 < α) (hK : 0 < K)
    (hαK : α / K < 1) (hs₀ : 0 < s₀) (hη : -(1 - α / K) * Real.sqrt (s₀ / 2) ≤ η₁)
    (hxStar : 0 ≤ xStar) (hx : 0 < x) :
    0 < microLogisticPreyUpdate s₀ α K x xStar η₁ := by
  rw [microLogisticPreyUpdate_eq_microPreyUpdate]
  refine microPreyUpdate_pos (by norm_num) (by norm_num) hs₀ one_pos (div_pos hα hK) hαK ?_
    hxStar hx
  have hsqrt : ((1 - (1 / 2 : ℝ)) * s₀) ^ (1 - (1 / 2 : ℝ)) * (1 : ℝ) ^ (1 / 2 : ℝ) =
      Real.sqrt (s₀ / 2) := by
    rw [Real.one_rpow, mul_one, Real.sqrt_eq_rpow]; congr 1 <;> ring
  rw [mul_assoc, hsqrt]; exact hη

private lemma microPreyUpdateUnrestricted_neg_of_lt {p xBar β x y η₁ : ℝ} (hp₁ : p < 1)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hxBar : 0 < xBar) (hy : 0 ≤ y) (hη : η₁ < 0) (hx : 0 < x)
    (hx_small : x < ((-η₁) / ((1 - hollingPreyResponse β y) * xBar ^ p)) ^ (1 / (1 - p))) :
    microPreyUpdateUnrestricted p xBar β x y η₁ < 0 := by
  set C := 1 - hollingPreyResponse β y
  have hC_pos : 0 < C := sub_pos.mpr (lt_trans (hollingPreyResponse_lt hβ₀ hy) hβ₁)
  have hxBar_p : 0 < xBar ^ p := Real.rpow_pos_of_pos hxBar p
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hbase_pos : 0 < (-η₁) / (C * xBar ^ p) := div_pos (neg_pos.mpr hη) (mul_pos hC_pos hxBar_p)
  have hrpow : x ^ (1 - p) < (-η₁) / (C * xBar ^ p) := by
    calc x ^ (1 - p) < (((-η₁) / (C * xBar ^ p)) ^ (1 / (1 - p))) ^ (1 - p) :=
          Real.rpow_lt_rpow hx.le hx_small h1p
      _ = (-η₁) / (C * xBar ^ p) := by
          rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel h1p.ne', Real.rpow_one]
  have hprod : C * x < -(x / xBar) ^ p * η₁ := by
    calc C * x = C * (x ^ p * x ^ (1 - p)) := by
          rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
      _ < C * (x ^ p * ((-η₁) / (C * xBar ^ p))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hrpow (Real.rpow_pos_of_pos hx p)) hC_pos
      _ = -(x / xBar) ^ p * η₁ := by
          rw [Real.div_rpow hx.le hxBar.le]; field_simp [hC_pos.ne', hxBar_p.ne']
  rw [microPreyUpdateUnrestricted_apply]; nlinarith

/-- Without the indicator cutoff, for any `p < 1` and any negative noise realization `η₁ < 0`,
there exists a positive group size `x > 0` sent to a strictly negative post-interaction size. -/
theorem exists_microPreyUpdateUnrestricted_neg {p xBar β y η₁ : ℝ} (hp₁ : p < 1)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hxBar : 0 < xBar) (hy : 0 ≤ y) (hη : η₁ < 0) :
    ∃ x > 0, microPreyUpdateUnrestricted p xBar β x y η₁ < 0 := by
  have hC_pos : 0 < 1 - hollingPreyResponse β y :=
    sub_pos.mpr (lt_trans (hollingPreyResponse_lt hβ₀ hy) hβ₁)
  set δ := ((-η₁) / ((1 - hollingPreyResponse β y) * xBar ^ p)) ^ (1 / (1 - p))
  have hδ : 0 < δ := Real.rpow_pos_of_pos
    (div_pos (neg_pos.mpr hη) (mul_pos hC_pos (Real.rpow_pos_of_pos hxBar p))) _
  exact ⟨δ / 2, half_pos hδ,
    microPreyUpdateUnrestricted_neg_of_lt hp₁ hβ₀ hβ₁ hxBar hy hη (half_pos hδ) (half_lt_self hδ)⟩

/-- Without the indicator cutoff, no zero-mean measure `ν` with strictly positive second moment
can keep `microPreyUpdateUnrestricted p xBar β x y η` almost-surely nonnegative for all `x > 0`
when `p < 1`. -/
theorem not_unrestricted_nonneg_of_zeroMean_posSecondMoment {p xBar β y : ℝ}
    {ν : Measure ℝ} (hp₁ : p < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hxBar : 0 < xBar) (hy : 0 ≤ y) (hint : Integrable id ν) (hmean : ∫ η, η ∂ν = 0)
    (hint2 : Integrable (fun η : ℝ ↦ η ^ 2) ν) (hsq : 0 < ∫ η, η ^ 2 ∂ν) :
    ¬ ∀ x > 0, ∀ᵐ η ∂ν, 0 ≤ microPreyUpdateUnrestricted p xBar β x y η := by
  intro hall
  have hseq : ∀ n : ℕ, ∀ᵐ η ∂ν,
      0 ≤ microPreyUpdateUnrestricted p xBar β (1 / ((n : ℝ) + 1)) y η :=
    fun n ↦ hall _ (by positivity)
  rw [← ae_all_iff] at hseq
  have hη_nonneg : 0 ≤ᵐ[ν] (id : ℝ → ℝ) := by
    filter_upwards [hseq] with η hη
    change 0 ≤ η; by_contra! hneg
    have hC_pos : 0 < 1 - hollingPreyResponse β y :=
      sub_pos.mpr (lt_trans (hollingPreyResponse_lt hβ₀ hy) hβ₁)
    set δ := ((-η) / ((1 - hollingPreyResponse β y) * xBar ^ p)) ^ (1 / (1 - p))
    have hδ : 0 < δ := Real.rpow_pos_of_pos
      (div_pos (neg_pos.mpr hneg) (mul_pos hC_pos (Real.rpow_pos_of_pos hxBar p))) _
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hxn_lt : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀' hδ).mp hn]
    exact not_lt_of_ge (hη n)
      (microPreyUpdateUnrestricted_neg_of_lt hp₁ hβ₀ hβ₁ hxBar hy hneg (by positivity) hxn_lt)
  have hη_zero : (id : ℝ → ℝ) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hη_nonneg hint).mp hmean
  have hsq_zero : (fun η : ℝ ↦ η ^ 2) =ᵐ[ν] 0 := by
    filter_upwards [hη_zero] with η hη; have hη' : η = 0 := hη; change η ^ 2 = 0; simp [hη']
  have hnn : 0 ≤ᵐ[ν] fun η : ℝ ↦ η ^ 2 := Filter.Eventually.of_forall fun η ↦ sq_nonneg η
  linarith [(integral_eq_zero_iff_of_nonneg_ae hnn hint2).mpr hsq_zero]

/-! ### Canonical Rademacher Holling noise kernel -/

/-- Holling-type II stochastic diffusion amplitude `√(σ * (max u 0 / (1 + max u 0)))`. -/
noncomputable def hollingNoiseAmp (σ u : ℝ) : ℝ := Real.sqrt (σ * (max u 0 / (1 + max u 0)))
theorem hollingNoiseAmp_def :
    hollingNoiseAmp = fun σ u ↦ Real.sqrt (σ * (max u 0 / (1 + max u 0))) := by rfl
@[simp, grind =] theorem hollingNoiseAmp_apply (σ u : ℝ) :
    hollingNoiseAmp σ u = Real.sqrt (σ * (max u 0 / (1 + max u 0))) := by rfl

private lemma hollingNoiseAmp_le_sqrt {σ : ℝ} (hσ : 0 ≤ σ) (u : ℝ) :
    hollingNoiseAmp σ u ≤ Real.sqrt σ := by
  rw [hollingNoiseAmp_apply]; refine Real.sqrt_le_sqrt ?_
  have hmax : 0 ≤ max u 0 := le_max_right u 0
  nlinarith [(div_le_one (by linarith : (0 : ℝ) < 1 + max u 0)).mpr (by linarith)]

/-- Symmetric two-point Rademacher measure at `± hollingNoiseAmp σ u`. -/
noncomputable def hollingNoiseMeasure (σ u : ℝ) : Measure ℝ :=
  (2 : ENNReal)⁻¹ • Measure.dirac (-hollingNoiseAmp σ u) +
    (2 : ENNReal)⁻¹ • Measure.dirac (hollingNoiseAmp σ u)
theorem hollingNoiseMeasure_def : hollingNoiseMeasure = fun σ u ↦
    (2 : ENNReal)⁻¹ • Measure.dirac (-hollingNoiseAmp σ u) +
      (2 : ENNReal)⁻¹ • Measure.dirac (hollingNoiseAmp σ u) := by rfl

/-- `hollingNoiseMeasure σ u` is a probability measure on `ℝ` for all `σ, u : ℝ`. -/
instance isProbabilityMeasure_hollingNoiseMeasure (σ u : ℝ) :
    IsProbabilityMeasure (hollingNoiseMeasure σ u) where
  measure_univ := by simp [hollingNoiseMeasure, ENNReal.inv_two_add_inv_two]

/-- Every function into a normed group is integrable against `hollingNoiseMeasure σ u`. -/
theorem integrable_hollingNoiseMeasure {E : Type*} [NormedAddCommGroup E] (σ u : ℝ) (f : ℝ → E) :
    Integrable f (hollingNoiseMeasure σ u) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

/-- Two-point evaluation formula for Bochner integrals against `hollingNoiseMeasure σ u`. -/
theorem integral_hollingNoiseMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (σ u : ℝ) (f : ℝ → E) :
    ∫ η, f η ∂(hollingNoiseMeasure σ u) =
      (2 : ℝ)⁻¹ • f (-hollingNoiseAmp σ u) + (2 : ℝ)⁻¹ • f (hollingNoiseAmp σ u) := by
  rw [hollingNoiseMeasure,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]

/-- `hollingNoiseMeasure σ u` has zero mean for all `σ, u : ℝ`. -/
theorem integral_id_hollingNoiseMeasure (σ u : ℝ) :
    ∫ η, η ∂(hollingNoiseMeasure σ u) = 0 := by
  rw [integral_hollingNoiseMeasure, smul_eq_mul, smul_eq_mul]; ring

/-- Second moment `∫ η, η ^ 2 ∂(hollingNoiseMeasure σ u) = σ * (u / (1 + u))` on `[0, ∞)`. -/
theorem integral_sq_hollingNoiseMeasure {σ u : ℝ} (hσ : 0 ≤ σ) (hu : 0 ≤ u) :
    ∫ η, η ^ 2 ∂(hollingNoiseMeasure σ u) = σ * (u / (1 + u)) := by
  rw [integral_hollingNoiseMeasure, smul_eq_mul, smul_eq_mul]
  have hsq : (2 : ℝ)⁻¹ * (-hollingNoiseAmp σ u) ^ 2 + (2 : ℝ)⁻¹ * (hollingNoiseAmp σ u) ^ 2 =
      (hollingNoiseAmp σ u) ^ 2 := by ring
  rw [hsq, hollingNoiseAmp_apply, max_eq_left hu, Real.sq_sqrt (by positivity)]

/-- Uniform bound `∫ η, |η| ^ 3 ∂(hollingNoiseMeasure σ u) ≤ σ ^ (3 / 2)` for `0 ≤ σ`. -/
theorem integral_abs_cube_hollingNoiseMeasure_le {σ : ℝ} (hσ : 0 ≤ σ) (u : ℝ) :
    ∫ η, |η| ^ 3 ∂(hollingNoiseMeasure σ u) ≤ σ ^ ((3 : ℝ) / 2) := by
  rw [integral_hollingNoiseMeasure, smul_eq_mul, smul_eq_mul, abs_neg]
  have h0 : 0 ≤ hollingNoiseAmp σ u := Real.sqrt_nonneg _
  have hsum : (2 : ℝ)⁻¹ * |hollingNoiseAmp σ u| ^ 3 + (2 : ℝ)⁻¹ * |hollingNoiseAmp σ u| ^ 3 =
      (hollingNoiseAmp σ u) ^ 3 := by rw [abs_of_nonneg h0]; ring
  rw [hsum]
  calc (hollingNoiseAmp σ u) ^ 3
      ≤ (Real.sqrt σ) ^ 3 := pow_le_pow_left₀ h0 (hollingNoiseAmp_le_sqrt hσ u) 3
    _ = σ ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hσ]; norm_num

/-- Almost-sure lower support bound `-B ≤ η` under `hollingNoiseMeasure σ u` for `√σ ≤ B`. -/
theorem ae_lower_bound_hollingNoiseMeasure {σ : ℝ} (hσ : 0 ≤ σ) (u : ℝ) {B : ℝ}
    (hB : Real.sqrt σ ≤ B) : ∀ᵐ η ∂(hollingNoiseMeasure σ u), -B ≤ η := by
  have hle : hollingNoiseAmp σ u ≤ B := (hollingNoiseAmp_le_sqrt hσ u).trans hB
  have h0 : 0 ≤ hollingNoiseAmp σ u := Real.sqrt_nonneg _
  rw [hollingNoiseMeasure, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
  · rw [ae_dirac_eq]; change -B ≤ -hollingNoiseAmp σ u; linarith
  · rw [ae_dirac_eq]; change -B ≤ hollingNoiseAmp σ u; linarith

/-! ### Planar `ℓ¹` distance, Fokker–Planck flux, and benchmark parameters -/

/-- Planar `ℓ¹` distance `|p.1 - q.1| + |p.2 - q.2|` on `ℝ × ℝ`. -/
def l1PairDist (p q : ℝ × ℝ) : ℝ := |p.1 - q.1| + |p.2 - q.2|
theorem l1PairDist_def : l1PairDist = fun p q : ℝ × ℝ ↦ |p.1 - q.1| + |p.2 - q.2| := by rfl
@[simp, grind =] theorem l1PairDist_apply (p q : ℝ × ℝ) :
    l1PairDist p q = |p.1 - q.1| + |p.2 - q.2| := by rfl

/-- Self-distance vanishes for `l1PairDist`. -/
theorem l1PairDist_self (p : ℝ × ℝ) : l1PairDist p p = 0 := by simp [l1PairDist_apply]

/-- Symmetry of `l1PairDist`. -/
theorem l1PairDist_comm (p q : ℝ × ℝ) : l1PairDist p q = l1PairDist q p := by
  simp only [l1PairDist_apply, abs_sub_comm]

/-- Nonnegativity of `l1PairDist`. -/
theorem l1PairDist_nonneg (p q : ℝ × ℝ) : 0 ≤ l1PairDist p q := by
  rw [l1PairDist_apply]; positivity

/-- Comparison `dist p q ≤ l1PairDist p q` between the product `ℓ^∞` metric and `l1PairDist`. -/
theorem dist_le_l1PairDist (p q : ℝ × ℝ) : dist p q ≤ l1PairDist p q := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, l1PairDist_apply]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- Equivalence upper bound `l1PairDist p q ≤ 2 * dist p q` on `ℝ × ℝ`. -/
theorem l1PairDist_le_two_mul_dist (p q : ℝ × ℝ) : l1PairDist p q ≤ 2 * dist p q := by
  have h1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  rw [l1PairDist_apply]; linarith

/-- Divergence-form Fokker–Planck flux
`(σCoeff / 2) * ∂_x (x ^ (2 * p) * f x) + (driftLin * x - driftConst) * f x`. -/
noncomputable def fpFlux (σCoeff p driftLin driftConst : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (σCoeff / 2) * deriv (fun u ↦ u ^ (2 * p) * f u) x + (driftLin * x - driftConst) * f x
theorem fpFlux_def : fpFlux = fun σCoeff p driftLin driftConst f x ↦
    (σCoeff / 2) * deriv (fun u ↦ u ^ (2 * p) * f u) x +
      (driftLin * x - driftConst) * f x := by rfl
@[simp, grind =] theorem fpFlux_apply (σCoeff p driftLin driftConst : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    fpFlux σCoeff p driftLin driftConst f x = (σCoeff / 2) * deriv (fun u ↦ u ^ (2 * p) * f u) x +
      (driftLin * x - driftConst) * f x := by rfl

/-- Benchmark prey growth rate `α = 1`. -/
def table1Alpha : ℝ := 1
@[simp, grind =] theorem table1Alpha_eq : table1Alpha = 1 := by rfl
/-- Benchmark prey predation rate `β = 1 / 2`. -/
noncomputable def table1Beta : ℝ := 1 / 2
@[simp, grind =] theorem table1Beta_eq : table1Beta = 1 / 2 := by rfl
/-- Benchmark prey threshold size `μ = 10`. -/
def table1Mu : ℝ := 10
@[simp, grind =] theorem table1Mu_eq : table1Mu = 10 := by rfl
/-- Benchmark predator growth rate `γ = 3 / 20`. -/
noncomputable def table1Gamma : ℝ := 3 / 20
@[simp, grind =] theorem table1Gamma_eq : table1Gamma = 3 / 20 := by rfl
/-- Benchmark predator birth rate `ν = 1`. -/
def table1Nu : ℝ := 1
@[simp, grind =] theorem table1Nu_eq : table1Nu = 1 := by rfl
/-- Benchmark predator net death rate `δ = 1 / 2`. -/
noncomputable def table1Delta : ℝ := 1 / 2
@[simp, grind =] theorem table1Delta_eq : table1Delta = 1 / 2 := by rfl
/-- Benchmark prey diffusion constant `σ₁ = 1 / 1000`. -/
noncomputable def table1Sigma1 : ℝ := 1 / 1000
@[simp, grind =] theorem table1Sigma1_eq : table1Sigma1 = 1 / 1000 := by rfl
/-- Benchmark predator diffusion constant `σ₂ = 1 / 1000`. -/
noncomputable def table1Sigma2 : ℝ := 1 / 1000
@[simp, grind =] theorem table1Sigma2_eq : table1Sigma2 = 1 / 1000 := by rfl
/-- Benchmark prey environmental redistribution parameter `χ = 0`. -/
def table1Chi : ℝ := 0
@[simp, grind =] theorem table1Chi_eq : table1Chi = 0 := by rfl
/-- Benchmark predator environmental redistribution parameter `θ = 0`. -/
def table1Theta : ℝ := 0
@[simp, grind =] theorem table1Theta_eq : table1Theta = 0 := by rfl
/-- Benchmark prey carrying capacity `K = 10` for the logistic system. -/
def table1K : ℝ := 10
@[simp, grind =] theorem table1K_eq : table1K = 10 := by rfl

/-- Compatibility identity `table1Delta = table1Gamma * table1Mu - table1Nu` for the benchmark
parameter set. -/
theorem table1Delta_eq_relation : table1Delta = table1Gamma * table1Mu - table1Nu := by norm_num

end Papers.arxiv_2502_04160

end
