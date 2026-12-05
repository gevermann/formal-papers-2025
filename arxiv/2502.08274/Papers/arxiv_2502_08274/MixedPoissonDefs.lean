module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kuba,
   "A note on mixed Poisson distributions", arXiv:2502.08274 (v1),
   https://arxiv.org/abs/2502.08274v1. Original paper copyright (c) 2025 Markus Kuba, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Central
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasCondDistrib
public import TauCeti.Probability.Distributions.Poisson.Measurability
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Mixed Poisson Distributions, Conditional Couplings, and Raw-Moment Identities

This module defines the real-rate mixed Poisson Markov kernel and marginal distribution
$\mathrm{MPo}(\rho X)$, characterizes its probability mass function in both expectation and
Lebesgue–Stieltjes CDF form, and establishes tower/conditional-expectation, falling-factorial,
and Stirling raw-moment identities.

## Main declarations

- `Papers.arxiv_2502_08274.poissonRateKernel`,
  `Papers.arxiv_2502_08274.poissonRateKernel_def`,
  `Papers.arxiv_2502_08274.poissonRateKernel_apply`,
  `Papers.arxiv_2502_08274.poissonRateKernel_zero`.
- `Papers.arxiv_2502_08274.mixedPoissonRealLaw`,
  `Papers.arxiv_2502_08274.mixedPoissonRealLaw_def`,
  `Papers.arxiv_2502_08274.mixedPoissonRealLaw_eq_bind`,
  `Papers.arxiv_2502_08274.mixedPoissonRealLaw_zero_left`,
  `Papers.arxiv_2502_08274.mixedPoissonRealLaw_dirac`,
  `Papers.arxiv_2502_08274.mixedPoissonRealLaw_dirac_one`,
  `Papers.arxiv_2502_08274.mixedPoissonRealLaw_real_singleton`,
  `Papers.arxiv_2502_08274.mixedPoissonRealLaw_real_singleton_of_ae_nonneg`,
  `Papers.arxiv_2502_08274.mixedPoissonRealLaw_real_singleton_eq_setIntegral_cdf`,
  `Papers.arxiv_2502_08274.hasLaw_mixedPoissonRealLaw_iff_probReal_eq`,
  `Papers.arxiv_2502_08274.hasLaw_mixedPoissonRealLaw_iff_probReal_eq_setIntegral_cdf`.
- `Papers.arxiv_2502_08274.hasLaw_mixedPoissonRealLaw_of_hasCondDistrib`,
  `Papers.arxiv_2502_08274.integrable_poissonRateKernel_iff_of_hasCondDistrib`,
  `Papers.arxiv_2502_08274.integral_poissonRateKernel_map_of_hasCondDistrib`,
  `Papers.arxiv_2502_08274.integral_poissonRateKernel_of_hasCondDistrib`,
  `Papers.arxiv_2502_08274.condExp_ae_eq_integral_of_hasCondDistrib`,
  `Papers.arxiv_2502_08274.condExp_natCast_of_hasCondDistrib_poissonRateKernel`.
- `Papers.arxiv_2502_08274.integrable_pow_le_of_integrable_pow`,
  `Papers.arxiv_2502_08274.integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw`,
  `Papers.arxiv_2502_08274.factorialMoment_natCast_of_hasLaw_mixedPoissonRealLaw`,
  `Papers.arxiv_2502_08274.integral_pow_natCast_of_hasLaw_mixedPoissonRealLaw`.

## Source correspondence

Source file: `MomSeqLimit.tex` (`arXiv:2502.08274v1`).

- Section 1, Definition 1 (lines 136–145): `poissonRateKernel`, `mixedPoissonRealLaw`,
  `mixedPoissonRealLaw_real_singleton`, `mixedPoissonRealLaw_real_singleton_of_ae_nonneg`,
  `mixedPoissonRealLaw_real_singleton_eq_setIntegral_cdf`,
  `hasLaw_mixedPoissonRealLaw_iff_probReal_eq`,
  `hasLaw_mixedPoissonRealLaw_iff_probReal_eq_setIntegral_cdf`.
- Section 1, degenerate $X = 1$ reduction, conditional Poisson law
  $Y \mid \{X = x\} \sim \mathrm{Po}(\rho x)$, and factorial / Stirling raw-moment formulas
  (lines 146–151): `mixedPoissonRealLaw_dirac_one`, `hasLaw_mixedPoissonRealLaw_of_hasCondDistrib`,
  `factorialMoment_natCast_of_hasLaw_mixedPoissonRealLaw`,
  `integral_pow_natCast_of_hasLaw_mixedPoissonRealLaw`.
- Section 2, conditional expectation tower representation (lines 267–271, 289):
  `condExp_ae_eq_integral_of_hasCondDistrib`, `condExp_natCast_of_hasCondDistrib_poissonRateKernel`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Nat ProbabilityTheory

namespace Papers.arxiv_2502_08274

/-! ### Poisson scale Markov kernel and marginal mixed Poisson law -/

/-- Markov kernel on `ℝ → ℕ` mapping each real outcome `x` to the Poisson distribution
`poissonMeasure (ρ * Real.toNNReal x)` with scale parameter `ρ : ℝ≥0`. -/
def poissonRateKernel (ρ : ℝ≥0) : Kernel ℝ ℕ where
  toFun x := poissonMeasure (ρ * Real.toNNReal x)
  measurable' := TauCeti.Probability.measurable_poissonMeasure.comp (by fun_prop)

/-- Unfolding identity for `Papers.arxiv_2502_08274.poissonRateKernel`. -/
theorem poissonRateKernel_def (ρ : ℝ≥0) :
    poissonRateKernel ρ =
      ⟨fun x ↦ poissonMeasure (ρ * Real.toNNReal x),
        TauCeti.Probability.measurable_poissonMeasure.comp (by fun_prop)⟩ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2502_08274.poissonRateKernel` at `x : ℝ`. -/
@[simp, grind =]
theorem poissonRateKernel_apply (ρ : ℝ≥0) (x : ℝ) :
    poissonRateKernel ρ x = poissonMeasure (ρ * Real.toNNReal x) := by
  rfl

/-- `Papers.arxiv_2502_08274.poissonRateKernel ρ` is a Markov kernel for every `ρ : ℝ≥0`. -/
instance instIsMarkovKernelPoissonRateKernel (ρ : ℝ≥0) :
    IsMarkovKernel (poissonRateKernel ρ) where
  isProbabilityMeasure x := by rw [poissonRateKernel_apply]; infer_instance

/-- At scale parameter `0`, `Papers.arxiv_2502_08274.poissonRateKernel 0` is the constant
Dirac-zero kernel `Kernel.const ℝ (Measure.dirac 0)`. -/
@[simp]
theorem poissonRateKernel_zero :
    poissonRateKernel 0 = Kernel.const ℝ (Measure.dirac 0) := by
  ext x s hs
  simp [TauCeti.Probability.poissonMeasure_zero]

/-- Marginal mixed Poisson distribution on `ℕ` with scale parameter `ρ : ℝ≥0` and real mixing
measure `μX : Measure ℝ`, defined by pushing `μX` forward along `x ↦ ρ * Real.toNNReal x` into
`TauCeti.Probability.mixedPoissonMeasure`. -/
def mixedPoissonRealLaw (ρ : ℝ≥0) (μX : Measure ℝ) : Measure ℕ :=
  TauCeti.Probability.mixedPoissonMeasure (μX.map fun x : ℝ ↦ ρ * Real.toNNReal x)

/-- Unfolding identity for `Papers.arxiv_2502_08274.mixedPoissonRealLaw`. -/
theorem mixedPoissonRealLaw_def (ρ : ℝ≥0) (μX : Measure ℝ) :
    mixedPoissonRealLaw ρ μX =
      TauCeti.Probability.mixedPoissonMeasure (μX.map fun x : ℝ ↦ ρ * Real.toNNReal x) := by
  rfl

/-- `Papers.arxiv_2502_08274.mixedPoissonRealLaw ρ μX` equals the Giry bind
`μX.bind (poissonRateKernel ρ)`. -/
theorem mixedPoissonRealLaw_eq_bind (ρ : ℝ≥0) (μX : Measure ℝ) :
    mixedPoissonRealLaw ρ μX = μX.bind (poissonRateKernel ρ) := by
  rw [mixedPoissonRealLaw_def, TauCeti.Probability.mixedPoissonMeasure_def,
    Measure.bind_map (by fun_prop) TauCeti.Probability.measurable_poissonMeasure.aemeasurable]
  rfl

/-- `Papers.arxiv_2502_08274.mixedPoissonRealLaw ρ μX` is a finite measure whenever `μX` is
finite. -/
instance instIsFiniteMeasureMixedPoissonRealLaw (ρ : ℝ≥0) (μX : Measure ℝ)
    [IsFiniteMeasure μX] : IsFiniteMeasure (mixedPoissonRealLaw ρ μX) := by
  rw [mixedPoissonRealLaw_eq_bind]
  infer_instance

/-- `Papers.arxiv_2502_08274.mixedPoissonRealLaw ρ μX` is a probability measure whenever `μX` is
a probability measure. -/
instance instIsProbabilityMeasureMixedPoissonRealLaw (ρ : ℝ≥0) (μX : Measure ℝ)
    [IsProbabilityMeasure μX] : IsProbabilityMeasure (mixedPoissonRealLaw ρ μX) := by
  rw [mixedPoissonRealLaw_eq_bind]
  infer_instance

/-- For any probability mixing measure `μX`, `mixedPoissonRealLaw 0 μX` is the point mass at `0`. -/
@[simp]
theorem mixedPoissonRealLaw_zero_left (μX : Measure ℝ) [IsProbabilityMeasure μX] :
    mixedPoissonRealLaw 0 μX = Measure.dirac 0 := by
  rw [mixedPoissonRealLaw_eq_bind, poissonRateKernel_zero]
  simp

/-- Mixing against a Dirac mass `Measure.dirac x` yields `poissonMeasure (ρ * Real.toNNReal x)`. -/
theorem mixedPoissonRealLaw_dirac (ρ : ℝ≥0) (x : ℝ) :
    mixedPoissonRealLaw ρ (Measure.dirac x) = poissonMeasure (ρ * Real.toNNReal x) := by
  rw [mixedPoissonRealLaw_def,
    Measure.map_dirac' (f := fun y : ℝ ↦ ρ * Real.toNNReal y) (by fun_prop),
    TauCeti.Probability.mixedPoissonMeasure_dirac]

/-- Degenerate constant mixing at `1` reduces `mixedPoissonRealLaw ρ (Measure.dirac 1)` to the
ordinary Poisson law `poissonMeasure ρ`. -/
@[simp]
theorem mixedPoissonRealLaw_dirac_one (ρ : ℝ≥0) :
    mixedPoissonRealLaw ρ (Measure.dirac 1) = poissonMeasure ρ := by
  simp [mixedPoissonRealLaw_dirac]

/-! ### Probability mass function and Stieltjes CDF characterization -/

/-- Under any finite measure `P`, if `X` is `P`-a.e. measurable and nonnegative and `0 < ρ`, then
`ω ↦ X ω ^ ℓ * exp (-ρ * X ω)` is bounded and `P`-integrable for every `ℓ : ℕ`. -/
theorem integrable_pow_mul_exp_neg_mul_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_nn : 0 ≤ᵐ[P] X) {ρ : ℝ} (hρ : 0 < ρ) (ℓ : ℕ) :
    Integrable (fun ω ↦ X ω ^ ℓ * Real.exp (-ρ * X ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ X ω ^ ℓ * Real.exp (-ρ * X ω)) P :=
    (hX.pow_const ℓ).mul ((hX.const_mul (-ρ)).exp) |>.aestronglyMeasurable
  refine (integrable_const ((ℓ ! : ℝ) / ρ ^ ℓ)).mono' hmeas ?_
  filter_upwards [hX_nn] with ω hω
  have hnonneg : 0 ≤ X ω ^ ℓ * Real.exp (-ρ * X ω) :=
    mul_nonneg (pow_nonneg hω ℓ) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg hnonneg]
  have hpow_le : (ρ * X ω) ^ ℓ / (ℓ ! : ℝ) ≤ Real.exp (ρ * X ω) :=
    Real.pow_div_factorial_le_exp (ρ * X ω) (mul_nonneg hρ.le hω) ℓ
  have hmul : (ρ * X ω) ^ ℓ * Real.exp (-ρ * X ω) ≤ (ℓ ! : ℝ) := by
    have hexp : Real.exp (ρ * X ω) * Real.exp (-ρ * X ω) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have hfac_pos : (0 : ℝ) < (ℓ ! : ℝ) := by positivity
    rw [div_le_iff₀ hfac_pos] at hpow_le
    calc (ρ * X ω) ^ ℓ * Real.exp (-ρ * X ω)
      _ ≤ (Real.exp (ρ * X ω) * (ℓ ! : ℝ)) * Real.exp (-ρ * X ω) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
      _ = (Real.exp (ρ * X ω) * Real.exp (-ρ * X ω)) * (ℓ ! : ℝ) := by ring
      _ = (ℓ ! : ℝ) := by rw [hexp, one_mul]
  have hρ_pos : 0 < ρ ^ ℓ := pow_pos hρ ℓ
  rw [le_div_iff₀ hρ_pos]
  simpa only [mul_pow, mul_assoc, mul_comm (ρ ^ ℓ)] using hmul

/-- Singleton probability mass of `mixedPoissonRealLaw ρ μX` at `ℓ : ℕ` for an arbitrary measure
`μX : Measure ℝ`. -/
theorem mixedPoissonRealLaw_real_singleton (ρ : ℝ≥0) (μX : Measure ℝ) (ℓ : ℕ) :
    (mixedPoissonRealLaw ρ μX).real {ℓ} =
      (ρ : ℝ) ^ ℓ / (ℓ ! : ℝ) *
        ∫ x : ℝ, (Real.toNNReal x : ℝ) ^ ℓ * Real.exp (-(ρ : ℝ) * (Real.toNNReal x : ℝ)) ∂μX := by
  rw [mixedPoissonRealLaw_def, TauCeti.Probability.mixedPoissonMeasure_real_singleton,
    integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [NNReal.coe_mul]
  rw [mul_pow]
  ring_nf

/-- Singleton probability mass of `mixedPoissonRealLaw ρ.toNNReal μX` at `ℓ : ℕ` when `0 ≤ ρ` and
`μX` is supported on `[0, ∞)` (`0 ≤ᵐ[μX] id`). -/
theorem mixedPoissonRealLaw_real_singleton_of_ae_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) {μX : Measure ℝ}
    (hμX : 0 ≤ᵐ[μX] (id : ℝ → ℝ)) (ℓ : ℕ) :
    (mixedPoissonRealLaw ρ.toNNReal μX).real {ℓ} =
      ρ ^ ℓ / (ℓ ! : ℝ) * ∫ x : ℝ, x ^ ℓ * Real.exp (-ρ * x) ∂μX := by
  rw [mixedPoissonRealLaw_real_singleton, Real.coe_toNNReal ρ hρ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hμX] with x hx
  simp only [id_eq] at hx
  rw [Real.coe_toNNReal x hx]

/-- Representation of the mixed Poisson probability mass at `ℓ : ℕ` both as a Lebesgue–Stieltjes
integral over `[0, ∞)` against `(cdf (P.map X)).measure` and as the expectation
`(ρ ^ ℓ / ℓ!) * ∫ ω, X ω ^ ℓ * exp (-ρ * X ω) ∂P`. -/
theorem mixedPoissonRealLaw_real_singleton_eq_setIntegral_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_nn : 0 ≤ᵐ[P] X) {ρ : ℝ} (hρ : 0 ≤ ρ) (ℓ : ℕ) :
    (mixedPoissonRealLaw ρ.toNNReal (P.map X)).real {ℓ} =
      ρ ^ ℓ / (ℓ ! : ℝ) *
        ∫ x in Set.Ici (0 : ℝ), x ^ ℓ * Real.exp (-ρ * x) ∂(cdf (P.map X)).measure ∧
      ρ ^ ℓ / (ℓ ! : ℝ) *
        ∫ x in Set.Ici (0 : ℝ), x ^ ℓ * Real.exp (-ρ * x) ∂(cdf (P.map X)).measure =
      ρ ^ ℓ / (ℓ ! : ℝ) * ∫ ω, X ω ^ ℓ * Real.exp (-ρ * X ω) ∂P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ, Set.preimage_univ, measure_univ]⟩
  have hmap_nn : 0 ≤ᵐ[P.map X] (id : ℝ → ℝ) :=
    (ae_map_iff hX measurableSet_Ici).mpr hX_nn
  have hrestrict : (P.map X).restrict (Set.Ici (0 : ℝ)) = P.map X :=
    Measure.restrict_eq_self_of_ae_mem hmap_nn
  have h1 : (mixedPoissonRealLaw ρ.toNNReal (P.map X)).real {ℓ} =
      ρ ^ ℓ / (ℓ ! : ℝ) *
        ∫ x in Set.Ici (0 : ℝ), x ^ ℓ * Real.exp (-ρ * x) ∂(cdf (P.map X)).measure := by
    rw [measure_cdf (P.map X), hrestrict,
      mixedPoissonRealLaw_real_singleton_of_ae_nonneg hρ hmap_nn ℓ]
  have h2 : ρ ^ ℓ / (ℓ ! : ℝ) *
        ∫ x in Set.Ici (0 : ℝ), x ^ ℓ * Real.exp (-ρ * x) ∂(cdf (P.map X)).measure =
      ρ ^ ℓ / (ℓ ! : ℝ) * ∫ ω, X ω ^ ℓ * Real.exp (-ρ * X ω) ∂P := by
    rw [measure_cdf (P.map X), hrestrict, integral_map hX (by fun_prop)]
  exact ⟨h1, h2⟩

/-- Characterization of the mixed Poisson law `mixedPoissonRealLaw ρ.toNNReal (P.map X)` by its
probability mass function: for a nonnegative random variable `X` (`0 ≤ᵐ[P] X`), an `ℕ`-valued
random variable `Y`, and scale parameter `0 ≤ ρ`, `Y` has law
`mixedPoissonRealLaw ρ.toNNReal (P.map X)` if and only if
`P.real {ω | Y ω = ℓ} = (ρ ^ ℓ / ℓ!) * ∫ ω, X ω ^ ℓ * exp (-ρ * X ω) ∂P` for every `ℓ : ℕ`. -/
theorem hasLaw_mixedPoissonRealLaw_iff_probReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_nn : 0 ≤ᵐ[P] X) {Y : Ω → ℕ} (hY : AEMeasurable Y P) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasLaw Y (mixedPoissonRealLaw ρ.toNNReal (P.map X)) P ↔
      ∀ ℓ : ℕ, P.real {ω | Y ω = ℓ} =
        ρ ^ ℓ / (ℓ ! : ℝ) * ∫ ω, X ω ^ ℓ * Real.exp (-ρ * X ω) ∂P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY .univ, Set.preimage_univ, measure_univ]⟩
  have hrhs_eq (ℓ : ℕ) : (mixedPoissonRealLaw ρ.toNNReal (P.map X)).real {ℓ} =
      ρ ^ ℓ / (ℓ ! : ℝ) * ∫ ω, X ω ^ ℓ * Real.exp (-ρ * X ω) ∂P := by
    have hcdf := mixedPoissonRealLaw_real_singleton_eq_setIntegral_cdf hX hX_nn hρ ℓ
    exact hcdf.1.trans hcdf.2
  have hlhs_eq (ℓ : ℕ) : (P.map Y).real {ℓ} = P.real {ω | Y ω = ℓ} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton ℓ),
      ← measureReal_def]
    rfl
  refine ⟨fun hLaw ℓ ↦ ?_, fun hpmf ↦ ⟨hY, Measure.ext_of_singleton fun ℓ ↦ ?_⟩⟩
  · rw [← hlhs_eq ℓ, hLaw.map_eq, hrhs_eq ℓ]
  · rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map Y) {ℓ}),
      ← ENNReal.ofReal_toReal (measure_ne_top (mixedPoissonRealLaw ρ.toNNReal (P.map X)) {ℓ})]
    exact congrArg ENNReal.ofReal ((hlhs_eq ℓ).trans ((hpmf ℓ).trans (hrhs_eq ℓ).symm))

/-- Stieltjes-integral form of `hasLaw_mixedPoissonRealLaw_iff_probReal_eq`
expressing the probability mass function via `(cdf (P.map X)).measure` over `[0, ∞)`. -/
theorem hasLaw_mixedPoissonRealLaw_iff_probReal_eq_setIntegral_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hX_nn : 0 ≤ᵐ[P] X) {Y : Ω → ℕ} (hY : AEMeasurable Y P) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasLaw Y (mixedPoissonRealLaw ρ.toNNReal (P.map X)) P ↔
      ∀ ℓ : ℕ, P.real {ω | Y ω = ℓ} =
        ρ ^ ℓ / (ℓ ! : ℝ) *
          ∫ x in Set.Ici (0 : ℝ), x ^ ℓ * Real.exp (-ρ * x) ∂(cdf (P.map X)).measure := by
  rw [hasLaw_mixedPoissonRealLaw_iff_probReal_eq hX hX_nn hY hρ]
  refine forall_congr' fun ℓ ↦ ?_
  rw [(mixedPoissonRealLaw_real_singleton_eq_setIntegral_cdf hX hX_nn hρ ℓ).2]

/-! ### Conditional Poisson coupling, iterated integration, and conditional expectation -/

/-- If the conditional distribution of `Y` given `X` under a finite measure `P` is
`poissonRateKernel ρ`, then the marginal law of `Y` is `mixedPoissonRealLaw ρ (P.map X)`. -/
theorem hasLaw_mixedPoissonRealLaw_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ≥0}
    (h : HasCondDistrib Y X (poissonRateKernel ρ) P) :
    HasLaw Y (mixedPoissonRealLaw ρ (P.map X)) P := by
  have hfin : IsFiniteMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_fst .univ]; exact measure_lt_top P _⟩
  refine ⟨h.aemeasurable_snd, ?_⟩
  rw [← Measure.snd_map_prodMk₀ h.aemeasurable_fst h.aemeasurable_snd, h.map_eq,
    Measure.snd_compProd, mixedPoissonRealLaw_eq_bind]

/-- Integrability criterion for measurable observables `f (X ω, Y ω)` under
`HasCondDistrib Y X (poissonRateKernel ρ) P`. -/
theorem integrable_poissonRateKernel_iff_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ≥0}
    (h : HasCondDistrib Y X (poissonRateKernel ρ) P) {f : ℝ × ℕ → ℝ} (hf_meas : Measurable f) :
    Integrable (fun ω ↦ f (X ω, Y ω)) P ↔
      (∀ᵐ x ∂P.map X, Integrable (fun ℓ ↦ f (x, ℓ)) (poissonMeasure (ρ * Real.toNNReal x))) ∧
        Integrable (fun ω ↦ ∫ ℓ, ‖f (X ω, ℓ)‖ ∂poissonMeasure (ρ * Real.toNNReal (X ω))) P := by
  have hfin : IsFiniteMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_fst .univ]; exact measure_lt_top P _⟩
  have hsm_norm : StronglyMeasurable
      (fun x : ℝ ↦ ∫ ℓ : ℕ, ‖f (x, ℓ)‖ ∂(poissonRateKernel ρ x)) :=
    hf_meas.stronglyMeasurable.norm.integral_kernel_prod_right'
  change Integrable (f ∘ fun ω ↦ (X ω, Y ω)) P ↔ _
  rw [← integrable_map_measure hf_meas.aestronglyMeasurable h.aemeasurable, h.map_eq,
    Measure.integrable_compProd_iff hf_meas.aestronglyMeasurable]
  simp only [poissonRateKernel_apply]
  refine and_congr Iff.rfl ?_
  have hsm_norm' : StronglyMeasurable
      (fun x : ℝ ↦ ∫ ℓ : ℕ, ‖f (x, ℓ)‖ ∂poissonMeasure (ρ * Real.toNNReal x)) := by
    simpa only [poissonRateKernel_apply] using hsm_norm
  exact integrable_map_measure hsm_norm'.aestronglyMeasurable h.aemeasurable_fst

/-- Iterated integral over `P.map X` for an integrable observable `f (X ω, Y ω)` under
`HasCondDistrib Y X (poissonRateKernel ρ) P`. -/
theorem integral_poissonRateKernel_map_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ≥0}
    (h : HasCondDistrib Y X (poissonRateKernel ρ) P) {f : ℝ × ℕ → ℝ} (hf_meas : Measurable f)
    (hf : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    ∫ ω, f (X ω, Y ω) ∂P =
      ∫ x, (∫ ℓ, f (x, ℓ) ∂poissonMeasure (ρ * Real.toNNReal x)) ∂(P.map X) := by
  have hfin : IsFiniteMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_fst .univ]; exact measure_lt_top P _⟩
  have hf_comp : Integrable f ((P.map X) ⊗ₘ poissonRateKernel ρ) := by
    rw [← h.map_eq]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable h.aemeasurable).mpr hf
  calc ∫ ω, f (X ω, Y ω) ∂P
    _ = ∫ z, f z ∂(P.map fun ω ↦ (X ω, Y ω)) :=
        (integral_map h.aemeasurable hf_meas.aestronglyMeasurable).symm
    _ = ∫ z, f z ∂((P.map X) ⊗ₘ poissonRateKernel ρ) := by rw [h.map_eq]
    _ = ∫ x, (∫ ℓ, f (x, ℓ) ∂poissonRateKernel ρ x) ∂(P.map X) := Measure.integral_compProd hf_comp
    _ = ∫ x, (∫ ℓ, f (x, ℓ) ∂poissonMeasure (ρ * Real.toNNReal x)) ∂(P.map X) := by
        simp only [poissonRateKernel_apply]

/-- Sample-space iterated integral for an integrable observable `f (X ω, Y ω)` under
`HasCondDistrib Y X (poissonRateKernel ρ) P`. -/
theorem integral_poissonRateKernel_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ≥0}
    (h : HasCondDistrib Y X (poissonRateKernel ρ) P) {f : ℝ × ℕ → ℝ} (hf_meas : Measurable f)
    (hf : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    ∫ ω, f (X ω, Y ω) ∂P =
      ∫ ω, (∫ ℓ, f (X ω, ℓ) ∂poissonMeasure (ρ * Real.toNNReal (X ω))) ∂P := by
  have hsm : StronglyMeasurable (fun x : ℝ ↦ ∫ ℓ : ℕ, f (x, ℓ) ∂(poissonRateKernel ρ x)) :=
    hf_meas.stronglyMeasurable.integral_kernel_prod_right'
  rw [integral_poissonRateKernel_map_of_hasCondDistrib h hf_meas hf]
  simpa only [poissonRateKernel_apply] using
    integral_map h.aemeasurable_fst hsm.aestronglyMeasurable

/-- Conditional-expectation tower representation under `HasCondDistrib Y X κ P` on an arbitrary
finite measure space (requiring no Borel assumptions on `Ω`): for measurable `X` and strongly
measurable `f` with `ω ↦ f (X ω, Y ω)` integrable, the conditional expectation given the
σ-algebra generated by `X` equals `ω ↦ ∫ y, f (X ω, y) ∂(κ (X ω))` almost everywhere. -/
theorem condExp_ae_eq_integral_of_hasCondDistrib {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω]
    [m𝓧 : MeasurableSpace 𝓧] [MeasurableSpace 𝓨] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {κ : Kernel 𝓧 𝓨} [IsMarkovKernel κ]
    (hX : Measurable X) (h : HasCondDistrib Y X κ P)
    {f : 𝓧 × 𝓨 → ℝ} (hf_meas : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    P[fun ω ↦ f (X ω, Y ω) | m𝓧.comap X] =ᵐ[P] fun ω ↦ ∫ y, f (X ω, y) ∂(κ (X ω)) := by
  have hfin_map : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have hf_comp : Integrable f ((P.map X) ⊗ₘ κ) := by
    rw [← h.map_eq]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable h.aemeasurable).mpr hf_int
  let G : 𝓧 → ℝ := fun x ↦ ∫ y, f (x, y) ∂(κ x)
  have hG_sm : StronglyMeasurable G := hf_meas.integral_kernel_prod_right'
  have hG_int_map : Integrable G (P.map X) := by
    have hf_cp : Integrable f ((Kernel.const Unit (P.map X) ⊗ₖ Kernel.prodMkLeft Unit κ) ()) :=
      hf_comp
    simpa [G, Measure.compProd] using hf_cp.integral_compProd
  have hG_int : Integrable (fun ω ↦ G (X ω)) P :=
    (integrable_map_measure hG_sm.aestronglyMeasurable hX.aemeasurable).mp hG_int_map
  refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hf_int
    (fun s _ _ ↦ hG_int.integrableOn) (fun s hs _ ↦ ?_) ?_).symm
  · rcases hs with ⟨t, ht, rfl⟩
    calc ∫ ω in X ⁻¹' t, G (X ω) ∂P
      _ = ∫ x in t, G x ∂(P.map X) :=
          (setIntegral_map ht hG_sm.aestronglyMeasurable hX.aemeasurable).symm
      _ = ∫ x in t, (∫ y in Set.univ, f (x, y) ∂(κ x)) ∂(P.map X) := by
          simp only [G, Measure.restrict_univ]
      _ = ∫ z in t ×ˢ Set.univ, f z ∂((P.map X) ⊗ₘ κ) :=
          (Measure.setIntegral_compProd ht MeasurableSet.univ hf_comp.integrableOn).symm
      _ = ∫ z in t ×ˢ Set.univ, f z ∂(P.map fun ω ↦ (X ω, Y ω)) := by rw [← h.map_eq]
      _ = ∫ ω in (fun ω ↦ (X ω, Y ω)) ⁻¹' (t ×ˢ Set.univ), f (X ω, Y ω) ∂P :=
          setIntegral_map (ht.prod MeasurableSet.univ) hf_meas.aestronglyMeasurable h.aemeasurable
      _ = ∫ ω in X ⁻¹' t, f (X ω, Y ω) ∂P := by
          have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (t ×ˢ Set.univ) = X ⁻¹' t := by
            ext ω; simp
          rw [hpre]
  · exact (hG_sm.comp_measurable (comap_measurable X)).aestronglyMeasurable

/-! ### Factorial and Stirling raw-moment identities -/

/-- Downward integrability of polynomial moments on a finite measure space: if `X ^ s ∈ L¹(P)`
and `j ≤ s`, then `X ^ j ∈ L¹(P)`. -/
theorem integrable_pow_le_of_integrable_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {s j : ℕ}
    (hXs : Integrable (fun ω ↦ X ω ^ s) P) (hjs : j ≤ s) :
    Integrable (fun ω ↦ X ω ^ j) P := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simpa only [pow_zero] using integrable_const (1 : ℝ)
  · refine ((integrable_const (1 : ℝ)).add hXs.norm).mono' (hX.aestronglyMeasurable.pow j)
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
    rcases le_total |X ω| 1 with hle1 | hge1
    · have hj_le : |X ω| ^ j ≤ 1 := (pow_le_pow_left₀ (abs_nonneg _) hle1 j).trans_eq (one_pow j)
      linarith [pow_nonneg (abs_nonneg (X ω)) s]
    · have hj_le : |X ω| ^ j ≤ |X ω| ^ s := pow_le_pow_right₀ hge1 hjs
      linarith

/-- If `Y` has law `mixedPoissonRealLaw ρ (P.map X)` on a finite measure space and `X ^ s` is
`P`-integrable, then both `(Y : ℝ) ^ s` and `(descPochhammer ℝ s).eval (Y : ℝ)` are
`P`-integrable. -/
theorem integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ≥0}
    (hY : HasLaw Y (mixedPoissonRealLaw ρ (P.map X)) P) (hX : AEMeasurable X P) {s : ℕ}
    (hXs : Integrable (fun ω ↦ X ω ^ s) P) :
    Integrable (fun ω ↦ (Y ω : ℝ) ^ s) P ∧
      Integrable (fun ω ↦ (descPochhammer ℝ s).eval (Y ω : ℝ)) P := by
  have hdesc_all : ∀ j ≤ s, Integrable (fun ω ↦ (descPochhammer ℝ j).eval (Y ω : ℝ)) P := by
    intro j hj
    have hXj : Integrable (fun ω ↦ X ω ^ j) P := integrable_pow_le_of_integrable_pow hX hXs hj
    have hrate_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) ^ j)
        ((P.map X).map fun x : ℝ ↦ ρ * Real.toNNReal x) := by
      rw [integrable_map_measure (by fun_prop) (by fun_prop),
        integrable_map_measure (by fun_prop) hX]
      refine (hXj.norm.const_mul ((ρ : ℝ) ^ j)).mono'
        (((NNReal.continuous_coe.measurable.comp_aemeasurable
          ((measurable_const.mul measurable_real_toNNReal).comp_aemeasurable hX)).pow_const j)
            |>.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      simp only [Function.comp_apply, NNReal.coe_mul, mul_pow]
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (NNReal.coe_nonneg _) j)),
        Real.norm_eq_abs, abs_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (NNReal.coe_nonneg _) ?_ j) (by positivity)
      rw [Real.coe_toNNReal']
      exact max_le (le_abs_self (X ω)) (abs_nonneg (X ω))
    have hmp_int : Integrable (fun k : ℕ ↦ (k.descFactorial j : ℝ))
        (mixedPoissonRealLaw ρ (P.map X)) :=
      (TauCeti.Probability.integrable_descFactorial_mixedPoissonMeasure_iff j).mpr hrate_int
    rw [← hY.map_eq, integrable_map_measure AEStronglyMeasurable.of_discrete hY.aemeasurable]
      at hmp_int
    simpa only [Function.comp_def, descPochhammer_eval_eq_descFactorial] using hmp_int
  refine ⟨?_, hdesc_all s le_rfl⟩
  have hexp : (fun ω ↦ (Y ω : ℝ) ^ s) =
      fun ω ↦ ∑ j ∈ Finset.range (s + 1),
        (Nat.stirlingSecond s j : ℝ) * (descPochhammer ℝ j).eval (Y ω : ℝ) := by
    ext ω
    exact TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval s (Y ω : ℝ)
  rw [hexp]
  exact integrable_finsetSum (Finset.range (s + 1)) fun j hj ↦
    (hdesc_all j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _

/-- Conditional expectation identity `P[(Y : ℝ) | σ(X)] =ᵐ[P] ρ * X` under
`HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P`, `0 ≤ ρ`, `0 ≤ᵐ[P] X`, and `X ∈ L¹(P)`. -/
theorem condExp_natCast_of_hasCondDistrib_poissonRateKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (hX : Measurable X) (hX_nn : 0 ≤ᵐ[P] X) (hX_int : Integrable X P) (hρ : 0 ≤ ρ)
    (h : HasCondDistrib Y X (poissonRateKernel ρ.toNNReal) P) :
    P[fun ω ↦ (Y ω : ℝ) | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω ↦ ρ * X ω := by
  have hY_int : Integrable (fun ω ↦ (Y ω : ℝ)) P := by
    simpa only [pow_one] using
      (integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw
        (hasLaw_mixedPoissonRealLaw_of_hasCondDistrib h)
        hX.aemeasurable (s := 1) (by simpa only [pow_one] using hX_int)).1
  have hcond := condExp_ae_eq_integral_of_hasCondDistrib hX h (f := fun p : ℝ × ℕ ↦ (p.2 : ℝ))
    (by fun_prop) hY_int
  refine hcond.trans ?_
  filter_upwards [hX_nn] with ω hω
  rw [poissonRateKernel_apply, TauCeti.Probability.integral_natCast_poissonMeasure,
    NNReal.coe_mul, Real.coe_toNNReal ρ hρ, Real.coe_toNNReal (X ω) hω]

/-- Falling-factorial moment identity for mixed Poisson distributions: if `Y` has law
`mixedPoissonRealLaw ρ.toNNReal (P.map X)` with `0 ≤ ρ` and `0 ≤ᵐ[P] X`, then
`factorialMoment (fun ω ↦ (Y ω : ℝ)) s P = ρ ^ s * ∫ ω, X ω ^ s ∂P` for every `s : ℕ`. -/
theorem factorialMoment_natCast_of_hasLaw_mixedPoissonRealLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (hY : HasLaw Y (mixedPoissonRealLaw ρ.toNNReal (P.map X)) P) (hX : AEMeasurable X P)
    (hρ : 0 ≤ ρ) (hX_nn : 0 ≤ᵐ[P] X) (s : ℕ) :
    factorialMoment (fun ω ↦ (Y ω : ℝ)) s P = ρ ^ s * ∫ ω, X ω ^ s ∂P := by
  rw [factorialMoment_natCast,
    ← integral_map hY.aemeasurable (f := fun k : ℕ ↦ (k.descFactorial s : ℝ))
      AEStronglyMeasurable.of_discrete, hY.map_eq,
    mixedPoissonRealLaw_def, TauCeti.Probability.integral_descFactorial_mixedPoissonMeasure,
    integral_map (by fun_prop) (by fun_prop), integral_map hX (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hX_nn] with ω hω
  simp only [NNReal.coe_mul, Real.coe_toNNReal ρ hρ, Real.coe_toNNReal (X ω) hω, mul_pow]

/-- Stirling raw-moment identity for mixed Poisson distributions: on a finite measure space, if
`Y` has law `mixedPoissonRealLaw ρ.toNNReal (P.map X)` with `0 ≤ ρ`, `0 ≤ᵐ[P] X`, and
`X ^ s ∈ L¹(P)`, then `∫ ω, (Y ω : ℝ) ^ s ∂P = ∑ j ∈ range (s + 1), S(s, j) * ρ ^ j * ∫ X ^ j`. -/
theorem integral_pow_natCast_of_hasLaw_mixedPoissonRealLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {Y : Ω → ℕ} {ρ : ℝ}
    (hY : HasLaw Y (mixedPoissonRealLaw ρ.toNNReal (P.map X)) P) (hX : AEMeasurable X P)
    (hρ : 0 ≤ ρ) (hX_nn : 0 ≤ᵐ[P] X) {s : ℕ} (hXs : Integrable (fun ω ↦ X ω ^ s) P) :
    ∫ ω, (Y ω : ℝ) ^ s ∂P =
      ∑ j ∈ Finset.range (s + 1), (Nat.stirlingSecond s j : ℝ) * ρ ^ j * ∫ ω, X ω ^ j ∂P := by
  have hYpow : ∀ j ≤ s, Integrable (fun ω ↦ (Y ω : ℝ) ^ j) P := fun j hj ↦
    (integrable_pow_natCast_of_hasLaw_mixedPoissonRealLaw hY hX
      (integrable_pow_le_of_integrable_pow hX hXs hj)).1
  have hm := moment_eq_sum_stirlingSecond_factorialMoment (X := fun ω ↦ (Y ω : ℝ)) (μ := P) hYpow
  rw [moment_def] at hm
  simp only [Pi.pow_apply] at hm
  rw [hm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [factorialMoment_natCast_of_hasLaw_mixedPoissonRealLaw hY hX hρ hX_nn j, mul_assoc]

end Papers.arxiv_2502_08274
