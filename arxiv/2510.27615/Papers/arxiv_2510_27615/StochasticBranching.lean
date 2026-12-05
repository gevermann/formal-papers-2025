module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyao Lyu, Huan Lei, "A stochastic
   branching particle method for solving non-conservative reaction-diffusion equations",
   arXiv:2510.27615 (v3), https://arxiv.org/abs/2510.27615. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Stochastic Branching Particle Method: Advection-Diffusion and Birth-Death Steps

This module formalizes the particle-level measure representations and stochastic update rules for
non-conservative advection-diffusion-reaction equations from Lyu and Lei (`arXiv:2510.27615v3`),
proved under standard Lean axioms.

Because reaction terms alter total mass over time, particle configurations of initial population
scale `N` induce finite scaled empirical measures `N⁻¹ • ∑ i, δ_{X_i}` rather than probability
measures. Over each splitting step `τ ≥ 0`:
1. The advection-diffusion substep propagates particle positions in `EuclideanSpace ℝ (Fin d)` via
   the Euler-Maruyama scheme with Kolmogorov diffusion matching `(1 / 2) * σ ^ 2 = D`.
2. The reaction birth-death substep updates each particle independently according to its local
   reaction rate `c(X_i)`: for `c(X_i) ≥ 0`, the parent is kept together with
   `Poisson(exp(c(X_i) * τ) - 1)` duplicates; for `c(X_i) < 0`, the particle survives with
   Bernoulli probability `exp(c(X_i) * τ)` and is removed otherwise.

## Main declarations

* `Papers.«arxiv-2510.27615».empiricalMeasure` and
  `Papers.«arxiv-2510.27615».listEmpiricalMeasure`: scaled empirical finite measures
  `N⁻¹ • ∑ i, δ_{X_i}` over any measurable space, together with finiteness, total mass, and
  `measurePairing` evaluation identities.
* `Papers.«arxiv-2510.27615».eulerMaruyamaPoint`, `Papers.«arxiv-2510.27615».sdePropagate`,
  `Papers.«arxiv-2510.27615».sdePropagateList`, and
  `Papers.«arxiv-2510.27615».kolmogorovDiffusionSigma`: Euler-Maruyama particle propagation,
  Kolmogorov forward parameter matching, and exact one-step mean and covariance identities
  instantiated on `ProbabilityTheory.stdGaussian`.
* `Papers.«arxiv-2510.27615».branchOffspringLaw`: single-particle birth-death offspring
  distribution on `ℕ`, together with `IsProbabilityMeasure`, zero-rate consistency
  `branchOffspringLaw 0 τ hτ = Measure.dirac 1`, exact expectation `exp(c * τ)`, and exact
  variance `|exp(c * τ) - 1| * exp(min c 0 * τ)`.
* `Papers.«arxiv-2510.27615».postBranchEmpiricalMeasure` and
  `Papers.«arxiv-2510.27615».birthDeathList`: post-branching finite measure and explicit
  post-branching particle list constructor satisfying
  `listEmpiricalMeasure N (birthDeathList S mult) = postBranchEmpiricalMeasure N S.get mult`.
* `Papers.«arxiv-2510.27615».prop_stochastic_branch_hasLaw`,
  `Papers.«arxiv-2510.27615».prop_stochastic_branch_real_c2b`,
  `Papers.«arxiv-2510.27615».prop_stochastic_branch_product`, and
  `Papers.«arxiv-2510.27615».variance_postBranchEmpiricalMeasure_le`: unbiased expectation of the
  post-branching empirical measure against test functions and the `O(1 / N)` Monte Carlo variance
  bound on the canonical product probability space.

## Source correspondence

* Section 2, Eq. (3): `empiricalMeasure`, `listEmpiricalMeasure`, `measurePairing`.
* Section 2.3, Eqs. (12)-(15) and Algorithm 1 (`alg:sde`): `kolmogorovDiffusionSigma`,
  `kolmogorovDrift`, `eulerMaruyamaPoint`, `sdePropagate`, `sdePropagateList`,
  `integral_eulerMaruyamaPoint_stdGaussian`, `secondMoment_eulerMaruyamaPoint_stdGaussian`.
* Section 2.4, Proposition 1 (`prop:stochastic_branch`), and Algorithm 2 (`alg:birthdeath`):
  `branchOffspringLaw`, `integral_branchOffspringLaw`, `variance_branchOffspringLaw`,
  `postBranchEmpiricalMeasure`, `birthDeathList`, `prop_stochastic_branch_hasLaw`,
  `prop_stochastic_branch_real_c2b`, `prop_stochastic_branch_product`.
* Section 2.4 (unbiased expectation and `O(1 / N)` Monte Carlo variance):
  `variance_postBranchEmpiricalMeasure_product`, `variance_postBranchEmpiricalMeasure_le`, and
  3-particle mixed-sign rate witness `threeParticle_expectation_pos` /
  `threeParticle_variance_pos_and_bounded`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2510_27615

/-! ### Scaled empirical finite measures and duality pairings -/

section EmpiricalMeasure

variable {E : Type*} [MeasurableSpace E]

/-- Scaled empirical finite measure `(N : ℝ)⁻¹ • ∑ i, δ_{X i}` associated with an indexed family
of particles `X : ι → E` and initial population normalization `N`. -/
noncomputable def empiricalMeasure (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E) : Measure E :=
  ENNReal.ofReal (N : ℝ)⁻¹ • ∑ i : ι, Measure.dirac (X i)

/-- Definitional unfolding of `empiricalMeasure`. -/
theorem empiricalMeasure_def (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E) :
    empiricalMeasure N X = ENNReal.ofReal (N : ℝ)⁻¹ • ∑ i : ι, Measure.dirac (X i) := by rfl

/-- Scaled empirical finite measure `(N : ℝ)⁻¹ • ∑_{x ∈ S} δ_x` associated with a list of
particles `S : List E` and initial population normalization `N`. -/
noncomputable def listEmpiricalMeasure (N : ℕ) (S : List E) : Measure E :=
  ENNReal.ofReal (N : ℝ)⁻¹ • (S.map Measure.dirac).sum

/-- Definitional unfolding of `listEmpiricalMeasure`. -/
theorem listEmpiricalMeasure_def (N : ℕ) (S : List E) :
    listEmpiricalMeasure N S = ENNReal.ofReal (N : ℝ)⁻¹ • (S.map Measure.dirac).sum := by rfl

/-- The empirical measure of an empty particle list is the zero measure. -/
@[simp, grind =]
theorem listEmpiricalMeasure_nil (N : ℕ) : listEmpiricalMeasure N ([] : List E) = 0 := by
  simp [listEmpiricalMeasure]

/-- Prepending a particle adds `(N : ℝ)⁻¹ • δ_x` to `listEmpiricalMeasure`. -/
theorem listEmpiricalMeasure_cons (N : ℕ) (x : E) (S : List E) :
    listEmpiricalMeasure N (x :: S) =
      ENNReal.ofReal (N : ℝ)⁻¹ • Measure.dirac x + listEmpiricalMeasure N S := by
  simp [listEmpiricalMeasure, smul_add]

/-- Appending two particle lists adds their scaled empirical measures. -/
theorem listEmpiricalMeasure_append (N : ℕ) (S₁ S₂ : List E) :
    listEmpiricalMeasure N (S₁ ++ S₂) =
      listEmpiricalMeasure N S₁ + listEmpiricalMeasure N S₂ := by
  simp [listEmpiricalMeasure, smul_add]

/-- Compatibility between list-based and `Fin`-indexed empirical measures via `List.ofFn`. -/
@[simp, grind =]
theorem listEmpiricalMeasure_ofFn {n : ℕ} (N : ℕ) (X : Fin n → E) :
    listEmpiricalMeasure N (List.ofFn X) = empiricalMeasure N X := by
  simp [listEmpiricalMeasure, empiricalMeasure, List.map_ofFn, List.sum_ofFn]

/-- Compatibility between `Fin S.length`-indexed and list-based empirical measures. -/
@[simp, grind =]
theorem empiricalMeasure_fin_get (N : ℕ) (S : List E) :
    empiricalMeasure N S.get = listEmpiricalMeasure N S := by
  simpa using (listEmpiricalMeasure_ofFn N S.get).symm

/-- Total `ℝ≥0∞`-mass of `empiricalMeasure N X` on `Set.univ`. -/
@[simp, grind =]
theorem empiricalMeasure_univ (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E) :
    empiricalMeasure N X Set.univ = ENNReal.ofReal (N : ℝ)⁻¹ * (Fintype.card ι : ℝ≥0∞) := by
  simp [empiricalMeasure]

/-- Total real mass `(N : ℝ)⁻¹ * Fintype.card ι` of `empiricalMeasure N X`. -/
@[simp, grind =]
theorem empiricalMeasure_real_univ (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E) :
    (empiricalMeasure N X).real Set.univ = (N : ℝ)⁻¹ * (Fintype.card ι : ℝ) := by
  rw [measureReal_def, empiricalMeasure_univ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast]

/-- Every scaled empirical measure of a finite particle family is a finite measure. -/
instance isFiniteMeasure_empiricalMeasure (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E) :
    IsFiniteMeasure (empiricalMeasure N X) :=
  ⟨by simp [empiricalMeasure_univ, ENNReal.mul_lt_top]⟩

/-- Every scaled empirical measure of a particle list is a finite measure. -/
instance isFiniteMeasure_listEmpiricalMeasure (N : ℕ) (S : List E) :
    IsFiniteMeasure (listEmpiricalMeasure N S) := by
  rw [← empiricalMeasure_fin_get]; infer_instance

/-- When the current particle count equals the initial normalization `N > 0`, the scaled empirical
measure is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure_of_card_eq {N : ℕ} (hN : 0 < N)
    {ι : Type*} [Fintype ι] (X : ι → E) (hcard : Fintype.card ι = N) :
    IsProbabilityMeasure (empiricalMeasure N X) := by
  refine ⟨?_⟩
  rw [empiricalMeasure_univ, hcard, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'),
    ENNReal.ofReal_one]

/-- Total `ℝ≥0∞`-mass of `listEmpiricalMeasure N S` on `Set.univ`. -/
@[simp, grind =]
theorem listEmpiricalMeasure_univ (N : ℕ) (S : List E) :
    listEmpiricalMeasure N S Set.univ = ENNReal.ofReal (N : ℝ)⁻¹ * (S.length : ℝ≥0∞) := by
  rw [← empiricalMeasure_fin_get, empiricalMeasure_univ, Fintype.card_fin]

/-- Total real mass `(N : ℝ)⁻¹ * S.length` of `listEmpiricalMeasure N S`. -/
@[simp, grind =]
theorem listEmpiricalMeasure_real_univ (N : ℕ) (S : List E) :
    (listEmpiricalMeasure N S).real Set.univ = (N : ℝ)⁻¹ * (S.length : ℝ) := by
  rw [← empiricalMeasure_fin_get, empiricalMeasure_real_univ, Fintype.card_fin]

/-- Duality pairing `⟨f, μ⟩ = ∫ x, f x ∂μ` between a real test function `f` and a measure `μ`. -/
noncomputable def measurePairing (f : E → ℝ) (μ : Measure E) : ℝ :=
  ∫ x, f x ∂μ

/-- Definitional unfolding of `measurePairing`. -/
theorem measurePairing_def (f : E → ℝ) (μ : Measure E) :
    measurePairing f μ = ∫ x, f x ∂μ := by rfl

/-- Pairing the zero function against any measure gives `0`. -/
@[simp, grind =]
theorem measurePairing_zero_left (μ : Measure E) : measurePairing 0 μ = 0 := by
  simp [measurePairing]

/-- Pairing any function against the zero measure gives `0`. -/
@[simp, grind =]
theorem measurePairing_zero_right (f : E → ℝ) : measurePairing f 0 = 0 := by
  simp [measurePairing]

/-- Nonnegativity preservation of the measure pairing for nonnegative test functions. -/
theorem measurePairing_nonneg {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) (μ : Measure E) :
    0 ≤ measurePairing f μ :=
  integral_nonneg hf

/-- Pairing a constant function `c` against `μ` yields `μ.real Set.univ * c`. -/
@[simp]
theorem measurePairing_const (c : ℝ) (μ : Measure E) :
    measurePairing (fun _ ↦ c) μ = μ.real Set.univ * c := by
  simp [measurePairing, smul_eq_mul]

private theorem integrable_and_integral_finset_sum_measure {ι : Type*} (s : Finset ι)
    (ν : ι → Measure E) {f : E → ℝ} (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) ∧ ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t hat ih =>
    have h_head := hf a (Finset.mem_insert_self a t)
    obtain ⟨h_tail, h_int⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨by rw [Finset.sum_insert hat]; exact h_head.add_measure h_tail,
      by rw [Finset.sum_insert hat, integral_add_measure h_head h_tail,
        Finset.sum_insert hat, h_int]⟩

private theorem integral_finset_sum_measure {ι : Type*} (s : Finset ι) (ν : ι → Measure E)
    {f : E → ℝ} (hf : ∀ i ∈ s, Integrable f (ν i)) :
    ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) :=
  (integrable_and_integral_finset_sum_measure s ν hf).2

/-- Evaluation of `measurePairing` against `empiricalMeasure` for any measurable test function `f`
without requiring measurable singletons on `E`. -/
theorem measurePairing_empiricalMeasure_of_measurable (N : ℕ) {ι : Type*} [Fintype ι]
    (X : ι → E) {f : E → ℝ} (hf : Measurable f) :
    measurePairing f (empiricalMeasure N X) = (N : ℝ)⁻¹ * ∑ i : ι, f (X i) := by
  rw [measurePairing, empiricalMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity), integral_finset_sum_measure]
  · exact congrArg ((N : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun i _ ↦ integral_dirac' f (X i) hf.stronglyMeasurable)
  · exact fun i _ ↦ integrable_dirac' hf.stronglyMeasurable (by simp)

/-- Evaluation of `measurePairing` against `empiricalMeasure` on spaces with measurable
singletons. -/
@[simp, grind =]
theorem measurePairing_empiricalMeasure [MeasurableSingletonClass E] (N : ℕ)
    {ι : Type*} [Fintype ι] (X : ι → E) (f : E → ℝ) :
    measurePairing f (empiricalMeasure N X) = (N : ℝ)⁻¹ * ∑ i : ι, f (X i) := by
  rw [measurePairing, empiricalMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity), integral_finset_sum_measure]
  · simp
  · exact fun _ _ ↦ by simp [integrable_dirac]

omit [MeasurableSpace E] in
private theorem sum_fin_get_eq_map_sum (S : List E) (f : E → ℝ) :
    (∑ i : Fin S.length, f (S.get i)) = (S.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ S.get)).sum = (S.map f).sum
  rw [← List.map_ofFn, List.ofFn_get]

/-- Evaluation of `measurePairing` against `listEmpiricalMeasure` for any measurable test function
`f` without requiring measurable singletons on `E`. -/
theorem measurePairing_listEmpiricalMeasure_of_measurable (N : ℕ) (S : List E)
    {f : E → ℝ} (hf : Measurable f) :
    measurePairing f (listEmpiricalMeasure N S) = (N : ℝ)⁻¹ * (S.map f).sum := by
  rw [← empiricalMeasure_fin_get, measurePairing_empiricalMeasure_of_measurable N S.get hf,
    sum_fin_get_eq_map_sum]

/-- Evaluation of `measurePairing` against `listEmpiricalMeasure` on spaces with measurable
singletons. -/
@[simp, grind =]
theorem measurePairing_listEmpiricalMeasure [MeasurableSingletonClass E] (N : ℕ) (S : List E)
    (f : E → ℝ) :
    measurePairing f (listEmpiricalMeasure N S) = (N : ℝ)⁻¹ * (S.map f).sum := by
  rw [← empiricalMeasure_fin_get, measurePairing_empiricalMeasure, sum_fin_get_eq_map_sum]

end EmpiricalMeasure

/-! ### Advection-diffusion step and Euler-Maruyama propagation -/

section AdvectionDiffusion

/-- Kolmogorov forward diffusion strength `σ = √(2 D)` matching `(1 / 2) σ² = D`. -/
noncomputable def kolmogorovDiffusionSigma (D : ℝ) : ℝ := Real.sqrt (2 * D)

/-- Definitional unfolding of `kolmogorovDiffusionSigma`. -/
theorem kolmogorovDiffusionSigma_def (D : ℝ) :
    kolmogorovDiffusionSigma D = Real.sqrt (2 * D) := by rfl

/-- Nonnegativity of `kolmogorovDiffusionSigma D`. -/
theorem kolmogorovDiffusionSigma_nonneg (D : ℝ) : 0 ≤ kolmogorovDiffusionSigma D :=
  Real.sqrt_nonneg _

/-- Square of `kolmogorovDiffusionSigma D` for `0 ≤ D`. -/
@[simp, grind =]
theorem kolmogorovDiffusionSigma_sq {D : ℝ} (hD : 0 ≤ D) :
    (kolmogorovDiffusionSigma D) ^ 2 = 2 * D :=
  Real.sq_sqrt (by positivity)

/-- Kolmogorov forward diffusion parameter matching `(1 / 2) * (kolmogorovDiffusionSigma D) ^ 2 = D`
for `0 ≤ D`. -/
theorem kolmogorovDiffusionSigma_sq_half {D : ℝ} (hD : 0 ≤ D) :
    (1 / 2 : ℝ) * (kolmogorovDiffusionSigma D) ^ 2 = D := by
  rw [kolmogorovDiffusionSigma_sq hD]; ring

/-- Kolmogorov forward drift field `b(x) = -ã(ρ(x))` matching the advection operator
`∇ · (ã(ρ) ρ)`. -/
def kolmogorovDrift {d : ℕ} (aTilde : ℝ → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -aTilde (ρ x)

/-- Coordinate evaluation of `kolmogorovDrift`. -/
@[simp, grind =]
theorem kolmogorovDrift_apply {d : ℕ} (aTilde : ℝ → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    kolmogorovDrift aTilde ρ x j = -aTilde (ρ x) j := by rfl

/-- Single-particle Euler-Maruyama update `x + τ • b(x) + (√τ * σ) • ξ` over step size `τ`. -/
noncomputable def eulerMaruyamaPoint {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + τ • b x + (Real.sqrt τ * σ) • ξ

/-- Definitional unfolding of `eulerMaruyamaPoint`. -/
theorem eulerMaruyamaPoint_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaPoint x τ b σ ξ = x + τ • b x + (Real.sqrt τ * σ) • ξ := by rfl

/-- Coordinatewise formula for `eulerMaruyamaPoint`. -/
@[simp, grind =]
theorem eulerMaruyamaPoint_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    eulerMaruyamaPoint x τ b σ ξ j = x j + τ * b x j + Real.sqrt τ * σ * ξ j := by
  simp [eulerMaruyamaPoint, mul_assoc]

/-- At zero step size `τ = 0`, `eulerMaruyamaPoint` leaves the particle position unchanged. -/
@[simp, grind =]
theorem eulerMaruyamaPoint_zero_step {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaPoint x 0 b σ ξ = x := by
  simp [eulerMaruyamaPoint]

/-- Indexed particle-family Euler-Maruyama propagation for the advection-diffusion step. -/
noncomputable def sdePropagate {ι : Type*} {d : ℕ} (X : ι → EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : ι → EuclideanSpace ℝ (Fin d)) : ι → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ eulerMaruyamaPoint (X i) τ b σ (ξ i)

/-- Definitional unfolding of `sdePropagate`. -/
theorem sdePropagate_def {ι : Type*} {d : ℕ} (X : ι → EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : ι → EuclideanSpace ℝ (Fin d)) :
    sdePropagate X τ b σ ξ = fun i ↦ eulerMaruyamaPoint (X i) τ b σ (ξ i) := by rfl

/-- Particlewise evaluation of `sdePropagate`. -/
@[simp, grind =]
theorem sdePropagate_apply {ι : Type*} {d : ℕ} (X : ι → EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sdePropagate X τ b σ ξ i = eulerMaruyamaPoint (X i) τ b σ (ξ i) := by rfl

/-- List-based Euler-Maruyama particle propagation for the advection-diffusion step. -/
noncomputable def sdePropagateList {d : ℕ} (S : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d)) : List (EuclideanSpace ℝ (Fin d)) :=
  List.ofFn fun i ↦ eulerMaruyamaPoint (S.get i) τ b σ (ξ i)

/-- `sdePropagateList` preserves the number of particles. -/
@[simp, grind =]
theorem length_sdePropagateList {d : ℕ} (S : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d)) :
    (sdePropagateList S τ b σ ξ).length = S.length := by
  simp [sdePropagateList]

/-- Compatibility between `listEmpiricalMeasure` of `sdePropagateList` and `empiricalMeasure` of
`sdePropagate`. -/
@[simp, grind =]
theorem listEmpiricalMeasure_sdePropagateList {d : ℕ} (N : ℕ)
    (S : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d)) :
    listEmpiricalMeasure N (sdePropagateList S τ b σ ξ) =
      empiricalMeasure N (sdePropagate S.get τ b σ ξ) := by
  simp [sdePropagateList, sdePropagate_def, List.get_eq_getElem]

/-- Advection-diffusion particle propagation preserves total empirical mass. -/
theorem listEmpiricalMeasure_sdePropagateList_real_univ {d : ℕ} (N : ℕ)
    (S : List (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (ξ : Fin S.length → EuclideanSpace ℝ (Fin d)) :
    (listEmpiricalMeasure N (sdePropagateList S τ b σ ξ)).real Set.univ =
      (listEmpiricalMeasure N S).real Set.univ := by simp

private theorem integrable_sum_finset {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] {P : Measure Ω} {ι : Type*} (s : Finset ι)
    {g : ι → Ω → V} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have h_add : Integrable (fun ω ↦ g a ω + ∑ i ∈ t, g i ω) P :=
      (hg a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert hat] using h_add

private theorem integral_sum_finset {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Measure Ω} {ι : Type*} (s : Finset ι)
    {g : ι → Ω → V} (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have h_head := hg a (Finset.mem_insert_self a t)
    have h_tail_mem : ∀ i ∈ t, Integrable (g i) P := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [integral_add h_head (integrable_sum_finset t h_tail_mem), ih h_tail_mem]

private theorem integrable_euclidean_of_coords {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ j : Fin d, Integrable (fun ω ↦ ξ ω j) P) : Integrable ξ P := by
  have hrepr : ξ = fun ω ↦ ∑ j : Fin d, ξ ω j • EuclideanSpace.single j (1 : ℝ) := by
    ext ω j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hrepr]
  exact integrable_sum_finset Finset.univ fun j _ ↦ (hξ j).smul_const _

/-- Exact one-step mean `x + τ • b(x)` of the Euler-Maruyama update under any integrable
coordinatewise centered noise vector `ξ`. -/
theorem integral_eulerMaruyamaPoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_int : ∀ j : Fin d, Integrable (fun ω ↦ ξ ω j) P)
    (hξ_mean : ∀ j : Fin d, ∫ ω, ξ ω j ∂P = 0) :
    ∫ ω, eulerMaruyamaPoint x τ b σ (ξ ω) ∂P = x + τ • b x := by
  have hInt : Integrable ξ P := integrable_euclidean_of_coords hξ_int
  have hSmul : Integrable (fun ω ↦ (Real.sqrt τ * σ) • ξ ω) P := hInt.smul (Real.sqrt τ * σ)
  have hMeanVec : ∫ ω, ξ ω ∂P = 0 := by
    ext j
    simpa [hξ_mean j] using
      (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) hInt).symm
  simp only [eulerMaruyamaPoint]
  rw [integral_add (integrable_const (x + τ • b x)) hSmul, integral_const,
    probReal_univ, one_smul, integral_smul, hMeanVec, smul_zero, add_zero]

/-- Exact one-step second-moment / covariance identity for the Euler-Maruyama increment under
unit-variance uncorrelated coordinates. -/
theorem secondMoment_eulerMaruyamaPoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : 0 ≤ τ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_cov : ∀ j k : Fin d, ∫ ω, ξ ω j * ξ ω k ∂P = if j = k then 1 else 0) (j k : Fin d) :
    ∫ ω, (eulerMaruyamaPoint x τ b σ (ξ ω) - (x + τ • b x)) j *
        (eulerMaruyamaPoint x τ b σ (ξ ω) - (x + τ • b x)) k ∂P =
      if j = k then τ * σ ^ 2 else 0 := by
  have hdiff : ∀ ω,
      (eulerMaruyamaPoint x τ b σ (ξ ω) - (x + τ • b x)) j *
        (eulerMaruyamaPoint x τ b σ (ξ ω) - (x + τ • b x)) k =
      (Real.sqrt τ * σ) ^ 2 * (ξ ω j * ξ ω k) := fun ω ↦ by simp [eulerMaruyamaPoint]; ring
  simp_rw [hdiff, integral_const_mul, hξ_cov j k, mul_pow, Real.sq_sqrt hτ]
  split_ifs <;> ring

/-- Exact one-step covariance `(2 * D * τ) δ_{j, k}` for the Euler-Maruyama increment with
Kolmogorov diffusion strength `σ = kolmogorovDiffusionSigma D`. -/
theorem secondMoment_eulerMaruyamaPoint_kolmogorov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {τ D : ℝ} (hτ : 0 ≤ τ) (hD : 0 ≤ D)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_cov : ∀ j k : Fin d, ∫ ω, ξ ω j * ξ ω k ∂P = if j = k then 1 else 0) (j k : Fin d) :
    ∫ ω, (eulerMaruyamaPoint x τ b (kolmogorovDiffusionSigma D) (ξ ω) - (x + τ • b x)) j *
        (eulerMaruyamaPoint x τ b (kolmogorovDiffusionSigma D) (ξ ω) - (x + τ • b x)) k ∂P =
      if j = k then 2 * D * τ else 0 := by
  rw [secondMoment_eulerMaruyamaPoint x hτ b (kolmogorovDiffusionSigma D) hξ_cov j k,
    kolmogorovDiffusionSigma_sq hD]
  split_ifs <;> ring

/-- Coordinate expectations of `ProbabilityTheory.stdGaussian` on `EuclideanSpace ℝ (Fin d)`
vanish. -/
@[simp]
theorem integral_coord_stdGaussian {d : ℕ} (j : Fin d) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ξ j ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  simpa using integral_strongDual_stdGaussian
    (E := EuclideanSpace ℝ (Fin d)) (EuclideanSpace.proj j)

private theorem memLp_two_coord_stdGaussian {d : ℕ} (i : Fin d) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ i) 2
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
    (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d))))

/-- Coordinate second moments of `ProbabilityTheory.stdGaussian` on `EuclideanSpace ℝ (Fin d)`
equal the Kronecker delta `if j = k then 1 else 0`. -/
@[simp]
theorem secondMoment_coord_stdGaussian {d : ℕ} (j k : Fin d) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ξ j * ξ k ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      if j = k then 1 else 0 := by
  have hcov : cov[fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ j,
      fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ k; stdGaussian (EuclideanSpace ℝ (Fin d))] =
      if j = k then 1 else 0 := by
    rw [← multivariateGaussian_zero_one (ι := Fin d),
      covariance_eval_multivariateGaussian Matrix.PosSemidef.one j k, Matrix.one_apply]
  have hsub := covariance_eq_sub (memLp_two_coord_stdGaussian j) (memLp_two_coord_stdGaussian k)
  change cov[fun ξ ↦ ξ j, fun ξ ↦ ξ k; stdGaussian (EuclideanSpace ℝ (Fin d))] =
      (∫ ξ, ξ j * ξ k ∂stdGaussian (EuclideanSpace ℝ (Fin d))) -
        (∫ ξ, ξ j ∂stdGaussian (EuclideanSpace ℝ (Fin d))) *
          (∫ ξ, ξ k ∂stdGaussian (EuclideanSpace ℝ (Fin d))) at hsub
  rw [integral_coord_stdGaussian j, integral_coord_stdGaussian k, zero_mul, sub_zero] at hsub
  exact hsub.symm.trans hcov

/-- Instantiation of the Euler-Maruyama one-step mean identity on standard multivariate Gaussian
noise `HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin d))) P`. -/
theorem integral_eulerMaruyamaPoint_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, eulerMaruyamaPoint x τ b σ (ξ ω) ∂P = x + τ • b x := by
  refine integral_eulerMaruyamaPoint x τ b σ
    (fun j ↦ hξ.integrable_comp ((memLp_two_coord_stdGaussian j).integrable one_le_two)) fun j ↦ ?_
  have hcomp := hξ.integral_comp (f := fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
    (Continuous.aestronglyMeasurable (by fun_prop))
  simpa [Function.comp_def] using hcomp.trans (integral_coord_stdGaussian j)

/-- Direct instantiation of the Euler-Maruyama one-step mean on `stdGaussian`. -/
@[simp, grind =]
theorem integral_eulerMaruyamaPoint_stdGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    ∫ ξ, eulerMaruyamaPoint x τ b σ ξ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      x + τ • b x :=
  integral_eulerMaruyamaPoint_hasLaw_stdGaussian x τ b σ HasLaw.id

/-- Instantiation of the Kolmogorov-matched Euler-Maruyama one-step covariance on standard
multivariate Gaussian noise `HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin d))) P`. -/
theorem secondMoment_eulerMaruyamaPoint_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {τ D : ℝ} (hτ : 0 ≤ τ) (hD : 0 ≤ D)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (j k : Fin d) :
    ∫ ω, (eulerMaruyamaPoint x τ b (kolmogorovDiffusionSigma D) (ξ ω) - (x + τ • b x)) j *
        (eulerMaruyamaPoint x τ b (kolmogorovDiffusionSigma D) (ξ ω) - (x + τ • b x)) k ∂P =
      if j = k then 2 * D * τ else 0 := by
  refine secondMoment_eulerMaruyamaPoint_kolmogorov x hτ hD b (fun j' k' ↦ ?_) j k
  have hcomp := hξ.integral_comp (f := fun v : EuclideanSpace ℝ (Fin d) ↦ v j' * v k')
    (Continuous.aestronglyMeasurable (by fun_prop))
  simpa [Function.comp_def] using hcomp.trans (secondMoment_coord_stdGaussian j' k')

/-- Direct instantiation of the Kolmogorov-matched Euler-Maruyama one-step covariance on
`stdGaussian`. -/
theorem secondMoment_eulerMaruyamaPoint_stdGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {τ D : ℝ} (hτ : 0 ≤ τ) (hD : 0 ≤ D)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    ∫ ξ, (eulerMaruyamaPoint x τ b (kolmogorovDiffusionSigma D) ξ - (x + τ • b x)) j *
        (eulerMaruyamaPoint x τ b (kolmogorovDiffusionSigma D) ξ - (x + τ • b x)) k
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      if j = k then 2 * D * τ else 0 :=
  secondMoment_eulerMaruyamaPoint_hasLaw_stdGaussian x hτ hD b HasLaw.id j k

end AdvectionDiffusion

/-! ### Stochastic branching offspring distribution and moments -/

section BranchOffspringLaw

/-- Single-particle offspring multiplicity distribution on `ℕ` over step size `τ ≥ 0` at local
reaction rate `c : ℝ`:
* if `0 ≤ c` (birth / survival), `1 + K` with `K ~ Poisson(exp(c * τ) - 1)`;
* if `c < 0` (death / survival), `Bernoulli(exp(c * τ))` supported on `{1, 0}`. -/
noncomputable def branchOffspringLaw (c τ : ℝ) (hτ : 0 ≤ τ) : Measure ℕ :=
  if hc : 0 ≤ c then
    (ProbabilityTheory.poissonMeasure
      ⟨Real.exp (c * τ) - 1, sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc hτ))⟩).map (· + 1)
  else
    ProbabilityTheory.bernoulliMeasure 1 0
      ⟨Real.exp (c * τ), Real.exp_nonneg _,
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) hτ)⟩

/-- Definitional unfolding of `branchOffspringLaw`. -/
theorem branchOffspringLaw_def (c τ : ℝ) (hτ : 0 ≤ τ) :
    branchOffspringLaw c τ hτ =
      if hc : 0 ≤ c then
        (ProbabilityTheory.poissonMeasure
          ⟨Real.exp (c * τ) - 1, sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc hτ))⟩).map (· + 1)
      else
        ProbabilityTheory.bernoulliMeasure 1 0
          ⟨Real.exp (c * τ), Real.exp_nonneg _,
            Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) hτ)⟩ := by
  rfl

/-- Birth-branch characterization of `branchOffspringLaw` when `0 ≤ c`. -/
theorem branchOffspringLaw_of_nonneg {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 ≤ τ) :
    branchOffspringLaw c τ hτ =
      (ProbabilityTheory.poissonMeasure
        ⟨Real.exp (c * τ) - 1, sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc hτ))⟩).map (· + 1) := by
  simp [branchOffspringLaw, hc]

/-- Death-branch characterization of `branchOffspringLaw` when `c < 0`. -/
theorem branchOffspringLaw_of_neg {c τ : ℝ} (hc : c < 0) (hτ : 0 ≤ τ) :
    branchOffspringLaw c τ hτ =
      ProbabilityTheory.bernoulliMeasure 1 0
        ⟨Real.exp (c * τ), Real.exp_nonneg _,
          Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hc.le hτ)⟩ := by
  have hnc : ¬ 0 ≤ c := not_le.2 hc
  simp [branchOffspringLaw, hnc]

/-- Every single-particle branching offspring distribution is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_branchOffspringLaw (c τ : ℝ) (hτ : 0 ≤ τ) :
    IsProbabilityMeasure (branchOffspringLaw c τ hτ) := by
  by_cases hc : 0 ≤ c
  · rw [branchOffspringLaw_of_nonneg hc hτ]
    set r : ℝ≥0 := ⟨Real.exp (c * τ) - 1, sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc hτ))⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (Measurable.aemeasurable .of_discrete)).2 inferInstance
  · rw [branchOffspringLaw_of_neg (not_le.1 hc) hτ]
    infer_instance

private theorem poissonMeasure_eq_dirac_zero {r : ℝ≥0} (hr : (r : ℝ) = 0) :
    ProbabilityTheory.poissonMeasure r = Measure.dirac 0 := by
  ext s hs
  rw [poissonMeasure, Measure.sum_apply _ hs]
  have hterm : ∀ n : ℕ,
      (ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / (n)!) • Measure.dirac n) s =
        if n = 0 then Measure.dirac 0 s else 0 := by
    rintro (_ | k) <;> simp [hr]
  simp_rw [hterm, tsum_ite_eq]

private theorem bernoulliMeasure_eq_dirac_left {X : Type*} [MeasurableSpace X]
    (x y : X) {p : unitInterval} (hp : (p : ℝ) = 1) :
    ProbabilityTheory.bernoulliMeasure x y p = Measure.dirac x := by
  have hp1 : p = 1 := Subtype.ext hp
  rw [hp1, bernoulliMeasure_one]

/-- At zero reaction rate `c = 0`, the branching rule deterministically keeps exactly one copy of
the particle (`Measure.dirac 1`). -/
@[simp, grind =]
theorem branchOffspringLaw_zero_rate (τ : ℝ) (hτ : 0 ≤ τ) :
    branchOffspringLaw 0 τ hτ = Measure.dirac 1 := by
  rw [branchOffspringLaw_of_nonneg le_rfl hτ]
  set r : ℝ≥0 := ⟨Real.exp (0 * τ) - 1, sub_nonneg.2 (Real.one_le_exp (mul_nonneg le_rfl hτ))⟩
  have hr : (r : ℝ) = 0 := by change Real.exp (0 * τ) - 1 = 0; simp
  rw [poissonMeasure_eq_dirac_zero hr, Measure.map_dirac' .of_discrete]

/-- At zero time step `τ = 0`, the branching rule deterministically keeps one copy of the particle
for every sign of `c`. -/
@[simp, grind =]
theorem branchOffspringLaw_zero_step (c : ℝ) :
    branchOffspringLaw c 0 le_rfl = Measure.dirac 1 := by
  by_cases hc : 0 ≤ c
  · rw [branchOffspringLaw_of_nonneg hc le_rfl]
    set r : ℝ≥0 := ⟨Real.exp (c * 0) - 1, sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc le_rfl))⟩
    have hr : (r : ℝ) = 0 := by change Real.exp (c * 0) - 1 = 0; simp
    rw [poissonMeasure_eq_dirac_zero hr, Measure.map_dirac' .of_discrete]
  · rw [branchOffspringLaw_of_neg (not_le.1 hc) le_rfl,
      bernoulliMeasure_eq_dirac_left 1 0 (by simp)]

private theorem hasSum_poisson_first_moment (r : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n)!) * (n : ℝ)) (r : ℝ) := by
  let g : ℕ → ℝ := fun n ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n)!) * (n : ℝ)
  have hshift : HasSum (fun n : ℕ ↦ g (n + 1)) ((r : ℝ) - ∑ i ∈ Finset.range 1, g i) := by
    have h0 : ∑ i ∈ Finset.range 1, g i = 0 := by simp [g]
    have hmul := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
    simp only [mul_one] at hmul
    rw [h0, sub_zero]
    refine hmul.congr_fun fun n ↦ ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [g, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hn1]
  exact (hasSum_nat_add_iff' 1).mp hshift

private theorem hasSum_poisson_factorial_second_moment (r : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n)!) * ((n : ℝ) * ((n : ℝ) - 1)))
      ((r : ℝ) ^ 2) := by
  let h : ℕ → ℝ := fun n ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n)!) * ((n : ℝ) * ((n : ℝ) - 1))
  have hshift : HasSum (fun n : ℕ ↦ h (n + 2)) ((r : ℝ) ^ 2 - ∑ i ∈ Finset.range 2, h i) := by
    have h0 : ∑ i ∈ Finset.range 2, h i = 0 := by simp [h, Finset.sum_range_succ]
    have hmul := (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ 2)
    simp only [mul_one] at hmul
    rw [h0, sub_zero]
    refine hmul.congr_fun fun n ↦ ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have hsub : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    simp only [h, pow_succ, Nat.factorial_succ, Nat.cast_mul, hsub]
    field_simp [hn1, hn2]
  exact (hasSum_nat_add_iff' 2).mp hshift

private theorem hasSum_poisson_sq_moment (r : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n)!) * ((n : ℝ) ^ 2))
      ((r : ℝ) ^ 2 + (r : ℝ)) :=
  ((hasSum_poisson_factorial_second_moment r).add (hasSum_poisson_first_moment r)).congr_fun
    fun _ ↦ by ring

private theorem hasSum_poisson_centered_sq (r : ℝ≥0) :
    HasSum (fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n)!) * ((n : ℝ) - (r : ℝ)) ^ 2)
      (r : ℝ) := by
  have hcomb := ((hasSum_poisson_sq_moment r).sub
    ((hasSum_poisson_first_moment r).mul_left (2 * (r : ℝ)))).add
    ((hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ 2))
  have hval :
      ((r : ℝ) ^ 2 + (r : ℝ)) - 2 * (r : ℝ) * (r : ℝ) + (r : ℝ) ^ 2 * 1 = (r : ℝ) := by ring
  rw [hval] at hcomb
  exact hcomb.congr_fun fun _ ↦ by ring

/-- Square-integrability of the offspring count under `branchOffspringLaw`. -/
theorem memLp_two_branchOffspringLaw (c τ : ℝ) (hτ : 0 ≤ τ) :
    MemLp (fun m : ℕ ↦ (m : ℝ)) 2 (branchOffspringLaw c τ hτ) := by
  refine (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable .of_discrete)).2 ?_
  by_cases hc : 0 ≤ c
  · rw [branchOffspringLaw_of_nonneg hc hτ]
    set r : ℝ≥0 := ⟨Real.exp (c * τ) - 1, sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc hτ))⟩
    rw [integrable_map_measure (Measurable.aestronglyMeasurable .of_discrete)
      (Measurable.aemeasurable .of_discrete), integrable_poissonMeasure_iff]
    refine (((hasSum_poisson_sq_moment r).add ((hasSum_poisson_first_moment r).mul_left 2)).add
      (hasSum_one_poissonMeasure r)).summable.congr fun n ↦ ?_
    simp only [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
    push_cast; ring
  · rw [branchOffspringLaw_of_neg (not_le.1 hc) hτ]
    exact integrable_bernoulliMeasure 1 0 _ _

/-- Integrability of the offspring count under `branchOffspringLaw`. -/
theorem integrable_branchOffspringLaw (c τ : ℝ) (hτ : 0 ≤ τ) :
    Integrable (fun m : ℕ ↦ (m : ℝ)) (branchOffspringLaw c τ hτ) :=
  (memLp_two_branchOffspringLaw c τ hτ).integrable one_le_two

/-- Exact first moment `∫ m, (m : ℝ) ∂(branchOffspringLaw c τ hτ) = exp(c * τ)` across both
the Poisson birth branch (`0 ≤ c`) and the Bernoulli death branch (`c < 0`). -/
@[simp, grind =]
theorem integral_branchOffspringLaw (c τ : ℝ) (hτ : 0 ≤ τ) :
    ∫ m : ℕ, (m : ℝ) ∂branchOffspringLaw c τ hτ = Real.exp (c * τ) := by
  by_cases hc : 0 ≤ c
  · rw [branchOffspringLaw_of_nonneg hc hτ]
    set r : ℝ≥0 := ⟨Real.exp (c * τ) - 1, sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc hτ))⟩
    have hr_coe : (r : ℝ) = Real.exp (c * τ) - 1 := rfl
    rw [integral_map (Measurable.aemeasurable .of_discrete)
      (Measurable.aestronglyMeasurable .of_discrete), integral_poissonMeasure]
    have hsum := (hasSum_poisson_first_moment r).add (hasSum_one_poissonMeasure r)
    have heq : (fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n)!) • ((n + 1 : ℕ) : ℝ)) =
        fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n)!) * (n : ℝ) +
          Real.exp (-r) * (r : ℝ) ^ n / (n)! := by
      ext n; simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, hsum.tsum_eq, hr_coe]; ring
  · rw [branchOffspringLaw_of_neg (not_le.1 hc) hτ, integral_bernoulliMeasure]; simp

/-- Exact centered second moment of `branchOffspringLaw` written in piecewise form:
`exp(c * τ) - 1` for `0 ≤ c` and `exp(c * τ) * (1 - exp(c * τ))` for `c < 0`. -/
theorem integral_sq_sub_branchOffspringLaw_ite (c τ : ℝ) (hτ : 0 ≤ τ) :
    ∫ m : ℕ, ((m : ℝ) - Real.exp (c * τ)) ^ 2 ∂branchOffspringLaw c τ hτ =
      if 0 ≤ c then Real.exp (c * τ) - 1 else Real.exp (c * τ) * (1 - Real.exp (c * τ)) := by
  split_ifs with hc
  · rw [branchOffspringLaw_of_nonneg hc hτ]
    set r : ℝ≥0 := ⟨Real.exp (c * τ) - 1, sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc hτ))⟩
    have hr_coe : (r : ℝ) = Real.exp (c * τ) - 1 := rfl
    rw [integral_map (Measurable.aemeasurable .of_discrete)
      (Measurable.aestronglyMeasurable .of_discrete), integral_poissonMeasure]
    have heq : (fun n : ℕ ↦
        (Real.exp (-r) * (r : ℝ) ^ n / (n)!) • (((n + 1 : ℕ) : ℝ) - Real.exp (c * τ)) ^ 2) =
        fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ n / (n)!) * ((n : ℝ) - (r : ℝ)) ^ 2 := by
      ext n; simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]; congr 1; rw [hr_coe]; ring
    rw [heq, (hasSum_poisson_centered_sq r).tsum_eq, hr_coe]
  · rw [branchOffspringLaw_of_neg (not_le.1 hc) hτ, integral_bernoulliMeasure]
    simp only [smul_eq_mul, Nat.cast_one, Nat.cast_zero]; ring

/-- Unified closed-form identity matching the piecewise birth-death variance with
`|exp(c * τ) - 1| * exp(min c 0 * τ)` for `0 ≤ τ`. -/
theorem branchOffspringVariance_eq_abs_mul_exp_min (c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (if 0 ≤ c then Real.exp (c * τ) - 1 else Real.exp (c * τ) * (1 - Real.exp (c * τ))) =
      |Real.exp (c * τ) - 1| * Real.exp (min c 0 * τ) := by
  split_ifs with hc
  · rw [min_eq_right hc, zero_mul, Real.exp_zero, mul_one,
      abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc hτ)))]
  · have hlt : c < 0 := not_le.1 hc
    have hexp : Real.exp (c * τ) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hlt.le hτ)
    rw [min_eq_left hlt.le, abs_of_nonpos (sub_nonpos.2 hexp)]; ring

/-- Exact centered second moment `∫ m, ((m : ℝ) - exp(c * τ)) ^ 2 ∂(branchOffspringLaw c τ hτ)`
equal to `|exp(c * τ) - 1| * exp(min c 0 * τ)`. -/
@[simp, grind =]
theorem integral_sq_sub_branchOffspringLaw (c τ : ℝ) (hτ : 0 ≤ τ) :
    ∫ m : ℕ, ((m : ℝ) - Real.exp (c * τ)) ^ 2 ∂branchOffspringLaw c τ hτ =
      |Real.exp (c * τ) - 1| * Real.exp (min c 0 * τ) := by
  rw [integral_sq_sub_branchOffspringLaw_ite c τ hτ,
    branchOffspringVariance_eq_abs_mul_exp_min c hτ]

/-- Exact `ProbabilityTheory.variance` of the offspring multiplicity under
`branchOffspringLaw c τ hτ`. -/
@[simp, grind =]
theorem variance_branchOffspringLaw (c τ : ℝ) (hτ : 0 ≤ τ) :
    Var[fun m : ℕ ↦ (m : ℝ); branchOffspringLaw c τ hτ] =
      |Real.exp (c * τ) - 1| * Real.exp (min c 0 * τ) := by
  rw [variance_eq_integral (Measurable.aemeasurable .of_discrete),
    integral_branchOffspringLaw c τ hτ, integral_sq_sub_branchOffspringLaw c τ hτ]

/-- Exact second moment `∫ m, (m : ℝ) ^ 2 ∂(branchOffspringLaw c τ hτ)` of the offspring count. -/
theorem secondMoment_branchOffspringLaw (c τ : ℝ) (hτ : 0 ≤ τ) :
    ∫ m : ℕ, (m : ℝ) ^ 2 ∂branchOffspringLaw c τ hτ =
      |Real.exp (c * τ) - 1| * Real.exp (min c 0 * τ) + Real.exp (2 * c * τ) := by
  have hvar := variance_eq_sub (memLp_two_branchOffspringLaw c τ hτ)
  change Var[fun m : ℕ ↦ (m : ℝ); branchOffspringLaw c τ hτ] =
      (∫ m : ℕ, (m : ℝ) ^ 2 ∂branchOffspringLaw c τ hτ) -
        (∫ m : ℕ, (m : ℝ) ∂branchOffspringLaw c τ hτ) ^ 2 at hvar
  rw [variance_branchOffspringLaw c τ hτ, integral_branchOffspringLaw c τ hτ,
    ← Real.exp_nat_mul] at hvar
  have hmul : (2 : ℕ) * (c * τ) = 2 * c * τ := by push_cast; ring
  rw [hmul] at hvar; linarith

/-- Sharp upper bound `Var(m) ≤ |exp(c * τ) - 1|` valid across both birth and death regimes. -/
theorem variance_branchOffspringLaw_le_abs_exp_sub_one (c τ : ℝ) (hτ : 0 ≤ τ) :
    Var[fun m : ℕ ↦ (m : ℝ); branchOffspringLaw c τ hτ] ≤ |Real.exp (c * τ) - 1| := by
  rw [variance_branchOffspringLaw c τ hτ]
  have hexp_le : Real.exp (min c 0 * τ) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (min_le_right c 0) hτ)
  exact (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)).trans_eq (mul_one _)

/-- Uniform exponential bound `Var(m) ≤ exp(C_c * τ)` whenever `|c| ≤ C_c` and `0 ≤ τ`. -/
theorem variance_branchOffspringLaw_le_exp {c C_c τ : ℝ} (hc : |c| ≤ C_c) (hτ : 0 ≤ τ) :
    Var[fun m : ℕ ↦ (m : ℝ); branchOffspringLaw c τ hτ] ≤ Real.exp (C_c * τ) := by
  rw [variance_eq_integral (Measurable.aemeasurable .of_discrete),
    integral_branchOffspringLaw c τ hτ, integral_sq_sub_branchOffspringLaw_ite c τ hτ]
  have hCc : 0 ≤ C_c := (abs_nonneg c).trans hc
  split_ifs with hnonneg
  · linarith [Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ((le_abs_self c).trans hc) hτ)]
  · have hp0 : 0 ≤ Real.exp (c * τ) := Real.exp_nonneg _
    have hp1 : Real.exp (c * τ) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hnonneg).le hτ)
    exact (by nlinarith : Real.exp (c * τ) * (1 - Real.exp (c * τ)) ≤ 1).trans
      (Real.one_le_exp (mul_nonneg hCc hτ))

end BranchOffspringLaw

/-! ### Post-branching particle list and updated empirical measure -/

section PostBranchMeasure

/-- Post-branching particle list constructor producing `mult i` copies of each input particle
`S.get i`. -/
def birthDeathList {E : Type*} (S : List E) (mult : Fin S.length → ℕ) : List E :=
  (List.finRange S.length).flatMap fun i ↦ List.replicate (mult i) (S.get i)

/-- Definitional unfolding of `birthDeathList`. -/
theorem birthDeathList_def {E : Type*} (S : List E) (mult : Fin S.length → ℕ) :
    birthDeathList S mult =
      (List.finRange S.length).flatMap fun i ↦ List.replicate (mult i) (S.get i) := by rfl

/-- Total particle count of `birthDeathList S mult` equals `∑ i, mult i`. -/
@[simp, grind =]
theorem length_birthDeathList {E : Type*} (S : List E) (mult : Fin S.length → ℕ) :
    (birthDeathList S mult).length = ∑ i : Fin S.length, mult i := by
  simp [birthDeathList, List.length_flatMap, ← Fin.sum_univ_def]

variable {E : Type*} [MeasurableSpace E]

/-- Updated finite empirical measure `(N : ℝ)⁻¹ • ∑ i, mult i • δ_{X i}` after each particle `X i`
branches into `mult i` copies at its parent position. -/
noncomputable def postBranchEmpiricalMeasure (N : ℕ) {ι : Type*} [Fintype ι]
    (X : ι → E) (mult : ι → ℕ) : Measure E :=
  ENNReal.ofReal (N : ℝ)⁻¹ • ∑ i : ι, (mult i : ℝ≥0∞) • Measure.dirac (X i)

/-- Definitional unfolding of `postBranchEmpiricalMeasure`. -/
theorem postBranchEmpiricalMeasure_def (N : ℕ) {ι : Type*} [Fintype ι]
    (X : ι → E) (mult : ι → ℕ) :
    postBranchEmpiricalMeasure N X mult =
      ENNReal.ofReal (N : ℝ)⁻¹ • ∑ i : ι, (mult i : ℝ≥0∞) • Measure.dirac (X i) := by rfl

/-- Unit multiplicity `mult = fun _ ↦ 1` recovers `empiricalMeasure N X`. -/
@[simp, grind =]
theorem postBranchEmpiricalMeasure_ones (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E) :
    postBranchEmpiricalMeasure N X (fun _ ↦ 1) = empiricalMeasure N X := by
  simp [postBranchEmpiricalMeasure, empiricalMeasure]

/-- Total `ℝ≥0∞`-mass of `postBranchEmpiricalMeasure N X mult` on `Set.univ`. -/
@[simp, grind =]
theorem postBranchEmpiricalMeasure_univ (N : ℕ) {ι : Type*} [Fintype ι]
    (X : ι → E) (mult : ι → ℕ) :
    postBranchEmpiricalMeasure N X mult Set.univ =
      ENNReal.ofReal (N : ℝ)⁻¹ * ∑ i : ι, (mult i : ℝ≥0∞) := by
  simp [postBranchEmpiricalMeasure]

/-- Total real mass `(N : ℝ)⁻¹ * ∑ i, (mult i : ℝ)` of `postBranchEmpiricalMeasure N X mult`. -/
@[simp, grind =]
theorem postBranchEmpiricalMeasure_real_univ (N : ℕ) {ι : Type*} [Fintype ι]
    (X : ι → E) (mult : ι → ℕ) :
    (postBranchEmpiricalMeasure N X mult).real Set.univ =
      (N : ℝ)⁻¹ * ∑ i : ι, (mult i : ℝ) := by
  rw [measureReal_def, postBranchEmpiricalMeasure_univ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum (fun _ _ ↦ ENNReal.natCast_ne_top _)]
  simp

/-- Every post-branching empirical measure is a finite measure. -/
instance isFiniteMeasure_postBranchEmpiricalMeasure (N : ℕ) {ι : Type*} [Fintype ι]
    (X : ι → E) (mult : ι → ℕ) :
    IsFiniteMeasure (postBranchEmpiricalMeasure N X mult) := by
  refine ⟨?_⟩
  rw [postBranchEmpiricalMeasure_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.natCast_lt_top _)

/-- Evaluation of `measurePairing` against `postBranchEmpiricalMeasure` for measurable `f` without
requiring measurable singletons on `E`. -/
theorem measurePairing_postBranchEmpiricalMeasure_of_measurable (N : ℕ)
    {ι : Type*} [Fintype ι] (X : ι → E) (mult : ι → ℕ) {f : E → ℝ} (hf : Measurable f) :
    measurePairing f (postBranchEmpiricalMeasure N X mult) =
      (N : ℝ)⁻¹ * ∑ i : ι, (mult i : ℝ) * f (X i) := by
  rw [measurePairing, postBranchEmpiricalMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity), integral_finset_sum_measure]
  · refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast,
      integral_dirac' f (X i) hf.stronglyMeasurable]
  · exact fun i _ ↦ (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure
      (ENNReal.natCast_ne_top _)

/-- Evaluation of `measurePairing` against `postBranchEmpiricalMeasure` on spaces with measurable
singletons. -/
@[simp, grind =]
theorem measurePairing_postBranchEmpiricalMeasure [MeasurableSingletonClass E] (N : ℕ)
    {ι : Type*} [Fintype ι] (X : ι → E) (mult : ι → ℕ) (f : E → ℝ) :
    measurePairing f (postBranchEmpiricalMeasure N X mult) =
      (N : ℝ)⁻¹ * ∑ i : ι, (mult i : ℝ) * f (X i) := by
  rw [measurePairing, postBranchEmpiricalMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity), integral_finset_sum_measure]
  · simp
  · exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure (ENNReal.natCast_ne_top _)

/-- Nonnegativity preservation of the post-branching measure pairing for nonnegative test
functions. -/
theorem measurePairing_postBranchEmpiricalMeasure_nonneg (N : ℕ) {ι : Type*} [Fintype ι]
    (X : ι → E) (mult : ι → ℕ) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ measurePairing f (postBranchEmpiricalMeasure N X mult) :=
  measurePairing_nonneg hf _

private theorem sum_replicate_measure (k : ℕ) (μ : Measure E) :
    (List.replicate k μ).sum = (k : ℝ≥0∞) • μ := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.cast_add, Nat.cast_one, add_comm, add_smul,
      one_smul]

private theorem sum_flatMap_measure {α : Type*} (L : List α) (g : α → List (Measure E)) :
    (L.flatMap g).sum = (L.map fun a ↦ (g a).sum).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, ih]

/-- The list empirical measure of the post-branching particle list `birthDeathList S mult` equals
`postBranchEmpiricalMeasure N S.get mult`, confirming that `postBranchEmpiricalMeasure` is the
scaled Dirac sum over an explicit post-branching particle set `S_+`. -/
@[simp, grind =]
theorem listEmpiricalMeasure_birthDeathList (N : ℕ) (S : List E) (mult : Fin S.length → ℕ) :
    listEmpiricalMeasure N (birthDeathList S mult) =
      postBranchEmpiricalMeasure N S.get mult := by
  rw [listEmpiricalMeasure, birthDeathList, postBranchEmpiricalMeasure]
  congr 1
  rw [List.map_flatMap, sum_flatMap_measure]
  have hrep : (fun a : Fin S.length ↦
      (List.map Measure.dirac (List.replicate (mult a) (S.get a))).sum) =
      fun a : Fin S.length ↦ (mult a : ℝ≥0∞) • Measure.dirac (S.get a) := by
    ext a; rw [List.map_replicate, sum_replicate_measure]
  rw [hrep, Fin.sum_univ_def]

end PostBranchMeasure

/-! ### Unbiased expectation and `O(1 / N)` Monte Carlo variance of stochastic branching -/

section StochasticBranchingTheorem

/-- Exponentially reweighted measure `exp(c(x) * τ) μ(dx)` realized via `Measure.withDensity`. -/
noncomputable def expReweightMeasure {E : Type*} [MeasurableSpace E] (c : E → ℝ) (τ : ℝ)
    (μ : Measure E) : Measure E :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (c x * τ)))

/-- Definitional unfolding of `expReweightMeasure`. -/
theorem expReweightMeasure_def {E : Type*} [MeasurableSpace E] (c : E → ℝ) (τ : ℝ)
    (μ : Measure E) :
    expReweightMeasure c τ μ =
      μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (c x * τ))) := by rfl

/-- Compatibility between pairing `f` against `expReweightMeasure c τ μ` and pairing
`x ↦ exp(c x * τ) * f x` against `μ` for measurable rate `c`. -/
theorem measurePairing_expReweightMeasure {E : Type*} [MeasurableSpace E]
    {c : E → ℝ} (hc : Measurable c) (τ : ℝ) (f : E → ℝ) (μ : Measure E) :
    measurePairing f (expReweightMeasure c τ μ) =
      measurePairing (fun x ↦ Real.exp (c x * τ) * f x) μ := by
  have hd : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (c x * τ))) := by fun_prop
  have hfin : ∀ᵐ x ∂μ, ENNReal.ofReal (Real.exp (c x * τ)) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [measurePairing, expReweightMeasure,
    integral_withDensity_eq_integral_toReal_smul hd hfin f, measurePairing]
  congr with x
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

private theorem integral_weighted_offspring_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E) (c : E → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {mult : ι → Ω → ℕ}
    (hmult : ∀ i : ι, HasLaw (mult i) (branchOffspringLaw (c (X i)) τ hτ) P) (f : E → ℝ) :
    ∫ ω, (N : ℝ)⁻¹ * (∑ i : ι, (mult i ω : ℝ) * f (X i)) ∂P =
      (N : ℝ)⁻¹ * ∑ i : ι, Real.exp (c (X i) * τ) * f (X i) := by
  rw [integral_const_mul]
  congr 1
  have hint : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable (fun ω ↦ (mult i ω : ℝ) * f (X i)) P := fun i _ ↦
    ((hmult i).integrable_comp (integrable_branchOffspringLaw (c (X i)) τ hτ)).mul_const (f (X i))
  rw [integral_sum_finset Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp := (hmult i).integral_comp (f := fun m : ℕ ↦ (m : ℝ))
    (Measurable.aestronglyMeasurable .of_discrete)
  simp only [Function.comp_def, integral_branchOffspringLaw] at hexp
  rw [integral_mul_const, hexp]

/-- Unbiased expectation of the post-branching empirical measure on any measure space carrying
offspring multiplicities `mult i` with marginal laws `branchOffspringLaw (c (X i)) τ hτ`:
`𝔼[⟨f, μ_+⟩] = ⟨exp(c · τ) f, μ⟩`. -/
theorem prop_stochastic_branch_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E) (c : E → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {mult : ι → Ω → ℕ}
    (hmult : ∀ i : ι, HasLaw (mult i) (branchOffspringLaw (c (X i)) τ hτ) P) (f : E → ℝ) :
    ∫ ω, measurePairing f (postBranchEmpiricalMeasure N X (fun i ↦ mult i ω)) ∂P =
      measurePairing (fun x ↦ Real.exp (c x * τ) * f x) (empiricalMeasure N X) := by
  simp_rw [measurePairing_postBranchEmpiricalMeasure, measurePairing_empiricalMeasure]
  exact integral_weighted_offspring_sum N X c hτ hmult f

/-- Explicit Dirac-sum expansion of the unbiased post-branching expectation. -/
theorem prop_stochastic_branch_hasLaw_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E) (c : E → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {mult : ι → Ω → ℕ}
    (hmult : ∀ i : ι, HasLaw (mult i) (branchOffspringLaw (c (X i)) τ hτ) P) (f : E → ℝ) :
    ∫ ω, measurePairing f (postBranchEmpiricalMeasure N X (fun i ↦ mult i ω)) ∂P =
      (N : ℝ)⁻¹ * ∑ i : ι, Real.exp (c (X i) * τ) * f (X i) := by
  rw [prop_stochastic_branch_hasLaw N X c hτ hmult f, measurePairing_empiricalMeasure]

/-- Measurable-space version of `prop_stochastic_branch_hasLaw` without `MeasurableSingletonClass`,
valid whenever `c` and `f` are measurable. -/
theorem prop_stochastic_branch_hasLaw_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Type*} [MeasurableSpace E]
    (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E) {c : E → ℝ} (hc : Measurable c)
    {τ : ℝ} (hτ : 0 ≤ τ) {mult : ι → Ω → ℕ}
    (hmult : ∀ i : ι, HasLaw (mult i) (branchOffspringLaw (c (X i)) τ hτ) P)
    {f : E → ℝ} (hf : Measurable f) :
    ∫ ω, measurePairing f (postBranchEmpiricalMeasure N X (fun i ↦ mult i ω)) ∂P =
      measurePairing (fun x ↦ Real.exp (c x * τ) * f x) (empiricalMeasure N X) := by
  have hcf : Measurable (fun x ↦ Real.exp (c x * τ) * f x) := by fun_prop
  simp_rw [measurePairing_postBranchEmpiricalMeasure_of_measurable N X _ hf,
    measurePairing_empiricalMeasure_of_measurable N X hcf]
  exact integral_weighted_offspring_sum N X c hτ hmult f

/-- Particle-list formulation of unbiased stochastic branching via `birthDeathList`: updating an
input list `S` into `S_+(ω) = birthDeathList S (fun i ↦ mult i ω)` yields
`𝔼[⟨f, μ_+(ω)⟩] = ⟨exp(c · τ) f, μ⟩`. -/
theorem prop_stochastic_branch_birthDeathList {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (N : ℕ) (S : List E) (c : E → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {mult : Fin S.length → Ω → ℕ}
    (hmult : ∀ i : Fin S.length, HasLaw (mult i) (branchOffspringLaw (c (S.get i)) τ hτ) P)
    (f : E → ℝ) :
    ∫ ω, measurePairing f (listEmpiricalMeasure N (birthDeathList S (fun i ↦ mult i ω))) ∂P =
      measurePairing (fun x ↦ Real.exp (c x * τ) * f x) (listEmpiricalMeasure N S) := by
  simp_rw [listEmpiricalMeasure_birthDeathList, ← empiricalMeasure_fin_get]
  exact prop_stochastic_branch_hasLaw N S.get c hτ hmult f

/-- One-dimensional `C²_b(ℝ)` specialization of unbiased stochastic branching: for every bounded
`C²` test function `f : ℝ → ℝ`, `𝔼[⟨f, μ_+⟩] = ⟨exp(c · τ) f, μ⟩`. -/
theorem prop_stochastic_branch_real_c2b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → ℝ) (c : ℝ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) {mult : ι → Ω → ℕ}
    (hmult : ∀ i : ι, HasLaw (mult i) (branchOffspringLaw (c (X i)) τ hτ) P) :
    ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → Bornology.IsBounded (Set.range f) →
      ∫ ω, measurePairing f (postBranchEmpiricalMeasure N X (fun i ↦ mult i ω)) ∂P =
        measurePairing (fun x ↦ Real.exp (c x * τ) * f x) (empiricalMeasure N X) :=
  fun f _ _ ↦ prop_stochastic_branch_hasLaw N X c hτ hmult f

/-- Canonical product sample space `ι → ℕ` carrying independent offspring counts for an
`ι`-indexed particle ensemble. -/
abbrev BranchProductSpace (ι : Type*) : Type _ := ι → ℕ

/-- Canonical product probability measure `Measure.pi (fun i ↦ branchOffspringLaw (c (X i)) τ hτ)`
realizing independent single-particle branching updates. -/
noncomputable def branchProductMeasure {E : Type*} {ι : Type*} [Fintype ι]
    (X : ι → E) (c : E → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) : Measure (BranchProductSpace ι) :=
  Measure.pi fun i ↦ branchOffspringLaw (c (X i)) τ hτ

/-- Definitional unfolding of `branchProductMeasure`. -/
theorem branchProductMeasure_def {E : Type*} {ι : Type*} [Fintype ι]
    (X : ι → E) (c : E → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    branchProductMeasure X c τ hτ =
      Measure.pi fun i ↦ branchOffspringLaw (c (X i)) τ hτ := by rfl

/-- `branchProductMeasure` is a probability measure on `ι → ℕ`. -/
instance isProbabilityMeasure_branchProductMeasure {E : Type*} {ι : Type*} [Fintype ι]
    (X : ι → E) (c : E → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    IsProbabilityMeasure (branchProductMeasure X c τ hτ) := by
  rw [branchProductMeasure]; infer_instance

/-- Coordinate projections on `branchProductMeasure` have marginal law
`branchOffspringLaw (c (X i)) τ hτ`. -/
theorem hasLaw_eval_branchProductMeasure {E : Type*} {ι : Type*} [Fintype ι]
    (X : ι → E) (c : E → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (i : ι) :
    HasLaw (fun ω : BranchProductSpace ι ↦ ω i)
      (branchOffspringLaw (c (X i)) τ hτ) (branchProductMeasure X c τ hτ) :=
  (MeasureTheory.measurePreserving_eval (fun j ↦ branchOffspringLaw (c (X j)) τ hτ) i).hasLaw

/-- Unbiased expectation of the post-branching empirical measure on the canonical product
branching probability space `branchProductMeasure X c τ hτ`. -/
theorem prop_stochastic_branch_product {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E) (c : E → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (f : E → ℝ) :
    ∫ ω, measurePairing f (postBranchEmpiricalMeasure N X ω)
        ∂branchProductMeasure X c τ hτ =
      measurePairing (fun x ↦ Real.exp (c x * τ) * f x) (empiricalMeasure N X) :=
  prop_stochastic_branch_hasLaw N X c hτ (hasLaw_eval_branchProductMeasure X c τ hτ) f

/-- Exact closed-form Monte Carlo mean-square error / variance of `⟨f, μ_+⟩` around its exact mean
`⟨exp(c · τ) f, μ⟩` under independent particle branching. -/
theorem variance_postBranchEmpiricalMeasure_product {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (N : ℕ) {ι : Type*} [Fintype ι] (X : ι → E)
    (c : E → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (f : E → ℝ) :
    ∫ ω, (measurePairing f (postBranchEmpiricalMeasure N X ω) -
        measurePairing (fun x ↦ Real.exp (c x * τ) * f x) (empiricalMeasure N X)) ^ 2
        ∂branchProductMeasure X c τ hτ =
      ((N : ℝ)⁻¹) ^ 2 * ∑ i : ι,
        (|Real.exp (c (X i) * τ) - 1| * Real.exp (min (c (X i)) 0 * τ)) * (f (X i)) ^ 2 := by
  set P := branchProductMeasure X c τ hτ with hP
  let Y : BranchProductSpace ι → ℝ := fun ω ↦ measurePairing f (postBranchEmpiricalMeasure N X ω)
  have hY_meas : AEMeasurable Y P := by
    have hY_eq : Y = fun ω : ι → ℕ ↦ (N : ℝ)⁻¹ * ∑ i : ι, (ω i : ℝ) * f (X i) := by
      ext ω; exact measurePairing_postBranchEmpiricalMeasure N X ω f
    rw [hY_eq]
    refine (Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _).aemeasurable
    exact (measurable_from_nat.comp (measurable_pi_apply i)).mul_const (f (X i))
  have hmean : P[Y] =
      measurePairing (fun x ↦ Real.exp (c x * τ) * f x) (empiricalMeasure N X) :=
    prop_stochastic_branch_product N X c hτ f
  rw [← hmean, ← variance_eq_integral hY_meas]
  have hY_eq : Y = fun ω : ι → ℕ ↦
      (N : ℝ)⁻¹ * (∑ i : ι, fun ω' : ι → ℕ ↦ (ω' i : ℝ) * f (X i)) ω := by
    ext ω; simp [Y, measurePairing_postBranchEmpiricalMeasure, Finset.sum_apply]
  rw [hY_eq, variance_const_mul]
  congr 1
  have hsum := variance_sum_pi (μ := fun i : ι ↦ branchOffspringLaw (c (X i)) τ hτ)
    (X := fun i (m : ℕ) ↦ (m : ℝ) * f (X i))
    (fun i ↦ (memLp_two_branchOffspringLaw (c (X i)) τ hτ).mul_const (f (X i)))
  rw [hP, branchProductMeasure, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [variance_mul_const, variance_branchOffspringLaw (c (X i)) τ hτ]

/-- Quantitative `O(1 / N)` Monte Carlo variance bound for the stochastic branching step: whenever
`0 < N`, `(Fintype.card ι : ℝ) ≤ C_N * N`, `|c(X_i)| ≤ C_c`, and `|f(X_i)| ≤ C_f`, the mean-square
deviation of `⟨f, μ_+⟩` from `⟨exp(c · τ) f, μ⟩` is at most
`C_N * exp(C_c * τ) * C_f ^ 2 / N`. -/
theorem variance_postBranchEmpiricalMeasure_le {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] {N : ℕ} (hN : 0 < N) {ι : Type*} [Fintype ι]
    (X : ι → E) (c : E → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (f : E → ℝ)
    {C_N C_c C_f : ℝ} (hcard : (Fintype.card ι : ℝ) ≤ C_N * (N : ℝ))
    (hc : ∀ i : ι, |c (X i)| ≤ C_c) (hf : ∀ i : ι, |f (X i)| ≤ C_f) :
    ∫ ω, (measurePairing f (postBranchEmpiricalMeasure N X ω) -
        measurePairing (fun x ↦ Real.exp (c x * τ) * f x) (empiricalMeasure N X)) ^ 2
        ∂branchProductMeasure X c τ hτ ≤
      C_N * Real.exp (C_c * τ) * C_f ^ 2 / (N : ℝ) := by
  rw [variance_postBranchEmpiricalMeasure_product N X c hτ f]
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      (|Real.exp (c (X i) * τ) - 1| * Real.exp (min (c (X i)) 0 * τ)) * (f (X i)) ^ 2 ≤
        Real.exp (C_c * τ) * C_f ^ 2 := by
    intro i _
    have hv_le : |Real.exp (c (X i) * τ) - 1| * Real.exp (min (c (X i)) 0 * τ) ≤
        Real.exp (C_c * τ) :=
      variance_branchOffspringLaw (c (X i)) τ hτ ▸ variance_branchOffspringLaw_le_exp (hc i) hτ
    have hf_sq : (f (X i)) ^ 2 ≤ C_f ^ 2 :=
      sq_abs (f (X i)) ▸ pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
    exact mul_le_mul hv_le hf_sq (sq_nonneg _) (Real.exp_nonneg _)
  have hsum_le : ∑ i : ι,
      (|Real.exp (c (X i) * τ) - 1| * Real.exp (min (c (X i)) 0 * τ)) * (f (X i)) ^ 2 ≤
        (C_N * (N : ℝ)) * (Real.exp (C_c * τ) * C_f ^ 2) :=
    (Finset.sum_le_sum hterm).trans <| by
      have hpos : 0 ≤ Real.exp (C_c * τ) * C_f ^ 2 := by positivity
      simpa using mul_le_mul_of_nonneg_right hcard hpos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc
    ((N : ℝ)⁻¹) ^ 2 * ∑ i : ι,
        (|Real.exp (c (X i) * τ) - 1| * Real.exp (min (c (X i)) 0 * τ)) * (f (X i)) ^ 2
      ≤ ((N : ℝ)⁻¹) ^ 2 * ((C_N * (N : ℝ)) * (Real.exp (C_c * τ) * C_f ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = C_N * Real.exp (C_c * τ) * C_f ^ 2 / (N : ℝ) := by field_simp [hN_ne]

end StochasticBranchingTheorem

/-! ### Concrete mixed-sign particle and Gaussian propagation witnesses -/

section NonVacuityWitnesses

/-- Concrete 3-particle positions `(-1, 0, 1)` on `ℝ`. -/
def threeParticlePositions : Fin 3 → ℝ := ![(-1 : ℝ), 0, 1]

/-- Concrete reaction rate `c(x) = x` on `ℝ`, exhibiting negative death rate at `-1`, zero rate
at `0`, and positive birth rate at `1`. -/
def threeParticleRate (x : ℝ) : ℝ := x

/-- Smooth bounded strictly positive test function `f(x) = (1 + x ^ 2)⁻¹` in `C²_b(ℝ)`. -/
noncomputable def threeParticleTestFn (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹

/-- The 3-particle configuration exhibits simultaneously negative, zero, and positive rates. -/
theorem threeParticlePositions_rates :
    threeParticleRate (threeParticlePositions 0) < 0 ∧
      threeParticleRate (threeParticlePositions 1) = 0 ∧
      0 < threeParticleRate (threeParticlePositions 2) := by
  simp [threeParticlePositions, threeParticleRate]

/-- `threeParticleTestFn` is `C²`-smooth on `ℝ`. -/
theorem contDiff_threeParticleTestFn : ContDiff ℝ 2 threeParticleTestFn := by
  unfold threeParticleTestFn; fun_prop (disch := intro x; positivity)

/-- `threeParticleTestFn` has bounded range on `ℝ`. -/
theorem isBounded_range_threeParticleTestFn :
    Bornology.IsBounded (Set.range threeParticleTestFn) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, ?_⟩
  rintro y ⟨x, rfl⟩
  have hden : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  rw [Real.norm_eq_abs, threeParticleTestFn, abs_of_pos (inv_pos.2 (by positivity))]
  exact inv_le_one_of_one_le₀ hden

/-- Joint non-vacuity witness on `ℝ`: the 3-particle configuration with negative, zero, and
positive reaction rates satisfies all hypotheses of `prop_stochastic_branch_real_c2b` and has
strictly positive post-branching expectation. -/
theorem threeParticle_expectation_pos :
    0 < ∫ ω, measurePairing threeParticleTestFn
        (postBranchEmpiricalMeasure 3 threeParticlePositions ω)
        ∂branchProductMeasure threeParticlePositions threeParticleRate 1 zero_le_one := by
  have hexp := prop_stochastic_branch_real_c2b 3 threeParticlePositions threeParticleRate
    zero_le_one (hasLaw_eval_branchProductMeasure threeParticlePositions threeParticleRate 1
      zero_le_one)
    threeParticleTestFn contDiff_threeParticleTestFn isBounded_range_threeParticleTestFn
  change 0 < ∫ ω, measurePairing threeParticleTestFn
      (postBranchEmpiricalMeasure 3 threeParticlePositions (fun i ↦ ω i))
      ∂branchProductMeasure threeParticlePositions threeParticleRate 1 zero_le_one
  rw [hexp, measurePairing_empiricalMeasure]
  refine mul_pos (by norm_num) (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
  exact mul_pos (Real.exp_pos _) (inv_pos.2 (by nlinarith [sq_nonneg (threeParticlePositions i)]))

/-- Joint non-vacuity witness for the Monte Carlo variance: the 3-particle mixed-sign configuration
exhibits strictly positive branching variance while satisfying the quantitative `O(1 / N)` bound. -/
theorem threeParticle_variance_pos_and_bounded :
    0 < ∫ ω, (measurePairing threeParticleTestFn
          (postBranchEmpiricalMeasure 3 threeParticlePositions ω) -
        measurePairing
          (fun x ↦ Real.exp (threeParticleRate x * 1) * threeParticleTestFn x)
          (empiricalMeasure 3 threeParticlePositions)) ^ 2
        ∂branchProductMeasure threeParticlePositions threeParticleRate 1 zero_le_one ∧
      ∫ ω, (measurePairing threeParticleTestFn
          (postBranchEmpiricalMeasure 3 threeParticlePositions ω) -
        measurePairing
          (fun x ↦ Real.exp (threeParticleRate x * 1) * threeParticleTestFn x)
          (empiricalMeasure 3 threeParticlePositions)) ^ 2
        ∂branchProductMeasure threeParticlePositions threeParticleRate 1 zero_le_one ≤
        1 * Real.exp (1 * 1) * 1 ^ 2 / (3 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [variance_postBranchEmpiricalMeasure_product 3 threeParticlePositions
      threeParticleRate zero_le_one threeParticleTestFn]
    refine mul_pos (by norm_num) <|
      Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨2, Finset.mem_univ _, ?_⟩
    have h2 : threeParticleRate (threeParticlePositions 2) * 1 = 1 := by
      simp [threeParticlePositions, threeParticleRate]
    have hexp1 : 0 < |Real.exp (threeParticleRate (threeParticlePositions 2) * 1) - 1| := by
      rw [h2, abs_pos, sub_ne_zero]; exact (Real.one_lt_exp_iff.2 zero_lt_one).ne'
    have htest2 : 0 < (threeParticleTestFn (threeParticlePositions 2)) ^ 2 := by
      rw [threeParticleTestFn]; positivity
    exact mul_pos (mul_pos hexp1 (Real.exp_pos _)) htest2
  · refine variance_postBranchEmpiricalMeasure_le (by decide) threeParticlePositions
      threeParticleRate zero_le_one threeParticleTestFn (by norm_num)
      (fun i ↦ by fin_cases i <;> simp [threeParticlePositions, threeParticleRate]) fun i ↦ ?_
    have hden : 1 ≤ 1 + (threeParticlePositions i) ^ 2 := by
      nlinarith [sq_nonneg (threeParticlePositions i)]
    rw [threeParticleTestFn, abs_of_pos (inv_pos.2 (by positivity))]
    exact inv_le_one_of_one_le₀ hden

/-- Concrete 2D Euler-Maruyama non-vacuity witness confirming strictly positive one-step coordinate
variance `2 * D * τ > 0` under `stdGaussian (EuclideanSpace ℝ (Fin 2))`. -/
theorem twoDim_eulerMaruyama_variance_pos (x : EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {τ D : ℝ} (hτ : 0 < τ) (hD : 0 < D) :
    0 < ∫ ξ, ((eulerMaruyamaPoint x τ b (kolmogorovDiffusionSigma D) ξ - (x + τ • b x)) 0) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  have h := secondMoment_eulerMaruyamaPoint_stdGaussian x hτ.le hD.le b 0 0
  simp only [↓reduceIte, ← sq] at h
  rw [h]; positivity

end NonVacuityWitnesses

end Papers.arxiv_2510_27615
