module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Le Corre, Julien Cardinal, Ana
   Bušić, "Moment Constrained Optimal Transport for Thermostatically Controlled Loads",
   arXiv:2508.20059, https://arxiv.org/abs/2508.20059. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Core Definitions for Moment Constrained Optimal Transport for Control (MCOT-C)

This module defines the measure-theoretic primal and dual objects for Moment Constrained Optimal
Transport for Control (MCOT-C), together with the Gibbs-tilted optimal coupling, importance
weights, rescaled dual objective, and standing regularity/Slater/non-degeneracy predicates.

## Main declarations

* `Papers.arxiv_2508_20059.perturbedMomentSet` and `Papers.arxiv_2508_20059.momentSet`:
  moment-constrained probability measures `\mathcal{P}_{f,r}` and `\mathcal{P}_f`.
* `Papers.arxiv_2508_20059.initPreservingPlans`: couplings `\mathcal{U}(\mu_1)` preserving the
  first marginal and initial state.
* `Papers.arxiv_2508_20059.primalObj`, `Papers.arxiv_2508_20059.dualTilt`,
  `Papers.arxiv_2508_20059.dualObj`, and `Papers.arxiv_2508_20059.dualValue`: primal and dual
  MCOT-C objectives and dual value `\varphi^*(\lambda)`.
* `Papers.arxiv_2508_20059.regLogMGF`, `Papers.arxiv_2508_20059.gibbsLogRatio`,
  `Papers.arxiv_2508_20059.gibbsCoupling`, `Papers.arxiv_2508_20059.importanceWeight`,
  `Papers.arxiv_2508_20059.gibbsMarginal`, and `Papers.arxiv_2508_20059.rescaledDual`:
  regularized log-MGF `B_{\lambda,\varepsilon}`, optimal coupling `\pi^\lambda`, importance
  weight `w^\lambda`, second marginal `\mu^\lambda`, and rescaled dual `\mathcal{J}(\zeta)`.
* `Papers.arxiv_2508_20059.MCOTRegularity`, `Papers.arxiv_2508_20059.SlaterFeasible`, and
  `Papers.arxiv_2508_20059.CovNonDegenerate`: standing regularity, perturbation feasibility, and
  conditional feature-covariance non-degeneracy predicates.

## Source correspondence

* `main.tex` (`arXiv:2508.20059v2`), Section 3: Eqs. (5)–(9), Eq. (10a), and Section 4: Eq. (14).

## Formalization notes

* Assumption (A3) (`main.tex:303`) states `\Sigma^0 := \mathrm{Cov}(Y) \succ 0` for
  `Y \sim \mu_2`, whereas strict convexity of `\mathcal{J}` and uniqueness of `\lambda^*` require
  positive definiteness of the conditional feature covariance `CovNonDegenerate`; see
  `README.md#formalization-notes`.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2508_20059

section CoreDefs

variable {𝒳 𝒳₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳₀]
variable {A : ℕ}

/-- Perturbed moment-constrained set `\mathcal{P}_{f,r}` of probability measures `\mu` on `𝒳`
satisfying `\int f^{(a)} \, d\mu \le r_a` for every constraint coordinate `a : Fin A`. -/
@[expose] def perturbedMomentSet (f : 𝒳 → Fin A → ℝ) (r : Fin A → ℝ) : Set (Measure 𝒳) :=
  {μ | IsProbabilityMeasure μ ∧ ∀ a : Fin A, Integrable (fun x ↦ f x a) μ ∧
    ∫ x, f x a ∂μ ≤ r a}

/-- Moment-constrained probability measure set `\mathcal{P}_f = \mathcal{P}_{f,0}`. -/
@[expose] def momentSet (f : 𝒳 → Fin A → ℝ) : Set (Measure 𝒳) :=
  perturbedMomentSet f 0

/-- Set `\mathcal{U}(\mu_1)` of Borel probability couplings `\gamma` on `𝒳 × 𝒳` with first
marginal `\mu_1` concentrated on pairs sharing `initState x = initState y`. -/
@[expose] def initPreservingPlans (initState : 𝒳 → 𝒳₀) (μ₁ : Measure 𝒳) :
    Set (Measure (𝒳 × 𝒳)) :=
  {γ | IsProbabilityMeasure γ ∧ γ.fst = μ₁ ∧
    γ {p : 𝒳 × 𝒳 | initState p.1 ≠ initState p.2} = 0}

/-- Primal MCOT-C objective `\langle \gamma, c \rangle + \varepsilon D_{\mathrm{KL}}(\gamma \| \mu_1
\otimes \mu_2)` in `ℝ≥0∞` (taking `∞` when `klDiv` is `∞` or `c` is not integrable). -/
@[expose] noncomputable def primalObj (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ) (ε : ℝ)
    (γ : Measure (𝒳 × 𝒳)) : ℝ≥0∞ := by
  classical
  exact if Integrable c γ ∧ klDiv γ (μ₁.prod μ₂) ≠ ∞ then
    ENNReal.ofReal (∫ z, c z ∂γ + ε * (klDiv γ (μ₁.prod μ₂)).toReal)
  else
    ∞

/-- Dual exponential tilt `\ell_0^\lambda(x, y) = -\sum_a \lambda_a f^{(a)}(y) - c(x, y)`. -/
@[expose] def dualTilt (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (lam : Fin A → ℝ) (x y : 𝒳) : ℝ :=
  -(∑ a : Fin A, lam a * f y a) - c (x, y)

/-- Dual Lagrangian objective `\varepsilon D_{\mathrm{KL}}(\gamma \| \mu_1 \otimes \mu_2) -
\langle \gamma, \ell_0^\lambda \rangle` for a plan `\gamma` with finite relative entropy and
integrable tilt. -/
@[expose] noncomputable def dualObj (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ)
    (ε : ℝ) (lam : Fin A → ℝ) (γ : Measure (𝒳 × 𝒳)) : ℝ :=
  ε * (klDiv γ (μ₁.prod μ₂)).toReal - ∫ z, dualTilt c f lam z.1 z.2 ∂γ

/-- Dual function `\varphi^*(\lambda)` defined as the infimum of `dualObj` over admissible
initial-state-preserving couplings `\gamma \in \mathcal{U}(\mu_1)` with finite relative entropy. -/
@[expose] noncomputable def dualValue (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ γ ∈ initPreservingPlans initState μ₁,
    klDiv γ (μ₁.prod μ₂) ≠ ∞ ∧ Integrable (fun z : 𝒳 × 𝒳 ↦ dualTilt c f lam z.1 z.2) γ ∧
    v = dualObj μ₁ μ₂ c f ε lam γ}

/-- Conditional normalizing constant `Z_{\lambda,\varepsilon}(x) = \int \mathbf{1}_{\{y_0 = x_0\}}
\exp(\varepsilon^{-1} \ell_0^\lambda(x, y)) \, d\mu_2(y)`. -/
@[expose] noncomputable def condPartition (initState : 𝒳 → 𝒳₀) (μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) (x : 𝒳) : ℝ :=
  ∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
    (fun y' ↦ Real.exp (ε⁻¹ * dualTilt c f lam x y'))) y ∂μ₂

/-- Regularized log moment generating function `B_{\lambda,\varepsilon}(x) = \varepsilon \log
Z_{\lambda,\varepsilon}(x)`. -/
@[expose] noncomputable def regLogMGF (initState : 𝒳 → 𝒳₀) (μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) (x : 𝒳) : ℝ :=
  ε * Real.log (condPartition initState μ₂ c f ε lam x)

/-- Optimal conditional log-likelihood ratio
`L^\lambda(x, y) = \varepsilon^{-1}(\ell_0^\lambda(x, y) - B_{\lambda,\varepsilon}(x))`. -/
@[expose] noncomputable def gibbsLogRatio (initState : 𝒳 → 𝒳₀) (μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) (x y : 𝒳) : ℝ :=
  ε⁻¹ * (dualTilt c f lam x y - regLogMGF initState μ₂ c f ε lam x)

/-- Gibbs-tilted optimal coupling `\pi^\lambda` with Radon–Nikodym density
`\mathbf{1}_{\{y_0 = x_0\}} \exp(L^\lambda(x, y))` with respect to `\mu_1 \otimes \mu_2`. -/
@[expose] noncomputable def gibbsCoupling (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳)
    (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) : Measure (𝒳 × 𝒳) :=
  (μ₁.prod μ₂).withDensity fun z : 𝒳 × 𝒳 ↦
    ENNReal.ofReal ({p : 𝒳 × 𝒳 | initState p.2 = initState p.1}.indicator
      (fun p ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.1 p.2)) z)

/-- Importance sampling weight `w^\lambda(y) = \int \mathbf{1}_{\{x_0 = y_0\}}
\exp(L^\lambda(x, y)) \, d\mu_1(x)`. -/
@[expose] noncomputable def importanceWeight (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳)
    (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) (y : 𝒳) : ℝ :=
  ∫ x, ({x' : 𝒳 | initState x' = initState y}.indicator
    (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) x ∂μ₁

/-- Second marginal `\mu^\lambda = \mu_2.\mathrm{withDensity}(w^\lambda)` of the optimal coupling
`\pi^\lambda`. -/
@[expose] noncomputable def gibbsMarginal (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳)
    (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) : Measure 𝒳 :=
  μ₂.withDensity fun y ↦ ENNReal.ofReal (importanceWeight initState μ₁ μ₂ c f ε lam y)

/-- Rescaled dual function `\mathcal{J}(\zeta) = -\varepsilon^{-1} \varphi^*(\varepsilon \zeta)`
in the natural exponential-family parameterization `\zeta = \varepsilon^{-1} \lambda`. -/
@[expose] noncomputable def rescaledDual (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (zeta : Fin A → ℝ) : ℝ :=
  -ε⁻¹ * dualValue initState μ₁ μ₂ c f ε (fun a ↦ ε * zeta a)

/-- Standing regularity and compatibility conditions for MCOT-C: `\varepsilon > 0`, `\mu_1` and
`\mu_2` are probability measures, `initState`, `c`, and `f` are measurable and bounded (reflecting
compactly supported `\mu_1, \mu_2` with continuous `c, f`), and `\mu_1`-almost every `x` has
positive `\mu_2`-mass in its initial-state fiber `{y | y_0 = x_0}` (guaranteed whenever any
finite-KL initial-preserving coupling exists). -/
structure MCOTRegularity (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) : Prop where
  eps_pos : 0 < ε
  prob_fst : IsProbabilityMeasure μ₁
  prob_snd : IsProbabilityMeasure μ₂
  meas_init : Measurable initState
  meas_fiber : ∀ x₀ : 𝒳₀, MeasurableSet {y : 𝒳 | initState y = x₀}
  meas_eq_init : MeasurableSet {p : 𝒳 × 𝒳 | initState p.1 = initState p.2}
  meas_cost : Measurable c
  cost_nonneg : ∀ z, 0 ≤ c z
  cost_bdd : ∃ M_c : ℝ, 0 ≤ M_c ∧ ∀ z, c z ≤ M_c
  meas_feat : Measurable f
  feat_bdd : ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ x a, |f x a| ≤ M_f
  ae_fiber_pos : ∀ᵐ x ∂μ₁, 0 < μ₂.real {y | initState y = initState x}

/-- Perturbation (Slater) feasibility condition: there exist `r_0 > 0` and an admissible coupling
`\gamma_0 \in \mathcal{U}(\mu_1)` with finite relative entropy whose second marginal satisfies
`\int f^{(a)} \, d(\gamma_0)_2 \le -r_0` for every `a : Fin A`. -/
@[expose] def SlaterFeasible (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) : Prop :=
  ∃ (r₀ : ℝ) (γ₀ : Measure (𝒳 × 𝒳)), 0 < r₀ ∧
    γ₀ ∈ initPreservingPlans initState μ₁ ∧
    klDiv γ₀ (μ₁.prod μ₂) ≠ ∞ ∧
    Integrable c γ₀ ∧
    γ₀.snd ∈ perturbedMomentSet f (fun _ ↦ -r₀)

/-- Conditional feature-covariance non-degeneracy: for every `\zeta \in \mathbb{R}_{\ge 0}^A` and
nonzero direction `v \ne 0`, the `\mu_1`-averaged conditional variance of `\langle v, f(Y) \rangle`
given `X` under `\pi^{\varepsilon \zeta}` is strictly positive. -/
@[expose] def CovNonDegenerate (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) : Prop :=
  ∀ (zeta : Fin A → ℝ), (∀ a, 0 ≤ zeta a) → ∀ (v : Fin A → ℝ), v ≠ 0 →
    0 < ∫ x, (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
      (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * zeta a) x y') *
        (∑ a, v a * f y' a) ^ 2)) y ∂μ₂ -
      (∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε (fun a ↦ ε * zeta a) x y') *
          (∑ a, v a * f y' a))) y ∂μ₂) ^ 2) ∂μ₁

end CoreDefs

section BasicAPI

variable {𝒳 𝒳₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳₀]
variable {A : ℕ}

theorem perturbedMomentSet_def (f : 𝒳 → Fin A → ℝ) (r : Fin A → ℝ) :
    perturbedMomentSet f r = {μ | IsProbabilityMeasure μ ∧
      ∀ a : Fin A, Integrable (fun x ↦ f x a) μ ∧ ∫ x, f x a ∂μ ≤ r a} := rfl

theorem momentSet_def (f : 𝒳 → Fin A → ℝ) :
    momentSet f = perturbedMomentSet f 0 := rfl

omit [MeasurableSpace 𝒳₀] in
theorem initPreservingPlans_def (initState : 𝒳 → 𝒳₀) (μ₁ : Measure 𝒳) :
    initPreservingPlans initState μ₁ =
      {γ | IsProbabilityMeasure γ ∧ γ.fst = μ₁ ∧
        γ {p : 𝒳 × 𝒳 | initState p.1 ≠ initState p.2} = 0} := rfl

omit [MeasurableSpace 𝒳₀] in
theorem primalObj_eq_of {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ} {ε : ℝ} {γ : Measure (𝒳 × 𝒳)}
    (hc : Integrable c γ) (hkl : klDiv γ (μ₁.prod μ₂) ≠ ∞) :
    primalObj μ₁ μ₂ c ε γ =
      ENNReal.ofReal (∫ z, c z ∂γ + ε * (klDiv γ (μ₁.prod μ₂)).toReal) := by
  unfold primalObj; simp [hc, hkl]

omit [MeasurableSpace 𝒳₀] in
theorem primalObj_eq_top {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ} {ε : ℝ} {γ : Measure (𝒳 × 𝒳)}
    (h : ¬ (Integrable c γ ∧ klDiv γ (μ₁.prod μ₂) ≠ ∞)) :
    primalObj μ₁ μ₂ c ε γ = ∞ := by
  unfold primalObj; simp [h]

omit [MeasurableSpace 𝒳] in
theorem dualTilt_def (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (lam : Fin A → ℝ) (x y : 𝒳) :
    dualTilt c f lam x y = -(∑ a : Fin A, lam a * f y a) - c (x, y) := rfl

omit [MeasurableSpace 𝒳₀] in
theorem dualObj_def (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ)
    (lam : Fin A → ℝ) (γ : Measure (𝒳 × 𝒳)) :
    dualObj μ₁ μ₂ c f ε lam γ =
      ε * (klDiv γ (μ₁.prod μ₂)).toReal - ∫ z, dualTilt c f lam z.1 z.2 ∂γ := rfl

omit [MeasurableSpace 𝒳₀] in
theorem dualValue_def (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) :
    dualValue initState μ₁ μ₂ c f ε lam = sInf {v : ℝ |
      ∃ γ ∈ initPreservingPlans initState μ₁, klDiv γ (μ₁.prod μ₂) ≠ ∞ ∧
        Integrable (fun z : 𝒳 × 𝒳 ↦ dualTilt c f lam z.1 z.2) γ ∧
        v = dualObj μ₁ μ₂ c f ε lam γ} := rfl

omit [MeasurableSpace 𝒳₀] in
theorem condPartition_def (initState : 𝒳 → 𝒳₀) (μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) (x : 𝒳) :
    condPartition initState μ₂ c f ε lam x = ∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
      (fun y' ↦ Real.exp (ε⁻¹ * dualTilt c f lam x y'))) y ∂μ₂ := rfl

omit [MeasurableSpace 𝒳₀] in
theorem regLogMGF_def (initState : 𝒳 → 𝒳₀) (μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) (x : 𝒳) :
    regLogMGF initState μ₂ c f ε lam x =
      ε * Real.log (condPartition initState μ₂ c f ε lam x) := rfl

omit [MeasurableSpace 𝒳₀] in
theorem gibbsLogRatio_def (initState : 𝒳 → 𝒳₀) (μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) (x y : 𝒳) :
    gibbsLogRatio initState μ₂ c f ε lam x y =
      ε⁻¹ * (dualTilt c f lam x y - regLogMGF initState μ₂ c f ε lam x) := rfl

omit [MeasurableSpace 𝒳₀] in
theorem gibbsCoupling_def (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) :
    gibbsCoupling initState μ₁ μ₂ c f ε lam = (μ₁.prod μ₂).withDensity fun z : 𝒳 × 𝒳 ↦
      ENNReal.ofReal ({p : 𝒳 × 𝒳 | initState p.2 = initState p.1}.indicator
        (fun p ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam p.1 p.2)) z) := rfl

omit [MeasurableSpace 𝒳₀] in
theorem importanceWeight_def (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) (y : 𝒳) :
    importanceWeight initState μ₁ μ₂ c f ε lam y = ∫ x, ({x' : 𝒳 |
      initState x' = initState y}.indicator
      (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) x ∂μ₁ := rfl

omit [MeasurableSpace 𝒳₀] in
theorem gibbsMarginal_def (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (lam : Fin A → ℝ) :
    gibbsMarginal initState μ₁ μ₂ c f ε lam = μ₂.withDensity fun y ↦
      ENNReal.ofReal (importanceWeight initState μ₁ μ₂ c f ε lam y) := rfl

omit [MeasurableSpace 𝒳₀] in
theorem rescaledDual_def (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (zeta : Fin A → ℝ) :
    rescaledDual initState μ₁ μ₂ c f ε zeta =
      -ε⁻¹ * dualValue initState μ₁ μ₂ c f ε (fun a ↦ ε * zeta a) := rfl

omit [MeasurableSpace 𝒳] in
theorem dualTilt_rescaled (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ) (hε : ε ≠ 0)
    (zeta : Fin A → ℝ) (x y : 𝒳) :
    ε⁻¹ * dualTilt c f (fun a ↦ ε * zeta a) x y =
      -(∑ a : Fin A, zeta a * f y a) - ε⁻¹ * c (x, y) := by
  simp only [dualTilt_def]
  have hsum : ∑ a : Fin A, ε * zeta a * f y a = ε * ∑ a : Fin A, zeta a * f y a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hsum]
  field_simp [hε]

theorem dualTilt_measurable {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ}
    (hc : Measurable c) (hf : Measurable f) (lam : Fin A → ℝ) :
    Measurable (fun z : 𝒳 × 𝒳 ↦ dualTilt c f lam z.1 z.2) := by
  unfold dualTilt
  have hsum : Measurable (fun z : 𝒳 × 𝒳 ↦ ∑ a : Fin A, lam a * f z.2 a) := by
    refine Finset.measurable_sum Finset.univ fun a _ ↦ ?_
    exact measurable_const.mul ((measurable_pi_apply a).comp (hf.comp measurable_snd))
  exact hsum.neg.sub hc

omit [MeasurableSpace 𝒳] in
theorem dualTilt_abs_le {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) {M_c M_f : ℝ} (hc : ∀ z, c z ≤ M_c) (hf : ∀ x a, |f x a| ≤ M_f)
    (lam : Fin A → ℝ) (x y : 𝒳) :
    |dualTilt c f lam x y| ≤ (∑ a : Fin A, |lam a|) * M_f + M_c := by
  unfold dualTilt
  have h1 : |-(∑ a : Fin A, lam a * f y a) - c (x, y)| ≤
      |∑ a : Fin A, lam a * f y a| + |c (x, y)| := by
    simpa [sub_eq_add_neg] using abs_add_le (-(∑ a : Fin A, lam a * f y a)) (-c (x, y))
  have h2 : |∑ a : Fin A, lam a * f y a| ≤ (∑ a : Fin A, |lam a|) * M_f := by
    calc |∑ a : Fin A, lam a * f y a|
        ≤ ∑ a : Fin A, |lam a * f y a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin A, |lam a| * |f y a| := by simp [abs_mul]
      _ ≤ ∑ a : Fin A, |lam a| * M_f := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hf y a) (abs_nonneg _)
      _ = (∑ a : Fin A, |lam a|) * M_f := by rw [Finset.sum_mul]
  have h3 : |c (x, y)| ≤ M_c := by
    rw [abs_of_nonneg (hc0 (x, y))]
    exact hc (x, y)
  linarith

theorem dualTilt_integrable {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) (hc_meas : Measurable c) {M_c M_f : ℝ}
    (hc : ∀ z, c z ≤ M_c) (hf_meas : Measurable f) (hf : ∀ x a, |f x a| ≤ M_f)
    (lam : Fin A → ℝ) (γ : Measure (𝒳 × 𝒳)) [IsFiniteMeasure γ] :
    Integrable (fun z : 𝒳 × 𝒳 ↦ dualTilt c f lam z.1 z.2) γ := by
  refine Integrable.of_bound (dualTilt_measurable hc_meas hf_meas lam).aestronglyMeasurable
    ((∑ a : Fin A, |lam a|) * M_f + M_c) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact dualTilt_abs_le hc0 hc hf lam z.1 z.2

lemma condPartition_pos {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) {x : 𝒳}
    (hx : 0 < μ₂.real {y' | initState y' = initState x}) :
    0 < condPartition initState μ₂ c f ε lam x := by
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  obtain ⟨M_c, _, hMc⟩ := hreg.cost_bdd
  obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd
  let B : ℝ := ε⁻¹ * ((∑ a : Fin A, |lam a|) * M_f + M_c)
  have hs_meas : MeasurableSet {y' : 𝒳 | initState y' = initState x} :=
    hreg.meas_fiber (initState x)
  have h_lower : ∀ y, ({y' : 𝒳 | initState y' = initState x}.indicator
      (fun _ ↦ Real.exp (-B))) y ≤
      ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (ε⁻¹ * dualTilt c f lam x y'))) y := by
    intro y
    by_cases hy : initState y = initState x
    · simp only [Set.mem_ofPred_eq, hy, Set.indicator_of_mem, Real.exp_le_exp]
      have habs := dualTilt_abs_le hreg.cost_nonneg hMc hMf lam x y
      have hneg : -((∑ a : Fin A, |lam a|) * M_f + M_c) ≤ dualTilt c f lam x y :=
        (abs_le.mp habs).1
      have hε : 0 ≤ ε⁻¹ := inv_nonneg.mpr hreg.eps_pos.le
      calc -B = ε⁻¹ * -((∑ a : Fin A, |lam a|) * M_f + M_c) := by simp [B]; ring
        _ ≤ ε⁻¹ * dualTilt c f lam x y := mul_le_mul_of_nonneg_left hneg hε
    · simp [hy]
  have hint_rhs : Integrable ({y' : 𝒳 | initState y' = initState x}.indicator
      (fun y' ↦ Real.exp (ε⁻¹ * dualTilt c f lam x y'))) μ₂ := by
    refine Integrable.indicator ?_ hs_meas
    refine Integrable.of_bound ?_ (Real.exp B) ?_
    · exact ((measurable_const.mul ((dualTilt_measurable hreg.meas_cost hreg.meas_feat lam).comp
        (measurable_const.prodMk measurable_id))).exp).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have habs := dualTilt_abs_le hreg.cost_nonneg hMc hMf lam x y
      have hpos := (abs_le.mp habs).2
      exact mul_le_mul_of_nonneg_left hpos (inv_nonneg.mpr hreg.eps_pos.le)
  have hint_lhs : Integrable ({y' : 𝒳 | initState y' = initState x}.indicator
      (fun _ ↦ Real.exp (-B))) μ₂ :=
    (integrable_const (Real.exp (-B))).indicator hs_meas
  have hle := integral_mono hint_lhs hint_rhs h_lower
  rw [integral_indicator hs_meas, setIntegral_const, smul_eq_mul] at hle
  have hpos_lhs : 0 < μ₂.real {y' : 𝒳 | initState y' = initState x} * Real.exp (-B) :=
    mul_pos hx (Real.exp_pos _)
  exact lt_of_lt_of_le hpos_lhs hle

theorem condPartition_bounds {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) (x : 𝒳) :
    let B : ℝ := ε⁻¹ * ((∑ a : Fin A, |lam a|) * hreg.feat_bdd.choose + hreg.cost_bdd.choose)
    0 ≤ B ∧ Real.exp (-B) * μ₂.real {y' : 𝒳 | initState y' = initState x} ≤
      condPartition initState μ₂ c f ε lam x ∧
      condPartition initState μ₂ c f ε lam x ≤ Real.exp B := by
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  have hMc0 := hreg.cost_bdd.choose_spec.1
  have hMc := hreg.cost_bdd.choose_spec.2
  have hMf0 := hreg.feat_bdd.choose_spec.1
  have hMf := hreg.feat_bdd.choose_spec.2
  set M_c := hreg.cost_bdd.choose
  set M_f := hreg.feat_bdd.choose
  dsimp only
  set B : ℝ := ε⁻¹ * ((∑ a : Fin A, |lam a|) * M_f + M_c)
  have hB0 : 0 ≤ B :=
    mul_nonneg (inv_nonneg.mpr hreg.eps_pos.le)
      (add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hMf0) hMc0)
  refine ⟨hB0, ?_, ?_⟩
  · have hs_meas : MeasurableSet {y' : 𝒳 | initState y' = initState x} :=
      hreg.meas_fiber (initState x)
    have hint_rhs : Integrable ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (ε⁻¹ * dualTilt c f lam x y'))) μ₂ := by
      refine Integrable.indicator ?_ hs_meas
      refine Integrable.of_bound ?_ (Real.exp B) ?_
      · exact ((measurable_const.mul ((dualTilt_measurable hreg.meas_cost hreg.meas_feat lam).comp
          (measurable_const.prodMk measurable_id))).exp).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left
          (abs_le.mp (dualTilt_abs_le hreg.cost_nonneg hMc hMf lam x y)).2
          (inv_nonneg.mpr hreg.eps_pos.le)
    have hle := integral_mono ((integrable_const (Real.exp (-B))).indicator hs_meas) hint_rhs
      (fun y ↦ by
        by_cases hy : initState y = initState x
        · simp only [Set.mem_ofPred_eq, hy, Set.indicator_of_mem, Real.exp_le_exp]
          have hneg := (abs_le.mp (dualTilt_abs_le hreg.cost_nonneg hMc hMf lam x y)).1
          calc -B = ε⁻¹ * -((∑ a : Fin A, |lam a|) * M_f + M_c) := by simp [B]; ring
            _ ≤ ε⁻¹ * dualTilt c f lam x y :=
              mul_le_mul_of_nonneg_left hneg (inv_nonneg.mpr hreg.eps_pos.le)
        · simp [hy])
    rw [integral_indicator hs_meas, setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  · have hs_meas : MeasurableSet {y' : 𝒳 | initState y' = initState x} :=
      hreg.meas_fiber (initState x)
    have hint_lhs : Integrable ({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (ε⁻¹ * dualTilt c f lam x y'))) μ₂ := by
      refine Integrable.indicator ?_ hs_meas
      refine Integrable.of_bound ?_ (Real.exp B) ?_
      · exact ((measurable_const.mul ((dualTilt_measurable hreg.meas_cost hreg.meas_feat lam).comp
          (measurable_const.prodMk measurable_id))).exp).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left
          (abs_le.mp (dualTilt_abs_le hreg.cost_nonneg hMc hMf lam x y)).2
          (inv_nonneg.mpr hreg.eps_pos.le)
    have hle := integral_mono hint_lhs (integrable_const (Real.exp B)) (fun y ↦ by
      by_cases hy : initState y = initState x
      · simp only [Set.mem_ofPred_eq, hy, Set.indicator_of_mem, Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left
          (abs_le.mp (dualTilt_abs_le hreg.cost_nonneg hMc hMf lam x y)).2
          (inv_nonneg.mpr hreg.eps_pos.le)
      · simp only [Set.mem_ofPred_eq, hy, not_false_eq_true, Set.indicator_of_notMem]
        exact (Real.exp_pos B).le)
    simpa [condPartition] using hle

omit [MeasurableSpace 𝒳₀] in
private lemma meas_eq_init_swap {initState : 𝒳 → 𝒳₀}
    (h : MeasurableSet {p : 𝒳 × 𝒳 | initState p.1 = initState p.2}) :
    MeasurableSet {p : 𝒳 × 𝒳 | initState p.2 = initState p.1} := by
  have hswap : {p : 𝒳 × 𝒳 | initState p.2 = initState p.1} =
      Prod.swap ⁻¹' {p : 𝒳 × 𝒳 | initState p.1 = initState p.2} := by
    ext p; simp [eq_comm]
  rw [hswap]
  exact h.preimage measurable_swap

theorem condPartition_measurable {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) :
    Measurable (condPartition initState μ₂ c f ε lam) := by
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  unfold condPartition
  have hset : MeasurableSet {p : 𝒳 × 𝒳 | initState p.2 = initState p.1} :=
    meas_eq_init_swap hreg.meas_eq_init
  have h_meas : Measurable (fun p : 𝒳 × 𝒳 ↦ ({y' : 𝒳 | initState y' = initState p.1}.indicator
      (fun y' ↦ Real.exp (ε⁻¹ * dualTilt c f lam p.1 y'))) p.2) := by
    have h_ind : (fun p : 𝒳 × 𝒳 ↦ ({y' : 𝒳 | initState y' = initState p.1}.indicator
        (fun y' ↦ Real.exp (ε⁻¹ * dualTilt c f lam p.1 y'))) p.2) =
        {p : 𝒳 × 𝒳 | initState p.2 = initState p.1}.indicator
          (fun p : 𝒳 × 𝒳 ↦ Real.exp (ε⁻¹ * dualTilt c f lam p.1 p.2)) := by
      ext p
      by_cases hp : initState p.2 = initState p.1 <;> simp [Set.mem_ofPred_eq, hp]
    rw [h_ind]
    have h_exp : Measurable
        (fun p : 𝒳 × 𝒳 ↦ Real.exp (ε⁻¹ * dualTilt c f lam p.1 p.2)) :=
      (measurable_const.mul (dualTilt_measurable hreg.meas_cost hreg.meas_feat lam)).exp
    exact h_exp.indicator hset
  exact h_meas.stronglyMeasurable.integral_prod_right'.measurable

theorem regLogMGF_measurable {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) :
    Measurable (regLogMGF initState μ₂ c f ε lam) :=
  measurable_const.mul ((condPartition_measurable hreg lam).log)

theorem gibbsLogRatio_measurable {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) :
    Measurable (fun z : 𝒳 × 𝒳 ↦ gibbsLogRatio initState μ₂ c f ε lam z.1 z.2) := by
  unfold gibbsLogRatio
  exact measurable_const.mul ((dualTilt_measurable hreg.meas_cost hreg.meas_feat lam).sub
    ((regLogMGF_measurable hreg lam).comp measurable_fst))

/-- Fiber normalization: for any `x` with positive `\mu_2`-fiber mass,
`\int \mathbf{1}_{\{y_0 = x_0\}} \exp(L^\lambda(x, y)) \, d\mu_2(y) = 1`. -/
theorem integral_exp_gibbsLogRatio_eq_one {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) {x : 𝒳}
    (hx : 0 < μ₂.real {y' | initState y' = initState x}) :
    ∫ y, ({y' : 𝒳 | initState y' = initState x}.indicator
      (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y'))) y ∂μ₂ = 1 := by
  have hε : ε ≠ 0 := hreg.eps_pos.ne'
  have hZpos : 0 < condPartition initState μ₂ c f ε lam x :=
    condPartition_pos hreg lam hx
  have h_eq : ∀ y, ({y' : 𝒳 | initState y' = initState x}.indicator
      (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y'))) y =
      (condPartition initState μ₂ c f ε lam x)⁻¹ *
        ({y' : 𝒳 | initState y' = initState x}.indicator
          (fun y' ↦ Real.exp (ε⁻¹ * dualTilt c f lam x y'))) y := by
    intro y
    by_cases hy : initState y = initState x
    · simp only [Set.mem_ofPred_eq, hy, Set.indicator_of_mem, gibbsLogRatio, regLogMGF]
      have harg : ε⁻¹ * (dualTilt c f lam x y -
          ε * Real.log (condPartition initState μ₂ c f ε lam x)) =
          ε⁻¹ * dualTilt c f lam x y - Real.log (condPartition initState μ₂ c f ε lam x) := by
        field_simp [hε]
      rw [harg, Real.exp_sub, Real.exp_log hZpos, div_eq_inv_mul]
    · simp [hy]
  simp_rw [h_eq]
  rw [integral_const_mul]
  change (condPartition initState μ₂ c f ε lam x)⁻¹ * condPartition initState μ₂ c f ε lam x = 1
  exact inv_mul_cancel₀ hZpos.ne'

private lemma gibbsIndicatorExp_measurable {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) :
    Measurable (fun p : 𝒳 × 𝒳 ↦
      ({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator
        (fun q ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2))) p) :=
  ((gibbsLogRatio_measurable hreg lam).exp).indicator (meas_eq_init_swap hreg.meas_eq_init)

private lemma lintegral_exp_gibbsLogRatio_eq_one {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) {x : 𝒳}
    (hx : 0 < μ₂.real {y' | initState y' = initState x}) :
    ∫⁻ y, ENNReal.ofReal
      (({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator
        (fun q ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2))) (x, y)) ∂μ₂ = 1 := by
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  have hmeas_g := gibbsIndicatorExp_measurable hreg lam
  have hrew : ∀ y, ENNReal.ofReal
      (({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator
        (fun q ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2))) (x, y)) =
      ENNReal.ofReal (({y' : 𝒳 | initState y' = initState x}.indicator
        (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y'))) y) := by
    intro y
    by_cases hy : initState y = initState x <;> simp [Set.mem_ofPred_eq, hy]
  simp_rw [hrew]
  have hnonneg : ∀ y, 0 ≤ ({y' : 𝒳 | initState y' = initState x}.indicator
      (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y'))) y := by
    intro y
    by_cases hy : initState y = initState x <;> simp [Set.mem_ofPred_eq, hy, (Real.exp_pos _).le]
  have hmeas_y : Measurable (fun y ↦ ({y' : 𝒳 | initState y' = initState x}.indicator
      (fun y' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x y'))) y) :=
    hmeas_g.comp (measurable_const.prodMk measurable_id)
  rw [← ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall hnonneg)]
  · rw [integral_exp_gibbsLogRatio_eq_one hreg lam hx, ENNReal.ofReal_one]
  · obtain ⟨M_c, _, hMc⟩ := hreg.cost_bdd
    obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd
    let C : ℝ := Real.exp (ε⁻¹ * ((∑ a : Fin A, |lam a|) * M_f + M_c -
      regLogMGF initState μ₂ c f ε lam x))
    refine Integrable.of_bound hmeas_y.aestronglyMeasurable C ?_
    filter_upwards with y
    by_cases hy : initState y = initState x
    · simp only [Set.mem_ofPred_eq, hy, Set.indicator_of_mem, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), C, Real.exp_le_exp, gibbsLogRatio]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hreg.eps_pos.le)
      linarith [(abs_le.mp (dualTilt_abs_le hreg.cost_nonneg hMc hMf lam x y)).2]
    · simp [Set.mem_ofPred_eq, hy, C, (Real.exp_pos _).le]

/-- The Gibbs coupling `\pi^\lambda` is a probability measure on `𝒳 × 𝒳`. -/
theorem gibbsCoupling_isProbabilityMeasure {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) :
    IsProbabilityMeasure (gibbsCoupling initState μ₁ μ₂ c f ε lam) := by
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  refine ⟨?_⟩
  unfold gibbsCoupling
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hmeas_g := gibbsIndicatorExp_measurable hreg lam
  rw [lintegral_prod (fun z : 𝒳 × 𝒳 ↦ ENNReal.ofReal
      (({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator
        (fun q ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2))) z))
      (ENNReal.measurable_ofReal.comp hmeas_g).aemeasurable]
  have h_inner : (fun x ↦ ∫⁻ y, ENNReal.ofReal
      (({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator
        (fun q ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2))) (x, y)) ∂μ₂) =ᵐ[μ₁]
      fun _ ↦ 1 :=
    hreg.ae_fiber_pos.mono fun x hx ↦ lintegral_exp_gibbsLogRatio_eq_one hreg lam hx
  rw [lintegral_congr_ae h_inner]
  simp

/-- The Gibbs coupling `\pi^\lambda` has first marginal `\mu_1` and belongs to
`\mathcal{U}(\mu_1)`. -/
theorem gibbsCoupling_mem_initPreservingPlans {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) :
    gibbsCoupling initState μ₁ μ₂ c f ε lam ∈ initPreservingPlans initState μ₁ := by
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  have : IsProbabilityMeasure (gibbsCoupling initState μ₁ μ₂ c f ε lam) :=
    gibbsCoupling_isProbabilityMeasure hreg lam
  refine ⟨inferInstance, ?_, ?_⟩
  · ext S hS
    rw [Measure.fst_apply hS]
    unfold gibbsCoupling
    have hpre : (Prod.fst ⁻¹' S : Set (𝒳 × 𝒳)) = S ×ˢ Set.univ := by
      ext p; simp
    rw [hpre, withDensity_apply _ (hS.prod MeasurableSet.univ)]
    have hmeas_g := gibbsIndicatorExp_measurable hreg lam
    rw [← lintegral_indicator (hS.prod MeasurableSet.univ),
      lintegral_prod (fun z : 𝒳 × 𝒳 ↦ (S ×ˢ Set.univ).indicator (fun w : 𝒳 × 𝒳 ↦
        ENNReal.ofReal (({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator
          (fun q ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2))) w)) z)
        ((ENNReal.measurable_ofReal.comp hmeas_g).indicator
          (hS.prod MeasurableSet.univ)).aemeasurable]
    have h_inner : (fun x ↦ ∫⁻ y, (S ×ˢ Set.univ).indicator (fun z : 𝒳 × 𝒳 ↦ ENNReal.ofReal
        (({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator
          (fun q ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2))) z)) (x, y) ∂μ₂) =ᵐ[μ₁]
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      filter_upwards [hreg.ae_fiber_pos] with x hx
      by_cases hxS : x ∈ S
      · have hmem : ∀ y, (x, y) ∈ S ×ˢ (Set.univ : Set 𝒳) := fun y ↦ ⟨hxS, Set.mem_univ y⟩
        simp only [hxS, Set.indicator_of_mem, hmem]
        exact lintegral_exp_gibbsLogRatio_eq_one hreg lam hx
      · have hnmem : ∀ y, (x, y) ∉ S ×ˢ (Set.univ : Set 𝒳) := fun y h ↦ hxS h.1
        simp [hxS, hnmem]
    rw [lintegral_congr_ae h_inner, lintegral_indicator hS, lintegral_const, one_mul,
      Measure.restrict_apply_univ]
  · have hneq : MeasurableSet {p : 𝒳 × 𝒳 | initState p.1 ≠ initState p.2} :=
      hreg.meas_eq_init.compl
    unfold gibbsCoupling
    rw [withDensity_apply _ hneq]
    have hzero : ∀ p ∈ {p : 𝒳 × 𝒳 | initState p.1 ≠ initState p.2},
        ENNReal.ofReal (({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator
          (fun q ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2))) p) = 0 := by
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      have hp' : initState p.2 ≠ initState p.1 := Ne.symm hp
      simp [Set.mem_ofPred_eq, hp']
    rw [setLIntegral_congr_fun hneq hzero]
    simp

/-- The second marginal of `\pi^\lambda` equals
`\mu^\lambda = \mu_2.\mathrm{withDensity}(w^\lambda)` (`main.tex`, Eq. (14)). -/
theorem gibbsCoupling_snd_eq_gibbsMarginal {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) :
    (gibbsCoupling initState μ₁ μ₂ c f ε lam).snd =
      gibbsMarginal initState μ₁ μ₂ c f ε lam := by
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  have hmeas_g := gibbsIndicatorExp_measurable hreg lam
  ext T hT
  rw [Measure.snd_apply hT]
  unfold gibbsCoupling gibbsMarginal
  have hpre : (Prod.snd ⁻¹' T : Set (𝒳 × 𝒳)) = Set.univ ×ˢ T := by
    ext p; simp
  rw [hpre, withDensity_apply _ (MeasurableSet.univ.prod hT), withDensity_apply _ hT]
  rw [← lintegral_indicator (MeasurableSet.univ.prod hT),
    lintegral_prod_symm (fun a : 𝒳 × 𝒳 ↦ (Set.univ ×ˢ T).indicator (fun z : 𝒳 × 𝒳 ↦
      ENNReal.ofReal (({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator
        (fun q ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2))) z)) a)
      ((ENNReal.measurable_ofReal.comp hmeas_g).indicator
        (MeasurableSet.univ.prod hT)).aemeasurable,
    ← lintegral_indicator hT]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ T
  · have hmem : ∀ x, (x, y) ∈ (Set.univ : Set 𝒳) ×ˢ T := fun x ↦ ⟨Set.mem_univ x, hy⟩
    simp only [hy, Set.indicator_of_mem, hmem]
    have hrew : ∀ x, ENNReal.ofReal
        (({q : 𝒳 × 𝒳 | initState q.2 = initState q.1}.indicator
          (fun q ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam q.1 q.2))) (x, y)) =
        ENNReal.ofReal (({x' : 𝒳 | initState x' = initState y}.indicator
          (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) x) := by
      intro x
      by_cases hx : initState x = initState y
      · simp [Set.mem_ofPred_eq, hx]
      · have hx' : initState y ≠ initState x := Ne.symm hx
        simp [Set.mem_ofPred_eq, hx, hx']
    simp_rw [hrew]
    by_cases hy0 : 0 < μ₂.real {y' : 𝒳 | initState y' = initState y}
    · have hnonneg : ∀ x, 0 ≤ ({x' : 𝒳 | initState x' = initState y}.indicator
          (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) x := by
        intro x
        by_cases hx : initState x = initState y
        · simp [Set.mem_ofPred_eq, hx, (Real.exp_pos _).le]
        · rw [Set.indicator_of_notMem hx]
      have hmeas_x : Measurable (fun x ↦ ({x' : 𝒳 | initState x' = initState y}.indicator
          (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) x) :=
        ((gibbsLogRatio_measurable hreg lam).comp
          (measurable_id.prodMk measurable_const)).exp.indicator (hreg.meas_fiber (initState y))
      rw [← ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall hnonneg)]
      · rfl
      · have hMc := hreg.cost_bdd.choose_spec.2
        have hMf := hreg.feat_bdd.choose_spec.2
        set M_c := hreg.cost_bdd.choose
        set M_f := hreg.feat_bdd.choose
        set B : ℝ := ε⁻¹ * ((∑ a : Fin A, |lam a|) * M_f + M_c)
        have hZ_lower_x : ∀ x, initState x = initState y →
            Real.exp (-B) * μ₂.real {y' : 𝒳 | initState y' = initState y} ≤
              condPartition initState μ₂ c f ε lam x := by
          intro x hx
          have hlow := (condPartition_bounds hreg lam x).2.1
          rw [hx] at hlow
          exact hlow
        let C : ℝ := Real.exp B / (Real.exp (-B) * μ₂.real {y' : 𝒳 | initState y' = initState y})
        refine Integrable.of_bound hmeas_x.aestronglyMeasurable C ?_
        filter_upwards with x
        by_cases hx : initState x = initState y
        · simp only [Set.mem_ofPred_eq, hx, Set.indicator_of_mem, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), gibbsLogRatio, regLogMGF]
          have hZpos : 0 < condPartition initState μ₂ c f ε lam x :=
            condPartition_pos hreg lam (by simpa [hx] using hy0)
          have harg : ε⁻¹ * (dualTilt c f lam x y -
              ε * Real.log (condPartition initState μ₂ c f ε lam x)) =
              ε⁻¹ * dualTilt c f lam x y - Real.log (condPartition initState μ₂ c f ε lam x) := by
            have hε : ε ≠ 0 := hreg.eps_pos.ne'
            field_simp [hε]
          rw [harg, Real.exp_sub, Real.exp_log hZpos]
          refine div_le_div₀ (Real.exp_pos _).le ?_
            (mul_pos (Real.exp_pos _) hy0) (hZ_lower_x x hx)
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left
            (abs_le.mp (dualTilt_abs_le hreg.cost_nonneg hMc hMf lam x y)).2
            (inv_nonneg.mpr hreg.eps_pos.le)
        · have hC0 : 0 ≤ C := div_nonneg (Real.exp_pos _).le
            (mul_nonneg (Real.exp_pos _).le hy0.le)
          rw [Set.indicator_of_notMem hx, Real.norm_eq_abs, abs_zero]
          exact hC0
    · have hae_ne : ∀ᵐ x ∂μ₁, initState x ≠ initState y := by
        filter_upwards [hreg.ae_fiber_pos] with x hx heq
        exact hy0 (by simpa [heq] using hx)
      have hae_l0 : (fun x ↦ ENNReal.ofReal (({x' : 𝒳 | initState x' = initState y}.indicator
          (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) x)) =ᵐ[μ₁]
          fun _ ↦ 0 :=
        hae_ne.mono fun x hx ↦ by simp [Set.mem_ofPred_eq, hx]
      have hae_r0 : (fun x ↦ ({x' : 𝒳 | initState x' = initState y}.indicator
          (fun x' ↦ Real.exp (gibbsLogRatio initState μ₂ c f ε lam x' y))) x) =ᵐ[μ₁]
          fun _ ↦ 0 :=
        hae_ne.mono fun x hx ↦ by simp [Set.mem_ofPred_eq, hx]
      rw [lintegral_congr_ae hae_l0, lintegral_zero]
      change 0 = ENNReal.ofReal (importanceWeight initState μ₁ μ₂ c f ε lam y)
      rw [importanceWeight_def, integral_congr_ae hae_r0, integral_zero, ENNReal.ofReal_zero]
  · have hnmem : ∀ x, (x, y) ∉ (Set.univ : Set 𝒳) ×ˢ T := fun x h ↦ hy h.2
    simp [hy, hnmem]

theorem gibbsMarginal_isProbabilityMeasure {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε) (lam : Fin A → ℝ) :
    IsProbabilityMeasure (gibbsMarginal initState μ₁ μ₂ c f ε lam) := by
  have : IsProbabilityMeasure (gibbsCoupling initState μ₁ μ₂ c f ε lam) :=
    gibbsCoupling_isProbabilityMeasure hreg lam
  rw [← gibbsCoupling_snd_eq_gibbsMarginal hreg lam]
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance

end BasicAPI

end Papers.arxiv_2508_20059
