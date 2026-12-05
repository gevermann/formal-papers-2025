module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Gagnon,
   "Simple proof of robustness for Bayesian heavy-tailed linear regression models",
   arXiv:2501.06349, https://arxiv.org/abs/2501.06349.
   Original paper copyright (c) 2025 Philippe Gagnon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2501_06349.ErrorDensities

import PaperLib.Probability.Distributions.Scheffe

/-!
# General Framework for Heavy-Tailed Linear Regression Robustness (`arXiv:2501.06349`)

Formalization of the general linear-regression outlier-path setup, posterior model, properness
proposition, and space-decomposition reduction (Sections 2--4, `\label{eqn:linear_reg}`,
`\label{eqn:post}`, `\label{eqn:constant}`, `\label{prop:proper}`, `\label{Thm}`,
`\label{sec:proof}`) of Philippe Gagnon, *Simple proof of robustness for Bayesian heavy-tailed
linear regression models* (`arXiv:2501.06349`).

## Main declarations

* `ProbabilityTheory.linRegOutlierSet`, `ProbabilityTheory.linRegNonOutlierSet`,
  `ProbabilityTheory.IsLinRegOutlierPath`, `ProbabilityTheory.isLinRegOutlierPath_single`
* `ProbabilityTheory.linRegLikelihood`, `ProbabilityTheory.linRegLikelihoodOn`,
  `ProbabilityTheory.linRegUnnormIntegrand`, `ProbabilityTheory.linRegLimitUnnormIntegrand`,
  `ProbabilityTheory.linRegMarginal`, `ProbabilityTheory.linRegLimitMarginal`,
  `ProbabilityTheory.linRegPosteriorDensity`, `ProbabilityTheory.linRegLimitPosteriorDensity`,
  `ProbabilityTheory.linRegPosteriorMeasure`, `ProbabilityTheory.linRegLimitPosteriorMeasure`
* `ProbabilityTheory.HasLinRegPrior`, `ProbabilityTheory.hasLinRegPrior_iff`,
  `ProbabilityTheory.integrable_linRegUnnormIntegrand`,
  `ProbabilityTheory.linRegMarginal_pos`, `ProbabilityTheory.integrable_linRegLimitUnnormIntegrand`,
  `ProbabilityTheory.linRegLimitMarginal_pos`,
  `ProbabilityTheory.isProbabilityMeasure_linRegPosteriorMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_linRegLimitPosteriorMeasure`,
  `ProbabilityTheory.linReg_proper_of_hasLinRegPrior`
* `ProbabilityTheory.linRegGoodSet`, `ProbabilityTheory.measurableSet_linRegGoodSet`,
  `ProbabilityTheory.linRegGoodSet_compl_eq_iUnion`, `ProbabilityTheory.linRegRatioIntegrand`,
  `ProbabilityTheory.linRegI1`, `ProbabilityTheory.linRegI2`, `ProbabilityTheory.linRegI2_nonneg`,
  `ProbabilityTheory.linRegMarginal_div_prod_eq_I1_add_I2`,
  `ProbabilityTheory.tendsto_linRegI1_one`, `ProbabilityTheory.linRegI2_le_of_eventually`,
  `ProbabilityTheory.linReg_robustness_of_tendsto_I2_zero`,
  `ProbabilityTheory.tendsto_linRegI2_zero_of_empty_outlierSet`

## Source correspondence

* Sections 2--3 (`\label{eqn:linear_reg}`, `\label{eqn:post}`, `\label{eqn:constant}`):
  `linRegOutlierSet`, `linRegNonOutlierSet`, `IsLinRegOutlierPath`, `linRegLikelihood`,
  `linRegLikelihoodOn`, `linRegUnnormIntegrand`, `linRegLimitUnnormIntegrand`, `linRegMarginal`,
  `linRegLimitMarginal`, `linRegPosteriorDensity`, `linRegLimitPosteriorDensity`,
  `linRegPosteriorMeasure`, `linRegLimitPosteriorMeasure`.
* Section 3, Proposition 4 (`\label{prop:proper}`, general `HasLinRegPrior` form):
  `HasLinRegPrior`, `hasLinRegPrior_iff`, `integrable_linRegUnnormIntegrand`, `linRegMarginal_pos`,
  `integrable_linRegLimitUnnormIntegrand`, `linRegLimitMarginal_pos`,
  `isProbabilityMeasure_linRegPosteriorMeasure`, `isProbabilityMeasure_linRegLimitPosteriorMeasure`,
  `linReg_proper_of_hasLinRegPrior`.
* Sections 3--4, Theorem 1 (`\label{Thm}`, `\label{sec:proof}`, general reduction):
  `linRegGoodSet`, `linRegRatioIntegrand`, `linRegI1`, `linRegI2`,
  `linRegMarginal_div_prod_eq_I1_add_I2`, `tendsto_linRegI1_one`, `linRegI2_le_of_eventually`,
  `linReg_robustness_of_tendsto_I2_zero`, `tendsto_linRegI2_zero_of_empty_outlierSet`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2501_06349

/-! ### 1. Outlier Paths, Likelihoods, Marginals, and Posteriors -/

section OutlierPathsAndModels

/-- Index set of outlying observations `O := {i | 1 ≤ b i}`. -/
def linRegOutlierSet {n : ℕ} (b : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 1 ≤ b i

/-- Unfolding identity for `ProbabilityTheory.linRegOutlierSet`. -/
theorem linRegOutlierSet_def {n : ℕ} (b : Fin n → ℝ) :
    linRegOutlierSet b = Finset.univ.filter fun i ↦ 1 ≤ b i := rfl

/-- Membership characterization for `ProbabilityTheory.linRegOutlierSet`. -/
@[simp, grind =]
theorem mem_linRegOutlierSet {n : ℕ} {b : Fin n → ℝ} {i : Fin n} :
    i ∈ linRegOutlierSet b ↔ 1 ≤ b i := by simp [linRegOutlierSet_def]

/-- Every outlier index `i ∈ linRegOutlierSet b` satisfies `1 ≤ b i`. -/
theorem one_le_of_mem_linRegOutlierSet {n : ℕ} {b : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ linRegOutlierSet b) : 1 ≤ b i := mem_linRegOutlierSet.mp hi

/-- Index set of non-outlying observations `Oᶜ := Finset.univ \ linRegOutlierSet b`. -/
def linRegNonOutlierSet {n : ℕ} (b : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ \ linRegOutlierSet b

/-- Unfolding identity for `ProbabilityTheory.linRegNonOutlierSet`. -/
theorem linRegNonOutlierSet_def {n : ℕ} (b : Fin n → ℝ) :
    linRegNonOutlierSet b = Finset.univ \ linRegOutlierSet b := rfl

/-- Membership characterization for `ProbabilityTheory.linRegNonOutlierSet`. -/
@[simp, grind =]
theorem mem_linRegNonOutlierSet {n : ℕ} {b : Fin n → ℝ} {i : Fin n} :
    i ∈ linRegNonOutlierSet b ↔ b i < 1 := by simp [linRegNonOutlierSet_def]

/-- Linear-regression outlier path: `|y i ω| = a i + b i * ω` for `ω ≥ 0` with `a i > 0`,
`b i = 0` on non-outliers (constant in `ω`), and `1 ≤ b i` on outliers. -/
structure IsLinRegOutlierPath {n : ℕ} (a b : Fin n → ℝ) (y : Fin n → ℝ → ℝ) : Prop where
  /-- Positive intercept constants `a_i > 0`. -/
  a_pos : ∀ i, 0 < a i
  /-- Dichotomy between non-outliers (`b_i = 0`) and outliers (`b_i ≥ 1`). -/
  b_dichotomy : ∀ i, b i = 0 ∨ 1 ≤ b i
  /-- Non-outlying observations remain constant across `ω`. -/
  nonOutlier_const : ∀ i, b i = 0 → ∀ ω, y i ω = y i 0
  /-- Asymptotic magnitude path `|y_i(ω)| = a_i + b_i ω` for `ω ≥ 0`. -/
  abs_eq : ∀ i, ∀ ω, 0 ≤ ω → |y i ω| = a i + b i * ω

/-- Equivalent predicate form of `ProbabilityTheory.IsLinRegOutlierPath`. -/
theorem isLinRegOutlierPath_iff {n : ℕ} (a b : Fin n → ℝ) (y : Fin n → ℝ → ℝ) :
    IsLinRegOutlierPath a b y ↔ (∀ i, 0 < a i) ∧ (∀ i, b i = 0 ∨ 1 ≤ b i) ∧
      (∀ i, b i = 0 → ∀ ω, y i ω = y i 0) ∧ (∀ i, ∀ ω, 0 ≤ ω → |y i ω| = a i + b i * ω) :=
  ⟨fun h ↦ ⟨h.a_pos, h.b_dichotomy, h.nonOutlier_const, h.abs_eq⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Canonical single-outlier linear-regression path with `y_k(ω) = 1 + ω` and `y_i(ω) = 1`
for `i ≠ k`. -/
theorem isLinRegOutlierPath_single {n : ℕ} (k : Fin n) :
    IsLinRegOutlierPath (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ if i = k then 1 else 0)
      (fun i ω ↦ if i = k then 1 + ω else 1) :=
  ⟨fun _ ↦ by norm_num, fun i ↦ by by_cases h : i = k <;> simp [h],
    fun i hi ω ↦ by
      have hne : i ≠ k := fun heq ↦ by simp [heq] at hi
      simp [hne],
    fun i ω hω ↦ by
      by_cases h : i = k
      · simp [h]; linarith
      · simp [h]⟩

namespace IsLinRegOutlierPath

/-- Outside `linRegOutlierSet b`, the rate parameter `b i` vanishes. -/
theorem notMem_linRegOutlierSet_iff {n : ℕ} {a b : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) {i : Fin n} : i ∉ linRegOutlierSet b ↔ b i = 0 := by
  rw [mem_linRegOutlierSet]; rcases hy.b_dichotomy i with h0 | h1
  · simp [h0]
  · simp [h1, (lt_of_lt_of_le zero_lt_one h1).ne']

/-- Membership in `linRegNonOutlierSet b` is equivalent to `b i = 0`. -/
theorem mem_linRegNonOutlierSet_iff {n : ℕ} {a b : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) {i : Fin n} : i ∈ linRegNonOutlierSet b ↔ b i = 0 := by
  rw [linRegNonOutlierSet_def, Finset.mem_sdiff]; simpa using hy.notMem_linRegOutlierSet_iff

/-- Every non-outlying observation is constant in `ω`. -/
theorem nonOutlier_eq {n : ℕ} {a b : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) {i : Fin n} (hi : i ∉ linRegOutlierSet b) (ω : ℝ) :
    y i ω = y i 0 := hy.nonOutlier_const i (hy.notMem_linRegOutlierSet_iff.mp hi) ω

/-- For every outlier `i ∈ linRegOutlierSet b`, `|y i ω| → +∞` as `ω → +∞`. -/
theorem tendsto_abs_atTop {n : ℕ} {a b : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) {i : Fin n} (hi : i ∈ linRegOutlierSet b) :
    Tendsto (fun ω ↦ |y i ω|) atTop atTop := by
  have hbi : 1 ≤ b i := mem_linRegOutlierSet.mp hi
  have hai : 0 < a i := hy.a_pos i
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ω hω
  change ω ≤ |y i ω|; rw [hy.abs_eq i ω hω]; nlinarith

/-- For every outlier `i ∈ linRegOutlierSet b`, `|y i ω| ≤ 2 * b i * ω` eventually as `ω → +∞`. -/
theorem eventually_abs_le {n : ℕ} {a b : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) {i : Fin n} (hi : i ∈ linRegOutlierSet b) :
    ∀ᶠ ω in atTop, |y i ω| ≤ 2 * b i * ω := by
  have hbi : 1 ≤ b i := mem_linRegOutlierSet.mp hi
  filter_upwards [eventually_ge_atTop (max (a i) 0)] with ω hω
  rw [hy.abs_eq i ω (le_trans (le_max_right _ _) hω)]
  nlinarith [le_max_left (a i) 0, le_max_right (a i) 0]

end IsLinRegOutlierPath

/-- Linear-regression likelihood `∏ i, σ⁻¹ * f ((y i - x i ⬝ᵥ β) / σ)`. -/
def linRegLikelihood {n p : ℕ} (f : ℝ → ℝ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) (σ : ℝ) : ℝ := ∏ i : Fin n, σ⁻¹ * f ((y i - x i ⬝ᵥ β) / σ)

/-- Unfolding identity for `ProbabilityTheory.linRegLikelihood`. -/
theorem linRegLikelihood_def {n p : ℕ} (f : ℝ → ℝ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) (σ : ℝ) :
    linRegLikelihood f x y β σ = ∏ i : Fin n, σ⁻¹ * f ((y i - x i ⬝ᵥ β) / σ) := rfl

/-- Subset linear-regression likelihood `∏ i ∈ s, σ⁻¹ * f ((y i - x i ⬝ᵥ β) / σ)`. -/
def linRegLikelihoodOn {n p : ℕ} (f : ℝ → ℝ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (s : Finset (Fin n)) (β : Fin p → ℝ) (σ : ℝ) : ℝ :=
  ∏ i ∈ s, σ⁻¹ * f ((y i - x i ⬝ᵥ β) / σ)

/-- Unfolding identity for `ProbabilityTheory.linRegLikelihoodOn`. -/
theorem linRegLikelihoodOn_def {n p : ℕ} (f : ℝ → ℝ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (s : Finset (Fin n)) (β : Fin p → ℝ) (σ : ℝ) :
    linRegLikelihoodOn f x y s β σ = ∏ i ∈ s, σ⁻¹ * f ((y i - x i ⬝ᵥ β) / σ) := rfl

/-- On `Finset.univ`, `linRegLikelihoodOn` coincides with `linRegLikelihood`. -/
@[simp]
theorem linRegLikelihoodOn_univ {n p : ℕ} (f : ℝ → ℝ) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) (σ : ℝ) :
    linRegLikelihoodOn f x y Finset.univ β σ = linRegLikelihood f x y β σ := rfl

/-- Unnormalized joint posterior integrand on `(Fin p → ℝ) × ℝ`, vanishing for `σ ≤ 0`. -/
def linRegUnnormIntegrand {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (θ : (Fin p → ℝ) × ℝ) : ℝ :=
  if 0 < θ.2 then π θ * linRegLikelihood f x y θ.1 θ.2 else 0

/-- Unfolding identity for `ProbabilityTheory.linRegUnnormIntegrand`. -/
theorem linRegUnnormIntegrand_def {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (θ : (Fin p → ℝ) × ℝ) :
    linRegUnnormIntegrand π f x y θ =
      if 0 < θ.2 then π θ * linRegLikelihood f x y θ.1 θ.2 else 0 := rfl

/-- `ProbabilityTheory.linRegUnnormIntegrand` vanishes when `θ.2 ≤ 0`. -/
@[simp]
theorem linRegUnnormIntegrand_of_nonpos {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) {θ : (Fin p → ℝ) × ℝ} (hθ : θ.2 ≤ 0) :
    linRegUnnormIntegrand π f x y θ = 0 := by
  rw [linRegUnnormIntegrand_def, ite_eq_right (not_lt.mpr hθ)]

/-- Evaluation of `ProbabilityTheory.linRegUnnormIntegrand` for positive scale `0 < θ.2`. -/
theorem linRegUnnormIntegrand_of_pos {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) {θ : (Fin p → ℝ) × ℝ} (hθ : 0 < θ.2) :
    linRegUnnormIntegrand π f x y θ = π θ * linRegLikelihood f x y θ.1 θ.2 := by
  rw [linRegUnnormIntegrand_def, ite_eq_left hθ]

/-- Limiting unnormalized joint posterior integrand on `(Fin p → ℝ) × ℝ`. -/
def linRegLimitUnnormIntegrand {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (t : ErrorTailType) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (O : Finset (Fin n))
    (θ : (Fin p → ℝ) × ℝ) : ℝ := if 0 < θ.2 then
  π θ * (t.scaleFactor θ.2) ^ O.card * linRegLikelihoodOn f x y (Finset.univ \ O) θ.1 θ.2 else 0

/-- Unfolding identity for `ProbabilityTheory.linRegLimitUnnormIntegrand`. -/
theorem linRegLimitUnnormIntegrand_def {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (t : ErrorTailType) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (O : Finset (Fin n))
    (θ : (Fin p → ℝ) × ℝ) : linRegLimitUnnormIntegrand π f t x y O θ = if 0 < θ.2 then
    π θ * (t.scaleFactor θ.2) ^ O.card * linRegLikelihoodOn f x y (Finset.univ \ O) θ.1 θ.2
    else 0 := rfl

/-- `ProbabilityTheory.linRegLimitUnnormIntegrand` vanishes when `θ.2 ≤ 0`. -/
@[simp]
theorem linRegLimitUnnormIntegrand_of_nonpos {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (t : ErrorTailType) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (O : Finset (Fin n))
    {θ : (Fin p → ℝ) × ℝ} (hθ : θ.2 ≤ 0) : linRegLimitUnnormIntegrand π f t x y O θ = 0 := by
  rw [linRegLimitUnnormIntegrand_def, ite_eq_right (not_lt.mpr hθ)]

/-- Evaluation of `ProbabilityTheory.linRegLimitUnnormIntegrand` for positive scale `0 < θ.2`. -/
theorem linRegLimitUnnormIntegrand_of_pos {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (t : ErrorTailType) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (O : Finset (Fin n))
    {θ : (Fin p → ℝ) × ℝ} (hθ : 0 < θ.2) : linRegLimitUnnormIntegrand π f t x y O θ =
    π θ * (t.scaleFactor θ.2) ^ O.card * linRegLikelihoodOn f x y (Finset.univ \ O) θ.1 θ.2 := by
  rw [linRegLimitUnnormIntegrand_def, ite_eq_left hθ]

/-- Marginal normalizing constant `m(y) = ∫ θ, linRegUnnormIntegrand π f x y θ`. -/
def linRegMarginal {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ θ : (Fin p → ℝ) × ℝ, linRegUnnormIntegrand π f x y θ

/-- Unfolding identity for `ProbabilityTheory.linRegMarginal`. -/
theorem linRegMarginal_def {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    linRegMarginal π f x y = ∫ θ : (Fin p → ℝ) × ℝ, linRegUnnormIntegrand π f x y θ := rfl

/-- Limiting marginal normalizing constant `m(y_{Oᶜ})`. -/
def linRegLimitMarginal {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (t : ErrorTailType) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (O : Finset (Fin n)) : ℝ :=
  ∫ θ : (Fin p → ℝ) × ℝ, linRegLimitUnnormIntegrand π f t x y O θ

/-- Unfolding identity for `ProbabilityTheory.linRegLimitMarginal`. -/
theorem linRegLimitMarginal_def {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (t : ErrorTailType) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (O : Finset (Fin n)) :
    linRegLimitMarginal π f t x y O =
      ∫ θ : (Fin p → ℝ) × ℝ, linRegLimitUnnormIntegrand π f t x y O θ := rfl

/-- Normalized posterior density on `(Fin p → ℝ) × ℝ`. -/
def linRegPosteriorDensity {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (θ : (Fin p → ℝ) × ℝ) : ℝ :=
  linRegUnnormIntegrand π f x y θ / linRegMarginal π f x y

/-- Unfolding identity for `ProbabilityTheory.linRegPosteriorDensity`. -/
theorem linRegPosteriorDensity_def {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (θ : (Fin p → ℝ) × ℝ) :
    linRegPosteriorDensity π f x y θ = linRegUnnormIntegrand π f x y θ / linRegMarginal π f x y :=
  rfl

/-- Normalized limiting posterior density on `(Fin p → ℝ) × ℝ`. -/
def linRegLimitPosteriorDensity {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (t : ErrorTailType) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (O : Finset (Fin n))
    (θ : (Fin p → ℝ) × ℝ) : ℝ :=
  linRegLimitUnnormIntegrand π f t x y O θ / linRegLimitMarginal π f t x y O

/-- Unfolding identity for `ProbabilityTheory.linRegLimitPosteriorDensity`. -/
theorem linRegLimitPosteriorDensity_def {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (t : ErrorTailType) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (O : Finset (Fin n))
    (θ : (Fin p → ℝ) × ℝ) : linRegLimitPosteriorDensity π f t x y O θ =
    linRegLimitUnnormIntegrand π f t x y O θ / linRegLimitMarginal π f t x y O := rfl

/-- Joint posterior measure on `(Fin p → ℝ) × ℝ`. -/
def linRegPosteriorMeasure {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Measure ((Fin p → ℝ) × ℝ) :=
  volume.withDensity fun θ ↦ ENNReal.ofReal (linRegPosteriorDensity π f x y θ)

/-- Unfolding identity for `ProbabilityTheory.linRegPosteriorMeasure`. -/
theorem linRegPosteriorMeasure_def {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : linRegPosteriorMeasure π f x y =
    volume.withDensity fun θ ↦ ENNReal.ofReal (linRegPosteriorDensity π f x y θ) := rfl

/-- Limiting joint posterior measure on `(Fin p → ℝ) × ℝ`. -/
def linRegLimitPosteriorMeasure {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (t : ErrorTailType) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (O : Finset (Fin n)) :
    Measure ((Fin p → ℝ) × ℝ) :=
  volume.withDensity fun θ ↦ ENNReal.ofReal (linRegLimitPosteriorDensity π f t x y O θ)

/-- Unfolding identity for `ProbabilityTheory.linRegLimitPosteriorMeasure`. -/
theorem linRegLimitPosteriorMeasure_def {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (t : ErrorTailType) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (O : Finset (Fin n)) :
    linRegLimitPosteriorMeasure π f t x y O =
      volume.withDensity fun θ ↦ ENNReal.ofReal (linRegLimitPosteriorDensity π f t x y O θ) := rfl

end OutlierPathsAndModels

/-! ### 2. General Prior Framework, Properness, and Reduction Lemmas -/

section GeneralPrior

/-- General prior regularity hypotheses sufficient for posterior properness, `I₁ → 1`, and the
reduction of asymptotic robustness to `I₂ → 0`: measurability, nonnegativity, support on `σ > 0`,
unit total mass, and finite inverse moments `𝔼[σ ^ (-κ)] < ∞` for all `κ ≥ 0`. -/
structure HasLinRegPrior {p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) : Prop where
  /-- Borel measurability on `(Fin p → ℝ) × ℝ`. -/
  measurable : Measurable π
  /-- Nonnegativity everywhere. -/
  nonneg : ∀ θ, 0 ≤ π θ
  /-- Vanishing for nonpositive scale `σ ≤ 0`. -/
  support_pos : ∀ β σ, σ ≤ 0 → π (β, σ) = 0
  /-- Unit total integral `∫ θ, π θ = 1`. -/
  integral_eq_one : ∫ θ : (Fin p → ℝ) × ℝ, π θ = 1
  /-- Finiteness of all nonnegative-order inverse moments of `σ`. -/
  integrable_inv_rpow : ∀ κ : ℝ, 0 ≤ κ →
    Integrable (fun θ : (Fin p → ℝ) × ℝ ↦ π θ * θ.2 ^ (-κ))

/-- Conjunction characterization of `ProbabilityTheory.HasLinRegPrior`. -/
theorem hasLinRegPrior_iff {p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) :
    HasLinRegPrior π ↔
      Measurable π ∧ (∀ θ, 0 ≤ π θ) ∧ (∀ β σ, σ ≤ 0 → π (β, σ) = 0) ∧
        (∫ θ : (Fin p → ℝ) × ℝ, π θ = 1) ∧
        ∀ κ : ℝ, 0 ≤ κ → Integrable (fun θ : (Fin p → ℝ) × ℝ ↦ π θ * θ.2 ^ (-κ)) :=
  ⟨fun h ↦ ⟨h.measurable, h.nonneg, h.support_pos, h.integral_eq_one, h.integrable_inv_rpow⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- A proper linear-regression prior is Lebesgue integrable on `(Fin p → ℝ) × ℝ`. -/
theorem HasLinRegPrior.integrable {p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ} (hπ : HasLinRegPrior π) :
    Integrable π := Integrable.of_integral_ne_zero (by rw [hπ.integral_eq_one]; exact one_ne_zero)

private lemma measurable_linRegLikelihoodOn {n p : ℕ} {f : ℝ → ℝ} (hf : Measurable f)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (s : Finset (Fin n)) :
    Measurable fun θ : (Fin p → ℝ) × ℝ ↦ linRegLikelihoodOn f x y s θ.1 θ.2 := by
  rw [show (fun θ : (Fin p → ℝ) × ℝ ↦ linRegLikelihoodOn f x y s θ.1 θ.2) =
      fun θ ↦ ∏ i ∈ s, θ.2⁻¹ * f ((y i - ∑ j : Fin p, x i j * θ.1 j) / θ.2) from
    funext fun θ ↦ linRegLikelihoodOn_def f x y s θ.1 θ.2]
  exact Finset.measurable_prod s fun i _ ↦ measurable_snd.inv.mul (hf.comp
    ((measurable_const.sub ((Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)).comp measurable_fst)).div measurable_snd))

private lemma measurable_scaleFactor (t : ErrorTailType) : Measurable t.scaleFactor := by
  cases t with
  | regularlyVarying Cf α =>
    rw [show (ErrorTailType.regularlyVarying Cf α).scaleFactor = fun σ ↦ σ ^ α from
      funext (ErrorTailType.scaleFactor_regularlyVarying Cf α)]
    exact measurable_id.pow_const α
  | logRegularlyVarying Cf α =>
    rw [show (ErrorTailType.logRegularlyVarying Cf α).scaleFactor = fun _ ↦ 1 from
      funext (ErrorTailType.scaleFactor_logRegularlyVarying Cf α)]
    exact measurable_const

private lemma linRegLikelihoodOn_nonneg {n p : ℕ} {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (s : Finset (Fin n)) (β : Fin p → ℝ) {σ : ℝ}
    (hσ : 0 < σ) : 0 ≤ linRegLikelihoodOn f x y s β σ :=
  Finset.prod_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hσ.le) (hf _)

private lemma linRegLikelihoodOn_pos {n p : ℕ} {f : ℝ → ℝ} (hf : ∀ u, 0 < f u)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (s : Finset (Fin n)) (β : Fin p → ℝ) {σ : ℝ}
    (hσ : 0 < σ) : 0 < linRegLikelihoodOn f x y s β σ :=
  Finset.prod_pos fun _ _ ↦ mul_pos (inv_pos.mpr hσ) (hf _)

private lemma linRegUnnormIntegrand_nonneg {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (θ : (Fin p → ℝ) × ℝ) : 0 ≤ linRegUnnormIntegrand π f x y θ := by
  rcases le_or_gt θ.2 0 with hθ | hθ
  · rw [linRegUnnormIntegrand_of_nonpos _ _ _ _ hθ]
  · rw [linRegUnnormIntegrand_of_pos _ _ _ _ hθ]
    exact mul_nonneg (hπ θ) (linRegLikelihoodOn_nonneg hf x y Finset.univ θ.1 hθ)

private lemma linRegLimitUnnormIntegrand_nonneg {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : ∀ θ, 0 ≤ π θ) {f : ℝ → ℝ} (hf : ∀ u, 0 ≤ f u) (t : ErrorTailType)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (O : Finset (Fin n)) (θ : (Fin p → ℝ) × ℝ) :
    0 ≤ linRegLimitUnnormIntegrand π f t x y O θ := by
  rcases le_or_gt θ.2 0 with hθ | hθ
  · rw [linRegLimitUnnormIntegrand_of_nonpos _ _ _ _ _ _ hθ]
  · rw [linRegLimitUnnormIntegrand_of_pos _ _ _ _ _ _ hθ]
    exact mul_nonneg (mul_nonneg (hπ θ) (pow_nonneg (t.scaleFactor_pos hθ).le _))
      (linRegLikelihoodOn_nonneg hf x y (Finset.univ \ O) θ.1 hθ)

private lemma linRegLikelihoodOn_le_bound {n p : ℕ} {f : ℝ → ℝ} {C : ℝ}
    (hfbdd : ∀ u, f u ≤ C) (hfnn : ∀ u, 0 ≤ f u) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (s : Finset (Fin n)) (β : Fin p → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    linRegLikelihoodOn f x y s β σ ≤ C ^ s.card * σ⁻¹ ^ s.card := by
  rw [linRegLikelihoodOn_def, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hσ.le) (hfnn _))
    fun _ _ ↦ by
      rw [mul_comm C σ⁻¹]; exact mul_le_mul_of_nonneg_left (hfbdd _) (inv_nonneg.mpr hσ.le)

/-- Under a prior satisfying `HasLinRegPrior π` and a heavy-tailed error PDF `f`, the unnormalized
posterior integrand is integrable for any predictor matrix `x` and observations `y`. -/
theorem integrable_linRegUnnormIntegrand {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    Integrable (linRegUnnormIntegrand π f x y) := by
  obtain ⟨C, _, hfbdd⟩ := hf.bdd
  have hmeas : Measurable (linRegUnnormIntegrand π f x y) := by
    rw [show linRegUnnormIntegrand π f x y = fun θ ↦
        if 0 < θ.2 then π θ * linRegLikelihoodOn f x y Finset.univ θ.1 θ.2 else 0 from
      funext fun θ ↦ linRegUnnormIntegrand_def π f x y θ]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (hπ.measurable.mul (measurable_linRegLikelihoodOn hf.measurable x y Finset.univ))
      measurable_const
  refine ((hπ.integrable_inv_rpow (n : ℝ) (Nat.cast_nonneg n)).const_mul (C ^ n)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (linRegUnnormIntegrand_nonneg hπ.nonneg hf.nonneg x y θ)]
  rcases le_or_gt θ.2 0 with hθ | hθ
  · rw [linRegUnnormIntegrand_of_nonpos _ _ _ _ hθ, hπ.support_pos θ.1 θ.2 hθ]; simp
  · rw [linRegUnnormIntegrand_of_pos _ _ _ _ hθ]
    have hlik := linRegLikelihoodOn_le_bound hfbdd hf.nonneg x y Finset.univ θ.1 hθ
    rw [Finset.card_univ, Fintype.card_fin, linRegLikelihoodOn_univ] at hlik
    have hinv : θ.2⁻¹ ^ n = θ.2 ^ (-(n : ℝ)) := by
      rw [← Real.rpow_natCast θ.2⁻¹ n, Real.inv_rpow hθ.le, ← Real.rpow_neg hθ.le]
    calc π θ * linRegLikelihood f x y θ.1 θ.2
        ≤ π θ * (C ^ n * θ.2⁻¹ ^ n) := mul_le_mul_of_nonneg_left hlik (hπ.nonneg θ)
      _ = C ^ n * (π θ * θ.2 ^ (-(n : ℝ))) := by rw [hinv]; ring

/-- Under `HasLinRegPrior π` and `IsHeavyTailedErrorPDF f t`, the marginal `linRegMarginal π f x y`
is strictly positive for any observations `y`. -/
theorem linRegMarginal_pos {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ} (hπ : HasLinRegPrior π)
    {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : 0 < linRegMarginal π f x y := by
  have hint := integrable_linRegUnnormIntegrand hπ hf x y
  have hnn : 0 ≤ᵐ[volume] linRegUnnormIntegrand π f x y :=
    ae_of_all _ (linRegUnnormIntegrand_nonneg hπ.nonneg hf.nonneg x y)
  by_contra hle
  have hπ0 : π =ᵐ[volume] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
      (le_antisymm (not_lt.mp hle) (integral_nonneg_of_ae hnn))] with θ hθ
    rcases le_or_gt θ.2 0 with hσ | hσ
    · exact hπ.support_pos θ.1 θ.2 hσ
    · rw [linRegUnnormIntegrand_of_pos _ _ _ _ hσ] at hθ
      exact (mul_eq_zero.mp hθ).resolve_right
        (by simpa using (linRegLikelihoodOn_pos hf.pos x y Finset.univ θ.1 hσ).ne')
  linarith [hπ.integral_eq_one, show ∫ θ, π θ = 0 by simp [integral_congr_ae hπ0]]

/-- Under `HasLinRegPrior π`, `IsHeavyTailedErrorPDF f t`, and `t.SampleSizeCondition n O`, the
limiting unnormalized integrand is integrable for any observations `y`. -/
theorem integrable_linRegLimitUnnormIntegrand {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {O : Finset (Fin n)} (hO : t.SampleSizeCondition n O)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    Integrable (linRegLimitUnnormIntegrand π f t x y O) := by
  obtain ⟨C, _, hfbdd⟩ := hf.bdd
  have hmeas : Measurable (linRegLimitUnnormIntegrand π f t x y O) := by
    rw [show linRegLimitUnnormIntegrand π f t x y O = fun θ ↦ if 0 < θ.2 then
        π θ * (t.scaleFactor θ.2) ^ O.card * linRegLikelihoodOn f x y (Finset.univ \ O) θ.1 θ.2
        else 0 from funext fun θ ↦ linRegLimitUnnormIntegrand_def π f t x y O θ]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((hπ.measurable.mul (((measurable_scaleFactor t).comp measurable_snd).pow_const _)).mul
        (measurable_linRegLikelihoodOn hf.measurable x y (Finset.univ \ O))) measurable_const
  let m : ℕ := (Finset.univ \ O).card
  let κ : ℝ := match t with
    | .regularlyVarying _ α => (m : ℝ) - α * (O.card : ℝ) | .logRegularlyVarying _ _ => (m : ℝ)
  have hκ : 0 ≤ κ := by
    cases t with
    | regularlyVarying _ α => exact (sub_pos.mpr (by simpa [m] using hO)).le
    | logRegularlyVarying _ _ => exact Nat.cast_nonneg m
  refine ((hπ.integrable_inv_rpow κ hκ).const_mul (C ^ m)).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (linRegLimitUnnormIntegrand_nonneg hπ.nonneg hf.nonneg t x y O θ)]
  rcases le_or_gt θ.2 0 with hθ | hθ
  · rw [linRegLimitUnnormIntegrand_of_nonpos _ _ _ _ _ _ hθ, hπ.support_pos θ.1 θ.2 hθ]; simp
  · rw [linRegLimitUnnormIntegrand_of_pos _ _ _ _ _ _ hθ]
    have hlik := linRegLikelihoodOn_le_bound hfbdd hf.nonneg x y (Finset.univ \ O) θ.1 hθ
    have hpow : (t.scaleFactor θ.2) ^ O.card * θ.2⁻¹ ^ m = θ.2 ^ (-κ) := by
      cases t with
      | regularlyVarying _ α =>
        simp only [ErrorTailType.scaleFactor_regularlyVarying, κ]
        rw [← Real.rpow_natCast (θ.2 ^ α) O.card, ← Real.rpow_mul hθ.le,
          ← Real.rpow_natCast θ.2⁻¹ m, Real.inv_rpow hθ.le, ← Real.rpow_neg hθ.le,
          ← Real.rpow_add hθ]; congr 1; ring
      | logRegularlyVarying _ _ =>
        simp only [ErrorTailType.scaleFactor_logRegularlyVarying, one_pow, one_mul, κ]
        rw [← Real.rpow_natCast θ.2⁻¹ m, Real.inv_rpow hθ.le, ← Real.rpow_neg hθ.le]
    calc π θ * (t.scaleFactor θ.2) ^ O.card *
            linRegLikelihoodOn f x y (Finset.univ \ O) θ.1 θ.2
        ≤ π θ * (t.scaleFactor θ.2) ^ O.card * (C ^ m * θ.2⁻¹ ^ m) := by
          gcongr; exact mul_nonneg (hπ.nonneg θ) (pow_nonneg (t.scaleFactor_pos hθ).le _)
      _ = C ^ m * (π θ * θ.2 ^ (-κ)) := by rw [← hpow]; ring

/-- Under `HasLinRegPrior π`, `IsHeavyTailedErrorPDF f t`, and `t.SampleSizeCondition n O`, the
limiting marginal `linRegLimitMarginal π f t x y O` is strictly positive for any
observations `y`. -/
theorem linRegLimitMarginal_pos {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ} (hπ : HasLinRegPrior π)
    {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {O : Finset (Fin n)} (hO : t.SampleSizeCondition n O)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : 0 < linRegLimitMarginal π f t x y O := by
  have hint := integrable_linRegLimitUnnormIntegrand hπ hf hO x y
  have hnn : 0 ≤ᵐ[volume] linRegLimitUnnormIntegrand π f t x y O :=
    ae_of_all _ (linRegLimitUnnormIntegrand_nonneg hπ.nonneg hf.nonneg t x y O)
  by_contra hle
  have hπ0 : π =ᵐ[volume] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
      (le_antisymm (not_lt.mp hle) (integral_nonneg_of_ae hnn))] with θ hθ
    rcases le_or_gt θ.2 0 with hσ | hσ
    · exact hπ.support_pos θ.1 θ.2 hσ
    · rw [linRegLimitUnnormIntegrand_of_pos _ _ _ _ _ _ hσ] at hθ
      have h1 := (mul_eq_zero.mp hθ).resolve_right
        (linRegLikelihoodOn_pos hf.pos x y (Finset.univ \ O) θ.1 hσ).ne'
      exact (mul_eq_zero.mp h1).resolve_right (pow_pos (t.scaleFactor_pos hσ) _).ne'
  linarith [hπ.integral_eq_one, show ∫ θ, π θ = 0 by simp [integral_congr_ae hπ0]]

private lemma integral_linRegPosteriorDensity {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : ∫ θ, linRegPosteriorDensity π f x y θ = 1 := by
  rw [show linRegPosteriorDensity π f x y = fun θ ↦
      linRegUnnormIntegrand π f x y θ / linRegMarginal π f x y from
    funext (linRegPosteriorDensity_def π f x y)]
  rw [integral_div, ← linRegMarginal_def, div_self (linRegMarginal_pos hπ hf x y).ne']

private lemma integral_linRegLimitPosteriorDensity {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {O : Finset (Fin n)} (hO : t.SampleSizeCondition n O) (x : Fin n → Fin p → ℝ)
    (y : Fin n → ℝ) : ∫ θ, linRegLimitPosteriorDensity π f t x y O θ = 1 := by
  rw [show linRegLimitPosteriorDensity π f t x y O = fun θ ↦
      linRegLimitUnnormIntegrand π f t x y O θ / linRegLimitMarginal π f t x y O from
    funext (linRegLimitPosteriorDensity_def π f t x y O)]
  rw [integral_div, ← linRegLimitMarginal_def, div_self (linRegLimitMarginal_pos hπ hf hO x y).ne']

/-- Under `HasLinRegPrior π` and `IsHeavyTailedErrorPDF f t`, `linRegPosteriorMeasure π f x y` is
a probability measure for any observations `y`. -/
theorem isProbabilityMeasure_linRegPosteriorMeasure {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    IsProbabilityMeasure (linRegPosteriorMeasure π f x y) :=
  isProbabilityMeasure_withDensity_ofReal ((integrable_linRegUnnormIntegrand hπ hf x y).div_const _)
    (ae_of_all _ fun θ ↦ div_nonneg (linRegUnnormIntegrand_nonneg hπ.nonneg hf.nonneg x y θ)
      (linRegMarginal_pos hπ hf x y).le) (integral_linRegPosteriorDensity hπ hf x y)

/-- Under `HasLinRegPrior π`, `IsHeavyTailedErrorPDF f t`, and `t.SampleSizeCondition n O`,
`linRegLimitPosteriorMeasure π f t x y O` is a probability measure for any observations `y`. -/
theorem isProbabilityMeasure_linRegLimitPosteriorMeasure {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {O : Finset (Fin n)} (hO : t.SampleSizeCondition n O)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    IsProbabilityMeasure (linRegLimitPosteriorMeasure π f t x y O) :=
  isProbabilityMeasure_withDensity_ofReal
    ((integrable_linRegLimitUnnormIntegrand hπ hf hO x y).div_const _)
    (ae_of_all _ fun θ ↦ div_nonneg
      (linRegLimitUnnormIntegrand_nonneg hπ.nonneg hf.nonneg t x y O θ)
      (linRegLimitMarginal_pos hπ hf hO x y).le) (integral_linRegLimitPosteriorDensity hπ hf hO x y)

/-- Properness of the finite-sample and limiting linear-regression posteriors under any prior
satisfying `HasLinRegPrior`, a heavy-tailed error density, and the outlier sample-size
condition. -/
theorem linReg_proper_of_hasLinRegPrior {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {O : Finset (Fin n)} (hO : t.SampleSizeCondition n O)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    Integrable (linRegUnnormIntegrand π f x y) ∧
      0 < linRegMarginal π f x y ∧
      Integrable (linRegLimitUnnormIntegrand π f t x y O) ∧
      0 < linRegLimitMarginal π f t x y O ∧
      IsProbabilityMeasure (linRegPosteriorMeasure π f x y) ∧
      IsProbabilityMeasure (linRegLimitPosteriorMeasure π f t x y O) :=
  ⟨integrable_linRegUnnormIntegrand hπ hf x y, linRegMarginal_pos hπ hf x y,
    integrable_linRegLimitUnnormIntegrand hπ hf hO x y, linRegLimitMarginal_pos hπ hf hO x y,
    isProbabilityMeasure_linRegPosteriorMeasure hπ hf x y,
    isProbabilityMeasure_linRegLimitPosteriorMeasure hπ hf hO x y⟩

/-- Good regression-coefficient set `S(ω) = {β | ∀ i, |x_i ⬝ᵥ β| ≤ ω / 2}`. -/
def linRegGoodSet {n p : ℕ} (x : Fin n → Fin p → ℝ) (ω : ℝ) : Set (Fin p → ℝ) :=
  {β | ∀ i : Fin n, |x i ⬝ᵥ β| ≤ ω / 2}

/-- Unfolding identity for `ProbabilityTheory.linRegGoodSet`. -/
theorem linRegGoodSet_def {n p : ℕ} (x : Fin n → Fin p → ℝ) (ω : ℝ) :
    linRegGoodSet x ω = {β | ∀ i : Fin n, |x i ⬝ᵥ β| ≤ ω / 2} := rfl

/-- Membership characterization for `ProbabilityTheory.linRegGoodSet`. -/
@[simp, grind =]
theorem mem_linRegGoodSet_iff {n p : ℕ} {x : Fin n → Fin p → ℝ} {ω : ℝ} {β : Fin p → ℝ} :
    β ∈ linRegGoodSet x ω ↔ ∀ i : Fin n, |x i ⬝ᵥ β| ≤ ω / 2 := Iff.rfl

/-- Complement of `linRegGoodSet x ω` expressed as a finite union over row indices. -/
theorem linRegGoodSet_compl_eq_iUnion {n p : ℕ} (x : Fin n → Fin p → ℝ) (ω : ℝ) :
    (linRegGoodSet x ω)ᶜ = ⋃ i : Fin n, {β : Fin p → ℝ | ω / 2 < |x i ⬝ᵥ β|} := by
  ext β; simp [mem_linRegGoodSet_iff]

/-- Borel measurability of `linRegGoodSet x ω`. -/
theorem measurableSet_linRegGoodSet {n p : ℕ} (x : Fin n → Fin p → ℝ) (ω : ℝ) :
    MeasurableSet (linRegGoodSet x ω) := by
  rw [show linRegGoodSet x ω = ⋂ i : Fin n, {β : Fin p → ℝ | |∑ j : Fin p, x i j * β j| ≤ ω / 2}
    from by ext β; simp [mem_linRegGoodSet_iff, dotProduct]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (continuous_abs.measurable.comp
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)))
    measurable_const

/-- Normalized ratio integrand in the decomposition of `m_ω(y) / (m(y_{Oᶜ}) ∏_{i ∈ O} f(y_i))`. -/
def linRegRatioIntegrand {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ) (t : ErrorTailType)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ → ℝ) (b : Fin n → ℝ) (ω : ℝ)
    (θ : (Fin p → ℝ) × ℝ) : ℝ :=
  linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) (linRegOutlierSet b) θ *
    ∏ i ∈ linRegOutlierSet b,
      (θ.2⁻¹ * f ((y i ω - x i ⬝ᵥ θ.1) / θ.2)) / (t.scaleFactor θ.2 * f (y i ω))

/-- Unfolding identity for `ProbabilityTheory.linRegRatioIntegrand`. -/
theorem linRegRatioIntegrand_def {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (t : ErrorTailType) (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ → ℝ) (b : Fin n → ℝ) (ω : ℝ)
    (θ : (Fin p → ℝ) × ℝ) : linRegRatioIntegrand π f t x y b ω θ =
    linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) (linRegOutlierSet b) θ *
      ∏ i ∈ linRegOutlierSet b,
        (θ.2⁻¹ * f ((y i ω - x i ⬝ᵥ θ.1) / θ.2)) / (t.scaleFactor θ.2 * f (y i ω)) := rfl

/-- First integral `I₁(ω)` over `S(ω) × (0, ∞)` in the normalized marginal ratio decomposition. -/
def linRegI1 {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ) (t : ErrorTailType)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ → ℝ) (b : Fin n → ℝ) (ω : ℝ) : ℝ :=
  ∫ θ, (linRegGoodSet x ω ×ˢ Set.univ).indicator (linRegRatioIntegrand π f t x y b ω) θ

/-- Unfolding identity for `ProbabilityTheory.linRegI1`. -/
theorem linRegI1_def {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ) (t : ErrorTailType)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ → ℝ) (b : Fin n → ℝ) (ω : ℝ) :
    linRegI1 π f t x y b ω =
      ∫ θ, (linRegGoodSet x ω ×ˢ Set.univ).indicator (linRegRatioIntegrand π f t x y b ω) θ := rfl

/-- Second integral `I₂(ω)` over `S(ω)ᶜ × (0, ∞)` in the normalized marginal ratio
decomposition. -/
def linRegI2 {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ) (t : ErrorTailType)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ → ℝ) (b : Fin n → ℝ) (ω : ℝ) : ℝ :=
  ∫ θ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator (linRegRatioIntegrand π f t x y b ω) θ

/-- Unfolding identity for `ProbabilityTheory.linRegI2`. -/
theorem linRegI2_def {n p : ℕ} (π : (Fin p → ℝ) × ℝ → ℝ) (f : ℝ → ℝ) (t : ErrorTailType)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ → ℝ) (b : Fin n → ℝ) (ω : ℝ) :
    linRegI2 π f t x y b ω =
      ∫ θ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator (linRegRatioIntegrand π f t x y b ω) θ :=
  rfl

private lemma linRegLikelihood_path_eq {n p : ℕ} (f : ℝ → ℝ) (x : Fin n → Fin p → ℝ)
    {a b : Fin n → ℝ} {y : Fin n → ℝ → ℝ} (hy : IsLinRegOutlierPath a b y)
    (ω : ℝ) (β : Fin p → ℝ) (σ : ℝ) : linRegLikelihood f x (fun i ↦ y i ω) β σ =
    linRegLikelihoodOn f x (fun i ↦ y i 0) (Finset.univ \ linRegOutlierSet b) β σ *
      ∏ i ∈ linRegOutlierSet b, σ⁻¹ * f ((y i ω - x i ⬝ᵥ β) / σ) := by
  rw [linRegLikelihood_def, linRegLikelihoodOn_def,
    ← Finset.prod_sdiff (Finset.subset_univ (linRegOutlierSet b))]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [hy.nonOutlier_eq (Finset.mem_sdiff.mp hi).2 ω]

private lemma linRegRatioIntegrand_eq_div {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    (x : Fin n → Fin p → ℝ) {a b : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) (ω : ℝ) (θ : (Fin p → ℝ) × ℝ) :
    linRegRatioIntegrand π f t x y b ω θ = linRegUnnormIntegrand π f x (fun i ↦ y i ω) θ /
      (linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b) *
        ∏ i ∈ linRegOutlierSet b, f (y i ω)) := by
  set O := linRegOutlierSet b
  rcases le_or_gt θ.2 0 with hθ | hθ
  · simp [linRegRatioIntegrand_def, linRegLimitPosteriorDensity_def, hθ]
  · have hprod_den : ∏ i ∈ O, (t.scaleFactor θ.2 * f (y i ω)) =
        (t.scaleFactor θ.2) ^ O.card * ∏ i ∈ O, f (y i ω) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [linRegRatioIntegrand_def, linRegLimitPosteriorDensity_def,
      linRegLimitUnnormIntegrand_of_pos _ _ _ _ _ _ hθ,
      linRegUnnormIntegrand_of_pos _ _ _ _ hθ, linRegLikelihood_path_eq f x hy ω θ.1 θ.2,
      Finset.prod_div_distrib, hprod_den]
    dsimp only [O]
    field_simp [(pow_pos (t.scaleFactor_pos hθ) (linRegOutlierSet b).card).ne',
      (Finset.prod_pos fun i _ ↦ hf.pos (y i ω)).ne']

private lemma linRegRatioIntegrand_nonneg {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {b : Fin n → ℝ} (hO : t.SampleSizeCondition n (linRegOutlierSet b))
    (x : Fin n → Fin p → ℝ) {a : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) (ω : ℝ) (θ : (Fin p → ℝ) × ℝ) :
    0 ≤ linRegRatioIntegrand π f t x y b ω θ := by
  rw [linRegRatioIntegrand_eq_div hf x hy ω θ]
  exact div_nonneg (linRegUnnormIntegrand_nonneg hπ.nonneg hf.nonneg x _ θ)
    (mul_pos (linRegLimitMarginal_pos hπ hf hO x (fun i ↦ y i 0))
      (Finset.prod_pos fun _ _ ↦ hf.pos _)).le

private lemma integrable_linRegRatioIntegrand {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    (x : Fin n → Fin p → ℝ) {a b : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) (ω : ℝ) : Integrable (linRegRatioIntegrand π f t x y b ω) := by
  rw [show linRegRatioIntegrand π f t x y b ω = fun θ ↦
      linRegUnnormIntegrand π f x (fun i ↦ y i ω) θ /
        (linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b) *
          ∏ i ∈ linRegOutlierSet b, f (y i ω)) from funext (linRegRatioIntegrand_eq_div hf x hy ω)]
  exact (integrable_linRegUnnormIntegrand hπ hf x (fun i ↦ y i ω)).div_const _

/-- Nonnegativity of `linRegI2`. -/
theorem linRegI2_nonneg {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ} (hπ : HasLinRegPrior π)
    {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {b : Fin n → ℝ} (hO : t.SampleSizeCondition n (linRegOutlierSet b))
    (x : Fin n → Fin p → ℝ) {a : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) (ω : ℝ) : 0 ≤ linRegI2 π f t x y b ω := by
  rw [linRegI2_def]; exact integral_nonneg fun θ ↦
    Set.indicator_nonneg (fun _ _ ↦ linRegRatioIntegrand_nonneg hπ hf hO x hy ω θ) θ

/-- Decomposition of the normalized marginal ratio
`m_ω(y) / (m(y_{Oᶜ}) ∏_{i ∈ O} f(y_i)) = I₁(ω) + I₂(ω)`. -/
theorem linRegMarginal_div_prod_eq_I1_add_I2 {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {b : Fin n → ℝ} (x : Fin n → Fin p → ℝ) {a : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) (ω : ℝ) :
    linRegMarginal π f x (fun i ↦ y i ω) /
        (linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b) *
          ∏ i ∈ linRegOutlierSet b, f (y i ω)) =
      linRegI1 π f t x y b ω + linRegI2 π f t x y b ω := by
  have hset : MeasurableSet (linRegGoodSet x ω ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_linRegGoodSet x ω).prod MeasurableSet.univ
  have hcompl : (linRegGoodSet x ω ×ˢ (Set.univ : Set ℝ))ᶜ =
      (linRegGoodSet x ω)ᶜ ×ˢ (Set.univ : Set ℝ) := by ext ⟨β, σ⟩; simp
  rw [linRegMarginal_def, ← integral_div, show ∫ θ, linRegUnnormIntegrand π f x (fun i ↦ y i ω) θ /
        (linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b) *
          ∏ i ∈ linRegOutlierSet b, f (y i ω)) =
      ∫ θ, linRegRatioIntegrand π f t x y b ω θ from
    integral_congr_ae (ae_of_all _ fun θ ↦ (linRegRatioIntegrand_eq_div hf x hy ω θ).symm),
    ← integral_add_compl hset (integrable_linRegRatioIntegrand hπ hf x hy ω),
    ← integral_indicator hset, ← integral_indicator hset.compl, hcompl, linRegI1_def, linRegI2_def]

private lemma tendsto_finset_prod_one {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 1)) :
    Tendsto (fun ω ↦ ∏ i ∈ s, g i ω) atTop (𝓝 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]; simpa only [one_mul] using
      (hg i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- For any prior satisfying `HasLinRegPrior π`, `linRegI1 π f t x y b ω → 1` as `ω → +∞` via
the uniform tail-ratio bound (`exists_dom_bound_lemma1`), single-outlier density convergence
(`tendsto_scaled_errorPDF_div_of_tendsto_abs`), and Lebesgue's dominated convergence theorem. -/
theorem tendsto_linRegI1_one {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ} (hπ : HasLinRegPrior π)
    {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {b : Fin n → ℝ} (hO : t.SampleSizeCondition n (linRegOutlierSet b))
    (x : Fin n → Fin p → ℝ) {a : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) :
    Tendsto (linRegI1 π f t x y b) atTop (𝓝 1) := by
  set O := linRegOutlierSet b
  set m₀ := linRegLimitMarginal π f t x (fun i ↦ y i 0) O
  obtain ⟨C, hC, hfbdd⟩ := hf.bdd
  obtain ⟨C₂, hC₂, κ, hκ, ω₀, hlemma1⟩ :=
    exists_dom_bound_lemma1 hf hO (fun _ hi ↦ one_le_of_mem_linRegOutlierSet hi)
  let bound : (Fin p → ℝ) × ℝ → ℝ := fun θ ↦
    m₀⁻¹ * C ^ (Finset.univ \ O).card * C₂ * (π θ * θ.2 ^ (-κ) + π θ)
  have hm₀_nn : 0 ≤ m₀⁻¹ := inv_nonneg.mpr (linRegLimitMarginal_pos hπ hf hO x _).le
  have hbound_nn : ∀ θ, 0 ≤ bound θ := fun θ ↦ by
    dsimp only [bound]; rcases le_or_gt θ.2 0 with hθ | hθ
    · simp [hπ.support_pos θ.1 θ.2 hθ]
    · exact mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (hπ.nonneg θ) (Real.rpow_pos_of_pos hθ _).le) (hπ.nonneg θ))
  have hev_dom : ∀ᶠ ω in atTop, ∀ᵐ θ ∂volume,
      ‖(linRegGoodSet x ω ×ˢ Set.univ).indicator (linRegRatioIntegrand π f t x y b ω) θ‖ ≤
        bound θ := by
    have hev_y : ∀ᶠ ω in atTop, ∀ i ∈ O, |y i ω| ≤ 2 * b i * ω :=
      (Filter.eventually_all_finset O).mpr fun i hi ↦ hy.eventually_abs_le hi
    filter_upwards [eventually_ge_atTop (max 0 ω₀), hev_y] with ω hω hy_le
    have hω0 : 0 ≤ ω := le_trans (le_max_left _ _) hω
    refine ae_of_all _ fun θ ↦ ?_
    have hF_nn : 0 ≤ (linRegGoodSet x ω ×ˢ Set.univ).indicator
        (linRegRatioIntegrand π f t x y b ω) θ :=
      Set.indicator_nonneg (fun _ _ ↦ linRegRatioIntegrand_nonneg hπ hf hO x hy ω _) θ
    rw [Real.norm_of_nonneg hF_nn]
    by_cases hmem : θ ∈ linRegGoodSet x ω ×ˢ (Set.univ : Set ℝ)
    · rw [Set.indicator_of_mem hmem]; rcases le_or_gt θ.2 0 with hθ | hθ
      · simp [linRegRatioIntegrand_def, linRegLimitPosteriorDensity_def, hθ, hbound_nn θ]
      · have hlik := linRegLikelihoodOn_le_bound hfbdd hf.nonneg x (fun i ↦ y i 0)
          (Finset.univ \ O) θ.1 hθ
        have hprod_out : ∏ i ∈ O, (θ.2⁻¹ * f ((y i ω - x i ⬝ᵥ θ.1) / θ.2)) /
              (t.scaleFactor θ.2 * f (y i ω)) ≤
            ∏ i ∈ O, (θ.2⁻¹ * f (ω / (2 * θ.2))) / (t.scaleFactor θ.2 * f (2 * b i * ω)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (mul_nonneg (inv_nonneg.mpr hθ.le)
            (hf.nonneg _)) (mul_nonneg (t.scaleFactor_pos hθ).le (hf.nonneg _))) fun i hi ↦ ?_
          have hbi := one_le_of_mem_linRegOutlierSet hi
          have hy_ge : ω ≤ |y i ω| := by rw [hy.abs_eq i ω hω0]; nlinarith [hy.a_pos i]
          have hdiff_ge : ω / 2 ≤ |y i ω - x i ⬝ᵥ θ.1| := by
            linarith [abs_sub_abs_le_abs_sub (y i ω) (x i ⬝ᵥ θ.1),
              (mem_linRegGoodSet_iff.mp hmem.1) i]
          have harg_ge : |ω / (2 * θ.2)| ≤ |(y i ω - x i ⬝ᵥ θ.1) / θ.2| := by
            rw [abs_of_nonneg (div_nonneg hω0 (by positivity)), abs_div, abs_of_pos hθ,
              div_eq_mul_inv ω (2 * θ.2), mul_inv, ← mul_assoc, ← div_eq_mul_inv]
            exact div_le_div_of_nonneg_right hdiff_ge hθ.le
          exact div_le_div₀ (mul_nonneg (inv_nonneg.mpr hθ.le) (hf.nonneg _))
            (mul_le_mul_of_nonneg_left (hf.anti_of_abs_le harg_ge) (inv_nonneg.mpr hθ.le))
            (mul_pos (t.scaleFactor_pos hθ) (hf.pos _))
            (mul_le_mul_of_nonneg_left (hf.anti_of_abs_le (by
              rw [abs_of_nonneg (mul_nonneg (mul_nonneg two_pos.le (by linarith)) hω0)]
              exact hy_le i hi)) (t.scaleFactor_pos hθ).le)
        have hstep2 := hlemma1 ω (le_trans (le_max_right _ _) hω) θ.2 hθ
        have hscale_nn : 0 ≤ π θ * (t.scaleFactor θ.2) ^ O.card :=
          mul_nonneg (hπ.nonneg θ) (pow_nonneg (t.scaleFactor_pos hθ).le _)
        have hlim_dens : linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) O θ =
            m₀⁻¹ * (π θ * (t.scaleFactor θ.2) ^ O.card *
              linRegLikelihoodOn f x (fun i ↦ y i 0) (Finset.univ \ O) θ.1 θ.2) := by
          rw [linRegLimitPosteriorDensity_def, linRegLimitUnnormIntegrand_of_pos _ _ _ _ _ _ hθ,
            div_eq_mul_inv]; ring
        have hprod_nn : 0 ≤ ∏ i ∈ O, (θ.2⁻¹ * f ((y i ω - x i ⬝ᵥ θ.1) / θ.2)) /
            (t.scaleFactor θ.2 * f (y i ω)) := Finset.prod_nonneg fun _ _ ↦ div_nonneg
          (mul_nonneg (inv_nonneg.mpr hθ.le) (hf.nonneg _))
          (mul_nonneg (t.scaleFactor_pos hθ).le (hf.nonneg _))
        rw [linRegRatioIntegrand_def, hlim_dens]
        calc _ ≤ m₀⁻¹ * (π θ * (t.scaleFactor θ.2) ^ O.card *
                  (C ^ (Finset.univ \ O).card * θ.2⁻¹ ^ (Finset.univ \ O).card)) *
                ∏ i ∈ O, (θ.2⁻¹ * f (ω / (2 * θ.2))) / (t.scaleFactor θ.2 * f (2 * b i * ω)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlik hscale_nn)
                hm₀_nn) hprod_out hprod_nn
                (mul_nonneg hm₀_nn (mul_nonneg hscale_nn (by positivity)))
          _ = m₀⁻¹ * C ^ (Finset.univ \ O).card * (π θ * ((t.scaleFactor θ.2) ^ O.card *
                θ.2⁻¹ ^ (Finset.univ \ O).card * ∏ i ∈ O,
                  (θ.2⁻¹ * f (ω / (2 * θ.2))) / (t.scaleFactor θ.2 * f (2 * b i * ω)))) := by ring
          _ ≤ m₀⁻¹ * C ^ (Finset.univ \ O).card * (π θ * (C₂ * (θ.2 ^ (-κ) + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 (hπ.nonneg θ))
                (by positivity)
          _ = bound θ := by dsimp only [bound]; ring
    · rw [Set.indicator_of_notMem hmem]; exact hbound_nn θ
  have hlim : ∀ᵐ θ ∂volume, Tendsto
      (fun ω ↦ (linRegGoodSet x ω ×ˢ Set.univ).indicator (linRegRatioIntegrand π f t x y b ω) θ)
      atTop (𝓝 (linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) O θ)) := by
    refine ae_of_all _ fun θ ↦ ?_; rcases le_or_gt θ.2 0 with hθ | hθ
    · have hz : linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) O θ = 0 := by
        simp [linRegLimitPosteriorDensity_def, hθ]
      rw [hz]; refine tendsto_const_nhds.congr fun ω ↦ ?_
      by_cases hmem : θ ∈ linRegGoodSet x ω ×ˢ (Set.univ : Set ℝ)
      · simp [Set.indicator_of_mem hmem, linRegRatioIntegrand_def, linRegLimitPosteriorDensity_def,
          hθ]
      · simp [Set.indicator_of_notMem hmem]
    · have hev_good : ∀ᶠ ω in atTop, θ ∈ linRegGoodSet x ω ×ˢ (Set.univ : Set ℝ) :=
        eventually_atTop.mpr ⟨2 * ∑ i : Fin n, |x i ⬝ᵥ θ.1|, fun ω hω ↦
          ⟨mem_linRegGoodSet_iff.mpr fun i ↦ by
            linarith [Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j ⬝ᵥ θ.1)) (Finset.mem_univ i)],
          Set.mem_univ _⟩⟩
      have hprod_lim := tendsto_finset_prod_one O (fun i ω ↦ (θ.2⁻¹ * f ((y i ω - x i ⬝ᵥ θ.1) /
          θ.2)) / (t.scaleFactor θ.2 * f (y i ω))) fun i hi ↦
        tendsto_scaled_errorPDF_div_of_tendsto_abs hf (x i) θ.1 hθ (hy.tendsto_abs_atTop hi)
      have hratio_lim : Tendsto (fun ω ↦ linRegRatioIntegrand π f t x y b ω θ) atTop
          (𝓝 (linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) O θ)) := by
        simpa [linRegRatioIntegrand_def] using
          hprod_lim.const_mul (linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) O θ)
      exact hratio_lim.congr' (hev_good.mono fun ω hω ↦ (Set.indicator_of_mem hω _).symm)
  have hint_lim := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun ω ↦ ((integrable_linRegRatioIntegrand hπ hf x hy ω).indicator
      ((measurableSet_linRegGoodSet x ω).prod MeasurableSet.univ)).aestronglyMeasurable)
    hev_dom (((hπ.integrable_inv_rpow κ hκ.le).add hπ.integrable).const_mul _) hlim
  rwa [integral_linRegLimitPosteriorDensity hπ hf hO x (fun i ↦ y i 0)] at hint_lim

/-- Eventual upper bound on `linRegI2` in terms of the outlier tail product and the
complement-set inverse-scale integral. -/
theorem linRegI2_le_of_eventually {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ} (hπ : HasLinRegPrior π)
    {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {b : Fin n → ℝ} (hO : t.SampleSizeCondition n (linRegOutlierSet b))
    (x : Fin n → Fin p → ℝ) {a : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) : ∃ C > 0, ∀ᶠ ω in atTop, linRegI2 π f t x y b ω ≤
      (linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b))⁻¹ * C ^ n *
        (∏ i ∈ linRegOutlierSet b, (f (2 * b i * ω))⁻¹) *
        ∫ θ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator (fun θ ↦ π θ * θ.2 ^ (-(n : ℝ))) θ := by
  set O := linRegOutlierSet b; set m₀ := linRegLimitMarginal π f t x (fun i ↦ y i 0) O
  have hm₀ : 0 < m₀ := linRegLimitMarginal_pos hπ hf hO x (fun i ↦ y i 0)
  obtain ⟨C, hC, hfbdd⟩ := hf.bdd; refine ⟨C, hC, ?_⟩
  have hev_y : ∀ᶠ ω in atTop, ∀ i ∈ O, |y i ω| ≤ 2 * b i * ω :=
    (Filter.eventually_all_finset O).mpr fun i hi ↦ hy.eventually_abs_le hi
  filter_upwards [eventually_ge_atTop (0 : ℝ), hev_y] with ω hω0 hy_le
  set Kω : ℝ := m₀⁻¹ * C ^ n * ∏ i ∈ O, (f (2 * b i * ω))⁻¹
  have hset_compl : MeasurableSet ((linRegGoodSet x ω)ᶜ ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_linRegGoodSet x ω).compl.prod MeasurableSet.univ
  have hpt : ∀ θ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
        (linRegRatioIntegrand π f t x y b ω) θ ≤
      Kω * ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator (fun θ ↦ π θ * θ.2 ^ (-(n : ℝ))) θ := by
    intro θ; by_cases hmem : θ ∈ (linRegGoodSet x ω)ᶜ ×ˢ (Set.univ : Set ℝ)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      rcases le_or_gt θ.2 0 with hθ | hθ
      · simp [linRegRatioIntegrand_def, linRegLimitPosteriorDensity_def, hθ,
          hπ.support_pos θ.1 θ.2 hθ]
      · have hcard : (Finset.univ \ O).card + O.card = n := by
          simpa using Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) O
        have hlik_non := linRegLikelihoodOn_le_bound hfbdd hf.nonneg x (fun i ↦ y i 0)
          (Finset.univ \ O) θ.1 hθ
        have hprod_out : ∏ i ∈ O, (θ.2⁻¹ * f ((y i ω - x i ⬝ᵥ θ.1) / θ.2)) /
              (t.scaleFactor θ.2 * f (y i ω)) ≤
            ((t.scaleFactor θ.2) ^ O.card)⁻¹ * C ^ O.card * θ.2⁻¹ ^ O.card *
              ∏ i ∈ O, (f (2 * b i * ω))⁻¹ := by
          refine (Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (mul_nonneg (inv_nonneg.mpr hθ.le)
            (hf.nonneg _)) (mul_nonneg (t.scaleFactor_pos hθ).le (hf.nonneg _))) fun i hi ↦ ?_
              : ∏ i ∈ O, _ ≤ ∏ i ∈ O, ((t.scaleFactor θ.2)⁻¹ * (C * θ.2⁻¹) *
                (f (2 * b i * ω))⁻¹)).trans_eq
            (by simp_rw [Finset.prod_mul_distrib, Finset.prod_const, inv_pow]; ring)
          have hbi := one_le_of_mem_linRegOutlierSet hi
          have h2b_nn : 0 ≤ 2 * b i * ω := mul_nonneg (mul_nonneg two_pos.le (by linarith)) hω0
          rw [show (θ.2⁻¹ * f ((y i ω - x i ⬝ᵥ θ.1) / θ.2)) / (t.scaleFactor θ.2 * f (y i ω)) =
              (t.scaleFactor θ.2)⁻¹ * (θ.2⁻¹ * f ((y i ω - x i ⬝ᵥ θ.1) / θ.2)) *
                (f (y i ω))⁻¹ by ring]
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by
            rw [mul_comm C θ.2⁻¹]; exact mul_le_mul_of_nonneg_left (hfbdd _) (inv_nonneg.mpr hθ.le))
            (inv_nonneg.mpr (t.scaleFactor_pos hθ).le)) (inv_anti₀ (hf.pos _)
              (hf.anti_of_abs_le (by rw [abs_of_nonneg h2b_nn]; exact hy_le i hi)))
            (inv_nonneg.mpr (hf.nonneg _)) (mul_nonneg (inv_nonneg.mpr (t.scaleFactor_pos hθ).le)
              (mul_nonneg hC.le (inv_nonneg.mpr hθ.le)))
        have hlim_dens : linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) O θ =
            m₀⁻¹ * π θ * (t.scaleFactor θ.2) ^ O.card *
              linRegLikelihoodOn f x (fun i ↦ y i 0) (Finset.univ \ O) θ.1 θ.2 := by
          rw [linRegLimitPosteriorDensity_def, linRegLimitUnnormIntegrand_of_pos _ _ _ _ _ _ hθ,
            div_eq_mul_inv]; ring
        have hsig_comb : θ.2⁻¹ ^ (Finset.univ \ O).card * θ.2⁻¹ ^ O.card = θ.2 ^ (-(n : ℝ)) := by
          rw [← pow_add, hcard, ← Real.rpow_natCast θ.2⁻¹ n, Real.inv_rpow hθ.le,
            ← Real.rpow_neg hθ.le]
        have hmπ_nn : 0 ≤ m₀⁻¹ * π θ * (t.scaleFactor θ.2) ^ O.card :=
          mul_nonneg (mul_nonneg (inv_nonneg.mpr hm₀.le) (hπ.nonneg θ))
            (pow_nonneg (t.scaleFactor_pos hθ).le _)
        have hC_comb : C ^ (Finset.univ \ O).card * C ^ O.card = C ^ n := by rw [← pow_add, hcard]
        have hg_ne : (t.scaleFactor θ.2) ^ O.card ≠ 0 := (pow_pos (t.scaleFactor_pos hθ) _).ne'
        rw [linRegRatioIntegrand_def, hlim_dens]
        calc _ ≤ m₀⁻¹ * π θ * (t.scaleFactor θ.2) ^ O.card *
                (C ^ (Finset.univ \ O).card * θ.2⁻¹ ^ (Finset.univ \ O).card) *
                (((t.scaleFactor θ.2) ^ O.card)⁻¹ * C ^ O.card * θ.2⁻¹ ^ O.card *
                  ∏ i ∈ O, (f (2 * b i * ω))⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlik_non hmπ_nn) hprod_out
                (Finset.prod_nonneg fun _ _ ↦ div_nonneg (mul_nonneg (inv_nonneg.mpr hθ.le)
                  (hf.nonneg _)) (mul_nonneg (t.scaleFactor_pos hθ).le (hf.nonneg _)))
                (mul_nonneg hmπ_nn (mul_nonneg (pow_nonneg hC.le _)
                  (pow_nonneg (inv_nonneg.mpr hθ.le) _)))
          _ = m₀⁻¹ * (C ^ (Finset.univ \ O).card * C ^ O.card) *
                ((t.scaleFactor θ.2) ^ O.card * ((t.scaleFactor θ.2) ^ O.card)⁻¹) *
                (∏ i ∈ O, (f (2 * b i * ω))⁻¹) *
                (π θ * (θ.2⁻¹ ^ (Finset.univ \ O).card * θ.2⁻¹ ^ O.card)) := by ring
          _ = Kω * (π θ * θ.2 ^ (-(n : ℝ))) := by
              rw [hC_comb, mul_inv_cancel₀ hg_ne, mul_one, hsig_comb]
    · simp [Set.indicator_of_notMem hmem]
  rw [linRegI2_def]
  exact (integral_mono ((integrable_linRegRatioIntegrand hπ hf x hy ω).indicator hset_compl)
    (((hπ.integrable_inv_rpow n (Nat.cast_nonneg n)).indicator hset_compl).const_mul Kω)
    hpt).trans_eq (integral_const_mul Kω _)

/-- General robustness characterization from `I₂(ω) → 0`: for any prior satisfying
`HasLinRegPrior π`, if `linRegI2 π f t x y b ω → 0` as `ω → +∞`, then the normalized marginal
ratio converges to `linRegLimitMarginal`, the posterior density converges pointwise for all
`β ∈ ℝᵖ` and `σ > 0`, the densities converge in `L¹`, and the posterior probability measures
converge weakly in `ProbabilityMeasure ((Fin p → ℝ) × ℝ)`. -/
theorem linReg_robustness_of_tendsto_I2_zero {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {b : Fin n → ℝ} (hO : t.SampleSizeCondition n (linRegOutlierSet b))
    (x : Fin n → Fin p → ℝ) {a : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a b y) (hI2 : Tendsto (linRegI2 π f t x y b) atTop (𝓝 0)) :
    Tendsto (fun ω : ℝ ↦
        linRegMarginal π f x (fun i ↦ y i ω) / ∏ i ∈ linRegOutlierSet b, f (y i ω)) atTop
        (𝓝 (linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b))) ∧
      (∀ (β : Fin p → ℝ) (σ : ℝ), 0 < σ → Tendsto
        (fun ω : ℝ ↦ linRegPosteriorDensity π f x (fun i ↦ y i ω) (β, σ)) atTop
        (𝓝 (linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) (linRegOutlierSet b) (β, σ)))) ∧
      (Tendsto (fun ω : ℝ ↦ ∫ θ : (Fin p → ℝ) × ℝ,
          |linRegPosteriorDensity π f x (fun i ↦ y i ω) θ -
            linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) (linRegOutlierSet b) θ|)
        atTop (𝓝 0) ∧
       Tendsto (fun ω : ℝ ↦ @Measure.toProbabilityMeasure ((Fin p → ℝ) × ℝ) _
          (linRegPosteriorMeasure π f x (fun i ↦ y i ω))
          (isProbabilityMeasure_linRegPosteriorMeasure hπ hf x (fun i ↦ y i ω))) atTop
        (𝓝 (@Measure.toProbabilityMeasure ((Fin p → ℝ) × ℝ) _
          (linRegLimitPosteriorMeasure π f t x (fun i ↦ y i 0) (linRegOutlierSet b))
          (isProbabilityMeasure_linRegLimitPosteriorMeasure hπ hf hO x (fun i ↦ y i 0))))) := by
  set O := linRegOutlierSet b
  set m₀ := linRegLimitMarginal π f t x (fun i ↦ y i 0) O
  have hm₀ : 0 < m₀ := linRegLimitMarginal_pos hπ hf hO x (fun i ↦ y i 0)
  have hm₀_ne : linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b) ≠ 0 := hm₀.ne'
  have hratio_one : Tendsto
      (fun ω : ℝ ↦ linRegMarginal π f x (fun i ↦ y i ω) / (m₀ * ∏ i ∈ O, f (y i ω)))
      atTop (𝓝 1) := by
    have hsum := (tendsto_linRegI1_one hπ hf hO x hy).add hI2; rw [add_zero] at hsum
    exact hsum.congr fun ω ↦ (linRegMarginal_div_prod_eq_I1_add_I2 hπ hf x hy ω).symm
  have hpartA : Tendsto
      (fun ω : ℝ ↦ linRegMarginal π f x (fun i ↦ y i ω) / ∏ i ∈ O, f (y i ω)) atTop (𝓝 m₀) := by
    have hmul := hratio_one.const_mul m₀; rw [mul_one] at hmul
    exact hmul.congr fun ω ↦ by field_simp [hm₀.ne']
  have hpartB : ∀ (β : Fin p → ℝ) (σ : ℝ), 0 < σ →
      Tendsto (fun ω : ℝ ↦ linRegPosteriorDensity π f x (fun i ↦ y i ω) (β, σ))
        atTop (𝓝 (linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) O (β, σ))) := by
    intro β σ hσ
    have hinv_lim : Tendsto (fun ω : ℝ ↦ m₀ / (linRegMarginal π f x (fun i ↦ y i ω) /
        ∏ i ∈ O, f (y i ω))) atTop (𝓝 1) := by
      simpa only [Pi.div_def, div_self hm₀.ne'] using
        (tendsto_const_nhds (x := m₀)).div hpartA hm₀.ne'
    have hprod_lim := tendsto_finset_prod_one O (fun i ω ↦ (σ⁻¹ * f ((y i ω - x i ⬝ᵥ β) / σ)) /
        (t.scaleFactor σ * f (y i ω))) fun i hi ↦
      tendsto_scaled_errorPDF_div_of_tendsto_abs hf (x i) β hσ (hy.tendsto_abs_atTop hi)
    have hlim := ((hinv_lim.mul hprod_lim).const_mul
      (linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) O (β, σ)))
    rw [mul_one, mul_one] at hlim; refine hlim.congr fun ω ↦ ?_
    have hprod_den : ∏ i ∈ O, (t.scaleFactor σ * f (y i ω)) =
        (t.scaleFactor σ) ^ O.card * ∏ i ∈ O, f (y i ω) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [linRegPosteriorDensity_def, linRegUnnormIntegrand_of_pos _ _ _ _ hσ,
      linRegLimitPosteriorDensity_def, linRegLimitUnnormIntegrand_of_pos _ _ _ _ _ _ hσ,
      linRegLikelihood_path_eq f x hy ω β σ, Finset.prod_div_distrib, hprod_den]
    dsimp only [m₀, O]
    field_simp [hm₀_ne, (linRegMarginal_pos hπ hf x (fun i ↦ y i ω)).ne',
      (pow_pos (t.scaleFactor_pos hσ) (linRegOutlierSet b).card).ne',
      (Finset.prod_pos fun _ _ ↦ hf.pos _).ne']
  have hpt_all : ∀ θ : (Fin p → ℝ) × ℝ,
      Tendsto (fun ω : ℝ ↦ linRegPosteriorDensity π f x (fun i ↦ y i ω) θ)
        atTop (𝓝 (linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) O θ)) := fun θ ↦ by
    rcases le_or_gt θ.2 0 with hθ | hθ
    · rw [show (fun ω : ℝ ↦ linRegPosteriorDensity π f x (fun i ↦ y i ω) θ) = fun _ ↦ 0 from
          funext fun ω ↦ by rw [linRegPosteriorDensity_def,
            linRegUnnormIntegrand_of_nonpos _ _ _ _ hθ, zero_div],
        linRegLimitPosteriorDensity_def, linRegLimitUnnormIntegrand_of_nonpos _ _ _ _ _ _ hθ,
        zero_div]; exact tendsto_const_nhds
    · exact hpartB θ.1 θ.2 hθ
  have hdens_int : ∀ ω, Integrable (linRegPosteriorDensity π f x (fun i ↦ y i ω)) := fun ω ↦
    (integrable_linRegUnnormIntegrand hπ hf x (fun i ↦ y i ω)).div_const _
  have hlim_int : Integrable (linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) O) :=
    (integrable_linRegLimitUnnormIntegrand hπ hf hO x (fun i ↦ y i 0)).div_const _
  have hdens_nn : ∀ ω, 0 ≤ᵐ[volume] linRegPosteriorDensity π f x (fun i ↦ y i ω) := fun ω ↦
    ae_of_all _ fun θ ↦ div_nonneg (linRegUnnormIntegrand_nonneg hπ.nonneg hf.nonneg x _ θ)
      (linRegMarginal_pos hπ hf x _).le
  have hlim_nn : 0 ≤ᵐ[volume] linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) O :=
    ae_of_all _ fun θ ↦ div_nonneg
      (linRegLimitUnnormIntegrand_nonneg hπ.nonneg hf.nonneg t x _ O θ) hm₀.le
  refine ⟨hpartA, hpartB, Filter.tendsto_of_seq_tendsto fun u hu ↦
    tendsto_integral_abs_sub_of_tendsto_ae (fun k ↦ hdens_int (u k)) hlim_int
      (fun k ↦ hdens_nn (u k)) hlim_nn (ae_of_all _ fun θ ↦ (hpt_all θ).comp hu)
      (by
        rw [integral_linRegLimitPosteriorDensity hπ hf hO x (fun i ↦ y i 0)]
        exact tendsto_const_nhds.congr fun k ↦ (integral_linRegPosteriorDensity hπ hf x _).symm),
    tendsto_probabilityMeasure_withDensity_of_tendsto_ae (μ := volume) (l := atTop)
      hdens_int hlim_int hdens_nn hlim_nn (fun ω ↦ integral_linRegPosteriorDensity hπ hf x _)
      (integral_linRegLimitPosteriorDensity hπ hf hO x _) (ae_of_all _ hpt_all)⟩

/-- When the outlier set `linRegOutlierSet b` is empty, `linRegI2 π f t x y b ω → 0` for any
prior satisfying `HasLinRegPrior π`. -/
theorem tendsto_linRegI2_zero_of_empty_outlierSet {n p : ℕ} {π : (Fin p → ℝ) × ℝ → ℝ}
    (hπ : HasLinRegPrior π) {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {b : Fin n → ℝ} (hO : t.SampleSizeCondition n (linRegOutlierSet b))
    (hO_empty : linRegOutlierSet b = ∅) (x : Fin n → Fin p → ℝ) {a : Fin n → ℝ}
    {y : Fin n → ℝ → ℝ} (hy : IsLinRegOutlierPath a b y) :
    Tendsto (linRegI2 π f t x y b) atTop (𝓝 0) := by
  have hy_const : ∀ ω : ℝ, (fun i ↦ y i ω) = (fun i ↦ y i 0) := fun ω ↦ funext fun i ↦
    hy.nonOutlier_eq (by rw [hO_empty]; exact Finset.notMem_empty i) ω
  have hm_eq : ∀ ω : ℝ, linRegMarginal π f x (fun i ↦ y i ω) =
      linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b) := fun ω ↦ by
    rw [hy_const ω, linRegMarginal_def, linRegLimitMarginal_def]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_); rcases le_or_gt θ.2 0 with hθ | hθ
    · simp [hθ]
    · rw [linRegUnnormIntegrand_of_pos _ _ _ _ hθ,
        linRegLimitUnnormIntegrand_of_pos _ _ _ _ _ _ hθ, hO_empty, Finset.card_empty, pow_zero,
        mul_one, Finset.sdiff_empty, linRegLikelihoodOn_univ]
  have hm₀_ne := (linRegLimitMarginal_pos hπ hf hO x (fun i ↦ y i 0)).ne'
  have hI1 := tendsto_linRegI1_one hπ hf hO x hy
  rw [show linRegI2 π f t x y b = fun ω ↦ 1 - linRegI1 π f t x y b ω from funext fun ω ↦ by
    have hdec := linRegMarginal_div_prod_eq_I1_add_I2 hπ hf x hy ω
    rw [hO_empty, Finset.prod_empty, mul_one, ← hO_empty, hm_eq ω, div_self hm₀_ne] at hdec
    linarith]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hI1

end GeneralPrior

end Papers.arxiv_2501_06349

end
