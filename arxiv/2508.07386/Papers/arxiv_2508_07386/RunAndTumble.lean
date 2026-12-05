/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2508_07386.Formalism

import Papers.arxiv_2508_07386.EllipticUniqueness

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Run-and-Tumble Joint and Conditional Splitting Probabilities

This module formalizes the core Section 4.1 (`\label{ss:RnT_split}`) derivations of Sezik, Knight,
Alston, Roberts, Bertrand, Pruessner, and Cocconi, *Conditional splitting probabilities for
hidden-state inference in drift-diffusive processes* (arXiv:2508.07386); Péclet monotonicity,
asymptotic limits, and the Figure 3b crossover witness are in `RunAndTumbleAsymptotics.lean`:

1. **Characteristic parameters and Markov generator**: `rntDecayRate`
   (`k = \sqrt{\nu^2 / D^2 + 2\alpha / D}`), `rntPeclet` (`\mathrm{Pe} = \nu^2 / (\alpha D)`),
   and `rntGenerator` (`Matrix.IsMarkovGenerator`).
2. **Exact joint splitting probabilities (`\label{app:eq:SigmaRhoSolution}`,
   `\label{app:eq:SplittingProbConstants}`)**: `rntConst1`--`rntConst4`, `rntSigma`, `rntRho`,
   `rntJointLeft`, and the parity-symmetric kernel `rntJoint`.
3. **Backward Kolmogorov ODEs, boundary conditions, uniqueness, and normalization
   (`\label{app:eq:SplittingProbCoupledODEs}`, `\label{app:eq:SplitProbBoundaryConditions}`)**:
   density/polarity ODEs (`\label{app:eq:DensityODE}`, `\label{app:eq:PolarityODE}`), coupled
   backward ODEs for `rntJointLeft`, `IsDirichletSplitBC`, $C^2$ uniqueness via
   `eq_zero_of_cooperative_elliptic_dirichlet`, parity symmetry, and exit normalization.
4. **Bayesian conditional splitting probabilities (`\label{app:eq:BayesianSplitUpdate}`,
   `\label{eq:rnt_split_cond_all}`)**: specialization of `condSplitPrior` to arbitrary finite
   initial velocity priors at $x_0$ and exact closed form `rntCondLeftUniformCenter_eq` at
   $x_0 = 0$ under `rntUniformPrior`.

## Main declarations

* `Papers.«arxiv-2508.07386».rntDecayRate`, `Papers.«arxiv-2508.07386».rntPeclet`,
  `Papers.«arxiv-2508.07386».rntGenerator`,
  `Papers.«arxiv-2508.07386».isMarkovGenerator_rntGenerator`.
* `Papers.«arxiv-2508.07386».rntConst1`, `Papers.«arxiv-2508.07386».rntConst2`,
  `Papers.«arxiv-2508.07386».rntConst3`,
  `Papers.«arxiv-2508.07386».rntConst4`, `Papers.«arxiv-2508.07386».rntSigma`,
  `Papers.«arxiv-2508.07386».rntRho`,
  `Papers.«arxiv-2508.07386».rntJointLeft`, `Papers.«arxiv-2508.07386».rntJoint`,
  `Papers.«arxiv-2508.07386».rntMarginalLeft`.
* `Papers.«arxiv-2508.07386».rntRho_ode`, `Papers.«arxiv-2508.07386».rntSigma_ode`,
  `Papers.«arxiv-2508.07386».rntJointLeft_right_ode`,
  `Papers.«arxiv-2508.07386».rntJointLeft_left_ode`,
  `Papers.«arxiv-2508.07386».isDirichletSplitBC_rntJoint`,
  `Papers.«arxiv-2508.07386».eq_rntJointLeft_of_coupledODE`,
  `Papers.«arxiv-2508.07386».eq_rntJointLeft_of_contDiff`,
  `Papers.«arxiv-2508.07386».rntJoint_symm`,
  `Papers.«arxiv-2508.07386».marginalSplit_rntJoint_left`,
  `Papers.«arxiv-2508.07386».sum_marginalSplit_rntJoint_eq_one`.
* `Papers.«arxiv-2508.07386».rntUniformPrior`, `Papers.«arxiv-2508.07386».rntCondLeftUniformCenter`,
  `Papers.«arxiv-2508.07386».condSplitPrior_rntJoint_dirac`,
  `Papers.«arxiv-2508.07386».condSplitPrior_rntJoint_dirac_left`,
  `Papers.«arxiv-2508.07386».condSplitPrior_rntJoint_dirac_right`,
  `Papers.«arxiv-2508.07386».rntCondLeftUniformCenter_eq`.

## Source correspondence

* `main.tex` (`\label{ss:RnT_split}`, lines 373--465):
  * Parity symmetry: `rntJoint_symm`.
  * `\label{app:eq:SplittingProbCoupledODEs}` (`\label{app:eq:SplittingProbCoupledODEsRightMover}`,
    `\label{app:eq:SplittingProbCoupledODEsLeftMover}`): `rntJointLeft_right_ode`,
    `rntJointLeft_left_ode`, `rntJointLeft_generator_ode`.
  * `\label{app:eq:SplitProbBoundaryConditions}`: `rntJointLeft_left_boundary`,
    `rntJointLeft_right_boundary`, `isDirichletSplitBC_rntJoint`.
  * `\label{app:eq:DensityODE}`, `\label{app:eq:PolarityODE}`,
    `\label{app:eq:SplitProbDensityPolarityBoundaryConditions}`: `rntRho_ode`, `rntSigma_ode`,
    `rntRho_left_boundary`, `rntSigma_left_boundary`, `rntRho_right_boundary`,
    `rntSigma_right_boundary`.
  * `\label{app:eq:SigmaRhoSolution}`, `\label{app:eq:SplittingProbConstants}`: `rntConst1`--
    `rntConst4`, `rntSigma`, `rntRho`, `rntJointLeft`, `rntJoint`.
  * Unconditional splitting probability: `rntMarginalLeft`, `marginalSplit_rntJoint_left`,
    `sum_marginalSplit_rntJoint_eq_one`.
  * `\label{app:eq:BayesianSplitUpdate}`, `\label{eq:rnt_split_cond_all}`:
    `condSplitPrior_rntJoint_dirac`, `condSplitPrior_rntJoint_dirac_left`,
    `condSplitPrior_rntJoint_dirac_right`, `rntCondLeftUniformCenter_eq`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

private lemma sum_splitSide (f : SplitSide → ℝ) : ∑ s : SplitSide, f s = f .left + f .right := by
  have huniv : (Finset.univ : Finset SplitSide) = {.left, .right} := rfl
  rw [huniv, Finset.sum_pair (by decide)]

/-! ### 1. Characteristic Parameters and Telegraph Generator -/

/-- Characteristic inverse decay length scale `k = \sqrt{\nu^2 / D^2 + 2\alpha / D}`. -/
def rntDecayRate (nu D alpha : ℝ) : ℝ := Real.sqrt (nu ^ 2 / D ^ 2 + 2 * alpha / D)

lemma rntDecayRate_def :
    rntDecayRate = fun nu D alpha ↦ Real.sqrt (nu ^ 2 / D ^ 2 + 2 * alpha / D) := rfl

@[simp, grind =] lemma rntDecayRate_apply (nu D alpha : ℝ) :
    rntDecayRate nu D alpha = Real.sqrt (nu ^ 2 / D ^ 2 + 2 * alpha / D) := rfl

/-- Positivity of `rntDecayRate` when `0 < D` and `0 < alpha`. -/
theorem rntDecayRate_pos {nu D alpha : ℝ} (hD : 0 < D) (halpha : 0 < alpha) :
    0 < rntDecayRate nu D alpha := by
  rw [rntDecayRate_apply]; exact Real.sqrt_pos.mpr (by positivity)

/-- Squared decay rate `k^2 = \nu^2 / D^2 + 2\alpha / D` for `0 < D` and `0 ≤ alpha`. -/
theorem rntDecayRate_sq {nu D alpha : ℝ} (hD : 0 < D) (halpha : 0 ≤ alpha) :
    rntDecayRate nu D alpha ^ 2 = nu ^ 2 / D ^ 2 + 2 * alpha / D := by
  rw [rntDecayRate_apply]; exact Real.sq_sqrt (by positivity)

/-- Rescaled squared decay rate `(D k)^2 = \nu^2 + 2\alpha D` for `0 < D` and `0 ≤ alpha`. -/
theorem mul_rntDecayRate_sq {nu D alpha : ℝ} (hD : 0 < D) (halpha : 0 ≤ alpha) :
    (D * rntDecayRate nu D alpha) ^ 2 = nu ^ 2 + 2 * alpha * D := by
  rw [mul_pow, rntDecayRate_sq hD halpha]; field_simp

/-- Run-and-tumble Péclet number `\mathrm{Pe} = \nu^2 / (\alpha D)`. -/
def rntPeclet (nu D alpha : ℝ) : ℝ := nu ^ 2 / (alpha * D)

lemma rntPeclet_def : rntPeclet = fun nu D alpha ↦ nu ^ 2 / (alpha * D) := rfl

@[simp, grind =] lemma rntPeclet_apply (nu D alpha : ℝ) :
    rntPeclet nu D alpha = nu ^ 2 / (alpha * D) := rfl

/-- Positivity of `rntPeclet` for `0 < nu`, `0 < D`, `0 < alpha`. -/
theorem rntPeclet_pos {nu D alpha : ℝ} (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    0 < rntPeclet nu D alpha := by
  rw [rntPeclet_apply]; positivity

/-- Identity `\nu / (D k) = \sqrt{\mathrm{Pe} / (\mathrm{Pe} + 2)}`. -/
theorem nu_div_mul_rntDecayRate_eq_sqrt {nu D alpha : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    nu / (D * rntDecayRate nu D alpha) =
      Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)) := by
  have hk : 0 < rntDecayRate nu D alpha := rntDecayRate_pos hD halpha
  have hpe := rntPeclet_pos hnu hD halpha
  have hsq : (nu / (D * rntDecayRate nu D alpha)) ^ 2 =
      rntPeclet nu D alpha / (rntPeclet nu D alpha + 2) := by
    rw [div_pow, mul_rntDecayRate_sq hD halpha.le, rntPeclet_apply]; field_simp
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- Strict bound `\nu / (D k) < 1` when `0 < nu`, `0 < D`, `0 < alpha`. -/
theorem nu_div_mul_rntDecayRate_lt_one {nu D alpha : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    nu / (D * rntDecayRate nu D alpha) < 1 := by
  rw [nu_div_mul_rntDecayRate_eq_sqrt hnu hD halpha, Real.sqrt_lt' one_pos]
  have hpe := rntPeclet_pos hnu hD halpha
  rw [one_pow, div_lt_one (by linarith)]; linarith

/-- Symmetric two-state telegraph switching generator `[[-α, α], [α, -α]]` on `SplitSide`. -/
def rntGenerator (alpha : ℝ) : Matrix SplitSide SplitSide ℝ :=
  Matrix.of fun i j ↦ if i = j then -alpha else alpha

lemma rntGenerator_def :
    rntGenerator = fun alpha ↦ Matrix.of fun i j : SplitSide ↦ if i = j then -alpha else alpha :=
  rfl

@[simp, grind =] lemma rntGenerator_apply (alpha : ℝ) (i j : SplitSide) :
    rntGenerator alpha i j = if i = j then -alpha else alpha := rfl

/-- For `0 ≤ alpha`, `rntGenerator alpha` is a Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_rntGenerator {alpha : ℝ} (halpha : 0 ≤ alpha) :
    (rntGenerator alpha).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ by simp [rntGenerator_apply, hij, halpha], fun i ↦ ?_⟩
  cases i <;> simp [sum_splitSide, rntGenerator_apply]

/-- For `alpha < 0`, `rntGenerator alpha` fails `Matrix.IsMarkovGenerator`. -/
theorem not_isMarkovGenerator_rntGenerator_of_neg {alpha : ℝ} (halpha : alpha < 0) :
    ¬ (rntGenerator alpha).IsMarkovGenerator := fun h ↦ by
  have hoff := h.offDiag (show SplitSide.left ≠ .right by decide)
  simp [rntGenerator_apply] at hoff; linarith

/-! ### 2. Integration Constants and Exact Joint Splitting Probabilities -/

/-- First integration constant `c_1^{(y_1)}` in `\eqref{app:eq:SplittingProbConstants}`. -/
def rntConst1 (nu D alpha L : ℝ) (y₁ : SplitSide) : ℝ := let k := rntDecayRate nu D alpha;
  (1 / 2) * ((Real.cosh (k * L / 2) - y₁.sign * (nu / (D * k)) * Real.sinh (k * L / 2)) /
    ((alpha * L / nu) * Real.cosh (k * L / 2) + (nu / (D * k)) * Real.sinh (k * L / 2)))

lemma rntConst1_def : rntConst1 = fun nu D alpha L y₁ ↦ let k := rntDecayRate nu D alpha;
    (1 / 2) * ((Real.cosh (k * L / 2) - y₁.sign * (nu / (D * k)) * Real.sinh (k * L / 2)) /
      ((alpha * L / nu) * Real.cosh (k * L / 2) + (nu / (D * k)) * Real.sinh (k * L / 2))) := rfl

@[simp, grind =] lemma rntConst1_apply (nu D alpha L : ℝ) (y₁ : SplitSide) :
    rntConst1 nu D alpha L y₁ = let k := rntDecayRate nu D alpha; (1 / 2) *
      ((Real.cosh (k * L / 2) - y₁.sign * (nu / (D * k)) * Real.sinh (k * L / 2)) /
      ((alpha * L / nu) * Real.cosh (k * L / 2) + (nu / (D * k)) * Real.sinh (k * L / 2))) := rfl

/-- Second integration constant `c_2^{(y_1)}` in `\eqref{app:eq:SplittingProbConstants}`. -/
def rntConst2 (nu D alpha L : ℝ) (y₁ : SplitSide) : ℝ := let k := rntDecayRate nu D alpha;
  -(y₁.sign / 4) * ((alpha * L / nu + y₁.sign) / ((alpha * L / nu) * Real.cosh (k * L / 2) +
    (nu / (D * k)) * Real.sinh (k * L / 2)) + (Real.sinh (k * L / 2))⁻¹)

lemma rntConst2_def : rntConst2 = fun nu D alpha L y₁ ↦ let k := rntDecayRate nu D alpha;
    -(y₁.sign / 4) * ((alpha * L / nu + y₁.sign) / ((alpha * L / nu) * Real.cosh (k * L / 2) +
      (nu / (D * k)) * Real.sinh (k * L / 2)) + (Real.sinh (k * L / 2))⁻¹) := rfl

@[simp, grind =] lemma rntConst2_apply (nu D alpha L : ℝ) (y₁ : SplitSide) :
    rntConst2 nu D alpha L y₁ = let k := rntDecayRate nu D alpha; -(y₁.sign / 4) *
      ((alpha * L / nu + y₁.sign) / ((alpha * L / nu) * Real.cosh (k * L / 2) +
      (nu / (D * k)) * Real.sinh (k * L / 2)) + (Real.sinh (k * L / 2))⁻¹) := rfl

/-- Third integration constant `c_3^{(y_1)}` in `\eqref{app:eq:SplittingProbConstants}`. -/
def rntConst3 (nu D alpha L : ℝ) (y₁ : SplitSide) : ℝ := let k := rntDecayRate nu D alpha;
  -(y₁.sign / 4) * ((alpha * L / nu + y₁.sign) / ((alpha * L / nu) * Real.cosh (k * L / 2) +
    (nu / (D * k)) * Real.sinh (k * L / 2)) - (Real.sinh (k * L / 2))⁻¹)

lemma rntConst3_def : rntConst3 = fun nu D alpha L y₁ ↦ let k := rntDecayRate nu D alpha;
    -(y₁.sign / 4) * ((alpha * L / nu + y₁.sign) / ((alpha * L / nu) * Real.cosh (k * L / 2) +
      (nu / (D * k)) * Real.sinh (k * L / 2)) - (Real.sinh (k * L / 2))⁻¹) := rfl

@[simp, grind =] lemma rntConst3_apply (nu D alpha L : ℝ) (y₁ : SplitSide) :
    rntConst3 nu D alpha L y₁ = let k := rntDecayRate nu D alpha; -(y₁.sign / 4) *
      ((alpha * L / nu + y₁.sign) / ((alpha * L / nu) * Real.cosh (k * L / 2) +
      (nu / (D * k)) * Real.sinh (k * L / 2)) - (Real.sinh (k * L / 2))⁻¹) := rfl

/-- Fourth integration constant `c_4^{(y_1)}` in `\eqref{app:eq:SplittingProbConstants}`. -/
def rntConst4 (nu D alpha L : ℝ) (y₁ : SplitSide) : ℝ := let k := rntDecayRate nu D alpha;
  (1 / 2) * (D * k / nu - y₁.sign * (Real.cosh (k * L / 2) / Real.sinh (k * L / 2)))

lemma rntConst4_def : rntConst4 = fun nu D alpha L y₁ ↦ let k := rntDecayRate nu D alpha;
    (1 / 2) * (D * k / nu - y₁.sign * (Real.cosh (k * L / 2) / Real.sinh (k * L / 2))) := rfl

@[simp, grind =] lemma rntConst4_apply (nu D alpha L : ℝ) (y₁ : SplitSide) :
    rntConst4 nu D alpha L y₁ = let k := rntDecayRate nu D alpha;
      (1 / 2) * (D * k / nu - y₁.sign * (Real.cosh (k * L / 2) / Real.sinh (k * L / 2))) := rfl

/-- Polarity combination `\sigma_{y_1}(x) = \pi_{y_1}(x, -) - \pi_{y_1}(x, +)`
(`\eqref{app:eq:SigmaRhoSolution}`). -/
def rntSigma (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ) : ℝ := let k := rntDecayRate nu D alpha;
  rntConst3 nu D alpha L y₁ * Real.exp (k * x) +
    rntConst2 nu D alpha L y₁ * Real.exp (-k * x) + rntConst1 nu D alpha L y₁

lemma rntSigma_def : rntSigma = fun nu D alpha L y₁ x ↦ let k := rntDecayRate nu D alpha;
    rntConst3 nu D alpha L y₁ * Real.exp (k * x) +
      rntConst2 nu D alpha L y₁ * Real.exp (-k * x) + rntConst1 nu D alpha L y₁ := rfl

@[simp, grind =] lemma rntSigma_apply (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ) :
    rntSigma nu D alpha L y₁ x = let k := rntDecayRate nu D alpha;
      rntConst3 nu D alpha L y₁ * Real.exp (k * x) +
        rntConst2 nu D alpha L y₁ * Real.exp (-k * x) + rntConst1 nu D alpha L y₁ := rfl

/-- Density combination `\rho_{y_1}(x) = \pi_{y_1}(x, -) + \pi_{y_1}(x, +)`
(`\eqref{app:eq:SigmaRhoSolution}`). -/
def rntRho (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ) : ℝ := let k := rntDecayRate nu D alpha;
  (nu / (D * k)) * (rntConst4 nu D alpha L y₁ + rntConst3 nu D alpha L y₁ * Real.exp (k * x) -
    rntConst2 nu D alpha L y₁ * Real.exp (-k * x)) -
    (2 * alpha / nu) * rntConst1 nu D alpha L y₁ * x

lemma rntRho_def : rntRho = fun nu D alpha L y₁ x ↦ let k := rntDecayRate nu D alpha;
    (nu / (D * k)) * (rntConst4 nu D alpha L y₁ + rntConst3 nu D alpha L y₁ * Real.exp (k * x) -
      rntConst2 nu D alpha L y₁ * Real.exp (-k * x)) -
      (2 * alpha / nu) * rntConst1 nu D alpha L y₁ * x := rfl

@[simp, grind =] lemma rntRho_apply (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ) :
    rntRho nu D alpha L y₁ x = let k := rntDecayRate nu D alpha; (nu / (D * k)) *
      (rntConst4 nu D alpha L y₁ + rntConst3 nu D alpha L y₁ * Real.exp (k * x) -
      rntConst2 nu D alpha L y₁ * Real.exp (-k * x)) -
      (2 * alpha / nu) * rntConst1 nu D alpha L y₁ * x := rfl

/-- Exact joint left-exit splitting probability `\pi_{y_1}(x, y_0) = \Pi(-L/2, y_1 \mid x, y_0)`.
-/
def rntJointLeft (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ) (y₀ : SplitSide) : ℝ :=
  (rntRho nu D alpha L y₁ x - y₀.sign * rntSigma nu D alpha L y₁ x) / 2

lemma rntJointLeft_def : rntJointLeft = fun nu D alpha L y₁ x y₀ ↦
    (rntRho nu D alpha L y₁ x - y₀.sign * rntSigma nu D alpha L y₁ x) / 2 := rfl

@[simp, grind =] lemma rntJointLeft_apply (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ)
    (y₀ : SplitSide) : rntJointLeft nu D alpha L y₁ x y₀ =
      (rntRho nu D alpha L y₁ x - y₀.sign * rntSigma nu D alpha L y₁ x) / 2 := rfl

/-- Recovering `rntRho` as `\pi_{y_1}(x, -) + \pi_{y_1}(x, +)`. -/
theorem rntJointLeft_add_eq_rntRho (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ) :
    rntJointLeft nu D alpha L y₁ x .left + rntJointLeft nu D alpha L y₁ x .right =
      rntRho nu D alpha L y₁ x := by
  simp only [rntJointLeft_apply, SplitSide.sign_left, SplitSide.sign_right]; ring

/-- Recovering `rntSigma` as `\pi_{y_1}(x, -) - \pi_{y_1}(x, +)`. -/
theorem rntJointLeft_sub_eq_rntSigma (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ) :
    rntJointLeft nu D alpha L y₁ x .left - rntJointLeft nu D alpha L y₁ x .right =
      rntSigma nu D alpha L y₁ x := by
  simp only [rntJointLeft_apply, SplitSide.sign_left, SplitSide.sign_right]; ring

/-- Full joint splitting probability `\Pi(s L / 2, y_1 \mid x, y_0)` on `[-L/2, L/2]`, extended
from `rntJointLeft` via inversion parity. -/
def rntJoint (nu D alpha L : ℝ) (s y₁ : SplitSide) (x : ℝ) (y₀ : SplitSide) : ℝ :=
  match s with
  | .left => rntJointLeft nu D alpha L y₁ x y₀
  | .right => rntJointLeft nu D alpha L y₁.other (-x) y₀.other

lemma rntJoint_def : rntJoint = fun nu D alpha L s y₁ x y₀ ↦ match s with
    | .left => rntJointLeft nu D alpha L y₁ x y₀
    | .right => rntJointLeft nu D alpha L y₁.other (-x) y₀.other := rfl

@[simp, grind =] lemma rntJoint_apply (nu D alpha L : ℝ) (s y₁ : SplitSide) (x : ℝ)
    (y₀ : SplitSide) : rntJoint nu D alpha L s y₁ x y₀ = match s with
      | .left => rntJointLeft nu D alpha L y₁ x y₀
      | .right => rntJointLeft nu D alpha L y₁.other (-x) y₀.other := rfl

lemma rntJoint_left (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ) (y₀ : SplitSide) :
    rntJoint nu D alpha L .left y₁ x y₀ = rntJointLeft nu D alpha L y₁ x y₀ := rfl

lemma rntJoint_right (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ) (y₀ : SplitSide) :
    rntJoint nu D alpha L .right y₁ x y₀ = rntJointLeft nu D alpha L y₁.other (-x) y₀.other := rfl

/-- Parity inversion symmetry: `\Pi(-s L / 2, -y_1 \mid -x, -y_0) = \Pi(s L / 2, y_1 \mid x, y_0)`.
-/
theorem rntJoint_symm (nu D alpha L : ℝ) (s y₁ : SplitSide) (x : ℝ) (y₀ : SplitSide) :
    rntJoint nu D alpha L s.other y₁.other (-x) y₀.other = rntJoint nu D alpha L s y₁ x y₀ := by
  cases s <;> simp [rntJoint_apply]

/-- Unconditional left-exit splitting probability `\pi(x, y_0) = \pi_-(x, y_0) + \pi_+(x, y_0)`. -/
def rntMarginalLeft (nu D alpha L x : ℝ) (y₀ : SplitSide) : ℝ :=
  rntJointLeft nu D alpha L .left x y₀ + rntJointLeft nu D alpha L .right x y₀

lemma rntMarginalLeft_def : rntMarginalLeft = fun nu D alpha L x y₀ ↦
    rntJointLeft nu D alpha L .left x y₀ + rntJointLeft nu D alpha L .right x y₀ := rfl

@[simp, grind =] lemma rntMarginalLeft_apply (nu D alpha L x : ℝ) (y₀ : SplitSide) :
    rntMarginalLeft nu D alpha L x y₀ =
      rntJointLeft nu D alpha L .left x y₀ + rntJointLeft nu D alpha L .right x y₀ := rfl

/-! ### 3. ODEs, Boundary Conditions, Uniqueness, and Normalization -/

section ODEsAndUniqueness

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (c * z)) (c * Real.exp (c * x)) x :=
  (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c)).exp.congr_deriv (by dsimp [id]; ring)

private lemma hasDerivAt_rntSigma (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ) :
    HasDerivAt (rntSigma nu D alpha L y₁)
      (rntDecayRate nu D alpha * rntConst3 nu D alpha L y₁ *
          Real.exp (rntDecayRate nu D alpha * x) -
        rntDecayRate nu D alpha * rntConst2 nu D alpha L y₁ *
          Real.exp (-rntDecayRate nu D alpha * x)) x := by
  let k := rntDecayRate nu D alpha; let c1 := rntConst1 nu D alpha L y₁
  let c2 := rntConst2 nu D alpha L y₁; let c3 := rntConst3 nu D alpha L y₁
  rw [show rntSigma nu D alpha L y₁ = fun z ↦ c3 * Real.exp (k * z) + c2 * Real.exp (-k * z) + c1
    from funext fun z ↦ rntSigma_apply nu D alpha L y₁ z]
  exact (((hasDerivAt_exp_mul k x).const_mul c3 |>.add
    ((hasDerivAt_exp_mul (-k) x).const_mul c2)).add_const c1).congr_deriv (by ring)

private lemma hasDerivAt_deriv_rntSigma (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ) :
    HasDerivAt (deriv (rntSigma nu D alpha L y₁))
      (rntDecayRate nu D alpha ^ 2 * rntConst3 nu D alpha L y₁ *
          Real.exp (rntDecayRate nu D alpha * x) +
        rntDecayRate nu D alpha ^ 2 * rntConst2 nu D alpha L y₁ *
          Real.exp (-rntDecayRate nu D alpha * x)) x := by
  let k := rntDecayRate nu D alpha; let c2 := rntConst2 nu D alpha L y₁
  let c3 := rntConst3 nu D alpha L y₁
  rw [show deriv (rntSigma nu D alpha L y₁) = fun z ↦
      k * c3 * Real.exp (k * z) - k * c2 * Real.exp (-k * z) from
    funext fun z ↦ (hasDerivAt_rntSigma nu D alpha L y₁ z).deriv]
  exact (((hasDerivAt_exp_mul k x).const_mul (k * c3)).sub
    ((hasDerivAt_exp_mul (-k) x).const_mul (k * c2))).congr_deriv (by ring)

private lemma hasDerivAt_rntRho (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ)
    (hD : D ≠ 0) (hk : rntDecayRate nu D alpha ≠ 0) :
    HasDerivAt (rntRho nu D alpha L y₁)
      ((nu / D) * (rntConst3 nu D alpha L y₁ * Real.exp (rntDecayRate nu D alpha * x) +
          rntConst2 nu D alpha L y₁ * Real.exp (-rntDecayRate nu D alpha * x)) -
        (2 * alpha / nu) * rntConst1 nu D alpha L y₁) x := by
  let k := rntDecayRate nu D alpha; let c1 := rntConst1 nu D alpha L y₁
  let c2 := rntConst2 nu D alpha L y₁; let c3 := rntConst3 nu D alpha L y₁
  let c4 := rntConst4 nu D alpha L y₁
  rw [show rntRho nu D alpha L y₁ = fun z ↦ (nu / (D * k)) *
      (c4 + c3 * Real.exp (k * z) - c2 * Real.exp (-k * z)) - (2 * alpha / nu) * c1 * z from
    funext fun z ↦ rntRho_apply nu D alpha L y₁ z]
  have h1 := (((hasDerivAt_exp_mul k x).const_mul c3).const_add c4).sub
    ((hasDerivAt_exp_mul (-k) x).const_mul c2)
  have h2 : HasDerivAt (fun z ↦ (2 * alpha / nu) * c1 * z) ((2 * alpha / nu) * c1) x := by
    simpa using (hasDerivAt_id x).const_mul ((2 * alpha / nu) * c1)
  have hsub : ∀ a b : ℝ, (nu / (D * k)) * (a * k - b * -k) = (nu / D) * (a + b) := fun a b ↦ by
    have hk' : k ≠ 0 := hk; field_simp; ring
  have halg : (nu / (D * k)) * (c3 * (k * Real.exp (k * x)) - c2 * (-k * Real.exp (-k * x))) -
      (2 * alpha / nu) * c1 = (nu / D) * (c3 * Real.exp (k * x) + c2 * Real.exp (-k * x)) -
        (2 * alpha / nu) * c1 := by
    convert congrArg (· - (2 * alpha / nu) * c1)
      (hsub (c3 * Real.exp (k * x)) (c2 * Real.exp (-k * x))) using 2; ring
  exact ((h1.const_mul (nu / (D * k))).sub h2).congr_deriv halg

private lemma hasDerivAt_deriv_rntRho (nu D alpha L : ℝ) (y₁ : SplitSide) (x : ℝ)
    (hD : D ≠ 0) (hk : rntDecayRate nu D alpha ≠ 0) :
    HasDerivAt (deriv (rntRho nu D alpha L y₁))
      ((nu * rntDecayRate nu D alpha / D) *
        (rntConst3 nu D alpha L y₁ * Real.exp (rntDecayRate nu D alpha * x) -
          rntConst2 nu D alpha L y₁ * Real.exp (-rntDecayRate nu D alpha * x))) x := by
  let k := rntDecayRate nu D alpha; let c1 := rntConst1 nu D alpha L y₁
  let c2 := rntConst2 nu D alpha L y₁; let c3 := rntConst3 nu D alpha L y₁
  rw [show deriv (rntRho nu D alpha L y₁) = fun z ↦
      (nu / D) * (c3 * Real.exp (k * z) + c2 * Real.exp (-k * z)) - (2 * alpha / nu) * c1 from
    funext fun z ↦ (hasDerivAt_rntRho nu D alpha L y₁ z hD hk).deriv]
  exact (((((hasDerivAt_exp_mul k x).const_mul c3).add
    ((hasDerivAt_exp_mul (-k) x).const_mul c2)).const_mul (nu / D)).sub_const _).congr_deriv
    (by ring)

/-- Smoothness (`C^2`) of `rntSigma` on `ℝ`. -/
theorem contDiff_rntSigma (nu D alpha L : ℝ) (y₁ : SplitSide) :
    ContDiff ℝ 2 (rntSigma nu D alpha L y₁) := by
  rw [show rntSigma nu D alpha L y₁ = fun x ↦ rntConst3 nu D alpha L y₁ *
      Real.exp (rntDecayRate nu D alpha * x) + rntConst2 nu D alpha L y₁ *
      Real.exp (-rntDecayRate nu D alpha * x) + rntConst1 nu D alpha L y₁ from
    funext fun x ↦ rntSigma_apply nu D alpha L y₁ x]
  exact ((contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)).add
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp))).add contDiff_const

/-- Smoothness (`C^2`) of `rntRho` on `ℝ`. -/
theorem contDiff_rntRho (nu D alpha L : ℝ) (y₁ : SplitSide) :
    ContDiff ℝ 2 (rntRho nu D alpha L y₁) := by
  rw [show rntRho nu D alpha L y₁ = fun x ↦ (nu / (D * rntDecayRate nu D alpha)) *
      (rntConst4 nu D alpha L y₁ + rntConst3 nu D alpha L y₁ *
        Real.exp (rntDecayRate nu D alpha * x) -
        rntConst2 nu D alpha L y₁ * Real.exp (-rntDecayRate nu D alpha * x)) -
        (2 * alpha / nu) * rntConst1 nu D alpha L y₁ * x from
    funext fun x ↦ rntRho_apply nu D alpha L y₁ x]
  exact (contDiff_const.mul ((contDiff_const.add (contDiff_const.mul
    ((contDiff_const.mul contDiff_id).exp))).sub
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)))).sub
    (contDiff_const.mul contDiff_id)

/-- Smoothness (`C^2`) of `rntJointLeft` in the initial position `x`. -/
theorem contDiff_rntJointLeft (nu D alpha L : ℝ) (y₁ y₀ : SplitSide) :
    ContDiff ℝ 2 (fun x ↦ rntJointLeft nu D alpha L y₁ x y₀) := by
  rw [show (fun x ↦ rntJointLeft nu D alpha L y₁ x y₀) = fun x ↦
      (rntRho nu D alpha L y₁ x - y₀.sign * rntSigma nu D alpha L y₁ x) / 2 from
    funext fun x ↦ rntJointLeft_apply nu D alpha L y₁ x y₀]
  exact ((contDiff_rntRho nu D alpha L y₁).sub
    (contDiff_const.mul (contDiff_rntSigma nu D alpha L y₁))).div_const 2

/-- Density ODE `\eqref{app:eq:DensityODE}`: `d²ρ_{y₁}/dx² - (ν/D) dσ_{y₁}/dx = 0`. -/
theorem rntRho_ode {nu D alpha : ℝ} (L : ℝ) (y₁ : SplitSide) (x : ℝ)
    (hD : 0 < D) (halpha : 0 < alpha) :
    deriv (deriv (rntRho nu D alpha L y₁)) x -
      (nu / D) * deriv (rntSigma nu D alpha L y₁) x = 0 := by
  have hk : rntDecayRate nu D alpha ≠ 0 := (rntDecayRate_pos hD halpha).ne'
  rw [(hasDerivAt_deriv_rntRho nu D alpha L y₁ x hD.ne' hk).deriv,
    (hasDerivAt_rntSigma nu D alpha L y₁ x).deriv]; field_simp; ring

/-- Polarity ODE `\eqref{app:eq:PolarityODE}`:
`d²σ_{y₁}/dx² - (ν/D) dρ_{y₁}/dx - (2α/D) σ_{y₁}(x) = 0`. -/
theorem rntSigma_ode {nu D alpha : ℝ} (L : ℝ) (y₁ : SplitSide) (x : ℝ)
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    deriv (deriv (rntSigma nu D alpha L y₁)) x - (nu / D) * deriv (rntRho nu D alpha L y₁) x -
      (2 * alpha / D) * rntSigma nu D alpha L y₁ x = 0 := by
  have hk : 0 < rntDecayRate nu D alpha := rntDecayRate_pos hD halpha
  rw [(hasDerivAt_deriv_rntSigma nu D alpha L y₁ x).deriv,
    (hasDerivAt_rntRho nu D alpha L y₁ x hD.ne' hk.ne').deriv, rntSigma_apply,
    rntDecayRate_sq hD halpha.le]
  have hnu0 : nu ≠ 0 := hnu.ne'; field_simp; ring

private lemma rntParams_nonzeros {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) :
    rntDecayRate nu D alpha ≠ 0 ∧ Real.sinh (rntDecayRate nu D alpha * L / 2) ≠ 0 ∧
      (alpha * L / nu) * Real.cosh (rntDecayRate nu D alpha * L / 2) +
        (nu / (D * rntDecayRate nu D alpha)) *
          Real.sinh (rntDecayRate nu D alpha * L / 2) ≠ 0 := by
  have hk : 0 < rntDecayRate nu D alpha := rntDecayRate_pos hD halpha
  have hS : 0 < Real.sinh (rntDecayRate nu D alpha * L / 2) :=
    Real.sinh_pos_iff.mpr (by positivity)
  have hC : 0 < Real.cosh (rntDecayRate nu D alpha * L / 2) := Real.cosh_pos _
  have hden : 0 < (alpha * L / nu) * Real.cosh (rntDecayRate nu D alpha * L / 2) +
      (nu / (D * rntDecayRate nu D alpha)) * Real.sinh (rntDecayRate nu D alpha * L / 2) := by
    positivity
  exact ⟨hk.ne', hS.ne', hden.ne'⟩

private lemma rntSigma_alg {A B C S : ℝ} (hS : S ≠ 0) (hden : A * C + B * S ≠ 0)
    (y₁ s : SplitSide) :
    let c1 := (1 / 2) * ((C - y₁.sign * B * S) / (A * C + B * S));
    let c2 := -(y₁.sign / 4) * ((A + y₁.sign) / (A * C + B * S) + S⁻¹);
    let c3 := -(y₁.sign / 4) * ((A + y₁.sign) / (A * C + B * S) - S⁻¹);
    c3 * (if s = .left then C - S else C + S) + c2 * (if s = .left then C + S else C - S) + c1 =
      if s = .left then -y₁.sign else 0 := by
  have hden' : S * B + C * A ≠ 0 := fun h ↦ hden (by linarith)
  cases s <;> cases y₁ <;>
    (simp only [SplitSide.sign_left, SplitSide.sign_right, reduceCtorEq, ↓reduceIte];
     field_simp; ring)

private lemma rntRho_alg {A B C S : ℝ} (hB : B ≠ 0) (hS : S ≠ 0) (hden : A * C + B * S ≠ 0)
    (y₁ s : SplitSide) :
    let c1 := (1 / 2) * ((C - y₁.sign * B * S) / (A * C + B * S));
    let c2 := -(y₁.sign / 4) * ((A + y₁.sign) / (A * C + B * S) + S⁻¹);
    let c3 := -(y₁.sign / 4) * ((A + y₁.sign) / (A * C + B * S) - S⁻¹);
    let c4 := (1 / 2) * (B⁻¹ - y₁.sign * (C / S));
    B * (c4 + c3 * (if s = .left then C - S else C + S) -
      c2 * (if s = .left then C + S else C - S)) - (if s = .left then -A else A) * c1 =
      if s = .left then 1 else 0 := by
  have hden1 : C * A + B * S ≠ 0 := fun h ↦ hden (by linarith)
  have hden2 : S * B + C * A ≠ 0 := fun h ↦ hden (by linarith)
  cases s <;> cases y₁ <;>
    (simp only [SplitSide.sign_left, SplitSide.sign_right, reduceCtorEq, ↓reduceIte];
     field_simp [hden1, hden2]; ring)

private lemma rntRho_zero_alg {A B C S : ℝ} (hB : B ≠ 0) (hS : S ≠ 0) :
    let c2 := -((-1 : ℝ) / 4) * ((A + -1) / (A * C + B * S) + S⁻¹);
    let c3 := -((-1 : ℝ) / 4) * ((A + -1) / (A * C + B * S) - S⁻¹);
    let c4 := (1 / 2) * (B⁻¹ - (-1 : ℝ) * (C / S));
    B * (c4 + c3 - c2) = (1 + B * ((C - 1) / S)) / 2 := by field_simp; ring

private lemma exp_rnt_endpoint (k L : ℝ) :
    Real.exp (k * (-1 * (L / 2))) = Real.cosh (k * L / 2) - Real.sinh (k * L / 2) ∧
      Real.exp (-k * (-1 * (L / 2))) = Real.cosh (k * L / 2) + Real.sinh (k * L / 2) ∧
      Real.exp (k * (1 * (L / 2))) = Real.cosh (k * L / 2) + Real.sinh (k * L / 2) ∧
      Real.exp (-k * (1 * (L / 2))) = Real.cosh (k * L / 2) - Real.sinh (k * L / 2) :=
  ⟨by rw [show k * (-1 * (L / 2)) = -(k * L / 2) by ring]; exact (Real.cosh_sub_sinh _).symm,
   by rw [show -k * (-1 * (L / 2)) = k * L / 2 by ring]; exact (Real.cosh_add_sinh _).symm,
   by rw [show k * (1 * (L / 2)) = k * L / 2 by ring]; exact (Real.cosh_add_sinh _).symm,
   by rw [show -k * (1 * (L / 2)) = -(k * L / 2) by ring]; exact (Real.cosh_sub_sinh _).symm⟩

private lemma rntSigma_at_endpoint {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) (y₁ s : SplitSide) :
    rntSigma nu D alpha L y₁ (s.sign * (L / 2)) = if s = .left then -y₁.sign else 0 := by
  obtain ⟨_, hS, hden⟩ := rntParams_nonzeros hnu hD halpha hL
  have halg := rntSigma_alg (A := alpha * L / nu) (B := nu / (D * rntDecayRate nu D alpha))
    (C := Real.cosh (rntDecayRate nu D alpha * L / 2)) hS hden y₁ s
  obtain ⟨he1, he2, he3, he4⟩ := exp_rnt_endpoint (rntDecayRate nu D alpha) L
  simp only [rntSigma_apply, rntConst1_apply, rntConst2_apply, rntConst3_apply]
  cases s
  · simp only [SplitSide.sign_left, ↓reduceIte] at halg ⊢; rw [he1, he2]; exact halg
  · simp only [SplitSide.sign_right, reduceCtorEq, ↓reduceIte] at halg ⊢; rw [he3, he4]; exact halg

private lemma rntRho_at_endpoint {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) (y₁ s : SplitSide) :
    rntRho nu D alpha L y₁ (s.sign * (L / 2)) = if s = .left then 1 else 0 := by
  obtain ⟨_, hS, hden⟩ := rntParams_nonzeros hnu hD halpha hL
  have hB : nu / (D * rntDecayRate nu D alpha) ≠ 0 := by positivity
  have halg := rntRho_alg hB hS hden y₁ s
  rw [show (nu / (D * rntDecayRate nu D alpha))⁻¹ = D * rntDecayRate nu D alpha / nu by
    field_simp] at halg
  obtain ⟨he1, he2, he3, he4⟩ := exp_rnt_endpoint (rntDecayRate nu D alpha) L
  rw [rntRho_apply]
  cases s
  · rw [SplitSide.sign_left, show (2 * alpha / nu) * rntConst1 nu D alpha L y₁ * (-1 * (L / 2)) =
      -(alpha * L / nu) * rntConst1 nu D alpha L y₁ by ring]
    simp only [rntConst1_apply, rntConst2_apply, rntConst3_apply, rntConst4_apply]
    simp only [↓reduceIte] at halg; rw [he1, he2]; exact halg
  · rw [SplitSide.sign_right, show (2 * alpha / nu) * rntConst1 nu D alpha L y₁ * (1 * (L / 2)) =
      (alpha * L / nu) * rntConst1 nu D alpha L y₁ by ring]
    simp only [rntConst1_apply, rntConst2_apply, rntConst3_apply, rntConst4_apply]
    simp only [reduceCtorEq, ↓reduceIte] at halg ⊢; rw [he3, he4]; exact halg

/-- Left boundary condition `\sigma_{y_1}(-L/2) = -y_1`
(`\eqref{app:eq:SplitProbDensityPolarityBoundaryConditions}`). -/
theorem rntSigma_left_boundary {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) (y₁ : SplitSide) :
    rntSigma nu D alpha L y₁ (-L / 2) = -y₁.sign := by
  have h := rntSigma_at_endpoint hnu hD halpha hL y₁ .left
  rw [SplitSide.sign_left, neg_one_mul, ← neg_div] at h; simpa only [↓reduceIte] using h

/-- Right boundary condition `\sigma_{y_1}(L/2) = 0`
(`\eqref{app:eq:SplitProbDensityPolarityBoundaryConditions}`). -/
theorem rntSigma_right_boundary {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) (y₁ : SplitSide) :
    rntSigma nu D alpha L y₁ (L / 2) = 0 := by
  have h := rntSigma_at_endpoint hnu hD halpha hL y₁ .right
  rw [SplitSide.sign_right, one_mul] at h; simpa only [reduceCtorEq, ↓reduceIte] using h

/-- Left boundary condition `\rho_{y_1}(-L/2) = 1`
(`\eqref{app:eq:SplitProbDensityPolarityBoundaryConditions}`). -/
theorem rntRho_left_boundary {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) (y₁ : SplitSide) :
    rntRho nu D alpha L y₁ (-L / 2) = 1 := by
  have h := rntRho_at_endpoint hnu hD halpha hL y₁ .left
  rw [SplitSide.sign_left, neg_one_mul, ← neg_div] at h; simpa only [↓reduceIte] using h

/-- Right boundary condition `\rho_{y_1}(L/2) = 0`
(`\eqref{app:eq:SplitProbDensityPolarityBoundaryConditions}`). -/
theorem rntRho_right_boundary {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) (y₁ : SplitSide) :
    rntRho nu D alpha L y₁ (L / 2) = 0 := by
  have h := rntRho_at_endpoint hnu hD halpha hL y₁ .right
  rw [SplitSide.sign_right, one_mul] at h; simpa only [reduceCtorEq, ↓reduceIte] using h

private lemma deriv_rntJointLeft_eq {nu D alpha L : ℝ} (y₁ y₀ : SplitSide) (x : ℝ) :
    deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z y₀) x =
      (deriv (rntRho nu D alpha L y₁) x - y₀.sign * deriv (rntSigma nu D alpha L y₁) x) / 2 := by
  have hr := ((contDiff_rntRho nu D alpha L y₁).differentiable (by decide) x).hasDerivAt
  have hs := ((contDiff_rntSigma nu D alpha L y₁).differentiable (by decide) x).hasDerivAt
  rw [show (fun z ↦ rntJointLeft nu D alpha L y₁ z y₀) = fun z ↦
      (rntRho nu D alpha L y₁ z - y₀.sign * rntSigma nu D alpha L y₁ z) / 2 from
    funext fun z ↦ rntJointLeft_apply nu D alpha L y₁ z y₀]
  exact ((hr.sub (hs.const_mul y₀.sign)).div_const 2).deriv

private lemma deriv2_rntJointLeft_eq {nu D alpha L : ℝ} (y₁ y₀ : SplitSide) (x : ℝ) :
    deriv (deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z y₀)) x =
      (deriv (deriv (rntRho nu D alpha L y₁)) x -
        y₀.sign * deriv (deriv (rntSigma nu D alpha L y₁)) x) / 2 := by
  have hr1 := ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_rntRho nu D alpha L y₁)).2.2
  have hs1 := ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_rntSigma nu D alpha L y₁)).2.2
  rw [show deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z y₀) = fun z ↦
      (deriv (rntRho nu D alpha L y₁) z - y₀.sign * deriv (rntSigma nu D alpha L y₁) z) / 2 from
    funext fun z ↦ deriv_rntJointLeft_eq y₁ y₀ z]
  exact (((hr1.differentiable one_ne_zero x).hasDerivAt.sub
    ((hs1.differentiable one_ne_zero x).hasDerivAt.const_mul y₀.sign)).div_const 2).deriv

private lemma rntRho_sigma_scaled_odes {nu D alpha : ℝ} (L : ℝ) (y₁ : SplitSide) (x : ℝ)
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    D * deriv (deriv (rntRho nu D alpha L y₁)) x - nu * deriv (rntSigma nu D alpha L y₁) x = 0 ∧
      D * deriv (deriv (rntSigma nu D alpha L y₁)) x -
        nu * deriv (rntRho nu D alpha L y₁) x - 2 * alpha * rntSigma nu D alpha L y₁ x = 0 := by
  have hD0 : D ≠ 0 := hD.ne'
  refine ⟨?_, ?_⟩
  · have hmul := congrArg (D * ·) (rntRho_ode (nu := nu) L y₁ x hD halpha); rw [mul_zero] at hmul
    calc D * deriv (deriv (rntRho nu D alpha L y₁)) x - nu * deriv (rntSigma nu D alpha L y₁) x
        = D * (deriv (deriv (rntRho nu D alpha L y₁)) x -
            (nu / D) * deriv (rntSigma nu D alpha L y₁) x) := by field_simp
      _ = 0 := hmul
  · have hmul := congrArg (D * ·) (rntSigma_ode L y₁ x hnu hD halpha); rw [mul_zero] at hmul
    calc D * deriv (deriv (rntSigma nu D alpha L y₁)) x -
          nu * deriv (rntRho nu D alpha L y₁) x - 2 * alpha * rntSigma nu D alpha L y₁ x
        = D * (deriv (deriv (rntSigma nu D alpha L y₁)) x - (nu / D) *
            deriv (rntRho nu D alpha L y₁) x - (2 * alpha / D) * rntSigma nu D alpha L y₁ x) := by
          field_simp
      _ = 0 := hmul

/-- Right-mover coupled backward Kolmogorov ODE
(`\eqref{app:eq:SplittingProbCoupledODEsRightMover}`):
`\nu \partial_x \pi_{y_1}(x, +) + D \partial_x^2 \pi_{y_1}(x, +) +`
`\alpha (\pi_{y_1}(x, -) - \pi_{y_1}(x, +)) = 0`. -/
theorem rntJointLeft_right_ode {nu D alpha : ℝ} (L : ℝ) (y₁ : SplitSide) (x : ℝ)
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    nu * deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z .right) x +
      D * deriv (deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z .right)) x +
      alpha * (rntJointLeft nu D alpha L y₁ x .left - rntJointLeft nu D alpha L y₁ x .right) =
        0 := by
  obtain ⟨hρ', hσ'⟩ := rntRho_sigma_scaled_odes L y₁ x hnu hD halpha
  rw [deriv_rntJointLeft_eq, deriv2_rntJointLeft_eq, rntJointLeft_sub_eq_rntSigma]
  simp only [SplitSide.sign_right]; linarith

/-- Left-mover coupled backward Kolmogorov ODE (`\eqref{app:eq:SplittingProbCoupledODEsLeftMover}`):
`-\nu \partial_x \pi_{y_1}(x, -) + D \partial_x^2 \pi_{y_1}(x, -) +`
`\alpha (\pi_{y_1}(x, +) - \pi_{y_1}(x, -)) = 0`. -/
theorem rntJointLeft_left_ode {nu D alpha : ℝ} (L : ℝ) (y₁ : SplitSide) (x : ℝ)
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    -nu * deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z .left) x +
      D * deriv (deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z .left)) x +
      alpha * (rntJointLeft nu D alpha L y₁ x .right - rntJointLeft nu D alpha L y₁ x .left) =
        0 := by
  obtain ⟨hρ', hσ'⟩ := rntRho_sigma_scaled_odes L y₁ x hnu hD halpha
  rw [deriv_rntJointLeft_eq, deriv2_rntJointLeft_eq,
    show rntJointLeft nu D alpha L y₁ x .right - rntJointLeft nu D alpha L y₁ x .left =
      -rntSigma nu D alpha L y₁ x by linarith [rntJointLeft_sub_eq_rntSigma nu D alpha L y₁ x]]
  simp only [SplitSide.sign_left]; linarith

/-- Unified matrix-generator form of `\eqref{app:eq:SplittingProbCoupledODEs}` with
`rntGenerator alpha`. -/
theorem rntJointLeft_generator_ode {nu D alpha : ℝ} (L : ℝ) (y₁ : SplitSide) (x : ℝ)
    (y₀ : SplitSide) (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    D * deriv (deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z y₀)) x +
      (nu * y₀.sign) * deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z y₀) x +
      ∑ y', rntGenerator alpha y₀ y' * rntJointLeft nu D alpha L y₁ x y' = 0 := by
  cases y₀
  · simp only [sum_splitSide, rntGenerator_apply, SplitSide.sign_left, ↓reduceIte,
      show (SplitSide.left = SplitSide.right) ↔ False by decide]
    linarith [rntJointLeft_left_ode (nu := nu) L y₁ x hnu hD halpha]
  · simp only [sum_splitSide, rntGenerator_apply, SplitSide.sign_right, ↓reduceIte,
      show (SplitSide.right = SplitSide.left) ↔ False by decide]
    linarith [rntJointLeft_right_ode (nu := nu) L y₁ x hnu hD halpha]

/-- Left boundary condition `\pi_{y_1}(-L/2, y_0) = \delta_{y_1, y_0}`
(`\eqref{app:eq:SplitProbBoundaryConditions}`). -/
theorem rntJointLeft_left_boundary {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) (y₁ y₀ : SplitSide) :
    rntJointLeft nu D alpha L y₁ (-L / 2) y₀ = if y₁ = y₀ then 1 else 0 := by
  rw [rntJointLeft_apply, rntRho_left_boundary hnu hD halpha hL,
    rntSigma_left_boundary hnu hD halpha hL]
  cases y₁ <;> cases y₀ <;> norm_num

/-- Right boundary condition `\pi_{y_1}(L/2, y_0) = 0`
(`\eqref{app:eq:SplitProbBoundaryConditions}`). -/
theorem rntJointLeft_right_boundary {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) (y₁ y₀ : SplitSide) :
    rntJointLeft nu D alpha L y₁ (L / 2) y₀ = 0 := by
  rw [rntJointLeft_apply, rntRho_right_boundary hnu hD halpha hL,
    rntSigma_right_boundary hnu hD halpha hL]; ring

/-- Absorbing Dirichlet boundary conditions (`IsDirichletSplitBC`) for `rntJoint` on `[-L/2, L/2]`.
-/
theorem isDirichletSplitBC_rntJoint {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) (y₁ y₀ : SplitSide) :
    IsDirichletSplitBC (-L / 2) (L / 2) (if y₁ = y₀ then 1 else 0)
      (fun s x ↦ rntJoint nu D alpha L s y₁ x y₀) := by
  rw [isDirichletSplitBC_iff]; intro s; cases s
  · simp only [SplitSide.coord_left, SplitSide.other_left, SplitSide.coord_right, rntJoint_left]
    exact ⟨rntJointLeft_left_boundary hnu hD halpha hL y₁ y₀,
      rntJointLeft_right_boundary hnu hD halpha hL y₁ y₀⟩
  · simp only [SplitSide.coord_right, SplitSide.other_right, SplitSide.coord_left, rntJoint_right]
    have hother : (if y₁.other = y₀.other then (1 : ℝ) else 0) = if y₁ = y₀ then 1 else 0 := by
      cases y₁ <;> cases y₀ <;> simp
    rw [show -(-L / 2) = L / 2 by ring, show -(L / 2) = -L / 2 by ring]
    refine ⟨?_, rntJointLeft_right_boundary hnu hD halpha hL y₁.other y₀.other⟩
    rw [← hother]; exact rntJointLeft_left_boundary hnu hD halpha hL y₁.other y₀.other

/-- **Uniqueness of the run-and-tumble joint splitting probability**: any solution `u` continuous on
`[-L/2, L/2]` and twice differentiable on `(-L/2, L/2)` satisfying
`\eqref{app:eq:SplittingProbCoupledODEs}` and `\eqref{app:eq:SplitProbBoundaryConditions}`
coincides with `rntJointLeft nu D alpha L y₁` on `[-L/2, L/2]`, by
`eq_zero_of_cooperative_elliptic_dirichlet`. -/
theorem eq_rntJointLeft_of_coupledODE {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) (y₁ : SplitSide)
    {u : ℝ → SplitSide → ℝ}
    (hu_cont : ∀ y₀, ContinuousOn (fun x ↦ u x y₀) (Icc (-L / 2) (L / 2)))
    (hu_diff₁ : ∀ y₀, ∀ x ∈ Ioo (-L / 2) (L / 2), DifferentiableAt ℝ (fun z ↦ u z y₀) x)
    (hu_diff₂ : ∀ y₀, ∀ x ∈ Ioo (-L / 2) (L / 2),
      DifferentiableAt ℝ (deriv (fun z ↦ u z y₀)) x)
    (hright : ∀ x ∈ Ioo (-L / 2) (L / 2),
      nu * deriv (fun z ↦ u z .right) x + D * deriv (deriv (fun z ↦ u z .right)) x +
        alpha * (u x .left - u x .right) = 0)
    (hleft : ∀ x ∈ Ioo (-L / 2) (L / 2),
      -nu * deriv (fun z ↦ u z .left) x + D * deriv (deriv (fun z ↦ u z .left)) x +
        alpha * (u x .right - u x .left) = 0)
    (hbc_left : ∀ y₀, u (-L / 2) y₀ = if y₁ = y₀ then 1 else 0)
    (hbc_right : ∀ y₀, u (L / 2) y₀ = 0) :
    ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y₀, u x y₀ = rntJointLeft nu D alpha L y₁ x y₀ := by
  let w : ℝ → SplitSide → ℝ := fun x y₀ ↦ u x y₀ - rntJointLeft nu D alpha L y₁ x y₀
  have hpi₁ : ∀ y₀ x, DifferentiableAt ℝ (fun z ↦ rntJointLeft nu D alpha L y₁ z y₀) x :=
    fun y₀ x ↦ (contDiff_rntJointLeft nu D alpha L y₁ y₀).differentiable (by decide) x
  have hpi₂ : ∀ y₀ x, DifferentiableAt ℝ (deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z y₀)) x :=
    fun y₀ x ↦ (((contDiff_succ_iff_deriv (n := 1)).mp
      (contDiff_rntJointLeft nu D alpha L y₁ y₀)).2.2).differentiable one_ne_zero x
  have hwd₁ : ∀ y₀, ∀ x ∈ Ioo (-L / 2) (L / 2), deriv (fun z ↦ w z y₀) x =
      deriv (fun z ↦ u z y₀) x - deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z y₀) x :=
    fun y₀ x hx ↦ ((hu_diff₁ y₀ x hx).hasDerivAt.sub (hpi₁ y₀ x).hasDerivAt).deriv
  have hwev : ∀ y₀, ∀ x ∈ Ioo (-L / 2) (L / 2), deriv (fun z ↦ w z y₀) =ᶠ[𝓝 x] fun z ↦
      deriv (fun t ↦ u t y₀) z - deriv (fun t ↦ rntJointLeft nu D alpha L y₁ t y₀) z :=
    fun y₀ x hx ↦ Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz ↦ hwd₁ y₀ z hz)
  have hwd₂ : ∀ y₀, ∀ x ∈ Ioo (-L / 2) (L / 2), deriv (deriv (fun z ↦ w z y₀)) x =
      deriv (deriv (fun z ↦ u z y₀)) x -
        deriv (deriv (fun z ↦ rntJointLeft nu D alpha L y₁ z y₀)) x := fun y₀ x hx ↦ by
    rw [(hwev y₀ x hx).deriv_eq]
    exact ((hu_diff₂ y₀ x hx).hasDerivAt.sub (hpi₂ y₀ x).hasDerivAt).deriv
  have hgen := isMarkovGenerator_rntGenerator halpha.le
  have hzero := eq_zero_of_cooperative_elliptic_dirichlet (S := SplitSide)
    (a := -L / 2) (b := L / 2) (D := D) (by linarith) hD (u := w)
    (b_drift := fun _ y₀ ↦ nu * y₀.sign) (Q := fun _ ↦ rntGenerator alpha)
    (fun y₀ ↦ (hu_cont y₀).sub (contDiff_rntJointLeft nu D alpha L y₁ y₀).continuous.continuousOn)
    (fun y₀ x hx ↦ (hu_diff₁ y₀ x hx).sub (hpi₁ y₀ x))
    (fun y₀ x hx ↦ by
      rw [(hwev y₀ x hx).differentiableAt_iff]; exact (hu_diff₂ y₀ x hx).sub (hpi₂ y₀ x))
    (fun _ _ y y' hyy' ↦ hgen.offDiag hyy') (fun _ _ y ↦ (hgen.row_sum y).le)
    ⟨nu, fun _ _ y ↦ by cases y <;> simp [abs_of_pos hnu]⟩
    ⟨alpha, fun _ _ y ↦ by cases y <;> simp [rntGenerator_apply]⟩
    (fun x hx y₀ ↦ by
      rw [hwd₁ y₀ x hx, hwd₂ y₀ x hx]
      have hode_pi := rntJointLeft_generator_ode (nu := nu) L y₁ x y₀ hnu hD halpha
      have hode_u : D * deriv (deriv (fun z ↦ u z y₀)) x + (nu * y₀.sign) *
          deriv (fun z ↦ u z y₀) x + ∑ y', rntGenerator alpha y₀ y' * u x y' = 0 := by
        cases y₀
        · simp only [sum_splitSide, rntGenerator_apply, SplitSide.sign_left, ↓reduceIte,
            show (SplitSide.left = SplitSide.right) ↔ False by decide]; linarith [hleft x hx]
        · simp only [sum_splitSide, rntGenerator_apply, SplitSide.sign_right, ↓reduceIte,
            show (SplitSide.right = SplitSide.left) ↔ False by decide]; linarith [hright x hx]
      have hsum_sub : ∑ y', rntGenerator alpha y₀ y' * w x y' =
          ∑ y', rntGenerator alpha y₀ y' * u x y' -
            ∑ y', rntGenerator alpha y₀ y' * rntJointLeft nu D alpha L y₁ x y' := by
        simp only [w, mul_sub, Finset.sum_sub_distrib]
      rw [hsum_sub]; linarith)
    (fun y₀ ↦ by simp only [w, hbc_left y₀, rntJointLeft_left_boundary hnu hD halpha hL y₁ y₀,
      sub_self])
    (fun y₀ ↦ by simp only [w, hbc_right y₀, rntJointLeft_right_boundary hnu hD halpha hL y₁ y₀,
      sub_self])
  intro x hx y₀; linarith [hzero x hx y₀]

/-- $C^2$ specialization of `eq_rntJointLeft_of_coupledODE` for globally `ContDiff ℝ 2`
solutions. -/
theorem eq_rntJointLeft_of_contDiff {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) (y₁ : SplitSide)
    {u : ℝ → SplitSide → ℝ} (hu : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u x y₀))
    (hright : ∀ x ∈ Ioo (-L / 2) (L / 2),
      nu * deriv (fun z ↦ u z .right) x + D * deriv (deriv (fun z ↦ u z .right)) x +
        alpha * (u x .left - u x .right) = 0)
    (hleft : ∀ x ∈ Ioo (-L / 2) (L / 2),
      -nu * deriv (fun z ↦ u z .left) x + D * deriv (deriv (fun z ↦ u z .left)) x +
        alpha * (u x .right - u x .left) = 0)
    (hbc_left : ∀ y₀, u (-L / 2) y₀ = if y₁ = y₀ then 1 else 0)
    (hbc_right : ∀ y₀, u (L / 2) y₀ = 0) :
    ∀ x ∈ Icc (-L / 2) (L / 2), ∀ y₀, u x y₀ = rntJointLeft nu D alpha L y₁ x y₀ :=
  eq_rntJointLeft_of_coupledODE hnu hD halpha hL y₁
    (fun y₀ ↦ (hu y₀).continuous.continuousOn) (fun y₀ x _ ↦ (hu y₀).differentiable (by decide) x)
    (fun y₀ x _ ↦ ((contDiff_succ_iff_deriv (n := 1)).mp (hu y₀)).2.2.differentiable
      one_ne_zero x) hright hleft hbc_left hbc_right

/-- Coincidence of `marginalSplit Measure.count (rntJoint ...)` at `.left` with
`rntMarginalLeft`. -/
theorem marginalSplit_rntJoint_left (nu D alpha L x : ℝ) (y₀ : SplitSide) :
    marginalSplit Measure.count (rntJoint nu D alpha L) .left x y₀ =
      rntMarginalLeft nu D alpha L x y₀ := by
  simp only [marginalSplit_apply, integral_count, sum_splitSide, rntJoint_left,
    rntMarginalLeft_apply]

/-- Evaluation of `marginalSplit Measure.count (rntJoint ...)` at `.right` via parity symmetry. -/
theorem marginalSplit_rntJoint_right (nu D alpha L x : ℝ) (y₀ : SplitSide) :
    marginalSplit Measure.count (rntJoint nu D alpha L) .right x y₀ =
      rntMarginalLeft nu D alpha L (-x) y₀.other := by
  simp only [marginalSplit_apply, integral_count, sum_splitSide, rntJoint_right,
    SplitSide.other_left, SplitSide.other_right, rntMarginalLeft_apply, add_comm]

private lemma rntConst2_add_eq_rntConst3_add (nu D alpha L : ℝ) :
    rntConst2 nu D alpha L .left + rntConst2 nu D alpha L .right =
      rntConst3 nu D alpha L .left + rntConst3 nu D alpha L .right := by
  simp only [rntConst2_apply, rntConst3_apply, SplitSide.sign_left, SplitSide.sign_right]; ring

private lemma rntConst4_add (nu D alpha L : ℝ) :
    rntConst4 nu D alpha L .left + rntConst4 nu D alpha L .right =
      D * rntDecayRate nu D alpha / nu := by
  simp only [rntConst4_apply, SplitSide.sign_left, SplitSide.sign_right]; ring

private lemma rntSigma_add_symm (nu D alpha L x : ℝ) :
    rntSigma nu D alpha L .left (-x) + rntSigma nu D alpha L .right (-x) =
      rntSigma nu D alpha L .left x + rntSigma nu D alpha L .right x := by
  have h23 := rntConst2_add_eq_rntConst3_add nu D alpha L
  simp only [rntSigma_apply, mul_neg, neg_mul, neg_neg]
  linarith [show (rntConst3 nu D alpha L .left + rntConst3 nu D alpha L .right) *
      Real.exp (-(rntDecayRate nu D alpha * x)) +
      (rntConst2 nu D alpha L .left + rntConst2 nu D alpha L .right) *
      Real.exp (rntDecayRate nu D alpha * x) =
      (rntConst3 nu D alpha L .left + rntConst3 nu D alpha L .right) *
      Real.exp (rntDecayRate nu D alpha * x) +
      (rntConst2 nu D alpha L .left + rntConst2 nu D alpha L .right) *
      Real.exp (-(rntDecayRate nu D alpha * x)) by rw [h23]; ring]

private lemma rntRho_add_symm {nu D alpha : ℝ} (L x : ℝ)
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    (rntRho nu D alpha L .left x + rntRho nu D alpha L .right x) +
      (rntRho nu D alpha L .left (-x) + rntRho nu D alpha L .right (-x)) = 2 := by
  have hk : rntDecayRate nu D alpha ≠ 0 := (rntDecayRate_pos hD halpha).ne'
  have h23 := rntConst2_add_eq_rntConst3_add nu D alpha L
  have hprod : (nu / (D * rntDecayRate nu D alpha)) *
      (rntConst4 nu D alpha L .left + rntConst4 nu D alpha L .right) = 1 := by
    rw [rntConst4_add]; field_simp
  simp only [rntRho_apply, mul_neg, neg_mul, neg_neg]
  linear_combination 2 * hprod - (nu / (D * rntDecayRate nu D alpha)) *
    (Real.exp (rntDecayRate nu D alpha * x) + Real.exp (-(rntDecayRate nu D alpha * x))) * h23

/-- Complementarity `\pi(x, y_0) + \pi(-x, -y_0) = 1`. -/
theorem rntMarginalLeft_add_symm_eq_one {nu D alpha : ℝ} (L x : ℝ) (y₀ : SplitSide)
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    rntMarginalLeft nu D alpha L x y₀ + rntMarginalLeft nu D alpha L (-x) y₀.other = 1 := by
  have hσ := rntSigma_add_symm nu D alpha L x
  have hρ := rntRho_add_symm L x hnu hD halpha
  have hσ_mul := congrArg (y₀.sign * ·) hσ
  simp only [rntMarginalLeft_apply, rntJointLeft_apply, SplitSide.sign_other]; linarith

/-- Right-exit marginal splitting probability equals `1 - \pi(x, y_0)`. -/
theorem marginalSplit_rntJoint_right_eq_one_sub {nu D alpha : ℝ} (L x : ℝ) (y₀ : SplitSide)
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    marginalSplit Measure.count (rntJoint nu D alpha L) .right x y₀ =
      1 - rntMarginalLeft nu D alpha L x y₀ := by
  rw [marginalSplit_rntJoint_right]; linarith [rntMarginalLeft_add_symm_eq_one L x y₀ hnu hD halpha]

/-- Full normalization `\sum_{s, y_1} \Pi(s, y_1 \mid x, y_0) = 1`. -/
theorem sum_marginalSplit_rntJoint_eq_one {nu D alpha : ℝ} (L x : ℝ) (y₀ : SplitSide)
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    ∑ s : SplitSide, marginalSplit Measure.count (rntJoint nu D alpha L) s x y₀ = 1 := by
  rw [sum_splitSide, marginalSplit_rntJoint_left,
    marginalSplit_rntJoint_right_eq_one_sub L x y₀ hnu hD halpha]; ring

end ODEsAndUniqueness

/-! ### 4. Bayesian Conditional Splitting Probabilities and Asymptotic Limits -/

section BayesianInference

/-- Symmetric uniform initial velocity prior `P_{\mathrm{init}}(-1) = P_{\mathrm{init}}(+1) = 1/2`
on `SplitSide`. -/
def rntUniformPrior : Measure SplitSide := (1 / 2 : ℝ≥0∞) • Measure.count

lemma rntUniformPrior_def :
    rntUniformPrior = (1 / 2 : ℝ≥0∞) • (Measure.count : Measure SplitSide) := rfl

@[simp, grind =] lemma rntUniformPrior_apply (A : Set SplitSide) :
    rntUniformPrior A = (1 / 2 : ℝ≥0∞) * Measure.count A := rfl

instance isProbabilityMeasure_rntUniformPrior : IsProbabilityMeasure rntUniformPrior := by
  constructor
  rw [rntUniformPrior_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    show Fintype.card SplitSide = 2 by decide]
  norm_num [one_div, ENNReal.inv_mul_cancel]

/-- Each singleton has probability `1 / 2` under `rntUniformPrior`. -/
theorem rntUniformPrior_real_singleton (y : SplitSide) : rntUniformPrior.real {y} = 1 / 2 := by
  rw [measureReal_def, rntUniformPrior_apply, Measure.count_singleton' (measurableSet_singleton y),
    mul_one]; norm_num

private lemma integral_dirac_prod_splitSide (μY : Measure SplitSide) [IsFiniteMeasure μY]
    (x₀ : ℝ) (f : ℝ → SplitSide → ℝ) :
    ∫ p : ℝ × SplitSide, f p.1 p.2 ∂((Measure.dirac x₀).prod μY) =
      μY.real {.left} * f x₀ .left + μY.real {.right} * f x₀ .right := by
  let g : ℝ × SplitSide → ℝ := fun p ↦ if p.2 = .left then f x₀ .left else f x₀ .right
  have hmk : Measurable (Prod.mk x₀ : SplitSide → ℝ × SplitSide) :=
    measurable_const.prodMk measurable_id
  have hmeas_fst : MeasurableSet {p : ℝ × SplitSide | p.1 = x₀} :=
    measurable_fst (measurableSet_singleton x₀)
  have h_ae : ∀ᵐ p ∂((Measure.dirac x₀).prod μY), p.1 = x₀ := by
    rw [Measure.dirac_prod, ae_map_iff hmk.aemeasurable hmeas_fst]
    exact Eventually.of_forall fun _ ↦ rfl
  have hcongr : (fun p : ℝ × SplitSide ↦ f p.1 p.2) =ᵐ[(Measure.dirac x₀).prod μY] g := by
    filter_upwards [h_ae] with p hp; cases hp2 : p.2 <;> simp [g, hp, hp2]
  rw [integral_congr_ae hcongr, Measure.dirac_prod]
  have hg_meas : Measurable g :=
    (measurable_of_finite (fun y : SplitSide ↦ if y = .left then f x₀ .left else f x₀ .right)).comp
      measurable_snd
  rw [integral_map hmk.aemeasurable hg_meas.aestronglyMeasurable,
    integral_fintype Integrable.of_finite, sum_splitSide]
  simp [g, smul_eq_mul, mul_comm]

/-- General Bayes update formula (`condSplitPrior`) for `rntJoint` with point-mass spatial
initialization at `x₀` and finite velocity prior `μY_init`. -/
theorem condSplitPrior_rntJoint_dirac (μY_init : Measure SplitSide) [IsFiniteMeasure μY_init]
    (nu D alpha L x₀ : ℝ) (s y₁ : SplitSide) :
    condSplitPrior Measure.count ((Measure.dirac x₀).prod μY_init) (rntJoint nu D alpha L) s y₁ =
      (rntJoint nu D alpha L s y₁ x₀ .left * μY_init.real {.left} +
          rntJoint nu D alpha L s y₁ x₀ .right * μY_init.real {.right}) /
        (marginalSplit Measure.count (rntJoint nu D alpha L) s x₀ .left * μY_init.real {.left} +
          marginalSplit Measure.count (rntJoint nu D alpha L) s x₀ .right *
            μY_init.real {.right}) := by
  rw [condSplitPrior_apply,
    integral_dirac_prod_splitSide μY_init x₀ (fun x y₀ ↦ rntJoint nu D alpha L s y₁ x y₀),
    integral_dirac_prod_splitSide μY_init x₀
      (fun x y₀ ↦ marginalSplit Measure.count (rntJoint nu D alpha L) s x y₀)]; ring

/-- Left-exit Bayesian conditional splitting probabilities (`\eqref{app:eq:BayesianSplitUpdate}`
and `\eqref{eq:rnt_split_cond_all}`) at initialization `x₀`. -/
theorem condSplitPrior_rntJoint_dirac_left (μY_init : Measure SplitSide) [IsFiniteMeasure μY_init]
    (nu D alpha L x₀ : ℝ) (y₁ : SplitSide) :
    condSplitPrior Measure.count ((Measure.dirac x₀).prod μY_init)
        (rntJoint nu D alpha L) .left y₁ =
      (rntJointLeft nu D alpha L y₁ x₀ .left * μY_init.real {.left} +
          rntJointLeft nu D alpha L y₁ x₀ .right * μY_init.real {.right}) /
        (rntMarginalLeft nu D alpha L x₀ .left * μY_init.real {.left} +
          rntMarginalLeft nu D alpha L x₀ .right * μY_init.real {.right}) := by
  rw [condSplitPrior_rntJoint_dirac]; simp only [rntJoint_left, marginalSplit_rntJoint_left]

/-- Right-exit Bayesian conditional splitting probabilities (`\eqref{eq:rnt_split_cond_all}`,
`\eqref{eq:rnt_split_cond}`) at initialization `x₀`. -/
theorem condSplitPrior_rntJoint_dirac_right (μY_init : Measure SplitSide) [IsFiniteMeasure μY_init]
    {nu D alpha : ℝ} (L x₀ : ℝ) (y₁ : SplitSide)
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    condSplitPrior Measure.count ((Measure.dirac x₀).prod μY_init)
        (rntJoint nu D alpha L) .right y₁ =
      (rntJoint nu D alpha L .right y₁ x₀ .left * μY_init.real {.left} +
          rntJoint nu D alpha L .right y₁ x₀ .right * μY_init.real {.right}) /
        ((1 - rntMarginalLeft nu D alpha L x₀ .left) * μY_init.real {.left} +
          (1 - rntMarginalLeft nu D alpha L x₀ .right) * μY_init.real {.right}) := by
  rw [condSplitPrior_rntJoint_dirac,
    marginalSplit_rntJoint_right_eq_one_sub L x₀ .left hnu hD halpha,
    marginalSplit_rntJoint_right_eq_one_sub L x₀ .right hnu hD halpha]

/-- Conditional probability `\Pi(y_{\mathrm{exit}} = -1 \mid \text{left exit}, x_0 = 0)` under
the symmetric uniform initial velocity prior `rntUniformPrior`. -/
def rntCondLeftUniformCenter (nu D alpha L : ℝ) : ℝ :=
  condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformPrior)
    (rntJoint nu D alpha L) .left .left

lemma rntCondLeftUniformCenter_def : rntCondLeftUniformCenter = fun nu D alpha L ↦
    condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformPrior)
      (rntJoint nu D alpha L) .left .left := rfl

@[simp, grind =] lemma rntCondLeftUniformCenter_apply (nu D alpha L : ℝ) :
    rntCondLeftUniformCenter nu D alpha L = condSplitPrior Measure.count
      ((Measure.dirac 0).prod rntUniformPrior) (rntJoint nu D alpha L) .left .left := rfl

private lemma cosh_two_mul_sub_one_div_sinh {u : ℝ} (hu : u ≠ 0) :
    (Real.cosh (2 * u) - 1) / Real.sinh (2 * u) = Real.tanh u := by
  have hsh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
  have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [Real.cosh_two_mul, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh,
    show Real.cosh u ^ 2 + Real.sinh u ^ 2 - 1 = 2 * Real.sinh u ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq u]]
  field_simp

/-- **Exact closed form at `x_0 = 0` under the uniform prior** (`main.tex:463--465`):
`\Pi(y_{\mathrm{exit}} = -1 \mid \text{left exit}, x_0 = 0) =`
`(1 + \sqrt{\mathrm{Pe} / (\mathrm{Pe} + 2)} \tanh(k L / 4)) / 2`. -/
theorem rntCondLeftUniformCenter_eq {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) :
    rntCondLeftUniformCenter nu D alpha L =
      (1 + Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)) *
        Real.tanh (rntDecayRate nu D alpha * L / 4)) / 2 := by
  have hk_pos : 0 < rntDecayRate nu D alpha := rntDecayRate_pos hD halpha
  obtain ⟨_, hS0, _⟩ := rntParams_nonzeros hnu hD halpha hL
  rw [rntCondLeftUniformCenter_apply, condSplitPrior_rntJoint_dirac_left,
    rntUniformPrior_real_singleton, rntUniformPrior_real_singleton]
  have hnum : rntJointLeft nu D alpha L .left 0 .left * (1 / 2) +
      rntJointLeft nu D alpha L .left 0 .right * (1 / 2) = rntRho nu D alpha L .left 0 * (1 / 2) :=
    by linarith [rntJointLeft_add_eq_rntRho nu D alpha L .left 0]
  have hden_sum : rntMarginalLeft nu D alpha L 0 .left +
      rntMarginalLeft nu D alpha L 0 .right = 1 := by
    simpa only [neg_zero, SplitSide.other_left] using
      rntMarginalLeft_add_symm_eq_one (nu := nu) (D := D) (alpha := alpha) L 0 .left hnu hD halpha
  have hden : rntMarginalLeft nu D alpha L 0 .left * (1 / 2) +
      rntMarginalLeft nu D alpha L 0 .right * (1 / 2) = 1 / 2 := by linarith
  rw [hnum, hden, mul_div_cancel_right₀ _ (by norm_num)]
  have halg := rntRho_zero_alg (A := alpha * L / nu) (B := nu / (D * rntDecayRate nu D alpha))
    (C := Real.cosh (rntDecayRate nu D alpha * L / 2)) (by positivity) hS0
  rw [show (nu / (D * rntDecayRate nu D alpha))⁻¹ = D * rntDecayRate nu D alpha / nu by
    field_simp] at halg
  have hrho0 : rntRho nu D alpha L .left 0 = (1 + (nu / (D * rntDecayRate nu D alpha)) *
      ((Real.cosh (rntDecayRate nu D alpha * L / 2) - 1) /
        Real.sinh (rntDecayRate nu D alpha * L / 2))) / 2 := by
    simp only [rntRho_apply, mul_zero, Real.exp_zero, mul_one, sub_zero,
      rntConst2_apply, rntConst3_apply, rntConst4_apply, SplitSide.sign_left]; exact halg
  rw [hrho0, nu_div_mul_rntDecayRate_eq_sqrt hnu hD halpha,
    show rntDecayRate nu D alpha * L / 2 = 2 * (rntDecayRate nu D alpha * L / 4) by ring,
    cosh_two_mul_sub_one_div_sinh (by positivity)]

end BayesianInference

end Papers.arxiv_2508_07386

end
