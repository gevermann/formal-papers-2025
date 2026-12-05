/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johanssson, "Preference-based optimization from noisy pairwise comparisons",
   arXiv:2512.18511, https://arxiv.org/abs/2512.18511. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_18511/README.md.
-/

public import PaperLib.Optimization.FirstOrder.ZerothOrder.ComparisonOracle
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Problem Setup and Noisy Pairwise Comparison SGD Definitions (`arXiv:2512.18511`)

Formalizes Section 1 (`1_preliminary.tex`) and the algorithm / random process setup from
Section 2 (`2_mainresults.tex`) of Siyi Wang, Zifan Wang, and Karl Henrik Johanssson,
*Preference-based optimization from noisy pairwise comparisons* (`arXiv:2512.18511v1`, CC0 1.0):

1. **Expected cost and pairwise comparison signal**:
   `Papers.arxiv_2512_18511.expectedObjective` (`\eqref{eq:opt}`) and
   `Papers.arxiv_2512_18511.comparisonSignal` (`\eqref{eq:comparison signal}`), taking values in
   `{1, -1}`.
2. **Cost regularity and bounded variance assumptions**:
   `Papers.arxiv_2512_18511.HasSmoothStochasticCost` (Assumption 1,
   `\label{assumption:cost function}`: twice continuously differentiable with uniform Hessian
   operator-norm bound `L` and measurable sections) together with the induced
   `TauCeti.HasLipschitzGrad` smoothness of `expectedObjective`, and
   `Papers.arxiv_2512_18511.HasBoundedCostVariance` (Assumption 2,
   `\label{assumption:bounded variance}`: $L^2$-integrable evaluations and gradients with uniform
   gradient-variance bound `σ ^ 2` and value-variance bound `σf ^ 2`, generalized to `0 ≤ σ, σf`
   so deterministic specializations are uniformly covered).
3. **Comparison SGD algorithm and natural filtration**: one-step update
   `Papers.arxiv_2512_18511.comparisonSGDStep` using `Optimization.comparisonGradEst` (`d / δ`
   factor, correcting the printed `d / u_t` notation in `\eqref{eq:gradient estimate}`), iterate
   process `Papers.arxiv_2512_18511.comparisonSGDIterate` (`\eqref{eq:gradient descent}`,
   Algorithm 1), i.i.d. sampling predicate
   `Papers.arxiv_2512_18511.IsIIDComparisonSample`, past history $\sigma$-algebra and filtration
   `Papers.arxiv_2512_18511.comparisonSGDPastSigma` /
   `Papers.arxiv_2512_18511.comparisonSGDFiltration` ($\mathcal{Z}_{t-1}$), canonical
   infinite-product probability realization
   `Papers.arxiv_2512_18511.comparisonSGDCanonicalMeasure`, and average expected gradient norm
   `Papers.arxiv_2512_18511.avgExpectedGradNorm`.

## Main declarations

* `Papers.arxiv_2512_18511.expectedObjective`, `Papers.arxiv_2512_18511.comparisonSignal`.
* `Papers.arxiv_2512_18511.HasSmoothStochasticCost`,
  `Papers.arxiv_2512_18511.HasBoundedCostVariance`.
* `Papers.arxiv_2512_18511.comparisonSGDStep`,
  `Papers.arxiv_2512_18511.comparisonSGDIterate`,
  `Papers.arxiv_2512_18511.comparisonSGDNoise`,
  `Papers.arxiv_2512_18511.IsIIDComparisonSample`,
  `Papers.arxiv_2512_18511.comparisonSGDPastSigma`,
  `Papers.arxiv_2512_18511.comparisonSGDFiltration`,
  `Papers.arxiv_2512_18511.comparisonSGDCanonicalMeasure`,
  `Papers.arxiv_2512_18511.avgExpectedGradNorm`.

## Source correspondence

From `arXiv:2512.18511` (compiled LaTeX strictly before `\end{document}`):

* `1_preliminary.tex` `\eqref{eq:opt}`: `Papers.arxiv_2512_18511.expectedObjective`.
* `1_preliminary.tex` `\eqref{eq:comparison signal}`:
  `Papers.arxiv_2512_18511.comparisonSignal`.
* `1_preliminary.tex` `\label{assumption:cost function}` (Assumption 1):
  `Papers.arxiv_2512_18511.HasSmoothStochasticCost`.
* `1_preliminary.tex` `\label{assumption:bounded variance}` (Assumption 2):
  `Papers.arxiv_2512_18511.HasBoundedCostVariance`.
* `2_mainresults.tex` `\eqref{eq:gradient estimate}` & `\eqref{eq:gradient descent}` &
  `\label{alg:algorithm}` (Algorithm 1): `Papers.arxiv_2512_18511.comparisonSGDStep`,
  `Papers.arxiv_2512_18511.comparisonSGDIterate`,
  `Papers.arxiv_2512_18511.comparisonSGDNoise`,
  `Papers.arxiv_2512_18511.IsIIDComparisonSample`,
  `Papers.arxiv_2512_18511.comparisonSGDPastSigma`,
  `Papers.arxiv_2512_18511.comparisonSGDFiltration`,
  `Papers.arxiv_2512_18511.comparisonSGDCanonicalMeasure`,
  `Papers.arxiv_2512_18511.avgExpectedGradNorm`.

## Formalization notes

See `Papers/arxiv_2512_18511/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2512_18511/Errata.lean`: `\eqref{eq:gradient estimate}` (`2_mainresults.tex:10`)
prints `\frac{d}{u_t}` in place of `\frac{d}{\delta}` (used at `2_mainresults.tex:65, 121`);
`comparisonSGDStep` uses the valid `\frac{d}{\delta}` scaling via `Optimization.comparisonGradEst`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18511

open MeasureTheory Metric Module PaperLib.Optimization ProbabilityTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### 1. Objective expectation and pairwise comparison signal -/

section ObjectiveAndSignal

variable {E Ξ : Type*}

/-- Expected stochastic cost objective `F x = ∫ ξ, f x ξ ∂D`. -/
@[expose]
def expectedObjective [MeasurableSpace Ξ] (f : E → Ξ → ℝ) (D : Measure Ξ) (x : E) : ℝ :=
  ∫ ξ : Ξ, f x ξ ∂D

/-- Defining formula for `Papers.arxiv_2512_18511.expectedObjective`. -/
theorem expectedObjective_def [MeasurableSpace Ξ] (f : E → Ξ → ℝ) (D : Measure Ξ) (x : E) :
    expectedObjective f D x = ∫ ξ : Ξ, f x ξ ∂D := rfl

/-- Binary comparison oracle signal `sgn (f x₁ ξ - f x₂ ζ) ∈ {1, -1}` with tie-breaking
`Real.signOne 0 = 1`. -/
@[expose]
def comparisonSignal (f : E → Ξ → ℝ) (x₁ x₂ : E) (ξ ζ : Ξ) : ℝ :=
  Real.signOne (f x₁ ξ - f x₂ ζ)

/-- Defining formula for `Papers.arxiv_2512_18511.comparisonSignal`. -/
theorem comparisonSignal_def (f : E → Ξ → ℝ) (x₁ x₂ : E) (ξ ζ : Ξ) :
    comparisonSignal f x₁ x₂ ξ ζ = Real.signOne (f x₁ ξ - f x₂ ζ) := rfl

/-- Every output of `Papers.arxiv_2512_18511.comparisonSignal` belongs to `{1, -1}`. -/
theorem comparisonSignal_eq_one_or_neg_one (f : E → Ξ → ℝ) (x₁ x₂ : E) (ξ ζ : Ξ) :
    comparisonSignal f x₁ x₂ ξ ζ = 1 ∨ comparisonSignal f x₁ x₂ ξ ζ = -1 := by
  rw [comparisonSignal_def, Real.signOne_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Absolute value of `Papers.arxiv_2512_18511.comparisonSignal` is always `1`. -/
@[simp, grind =]
theorem abs_comparisonSignal (f : E → Ξ → ℝ) (x₁ x₂ : E) (ξ ζ : Ξ) :
    |comparisonSignal f x₁ x₂ ξ ζ| = 1 := by
  rw [comparisonSignal_def, Real.abs_signOne]

/-- Square of `Papers.arxiv_2512_18511.comparisonSignal` is always `1`. -/
@[simp, grind =]
theorem comparisonSignal_sq (f : E → Ξ → ℝ) (x₁ x₂ : E) (ξ ζ : Ξ) :
    comparisonSignal f x₁ x₂ ξ ζ ^ 2 = 1 := by
  rw [comparisonSignal_def, Real.signOne_sq]

/-- Under equal function values `f x₁ ξ = f x₂ ζ`, `comparisonSignal` returns `1`. -/
theorem comparisonSignal_eq_one_of_eq {f : E → Ξ → ℝ} {x₁ x₂ : E} {ξ ζ : Ξ}
    (h : f x₁ ξ = f x₂ ζ) : comparisonSignal f x₁ x₂ ξ ζ = 1 := by
  simp [comparisonSignal_def, h]

end ObjectiveAndSignal

/-! ### 2. Smoothness and bounded-variance assumptions -/

section CostAssumptions

/-- Smooth stochastic cost condition: each realization `x ↦ f x ξ` is $C^2$ on `E` with second
Fréchet derivative bounded in operator norm by `L ≥ 0`, and each evaluation section `ξ ↦ f x ξ` is
measurable. -/
@[expose]
def HasSmoothStochasticCost {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ξ] (L : ℝ) (f : E → Ξ → ℝ) : Prop :=
  0 ≤ L ∧
    (∀ ξ : Ξ, ContDiff ℝ 2 (fun x : E ↦ f x ξ)) ∧
    (∀ (x : E) (ξ : Ξ), ‖fderiv ℝ (fderiv ℝ (fun y : E ↦ f y ξ)) x‖ ≤ L) ∧
    ∀ x : E, Measurable (f x)

/-- Defining condition for `Papers.arxiv_2512_18511.HasSmoothStochasticCost`. -/
theorem hasSmoothStochasticCost_def {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ξ] (L : ℝ) (f : E → Ξ → ℝ) :
    HasSmoothStochasticCost L f =
      (0 ≤ L ∧
        (∀ ξ : Ξ, ContDiff ℝ 2 (fun x : E ↦ f x ξ)) ∧
        (∀ (x : E) (ξ : Ξ), ‖fderiv ℝ (fderiv ℝ (fun y : E ↦ f y ξ)) x‖ ≤ L) ∧
        ∀ x : E, Measurable (f x)) := rfl

/-- Characterization of `Papers.arxiv_2512_18511.HasSmoothStochasticCost`. -/
@[simp, grind =]
theorem hasSmoothStochasticCost_iff {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ξ] {L : ℝ} {f : E → Ξ → ℝ} :
    HasSmoothStochasticCost L f ↔
      0 ≤ L ∧
        (∀ ξ : Ξ, ContDiff ℝ 2 (fun x : E ↦ f x ξ)) ∧
        (∀ (x : E) (ξ : Ξ), ‖fderiv ℝ (fderiv ℝ (fun y : E ↦ f y ξ)) x‖ ≤ L) ∧
        ∀ x : E, Measurable (f x) := Iff.rfl

namespace HasSmoothStochasticCost

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ξ]
  {L : ℝ} {f : E → Ξ → ℝ}

/-- Nonnegativity of the uniform Hessian constant `L`. -/
theorem nonneg (hf : HasSmoothStochasticCost L f) : 0 ≤ L := hf.1

/-- Each realization `x ↦ f x ξ` is `C^2`. -/
theorem contDiff (hf : HasSmoothStochasticCost L f) (ξ : Ξ) :
    ContDiff ℝ 2 (fun x : E ↦ f x ξ) := hf.2.1 ξ

/-- Uniform operator-norm bound `‖fderiv ℝ (fderiv ℝ (f · ξ)) x‖ ≤ L`. -/
theorem hessian_norm_le (hf : HasSmoothStochasticCost L f) (x : E) (ξ : Ξ) :
    ‖fderiv ℝ (fderiv ℝ (fun y : E ↦ f y ξ)) x‖ ≤ L := hf.2.2.1 x ξ

/-- Measurability of `ξ ↦ f x ξ` for each fixed decision `x`. -/
theorem measurable_apply (hf : HasSmoothStochasticCost L f) (x : E) :
    Measurable (f x) := hf.2.2.2 x

/-- Joint Borel/product measurability of `(x, ξ) ↦ f x ξ` in finite dimension. -/
theorem measurable_uncurry [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hf : HasSmoothStochasticCost L f) : Measurable (Function.uncurry f) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ξ ↦ (hf.contDiff ξ).continuous) hf.measurable_apply

end HasSmoothStochasticCost

/-- Bounded stochastic cost variance condition: under distribution `D`, for every `x : E`, both
`f x` and `ξ ↦ gradient (f · ξ) x` belong to $L^2(D)$ with gradient variance at most `σ ^ 2` and
function-value variance at most `σf ^ 2` (`0 ≤ σ, 0 ≤ σf`). -/
@[expose]
def HasBoundedCostVariance {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] (σ σf : ℝ) (f : E → Ξ → ℝ) (D : Measure Ξ) : Prop :=
  0 ≤ σ ∧ 0 ≤ σf ∧
    ∀ x : E,
      MemLp (f x) 2 D ∧
      MemLp (fun ξ : Ξ ↦ gradient (fun y : E ↦ f y ξ) x) 2 D ∧
      (∫ ξ : Ξ, ‖gradient (fun y : E ↦ f y ξ) x - gradient (expectedObjective f D) x‖ ^ 2 ∂D ≤
        σ ^ 2) ∧
      ((∫ ξ : Ξ, (f x ξ) ^ 2 ∂D) - (expectedObjective f D x) ^ 2 ≤ σf ^ 2)

/-- Defining condition for `Papers.arxiv_2512_18511.HasBoundedCostVariance`. -/
theorem hasBoundedCostVariance_def {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] (σ σf : ℝ) (f : E → Ξ → ℝ) (D : Measure Ξ) :
    HasBoundedCostVariance σ σf f D =
      (0 ≤ σ ∧ 0 ≤ σf ∧
        ∀ x : E,
          MemLp (f x) 2 D ∧
          MemLp (fun ξ : Ξ ↦ gradient (fun y : E ↦ f y ξ) x) 2 D ∧
          (∫ ξ : Ξ, ‖gradient (fun y : E ↦ f y ξ) x - gradient (expectedObjective f D) x‖ ^ 2 ∂D ≤
            σ ^ 2) ∧
          ((∫ ξ : Ξ, (f x ξ) ^ 2 ∂D) - (expectedObjective f D x) ^ 2 ≤ σf ^ 2)) := rfl

/-- Characterization of `Papers.arxiv_2512_18511.HasBoundedCostVariance`. -/
@[simp, grind =]
theorem hasBoundedCostVariance_iff {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] {σ σf : ℝ} {f : E → Ξ → ℝ} {D : Measure Ξ} :
    HasBoundedCostVariance σ σf f D ↔
      0 ≤ σ ∧ 0 ≤ σf ∧
        ∀ x : E,
          MemLp (f x) 2 D ∧
          MemLp (fun ξ : Ξ ↦ gradient (fun y : E ↦ f y ξ) x) 2 D ∧
          (∫ ξ : Ξ, ‖gradient (fun y : E ↦ f y ξ) x - gradient (expectedObjective f D) x‖ ^ 2 ∂D ≤
            σ ^ 2) ∧
          ((∫ ξ : Ξ, (f x ξ) ^ 2 ∂D) - (expectedObjective f D x) ^ 2 ≤ σf ^ 2) := Iff.rfl

namespace HasBoundedCostVariance

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Ξ] {σ σf : ℝ} {f : E → Ξ → ℝ} {D : Measure Ξ}

/-- Nonnegativity of `σ`. -/
theorem sigma_nonneg (h : HasBoundedCostVariance σ σf f D) : 0 ≤ σ := h.1

/-- Nonnegativity of `σf`. -/
theorem sigmaF_nonneg (h : HasBoundedCostVariance σ σf f D) : 0 ≤ σf := h.2.1

/-- $L^2(D)$-integrability of `f x` for every `x : E`. -/
theorem memLp_eval (h : HasBoundedCostVariance σ σf f D) (x : E) : MemLp (f x) 2 D :=
  (h.2.2 x).1

/-- $L^2(D)$-integrability of `ξ ↦ gradient (f · ξ) x` for every `x : E`. -/
theorem memLp_gradient (h : HasBoundedCostVariance σ σf f D) (x : E) :
    MemLp (fun ξ : Ξ ↦ gradient (fun y : E ↦ f y ξ) x) 2 D := (h.2.2 x).2.1

/-- Gradient variance bound `∫ ‖∇f(x, ξ) - ∇F(x)‖^2 ≤ σ^2`. -/
theorem grad_variance_le (h : HasBoundedCostVariance σ σf f D) (x : E) :
    ∫ ξ : Ξ, ‖gradient (fun y : E ↦ f y ξ) x - gradient (expectedObjective f D) x‖ ^ 2 ∂D ≤
      σ ^ 2 := (h.2.2 x).2.2.1

/-- Evaluation variance bound `∫ (f(x, ξ))^2 - (F(x))^2 ≤ σf^2`. -/
theorem eval_variance_le (h : HasBoundedCostVariance σ σf f D) (x : E) :
    (∫ ξ : Ξ, (f x ξ) ^ 2 ∂D) - (expectedObjective f D x) ^ 2 ≤ σf ^ 2 := (h.2.2 x).2.2.2

/-- Bochner integrability of `f x` under a probability measure `D`. -/
theorem integrable_eval [IsProbabilityMeasure D] (h : HasBoundedCostVariance σ σf f D) (x : E) :
    Integrable (f x) D := (h.memLp_eval x).integrable one_le_two

/-- Bochner integrability of `ξ ↦ gradient (f · ξ) x` under a probability measure `D`. -/
theorem integrable_gradient [IsProbabilityMeasure D] (h : HasBoundedCostVariance σ σf f D)
    (x : E) : Integrable (fun ξ : Ξ ↦ gradient (fun y : E ↦ f y ξ) x) D :=
  (h.memLp_gradient x).integrable one_le_two

/-- Identity `(∫ (f x ξ)^2 ∂D) - (F x)^2 = ∫ (f x ξ - F x)^2 ∂D` on a probability space. -/
theorem integral_sq_sub_sq_eq [IsProbabilityMeasure D] (h : HasBoundedCostVariance σ σf f D)
    (x : E) :
    (∫ ξ : Ξ, (f x ξ) ^ 2 ∂D) - (expectedObjective f D x) ^ 2 =
      ∫ ξ : Ξ, (f x ξ - expectedObjective f D x) ^ 2 ∂D := by
  set μ := expectedObjective f D x
  have hint1 : Integrable (f x) D := h.integrable_eval x
  have hint2 : Integrable (fun ξ : Ξ ↦ (f x ξ) ^ 2) D := (h.memLp_eval x).integrable_sq
  have hint_lin : Integrable (fun ξ : Ξ ↦ (f x ξ) ^ 2 - 2 * μ * f x ξ) D :=
    hint2.sub (hint1.const_mul (2 * μ))
  have hsub : (fun ξ : Ξ ↦ (f x ξ - μ) ^ 2) =
      fun ξ : Ξ ↦ ((f x ξ) ^ 2 - 2 * μ * f x ξ) + μ ^ 2 := by
    ext ξ; ring
  rw [hsub, integral_add hint_lin (integrable_const (μ ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * μ)), integral_const_mul,
    show ∫ ξ : Ξ, f x ξ ∂D = μ from rfl, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- Cauchy–Schwarz first absolute deviation bound `∫ |f x ξ - F x| ∂D ≤ σf`. -/
theorem integral_abs_sub_expectedObjective_le [IsProbabilityMeasure D]
    (h : HasBoundedCostVariance σ σf f D) (x : E) :
    ∫ ξ : Ξ, |f x ξ - expectedObjective f D x| ∂D ≤ σf := by
  have hmem : MemLp (fun ξ : Ξ ↦ |f x ξ - expectedObjective f D x|) 2 D :=
    ((h.memLp_eval x).sub (memLp_const _)).abs
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ)) hmem
  simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul, sq_abs] at hcs
  have hvar : ∫ ξ : Ξ, (f x ξ - expectedObjective f D x) ^ 2 ∂D ≤ σf ^ 2 := by
    rw [← h.integral_sq_sub_sq_eq x]
    exact h.eval_variance_le x
  have hsq : (∫ ξ : Ξ, |f x ξ - expectedObjective f D x| ∂D) ^ 2 ≤ σf ^ 2 := hcs.trans hvar
  have hnn : 0 ≤ ∫ ξ : Ξ, |f x ξ - expectedObjective f D x| ∂D :=
    integral_nonneg fun _ ↦ abs_nonneg _
  nlinarith [h.sigmaF_nonneg]

/-- Cauchy–Schwarz first absolute gradient-noise bound `∫ ‖∇f(x, ξ) - ∇F(x)‖ ∂D ≤ σ`. -/
theorem integral_norm_gradient_sub_le [IsProbabilityMeasure D]
    (h : HasBoundedCostVariance σ σf f D) (x : E) :
    ∫ ξ : Ξ, ‖gradient (fun y : E ↦ f y ξ) x - gradient (expectedObjective f D) x‖ ∂D ≤ σ := by
  have hmem : MemLp
      (fun ξ : Ξ ↦ ‖gradient (fun y : E ↦ f y ξ) x - gradient (expectedObjective f D) x‖) 2 D :=
    ((h.memLp_gradient x).sub (memLp_const _)).norm
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_const (1 : ℝ)) hmem
  simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul] at hcs
  have hsq : (∫ ξ : Ξ, ‖gradient (fun y : E ↦ f y ξ) x -
      gradient (expectedObjective f D) x‖ ∂D) ^ 2 ≤ σ ^ 2 := hcs.trans (h.grad_variance_le x)
  have hnn : 0 ≤ ∫ ξ : Ξ, ‖gradient (fun y : E ↦ f y ξ) x -
      gradient (expectedObjective f D) x‖ ∂D := integral_nonneg fun _ ↦ norm_nonneg _
  nlinarith [h.sigma_nonneg]

end HasBoundedCostVariance

section SmoothExpectationBridge

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace Ξ] {L σ σf : ℝ} {f : E → Ξ → ℝ} {D : Measure Ξ} [IsProbabilityMeasure D]

/-- Under `HasSmoothStochasticCost` and `HasBoundedCostVariance`, `gradient F x` equals the
Bochner expectation `∫ ξ, gradient (f · ξ) x ∂D`. -/
theorem HasSmoothStochasticCost.gradient_expectedObjective_eq
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D) (x : E) :
    gradient (expectedObjective f D) x = ∫ ξ : Ξ, gradient (fun y : E ↦ f y ξ) x ∂D := by
  rw [show expectedObjective f D = fun y : E ↦ ∫ ξ : Ξ, f y ξ ∂D from
    funext (expectedObjective_def f D)]
  exact gradient_integral_eq_of_hessian_le hs.nonneg hs.contDiff hs.hessian_norm_le
    hs.measurable_apply (hv.integrable_eval 0) (hv.integrable_gradient 0) x

/-- Under `HasSmoothStochasticCost` and `HasBoundedCostVariance`, the expected objective `F`
has `L`-Lipschitz gradient (`TauCeti.HasLipschitzGrad L (expectedObjective f D) ...`). -/
theorem HasSmoothStochasticCost.hasLipschitzGrad_expectedObjective
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D) :
    TauCeti.HasLipschitzGrad L (expectedObjective f D) (gradient (expectedObjective f D)) := by
  rw [show expectedObjective f D = fun y : E ↦ ∫ ξ : Ξ, f y ξ ∂D from
    funext (expectedObjective_def f D)]
  exact hasLipschitzGrad_integral_of_hessian_le hs.nonneg hs.contDiff hs.hessian_norm_le
    hs.measurable_apply (hv.integrable_eval 0) (hv.integrable_gradient 0)

end SmoothExpectationBridge

end CostAssumptions

/-! ### 3. Comparison SGD iteration, sample law, and natural filtration -/

section ComparisonSGDDef

/-- One step of noisy pairwise comparison SGD:
`x - η • comparisonGradEst δ (f · ξ) (f · ζ) x u`. -/
@[expose]
def comparisonSGDStep {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (f : E → Ξ → ℝ) (δ η : ℝ) (x : E) (z : sphere (0 : E) 1 × Ξ × Ξ) : E :=
  x - η • comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)

/-- Defining formula for `Papers.arxiv_2512_18511.comparisonSGDStep`. -/
theorem comparisonSGDStep_def {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (f : E → Ξ → ℝ) (δ η : ℝ) (x : E) (z : sphere (0 : E) 1 × Ξ × Ξ) :
    comparisonSGDStep f δ η x z =
      x - η • comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E) := rfl

/-- At zero step size `η = 0`, `comparisonSGDStep` fixes `x`. -/
@[simp, grind =]
theorem comparisonSGDStep_zero_step {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (f : E → Ξ → ℝ) (δ : ℝ) (x : E) (z : sphere (0 : E) 1 × Ξ × Ξ) :
    comparisonSGDStep f δ 0 x z = x := by
  simp [comparisonSGDStep_def]

/-- At zero smoothing radius `δ = 0`, `comparisonSGDStep` fixes `x`. -/
@[simp, grind =]
theorem comparisonSGDStep_zero_radius {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → Ξ → ℝ) (η : ℝ) (x : E) (z : sphere (0 : E) 1 × Ξ × Ξ) :
    comparisonSGDStep f 0 η x z = x := by
  simp [comparisonSGDStep_def]

/-- Step displacement norm of `Papers.arxiv_2512_18511.comparisonSGDStep`:
`‖comparisonSGDStep f δ η x z - x‖ = |η| * ((finrank ℝ E : ℝ) / |δ|)`. -/
theorem norm_comparisonSGDStep_sub {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → Ξ → ℝ) (δ η : ℝ) (x : E) (z : sphere (0 : E) 1 × Ξ × Ξ) :
    ‖comparisonSGDStep f δ η x z - x‖ = |η| * ((finrank ℝ E : ℝ) / |δ|) := by
  rw [comparisonSGDStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    norm_comparisonGradEst_of_mem_sphere δ _ _ x z.1.property]

/-- Stochastic iterate sequence `x_t` generated by iterating
`Papers.arxiv_2512_18511.comparisonSGDStep` from initial point `x₀`. -/
@[expose]
def comparisonSGDIterate {E Ξ Ω : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (f : E → Ξ → ℝ) (δ η : ℝ) (x₀ : E) (u : ℕ → Ω → sphere (0 : E) 1)
    (ξ ζ : ℕ → Ω → Ξ) : ℕ → Ω → E
  | 0, _ => x₀
  | t + 1, ω =>
    comparisonSGDStep f δ η (comparisonSGDIterate f δ η x₀ u ξ ζ t ω) (u t ω, ξ t ω, ζ t ω)

/-- Defining value of `Papers.arxiv_2512_18511.comparisonSGDIterate` at `t = 0`. -/
@[simp, grind =]
theorem comparisonSGDIterate_zero {E Ξ Ω : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (f : E → Ξ → ℝ) (δ η : ℝ) (x₀ : E) (u : ℕ → Ω → sphere (0 : E) 1)
    (ξ ζ : ℕ → Ω → Ξ) (ω : Ω) :
    comparisonSGDIterate f δ η x₀ u ξ ζ 0 ω = x₀ := rfl

/-- Recursive update equation of `Papers.arxiv_2512_18511.comparisonSGDIterate` at `t + 1`. -/
@[simp, grind =]
theorem comparisonSGDIterate_succ {E Ξ Ω : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (f : E → Ξ → ℝ) (δ η : ℝ) (x₀ : E) (u : ℕ → Ω → sphere (0 : E) 1)
    (ξ ζ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    comparisonSGDIterate f δ η x₀ u ξ ζ (t + 1) ω =
      comparisonSGDStep f δ η (comparisonSGDIterate f δ η x₀ u ξ ζ t ω) (u t ω, ξ t ω, ζ t ω) :=
  rfl

/-- Uniform deterministic path bound: for every sample point `ω`,
`‖x_t ω - x₀‖ ≤ t * (|η| * (finrank ℝ E / |δ|))`. -/
theorem norm_comparisonSGDIterate_sub_le {E Ξ Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → Ξ → ℝ) (δ η : ℝ) (x₀ : E) (u : ℕ → Ω → sphere (0 : E) 1)
    (ξ ζ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    ‖comparisonSGDIterate f δ η x₀ u ξ ζ t ω - x₀‖ ≤
      (t : ℝ) * (|η| * ((finrank ℝ E : ℝ) / |δ|)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [comparisonSGDIterate_succ]
    have hstep := norm_comparisonSGDStep_sub f δ η
      (comparisonSGDIterate f δ η x₀ u ξ ζ t ω) (u t ω, ξ t ω, ζ t ω)
    have htri : ‖comparisonSGDStep f δ η (comparisonSGDIterate f δ η x₀ u ξ ζ t ω)
          (u t ω, ξ t ω, ζ t ω) - x₀‖ ≤
        ‖comparisonSGDStep f δ η (comparisonSGDIterate f δ η x₀ u ξ ζ t ω)
            (u t ω, ξ t ω, ζ t ω) - comparisonSGDIterate f δ η x₀ u ξ ζ t ω‖ +
          ‖comparisonSGDIterate f δ η x₀ u ξ ζ t ω - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    push_cast
    linarith

/-- Per-iteration noise triple `z_t ω = (u_t ω, ξ_t ω, ζ_t ω)`. -/
@[expose]
def comparisonSGDNoise {E Ξ Ω : Type*} [NormedAddCommGroup E]
    (u : ℕ → Ω → sphere (0 : E) 1) (ξ ζ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    sphere (0 : E) 1 × Ξ × Ξ :=
  (u t ω, ξ t ω, ζ t ω)

/-- Defining formula for `Papers.arxiv_2512_18511.comparisonSGDNoise`. -/
theorem comparisonSGDNoise_def {E Ξ Ω : Type*} [NormedAddCommGroup E]
    (u : ℕ → Ω → sphere (0 : E) 1) (ξ ζ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    comparisonSGDNoise u ξ ζ t ω = (u t ω, ξ t ω, ζ t ω) := rfl

/-- Joint i.i.d. sampling assumption for Algorithm 1: at every step `t`, `u t`, `ξ t`, and `ζ t`
are measurable, the triple `(u t, ξ t, ζ t)` has product law
`(uniformSphereMeasure E).prod (D.prod D)`, and the triples `{z_t}` are mutually independent across
iterations `t : ℕ`. -/
@[expose]
def IsIIDComparisonSample {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] (D : Measure Ξ) (P : Measure Ω)
    (u : ℕ → Ω → sphere (0 : E) 1) (ξ ζ : ℕ → Ω → Ξ) : Prop :=
  (∀ t : ℕ, Measurable (u t) ∧ Measurable (ξ t) ∧ Measurable (ζ t)) ∧
    (∀ t : ℕ,
      HasLaw (comparisonSGDNoise u ξ ζ t)
        ((TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D)) P) ∧
    iIndepFun (comparisonSGDNoise u ξ ζ) P

/-- Defining condition for `Papers.arxiv_2512_18511.IsIIDComparisonSample`. -/
theorem isIIDComparisonSample_def {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] (D : Measure Ξ) (P : Measure Ω)
    (u : ℕ → Ω → sphere (0 : E) 1) (ξ ζ : ℕ → Ω → Ξ) :
    IsIIDComparisonSample D P u ξ ζ =
      ((∀ t : ℕ, Measurable (u t) ∧ Measurable (ξ t) ∧ Measurable (ζ t)) ∧
        (∀ t : ℕ,
          HasLaw (comparisonSGDNoise u ξ ζ t)
            ((TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D)) P) ∧
        iIndepFun (comparisonSGDNoise u ξ ζ) P) := rfl

/-- Characterization of `Papers.arxiv_2512_18511.IsIIDComparisonSample`. -/
@[simp, grind =]
theorem isIIDComparisonSample_iff {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] {D : Measure Ξ} {P : Measure Ω}
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ} :
    IsIIDComparisonSample D P u ξ ζ ↔
      (∀ t : ℕ, Measurable (u t) ∧ Measurable (ξ t) ∧ Measurable (ζ t)) ∧
        (∀ t : ℕ,
          HasLaw (comparisonSGDNoise u ξ ζ t)
            ((TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D)) P) ∧
        iIndepFun (comparisonSGDNoise u ξ ζ) P := Iff.rfl

namespace IsIIDComparisonSample

variable {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω]
  {D : Measure Ξ} {P : Measure Ω} {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}

/-- Measurability of `u t`. -/
theorem measurable_u (h : IsIIDComparisonSample D P u ξ ζ) (t : ℕ) : Measurable (u t) :=
  (h.1 t).1

/-- Measurability of `ξ t`. -/
theorem measurable_xi (h : IsIIDComparisonSample D P u ξ ζ) (t : ℕ) : Measurable (ξ t) :=
  (h.1 t).2.1

/-- Measurability of `ζ t`. -/
theorem measurable_zeta (h : IsIIDComparisonSample D P u ξ ζ) (t : ℕ) : Measurable (ζ t) :=
  (h.1 t).2.2

/-- Measurability of the iteration noise triple `comparisonSGDNoise u ξ ζ t`. -/
theorem measurable_noise (h : IsIIDComparisonSample D P u ξ ζ) (t : ℕ) :
    Measurable (comparisonSGDNoise u ξ ζ t) :=
  (h.measurable_u t).prodMk ((h.measurable_xi t).prodMk (h.measurable_zeta t))

/-- Joint product law of `(u t, ξ t, ζ t)`. -/
theorem hasLaw_noise (h : IsIIDComparisonSample D P u ξ ζ) (t : ℕ) :
    HasLaw (comparisonSGDNoise u ξ ζ t)
      ((TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D)) P := h.2.1 t

/-- Mutual independence of the iteration triples `comparisonSGDNoise u ξ ζ`. -/
theorem iIndepFun (h : IsIIDComparisonSample D P u ξ ζ) :
    ProbabilityTheory.iIndepFun (comparisonSGDNoise u ξ ζ) P := h.2.2

end IsIIDComparisonSample

/-- Past history $\sigma$-algebra `blockSigma (comparisonSGDNoise u ξ ζ) (Iio t)` representing
$\mathcal{Z}_{t-1} = \{u_0, \xi_0, \zeta_0, \dots, u_{t-1}, \xi_{t-1}, \zeta_{t-1}\}$
(and `⊥` at `t = 0`). -/
@[expose, implicit_reducible]
def comparisonSGDPastSigma {E Ξ Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Ξ] (u : ℕ → Ω → sphere (0 : E) 1) (ξ ζ : ℕ → Ω → Ξ) (t : ℕ) :
    MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma (comparisonSGDNoise u ξ ζ) (Set.Iio t)

/-- Defining formula for `Papers.arxiv_2512_18511.comparisonSGDPastSigma`. -/
theorem comparisonSGDPastSigma_def {E Ξ Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Ξ] (u : ℕ → Ω → sphere (0 : E) 1) (ξ ζ : ℕ → Ω → Ξ) (t : ℕ) :
    comparisonSGDPastSigma u ξ ζ t =
      TauCeti.Probability.blockSigma (comparisonSGDNoise u ξ ζ) (Set.Iio t) := rfl

/-- At `t = 0`, the past history $\sigma$-algebra is trivial (`⊥`). -/
@[simp]
theorem comparisonSGDPastSigma_zero {E Ξ Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Ξ] (u : ℕ → Ω → sphere (0 : E) 1) (ξ ζ : ℕ → Ω → Ξ) :
    comparisonSGDPastSigma u ξ ζ 0 = ⊥ := by
  simp [comparisonSGDPastSigma_def]

/-- Monotonicity of `Papers.arxiv_2512_18511.comparisonSGDPastSigma` in time `t`. -/
theorem comparisonSGDPastSigma_mono {E Ξ Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Ξ] (u : ℕ → Ω → sphere (0 : E) 1) (ξ ζ : ℕ → Ω → Ξ) :
    Monotone (comparisonSGDPastSigma u ξ ζ) := fun _ _ hst ↦
  TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hst)

/-- Every `comparisonSGDPastSigma u ξ ζ t` sits inside the ambient $\sigma$-algebra on `Ω`. -/
theorem comparisonSGDPastSigma_le {E Ξ Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω} {u : ℕ → Ω → sphere (0 : E) 1}
    {ξ ζ : ℕ → Ω → Ξ} (hu : ∀ t, Measurable (u t)) (hξ : ∀ t, Measurable (ξ t))
    (hζ : ∀ t, Measurable (ζ t)) (t : ℕ) : comparisonSGDPastSigma u ξ ζ t ≤ mΩ := by
  rw [comparisonSGDPastSigma_def]
  exact TauCeti.Probability.blockSigma_le_iff.2 fun k _ ↦
    (hu k).prodMk ((hξ k).prodMk (hζ k))

/-- Natural `Filtration ℕ mΩ` generated by the noise sequence `(u t, ξ t, ζ t)`. -/
def comparisonSGDFiltration {E Ξ Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω} (u : ℕ → Ω → sphere (0 : E) 1)
    (ξ ζ : ℕ → Ω → Ξ) (hu : ∀ t, Measurable (u t)) (hξ : ∀ t, Measurable (ξ t))
    (hζ : ∀ t, Measurable (ζ t)) : Filtration ℕ mΩ where
  seq := comparisonSGDPastSigma u ξ ζ
  mono' := comparisonSGDPastSigma_mono u ξ ζ
  le' := comparisonSGDPastSigma_le hu hξ hζ

/-- At step `t`, the fresh noise triple `z_t` is independent of the past history
$\mathcal{Z}_{t-1}$. -/
theorem indep_noise_comparisonSGDPastSigma {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {D : Measure Ξ} {P : Measure Ω}
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (t : ℕ) :
    Indep (MeasurableSpace.comap (comparisonSGDNoise u ξ ζ t) inferInstance)
      (comparisonSGDPastSigma u ξ ζ t) P := by
  have hdisj : Disjoint ({t} : Set ℕ) (Set.Iio t) :=
    Set.disjoint_singleton_left.2 Set.self_notMem_Iio
  have hblk := TauCeti.Probability.indep_blockSigma_of_disjoint
    hsamp.iIndepFun hsamp.measurable_noise hdisj
  have hsing : TauCeti.Probability.blockSigma (comparisonSGDNoise u ξ ζ) ({t} : Set ℕ) =
      MeasurableSpace.comap (comparisonSGDNoise u ξ ζ t) inferInstance := by
    rw [TauCeti.Probability.blockSigma_def]
    simp
  rwa [hsing, ← comparisonSGDPastSigma_def] at hblk

/-- Joint measurability of `comparisonSGDStep f δ η` in `(x, z)` when `f` has smooth stochastic
cost. -/
theorem measurable_comparisonSGDStep {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]
    {L : ℝ} {f : E → Ξ → ℝ} (hf : HasSmoothStochasticCost L f) (δ η : ℝ) :
    Measurable (fun p : E × sphere (0 : E) 1 × Ξ × Ξ ↦ comparisonSGDStep f δ η p.1 p.2) := by
  have hf_unc : Measurable (Function.uncurry f) := hf.measurable_uncurry
  have hu_meas : Measurable (fun p : E × sphere (0 : E) 1 × Ξ × Ξ ↦ (p.2.1 : E)) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have h1 : Measurable fun p : E × sphere (0 : E) 1 × Ξ × Ξ ↦
      f (p.1 + δ • (p.2.1 : E)) p.2.2.1 :=
    hf_unc.comp
      ((measurable_fst.add (measurable_const.smul hu_meas)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have h2 : Measurable fun p : E × sphere (0 : E) 1 × Ξ × Ξ ↦ f p.1 p.2.2.2 :=
    hf_unc.comp (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hsign : Measurable Real.signOne := by
    rw [show Real.signOne = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else 1 from funext Real.signOne_def]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hs : Measurable fun p : E × sphere (0 : E) 1 × Ξ × Ξ ↦
      Real.signOne (f (p.1 + δ • (p.2.1 : E)) p.2.2.1 - f p.1 p.2.2.2) :=
    hsign.comp (h1.sub h2)
  have hest : Measurable fun p : E × sphere (0 : E) 1 × Ξ × Ξ ↦
      comparisonGradEst δ (fun y ↦ f y p.2.2.1) (fun y ↦ f y p.2.2.2) p.1 (p.2.1 : E) := by
    have heq : (fun p : E × sphere (0 : E) 1 × Ξ × Ξ ↦
          comparisonGradEst δ (fun y ↦ f y p.2.2.1) (fun y ↦ f y p.2.2.2) p.1 (p.2.1 : E)) =
        fun p ↦ ((finrank ℝ E : ℝ) / δ) •
          (Real.signOne (f (p.1 + δ • (p.2.1 : E)) p.2.2.1 - f p.1 p.2.2.2) • (p.2.1 : E)) :=
      funext fun p ↦ comparisonGradEst_def δ _ _ _ _
    rw [heq]
    exact (hs.smul hu_meas).const_smul _
  exact measurable_fst.sub (hest.const_smul η)

/-- Each iterate `x_t` is measurable with respect to the past history $\sigma$-algebra
`comparisonSGDPastSigma u ξ ζ t`. -/
theorem measurable_pastSigma_comparisonSGDIterate {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] {L : ℝ} {f : E → Ξ → ℝ} (hf : HasSmoothStochasticCost L f) (δ η : ℝ)
    (x₀ : E) (u : ℕ → Ω → sphere (0 : E) 1) (ξ ζ : ℕ → Ω → Ξ) (t : ℕ) :
    Measurable[comparisonSGDPastSigma u ξ ζ t]
      (comparisonSGDIterate f δ η x₀ u ξ ζ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hstep := measurable_comparisonSGDStep hf δ η
    have hx_le : Measurable[comparisonSGDPastSigma u ξ ζ (t + 1)]
        (comparisonSGDIterate f δ η x₀ u ξ ζ t) :=
      ih.mono (comparisonSGDPastSigma_mono u ξ ζ (Nat.le_succ t)) le_rfl
    have hz_le : Measurable[comparisonSGDPastSigma u ξ ζ (t + 1)]
        (comparisonSGDNoise u ξ ζ t) := by
      rw [comparisonSGDPastSigma_def]
      exact TauCeti.Probability.measurable_blockSigma_of_mem
        (Set.mem_Iio.2 (Nat.lt_succ_self t))
    exact hstep.comp (hx_le.prodMk hz_le)

/-- Canonical infinite-product probability measure on `ℕ → sphere (0 : E) 1 × Ξ × Ξ` realizing
an i.i.d. sequence of spherical directions and noise pairs `(u_t, ξ_t, ζ_t)`. -/
@[expose]
def comparisonSGDCanonicalMeasure (E : Type*) {Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] (D : Measure Ξ) : Measure (ℕ → sphere (0 : E) 1 × Ξ × Ξ) :=
  Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D)

/-- Defining formula for `Papers.arxiv_2512_18511.comparisonSGDCanonicalMeasure`. -/
theorem comparisonSGDCanonicalMeasure_def (E : Type*) {Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ξ] (D : Measure Ξ) :
    comparisonSGDCanonicalMeasure E D =
      Measure.infinitePi fun _ : ℕ ↦ (TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D) :=
  rfl

/-- `comparisonSGDCanonicalMeasure E D` is a probability measure whenever `Nontrivial E` and `D`
is a probability measure. -/
instance isProbabilityMeasure_comparisonSGDCanonicalMeasure (E : Type*) {Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] [MeasurableSpace Ξ] (D : Measure Ξ) [IsProbabilityMeasure D] :
    IsProbabilityMeasure (comparisonSGDCanonicalMeasure E D) := by
  rw [comparisonSGDCanonicalMeasure_def]
  infer_instance

/-- The coordinate projections on `ℕ → sphere (0 : E) 1 × Ξ × Ξ` under
`comparisonSGDCanonicalMeasure E D` satisfy `IsIIDComparisonSample`. -/
theorem isIIDComparisonSample_canonical (E : Type*) {Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] [MeasurableSpace Ξ] (D : Measure Ξ) [IsProbabilityMeasure D] :
    IsIIDComparisonSample D (comparisonSGDCanonicalMeasure E D)
      (fun t (ω : ℕ → sphere (0 : E) 1 × Ξ × Ξ) ↦ (ω t).1)
      (fun t (ω : ℕ → sphere (0 : E) 1 × Ξ × Ξ) ↦ (ω t).2.1)
      (fun t (ω : ℕ → sphere (0 : E) 1 × Ξ × Ξ) ↦ (ω t).2.2) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · exact ⟨measurable_fst.comp (measurable_pi_apply t),
      measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t)),
      measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t))⟩
  · have hnoise : comparisonSGDNoise
        (fun t (ω : ℕ → sphere (0 : E) 1 × Ξ × Ξ) ↦ (ω t).1)
        (fun t (ω : ℕ → sphere (0 : E) 1 × Ξ × Ξ) ↦ (ω t).2.1)
        (fun t (ω : ℕ → sphere (0 : E) 1 × Ξ × Ξ) ↦ (ω t).2.2) t = fun ω ↦ ω t := rfl
    refine ⟨(measurable_pi_apply t).aemeasurable, ?_⟩
    rw [hnoise, comparisonSGDCanonicalMeasure_def, Measure.infinitePi_map_eval]
  · exact iIndepFun_infinitePi (X := fun (_ : ℕ) (z : sphere (0 : E) 1 × Ξ × Ξ) ↦ z)
      (P := fun _ : ℕ ↦ (TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D))
      fun _ ↦ measurable_id

/-- Average expected gradient norm `(1 / T) * ∑_{t=1}^T E[‖∇F(x_t)‖]` appearing in
`2_mainresults.tex:39, 45`. -/
@[expose]
def avgExpectedGradNorm {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω] (f : E → Ξ → ℝ) (D : Measure Ξ)
    (P : Measure Ω) (x : ℕ → Ω → E) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ∫ ω : Ω, ‖gradient (expectedObjective f D) (x t ω)‖ ∂P

/-- Defining formula for `Papers.arxiv_2512_18511.avgExpectedGradNorm`. -/
theorem avgExpectedGradNorm_def {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω] (f : E → Ξ → ℝ) (D : Measure Ξ)
    (P : Measure Ω) (x : ℕ → Ω → E) (T : ℕ) :
    avgExpectedGradNorm f D P x T =
      (T : ℝ)⁻¹ *
        ∑ t ∈ Finset.Icc 1 T, ∫ ω : Ω, ‖gradient (expectedObjective f D) (x t ω)‖ ∂P := rfl

end ComparisonSGDDef

end Papers.arxiv_2512_18511

end
