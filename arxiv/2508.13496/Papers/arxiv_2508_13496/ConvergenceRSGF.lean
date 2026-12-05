module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingfan Xia, Zhenwei Lin, Qi Deng,
   "Revisiting Randomized Smoothing: Nonsmooth Nonconvex Optimization Beyond Global Lipschitz
   Continuity", arXiv:2508.13496, https://arxiv.org/abs/2508.13496. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13496.Estimators
public import Papers.arxiv_2508_13496.Smoothing
public import Papers.arxiv_2508_13496.TechnicalLemmas

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Randomized-Smoothing Gradient-Free Optimization (`RS-GF`): Schedules and Literal-Radius Witness

Formalizes the Section 4.1 (`RS-GF`) stochastic recursion, adaptive step-size schedules,
regularity/positivity properties, and the twelve-dimensional counterexample to the literal
dimension factor in the local-smoothness radius of Xia, Lin, and Deng (`arXiv:2508.13496`)
under standard Lean axioms.

## Main declarations

* `rsgfIter`, `stepFactorWithRadius`, `rsgfStepFactor`, `rsgfStepFactorLiteral`,
  `rsgfUniformFactor`, `rsgfStepSize`, `rsgfStepSizeLiteral`: stochastic recursion and locally
  adaptive step-size schedules.
* `measurable_rsgfIter`, `continuous_rsgfUniformFactor`, `continuous_rsgfStepFactor`,
  `continuous_rsgfStepFactorLiteral`, `continuous_rsgfStepSize`, `continuous_rsgfStepSizeLiteral`,
  `rsgfUniformFactor_pos`, `rsgfStepFactor_pos`, `rsgfStepFactorLiteral_pos`,
  `rsgfStepSize_pos`, `rsgfStepSizeLiteral_pos`, `rsgfUniformFactor_le_rsgfStepFactor`:
  filtration adaptedness, continuity, positivity, and uniform lower-bound comparisons.
* `counterexample_rsgf_literal_radius_step`: twelve-dimensional witness showing that the extra
  dimension factor inside the local-smoothness radius of the literal step-size formula violates
  the proof's one-step radius bound while satisfying all theorem hypotheses.

## Source correspondence

`main.tex` (`arXiv:2508.13496`): Section 4.1 (`\label{alg:sgd}`,
`\label{thm:result_sgd}`, `\label{eq:sgd_stepsize}`) and Appendix D.3 (`\label{sec:sgd}`).

## Formalization notes

1. **Dimension factor in the local-smoothness radius**: the displayed step-size formula places an
   extra factor `d` in the denominator of the radius inside `localSmoothness`, whereas the proof
   uses radius `Δ / ((α(x) + β(x, 3δ) + 1) √T)`. In dimension `d = 12`, the literal step size
   strictly exceeds the literal radius (`counterexample_rsgf_literal_radius_step`).
2. **Strict positivity of `α(x) + β(x, δ)`**: when `f` is constant and `α = 0`, `β = 0`, the raw
   denominators `σ(x) (α(x) + β(x, δ))` and `d (α(x) + β(x, 3δ))` vanish; we include the explicit
   positivity hypothesis `∀ x, 0 < α x + β x δ` so every denominator and step size is positive.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13496

open Filter Function MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Algorithm Recursion and Adaptive Step-Size Schedules -/

private lemma localSmoothness_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) (r : ℝ) :
    localSmoothness c δ α β x r =
      c * Real.sqrt (Module.finrank ℝ E) * (2 * α x + β x δ + β x (r + δ)) / (2 * δ) := rfl

private lemma estimatorSigmaSq_eq {E : Type*} (d : ℕ) (δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ)
    (x : E) :
    estimatorSigmaSq d δ α β x =
      16 * Real.sqrt (2 * Real.pi) * (d : ℝ) * (α x + β x (2 * δ)) ^ 2 := rfl

/-- Trajectory of the randomized-smoothing gradient-free method driven by a state-dependent step
size `η : E → ℝ` and the canonical spherical direction stream `SphereStreamSpace E`. -/
def rsgfIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (η : E → ℝ) (x₀ : E) : ℕ → SphereStreamSpace E → E
  | 0 => fun _ ↦ x₀
  | k + 1 => fun ω ↦
    let x := rsgfIter f δ η x₀ k ω
    x - η x • NonsmoothOptimization.twoPointEstimator f δ x (ω k 0 : E)

/-- Base-case equation `rsgfIter f δ η x₀ 0 ω = x₀`. -/
@[simp]
theorem rsgfIter_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (η : E → ℝ) (x₀ : E) (ω : SphereStreamSpace E) :
    rsgfIter f δ η x₀ 0 ω = x₀ := by rfl

/-- One-step recursion equation for `rsgfIter`. -/
@[simp]
theorem rsgfIter_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (δ : ℝ) (η : E → ℝ) (x₀ : E) (k : ℕ) (ω : SphereStreamSpace E) :
    rsgfIter f δ η x₀ (k + 1) ω =
      rsgfIter f δ η x₀ k ω -
        η (rsgfIter f δ η x₀ k ω) •
          NonsmoothOptimization.twoPointEstimator f δ (rsgfIter f δ η x₀ k ω) (ω k 0 : E) := by
  rfl

/-- Adaptedness of `rsgfIter` to `sphereStreamFiltration`: iterate `k` is measurable with respect
to the first `k` spherical draw rows whenever `f` and `η` are Borel measurable. -/
theorem measurable_rsgfIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {δ : ℝ} {η : E → ℝ} (hf : Measurable f) (hη : Measurable η) (x₀ : E) (k : ℕ) :
    Measurable[sphereStreamFiltration E k] (rsgfIter f δ η x₀ k) := by
  induction k with
  | zero => exact @measurable_const E (SphereStreamSpace E) _ (sphereStreamFiltration E 0) x₀
  | succ k ih =>
    have hx : Measurable[sphereStreamFiltration E (k + 1)] (rsgfIter f δ η x₀ k) :=
      ih.mono ((sphereStreamFiltration E).mono (Nat.le_succ k)) le_rfl
    have hw : Measurable[sphereStreamFiltration E (k + 1)]
        (fun ω : SphereStreamSpace E ↦ (ω k 0 : E)) :=
      Measurable.comp measurable_subtype_coe
        ((measurable_pi_apply 0).comp (measurable_sphereStream_row k))
    have hest : Measurable[sphereStreamFiltration E (k + 1)]
        (fun ω ↦ NonsmoothOptimization.twoPointEstimator f δ (rsgfIter f δ η x₀ k ω)
          (ω k 0 : E)) := by
      have hfn : (fun ω : SphereStreamSpace E ↦
          NonsmoothOptimization.twoPointEstimator f δ (rsgfIter f δ η x₀ k ω) (ω k 0 : E)) =
          fun ω ↦ ((Module.finrank ℝ E : ℝ) / (2 * δ)) •
            ((f (rsgfIter f δ η x₀ k ω + δ • (ω k 0 : E)) -
              f (rsgfIter f δ η x₀ k ω - δ • (ω k 0 : E))) • (ω k 0 : E)) := by
        ext ω; exact NonsmoothOptimization.twoPointEstimator_def f δ _ _
      rw [hfn]
      exact (((hf.comp (hx.add (hw.const_smul δ))).sub
        (hf.comp (hx.sub (hw.const_smul δ)))).smul hw).const_smul _
    have hstep : rsgfIter f δ η x₀ (k + 1) = fun ω ↦
        rsgfIter f δ η x₀ k ω -
          (η (rsgfIter f δ η x₀ k ω)) •
            NonsmoothOptimization.twoPointEstimator f δ (rsgfIter f δ η x₀ k ω) (ω k 0 : E) := by
      ext ω; exact rsgfIter_succ f δ η x₀ k ω
    rw [hstep]
    exact hx.sub ((hη.comp hx).smul hest)

/-- Local step-size factor parameterized by a radius schedule `rad : E → ℝ` inside
`localSmoothness`. -/
def stepFactorWithRadius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (rad : E → ℝ) (x : E) : ℝ :=
  min (Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (α x + β x (3 * δ) + 1) ^ 2))
    (min (Real.sqrt 6 / 12 *
        (Δ / (Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x) * (α x + β x δ))))
      (1 / ((Module.finrank ℝ E : ℝ) * (α x + β x (3 * δ))) *
        Real.sqrt (Δ / localSmoothness c δ α β x (rad x))))

/-- Unapplied definitional equation for `stepFactorWithRadius`. -/
theorem stepFactorWithRadius_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (rad : E → ℝ) :
    stepFactorWithRadius c δ Δ α β rad = fun x ↦
      min (Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (α x + β x (3 * δ) + 1) ^ 2))
        (min (Real.sqrt 6 / 12 *
            (Δ / (Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x) * (α x + β x δ))))
          (1 / ((Module.finrank ℝ E : ℝ) * (α x + β x (3 * δ))) *
            Real.sqrt (Δ / localSmoothness c δ α β x (rad x)))) := by rfl

/-- Pointwise evaluation equation for `stepFactorWithRadius`. -/
@[simp]
theorem stepFactorWithRadius_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (rad : E → ℝ) (x : E) :
    stepFactorWithRadius c δ Δ α β rad x =
      min (Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (α x + β x (3 * δ) + 1) ^ 2))
        (min (Real.sqrt 6 / 12 *
            (Δ / (Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x) * (α x + β x δ))))
          (1 / ((Module.finrank ℝ E : ℝ) * (α x + β x (3 * δ))) *
            Real.sqrt (Δ / localSmoothness c δ α β x (rad x)))) := by rfl

/-- Proof-consistent local step-size factor `C_t` using radius `Δ / ((α(x) + β(x, 3δ) + 1) √T)`
inside `localSmoothness`. -/
def rsgfStepFactor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℝ :=
  stepFactorWithRadius c δ Δ α β
    (fun z ↦ Δ / ((α z + β z (3 * δ) + 1) * Real.sqrt (T : ℝ))) x

/-- Unapplied definitional equation for `rsgfStepFactor`. -/
theorem rsgfStepFactor_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) :
    rsgfStepFactor c δ Δ T α β =
      stepFactorWithRadius c δ Δ α β
        (fun z ↦ Δ / ((α z + β z (3 * δ) + 1) * Real.sqrt (T : ℝ))) := by rfl

/-- Pointwise evaluation equation for `rsgfStepFactor`. -/
@[simp]
theorem rsgfStepFactor_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    rsgfStepFactor c δ Δ T α β x =
      min (Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (α x + β x (3 * δ) + 1) ^ 2))
        (min (Real.sqrt 6 / 12 *
            (Δ / (Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x) * (α x + β x δ))))
          (1 / ((Module.finrank ℝ E : ℝ) * (α x + β x (3 * δ))) *
            Real.sqrt (Δ / localSmoothness c δ α β x
              (Δ / ((α x + β x (3 * δ) + 1) * Real.sqrt (T : ℝ)))))) := by rfl

/-- Literal local step-size factor placing an additional dimension factor `d` in the denominator of
the radius argument to `localSmoothness`. -/
def rsgfStepFactorLiteral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℝ :=
  stepFactorWithRadius c δ Δ α β
    (fun z ↦ Δ / ((Module.finrank ℝ E : ℝ) * (α z + β z (3 * δ) + 1) * Real.sqrt (T : ℝ))) x

/-- Unapplied definitional equation for `rsgfStepFactorLiteral`. -/
theorem rsgfStepFactorLiteral_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) :
    rsgfStepFactorLiteral c δ Δ T α β =
      stepFactorWithRadius c δ Δ α β
        (fun z ↦ Δ / ((Module.finrank ℝ E : ℝ) * (α z + β z (3 * δ) + 1) * Real.sqrt (T : ℝ))) :=
  by rfl

/-- Pointwise evaluation equation for `rsgfStepFactorLiteral`. -/
@[simp]
theorem rsgfStepFactorLiteral_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    rsgfStepFactorLiteral c δ Δ T α β x =
      min (Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (α x + β x (3 * δ) + 1) ^ 2))
        (min (Real.sqrt 6 / 12 *
            (Δ / (Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x) * (α x + β x δ))))
          (1 / ((Module.finrank ℝ E : ℝ) * (α x + β x (3 * δ))) *
            Real.sqrt (Δ / localSmoothness c δ α β x
              (Δ / ((Module.finrank ℝ E : ℝ) * (α x + β x (3 * δ) + 1) * Real.sqrt (T : ℝ)))))) :=
  by rfl

/-- Horizon-independent lower-bounding step factor replacing the step radius in `localSmoothness`
by `Δ`. -/
def rsgfUniformFactor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℝ :=
  stepFactorWithRadius c δ Δ α β (fun _ ↦ Δ) x

/-- Unapplied definitional equation for `rsgfUniformFactor`. -/
theorem rsgfUniformFactor_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) :
    rsgfUniformFactor c δ Δ α β = stepFactorWithRadius c δ Δ α β (fun _ ↦ Δ) := by rfl

/-- Pointwise evaluation equation for `rsgfUniformFactor`. -/
@[simp]
theorem rsgfUniformFactor_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ : ℝ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    rsgfUniformFactor c δ Δ α β x =
      min (Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (α x + β x (3 * δ) + 1) ^ 2))
        (min (Real.sqrt 6 / 12 *
            (Δ / (Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x) * (α x + β x δ))))
          (1 / ((Module.finrank ℝ E : ℝ) * (α x + β x (3 * δ))) *
            Real.sqrt (Δ / localSmoothness c δ α β x Δ))) := by rfl

/-- Adaptive step-size schedule `η(x) = rsgfStepFactor(x) / (log(2T / p) √T)`. -/
def rsgfStepSize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ p : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℝ :=
  rsgfStepFactor c δ Δ T α β x / (Real.log (2 * (T : ℝ) / p) * Real.sqrt (T : ℝ))

/-- Unapplied definitional equation for `rsgfStepSize`. -/
theorem rsgfStepSize_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ p : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) :
    rsgfStepSize c δ Δ p T α β = fun x ↦
      rsgfStepFactor c δ Δ T α β x / (Real.log (2 * (T : ℝ) / p) * Real.sqrt (T : ℝ)) := by rfl

/-- Pointwise evaluation equation for `rsgfStepSize`. -/
@[simp]
theorem rsgfStepSize_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ p : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    rsgfStepSize c δ Δ p T α β x =
      rsgfStepFactor c δ Δ T α β x / (Real.log (2 * (T : ℝ) / p) * Real.sqrt (T : ℝ)) := by rfl

/-- Literal adaptive step-size schedule `η_lit(x) = rsgfStepFactorLiteral(x) / (log(2T / p) √T)`. -/
def rsgfStepSizeLiteral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ p : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) : ℝ :=
  rsgfStepFactorLiteral c δ Δ T α β x / (Real.log (2 * (T : ℝ) / p) * Real.sqrt (T : ℝ))

/-- Unapplied definitional equation for `rsgfStepSizeLiteral`. -/
theorem rsgfStepSizeLiteral_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ p : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) :
    rsgfStepSizeLiteral c δ Δ p T α β = fun x ↦
      rsgfStepFactorLiteral c δ Δ T α β x /
        (Real.log (2 * (T : ℝ) / p) * Real.sqrt (T : ℝ)) := by rfl

/-- Pointwise evaluation equation for `rsgfStepSizeLiteral`. -/
@[simp]
theorem rsgfStepSizeLiteral_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c δ Δ p : ℝ) (T : ℕ) (α : E → ℝ) (β : E → ℝ → ℝ) (x : E) :
    rsgfStepSizeLiteral c δ Δ p T α β x =
      rsgfStepFactorLiteral c δ Δ T α β x /
        (Real.log (2 * (T : ℝ) / p) * Real.sqrt (T : ℝ)) := by rfl

section StepSizeRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positivity of `α x + β x (2 * δ)` from `0 < α x + β x δ` and monotonicity of `β`. -/
theorem mod_two_pos {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 < δ) (hmod_pos : ∀ x, 0 < α x + β x δ) (x : E) :
    0 < α x + β x (2 * δ) := by
  have hβ : β x δ ≤ β x (2 * δ) :=
    hf.monotoneOn_beta x (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity)) (by linarith)
  linarith [hmod_pos x]

/-- Positivity of `α x + β x (3 * δ)` from `0 < α x + β x δ` and monotonicity of `β`. -/
theorem mod_three_pos {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 < δ) (hmod_pos : ∀ x, 0 < α x + β x δ) (x : E) :
    0 < α x + β x (3 * δ) := by
  have hβ : β x δ ≤ β x (3 * δ) :=
    hf.monotoneOn_beta x (mem_Ici.2 hδ.le) (mem_Ici.2 (by positivity)) (by linarith)
  linarith [hmod_pos x]

/-- Positivity of `estimatorSigmaSq` when `1 ≤ finrank ℝ E` and `0 < α x + β x δ`. -/
theorem estimatorSigmaSq_pos (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {δ : ℝ} (hδ : 0 < δ) (hmod_pos : ∀ x, 0 < α x + β x δ) (x : E) :
    0 < estimatorSigmaSq (Module.finrank ℝ E) δ α β x := by
  rw [estimatorSigmaSq_eq]
  have hd : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 (by omega)
  have hm := mod_two_pos hf hδ hmod_pos x
  positivity

/-- Positivity of `localSmoothness c δ α β x r` for `1 ≤ finrank ℝ E`, `0 < c`, `0 < δ`,
and `0 ≤ r`. -/
theorem localSmoothness_pos (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ r : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hr : 0 ≤ r) (hmod_pos : ∀ x, 0 < α x + β x δ)
    (x : E) :
    0 < localSmoothness c δ α β x r := by
  rw [localSmoothness_eq]
  have hd : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 (by omega)
  have hsum : 0 < 2 * α x + β x δ + β x (r + δ) := by
    linarith [hf.alpha_nonneg x, hf.beta_nonneg x (add_nonneg hr hδ.le), hmod_pos x]
  positivity

/-- Continuity of `x ↦ β x (rad x)` for continuous nonnegative radius functions `rad`. -/
theorem continuous_beta_comp {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ}
    (hf : HasSubgradGrowth f α β) {rad : E → ℝ} (hrad_cont : Continuous rad)
    (hrad_nn : ∀ x, 0 ≤ rad x) :
    Continuous (fun x : E ↦ β x (rad x)) :=
  hf.continuousOn_beta.comp_continuous (continuous_id.prodMk hrad_cont)
    fun x ↦ ⟨trivial, hrad_nn x⟩

/-- Continuity of `stepFactorWithRadius` for continuous nonnegative radius schedules. -/
theorem continuous_stepFactorWithRadius (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hmod_pos : ∀ x, 0 < α x + β x δ)
    {rad : E → ℝ} (hrad_cont : Continuous rad) (hrad_nn : ∀ x, 0 ≤ rad x) :
    Continuous (stepFactorWithRadius c δ Δ α β rad) := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 (by omega)
  have hc1_cont : Continuous (fun x ↦ α x + β x δ) :=
    hf.continuous_alpha.add (continuous_beta_comp hf continuous_const fun _ ↦ hδ.le)
  have hc2_cont : Continuous (fun x ↦ α x + β x (2 * δ)) :=
    hf.continuous_alpha.add (continuous_beta_comp hf continuous_const fun _ ↦ by positivity)
  have hc3_cont : Continuous (fun x ↦ α x + β x (3 * δ)) :=
    hf.continuous_alpha.add (continuous_beta_comp hf continuous_const fun _ ↦ by positivity)
  have hσ_cont :
      Continuous (fun x ↦ Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x)) := by
    have hsq : Continuous (fun x ↦ estimatorSigmaSq (Module.finrank ℝ E) δ α β x) := by
      have heq : (fun x ↦ estimatorSigmaSq (Module.finrank ℝ E) δ α β x) =
          fun x ↦ 16 * Real.sqrt (2 * Real.pi) * (Module.finrank ℝ E : ℝ) *
            (α x + β x (2 * δ)) ^ 2 := by ext x; exact estimatorSigmaSq_eq _ _ _ _ _
      rw [heq]; exact continuous_const.mul (hc2_cont.pow 2)
    exact Real.continuous_sqrt.comp hsq
  have hℓ_cont : Continuous (fun x ↦ localSmoothness c δ α β x (rad x)) := by
    have hfn : (fun x ↦ localSmoothness c δ α β x (rad x)) =
        fun x ↦ c * Real.sqrt (Module.finrank ℝ E) *
          (2 * α x + β x δ + β x (rad x + δ)) / (2 * δ) := by
      ext x; exact localSmoothness_eq _ _ _ _ _ _
    rw [hfn]
    have hβr := continuous_beta_comp hf (hrad_cont.add continuous_const)
      fun x ↦ add_nonneg (hrad_nn x) hδ.le
    exact (continuous_const.mul (((continuous_const.mul hf.continuous_alpha).add
      (continuous_beta_comp hf continuous_const fun _ ↦ hδ.le)).add hβr)).div_const _
  have hb1 : Continuous (fun x ↦
      Δ / (2 * ((Module.finrank ℝ E : ℝ) + 1) * (α x + β x (3 * δ) + 1) ^ 2)) :=
    continuous_const.div (continuous_const.mul ((hc3_cont.add continuous_const).pow 2))
      fun x ↦ by have := mod_three_pos hf hδ hmod_pos x; positivity
  have hb2 : Continuous (fun x ↦ Real.sqrt 6 / 12 *
      (Δ / (Real.sqrt (estimatorSigmaSq (Module.finrank ℝ E) δ α β x) * (α x + β x δ)))) :=
    continuous_const.mul <| continuous_const.div (hσ_cont.mul hc1_cont) fun x ↦
      mul_ne_zero (Real.sqrt_pos.2 (estimatorSigmaSq_pos h1 hf hδ hmod_pos x)).ne'
        (hmod_pos x).ne'
  have hb3 : Continuous (fun x ↦ 1 / ((Module.finrank ℝ E : ℝ) * (α x + β x (3 * δ))) *
      Real.sqrt (Δ / localSmoothness c δ α β x (rad x))) :=
    (continuous_const.div (continuous_const.mul hc3_cont) fun x ↦
      mul_ne_zero hd_pos.ne' (mod_three_pos hf hδ hmod_pos x).ne').mul <|
      Real.continuous_sqrt.comp <| continuous_const.div hℓ_cont fun x ↦
        (localSmoothness_pos h1 hf hc hδ (hrad_nn x) hmod_pos x).ne'
  exact hb1.min (hb2.min hb3)

/-- Strict positivity of `stepFactorWithRadius` for positive `Δ` and nonnegative `rad`. -/
theorem stepFactorWithRadius_pos (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hΔ : 0 < Δ) (hmod_pos : ∀ x, 0 < α x + β x δ)
    {rad : E → ℝ} (hrad_nn : ∀ x, 0 ≤ rad x) (x : E) :
    0 < stepFactorWithRadius c δ Δ α β rad x := by
  dsimp [stepFactorWithRadius]
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 (by omega)
  have hc1 := hmod_pos x
  have hc3 := mod_three_pos hf hδ hmod_pos x
  have hσ := Real.sqrt_pos.2 (estimatorSigmaSq_pos h1 hf hδ hmod_pos x)
  have hℓ := localSmoothness_pos h1 hf hc hδ (hrad_nn x) hmod_pos x
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Continuity of `rsgfUniformFactor` under subgradient growth and positive local modulus. -/
theorem continuous_rsgfUniformFactor (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 ≤ Δ) (hmod_pos : ∀ x, 0 < α x + β x δ) :
    Continuous (rsgfUniformFactor c δ Δ α β) :=
  continuous_stepFactorWithRadius h1 hf (zero_lt_one.trans_le hc) hδ hmod_pos
    continuous_const (fun _ ↦ hΔ)

/-- Continuity of `rsgfStepFactor` under subgradient growth and positive local modulus. -/
theorem continuous_rsgfStepFactor (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 ≤ Δ)
    (hmod_pos : ∀ x, 0 < α x + β x δ) :
    Continuous (rsgfStepFactor c δ Δ T α β) := by
  have hc3_cont : Continuous (fun x ↦ α x + β x (3 * δ)) :=
    hf.continuous_alpha.add (continuous_beta_comp hf continuous_const fun _ ↦ by positivity)
  by_cases hT0 : T = 0
  · subst hT0
    have heq : rsgfStepFactor c δ Δ 0 α β = stepFactorWithRadius c δ Δ α β (fun _ ↦ 0) := by
      ext x; simp [rsgfStepFactor, stepFactorWithRadius]
    rw [heq]
    exact continuous_stepFactorWithRadius h1 hf (zero_lt_one.trans_le hc) hδ hmod_pos
      continuous_const (fun _ ↦ le_rfl)
  · have hT_pos : (0 : ℝ) < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
    have hrad : Continuous (fun x ↦ Δ / ((α x + β x (3 * δ) + 1) * Real.sqrt (T : ℝ))) :=
      continuous_const.div ((hc3_cont.add continuous_const).mul continuous_const) fun x ↦ by
        have := mod_three_pos hf hδ hmod_pos x; positivity
    exact continuous_stepFactorWithRadius h1 hf (zero_lt_one.trans_le hc) hδ hmod_pos hrad
      fun x ↦ by have := mod_three_pos hf hδ hmod_pos x; positivity

/-- Continuity of `rsgfStepFactorLiteral` under subgradient growth and positive local modulus. -/
theorem continuous_rsgfStepFactorLiteral (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 ≤ Δ)
    (hmod_pos : ∀ x, 0 < α x + β x δ) :
    Continuous (rsgfStepFactorLiteral c δ Δ T α β) := by
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 (by omega)
  have hc3_cont : Continuous (fun x ↦ α x + β x (3 * δ)) :=
    hf.continuous_alpha.add (continuous_beta_comp hf continuous_const fun _ ↦ by positivity)
  by_cases hT0 : T = 0
  · subst hT0
    have heq : rsgfStepFactorLiteral c δ Δ 0 α β =
        stepFactorWithRadius c δ Δ α β (fun _ ↦ 0) := by
      ext x; simp [rsgfStepFactorLiteral, stepFactorWithRadius]
    rw [heq]
    exact continuous_stepFactorWithRadius h1 hf (zero_lt_one.trans_le hc) hδ hmod_pos
      continuous_const (fun _ ↦ le_rfl)
  · have hT_pos : (0 : ℝ) < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
    have hrad : Continuous (fun x ↦
        Δ / ((Module.finrank ℝ E : ℝ) * (α x + β x (3 * δ) + 1) * Real.sqrt (T : ℝ))) :=
      continuous_const.div
        ((continuous_const.mul (hc3_cont.add continuous_const)).mul continuous_const)
        fun x ↦ by have := mod_three_pos hf hδ hmod_pos x; positivity
    exact continuous_stepFactorWithRadius h1 hf (zero_lt_one.trans_le hc) hδ hmod_pos hrad
      fun x ↦ by have := mod_three_pos hf hδ hmod_pos x; positivity

/-- Continuity of `rsgfStepSize`. -/
theorem continuous_rsgfStepSize (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ p : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 ≤ Δ)
    (hmod_pos : ∀ x, 0 < α x + β x δ) :
    Continuous (rsgfStepSize c δ Δ p T α β) :=
  (continuous_rsgfStepFactor h1 hf hc hδ hΔ hmod_pos).div_const _

/-- Continuity of `rsgfStepSizeLiteral`. -/
theorem continuous_rsgfStepSizeLiteral (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ p : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 ≤ Δ)
    (hmod_pos : ∀ x, 0 < α x + β x δ) :
    Continuous (rsgfStepSizeLiteral c δ Δ p T α β) :=
  (continuous_rsgfStepFactorLiteral h1 hf hc hδ hΔ hmod_pos).div_const _

/-- Strict positivity of `rsgfUniformFactor`. -/
theorem rsgfUniformFactor_pos (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ) (hmod_pos : ∀ x, 0 < α x + β x δ)
    (x : E) :
    0 < rsgfUniformFactor c δ Δ α β x :=
  stepFactorWithRadius_pos h1 hf (zero_lt_one.trans_le hc) hδ hΔ hmod_pos (fun _ ↦ hΔ.le) x

/-- Strict positivity of `rsgfStepFactor`. -/
theorem rsgfStepFactor_pos (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hmod_pos : ∀ x, 0 < α x + β x δ) (x : E) :
    0 < rsgfStepFactor c δ Δ T α β x :=
  stepFactorWithRadius_pos h1 hf (zero_lt_one.trans_le hc) hδ hΔ hmod_pos
    (fun z ↦ by have := mod_three_pos hf hδ hmod_pos z; positivity) x

/-- Strict positivity of `rsgfStepFactorLiteral`. -/
theorem rsgfStepFactorLiteral_pos (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hmod_pos : ∀ x, 0 < α x + β x δ) (x : E) :
    0 < rsgfStepFactorLiteral c δ Δ T α β x :=
  stepFactorWithRadius_pos h1 hf (zero_lt_one.trans_le hc) hδ hΔ hmod_pos
    (fun z ↦ by have := mod_three_pos hf hδ hmod_pos z; positivity) x

/-- Lower bound `1 / 2 < Real.log (2 * T / p)` for `p ∈ (0, 1)` and `1 ≤ T`. -/
theorem half_lt_log_two_mul_div {p : ℝ} {T : ℕ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hT : 1 ≤ T) :
    1 / 2 < Real.log (2 * (T : ℝ) / p) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hT_ge : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
  have hgt : 2 < 2 * (T : ℝ) / p := by rw [lt_div_iff₀ hp.1]; nlinarith [hp.2]
  exact (Real.log_exp (1 / 2 : ℝ)) ▸ Real.log_lt_log (Real.exp_pos _) (hexp_half.trans_lt hgt)

/-- Lower bound `9 / 8 < Real.log (2 * T / p)` for `p ∈ (0, 1)` and `2 ≤ T`. -/
theorem nine_eighths_lt_log_two_mul_div {p : ℝ} {T : ℕ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hT2 : 2 ≤ T) :
    9 / 8 < Real.log (2 * (T : ℝ) / p) := by
  have h1 : (23 / 32 : ℝ) ≤ Real.exp (-(9 / 32 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(9 / 32 : ℝ))]
  have h2 : (23 / 32 : ℝ) ^ 2 ≤ Real.exp (-(9 / 16 : ℝ)) := by
    calc (23 / 32 : ℝ) ^ 2 ≤ Real.exp (-(9 / 32 : ℝ)) * Real.exp (-(9 / 32 : ℝ)) := by nlinarith
      _ = Real.exp (-(9 / 16 : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have h4 : (1 / 4 : ℝ) < Real.exp (-(9 / 8 : ℝ)) := by
    calc (1 / 4 : ℝ) < ((23 / 32 : ℝ) ^ 2) ^ 2 := by norm_num
      _ ≤ Real.exp (-(9 / 16 : ℝ)) * Real.exp (-(9 / 16 : ℝ)) := by nlinarith
      _ = Real.exp (-(9 / 8 : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hexp_lt4 : Real.exp (9 / 8 : ℝ) < 4 := by
    have hprod : Real.exp (-(9 / 8 : ℝ)) * Real.exp (9 / 8 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (9 / 8 : ℝ)]
  have hT_ge : (2 : ℝ) ≤ (T : ℝ) := Nat.ofNat_le_cast.2 hT2
  have h4_lt : 4 < 2 * (T : ℝ) / p := by rw [lt_div_iff₀ hp.1]; nlinarith [hp.2]
  exact (Real.log_exp (9 / 8 : ℝ)) ▸ Real.log_lt_log (Real.exp_pos _) (hexp_lt4.trans h4_lt)

/-- Strict positivity of `rsgfStepSize` for `p ∈ (0, 1)` and `1 ≤ T`. -/
theorem rsgfStepSize_pos (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ p : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hT : 1 ≤ T) (hmod_pos : ∀ x, 0 < α x + β x δ) (x : E) :
    0 < rsgfStepSize c δ Δ p T α β x := by
  rw [rsgfStepSize_apply]
  have hlog : 0 < Real.log (2 * (T : ℝ) / p) := by linarith [half_lt_log_two_mul_div hp hT]
  have hsqrt : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  exact div_pos (rsgfStepFactor_pos h1 hf hc hδ hΔ hmod_pos x) (mul_pos hlog hsqrt)

/-- Strict positivity of `rsgfStepSizeLiteral` for `p ∈ (0, 1)` and `1 ≤ T`. -/
theorem rsgfStepSizeLiteral_pos (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ p : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hT : 1 ≤ T) (hmod_pos : ∀ x, 0 < α x + β x δ) (x : E) :
    0 < rsgfStepSizeLiteral c δ Δ p T α β x := by
  rw [rsgfStepSizeLiteral_apply]
  have hlog : 0 < Real.log (2 * (T : ℝ) / p) := by linarith [half_lt_log_two_mul_div hp hT]
  have hsqrt : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  exact div_pos (rsgfStepFactorLiteral_pos h1 hf hc hδ hΔ hmod_pos x) (mul_pos hlog hsqrt)

/-- For every `1 ≤ T` and `0 < Δ`, the horizon-independent factor `rsgfUniformFactor` lower-bounds
`rsgfStepFactor` pointwise. -/
theorem rsgfUniformFactor_le_rsgfStepFactor (h1 : 1 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {α : E → ℝ} {β : E → ℝ → ℝ} (hf : HasSubgradGrowth f α β)
    {c δ Δ : ℝ} {T : ℕ} (hc : 1 ≤ c) (hδ : 0 < δ) (hΔ : 0 < Δ) (hT : 1 ≤ T)
    (hmod_pos : ∀ x, 0 < α x + β x δ) (x : E) :
    rsgfUniformFactor c δ Δ α β x ≤ rsgfStepFactor c δ Δ T α β x := by
  rw [rsgfUniformFactor_apply, rsgfStepFactor_apply]
  refine min_le_min_left _ (min_le_min_left _ ?_)
  set r := Δ / ((α x + β x (3 * δ) + 1) * Real.sqrt (T : ℝ))
  have hc3 : 0 < α x + β x (3 * δ) := mod_three_pos hf hδ hmod_pos x
  have hden1 : 1 ≤ (α x + β x (3 * δ) + 1) * Real.sqrt (T : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hT))
  have hr_nn : 0 ≤ r := by positivity
  have hℓ_pos := localSmoothness_pos h1 hf (zero_lt_one.trans_le hc) hδ hr_nn hmod_pos x
  have hℓ_le := monotoneOn_localSmoothness hf (zero_le_one.trans hc) hδ x hr_nn hΔ.le
    (div_le_self hΔ.le hden1)
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hΔ.le hℓ_pos hℓ_le)) (by positivity)

end StepSizeRegularity

/-! ### 2. Twelve-Dimensional Counterexample to the Literal Radius Step Bound -/

/-- On `EuclideanSpace ℝ (Fin 12)`, the coercive `1`-Lipschitz norm objective `f z = ‖z‖` satisfies
`HasSubgradGrowth` with `α = 1`, `β = 0`, positive modulus, `IsLevelBounded`, lower bound `0`, and
initial gap `< 4` at `x₀ = 2 e₀`, yet at `T = 2`, `p = 1 / 2`, `c = 1`, `δ = 1`, `Δ = 4`, and
unit direction `w = e₀`, the literal step size strictly violates the one-step radius bound
`η_lit(x₀) * ‖twoPointEstimator f δ x₀ w‖ ≤ Δ / (d * (α(x₀) + β(x₀, 3δ) + 1) * √T)`. -/
theorem counterexample_rsgf_literal_radius_step :
    let E := EuclideanSpace ℝ (Fin 12)
    let f : E → ℝ := fun z ↦ ‖z‖
    let α : E → ℝ := fun _ ↦ 1
    let β : E → ℝ → ℝ := fun _ _ ↦ 0
    let x₀ : E := EuclideanSpace.single 0 2
    let w : E := EuclideanSpace.single 0 1
    HasSubgradGrowth f α β ∧
      (∀ z : E, 0 < α z + β z 1) ∧
      IsLevelBounded (NonsmoothOptimization.ballSmoothedFun 1 f) ∧
      (∀ z : E, 0 ≤ NonsmoothOptimization.ballSmoothedFun 1 f z) ∧
      NonsmoothOptimization.ballSmoothedFun 1 f x₀ - 0 < 4 ∧
      w ∈ sphere (0 : E) 1 ∧
      (4 : ℝ) / ((Module.finrank ℝ E : ℝ) * (α x₀ + β x₀ (3 * 1) + 1) * Real.sqrt (2 : ℕ)) <
        rsgfStepSizeLiteral 1 1 4 (1 / 2) 2 α β x₀ *
          ‖NonsmoothOptimization.twoPointEstimator f 1 x₀ w‖ := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 12)
  have hfin : Module.finrank ℝ E = 12 := finrank_euclideanSpace_fin
  have hlip : LipschitzWith 1 (fun z : E ↦ ‖z‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  have hgrowth : HasSubgradGrowth (fun z : E ↦ ‖z‖) (fun _ ↦ 1) (fun _ _ ↦ 0) := by
    simpa using hasSubgradGrowth_of_lipschitzWith hlip
  have hlev : IsLevelBounded (NonsmoothOptimization.ballSmoothedFun 1 (fun z : E ↦ ‖z‖)) :=
    isLevelBounded_ballSmoothedFun_of_error_bound hlip.continuous zero_le_one
      (singleton_nonempty (0 : E)) Bornology.isBounded_singleton (f_star := 0) one_pos le_rfl
      fun z ↦ by simp [Metric.infDist_singleton, dist_zero_right]
  have hf_nn (z : E) : 0 ≤ NonsmoothOptimization.ballSmoothedFun 1 (fun u : E ↦ ‖u‖) z := by
    rw [NonsmoothOptimization.ballSmoothedFun_def]
    exact integral_nonneg fun u ↦ norm_nonneg _
  let x₀ : E := EuclideanSpace.single 0 2
  let w : E := EuclideanSpace.single 0 1
  have hnorm_single (a : ℝ) : ‖EuclideanSpace.single (0 : Fin 12) a‖ = |a| := by
    have hsq : ‖EuclideanSpace.single (0 : Fin 12) a‖ ^ 2 = |a| ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single 0]
      · simp [EuclideanSpace.single]
      · intro j _ hj; simp [EuclideanSpace.single, hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 12) a), abs_nonneg a]
  have hw_norm : ‖w‖ = 1 := (hnorm_single 1).trans (by norm_num)
  have hw_mem : w ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hw_norm
  have hx₀_norm : ‖x₀‖ = 2 := (hnorm_single 2).trans (by norm_num)
  have hx₀_gap : NonsmoothOptimization.ballSmoothedFun 1 (fun z : E ↦ ‖z‖) x₀ - 0 < 4 := by
    have habs := abs_ballSmoothedFun_sub_le_of_hasSubgradGrowth hgrowth zero_le_one x₀
    rw [hx₀_norm] at habs; linarith [(abs_le.1 habs).2]
  refine ⟨hgrowth, fun _ ↦ by norm_num, hlev, hf_nn, hx₀_gap, hw_mem, ?_⟩
  have hxpw : ‖x₀ + (1 : ℝ) • w‖ = 3 := by
    have heq : x₀ + (1 : ℝ) • w = EuclideanSpace.single 0 3 := by
      ext i
      rw [PiLp.add_apply, PiLp.smul_apply]
      simp only [x₀, w, smul_eq_mul, one_mul, EuclideanSpace.single, PiLp.single_apply]
      by_cases hi : i = 0 <;> simp [hi]; norm_num
    rw [heq]; exact (hnorm_single 3).trans (by norm_num)
  have hxmw : ‖x₀ - (1 : ℝ) • w‖ = 1 := by
    have heq : x₀ - (1 : ℝ) • w = EuclideanSpace.single 0 1 := by
      ext i
      rw [PiLp.sub_apply, PiLp.smul_apply]
      simp only [x₀, w, smul_eq_mul, one_mul, EuclideanSpace.single, PiLp.single_apply]
      by_cases hi : i = 0 <;> simp [hi]; norm_num
    rw [heq]; exact (hnorm_single 1).trans (by norm_num)
  have hest_norm : ‖NonsmoothOptimization.twoPointEstimator (fun z : E ↦ ‖z‖) 1 x₀ w‖ = 12 := by
    rw [NonsmoothOptimization.twoPointEstimator_def, hfin, hxpw, hxmw, norm_smul, norm_smul,
      hw_norm]
    norm_num
  have hlog8_pos : 0 < Real.log (2 * ((2 : ℕ) : ℝ) / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  have hlog8_lt : Real.log (2 * ((2 : ℕ) : ℝ) / (1 / 2 : ℝ)) < 21 / 10 := by
    rw [show 2 * ((2 : ℕ) : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow,
      Nat.cast_ofNat]
    have hexp7 : (2 : ℝ) < Real.exp (7 / 10 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
    linarith [(Real.log_lt_iff_lt_exp zero_lt_two).2 hexp7]
  have hσ_pos : 0 < Real.sqrt (estimatorSigmaSq 12 1 (fun _ : E ↦ (1 : ℝ)) (fun _ _ ↦ 0) x₀) := by
    rw [estimatorSigmaSq_eq]; positivity
  have hσ_lt : Real.sqrt (estimatorSigmaSq 12 1 (fun _ : E ↦ (1 : ℝ)) (fun _ _ ↦ 0) x₀) < 22 := by
    rw [estimatorSigmaSq_eq, Real.sqrt_lt' (by norm_num)]
    have h2pi : Real.sqrt (2 * Real.pi) < 121 / 48 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
    norm_num
    rw [← Real.sqrt_mul zero_le_two]
    linarith
  have hℓ_pos : 0 < localSmoothness 1 1 (fun _ : E ↦ (1 : ℝ)) (fun _ _ ↦ 0) x₀
      (4 / ((12 : ℝ) * (1 + 0 + 1) * Real.sqrt (2 : ℕ))) := by
    rw [localSmoothness_eq, hfin]; positivity
  have hℓ_lt : localSmoothness 1 1 (fun _ : E ↦ (1 : ℝ)) (fun _ _ ↦ 0) x₀
      (4 / ((12 : ℝ) * (1 + 0 + 1) * Real.sqrt (2 : ℕ))) < 4 := by
    rw [localSmoothness_eq, hfin]
    have hsq12 : Real.sqrt ((12 : ℕ) : ℝ) < 4 := by
      rw [Nat.cast_ofNat, Real.sqrt_lt' (by norm_num)]; norm_num
    rw [show (1 : ℝ) * Real.sqrt ((12 : ℕ) : ℝ) * (2 * 1 + 0 + 0) / (2 * 1) =
        Real.sqrt ((12 : ℕ) : ℝ) by ring]
    exact hsq12
  have hC_gt : (7 / 240 : ℝ) <
      rsgfStepFactorLiteral 1 1 4 2 (fun _ : E ↦ (1 : ℝ)) (fun _ _ ↦ 0) x₀ := by
    rw [rsgfStepFactorLiteral_apply, hfin]
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · have hsq6 : (12 / 5 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hfrac : (4 / 22 : ℝ) <
          4 / (Real.sqrt (estimatorSigmaSq 12 1 (fun _ : E ↦ (1 : ℝ)) (fun _ _ ↦ 0) x₀) *
            (1 + 0)) := by
        rw [add_zero, mul_one, div_lt_div_iff₀ (by norm_num) hσ_pos]; linarith
      have hprod := mul_lt_mul'' (by linarith : (12 / 5 / 12 : ℝ) < Real.sqrt 6 / 12)
        hfrac (by norm_num) (by norm_num)
      linarith
    · have hfrac : (1 : ℝ) < 4 / localSmoothness 1 1 (fun _ : E ↦ (1 : ℝ)) (fun _ _ ↦ 0) x₀
          (4 / (((12 : ℕ) : ℝ) * (1 + 0 + 1) * Real.sqrt (2 : ℕ))) := by
        rw [Nat.cast_ofNat, one_lt_div hℓ_pos]; exact hℓ_lt
      have hsq : (1 : ℝ) < Real.sqrt (4 / localSmoothness 1 1 (fun _ : E ↦ (1 : ℝ)) (fun _ _ ↦ 0)
          x₀ (4 / (((12 : ℕ) : ℝ) * (1 + 0 + 1) * Real.sqrt (2 : ℕ)))) := by
        rw [Real.lt_sqrt zero_le_one]; linarith
      norm_num at hsq ⊢; linarith
  rw [rsgfStepSizeLiteral_apply, hest_norm, hfin]
  have hsq2 : (0 : ℝ) < Real.sqrt ((2 : ℕ) : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hstep1 : (7 / 240 : ℝ) / ((21 / 10 : ℝ) * Real.sqrt ((2 : ℕ) : ℝ)) <
      rsgfStepFactorLiteral 1 1 4 2 (fun _ : E ↦ (1 : ℝ)) (fun _ _ ↦ 0) x₀ /
        (Real.log (2 * ((2 : ℕ) : ℝ) / (1 / 2 : ℝ)) * Real.sqrt ((2 : ℕ) : ℝ)) :=
    div_lt_div₀ hC_gt (mul_lt_mul_of_pos_right hlog8_lt hsq2).le (by linarith)
      (mul_pos hlog8_pos hsq2)
  have hlhs_eq : (4 : ℝ) / (((12 : ℕ) : ℝ) * (1 + 0 + 1) * Real.sqrt ((2 : ℕ) : ℝ)) =
      (7 / 240 : ℝ) / ((21 / 10 : ℝ) * Real.sqrt ((2 : ℕ) : ℝ)) * 12 := by
    field_simp [hsq2.ne']; ring
  rw [hlhs_eq]
  exact mul_lt_mul_of_pos_right hstep1 (by norm_num)

end Papers.arxiv_2508_13496

end
