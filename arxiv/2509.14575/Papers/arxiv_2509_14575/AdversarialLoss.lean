module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrew Qing He, Wei Cai, "Learning Neural Pushforward Samplers for Distributions from
Fokker-Planck Equations by Weak Adversarial Training", arXiv:2509.14575,
https://arxiv.org/abs/2509.14575. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2509_14575.SteadyOperators
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Adversarial Weak Loss, Monte Carlo Estimation, and Pushforward Change of Variables

This module formalizes the steady-state adversarial training loss functional, Monte Carlo
sampling estimators and their unbiasedness/variance bounds, neural pushforward network
measurability/smoothness, and the diffeomorphic pushforward change-of-variables theory from
Sections 2.1.3 and 2.2 of He and Cai (`arXiv:2509.14575`).

## Main declarations

- `Papers.arxiv_2509_14575.PlaneWaveParam`: parameter record `(w, β) ∈ ℝⁿ × ℝ` for a
  sinusoidal plane-wave test function.
- `Papers.arxiv_2509_14575.empiricalWeakMean`,
  `Papers.arxiv_2509_14575.steadyTotalLoss`,
  `Papers.arxiv_2509_14575.populationWeakLoss`,
  `Papers.arxiv_2509_14575.worstCasePopulationWeakLoss`:
  empirical batch mean `Ê^{(k)}`, squared adversarial loss `L_total = (1/K) ∑_k (Ê^{(k)})^2`,
  population weak loss functional, and extended-real (`ℝ≥0∞`) worst-case minimax objective.
- `Papers.arxiv_2509_14575.steadyTotalLoss_nonneg`,
  `Papers.arxiv_2509_14575.steadyTotalLoss_eq_zero_iff`,
  `Papers.arxiv_2509_14575.populationWeakLoss_nonneg`,
  `Papers.arxiv_2509_14575.populationWeakLoss_eq_zero_iff`,
  `Papers.arxiv_2509_14575.populationWeakLoss_eq_zero_of_weakSolution`,
  `Papers.arxiv_2509_14575.worstCasePopulationWeakLoss_eq_zero_iff`,
  `Papers.arxiv_2509_14575.isMinOn_worstCasePopulationWeakLoss_of_weakSolution`,
  `Papers.arxiv_2509_14575.sSup_populationWeakLoss_le_of_weakSolution`,
  `Papers.arxiv_2509_14575.worstCasePopulationWeakLoss_dirac_eq_top`: nonnegativity,
  integrability-guarded exact-zero characterizations, `ℝ≥0∞` and bounded-set `sSup` global
  minimax optimality of weak solutions, and divergence (`= ⊤`) on singular non-solutions.
- `Papers.arxiv_2509_14575.contDiff_ann_pushforward_of_act`,
  `Papers.arxiv_2509_14575.measurable_ann_pushforward_of_act`,
  `Papers.arxiv_2509_14575.isProbabilityMeasure_map_ann_pushforward_of_act`,
  `Papers.arxiv_2509_14575.contDiff_ann_pushforward`,
  `Papers.arxiv_2509_14575.measurable_ann_pushforward`,
  `Papers.arxiv_2509_14575.isProbabilityMeasure_map_ann_pushforward`: smoothness, measurability,
  and probability conservation of `NeuralNetwork.ANN` pushforward maps for arbitrary smooth
  activations (including `Real.tanh` and SiLU).
- `Papers.arxiv_2509_14575.mcPushforwardEstimator`,
  `Papers.arxiv_2509_14575.integral_mcPushforwardEstimator_eq`,
  `Papers.arxiv_2509_14575.variance_mcPushforwardEstimator_eq`,
  `Papers.arxiv_2509_14575.empiricalWeakMean_eq_mcPushforwardEstimator`,
  `Papers.arxiv_2509_14575.integral_empiricalWeakMean_eq`: Monte Carlo pushforward estimator
  `(1/M) ∑_{m=1}^M f(F(r_m))`, exact unbiasedness, exact `Var(f) / M` variance scaling for
  independent identically distributed base samples, and unbiasedness of `empiricalWeakMean`.
- `Papers.arxiv_2509_14575.pushforwardDensityChangeOfVars`,
  `Papers.arxiv_2509_14575.map_withDensity_eq_withDensity_pushforwardDensityChangeOfVars`,
  `Papers.arxiv_2509_14575.uncorrectedDensityFormula_measure_counterexample`: diffeomorphic
  density recovery formula `ρ(x) = ρ̃(F⁻¹(x)) |det D F(F⁻¹(x))|⁻¹`, pushforward measure density
  theorem, and a compiling `withDensity` measure counterexample on `Fin 1 → ℝ` showing why
  `D F` must be evaluated at `F⁻¹(x)` rather than `x`.

## Source correspondence

From `main.tex` (Sections 2.1.3, 2.2, 3.1.2, and 3.5):
- Section 2.1.3, Eq. (7): `PlaneWaveParam`, `empiricalWeakMean`,
  `steadyTotalLoss`, `steadyTotalLoss_nonneg`, `steadyTotalLoss_eq_zero_iff`,
  `populationWeakLoss`, `populationWeakLoss_nonneg`, `populationWeakLoss_eq_zero_iff`,
  `sinPlaneWaveFamily`, `populationWeakLoss_eq_zero_of_weakSolution`,
  `worstCasePopulationWeakLoss`, `worstCasePopulationWeakLoss_eq_zero_iff`,
  `isMinOn_worstCasePopulationWeakLoss_of_weakSolution`,
  `sSup_populationWeakLoss_le_of_weakSolution`, `worstCasePopulationWeakLoss_dirac_eq_top`.
- Section 2.1.2 & Section 3.1.2 (`main.tex:91, 294`): `contDiff_ann_pushforward_of_act`,
  `measurable_ann_pushforward_of_act`, `isProbabilityMeasure_map_ann_pushforward_of_act`,
  `contDiff_ann_pushforward`, `measurable_ann_pushforward`,
  `isProbabilityMeasure_map_ann_pushforward`.
- Section 2.2, Eq. (8) & Section 3.5, Eqs. (38)–(39): `mcPushforwardEstimator`,
  `integral_mcPushforwardEstimator_eq`, `variance_mcPushforwardEstimator_eq`,
  `empiricalWeakMean_eq_mcPushforwardEstimator`, `integral_empiricalWeakMean_eq`.
- Section 2.2, Remark on Density Estimation, Eq. (9) (see `README.md#formalization-notes`,
  Entry 1, regarding the Jacobian evaluation point): `pushforwardDensityChangeOfVars`,
  `map_withDensity_eq_withDensity_pushforwardDensityChangeOfVars`,
  `uncorrectedDensityFormula_measure_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2509_14575

open ProbabilityTheory MeasureTheory NeuralNetwork
open scoped BigOperators ENNReal

/-! ### Adversarial Loss Functional for Steady-State Fokker–Planck Equations -/

section AdversarialLoss

variable {n d : ℕ}

/-- Trainable parameters `(w, β) ∈ ℝⁿ × ℝ` of a sinusoidal plane-wave test function
`f(x; w, β) = sin(w · x + β)`. -/
@[ext]
structure PlaneWaveParam (n : ℕ) where
  /-- Wavevector `w ∈ ℝⁿ`. -/
  weight : Fin n → ℝ
  /-- Phase bias `β ∈ ℝ`. -/
  bias : ℝ

/-- Sinusoidal test function associated to a `PlaneWaveParam n`. -/
noncomputable def PlaneWaveParam.testFn (η : PlaneWaveParam n) : (Fin n → ℝ) → ℝ :=
  sinPlaneWave η.weight η.bias

lemma PlaneWaveParam.testFn_def (η : PlaneWaveParam n) :
    η.testFn = sinPlaneWave η.weight η.bias := rfl

@[simp, grind =]
lemma PlaneWaveParam.testFn_apply (η : PlaneWaveParam n) (x : Fin n → ℝ) :
    η.testFn x = Real.sin (dotProduct η.weight x + η.bias) := rfl

/-- Empirical batch mean of `ℒ f^{(k)}` over `M` pushed-forward samples `F(r_m)`:
`Ê^{(k)}(F, η) = (1/M) ∑_{m=1}^M ℒ f(·; η)(F(r_m))`. -/
noncomputable def empiricalWeakMean (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M : ℕ} (F : (Fin d → ℝ) → (Fin n → ℝ)) (samples : Fin M → Fin d → ℝ)
    (η : PlaneWaveParam n) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, fpeWeakOp b a η.testFn (F (samples m))

lemma empiricalWeakMean_def (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M : ℕ} (F : (Fin d → ℝ) → (Fin n → ℝ)) (samples : Fin M → Fin d → ℝ) :
    empiricalWeakMean b a F samples =
      fun η ↦ (1 / (M : ℝ)) * ∑ m : Fin M, fpeWeakOp b a η.testFn (F (samples m)) := rfl

@[simp, grind =]
lemma empiricalWeakMean_apply (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M : ℕ} (F : (Fin d → ℝ) → (Fin n → ℝ)) (samples : Fin M → Fin d → ℝ)
    (η : PlaneWaveParam n) :
    empiricalWeakMean b a F samples η =
      (1 / (M : ℝ)) * ∑ m : Fin M, fpeWeakOp b a η.testFn (F (samples m)) := rfl

/-- Empirical squared weak-form loss across `K` plane-wave test functions:
`L_total(F, η) = (1/K) ∑_{k=1}^K (Ê^{(k)}(F, η_k))^2`. -/
noncomputable def steadyTotalLoss (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M K : ℕ} (F : (Fin d → ℝ) → (Fin n → ℝ)) (samples : Fin M → Fin d → ℝ)
    (η : Fin K → PlaneWaveParam n) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, (empiricalWeakMean b a F samples (η k)) ^ 2

lemma steadyTotalLoss_def (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M K : ℕ} (F : (Fin d → ℝ) → (Fin n → ℝ)) (samples : Fin M → Fin d → ℝ) :
    steadyTotalLoss b a F samples =
      fun η : Fin K → PlaneWaveParam n ↦
        (1 / (K : ℝ)) * ∑ k : Fin K, (empiricalWeakMean b a F samples (η k)) ^ 2 := rfl

@[simp, grind =]
lemma steadyTotalLoss_apply (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M K : ℕ} (F : (Fin d → ℝ) → (Fin n → ℝ)) (samples : Fin M → Fin d → ℝ)
    (η : Fin K → PlaneWaveParam n) :
    steadyTotalLoss b a F samples η =
      (1 / (K : ℝ)) * ∑ k : Fin K, (empiricalWeakMean b a F samples (η k)) ^ 2 := rfl

/-- The empirical adversarial loss `steadyTotalLoss` is always nonnegative. -/
theorem steadyTotalLoss_nonneg (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M K : ℕ} (F : (Fin d → ℝ) → (Fin n → ℝ)) (samples : Fin M → Fin d → ℝ)
    (η : Fin K → PlaneWaveParam n) :
    0 ≤ steadyTotalLoss b a F samples η := by
  rw [steadyTotalLoss_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `K > 0`, the empirical adversarial loss vanishes if and only if every test function
achieves zero empirical weak residual `Ê^{(k)} = 0`. -/
theorem steadyTotalLoss_eq_zero_iff (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M K : ℕ} (hK : 0 < K) (F : (Fin d → ℝ) → (Fin n → ℝ))
    (samples : Fin M → Fin d → ℝ) (η : Fin K → PlaneWaveParam n) :
    steadyTotalLoss b a F samples η = 0 ↔
      ∀ k : Fin K, empiricalWeakMean b a F samples (η k) = 0 := by
  rw [steadyTotalLoss_apply]
  have hKpos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  rw [mul_eq_zero, or_iff_right hKpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

/-- Population-level weak adversarial loss for a measure `μ` against `K` plane-wave test
functions: `(1/K) ∑_{k=1}^K (∫ ℒ f^{(k)} dμ)^2`. -/
noncomputable def populationWeakLoss (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (μ : Measure (Fin n → ℝ)) (η : Fin K → PlaneWaveParam n) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, (∫ x, fpeWeakOp b a (η k).testFn x ∂μ) ^ 2

lemma populationWeakLoss_def (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (μ : Measure (Fin n → ℝ)) :
    populationWeakLoss b a μ =
      fun η : Fin K → PlaneWaveParam n ↦
        (1 / (K : ℝ)) * ∑ k : Fin K, (∫ x, fpeWeakOp b a (η k).testFn x ∂μ) ^ 2 := rfl

@[simp, grind =]
lemma populationWeakLoss_apply (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (μ : Measure (Fin n → ℝ)) (η : Fin K → PlaneWaveParam n) :
    populationWeakLoss b a μ η =
      (1 / (K : ℝ)) * ∑ k : Fin K, (∫ x, fpeWeakOp b a (η k).testFn x ∂μ) ^ 2 := rfl

/-- The population weak adversarial loss is always nonnegative. -/
theorem populationWeakLoss_nonneg (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (μ : Measure (Fin n → ℝ)) (η : Fin K → PlaneWaveParam n) :
    0 ≤ populationWeakLoss b a μ η := by
  rw [populationWeakLoss_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma populationWeakLoss_eq_zero_iff_integral (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (hK : 0 < K) (μ : Measure (Fin n → ℝ)) (η : Fin K → PlaneWaveParam n) :
    populationWeakLoss b a μ η = 0 ↔
      ∀ k : Fin K, ∫ x, fpeWeakOp b a (η k).testFn x ∂μ = 0 := by
  rw [populationWeakLoss_apply]
  have hKpos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  rw [mul_eq_zero, or_iff_right hKpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

/-- For `K > 0` and any probability measure `μ` under which each mode `fpeWeakOp b a (η k).testFn`
is integrable, `populationWeakLoss b a μ η = 0` if and only if `μ` satisfies
`IsSteadyFPEWeakMeasureSolution` against the finite ensemble `Set.range fun k ↦ (η k).testFn`. -/
theorem populationWeakLoss_eq_zero_iff (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (hK : 0 < K) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (η : Fin K → PlaneWaveParam n)
    (hint : ∀ k : Fin K, Integrable (fpeWeakOp b a (η k).testFn) μ) :
    populationWeakLoss b a μ η = 0 ↔
      IsSteadyFPEWeakMeasureSolution b a (Set.range fun k ↦ (η k).testFn) μ := by
  rw [populationWeakLoss_eq_zero_iff_integral b a hK μ η, isSteadyFPEWeakMeasureSolution_iff]
  refine ⟨fun h ↦ ⟨inferInstance, ?_⟩, fun ⟨_, h⟩ k ↦ (h _ ⟨k, rfl⟩).2⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨hint k, h k⟩

/-- The set of all sinusoidal plane-wave test functions on `Fin n → ℝ`. -/
def sinPlaneWaveFamily (n : ℕ) : Set ((Fin n → ℝ) → ℝ) :=
  {f | ∃ (w : Fin n → ℝ) (β : ℝ), f = sinPlaneWave w β}

@[simp, grind =]
lemma mem_sinPlaneWaveFamily_iff (f : (Fin n → ℝ) → ℝ) :
    f ∈ sinPlaneWaveFamily n ↔ ∃ (w : Fin n → ℝ) (β : ℝ), f = sinPlaneWave w β := Iff.rfl

/-- Every `PlaneWaveParam.testFn` belongs to `sinPlaneWaveFamily n`. -/
lemma PlaneWaveParam.testFn_mem_sinPlaneWaveFamily (η : PlaneWaveParam n) :
    η.testFn ∈ sinPlaneWaveFamily n :=
  ⟨η.weight, η.bias, rfl⟩

/-- Any weak steady-state Fokker–Planck solution `μ` against sinusoidal plane waves achieves zero
population loss against every adversary ensemble `η`. -/
theorem populationWeakLoss_eq_zero_of_weakSolution
    {b : (Fin n → ℝ) → Fin n → ℝ} {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {μ : Measure (Fin n → ℝ)}
    (hsol : IsSteadyFPEWeakMeasureSolution b a (sinPlaneWaveFamily n) μ)
    {K : ℕ} (η : Fin K → PlaneWaveParam n) :
    populationWeakLoss b a μ η = 0 := by
  rw [populationWeakLoss_apply]
  have hzero : ∀ k : Fin K, ∫ x, fpeWeakOp b a (η k).testFn x ∂μ = 0 := fun k ↦
    (hsol.2 (η k).testFn (η k).testFn_mem_sinPlaneWaveFamily).2
  simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    mul_zero]

/-- Extended-real (`ℝ≥0∞`) worst-case population adversarial loss across all `K`-tuples of
sinusoidal plane-wave parameters:
`sup_{η} ENNReal.ofReal (populationWeakLoss b a μ η)`.
Valuing the unconstrained supremum in the complete lattice `ℝ≥0∞` avoids `Real.iSup` collapsing
to `0` when second-order plane-wave residuals grow unboundedly as `‖w‖ → ∞`. -/
noncomputable def worstCasePopulationWeakLoss (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ) (μ : Measure (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨆ η : Fin K → PlaneWaveParam n, ENNReal.ofReal (populationWeakLoss b a μ η)

lemma worstCasePopulationWeakLoss_def (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (K : ℕ) :
    worstCasePopulationWeakLoss b a K =
      fun μ ↦ ⨆ η : Fin K → PlaneWaveParam n, ENNReal.ofReal (populationWeakLoss b a μ η) := rfl

@[simp, grind =]
lemma worstCasePopulationWeakLoss_apply (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (K : ℕ) (μ : Measure (Fin n → ℝ)) :
    worstCasePopulationWeakLoss b a K μ =
      ⨆ η : Fin K → PlaneWaveParam n, ENNReal.ofReal (populationWeakLoss b a μ η) := rfl

/-- For `K > 0` and any probability measure `μ` under which sinusoidal plane-wave weak residuals
are integrable, `worstCasePopulationWeakLoss b a K μ = 0` if and only if `μ` is a weak steady-state
Fokker–Planck solution against `sinPlaneWaveFamily n`. -/
theorem worstCasePopulationWeakLoss_eq_zero_iff
    (b : (Fin n → ℝ) → Fin n → ℝ) (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (hK : 0 < K) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hint : ∀ f ∈ sinPlaneWaveFamily n, Integrable (fpeWeakOp b a f) μ) :
    worstCasePopulationWeakLoss b a K μ = 0 ↔
      IsSteadyFPEWeakMeasureSolution b a (sinPlaneWaveFamily n) μ := by
  rw [worstCasePopulationWeakLoss_apply, ENNReal.iSup_eq_zero]
  refine ⟨fun h ↦ ⟨inferInstance, fun f hf ↦ ⟨hint f hf, ?_⟩⟩, fun hsol η ↦ ?_⟩
  · obtain ⟨w, β, rfl⟩ := hf
    let η : Fin K → PlaneWaveParam n := fun _ ↦ ⟨w, β⟩
    have h0 : populationWeakLoss b a μ η = 0 := by
      have hle := ENNReal.ofReal_eq_zero.mp (h η)
      exact le_antisymm hle (populationWeakLoss_nonneg b a μ η)
    have hk0 : Fin K := ⟨0, hK⟩
    exact (populationWeakLoss_eq_zero_iff_integral b a hK μ η).mp h0 hk0
  · rw [populationWeakLoss_eq_zero_of_weakSolution hsol η, ENNReal.ofReal_zero]

/-- Global minimax optimality of sinusoidal weak solutions in `ℝ≥0∞`: any weak solution `μ₀`
achieves `worstCasePopulationWeakLoss b a K μ₀ = 0` and therefore minimizes
`worstCasePopulationWeakLoss b a K` over all measures. -/
theorem isMinOn_worstCasePopulationWeakLoss_of_weakSolution
    {b : (Fin n → ℝ) → Fin n → ℝ} {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {μ₀ : Measure (Fin n → ℝ)}
    (hsol : IsSteadyFPEWeakMeasureSolution b a (sinPlaneWaveFamily n) μ₀)
    (K : ℕ) :
    IsMinOn (worstCasePopulationWeakLoss b a K) Set.univ μ₀ := by
  intro μ _
  change worstCasePopulationWeakLoss b a K μ₀ ≤ worstCasePopulationWeakLoss b a K μ
  have h0 : worstCasePopulationWeakLoss b a K μ₀ = 0 := by
    rw [worstCasePopulationWeakLoss_apply, ENNReal.iSup_eq_zero]
    intro η
    rw [populationWeakLoss_eq_zero_of_weakSolution hsol η, ENNReal.ofReal_zero]
  rw [h0]
  exact zero_le

/-- Real-valued minimax optimality over any nonempty adversary parameter set `S` on which the
competing measure's population loss is bounded above. -/
theorem sSup_populationWeakLoss_le_of_weakSolution
    {b : (Fin n → ℝ) → Fin n → ℝ} {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {μ₀ : Measure (Fin n → ℝ)}
    (hsol : IsSteadyFPEWeakMeasureSolution b a (sinPlaneWaveFamily n) μ₀)
    {K : ℕ} {S : Set (Fin K → PlaneWaveParam n)} (hS : S.Nonempty)
    {μ : Measure (Fin n → ℝ)} (hbdd : BddAbove (populationWeakLoss b a μ '' S)) :
    sSup (populationWeakLoss b a μ₀ '' S) ≤ sSup (populationWeakLoss b a μ '' S) := by
  have himg0 : populationWeakLoss b a μ₀ '' S = {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨fun ⟨η, _, hη⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [← hη, populationWeakLoss_eq_zero_of_weakSolution hsol η]
    · obtain ⟨η₀, hη₀⟩ := hS
      exact ⟨η₀, hη₀, hy ▸ populationWeakLoss_eq_zero_of_weakSolution hsol η₀⟩
  rw [himg0, csSup_singleton]
  obtain ⟨η₀, hη₀⟩ := hS
  exact le_trans (populationWeakLoss_nonneg b a μ η₀)
    (le_csSup hbdd ⟨η₀, hη₀, rfl⟩)

/-- Negative benchmark sanity check: for pure diffusion `b = 0, a = 1` on `ℝ¹`, the singular
Dirac mass `Measure.dirac 0` is not a weak solution and has unconstrained worst-case population
adversarial loss equal to `⊤` (`+∞`) for `K = 1`. -/
theorem worstCasePopulationWeakLoss_dirac_eq_top :
    worstCasePopulationWeakLoss (fun _ _ ↦ (0 : ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (Measure.dirac 0) = ⊤ := by
  rw [worstCasePopulationWeakLoss_apply, eq_top_iff]
  by_contra hnot
  push Not at hnot
  set S_sup : ℝ≥0∞ := ⨆ η : Fin 1 → PlaneWaveParam 1,
    ENNReal.ofReal (populationWeakLoss (fun _ _ ↦ (0 : ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Measure.dirac 0) η)
  set M : ℝ := S_sup.toReal
  let wval : ℝ := 2 * (max M 1) + 2
  let η : Fin 1 → PlaneWaveParam 1 := fun _ ↦ ⟨fun _ ↦ wval, Real.pi / 2⟩
  have hpop : populationWeakLoss (fun _ _ ↦ (0 : ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Measure.dirac 0) η = wval ^ 4 / 4 := by
    rw [populationWeakLoss_apply]
    simp only [Nat.cast_one, div_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, integral_dirac]
    have hval : fpeWeakOp (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (η 0).testFn 0 = wval ^ 2 / 2 := by
      have ha1 : (fun _ : Fin 1 → ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
          fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by ext; simp
      rw [ha1, PlaneWaveParam.testFn_def, fpeWeakOp_sinPlaneWave_scalarDiff]
      simp [η, dotProduct, Real.sin_pi_div_two]
      ring
    rw [hval]
    ring
  have hw_ge : 4 ≤ wval := by
    have : 1 ≤ max M 1 := le_max_right M 1
    dsimp only [wval]; linarith
  have hw_gt_M : M < wval ^ 4 / 4 := by
    have hM_le : M ≤ max M 1 := le_max_left M 1
    have h1 : 2 * max M 1 < wval := by dsimp only [wval]; linarith
    have h2 : 16 ≤ wval ^ 2 := by nlinarith
    have h4 : 4 * wval ≤ wval ^ 4 := by
      have hw3 : 16 * wval ≤ wval ^ 3 := by nlinarith
      nlinarith
    linarith
  have hle_sup : ENNReal.ofReal (wval ^ 4 / 4) ≤ S_sup := by
    rw [← hpop]
    exact le_iSup (fun η' : Fin 1 → PlaneWaveParam 1 ↦
      ENNReal.ofReal (populationWeakLoss (fun _ _ ↦ (0 : ℝ))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Measure.dirac 0) η')) η
  have hle_M : wval ^ 4 / 4 ≤ M := by
    have htr := ENNReal.toReal_mono hnot.ne hle_sup
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  linarith

end AdversarialLoss

/-! ### Neural Pushforward Realizations and Monte Carlo Sampling -/

section MonteCarloAndNeuralPushforward

variable {d n : ℕ}

/-- Smoothness (`C^k`) of a neural pushforward map `F_ϑ : ℝᵈ → ℝⁿ` built from `NeuralNetwork.ANN`
with any `C^k` scalar activation `σ_act : ℝ → ℝ` (covering `Real.tanh`, SiLU, etc.). -/
theorem contDiff_ann_pushforward_of_act (Φ : ANN) {k : WithTop ℕ∞} {σ_act : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ_act) (hin : Φ.inDim = d) (hout : Φ.outDim = n) :
    ContDiff ℝ k (Φ.realizeAt σ_act hin hout) :=
  Φ.contDiff_realizeAt hσ hin hout

/-- Measurability of a neural pushforward map `F_ϑ : ℝᵈ → ℝⁿ` with any continuous activation
`σ_act : ℝ → ℝ`. -/
theorem measurable_ann_pushforward_of_act (Φ : ANN) {σ_act : ℝ → ℝ}
    (hσ : Continuous σ_act) (hin : Φ.inDim = d) (hout : Φ.outDim = n) :
    Measurable (Φ.realizeAt σ_act hin hout) :=
  (Φ.continuous_realizeAt hσ hin hout).measurable

/-- Pushforward of any base probability measure `μ_base` on `ℝᵈ` through a continuous-activation
neural network `Φ : ANN` is automatically a probability measure on `ℝⁿ`. -/
theorem isProbabilityMeasure_map_ann_pushforward_of_act (μ_base : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ_base] (Φ : ANN) {σ_act : ℝ → ℝ} (hσ : Continuous σ_act)
    (hin : Φ.inDim = d) (hout : Φ.outDim = n) :
    IsProbabilityMeasure (μ_base.map (Φ.realizeAt σ_act hin hout)) :=
  isProbabilityMeasure_pushforward μ_base (measurable_ann_pushforward_of_act Φ hσ hin hout)

/-- Smoothness (`C^k`) of a `tanh`-activated neural pushforward map `F_ϑ : ℝᵈ → ℝⁿ`. -/
theorem contDiff_ann_pushforward (Φ : ANN) {k : WithTop ℕ∞}
    (hin : Φ.inDim = d) (hout : Φ.outDim = n) :
    ContDiff ℝ k (Φ.realizeAt Real.tanh hin hout) :=
  contDiff_ann_pushforward_of_act Φ contDiff_tanh hin hout

/-- Measurability of a `tanh`-activated neural pushforward map `F_ϑ : ℝᵈ → ℝⁿ`. -/
theorem measurable_ann_pushforward (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = n) :
    Measurable (Φ.realizeAt Real.tanh hin hout) :=
  ((contDiff_ann_pushforward Φ (k := ⊤) hin hout).continuous).measurable

/-- Pushforward of any base probability measure `μ_base` on `ℝᵈ` through a `tanh`-activated neural
network `Φ : ANN` is automatically a probability measure on `ℝⁿ`. -/
theorem isProbabilityMeasure_map_ann_pushforward (μ_base : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ_base] (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = n) :
    IsProbabilityMeasure (μ_base.map (Φ.realizeAt Real.tanh hin hout)) :=
  isProbabilityMeasure_pushforward μ_base (measurable_ann_pushforward Φ hin hout)

/-- Monte Carlo pushforward estimator for `∫ f d(μ_base.map F)` from `M` random base draws
`R : Fin M → Ω → (Fin d → ℝ)`: `(1/M) ∑_{m=1}^M f(F(R_m(ω)))`. -/
noncomputable def mcPushforwardEstimator {Ω : Type*} {M : ℕ}
    (F : (Fin d → ℝ) → (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (R : Fin M → Ω → Fin d → ℝ) (ω : Ω) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, f (F (R m ω))

lemma mcPushforwardEstimator_def {Ω : Type*} {M : ℕ}
    (F : (Fin d → ℝ) → (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (R : Fin M → Ω → Fin d → ℝ) :
    mcPushforwardEstimator F f R = fun ω ↦ (1 / (M : ℝ)) * ∑ m : Fin M, f (F (R m ω)) := rfl

@[simp, grind =]
lemma mcPushforwardEstimator_apply {Ω : Type*} {M : ℕ}
    (F : (Fin d → ℝ) → (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (R : Fin M → Ω → Fin d → ℝ) (ω : Ω) :
    mcPushforwardEstimator F f R ω = (1 / (M : ℝ)) * ∑ m : Fin M, f (F (R m ω)) := rfl

/-- Exact unbiasedness of the pushforward Monte Carlo estimator: if `M > 0`, each draw `R_m` has
distribution `μ_base`, and `f` is integrable against `μ_base.map F`, then
`𝔼[mcPushforwardEstimator F f R] = ∫ x, f x ∂(μ_base.map F)`. -/
theorem integral_mcPushforwardEstimator_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ_base : Measure (Fin d → ℝ)}
    {M : ℕ} (hM : 0 < M)
    {F : (Fin d → ℝ) → (Fin n → ℝ)} (hF : Measurable F)
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (μ_base.map F))
    {R : Fin M → Ω → Fin d → ℝ}
    (hR_meas : ∀ m, Measurable (R m))
    (hR_law : ∀ m, P.map (R m) = μ_base) :
    ∫ ω, mcPushforwardEstimator F f R ω ∂P = ∫ x, f x ∂(μ_base.map F) := by
  have hcomp_law : ∀ m : Fin M, P.map (fun ω ↦ F (R m ω)) = μ_base.map F := fun m ↦ by
    rw [show (fun ω ↦ F (R m ω)) = F ∘ R m from rfl,
      ← Measure.map_map hF (hR_meas m), hR_law m]
  have hint_m : ∀ m : Fin M, Integrable (fun ω ↦ f (F (R m ω))) P := fun m ↦ by
    have hcomp_meas : Measurable (fun ω ↦ F (R m ω)) := hF.comp (hR_meas m)
    have hf' : Integrable f (P.map (fun ω ↦ F (R m ω))) := by rwa [hcomp_law m]
    exact (integrable_map_measure hf'.aestronglyMeasurable hcomp_meas.aemeasurable).mp hf'
  have heq_m : ∀ m : Fin M, ∫ ω, f (F (R m ω)) ∂P = ∫ x, f x ∂(μ_base.map F) := fun m ↦ by
    have hcomp_meas : Measurable (fun ω ↦ F (R m ω)) := hF.comp (hR_meas m)
    have hf_asm : AEStronglyMeasurable f (P.map (fun ω ↦ F (R m ω))) := by
      rw [hcomp_law m]; exact hf.aestronglyMeasurable
    rw [← hcomp_law m, integral_map hcomp_meas.aemeasurable hf_asm]
  rw [mcPushforwardEstimator_def, integral_const_mul,
    integral_finsetSum _ fun m _ ↦ hint_m m]
  simp_rw [heq_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hMne]

/-- Exact variance scaling `Var(mcPushforwardEstimator F f R) = Var_{μ_base.map F}(f) / M`
for independent identically distributed base draws `R_m ~ μ_base` and square-integrable `f`. -/
theorem variance_mcPushforwardEstimator_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ_base : Measure (Fin d → ℝ)}
    {M : ℕ} (hM : 0 < M)
    {F : (Fin d → ℝ) → (Fin n → ℝ)} (hF : Measurable F)
    {f : (Fin n → ℝ) → ℝ} (hf_mem : MemLp f 2 (μ_base.map F))
    {R : Fin M → Ω → Fin d → ℝ}
    (hR_meas : ∀ m, Measurable (R m))
    (hR_law : ∀ m, P.map (R m) = μ_base)
    (hR_indep : iIndepFun R P) :
    variance (mcPushforwardEstimator F f R) P = variance f (μ_base.map F) / (M : ℝ) := by
  have hcomp_law : ∀ m : Fin M, P.map (fun ω ↦ F (R m ω)) = μ_base.map F := fun m ↦ by
    rw [show (fun ω ↦ F (R m ω)) = F ∘ R m from rfl,
      ← Measure.map_map hF (hR_meas m), hR_law m]
  have hmem_m : ∀ m : Fin M, MemLp (fun ω ↦ f (F (R m ω))) 2 P := fun m ↦ by
    have hcomp_meas : Measurable (fun ω ↦ F (R m ω)) := hF.comp (hR_meas m)
    have hf' : MemLp f 2 (P.map (fun ω ↦ F (R m ω))) := by rwa [hcomp_law m]
    exact (memLp_map_measure_iff hf'.aestronglyMeasurable hcomp_meas.aemeasurable).mp hf'
  have hindep_comp : iIndepFun (fun m ω ↦ f (F (R m ω))) P := by
    have hf_aem : AEMeasurable f (μ_base.map F) := hf_mem.aestronglyMeasurable.aemeasurable
    have hcomp_aem : ∀ m : Fin M, AEMeasurable (f ∘ F) (P.map (R m)) := fun m ↦ by
      rw [hR_law m]
      exact hf_aem.comp_measurable hF
    exact hR_indep.comp₀ (fun _ ↦ f ∘ F) (fun m ↦ (hR_meas m).aemeasurable) hcomp_aem
  have hvar_m : ∀ m : Fin M, variance (fun ω ↦ f (F (R m ω))) P = variance f (μ_base.map F) := by
    intro m
    have hcomp_meas : Measurable (fun ω ↦ F (R m ω)) := hF.comp (hR_meas m)
    have hfa : AEMeasurable f (P.map (fun ω ↦ F (R m ω))) := by
      rw [hcomp_law m]; exact hf_mem.aestronglyMeasurable.aemeasurable
    rw [← hcomp_law m]
    exact (variance_map hfa hcomp_meas.aemeasurable).symm
  have hrew : mcPushforwardEstimator F f R =
      fun ω ↦ (1 / (M : ℝ)) * (∑ m : Fin M, (fun m ω ↦ f (F (R m ω))) m) ω := by
    ext ω; simp [mcPushforwardEstimator_apply]
  rw [hrew, variance_const_mul,
    IndepFun.variance_sum (fun m _ ↦ hmem_m m) (fun _ _ _ _ hij ↦ hindep_comp.indepFun hij)]
  simp_rw [hvar_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hMne]

/-- For random base draws `R m ω`, the batch empirical weak mean `empiricalWeakMean` coincides
pointwise in `ω` with `mcPushforwardEstimator F (fpeWeakOp b a η.testFn) R ω`. -/
lemma empiricalWeakMean_eq_mcPushforwardEstimator {Ω : Type*} {M : ℕ}
    (b : (Fin n → ℝ) → Fin n → ℝ) (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F : (Fin d → ℝ) → (Fin n → ℝ)) (R : Fin M → Ω → Fin d → ℝ)
    (η : PlaneWaveParam n) (ω : Ω) :
    empiricalWeakMean b a F (fun m ↦ R m ω) η =
      mcPushforwardEstimator F (fpeWeakOp b a η.testFn) R ω := rfl

/-- Unbiasedness of the batch empirical weak residual `empiricalWeakMean` over random base draws
`R m ~ μ_base`: its expectation equals the weak residual `∫ x, ℒ f(x) ∂(μ_base.map F)`. -/
theorem integral_empiricalWeakMean_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ_base : Measure (Fin d → ℝ)} {M : ℕ} (hM : 0 < M)
    (b : (Fin n → ℝ) → Fin n → ℝ) (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {F : (Fin d → ℝ) → (Fin n → ℝ)} (hF : Measurable F)
    (η : PlaneWaveParam n)
    (hf : Integrable (fpeWeakOp b a η.testFn) (μ_base.map F))
    {R : Fin M → Ω → Fin d → ℝ}
    (hR_meas : ∀ m, Measurable (R m)) (hR_law : ∀ m, P.map (R m) = μ_base) :
    ∫ ω, empiricalWeakMean b a F (fun m ↦ R m ω) η ∂P =
      ∫ x, fpeWeakOp b a η.testFn x ∂(μ_base.map F) :=
  integral_mcPushforwardEstimator_eq hM hF hf hR_meas hR_law

end MonteCarloAndNeuralPushforward

/-! ### Diffeomorphic Density Change of Variables -/

section DensityChangeOfVariables

variable {n : ℕ}

/-- Exact pushforward density formula via change of variables for a diffeomorphism
`F : (Fin n → ℝ) ≃ (Fin n → ℝ)`:
`ρ(x) = ρ̃(F⁻¹(x)) |det D F(F⁻¹(x))|⁻¹`. -/
noncomputable def pushforwardDensityChangeOfVars (ρ_base : (Fin n → ℝ) → ℝ)
    (F : (Fin n → ℝ) ≃ (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ρ_base (F.symm x) * |(fderiv ℝ F (F.symm x)).det|⁻¹

lemma pushforwardDensityChangeOfVars_def (ρ_base : (Fin n → ℝ) → ℝ)
    (F : (Fin n → ℝ) ≃ (Fin n → ℝ)) :
    pushforwardDensityChangeOfVars ρ_base F =
      fun x ↦ ρ_base (F.symm x) * |(fderiv ℝ F (F.symm x)).det|⁻¹ := rfl

@[simp, grind =]
lemma pushforwardDensityChangeOfVars_apply (ρ_base : (Fin n → ℝ) → ℝ)
    (F : (Fin n → ℝ) ≃ (Fin n → ℝ)) (x : Fin n → ℝ) :
    pushforwardDensityChangeOfVars ρ_base F x =
      ρ_base (F.symm x) * |(fderiv ℝ F (F.symm x)).det|⁻¹ := rfl

/-- If `F : (Fin n → ℝ) ≃ (Fin n → ℝ)` is an everywhere differentiable equivalence with
continuous inverse and everywhere invertible derivative `det (fderiv ℝ F r) ≠ 0`, then pushing
forward a density `ρ_base` under `F` yields the measure with density
`pushforwardDensityChangeOfVars ρ_base F`. -/
theorem map_withDensity_eq_withDensity_pushforwardDensityChangeOfVars
    {ρ_base : (Fin n → ℝ) → ℝ} (hρ_nn : ∀ r, 0 ≤ ρ_base r)
    (F : (Fin n → ℝ) ≃ (Fin n → ℝ)) (hF_inv_cont : Continuous F.symm)
    (hF_diff : Differentiable ℝ F) (hF_det : ∀ r, (fderiv ℝ F r).det ≠ 0) :
    (volume.withDensity (fun r ↦ ENNReal.ofReal (ρ_base r))).map F =
      volume.withDensity (fun x ↦ ENNReal.ofReal (pushforwardDensityChangeOfVars ρ_base F x)) := by
  have hF_meas : Measurable F := hF_diff.continuous.measurable
  let L : (Fin n → ℝ) → ((Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) := fun r ↦
    let e := LinearMap.equivOfDetNeZero (fderiv ℝ F r).toLinearMap (hF_det r)
    { e with
      continuous_toFun := (fderiv ℝ F r).continuous
      continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  have hL_coe : ∀ r, (L r : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ F r := fun _ ↦ rfl
  have hF_inv_diff : ∀ x : Fin n → ℝ,
      HasFDerivAt F.symm ((L (F.symm x)).symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x := fun x ↦ by
    have hfd : HasFDerivAt F (L (F.symm x) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (F.symm x) := by
      rw [hL_coe]; exact (hF_diff (F.symm x)).hasFDerivAt
    exact HasFDerivAt.of_local_left_inverse (g := F.symm) (f := F) hF_inv_cont.continuousAt hfd
      (Filter.Eventually.of_forall fun y ↦ F.apply_symm_apply y)
  have hdet_inv : ∀ x : Fin n → ℝ,
      ((L (F.symm x)).symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det =
        ((fderiv ℝ F (F.symm x)).det)⁻¹ := fun x ↦ by
    have hmul : ((L (F.symm x)).symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det *
        (fderiv ℝ F (F.symm x)).det = 1 := by
      rw [← hL_coe (F.symm x), ContinuousLinearMap.det, ContinuousLinearMap.det,
        ← LinearMap.det_comp]
      have hcomp : ((L (F.symm x)).symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).toLinearMap.comp
          (L (F.symm x) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).toLinearMap = LinearMap.id := by
        ext v; simp
      rw [hcomp, LinearMap.det_id]
    exact eq_inv_of_mul_eq_one_left hmul
  ext s hs
  rw [Measure.map_apply hF_meas hs, withDensity_apply _ (hF_meas hs), withDensity_apply _ hs]
  have himg : F ⁻¹' s = F.symm '' s := by
    ext r; exact ⟨fun hr ↦ ⟨F r, hr, F.symm_apply_apply r⟩, fun ⟨x, hx, hxr⟩ ↦ hxr ▸ by simpa⟩
  rw [himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x _ ↦ (hF_inv_diff x).hasFDerivWithinAt) F.symm.injective.injOn]
  refine setLIntegral_congr_fun hs (fun x _ ↦ ?_)
  rw [hdet_inv x, abs_inv, pushforwardDensityChangeOfVars_apply,
    ENNReal.ofReal_mul (hρ_nn _), ENNReal.ofReal_inv_of_pos (abs_pos.mpr (hF_det _)), mul_comm]

/-- Measure-level counterexample on `Fin 1 → ℝ` showing that evaluating the Jacobian determinant
at `x` rather than `F⁻¹(x)` fails to match the true pushforward measure for nonlinear smooth
diffeomorphisms: taking `F(r) = sinh(r)` and the standard Gaussian probability density
`ρ_base(r) = (2π)^{-1/2} exp(-r² / 2)`, `(volume.withDensity ρ_base).map F` differs from
`volume.withDensity (fun x ↦ ρ_base(F⁻¹(x)) |det D F(x)|⁻¹)`. -/
theorem uncorrectedDensityFormula_measure_counterexample :
    ∃ (ρ_base : (Fin 1 → ℝ) → ℝ) (F : (Fin 1 → ℝ) ≃ (Fin 1 → ℝ)),
      IsProbabilityDensity ρ_base ∧
      ContDiff ℝ ⊤ F ∧
      ContDiff ℝ ⊤ F.symm ∧
      (∀ r, (fderiv ℝ F r).det ≠ 0) ∧
      (volume.withDensity (fun r ↦ ENNReal.ofReal (ρ_base r))).map F ≠
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (ρ_base (F.symm x) * |(fderiv ℝ F x).det|⁻¹)) := by
  let e1 : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let F : (Fin 1 → ℝ) ≃ (Fin 1 → ℝ) :=
    e1.toEquiv.trans (Real.sinhEquiv.trans e1.toEquiv.symm)
  let ρ_base : (Fin 1 → ℝ) → ℝ := fun r ↦
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r 0) ^ 2 / 2)
  have hF_apply : ∀ r : Fin 1 → ℝ, F r = fun _ ↦ Real.sinh (r 0) := fun r ↦ by
    ext i; rw [Subsingleton.elim i 0]; rfl
  have hF_symm_apply : ∀ x : Fin 1 → ℝ, F.symm x = fun _ ↦ Real.arsinh (x 0) := fun x ↦ by
    ext i; rw [Subsingleton.elim i 0]; rfl
  have hF_smooth : ContDiff ℝ ⊤ F := by
    rw [show (F : (Fin 1 → ℝ) → Fin 1 → ℝ) = fun r _ ↦ Real.sinh (r 0) from funext hF_apply]
    exact contDiff_pi.mpr fun _ ↦ Real.contDiff_sinh.comp (contDiff_apply ℝ _ 0)
  have hF_symm_smooth : ContDiff ℝ ⊤ F.symm := by
    rw [show (F.symm : (Fin 1 → ℝ) → Fin 1 → ℝ) = fun x _ ↦ Real.arsinh (x 0) from
      funext hF_symm_apply]
    have harsinh : ContDiff ℝ ⊤ Real.arsinh :=
      Real.sinhHomeomorph.contDiff_symm_deriv (fun u ↦ (Real.cosh_pos u).ne')
        Real.hasDerivAt_sinh Real.contDiff_sinh
    exact contDiff_pi.mpr fun _ ↦ harsinh.comp (contDiff_apply ℝ _ 0)
  have hF_fderiv : ∀ r : Fin 1 → ℝ,
      fderiv ℝ F r = (Real.cosh (r 0)) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) := fun r ↦ by
    have hfd : HasFDerivAt F ((Real.cosh (r 0)) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) r := by
      rw [show (F : (Fin 1 → ℝ) → Fin 1 → ℝ) =
          (e1.symm : ℝ → Fin 1 → ℝ) ∘ Real.sinh ∘ (e1 : (Fin 1 → ℝ) → ℝ) from rfl]
      have hcomp := e1.symm.hasFDerivAt.comp r
        ((Real.hasDerivAt_sinh (e1 r)).hasFDerivAt.comp r e1.hasFDerivAt)
      refine hcomp.congr_fderiv ?_
      ext v i
      rw [Subsingleton.elim i 0]
      simp [e1, mul_comm]
    exact hfd.fderiv
  have hdet_eq : ∀ r : Fin 1 → ℝ, (fderiv ℝ F r).det = Real.cosh (r 0) := fun r ↦ by
    rw [hF_fderiv r, ContinuousLinearMap.det]
    change LinearMap.det (Real.cosh (r 0) • LinearMap.id) = Real.cosh (r 0)
    rw [LinearMap.det_smul, LinearMap.det_id]
    simp
  have hF_det : ∀ r : Fin 1 → ℝ, (fderiv ℝ F r).det ≠ 0 := fun r ↦ by
    rw [hdet_eq r]; exact (Real.cosh_pos (r 0)).ne'
  have hρ_pdf : IsProbabilityDensity ρ_base := by
    refine ⟨fun r ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le, ?_⟩
    let em : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving em volume volume := volume_preserving_funUnique (Fin 1) ℝ
    let g : ℝ → ℝ := fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
    have hrew : ∀ r : Fin 1 → ℝ, ρ_base r = g (em r) := fun r ↦ by
      simp only [ρ_base, g, em, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
      congr 2; ring
    simp_rw [hrew]
    rw [hmp.integral_comp' g]
    dsimp only [g]
    rw [integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hpi, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  refine ⟨ρ_base, F, hρ_pdf, hF_smooth, hF_symm_smooth, hF_det, ?_⟩
  rw [map_withDensity_eq_withDensity_pushforwardDensityChangeOfVars hρ_pdf.1 F
    hF_symm_smooth.continuous (hF_smooth.differentiable (by simp)) hF_det]
  intro heq
  let g_true : (Fin 1 → ℝ) → ℝ := pushforwardDensityChangeOfVars ρ_base F
  let g_bad : (Fin 1 → ℝ) → ℝ := fun x ↦ ρ_base (F.symm x) * |(fderiv ℝ F x).det|⁻¹
  have hg_true_eq : g_true = fun x ↦ ρ_base (F.symm x) * (Real.cosh (Real.arsinh (x 0)))⁻¹ := by
    ext x
    dsimp only [g_true]
    rw [pushforwardDensityChangeOfVars_apply, hdet_eq (F.symm x), hF_symm_apply,
      abs_of_pos (Real.cosh_pos _)]
  have hg_bad_eq : g_bad = fun x ↦ ρ_base (F.symm x) * (Real.cosh (x 0))⁻¹ := by
    ext x
    dsimp only [g_bad]
    rw [hdet_eq x, abs_of_pos (Real.cosh_pos _)]
  have hρ_symm_cont : Continuous (fun x : Fin 1 → ℝ ↦ ρ_base (F.symm x)) := by
    have hρ_cont : Continuous ρ_base := by
      dsimp only [ρ_base]; fun_prop
    exact hρ_cont.comp hF_symm_smooth.continuous
  have hcont_true : Continuous (fun x ↦ ENNReal.ofReal (g_true x)) := by
    rw [hg_true_eq]
    refine ENNReal.continuous_ofReal.comp (hρ_symm_cont.mul ?_)
    have h1 : Continuous (fun x : Fin 1 → ℝ ↦ Real.arsinh (x 0)) := by
      have hf : (fun x : Fin 1 → ℝ ↦ Real.arsinh (x 0)) = fun x ↦ F.symm x 0 :=
        funext fun x ↦ by rw [hF_symm_apply]
      rw [hf]
      exact (continuous_apply 0).comp hF_symm_smooth.continuous
    exact (Real.continuous_cosh.comp h1).inv₀ fun x ↦ (Real.cosh_pos _).ne'
  have hcont_bad : Continuous (fun x ↦ ENNReal.ofReal (g_bad x)) := by
    rw [hg_bad_eq]
    refine ENNReal.continuous_ofReal.comp (hρ_symm_cont.mul ?_)
    exact (Real.continuous_cosh.comp (continuous_apply 0)).inv₀ fun x ↦ (Real.cosh_pos _).ne'
  have hae := (withDensity_eq_iff_of_sigmaFinite
    hcont_true.measurable.aemeasurable hcont_bad.measurable.aemeasurable).mp heq
  have hfun_eq : (fun x ↦ ENNReal.ofReal (g_true x)) = fun x ↦ ENNReal.ofReal (g_bad x) :=
    (hcont_true.ae_eq_iff_eq volume hcont_bad).mp hae
  let x₁ : Fin 1 → ℝ := F (fun _ ↦ 1)
  have hx1_0 : x₁ 0 = Real.sinh 1 := by simp [x₁, hF_apply]
  have hsymm_x1 : F.symm x₁ = fun _ ↦ 1 := F.symm_apply_apply _
  have hval_eq := congrFun hfun_eq x₁
  have hgt_pos : 0 ≤ g_true x₁ := by
    rw [hg_true_eq]; exact mul_nonneg (hρ_pdf.1 _) (inv_nonneg.mpr (Real.cosh_pos _).le)
  have hgb_pos : 0 ≤ g_bad x₁ := by
    rw [hg_bad_eq]; exact mul_nonneg (hρ_pdf.1 _) (inv_nonneg.mpr (Real.cosh_pos _).le)
  have hreal_eq : g_true x₁ = g_bad x₁ := by
    have := congrArg ENNReal.toReal hval_eq
    rwa [ENNReal.toReal_ofReal hgt_pos, ENNReal.toReal_ofReal hgb_pos] at this
  rw [hg_true_eq, hg_bad_eq] at hreal_eq
  dsimp only at hreal_eq
  have hρ_pos : 0 < ρ_base (F.symm x₁) := by
    dsimp only [ρ_base]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hinv_eq : (Real.cosh (Real.arsinh (x₁ 0)))⁻¹ = (Real.cosh (x₁ 0))⁻¹ :=
    mul_left_cancel₀ hρ_pos.ne' hreal_eq
  rw [hx1_0, Real.arsinh_sinh] at hinv_eq
  have hcosh_eq : Real.cosh 1 = Real.cosh (Real.sinh 1) := inv_injective hinv_eq
  -- Strict inequality `1 < sinh 1`, hence `cosh 1 < cosh (sinh 1)`:
  have hsinh_gt_one : 1 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have hexp : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hinv : Real.exp (-1) ≤ 2 / 5 := by
      rw [Real.exp_neg]
      have : (5 / 2 : ℝ)⁻¹ = 2 / 5 := by norm_num
      rw [← this]
      exact inv_anti₀ (by norm_num) hexp
    linarith
  have hcosh_lt : Real.cosh 1 < Real.cosh (Real.sinh 1) := by
    rw [Real.cosh_lt_cosh, abs_of_pos zero_lt_one, abs_of_pos (lt_trans zero_lt_one hsinh_gt_one)]
    exact hsinh_gt_one
  exact hcosh_lt.ne hcosh_eq

end DensityChangeOfVariables

end Papers.arxiv_2509_14575
