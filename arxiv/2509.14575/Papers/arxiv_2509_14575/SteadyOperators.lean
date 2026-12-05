module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrew Qing He, Wei Cai, "Learning Neural Pushforward Samplers for Distributions from
Fokker-Planck Equations by Weak Adversarial Training", arXiv:2509.14575,
https://arxiv.org/abs/2509.14575. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.HypoellipticDiffusion.FokkerPlanckAdjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Map

/-!
# Steady-State Fokker–Planck Operators, Weak Formulation, and Plane-Wave Test Functions

This module formalizes the steady-state Fokker–Planck PDE operator, its weak and expectation
formulations, pushforward-measure probability conservation and expectation transport, and the
closed-form action of the weak operator on general and sinusoidal plane-wave test functions
from Section 2.1 of He and Cai (`arXiv:2509.14575`).

## Main declarations

- `Papers.arxiv_2509_14575.fpeStrongOp`: strong steady-state Fokker–Planck operator
  `ℒ† ρ(x) = -(1/2) ∑_{i,j} ∂_{x_i} ∂_{x_j}(a_{ij}(x) ρ(x)) + ∑_i ∂_{x_i}(b_i(x) ρ(x))`.
- `Papers.arxiv_2509_14575.fpeWeakOp`: weak/adjoint operator acting on test functions
  `ℒ f(x) = -(1/2) ∑_{i,j} a_{ij}(x) ∂_{x_i} ∂_{x_j} f(x) - ∑_i b_i(x) ∂_{x_i} f(x)`
  (equals `-ProbabilityTheory.multivariateDiffusionGenerator b a f x`).
- `Papers.arxiv_2509_14575.IsProbabilityDensity`,
  `Papers.arxiv_2509_14575.IsSteadyFPEStrongSolution`,
  `Papers.arxiv_2509_14575.IsSteadyFPEWeakMeasureSolution`: probability-density normalization,
  classical differentiable PDE solution, and integrability-guarded measure-valued weak solution
  predicates.
- `Papers.arxiv_2509_14575.coordPartial_comm_of_contDiff`,
  `Papers.arxiv_2509_14575.integral_mul_fpeWeakOp_eq_integral_fpeStrongOp_mul`: mixed-partial
  symmetry and exact double integration-by-parts duality between `ℒ† ρ` and `ℒ f` on `Fin n → ℝ`.
- `Papers.arxiv_2509_14575.integrable_of_isProbabilityDensity`,
  `Papers.arxiv_2509_14575.isProbabilityMeasure_withDensity_of_isProbabilityDensity`,
  `Papers.arxiv_2509_14575.isSteadyFPEWeakMeasureSolution_withDensity_of_strong`: every classical
  probability-density solution with integrable flux terms induces a weak measure solution.
- `Papers.arxiv_2509_14575.isProbabilityMeasure_pushforward`,
  `Papers.arxiv_2509_14575.integral_pushforward_eq`,
  `Papers.arxiv_2509_14575.isSteadyFPEWeakMeasureSolution_pushforward_iff`: probability
  conservation, expectation transport, and pushforward weak-solution characterization under a
  measurable map `F : (Fin d → ℝ) → (Fin n → ℝ)`.
- `Papers.arxiv_2509_14575.planeWave`, `Papers.arxiv_2509_14575.sinPlaneWave`,
  `Papers.arxiv_2509_14575.coordPartial_planeWave`,
  `Papers.arxiv_2509_14575.coordPartial_coordPartial_planeWave`,
  `Papers.arxiv_2509_14575.contDiff_planeWave`,
  `Papers.arxiv_2509_14575.fpeWeakOp_planeWave`,
  `Papers.arxiv_2509_14575.fpeWeakOp_sinPlaneWave`,
  `Papers.arxiv_2509_14575.fpeWeakOp_sinPlaneWave_scalarDiff`: closed-form evaluation of `ℒ f` on
  general `C²` and sinusoidal plane-wave test functions and `O(n)` isotropic specialization.

## Source correspondence

From `main.tex` (Section 2.1):
- Eq. (1): `fpeStrongOp`, `IsSteadyFPEStrongSolution`.
- Eq. (2): `IsProbabilityDensity`,
  `integrable_of_isProbabilityDensity`, `isProbabilityMeasure_withDensity_of_isProbabilityDensity`.
- Eqs. (3)–(4): `fpeWeakOp`,
  `fpeWeakOp_eq_neg_multivariateDiffusionGenerator`, `IsSteadyFPEWeakMeasureSolution`,
  `coordPartial_comm_of_contDiff`, `integral_mul_fpeWeakOp_eq_integral_fpeStrongOp_mul`,
  `isSteadyFPEWeakMeasureSolution_withDensity_of_strong`.
- Section 2.1.2 (pushforward parametrization): `isProbabilityMeasure_pushforward`,
  `integral_pushforward_eq`, `isSteadyFPEWeakMeasureSolution_pushforward_iff`.
- Eqs. (5)–(6): `planeWave`, `sinPlaneWave`,
  `coordPartial_planeWave`, `coordPartial_coordPartial_planeWave`, `contDiff_planeWave`,
  `fpeWeakOp_planeWave`, `fpeWeakOp_sinPlaneWave`, `fpeWeakOp_sinPlaneWave_scalarDiff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_14575

open ProbabilityTheory MeasureTheory Matrix
open scoped ContDiff

/-! ### Strong and Weak Steady-State Fokker–Planck Operators -/

section SteadyOperators

variable {n : ℕ}

/-- Strong steady-state Fokker–Planck operator acting on a density `ρ : (Fin n → ℝ) → ℝ`:
`ℒ† ρ(x) = -(1/2) ∑_{i,j} ∂_{x_i} ∂_{x_j}(a_{ij}(x) ρ(x)) + ∑_i ∂_{x_i}(b_i(x) ρ(x))`. -/
noncomputable def fpeStrongOp (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ρ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      coordPartial i (coordPartial j (fun y ↦ a y i j * ρ y)) x +
    ∑ i : Fin n, coordPartial i (fun y ↦ b y i * ρ y) x

lemma fpeStrongOp_def (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ρ : (Fin n → ℝ) → ℝ) :
    fpeStrongOp b a ρ = fun x ↦
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          coordPartial i (coordPartial j (fun y ↦ a y i j * ρ y)) x +
        ∑ i : Fin n, coordPartial i (fun y ↦ b y i * ρ y) x := rfl

@[simp, grind =]
lemma fpeStrongOp_apply (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ρ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    fpeStrongOp b a ρ x =
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          coordPartial i (coordPartial j (fun y ↦ a y i j * ρ y)) x +
        ∑ i : Fin n, coordPartial i (fun y ↦ b y i * ρ y) x := rfl

/-- Weak/adjoint steady-state Fokker–Planck operator acting on a test function
`f : (Fin n → ℝ) → ℝ`:
`ℒ f(x) = -(1/2) ∑_{i,j} a_{ij}(x) ∂_{x_i} ∂_{x_j} f(x) - ∑_i b_i(x) ∂_{x_i} f(x)`.
Note that in this sign convention `ℒ f` is the negative of the Markov generator. -/
noncomputable def fpeWeakOp (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, a x i j * coordPartial i (coordPartial j f) x -
    ∑ i : Fin n, b x i * coordPartial i f x

lemma fpeWeakOp_def (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) :
    fpeWeakOp b a f = fun x ↦
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, a x i j * coordPartial i (coordPartial j f) x -
        ∑ i : Fin n, b x i * coordPartial i f x := rfl

@[simp, grind =]
lemma fpeWeakOp_apply (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    fpeWeakOp b a f x =
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, a x i j * coordPartial i (coordPartial j f) x -
        ∑ i : Fin n, b x i * coordPartial i f x := rfl

/-- The weak Fokker–Planck operator `fpeWeakOp` equals the negative of
`ProbabilityTheory.multivariateDiffusionGenerator`. -/
theorem fpeWeakOp_eq_neg_multivariateDiffusionGenerator (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    fpeWeakOp b a f x = -multivariateDiffusionGenerator b a f x := by
  rw [fpeWeakOp_apply, multivariateDiffusionGenerator_apply]
  ring

/-- `fpeWeakOp` annihilates every constant test function. -/
lemma fpeWeakOp_const (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    fpeWeakOp b a (fun _ ↦ c) x = 0 := by
  rw [fpeWeakOp_eq_neg_multivariateDiffusionGenerator, multivariateDiffusionGenerator_const,
    Pi.zero_apply, neg_zero]

/-- Scalar scaling of `fpeWeakOp` in the test function argument. -/
lemma fpeWeakOp_const_mul (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    fpeWeakOp b a (fun y ↦ c * f y) x = c * fpeWeakOp b a f x := by
  rw [fpeWeakOp_eq_neg_multivariateDiffusionGenerator,
    fpeWeakOp_eq_neg_multivariateDiffusionGenerator, multivariateDiffusionGenerator_const_mul]
  ring

/-- Additivity of `fpeWeakOp` on `C²` test functions. -/
theorem fpeWeakOp_add (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) {f g : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Fin n → ℝ) :
    fpeWeakOp b a (f + g) x = fpeWeakOp b a f x + fpeWeakOp b a g x := by
  rw [fpeWeakOp_eq_neg_multivariateDiffusionGenerator,
    fpeWeakOp_eq_neg_multivariateDiffusionGenerator,
    fpeWeakOp_eq_neg_multivariateDiffusionGenerator,
    multivariateDiffusionGenerator_add b a hf hg x]
  ring

/-- Predicate stating that `ρ : (Fin n → ℝ) → ℝ` is a classical probability density on `ℝⁿ`:
nonnegative everywhere and integrating to `1` against Lebesgue measure. -/
def IsProbabilityDensity (ρ : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1

@[simp, grind =]
lemma isProbabilityDensity_iff (ρ : (Fin n → ℝ) → ℝ) :
    IsProbabilityDensity ρ ↔ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x = 1 := Iff.rfl

/-- Every `IsProbabilityDensity` function is automatically integrable against Lebesgue measure. -/
theorem integrable_of_isProbabilityDensity {ρ : (Fin n → ℝ) → ℝ}
    (hρ : IsProbabilityDensity ρ) : Integrable ρ volume :=
  integrable_of_integral_eq_one hρ.2

/-- Predicate stating that `ρ` is a classical differentiable solution of the steady-state
Fokker–Planck PDE `ℒ† ρ = 0` on `ℝⁿ`: all differentiated drift and diffusion fluxes are
differentiable on `ℝⁿ` and `fpeStrongOp b a ρ x = 0` everywhere. -/
def IsSteadyFPEStrongSolution (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ρ : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ i, Differentiable ℝ (fun x ↦ b x i * ρ x)) ∧
    (∀ i j, Differentiable ℝ (fun x ↦ a x i j * ρ x)) ∧
    (∀ i j, Differentiable ℝ (coordPartial j (fun y ↦ a y i j * ρ y))) ∧
    ∀ x, fpeStrongOp b a ρ x = 0

@[simp, grind =]
lemma isSteadyFPEStrongSolution_iff (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ρ : (Fin n → ℝ) → ℝ) :
    IsSteadyFPEStrongSolution b a ρ ↔
      (∀ i, Differentiable ℝ (fun x ↦ b x i * ρ x)) ∧
        (∀ i j, Differentiable ℝ (fun x ↦ a x i j * ρ x)) ∧
        (∀ i j, Differentiable ℝ (coordPartial j (fun y ↦ a y i j * ρ y))) ∧
        ∀ x, fpeStrongOp b a ρ x = 0 := Iff.rfl

/-- Measure-valued weak formulation of the steady-state Fokker–Planck equation against a family
`ℱ` of test functions: `μ` is a probability measure under which `fpeWeakOp b a f` is integrable
and has vanishing integral `∫ ℒ f dμ = 0` for all `f ∈ ℱ`. -/
def IsSteadyFPEWeakMeasureSolution (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ℱ : Set ((Fin n → ℝ) → ℝ)) (μ : Measure (Fin n → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ f ∈ ℱ, Integrable (fpeWeakOp b a f) μ ∧ ∫ x, fpeWeakOp b a f x ∂μ = 0

@[simp, grind =]
lemma isSteadyFPEWeakMeasureSolution_iff (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ℱ : Set ((Fin n → ℝ) → ℝ)) (μ : Measure (Fin n → ℝ)) :
    IsSteadyFPEWeakMeasureSolution b a ℱ μ ↔
      IsProbabilityMeasure μ ∧
        ∀ f ∈ ℱ, Integrable (fpeWeakOp b a f) μ ∧ ∫ x, fpeWeakOp b a f x ∂μ = 0 := Iff.rfl

/-- Antitonicity of `IsSteadyFPEWeakMeasureSolution` when restricting the test-function family. -/
theorem IsSteadyFPEWeakMeasureSolution.mono {b : (Fin n → ℝ) → Fin n → ℝ}
    {a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {ℱ₁ ℱ₂ : Set ((Fin n → ℝ) → ℝ)} {μ : Measure (Fin n → ℝ)}
    (h : IsSteadyFPEWeakMeasureSolution b a ℱ₂ μ) (hsub : ℱ₁ ⊆ ℱ₂) :
    IsSteadyFPEWeakMeasureSolution b a ℱ₁ μ :=
  ⟨h.1, fun f hf ↦ h.2 f (hsub hf)⟩

/-- Mixed coordinate partial derivatives commute for any `C²` function on `Fin n → ℝ`. -/
theorem coordPartial_comm_of_contDiff {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin n) (x : Fin n → ℝ) :
    coordPartial i (coordPartial j f) x = coordPartial j (coordPartial i f) x := by
  have h1 : ∀ k : Fin n, coordPartial k f =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)) (fderiv ℝ f y) := fun k ↦
    funext fun y ↦ by
      rw [coordPartial_apply, (hf.differentiable two_ne_zero y).lineDeriv_eq_fderiv]; rfl
  have h2 : ∀ k l : Fin n, coordPartial k (coordPartial l f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := fun k l ↦ by
    rw [h1 l, coordPartial_apply]
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)).hasFDerivAt.comp x
      hd.hasFDerivAt
    have hfun : (fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)) (fderiv ℝ f y)) =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1)) ∘ fderiv ℝ f := rfl
    rw [hfun, hcomp.differentiableAt.lineDeriv_eq_fderiv, hcomp.fderiv]
    rfl
  rw [h2 i j, h2 j i]
  exact ContDiffAt.isSymmSndFDerivAt (hf.contDiffAt (x := x)) (by simp)
    (Pi.single i 1) (Pi.single j 1)

/-- Double integration-by-parts duality between the strong steady-state Fokker–Planck operator
`fpeStrongOp b a ρ` and the weak operator `fpeWeakOp b a f` on `Fin n → ℝ` with respect to
Lebesgue measure. -/
theorem integral_mul_fpeWeakOp_eq_integral_fpeStrongOp_mul
    (b : (Fin n → ℝ) → Fin n → ℝ) (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {ρ f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hdiff_b : ∀ i, Differentiable ℝ (fun x ↦ b x i * ρ x))
    (hdiff_a : ∀ i j, Differentiable ℝ (fun x ↦ a x i j * ρ x))
    (hdiff_da : ∀ i j, Differentiable ℝ (coordPartial j (fun y ↦ a y i j * ρ y)))
    (hint_bf : ∀ i, Integrable (fun x ↦ (b x i * ρ x) * f x) volume)
    (hint_dbf : ∀ i, Integrable (fun x ↦ coordPartial i (fun y ↦ b y i * ρ y) x * f x) volume)
    (hint_bdf : ∀ i, Integrable (fun x ↦ (b x i * ρ x) * coordPartial i f x) volume)
    (hint_af : ∀ i j, Integrable (fun x ↦ (a x i j * ρ x) * coordPartial i f x) volume)
    (hint_daf : ∀ i j, Integrable
      (fun x ↦ coordPartial j (fun y ↦ a y i j * ρ y) x * f x) volume)
    (hint_ddaf : ∀ i j, Integrable
      (fun x ↦ coordPartial i (coordPartial j (fun y ↦ a y i j * ρ y)) x * f x) volume)
    (hint_dadf : ∀ i j, Integrable
      (fun x ↦ coordPartial j (fun y ↦ a y i j * ρ y) x * coordPartial i f x) volume)
    (hint_addf : ∀ i j, Integrable
      (fun x ↦ (a x i j * ρ x) * coordPartial j (coordPartial i f) x) volume) :
    ∫ x, ρ x * fpeWeakOp b a f x = ∫ x, fpeStrongOp b a ρ x * f x := by
  have hcomm := coordPartial_comm_of_contDiff hf
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hd_cp : ∀ i : Fin n, Differentiable ℝ (coordPartial i f) := fun i ↦ by
    have hdf2 : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    have hcp : coordPartial i f =
        fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) (fderiv ℝ f x) :=
      funext fun x ↦ by rw [coordPartial_apply, (hdf x).lineDeriv_eq_fderiv]; rfl
    rw [hcp]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiable.comp hdf2
  have hdrift : ∀ i : Fin n,
      ∫ x, -(ρ x * (b x i * coordPartial i f x)) =
        ∫ x, coordPartial i (fun y ↦ b y i * ρ y) x * f x := fun i ↦ by
    have hibp := integral_coordPartial_mul_eq_neg i (hdiff_b i) hdf
      (hint_bf i) (hint_dbf i) (hint_bdf i)
    rw [hibp, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  have hdiff_step : ∀ i j : Fin n,
      ∫ x, ρ x * (a x i j * coordPartial i (coordPartial j f) x) =
        ∫ x, coordPartial i (coordPartial j (fun y ↦ a y i j * ρ y)) x * f x := fun i j ↦ by
    have hibp1 := integral_coordPartial_mul_eq_neg i (hdiff_da i j) hdf
      (hint_daf i j) (hint_ddaf i j) (hint_dadf i j)
    have hibp2 := integral_coordPartial_mul_eq_neg j (hdiff_a i j) (hd_cp i)
      (hint_af i j) (hint_dadf i j) (hint_addf i j)
    rw [hibp1, hibp2, neg_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hcomm i j x]
    ring
  have hint_lhs_a : ∀ i j : Fin n,
      Integrable (fun x ↦ ρ x * (a x i j * coordPartial i (coordPartial j f) x)) volume := by
    intro i j
    refine (hint_addf i j).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hcomm i j x]
    ring
  have hint_lhs_b : ∀ i : Fin n,
      Integrable (fun x ↦ -(ρ x * (b x i * coordPartial i f x))) volume := by
    intro i
    refine (hint_bdf i).neg.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.neg_apply]
    ring
  have hrew_lhs : (fun x ↦ ρ x * fpeWeakOp b a f x) =
      fun x ↦ -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          ρ x * (a x i j * coordPartial i (coordPartial j f) x) +
        ∑ i : Fin n, -(ρ x * (b x i * coordPartial i f x)) := funext fun x ↦ by
    rw [fpeWeakOp_apply]
    simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  have hrew_rhs : (fun x ↦ fpeStrongOp b a ρ x * f x) =
      fun x ↦ -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          coordPartial i (coordPartial j (fun y ↦ a y i j * ρ y)) x * f x +
        ∑ i : Fin n, coordPartial i (fun y ↦ b y i * ρ y) x * f x := funext fun x ↦ by
    rw [fpeStrongOp_apply]
    simp_rw [add_mul, mul_assoc, Finset.sum_mul]
  have hint_l1 : Integrable
      (fun x ↦ -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        ρ x * (a x i j * coordPartial i (coordPartial j f) x)) volume :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_lhs_a i j).const_mul _
  have hint_l2 : Integrable
      (fun x ↦ ∑ i : Fin n, -(ρ x * (b x i * coordPartial i f x))) volume :=
    integrable_finsetSum _ fun i _ ↦ hint_lhs_b i
  have hint_r1 : Integrable
      (fun x ↦ -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        coordPartial i (coordPartial j (fun y ↦ a y i j * ρ y)) x * f x) volume :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_ddaf i j).const_mul _
  have hint_r2 : Integrable
      (fun x ↦ ∑ i : Fin n, coordPartial i (fun y ↦ b y i * ρ y) x * f x) volume :=
    integrable_finsetSum _ fun i _ ↦ hint_dbf i
  rw [hrew_lhs, hrew_rhs, integral_add hint_l1 hint_l2, integral_add hint_r1 hint_r2,
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_lhs_a i j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ddaf i j,
    integral_finsetSum _ fun i _ ↦ hint_lhs_b i,
    integral_finsetSum _ fun i _ ↦ hint_dbf i]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_lhs_a i j,
      integral_finsetSum _ fun j _ ↦ hint_ddaf i j]
    exact Finset.sum_congr rfl fun j _ ↦ hdiff_step i j
  · exact Finset.sum_congr rfl fun i _ ↦ hdrift i

/-- Any `IsProbabilityDensity` induces a probability measure
`volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))`. -/
theorem isProbabilityMeasure_withDensity_of_isProbabilityDensity {ρ : (Fin n → ℝ) → ℝ}
    (hρ_pdf : IsProbabilityDensity ρ) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_isProbabilityDensity hρ_pdf)
      (ae_of_all _ hρ_pdf.1), hρ_pdf.2, ENNReal.ofReal_one]

/-- Every classical steady-state probability-density solution `ρ` satisfying `ℒ† ρ = 0` and the
integration-by-parts integrability conditions on a `C²` test-function family `ℱ` induces a
measure-valued weak solution `dμ = ρ dx`. -/
theorem isSteadyFPEWeakMeasureSolution_withDensity_of_strong
    (b : (Fin n → ℝ) → Fin n → ℝ) (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {ρ : (Fin n → ℝ) → ℝ} {ℱ : Set ((Fin n → ℝ) → ℝ)}
    (hρ_meas : Measurable ρ) (hρ_pdf : IsProbabilityDensity ρ)
    (hρ_sol : IsSteadyFPEStrongSolution b a ρ)
    (hℱ : ∀ f ∈ ℱ, ContDiff ℝ 2 f ∧
      (∀ i, Integrable (fun x ↦ (b x i * ρ x) * f x) volume) ∧
      (∀ i, Integrable (fun x ↦ coordPartial i (fun y ↦ b y i * ρ y) x * f x) volume) ∧
      (∀ i, Integrable (fun x ↦ (b x i * ρ x) * coordPartial i f x) volume) ∧
      (∀ i j, Integrable (fun x ↦ (a x i j * ρ x) * coordPartial i f x) volume) ∧
      (∀ i j, Integrable (fun x ↦ coordPartial j (fun y ↦ a y i j * ρ y) x * f x) volume) ∧
      (∀ i j, Integrable
        (fun x ↦ coordPartial i (coordPartial j (fun y ↦ a y i j * ρ y)) x * f x) volume) ∧
      (∀ i j, Integrable
        (fun x ↦ coordPartial j (fun y ↦ a y i j * ρ y) x * coordPartial i f x) volume) ∧
      (∀ i j, Integrable
        (fun x ↦ (a x i j * ρ x) * coordPartial j (coordPartial i f) x) volume)) :
    IsSteadyFPEWeakMeasureSolution b a ℱ
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  refine ⟨isProbabilityMeasure_withDensity_of_isProbabilityDensity hρ_pdf, ?_⟩
  intro f hf
  obtain ⟨hf2, hbf, hdbf, hbdf, haf, hdaf, hddaf, hdadf, haddf⟩ := hℱ f hf
  obtain ⟨hdiff_b, hdiff_a, hdiff_da, hρ_pde⟩ := hρ_sol
  have hcomm := coordPartial_comm_of_contDiff hf2
  have hint_lhs_a : ∀ i j : Fin n,
      Integrable (fun x ↦ ρ x * (a x i j * coordPartial i (coordPartial j f) x)) volume := by
    intro i j
    refine (haddf i j).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hcomm i j x]
    ring
  have hint_lhs_b : ∀ i : Fin n,
      Integrable (fun x ↦ -(ρ x * (b x i * coordPartial i f x))) volume := by
    intro i
    refine (hbdf i).neg.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.neg_apply]
    ring
  have hint_prod : Integrable (fun x ↦ ρ x * fpeWeakOp b a f x) volume := by
    have hrew : (fun x ↦ ρ x * fpeWeakOp b a f x) =
        fun x ↦ -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
            ρ x * (a x i j * coordPartial i (coordPartial j f) x) +
          ∑ i : Fin n, -(ρ x * (b x i * coordPartial i f x)) := funext fun x ↦ by
      rw [fpeWeakOp_apply]
      simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [hrew]
    exact ((integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_lhs_a i j).const_mul _).add
      (integrable_finsetSum _ fun i _ ↦ hint_lhs_b i)
  have hmeas_ρ : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) := Measurable.ennreal_ofReal hρ_meas
  have hlt_top : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have heq : (fun x ↦ (ENNReal.ofReal (ρ x)).toReal • fpeWeakOp b a f x) =
      fun x ↦ ρ x * fpeWeakOp b a f x := funext fun x ↦ by
    rw [ENNReal.toReal_ofReal (hρ_pdf.1 x), smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [integrable_withDensity_iff hmeas_ρ hlt_top]
    refine hint_prod.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρ_pdf.1 x), mul_comm]
  · rw [integral_withDensity_eq_integral_toReal_smul hmeas_ρ hlt_top, heq,
      integral_mul_fpeWeakOp_eq_integral_fpeStrongOp_mul b a hf2 hdiff_b hdiff_a hdiff_da
        hbf hdbf hbdf haf hdaf hddaf hdadf haddf]
    have hzero : (fun x ↦ fpeStrongOp b a ρ x * f x) = fun _ ↦ 0 := funext fun x ↦ by
      rw [hρ_pde x, zero_mul]
    rw [hzero, integral_zero]

end SteadyOperators

/-! ### Pushforward Probability Conservation and Expectation Transport -/

section PushforwardMeasure

variable {d n : ℕ}

/-- The pushforward of any base probability measure `μ_base` on `ℝᵈ` along any measurable map
`F : (Fin d → ℝ) → (Fin n → ℝ)` is automatically a probability measure on `ℝⁿ`, enforcing
probability conservation without an explicit normalization constraint. -/
theorem isProbabilityMeasure_pushforward (μ_base : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ_base] {F : (Fin d → ℝ) → (Fin n → ℝ)} (hF : Measurable F) :
    IsProbabilityMeasure (μ_base.map F) :=
  (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance

/-- Expectation transport along a pushforward sampler: integrating `g` against `μ_base.map F`
equals integrating `g ∘ F` against `μ_base`. -/
theorem integral_pushforward_eq (μ_base : Measure (Fin d → ℝ))
    {F : (Fin d → ℝ) → (Fin n → ℝ)} (hF : Measurable F)
    {g : (Fin n → ℝ) → ℝ} (hg : AEStronglyMeasurable g (μ_base.map F)) :
    ∫ x, g x ∂(μ_base.map F) = ∫ r, g (F r) ∂μ_base :=
  integral_map hF.aemeasurable hg

/-- Characterization of when a pushforward distribution `μ_base.map F` is a weak steady-state
Fokker–Planck solution: it holds iff `fpeWeakOp b a f ∘ F` is `μ_base`-integrable with vanishing
integral for all `f ∈ ℱ`. -/
theorem isSteadyFPEWeakMeasureSolution_pushforward_iff
    (b : (Fin n → ℝ) → Fin n → ℝ) (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ℱ : Set ((Fin n → ℝ) → ℝ)) (μ_base : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ_base]
    {F : (Fin d → ℝ) → (Fin n → ℝ)} (hF : Measurable F)
    (hℱ_meas : ∀ f ∈ ℱ, AEStronglyMeasurable (fpeWeakOp b a f) (μ_base.map F)) :
    IsSteadyFPEWeakMeasureSolution b a ℱ (μ_base.map F) ↔
      ∀ f ∈ ℱ, Integrable (fun r ↦ fpeWeakOp b a f (F r)) μ_base ∧
        ∫ r, fpeWeakOp b a f (F r) ∂μ_base = 0 := by
  rw [isSteadyFPEWeakMeasureSolution_iff]
  have hprob : IsProbabilityMeasure (μ_base.map F) :=
    isProbabilityMeasure_pushforward μ_base hF
  refine ⟨fun h f hf ↦ ?_, fun h ↦ ⟨hprob, fun f hf ↦ ?_⟩⟩
  · obtain ⟨hint, hzero⟩ := h.2 f hf
    refine ⟨(integrable_map_measure (hℱ_meas f hf) hF.aemeasurable).mp hint, ?_⟩
    rw [← integral_pushforward_eq μ_base hF (hℱ_meas f hf)]
    exact hzero
  · obtain ⟨hint, hzero⟩ := h f hf
    refine ⟨(integrable_map_measure (hℱ_meas f hf) hF.aemeasurable).mpr hint, ?_⟩
    rw [integral_pushforward_eq μ_base hF (hℱ_meas f hf)]
    exact hzero

end PushforwardMeasure

/-! ### Plane-Wave Test Functions and Explicit Operator Action -/

section PlaneWaveTestFunctions

variable {n : ℕ}

/-- General plane-wave test function `f(x; w, β) = φ(w · x + β)` on `Fin n → ℝ` with activation
`φ : ℝ → ℝ`, wavevector `w : Fin n → ℝ`, and phase bias `β : ℝ`. -/
def planeWave (φ : ℝ → ℝ) (w : Fin n → ℝ) (β : ℝ) (x : Fin n → ℝ) : ℝ :=
  φ (dotProduct w x + β)

lemma planeWave_def (φ : ℝ → ℝ) (w : Fin n → ℝ) (β : ℝ) :
    planeWave φ w β = fun x ↦ φ (dotProduct w x + β) := rfl

@[simp, grind =]
lemma planeWave_apply (φ : ℝ → ℝ) (w : Fin n → ℝ) (β : ℝ) (x : Fin n → ℝ) :
    planeWave φ w β x = φ (dotProduct w x + β) := rfl

/-- Sinusoidal plane-wave test function `f(x; w, β) = sin(w · x + β)`. -/
noncomputable def sinPlaneWave (w : Fin n → ℝ) (β : ℝ) (x : Fin n → ℝ) : ℝ :=
  planeWave Real.sin w β x

lemma sinPlaneWave_def (w : Fin n → ℝ) (β : ℝ) :
    sinPlaneWave w β = fun x ↦ Real.sin (dotProduct w x + β) := rfl

@[simp, grind =]
lemma sinPlaneWave_apply (w : Fin n → ℝ) (β : ℝ) (x : Fin n → ℝ) :
    sinPlaneWave w β x = Real.sin (dotProduct w x + β) := rfl

private lemma hasDerivAt_dotProduct_update (w x : Fin n → ℝ) (β : ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ dotProduct w (Function.update x i s) + β) (w i) t := by
  have hrew : (fun s : ℝ ↦ dotProduct w (Function.update x i s) + β) =
      fun s ↦ w i * s + ((∑ j ∈ Finset.univ.erase i, w j * x j) + β) := funext fun s ↦ by
    simp only [dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    have hsum : ∑ j ∈ Finset.univ.erase i, w j * Function.update x i s j =
        ∑ j ∈ Finset.univ.erase i, w j * x j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum]; ring
  rw [hrew]
  exact ((hasDerivAt_id t).const_mul (w i)).add_const
    ((∑ j ∈ Finset.univ.erase i, w j * x j) + β) |>.congr_deriv (by ring)

/-- First coordinate partial derivative of a plane-wave test function:
`∂_{x_i} [φ(w · x + β)] = w_i φ'(w · x + β)`. -/
theorem coordPartial_planeWave {φ : ℝ → ℝ} (w : Fin n → ℝ) (β : ℝ) (i : Fin n) (x : Fin n → ℝ)
    (hφ : DifferentiableAt ℝ φ (dotProduct w x + β)) :
    coordPartial i (planeWave φ w β) x = w i * deriv φ (dotProduct w x + β) := by
  rw [coordPartial_eq_deriv_update]
  have hphase : HasDerivAt (fun s : ℝ ↦ dotProduct w (Function.update x i s) + β) (w i) (x i) :=
    hasDerivAt_dotProduct_update w x β i (x i)
  have hval : dotProduct w (Function.update x i (x i)) + β = dotProduct w x + β := by
    simp
  have hφ' : HasDerivAt φ (deriv φ (dotProduct w x + β))
      (dotProduct w (Function.update x i (x i)) + β) :=
    hval.symm ▸ hφ.hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ φ (dotProduct w (Function.update x i s) + β))
      (deriv φ (dotProduct w x + β) * w i) (x i) :=
    HasDerivAt.comp (x i) hφ' hphase
  rw [show (fun t ↦ planeWave φ w β (Function.update x i t)) =
      fun t ↦ φ (dotProduct w (Function.update x i t) + β) from rfl, hcomp.deriv, mul_comm]

/-- Second coordinate partial derivative of a plane-wave test function:
`∂_{x_i} ∂_{x_j} [φ(w · x + β)] = w_i w_j φ''(w · x + β)`. -/
theorem coordPartial_coordPartial_planeWave {φ : ℝ → ℝ} (w : Fin n → ℝ) (β : ℝ)
    (i j : Fin n) (x : Fin n → ℝ)
    (hφ₁ : Differentiable ℝ φ) (hφ₂ : DifferentiableAt ℝ (deriv φ) (dotProduct w x + β)) :
    coordPartial i (coordPartial j (planeWave φ w β)) x =
      w i * w j * deriv (deriv φ) (dotProduct w x + β) := by
  have hfirst : coordPartial j (planeWave φ w β) =
      fun y ↦ w j * planeWave (deriv φ) w β y := funext fun y ↦ by
    rw [coordPartial_planeWave w β j y (hφ₁ _), planeWave_apply]
  rw [hfirst, coordPartial_eq_deriv_update]
  have hupd : (fun t : ℝ ↦ w j * planeWave (deriv φ) w β (Function.update x i t)) =
      fun t ↦ w j * deriv φ (dotProduct w (Function.update x i t) + β) := rfl
  rw [hupd, deriv_const_mul_field]
  have hcp := coordPartial_planeWave (φ := deriv φ) w β i x hφ₂
  rw [coordPartial_eq_deriv_update, planeWave_def] at hcp
  dsimp only at hcp
  rw [hcp]
  ring

/-- Smoothness of a `C^k` plane-wave test function on `Fin n → ℝ`. -/
theorem contDiff_planeWave {φ : ℝ → ℝ} {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ)
    (w : Fin n → ℝ) (β : ℝ) : ContDiff ℝ k (planeWave φ w β) := by
  have haff : ContDiff ℝ k (fun x : Fin n → ℝ ↦ dotProduct w x + β) :=
    (ContDiff.sum fun i _ ↦
      contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)).add contDiff_const
  exact hφ.comp haff

/-- Closed-form evaluation of `fpeWeakOp` on a general `C²` plane-wave test function:
`ℒ[φ(w · x + β)](x) =
  -(∑_i b_i(x) w_i) φ'(w · x + β) - (1/2)(∑_{i,j} a_{ij}(x) w_i w_j) φ''(w · x + β)`. -/
theorem fpeWeakOp_planeWave (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (w : Fin n → ℝ) (β : ℝ) (x : Fin n → ℝ) :
    fpeWeakOp b a (planeWave φ w β) x =
      -(∑ i : Fin n, b x i * w i) * deriv φ (dotProduct w x + β) -
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, a x i j * w i * w j) *
          deriv (deriv φ) (dotProduct w x + β) := by
  have hφ₁ : Differentiable ℝ φ := hφ.differentiable two_ne_zero
  have hφ₂ : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  rw [fpeWeakOp_apply]
  have h1 : ∑ i : Fin n, b x i * coordPartial i (planeWave φ w β) x =
      (∑ i : Fin n, b x i * w i) * deriv φ (dotProduct w x + β) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordPartial_planeWave w β i x (hφ₁ _)]
    ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n,
        a x i j * coordPartial i (coordPartial j (planeWave φ w β)) x =
      (∑ i : Fin n, ∑ j : Fin n, a x i j * w i * w j) *
        deriv (deriv φ) (dotProduct w x + β) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordPartial_coordPartial_planeWave w β i j x hφ₁ (hφ₂ _)]
    ring
  rw [h1, h2]
  ring

/-- Closed-form evaluation of `fpeWeakOp` on a sinusoidal plane-wave test function:
`ℒ[sin(w · x + β)](x) =
  -(∑_i b_i(x) w_i) cos(w · x + β) + (1/2)(∑_{i,j} a_{ij}(x) w_i w_j) sin(w · x + β)`. -/
theorem fpeWeakOp_sinPlaneWave (b : (Fin n → ℝ) → Fin n → ℝ)
    (a : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (β : ℝ) (x : Fin n → ℝ) :
    fpeWeakOp b a (sinPlaneWave w β) x =
      -(∑ i : Fin n, b x i * w i) * Real.cos (dotProduct w x + β) +
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, a x i j * w i * w j) *
          Real.sin (dotProduct w x + β) := by
  have h := fpeWeakOp_planeWave b a (Real.contDiff_sin (n := 2)) w β x
  have hd1 : deriv Real.sin = Real.cos := Real.deriv_sin
  have hd2 : deriv Real.cos = fun t ↦ -Real.sin t :=
    funext fun t ↦ (Real.hasDerivAt_cos t).deriv
  change fpeWeakOp b a (planeWave Real.sin w β) x = _
  rw [h, hd1, hd2]
  ring

/-- Isotropic/scalar-multiple-of-identity simplification of `fpeWeakOp_sinPlaneWave`: when
`a(x) = c(x) • I`, the double quadratic sum reduces to the single sum `c(x) ∑_i w_i^2`. -/
theorem fpeWeakOp_sinPlaneWave_scalarDiff (b : (Fin n → ℝ) → Fin n → ℝ)
    (c : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) (β : ℝ) (x : Fin n → ℝ) :
    fpeWeakOp b (fun y ↦ c y • (1 : Matrix (Fin n) (Fin n) ℝ)) (sinPlaneWave w β) x =
      -(∑ i : Fin n, b x i * w i) * Real.cos (dotProduct w x + β) +
        (1 / 2 : ℝ) * (c x * ∑ i : Fin n, w i ^ 2) * Real.sin (dotProduct w x + β) := by
  rw [fpeWeakOp_sinPlaneWave]
  have hquad : ∑ i : Fin n, ∑ j : Fin n,
        (c x • (1 : Matrix (Fin n) (Fin n) ℝ)) i j * w i * w j =
      c x * ∑ i : Fin n, w i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.one_apply, sq, mul_assoc]
  rw [hquad]

end PlaneWaveTestFunctions

end Papers.arxiv_2509_14575
