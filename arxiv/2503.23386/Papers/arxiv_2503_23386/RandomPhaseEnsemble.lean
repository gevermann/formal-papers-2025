module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, E. P. Yukalova, D. Sornette,
   "Self-Similar Bridge between Regular and Critical Regions", arXiv:2503.23386 (v1),
   https://arxiv.org/abs/2503.23386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2503_23386.MultiModeCondensation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.Ring

/-!
# Gaussian Random-Phase Ensemble for Multi-Mode Log-Periodic Bridges

Formalization under standard Lean axioms of the Gaussian random-phase ensemble theory across
Figures 11–12 in Section 4 of Yukalov, Yukalova, and Sornette, *"Self-Similar Bridge between
Regular and Critical Regions"* (`arXiv:2503.23386v1`).

## Main declarations

- `gaussianPhaseMeasure`, `gaussianPhaseMeasure_def`, `gaussianPhaseMeasure_apply`,
  `instIsProbabilityMeasureGaussianPhaseMeasure`, `iidGaussianPhases`, `iidGaussianPhases_def`,
  `iidGaussianPhases_apply`, `instIsProbabilityMeasureIidGaussianPhases`: centered Gaussian phase
  measure `N(0, σ ^ 2)` on `ℝ` and independent product measure on `Fin N → ℝ`.
- `gaussian_integral_cos_add`, `gaussian_integral_sin_add`, `gaussian_integral_cos_add_sq`,
  `gaussian_variance_cos_add`: first and second moments and variance of phase-shifted harmonics via
  Gaussian characteristic functions.
- `iidGaussianPhases_multiModeProfile_mean`, `iidGaussianPhases_multiModeProfile_variance`:
  exact ensemble mean and variance of `N`-mode truncated profiles under `iidGaussianPhases N σ`.
- `iidGaussianPhases_jensen_exp`, `iidGaussianPhases_multiModeBridge_jensen`,
  `fig11_fig12_noise_comparison`: Jensen exponential amplification and quantitative comparison
  between weak phase noise (`σ = 1 / 10`) and strong phase noise (`σ = 1`).

## Source correspondence

- `self_sim_bridge_Arxiv.tex` (`arXiv:2503.23386v1`, Section 4):
  - Figures 11–12 (`\label{fig:Fig.11}`–`\label{fig:Fig.12}`):
    `gaussianPhaseMeasure`, `iidGaussianPhases`, `gaussian_integral_cos_add`,
    `gaussian_integral_sin_add`, `gaussian_integral_cos_add_sq`, `gaussian_variance_cos_add`,
    `iidGaussianPhases_multiModeProfile_mean`, `iidGaussianPhases_multiModeProfile_variance`,
    `iidGaussianPhases_jensen_exp`, `iidGaussianPhases_multiModeBridge_jensen`,
    `fig11_fig12_noise_comparison`.

## Formalization Notes

None in Figures 11–12.
-/

@[expose] public section

open scoped Topology Real

namespace Papers.arxiv_2503_23386

/-- Centered Gaussian phase measure `N(0, σ ^ 2)` on `ℝ`. -/
noncomputable def gaussianPhaseMeasure (σ : ℝ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- Definitional equality for `gaussianPhaseMeasure`. -/
theorem gaussianPhaseMeasure_def (σ : ℝ) :
    gaussianPhaseMeasure σ = ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ :=
  rfl

/-- Simp lemma unfolding `gaussianPhaseMeasure`. -/
@[simp, grind =]
theorem gaussianPhaseMeasure_apply (σ : ℝ) :
    gaussianPhaseMeasure σ = ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ :=
  rfl

/-- Product probability measure of `N` independent centered Gaussian phases on `Fin N → ℝ`. -/
noncomputable def iidGaussianPhases (N : ℕ) (σ : ℝ) : MeasureTheory.Measure (Fin N → ℝ) :=
  MeasureTheory.Measure.pi (fun _ ↦ gaussianPhaseMeasure σ)

/-- Definitional equality for `iidGaussianPhases`. -/
theorem iidGaussianPhases_def (N : ℕ) (σ : ℝ) :
    iidGaussianPhases N σ = MeasureTheory.Measure.pi (fun _ ↦ gaussianPhaseMeasure σ) :=
  rfl

/-- Simp lemma unfolding `iidGaussianPhases`. -/
@[simp, grind =]
theorem iidGaussianPhases_apply (N : ℕ) (σ : ℝ) :
    iidGaussianPhases N σ = MeasureTheory.Measure.pi (fun _ ↦ gaussianPhaseMeasure σ) :=
  rfl

/-- `gaussianPhaseMeasure σ` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureGaussianPhaseMeasure (σ : ℝ) :
    MeasureTheory.IsProbabilityMeasure (gaussianPhaseMeasure σ) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- `iidGaussianPhases N σ` is a probability measure on `Fin N → ℝ`. -/
instance instIsProbabilityMeasureIidGaussianPhases (N : ℕ) (σ : ℝ) :
    MeasureTheory.IsProbabilityMeasure (iidGaussianPhases N σ) :=
  MeasureTheory.Measure.pi.instIsProbabilityMeasure _

private lemma integrable_cexp_mul_I_gaussian (σ t : ℝ) :
    MeasureTheory.Integrable (fun φ : ℝ ↦ Complex.exp (t * φ * Complex.I))
      (gaussianPhaseMeasure σ) := by
  refine MeasureTheory.Integrable.of_bound (by fun_prop) 1 (MeasureTheory.ae_of_all _ fun φ ↦ ?_)
  have harg : (t : ℂ) * (φ : ℂ) * Complex.I = ((t * φ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_mul]
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_const_mul_cos_gaussian (σ c t : ℝ) :
    MeasureTheory.Integrable (fun φ : ℝ ↦ c * Real.cos (t * φ))
      (gaussianPhaseMeasure σ) := by
  refine MeasureTheory.Integrable.of_bound (by fun_prop) |c|
    (MeasureTheory.ae_of_all _ fun φ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma integrable_const_mul_sin_gaussian (σ c t : ℝ) :
    MeasureTheory.Integrable (fun φ : ℝ ↦ c * Real.sin (t * φ))
      (gaussianPhaseMeasure σ) := by
  refine MeasureTheory.Integrable.of_bound (by fun_prop) |c|
    (MeasureTheory.ae_of_all _ fun φ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma gaussian_integral_cexp_mul (σ t : ℝ) :
    ∫ φ : ℝ, Complex.exp (t * φ * Complex.I) ∂(gaussianPhaseMeasure σ) =
      (Real.exp (-σ ^ 2 * t ^ 2 / 2) : ℂ) := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := v) t
  rw [MeasureTheory.charFun_apply_real] at hcf
  have harg :
      (t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 =
        ((-σ ^ 2 * t ^ 2 / 2 : ℝ) : ℂ) := by
    have hv : (v : ℝ) = σ ^ 2 := rfl
    rw [hv]
    push_cast
    ring
  exact hcf.trans ((congrArg Complex.exp harg).trans (Complex.ofReal_exp _).symm)

private lemma gaussian_integral_cos_mul (σ t : ℝ) :
    ∫ φ : ℝ, Real.cos (t * φ) ∂(gaussianPhaseMeasure σ) = Real.exp (-σ ^ 2 * t ^ 2 / 2) := by
  have hre := integral_re (integrable_cexp_mul_I_gaussian σ t)
  have hfun : (fun φ : ℝ ↦ RCLike.re (Complex.exp ((t : ℂ) * (φ : ℂ) * Complex.I))) =
      fun φ : ℝ ↦ Real.cos (t * φ) := by
    ext φ
    have harg : (t : ℂ) * (φ : ℂ) * Complex.I = ((t * φ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_mul]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [RCLike.re_eq_complex_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  rw [hfun] at hre
  rw [hre, gaussian_integral_cexp_mul]
  rfl

private lemma gaussian_integral_sin_mul (σ t : ℝ) :
    ∫ φ : ℝ, Real.sin (t * φ) ∂(gaussianPhaseMeasure σ) = 0 := by
  have him := integral_im (integrable_cexp_mul_I_gaussian σ t)
  have hfun : (fun φ : ℝ ↦ RCLike.im (Complex.exp ((t : ℂ) * (φ : ℂ) * Complex.I))) =
      fun φ : ℝ ↦ Real.sin (t * φ) := by
    ext φ
    have harg : (t : ℂ) * (φ : ℂ) * Complex.I = ((t * φ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_mul]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [RCLike.im_eq_complex_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_I_im, Complex.ofReal_re, zero_add]
  rw [hfun] at him
  rw [him, gaussian_integral_cexp_mul]
  rfl

/-- Ensemble mean of a phase-shifted cosine `cos (θ + φ)` under `gaussianPhaseMeasure σ`. -/
theorem gaussian_integral_cos_add (σ θ : ℝ) :
    ∫ φ : ℝ, Real.cos (θ + φ) ∂(gaussianPhaseMeasure σ) =
      Real.exp (-σ ^ 2 / 2) * Real.cos θ := by
  have hfun :
      (fun φ : ℝ ↦ Real.cos (θ + φ)) =
        fun φ : ℝ ↦ Real.cos θ * Real.cos (1 * φ) - Real.sin θ * Real.sin (1 * φ) := by
    ext φ
    rw [one_mul, Real.cos_add]
  rw [hfun,
    MeasureTheory.integral_sub (integrable_const_mul_cos_gaussian σ _ 1)
      (integrable_const_mul_sin_gaussian σ _ 1),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    gaussian_integral_cos_mul σ 1, gaussian_integral_sin_mul σ 1]
  ring_nf

/-- Ensemble mean of a phase-shifted sine `sin (θ + φ)` under `gaussianPhaseMeasure σ`. -/
theorem gaussian_integral_sin_add (σ θ : ℝ) :
    ∫ φ : ℝ, Real.sin (θ + φ) ∂(gaussianPhaseMeasure σ) =
      Real.exp (-σ ^ 2 / 2) * Real.sin θ := by
  have hfun :
      (fun φ : ℝ ↦ Real.sin (θ + φ)) =
        fun φ : ℝ ↦ Real.sin θ * Real.cos (1 * φ) + Real.cos θ * Real.sin (1 * φ) := by
    ext φ
    rw [one_mul, Real.sin_add]
  rw [hfun,
    MeasureTheory.integral_add (integrable_const_mul_cos_gaussian σ _ 1)
      (integrable_const_mul_sin_gaussian σ _ 1),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    gaussian_integral_cos_mul σ 1, gaussian_integral_sin_mul σ 1]
  ring_nf

/-- Second moment of a phase-shifted cosine `(cos (θ + φ)) ^ 2` under `gaussianPhaseMeasure σ`. -/
theorem gaussian_integral_cos_add_sq (σ θ : ℝ) :
    ∫ φ : ℝ, (Real.cos (θ + φ)) ^ 2 ∂(gaussianPhaseMeasure σ) =
      (1 + Real.exp (-2 * σ ^ 2) * Real.cos (2 * θ)) / 2 := by
  have hcos2 := integrable_const_mul_cos_gaussian σ (Real.cos (2 * θ)) 2
  have hsin2 := integrable_const_mul_sin_gaussian σ (Real.sin (2 * θ)) 2
  have hfun :
      (fun φ : ℝ ↦ (Real.cos (θ + φ)) ^ 2) =
        fun φ : ℝ ↦
          (1 / 2 : ℝ) +
            (Real.cos (2 * θ) * Real.cos (2 * φ) -
              Real.sin (2 * θ) * Real.sin (2 * φ)) * (1 / 2) := by
    ext φ
    rw [Real.cos_sq (θ + φ)]
    have h2 : 2 * (θ + φ) = 2 * θ + 2 * φ := by ring
    rw [h2, Real.cos_add]
    ring
  have hadd :=
    MeasureTheory.integral_add (MeasureTheory.integrable_const (1 / 2 : ℝ))
      ((hcos2.sub hsin2).mul_const (1 / 2))
  change (∫ φ : ℝ, (1 / 2 : ℝ) +
      (Real.cos (2 * θ) * Real.cos (2 * φ) - Real.sin (2 * θ) * Real.sin (2 * φ)) * (1 / 2)
      ∂(gaussianPhaseMeasure σ)) = _ at hadd
  rw [hfun, hadd, MeasureTheory.integral_mul_const]
  simp only [Pi.sub_apply]
  rw [MeasureTheory.integral_sub hcos2 hsin2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    gaussian_integral_cos_mul σ 2, gaussian_integral_sin_mul σ 2]
  simp only [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
    MeasureTheory.measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  ring_nf

/-- Single-mode variance `Var[φ ↦ cos (θ + φ); gaussianPhaseMeasure σ]`. -/
theorem gaussian_variance_cos_add (σ θ : ℝ) :
    ProbabilityTheory.variance (fun φ : ℝ ↦ Real.cos (θ + φ)) (gaussianPhaseMeasure σ) =
      (1 - Real.exp (-σ ^ 2)) * (1 - Real.exp (-σ ^ 2) * Real.cos (2 * θ)) / 2 := by
  have hmem :
      MeasureTheory.MemLp (fun φ : ℝ ↦ Real.cos (θ + φ)) 2 (gaussianPhaseMeasure σ) :=
    MeasureTheory.MemLp.of_bound (by fun_prop) 1
      (MeasureTheory.ae_of_all _ fun φ ↦ Real.abs_cos_le_one _)
  rw [ProbabilityTheory.variance_eq_sub hmem]
  change (∫ φ : ℝ, (Real.cos (θ + φ)) ^ 2 ∂(gaussianPhaseMeasure σ)) -
      (∫ φ : ℝ, Real.cos (θ + φ) ∂(gaussianPhaseMeasure σ)) ^ 2 = _
  rw [gaussian_integral_cos_add_sq σ θ, gaussian_integral_cos_add σ θ]
  have hexp1 : Real.exp (-σ ^ 2 / 2) ^ 2 = Real.exp (-σ ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hexp2 : Real.exp (-2 * σ ^ 2) = Real.exp (-σ ^ 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [mul_pow, hexp1, hexp2, Real.cos_sq θ]
  ring

private lemma multiModeProfilePartial_pi_eq (N : ℕ) (a b μ ω x : ℝ) (φ : Fin N → ℝ) :
    multiModeProfilePartial N a b μ ω (fun n ↦ if h : n < N then φ ⟨n, h⟩ else 0) x =
      a + ∑ i : Fin N,
        (b / μ ^ (i : ℕ)) * Real.cos ((((i : ℕ) + 1 : ℕ) : ℝ) * ω * Real.log x + φ i) := by
  rw [multiModeProfilePartial_apply, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multiModeTerm_apply]
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

private lemma memLp_cos_mode_gaussian (σ c θ : ℝ) :
    MeasureTheory.MemLp (fun ψ : ℝ ↦ c * Real.cos (θ + ψ)) 2 (gaussianPhaseMeasure σ) := by
  refine MeasureTheory.MemLp.of_bound (by fun_prop) |c| (MeasureTheory.ae_of_all _ fun ψ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Ensemble expectation of the `N`-mode truncated profile `multiModeProfilePartial` under `N`
independent centered Gaussian random phases `iidGaussianPhases N σ`. -/
theorem iidGaussianPhases_multiModeProfile_mean (N : ℕ) (σ a b μ ω x : ℝ) :
    ∫ φ : Fin N → ℝ,
        multiModeProfilePartial N a b μ ω (fun n ↦ if h : n < N then φ ⟨n, h⟩ else 0) x
        ∂(iidGaussianPhases N σ) =
      a + Real.exp (-σ ^ 2 / 2) *
        ∑ n ∈ Finset.range N, (b / μ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * ω * Real.log x) := by
  let X : Fin N → ℝ → ℝ := fun i ψ ↦
    (b / μ ^ (i : ℕ)) * Real.cos ((((i : ℕ) + 1 : ℕ) : ℝ) * ω * Real.log x + ψ)
  have hfun :
      (fun φ : Fin N → ℝ ↦
        multiModeProfilePartial N a b μ ω (fun n ↦ if h : n < N then φ ⟨n, h⟩ else 0) x) =
        fun φ : Fin N → ℝ ↦ a + ∑ i : Fin N, X i (φ i) := by
    ext φ
    exact multiModeProfilePartial_pi_eq N a b μ ω x φ
  have hint_coord :
      ∀ i : Fin N, MeasureTheory.Integrable (fun φ : Fin N → ℝ ↦ X i (φ i))
        (iidGaussianPhases N σ) := fun i ↦
    MeasureTheory.integrable_comp_eval
      ((memLp_cos_mode_gaussian σ (b / μ ^ (i : ℕ)) _).integrable one_le_two)
  have hint_sum :
      MeasureTheory.Integrable (fun φ : Fin N → ℝ ↦ ∑ i : Fin N, X i (φ i))
        (iidGaussianPhases N σ) :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i
  rw [hfun]
  have hadd :
      (∫ φ : Fin N → ℝ, a + ∑ i : Fin N, X i (φ i) ∂(iidGaussianPhases N σ)) =
        (∫ _ : Fin N → ℝ, a ∂(iidGaussianPhases N σ)) +
          ∫ φ : Fin N → ℝ, ∑ i : Fin N, X i (φ i) ∂(iidGaussianPhases N σ) :=
    MeasureTheory.integral_add (MeasureTheory.integrable_const a) hint_sum
  rw [hadd, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  simp only [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
    MeasureTheory.measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  congr 1
  have hterm :
      ∀ i : Fin N,
        (∫ φ : Fin N → ℝ, X i (φ i) ∂(iidGaussianPhases N σ)) =
          Real.exp (-σ ^ 2 / 2) *
            ((b / μ ^ (i : ℕ)) * Real.cos ((((i : ℕ) + 1 : ℕ) : ℝ) * ω * Real.log x)) := by
    intro i
    rw [iidGaussianPhases_apply, MeasureTheory.integral_comp_eval (by fun_prop)]
    dsimp [X]
    have hgc := gaussian_integral_cos_add σ ((((i : ℕ) + 1 : ℕ) : ℝ) * ω * Real.log x)
    rw [gaussianPhaseMeasure_apply] at hgc
    rw [MeasureTheory.integral_const_mul, hgc]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun n ↦
    (b / μ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * ω * Real.log x)) N

/-- Ensemble variance of the `N`-mode truncated profile `multiModeProfilePartial` under `N`
independent centered Gaussian random phases `iidGaussianPhases N σ`. -/
theorem iidGaussianPhases_multiModeProfile_variance (N : ℕ) (σ a b μ ω x : ℝ) :
    ProbabilityTheory.variance
        (fun φ : Fin N → ℝ ↦
          multiModeProfilePartial N a b μ ω (fun n ↦ if h : n < N then φ ⟨n, h⟩ else 0) x)
        (iidGaussianPhases N σ) =
      ∑ n ∈ Finset.range N, (b / μ ^ n) ^ 2 *
        ((1 - Real.exp (-σ ^ 2)) *
          (1 - Real.exp (-σ ^ 2) *
            Real.cos (2 * (((n + 1 : ℕ) : ℝ) * ω * Real.log x))) / 2) := by
  let X : Fin N → ℝ → ℝ := fun i ψ ↦
    (b / μ ^ (i : ℕ)) * Real.cos ((((i : ℕ) + 1 : ℕ) : ℝ) * ω * Real.log x + ψ)
  have hfun :
      (fun φ : Fin N → ℝ ↦
        multiModeProfilePartial N a b μ ω (fun n ↦ if h : n < N then φ ⟨n, h⟩ else 0) x) =
        fun φ : Fin N → ℝ ↦ a + ∑ i : Fin N, X i (φ i) := by
    ext φ
    exact multiModeProfilePartial_pi_eq N a b μ ω x φ
  have hmem :
      ∀ i : Fin N, MeasureTheory.MemLp (X i) 2 (gaussianPhaseMeasure σ) := fun i ↦
    memLp_cos_mode_gaussian σ (b / μ ^ (i : ℕ)) _
  have hae :
      MeasureTheory.AEStronglyMeasurable (fun φ : Fin N → ℝ ↦ ∑ i : Fin N, X i (φ i))
        (iidGaussianPhases N σ) :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_comp_eval ((hmem i).integrable one_le_two)).aestronglyMeasurable
  rw [hfun, ProbabilityTheory.variance_const_add hae]
  have hsum_fn :
      (fun φ : Fin N → ℝ ↦ ∑ i : Fin N, X i (φ i)) =
        ∑ i : Fin N, fun φ : Fin N → ℝ ↦ X i (φ i) := by
    ext φ
    simp
  rw [hsum_fn, iidGaussianPhases_apply, ProbabilityTheory.variance_sum_pi hmem]
  have hvar_term :
      ∀ i : Fin N,
        ProbabilityTheory.variance (X i) (gaussianPhaseMeasure σ) =
          (b / μ ^ (i : ℕ)) ^ 2 *
            ((1 - Real.exp (-σ ^ 2)) *
              (1 - Real.exp (-σ ^ 2) *
                Real.cos (2 * ((((i : ℕ) + 1 : ℕ) : ℝ) * ω * Real.log x))) / 2) := by
    intro i
    dsimp [X]
    have hgv := gaussian_variance_cos_add σ ((((i : ℕ) + 1 : ℕ) : ℝ) * ω * Real.log x)
    rw [gaussianPhaseMeasure_apply] at hgv
    rw [ProbabilityTheory.variance_const_mul, hgv]
  simp_rw [hvar_term]
  exact Fin.sum_univ_eq_sum_range (fun n ↦
    (b / μ ^ n) ^ 2 *
      ((1 - Real.exp (-σ ^ 2)) *
        (1 - Real.exp (-σ ^ 2) *
          Real.cos (2 * (((n + 1 : ℕ) : ℝ) * ω * Real.log x))) / 2)) N

/-- Jensen exponential amplification inequality on `iidGaussianPhases N σ`:
`exp (x ^ α * ∫ φ, Y φ) ≤ ∫ φ, exp (x ^ α * Y φ)`. -/
theorem iidGaussianPhases_jensen_exp (N : ℕ) (σ α x : ℝ) (Y : (Fin N → ℝ) → ℝ)
    (hY : MeasureTheory.Integrable Y (iidGaussianPhases N σ))
    (hexp : MeasureTheory.Integrable (fun φ ↦ Real.exp (x ^ α * Y φ))
      (iidGaussianPhases N σ)) :
    Real.exp (x ^ α * ∫ φ, Y φ ∂(iidGaussianPhases N σ)) ≤
      ∫ φ, Real.exp (x ^ α * Y φ) ∂(iidGaussianPhases N σ) := by
  have hmul :
      x ^ α * ∫ φ, Y φ ∂(iidGaussianPhases N σ) =
        ∫ φ, x ^ α * Y φ ∂(iidGaussianPhases N σ) :=
    (MeasureTheory.integral_const_mul (x ^ α) Y).symm
  rw [hmul]
  exact ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    (MeasureTheory.ae_of_all _ fun _ ↦ Set.mem_univ _) (hY.const_mul (x ^ α)) hexp

/-- Closed-form Jensen lower bound for the expected truncated multi-mode bridge under
`iidGaussianPhases N σ`. -/
theorem iidGaussianPhases_multiModeBridge_jensen (N : ℕ) (σ α a b μ ω x : ℝ) :
    Real.exp (x ^ α * (a + Real.exp (-σ ^ 2 / 2) *
        ∑ n ∈ Finset.range N, (b / μ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * ω * Real.log x))) ≤
      ∫ φ : Fin N → ℝ,
        multiModeBridgePartial N α a b μ ω (fun n ↦ if h : n < N then φ ⟨n, h⟩ else 0) x
        ∂(iidGaussianPhases N σ) := by
  let Y : (Fin N → ℝ) → ℝ := fun φ ↦
    multiModeProfilePartial N a b μ ω (fun n ↦ if h : n < N then φ ⟨n, h⟩ else 0) x
  have hY_cont : Continuous Y := by
    change Continuous (fun φ : Fin N → ℝ ↦
      a + ∑ n ∈ Finset.range N,
        (b / μ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * ω * Real.log x +
          if h : n < N then φ ⟨n, h⟩ else 0))
    refine continuous_const.add (continuous_finsetSum (Finset.range N) fun n hn ↦ ?_)
    have hn' : n < N := Finset.mem_range.mp hn
    have hif :
        (fun φ : Fin N → ℝ ↦
          (b / μ ^ n) * Real.cos (((n + 1 : ℕ) : ℝ) * ω * Real.log x +
            if h : n < N then φ ⟨n, h⟩ else 0)) =
        fun φ ↦ (b / μ ^ n) * Real.cos
          (((n + 1 : ℕ) : ℝ) * ω * Real.log x + φ ⟨n, hn'⟩) := by
      ext φ
      split_ifs
      rfl
    rw [hif]
    exact continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.add (continuous_apply _)))
  have hY_bound :
      ∀ φ : Fin N → ℝ, |Y φ| ≤ |a| + ∑ n ∈ Finset.range N, |b / μ ^ n| := by
    intro φ
    let T := fun n ↦ multiModeTerm b μ ω (fun k ↦ if h : k < N then φ ⟨k, h⟩ else 0) x n
    have h0 : Y φ = a + ∑ n ∈ Finset.range N, T n := rfl
    have h1 : |a + ∑ n ∈ Finset.range N, T n| ≤ |a| + |∑ n ∈ Finset.range N, T n| :=
      abs_add_le _ _
    have h2 : |∑ n ∈ Finset.range N, T n| ≤ ∑ n ∈ Finset.range N, |T n| :=
      Finset.abs_sum_le_sum_abs _ _
    have h3 : ∑ n ∈ Finset.range N, |T n| ≤ ∑ n ∈ Finset.range N, |b / μ ^ n| :=
      Finset.sum_le_sum fun n _ ↦ by
        dsimp [T]
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [h0]
    linarith
  let C : ℝ := |a| + ∑ n ∈ Finset.range N, |b / μ ^ n|
  have hY_int : MeasureTheory.Integrable Y (iidGaussianPhases N σ) :=
    MeasureTheory.Integrable.of_bound hY_cont.aestronglyMeasurable C
      (MeasureTheory.ae_of_all _ hY_bound)
  have hexp_int :
      MeasureTheory.Integrable (fun φ ↦ Real.exp (x ^ α * Y φ)) (iidGaussianPhases N σ) := by
    refine MeasureTheory.Integrable.of_bound (Real.continuous_exp.comp
      (continuous_const.mul hY_cont)).aestronglyMeasurable (Real.exp (|x ^ α| * C))
      (MeasureTheory.ae_of_all _ fun φ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hmul : x ^ α * Y φ ≤ |x ^ α| * |Y φ| := (le_abs_self _).trans_eq (abs_mul _ _)
    exact hmul.trans (mul_le_mul_of_nonneg_left (hY_bound φ) (abs_nonneg _))
  have hjensen := iidGaussianPhases_jensen_exp N σ α x Y hY_int hexp_int
  have hmean := iidGaussianPhases_multiModeProfile_mean N σ a b μ ω x
  change Real.exp (x ^ α * ∫ φ, Y φ ∂(iidGaussianPhases N σ)) ≤
    ∫ φ, Real.exp (x ^ α * Y φ) ∂(iidGaussianPhases N σ) at hjensen
  rwa [hmean] at hjensen

/-- Noise-strength comparison between weak phase noise (`σ₁ = 1 / 10`) and strong phase noise
(`σ₂ = 1`):
1. Stronger coherent damping of the ensemble mean at `σ = 1` than `σ = 1 / 10`:
   `exp (-1 ^ 2 / 2) < exp (-(1 / 10) ^ 2 / 2)`;
2. Strictly larger single-mode variance at `σ = 1` than `σ = 1 / 10` for every phase angle `θ`;
3. Strictly larger `N`-mode ensemble variance at `σ = 1` than `σ = 1 / 10` whenever `1 ≤ N`
   and `b ≠ 0`;
4. Jensen exponential amplification `exp (x ^ α * ∫ φ, Y φ) ≤ ∫ φ, exp (x ^ α * Y φ)`. -/
theorem fig11_fig12_noise_comparison (N : ℕ) (σ α a b μ ω x θ : ℝ)
    (Y : (Fin N → ℝ) → ℝ)
    (hY : MeasureTheory.Integrable Y (iidGaussianPhases N σ))
    (hexp : MeasureTheory.Integrable (fun φ ↦ Real.exp (x ^ α * Y φ))
      (iidGaussianPhases N σ)) :
    Real.exp (-(1 : ℝ) ^ 2 / 2) < Real.exp (-(1 / 10 : ℝ) ^ 2 / 2) ∧
      ProbabilityTheory.variance (fun φ : ℝ ↦ Real.cos (θ + φ))
        (gaussianPhaseMeasure (1 / 10)) <
        ProbabilityTheory.variance (fun φ : ℝ ↦ Real.cos (θ + φ))
          (gaussianPhaseMeasure 1) ∧
      (1 ≤ N → b ≠ 0 →
        ProbabilityTheory.variance
            (fun φ : Fin N → ℝ ↦
              multiModeProfilePartial N a b μ ω (fun n ↦ if h : n < N then φ ⟨n, h⟩ else 0) x)
            (iidGaussianPhases N (1 / 10)) <
          ProbabilityTheory.variance
            (fun φ : Fin N → ℝ ↦
              multiModeProfilePartial N a b μ ω (fun n ↦ if h : n < N then φ ⟨n, h⟩ else 0) x)
            (iidGaussianPhases N 1)) ∧
      Real.exp (x ^ α * ∫ φ, Y φ ∂(iidGaussianPhases N σ)) ≤
        ∫ φ, Real.exp (x ^ α * Y φ) ∂(iidGaussianPhases N σ) := by
  have hdamp : Real.exp (-(1 : ℝ) ^ 2 / 2) < Real.exp (-(1 / 10 : ℝ) ^ 2 / 2) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hvar_mode :
      ∀ ψ : ℝ,
        ProbabilityTheory.variance (fun φ : ℝ ↦ Real.cos (ψ + φ))
          (gaussianPhaseMeasure (1 / 10)) <
          ProbabilityTheory.variance (fun φ : ℝ ↦ Real.cos (ψ + φ))
            (gaussianPhaseMeasure 1) := by
    intro ψ
    rw [gaussian_variance_cos_add, gaussian_variance_cos_add]
    let e₁ : ℝ := Real.exp (-(1 / 10 : ℝ) ^ 2)
    let e₂ : ℝ := Real.exp (-(1 : ℝ) ^ 2)
    let c : ℝ := Real.cos (2 * ψ)
    have he₂_lt_e₁ : e₂ < e₁ := Real.exp_lt_exp.mpr (by norm_num)
    have he₁_lt : e₁ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have he₂_lt : e₂ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have he₁_ge : (99 / 100 : ℝ) ≤ e₁ := by
      have h := Real.add_one_le_exp (-(1 / 10 : ℝ) ^ 2)
      change (99 / 100 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ) ^ 2)
      linarith
    have he₂_gt : (1 / 3 : ℝ) < e₂ := by
      have harg : -(1 : ℝ) ^ 2 = -1 := by ring
      change (1 / 3 : ℝ) < Real.exp (-(1 : ℝ) ^ 2)
      rw [harg, Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hfactor_pos : 0 < 1 + c * (1 - e₁ - e₂) := by
      have hneg : 1 - e₁ - e₂ ≤ 0 := by linarith
      have hmul : 1 - e₁ - e₂ ≤ c * (1 - e₁ - e₂) := by
        simpa only [one_mul] using mul_le_mul_of_nonpos_right (Real.cos_le_one (2 * ψ)) hneg
      linarith
    have hdiff_pos : 0 < (1 - e₂) * (1 - e₂ * c) - (1 - e₁) * (1 - e₁ * c) := by
      have hid :
          (1 - e₂) * (1 - e₂ * c) - (1 - e₁) * (1 - e₁ * c) =
            (e₁ - e₂) * (1 + c * (1 - e₁ - e₂)) := by ring
      rw [hid]
      exact mul_pos (sub_pos.mpr he₂_lt_e₁) hfactor_pos
    change (1 - e₁) * (1 - e₁ * c) / 2 < (1 - e₂) * (1 - e₂ * c) / 2
    linarith
  refine ⟨hdamp, hvar_mode θ, ?_, iidGaussianPhases_jensen_exp N σ α x Y hY hexp⟩
  intro hN hb
  rw [iidGaussianPhases_multiModeProfile_variance, iidGaussianPhases_multiModeProfile_variance]
  refine Finset.sum_lt_sum (fun n _ ↦ ?_) ⟨0, Finset.mem_range.mpr hN, ?_⟩
  · have hle := (hvar_mode (((n + 1 : ℕ) : ℝ) * ω * Real.log x)).le
    rw [gaussian_variance_cos_add, gaussian_variance_cos_add] at hle
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  · have hlt := hvar_mode (((0 + 1 : ℕ) : ℝ) * ω * Real.log x)
    rw [gaussian_variance_cos_add, gaussian_variance_cos_add] at hlt
    have hcoeff_pos : 0 < (b / μ ^ 0) ^ 2 := by
      rw [pow_zero, div_one]
      exact sq_pos_of_ne_zero hb
    exact mul_lt_mul_of_pos_left hlt hcoeff_pos

end Papers.arxiv_2503_23386
