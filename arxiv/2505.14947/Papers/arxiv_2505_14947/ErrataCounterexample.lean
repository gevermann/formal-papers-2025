module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_14947.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Smooth Unitary Dipole Counterexample Family and Phase Diffeomorphisms

This module constructs the `2 × 2` diagonal smooth unitary matrix family `counterexampleU` and
constant Hermitian matrix `counterexampleA = diag(1, -1)`, and verifies all literal standing
hypotheses of the weighted trace formula in `arXiv:2505.14947v1` under standard Lean axioms:

* `counterexampleU k` is unitary and `C^∞` for all `k : ℝ`;
* `counterexampleA` is `C^∞` and uniformly bounded;
* `det(counterexampleU k - I)` has only simple zeros, occurring in dipole pairs
  `(counterexamplePsi1 (2πn), counterexamplePsi2 (2πn))`;
* both eigenphases have nonzero derivative everywhere, and `eigenvalueSpeed` is nonzero at every
  zero `k₀`;
* the projection-based Rayleigh quotient matches the unit-eigenvector Rayleigh quotient.

## Main declarations

* `Papers.«arxiv-2505.14947».counterexamplePsi1`, `Papers.«arxiv-2505.14947».counterexamplePsi2`
* `Papers.«arxiv-2505.14947».counterexampleTheta1`, `Papers.«arxiv-2505.14947».counterexampleTheta2`
* `Papers.«arxiv-2505.14947».counterexampleU`, `Papers.«arxiv-2505.14947».counterexampleA`
* `Papers.«arxiv-2505.14947».counterexampleU_mem_unitaryGroup`
* `Papers.«arxiv-2505.14947».contDiff_counterexampleU`
* `Papers.«arxiv-2505.14947».contDiff_counterexampleA`
* `Papers.«arxiv-2505.14947».isUniformlyBoundedMatrix_counterexampleA`
* `Papers.«arxiv-2505.14947».hasSimpleUnitZeros_counterexampleU`
* `Papers.«arxiv-2505.14947».eigenvalue_speed_ne_zero_counterexampleU`
* `Papers.«arxiv-2505.14947».rhsPointMass_coeff_eq_eigenvector_rayleigh`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  Introduction (lines 99–103) and Proof section (lines 185–192).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2505_14947

section SpikeAndShift

/-- Exponent defining the narrow spike weight `spikeFn` concentrated near multiples of `2π`. -/
def spikeExponent (u : ℝ) : ℝ :=
  u ^ 4 * (1 - 2 * Real.exp (u ^ 10) * (Real.sin (u / 2)) ^ 2)

theorem spikeExponent_def (u : ℝ) :
    spikeExponent u = u ^ 4 * (1 - 2 * Real.exp (u ^ 10) * (Real.sin (u / 2)) ^ 2) := by rfl

/-- Smooth spike function equal to `exp(u^4)` at `u ∈ 2πℤ` and rapidly decaying elsewhere. -/
def spikeFn (u : ℝ) : ℝ := Real.exp (spikeExponent u)

theorem spikeFn_def (u : ℝ) : spikeFn u = Real.exp (spikeExponent u) := by rfl

/-- Derivative `ψ₁'(u) = 1 + spikeFn u` of the first phase-to-parameter diffeomorphism. -/
def stepDeriv (u : ℝ) : ℝ := 1 + spikeFn u

theorem stepDeriv_def (u : ℝ) : stepDeriv u = 1 + spikeFn u := by rfl

/-- Rapidly decaying Gaussian-type core `exp(-(u² + 1)^7)` controlling dipole separation. -/
def shiftCore (u : ℝ) : ℝ := Real.exp (-((u ^ 2 + 1) ^ 7))

theorem shiftCore_def (u : ℝ) : shiftCore u = Real.exp (-((u ^ 2 + 1) ^ 7)) := by rfl

/-- Dipole separation shift `(1 / 100) * shiftCore u` between the two diffeomorphisms. -/
def shiftFn (u : ℝ) : ℝ := (1 / 100 : ℝ) * shiftCore u

theorem shiftFn_def (u : ℝ) : shiftFn u = (1 / 100 : ℝ) * shiftCore u := by rfl

private lemma abs_le_sq_add_one (u : ℝ) : |u| ≤ u ^ 2 + 1 := by nlinarith [sq_abs u, abs_nonneg u]
private lemma one_le_sq_add_one (u : ℝ) : 1 ≤ u ^ 2 + 1 := by nlinarith [sq_nonneg u]
theorem shiftCore_pos (u : ℝ) : 0 < shiftCore u := Real.exp_pos _

theorem shiftCore_le_one (u : ℝ) : shiftCore u ≤ 1 := by
  rw [shiftCore_def, Real.exp_le_one_iff]; exact neg_nonpos.mpr (by positivity)

theorem spikeFn_pos (u : ℝ) : 0 < spikeFn u := Real.exp_pos _

theorem one_lt_stepDeriv (u : ℝ) : 1 < stepDeriv u := by
  rw [stepDeriv_def]; linarith [spikeFn_pos u]

theorem shiftFn_pos (u : ℝ) : 0 < shiftFn u := mul_pos (by norm_num) (shiftCore_pos u)

theorem shiftFn_le (u : ℝ) : shiftFn u ≤ 1 / 100 := by
  rw [shiftFn_def]; linarith [shiftCore_le_one u]

theorem contDiff_shiftCore : ContDiff ℝ ∞ shiftCore := by
  rw [show shiftCore = fun u : ℝ ↦ Real.exp (-((u ^ 2 + 1) ^ 7)) from funext shiftCore_def]
  exact Real.contDiff_exp.comp (((contDiff_id.pow 2).add contDiff_const).pow 7).neg

theorem contDiff_shiftFn : ContDiff ℝ ∞ shiftFn := by
  rw [show shiftFn = fun u : ℝ ↦ (1 / 100 : ℝ) * shiftCore u from funext shiftFn_def]
  exact contDiff_const.mul contDiff_shiftCore

theorem contDiff_spikeExponent : ContDiff ℝ ∞ spikeExponent := by
  rw [show spikeExponent = fun u : ℝ ↦
      u ^ 4 * (1 - 2 * Real.exp (u ^ 10) * (Real.sin (u / 2)) ^ 2) from
    funext spikeExponent_def]
  exact (contDiff_id.pow 4).mul (contDiff_const.sub ((contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_id.pow 10))).mul
    ((Real.contDiff_sin.comp (contDiff_id.div_const 2)).pow 2)))

theorem contDiff_spikeFn : ContDiff ℝ ∞ spikeFn := by
  rw [show spikeFn = fun u : ℝ ↦ Real.exp (spikeExponent u) from funext spikeFn_def]
  exact Real.contDiff_exp.comp contDiff_spikeExponent

theorem contDiff_stepDeriv : ContDiff ℝ ∞ stepDeriv := by
  rw [show stepDeriv = fun u : ℝ ↦ 1 + spikeFn u from funext stepDeriv_def]
  exact contDiff_const.add contDiff_spikeFn

theorem spikeFn_le_exp_pow_four (u : ℝ) : spikeFn u ≤ Real.exp (u ^ 4) := by
  rw [spikeFn_def, spikeExponent_def, Real.exp_le_exp]
  have h4 : 0 ≤ u ^ 4 := by positivity
  have hsin : 0 ≤ 2 * Real.exp (u ^ 10) * (Real.sin (u / 2)) ^ 2 := by positivity
  nlinarith

theorem spikeFn_two_pi_mul_int (n : ℤ) :
    spikeFn (2 * Real.pi * (n : ℝ)) = Real.exp ((2 * Real.pi * (n : ℝ)) ^ 4) := by
  rw [spikeFn_def, spikeExponent_def]
  have hsin : Real.sin (2 * Real.pi * (n : ℝ) / 2) = 0 := by
    rw [show 2 * Real.pi * (n : ℝ) / 2 = (n : ℝ) * Real.pi by ring]
    exact Real.sin_int_mul_pi n
  simp [hsin]

theorem spikeFn_even (t : ℝ) : spikeFn (-t) = spikeFn t := by
  rw [spikeFn_def, spikeFn_def, spikeExponent_def, spikeExponent_def, neg_div, Real.sin_neg, neg_sq]
  simp [show (-t) ^ 4 = t ^ 4 by ring, show (-t) ^ 10 = t ^ 10 by ring]

theorem hasDerivAt_shiftCore (u : ℝ) :
    HasDerivAt shiftCore (-14 * u * (u ^ 2 + 1) ^ 6 * shiftCore u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ -((t ^ 2 + 1) ^ 7)) (-14 * u * (u ^ 2 + 1) ^ 6) u :=
    ((h1.pow 7).neg).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-((t ^ 2 + 1) ^ 7)))
      (-14 * u * (u ^ 2 + 1) ^ 6 * shiftCore u) u :=
    h2.exp.congr_deriv (by rw [shiftCore_def]; ring)
  rwa [show (fun t : ℝ ↦ Real.exp (-((t ^ 2 + 1) ^ 7))) = shiftCore from
    (funext shiftCore_def).symm] at h3

theorem hasDerivAt_spikeFn (u : ℝ) :
    HasDerivAt spikeFn (deriv spikeExponent u * spikeFn u) u := by
  have h3 : HasDerivAt (fun t ↦ Real.exp (spikeExponent t))
      (deriv spikeExponent u * spikeFn u) u :=
    ((contDiff_spikeExponent.differentiable (by simp) u).hasDerivAt.exp).congr_deriv
      (by rw [spikeFn_def]; ring)
  rwa [show (fun t ↦ Real.exp (spikeExponent t)) = spikeFn from
    (funext spikeFn_def).symm] at h3

theorem abs_deriv_shiftFn_le (u : ℝ) : |deriv shiftFn u| ≤ 14 / 100 := by
  have hd : deriv shiftFn u = (1 / 100 : ℝ) * (-14 * u * (u ^ 2 + 1) ^ 6 * shiftCore u) := by
    rw [show shiftFn = fun t ↦ (1 / 100 : ℝ) * shiftCore t from funext shiftFn_def]
    exact ((hasDerivAt_shiftCore u).const_mul (1 / 100 : ℝ)).deriv
  have hmul : (u ^ 2 + 1) ^ 7 * shiftCore u ≤ 1 := by
    rw [shiftCore_def, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ((u ^ 2 + 1) ^ 7)]
  have hpos : 0 ≤ (14 / 100 : ℝ) * (u ^ 2 + 1) ^ 6 * shiftCore u :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by positivity) 6)) (shiftCore_pos u).le
  have h1 : |deriv shiftFn u| = (14 / 100 : ℝ) * |u| * (u ^ 2 + 1) ^ 6 * shiftCore u := by
    rw [hd, show (1 / 100 : ℝ) * (-14 * u * (u ^ 2 + 1) ^ 6 * shiftCore u) =
      (-(14 / 100 : ℝ)) * u * ((u ^ 2 + 1) ^ 6 * shiftCore u) by ring, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 14 / 100),
      abs_of_pos (mul_pos (by positivity) (shiftCore_pos u))]; ring
  rw [h1]; nlinarith [abs_le_sq_add_one u]

end SpikeAndShift

section Diffeomorphisms

/-- First phase-to-parameter diffeomorphism `ψ₁ : ℝ → ℝ`. -/
def counterexamplePsi1 (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u,
    (1 + Real.exp (t ^ 4 * (1 - 2 * Real.exp (t ^ 10) * (Real.sin (t / 2)) ^ 2)))

theorem counterexamplePsi1_def (u : ℝ) :
    counterexamplePsi1 u = ∫ t in (0 : ℝ)..u,
      (1 + Real.exp (t ^ 4 * (1 - 2 * Real.exp (t ^ 10) * (Real.sin (t / 2)) ^ 2))) := by rfl

theorem counterexamplePsi1_eq (u : ℝ) :
    counterexamplePsi1 u = ∫ t in (0 : ℝ)..u, stepDeriv t := by
  rw [counterexamplePsi1_def]; simp_rw [stepDeriv_def, spikeFn_def, spikeExponent_def]

/-- Second phase-to-parameter diffeomorphism `ψ₂(u) = ψ₁(u) + (1/100) exp(-(u² + 1)^7)`. -/
def counterexamplePsi2 (u : ℝ) : ℝ :=
  counterexamplePsi1 u + (1 / 100 : ℝ) * Real.exp (-((u ^ 2 + 1) ^ 7))

theorem counterexamplePsi2_def (u : ℝ) :
    counterexamplePsi2 u =
      counterexamplePsi1 u + (1 / 100 : ℝ) * Real.exp (-((u ^ 2 + 1) ^ 7)) := by rfl

theorem counterexamplePsi2_eq (u : ℝ) :
    counterexamplePsi2 u = counterexamplePsi1 u + shiftFn u := by
  rw [counterexamplePsi2_def, shiftFn_def, shiftCore_def]

theorem hasDerivAt_counterexamplePsi1 (u : ℝ) :
    HasDerivAt counterexamplePsi1 (stepDeriv u) u := by
  have hc : Continuous stepDeriv := contDiff_stepDeriv.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt

theorem deriv_counterexamplePsi1 (u : ℝ) : deriv counterexamplePsi1 u = stepDeriv u :=
  (hasDerivAt_counterexamplePsi1 u).deriv

theorem hasDerivAt_counterexamplePsi2 (u : ℝ) :
    HasDerivAt counterexamplePsi2 (stepDeriv u + deriv shiftFn u) u :=
  (hasDerivAt_counterexamplePsi1 u).add ((contDiff_shiftFn.differentiable (by simp) u).hasDerivAt)

theorem deriv_counterexamplePsi2 (u : ℝ) :
    deriv counterexamplePsi2 u = stepDeriv u + deriv shiftFn u :=
  (hasDerivAt_counterexamplePsi2 u).deriv

/-- `counterexamplePsi1` is smooth (`C^∞`). -/
theorem contDiff_counterexamplePsi1 : ContDiff ℝ ∞ counterexamplePsi1 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_counterexamplePsi1 u).differentiableAt, ?_⟩
  rw [show deriv counterexamplePsi1 = stepDeriv from funext deriv_counterexamplePsi1]
  exact contDiff_stepDeriv

/-- `counterexamplePsi2` is smooth (`C^∞`). -/
theorem contDiff_counterexamplePsi2 : ContDiff ℝ ∞ counterexamplePsi2 :=
  contDiff_counterexamplePsi1.add contDiff_shiftFn

theorem one_lt_deriv_counterexamplePsi1 (u : ℝ) : 1 < deriv counterexamplePsi1 u := by
  rw [deriv_counterexamplePsi1]; exact one_lt_stepDeriv u

theorem half_lt_deriv_counterexamplePsi2 (u : ℝ) : 1 / 2 < deriv counterexamplePsi2 u := by
  rw [deriv_counterexamplePsi2]
  linarith [one_lt_stepDeriv u, (abs_le.mp (abs_deriv_shiftFn_le u)).1]

/-- `counterexamplePsi1` is strictly increasing. -/
theorem strictMono_counterexamplePsi1 : StrictMono counterexamplePsi1 :=
  strictMono_of_deriv_pos fun u ↦ lt_trans zero_lt_one (one_lt_deriv_counterexamplePsi1 u)

/-- `counterexamplePsi2` is strictly increasing. -/
theorem strictMono_counterexamplePsi2 : StrictMono counterexamplePsi2 :=
  strictMono_of_deriv_pos fun u ↦ by linarith [half_lt_deriv_counterexamplePsi2 u]

private lemma sub_le_counterexamplePsi1_sub {a b : ℝ} (hab : a ≤ b) :
    b - a ≤ counterexamplePsi1 b - counterexamplePsi1 a := by
  have hc : Continuous stepDeriv := contDiff_stepDeriv.continuous
  have hdiff : counterexamplePsi1 b - counterexamplePsi1 a = ∫ t in a..b, stepDeriv t :=
    intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable (μ := volume) 0 b) (hc.intervalIntegrable (μ := volume) 0 a)
  rw [hdiff, show b - a = ∫ _t in a..b, (1 : ℝ) ∂volume by simp]
  exact intervalIntegral.integral_mono_on (μ := volume) hab
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)) (hc.intervalIntegrable a b)
    (fun t _ ↦ (one_lt_stepDeriv t).le)

theorem id_le_counterexamplePsi1_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ counterexamplePsi1 u := by
  have h0 : counterexamplePsi1 0 = 0 := by simp [counterexamplePsi1_eq]
  linarith [sub_le_counterexamplePsi1_sub hu]

theorem counterexamplePsi1_le_id_of_nonpos {u : ℝ} (hu : u ≤ 0) : counterexamplePsi1 u ≤ u := by
  have h0 : counterexamplePsi1 0 = 0 := by simp [counterexamplePsi1_eq]
  linarith [sub_le_counterexamplePsi1_sub hu]

private lemma surjective_of_exists_le_exists_ge {f : ℝ → ℝ} (hf : Continuous f)
    (hle : ∀ y : ℝ, ∃ a : ℝ, f a ≤ y) (hge : ∀ y : ℝ, ∃ b : ℝ, y ≤ f b) :
    Function.Surjective f := fun y ↦ by
  obtain ⟨a, ha⟩ := hle y; obtain ⟨b, hb⟩ := hge y
  by_cases hab : a ≤ b
  · exact (intermediate_value_Icc hab hf.continuousOn ⟨ha, hb⟩).imp fun _ hx ↦ hx.2
  · exact (intermediate_value_Icc' (le_of_not_ge hab) hf.continuousOn ⟨ha, hb⟩).imp fun _ hx ↦ hx.2

/-- `counterexamplePsi1` is surjective onto `ℝ`. -/
theorem surjective_counterexamplePsi1 : Function.Surjective counterexamplePsi1 :=
  surjective_of_exists_le_exists_ge contDiff_counterexamplePsi1.continuous
    (fun y ↦ ⟨min 0 y, (counterexamplePsi1_le_id_of_nonpos (min_le_left _ _)).trans
      (min_le_right _ _)⟩)
    (fun y ↦ ⟨max 0 y, (le_max_right _ _).trans
      (id_le_counterexamplePsi1_of_nonneg (le_max_left _ _))⟩)

/-- `counterexamplePsi2` is surjective onto `ℝ`. -/
theorem surjective_counterexamplePsi2 : Function.Surjective counterexamplePsi2 :=
  surjective_of_exists_le_exists_ge contDiff_counterexamplePsi2.continuous
    (fun y ↦ ⟨min 0 (y - 1), by
      have h1 := counterexamplePsi1_le_id_of_nonpos (min_le_left 0 (y - 1))
      have h2 := shiftFn_le (min 0 (y - 1)); have h3 := min_le_right (0 : ℝ) (y - 1)
      rw [counterexamplePsi2_eq]; linarith⟩)
    (fun y ↦ ⟨max 0 y, by
      have h1 := id_le_counterexamplePsi1_of_nonneg (le_max_left 0 y)
      have h2 := shiftFn_pos (max 0 y); have h3 := le_max_right (0 : ℝ) y
      rw [counterexamplePsi2_eq]; linarith⟩)

/-- First eigenphase function `θ₁ = ψ₁⁻¹ : ℝ → ℝ`. -/
def counterexampleTheta1 : ℝ → ℝ :=
  (strictMono_counterexamplePsi1.orderIsoOfSurjective _ surjective_counterexamplePsi1).symm

/-- Second eigenphase function `θ₂ = ψ₂⁻¹ : ℝ → ℝ`. -/
def counterexampleTheta2 : ℝ → ℝ :=
  (strictMono_counterexamplePsi2.orderIsoOfSurjective _ surjective_counterexamplePsi2).symm

@[simp] theorem counterexampleTheta1_psi1 (u : ℝ) :
    counterexampleTheta1 (counterexamplePsi1 u) = u :=
  (strictMono_counterexamplePsi1.orderIsoOfSurjective _ _).symm_apply_apply u
@[simp] theorem counterexamplePsi1_theta1 (k : ℝ) :
    counterexamplePsi1 (counterexampleTheta1 k) = k :=
  (strictMono_counterexamplePsi1.orderIsoOfSurjective _ _).apply_symm_apply k
@[simp] theorem counterexampleTheta2_psi2 (u : ℝ) :
    counterexampleTheta2 (counterexamplePsi2 u) = u :=
  (strictMono_counterexamplePsi2.orderIsoOfSurjective _ _).symm_apply_apply u
@[simp] theorem counterexamplePsi2_theta2 (k : ℝ) :
    counterexamplePsi2 (counterexampleTheta2 k) = k :=
  (strictMono_counterexamplePsi2.orderIsoOfSurjective _ _).apply_symm_apply k

theorem continuous_counterexampleTheta1 : Continuous counterexampleTheta1 :=
  (strictMono_counterexamplePsi1.orderIsoOfSurjective _
    surjective_counterexamplePsi1).toHomeomorph.symm.continuous

theorem continuous_counterexampleTheta2 : Continuous counterexampleTheta2 :=
  (strictMono_counterexamplePsi2.orderIsoOfSurjective _
    surjective_counterexamplePsi2).toHomeomorph.symm.continuous

theorem hasDerivAt_counterexampleTheta1 (k : ℝ) :
    HasDerivAt counterexampleTheta1 (deriv counterexamplePsi1 (counterexampleTheta1 k))⁻¹ k :=
  HasDerivAt.of_local_left_inverse continuous_counterexampleTheta1.continuousAt
    ((contDiff_counterexamplePsi1.differentiable (by simp) _).hasDerivAt)
    (lt_trans zero_lt_one (one_lt_deriv_counterexamplePsi1 _)).ne'
    (Filter.Eventually.of_forall counterexamplePsi1_theta1)

theorem hasDerivAt_counterexampleTheta2 (k : ℝ) :
    HasDerivAt counterexampleTheta2 (deriv counterexamplePsi2 (counterexampleTheta2 k))⁻¹ k :=
  HasDerivAt.of_local_left_inverse continuous_counterexampleTheta2.continuousAt
    ((contDiff_counterexamplePsi2.differentiable (by simp) _).hasDerivAt)
    (by linarith [half_lt_deriv_counterexamplePsi2 (counterexampleTheta2 k)])
    (Filter.Eventually.of_forall counterexamplePsi2_theta2)

private lemma contDiff_inverse_of_leftInverse {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfpos : ∀ u, 0 < deriv f u) (hleft : ∀ u, g (f u) = u) (hright : ∀ k, f (g k) = k) :
    ContDiff ℝ ∞ g := by
  rw [contDiff_iff_contDiffAt]; intro k; set u := g k
  have hsd : HasStrictDerivAt f (deriv f u) u :=
    (hf.contDiffAt (x := u)).hasStrictDerivAt_deriv (by simp)
  have hne : deriv f u ≠ 0 := (hfpos u).ne'
  have hfd : HasFDerivAt f
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f u) hne)) : ℝ →L[ℝ] ℝ) u :=
    (hsd.hasStrictFDerivAt_equiv hne).hasFDerivAt
  have hloc : ContDiffAt ℝ ∞ ((hf.contDiffAt (x := u)).localInverse hfd (by simp)) k := by
    simpa [u, hright k] using (hf.contDiffAt (x := u)).to_localInverse hfd (by simp)
  have hloc_right : ∀ᶠ y in 𝓝 k,
      f ((hf.contDiffAt (x := u)).localInverse hfd (by simp) y) = y := by
    have h := (hsd.hasStrictFDerivAt_equiv hne).eventually_right_inverse
    simpa only [u, hright k, ContDiffAt.localInverse, HasStrictFDerivAt.localInverse] using h
  refine hloc.congr_of_eventuallyEq ?_
  filter_upwards [hloc_right] with y hy; exact (congrArg g hy).symm.trans (hleft _)

/-- `counterexampleTheta1` is smooth (`C^∞`). -/
theorem contDiff_counterexampleTheta1 : ContDiff ℝ ∞ counterexampleTheta1 :=
  contDiff_inverse_of_leftInverse contDiff_counterexamplePsi1
    (fun u ↦ lt_trans zero_lt_one (one_lt_deriv_counterexamplePsi1 u))
    counterexampleTheta1_psi1 counterexamplePsi1_theta1

/-- `counterexampleTheta2` is smooth (`C^∞`). -/
theorem contDiff_counterexampleTheta2 : ContDiff ℝ ∞ counterexampleTheta2 :=
  contDiff_inverse_of_leftInverse contDiff_counterexamplePsi2
    (fun u ↦ by linarith [half_lt_deriv_counterexamplePsi2 u])
    counterexampleTheta2_psi2 counterexamplePsi2_theta2

theorem deriv_counterexampleTheta1_pos (k : ℝ) : 0 < deriv counterexampleTheta1 k := by
  rw [(hasDerivAt_counterexampleTheta1 k).deriv]
  exact inv_pos.mpr (lt_trans zero_lt_one (one_lt_deriv_counterexamplePsi1 _))

theorem deriv_counterexampleTheta2_pos (k : ℝ) : 0 < deriv counterexampleTheta2 k := by
  rw [(hasDerivAt_counterexampleTheta2 k).deriv]
  exact inv_pos.mpr (by linarith [half_lt_deriv_counterexamplePsi2 (counterexampleTheta2 k)])

end Diffeomorphisms

section MatrixCounterexample

/-- The `2 × 2` diagonal smooth unitary matrix family `diag(e^{i θ₁(k)}, e^{i θ₂(k)})`. -/
def counterexampleU (k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal
    ![Complex.exp (Complex.I * (counterexampleTheta1 k : ℂ)),
      Complex.exp (Complex.I * (counterexampleTheta2 k : ℂ))]

theorem counterexampleU_def (k : ℝ) :
    counterexampleU k = Matrix.diagonal
      ![Complex.exp (Complex.I * (counterexampleTheta1 k : ℂ)),
        Complex.exp (Complex.I * (counterexampleTheta2 k : ℂ))] := by rfl

/-- The constant uniformly bounded Hermitian matrix `diag(1, -1)`. -/
def counterexampleA (_ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)]

theorem counterexampleA_def (k : ℝ) :
    counterexampleA k = Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)] := by rfl

@[simp] theorem counterexampleA_apply (k : ℝ) :
    counterexampleA k = Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)] := by rfl

/-- `counterexampleU k` is unitary for every `k : ℝ`. -/
theorem counterexampleU_mem_unitaryGroup (k : ℝ) :
    counterexampleU k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; change (counterexampleU k)ᴴ * counterexampleU k = 1
  ext i j; rw [counterexampleU_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ← Complex.exp_conj, ← Complex.exp_add]

/-- `counterexampleU` is smooth (`C^∞`) in the entrywise supremum norm. -/
theorem contDiff_counterexampleU :
    open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ counterexampleU := by
  open scoped Matrix.Norms.Elementwise in
  change ContDiff ℝ ∞ (fun k : ℝ ↦ (counterexampleU k : Fin 2 → Fin 2 → ℂ))
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  have hc : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ →
      ContDiff ℝ ∞ (fun k : ℝ ↦ Complex.exp (Complex.I * (θ k : ℂ))) := fun θ hθ ↦
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθ))
  fin_cases i <;> fin_cases j
  · simpa [counterexampleU_def] using hc _ contDiff_counterexampleTheta1
  · simpa [counterexampleU_def] using contDiff_const
  · simpa [counterexampleU_def] using contDiff_const
  · simpa [counterexampleU_def] using hc _ contDiff_counterexampleTheta2

/-- `counterexampleA` is smooth (`C^∞`) in the entrywise supremum norm. -/
theorem contDiff_counterexampleA :
    open scoped Matrix.Norms.Elementwise in ContDiff ℝ ∞ counterexampleA := by
  open scoped Matrix.Norms.Elementwise in exact contDiff_const

/-- `counterexampleA` is uniformly bounded on `ℝ`. -/
theorem isUniformlyBoundedMatrix_counterexampleA :
    IsUniformlyBoundedMatrix counterexampleA := by
  rw [isUniformlyBoundedMatrix_iff]
  exact ⟨1, fun k i j ↦ by rw [counterexampleA_def]; fin_cases i <;> fin_cases j <;> simp⟩

private lemma spectralDet_counterexampleU (k : ℝ) :
    spectralDet counterexampleU k =
      (Complex.exp (Complex.I * (counterexampleTheta1 k : ℂ)) - 1) *
        (Complex.exp (Complex.I * (counterexampleTheta2 k : ℂ)) - 1) := by
  rw [spectralDet_def, counterexampleU_def]
  have hsub :
      Matrix.diagonal ![Complex.exp (Complex.I * (counterexampleTheta1 k : ℂ)),
          Complex.exp (Complex.I * (counterexampleTheta2 k : ℂ))] - 1 =
        Matrix.diagonal ![Complex.exp (Complex.I * (counterexampleTheta1 k : ℂ)) - 1,
          Complex.exp (Complex.I * (counterexampleTheta2 k : ℂ)) - 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hsub, Matrix.det_diagonal, Fin.prod_univ_two]; rfl

theorem counterexamplePsi1_two_pi_add_one_sub (m : ℤ) :
    2 * Real.pi ≤ counterexamplePsi1 (2 * Real.pi * ((m + 1 : ℤ) : ℝ)) -
      counterexamplePsi1 (2 * Real.pi * (m : ℝ)) := by
  have h := sub_le_counterexamplePsi1_sub
    (by push_cast; nlinarith [Real.pi_pos] : 2 * Real.pi * (m : ℝ) ≤
      2 * Real.pi * ((m + 1 : ℤ) : ℝ))
  push_cast at h ⊢; linarith

private lemma counterexamplePsi1_ne_counterexamplePsi2 (n m : ℤ) :
    counterexamplePsi1 (2 * Real.pi * (n : ℝ)) ≠ counterexamplePsi2 (2 * Real.pi * (m : ℝ)) := by
  rw [counterexamplePsi2_eq]
  have hpi2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  by_cases hmn : m < n
  · have hstep := counterexamplePsi1_two_pi_add_one_sub m
    have hmn1 : ((m + 1 : ℤ) : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hmn
    have hmono := strictMono_counterexamplePsi1.monotone (mul_le_mul_of_nonneg_left hmn1 hpi2)
    push_cast at hstep hmono; linarith [shiftFn_le (2 * Real.pi * (m : ℝ)), Real.pi_gt_three]
  · have hnm : (n : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr (le_of_not_gt hmn)
    have hmono := strictMono_counterexamplePsi1.monotone (mul_le_mul_of_nonneg_left hnm hpi2)
    linarith [shiftFn_pos (2 * Real.pi * (m : ℝ))]

private lemma exp_I_inv_eq_one_iff {ψ θ : ℝ → ℝ} (hleft : ∀ u, θ (ψ u) = u)
    (hright : ∀ k, ψ (θ k) = k) (k : ℝ) :
    Complex.exp (Complex.I * (θ k : ℂ)) = 1 ↔ ∃ n : ℤ, k = ψ (2 * Real.pi * (n : ℝ)) := by
  rw [Complex.exp_eq_one_iff]; constructor
  · rintro ⟨n, hn⟩
    have hre : θ k = 2 * Real.pi * (n : ℝ) := by
      simpa [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        mul_comm] using congrArg Complex.im hn
    exact ⟨n, by simpa only [hright] using congrArg ψ hre⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by rw [hleft]; push_cast; ring⟩

private lemma exp_I_theta1_eq_one_iff (k : ℝ) :
    Complex.exp (Complex.I * (counterexampleTheta1 k : ℂ)) = 1 ↔
      ∃ n : ℤ, k = counterexamplePsi1 (2 * Real.pi * (n : ℝ)) :=
  exp_I_inv_eq_one_iff counterexampleTheta1_psi1 counterexamplePsi1_theta1 k

private lemma exp_I_theta2_eq_one_iff (k : ℝ) :
    Complex.exp (Complex.I * (counterexampleTheta2 k : ℂ)) = 1 ↔
      ∃ n : ℤ, k = counterexamplePsi2 (2 * Real.pi * (n : ℝ)) :=
  exp_I_inv_eq_one_iff counterexampleTheta2_psi2 counterexamplePsi2_theta2 k

theorem spectralDet_counterexampleU_eq_zero_iff (k : ℝ) :
    spectralDet counterexampleU k = 0 ↔
      (∃ n : ℤ, k = counterexamplePsi1 (2 * Real.pi * (n : ℝ))) ∨
        (∃ n : ℤ, k = counterexamplePsi2 (2 * Real.pi * (n : ℝ))) := by
  rw [spectralDet_counterexampleU, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    exp_I_theta1_eq_one_iff, exp_I_theta2_eq_one_iff]

private lemma hasDerivAt_exp_I_comp {θ : ℝ → ℝ} (k : ℝ) (hd : DifferentiableAt ℝ θ k) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (θ t : ℂ)))
      (Complex.I * ((deriv θ k : ℝ) : ℂ) * Complex.exp (Complex.I * (θ k : ℂ))) k :=
  ((hd.hasDerivAt.ofReal_comp.const_mul Complex.I).cexp).congr_deriv (by ring)

/-- Every zero of `det(counterexampleU k - I)` is simple. -/
theorem hasSimpleUnitZeros_counterexampleU : HasSimpleUnitZeros counterexampleU := by
  rw [hasSimpleUnitZeros_iff]; intro k₀ hk₀
  have hd1 := hasDerivAt_exp_I_comp k₀ (hasDerivAt_counterexampleTheta1 k₀).differentiableAt
  have hd2 := hasDerivAt_exp_I_comp k₀ (hasDerivAt_counterexampleTheta2 k₀).differentiableAt
  have hd : HasDerivAt (spectralDet counterexampleU)
      (Complex.I * ((deriv counterexampleTheta1 k₀ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (counterexampleTheta1 k₀ : ℂ)) *
          (Complex.exp (Complex.I * (counterexampleTheta2 k₀ : ℂ)) - 1) +
        (Complex.exp (Complex.I * (counterexampleTheta1 k₀ : ℂ)) - 1) *
          (Complex.I * ((deriv counterexampleTheta2 k₀ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (counterexampleTheta2 k₀ : ℂ)))) k₀ := by
    rw [funext spectralDet_counterexampleU]; exact (hd1.sub_const 1).mul (hd2.sub_const 1)
  rw [hd.deriv]
  rcases (spectralDet_counterexampleU_eq_zero_iff k₀).mp hk₀ with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have h1 := (exp_I_theta1_eq_one_iff _).mpr ⟨n, rfl⟩
    have h2 : Complex.exp (Complex.I * (counterexampleTheta2 _ : ℂ)) ≠ 1 := fun heq ↦
      ((exp_I_theta2_eq_one_iff _).mp heq).elim fun m hm ↦
        counterexamplePsi1_ne_counterexamplePsi2 n m hm
    rw [h1, sub_self, zero_mul, add_zero, mul_one]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (deriv_counterexampleTheta1_pos _).ne')) (sub_ne_zero.mpr h2)
  · have h2 := (exp_I_theta2_eq_one_iff _).mpr ⟨n, rfl⟩
    have h1 : Complex.exp (Complex.I * (counterexampleTheta1 _ : ℂ)) ≠ 1 := fun heq ↦
      ((exp_I_theta1_eq_one_iff _).mp heq).elim fun m hm ↦
        counterexamplePsi1_ne_counterexamplePsi2 m n hm.symm
    rw [h2, sub_self, mul_zero, zero_add, mul_one]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (deriv_counterexampleTheta2_pos _).ne'))

private lemma deriv_counterexampleU (k : ℝ) :
    deriv counterexampleU k = Matrix.diagonal
      ![Complex.I * ((deriv counterexampleTheta1 k : ℝ) : ℂ) *
          Complex.exp (Complex.I * (counterexampleTheta1 k : ℂ)),
        Complex.I * ((deriv counterexampleTheta2 k : ℝ) : ℂ) *
          Complex.exp (Complex.I * (counterexampleTheta2 k : ℂ))] := by
  open scoped Matrix.Norms.Elementwise in
  let Lsymm : (Fin 2 → Fin 2 → ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { (Matrix.ofLinearEquiv ℝ).toLinearMap with cont := continuous_id }
  let d : Fin 2 → Fin 2 → ℂ := Matrix.diagonal
    ![Complex.I * ((deriv counterexampleTheta1 k : ℝ) : ℂ) *
        Complex.exp (Complex.I * (counterexampleTheta1 k : ℂ)),
      Complex.I * ((deriv counterexampleTheta2 k : ℝ) : ℂ) *
        Complex.exp (Complex.I * (counterexampleTheta2 k : ℂ))]
  have hpi : HasDerivAt (fun t (i j : Fin 2) ↦ counterexampleU t i j) d k := by
    rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
    fin_cases i <;> fin_cases j
    · simpa [counterexampleU_def, d] using
        hasDerivAt_exp_I_comp k (hasDerivAt_counterexampleTheta1 k).differentiableAt
    · simpa [counterexampleU_def, d] using hasDerivAt_const k (0 : ℂ)
    · simpa [counterexampleU_def, d] using hasDerivAt_const k (0 : ℂ)
    · simpa [counterexampleU_def, d] using
        hasDerivAt_exp_I_comp k (hasDerivAt_counterexampleTheta2 k).differentiableAt
  exact (Lsymm.hasFDerivAt.comp_hasDerivAt k hpi).deriv

private lemma toEuclideanLin_diagonal_single (d : Fin 2 → ℂ) (i : Fin 2) :
    (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.single i 1) =
      d i • EuclideanSpace.single i 1 := by
  ext r; rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  fin_cases i <;> fin_cases r <;> simp

private lemma finrank_fixedSubspace_diagonal_single {d : Fin 2 → ℂ} {i j : Fin 2}
    (hij : i ≠ j) (hdi : d i = 1) (hdj : d j ≠ 1) :
    Module.finrank ℂ (fixedSubspace (Matrix.diagonal d)) = 1 := by
  let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single i 1
  have he_mem : e ∈ fixedSubspace (Matrix.diagonal d) := by
    rw [mem_fixedSubspace_iff, toEuclideanLin_diagonal_single, hdi, one_smul]
  have he_ne : (⟨e, he_mem⟩ : fixedSubspace (Matrix.diagonal d)) ≠ 0 := fun hz ↦ by
    have := congrArg (fun v : fixedSubspace (Matrix.diagonal d) ↦ v.1 i) hz; simp [e] at this
  refine finrank_eq_one ⟨e, he_mem⟩ he_ne fun ⟨v, hv⟩ ↦ ?_
  have hvj : d j * v j = v j := by
    have := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w j) ((mem_fixedSubspace_iff _ _).mp hv)
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply] at this
    simpa [Matrix.diagonal_apply] using this
  have hvj_zero : v j = 0 := by
    by_contra hne; exact hdj (mul_right_cancel₀ hne (by simpa using hvj))
  refine ⟨v i, Subtype.ext ?_⟩; ext r; fin_cases i <;> fin_cases j <;> fin_cases r <;> simp_all [e]

private lemma fixedSubspace_finrank_eq_one_counterexample {k₀ : ℝ}
    (hk₀ : spectralDet counterexampleU k₀ = 0) :
    Module.finrank ℂ (fixedSubspace (counterexampleU k₀)) = 1 := by
  rw [counterexampleU_def]
  rcases (spectralDet_counterexampleU_eq_zero_iff k₀).mp hk₀ with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · refine finrank_fixedSubspace_diagonal_single (by decide : (0 : Fin 2) ≠ 1)
      (by simpa using (exp_I_theta1_eq_one_iff _).mpr ⟨n, rfl⟩) fun h ↦
        ((exp_I_theta2_eq_one_iff _).mp (by simpa using h)).elim fun m hm ↦
          counterexamplePsi1_ne_counterexamplePsi2 n m hm
  · refine finrank_fixedSubspace_diagonal_single (by decide : (1 : Fin 2) ≠ 0)
      (by simpa using (exp_I_theta2_eq_one_iff _).mpr ⟨n, rfl⟩) fun h ↦
        ((exp_I_theta1_eq_one_iff _).mp (by simpa using h)).elim fun m hm ↦
          counterexamplePsi1_ne_counterexamplePsi2 m n hm.symm

private lemma rayleigh_and_speed_at_zero {k₀ : ℝ} (hk₀ : spectralDet counterexampleU k₀ = 0)
    (i : Fin 2) (hi : (counterexampleU k₀).toEuclideanLin (EuclideanSpace.single i 1) =
      EuclideanSpace.single i 1)
    {c : ℂ} (hc : (deriv counterexampleU k₀).toEuclideanLin (EuclideanSpace.single i 1) =
      c • EuclideanSpace.single i 1) :
    fixedRayleigh (counterexampleU k₀) (counterexampleA k₀) = (if i = 0 then 1 else -1) ∧
      eigenvalueSpeed counterexampleU k₀ = c := by
  have hfin := fixedSubspace_finrank_eq_one_counterexample hk₀
  have hnorm : ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
    simp [PiLp.norm_single]
  refine ⟨?_, ?_⟩
  · rw [fixedRayleigh_eq_inner_of_finrank_eq_one hfin hi hnorm, counterexampleA_def,
      toEuclideanLin_diagonal_single]
    fin_cases i <;> simp [inner_self_eq_norm_sq_to_K]
  · rw [eigenvalueSpeed_eq_inner_of_finrank_eq_one hfin hi hnorm, hc, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hnorm]; norm_num

theorem rayleigh_and_speed_at_psi1 (n : ℤ) :
    let k₀ := counterexamplePsi1 (2 * Real.pi * (n : ℝ))
    fixedRayleigh (counterexampleU k₀) (counterexampleA k₀) = 1 ∧
      eigenvalueSpeed counterexampleU k₀ =
        Complex.I * ((deriv counterexampleTheta1 k₀ : ℝ) : ℂ) := by
  intro k₀; have h1 := (exp_I_theta1_eq_one_iff k₀).mpr ⟨n, rfl⟩
  simpa using rayleigh_and_speed_at_zero
    ((spectralDet_counterexampleU_eq_zero_iff k₀).mpr (Or.inl ⟨n, rfl⟩)) 0
    (by rw [counterexampleU_def, toEuclideanLin_diagonal_single]; simp [h1])
    (by rw [deriv_counterexampleU k₀, toEuclideanLin_diagonal_single]; simp [h1])

theorem rayleigh_and_speed_at_psi2 (n : ℤ) :
    let k₀ := counterexamplePsi2 (2 * Real.pi * (n : ℝ))
    fixedRayleigh (counterexampleU k₀) (counterexampleA k₀) = -1 ∧
      eigenvalueSpeed counterexampleU k₀ =
        Complex.I * ((deriv counterexampleTheta2 k₀ : ℝ) : ℂ) := by
  intro k₀; have h2 := (exp_I_theta2_eq_one_iff k₀).mpr ⟨n, rfl⟩
  simpa using rayleigh_and_speed_at_zero
    ((spectralDet_counterexampleU_eq_zero_iff k₀).mpr (Or.inr ⟨n, rfl⟩)) 1
    (by rw [counterexampleU_def, toEuclideanLin_diagonal_single]; simp [h2])
    (by rw [deriv_counterexampleU k₀, toEuclideanLin_diagonal_single]; simp [h2])

/-- Both eigenvalue branches of `counterexampleU` have nonzero speed everywhere on `ℝ`, and
`eigenvalueSpeed counterexampleU k₀` is nonzero at every zero `k₀`. -/
theorem eigenvalue_speed_ne_zero_counterexampleU :
    (∀ k : ℝ,
        deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (counterexampleTheta1 t : ℂ))) k ≠ 0 ∧
          deriv (fun t : ℝ ↦ Complex.exp (Complex.I * (counterexampleTheta2 t : ℂ))) k ≠ 0) ∧
      ∀ k₀ : ℝ, spectralDet counterexampleU k₀ = 0 → eigenvalueSpeed counterexampleU k₀ ≠ 0 := by
  refine ⟨fun k ↦ ⟨?_, ?_⟩, fun k₀ hk₀ ↦ ?_⟩
  · rw [(hasDerivAt_exp_I_comp k (hasDerivAt_counterexampleTheta1 k).differentiableAt).deriv]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (deriv_counterexampleTheta1_pos k).ne')) (Complex.exp_ne_zero _)
  · rw [(hasDerivAt_exp_I_comp k (hasDerivAt_counterexampleTheta2 k).differentiableAt).deriv]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (deriv_counterexampleTheta2_pos k).ne')) (Complex.exp_ne_zero _)
  · rcases (spectralDet_counterexampleU_eq_zero_iff k₀).mp hk₀ with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [(rayleigh_and_speed_at_psi1 n).2]
      exact mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (deriv_counterexampleTheta1_pos _).ne')
    · rw [(rayleigh_and_speed_at_psi2 n).2]
      exact mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (deriv_counterexampleTheta2_pos _).ne')

/-- At every zero `k₀` of `det(counterexampleU k - I)`, the projection-based Rayleigh quotient
equals the unit-eigenvector Rayleigh quotient for every unit `1`-eigenvector `v`. -/
theorem rhsPointMass_coeff_eq_eigenvector_rayleigh {k₀ : ℝ}
    (hk₀ : spectralDet counterexampleU k₀ = 0) {v : EuclideanSpace ℂ (Fin 2)}
    (hv : (counterexampleU k₀).toEuclideanLin v = v) (hvn : ‖v‖ = 1) :
    fixedRayleigh (counterexampleU k₀) (counterexampleA k₀) /
        (‖eigenvalueSpeed counterexampleU k₀‖ : ℂ) =
      ⟪v, (counterexampleA k₀).toEuclideanLin v⟫_ℂ /
        (‖⟪v, (deriv counterexampleU k₀).toEuclideanLin v⟫_ℂ‖ : ℂ) := by
  have hfin := fixedSubspace_finrank_eq_one_counterexample hk₀
  rw [fixedRayleigh_eq_inner_of_finrank_eq_one hfin hv hvn,
    eigenvalueSpeed_eq_inner_of_finrank_eq_one hfin hv hvn]

end MatrixCounterexample

end Papers.arxiv_2505_14947

end

end
