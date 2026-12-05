module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Gourab Kumar Sar, Timoteo
   Carletti, Dibakar Ghosh, "A Two-Dimensional Swarmalator Model with Higher-Order
   Interactions", arXiv:2504.16599, https://arxiv.org/abs/2504.16599, DOI:
   https://doi.org/10.1137/24m1707912. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Papers.arxiv_2504_16599.Model

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Identical Swarmalators: Co-Moving Frame, Async Continuum Limit, Sync Spectrum, and Coherent State

Formalization of Section 3 (co-moving frame reduction), Section 3.2.1 (continuum limit analysis
of the async state), Section 3.2.2 (linear stability and spectrum of single-cluster and
$\pi$-cluster sync states), and Section 3.2.5 (spatially coherent state and source erratum) of
Anwar–Sar–Carletti–Ghosh (`arXiv:2504.16599`).

## Main declarations

- **Co-moving frame (Section 3, intro)**: `Papers.arxiv_2504_16599.isSolution_const_drift_iff`.
- **Async continuum limit (Section 3.2.1)**: `Papers.arxiv_2504_16599.torusIntegral`,
  `uniformTorusDensity`, `continuumWPlus`, `continuumWMinus`, `continuumZPlus`, `continuumZMinus`,
  `continuumVelX`, `continuumVelY`, `continuumVelTheta`, `linearizedContinuumAsyncOp`,
  `IsContinuumAsyncStable`, `isContinuumAsyncStable_iff`.
- **Sync and $\pi$-cluster spectrum (Section 3.2.2)**:
  `Papers.arxiv_2504_16599.piClusterSyncConfig`, `isEquilibrium_piClusterSync`,
  `isFullSyncOrderParams_piClusterSync`, `fderiv_vectorField_piClusterSync_eq_zero`,
  `fderiv_vectorField_piClusterSync`, `charpoly_fderiv_vectorField_piClusterSync`,
  `syncTransverseSubspace`, `IsSyncTransverselyStable`, `isSyncTransverselyStable_iff`,
  `isSyncTransverselyStable_of_repulsive_pairwise`.
- **Spatially coherent state & erratum (Section 3.2.5)**:
  `Papers.arxiv_2504_16599.rainbowSPlus_piCluster_spatial`, `spatiallyCoherent_kuramoto_iff`,
  `spatiallyCoherent_equilibrium_iff_complex`, `spatiallyCoherent_equilibrium_of_complex_eq_zero`,
  `spatiallyCoherent_equilibrium_iff_of_R2_lt_one`,
  `spatiallyCoherent_aligned_iff`, `exists_spatiallyCoherent_erratum_counterexample`.

## Source correspondence

- Section 3, intro: `isSolution_const_drift_iff`.
- Section 3.2.1: `torusIntegral`, `uniformTorusDensity`, `integral_uniformTorusDensity_eq_one`,
  `continuumWPlus`..`continuumZMinus`, `continuumWPlus_uniformTorusDensity`..
  `continuumZMinus_uniformTorusDensity`, `continuumVelX_uniformTorusDensity`..
  `continuumVelTheta_uniformTorusDensity`, `linearizedContinuumAsyncOp`,
  `linearizedContinuumAsyncOp_k2_indep`, `linearizedContinuumAsyncOp_eigen_rainbow`,
  `linearizedContinuumAsyncOp_kernel`, `IsContinuumAsyncStable`, `isContinuumAsyncStable_iff`.
- Section 3.2.2: `piClusterSyncConfig`, `isEquilibrium_piClusterSync`,
  `isFullSyncOrderParams_piClusterSync`, `fderiv_vectorField_piClusterSync_eq_zero`,
  `fderiv_vectorField_piClusterSync`, `charpoly_fderiv_vectorField_piClusterSync`,
  `syncTransverseSubspace`, `IsSyncTransverselyStable`, `isSyncTransverselyStable_iff`,
  `isSyncTransverselyStable_one`, `isSyncTransverselyStable_of_repulsive_pairwise`.
- Section 3.2.5: `rainbowSPlus_piCluster_spatial`, `spatiallyCoherent_kuramoto_iff`,
  `spatiallyCoherent_equilibrium_iff_complex`, `spatiallyCoherent_equilibrium_of_complex_eq_zero`,
  `spatiallyCoherent_equilibrium_iff_of_R2_lt_one`, `spatiallyCoherent_aligned_iff`,
  `exists_spatiallyCoherent_erratum_counterexample`.

## Formalization Notes

- Section 3.2.5 claims that the phase fixed-point condition `(2 K₁ / N) ∑_j sin(θ_j - θ_i) +
  (2 K₂ / N²) ∑_{j,k} sin(2 θ_j - θ_k - θ_i) = 0` simplifies to `K₁ + K₂ R₂ = 0`. In fact it is
  equivalent to `((K₁ Z₁ + K₂ Z₂ * star Z₁) * exp(-I * θ_i)).im = 0` for all `i`, which for
  `R₂ < 1` (more generally whenever `∃ i₁ i₂, sin (θ i₁ - θ i₂) ≠ 0`) is equivalent to
  `K₁ Z₁ + K₂ Z₂ * star Z₁ = 0`. When `Z₁ = 0`, any configuration satisfies `velTheta = 0`
  regardless of `K₁ + K₂ R₂`. `exists_spatiallyCoherent_erratum_counterexample` constructs
  `θ = ![0, π/3, π, 4π/3]` on `Fin 4` with `0 < R₂ < 1`, `Z₁ = 0`,
  `IsEquilibrium 1 1 1 0 0 0 0 0 θ`, and `1 + 1 * R₂ ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2504_16599

open Dynamics

/-! ### 1. Co-Moving Frame Reduction for Identical Swarmalators -/

section CoMovingFrame

private lemma hasDerivAt_sub_const_mul_iff {N : ℕ} (f : ℝ → Fin N → ℝ) (c t : ℝ)
    (df : Fin N → ℝ) :
    HasDerivAt (fun s ↦ fun i ↦ f s i - c * s) (fun i ↦ df i - c) t ↔ HasDerivAt f df t := by
  rw [hasDerivAt_pi, hasDerivAt_pi]
  refine forall_congr' fun i ↦ ?_
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa only [mul_comm] using hasDerivAt_mul_const c
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadd := h.add hlin; simpa [Pi.add_def, sub_add_cancel] using hadd
  · simpa [Pi.sub_def] using h.sub hlin

/-- Exact co-moving frame reduction for identical swarmalators: trajectories `(x, y, θ)` solve
the ODE with uniform free velocities `(u₀, v₀)` and frequency `ω₀` if and only if the co-moving
trajectories `(x - u₀ t, y - v₀ t, θ - ω₀ t)` solve the zero-drift system. -/
theorem isSolution_const_drift_iff {N : ℕ} (J K₁ K₂ u₀ v₀ ω₀ : ℝ) (x y θ : ℝ → Fin N → ℝ) :
    IsSolution J K₁ K₂ (fun _ ↦ u₀) (fun _ ↦ v₀) (fun _ ↦ ω₀) x y θ ↔
      IsSolution J K₁ K₂ 0 0 0 (fun t i ↦ x t i - u₀ * t) (fun t i ↦ y t i - v₀ * t)
        (fun t i ↦ θ t i - ω₀ * t) := by
  simp only [isSolution_iff]
  refine forall_congr' fun t ↦ ?_
  have hvx : velX J 0 (fun i ↦ x t i - u₀ * t) (fun i ↦ θ t i - ω₀ * t) =
      fun i ↦ velX J (fun _ ↦ u₀) (x t) (θ t) i - u₀ := by
    ext i
    rw [show (fun i ↦ x t i - u₀ * t) = fun i ↦ x t i + (-(u₀ * t)) by ext; ring,
      show (fun i ↦ θ t i - ω₀ * t) = fun i ↦ θ t i + (-(ω₀ * t)) by ext; ring,
      velX_add_const, velX_def, velX_def]
    simp only [Pi.zero_apply, zero_add]; ring
  have hvy : velY J 0 (fun i ↦ y t i - v₀ * t) (fun i ↦ θ t i - ω₀ * t) =
      fun i ↦ velY J (fun _ ↦ v₀) (y t) (θ t) i - v₀ := by
    ext i
    rw [show (fun i ↦ y t i - v₀ * t) = fun i ↦ y t i + (-(v₀ * t)) by ext; ring,
      show (fun i ↦ θ t i - ω₀ * t) = fun i ↦ θ t i + (-(ω₀ * t)) by ext; ring,
      velY_add_const, velY_def, velY_def]
    simp only [Pi.zero_apply, zero_add]; ring
  have hvθ : velTheta K₁ K₂ 0 (fun i ↦ x t i - u₀ * t) (fun i ↦ y t i - v₀ * t)
      (fun i ↦ θ t i - ω₀ * t) =
      fun i ↦ velTheta K₁ K₂ (fun _ ↦ ω₀) (x t) (y t) (θ t) i - ω₀ := by
    ext i
    rw [show (fun i ↦ x t i - u₀ * t) = fun i ↦ x t i + (-(u₀ * t)) by ext; ring,
      show (fun i ↦ y t i - v₀ * t) = fun i ↦ y t i + (-(v₀ * t)) by ext; ring,
      show (fun i ↦ θ t i - ω₀ * t) = fun i ↦ θ t i + (-(ω₀ * t)) by ext; ring,
      velTheta_add_const, velTheta_def, velTheta_def]
    simp only [Pi.zero_apply, zero_add]; ring
  rw [hvx, hvy, hvθ, hasDerivAt_sub_const_mul_iff x u₀ t,
    hasDerivAt_sub_const_mul_iff y v₀ t, hasDerivAt_sub_const_mul_iff θ ω₀ t]

end CoMovingFrame

/-! ### 2. Continuum Limit Analysis of the Async State -/

section ContinuumAsync

/-- Three-dimensional torus integral over `[0, 2π]³`. -/
noncomputable def torusIntegral (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f x y θ

/-- Complex-valued three-dimensional torus integral over `[0, 2π]³`. -/
noncomputable def torusIntegralC (f : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f x y θ

/-- Uniform incoherent probability density `(2π)⁻³` on `[0, 2π]³`. -/
noncomputable def uniformTorusDensity : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ (2 * Real.pi)⁻¹ ^ 3

/-- Continuum rainbow order parameter `W_m^+[ρ] = ∫∫∫ ρ(x, y, θ) e^{i m (x + θ)} dx dy dθ`. -/
noncomputable def continuumWPlus (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) : ℂ :=
  torusIntegralC (fun x y θ ↦ (ρ x y θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (x + θ : ℂ)))

/-- Continuum rainbow order parameter `W_m^-[ρ] = ∫∫∫ ρ(x, y, θ) e^{i m (x - θ)} dx dy dθ`. -/
noncomputable def continuumWMinus (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) : ℂ :=
  torusIntegralC (fun x y θ ↦ (ρ x y θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (x - θ : ℂ)))

/-- Continuum rainbow order parameter `Z_m^+[ρ] = ∫∫∫ ρ(x, y, θ) e^{i m (y + θ)} dx dy dθ`. -/
noncomputable def continuumZPlus (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) : ℂ :=
  torusIntegralC (fun x y θ ↦ (ρ x y θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (y + θ : ℂ)))

/-- Continuum rainbow order parameter `Z_m^-[ρ] = ∫∫∫ ρ(x, y, θ) e^{i m (y - θ)} dx dy dθ`. -/
noncomputable def continuumZMinus (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) : ℂ :=
  torusIntegralC (fun x y θ ↦ (ρ x y θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (y - θ : ℂ)))

/-- Definitional expansion of `torusIntegral`. -/
theorem torusIntegral_def (f : ℝ → ℝ → ℝ → ℝ) :
    torusIntegral f = ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f x y θ := rfl
/-- Definitional expansion of `torusIntegralC`. -/
theorem torusIntegralC_def (f : ℝ → ℝ → ℝ → ℂ) :
    torusIntegralC f = ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f x y θ := rfl
/-- Pointwise evaluation of `uniformTorusDensity`. -/
@[simp, grind =] theorem uniformTorusDensity_def (x y θ : ℝ) :
    uniformTorusDensity x y θ = (2 * Real.pi)⁻¹ ^ 3 := rfl
/-- Definitional expansion of `continuumWPlus`. -/
theorem continuumWPlus_def (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) : continuumWPlus m ρ = torusIntegralC
    (fun x y θ ↦ (ρ x y θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (x + θ : ℂ))) := rfl
/-- Definitional expansion of `continuumWMinus`. -/
theorem continuumWMinus_def (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) : continuumWMinus m ρ = torusIntegralC
    (fun x y θ ↦ (ρ x y θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (x - θ : ℂ))) := rfl
/-- Definitional expansion of `continuumZPlus`. -/
theorem continuumZPlus_def (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) : continuumZPlus m ρ = torusIntegralC
    (fun x y θ ↦ (ρ x y θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (y + θ : ℂ))) := rfl
/-- Definitional expansion of `continuumZMinus`. -/
theorem continuumZMinus_def (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) : continuumZMinus m ρ = torusIntegralC
    (fun x y θ ↦ (ρ x y θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (y - θ : ℂ))) := rfl

/-- Iterated `Dynamics.phaseAverage` equals the normalized torus integral. -/
theorem phaseAverage_torusIntegral (f : ℝ → ℝ → ℝ → ℝ) :
    Dynamics.phaseAverage (fun x ↦ Dynamics.phaseAverage (fun y ↦
        Dynamics.phaseAverage (fun θ ↦ f x y θ))) =
      (2 * Real.pi)⁻¹ ^ 3 * torusIntegral f := by
  simp only [Dynamics.phaseAverage_def, torusIntegral_def, intervalIntegral.integral_const_mul]
  ring

/-- The uniform incoherent density integrates to `1` over `[0, 2π]³`. -/
theorem integral_uniformTorusDensity_eq_one : torusIntegral uniformTorusDensity = 1 := by
  simp only [torusIntegral_def, uniformTorusDensity, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private lemma continuumWPlus_eq_lin (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) :
    continuumWPlus m ρ = torusIntegralC (fun x y θ ↦ (ρ x y θ : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * ((1 : ℤ) * x + (0 : ℤ) * y + (1 : ℤ) * θ))) := by
  rw [continuumWPlus_def]; congr 1; funext x y θ; congr 2; push_cast; ring

private lemma continuumWMinus_eq_lin (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) :
    continuumWMinus m ρ = torusIntegralC (fun x y θ ↦ (ρ x y θ : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * ((1 : ℤ) * x + (0 : ℤ) * y + (-1 : ℤ) * θ))) := by
  rw [continuumWMinus_def]; congr 1; funext x y θ; congr 2; push_cast; ring

private lemma continuumZPlus_eq_lin (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) :
    continuumZPlus m ρ = torusIntegralC (fun x y θ ↦ (ρ x y θ : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * ((0 : ℤ) * x + (1 : ℤ) * y + (1 : ℤ) * θ))) := by
  rw [continuumZPlus_def]; congr 1; funext x y θ; congr 2; push_cast; ring

private lemma continuumZMinus_eq_lin (m : ℕ) (ρ : ℝ → ℝ → ℝ → ℝ) :
    continuumZMinus m ρ = torusIntegralC (fun x y θ ↦ (ρ x y θ : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * ((0 : ℤ) * x + (1 : ℤ) * y + (-1 : ℤ) * θ))) := by
  rw [continuumZMinus_def]; congr 1; funext x y θ; congr 2; push_cast; ring

private lemma integral_exp_I_int_mul (a : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((a : ℂ) * (θ : ℂ))) =
      if a = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp
  · have ha0 : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr ha)
    simp_rw [← mul_assoc]
    rw [integral_exp_mul_complex ha0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show Complex.I * (a : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (a : ℤ) * (2 * Real.pi * Complex.I)
        by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

private lemma integral_exp_I_linear_eq_zero {m : ℕ} (hm : 1 ≤ m) {c : ℤ} (hc : c ≠ 0)
    (α k : ℂ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      k * Complex.exp (Complex.I * (m : ℂ) * (α + (c : ℂ) * (t : ℂ))) = 0 := by
  have heq : ∀ t : ℝ, k * Complex.exp (Complex.I * (m : ℂ) * (α + (c : ℂ) * (t : ℂ))) =
      (k * Complex.exp (Complex.I * (m : ℂ) * α)) *
        Complex.exp (Complex.I * ((((m : ℤ) * c : ℤ) : ℂ) * (t : ℂ))) := fun t ↦ by
    rw [mul_assoc k, ← Complex.exp_add]; congr 1
    simp only [Int.cast_mul, Int.cast_natCast]; ring_nf
  have hmc : (m : ℤ) * c ≠ 0 := mul_ne_zero (by omega) hc
  simp_rw [heq, intervalIntegral.integral_const_mul, integral_exp_I_int_mul]; simp [hmc]

private lemma torusIntegralC_uniform_linear_eq_zero {m : ℕ} (hm : 1 ≤ m) (a b c : ℤ)
    (hc : c ≠ 0) :
    torusIntegralC (fun x y θ ↦ (uniformTorusDensity x y θ : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ))) = 0 := by
  simp only [torusIntegralC_def, uniformTorusDensity_def]
  have hθ : ∀ x y : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), (((2 * Real.pi)⁻¹ ^ 3 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ)) = 0 :=
    fun x y ↦ integral_exp_I_linear_eq_zero hm hc ((a : ℂ) * x + (b : ℂ) * y) _
  simp_rw [hθ, intervalIntegral.integral_zero]

/-- Vanishing of `continuumWPlus` on `uniformTorusDensity` for all `m ≥ 1`. -/
@[simp] theorem continuumWPlus_uniformTorusDensity {m : ℕ} (hm : 1 ≤ m) :
    continuumWPlus m uniformTorusDensity = 0 := by
  rw [continuumWPlus_eq_lin]; exact torusIntegralC_uniform_linear_eq_zero hm 1 0 1 (by omega)
/-- Vanishing of `continuumWMinus` on `uniformTorusDensity` for all `m ≥ 1`. -/
@[simp] theorem continuumWMinus_uniformTorusDensity {m : ℕ} (hm : 1 ≤ m) :
    continuumWMinus m uniformTorusDensity = 0 := by
  rw [continuumWMinus_eq_lin]; exact torusIntegralC_uniform_linear_eq_zero hm 1 0 (-1) (by omega)
/-- Vanishing of `continuumZPlus` on `uniformTorusDensity` for all `m ≥ 1`. -/
@[simp] theorem continuumZPlus_uniformTorusDensity {m : ℕ} (hm : 1 ≤ m) :
    continuumZPlus m uniformTorusDensity = 0 := by
  rw [continuumZPlus_eq_lin]; exact torusIntegralC_uniform_linear_eq_zero hm 0 1 1 (by omega)
/-- Vanishing of `continuumZMinus` on `uniformTorusDensity` for all `m ≥ 1`. -/
@[simp] theorem continuumZMinus_uniformTorusDensity {m : ℕ} (hm : 1 ≤ m) :
    continuumZMinus m uniformTorusDensity = 0 := by
  rw [continuumZMinus_eq_lin]; exact torusIntegralC_uniform_linear_eq_zero hm 0 1 (-1) (by omega)

/-- Continuum spatial $x$-velocity generated by density `ρ`. -/
noncomputable def continuumVelX (J : ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) (x θ : ℝ) : ℝ := (J / 2) *
  ((continuumWPlus 1 ρ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).im +
   (continuumWMinus 1 ρ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).im)

/-- Continuum spatial $y$-velocity generated by density `ρ`. -/
noncomputable def continuumVelY (J : ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) (y θ : ℝ) : ℝ := (J / 2) *
  ((continuumZPlus 1 ρ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).im +
   (continuumZMinus 1 ρ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).im)

/-- Continuum phase velocity generated by density `ρ`. -/
noncomputable def continuumVelTheta (K₁ K₂ : ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) (x y θ : ℝ) : ℝ :=
  (K₁ / 2) *
    ((continuumWPlus 1 ρ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).im -
     (continuumWMinus 1 ρ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).im +
     (continuumZPlus 1 ρ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).im -
     (continuumZMinus 1 ρ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).im) +
  (K₂ / 2) *
    ((continuumWPlus 2 ρ * star (continuumWPlus 1 ρ) *
        Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).im -
     (continuumWMinus 2 ρ * star (continuumWMinus 1 ρ) *
        Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).im +
     (continuumZPlus 2 ρ * star (continuumZPlus 1 ρ) *
        Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).im -
     (continuumZMinus 2 ρ * star (continuumZMinus 1 ρ) *
        Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).im)

/-- Definitional expansion of `continuumVelX`. -/
theorem continuumVelX_def (J : ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) (x θ : ℝ) :
    continuumVelX J ρ x θ = (J / 2) *
      ((continuumWPlus 1 ρ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).im +
       (continuumWMinus 1 ρ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).im) := rfl
/-- Definitional expansion of `continuumVelY`. -/
theorem continuumVelY_def (J : ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) (y θ : ℝ) :
    continuumVelY J ρ y θ = (J / 2) *
      ((continuumZPlus 1 ρ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).im +
       (continuumZMinus 1 ρ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).im) := rfl
/-- Definitional expansion of `continuumVelTheta`. -/
theorem continuumVelTheta_def (K₁ K₂ : ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) (x y θ : ℝ) :
    continuumVelTheta K₁ K₂ ρ x y θ = (K₁ / 2) *
      ((continuumWPlus 1 ρ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).im -
       (continuumWMinus 1 ρ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).im +
       (continuumZPlus 1 ρ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).im -
       (continuumZMinus 1 ρ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).im) +
      (K₂ / 2) *
      ((continuumWPlus 2 ρ * star (continuumWPlus 1 ρ) *
          Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).im -
       (continuumWMinus 2 ρ * star (continuumWMinus 1 ρ) *
          Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).im +
       (continuumZPlus 2 ρ * star (continuumZPlus 1 ρ) *
          Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).im -
       (continuumZMinus 2 ρ * star (continuumZMinus 1 ρ) *
          Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).im) := rfl

/-- The continuum $x$-velocity vanishes on `uniformTorusDensity`. -/
@[simp, grind =] theorem continuumVelX_uniformTorusDensity (J x θ : ℝ) :
    continuumVelX J uniformTorusDensity x θ = 0 := by
  simp [continuumVelX_def, continuumWPlus_uniformTorusDensity, continuumWMinus_uniformTorusDensity]
/-- The continuum $y$-velocity vanishes on `uniformTorusDensity`. -/
@[simp, grind =] theorem continuumVelY_uniformTorusDensity (J y θ : ℝ) :
    continuumVelY J uniformTorusDensity y θ = 0 := by
  simp [continuumVelY_def, continuumZPlus_uniformTorusDensity, continuumZMinus_uniformTorusDensity]
/-- The continuum phase velocity vanishes on `uniformTorusDensity`. -/
@[simp, grind =] theorem continuumVelTheta_uniformTorusDensity (K₁ K₂ x y θ : ℝ) :
    continuumVelTheta K₁ K₂ uniformTorusDensity x y θ = 0 := by
  simp [continuumVelTheta_def, continuumWPlus_uniformTorusDensity,
    continuumWMinus_uniformTorusDensity, continuumZPlus_uniformTorusDensity,
    continuumZMinus_uniformTorusDensity]

private lemma intervalIntegral_add_left_eq_of_eq_zero {f g : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hf0 : ∫ t in a..b, f t = 0) (ε : ℝ) :
    ∫ t in a..b, (f t + (ε : ℂ) * g t) = (ε : ℂ) * ∫ t in a..b, g t := by
  by_cases hε : ε = 0
  · subst hε; simp [hf0]
  · by_cases hg : IntervalIntegrable g MeasureTheory.volume a b
    · rw [intervalIntegral.integral_add hf (hg.const_mul (ε : ℂ)), hf0, zero_add,
        intervalIntegral.integral_const_mul]
    · have hnot : ¬ IntervalIntegrable (fun t ↦ f t + (ε : ℂ) * g t) MeasureTheory.volume a b := by
        intro hsum
        have h1 : IntervalIntegrable (fun t ↦ (ε : ℂ) * g t) MeasureTheory.volume a b := by
          simpa using hsum.sub hf
        have h2 : IntervalIntegrable g MeasureTheory.volume a b := by
          have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
          simpa [hεc] using h1.const_mul (ε : ℂ)⁻¹
        exact hg h2
      rw [intervalIntegral.integral_undef hg, intervalIntegral.integral_undef hnot, mul_zero]

private lemma torusIntegralC_perturb_linear {m : ℕ} (hm : 1 ≤ m) (a b c : ℤ) (hc : c ≠ 0)
    (η : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) :
    torusIntegralC (fun x y θ ↦ ((uniformTorusDensity x y θ + ε * η x y θ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ))) =
      (ε : ℂ) * torusIntegralC (fun x y θ ↦ (η x y θ : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ))) := by
  simp only [torusIntegralC_def]
  have hθ : ∀ x y : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((uniformTorusDensity x y θ + ε * η x y θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ)) =
      (ε : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (η x y θ : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ)) := by
    intro x y
    have hsplit : (fun θ : ℝ ↦ ((uniformTorusDensity x y θ + ε * η x y θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ))) =
        fun θ : ℝ ↦ ((2 * Real.pi : ℂ)⁻¹ ^ 3 *
          Complex.exp (Complex.I * (m : ℂ) * ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ))) +
          (ε : ℂ) * ((η x y θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) *
            ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ))) := by
      ext θ; rw [uniformTorusDensity_def]; push_cast; ring
    rw [hsplit]
    refine intervalIntegral_add_left_eq_of_eq_zero
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ ε
    exact integral_exp_I_linear_eq_zero hm hc ((a : ℂ) * x + (b : ℂ) * y) _
  simp_rw [hθ, intervalIntegral.integral_const_mul]

private lemma continuum_orderParams_perturb {m : ℕ} (hm : 1 ≤ m) (η : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) :
    let ρ' : ℝ → ℝ → ℝ → ℝ := fun x y θ ↦ uniformTorusDensity x y θ + ε * η x y θ
    continuumWPlus m ρ' = (ε : ℂ) * continuumWPlus m η ∧
    continuumWMinus m ρ' = (ε : ℂ) * continuumWMinus m η ∧
    continuumZPlus m ρ' = (ε : ℂ) * continuumZPlus m η ∧
    continuumZMinus m ρ' = (ε : ℂ) * continuumZMinus m η := by
  dsimp only
  rw [continuumWPlus_eq_lin, continuumWPlus_eq_lin, continuumWMinus_eq_lin, continuumWMinus_eq_lin,
    continuumZPlus_eq_lin, continuumZPlus_eq_lin, continuumZMinus_eq_lin, continuumZMinus_eq_lin]
  exact ⟨torusIntegralC_perturb_linear hm 1 0 1 (by omega) η ε,
    torusIntegralC_perturb_linear hm 1 0 (-1) (by omega) η ε,
    torusIntegralC_perturb_linear hm 0 1 1 (by omega) η ε,
    torusIntegralC_perturb_linear hm 0 1 (-1) (by omega) η ε⟩

private lemma im_mul_exp_neg_I_eq (W : ℂ) (u : ℝ) :
    (W * Complex.exp (-Complex.I * (u : ℂ))).im = W.im * Real.cos u - W.re * Real.sin u := by
  rw [show -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg]; ring

private lemma re_mul_exp_neg_I_eq (W : ℂ) (u : ℝ) :
    (W * Complex.exp (-Complex.I * (u : ℂ))).re = W.re * Real.cos u + W.im * Real.sin u := by
  rw [show -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg]; ring

private lemma hasDerivAt_im_exp_add (W : ℂ) (a s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (W * Complex.exp (-Complex.I * ((t + a : ℝ) : ℂ))).im)
      (-(W * Complex.exp (-Complex.I * ((s + a : ℝ) : ℂ))).re) s := by
  simp_rw [im_mul_exp_neg_I_eq, re_mul_exp_neg_I_eq]
  have ha : HasDerivAt (fun t : ℝ ↦ t + a) 1 s := (hasDerivAt_id' s).add_const a
  exact (((HasDerivAt.cos ha).const_mul W.im).sub
    ((HasDerivAt.sin ha).const_mul W.re)).congr_deriv (by ring)

private lemma hasDerivAt_im_exp_sub_right (W : ℂ) (a s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (W * Complex.exp (-Complex.I * ((a - t : ℝ) : ℂ))).im)
      ((W * Complex.exp (-Complex.I * ((a - s : ℝ) : ℂ))).re) s := by
  simp_rw [im_mul_exp_neg_I_eq, re_mul_exp_neg_I_eq]
  have ha : HasDerivAt (fun t : ℝ ↦ a - t) (-1) s := (hasDerivAt_id' s).const_sub a
  exact (((HasDerivAt.cos ha).const_mul W.im).sub
    ((HasDerivAt.sin ha).const_mul W.re)).congr_deriv (by ring)

/-- Divergence of the continuum velocity field `∇ · v[ρ]` at `(x, y, θ)`. -/
noncomputable def continuumVelDiv (J K₁ K₂ : ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) (x y θ : ℝ) : ℝ :=
  deriv (fun s ↦ continuumVelX J ρ s θ) x + deriv (fun s ↦ continuumVelY J ρ s θ) y +
  deriv (fun s ↦ continuumVelTheta K₁ K₂ ρ x y s) θ

/-- Definitional expansion of `continuumVelDiv`. -/
theorem continuumVelDiv_def (J K₁ K₂ : ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) (x y θ : ℝ) :
    continuumVelDiv J K₁ K₂ ρ x y θ = deriv (fun s ↦ continuumVelX J ρ s θ) x +
      deriv (fun s ↦ continuumVelY J ρ s θ) y +
      deriv (fun s ↦ continuumVelTheta K₁ K₂ ρ x y s) θ := rfl

/-- Closed-form expression for `continuumVelDiv` in terms of `continuumWPlus`..`continuumZMinus`. -/
theorem continuumVelDiv_eq (J K₁ K₂ : ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) (x y θ : ℝ) :
    continuumVelDiv J K₁ K₂ ρ x y θ = -((J + K₁) / 2) *
      ((continuumWPlus 1 ρ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
       (continuumWMinus 1 ρ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
       (continuumZPlus 1 ρ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
       (continuumZMinus 1 ρ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re) -
      (K₂ / 2) *
      ((continuumWPlus 2 ρ * star (continuumWPlus 1 ρ) *
          Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
       (continuumWMinus 2 ρ * star (continuumWMinus 1 ρ) *
          Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
       (continuumZPlus 2 ρ * star (continuumZPlus 1 ρ) *
          Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
       (continuumZMinus 2 ρ * star (continuumZMinus 1 ρ) *
          Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re) := by
  have hx : HasDerivAt (fun s ↦ continuumVelX J ρ s θ)
      (-(J / 2) * ((continuumWPlus 1 ρ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
        (continuumWMinus 1 ρ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re)) x := by
    have h1 := hasDerivAt_im_exp_add (continuumWPlus 1 ρ) θ x
    have h2 : HasDerivAt (fun t : ℝ ↦ (continuumWMinus 1 ρ *
        Complex.exp (-Complex.I * ((t - θ : ℝ) : ℂ))).im)
        (-(continuumWMinus 1 ρ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re) x := by
      simpa only [sub_eq_add_neg] using hasDerivAt_im_exp_add (continuumWMinus 1 ρ) (-θ) x
    exact ((h1.add h2).const_mul (J / 2)).congr_deriv (by ring)
  have hy : HasDerivAt (fun s ↦ continuumVelY J ρ s θ)
      (-(J / 2) * ((continuumZPlus 1 ρ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
        (continuumZMinus 1 ρ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re)) y := by
    have h1 := hasDerivAt_im_exp_add (continuumZPlus 1 ρ) θ y
    have h2 : HasDerivAt (fun t : ℝ ↦ (continuumZMinus 1 ρ *
        Complex.exp (-Complex.I * ((t - θ : ℝ) : ℂ))).im)
        (-(continuumZMinus 1 ρ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re) y := by
      simpa only [sub_eq_add_neg] using hasDerivAt_im_exp_add (continuumZMinus 1 ρ) (-θ) y
    exact ((h1.add h2).const_mul (J / 2)).congr_deriv (by ring)
  have hθ : HasDerivAt (fun s ↦ continuumVelTheta K₁ K₂ ρ x y s)
      (-(K₁ / 2) * ((continuumWPlus 1 ρ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
         (continuumWMinus 1 ρ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
         (continuumZPlus 1 ρ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
         (continuumZMinus 1 ρ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re) -
       (K₂ / 2) * ((continuumWPlus 2 ρ * star (continuumWPlus 1 ρ) *
           Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
         (continuumWMinus 2 ρ * star (continuumWMinus 1 ρ) *
           Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
         (continuumZPlus 2 ρ * star (continuumZPlus 1 ρ) *
           Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
         (continuumZMinus 2 ρ * star (continuumZMinus 1 ρ) *
           Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re)) θ := by
    have ha1 : HasDerivAt (fun s : ℝ ↦ (continuumWPlus 1 ρ *
        Complex.exp (-Complex.I * ((x + s : ℝ) : ℂ))).im)
        (-(continuumWPlus 1 ρ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re) θ := by
      simpa only [add_comm] using hasDerivAt_im_exp_add (continuumWPlus 1 ρ) x θ
    have ha3 : HasDerivAt (fun s : ℝ ↦ (continuumZPlus 1 ρ *
        Complex.exp (-Complex.I * ((y + s : ℝ) : ℂ))).im)
        (-(continuumZPlus 1 ρ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re) θ := by
      simpa only [add_comm] using hasDerivAt_im_exp_add (continuumZPlus 1 ρ) y θ
    have hb1 : HasDerivAt (fun s : ℝ ↦ (continuumWPlus 2 ρ * star (continuumWPlus 1 ρ) *
        Complex.exp (-Complex.I * ((x + s : ℝ) : ℂ))).im)
        (-(continuumWPlus 2 ρ * star (continuumWPlus 1 ρ) *
          Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re) θ := by
      simpa only [add_comm] using hasDerivAt_im_exp_add
        (continuumWPlus 2 ρ * star (continuumWPlus 1 ρ)) x θ
    have hb3 : HasDerivAt (fun s : ℝ ↦ (continuumZPlus 2 ρ * star (continuumZPlus 1 ρ) *
        Complex.exp (-Complex.I * ((y + s : ℝ) : ℂ))).im)
        (-(continuumZPlus 2 ρ * star (continuumZPlus 1 ρ) *
          Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re) θ := by
      simpa only [add_comm] using hasDerivAt_im_exp_add
        (continuumZPlus 2 ρ * star (continuumZPlus 1 ρ)) y θ
    exact (((((ha1.sub (hasDerivAt_im_exp_sub_right (continuumWMinus 1 ρ) x θ)).add ha3).sub
        (hasDerivAt_im_exp_sub_right (continuumZMinus 1 ρ) y θ)).const_mul (K₁ / 2)).add
      ((((hb1.sub (hasDerivAt_im_exp_sub_right
            (continuumWMinus 2 ρ * star (continuumWMinus 1 ρ)) x θ)).add hb3).sub
        (hasDerivAt_im_exp_sub_right (continuumZMinus 2 ρ * star (continuumZMinus 1 ρ))
          y θ)).const_mul (K₂ / 2))).congr_deriv (by ring)
  rw [continuumVelDiv, hx.deriv, hy.deriv, hθ.deriv]; ring

/-- First-order linearized continuity operator around `uniformTorusDensity`:
`L(η) = ∂_ε|_{ε=0} (-ρ₀ ∇ · v[ρ₀ + ε η])`. -/
noncomputable def linearizedContinuumAsyncOp (J K₁ K₂ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ := fun x y θ ↦ deriv (fun ε : ℝ ↦ -(uniformTorusDensity x y θ) *
  continuumVelDiv J K₁ K₂ (fun a b c ↦ uniformTorusDensity a b c + ε * η a b c) x y θ) 0

/-- Definitional expansion of `linearizedContinuumAsyncOp`. -/
theorem linearizedContinuumAsyncOp_def (J K₁ K₂ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) (x y θ : ℝ) :
    linearizedContinuumAsyncOp J K₁ K₂ η x y θ = deriv (fun ε : ℝ ↦
      -(uniformTorusDensity x y θ) * continuumVelDiv J K₁ K₂
        (fun a b c ↦ uniformTorusDensity a b c + ε * η a b c) x y θ) 0 := rfl

/-- Exact closed form of `linearizedContinuumAsyncOp J K₁ K₂ η` on `[0, 2π]³`. -/
@[simp, grind =] theorem linearizedContinuumAsyncOp_apply (J K₁ K₂ : ℝ) (η : ℝ → ℝ → ℝ → ℝ)
    (x y θ : ℝ) :
    linearizedContinuumAsyncOp J K₁ K₂ η x y θ =
      (2 * Real.pi)⁻¹ ^ 3 * ((J + K₁) / 2) *
        ((continuumWPlus 1 η * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
         (continuumWMinus 1 η * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
         (continuumZPlus 1 η * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
         (continuumZMinus 1 η * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re) := by
  let A : ℝ := (2 * Real.pi)⁻¹ ^ 3 * ((J + K₁) / 2) *
    ((continuumWPlus 1 η * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
     (continuumWMinus 1 η * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
     (continuumZPlus 1 η * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
     (continuumZMinus 1 η * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re)
  let B : ℝ := (2 * Real.pi)⁻¹ ^ 3 * (K₂ / 2) *
    ((continuumWPlus 2 η * star (continuumWPlus 1 η) *
        Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
     (continuumWMinus 2 η * star (continuumWMinus 1 η) *
        Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
     (continuumZPlus 2 η * star (continuumZPlus 1 η) *
        Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
     (continuumZMinus 2 η * star (continuumZMinus 1 η) *
        Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re)
  have hfn : (fun ε : ℝ ↦ -(uniformTorusDensity x y θ) *
      continuumVelDiv J K₁ K₂ (fun a b c ↦ uniformTorusDensity a b c + ε * η a b c) x y θ) =
      fun ε : ℝ ↦ ε * A + ε ^ 2 * B := by
    ext ε
    obtain ⟨hw1, hw2, hz1, hz2⟩ := continuum_orderParams_perturb (by decide : 1 ≤ 1) η ε
    obtain ⟨hw1', hw2', hz1', hz2'⟩ := continuum_orderParams_perturb (by decide : 1 ≤ 2) η ε
    rw [continuumVelDiv_eq, uniformTorusDensity_def, hw1, hw2, hz1, hz2, hw1', hw2', hz1', hz2']
    have hlin : ∀ W e : ℂ, ((ε : ℂ) * W * e).re = ε * (W * e).re := fun W e ↦ by
      rw [mul_assoc, Complex.re_ofReal_mul]
    have hquad : ∀ W₂ W₁ e : ℂ, ((ε : ℂ) * W₂ * star ((ε : ℂ) * W₁) * e).re =
        ε ^ 2 * (W₂ * star W₁ * e).re := fun W₂ W₁ e ↦ by
      have hc : (ε : ℂ) * W₂ * star ((ε : ℂ) * W₁) * e =
          ((ε ^ 2 : ℝ) : ℂ) * (W₂ * star W₁ * e) := by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]; ring
      rw [hc, Complex.re_ofReal_mul]
    simp_rw [hlin, hquad]; simp only [A, B]; ring
  rw [linearizedContinuumAsyncOp, hfn]
  have hd : HasDerivAt (fun ε : ℝ ↦ ε * A + ε ^ 2 * B) A 0 := by
    have h1 := hasDerivAt_mul_const A (x := (0 : ℝ))
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const B
    have hsum := h1.add h2
    change HasDerivAt (fun ε : ℝ ↦ ε * A + ε ^ 2 * B) (A + 2 * (0 : ℝ) ^ (2 - 1) * B) 0 at hsum
    exact hsum.congr_deriv (by simp)
  exact hd.deriv

/-- Exact independence of `linearizedContinuumAsyncOp` from the higher-order coupling `K₂`. -/
@[simp] theorem linearizedContinuumAsyncOp_k2_indep (J K₁ K₂ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    linearizedContinuumAsyncOp J K₁ K₂ η = linearizedContinuumAsyncOp J K₁ 0 η := by
  ext x y θ; simp only [linearizedContinuumAsyncOp_apply]

/-- Orthogonal perturbations with vanishing first-harmonic rainbow moments lie in the kernel. -/
theorem linearizedContinuumAsyncOp_kernel (J K₁ K₂ : ℝ) {η : ℝ → ℝ → ℝ → ℝ}
    (hw1 : continuumWPlus 1 η = 0) (hw2 : continuumWMinus 1 η = 0)
    (hz1 : continuumZPlus 1 η = 0) (hz2 : continuumZMinus 1 η = 0) :
    linearizedContinuumAsyncOp J K₁ K₂ η = 0 := by
  ext x y θ; simp [linearizedContinuumAsyncOp_apply, hw1, hw2, hz1, hz2]

private lemma torus_sum_exp (M : ℕ) (c : Fin M → ℂ) (p q r : Fin M → ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin M, c k *
        Complex.exp (Complex.I * ((p k : ℂ) * x + (q k : ℂ) * y + (r k : ℂ) * θ))) =
      ∑ k : Fin M, c k *
        (if p k = 0 ∧ q k = 0 ∧ r k = 0 then ((2 * Real.pi : ℂ) ^ 3) else 0) := by
  have hθ : ∀ x y : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin M, c k *
        Complex.exp (Complex.I * ((p k : ℂ) * x + (q k : ℂ) * y + (r k : ℂ) * θ)) =
      ∑ k : Fin M, (c k * Complex.exp (Complex.I * ((p k : ℂ) * x)) *
        Complex.exp (Complex.I * ((q k : ℂ) * y))) *
        (if r k = 0 then (2 * Real.pi : ℂ) else 0) := fun x y ↦ by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : ∀ θ : ℝ, c k * Complex.exp (Complex.I *
        ((p k : ℂ) * x + (q k : ℂ) * y + (r k : ℂ) * θ)) = (c k * Complex.exp
        (Complex.I * ((p k : ℂ) * x)) * Complex.exp (Complex.I * ((q k : ℂ) * y))) *
        Complex.exp (Complex.I * ((r k : ℂ) * θ)) := fun θ ↦ by
      rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add]; ring
    simp_rw [heq, intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
  simp_rw [hθ]
  have hy : ∀ x : ℝ, ∫ y in (0 : ℝ)..(2 * Real.pi), ∑ k : Fin M, (c k * Complex.exp
        (Complex.I * ((p k : ℂ) * x)) * Complex.exp (Complex.I * ((q k : ℂ) * y))) *
        (if r k = 0 then (2 * Real.pi : ℂ) else 0) =
      ∑ k : Fin M, (c k * (if q k = 0 then (2 * Real.pi : ℂ) else 0) *
        (if r k = 0 then (2 * Real.pi : ℂ) else 0)) *
        Complex.exp (Complex.I * ((p k : ℂ) * x)) := fun x ↦ by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : ∀ y : ℝ, (c k * Complex.exp (Complex.I * ((p k : ℂ) * x)) *
        Complex.exp (Complex.I * ((q k : ℂ) * y))) *
        (if r k = 0 then (2 * Real.pi : ℂ) else 0) = (c k * Complex.exp
        (Complex.I * ((p k : ℂ) * x)) * (if r k = 0 then (2 * Real.pi : ℂ) else 0)) *
        Complex.exp (Complex.I * ((q k : ℂ) * y)) := fun y ↦ by ring
    simp_rw [heq, intervalIntegral.integral_const_mul, integral_exp_I_int_mul]; ring
  simp_rw [hy]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
  by_cases hp : p k = 0 <;> by_cases hq : q k = 0 <;> by_cases hr : r k = 0 <;>
    simp [hp, hq, hr, pow_three, mul_assoc]

private lemma ofReal_re_mul_exp (w : ℂ) (α : ℝ) :
    ((w * Complex.exp (-Complex.I * (α : ℂ))).re : ℂ) = 2⁻¹ *
      (w * Complex.exp (-Complex.I * (α : ℂ)) + star w * Complex.exp (Complex.I * (α : ℂ))) := by
  have hc : star (w * Complex.exp (-Complex.I * (α : ℂ))) =
      star w * Complex.exp (Complex.I * (α : ℂ)) := by
    rw [star_mul', Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
  rw [← hc, Complex.re_eq_add_conj]; simp only [Complex.star_def, div_eq_inv_mul]

private lemma re_mul_exp_pair (z : ℂ) (a b c u v w : ℤ) (x y θ : ℝ) :
    ((z * Complex.exp (-Complex.I * ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ))).re : ℂ) *
      Complex.exp (Complex.I * ((u : ℂ) * x + (v : ℂ) * y + (w : ℂ) * θ)) =
    2⁻¹ * (z * Complex.exp (Complex.I * (((u - a : ℤ) : ℂ) * x + ((v - b : ℤ) : ℂ) * y +
        ((w - c : ℤ) : ℂ) * θ)) +
      star z * Complex.exp (Complex.I * (((u + a : ℤ) : ℂ) * x + ((v + b : ℤ) : ℂ) * y +
        ((w + c : ℤ) : ℂ) * θ))) := by
  let α : ℝ := (a : ℝ) * x + (b : ℝ) * y + (c : ℝ) * θ
  let e : ℂ := Complex.I * ((u : ℂ) * x + (v : ℂ) * y + (w : ℂ) * θ)
  have hre : ((z * Complex.exp (-Complex.I *
      ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ))).re : ℂ) = 2⁻¹ *
      (z * Complex.exp (-Complex.I * (α : ℂ)) + star z * Complex.exp (Complex.I * (α : ℂ))) := by
    have hα : ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ) = (α : ℂ) := by
      simp only [α]; push_cast; ring
    rw [hα]; exact ofReal_re_mul_exp z α
  have ha1 : Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp e = Complex.exp (Complex.I *
      (((u - a : ℤ) : ℂ) * x + ((v - b : ℤ) : ℂ) * y + ((w - c : ℤ) : ℂ) * θ)) := by
    rw [← Complex.exp_add]; congr 1; simp only [α, e]; push_cast; ring
  have ha2 : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp e = Complex.exp (Complex.I *
      (((u + a : ℤ) : ℂ) * x + ((v + b : ℤ) : ℂ) * y + ((w + c : ℤ) : ℂ) * θ)) := by
    rw [← Complex.exp_add]; congr 1; simp only [α, e]; push_cast; ring
  rw [hre]
  calc 2⁻¹ * (z * Complex.exp (-Complex.I * (α : ℂ)) +
          star z * Complex.exp (Complex.I * (α : ℂ))) * Complex.exp e
      = 2⁻¹ * (z * (Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp e) +
          star z * (Complex.exp (Complex.I * (α : ℂ)) * Complex.exp e)) := by ring
    _ = _ := by rw [ha1, ha2]

private lemma torus_re_comb_mode (w₁ w₂ w₃ w₄ : ℂ) (u v w : ℤ)
    (hu : (u = 1 ∧ v = 0 ∧ w = 1) ∨ (u = 1 ∧ v = 0 ∧ w = -1) ∨
          (u = 0 ∧ v = 1 ∧ w = 1) ∨ (u = 0 ∧ v = 1 ∧ w = -1)) :
    torusIntegralC (fun x y θ ↦
      ((((2 * Real.pi)⁻¹ ^ 3 : ℝ) *
        ((w₁ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
         (w₂ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
         (w₃ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
         (w₄ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((u : ℂ) * x + (v : ℂ) * y + (w : ℂ) * θ))) =
      2⁻¹ * (if u = 1 ∧ v = 0 ∧ w = 1 then w₁
             else if u = 1 ∧ v = 0 ∧ w = -1 then w₂
             else if u = 0 ∧ v = 1 ∧ w = 1 then w₃ else w₄) := by
  let c₀ : ℂ := (2 * Real.pi : ℂ)⁻¹ ^ 3 * 2⁻¹
  let cs : Fin 8 → ℂ := ![c₀ * w₁, c₀ * star w₁, c₀ * w₂, c₀ * star w₂,
    c₀ * w₃, c₀ * star w₃, c₀ * w₄, c₀ * star w₄]
  let ps : Fin 8 → ℤ := ![u - 1, u + 1, u - 1, u + 1, u, u, u, u]
  let qs : Fin 8 → ℤ := ![v, v, v, v, v - 1, v + 1, v - 1, v + 1]
  let rs : Fin 8 → ℤ := ![w - 1, w + 1, w + 1, w - 1, w - 1, w + 1, w + 1, w - 1]
  have heq : ∀ x y θ : ℝ,
      ((((2 * Real.pi)⁻¹ ^ 3 : ℝ) *
        ((w₁ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
         (w₂ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
         (w₃ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
         (w₄ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((u : ℂ) * x + (v : ℂ) * y + (w : ℂ) * θ)) =
      ∑ k : Fin 8, cs k *
        Complex.exp (Complex.I * ((ps k : ℂ) * x + (qs k : ℂ) * y + (rs k : ℂ) * θ)) := by
    intro x y θ
    have h1 := re_mul_exp_pair w₁ 1 0 1 u v w x y θ
    have h2 := re_mul_exp_pair w₂ 1 0 (-1) u v w x y θ
    have h3 := re_mul_exp_pair w₃ 0 1 1 u v w x y θ
    have h4 := re_mul_exp_pair w₄ 0 1 (-1) u v w x y θ
    rw [Fin.sum_univ_eight]
    simp only [cs, c₀, ps, qs, rs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast at h1 h2 h3 h4 ⊢
    have hlhs : (2 * (Real.pi : ℂ))⁻¹ ^ 3 * (
          ((w₁ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re : ℂ) +
          ((w₂ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re : ℂ) +
          ((w₃ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re : ℂ) +
          ((w₄ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re : ℂ)) *
        Complex.exp (Complex.I * ((u : ℂ) * x + (v : ℂ) * y + (w : ℂ) * θ)) =
        (2 * (Real.pi : ℂ))⁻¹ ^ 3 * (
          (((w₁ * Complex.exp (-Complex.I * (1 * (x : ℂ) + 0 * y + 1 * θ))).re : ℂ) *
            Complex.exp (Complex.I * ((u : ℂ) * x + (v : ℂ) * y + (w : ℂ) * θ))) +
          (((w₂ * Complex.exp (-Complex.I * (1 * (x : ℂ) + 0 * y + (-1 : ℂ) * θ))).re : ℂ) *
            Complex.exp (Complex.I * ((u : ℂ) * x + (v : ℂ) * y + (w : ℂ) * θ))) +
          (((w₃ * Complex.exp (-Complex.I * (0 * (x : ℂ) + 1 * y + 1 * θ))).re : ℂ) *
            Complex.exp (Complex.I * ((u : ℂ) * x + (v : ℂ) * y + (w : ℂ) * θ))) +
          (((w₄ * Complex.exp (-Complex.I * (0 * (x : ℂ) + 1 * y + (-1 : ℂ) * θ))).re : ℂ) *
            Complex.exp (Complex.I * ((u : ℂ) * x + (v : ℂ) * y + (w : ℂ) * θ)))) := by
      push_cast; simp only [one_mul, zero_mul, add_zero, zero_add, neg_mul, ← sub_eq_add_neg]; ring
    push_cast at hlhs
    rw [hlhs, h1, h2, h3, h4]
    simp only [sub_eq_add_neg]; ring_nf
  simp only [torusIntegralC_def]; simp_rw [heq]
  rw [torus_sum_exp 8 cs ps qs rs, Fin.sum_univ_eight]
  simp only [cs, c₀, ps, qs, rs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rcases hu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · norm_num; field_simp [Real.pi_ne_zero]

private lemma continuum_re_comb_orderParams (w₁ w₂ w₃ w₄ : ℂ) :
    let η : ℝ → ℝ → ℝ → ℝ := fun x y θ ↦ (2 * Real.pi)⁻¹ ^ 3 *
      ((w₁ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
       (w₂ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
       (w₃ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
       (w₄ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re)
    continuumWPlus 1 η = 2⁻¹ * w₁ ∧ continuumWMinus 1 η = 2⁻¹ * w₂ ∧
    continuumZPlus 1 η = 2⁻¹ * w₃ ∧ continuumZMinus 1 η = 2⁻¹ * w₄ := by
  intro η
  rw [continuumWPlus_eq_lin, continuumWMinus_eq_lin, continuumZPlus_eq_lin, continuumZMinus_eq_lin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [η] using torus_re_comb_mode w₁ w₂ w₃ w₄ 1 0 1 (Or.inl ⟨rfl, rfl, rfl⟩)
  · simpa [η] using torus_re_comb_mode w₁ w₂ w₃ w₄ 1 0 (-1) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · simpa [η] using torus_re_comb_mode w₁ w₂ w₃ w₄ 0 1 1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · simpa [η] using
      torus_re_comb_mode w₁ w₂ w₃ w₄ 0 1 (-1) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))

private lemma linearizedContinuumAsyncOp_orderParams (J K₁ K₂ : ℝ) (η : ℝ → ℝ → ℝ → ℝ) :
    continuumWPlus 1 (linearizedContinuumAsyncOp J K₁ K₂ η) =
      (((J + K₁) / 4 : ℝ) : ℂ) * continuumWPlus 1 η ∧
    continuumWMinus 1 (linearizedContinuumAsyncOp J K₁ K₂ η) =
      (((J + K₁) / 4 : ℝ) : ℂ) * continuumWMinus 1 η ∧
    continuumZPlus 1 (linearizedContinuumAsyncOp J K₁ K₂ η) =
      (((J + K₁) / 4 : ℝ) : ℂ) * continuumZPlus 1 η ∧
    continuumZMinus 1 (linearizedContinuumAsyncOp J K₁ K₂ η) =
      (((J + K₁) / 4 : ℝ) : ℂ) * continuumZMinus 1 η := by
  have h1 := continuum_re_comb_orderParams
    ((((J + K₁) / 2 : ℝ) : ℂ) * continuumWPlus 1 η)
    ((((J + K₁) / 2 : ℝ) : ℂ) * continuumWMinus 1 η)
    ((((J + K₁) / 2 : ℝ) : ℂ) * continuumZPlus 1 η)
    ((((J + K₁) / 2 : ℝ) : ℂ) * continuumZMinus 1 η)
  have hL : linearizedContinuumAsyncOp J K₁ K₂ η = fun x y θ ↦ (2 * Real.pi)⁻¹ ^ 3 *
      (((((J + K₁) / 2 : ℝ) : ℂ) * continuumWPlus 1 η *
          Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
       ((((J + K₁) / 2 : ℝ) : ℂ) * continuumWMinus 1 η *
          Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
       ((((J + K₁) / 2 : ℝ) : ℂ) * continuumZPlus 1 η *
          Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
       ((((J + K₁) / 2 : ℝ) : ℂ) * continuumZMinus 1 η *
          Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re) := by
    ext x y θ; rw [linearizedContinuumAsyncOp_apply]
    simp_rw [mul_assoc (((J + K₁) / 2 : ℝ) : ℂ), Complex.re_ofReal_mul]; ring
  rw [hL]; rcases h1 with ⟨a, b, c, d⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a]; push_cast; ring
  · rw [b]; push_cast; ring
  · rw [c]; push_cast; ring
  · rw [d]; push_cast; ring

/-- Eigenfunction identity for `linearizedContinuumAsyncOp` on all eight first-harmonic
rainbow modes `(2π)⁻³ cos/sin(x ± θ)` and `(2π)⁻³ cos/sin(y ± θ)` with eigenvalue `(J + K₁) / 4`. -/
theorem linearizedContinuumAsyncOp_eigen_rainbow (J K₁ K₂ : ℝ) (p q r : ℤ) (s : ℝ)
    (hs : s = 0 ∨ s = 1) (hpqr : (p = 1 ∧ q = 0 ∧ r = 1) ∨ (p = 1 ∧ q = 0 ∧ r = -1) ∨
      (p = 0 ∧ q = 1 ∧ r = 1) ∨ (p = 0 ∧ q = 1 ∧ r = -1)) :
    let mode : ℝ → ℝ → ℝ → ℝ := fun x y θ ↦ (2 * Real.pi)⁻¹ ^ 3 *
      (if s = 0 then Real.cos ((p : ℝ) * x + (q : ℝ) * y + (r : ℝ) * θ)
       else Real.sin ((p : ℝ) * x + (q : ℝ) * y + (r : ℝ) * θ))
    linearizedContinuumAsyncOp J K₁ K₂ mode = ((J + K₁) / 4) • mode := by
  intro mode
  let c : ℂ := if s = 0 then 1 else Complex.I
  let w₁ : ℂ := if p = 1 ∧ q = 0 ∧ r = 1 then c else 0
  let w₂ : ℂ := if p = 1 ∧ q = 0 ∧ r = -1 then c else 0
  let w₃ : ℂ := if p = 0 ∧ q = 1 ∧ r = 1 then c else 0
  let w₄ : ℂ := if p = 0 ∧ q = 1 ∧ r = -1 then c else 0
  have hmode : mode = fun x y θ ↦ (2 * Real.pi)⁻¹ ^ 3 *
      ((w₁ * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
       (w₂ * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
       (w₃ * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
       (w₄ * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re) := by
    ext x y θ; simp only [mode, w₁, w₂, w₃, w₄, c]
    simp_rw [re_mul_exp_neg_I_eq]
    rcases hpqr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hs with rfl | rfl <;> simp [sub_eq_add_neg]
  have hcomb := continuum_re_comb_orderParams w₁ w₂ w₃ w₄
  rw [← hmode] at hcomb
  ext x y θ
  rw [linearizedContinuumAsyncOp_apply, hcomb.1, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2]
  have hm2 : ∀ z : ℂ, (2⁻¹ * z * Complex.exp (-Complex.I * (x + θ : ℝ))).re =
      2⁻¹ * (z * Complex.exp (-Complex.I * (x + θ : ℝ))).re := fun z ↦ by
    rw [mul_assoc, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  have hm2' : ∀ z : ℂ, ∀ α : ℝ, (2⁻¹ * z * Complex.exp (-Complex.I * (α : ℂ))).re =
      2⁻¹ * (z * Complex.exp (-Complex.I * (α : ℂ))).re := fun z α ↦ by
    rw [mul_assoc, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  rw [hm2', hm2', hm2', hm2']
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hmode]; ring

private lemma continuum_orderParams_of_eq_smul {η Lη : ℝ → ℝ → ℝ → ℝ} {μ : ℝ} (h : Lη = μ • η) :
    continuumWPlus 1 Lη = (μ : ℂ) * continuumWPlus 1 η ∧
    continuumWMinus 1 Lη = (μ : ℂ) * continuumWMinus 1 η ∧
    continuumZPlus 1 Lη = (μ : ℂ) * continuumZPlus 1 η ∧
    continuumZMinus 1 Lη = (μ : ℂ) * continuumZMinus 1 η := by
  have hmult : ∀ (a b c : ℤ),
      torusIntegralC (fun x y θ ↦ (Lη x y θ : ℂ) *
        Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ))) =
      (μ : ℂ) * torusIntegralC (fun x y θ ↦ (η x y θ : ℂ) *
        Complex.exp (Complex.I * ((1 : ℕ) : ℂ) *
          ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ))) := by
    intro a b c
    have hfn : ∀ x y θ : ℝ, (Lη x y θ : ℂ) *
        Complex.exp (Complex.I * ((1 : ℕ) : ℂ) * ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ)) =
        (μ : ℂ) * ((η x y θ : ℂ) * Complex.exp (Complex.I * ((1 : ℕ) : ℂ) *
          ((a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * θ))) := by
      intro x y θ; have := congrFun (congrFun (congrFun h x) y) θ
      simp only [Pi.smul_apply, smul_eq_mul] at this; rw [this]; push_cast; ring
    simp only [torusIntegralC_def]; simp_rw [hfn, intervalIntegral.integral_const_mul]
  rw [continuumWPlus_eq_lin, continuumWPlus_eq_lin, continuumWMinus_eq_lin, continuumWMinus_eq_lin,
    continuumZPlus_eq_lin, continuumZPlus_eq_lin, continuumZMinus_eq_lin, continuumZMinus_eq_lin]
  exact ⟨hmult 1 0 1, hmult 1 0 (-1), hmult 0 1 1, hmult 0 1 (-1)⟩

/-- Linear stability predicate for the continuum async state: every eigenmode with nonvanishing
first-harmonic rainbow order parameter has strictly negative growth rate. -/
def IsContinuumAsyncStable (J K₁ K₂ : ℝ) : Prop :=
  ∀ (η : ℝ → ℝ → ℝ → ℝ) (μ : ℝ),
    (continuumWPlus 1 η ≠ 0 ∨ continuumWMinus 1 η ≠ 0 ∨
     continuumZPlus 1 η ≠ 0 ∨ continuumZMinus 1 η ≠ 0) →
    linearizedContinuumAsyncOp J K₁ K₂ η = μ • η → μ < 0

/-- Definitional expansion of `IsContinuumAsyncStable`. -/
theorem isContinuumAsyncStable_def (J K₁ K₂ : ℝ) :
    IsContinuumAsyncStable J K₁ K₂ ↔ ∀ (η : ℝ → ℝ → ℝ → ℝ) (μ : ℝ),
      (continuumWPlus 1 η ≠ 0 ∨ continuumWMinus 1 η ≠ 0 ∨
       continuumZPlus 1 η ≠ 0 ∨ continuumZMinus 1 η ≠ 0) →
      linearizedContinuumAsyncOp J K₁ K₂ η = μ • η → μ < 0 := Iff.rfl

/-- Exact stability boundary `J + K₁ < 0` for the continuum async state, independent of `K₂`. -/
@[simp, grind =] theorem isContinuumAsyncStable_iff (J K₁ K₂ : ℝ) :
    IsContinuumAsyncStable J K₁ K₂ ↔ J + K₁ < 0 := by
  constructor
  · intro hstab
    let mode : ℝ → ℝ → ℝ → ℝ := fun x _ θ ↦ (2 * Real.pi)⁻¹ ^ 3 * Real.cos (x + θ)
    have hmode : mode = fun x y θ ↦ (2 * Real.pi)⁻¹ ^ 3 *
        (if (0 : ℝ) = 0 then Real.cos ((1 : ℤ) * x + (0 : ℤ) * y + (1 : ℤ) * θ)
         else Real.sin ((1 : ℤ) * x + (0 : ℤ) * y + (1 : ℤ) * θ)) := by ext x y θ; simp [mode]
    have heig : linearizedContinuumAsyncOp J K₁ K₂ mode = ((J + K₁) / 4) • mode := by
      rw [hmode]
      exact linearizedContinuumAsyncOp_eigen_rainbow J K₁ K₂ 1 0 1 0 (Or.inl rfl)
        (Or.inl ⟨rfl, rfl, rfl⟩)
    have hw : continuumWPlus 1 mode ≠ 0 := by
      have hcomb := continuum_re_comb_orderParams 1 0 0 0
      have hm' : mode = fun x y θ ↦ (2 * Real.pi)⁻¹ ^ 3 *
          (((1 : ℂ) * Complex.exp (-Complex.I * ((x + θ : ℝ) : ℂ))).re +
           ((0 : ℂ) * Complex.exp (-Complex.I * ((x - θ : ℝ) : ℂ))).re +
           ((0 : ℂ) * Complex.exp (-Complex.I * ((y + θ : ℝ) : ℂ))).re +
           ((0 : ℂ) * Complex.exp (-Complex.I * ((y - θ : ℝ) : ℂ))).re) := by
        ext x y θ; simp only [mode]; simp_rw [re_mul_exp_neg_I_eq]; norm_num
      rw [hm', hcomb.1]; norm_num
    linarith [hstab mode ((J + K₁) / 4) (Or.inl hw) heig]
  · intro hJK η μ hne heig
    obtain ⟨hw1, hw2, hz1, hz2⟩ := linearizedContinuumAsyncOp_orderParams J K₁ K₂ η
    obtain ⟨hcw1, hcw2, hcz1, hcz2⟩ := continuum_orderParams_of_eq_smul heig
    have heq_coeff : (μ : ℂ) = (((J + K₁) / 4 : ℝ) : ℂ) := by
      rcases hne with h | h | h | h
      · exact mul_right_cancel₀ h (hcw1.symm.trans hw1)
      · exact mul_right_cancel₀ h (hcw2.symm.trans hw2)
      · exact mul_right_cancel₀ h (hcz1.symm.trans hz1)
      · exact mul_right_cancel₀ h (hcz2.symm.trans hz2)
    have hreal : μ = (J + K₁) / 4 := Complex.ofReal_injective heq_coeff
    linarith

/-- Positive witness: `IsContinuumAsyncStable (-1) (-1) 5` holds even for large positive `K₂`. -/
theorem isContinuumAsyncStable_witness_pos : IsContinuumAsyncStable (-1) (-1) 5 := by
  rw [isContinuumAsyncStable_iff]; norm_num

/-- Negative witness: `¬ IsContinuumAsyncStable 1 1 5`. -/
theorem not_isContinuumAsyncStable_witness_neg : ¬ IsContinuumAsyncStable 1 1 5 := by
  rw [isContinuumAsyncStable_iff]; norm_num

end ContinuumAsync

/-! ### 3. Section 3.2.2 — Linear Stability & Spectrum of Single-Cluster and π-Cluster Sync -/

section SyncSpectrum

/-- Single-cluster or $\pi$-cluster synchronized configuration `(c₁ + nᵢ π, c₂ + nᵢ π, c₃ + nᵢ π)`.
Specializing `n = 0` yields the single-cluster sync state `(c₁, c₂, c₃)`. -/
noncomputable def piClusterSyncConfig {N : ℕ} (c₁ c₂ c₃ : ℝ) (n : Fin N → ℤ) :
    (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun i ↦ c₁ + (n i : ℝ) * Real.pi, fun i ↦ c₂ + (n i : ℝ) * Real.pi,
   fun i ↦ c₃ + (n i : ℝ) * Real.pi)

/-- Definitional expansion of `piClusterSyncConfig`. -/
@[simp, grind =] theorem piClusterSyncConfig_def {N : ℕ} (c₁ c₂ c₃ : ℝ) (n : Fin N → ℤ) :
    piClusterSyncConfig c₁ c₂ c₃ n =
      (fun i ↦ c₁ + (n i : ℝ) * Real.pi, fun i ↦ c₂ + (n i : ℝ) * Real.pi,
       fun i ↦ c₃ + (n i : ℝ) * Real.pi) := rfl

/-- Every single-cluster or $\pi$-cluster sync configuration is an equilibrium of the zero-drift
system for all couplings `(J, K₁, K₂)`. -/
theorem isEquilibrium_piClusterSync {N : ℕ} (J K₁ K₂ c₁ c₂ c₃ : ℝ) (n : Fin N → ℤ) :
    let z := piClusterSyncConfig c₁ c₂ c₃ n
    IsEquilibrium J K₁ K₂ 0 0 0 z.1 z.2.1 z.2.2 := by
  dsimp only; rw [piClusterSyncConfig_def, isEquilibrium_pi_cluster_shift_iff, isEquilibrium_iff]
  refine ⟨funext fun i ↦ velX_const J 0 c₁ c₃ i, funext fun i ↦ velY_const J 0 c₂ c₃ i,
    funext fun i ↦ velTheta_const K₁ K₂ 0 c₁ c₂ c₃ i⟩

/-- Every $\pi$-cluster sync configuration with `0 < N` has maximal full-sync order parameters
`(1, 1, 1, 1)`. -/
theorem isFullSyncOrderParams_piClusterSync {N : ℕ} (hN : 0 < N) (c₁ c₂ c₃ : ℝ)
    (n : Fin N → ℤ) :
    let z := piClusterSyncConfig c₁ c₂ c₃ n
    IsFullSyncOrderParams (rainbowSPlus N 1 z.1 z.2.2) (rainbowSMinus N 1 z.1 z.2.2)
      (rainbowTPlus N 1 z.2.1 z.2.2) (rainbowTMinus N 1 z.2.1 z.2.2) := by
  dsimp only [piClusterSyncConfig_def]
  rw [rainbowSPlus_pi_cluster_shift, rainbowSMinus_pi_cluster_shift,
    rainbowTPlus_pi_cluster_shift, rainbowTMinus_pi_cluster_shift]
  exact ⟨rainbowSPlus_const hN 1 c₁ c₃, rainbowSMinus_const hN 1 c₁ c₃,
    rainbowTPlus_const hN 1 c₂ c₃, rainbowTMinus_const hN 1 c₂ c₃⟩

/-- Exact invariance of the Jacobian under uniform shifts and $\pi$-cluster shifts. -/
theorem fderiv_vectorField_piClusterSync_eq_zero {N : ℕ} (J K₁ K₂ c₁ c₂ c₃ : ℝ)
    (n : Fin N → ℤ) :
    fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (piClusterSyncConfig c₁ c₂ c₃ n) =
      fderiv ℝ (vectorField J K₁ K₂ 0 0 0) 0 := by
  have hfn : (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      vectorField J K₁ K₂ 0 0 0 (w + piClusterSyncConfig c₁ c₂ c₃ n)) =
      vectorField J K₁ K₂ 0 0 0 := by
    ext1 w
    have hp : w + piClusterSyncConfig c₁ c₂ c₃ n =
        (fun i ↦ (w.1 i + c₁) + (n i : ℝ) * Real.pi,
         fun i ↦ (w.2.1 i + c₂) + (n i : ℝ) * Real.pi,
         fun i ↦ (w.2.2 i + c₃) + (n i : ℝ) * Real.pi) := by
      ext i <;> simp [piClusterSyncConfig_def, add_assoc]
    rw [hp, vectorField_pi_cluster_shift, vectorField_add_const]
  rw [← zero_add (piClusterSyncConfig c₁ c₂ c₃ n), ← fderiv_comp_add_right, hfn]

/-- Explicit componentwise formula for the Jacobian at a single-cluster or $\pi$-cluster sync
state (`0 < N`). -/
theorem fderiv_vectorField_piClusterSync {N : ℕ} (hN : 0 < N) (J K₁ K₂ c₁ c₂ c₃ : ℝ)
    (n : Fin N → ℤ) (dz : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    let Jop := fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (piClusterSyncConfig c₁ c₂ c₃ n) dz
    (∀ i : Fin N, Jop.1 i = (J / (N : ℝ)) * (∑ j : Fin N, dz.1 j) - J * dz.1 i) ∧
    (∀ i : Fin N, Jop.2.1 i = (J / (N : ℝ)) * (∑ j : Fin N, dz.2.1 j) - J * dz.2.1 i) ∧
    (∀ i : Fin N, Jop.2.2 i =
      (2 * (K₁ + K₂) / (N : ℝ)) * (∑ j : Fin N, dz.2.2 j) - 2 * (K₁ + K₂) * dz.2.2 i) := by
  dsimp only; rw [fderiv_vectorField_piClusterSync_eq_zero, fderiv_vectorField_apply]; dsimp only
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [fderiv_velX_apply]
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sub_zero, Real.cos_zero, Real.sin_zero,
      one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  · rw [fderiv_velY_apply]
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sub_zero, Real.cos_zero, Real.sin_zero,
      one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  · rw [fderiv_velTheta_apply]
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, sub_zero, Real.cos_zero,
      Real.sin_zero, zero_mul, one_mul]
    have hpair : ∑ j : Fin N, (1 + 1) * (dz.2.2 j - dz.2.2 i) =
        2 * ∑ j : Fin N, dz.2.2 j - 2 * (N : ℝ) * dz.2.2 i := by
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    have htri : (∑ j : Fin N, ∑ k : Fin N, (1 + 1) * (2 * dz.2.2 j - dz.2.2 k - dz.2.2 i)) =
        2 * (N : ℝ) * ∑ j : Fin N, dz.2.2 j - 2 * (N : ℝ) ^ 2 * dz.2.2 i := by
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    rw [hpair, htri]; field_simp [hN0]

private noncomputable def syncBlockOp {N : ℕ} (α : ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun v i := (α / (N : ℝ)) * (∑ j : Fin N, v j) - α * v i
  map_add' u v := by ext i; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c v := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

private noncomputable def splitMeanEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin n → ℝ) where
  toFun v := (∑ j : Fin (n + 1), v j, fun k : Fin n ↦ v k.succ - v 0)
  invFun p := Fin.cons ((p.1 - ∑ k : Fin n, p.2 k) / ((n + 1 : ℕ) : ℝ))
    (fun k : Fin n ↦ (p.1 - ∑ j : Fin n, p.2 j) / ((n + 1 : ℕ) : ℝ) + p.2 k)
  map_add' u v := by ext <;> [simp [Finset.sum_add_distrib]; (simp; ring)]
  map_smul' c v := by ext <;> [simp [Finset.mul_sum]; (simp; ring)]
  left_inv v := by
    ext j
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hs : ∑ k : Fin n, (v k.succ - v 0) = (∑ k : Fin n, v k.succ) - (n : ℝ) * v 0 := by
      simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine Fin.cases ?_ (fun k ↦ ?_) j <;>
      · simp only [Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ]; rw [hs]; field_simp [hn]
        push_cast; ring
  right_inv p := by
    rcases p with ⟨s, d⟩
    ext
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn]; push_cast; ring
    · simp only [Fin.cons_succ, Fin.cons_zero]; ring

private lemma conj_syncBlockOp (n : ℕ) (α : ℝ) :
    (splitMeanEquiv n).conj (syncBlockOp α) =
      (0 : ℝ →ₗ[ℝ] ℝ).prodMap ((-α) • (1 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) := by
  refine LinearMap.ext fun p ↦ ?_
  have h1 : ∀ v : Fin (n + 1) → ℝ, ∑ i : Fin (n + 1), syncBlockOp α v i = 0 := fun v ↦ by
    simp only [syncBlockOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn]; ring
  ext
  · simp [LinearEquiv.conj_apply, splitMeanEquiv, h1]
  · simp [LinearEquiv.conj_apply, splitMeanEquiv, syncBlockOp]; ring

private lemma charpoly_syncBlockOp {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    (syncBlockOp (N := N) α).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C α) ^ (N - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [← (splitMeanEquiv n).charpoly_conj, conj_syncBlockOp, LinearMap.charpoly_prodMap,
    LinearMap.charpoly_zero, Module.finrank_self, pow_one]
  have hscal : ((-α) • (1 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).charpoly =
      (Polynomial.X + Polynomial.C α) ^ n := by
    rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ (Fin n))]
    have hm : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
        ((-α) • (1 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) = Matrix.diagonal (fun _ ↦ -α) := by
      ext i j; simp [Matrix.diagonal_apply, Pi.single_apply]; split_ifs <;> simp
    rw [hm, Matrix.charpoly_diagonal]; simp [sub_neg_eq_add]
  rw [hscal, Nat.succ_sub_one]

/-- Exact characteristic polynomial of the Jacobian at any single-cluster or $\pi$-cluster sync
state for `1 ≤ N`: `X ^ 3 * (X + C J) ^ (2 * N - 2) * (X + C (2 * (K₁ + K₂))) ^ (N - 1)`. -/
theorem charpoly_fderiv_vectorField_piClusterSync {N : ℕ} (hN : 1 ≤ N)
    (J K₁ K₂ c₁ c₂ c₃ : ℝ) (n : Fin N → ℤ) :
    ((fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (piClusterSyncConfig c₁ c₂ c₃ n)).toLinearMap).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X + Polynomial.C J) ^ (2 * N - 2) *
        (Polynomial.X + Polynomial.C (2 * (K₁ + K₂))) ^ (N - 1) := by
  have hprod :
      (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) (piClusterSyncConfig c₁ c₂ c₃ n)).toLinearMap =
        (syncBlockOp J).prodMap ((syncBlockOp J).prodMap (syncBlockOp (2 * (K₁ + K₂)))) := by
    refine LinearMap.ext fun dz ↦ ?_
    obtain ⟨h1, h2, h3⟩ := fderiv_vectorField_piClusterSync (by omega) J K₁ K₂ c₁ c₂ c₃ n dz
    ext i <;> [exact h1 i; exact h2 i; exact h3 i]
  rw [hprod, LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap,
    charpoly_syncBlockOp hN J, charpoly_syncBlockOp hN (2 * (K₁ + K₂))]
  have h2N : (N - 1) + (N - 1) = 2 * N - 2 := by omega
  rw [← h2N, pow_add]; ring

/-- Transverse zero-sum subspace of perturbations orthogonal to uniform spatial and phase
translations: `{(dx, dy, dθ) | ∑ dx = 0 ∧ ∑ dy = 0 ∧ ∑ dθ = 0}`. -/
def syncTransverseSubspace (N : ℕ) :
    Submodule ℝ ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) where
  carrier := {dz | (∑ i : Fin N, dz.1 i = 0) ∧ (∑ i : Fin N, dz.2.1 i = 0) ∧
    (∑ i : Fin N, dz.2.2 i = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
    exact ⟨by rw [ha1, hb1, add_zero], by rw [ha2, hb2, add_zero], by rw [ha3, hb3, add_zero]⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2, ha3⟩
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]
    exact ⟨by rw [ha1, mul_zero], by rw [ha2, mul_zero], by rw [ha3, mul_zero]⟩

/-- Membership characterization for `syncTransverseSubspace`. -/
@[simp, grind =] theorem mem_syncTransverseSubspace {N : ℕ}
    (dz : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    dz ∈ syncTransverseSubspace N ↔
      (∑ i : Fin N, dz.1 i = 0) ∧ (∑ i : Fin N, dz.2.1 i = 0) ∧
      (∑ i : Fin N, dz.2.2 i = 0) := Iff.rfl

/-- At `N = 1`, the transverse subspace is trivial (`⊥`) because every vector is translational. -/
@[simp] theorem syncTransverseSubspace_one_eq_bot : syncTransverseSubspace 1 = ⊥ := by
  rw [eq_bot_iff]; intro dz hdz
  rw [mem_syncTransverseSubspace, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one] at hdz
  rw [Submodule.mem_bot]; ext i <;> fin_cases i <;> simp [hdz.1, hdz.2.1, hdz.2.2]

/-- Transverse linear stability of the sync state: strict negative definiteness of the quadratic
form `⟨dz, J_sync dz⟩` on all nonzero transverse perturbations `dz ∈ syncTransverseSubspace N`. -/
def IsSyncTransverselyStable (N : ℕ) (J K₁ K₂ : ℝ) : Prop :=
  ∀ dz ∈ syncTransverseSubspace N, dz ≠ 0 →
    let Jop := fderiv ℝ (vectorField J K₁ K₂ 0 0 0) 0 dz
    ∑ i : Fin N, (dz.1 i * Jop.1 i + dz.2.1 i * Jop.2.1 i + dz.2.2 i * Jop.2.2 i) < 0

/-- Definitional expansion of `IsSyncTransverselyStable`. -/
theorem isSyncTransverselyStable_def (N : ℕ) (J K₁ K₂ : ℝ) :
    IsSyncTransverselyStable N J K₁ K₂ ↔ ∀ dz ∈ syncTransverseSubspace N, dz ≠ 0 →
      let Jop := fderiv ℝ (vectorField J K₁ K₂ 0 0 0) 0 dz
      ∑ i : Fin N, (dz.1 i * Jop.1 i + dz.2.1 i * Jop.2.1 i + dz.2.2 i * Jop.2.2 i) < 0 := Iff.rfl

/-- At `N = 1`, `IsSyncTransverselyStable` holds vacuously for all parameters (sharpness of
`2 ≤ N`). -/
theorem isSyncTransverselyStable_one (J K₁ K₂ : ℝ) : IsSyncTransverselyStable 1 J K₁ K₂ := by
  intro dz hdz hne; rw [syncTransverseSubspace_one_eq_bot, Submodule.mem_bot] at hdz
  exact absurd hdz hne

/-- Exact transverse stability characterization for `2 ≤ N`: `J > 0` and `K₁ + K₂ > 0`. -/
theorem isSyncTransverselyStable_iff {N : ℕ} (hN : 2 ≤ N) (J K₁ K₂ : ℝ) :
    IsSyncTransverselyStable N J K₁ K₂ ↔ 0 < J ∧ 0 < K₁ + K₂ := by
  have hN0 : 0 < N := by omega
  have hquad : ∀ dz ∈ syncTransverseSubspace N,
      ∑ i : Fin N, (dz.1 i * (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) 0 dz).1 i +
        dz.2.1 i * (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) 0 dz).2.1 i +
        dz.2.2 i * (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) 0 dz).2.2 i) =
        -J * ∑ i : Fin N, dz.1 i ^ 2 - J * ∑ i : Fin N, dz.2.1 i ^ 2 -
          2 * (K₁ + K₂) * ∑ i : Fin N, dz.2.2 i ^ 2 := by
    intro dz hdz; rw [mem_syncTransverseSubspace] at hdz
    have hspec := fderiv_vectorField_piClusterSync hN0 J K₁ K₂ 0 0 0 0 dz
    have hpi : piClusterSyncConfig (0 : ℝ) 0 0 (0 : Fin N → ℤ) = 0 := by
      ext i <;> simp [piClusterSyncConfig_def]
    rw [hpi] at hspec; rcases hspec with ⟨h1, h2, h3⟩
    have hsum : ∀ i : Fin N,
        dz.1 i * (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) 0 dz).1 i +
        dz.2.1 i * (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) 0 dz).2.1 i +
        dz.2.2 i * (fderiv ℝ (vectorField J K₁ K₂ 0 0 0) 0 dz).2.2 i =
        -J * dz.1 i ^ 2 - J * dz.2.1 i ^ 2 - 2 * (K₁ + K₂) * dz.2.2 i ^ 2 := fun i ↦ by
      rw [h1 i, h2 i, h3 i, hdz.1, hdz.2.1, hdz.2.2]; ring
    simp_rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor
  · intro hstab
    let e : Fin N → ℝ := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then -1 else 0
    have h01 : (⟨1, hN⟩ : Fin N) ∈ Finset.univ.erase ⟨0, hN0⟩ := by simp [Fin.ext_iff]
    have he_rest : ∀ i ∈ (Finset.univ.erase ⟨0, hN0⟩).erase ⟨1, hN⟩, e i = 0 := fun i hi ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have h1 : i.val ≠ 1 := fun hv ↦ hi.1 (Fin.ext hv)
      have h0 : i.val ≠ 0 := fun hv ↦ hi.2 (Fin.ext hv)
      simp [e, h0, h1]
    have he_sum : ∑ i : Fin N, e i = 0 := by
      rw [← Finset.add_sum_erase Finset.univ e (Finset.mem_univ ⟨0, hN0⟩),
        ← Finset.add_sum_erase _ e h01, Finset.sum_eq_zero he_rest]; simp [e]
    have he_sq : ∑ i : Fin N, e i ^ 2 = 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ e i ^ 2) (Finset.mem_univ ⟨0, hN0⟩),
        ← Finset.add_sum_erase _ (fun i ↦ e i ^ 2) h01,
        Finset.sum_eq_zero fun i hi ↦ by simp [he_rest i hi]]; norm_num [e]
    have hx_mem : (e, (0 : Fin N → ℝ), (0 : Fin N → ℝ)) ∈ syncTransverseSubspace N := by
      simp [mem_syncTransverseSubspace, he_sum]
    have hx_ne : (e, (0 : Fin N → ℝ), (0 : Fin N → ℝ)) ≠ 0 := fun h0 ↦ by
      have := congrFun (congrArg Prod.fst h0) ⟨0, hN0⟩; simp [e] at this
    have hlt1 := hstab _ hx_mem hx_ne; dsimp only at hlt1; rw [hquad _ hx_mem] at hlt1
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, sub_zero, he_sq] at hlt1
    have hz_mem : ((0 : Fin N → ℝ), (0 : Fin N → ℝ), e) ∈ syncTransverseSubspace N := by
      simp [mem_syncTransverseSubspace, he_sum]
    have hz_ne : ((0 : Fin N → ℝ), (0 : Fin N → ℝ), e) ≠ 0 := fun h0 ↦ by
      have := congrFun (congrArg (Prod.snd ∘ Prod.snd) h0) ⟨0, hN0⟩; simp [e] at this
    have hlt2 := hstab _ hz_mem hz_ne; dsimp only at hlt2; rw [hquad _ hz_mem] at hlt2
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, zero_sub, he_sq] at hlt2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hJ, hK⟩ dz hdz hne
    dsimp only; rw [hquad dz hdz]
    have hs1 : 0 ≤ ∑ i : Fin N, dz.1 i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs2 : 0 ≤ ∑ i : Fin N, dz.2.1 i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs3 : 0 ≤ ∑ i : Fin N, dz.2.2 i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpos : 0 < ∑ i : Fin N, dz.1 i ^ 2 ∨ 0 < ∑ i : Fin N, dz.2.1 i ^ 2 ∨
        0 < ∑ i : Fin N, dz.2.2 i ^ 2 := by
      by_contra hnot; push Not at hnot
      have hz1 : ∑ i : Fin N, dz.1 i ^ 2 = 0 := le_antisymm hnot.1 hs1
      have hz2 : ∑ i : Fin N, dz.2.1 i ^ 2 = 0 := le_antisymm hnot.2.1 hs2
      have hz3 : ∑ i : Fin N, dz.2.2 i ^ 2 = 0 := le_antisymm hnot.2.2 hs3
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hz1 hz2 hz3
      apply hne; ext i
      · exact sq_eq_zero_iff.mp (hz1 i (Finset.mem_univ i))
      · exact sq_eq_zero_iff.mp (hz2 i (Finset.mem_univ i))
      · exact sq_eq_zero_iff.mp (hz3 i (Finset.mem_univ i))
    rcases hpos with h1 | h2 | h3 <;> nlinarith

/-- Persistence of the sync state under repulsive pairwise phase coupling `K₁ < 0` when
higher-order attractive coupling satisfies `|K₁| < |K₂|`. -/
theorem isSyncTransverselyStable_of_repulsive_pairwise {N : ℕ} (hN : 2 ≤ N)
    {J K₁ K₂ : ℝ} (hJ : 0 < J) (hK1 : K₁ < 0) (hK2 : 0 < K₂) (habs : |K₁| < |K₂|) :
    IsSyncTransverselyStable N J K₁ K₂ := by
  rw [isSyncTransverselyStable_iff hN, abs_of_neg hK1, abs_of_pos hK2] at *; exact ⟨hJ, by linarith⟩

/-- Positive witness for `IsSyncTransverselyStable` on `N = 2` with repulsive pairwise coupling
`K₁ = -1` and attractive triadic coupling `K₂ = 2`. -/
theorem isSyncTransverselyStable_witness_pos : IsSyncTransverselyStable 2 1 (-1) 2 :=
  isSyncTransverselyStable_of_repulsive_pairwise (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Negative witness: `¬ IsSyncTransverselyStable 2 1 (-2) 1` when `K₁ + K₂ < 0`. -/
theorem not_isSyncTransverselyStable_witness_neg : ¬ IsSyncTransverselyStable 2 1 (-2) 1 := by
  rw [isSyncTransverselyStable_iff (by decide)]; norm_num

end SyncSpectrum

/-! ### 4. Section 3.2.5 — Spatially Coherent State & Source Erratum Counterexample -/

section SpatiallyCoherent

/-- Under a spatially collapsed configuration (or $\pi$-cluster shift), all four rainbow order
parameters `(S_m^+, S_m^-, T_m^+, T_m^-)` equal the Kuramoto order parameter of `m θ`. -/
theorem rainbowSPlus_piCluster_spatial (N m : ℕ) (c₁ c₂ : ℝ) (θ : Fin N → ℝ)
    (n : Fin N → ℤ) :
    rainbowSPlus N m (fun i ↦ c₁ + (n i : ℝ) * Real.pi)
      (fun i ↦ θ i + (n i : ℝ) * Real.pi) = kuramotoOrderParam N (fun j ↦ (m : ℝ) * θ j) ∧
    rainbowSMinus N m (fun i ↦ c₁ + (n i : ℝ) * Real.pi)
      (fun i ↦ θ i + (n i : ℝ) * Real.pi) = kuramotoOrderParam N (fun j ↦ (m : ℝ) * θ j) ∧
    rainbowTPlus N m (fun i ↦ c₂ + (n i : ℝ) * Real.pi)
      (fun i ↦ θ i + (n i : ℝ) * Real.pi) = kuramotoOrderParam N (fun j ↦ (m : ℝ) * θ j) ∧
    rainbowTMinus N m (fun i ↦ c₂ + (n i : ℝ) * Real.pi)
      (fun i ↦ θ i + (n i : ℝ) * Real.pi) = kuramotoOrderParam N (fun j ↦ (m : ℝ) * θ j) := by
  rw [rainbowSPlus_pi_cluster_shift, rainbowSMinus_pi_cluster_shift,
    rainbowTPlus_pi_cluster_shift, rainbowTMinus_pi_cluster_shift]
  exact ⟨rainbowSPlus_spatial_const N m c₁ θ, rainbowSMinus_spatial_const N m c₁ θ,
    rainbowTPlus_spatial_const N m c₂ θ, rainbowTMinus_spatial_const N m c₂ θ⟩

/-- Trigonometric equilibrium equivalence for spatially collapsed configurations `(c₁, c₂, θ)`. -/
theorem spatiallyCoherent_kuramoto_iff {N : ℕ} (J K₁ K₂ c₁ c₂ : ℝ) (θ : Fin N → ℝ) :
    IsEquilibrium J K₁ K₂ 0 0 0 (fun _ ↦ c₁) (fun _ ↦ c₂) θ ↔
      ∀ i : Fin N, (2 * K₁ / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) +
        (2 * K₂ / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
          Real.sin (2 * θ j - θ k - θ i) = 0 := by
  rw [isEquilibrium_iff_forall]
  have hx : ∀ i : Fin N, velX J 0 (fun _ ↦ c₁) θ i = 0 := fun i ↦ by simp [velX_def]
  have hy : ∀ i : Fin N, velY J 0 (fun _ ↦ c₂) θ i = 0 := fun i ↦ by simp [velY_def]
  have hθ : ∀ i : Fin N, velTheta K₁ K₂ 0 (fun _ ↦ c₁) (fun _ ↦ c₂) θ i =
      (2 * K₁ / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) +
        (2 * K₂ / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
          Real.sin (2 * θ j - θ k - θ i) := fun i ↦ by
    simp only [velTheta_def, Pi.zero_apply, sub_self, Real.cos_zero, zero_add]
    have h2 : Real.cos (2 * c₁ - c₁ - c₁) + Real.cos (2 * c₂ - c₂ - c₂) = 2 := by
      rw [show 2 * c₁ - c₁ - c₁ = 0 by ring, show 2 * c₂ - c₂ - c₂ = 0 by ring]; norm_num
    simp_rw [h2, ← Finset.sum_mul]; ring
  simp_rw [hx, hy, hθ, true_and]

private lemma im_kuramoto_pair_triadic (N : ℕ) (K₁ K₂ : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    ((K₁ * kuramotoMeanField N θ +
        K₂ * kuramotoMeanField N (fun j ↦ 2 * θ j) * star (kuramotoMeanField N θ)) *
      Complex.exp (-Complex.I * (θ i : ℂ))).im =
      (K₁ / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) +
        (K₂ / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, Real.sin (2 * θ j - θ k - θ i) := by
  have h1 : (kuramotoMeanField N θ * Complex.exp (-Complex.I * (θ i : ℂ))).im =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (θ j - θ i) := by
    rw [kuramotoMeanField_def, mul_assoc, Finset.sum_mul, ← Complex.ofReal_inv,
      Complex.im_ofReal_mul, Complex.im_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_add, show Complex.I * (θ j : ℂ) + -Complex.I * (θ i : ℂ) =
      ((θ j - θ i : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  have h2 : (kuramotoMeanField N (fun j ↦ 2 * θ j) * star (kuramotoMeanField N θ) *
      Complex.exp (-Complex.I * (θ i : ℂ))).im =
      ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, Real.sin (2 * θ j - θ k - θ i) := by
    rw [kuramotoMeanField_def, kuramotoMeanField_def, Complex.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, map_sum]
    have hexp_star : ∀ k : Fin N, (starRingEnd ℂ) (Complex.exp (Complex.I * (θ k : ℂ))) =
        Complex.exp (-Complex.I * (θ k : ℂ)) := fun k ↦ by
      rw [← Complex.exp_conj]; simp [Complex.conj_I, Complex.conj_ofReal]
    simp_rw [hexp_star]
    have hprod : ((((N : ℝ) : ℂ)⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ))) *
        (((N : ℝ) : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (-Complex.I * (θ k : ℂ))) *
        Complex.exp (-Complex.I * (θ i : ℂ))) = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
        ∑ j : Fin N, ∑ k : Fin N, Complex.exp (((2 * θ j - θ k - θ i : ℝ) : ℂ) * Complex.I) := by
      have hmul : (((N : ℝ) : ℂ)⁻¹ * ((N : ℝ) : ℂ)⁻¹) = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        push_cast; ring
      rw [show ((((N : ℝ) : ℂ)⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ))) *
          (((N : ℝ) : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (-Complex.I * (θ k : ℂ))) *
          Complex.exp (-Complex.I * (θ i : ℂ))) = (((N : ℝ) : ℂ)⁻¹ * ((N : ℝ) : ℂ)⁻¹) *
          ((∑ j : Fin N, Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ))) *
            (∑ k : Fin N, Complex.exp (-Complex.I * (θ k : ℂ))) *
            Complex.exp (-Complex.I * (θ i : ℂ))) by ring, hmul]
      congr 1; rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hprod, Complex.im_ofReal_mul, Complex.im_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.im_sum]; exact Finset.sum_congr rfl fun k _ ↦ Complex.exp_ofReal_mul_I_im _
  rw [add_mul, Complex.add_im, mul_assoc (K₁ : ℂ),
    show (K₂ : ℂ) * kuramotoMeanField N (fun j ↦ 2 * θ j) * star (kuramotoMeanField N θ) *
      Complex.exp (-Complex.I * (θ i : ℂ)) = (K₂ : ℂ) *
      (kuramotoMeanField N (fun j ↦ 2 * θ j) * star (kuramotoMeanField N θ) *
        Complex.exp (-Complex.I * (θ i : ℂ))) by ring,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul, h1, h2]
  ring

/-- Exact complex mean-field equilibrium equivalence for spatially collapsed configurations. -/
theorem spatiallyCoherent_equilibrium_iff_complex {N : ℕ} (J K₁ K₂ c₁ c₂ : ℝ) (θ : Fin N → ℝ) :
    IsEquilibrium J K₁ K₂ 0 0 0 (fun _ ↦ c₁) (fun _ ↦ c₂) θ ↔
      ∀ i : Fin N, ((K₁ * kuramotoMeanField N θ +
          K₂ * kuramotoMeanField N (fun j ↦ 2 * θ j) * star (kuramotoMeanField N θ)) *
        Complex.exp (-Complex.I * (θ i : ℂ))).im = 0 := by
  rw [spatiallyCoherent_kuramoto_iff]
  refine forall_congr' fun i ↦ ?_
  rw [show (2 * K₁ / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) +
      (2 * K₂ / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, Real.sin (2 * θ j - θ k - θ i) =
      2 * ((K₁ / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) +
        (K₂ / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, Real.sin (2 * θ j - θ k - θ i)) by ring,
    ← im_kuramoto_pair_triadic]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Sufficient condition: `K₁ Z₁ + K₂ Z₂ * star Z₁ = 0` always implies a spatially collapsed
equilibrium. -/
theorem spatiallyCoherent_equilibrium_of_complex_eq_zero {N : ℕ} (J K₁ K₂ c₁ c₂ : ℝ)
    (θ : Fin N → ℝ)
    (hZ : (K₁ : ℂ) * kuramotoMeanField N θ +
        (K₂ : ℂ) * kuramotoMeanField N (fun j ↦ 2 * θ j) * star (kuramotoMeanField N θ) = 0) :
    IsEquilibrium J K₁ K₂ 0 0 0 (fun _ ↦ c₁) (fun _ ↦ c₂) θ := by
  rw [spatiallyCoherent_equilibrium_iff_complex]; intro i; rw [hZ, zero_mul, Complex.zero_im]

/-- Exact characterization whenever two oscillators are non-antipodal (`sin (θ i₁ - θ i₂) ≠ 0`):
`IsEquilibrium` holds if and only if `K₁ Z₁ + K₂ Z₂ * star Z₁ = 0`. -/
theorem spatiallyCoherent_equilibrium_iff_of_sin_ne_zero {N : ℕ} (J K₁ K₂ c₁ c₂ : ℝ)
    (θ : Fin N → ℝ) (hsin : ∃ i₁ i₂ : Fin N, Real.sin (θ i₁ - θ i₂) ≠ 0) :
    IsEquilibrium J K₁ K₂ 0 0 0 (fun _ ↦ c₁) (fun _ ↦ c₂) θ ↔
      (K₁ : ℂ) * kuramotoMeanField N θ +
        (K₂ : ℂ) * kuramotoMeanField N (fun j ↦ 2 * θ j) * star (kuramotoMeanField N θ) = 0 := by
  refine ⟨fun heq ↦ ?_, spatiallyCoherent_equilibrium_of_complex_eq_zero J K₁ K₂ c₁ c₂ θ⟩
  rw [spatiallyCoherent_equilibrium_iff_complex] at heq; rcases hsin with ⟨i₁, i₂, hij⟩
  set W : ℂ := (K₁ : ℂ) * kuramotoMeanField N θ +
    (K₂ : ℂ) * kuramotoMeanField N (fun j ↦ 2 * θ j) * star (kuramotoMeanField N θ)
  have h1 : W.im * Real.cos (θ i₁) - W.re * Real.sin (θ i₁) = 0 := by
    rw [← im_mul_exp_neg_I_eq]; exact heq i₁
  have h2 : W.im * Real.cos (θ i₂) - W.re * Real.sin (θ i₂) = 0 := by
    rw [← im_mul_exp_neg_I_eq]; exact heq i₂
  have hsindiff : Real.sin (θ i₁ - θ i₂) =
      Real.sin (θ i₁) * Real.cos (θ i₂) - Real.cos (θ i₁) * Real.sin (θ i₂) := Real.sin_sub _ _
  have hre : W.re * Real.sin (θ i₁ - θ i₂) = 0 := by
    rw [hsindiff]; linear_combination Real.cos (θ i₁) * h2 - Real.cos (θ i₂) * h1
  have him : W.im * Real.sin (θ i₁ - θ i₂) = 0 := by
    rw [hsindiff]; linear_combination Real.sin (θ i₁) * h2 - Real.sin (θ i₂) * h1
  exact Complex.ext ((mul_eq_zero.mp hre).resolve_right hij)
    ((mul_eq_zero.mp him).resolve_right hij)

/-- Whenever `0 < N` and `R₂ < 1`, there automatically exist two non-antipodal phases with
`sin (θ i₁ - θ i₂) ≠ 0`, so `IsEquilibrium` holds if and only if `K₁ Z₁ + K₂ Z₂ * star Z₁ = 0`. -/
theorem spatiallyCoherent_equilibrium_iff_of_R2_lt_one {N : ℕ} (hN : 0 < N)
    (J K₁ K₂ c₁ c₂ : ℝ) (θ : Fin N → ℝ)
    (hR2 : kuramotoOrderParam N (fun j ↦ 2 * θ j) < 1) :
    IsEquilibrium J K₁ K₂ 0 0 0 (fun _ ↦ c₁) (fun _ ↦ c₂) θ ↔
      (K₁ : ℂ) * kuramotoMeanField N θ +
        (K₂ : ℂ) * kuramotoMeanField N (fun j ↦ 2 * θ j) * star (kuramotoMeanField N θ) = 0 := by
  refine spatiallyCoherent_equilibrium_iff_of_sin_ne_zero J K₁ K₂ c₁ c₂ θ ?_
  by_contra hnot; push Not at hnot
  have hexp : ∀ j : Fin N,
      Complex.exp (Complex.I * ((2 * (θ j - θ ⟨0, hN⟩) : ℝ) : ℂ)) = 1 := fun j ↦ by
    have hs := hnot j ⟨0, hN⟩
    have h2s : Real.sin (2 * (θ j - θ ⟨0, hN⟩)) = 0 := by rw [Real.sin_two_mul, hs]; ring
    have h2c : Real.cos (2 * (θ j - θ ⟨0, hN⟩)) = 1 := by
      rw [Real.cos_two_mul']
      have hsq := Real.cos_sq_add_sin_sq (θ j - θ ⟨0, hN⟩)
      rw [hs] at hsq ⊢; linarith
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I, h2c, h2s]; simp
  have hmf : kuramotoMeanField N (fun j ↦ 2 * θ j) =
      Complex.exp (Complex.I * ((2 * θ ⟨0, hN⟩ : ℝ) : ℂ)) := by
    rw [kuramotoMeanField_def]
    have hsep : (∑ j : Fin N, Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ))) =
        (N : ℂ) * Complex.exp (Complex.I * ((2 * θ ⟨0, hN⟩ : ℝ) : ℂ)) := by
      have hterm : ∀ j : Fin N, Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((2 * θ ⟨0, hN⟩ : ℝ) : ℂ)) := fun j ↦ by
        calc Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ))
            = Complex.exp (Complex.I * ((2 * (θ j - θ ⟨0, hN⟩) : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((2 * θ ⟨0, hN⟩ : ℝ) : ℂ)) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
          _ = Complex.exp (Complex.I * ((2 * θ ⟨0, hN⟩ : ℝ) : ℂ)) := by rw [hexp j, one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [hsep, Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
  have h1 : kuramotoOrderParam N (fun j ↦ 2 * θ j) = 1 := by
    rw [kuramotoOrderParam_def, hmf, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  linarith

/-- Phase-aligned reduction: when `Z₁ ≠ 0` and `Z₂` is positively aligned with `Z₁ ^ 2`
(`Z₂ * star (Z₁ ^ 2) = R₂ * ‖Z₁‖ ^ 2`), `K₁ Z₁ + K₂ Z₂ * star Z₁ = 0 ↔ K₁ + K₂ R₂ = 0`. -/
theorem spatiallyCoherent_aligned_iff {N : ℕ} (K₁ K₂ : ℝ) (θ : Fin N → ℝ)
    (hZ1 : kuramotoMeanField N θ ≠ 0)
    (halign : kuramotoMeanField N (fun j ↦ 2 * θ j) * star (kuramotoMeanField N θ ^ 2) =
      ((kuramotoOrderParam N (fun j ↦ 2 * θ j) : ℝ) : ℂ) *
        ((‖kuramotoMeanField N θ‖ ^ 2 : ℝ) : ℂ)) :
    ((K₁ : ℂ) * kuramotoMeanField N θ +
        (K₂ : ℂ) * kuramotoMeanField N (fun j ↦ 2 * θ j) * star (kuramotoMeanField N θ) = 0 ↔
      K₁ + K₂ * kuramotoOrderParam N (fun j ↦ 2 * θ j) = 0) := by
  set Z₁ := kuramotoMeanField N θ; set Z₂ := kuramotoMeanField N (fun j ↦ 2 * θ j)
  set R₂ := kuramotoOrderParam N (fun j ↦ 2 * θ j)
  have hstar : star Z₁ ≠ 0 := star_ne_zero.mpr hZ1
  have hnorm : ((‖Z₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ1)
  have hprod : ((K₁ : ℂ) * Z₁ + (K₂ : ℂ) * Z₂ * star Z₁) * star Z₁ =
      (((K₁ + K₂ * R₂ : ℝ) : ℂ)) * ((‖Z₁‖ ^ 2 : ℝ) : ℂ) := by
    have hmc : Z₁ * star Z₁ = ((‖Z₁‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' Z₁
    have hsq : Z₂ * (star Z₁ * star Z₁) = ((R₂ : ℝ) : ℂ) * ((‖Z₁‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [pow_two, star_mul] using halign
    calc ((K₁ : ℂ) * Z₁ + (K₂ : ℂ) * Z₂ * star Z₁) * star Z₁
        = (K₁ : ℂ) * (Z₁ * star Z₁) + (K₂ : ℂ) * (Z₂ * (star Z₁ * star Z₁)) := by ring
      _ = (K₁ : ℂ) * ((‖Z₁‖ ^ 2 : ℝ) : ℂ) +
            (K₂ : ℂ) * (((R₂ : ℝ) : ℂ) * ((‖Z₁‖ ^ 2 : ℝ) : ℂ)) := by rw [hmc, hsq]
      _ = (((K₁ + K₂ * R₂ : ℝ) : ℂ)) * ((‖Z₁‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  constructor
  · intro h
    have h0 : (((K₁ + K₂ * R₂ : ℝ) : ℂ)) * ((‖Z₁‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← hprod, h, zero_mul]
    exact Complex.ofReal_injective ((mul_eq_zero.mp h0).resolve_right hnorm)
  · intro h
    have h0 : ((K₁ : ℂ) * Z₁ + (K₂ : ℂ) * Z₂ * star Z₁) * star Z₁ = 0 := by
      rw [hprod, h, Complex.ofReal_zero, zero_mul]
    exact (mul_eq_zero.mp h0).resolve_right hstar

/-- Parameter region equivalence for `0 < K₁` and `0 < R₂ < 1` in the phase-aligned reduction. -/
theorem spatiallyCoherent_region_iff {K₁ K₂ : ℝ} (hK1 : 0 < K₁) :
    (∃ R₂ : ℝ, 0 < R₂ ∧ R₂ < 1 ∧ K₁ + K₂ * R₂ = 0) ↔
      K₂ < 0 ∧ 0 < -K₁ / K₂ ∧ -K₁ / K₂ < 1 := by
  constructor
  · rintro ⟨R₂, hR0, hR1, heq⟩
    have hK2 : K₂ < 0 := by nlinarith
    have hR : R₂ = -K₁ / K₂ := by field_simp [hK2.ne]; linarith
    rw [← hR]; exact ⟨hK2, hR0, hR1⟩
  · rintro ⟨hK2, h0, h1⟩; refine ⟨-K₁ / K₂, h0, h1, ?_⟩; field_simp [hK2.ne]; ring

/-- Source erratum counterexample on `Fin 4`: `θ = ![0, π/3, π, 4π/3]` satisfies
`0 < R₂ < 1`, `Z₁ = 0`, and `IsEquilibrium 1 1 1 0 0 0 0 0 θ` (all couplings positive!),
yet `1 + 1 * R₂ ≠ 0` and `(1 : ℂ) + (1 : ℂ) * Z₂ ≠ 0`. -/
theorem exists_spatiallyCoherent_erratum_counterexample :
    ∃ θ : Fin 4 → ℝ,
      0 < kuramotoOrderParam 4 (fun j ↦ 2 * θ j) ∧
      kuramotoOrderParam 4 (fun j ↦ 2 * θ j) < 1 ∧
      IsEquilibrium 1 1 1 0 0 0 0 0 θ ∧
      1 + 1 * kuramotoOrderParam 4 (fun j ↦ 2 * θ j) ≠ 0 ∧
      (1 : ℂ) + (1 : ℂ) * kuramotoMeanField 4 (fun j ↦ 2 * θ j) ≠ 0 := by
  let θ : Fin 4 → ℝ := ![0, Real.pi / 3, Real.pi, 4 * Real.pi / 3]
  have hθ0 : θ 0 = 0 := rfl; have hθ1 : θ 1 = Real.pi / 3 := rfl
  have hθ2 : θ 2 = Real.pi := rfl; have hθ3 : θ 3 = 4 * Real.pi / 3 := rfl
  have h43 : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  have h2_23 : 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
  have h2_83 : 2 * (4 * Real.pi / 3) = (Real.pi - Real.pi / 3) + 2 * Real.pi := by ring
  have hZ1 : kuramotoMeanField 4 θ = 0 := by
    rw [kuramotoMeanField_def, Fin.sum_univ_four, hθ0, hθ1, hθ2, hθ3]
    simp_rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, h43, Real.cos_add_pi,
      Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hZ2 : kuramotoMeanField 4 (fun j ↦ 2 * θ j) =
      (1 / 4 : ℂ) + (Real.sqrt 3 / 4 : ℂ) * Complex.I := by
    rw [kuramotoMeanField_def, Fin.sum_univ_four, hθ0, hθ1, hθ2, hθ3]
    simp_rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_two_pi, Real.sin_two_pi,
      h2_23, h2_83, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hR2 : kuramotoOrderParam 4 (fun j ↦ 2 * θ j) = 1 / 2 := by
    rw [kuramotoOrderParam_def, hZ2, Complex.norm_def, Complex.normSq_apply]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    norm_num
    rw [show (1 / 16 : ℝ) + Real.sqrt 3 / 4 * (Real.sqrt 3 / 4) = (1 / 2) ^ 2 by nlinarith [h3],
      Real.sqrt_sq (by norm_num)]
  have heq : IsEquilibrium 1 1 1 0 0 0 0 0 θ :=
    spatiallyCoherent_equilibrium_of_complex_eq_zero 1 1 1 0 0 θ (by simp [hZ1])
  refine ⟨θ, ?_, ?_, heq, ?_, ?_⟩
  · rw [hR2]; norm_num
  · rw [hR2]; norm_num
  · rw [hR2]; norm_num
  · rw [hZ2]; intro h0; have hre := congrArg Complex.re h0; norm_num at hre

end SpatiallyCoherent

end Papers.arxiv_2504_16599
