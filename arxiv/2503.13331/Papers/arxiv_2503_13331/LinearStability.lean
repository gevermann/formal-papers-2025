module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, "Bifurcations and Intermittency in
   Coupled Dissipative Kicked Rotors", arXiv:2503.13331 (v2), https://arxiv.org/abs/2503.13331,
   DOI: https://doi.org/10.1063/5.0271877. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13331.CoupledRotors
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Linear Stability Analysis of the Coupled Kicked Rotors

This module formalizes Appendix B (Linear stability analysis for the coupled system) of Jin Yan,
*Bifurcations and Intermittency in Coupled Dissipative Kicked Rotors* (`arXiv:2503.13331v2`),
covering:
- The linearization of the `N`-rotor coupled system `coupledRotorMapLift` at the synchronized zero
  equilibrium `(p_j, θ_j) = (0, 0)` (established rigorously via its Fréchet derivative
  `hasFDerivAt_coupledRotorMapLift_zero` and complexification `linearizedCoupledStep_ofReal`) and
  its discrete Fourier modal decomposition along wavenumbers `w = 2 π l / N` (`l = 0, …, N - 1`),
  yielding the `2 × 2` modal Jacobian `fourierModeMatrix`.
- The modal characteristic polynomial `\lambda^2 - [\gamma + 1 - 2 J (1 - \cos w) - K_0] \lambda
  + \gamma = 0` (Eq. (6)) and explicit eigenvalue branches `\lambda_w^{\pm}`.
- Modulus bounds across all Fourier modes for `0 < γ < 1`, `K₀ > 0`, and `J ≥ 0`:
  `‖\lambda_w^+‖ < 1` uniformly in `w`, `‖\lambda_w^-‖ ≤ ‖\lambda_\pi^-‖`, and the critical
  period-doubling transition `\lambda_\pi^- = -1 ↔ K₀ = K₀^* = -4 J + 2 (γ + 1)`
  (critical stability curve), realized at mode index `l = N / 2` for even `N > 0`.
- Strict linear stability (`‖\lambda_w^{\pm}‖ < 1` for all `w`) when `K₀ < K₀^*` and linear
  instability (`\mathrm{Re}(\lambda_\pi^-) < -1`, `‖\lambda_\pi^-‖ > 1`) when `K₀ > K₀^*`.
- The derivative and `A → -∞` asymptotics of the real negative eigenvalue branch
  `f(A) = (1 / 2) (A - \sqrt{A^2 - 4 \gamma})`, including the explicit refutation
  `not_tendsto_deriv_negBranchReal_atBot`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2503.13331».linearizedCoupledStep`,
  `Papers.«arxiv-2503.13331».linearizedCoupledStepReal`,
  `Papers.«arxiv-2503.13331».linearizedCoupledStepCLM`,
  `Papers.«arxiv-2503.13331».hasFDerivAt_coupledRotorMapLift_zero`,
  `Papers.«arxiv-2503.13331».linearizedCoupledStep_ofReal`,
  `Papers.«arxiv-2503.13331».fourierModeFreq`, `Papers.«arxiv-2503.13331».fourierModeMatrix`,
  `Papers.«arxiv-2503.13331».linearizedCoupledStep_fourier_mode`: linearized coupled dynamics,
  Fréchet-derivative bridge from `coupledRotorMapLift` at `(0, 0)`, and exact reduction on
  discrete Fourier modes.
- `Papers.«arxiv-2503.13331».modeTraceParam`, `Papers.«arxiv-2503.13331».det_fourierModeMatrix`,
  `Papers.«arxiv-2503.13331».trace_fourierModeMatrix`,
  `Papers.«arxiv-2503.13331».det_scalar_sub_fourierModeMatrix`,
  `Papers.«arxiv-2503.13331».det_scalar_sub_fourierModeMatrix_complex`,
  `Papers.«arxiv-2503.13331».modeDiscriminant`, `Papers.«arxiv-2503.13331».modeEigenvaluePlus`,
  `Papers.«arxiv-2503.13331».modeEigenvalueMinus`: modal characteristic equation and eigenvalues.
- `Papers.«arxiv-2503.13331».norm_modeEigenvalue_of_disc_nonpos`,
  `Papers.«arxiv-2503.13331».norm_modeEigenvaluePlus_lt_one`,
  `Papers.«arxiv-2503.13331».norm_modeEigenvalueMinus_le_pi`,
  `Papers.«arxiv-2503.13331».modeEigenvalueMinus_pi_eq_neg_one_iff`,
  `Papers.«arxiv-2503.13331».linear_stability_subcritical`,
  `Papers.«arxiv-2503.13331».linear_instability_supercritical`,
  `Papers.«arxiv-2503.13331».fourierModeFreq_half_eq_pi`: modal stability bounds, critical
  transition at `w = π`, and spatial period-2 mode correspondence.
- `Papers.«arxiv-2503.13331».negBranchReal`, `Papers.«arxiv-2503.13331».deriv_negBranchReal_gt_one`,
  `Papers.«arxiv-2503.13331».tendsto_deriv_negBranchReal_atBot`,
  `Papers.«arxiv-2503.13331».not_tendsto_deriv_negBranchReal_atBot`,
  `Papers.«arxiv-2503.13331».tendsto_negBranchReal_atBot`: derivative lower bound, refutation of
  divergence to `-∞`, and `A → -∞` asymptotics of `f(A)`.

## Source correspondence

From `mainArxiv2.tex` (Appendix B, Linear stability analysis for the coupled system):
- Linearized equations, Fréchet derivative at `(0, 0)`, and Fourier mode reduction:
  `linearizedCoupledStepReal`, `linearizedCoupledStepCLM`, `hasFDerivAt_coupledRotorMapLift_zero`,
  `linearizedCoupledStep_ofReal`, `linearizedCoupledStep`, `fourierModeFreq`, `fourierModeMatrix`,
  `linearizedCoupledStep_fourier_mode`.
- Modal characteristic equation (Eq. (6)) and eigenvalues `\lambda_w^{\pm}`:
  `modeTraceParam`, `det_fourierModeMatrix`, `trace_fourierModeMatrix`,
  `det_scalar_sub_fourierModeMatrix`, `det_scalar_sub_fourierModeMatrix_complex`,
  `modeDiscriminant`, `modeEigenvaluePlus`, `modeEigenvalueMinus`,
  `modeEigenvaluePlus_is_root`, `modeEigenvalueMinus_is_root`,
  `det_scalar_sub_fourierModeMatrix_modeEigenvaluePlus`,
  `det_scalar_sub_fourierModeMatrix_modeEigenvalueMinus`,
  `modeEigenvaluePlus_add_minus`, `modeEigenvaluePlus_mul_minus`.
- Modal stability bounds and critical boundary `K₀* = -4 J + 2 (γ + 1)` (Eq. (4)):
  `norm_modeEigenvalue_of_disc_nonpos`, `norm_modeEigenvaluePlus_lt_one`,
  `norm_modeEigenvalueMinus_le_pi`, `modeEigenvalueMinus_pi_eq_neg_one_iff`,
  `linear_stability_subcritical`, `linear_instability_supercritical`, `fourierModeFreq_half_eq_pi`.
- Real negative branch `f(A)` analysis: `negBranchReal`, `hasDerivAt_negBranchReal`,
  `deriv_negBranchReal_gt_one`, `tendsto_deriv_negBranchReal_atBot`,
  `not_tendsto_deriv_negBranchReal_atBot`, `tendsto_negBranchReal_atBot`.
-/

public section

namespace Papers.arxiv_2503_13331

open Filter Topology
open scoped Matrix

/-! ### Linearized coupled dynamics and discrete Fourier modes -/

section LinearizedSystem

/-- Linearized time-one step of `N` nearest-neighbor coupled dissipative kicked rotors around
the synchronized zero equilibrium `(p_j, θ_j) = (0, 0)`. -/
noncomputable def linearizedCoupledStep {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℂ) × (ZMod N → ℂ)) : (ZMod N → ℂ) × (ZMod N → ℂ) :=
  let p' : ZMod N → ℂ := fun j ↦
    (γ : ℂ) * s.1 j - (J : ℂ) * (2 * s.2 j - s.2 (j - 1) - s.2 (j + 1)) - (K₀ : ℂ) * s.2 j
  (p', fun j ↦ s.2 j + p' j)

/-- Definitional equality for `linearizedCoupledStep`. -/
theorem linearizedCoupledStep_def {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℂ) × (ZMod N → ℂ)) :
    linearizedCoupledStep γ K₀ J s =
      (fun j ↦ (γ : ℂ) * s.1 j - (J : ℂ) * (2 * s.2 j - s.2 (j - 1) - s.2 (j + 1)) -
        (K₀ : ℂ) * s.2 j,
       fun j ↦ s.2 j + ((γ : ℂ) * s.1 j -
        (J : ℂ) * (2 * s.2 j - s.2 (j - 1) - s.2 (j + 1)) - (K₀ : ℂ) * s.2 j)) := by
  rfl

/-- First (momentum) coordinate of `linearizedCoupledStep`. -/
@[simp, grind =]
theorem linearizedCoupledStep_fst {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℂ) × (ZMod N → ℂ)) (j : ZMod N) :
    (linearizedCoupledStep γ K₀ J s).1 j =
      (γ : ℂ) * s.1 j - (J : ℂ) * (2 * s.2 j - s.2 (j - 1) - s.2 (j + 1)) - (K₀ : ℂ) * s.2 j := by
  rfl

/-- Second (angular) coordinate of `linearizedCoupledStep`. -/
@[simp, grind =]
theorem linearizedCoupledStep_snd {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℂ) × (ZMod N → ℂ)) (j : ZMod N) :
    (linearizedCoupledStep γ K₀ J s).2 j = s.2 j + (linearizedCoupledStep γ K₀ J s).1 j := by
  rfl

/-- Additivity of `linearizedCoupledStep` for Fourier mode superposition. -/
theorem linearizedCoupledStep_add {N : ℕ} (γ K₀ J : ℝ)
    (s₁ s₂ : (ZMod N → ℂ) × (ZMod N → ℂ)) :
    linearizedCoupledStep γ K₀ J (s₁.1 + s₂.1, s₁.2 + s₂.2) =
      ((linearizedCoupledStep γ K₀ J s₁).1 + (linearizedCoupledStep γ K₀ J s₂).1,
       (linearizedCoupledStep γ K₀ J s₁).2 + (linearizedCoupledStep γ K₀ J s₂).2) := by
  ext j <;> simp <;> ring

/-- Complex scalar homogeneity of `linearizedCoupledStep`. -/
theorem linearizedCoupledStep_smul {N : ℕ} (γ K₀ J : ℝ) (c : ℂ)
    (s : (ZMod N → ℂ) × (ZMod N → ℂ)) :
    linearizedCoupledStep γ K₀ J (c • s.1, c • s.2) =
      (c • (linearizedCoupledStep γ K₀ J s).1, c • (linearizedCoupledStep γ K₀ J s).2) := by
  ext j <;> simp <;> ring

/-- Real-valued linearized time-one step of `N` nearest-neighbor coupled dissipative kicked rotors
around the synchronized zero equilibrium `(p_j, θ_j) = (0, 0)` on `(ZMod N → ℝ) × (ZMod N → ℝ)`. -/
noncomputable def linearizedCoupledStepReal {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → ℝ)) : (ZMod N → ℝ) × (ZMod N → ℝ) :=
  let p' : ZMod N → ℝ := fun j ↦
    γ * s.1 j - J * (2 * s.2 j - s.2 (j - 1) - s.2 (j + 1)) - K₀ * s.2 j
  (p', fun j ↦ s.2 j + p' j)

/-- Definitional equality for `linearizedCoupledStepReal`. -/
theorem linearizedCoupledStepReal_def {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → ℝ)) :
    linearizedCoupledStepReal γ K₀ J s =
      (fun j ↦ γ * s.1 j - J * (2 * s.2 j - s.2 (j - 1) - s.2 (j + 1)) - K₀ * s.2 j,
       fun j ↦ s.2 j + (γ * s.1 j -
        J * (2 * s.2 j - s.2 (j - 1) - s.2 (j + 1)) - K₀ * s.2 j)) := by
  rfl

/-- First (momentum) coordinate of `linearizedCoupledStepReal`. -/
@[simp, grind =]
theorem linearizedCoupledStepReal_fst {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → ℝ)) (j : ZMod N) :
    (linearizedCoupledStepReal γ K₀ J s).1 j =
      γ * s.1 j - J * (2 * s.2 j - s.2 (j - 1) - s.2 (j + 1)) - K₀ * s.2 j := by
  rfl

/-- Second (angular) coordinate of `linearizedCoupledStepReal`. -/
@[simp, grind =]
theorem linearizedCoupledStepReal_snd {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → ℝ)) (j : ZMod N) :
    (linearizedCoupledStepReal γ K₀ J s).2 j =
      s.2 j + (linearizedCoupledStepReal γ K₀ J s).1 j := by
  rfl

/-- Complexifying a real perturbation `(dp, dθ)` intertwines `linearizedCoupledStepReal` with
`linearizedCoupledStep`. -/
theorem linearizedCoupledStep_ofReal {N : ℕ} (γ K₀ J : ℝ) (dp dθ : ZMod N → ℝ) :
    linearizedCoupledStep γ K₀ J (fun j ↦ (dp j : ℂ), fun j ↦ (dθ j : ℂ)) =
      (fun j ↦ ((linearizedCoupledStepReal γ K₀ J (dp, dθ)).1 j : ℂ),
       fun j ↦ ((linearizedCoupledStepReal γ K₀ J (dp, dθ)).2 j : ℂ)) := by
  ext j <;> simp

/-- Continuous linear map realizing `linearizedCoupledStepReal γ K₀ J` on
`(ZMod N → ℝ) × (ZMod N → ℝ)`. -/
noncomputable def linearizedCoupledStepCLM {N : ℕ} (γ K₀ J : ℝ) :
    ((ZMod N → ℝ) × (ZMod N → ℝ)) →L[ℝ] ((ZMod N → ℝ) × (ZMod N → ℝ)) :=
  let pProj (j : ZMod N) : ((ZMod N → ℝ) × (ZMod N → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (ZMod N → ℝ) (ZMod N → ℝ))
  let θProj (j : ZMod N) : ((ZMod N → ℝ) × (ZMod N → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (ZMod N → ℝ) (ZMod N → ℝ))
  let pPrime : ((ZMod N → ℝ) × (ZMod N → ℝ)) →L[ℝ] (ZMod N → ℝ) :=
    ContinuousLinearMap.pi fun j ↦
      γ • pProj j - K₀ • θProj j + J • ((θProj (j - 1) - θProj j) + (θProj (j + 1) - θProj j))
  let θPrime : ((ZMod N → ℝ) × (ZMod N → ℝ)) →L[ℝ] (ZMod N → ℝ) :=
    ContinuousLinearMap.snd ℝ (ZMod N → ℝ) (ZMod N → ℝ) + pPrime
  pPrime.prod θPrime

/-- Evaluation of `linearizedCoupledStepCLM` coincides with `linearizedCoupledStepReal`. -/
@[simp, grind =]
theorem linearizedCoupledStepCLM_apply {N : ℕ} (γ K₀ J : ℝ)
    (s : (ZMod N → ℝ) × (ZMod N → ℝ)) :
    linearizedCoupledStepCLM γ K₀ J s = linearizedCoupledStepReal γ K₀ J s := by
  ext j <;> simp [linearizedCoupledStepCLM, smul_eq_mul] <;> ring

/-- First (momentum) coordinate of `linearizedCoupledStepCLM`. -/
theorem linearizedCoupledStepCLM_fst {N : ℕ} (γ K₀ J : ℝ)
    (dp dθ : ZMod N → ℝ) (j : ZMod N) :
    (linearizedCoupledStepCLM γ K₀ J (dp, dθ)).1 j =
      γ * dp j - J * (2 * dθ j - dθ (j - 1) - dθ (j + 1)) - K₀ * dθ j := by
  simp

/-- Second (angular) coordinate of `linearizedCoupledStepCLM`. -/
theorem linearizedCoupledStepCLM_snd {N : ℕ} (γ K₀ J : ℝ)
    (dp dθ : ZMod N → ℝ) (j : ZMod N) :
    (linearizedCoupledStepCLM γ K₀ J (dp, dθ)).2 j =
      dθ j + (linearizedCoupledStepCLM γ K₀ J (dp, dθ)).1 j := by
  simp

/-- The Fréchet derivative of the lifted coupled rotor map `coupledRotorMapLift γ K₀ J` at the
synchronized zero equilibrium `(0, 0)` equals `linearizedCoupledStepCLM γ K₀ J`. -/
theorem hasFDerivAt_coupledRotorMapLift_zero {N : ℕ} [NeZero N] (γ K₀ J : ℝ) :
    HasFDerivAt (coupledRotorMapLift (N := N) γ K₀ J)
      (linearizedCoupledStepCLM γ K₀ J) (0, 0) := by
  let pProj (j : ZMod N) : ((ZMod N → ℝ) × (ZMod N → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (ZMod N → ℝ) (ZMod N → ℝ))
  let θProj (j : ZMod N) : ((ZMod N → ℝ) × (ZMod N → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod N ↦ ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (ZMod N → ℝ) (ZMod N → ℝ))
  have hp : ∀ j : ZMod N,
      HasFDerivAt (fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ s.1 j) (pProj j) (0, 0) :=
    hasFDerivAt_pi'.mp (hasFDerivAt_fst (𝕜 := ℝ) (E := ZMod N → ℝ) (F := ZMod N → ℝ)
      (p := (0, 0)))
  have hθ : ∀ j : ZMod N,
      HasFDerivAt (fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ s.2 j) (θProj j) (0, 0) :=
    hasFDerivAt_pi'.mp (hasFDerivAt_snd (𝕜 := ℝ) (E := ZMod N → ℝ) (F := ZMod N → ℝ)
      (p := (0, 0)))
  have hsin : ∀ j : ZMod N,
      HasFDerivAt (fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ Real.sin (s.2 j)) (θProj j) (0, 0) := by
    intro j
    have h1 := (Real.hasDerivAt_sin ((0 : ZMod N → ℝ) j)).comp_hasFDerivAt (0, 0) (hθ j)
    have h2 : Real.cos ((0 : ZMod N → ℝ) j) • θProj j = θProj j := by simp
    rw [h2] at h1
    exact h1
  have hsin_pred : ∀ j : ZMod N,
      HasFDerivAt (fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ Real.sin (s.2 (j - 1) - s.2 j))
        (θProj (j - 1) - θProj j) (0, 0) := by
    intro j
    have hsub := (hθ (j - 1)).sub (hθ j)
    have hfn :
        ((fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ s.2 (j - 1)) -
          fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ s.2 j) =
        fun s ↦ s.2 (j - 1) - s.2 j := rfl
    rw [hfn] at hsub
    have h1 :=
      (Real.hasDerivAt_sin ((0 : ZMod N → ℝ) (j - 1) - (0 : ZMod N → ℝ) j)).comp_hasFDerivAt
        (0, 0) hsub
    have h2 : Real.cos ((0 : ZMod N → ℝ) (j - 1) - (0 : ZMod N → ℝ) j) •
        (θProj (j - 1) - θProj j) = θProj (j - 1) - θProj j := by simp
    rw [h2] at h1
    exact h1
  have hsin_succ : ∀ j : ZMod N,
      HasFDerivAt (fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ Real.sin (s.2 (j + 1) - s.2 j))
        (θProj (j + 1) - θProj j) (0, 0) := by
    intro j
    have hsub := (hθ (j + 1)).sub (hθ j)
    have hfn :
        ((fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ s.2 (j + 1)) -
          fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ s.2 j) =
        fun s ↦ s.2 (j + 1) - s.2 j := rfl
    rw [hfn] at hsub
    have h1 :=
      (Real.hasDerivAt_sin ((0 : ZMod N → ℝ) (j + 1) - (0 : ZMod N → ℝ) j)).comp_hasFDerivAt
        (0, 0) hsub
    have h2 : Real.cos ((0 : ZMod N → ℝ) (j + 1) - (0 : ZMod N → ℝ) j) •
        (θProj (j + 1) - θProj j) = θProj (j + 1) - θProj j := by simp
    rw [h2] at h1
    exact h1
  have hp' : ∀ j : ZMod N,
      HasFDerivAt (fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ (coupledRotorMapLift γ K₀ J s).1 j)
        (γ • pProj j - K₀ • θProj j +
          J • ((θProj (j - 1) - θProj j) + (θProj (j + 1) - θProj j))) (0, 0) := by
    intro j
    have hcoord := (((hp j).const_smul γ).sub ((hsin j).const_smul K₀)).add
      (((hsin_pred j).add (hsin_succ j)).const_smul J)
    have hfn :
        (((γ • fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ s.1 j) -
            K₀ • fun s ↦ Real.sin (s.2 j)) +
          J • ((fun s ↦ Real.sin (s.2 (j - 1) - s.2 j)) +
            fun s ↦ Real.sin (s.2 (j + 1) - s.2 j))) =
        fun s ↦ (coupledRotorMapLift γ K₀ J s).1 j := by
      ext s
      simp [coupledRotorMapLift_fst, smul_eq_mul]
      ring
    rwa [hfn] at hcoord
  have hp'Pi : HasFDerivAt
      (fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ (coupledRotorMapLift γ K₀ J s).1)
      (ContinuousLinearMap.pi fun j ↦
        γ • pProj j - K₀ • θProj j +
          J • ((θProj (j - 1) - θProj j) + (θProj (j + 1) - θProj j))) (0, 0) :=
    hasFDerivAt_pi.mpr hp'
  have hθ'Pi : HasFDerivAt
      (fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ (coupledRotorMapLift γ K₀ J s).2)
      (ContinuousLinearMap.snd ℝ (ZMod N → ℝ) (ZMod N → ℝ) +
        ContinuousLinearMap.pi fun j ↦
          γ • pProj j - K₀ • θProj j +
            J • ((θProj (j - 1) - θProj j) + (θProj (j + 1) - θProj j))) (0, 0) := by
    have hsum := (hasFDerivAt_snd (𝕜 := ℝ) (E := ZMod N → ℝ) (F := ZMod N → ℝ)
      (p := (0, 0))).add hp'Pi
    have hfn :
        (Prod.snd + fun s : (ZMod N → ℝ) × (ZMod N → ℝ) ↦
          (coupledRotorMapLift γ K₀ J s).1) =
        fun s ↦ (coupledRotorMapLift γ K₀ J s).2 := by
      ext s j
      simp [coupledRotorMapLift_snd, coupledRotorMapLift_fst]
    rwa [hfn] at hsum
  exact hp'Pi.prodMk hθ'Pi

/-- Discrete Fourier wavenumber `w = 2 π l / N` for mode `l : ℕ` on a periodic chain of length
`N`. -/
noncomputable def fourierModeFreq (N l : ℕ) : ℝ :=
  2 * Real.pi * (l : ℝ) / (N : ℝ)

/-- Definitional equality for `fourierModeFreq`. -/
theorem fourierModeFreq_def (N l : ℕ) :
    fourierModeFreq N l = 2 * Real.pi * (l : ℝ) / (N : ℝ) := by
  rfl

/-- Pointwise evaluation of `fourierModeFreq`. -/
@[simp, grind =]
theorem fourierModeFreq_apply (N l : ℕ) :
    fourierModeFreq N l = 2 * Real.pi * (l : ℝ) / (N : ℝ) := by
  rfl

/-- The homogeneous mode `l = 0` has wavenumber `w = 0`. -/
theorem fourierModeFreq_zero (N : ℕ) : fourierModeFreq N 0 = 0 := by
  simp

/-- For even `N > 0`, the half-chain mode index `l = N / 2` corresponds to wavenumber `w = π`,
which alternates sign from site to site. -/
theorem fourierModeFreq_half_eq_pi {N : ℕ} (hN : Even N) (hN_pos : 0 < N) :
    fourierModeFreq N (N / 2) = Real.pi := by
  obtain ⟨k, hk⟩ := hN
  have hk_pos : 0 < k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhalf : N / 2 = k := by omega
  rw [fourierModeFreq_def, hhalf, hk, ← two_mul]
  push_cast
  field_simp [hk_ne]

/-- Two-by-two modal evolution matrix acting on Fourier amplitudes `(P_w, Θ_w)` at wavenumber
`w`. -/
noncomputable def fourierModeMatrix (γ K₀ J w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![γ, -(2 * J * (1 - Real.cos w) + K₀)],
    ![γ, 1 - (2 * J * (1 - Real.cos w) + K₀)]]

/-- Definitional equality for `fourierModeMatrix`. -/
theorem fourierModeMatrix_def (γ K₀ J w : ℝ) :
    fourierModeMatrix γ K₀ J w =
      Matrix.of ![![γ, -(2 * J * (1 - Real.cos w) + K₀)],
        ![γ, 1 - (2 * J * (1 - Real.cos w) + K₀)]] := by
  rfl

/-- Entrywise evaluation of `fourierModeMatrix`. -/
@[simp, grind =]
theorem fourierModeMatrix_apply (γ K₀ J w : ℝ) :
    fourierModeMatrix γ K₀ J w =
      Matrix.of ![![γ, -(2 * J * (1 - Real.cos w) + K₀)],
        ![γ, 1 - (2 * J * (1 - Real.cos w) + K₀)]] := by
  rfl

private theorem fourier_exp_period {N : ℕ} [NeZero N] (l : ℕ) (m : ℕ) :
    Complex.exp (Complex.I * (fourierModeFreq N l : ℂ) * ((m % N : ℕ) : ℂ)) =
      Complex.exp (Complex.I * (fourierModeFreq N l : ℂ) * (m : ℂ)) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdiv : m = N * (m / N) + m % N := (Nat.div_add_mod m N).symm
  have hcast : (m : ℂ) = (N : ℂ) * ((m / N : ℕ) : ℂ) + ((m % N : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have hexp :
      Complex.I * (fourierModeFreq N l : ℂ) * (m : ℂ) =
        ((l * (m / N) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
          Complex.I * (fourierModeFreq N l : ℂ) * ((m % N : ℕ) : ℂ) := by
    rw [hcast, fourierModeFreq_def]
    push_cast
    field_simp [hN_ne]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

private theorem fourier_mode_succ {N : ℕ} [NeZero N] (l : ℕ) (j : ZMod N) :
    Complex.exp (Complex.I * (fourierModeFreq N l : ℂ) * ((j + 1).val : ℂ)) =
      Complex.exp (Complex.I * (fourierModeFreq N l : ℂ) * (j.val : ℂ)) *
        Complex.exp (Complex.I * (fourierModeFreq N l : ℂ)) := by
  have hval : (j + 1).val = (j.val + 1) % N := by
    rw [ZMod.val_add, ← Nat.cast_one, ZMod.val_natCast, Nat.add_mod_mod]
  rw [hval, fourier_exp_period, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Complex.exp_add]

private theorem fourier_mode_pred {N : ℕ} [NeZero N] (l : ℕ) (j : ZMod N) :
    Complex.exp (Complex.I * (fourierModeFreq N l : ℂ) * ((j - 1).val : ℂ)) =
      Complex.exp (Complex.I * (fourierModeFreq N l : ℂ) * (j.val : ℂ)) *
        Complex.exp (-(Complex.I * (fourierModeFreq N l : ℂ))) := by
  have hstep := fourier_mode_succ l (j - 1)
  rw [sub_add_cancel] at hstep
  have hcancel :
      Complex.exp (Complex.I * (fourierModeFreq N l : ℂ)) *
        Complex.exp (-(Complex.I * (fourierModeFreq N l : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc
    Complex.exp (Complex.I * (fourierModeFreq N l : ℂ) * ((j - 1).val : ℂ))
      = Complex.exp (Complex.I * (fourierModeFreq N l : ℂ) * ((j - 1).val : ℂ)) * 1 :=
        (mul_one _).symm
    _ = Complex.exp (Complex.I * (fourierModeFreq N l : ℂ) * ((j - 1).val : ℂ)) *
          (Complex.exp (Complex.I * (fourierModeFreq N l : ℂ)) *
            Complex.exp (-(Complex.I * (fourierModeFreq N l : ℂ)))) := by
        rw [hcancel]
    _ = Complex.exp (Complex.I * (fourierModeFreq N l : ℂ) * (j.val : ℂ)) *
          Complex.exp (-(Complex.I * (fourierModeFreq N l : ℂ))) := by
        rw [← mul_assoc, ← hstep]

/-- On a single discrete Fourier mode `(P e^{i w j}, Θ e^{i w j})` with `w = 2 π l / N`, the
linearized coupled step acts by left multiplication with `fourierModeMatrix γ K₀ J w`. -/
theorem linearizedCoupledStep_fourier_mode {N : ℕ} [NeZero N] (γ K₀ J : ℝ) (l : ℕ)
    (P Θ : ℂ) :
    let w := fourierModeFreq N l
    let mode : ZMod N → ℂ := fun j ↦ Complex.exp (Complex.I * (w : ℂ) * (j.val : ℂ))
    let P' := (γ : ℂ) * P - (2 * (J : ℂ) * (1 - (Real.cos w : ℂ)) + (K₀ : ℂ)) * Θ
    let Θ' := (γ : ℂ) * P +
      (1 - (2 * (J : ℂ) * (1 - (Real.cos w : ℂ)) + (K₀ : ℂ))) * Θ
    linearizedCoupledStep γ K₀ J (fun j ↦ P * mode j, fun j ↦ Θ * mode j) =
      (fun j ↦ P' * mode j, fun j ↦ Θ' * mode j) ∧
    ![P', Θ'] = (fourierModeMatrix γ K₀ J w).map Complex.ofReal *ᵥ ![P, Θ] := by
  dsimp only
  set w : ℝ := fourierModeFreq N l
  set mode : ZMod N → ℂ := fun j ↦ Complex.exp (Complex.I * (w : ℂ) * (j.val : ℂ))
  have hcos :
      Complex.exp (Complex.I * (w : ℂ)) + Complex.exp (-(Complex.I * (w : ℂ))) =
        2 * (Real.cos w : ℂ) := by
    have h1 : Complex.I * (w : ℂ) = (w : ℂ) * Complex.I := mul_comm _ _
    have h2 : -((w : ℂ) * Complex.I) = (-(w : ℂ)) * Complex.I := by ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos]
    ring
  have hlap : ∀ j : ZMod N,
      2 * (Θ * mode j) - Θ * mode (j - 1) - Θ * mode (j + 1) =
        2 * (1 - (Real.cos w : ℂ)) * Θ * mode j := by
    intro j
    have hpred : mode (j - 1) = mode j * Complex.exp (-(Complex.I * (w : ℂ))) :=
      fourier_mode_pred l j
    have hsucc : mode (j + 1) = mode j * Complex.exp (Complex.I * (w : ℂ)) :=
      fourier_mode_succ l j
    rw [hpred, hsucc]
    calc
      2 * (Θ * mode j) - Θ * (mode j * Complex.exp (-(Complex.I * (w : ℂ)))) -
          Θ * (mode j * Complex.exp (Complex.I * (w : ℂ)))
        = Θ * mode j *
            (2 - (Complex.exp (Complex.I * (w : ℂ)) + Complex.exp (-(Complex.I * (w : ℂ))))) := by
          ring
      _ = Θ * mode j * (2 - 2 * (Real.cos w : ℂ)) := by rw [hcos]
      _ = 2 * (1 - (Real.cos w : ℂ)) * Θ * mode j := by ring
  refine ⟨?_, ?_⟩
  · ext j
    · rw [linearizedCoupledStep_fst, hlap]
      ring
    · rw [linearizedCoupledStep_snd, linearizedCoupledStep_fst, hlap]
      ring
  · ext i
    fin_cases i <;>
      simp [fourierModeMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

end LinearizedSystem

/-! ### Modal characteristic equation and eigenvalues -/

section CharacteristicEquation

/-- Trace parameter `A(w) = γ + 1 - 2 J (1 - cos w) - K₀` of `fourierModeMatrix γ K₀ J w`. -/
noncomputable def modeTraceParam (γ K₀ J w : ℝ) : ℝ :=
  γ + 1 - 2 * J * (1 - Real.cos w) - K₀

/-- Definitional equality for `modeTraceParam`. -/
theorem modeTraceParam_def (γ K₀ J w : ℝ) :
    modeTraceParam γ K₀ J w = γ + 1 - 2 * J * (1 - Real.cos w) - K₀ := by
  rfl

/-- Pointwise evaluation of `modeTraceParam`. -/
@[simp, grind =]
theorem modeTraceParam_apply (γ K₀ J w : ℝ) :
    modeTraceParam γ K₀ J w = γ + 1 - 2 * J * (1 - Real.cos w) - K₀ := by
  rfl

/-- At `w = 0`, `modeTraceParam` reduces to `γ + 1 - K₀`. -/
theorem modeTraceParam_zero (γ K₀ J : ℝ) :
    modeTraceParam γ K₀ J 0 = γ + 1 - K₀ := by
  simp

/-- At `w = π`, `modeTraceParam` reduces to `γ + 1 - 4 J - K₀`. -/
theorem modeTraceParam_pi (γ K₀ J : ℝ) :
    modeTraceParam γ K₀ J Real.pi = γ + 1 - 4 * J - K₀ := by
  simp only [modeTraceParam_def, Real.cos_pi]
  ring

/-- For `J ≥ 0`, the trace parameter `A(w)` attains its minimum over all `w : ℝ` at `w = π`. -/
theorem modeTraceParam_pi_le (γ K₀ J : ℝ) (hJ : 0 ≤ J) (w : ℝ) :
    modeTraceParam γ K₀ J Real.pi ≤ modeTraceParam γ K₀ J w := by
  have hcos : -1 ≤ Real.cos w := Real.neg_one_le_cos w
  rw [modeTraceParam_pi, modeTraceParam_def]
  nlinarith

/-- For `K₀ > 0` and `J ≥ 0`, the trace parameter satisfies `A(w) < γ + 1` for all `w : ℝ`. -/
theorem modeTraceParam_lt_one_add_gamma (γ K₀ J : ℝ) (hK₀ : 0 < K₀) (hJ : 0 ≤ J) (w : ℝ) :
    modeTraceParam γ K₀ J w < γ + 1 := by
  have hcos : Real.cos w ≤ 1 := Real.cos_le_one w
  rw [modeTraceParam_def]
  nlinarith

/-- Determinant of the `2 × 2` modal evolution matrix equals `γ`. -/
theorem det_fourierModeMatrix (γ K₀ J w : ℝ) :
    (fourierModeMatrix γ K₀ J w).det = γ := by
  rw [fourierModeMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Trace of the `2 × 2` modal evolution matrix equals `modeTraceParam γ K₀ J w`. -/
theorem trace_fourierModeMatrix (γ K₀ J w : ℝ) :
    Matrix.trace (fourierModeMatrix γ K₀ J w) = modeTraceParam γ K₀ J w := by
  rw [fourierModeMatrix_def, Matrix.trace_fin_two, modeTraceParam_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Characteristic polynomial `det(μ I - M(w)) = μ^2 - A(w) μ + γ` of the modal Jacobian. -/
theorem det_scalar_sub_fourierModeMatrix (γ K₀ J w μ : ℝ) :
    (Matrix.scalar (Fin 2) μ - fourierModeMatrix γ K₀ J w).det =
      μ ^ 2 - modeTraceParam γ K₀ J w * μ + γ := by
  rw [fourierModeMatrix_def, modeTraceParam_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne (fun _ : Fin 2 ↦ μ) (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne (fun _ : Fin 2 ↦ μ) (by decide : (1 : Fin 2) ≠ 0)]
  ring

/-- Complex characteristic polynomial `det(μ I - M(w)) = μ^2 - A(w) μ + γ` for `μ : ℂ`. -/
theorem det_scalar_sub_fourierModeMatrix_complex (γ K₀ J w : ℝ) (μ : ℂ) :
    (Matrix.scalar (Fin 2) μ - (fourierModeMatrix γ K₀ J w).map Complex.ofReal).det =
      μ ^ 2 - (modeTraceParam γ K₀ J w : ℂ) * μ + (γ : ℂ) := by
  rw [fourierModeMatrix_def, modeTraceParam_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne (fun _ : Fin 2 ↦ μ) (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne (fun _ : Fin 2 ↦ μ) (by decide : (1 : Fin 2) ≠ 0)]
  push_cast
  ring

/-- Discriminant `D(w) = A(w)^2 - 4 γ` of the modal characteristic quadratic. -/
noncomputable def modeDiscriminant (γ K₀ J w : ℝ) : ℝ :=
  (modeTraceParam γ K₀ J w) ^ 2 - 4 * γ

/-- Definitional equality for `modeDiscriminant`. -/
theorem modeDiscriminant_def (γ K₀ J w : ℝ) :
    modeDiscriminant γ K₀ J w = (modeTraceParam γ K₀ J w) ^ 2 - 4 * γ := by
  rfl

/-- Pointwise evaluation of `modeDiscriminant`. -/
@[simp, grind =]
theorem modeDiscriminant_apply (γ K₀ J w : ℝ) :
    modeDiscriminant γ K₀ J w = (modeTraceParam γ K₀ J w) ^ 2 - 4 * γ := by
  rfl

/-- Positive-sign branch `λ_w^+` of the modal characteristic equation. -/
noncomputable def modeEigenvaluePlus (γ K₀ J w : ℝ) : ℂ :=
  let A : ℂ := (modeTraceParam γ K₀ J w : ℂ)
  let D : ℝ := modeDiscriminant γ K₀ J w
  if 0 ≤ D then
    (1 / 2 : ℂ) * (A + (Real.sqrt D : ℂ))
  else
    (1 / 2 : ℂ) * (A + Complex.I * (Real.sqrt (-D) : ℂ))

/-- Definitional equality for `modeEigenvaluePlus`. -/
theorem modeEigenvaluePlus_def (γ K₀ J w : ℝ) :
    modeEigenvaluePlus γ K₀ J w =
      if 0 ≤ modeDiscriminant γ K₀ J w then
        (1 / 2 : ℂ) *
          ((modeTraceParam γ K₀ J w : ℂ) + (Real.sqrt (modeDiscriminant γ K₀ J w) : ℂ))
      else
        (1 / 2 : ℂ) *
          ((modeTraceParam γ K₀ J w : ℂ) +
            Complex.I * (Real.sqrt (-modeDiscriminant γ K₀ J w) : ℂ)) := by
  rfl

/-- Pointwise evaluation of `modeEigenvaluePlus`. -/
@[simp, grind =]
theorem modeEigenvaluePlus_apply (γ K₀ J w : ℝ) :
    modeEigenvaluePlus γ K₀ J w =
      if 0 ≤ modeDiscriminant γ K₀ J w then
        (1 / 2 : ℂ) *
          ((modeTraceParam γ K₀ J w : ℂ) + (Real.sqrt (modeDiscriminant γ K₀ J w) : ℂ))
      else
        (1 / 2 : ℂ) *
          ((modeTraceParam γ K₀ J w : ℂ) +
            Complex.I * (Real.sqrt (-modeDiscriminant γ K₀ J w) : ℂ)) := by
  rfl

/-- Negative-sign branch `λ_w^-` of the modal characteristic equation. -/
noncomputable def modeEigenvalueMinus (γ K₀ J w : ℝ) : ℂ :=
  let A : ℂ := (modeTraceParam γ K₀ J w : ℂ)
  let D : ℝ := modeDiscriminant γ K₀ J w
  if 0 ≤ D then
    (1 / 2 : ℂ) * (A - (Real.sqrt D : ℂ))
  else
    (1 / 2 : ℂ) * (A - Complex.I * (Real.sqrt (-D) : ℂ))

/-- Definitional equality for `modeEigenvalueMinus`. -/
theorem modeEigenvalueMinus_def (γ K₀ J w : ℝ) :
    modeEigenvalueMinus γ K₀ J w =
      if 0 ≤ modeDiscriminant γ K₀ J w then
        (1 / 2 : ℂ) *
          ((modeTraceParam γ K₀ J w : ℂ) - (Real.sqrt (modeDiscriminant γ K₀ J w) : ℂ))
      else
        (1 / 2 : ℂ) *
          ((modeTraceParam γ K₀ J w : ℂ) -
            Complex.I * (Real.sqrt (-modeDiscriminant γ K₀ J w) : ℂ)) := by
  rfl

/-- Pointwise evaluation of `modeEigenvalueMinus`. -/
@[simp, grind =]
theorem modeEigenvalueMinus_apply (γ K₀ J w : ℝ) :
    modeEigenvalueMinus γ K₀ J w =
      if 0 ≤ modeDiscriminant γ K₀ J w then
        (1 / 2 : ℂ) *
          ((modeTraceParam γ K₀ J w : ℂ) - (Real.sqrt (modeDiscriminant γ K₀ J w) : ℂ))
      else
        (1 / 2 : ℂ) *
          ((modeTraceParam γ K₀ J w : ℂ) -
            Complex.I * (Real.sqrt (-modeDiscriminant γ K₀ J w) : ℂ)) := by
  rfl

private theorem modeEigenvaluePlus_of_nonneg {γ K₀ J w : ℝ}
    (hD : 0 ≤ modeDiscriminant γ K₀ J w) :
    modeEigenvaluePlus γ K₀ J w =
      (1 / 2 : ℂ) *
        ((modeTraceParam γ K₀ J w : ℂ) + (Real.sqrt (modeDiscriminant γ K₀ J w) : ℂ)) := by
  rw [modeEigenvaluePlus_def]
  exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hD))

private theorem modeEigenvaluePlus_of_neg {γ K₀ J w : ℝ}
    (hD : ¬ 0 ≤ modeDiscriminant γ K₀ J w) :
    modeEigenvaluePlus γ K₀ J w =
      (1 / 2 : ℂ) *
        ((modeTraceParam γ K₀ J w : ℂ) +
          Complex.I * (Real.sqrt (-modeDiscriminant γ K₀ J w) : ℂ)) := by
  rw [modeEigenvaluePlus_def]
  exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hD h))

private theorem modeEigenvalueMinus_of_nonneg {γ K₀ J w : ℝ}
    (hD : 0 ≤ modeDiscriminant γ K₀ J w) :
    modeEigenvalueMinus γ K₀ J w =
      (1 / 2 : ℂ) *
        ((modeTraceParam γ K₀ J w : ℂ) - (Real.sqrt (modeDiscriminant γ K₀ J w) : ℂ)) := by
  rw [modeEigenvalueMinus_def]
  exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hD))

private theorem modeEigenvalueMinus_of_neg {γ K₀ J w : ℝ}
    (hD : ¬ 0 ≤ modeDiscriminant γ K₀ J w) :
    modeEigenvalueMinus γ K₀ J w =
      (1 / 2 : ℂ) *
        ((modeTraceParam γ K₀ J w : ℂ) -
          Complex.I * (Real.sqrt (-modeDiscriminant γ K₀ J w) : ℂ)) := by
  rw [modeEigenvalueMinus_def]
  exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hD h))

private noncomputable def modeDiscriminantBranch (γ K₀ J w : ℝ) : ℂ :=
  if 0 ≤ modeDiscriminant γ K₀ J w then
    (Real.sqrt (modeDiscriminant γ K₀ J w) : ℂ)
  else
    Complex.I * (Real.sqrt (-modeDiscriminant γ K₀ J w) : ℂ)

private theorem modeDiscriminantBranch_sq (γ K₀ J w : ℝ) :
    (modeDiscriminantBranch γ K₀ J w) ^ 2 =
      (modeTraceParam γ K₀ J w : ℂ) ^ 2 - 4 * (γ : ℂ) := by
  unfold modeDiscriminantBranch
  split_ifs with hD
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hD, modeDiscriminant_def]
    push_cast
    ring
  · have hneg : 0 ≤ -modeDiscriminant γ K₀ J w := by linarith
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hneg, modeDiscriminant_def]
    push_cast
    ring

private theorem modeEigenvaluePlus_eq_half (γ K₀ J w : ℝ) :
    modeEigenvaluePlus γ K₀ J w =
      (1 / 2 : ℂ) * ((modeTraceParam γ K₀ J w : ℂ) + modeDiscriminantBranch γ K₀ J w) := by
  rw [modeEigenvaluePlus_def]
  unfold modeDiscriminantBranch
  split_ifs <;> rfl

private theorem modeEigenvalueMinus_eq_half (γ K₀ J w : ℝ) :
    modeEigenvalueMinus γ K₀ J w =
      (1 / 2 : ℂ) * ((modeTraceParam γ K₀ J w : ℂ) - modeDiscriminantBranch γ K₀ J w) := by
  rw [modeEigenvalueMinus_def]
  unfold modeDiscriminantBranch
  split_ifs <;> rfl

/-- `modeEigenvaluePlus γ K₀ J w` solves the characteristic equation. -/
theorem modeEigenvaluePlus_is_root (γ K₀ J w : ℝ) :
    (modeEigenvaluePlus γ K₀ J w) ^ 2 -
      (modeTraceParam γ K₀ J w : ℂ) * (modeEigenvaluePlus γ K₀ J w) + (γ : ℂ) = 0 := by
  rw [modeEigenvaluePlus_eq_half]
  set A : ℂ := (modeTraceParam γ K₀ J w : ℂ)
  set Δ : ℂ := modeDiscriminantBranch γ K₀ J w
  calc
    ((1 / 2 : ℂ) * (A + Δ)) ^ 2 - A * ((1 / 2 : ℂ) * (A + Δ)) + (γ : ℂ)
      = (1 / 4 : ℂ) * (Δ ^ 2 - (A ^ 2 - 4 * (γ : ℂ))) := by ring
    _ = 0 := by rw [modeDiscriminantBranch_sq]; ring

/-- `modeEigenvalueMinus γ K₀ J w` solves the characteristic equation. -/
theorem modeEigenvalueMinus_is_root (γ K₀ J w : ℝ) :
    (modeEigenvalueMinus γ K₀ J w) ^ 2 -
      (modeTraceParam γ K₀ J w : ℂ) * (modeEigenvalueMinus γ K₀ J w) + (γ : ℂ) = 0 := by
  rw [modeEigenvalueMinus_eq_half]
  set A : ℂ := (modeTraceParam γ K₀ J w : ℂ)
  set Δ : ℂ := modeDiscriminantBranch γ K₀ J w
  calc
    ((1 / 2 : ℂ) * (A - Δ)) ^ 2 - A * ((1 / 2 : ℂ) * (A - Δ)) + (γ : ℂ)
      = (1 / 4 : ℂ) * (Δ ^ 2 - (A ^ 2 - 4 * (γ : ℂ))) := by ring
    _ = 0 := by rw [modeDiscriminantBranch_sq]; ring

/-- `modeEigenvaluePlus γ K₀ J w` is a root of `det (λ I - M(w)) = 0` over `ℂ`. -/
theorem det_scalar_sub_fourierModeMatrix_modeEigenvaluePlus (γ K₀ J w : ℝ) :
    (Matrix.scalar (Fin 2) (modeEigenvaluePlus γ K₀ J w) -
      (fourierModeMatrix γ K₀ J w).map Complex.ofReal).det = 0 := by
  rw [det_scalar_sub_fourierModeMatrix_complex]
  exact modeEigenvaluePlus_is_root γ K₀ J w

/-- `modeEigenvalueMinus γ K₀ J w` is a root of `det (λ I - M(w)) = 0` over `ℂ`. -/
theorem det_scalar_sub_fourierModeMatrix_modeEigenvalueMinus (γ K₀ J w : ℝ) :
    (Matrix.scalar (Fin 2) (modeEigenvalueMinus γ K₀ J w) -
      (fourierModeMatrix γ K₀ J w).map Complex.ofReal).det = 0 := by
  rw [det_scalar_sub_fourierModeMatrix_complex]
  exact modeEigenvalueMinus_is_root γ K₀ J w

/-- Vieta sum identity `λ_w^+ + λ_w^- = A(w)`. -/
theorem modeEigenvaluePlus_add_minus (γ K₀ J w : ℝ) :
    modeEigenvaluePlus γ K₀ J w + modeEigenvalueMinus γ K₀ J w =
      (modeTraceParam γ K₀ J w : ℂ) := by
  rw [modeEigenvaluePlus_eq_half, modeEigenvalueMinus_eq_half]
  ring

/-- Vieta product identity `λ_w^+ * λ_w^- = γ`. -/
theorem modeEigenvaluePlus_mul_minus (γ K₀ J w : ℝ) :
    modeEigenvaluePlus γ K₀ J w * modeEigenvalueMinus γ K₀ J w = (γ : ℂ) := by
  rw [modeEigenvaluePlus_eq_half, modeEigenvalueMinus_eq_half]
  set A : ℂ := (modeTraceParam γ K₀ J w : ℂ)
  set Δ : ℂ := modeDiscriminantBranch γ K₀ J w
  calc
    ((1 / 2 : ℂ) * (A + Δ)) * ((1 / 2 : ℂ) * (A - Δ))
      = (1 / 4 : ℂ) * (A ^ 2 - Δ ^ 2) := by ring
    _ = (γ : ℂ) := by rw [modeDiscriminantBranch_sq]; ring

end CharacteristicEquation

/-! ### Modal stability bounds and critical transition at `w = π` -/

section ModalStability

/-- When `modeDiscriminant γ K₀ J w ≤ 0` and `0 ≤ γ`, both eigenvalues `λ_w^±` have modulus
`√γ`. -/
theorem norm_modeEigenvalue_of_disc_nonpos (γ K₀ J w : ℝ)
    (hD : modeDiscriminant γ K₀ J w ≤ 0) (hγ : 0 ≤ γ) :
    ‖modeEigenvaluePlus γ K₀ J w‖ = Real.sqrt γ ∧
      ‖modeEigenvalueMinus γ K₀ J w‖ = Real.sqrt γ := by
  set A : ℝ := modeTraceParam γ K₀ J w
  set D : ℝ := modeDiscriminant γ K₀ J w
  rcases lt_or_eq_of_le hD with hlt | heq
  · have hnot : ¬ 0 ≤ D := not_le.mpr hlt
    have hneg : 0 ≤ -D := by linarith
    have hnsq :
        Complex.normSq ((1 / 2 : ℂ) * ((A : ℂ) + Complex.I * (Real.sqrt (-D) : ℂ))) =
          Real.sqrt γ ^ 2 := by
      have hre :
          ((1 / 2 : ℂ) * ((A : ℂ) + Complex.I * (Real.sqrt (-D) : ℂ))).re = (1 / 2) * A := by
        simp
      have him :
          ((1 / 2 : ℂ) * ((A : ℂ) + Complex.I * (Real.sqrt (-D) : ℂ))).im =
            (1 / 2) * Real.sqrt (-D) := by
        simp
      rw [Complex.normSq_apply, hre, him, Real.sq_sqrt hγ]
      have hsq : Real.sqrt (-D) * Real.sqrt (-D) = -D := Real.mul_self_sqrt hneg
      have hDdef : D = A ^ 2 - 4 * γ := modeDiscriminant_def γ K₀ J w
      nlinarith
    have hnsq_m :
        Complex.normSq ((1 / 2 : ℂ) * ((A : ℂ) - Complex.I * (Real.sqrt (-D) : ℂ))) =
          Real.sqrt γ ^ 2 := by
      have hre :
          ((1 / 2 : ℂ) * ((A : ℂ) - Complex.I * (Real.sqrt (-D) : ℂ))).re = (1 / 2) * A := by
        simp
      have him :
          ((1 / 2 : ℂ) * ((A : ℂ) - Complex.I * (Real.sqrt (-D) : ℂ))).im =
            -((1 / 2) * Real.sqrt (-D)) := by
        simp
      rw [Complex.normSq_apply, hre, him, Real.sq_sqrt hγ]
      have hsq : Real.sqrt (-D) * Real.sqrt (-D) = -D := Real.mul_self_sqrt hneg
      have hDdef : D = A ^ 2 - 4 * γ := modeDiscriminant_def γ K₀ J w
      nlinarith
    rw [modeEigenvaluePlus_of_neg hnot, modeEigenvalueMinus_of_neg hnot]
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_def, hnsq, Real.sqrt_sq (Real.sqrt_nonneg γ)]
    · rw [Complex.norm_def, hnsq_m, Real.sqrt_sq (Real.sqrt_nonneg γ)]
  · have hnonneg : 0 ≤ D := le_of_eq heq.symm
    have hAsq : A ^ 2 = 4 * γ := by
      have hDdef : D = A ^ 2 - 4 * γ := modeDiscriminant_def γ K₀ J w
      linarith
    have hsqrtA : Real.sqrt (A ^ 2) = 2 * Real.sqrt γ := by
      rw [hAsq, show 4 * γ = 2 ^ 2 * γ by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have habsA : |A| = 2 * Real.sqrt γ := by
      rw [← Real.sqrt_sq_eq_abs, hsqrtA]
    rw [modeEigenvaluePlus_of_nonneg hnonneg, modeEigenvalueMinus_of_nonneg hnonneg]
    change ‖(1 / 2 : ℂ) * ((A : ℂ) + (Real.sqrt D : ℂ))‖ = Real.sqrt γ ∧
      ‖(1 / 2 : ℂ) * ((A : ℂ) - (Real.sqrt D : ℂ))‖ = Real.sqrt γ
    rw [heq, Real.sqrt_zero, Complex.ofReal_zero, add_zero, sub_zero]
    have hnorm : ‖(1 / 2 : ℂ) * (A : ℂ)‖ = Real.sqrt γ := by
      have hcast : (1 / 2 : ℂ) * (A : ℂ) = (((1 / 2 : ℝ) * A : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), habsA]
      ring
    exact ⟨hnorm, hnorm⟩

/-- For `0 < γ < 1`, `K₀ > 0`, and `J ≥ 0`, the positive branch `λ_w^+` lies strictly inside the
open unit disk (`‖λ_w^+‖ < 1`) for every wavenumber `w : ℝ`. -/
theorem norm_modeEigenvaluePlus_lt_one (γ K₀ J : ℝ)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hK₀ : 0 < K₀) (hJ : 0 ≤ J) (w : ℝ) :
    ‖modeEigenvaluePlus γ K₀ J w‖ < 1 := by
  set A : ℝ := modeTraceParam γ K₀ J w
  set D : ℝ := modeDiscriminant γ K₀ J w
  rcases le_or_gt D 0 with hD | hD
  · rw [(norm_modeEigenvalue_of_disc_nonpos γ K₀ J w hD (le_of_lt hγ₀)).1]
    calc
      Real.sqrt γ < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hγ₀) hγ₁
      _ = 1 := Real.sqrt_one
  · have hnonneg : 0 ≤ D := le_of_lt hD
    have hA_lt : A < γ + 1 := modeTraceParam_lt_one_add_gamma γ K₀ J hK₀ hJ w
    have hcast :
        modeEigenvaluePlus γ K₀ J w = (((1 / 2 : ℝ) * (A + Real.sqrt D) : ℝ) : ℂ) := by
      rw [modeEigenvaluePlus_of_nonneg hnonneg]
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hDdef : D = A ^ 2 - 4 * γ := modeDiscriminant_def γ K₀ J w
    have hupper : A + Real.sqrt D < 2 := by
      have hpos : 0 < 2 - A := by linarith
      have hsq : D < (2 - A) ^ 2 := by nlinarith
      have hrt : Real.sqrt D < 2 - A := by
        rw [← Real.sqrt_sq (le_of_lt hpos)]
        exact Real.sqrt_lt_sqrt hnonneg hsq
      linarith
    have hlower : -2 < A + Real.sqrt D := by
      rcases le_or_gt 0 (A + 2) with hA2 | hA2
      · have hrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
        linarith
      · have hpos : 0 < -A - 2 := by linarith
        have hsq : (-A - 2) ^ 2 < D := by nlinarith
        have hrt : -A - 2 < Real.sqrt D := by
          rw [← Real.sqrt_sq (le_of_lt hpos)]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        linarith
    have habs : |A + Real.sqrt D| < 2 := abs_lt.mpr ⟨hlower, hupper⟩
    linarith

private theorem norm_minus_le_sqrt_of_ge_neg_two_sqrt (γ K₀ J w : ℝ)
    (hγ₀ : 0 < γ) (hge : -2 * Real.sqrt γ ≤ modeTraceParam γ K₀ J w) :
    ‖modeEigenvalueMinus γ K₀ J w‖ ≤ Real.sqrt γ := by
  set A : ℝ := modeTraceParam γ K₀ J w
  set D : ℝ := modeDiscriminant γ K₀ J w
  rcases le_or_gt D 0 with hD | hD
  · exact le_of_eq (norm_modeEigenvalue_of_disc_nonpos γ K₀ J w hD (le_of_lt hγ₀)).2
  · have hnonneg : 0 ≤ D := le_of_lt hD
    have hDdef : D = A ^ 2 - 4 * γ := modeDiscriminant_def γ K₀ J w
    have hA_gt : 2 * Real.sqrt γ < A := by
      have hsq_gt : (2 * Real.sqrt γ) ^ 2 < A ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hγ₀)]
        linarith
      nlinarith [Real.sqrt_pos.mpr hγ₀]
    have hA_pos : 0 < A := by linarith [Real.sqrt_pos.mpr hγ₀]
    have hrt_lt : Real.sqrt D < A := by
      rw [← Real.sqrt_sq (le_of_lt hA_pos)]
      exact Real.sqrt_lt_sqrt hnonneg (by linarith)
    have hcast :
        modeEigenvalueMinus γ K₀ J w = (((1 / 2 : ℝ) * (A - Real.sqrt D) : ℝ) : ℂ) := by
      rw [modeEigenvalueMinus_of_nonneg hnonneg]
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (sub_pos.mpr hrt_lt)]
    have hprod : (A - Real.sqrt D) * (A + Real.sqrt D) = 4 * γ := by
      calc
        (A - Real.sqrt D) * (A + Real.sqrt D) = A ^ 2 - Real.sqrt D ^ 2 := by ring
        _ = A ^ 2 - D := by rw [Real.sq_sqrt hnonneg]
        _ = 4 * γ := by linarith
    have hbound : A - Real.sqrt D ≤ 2 * Real.sqrt γ := by
      have h2 : 2 * Real.sqrt γ < A + Real.sqrt D := by linarith [Real.sqrt_pos.mpr hD]
      have h4 : 4 * γ = (2 * Real.sqrt γ) * (2 * Real.sqrt γ) := by
        rw [← sq, mul_pow, Real.sq_sqrt (le_of_lt hγ₀)]
        ring
      nlinarith [sub_pos.mpr hrt_lt, Real.sqrt_pos.mpr hγ₀]
    linarith

private theorem norm_minus_eq_of_lt_neg_two_sqrt (γ K₀ J w : ℝ)
    (hγ₀ : 0 < γ) (hlt : modeTraceParam γ K₀ J w < -2 * Real.sqrt γ) :
    ‖modeEigenvalueMinus γ K₀ J w‖ =
      (1 / 2 : ℝ) * (-modeTraceParam γ K₀ J w + Real.sqrt (modeDiscriminant γ K₀ J w)) := by
  set A : ℝ := modeTraceParam γ K₀ J w
  set D : ℝ := modeDiscriminant γ K₀ J w
  have hDdef : D = A ^ 2 - 4 * γ := modeDiscriminant_def γ K₀ J w
  have hrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ₀
  have hD_pos : 0 < D := by
    have h1 : (2 * Real.sqrt γ) ^ 2 < (-A) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (le_of_lt hγ₀)] at h1
    linarith
  have hnonneg : 0 ≤ D := le_of_lt hD_pos
  have hcast :
      modeEigenvalueMinus γ K₀ J w = (((1 / 2 : ℝ) * (A - Real.sqrt D) : ℝ) : ℂ) := by
    rw [modeEigenvalueMinus_of_nonneg hnonneg]
    push_cast
    ring
  have hneg : A - Real.sqrt D < 0 := by linarith [Real.sqrt_nonneg D]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_neg hneg]
  ring

/-- For `γ > 0` and `J ≥ 0`, the negative branch `λ_w^-` attains its maximum modulus across all
wavenumbers `w : ℝ` at `w = π`. -/
theorem norm_modeEigenvalueMinus_le_pi (γ K₀ J : ℝ)
    (hγ₀ : 0 < γ) (hJ : 0 ≤ J) (w : ℝ) :
    ‖modeEigenvalueMinus γ K₀ J w‖ ≤ ‖modeEigenvalueMinus γ K₀ J Real.pi‖ := by
  set Aw : ℝ := modeTraceParam γ K₀ J w
  set Api : ℝ := modeTraceParam γ K₀ J Real.pi
  have hApi_le : Api ≤ Aw := modeTraceParam_pi_le γ K₀ J hJ w
  have hrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ₀
  rcases le_or_gt (-2 * Real.sqrt γ) Aw with hAw | hAw
  · have hw_le : ‖modeEigenvalueMinus γ K₀ J w‖ ≤ Real.sqrt γ :=
      norm_minus_le_sqrt_of_ge_neg_two_sqrt γ K₀ J w hγ₀ hAw
    rcases le_or_gt (-2 * Real.sqrt γ) Api with hApi | hApi
    · set Dpi : ℝ := modeDiscriminant γ K₀ J Real.pi
      rcases le_or_gt Dpi 0 with hDpi | hDpi
      · rw [(norm_modeEigenvalue_of_disc_nonpos γ K₀ J Real.pi hDpi (le_of_lt hγ₀)).2]
        exact hw_le
      · have hDpidef : Dpi = Api ^ 2 - 4 * γ := modeDiscriminant_def γ K₀ J Real.pi
        have hApi_gt : 2 * Real.sqrt γ < Api := by
          have hsq : (2 * Real.sqrt γ) ^ 2 < Api ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hγ₀)]
            linarith
          nlinarith
        have hAw_gt : 2 * Real.sqrt γ < Aw := lt_of_lt_of_le hApi_gt hApi_le
        have hDw : 0 < modeDiscriminant γ K₀ J w := by
          rw [modeDiscriminant_def]
          have hsq : (2 * Real.sqrt γ) ^ 2 < Aw ^ 2 := by nlinarith
          rw [mul_pow, Real.sq_sqrt (le_of_lt hγ₀)] at hsq
          linarith
        have hAw_pos : 0 < Aw := by linarith
        have hApi_pos : 0 < Api := by linarith
        have hrtw_lt : Real.sqrt (modeDiscriminant γ K₀ J w) < Aw := by
          rw [← Real.sqrt_sq (le_of_lt hAw_pos)]
          exact Real.sqrt_lt_sqrt (le_of_lt hDw) (by rw [modeDiscriminant_def]; linarith)
        have hrtpi_lt : Real.sqrt Dpi < Api := by
          rw [← Real.sqrt_sq (le_of_lt hApi_pos)]
          exact Real.sqrt_lt_sqrt (le_of_lt hDpi) (by linarith)
        have hw_eq : ‖modeEigenvalueMinus γ K₀ J w‖ =
            (1 / 2 : ℝ) * (Aw - Real.sqrt (modeDiscriminant γ K₀ J w)) := by
          have hcast : modeEigenvalueMinus γ K₀ J w =
              (((1 / 2 : ℝ) * (Aw - Real.sqrt (modeDiscriminant γ K₀ J w)) : ℝ) : ℂ) := by
            rw [modeEigenvalueMinus_of_nonneg (le_of_lt hDw)]
            push_cast
            ring
          rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (sub_pos.mpr hrtw_lt)]
        have hpi_eq : ‖modeEigenvalueMinus γ K₀ J Real.pi‖ =
            (1 / 2 : ℝ) * (Api - Real.sqrt Dpi) := by
          have hcast : modeEigenvalueMinus γ K₀ J Real.pi =
              (((1 / 2 : ℝ) * (Api - Real.sqrt Dpi) : ℝ) : ℂ) := by
            rw [modeEigenvalueMinus_of_nonneg (le_of_lt hDpi)]
            push_cast
            ring
          rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (sub_pos.mpr hrtpi_lt)]
        rw [hw_eq, hpi_eq]
        have hrt_mono : Real.sqrt Dpi ≤ Real.sqrt (modeDiscriminant γ K₀ J w) := by
          apply Real.sqrt_le_sqrt
          rw [modeDiscriminant_def, hDpidef]
          nlinarith
        have hsum_le : Api + Real.sqrt Dpi ≤ Aw + Real.sqrt (modeDiscriminant γ K₀ J w) := by
          linarith
        have hprod_w : (Aw - Real.sqrt (modeDiscriminant γ K₀ J w)) *
            (Aw + Real.sqrt (modeDiscriminant γ K₀ J w)) = 4 * γ := by
          calc
            (Aw - Real.sqrt (modeDiscriminant γ K₀ J w)) *
                (Aw + Real.sqrt (modeDiscriminant γ K₀ J w))
              = Aw ^ 2 - Real.sqrt (modeDiscriminant γ K₀ J w) ^ 2 := by ring
            _ = Aw ^ 2 - modeDiscriminant γ K₀ J w := by rw [Real.sq_sqrt (le_of_lt hDw)]
            _ = 4 * γ := by rw [modeDiscriminant_def]; ring
        have hprod_pi : (Api - Real.sqrt Dpi) * (Api + Real.sqrt Dpi) = 4 * γ := by
          calc
            (Api - Real.sqrt Dpi) * (Api + Real.sqrt Dpi) = Api ^ 2 - Real.sqrt Dpi ^ 2 := by ring
            _ = Api ^ 2 - Dpi := by rw [Real.sq_sqrt (le_of_lt hDpi)]
            _ = 4 * γ := by linarith
        nlinarith [sub_pos.mpr hrtw_lt, sub_pos.mpr hrtpi_lt]
    · have hpi_eq := norm_minus_eq_of_lt_neg_two_sqrt γ K₀ J Real.pi hγ₀ hApi
      have hDpi_pos : 0 < modeDiscriminant γ K₀ J Real.pi := by
        rw [modeDiscriminant_def]
        have h1 : (2 * Real.sqrt γ) ^ 2 < (-Api) ^ 2 := by nlinarith
        rw [mul_pow, Real.sq_sqrt (le_of_lt hγ₀)] at h1
        linarith
      have hpi_gt : Real.sqrt γ < ‖modeEigenvalueMinus γ K₀ J Real.pi‖ := by
        rw [hpi_eq]
        linarith [Real.sqrt_pos.mpr hDpi_pos]
      linarith
  · have hApi_lt : Api < -2 * Real.sqrt γ := lt_of_le_of_lt hApi_le hAw
    rw [norm_minus_eq_of_lt_neg_two_sqrt γ K₀ J w hγ₀ hAw,
      norm_minus_eq_of_lt_neg_two_sqrt γ K₀ J Real.pi hγ₀ hApi_lt]
    have hD_le : modeDiscriminant γ K₀ J w ≤ modeDiscriminant γ K₀ J Real.pi := by
      simp only [modeDiscriminant_def]
      nlinarith
    have hrt_le :
        Real.sqrt (modeDiscriminant γ K₀ J w) ≤ Real.sqrt (modeDiscriminant γ K₀ J Real.pi) :=
      Real.sqrt_le_sqrt hD_le
    linarith

/-- For `γ ≤ 1`, the critical mode `w = π` crosses the unit circle at `λ_π^- = -1` if and only
if `K₀ = criticalCouplingK0 γ J = -4 J + 2 (γ + 1)`. -/
theorem modeEigenvalueMinus_pi_eq_neg_one_iff (γ K₀ J : ℝ) (hγ : γ ≤ 1) :
    modeEigenvalueMinus γ K₀ J Real.pi = -1 ↔ K₀ = criticalCouplingK0 γ J := by
  constructor
  · intro hlam
    have hroot := modeEigenvalueMinus_is_root γ K₀ J Real.pi
    rw [hlam] at hroot
    have hre := congrArg Complex.re hroot
    simp only [neg_sq, one_pow, Complex.add_re, Complex.one_re, Complex.one_im, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.neg_re, Complex.ofReal_im, Complex.neg_im,
      Complex.zero_re, modeTraceParam_pi] at hre
    rw [criticalCouplingK0_def]
    linarith
  · intro hK₀
    have hA : modeTraceParam γ K₀ J Real.pi = -(γ + 1) := by
      rw [modeTraceParam_pi, hK₀, criticalCouplingK0_def]
      ring
    have hD : modeDiscriminant γ K₀ J Real.pi = (1 - γ) ^ 2 := by
      rw [modeDiscriminant_def, hA]
      ring
    have hnonneg : 0 ≤ modeDiscriminant γ K₀ J Real.pi := by
      rw [hD]
      exact sq_nonneg _
    rw [modeEigenvalueMinus_of_nonneg hnonneg, hA, hD, Real.sqrt_sq (sub_nonneg.mpr hγ)]
    push_cast
    ring

/-- Subcritical linear stability: for `0 < γ < 1`, `K₀ > 0`, `J ≥ 0`, and
`K₀ < criticalCouplingK0 γ J`, every Fourier mode `w : ℝ` has both eigenvalues strictly inside
the unit disk (`‖λ_w^+‖ < 1` and `‖λ_w^-‖ < 1`). -/
theorem linear_stability_subcritical (γ K₀ J : ℝ)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hK₀ : 0 < K₀) (hJ : 0 ≤ J)
    (hcrit : K₀ < criticalCouplingK0 γ J) (w : ℝ) :
    ‖modeEigenvaluePlus γ K₀ J w‖ < 1 ∧ ‖modeEigenvalueMinus γ K₀ J w‖ < 1 := by
  refine ⟨norm_modeEigenvaluePlus_lt_one γ K₀ J hγ₀ hγ₁ hK₀ hJ w, ?_⟩
  have hle := norm_modeEigenvalueMinus_le_pi γ K₀ J hγ₀ hJ w
  suffices hpi : ‖modeEigenvalueMinus γ K₀ J Real.pi‖ < 1 from lt_of_le_of_lt hle hpi
  set Api : ℝ := modeTraceParam γ K₀ J Real.pi
  set Dpi : ℝ := modeDiscriminant γ K₀ J Real.pi
  rcases le_or_gt Dpi 0 with hDpi | hDpi
  · rw [(norm_modeEigenvalue_of_disc_nonpos γ K₀ J Real.pi hDpi (le_of_lt hγ₀)).2]
    calc
      Real.sqrt γ < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hγ₀) hγ₁
      _ = 1 := Real.sqrt_one
  · have hnonneg : 0 ≤ Dpi := le_of_lt hDpi
    have hApi_lt : Api < γ + 1 := modeTraceParam_lt_one_add_gamma γ K₀ J hK₀ hJ Real.pi
    have hApi_gt : -(γ + 1) < Api := by
      have hcrit' : K₀ < -4 * J + 2 * (γ + 1) := by
        simpa [criticalCouplingK0_def] using hcrit
      simp only [Api, modeTraceParam_pi]
      linarith
    have hcast : modeEigenvalueMinus γ K₀ J Real.pi =
        (((1 / 2 : ℝ) * (Api - Real.sqrt Dpi) : ℝ) : ℂ) := by
      rw [modeEigenvalueMinus_of_nonneg hnonneg]
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hDpidef : Dpi = Api ^ 2 - 4 * γ := modeDiscriminant_def γ K₀ J Real.pi
    have hrt_pos : 0 < Real.sqrt Dpi := Real.sqrt_pos.mpr hDpi
    have hupper : Api - Real.sqrt Dpi < 2 := by linarith
    have hlower : -2 < Api - Real.sqrt Dpi := by
      have hpos : 0 < Api + 2 := by linarith
      have hsq : Dpi < (Api + 2) ^ 2 := by nlinarith
      have hrt : Real.sqrt Dpi < Api + 2 := by
        rw [← Real.sqrt_sq (le_of_lt hpos)]
        exact Real.sqrt_lt_sqrt hnonneg hsq
      linarith
    have habs : |Api - Real.sqrt Dpi| < 2 := abs_lt.mpr ⟨hlower, hupper⟩
    linarith

/-- Supercritical linear instability: for `0 < γ < 1` and `criticalCouplingK0 γ J < K₀`, the mode
`w = π` has `Re(λ_π^-) < -1` and `‖λ_π^-‖ > 1`. -/
theorem linear_instability_supercritical (γ K₀ J : ℝ)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hcrit : criticalCouplingK0 γ J < K₀) :
    (modeEigenvalueMinus γ K₀ J Real.pi).re < -1 ∧
      1 < ‖modeEigenvalueMinus γ K₀ J Real.pi‖ := by
  set Api : ℝ := modeTraceParam γ K₀ J Real.pi
  set Dpi : ℝ := modeDiscriminant γ K₀ J Real.pi
  have hDpidef : Dpi = Api ^ 2 - 4 * γ := modeDiscriminant_def γ K₀ J Real.pi
  have hApi_lt : Api < -(γ + 1) := by
    have hcrit' : -4 * J + 2 * (γ + 1) < K₀ := by
      simpa [criticalCouplingK0_def] using hcrit
    simp only [Api, modeTraceParam_pi]
    linarith
  have hDpi_gt : (1 - γ) ^ 2 < Dpi := by
    rw [hDpidef]
    have h1 : (γ + 1) ^ 2 < (-Api) ^ 2 := by nlinarith
    nlinarith
  have hDpi_pos : 0 < Dpi := lt_of_le_of_lt (sq_nonneg _) hDpi_gt
  have hnonneg : 0 ≤ Dpi := le_of_lt hDpi_pos
  have hcast : modeEigenvalueMinus γ K₀ J Real.pi =
      (((1 / 2 : ℝ) * (Api - Real.sqrt Dpi) : ℝ) : ℂ) := by
    rw [modeEigenvalueMinus_of_nonneg hnonneg]
    push_cast
    ring
  have hsq_lt : (Api + 2) ^ 2 < Dpi := by
    rw [hDpidef]
    nlinarith
  have hrt_gt : Api + 2 < Real.sqrt Dpi := by
    calc
      Api + 2 ≤ |Api + 2| := le_abs_self _
      _ = Real.sqrt ((Api + 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ < Real.sqrt Dpi := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hre : (modeEigenvalueMinus γ K₀ J Real.pi).re < -1 := by
    rw [hcast, Complex.ofReal_re]
    linarith
  refine ⟨hre, ?_⟩
  have habs : 1 < |(modeEigenvalueMinus γ K₀ J Real.pi).re| := by
    rw [abs_of_neg (by linarith)]
    linarith
  exact lt_of_lt_of_le habs (Complex.abs_re_le_norm _)

end ModalStability

/-! ### Derivative and `A → -∞` asymptotics of the negative eigenvalue branch -/

section NegativeBranchAsymptotics

/-- Real-valued negative eigenvalue branch `f(A) = (1 / 2) (A - √(A^2 - 4 γ))` as a function of
the trace parameter `A`. -/
noncomputable def negBranchReal (γ A : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (A - Real.sqrt (A ^ 2 - 4 * γ))

/-- Definitional equality for `negBranchReal`. -/
theorem negBranchReal_def (γ A : ℝ) :
    negBranchReal γ A = (1 / 2 : ℝ) * (A - Real.sqrt (A ^ 2 - 4 * γ)) := by
  rfl

/-- Pointwise evaluation of `negBranchReal`. -/
@[simp, grind =]
theorem negBranchReal_apply (γ A : ℝ) :
    negBranchReal γ A = (1 / 2 : ℝ) * (A - Real.sqrt (A ^ 2 - 4 * γ)) := by
  rfl

/-- When `modeDiscriminant γ K₀ J w ≥ 0`, `modeEigenvalueMinus γ K₀ J w` is the real value
`negBranchReal γ (modeTraceParam γ K₀ J w)`. -/
theorem modeEigenvalueMinus_eq_negBranchReal (γ K₀ J w : ℝ)
    (hD : 0 ≤ modeDiscriminant γ K₀ J w) :
    modeEigenvalueMinus γ K₀ J w = (negBranchReal γ (modeTraceParam γ K₀ J w) : ℂ) := by
  rw [modeEigenvalueMinus_of_nonneg hD, negBranchReal_def, modeDiscriminant_def]
  push_cast
  ring

/-- Derivative of `negBranchReal γ` at any `A` with `4 * γ < A ^ 2`. -/
theorem hasDerivAt_negBranchReal (γ A : ℝ) (hA : 4 * γ < A ^ 2) :
    HasDerivAt (negBranchReal γ) ((1 / 2 : ℝ) * (1 - A / Real.sqrt (A ^ 2 - 4 * γ))) A := by
  have hsub_ne : A ^ 2 - 4 * γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hA)
  have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 4 * γ) (2 * A) A := by
    convert (hasDerivAt_pow 2 A).sub_const (4 * γ) using 1
    ring
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - 4 * γ))
      ((2 * A) / (2 * Real.sqrt (A ^ 2 - 4 * γ))) A :=
    hinner.sqrt hsub_ne
  have hdiff0 : HasDerivAt (id - fun x : ℝ ↦ Real.sqrt (x ^ 2 - 4 * γ))
      (1 - (2 * A) / (2 * Real.sqrt (A ^ 2 - 4 * γ))) A :=
    (hasDerivAt_id A).sub hsqrt
  have hdiff : HasDerivAt (fun x : ℝ ↦ x - Real.sqrt (x ^ 2 - 4 * γ))
      (1 - A / Real.sqrt (A ^ 2 - 4 * γ)) A := by
    have heq_deriv : 1 - (2 * A) / (2 * Real.sqrt (A ^ 2 - 4 * γ)) =
        1 - A / Real.sqrt (A ^ 2 - 4 * γ) := by
      have hrt_ne : Real.sqrt (A ^ 2 - 4 * γ) ≠ 0 := Real.sqrt_ne_zero'.mpr (sub_pos.mpr hA)
      field_simp [hrt_ne]
    rw [← heq_deriv]
    exact hdiff0
  have hmul : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - Real.sqrt (x ^ 2 - 4 * γ)))
      ((1 / 2 : ℝ) * (1 - A / Real.sqrt (A ^ 2 - 4 * γ))) A :=
    hdiff.const_mul (1 / 2 : ℝ)
  have hfun :
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - Real.sqrt (x ^ 2 - 4 * γ))) = negBranchReal γ := by
    ext x
    rw [negBranchReal_def]
  rwa [hfun] at hmul

/-- For `γ > 0` and `A < -2 √γ`, the derivative `f'(A)` satisfies `f'(A) > 1`. -/
theorem deriv_negBranchReal_gt_one (γ A : ℝ) (hγ : 0 < γ) (hA : A < -2 * Real.sqrt γ) :
    1 < deriv (negBranchReal γ) A := by
  have hrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hA_neg : A < 0 := by linarith
  have hAsq : 4 * γ < A ^ 2 := by
    have h1 : (2 * Real.sqrt γ) ^ 2 < (-A) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (le_of_lt hγ)] at h1
    linarith
  have hderiv : deriv (negBranchReal γ) A =
      (1 / 2 : ℝ) * (1 - A / Real.sqrt (A ^ 2 - 4 * γ)) :=
    (hasDerivAt_negBranchReal γ A hAsq).deriv
  have hD_pos : 0 < A ^ 2 - 4 * γ := sub_pos.mpr hAsq
  have hrtD_pos : 0 < Real.sqrt (A ^ 2 - 4 * γ) := Real.sqrt_pos.mpr hD_pos
  have hrtD_lt : Real.sqrt (A ^ 2 - 4 * γ) < -A := by
    calc
      Real.sqrt (A ^ 2 - 4 * γ) < Real.sqrt (A ^ 2) :=
        Real.sqrt_lt_sqrt (le_of_lt hD_pos) (by linarith)
      _ = |A| := Real.sqrt_sq_eq_abs A
      _ = -A := abs_of_neg hA_neg
  have hdiv : 1 < -A / Real.sqrt (A ^ 2 - 4 * γ) := by
    rw [one_lt_div hrtD_pos]
    exact hrtD_lt
  rw [hderiv]
  have hneg_div : -(A / Real.sqrt (A ^ 2 - 4 * γ)) = -A / Real.sqrt (A ^ 2 - 4 * γ) := by ring
  linarith

/-- As `A → -∞`, `deriv (negBranchReal γ) A` converges to `1`. -/
theorem tendsto_deriv_negBranchReal_atBot (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (deriv (negBranchReal γ)) atBot (nhds 1) := by
  have hrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hev : ∀ᶠ A : ℝ in atBot,
      deriv (negBranchReal γ) A =
        (1 / 2 : ℝ) * (1 + 1 / Real.sqrt (1 - 4 * γ / A ^ 2)) := by
    filter_upwards [eventually_lt_atBot (-2 * Real.sqrt γ)] with A hA
    have hA_neg : A < 0 := by linarith
    have hA_ne : A ≠ 0 := ne_of_lt hA_neg
    have hAsq : 4 * γ < A ^ 2 := by
      have h1 : (2 * Real.sqrt γ) ^ 2 < (-A) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt (le_of_lt hγ)] at h1
      linarith
    have hderiv : deriv (negBranchReal γ) A =
        (1 / 2 : ℝ) * (1 - A / Real.sqrt (A ^ 2 - 4 * γ)) :=
      (hasDerivAt_negBranchReal γ A hAsq).deriv
    have hfac : A ^ 2 - 4 * γ = A ^ 2 * (1 - 4 * γ / A ^ 2) := by
      field_simp [pow_ne_zero 2 hA_ne]
    have hrt_eq : Real.sqrt (A ^ 2 - 4 * γ) = (-A) * Real.sqrt (1 - 4 * γ / A ^ 2) := by
      rw [hfac, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq_eq_abs, abs_of_neg hA_neg]
    have hratio : A / Real.sqrt (A ^ 2 - 4 * γ) = -(1 / Real.sqrt (1 - 4 * γ / A ^ 2)) := by
      rw [hrt_eq]
      field_simp [hA_ne]
    rw [hderiv, hratio]
    ring
  rw [tendsto_congr' hev]
  have hsq_atTop : Tendsto (fun A : ℝ ↦ A ^ 2) atBot atTop := by
    have h1 := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_abs_atBot_atTop (G := ℝ))
    simpa only [Function.comp_def, sq_abs] using h1
  have hdiv_zero : Tendsto (fun A : ℝ ↦ 4 * γ / A ^ 2) atBot (nhds 0) :=
    (tendsto_const_nhds (x := 4 * γ)).div_atTop hsq_atTop
  have hsub_one : Tendsto (fun A : ℝ ↦ 1 - 4 * γ / A ^ 2) atBot (nhds 1) := by
    have h1 : Tendsto (fun A : ℝ ↦ (1 : ℝ) - 4 * γ / A ^ 2) atBot (nhds ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub hdiv_zero
    rwa [sub_zero] at h1
  have hsqrt_one : Tendsto (fun A : ℝ ↦ Real.sqrt (1 - 4 * γ / A ^ 2)) atBot (nhds 1) := by
    have h1 : Tendsto (fun A : ℝ ↦ Real.sqrt (1 - 4 * γ / A ^ 2)) atBot (nhds (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp hsub_one
    rwa [Real.sqrt_one] at h1
  have hinv_one : Tendsto (fun A : ℝ ↦ 1 / Real.sqrt (1 - 4 * γ / A ^ 2)) atBot (nhds 1) := by
    have h1 : Tendsto (fun A : ℝ ↦ 1 / Real.sqrt (1 - 4 * γ / A ^ 2)) atBot (nhds (1 / 1)) :=
      tendsto_const_nhds.div hsqrt_one one_ne_zero
    rwa [div_one] at h1
  have hlim : Tendsto (fun A : ℝ ↦ (1 / 2 : ℝ) * (1 + 1 / Real.sqrt (1 - 4 * γ / A ^ 2)))
      atBot (nhds ((1 / 2 : ℝ) * (1 + 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add hinv_one)
  have hval : (1 / 2 : ℝ) * (1 + 1) = 1 := by norm_num
  rwa [hval] at hlim

/-- For `γ > 0`, `deriv (negBranchReal γ)` does not tend to `-∞` as `A → -∞` (since it exceeds
`1` for all `A < -2 √γ` and converges to `1`). -/
theorem not_tendsto_deriv_negBranchReal_atBot {γ : ℝ} (hγ : 0 < γ) :
    ¬ Filter.Tendsto (deriv (negBranchReal γ)) Filter.atBot Filter.atBot := by
  intro hbot
  obtain ⟨A, hlt, hgt⟩ := ((hbot.eventually (eventually_lt_atBot 1)).and
    ((eventually_lt_atBot (-2 * Real.sqrt γ)).mono fun A hA ↦
      deriv_negBranchReal_gt_one γ A hγ hA)).exists
  exact lt_asymm hlt hgt

/-- As `A → -∞`, `negBranchReal γ A` diverges to `-∞`. -/
theorem tendsto_negBranchReal_atBot (γ : ℝ) :
    Tendsto (negBranchReal γ) atBot atBot := by
  have hhalf : Tendsto (fun A : ℝ ↦ (1 / 2 : ℝ) * A) atBot atBot :=
    Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2) tendsto_id
  refine tendsto_atBot_mono (fun A ↦ ?_) hhalf
  rw [negBranchReal_def]
  have hrt : 0 ≤ Real.sqrt (A ^ 2 - 4 * γ) := Real.sqrt_nonneg _
  linarith

end NegativeBranchAsymptotics

end Papers.arxiv_2503_13331
