module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. McGinnis, Xinbo Li, Toshiyuki
   Ogawa, Yoichiro Mori, "Isochronal Phase Reduction and Speed Correction of a Pulse in a
   Stochastic Kinematic Model", arXiv:2508.09455 (v1), https://arxiv.org/abs/2508.09455v1, DOI:
   https://doi.org/10.1137/25m1787720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2508_09455.KinematicPDE
public import Papers.arxiv_2508_09455.PhaseStatistics
public import Papers.arxiv_2508_09455.PiecewiseLinearPulse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Isochronal Phase Map Derivatives and Algorithm Coefficient Integrals

Formalization of `main.tex` (`arXiv:2508.09455v1`), Sections 3 and
3.2 (lines 667–775, 883–992): isochronal phase map `π = θ + Θ`, its 1st and 2nd directional
derivatives under the improper integral sign, Algorithm Step 1–5 Fourier directions, finite-horizon
coefficient integrals `S_{2k}(T_s)`, `S_{2k+1}(T_s)`, and `R_k(T_s)`, their convergence as
`T_s → ∞` to the reduced SDE coefficients, assembly into `reducedPhaseProcess`, and the sine
diffusion integral discrepancy on line 956.

## Main declarations

* **Isochronal map & directional derivatives**: `kinematicPhaseShift`, `kinematicIsochronalMap`,
  `kinematicPhaseShift_eq_integral_midpointRhsTheta`, `kinematicIsochronalMap_add_theta`,
  `kinematicPhaseShift_stationary`, `kinematicIsochronalMap_stationary`,
  `hasDerivAt_kinematicPhaseShift`, `hasDerivAt_kinematicPhaseShift_split`,
  `hasDerivAt_firstDeriv_kinematicPhaseShift`, `hasDerivAt_firstDeriv_kinematicPhaseShift_split`.
* **Algorithm Step 1–5 directions, integrals, and assembly**: `algorithmCosDir`, `algorithmSinDir`,
  `diffusionCoeffCos`, `diffusionCoeffSin`, `printedDiffusionCoeffSin`, `driftModeIntegral`,
  `tendsto_diffusionCoeffCos`, `tendsto_diffusionCoeffSin`, `tendsto_driftModeIntegral`,
  `driftModeIntegral_zero_sin`, `tendsto_assembledReducedPhaseDrift`,
  `hasLaw_assembledReducedPhaseProcess`.
* **Line 956 sine diffusion integral discrepancy**: `keenerSpeedDeriv_interfaceValMinus_eq_plus`,
  `printedDiffusionCoeffSin_keener_eq_zero`, `line956_printed_sine_integral_false`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2508.09455v1`): `\label{E:pi}`, `\label{Def:Theta}` (lines
672–691), `\label{Theta_prime}` and
`\label{theta_primeprime}` (745–773), `\label{half}` (832), Algorithm Steps 1–5 (883–992),
`\label{computed_var}` (952–959), and `\label{Computed_Mean}` (961–970).

## Formalization Notes
* On `main.tex` line 956, the sine
  diffusion coefficient integral prints `v_k^{(s)}(x_{-,*})` in both terms instead of
  `v_k^{(s)}(x_{+,*})` in the first term (causing identical vanishing for the Keener speed
  function where `c'(w_-) = c'(w_+)`); see `printedDiffusionCoeffSin_keener_eq_zero` and
  `line956_printed_sine_integral_false`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_09455

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped NNReal

local notation "μ₀" => volume.restrict (Ioi (0 : ℝ))

/-! ### 1. Isochronal map `π = θ + Θ` and its 1st/2nd directional derivatives -/
section IsochronalMap
variable {L : ℝ}

section IsochronalDefs
variable (c : ℝ → ℝ) (c₀ : ℝ) (xMinusStar xPlusStar : AddCircle L)
  (φ : ℝ → (AddCircle L → ℝ) → ℝ → AddCircle L → ℝ) (w₀ : AddCircle L → ℝ)

/-- Asymptotic phase-shift functional `Θ(ŵ₀, ρ₀)` (`\label{Def:Theta}`, line 689). -/
def kinematicPhaseShift (ρ₀ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), ((c (φ t w₀ ρ₀ xPlusStar) - c (φ t w₀ ρ₀ xMinusStar)) / 2 - c₀)

theorem kinematicPhaseShift_def (ρ₀ : ℝ) : kinematicPhaseShift c c₀ xMinusStar xPlusStar φ w₀ ρ₀ =
    ∫ t in Ioi (0 : ℝ), ((c (φ t w₀ ρ₀ xPlusStar) - c (φ t w₀ ρ₀ xMinusStar)) / 2 - c₀) := rfl

/-- `kinematicPhaseShift` integrates `kinematicMidpointRhsTheta` along the flow `φ`. -/
theorem kinematicPhaseShift_eq_integral_midpointRhsTheta (ρ₀ : ℝ) :
    kinematicPhaseShift c c₀ xMinusStar xPlusStar φ w₀ ρ₀ = ∫ t in Ioi (0 : ℝ),
      kinematicMidpointRhsTheta c c₀ (φ t w₀ ρ₀ xPlusStar) (φ t w₀ ρ₀ xMinusStar) := rfl

/-- Isochronal phase map `π(ŵ₀, θ₀, ρ₀) = θ₀ + Θ(ŵ₀, ρ₀)` (`\label{E:pi}`, line 674). -/
def kinematicIsochronalMap (θ₀ ρ₀ : ℝ) : ℝ :=
  θ₀ + kinematicPhaseShift c c₀ xMinusStar xPlusStar φ w₀ ρ₀

theorem kinematicIsochronalMap_def (θ₀ ρ₀ : ℝ) :
    kinematicIsochronalMap c c₀ xMinusStar xPlusStar φ w₀ θ₀ ρ₀ =
      θ₀ + kinematicPhaseShift c c₀ xMinusStar xPlusStar φ w₀ ρ₀ := rfl

/-- Equivariance of `kinematicIsochronalMap` under additive shifts of `θ₀`. -/
theorem kinematicIsochronalMap_add_theta (θ₀ s ρ₀ : ℝ) :
    kinematicIsochronalMap c c₀ xMinusStar xPlusStar φ w₀ (θ₀ + s) ρ₀ =
      kinematicIsochronalMap c c₀ xMinusStar xPlusStar φ w₀ θ₀ ρ₀ + s := by
  rw [kinematicIsochronalMap_def, kinematicIsochronalMap_def]; ring
end IsochronalDefs

/-- Along a stationary trajectory with `c(w_*(x_{+,*})) = c₀` and `c(w_*(x_{-,*})) = -c₀`,
`kinematicPhaseShift` vanishes. -/
theorem kinematicPhaseShift_stationary {c : ℝ → ℝ} {c₀ ρStar : ℝ} {xMinusStar xPlusStar :
    AddCircle L} {φ : ℝ → (AddCircle L → ℝ) → ℝ → AddCircle L → ℝ} {wStar : AddCircle L → ℝ}
    (hφ : ∀ t > 0, φ t wStar ρStar = wStar) (hcP : c (wStar xPlusStar) = c₀)
    (hcM : c (wStar xMinusStar) = -c₀) :
    kinematicPhaseShift c c₀ xMinusStar xPlusStar φ wStar ρStar = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by rw [hφ t ht, hcP, hcM]; ring

/-- Along a stationary trajectory with `c(w_*(x_{+,*})) = c₀` and `c(w_*(x_{-,*})) = -c₀`,
`kinematicIsochronalMap` reduces to the initial phase `θ₀`. -/
theorem kinematicIsochronalMap_stationary {c : ℝ → ℝ} {c₀ ρStar : ℝ} {xMinusStar xPlusStar :
    AddCircle L} {φ : ℝ → (AddCircle L → ℝ) → ℝ → AddCircle L → ℝ} {wStar : AddCircle L → ℝ}
    (θ₀ : ℝ) (hφ : ∀ t > 0, φ t wStar ρStar = wStar) (hcP : c (wStar xPlusStar) = c₀)
    (hcM : c (wStar xMinusStar) = -c₀) :
    kinematicIsochronalMap c c₀ xMinusStar xPlusStar φ wStar θ₀ ρStar = θ₀ := by
  rw [kinematicIsochronalMap_def, kinematicPhaseShift_stationary hφ hcP hcM, add_zero]

private lemma integral_half_sub {f g : ℝ → ℝ} (hf : Integrable f μ₀) (hg : Integrable g μ₀) :
    (∫ t in Ioi (0 : ℝ), (f t - g t) / 2) =
      (1 / 2) * (∫ t in Ioi (0 : ℝ), f t) - (1 / 2) * (∫ t in Ioi (0 : ℝ), g t) := by
  rw [show (fun t ↦ (f t - g t) / 2) = fun t ↦ (1 / 2) * f t - (1 / 2) * g t from funext fun _ ↦ by
      ring, integral_sub (hf.const_mul _) (hg.const_mul _),
    integral_const_mul (1 / 2 : ℝ), integral_const_mul (1 / 2 : ℝ)]

section PhaseShiftDerivs
variable {c : ℝ → ℝ} {c'Plus c'Minus : ℝ} {xMinusStar xPlusStar : AddCircle L}
  {φ : ℝ → (AddCircle L → ℝ) → ℝ → AddCircle L → ℝ} {φ' : ℝ → ℝ → AddCircle L → ℝ}
  {v : ℝ → AddCircle L → ℝ} {wStar v₀ : AddCircle L → ℝ} {ρStar : ℝ} {U : Set ℝ} {bound : ℝ → ℝ}
  (hU : U ∈ 𝓝 (0 : ℝ)) (hφStat : ∀ t > 0, φ t wStar ρStar = wStar)
  (hc'P : HasDerivAt c c'Plus (wStar xPlusStar)) (hc'M : HasDerivAt c c'Minus (wStar xMinusStar))
  (hvP : ∀ t > 0, φ' t 0 xPlusStar = v t xPlusStar)
  (hvM : ∀ t > 0, φ' t 0 xMinusStar = v t xMinusStar) (hBoundInt : Integrable bound μ₀)
  (hφDiffP : ∀ᵐ t ∂μ₀, ∀ ε ∈ U,
    HasDerivAt (fun r : ℝ ↦ φ t (wStar + r • v₀) ρStar xPlusStar) (φ' t ε xPlusStar) ε)
  (hφDiffM : ∀ᵐ t ∂μ₀, ∀ ε ∈ U,
    HasDerivAt (fun r : ℝ ↦ φ t (wStar + r • v₀) ρStar xMinusStar) (φ' t ε xMinusStar) ε)

private lemma ae_firstDeriv_zero (hφStat : ∀ t > 0, φ t wStar ρStar = wStar)
    (hc'P : HasDerivAt c c'Plus (wStar xPlusStar)) (hc'M : HasDerivAt c c'Minus (wStar xMinusStar))
    (hvP : ∀ t > 0, φ' t 0 xPlusStar = v t xPlusStar)
    (hvM : ∀ t > 0, φ' t 0 xMinusStar = v t xMinusStar) :
    (fun t ↦ (c'Plus * v t xPlusStar - c'Minus * v t xMinusStar) / 2) =ᵐ[μ₀]
      fun t ↦ (deriv c (φ t (wStar + (0 : ℝ) • v₀) ρStar xPlusStar) * φ' t 0 xPlusStar -
        deriv c (φ t (wStar + (0 : ℝ) • v₀) ρStar xMinusStar) * φ' t 0 xMinusStar) / 2 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [zero_smul, add_zero, hφStat t ht, hc'P.deriv, hc'M.deriv, hvP t ht, hvM t ht]

include hU hφStat hc'P hc'M hvP hvM hBoundInt hφDiffP hφDiffM

section FirstPhaseDeriv
variable {c₀ : ℝ} (hcP : c (wStar xPlusStar) = c₀) (hcM : c (wStar xMinusStar) = -c₀)
  (hMeas : ∀ᶠ ε : ℝ in 𝓝 0, AEStronglyMeasurable (fun t ↦ (c (φ t (wStar + ε • v₀) ρStar xPlusStar)
    - c (φ t (wStar + ε • v₀) ρStar xMinusStar)) / 2 - c₀) μ₀)
  (hBound : ∀ᵐ t ∂μ₀, ∀ ε ∈ U, ‖(deriv c (φ t (wStar + ε • v₀) ρStar xPlusStar) * φ' t ε xPlusStar -
    deriv c (φ t (wStar + ε • v₀) ρStar xMinusStar) * φ' t ε xMinusStar) / 2‖ ≤ bound t)
  (hcDiffP : ∀ᵐ t ∂μ₀, ∀ ε ∈ U, DifferentiableAt ℝ c (φ t (wStar + ε • v₀) ρStar xPlusStar))
  (hcDiffM : ∀ᵐ t ∂μ₀, ∀ ε ∈ U, DifferentiableAt ℝ c (φ t (wStar + ε • v₀) ρStar xMinusStar))
include hcP hcM hMeas hBound hcDiffP hcDiffM

/-- First directional derivative of `Θ` along `ε ↦ w_* + ε v₀` at `0`. -/
theorem hasDerivAt_kinematicPhaseShift (hMeas' : AEStronglyMeasurable
    (fun t ↦ (c'Plus * v t xPlusStar - c'Minus * v t xMinusStar) / 2) μ₀) :
    HasDerivAt (fun ε : ℝ ↦ kinematicPhaseShift c c₀ xMinusStar xPlusStar φ (wStar + ε • v₀) ρStar)
      (∫ t in Ioi (0 : ℝ), (c'Plus * v t xPlusStar - c'Minus * v t xMinusStar) / 2) 0 := by
  have heq := ae_firstDeriv_zero (v₀ := v₀) hφStat hc'P hc'M hvP hvM
  have hInt₀ : Integrable (fun t ↦ (c (φ t (wStar + (0 : ℝ) • v₀) ρStar xPlusStar) -
      c (φ t (wStar + (0 : ℝ) • v₀) ρStar xMinusStar)) / 2 - c₀) μ₀ :=
    (integrable_zero ℝ ℝ _).congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Pi.zero_apply, zero_smul, add_zero, hφStat t ht, hcP, hcM]; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hMeas hInt₀
    (hMeas'.congr heq) hBound hBoundInt (by
      filter_upwards [hφDiffP, hφDiffM, hcDiffP, hcDiffM] with t hP hM hcP' hcM' ε hε
      exact ((((hcP' ε hε).hasDerivAt.comp ε (hP ε hε)).fun_sub
        ((hcM' ε hε).hasDerivAt.comp ε (hM ε hε))).div_const 2).sub_const c₀)).2
  rwa [integral_congr_ae heq.symm] at hres

/-- Split-integral form of `\label{Theta_prime}`: `(1/2) ∫ c'_+ v_+ - (1/2) ∫ c'_- v_-`. -/
theorem hasDerivAt_kinematicPhaseShift_split
    (hIntP : Integrable (fun t ↦ c'Plus * v t xPlusStar) μ₀)
    (hIntM : Integrable (fun t ↦ c'Minus * v t xMinusStar) μ₀) :
    HasDerivAt (fun ε : ℝ ↦ kinematicPhaseShift c c₀ xMinusStar xPlusStar φ (wStar + ε • v₀) ρStar)
      ((1 / 2) * (∫ t in Ioi (0 : ℝ), c'Plus * v t xPlusStar) -
        (1 / 2) * (∫ t in Ioi (0 : ℝ), c'Minus * v t xMinusStar)) 0 :=
  integral_half_sub hIntP hIntM ▸
    hasDerivAt_kinematicPhaseShift hU hφStat hc'P hc'M hvP hvM hBoundInt hφDiffP hφDiffM
      hcP hcM hMeas hBound hcDiffP hcDiffM ((hIntP.sub hIntM).div_const 2).aestronglyMeasurable
end FirstPhaseDeriv

section SecondPhaseDeriv
variable {c''Plus c''Minus : ℝ} {φ'' : ℝ → ℝ → AddCircle L → ℝ} {ν : ℝ → AddCircle L → ℝ}
  (hc''P : HasDerivAt (deriv c) c''Plus (wStar xPlusStar))
  (hc''M : HasDerivAt (deriv c) c''Minus (wStar xMinusStar))
  (hνP : ∀ t > 0, φ'' t 0 xPlusStar = 2 * ν t xPlusStar)
  (hνM : ∀ t > 0, φ'' t 0 xMinusStar = 2 * ν t xMinusStar)
  (hMeas₁ : ∀ᶠ ε : ℝ in 𝓝 0, AEStronglyMeasurable (fun t ↦ (deriv c
    (φ t (wStar + ε • v₀) ρStar xPlusStar) * φ' t ε xPlusStar -
    deriv c (φ t (wStar + ε • v₀) ρStar xMinusStar) * φ' t ε xMinusStar) / 2) μ₀)
  (hInt₁ : Integrable (fun t ↦ (c'Plus * v t xPlusStar - c'Minus * v t xMinusStar) / 2) μ₀)
  (hBound : ∀ᵐ t ∂μ₀, ∀ ε ∈ U,
    ‖((deriv (deriv c) (φ t (wStar + ε • v₀) ρStar xPlusStar) * (φ' t ε xPlusStar) ^ 2 -
        deriv (deriv c) (φ t (wStar + ε • v₀) ρStar xMinusStar) * (φ' t ε xMinusStar) ^ 2) / 2 +
      (deriv c (φ t (wStar + ε • v₀) ρStar xPlusStar) * φ'' t ε xPlusStar -
        deriv c (φ t (wStar + ε • v₀) ρStar xMinusStar) * φ'' t ε xMinusStar) / 2)‖ ≤ bound t)
  (hφ'DiffP : ∀ᵐ t ∂μ₀, ∀ ε ∈ U, HasDerivAt (fun r ↦ φ' t r xPlusStar) (φ'' t ε xPlusStar) ε)
  (hφ'DiffM : ∀ᵐ t ∂μ₀, ∀ ε ∈ U, HasDerivAt (fun r ↦ φ' t r xMinusStar) (φ'' t ε xMinusStar) ε)
  (hc'DiffP : ∀ᵐ t ∂μ₀, ∀ ε ∈ U, DifferentiableAt ℝ (deriv c)
    (φ t (wStar + ε • v₀) ρStar xPlusStar))
  (hc'DiffM : ∀ᵐ t ∂μ₀, ∀ ε ∈ U, DifferentiableAt ℝ (deriv c)
    (φ t (wStar + ε • v₀) ρStar xMinusStar))
include hc''P hc''M hνP hνM hMeas₁ hInt₁ hBound hφ'DiffP hφ'DiffM hc'DiffP hc'DiffM

/-- Second directional derivative of `Θ` along `ε ↦ w_* + ε v₀` at `0`, where `D²φ = 2 ν`. -/
theorem hasDerivAt_firstDeriv_kinematicPhaseShift (hMeas₂ : AEStronglyMeasurable
    (fun t ↦ (c''Plus * (v t xPlusStar) ^ 2 - c''Minus * (v t xMinusStar) ^ 2) / 2 +
      (c'Plus * (2 * ν t xPlusStar) - c'Minus * (2 * ν t xMinusStar)) / 2) μ₀) :
    HasDerivAt (fun ε : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        (deriv c (φ t (wStar + ε • v₀) ρStar xPlusStar) * φ' t ε xPlusStar -
          deriv c (φ t (wStar + ε • v₀) ρStar xMinusStar) * φ' t ε xMinusStar) / 2)
      (∫ t in Ioi (0 : ℝ), ((c''Plus * (v t xPlusStar) ^ 2 - c''Minus * (v t xMinusStar) ^ 2) / 2 +
        (c'Plus * (2 * ν t xPlusStar) - c'Minus * (2 * ν t xMinusStar)) / 2)) 0 := by
  have heq₂ : (fun t ↦ (c''Plus * (v t xPlusStar) ^ 2 - c''Minus * (v t xMinusStar) ^ 2) / 2 +
        (c'Plus * (2 * ν t xPlusStar) - c'Minus * (2 * ν t xMinusStar)) / 2) =ᵐ[μ₀] fun t ↦
      ((deriv (deriv c) (φ t (wStar + (0 : ℝ) • v₀) ρStar xPlusStar) * (φ' t 0 xPlusStar) ^ 2 -
          deriv (deriv c) (φ t (wStar + (0 : ℝ) • v₀) ρStar xMinusStar) * (φ' t 0 xMinusStar) ^ 2) /
          2 + (deriv c (φ t (wStar + (0 : ℝ) • v₀) ρStar xPlusStar) * φ'' t 0 xPlusStar -
          deriv c (φ t (wStar + (0 : ℝ) • v₀) ρStar xMinusStar) * φ'' t 0 xMinusStar) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [zero_smul, add_zero, hφStat t ht, hc'P.deriv, hc'M.deriv, hc''P.deriv, hc''M.deriv,
      hvP t ht, hvM t ht, hνP t ht, hνM t ht]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hMeas₁
    (hInt₁.congr <| ae_firstDeriv_zero (v₀ := v₀) hφStat hc'P hc'M hvP hvM)
    (hMeas₂.congr heq₂) hBound hBoundInt (by
      filter_upwards [hφDiffP, hφDiffM, hφ'DiffP, hφ'DiffM, hc'DiffP, hc'DiffM] with
        t hP hM hP' hM' hcP' hcM' ε hε
      refine ((((hcP' ε hε).hasDerivAt.comp ε (hP ε hε)).fun_mul (hP' ε hε) |>.fun_sub
        (((hcM' ε hε).hasDerivAt.comp ε (hM ε hε)).fun_mul (hM' ε hε))).div_const 2).congr_deriv ?_
      dsimp only [Function.comp_apply]; ring)).2
  rwa [integral_congr_ae heq₂.symm] at hres

/-- Split-integral form of `\label{theta_primeprime}` and `\label{half}`:
`(1/2) ∫ c''_+ v_+² - (1/2) ∫ c''_- v_-² + ∫ c'_+ ν_+ - ∫ c'_- ν_-`. -/
theorem hasDerivAt_firstDeriv_kinematicPhaseShift_split
    (hIntV2P : Integrable (fun t ↦ c''Plus * (v t xPlusStar) ^ 2) μ₀)
    (hIntV2M : Integrable (fun t ↦ c''Minus * (v t xMinusStar) ^ 2) μ₀)
    (hIntNuP : Integrable (fun t ↦ c'Plus * ν t xPlusStar) μ₀)
    (hIntNuM : Integrable (fun t ↦ c'Minus * ν t xMinusStar) μ₀) :
    HasDerivAt (fun ε : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        (deriv c (φ t (wStar + ε • v₀) ρStar xPlusStar) * φ' t ε xPlusStar -
          deriv c (φ t (wStar + ε • v₀) ρStar xMinusStar) * φ' t ε xMinusStar) / 2)
      ((1 / 2) * (∫ t in Ioi (0 : ℝ), c''Plus * (v t xPlusStar) ^ 2) -
        (1 / 2) * (∫ t in Ioi (0 : ℝ), c''Minus * (v t xMinusStar) ^ 2) +
        (∫ t in Ioi (0 : ℝ), c'Plus * ν t xPlusStar) -
        (∫ t in Ioi (0 : ℝ), c'Minus * ν t xMinusStar)) 0 := by
  have hA : Integrable (fun t ↦ (c''Plus * (v t xPlusStar) ^ 2 - c''Minus * (v t xMinusStar) ^ 2) /
      2) μ₀ := (hIntV2P.sub hIntV2M).div_const 2
  have hB : Integrable (fun t ↦ (c'Plus * (2 * ν t xPlusStar) - c'Minus * (2 * ν t xMinusStar)) / 2)
      μ₀ :=
    (hIntNuP.sub hIntNuM).congr <| Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring
  convert hasDerivAt_firstDeriv_kinematicPhaseShift hU hφStat hc'P hc'M hvP hvM hBoundInt hφDiffP
    hφDiffM hc''P hc''M hνP hνM hMeas₁ hInt₁ hBound hφ'DiffP hφ'DiffM hc'DiffP hc'DiffM
    (hA.add hB).aestronglyMeasurable using 1
  rw [integral_add hA hB, integral_half_sub hIntV2P hIntV2M,
    show (fun t ↦ (c'Plus * (2 * ν t xPlusStar) - c'Minus * (2 * ν t xMinusStar)) / 2) =
      fun t ↦ c'Plus * ν t xPlusStar - c'Minus * ν t xMinusStar from funext fun _ ↦ by ring,
    integral_sub hIntNuP hIntNuM]; ring
end SecondPhaseDeriv
end PhaseShiftDerivs
end IsochronalMap

/-! ### 2. Algorithm Step 1–5 directions, finite-horizon integrals, assembly, and Erratum 2 -/
section AlgorithmIntegrals
section AlgDirs
variable {L : ℝ} (hL : 0 < L) (h : ℝ → ℝ) (wStar : AddCircle L → ℝ)
  (xMinusStar xPlusStar : AddCircle L)

/-- Cosine Fourier direction `h(w_*(ξ)) cos(2 π k x(ξ, ρ_*) / L)` (Step 1, line 915). -/
def algorithmCosDir (k : ℕ) (ξ : AddCircle L) : ℝ := h (wStar ξ) * Real.cos (2 * Real.pi *
  (k : ℝ) * shiftedInvCoord hL xMinusStar xPlusStar (halfWidthCoord hL xMinusStar xPlusStar) ξ / L)

theorem algorithmCosDir_def (k : ℕ) (ξ : AddCircle L) :
    algorithmCosDir hL h wStar xMinusStar xPlusStar k ξ = h (wStar ξ) * Real.cos (2 * Real.pi *
      (k : ℝ) * shiftedInvCoord hL xMinusStar xPlusStar (halfWidthCoord hL xMinusStar xPlusStar) ξ /
        L) := rfl

/-- Sine Fourier direction `h(w_*(ξ)) sin(2 π k x(ξ, ρ_*) / L)` (Step 1, line 915). -/
def algorithmSinDir (k : ℕ) (ξ : AddCircle L) : ℝ := h (wStar ξ) * Real.sin (2 * Real.pi *
  (k : ℝ) * shiftedInvCoord hL xMinusStar xPlusStar (halfWidthCoord hL xMinusStar xPlusStar) ξ / L)

theorem algorithmSinDir_def (k : ℕ) (ξ : AddCircle L) :
    algorithmSinDir hL h wStar xMinusStar xPlusStar k ξ = h (wStar ξ) * Real.sin (2 * Real.pi *
      (k : ℝ) * shiftedInvCoord hL xMinusStar xPlusStar (halfWidthCoord hL xMinusStar xPlusStar) ξ /
        L) := rfl

@[simp] theorem algorithmCosDir_zero (ξ : AddCircle L) :
    algorithmCosDir hL h wStar xMinusStar xPlusStar 0 ξ = h (wStar ξ) := by
  simp [algorithmCosDir_def]

@[simp] theorem algorithmSinDir_zero (ξ : AddCircle L) :
    algorithmSinDir hL h wStar xMinusStar xPlusStar 0 ξ = 0 := by simp [algorithmSinDir_def]
end AlgDirs

section FiniteHorizonDefs
variable (a c'Plus c'Minus : ℝ)

/-- Finite-horizon cosine diffusion coefficient `S_{2k}(T_s)` (`\label{computed_var}`, 954). -/
def diffusionCoeffCos (vCosPlus vCosMinus : ℝ → ℝ) (Ts : ℝ) : ℝ :=
  (a / 2) * ∫ t in Ioc (0 : ℝ) Ts, (c'Plus * vCosPlus t - c'Minus * vCosMinus t)

theorem diffusionCoeffCos_def (vCosPlus vCosMinus : ℝ → ℝ) (Ts : ℝ) :
    diffusionCoeffCos a c'Plus c'Minus vCosPlus vCosMinus Ts =
      (a / 2) * ∫ t in Ioc (0 : ℝ) Ts, (c'Plus * vCosPlus t - c'Minus * vCosMinus t) := rfl

/-- Repaired sine diffusion coefficient `S_{2k+1}(T_s)` (line 956, using `v^{(s)}_k(x_{+,*})`). -/
def diffusionCoeffSin (vSinPlus vSinMinus : ℝ → ℝ) (Ts : ℝ) : ℝ :=
  (a / 2) * ∫ t in Ioc (0 : ℝ) Ts, (c'Plus * vSinPlus t - c'Minus * vSinMinus t)

theorem diffusionCoeffSin_def (vSinPlus vSinMinus : ℝ → ℝ) (Ts : ℝ) :
    diffusionCoeffSin a c'Plus c'Minus vSinPlus vSinMinus Ts =
      (a / 2) * ∫ t in Ioc (0 : ℝ) Ts, (c'Plus * vSinPlus t - c'Minus * vSinMinus t) := rfl

/-- Verbatim printed sine diffusion integral (line 956), using `x_{-,*}` in both terms. -/
def printedDiffusionCoeffSin (vSinMinus : ℝ → ℝ) (Ts : ℝ) : ℝ :=
  (a / 2) * ∫ t in Ioc (0 : ℝ) Ts, (c'Plus * vSinMinus t - c'Minus * vSinMinus t)

theorem printedDiffusionCoeffSin_def (vSinMinus : ℝ → ℝ) (Ts : ℝ) :
    printedDiffusionCoeffSin a c'Plus c'Minus vSinMinus Ts =
      (a / 2) * ∫ t in Ioc (0 : ℝ) Ts, (c'Plus * vSinMinus t - c'Minus * vSinMinus t) := rfl

/-- Finite-horizon drift mode integral `R_k(T_s)` (`\label{Computed_Mean}`, lines 963–968). -/
def driftModeIntegral (c''Plus c''Minus : ℝ)
    (vCosPlus vSinPlus vCosMinus vSinMinus νCosPlus νSinPlus νCosMinus νSinMinus : ℝ → ℝ)
    (Ts : ℝ) : ℝ :=
  a ^ 2 * ((1 / 2) * (∫ t in Ioc (0 : ℝ) Ts, c''Plus * ((vCosPlus t) ^ 2 + (vSinPlus t) ^ 2)) -
    (1 / 2) * (∫ t in Ioc (0 : ℝ) Ts, c''Minus * ((vCosMinus t) ^ 2 + (vSinMinus t) ^ 2)) +
    (∫ t in Ioc (0 : ℝ) Ts, c'Plus * (νCosPlus t + νSinPlus t)) -
    (∫ t in Ioc (0 : ℝ) Ts, c'Minus * (νCosMinus t + νSinMinus t)))

theorem driftModeIntegral_def (c''Plus c''Minus : ℝ)
    (vCosPlus vSinPlus vCosMinus vSinMinus νCosPlus νSinPlus νCosMinus νSinMinus : ℝ → ℝ)
    (Ts : ℝ) : driftModeIntegral a c'Plus c'Minus c''Plus c''Minus
      vCosPlus vSinPlus vCosMinus vSinMinus νCosPlus νSinPlus νCosMinus νSinMinus Ts =
    a ^ 2 * ((1 / 2) * (∫ t in Ioc (0 : ℝ) Ts, c''Plus * ((vCosPlus t) ^ 2 + (vSinPlus t) ^ 2)) -
      (1 / 2) * (∫ t in Ioc (0 : ℝ) Ts, c''Minus * ((vCosMinus t) ^ 2 + (vSinMinus t) ^ 2)) +
      (∫ t in Ioc (0 : ℝ) Ts, c'Plus * (νCosPlus t + νSinPlus t)) -
      (∫ t in Ioc (0 : ℝ) Ts, c'Minus * (νCosMinus t + νSinMinus t))) := rfl

/-- When the sine variation vanishes (as at `k = 0`, where `algorithmSinDir ... 0 = 0`),
`driftModeIntegral` reduces to the pure cosine-mode second-variation integral. -/
theorem driftModeIntegral_zero_sin (c''Plus c''Minus : ℝ)
    (vCosPlus vCosMinus νCosPlus νCosMinus : ℝ → ℝ) (Ts : ℝ) :
    driftModeIntegral a c'Plus c'Minus c''Plus c''Minus
        vCosPlus 0 vCosMinus 0 νCosPlus 0 νCosMinus 0 Ts =
      a ^ 2 * ((1 / 2) * (∫ t in Ioc (0 : ℝ) Ts, c''Plus * (vCosPlus t) ^ 2) -
        (1 / 2) * (∫ t in Ioc (0 : ℝ) Ts, c''Minus * (vCosMinus t) ^ 2) +
        (∫ t in Ioc (0 : ℝ) Ts, c'Plus * νCosPlus t) -
        (∫ t in Ioc (0 : ℝ) Ts, c'Minus * νCosMinus t)) := by
  simp [driftModeIntegral_def]
end FiniteHorizonDefs

private lemma tendsto_setIntegral_Ioc_atTop {f : ℝ → ℝ} (hf : Integrable f μ₀) :
    Tendsto (fun T : ℝ ↦ ∫ t in Ioc (0 : ℝ) T, f t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
  simp_rw [show ∀ T : ℝ, ∫ t in Ioc (0 : ℝ) T, f t = ∫ t in Ioi (0 : ℝ),
      (Ioc (0 : ℝ) T).indicator f t from fun _ ↦ by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
    hf.norm <| by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact
    tendsto_const_nhds.congr' <| (eventually_ge_atTop t).mono fun T hT ↦
      (indicator_of_mem (show t ∈ Ioc (0 : ℝ) T from ⟨ht, hT⟩) f).symm

/-- Convergence of the finite-horizon cosine diffusion coefficient `S_{2k}(T_s)` as `T_s → ∞` to
the improper integral over `(0, ∞)`. -/
theorem tendsto_diffusionCoeffCos {a c'Plus c'Minus : ℝ} {vCosPlus vCosMinus : ℝ → ℝ}
    (hint : Integrable (fun t ↦ c'Plus * vCosPlus t - c'Minus * vCosMinus t) μ₀) :
    Tendsto (diffusionCoeffCos a c'Plus c'Minus vCosPlus vCosMinus) atTop
      (𝓝 ((a / 2) * ∫ t in Ioi (0 : ℝ), (c'Plus * vCosPlus t - c'Minus * vCosMinus t))) :=
  (tendsto_setIntegral_Ioc_atTop hint).const_mul (a / 2)

/-- Convergence of the repaired finite-horizon sine diffusion coefficient `S_{2k+1}(T_s)` as
`T_s → ∞` to the improper integral over `(0, ∞)`. -/
theorem tendsto_diffusionCoeffSin {a c'Plus c'Minus : ℝ} {vSinPlus vSinMinus : ℝ → ℝ}
    (hint : Integrable (fun t ↦ c'Plus * vSinPlus t - c'Minus * vSinMinus t) μ₀) :
    Tendsto (diffusionCoeffSin a c'Plus c'Minus vSinPlus vSinMinus) atTop
      (𝓝 ((a / 2) * ∫ t in Ioi (0 : ℝ), (c'Plus * vSinPlus t - c'Minus * vSinMinus t))) :=
  (tendsto_setIntegral_Ioc_atTop hint).const_mul (a / 2)

/-- Convergence of the finite-horizon drift mode integral `R_k(T_s)` as `T_s → ∞` to the
corresponding improper integral over `(0, ∞)`. -/
theorem tendsto_driftModeIntegral {a c'Plus c'Minus c''Plus c''Minus : ℝ}
    {vCosPlus vSinPlus vCosMinus vSinMinus νCosPlus νSinPlus νCosMinus νSinMinus : ℝ → ℝ}
    (h1 : Integrable (fun t ↦ c''Plus * ((vCosPlus t) ^ 2 + (vSinPlus t) ^ 2)) μ₀)
    (h2 : Integrable (fun t ↦ c''Minus * ((vCosMinus t) ^ 2 + (vSinMinus t) ^ 2)) μ₀)
    (h3 : Integrable (fun t ↦ c'Plus * (νCosPlus t + νSinPlus t)) μ₀)
    (h4 : Integrable (fun t ↦ c'Minus * (νCosMinus t + νSinMinus t)) μ₀) :
    Tendsto (driftModeIntegral a c'Plus c'Minus c''Plus c''Minus
        vCosPlus vSinPlus vCosMinus vSinMinus νCosPlus νSinPlus νCosMinus νSinMinus) atTop
      (𝓝 (a ^ 2 * ((1 / 2) * (∫ t in Ioi (0 : ℝ), c''Plus * ((vCosPlus t) ^ 2 + (vSinPlus t) ^ 2))
        - (1 / 2) * (∫ t in Ioi (0 : ℝ), c''Minus * ((vCosMinus t) ^ 2 + (vSinMinus t) ^ 2)) +
        (∫ t in Ioi (0 : ℝ), c'Plus * (νCosPlus t + νSinPlus t)) -
        (∫ t in Ioi (0 : ℝ), c'Minus * (νCosMinus t + νSinMinus t))))) :=
  ((((tendsto_setIntegral_Ioc_atTop h1).const_mul (1 / 2 : ℝ)).sub
    ((tendsto_setIntegral_Ioc_atTop h2).const_mul (1 / 2 : ℝ))).add
    (tendsto_setIntegral_Ioc_atTop h3)).sub (tendsto_setIntegral_Ioc_atTop h4) |>.const_mul (a ^ 2)

/-- Step 4–5 bridge: the assembled finite-horizon drift `S(T_s) = (1/2) ∑_{k=0}^{n} R_k(T_s)`
converges as `T_s → ∞` to `(1/2) ∑_{k=0}^{n} a_k² (∇²Θ{cos_k} + ∇²Θ{sin_k})`. -/
theorem tendsto_assembledReducedPhaseDrift {a : ℕ → ℝ} {c'Plus c'Minus c''Plus c''Minus : ℝ}
    {vCosPlus vSinPlus vCosMinus vSinMinus νCosPlus νSinPlus νCosMinus νSinMinus : ℕ → ℝ → ℝ}
    (n : ℕ)
    (h1 : ∀ k ≤ n, Integrable (fun t ↦ c''Plus * ((vCosPlus k t) ^ 2 + (vSinPlus k t) ^ 2)) μ₀)
    (h2 : ∀ k ≤ n, Integrable (fun t ↦ c''Minus * ((vCosMinus k t) ^ 2 + (vSinMinus k t) ^ 2)) μ₀)
    (h3 : ∀ k ≤ n, Integrable (fun t ↦ c'Plus * (νCosPlus k t + νSinPlus k t)) μ₀)
    (h4 : ∀ k ≤ n, Integrable (fun t ↦ c'Minus * (νCosMinus k t + νSinMinus k t)) μ₀) :
    Tendsto (fun Ts : ℝ ↦ reducedPhaseDrift (fun k ↦ driftModeIntegral (a k) c'Plus c'Minus
        c''Plus c''Minus (vCosPlus k) (vSinPlus k) (vCosMinus k) (vSinMinus k)
        (νCosPlus k) (νSinPlus k) (νCosMinus k) (νSinMinus k) Ts) n)
      atTop
      (𝓝 ((1 / 2) * ∑ k ∈ Finset.range (n + 1), (a k) ^ 2 *
        ((1 / 2) * (∫ t in Ioi (0 : ℝ), c''Plus * ((vCosPlus k t) ^ 2 + (vSinPlus k t) ^ 2)) -
          (1 / 2) * (∫ t in Ioi (0 : ℝ), c''Minus * ((vCosMinus k t) ^ 2 + (vSinMinus k t) ^ 2)) +
          (∫ t in Ioi (0 : ℝ), c'Plus * (νCosPlus k t + νSinPlus k t)) -
          (∫ t in Ioi (0 : ℝ), c'Minus * (νCosMinus k t + νSinMinus k t))))) := by
  simp_rw [reducedPhaseDrift_def]
  suffices Tendsto (fun Ts : ℝ ↦ ∑ k ∈ Finset.range (n + 1), driftModeIntegral (a k) c'Plus c'Minus
        c''Plus c''Minus (vCosPlus k) (vSinPlus k) (vCosMinus k) (vSinMinus k)
        (νCosPlus k) (νSinPlus k) (νCosMinus k) (νSinMinus k) Ts) atTop
      (𝓝 (∑ k ∈ Finset.range (n + 1), (a k) ^ 2 *
        ((1 / 2) * (∫ t in Ioi (0 : ℝ), c''Plus * ((vCosPlus k t) ^ 2 + (vSinPlus k t) ^ 2)) -
          (1 / 2) * (∫ t in Ioi (0 : ℝ), c''Minus * ((vCosMinus k t) ^ 2 + (vSinMinus k t) ^ 2)) +
          (∫ t in Ioi (0 : ℝ), c'Plus * (νCosPlus k t + νSinPlus k t)) -
          (∫ t in Ioi (0 : ℝ), c'Minus * (νCosMinus k t + νSinMinus k t))))) from
    this.const_mul (1 / 2 : ℝ)
  induction n with
  | zero =>
    simpa only [zero_add, Finset.sum_range_one] using
      tendsto_driftModeIntegral (a := a 0) (h1 0 le_rfl) (h2 0 le_rfl) (h3 0 le_rfl) (h4 0 le_rfl)
  | succ m ih =>
    simp_rw [Finset.sum_range_succ _ (m + 1)]
    exact (ih (fun k hk ↦ h1 k (Nat.le_succ_of_le hk)) (fun k hk ↦ h2 k (Nat.le_succ_of_le hk))
      (fun k hk ↦ h3 k (Nat.le_succ_of_le hk)) (fun k hk ↦ h4 k (Nat.le_succ_of_le hk))).add
      (tendsto_driftModeIntegral (a := a (m + 1)) (h1 _ le_rfl) (h2 _ le_rfl) (h3 _ le_rfl)
        (h4 _ le_rfl))

/-- Step 4–5 law assembly: plugging the finite-horizon mode integrals `R_k(T_s)` and
`S_{2k}(T_s), S_{2k+1}(T_s)` into `reducedPhaseProcess` yields an exact Gaussian phase process
with explicit mean and variance. -/
theorem hasLaw_assembledReducedPhaseProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (θ₀ σ c'Plus c'Minus c''Plus c''Minus Ts : ℝ) (a : ℕ → ℝ)
    (vCosPlus vSinPlus vCosMinus vSinMinus νCosPlus νSinPlus νCosMinus νSinMinus : ℕ → ℝ → ℝ)
    (n : ℕ) {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsPreBrownianReal (W j) P) {t : ℝ≥0}
    (hind : iIndepFun (fun j ω ↦ W j t ω) P) :
    let S := reducedPhaseDrift (fun k ↦ driftModeIntegral (a k) c'Plus c'Minus c''Plus c''Minus
      (vCosPlus k) (vSinPlus k) (vCosMinus k) (vSinMinus k)
      (νCosPlus k) (νSinPlus k) (νCosMinus k) (νSinMinus k) Ts) n
    let S_coeff : ℕ → ℝ := fun j ↦
      if Even j then diffusionCoeffCos (a (j / 2)) c'Plus c'Minus (vCosPlus (j / 2))
        (vCosMinus (j / 2)) Ts
      else diffusionCoeffSin (a (j / 2)) c'Plus c'Minus (vSinPlus (j / 2)) (vSinMinus (j / 2)) Ts
    HasLaw (reducedPhaseProcess θ₀ σ S S_coeff n W t)
      (gaussianReal (θ₀ + σ ^ 2 * S * (t : ℝ))
        (NNReal.mk (σ ^ 2 * reducedPhaseVarCoeffSq S_coeff n * (t : ℝ))
          (mul_nonneg (mul_nonneg (sq_nonneg σ) (reducedPhaseVarCoeffSq_nonneg S_coeff n))
            t.coe_nonneg))) P ∧
      ∫ ω, reducedPhaseProcess θ₀ σ S S_coeff n W t ω ∂P = σ ^ 2 * S * (t : ℝ) + θ₀ ∧
      variance (reducedPhaseProcess θ₀ σ S S_coeff n W t) P =
        (t : ℝ) * σ ^ 2 * reducedPhaseVarCoeffSq S_coeff n :=
  ⟨hasLaw_reducedPhaseProcess θ₀ σ _ _ n hW hind,
    integral_reducedPhaseProcess θ₀ σ _ _ n hW t,
    variance_reducedPhaseProcess θ₀ σ _ _ n hW hind⟩

/-- Symmetry `c'(w_-) = c'(w_+)` of the Keener speed derivative across paired interface values. -/
theorem keenerSpeedDeriv_interfaceValMinus_eq_plus (α c₀ : ℝ) :
    keenerSpeedDeriv α (interfaceValMinus α c₀) = keenerSpeedDeriv α (interfaceValPlus α c₀) := by
  rw [keenerSpeedDeriv_def, keenerSpeedDeriv_def, interfaceValMinus_eq_symm]; congr 4; ring

/-- At Keener interface derivatives, `printedDiffusionCoeffSin` vanishes identically. -/
theorem printedDiffusionCoeffSin_keener_eq_zero (α c₀ a : ℝ) (vSinMinus : ℝ → ℝ) (Ts : ℝ) :
    printedDiffusionCoeffSin a (keenerSpeedDeriv α (interfaceValPlus α c₀))
      (keenerSpeedDeriv α (interfaceValMinus α c₀)) vSinMinus Ts = 0 := by
  rw [printedDiffusionCoeffSin_def, keenerSpeedDeriv_interfaceValMinus_eq_plus]; simp

/-- Counterexample to line 956 of `main.tex` (`arXiv:2508.09455v1`): at the Section 4 / Figure 1
benchmark stationary pulse (`L = 10, α = 1/5, γ = 1/3`), `printedDiffusionCoeffSin = 0` whereas
`diffusionCoeffSin = (1/2) c'(w_*(0)) < 0`. -/
theorem line956_printed_sine_integral_false :
    ∃ (c₀ xMinusStar : ℝ) (wStar : C(AddCircle (10 : ℝ), ℝ)),
      0 < c₀ ∧ xMinusStar ∈ Ioo 0 10 ∧
      keenerSpeed (1 / 5) (wStar 0) = c₀ ∧
      -keenerSpeed (1 / 5) (wStar (xMinusStar : AddCircle (10 : ℝ))) = c₀ ∧
      let c'Plus := keenerSpeedDeriv (1 / 5) (wStar 0)
      let c'Minus := keenerSpeedDeriv (1 / 5) (wStar (xMinusStar : AddCircle (10 : ℝ)))
      printedDiffusionCoeffSin 1 c'Plus c'Minus (fun _ ↦ 0) 1 = 0 ∧
      diffusionCoeffSin 1 c'Plus c'Minus (fun _ ↦ 1) (fun _ ↦ 0) 1 = (1 / 2) * c'Plus ∧
      diffusionCoeffSin 1 c'Plus c'Minus (fun _ ↦ 1) (fun _ ↦ 0) 1 < 0 ∧
      printedDiffusionCoeffSin 1 c'Plus c'Minus (fun _ ↦ 0) 1 ≠
        diffusionCoeffSin 1 c'Plus c'Minus (fun _ ↦ 1) (fun _ ↦ 0) 1 := by
  obtain ⟨c₀, xMinusStar, wStar, hc₀, hxM, hw0, hcP, hwxM, hcM, _, _⟩ :=
    exists_benchmark_stationaryPulse
  refine ⟨c₀, xMinusStar, wStar, hc₀, hxM, hcP, hcM, ?_⟩
  dsimp only
  rw [hw0, hwxM]
  have hc'neg := keenerSpeedDeriv_neg (interfaceValPlus_mem_Ioo (1 / 5) c₀)
  have hpr := printedDiffusionCoeffSin_keener_eq_zero (1 / 5) c₀ 1 (fun _ ↦ 0) 1
  have hdiff : diffusionCoeffSin 1 (keenerSpeedDeriv (1 / 5) (interfaceValPlus (1 / 5) c₀))
      (keenerSpeedDeriv (1 / 5) (interfaceValMinus (1 / 5) c₀)) (fun _ ↦ 1) (fun _ ↦ 0) 1 =
      (1 / 2) * keenerSpeedDeriv (1 / 5) (interfaceValPlus (1 / 5) c₀) := by
    simp [diffusionCoeffSin_def]
  exact ⟨hpr, hdiff, by linarith, by linarith⟩
end AlgorithmIntegrals

end Papers.arxiv_2508_09455
