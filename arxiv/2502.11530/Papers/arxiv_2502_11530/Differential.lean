module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. S. Glavatskiy, "Non-equilibrium
   distribution function in ultra-fast processes", arXiv:2502.11530 (v1),
   https://arxiv.org/abs/2502.11530. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11530.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transient Non-Equilibrium Grand Potential Differential and Gibbs Relation

This module formalizes the differential thermodynamics of Glavatskiy's transient non-equilibrium
statistical theory (`arXiv:2502.11530v1`):

1. **Grand potential differential** (Eq. (8)) and **internal/external pressures**
   (Eq. (9)): differentiating the normalization condition $\int \rho\,\mathrm{d}\nu = 1$
   (via `helmholtzFreeEnergy` and parametric differentiation under the phase-space integral) with
   respect to $(T, \mu, V, \dot{V}, \tau_E, \tau_N)$ to obtain
   $\mathrm{d}\Omega = -S\,\mathrm{d}T - \langle N \rangle\,\mathrm{d}\mu - P\,\mathrm{d}V
   - p\tau_E\,\mathrm{d}\dot{V} - \langle \dot{N} \rangle\,\mathrm{d}(\mu\tau_N) +
   \langle \dot{E} \rangle\,\mathrm{d}\tau_E$ under dominated differentiation hypotheses.
2. **Non-equilibrium Gibbs relation** (Eq. (10)): subtracting $\mathrm{d}\Omega$ from the
   differential of $\Omega = -TS + \langle E \rangle - \mu\langle N \rangle +
   \tau_E \langle \dot{E} \rangle - \mu\tau_N \langle \dot{N} \rangle$ yields
   $T\,\mathrm{d}S = \mathrm{d}\langle E \rangle + P\,\mathrm{d}V - \mu\,\mathrm{d}\langle N \rangle
   + \tau_E\,\mathrm{d}\langle \dot{E} \rangle + p\tau_E\,\mathrm{d}\dot{V} -
   \mu\tau_N\,\mathrm{d}\langle \dot{N} \rangle$.

## Main declarations

- `Papers.«arxiv-2502.11530».meanPressure`,
  `Papers.«arxiv-2502.11530».internalPressure`: microscopic-averaged external pressure
  $p = \langle \pi \rangle$ and internal thermodynamic pressure
  $P = \langle \pi \rangle + \tau_E \langle \partial\pi/\partial V \rangle \dot{V}$.
- `Papers.«arxiv-2502.11530».hasFDerivAt_nonEqGrandPotential_of_dominated`: Fréchet differential
  (Eq. (8)) of the non-equilibrium grand potential $\Omega$.
- `Papers.«arxiv-2502.11530».hasFDerivAt_nonEqEntropy_mul_temp`,
  `Papers.«arxiv-2502.11530».nonEq_gibbs_relation`: non-equilibrium Gibbs differential relation
  (Eq. (10)) in both Fréchet-differential and increment forms.

## Source correspondence

- Eqs. (8)–(9) (`submit-arxiv.tex:161-180`):
  `meanPressure`, `internalPressure`, `hasFDerivAt_nonEqGrandPotential_of_dominated`.
- Eq. (10) (`submit-arxiv.tex:181-190`):
  `hasFDerivAt_nonEqEntropy_mul_temp`, `nonEq_gibbs_relation`.

## Formalization notes

- Eqs. (8)–(10) are formalized under the source paper's standing convention that phase-space
  averages commute with $\mathrm{d}/\mathrm{d}t$ and parameter differentiation.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2502_11530

/-! ### Phase-Space Averaged Pressures and Grand Potential Differential (Eqs. (8)–(9)) -/

section PressuresAndDifferential

/-- Phase-space averaged external (mechanical) pressure $p = \langle \pi \rangle_\mu$
(Eq. (9)). -/
noncomputable def meanPressure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (π : X → ℝ) : ℝ :=
  ∫ γ, π γ ∂μ

theorem meanPressure_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (π : X → ℝ) :
    meanPressure μ π = ∫ γ, π γ ∂μ :=
  rfl

/-- Phase-space averaged internal (thermodynamic) pressure
$P = \langle \pi \rangle_\mu + \tau_E \langle \partial\pi/\partial V \rangle_\mu \dot{V}$
(Eq. (9)). -/
noncomputable def internalPressure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (π dπV : X → ℝ) (τE dV : ℝ) : ℝ :=
  meanPressure μ π + τE * (∫ γ, dπV γ ∂μ) * dV

theorem internalPressure_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (π dπV : X → ℝ) (τE dV : ℝ) :
    internalPressure μ π dπV τE dV = meanPressure μ π + τE * (∫ γ, dπV γ ∂μ) * dV :=
  rfl

@[simp]
theorem internalPressure_zero_shift {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (π dπV : X → ℝ) (dV : ℝ) :
    internalPressure μ π dπV 0 dV = meanPressure μ π := by
  simp [internalPressure]

/-- Coordinate space of grand canonical parameters
$\theta = (T, \mu, V, \dot{V}, \tau_E, \tau_N) \in \mathbb{R}^6$. -/
abbrev GrandParam := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

/-- Effective non-equilibrium grand canonical Hamiltonian as a function of the parameter vector
$\theta = (T, \mu, V, \dot{V}, \tau_E, \tau_N)$ (Eq. (5)). -/
noncomputable def grandCanonicalEffectiveH {X : Type*} (E0 : X → ℝ → ℝ) (N dN : X → ℝ)
    (θ : GrandParam) (γ : X) : ℝ :=
  E0 γ θ.2.2.1 - θ.2.1 * N γ +
    θ.2.2.2.2.1 * (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1) -
    θ.2.1 * θ.2.2.2.2.2 * dN γ

theorem grandCanonicalEffectiveH_def {X : Type*} (E0 : X → ℝ → ℝ) (N dN : X → ℝ)
    (θ : GrandParam) (γ : X) :
    grandCanonicalEffectiveH E0 N dN θ γ =
      E0 γ θ.2.2.1 - θ.2.1 * N γ +
        θ.2.2.2.2.1 * (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1) -
        θ.2.1 * θ.2.2.2.2.2 * dN γ :=
  rfl

/-- Grand canonical partition function $Z(\theta)$ as a function of
$\theta = (T, \mu, V, \dot{V}, \tau_E, \tau_N)$. -/
noncomputable def grandPartitionParam {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (E0 : X → ℝ → ℝ) (N dN : X → ℝ) (θ : GrandParam) : ℝ :=
  gibbsPartition ν (1 / θ.1) (grandCanonicalEffectiveH E0 N dN θ)

/-- Grand potential $\Omega(\theta) = -T \ln Z(\theta)$ (Eqs. (5), (7)) as a
function of $\theta = (T, \mu, V, \dot{V}, \tau_E, \tau_N)$. -/
noncomputable def grandPotentialParam {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (E0 : X → ℝ → ℝ) (N dN : X → ℝ) (θ : GrandParam) : ℝ :=
  helmholtzFreeEnergy ν (1 / θ.1) (grandCanonicalEffectiveH E0 N dN θ)

/-- Normalized grand canonical equilibrium/transient state $\mu^*(\theta)$ as a function of
$\theta = (T, \mu, V, \dot{V}, \tau_E, \tau_N)$. -/
noncomputable def grandCanonicalStateParam {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (E0 : X → ℝ → ℝ) (N dN : X → ℝ) (θ : GrandParam) : Measure X :=
  gibbsMeasure ν (1 / θ.1) (grandCanonicalEffectiveH E0 N dN θ)

/-- Coordinate projection onto $T$. -/
noncomputable def projT : GrandParam →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)

/-- Coordinate projection onto $\mu$. -/
noncomputable def projMu : GrandParam →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ))

/-- Coordinate projection onto $V$. -/
noncomputable def projV : GrandParam →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)))

/-- Coordinate projection onto $\dot{V}$. -/
noncomputable def projDV : GrandParam →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ))))

/-- Coordinate projection onto $\tau_E$. -/
noncomputable def projTauE : GrandParam →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)))))

/-- Coordinate projection onto $\tau_N$. -/
noncomputable def projTauN : GrandParam →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)))))

/-- Fréchet differential linear form matching Eq. (8):
$L_{\Omega}(\mathrm{d}T, \mathrm{d}\mu, \mathrm{d}V, \mathrm{d}\dot{V}, \mathrm{d}\tau_E,
\mathrm{d}\tau_N) =
-S\,\mathrm{d}T - \langle N \rangle\,\mathrm{d}\mu - P\,\mathrm{d}V
- p\tau_E\,\mathrm{d}\dot{V} - \langle \dot{N} \rangle\,(\mu\,\mathrm{d}\tau_N +
\tau_N\,\mathrm{d}\mu) + \langle \dot{E} \rangle\,\mathrm{d}\tau_E$. -/
noncomputable def grandPotentialDifferential (S meanN P p meanDE meanDN : ℝ)
    (μ τE τN : ℝ) : GrandParam →L[ℝ] ℝ :=
  (-S) • projT +
  (-meanN - meanDN * τN) • projMu +
  (-P) • projV +
  (-p * τE) • projDV +
  meanDE • projTauE +
  (-μ * meanDN) • projTauN

@[simp]
theorem proj_eval (dT dμ dV ddV dτE dτN : ℝ) :
    projT (dT, dμ, dV, ddV, dτE, dτN) = dT ∧
    projMu (dT, dμ, dV, ddV, dτE, dτN) = dμ ∧
    projV (dT, dμ, dV, ddV, dτE, dτN) = dV ∧
    projDV (dT, dμ, dV, ddV, dτE, dτN) = ddV ∧
    projTauE (dT, dμ, dV, ddV, dτE, dτN) = dτE ∧
    projTauN (dT, dμ, dV, ddV, dτE, dτN) = dτN := by
  simp [projT, projMu, projV, projDV, projTauE, projTauN]

@[simp]
theorem grandPotentialDifferential_apply (S meanN P p meanDE meanDN μ τE τN : ℝ)
    (dT dμ dV ddV dτE dτN : ℝ) :
    grandPotentialDifferential S meanN P p meanDE meanDN μ τE τN
      (dT, dμ, dV, ddV, dτE, dτN) =
      -S * dT - meanN * dμ - P * dV - p * τE * ddV -
        meanDN * (μ * dτN + τN * dμ) + meanDE * dτE := by
  have hp := proj_eval dT dμ dV ddV dτE dτN
  simp only [grandPotentialDifferential, add_apply, smul_apply, smul_eq_mul,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]
  ring

private lemma hasFDerivAt_projT (θ : GrandParam) :
    HasFDerivAt (fun x : GrandParam ↦ x.1) projT θ :=
  hasFDerivAt_fst

private lemma hasFDerivAt_projMu (θ : GrandParam) :
    HasFDerivAt (fun x : GrandParam ↦ x.2.1) projMu θ :=
  (hasFDerivAt_fst (𝕜 := ℝ)).comp θ hasFDerivAt_snd

private lemma hasFDerivAt_projV (θ : GrandParam) :
    HasFDerivAt (fun x : GrandParam ↦ x.2.2.1) projV θ :=
  (hasFDerivAt_fst (𝕜 := ℝ)).comp θ ((hasFDerivAt_snd (𝕜 := ℝ)).comp θ hasFDerivAt_snd)

private lemma hasFDerivAt_projDV (θ : GrandParam) :
    HasFDerivAt (fun x : GrandParam ↦ x.2.2.2.1) projDV θ :=
  (hasFDerivAt_fst (𝕜 := ℝ)).comp θ
    ((hasFDerivAt_snd (𝕜 := ℝ)).comp θ ((hasFDerivAt_snd (𝕜 := ℝ)).comp θ hasFDerivAt_snd))

private lemma hasFDerivAt_projTauE (θ : GrandParam) :
    HasFDerivAt (fun x : GrandParam ↦ x.2.2.2.2.1) projTauE θ :=
  (hasFDerivAt_fst (𝕜 := ℝ)).comp θ
    ((hasFDerivAt_snd (𝕜 := ℝ)).comp θ
      ((hasFDerivAt_snd (𝕜 := ℝ)).comp θ ((hasFDerivAt_snd (𝕜 := ℝ)).comp θ hasFDerivAt_snd)))

private lemma hasFDerivAt_projTauN (θ : GrandParam) :
    HasFDerivAt (fun x : GrandParam ↦ x.2.2.2.2.2) projTauN θ :=
  (hasFDerivAt_snd (𝕜 := ℝ)).comp θ
    ((hasFDerivAt_snd (𝕜 := ℝ)).comp θ
      ((hasFDerivAt_snd (𝕜 := ℝ)).comp θ ((hasFDerivAt_snd (𝕜 := ℝ)).comp θ hasFDerivAt_snd)))

private lemma grandPotential_eq_neg_mul_log {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (E0 : X → ℝ → ℝ) (N dN : X → ℝ) (θ : GrandParam) :
    grandPotentialParam ν E0 N dN θ =
      -θ.1 * Real.log (grandPartitionParam ν E0 N dN θ) := by
  rw [grandPotentialParam, helmholtzFreeEnergy_def, logPartition_def, grandPartitionParam]
  by_cases hT : θ.1 = 0
  · simp [hT]
  · field_simp [hT]

/-- Parametric Fréchet derivative of $\exp(-H_{\mathrm{eff}}(\gamma; \theta)/T)$ with respect to
$\theta = (T, \mu, V, \dot{V}, \tau_E, \tau_N)$. -/
noncomputable def expEffectiveHFDeriv {X : Type*} (E0 : X → ℝ → ℝ) (N dN dπV : X → ℝ)
    (θ : GrandParam) (γ : X) : GrandParam →L[ℝ] ℝ :=
  let pi := microscopicPressure E0 γ θ.2.2.1
  let hval := grandCanonicalEffectiveH E0 N dN θ γ
  let dh : GrandParam →L[ℝ] ℝ :=
    (-N γ - dN γ * θ.2.2.2.2.2) • projMu +
    (-pi - θ.2.2.2.2.1 * dπV γ * θ.2.2.2.1) • projV +
    (-pi * θ.2.2.2.2.1) • projDV +
    (-pi * θ.2.2.2.1) • projTauE +
    (-θ.2.1 * dN γ) • projTauN
  Real.exp (-(1 / θ.1) * hval) •
    ((hval / θ.1 ^ 2) • projT - (1 / θ.1) • dh)

private lemma expEffectiveHFDeriv_apply {X : Type*} (E0 : X → ℝ → ℝ) (N dN dπV : X → ℝ)
    (θ : GrandParam) (γ : X) (dT dμ dV ddV dτE dτN : ℝ) :
    expEffectiveHFDeriv E0 N dN dπV θ γ (dT, dμ, dV, ddV, dτE, dτN) =
      Real.exp (-(1 / θ.1) * grandCanonicalEffectiveH E0 N dN θ γ) *
        (grandCanonicalEffectiveH E0 N dN θ γ / θ.1 ^ 2 * dT -
          (1 / θ.1) *
            ((-N γ - dN γ * θ.2.2.2.2.2) * dμ +
              (-microscopicPressure E0 γ θ.2.2.1 - θ.2.2.2.2.1 * dπV γ * θ.2.2.2.1) * dV +
              (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.2.1) * ddV +
              (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1) * dτE +
              (-θ.2.1 * dN γ) * dτN)) := by
  have hp := proj_eval dT dμ dV ddV dτE dτN
  simp only [expEffectiveHFDeriv, smul_apply, sub_apply, add_apply, smul_eq_mul,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]

private lemma ext_grandParam {L₁ L₂ : GrandParam →L[ℝ] ℝ}
    (h : ∀ dT dμ dV ddV dτE dτN : ℝ,
      L₁ (dT, dμ, dV, ddV, dτE, dτN) = L₂ (dT, dμ, dV, ddV, dτE, dτN)) :
    L₁ = L₂ :=
  ContinuousLinearMap.ext fun ⟨dT, dμ, dV, ddV, dτE, dτN⟩ ↦ h dT dμ dV ddV dτE dτN

private lemma hasFDerivAt_grandCanonicalEffectiveH {X : Type*} {E0 : X → ℝ → ℝ}
    {N dN dπV : X → ℝ} {θ : GrandParam} {γ : X}
    (hE0 : HasDerivAt (fun v ↦ E0 γ v) (-microscopicPressure E0 γ θ.2.2.1) θ.2.2.1)
    (hpi : HasDerivAt (fun v ↦ microscopicPressure E0 γ v) (dπV γ) θ.2.2.1) :
    HasFDerivAt (fun x : GrandParam ↦ grandCanonicalEffectiveH E0 N dN x γ)
      ((-N γ - dN γ * θ.2.2.2.2.2) • projMu +
        (-microscopicPressure E0 γ θ.2.2.1 - θ.2.2.2.2.1 * dπV γ * θ.2.2.2.1) • projV +
        (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.2.1) • projDV +
        (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1) • projTauE +
        (-θ.2.1 * dN γ) • projTauN) θ := by
  have hE_comp : HasFDerivAt (fun x : GrandParam ↦ E0 γ x.2.2.1)
      ((-microscopicPressure E0 γ θ.2.2.1) • projV) θ :=
    hE0.comp_hasFDerivAt θ (hasFDerivAt_projV θ)
  have hpi_comp : HasFDerivAt (fun x : GrandParam ↦ microscopicPressure E0 γ x.2.2.1)
      (dπV γ • projV) θ := by
    refine (hpi.hasFDerivAt.comp θ (hasFDerivAt_projV θ)).congr_fderiv ?_
    refine ext_grandParam fun dT dμ dV ddV dτE dτN ↦ ?_
    simp [mul_comm]
  have hdE_comp : HasFDerivAt
      (fun x : GrandParam ↦ -microscopicPressure E0 γ x.2.2.1 * x.2.2.2.1)
      ((-θ.2.2.2.1 * dπV γ) • projV + (-microscopicPressure E0 γ θ.2.2.1) • projDV) θ := by
    refine ((hpi_comp.neg).mul (hasFDerivAt_projDV θ)).congr_fderiv ?_
    refine ext_grandParam fun dT dμ dV ddV dτE dτN ↦ ?_
    have hp := proj_eval dT dμ dV ddV dτE dτN
    simp only [add_apply, smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul, hp.2.2.1, hp.2.2.2.1]
    ring
  have hterm1 := hE_comp.sub ((hasFDerivAt_projMu θ).mul_const (N γ))
  have hterm2 := (hasFDerivAt_projTauE θ).mul hdE_comp
  have hterm3 := ((hasFDerivAt_projMu θ).mul (hasFDerivAt_projTauN θ)).mul_const (dN γ)
  refine ((hterm1.add hterm2).sub hterm3).congr_fderiv ?_
  refine ext_grandParam fun dT dμ dV ddV dτE dτN ↦ ?_
  have hp := proj_eval dT dμ dV ddV dτE dτN
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul,
    hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]
  ring

private lemma hasFDerivAt_exp_effH {X : Type*} {E0 : X → ℝ → ℝ}
    {N dN dπV : X → ℝ} {θ : GrandParam} {γ : X} (hT : θ.1 ≠ 0)
    (hE0 : HasDerivAt (fun v ↦ E0 γ v) (-microscopicPressure E0 γ θ.2.2.1) θ.2.2.1)
    (hpi : HasDerivAt (fun v ↦ microscopicPressure E0 γ v) (dπV γ) θ.2.2.1) :
    HasFDerivAt (fun x : GrandParam ↦
        Real.exp (-(1 / x.1) * grandCanonicalEffectiveH E0 N dN x γ))
      (expEffectiveHFDeriv E0 N dN dπV θ γ) θ := by
  have hH := hasFDerivAt_grandCanonicalEffectiveH (N := N) (dN := dN) hE0 hpi
  have hinvT : HasFDerivAt (fun x : GrandParam ↦ -(1 / x.1))
      ((1 / θ.1 ^ 2) • projT) θ := by
    let invFun : ℝ → ℝ := fun t ↦ -(1 / t)
    have hinv : HasDerivAt invFun (1 / θ.1 ^ 2) θ.1 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ -t⁻¹) (-(-(θ.1 ^ 2)⁻¹)) θ.1 :=
        (hasDerivAt_inv hT).neg
      convert h0 using 1 <;> simp [invFun, one_div]
    exact hinv.comp_hasFDerivAt θ (hasFDerivAt_projT θ)
  have harg : HasFDerivAt
      (fun x : GrandParam ↦ -(1 / x.1) * grandCanonicalEffectiveH E0 N dN x γ)
      ((grandCanonicalEffectiveH E0 N dN θ γ / θ.1 ^ 2) • projT -
        (1 / θ.1) • ((-N γ - dN γ * θ.2.2.2.2.2) • projMu +
          (-microscopicPressure E0 γ θ.2.2.1 - θ.2.2.2.2.1 * dπV γ * θ.2.2.2.1) • projV +
          (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.2.1) • projDV +
          (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1) • projTauE +
          (-θ.2.1 * dN γ) • projTauN)) θ := by
    refine (hinvT.mul hH).congr_fderiv ?_
    refine ext_grandParam fun dT dμ dV ddV dτE dτN ↦ ?_
    have hp := proj_eval dT dμ dV ddV dτE dτN
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]
    ring
  simpa [expEffectiveHFDeriv] using harg.exp

private lemma integral_exp_effectiveH_dir {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (E0 : X → ℝ → ℝ) (N dN dπV : X → ℝ) (θ₀ : GrandParam)
    (dT dμ dV ddV dτE dτN : ℝ)
    (hHeff_int : Integrable (grandCanonicalEffectiveH E0 N dN θ₀)
      (grandCanonicalStateParam ν E0 N dN θ₀))
    (hN_int : Integrable N (grandCanonicalStateParam ν E0 N dN θ₀))
    (hdN_int : Integrable dN (grandCanonicalStateParam ν E0 N dN θ₀))
    (hpi_int : Integrable (fun γ ↦ microscopicPressure E0 γ θ₀.2.2.1)
      (grandCanonicalStateParam ν E0 N dN θ₀))
    (hdpi_int : Integrable dπV (grandCanonicalStateParam ν E0 N dN θ₀)) :
    let μstar := grandCanonicalStateParam ν E0 N dN θ₀
    let meanN := ∫ γ, N γ ∂μstar
    let p := meanPressure μstar (fun γ ↦ microscopicPressure E0 γ θ₀.2.2.1)
    let P := internalPressure μstar (fun γ ↦ microscopicPressure E0 γ θ₀.2.2.1) dπV
      θ₀.2.2.2.2.1 θ₀.2.2.2.1
    let meanDE := ∫ γ, (-microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1) ∂μstar
    let meanDN := ∫ γ, dN γ ∂μstar
    (∫ γ, expEffectiveHFDeriv E0 N dN dπV θ₀ γ (dT, dμ, dV, ddV, dτE, dτN) ∂ν) /
        grandPartitionParam ν E0 N dN θ₀ =
      (∫ γ, grandCanonicalEffectiveH E0 N dN θ₀ γ ∂μstar) / θ₀.1 ^ 2 * dT -
        (1 / θ₀.1) * ((-meanN - meanDN * θ₀.2.2.2.2.2) * dμ - P * dV -
          (p * θ₀.2.2.2.2.1) * ddV + meanDE * dτE - (θ₀.2.1 * meanDN) * dτN) := by
  intro μstar meanN p P meanDE meanDN
  let pi : X → ℝ := fun γ ↦ microscopicPressure E0 γ θ₀.2.2.1
  let H : X → ℝ := grandCanonicalEffectiveH E0 N dN θ₀
  let cH : ℝ := dT / θ₀.1 ^ 2
  let cN : ℝ := (1 / θ₀.1) * dμ
  let cDN : ℝ := (1 / θ₀.1) * (θ₀.2.2.2.2.2 * dμ + θ₀.2.1 * dτN)
  let cPi : ℝ := (1 / θ₀.1) * (dV + θ₀.2.2.2.2.1 * ddV + θ₀.2.2.2.1 * dτE)
  let cDPi : ℝ := (1 / θ₀.1) * (θ₀.2.2.2.2.1 * θ₀.2.2.2.1 * dV)
  let g : X → ℝ := fun γ ↦ cH * H γ + cN * N γ + cDN * dN γ + cPi * pi γ + cDPi * dπV γ
  have hcongr : (fun γ ↦ expEffectiveHFDeriv E0 N dN dπV θ₀ γ (dT, dμ, dV, ddV, dτE, dτN)) =
      fun γ ↦ Real.exp (-(1 / θ₀.1) * H γ) * g γ := by
    ext γ
    rw [expEffectiveHFDeriv_apply]
    dsimp only [g, H, pi, cH, cN, cDN, cPi, cDPi]
    ring
  have hg_mu :
      (∫ γ, Real.exp (-(1 / θ₀.1) * H γ) * g γ ∂ν) / grandPartitionParam ν E0 N dN θ₀ =
        ∫ γ, g γ ∂μstar := by
    change _ = ∫ γ, g γ ∂gibbsMeasure ν (1 / θ₀.1) H
    rw [integral_gibbsMeasure, grandPartitionParam, gibbsPartition_def]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]
    congr 2 with γ
    ring
  have hint_g : ∫ γ, g γ ∂μstar =
      cH * ∫ γ, H γ ∂μstar + cN * ∫ γ, N γ ∂μstar + cDN * ∫ γ, dN γ ∂μstar +
        cPi * ∫ γ, pi γ ∂μstar + cDPi * ∫ γ, dπV γ ∂μstar := by
    have h1 := hHeff_int.const_mul cH
    have h2 := hN_int.const_mul cN
    have h3 := hdN_int.const_mul cDN
    have h4 := hpi_int.const_mul cPi
    have h5 := hdpi_int.const_mul cDPi
    dsimp only [g]
    rw [integral_add _ h5, integral_add _ h4, integral_add _ h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    · exact h1.add h2
    · exact (h1.add h2).add h3
    · exact ((h1.add h2).add h3).add h4
  rw [hcongr, hg_mu, hint_g]
  have hmeanDE : meanDE = -θ₀.2.2.2.1 * ∫ γ, pi γ ∂μstar := by
    dsimp only [meanDE, pi]
    have hfun : (fun γ ↦ -microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1) =
        fun γ ↦ (-θ₀.2.2.2.1) * microscopicPressure E0 γ θ₀.2.2.1 := by
      ext γ; ring
    rw [hfun, integral_const_mul]
  dsimp only [cH, cN, cDN, cPi, cDPi, meanN, p, P, meanDN, H, pi]
  rw [internalPressure_def, meanPressure_def, hmeanDE]
  ring

/-- **Non-equilibrium grand potential differential** (Eq. (8)): differentiating the
normalization condition $\int \exp(-H_{\mathrm{eff}}/T)\,\mathrm{d}\nu = Z(\theta)$ under the
integral sign with respect to $\theta = (T, \mu, V, \dot{V}, \tau_E, \tau_N)$ at $\theta_0$ with
$T > 0$ yields
$\mathrm{d}\Omega = -S\,\mathrm{d}T - \langle N \rangle\,\mathrm{d}\mu - P\,\mathrm{d}V
- p\tau_E\,\mathrm{d}\dot{V} - \langle \dot{N} \rangle\,\mathrm{d}(\mu\tau_N) +
\langle \dot{E} \rangle\,\mathrm{d}\tau_E$, where phase-space averages are with respect to
$\mu^* = \mathrm{grandCanonicalStateParam}\;\nu\;E_0\;N\;\dot{N}\;\theta_0$,
$p = \langle \pi \rangle_{\mu^*}$, and
$P = \langle \pi \rangle_{\mu^*} + \tau_E \langle \partial\pi/\partial V \rangle_{\mu^*} \dot{V}$.
-/
theorem hasFDerivAt_nonEqGrandPotential_of_dominated {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [NeZero ν] {E0 : X → ℝ → ℝ} {N dN dπV : X → ℝ}
    {θ₀ : GrandParam} {s : Set GrandParam} {bound : X → ℝ}
    (hT : 0 < θ₀.1)
    (hs : s ∈ 𝓝 θ₀)
    (hTpos_s : ∀ θ ∈ s, θ.1 ≠ 0)
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun γ ↦
      Real.exp (-(1 / θ.1) * grandCanonicalEffectiveH E0 N dN θ γ)) ν)
    (hZ : Integrable (fun γ ↦
      Real.exp (-(1 / θ₀.1) * grandCanonicalEffectiveH E0 N dN θ₀ γ)) ν)
    (hF'_meas : AEStronglyMeasurable (fun γ ↦ expEffectiveHFDeriv E0 N dN dπV θ₀ γ) ν)
    (h_bound : ∀ᵐ γ ∂ν, ∀ θ ∈ s, ‖expEffectiveHFDeriv E0 N dN dπV θ γ‖ ≤ bound γ)
    (hbound_int : Integrable bound ν)
    (hE0_diff : ∀ᵐ γ ∂ν, ∀ θ ∈ s,
      HasDerivAt (fun v ↦ E0 γ v) (-microscopicPressure E0 γ θ.2.2.1) θ.2.2.1)
    (hpi_diff : ∀ᵐ γ ∂ν, ∀ θ ∈ s,
      HasDerivAt (fun v ↦ microscopicPressure E0 γ v) (dπV γ) θ.2.2.1)
    (hHeff_int : Integrable (grandCanonicalEffectiveH E0 N dN θ₀)
      (grandCanonicalStateParam ν E0 N dN θ₀))
    (hN_int : Integrable N (grandCanonicalStateParam ν E0 N dN θ₀))
    (hdN_int : Integrable dN (grandCanonicalStateParam ν E0 N dN θ₀))
    (hpi_int : Integrable (fun γ ↦ microscopicPressure E0 γ θ₀.2.2.1)
      (grandCanonicalStateParam ν E0 N dN θ₀))
    (hdpi_int : Integrable dπV (grandCanonicalStateParam ν E0 N dN θ₀)) :
    let μstar := grandCanonicalStateParam ν E0 N dN θ₀
    let S := nonEqShannonEntropy ν μstar
    let meanN := ∫ γ, N γ ∂μstar
    let p := meanPressure μstar (fun γ ↦ microscopicPressure E0 γ θ₀.2.2.1)
    let P := internalPressure μstar (fun γ ↦ microscopicPressure E0 γ θ₀.2.2.1) dπV
      θ₀.2.2.2.2.1 θ₀.2.2.2.1
    let meanDE := ∫ γ, (-microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1) ∂μstar
    let meanDN := ∫ γ, dN γ ∂μstar
    HasFDerivAt (grandPotentialParam ν E0 N dN)
      (grandPotentialDifferential S meanN P p meanDE meanDN θ₀.2.1 θ₀.2.2.2.2.1 θ₀.2.2.2.2.2)
      θ₀ := by
  intro μstar S meanN p P meanDE meanDN
  have hZ_diff : ∀ᵐ γ ∂ν, ∀ θ ∈ s,
      HasFDerivAt (fun x : GrandParam ↦
        Real.exp (-(1 / x.1) * grandCanonicalEffectiveH E0 N dN x γ))
        (expEffectiveHFDeriv E0 N dN dπV θ γ) θ :=
    (hE0_diff.and hpi_diff).mono fun γ ⟨h1, h2⟩ θ hθ ↦
      hasFDerivAt_exp_effH (hTpos_s θ hθ) (h1 θ hθ) (h2 θ hθ)
  have hPart_fderiv :
      HasFDerivAt (grandPartitionParam ν E0 N dN)
        (∫ γ, expEffectiveHFDeriv E0 N dN dπV θ₀ γ ∂ν) θ₀ := by
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν)
      (F := fun x γ ↦ Real.exp (-(1 / x.1) * grandCanonicalEffectiveH E0 N dN x γ))
      (F' := fun x γ ↦ expEffectiveHFDeriv E0 N dN dπV x γ)
      hs hF_meas hZ hF'_meas h_bound hbound_int hZ_diff
    have hEq_part : (fun x : GrandParam ↦
        ∫ γ, Real.exp (-(1 / x.1) * grandCanonicalEffectiveH E0 N dN x γ) ∂ν) =
        grandPartitionParam ν E0 N dN := by
      ext x
      rw [grandPartitionParam, gibbsPartition_def]
      congr 1 with γ
      rw [neg_mul]
    rwa [hEq_part] at h
  have hZ' : Integrable (fun γ ↦
      Real.exp (-((1 / θ₀.1) * grandCanonicalEffectiveH E0 N dN θ₀ γ))) ν := by
    simpa only [← neg_mul] using hZ
  have hZ_pos : 0 < grandPartitionParam ν E0 N dN θ₀ := by
    change 0 < gibbsPartition ν (1 / θ₀.1) (grandCanonicalEffectiveH E0 N dN θ₀)
    exact gibbsPartition_pos hZ'
  have hLog_fderiv :
      HasFDerivAt (fun θ ↦ Real.log (grandPartitionParam ν E0 N dN θ))
        ((grandPartitionParam ν E0 N dN θ₀)⁻¹ •
          (∫ γ, expEffectiveHFDeriv E0 N dN dπV θ₀ γ ∂ν)) θ₀ :=
    (Real.hasDerivAt_log hZ_pos.ne').comp_hasFDerivAt θ₀ hPart_fderiv
  have hOmega_fderiv :
      HasFDerivAt (grandPotentialParam ν E0 N dN)
        ((-Real.log (grandPartitionParam ν E0 N dN θ₀)) • projT +
          (-θ₀.1) • ((grandPartitionParam ν E0 N dN θ₀)⁻¹ •
            (∫ γ, expEffectiveHFDeriv E0 N dN dπV θ₀ γ ∂ν))) θ₀ := by
    have hmul : HasFDerivAt (fun θ : GrandParam ↦
        -θ.1 * Real.log (grandPartitionParam ν E0 N dN θ))
        ((-Real.log (grandPartitionParam ν E0 N dN θ₀)) • projT +
          (-θ₀.1) • ((grandPartitionParam ν E0 N dN θ₀)⁻¹ •
            (∫ γ, expEffectiveHFDeriv E0 N dN dπV θ₀ γ ∂ν))) θ₀ := by
      refine ((hasFDerivAt_projT θ₀).neg.mul hLog_fderiv).congr_fderiv ?_
      refine ext_grandParam fun dT dμ dV ddV dτE dτN ↦ ?_
      have hp := proj_eval dT dμ dV ddV dτE dτN
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, hp.1]
      change (-θ₀.1) * ((grandPartitionParam ν E0 N dN θ₀)⁻¹ *
          (∫ γ, expEffectiveHFDeriv E0 N dN dπV θ₀ γ ∂ν) (dT, dμ, dV, ddV, dτE, dτN)) +
          Real.log (grandPartitionParam ν E0 N dN θ₀) * (-dT) = _
      ring
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)
    exact grandPotential_eq_neg_mul_log ν E0 N dN θ
  have hint_F' : Integrable (fun γ ↦ expEffectiveHFDeriv E0 N dN dπV θ₀ γ) ν :=
    hbound_int.mono' hF'_meas (h_bound.mono fun γ hγ ↦ hγ θ₀ (mem_of_mem_nhds hs))
  have hE0_int : Integrable (fun γ ↦ E0 γ θ₀.2.2.1) μstar := by
    have h_eq : (fun γ ↦ E0 γ θ₀.2.2.1) = fun γ ↦
        grandCanonicalEffectiveH E0 N dN θ₀ γ + θ₀.2.1 * N γ -
          θ₀.2.2.2.2.1 * (-microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1) +
          θ₀.2.1 * θ₀.2.2.2.2.2 * dN γ := by
      ext γ
      rw [grandCanonicalEffectiveH_def]
      ring
    rw [h_eq]
    exact ((hHeff_int.add (hN_int.const_mul _)).sub
      ((hpi_int.neg.mul_const _).const_mul _)).add (hdN_int.const_mul _)
  have h_heff_eq : (fun γ ↦ grandCanonicalEffectiveH E0 N dN θ₀ γ) =
      nonEqEffectiveHamiltonian (fun γ ↦ E0 γ θ₀.2.2.1) N
        (fun γ ↦ -microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1) dN
        θ₀.2.1 θ₀.2.2.2.2.1 θ₀.2.2.2.2.2 := by
    ext γ
    simp [grandCanonicalEffectiveH_def, nonEqEffectiveHamiltonian_def]
  have hZ_nonEq : Integrable (fun γ ↦
      Real.exp (-((1 / θ₀.1) * nonEqEffectiveHamiltonian (fun γ ↦ E0 γ θ₀.2.2.1) N
        (fun γ ↦ -microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1) dN
        θ₀.2.1 θ₀.2.2.2.2.1 θ₀.2.2.2.2.2 γ))) ν := by
    convert hZ using 2 with γ
    rw [← h_heff_eq, neg_mul]
  have h_thermo := nonEqGrandPotential_eq_thermo (ν := ν) hT
    (E := fun γ ↦ E0 γ θ₀.2.2.1) (N := N)
    (dE := fun γ ↦ -microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1) (dN := dN)
    (μ := θ₀.2.1) (τE := θ₀.2.2.2.2.1) (τN := θ₀.2.2.2.2.2)
    hZ_nonEq hE0_int hN_int (hpi_int.neg.mul_const _) hdN_int
  have h_meanHeff : ∫ γ, grandCanonicalEffectiveH E0 N dN θ₀ γ ∂μstar =
      grandPotentialParam ν E0 N dN θ₀ + θ₀.1 * S := by
    have h1 : ∫ γ, grandCanonicalEffectiveH E0 N dN θ₀ γ ∂μstar =
        ∫ γ, E0 γ θ₀.2.2.1 ∂μstar - θ₀.2.1 * meanN + θ₀.2.2.2.2.1 * meanDE -
          θ₀.2.1 * θ₀.2.2.2.2.2 * meanDN := by
      simp_rw [grandCanonicalEffectiveH_def]
      rw [integral_sub, integral_add, integral_sub,
        integral_const_mul, integral_const_mul, integral_const_mul]
      · exact hE0_int
      · exact hN_int.const_mul _
      · exact hE0_int.sub (hN_int.const_mul _)
      · exact (hpi_int.neg.mul_const _).const_mul _
      · exact ((hE0_int.sub (hN_int.const_mul _)).add
          ((hpi_int.neg.mul_const _).const_mul _))
      · exact hdN_int.const_mul _
    have hOm : grandPotentialParam ν E0 N dN θ₀ =
        nonEqGrandPotential ν θ₀.1 θ₀.2.1 θ₀.2.2.2.2.1 θ₀.2.2.2.2.2
          (fun γ ↦ E0 γ θ₀.2.2.1) N
          (fun γ ↦ -microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1) dN := by
      rw [grandPotentialParam, nonEqGrandPotential_def]
      exact congrArg (helmholtzFreeEnergy ν (1 / θ₀.1)) h_heff_eq
    have hμ_eq : μstar =
        nonEqGrandCanonicalMeasure ν θ₀.1 θ₀.2.1 θ₀.2.2.2.2.1 θ₀.2.2.2.2.2
          (fun γ ↦ E0 γ θ₀.2.2.1) N
          (fun γ ↦ -microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1) dN := by
      change gibbsMeasure ν (1 / θ₀.1) (grandCanonicalEffectiveH E0 N dN θ₀) =
        gibbsMeasure ν (1 / θ₀.1) _
      exact congrArg (gibbsMeasure ν (1 / θ₀.1)) h_heff_eq
    dsimp only at h_thermo
    have h_thermo' : grandPotentialParam ν E0 N dN θ₀ =
        -θ₀.1 * S + ∫ γ, E0 γ θ₀.2.2.1 ∂μstar - θ₀.2.1 * meanN +
          θ₀.2.2.2.2.1 * meanDE - θ₀.2.1 * θ₀.2.2.2.2.2 * meanDN := by
      rw [hOm]
      change nonEqGrandPotential ν θ₀.1 θ₀.2.1 θ₀.2.2.2.2.1 θ₀.2.2.2.2.2
          (fun γ ↦ E0 γ θ₀.2.2.1) N
          (fun γ ↦ -microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1) dN = _ at h_thermo
      rw [hμ_eq]
      exact h_thermo
    linarith
  have h_logZ : Real.log (grandPartitionParam ν E0 N dN θ₀) =
      -(1 / θ₀.1) * grandPotentialParam ν E0 N dN θ₀ := by
    rw [grandPotentialParam, helmholtzFreeEnergy_def, logPartition_def, grandPartitionParam]
    have hTne : θ₀.1 ≠ 0 := hT.ne'
    field_simp
  refine hOmega_fderiv.congr_fderiv ?_
  refine ext_grandParam fun dT dμ dV ddV dτE dτN ↦ ?_
  have hp := proj_eval dT dμ dV ddV dτE dτN
  rw [add_apply, smul_apply, smul_apply, smul_apply,
    ContinuousLinearMap.integral_apply hint_F', smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hp.1, grandPotentialDifferential_apply]
  have heval := integral_exp_effectiveH_dir ν E0 N dN dπV θ₀ dT dμ dV ddV dτE dτN
    hHeff_int hN_int hdN_int hpi_int hdpi_int
  have hdiv : (grandPartitionParam ν E0 N dN θ₀)⁻¹ *
      (∫ γ, expEffectiveHFDeriv E0 N dN dπV θ₀ γ (dT, dμ, dV, ddV, dτE, dτN) ∂ν) =
      (∫ γ, expEffectiveHFDeriv E0 N dN dπV θ₀ γ (dT, dμ, dV, ddV, dτE, dτN) ∂ν) /
        grandPartitionParam ν E0 N dN θ₀ := by
    ring
  rw [hdiv, heval, h_meanHeff, h_logZ]
  have hTne : θ₀.1 ≠ 0 := hT.ne'
  dsimp only [meanN, p, P, meanDE, meanDN]
  change -(-(1 / θ₀.1) * grandPotentialParam ν E0 N dN θ₀) * dT +
      (-θ₀.1) *
        ((grandPotentialParam ν E0 N dN θ₀ + θ₀.1 * S) / θ₀.1 ^ 2 * dT -
          1 / θ₀.1 *
            ((-(∫ γ, N γ ∂μstar) - (∫ γ, dN γ ∂μstar) * θ₀.2.2.2.2.2) * dμ -
              P * dV - p * θ₀.2.2.2.2.1 * ddV +
              (∫ γ, -microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1 ∂μstar) * dτE -
              θ₀.2.1 * (∫ γ, dN γ ∂μstar) * dτN)) =
    -S * dT - (∫ γ, N γ ∂μstar) * dμ - P * dV - p * θ₀.2.2.2.2.1 * ddV -
      (∫ γ, dN γ ∂μstar) * (θ₀.2.1 * dτN + θ₀.2.2.2.2.2 * dμ) +
      (∫ γ, -microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1 ∂μstar) * dτE
  field_simp
  have hcomm_int : (∫ γ, -(microscopicPressure E0 γ θ₀.2.2.1 * θ₀.2.2.2.1) ∂μstar) =
      ∫ γ, -(θ₀.2.2.2.1 * microscopicPressure E0 γ θ₀.2.2.1) ∂μstar := by
    congr 1 with γ
    ring
  rw [hcomm_int]
  ring

end PressuresAndDifferential

/-! ### Non-Equilibrium Gibbs Relation (Eq. (10)) -/

section GibbsRelation

/-- **Non-equilibrium Gibbs relation** (Eq. (10)) in Fréchet-differential form:
subtracting $\mathrm{d}\Omega$ (Eq. (8)) from the differential of
$\Omega = -TS + \langle E \rangle - \mu\langle N \rangle + \tau_E \langle \dot{E} \rangle -
\mu\tau_N \langle \dot{N} \rangle$ (Eq. (7)) on a neighborhood of $x$ proves
$T\,\mathrm{d}S = \mathrm{d}\langle E \rangle + P\,\mathrm{d}V - \mu\,\mathrm{d}\langle N \rangle
+ \tau_E\,\mathrm{d}\langle \dot{E} \rangle + p\tau_E\,\mathrm{d}\dot{V} -
\mu\tau_N\,\mathrm{d}\langle \dot{N} \rangle$. -/
theorem hasFDerivAt_nonEqEntropy_mul_temp {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {T S μ τE τN meanE meanN meanDE meanDN Ω : Θ → ℝ}
    {dT dS dμ dτE dτN dMeanE dMeanN dMeanDE dMeanDN dV_lin ddV_lin dΩ : Θ →L[ℝ] ℝ}
    {x : Θ} {P p : ℝ}
    (hΩ_id : ∀ᶠ y in 𝓝 x, Ω y = -T y * S y + meanE y - μ y * meanN y +
      τE y * meanDE y - μ y * τN y * meanDN y)
    (hT : HasFDerivAt T dT x) (hS : HasFDerivAt S dS x)
    (hμ : HasFDerivAt μ dμ x) (hτE : HasFDerivAt τE dτE x) (hτN : HasFDerivAt τN dτN x)
    (hMeanE : HasFDerivAt meanE dMeanE x) (hMeanN : HasFDerivAt meanN dMeanN x)
    (hMeanDE : HasFDerivAt meanDE dMeanDE x) (hMeanDN : HasFDerivAt meanDN dMeanDN x)
    (hΩ : HasFDerivAt Ω dΩ x)
    (hΩ_eq : dΩ = (-S x) • dT + (-meanN x - meanDN x * τN x) • dμ + (-P) • dV_lin +
      (-p * τE x) • ddV_lin + meanDE x • dτE + (-μ x * meanDN x) • dτN) :
    T x • dS = dMeanE + P • dV_lin - μ x • dMeanN + τE x • dMeanDE +
      (p * τE x) • ddV_lin - (μ x * τN x) • dMeanDN := by
  have h1 := ((hT.neg.mul hS).add hMeanE).sub (hμ.mul hMeanN)
  have h2 := h1.add (hτE.mul hMeanDE)
  have h3 := h2.sub ((hμ.mul hτN).mul hMeanDN)
  have h3' : HasFDerivAt Ω
      ((-T) x • dS + S x • (-dT) + dMeanE - (μ x • dMeanN + meanN x • dμ) +
        (τE x • dMeanDE + meanDE x • dτE) -
        ((μ * τN) x • dMeanDN + meanDN x • (μ x • dτN + τN x • dμ))) x :=
    h3.congr_of_eventuallyEq hΩ_id
  have heq := hΩ.unique h3'
  rw [hΩ_eq] at heq
  ext v
  have hv := DFunLike.congr_fun heq v
  simp only [add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul,
    Pi.neg_apply, Pi.mul_apply] at hv ⊢
  linarith

private lemma grandPotentialParam_eq_thermo_pointwise {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [NeZero ν] {E0 : X → ℝ → ℝ} {N dN : X → ℝ} {θ : GrandParam}
    (hT : 0 < θ.1)
    (hZ : Integrable (fun γ ↦
      Real.exp (-(1 / θ.1) * grandCanonicalEffectiveH E0 N dN θ γ)) ν)
    (hE0 : Integrable (fun γ ↦ E0 γ θ.2.2.1) (grandCanonicalStateParam ν E0 N dN θ))
    (hN : Integrable N (grandCanonicalStateParam ν E0 N dN θ))
    (hdN : Integrable dN (grandCanonicalStateParam ν E0 N dN θ))
    (hpi : Integrable (fun γ ↦ microscopicPressure E0 γ θ.2.2.1)
      (grandCanonicalStateParam ν E0 N dN θ)) :
    grandPotentialParam ν E0 N dN θ =
      -θ.1 * nonEqShannonEntropy ν (grandCanonicalStateParam ν E0 N dN θ) +
        (∫ γ, E0 γ θ.2.2.1 ∂grandCanonicalStateParam ν E0 N dN θ) -
        θ.2.1 * (∫ γ, N γ ∂grandCanonicalStateParam ν E0 N dN θ) +
        θ.2.2.2.2.1 * (∫ γ, (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1)
          ∂grandCanonicalStateParam ν E0 N dN θ) -
        θ.2.1 * θ.2.2.2.2.2 * (∫ γ, dN γ ∂grandCanonicalStateParam ν E0 N dN θ) := by
  have h_heff_eq : (fun γ ↦ grandCanonicalEffectiveH E0 N dN θ γ) =
      nonEqEffectiveHamiltonian (fun γ ↦ E0 γ θ.2.2.1) N
        (fun γ ↦ -microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1) dN
        θ.2.1 θ.2.2.2.2.1 θ.2.2.2.2.2 := by
    ext γ
    simp [grandCanonicalEffectiveH_def, nonEqEffectiveHamiltonian_def]
  have hZθ : Integrable (fun γ ↦
      Real.exp (-((1 / θ.1) * nonEqEffectiveHamiltonian (fun γ ↦ E0 γ θ.2.2.1) N
        (fun γ ↦ -microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1) dN
        θ.2.1 θ.2.2.2.2.1 θ.2.2.2.2.2 γ))) ν := by
    convert hZ using 2 with γ
    rw [← h_heff_eq, neg_mul]
  have hμθ : grandCanonicalStateParam ν E0 N dN θ =
      nonEqGrandCanonicalMeasure ν θ.1 θ.2.1 θ.2.2.2.2.1 θ.2.2.2.2.2
        (fun γ ↦ E0 γ θ.2.2.1) N
        (fun γ ↦ -microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1) dN := by
    change gibbsMeasure ν (1 / θ.1) (grandCanonicalEffectiveH E0 N dN θ) =
      gibbsMeasure ν (1 / θ.1) _
    exact congrArg (gibbsMeasure ν (1 / θ.1)) h_heff_eq
  have hOmθ : grandPotentialParam ν E0 N dN θ =
      nonEqGrandPotential ν θ.1 θ.2.1 θ.2.2.2.2.1 θ.2.2.2.2.2
        (fun γ ↦ E0 γ θ.2.2.1) N
        (fun γ ↦ -microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1) dN := by
    rw [grandPotentialParam, nonEqGrandPotential_def]
    exact congrArg (helmholtzFreeEnergy ν (1 / θ.1)) h_heff_eq
  have hth := nonEqGrandPotential_eq_thermo (ν := ν) hT
    (E := fun γ ↦ E0 γ θ.2.2.1) (N := N)
    (dE := fun γ ↦ -microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1) (dN := dN)
    (μ := θ.2.1) (τE := θ.2.2.2.2.1) (τN := θ.2.2.2.2.2)
    hZθ (hμθ ▸ hE0) (hμθ ▸ hN) (hμθ ▸ hpi.neg.mul_const _) (hμθ ▸ hdN)
  dsimp only at hth
  rw [← hOmθ, ← hμθ] at hth
  exact hth

/-- **Grand-canonical non-equilibrium Gibbs relation** (Eq. (10)): derives the Fréchet
differential identity for $T\,\mathrm{d}S$ directly on the non-equilibrium grand canonical family
$\theta \mapsto \mathrm{grandCanonicalStateParam}\;\nu\;E_0\;N\;\dot{N}\;\theta$ from
`nonEqGrandPotential_eq_thermo` (Eq. (7)) and
`hasFDerivAt_nonEqGrandPotential_of_dominated` (Eq. (8)). -/
theorem hasFDerivAt_nonEqEntropy_mul_temp_grandCanonical {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [NeZero ν] {E0 : X → ℝ → ℝ} {N dN dπV : X → ℝ}
    {θ₀ : GrandParam} {s : Set GrandParam} {bound : X → ℝ}
    {dS dMeanE dMeanN dMeanDE dMeanDN : GrandParam →L[ℝ] ℝ}
    (hT : 0 < θ₀.1)
    (hs : s ∈ 𝓝 θ₀)
    (hTpos_s : ∀ θ ∈ s, 0 < θ.1)
    (hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun γ ↦
      Real.exp (-(1 / θ.1) * grandCanonicalEffectiveH E0 N dN θ γ)) ν)
    (hZ_s : ∀ θ ∈ s, Integrable (fun γ ↦
      Real.exp (-(1 / θ.1) * grandCanonicalEffectiveH E0 N dN θ γ)) ν)
    (hF'_meas : AEStronglyMeasurable (fun γ ↦ expEffectiveHFDeriv E0 N dN dπV θ₀ γ) ν)
    (h_bound : ∀ᵐ γ ∂ν, ∀ θ ∈ s, ‖expEffectiveHFDeriv E0 N dN dπV θ γ‖ ≤ bound γ)
    (hbound_int : Integrable bound ν)
    (hE0_diff : ∀ᵐ γ ∂ν, ∀ θ ∈ s,
      HasDerivAt (fun v ↦ E0 γ v) (-microscopicPressure E0 γ θ.2.2.1) θ.2.2.1)
    (hpi_diff : ∀ᵐ γ ∂ν, ∀ θ ∈ s,
      HasDerivAt (fun v ↦ microscopicPressure E0 γ v) (dπV γ) θ.2.2.1)
    (hHeff_int : Integrable (grandCanonicalEffectiveH E0 N dN θ₀)
      (grandCanonicalStateParam ν E0 N dN θ₀))
    (hE0_s : ∀ θ ∈ s, Integrable (fun γ ↦ E0 γ θ.2.2.1)
      (grandCanonicalStateParam ν E0 N dN θ))
    (hN_s : ∀ θ ∈ s, Integrable N (grandCanonicalStateParam ν E0 N dN θ))
    (hdN_s : ∀ θ ∈ s, Integrable dN (grandCanonicalStateParam ν E0 N dN θ))
    (hpi_s : ∀ θ ∈ s, Integrable (fun γ ↦ microscopicPressure E0 γ θ.2.2.1)
      (grandCanonicalStateParam ν E0 N dN θ))
    (hdpi_int : Integrable dπV (grandCanonicalStateParam ν E0 N dN θ₀))
    (hS_diff : HasFDerivAt
      (fun θ ↦ nonEqShannonEntropy ν (grandCanonicalStateParam ν E0 N dN θ)) dS θ₀)
    (hMeanE_diff : HasFDerivAt
      (fun θ ↦ ∫ γ, E0 γ θ.2.2.1 ∂grandCanonicalStateParam ν E0 N dN θ) dMeanE θ₀)
    (hMeanN_diff : HasFDerivAt
      (fun θ ↦ ∫ γ, N γ ∂grandCanonicalStateParam ν E0 N dN θ) dMeanN θ₀)
    (hMeanDE_diff : HasFDerivAt
      (fun θ ↦ ∫ γ, (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1)
        ∂grandCanonicalStateParam ν E0 N dN θ) dMeanDE θ₀)
    (hMeanDN_diff : HasFDerivAt
      (fun θ ↦ ∫ γ, dN γ ∂grandCanonicalStateParam ν E0 N dN θ) dMeanDN θ₀) :
    let μstar := grandCanonicalStateParam ν E0 N dN θ₀
    let p := meanPressure μstar (fun γ ↦ microscopicPressure E0 γ θ₀.2.2.1)
    let P := internalPressure μstar (fun γ ↦ microscopicPressure E0 γ θ₀.2.2.1) dπV
      θ₀.2.2.2.2.1 θ₀.2.2.2.1
    θ₀.1 • dS = dMeanE + P • projV - θ₀.2.1 • dMeanN + θ₀.2.2.2.2.1 • dMeanDE +
      (p * θ₀.2.2.2.2.1) • projDV - (θ₀.2.1 * θ₀.2.2.2.2.2) • dMeanDN := by
  intro μstar p P
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have hΩ_fderiv := hasFDerivAt_nonEqGrandPotential_of_dominated hT hs
    (fun θ hθ ↦ (hTpos_s θ hθ).ne') hF_meas (hZ_s θ₀ hθ₀) hF'_meas h_bound hbound_int
    hE0_diff hpi_diff hHeff_int (hN_s θ₀ hθ₀) (hdN_s θ₀ hθ₀) (hpi_s θ₀ hθ₀) hdpi_int
  have hΩ_id : ∀ᶠ θ in 𝓝 θ₀, grandPotentialParam ν E0 N dN θ =
      -θ.1 * nonEqShannonEntropy ν (grandCanonicalStateParam ν E0 N dN θ) +
        (∫ γ, E0 γ θ.2.2.1 ∂grandCanonicalStateParam ν E0 N dN θ) -
        θ.2.1 * (∫ γ, N γ ∂grandCanonicalStateParam ν E0 N dN θ) +
        θ.2.2.2.2.1 * (∫ γ, (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1)
          ∂grandCanonicalStateParam ν E0 N dN θ) -
        θ.2.1 * θ.2.2.2.2.2 * (∫ γ, dN γ ∂grandCanonicalStateParam ν E0 N dN θ) := by
    filter_upwards [hs] with θ hθ
    exact grandPotentialParam_eq_thermo_pointwise (hTpos_s θ hθ) (hZ_s θ hθ)
      (hE0_s θ hθ) (hN_s θ hθ) (hdN_s θ hθ) (hpi_s θ hθ)
  exact hasFDerivAt_nonEqEntropy_mul_temp
    (Ω := grandPotentialParam ν E0 N dN)
    (T := fun θ : GrandParam ↦ θ.1)
    (S := fun θ ↦ nonEqShannonEntropy ν (grandCanonicalStateParam ν E0 N dN θ))
    (μ := fun θ : GrandParam ↦ θ.2.1)
    (τE := fun θ : GrandParam ↦ θ.2.2.2.2.1)
    (τN := fun θ : GrandParam ↦ θ.2.2.2.2.2)
    (meanE := fun θ ↦ ∫ γ, E0 γ θ.2.2.1 ∂grandCanonicalStateParam ν E0 N dN θ)
    (meanN := fun θ ↦ ∫ γ, N γ ∂grandCanonicalStateParam ν E0 N dN θ)
    (meanDE := fun θ ↦ ∫ γ, (-microscopicPressure E0 γ θ.2.2.1 * θ.2.2.2.1)
      ∂grandCanonicalStateParam ν E0 N dN θ)
    (meanDN := fun θ ↦ ∫ γ, dN γ ∂grandCanonicalStateParam ν E0 N dN θ)
    hΩ_id (hasFDerivAt_projT θ₀) hS_diff (hasFDerivAt_projMu θ₀)
    (hasFDerivAt_projTauE θ₀) (hasFDerivAt_projTauN θ₀)
    hMeanE_diff hMeanN_diff hMeanDE_diff hMeanDN_diff hΩ_fderiv rfl

/-- Increment form of the **non-equilibrium Gibbs relation** (Eq. (10)): subtracting
Eq. (8) from the total differential of Eq. (7) gives
$T\,\mathrm{d}S = \mathrm{d}\langle E \rangle + P\,\mathrm{d}V - \mu\,\mathrm{d}\langle N \rangle
+ \tau_E\,\mathrm{d}\langle \dot{E} \rangle + p\tau_E\,\mathrm{d}\dot{V} -
\mu\tau_N\,\mathrm{d}\langle \dot{N} \rangle$. -/
theorem nonEq_gibbs_relation
    {T S μ τE τN meanN meanDE meanDN P p dT dS dμ dτE dτN dMeanE dMeanN dMeanDE dMeanDN
      dV ddV dΩ : ℝ}
    (hΩ_diff : dΩ = -(T * dS + S * dT) + dMeanE - (μ * dMeanN + meanN * dμ) +
      (τE * dMeanDE + meanDE * dτE) - (μ * τN * dMeanDN + meanDN * (μ * dτN + τN * dμ)))
    (hΩ_10 : dΩ = -S * dT - meanN * dμ - P * dV - p * τE * ddV -
      meanDN * (μ * dτN + τN * dμ) + meanDE * dτE) :
    T * dS = dMeanE + P * dV - μ * dMeanN + τE * dMeanDE + p * τE * ddV -
      μ * τN * dMeanDN := by
  linarith

end GibbsRelation

end Papers.arxiv_2502_11530

end
