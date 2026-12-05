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

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Foundations of Transient Non-Equilibrium Statistical Distributions

This module formalizes the foundational definitions and identities of Glavatskiy's transient
non-equilibrium statistical mechanics (`arXiv:2502.11530v1`), including the Liouville shift
identity for equilibrium distributions, the four-regime process hierarchy, the mechanical energy
rate differential, the non-equilibrium grand canonical distribution, the non-equilibrium Shannon
entropy, and the non-equilibrium grand potential identity.

## Main declarations

- `Papers.«arxiv-2502.11530».liouville_shift_identity`: invariance of the equilibrium log-density
  under the shift operator $1 + \tau\,\mathrm{d}/\mathrm{d}t$ along a stationary trajectory.
- `Papers.«arxiv-2502.11530».EquilibriumRegime`, `Papers.«arxiv-2502.11530».classifyProcess`,
  `Papers.«arxiv-2502.11530».transientLogDensity`: the four-stage hierarchy of equilibrium and
  non-equilibrium descriptions and the postulated transient log-density ansatz.
- `Papers.«arxiv-2502.11530».microscopicPressure`,
  `Papers.«arxiv-2502.11530».energyRateFromPressure`,
  `Papers.«arxiv-2502.11530».hasFDerivAt_energyRateFromPressure`: total differential of the
  microscopic energy rate $\dot{E}(\Gamma, \lambda, \dot{\lambda}) = -\pi(\Gamma, \lambda)
  \dot{\lambda}$.
- `Papers.«arxiv-2502.11530».nonEqEffectiveHamiltonian`,
  `Papers.«arxiv-2502.11530».nonEqGrandPotential`,
  `Papers.«arxiv-2502.11530».nonEqGrandCanonicalMeasure`,
  `Papers.«arxiv-2502.11530».nonEqLogDensity`,
  `Papers.«arxiv-2502.11530».nonEqLogDensity_ae_eq_log_rnDeriv`: grand canonical transient
  non-equilibrium distribution built on `MeasureTheory.gibbsMeasure`.
- `Papers.«arxiv-2502.11530».nonEqShannonEntropy`,
  `Papers.«arxiv-2502.11530».nonEqShannonEntropy_eq_neg_integral_log`,
  `Papers.«arxiv-2502.11530».nonEqGrandPotential_eq_thermo`: non-equilibrium entropy via
  `TauCeti.boltzmannEntropy` and the grand potential identity
  $\Omega = -TS + \langle E \rangle - \mu \langle N \rangle + \tau_E \langle \dot{E} \rangle
  - \mu \tau_N \langle \dot{N} \rangle$.
- `Papers.«arxiv-2502.11530».exists_nonEqGrandCanonical_twoState`: joint non-vacuity witness on
  a two-state phase space.

## Source correspondence

- Eq. (1) (`submit-arxiv.tex:89`): `liouville_shift_identity`,
  `liouville_shift_identity_of_integrals`.
- Postulate Eq. (2) (`submit-arxiv.tex:99`) and Fig. 1 (`submit-arxiv.tex:106`):
  `EquilibriumRegime`, `classifyProcess`, `transientLogDensity`,
  `transientLogDensity_zero_shift`, `transientLogDensity_stationary`.
- Eq. (3) (`submit-arxiv.tex:130`): `microscopicPressure`,
  `energyRateFromPressure`, `hasFDerivAt_energyRateFromPressure`.
- Eqs. (4)–(5) (`submit-arxiv.tex:137-145`): `nonEqEffectiveHamiltonian`,
  `nonEqGrandPotential`, `nonEqGrandCanonicalMeasure`, `nonEqLogDensity`,
  `transientLogDensity_grandCanonical_eq`, `nonEqLogDensity_ae_eq_log_rnDeriv`,
  `nonEqLogDensity_quasiEq`.
- Eqs. (6)–(7) (`submit-arxiv.tex:151-160`): `nonEqShannonEntropy`,
  `nonEqShannonEntropy_eq_neg_integral_log`, `nonEqGrandPotential_eq_thermo`,
  `nonEqGrandPotential_eq_thermo_of_commute`.
-/

@[expose] public section

open scoped ENNReal Topology
open MeasureTheory

namespace Papers.arxiv_2502_11530

/-! ### Equilibrium Liouville Identity and Process Hierarchy -/

/-- **Equilibrium Liouville shift identity** (Eq. (1)): along any trajectory on which
the equilibrium log-density `logRhoEq : ℝ → ℝ` is stationary (`HasDerivAt logRhoEq 0 t`),
applying the shift operator $1 + \tau\,\mathrm{d}/\mathrm{d}t$ leaves `logRhoEq t` invariant for
every shift parameter $\tau \in \mathbb{R}$. -/
theorem liouville_shift_identity {logRhoEq : ℝ → ℝ} {t : ℝ}
    (hstat : HasDerivAt logRhoEq 0 t) (τ : ℝ) :
    logRhoEq t = logRhoEq t + τ * deriv logRhoEq t := by
  rw [hstat.deriv]
  ring

/-- **Integral-of-motion Liouville invariance** (Eq. (1), `submit-arxiv.tex:93`):
if the equilibrium log-density factors through equilibrium integrals of motion
$(E(t), N(t))$ via a differentiable function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
and $\dot{E}(t) = 0, \dot{N}(t) = 0$ along the trajectory, then
$(1 + \tau\,\mathrm{d}/\mathrm{d}t)\,\ln\rho_{\mathrm{eq}}(E(t), N(t)) =
\ln\rho_{\mathrm{eq}}(E(t), N(t))$ for every $\tau \in \mathbb{R}$. -/
theorem liouville_shift_identity_of_integrals {f : ℝ × ℝ → ℝ} {df : (ℝ × ℝ) →L[ℝ] ℝ}
    {E N : ℝ → ℝ} {t : ℝ}
    (hf : HasFDerivAt f df (E t, N t))
    (hE : HasDerivAt E 0 t) (hN : HasDerivAt N 0 t) (τ : ℝ) :
    f (E t, N t) = f (E t, N t) + τ * deriv (fun s ↦ f (E s, N s)) t := by
  have hcomp : HasDerivAt (fun s ↦ f (E s, N s)) 0 t :=
    (hf.comp_hasDerivAt t (hE.prodMk hN)).congr_deriv (map_zero df)
  exact liouville_shift_identity hcomp τ

/-- The four-stage hierarchy of equilibrium and non-equilibrium statistical descriptions
(Fig. 1), ordered by increasing process speed relative to the relaxation shift time $\tau$. -/
inductive EquilibriumRegime : Type
  | fullEquilibrium
  | quasiEquilibrium
  | transientEquilibrium
  | noEquilibrium
  deriving DecidableEq, Repr

/-- Threshold classification between slow (quasi-equilibrium) and fast (transient equilibrium)
processes with respect to a characteristic process timescale `tProc` and relaxation shift time
`τ` (`submit-arxiv.tex:124`). -/
noncomputable def classifyProcess (τ tProc : ℝ) : EquilibriumRegime :=
  if tProc < τ then .transientEquilibrium else .quasiEquilibrium

@[simp]
theorem classifyProcess_of_lt {τ tProc : ℝ} (h : tProc < τ) :
    classifyProcess τ tProc = .transientEquilibrium := by
  simp [classifyProcess, h]

@[simp]
theorem classifyProcess_of_le {τ tProc : ℝ} (h : τ ≤ tProc) :
    classifyProcess τ tProc = .quasiEquilibrium := by
  simp [classifyProcess, not_lt.mpr h]

/-- Postulated transient non-equilibrium log-density operator (Eq. (2)):
$\ln\rho(\Gamma(t)) = [1 + \tau\,\mathrm{d}/\mathrm{d}t]\,
\ln\rho_{\mathrm{eq}}[\mathcal{H}(\Gamma(t))]$. -/
noncomputable def transientLogDensity (logRhoEq : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  logRhoEq t + τ * deriv logRhoEq t

theorem transientLogDensity_def (logRhoEq : ℝ → ℝ) (τ t : ℝ) :
    transientLogDensity logRhoEq τ t = logRhoEq t + τ * deriv logRhoEq t :=
  rfl

/-- At vanishing shift time $\tau = 0$, the transient distribution reduces to the quasi-equilibrium
distribution (Fig. 1). -/
@[simp]
theorem transientLogDensity_zero_shift (logRhoEq : ℝ → ℝ) (t : ℝ) :
    transientLogDensity logRhoEq 0 t = logRhoEq t := by
  simp [transientLogDensity]

/-- On a stationary trajectory ($\dot{\mathcal{H}} = 0$), the transient distribution coincides
with the full equilibrium distribution for every shift time $\tau$ (Eq. (1)). -/
theorem transientLogDensity_stationary {logRhoEq : ℝ → ℝ} {t : ℝ}
    (hstat : HasDerivAt logRhoEq 0 t) (τ : ℝ) :
    transientLogDensity logRhoEq τ t = logRhoEq t := by
  rw [transientLogDensity_def, hstat.deriv]
  ring

/-- Expansion of the transient log-density along a differentiable integral-of-motion trajectory
$t \mapsto \mathcal{H}(t)$:
$\ln\rho(t) = f(\mathcal{H}(t)) + \tau\,f'(\mathcal{H}(t))\,\dot{\mathcal{H}}(t)$,
exhibiting explicit dependence on both $\mathcal{H}(t)$ and $\dot{\mathcal{H}}(t)$ (Fig. 1). -/
theorem transientLogDensity_comp_hamiltonian {f H : ℝ → ℝ} {df dH t : ℝ}
    (hf : HasDerivAt f df (H t)) (hH : HasDerivAt H dH t) (τ : ℝ) :
    transientLogDensity (fun s ↦ f (H s)) τ t = f (H t) + τ * (df * dH) := by
  rw [transientLogDensity_def]
  change f (H t) + τ * deriv (f ∘ H) t = _
  rw [(hf.comp t hH).deriv]

/-- Strict departure from quasi-equilibrium (Fig. 1): when $\tau \neq 0$,
$f'(\mathcal{H}(t)) \neq 0$, and $\dot{\mathcal{H}}(t) \neq 0$, the transient log-density
differs strictly from the quasi-equilibrium log-density $f(\mathcal{H}(t))$. -/
theorem transientLogDensity_ne_quasiEq {f H : ℝ → ℝ} {df dH t τ : ℝ}
    (hf : HasDerivAt f df (H t)) (hH : HasDerivAt H dH t)
    (hτ : τ ≠ 0) (hdf : df ≠ 0) (hdH : dH ≠ 0) :
    transientLogDensity (fun s ↦ f (H s)) τ t ≠ f (H t) := by
  rw [transientLogDensity_comp_hamiltonian hf hH]
  intro heq
  have hzero : τ * (df * dH) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact hτ h1
  · rcases mul_eq_zero.mp h2 with h3 | h4
    · exact hdf h3
    · exact hdH h4

/-- Dimensionless timescale scaling (`submit-arxiv.tex:124`): for a process evolving on a
characteristic timescale $t_{\mathrm{proc}} \neq 0$ via $t \mapsto \ln\rho_{\mathrm{eq}}(t /
t_{\mathrm{proc}})$, evaluating at $t = t_{\mathrm{proc}} s$ yields
$\ln\rho_{\mathrm{eq}}(s) + (\tau / t_{\mathrm{proc}}) (\ln\rho_{\mathrm{eq}})'(s)$. -/
theorem transientLogDensity_rescaled {logRhoEq : ℝ → ℝ} {dlog τ tProc s : ℝ}
    (htProc : tProc ≠ 0) (hdiff : HasDerivAt logRhoEq dlog s) :
    transientLogDensity (fun t ↦ logRhoEq (t / tProc)) τ (tProc * s) =
      logRhoEq s + (τ / tProc) * dlog := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t / tProc) (1 / tProc) (tProc * s) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (tProc * s)).div_const tProc
  have hs : tProc * s / tProc = s := mul_div_cancel_left₀ s htProc
  have hdiff' : HasDerivAt logRhoEq dlog (tProc * s / tProc) := by
    rwa [hs]
  have hcomp : HasDerivAt (fun t ↦ logRhoEq (t / tProc)) (dlog * (1 / tProc)) (tProc * s) :=
    hdiff'.comp (tProc * s) hlin
  rw [transientLogDensity_def, hs, hcomp.deriv]
  ring

/-- **Slow-process (quasi-equilibrium) limit** (`submit-arxiv.tex:124`, `Figure 1`): as the
characteristic process timescale $t_{\mathrm{proc}} \to +\infty$ ($t_{\mathrm{proc}} \gg \tau$),
the transient log-density converges to the quasi-equilibrium log-density
$\ln\rho_{\mathrm{eq}}(s)$. -/
theorem tendsto_transientLogDensity_atTop {logRhoEq : ℝ → ℝ} {dlog : ℝ} (τ : ℝ) {s : ℝ}
    (hdiff : HasDerivAt logRhoEq dlog s) :
    Filter.Tendsto
      (fun tProc : ℝ ↦ transientLogDensity (fun t ↦ logRhoEq (t / tProc)) τ (tProc * s))
      Filter.atTop (𝓝 (logRhoEq s)) := by
  have hlim : Filter.Tendsto (fun tProc : ℝ ↦ logRhoEq s + (τ / tProc) * dlog)
      Filter.atTop (𝓝 (logRhoEq s + 0 * dlog)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop Filter.tendsto_id).mul_const _)
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with tProc htProc
  exact (transientLogDensity_rescaled htProc hdiff).symm

/-- **No-equilibrium regime obstruction** (`Figure 1`, `submit-arxiv.tex:125`): any reduced
description depending only on $(\mathcal{H}(\Gamma(t)), \dot{\mathcal{H}}(\Gamma(t)))$ assigns
the same log-density to any two microscopic trajectories $\Gamma_1, \Gamma_2$ sharing
$(\mathcal{H}(\Gamma_1(t)), \dot{\mathcal{H}}(\Gamma_1(t))) =
(\mathcal{H}(\Gamma_2(t)), \dot{\mathcal{H}}(\Gamma_2(t)))$, hence cannot represent an
inhomogeneous microscopic distribution $\ln\rho_{\mathrm{micro}}(\Gamma(t))$ that separates
$\Gamma_1(t)$ and $\Gamma_2(t)$. -/
theorem not_factorizable_of_same_hamiltonian_jet {Γ : Type*} {H : Γ → ℝ} {γ₁ γ₂ : ℝ → Γ}
    {t : ℝ} {logRhoMicro : Γ → ℝ}
    (hH_eq : H (γ₁ t) = H (γ₂ t))
    (hdH_eq : deriv (fun s ↦ H (γ₁ s)) t = deriv (fun s ↦ H (γ₂ s)) t)
    (hsep : logRhoMicro (γ₁ t) ≠ logRhoMicro (γ₂ t)) :
    ¬ ∃ Φ : ℝ × ℝ → ℝ,
      (∀ s, logRhoMicro (γ₁ s) = Φ (H (γ₁ s), deriv (fun u ↦ H (γ₁ u)) s)) ∧
      (∀ s, logRhoMicro (γ₂ s) = Φ (H (γ₂ s), deriv (fun u ↦ H (γ₂ u)) s)) := by
  rintro ⟨Φ, h1, h2⟩
  apply hsep
  rw [h1 t, h2 t, hH_eq, hdH_eq]

/-! ### Mechanical Generalized Coordinate Variation -/

/-- Microscopic generalized force (pressure) conjugate to an external parameter $\lambda$ (such as
volume $V$): $\pi(\Gamma, \lambda) \equiv -\partial E(\Gamma, \lambda) / \partial \lambda$. -/
noncomputable def microscopicPressure {X : Type*} (E : X → ℝ → ℝ) (γ : X) (lam : ℝ) : ℝ :=
  -deriv (fun l ↦ E γ l) lam

theorem microscopicPressure_def {X : Type*} (E : X → ℝ → ℝ) (γ : X) (lam : ℝ) :
    microscopicPressure E γ lam = -deriv (fun l ↦ E γ l) lam :=
  rfl

/-- Microscopic energy rate due to variation of the external coordinate $\lambda$ at rate
$\dot{\lambda}$: $\dot{E}(\Gamma, \lambda, \dot{\lambda}) = -\pi(\Gamma, \lambda)\dot{\lambda}$. -/
def energyRateFromPressure (pi : ℝ → ℝ) (lam dlam : ℝ) : ℝ :=
  -pi lam * dlam

theorem energyRateFromPressure_def (pi : ℝ → ℝ) (lam dlam : ℝ) :
    energyRateFromPressure pi lam dlam = -pi lam * dlam :=
  rfl

/-- Chain-rule identification of the mechanical energy rate along a time-dependent generalized
coordinate trajectory $\lambda : \mathbb{R} \to \mathbb{R}$ (`submit-arxiv.tex:128`):
$\frac{\mathrm{d}}{\mathrm{d}t} E(\gamma, \lambda(t)) =
-\pi(\gamma, \lambda(t))\,\dot{\lambda}(t)$. -/
theorem hasDerivAt_energy_along_param {X : Type*} {E : X → ℝ → ℝ} {lam : ℝ → ℝ}
    {γ : X} {dE_lam dlam t : ℝ}
    (hE : HasDerivAt (fun l ↦ E γ l) dE_lam (lam t))
    (hlam : HasDerivAt lam dlam t) :
    HasDerivAt (fun s ↦ E γ (lam s))
      (energyRateFromPressure (microscopicPressure E γ) (lam t) dlam) t := by
  have hcomp := hE.comp t hlam
  have hpi : microscopicPressure E γ (lam t) = -dE_lam := by
    rw [microscopicPressure_def, hE.deriv]
  rw [energyRateFromPressure_def, hpi, neg_neg]
  exact hcomp

/-- **Mechanical energy rate differential** (Eq. (3)): for differentiable microscopic
pressure $\pi(\Gamma, \lambda)$, the total differential of
$\dot{E}(\Gamma, \lambda, \dot{\lambda}) = -\pi(\Gamma, \lambda)\dot{\lambda}$ with respect to
$(\lambda, \dot{\lambda})$ is
$\mathrm{d}\dot{E} = -\pi(\Gamma, \lambda)\,\mathrm{d}\dot{\lambda}
  - (\partial\pi/\partial\lambda)\dot{\lambda}\,\mathrm{d}\lambda$. -/
theorem hasFDerivAt_energyRateFromPressure {pi : ℝ → ℝ} {lam dlam dpi : ℝ}
    (hpi : HasDerivAt pi dpi lam) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ energyRateFromPressure pi p.1 p.2)
      ((-dpi * dlam) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-pi lam) • ContinuousLinearMap.snd ℝ ℝ ℝ) (lam, dlam) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ -pi p.1)
      ((-dpi) • ContinuousLinearMap.fst ℝ ℝ ℝ) (lam, dlam) := by
    refine ((hpi.neg).hasFDerivAt.comp (lam, dlam) (hasFDerivAt_fst (𝕜 := ℝ))).congr_fderiv ?_
    ext <;> simp
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (lam, dlam) :=
    hasFDerivAt_snd
  refine (h1.mul h2).congr_fderiv ?_
  ext <;> simp; ring

/-! ### Non-Equilibrium Grand Canonical Distribution and Entropy -/

/-- Effective non-equilibrium grand canonical Hamiltonian incorporating transient energy and
particle-number rates (Eq. (5)):
$H_{\mathrm{eff}}(\gamma) = E(\gamma) - \mu N(\gamma) + \tau_E \dot{E}(\gamma)
  - \mu \tau_N \dot{N}(\gamma)$. -/
def nonEqEffectiveHamiltonian {X : Type*} (E N dE dN : X → ℝ) (μ τE τN : ℝ) (γ : X) : ℝ :=
  E γ - μ * N γ + τE * dE γ - μ * τN * dN γ

theorem nonEqEffectiveHamiltonian_def {X : Type*} (E N dE dN : X → ℝ) (μ τE τN : ℝ) (γ : X) :
    nonEqEffectiveHamiltonian E N dE dN μ τE τN γ =
      E γ - μ * N γ + τE * dE γ - μ * τN * dN γ :=
  rfl

@[simp]
theorem nonEqEffectiveHamiltonian_zero_shift {X : Type*} (E N dE dN : X → ℝ) (μ : ℝ) (γ : X) :
    nonEqEffectiveHamiltonian E N dE dN μ 0 0 γ = E γ - μ * N γ := by
  simp [nonEqEffectiveHamiltonian]

section GrandCanonical

variable {X : Type*} [MeasurableSpace X]

/-- Non-equilibrium grand potential $\Omega$ defined as the normalizing Helmholtz free energy
$-T \ln \int \exp(-H_{\mathrm{eff}}(\gamma)/T)\,\mathrm{d}\nu(\gamma)$ (Eq. (5)). -/
noncomputable def nonEqGrandPotential (ν : Measure X) (T μ τE τN : ℝ)
    (E N dE dN : X → ℝ) : ℝ :=
  helmholtzFreeEnergy ν (1 / T) (nonEqEffectiveHamiltonian E N dE dN μ τE τN)

theorem nonEqGrandPotential_def (ν : Measure X) (T μ τE τN : ℝ) (E N dE dN : X → ℝ) :
    nonEqGrandPotential ν T μ τE τN E N dE dN =
      helmholtzFreeEnergy ν (1 / T) (nonEqEffectiveHamiltonian E N dE dN μ τE τN) :=
  rfl

/-- Normalized non-equilibrium grand canonical probability measure on phase space (Eq. (5)),
constructed via `MeasureTheory.gibbsMeasure` with inverse temperature $\beta = 1/T$ and effective
Hamiltonian $H_{\mathrm{eff}}$. -/
noncomputable def nonEqGrandCanonicalMeasure (ν : Measure X) (T μ τE τN : ℝ)
    (E N dE dN : X → ℝ) : Measure X :=
  gibbsMeasure ν (1 / T) (nonEqEffectiveHamiltonian E N dE dN μ τE τN)

theorem nonEqGrandCanonicalMeasure_def (ν : Measure X) (T μ τE τN : ℝ) (E N dE dN : X → ℝ) :
    nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN =
      gibbsMeasure ν (1 / T) (nonEqEffectiveHamiltonian E N dE dN μ τE τN) :=
  rfl

/-- Non-equilibrium grand canonical log-density (Eq. (5)):
$\ln\rho(\gamma) = T^{-1}[\Omega - E(\gamma) + \mu N(\gamma) - \tau_E \dot{E}(\gamma)
  + \mu \tau_N \dot{N}(\gamma)]$. -/
noncomputable def nonEqLogDensity (ν : Measure X) (T μ τE τN : ℝ)
    (E N dE dN : X → ℝ) (γ : X) : ℝ :=
  (1 / T) * (nonEqGrandPotential ν T μ τE τN E N dE dN - E γ + μ * N γ - τE * dE γ +
    μ * τN * dN γ)

theorem nonEqLogDensity_def (ν : Measure X) (T μ τE τN : ℝ) (E N dE dN : X → ℝ) (γ : X) :
    nonEqLogDensity ν T μ τE τN E N dE dN γ =
      (1 / T) * (nonEqGrandPotential ν T μ τE τN E N dE dN - E γ + μ * N γ - τE * dE γ +
        μ * τN * dN γ) :=
  rfl

/-- Substituting the quasi-equilibrium grand canonical log-density (Eq. (4)) into the
transient shift ansatz (Eq. (2)) yields the transient grand canonical log-density
structure (Eq. (5)) with shift times $\tau_E, \tau_N$. -/
theorem transientLogDensity_grandCanonical_eq {Etraj Ntraj : ℝ → ℝ}
    {Ω T μ τE τN dE dN t : ℝ} (hT : T ≠ 0)
    (hE : HasDerivAt Etraj dE t) (hN : HasDerivAt Ntraj dN t) :
    (1 / T) * (Ω - Etraj t + μ * Ntraj t) +
        τE * deriv (fun s ↦ (1 / T) * (-Etraj s)) t +
        τN * deriv (fun s ↦ (1 / T) * (μ * Ntraj s)) t =
      (1 / T) * (Ω - Etraj t + μ * Ntraj t - τE * dE + μ * τN * dN) := by
  have h1 : deriv (fun s ↦ (1 / T) * (-Etraj s)) t = (1 / T) * (-dE) :=
    ((hE.neg).const_mul (1 / T)).deriv
  have h2 : deriv (fun s ↦ (1 / T) * (μ * Ntraj s)) t = (1 / T) * (μ * dN) :=
    ((hN.const_mul μ).const_mul (1 / T)).deriv
  rw [h1, h2]
  field_simp [hT]
  ring

/-- Quasi-equilibrium specialization ($\tau_E = \tau_N = 0$) of the non-equilibrium log-density
(Eq. (4)). -/
@[simp]
theorem nonEqLogDensity_quasiEq (ν : Measure X) (T μ : ℝ) (E N dE dN : X → ℝ) (γ : X) :
    nonEqLogDensity ν T μ 0 0 E N dE dN γ =
      (1 / T) * (nonEqGrandPotential ν T μ 0 0 E N dE dN - E γ + μ * N γ) := by
  simp [nonEqLogDensity]

/-- Almost-everywhere agreement between the logarithmic Radon–Nikodym derivative of
`nonEqGrandCanonicalMeasure` with respect to $\nu$ and `nonEqLogDensity` (Eq. (5)). -/
theorem nonEqLogDensity_ae_eq_log_rnDeriv {ν : Measure X} {T μ τE τN : ℝ}
    (hT : T ≠ 0) {E N dE dN : X → ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν) :
    (fun γ ↦ Real.log ((nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN).rnDeriv ν γ).toReal)
      =ᵐ[ν] nonEqLogDensity ν T μ τE τN E N dE dN := by
  have hlog := log_rnDeriv_gibbsMeasure_self hZ
  have hβ : (1 / T) ≠ 0 := one_div_ne_zero hT
  have hhelm := mul_helmholtzFreeEnergy (ν := ν)
    (H := nonEqEffectiveHamiltonian E N dE dN μ τE τN) hβ
  refine hlog.mono fun γ hγ ↦ ?_
  dsimp only at hγ ⊢
  rw [nonEqGrandCanonicalMeasure_def, hγ, nonEqLogDensity_def, nonEqGrandPotential_def]
  simp only [nonEqEffectiveHamiltonian_def]
  have hlogP : logPartition ν (1 / T) (nonEqEffectiveHamiltonian E N dE dN μ τE τN) =
      -((1 / T) * helmholtzFreeEnergy ν (1 / T) (nonEqEffectiveHamiltonian E N dE dN μ τE τN)) := by
    linarith
  rw [hlogP]
  ring

/-- Non-equilibrium Shannon/Gibbs entropy relative to phase-space reference measure $\nu$
(Eq. (6)): $S(\sigma) = -\mathrm{Ent}_\nu(\sigma) = -\int \rho \ln\rho\,\mathrm{d}\nu$. -/
noncomputable def nonEqShannonEntropy (ν σ : Measure X) : ℝ :=
  -(TauCeti.boltzmannEntropy ν σ).toReal

theorem nonEqShannonEntropy_def (ν σ : Measure X) :
    nonEqShannonEntropy ν σ = -(TauCeti.boltzmannEntropy ν σ).toReal :=
  rfl

/-- Integral representation
$S(\sigma) = -\int \ln(\mathrm{d}\sigma/\mathrm{d}\nu)\,\mathrm{d}\sigma$ (Eq. (6)) for
any state $\sigma \ll \nu$ with integrable log-density. -/
theorem nonEqShannonEntropy_eq_neg_integral_log {ν σ : Measure X}
    [SigmaFinite ν] [SigmaFinite σ] (hac : σ ≪ ν)
    (hint : Integrable (fun γ ↦ Real.log (σ.rnDeriv ν γ).toReal) σ) :
    nonEqShannonEntropy ν σ = -∫ γ, Real.log (σ.rnDeriv ν γ).toReal ∂σ := by
  have hllr : llr σ ν = fun γ ↦ Real.log (σ.rnDeriv ν γ).toReal := rfl
  rw [nonEqShannonEntropy_def, TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac,
    TauCeti.potentialEnergy_of_integrable (hllr ▸ hint), EReal.toReal_coe]
  rfl

/-- **Non-equilibrium grand potential identity** (Eq. (7)):
$\Omega = -TS + \langle E \rangle - \mu\langle N \rangle + \tau_E\langle \dot{E} \rangle
  - \mu\tau_N\langle \dot{N} \rangle$
for the non-equilibrium grand canonical state $\mu^*$ at temperature $T > 0$. -/
theorem nonEqGrandPotential_eq_thermo {ν : Measure X} [NeZero ν] {T μ τE τN : ℝ}
    (hT : 0 < T) {E N dE dN : X → ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν)
    (hE : Integrable E (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hN : Integrable N (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdE : Integrable dE (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdN : Integrable dN (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN)) :
    let μstar := nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN
    nonEqGrandPotential ν T μ τE τN E N dE dN =
      -T * nonEqShannonEntropy ν μstar + ∫ γ, E γ ∂μstar - μ * ∫ γ, N γ ∂μstar +
        τE * ∫ γ, dE γ ∂μstar - μ * τN * ∫ γ, dN γ ∂μstar := by
  intro μstar
  have hβ : 0 < 1 / T := one_div_pos.mpr hT
  have hHeff : Integrable (nonEqEffectiveHamiltonian E N dE dN μ τE τN) μstar := by
    unfold nonEqEffectiveHamiltonian
    exact ((hE.sub (hN.const_mul μ)).add (hdE.const_mul τE)).sub (hdN.const_mul (μ * τN))
  have hvfe := variationalFreeEnergy_gibbsMeasure (ν := ν) hβ hZ hHeff
  have hvar := variationalFreeEnergy_of_integrable (ν := ν) (β := 1 / T) hHeff
  have hTne : T ≠ 0 := hT.ne'
  have hac : μstar ≪ ν := gibbsMeasure_absolutelyContinuous ν (1 / T)
    (nonEqEffectiveHamiltonian E N dE dN μ τE τN)
  have hlog_ae := nonEqLogDensity_ae_eq_log_rnDeriv hTne hZ
  have hlog_int : Integrable (fun γ ↦ Real.log (μstar.rnDeriv ν γ).toReal) μstar := by
    have hprob : IsProbabilityMeasure μstar := isProbabilityMeasure_gibbsMeasure hZ
    have hconst : Integrable (fun _ : X ↦ (1 / T) * nonEqGrandPotential ν T μ τE τN E N dE dN)
        μstar := integrable_const _
    have hnonEq_int : Integrable (nonEqLogDensity ν T μ τE τN E N dE dN) μstar := by
      have hcomb : Integrable (fun γ ↦
          (1 / T) * nonEqGrandPotential ν T μ τE τN E N dE dN -
            (1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ) μstar :=
        hconst.sub (hHeff.const_mul (1 / T))
      refine hcomb.congr (ae_of_all _ fun γ ↦ ?_)
      simp only [nonEqLogDensity_def, nonEqEffectiveHamiltonian_def]
      ring
    exact hnonEq_int.congr ((hac.ae_eq hlog_ae).symm)
  have hboltz_coe : TauCeti.boltzmannEntropy ν μstar =
      ((∫ γ, Real.log (μstar.rnDeriv ν γ).toReal ∂μstar : ℝ) : EReal) := by
    have : SigmaFinite ν := sigmaFinite_of_integrable_exp hZ
    have : IsProbabilityMeasure μstar := isProbabilityMeasure_gibbsMeasure hZ
    have hllr : llr μstar ν = fun γ ↦ Real.log (μstar.rnDeriv ν γ).toReal := rfl
    rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac,
      TauCeti.potentialEnergy_of_integrable (hllr ▸ hlog_int)]
    rfl
  have hvfe_eq : ∫ γ, nonEqEffectiveHamiltonian E N dE dN μ τE τN γ ∂μstar +
      T * (TauCeti.boltzmannEntropy ν μstar).toReal =
      nonEqGrandPotential ν T μ τE τN E N dE dN := by
    dsimp only [μstar] at hvar
    rw [nonEqGrandCanonicalMeasure_def, hvfe] at hvar
    have h1 : (((∫ γ, nonEqEffectiveHamiltonian E N dE dN μ τE τN γ ∂μstar +
        T * ∫ γ, Real.log (μstar.rnDeriv ν γ).toReal ∂μstar : ℝ)) : EReal) =
        (helmholtzFreeEnergy ν (1 / T) (nonEqEffectiveHamiltonian E N dE dN μ τE τN) : EReal) := by
      have hboltz' := hboltz_coe
      dsimp only [μstar] at hboltz'
      rw [nonEqGrandCanonicalMeasure_def] at hboltz'
      rw [hvar, hboltz']
      simp only [one_div, inv_inv]
      norm_cast
      dsimp only [μstar]
      rw [nonEqGrandCanonicalMeasure_def, one_div]
    rw [hboltz_coe, EReal.toReal_coe, nonEqGrandPotential_def]
    exact_mod_cast h1
  have hint_expand : ∫ γ, nonEqEffectiveHamiltonian E N dE dN μ τE τN γ ∂μstar =
      ∫ γ, E γ ∂μstar - μ * ∫ γ, N γ ∂μstar + τE * ∫ γ, dE γ ∂μstar -
        μ * τN * ∫ γ, dN γ ∂μstar := by
    unfold nonEqEffectiveHamiltonian
    rw [integral_sub, integral_add, integral_sub,
      integral_const_mul, integral_const_mul, integral_const_mul]
    · exact hE
    · exact hN.const_mul μ
    · exact hE.sub (hN.const_mul μ)
    · exact hdE.const_mul τE
    · exact ((hE.sub (hN.const_mul μ)).add (hdE.const_mul τE))
    · exact hdN.const_mul (μ * τN)
  rw [nonEqShannonEntropy_def, ← hvfe_eq, hint_expand]
  ring

/-- Exact form of Eq. (7) when the phase-space average commutes with time differentiation
($\langle \dot{E} \rangle = \dot{\langle E \rangle}$ and
$\langle \dot{N} \rangle = \dot{\langle N \rangle}$). -/
theorem nonEqGrandPotential_eq_thermo_of_commute {ν : Measure X} [NeZero ν] {T μ τE τN : ℝ}
    (hT : 0 < T) {E N dE dN : X → ℝ} {dMeanE dMeanN : ℝ}
    (hZ : Integrable (fun γ ↦
      Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν)
    (hE : Integrable E (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hN : Integrable N (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdE : Integrable dE (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hdN : Integrable dN (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN))
    (hcommE : ∫ γ, dE γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN = dMeanE)
    (hcommN : ∫ γ, dN γ ∂nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN = dMeanN) :
    let μstar := nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN
    nonEqGrandPotential ν T μ τE τN E N dE dN =
      -T * nonEqShannonEntropy ν μstar + ∫ γ, E γ ∂μstar - μ * ∫ γ, N γ ∂μstar +
        τE * dMeanE - μ * τN * dMeanN := by
  have h := nonEqGrandPotential_eq_thermo hT hZ hE hN hdE hdN
  dsimp only at h ⊢
  rw [h, hcommE, hcommN]

end GrandCanonical

/-! ### Non-Vacuity Witness on a Two-State Phase Space -/

/-- Joint non-vacuity witness on a two-state (`Bool`) phase space with counting measure: all
integrability and positivity hypotheses of `nonEqGrandPotential_eq_thermo` are jointly satisfied
for non-zero transient shift times $\tau_E, \tau_N \neq 0$. -/
theorem exists_nonEqGrandCanonical_twoState :
    ∃ (ν : Measure Bool) (T μ τE τN : ℝ) (E N dE dN : Bool → ℝ),
      NeZero ν ∧ 0 < T ∧ τE ≠ 0 ∧ τN ≠ 0 ∧
      Integrable (fun γ ↦
        Real.exp (-((1 / T) * nonEqEffectiveHamiltonian E N dE dN μ τE τN γ))) ν ∧
      Integrable E (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN) ∧
      Integrable N (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN) ∧
      Integrable dE (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN) ∧
      Integrable dN (nonEqGrandCanonicalMeasure ν T μ τE τN E N dE dN) := by
  refine ⟨Measure.count, 1, 0.5, 0.2, 0.1,
    (fun b ↦ if b then 1 else 0), (fun b ↦ if b then 1 else 0),
    (fun b ↦ if b then 0.5 else -0.5), (fun b ↦ if b then 0.2 else -0.2),
    ⟨by simp⟩, zero_lt_one, by norm_num, by norm_num, Integrable.of_finite, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [nonEqGrandCanonicalMeasure_def]
    exact Integrable.of_finite

end Papers.arxiv_2502_11530

end
