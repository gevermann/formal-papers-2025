module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jeff Moehlis, Michael Zimet, and Faranak Rajabi, "Nearly Optimal Chaotic Desynchronization of
Neural Oscillators", arXiv:2509.19531 (v1), https://arxiv.org/abs/2509.19531v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2509_19531/README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2509_19531.PhaseDynamics

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Optimal Chaotic Desynchronization Control, PRC Approximations, and Synchronization

Formalization under standard Lean axioms of the variational optimal control formulation,
Euler–Lagrange / Pontryagin boundary value problem, analytical PRC-based approximations
$\tilde{u}_1^*(t)$ and $\tilde{u}_2^*(t)$, energy-matching rescaling, and negative-$\beta$
synchronization formulation from Jeff Moehlis, Michael Zimet, and Faranak Rajabi, *Nearly Optimal
Chaotic Desynchronization of Neural Oscillators* (`arXiv:2509.19531v1`, Sections II, III, and V).

## Main declarations

- **Stimulus energy, desynchronization cost functional, and periodic steering**:
  - `stimulusEnergy`, `stimulusEnergy_nonneg`, `stimulusEnergy_zero`, `stimulusEnergy_smul`.
  - `desyncCost`, `desyncCost_zero_control`, `desyncCost_eq_energy_sub_mul_lyapunov`,
    `IsPeriodicPhaseSteering`, `isPeriodicPhaseSteering_unforced`,
    `footnote_one_zero_control_lyapunov_and_cost`.
- **Pontryagin / Euler–Lagrange optimality system and TPBVP existence**:
  - `augmentedCost`, `augmentedCost_eq_desyncCost_of_isPhaseTrajectoryOn`,
    `pontryaginHamiltonian` (defined via `Dynamics.pontryaginHamiltonian`),
    `pontryaginHamiltonian_def`, `optimalControlFeedback`, `pontryaginHamiltonian_eq_sq_add`,
    `pontryaginHamiltonian_min_iff`.
  - `IsOptimalDesyncTPBVP`, `isPeriodicPhaseSteering_of_isOptimalDesyncTPBVP`,
    `hasDerivWithinAt_pontryaginHamiltonian_eq_zero`,
    `integral_firstVariation_eq_of_endpoint_zero`, `integral_augmentedFirstVariation_eq`,
    `isOptimalDesyncTPBVP_of_firstVariation_zero`, and `exists_isOptimalDesyncTPBVP_sinPRC`.
- **Analytical approximations $\tilde{u}_1^*(t)$ and $\tilde{u}_2^*(t)$, $c$-invariance, and FTLE**:
  - `approxControlOne`, `approxAdjointWithConst`, `hasDerivAt_approxAdjointWithConst`,
    `approxControlWithConst`, `approxControlWithConst_eq_optimalControlFeedback`.
  - `integral_deriv_mul_self_eq_zero_of_periodic`,
    `finiteTimeLyapunovExp_approxControlWithConst_eq`, `approxAdjointTwo`, `approxControlTwo`,
    `approxControlWithConst_zero`, `approxControlTwo_eq_optimalControlFeedback`.
  - Explicit closed-form controls and finite-time Lyapunov exponents on `sinPRC` and `sniperPRC`:
    `approxControlOne_sinPRC`, `approxControlTwo_sinPRC`, `approxControlOne_sniperPRC`,
    `approxControlTwo_sniperPRC`, `finiteTimeLyapunovExp_approxControlOne_sinPRC`,
    `finiteTimeLyapunovExp_approxControlTwo_sinPRC`,
    `finiteTimeLyapunovExp_approxControlOne_sniperPRC`,
    `finiteTimeLyapunovExp_approxControlTwo_sniperPRC`.
- **Energy-matching rescaling and negative-$\beta$ synchronization**:
  - `energyMatchedControl`, `stimulusEnergy_energyMatchedControl`,
    `stimulusEnergy_energyMatchedControl_one_eq_two`, `stimulusEnergy_approxControlOne_pos`,
    `stimulusEnergy_approxControlTwo_pos`.
  - `desyncCost_of_neg_beta`, `desyncCost_eq_energy_add_abs_mul_lyapunov`,
    `abs_exp_lyapunov_mul_lt_of_neg`, and `exists_nonvacuous_desync_and_sync_controls`.

## Source correspondence

- `\label{G}` and Footnote 1 (`cdc25.tex`, Section II): `stimulusEnergy`, `desyncCost`,
  `desyncCost_eq_energy_sub_mul_lyapunov`, `IsPeriodicPhaseSteering`,
  `isPeriodicPhaseSteering_unforced`, `footnote_one_zero_control_lyapunov_and_cost`.
- `\label{costfunction}`, `\label{findcontrol}`
  (`cdc25.tex`, Section II): `augmentedCost`, `pontryaginHamiltonian`,
  `pontryaginHamiltonian_def`, `optimalControlFeedback`, `pontryaginHamiltonian_eq_sq_add`,
  `pontryaginHamiltonian_min_iff`, `IsOptimalDesyncTPBVP`,
  `isPeriodicPhaseSteering_of_isOptimalDesyncTPBVP`,
  `hasDerivWithinAt_pontryaginHamiltonian_eq_zero`,
  `integral_firstVariation_eq_of_endpoint_zero`, `integral_augmentedFirstVariation_eq`,
  `isOptimalDesyncTPBVP_of_firstVariation_zero`, `exists_isOptimalDesyncTPBVP_sinPRC`.
- `\label{theta_approx}`, `\label{lambda_approx2}`
  (`cdc25.tex`, Section II): `approxControlOne`, `approxAdjointWithConst`,
  `hasDerivAt_approxAdjointWithConst`, `approxControlWithConst`,
  `integral_deriv_mul_self_eq_zero_of_periodic`, `finiteTimeLyapunovExp_approxControlWithConst_eq`,
  `approxAdjointTwo`, `approxControlTwo`, `energyMatchedControl`,
  `stimulusEnergy_energyMatchedControl`, `stimulusEnergy_energyMatchedControl_one_eq_two`,
  `stimulusEnergy_approxControlOne_pos`, `stimulusEnergy_approxControlTwo_pos`.
- `\label{desync}` (`cdc25.tex`, Section III): `approxControlOne_sinPRC`,
  `approxControlTwo_sinPRC`, `approxControlOne_sniperPRC`, `approxControlTwo_sniperPRC`,
  `finiteTimeLyapunovExp_approxControlOne_sinPRC`,
  `finiteTimeLyapunovExp_approxControlTwo_sinPRC`,
  `finiteTimeLyapunovExp_approxControlOne_sniperPRC`,
  `finiteTimeLyapunovExp_approxControlTwo_sniperPRC`.
- `\label{sync}` and `\label{G_neg_beta}` (`cdc25.tex`, Section V): `desyncCost_of_neg_beta`,
  `desyncCost_eq_energy_add_abs_mul_lyapunov`, `abs_exp_lyapunov_mul_lt_of_neg`,
  `exists_nonvacuous_desync_and_sync_controls`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_19531

open MeasureTheory Set

/-! ### 1. Stimulus Energy, Desynchronization Cost Functional, and Periodic Steering -/

/-- Control stimulus energy $\int_0^T u(t)^2\,dt$ over horizon $T$. -/
noncomputable def stimulusEnergy (T : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (u t) ^ 2

theorem stimulusEnergy_def (T : ℝ) (u : ℝ → ℝ) :
    stimulusEnergy T u = ∫ t in (0 : ℝ)..T, (u t) ^ 2 := rfl

/-- Stimulus energy is nonnegative for any horizon $T \ge 0$. -/
theorem stimulusEnergy_nonneg {T : ℝ} (hT : 0 ≤ T) (u : ℝ → ℝ) : 0 ≤ stimulusEnergy T u :=
  intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

/-- Zero stimulus consumes zero energy. -/
@[simp, grind =]
theorem stimulusEnergy_zero (T : ℝ) : stimulusEnergy T (fun _ ↦ 0) = 0 := by
  simp [stimulusEnergy_def]

/-- Scaling a stimulus by $a \in \mathbb{R}$ scales its energy by $a^2$. -/
theorem stimulusEnergy_smul (T a : ℝ) (u : ℝ → ℝ) :
    stimulusEnergy T (fun t ↦ a * u t) = a ^ 2 * stimulusEnergy T u := by
  simp only [stimulusEnergy_def, mul_pow, intervalIntegral.integral_const_mul]

/-- Desynchronization cost functional
$G[u] = \int_0^T [u(t)^2 - \beta Z'(\theta(t)) u(t)]\,dt$ over one period $T$. -/
noncomputable def desyncCost (T β : ℝ) (Z θ u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ((u t) ^ 2 - β * deriv Z (θ t) * u t)

theorem desyncCost_def (T β : ℝ) (Z θ u : ℝ → ℝ) :
    desyncCost T β Z θ u = ∫ t in (0 : ℝ)..T, ((u t) ^ 2 - β * deriv Z (θ t) * u t) := rfl

/-- Zero stimulus yields zero desynchronization cost. -/
@[simp, grind =]
theorem desyncCost_zero_control (T β : ℝ) (Z θ : ℝ → ℝ) :
    desyncCost T β Z θ (fun _ ↦ 0) = 0 := by
  simp [desyncCost_def]

/-- Decomposition $G[u] = \int_0^T u(t)^2\,dt - \beta T \Lambda$ relating the cost functional to
stimulus energy and the finite-time Lyapunov exponent for nonzero period $T \ne 0$. -/
theorem desyncCost_eq_energy_sub_mul_lyapunov {T : ℝ} (hT : T ≠ 0) (β : ℝ) {Z θ u : ℝ → ℝ}
    (hu2 : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume 0 T)
    (hzu : IntervalIntegrable (fun t ↦ deriv Z (θ t) * u t) volume 0 T) :
    desyncCost T β Z θ u = stimulusEnergy T u - β * T * finiteTimeLyapunovExp T Z θ u := by
  have hmul : T * finiteTimeLyapunovExp T Z θ u = ∫ t in (0 : ℝ)..T, deriv Z (θ t) * u t := by
    rw [mul_comm, finiteTimeLyapunovExp_mul_period hT]
  have hsub : (fun t ↦ (u t) ^ 2 - β * deriv Z (θ t) * u t) =
      fun t ↦ (u t) ^ 2 - β * (deriv Z (θ t) * u t) := funext fun _ ↦ by ring
  rw [desyncCost_def, stimulusEnergy_def, hsub,
    intervalIntegral.integral_sub hu2 (hzu.const_mul β),
    intervalIntegral.integral_const_mul, ← hmul]
  ring

/-- Admissibility condition that stimulus $u$ steers phase trajectory $\theta$ of
$\dot{\theta} = \omega + Z(\theta) u(t)$ from $\theta(0) = 0$ to $\theta(T) = 2\pi$ (no net phase
change over the natural period $T$). -/
def IsPeriodicPhaseSteering (ω T : ℝ) (Z u θ : ℝ → ℝ) : Prop :=
  IsPhaseTrajectoryOn ω Z u θ 0 T ∧ θ 0 = 0 ∧ θ T = 2 * Real.pi

theorem isPeriodicPhaseSteering_def (ω T : ℝ) (Z u θ : ℝ → ℝ) :
    IsPeriodicPhaseSteering ω T Z u θ ↔
      IsPhaseTrajectoryOn ω Z u θ 0 T ∧ θ 0 = 0 ∧ θ T = 2 * Real.pi := Iff.rfl

/-- For any positive natural period $T > 0$ and $\omega = 2\pi / T$, the unforced trajectory
$t \mapsto \omega t$ with zero control $u \equiv 0$ satisfies `IsPeriodicPhaseSteering`. -/
theorem isPeriodicPhaseSteering_unforced {T : ℝ} (hT : 0 < T) (Z : ℝ → ℝ) :
    IsPeriodicPhaseSteering (angularFreq T) T Z (fun _ ↦ 0) (fun t ↦ angularFreq T * t) :=
  unforced_angularFreq_steers_two_pi hT Z

/-- Footnote 1 of Section II: if $u(t) = 0$ for all $0 \le t \le T$, then $\Lambda = 0$ (no
desynchronization) and $G[0] = 0$. -/
theorem footnote_one_zero_control_lyapunov_and_cost (T β : ℝ) (Z θ : ℝ → ℝ) :
    finiteTimeLyapunovExp T Z θ (fun _ ↦ 0) = 0 ∧ desyncCost T β Z θ (fun _ ↦ 0) = 0 :=
  ⟨finiteTimeLyapunovExp_zero_control T Z θ, desyncCost_zero_control T β Z θ⟩

/-! ### 2. Pontryagin / Euler–Lagrange Optimality System -/

/-- Lagrange-multiplier augmented functional
$\mathcal{C}[u] = \int_0^T \{u^2 - \beta Z'(\theta) u + \lambda(\dot{\theta} - \omega -
Z(\theta) u)\}\,dt$. -/
noncomputable def augmentedCost (T β ω : ℝ) (Z θ lam u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    ((u t) ^ 2 - β * deriv Z (θ t) * u t + lam t * (deriv θ t - ω - Z (θ t) * u t))

theorem augmentedCost_def (T β ω : ℝ) (Z θ lam u : ℝ → ℝ) :
    augmentedCost T β ω Z θ lam u =
      ∫ t in (0 : ℝ)..T,
        ((u t) ^ 2 - β * deriv Z (θ t) * u t + lam t * (deriv θ t - ω - Z (θ t) * u t)) := rfl

/-- Along any phase trajectory $\dot{\theta} = \omega + Z(\theta) u$ on $[0, T]$ with $T > 0$,
the Lagrange multiplier term vanishes on $(0, T)$ and $\mathcal{C}[u] = G[u]$. -/
theorem augmentedCost_eq_desyncCost_of_isPhaseTrajectoryOn {T β ω : ℝ} (hT : 0 < T)
    {Z θ lam u : ℝ → ℝ} (hθ : IsPhaseTrajectoryOn ω Z u θ 0 T) :
    augmentedCost T β ω Z θ lam u = desyncCost T β Z θ u := by
  rw [augmentedCost_def, desyncCost_def]
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le hT.le] at ht
  have hd : deriv θ t = ω + Z (θ t) * u t := (hθ.hasDerivAt ht).deriv
  rw [hd]
  ring

/-- Pontryagin Hamiltonian $H(\theta, \lambda, u) = u^2 - \beta Z'(\theta) u - \lambda(\omega +
Z(\theta) u)$ corresponding to the multiplier convention $\mathcal{C}[u] = \int [u^2 - \beta
Z'(\theta) u + \lambda(\dot{\theta} - \omega - Z(\theta) u)]\,dt$. -/
noncomputable def pontryaginHamiltonian (β ω : ℝ) (Z : ℝ → ℝ) (θ lam u : ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian
    (fun _ θ' u' ↦ phaseRHS ω Z (fun _ ↦ u') 0 θ')
    (fun _ θ' u' ↦ u' ^ 2 - β * deriv Z θ' * u')
    0 θ (-lam) u

theorem pontryaginHamiltonian_def (β ω : ℝ) (Z : ℝ → ℝ) (θ lam u : ℝ) :
    pontryaginHamiltonian β ω Z θ lam u = u ^ 2 - β * deriv Z θ * u - lam * (ω + Z θ * u) := by
  rw [pontryaginHamiltonian, Dynamics.pontryaginHamiltonian_apply, RCLike.inner_apply,
    RCLike.conj_to_real, phaseRHS_apply]
  ring

/-- Optimal feedback control law $u^*(\theta, \lambda) = [\beta Z'(\theta) + \lambda Z(\theta)]/2$
from the stationarity condition $\partial H / \partial u = 0$. -/
noncomputable def optimalControlFeedback (β : ℝ) (Z : ℝ → ℝ) (θ lam : ℝ) : ℝ :=
  (β * deriv Z θ + lam * Z θ) / 2

theorem optimalControlFeedback_def (β : ℝ) (Z : ℝ → ℝ) (θ lam : ℝ) :
    optimalControlFeedback β Z θ lam = (β * deriv Z θ + lam * Z θ) / 2 := rfl

/-- Completing the square in the Pontryagin Hamiltonian:
$H(\theta, \lambda, u) = (u - u^*(\theta, \lambda))^2 - \lambda \omega -
\frac{1}{4}[\beta Z'(\theta) + \lambda Z(\theta)]^2$. -/
theorem pontryaginHamiltonian_eq_sq_add (β ω : ℝ) (Z : ℝ → ℝ) (θ lam u : ℝ) :
    pontryaginHamiltonian β ω Z θ lam u =
      (u - optimalControlFeedback β Z θ lam) ^ 2 +
        (-lam * ω - (β * deriv Z θ + lam * Z θ) ^ 2 / 4) := by
  simp only [pontryaginHamiltonian_def, optimalControlFeedback_def]
  ring

/-- Strict global minimization of the Pontryagin Hamiltonian in $u$: for every state $\theta$ and
costate $\lambda$, $u^*(\theta, \lambda) = [\beta Z'(\theta) + \lambda Z(\theta)]/2$ uniquely
minimizes $u \mapsto H(\theta, \lambda, u)$. -/
theorem pontryaginHamiltonian_min_iff (β ω : ℝ) (Z : ℝ → ℝ) (θ lam u : ℝ) :
    pontryaginHamiltonian β ω Z θ lam (optimalControlFeedback β Z θ lam) ≤
        pontryaginHamiltonian β ω Z θ lam u ∧
      (pontryaginHamiltonian β ω Z θ lam u =
          pontryaginHamiltonian β ω Z θ lam (optimalControlFeedback β Z θ lam) ↔
        u = optimalControlFeedback β Z θ lam) := by
  have hopt := pontryaginHamiltonian_eq_sq_add β ω Z θ lam (optimalControlFeedback β Z θ lam)
  rw [sub_self, zero_pow two_ne_zero, zero_add] at hopt
  have hu := pontryaginHamiltonian_eq_sq_add β ω Z θ lam u
  rw [hopt, hu]
  refine ⟨le_add_of_nonneg_left (sq_nonneg _), ?_⟩
  rw [add_eq_right, sq_eq_zero_iff, sub_eq_zero]

/-- Two-point boundary value problem (Euler–Lagrange / Pontryagin optimality system) for
optimal chaotic desynchronization:
- $\dot{\theta} = Z(\theta)[\beta Z'(\theta) + \lambda Z(\theta)]/2 + \omega$,
- $\dot{\lambda} = -[\beta Z'(\theta) + \lambda Z(\theta)]
  [\beta Z''(\theta) + \lambda Z'(\theta)]/2$,
- $u(t) = [\beta Z'(\theta) + \lambda Z(\theta)]/2$,
subject to $\theta(0) = 0$ and $\theta(T) = 2\pi$. -/
def IsOptimalDesyncTPBVP (β ω T : ℝ) (Z θ lam u : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T,
    HasDerivWithinAt θ
      (Z (θ t) * (β * deriv Z (θ t) + lam t * Z (θ t)) / 2 + ω) (Icc 0 T) t) ∧
  (∀ t ∈ Icc 0 T,
    HasDerivWithinAt lam
      (-(β * deriv Z (θ t) + lam t * Z (θ t)) *
        (β * deriv (deriv Z) (θ t) + lam t * deriv Z (θ t)) / 2) (Icc 0 T) t) ∧
  (∀ t ∈ Icc 0 T, u t = optimalControlFeedback β Z (θ t) (lam t)) ∧
  θ 0 = 0 ∧ θ T = 2 * Real.pi

theorem isOptimalDesyncTPBVP_def (β ω T : ℝ) (Z θ lam u : ℝ → ℝ) :
    IsOptimalDesyncTPBVP β ω T Z θ lam u ↔
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt θ
          (Z (θ t) * (β * deriv Z (θ t) + lam t * Z (θ t)) / 2 + ω) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt lam
          (-(β * deriv Z (θ t) + lam t * Z (θ t)) *
            (β * deriv (deriv Z) (θ t) + lam t * deriv Z (θ t)) / 2) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, u t = optimalControlFeedback β Z (θ t) (lam t)) ∧
      θ 0 = 0 ∧ θ T = 2 * Real.pi := Iff.rfl

/-- Any solution $(\theta, \lambda, u)$ of the optimal control TPBVP satisfies the periodic
phase-steering constraint $\dot{\theta} = \omega + Z(\theta) u$, $\theta(0) = 0$,
$\theta(T) = 2\pi$. -/
theorem isPeriodicPhaseSteering_of_isOptimalDesyncTPBVP {β ω T : ℝ} {Z θ lam u : ℝ → ℝ}
    (h : IsOptimalDesyncTPBVP β ω T Z θ lam u) :
    IsPeriodicPhaseSteering ω T Z u θ := by
  obtain ⟨hθ, _, hu, h0, hT⟩ := h
  refine ⟨fun t ht ↦ ?_, h0, hT⟩
  refine (hθ t ht).congr_deriv ?_
  rw [phaseRHS_apply, hu t ht, optimalControlFeedback_def]
  ring

/-- Conservation of the Pontryagin Hamiltonian along any $C^2$-PRC solution of the TPBVP:
$\frac{d}{dt} H(\theta(t), \lambda(t), u(t)) = 0$ on $[0, T]$. -/
theorem hasDerivWithinAt_pontryaginHamiltonian_eq_zero {β ω T : ℝ} {Z θ lam u : ℝ → ℝ}
    (hZ : ContDiff ℝ 2 Z) (h : IsOptimalDesyncTPBVP β ω T Z θ lam u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ pontryaginHamiltonian β ω Z (θ s) (lam s) (u s)) 0 (Icc 0 T) t := by
  obtain ⟨hθ, hlam, hu, _, _⟩ := h
  have hZ1 : ContDiff ℝ 1 Z := hZ.of_le one_le_two
  let A : ℝ → ℝ := fun s ↦ β * deriv Z (θ s) + lam s * Z (θ s)
  let B : ℝ → ℝ := fun s ↦ β * deriv (deriv Z) (θ s) + lam s * deriv Z (θ s)
  let Hred : ℝ → ℝ := fun s ↦ -lam s * ω - (A s) ^ 2 / 4
  have hEq : EqOn (fun s ↦ pontryaginHamiltonian β ω Z (θ s) (lam s) (u s)) Hred (Icc 0 T) :=
    fun s hs ↦ by
      dsimp only [Hred, A]
      rw [pontryaginHamiltonian_eq_sq_add, hu s hs, sub_self, zero_pow two_ne_zero, zero_add]
  have hdZ : HasDerivWithinAt (fun s ↦ Z (θ s))
      (deriv Z (θ t) * (Z (θ t) * A t / 2 + ω)) (Icc 0 T) t :=
    (((hZ1.differentiable one_ne_zero (θ t)).hasDerivAt).scomp_hasDerivWithinAt t
      (hθ t ht)).congr_deriv (by rw [smul_eq_mul, mul_comm])
  have hdZ' : HasDerivWithinAt (fun s ↦ deriv Z (θ s))
      (deriv (deriv Z) (θ t) * (Z (θ t) * A t / 2 + ω)) (Icc 0 T) t :=
    ((((contDiff_succ_iff_deriv.mp hZ).2.2.differentiable one_ne_zero
      (θ t)).hasDerivAt).scomp_hasDerivWithinAt t (hθ t ht)).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have hdA : HasDerivWithinAt A
      (β * (deriv (deriv Z) (θ t) * (Z (θ t) * A t / 2 + ω)) +
        ((-A t * B t / 2) * Z (θ t) +
          lam t * (deriv Z (θ t) * (Z (θ t) * A t / 2 + ω)))) (Icc 0 T) t :=
    (hdZ'.const_mul β).fun_add ((hlam t ht).fun_mul hdZ)
  have hdAsq : HasDerivWithinAt (fun s ↦ (A s) ^ 2)
      (2 * A t * (β * (deriv (deriv Z) (θ t) * (Z (θ t) * A t / 2 + ω)) +
        ((-A t * B t / 2) * Z (θ t) +
          lam t * (deriv Z (θ t) * (Z (θ t) * A t / 2 + ω))))) (Icc 0 T) t := by
    simpa only [sq] using (hdA.fun_mul hdA).congr_deriv (by ring)
  exact ((((hlam t ht).neg.mul_const ω).fun_sub (hdAsq.div_const 4)).congr_deriv
    (by dsimp only [A, B]; ring)).congr hEq (hEq ht)

/-- Integrated Euler–Lagrange first-variation theorem: for any $C^1$ functions $\theta, \lambda, u$
and any admissible $C^1$ variation $(\delta\theta, \delta u)$ satisfying the linearized dynamics
$\dot{\delta\theta} = Z'(\theta) u \delta\theta + Z(\theta) \delta u$ on $[0, T]$ with fixed
endpoints $\delta\theta(0) = \delta\theta(T) = 0$, the first variation of $G$ vanishes
identically whenever the Euler–Lagrange equations
$\dot{\lambda} = -(\beta Z''(\theta) + \lambda Z'(\theta)) u$ and
$u = [\beta Z'(\theta) + \lambda Z(\theta)]/2$ hold on $[0, T]$. -/
theorem integral_firstVariation_eq_of_endpoint_zero {T β : ℝ} (hT : 0 ≤ T)
    {Z θ lam u dθ du : ℝ → ℝ} (hlam_c1 : ContDiff ℝ 1 lam) (hdθ_c1 : ContDiff ℝ 1 dθ)
    (hlin : ∀ t ∈ Icc 0 T, deriv dθ t = deriv Z (θ t) * u t * dθ t + Z (θ t) * du t)
    (hdθ0 : dθ 0 = 0) (hdθT : dθ T = 0)
    (hel_lam : ∀ t ∈ Icc 0 T,
      deriv lam t = -(β * deriv (deriv Z) (θ t) + lam t * deriv Z (θ t)) * u t)
    (hel_u : ∀ t ∈ Icc 0 T, u t = optimalControlFeedback β Z (θ t) (lam t)) :
    (∫ t in (0 : ℝ)..T,
        (2 * u t * du t -
          β * (deriv (deriv Z) (θ t) * dθ t * u t + deriv Z (θ t) * du t))) = 0 := by
  have hprod_deriv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ lam s * dθ s) (deriv lam t * dθ t + lam t * deriv dθ t) t := fun t _ ↦
    (hlam_c1.differentiable one_ne_zero t).hasDerivAt.fun_mul
      (hdθ_c1.differentiable one_ne_zero t).hasDerivAt
  have hprod_cont : Continuous (fun t ↦ deriv lam t * dθ t + lam t * deriv dθ t) :=
    ((hlam_c1.continuous_deriv le_rfl).mul hdθ_c1.continuous).add
      (hlam_c1.continuous.mul (hdθ_c1.continuous_deriv le_rfl))
  have hcongr : EqOn
      (fun t ↦ 2 * u t * du t - β * (deriv (deriv Z) (θ t) * dθ t * u t + deriv Z (θ t) * du t))
      (fun t ↦ deriv lam t * dθ t + lam t * deriv dθ t) (uIcc 0 T) := fun t ht ↦ by
    rw [uIcc_of_le hT] at ht
    dsimp only
    rw [hel_lam t ht, hlin t ht, hel_u t ht, optimalControlFeedback_def]; ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hprod_cont.intervalIntegrable 0 T),
    hdθT, hdθ0, mul_zero, mul_zero, sub_self]

/-- Integration by parts for the augmented first variation of $\mathcal{C}[u]$ over $[0, T]$
when $\delta\theta(0) = \delta\theta(T) = 0$. -/
theorem integral_augmentedFirstVariation_eq {T β : ℝ} (hT : 0 ≤ T)
    {Z θ lam u dθ du : ℝ → ℝ} (hZ : ContDiff ℝ 2 Z)
    (hθ : ContinuousOn θ (Icc 0 T)) (hlam : ContDiff ℝ 1 lam)
    (hu : ContinuousOn u (Icc 0 T)) (hdθ : ContDiff ℝ 1 dθ)
    (hdθ0 : dθ 0 = 0) (hdθT : dθ T = 0) (hdu : ContinuousOn du (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T,
      ((2 * u t - β * deriv Z (θ t) - lam t * Z (θ t)) * du t -
        (β * deriv (deriv Z) (θ t) + lam t * deriv Z (θ t)) * u t * dθ t +
        lam t * deriv dθ t)) =
    ∫ t in (0 : ℝ)..T,
      ((2 * u t - β * deriv Z (θ t) - lam t * Z (θ t)) * du t -
        (deriv lam t + (β * deriv (deriv Z) (θ t) + lam t * deriv Z (θ t)) * u t) * dθ t) := by
  have hZ1 : ContDiff ℝ 1 Z := hZ.of_le one_le_two
  have hZ_c : ContinuousOn (fun t ↦ Z (θ t)) (Icc 0 T) := hZ1.continuous.comp_continuousOn hθ
  have hZ'_c : ContinuousOn (fun t ↦ deriv Z (θ t)) (Icc 0 T) :=
    (hZ1.continuous_deriv le_rfl).comp_continuousOn hθ
  have hZ''_c : ContinuousOn (fun t ↦ deriv (deriv Z) (θ t)) (Icc 0 T) :=
    ((contDiff_succ_iff_deriv.mp hZ).2.2.continuous_deriv le_rfl).comp_continuousOn hθ
  have hf₂_int : IntervalIntegrable
      (fun t ↦ (2 * u t - β * deriv Z (θ t) - lam t * Z (θ t)) * du t -
        (deriv lam t + (β * deriv (deriv Z) (θ t) + lam t * deriv Z (θ t)) * u t) * dθ t)
      volume 0 T :=
    ((((continuousOn_const.mul hu).sub (continuousOn_const.mul hZ'_c)).sub
      (hlam.continuous.continuousOn.mul hZ_c)).mul hdu |>.sub
      (((hlam.continuous_deriv le_rfl).continuousOn.add
        (((continuousOn_const.mul hZ''_c).add (hlam.continuous.continuousOn.mul hZ'_c)).mul hu)).mul
        hdθ.continuous.continuousOn)).intervalIntegrable_of_Icc hT
  have hprod_deriv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ lam s * dθ s) (deriv lam t * dθ t + lam t * deriv dθ t) t := fun t _ ↦
    (hlam.differentiable one_ne_zero t).hasDerivAt.fun_mul
      (hdθ.differentiable one_ne_zero t).hasDerivAt
  have hprod_int : IntervalIntegrable (fun t ↦ deriv lam t * dθ t + lam t * deriv dθ t)
      volume 0 T :=
    (((hlam.continuous_deriv le_rfl).continuousOn.mul hdθ.continuous.continuousOn).add
      (hlam.continuous.continuousOn.mul
        (hdθ.continuous_deriv le_rfl).continuousOn)).intervalIntegrable_of_Icc hT
  have hibp : (∫ t in (0 : ℝ)..T, (deriv lam t * dθ t + lam t * deriv dθ t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hprod_int,
      hdθT, hdθ0, mul_zero, mul_zero, sub_self]
  have hsplit : (fun t ↦ (2 * u t - β * deriv Z (θ t) - lam t * Z (θ t)) * du t -
        (β * deriv (deriv Z) (θ t) + lam t * deriv Z (θ t)) * u t * dθ t + lam t * deriv dθ t) =
      fun t ↦ ((2 * u t - β * deriv Z (θ t) - lam t * Z (θ t)) * du t -
        (deriv lam t + (β * deriv (deriv Z) (θ t) + lam t * deriv Z (θ t)) * u t) * dθ t) +
        (deriv lam t * dθ t + lam t * deriv dθ t) := funext fun _ ↦ by ring
  rw [hsplit, intervalIntegral.integral_add hf₂_int hprod_int, hibp, add_zero]

private lemma contDiff_bump (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ if |t - t₀| < δ then (δ ^ 2 - (t - t₀) ^ 2) ^ 2 else 0) := by
  let p : ℝ → ℝ := fun t ↦ (δ ^ 2 - (t - t₀) ^ 2) ^ 2
  let p' : ℝ → ℝ := fun t ↦ -4 * (t - t₀) * (δ ^ 2 - (t - t₀) ^ 2)
  let b : ℝ → ℝ := fun t ↦ if |t - t₀| < δ then p t else 0
  let b' : ℝ → ℝ := fun t ↦ if |t - t₀| < δ then p' t else 0
  have hp : ∀ t, HasDerivAt p (p' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ δ ^ 2 - (s - t₀) ^ 2) (-2 * (t - t₀)) t :=
      ((hasDerivAt_const t (δ ^ 2)).fun_sub
        (((hasDerivAt_id' t).sub_const t₀).pow 2)).congr_deriv (by norm_num)
    exact (h1.pow 2).congr_deriv (by norm_num; ring)
  have hdiff_le : ∀ {s t : ℝ}, |t - t₀| = δ → |s - t₀| < δ →
      |δ ^ 2 - (s - t₀) ^ 2| ≤ 2 * δ * |s - t| := fun {s t} heq hs ↦ by
    have htsq : (t - t₀) ^ 2 = δ ^ 2 := by rw [← sq_abs, heq]
    have hsq : δ ^ 2 - (s - t₀) ^ 2 = (t - s) * ((t - t₀) + (s - t₀)) := by linarith
    have hsum : |(t - t₀) + (s - t₀)| ≤ 2 * δ := (abs_add_le _ _).trans (by linarith)
    rw [hsq, abs_mul, abs_sub_comm t s]
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq (by ring)
  have hb_deriv : ∀ t, HasDerivAt b (b' t) t := fun t ↦ by
    rcases lt_trichotomy |t - t₀| δ with hlt | heq | hgt
    · rw [show b' t = p' t from ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact (hp t).congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
          continuous_const).mem_nhds hlt) fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
    · have hnot : ¬(|t - t₀| < δ) := heq ▸ lt_irrefl δ
      rw [show b' t = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      have hpos_den : 0 < 4 * δ ^ 2 + 1 := by positivity
      filter_upwards [Metric.ball_mem_nhds t (div_pos hc hpos_den)] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      simp only [b, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sub_zero, smul_eq_mul, mul_zero,
        Real.norm_eq_abs]
      split_ifs with hs_lt
      · rw [abs_pow]
        calc |δ ^ 2 - (s - t₀) ^ 2| ^ 2 ≤ (2 * δ * |s - t|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hdiff_le heq hs_lt) 2
          _ = 4 * δ ^ 2 * |s - t| * |s - t| := by ring
          _ ≤ 4 * δ ^ 2 * (c / (4 * δ ^ 2 + 1)) * |s - t| := by gcongr
          _ ≤ c * |s - t| := mul_le_mul_of_nonneg_right
              (by rw [mul_div_assoc', div_le_iff₀ hpos_den]; nlinarith) (abs_nonneg _)
      · simp [mul_nonneg hc.le (abs_nonneg _)]
    · have hnot : ¬(|t - t₀| < δ) := not_lt_of_gt hgt
      rw [show b' t = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isOpen_lt continuous_const
          (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds hgt)
        fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hs))
  have hb'_cont : Continuous b' := by
    rw [continuous_iff_continuousAt]; intro t
    rcases lt_trichotomy |t - t₀| δ with hlt | heq | hgt
    · exact ((continuous_const.mul (continuous_id.sub continuous_const)).mul
        (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))).continuousAt.congr
        (Filter.EventuallyEq.symm (Filter.eventually_of_mem
          ((isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
            continuous_const).mem_nhds hlt) fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h))
    · have hnot : ¬(|t - t₀| < δ) := heq ▸ lt_irrefl δ
      rw [Metric.continuousAt_iff]; intro ε hε
      have hpos_den : 0 < 8 * δ ^ 2 + 1 := by positivity
      refine ⟨ε / (8 * δ ^ 2 + 1), div_pos hε hpos_den, fun {s} hs ↦ ?_⟩
      rw [Real.dist_eq] at hs ⊢
      simp only [b', ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sub_zero]
      split_ifs with hs_lt
      · have hrew : |p' s| = 4 * |s - t₀| * |δ ^ 2 - (s - t₀) ^ 2| := by
          simp only [p', abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
        calc |p' s| = 4 * |s - t₀| * |δ ^ 2 - (s - t₀) ^ 2| := hrew
          _ ≤ 4 * δ * (2 * δ * |s - t|) := by gcongr; exact hdiff_le heq hs_lt
          _ = 8 * δ ^ 2 * |s - t| := by ring
          _ < 8 * δ ^ 2 * (ε / (8 * δ ^ 2 + 1)) := mul_lt_mul_of_pos_left hs (by positivity)
          _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ hpos_den]; nlinarith
      · simpa only [abs_zero] using hε
    · exact continuousAt_const.congr (Filter.EventuallyEq.symm (Filter.eventually_of_mem
        ((isOpen_lt continuous_const
          (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds hgt)
        fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hs)))
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hb_deriv t).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  rw [show deriv b = b' from funext fun t ↦ (hb_deriv t).deriv, contDiff_zero]
  exact hb'_cont

/-- Euler--Lagrange / Pontryagin necessity theorem: any periodic phase-steering trajectory
$(\theta, u)$ with costate $\lambda \in C^1$ for which the augmented first variation vanishes for
all $C^1$ endpoint-vanishing state variations $\delta\theta$ and continuous control variations
$\delta u$ satisfies the optimal control TPBVP. -/
theorem isOptimalDesyncTPBVP_of_firstVariation_zero {T β ω : ℝ} (hT : 0 < T)
    {Z θ lam u : ℝ → ℝ} (hZ : ContDiff ℝ 2 Z) (hsteer : IsPeriodicPhaseSteering ω T Z u θ)
    (hlam : ContDiff ℝ 1 lam) (hu : ContinuousOn u (Icc 0 T))
    (hvar : ∀ dθ du : ℝ → ℝ, ContDiff ℝ 1 dθ → dθ 0 = 0 → dθ T = 0 →
      ContinuousOn du (Icc 0 T) →
      (∫ t in (0 : ℝ)..T,
        ((2 * u t - β * deriv Z (θ t) - lam t * Z (θ t)) * du t -
          (β * deriv (deriv Z) (θ t) + lam t * deriv Z (θ t)) * u t * dθ t +
          lam t * deriv dθ t)) = 0) :
    IsOptimalDesyncTPBVP β ω T Z θ lam u := by
  have hθ_cont : ContinuousOn θ (Icc 0 T) := hsteer.1.continuousOn
  have hZ1 : ContDiff ℝ 1 Z := hZ.of_le one_le_two
  have hZ_c : ContinuousOn (fun t ↦ Z (θ t)) (Icc 0 T) := hZ1.continuous.comp_continuousOn hθ_cont
  have hZ'_c : ContinuousOn (fun t ↦ deriv Z (θ t)) (Icc 0 T) :=
    (hZ1.continuous_deriv le_rfl).comp_continuousOn hθ_cont
  have hZ''_c : ContinuousOn (fun t ↦ deriv (deriv Z) (θ t)) (Icc 0 T) :=
    ((contDiff_succ_iff_deriv.mp hZ).2.2.continuous_deriv le_rfl).comp_continuousOn hθ_cont
  let r : ℝ → ℝ := fun t ↦
    deriv lam t + (β * deriv (deriv Z) (θ t) + lam t * deriv Z (θ t)) * u t
  have hvar_ibp : ∀ dθ du : ℝ → ℝ, ContDiff ℝ 1 dθ → dθ 0 = 0 → dθ T = 0 →
      ContinuousOn du (Icc 0 T) →
      (∫ t in (0 : ℝ)..T,
        ((2 * u t - β * deriv Z (θ t) - lam t * Z (θ t)) * du t - r t * dθ t)) = 0 :=
    fun dθ du hdθ hdθ0 hdθT hdu ↦ by
      rw [← integral_augmentedFirstVariation_eq hT.le hZ hθ_cont hlam hu hdθ hdθ0 hdθT hdu]
      exact hvar dθ du hdθ hdθ0 hdθT hdu
  let du_ctrl : ℝ → ℝ := fun t ↦ 2 * u t - β * deriv Z (θ t) - lam t * Z (θ t)
  have hdu_cont : ContinuousOn du_ctrl (Icc 0 T) :=
    ((continuousOn_const.mul hu).sub (continuousOn_const.mul hZ'_c)).sub
      (hlam.continuous.continuousOn.mul hZ_c)
  have hint_sq : (∫ t in (0 : ℝ)..T, (du_ctrl t) ^ 2) = 0 := by
    have hv := hvar_ibp (fun _ ↦ 0) du_ctrl contDiff_const rfl rfl hdu_cont
    rwa [intervalIntegral.integral_congr (fun t _ ↦ by dsimp only [du_ctrl]; ring :
      EqOn (fun t ↦ (2 * u t - β * deriv Z (θ t) - lam t * Z (θ t)) * du_ctrl t - r t * 0)
        (fun t ↦ (du_ctrl t) ^ 2) (uIcc 0 T))] at hv
  have hctrl : ∀ t ∈ Icc 0 T, u t = optimalControlFeedback β Z (θ t) (lam t) := fun t ht ↦ by
    have hdu0 : du_ctrl t = 0 := by
      by_contra hne
      have hpos := intervalIntegral.integral_pos hT (hdu_cont.pow 2)
        (fun _ _ ↦ sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero hne⟩
      change 0 < ∫ s in (0 : ℝ)..T, (du_ctrl s) ^ 2 at hpos; linarith
    dsimp only [du_ctrl] at hdu0; rw [optimalControlFeedback_def]; linarith
  have hstate : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt θ
        (Z (θ t) * (β * deriv Z (θ t) + lam t * Z (θ t)) / 2 + ω) (Icc 0 T) t :=
    fun t ht ↦ (hsteer.1 t ht).congr_deriv
      (by rw [phaseRHS_apply, hctrl t ht, optimalControlFeedback_def]; ring)
  have hr_orth : ∀ dθ : ℝ → ℝ, ContDiff ℝ 1 dθ → dθ 0 = 0 → dθ T = 0 →
      (∫ t in (0 : ℝ)..T, r t * dθ t) = 0 := fun dθ hdθ hdθ0 hdθT ↦ by
    have hv := hvar_ibp dθ (fun _ ↦ 0) hdθ hdθ0 hdθT continuousOn_const
    rwa [intervalIntegral.integral_congr (fun t _ ↦ by ring :
      EqOn (fun t ↦ (2 * u t - β * deriv Z (θ t) - lam t * Z (θ t)) * 0 - r t * dθ t)
        (fun t ↦ -(r t * dθ t)) (uIcc 0 T)), intervalIntegral.integral_neg, neg_eq_zero] at hv
  have hr_cont : ContinuousOn r (Icc 0 T) :=
    (hlam.continuous_deriv le_rfl).continuousOn.add
      (((continuousOn_const.mul hZ''_c).add (hlam.continuous.continuousOn.mul hZ'_c)).mul hu)
  have hr_not_pos : ∀ (s : ℝ → ℝ), ContinuousOn s (Icc 0 T) →
      (∀ dθ : ℝ → ℝ, ContDiff ℝ 1 dθ → dθ 0 = 0 → dθ T = 0 →
        (∫ t in (0 : ℝ)..T, s t * dθ t) = 0) →
      ∀ t₀ ∈ Ioo 0 T, ¬(0 < s t₀) := fun s hs_cont hs_orth t₀ ht₀ hs_pos ↦ by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
      (Ioo_mem_nhds ht₀.1 ht₀.2)
      ((hs_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)).eventually (Ioi_mem_nhds hs_pos)))
    let dθ : ℝ → ℝ := fun t ↦ if |t - t₀| < δ then (δ ^ 2 - (t - t₀) ^ 2) ^ 2 else 0
    have hdθ_c1 : ContDiff ℝ 1 dθ := contDiff_bump t₀ hδ_pos
    have hdθ0 : dθ 0 = 0 := ite_eq_right_iff.mpr fun h0 ↦ absurd
      (hδ_sub (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using h0))).1.1 (lt_irrefl 0)
    have hdθT : dθ T = 0 := ite_eq_right_iff.mpr fun hT' ↦ absurd
      (hδ_sub (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using hT'))).1.2 (lt_irrefl T)
    have hpos := intervalIntegral.integral_pos hT (hs_cont.mul hdθ_c1.continuous.continuousOn)
      (fun t _ ↦ by
        dsimp only [Pi.mul_apply, dθ]; split_ifs with ht_lt
        · exact mul_nonneg
            (hδ_sub (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using ht_lt))).2.le (sq_nonneg _)
        · rw [mul_zero])
      ⟨t₀, Ioo_subset_Icc_self ht₀, by
        dsimp only [Pi.mul_apply, dθ]; split_ifs with h0
        · simp only [sub_self, zero_pow two_ne_zero, sub_zero]
          exact mul_pos hs_pos (pow_pos (pow_pos hδ_pos 2) 2)
        · exact absurd (by simpa [sub_self, abs_zero] using hδ_pos) h0⟩
    change 0 < ∫ t in (0 : ℝ)..T, s t * dθ t at hpos
    linarith [hs_orth dθ hdθ_c1 hdθ0 hdθT]
  have hr_ioo : ∀ t₀ ∈ Ioo 0 T, r t₀ = 0 := fun t₀ ht₀ ↦ le_antisymm
    (not_lt.mp (hr_not_pos r hr_cont hr_orth t₀ ht₀))
    (by have hneg := hr_not_pos (fun t ↦ -r t) hr_cont.neg (fun dθ hdθ h0 hT' ↦ by
          simp only [neg_mul, intervalIntegral.integral_neg, hr_orth dθ hdθ h0 hT', neg_zero])
          t₀ ht₀
        linarith)
  have hr_icc : ∀ t ∈ Icc 0 T, r t = 0 := fun t ht ↦ by
    have : (nhdsWithin t (Ioo 0 T)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hT.ne ▸ ht)
    exact tendsto_nhds_unique ((hr_cont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hr_ioo s hs).symm))
  refine ⟨hstate, fun t ht ↦ ?_, hctrl, hsteer.2.1, hsteer.2.2⟩
  refine ((hlam.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt).congr_deriv ?_
  have h0 := hr_icc t ht; dsimp only [r] at h0
  rw [show deriv lam t = -(β * deriv (deriv Z) (θ t) + lam t * deriv Z (θ t)) * u t by linarith,
    hctrl t ht, optimalControlFeedback_def]; ring

private noncomputable def sinPRCRad (h θ : ℝ) : ℝ :=
  1 + sinPRC θ * deriv sinPRC θ - h * (sinPRC θ) ^ 2

private noncomputable def sinPRCSpeed (h θ : ℝ) : ℝ :=
  Real.sqrt (sinPRCRad h θ)

private noncomputable def sinPRCPeriod (h : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), (sinPRCSpeed h θ)⁻¹

private lemma sinPRC_mul_deriv_eq (θ : ℝ) :
    sinPRC θ * deriv sinPRC θ = (1 / 8 : ℝ) * Real.sin (2 * θ) := by
  rw [sinPRC_def, deriv_sinPRC, Real.sin_two_mul]; ring

private lemma abs_sinPRC_mul_deriv_le (θ : ℝ) : |sinPRC θ * deriv sinPRC θ| ≤ 1 / 8 := by
  rw [sinPRC_mul_deriv_eq, abs_mul, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * θ)) (by norm_num)).trans_eq (mul_one _)

private lemma sinPRC_sq_le (θ : ℝ) : (sinPRC θ) ^ 2 ≤ 1 / 4 := by
  rw [sinPRC_def, mul_pow, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  exact (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) (by norm_num)).trans_eq (mul_one _)

private lemma seven_eighths_le_sinPRCRad {h : ℝ} (hh : h ≤ 0) (θ : ℝ) :
    7 / 8 ≤ sinPRCRad h θ := by
  have h1 : -(1 / 8 : ℝ) ≤ sinPRC θ * deriv sinPRC θ :=
    neg_le_of_abs_le (abs_sinPRC_mul_deriv_le θ)
  have h2 : 0 ≤ -h * (sinPRC θ) ^ 2 := mul_nonneg (neg_nonneg.mpr hh) (sq_nonneg _)
  dsimp only [sinPRCRad]; linarith

private lemma half_lt_sinPRCSpeed {h : ℝ} (hh : h ≤ 0) (θ : ℝ) : 1 / 2 < sinPRCSpeed h θ := by
  have hlt : (1 / 2 : ℝ) ^ 2 < sinPRCRad h θ := by linarith [seven_eighths_le_sinPRCRad hh θ]
  simpa only [sinPRCSpeed, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
    Real.sqrt_lt_sqrt (by norm_num) hlt

private lemma sinPRCSpeed_pos {h : ℝ} (hh : h ≤ 0) (θ : ℝ) : 0 < sinPRCSpeed h θ :=
  lt_trans (by norm_num) (half_lt_sinPRCSpeed hh θ)

private lemma continuous_sinPRCSpeed (h : ℝ) : Continuous (sinPRCSpeed h) := by
  have heq : sinPRCRad h =
      fun θ ↦ 1 + (1 / 8 : ℝ) * Real.sin (2 * θ) - h * ((1 / 2 : ℝ) * Real.sin θ) ^ 2 :=
    funext fun θ ↦ by dsimp only [sinPRCRad]; rw [sinPRC_mul_deriv_eq, sinPRC_def]
  exact (heq ▸ (by fun_prop : Continuous (fun θ ↦ 1 + (1 / 8 : ℝ) * Real.sin (2 * θ) -
    h * ((1 / 2 : ℝ) * Real.sin θ) ^ 2))).sqrt

private lemma continuousOn_sinPRCPeriod : ContinuousOn sinPRCPeriod (Icc (-400 : ℝ) 0) := by
  rw [Metric.continuousOn_iff]
  intro h₁ hh₁ ε hε
  let C : ℝ := 2 * Real.pi * (2 / 7) + 1
  have hC : 0 < C := by positivity
  have hC_ge : 2 * Real.pi * (2 / 7) ≤ C := by dsimp only [C]; linarith
  refine ⟨ε / C, div_pos hε hC, fun h₂ hh₂ hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm] at hdist ⊢
  have hint : ∀ {h : ℝ}, h ≤ 0 →
      IntervalIntegrable (fun θ ↦ (sinPRCSpeed h θ)⁻¹) volume 0 (2 * Real.pi) := fun hh ↦
    ((continuous_sinPRCSpeed _).inv₀ fun θ ↦
      (sinPRCSpeed_pos hh θ).ne').intervalIntegrable 0 (2 * Real.pi)
  have hpt : ∀ θ : ℝ, |(sinPRCSpeed h₁ θ)⁻¹ - (sinPRCSpeed h₂ θ)⁻¹| ≤ (2 / 7) * |h₁ - h₂| :=
    fun θ ↦ by
      set v₁ : ℝ := sinPRCSpeed h₁ θ; set v₂ : ℝ := sinPRCSpeed h₂ θ
      have hv₁_pos : 0 < v₁ := sinPRCSpeed_pos hh₁.2 θ
      have hv₂_pos : 0 < v₂ := sinPRCSpeed_pos hh₂.2 θ
      have hv₁_sq : v₁ ^ 2 = sinPRCRad h₁ θ :=
        Real.sq_sqrt (by linarith [seven_eighths_le_sinPRCRad hh₁.2 θ])
      have hv₂_sq : v₂ ^ 2 = sinPRCRad h₂ θ :=
        Real.sq_sqrt (by linarith [seven_eighths_le_sinPRCRad hh₂.2 θ])
      have hprod_ge : 7 / 8 ≤ v₁ * v₂ :=
        (Real.le_sqrt_of_sq_le (by
          rw [mul_pow, hv₁_sq, hv₂_sq]
          nlinarith [seven_eighths_le_sinPRCRad hh₁.2 θ,
            seven_eighths_le_sinPRCRad hh₂.2 θ])).trans_eq
          (Real.sqrt_sq (mul_nonneg hv₁_pos.le hv₂_pos.le : 0 ≤ v₁ * v₂))
      have hden_ge : 7 / 8 ≤ v₁ * v₂ * (v₂ + v₁) := by
        have hsum : (1 : ℝ) ≤ v₂ + v₁ := by
          linarith [half_lt_sinPRCSpeed hh₁.2 θ, half_lt_sinPRCSpeed hh₂.2 θ]
        linarith [mul_le_mul hprod_ge hsum zero_le_one (by positivity)]
      have hdiff_eq : v₁⁻¹ - v₂⁻¹ = ((h₁ - h₂) * (sinPRC θ) ^ 2) / (v₁ * v₂ * (v₂ + v₁)) := by
        have hsub_sq : v₂ ^ 2 - v₁ ^ 2 = (h₁ - h₂) * (sinPRC θ) ^ 2 := by
          rw [hv₁_sq, hv₂_sq]; dsimp only [sinPRCRad]; ring
        have h1 : v₁ ≠ 0 := hv₁_pos.ne'; have h2 : v₂ ≠ 0 := hv₂_pos.ne'
        have h3 : v₂ + v₁ ≠ 0 := by linarith
        field_simp; linear_combination hsub_sq
      rw [hdiff_eq, abs_div, abs_mul, abs_sq, abs_of_pos (by linarith : 0 < v₁ * v₂ * (v₂ + v₁))]
      calc |h₁ - h₂| * (sinPRC θ) ^ 2 / (v₁ * v₂ * (v₂ + v₁))
          ≤ |h₁ - h₂| * (1 / 4) / (7 / 8) := by gcongr; exact sinPRC_sq_le θ
        _ = (2 / 7) * |h₁ - h₂| := by ring
  have hle_int : |sinPRCPeriod h₁ - sinPRCPeriod h₂| ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 / 7 : ℝ) * |h₁ - h₂| := by
    rw [sinPRCPeriod, sinPRCPeriod, ← intervalIntegral.integral_sub (hint hh₁.2) (hint hh₂.2),
      ← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
      (intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((hint hh₁.2).sub (hint hh₂.2)).abs intervalIntegrable_const fun θ _ ↦ by
          simpa only [Real.norm_eq_abs] using hpt θ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
  calc |sinPRCPeriod h₁ - sinPRCPeriod h₂|
      ≤ 2 * Real.pi * ((2 / 7 : ℝ) * |h₁ - h₂|) := hle_int
    _ ≤ C * |h₁ - h₂| := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC_ge (abs_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma intervalIntegral_sub_const_mul_deriv {f g F F' : ℝ → ℝ} (c ω T : ℝ)
    (hω : 0 < ω) (hT : T = 2 * Real.pi / ω) (hd : ∀ θ, HasDerivAt F (F' θ) θ)
    (hF' : Continuous F') (hper : F (2 * Real.pi) = F 0) (hg : IntervalIntegrable g volume 0 T)
    (hfg : ∀ s, f s = g s - c * F' (ω * s)) :
    (∫ s in (0 : ℝ)..T, f s) = ∫ s in (0 : ℝ)..T, g s := by
  have hintF : IntervalIntegrable (fun s ↦ F' (ω * s)) volume 0 T :=
    (hF'.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  have hzero : (∫ s in (0 : ℝ)..T, F' (ω * s)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left F' hω.ne', mul_zero,
      show ω * T = 2 * Real.pi by rw [hT, mul_div_cancel₀ _ hω.ne'],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)
        (hF'.intervalIntegrable 0 (2 * Real.pi)), hper, sub_self, smul_zero]
  rw [show f = fun s ↦ g s - c * F' (ω * s) from funext hfg,
    intervalIntegral.integral_sub hg (hintF.const_mul c),
    intervalIntegral.integral_const_mul, hzero, mul_zero, sub_zero]

private lemma two_pi_lt_sinPRCPeriod_zero : 2 * Real.pi < sinPRCPeriod 0 := by
  let x : ℝ → ℝ := fun θ ↦ (1 / 8 : ℝ) * Real.sin (2 * θ)
  let g : ℝ → ℝ := fun θ ↦ (sinPRCSpeed 0 θ)⁻¹ - (1 - x θ / 2)
  have hx_eq : ∀ θ, sinPRC θ * deriv sinPRC θ = x θ := sinPRC_mul_deriv_eq
  have hx_cont : Continuous x := by dsimp only [x]; fun_prop
  have hg_cont : Continuous g :=
    ((continuous_sinPRCSpeed 0).inv₀ fun θ ↦ (sinPRCSpeed_pos le_rfl θ).ne').sub
      (continuous_const.sub (hx_cont.div_const 2))
  have hg_nn : ∀ θ : ℝ, 0 ≤ g θ := fun θ ↦ by
    have hx_le : x θ ≤ 1 / 8 := by rw [← hx_eq θ]; exact le_of_abs_le (abs_sinPRC_mul_deriv_le θ)
    have hx_ge : -(1 / 8 : ℝ) ≤ x θ := by
      rw [← hx_eq θ]; exact neg_le_of_abs_le (abs_sinPRC_mul_deriv_le θ)
    have hprod_le : (1 - x θ / 2) ^ 2 * (1 + x θ) ≤ 1 := by
      have hid : 1 - (1 - x θ / 2) ^ 2 * (1 + x θ) = (x θ) ^ 2 * (3 - x θ) / 4 := by ring
      linarith [div_nonneg (mul_nonneg (sq_nonneg (x θ)) (by linarith : 0 ≤ 3 - x θ))
        (by norm_num : (0 : ℝ) ≤ 4)]
    have hle_sqrt : 1 - x θ / 2 ≤ (sinPRCSpeed 0 θ)⁻¹ := by
      rw [sinPRCSpeed, sinPRCRad, hx_eq θ, zero_mul, sub_zero, ← Real.sqrt_inv,
        ← Real.sqrt_sq (by linarith : 0 ≤ 1 - x θ / 2)]
      exact Real.sqrt_le_sqrt ((inv_eq_one_div (1 + x θ) ▸ le_div_iff₀ (by linarith)).mpr hprod_le)
    dsimp only [g]; linarith
  have hg_pos : 0 < g (Real.pi / 4) := by
    have hx_val : x (Real.pi / 4) = 1 / 8 := by
      dsimp only [x]
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    have hlt_sqrt : 1 - x (Real.pi / 4) / 2 < (sinPRCSpeed 0 (Real.pi / 4))⁻¹ := by
      rw [sinPRCSpeed, sinPRCRad, hx_eq (Real.pi / 4), zero_mul, sub_zero, hx_val, ← Real.sqrt_inv]
      calc 1 - (1 / 8 : ℝ) / 2 = Real.sqrt ((15 / 16 : ℝ) ^ 2) := by
            rw [Real.sqrt_sq (by norm_num)]; norm_num
        _ < Real.sqrt ((1 + 1 / 8 : ℝ)⁻¹) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [g]; linarith
  have hint_pos := intervalIntegral.integral_pos Real.two_pi_pos hg_cont.continuousOn
    (fun θ _ ↦ hg_nn θ) ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, hg_pos⟩
  have hint_inv : IntervalIntegrable (fun θ ↦ (sinPRCSpeed 0 θ)⁻¹) volume 0 (2 * Real.pi) :=
    ((continuous_sinPRCSpeed 0).inv₀ fun θ ↦
      (sinPRCSpeed_pos le_rfl θ).ne').intervalIntegrable 0 (2 * Real.pi)
  have hint_lin : IntervalIntegrable (fun θ ↦ 1 - x θ / 2) volume 0 (2 * Real.pi) :=
    (continuous_const.sub (hx_cont.div_const 2)).intervalIntegrable 0 (2 * Real.pi)
  have hlin_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - x θ / 2)) = 2 * Real.pi := by
    have hd : ∀ θ, HasDerivAt (fun s ↦ -(1 / 16 : ℝ) * Real.cos (2 * s)) (x θ) θ := fun θ ↦
      (((Real.hasDerivAt_cos (2 * θ)).scomp θ
        (((hasDerivAt_id' θ).const_mul 2).congr_deriv (mul_one 2))).const_mul
          (-(1 / 16 : ℝ))).congr_deriv (by simp only [x, smul_eq_mul]; ring)
    have hper : -(1 / 16 : ℝ) * Real.cos (2 * (2 * Real.pi)) =
        -(1 / 16 : ℝ) * Real.cos (2 * 0) := by
      rw [mul_zero, Real.cos_zero, show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_two_pi]
    rw [intervalIntegral_sub_const_mul_deriv (g := fun _ ↦ (1 : ℝ)) (1 / 2) 1 (2 * Real.pi)
        zero_lt_one (by ring) hd hx_cont hper intervalIntegrable_const
        (fun s ↦ by rw [one_mul]; ring),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  change 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), ((sinPRCSpeed 0 θ)⁻¹ - (1 - x θ / 2)) at hint_pos
  rw [intervalIntegral.integral_sub hint_inv hint_lin, hlin_int] at hint_pos
  rw [sinPRCPeriod]; linarith

private lemma sinPRCPeriod_neg_lt_two_pi : sinPRCPeriod (-400) < 2 * Real.pi := by
  have hf_cont : Continuous (fun θ ↦ (sinPRCSpeed (-400) θ)⁻¹) :=
    (continuous_sinPRCSpeed (-400)).inv₀ fun θ ↦ (sinPRCSpeed_pos (by norm_num) θ).ne'
  have hf_le_all : ∀ θ : ℝ, (sinPRCSpeed (-400) θ)⁻¹ ≤ 5 / 4 := fun θ ↦ by
    have hsp : (4 / 5 : ℝ) ≤ sinPRCSpeed (-400) θ := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      exact Real.sqrt_le_sqrt (by
        linarith [seven_eighths_le_sinPRCRad (by norm_num : (-400 : ℝ) ≤ 0) θ])
    exact (inv_anti₀ (by norm_num) hsp).trans_eq (by norm_num)
  have hf_le_mid : ∀ θ ∈ Icc (Real.pi / 6) (5 * Real.pi / 6),
      (sinPRCSpeed (-400) θ)⁻¹ ≤ 1 / 5 := fun θ hθ ↦ by
    have hsin : 1 / 2 ≤ Real.sin θ := by
      calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
        _ ≤ Real.cos |Real.pi / 2 - θ| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (by linarith [Real.pi_pos]) (abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
        _ = Real.sin θ := by rw [Real.cos_abs, Real.cos_pi_div_two_sub]
    have hprc_sq : 1 / 16 ≤ (sinPRC θ) ^ 2 := by rw [sinPRC_def, mul_pow]; nlinarith
    have hsp : (5 : ℝ) ≤ sinPRCSpeed (-400) θ := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_le_sqrt (by
        have h1 := neg_le_of_abs_le (abs_sinPRC_mul_deriv_le θ)
        dsimp only [sinPRCRad]; linarith)
    exact (inv_anti₀ (by norm_num) hsp).trans_eq (by norm_num)
  have hmono : ∀ {a b M : ℝ}, a ≤ b → (∀ θ ∈ Icc a b, (sinPRCSpeed (-400) θ)⁻¹ ≤ M) →
      (∫ θ in a..b, (sinPRCSpeed (-400) θ)⁻¹) ≤ (b - a) * M := fun {a b M} hab hle ↦ by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab (hf_cont.intervalIntegrable a b)
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ M) volume a b) hle
  have h1 := hmono (by positivity : (0 : ℝ) ≤ Real.pi / 6) fun θ _ ↦ hf_le_all θ
  have h2 := hmono (by linarith [Real.pi_pos] : Real.pi / 6 ≤ 5 * Real.pi / 6) hf_le_mid
  have h3 := hmono (by linarith [Real.pi_pos] : 5 * Real.pi / 6 ≤ 2 * Real.pi) fun θ _ ↦ hf_le_all θ
  rw [sinPRCPeriod, ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable 0 (5 * Real.pi / 6))
      (hf_cont.intervalIntegrable (5 * Real.pi / 6) (2 * Real.pi)),
    ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable 0 (Real.pi / 6))
      (hf_cont.intervalIntegrable (Real.pi / 6) (5 * Real.pi / 6))]
  linarith [Real.pi_pos]

private lemma hasDerivAt_sqrt_comp {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hx : 0 < f x) :
    HasDerivAt (fun s ↦ Real.sqrt (f s)) (f' / (2 * Real.sqrt (f x))) x := by
  have hsq : HasStrictDerivAt (fun y : ℝ ↦ y ^ 2) (2 * Real.sqrt (f x)) (Real.sqrt (f x)) := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
      hasStrictDerivAt_pow 2 (Real.sqrt (f x))
  have hev : ∀ᶠ y in nhds (f x), (Real.sqrt y) ^ 2 = y :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ Real.sq_sqrt hy.le
  exact ((hsq.of_local_left_inverse Real.continuous_sqrt.continuousAt
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hx).ne') hev).hasDerivAt.comp x hf).congr_deriv
    (by rw [div_eq_inv_mul])

/-- Exact existence and intended-domain non-vacuity of a smooth solution $(\theta, \lambda, u)$ to
the optimal desynchronization two-point boundary value problem `IsOptimalDesyncTPBVP` on `sinPRC`
with $\beta = \omega = 1$ and $T = 2\pi$, constructed via Hamiltonian quadrature and intermediate
value matching of the cycle period. -/
theorem exists_isOptimalDesyncTPBVP_sinPRC :
    ∃ θ lam u : ℝ → ℝ,
      IsOptimalDesyncTPBVP 1 1 (2 * Real.pi) sinPRC θ lam u ∧
        u 0 ≠ 0 ∧ 0 < stimulusEnergy (2 * Real.pi) u := by
  obtain ⟨hStar, hhStar_mem, hhStar_eq⟩ := intermediate_value_Icc (by norm_num : (-400 : ℝ) ≤ 0)
    continuousOn_sinPRCPeriod ⟨sinPRCPeriod_neg_lt_two_pi.le, two_pi_lt_sinPRCPeriod_zero.le⟩
  let v : ℝ → ℝ := sinPRCSpeed hStar
  have hv_pos : ∀ s, 0 < v s := fun s ↦ sinPRCSpeed_pos hhStar_mem.2 s
  have hv_le : ∀ s, v s ≤ 11 := fun s ↦
    (Real.sqrt_le_sqrt (by
      have h1 : sinPRC s * deriv sinPRC s ≤ 1 / 8 := le_of_abs_le (abs_sinPRC_mul_deriv_le s)
      have h2 : -hStar * (sinPRC s) ^ 2 ≤ 400 * (1 / 4) :=
        mul_le_mul (by linarith [hhStar_mem.1]) (sinPRC_sq_le s) (sq_nonneg _) (by norm_num)
      dsimp only [sinPRCRad]; linarith)).trans_eq (Real.sqrt_sq (by norm_num))
  have hvinv_cont : Continuous (fun s ↦ (v s)⁻¹) :=
    (continuous_sinPRCSpeed hStar).inv₀ fun s ↦ (hv_pos s).ne'
  let tOf : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, (v r)⁻¹
  have htOf_deriv : ∀ s, HasStrictDerivAt tOf (v s)⁻¹ s :=
    fun s ↦ hvinv_cont.integral_hasStrictDerivAt 0 s
  have htOf_mono : StrictMono tOf := strictMono_of_deriv_pos fun s ↦ by
    rw [(htOf_deriv s).hasDerivAt.deriv]; exact inv_pos.mpr (hv_pos s)
  have htOf_surj : Function.Surjective tOf := fun t ↦ by
    let a : ℝ := min (11 * t) 0 - 1; let b : ℝ := max (11 * t) 0 + 1
    have ha0 : a ≤ 0 := by linarith [min_le_right (11 * t) 0]
    have hb0 : 0 ≤ b := by linarith [le_max_right (11 * t) 0]
    have hinv_ge : ∀ r : ℝ, (1 / 11 : ℝ) ≤ (v r)⁻¹ := fun r ↦ by
      simpa only [one_div] using inv_anti₀ (hv_pos r) (hv_le r)
    have hta : tOf a ≤ t := by
      have hm := intervalIntegral.integral_mono_on ha0
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (1 / 11 : ℝ)) volume a 0)
        (hvinv_cont.intervalIntegrable a 0) fun r _ ↦ hinv_ge r
      rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at hm
      rw [show tOf a = -(∫ r in a..0, (v r)⁻¹) from
        intervalIntegral.integral_symm (μ := volume) a 0]
      linarith [min_le_left (11 * t) 0]
    have htb : t ≤ tOf b := by
      have hm := intervalIntegral.integral_mono_on hb0
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (1 / 11 : ℝ)) volume 0 b)
        (hvinv_cont.intervalIntegrable 0 b) fun r _ ↦ hinv_ge r
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      dsimp only [tOf]; linarith [le_max_left (11 * t) 0]
    exact (intermediate_value_Icc (ha0.trans hb0)
      (fun s _ ↦ (htOf_deriv s).hasDerivAt.continuousAt.continuousWithinAt) ⟨hta, htb⟩).imp
      fun _ h ↦ h.2
  let e : ℝ ≃o ℝ := htOf_mono.orderIsoOfSurjective tOf htOf_surj
  let θ : ℝ → ℝ := e.symm
  have hθ_cont : Continuous θ := e.symm.continuous
  have hθ_deriv : ∀ t, HasDerivAt θ (v (θ t)) t := fun t ↦
    ((htOf_deriv (θ t)).of_local_left_inverse hθ_cont.continuousAt
      (inv_ne_zero (hv_pos (θ t)).ne')
      (Filter.Eventually.of_forall fun y ↦ e.apply_symm_apply y)).hasDerivAt.congr_deriv
      (inv_inv (v (θ t)))
  have hθ0 : θ 0 = 0 := e.symm_apply_eq.mpr
    (by change (0 : ℝ) = ∫ r in (0 : ℝ)..0, (v r)⁻¹; rw [intervalIntegral.integral_same])
  have hθ2pi : θ (2 * Real.pi) = 2 * Real.pi := e.symm_apply_eq.mpr hhStar_eq.symm
  let A : ℝ → ℝ := fun s ↦ 2 * (deriv sinPRC s - hStar * sinPRC s) / (v s + 1)
  let lamOf : ℝ → ℝ := fun s ↦ -hStar - (A s) ^ 2 / 4
  let lam : ℝ → ℝ := fun t ↦ lamOf (θ t)
  let u : ℝ → ℝ := fun t ↦ A (θ t) / 2
  have hv_sq : ∀ s, (v s) ^ 2 = sinPRCRad hStar s :=
    fun s ↦ Real.sq_sqrt (by linarith [seven_eighths_le_sinPRCRad hhStar_mem.2 s])
  have hAmul : ∀ s, A s * (v s + 1) = 2 * (deriv sinPRC s - hStar * sinPRC s) := fun s ↦
    div_mul_cancel₀ _ (by linarith [hv_pos s])
  have hv_eq : ∀ s, v s = 1 + sinPRC s * A s / 2 := fun s ↦ by
    apply mul_right_cancel₀ (by linarith [hv_pos s] : v s + 1 ≠ 0)
    have hsq := hv_sq s; dsimp only [sinPRCRad] at hsq
    linear_combination hsq - (sinPRC s / 2) * hAmul s
  have hZ'_eq : ∀ s, deriv sinPRC s = A s + hStar * sinPRC s + sinPRC s * (A s) ^ 2 / 4 :=
    fun s ↦ by have hm := hAmul s; rw [hv_eq s] at hm; linarith
  have hsin_c1 : ContDiff ℝ 1 sinPRC := contDiff_sinPRC.of_le le_top
  have hsin'_c1 : ContDiff ℝ 1 (deriv sinPRC) :=
    (contDiff_succ_iff_deriv.mp (contDiff_sinPRC.of_le le_top : ContDiff ℝ 2 sinPRC)).2.2
  have hlamOf_deriv : ∀ s,
      HasDerivAt lamOf (-(A s) * (deriv (deriv sinPRC) s + lamOf s * deriv sinPRC s) /
        (2 * v s)) s := fun s ↦ by
    have hZ_d : HasDerivAt sinPRC (deriv sinPRC s) s :=
      (hsin_c1.differentiable one_ne_zero s).hasDerivAt
    have hZ'_d : HasDerivAt (deriv sinPRC) (deriv (deriv sinPRC) s) s :=
      (hsin'_c1.differentiable one_ne_zero s).hasDerivAt
    have hsq_Z : HasDerivAt (fun x ↦ (sinPRC x) ^ 2) (2 * sinPRC s * deriv sinPRC s) s := by
      simpa only [sq] using (hZ_d.fun_mul hZ_d).congr_deriv (by ring)
    let rad' : ℝ := deriv sinPRC s * deriv sinPRC s + sinPRC s * deriv (deriv sinPRC) s -
      hStar * (2 * sinPRC s * deriv sinPRC s)
    have hrad_d : HasDerivAt (sinPRCRad hStar) rad' s :=
      (((hasDerivAt_const s (1 : ℝ)).fun_add (hZ_d.fun_mul hZ'_d)).fun_sub
        (hsq_Z.const_mul hStar)).congr_deriv (by ring)
    let v' : ℝ := rad' / (2 * v s)
    have hv_d : HasDerivAt v v' s :=
      hasDerivAt_sqrt_comp hrad_d (by linarith [seven_eighths_le_sinPRCRad hhStar_mem.2 s])
    let A' : ℝ := (2 * (deriv (deriv sinPRC) s - hStar * deriv sinPRC s) * (v s + 1) -
      2 * (deriv sinPRC s - hStar * sinPRC s) * v') / (v s + 1) ^ 2
    have hA_d : HasDerivAt A A' s :=
      ((hZ'_d.fun_sub (hZ_d.const_mul hStar)).const_mul 2).fun_div (hv_d.add_const 1)
        (by linarith [hv_pos s])
    have hAsq_d : HasDerivAt (fun x ↦ (A x) ^ 2) (2 * A s * A') s := by
      simpa only [sq] using (hA_d.fun_mul hA_d).congr_deriv (by ring)
    refine ((hasDerivAt_const s (-hStar)).fun_sub (hAsq_d.div_const 4)).congr_deriv ?_
    have hv_pos_s : 0 < v s := hv_pos s
    have hden1 : (v s + 1) ^ 2 ≠ 0 := by positivity
    have hden2 : 2 * v s ≠ 0 := by positivity
    apply mul_right_cancel₀ (by positivity : 4 * v s * (v s + 1) ^ 2 ≠ 0)
    rw [show (-(A s) * (deriv (deriv sinPRC) s + lamOf s * deriv sinPRC s) / (2 * v s)) *
        (4 * v s * (v s + 1) ^ 2) =
        -2 * A s * (v s + 1) ^ 2 * (deriv (deriv sinPRC) s + lamOf s * deriv sinPRC s) by
      rw [show 4 * v s * (v s + 1) ^ 2 = (2 * v s) * (2 * (v s + 1) ^ 2) by ring, ← mul_assoc,
        div_mul_cancel₀ _ hden2]; ring]
    calc (0 - 2 * A s * A' / 4) * (4 * v s * (v s + 1) ^ 2)
        = -A s * (2 * v s) * (A' * (v s + 1) ^ 2) := by ring
      _ = -2 * A s * (v s + 1) * (2 * v s) * (deriv (deriv sinPRC) s - hStar * deriv sinPRC s) +
            2 * A s * (deriv sinPRC s - hStar * sinPRC s) * (v' * (2 * v s)) := by
          rw [div_mul_cancel₀ _ hden1]; ring
      _ = -2 * A s * (v s + 1) ^ 2 * (deriv (deriv sinPRC) s + lamOf s * deriv sinPRC s) := by
          rw [div_mul_cancel₀ _ hden2]; dsimp only [rad', lamOf]; rw [hv_eq s, hZ'_eq s]; ring
  have hv0_val : v 0 = 1 := by simp [v, sinPRCSpeed, sinPRCRad, sinPRC_zero]
  have hu0 : u 0 = 1 / 4 := by
    simp [u, A, hθ0, hv0_val, deriv_sinPRC, sinPRC_zero]; norm_num
  have hA_cont : Continuous A :=
    (continuous_const.mul ((hsin'_c1.continuous).sub
      (continuous_const.mul hsin_c1.continuous))).div
      ((continuous_sinPRCSpeed hStar).add continuous_const) fun s ↦ by linarith [hv_pos s]
  refine ⟨θ, lam, u, ⟨?_, ?_, ?_, hθ0, hθ2pi⟩, by rw [hu0]; norm_num, ?_⟩
  · intro t _
    exact (hθ_deriv t).hasDerivWithinAt.congr_deriv
      (by rw [hv_eq (θ t), hZ'_eq (θ t)]; dsimp only [lam, lamOf]; ring)
  · intro t _
    refine ((hlamOf_deriv (θ t)).scomp t (hθ_deriv t)).hasDerivWithinAt.congr_deriv ?_
    have hv0 : v (θ t) ≠ 0 := (hv_pos (θ t)).ne'
    rw [smul_eq_mul]; dsimp only [lam]; rw [hZ'_eq (θ t)]; dsimp only [lamOf]; field_simp; ring
  · intro t _
    rw [optimalControlFeedback_def, hZ'_eq (θ t)]; dsimp only [u, lam, lamOf]; ring
  · exact intervalIntegral.integral_pos Real.two_pi_pos
      (((hA_cont.comp hθ_cont).div_const 2).pow 2).continuousOn (fun _ _ ↦ sq_nonneg _)
      ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, by rw [hu0]; norm_num⟩

/-! ### 3. Analytical PRC Approximations and Constant-c Invariance -/

/-- First analytical approximation $\tilde{u}_1^*(t) = \frac{\beta}{2} Z'(\omega t)$ to the optimal
desynchronization stimulus. -/
noncomputable def approxControlOne (β ω : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  (β / 2) * deriv Z (ω * t)

theorem approxControlOne_def (β ω : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    approxControlOne β ω Z t = (β / 2) * deriv Z (ω * t) := rfl

@[simp, grind =]
theorem approxControlOne_apply (β ω : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    approxControlOne β ω Z t = (β / 2) * deriv Z (ω * t) := rfl

/-- Leading-order approximate costate $\lambda_c(t) = -\frac{\beta^2}{4\omega} [Z'(\omega t)]^2 + c$
with arbitrary integration constant $c \in \mathbb{R}$. -/
noncomputable def approxAdjointWithConst (β ω c : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(β ^ 2 / (4 * ω)) * (deriv Z (ω * t)) ^ 2 + c

theorem approxAdjointWithConst_def (β ω c : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    approxAdjointWithConst β ω c Z t = -(β ^ 2 / (4 * ω)) * (deriv Z (ω * t)) ^ 2 + c := rfl

@[simp, grind =]
theorem approxAdjointWithConst_apply (β ω c : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    approxAdjointWithConst β ω c Z t = -(β ^ 2 / (4 * ω)) * (deriv Z (ω * t)) ^ 2 + c := rfl

/-- For $\omega \ne 0$ and a $C^2$ PRC $Z$, $\lambda_c(t) = -\frac{\beta^2}{4\omega}[Z'(\omega t)]^2
+ c$ solves the leading-order costate ODE
$\dot{\lambda}_c(t) = -\frac{\beta^2}{2} Z'(\omega t) Z''(\omega t)$. -/
theorem hasDerivAt_approxAdjointWithConst {β ω c : ℝ} (hω : ω ≠ 0) {Z : ℝ → ℝ}
    (hZ : ContDiff ℝ 2 Z) (t : ℝ) :
    HasDerivAt (approxAdjointWithConst β ω c Z)
      (-(β ^ 2 / 2) * deriv Z (ω * t) * deriv (deriv Z) (ω * t)) t := by
  have hd1 : HasDerivAt (fun s ↦ deriv Z (ω * s)) (deriv (deriv Z) (ω * t) * ω) t :=
    ((((contDiff_succ_iff_deriv.mp hZ).2.2.differentiable one_ne_zero
      (ω * t)).hasDerivAt).scomp t
      (((hasDerivAt_id' t).const_mul ω).congr_deriv (mul_one ω))).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have hd2 : HasDerivAt (fun s ↦ (deriv Z (ω * s)) ^ 2)
      (2 * deriv Z (ω * t) * (deriv (deriv Z) (ω * t) * ω)) t := by
    simpa only [sq] using (hd1.fun_mul hd1).congr_deriv (by ring)
  refine ((hd2.const_mul (-(β ^ 2 / (4 * ω)))).add_const c).congr_deriv ?_
  field_simp [hω]; ring

/-- Approximate control $u_c(t) = \frac{\beta}{2} Z'(\omega t) - \frac{\beta^2}{8\omega}
[Z'(\omega t)]^2 Z(\omega t) + \frac{c}{2} Z(\omega t)$ induced by $\lambda_c(t)$ at
$\theta(t) \approx \omega t$. -/
noncomputable def approxControlWithConst (β ω c : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  (β / 2) * deriv Z (ω * t) - (β ^ 2 / (8 * ω)) * (deriv Z (ω * t)) ^ 2 * Z (ω * t) +
    (c / 2) * Z (ω * t)

theorem approxControlWithConst_def (β ω c : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    approxControlWithConst β ω c Z t =
      (β / 2) * deriv Z (ω * t) - (β ^ 2 / (8 * ω)) * (deriv Z (ω * t)) ^ 2 * Z (ω * t) +
        (c / 2) * Z (ω * t) := rfl

@[simp, grind =]
theorem approxControlWithConst_apply (β ω c : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    approxControlWithConst β ω c Z t =
      (β / 2) * deriv Z (ω * t) - (β ^ 2 / (8 * ω)) * (deriv Z (ω * t)) ^ 2 * Z (ω * t) +
        (c / 2) * Z (ω * t) := rfl

/-- Exact evaluation of `optimalControlFeedback` at $\theta = \omega t$ and
$\lambda = \lambda_c(t)$. -/
theorem approxControlWithConst_eq_optimalControlFeedback (β ω c : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    approxControlWithConst β ω c Z t =
      optimalControlFeedback β Z (ω * t) (approxAdjointWithConst β ω c Z t) := by
  simp only [approxControlWithConst_def, optimalControlFeedback_def, approxAdjointWithConst_def]
  ring

/-- Vanishing period integral $\int_0^T Z'(\omega s) Z(\omega s)\,ds = \frac{1}{2\omega}
([Z(2\pi)]^2 - [Z(0)]^2) = 0$ for any $2\pi$-periodic $C^1$ PRC $Z$ with $\omega T = 2\pi$
($\omega \ne 0$). -/
theorem integral_deriv_mul_self_eq_zero_of_periodic {ω T : ℝ} (hω : ω ≠ 0)
    (hωT : ω * T = 2 * Real.pi) {Z : ℝ → ℝ} (hZ : ContDiff ℝ 1 Z)
    (hper : Function.Periodic Z (2 * Real.pi)) :
    (∫ s in (0 : ℝ)..T, deriv Z (ω * s) * Z (ω * s)) = 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun x ↦ (Z (ω * x)) ^ 2 / (2 * ω)) (deriv Z (ω * s) * Z (ω * s)) s :=
    fun s _ ↦ by
      have hZs : HasDerivAt (fun x ↦ Z (ω * x)) (deriv Z (ω * s) * ω) s :=
        (((hZ.differentiable one_ne_zero (ω * s)).hasDerivAt).scomp s
          (((hasDerivAt_id' s).const_mul ω).congr_deriv (mul_one ω))).congr_deriv
          (by rw [smul_eq_mul, mul_comm])
      have hsq : HasDerivAt (fun x ↦ (Z (ω * x)) ^ 2)
          (2 * Z (ω * s) * (deriv Z (ω * s) * ω)) s := by
        simpa only [sq] using (hZs.fun_mul hZs).congr_deriv (by ring)
      refine (hsq.div_const (2 * ω)).congr_deriv ?_
      field_simp [hω]
  have hint : IntervalIntegrable (fun s ↦ deriv Z (ω * s) * Z (ω * s)) volume 0 T :=
    (((hZ.continuous_deriv le_rfl).comp (continuous_const.mul continuous_id)).mul
      (hZ.continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hωT, mul_zero,
    show Z (2 * Real.pi) = Z 0 by simpa only [zero_add] using hper 0, sub_self]

/-- Invariance of the approximate finite-time Lyapunov exponent under the costate integration
constant $c$: for any $2\pi$-periodic $C^1$ PRC $Z$, $\omega \ne 0$, and $\omega T = 2\pi$,
$\Lambda_{\mathrm{approx}}(c) = \Lambda_{\mathrm{approx}}(0)$ for all $c \in \mathbb{R}$,
justifying the choice $c = 0$. -/
theorem finiteTimeLyapunovExp_approxControlWithConst_eq (β ω c : ℝ) {T : ℝ} (hω : ω ≠ 0)
    (hωT : ω * T = 2 * Real.pi) {Z : ℝ → ℝ} (hZ : ContDiff ℝ 1 Z)
    (hper : Function.Periodic Z (2 * Real.pi)) :
    finiteTimeLyapunovExp T Z (fun s ↦ ω * s) (approxControlWithConst β ω c Z) =
      finiteTimeLyapunovExp T Z (fun s ↦ ω * s) (approxControlWithConst β ω 0 Z) := by
  have hsplit : (fun s ↦ deriv Z (ω * s) * approxControlWithConst β ω c Z s) =
      fun s ↦ deriv Z (ω * s) * approxControlWithConst β ω 0 Z s +
        (c / 2) * (deriv Z (ω * s) * Z (ω * s)) := funext fun s ↦ by
    simp only [approxControlWithConst_apply]; ring
  have hZ' : Continuous (fun s ↦ deriv Z (ω * s)) :=
    (hZ.continuous_deriv le_rfl).comp (continuous_const.mul continuous_id)
  have hint1 : IntervalIntegrable
      (fun s ↦ deriv Z (ω * s) * approxControlWithConst β ω 0 Z s) volume 0 T := by
    simp only [approxControlWithConst_apply]; exact (hZ'.mul (by fun_prop)).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun s ↦ (c / 2) * (deriv Z (ω * s) * Z (ω * s))) volume 0 T :=
    ((hZ'.mul (hZ.continuous.comp (continuous_const.mul continuous_id))).const_mul
      (c / 2)).intervalIntegrable 0 T
  rw [finiteTimeLyapunovExp_def, finiteTimeLyapunovExp_def, hsplit,
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    integral_deriv_mul_self_eq_zero_of_periodic hω hωT hZ hper, mul_zero, add_zero]

/-- Second-order approximate costate $\tilde{\lambda}_2(t) = -\frac{\beta^2}{4\omega}
[Z'(\omega t)]^2$ obtained by setting $c = 0$. -/
noncomputable def approxAdjointTwo (β ω : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(β ^ 2 / (4 * ω)) * (deriv Z (ω * t)) ^ 2

theorem approxAdjointTwo_def (β ω : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    approxAdjointTwo β ω Z t = -(β ^ 2 / (4 * ω)) * (deriv Z (ω * t)) ^ 2 := rfl

/-- Second analytical approximation $\tilde{u}_2^*(t) = \frac{\beta}{2} Z'(\omega t) -
\frac{\beta^2}{8\omega} [Z'(\omega t)]^2 Z(\omega t)$ to the optimal desynchronization stimulus. -/
noncomputable def approxControlTwo (β ω : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  (β / 2) * deriv Z (ω * t) - (β ^ 2 / (8 * ω)) * (deriv Z (ω * t)) ^ 2 * Z (ω * t)

theorem approxControlTwo_def (β ω : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    approxControlTwo β ω Z t =
      (β / 2) * deriv Z (ω * t) - (β ^ 2 / (8 * ω)) * (deriv Z (ω * t)) ^ 2 * Z (ω * t) := rfl

@[simp, grind =]
theorem approxControlTwo_apply (β ω : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    approxControlTwo β ω Z t =
      (β / 2) * deriv Z (ω * t) - (β ^ 2 / (8 * ω)) * (deriv Z (ω * t)) ^ 2 * Z (ω * t) := rfl

/-- Setting $c = 0$ in `approxControlWithConst` yields `approxControlTwo`. -/
theorem approxControlWithConst_zero (β ω : ℝ) (Z : ℝ → ℝ) :
    approxControlWithConst β ω 0 Z = approxControlTwo β ω Z := by
  funext t; simp

/-- Exact evaluation of `optimalControlFeedback` at $\theta = \omega t$ and
$\lambda = \tilde{\lambda}_2(t)$. -/
theorem approxControlTwo_eq_optimalControlFeedback (β ω : ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    approxControlTwo β ω Z t =
      optimalControlFeedback β Z (ω * t) (approxAdjointTwo β ω Z t) := by
  simp only [approxControlTwo_def, optimalControlFeedback_def, approxAdjointTwo_def]; ring

/-- Explicit closed-form formula for $\tilde{u}_1^*(t)$ on the sinusoidal PRC
$Z_{\sin}(\theta) = 0.5\sin\theta$. -/
theorem approxControlOne_sinPRC (β ω t : ℝ) :
    approxControlOne β ω sinPRC t = (β / 4) * Real.cos (ω * t) := by
  simp only [approxControlOne_apply, deriv_sinPRC]; ring

/-- Explicit closed-form formula for $\tilde{u}_2^*(t)$ on the sinusoidal PRC
$Z_{\sin}(\theta) = 0.5\sin\theta$. -/
theorem approxControlTwo_sinPRC (β ω t : ℝ) :
    approxControlTwo β ω sinPRC t =
      (β / 4) * Real.cos (ω * t) -
        (β ^ 2 / (64 * ω)) * (Real.cos (ω * t)) ^ 2 * Real.sin (ω * t) := by
  simp only [approxControlTwo_apply, deriv_sinPRC, sinPRC_def]; ring

/-- Explicit closed-form formula for $\tilde{u}_1^*(t)$ on the SNIPER PRC
$Z_{\mathrm{sniper}}(\theta) = 0.3(1 - \cos\theta)$. -/
theorem approxControlOne_sniperPRC (β ω t : ℝ) :
    approxControlOne β ω sniperPRC t = (3 * β / 20) * Real.sin (ω * t) := by
  simp only [approxControlOne_apply, deriv_sniperPRC]; ring

/-- Explicit closed-form formula for $\tilde{u}_2^*(t)$ on the SNIPER PRC
$Z_{\mathrm{sniper}}(\theta) = 0.3(1 - \cos\theta)$. -/
theorem approxControlTwo_sniperPRC (β ω t : ℝ) :
    approxControlTwo β ω sniperPRC t =
      (3 * β / 20) * Real.sin (ω * t) -
        (27 * β ^ 2 / (8000 * ω)) * (Real.sin (ω * t)) ^ 2 * (1 - Real.cos (ω * t)) := by
  simp only [approxControlTwo_apply, deriv_sniperPRC, sniperPRC_def]; ring

private lemma integral_cos_sq_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2) = Real.pi := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ x / 2 + Real.sin x * Real.cos x / 2) ((Real.cos θ) ^ 2) θ :=
    fun θ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ :=
        ((hasDerivAt_id' θ).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x ↦ Real.sin x * Real.cos x / 2)
          ((Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) / 2) θ :=
        ((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_cos θ)).div_const 2
      refine (h1.fun_add h2).congr_deriv ?_
      have hcs := Real.cos_sq_add_sin_sq θ
      linarith [show (Real.cos θ) ^ 2 = Real.cos θ * Real.cos θ by ring,
        show (Real.sin θ) ^ 2 = Real.sin θ * Real.sin θ by ring]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  simp only [Real.sin_two_pi, zero_mul, zero_div, add_zero, Real.sin_zero, sub_zero]; ring

/-- Closed-form approximate finite-time Lyapunov exponent
$\Lambda(\tilde{u}_1^*) = \frac{\beta}{16}$ for the sinusoidal PRC
$Z_{\sin}(\theta) = 0.5\sin\theta$ over one period $T = 2\pi / \omega$ ($\omega > 0$). -/
theorem finiteTimeLyapunovExp_approxControlOne_sinPRC {β ω T : ℝ} (hω : 0 < ω)
    (hT : T = 2 * Real.pi / ω) :
    finiteTimeLyapunovExp T sinPRC (fun s ↦ ω * s) (approxControlOne β ω sinPRC) = β / 16 := by
  have hωT : ω * T = 2 * Real.pi := by rw [hT, mul_div_cancel₀ _ hω.ne']
  have hfun : (fun s ↦ deriv sinPRC (ω * s) * approxControlOne β ω sinPRC s) =
      fun s ↦ (β / 8) * (Real.cos (ω * s)) ^ 2 := funext fun s ↦ by
    simp only [approxControlOne_apply, deriv_sinPRC]; ring
  rw [finiteTimeLyapunovExp_def, hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun θ : ℝ ↦ (Real.cos θ) ^ 2) hω.ne',
    mul_zero, hωT, integral_cos_sq_two_pi, smul_eq_mul, hT]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

/-- Closed-form approximate finite-time Lyapunov exponent
$\Lambda(\tilde{u}_2^*) = \frac{\beta}{16}$ for the sinusoidal PRC
$Z_{\sin}(\theta) = 0.5\sin\theta$ over one period $T = 2\pi / \omega$ ($\omega > 0$). -/
theorem finiteTimeLyapunovExp_approxControlTwo_sinPRC {β ω T : ℝ} (hω : 0 < ω)
    (hT : T = 2 * Real.pi / ω) :
    finiteTimeLyapunovExp T sinPRC (fun s ↦ ω * s) (approxControlTwo β ω sinPRC) = β / 16 := by
  have hd : ∀ θ, HasDerivAt (fun x ↦ -(Real.cos x) ^ 4 / 4)
      ((Real.cos θ) ^ 3 * Real.sin θ) θ :=
    fun θ ↦ (((Real.hasDerivAt_cos θ).pow 4).neg.div_const 4).congr_deriv (by norm_num; ring)
  have hint1 : IntervalIntegrable
      (fun s ↦ deriv sinPRC (ω * s) * approxControlOne β ω sinPRC s) volume 0 T := by
    simp only [approxControlOne_apply, deriv_sinPRC]
    exact Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [finiteTimeLyapunovExp_def, intervalIntegral_sub_const_mul_deriv (β ^ 2 / (128 * ω)) ω T
      hω hT hd (by fun_prop) (by simp only [Real.cos_two_pi, Real.cos_zero]) hint1 (fun s ↦ by
        simp only [approxControlTwo_apply, approxControlOne_apply, deriv_sinPRC, sinPRC_def]
        ring),
    ← finiteTimeLyapunovExp_def, finiteTimeLyapunovExp_approxControlOne_sinPRC hω hT]

/-- Closed-form approximate finite-time Lyapunov exponent
$\Lambda(\tilde{u}_1^*) = \frac{9\beta}{400}$ for the SNIPER PRC
$Z_{\mathrm{sniper}}(\theta) = 0.3(1 - \cos\theta)$ over one period $T = 2\pi / \omega$
($\omega > 0$). -/
theorem finiteTimeLyapunovExp_approxControlOne_sniperPRC {β ω T : ℝ} (hω : 0 < ω)
    (hT : T = 2 * Real.pi / ω) :
    finiteTimeLyapunovExp T sniperPRC (fun s ↦ ω * s) (approxControlOne β ω sniperPRC) =
      9 * β / 400 := by
  have hωT : ω * T = 2 * Real.pi := by rw [hT, mul_div_cancel₀ _ hω.ne']
  have hsin_sq : (∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.sin θ) ^ 2) = Real.pi := by
    rw [show (fun θ : ℝ ↦ (Real.sin θ) ^ 2) = fun θ ↦ (1 : ℝ) - (Real.cos θ) ^ 2 from
        funext fun θ ↦ Real.sin_sq θ,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, integral_cos_sq_two_pi]
    ring
  have hfun : (fun s ↦ deriv sniperPRC (ω * s) * approxControlOne β ω sniperPRC s) =
      fun s ↦ (9 * β / 200) * (Real.sin (ω * s)) ^ 2 := funext fun s ↦ by
    simp only [approxControlOne_apply, deriv_sniperPRC]; ring
  rw [finiteTimeLyapunovExp_def, hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun θ : ℝ ↦ (Real.sin θ) ^ 2) hω.ne',
    mul_zero, hωT, hsin_sq, smul_eq_mul, hT]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

/-- Closed-form approximate finite-time Lyapunov exponent
$\Lambda(\tilde{u}_2^*) = \frac{9\beta}{400}$ for the SNIPER PRC
$Z_{\mathrm{sniper}}(\theta) = 0.3(1 - \cos\theta)$ over one period $T = 2\pi / \omega$
($\omega > 0$). -/
theorem finiteTimeLyapunovExp_approxControlTwo_sniperPRC {β ω T : ℝ} (hω : 0 < ω)
    (hT : T = 2 * Real.pi / ω) :
    finiteTimeLyapunovExp T sniperPRC (fun s ↦ ω * s) (approxControlTwo β ω sniperPRC) =
      9 * β / 400 := by
  have hd : ∀ θ, HasDerivAt
      (fun x ↦ -Real.cos x + (Real.cos x) ^ 3 / 3 - (Real.sin x) ^ 4 / 4)
      ((Real.sin θ) ^ 3 * (1 - Real.cos θ)) θ := fun θ ↦ by
    refine (((Real.hasDerivAt_cos θ).neg.fun_add
      (((Real.hasDerivAt_cos θ).pow 3).div_const 3)).fun_sub
      (((Real.hasDerivAt_sin θ).pow 4).div_const 4)).congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq θ
    rw [show (Real.sin θ) ^ 3 = Real.sin θ * (Real.sin θ) ^ 2 by ring,
      show (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 by linarith]
    norm_num; ring
  have hint1 : IntervalIntegrable
      (fun s ↦ deriv sniperPRC (ω * s) * approxControlOne β ω sniperPRC s) volume 0 T := by
    simp only [approxControlOne_apply, deriv_sniperPRC]
    exact Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [finiteTimeLyapunovExp_def,
    intervalIntegral_sub_const_mul_deriv (81 * β ^ 2 / (80000 * ω)) ω T hω hT hd (by fun_prop)
      (by simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]) hint1
      (fun s ↦ by
        simp only [approxControlTwo_apply, approxControlOne_apply, deriv_sniperPRC, sniperPRC_def]
        ring),
    ← finiteTimeLyapunovExp_def, finiteTimeLyapunovExp_approxControlOne_sniperPRC hω hT]

/-! ### 4. Energy-Matching Rescaling -/

/-- Energy-rescaled approximation
$u_i^*(t) = \tilde{u}_i^*(t) \sqrt{\int_0^T [u^*(t)]^2\,dt / \int_0^T [\tilde{u}_i^*(t)]^2\,dt}$
normalizing an approximate stimulus $\tilde{u}_i^*$ to match the reference stimulus energy
$\int_0^T [u^*(t)]^2\,dt$. -/
noncomputable def energyMatchedControl (T : ℝ) (uOpt uApprox : ℝ → ℝ) (t : ℝ) : ℝ :=
  uApprox t * Real.sqrt (stimulusEnergy T uOpt / stimulusEnergy T uApprox)

theorem energyMatchedControl_def (T : ℝ) (uOpt uApprox : ℝ → ℝ) (t : ℝ) :
    energyMatchedControl T uOpt uApprox t =
      uApprox t * Real.sqrt (stimulusEnergy T uOpt / stimulusEnergy T uApprox) := rfl

@[simp, grind =]
theorem energyMatchedControl_apply (T : ℝ) (uOpt uApprox : ℝ → ℝ) (t : ℝ) :
    energyMatchedControl T uOpt uApprox t =
      uApprox t * Real.sqrt (stimulusEnergy T uOpt / stimulusEnergy T uApprox) := rfl

/-- Energy-matching identity: whenever $\int_0^T [u^*(t)]^2\,dt \ge 0$ and
$\int_0^T [\tilde{u}_i^*(t)]^2\,dt > 0$, the rescaled control $u_i^*(t)$ uses the exact same
single-cycle energy as $u^*(t)$. -/
theorem stimulusEnergy_energyMatchedControl {T : ℝ} {uOpt uApprox : ℝ → ℝ}
    (hOpt : 0 ≤ stimulusEnergy T uOpt) (hApprox : 0 < stimulusEnergy T uApprox) :
    stimulusEnergy T (energyMatchedControl T uOpt uApprox) = stimulusEnergy T uOpt := by
  let r : ℝ := Real.sqrt (stimulusEnergy T uOpt / stimulusEnergy T uApprox)
  have hfun : energyMatchedControl T uOpt uApprox = fun t ↦ r * uApprox t := funext fun t ↦ by
    simp only [energyMatchedControl_apply, r, mul_comm]
  rw [hfun, stimulusEnergy_smul]
  have hr2 : r ^ 2 = stimulusEnergy T uOpt / stimulusEnergy T uApprox :=
    Real.sq_sqrt (div_nonneg hOpt hApprox.le)
  rw [hr2, div_mul_cancel₀ _ hApprox.ne']

/-- Equal-energy comparison property across both approximations $u_1^*(t)$ and $u_2^*(t)$:
$\int_0^T [u^*(t)]^2\,dt = \int_0^T [u_1^*(t)]^2\,dt = \int_0^T [u_2^*(t)]^2\,dt$. -/
theorem stimulusEnergy_energyMatchedControl_one_eq_two {T : ℝ} {uOpt uApprox₁ uApprox₂ : ℝ → ℝ}
    (hOpt : 0 ≤ stimulusEnergy T uOpt) (hA₁ : 0 < stimulusEnergy T uApprox₁)
    (hA₂ : 0 < stimulusEnergy T uApprox₂) :
    stimulusEnergy T (energyMatchedControl T uOpt uApprox₁) =
        stimulusEnergy T (energyMatchedControl T uOpt uApprox₂) ∧
      stimulusEnergy T (energyMatchedControl T uOpt uApprox₁) = stimulusEnergy T uOpt := by
  have h1 := stimulusEnergy_energyMatchedControl hOpt hA₁
  have h2 := stimulusEnergy_energyMatchedControl hOpt hA₂
  exact ⟨h1.trans h2.symm, h1⟩

private lemma periodic_shift_mem_Icc {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi))
    (x : ℝ) : ∃ y ∈ Icc 0 (2 * Real.pi), f y = f x := by
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  have hk_le : (k : ℝ) * (2 * Real.pi) ≤ x :=
    (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
  have hk_lt : x < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
  exact ⟨x - (k : ℝ) * (2 * Real.pi), ⟨by linarith, by linarith⟩,
    by simpa only [zsmul_eq_mul] using hper.sub_int_mul_eq (x := x) k⟩

private lemma exists_deriv_ne_zero_in_Icc {Z : ℝ → ℝ} (hZ : ContDiff ℝ 1 Z)
    (hper : Function.Periodic Z (2 * Real.pi)) (hne : ∃ θ₁ θ₂, Z θ₁ ≠ Z θ₂) :
    ∃ θ₁ ∈ Icc 0 (2 * Real.pi), deriv Z θ₁ ≠ 0 := by
  have hderiv_ne : ∃ θ₀, deriv Z θ₀ ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hne with ⟨θ₁, θ₂, h12⟩
    have hnorm : ‖Z θ₁ - Z θ₂‖ ≤ 0 * ‖θ₁ - θ₂‖ :=
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hZ.differentiable one_ne_zero z)
        (fun z _ ↦ by simp [hall z]) (mem_univ θ₂) (mem_univ θ₁)
    exact h12 (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm)))
  rcases hderiv_ne with ⟨θ₀, hθ₀⟩
  obtain ⟨θ₁, hθ₁_mem, hshift⟩ := periodic_shift_mem_Icc (periodic_deriv_of_periodic hper) θ₀
  exact ⟨θ₁, hθ₁_mem, hshift ▸ hθ₀⟩

private lemma integral_sq_pos_of_ne_zero {T t₀ : ℝ} (hT : 0 < T) (ht₀ : t₀ ∈ Icc 0 T)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f t₀ ≠ 0) :
    0 < ∫ t in (0 : ℝ)..T, (f t) ^ 2 :=
  intervalIntegral.integral_pos hT (hf.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _)
    ⟨t₀, ht₀, sq_pos_of_ne_zero hf0⟩

/-- Non-degeneracy of the first approximation energy: for any non-constant $2\pi$-periodic $C^1$
PRC $Z$, nonzero weight $\beta \ne 0$, positive frequency $\omega > 0$, and period
$T = 2\pi / \omega$, the single-cycle energy $\int_0^T [\tilde{u}_1^*(t)]^2\,dt$ is strictly
positive. -/
theorem stimulusEnergy_approxControlOne_pos {β ω T : ℝ} (hβ : β ≠ 0) (hω : 0 < ω)
    (hT : T = 2 * Real.pi / ω) {Z : ℝ → ℝ} (hZ : ContDiff ℝ 1 Z)
    (hper : Function.Periodic Z (2 * Real.pi)) (hne : ∃ θ₁ θ₂, Z θ₁ ≠ Z θ₂) :
    0 < stimulusEnergy T (approxControlOne β ω Z) := by
  have hT_pos : 0 < T := by rw [hT]; exact div_pos Real.two_pi_pos hω
  have hωT : ω * T = 2 * Real.pi := by rw [hT]; exact mul_div_cancel₀ _ hω.ne'
  obtain ⟨θ₁, hθ₁_mem, hθ₁_ne⟩ := exists_deriv_ne_zero_in_Icc hZ hper hne
  refine integral_sq_pos_of_ne_zero hT_pos
    ⟨div_nonneg hθ₁_mem.1 hω.le, by rw [div_le_iff₀ hω, mul_comm, hωT]; exact hθ₁_mem.2⟩
    (continuous_const.mul ((hZ.continuous_deriv le_rfl).comp (continuous_const.mul continuous_id)))
    ?_
  rw [approxControlOne_apply, mul_div_cancel₀ θ₁ hω.ne']
  exact mul_ne_zero (div_ne_zero hβ two_ne_zero) hθ₁_ne

/-- Non-degeneracy of the second approximation energy: for any non-constant $2\pi$-periodic $C^1$
PRC $Z$, nonzero weight $\beta \ne 0$, positive frequency $\omega > 0$, and period
$T = 2\pi / \omega$, the single-cycle energy $\int_0^T [\tilde{u}_2^*(t)]^2\,dt$ is strictly
positive. -/
theorem stimulusEnergy_approxControlTwo_pos {β ω T : ℝ} (hβ : β ≠ 0) (hω : 0 < ω)
    (hT : T = 2 * Real.pi / ω) {Z : ℝ → ℝ} (hZ : ContDiff ℝ 1 Z)
    (hper : Function.Periodic Z (2 * Real.pi)) (hne : ∃ θ₁ θ₂, Z θ₁ ≠ Z θ₂) :
    0 < stimulusEnergy T (approxControlTwo β ω Z) := by
  have hT_pos : 0 < T := by rw [hT]; exact div_pos Real.two_pi_pos hω
  have hωT : ω * T = 2 * Real.pi := by rw [hT]; exact mul_div_cancel₀ _ hω.ne'
  have hZ'_cont : Continuous (deriv Z) := hZ.continuous_deriv le_rfl
  have hu_cont : Continuous (approxControlTwo β ω Z) :=
    (continuous_const.mul (hZ'_cont.comp (continuous_const.mul continuous_id))).sub
      ((continuous_const.mul ((hZ'_cont.comp (continuous_const.mul continuous_id)).pow 2)).mul
        (hZ.continuous.comp (continuous_const.mul continuous_id)))
  by_contra hnot_pos
  have hzero_icc : ∀ t ∈ Icc 0 T, approxControlTwo β ω Z t = 0 := fun t ht ↦ by
    by_contra hne_t
    exact hnot_pos (integral_sq_pos_of_ne_zero hT_pos ht hu_cont hne_t)
  let g : ℝ → ℝ := fun θ ↦ deriv Z θ * Z θ
  have hdisj : ∀ θ ∈ Icc 0 (2 * Real.pi), deriv Z θ = 0 ∨ g θ = 4 * ω / β := fun θ hθ ↦ by
    have hut := hzero_icc (θ / ω)
      ⟨div_nonneg hθ.1 hω.le, by rw [div_le_iff₀ hω, mul_comm, hωT]; exact hθ.2⟩
    rw [approxControlTwo_apply, mul_div_cancel₀ θ hω.ne'] at hut
    by_cases hd0 : deriv Z θ = 0
    · exact .inl hd0
    · refine .inr ?_
      have hmul : deriv Z θ * (β / 2 - (β ^ 2 / (8 * ω)) * g θ) = 0 := by
        dsimp only [g]; linear_combination hut
      have hsub := (mul_eq_zero.mp hmul).resolve_left hd0
      apply mul_left_cancel₀ (by positivity : β ^ 2 / (8 * ω) ≠ 0)
      rw [show (β ^ 2 / (8 * ω)) * (4 * ω / β) = β / 2 by field_simp; ring]; linarith
  obtain ⟨θ₁, hθ₁_mem, hθ₁_ne⟩ := exists_deriv_ne_zero_in_Icc hZ hper hne
  have hg₁ : g θ₁ = 4 * ω / β := (hdisj θ₁ hθ₁_mem).resolve_left hθ₁_ne
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩
      hZ.continuous.continuousOn
  have hθ₀_global : IsLocalMax Z θ₀ := Filter.Eventually.of_forall fun x ↦ by
    obtain ⟨x', hx'_mem, hx'_eq⟩ := periodic_shift_mem_Icc hper x
    exact hx'_eq ▸ hθ₀_max hx'_mem
  have hg₀ : g θ₀ = 0 := by simp [g, hθ₀_global.deriv_eq_zero]
  let c : ℝ := 2 * ω / β
  have h4 : 4 * ω / β = 2 * c := by dsimp only [c]; ring
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hω.ne') hβ
  have hmem_uicc : c ∈ uIcc (g θ₀) (g θ₁) := by
    rw [hg₀, hg₁, h4]
    rcases le_total c 0 with hle | hge
    · rw [uIcc_comm, uIcc_of_le (by linarith)]; exact ⟨by linarith, hle⟩
    · rw [uIcc_of_le (by linarith)]; exact ⟨hge, by linarith⟩
  obtain ⟨θs, hθs_mem, hgs⟩ :=
    intermediate_value_uIcc (hZ'_cont.mul hZ.continuous).continuousOn hmem_uicc
  rcases hdisj θs (uIcc_subset_Icc hθ₀_mem hθ₁_mem hθs_mem) with hds0 | hgs4
  · exact hc_ne (hgs.symm.trans (show (deriv Z * Z) θs = 0 by simp [hds0]))
  · exact hc_ne (by linarith [hgs.symm.trans (hgs4.trans h4)])

/-! ### 5. Synchronization via Negative Weighting Parameter $\beta < 0$ -/

/-- Section V synchronization cost functional: for $\beta < 0$,
$G[u] = \int_0^T [u(t)^2 + |\beta| Z'(\theta(t)) u(t)]\,dt$. -/
theorem desyncCost_of_neg_beta {T β : ℝ} (hβ : β < 0) (Z θ u : ℝ → ℝ) :
    desyncCost T β Z θ u = ∫ t in (0 : ℝ)..T, ((u t) ^ 2 + |β| * deriv Z (θ t) * u t) := by
  rw [desyncCost_def, abs_of_neg hβ]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- For $\beta < 0$ and $T \ne 0$, $G[u] = \int_0^T u(t)^2\,dt + |\beta| T \Lambda$, so
minimizing $G[u]$ simultaneously minimizes stimulus energy and the finite-time Lyapunov exponent
$\Lambda$. -/
theorem desyncCost_eq_energy_add_abs_mul_lyapunov {T β : ℝ} (hT : T ≠ 0) (hβ : β < 0)
    {Z θ u : ℝ → ℝ} (hu2 : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume 0 T)
    (hzu : IntervalIntegrable (fun t ↦ deriv Z (θ t) * u t) volume 0 T) :
    desyncCost T β Z θ u = stimulusEnergy T u + |β| * T * finiteTimeLyapunovExp T Z θ u := by
  rw [desyncCost_eq_energy_sub_mul_lyapunov hT β hu2 hzu, abs_of_neg hβ]; ring

/-- Exponential synchronization contraction: whenever $T > 0$ and $\Lambda < 0$, the linearized
one-cycle phase separation $|\phi(T)| = |\phi_0 e^{\Lambda T}|$ contracts strictly for every
nonzero initial separation $\phi_0 \ne 0$. -/
theorem abs_exp_lyapunov_mul_lt_of_neg {T Λ φ₀ : ℝ} (hT : 0 < T) (hΛ : Λ < 0) (hφ₀ : φ₀ ≠ 0) :
    |φ₀ * Real.exp (Λ * T)| < |φ₀| := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_lt_of_lt_one_right (abs_pos.mpr hφ₀)
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hΛ hT))

/-- Intended-domain non-vacuity benchmark covering both desynchronization ($\beta = 10 > 0$) and
synchronization ($\beta = -5 < 0$) on `sinPRC` and `sniperPRC`, verifying strictly positive
approximate energies and exact energy-matching rescaling. -/
theorem exists_nonvacuous_desync_and_sync_controls :
    0 < stimulusEnergy (2 * Real.pi) (approxControlOne 10 1 sinPRC) ∧
      0 < stimulusEnergy (2 * Real.pi) (approxControlOne (-5) 1 sniperPRC) ∧
      stimulusEnergy (2 * Real.pi)
          (energyMatchedControl (2 * Real.pi) (approxControlTwo 10 1 sinPRC)
            (approxControlOne 10 1 sinPRC)) =
        stimulusEnergy (2 * Real.pi) (approxControlTwo 10 1 sinPRC) := by
  have h1 := stimulusEnergy_approxControlOne_pos (β := 10) (ω := 1) (T := 2 * Real.pi)
    (by norm_num) zero_lt_one (by ring) (contDiff_sinPRC.of_le le_top) periodic_sinPRC
    exists_ne_sinPRC
  exact ⟨h1,
    stimulusEnergy_approxControlOne_pos (by norm_num) zero_lt_one (by ring)
      (contDiff_sniperPRC.of_le le_top) periodic_sniperPRC exists_ne_sniperPRC,
    stimulusEnergy_energyMatchedControl
      (stimulusEnergy_nonneg Real.two_pi_pos.le (approxControlTwo 10 1 sinPRC)) h1⟩

end Papers.arxiv_2509_19531
