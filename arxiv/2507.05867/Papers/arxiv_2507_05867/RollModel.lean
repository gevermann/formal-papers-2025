module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Savin, Elena Ambrosovskaya, Dmitry
   Romaev, Anton Proskurnikov, "Assessing Linear Control Strategies for Zero-Speed Fin Roll
   Damping", arXiv:2507.05867 (v1), https://arxiv.org/abs/2507.05867v1, DOI:
   https://doi.org/10.1016/j.ifacol.2025.11.729. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vessel Roll Dynamics, Zero-Speed Fin Actuation, and Wave Disturbances

This module formalizes Section 2 of Savin, Ambrosovskaya, Romaev, and
Proskurnikov, *Assessing Linear Control Strategies for Zero-Speed Fin Roll Damping*
(`arXiv:2507.05867v1`), covering vessel roll dynamics (Eq. (1)–(3)), zero-speed fin moments and
actuator models (Eq. (4)–(6), Fig. 2), and the polyharmonic wave disturbance model (Section 2.3).

## Main declarations

* `Papers.arxiv_2507_05867.SatisfiesRollDynamics`,
  `Papers.arxiv_2507_05867.nonlinearRollDamping`,
  `Papers.arxiv_2507_05867.describingFunctionDampingCoeff`,
  `Papers.arxiv_2507_05867.describingFunctionDampingCoeff_eq_fourier_projection`,
  `Papers.arxiv_2507_05867.describingFunctionDampingCoeff_eq_full_period_projection`:
  nonlinear roll dynamics, quadratic-linear damping, and harmonic linearization identities.
* `Papers.arxiv_2507_05867.not_satisfiesRollDynamics_linear_iff_normalized_literal`,
  `Papers.arxiv_2507_05867.satisfiesRollDynamics_linear_counterexample`,
  `Papers.arxiv_2507_05867.satisfiesRollDynamics_linear_iff_normalized_of_half_damping`,
  `Papers.arxiv_2507_05867.satisfiesRollDynamics_linear_iff_normalized`:
  counterexample for the literal factor-of-$2$ mismatch between Section 2.1(b)
  ($f_d(\dot\theta) = N_\theta \dot\theta$) with $\nu_\theta = N_\theta / (J_{xx}\omega_0)$ and
  Eq. (3) ($2\nu_\theta\omega_0 \dot\theta$), together with both sharp repairs.
* `Papers.arxiv_2507_05867.finLiftMoment`, `Papers.arxiv_2507_05867.finZeroSpeedMoment`,
  `Papers.arxiv_2507_05867.finControlMoment`, `Papers.arxiv_2507_05867.deadband`,
  `Papers.arxiv_2507_05867.symmClamp`, `Papers.arxiv_2507_05867.ffuActuatorRate`,
  `Papers.arxiv_2507_05867.ffuAngleClamp`, `Papers.arxiv_2507_05867.firstOrderActuatorRHS`:
  fin control moment decomposition and actuator models.
* `Papers.arxiv_2507_05867.effectiveSeaSlope`,
  `Papers.arxiv_2507_05867.waveDisturbanceMoment`,
  `Papers.arxiv_2507_05867.abs_waveDisturbanceMoment_le`,
  `Papers.arxiv_2507_05867.periodic_waveDisturbanceMoment`:
  polyharmonic wave disturbance continuity, uniform bounds, and periodicity.

## Source correspondence

* Section 2.1, Eq. (1)–(3): `SatisfiesRollDynamics`,
  `nonlinearRollDamping`, `linearRightingArm`, `linearRollDamping`,
  `describingFunctionDampingCoeff`, `naturalRollFreqSq`, `naturalRollFreq`, `dimensionlessDamping`,
  `rollDampingRate`, `naturalRollPeriod`, `SatisfiesNormalizedLinearRoll`,
  `not_satisfiesRollDynamics_linear_iff_normalized_literal`,
  `satisfiesRollDynamics_linear_iff_normalized_of_half_damping`,
  `satisfiesRollDynamics_linear_iff_normalized`.
* Section 2.2, Eq. (4)–(6) and Fig. 2: `finLiftMoment`, `finZeroSpeedMoment`, `finControlMoment`,
  `linearLiftCoeff`, `quadZeroSpeedCoeff`, `deadband`, `symmClamp`, `ffuActuatorRate`,
  `ffuAngleClamp`, `fullStrokeTravelTime`, `firstOrderActuatorRHS`.
* Section 2.3: `effectiveSeaSlope`, `waveDisturbanceMoment`, `continuous_waveDisturbanceMoment`,
  `abs_waveDisturbanceMoment_le`, `periodic_waveDisturbanceMoment`.

## Formalization Notes

* In Section 2.1 (`main_LONG.tex`, lines 97–112), item (b) linearizes the damping moment as
  $f_d(\dot\theta) \approx N_\theta \dot\theta$, Eq. (3) writes the normalized damping term as
  $2\nu_\theta\omega_0 \dot\theta$, and the subsequent display defines
  $\nu_\theta = N_\theta / (J_{xx}\omega_0)$. Substituting these literally into Eq. (1) yields
  $2\nu_\theta\omega_0 = 2 N_\theta / J_{xx} \ne N_\theta / J_{xx}$ whenever $N_\theta \dot\theta
  \ne 0$. See `not_satisfiesRollDynamics_linear_iff_normalized_literal`,
  `satisfiesRollDynamics_linear_counterexample`,
  `satisfiesRollDynamics_linear_iff_normalized_of_half_damping`,
  `satisfiesRollDynamics_linear_iff_normalized`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_05867

open MeasureTheory
open scoped BigOperators

/-! ## Section 2.1: Vessel Roll Dynamics -/

/-- Residual of the nonlinear vessel roll equation
$J_{xx} \ddot\theta(t) + f_d(\dot\theta(t)) + m g l(\theta(t)) - (M_w(t) + M_u(t))$. -/
def rollDynamicsResidual (J_xx m g : ℝ) (f_d l M_w M_u : ℝ → ℝ)
    (θ θ' θ'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  J_xx * θ'' t + f_d (θ' t) + m * g * l (θ t) - (M_w t + M_u t)

theorem rollDynamicsResidual_def (J_xx m g : ℝ) (f_d l M_w M_u : ℝ → ℝ)
    (θ θ' θ'' : ℝ → ℝ) (t : ℝ) :
    rollDynamicsResidual J_xx m g f_d l M_w M_u θ θ' θ'' t =
      J_xx * θ'' t + f_d (θ' t) + m * g * l (θ t) - (M_w t + M_u t) := by rfl

/-- Predicate stating that the roll trajectory $(\theta, \dot\theta, \ddot\theta)$ satisfies the
nonlinear vessel roll dynamics $J_{xx} \ddot\theta + f_d(\dot\theta) + m g l(\theta) = M_w + M_u$ at
time $t$ (Eq. (1)). -/
def SatisfiesRollDynamics (J_xx m g : ℝ) (f_d l M_w M_u : ℝ → ℝ)
    (θ θ' θ'' : ℝ → ℝ) (t : ℝ) : Prop :=
  J_xx * θ'' t + f_d (θ' t) + m * g * l (θ t) = M_w t + M_u t

@[simp, grind =]
theorem satisfiesRollDynamics_iff (J_xx m g : ℝ) (f_d l M_w M_u : ℝ → ℝ)
    (θ θ' θ'' : ℝ → ℝ) (t : ℝ) :
    SatisfiesRollDynamics J_xx m g f_d l M_w M_u θ θ' θ'' t ↔
      J_xx * θ'' t + f_d (θ' t) + m * g * l (θ t) = M_w t + M_u t := by rfl

/-- The nonlinear roll equation holds at time $t$ if and only if its residual vanishes. -/
theorem rollDynamicsResidual_eq_zero_iff (J_xx m g : ℝ) (f_d l M_w M_u : ℝ → ℝ)
    (θ θ' θ'' : ℝ → ℝ) (t : ℝ) :
    rollDynamicsResidual J_xx m g f_d l M_w M_u θ θ' θ'' t = 0 ↔
      SatisfiesRollDynamics J_xx m g f_d l M_w M_u θ θ' θ'' t := by
  simp [rollDynamicsResidual, SatisfiesRollDynamics, sub_eq_zero]

/-- Parametric nonlinear roll-damping moment
$f_d(\omega) = 2 N_1 \omega + N_2 |\omega| \omega$ with linear hydrodynamic damping coefficient
$N_1$ and quadratic drag damping coefficient $N_2$ (Eq. (2)). -/
def nonlinearRollDamping (N₁ N₂ ω : ℝ) : ℝ :=
  2 * N₁ * ω + N₂ * |ω| * ω

theorem nonlinearRollDamping_def (N₁ N₂ ω : ℝ) :
    nonlinearRollDamping N₁ N₂ ω = 2 * N₁ * ω + N₂ * |ω| * ω := by rfl

@[simp, grind =]
theorem nonlinearRollDamping_zero (N₁ N₂ : ℝ) :
    nonlinearRollDamping N₁ N₂ 0 = 0 := by simp [nonlinearRollDamping]

@[simp, grind =]
theorem nonlinearRollDamping_neg (N₁ N₂ ω : ℝ) :
    nonlinearRollDamping N₁ N₂ (-ω) = -nonlinearRollDamping N₁ N₂ ω := by
  simp [nonlinearRollDamping]; ring

/-- Power dissipated by the nonlinear roll-damping moment:
$\omega f_d(\omega) = 2 N_1 \omega^2 + N_2 |\omega|^3$. -/
theorem nonlinearRollDamping_mul_self (N₁ N₂ ω : ℝ) :
    ω * nonlinearRollDamping N₁ N₂ ω = 2 * N₁ * ω ^ 2 + N₂ * |ω| ^ 3 := by
  have hsq : ω ^ 2 = |ω| ^ 2 := (sq_abs ω).symm
  calc
    ω * nonlinearRollDamping N₁ N₂ ω
        = 2 * N₁ * ω ^ 2 + N₂ * |ω| * ω ^ 2 := by unfold nonlinearRollDamping; ring
    _ = 2 * N₁ * ω ^ 2 + N₂ * |ω| * |ω| ^ 2 := by rw [hsq]
    _ = 2 * N₁ * ω ^ 2 + N₂ * |ω| ^ 3 := by ring

/-- For nonnegative damping coefficients $N_1, N_2 \ge 0$, the nonlinear roll-damping moment is
passive/dissipative ($\omega f_d(\omega) \ge 0$). -/
theorem nonlinearRollDamping_dissipative {N₁ N₂ : ℝ} (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (ω : ℝ) :
    0 ≤ ω * nonlinearRollDamping N₁ N₂ ω := by
  rw [nonlinearRollDamping_mul_self]; positivity

/-- The signed quadratic function $\omega \mapsto |\omega| \omega$ is monotone on $\mathbb{R}$. -/
private theorem monotone_abs_mul_self : Monotone (fun ω : ℝ => |ω| * ω) := by
  intro x y hxy
  dsimp only
  rcases le_total 0 x with hx | hx
  · have hy : 0 ≤ y := le_trans hx hxy
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact mul_self_le_mul_self hx hxy
  · rcases le_total 0 y with hy | hy
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]
      nlinarith [mul_self_nonneg y]
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]
      nlinarith

/-- For nonnegative hydrodynamic coefficients $N_1, N_2 \ge 0$, the nonlinear roll-damping function
is monotone increasing. -/
theorem monotone_nonlinearRollDamping {N₁ N₂ : ℝ} (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) :
    Monotone (nonlinearRollDamping N₁ N₂) := by
  intro x y hxy
  have hquad : |x| * x ≤ |y| * y := monotone_abs_mul_self hxy
  unfold nonlinearRollDamping; nlinarith

/-- For $N_1 > 0$ and $N_2 \ge 0$, the nonlinear roll-damping function is strictly increasing. -/
theorem strictMono_nonlinearRollDamping {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 ≤ N₂) :
    StrictMono (nonlinearRollDamping N₁ N₂) := by
  intro x y hxy
  have hquad : |x| * x ≤ |y| * y := monotone_abs_mul_self (le_of_lt hxy)
  unfold nonlinearRollDamping; nlinarith

/-- Small-angle linearized righting arm $l(\theta) = h_\theta \theta$, where $h_\theta$ is the
transverse metacentric height. -/
def linearRightingArm (h_θ θ : ℝ) : ℝ := h_θ * θ

theorem linearRightingArm_def (h_θ θ : ℝ) : linearRightingArm h_θ θ = h_θ * θ := by rfl

@[simp, grind =]
theorem linearRightingArm_zero (h_θ : ℝ) : linearRightingArm h_θ 0 = 0 := by
  simp [linearRightingArm]

/-- Equivalent linearized roll-damping moment $f_d(\omega) = N_\theta \omega$ obtained via the
describing-function method. -/
def linearRollDamping (N_θ ω : ℝ) : ℝ := N_θ * ω

theorem linearRollDamping_def (N_θ ω : ℝ) : linearRollDamping N_θ ω = N_θ * ω := by rfl

@[simp, grind =]
theorem linearRollDamping_zero (N_θ : ℝ) : linearRollDamping N_θ 0 = 0 := by
  simp [linearRollDamping]

/-- Equivalent linear damping coefficient
$N_\theta(A) = 2 N_1 + \frac{8}{3\pi} N_2 |A|$ obtained by harmonic linearization (describing
function) of $f_d(\dot\theta) = 2 N_1 \dot\theta + N_2 |\dot\theta| \dot\theta$ for roll-rate
oscillations of amplitude $A$. -/
noncomputable def describingFunctionDampingCoeff (N₁ N₂ A : ℝ) : ℝ :=
  2 * N₁ + (8 / (3 * Real.pi)) * N₂ * |A|

theorem describingFunctionDampingCoeff_def (N₁ N₂ A : ℝ) :
    describingFunctionDampingCoeff N₁ N₂ A = 2 * N₁ + (8 / (3 * Real.pi)) * N₂ * |A| := by rfl

/-- Half-period integral of $\sin^2 t$ over $[0, \pi]$ equals $\pi / 2$. -/
private theorem integral_sin_sq_zero_pi :
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ 2) = Real.pi / 2 := by
  let F : ℝ → ℝ := fun t => t / 2 - Real.sin t * Real.cos t / 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (Real.sin t ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin x * Real.cos x / 2)
        ((Real.cos t * Real.cos t + Real.sin t * (-Real.sin t)) / 2) t :=
      ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).div_const (2 : ℝ)
    convert h1.sub h2 using 1
    have hpyth : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    linear_combination hpyth / 2
  have hint : IntervalIntegrable (fun t => Real.sin t ^ 2) volume 0 Real.pi :=
    (Real.continuous_sin.pow 2).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- Half-period integral of $\sin^3 t$ over $[0, \pi]$ equals $4 / 3$. -/
private theorem integral_sin_cube_zero_pi :
    (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ 3) = 4 / 3 := by
  let F : ℝ → ℝ := fun t => -Real.cos t + Real.cos t ^ 3 / 3
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (Real.sin t ^ 3) t := by
    intro t _
    have h1 := (Real.hasDerivAt_cos t).neg
    have h2 := ((Real.hasDerivAt_cos t).pow 3).div_const (3 : ℝ)
    convert h1.add h2 using 1
    have hpyth : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    linear_combination Real.sin t * hpyth
  have hint : IntervalIntegrable (fun t => Real.sin t ^ 3) volume 0 Real.pi :=
    (Real.continuous_sin.pow 3).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]; ring

/-- Fundamental Fourier sine integral of the nonlinear roll-damping moment over a half-period
$[0, \pi]$ for a harmonic roll-rate input $\dot\theta(t) = A \sin t$ with $A \ge 0$. -/
theorem integral_nonlinearRollDamping_sin_zero_pi {A : ℝ} (hA : 0 ≤ A) (N₁ N₂ : ℝ) :
    (∫ t in (0 : ℝ)..Real.pi, nonlinearRollDamping N₁ N₂ (A * Real.sin t) * Real.sin t) =
      Real.pi * N₁ * A + (4 / 3) * N₂ * A ^ 2 := by
  have hcongr :
      Set.EqOn
        (fun t => nonlinearRollDamping N₁ N₂ (A * Real.sin t) * Real.sin t)
        (fun t => (2 * N₁ * A) * Real.sin t ^ 2 + (N₂ * A ^ 2) * Real.sin t ^ 3)
        (Set.uIcc (0 : ℝ) Real.pi) := by
    intro t ht
    rw [Set.uIcc_of_le Real.pi_pos.le] at ht
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ht
    have habs : |A * Real.sin t| = A * Real.sin t := abs_of_nonneg (mul_nonneg hA hsin)
    simp only [nonlinearRollDamping, habs]; ring
  rw [intervalIntegral.integral_congr hcongr]
  have hint2 : IntervalIntegrable (fun t => (2 * N₁ * A) * Real.sin t ^ 2) volume 0 Real.pi :=
    ((Real.continuous_sin.pow 2).const_mul (2 * N₁ * A)).intervalIntegrable 0 Real.pi
  have hint3 : IntervalIntegrable (fun t => (N₂ * A ^ 2) * Real.sin t ^ 3) volume 0 Real.pi :=
    ((Real.continuous_sin.pow 3).const_mul (N₂ * A ^ 2)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_add hint2 hint3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_sq_zero_pi, integral_sin_cube_zero_pi]
  ring

/-- The fundamental describing-function coefficient equals the normalized first-harmonic Fourier
sine projection of the nonlinear roll-damping moment $f_d(A \sin t)$ on $[0, \pi]$ for $A > 0$. -/
theorem describingFunctionDampingCoeff_eq_fourier_projection {A : ℝ} (hA : 0 < A) (N₁ N₂ : ℝ) :
    (2 / (Real.pi * A)) *
        (∫ t in (0 : ℝ)..Real.pi, nonlinearRollDamping N₁ N₂ (A * Real.sin t) * Real.sin t) =
      describingFunctionDampingCoeff N₁ N₂ A := by
  rw [integral_nonlinearRollDamping_sin_zero_pi hA.le, describingFunctionDampingCoeff,
    abs_of_pos hA]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hAne : A ≠ 0 := hA.ne'
  field_simp [hpi, hAne]; ring

/-- Full-period $[0, 2\pi]$ describing-function Fourier sine projection identity:
$\frac{1}{\pi A} \int_0^{2\pi} f_d(A \sin t) \sin t \, dt = 2 N_1 + \frac{8}{3\pi} N_2 A$ for
$A > 0$. -/
theorem describingFunctionDampingCoeff_eq_full_period_projection {A : ℝ} (hA : 0 < A) (N₁ N₂ : ℝ) :
    (1 / (Real.pi * A)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          nonlinearRollDamping N₁ N₂ (A * Real.sin t) * Real.sin t) =
      describingFunctionDampingCoeff N₁ N₂ A := by
  let g : ℝ → ℝ := fun t => nonlinearRollDamping N₁ N₂ (A * Real.sin t) * Real.sin t
  have hg_cont : Continuous g := by
    dsimp only [g, nonlinearRollDamping]
    fun_prop
  have hsplit : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) =
      (∫ t in (0 : ℝ)..Real.pi, g t) + (∫ t in Real.pi..(2 * Real.pi), g t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 Real.pi)
      (hg_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hsecond : (∫ t in Real.pi..(2 * Real.pi), g t) = ∫ t in (0 : ℝ)..Real.pi, g t := by
    have hshift := intervalIntegral.integral_comp_add_right g Real.pi (a := (0 : ℝ)) (b := Real.pi)
    rw [zero_add, ← two_mul] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [g]
    simp only [Real.sin_add_pi, mul_neg, nonlinearRollDamping_neg, neg_mul, neg_neg]
  change (1 / (Real.pi * A)) * (∫ t in (0 : ℝ)..(2 * Real.pi), g t) = _
  rw [hsplit, hsecond, ← two_mul, ← mul_assoc]
  have hcoeff : 1 / (Real.pi * A) * 2 = 2 / (Real.pi * A) := by ring
  rw [hcoeff]
  exact describingFunctionDampingCoeff_eq_fourier_projection hA N₁ N₂

/-- Square of the natural roll frequency $\omega_0^2 = m g h_\theta / J_{xx}$. -/
noncomputable def naturalRollFreqSq (m g h_θ J_xx : ℝ) : ℝ := m * g * h_θ / J_xx

theorem naturalRollFreqSq_def (m g h_θ J_xx : ℝ) :
    naturalRollFreqSq m g h_θ J_xx = m * g * h_θ / J_xx := by rfl

/-- Natural roll frequency $\omega_0 = \sqrt{m g h_\theta / J_{xx}}$. -/
noncomputable def naturalRollFreq (m g h_θ J_xx : ℝ) : ℝ :=
  Real.sqrt (naturalRollFreqSq m g h_θ J_xx)

theorem naturalRollFreq_def (m g h_θ J_xx : ℝ) :
    naturalRollFreq m g h_θ J_xx = Real.sqrt (naturalRollFreqSq m g h_θ J_xx) := by rfl

/-- Dimensionless roll damping coefficient $\nu_\theta = N_\theta / (J_{xx} \omega_0)$ as printed in
Section 2.1 (`main_LONG.tex`, line 111). -/
noncomputable def dimensionlessDamping (N_θ J_xx ω₀ : ℝ) : ℝ := N_θ / (J_xx * ω₀)

theorem dimensionlessDamping_def (N_θ J_xx ω₀ : ℝ) :
    dimensionlessDamping N_θ J_xx ω₀ = N_θ / (J_xx * ω₀) := by rfl

/-- Roll damping decay rate $n_\theta = \nu_\theta \omega_0$. -/
def rollDampingRate (ν_θ ω₀ : ℝ) : ℝ := ν_θ * ω₀

theorem rollDampingRate_def (ν_θ ω₀ : ℝ) : rollDampingRate ν_θ ω₀ = ν_θ * ω₀ := by rfl

/-- Natural roll period $T_0 = 2\pi / \omega_0$. -/
noncomputable def naturalRollPeriod (ω₀ : ℝ) : ℝ := 2 * Real.pi / ω₀

theorem naturalRollPeriod_def (ω₀ : ℝ) : naturalRollPeriod ω₀ = 2 * Real.pi / ω₀ := by rfl

/-- Predicate stating that the roll trajectory $(\theta, \dot\theta, \ddot\theta)$ satisfies the
normalized linear damped-pendulum roll equation
$\ddot\theta + 2 \nu_\theta \omega_0 \dot\theta + \omega_0^2 \theta = (M_u(t) + M_w(t)) / J_{xx}$
at time $t$ (Eq. (3)). -/
def SatisfiesNormalizedLinearRoll (ν_θ ω₀ J_xx : ℝ) (M_w M_u : ℝ → ℝ)
    (θ θ' θ'' : ℝ → ℝ) (t : ℝ) : Prop :=
  θ'' t + 2 * ν_θ * ω₀ * θ' t + ω₀ ^ 2 * θ t = (M_u t + M_w t) / J_xx

@[simp, grind =]
theorem satisfiesNormalizedLinearRoll_iff (ν_θ ω₀ J_xx : ℝ) (M_w M_u : ℝ → ℝ)
    (θ θ' θ'' : ℝ → ℝ) (t : ℝ) :
    SatisfiesNormalizedLinearRoll ν_θ ω₀ J_xx M_w M_u θ θ' θ'' t ↔
      θ'' t + 2 * ν_θ * ω₀ * θ' t + ω₀ ^ 2 * θ t = (M_u t + M_w t) / J_xx := by rfl

/-- **Factor-of-$2$ discrepancy in Section 2.1, Eq. (1)–(3)**: when $J_{xx} \ne 0$,
$\omega_0 \ne 0$, $N_\theta \ne 0$, and $\dot\theta(t) \ne 0$, substituting the literal formulas
$f_d(\dot\theta) = N_\theta \dot\theta$ (Section 2.1(b)), $l(\theta) = h_\theta \theta$,
$\omega_0^2 = m g h_\theta / J_{xx}$, and $\nu_\theta = N_\theta / (J_{xx} \omega_0)$ into Eq. (1)
cannot simultaneously satisfy Eq. (3) ($\ddot\theta + 2\nu_\theta\omega_0\dot\theta + \omega_0^2
\theta = (M_u + M_w)/J_{xx}$), because $2\nu_\theta\omega_0 = 2 N_\theta / J_{xx} \ne N_\theta /
J_{xx}$. -/
theorem not_satisfiesRollDynamics_linear_iff_normalized_literal
    {J_xx m g h_θ N_θ ω₀ ν_θ : ℝ} (hJ : J_xx ≠ 0) (hω₀ : ω₀ ≠ 0) (hN : N_θ ≠ 0)
    (hfreq : ω₀ ^ 2 = naturalRollFreqSq m g h_θ J_xx)
    (hdamp : ν_θ = dimensionlessDamping N_θ J_xx ω₀)
    {M_w M_u θ θ' θ'' : ℝ → ℝ} {t : ℝ} (hθ' : θ' t ≠ 0) :
    ¬ (SatisfiesRollDynamics J_xx m g (linearRollDamping N_θ) (linearRightingArm h_θ)
          M_w M_u θ θ' θ'' t ∧
        SatisfiesNormalizedLinearRoll ν_θ ω₀ J_xx M_w M_u θ θ' θ'' t) := by
  rintro ⟨h1, h3⟩
  simp only [SatisfiesRollDynamics, SatisfiesNormalizedLinearRoll,
    linearRollDamping, linearRightingArm, hfreq, hdamp, naturalRollFreqSq,
    dimensionlessDamping] at h1 h3
  have h1_div : θ'' t + (N_θ * θ' t) / J_xx + (m * g * h_θ / J_xx) * θ t =
      (M_u t + M_w t) / J_xx := by
    calc
      θ'' t + (N_θ * θ' t) / J_xx + (m * g * h_θ / J_xx) * θ t
          = (J_xx * θ'' t + N_θ * θ' t + m * g * (h_θ * θ t)) / J_xx := by field_simp [hJ]
      _ = (M_w t + M_u t) / J_xx := by rw [h1]
      _ = (M_u t + M_w t) / J_xx := by ring
  have h2 : 2 * (N_θ / (J_xx * ω₀)) * ω₀ * θ' t = (2 * N_θ * θ' t) / J_xx := by
    field_simp [hJ, hω₀]
  rw [h2] at h3
  have hdiff : (N_θ * θ' t) / J_xx = 0 := by
    have : (2 * N_θ * θ' t) / J_xx - (N_θ * θ' t) / J_xx = 0 := by linarith
    have heq : (2 * N_θ * θ' t) / J_xx - (N_θ * θ' t) / J_xx = (N_θ * θ' t) / J_xx := by ring
    linarith
  have hprod : N_θ * θ' t = 0 := (div_eq_zero_iff.mp hdiff).resolve_right hJ
  exact mul_ne_zero hN hθ' hprod

/-- Concrete positive-parameter counterexample with a genuinely twice-differentiable roll
trajectory ($\theta(t) = t$, $\dot\theta(t) = 1$, $\ddot\theta(t) = 0$) witnessing that Eq. (1)
with the literal Section 2.1(b) damping $f_d(\dot\theta) = N_\theta \dot\theta$ and
$\nu_\theta = N_\theta / (J_{xx}\omega_0)$ disagrees with Eq. (3) at every time $t \in \mathbb{R}$.
-/
theorem satisfiesRollDynamics_linear_counterexample :
    ∃ (J_xx m g h_θ N_θ ω₀ ν_θ : ℝ) (M_w M_u θ θ' θ'' : ℝ → ℝ),
      0 < J_xx ∧ 0 < m ∧ 0 < g ∧ 0 < h_θ ∧ 0 < N_θ ∧ 0 < ω₀ ∧ 0 < ν_θ ∧
      ω₀ ^ 2 = naturalRollFreqSq m g h_θ J_xx ∧
      ν_θ = dimensionlessDamping N_θ J_xx ω₀ ∧
      (∀ t : ℝ, HasDerivAt θ (θ' t) t) ∧
      (∀ t : ℝ, HasDerivAt θ' (θ'' t) t) ∧
      (∀ t : ℝ, SatisfiesRollDynamics J_xx m g (linearRollDamping N_θ) (linearRightingArm h_θ)
        M_w M_u θ θ' θ'' t) ∧
      (∀ t : ℝ, ¬ SatisfiesNormalizedLinearRoll ν_θ ω₀ J_xx M_w M_u θ θ' θ'' t) := by
  refine ⟨1, 1, 1, 1, 1, 1, 1, (fun t => 1 + t), (fun _ => 0), (fun t => t), (fun _ => 1),
    (fun _ => 0), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [naturalRollFreqSq]
  · simp [dimensionlessDamping]
  · intro t; exact hasDerivAt_id t
  · intro t; exact hasDerivAt_const t (1 : ℝ)
  · intro t; simp [SatisfiesRollDynamics, linearRollDamping, linearRightingArm]
  · intro t; simp [SatisfiesNormalizedLinearRoll]

/-- **Sharp repair (i) for Section 2.1, Eq. (1)–(3)**: with $f_d(\dot\theta) = N_\theta \dot\theta$
as written in Section 2.1(b) and $l(\theta) = h_\theta \theta$, Eq. (1) is equivalent to the
normalized damped-pendulum Eq. (3) when $\nu_\theta = N_\theta / (2 J_{xx} \omega_0)$. -/
theorem satisfiesRollDynamics_linear_iff_normalized_of_half_damping
    {J_xx m g h_θ N_θ ω₀ ν_θ : ℝ} (hJ : J_xx ≠ 0) (hω₀ : ω₀ ≠ 0)
    (hfreq : ω₀ ^ 2 = naturalRollFreqSq m g h_θ J_xx)
    (hdamp : ν_θ = N_θ / (2 * J_xx * ω₀))
    (M_w M_u θ θ' θ'' : ℝ → ℝ) (t : ℝ) :
    SatisfiesRollDynamics J_xx m g (linearRollDamping N_θ) (linearRightingArm h_θ)
        M_w M_u θ θ' θ'' t ↔
      SatisfiesNormalizedLinearRoll ν_θ ω₀ J_xx M_w M_u θ θ' θ'' t := by
  simp only [SatisfiesRollDynamics, SatisfiesNormalizedLinearRoll,
    linearRollDamping, linearRightingArm, hfreq, hdamp, naturalRollFreqSq]
  have h2 : 2 * (N_θ / (2 * J_xx * ω₀)) * ω₀ * θ' t = (N_θ * θ' t) / J_xx := by
    field_simp [hJ, hω₀]
  rw [h2]
  constructor
  · intro h
    calc
      θ'' t + N_θ * θ' t / J_xx + m * g * h_θ / J_xx * θ t
          = (J_xx * θ'' t + N_θ * θ' t + m * g * (h_θ * θ t)) / J_xx := by field_simp [hJ]
      _ = (M_w t + M_u t) / J_xx := by rw [h]
      _ = (M_u t + M_w t) / J_xx := by ring
  · intro h
    have hmul :
        (θ'' t + N_θ * θ' t / J_xx + m * g * h_θ / J_xx * θ t) * J_xx =
          ((M_u t + M_w t) / J_xx) * J_xx :=
      congrArg (· * J_xx) h
    have hL :
        (θ'' t + N_θ * θ' t / J_xx + m * g * h_θ / J_xx * θ t) * J_xx =
          J_xx * θ'' t + N_θ * θ' t + m * g * (h_θ * θ t) := by
      field_simp [hJ]
    have hR : ((M_u t + M_w t) / J_xx) * J_xx = M_w t + M_u t := by
      rw [div_mul_cancel₀ _ hJ, add_comm]
    linarith

/-- **Sharp repair (ii) for Section 2.1, Eq. (1)–(3)**: with $\nu_\theta = N_\theta / (J_{xx}
\omega_0)$ as printed in line 111, Eq. (1) is equivalent to Eq. (3) when the linearized damping
moment follows the factor-of-$2$ convention $f_d(\dot\theta) = 2 N_\theta \dot\theta$ (matching
$2 N_1 \dot\theta$ in Eq. (2)). -/
theorem satisfiesRollDynamics_linear_iff_normalized
    {J_xx m g h_θ N_θ ω₀ ν_θ : ℝ} (hJ : J_xx ≠ 0) (hω₀ : ω₀ ≠ 0)
    (hfreq : ω₀ ^ 2 = naturalRollFreqSq m g h_θ J_xx)
    (hdamp : ν_θ = dimensionlessDamping N_θ J_xx ω₀)
    (M_w M_u θ θ' θ'' : ℝ → ℝ) (t : ℝ) :
    SatisfiesRollDynamics J_xx m g (linearRollDamping (2 * N_θ)) (linearRightingArm h_θ)
        M_w M_u θ θ' θ'' t ↔
      SatisfiesNormalizedLinearRoll ν_θ ω₀ J_xx M_w M_u θ θ' θ'' t := by
  have hhalf : ν_θ = (2 * N_θ) / (2 * J_xx * ω₀) := by
    rw [hdamp, dimensionlessDamping]
    field_simp [hJ, hω₀]
  exact satisfiesRollDynamics_linear_iff_normalized_of_half_damping hJ hω₀ hfreq hhalf
    M_w M_u θ θ' θ'' t

/-! ## Section 2.2: Zero-Speed Fin Stabilizers and Actuator Dynamics -/

/-- Lift-based control moment $M_{\mathrm{lift}} = \frac{1}{2} \rho V_f^2 S_f l_f C_f(\delta_f)$
generated by a fin stabilizer at inflow velocity $V_f$ and deflection angle $\delta_f$ (Eq. (4)). -/
noncomputable def finLiftMoment (ρ V_f S_f l_f : ℝ) (C_f : ℝ → ℝ) (δ_f : ℝ) : ℝ :=
  (ρ * V_f ^ 2 / 2) * S_f * l_f * C_f δ_f

theorem finLiftMoment_def (ρ V_f S_f l_f : ℝ) (C_f : ℝ → ℝ) (δ_f : ℝ) :
    finLiftMoment ρ V_f S_f l_f C_f δ_f = (ρ * V_f ^ 2 / 2) * S_f * l_f * C_f δ_f := by rfl

/-- At zero vessel inflow speed ($V_f = 0$), the lift-based fin moment vanishes identically. -/
@[simp, grind =]
theorem finLiftMoment_zero_speed (ρ S_f l_f : ℝ) (C_f : ℝ → ℝ) (δ_f : ℝ) :
    finLiftMoment ρ 0 S_f l_f C_f δ_f = 0 := by simp [finLiftMoment]

/-- Zero-speed drag-based control moment $M_{\mathrm{zero}} = l_f S_f C_{f0}(\omega_f)$ generated by
active fin oscillation at angular rate $\omega_f = \dot\delta_f$ (Eq. (4)). -/
def finZeroSpeedMoment (l_f S_f : ℝ) (C_f0 : ℝ → ℝ) (ω_f : ℝ) : ℝ :=
  l_f * S_f * C_f0 ω_f

theorem finZeroSpeedMoment_def (l_f S_f : ℝ) (C_f0 : ℝ → ℝ) (ω_f : ℝ) :
    finZeroSpeedMoment l_f S_f C_f0 ω_f = l_f * S_f * C_f0 ω_f := by rfl

/-- Total fin control moment $M_u = M_{\mathrm{lift}} + M_{\mathrm{zero}}$ (Eq. (4)). -/
noncomputable def finControlMoment (ρ V_f S_f l_f : ℝ) (C_f C_f0 : ℝ → ℝ) (δ_f ω_f : ℝ) : ℝ :=
  finLiftMoment ρ V_f S_f l_f C_f δ_f + finZeroSpeedMoment l_f S_f C_f0 ω_f

theorem finControlMoment_def (ρ V_f S_f l_f : ℝ) (C_f C_f0 : ℝ → ℝ) (δ_f ω_f : ℝ) :
    finControlMoment ρ V_f S_f l_f C_f C_f0 δ_f ω_f =
      finLiftMoment ρ V_f S_f l_f C_f δ_f + finZeroSpeedMoment l_f S_f C_f0 ω_f := by rfl

/-- At zero vessel inflow speed ($V_f = 0$), the total fin control moment reduces purely to the
zero-speed drag moment. -/
@[simp, grind =]
theorem finControlMoment_zero_speed (ρ S_f l_f : ℝ) (C_f C_f0 : ℝ → ℝ) (δ_f ω_f : ℝ) :
    finControlMoment ρ 0 S_f l_f C_f C_f0 δ_f ω_f = finZeroSpeedMoment l_f S_f C_f0 ω_f := by
  simp [finControlMoment]

/-- Experimental linear lift-coefficient model $C_f(\delta_f) = C^\delta \delta_f$. -/
def linearLiftCoeff (C_δ δ_f : ℝ) : ℝ := C_δ * δ_f

theorem linearLiftCoeff_def (C_δ δ_f : ℝ) : linearLiftCoeff C_δ δ_f = C_δ * δ_f := by rfl

/-- Experimental quadratic zero-speed drag force coefficient
$C_{f0}(\omega_f) = k \omega_f |\omega_f|$. -/
def quadZeroSpeedCoeff (k ω_f : ℝ) : ℝ := k * ω_f * |ω_f|

theorem quadZeroSpeedCoeff_def (k ω_f : ℝ) : quadZeroSpeedCoeff k ω_f = k * ω_f * |ω_f| := by rfl

/-- Inertia-scaled zero-speed fin control moment $m_u = M_u / J_{xx} = k_{02} \omega_f |\omega_f|$
with $k_{02} = l_f S_f k / J_{xx}$. -/
theorem finControlMoment_zero_speed_div_inertia (ρ S_f l_f k J_xx : ℝ)
    (C_f : ℝ → ℝ) (δ_f ω_f : ℝ) :
    finControlMoment ρ 0 S_f l_f C_f (quadZeroSpeedCoeff k) δ_f ω_f / J_xx =
      (l_f * S_f * k / J_xx) * ω_f * |ω_f| := by
  simp [finControlMoment, finZeroSpeedMoment, quadZeroSpeedCoeff]; ring

/-- Inertia-scaled full fin control moment decomposing into the speed-quadratic lift term
$k_1 V_f^2 \delta_f$ (with $k_1 = \rho S_f l_f C^\delta / (2 J_{xx})$) and the zero-speed drag term
$k_{02} \omega_f |\omega_f|$ (with $k_{02} = l_f S_f k / J_{xx}$). -/
theorem finControlMoment_full_div_inertia (ρ V_f S_f l_f C_δ k J_xx δ_f ω_f : ℝ) :
    finControlMoment ρ V_f S_f l_f (linearLiftCoeff C_δ) (quadZeroSpeedCoeff k) δ_f ω_f / J_xx =
      (ρ * S_f * l_f * C_δ / (2 * J_xx)) * V_f ^ 2 * δ_f +
        (l_f * S_f * k / J_xx) * ω_f * |ω_f| := by
  simp only [finControlMoment, finLiftMoment, finZeroSpeedMoment,
    linearLiftCoeff, quadZeroSpeedCoeff]
  ring

/-- Servo-valve deadband nonlinearity of half-width $\Delta \ge 0$ (Fig. 2): vanishes on
$[-\Delta, \Delta]$ and has unit slope outside. -/
noncomputable def deadband (Δ e : ℝ) : ℝ :=
  if |e| ≤ Δ then 0 else if 0 < e then e - Δ else if e < 0 then e + Δ else 0

theorem deadband_def (Δ e : ℝ) :
    deadband Δ e =
      if |e| ≤ Δ then 0 else if 0 < e then e - Δ else if e < 0 then e + Δ else 0 := by rfl

/-- Inside the deadband $|e| \le \Delta$, the servo-valve output vanishes. -/
theorem deadband_of_abs_le {Δ : ℝ} (e : ℝ) (h : |e| ≤ Δ) : deadband Δ e = 0 := by
  simp [deadband, h]

@[simp, grind =]
theorem deadband_zero (Δ : ℝ) : deadband Δ 0 = 0 := by simp [deadband]

/-- The servo-valve deadband map is an odd function of the tracking error $e$. -/
@[simp, grind =]
theorem deadband_neg (Δ e : ℝ) : deadband Δ (-e) = -deadband Δ e := by
  unfold deadband
  rw [abs_neg]
  split_ifs <;> linarith

/-- Symmetric saturation (clamp) function projecting $x \in \mathbb{R}$ onto $[-M, M]$ for
$M \ge 0$. -/
def symmClamp (M x : ℝ) : ℝ := max (-M) (min M x)

theorem symmClamp_def (M x : ℝ) : symmClamp M x = max (-M) (min M x) := by rfl

/-- In the unsaturated region $|x| \le M$, `symmClamp M x = x`. -/
theorem symmClamp_of_abs_le {M x : ℝ} (h : |x| ≤ M) : symmClamp M x = x := by
  rcases abs_le.mp h with ⟨h1, h2⟩
  simp [symmClamp, min_eq_right h2, max_eq_right h1]

@[simp, grind =]
theorem symmClamp_zero {M : ℝ} (hM : 0 ≤ M) : symmClamp M 0 = 0 :=
  symmClamp_of_abs_le (by simpa using hM)

/-- In the upper saturation region $x \ge M$ (with $M \ge 0$), `symmClamp M x = M`. -/
theorem symmClamp_of_ge {M x : ℝ} (hM : 0 ≤ M) (hx : M ≤ x) : symmClamp M x = M := by
  simp [symmClamp, min_eq_left hx, max_eq_right (by linarith : -M ≤ M)]

/-- In the lower saturation region $x \le -M$ (with $M \ge 0$), `symmClamp M x = -M`. -/
theorem symmClamp_of_le_neg {M x : ℝ} (hM : 0 ≤ M) (hx : x ≤ -M) : symmClamp M x = -M := by
  have hmin : min M x = x := min_eq_right (by linarith)
  simp [symmClamp, hmin, max_eq_left hx]

/-- Symmetric saturation is an odd function: $\mathrm{symmClamp}(M, -x) = -\mathrm{symmClamp}(M, x)$
for $M \ge 0$. -/
@[simp, grind =]
theorem symmClamp_neg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    symmClamp M (-x) = -symmClamp M x := by
  rcases le_total x (-M) with hx1 | hx1
  · rw [symmClamp_of_le_neg hM hx1, symmClamp_of_ge hM (by linarith)]; ring
  · rcases le_total M x with hx2 | hx2
    · rw [symmClamp_of_ge hM hx2, symmClamp_of_le_neg hM (by linarith)]
    · have habs : |x| ≤ M := abs_le.mpr ⟨hx1, hx2⟩
      have habs_neg : |-x| ≤ M := by simpa [abs_neg] using habs
      rw [symmClamp_of_abs_le habs_neg, symmClamp_of_abs_le habs]

/-- For $M \ge 0$, the clamped output lies in $[-M, M]$. -/
theorem symmClamp_bounds {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    -M ≤ symmClamp M x ∧ symmClamp M x ≤ M := by
  unfold symmClamp
  exact ⟨le_max_left (-M) (min M x), max_le (by linarith) (min_le_left M x)⟩

/-- For $M \ge 0$, $|\mathrm{symmClamp}(M, x)| \le M$. -/
theorem abs_symmClamp_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |symmClamp M x| ≤ M :=
  abs_le.mpr (symmClamp_bounds hM x)

/-- Symmetric clamping is monotone on $\mathbb{R}$. -/
theorem monotone_symmClamp (M : ℝ) : Monotone (symmClamp M) := by
  intro x y hxy
  unfold symmClamp
  exact max_le_max_left (-M) (min_le_min_left M hxy)

/-- For $y \le x$, the increment of `symmClamp M` is nonnegative and bounded by $x - y$. -/
theorem symmClamp_sub_le_sub (M : ℝ) {x y : ℝ} (hyx : y ≤ x) :
    0 ≤ symmClamp M x - symmClamp M y ∧ symmClamp M x - symmClamp M y ≤ x - y := by
  refine ⟨sub_nonneg.mpr (monotone_symmClamp M hyx), ?_⟩
  unfold symmClamp
  have hmin : min M x - min M y ≤ x - y := by
    rcases le_total M x with hx | hx <;> rcases le_total M y with hy | hy
    · rw [min_eq_left hx, min_eq_left hy]; linarith
    · rw [min_eq_left hx, min_eq_right hy]; linarith
    · rw [min_eq_right hx, min_eq_left hy]; linarith
    · rw [min_eq_right hx, min_eq_right hy]
  rcases le_total (-M) (min M x) with hmx | hmx <;>
    rcases le_total (-M) (min M y) with hmy | hmy
  · rw [max_eq_right hmx, max_eq_right hmy]; exact hmin
  · rw [max_eq_right hmx, max_eq_left hmy]
    rcases min_le_iff.mp hmy with hM0 | hyM <;>
      linarith [min_le_left M x, min_le_right M x]
  · rw [max_eq_left hmx, max_eq_right hmy]
    have hxy_min : min M y ≤ min M x := min_le_min_left M hyx
    linarith
  · rw [max_eq_left hmx, max_eq_left hmy]; linarith

/-- Full-follow-up (FFU) electrohydraulic fin actuator angular-rate law
$\omega_f = \dot\delta_f = \mathrm{symmClamp}(\omega_{f,\max}, k_{\mathrm{act}} \,
\mathrm{deadband}(\Delta, u(t-\tau) - \delta_f))$ (Eq. (5), Fig. 2). -/
noncomputable def ffuActuatorRate (Δ k_act ω_fmax u_delayed δ_f : ℝ) : ℝ :=
  symmClamp ω_fmax (k_act * deadband Δ (u_delayed - δ_f))

theorem ffuActuatorRate_def (Δ k_act ω_fmax u_delayed δ_f : ℝ) :
    ffuActuatorRate Δ k_act ω_fmax u_delayed δ_f =
      symmClamp ω_fmax (k_act * deadband Δ (u_delayed - δ_f)) := by rfl

/-- Output fin-angle saturation block $\delta_f = \mathrm{symmClamp}(\delta_{f,\max},
\delta_{\mathrm{raw}})$ following the integrator $1/s$ in Fig. 2. -/
def ffuAngleClamp (δ_fmax δ_raw : ℝ) : ℝ := symmClamp δ_fmax δ_raw

theorem ffuAngleClamp_def (δ_fmax δ_raw : ℝ) :
    ffuAngleClamp δ_fmax δ_raw = symmClamp δ_fmax δ_raw := by rfl

/-- The output fin angle clamp enforces $|\delta_f| \le \delta_{f,\max}$ for
$\delta_{f,\max} \ge 0$. -/
theorem abs_ffuAngleClamp_le {δ_fmax : ℝ} (hδ : 0 ≤ δ_fmax) (δ_raw : ℝ) :
    |ffuAngleClamp δ_fmax δ_raw| ≤ δ_fmax :=
  abs_symmClamp_le hδ δ_raw

/-- The FFU electrohydraulic actuator rate always satisfies the slew-rate constraint
$|\omega_f| \le \omega_{f,\max}$ for $\omega_{f,\max} \ge 0$. -/
theorem abs_ffuActuatorRate_le {ω_fmax : ℝ} (hω : 0 ≤ ω_fmax) (Δ k_act u_delayed δ_f : ℝ) :
    |ffuActuatorRate Δ k_act ω_fmax u_delayed δ_f| ≤ ω_fmax :=
  abs_symmClamp_le hω _

/-- When the delayed tracking error $|u(t-\tau) - \delta_f|$ lies within the servo-valve deadband
$\Delta$, the FFU actuator angular rate is zero. -/
theorem ffuActuatorRate_eq_zero_of_abs_sub_le {Δ ω_fmax u_delayed δ_f : ℝ}
    (hω : 0 ≤ ω_fmax) (herr : |u_delayed - δ_f| ≤ Δ) (k_act : ℝ) :
    ffuActuatorRate Δ k_act ω_fmax u_delayed δ_f = 0 := by
  rw [ffuActuatorRate, deadband_of_abs_le _ herr, mul_zero, symmClamp_zero hω]

/-- Full-stroke fin travel time $T_{\mathrm{stroke}} = 2 \delta_{f,\max} / \omega_{f,\max}$ from
minimum to maximum deflection angle $-\delta_{f,\max} \to +\delta_{f,\max}$ at maximal angular rate
$\omega_{f,\max}$. -/
noncomputable def fullStrokeTravelTime (δ_fmax ω_fmax : ℝ) : ℝ := 2 * δ_fmax / ω_fmax

theorem fullStrokeTravelTime_def (δ_fmax ω_fmax : ℝ) :
    fullStrokeTravelTime δ_fmax ω_fmax = 2 * δ_fmax / ω_fmax := by rfl

theorem fullStrokeTravelTime_pos {δ_fmax ω_fmax : ℝ} (hδ : 0 < δ_fmax) (hω : 0 < ω_fmax) :
    0 < fullStrokeTravelTime δ_fmax ω_fmax := by
  unfold fullStrokeTravelTime; positivity

/-- Right-hand side $(u - \delta_f) / T_\delta$ of the first-order inner-loop actuator approximation
$\dot\delta_f(t) = (u(t) - \delta_f(t)) / T_\delta$ (Eq. (6)). -/
noncomputable def firstOrderActuatorRHS (T_δ u δ_f : ℝ) : ℝ := (u - δ_f) / T_δ

theorem firstOrderActuatorRHS_def (T_δ u δ_f : ℝ) :
    firstOrderActuatorRHS T_δ u δ_f = (u - δ_f) / T_δ := by rfl

@[simp, grind =]
theorem firstOrderActuatorRHS_self (T_δ δ_f : ℝ) :
    firstOrderActuatorRHS T_δ δ_f δ_f = 0 := by simp [firstOrderActuatorRHS]

/-! ## Section 2.3: Polyharmonic Wave Disturbance -/

/-- Effective sea-slope angle $\theta_e(t) = \sum_{i=0}^{N-1} b_i \sin(\omega_i t + \varphi_i)$
representing a polyharmonic approximation to a wave spectrum with $N$ harmonic components. -/
noncomputable def effectiveSeaSlope (N : ℕ) (b ω φ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, b i * Real.sin (ω i * t + φ i)

theorem effectiveSeaSlope_def (N : ℕ) (b ω φ : ℕ → ℝ) (t : ℝ) :
    effectiveSeaSlope N b ω φ t = ∑ i ∈ Finset.range N, b i * Real.sin (ω i * t + φ i) := by rfl

@[simp, grind =]
theorem effectiveSeaSlope_zero (b ω φ : ℕ → ℝ) (t : ℝ) :
    effectiveSeaSlope 0 b ω φ t = 0 := by simp [effectiveSeaSlope]

/-- Wave-induced roll disturbance moment $M_w(t) = m g h_\theta \theta_e(t)$. -/
noncomputable def waveDisturbanceMoment (m g h_θ : ℝ) (N : ℕ) (b ω φ : ℕ → ℝ) (t : ℝ) : ℝ :=
  m * g * h_θ * effectiveSeaSlope N b ω φ t

theorem waveDisturbanceMoment_def (m g h_θ : ℝ) (N : ℕ) (b ω φ : ℕ → ℝ) (t : ℝ) :
    waveDisturbanceMoment m g h_θ N b ω φ t = m * g * h_θ * effectiveSeaSlope N b ω φ t := by rfl

/-- The polyharmonic effective sea-slope angle $\theta_e(t)$ is continuous in time. -/
theorem continuous_effectiveSeaSlope (N : ℕ) (b ω φ : ℕ → ℝ) :
    Continuous (effectiveSeaSlope N b ω φ) := by
  unfold effectiveSeaSlope
  fun_prop

/-- The polyharmonic wave disturbance moment $M_w(t)$ is continuous in time. -/
theorem continuous_waveDisturbanceMoment (m g h_θ : ℝ) (N : ℕ) (b ω φ : ℕ → ℝ) :
    Continuous (waveDisturbanceMoment m g h_θ N b ω φ) :=
  continuous_const.mul (continuous_effectiveSeaSlope N b ω φ)

/-- Uniform amplitude bound $|\theta_e(t)| \le \sum_{i=0}^{N-1} |b_i|$ for the polyharmonic
effective sea-slope signal. -/
theorem abs_effectiveSeaSlope_le (N : ℕ) (b ω φ : ℕ → ℝ) (t : ℝ) :
    |effectiveSeaSlope N b ω φ t| ≤ ∑ i ∈ Finset.range N, |b i| := by
  unfold effectiveSeaSlope
  calc
    |∑ i ∈ Finset.range N, b i * Real.sin (ω i * t + φ i)|
        ≤ ∑ i ∈ Finset.range N, |b i * Real.sin (ω i * t + φ i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, |b i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg (b i)) (Real.abs_sin_le_one _)

/-- Uniform bound $|M_w(t)| \le |m g h_\theta| \sum_{i=0}^{N-1} |b_i|$ on the polyharmonic wave
disturbance moment. -/
theorem abs_waveDisturbanceMoment_le (m g h_θ : ℝ) (N : ℕ) (b ω φ : ℕ → ℝ) (t : ℝ) :
    |waveDisturbanceMoment m g h_θ N b ω φ t| ≤
      |m * g * h_θ| * ∑ i ∈ Finset.range N, |b i| := by
  unfold waveDisturbanceMoment
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_effectiveSeaSlope_le N b ω φ t) (abs_nonneg _)

/-- When every harmonic frequency $\omega_i$ has an integer number of periods in $T$
($\omega_i T = 2\pi k_i$ with $k_i \in \mathbb{Z}$), the effective sea-slope signal $\theta_e(t)$ is
$T$-periodic. -/
theorem periodic_effectiveSeaSlope (N : ℕ) (b ω φ : ℕ → ℝ) (T : ℝ)
    (hT : ∀ i ∈ Finset.range N, ∃ k : ℤ, ω i * T = 2 * Real.pi * (k : ℝ)) :
    Function.Periodic (effectiveSeaSlope N b ω φ) T := by
  intro t
  unfold effectiveSeaSlope
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases hT i hi with ⟨k, hk⟩
  have harg : ω i * (t + T) + φ i = (ω i * t + φ i) + k * (2 * Real.pi) := by
    linear_combination hk
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- When every harmonic frequency $\omega_i$ is commensurate with period $T$
($\omega_i T = 2\pi k_i$ with $k_i \in \mathbb{Z}$), the polyharmonic wave disturbance moment
$M_w(t)$ is $T$-periodic. -/
theorem periodic_waveDisturbanceMoment (m g h_θ : ℝ) (N : ℕ) (b ω φ : ℕ → ℝ) (T : ℝ)
    (hT : ∀ i ∈ Finset.range N, ∃ k : ℤ, ω i * T = 2 * Real.pi * (k : ℝ)) :
    Function.Periodic (waveDisturbanceMoment m g h_θ N b ω φ) T := by
  intro t
  unfold waveDisturbanceMoment
  rw [periodic_effectiveSeaSlope N b ω φ T hT t]

end Papers.arxiv_2507_05867
