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

public import PaperLib.Optimization.Control.CircleCriterion
public import Papers.arxiv_2507_05867.RollModel

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linear Fin-Angle Controller, Saturated Zero-Speed Torque, and Slope Bounds

This module formalizes Sections 3.1–3.2 (Eq. (7)–(10), Fig. 3) and the Section 3.4
harmonic-linearization remark for the rate-moment curve $h(\omega_f)$ of Savin, Ambrosovskaya,
Romaev, and Proskurnikov, *Assessing Linear Control Strategies for Zero-Speed Fin Roll Damping*
(`arXiv:2507.05867v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_05867.proposedLinearController`,
  `Papers.arxiv_2507_05867.desiredFinRate`,
  `Papers.arxiv_2507_05867.firstOrderActuatorRHS_proposedLinearController`,
  `Papers.arxiv_2507_05867.proposedLinearController_reduction_iff`,
  `Papers.arxiv_2507_05867.proposedLinearController_reduction_zero_damping`,
  `Papers.arxiv_2507_05867.abs_desiredFinRate_le`,
  `Papers.arxiv_2507_05867.finAngle_saturation_avoidance_of_damped_ode`,
  `Papers.arxiv_2507_05867.finAngle_and_rate_within_actuator_limits`:
  linear fin-angle command law, reduction of the first-order actuator ODE to damped fin-angle
  dynamics, and forward-invariant saturation-avoidance bounds.
* `Papers.arxiv_2507_05867.unsatZeroSpeedTorque`,
  `Papers.arxiv_2507_05867.unsatZeroSpeedTorque_describing_function_gain`,
  `Papers.arxiv_2507_05867.maxZeroSpeedTorque`,
  `Papers.arxiv_2507_05867.maxTorqueSlope`,
  `Papers.arxiv_2507_05867.saturatedZeroSpeedTorque`,
  `Papers.arxiv_2507_05867.abs_saturatedZeroSpeedTorque_le`,
  `Papers.arxiv_2507_05867.saturatedZeroSpeedTorque_slope_bound_ordered`,
  `Papers.arxiv_2507_05867.saturatedZeroSpeedTorque_diff_quotient_bounds`,
  `Papers.arxiv_2507_05867.slopeRestricted_saturatedZeroSpeedTorque`,
  `Papers.arxiv_2507_05867.saturatedZeroSpeedTorque_secant_bounds`:
  saturated zero-speed drag rate-moment curve, its harmonic-linearization equivalent gain, global
  amplitude bound, sharp incremental slope restriction on $[0, 2 k_{02} \omega_{f,\max}]$, and
  origin secant sector bound on $[0, k_{02} \omega_{f,\max}]$.
* `Papers.arxiv_2507_05867.maxTorqueSlope_eq_two_mul_maxZeroSpeedTorque_div`,
  `Papers.arxiv_2507_05867.maxTorqueSlope_ne_maxZeroSpeedTorque_div`,
  `Papers.arxiv_2507_05867.saturatedZeroSpeedTorque_diff_quotient_mid_max`,
  `Papers.arxiv_2507_05867.saturatedZeroSpeedTorque_exceeds_secant_slope`,
  `Papers.arxiv_2507_05867.saturatedZeroSpeedTorque_model_counterexample`,
  `Papers.arxiv_2507_05867.not_slopeRestricted_secant_saturatedZeroSpeedTorque`:
  resolution of the factor-of-$2$ discrepancy in Eq. (10) between the true maximum incremental
  slope $k_f = 2 k_{02} \omega_{f,\max}$ and the origin secant ratio $h_{\max} / \omega_{f,\max}$.

## Source correspondence

* Section 3.1, Eq. (7)–(8):
  `proposedLinearController`, `desiredFinRate`, `firstOrderActuatorRHS_proposedLinearController`,
  `proposedLinearController_reduction_iff`, `proposedLinearController_reduction_zero_damping`,
  `abs_desiredFinRate_le`, `finAngle_saturation_avoidance_of_damped_ode`,
  `finAngle_and_rate_within_actuator_limits`.
* Section 3.2, Eq. (9)–(10) and Fig. 3: `unsatZeroSpeedTorque`, `maxZeroSpeedTorque`,
  `maxTorqueSlope`,
  `saturatedZeroSpeedTorque`, `saturatedZeroSpeedTorque_of_abs_le`,
  `saturatedZeroSpeedTorque_of_ge`, `saturatedZeroSpeedTorque_of_le_neg`,
  `abs_saturatedZeroSpeedTorque_le`, `saturatedZeroSpeedTorque_slope_bound_ordered`,
  `saturatedZeroSpeedTorque_diff_quotient_bounds`, `slopeRestricted_saturatedZeroSpeedTorque`,
  `saturatedZeroSpeedTorque_secant_bounds`, `maxTorqueSlope_eq_two_mul_maxZeroSpeedTorque_div`,
  `maxTorqueSlope_ne_maxZeroSpeedTorque_div`, `saturatedZeroSpeedTorque_diff_quotient_mid_max`,
  `saturatedZeroSpeedTorque_exceeds_secant_slope`, `saturatedZeroSpeedTorque_model_counterexample`,
  `not_slopeRestricted_secant_saturatedZeroSpeedTorque`.
* Section 3.4 (harmonic linearization of $h(\omega_f)$):
  `unsatZeroSpeedTorque_describing_function_gain`.

## Formalization Notes

* In Section 3.2 (`main_LONG.tex`, line 266), Eq. (10) states the global incremental slope upper
  bound for the saturated rate-moment curve $h(\omega_f)$ as
  $k_f := 2 k_{02} \omega_{f,\max} = h_{\max} / \omega_{f,\max}$. Since
  $h_{\max} = k_{02} \omega_{f,\max}^2$, we have
  $k_f = 2 (h_{\max} / \omega_{f,\max}) \ne h_{\max} / \omega_{f,\max}$ for all $k_{02} > 0$ and
  $\omega_{f,\max} > 0$. The true global incremental slope bound is $k_f = 2 k_{02} \omega_{f,\max}$
  (`slopeRestricted_saturatedZeroSpeedTorque`), whereas $h_{\max} / \omega_{f,\max}$ is only the
  origin secant bound (`saturatedZeroSpeedTorque_secant_bounds`) and fails as an incremental slope
  bound on $[\omega_{f,\max}/2, \omega_{f,\max}]$
  (`not_slopeRestricted_secant_saturatedZeroSpeedTorque`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_05867

open MeasureTheory

/-! ## Section 3.1: Proposed Linear Controller and Saturation Avoidance -/

/-- Proposed linear fin-angle command law
$u(t) = (1 - T_\delta c)\delta_f(t) - T_\delta (k_p \theta(t) + k_d \dot\theta(t))$ with actuator
time constant $T_\delta$, fin-angle damping coefficient $c$, and roll PD gains $(k_p, k_d)$. -/
def proposedLinearController (T_δ c k_p k_d δ_f θ θ' : ℝ) : ℝ :=
  (1 - T_δ * c) * δ_f - T_δ * (k_p * θ + k_d * θ')

/-- Definitional expansion of `proposedLinearController`. -/
theorem proposedLinearController_def (T_δ c k_p k_d δ_f θ θ' : ℝ) :
    proposedLinearController T_δ c k_p k_d δ_f θ θ' =
      (1 - T_δ * c) * δ_f - T_δ * (k_p * θ + k_d * θ') := by rfl

/-- Desired fin angular rate command $\omega_f^*(t) = -k_p \theta(t) - k_d \dot\theta(t)$. -/
def desiredFinRate (k_p k_d θ θ' : ℝ) : ℝ := -k_p * θ - k_d * θ'

/-- Definitional expansion of `desiredFinRate`. -/
theorem desiredFinRate_def (k_p k_d θ θ' : ℝ) :
    desiredFinRate k_p k_d θ θ' = -k_p * θ - k_d * θ' := by rfl

/-- At zero roll angle and zero roll rate, the desired fin angular rate vanishes. -/
@[simp, grind =]
theorem desiredFinRate_zero (k_p k_d : ℝ) : desiredFinRate k_p k_d 0 0 = 0 := by
  rw [desiredFinRate_def]
  ring

/-- Substituting the proposed linear controller into the first-order actuator right-hand side
$(u - \delta_f) / T_\delta$ cancels $T_\delta \ne 0$ and yields $\omega_f^* - c \delta_f$. -/
theorem firstOrderActuatorRHS_proposedLinearController
    {T_δ : ℝ} (hT : T_δ ≠ 0) (c k_p k_d δ_f θ θ' : ℝ) :
    firstOrderActuatorRHS T_δ (proposedLinearController T_δ c k_p k_d δ_f θ θ') δ_f =
      desiredFinRate k_p k_d θ θ' - c * δ_f := by
  rw [firstOrderActuatorRHS_def, proposedLinearController_def, desiredFinRate_def]
  field_simp [hT]
  ring

/-- Equivalence between the first-order actuator ODE driven by `proposedLinearController` and the
damped fin-angle equation
$\dot\delta_f + c \delta_f = \omega_f^* = -k_p \theta - k_d \dot\theta$. -/
theorem proposedLinearController_reduction_iff
    {T_δ : ℝ} (hT : T_δ ≠ 0) (c k_p k_d δ_f δ_f' θ θ' : ℝ) :
    δ_f' = firstOrderActuatorRHS T_δ (proposedLinearController T_δ c k_p k_d δ_f θ θ') δ_f ↔
      δ_f' + c * δ_f = desiredFinRate k_p k_d θ θ' := by
  rw [firstOrderActuatorRHS_proposedLinearController hT]
  constructor <;> intro h <;> linarith

/-- When $c = 0$ and the actuator obeys the first-order model, the fin angular rate directly tracks
the desired fin angular rate $\dot\delta_f = \omega_f^*$. -/
theorem proposedLinearController_reduction_zero_damping
    {T_δ : ℝ} (hT : T_δ ≠ 0) (k_p k_d δ_f δ_f' θ θ' : ℝ) :
    δ_f' = firstOrderActuatorRHS T_δ (proposedLinearController T_δ 0 k_p k_d δ_f θ θ') δ_f ↔
      δ_f' = desiredFinRate k_p k_d θ θ' := by
  simpa using proposedLinearController_reduction_iff hT 0 k_p k_d δ_f δ_f' θ θ'

/-- Amplitude bound $|\omega_f^*| \le |k_p| \Theta_{\max} + |k_d| \Omega_{\theta,\max}$ on the
desired fin angular rate when $|\theta| \le \Theta_{\max}$ and
$|\dot\theta| \le \Omega_{\theta,\max}$. -/
theorem abs_desiredFinRate_le {k_p k_d θ θ' Θ_max Ω_θ_max : ℝ}
    (hθ : |θ| ≤ Θ_max) (hθ' : |θ'| ≤ Ω_θ_max) :
    |desiredFinRate k_p k_d θ θ'| ≤ |k_p| * Θ_max + |k_d| * Ω_θ_max := by
  have heq : desiredFinRate k_p k_d θ θ' = -(k_p * θ + k_d * θ') := by
    rw [desiredFinRate_def]
    ring
  rw [heq, abs_neg]
  calc
    |k_p * θ + k_d * θ'| ≤ |k_p * θ| + |k_d * θ'| := abs_add_le _ _
    _ = |k_p| * |θ| + |k_d| * |θ'| := by rw [abs_mul, abs_mul]
    _ ≤ |k_p| * Θ_max + |k_d| * Ω_θ_max :=
      add_le_add (mul_le_mul_of_nonneg_left hθ (abs_nonneg k_p))
        (mul_le_mul_of_nonneg_left hθ' (abs_nonneg k_d))

/-- One-dimensional differential inequality helper: if $f(0) \le 0$ and $f'(s) \le 0$ on $[0, T]$,
then $f(t) \le 0$ for all $t \in [0, T]$. -/
private theorem nonpos_of_hasDerivAt_nonpos {T : ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ s ∈ Set.Icc 0 T, HasDerivAt f (f' s) s)
    (h0 : f 0 ≤ 0) (hnonpos : ∀ s ∈ Set.Icc 0 T, f' s ≤ 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : f t ≤ 0 :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    h0 continuousOn_const (fun s _ => hasDerivWithinAt_const s (Set.Ici s) 0)
    (fun s hs => hnonpos s (Set.Ico_subset_Icc_self hs)) ht

/-- Forward invariance and saturation-avoidance bound for the damped fin-angle dynamics
$\dot\delta_f(t) + c \delta_f(t) = \omega_f^*(t)$ with $c > 0$: if
$|\delta_f(0)| \le \Omega_{\max}/c$ and $|\omega_f^*(t)| \le \Omega_{\max}$ on $[0, T]$, then
$|\delta_f(t)| \le \Omega_{\max}/c$ and $|\dot\delta_f(t)| \le 2 \Omega_{\max}$ for all
$t \in [0, T]$. -/
theorem finAngle_saturation_avoidance_of_damped_ode
    {c T Ω_max : ℝ} (hc : 0 < c)
    {δ_f δ_f' ω_star : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt δ_f (δ_f' t) t)
    (hode : ∀ t ∈ Set.Icc 0 T, δ_f' t + c * δ_f t = ω_star t)
    (hinit : |δ_f 0| ≤ Ω_max / c)
    (hω : ∀ t ∈ Set.Icc 0 T, |ω_star t| ≤ Ω_max)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |δ_f t| ≤ Ω_max / c ∧ |δ_f' t| ≤ 2 * Ω_max := by
  rcases abs_le.mp hinit with ⟨hinit_low, hinit_high⟩
  have h_upper : δ_f t ≤ Ω_max / c := by
    let f_pos : ℝ → ℝ := fun s => Real.exp (c * s) * (δ_f s - Ω_max / c)
    have hf_deriv : ∀ s ∈ Set.Icc 0 T,
        HasDerivAt f_pos (Real.exp (c * s) * (ω_star s - Ω_max)) s := by
      intro s hs
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (c * u)) (Real.exp (c * s) * c) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
      have hδ : HasDerivAt (fun u : ℝ => δ_f u - Ω_max / c) (δ_f' s) s :=
        (hderiv s hs).sub_const (Ω_max / c)
      convert hexp.mul hδ using 1
      calc
        Real.exp (c * s) * (ω_star s - Ω_max)
            = Real.exp (c * s) * (δ_f' s + c * δ_f s - c * (Ω_max / c)) := by
              rw [← hode s hs, mul_div_cancel₀ Ω_max hc.ne']
        _ = Real.exp (c * s) * c * (δ_f s - Ω_max / c) + Real.exp (c * s) * δ_f' s := by ring
    have hft : f_pos t ≤ 0 := nonpos_of_hasDerivAt_nonpos hf_deriv
      (by simp [f_pos]; linarith)
      (fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (abs_le.mp (hω s hs)).2)) ht
    have hsub : δ_f t - Ω_max / c ≤ 0 := nonpos_of_mul_nonpos_right hft (Real.exp_pos _)
    linarith
  have h_lower : -(Ω_max / c) ≤ δ_f t := by
    let f_neg : ℝ → ℝ := fun s => Real.exp (c * s) * (-δ_f s - Ω_max / c)
    have hf_deriv : ∀ s ∈ Set.Icc 0 T,
        HasDerivAt f_neg (Real.exp (c * s) * (-ω_star s - Ω_max)) s := by
      intro s hs
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (c * u)) (Real.exp (c * s) * c) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
      have hδ : HasDerivAt (fun u : ℝ => -δ_f u - Ω_max / c) (-δ_f' s) s :=
        (hderiv s hs).neg.sub_const (Ω_max / c)
      convert hexp.mul hδ using 1
      calc
        Real.exp (c * s) * (-ω_star s - Ω_max)
            = Real.exp (c * s) * (-(δ_f' s + c * δ_f s) - c * (Ω_max / c)) := by
              rw [← hode s hs, mul_div_cancel₀ Ω_max hc.ne']
        _ = Real.exp (c * s) * c * (-δ_f s - Ω_max / c) +
              Real.exp (c * s) * (-δ_f' s) := by ring
    have hft : f_neg t ≤ 0 := nonpos_of_hasDerivAt_nonpos hf_deriv
      (by simp [f_neg]; linarith)
      (fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [(abs_le.mp (hω s hs)).1])) ht
    have hsub : -δ_f t - Ω_max / c ≤ 0 := nonpos_of_mul_nonpos_right hft (Real.exp_pos _)
    linarith
  have hδ_abs : |δ_f t| ≤ Ω_max / c := abs_le.mpr ⟨h_lower, h_upper⟩
  refine ⟨hδ_abs, ?_⟩
  have hδ'_eq : δ_f' t = ω_star t - c * δ_f t := by linarith [hode t ht]
  rw [hδ'_eq]
  calc
    |ω_star t - c * δ_f t| ≤ |ω_star t| + |c * δ_f t| := abs_sub _ _
    _ = |ω_star t| + c * |δ_f t| := by rw [abs_mul, abs_of_pos hc]
    _ ≤ Ω_max + c * (Ω_max / c) :=
      add_le_add (hω t ht) (mul_le_mul_of_nonneg_left hδ_abs hc.le)
    _ = 2 * Ω_max := by rw [mul_div_cancel₀ Ω_max hc.ne']; ring

/-- Choosing the controller gains so that $\Omega_{\max} \le c \delta_{f,\max}$ and
$2 \Omega_{\max} \le \omega_{f,\max}$ guarantees both fin-angle saturation avoidance
($|\delta_f(t)| \le \delta_{f,\max}$) and fin-rate saturation avoidance
($|\dot\delta_f(t)| \le \omega_{f,\max}$) on $[0, T]$. -/
theorem finAngle_and_rate_within_actuator_limits
    {c T Ω_max δ_fmax ω_fmax : ℝ} (hc : 0 < c)
    (hΩ_angle : Ω_max ≤ c * δ_fmax) (hΩ_rate : 2 * Ω_max ≤ ω_fmax)
    {δ_f δ_f' ω_star : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivAt δ_f (δ_f' t) t)
    (hode : ∀ t ∈ Set.Icc 0 T, δ_f' t + c * δ_f t = ω_star t)
    (hinit : |δ_f 0| ≤ Ω_max / c)
    (hω : ∀ t ∈ Set.Icc 0 T, |ω_star t| ≤ Ω_max)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |δ_f t| ≤ δ_fmax ∧ |δ_f' t| ≤ ω_fmax := by
  rcases finAngle_saturation_avoidance_of_damped_ode hc hderiv hode hinit hω ht with ⟨h1, h2⟩
  refine ⟨le_trans h1 ((div_le_iff₀ hc).mpr (by linarith)), le_trans h2 hΩ_rate⟩

/-! ## Section 3.2 & 3.4: Saturated Zero-Speed Drag Rate-Moment Curve and Slope Bounds -/

/-- Unsaturated inertia-scaled zero-speed drag control torque
$m_u(\omega_f) = k_{02} \omega_f |\omega_f|$. -/
def unsatZeroSpeedTorque (k₀₂ ω_f : ℝ) : ℝ := k₀₂ * ω_f * |ω_f|

/-- Definitional expansion of `unsatZeroSpeedTorque`. -/
theorem unsatZeroSpeedTorque_def (k₀₂ ω_f : ℝ) :
    unsatZeroSpeedTorque k₀₂ ω_f = k₀₂ * ω_f * |ω_f| := by rfl

/-- At zero fin angular rate, the unsaturated zero-speed drag torque vanishes. -/
@[simp, grind =]
theorem unsatZeroSpeedTorque_zero (k₀₂ : ℝ) : unsatZeroSpeedTorque k₀₂ 0 = 0 := by
  rw [unsatZeroSpeedTorque_def]
  simp

/-- The unsaturated zero-speed drag torque is an odd function of fin angular rate. -/
@[simp, grind =]
theorem unsatZeroSpeedTorque_neg (k₀₂ ω_f : ℝ) :
    unsatZeroSpeedTorque k₀₂ (-ω_f) = -unsatZeroSpeedTorque k₀₂ ω_f := by
  rw [unsatZeroSpeedTorque_def, unsatZeroSpeedTorque_def, abs_neg]
  ring

/-- Harmonic-linearization (describing-function) equivalent linear gain of the unsaturated
zero-speed drag torque $m_u(\omega_f) = k_{02} \omega_f |\omega_f|$ under a sinusoidal fin-rate
input $\omega_f(t) = A \sin t$ with amplitude $A > 0$:
$\frac{1}{\pi A} \int_0^{2\pi} m_u(A \sin t) \sin t \, dt = \frac{8}{3\pi} k_{02} A$. -/
theorem unsatZeroSpeedTorque_describing_function_gain {A : ℝ} (hA : 0 < A) (k₀₂ : ℝ) :
    (1 / (Real.pi * A)) *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          unsatZeroSpeedTorque k₀₂ (A * Real.sin t) * Real.sin t) =
      (8 / (3 * Real.pi)) * k₀₂ * A := by
  have heq :
      (fun t => unsatZeroSpeedTorque k₀₂ (A * Real.sin t) * Real.sin t) =
        (fun t => nonlinearRollDamping 0 k₀₂ (A * Real.sin t) * Real.sin t) := by
    funext t
    rw [unsatZeroSpeedTorque_def, nonlinearRollDamping_def]
    ring
  rw [heq, describingFunctionDampingCoeff_eq_full_period_projection hA 0 k₀₂,
    describingFunctionDampingCoeff_def, abs_of_pos hA]
  ring

/-- Maximal saturated inertia-scaled zero-speed drag torque
$h_{\max} = k_{02} \omega_{f,\max}^2$. -/
def maxZeroSpeedTorque (k₀₂ ω_fmax : ℝ) : ℝ := k₀₂ * ω_fmax ^ 2

/-- Definitional expansion of `maxZeroSpeedTorque`. -/
theorem maxZeroSpeedTorque_def (k₀₂ ω_fmax : ℝ) :
    maxZeroSpeedTorque k₀₂ ω_fmax = k₀₂ * ω_fmax ^ 2 := by rfl

/-- Maximal incremental slope $k_f = 2 k_{02} \omega_{f,\max}$ of the saturated zero-speed drag
rate-moment characteristic $h(\omega_f)$. -/
def maxTorqueSlope (k₀₂ ω_fmax : ℝ) : ℝ := 2 * k₀₂ * ω_fmax

/-- Definitional expansion of `maxTorqueSlope`. -/
theorem maxTorqueSlope_def (k₀₂ ω_fmax : ℝ) :
    maxTorqueSlope k₀₂ ω_fmax = 2 * k₀₂ * ω_fmax := by rfl

/-- Saturated zero-speed drag rate-moment curve
$h(\omega_f) = k_{02} \, \mathrm{symmClamp}(\omega_{f,\max}, \omega_f) \,
|\mathrm{symmClamp}(\omega_{f,\max}, \omega_f)|$, equal to $k_{02} \omega_f |\omega_f|$ on
$[-\omega_{f,\max}, \omega_{f,\max}]$ and saturated at $\pm h_{\max} = \pm k_{02} \omega_{f,\max}^2$
outside. -/
def saturatedZeroSpeedTorque (k₀₂ ω_fmax ω_f : ℝ) : ℝ :=
  unsatZeroSpeedTorque k₀₂ (symmClamp ω_fmax ω_f)

/-- Definitional expansion of `saturatedZeroSpeedTorque`. -/
theorem saturatedZeroSpeedTorque_def (k₀₂ ω_fmax ω_f : ℝ) :
    saturatedZeroSpeedTorque k₀₂ ω_fmax ω_f =
      unsatZeroSpeedTorque k₀₂ (symmClamp ω_fmax ω_f) := by rfl

/-- At zero fin angular rate, the saturated zero-speed drag torque vanishes for
$\omega_{f,\max} \ge 0$. -/
@[simp, grind =]
theorem saturatedZeroSpeedTorque_zero {ω_fmax : ℝ} (hω : 0 ≤ ω_fmax) (k₀₂ : ℝ) :
    saturatedZeroSpeedTorque k₀₂ ω_fmax 0 = 0 := by
  rw [saturatedZeroSpeedTorque_def, symmClamp_zero hω, unsatZeroSpeedTorque_zero]

/-- The saturated rate-moment curve $h(\omega_f)$ is an odd function of $\omega_f$ for
$\omega_{f,\max} \ge 0$. -/
@[simp, grind =]
theorem saturatedZeroSpeedTorque_neg {ω_fmax : ℝ} (hω : 0 ≤ ω_fmax) (k₀₂ ω_f : ℝ) :
    saturatedZeroSpeedTorque k₀₂ ω_fmax (-ω_f) =
      -saturatedZeroSpeedTorque k₀₂ ω_fmax ω_f := by
  rw [saturatedZeroSpeedTorque_def, symmClamp_neg hω, unsatZeroSpeedTorque_neg,
    saturatedZeroSpeedTorque_def]

/-- On the unsaturated interval $|\omega_f| \le \omega_{f,\max}$, the saturated torque agrees with
$k_{02} \omega_f |\omega_f|$. -/
theorem saturatedZeroSpeedTorque_of_abs_le {ω_fmax ω_f : ℝ} (h : |ω_f| ≤ ω_fmax) (k₀₂ : ℝ) :
    saturatedZeroSpeedTorque k₀₂ ω_fmax ω_f = unsatZeroSpeedTorque k₀₂ ω_f := by
  rw [saturatedZeroSpeedTorque_def, symmClamp_of_abs_le h]

/-- For $\omega_f \ge \omega_{f,\max} \ge 0$, the torque saturates at $h_{\max}$. -/
theorem saturatedZeroSpeedTorque_of_ge {ω_fmax ω_f : ℝ}
    (hω : 0 ≤ ω_fmax) (h : ω_fmax ≤ ω_f) (k₀₂ : ℝ) :
    saturatedZeroSpeedTorque k₀₂ ω_fmax ω_f = maxZeroSpeedTorque k₀₂ ω_fmax := by
  rw [saturatedZeroSpeedTorque_def, symmClamp_of_ge hω h, unsatZeroSpeedTorque_def,
    abs_of_nonneg hω, maxZeroSpeedTorque_def]
  ring

/-- For $\omega_f \le -\omega_{f,\max}$ (with $\omega_{f,\max} \ge 0$), the torque saturates at
$-h_{\max}$. -/
theorem saturatedZeroSpeedTorque_of_le_neg {ω_fmax ω_f : ℝ}
    (hω : 0 ≤ ω_fmax) (h : ω_f ≤ -ω_fmax) (k₀₂ : ℝ) :
    saturatedZeroSpeedTorque k₀₂ ω_fmax ω_f = -maxZeroSpeedTorque k₀₂ ω_fmax := by
  rw [saturatedZeroSpeedTorque_def, symmClamp_of_le_neg hω h, unsatZeroSpeedTorque_def,
    abs_neg, abs_of_nonneg hω, maxZeroSpeedTorque_def]
  ring

/-- Global amplitude bound $|h(\omega_f)| \le h_{\max} = k_{02} \omega_{f,\max}^2$ for
$k_{02} \ge 0$ and $\omega_{f,\max} \ge 0$. -/
theorem abs_saturatedZeroSpeedTorque_le {k₀₂ ω_fmax : ℝ}
    (hk : 0 ≤ k₀₂) (hω : 0 ≤ ω_fmax) (ω_f : ℝ) :
    |saturatedZeroSpeedTorque k₀₂ ω_fmax ω_f| ≤ maxZeroSpeedTorque k₀₂ ω_fmax := by
  rw [saturatedZeroSpeedTorque_def, unsatZeroSpeedTorque_def, maxZeroSpeedTorque_def]
  have hclamp : |symmClamp ω_fmax ω_f| ≤ ω_fmax := abs_symmClamp_le hω ω_f
  rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg hk]
  have hsq : |symmClamp ω_fmax ω_f| * |symmClamp ω_fmax ω_f| ≤ ω_fmax ^ 2 := by
    nlinarith [abs_nonneg (symmClamp ω_fmax ω_f)]
  nlinarith

/-- Auxiliary increment bound for the signed quadratic function $u \mapsto u |u|$ on
$[-M, M]$: for $u_2 \le u_1$ with $|u_1|, |u_2| \le M$, we have
$0 \le u_1 |u_1| - u_2 |u_2| \le 2 M (u_1 - u_2)$. -/
private theorem abs_mul_self_sub_bounds {M u₁ u₂ : ℝ}
    (hu₁ : |u₁| ≤ M) (hu₂ : |u₂| ≤ M) (h21 : u₂ ≤ u₁) :
    0 ≤ u₁ * |u₁| - u₂ * |u₂| ∧ u₁ * |u₁| - u₂ * |u₂| ≤ 2 * M * (u₁ - u₂) := by
  rcases abs_le.mp hu₁ with ⟨hu₁_low, hu₁_high⟩
  rcases abs_le.mp hu₂ with ⟨hu₂_low, hu₂_high⟩
  rcases le_total 0 u₂ with h_u2 | h_u2
  · have h_u1 : 0 ≤ u₁ := le_trans h_u2 h21
    rw [abs_of_nonneg h_u1, abs_of_nonneg h_u2]
    refine ⟨by nlinarith, ?_⟩
    have hsum : u₁ + u₂ ≤ 2 * M := by linarith
    have hdiff : 0 ≤ u₁ - u₂ := sub_nonneg.mpr h21
    nlinarith
  · rcases le_total 0 u₁ with h_u1 | h_u1
    · rw [abs_of_nonneg h_u1, abs_of_nonpos h_u2]
      refine ⟨by nlinarith, ?_⟩
      have hM : 0 ≤ M := le_trans h_u1 hu₁_high
      have h1 : u₁ * u₁ ≤ 2 * M * u₁ := by nlinarith
      have h2 : -(u₂ * -u₂) ≤ 2 * M * (-u₂) := by nlinarith
      linarith
    · rw [abs_of_nonpos h_u1, abs_of_nonpos h_u2]
      refine ⟨by nlinarith, ?_⟩
      have hsum : -u₁ - u₂ ≤ 2 * M := by linarith
      have hdiff : 0 ≤ u₁ - u₂ := sub_nonneg.mpr h21
      nlinarith

/-- Ordered incremental slope bound for the saturated zero-speed drag rate-moment curve: for
$k_{02} \ge 0$, $\omega_{f,\max} \ge 0$, and $\omega_2 \le \omega_1$,
$0 \le h(\omega_1) - h(\omega_2) \le k_f (\omega_1 - \omega_2)$ with
$k_f = 2 k_{02} \omega_{f,\max}$. -/
theorem saturatedZeroSpeedTorque_slope_bound_ordered
    {k₀₂ ω_fmax : ℝ} (hk : 0 ≤ k₀₂) (hω : 0 ≤ ω_fmax)
    {ω₁ ω₂ : ℝ} (h21 : ω₂ ≤ ω₁) :
    0 ≤ saturatedZeroSpeedTorque k₀₂ ω_fmax ω₁ - saturatedZeroSpeedTorque k₀₂ ω_fmax ω₂ ∧
      saturatedZeroSpeedTorque k₀₂ ω_fmax ω₁ - saturatedZeroSpeedTorque k₀₂ ω_fmax ω₂ ≤
        maxTorqueSlope k₀₂ ω_fmax * (ω₁ - ω₂) := by
  let u₁ := symmClamp ω_fmax ω₁
  let u₂ := symmClamp ω_fmax ω₂
  have hclamp := symmClamp_sub_le_sub ω_fmax h21
  have hu21 : u₂ ≤ u₁ := sub_nonneg.mp hclamp.1
  have hu₁ : |u₁| ≤ ω_fmax := abs_symmClamp_le hω ω₁
  have hu₂ : |u₂| ≤ ω_fmax := abs_symmClamp_le hω ω₂
  rcases abs_mul_self_sub_bounds hu₁ hu₂ hu21 with ⟨hquad_nonneg, hquad_le⟩
  have hdiff_eq :
      saturatedZeroSpeedTorque k₀₂ ω_fmax ω₁ - saturatedZeroSpeedTorque k₀₂ ω_fmax ω₂ =
        k₀₂ * (u₁ * |u₁| - u₂ * |u₂|) := by
    rw [saturatedZeroSpeedTorque_def, saturatedZeroSpeedTorque_def,
      unsatZeroSpeedTorque_def, unsatZeroSpeedTorque_def]
    ring
  rw [hdiff_eq]
  refine ⟨mul_nonneg hk hquad_nonneg, ?_⟩
  calc
    k₀₂ * (u₁ * |u₁| - u₂ * |u₂|)
        ≤ k₀₂ * (2 * ω_fmax * (u₁ - u₂)) := mul_le_mul_of_nonneg_left hquad_le hk
    _ = maxTorqueSlope k₀₂ ω_fmax * (u₁ - u₂) := by rw [maxTorqueSlope_def]; ring
    _ ≤ maxTorqueSlope k₀₂ ω_fmax * (ω₁ - ω₂) := by
          have hkf : 0 ≤ maxTorqueSlope k₀₂ ω_fmax := by rw [maxTorqueSlope_def]; positivity
          exact mul_le_mul_of_nonneg_left hclamp.2 hkf

/-- Difference-quotient incremental slope restriction for the saturated zero-speed drag
rate-moment curve: for all $\omega_1 \ne \omega_2$,
$0 \le \frac{h(\omega_1) - h(\omega_2)}{\omega_1 - \omega_2} \le k_f = 2 k_{02} \omega_{f,\max}$. -/
theorem saturatedZeroSpeedTorque_diff_quotient_bounds
    {k₀₂ ω_fmax : ℝ} (hk : 0 ≤ k₀₂) (hω : 0 ≤ ω_fmax)
    {ω₁ ω₂ : ℝ} (hne : ω₁ ≠ ω₂) :
    0 ≤ (saturatedZeroSpeedTorque k₀₂ ω_fmax ω₁ -
          saturatedZeroSpeedTorque k₀₂ ω_fmax ω₂) / (ω₁ - ω₂) ∧
      (saturatedZeroSpeedTorque k₀₂ ω_fmax ω₁ -
          saturatedZeroSpeedTorque k₀₂ ω_fmax ω₂) / (ω₁ - ω₂) ≤
        maxTorqueSlope k₀₂ ω_fmax := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h12 : ω₁ ≤ ω₂ := hlt.le
    have hpos : 0 < ω₂ - ω₁ := sub_pos.mpr hlt
    rcases saturatedZeroSpeedTorque_slope_bound_ordered hk hω h12 with ⟨hlow, hhigh⟩
    have hquot_eq :
        (saturatedZeroSpeedTorque k₀₂ ω_fmax ω₁ -
            saturatedZeroSpeedTorque k₀₂ ω_fmax ω₂) / (ω₁ - ω₂) =
          (saturatedZeroSpeedTorque k₀₂ ω_fmax ω₂ -
            saturatedZeroSpeedTorque k₀₂ ω_fmax ω₁) / (ω₂ - ω₁) := by
      rw [← neg_sub (saturatedZeroSpeedTorque k₀₂ ω_fmax ω₂),
        ← neg_sub ω₂ ω₁, neg_div_neg_eq]
    rw [hquot_eq]
    exact ⟨div_nonneg hlow hpos.le, (div_le_iff₀ hpos).mpr hhigh⟩
  · have h21 : ω₂ ≤ ω₁ := hgt.le
    have hpos : 0 < ω₁ - ω₂ := sub_pos.mpr hgt
    rcases saturatedZeroSpeedTorque_slope_bound_ordered hk hω h21 with ⟨hlow, hhigh⟩
    exact ⟨div_nonneg hlow hpos.le, (div_le_iff₀ hpos).mpr hhigh⟩

/-- The saturated zero-speed drag rate-moment curve `saturatedZeroSpeedTorque k₀₂ ω_fmax` satisfies
`Dynamics.SlopeRestricted` on `[0, maxTorqueSlope k₀₂ ω_fmax]` with
`maxTorqueSlope k₀₂ ω_fmax = 2 * k₀₂ * ω_fmax` whenever `0 ≤ k₀₂` and `0 ≤ ω_fmax`. -/
theorem slopeRestricted_saturatedZeroSpeedTorque {k₀₂ ω_fmax : ℝ}
    (hk : 0 ≤ k₀₂) (hω : 0 ≤ ω_fmax) :
    Dynamics.SlopeRestricted (maxTorqueSlope k₀₂ ω_fmax)
      (saturatedZeroSpeedTorque k₀₂ ω_fmax) := by
  rw [Dynamics.slopeRestricted_def]
  exact fun _ _ h21 => saturatedZeroSpeedTorque_slope_bound_ordered hk hω h21

/-- Origin secant sector bound for the saturated zero-speed drag rate-moment curve: for every
$\omega_f \ne 0$,
$0 \le \frac{h(\omega_f)}{\omega_f} \le \frac{h_{\max}}{\omega_{f,\max}} =
k_{02} \omega_{f,\max}$. -/
theorem saturatedZeroSpeedTorque_secant_bounds
    {k₀₂ ω_fmax : ℝ} (hk : 0 ≤ k₀₂) (hω : 0 < ω_fmax)
    {ω_f : ℝ} (hne : ω_f ≠ 0) :
    0 ≤ saturatedZeroSpeedTorque k₀₂ ω_fmax ω_f / ω_f ∧
      saturatedZeroSpeedTorque k₀₂ ω_fmax ω_f / ω_f ≤
        maxZeroSpeedTorque k₀₂ ω_fmax / ω_fmax := by
  have hsec_eq : maxZeroSpeedTorque k₀₂ ω_fmax / ω_fmax = k₀₂ * ω_fmax := by
    rw [maxZeroSpeedTorque_def]
    field_simp [hω.ne']
  rw [hsec_eq]
  have h_pos_case : ∀ u : ℝ, 0 < u →
      0 ≤ saturatedZeroSpeedTorque k₀₂ ω_fmax u / u ∧
        saturatedZeroSpeedTorque k₀₂ ω_fmax u / u ≤ k₀₂ * ω_fmax := by
    intro u hu
    rcases le_total u ω_fmax with hle | hge
    · have habs : |u| ≤ ω_fmax := by rw [abs_of_pos hu]; exact hle
      rw [saturatedZeroSpeedTorque_of_abs_le habs, unsatZeroSpeedTorque_def,
        abs_of_pos hu, mul_div_cancel_right₀ _ hu.ne']
      exact ⟨mul_nonneg hk hu.le, mul_le_mul_of_nonneg_left hle hk⟩
    · rw [saturatedZeroSpeedTorque_of_ge hω.le hge, maxZeroSpeedTorque_def]
      refine ⟨div_nonneg (by positivity) hu.le, (div_le_iff₀ hu).mpr ?_⟩
      calc
        k₀₂ * ω_fmax ^ 2 = (k₀₂ * ω_fmax) * ω_fmax := by ring
        _ ≤ (k₀₂ * ω_fmax) * u := mul_le_mul_of_nonneg_left hge (mul_nonneg hk hω.le)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have h_odd :
        saturatedZeroSpeedTorque k₀₂ ω_fmax ω_f / ω_f =
          saturatedZeroSpeedTorque k₀₂ ω_fmax (-ω_f) / (-ω_f) := by
      rw [saturatedZeroSpeedTorque_neg hω.le, div_neg, neg_div, neg_neg]
    rw [h_odd]
    exact h_pos_case (-ω_f) (neg_pos.mpr hneg)
  · exact h_pos_case ω_f hpos

/-! ## Factor-of-2 Discrepancy Between Incremental Slope and Origin Secant Slope -/

/-- Exact relationship between the maximum incremental slope $k_f = 2 k_{02} \omega_{f,\max}$ and
the origin secant slope $h_{\max} / \omega_{f,\max} = k_{02} \omega_{f,\max}$: for
$\omega_{f,\max} \ne 0$, $k_f = 2 (h_{\max} / \omega_{f,\max})$. -/
theorem maxTorqueSlope_eq_two_mul_maxZeroSpeedTorque_div
    {ω_fmax : ℝ} (hω : ω_fmax ≠ 0) (k₀₂ : ℝ) :
    maxTorqueSlope k₀₂ ω_fmax = 2 * (maxZeroSpeedTorque k₀₂ ω_fmax / ω_fmax) := by
  rw [maxTorqueSlope_def, maxZeroSpeedTorque_def]
  field_simp [hω]

/-- For every $k_{02} > 0$ and $\omega_{f,\max} > 0$, the incremental slope bound
$k_f = 2 k_{02} \omega_{f,\max}$ does not equal the origin secant slope
$h_{\max} / \omega_{f,\max}$. -/
theorem maxTorqueSlope_ne_maxZeroSpeedTorque_div
    {k₀₂ ω_fmax : ℝ} (hk : 0 < k₀₂) (hω : 0 < ω_fmax) :
    maxTorqueSlope k₀₂ ω_fmax ≠ maxZeroSpeedTorque k₀₂ ω_fmax / ω_fmax := by
  rw [maxTorqueSlope_eq_two_mul_maxZeroSpeedTorque_div hω.ne']
  have hpos : 0 < maxZeroSpeedTorque k₀₂ ω_fmax / ω_fmax := by
    rw [maxZeroSpeedTorque_def]
    positivity
  linarith

/-- On the interval $[\omega_{f,\max}/2, \omega_{f,\max}]$, the difference quotient of the
saturated rate-moment curve $h(\omega_f)$ equals $\frac{3}{2} (h_{\max} / \omega_{f,\max})$. -/
theorem saturatedZeroSpeedTorque_diff_quotient_mid_max
    {ω_fmax : ℝ} (hω : 0 < ω_fmax) (k₀₂ : ℝ) :
    (saturatedZeroSpeedTorque k₀₂ ω_fmax ω_fmax -
        saturatedZeroSpeedTorque k₀₂ ω_fmax (ω_fmax / 2)) /
      (ω_fmax - ω_fmax / 2) =
      (3 / 2) * (maxZeroSpeedTorque k₀₂ ω_fmax / ω_fmax) := by
  have habs1 : |ω_fmax| ≤ ω_fmax := by rw [abs_of_pos hω]
  have habs2 : |ω_fmax / 2| ≤ ω_fmax := by rw [abs_of_pos (half_pos hω)]; linarith
  rw [saturatedZeroSpeedTorque_of_abs_le habs1, saturatedZeroSpeedTorque_of_abs_le habs2,
    unsatZeroSpeedTorque_def, unsatZeroSpeedTorque_def, maxZeroSpeedTorque_def,
    abs_of_pos hω, abs_of_pos (half_pos hω)]
  have hne : ω_fmax ≠ 0 := hω.ne'
  field_simp [hne]
  ring

/-- For every $k_{02} > 0$ and $\omega_{f,\max} > 0$, the difference quotient of $h(\omega_f)$
between $\omega_2 = \omega_{f,\max}/2$ and $\omega_1 = \omega_{f,\max}$ strictly exceeds the origin
secant ratio $h_{\max} / \omega_{f,\max}$, demonstrating that $h_{\max} / \omega_{f,\max}$ is not a
valid global incremental slope upper bound. -/
theorem saturatedZeroSpeedTorque_exceeds_secant_slope
    {k₀₂ ω_fmax : ℝ} (hk : 0 < k₀₂) (hω : 0 < ω_fmax) :
    maxZeroSpeedTorque k₀₂ ω_fmax / ω_fmax <
      (saturatedZeroSpeedTorque k₀₂ ω_fmax ω_fmax -
          saturatedZeroSpeedTorque k₀₂ ω_fmax (ω_fmax / 2)) /
        (ω_fmax - ω_fmax / 2) := by
  rw [saturatedZeroSpeedTorque_diff_quotient_mid_max hω]
  have hpos : 0 < maxZeroSpeedTorque k₀₂ ω_fmax / ω_fmax := by
    rw [maxZeroSpeedTorque_def]
    positivity
  linarith

/-- Concrete counterexample on the benchmark vessel and fin parameters
($k_{02} = 0.1078$ and $\omega_{f,\max} = 35\pi / 180\text{ rad/s}$): at
$\omega_1 = \omega_{f,\max}$ and $\omega_2 = \omega_{f,\max}/2$, the difference quotient of
`saturatedZeroSpeedTorque` strictly exceeds $h_{\max} / \omega_{f,\max}$. -/
theorem saturatedZeroSpeedTorque_model_counterexample :
    let k₀₂ : ℝ := 0.1078
    let ω_fmax : ℝ := 35 * Real.pi / 180
    let ω₁ : ℝ := ω_fmax
    let ω₂ : ℝ := ω_fmax / 2
    ω₁ ≠ ω₂ ∧
      maxZeroSpeedTorque k₀₂ ω_fmax / ω_fmax <
        (saturatedZeroSpeedTorque k₀₂ ω_fmax ω₁ -
            saturatedZeroSpeedTorque k₀₂ ω_fmax ω₂) /
          (ω₁ - ω₂) := by
  dsimp only
  have hk : (0 : ℝ) < 0.1078 := by norm_num
  have hω : (0 : ℝ) < 35 * Real.pi / 180 := by have := Real.pi_pos; positivity
  exact ⟨by linarith, saturatedZeroSpeedTorque_exceeds_secant_slope hk hω⟩

/-- For every `0 < k₀₂` and `0 < ω_fmax`, the saturated zero-speed drag rate-moment curve
`saturatedZeroSpeedTorque k₀₂ ω_fmax` is **not** slope-restricted with respect to the origin secant
ratio `maxZeroSpeedTorque k₀₂ ω_fmax / ω_fmax = h_max / ω_fmax`. -/
theorem not_slopeRestricted_secant_saturatedZeroSpeedTorque {k₀₂ ω_fmax : ℝ}
    (hk : 0 < k₀₂) (hω : 0 < ω_fmax) :
    ¬ Dynamics.SlopeRestricted (maxZeroSpeedTorque k₀₂ ω_fmax / ω_fmax)
      (saturatedZeroSpeedTorque k₀₂ ω_fmax) := by
  intro hsr
  have hne : ω_fmax ≠ ω_fmax / 2 := by linarith
  have hle := ((Dynamics.slopeRestricted_iff_div _ _).mp hsr ω_fmax (ω_fmax / 2) hne).2
  exact not_lt_of_ge hle (saturatedZeroSpeedTorque_exceeds_secant_slope hk hω)

end Papers.arxiv_2507_05867
