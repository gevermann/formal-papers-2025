module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstić, Kwang Hak Kim, and
   Velimir Todorovski, "Half-Global Deadbeat Parking for Dubins Vehicle", arXiv:2509.25571 (v1),
   https://arxiv.org/abs/2509.25571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_25571.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Distance-as-Time Normal Forms, Feedback Linearization, and Zero Dynamics

Formalization of Section V of `arXiv:2509.25571v1` ("Interpretation of the Designs with Distance in
the Role of Time"), establishing the advancing distance time scales, reparametrized linear and
time-varying normal forms, the local feedback-linearizing diffeomorphism, and the scaled-time zero
dynamics with finite-time horizon bounds for the polar Dubins and unicycle models:

1. **Distance-based advancing time scales**: logarithmic distance time `logDistTime` ($\tau =
   \ln(\rho_0 / \rho)$) and inverse distance time `invDistTime` ($\sigma = 1 / \rho$), together with
   their forward time derivatives along polar unicycle trajectories
   (`IsPolarUnicycleSolOn.hasDerivWithinAt_logDistTime`,
   `IsPolarUnicycleSolOn.hasDerivWithinAt_invDistTime`).
2. **Logarithmic-distance double-integrator normal form**: exact chain-rule reparametrization of
   $(\delta, \tan\gamma)$ with respect to $\ln(\rho_0 / \rho)$ into the linear double integrator
   $d\delta / d\tau = \tan\gamma$, $d(\tan\gamma) / d\tau = -\bar{\omega}$
   (`deriv_wrt_logDistTime_double_integrator`).
3. **Inverse-distance normal forms**: reparametrization of $(\delta, \tan\gamma)$ with respect to $1
   / \rho$ (`deriv_wrt_invDistTime_linear`), the double-angle secant-tangent identity
   (`inv_cos_half_sq_eq_two_tan_half_div_sin`), and the constrained polar-angle ODE for $2
   \tan(\delta / 2)$ with respect to $1 / \rho$ (`deriv_two_tan_half_wrt_invDistTime`).
4. **Feedback-linearization diffeomorphism and zero dynamics**: the smooth coordinate charts
   `dubinsFeedbackLinMap` and `dubinsFeedbackLinInv` between $\mathbb{R} \times (-\pi / 2, \pi / 2)$
   and $\mathbb{R}^2$, the scaled-time zero dynamics ODE with respect to $\ln(\rho_0 / \rho)$
   (`deriv_scaled_time_wrt_logDistTime`), the finite-time zero-dynamics state and horizon bound
   (`zero_dynamics_time_lt_horizon`), and a concrete radial trajectory witness
   (`timeScale_zero_dynamics_witness`).

## Main declarations

* `logDistTime`, `logDistTime_def`, `logDistTime_self`, `exp_neg_logDistTime`
* `invDistTime`, `invDistTime_def`, `invDistTime_apply`
* `IsPolarUnicycleSolOn.hasDerivWithinAt_logDistTime`,
  `IsPolarUnicycleSolOn.hasDerivWithinAt_invDistTime`
* `deriv_wrt_logDistTime_double_integrator`
* `deriv_wrt_invDistTime_linear`, `inv_cos_half_sq_eq_two_tan_half_div_sin`,
  `deriv_two_tan_half_wrt_invDistTime`
* `dubinsFeedbackLinMap`, `dubinsFeedbackLinMap_def`, `dubinsFeedbackLinMap_fst`,
  `dubinsFeedbackLinMap_snd`, `dubinsFeedbackLinInv`, `dubinsFeedbackLinInv_def`,
  `dubinsFeedbackLinInv_fst`, `dubinsFeedbackLinInv_snd`,
  `dubinsFeedbackLinInv_dubinsFeedbackLinMap`, `dubinsFeedbackLinMap_dubinsFeedbackLinInv`,
  `mapsTo_dubinsFeedbackLinInv`, `bijOn_dubinsFeedbackLinMap`, `contDiffOn_dubinsFeedbackLinMap`,
  `contDiff_dubinsFeedbackLinInv`
* `deriv_scaled_time_wrt_logDistTime`, `zero_dynamics_time_lt_horizon`,
  `timeScale_zero_dynamics_witness`

## Source correspondence

* Advancing time scales $\ln(\rho_0 / \rho)$ and $1 / \rho$ (Section V): `logDistTime`,
  `invDistTime`, `exp_neg_logDistTime`, `IsPolarUnicycleSolOn.hasDerivWithinAt_logDistTime`,
  `IsPolarUnicycleSolOn.hasDerivWithinAt_invDistTime`.
* `\eqref{eq-modellnrho0rho}`: `deriv_wrt_logDistTime_double_integrator`.
* `\eqref{eq-model1rho}`: `deriv_wrt_invDistTime_linear`.
* `\eqref{eq-modelrhotandelta}`: `inv_cos_half_sq_eq_two_tan_half_div_sin`,
  `deriv_two_tan_half_wrt_invDistTime`, `deriv_wrt_invDistTime_linear`.
* Feedback-linearization diffeomorphism $(\delta, \gamma) \mapsto (\delta, \tan\gamma)$ on $|\gamma|
  < \pi / 2$ and zero dynamics (Section V, following `\eqref{eq-third-controller1}`):
  `dubinsFeedbackLinMap`, `dubinsFeedbackLinInv`, `dubinsFeedbackLinInv_dubinsFeedbackLinMap`,
  `dubinsFeedbackLinMap_dubinsFeedbackLinInv`, `mapsTo_dubinsFeedbackLinInv`,
  `bijOn_dubinsFeedbackLinMap`, `contDiffOn_dubinsFeedbackLinMap`, `contDiff_dubinsFeedbackLinInv`,
  `deriv_scaled_time_wrt_logDistTime`, `zero_dynamics_time_lt_horizon`,
  `timeScale_zero_dynamics_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_25571

open Filter Function Metric Set Topology ODE

/-! ## 1. Distance-Based Advancing Time Scales -/

section TimeScales

/-- Logarithmic distance-to-target advancing time scale $\tau = \ln(\rho_0 / \rho)$. -/
noncomputable def logDistTime (ρ₀ ρ : ℝ) : ℝ := Real.log (ρ₀ / ρ)

/-- Defining equality for `Papers.arxiv_2509_25571.logDistTime`. -/
theorem logDistTime_def (ρ₀ ρ : ℝ) : logDistTime ρ₀ ρ = Real.log (ρ₀ / ρ) := rfl

/-- At the initial radial distance `ρ = ρ₀` (`ρ₀ ≠ 0`), `Papers.arxiv_2509_25571.logDistTime ρ₀ ρ₀
= 0`. -/
@[simp, grind =]
theorem logDistTime_self {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) : logDistTime ρ₀ ρ₀ = 0 := by
  rw [logDistTime_def, div_self hρ₀, Real.log_one]

/-- Exponential identity $\exp(-\ln(\rho_0 / \rho)) = \rho / \rho_0$ for `0 < ρ₀` and `0 < ρ`. -/
theorem exp_neg_logDistTime {ρ₀ ρ : ℝ} (hρ₀ : 0 < ρ₀) (hρ : 0 < ρ) :
    Real.exp (-logDistTime ρ₀ ρ) = ρ / ρ₀ := by
  rw [logDistTime_def, ← Real.log_inv, inv_div, Real.exp_log (div_pos hρ hρ₀)]

/-- Inverse radial distance advancing time scale $\sigma = 1 / \rho$. -/
noncomputable def invDistTime (ρ : ℝ) : ℝ := 1 / ρ

/-- Defining equality for `Papers.arxiv_2509_25571.invDistTime`. -/
theorem invDistTime_def (ρ : ℝ) : invDistTime ρ = 1 / ρ := rfl

@[simp, grind =]
theorem invDistTime_apply (ρ : ℝ) : invDistTime ρ = 1 / ρ := rfl

namespace IsPolarUnicycleSolOn

variable {v ω : ℝ → ℝ} {T : ℝ} {ρ δ γ : ℝ → ℝ}

/-- Forward derivative of the logarithmic distance scale `s ↦ Papers.arxiv_2509_25571.logDistTime
ρ₀ (ρ s)` within
`Set.Ico 0 T` along a polar unicycle trajectory (`0 < ρ₀`). -/
theorem hasDerivWithinAt_logDistTime (h : IsPolarUnicycleSolOn v ω T ρ δ γ) {ρ₀ t : ℝ}
    (hρ₀ : 0 < ρ₀) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ logDistTime ρ₀ (ρ s))
      (v t * Real.cos (γ t) / ρ t) (Ico 0 T) t := by
  have hρ_ne : ρ t ≠ 0 := h.rho_ne_zero ht
  have hdiv : HasDerivWithinAt (fun s ↦ ρ₀ / ρ s)
      (ρ₀ * (-(-v t * Real.cos (γ t)) / ρ t ^ 2)) (Ico 0 T) t :=
    (((h.hasDerivWithinAt_rho ht).inv hρ_ne).const_mul ρ₀).congr
      (fun s _ ↦ div_eq_mul_inv ρ₀ (ρ s)) (div_eq_mul_inv ρ₀ (ρ t))
  have hq_ne : ρ₀ / ρ t ≠ 0 := (div_pos hρ₀ (h.rho_pos ht)).ne'
  refine ((Real.hasDerivAt_log hq_ne).comp_hasDerivWithinAt t hdiv).congr_deriv ?_
  field_simp [hρ₀.ne', hρ_ne]

/-- Forward derivative of the inverse distance scale `s ↦ Papers.arxiv_2509_25571.invDistTime (ρ
s)` within
`Set.Ico 0 T` along a polar unicycle trajectory. -/
theorem hasDerivWithinAt_invDistTime (h : IsPolarUnicycleSolOn v ω T ρ δ γ) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ invDistTime (ρ s))
      (v t * Real.cos (γ t) / ρ t ^ 2) (Ico 0 T) t := by
  refine (((h.hasDerivWithinAt_rho ht).inv (h.rho_ne_zero ht)).congr
    (fun s _ ↦ one_div (ρ s)) (one_div (ρ t))).congr_deriv ?_
  ring

end IsPolarUnicycleSolOn

end TimeScales

/-! ## 2. Logarithmic-Distance Double-Integrator Normal Form -/

section LogDistNormalForm

private lemma eq_div_of_hasDerivWithinAt_comp_Ico {f τ fTau : ℝ → ℝ} {S : Set ℝ}
    {T t df dτ dfTau : ℝ} (ht : t ∈ Ico 0 T)
    (hf : HasDerivWithinAt f df (Ico 0 T) t)
    (hτ : HasDerivWithinAt τ dτ (Ico 0 T) t) (hdτ : dτ ≠ 0)
    (hmaps : MapsTo τ (Ico 0 T) S) (heq : EqOn f (fTau ∘ τ) (Ico 0 T))
    (hfTau : HasDerivWithinAt fTau dfTau S (τ t)) :
    dfTau = df / dτ := by
  have hcomp : HasDerivWithinAt f (dfTau * dτ) (Ico 0 T) t :=
    (hfTau.comp t hτ hmaps).congr heq (heq ht)
  have hderiv_eq : dfTau * dτ = df :=
    (uniqueDiffOn_Ico 0 T t ht).eq_deriv _ hcomp hf
  exact eq_div_of_mul_eq hdτ hderiv_eq

/-- **Logarithmic-distance double-integrator normal form**: along a polar unicycle trajectory on
`[0, T)` with `0 < ρ₀`, `v t ≠ 0`, `Real.cos (γ t) ≠ 0`, and steering feedback
$\omega(t) = (v(t) / \rho(t)) (\sin\gamma(t) + \cos^3\gamma(t)\, \bar{\omega})$, if `δ` and
`s ↦ Real.tan (γ s)` factor on `Set.Ico 0 T` through the advancing logarithmic distance scale
`τ(s) = Papers.arxiv_2509_25571.logDistTime ρ₀ (ρ s)` with derivatives `dδ` and `dy` at `τ(t)`,
then
$d\delta = \tan\gamma(t)$ and $dy = -\bar{\omega}$. -/
theorem deriv_wrt_logDistTime_double_integrator {v ω : ℝ → ℝ} {T : ℝ}
    {ρ δ γ δTau yTau : ℝ → ℝ} {S : Set ℝ} {ρ₀ t ωbar dδ dy : ℝ}
    (h : IsPolarUnicycleSolOn v ω T ρ δ γ) (hρ₀ : 0 < ρ₀) (ht : t ∈ Ico 0 T)
    (hv : v t ≠ 0) (hcos : Real.cos (γ t) ≠ 0)
    (hω : ω t = v t / ρ t * (Real.sin (γ t) + Real.cos (γ t) ^ 3 * ωbar))
    (hmaps : MapsTo (fun s ↦ logDistTime ρ₀ (ρ s)) (Ico 0 T) S)
    (hδ : EqOn δ (δTau ∘ fun s ↦ logDistTime ρ₀ (ρ s)) (Ico 0 T))
    (hy : EqOn (fun s ↦ Real.tan (γ s)) (yTau ∘ fun s ↦ logDistTime ρ₀ (ρ s)) (Ico 0 T))
    (hdδ : HasDerivWithinAt δTau dδ S (logDistTime ρ₀ (ρ t)))
    (hdy : HasDerivWithinAt yTau dy S (logDistTime ρ₀ (ρ t))) :
    dδ = Real.tan (γ t) ∧ dy = -ωbar := by
  have hρ_ne : ρ t ≠ 0 := h.rho_ne_zero ht
  have hτ := h.hasDerivWithinAt_logDistTime hρ₀ ht
  have hdτ : v t * Real.cos (γ t) / ρ t ≠ 0 := div_ne_zero (mul_ne_zero hv hcos) hρ_ne
  refine ⟨?_, ?_⟩
  · rw [eq_div_of_hasDerivWithinAt_comp_Ico ht (h.hasDerivWithinAt_delta ht) hτ hdτ hmaps hδ hdδ,
      Real.tan_eq_sin_div_cos]
    field_simp [hv, hcos, hρ_ne]
  · rw [eq_div_of_hasDerivWithinAt_comp_Ico ht
      (h.hasDerivWithinAt_tan_gamma_of_barOmega ht hcos hω) hτ hdτ hmaps hy hdy]
    field_simp [hdτ]

end LogDistNormalForm

/-! ## 3. Inverse-Distance Normal Forms -/

section InvDistNormalForms

/-- **Inverse-distance linear-in-angle normal form**: along a polar unicycle trajectory on `[0, T)`
with `v t ≠ 0`, `Real.cos (γ t) ≠ 0`, and steering feedback
$\omega(t) = (v(t) / \rho(t)) (\sin\gamma(t) + \cos^3\gamma(t)\, \bar{\omega})$, if `δ` and
`s ↦ Real.tan (γ s)` factor on `Set.Ico 0 T` through `σ(s) = Papers.arxiv_2509_25571.invDistTime
(ρ s)` with
derivatives `dδ` and `dy` at `σ(t)`, then $d\delta = \rho(t) \tan\gamma(t)$ and
$dy = -\rho(t) \bar{\omega}$. -/
theorem deriv_wrt_invDistTime_linear {v ω : ℝ → ℝ} {T : ℝ}
    {ρ δ γ δSigma ySigma : ℝ → ℝ} {S : Set ℝ} {t ωbar dδ dy : ℝ}
    (h : IsPolarUnicycleSolOn v ω T ρ δ γ) (ht : t ∈ Ico 0 T)
    (hv : v t ≠ 0) (hcos : Real.cos (γ t) ≠ 0)
    (hω : ω t = v t / ρ t * (Real.sin (γ t) + Real.cos (γ t) ^ 3 * ωbar))
    (hmaps : MapsTo (fun s ↦ invDistTime (ρ s)) (Ico 0 T) S)
    (hδ : EqOn δ (δSigma ∘ fun s ↦ invDistTime (ρ s)) (Ico 0 T))
    (hy : EqOn (fun s ↦ Real.tan (γ s)) (ySigma ∘ fun s ↦ invDistTime (ρ s)) (Ico 0 T))
    (hdδ : HasDerivWithinAt δSigma dδ S (invDistTime (ρ t)))
    (hdy : HasDerivWithinAt ySigma dy S (invDistTime (ρ t))) :
    dδ = ρ t * Real.tan (γ t) ∧ dy = -ρ t * ωbar := by
  have hρ_ne : ρ t ≠ 0 := h.rho_ne_zero ht
  have hσ := h.hasDerivWithinAt_invDistTime ht
  have hdσ : v t * Real.cos (γ t) / ρ t ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hv hcos) (pow_ne_zero 2 hρ_ne)
  refine ⟨?_, ?_⟩
  · rw [eq_div_of_hasDerivWithinAt_comp_Ico ht (h.hasDerivWithinAt_delta ht) hσ hdσ hmaps hδ hdδ,
      Real.tan_eq_sin_div_cos]
    field_simp [hv, hcos, hρ_ne]
  · rw [eq_div_of_hasDerivWithinAt_comp_Ico ht
      (h.hasDerivWithinAt_tan_gamma_of_barOmega ht hcos hω) hσ hdσ hmaps hy hdy]
    field_simp [hv, hcos, hρ_ne]

/-- Double-angle secant-tangent identity
$1 / \cos^2(\delta / 2) = 2 \tan(\delta / 2) / \sin\delta$ whenever $\cos(\delta / 2) \ne 0$ and
$\sin\delta \ne 0$. -/
theorem inv_cos_half_sq_eq_two_tan_half_div_sin {δ : ℝ}
    (hcos : Real.cos (δ / 2) ≠ 0) (hsin : Real.sin δ ≠ 0) :
    1 / Real.cos (δ / 2) ^ 2 = 2 * Real.tan (δ / 2) / Real.sin δ := by
  have hsin2 : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
    conv_lhs => rw [show δ = 2 * (δ / 2) by ring, Real.sin_two_mul]
  have hsin_half : Real.sin (δ / 2) ≠ 0 := by
    intro h0
    apply hsin
    rw [hsin2, h0]
    ring
  rw [Real.tan_eq_sin_div_cos, hsin2]
  field_simp [hcos, hsin_half]

/-- **Constrained polar-angle normal form wrt inverse distance**: along a polar unicycle trajectory
on `[0, T)` with `v t ≠ 0`, `Real.cos (γ t) ≠ 0`, and `Real.cos (δ t / 2) ≠ 0`, if
`w(s) = 2 * Real.tan (δ s / 2)` factors on `Set.Ico 0 T` through `σ(s) =
Papers.arxiv_2509_25571.invDistTime (ρ s)`
with derivative `dw` at `σ(t)`, then
$dw = \rho(t) (1 / \cos^2(\delta(t) / 2)) \tan\gamma(t)$, which further equals
$\rho(t) (2 \tan(\delta(t) / 2) / \sin\delta(t)) \tan\gamma(t)$ whenever $\sin\delta(t) \ne 0$. -/
theorem deriv_two_tan_half_wrt_invDistTime {v ω : ℝ → ℝ} {T : ℝ}
    {ρ δ γ wSigma : ℝ → ℝ} {S : Set ℝ} {t dw : ℝ}
    (h : IsPolarUnicycleSolOn v ω T ρ δ γ) (ht : t ∈ Ico 0 T)
    (hv : v t ≠ 0) (hcosγ : Real.cos (γ t) ≠ 0) (hcosδ : Real.cos (δ t / 2) ≠ 0)
    (hmaps : MapsTo (fun s ↦ invDistTime (ρ s)) (Ico 0 T) S)
    (hw : EqOn (fun s ↦ 2 * Real.tan (δ s / 2)) (wSigma ∘ fun s ↦ invDistTime (ρ s)) (Ico 0 T))
    (hdw : HasDerivWithinAt wSigma dw S (invDistTime (ρ t))) :
    dw = ρ t * (1 / Real.cos (δ t / 2) ^ 2) * Real.tan (γ t) ∧
      (Real.sin (δ t) ≠ 0 →
        dw = ρ t * (2 * Real.tan (δ t / 2) / Real.sin (δ t)) * Real.tan (γ t)) := by
  have hρ_ne : ρ t ≠ 0 := h.rho_ne_zero ht
  have hσ := h.hasDerivWithinAt_invDistTime ht
  have hdσ : v t * Real.cos (γ t) / ρ t ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hv hcosγ) (pow_ne_zero 2 hρ_ne)
  have htan_half : HasDerivWithinAt (fun s ↦ Real.tan (δ s / 2))
      ((1 / Real.cos (δ t / 2) ^ 2) * ((v t / ρ t * Real.sin (γ t)) / 2)) (Ico 0 T) t :=
    HasDerivAt.comp_hasDerivWithinAt t (Real.hasDerivAt_tan hcosδ)
      ((h.hasDerivWithinAt_delta ht).div_const 2)
  have hw_deriv : HasDerivWithinAt (fun s ↦ 2 * Real.tan (δ s / 2))
      (2 * ((1 / Real.cos (δ t / 2) ^ 2) * ((v t / ρ t * Real.sin (γ t)) / 2))) (Ico 0 T) t :=
    htan_half.const_mul 2
  have h1 : dw = ρ t * (1 / Real.cos (δ t / 2) ^ 2) * Real.tan (γ t) := by
    rw [eq_div_of_hasDerivWithinAt_comp_Ico ht hw_deriv hσ hdσ hmaps hw hdw,
      Real.tan_eq_sin_div_cos]
    field_simp [hv, hcosγ, hcosδ, hρ_ne]
  refine ⟨h1, fun hsin ↦ ?_⟩
  rw [h1, inv_cos_half_sq_eq_two_tan_half_div_sin hcosδ hsin]

end InvDistNormalForms

/-! ## 4. Feedback-Linearization Diffeomorphism and Zero Dynamics -/

section FeedbackLinearizationAndZeroDynamics

/-- Feedback-linearizing angular coordinate transformation
$(\delta, \gamma) \mapsto (\delta, \tan\gamma)$ for the polar Dubins vehicle. -/
noncomputable def dubinsFeedbackLinMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1, Real.tan p.2)

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsFeedbackLinMap`. -/
theorem dubinsFeedbackLinMap_def (p : ℝ × ℝ) :
    dubinsFeedbackLinMap p = (p.1, Real.tan p.2) := rfl

@[simp, grind =]
theorem dubinsFeedbackLinMap_fst (p : ℝ × ℝ) : (dubinsFeedbackLinMap p).1 = p.1 := rfl

@[simp, grind =]
theorem dubinsFeedbackLinMap_snd (p : ℝ × ℝ) : (dubinsFeedbackLinMap p).2 = Real.tan p.2 := rfl

/-- Inverse feedback-linearizing angular coordinate transformation
$(\delta, y) \mapsto (\delta, \arctan y)$ mapping $\mathbb{R}^2$ onto
$\mathbb{R} \times (-\pi / 2, \pi / 2)$. -/
noncomputable def dubinsFeedbackLinInv (q : ℝ × ℝ) : ℝ × ℝ := (q.1, Real.arctan q.2)

/-- Defining equality for `Papers.arxiv_2509_25571.dubinsFeedbackLinInv`. -/
theorem dubinsFeedbackLinInv_def (q : ℝ × ℝ) :
    dubinsFeedbackLinInv q = (q.1, Real.arctan q.2) := rfl

@[simp, grind =]
theorem dubinsFeedbackLinInv_fst (q : ℝ × ℝ) : (dubinsFeedbackLinInv q).1 = q.1 := rfl

@[simp, grind =]
theorem dubinsFeedbackLinInv_snd (q : ℝ × ℝ) : (dubinsFeedbackLinInv q).2 = Real.arctan q.2 := rfl

/-- On the open line-of-sight strip $\mathbb{R} \times (-\pi / 2, \pi / 2)$,
`Papers.arxiv_2509_25571.dubinsFeedbackLinInv` is a left inverse to
`Papers.arxiv_2509_25571.dubinsFeedbackLinMap`. -/
@[simp, grind =]
theorem dubinsFeedbackLinInv_dubinsFeedbackLinMap {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    dubinsFeedbackLinInv (dubinsFeedbackLinMap p) = p := by
  ext
  · simp
  · simp only [dubinsFeedbackLinInv_snd, dubinsFeedbackLinMap_snd]
    exact Real.arctan_tan hp.2.1 hp.2.2

/-- Global right-inverse identity `dubinsFeedbackLinMap (dubinsFeedbackLinInv q) = q` on
$\mathbb{R}^2$. -/
@[simp, grind =]
theorem dubinsFeedbackLinMap_dubinsFeedbackLinInv (q : ℝ × ℝ) :
    dubinsFeedbackLinMap (dubinsFeedbackLinInv q) = q := by
  ext <;> simp

/-- `Papers.arxiv_2509_25571.dubinsFeedbackLinInv` maps $\mathbb{R}^2$ into the open strip
$\mathbb{R} \times (-\pi / 2, \pi / 2)$. -/
theorem mapsTo_dubinsFeedbackLinInv :
    MapsTo dubinsFeedbackLinInv univ (univ ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
  fun q _ ↦ ⟨trivial, Real.neg_pi_div_two_lt_arctan q.2, Real.arctan_lt_pi_div_two q.2⟩

/-- `Papers.arxiv_2509_25571.dubinsFeedbackLinMap` restricts to a bijection from
$\mathbb{R} \times (-\pi / 2, \pi / 2)$ onto $\mathbb{R}^2$. -/
theorem bijOn_dubinsFeedbackLinMap :
    BijOn dubinsFeedbackLinMap (univ ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2)) univ := by
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [← dubinsFeedbackLinInv_dubinsFeedbackLinMap hp₁,
      ← dubinsFeedbackLinInv_dubinsFeedbackLinMap hp₂, heq]
  · intro q _
    exact ⟨dubinsFeedbackLinInv q, mapsTo_dubinsFeedbackLinInv (mem_univ q),
      dubinsFeedbackLinMap_dubinsFeedbackLinInv q⟩

/-- Smoothness ($C^\infty$) of `Papers.arxiv_2509_25571.dubinsFeedbackLinMap` on the open strip
$\mathbb{R} \times (-\pi / 2, \pi / 2)$. -/
theorem contDiffOn_dubinsFeedbackLinMap :
    ContDiffOn ℝ ⊤ dubinsFeedbackLinMap (univ ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  refine contDiffOn_fst.prodMk fun p hp ↦ ?_
  have hcos : Real.cos p.2 ≠ 0 := (Real.cos_pos_of_mem_Ioo hp.2).ne'
  exact ((Real.contDiffAt_tan.mpr hcos).comp p contDiff_snd.contDiffAt).contDiffWithinAt

/-- Global smoothness ($C^\infty$) of `Papers.arxiv_2509_25571.dubinsFeedbackLinInv` on
$\mathbb{R}^2$. -/
theorem contDiff_dubinsFeedbackLinInv : ContDiff ℝ ⊤ dubinsFeedbackLinInv :=
  contDiff_fst.prodMk (Real.contDiff_arctan.comp contDiff_snd)

/-- **Scaled-time zero dynamics ODE**: along a constant-speed polar Dubins trajectory on `[0, T)`
with `0 < v`, `0 < ρ₀`, and `γ t ∈ (-π / 2, π / 2)`, if the scaled time `s ↦ s / ρ₀` factors on
`Set.Ico 0 T` through `τ(s) = Papers.arxiv_2509_25571.logDistTime ρ₀ (ρ s)` with derivative `dz`
at `τ(t)`, then
$dz = (1 / v) \exp(-\tau(t)) \sqrt{1 + \tan^2\gamma(t)}$. -/
theorem deriv_scaled_time_wrt_logDistTime {ω ρ δ γ zTau : ℝ → ℝ} {S : Set ℝ}
    {v ρ₀ T t dz : ℝ}
    (h : IsPolarUnicycleSolOn (fun _ ↦ v) ω T ρ δ γ)
    (hv : 0 < v) (hρ₀ : 0 < ρ₀) (ht : t ∈ Ico 0 T)
    (hγ : γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hmaps : MapsTo (fun s ↦ logDistTime ρ₀ (ρ s)) (Ico 0 T) S)
    (hz : EqOn (fun s ↦ s / ρ₀) (zTau ∘ fun s ↦ logDistTime ρ₀ (ρ s)) (Ico 0 T))
    (hdz : HasDerivWithinAt zTau dz S (logDistTime ρ₀ (ρ t))) :
    dz = (1 / v) * Real.exp (-logDistTime ρ₀ (ρ t)) * Real.sqrt (1 + Real.tan (γ t) ^ 2) := by
  have hρ_pos : 0 < ρ t := h.rho_pos ht
  have hcos_pos : 0 < Real.cos (γ t) := Real.cos_pos_of_mem_Ioo hγ
  have hτ := h.hasDerivWithinAt_logDistTime hρ₀ ht
  have hdτ : v * Real.cos (γ t) / ρ t ≠ 0 :=
    (div_pos (mul_pos hv hcos_pos) hρ_pos).ne'
  have hs_deriv : HasDerivWithinAt (fun s ↦ s / ρ₀) (1 / ρ₀) (Ico 0 T) t :=
    ((hasDerivAt_id t).div_const ρ₀).hasDerivWithinAt
  have hsec_sq : 1 + Real.tan (γ t) ^ 2 = (1 / Real.cos (γ t)) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']
    linarith [Real.sin_sq_add_cos_sq (γ t)]
  have hsqrt : Real.sqrt (1 + Real.tan (γ t) ^ 2) = 1 / Real.cos (γ t) := by
    rw [hsec_sq, Real.sqrt_sq (one_div_nonneg.mpr hcos_pos.le)]
  rw [eq_div_of_hasDerivWithinAt_comp_Ico ht hs_deriv hτ hdτ hmaps hz hdz,
    exp_neg_logDistTime hρ₀ hρ_pos, hsqrt]
  field_simp [hv.ne', hρ₀.ne', hρ_pos.ne', hcos_pos.ne']

/-- **Zero-dynamics finite-time state and horizon bound**: if a constant-speed polar Dubins
trajectory on `[0, T)` with `0 < v`, `0 < ρ₀`, `1 ≤ M`, and `ρ 0 = ρ₀` maintains
`γ t ∈ (-π / 2, π / 2)` and
$\sqrt{\delta(t)^2 + \tan^2\gamma(t)} \le M \sqrt{\delta_0^2 + \tan^2\gamma_0}$ across
`Set.Ico 0 T`, then for every `t ∈ Set.Ico 0 T` the elapsed time satisfies
$t \le t_1 (1 - \rho(t) / \rho_0) < t_1$ and the interval of existence satisfies $T \le t_1$,
where $t_1 = (\rho_0 / v) \sqrt{1 + M^2 (\delta_0^2 + \tan^2\gamma_0)}$. -/
theorem zero_dynamics_time_lt_horizon {ω ρ δ γ : ℝ → ℝ} {v ρ₀ M δ₀ γ₀ T : ℝ}
    (hv : 0 < v) (hρ₀_pos : 0 < ρ₀) (hM : 1 ≤ M)
    (h : IsPolarUnicycleSolOn (fun _ ↦ v) ω T ρ δ γ) (hρ₀ : ρ 0 = ρ₀)
    (hγ : ∀ t ∈ Ico 0 T, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hbound : ∀ t ∈ Ico 0 T,
      Real.sqrt (δ t ^ 2 + Real.tan (γ t) ^ 2) ≤
        M * Real.sqrt (δ₀ ^ 2 + Real.tan γ₀ ^ 2)) :
    (∀ t ∈ Ico 0 T,
      t ≤ (ρ₀ / v) * Real.sqrt (1 + M ^ 2 * (δ₀ ^ 2 + Real.tan γ₀ ^ 2)) *
          (1 - ρ t / ρ₀) ∧
        t < (ρ₀ / v) * Real.sqrt (1 + M ^ 2 * (δ₀ ^ 2 + Real.tan γ₀ ^ 2))) ∧
      T ≤ (ρ₀ / v) * Real.sqrt (1 + M ^ 2 * (δ₀ ^ 2 + Real.tan γ₀ ^ 2)) := by
  let B₀_sq : ℝ := δ₀ ^ 2 + Real.tan γ₀ ^ 2
  let K : ℝ := M ^ 2 * B₀_sq
  let t₁ : ℝ := (ρ₀ / v) * Real.sqrt (1 + K)
  have hM_nonneg : 0 ≤ M := zero_le_one.trans hM
  have hB₀_nonneg : 0 ≤ B₀_sq := by positivity
  have hK_nonneg : 0 ≤ K := mul_nonneg (pow_nonneg hM_nonneg 2) hB₀_nonneg
  have ht₁_pos : 0 < t₁ :=
    mul_pos (div_pos hρ₀_pos hv) (Real.sqrt_pos.mpr (by linarith))
  have htan_le : ∀ t ∈ Ico 0 T, Real.tan (γ t) ^ 2 ≤ K := by
    intro t ht
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hbound t ht) 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hB₀_nonneg] at hsq
    have hδ_nonneg : 0 ≤ δ t ^ 2 := sq_nonneg (δ t)
    linarith
  have hρ_le := rho_le_linear_of_tan_sq_le hv hρ₀_pos hK_nonneg hρ₀
    (fun t ht ↦ h.hasDerivWithinAt_rho ht)
    (fun t ht ↦ Real.cos_pos_of_mem_Ioo (hγ t ht)) htan_le
  have hpointwise : ∀ t ∈ Ico 0 T, t ≤ t₁ * (1 - ρ t / ρ₀) ∧ t < t₁ := by
    intro t ht
    have hρt_le : ρ t ≤ ρ₀ * (1 - t / t₁) := hρ_le t ht
    have hdiv_le : ρ t / ρ₀ ≤ 1 - t / t₁ := by
      rwa [div_le_iff₀ hρ₀_pos, mul_comm]
    have ht_div : t / t₁ ≤ 1 - ρ t / ρ₀ := by linarith
    have ht_le : t ≤ t₁ * (1 - ρ t / ρ₀) := by
      rwa [div_le_iff₀ ht₁_pos, mul_comm] at ht_div
    have hquot_pos : 0 < ρ t / ρ₀ := div_pos (h.rho_pos ht) hρ₀_pos
    have ht_lt : t < t₁ := by nlinarith
    exact ⟨ht_le, ht_lt⟩
  refine ⟨hpointwise, ?_⟩
  by_contra hT_gt
  have hlt : t₁ < T := not_le.mp hT_gt
  have hmid_mem : (t₁ + T) / 2 ∈ Ico 0 T := ⟨by linarith, by linarith⟩
  have hmid_lt : (t₁ + T) / 2 < t₁ := (hpointwise ((t₁ + T) / 2) hmid_mem).2
  linarith

/-- Concrete radial straight-line Dubins parking witness (`v = 1`, `ρ₀ = 1`, `T = 1`,
`ρ(t) = 1 - t`, `δ(t) = 0`, `γ(t) = 0`, `ω(t) = 0`) simultaneously inhabiting the logarithmic-time
reparametrization and scaled-time zero dynamics `zTau(τ) = 1 - exp(-τ)`. -/
theorem timeScale_zero_dynamics_witness :
    ∃ (ρ δ γ ω zTau : ℝ → ℝ) (T : ℝ),
      IsPolarUnicycleSolOn (fun _ ↦ 1) ω T ρ δ γ ∧
      ρ 0 = 1 ∧ T = 1 ∧
      (∀ t ∈ Ico 0 T, γ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      EqOn (fun s ↦ s / 1) (zTau ∘ fun s ↦ logDistTime 1 (ρ s)) (Ico 0 T) ∧
      ∀ t ∈ Ico 0 T,
        HasDerivWithinAt zTau
          ((1 / 1) * Real.exp (-logDistTime 1 (ρ t)) * Real.sqrt (1 + Real.tan (γ t) ^ 2))
          univ (logDistTime 1 (ρ t)) := by
  refine ⟨fun s ↦ 1 - s, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun τ ↦ 1 - Real.exp (-τ), 1,
    isPolarUnicycleSolOn_iff.mpr ⟨zero_lt_one, fun t ht ↦ sub_pos.mpr ht.2, ?_, ?_, ?_⟩,
    sub_zero 1, rfl, fun _ _ ↦ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_, ?_⟩
  · intro t _
    simpa only [Real.cos_zero, mul_one] using
      (((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt)
  · intro t _
    simpa only [Real.sin_zero, mul_zero] using hasDerivWithinAt_const t (Ico 0 1) (0 : ℝ)
  · intro t _
    simpa only [Real.sin_zero, mul_zero, sub_zero] using
      hasDerivWithinAt_const t (Ico 0 1) (0 : ℝ)
  · intro s hs
    dsimp only [Function.comp_apply]
    rw [exp_neg_logDistTime zero_lt_one (sub_pos.mpr hs.2)]
    ring
  · intro t _
    have hexp : HasDerivWithinAt (fun τ ↦ 1 - Real.exp (-τ))
        (Real.exp (-logDistTime 1 (1 - t))) univ (logDistTime 1 (1 - t)) := by
      refine ((((hasDerivAt_id' (logDistTime 1 (1 - t))).neg.exp).const_sub 1).congr_deriv ?_
        |>.hasDerivWithinAt)
      dsimp only [Pi.neg_apply]
      ring
    simpa only [div_one, one_mul, Real.tan_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.sqrt_one, mul_one] using hexp

end FeedbackLinearizationAndZeroDynamics

end Papers.arxiv_2509_25571
