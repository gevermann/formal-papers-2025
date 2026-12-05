module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrushaly Shinglot, John Zweck, "Floquet
   Stability of Periodically Stationary Pulses in a Short-Pulse Fiber Laser", arXiv:2508.02735,
   https://arxiv.org/abs/2508.02735, DOI: https://doi.org/10.1137/23m1598106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02735.Carriers
public import Papers.arxiv_2508_02735.Model
public import PaperLib.NumericalAnalysis.TimeIntegration.MagnusSplitting
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.L2Space

/-! # Poincaré Map Optimization, Variational Gradient, and Backward-Time Adjoints

Formalizes Section 4 (`arXiv:2508.02735v1`):
- **Source correspondence**: Poincaré map functional `\eqref{eq:Poincare map functional}`,
  normalized objective `\eqref{eq:PoinObjFun}`, Theorem `\ref{thm:GradientPoincareMap}`
  (variational gradient, reverse-order monodromy adjoint, backward-time adjoint IVP), and
  Proposition 4.2 (`\eqref{eq:DefEcomplex}`–`\eqref{eq:EDersEqual}`, eqs. (4.13)–(4.21)).
- **Source discrepancies**: Missing square exponent in `\eqref{eq:DefEcomplex}`, missing
  nondegeneracy
  $G(\varphi_0)^2 + H(\varphi_0)^2 > 0$ in the optimal-phase formula and local-minimum equivalence,
  and missing phase-optimality condition in the final local-minimum equivalence.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_02735

open MeasureTheory Filter Topology ContinuousLinearMap Set
open scoped Real InnerProductSpace BesselPotentialSpace

private abbrev lieCLM {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) : E →L[𝕜] F :=
  e.toLinearIsometry.toContinuousLinearMap

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun ε : ℝ ↦ x + ε • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

private theorem real_inner_scalarPulse (u v : ScalarPulseL2) : ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re :=
  L2.real_inner_eq_re_inner u v

/-! ### 1. Poincaré Map Functional & Normalized Objective -/
section PoincareFunctional
/-- Poincaré map functional $\mathcal{E}(\boldsymbol{\psi}_0, \theta) =
\frac{1}{2}\|\mathcal{R}(\boldsymbol{\psi}_0) - \mathbf{R}(\theta)\boldsymbol{\psi}_0\|^2$. -/
def poincareFunctional (R : PulseL2 → PulseL2) (ψ₀ : PulseL2) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖R ψ₀ - rotOp θ ψ₀‖ ^ 2
theorem poincareFunctional_def (R : PulseL2 → PulseL2) (ψ₀ : PulseL2) (θ : ℝ) :
    poincareFunctional R ψ₀ θ = (1 / 2 : ℝ) * ‖R ψ₀ - rotOp θ ψ₀‖ ^ 2 := by rfl
/-- Normalized Poincaré optimization objective $\widetilde{\mathcal{E}}(\boldsymbol{\psi}_0,
\theta) = \mathcal{E}(\boldsymbol{\psi}_0, \theta) / E(\boldsymbol{\psi}_0)$. -/
def normalizedPoincareObj (R : PulseL2 → PulseL2) (ψ₀ : PulseL2) (θ : ℝ) : ℝ :=
  poincareFunctional R ψ₀ θ / pulseEnergy ψ₀
theorem normalizedPoincareObj_def (R : PulseL2 → PulseL2) (ψ₀ : PulseL2) (θ : ℝ) :
    normalizedPoincareObj R ψ₀ θ = poincareFunctional R ψ₀ θ / pulseEnergy ψ₀ := by rfl
theorem poincareFunctional_nonneg (R : PulseL2 → PulseL2) (ψ₀ : PulseL2) (θ : ℝ) :
    0 ≤ poincareFunctional R ψ₀ θ := by rw [poincareFunctional_def]; positivity
theorem normalizedPoincareObj_nonneg (R : PulseL2 → PulseL2) (ψ₀ : PulseL2) (θ : ℝ) :
    0 ≤ normalizedPoincareObj R ψ₀ θ :=
  div_nonneg (poincareFunctional_nonneg R ψ₀ θ) (pulseEnergy_nonneg ψ₀)
@[simp] theorem poincareFunctional_eq_zero_iff (R : PulseL2 → PulseL2) (ψ₀ : PulseL2) (θ : ℝ) :
    poincareFunctional R ψ₀ θ = 0 ↔ IsPeriodicallyStationaryPulse R ψ₀ θ := by
  rw [poincareFunctional_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, isPeriodicallyStationaryPulse_iff]
theorem normalizedPoincareObj_eq_zero_of_psp {R : PulseL2 → PulseL2} {ψ₀ : PulseL2} {θ : ℝ}
    (hψ₀ : ψ₀ ≠ 0) (hpsp : IsPeriodicallyStationaryPulse R ψ₀ θ) :
    normalizedPoincareObj R ψ₀ θ = 0 := by
  have hpos : 0 < pulseEnergy ψ₀ := lt_of_le_of_ne (pulseEnergy_nonneg ψ₀)
    (Ne.symm ((pulseEnergy_eq_zero_iff ψ₀).not.mpr hψ₀))
  rw [normalizedPoincareObj_def, (div_eq_iff hpos.ne').mpr (by
    rw [zero_mul, (poincareFunctional_eq_zero_iff R ψ₀ θ).mpr hpsp])]
/-- Any nonzero periodically stationary pulse $(\boldsymbol{\psi}_0, \theta)$ has strictly
positive energy and attains the global minimum value $0$ of $\widetilde{\mathcal{E}}$. -/
theorem isMinOn_normalizedPoincareObj_of_psp {R : PulseL2 → PulseL2} {ψ₀ : PulseL2} {θ : ℝ}
    (hψ₀ : ψ₀ ≠ 0) (hpsp : IsPeriodicallyStationaryPulse R ψ₀ θ) :
    0 < pulseEnergy ψ₀ ∧ IsMinOn (Function.uncurry (normalizedPoincareObj R)) Set.univ (ψ₀, θ) ∧
      normalizedPoincareObj R ψ₀ θ = 0 := by
  have h0 := normalizedPoincareObj_eq_zero_of_psp hψ₀ hpsp
  refine ⟨lt_of_le_of_ne (pulseEnergy_nonneg ψ₀) (Ne.symm ((pulseEnergy_eq_zero_iff ψ₀).not.mpr
    hψ₀)), isMinOn_iff.mpr fun p _ ↦ ?_, h0⟩
  rw [Function.uncurry_apply_pair, h0]; exact normalizedPoincareObj_nonneg R p.1 p.2
/-- Complex scalar Poincaré functional $\mathcal{E}(\varphi_0, \theta) =
\frac{1}{2}\|\mathcal{R}_{\mathbb{C}}(\varphi_0) -
e^{i\theta}\varphi_0\|_{L^2(\mathbb{R},\mathbb{C})}^2$. -/
def scalarPoincareFunctional (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2)
    (θ : ℝ) : ℝ := (1 / 2 : ℝ) * ‖R_ℂ φ₀ - Complex.exp (Complex.I * θ) • φ₀‖ ^ 2
theorem scalarPoincareFunctional_def (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2)
    (θ : ℝ) : scalarPoincareFunctional R_ℂ φ₀ θ =
      (1 / 2 : ℝ) * ‖R_ℂ φ₀ - Complex.exp (Complex.I * θ) • φ₀‖ ^ 2 := by rfl
theorem scalarPoincareFunctional_nonneg (R_ℂ : ScalarPulseL2 → ScalarPulseL2)
    (φ₀ : ScalarPulseL2) (θ : ℝ) : 0 ≤ scalarPoincareFunctional R_ℂ φ₀ θ := by
  rw [scalarPoincareFunctional_def]; positivity
/-- Exact isometry relating the complex scalar Poincaré functional and the real vector Poincaré
functional under `scalarToVecPulse`. -/
theorem scalarPoincareFunctional_eq_poincareFunctional (R_ℂ : ScalarPulseL2 → ScalarPulseL2)
    (φ₀ : ScalarPulseL2) (θ : ℝ) : scalarPoincareFunctional R_ℂ φ₀ θ =
      poincareFunctional (scalarToVecPulse ∘ R_ℂ ∘ scalarToVecPulse.symm)
        (scalarToVecPulse φ₀) θ := by
  rw [scalarPoincareFunctional_def, poincareFunctional_def, Function.comp_apply,
    Function.comp_apply, scalarToVecPulse.symm_apply_apply, rotOp_scalarToVecPulse,
    ← map_sub, norm_scalarToVecPulse]
end PoincareFunctional

/-! ### 2. Variational Gradient, Reverse-Order Monodromy, and Backward-Time Adjoints -/
section VariationalGradient
/-- Poincaré mismatch residual $\mathbf{v}_0 = \mathcal{R}(\boldsymbol{\psi}_0) -
\mathbf{R}(\theta)\boldsymbol{\psi}_0$. -/
def poincareResidual (R : PulseL2 → PulseL2) (ψ₀ : PulseL2) (θ : ℝ) : PulseL2 :=
  R ψ₀ - rotOp θ ψ₀
theorem poincareResidual_def (R : PulseL2 → PulseL2) (ψ₀ : PulseL2) (θ : ℝ) :
    poincareResidual R ψ₀ θ = R ψ₀ - rotOp θ ψ₀ := by rfl
/-- Variational gradient $\mathcal{M}^*(\mathbf{v}_0) - \mathbf{R}(-\theta)\mathbf{v}_0$ of
$\mathcal{E}$ with respect to the pulse. -/
def poincareGrad (M : PulseL2 →L[ℝ] PulseL2) (v₀ : PulseL2) (θ : ℝ) : PulseL2 :=
  M.adjoint v₀ - rotOp (-θ) v₀
theorem poincareGrad_def (M : PulseL2 →L[ℝ] PulseL2) (v₀ : PulseL2) (θ : ℝ) :
    poincareGrad M v₀ θ = M.adjoint v₀ - rotOp (-θ) v₀ := by rfl
/-- Fréchet derivative of $\boldsymbol{\psi} \mapsto \mathcal{E}(\boldsymbol{\psi}, \theta)$
represented via the Hilbert inner product with `poincareGrad`. -/
theorem hasFDerivAt_poincareFunctional_pulse {R : PulseL2 → PulseL2} {M : PulseL2 →L[ℝ] PulseL2}
    {ψ₀ : PulseL2} (θ : ℝ) (hR : HasFDerivAt R M ψ₀) :
    HasFDerivAt (fun ψ ↦ poincareFunctional R ψ θ)
      (innerSL ℝ (poincareGrad M (poincareResidual R ψ₀ θ) θ)) ψ₀ := by
  have hdiff : HasFDerivAt (fun ψ ↦ R ψ - rotOp θ ψ) (M - lieCLM (rotOp θ)) ψ₀ :=
    hR.sub (lieCLM (rotOp θ)).hasFDerivAt
  have hsq : HasFDerivAt (fun ψ ↦ ‖R ψ - rotOp θ ψ‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (poincareResidual R ψ₀ θ)).comp (M - lieCLM (rotOp θ))) ψ₀ := by
    simpa only [poincareResidual_def] using hdiff.norm_sq
  refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp only [poincareGrad_def, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, inner_sub_left,
    inner_sub_right]
  have hadjM := adjoint_inner_left M u (poincareResidual R ψ₀ θ)
  have hadjR : ⟪rotOp (-θ) (poincareResidual R ψ₀ θ), u⟫_ℝ =
      ⟪poincareResidual R ψ₀ θ, rotOp θ u⟫_ℝ := by
    have h := adjoint_inner_left (lieCLM (rotOp θ)) u (poincareResidual R ψ₀ θ)
    rw [adjoint_rotOp θ] at h; exact h
  change (1 / 2 : ℝ) * (2 * (⟪poincareResidual R ψ₀ θ, M u⟫_ℝ -
      ⟪poincareResidual R ψ₀ θ, rotOp θ u⟫_ℝ)) =
    ⟪M.adjoint (poincareResidual R ψ₀ θ), u⟫_ℝ - ⟪rotOp (-θ) (poincareResidual R ψ₀ θ), u⟫_ℝ
  rw [← hadjM, hadjR]; ring
/-- Directional derivative $D_{\boldsymbol{\psi}_0}\mathcal{E}(\mathbf{u}_0) =
\langle \mathcal{M}^*(\mathbf{v}_0) - \mathbf{R}(-\theta)\mathbf{v}_0, \mathbf{u}_0 \rangle$. -/
theorem hasDerivAt_poincareFunctional_pulse {R : PulseL2 → PulseL2} {M : PulseL2 →L[ℝ] PulseL2}
    {ψ₀ : PulseL2} (θ : ℝ) (u₀ : PulseL2)
    (hR : HasDerivAt (fun ε : ℝ ↦ R (ψ₀ + ε • u₀)) (M u₀) 0) :
    HasDerivAt (fun ε : ℝ ↦ poincareFunctional R (ψ₀ + ε • u₀) θ)
      ⟪poincareGrad M (poincareResidual R ψ₀ θ) θ, u₀⟫_ℝ 0 := by
  have hrot : HasDerivAt (fun ε : ℝ ↦ rotOp θ (ψ₀ + ε • u₀)) (rotOp θ u₀) 0 :=
    ((lieCLM (rotOp θ)).hasFDerivAt (x := ψ₀)).comp_hasDerivAt_of_eq 0
      (hasDerivAt_line ψ₀ u₀) (by simp)
  have hdiff : HasDerivAt (fun ε : ℝ ↦ R (ψ₀ + ε • u₀) - rotOp θ (ψ₀ + ε • u₀))
      (M u₀ - rotOp θ u₀) 0 := hR.sub hrot
  have hsq : HasDerivAt (fun ε : ℝ ↦ ‖R (ψ₀ + ε • u₀) - rotOp θ (ψ₀ + ε • u₀)‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (poincareResidual R ψ₀ θ)) (M u₀ - rotOp θ u₀)) 0 :=
    (hasStrictFDerivAt_norm_sq (poincareResidual R ψ₀ θ)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hdiff (by simp [poincareResidual_def])
  refine ((hsq.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq (.of_forall fun ε ↦
    (poincareFunctional_def R (ψ₀ + ε • u₀) θ).symm)).congr_deriv ?_
  have hadjM := adjoint_inner_left M u₀ (poincareResidual R ψ₀ θ)
  have hadjR : ⟪rotOp (-θ) (poincareResidual R ψ₀ θ), u₀⟫_ℝ =
      ⟪poincareResidual R ψ₀ θ, rotOp θ u₀⟫_ℝ := by
    have h := adjoint_inner_left (lieCLM (rotOp θ)) u₀ (poincareResidual R ψ₀ θ)
    rw [adjoint_rotOp θ] at h; exact h
  simp only [poincareGrad_def, two_smul, innerSL_apply_apply, inner_sub_left, inner_sub_right]
  rw [← hadjM, hadjR]; ring
/-- Reverse-order adjoint of the six-stage Kim laser monodromy operator with explicit adjoints for
$\mathcal{U}^{\mathrm{SA}}$, $\mathcal{U}^{\mathrm{DCF}}$, and $\mathcal{U}^{\mathrm{OC}}$. -/
theorem adjoint_kimMonodromyOp (ℓ₀ P_sat β_DCF ℓ_OC : ℝ) (ψ_SA : PulseL2)
    (U_SMF1 U_FA U_SMF2 : PulseL2 →L[ℝ] PulseL2) :
    (monodromyOp (linearizedSA ℓ₀ P_sat ψ_SA) U_SMF1 U_FA U_SMF2
      (dispersionCompensator β_DCF) (outputCoupler ℓ_OC)).adjoint =
    linearizedSA ℓ₀ P_sat ψ_SA ∘L U_SMF1.adjoint ∘L U_FA.adjoint ∘L U_SMF2.adjoint ∘L
      dispersionCompensator (-β_DCF) ∘L outputCoupler ℓ_OC := by
  rw [adjoint_monodromyOp, adjoint_linearizedSA, adjoint_dispersionCompensator,
    adjoint_outputCoupler]
/-- Backward-time inner-product conservation along a linear fiber IVP $\partial_t u = C(t) u$ and
its backward-time adjoint IVP $\partial_s v = C(L - s)^* v$. -/
theorem poincare_fiber_inner_conservation {L_op : ℝ → PulseL2 →L[ℝ] PulseL2}
    {u v : ℝ → PulseL2} {L : ℝ} (hu : ∀ t ∈ uIcc 0 L, HasDerivAt u (L_op t (u t)) t)
    (hv : ∀ s ∈ uIcc 0 L, HasDerivAt v ((L_op (L - s)).adjoint (v s)) s) :
    (∀ s ∈ uIcc 0 L, HasDerivAt (fun τ ↦ ⟪v τ, u (L - τ)⟫_ℝ) 0 s) ∧
      ⟪v L, u 0⟫_ℝ = ⟪v 0, u L⟫_ℝ :=
  ⟨fun _ hs ↦ NumericalAnalysis.hasDerivAt_inner_adjoint_time_reversed_eq_zero hu hv hs,
    NumericalAnalysis.inner_adjoint_time_reversed_eq hu hv⟩
/-- Backward-time inner-product conservation along the unbounded linearized HME fiber IVP on
$H^2(\mathbb{R}, \mathbb{C})$ and its formal adjoint IVP. -/
theorem poincare_fiber_hme_inner_conservation {g₀ E_sat Ω_g β γ : ℝ} (hΩ : Ω_g ≠ 0)
    {ψ_path u v : ℝ → H^{2}(ℝ, ℂ)} {L : ℝ}
    (hu : ∀ t ∈ uIcc 0 L, HasDerivAt (fun τ ↦ h2ToPulse (u τ))
      (hmeLinearizedOp g₀ E_sat Ω_g β γ (ψ_path t) (u t)) t)
    (hv : ∀ s ∈ uIcc 0 L, HasDerivAt (fun τ ↦ h2ToPulse (v τ))
      (hmeAdjointOp g₀ E_sat Ω_g β γ (ψ_path (L - s)) (v s)) s) :
    (∀ s ∈ uIcc 0 L, HasDerivAt (fun τ ↦ ⟪h2ToPulse (v τ), h2ToPulse (u (L - τ))⟫_ℝ) 0 s) ∧
      ⟪h2ToPulse (v L), h2ToPulse (u 0)⟫_ℝ = ⟪h2ToPulse (v 0), h2ToPulse (u L)⟫_ℝ := by
  have hderiv : ∀ s ∈ uIcc 0 L,
      HasDerivAt (fun τ ↦ ⟪h2ToPulse (v τ), h2ToPulse (u (L - τ))⟫_ℝ) 0 s := by
    intro s hs
    have hLs : L - s ∈ uIcc 0 L := by
      rcases mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.mpr (.inl ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.mpr (.inr ⟨by linarith, by linarith⟩)
    have hsub : HasDerivAt (fun τ : ℝ ↦ L - τ) (-1) s :=
      ((hasDerivAt_id s).const_sub L).congr_deriv (by simp)
    have hu_rev : HasDerivAt (fun τ ↦ h2ToPulse (u (L - τ)))
        (-(hmeLinearizedOp g₀ E_sat Ω_g β γ (ψ_path (L - s)) (u (L - s)))) s := by
      exact ((hu (L - s) hLs).scomp s hsub).congr_deriv (by simp)
    refine ((hv s hs).inner ℝ hu_rev).congr_deriv ?_
    rw [inner_neg_right]
    have h1 := real_inner_comm (h2ToPulse (v s))
      (hmeLinearizedOp g₀ E_sat Ω_g β γ (ψ_path (L - s)) (u (L - s)))
    have h2 := real_inner_comm
      (hmeAdjointOp g₀ E_sat Ω_g β γ (ψ_path (L - s)) (v s)) (h2ToPulse (u (L - s)))
    have h3 := inner_hmeLinearizedOp_eq_hmeAdjointOp g₀ E_sat Ω_g β γ (ψ_path (L - s)) hΩ
      (u (L - s)) (v s)
    linarith
  refine ⟨hderiv, ?_⟩
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_zero, sub_self, sub_zero] at hint
  exact sub_eq_zero.mp hint.symm
/-- The Hilbert adjoint of the forward fiber propagator equals the backward-time Dyson
propagator generated by $s \mapsto L_{\mathrm{op}}(L - s)^*$. -/
theorem poincare_fiber_adjoint_propagator {L_op : ℝ → PulseL2 →L[ℝ] PulseL2}
    (hL : Continuous L_op) (L : ℝ) :
    (TauCeti.dysonSeriesLeft L_op L).adjoint =
      TauCeti.dysonSeriesLeft (fun s ↦ (L_op (L - s)).adjoint) L :=
  NumericalAnalysis.adjoint_dysonSeriesLeft hL L
end VariationalGradient

/-! ### 3. Complex Scalar Optimal Phase and Reduced Functional -/
section OptimalPhase
/-- Physics-convention Hermitian inner product $\langle x, y \rangle_{\mathrm{phys}} =
\langle y, x \rangle_{\mathbb{C}}$, linear in $x$ and conjugate-linear in $y$. -/
def physInner (x y : ScalarPulseL2) : ℂ := ⟪y, x⟫_ℂ
theorem physInner_def (x y : ScalarPulseL2) : physInner x y = ⟪y, x⟫_ℂ := by rfl
@[simp] theorem physInner_smul_left (c : ℂ) (x y : ScalarPulseL2) :
    physInner (c • x) y = c * physInner x y := by simp only [physInner_def, inner_smul_right]
@[simp] theorem physInner_smul_right (c : ℂ) (x y : ScalarPulseL2) :
    physInner x (c • y) = starRingEnd ℂ c * physInner x y := by
  simp only [physInner_def, inner_smul_left]
/-- Energy-sum term $F(\varphi_0) = \frac{1}{2}(\|\mathcal{R}_{\mathbb{C}}(\varphi_0)\|^2 +
\|\varphi_0\|^2)$. -/
def poincareF (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) : ℝ :=
  (1 / 2 : ℝ) * (‖R_ℂ φ₀‖ ^ 2 + ‖φ₀‖ ^ 2)
theorem poincareF_def (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) :
    poincareF R_ℂ φ₀ = (1 / 2 : ℝ) * (‖R_ℂ φ₀‖ ^ 2 + ‖φ₀‖ ^ 2) := by rfl
/-- Real overlap $G(\varphi_0) = \Re \langle \mathcal{R}_{\mathbb{C}}(\varphi_0), \varphi_0
\rangle_{\mathrm{phys}}$. -/
def poincareG (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) : ℝ :=
  (physInner (R_ℂ φ₀) φ₀).re
theorem poincareG_def (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) :
    poincareG R_ℂ φ₀ = (physInner (R_ℂ φ₀) φ₀).re := by rfl
/-- Imaginary overlap $H(\varphi_0) = \Im \langle \mathcal{R}_{\mathbb{C}}(\varphi_0), \varphi_0
\rangle_{\mathrm{phys}}$. -/
def poincareH (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) : ℝ :=
  (physInner (R_ℂ φ₀) φ₀).im
theorem poincareH_def (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) :
    poincareH R_ℂ φ₀ = (physInner (R_ℂ φ₀) φ₀).im := by rfl
theorem poincareG_sq_add_poincareH_sq (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) :
    poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2 = ‖physInner (R_ℂ φ₀) φ₀‖ ^ 2 := by
  rw [poincareG_def, poincareH_def, Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
/-- Unit direction $(G, H) / \sqrt{G^2 + H^2}$ on $\mathbb{R}^2$ (totalized to $(0, 0)$ when
$G = H = 0$). -/
def optCosSin (G H : ℝ) : ℝ × ℝ :=
  (G / Real.sqrt (G ^ 2 + H ^ 2), H / Real.sqrt (G ^ 2 + H ^ 2))
theorem optCosSin_def (G H : ℝ) :
    optCosSin G H = (G / Real.sqrt (G ^ 2 + H ^ 2), H / Real.sqrt (G ^ 2 + H ^ 2)) := by rfl
/-- Canonical phase representative $\theta(\varphi_0) = \arg \langle \varphi_0,
\mathcal{R}_{\mathbb{C}}(\varphi_0) \rangle_{\mathbb{C}}$. -/
def optPhase (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) : ℝ :=
  Complex.arg (physInner (R_ℂ φ₀) φ₀)
theorem optPhase_def (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) :
    optPhase R_ℂ φ₀ = Complex.arg (physInner (R_ℂ φ₀) φ₀) := by rfl
/-- Reduced phase-eliminated Poincaré functional $\mathcal{F}(\varphi_0) = F(\varphi_0) -
\sqrt{G(\varphi_0)^2 + H(\varphi_0)^2}$. -/
def reducedPoincareFunctional (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) : ℝ :=
  poincareF R_ℂ φ₀ - Real.sqrt (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2)
theorem reducedPoincareFunctional_def (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) :
    reducedPoincareFunctional R_ℂ φ₀ =
      poincareF R_ℂ φ₀ - Real.sqrt (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2) := by rfl
private theorem physInner_ne_zero {R_ℂ : ScalarPulseL2 → ScalarPulseL2} {φ₀ : ScalarPulseL2}
    (hne : poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2 ≠ 0) : physInner (R_ℂ φ₀) φ₀ ≠ 0 := fun h0 ↦
  hne (by have h := poincareG_sq_add_poincareH_sq R_ℂ φ₀; rw [h0, norm_zero] at h; simpa using h)
private theorem GH_eq_zero_of_sq_add_sq {G H : ℝ} (h0 : G ^ 2 + H ^ 2 = 0) : G = 0 ∧ H = 0 :=
  ⟨by nlinarith [sq_nonneg G], by nlinarith [sq_nonneg H]⟩
/-- Trigonometric expansion $\mathcal{E}(\varphi_0, \theta) = F(\varphi_0) -
(G(\varphi_0)\cos\theta + H(\varphi_0)\sin\theta)$. -/
theorem scalarPoincareFunctional_eq_sub (R_ℂ : ScalarPulseL2 → ScalarPulseL2)
    (φ₀ : ScalarPulseL2) (θ : ℝ) : scalarPoincareFunctional R_ℂ φ₀ θ =
      poincareF R_ℂ φ₀ - (poincareG R_ℂ φ₀ * Real.cos θ + poincareH R_ℂ φ₀ * Real.sin θ) := by
  have hre : RCLike.re ⟪R_ℂ φ₀, Complex.exp ((θ : ℂ) * Complex.I) • φ₀⟫_ℂ =
      poincareG R_ℂ φ₀ * Real.cos θ + poincareH R_ℂ φ₀ * Real.sin θ := by
    rw [inner_smul_right]; change (Complex.exp ((θ : ℂ) * Complex.I) * ⟪R_ℂ φ₀, φ₀⟫_ℂ).re = _
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      ← inner_conj_symm (R_ℂ φ₀) φ₀, Complex.conj_re, Complex.conj_im,
      ← physInner_def, ← poincareG_def, ← poincareH_def]; ring
  rw [scalarPoincareFunctional_def, norm_sub_sq (𝕜 := ℂ), norm_smul,
    mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul, hre, poincareF_def]; ring
theorem cos_optPhase {R_ℂ : ScalarPulseL2 → ScalarPulseL2} {φ₀ : ScalarPulseL2}
    (hne : poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2 ≠ 0) :
    Real.cos (optPhase R_ℂ φ₀) =
      poincareG R_ℂ φ₀ / Real.sqrt (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2) := by
  rw [optPhase_def, Complex.cos_arg (physInner_ne_zero hne), poincareG_def,
    Complex.norm_eq_sqrt_sq_add_sq, poincareH_def]
theorem sin_optPhase (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) :
    Real.sin (optPhase R_ℂ φ₀) =
      poincareH R_ℂ φ₀ / Real.sqrt (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2) := by
  rw [optPhase_def, Complex.sin_arg, poincareH_def, poincareG_def, Complex.norm_eq_sqrt_sq_add_sq]
theorem optCosSin_eq_cos_sin_optPhase {R_ℂ : ScalarPulseL2 → ScalarPulseL2} {φ₀ : ScalarPulseL2}
    (hne : 0 < poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2) :
    optCosSin (poincareG R_ℂ φ₀) (poincareH R_ℂ φ₀) =
      (Real.cos (optPhase R_ℂ φ₀), Real.sin (optPhase R_ℂ φ₀)) := by
  rw [optCosSin_def, cos_optPhase hne.ne', sin_optPhase]
/-- First derivative in $\theta$: $\partial_\theta \mathcal{E}(\varphi_0, \theta) =
G(\varphi_0)\sin\theta - H(\varphi_0)\cos\theta$. -/
theorem hasDerivAt_scalarPoincareFunctional_theta (R_ℂ : ScalarPulseL2 → ScalarPulseL2)
    (φ₀ : ScalarPulseL2) (θ : ℝ) : HasDerivAt (fun τ ↦ scalarPoincareFunctional R_ℂ φ₀ τ)
      (poincareG R_ℂ φ₀ * Real.sin θ - poincareH R_ℂ φ₀ * Real.cos θ) θ := by
  rw [show (fun τ ↦ scalarPoincareFunctional R_ℂ φ₀ τ) = fun τ ↦
      poincareF R_ℂ φ₀ - (poincareG R_ℂ φ₀ * Real.cos τ + poincareH R_ℂ φ₀ * Real.sin τ) from
    funext (scalarPoincareFunctional_eq_sub R_ℂ φ₀)]
  exact ((hasDerivAt_const θ (poincareF R_ℂ φ₀)).sub
    (((Real.hasDerivAt_cos θ).const_mul (poincareG R_ℂ φ₀)).add
      ((Real.hasDerivAt_sin θ).const_mul (poincareH R_ℂ φ₀)))).congr_deriv (by ring)
/-- Second derivative in $\theta$: $\partial_\theta^2 \mathcal{E}(\varphi_0, \theta) =
G(\varphi_0)\cos\theta + H(\varphi_0)\sin\theta$. -/
theorem hasDerivAt_two_scalarPoincareFunctional_theta (R_ℂ : ScalarPulseL2 → ScalarPulseL2)
    (φ₀ : ScalarPulseL2) (θ : ℝ) :
    HasDerivAt (fun τ ↦ poincareG R_ℂ φ₀ * Real.sin τ - poincareH R_ℂ φ₀ * Real.cos τ)
      (poincareG R_ℂ φ₀ * Real.cos θ + poincareH R_ℂ φ₀ * Real.sin θ) θ :=
  (((Real.hasDerivAt_sin θ).const_mul (poincareG R_ℂ φ₀)).sub
    ((Real.hasDerivAt_cos θ).const_mul (poincareH R_ℂ φ₀))).congr_deriv (by ring)
theorem scalarPoincareFunctional_eq_reduced_add_sq (R_ℂ : ScalarPulseL2 → ScalarPulseL2)
    (φ₀ : ScalarPulseL2) (θ : ℝ) :
    scalarPoincareFunctional R_ℂ φ₀ θ - reducedPoincareFunctional R_ℂ φ₀ =
      Real.sqrt (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2) *
        (1 - Real.cos (θ - optPhase R_ℂ φ₀)) := by
  rw [scalarPoincareFunctional_eq_sub, reducedPoincareFunctional_def]
  set r := Real.sqrt (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2)
  by_cases h0 : poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2 = 0
  · obtain ⟨hG, hH⟩ := GH_eq_zero_of_sq_add_sq h0; simp [r, hG, hH]
  · have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    rw [Real.cos_sub, cos_optPhase h0, sin_optPhase]
    change _ = r * (1 - (Real.cos θ * (poincareG R_ℂ φ₀ / r) +
      Real.sin θ * (poincareH R_ℂ φ₀ / r))); field_simp [hr_pos.ne']; ring
theorem reducedPoincareFunctional_eq_scalarPoincareFunctional_optPhase
    (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) :
    reducedPoincareFunctional R_ℂ φ₀ = scalarPoincareFunctional R_ℂ φ₀ (optPhase R_ℂ φ₀) := by
  have h := scalarPoincareFunctional_eq_reduced_add_sq R_ℂ φ₀ (optPhase R_ℂ φ₀)
  simp only [sub_self, Real.cos_zero, mul_zero] at h; linarith
theorem reducedPoincareFunctional_le_scalarPoincareFunctional
    (R_ℂ : ScalarPulseL2 → ScalarPulseL2) (φ₀ : ScalarPulseL2) (θ : ℝ) :
    reducedPoincareFunctional R_ℂ φ₀ ≤ scalarPoincareFunctional R_ℂ φ₀ θ := by
  have hdiff := scalarPoincareFunctional_eq_reduced_add_sq R_ℂ φ₀ θ
  linarith [mul_nonneg (Real.sqrt_nonneg (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2))
    (sub_nonneg.mpr (Real.cos_le_one (θ - optPhase R_ℂ φ₀)))]
private theorem scalarPoincareFunctional_eq_reduced_of_optCosSin
    {R_ℂ : ScalarPulseL2 → ScalarPulseL2} {φ₀ : ScalarPulseL2} {θ : ℝ}
    (hcs : (Real.cos θ, Real.sin θ) = optCosSin (poincareG R_ℂ φ₀) (poincareH R_ℂ φ₀))
    (hne : 0 < poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2) :
    scalarPoincareFunctional R_ℂ φ₀ θ = reducedPoincareFunctional R_ℂ φ₀ := by
  set r := Real.sqrt (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hne
  have hcos : Real.cos θ = poincareG R_ℂ φ₀ / r :=
    (congrArg Prod.fst hcs).trans (congrArg Prod.fst (optCosSin_def _ _))
  have hsin : Real.sin θ = poincareH R_ℂ φ₀ / r :=
    (congrArg Prod.snd hcs).trans (congrArg Prod.snd (optCosSin_def _ _))
  rw [scalarPoincareFunctional_eq_sub, reducedPoincareFunctional_def, hcos, hsin]
  congr 1; calc poincareG R_ℂ φ₀ * (poincareG R_ℂ φ₀ / r) + poincareH R_ℂ φ₀ *
      (poincareH R_ℂ φ₀ / r) = (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2) / r := by ring
    _ = r ^ 2 / r := by rw [Real.sq_sqrt hne.le]
    _ = r := by rw [sq, mul_div_cancel_right₀ _ hr_pos.ne']
/-- Exact characterization of local minimizers in $\theta$ when $G(\varphi_0)^2 +
H(\varphi_0)^2 > 0$: $\theta$ is a local minimum of $\tau \mapsto \mathcal{E}(\varphi_0, \tau)$
iff $(\cos\theta, \sin\theta) = (G, H)/\sqrt{G^2 + H^2}$. -/
theorem isLocalMin_scalarPoincareFunctional_theta_iff (R_ℂ : ScalarPulseL2 → ScalarPulseL2)
    {φ₀ : ScalarPulseL2} (hne : 0 < poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2) (θ : ℝ) :
    IsLocalMin (fun τ ↦ scalarPoincareFunctional R_ℂ φ₀ τ) θ ↔
      (Real.cos θ, Real.sin θ) = optCosSin (poincareG R_ℂ φ₀) (poincareH R_ℂ φ₀) := by
  set G := poincareG R_ℂ φ₀; set H := poincareH R_ℂ φ₀; set r := Real.sqrt (G ^ 2 + H ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hne
  have hr_sq : r ^ 2 = G ^ 2 + H ^ 2 := Real.sq_sqrt hne.le
  constructor
  · intro hmin
    have hd0 := hmin.hasDerivAt_eq_zero (hasDerivAt_scalarPoincareFunctional_theta R_ℂ φ₀ θ)
    have hsc : G * Real.sin θ = H * Real.cos θ := sub_eq_zero.mp hd0
    have hlin_sq : (G * Real.cos θ + H * Real.sin θ) ^ 2 = r ^ 2 := by
      have hid : (G * Real.cos θ + H * Real.sin θ) ^ 2 = (G ^ 2 + H ^ 2) *
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) - (G * Real.sin θ - H * Real.cos θ) ^ 2 := by ring
      rw [hid, Real.cos_sq_add_sin_sq, hd0, hr_sq]; ring
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hlin_sq with hpos_dot | hneg_dot
    · have h1 : (Real.cos θ - G / r) ^ 2 + (Real.sin θ - H / r) ^ 2 = 0 := by
        calc (Real.cos θ - G / r) ^ 2 + (Real.sin θ - H / r) ^ 2
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) + (G ^ 2 + H ^ 2) / r ^ 2 -
                2 * (G * Real.cos θ + H * Real.sin θ) / r := by ring
          _ = 0 := by rw [Real.cos_sq_add_sin_sq, ← hr_sq, hpos_dot]; field_simp [hr_pos.ne']; ring
      rw [optCosSin_def]
      exact Prod.ext (sub_eq_zero.mp (by nlinarith [sq_nonneg (Real.sin θ - H / r)]))
        (sub_eq_zero.mp (by nlinarith [sq_nonneg (Real.cos θ - G / r)]))
    · exfalso; rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem] at hmin
      obtain ⟨U, hU, hle⟩ := hmin; obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
      let ε : ℝ := min (δ / 2) Real.pi; have hε_pos : 0 < ε := lt_min (half_pos hδ) Real.pi_pos
      have hle_ε := hle (θ + ε) (hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)))
      have hexp : scalarPoincareFunctional R_ℂ φ₀ (θ + ε) -
          scalarPoincareFunctional R_ℂ φ₀ θ = -r * (1 - Real.cos ε) := by
        rw [scalarPoincareFunctional_eq_sub, scalarPoincareFunctional_eq_sub, Real.cos_add,
          Real.sin_add]
        have h1 : G * (Real.cos θ * Real.cos ε - Real.sin θ * Real.sin ε) + H * (Real.sin θ *
            Real.cos ε + Real.cos θ * Real.sin ε) = (G * Real.cos θ + H * Real.sin θ) *
            Real.cos ε + (H * Real.cos θ - G * Real.sin θ) * Real.sin ε := by ring
        rw [h1, hneg_dot, hsc, sub_self, zero_mul, add_zero]; ring
      have hcos_lt : Real.cos ε < 1 := Real.cos_zero ▸
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hε_pos.le, min_le_right _ _⟩ hε_pos
      nlinarith
  · intro hcs; have heq := scalarPoincareFunctional_eq_reduced_of_optCosSin hcs hne
    exact (isMinOn_iff.mpr fun τ _ ↦
      heq ▸ reducedPoincareFunctional_le_scalarPoincareFunctional R_ℂ φ₀ τ).isLocalMin
      Filter.univ_mem
private theorem fderiv_scalarPoincareFunctional_pulse {R_ℂ : ScalarPulseL2 → ScalarPulseL2}
    {M : ScalarPulseL2 →L[ℝ] ScalarPulseL2} {φ₀ : ScalarPulseL2} (θ : ℝ)
    (hR : HasFDerivAt R_ℂ M φ₀) : HasFDerivAt (fun φ ↦ scalarPoincareFunctional R_ℂ φ θ)
      (innerSL ℝ (scalarToVecPulse.symm (poincareGrad
        (lieCLM scalarToVecPulse ∘L M ∘L lieCLM scalarToVecPulse.symm)
        (poincareResidual (scalarToVecPulse ∘ R_ℂ ∘ scalarToVecPulse.symm)
          (scalarToVecPulse φ₀) θ) θ))) φ₀ := by
  have hR' : HasFDerivAt R_ℂ M (lieCLM scalarToVecPulse.symm (scalarToVecPulse φ₀)) := by
    simpa using hR
  have hcomp : HasFDerivAt (scalarToVecPulse ∘ R_ℂ ∘ scalarToVecPulse.symm)
      (lieCLM scalarToVecPulse ∘L M ∘L lieCLM scalarToVecPulse.symm) (scalarToVecPulse φ₀) :=
    (lieCLM scalarToVecPulse).hasFDerivAt.comp (scalarToVecPulse φ₀)
      (hR'.comp (scalarToVecPulse φ₀) (lieCLM scalarToVecPulse.symm).hasFDerivAt)
  refine (((hasFDerivAt_poincareFunctional_pulse θ hcomp).comp φ₀
    (lieCLM scalarToVecPulse).hasFDerivAt).congr_of_eventuallyEq (.of_forall fun φ ↦
      scalarPoincareFunctional_eq_poincareFunctional R_ℂ φ θ)).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  change ⟪poincareGrad _ _ θ, scalarToVecPulse u⟫_ℝ =
    ⟪scalarToVecPulse.symm (poincareGrad _ _ θ), u⟫_ℝ
  conv_lhs => rw [← scalarToVecPulse.apply_symm_apply (poincareGrad _ _ θ)]
  rw [inner_scalarToVecPulse, ← real_inner_scalarPulse]
/-- Fréchet differentiability and exact chain-rule / envelope gradient identity for the reduced
functional $\mathcal{F}(\varphi_0)$ whenever $G(\varphi_0)^2 + H(\varphi_0)^2 \neq 0$. -/
theorem hasFDerivAt_reducedPoincareFunctional {R_ℂ : ScalarPulseL2 → ScalarPulseL2}
    {M : ScalarPulseL2 →L[ℝ] ScalarPulseL2} {φ₀ : ScalarPulseL2}
    (hR : HasFDerivAt R_ℂ M φ₀) (hne : poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2 ≠ 0) :
    HasFDerivAt (reducedPoincareFunctional R_ℂ)
      (innerSL ℝ (scalarToVecPulse.symm (poincareGrad
        (scalarToVecPulse.toLinearIsometry.toContinuousLinearMap ∘L M ∘L
          scalarToVecPulse.symm.toLinearIsometry.toContinuousLinearMap)
        (poincareResidual (scalarToVecPulse ∘ R_ℂ ∘ scalarToVecPulse.symm)
          (scalarToVecPulse φ₀) (optPhase R_ℂ φ₀)) (optPhase R_ℂ φ₀)))) φ₀ := by
  have hF : HasFDerivAt (poincareF R_ℂ)
      ((1 / 2 : ℝ) • ((2 : ℝ) • (innerSL ℝ (R_ℂ φ₀)).comp M + (2 : ℝ) • innerSL ℝ φ₀)) φ₀ :=
    ((((hR.norm_sq).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
      simp [two_smul])).add (((hasStrictFDerivAt_norm_sq φ₀).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [two_smul]))).const_mul
      (1 / 2 : ℝ)).congr_of_eventuallyEq (.of_forall fun φ ↦ (poincareF_def R_ℂ φ).symm)
  let I_fd := (fderivInnerCLM ℂ (φ₀, R_ℂ φ₀)).comp ((ContinuousLinearMap.id ℝ ScalarPulseL2).prod M)
  have hI : HasFDerivAt (fun φ ↦ physInner (R_ℂ φ) φ) I_fd φ₀ :=
    HasFDerivAt.inner ℂ (hasFDerivAt_id φ₀) hR
  have hG : HasFDerivAt (poincareG R_ℂ) (Complex.reCLM.comp I_fd) φ₀ :=
    Complex.reCLM.hasFDerivAt.comp φ₀ hI
  have hH : HasFDerivAt (poincareH R_ℂ) (Complex.imCLM.comp I_fd) φ₀ :=
    Complex.imCLM.hasFDerivAt.comp φ₀ hI
  have hG2 : HasFDerivAt (fun φ ↦ poincareG R_ℂ φ ^ 2)
      (((2 : ℝ) * poincareG R_ℂ φ₀) • (Complex.reCLM.comp I_fd)) φ₀ :=
    (hG.pow 2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hH2 : HasFDerivAt (fun φ ↦ poincareH R_ℂ φ ^ 2)
      (((2 : ℝ) * poincareH R_ℂ φ₀) • (Complex.imCLM.comp I_fd)) φ₀ :=
    (hH.pow 2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hred := (hF.sub ((hG2.add hH2).sqrt hne)).congr_of_eventuallyEq
    (.of_forall fun φ ↦ (reducedPoincareFunctional_def R_ℂ φ).symm)
  set θ₀ := optPhase R_ℂ φ₀
  have hE := fderiv_scalarPoincareFunctional_pulse θ₀ hR
  have hE2 : HasFDerivAt (fun φ ↦ scalarPoincareFunctional R_ℂ φ θ₀)
      (((1 / 2 : ℝ) • ((2 : ℝ) • (innerSL ℝ (R_ℂ φ₀)).comp M + (2 : ℝ) • innerSL ℝ φ₀)) -
        (Real.cos θ₀ • (Complex.reCLM.comp I_fd) +
         Real.sin θ₀ • (Complex.imCLM.comp I_fd))) φ₀ :=
    (hF.sub ((hG.const_mul (Real.cos θ₀)).add (hH.const_mul (Real.sin θ₀)))).congr_of_eventuallyEq
      (.of_forall fun φ ↦ by
        change scalarPoincareFunctional R_ℂ φ θ₀ =
          poincareF R_ℂ φ - (Real.cos θ₀ * poincareG R_ℂ φ + Real.sin θ₀ * poincareH R_ℂ φ)
        rw [scalarPoincareFunctional_eq_sub]; ring)
  refine hred.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  have hu := congrArg (fun T : ScalarPulseL2 →L[ℝ] ℝ ↦ T u) (hE.unique hE2)
  change _ = _ at hu ⊢; rw [hu]
  set r := Real.sqrt (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hne))
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  rw [cos_optPhase hne, sin_optPhase R_ℂ φ₀]
  change (1 / 2) * (2 * (innerSL ℝ (R_ℂ φ₀)) (M u) + 2 * (innerSL ℝ φ₀) u) -
      1 / (2 * r) * (2 * poincareG R_ℂ φ₀ * (I_fd u).re + 2 * poincareH R_ℂ φ₀ * (I_fd u).im) =
    (1 / 2) * (2 * (innerSL ℝ (R_ℂ φ₀)) (M u) + 2 * (innerSL ℝ φ₀) u) -
      (poincareG R_ℂ φ₀ / r * (I_fd u).re + poincareH R_ℂ φ₀ / r * (I_fd u).im)
  field_simp [hr_pos.ne']
/-- Exact equality between the Fréchet gradient of $\mathcal{F}$ and the Fréchet gradient of
$\mathcal{E}(\cdot, \theta(\varphi_0))$ whenever $G(\varphi_0)^2 + H(\varphi_0)^2 \neq 0$. -/
theorem hasFDerivAt_reducedPoincareFunctional_eq_poincareFunctional
    {R_ℂ : ScalarPulseL2 → ScalarPulseL2} {M : ScalarPulseL2 →L[ℝ] ScalarPulseL2}
    {φ₀ : ScalarPulseL2} (hR : HasFDerivAt R_ℂ M φ₀)
    (hne : poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2 ≠ 0) :
    ∃ D : ScalarPulseL2 →L[ℝ] ℝ, HasFDerivAt (reducedPoincareFunctional R_ℂ) D φ₀ ∧
      HasFDerivAt (fun φ ↦ scalarPoincareFunctional R_ℂ φ (optPhase R_ℂ φ₀)) D φ₀ :=
  ⟨_, hasFDerivAt_reducedPoincareFunctional hR hne,
    fderiv_scalarPoincareFunctional_pulse (optPhase R_ℂ φ₀) hR⟩
private theorem exp_I_mul_arg {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z / ‖z‖ := by
  rw [mul_comm Complex.I]; exact (eq_div_iff (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr hz))).mpr ((mul_comm _ _).trans (Complex.norm_mul_exp_arg_mul_I z))
private theorem exists_local_optPhase_branch {R_ℂ : ScalarPulseL2 → ScalarPulseL2}
    {φ₀ : ScalarPulseL2} {θ : ℝ} (hcont : ContinuousAt R_ℂ φ₀)
    (hne : 0 < poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2)
    (hcs : (Real.cos θ, Real.sin θ) = optCosSin (poincareG R_ℂ φ₀) (poincareH R_ℂ φ₀)) :
    ∃ θ_loc : ScalarPulseL2 → ℝ, ContinuousAt θ_loc φ₀ ∧ θ_loc φ₀ = θ ∧
      ∀ φ, scalarPoincareFunctional R_ℂ φ (θ_loc φ) = reducedPoincareFunctional R_ℂ φ := by
  let z : ScalarPulseL2 → ℂ := fun φ ↦ physInner (R_ℂ φ) φ
  let c : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
  have hc_norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I (-θ)
  let w : ScalarPulseL2 → ℂ := fun φ ↦ c * z φ
  have hw0_pos : 0 < (w φ₀).re ∧ (w φ₀).im = 0 := by
    set r := Real.sqrt (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hne
    have hcos : Real.cos θ = poincareG R_ℂ φ₀ / r :=
      (congrArg Prod.fst hcs).trans (congrArg Prod.fst (optCosSin_def _ _))
    have hsin : Real.sin θ = poincareH R_ℂ φ₀ / r :=
      (congrArg Prod.snd hcs).trans (congrArg Prod.snd (optCosSin_def _ _))
    have hc_re : c.re = Real.cos θ := by rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hc_im : c.im = -Real.sin θ := by rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    refine ⟨?_, ?_⟩
    · change 0 < (c * z φ₀).re
      rw [Complex.mul_re, hc_re, hc_im, show (z φ₀).re = poincareG R_ℂ φ₀ from rfl,
        show (z φ₀).im = poincareH R_ℂ φ₀ from rfl, hcos, hsin]
      have hre : poincareG R_ℂ φ₀ / r * poincareG R_ℂ φ₀ -
          -(poincareH R_ℂ φ₀ / r) * poincareH R_ℂ φ₀ = r := by
        calc _ = (poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2) / r := by ring
          _ = r ^ 2 / r := by rw [Real.sq_sqrt hne.le]
          _ = r := by rw [sq, mul_div_cancel_right₀ _ hr_pos.ne']
      linarith
    · change (c * z φ₀).im = 0
      rw [Complex.mul_im, hc_re, hc_im, show (z φ₀).re = poincareG R_ℂ φ₀ from rfl,
        show (z φ₀).im = poincareH R_ℂ φ₀ from rfl, hcos, hsin]; ring
  let θ_loc : ScalarPulseL2 → ℝ := fun φ ↦ θ + Complex.arg (w φ)
  refine ⟨θ_loc, continuousAt_const.add ((Complex.continuousAt_arg
    (Complex.slitPlane_eq_union.symm ▸ Or.inl hw0_pos.1)).comp
    (continuousAt_const.mul (continuousAt_id.inner hcont))),
    by simp [θ_loc, Complex.arg_eq_zero_iff.mpr ⟨hw0_pos.1.le, hw0_pos.2⟩], fun φ ↦ ?_⟩
  by_cases h0 : poincareG R_ℂ φ ^ 2 + poincareH R_ℂ φ ^ 2 = 0
  · obtain ⟨hG, hH⟩ := GH_eq_zero_of_sq_add_sq h0
    rw [scalarPoincareFunctional_eq_sub, reducedPoincareFunctional_def, h0, hG, hH]; simp
  · have hzφ : z φ ≠ 0 := physInner_ne_zero h0
    have hexp : Complex.exp (Complex.I * (θ_loc φ : ℂ)) =
        Complex.exp (Complex.I * (optPhase R_ℂ φ : ℂ)) := by
      dsimp only [θ_loc]; rw [Complex.ofReal_add, mul_add, Complex.exp_add,
        exp_I_mul_arg (mul_ne_zero (Complex.exp_ne_zero _) hzφ), optPhase_def, exp_I_mul_arg hzφ]
      change Complex.exp (Complex.I * ↑θ) * (c * z φ / ↑‖c * z φ‖) = z φ / ↑‖z φ‖
      rw [norm_mul, hc_norm, one_mul, ← mul_div_assoc, ← mul_assoc,
        show Complex.exp (Complex.I * (θ : ℂ)) * c = 1 from by
          dsimp only [c]; rw [← Complex.exp_add]; simp [mul_comm], one_mul]
    rw [scalarPoincareFunctional_def, hexp, ← scalarPoincareFunctional_def,
      ← reducedPoincareFunctional_eq_scalarPoincareFunctional_optPhase]
/-- Backward local-min equivalence: local min $\varphi_0$ of $\mathcal{F}$ and optimal $\theta$
give local min $(\varphi_0, \theta)$ of $\mathcal{E}$. -/
theorem isLocalMin_uncurry_of_isLocalMin_reduced {R_ℂ : ScalarPulseL2 → ScalarPulseL2}
    {φ₀ : ScalarPulseL2} {θ : ℝ} (hF : IsLocalMin (reducedPoincareFunctional R_ℂ) φ₀)
    (hθ : IsLocalMin (fun τ ↦ scalarPoincareFunctional R_ℂ φ₀ τ) θ) :
    IsLocalMin (Function.uncurry (scalarPoincareFunctional R_ℂ)) (φ₀, θ) := by
  have hE0 : scalarPoincareFunctional R_ℂ φ₀ θ = reducedPoincareFunctional R_ℂ φ₀ := by
    by_cases h0 : poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2 = 0
    · obtain ⟨hG, hH⟩ := GH_eq_zero_of_sq_add_sq h0
      rw [scalarPoincareFunctional_eq_sub, reducedPoincareFunctional_def, h0, hG, hH]; simp
    · have hne : 0 < poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0)
      exact scalarPoincareFunctional_eq_reduced_of_optCosSin
        ((isLocalMin_scalarPoincareFunctional_theta_iff R_ℂ hne θ).mp hθ) hne
  change ∀ᶠ p in 𝓝 (φ₀, θ), _ ≤ _; rw [nhds_prod_eq]; rw [IsLocalMin, IsMinFilter] at hF
  filter_upwards [hF.prod_mk (Eventually.of_forall fun _ : ℝ ↦ True.intro)] with p ⟨hp1, _⟩
  change scalarPoincareFunctional R_ℂ φ₀ θ ≤ scalarPoincareFunctional R_ℂ p.1 p.2
  exact hE0.le.trans (hp1.trans (reducedPoincareFunctional_le_scalarPoincareFunctional R_ℂ p.1 p.2))
/-- Optimal-phase local-minimum equivalence: for $\mathcal{R}_{\mathbb{C}}$ continuous at
$\varphi_0$ with $G(\varphi_0)^2 + H(\varphi_0)^2 > 0$, $(\varphi_0, \theta)$ locally minimizes
$\mathcal{E}$ iff $\varphi_0$ locally minimizes $\mathcal{F}$ and $\theta$ locally minimizes
$\mathcal{E}(\varphi_0, \cdot)$. -/
theorem isLocalMin_scalarPoincareFunctional_iff {R_ℂ : ScalarPulseL2 → ScalarPulseL2}
    {φ₀ : ScalarPulseL2} (hcont : ContinuousAt R_ℂ φ₀)
    (hne : 0 < poincareG R_ℂ φ₀ ^ 2 + poincareH R_ℂ φ₀ ^ 2) (θ : ℝ) :
    IsLocalMin (Function.uncurry (scalarPoincareFunctional R_ℂ)) (φ₀, θ) ↔
      IsLocalMin (reducedPoincareFunctional R_ℂ) φ₀ ∧
        IsLocalMin (fun τ ↦ scalarPoincareFunctional R_ℂ φ₀ τ) θ := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hF, hθ⟩ ↦ isLocalMin_uncurry_of_isLocalMin_reduced hF hθ⟩
  have hθ : IsLocalMin (fun τ ↦ scalarPoincareFunctional R_ℂ φ₀ τ) θ :=
    hmin.comp_continuous (f := Function.uncurry (scalarPoincareFunctional R_ℂ))
      (g := fun τ ↦ (φ₀, τ)) (continuousAt_const.prodMk continuousAt_id)
  have hcs := (isLocalMin_scalarPoincareFunctional_theta_iff R_ℂ hne θ).mp hθ
  obtain ⟨θ_loc, hθ_cont, hθ0, hθ_eq⟩ := exists_local_optPhase_branch hcont hne hcs
  have hcomp : IsLocalMin (fun φ ↦ scalarPoincareFunctional R_ℂ φ (θ_loc φ)) φ₀ :=
    (hθ0 ▸ hmin).comp_continuous (f := Function.uncurry (scalarPoincareFunctional R_ℂ))
      (g := fun φ ↦ (φ, θ_loc φ)) (continuousAt_id.prodMk hθ_cont)
  exact ⟨(Filter.EventuallyEq.isLocalMin_iff (.of_forall fun φ ↦ hθ_eq φ)).mp hcomp, hθ⟩
end OptimalPhase

/-! ### 4. Erratum 2 Counterexamples (`VSSIAP23Article.tex:612, 617, 636`) -/
section Erratum2
/-- Unit-box scalar pulse $\mathbf{1}_{[a,b)} \in L^2(\mathbb{R}, \mathbb{C})$. -/
def boxScalarPulse (a b : ℝ) : ScalarPulseL2 :=
  indicatorConstLp (p := 2) (s := Set.Ico a b) measurableSet_Ico
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (1 : ℂ)
/-- Unit-box scalar pulse $\mathbf{1}_{[0,1)} \in L^2(\mathbb{R}, \mathbb{C})$. -/
def unitBoxScalarPulse : ScalarPulseL2 := boxScalarPulse 0 1
private theorem norm_boxScalarPulse (a b : ℝ) (h : b - a = 1) : ‖boxScalarPulse a b‖ = 1 := by
  rw [boxScalarPulse, norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
  simp [Measure.real, Real.volume_Ico, h]
private theorem inner_boxScalarPulse_disjoint (a₁ b₁ a₂ b₂ : ℝ) (hd : b₁ ≤ a₂) :
    ⟪boxScalarPulse a₁ b₁, boxScalarPulse a₂ b₂⟫_ℂ = 0 := by
  rw [boxScalarPulse, boxScalarPulse, L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ico
    measurableSet_Ico (hμs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (hμt := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top), Set.Ico_inter_Ico]
  have hle : min b₁ b₂ - max a₁ a₂ ≤ 0 := by linarith [min_le_left b₁ b₂, le_max_right a₁ a₂]
  simp [Measure.real, Real.volume_Ico, ENNReal.ofReal_eq_zero.mpr hle]
/-- Omitting the norm-square exponent violates the trigonometric expansion, since
$\frac{1}{2}\|0 - e^{i\cdot 0}\varphi_0\| \neq F(\varphi_0) - G(\varphi_0)$ for
$\varphi_0 = 2 \cdot \mathbf{1}_{[0,1)}$. -/
theorem erratum_norm_unSquared_ne :
    let R_ℂ : ScalarPulseL2 → ScalarPulseL2 := fun _ ↦ 0
    let φ₀ : ScalarPulseL2 := (2 : ℂ) • unitBoxScalarPulse
    (1 / 2 : ℝ) * ‖R_ℂ φ₀ - Complex.exp (Complex.I * (0 : ℝ)) • φ₀‖ ≠
      poincareF R_ℂ φ₀ - (poincareG R_ℂ φ₀ * Real.cos 0 + poincareH R_ℂ φ₀ * Real.sin 0) := by
  intro R_ℂ φ₀; have hn : ‖φ₀‖ = 2 := by
    simp [φ₀, norm_smul, unitBoxScalarPulse, norm_boxScalarPulse 0 1 (by norm_num)]
  simp only [R_ℂ, poincareF_def, poincareG_def, poincareH_def, physInner_def]
  simp [norm_zero, hn]; norm_num
/-- At a nonzero pulse $e_0$ with $G(e_0)^2 + H(e_0)^2 = 0$, phase $0$ globally minimizes
$\theta \mapsto \mathcal{E}(e_0, \theta)$ while no scalar multiple of $(G(e_0), H(e_0))$ equals
$(\cos\theta, \sin\theta)$. -/
theorem erratum_degenerate_GH_globalMin_ne_optCosSin :
    let e₀ : ScalarPulseL2 := unitBoxScalarPulse
    let R_ℂ : ScalarPulseL2 → ScalarPulseL2 := fun _ ↦ boxScalarPulse 1 2
    e₀ ≠ 0 ∧
      poincareG R_ℂ e₀ ^ 2 + poincareH R_ℂ e₀ ^ 2 = 0 ∧
      Real.sqrt (poincareG R_ℂ e₀ ^ 2 + poincareH R_ℂ e₀ ^ 2) = 0 ∧
      IsMinOn (scalarPoincareFunctional R_ℂ e₀) Set.univ 0 ∧
      ∀ θ : ℝ, ¬ ∃ c : ℝ,
        (Real.cos θ, Real.sin θ) = (c * poincareG R_ℂ e₀, c * poincareH R_ℂ e₀) := by
  intro e₀ R_ℂ
  have he₀ : ‖e₀‖ = 1 := norm_boxScalarPulse 0 1 (by norm_num)
  have hne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀; norm_num at he₀
  have horth : ⟪e₀, boxScalarPulse 1 2⟫_ℂ = 0 := inner_boxScalarPulse_disjoint 0 1 1 2 (by norm_num)
  have hG : poincareG R_ℂ e₀ = 0 := by simp [R_ℂ, poincareG_def, physInner_def, horth]
  have hH : poincareH R_ℂ e₀ = 0 := by simp [R_ℂ, poincareH_def, physInner_def, horth]
  have hGH : poincareG R_ℂ e₀ ^ 2 + poincareH R_ℂ e₀ ^ 2 = 0 := by simp [hG, hH]
  refine ⟨hne, hGH, by simp [hGH], isMinOn_iff.mpr fun τ _ ↦ ?_, fun θ ⟨c, hc⟩ ↦ ?_⟩
  · rw [scalarPoincareFunctional_eq_sub, scalarPoincareFunctional_eq_sub, hG, hH]; simp
  · rw [hG, hH, mul_zero] at hc
    have hcos : Real.cos θ = 0 := congrArg Prod.fst hc
    have hsin : Real.sin θ = 0 := congrArg Prod.snd hc
    have h1 := Real.cos_sq_add_sin_sq θ
    rw [hcos, hsin] at h1; norm_num at h1
/-- Local optimality of $\mathcal{F}$ at $\varphi_0$ does not imply $(\varphi_0, \theta)$ locally
minimizes $\mathcal{E}$ for arbitrary $\theta$ ($\mathcal{R}_{\mathbb{C}} = \mathrm{id}$,
$\theta = \pi$). -/
theorem erratum_localMin_reduced_not_localMin_arbitrary_theta :
    let R_ℂ : ScalarPulseL2 → ScalarPulseL2 := id
    IsLocalMin (reducedPoincareFunctional R_ℂ) unitBoxScalarPulse ∧
      ¬ IsLocalMin (Function.uncurry (scalarPoincareFunctional R_ℂ))
        (unitBoxScalarPulse, Real.pi) := by
  intro R_ℂ; have he₀ : ‖unitBoxScalarPulse‖ = 1 := norm_boxScalarPulse 0 1 (by norm_num)
  have hF_zero : reducedPoincareFunctional R_ℂ = fun _ ↦ 0 := funext fun φ ↦ by
    have hz : physInner (R_ℂ φ) φ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      simp [R_ℂ, physInner_def, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rw [reducedPoincareFunctional_def, poincareF_def, poincareG_def, poincareH_def, hz,
      Complex.ofReal_re, Complex.ofReal_im]
    simp only [R_ℂ, id_eq, sq, mul_zero, add_zero,
      Real.sqrt_mul_self (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; ring
  refine ⟨hF_zero ▸ isLocalMin_const, fun hmin ↦ ?_⟩
  have hθ : IsLocalMin (fun τ ↦ scalarPoincareFunctional R_ℂ unitBoxScalarPulse τ) Real.pi :=
    hmin.comp_continuous (f := Function.uncurry (scalarPoincareFunctional R_ℂ))
      (g := fun τ ↦ (unitBoxScalarPulse, τ)) (continuousAt_const.prodMk continuousAt_id)
  have hz1 : physInner (R_ℂ unitBoxScalarPulse) unitBoxScalarPulse = 1 := by
    simp [R_ℂ, physInner_def, inner_self_eq_norm_sq_to_K, he₀]
  have hG : poincareG R_ℂ unitBoxScalarPulse = 1 := by rw [poincareG_def, hz1, Complex.one_re]
  have hH : poincareH R_ℂ unitBoxScalarPulse = 0 := by rw [poincareH_def, hz1, Complex.one_im]
  have hfst := congrArg Prod.fst ((isLocalMin_scalarPoincareFunctional_theta_iff R_ℂ
    (by rw [hG, hH]; norm_num) Real.pi).mp hθ)
  rw [optCosSin_def, hG, hH] at hfst; simp at hfst; norm_num at hfst
/-- When $G(\varphi_0) = H(\varphi_0) = 0$, a continuous $\mathcal{R}_{\mathbb{C}}$ can make
$(\varphi_0, 0)$ a strict local minimum of $\mathcal{E}$ without $\varphi_0$ locally minimizing
$\mathcal{F}$ (sharpness of $G^2 + H^2 > 0$). -/
theorem erratum_degenerate_GH_localMin_E_not_localMin_F :
    let e₀ := unitBoxScalarPulse; let e₁ := boxScalarPulse 1 2
    let R_ℂ : ScalarPulseL2 → ScalarPulseL2 := fun φ ↦ e₁ - ((10 * ‖φ - e₀‖ : ℝ) : ℂ) • e₀
    Continuous R_ℂ ∧ poincareG R_ℂ e₀ ^ 2 + poincareH R_ℂ e₀ ^ 2 = 0 ∧
      IsLocalMin (Function.uncurry (scalarPoincareFunctional R_ℂ)) (e₀, 0) ∧
      ¬ IsLocalMin (reducedPoincareFunctional R_ℂ) e₀ := by
  intro e₀ e₁ R_ℂ
  have he₀ : ‖e₀‖ = 1 := norm_boxScalarPulse 0 1 (by norm_num); have he₁ : ‖e₁‖ = 1 :=
    norm_boxScalarPulse 1 2 (by norm_num)
  have horth : ⟪e₀, e₁⟫_ℂ = 0 := inner_boxScalarPulse_disjoint 0 1 1 2 (by norm_num)
  have horth' : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hcont : Continuous R_ℂ := continuous_const.sub ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_id.sub continuous_const).norm)).smul continuous_const)
  have hGH0 : poincareG R_ℂ e₀ ^ 2 + poincareH R_ℂ e₀ ^ 2 = 0 := by
    simp [R_ℂ, poincareG_def, poincareH_def, physInner_def, horth]
  have hminE : IsLocalMin (Function.uncurry (scalarPoincareFunctional R_ℂ)) (e₀, 0) := by
    have hE0 : Function.uncurry (scalarPoincareFunctional R_ℂ) (e₀, 0) = 1 := by
      simp [scalarPoincareFunctional_def, R_ℂ, norm_sub_sq (𝕜 := ℂ), horth', he₀, he₁]; norm_num
    rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
    refine ⟨Set.univ ×ˢ Metric.ball (0 : ℝ) 1, (nhds_prod_eq (x := e₀) (y := (0 : ℝ))).symm ▸
      Filter.prod_mem_prod Filter.univ_mem (Metric.ball_mem_nhds 0 (by norm_num)), ?_⟩
    rintro ⟨φ, τ⟩ ⟨_, hτ_ball⟩; rw [hE0]; change 1 ≤ scalarPoincareFunctional R_ℂ φ τ
    set h := φ - e₀; set u : ℂ := Complex.exp (Complex.I * τ)
    have hu : ‖u‖ = 1 := by dsimp only [u]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hcos_lb : 1 / 2 ≤ u.re := by
      have hτ : |τ| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hτ_ball
      dsimp only [u]; rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      linarith [Real.one_sub_sq_div_two_le_cos (x := τ), show τ ^ 2 ≤ 1 by nlinarith [abs_lt.mp hτ]]
    let a : ScalarPulseL2 := e₁ - u • e₀; let b : ScalarPulseL2 := ((10 * ‖h‖ : ℝ) : ℂ) • e₀ + u • h
    have hab : R_ℂ φ - u • φ = a - b := by
      have hφ : φ = e₀ + h := (add_sub_cancel e₀ φ).symm
      dsimp only [R_ℂ, a, b]; conv_lhs => rw [show u • φ = u • (e₀ + h) from congrArg (u • ·) hφ]
      rw [smul_add]; simp only [h]; abel
    have ha_sq : ‖a‖ ^ 2 = 2 := by
      dsimp only [a]; rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hu, one_mul, he₀, he₁, inner_smul_right,
        horth', mul_zero]; norm_num
    have hre_e0 : (⟪a, ((10 * ‖h‖ : ℝ) : ℂ) • e₀⟫_ℂ).re ≤ -5 * ‖h‖ := by
      have hinner : ⟪a, ((10 * ‖h‖ : ℝ) : ℂ) • e₀⟫_ℂ =
          ((10 * ‖h‖ : ℝ) : ℂ) * (-starRingEnd ℂ u) := by
        dsimp only [a]; rw [inner_smul_right, inner_sub_left, horth', zero_sub, inner_smul_left,
          inner_self_eq_norm_sq_to_K, he₀]; push_cast; ring
      rw [hinner, Complex.re_ofReal_mul, Complex.neg_re, Complex.conj_re]; nlinarith [norm_nonneg h]
    have hre_h : (⟪a, u • h⟫_ℂ).re ≤ 2 * ‖h‖ := by
      refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        ((norm_inner_le_norm a (u • h)).trans ?_))
      rw [norm_smul, hu, one_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg a]) (norm_nonneg h)
    have hre_ab : RCLike.re ⟪a, b⟫_ℂ ≤ 0 := by
      change (⟪a, ((10 * ‖h‖ : ℝ) : ℂ) • e₀ + u • h⟫_ℂ).re ≤ 0
      rw [inner_add_right, Complex.add_re]; linarith [norm_nonneg h]
    have hnorm_lb : 2 ≤ ‖a - b‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), ha_sq]; nlinarith [sq_nonneg ‖b‖]
    rw [scalarPoincareFunctional_def, show ‖R_ℂ φ - u • φ‖ ^ 2 = ‖a - b‖ ^ 2 from by rw [hab]]
    linarith
  refine ⟨hcont, hGH0, hminE, fun hFmin ↦ ?_⟩
  rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem] at hFmin
  obtain ⟨U, hU, hle⟩ := hFmin; obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (δ / 2) (1 / 20); have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε_ub : ε ≤ 1 / 20 := min_le_right _ _; let φ : ScalarPulseL2 := ((1 - ε : ℝ) : ℂ) • e₀
  have hh_norm : ‖φ - e₀‖ = ε := by
    have hsub : φ - e₀ = ((-ε : ℝ) : ℂ) • e₀ := by
      dsimp only [φ]; rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul,
        sub_sub_cancel_left, ← neg_smul, ← Complex.ofReal_neg]
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hε, he₀, mul_one]
  have hle_ε := hle φ (hball (by
    rw [Metric.mem_ball, dist_eq_norm, hh_norm]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)))
  have hFe0 : reducedPoincareFunctional R_ℂ e₀ = 1 := by
    rw [reducedPoincareFunctional_def, hGH0, Real.sqrt_zero, sub_zero, poincareF_def]
    simp [R_ℂ, he₀, he₁]; norm_num
  have hFε : reducedPoincareFunctional R_ℂ φ =
      (1 + (10 * ε) ^ 2 + (1 - ε) ^ 2) / 2 - 10 * ε * (1 - ε) := by
    have hzφ : physInner (R_ℂ φ) φ = (((-10 * ε * (1 - ε)) : ℝ) : ℂ) := by
      have horth_φ : ⟪φ, e₁⟫_ℂ = 0 := by dsimp only [φ]; rw [inner_smul_left, horth, mul_zero]
      simp only [R_ℂ, physInner_def, inner_sub_right, inner_smul_right, horth_φ, zero_sub, hh_norm]
      simp only [φ, inner_smul_left, inner_self_eq_norm_sq_to_K, he₀, Complex.conj_ofReal]
      push_cast; ring
    have hRφ : ‖R_ℂ φ‖ ^ 2 = 1 + (10 * ε) ^ 2 := by
      simp only [R_ℂ, hh_norm]; rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), he₀, he₁, inner_smul_right, horth', mul_zero]; simp
    have hφn : ‖φ‖ ^ 2 = (1 - ε) ^ 2 := by
      dsimp only [φ]; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he₀,
        mul_one]
    rw [reducedPoincareFunctional_def, poincareF_def, hRφ, hφn, poincareG_def, poincareH_def, hzφ,
      Complex.ofReal_re, Complex.ofReal_im,
      show (-10 * ε * (1 - ε)) ^ 2 + 0 ^ 2 = (10 * ε * (1 - ε)) ^ 2 by ring,
      Real.sqrt_sq (by nlinarith only [hε, hε_ub])]; ring
  linarith only [hle_ε, hFe0, hFε, show (1 + (10 * ε) ^ 2 + (1 - ε) ^ 2) / 2 - 10 * ε * (1 - ε) =
    1 - ε * (11 - 121 / 2 * ε) from by ring, show 0 < ε * (11 - 121 / 2 * ε) from
      mul_pos hε (by linarith only [hε_ub])]
end Erratum2

end Papers.arxiv_2508_02735
