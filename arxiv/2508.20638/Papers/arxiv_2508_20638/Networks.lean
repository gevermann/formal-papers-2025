module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernesto Pimentel-García, Lucas O. Müller, Carlos Parés, "High-order fully well-balanced numerical
methods for one-dimensional blood flow with discontinuous properties, friction and gravity",
arXiv:2508.20638 (v1), https://arxiv.org/abs/2508.20638. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2508_20638.Model
public import Papers.arxiv_2508_20638.Hyperbolicity
public import Papers.arxiv_2508_20638.SteadyStates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vascular Network Coupling, Boundary Conditions, Windkessel Models, and Hydrostatic Equilibria

Formalization of the 1D vascular network coupling methodology, boundary-value Riemann invariants,
three-element RCR Windkessel lumped-parameter coupling, ADAN86 arterial wall-thickness and
stiffness mechanics, and hydrostatic network equilibria from Section 4 and Section 5.2 of Ernesto
Pimentel-García, Lucas O. Müller, and Carlos Parés, *High-order fully well-balanced numerical
methods for one-dimensional blood flow with discontinuous properties, friction and gravity*
(`arXiv:2508.20638v1`), under standard Lean axioms.

## Main declarations

- **Subsection 4.1 — Junction Riemann solver & rarefaction invariants**:
  `junctionSign`, `riemannInvariantBeta`, `riemannInvariantBeta_self`,
  `hasDerivAt_riemannInvariantBeta`, `riemannInvariantBeta_add`,
  `strictMonoOn_riemannInvariantBeta`, `riemannInvariantBeta_eq_zero_iff`,
  `riemannInvariantBeta_arterial`, `riemannInvariantBeta_adan86`, `IsJunctionRiemannSolution`,
  `junctionBoundaryFlux`, `sum_junctionBoundaryFlux_mass_eq_zero`, `isJunctionRiemannSolution_self`,
  `isAdmissibleContactJump_of_junction_two`, `IsLiteralJunctionTotalPressure`,
  `not_isLiteralJunctionTotalPressure_of_uniform_flow`,
  `literal_junctionTotalPressure_arterial_counterexample`.
- **Subsection 4.2 — Boundary conditions**:
  `prescribeBoundaryArea`, `prescribeBoundaryArea_self`,
  `boundaryState_eq_prescribeBoundaryArea_iff`, `existsUnique_boundaryState_of_area`,
  `strictMonoOn_internalPressure`, `unique_boundaryState_of_pressure`,
  `unique_boundaryState_of_velocity`, `unique_boundaryState_of_flowRate`,
  `existsUnique_boundaryState_of_pressure`.
- **Subsection 4.3 & Section 5.2.1 — Three-element RCR Windkessel coupling**:
  `windkesselRHS`, `windkesselRHS_eq_zero_iff`, `IsTerminalWindkesselCoupled`,
  `windkesselExactSol`, `hasDerivAt_windkesselExactSol`, `eq_windkesselExactSol_of_hasDerivAt`,
  `tendsto_windkesselExactSol_atTop`, `windkessel_steadyState_terminalPressure`,
  `windkessel_steadyState_zeroPven_iff`, `vein_windkessel_steadyState_existsUnique`.
- **Section 5.2.2 — Deadman hydrostatic equilibria, upright venous pressure, & ADAN86 mechanics**:
  `totalEnergy_zero_flow`, `deadman_hydrostatic_pointwise_iff`, `deadman_hydrostatic_iff`,
  `deadman_hydrostatic_pressure_sub`, `uprightVenousPressure`,
  `deadman_hydrostatic_elevation_drop`, `deadman_junction_equilibrium`,
  `deadman_network_equilibrium`, `adan86WallThicknessRatio`, `adan86WallThickness`,
  `adan86Stiffness`, `adan86WallThicknessRatio_pos`, `strictAnti_adan86WallThicknessRatio`,
  `adan86Stiffness_eq_mul_ratio`, `adan86Stiffness_pos`, `isPhysicalState_adan86`.

## Source correspondence

- `arXiv:2508.20638v1`, Section 4 (`\label{section--networks}`):
  * Subsection 4.1: `\label{eq:Riemann_junction}`, mass conservation `(4.3)`, total-pressure
    continuity `(4.4)`, `\label{eqa:riemanninv}`, `\label{eq:numfluxjunc}` (Section 1).
  * Subsection 4.2: boundary prescription via `\label{eqa:riemanninv}` and
    `\label{eq:numfluxjunc}` (Section 2).
  * Subsection 4.3: three-element RCR Windkessel ODE `(4.7)` and terminal coupling (Section 3).
- `arXiv:2508.20638v1`, Section 5.2 (`\label{section--results}`):
  * Subsection 5.2.1 (`\label{fig:singlevessel}`): steady-state terminal pressure
    $p(L) = P_{\mathrm{ven}} + q_{\mathrm{in}}(R_{\mathrm{prox}} + R_{\mathrm{dist}})$ and vein
    RCR test (Section 3).
  * Subsection 5.2.2 (`\label{fig:adan86-overview}`, `\label{fig:deadman}`,
    `\label{fig:deadmanxy}`): ADAN86 arterial rarefaction closed form, empirical wall-thickness
    ratio $h_0 / R_0 = a e^{b R_0} + c e^{d R_0}$ and stiffness $K = E h_0 / ((1 - \nu^2) R_0)$,
    deadman zero-flow hydrostatic pressure balance $\partial_x p = \rho g(x)$, upright distal
    venous pressure `(5.5)` $P_{\mathrm{ven}} = \rho \bar{g} \Delta h$, and multi-vessel network
    hydrostatic equilibrium (Sections 1, 4, and 5).
-/

@[expose] public section

namespace Papers.arxiv_2508_20638

open Real Matrix

/-! ### 1. Coupling 1D Domains at Junctions and Rarefaction Riemann Invariants -/

/-- Orientation sign `g_p^k` of a vessel endpoint meeting a junction or boundary vertex: `+1` at
the vessel outlet (`atOutlet = true`, `x_p^k = L_k`) and `-1` at the vessel inlet
(`atOutlet = false`, `x_p^k = 0`). -/
def junctionSign (atOutlet : Bool) : ℝ := if atOutlet then 1 else -1
theorem junctionSign_def (atOutlet : Bool) :
    junctionSign atOutlet = if atOutlet then 1 else -1 := rfl

@[simp, grind =] theorem junctionSign_true : junctionSign true = 1 := rfl
@[simp, grind =] theorem junctionSign_false : junctionSign false = -1 := rfl
@[simp, grind =] theorem junctionSign_mul_self (atOutlet : Bool) :
    junctionSign atOutlet * junctionSign atOutlet = 1 := by cases atOutlet <;> norm_num
@[simp, grind =] theorem junctionSign_sq (atOutlet : Bool) :
    junctionSign atOutlet ^ 2 = 1 := by cases atOutlet <;> norm_num
@[simp, grind =] theorem abs_junctionSign (atOutlet : Bool) :
    |junctionSign atOutlet| = 1 := by cases atOutlet <;> norm_num

/-- `junctionSign atOutlet` is nonzero for both endpoint orientations. -/
theorem junctionSign_ne_zero (atOutlet : Bool) : junctionSign atOutlet ≠ 0 := by
  cases atOutlet <;> norm_num

/-- Characteristic wave speed `waveSpeed` depends only on `A`, `K`, and `A₀`, not on `q` or `pₑ`. -/
@[simp, grind =] theorem waveSpeed_extendState_eq (m n ρ A q K A₀ pₑ : ℝ) :
    waveSpeed m n ρ (extendState ![A, q] ![K, A₀, pₑ]) =
      waveSpeed m n ρ (extendState ![A, 0] ![K, A₀, 0]) := by
  rw [waveSpeed_def, waveSpeed_def]; simp

/-- Rarefaction wave-speed integral `β(A₁, A₂) = ∫ τ in A₁..A₂, c(τ) / τ` for genuinely nonlinear
characteristic fields. -/
noncomputable def riemannInvariantBeta (m n ρ K A₀ A₁ A₂ : ℝ) : ℝ :=
  ∫ τ in A₁..A₂, waveSpeed m n ρ (extendState ![τ, 0] ![K, A₀, 0]) / τ
theorem riemannInvariantBeta_def (m n ρ K A₀ A₁ A₂ : ℝ) :
    riemannInvariantBeta m n ρ K A₀ A₁ A₂ =
      ∫ τ in A₁..A₂, waveSpeed m n ρ (extendState ![τ, 0] ![K, A₀, 0]) / τ := rfl

@[simp, grind =] theorem riemannInvariantBeta_self (m n ρ K A₀ A : ℝ) :
    riemannInvariantBeta m n ρ K A₀ A A = 0 := by
  rw [riemannInvariantBeta_def, intervalIntegral.integral_same]

private lemma differentiableAt_waveSpeed_area {m n ρ K A₀ τ : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hτ : 0 < τ) :
    DifferentiableAt ℝ (fun s ↦ waveSpeed m n ρ (extendState ![s, 0] ![K, A₀, 0])) τ := by
  have hphys := (isPhysicalState_extendState ![τ, 0] ![K, A₀, 0]).mpr ⟨hτ, hK, hA₀⟩
  have hrad_ne : K / ρ * (τ / A₀) * tubeLawDeriv m n (τ / A₀) ≠ 0 := by
    have hsq : K / ρ * (τ / A₀) * tubeLawDeriv m n (τ / A₀) =
        waveSpeed m n ρ (extendState ![τ, 0] ![K, A₀, 0]) ^ 2 := by
      simpa using (waveSpeed_sq hm hn hρ hphys).symm
    rw [hsq]; exact (sq_pos_of_pos (waveSpeed_pos hm hn hρ hphys)).ne'
  have ha : HasDerivAt (fun s : ℝ ↦ s / A₀) (1 / A₀) τ := by
    simpa using (hasDerivAt_id τ).div_const A₀
  have hφ' := (hasDerivAt_tubeLawDeriv (m := m) (n := n) (div_pos hτ hA₀)).comp τ ha
  have hrad := ((ha.const_mul (K / ρ)).fun_mul
    (by simpa [Function.comp_def] using hφ')).differentiableAt
  rw [show (fun s : ℝ ↦ waveSpeed m n ρ (extendState ![s, 0] ![K, A₀, 0])) =
    fun s : ℝ ↦ Real.sqrt (K / ρ * (s / A₀) * tubeLawDeriv m n (s / A₀)) by
      funext s; rw [waveSpeed_def]; simp]
  exact hrad.sqrt hrad_ne

private lemma continuousOn_betaIntegrand {m n ρ K A₀ : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) :
    ContinuousOn (fun τ ↦ waveSpeed m n ρ (extendState ![τ, 0] ![K, A₀, 0]) / τ) (Set.Ioi 0) :=
  fun τ hτ ↦ (((differentiableAt_waveSpeed_area hm hn hρ hK hA₀ hτ).continuousAt).div
    (continuousAt_id (x := τ)) (Set.mem_Ioi.mp hτ).ne').continuousWithinAt

private lemma uIcc_subset_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Set.uIcc a b ⊆ Set.Ioi 0 :=
  fun x hx ↦ lt_of_lt_of_le (lt_min ha hb) (show min a b ≤ x from hx.1)

private lemma intervalIntegrable_betaIntegrand {m n ρ K A₀ A₁ A₂ : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    IntervalIntegrable (fun τ ↦ waveSpeed m n ρ (extendState ![τ, 0] ![K, A₀, 0]) / τ)
      MeasureTheory.volume A₁ A₂ :=
  ((continuousOn_betaIntegrand hm hn hρ hK hA₀).mono (uIcc_subset_Ioi hA₁ hA₂)).intervalIntegrable

/-- Fundamental-theorem-of-calculus derivative of `riemannInvariantBeta m n ρ K A₀ A₁` with respect
to the upper area limit `A₂ > 0`. -/
theorem hasDerivAt_riemannInvariantBeta {m n ρ K A₀ A₁ A₂ : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    HasDerivAt (riemannInvariantBeta m n ρ K A₀ A₁)
      (waveSpeed m n ρ (extendState ![A₂, 0] ![K, A₀, 0]) / A₂) A₂ := by
  have hcont := continuousOn_betaIntegrand hm hn hρ hK hA₀
  rw [funext (riemannInvariantBeta_def m n ρ K A₀ A₁)]
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_betaIntegrand hm hn hρ hK hA₀ hA₁ hA₂)
    (hcont.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) isOpen_Ioi A₂ hA₂)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hA₂))

/-- Path additivity of `riemannInvariantBeta` across positive cross-sectional areas
`A₁, A₂, A₃ > 0`. -/
theorem riemannInvariantBeta_add {m n ρ K A₀ A₁ A₂ A₃ : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) :
    riemannInvariantBeta m n ρ K A₀ A₁ A₂ + riemannInvariantBeta m n ρ K A₀ A₂ A₃ =
      riemannInvariantBeta m n ρ K A₀ A₁ A₃ := by
  rw [riemannInvariantBeta_def, riemannInvariantBeta_def, riemannInvariantBeta_def]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_betaIntegrand hm hn hρ hK hA₀ hA₁ hA₂)
    (intervalIntegrable_betaIntegrand hm hn hρ hK hA₀ hA₂ hA₃)

/-- Strict monotonicity of `riemannInvariantBeta m n ρ K A₀ A₁` on `Set.Ioi 0` for physical tube
parameters `m > 0`, `n ≤ 0`, `ρ > 0`, `K > 0`, `A₀ > 0`, and `A₁ > 0`. -/
theorem strictMonoOn_riemannInvariantBeta {m n ρ K A₀ A₁ : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) :
    StrictMonoOn (riemannInvariantBeta m n ρ K A₀ A₁) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun x hx ↦
      (hasDerivAt_riemannInvariantBeta hm hn hρ hK hA₀ hA₁ hx).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]
  intro x hx
  have hphys := (isPhysicalState_extendState ![x, 0] ![K, A₀, 0]).mpr ⟨hx, hK, hA₀⟩
  rw [(hasDerivAt_riemannInvariantBeta hm hn hρ hK hA₀ hA₁ hx).deriv]
  exact div_pos (waveSpeed_pos hm hn hρ hphys) hx

/-- `riemannInvariantBeta m n ρ K A₀ A₁ A₂` vanishes on positive areas if and only if `A₂ = A₁`. -/
theorem riemannInvariantBeta_eq_zero_iff {m n ρ K A₀ A₁ A₂ : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    riemannInvariantBeta m n ρ K A₀ A₁ A₂ = 0 ↔ A₂ = A₁ := by
  rw [← riemannInvariantBeta_self m n ρ K A₀ A₁]
  exact (strictMonoOn_riemannInvariantBeta hm hn hρ hK hA₀ hA₁).injOn.eq_iff hA₂ hA₁

private lemma waveSpeed_arterial_eq {m ρ K A₀ τ : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hτ : 0 < τ) :
    waveSpeed m 0 ρ (extendState ![τ, 0] ![K, A₀, 0]) =
      Real.sqrt (K * m / ρ) * (τ / A₀) ^ (m / 2) := by
  have ha : 0 < τ / A₀ := div_pos hτ hA₀
  have hpow : τ / A₀ * (τ / A₀) ^ (m - 1) = (τ / A₀) ^ m := by
    calc τ / A₀ * (τ / A₀) ^ (m - 1)
        = (τ / A₀) ^ (1 : ℝ) * (τ / A₀) ^ (m - 1) := by rw [Real.rpow_one]
      _ = (τ / A₀) ^ (1 + (m - 1)) := (Real.rpow_add ha _ _).symm
      _ = (τ / A₀) ^ m := by ring_nf
  have hrad : K / ρ * (τ / A₀) * tubeLawDeriv m 0 (τ / A₀) = (K * m / ρ) * (τ / A₀) ^ m := by
    rw [tubeLawDeriv_def, zero_mul, sub_zero]
    calc K / ρ * (τ / A₀) * (m * (τ / A₀) ^ (m - 1))
        = (K * m / ρ) * (τ / A₀ * (τ / A₀) ^ (m - 1)) := by ring
      _ = (K * m / ρ) * (τ / A₀) ^ m := by rw [hpow]
  have hsqrt_pow : Real.sqrt ((τ / A₀) ^ m) = (τ / A₀) ^ (m / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]; ring_nf
  rw [waveSpeed_def]
  simp only [extendState_two, Matrix.cons_val_zero, extendState_zero, extendState_three,
    Matrix.cons_val_one, hrad, Real.sqrt_mul (div_pos (mul_pos hK hm) hρ).le, hsqrt_pow]

/-- Exact closed-form evaluation of `riemannInvariantBeta` for pure arterial tube laws (`n = 0`,
`m > 0`): `β(A₁, A₂) = (2 / m) * (c(A₂) - c(A₁))`. -/
theorem riemannInvariantBeta_arterial {m ρ K A₀ A₁ A₂ : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    riemannInvariantBeta m 0 ρ K A₀ A₁ A₂ =
      (2 / m) * (waveSpeed m 0 ρ (extendState ![A₂, 0] ![K, A₀, 0]) -
        waveSpeed m 0 ρ (extendState ![A₁, 0] ![K, A₀, 0])) := by
  let F : ℝ → ℝ := fun τ ↦ (2 / m) * waveSpeed m 0 ρ (extendState ![τ, 0] ![K, A₀, 0])
  let G : ℝ → ℝ := fun τ ↦ (2 / m) * Real.sqrt (K * m / ρ) * (τ / A₀) ^ (m / 2)
  have hderiv : ∀ τ ∈ Set.uIcc A₁ A₂,
      HasDerivAt F (waveSpeed m 0 ρ (extendState ![τ, 0] ![K, A₀, 0]) / τ) τ := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := uIcc_subset_Ioi hA₁ hA₂ hτ
    have ha_pos : 0 < τ / A₀ := div_pos hτ_pos hA₀
    have ha_deriv : HasDerivAt (fun s : ℝ ↦ s / A₀) (1 / A₀) τ := by
      simpa using (hasDerivAt_id τ).div_const A₀
    have hrpow : HasDerivAt (fun s : ℝ ↦ (s / A₀) ^ (m / 2))
        ((m / 2) * (τ / A₀) ^ (m / 2 - 1) * (1 / A₀)) τ := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := m / 2) (Or.inl ha_pos.ne')).comp τ ha_deriv
    have hG_deriv := hrpow.const_mul ((2 / m) * Real.sqrt (K * m / ρ))
    have heq_nhds : F =ᶠ[nhds τ] G := by
      filter_upwards [isOpen_Ioi.mem_nhds hτ_pos] with s hs
      simp only [F, G, waveSpeed_arterial_eq hm hρ hK hA₀ hs, mul_assoc]
    have hpow_div : (τ / A₀) ^ (m / 2 - 1) * (1 / A₀) = (τ / A₀) ^ (m / 2) / τ := by
      rw [Real.rpow_sub ha_pos, Real.rpow_one]; field_simp [hτ_pos.ne', hA₀.ne']
    refine (hG_deriv.congr_of_eventuallyEq heq_nhds).congr_deriv ?_
    rw [mul_assoc (m / 2), hpow_div, waveSpeed_arterial_eq hm hρ hK hA₀ hτ_pos]
    field_simp [hm.ne', hτ_pos.ne']
  rw [riemannInvariantBeta_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_betaIntegrand hm le_rfl hρ hK hA₀ hA₁ hA₂)]
  simp only [F, mul_sub]

/-- Specialization of `riemannInvariantBeta_arterial` to the ADAN86 arterial exponents `m = 1 / 2`,
`n = 0`, yielding the classical `4 * (c(A₂) - c(A₁))` characteristic invariant increment. -/
theorem riemannInvariantBeta_adan86 {ρ K A₀ A₁ A₂ : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    riemannInvariantBeta (1 / 2) 0 ρ K A₀ A₁ A₂ =
      4 * (waveSpeed (1 / 2) 0 ρ (extendState ![A₂, 0] ![K, A₀, 0]) -
        waveSpeed (1 / 2) 0 ρ (extendState ![A₁, 0] ![K, A₀, 0])) := by
  rw [riemannInvariantBeta_arterial (by norm_num) hρ hK hA₀ hA₁ hA₂]; ring

/-- All-rarefaction junction Riemann solver conditions across `Np` vessels meeting at a shared
vertex, combining physical admissibility, conservation of mass, Bernoulli `totalEnergy` continuity,
and outgoing/incoming characteristic Riemann invariants. -/
noncomputable def IsJunctionRiemannSolution {Np : ℕ} (m n ρ : ℝ) (atOutlet : Fin Np → Bool)
    (σ : Fin Np → Fin 3 → ℝ) (U1D UStar : Fin Np → Fin 2 → ℝ) : Prop :=
  (∀ k : Fin Np, IsPhysicalState (extendState (UStar k) (σ k))) ∧
    (∑ k : Fin Np, junctionSign (atOutlet k) * UStar k 1) = 0 ∧
    (∀ k j : Fin Np, totalEnergy m n ρ (extendState (UStar k) (σ k)) =
      totalEnergy m n ρ (extendState (UStar j) (σ j))) ∧
    (∀ k : Fin Np, UStar k 1 / UStar k 0 - U1D k 1 / U1D k 0 +
      junctionSign (atOutlet k) *
        riemannInvariantBeta m n ρ (σ k 0) (σ k 1) (U1D k 0) (UStar k 0) = 0)

@[simp, grind =] theorem isJunctionRiemannSolution_iff {Np : ℕ} (m n ρ : ℝ)
    (atOutlet : Fin Np → Bool) (σ : Fin Np → Fin 3 → ℝ) (U1D UStar : Fin Np → Fin 2 → ℝ) :
    IsJunctionRiemannSolution m n ρ atOutlet σ U1D UStar ↔
      (∀ k : Fin Np, IsPhysicalState (extendState (UStar k) (σ k))) ∧
        (∑ k : Fin Np, junctionSign (atOutlet k) * UStar k 1) = 0 ∧
        (∀ k j : Fin Np, totalEnergy m n ρ (extendState (UStar k) (σ k)) =
          totalEnergy m n ρ (extendState (UStar j) (σ j))) ∧
        (∀ k : Fin Np, UStar k 1 / UStar k 0 - U1D k 1 / U1D k 0 +
          junctionSign (atOutlet k) *
            riemannInvariantBeta m n ρ (σ k 0) (σ k 1) (U1D k 0) (UStar k 0) = 0) := Iff.rfl

/-- Godunov-type boundary numerical flux `F(W_*^k)` at the junction interface of vessel `k`. -/
noncomputable def junctionBoundaryFlux {Np : ℕ} (m n ρ : ℝ) (σ : Fin Np → Fin 3 → ℝ)
    (UStar : Fin Np → Fin 2 → ℝ) (k : Fin Np) : Fin 2 → ℝ :=
  bloodFlowFlux m n ρ (extendState (UStar k) (σ k))
theorem junctionBoundaryFlux_def {Np : ℕ} (m n ρ : ℝ) (σ : Fin Np → Fin 3 → ℝ)
    (UStar : Fin Np → Fin 2 → ℝ) (k : Fin Np) :
    junctionBoundaryFlux m n ρ σ UStar k = bloodFlowFlux m n ρ (extendState (UStar k) (σ k)) := rfl

@[simp, grind =] theorem junctionBoundaryFlux_zero {Np : ℕ} (m n ρ : ℝ) (σ : Fin Np → Fin 3 → ℝ)
    (UStar : Fin Np → Fin 2 → ℝ) (k : Fin Np) :
    junctionBoundaryFlux m n ρ σ UStar k 0 = UStar k 1 := by
  rw [junctionBoundaryFlux_def, bloodFlowFlux_zero, extendState_one]
@[simp, grind =] theorem junctionBoundaryFlux_one {Np : ℕ} (m n ρ : ℝ) (σ : Fin Np → Fin 3 → ℝ)
    (UStar : Fin Np → Fin 2 → ℝ) (k : Fin Np) :
    junctionBoundaryFlux m n ρ σ UStar k 1 = UStar k 1 ^ 2 / UStar k 0 +
      σ k 0 * σ k 1 / ρ * tubePotentialTildePhi m n (UStar k 0 / σ k 1) := by
  rw [junctionBoundaryFlux_def, bloodFlowFlux_one]; simp

/-- Conservation of mass for the Godunov junction numerical fluxes: the orientation-signed sum of
the mass-flux components across all vessels incident to the junction vanishes. -/
theorem sum_junctionBoundaryFlux_mass_eq_zero {Np : ℕ} {m n ρ : ℝ} {atOutlet : Fin Np → Bool}
    {σ : Fin Np → Fin 3 → ℝ} {U1D UStar : Fin Np → Fin 2 → ℝ}
    (hsol : IsJunctionRiemannSolution m n ρ atOutlet σ U1D UStar) :
    (∑ k : Fin Np, junctionSign (atOutlet k) * junctionBoundaryFlux m n ρ σ UStar k 0) = 0 := by
  simp only [junctionBoundaryFlux_zero]; exact hsol.2.1

/-- Exact junction well-balancing: any physical junction state `U1D` satisfying conservation of mass
and Bernoulli `totalEnergy` continuity is a fixed point (`UStar = U1D`) of
`IsJunctionRiemannSolution`. -/
theorem isJunctionRiemannSolution_self {Np : ℕ} {m n ρ : ℝ} {atOutlet : Fin Np → Bool}
    {σ : Fin Np → Fin 3 → ℝ} {U1D : Fin Np → Fin 2 → ℝ}
    (hphys : ∀ k : Fin Np, IsPhysicalState (extendState (U1D k) (σ k)))
    (hmass : (∑ k : Fin Np, junctionSign (atOutlet k) * U1D k 1) = 0)
    (hE : ∀ k j : Fin Np, totalEnergy m n ρ (extendState (U1D k) (σ k)) =
      totalEnergy m n ρ (extendState (U1D j) (σ j))) :
    IsJunctionRiemannSolution m n ρ atOutlet σ U1D U1D := by
  refine ⟨hphys, hmass, hE, fun k ↦ ?_⟩
  rw [riemannInvariantBeta_self, mul_zero, add_zero, sub_self]

/-- At a serial two-vessel interface (`atOutlet = ![true, false]`) in a common flow regime,
`IsJunctionRiemannSolution` implies the admissible nonconservative contact jump condition
`IsAdmissibleContactJump` between the upstream outlet and downstream inlet states. -/
theorem isAdmissibleContactJump_of_junction_two {m n ρ : ℝ} {σ : Fin 2 → Fin 3 → ℝ}
    {U1D UStar : Fin 2 → Fin 2 → ℝ}
    (hsol : IsJunctionRiemannSolution m n ρ ![true, false] σ U1D UStar)
    (hreg : IsSameRegime m n ρ (extendState (UStar 0) (σ 0)) (extendState (UStar 1) (σ 1))) :
    IsAdmissibleContactJump m n ρ (extendState (UStar 0) (σ 0)) (extendState (UStar 1) (σ 1)) := by
  rw [isAdmissibleContactJump_iff]
  have hmass := hsol.2.1; rw [Fin.sum_univ_two] at hmass
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, junctionSign_true,
    junctionSign_false, one_mul, neg_one_mul] at hmass
  refine ⟨?_, hsol.2.2.1 0 1, hreg⟩
  rw [extendState_one, extendState_one]; linarith

/-- Literal transcription of the printed junction total-pressure equation across vessels `k ≠ 0` at
a junction with `Np` vessels (`[NeZero Np]`), omitting velocity squares and adding rather than
subtracting the second kinetic term. -/
noncomputable def IsLiteralJunctionTotalPressure {Np : ℕ} [NeZero Np] (m n ρ : ℝ)
    (σ : Fin Np → Fin 3 → ℝ) (UStar : Fin Np → Fin 2 → ℝ) : Prop :=
  ∀ k : Fin Np, k ≠ 0 →
    internalPressure m n (UStar 0 0) (σ 0 0) (σ 0 1) (σ 0 2) +
      (1 / 2 : ℝ) * ρ * (UStar 0 1 / UStar 0 0) -
      internalPressure m n (UStar k 0) (σ k 0) (σ k 1) (σ k 2) +
      (1 / 2 : ℝ) * ρ * (UStar k 1 / UStar k 0) = 0

@[simp, grind =] theorem isLiteralJunctionTotalPressure_iff {Np : ℕ} [NeZero Np] (m n ρ : ℝ)
    (σ : Fin Np → Fin 3 → ℝ) (UStar : Fin Np → Fin 2 → ℝ) :
    IsLiteralJunctionTotalPressure m n ρ σ UStar ↔
      ∀ k : Fin Np, k ≠ 0 →
        internalPressure m n (UStar 0 0) (σ 0 0) (σ 0 1) (σ 0 2) +
          (1 / 2 : ℝ) * ρ * (UStar 0 1 / UStar 0 0) -
          internalPressure m n (UStar k 0) (σ k 0) (σ k 1) (σ k 2) +
          (1 / 2 : ℝ) * ρ * (UStar k 1 / UStar k 0) = 0 := Iff.rfl

/-- On any serial two-vessel junction (`Np = 2`) with identical positive parameters and uniform
nonzero flow `q ≠ 0`, `UStar = U1D = fun _ ↦ ![A, q]` satisfies `IsJunctionRiemannSolution`,
whereas the printed `IsLiteralJunctionTotalPressure` left-hand side at `k = 1` equals
`ρ * (q / A) ≠ 0`. -/
theorem not_isLiteralJunctionTotalPressure_of_uniform_flow {m n ρ K A₀ pₑ A q : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) (hq : q ≠ 0) :
    let atOutlet : Fin 2 → Bool := ![true, false]
    let σ : Fin 2 → Fin 3 → ℝ := fun _ ↦ ![K, A₀, pₑ]
    let U : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![A, q]
    IsJunctionRiemannSolution m n ρ atOutlet σ U U ∧
      internalPressure m n (U 0 0) (σ 0 0) (σ 0 1) (σ 0 2) +
        (1 / 2 : ℝ) * ρ * (U 0 1 / U 0 0) -
        internalPressure m n (U 1 0) (σ 1 0) (σ 1 1) (σ 1 2) +
        (1 / 2 : ℝ) * ρ * (U 1 1 / U 1 0) = ρ * (q / A) ∧
      ¬ IsLiteralJunctionTotalPressure m n ρ σ U := by
  intro atOutlet σ U
  have hsol : IsJunctionRiemannSolution m n ρ atOutlet σ U U := by
    refine isJunctionRiemannSolution_self
      (fun _ ↦ (isPhysicalState_extendState _ _).mpr ⟨hA, hK, hA₀⟩) ?_ (fun _ _ ↦ rfl)
    rw [Fin.sum_univ_two]; simp [atOutlet, U]
  have hres : internalPressure m n (U 0 0) (σ 0 0) (σ 0 1) (σ 0 2) +
      (1 / 2 : ℝ) * ρ * (U 0 1 / U 0 0) -
      internalPressure m n (U 1 0) (σ 1 0) (σ 1 1) (σ 1 2) +
      (1 / 2 : ℝ) * ρ * (U 1 1 / U 1 0) = ρ * (q / A) := by
    simp only [U, σ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine ⟨hsol, hres, fun hlit ↦ ?_⟩
  have hk1 := hlit 1 (by decide); rw [hres] at hk1
  exact mul_ne_zero hρ.ne' (div_ne_zero hq hA.ne') hk1

/-- Concrete two-vessel arterial counterexample (`Np = 2`, `m = 1 / 2`, `n = 0`, `ρ = 1050`,
`K = 8400`, `A₀ = 1`, `pₑ = 0`, `A = 1`, `q = 1`) with physical subcritical states satisfying
`IsJunctionRiemannSolution` (`UStar = U1D`) while refuting `IsLiteralJunctionTotalPressure`. -/
theorem literal_junctionTotalPressure_arterial_counterexample :
    let atOutlet : Fin 2 → Bool := ![true, false]
    let σ : Fin 2 → Fin 3 → ℝ := fun _ ↦ ![8400, 1, 0]
    let U1D : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1, 1]
    (∀ k : Fin 2, IsPhysicalState (extendState (U1D k) (σ k))) ∧
      (∀ k : Fin 2, IsSubcritical (1 / 2) 0 1050 (extendState (U1D k) (σ k))) ∧
      IsJunctionRiemannSolution (1 / 2) 0 1050 atOutlet σ U1D U1D ∧
      ¬ IsLiteralJunctionTotalPressure (1 / 2) 0 1050 σ U1D := by
  intro atOutlet σ U1D
  have hgen := not_isLiteralJunctionTotalPressure_of_uniform_flow
    (m := 1 / 2) (n := 0) (ρ := 1050) (K := 8400) (A₀ := 1) (pₑ := 0) (A := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hgen.1.1, fun k ↦ ?_, hgen.1, hgen.2.2⟩
  rw [isSubcritical_iff, waveSpeed_def]
  simp only [U1D, σ, extendState_zero, extendState_one, extendState_two, extendState_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, tubeLawDeriv_def]
  norm_num
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-! ### 2. Prescribing Boundary Conditions -/

/-- Boundary state `U_{*,b} = ![A_b, q_*]` determined by prescribing cross-sectional area `A_b` and
solving the characteristic Riemann invariant relation for flow rate `q_*`. -/
noncomputable def prescribeBoundaryArea (m n ρ : ℝ) (atOutlet : Bool) (σ : Fin 3 → ℝ)
    (U1D : Fin 2 → ℝ) (Ab : ℝ) : Fin 2 → ℝ :=
  ![Ab, Ab * (U1D 1 / U1D 0 -
    junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) Ab)]
theorem prescribeBoundaryArea_def (m n ρ : ℝ) (atOutlet : Bool) (σ : Fin 3 → ℝ)
    (U1D : Fin 2 → ℝ) (Ab : ℝ) :
    prescribeBoundaryArea m n ρ atOutlet σ U1D Ab =
      ![Ab, Ab * (U1D 1 / U1D 0 -
        junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) Ab)] := rfl

@[simp, grind =] theorem prescribeBoundaryArea_zero (m n ρ : ℝ) (atOutlet : Bool) (σ : Fin 3 → ℝ)
    (U1D : Fin 2 → ℝ) (Ab : ℝ) : prescribeBoundaryArea m n ρ atOutlet σ U1D Ab 0 = Ab := rfl
@[simp, grind =] theorem prescribeBoundaryArea_one (m n ρ : ℝ) (atOutlet : Bool) (σ : Fin 3 → ℝ)
    (U1D : Fin 2 → ℝ) (Ab : ℝ) : prescribeBoundaryArea m n ρ atOutlet σ U1D Ab 1 =
      Ab * (U1D 1 / U1D 0 -
        junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) Ab) := rfl

/-- Consistency of `prescribeBoundaryArea`: prescribing the interior area `Ab = U1D 0 > 0`
recovers the interior state `U1D`. -/
theorem prescribeBoundaryArea_self {m n ρ : ℝ} {atOutlet : Bool} {σ : Fin 3 → ℝ}
    {U1D : Fin 2 → ℝ} (hA : 0 < U1D 0) :
    prescribeBoundaryArea m n ρ atOutlet σ U1D (U1D 0) = U1D := by
  ext i; fin_cases i
  · rfl
  · simp only [Fin.mk_one, prescribeBoundaryArea_one, riemannInvariantBeta_self, mul_zero, sub_zero]
    exact mul_div_cancel₀ (U1D 1) hA.ne'

/-- Explicit algebraic characterization of the boundary state with prescribed positive area `Ab`. -/
theorem boundaryState_eq_prescribeBoundaryArea_iff {m n ρ : ℝ} {atOutlet : Bool}
    {σ : Fin 3 → ℝ} {U1D UStar : Fin 2 → ℝ} {Ab : ℝ} (hAb : 0 < Ab) :
    (UStar 0 = Ab ∧ UStar 1 / UStar 0 - U1D 1 / U1D 0 +
      junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (UStar 0) = 0) ↔
    UStar = prescribeBoundaryArea m n ρ atOutlet σ U1D Ab := by
  constructor
  · rintro ⟨h0, h1⟩; rw [h0] at h1; ext i; fin_cases i
    · exact h0
    · simp only [Fin.mk_one, prescribeBoundaryArea_one]
      have hdiv : UStar 1 / Ab = U1D 1 / U1D 0 -
          junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) Ab := by linarith
      rw [← mul_div_cancel₀ (UStar 1) hAb.ne', hdiv]
  · rintro rfl; refine ⟨rfl, ?_⟩
    simp only [prescribeBoundaryArea_zero, prescribeBoundaryArea_one]
    rw [mul_div_cancel_left₀ _ hAb.ne']; ring

/-- Existence and uniqueness of the boundary state `UStar` solving the characteristic Riemann
invariant equation for any prescribed positive boundary area `Ab > 0`. -/
theorem existsUnique_boundaryState_of_area {m n ρ : ℝ} {atOutlet : Bool}
    {σ : Fin 3 → ℝ} {U1D : Fin 2 → ℝ} {Ab : ℝ} (hAb : 0 < Ab) :
    ∃! UStar : Fin 2 → ℝ, UStar 0 = Ab ∧ UStar 1 / UStar 0 - U1D 1 / U1D 0 +
      junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (UStar 0) = 0 :=
  ⟨prescribeBoundaryArea m n ρ atOutlet σ U1D Ab,
    (boundaryState_eq_prescribeBoundaryArea_iff hAb).mpr rfl, fun _ hU ↦
      (boundaryState_eq_prescribeBoundaryArea_iff hAb).mp hU⟩

/-- Strict monotonicity of `A ↦ internalPressure m n A K A₀ pₑ` on `Set.Ioi 0` for `m > 0`,
`n ≤ 0`, `K > 0`, and `A₀ > 0`. -/
theorem strictMonoOn_internalPressure {m n K A₀ pₑ : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hK : 0 < K) (hA₀ : 0 < A₀) :
    StrictMonoOn (fun A ↦ internalPressure m n A K A₀ pₑ) (Set.Ioi 0) := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun A ↦ internalPressure m n A K A₀ pₑ)
      (K * (tubeLawDeriv m n (x / A₀) * (1 / A₀))) x := fun x hx ↦ by
    have ha : HasDerivAt (fun A : ℝ ↦ A / A₀) (1 / A₀) x := by
      simpa using (hasDerivAt_id x).div_const A₀
    have hφ : HasDerivAt (fun A : ℝ ↦ tubeLaw m n (A / A₀))
        (tubeLawDeriv m n (x / A₀) * (1 / A₀)) x := by
      simpa [Function.comp_def] using (hasDerivAt_tubeLaw (div_pos hx hA₀)).comp x ha
    rw [show (fun A ↦ internalPressure m n A K A₀ pₑ) = fun A ↦ K * tubeLaw m n (A / A₀) + pₑ from
      funext fun A ↦ internalPressure_def m n A K A₀ pₑ]
    exact (hφ.const_mul K).add_const pₑ
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]; intro x hx; rw [(hd x hx).deriv]
  exact mul_pos hK (mul_pos (tubeLawDeriv_pos hm hn (div_pos hx hA₀)) (one_div_pos.mpr hA₀))

/-- Uniqueness of the physical boundary state `UStar` when internal pressure `pb` is prescribed at
a vessel boundary (`m > 0`, `n ≤ 0`, `K > 0`, `A₀ > 0`). -/
theorem unique_boundaryState_of_pressure {m n ρ pb : ℝ} {atOutlet : Bool} {σ : Fin 3 → ℝ}
    {U1D U₁ U₂ : Fin 2 → ℝ} (hm : 0 < m) (hn : n ≤ 0) (hK : 0 < σ 0) (hA₀ : 0 < σ 1)
    (hU₁ : 0 < U₁ 0) (hU₂ : 0 < U₂ 0)
    (hp₁ : internalPressure m n (U₁ 0) (σ 0) (σ 1) (σ 2) = pb)
    (hp₂ : internalPressure m n (U₂ 0) (σ 0) (σ 1) (σ 2) = pb)
    (hr₁ : U₁ 1 / U₁ 0 - U1D 1 / U1D 0 +
      junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (U₁ 0) = 0)
    (hr₂ : U₂ 1 / U₂ 0 - U1D 1 / U1D 0 +
      junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (U₂ 0) = 0) :
    U₁ = U₂ := by
  have hA_eq := (strictMonoOn_internalPressure hm hn hK hA₀).injOn hU₁ hU₂ (hp₁.trans hp₂.symm)
  exact ((boundaryState_eq_prescribeBoundaryArea_iff hU₁).mp ⟨rfl, hr₁⟩).trans
    ((boundaryState_eq_prescribeBoundaryArea_iff hU₁).mp ⟨hA_eq.symm, hr₂⟩).symm

/-- Uniqueness of the physical boundary state `UStar` when velocity `uStar` is prescribed at a
vessel boundary, proved via strict monotonicity of `riemannInvariantBeta`. -/
theorem unique_boundaryState_of_velocity {m n ρ uStar : ℝ} {atOutlet : Bool}
    {σ : Fin 3 → ℝ} {U1D U₁ U₂ : Fin 2 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < σ 0) (hA₀ : 0 < σ 1)
    (hA1D : 0 < U1D 0) (hU₁ : 0 < U₁ 0) (hU₂ : 0 < U₂ 0)
    (hu₁ : U₁ 1 / U₁ 0 = uStar) (hu₂ : U₂ 1 / U₂ 0 = uStar)
    (hr₁ : U₁ 1 / U₁ 0 - U1D 1 / U1D 0 +
      junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (U₁ 0) = 0)
    (hr₂ : U₂ 1 / U₂ 0 - U1D 1 / U1D 0 +
      junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (U₂ 0) = 0) :
    U₁ = U₂ := by
  rw [hu₁] at hr₁; rw [hu₂] at hr₂
  have hmul : junctionSign atOutlet * (riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (U₁ 0) -
      riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (U₂ 0)) = 0 := by linarith
  have hbeta := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (junctionSign_ne_zero atOutlet))
  have hA_eq := (strictMonoOn_riemannInvariantBeta hm hn hρ hK hA₀ hA1D).injOn hU₁ hU₂ hbeta
  ext i; fin_cases i
  · exact hA_eq
  · simp only [Fin.mk_one]
    calc U₁ 1 = U₁ 0 * (U₁ 1 / U₁ 0) := (mul_div_cancel₀ (U₁ 1) hU₁.ne').symm
      _ = U₁ 0 * uStar := by rw [hu₁]
      _ = U₂ 0 * (U₂ 1 / U₂ 0) := by rw [hA_eq, hu₂]
      _ = U₂ 1 := mul_div_cancel₀ (U₂ 1) hU₂.ne'

private lemma area_sq_mul_waveSpeed_sq {m n ρ K A₀ A : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    A ^ 2 * waveSpeed m n ρ (extendState ![A, 0] ![K, A₀, 0]) ^ 2 =
      K * A₀ ^ 2 / ρ * (m * (A / A₀) ^ (m + 2) - n * (A / A₀) ^ (n + 2)) := by
  have hphys : IsPhysicalState (extendState ![A, 0] ![K, A₀, 0]) :=
    (isPhysicalState_extendState _ _).mpr ⟨hA, hK, hA₀⟩
  have ha : 0 < A / A₀ := div_pos hA hA₀
  have hpow : ∀ p : ℝ, (A / A₀) ^ 2 * ((A / A₀) * (A / A₀) ^ (p - 1)) = (A / A₀) ^ (p + 2) :=
    fun p ↦ by
      calc (A / A₀) ^ 2 * ((A / A₀) * (A / A₀) ^ (p - 1))
          = (A / A₀) ^ (2 : ℝ) * ((A / A₀) ^ (1 : ℝ) * (A / A₀) ^ (p - 1)) := by
              rw [Real.rpow_two, Real.rpow_one]
        _ = (A / A₀) ^ (2 + (1 + (p - 1))) := by rw [← Real.rpow_add ha, ← Real.rpow_add ha]
        _ = (A / A₀) ^ (p + 2) := by ring_nf
  rw [waveSpeed_sq hm hn hρ hphys, tubeLawDeriv_def]
  simp only [extendState_zero, extendState_two, extendState_three, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  calc A ^ 2 * (K / ρ * (A / A₀) * (m * (A / A₀) ^ (m - 1) - n * (A / A₀) ^ (n - 1)))
      = K * A₀ ^ 2 / ρ * (m * ((A / A₀) ^ 2 * ((A / A₀) * (A / A₀) ^ (m - 1))) -
          n * ((A / A₀) ^ 2 * ((A / A₀) * (A / A₀) ^ (n - 1)))) := by
          field_simp [hA₀.ne', hρ.ne']
    _ = K * A₀ ^ 2 / ρ * (m * (A / A₀) ^ (m + 2) - n * (A / A₀) ^ (n + 2)) := by
        rw [hpow m, hpow n]

private lemma strictMonoOn_criticalFluxSq {m n ρ K A₀ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) :
    StrictMonoOn (fun A ↦ K * A₀ ^ 2 / ρ * (m * (A / A₀) ^ (m + 2) - n * (A / A₀) ^ (n + 2)))
      (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hax : 0 < x / A₀ := div_pos hx hA₀
  have haxy : x / A₀ < y / A₀ := div_lt_div_of_pos_right hxy hA₀
  have h1 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hax.le haxy (by linarith : 0 < m + 2)) hm
  have h2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hax.le haxy.le (by linarith : 0 ≤ n + 2)) (by linarith : 0 ≤ -n)
  exact mul_lt_mul_of_pos_left (by linarith) (div_pos (mul_pos hK (sq_pos_of_pos hA₀)) hρ)

private lemma abs_vel_lt_waveSpeed_of_le {m n ρ qb K A₀ A₁ A₂ : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀)
    (hA₁ : 0 < A₁) (hle : A₁ ≤ A₂)
    (hsub : |qb / A₁| < waveSpeed m n ρ (extendState ![A₁, 0] ![K, A₀, 0])) :
    |qb / A₂| < waveSpeed m n ρ (extendState ![A₂, 0] ![K, A₀, 0]) := by
  have hA₂ : 0 < A₂ := lt_of_lt_of_le hA₁ hle
  have hphys₁ : IsPhysicalState (extendState ![A₁, 0] ![K, A₀, 0]) :=
    (isPhysicalState_extendState _ _).mpr ⟨hA₁, hK, hA₀⟩
  have hphys₂ : IsPhysicalState (extendState ![A₂, 0] ![K, A₀, 0]) :=
    (isPhysicalState_extendState _ _).mpr ⟨hA₂, hK, hA₀⟩
  have hc₁ : 0 < waveSpeed m n ρ (extendState ![A₁, 0] ![K, A₀, 0]) :=
    waveSpeed_pos hm hn_hi hρ hphys₁
  have hc₂ : 0 < waveSpeed m n ρ (extendState ![A₂, 0] ![K, A₀, 0]) :=
    waveSpeed_pos hm hn_hi hρ hphys₂
  have hsq₁ : qb ^ 2 < A₁ ^ 2 * waveSpeed m n ρ (extendState ![A₁, 0] ![K, A₀, 0]) ^ 2 := by
    have hq_sq : (qb / A₁) ^ 2 < waveSpeed m n ρ (extendState ![A₁, 0] ![K, A₀, 0]) ^ 2 := by
      rwa [sq_lt_sq, abs_of_pos hc₁]
    have hmul := mul_lt_mul_of_pos_left hq_sq (sq_pos_of_pos hA₁)
    rwa [show A₁ ^ 2 * (qb / A₁) ^ 2 = qb ^ 2 from by field_simp [hA₁.ne']] at hmul
  have hmono := (strictMonoOn_criticalFluxSq hm hn_lo hn_hi hρ hK hA₀).monotoneOn hA₁ hA₂ hle
  rw [← area_sq_mul_waveSpeed_sq hm hn_hi hρ hK hA₀ hA₁,
    ← area_sq_mul_waveSpeed_sq hm hn_hi hρ hK hA₀ hA₂] at hmono
  have hsq₂ : (qb / A₂) ^ 2 < waveSpeed m n ρ (extendState ![A₂, 0] ![K, A₀, 0]) ^ 2 := by
    have hdiv := div_lt_div_of_pos_right (lt_of_lt_of_le hsq₁ hmono) (sq_pos_of_pos hA₂)
    rwa [mul_div_cancel_left₀ _ (sq_pos_of_pos hA₂).ne', ← div_pow] at hdiv
  rwa [sq_lt_sq, abs_of_pos hc₂] at hsq₂

/-- Uniqueness of the subcritical physical boundary state `UStar` when flow rate `qb` is
prescribed at a vessel boundary (`m > 0`, `-2 < n ≤ 0`, `ρ > 0`, `K > 0`, `A₀ > 0`, `A1D > 0`). -/
theorem unique_boundaryState_of_flowRate {m n ρ qb : ℝ} {atOutlet : Bool}
    {σ : Fin 3 → ℝ} {U1D U₁ U₂ : Fin 2 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hK : 0 < σ 0) (hA₀ : 0 < σ 1) (hA1D : 0 < U1D 0) (hU₁ : 0 < U₁ 0) (hU₂ : 0 < U₂ 0)
    (hq₁ : U₁ 1 = qb) (hq₂ : U₂ 1 = qb)
    (hsub₁ : IsSubcritical m n ρ (extendState U₁ σ))
    (hsub₂ : IsSubcritical m n ρ (extendState U₂ σ))
    (hr₁ : U₁ 1 / U₁ 0 - U1D 1 / U1D 0 +
      junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (U₁ 0) = 0)
    (hr₂ : U₂ 1 / U₂ 0 - U1D 1 / U1D 0 +
      junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (U₂ 0) = 0) :
    U₁ = U₂ := by
  let Amin : ℝ := min (U₁ 0) (U₂ 0)
  have hAmin_pos : 0 < Amin := lt_min hU₁ hU₂
  have hsub_min :
      |qb / Amin| < waveSpeed m n ρ (extendState ![Amin, 0] ![σ 0, σ 1, 0]) := by
    have hc_eq : ∀ U : Fin 2 → ℝ,
        waveSpeed m n ρ (extendState U σ) =
          waveSpeed m n ρ (extendState ![U 0, 0] ![σ 0, σ 1, 0]) := fun U ↦ by
      simp [waveSpeed_def]
    rcases le_total (U₁ 0) (U₂ 0) with hle | hle
    · rw [show Amin = U₁ 0 from min_eq_left hle, ← hq₁, ← hc_eq U₁]
      exact (isSubcritical_iff _ _ _ _).mp hsub₁
    · rw [show Amin = U₂ 0 from min_eq_right hle, ← hq₂, ← hc_eq U₂]
      exact (isSubcritical_iff _ _ _ _).mp hsub₂
  let f : ℝ → ℝ := fun A ↦
    riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) A + junctionSign atOutlet * (qb / A)
  have hf_deriv : ∀ A : ℝ, 0 < A →
      HasDerivAt f
        ((waveSpeed m n ρ (extendState ![A, 0] ![σ 0, σ 1, 0]) -
          junctionSign atOutlet * (qb / A)) / A) A := fun A hA ↦ by
    have hbeta := hasDerivAt_riemannInvariantBeta hm hn_hi hρ hK hA₀ hA1D hA
    have hqdiv : HasDerivAt (fun x : ℝ ↦ junctionSign atOutlet * (qb / x))
        (-(junctionSign atOutlet * (qb / A)) / A) A := by
      have hd := ((hasDerivAt_inv hA.ne').const_mul qb).const_mul (junctionSign atOutlet)
      refine (hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)).congr_deriv ?_
      · funext x; simp [div_eq_mul_inv]
      · field_simp [hA.ne']
    exact (hbeta.fun_add hqdiv).congr_deriv (by ring)
  have hf_mono : StrictMonoOn f (Set.Ici Amin) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici Amin)
      (fun x hx ↦ (hf_deriv x (lt_of_lt_of_le hAmin_pos hx)).continuousAt.continuousWithinAt)
      ?_
    rw [interior_Ici]
    intro x (hx : Amin < x)
    have hx_pos : 0 < x := lt_trans hAmin_pos hx
    rw [(hf_deriv x hx_pos).deriv]
    have hsub_x := abs_vel_lt_waveSpeed_of_le hm hn_lo hn_hi hρ hK hA₀ hAmin_pos hx.le hsub_min
    have hle_abs : junctionSign atOutlet * (qb / x) ≤ |qb / x| := by
      calc junctionSign atOutlet * (qb / x)
          ≤ |junctionSign atOutlet * (qb / x)| := le_abs_self _
        _ = |junctionSign atOutlet| * |qb / x| := abs_mul _ _
        _ = |qb / x| := by rw [abs_junctionSign, one_mul]
    exact div_pos (sub_pos.mpr (lt_of_le_of_lt hle_abs hsub_x)) hx_pos
  have hf_eq : ∀ {U : Fin 2 → ℝ}, U 1 = qb →
      U 1 / U 0 - U1D 1 / U1D 0 +
        junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (U 0) = 0 →
      f (U 0) = junctionSign atOutlet * (U1D 1 / U1D 0) := fun {U} hq hr ↦ by
    rw [hq] at hr
    have hmul := congrArg (junctionSign atOutlet * ·) hr
    simp only [mul_add, mul_sub, mul_zero, ← mul_assoc, junctionSign_mul_self, one_mul] at hmul
    dsimp only [f]
    linarith
  have hA_eq : U₁ 0 = U₂ 0 :=
    hf_mono.injOn (min_le_left _ _) (min_le_right _ _)
      ((hf_eq hq₁ hr₁).trans (hf_eq hq₂ hr₂).symm)
  ext i; fin_cases i
  · exact hA_eq
  · exact hq₁.trans hq₂.symm

private lemma continuousOn_internalPressure_Ioi {m n K A₀ pₑ : ℝ} (hA₀ : 0 < A₀) :
    ContinuousOn (fun A ↦ internalPressure m n A K A₀ pₑ) (Set.Ioi 0) := fun x hx ↦ by
  have ha : HasDerivAt (fun A : ℝ ↦ A / A₀) (1 / A₀) x := by
    simpa using (hasDerivAt_id x).div_const A₀
  have hφ : HasDerivAt (fun A : ℝ ↦ tubeLaw m n (A / A₀))
      (tubeLawDeriv m n (x / A₀) * (1 / A₀)) x := by
    simpa [Function.comp_def] using (hasDerivAt_tubeLaw (div_pos hx hA₀)).comp x ha
  rw [show (fun A ↦ internalPressure m n A K A₀ pₑ) = fun A ↦ K * tubeLaw m n (A / A₀) + pₑ from
    funext fun A ↦ internalPressure_def m n A K A₀ pₑ]
  exact ((hφ.const_mul K).add_const pₑ).continuousAt.continuousWithinAt

private lemma tendsto_div_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) (A₀ : ℝ) :
    Filter.Tendsto (fun A : ℝ ↦ (A / A₀) ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : ContinuousAt (fun A : ℝ ↦ (A / A₀) ^ p) 0 :=
    ((continuousAt_id (x := (0 : ℝ))).div_const A₀).rpow_const (Or.inr hp.le)
  have h0 : ((0 : ℝ) / A₀) ^ p = 0 := by rw [zero_div, Real.zero_rpow hp.ne']
  simpa only [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_internalPressure_atTop {m n K A₀ pₑ : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hK : 0 < K) (hA₀ : 0 < A₀) :
    Filter.Tendsto (fun A ↦ internalPressure m n A K A₀ pₑ) Filter.atTop Filter.atTop := by
  have hm_top : Filter.Tendsto (fun A : ℝ ↦ K * (A / A₀) ^ m + (pₑ - K))
      Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop hK ((tendsto_rpow_atTop hm).comp
      (Filter.tendsto_id.atTop_div_const hA₀))).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hm_top
  filter_upwards [Filter.eventually_ge_atTop A₀] with A hA
  have hn_le := Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hA₀).mpr hA) hn
  rw [internalPressure_def, tubeLaw_def]
  nlinarith

private lemma exists_area_internalPressure_eq {m n K A₀ pₑ pb : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hK : 0 < K) (hA₀ : 0 < A₀) (hpb : n = 0 → -K + pₑ < pb) :
    ∃ Ab ∈ Set.Ioi (0 : ℝ), internalPressure m n Ab K A₀ pₑ = pb := by
  have hlo : ∀ᶠ A in nhdsWithin 0 (Set.Ioi 0), internalPressure m n A K A₀ pₑ ≤ pb := by
    rcases eq_or_lt_of_le hn with rfl | hn_lt
    · have hlim : Filter.Tendsto (fun A ↦ internalPressure m 0 A K A₀ pₑ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-K + pₑ)) := by
        have hfun : (fun A ↦ internalPressure m 0 A K A₀ pₑ) =
            fun A ↦ K * (A / A₀) ^ m + (-K + pₑ) := by
          funext A; rw [internalPressure_def, tubeLaw_def, Real.rpow_zero]; ring
        rw [hfun]
        simpa using ((tendsto_div_rpow_nhdsGT_zero hm A₀).const_mul K).add tendsto_const_nhds
      exact (hlim.eventually (Iio_mem_nhds (hpb rfl))).mono fun _ hx ↦ hx.le
    · have hdiv : Filter.Tendsto (fun A : ℝ ↦ A / A₀) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using ((continuousAt_id (x := (0 : ℝ))).tendsto.div_const A₀).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with A hA using div_pos hA hA₀
      have hn_bot : Filter.Tendsto (fun A : ℝ ↦ -(K * (A / A₀) ^ n))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop hK ((tendsto_rpow_neg_nhdsGT_zero hn_lt).comp hdiv))
      have hm_lim : Filter.Tendsto (fun A : ℝ ↦ K * (A / A₀) ^ m + pₑ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds pₑ) := by
        simpa using ((tendsto_div_rpow_nhdsGT_zero hm A₀).const_mul K).add tendsto_const_nhds
      have hlim : Filter.Tendsto (fun A ↦ internalPressure m n A K A₀ pₑ)
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
        refine Filter.Tendsto.congr' ?_ (hm_lim.add_atBot hn_bot)
        filter_upwards [self_mem_nhdsWithin] with A _
        rw [internalPressure_def, tubeLaw_def]; ring
      exact Filter.tendsto_atBot.mp hlim pb
  obtain ⟨x₁, hfx₁, hx₁⟩ := (hlo.and self_mem_nhdsWithin).exists
  obtain ⟨x₂, hfx₂, hx₁₂⟩ :=
    ((Filter.tendsto_atTop.mp (tendsto_internalPressure_atTop (pₑ := pₑ) hm hn hK hA₀) pb).and
      (Filter.eventually_ge_atTop x₁)).exists
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioi 0 := fun _ hz ↦ lt_of_lt_of_le hx₁ hz.1
  obtain ⟨Ab, hAb, hAb_eq⟩ :=
    intermediate_value_Icc hx₁₂ ((continuousOn_internalPressure_Ioi hA₀).mono hsub) ⟨hfx₁, hfx₂⟩
  exact ⟨Ab, hsub hAb, hAb_eq⟩

/-- Existence and uniqueness of the physical boundary state `UStar` when internal pressure `pb` is
prescribed at a vessel boundary (`m > 0`, `n ≤ 0`, `K > 0`, `A₀ > 0`, and `-K + pₑ < pb` when
`n = 0`). -/
theorem existsUnique_boundaryState_of_pressure {m n ρ pb : ℝ} {atOutlet : Bool} {σ : Fin 3 → ℝ}
    {U1D : Fin 2 → ℝ} (hm : 0 < m) (hn : n ≤ 0) (hK : 0 < σ 0) (hA₀ : 0 < σ 1)
    (hpb : n = 0 → -σ 0 + σ 2 < pb) :
    ∃! UStar : Fin 2 → ℝ, 0 < UStar 0 ∧
      internalPressure m n (UStar 0) (σ 0) (σ 1) (σ 2) = pb ∧
      UStar 1 / UStar 0 - U1D 1 / U1D 0 +
        junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (UStar 0) = 0 := by
  obtain ⟨Ab, hAb, hAb_eq⟩ := exists_area_internalPressure_eq hm hn hK hA₀ hpb
  have hriem :=
    ((boundaryState_eq_prescribeBoundaryArea_iff (m := m) (n := n) (ρ := ρ)
      (atOutlet := atOutlet) (σ := σ) (U1D := U1D) hAb).mpr rfl).2
  refine ⟨prescribeBoundaryArea m n ρ atOutlet σ U1D Ab, ?_, ?_⟩
  · simpa only [prescribeBoundaryArea_zero] using ⟨hAb, hAb_eq, hriem⟩
  · rintro U' ⟨hU'0, hU'p, hU'r⟩
    exact unique_boundaryState_of_pressure hm hn hK hA₀ hU'0 hAb hU'p hAb_eq hU'r hriem

/-! ### 3. Three-Element RCR Windkessel Lumped-Parameter Coupling -/

/-- Right-hand side `(1 / C) * (qIn - (P - Pven) / Rdist)` of the three-element RCR Windkessel
capacitor pressure ODE. -/
noncomputable def windkesselRHS (C Rdist Pven qIn P : ℝ) : ℝ :=
  (1 / C) * (qIn - (P - Pven) / Rdist)
theorem windkesselRHS_def (C Rdist Pven qIn P : ℝ) :
    windkesselRHS C Rdist Pven qIn P = (1 / C) * (qIn - (P - Pven) / Rdist) := rfl

/-- For `C > 0` and `Rdist > 0`, the Windkessel capacitor ODE is at equilibrium
(`windkesselRHS = 0`) if and only if `P = Pven + qIn * Rdist`. -/
theorem windkesselRHS_eq_zero_iff {C Rdist Pven qIn P : ℝ} (hC : 0 < C) (hR : 0 < Rdist) :
    windkesselRHS C Rdist Pven qIn P = 0 ↔ P = Pven + qIn * Rdist := by
  have h1C : (1 : ℝ) / C ≠ 0 := one_div_ne_zero hC.ne'
  rw [windkesselRHS_def, mul_eq_zero]
  simp only [h1C, false_or, sub_eq_zero, eq_div_iff hR.ne']
  constructor <;> intro h <;> linarith

/-- Coupling conditions between a terminal 1D vessel boundary and a three-element RCR Windkessel
model with proximal resistance `Rprox` and capacitor pressure `P`. -/
noncomputable def IsTerminalWindkesselCoupled (m n ρ : ℝ) (atOutlet : Bool) (σ : Fin 3 → ℝ)
    (Rprox P : ℝ) (U1D UStar : Fin 2 → ℝ) (qIn : ℝ) : Prop :=
  0 < UStar 0 ∧ qIn = UStar 1 ∧
    internalPressure m n (UStar 0) (σ 0) (σ 1) (σ 2) = P + UStar 1 * Rprox ∧
    UStar 1 / UStar 0 - U1D 1 / U1D 0 +
      junctionSign atOutlet * riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (UStar 0) = 0

@[simp, grind =] theorem isTerminalWindkesselCoupled_iff (m n ρ : ℝ) (atOutlet : Bool)
    (σ : Fin 3 → ℝ) (Rprox P : ℝ) (U1D UStar : Fin 2 → ℝ) (qIn : ℝ) :
    IsTerminalWindkesselCoupled m n ρ atOutlet σ Rprox P U1D UStar qIn ↔
      0 < UStar 0 ∧ qIn = UStar 1 ∧
        internalPressure m n (UStar 0) (σ 0) (σ 1) (σ 2) = P + UStar 1 * Rprox ∧
        UStar 1 / UStar 0 - U1D 1 / U1D 0 +
          junctionSign atOutlet *
            riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (UStar 0) = 0 := Iff.rfl

/-- Exact transient capacitor pressure solution of the Windkessel ODE under constant inflow `qIn`
with initial pressure `P₀` at `t = 0`. -/
noncomputable def windkesselExactSol (C Rdist Pven qIn P₀ t : ℝ) : ℝ :=
  Pven + qIn * Rdist + (P₀ - (Pven + qIn * Rdist)) * Real.exp (-t / (C * Rdist))
theorem windkesselExactSol_def (C Rdist Pven qIn P₀ t : ℝ) :
    windkesselExactSol C Rdist Pven qIn P₀ t =
      Pven + qIn * Rdist + (P₀ - (Pven + qIn * Rdist)) * Real.exp (-t / (C * Rdist)) := rfl

@[simp, grind =] theorem windkesselExactSol_zero (C Rdist Pven qIn P₀ : ℝ) :
    windkesselExactSol C Rdist Pven qIn P₀ 0 = P₀ := by
  rw [windkesselExactSol_def, neg_zero, zero_div, Real.exp_zero, mul_one]; ring

/-- `windkesselExactSol` solves the Windkessel capacitor ODE `dP/dt = windkesselRHS` for all `t`
when `C > 0` and `Rdist > 0`. -/
theorem hasDerivAt_windkesselExactSol {C Rdist Pven qIn P₀ : ℝ}
    (hC : 0 < C) (hR : 0 < Rdist) (t : ℝ) :
    HasDerivAt (windkesselExactSol C Rdist Pven qIn P₀)
      (windkesselRHS C Rdist Pven qIn (windkesselExactSol C Rdist Pven qIn P₀ t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / (C * Rdist)) (-1 / (C * Rdist)) t := by
    simpa using ((hasDerivAt_id t).fun_neg).div_const (C * Rdist)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / (C * Rdist)))
      (Real.exp (-t / (C * Rdist)) * (-1 / (C * Rdist))) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t / (C * Rdist))).comp t hlin
  have hsol := (hexp.const_mul (P₀ - (Pven + qIn * Rdist))).const_add (Pven + qIn * Rdist)
  have hfun := funext (windkesselExactSol_def C Rdist Pven qIn P₀)
  refine (hsol.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun.symm)).congr_deriv ?_
  rw [windkesselRHS_def, windkesselExactSol_def]; field_simp [hC.ne', hR.ne']; ring

/-- Global uniqueness of the Windkessel ODE trajectory: any differentiable function `P : ℝ → ℝ`
with `P 0 = P₀` and derivative `windkesselRHS C Rdist Pven qIn (P t)` equals
`windkesselExactSol C Rdist Pven qIn P₀` (`C > 0`, `Rdist > 0`). -/
theorem eq_windkesselExactSol_of_hasDerivAt {C Rdist Pven qIn P₀ : ℝ} {P : ℝ → ℝ}
    (hC : 0 < C) (hR : 0 < Rdist) (hP0 : P 0 = P₀)
    (hP : ∀ t : ℝ, HasDerivAt P (windkesselRHS C Rdist Pven qIn (P t)) t) (t : ℝ) :
    P t = windkesselExactSol C Rdist Pven qIn P₀ t := by
  let g : ℝ → ℝ := fun s ↦ (P s - (Pven + qIn * Rdist)) * Real.exp (s / (C * Rdist))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ u / (C * Rdist)) (1 / (C * Rdist)) s := by
      simpa using (hasDerivAt_id s).div_const (C * Rdist)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (u / (C * Rdist)))
        (Real.exp (s / (C * Rdist)) * (1 / (C * Rdist))) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (s / (C * Rdist))).comp s hlin
    refine (((hP s).sub_const (Pven + qIn * Rdist)).fun_mul hexp).congr_deriv ?_
    rw [windkesselRHS_def]; field_simp [hC.ne', hR.ne']; ring
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hmul := congrArg (· * Real.exp (-t / (C * Rdist))) hg_const
  simp only [g, hP0, zero_div, Real.exp_zero, mul_one, mul_assoc, ← Real.exp_add] at hmul
  rw [show t / (C * Rdist) + -t / (C * Rdist) = 0 by ring, Real.exp_zero, mul_one] at hmul
  rw [windkesselExactSol_def]; linarith

/-- Exponential relaxation of `windkesselExactSol` to the asymptotic steady capacitor pressure
`Pven + qIn * Rdist` as `t → ∞` for `C > 0` and `Rdist > 0`. -/
theorem tendsto_windkesselExactSol_atTop {C Rdist Pven qIn P₀ : ℝ}
    (hC : 0 < C) (hR : 0 < Rdist) :
    Filter.Tendsto (windkesselExactSol C Rdist Pven qIn P₀)
      Filter.atTop (nhds (Pven + qIn * Rdist)) := by
  have hrate : 0 < (C * Rdist)⁻¹ := inv_pos.mpr (mul_pos hC hR)
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -t / (C * Rdist)) Filter.atTop Filter.atBot := by
    rw [show (fun t : ℝ ↦ -t / (C * Rdist)) = fun t : ℝ ↦ -((C * Rdist)⁻¹ * t) by funext t; ring]
    exact Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.const_mul_atTop hrate)
  have hexp : Filter.Tendsto
      (fun t : ℝ ↦ (P₀ - (Pven + qIn * Rdist)) * Real.exp (-t / (C * Rdist)))
      Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (P₀ - (Pven + qIn * Rdist))
  rw [funext (windkesselExactSol_def C Rdist Pven qIn P₀)]
  simpa using (tendsto_const_nhds (x := Pven + qIn * Rdist)).add hexp

/-- Steady-state terminal-pressure equivalence for a 1D vessel coupled to a three-element RCR
Windkessel model (`C > 0`, `Rdist > 0`): `windkesselRHS = 0` and `IsTerminalWindkesselCoupled`
hold if and only if `P = Pven + qIn * Rdist` and the terminal internal pressure equals
`Pven + qIn * (Rprox + Rdist)` alongside positive area, inflow matching, and the Riemann
invariant. -/
theorem windkessel_steadyState_terminalPressure {m n ρ C Rprox Rdist Pven qIn P : ℝ}
    {atOutlet : Bool} {σ : Fin 3 → ℝ} {U1D UStar : Fin 2 → ℝ} (hC : 0 < C) (hR : 0 < Rdist) :
    (windkesselRHS C Rdist Pven qIn P = 0 ∧
      IsTerminalWindkesselCoupled m n ρ atOutlet σ Rprox P U1D UStar qIn) ↔
    (0 < UStar 0 ∧ qIn = UStar 1 ∧ P = Pven + qIn * Rdist ∧
      internalPressure m n (UStar 0) (σ 0) (σ 1) (σ 2) = Pven + qIn * (Rprox + Rdist) ∧
      UStar 1 / UStar 0 - U1D 1 / U1D 0 +
        junctionSign atOutlet *
          riemannInvariantBeta m n ρ (σ 0) (σ 1) (U1D 0) (UStar 0) = 0) := by
  rw [windkesselRHS_eq_zero_iff hC hR, isTerminalWindkesselCoupled_iff]
  exact ⟨fun ⟨hP, hA, hq, hp, hriem⟩ ↦ ⟨hA, hq, hP, by rw [hp, hP, ← hq]; ring, hriem⟩,
    fun ⟨hA, hq, hP, hp, hriem⟩ ↦ ⟨hP, hA, hq, by rw [hp, hP, ← hq]; ring, hriem⟩⟩

/-- At a stationary terminal state `U1D = UStar = ![AL, qIn]` with `AL > 0` and `Pven = 0`,
coupled Windkessel equilibrium holds if and only if `P = qIn * Rdist` and
`internalPressure = qIn * (Rprox + Rdist)`. -/
theorem windkessel_steadyState_zeroPven_iff {m n ρ C Rprox Rdist qIn P AL : ℝ}
    {atOutlet : Bool} {σ : Fin 3 → ℝ} (hC : 0 < C) (hR : 0 < Rdist) (hAL : 0 < AL) :
    (windkesselRHS C Rdist 0 qIn P = 0 ∧
      IsTerminalWindkesselCoupled m n ρ atOutlet σ Rprox P ![AL, qIn] ![AL, qIn] qIn) ↔
    (P = qIn * Rdist ∧ internalPressure m n AL (σ 0) (σ 1) (σ 2) = qIn * (Rprox + Rdist)) := by
  rw [windkessel_steadyState_terminalPressure hC hR]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
    riemannInvariantBeta_self, mul_zero, add_zero, sub_self, hAL, true_and, and_true]

/-- Concrete existence, uniqueness, and exact terminal pressure (`p(L) = 2 dyn/cm^2`,
`P = 1.7 dyn/cm^2`) for the coupled vein-Windkessel steady-state benchmark (`m = 10`,
`n = -3 / 2`, `K = 10000`, `R₀ = 0.015`, `pₑ = 0`, `Rprox = 750`, `Rdist = 4250`, `C = 3e-9`,
`Pven = 0`, `qIn = 0.0004`). -/
theorem vein_windkessel_steadyState_existsUnique (ρ : ℝ) :
    let A₀ : ℝ := Real.pi * (0.015 : ℝ) ^ 2
    let σ : Fin 3 → ℝ := ![10000, A₀, 0]
    ∃! AL : ℝ, 0 < AL ∧ ∃ P : ℝ, windkesselRHS 3e-9 4250 0 0.0004 P = 0 ∧
      IsTerminalWindkesselCoupled 10 (-3 / 2) ρ true σ 750 P ![AL, 0.0004] ![AL, 0.0004] 0.0004 ∧
      P = 1.7 ∧ internalPressure 10 (-3 / 2) AL (σ 0) (σ 1) (σ 2) = 0.0004 * (750 + 4250) := by
  intro A₀ σ
  have hA₀ : 0 < A₀ := mul_pos Real.pi_pos (by norm_num)
  let f : ℝ → ℝ := fun A ↦ internalPressure 10 (-3 / 2) A (σ 0) (σ 1) (σ 2)
  have hf_mono : StrictMonoOn f (Set.Ioi 0) :=
    strictMonoOn_internalPressure (by norm_num) (by norm_num) (by simp [σ]) (by simpa [σ] using hA₀)
  have hf_cont : ContinuousOn f (Set.Icc A₀ (2 * A₀)) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hA₀ hx.1
    have ha : HasDerivAt (fun A : ℝ ↦ A / A₀) (1 / A₀) x := by
      simpa using (hasDerivAt_id x).div_const A₀
    have hφ : ContinuousAt (fun A : ℝ ↦ tubeLaw 10 (-3 / 2) (A / A₀)) x := by
      simpa [Function.comp_def] using
        ((hasDerivAt_tubeLaw (m := 10) (n := -3 / 2) (div_pos hx_pos hA₀)).comp x ha).continuousAt
    rw [show f = fun A ↦ 10000 * tubeLaw 10 (-3 / 2) (A / A₀) + 0 by
      funext A; simp [f, σ, internalPressure_def]]
    exact ((continuousAt_const.mul hφ).add continuousAt_const).continuousWithinAt
  have hf_lo : f A₀ ≤ 0.0004 * (750 + 4250) := by
    simp only [f, σ, internalPressure_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Matrix.cons_val, div_self hA₀.ne', tubeLaw_one]; norm_num
  have hf_hi : 0.0004 * (750 + 4250) ≤ f (2 * A₀) := by
    have hpow10 : (2 : ℝ) ^ (10 : ℝ) = 1024 := by norm_num
    have hpow_le := Real.rpow_le_one_of_one_le_of_nonpos (x := 2) (z := -3 / 2)
      (by norm_num) (by norm_num)
    simp only [f, σ, internalPressure_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Matrix.cons_val, mul_div_cancel_right₀ (2 : ℝ) hA₀.ne', tubeLaw_def, hpow10]
    linarith
  obtain ⟨AL, hAL_mem, hAL_eq⟩ :=
    intermediate_value_Icc (by linarith : A₀ ≤ 2 * A₀) hf_cont ⟨hf_lo, hf_hi⟩
  have hAL_pos : 0 < AL := lt_of_lt_of_le hA₀ hAL_mem.1
  refine ⟨AL, ⟨hAL_pos, 1.7, ?_⟩, fun A' ⟨hA'_pos, P', hP'_rhs, hP'_coup, _, _⟩ ↦ ?_⟩
  · have hiff := (windkessel_steadyState_zeroPven_iff (m := 10) (n := -3 / 2) (ρ := ρ)
      (C := 3e-9) (Rprox := 750) (Rdist := 4250) (qIn := 0.0004) (P := 1.7) (AL := AL)
      (atOutlet := true) (σ := σ) (by norm_num) (by norm_num) hAL_pos).mpr
      ⟨by norm_num, hAL_eq⟩
    exact ⟨hiff.1, hiff.2, rfl, hAL_eq⟩
  · have hA'_eq := ((windkessel_steadyState_zeroPven_iff (C := 3e-9) (Rdist := 4250)
      (by norm_num) (by norm_num) hA'_pos).mp ⟨hP'_rhs, hP'_coup⟩).2
    exact hf_mono.injOn hA'_pos hAL_pos (hA'_eq.trans hAL_eq.symm)

/-! ### 4. Deadman Hydrostatic Network Equilibrium and Upright Venous Pressure -/

/-- At zero flow (`q = 0`), the Bernoulli `totalEnergy` coincides with `internalPressure`. -/
@[simp, grind =] theorem totalEnergy_zero_flow (m n ρ A : ℝ) (σ : Fin 3 → ℝ) :
    totalEnergy m n ρ (extendState ![A, 0] σ) = internalPressure m n A (σ 0) (σ 1) (σ 2) := by
  rw [totalEnergy_def, internalPressure_def]; simp

/-- Pointwise hydrostatic zero-flow equivalence: a differentiable zero-flow state `![A(x), 0]`
with `m ≠ -1`, `ρ > 0`, `A(x) > 0`, and `A₀(x) > 0` solves the stationary balance law at `x`
if and only if `deriv p x = ρ * g x`. -/
theorem deadman_hydrostatic_pointwise_iff {m n ρ γ μ x A' : ℝ}
    {A : ℝ → ℝ} {σ : ℝ → Fin 3 → ℝ} {σ' : Fin 3 → ℝ} {g : ℝ → ℝ}
    (hm : m ≠ -1) (hρ : 0 < ρ) (hA : HasDerivAt A A' x) (hσ : HasDerivAt σ σ' x)
    (hA_pos : 0 < A x) (hA₀_pos : 0 < σ x 1) :
    (deriv (fun s ↦ bloodFlowFlux m n ρ (extendState ![A s, 0] (σ s))) x +
        nonconsMatrix m n ρ (extendState ![A x, 0] (σ x)) *ᵥ σ' =
      bloodFlowSource ρ γ μ (g x) (extendState ![A x, 0] (σ x))) ↔
    deriv (fun s ↦ internalPressure m n (A s) (σ s 0) (σ s 1) (σ s 2)) x = ρ * g x := by
  have hU : HasDerivAt (fun s ↦ (![A s, 0] : Fin 2 → ℝ)) ![A', 0] x := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hA
    · exact hasDerivAt_const x 0
  have hF := (hasDerivAt_bloodFlowFlux_comp (m := m) (n := n) (ρ := ρ) hm hA_pos hA₀_pos
    hU hσ).deriv
  have hS := nonconsMatrix_add_fluxJacobianSigma (m := m) (n := n) (ρ := ρ)
    (W := extendState ![A x, 0] (σ x)) hm hA_pos hA₀_pos
  have hp_deriv := mul_deriv_totalEnergy_stationary (m := m) (n := n) (ρ := ρ) (q₀ := 0)
    hA hσ hA_pos hA₀_pos
  rw [← funext fun s ↦ (totalEnergy_zero_flow m n ρ (A s) (σ s)).symm] at hp_deriv
  rw [hF, add_assoc, ← Matrix.add_mulVec, add_comm (fluxJacobianSigma _ _ _ _), hS,
    funext_iff, Fin.forall_fin_two]
  simp only [Fin.isValue, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.sum_univ_three, fluxJacobianU_zero_zero, fluxJacobianU_zero_one, fluxJacobianU_one_zero,
    fluxJacobianU_one_one, Matrix.of_apply, extendState_zero, extendState_one, extendState_two,
    extendState_three, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    Fin.val_two, bloodFlowSource_zero, bloodFlowSource_one, mul_zero, zero_mul, add_zero,
    zero_add, zero_div, zero_pow two_ne_zero, neg_zero, true_and]
  have hlhs : σ x 0 / ρ * (A x / σ x 1) * tubeLawDeriv m n (A x / σ x 1) * A' +
      (A x / ρ * tubeLaw m n (A x / σ x 1) * σ' 0 +
        -(A x / σ x 1) ^ 2 * (σ x 0 / ρ) * tubeLawDeriv m n (A x / σ x 1) * σ' 1 +
        A x / ρ * σ' 2) =
      (A x * deriv (fun s ↦ internalPressure m n (A s) (σ s 0) (σ s 1) (σ s 2)) x) / ρ := by
    rw [hp_deriv]; simp only [zero_div, zero_pow two_ne_zero, mul_zero, zero_add]
    field_simp [hρ.ne']; ring
  rw [hlhs, div_eq_iff hρ.ne']
  exact ⟨fun h ↦ mul_left_cancel₀ hA_pos.ne' (by linarith), fun h ↦ by rw [h]; ring⟩

/-- Deadman hydrostatic zero-flow equivalence on `[0, L]`: a smooth zero-flow profile `![A(x), 0]`
with `m ≠ -1`, `ρ > 0`, `A(x) > 0`, and `A₀(x) > 0` solves the stationary balance law at every
`x ∈ Set.Icc 0 L` if and only if `deriv p x = ρ * g x` on `Set.Icc 0 L`. -/
theorem deadman_hydrostatic_iff {m n ρ γ μ L : ℝ}
    {A A' : ℝ → ℝ} {σ σ' : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ} (hm : m ≠ -1) (hρ : 0 < ρ)
    (hA : ∀ x ∈ Set.Icc 0 L, HasDerivAt A (A' x) x)
    (hσ : ∀ x ∈ Set.Icc 0 L, HasDerivAt σ (σ' x) x)
    (hA_pos : ∀ x ∈ Set.Icc 0 L, 0 < A x) (hA₀_pos : ∀ x ∈ Set.Icc 0 L, 0 < σ x 1) :
    (∀ x ∈ Set.Icc 0 L,
      deriv (fun s ↦ bloodFlowFlux m n ρ (extendState ![A s, 0] (σ s))) x +
        nonconsMatrix m n ρ (extendState ![A x, 0] (σ x)) *ᵥ σ' x =
      bloodFlowSource ρ γ μ (g x) (extendState ![A x, 0] (σ x))) ↔
    (∀ x ∈ Set.Icc 0 L,
      deriv (fun s ↦ internalPressure m n (A s) (σ s 0) (σ s 1) (σ s 2)) x = ρ * g x) :=
  forall₂_congr fun x hx ↦
    deadman_hydrostatic_pointwise_iff hm hρ (hA x hx) (hσ x hx) (hA_pos x hx) (hA₀_pos x hx)

/-- Integrated hydrostatic pressure drop along a zero-flow vessel `[0, L]` (`0 ≤ L`) with
continuous gravitational projection `g`: `p(L) - p(0) = ρ * ∫ s in 0..L, g s`. -/
theorem deadman_hydrostatic_pressure_sub {m n ρ γ μ L : ℝ}
    {A A' : ℝ → ℝ} {σ σ' : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ}
    (hm : m ≠ -1) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hA : ∀ x ∈ Set.Icc 0 L, HasDerivAt A (A' x) x)
    (hσ : ∀ x ∈ Set.Icc 0 L, HasDerivAt σ (σ' x) x)
    (hA_pos : ∀ x ∈ Set.Icc 0 L, 0 < A x) (hA₀_pos : ∀ x ∈ Set.Icc 0 L, 0 < σ x 1)
    (hg : ContinuousOn g (Set.Icc 0 L))
    (hstat : ∀ x ∈ Set.Icc 0 L,
      deriv (fun s ↦ bloodFlowFlux m n ρ (extendState ![A s, 0] (σ s))) x +
        nonconsMatrix m n ρ (extendState ![A x, 0] (σ x)) *ᵥ σ' x =
      bloodFlowSource ρ γ μ (g x) (extendState ![A x, 0] (σ x))) :
    internalPressure m n (A L) (σ L 0) (σ L 1) (σ L 2) -
      internalPressure m n (A 0) (σ 0 0) (σ 0 1) (σ 0 2) = ρ * ∫ s in (0 : ℝ)..L, g s := by
  have hderiv_eq := (deadman_hydrostatic_iff hm hρ hA hσ hA_pos hA₀_pos).mp hstat
  let p : ℝ → ℝ := fun s ↦ internalPressure m n (A s) (σ s 0) (σ s 1) (σ s 2)
  have hp_hasDeriv : ∀ x ∈ Set.uIcc 0 L, HasDerivAt p (ρ * g x) x := by
    rw [Set.uIcc_of_le hL]; intro x hx
    have hdiff : DifferentiableAt ℝ p x := by
      rw [show p = fun s ↦ totalEnergy m n ρ (extendState ![A s, 0] (σ s)) from
        funext fun s ↦ (totalEnergy_zero_flow m n ρ (A s) (σ s)).symm]
      exact (hasDerivAt_totalEnergy_stationary (m := m) (n := n) (ρ := ρ) (q₀ := 0)
        (hA x hx) (hσ x hx) (hA_pos x hx) (hA₀_pos x hx)).differentiableAt
    exact (hderiv_eq x hx) ▸ hdiff.hasDerivAt
  have hint : IntervalIntegrable (fun s ↦ ρ * g s) MeasureTheory.volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hL]; exact continuousOn_const.mul hg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hp_hasDeriv hint
  rw [intervalIntegral.integral_const_mul] at hftc; exact hftc.symm

/-- Upright distal venous hydrostatic pressure `P_ven = ρ * gBar * Δh`, where `Δh` is the vertical
height drop of the terminal vessel endpoint below the aortic root. -/
def uprightVenousPressure (ρ gBar Δh : ℝ) : ℝ := ρ * gBar * Δh
theorem uprightVenousPressure_def (ρ gBar Δh : ℝ) :
    uprightVenousPressure ρ gBar Δh = ρ * gBar * Δh := rfl

@[simp, grind =] theorem uprightVenousPressure_zero (ρ gBar : ℝ) :
    uprightVenousPressure ρ gBar 0 = 0 := by rw [uprightVenousPressure_def, mul_zero]

/-- Along a zero-flow vessel `[0, L]` (`0 ≤ L`) with elevation profile `z` and projected gravity
`g s = -gBar * z' s`, the hydrostatic internal-pressure increment `p(L) - p(0)` equals
`uprightVenousPressure ρ gBar (z 0 - z L)`. -/
theorem deadman_hydrostatic_elevation_drop {m n ρ γ μ L gBar : ℝ}
    {A A' z z' : ℝ → ℝ} {σ σ' : ℝ → Fin 3 → ℝ} (hm : m ≠ -1) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hA : ∀ x ∈ Set.Icc 0 L, HasDerivAt A (A' x) x)
    (hσ : ∀ x ∈ Set.Icc 0 L, HasDerivAt σ (σ' x) x)
    (hz : ∀ x ∈ Set.Icc 0 L, HasDerivAt z (z' x) x) (hz' : ContinuousOn z' (Set.Icc 0 L))
    (hA_pos : ∀ x ∈ Set.Icc 0 L, 0 < A x) (hA₀_pos : ∀ x ∈ Set.Icc 0 L, 0 < σ x 1)
    (hstat : ∀ x ∈ Set.Icc 0 L,
      deriv (fun s ↦ bloodFlowFlux m n ρ (extendState ![A s, 0] (σ s))) x +
        nonconsMatrix m n ρ (extendState ![A x, 0] (σ x)) *ᵥ σ' x =
      bloodFlowSource ρ γ μ (-gBar * z' x) (extendState ![A x, 0] (σ x))) :
    internalPressure m n (A L) (σ L 0) (σ L 1) (σ L 2) -
      internalPressure m n (A 0) (σ 0 0) (σ 0 1) (σ 0 2) =
      uprightVenousPressure ρ gBar (z 0 - z L) := by
  rw [deadman_hydrostatic_pressure_sub (g := fun s ↦ -gBar * z' s) hm hρ hL hA hσ hA_pos hA₀_pos
    (continuousOn_const.mul hz') hstat]
  have hz_uIcc : ∀ x ∈ Set.uIcc 0 L, HasDerivAt z (z' x) x := by rw [Set.uIcc_of_le hL]; exact hz
  have hz_int : IntervalIntegrable z' MeasureTheory.volume 0 L := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hL]; exact hz'
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hz_uIcc hz_int, uprightVenousPressure_def]; ring

/-- Single-junction deadman hydrostatic equilibrium: zero flow (`q ≡ 0`) with physical states and
equal hydrostatic internal pressure across all `Np` incident vessels is an exact
`IsJunctionRiemannSolution` equilibrium (`UStar = U1D`) with zero boundary mass flux. -/
theorem deadman_junction_equilibrium {Np : ℕ} {m n ρ : ℝ} {atOutlet : Fin Np → Bool}
    {σ : Fin Np → Fin 3 → ℝ} {A : Fin Np → ℝ}
    (hphys : ∀ k : Fin Np, IsPhysicalState (extendState ![A k, 0] (σ k)))
    (hpres : ∀ k j : Fin Np, internalPressure m n (A k) (σ k 0) (σ k 1) (σ k 2) =
      internalPressure m n (A j) (σ j 0) (σ j 1) (σ j 2)) :
    let U1D : Fin Np → Fin 2 → ℝ := fun k ↦ ![A k, 0]
    IsJunctionRiemannSolution m n ρ atOutlet σ U1D U1D ∧
      ∀ k : Fin Np, junctionBoundaryFlux m n ρ σ U1D k 0 = 0 := by
  intro U1D
  refine ⟨isJunctionRiemannSolution_self hphys (by simp [U1D]) (fun k j ↦ ?_),
    fun k ↦ by simp [U1D]⟩
  simp only [U1D, totalEnergy_zero_flow]; exact hpres k j

/-- Multi-vessel network hydrostatic equilibrium: on an arbitrary `Nv`-vessel network with smooth
positive area profiles `A v` (`q ≡ 0`), vessel parameters `σ v`, and gravitational projections
`g v` satisfying `deriv p_v x = ρ * g v x` on `[0, L v]`, together with equal endpoint internal
pressures across incident vessels at every junction `p`, every vessel solves the stationary
balance law on `[0, L v]` and every junction is in exact `IsJunctionRiemannSolution` equilibrium
(`UStar = U1D`) with zero mass flux. -/
theorem deadman_network_equilibrium {Nv Nn : ℕ} {Np : Fin Nn → ℕ}
    {m n ρ γ μ : ℝ} {L : Fin Nv → ℝ}
    {A A' : Fin Nv → ℝ → ℝ} {σ σ' : Fin Nv → ℝ → Fin 3 → ℝ} {g : Fin Nv → ℝ → ℝ}
    {vessel : (p : Fin Nn) → Fin (Np p) → Fin Nv}
    {atOutlet : (p : Fin Nn) → Fin (Np p) → Bool}
    (hm : m ≠ -1) (hρ : 0 < ρ) (hL : ∀ v : Fin Nv, 0 ≤ L v)
    (hA : ∀ (v : Fin Nv), ∀ x ∈ Set.Icc 0 (L v), HasDerivAt (A v) (A' v x) x)
    (hσ : ∀ (v : Fin Nv), ∀ x ∈ Set.Icc 0 (L v), HasDerivAt (σ v) (σ' v x) x)
    (hphys : ∀ (v : Fin Nv), ∀ x ∈ Set.Icc 0 (L v),
      IsPhysicalState (extendState ![A v x, 0] (σ v x)))
    (hhydro : ∀ (v : Fin Nv), ∀ x ∈ Set.Icc 0 (L v),
      deriv (fun s ↦ internalPressure m n (A v s) (σ v s 0) (σ v s 1) (σ v s 2)) x = ρ * g v x)
    (hjunc_pres : ∀ (p : Fin Nn) (k j : Fin (Np p)),
      let xk := if atOutlet p k then L (vessel p k) else 0
      let xj := if atOutlet p j then L (vessel p j) else 0
      internalPressure m n (A (vessel p k) xk) (σ (vessel p k) xk 0)
        (σ (vessel p k) xk 1) (σ (vessel p k) xk 2) =
      internalPressure m n (A (vessel p j) xj) (σ (vessel p j) xj 0)
        (σ (vessel p j) xj 1) (σ (vessel p j) xj 2)) :
    (∀ (v : Fin Nv), ∀ x ∈ Set.Icc 0 (L v),
      deriv (fun s ↦ bloodFlowFlux m n ρ (extendState ![A v s, 0] (σ v s))) x +
        nonconsMatrix m n ρ (extendState ![A v x, 0] (σ v x)) *ᵥ σ' v x =
      bloodFlowSource ρ γ μ (g v x) (extendState ![A v x, 0] (σ v x))) ∧
    (∀ p : Fin Nn,
      let xEnd : Fin (Np p) → ℝ := fun k ↦ if atOutlet p k then L (vessel p k) else 0
      let σJunc : Fin (Np p) → Fin 3 → ℝ := fun k ↦ σ (vessel p k) (xEnd k)
      let U1D : Fin (Np p) → Fin 2 → ℝ := fun k ↦ ![A (vessel p k) (xEnd k), 0]
      IsJunctionRiemannSolution m n ρ (atOutlet p) σJunc U1D U1D ∧
        ∀ k : Fin (Np p), junctionBoundaryFlux m n ρ σJunc U1D k 0 = 0) := by
  refine ⟨fun v ↦ (deadman_hydrostatic_iff hm hρ (hA v) (hσ v)
    (fun x hx ↦ (hphys v x hx).1) (fun x hx ↦ (hphys v x hx).2.2)).mpr (hhydro v), fun p ↦ ?_⟩
  intro xEnd σJunc U1D
  refine deadman_junction_equilibrium (fun k ↦ ?_) (fun k j ↦ hjunc_pres p k j)
  have hmem : xEnd k ∈ Set.Icc 0 (L (vessel p k)) := by
    dsimp only [xEnd]; split_ifs
    · exact ⟨hL (vessel p k), le_rfl⟩
    · exact ⟨le_rfl, hL (vessel p k)⟩
  exact hphys (vessel p k) (xEnd k) hmem

/-! ### 5. ADAN86 Arterial Wall Thickness and Tube-Law Stiffness -/

/-- Empirical arterial wall-thickness-to-radius ratio
`h₀ / R₀ = 0.2802 * exp(-5.053 * R₀) + 0.1324 * exp(-0.1114 * R₀)` in the ADAN86 network. -/
noncomputable def adan86WallThicknessRatio (R₀ : ℝ) : ℝ :=
  0.2802 * Real.exp (-5.053 * R₀) + 0.1324 * Real.exp (-0.1114 * R₀)
theorem adan86WallThicknessRatio_def (R₀ : ℝ) :
    adan86WallThicknessRatio R₀ =
      0.2802 * Real.exp (-5.053 * R₀) + 0.1324 * Real.exp (-0.1114 * R₀) := rfl

/-- Arterial wall thickness `h₀(R₀) = R₀ * adan86WallThicknessRatio R₀` in the ADAN86 network. -/
noncomputable def adan86WallThickness (R₀ : ℝ) : ℝ := R₀ * adan86WallThicknessRatio R₀
theorem adan86WallThickness_def (R₀ : ℝ) :
    adan86WallThickness R₀ = R₀ * adan86WallThicknessRatio R₀ := rfl

/-- Arterial tube-law stiffness `K = E * h₀(R₀) / ((1 - ν ^ 2) * R₀)` for Young's modulus `E`,
Poisson ratio `ν`, and reference radius `R₀` in the ADAN86 network. -/
noncomputable def adan86Stiffness (E ν R₀ : ℝ) : ℝ :=
  E * adan86WallThickness R₀ / ((1 - ν ^ 2) * R₀)
theorem adan86Stiffness_def (E ν R₀ : ℝ) :
    adan86Stiffness E ν R₀ = E * adan86WallThickness R₀ / ((1 - ν ^ 2) * R₀) := rfl

/-- Strict positivity of `adan86WallThicknessRatio R₀` for every `R₀ : ℝ`. -/
theorem adan86WallThicknessRatio_pos (R₀ : ℝ) : 0 < adan86WallThicknessRatio R₀ := by
  rw [adan86WallThicknessRatio_def]; positivity

/-- Strict decrease of the wall-thickness-to-radius ratio `R₀ ↦ h₀(R₀) / R₀` with increasing
reference radius. -/
theorem strictAnti_adan86WallThicknessRatio : StrictAnti adan86WallThicknessRatio := by
  intro x y hxy
  have h1 := Real.exp_lt_exp.mpr (by linarith : -5.053 * y < -5.053 * x)
  have h2 := Real.exp_lt_exp.mpr (by linarith : -0.1114 * y < -0.1114 * x)
  rw [adan86WallThicknessRatio_def, adan86WallThicknessRatio_def]; linarith

/-- Exact cancellation of `R₀ ≠ 0` in `adan86Stiffness`, expressing `K` directly via
`adan86WallThicknessRatio R₀`. -/
theorem adan86Stiffness_eq_mul_ratio (E ν : ℝ) {R₀ : ℝ} (hR₀ : R₀ ≠ 0) :
    adan86Stiffness E ν R₀ = E / (1 - ν ^ 2) * adan86WallThicknessRatio R₀ := by
  rw [adan86Stiffness_def, adan86WallThickness_def]
  calc E * (R₀ * adan86WallThicknessRatio R₀) / ((1 - ν ^ 2) * R₀)
      = (E * adan86WallThicknessRatio R₀) * R₀ / ((1 - ν ^ 2) * R₀) := by ring
    _ = (E * adan86WallThicknessRatio R₀) / (1 - ν ^ 2) := mul_div_mul_right _ _ hR₀
    _ = E / (1 - ν ^ 2) * adan86WallThicknessRatio R₀ := mul_div_right_comm _ _ _

/-- Strict positivity of `adan86Stiffness E ν R₀` for `E > 0`, `|ν| < 1`, and `R₀ > 0`. -/
theorem adan86Stiffness_pos {E ν R₀ : ℝ} (hE : 0 < E) (hν : |ν| < 1) (hR₀ : 0 < R₀) :
    0 < adan86Stiffness E ν R₀ := by
  rw [adan86Stiffness_eq_mul_ratio E ν hR₀.ne']
  exact mul_pos (div_pos hE (by nlinarith [abs_lt.mp hν])) (adan86WallThicknessRatio_pos R₀)

/-- Physical admissibility of any ADAN86 arterial state
`![A, q, adan86Stiffness 2e6 ν R₀, π * R₀ ^ 2, 1e5]` (`E = 2 × 10⁶`, `P₀ = 10⁵`) with `|ν| < 1`,
`R₀ > 0`, and `A > 0`. -/
theorem isPhysicalState_adan86 {ν R₀ A : ℝ} (q : ℝ) (hν : |ν| < 1) (hR₀ : 0 < R₀)
    (hA : 0 < A) :
    IsPhysicalState ![A, q, adan86Stiffness 2e6 ν R₀, Real.pi * R₀ ^ 2, 1e5] := by
  rw [isPhysicalState_iff]
  exact ⟨hA, adan86Stiffness_pos (by norm_num) hν hR₀, mul_pos Real.pi_pos (sq_pos_of_pos hR₀)⟩

end Papers.arxiv_2508_20638
