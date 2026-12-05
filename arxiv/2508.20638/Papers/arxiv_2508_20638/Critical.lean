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

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transcritical Stationary Solutions and Critical-Point Slope Analysis for 1D Blood Flow

Formalization of the critical-point compatibility relation, quadratic critical-slope equation,
L'Hôpital limit characterization, transcritical well-balanced reconstruction selector, and Test 5
smooth transcritical benchmark compatibility analysis from Section 3.6 and Section 5.1 of
Ernesto Pimentel-García, Lucas O. Müller, and Carlos Parés, *High-order fully well-balanced
numerical methods for one-dimensional blood flow with discontinuous properties, friction and
gravity* (`arXiv:2508.20638v1`), under standard Lean axioms.

## Main declarations

- **Critical compatibility & ODE decomposition**: `criticalResidual`, `stationaryNum`,
  `stationaryDen`, `stationarySlopeG_eq_neg_stationaryNum_div_stationaryDen`,
  `stationaryNum_eq_mul_criticalResidual`, `stationaryDen_eq_zero_iff_isCritical`,
  `stationaryDen_pos_iff_isSubcritical`, `stationaryDen_neg_iff_isSupercritical`,
  `critical_relation_of_stationary`, `stationary_cleared_ode_of_stationary_solutions`.
- **Quadratic critical-slope coefficients & roots**: `criticalAlpha`, `criticalM1`, `criticalM2`,
  `criticalE`, `criticalM1_add_criticalM2`, `criticalAlpha_neg`, `criticalAlpha_ne_zero`,
  `criticalDiscriminant`, `criticalSlopePlus`, `criticalSlopeMinus`,
  `criticalSlopePlus_le_criticalSlopeMinus`, `criticalSlopePlus_lt_criticalSlopeMinus`,
  `critical_quadratic_eq_zero_iff`, `literalCriticalSlopePlus`, `literalCriticalSlopeMinus`,
  `literalCriticalSlope_vein_counterexample`.
- **Calculus derivation & L'Hôpital characterization**: `hasDerivAt_stationaryDen_at_critical`,
  `hasDerivAt_stationaryNum_at_critical`, `critical_slope_quadratic_of_stationary`,
  `eventually_not_isCritical_of_stationary`, `stationary_transcritical_transition`.
- **Algorithmic transcritical reconstruction & Test 5 analysis**: `IsNearCriticalState`,
  `IsCritical.isNearCriticalState`, `isCritical_iff_forall_isNearCriticalState`,
  `criticalTranscriticalSlope`, `criticalLinearApprox`,
  `criticalTranscriticalSlope_quadratic_eq_zero`,
  `eventually_criticalTranscriticalSlope_eq_deriv`, `sum_criticalLinearApprox_eq_cellAverage`,
  `test5GaussianProfile`, `test5RepairedExternalPressure`, `test5LiteralExternalPressure`,
  `test5_repaired_criticalResidual_eq_zero`, `test5_literal_criticalResidual_eq`,
  `test5_literal_criticalResidual_ne_zero`, `test5_smooth_transcritical_stationary_witness`.

## Source correspondence

- `arXiv:2508.20638v1`, Subsection 3.6 (`\label{subsec:critical}`): `(3.33)`
  (`\label{eq:critical_relation}`, Section 1), `(3.34)`–`(3.37)` (`\label{eq:critical_slope}`,
  Sections 2–3), `(3.38)` (`\label{eq:critical_state}`) and the subsequent unnumbered display
  equations for $D$ and $A^*_{i_0}(x)$ (Section 4), and Section 5.1 Test 5 (`Smooth transcritical
  stationary solution`, Section 4).
-/

@[expose] public section

namespace Papers.arxiv_2508_20638

open Real Filter Matrix
open scoped Topology

/-! ### 1. Critical Compatibility Relation and Stationary Numerator/Denominator -/

/-- Critical-point compatibility residual
`(A / ρ) * φ(a) * K' - a^2 * (K / ρ) * φ'(a) * A₀' + (A / ρ) * pₑ' + f / ρ - g * A` for
`W = ![A, q, K, A₀, pₑ]` and `σ' = ![K', A₀', pₑ']`. -/
noncomputable def criticalResidual (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ) (σ' : Fin 3 → ℝ)
    (g : ℝ) : ℝ :=
  W 0 / ρ * tubeLaw m n (W 0 / W 3) * σ' 0 -
    (W 0 / W 3) ^ 2 * (W 2 / ρ) * tubeLawDeriv m n (W 0 / W 3) * σ' 1 +
    W 0 / ρ * σ' 2 + frictionForce γ μ (W 0) (W 1) / ρ - g * W 0

theorem criticalResidual_def (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ) (σ' : Fin 3 → ℝ) (g : ℝ) :
    criticalResidual m n ρ γ μ W σ' g =
      W 0 / ρ * tubeLaw m n (W 0 / W 3) * σ' 0 -
        (W 0 / W 3) ^ 2 * (W 2 / ρ) * tubeLawDeriv m n (W 0 / W 3) * σ' 1 +
        W 0 / ρ * σ' 2 + frictionForce γ μ (W 0) (W 1) / ρ - g * W 0 := rfl

/-- Numerator `A * φ(a) * K' - K * a^2 * φ'(a) * A₀' + A * pₑ' + γ * π * μ * (q₀ / A) - ρ * g * A`
of `stationarySlopeG` (`stationarySlopeG = -stationaryNum / stationaryDen`). -/
noncomputable def stationaryNum (m n ρ γ μ : ℝ) (σ σ' : ℝ → Fin 3 → ℝ) (g : ℝ → ℝ)
    (q₀ x A : ℝ) : ℝ :=
  A * tubeLaw m n (A / σ x 1) * σ' x 0 -
    σ x 0 * (A / σ x 1) ^ 2 * tubeLawDeriv m n (A / σ x 1) * σ' x 1 +
    A * σ' x 2 + γ * Real.pi * μ * (q₀ / A) - ρ * g x * A

theorem stationaryNum_def (m n ρ γ μ : ℝ) (σ σ' : ℝ → Fin 3 → ℝ) (g : ℝ → ℝ) (q₀ x A : ℝ) :
    stationaryNum m n ρ γ μ σ σ' g q₀ x A =
      A * tubeLaw m n (A / σ x 1) * σ' x 0 -
        σ x 0 * (A / σ x 1) ^ 2 * tubeLawDeriv m n (A / σ x 1) * σ' x 1 +
        A * σ' x 2 + γ * Real.pi * μ * (q₀ / A) - ρ * g x * A := rfl

/-- Denominator `-ρ * (q₀ / A)^2 + K * (A / A₀) * φ'(A / A₀)` of `stationarySlopeG`. -/
noncomputable def stationaryDen (m n ρ : ℝ) (σ : ℝ → Fin 3 → ℝ) (q₀ x A : ℝ) : ℝ :=
  -ρ * (q₀ / A) ^ 2 + σ x 0 * (A / σ x 1) * tubeLawDeriv m n (A / σ x 1)

theorem stationaryDen_def (m n ρ : ℝ) (σ : ℝ → Fin 3 → ℝ) (q₀ x A : ℝ) :
    stationaryDen m n ρ σ q₀ x A =
      -ρ * (q₀ / A) ^ 2 + σ x 0 * (A / σ x 1) * tubeLawDeriv m n (A / σ x 1) := rfl

/-- Decomposition of `stationarySlopeG` as `-stationaryNum / stationaryDen`. -/
theorem stationarySlopeG_eq_neg_stationaryNum_div_stationaryDen
    (m n ρ γ μ : ℝ) (σ σ' : ℝ → Fin 3 → ℝ) (g : ℝ → ℝ) (q₀ x A : ℝ) :
    stationarySlopeG m n ρ γ μ σ σ' g q₀ x A =
      -stationaryNum m n ρ γ μ σ σ' g q₀ x A / stationaryDen m n ρ σ q₀ x A := by
  rw [stationarySlopeG_def, stationaryNum_def, stationaryDen_def]

/-- Scaling identity `stationaryNum = ρ * criticalResidual` for `ρ ≠ 0`. -/
theorem stationaryNum_eq_mul_criticalResidual {m n ρ γ μ : ℝ} (hρ : ρ ≠ 0)
    (σ σ' : ℝ → Fin 3 → ℝ) (g : ℝ → ℝ) (q₀ x A : ℝ) :
    stationaryNum m n ρ γ μ σ σ' g q₀ x A =
      ρ * criticalResidual m n ρ γ μ (extendState ![A, q₀] (σ x)) (σ' x) (g x) := by
  rw [stationaryNum_def, criticalResidual_def]
  simp only [extendState_zero, extendState_one, extendState_two, extendState_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, frictionForce_def]
  field_simp [hρ]

/-- For `ρ ≠ 0`, `stationaryNum` vanishes if and only if `criticalResidual` vanishes. -/
theorem stationaryNum_eq_zero_iff_criticalResidual_eq_zero {m n ρ γ μ : ℝ} (hρ : ρ ≠ 0)
    (σ σ' : ℝ → Fin 3 → ℝ) (g : ℝ → ℝ) (q₀ x A : ℝ) :
    stationaryNum m n ρ γ μ σ σ' g q₀ x A = 0 ↔
      criticalResidual m n ρ γ μ (extendState ![A, q₀] (σ x)) (σ' x) (g x) = 0 := by
  rw [stationaryNum_eq_mul_criticalResidual hρ, mul_eq_zero, or_iff_right hρ]

/-- Characterization of `IsCritical` by `(q / A)^2 = (K / ρ) * (A / A₀) * φ'(A / A₀)` for physical
states with `m > 0`, `n ≤ 0`, and `ρ > 0`. -/
theorem isCritical_iff_sq_eq {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    IsCritical m n ρ W ↔
      (W 1 / W 0) ^ 2 = W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) := by
  have hc : 0 < waveSpeed m n ρ W := waveSpeed_pos hm hn hρ hphys
  rw [isCritical_iff, ← waveSpeed_sq hm hn hρ hphys, sq_eq_sq_iff_abs_eq_abs, abs_of_pos hc]

/-- `det(JF_U(W)) = 0` if and only if `W` is critical, for `m > 0`, `n ≤ 0`, `ρ > 0`, and physical
`W`. -/
theorem det_fluxJacobianU_eq_zero_iff_isCritical {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    (fluxJacobianU m n ρ W).det = 0 ↔ IsCritical m n ρ W := by
  simpa using (det_fluxJacobianU_ne_zero_iff_not_isCritical hm hn hρ hphys).not_left

private lemma stationaryDen_eq_mul_waveSpeed_sq_sub {m n ρ q₀ x A : ℝ} {σ : ℝ → Fin 3 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ)
    (hphys : IsPhysicalState (extendState ![A, q₀] (σ x))) :
    stationaryDen m n ρ σ q₀ x A =
      ρ * (waveSpeed m n ρ (extendState ![A, q₀] (σ x)) ^ 2 - (q₀ / A) ^ 2) := by
  have hsq := waveSpeed_sq hm hn hρ hphys
  simp only [extendState_zero, extendState_two, extendState_three, Matrix.cons_val_zero] at hsq
  rw [stationaryDen_def, hsq]
  field_simp [hρ.ne']; ring

/-- `stationaryDen = 0` if and only if `extendState ![A, q₀] (σ x)` is critical. -/
theorem stationaryDen_eq_zero_iff_isCritical {m n ρ q₀ x A : ℝ} {σ : ℝ → Fin 3 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ)
    (hphys : IsPhysicalState (extendState ![A, q₀] (σ x))) :
    stationaryDen m n ρ σ q₀ x A = 0 ↔ IsCritical m n ρ (extendState ![A, q₀] (σ x)) := by
  have hc := waveSpeed_pos hm hn hρ hphys
  rw [stationaryDen_eq_mul_waveSpeed_sq_sub hm hn hρ hphys, mul_eq_zero, or_iff_right hρ.ne',
    sub_eq_zero, eq_comm, sq_eq_sq_iff_abs_eq_abs, abs_of_pos hc, isCritical_iff]
  simp

/-- `stationaryDen > 0` if and only if `extendState ![A, q₀] (σ x)` is subcritical. -/
theorem stationaryDen_pos_iff_isSubcritical {m n ρ q₀ x A : ℝ} {σ : ℝ → Fin 3 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ)
    (hphys : IsPhysicalState (extendState ![A, q₀] (σ x))) :
    0 < stationaryDen m n ρ σ q₀ x A ↔ IsSubcritical m n ρ (extendState ![A, q₀] (σ x)) := by
  have hc := waveSpeed_pos hm hn hρ hphys
  rw [stationaryDen_eq_mul_waveSpeed_sq_sub hm hn hρ hphys, mul_pos_iff_of_pos_left hρ, sub_pos,
    sq_lt_sq, abs_of_pos hc, isSubcritical_iff]
  simp

/-- `stationaryDen < 0` if and only if `extendState ![A, q₀] (σ x)` is supercritical. -/
theorem stationaryDen_neg_iff_isSupercritical {m n ρ q₀ x A : ℝ} {σ : ℝ → Fin 3 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ)
    (hphys : IsPhysicalState (extendState ![A, q₀] (σ x))) :
    stationaryDen m n ρ σ q₀ x A < 0 ↔ IsSupercritical m n ρ (extendState ![A, q₀] (σ x)) := by
  have hc := waveSpeed_pos hm hn hρ hphys
  rw [stationaryDen_eq_mul_waveSpeed_sq_sub hm hn hρ hphys, isSupercritical_iff]
  simp only [extendState_zero, extendState_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hlt : ρ * (waveSpeed m n ρ (extendState ![A, q₀] (σ x)) ^ 2 - (q₀ / A) ^ 2) < 0 ↔
      waveSpeed m n ρ (extendState ![A, q₀] (σ x)) ^ 2 < (q₀ / A) ^ 2 := by
    rw [mul_neg_iff, sub_neg, sub_pos]
    constructor
    · rintro (⟨_, h⟩ | ⟨h1, _⟩)
      · exact h
      · linarith
    · exact fun h ↦ Or.inl ⟨hρ, h⟩
  rw [hlt, ← sq_lt_sq₀ hc.le (abs_nonneg _), sq_abs]

private lemma stationary_pointwise_decompose {m n ρ γ μ x : ℝ}
    {U : ℝ → Fin 2 → ℝ} {σ : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ}
    {U' : Fin 2 → ℝ} {σ' : Fin 3 → ℝ}
    (hm : m ≠ -1) (hU : HasDerivAt U U' x) (hσ : HasDerivAt σ σ' x)
    (hphys : IsPhysicalState (extendState (U x) (σ x)))
    (hstat : deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x +
        nonconsMatrix m n ρ (extendState (U x) (σ x)) *ᵥ σ' =
      bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x))) :
    let W := extendState (U x) (σ x)
    U' 1 = 0 ∧
      (-(W 1 / W 0) ^ 2 + W 2 / ρ * (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3)) * U' 0 +
        criticalResidual m n ρ γ μ W σ' (g x) = 0 := by
  intro W
  have hF := (hasDerivAt_bloodFlowFlux_comp (m := m) (n := n) (ρ := ρ) hm
    hphys.1 hphys.2.2 hU hσ).deriv
  rw [hF, add_assoc, ← Matrix.add_mulVec, add_comm (fluxJacobianSigma _ _ _ _)] at hstat
  have hmat := nonconsMatrix_add_fluxJacobianSigma (m := m) (n := n) (ρ := ρ)
    (W := W) hm hphys.1 hphys.2.2
  have h0 := congrFun hstat 0
  have h1 := congrFun hstat 1
  rw [Pi.add_apply, hmat] at h0 h1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    fluxJacobianU_zero_zero, fluxJacobianU_zero_one, Matrix.of_apply, Fin.val_zero,
    zero_mul, one_mul, zero_add, add_zero, bloodFlowSource_zero] at h0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    fluxJacobianU_one_zero, fluxJacobianU_one_one, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, h0, mul_zero, add_zero, bloodFlowSource_one] at h1
  refine ⟨h0, ?_⟩
  rw [criticalResidual_def, frictionForce_def]
  linear_combination h1

/-- Necessary compatibility condition at a critical point of a differentiable stationary solution:
if `(U, σ)` satisfies the stationary balance law at `x_c` and reaches a physical critical state at
`x_c` (`m > 0`, `n ≤ 0`, `ρ > 0`), then `U' 1 = 0` and `criticalResidual = 0` at `x_c`. -/
theorem critical_relation_of_stationary {m n ρ γ μ x_c : ℝ}
    {U : ℝ → Fin 2 → ℝ} {σ : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ}
    {U' : Fin 2 → ℝ} {σ' : Fin 3 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ)
    (hU : HasDerivAt U U' x_c) (hσ : HasDerivAt σ σ' x_c)
    (hphys : IsPhysicalState (extendState (U x_c) (σ x_c)))
    (hcrit : IsCritical m n ρ (extendState (U x_c) (σ x_c)))
    (hstat : deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x_c +
        nonconsMatrix m n ρ (extendState (U x_c) (σ x_c)) *ᵥ σ' =
      bloodFlowSource ρ γ μ (g x_c) (extendState (U x_c) (σ x_c))) :
    U' 1 = 0 ∧
      criticalResidual m n ρ γ μ (extendState (U x_c) (σ x_c)) σ' (g x_c) = 0 := by
  obtain ⟨h0, h1⟩ := stationary_pointwise_decompose (by linarith) hU hσ hphys hstat
  have hsq := (isCritical_iff_sq_eq hm hn hρ hphys).mp hcrit
  exact ⟨h0, by rw [hsq] at h1; linarith⟩

/-- Any differentiable physical solution `(U, σ)` of the stationary balance law on `Set.Ioo a b`
containing `x_c` has constant mass flux `U x 1 = U x_c 1` and satisfies the cleared scalar ODE
`stationaryDen * U'₀ + stationaryNum = 0` at every point of `Set.Ioo a b`. -/
theorem stationary_cleared_ode_of_stationary_solutions {m n ρ γ μ a b x_c : ℝ}
    {U U' : ℝ → Fin 2 → ℝ} {σ σ' : ℝ → Fin 3 → ℝ} {g : ℝ → ℝ}
    (hm : m ≠ -1) (hρ : 0 < ρ) (hxc : x_c ∈ Set.Ioo a b)
    (hU : ∀ x ∈ Set.Ioo a b, HasDerivAt U (U' x) x)
    (hσ : ∀ x ∈ Set.Ioo a b, HasDerivAt σ (σ' x) x)
    (hphys : ∀ x ∈ Set.Ioo a b, IsPhysicalState (extendState (U x) (σ x)))
    (hstat : ∀ x ∈ Set.Ioo a b,
      deriv (fun s ↦ bloodFlowFlux m n ρ (extendState (U s) (σ s))) x +
        nonconsMatrix m n ρ (extendState (U x) (σ x)) *ᵥ σ' x =
      bloodFlowSource ρ γ μ (g x) (extendState (U x) (σ x))) :
    ∀ x ∈ Set.Ioo a b,
      U x 1 = U x_c 1 ∧
      stationaryDen m n ρ σ (U x_c 1) x (U x 0) * U' x 0 +
        stationaryNum m n ρ γ μ σ σ' g (U x_c 1) x (U x 0) = 0 := by
  have hpt : ∀ x ∈ Set.Ioo a b, U' x 1 = 0 ∧
      stationaryDen m n ρ σ (U x 1) x (U x 0) * U' x 0 +
        stationaryNum m n ρ γ μ σ σ' g (U x 1) x (U x 0) = 0 := fun x hx ↦ by
    obtain ⟨h0, h1⟩ := stationary_pointwise_decompose hm (hU x hx) (hσ x hx) (hphys x hx)
      (hstat x hx)
    refine ⟨h0, ?_⟩
    have heq : stationaryDen m n ρ σ (U x 1) x (U x 0) * U' x 0 +
        stationaryNum m n ρ γ μ σ σ' g (U x 1) x (U x 0) =
        ρ * ((-(extendState (U x) (σ x) 1 / extendState (U x) (σ x) 0) ^ 2 +
          extendState (U x) (σ x) 2 / ρ *
            (extendState (U x) (σ x) 0 / extendState (U x) (σ x) 3) *
            tubeLawDeriv m n (extendState (U x) (σ x) 0 / extendState (U x) (σ x) 3)) * U' x 0 +
          criticalResidual m n ρ γ μ (extendState (U x) (σ x)) (σ' x) (g x)) := by
      rw [stationaryDen_def, stationaryNum_def, criticalResidual_def, frictionForce_def]
      simp only [extendState_zero, extendState_one, extendState_two, extendState_three]
      field_simp [hρ.ne']
    rw [heq, h1, mul_zero]
  have hq : ∀ x ∈ Set.Ioo a b, U x 1 = U x_c 1 := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ ((hasDerivAt_pi.mp (hU y hy)) 1).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by rw [((hasDerivAt_pi.mp (hU y hy)) 1).deriv, (hpt y hy).1]; rfl)
      hx hxc
  exact fun x hx ↦ ⟨hq x hx, hq x hx ▸ (hpt x hx).2⟩

/-! ### 2. Quadratic Slope Coefficients, Nondegeneracy, and Critical Roots -/

/-- Quadratic leading coefficient `α = -(K / A₀) * (3 * φ'(a) + a * φ''(a))` at a critical state. -/
noncomputable def criticalAlpha (m n : ℝ) (W : Fin 5 → ℝ) : ℝ :=
  -(W 2 / W 3) *
    (3 * tubeLawDeriv m n (W 0 / W 3) + (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3))

theorem criticalAlpha_def (m n : ℝ) (W : Fin 5 → ℝ) :
    criticalAlpha m n W =
      -(W 2 / W 3) *
        (3 * tubeLawDeriv m n (W 0 / W 3) + (W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3)) :=
  rfl

/-- Numerator linear-in-`A_x` coefficient
`M₁ = a * φ'(a) * K' - (K / A₀) * (a * φ'(a) + a^2 * φ''(a)) * A₀' - 2 * f / A`. -/
noncomputable def criticalM1 (m n γ μ : ℝ) (W : Fin 5 → ℝ) (σ' : Fin 3 → ℝ) : ℝ :=
  (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) * σ' 0 -
    (W 2 / W 3) * ((W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) +
      (W 0 / W 3) ^ 2 * tubeLawSecondDeriv m n (W 0 / W 3)) * σ' 1 -
    2 * (frictionForce γ μ (W 0) (W 1) / W 0)

theorem criticalM1_def (m n γ μ : ℝ) (W : Fin 5 → ℝ) (σ' : Fin 3 → ℝ) :
    criticalM1 m n γ μ W σ' =
      (W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) * σ' 0 -
        (W 2 / W 3) * ((W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) +
          (W 0 / W 3) ^ 2 * tubeLawSecondDeriv m n (W 0 / W 3)) * σ' 1 -
        2 * (frictionForce γ μ (W 0) (W 1) / W 0) := rfl

/-- Negated denominator constant-in-`A_x` coefficient
`M₂ = -a * φ'(a) * K' + (K / A₀) * (a * φ'(a) + a^2 * φ''(a)) * A₀'`. -/
noncomputable def criticalM2 (m n : ℝ) (W : Fin 5 → ℝ) (σ' : Fin 3 → ℝ) : ℝ :=
  -(W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) * σ' 0 +
    (W 2 / W 3) * ((W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) +
      (W 0 / W 3) ^ 2 * tubeLawSecondDeriv m n (W 0 / W 3)) * σ' 1

theorem criticalM2_def (m n : ℝ) (W : Fin 5 → ℝ) (σ' : Fin 3 → ℝ) :
    criticalM2 m n W σ' =
      -(W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) * σ' 0 +
        (W 2 / W 3) * ((W 0 / W 3) * tubeLawDeriv m n (W 0 / W 3) +
          (W 0 / W 3) ^ 2 * tubeLawSecondDeriv m n (W 0 / W 3)) * σ' 1 := rfl

/-- Constant-in-`A_x` numerator derivative coefficient
`E = A * φ(a) * K'' - K * a^2 * φ'(a) * A₀'' - 2 * a^2 * φ'(a) * K' * A₀' +
(K / A₀) * a^2 * (a * φ''(a) + 2 * φ'(a)) * (A₀')^2 + A * pₑ'' - ρ * A * g'`. -/
noncomputable def criticalE (m n ρ : ℝ) (W : Fin 5 → ℝ) (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) : ℝ :=
  W 0 * tubeLaw m n (W 0 / W 3) * σ'' 0 -
    W 2 * (W 0 / W 3) ^ 2 * tubeLawDeriv m n (W 0 / W 3) * σ'' 1 -
    2 * (W 0 / W 3) ^ 2 * tubeLawDeriv m n (W 0 / W 3) * σ' 0 * σ' 1 +
    (W 2 / W 3) * (W 0 / W 3) ^ 2 *
      ((W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3) +
        2 * tubeLawDeriv m n (W 0 / W 3)) * (σ' 1) ^ 2 +
    W 0 * σ'' 2 - ρ * W 0 * g'

theorem criticalE_def (m n ρ : ℝ) (W : Fin 5 → ℝ) (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) :
    criticalE m n ρ W σ' σ'' g' =
      W 0 * tubeLaw m n (W 0 / W 3) * σ'' 0 -
        W 2 * (W 0 / W 3) ^ 2 * tubeLawDeriv m n (W 0 / W 3) * σ'' 1 -
        2 * (W 0 / W 3) ^ 2 * tubeLawDeriv m n (W 0 / W 3) * σ' 0 * σ' 1 +
        (W 2 / W 3) * (W 0 / W 3) ^ 2 *
          ((W 0 / W 3) * tubeLawSecondDeriv m n (W 0 / W 3) +
            2 * tubeLawDeriv m n (W 0 / W 3)) * (σ' 1) ^ 2 +
        W 0 * σ'' 2 - ρ * W 0 * g' := rfl

/-- Sum cancellation `M₁ + M₂ = -2 * f / A`: wall-gradient terms in `M₁` and `M₂` are opposite. -/
theorem criticalM1_add_criticalM2 (m n γ μ : ℝ) (W : Fin 5 → ℝ) (σ' : Fin 3 → ℝ) :
    criticalM1 m n γ μ W σ' + criticalM2 m n W σ' =
      -2 * (frictionForce γ μ (W 0) (W 1) / W 0) := by
  rw [criticalM1_def, criticalM2_def]; ring

/-- Genuine-nonlinearity negativity `criticalAlpha m n W < 0` for `m > 0`, `-2 < n ≤ 0`, and
physical `W`. -/
theorem criticalAlpha_neg {m n : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hphys : IsPhysicalState W) :
    criticalAlpha m n W < 0 := by
  rw [criticalAlpha_def]
  have hK : 0 < W 2 / W 3 := div_pos hphys.2.1 hphys.2.2
  have hnl := tubeLawNonlinearity_pos hm hn_lo hn_hi (div_pos hphys.1 hphys.2.2)
  nlinarith

/-- Nondegeneracy `criticalAlpha m n W ≠ 0` for `m > 0`, `-2 < n ≤ 0`, and physical `W`. -/
theorem criticalAlpha_ne_zero {m n : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hphys : IsPhysicalState W) :
    criticalAlpha m n W ≠ 0 :=
  (criticalAlpha_neg hm hn_lo hn_hi hphys).ne

/-- Discriminant `(M₂ - M₁)^2 + 4 * α * E` of `A_x^2 * α + A_x * (M₂ - M₁) - E = 0`. -/
noncomputable def criticalDiscriminant (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) : ℝ :=
  (criticalM2 m n W σ' - criticalM1 m n γ μ W σ') ^ 2 +
    4 * criticalAlpha m n W * criticalE m n ρ W σ' σ'' g'

theorem criticalDiscriminant_def (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) :
    criticalDiscriminant m n ρ γ μ W σ' σ'' g' =
      (criticalM2 m n W σ' - criticalM1 m n γ μ W σ') ^ 2 +
        4 * criticalAlpha m n W * criticalE m n ρ W σ' σ'' g' := rfl

/-- Plus-branch root `(M₁ - M₂ + sqrt((M₂ - M₁)^2 + 4 * α * E)) / (2 * α)` of the quadratic
critical-slope equation `A_x^2 * α + A_x * (M₂ - M₁) - E = 0`. -/
noncomputable def criticalSlopePlus (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) : ℝ :=
  (criticalM1 m n γ μ W σ' - criticalM2 m n W σ' +
    Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g')) / (2 * criticalAlpha m n W)

theorem criticalSlopePlus_def (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) :
    criticalSlopePlus m n ρ γ μ W σ' σ'' g' =
      (criticalM1 m n γ μ W σ' - criticalM2 m n W σ' +
        Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g')) /
        (2 * criticalAlpha m n W) := rfl

/-- Minus-branch root `(M₁ - M₂ - sqrt((M₂ - M₁)^2 + 4 * α * E)) / (2 * α)` of the quadratic
critical-slope equation `A_x^2 * α + A_x * (M₂ - M₁) - E = 0`. -/
noncomputable def criticalSlopeMinus (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) : ℝ :=
  (criticalM1 m n γ μ W σ' - criticalM2 m n W σ' -
    Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g')) / (2 * criticalAlpha m n W)

theorem criticalSlopeMinus_def (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) :
    criticalSlopeMinus m n ρ γ μ W σ' σ'' g' =
      (criticalM1 m n γ μ W σ' - criticalM2 m n W σ' -
        Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g')) /
        (2 * criticalAlpha m n W) := rfl

/-- Ordering `criticalSlopePlus ≤ criticalSlopeMinus` for `m > 0`, `-2 < n ≤ 0`, physical `W`. -/
theorem criticalSlopePlus_le_criticalSlopeMinus {m n ρ γ μ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hphys : IsPhysicalState W)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) :
    criticalSlopePlus m n ρ γ μ W σ' σ'' g' ≤ criticalSlopeMinus m n ρ γ μ W σ' σ'' g' := by
  have hα : 2 * criticalAlpha m n W < 0 := by linarith [criticalAlpha_neg hm hn_lo hn_hi hphys]
  have hs := Real.sqrt_nonneg (criticalDiscriminant m n ρ γ μ W σ' σ'' g')
  rw [criticalSlopePlus_def, criticalSlopeMinus_def]
  exact div_le_div_of_nonpos_of_le hα.le (by linarith)

/-- Strict root ordering `criticalSlopePlus < criticalSlopeMinus` when `0 < Δ`. -/
theorem criticalSlopePlus_lt_criticalSlopeMinus {m n ρ γ μ : ℝ} {W : Fin 5 → ℝ}
    {σ' σ'' : Fin 3 → ℝ} {g' : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hphys : IsPhysicalState W)
    (hdisc : 0 < criticalDiscriminant m n ρ γ μ W σ' σ'' g') :
    criticalSlopePlus m n ρ γ μ W σ' σ'' g' < criticalSlopeMinus m n ρ γ μ W σ' σ'' g' := by
  have hα := criticalAlpha_neg hm hn_lo hn_hi hphys
  have hdiff : criticalSlopeMinus m n ρ γ μ W σ' σ'' g' -
      criticalSlopePlus m n ρ γ μ W σ' σ'' g' =
      Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g') / (-criticalAlpha m n W) := by
    rw [criticalSlopeMinus_def, criticalSlopePlus_def]
    field_simp [hα.ne]; ring
  have hpos := div_pos (Real.sqrt_pos.mpr hdisc) (neg_pos.mpr hα)
  linarith

/-- Exact root characterization for `s^2 * α + s * (M₂ - M₁) - E = 0` when `0 ≤ Δ`. -/
theorem critical_quadratic_eq_zero_iff {m n ρ γ μ : ℝ} {W : Fin 5 → ℝ}
    {σ' σ'' : Fin 3 → ℝ} {g' : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hphys : IsPhysicalState W)
    (hdisc : 0 ≤ criticalDiscriminant m n ρ γ μ W σ' σ'' g') (s : ℝ) :
    s ^ 2 * criticalAlpha m n W +
        s * (criticalM2 m n W σ' - criticalM1 m n γ μ W σ') -
        criticalE m n ρ W σ' σ'' g' = 0 ↔
      s = criticalSlopePlus m n ρ γ μ W σ' σ'' g' ∨
        s = criticalSlopeMinus m n ρ γ μ W σ' σ'' g' := by
  have hα : criticalAlpha m n W ≠ 0 := criticalAlpha_ne_zero hm hn_lo hn_hi hphys
  have hrew : s ^ 2 * criticalAlpha m n W +
      s * (criticalM2 m n W σ' - criticalM1 m n γ μ W σ') -
      criticalE m n ρ W σ' σ'' g' =
      criticalAlpha m n W * (s * s) +
        (criticalM2 m n W σ' - criticalM1 m n γ μ W σ') * s +
        (-criticalE m n ρ W σ' σ'' g') := by ring
  have hd : discrim (criticalAlpha m n W)
      (criticalM2 m n W σ' - criticalM1 m n γ μ W σ') (-criticalE m n ρ W σ' σ'' g') =
      Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g') *
        Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g') := by
    rw [Real.mul_self_sqrt hdisc, discrim, criticalDiscriminant_def]; ring
  rw [hrew, quadratic_eq_zero_iff hα hd, criticalSlopePlus_def, criticalSlopeMinus_def, neg_sub]

/-- When `criticalE < 0`, `0 < Δ` and the roots have opposite signs:
`criticalSlopePlus < 0 < criticalSlopeMinus`. -/
theorem criticalSlopePlus_neg_and_criticalSlopeMinus_pos_of_criticalE_neg
    {m n ρ γ μ : ℝ} {W : Fin 5 → ℝ} {σ' σ'' : Fin 3 → ℝ} {g' : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hphys : IsPhysicalState W)
    (hE : criticalE m n ρ W σ' σ'' g' < 0) :
    0 < criticalDiscriminant m n ρ γ μ W σ' σ'' g' ∧
      criticalSlopePlus m n ρ γ μ W σ' σ'' g' < 0 ∧
      0 < criticalSlopeMinus m n ρ γ μ W σ' σ'' g' := by
  have hα : criticalAlpha m n W < 0 := criticalAlpha_neg hm hn_lo hn_hi hphys
  have h4αE : 0 < 4 * criticalAlpha m n W * criticalE m n ρ W σ' σ'' g' := by nlinarith
  have hdisc : 0 < criticalDiscriminant m n ρ γ μ W σ' σ'' g' := by
    rw [criticalDiscriminant_def]; positivity
  have hgt_abs : |criticalM1 m n γ μ W σ' - criticalM2 m n W σ'| <
      Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g') := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [criticalDiscriminant_def]
    nlinarith [show (criticalM1 m n γ μ W σ' - criticalM2 m n W σ') ^ 2 =
      (criticalM2 m n W σ' - criticalM1 m n γ μ W σ') ^ 2 from by ring]
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hgt_abs
  have h2α : 2 * criticalAlpha m n W < 0 := by linarith
  exact ⟨hdisc, criticalSlopePlus_def m n ρ γ μ W σ' σ'' g' ▸ div_neg_of_pos_of_neg (by linarith)
    h2α, criticalSlopeMinus_def m n ρ γ μ W σ' σ'' g' ▸ div_pos_of_neg_of_neg (by linarith) h2α⟩

/-- Literal plus-branch expression `(M₂ - M₁ + sqrt((M₂ - M₁)^2 + 4 * α * E)) / (2 * α)` as
printed without the leading minus sign on `M₂ - M₁`. -/
noncomputable def literalCriticalSlopePlus (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) : ℝ :=
  (criticalM2 m n W σ' - criticalM1 m n γ μ W σ' +
    Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g')) / (2 * criticalAlpha m n W)

theorem literalCriticalSlopePlus_def (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) :
    literalCriticalSlopePlus m n ρ γ μ W σ' σ'' g' =
      (criticalM2 m n W σ' - criticalM1 m n γ μ W σ' +
        Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g')) /
        (2 * criticalAlpha m n W) := rfl

/-- Literal minus-branch expression `(M₂ - M₁ - sqrt((M₂ - M₁)^2 + 4 * α * E)) / (2 * α)` as
printed without the leading minus sign on `M₂ - M₁`. -/
noncomputable def literalCriticalSlopeMinus (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) : ℝ :=
  (criticalM2 m n W σ' - criticalM1 m n γ μ W σ' -
    Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g')) / (2 * criticalAlpha m n W)

theorem literalCriticalSlopeMinus_def (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) :
    literalCriticalSlopeMinus m n ρ γ μ W σ' σ'' g' =
      (criticalM2 m n W σ' - criticalM1 m n γ μ W σ' -
        Real.sqrt (criticalDiscriminant m n ρ γ μ W σ' σ'' g')) /
        (2 * criticalAlpha m n W) := rfl

/-- Physical critical vein state (`m = 10`, `n = -3/2`, `ρ = 1050`, `γ = 8`, `μ = 0.0045`) with
strictly positive discriminant for which neither `literalCriticalSlopePlus` nor
`literalCriticalSlopeMinus` solves `s^2 * α + s * (M₂ - M₁) - E = 0`. -/
theorem literalCriticalSlope_vein_counterexample :
    let c_c := waveSpeed 10 (-3 / 2) 1050 ![1, 0, 100, 1, 0]
    let W : Fin 5 → ℝ := ![1, c_c, 100, 1, 0]
    let σ' : Fin 3 → ℝ := ![0, 0, -(8 * Real.pi * 0.0045 * c_c)]
    let σ'' : Fin 3 → ℝ := ![0, 0, -1]
    IsPhysicalState W ∧ IsCritical 10 (-3 / 2) 1050 W ∧
      criticalResidual 10 (-3 / 2) 1050 8 0.0045 W σ' 0 = 0 ∧
      0 < criticalDiscriminant 10 (-3 / 2) 1050 8 0.0045 W σ' σ'' 0 ∧
      (literalCriticalSlopePlus 10 (-3 / 2) 1050 8 0.0045 W σ' σ'' 0) ^ 2 *
          criticalAlpha 10 (-3 / 2) W +
        literalCriticalSlopePlus 10 (-3 / 2) 1050 8 0.0045 W σ' σ'' 0 *
          (criticalM2 10 (-3 / 2) W σ' - criticalM1 10 (-3 / 2) 8 0.0045 W σ') -
        criticalE 10 (-3 / 2) 1050 W σ' σ'' 0 ≠ 0 ∧
      (literalCriticalSlopeMinus 10 (-3 / 2) 1050 8 0.0045 W σ' σ'' 0) ^ 2 *
          criticalAlpha 10 (-3 / 2) W +
        literalCriticalSlopeMinus 10 (-3 / 2) 1050 8 0.0045 W σ' σ'' 0 *
          (criticalM2 10 (-3 / 2) W σ' - criticalM1 10 (-3 / 2) 8 0.0045 W σ') -
        criticalE 10 (-3 / 2) 1050 W σ' σ'' 0 ≠ 0 := by
  intro c_c W σ' σ''
  have hphys0 : IsPhysicalState (![1, 0, 100, 1, 0] : Fin 5 → ℝ) := by
    rw [isPhysicalState_iff]; norm_num
  have hphys : IsPhysicalState W := by rw [isPhysicalState_iff]; simp [W]
  have hcc_pos : 0 < c_c :=
    waveSpeed_pos (m := 10) (n := -3 / 2) (ρ := 1050) (by norm_num) (by norm_num)
      (by norm_num) hphys0
  have hw_eq : waveSpeed 10 (-3 / 2) 1050 W = c_c := by
    simp only [waveSpeed_def, W, c_c, Matrix.cons_val_zero, Matrix.cons_val]
  have hcrit : IsCritical 10 (-3 / 2) 1050 W := by
    rw [isCritical_iff, hw_eq]
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, div_one, abs_of_pos hcc_pos]
  have hres : criticalResidual 10 (-3 / 2) 1050 8 0.0045 W σ' 0 = 0 := by
    rw [criticalResidual_def, frictionForce_def]
    simp only [W, σ', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hE : criticalE 10 (-3 / 2) 1050 W σ' σ'' 0 = -1 := by
    rw [criticalE_def]
    simp only [W, σ', σ'', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  obtain ⟨hdisc, _, _⟩ := criticalSlopePlus_neg_and_criticalSlopeMinus_pos_of_criticalE_neg
    (m := 10) (n := -3 / 2) (ρ := 1050) (γ := 8) (μ := 0.0045)
    (σ' := σ') (σ'' := σ'') (g' := 0)
    (by norm_num) (by norm_num) (by norm_num) hphys (by linarith)
  have hα : criticalAlpha 10 (-3 / 2) W ≠ 0 :=
    criticalAlpha_ne_zero (by norm_num) (by norm_num) (by norm_num) hphys
  have hb_pos : 0 < criticalM2 10 (-3 / 2) W σ' - criticalM1 10 (-3 / 2) 8 0.0045 W σ' := by
    rw [criticalM2_def, criticalM1_def, frictionForce_def]
    simp only [W, σ', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [mul_pos Real.pi_pos hcc_pos]
  set α := criticalAlpha 10 (-3 / 2) W
  set M1 := criticalM1 10 (-3 / 2) 8 0.0045 W σ'
  set M2 := criticalM2 10 (-3 / 2) W σ'
  set E := criticalE 10 (-3 / 2) 1050 W σ' σ'' 0
  set Δ := criticalDiscriminant 10 (-3 / 2) 1050 8 0.0045 W σ' σ'' 0
  have hd_def : Δ = (M2 - M1) ^ 2 + 4 * α * E :=
    criticalDiscriminant_def 10 (-3 / 2) 1050 8 0.0045 W σ' σ'' 0
  have hd_sq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hdisc.le
  have hlit : ∀ s : ℝ, s ^ 2 * α - s * (M2 - M1) - E = 0 → s ^ 2 * α + s * (M2 - M1) - E ≠ 0 := by
    intro s hs hzero
    have h2bs : 2 * (M2 - M1) * s = 0 := by linear_combination hzero - hs
    have hs0 : s = 0 := (mul_eq_zero.mp h2bs).resolve_left (by linarith)
    rw [hs0] at hzero; linarith [hE]
  refine ⟨hphys, hcrit, hres, hdisc, hlit _ ?_, hlit _ ?_⟩
  · rw [literalCriticalSlopePlus_def]; change ((M2 - M1 + Real.sqrt Δ) / (2 * α)) ^ 2 * α -
      ((M2 - M1 + Real.sqrt Δ) / (2 * α)) * (M2 - M1) - E = 0
    have h1 : (M2 - M1 + Real.sqrt Δ) ^ 2 = (M2 - M1) ^ 2 + 2 * (M2 - M1) * Real.sqrt Δ + Δ := by
      calc (M2 - M1 + Real.sqrt Δ) ^ 2
          = (M2 - M1) ^ 2 + 2 * (M2 - M1) * Real.sqrt Δ + Real.sqrt Δ ^ 2 := by ring
        _ = (M2 - M1) ^ 2 + 2 * (M2 - M1) * Real.sqrt Δ + Δ := by rw [hd_sq]
    have h2 : ((M2 - M1 + Real.sqrt Δ) / (2 * α)) ^ 2 * α -
        ((M2 - M1 + Real.sqrt Δ) / (2 * α)) * (M2 - M1) - E =
        ((M2 - M1 + Real.sqrt Δ) ^ 2 - 2 * (M2 - M1) * (M2 - M1 + Real.sqrt Δ) -
          4 * α * E) / (4 * α) := by field_simp [hα]; ring
    have h0 : ((M2 - M1) ^ 2 + 2 * (M2 - M1) * Real.sqrt Δ + ((M2 - M1) ^ 2 + 4 * α * E) -
        2 * (M2 - M1) * (M2 - M1 + Real.sqrt Δ) - 4 * α * E) / (4 * α) = 0 := by
      have hnum : (M2 - M1) ^ 2 + 2 * (M2 - M1) * Real.sqrt Δ + ((M2 - M1) ^ 2 + 4 * α * E) -
          2 * (M2 - M1) * (M2 - M1 + Real.sqrt Δ) - 4 * α * E = 0 := by ring
      rw [hnum, zero_div]
    rw [h2, h1, hd_def]
    exact h0
  · rw [literalCriticalSlopeMinus_def]; change ((M2 - M1 - Real.sqrt Δ) / (2 * α)) ^ 2 * α -
      ((M2 - M1 - Real.sqrt Δ) / (2 * α)) * (M2 - M1) - E = 0
    have h1 : (M2 - M1 - Real.sqrt Δ) ^ 2 = (M2 - M1) ^ 2 - 2 * (M2 - M1) * Real.sqrt Δ + Δ := by
      calc (M2 - M1 - Real.sqrt Δ) ^ 2
          = (M2 - M1) ^ 2 - 2 * (M2 - M1) * Real.sqrt Δ + Real.sqrt Δ ^ 2 := by ring
        _ = (M2 - M1) ^ 2 - 2 * (M2 - M1) * Real.sqrt Δ + Δ := by rw [hd_sq]
    have h2 : ((M2 - M1 - Real.sqrt Δ) / (2 * α)) ^ 2 * α -
        ((M2 - M1 - Real.sqrt Δ) / (2 * α)) * (M2 - M1) - E =
        ((M2 - M1 - Real.sqrt Δ) ^ 2 - 2 * (M2 - M1) * (M2 - M1 - Real.sqrt Δ) -
          4 * α * E) / (4 * α) := by field_simp [hα]; ring
    have h0 : ((M2 - M1) ^ 2 - 2 * (M2 - M1) * Real.sqrt Δ + ((M2 - M1) ^ 2 + 4 * α * E) -
        2 * (M2 - M1) * (M2 - M1 - Real.sqrt Δ) - 4 * α * E) / (4 * α) = 0 := by
      have hnum : (M2 - M1) ^ 2 - 2 * (M2 - M1) * Real.sqrt Δ + ((M2 - M1) ^ 2 + 4 * α * E) -
          2 * (M2 - M1) * (M2 - M1 - Real.sqrt Δ) - 4 * α * E = 0 := by ring
      rw [hnum, zero_div]
    rw [h2, h1, hd_def]
    exact h0

/-! ### 3. Calculus Derivation of the Critical-Slope Quadratic Equation -/

/-- Exact spatial derivative of `stationaryDen` along `(A(x), q₀, σ(x))` at a critical point
`x_c`: `d/dx (stationaryDen)|_{x_c} = -(A' * α + M₂)`. -/
theorem hasDerivAt_stationaryDen_at_critical {m n ρ q₀ x_c A' : ℝ}
    {A : ℝ → ℝ} {σ : ℝ → Fin 3 → ℝ} {σ' : Fin 3 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ)
    (hphys : IsPhysicalState (extendState ![A x_c, q₀] (σ x_c)))
    (hA : HasDerivAt A A' x_c) (hσ : HasDerivAt σ σ' x_c)
    (hcrit : IsCritical m n ρ (extendState ![A x_c, q₀] (σ x_c))) :
    HasDerivAt (fun x ↦ stationaryDen m n ρ σ q₀ x (A x))
      (-(A' * criticalAlpha m n (extendState ![A x_c, q₀] (σ x_c)) +
        criticalM2 m n (extendState ![A x_c, q₀] (σ x_c)) σ')) x_c := by
  have hA_pos : 0 < A x_c := hphys.1
  have hA₀_pos : 0 < σ x_c 1 := hphys.2.2
  have hσ0 := (hasDerivAt_pi.mp hσ) 0
  have hσ1 := (hasDerivAt_pi.mp hσ) 1
  have hu : HasDerivAt (fun x ↦ q₀ / A x) ((0 * A x_c - q₀ * A') / A x_c ^ 2) x_c :=
    (hasDerivAt_const x_c q₀).fun_div hA hA_pos.ne'
  have hterm1 := (hu.fun_pow 2).const_mul (-ρ)
  have ha := hA.fun_div hσ1 hA₀_pos.ne'
  have hφ' : HasDerivAt (fun x ↦ tubeLawDeriv m n (A x / σ x 1))
      (tubeLawSecondDeriv m n (A x_c / σ x_c 1) *
        ((A' * σ x_c 1 - A x_c * σ' 1) / σ x_c 1 ^ 2)) x_c := by
    simpa [Function.comp_def] using
      (hasDerivAt_tubeLawDeriv (m := m) (n := n) (div_pos hA_pos hA₀_pos)).comp x_c ha
  have hsum := hterm1.fun_add ((hσ0.fun_mul ha).fun_mul hφ')
  have hsq : ρ * q₀ ^ 2 =
      σ x_c 0 * A x_c ^ 2 * (A x_c / σ x_c 1) * tubeLawDeriv m n (A x_c / σ x_c 1) := by
    have hc := (isCritical_iff_sq_eq hm hn hρ hphys).mp hcrit
    simp only [extendState_zero, extendState_one, extendState_two, extendState_three,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc' : ρ * (q₀ / A x_c) ^ 2 =
        σ x_c 0 * (A x_c / σ x_c 1) * tubeLawDeriv m n (A x_c / σ x_c 1) := by
      rw [hc]; field_simp [hρ.ne']
    field_simp [hA_pos.ne'] at hc' ⊢
    linear_combination hc'
  convert hsum using 1
  · funext x; rw [stationaryDen_def]
  · rw [criticalAlpha_def, criticalM2_def]
    simp only [extendState_zero, extendState_two, extendState_three, Matrix.cons_val_zero,
      Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, zero_mul, zero_sub]
    have hterm1_val : -ρ * (2 * (q₀ / A x_c) * (-(q₀ * A') / A x_c ^ 2)) =
        2 * A' * (σ x_c 0 * (A x_c / σ x_c 1) * tubeLawDeriv m n (A x_c / σ x_c 1)) / A x_c := by
      have h1 : -ρ * (2 * (q₀ / A x_c) * (-(q₀ * A') / A x_c ^ 2)) =
          2 * A' * (ρ * q₀ ^ 2) / A x_c ^ 3 := by ring
      rw [h1, hsq]
      field_simp [hA_pos.ne', hA₀_pos.ne']
    rw [hterm1_val]
    field_simp [hA_pos.ne', hA₀_pos.ne']
    ring

/-- Exact spatial derivative of `stationaryNum` along `(A(x), q₀, σ(x))` at any point `x_c` where
`criticalResidual = 0`: `d/dx (stationaryNum)|_{x_c} = A' * M₁ + E`. -/
theorem hasDerivAt_stationaryNum_at_critical {m n ρ γ μ q₀ x_c A' g' : ℝ}
    {A : ℝ → ℝ} {σ σ' : ℝ → Fin 3 → ℝ} {σ'' : Fin 3 → ℝ} {g : ℝ → ℝ}
    (hρ : 0 < ρ) (hphys : IsPhysicalState (extendState ![A x_c, q₀] (σ x_c)))
    (hA : HasDerivAt A A' x_c) (hσ : HasDerivAt σ (σ' x_c) x_c)
    (hσ' : HasDerivAt σ' σ'' x_c) (hg : HasDerivAt g g' x_c)
    (hres : criticalResidual m n ρ γ μ (extendState ![A x_c, q₀] (σ x_c)) (σ' x_c) (g x_c) = 0) :
    HasDerivAt (fun x ↦ stationaryNum m n ρ γ μ σ σ' g q₀ x (A x))
      (A' * criticalM1 m n γ μ (extendState ![A x_c, q₀] (σ x_c)) (σ' x_c) +
        criticalE m n ρ (extendState ![A x_c, q₀] (σ x_c)) (σ' x_c) σ'' g') x_c := by
  have hA_pos : 0 < A x_c := hphys.1
  have hA₀_pos : 0 < σ x_c 1 := hphys.2.2
  have ha : HasDerivAt (fun x ↦ A x / σ x 1)
      ((A' * σ x_c 1 - A x_c * σ' x_c 1) / σ x_c 1 ^ 2) x_c :=
    hA.fun_div ((hasDerivAt_pi.mp hσ) 1) hA₀_pos.ne'
  have hφ : HasDerivAt (fun x ↦ tubeLaw m n (A x / σ x 1))
      (tubeLawDeriv m n (A x_c / σ x_c 1) *
        ((A' * σ x_c 1 - A x_c * σ' x_c 1) / σ x_c 1 ^ 2)) x_c := by
    simpa [Function.comp_def] using
      (hasDerivAt_tubeLaw (m := m) (n := n) (div_pos hA_pos hA₀_pos)).comp x_c ha
  have hφ' : HasDerivAt (fun x ↦ tubeLawDeriv m n (A x / σ x 1))
      (tubeLawSecondDeriv m n (A x_c / σ x_c 1) *
        ((A' * σ x_c 1 - A x_c * σ' x_c 1) / σ x_c 1 ^ 2)) x_c := by
    simpa [Function.comp_def] using
      (hasDerivAt_tubeLawDeriv (m := m) (n := n) (div_pos hA_pos hA₀_pos)).comp x_c ha
  have ht1 := (hA.fun_mul hφ).fun_mul ((hasDerivAt_pi.mp hσ') 0)
  have ht2 := ((((hasDerivAt_pi.mp hσ) 0).fun_mul (ha.fun_pow 2)).fun_mul hφ').fun_mul
    ((hasDerivAt_pi.mp hσ') 1)
  have ht3 := hA.fun_mul ((hasDerivAt_pi.mp hσ') 2)
  have ht4 := ((hasDerivAt_const x_c q₀).fun_div hA hA_pos.ne').const_mul (γ * Real.pi * μ)
  have ht5 := (hg.const_mul ρ).fun_mul hA
  have hcomb := (((ht1.fun_sub ht2).fun_add ht3).fun_add ht4).fun_sub ht5
  have hnum0 : A x_c * tubeLaw m n (A x_c / σ x_c 1) * σ' x_c 0 -
      σ x_c 0 * (A x_c / σ x_c 1) ^ 2 * tubeLawDeriv m n (A x_c / σ x_c 1) * σ' x_c 1 +
      A x_c * σ' x_c 2 + γ * Real.pi * μ * (q₀ / A x_c) - ρ * g x_c * A x_c = 0 := by
    have h0 := (stationaryNum_eq_zero_iff_criticalResidual_eq_zero hρ.ne' σ σ' g q₀ x_c (A x_c)).mpr
      hres
    rwa [stationaryNum_def] at h0
  convert hcomb using 1
  · funext x; rw [stationaryNum_def]
  · rw [criticalM1_def, criticalE_def, frictionForce_def]
    simp only [extendState_zero, extendState_one, extendState_two, extendState_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat,
      zero_mul, zero_sub]
    field_simp [hA_pos.ne', hA₀_pos.ne'] at hnum0 ⊢
    linear_combination -A' * σ x_c 1 ^ 2 * hnum0

private lemma tendsto_neg_div_of_hasDerivAt_zero {f d : ℝ → ℝ} {f' d' x_c : ℝ}
    (hf : HasDerivAt f f' x_c) (hd : HasDerivAt d d' x_c)
    (hf0 : f x_c = 0) (hd0 : d x_c = 0) (hd' : d' ≠ 0) :
    Tendsto (fun x ↦ -f x / d x) (nhdsWithin x_c {x_c}ᶜ) (nhds (-f' / d')) := by
  have hquot : Tendsto (fun x ↦ (-slope f x_c x) / slope d x_c x)
      (nhdsWithin x_c {x_c}ᶜ) (nhds (-f' / d')) :=
    ((hasDerivAt_iff_tendsto_slope.mp hf).neg).div (hasDerivAt_iff_tendsto_slope.mp hd) hd'
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hsub : x - x_c ≠ 0 := sub_ne_zero.mpr hx
  change (-slope f x_c x) / slope d x_c x = -f x / d x
  rw [slope_def_field, slope_def_field, hf0, hd0, sub_zero, sub_zero, ← neg_div,
    div_eq_mul_inv (-f x), div_eq_mul_inv (d x), mul_div_mul_right _ _ (inv_ne_zero hsub)]

/-- Critical-slope theorem for smooth (`C^2`) stationary solutions: if `(A(x), q₀)` satisfies the
cleared stationary ODE near `x_c` and reaches a physical critical state at `x_c` (`m > 0`,
`-2 < n ≤ 0`, `ρ > 0`), then `deriv A x_c` solves `s^2 * α + s * (M₂ - M₁) - E = 0`, satisfies
both `s = (s * M₁ + E) / (s * α + M₂)` and L'Hôpital's limit `G(x, A(x)) → deriv A x_c` whenever
`deriv A x_c * α + M₂ ≠ 0`, and yields `0 ≤ Δ` with `deriv A x_c ∈ {criticalSlopePlus,
criticalSlopeMinus}`. -/
theorem critical_slope_quadratic_of_stationary {m n ρ γ μ q₀ x_c A'' g' : ℝ}
    {A : ℝ → ℝ} {σ σ' : ℝ → Fin 3 → ℝ} {σ'' : Fin 3 → ℝ} {g : ℝ → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hA : DifferentiableAt ℝ A x_c) (hA'' : HasDerivAt (deriv A) A'' x_c)
    (hσ : HasDerivAt σ (σ' x_c) x_c) (hσ' : HasDerivAt σ' σ'' x_c) (hg : HasDerivAt g g' x_c)
    (hphys : IsPhysicalState (extendState ![A x_c, q₀] (σ x_c)))
    (hcrit : IsCritical m n ρ (extendState ![A x_c, q₀] (σ x_c)))
    (hstat : ∀ᶠ x in nhds x_c,
      stationaryDen m n ρ σ q₀ x (A x) * deriv A x +
        stationaryNum m n ρ γ μ σ σ' g q₀ x (A x) = 0) :
    let W := extendState ![A x_c, q₀] (σ x_c)
    (deriv A x_c) ^ 2 * criticalAlpha m n W +
        deriv A x_c * (criticalM2 m n W (σ' x_c) - criticalM1 m n γ μ W (σ' x_c)) -
        criticalE m n ρ W (σ' x_c) σ'' g' = 0 ∧
      (deriv A x_c * criticalAlpha m n W + criticalM2 m n W (σ' x_c) ≠ 0 →
        deriv A x_c =
          (deriv A x_c * criticalM1 m n γ μ W (σ' x_c) + criticalE m n ρ W (σ' x_c) σ'' g') /
            (deriv A x_c * criticalAlpha m n W + criticalM2 m n W (σ' x_c)) ∧
        Tendsto (fun x ↦ stationarySlopeG m n ρ γ μ σ σ' g q₀ x (A x))
          (nhdsWithin x_c {x_c}ᶜ) (nhds (deriv A x_c))) ∧
      0 ≤ criticalDiscriminant m n ρ γ μ W (σ' x_c) σ'' g' ∧
      (deriv A x_c = criticalSlopePlus m n ρ γ μ W (σ' x_c) σ'' g' ∨
        deriv A x_c = criticalSlopeMinus m n ρ γ μ W (σ' x_c) σ'' g') := by
  intro W
  have hden0 : stationaryDen m n ρ σ q₀ x_c (A x_c) = 0 :=
    (stationaryDen_eq_zero_iff_isCritical hm hn_hi hρ hphys).mpr hcrit
  have hnum0 : stationaryNum m n ρ γ μ σ σ' g q₀ x_c (A x_c) = 0 := by
    have hxc := hstat.self_of_nhds; rw [hden0, zero_mul, zero_add] at hxc; exact hxc
  have hres :=
    (stationaryNum_eq_zero_iff_criticalResidual_eq_zero hρ.ne' σ σ' g q₀ x_c (A x_c)).mp hnum0
  have hd_den := hasDerivAt_stationaryDen_at_critical hm hn_hi hρ hphys hA.hasDerivAt hσ hcrit
  have hd_num := hasDerivAt_stationaryNum_at_critical hρ hphys hA.hasDerivAt hσ hσ' hg hres
  have hlin := ((hd_den.fun_mul hA'').fun_add hd_num).unique
    ((hasDerivAt_const x_c (0 : ℝ)).congr_of_eventuallyEq hstat)
  rw [hden0, zero_mul, add_zero] at hlin
  have hquad : (deriv A x_c) ^ 2 * criticalAlpha m n W +
      deriv A x_c * (criticalM2 m n W (σ' x_c) - criticalM1 m n γ μ W (σ' x_c)) -
      criticalE m n ρ W (σ' x_c) σ'' g' = 0 := by linear_combination -hlin
  have hdisc_nn : 0 ≤ criticalDiscriminant m n ρ γ μ W (σ' x_c) σ'' g' := by
    have hsq : criticalDiscriminant m n ρ γ μ W (σ' x_c) σ'' g' =
        (2 * criticalAlpha m n W * deriv A x_c +
          (criticalM2 m n W (σ' x_c) - criticalM1 m n γ μ W (σ' x_c))) ^ 2 := by
      rw [criticalDiscriminant_def]; linear_combination -4 * criticalAlpha m n W * hquad
    rw [hsq]; exact sq_nonneg _
  refine ⟨hquad, fun hden' ↦ ?_, hdisc_nn,
    (critical_quadratic_eq_zero_iff hm hn_lo hn_hi hphys hdisc_nn (deriv A x_c)).mp hquad⟩
  have hrat : deriv A x_c =
      (deriv A x_c * criticalM1 m n γ μ W (σ' x_c) + criticalE m n ρ W (σ' x_c) σ'' g') /
        (deriv A x_c * criticalAlpha m n W + criticalM2 m n W (σ' x_c)) := by
    rw [eq_div_iff hden']; linear_combination -hlin
  have hlim := tendsto_neg_div_of_hasDerivAt_zero hd_num hd_den hnum0 hden0 (neg_ne_zero.mpr hden')
  rw [neg_div_neg_eq, ← hrat] at hlim
  exact ⟨hrat, hlim.congr fun x ↦
    (stationarySlopeG_eq_neg_stationaryNum_div_stationaryDen m n ρ γ μ σ σ' g q₀ x (A x)).symm⟩

/-- When `A'(x_c) * α + M₂ ≠ 0`, the critical point `x_c` is isolated. -/
theorem eventually_not_isCritical_of_stationary {m n ρ q₀ x_c A' : ℝ}
    {A : ℝ → ℝ} {σ : ℝ → Fin 3 → ℝ} {σ' : Fin 3 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ)
    (hphys_nhds : ∀ᶠ x in nhds x_c, IsPhysicalState (extendState ![A x, q₀] (σ x)))
    (hA : HasDerivAt A A' x_c) (hσ : HasDerivAt σ σ' x_c)
    (hcrit : IsCritical m n ρ (extendState ![A x_c, q₀] (σ x_c)))
    (hden' : A' * criticalAlpha m n (extendState ![A x_c, q₀] (σ x_c)) +
      criticalM2 m n (extendState ![A x_c, q₀] (σ x_c)) σ' ≠ 0) :
    ∀ᶠ x in nhdsWithin x_c {x_c}ᶜ, ¬ IsCritical m n ρ (extendState ![A x, q₀] (σ x)) := by
  have hphys := hphys_nhds.self_of_nhds
  have hden0 := (stationaryDen_eq_zero_iff_isCritical hm hn hρ hphys).mpr hcrit
  have hsl := hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_stationaryDen_at_critical hm hn hρ hphys hA hσ hcrit)
  filter_upwards [hsl.eventually (eventually_ne_nhds (neg_ne_zero.mpr hden')),
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id hphys_nhds] with x hx hpx hcx
  exact hx (by simp [slope_def_field, hden0,
    (stationaryDen_eq_zero_iff_isCritical hm hn hρ hpx).mpr hcx])

/-- Transcritical regime transition across `x_c`: if `0 < A'(x_c) * α + M₂`, the flow transitions
from subcritical on `Set.Iio x_c` to supercritical on `Set.Ioi x_c`. -/
theorem stationary_transcritical_transition {m n ρ q₀ x_c A' : ℝ}
    {A : ℝ → ℝ} {σ : ℝ → Fin 3 → ℝ} {σ' : Fin 3 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ)
    (hphys_nhds : ∀ᶠ x in nhds x_c, IsPhysicalState (extendState ![A x, q₀] (σ x)))
    (hA : HasDerivAt A A' x_c) (hσ : HasDerivAt σ σ' x_c)
    (hcrit : IsCritical m n ρ (extendState ![A x_c, q₀] (σ x_c)))
    (hpos : 0 < A' * criticalAlpha m n (extendState ![A x_c, q₀] (σ x_c)) +
      criticalM2 m n (extendState ![A x_c, q₀] (σ x_c)) σ') :
    (∀ᶠ x in nhdsWithin x_c (Set.Iio x_c), IsSubcritical m n ρ (extendState ![A x, q₀] (σ x))) ∧
      (∀ᶠ x in nhdsWithin x_c (Set.Ioi x_c),
        IsSupercritical m n ρ (extendState ![A x, q₀] (σ x))) := by
  have hphys := hphys_nhds.self_of_nhds
  have hden0 := (stationaryDen_eq_zero_iff_isCritical hm hn hρ hphys).mpr hcrit
  obtain ⟨hsl_lt, hsl_gt⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp
    (hasDerivAt_stationaryDen_at_critical hm hn hρ hphys hA hσ hcrit)
  have hneg : -(A' * criticalAlpha m n (extendState ![A x_c, q₀] (σ x_c)) +
      criticalM2 m n (extendState ![A x_c, q₀] (σ x_c)) σ') < 0 := by linarith
  refine ⟨?_, ?_⟩
  · filter_upwards [hsl_lt.eventually (eventually_lt_nhds hneg), self_mem_nhdsWithin,
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id hphys_nhds] with x hx hlt hpx
    rw [← stationaryDen_pos_iff_isSubcritical hm hn hρ hpx]
    simp only [slope_def_field, hden0, sub_zero] at hx
    exact ((div_neg_iff.mp hx).resolve_right fun ⟨_, h⟩ ↦ by linarith [sub_neg.mpr hlt]).1
  · filter_upwards [hsl_gt.eventually (eventually_lt_nhds hneg), self_mem_nhdsWithin,
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id hphys_nhds] with x hx hgt hpx
    rw [← stationaryDen_neg_iff_isSupercritical hm hn hρ hpx]
    simp only [slope_def_field, hden0, sub_zero] at hx
    exact ((div_neg_iff.mp hx).resolve_left fun ⟨_, h⟩ ↦ by linarith [sub_pos.mpr hgt]).1

/-! ### 4. Algorithmic Transcritical Reconstruction and Test 5 Witness -/

/-- Numerical near-criticality detector `|(|u| / c) - 1| < ε` for threshold `ε` at state `W`. -/
noncomputable def IsNearCriticalState (m n ρ ε : ℝ) (W : Fin 5 → ℝ) : Prop :=
  |(|W 1 / W 0| / waveSpeed m n ρ W) - 1| < ε

theorem isNearCriticalState_def (m n ρ ε : ℝ) (W : Fin 5 → ℝ) :
    IsNearCriticalState m n ρ ε W ↔ |(|W 1 / W 0| / waveSpeed m n ρ W) - 1| < ε := Iff.rfl

@[simp, grind =] theorem isNearCriticalState_iff (m n ρ ε : ℝ) (W : Fin 5 → ℝ) :
    IsNearCriticalState m n ρ ε W ↔ |(|W 1 / W 0| / waveSpeed m n ρ W) - 1| < ε := Iff.rfl

/-- Every exact critical physical state satisfies `IsNearCriticalState` for every `ε > 0`. -/
theorem IsCritical.isNearCriticalState {m n ρ ε : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hε : 0 < ε)
    (hphys : IsPhysicalState W) (hcrit : IsCritical m n ρ W) :
    IsNearCriticalState m n ρ ε W := by
  have hc := waveSpeed_pos hm hn hρ hphys
  rwa [isNearCriticalState_iff, (isCritical_iff m n ρ W).mp hcrit, div_self hc.ne', sub_self,
    abs_zero]

/-- Exact criticality is equivalent to passing `IsNearCriticalState` for every `ε > 0`. -/
theorem isCritical_iff_forall_isNearCriticalState {m n ρ : ℝ} {W : Fin 5 → ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hphys : IsPhysicalState W) :
    IsCritical m n ρ W ↔ ∀ ε > 0, IsNearCriticalState m n ρ ε W := by
  refine ⟨fun hc ε hε ↦ hc.isNearCriticalState hm hn hρ hε hphys, fun h ↦ ?_⟩
  have hc := waveSpeed_pos hm hn hρ hphys
  rw [isCritical_iff]
  by_contra hne
  have hd : |W 1 / W 0| / waveSpeed m n ρ W - 1 ≠ 0 := fun h0 ↦
    hne (((div_eq_iff hc.ne').mp (sub_eq_zero.mp h0)).trans (one_mul _))
  exact lt_irrefl _ (h _ (abs_pos.mpr hd))

/-- Transcritical reconstruction slope selector: chooses `criticalSlopePlus` when `A_next ≤ A_prev`
(non-increasing across the cell) and `criticalSlopeMinus` when `A_prev < A_next`. -/
noncomputable def criticalTranscriticalSlope (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' A_prev A_next : ℝ) : ℝ :=
  if A_next ≤ A_prev then
    criticalSlopePlus m n ρ γ μ W σ' σ'' g'
  else
    criticalSlopeMinus m n ρ γ μ W σ' σ'' g'

theorem criticalTranscriticalSlope_def (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' A_prev A_next : ℝ) :
    criticalTranscriticalSlope m n ρ γ μ W σ' σ'' g' A_prev A_next =
      if A_next ≤ A_prev then
        criticalSlopePlus m n ρ γ μ W σ' σ'' g'
      else
        criticalSlopeMinus m n ρ γ μ W σ' σ'' g' := rfl

@[simp, grind =] theorem criticalTranscriticalSlope_of_le (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) {A_prev A_next : ℝ} (h : A_next ≤ A_prev) :
    criticalTranscriticalSlope m n ρ γ μ W σ' σ'' g' A_prev A_next =
      criticalSlopePlus m n ρ γ μ W σ' σ'' g' := by
  simp [criticalTranscriticalSlope, h]

@[simp, grind =] theorem criticalTranscriticalSlope_of_lt (m n ρ γ μ : ℝ) (W : Fin 5 → ℝ)
    (σ' σ'' : Fin 3 → ℝ) (g' : ℝ) {A_prev A_next : ℝ} (h : A_prev < A_next) :
    criticalTranscriticalSlope m n ρ γ μ W σ' σ'' g' A_prev A_next =
      criticalSlopeMinus m n ρ γ μ W σ' σ'' g' := by
  simp [criticalTranscriticalSlope, not_le.mpr h]

/-- Local linear transcritical area approximation `A^*_{i_0}(x) = A_{i_0} + D * (x - x_{i_0})`. -/
def criticalLinearApprox (A_i0 D x_i0 x : ℝ) : ℝ := A_i0 + D * (x - x_i0)

theorem criticalLinearApprox_def (A_i0 D x_i0 x : ℝ) :
    criticalLinearApprox A_i0 D x_i0 x = A_i0 + D * (x - x_i0) := rfl

@[simp, grind =] theorem criticalLinearApprox_self (A_i0 D x_i0 : ℝ) :
    criticalLinearApprox A_i0 D x_i0 x_i0 = A_i0 := by simp [criticalLinearApprox]

/-- Exact spatial derivative `D` of `criticalLinearApprox A_i0 D x_i0`. -/
theorem hasDerivAt_criticalLinearApprox (A_i0 D x_i0 x : ℝ) :
    HasDerivAt (criticalLinearApprox A_i0 D x_i0) D x := by
  convert (hasDerivAt_const x A_i0).fun_add
    (((hasDerivAt_id x).sub_const x_i0).const_mul D) using 1
  · funext s; rw [criticalLinearApprox_def]; rfl
  · ring

/-- Whenever `0 ≤ Δ`, `criticalTranscriticalSlope` solves the critical quadratic equation. -/
theorem criticalTranscriticalSlope_quadratic_eq_zero {m n ρ γ μ : ℝ} {W : Fin 5 → ℝ}
    {σ' σ'' : Fin 3 → ℝ} {g' : ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hphys : IsPhysicalState W)
    (hdisc : 0 ≤ criticalDiscriminant m n ρ γ μ W σ' σ'' g') (A_prev A_next : ℝ) :
    (criticalTranscriticalSlope m n ρ γ μ W σ' σ'' g' A_prev A_next) ^ 2 * criticalAlpha m n W +
      criticalTranscriticalSlope m n ρ γ μ W σ' σ'' g' A_prev A_next *
        (criticalM2 m n W σ' - criticalM1 m n γ μ W σ') -
      criticalE m n ρ W σ' σ'' g' = 0 := by
  rw [critical_quadratic_eq_zero_iff hm hn_lo hn_hi hphys hdisc]
  by_cases h : A_next ≤ A_prev
  · exact Or.inl (criticalTranscriticalSlope_of_le m n ρ γ μ W σ' σ'' g' h)
  · exact Or.inr (criticalTranscriticalSlope_of_lt m n ρ γ μ W σ' σ'' g' (not_le.mp h))

/-- Asymptotic exactness of the neighbor-comparison slope selector: when `criticalE < 0`, for any
smooth (`C^2`) stationary solution reaching a critical state at `x_c`, sampling `A(x_c - Δx)` and
`A(x_c + Δx)` for sufficiently small `Δx > 0` recovers `deriv A x_c`. -/
theorem eventually_criticalTranscriticalSlope_eq_deriv {m n ρ γ μ q₀ x_c A'' g' : ℝ}
    {A : ℝ → ℝ} {σ σ' : ℝ → Fin 3 → ℝ} {σ'' : Fin 3 → ℝ} {g : ℝ → ℝ}
    (hm : 0 < m) (hn_lo : -2 < n) (hn_hi : n ≤ 0) (hρ : 0 < ρ)
    (hA : DifferentiableAt ℝ A x_c) (hA'' : HasDerivAt (deriv A) A'' x_c)
    (hσ : HasDerivAt σ (σ' x_c) x_c) (hσ' : HasDerivAt σ' σ'' x_c) (hg : HasDerivAt g g' x_c)
    (hphys : IsPhysicalState (extendState ![A x_c, q₀] (σ x_c)))
    (hcrit : IsCritical m n ρ (extendState ![A x_c, q₀] (σ x_c)))
    (hstat : ∀ᶠ x in nhds x_c,
      stationaryDen m n ρ σ q₀ x (A x) * deriv A x +
        stationaryNum m n ρ γ μ σ σ' g q₀ x (A x) = 0)
    (hE : criticalE m n ρ (extendState ![A x_c, q₀] (σ x_c)) (σ' x_c) σ'' g' < 0) :
    ∀ᶠ Δx in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      criticalTranscriticalSlope m n ρ γ μ (extendState ![A x_c, q₀] (σ x_c))
        (σ' x_c) σ'' g' (A (x_c - Δx)) (A (x_c + Δx)) = deriv A x_c := by
  obtain ⟨_, _, _, hroots⟩ := critical_slope_quadratic_of_stationary hm hn_lo hn_hi hρ hA hA''
    hσ hσ' hg hphys hcrit hstat
  obtain ⟨_, hplus_neg, hminus_pos⟩ :=
    criticalSlopePlus_neg_and_criticalSlopeMinus_pos_of_criticalE_neg hm hn_lo hn_hi hphys hE
  have hdiff : HasDerivAt (fun t ↦ A (x_c + t) - A (x_c - t)) (2 * deriv A x_c) 0 := by
    have hA1 : HasDerivAt A (deriv A x_c) (x_c + (0 : ℝ)) := by simpa using hA.hasDerivAt
    have hA2 : HasDerivAt A (deriv A x_c) (x_c - (0 : ℝ)) := by simpa using hA.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ A (x_c + t)) (deriv A x_c * 1) 0 :=
      hA1.comp (0 : ℝ) ((hasDerivAt_id 0).const_add x_c)
    have h2 : HasDerivAt (fun t : ℝ ↦ A (x_c - t)) (deriv A x_c * (-1)) 0 :=
      hA2.comp (0 : ℝ) ((hasDerivAt_id 0).const_sub x_c)
    convert h1.fun_sub h2 using 1; ring
  have hsl := hdiff.tendsto_slope_zero_right
  simp only [zero_add, add_zero, sub_zero, sub_self, smul_eq_mul] at hsl
  rcases hroots with hplus | hminus
  · rw [hplus] at hsl ⊢
    have hbd : 2 * criticalSlopePlus m n ρ γ μ (extendState ![A x_c, q₀] (σ x_c))
        (σ' x_c) σ'' g' < 0 := by linarith
    filter_upwards [hsl.eventually (eventually_lt_nhds hbd), self_mem_nhdsWithin] with
      Δx hlt hpos
    have hinv : 0 < Δx⁻¹ := inv_pos.mpr hpos
    exact criticalTranscriticalSlope_of_le _ _ _ _ _ _ _ _ _ (by nlinarith)
  · rw [hminus] at hsl ⊢
    have hbd : 0 < 2 * criticalSlopeMinus m n ρ γ μ (extendState ![A x_c, q₀] (σ x_c))
        (σ' x_c) σ'' g' := by linarith
    filter_upwards [hsl.eventually (eventually_gt_nhds hbd), self_mem_nhdsWithin] with
      Δx hgt hpos
    have hinv : 0 < Δx⁻¹ := inv_pos.mpr hpos
    exact criticalTranscriticalSlope_of_lt _ _ _ _ _ _ _ _ _ (by nlinarith)

/-- Exact quadrature cell-average preservation for `criticalLinearApprox`: any quadrature rule on
`Fin M` with `∑ m, β m = 1` and `∑ m, β m * x_node m = x_i0` integrates `criticalLinearApprox` to
`A_i0`. -/
theorem sum_criticalLinearApprox_eq_cellAverage {M : ℕ} {β x_node : Fin M → ℝ}
    {A_i0 D x_i0 : ℝ} (hβ : ∑ m, β m = 1) (hbar : ∑ m, β m * x_node m = x_i0) :
    ∑ m, β m * criticalLinearApprox A_i0 D x_i0 (x_node m) = A_i0 := by
  have hlin : ∀ m, β m * criticalLinearApprox A_i0 D x_i0 (x_node m) =
      A_i0 * β m + D * (β m * x_node m) - D * x_i0 * β m := fun m ↦ by
    rw [criticalLinearApprox_def]; ring
  simp_rw [hlin, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hβ, hbar]; ring

/-- Gaussian profile `val_ref * exp(-4 * log(1 / 1.1) * (x - x_c)^2)` used for `K(x)` and `A₀(x)`
in Test 5. -/
noncomputable def test5GaussianProfile (val_ref x_c x : ℝ) : ℝ :=
  val_ref * Real.exp (-4 * Real.log (1 / 1.1) * (x - x_c) ^ 2)

theorem test5GaussianProfile_def (val_ref x_c x : ℝ) :
    test5GaussianProfile val_ref x_c x =
      val_ref * Real.exp (-4 * Real.log (1 / 1.1) * (x - x_c) ^ 2) := rfl

@[simp, grind =] theorem test5GaussianProfile_self (val_ref x_c : ℝ) :
    test5GaussianProfile val_ref x_c x_c = val_ref := by simp [test5GaussianProfile]

/-- Positivity of `test5GaussianProfile val_ref x_c x` whenever `val_ref > 0`. -/
theorem test5GaussianProfile_pos {val_ref : ℝ} (hval : 0 < val_ref) (x_c x : ℝ) :
    0 < test5GaussianProfile val_ref x_c x := mul_pos hval (Real.exp_pos _)

/-- Exact spatial derivative of `test5GaussianProfile val_ref x_c` at every `x : ℝ`. -/
theorem hasDerivAt_test5GaussianProfile (val_ref x_c x : ℝ) :
    HasDerivAt (test5GaussianProfile val_ref x_c)
      (-8 * Real.log (1 / 1.1) * (x - x_c) * test5GaussianProfile val_ref x_c x) x := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - x_c) 1 x := (hasDerivAt_id x).sub_const x_c
  have hexp := (Real.hasDerivAt_exp _).comp x
    ((hsub.fun_pow 2).const_mul (-4 * Real.log (1 / 1.1)))
  convert hexp.const_mul val_ref using 1
  · funext s; rw [test5GaussianProfile_def]; rfl
  · rw [test5GaussianProfile_def]
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring

/-- At `x_c`, `test5GaussianProfile val_ref x_c` has zero first derivative. -/
theorem hasDerivAt_test5GaussianProfile_center (val_ref x_c : ℝ) :
    HasDerivAt (test5GaussianProfile val_ref x_c) 0 x_c := by
  simpa using hasDerivAt_test5GaussianProfile val_ref x_c x_c

/-- Repaired external pressure `-x * (γ * π * μ * (q_c / A_c^2) - ρ * g_c)` for Test 5. -/
noncomputable def test5RepairedExternalPressure (ρ γ μ q_c A_c g_c x : ℝ) : ℝ :=
  -x * (γ * Real.pi * μ * (q_c / A_c ^ 2) - ρ * g_c)

theorem test5RepairedExternalPressure_def (ρ γ μ q_c A_c g_c x : ℝ) :
    test5RepairedExternalPressure ρ γ μ q_c A_c g_c x =
      -x * (γ * Real.pi * μ * (q_c / A_c ^ 2) - ρ * g_c) := rfl

/-- Literal printed external pressure `-x * (γ * π * μ * (q_c / A_c^2) - g_c * A_c)` in Test 5. -/
noncomputable def test5LiteralExternalPressure (γ μ q_c A_c g_c x : ℝ) : ℝ :=
  -x * (γ * Real.pi * μ * (q_c / A_c ^ 2) - g_c * A_c)

theorem test5LiteralExternalPressure_def (γ μ q_c A_c g_c x : ℝ) :
    test5LiteralExternalPressure γ μ q_c A_c g_c x =
      -x * (γ * Real.pi * μ * (q_c / A_c ^ 2) - g_c * A_c) := rfl

/-- Compatibility verification for repaired Test 5: for Gaussian `K(x)` and `A₀(x)` centered at
`x_c`, `A_c = 1.1 * A0_ref`, and `q_c = A_c * c_c`, the state at `x_c` is physical and critical,
has `K'(x_c) = A₀'(x_c) = 0`, and `test5RepairedExternalPressure` satisfies
`criticalResidual = 0`. -/
theorem test5_repaired_criticalResidual_eq_zero {m n ρ γ μ K_ref A0_ref g_c x_c : ℝ}
    (hm : 0 < m) (hn : n ≤ 0) (hρ : 0 < ρ) (hK : 0 < K_ref) (hA0 : 0 < A0_ref) :
    let A_c := 1.1 * A0_ref
    let q_c := A_c * waveSpeed m n ρ ![A_c, 0, K_ref, A0_ref, 0]
    let σ : ℝ → Fin 3 → ℝ := fun x ↦ ![test5GaussianProfile K_ref x_c x,
      test5GaussianProfile A0_ref x_c x, test5RepairedExternalPressure ρ γ μ q_c A_c g_c x]
    let σ' : Fin 3 → ℝ := ![0, 0, -(γ * Real.pi * μ * (q_c / A_c ^ 2) - ρ * g_c)]
    IsPhysicalState (extendState ![A_c, q_c] (σ x_c)) ∧
      IsCritical m n ρ (extendState ![A_c, q_c] (σ x_c)) ∧
      HasDerivAt σ σ' x_c ∧
      criticalResidual m n ρ γ μ (extendState ![A_c, q_c] (σ x_c)) σ' g_c = 0 := by
  intro A_c q_c σ σ'
  have hAc : 0 < A_c := by positivity
  have hphys0 : IsPhysicalState (![A_c, 0, K_ref, A0_ref, 0] : Fin 5 → ℝ) :=
    isPhysicalState_iff _ |>.mpr ⟨hAc, hK, hA0⟩
  have hphys : IsPhysicalState (extendState ![A_c, q_c] (σ x_c)) := by
    rw [isPhysicalState_extendState]; simp [σ, hAc, hK, hA0]
  have hcc := waveSpeed_pos hm hn hρ hphys0
  have hw_eq : waveSpeed m n ρ (extendState ![A_c, q_c] (σ x_c)) =
      waveSpeed m n ρ ![A_c, 0, K_ref, A0_ref, 0] := by simp [waveSpeed_def, σ]
  have hcrit : IsCritical m n ρ (extendState ![A_c, q_c] (σ x_c)) := by
    rw [isCritical_iff, hw_eq]
    simp [q_c, mul_div_cancel_left₀ _ hAc.ne', abs_of_pos hcc]
  have hσ_d : HasDerivAt σ σ' x_c := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_test5GaussianProfile_center K_ref x_c
    · exact hasDerivAt_test5GaussianProfile_center A0_ref x_c
    · convert ((hasDerivAt_id x_c).neg).mul_const
        (γ * Real.pi * μ * (q_c / A_c ^ 2) - ρ * g_c) using 1
      · funext s; simp [σ, test5RepairedExternalPressure]
      · simp [σ']
  refine ⟨hphys, hcrit, hσ_d, ?_⟩
  rw [criticalResidual_def, frictionForce_def]
  simp only [σ, σ', extendState_zero, extendState_one, extendState_two, extendState_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, test5GaussianProfile_self]
  field_simp [hρ.ne', hAc.ne']; ring

/-- Residual formula `(A_c - ρ) * g_c * A_c / ρ` at `x_c` for `test5LiteralExternalPressure`. -/
theorem test5_literal_criticalResidual_eq {m n ρ γ μ K_ref A0_ref q_c g_c x_c : ℝ}
    (hρ : ρ ≠ 0) (hA0 : A0_ref ≠ 0) :
    let A_c := 1.1 * A0_ref
    let σ : ℝ → Fin 3 → ℝ := fun x ↦ ![test5GaussianProfile K_ref x_c x,
      test5GaussianProfile A0_ref x_c x, test5LiteralExternalPressure γ μ q_c A_c g_c x]
    let σ' : Fin 3 → ℝ := ![0, 0, -(γ * Real.pi * μ * (q_c / A_c ^ 2) - g_c * A_c)]
    HasDerivAt σ σ' x_c ∧
      criticalResidual m n ρ γ μ (extendState ![A_c, q_c] (σ x_c)) σ' g_c =
        (A_c - ρ) * g_c * A_c / ρ := by
  intro A_c σ σ'
  have hAc : A_c ≠ 0 := mul_ne_zero (by norm_num) hA0
  have hσ_d : HasDerivAt σ σ' x_c := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_test5GaussianProfile_center K_ref x_c
    · exact hasDerivAt_test5GaussianProfile_center A0_ref x_c
    · convert ((hasDerivAt_id x_c).neg).mul_const
        (γ * Real.pi * μ * (q_c / A_c ^ 2) - g_c * A_c) using 1
      · funext s; simp [σ, test5LiteralExternalPressure]
      · simp [σ']
  refine ⟨hσ_d, ?_⟩
  rw [criticalResidual_def, frictionForce_def]
  simp only [σ, σ', extendState_zero, extendState_one, extendState_two, extendState_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, test5GaussianProfile_self]
  field_simp [hρ, hAc]; ring

/-- For Test 5's parameters (`m = 10`, `n = -3/2`, `ρ = 1050`, `γ = 8`, `μ = 0.0045`, `K_ref = 100`,
`A0_ref = 0.00015 ^ 2 * π`, `g_c = 7.332975`), `test5LiteralExternalPressure` violates
`criticalResidual = 0` at `x_c`. -/
theorem test5_literal_criticalResidual_ne_zero (q_c x_c : ℝ) :
    let A0_ref := 0.00015 ^ 2 * Real.pi
    let A_c := 1.1 * A0_ref
    let σ : ℝ → Fin 3 → ℝ := fun x ↦ ![test5GaussianProfile 100 x_c x,
      test5GaussianProfile A0_ref x_c x, test5LiteralExternalPressure 8 0.0045 q_c A_c 7.332975 x]
    let σ' : Fin 3 → ℝ := ![0, 0, -(8 * Real.pi * 0.0045 * (q_c / A_c ^ 2) - 7.332975 * A_c)]
    criticalResidual 10 (-3 / 2) 1050 8 0.0045 (extendState ![A_c, q_c] (σ x_c)) σ' 7.332975 ≠
      0 := by
  intro A0_ref A_c σ σ'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hA0_pos : 0 < A0_ref := by positivity
  have hAc_pos : 0 < A_c := by positivity
  have hAc_lt : A_c < 1050 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    dsimp only [A_c, A0_ref]; nlinarith
  rw [(test5_literal_criticalResidual_eq (m := 10) (n := -3 / 2) (ρ := 1050) (γ := 8)
    (μ := 0.0045) (K_ref := 100) (A0_ref := A0_ref) (q_c := q_c) (g_c := 7.332975) (x_c := x_c)
    (by norm_num) hA0_pos.ne').2]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hAc_lt.ne) (by norm_num))
    hAc_pos.ne') (by norm_num)

private lemma hasDerivAt_witness_energy_rhs {ρ γ μ L g_ref A_c q_c x_c x : ℝ}
    (hL : L ≠ 0) (hAc : A_c ≠ 0) (hAx : A_c * (1 - (x - x_c)) ≠ 0)
    (hA_d : HasDerivAt (fun s ↦ A_c * (1 - (s - x_c))) (-A_c) x) :
    HasDerivAt
      (fun s ↦ -(γ * Real.pi * μ * q_c) / (A_c * (A_c * (1 - (s - x_c)))) +
        ρ * (g_ref * s - g_ref / (4 * L) * s ^ 2))
      (-(γ * Real.pi * μ * q_c) / (A_c * (1 - (x - x_c))) ^ 2 +
        ρ * (g_ref - x / (2 * L) * g_ref)) x := by
  have h1 : HasDerivAt (fun s ↦ -(γ * Real.pi * μ * q_c) / (A_c * (A_c * (1 - (s - x_c)))))
      (-(γ * Real.pi * μ * q_c) / (A_c * (1 - (x - x_c))) ^ 2) x := by
    convert (hasDerivAt_const x (-(γ * Real.pi * μ * q_c))).fun_div
      (hA_d.const_mul A_c) (mul_ne_zero hAc hAx) using 1
    field_simp [hAc, hAx]; ring
  have h2 : HasDerivAt (fun s ↦ ρ * (g_ref * s - g_ref / (4 * L) * s ^ 2))
      (ρ * (g_ref - x / (2 * L) * g_ref)) x := by
    have hid : HasDerivAt (fun s : ℝ ↦ s) 1 x := hasDerivAt_id x
    convert ((hid.const_mul g_ref).fun_sub
      ((hid.pow 2).const_mul (g_ref / (4 * L)))).const_mul ρ using 1
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    field_simp [hL]; ring
  exact h1.fun_add h2

/-- Concrete `C^2` (in fact smooth) transcritical stationary profile on Test 5's exact parameters
(`m = 10`, `n = -3/2`, `ρ = 1050`, `γ = 8`, `μ = 0.0045`, `L = 0.015`, `x_c = 0.007575`,
`K_ref = 100`, `A0_ref = 0.00015 ^ 2 * π`, `g_ref = 9.81`), Gaussian `K(x)` and `A₀(x)`, and
gravity `g(x) = g_ref - (x / (2 * L)) * g_ref`: satisfies every hypothesis of
`critical_slope_quadratic_of_stationary`, solves the stationary balance law across `[0, L]`,
matches `test5RepairedExternalPressure` in first derivative at `x_c`, and transitions strictly from
subcritical flow on `Set.Iio x_c` to supercritical flow on `Set.Ioi x_c` with
`deriv A x_c = criticalSlopePlus`. -/
theorem test5_smooth_transcritical_stationary_witness :
    let L : ℝ := 0.015
    let x_c : ℝ := L / 2 + (L / 100) / 2
    let A0_ref : ℝ := 0.00015 ^ 2 * Real.pi
    let g : ℝ → ℝ := fun x ↦ 9.81 - x / (2 * L) * 9.81
    let A_c : ℝ := 1.1 * A0_ref
    let q_c : ℝ := A_c * waveSpeed 10 (-3 / 2) 1050 ![A_c, 0, 100, A0_ref, 0]
    let A : ℝ → ℝ := fun x ↦ A_c * (1 - (x - x_c))
    let K : ℝ → ℝ := test5GaussianProfile 100 x_c
    let A₀ : ℝ → ℝ := test5GaussianProfile A0_ref x_c
    let p_e : ℝ → ℝ := fun x ↦
      -(8 * Real.pi * 0.0045 * q_c) / (A_c * A x) +
        1050 * (9.81 * x - 9.81 / (4 * L) * x ^ 2) -
        1050 / 2 * (q_c / A x) ^ 2 - K x * tubeLaw 10 (-3 / 2) (A x / A₀ x)
    let σ : ℝ → Fin 3 → ℝ := fun x ↦ ![K x, A₀ x, p_e x]
    let σ' : ℝ → Fin 3 → ℝ := deriv σ
    ∃ σ'' : Fin 3 → ℝ,
      g x_c = 7.332975 ∧ DifferentiableAt ℝ A x_c ∧ HasDerivAt (deriv A) 0 x_c ∧
      HasDerivAt σ (σ' x_c) x_c ∧ HasDerivAt σ' σ'' x_c ∧ HasDerivAt g (-9.81 / (2 * L)) x_c ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, IsPhysicalState (extendState ![A x, q_c] (σ x)) ∧
        stationaryDen 10 (-3 / 2) 1050 σ q_c x (A x) * deriv A x +
          stationaryNum 10 (-3 / 2) 1050 8 0.0045 σ σ' g q_c x (A x) = 0) ∧
      (∀ᶠ x in nhds x_c, stationaryDen 10 (-3 / 2) 1050 σ q_c x (A x) * deriv A x +
        stationaryNum 10 (-3 / 2) 1050 8 0.0045 σ σ' g q_c x (A x) = 0) ∧
      IsCritical 10 (-3 / 2) 1050 (extendState ![A x_c, q_c] (σ x_c)) ∧
      σ' x_c 2 = deriv (test5RepairedExternalPressure 1050 8 0.0045 q_c A_c (g x_c)) x_c ∧
      0 < deriv A x_c * criticalAlpha 10 (-3 / 2) (extendState ![A x_c, q_c] (σ x_c)) +
        criticalM2 10 (-3 / 2) (extendState ![A x_c, q_c] (σ x_c)) (σ' x_c) ∧
      0 < criticalDiscriminant 10 (-3 / 2) 1050 8 0.0045 (extendState ![A x_c, q_c] (σ x_c))
        (σ' x_c) σ'' (-9.81 / (2 * L)) ∧
      deriv A x_c = criticalSlopePlus 10 (-3 / 2) 1050 8 0.0045
        (extendState ![A x_c, q_c] (σ x_c)) (σ' x_c) σ'' (-9.81 / (2 * L)) ∧
      (∀ᶠ x in nhdsWithin x_c (Set.Iio x_c),
        IsSubcritical 10 (-3 / 2) 1050 (extendState ![A x, q_c] (σ x))) ∧
      (∀ᶠ x in nhdsWithin x_c (Set.Ioi x_c),
        IsSupercritical 10 (-3 / 2) 1050 (extendState ![A x, q_c] (σ x))) := by
  intro L x_c A0_ref g A_c q_c A K A₀ p_e σ σ'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hA0_ref : 0 < A0_ref := by positivity
  have hAc : 0 < A_c := by positivity
  have hL : L ≠ 0 := by norm_num [L]
  have hcc : 0 < waveSpeed 10 (-3 / 2) 1050 ![A_c, 0, 100, A0_ref, 0] :=
    waveSpeed_pos (by norm_num) (by norm_num) (by norm_num)
      (isPhysicalState_iff _ |>.mpr ⟨hAc, by norm_num, hA0_ref⟩)
  have hqc : 0 < q_c := mul_pos hAc hcc
  have hA_d : ∀ x, HasDerivAt A (-A_c) x := fun x ↦ by
    have hd := ((hasDerivAt_const x (1 : ℝ)).fun_sub
      ((hasDerivAt_id x).sub_const x_c)).const_mul A_c
    have hfun : (fun i : ℝ ↦ A_c * (1 - (id i - x_c))) = A := by funext y; rfl
    have hval : A_c * (0 - 1) = -A_c := by ring
    exact hval ▸ hfun ▸ hd
  have hA'' : HasDerivAt (deriv A) 0 x_c := by
    rw [show deriv A = fun _ ↦ -A_c from funext fun x ↦ (hA_d x).deriv]
    exact hasDerivAt_const x_c (-A_c)
  have hg_d : ∀ x, HasDerivAt g (-9.81 / (2 * L)) x := fun x ↦ by
    have hd := (hasDerivAt_const x (9.81 : ℝ)).fun_sub
      (((hasDerivAt_id x).div_const (2 * L)).mul_const 9.81)
    have hfun : (fun i : ℝ ↦ 9.81 - id i / (2 * L) * 9.81) = g := by funext y; rfl
    have hval : 0 - 1 / (2 * L) * 9.81 = -9.81 / (2 * L) := by ring
    exact hval ▸ hfun ▸ hd
  let K' : ℝ → ℝ := fun x ↦ -8 * Real.log (1 / 1.1) * (x - x_c) * K x
  let A₀' : ℝ → ℝ := fun x ↦ -8 * Real.log (1 / 1.1) * (x - x_c) * A₀ x
  let p_e' : ℝ → ℝ := fun x ↦
    -(8 * Real.pi * 0.0045 * q_c) / A x ^ 2 + 1050 * g x - 1050 * q_c ^ 2 * A_c / A x ^ 3 -
      (K' x * tubeLaw 10 (-3 / 2) (A x / A₀ x) +
        K x * (tubeLawDeriv 10 (-3 / 2) (A x / A₀ x) * ((-A_c * A₀ x - A x * A₀' x) / A₀ x ^ 2)))
  have hσ_d : ∀ {x : ℝ}, x < x_c + 1 → HasDerivAt σ ![K' x, A₀' x, p_e' x] x := by
    intro x hx
    have hAx : 0 < A x := mul_pos hAc (by linarith)
    have hA₀x : 0 < A₀ x := test5GaussianProfile_pos hA0_ref x_c x
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_test5GaussianProfile 100 x_c x
    · exact hasDerivAt_test5GaussianProfile A0_ref x_c x
    · have hrhs := hasDerivAt_witness_energy_rhs (ρ := 1050) (γ := 8) (μ := 0.0045)
        (g_ref := 9.81) (q_c := q_c) hL hAc.ne' hAx.ne' (hA_d x)
      have hqA : HasDerivAt (fun s ↦ q_c / A s) ((0 * A x - q_c * -A_c) / A x ^ 2) x :=
        (hasDerivAt_const x q_c).fun_div (hA_d x) hAx.ne'
      have h3 : HasDerivAt (fun s ↦ 1050 / 2 * (q_c / A s) ^ 2)
          (1050 * q_c ^ 2 * A_c / A x ^ 3) x := by
        convert (hqA.fun_pow 2).const_mul (1050 / 2) using 1
        simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp [hAx.ne']; ring
      have ha : HasDerivAt (fun s ↦ A s / A₀ s) ((-A_c * A₀ x - A x * A₀' x) / A₀ x ^ 2) x :=
        (hA_d x).fun_div (hasDerivAt_test5GaussianProfile A0_ref x_c x) hA₀x.ne'
      have hφ : HasDerivAt (fun s ↦ tubeLaw 10 (-3 / 2) (A s / A₀ s))
          (tubeLawDeriv 10 (-3 / 2) (A x / A₀ x) * ((-A_c * A₀ x - A x * A₀' x) / A₀ x ^ 2)) x := by
        have hcomp := (hasDerivAt_tubeLaw (m := 10) (n := -3 / 2)
          (a := A x / A₀ x) (div_pos hAx hA₀x)).comp x ha
        exact hcomp
      exact (hrhs.fun_sub h3).fun_sub ((hasDerivAt_test5GaussianProfile 100 x_c x).fun_mul hφ)
  have hσ'_eq : ∀ {x : ℝ}, x < x_c + 1 → σ' x = ![K' x, A₀' x, p_e' x] := fun hx ↦ (hσ_d hx).deriv
  have hxc_lt : x_c < x_c + 1 := by linarith
  have hK'_d : DifferentiableAt ℝ K' x_c :=
    ((differentiableAt_id.sub_const x_c).const_mul _).mul
      (hasDerivAt_test5GaussianProfile 100 x_c x_c).differentiableAt
  have hA₀'_d : DifferentiableAt ℝ A₀' x_c :=
    ((differentiableAt_id.sub_const x_c).const_mul _).mul
      (hasDerivAt_test5GaussianProfile A0_ref x_c x_c).differentiableAt
  have hp_e'_d : DifferentiableAt ℝ p_e' x_c := by
    have hAx : 0 < A x_c := mul_pos hAc (by linarith)
    have hA₀x : 0 < A₀ x_c := test5GaussianProfile_pos hA0_ref x_c x_c
    have hAd := (hA_d x_c).differentiableAt
    have hA₀d := (hasDerivAt_test5GaussianProfile A0_ref x_c x_c).differentiableAt
    have hKd := (hasDerivAt_test5GaussianProfile 100 x_c x_c).differentiableAt
    have ha_xc : HasDerivAt (fun x ↦ A x / A₀ x)
        ((-A_c * A₀ x_c - A x_c * A₀' x_c) / A₀ x_c ^ 2) x_c :=
      (hA_d x_c).fun_div (hasDerivAt_test5GaussianProfile A0_ref x_c x_c) hA₀x.ne'
    have hφd : DifferentiableAt ℝ (fun x ↦ tubeLaw 10 (-3 / 2) (A x / A₀ x)) x_c := by
      have hcomp := (hasDerivAt_tubeLaw (m := 10) (n := -3 / 2)
        (div_pos hAx hA₀x)).comp x_c ha_xc
      change HasDerivAt (fun x ↦ tubeLaw 10 (-3 / 2) (A x / A₀ x)) _ x_c at hcomp
      exact hcomp.differentiableAt
    have hφ'd : DifferentiableAt ℝ (fun x ↦ tubeLawDeriv 10 (-3 / 2) (A x / A₀ x)) x_c := by
      have hcomp := (hasDerivAt_tubeLawDeriv (m := 10) (n := -3 / 2)
        (div_pos hAx hA₀x)).comp x_c ha_xc
      change HasDerivAt (fun x ↦ tubeLawDeriv 10 (-3 / 2) (A x / A₀ x)) _ x_c at hcomp
      exact hcomp.differentiableAt
    have hrat : DifferentiableAt ℝ (fun x ↦ (-A_c * A₀ x - A x * A₀' x) / A₀ x ^ 2) x_c :=
      ((hA₀d.const_mul (-A_c)).sub (hAd.mul hA₀'_d)).div (hA₀d.pow 2) (pow_ne_zero 2 hA₀x.ne')
    exact ((((differentiableAt_const _).div (hAd.pow 2) (pow_ne_zero 2 hAx.ne')).add
      ((hg_d x_c).differentiableAt.const_mul 1050)).sub
      ((differentiableAt_const _).div (hAd.pow 3) (pow_ne_zero 3 hAx.ne'))).sub
      ((hK'_d.mul hφd).add (hKd.mul (hφ'd.mul hrat)))
  let σ'' : Fin 3 → ℝ := ![deriv K' x_c, deriv A₀' x_c, deriv p_e' x_c]
  have hσ''_d : HasDerivAt σ' σ'' x_c := by
    have hvec : HasDerivAt (fun x ↦ ![K' x, A₀' x, p_e' x]) σ'' x_c := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hK'_d.hasDerivAt
      · exact hA₀'_d.hasDerivAt
      · exact hp_e'_d.hasDerivAt
    refine hvec.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hxc_lt] with x hx; exact hσ'_eq hx
  have hode_lt : ∀ {x : ℝ}, x < x_c + 1 →
      IsPhysicalState (extendState ![A x, q_c] (σ x)) ∧
      stationaryDen 10 (-3 / 2) 1050 σ q_c x (A x) * deriv A x +
        stationaryNum 10 (-3 / 2) 1050 8 0.0045 σ σ' g q_c x (A x) = 0 := by
    intro x hx
    have hAx : 0 < A x := mul_pos hAc (by linarith)
    have hA₀x : 0 < A₀ x := test5GaussianProfile_pos hA0_ref x_c x
    have hpx : IsPhysicalState (extendState ![A x, q_c] (σ x)) :=
      (isPhysicalState_extendState _ _).mpr ⟨hAx, test5GaussianProfile_pos (by norm_num) x_c x,
        hA₀x⟩
    have hE_eq : (fun s ↦ totalEnergy 10 (-3 / 2) 1050 (extendState ![A s, q_c] (σ s))) =
        fun s ↦ -(8 * Real.pi * 0.0045 * q_c) / (A_c * A s) +
          1050 * (9.81 * s - 9.81 / (4 * L) * s ^ 2) := by
      funext s; rw [totalEnergy_def]; simp [σ, p_e]
    have hmul := mul_deriv_totalEnergy_stationary (m := 10) (n := -3 / 2) (ρ := 1050) (q₀ := q_c)
      (hA_d x) (hσ_d hx) hAx hA₀x
    rw [hE_eq, (hasDerivAt_witness_energy_rhs (ρ := 1050) (γ := 8) (μ := 0.0045)
      (g_ref := 9.81) (q_c := q_c) hL hAc.ne' hAx.ne' (hA_d x)).deriv] at hmul
    refine ⟨hpx, ?_⟩
    rw [(hA_d x).deriv, stationaryDen_def, stationaryNum_def, hσ'_eq hx]
    simp only [σ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmul ⊢
    have hrhs : A x * (-(8 * Real.pi * 0.0045 * q_c) / A x ^ 2 + 1050 * g x) =
        -(8 * Real.pi * 0.0045 * (q_c / A x)) + 1050 * g x * A x := by
      field_simp [hAx.ne']
    change A x * (-(8 * Real.pi * 0.0045 * q_c) / A x ^ 2 + 1050 * g x) = _ at hmul
    rw [hrhs] at hmul; linear_combination -hmul
  have hstat_nhds : ∀ᶠ x in nhds x_c,
      stationaryDen 10 (-3 / 2) 1050 σ q_c x (A x) * deriv A x +
        stationaryNum 10 (-3 / 2) 1050 8 0.0045 σ σ' g q_c x (A x) = 0 := by
    filter_upwards [Iio_mem_nhds hxc_lt] with x hx; exact (hode_lt hx).2
  have hphys_nhds : ∀ᶠ x in nhds x_c, IsPhysicalState (extendState ![A x, q_c] (σ x)) := by
    filter_upwards [Iio_mem_nhds hxc_lt] with x hx; exact (hode_lt hx).1
  have hA_xc : A x_c = A_c := by simp [A]
  have hphys_xc := (hode_lt hxc_lt).1
  have hcrit_xc : IsCritical 10 (-3 / 2) 1050 (extendState ![A x_c, q_c] (σ x_c)) := by
    have hw_eq : waveSpeed 10 (-3 / 2) 1050 (extendState ![A x_c, q_c] (σ x_c)) =
        waveSpeed 10 (-3 / 2) 1050 ![A_c, 0, 100, A0_ref, 0] := by
      simp [waveSpeed_def, σ, K, A₀, hA_xc]
    rw [isCritical_iff, hw_eq]
    simp [hA_xc, q_c, mul_div_cancel_left₀ _ hAc.ne', abs_of_pos hcc]
  have hσ_xc : HasDerivAt σ (σ' x_c) x_c := by
    rw [hσ'_eq hxc_lt]; exact hσ_d hxc_lt
  have hp_e'_xc : σ' x_c 2 =
      deriv (test5RepairedExternalPressure 1050 8 0.0045 q_c A_c (g x_c)) x_c := by
    have hrep : HasDerivAt (test5RepairedExternalPressure 1050 8 0.0045 q_c A_c (g x_c))
        (-(8 * Real.pi * 0.0045 * (q_c / A_c ^ 2) - 1050 * g x_c)) x_c := by
      convert ((hasDerivAt_id x_c).neg).mul_const
        (8 * Real.pi * 0.0045 * (q_c / A_c ^ 2) - 1050 * g x_c) using 1
      · funext s; simp [test5RepairedExternalPressure]
      · ring
    have hc_sq := (isCritical_iff_sq_eq (by norm_num) (by norm_num) (by norm_num) hphys_xc).mp
      hcrit_xc
    simp only [σ, K, A₀, hA_xc, extendState_zero, extendState_one, extendState_two,
      extendState_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      test5GaussianProfile_self] at hc_sq
    rw [hσ'_eq hxc_lt, hrep.deriv]
    simp only [Matrix.cons_val, p_e', K', A₀', sub_self, mul_zero, zero_mul, sub_zero, zero_add,
      hA_xc, K, A₀, test5GaussianProfile_self]
    have hbal : 1050 * q_c ^ 2 * A_c / A_c ^ 3 +
        100 * (tubeLawDeriv 10 (-3 / 2) (A_c / A0_ref) * (-A_c * A0_ref / A0_ref ^ 2)) = 0 := by
      have hc' : 1050 * (q_c / A_c) ^ 2 = 100 * (A_c / A0_ref) *
          tubeLawDeriv 10 (-3 / 2) (A_c / A0_ref) := by rw [hc_sq]; ring
      field_simp [hAc.ne', hA0_ref.ne'] at hc' ⊢; linear_combination hc'
    field_simp [hAc.ne'] at hbal ⊢; linear_combination -hbal
  set W_c := extendState ![A x_c, q_c] (σ x_c)
  have hM2_xc : criticalM2 10 (-3 / 2) W_c (σ' x_c) = 0 := by
    rw [criticalM2_def, hσ'_eq hxc_lt]; simp [K', A₀']
  have hα_neg : criticalAlpha 10 (-3 / 2) W_c < 0 :=
    criticalAlpha_neg (by norm_num) (by norm_num) (by norm_num) hphys_xc
  have hden'_pos : 0 < deriv A x_c * criticalAlpha 10 (-3 / 2) W_c +
      criticalM2 10 (-3 / 2) W_c (σ' x_c) := by
    rw [(hA_d x_c).deriv, hM2_xc, add_zero]; nlinarith
  obtain ⟨hquad, _, _, hroots⟩ := critical_slope_quadratic_of_stationary (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (hA_d x_c).differentiableAt hA'' hσ_xc hσ''_d
    (hg_d x_c) hphys_xc hcrit_xc hstat_nhds
  have hM1_neg : criticalM1 10 (-3 / 2) 8 0.0045 W_c (σ' x_c) < 0 := by
    rw [criticalM1_def, frictionForce_def, hσ'_eq hxc_lt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, K', A₀', sub_self, mul_zero, zero_mul,
      zero_sub, W_c, hA_xc, extendState_zero, extendState_one]
    have hμ : (0 : ℝ) < 0.0045 := by norm_num
    linarith [show 0 < 2 * (8 * Real.pi * 0.0045 * (q_c / A_c) / A_c) by positivity]
  set α := criticalAlpha 10 (-3 / 2) W_c
  set M1 := criticalM1 10 (-3 / 2) 8 0.0045 W_c (σ' x_c)
  set M2 := criticalM2 10 (-3 / 2) W_c (σ' x_c)
  set Δ := criticalDiscriminant 10 (-3 / 2) 1050 8 0.0045 W_c (σ' x_c) σ'' (-9.81 / (2 * L))
  have h2αs_pos : 0 < 2 * α * deriv A x_c + (M2 - M1) := by
    rw [(hA_d x_c).deriv, hM2_xc]; nlinarith
  have hdisc_pos : 0 < Δ := by
    have hsq : Δ = (2 * α * deriv A x_c + (M2 - M1)) ^ 2 := by
      rw [show Δ = (M2 - M1) ^ 2 + 4 * α *
        criticalE 10 (-3 / 2) 1050 W_c (σ' x_c) σ'' (-9.81 / (2 * L)) from
        criticalDiscriminant_def _ _ _ _ _ _ _ _ _]
      linear_combination -4 * α * hquad
    rw [hsq]; exact sq_pos_of_pos h2αs_pos
  have hslope_eq : deriv A x_c =
      criticalSlopePlus 10 (-3 / 2) 1050 8 0.0045 W_c (σ' x_c) σ'' (-9.81 / (2 * L)) := by
    refine hroots.resolve_right fun hminus ↦ ?_
    have heq : 2 * α * deriv A x_c + (M2 - M1) = -Real.sqrt Δ := by
      rw [hminus, criticalSlopeMinus_def]
      change 2 * α * ((M1 - M2 - Real.sqrt Δ) / (2 * α)) + (M2 - M1) = -Real.sqrt Δ
      field_simp [hα_neg.ne]; ring
    linarith [Real.sqrt_nonneg Δ]
  have htrans := stationary_transcritical_transition (by norm_num) (by norm_num) (by norm_num)
    hphys_nhds (hA_d x_c).differentiableAt.hasDerivAt hσ_xc hcrit_xc hden'_pos
  exact ⟨σ'', by norm_num [g, x_c, L], (hA_d x_c).differentiableAt, hA'', hσ_xc, hσ''_d, hg_d x_c,
    fun x hx ↦ hode_lt (by have := hx.2; norm_num [L, x_c] at this ⊢; linarith),
    hstat_nhds, hcrit_xc, hp_e'_xc, hden'_pos, hdisc_pos, hslope_eq, htrans.1, htrans.2⟩

end Papers.arxiv_2508_20638
